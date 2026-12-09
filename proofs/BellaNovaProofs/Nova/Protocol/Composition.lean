module

public import BellaNovaProofs.Nova.Protocol.Defs
public import BellaNovaProofs.Nova.Protocol.PedersenSecurity
public import BellaNovaProofs.Nova.Protocol.TranscriptROM
public import BellaNovaProofs.Nova.Protocol.Completeness
public import BellaNovaProofs.Nova.Protocol.ROMSoundness
public import BellaNovaProofs.Nova.Protocol.ROMZK
import all BellaNova.Nova.IVC
import BellaNovaProofs.Nova.Protocol.Internal.CompositionFinal

/-!
# End-to-End Nova IVC & `CompressedSNARK` Knowledge Soundness and Zero-Knowledge (`I4`)

Wave `I4` specification and proofs composing `I2`–`I3` with `unwindIVCPadded_oracle_preTrace` and
`LawfulStepCircuit`:
- **Theorem 3.4A** (`compressedSNARK_compressionBoundary_rom_knowledge_soundness`): unconditional
  compression-boundary ROM extraction (`CompressionBoundaryRewinderSpec`);
- **Theorem 3.4B** (`compressedSNARK_endToEnd_knowledge_soundness`, Nova Theorems 1 + 4) and its
  relational soundness corollary (`compressedSNARK_endToEnd_soundness`);
- **Layer B** (`ivcHeader_witness_perfectlyHiding`, `saltedPrimaryHash_poseidonROM_bound`,
  `compressedSNARK_endToEnd_rom_zk`): end-to-end 2-stage adaptive cycle-boundary Zero-Knowledge.
-/

@[expose] public section

namespace BellaNova.Nova.Protocol

open BellaNova BellaNova.Nova OracleComp OracleSpec
open scoped ENNReal

universe u

/-! ### 3.4 End-to-End `CompressedSNARK` Knowledge Soundness (`I4`, `D18` Compression Boundary & Nova Theorem 4) -/

/-- Combined ROM knowledge error for the `CompressedSNARK` compression + final off-circuit
`Vesta.NIFS` layer (`D18`, Nova Theorem 4): sums Primary `RelaxedNIFS` + `Spartan/IPA`,
Secondary `RelaxedNIFS` + `Spartan/IPA`, and the off-circuit `Vesta.NIFS` 3-challenge fold. -/
noncomputable def compressedSNARKTheorem4ROMError {arity : Nat} {UserH : Type}
    (pp : PublicParams arity UserH) (Q : Nat) : ℝ≥0∞ :=
  nifsROMError Pasta.q Q +
    rnifsROMError Pasta.q Q + 3 * spartanROMError Pasta.q pp.shapePrimary Q +
    3 * (rnifsROMError Pasta.p Q + 3 * spartanROMError Pasta.p pp.shapeSecondary Q)

/-- Group-erased scalar projection of a `CompressedSNARK` (retaining `zi, ri1, ri2, u, x` and all
Sumcheck / Schnorr scalars while erasing every Pallas/Vesta curve point to `Unit`). -/
structure ErasedCompressedSNARK (arity : Nat) where
  zi : Vector VestaFp arity
  ri1 : VestaFp
  ri2 : PallasFp
  rU1_u : VestaFp
  rU1_x : Array VestaFp
  rU2_u : PallasFp
  rU2_x : Array PallasFp
  l_u2_x : Array PallasFp
  zkPrimU2_u : VestaFp
  zkPrimU2_x : Array VestaFp
  zkSecU2_u : PallasFp
  zkSecU2_x : Array PallasFp
  snarkPrimary : RelaxedR1CSSNARK Unit VestaFp
  snarkSecondary : RelaxedR1CSSNARK Unit PallasFp

def eraseCompressedSNARK {arity : Nat} (p : CompressedSNARK arity) : ErasedCompressedSNARK arity where
  zi := p.zi; ri1 := p.ri1; ri2 := p.ri2
  rU1_u := p.rU1.u; rU1_x := p.rU1.x
  rU2_u := p.rU2.u; rU2_x := p.rU2.x
  l_u2_x := p.l_u2.x
  zkPrimU2_u := p.zkFoldPrimary.U2.u; zkPrimU2_x := p.zkFoldPrimary.U2.x
  zkSecU2_u := p.zkFoldSecondary.U2.u; zkSecU2_x := p.zkFoldSecondary.U2.x
  snarkPrimary := eraseSpartanSNARK p.snarkPrimary
  snarkSecondary := eraseSpartanSNARK p.snarkSecondary

/-- Default dummy `IVCStateHashInput` (`x = x'`, zero collision) returned by `CRAdversary`
reductions when a run does not hit a hash-collision branch. -/
def defaultIVCStateHashInput {F : Type} [PrimeField F] (stateArity ioArity k : Nat) :
    IVCStateHashInput stateArity ioArity k F where
  ppDigest := 0
  i := 0
  z0 := Vector.replicate stateArity 0
  zi := Vector.replicate stateArity 0
  U := defaultCycleRelaxedInstance ioArity k
  r := 0

/-- Outcome of the `CompressedSNARK` compression-layer + final `Vesta.NIFS` ROM extractor:
either boundary witnesses `(rW1, rW2, l_w2)` satisfying `CompressedHeaderWitnessesValid`,
or non-zero `DiscreteLogRelation` coefficients on `pallasIPABasis` or `vestaIPABasis`. -/
inductive CompressionBoundaryOutcome (kPrim kSec : Nat) : Type where
  | boundaryWitnesses
      (rW1 : RelaxedR1CSWitness VestaFp)
      (rW2 : RelaxedR1CSWitness PallasFp)
      (l_w2 : R1CSWitness PallasFp)
  | pallasDLR (coeffs : Option (Fin kPrim) ⊕ Unit → VestaFp)
  | vestaDLR (coeffs : Option (Fin kSec) ⊕ Unit → PallasFp)

/-- The `CompressedSNARK` ROM acceptance game shared by Theorems 3.4A and 3.4B: run the adaptive
prover, replay `romVerifyCompressedSNARKFull` while logging the verifier's oracle queries, and
accept iff the verifier accepts.

The game contains **no side predicate**. Events about the statement (bounded depth, a valid
initial state, "the statement is false", …) are applied to the reference statement of the
extraction experiment, outside the game, so the game never has to decide them and every theorem
below is about one and the same experiment. -/
def compressedSNARKROMGame {arity : Nat} {UserH : Type} (pp : PublicParams arity UserH)
    (prover : OracleComp (unifSpec + NovaROSpec)
      (Nat × Vector VestaFp arity × CompressedSNARK arity)) :
    OracleComp (unifSpec + NovaROSpec)
      (Option ((Nat × Vector VestaFp arity × CompressedSNARK arity) ×
        (Nat × Vector VestaFp arity × ErasedCompressedSNARK arity) ×
        List NovaROSpec.Domain)) := do
  let (numSteps, z0, p) ← prover
  let (ok, forkQs) ← withVerifierForkQueries (romVerifyCompressedSNARKFull pp p numSteps z0)
  pure (if ok
        then some ((numSteps, z0, p), (numSteps, z0, eraseCompressedSNARK p), forkQs)
        else none)

/-- The real acceptance experiment: `compressedSNARKROMGame` against the lazy random oracle
`NovaROSpec.randomOracle`, returning the accepted `(numSteps, z0, proof)` or `none`. -/
noncomputable def runCompressedSNARKROMGame {arity : Nat} {UserH : Type} (pp : PublicParams arity UserH)
    (prover : OracleComp (unifSpec + NovaROSpec)
      (Nat × Vector VestaFp arity × CompressedSNARK arity)) :
    ProbComp (Option (Nat × Vector VestaFp arity × CompressedSNARK arity)) :=
  (fun x => x.map (·.1)) <$>
    (simulateQ
      ((QueryImpl.ofLift unifSpec (StateT NovaROSpec.QueryCache ProbComp)) +
        NovaROSpec.randomOracle) (compressedSNARKROMGame pp prover)).run' ∅

/-- Result of one compression-boundary extraction experiment: the reference run's accepted
`(numSteps, z0, proof)` (or `none` if the verifier rejected) and the rewinder's output. -/
abbrev BoundaryRun (arity kPrim kSec : Nat) : Type :=
  Option (Nat × Vector VestaFp arity × CompressedSNARK arity) ×
    Option (CompressionBoundaryOutcome kPrim kSec)

/-- **The compression-boundary extraction experiment**: one reference run of
`compressedSNARKROMGame` followed by the group-blind `rewinder`, keeping the reference statement
and the extracted outcome together. Every probability in Section 3.4 is taken in this experiment
(or in a coupling of it with a NIFS opening extractor), so "the verifier accepted" and "what was
extracted" always refer to the same run. -/
def boundaryExperiment {arity kPrim kSec : Nat} {UserH : Type} (pp : PublicParams arity UserH)
    (prover : OracleComp (unifSpec + NovaROSpec)
      (Nat × Vector VestaFp arity × CompressedSNARK arity))
    (rewinder : GroupBlindROMRewinder NovaROAns
      (Nat × Vector VestaFp arity × ErasedCompressedSNARK arity)
      (CompressionBoundaryOutcome kPrim kSec)) :
    ProbComp (BoundaryRun arity kPrim kSec) :=
  Prod.fst <$> runROMExtractionExperiment projNovaROAns (compressedSNARKROMGame pp prover) rewinder

/-- The reference marginal of `boundaryExperiment` is the real acceptance experiment
(`runROMExtractionExperiment_reference_marginal` at `NovaROSpec`: each component of a uniform
`NovaROAns` is uniform on its oracle range). This is what lets a bound on a joint event of the
extraction experiment be read as a bound on the real verifier's acceptance probability. -/
theorem boundaryExperiment_reference_marginal {arity kPrim kSec : Nat} {UserH : Type}
    (pp : PublicParams arity UserH)
    (prover : OracleComp (unifSpec + NovaROSpec)
      (Nat × Vector VestaFp arity × CompressedSNARK arity))
    (rewinder : GroupBlindROMRewinder NovaROAns
      (Nat × Vector VestaFp arity × ErasedCompressedSNARK arity)
      (CompressionBoundaryOutcome kPrim kSec)) :
    (Prod.fst <$> boundaryExperiment pp prover rewinder) =ᵈ runCompressedSNARKROMGame pp prover := by
  have h := runROMExtractionExperiment_reference_marginal
    (Out := CompressionBoundaryOutcome kPrim kSec) projNovaROAns projNovaROAns_uniform
    (compressedSNARKROMGame pp prover) rewinder
  simpa [boundaryExperiment, runCompressedSNARKROMGame, Functor.map_map] using h

/-- The extracted outcome is a non-trivial discrete-log relation on one of `pp`'s two IPA bases
(`pallasIPABasis` / `vestaIPABasis`: the commitment generators, the blinding generator and the
fixed IPA generator `u`). -/
def boundaryOutcomeIsDLR {arity : Nat} {UserH : Type} {pp : PublicParams arity UserH}
    (hGen : ValidNovaCompressionGenerators pp)
    (uPallas : BellaNova.Pallas.Affine) (uVesta : BellaNova.Vesta.Affine)
    (out : CompressionBoundaryOutcome pp.shapePrimary.ipaKeySize pp.shapeSecondary.ipaKeySize) :
    Prop :=
  let hCompV := (PublicParams.isValidForCompression_iff pp).mp hGen.isValidForCompression
  let hv := (PublicParams.isValid_iff pp).mp hCompV.isValid
  let hPed1 := Pallas.mkPedersenHomomorphic pp.ckPrimary hv.ckPrimary_packed
    hGen.gensPrimary hGen.hPrimary hGen.usizePrimary hGen.orderPrimary
  let hPed2 := Vesta.mkPedersenHomomorphic pp.ckSecondary hv.ckSecondary_packed
    hGen.gensSecondary hGen.hSecondary hGen.usizeSecondary hGen.orderSecondary
  letI : Module VestaFp Pallas.PallasCurve := FieldModel.moduleOfOrderDvd hPed1.order_dvd
  letI : Module PallasFp Vesta.VestaCurve := FieldModel.moduleOfOrderDvd hPed2.order_dvd
  match out with
  | .pallasDLR c =>
      c ≠ 0 ∧ DiscreteLogRelation.representationEval
        (pallasIPABasis pp.ckPrimary uPallas pp.shapePrimary.ipaKeySize hCompV.ckPrimary_ipa) c = 0
  | .vestaDLR c =>
      c ≠ 0 ∧ DiscreteLogRelation.representationEval
        (vestaIPABasis pp.ckSecondary uVesta pp.shapeSecondary.ipaKeySize
          hCompV.ckSecondary_ipa) c = 0
  | .boundaryWitnesses _ _ _ => False

/-- The extraction experiment **succeeded** on an accepting reference run: the rewinder returned
either padded header witnesses satisfying `CompressedHeaderWitnessesValid` for that run's own
`(numSteps, z0, proof)`, or a non-trivial discrete-log relation (`boundaryOutcomeIsDLR`). -/
def boundaryRunExtracted {arity : Nat} {UserH : Type} {pp : PublicParams arity UserH}
    (hGen : ValidNovaCompressionGenerators pp)
    (uPallas : BellaNova.Pallas.Affine) (uVesta : BellaNova.Vesta.Affine)
    (r : BoundaryRun arity pp.shapePrimary.ipaKeySize pp.shapeSecondary.ipaKeySize) : Prop :=
  match r with
  | (some (numSteps, z0, p), some (.boundaryWitnesses rW1 rW2 l_w2)) =>
      CompressedSNARK.CompressedHeaderWitnessesValid pp p numSteps z0 p.zi rW1 rW2 l_w2
  | (some _, some out) => boundaryOutcomeIsDLR hGen uPallas uVesta out
  | _ => False

/-- **Specification of a compression-boundary rewinder family at query budget `Q`** (the conclusion
of Theorem 3.4A as a predicate on a *given* family `rewinder`, indexed only by the two public R1CS
shapes).

* `expectedCalls_le`: on the acceptance game of any `Q`-RO-query prover, the expected number of
  prover/verifier executions (the reference run plus every rerun) is at most
  `162 * (Q + 1) * (5 ^ numRoundsK_primary + 5 ^ numRoundsK_secondary)`, **independent of
  `numSteps`**. The count is in executions of the game; the rewinder's own bookkeeping and the
  final linear algebra are not costed (`ProbComp` carries no running time).
* `extraction_fails_le`: for every valid compression `pp` and any `Q`-RO-query prover, the
  probability that the reference run **accepts and extraction fails** (`¬ boundaryRunExtracted`)
  is at most `compressedSNARKTheorem4ROMError pp Q`. Acceptance and extraction are events of one
  joint experiment (`boundaryExperiment`).

**Quantifier order (load-bearing).** `rewinder` is a parameter of the predicate, so it is fixed
before `pp`, hence before the commitment keys. A rewinder chosen after `pp` could ignore its input
and return a hard-coded non-zero relation on `pp`'s own basis (one always exists in a prime-order
group), which would satisfy `extraction_fails_le` without extracting anything.

**What the predicate does not say.** `boundaryRunExtracted` counts a discrete-log relation as a
successful extraction. The predicate therefore bounds nothing about how often the relation branch
is taken; that probability is a separate, explicit term of `endToEndKnowledgeError`, and for a
group-blind rewinder it is bounded by a discrete-log advantage only when the bases are sampled
inside the experiment (`romExtraction_dlrHit_le_dlogExperiment`). -/
structure CompressionBoundaryRewinderSpec (arity Q : Nat)
    (rewinder : (shapePrimary : R1CSShape VestaFp) → (shapeSecondary : R1CSShape PallasFp) →
      GroupBlindROMRewinder NovaROAns
        (Nat × Vector VestaFp arity × ErasedCompressedSNARK arity)
        (CompressionBoundaryOutcome shapePrimary.ipaKeySize shapeSecondary.ipaKeySize)) : Prop where
  expectedCalls_le : ∀ {UserH : Type} (pp : PublicParams arity UserH)
      (prover : OracleComp (unifSpec + NovaROSpec)
        (Nat × Vector VestaFp arity × CompressedSNARK arity)),
    IsROQueryBound prover Q →
    Rewinding.expectedCalls (runROMExtractionExperiment projNovaROAns
        (compressedSNARKROMGame pp prover) (rewinder pp.shapePrimary pp.shapeSecondary)) ≤
      162 * (Q + 1 : ℝ≥0∞) *
        ((5 : ℝ≥0∞) ^ pp.shapePrimary.numRoundsK + (5 : ℝ≥0∞) ^ pp.shapeSecondary.numRoundsK)
  extraction_fails_le : ∀ {UserH : Type} {pp : PublicParams arity UserH}
      (hGen : ValidNovaCompressionGenerators pp)
      {uPallas : BellaNova.Pallas.Affine} (_hUP : Pallas.IPA.deriveU? = some uPallas)
      {uVesta : BellaNova.Vesta.Affine} (_hUV : Vesta.IPA.deriveU? = some uVesta)
      (prover : OracleComp (unifSpec + NovaROSpec)
        (Nat × Vector VestaFp arity × CompressedSNARK arity)),
    IsROQueryBound prover Q →
    Pr{let r ← boundaryExperiment pp prover (rewinder pp.shapePrimary pp.shapeSecondary)}[
        r.1.isSome ∧ ¬ boundaryRunExtracted hGen uPallas uVesta r] ≤
      compressedSNARKTheorem4ROMError pp Q

/-- **Theorem 3.4A — `CompressedSNARK` Compression-Boundary ROM Knowledge Soundness (`D18`,
`C1`/`C2`, `Finding 1`/`Finding 2`)**: for every arity and query budget `Q` there is a family of
group-blind ROM rewinders, indexed only by the two public R1CS shapes, that satisfies
`CompressionBoundaryRewinderSpec`: for every valid compression `PublicParams pp` and **any**
adaptive `Q`-RO-query prover choosing `(numSteps, z0, p)` (for **arbitrary** `numSteps`), it
discharges `Pallas`/`Vesta` `RelaxedR1CSSNARK` + `RelaxedNIFS` and the off-circuit `Vesta.NIFS`
fold `nifsU2` in the `NovaROSpec` random-oracle model, extracting either valid padded header
witnesses `CompressedHeaderWitnessesValid pp p numSteps z0 p.zi rW1 rW2 l_w2` on the designated
reference proof `p` or a non-zero `DiscreteLogRelation` on `pallasIPABasis` / `vestaIPABasis`.

The statement makes no computational assumption, and it is not by itself a knowledge-soundness
bound: it is silent on how often the relation branch is taken (see
`CompressionBoundaryRewinderSpec`).

This theorem only asserts that a suitable family **exists**. The end-to-end statements below do
not take that family by `Classical.choose`; they are stated for any explicitly given family
together with a proof of its specification, so that the reductions they name (and the
discrete-log term of their bound) are about a rewinder one can inspect. Proving this theorem is
expected to produce such a named family (`I3`). -/
theorem compressedSNARK_compressionBoundary_rom_knowledge_soundness (arity Q : Nat) :
    ∃ rewinder : (shapePrimary : R1CSShape VestaFp) → (shapeSecondary : R1CSShape PallasFp) →
        GroupBlindROMRewinder NovaROAns
          (Nat × Vector VestaFp arity × ErasedCompressedSNARK arity)
          (CompressionBoundaryOutcome shapePrimary.ipaKeySize shapeSecondary.ipaKeySize),
      CompressionBoundaryRewinderSpec arity Q rewinder := by
  let toIntErased : ErasedCompressedSNARK arity → CompositionInternal.ErasedCompressedSNARK arity :=
    fun e =>
      { zi := e.zi, ri1 := e.ri1, ri2 := e.ri2,
        rU1_u := e.rU1_u, rU1_x := e.rU1_x,
        rU2_u := e.rU2_u, rU2_x := e.rU2_x,
        l_u2_x := e.l_u2_x,
        zkPrimU2_u := e.zkPrimU2_u, zkPrimU2_x := e.zkPrimU2_x,
        zkSecU2_u := e.zkSecU2_u, zkSecU2_x := e.zkSecU2_x,
        snarkPrimary := e.snarkPrimary, snarkSecondary := e.snarkSecondary }
  let toIntProj : Nat × Vector VestaFp arity × ErasedCompressedSNARK arity →
      CompositionInternal.BoundaryProj arity :=
    fun (ns, z0, ep) => (ns, z0, toIntErased ep)
  let fromIntOutcome : ∀ {kPrim kSec : Nat},
      CompositionInternal.CompressionBoundaryOutcome kPrim kSec →
      CompressionBoundaryOutcome kPrim kSec
    | _, _, .boundaryWitnesses rW1 rW2 l_w2 => .boundaryWitnesses rW1 rW2 l_w2
    | _, _, .pallasDLR c => .pallasDLR c
    | _, _, .vestaDLR c => .vestaDLR c
  have hGameEq : ∀ {UserH : Type} (pp : PublicParams arity UserH)
      (prover : OracleComp (unifSpec + NovaROSpec)
        (Nat × Vector VestaFp arity × CompressedSNARK arity)),
      ((Option.map fun (full, p1, qs) => (full, toIntProj p1, qs)) <$>
        compressedSNARKROMGame pp prover) =
      CompositionInternal.compressedSNARKROMGame pp prover := by
    intro UserH pp prover
    unfold compressedSNARKROMGame CompositionInternal.compressedSNARKROMGame
    rw [map_bind]; congr 1; funext ⟨numSteps, z0, p⟩
    rw [map_bind]; congr 1; funext ⟨ok, forkQs⟩
    rw [map_pure]
    cases ok <;> rfl
  refine ⟨fun shapePrimary shapeSecondary =>
    CompositionInternal.mapRewinder toIntProj fromIntOutcome
      (CompositionInternal.compressionBoundaryRewinder arity Q shapePrimary shapeSecondary), ?_⟩
  refine ⟨?_, ?_⟩
  · intro UserH pp prover hQ
    rw [CompositionInternal.runROMExtractionExperiment_mapRewinder, hGameEq]
    rw [Rewinding.expectedCalls_eq_lintegral_counter, Functor.map_map]
    change (∫⁻ n : Nat, (n : ℝ≥0∞) ∂𝒟[Prod.snd <$> _]) ≤ _
    rw [← Rewinding.expectedCalls_eq_lintegral_counter]
    exact CompositionInternal.compressionBoundaryRewinder_expectedCalls_le pp prover hQ
  · intro UserH pp hGen uPallas hUP uVesta hUV prover hQ
    unfold boundaryExperiment
    rw [CompositionInternal.runROMExtractionExperiment_mapRewinder, hGameEq,
      CompositionInternal.prEvent_map_eq, CompositionInternal.prEvent_map_eq]
    have hPredEq :
        (fun r : (Option (Nat × Vector VestaFp arity × CompressedSNARK arity) ×
            Option (CompositionInternal.CompressionBoundaryOutcome
              pp.shapePrimary.ipaKeySize pp.shapeSecondary.ipaKeySize)) × Nat =>
          r.1.1.isSome ∧ ¬ boundaryRunExtracted hGen uPallas uVesta (r.1.1, r.1.2.map fromIntOutcome)) =
        (fun r : (Option (Nat × Vector VestaFp arity × CompressedSNARK arity) ×
            Option (CompositionInternal.CompressionBoundaryOutcome
              pp.shapePrimary.ipaKeySize pp.shapeSecondary.ipaKeySize)) × Nat =>
          r.1.1.isSome ∧ ¬ CompositionInternal.boundaryRunExtracted hGen uPallas uVesta r.1) := by
      funext ⟨⟨r1, r2⟩, _⟩
      cases r1 with
      | none => rfl
      | some _ =>
          cases r2 with
          | none => rfl
          | some out =>
              cases out <;> rfl
    have hRes := CompositionInternal.compressionBoundaryRewinder_extraction_fails_le
      (Q := Q) hGen hUP hUV prover hQ
    unfold CompositionInternal.boundaryExperiment at hRes
    rw [CompositionInternal.prEvent_map_eq] at hRes
    simpa only [Function.comp_def, hPredEq, compressedSNARKTheorem4ROMError,
      CompositionInternal.compressedSNARKTheorem4ROMError] using hRes

/-- Validated `CompressedSNARK` compression-boundary bundle `(numSteps, z0, proof, rW1, rW2, l_w2)`
extracted by a compression-boundary rewinder. -/
structure BoundaryHeaderBundle (arity : Nat) where
  numSteps : Nat
  z0 : Vector VestaFp arity
  proof : CompressedSNARK arity
  rW1 : RelaxedR1CSWitness VestaFp
  rW2 : RelaxedR1CSWitness PallasFp
  l_w2 : R1CSWitness PallasFp

/-- The boundary bundle of an extraction run: the reference statement together with the extracted
header witnesses, when the rewinder returned witnesses. -/
def boundaryRunBundle? {arity kPrim kSec : Nat} :
    BoundaryRun arity kPrim kSec → Option (BoundaryHeaderBundle arity)
  | (some (numSteps, z0, p), some (.boundaryWitnesses rW1 rW2 l_w2)) =>
      some ⟨numSteps, z0, p, rW1, rW2, l_w2⟩
  | _ => none

/-- Outcome type of unwinding a boundary bundle against a candidate NIFS extractor `oracle`
(`BellaNovaProofs/Nova/IVC.lean`): a pre-valid witness trace, a Poseidon collision, or a fold claim
that holds (`HoldsPadded`) but that `oracle` did not open (`¬ OpenedPadded`). -/
abbrev BoundaryUnwindOutcome {arity : Nat} {UserH : Type}
    (stepSpec : Spec VestaFp UserH (Vec arity) (Vec arity))
    (pp : PublicParams arity UserH) (oracle : NIFSOpeningOracle)
    (b : BoundaryHeaderBundle arity) : Type :=
  FoldPreTraceOutcome stepSpec pp
    (fun c => c.HoldsPadded pp ∧ ¬ c.OpenedPadded pp (oracle.pallas c))
    (fun c => c.HoldsPadded pp ∧ ¬ c.OpenedPadded pp (oracle.vesta c))
    b.numSteps b.z0 b.proof.zi

/-- Unwind a bundle whose header witnesses are valid (`unwindIVCPadded_oracle_preTrace`). -/
noncomputable def unwindValidBoundaryBundle {arity : Nat} {UserH : Type}
    {stepSpec : Spec VestaFp UserH (Vec arity) (Vec arity)}
    {pp : PublicParams arity UserH}
    (dec : AugmentedDecoder stepSpec pp) (oracle : NIFSOpeningOracle)
    (b : BoundaryHeaderBundle arity)
    (h : CompressedSNARK.CompressedHeaderWitnessesValid pp b.proof b.numSteps b.z0 b.proof.zi
      b.rW1 b.rW2 b.l_w2) :
    BoundaryUnwindOutcome stepSpec pp oracle b :=
  let hdr := (CompressedSNARK.validateIVCHeader_eq_ok_iff pp.digest b.numSteps b.z0
    b.proof.zi b.proof.rU1 b.proof.rU2 b.proof.l_u2 b.proof.ri1 b.proof.ri2).mp h.2.1
  unwindIVCPadded_oracle_preTrace dec oracle
    hdr.step_pos hdr.noWrap hdr.l_u2_x_size hdr.rU1_x_size hdr.rU2_x_size hdr.rU1_u_lt
    hdr.rU1_commW_onCurve hdr.rU1_commE_onCurve hdr.rU2_commW_onCurve hdr.rU2_commE_onCurve
    hdr.l_u2_commW_onCurve hdr.hash_primary hdr.hash_secondary
    h.2.2.1 h.2.2.2.1 h.2.2.2.2

/-- **Deterministic IVC unwinding of a boundary bundle against a candidate NIFS extractor (Nova
Theorem 1, proved core)**: `none` when the bundle's header witnesses are not valid; otherwise the
proved outcome of `unwindIVCPadded_oracle_preTrace`. No hypothesis is placed on `oracle`.

The unwinding does not look at `stepSpec.pre` (the trace it returns is pre-valid), and no value in
it is obtained by `Classical.choose`: every hash preimage is read off the extracted R1CS assignments
by `dec`, every opening is an answer of `oracle`. Its classical steps are case splits on checkable
propositions: the validity of the header witnesses here (commitment openings and R1CS
satisfaction), and, inside `unwindIVCPadded_oracle_preTrace`, equality of hash inputs and validity
of `oracle`'s answers. -/
noncomputable def unwindBoundaryBundle {arity : Nat} {UserH : Type}
    {stepSpec : Spec VestaFp UserH (Vec arity) (Vec arity)}
    {pp : PublicParams arity UserH}
    (dec : AugmentedDecoder stepSpec pp) (oracle : NIFSOpeningOracle)
    (b : BoundaryHeaderBundle arity) :
    Option (BoundaryUnwindOutcome stepSpec pp oracle b) :=
  letI := Classical.propDecidable
  if h : CompressedSNARK.CompressedHeaderWitnessesValid pp b.proof b.numSteps b.z0 b.proof.zi
           b.rW1 b.rW2 b.l_w2 then
    some (unwindValidBoundaryBundle dec oracle b h)
  else
    none

/-- Classification of a bundle-unwinding result used by the probability statements below. -/
inductive BoundaryUnwindKind where
  | noValidBundle
  | preValidTrace
  | primaryCollision
  | secondaryCollision
  | pallasFoldFail (cycle : Nat)
  | vestaFoldFail (cycle : Nat)
  deriving DecidableEq

/-- Classify the unwinding of an extraction run against `oracle`: `noValidBundle` when the
reference run rejected, the rewinder returned no witnesses, or the witnesses are not valid. -/
noncomputable def boundaryUnwindKind {arity : Nat} {UserH : Type}
    {stepSpec : Spec VestaFp UserH (Vec arity) (Vec arity)}
    {pp : PublicParams arity UserH}
    (dec : AugmentedDecoder stepSpec pp)
    (res : BoundaryRun arity pp.shapePrimary.ipaKeySize pp.shapeSecondary.ipaKeySize ×
      NIFSOpeningOracle) : BoundaryUnwindKind :=
  match boundaryRunBundle? res.1 with
  | none => .noValidBundle
  | some b =>
      match unwindBoundaryBundle dec res.2 b with
      | none => .noValidBundle
      | some (.valid _ _) => .preValidTrace
      | some (.primaryCollision ..) => .primaryCollision
      | some (.secondaryCollision ..) => .secondaryCollision
      | some (.pallasFoldFail idx _ _ _) => .pallasFoldFail idx
      | some (.vestaFoldFail idx _ _ _) => .vestaFoldFail idx

/-- **What a `preValidTrace` run certifies (proved)**: the run's reference statement
`(numSteps, z0, proof)` comes with valid padded header witnesses and a
`PreValidStepWitnessTrace stepSpec pp z0 proof.zi trace` of length `numSteps`. -/
theorem exists_preValidTrace_of_boundaryUnwindKind {arity : Nat} {UserH : Type}
    {stepSpec : Spec VestaFp UserH (Vec arity) (Vec arity)}
    {pp : PublicParams arity UserH}
    {dec : AugmentedDecoder stepSpec pp}
    {res : BoundaryRun arity pp.shapePrimary.ipaKeySize pp.shapeSecondary.ipaKeySize ×
      NIFSOpeningOracle}
    (h : boundaryUnwindKind dec res = .preValidTrace) :
    ∃ numSteps z0 p, res.1.1 = some (numSteps, z0, p) ∧
      ∃ trace : StepWitnessTrace arity numSteps,
        PreValidStepWitnessTrace stepSpec pp z0 p.zi trace := by
  obtain ⟨⟨full?, out?⟩, oracle⟩ := res
  unfold boundaryUnwindKind at h
  rcases full? with _ | ⟨numSteps, z0, p⟩
  · cases h
  rcases out? with _ | (⟨rW1, rW2, l_w2⟩ | c | c)
  · cases h
  · refine ⟨numSteps, z0, p, rfl, ?_⟩
    dsimp only [boundaryRunBundle?] at h
    split at h
    · cases h
    · next trace htrace _ => exact ⟨trace, htrace⟩
    all_goals cases h
  · cases h
  · cases h

/-- **`preValidTrace` runs with a valid initial state are true statements (proved)**: if
`stepSpec.pre z0` holds and the step relation preserves the precondition, the trace is a
`ValidStepWitnessTrace` and the statement `StepChain stepSpec.post numSteps z0 proof.zi` holds. -/
theorem stepChain_of_boundaryUnwindKind {arity : Nat} {UserH : Type}
    {stepSpec : Spec VestaFp UserH (Vec arity) (Vec arity)}
    {pp : PublicParams arity UserH}
    {dec : AugmentedDecoder stepSpec pp}
    (hPrePres : ∀ z z', stepSpec.pre z → stepSpec.post z z' → stepSpec.pre z')
    {res : BoundaryRun arity pp.shapePrimary.ipaKeySize pp.shapeSecondary.ipaKeySize ×
      NIFSOpeningOracle}
    (h : boundaryUnwindKind dec res = .preValidTrace) :
    ∃ numSteps z0 p, res.1.1 = some (numSteps, z0, p) ∧
      (stepSpec.pre z0 →
        (∃ trace : StepWitnessTrace arity numSteps,
          ValidStepWitnessTrace stepSpec pp z0 p.zi trace) ∧
        StepChain stepSpec.post numSteps z0 p.zi) := by
  obtain ⟨numSteps, z0, p, hres, trace, htrace⟩ := exists_preValidTrace_of_boundaryUnwindKind h
  exact ⟨numSteps, z0, p, hres, fun hPre0 =>
    ⟨⟨trace, htrace.toValid hPre0 hPrePres⟩, (htrace.toValid hPre0 hPrePres).toStepChain⟩⟩

/-- **Per-Fold NIFS Knowledge-Soundness Hypothesis for an Extraction Experiment (`C2`, `Finding 3`,
Nova Assumption behind Theorem 1)**.

Nova's IVC proof assumes that the folding scheme, with its in-circuit challenge instantiated by a
concrete hash, is knowledge sound: every efficient folding adversary has an efficient
(non-black-box) extractor that shares its coins. `run` models that data for the adversaries that
arise when the boundary bundle of a `distRun`-distributed extraction run is unwound: it samples the
run **together with** a candidate opening extractor `oracle : NIFSOpeningOracle` (`marginal_eq`
pins the marginal of the run).

`pallas_err j` / `vesta_err j` bound, for each IVC cycle `j`, the probability that unwinding reaches
cycle `j` and stops there because the cycle-`j` fold claim **holds** (the native NIFS verifier
accepted and the folded instance is opened) yet `oracle` does not open its two inputs. That event
is the knowledge-soundness failure of the depth-`j` folding adversary induced by `run` (its claim
is a function of the bundle and of `oracle`'s answers at cycles `> j`), with `oracle` as its
coin-sharing extractor — one NIFS knowledge-soundness instance per fold, as in the paper.

Everything else about IVC soundness (the hash chain, the step relation) is **proved** in
`unwindIVCPadded_oracle_preTrace` from the soundness of the decoder `dec`, not assumed.

**Limits of this hypothesis (read before instantiating).**
* It is a record of data, not a proposition, and it is **always inhabited at `ε_nifs = 1`** (pair
  the run with any oracle). It has content only for small `ε_nifs`.
* It carries **no efficiency constraint** on `run`: `ProbComp` has no running time. The paper's
  assumption gives an *efficient* extractor for every *efficient* adversary; an inhabitant whose
  `oracle` is not efficiently computable from the run's coins satisfies this record but makes the
  collision-resistance reductions `crPrimOfEndToEnd` / `crSecOfEndToEnd` built from `run`
  inefficient, and a bound in terms of their advantage is then not a security bound. Whoever
  supplies the hypothesis is responsible for the efficiency of `run`.
* It is an assumption about the *non-interactive, concrete-hash* folding scheme. It does not follow
  from the random-oracle statements `pallas_nifs_rom_knowledge_soundness` /
  `vesta_nifs_rom_knowledge_soundness`: the in-circuit challenge is a Poseidon hash evaluated by
  the circuit, not a random-oracle call (this is the heuristic step of the Nova paper). -/
structure IVCNIFSKnowledgeAssumption {arity : Nat} {UserH : Type}
    {stepSpec : Spec VestaFp UserH (Vec arity) (Vec arity)}
    {pp : PublicParams arity UserH}
    (dec : AugmentedDecoder stepSpec pp)
    (distRun : ProbComp
      (BoundaryRun arity pp.shapePrimary.ipaKeySize pp.shapeSecondary.ipaKeySize))
    (ε_nifs : ℝ≥0∞) : Type where
  run : ProbComp (BoundaryRun arity pp.shapePrimary.ipaKeySize pp.shapeSecondary.ipaKeySize ×
    NIFSOpeningOracle)
  marginal_eq : (Prod.fst <$> run) =ᵈ distRun
  pallas_err : ∀ j : Nat,
    Pr{let res ← run}[boundaryUnwindKind dec res = .pallasFoldFail j] ≤ ε_nifs
  vesta_err : ∀ j : Nat,
    Pr{let res ← run}[boundaryUnwindKind dec res = .vestaFoldFail j] ≤ ε_nifs

/-- **Nova Theorem 1 (constant-depth composition)**: under the per-fold hypothesis, unwinding a
bundle of depth at most `N` stops at an unopened fold claim with probability at most `2 * N * ε_nifs`
(at most `N` Pallas folds and `N - 1` Vesta folds, each failing with probability `≤ ε_nifs`). The
bound is linear in the depth bound `N`; `N` must be fixed in advance, as in the paper. -/
private lemma boundaryUnwindKind_foldFail_bounds {arity : Nat} {UserH : Type}
    {stepSpec : Spec VestaFp UserH (Vec arity) (Vec arity)}
    {pp : PublicParams arity UserH}
    {dec : AugmentedDecoder stepSpec pp}
    {res : BoundaryRun arity pp.shapePrimary.ipaKeySize pp.shapeSecondary.ipaKeySize ×
      NIFSOpeningOracle}
    {N j : Nat}
    (hDepth : ∃ s, res.1.1 = some s ∧ s.1 ≤ N)
    (hFail : boundaryUnwindKind dec res = .pallasFoldFail j ∨
      boundaryUnwindKind dec res = .vestaFoldFail j) :
    j ∈ Finset.Icc 1 N := by
  rcases hDepth with ⟨s, hs, hsN⟩
  dsimp only [boundaryUnwindKind] at hFail
  cases hb : boundaryRunBundle? res.1 with
  | none =>
      rcases hFail with h | h <;> simp [hb] at h
  | some b =>
      have hb_num : b.numSteps ≤ N := by
        rcases res with ⟨⟨_ | ⟨numSteps, z0, p⟩, _ | (⟨rW1, rW2, l_w2⟩ | _ | _)⟩, oracle⟩ <;>
          simp [boundaryRunBundle?] at hb
        subst hb
        simp only [Option.some.injEq] at hs
        simpa [← hs] using hsN
      cases hu : unwindBoundaryBundle dec res.2 b with
      | none =>
          rcases hFail with h | h <;> simp [hb, hu] at h
      | some out =>
          rcases out with ⟨_, _⟩ | ⟨idx, hidx, _, _, _⟩ | ⟨idx, hidx, _, _, _⟩ |
            ⟨idx, hidx, _, _⟩ | ⟨idx, hidx, _, _⟩
          · rcases hFail with h | h <;> simp [hb, hu] at h
          · rcases hFail with h | h <;> simp [hb, hu] at h
          · rcases hFail with h | h <;> simp [hb, hu] at h
          · rcases hFail with h | h
            · simp [hb, hu] at h
              subst h
              exact Finset.mem_Icc.mpr ⟨hidx.1, le_trans hidx.2 hb_num⟩
            · simp [hb, hu] at h
          · rcases hFail with h | h
            · simp [hb, hu] at h
            · simp [hb, hu] at h
              subst h
              exact Finset.mem_Icc.mpr ⟨hidx.1, le_trans hidx.2 hb_num⟩

theorem ivc_unwinding_foldFail_le {arity : Nat} {UserH : Type}
    {stepSpec : Spec VestaFp UserH (Vec arity) (Vec arity)}
    {pp : PublicParams arity UserH}
    {dec : AugmentedDecoder stepSpec pp}
    {distRun : ProbComp
      (BoundaryRun arity pp.shapePrimary.ipaKeySize pp.shapeSecondary.ipaKeySize)}
    {ε_nifs : ℝ≥0∞}
    (hNIFS : IVCNIFSKnowledgeAssumption dec distRun ε_nifs) (N : Nat) :
    Pr{let res ← hNIFS.run}[
      (∃ s, res.1.1 = some s ∧ s.1 ≤ N) ∧
      ∃ j, boundaryUnwindKind dec res = .pallasFoldFail j ∨
           boundaryUnwindKind dec res = .vestaFoldFail j] ≤
      2 * (N : ℝ≥0∞) * ε_nifs := by
  refine le_trans (prEvent_mono hNIFS.run _
      (fun res => ∃ j ∈ Finset.Icc 1 N,
        boundaryUnwindKind dec res = .pallasFoldFail j ∨
        boundaryUnwindKind dec res = .vestaFoldFail j)
      fun res hres => ?_) ?_
  · rcases hres with ⟨hDepth, j, hFail⟩
    exact ⟨j, boundaryUnwindKind_foldFail_bounds hDepth hFail, hFail⟩
  refine le_trans (prEvent_exists_finset_le (Finset.Icc 1 N) hNIFS.run _) ?_
  calc ∑ j ∈ Finset.Icc 1 N,
        Pr{let res ← hNIFS.run}[
          boundaryUnwindKind dec res = .pallasFoldFail j ∨
          boundaryUnwindKind dec res = .vestaFoldFail j]
      ≤ ∑ _j ∈ Finset.Icc 1 N, (ε_nifs + ε_nifs) := by
          refine Finset.sum_le_sum fun j _ => ?_
          exact le_trans (prEvent_or_le hNIFS.run _ _)
            (add_le_add (hNIFS.pallas_err j) (hNIFS.vesta_err j))
    _ = 2 * (N : ℝ≥0∞) * ε_nifs := by
          simp only [Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul]
          ring

/-- Explicit Primary Poseidon `CollisionResistance.CRAdversary` reduction induced by an
`IVCNIFSKnowledgeAssumption` (`crPrimOfEndToEnd`): outputs the Primary IVC-hash collision found by
unwinding, when there is one. It is the composition of `hNIFS.run`, the decoder `dec` and the
(choice-free) unwinding, so it is an algorithm exactly when `hNIFS.run` and `dec` are. -/
noncomputable def crPrimOfEndToEnd {arity : Nat} {UserH : Type}
    {stepSpec : Spec VestaFp UserH (Vec arity) (Vec arity)}
    {pp : PublicParams arity UserH}
    {dec : AugmentedDecoder stepSpec pp}
    {distRun : ProbComp
      (BoundaryRun arity pp.shapePrimary.ipaKeySize pp.shapeSecondary.ipaKeySize)}
    {ε_nifs : ℝ≥0∞}
    (hNIFS : IVCNIFSKnowledgeAssumption dec distRun ε_nifs) :
    CollisionResistance.CRAdversary (IVCStateHashInput arity 2 4 VestaFp) :=
  show ProbComp (IVCStateHashInput arity 2 4 VestaFp × IVCStateHashInput arity 2 4 VestaFp) from do
    let res ← hNIFS.run
    let dummy := defaultIVCStateHashInput (F := VestaFp) arity 2 4
    pure (match boundaryRunBundle? res.1 with
      | some b =>
          (match unwindBoundaryBundle dec res.2 b with
           | some (.primaryCollision _ _ expected extracted _) => (expected, extracted)
           | _ => (dummy, dummy))
      | none => (dummy, dummy))

/-- Explicit Secondary Poseidon `CollisionResistance.CRAdversary` reduction induced by an
`IVCNIFSKnowledgeAssumption` (`crSecOfEndToEnd`). -/
noncomputable def crSecOfEndToEnd {arity : Nat} {UserH : Type}
    {stepSpec : Spec VestaFp UserH (Vec arity) (Vec arity)}
    {pp : PublicParams arity UserH}
    {dec : AugmentedDecoder stepSpec pp}
    {distRun : ProbComp
      (BoundaryRun arity pp.shapePrimary.ipaKeySize pp.shapeSecondary.ipaKeySize)}
    {ε_nifs : ℝ≥0∞}
    (hNIFS : IVCNIFSKnowledgeAssumption dec distRun ε_nifs) :
    CollisionResistance.CRAdversary (IVCStateHashInput 0 2 4 PallasFp) :=
  show ProbComp (IVCStateHashInput 0 2 4 PallasFp × IVCStateHashInput 0 2 4 PallasFp) from do
    let res ← hNIFS.run
    let dummy := defaultIVCStateHashInput (F := PallasFp) 0 2 4
    pure (match boundaryRunBundle? res.1 with
      | some b =>
          (match unwindBoundaryBundle dec res.2 b with
           | some (.secondaryCollision _ _ expected extracted _) => (expected, extracted)
           | _ => (dummy, dummy))
      | none => (dummy, dummy))

/-- Cryptographic error of the end-to-end theorems, for an explicitly given rewinder family:
compression-layer ROM error, `2 * N` NIFS knowledge errors, the probability that the extraction
experiment outputs a non-trivial discrete-log relation on `pp`'s **fixed** IPA bases, and the
Poseidon collision-resistance advantages of the two explicit reductions.

The discrete-log term is a probability about the concrete `pp`, not an advantage against a sampled
instance. When the commitment keys `(ckPrimary, ckSecondary)` are sampled uniformly with the fixed
IPA generators `(uPallas, uVesta)` as base generators, `compressedSNARK_sampledBasis_dlr_le_dlog`
bounds the combined Pallas and Vesta relation-hit probability directly by `DiffieHellman.dlogExperiment`
(`D29`, `Q5`). -/
noncomputable def endToEndKnowledgeError {arity : Nat} {UserH : Type}
    {stepSpec : Spec VestaFp UserH (Vec arity) (Vec arity)}
    {pp : PublicParams arity UserH}
    {dec : AugmentedDecoder stepSpec pp}
    (hGen : ValidNovaCompressionGenerators pp)
    (uPallas : BellaNova.Pallas.Affine) (uVesta : BellaNova.Vesta.Affine) (Q N : Nat)
    (prover : OracleComp (unifSpec + NovaROSpec)
      (Nat × Vector VestaFp arity × CompressedSNARK arity))
    (rewinder : GroupBlindROMRewinder NovaROAns
      (Nat × Vector VestaFp arity × ErasedCompressedSNARK arity)
      (CompressionBoundaryOutcome pp.shapePrimary.ipaKeySize pp.shapeSecondary.ipaKeySize))
    {ε_nifs : ℝ≥0∞}
    (hNIFS : IVCNIFSKnowledgeAssumption dec (boundaryExperiment pp prover rewinder) ε_nifs) :
    ℝ≥0∞ :=
  compressedSNARKTheorem4ROMError pp Q + 2 * (N : ℝ≥0∞) * ε_nifs +
  Pr{let r ← boundaryExperiment pp prover rewinder}[
    ∃ out, r.2 = some out ∧ boundaryOutcomeIsDLR hGen uPallas uVesta out] +
  CollisionResistance.crAdvantage primaryIVCHashVal (crPrimOfEndToEnd hNIFS) +
  CollisionResistance.crAdvantage secondaryIVCHashVal (crSecOfEndToEnd hNIFS)

/-- **Theorem 3.4B — End-to-End Depth-`N` `CompressedSNARK` Witness-Trace Knowledge Soundness
(Nova Theorems 1 + 4, `D18`, `G1`/`Finding 5`, `C2`/`Finding 3`)**: composes a compression-boundary
rewinder family satisfying `CompressionBoundaryRewinderSpec` (Theorem 3.4A), the proved
deterministic IVC unwinding (`unwindIVCPadded_oracle_preTrace`), the per-fold NIFS hypothesis
(`IVCNIFSKnowledgeAssumption`, via `ivc_unwinding_foldFail_le`) and the explicit Poseidon collision
reductions.

For any adaptive `Q`-RO-query prover choosing `(numSteps, z0, p)`: in the experiment `hNIFS.run`
(the extraction experiment coupled with the NIFS opening extractor), the probability that the
reference run **accepts with `numSteps ≤ N` and no pre-valid witness trace is extracted for that
same run** is at most `endToEndKnowledgeError`.

* The reference marginal of the experiment is the real verifier's acceptance experiment
  (`boundaryExperiment_reference_marginal` and `hNIFS.marginal_eq`), so this is a bound on real
  acceptance without extraction.
* The extracted object is a `PreValidStepWitnessTrace` (`exists_preValidTrace_of_boundaryUnwindKind`):
  per cycle, satisfied Primary and Secondary augmented R1CS instances bound to `(j + 1, z0, zOut)`
  by the IVC hashes, with `stepSpec.pre zIn → stepSpec.post zIn zOut`. When `stepSpec.pre z0` holds
  and the step relation preserves the precondition it is a `ValidStepWitnessTrace` and the
  statement is true (`stepChain_of_boundaryUnwindKind`). The trace does not decode the step
  circuit's advice or bind the R1CS wires to `zIn` positionally; see `ValidStepWitnessTrace`.
* The compiled-circuit hypotheses enter only through `dec`: `AugmentedDecoder.ofChoice hComp hStep`
  is a decoder for every compiled `pp` and lawful step circuit, at the price of collision reductions
  that are not algorithms; a decoder reading the circuit's advice wires makes them algorithms
  (`Q2`).
* Cost is stated in `CompressionBoundaryRewinderSpec.expectedCalls_le`, in game executions. The
  unwinding makes one `oracle` call per fold (at most `2 * N`). -/
theorem compressedSNARK_endToEnd_knowledge_soundness
    {arity : Nat} {UserH : Type}
    {stepSpec : Spec VestaFp UserH (Vec arity) (Vec arity)}
    {pp : PublicParams arity UserH}
    (dec : AugmentedDecoder stepSpec pp)
    (hGen : ValidNovaCompressionGenerators pp)
    {uPallas : BellaNova.Pallas.Affine} (_hUP : Pallas.IPA.deriveU? = some uPallas)
    {uVesta : BellaNova.Vesta.Affine} (_hUV : Vesta.IPA.deriveU? = some uVesta)
    (Q N : Nat)
    {rewinder : (shapePrimary : R1CSShape VestaFp) → (shapeSecondary : R1CSShape PallasFp) →
      GroupBlindROMRewinder NovaROAns
        (Nat × Vector VestaFp arity × ErasedCompressedSNARK arity)
        (CompressionBoundaryOutcome shapePrimary.ipaKeySize shapeSecondary.ipaKeySize)}
    (_hRew : CompressionBoundaryRewinderSpec arity Q rewinder)
    (prover : OracleComp (unifSpec + NovaROSpec)
      (Nat × Vector VestaFp arity × CompressedSNARK arity))
    (_hQ : IsROQueryBound prover Q)
    {ε_nifs : ℝ≥0∞}
    (hNIFS : IVCNIFSKnowledgeAssumption dec
      (boundaryExperiment pp prover (rewinder pp.shapePrimary pp.shapeSecondary)) ε_nifs) :
    Pr{let res ← hNIFS.run}[
        (∃ s, res.1.1 = some s ∧ s.1 ≤ N) ∧ boundaryUnwindKind dec res ≠ .preValidTrace] ≤
      endToEndKnowledgeError hGen uPallas uVesta Q N prover
        (rewinder pp.shapePrimary pp.shapeSecondary) hNIFS := by
  have hDet :
      Pr{let res ← hNIFS.run}[
          (∃ s, res.1.1 = some s ∧ s.1 ≤ N) ∧ boundaryUnwindKind dec res ≠ .preValidTrace] ≤
        Pr{let res ← hNIFS.run}[res.1.1.isSome ∧ ¬ boundaryRunExtracted hGen uPallas uVesta res.1] +
        Pr{let res ← hNIFS.run}[
          ∃ out, res.1.2 = some out ∧ boundaryOutcomeIsDLR hGen uPallas uVesta out] +
        Pr{let res ← hNIFS.run}[
          (∃ s, res.1.1 = some s ∧ s.1 ≤ N) ∧
          ∃ j, boundaryUnwindKind dec res = .pallasFoldFail j ∨
               boundaryUnwindKind dec res = .vestaFoldFail j] +
        Pr{let res ← hNIFS.run}[boundaryUnwindKind dec res = .primaryCollision] +
        Pr{let res ← hNIFS.run}[boundaryUnwindKind dec res = .secondaryCollision] := by
    refine le_trans (prEvent_mono hNIFS.run _
      (fun res =>
        ((((res.1.1.isSome ∧ ¬ boundaryRunExtracted hGen uPallas uVesta res.1) ∨
           (∃ out, res.1.2 = some out ∧ boundaryOutcomeIsDLR hGen uPallas uVesta out)) ∨
          ((∃ s, res.1.1 = some s ∧ s.1 ≤ N) ∧
            ∃ j, boundaryUnwindKind dec res = .pallasFoldFail j ∨
                 boundaryUnwindKind dec res = .vestaFoldFail j)) ∨
         boundaryUnwindKind dec res = .primaryCollision) ∨
        boundaryUnwindKind dec res = .secondaryCollision)
      fun res hres => ?_) ?_
    · rcases hres with ⟨⟨s, hs, hsN⟩, hNe⟩
      have hIsSome : res.1.1.isSome = true := by simp [hs]
      cases hk : boundaryUnwindKind dec res with
      | preValidTrace => exact absurd hk hNe
      | noValidBundle =>
          by_cases hExt : boundaryRunExtracted hGen uPallas uVesta res.1
          · left; left; left; right
            rcases res with ⟨⟨_ | s', _ | out⟩, oracle⟩
            · simp at hs
            · simp at hs
            · simp [boundaryRunExtracted] at hExt
            · simp only [Option.some.injEq] at hs
              subst hs
              cases out with
              | boundaryWitnesses rW1 rW2 l_w2 =>
                  simp only [boundaryRunExtracted] at hExt
                  dsimp only [boundaryUnwindKind, boundaryRunBundle?] at hk
                  cases hU : unwindBoundaryBundle dec oracle
                    ⟨s'.1, s'.2.1, s'.2.2, rW1, rW2, l_w2⟩ with
                  | none => simp [unwindBoundaryBundle, hExt] at hU
                  | some out =>
                      rw [hU] at hk
                      cases out <;> cases hk
              | pallasDLR c =>
                  simp only [boundaryRunExtracted] at hExt
                  exact ⟨_, rfl, hExt⟩
              | vestaDLR c =>
                  simp only [boundaryRunExtracted] at hExt
                  exact ⟨_, rfl, hExt⟩
          · exact Or.inl (Or.inl (Or.inl (Or.inl ⟨hIsSome, hExt⟩)))
      | primaryCollision => exact Or.inl (Or.inr rfl)
      | secondaryCollision => exact Or.inr rfl
      | pallasFoldFail j => exact Or.inl (Or.inl (Or.inr ⟨⟨s, hs, hsN⟩, j, Or.inl rfl⟩))
      | vestaFoldFail j => exact Or.inl (Or.inl (Or.inr ⟨⟨s, hs, hsN⟩, j, Or.inr rfl⟩))
    refine le_trans (prEvent_or_le _ _ _) (add_le_add ?_ le_rfl)
    refine le_trans (prEvent_or_le _ _ _) (add_le_add ?_ le_rfl)
    refine le_trans (prEvent_or_le _ _ _) (add_le_add ?_ le_rfl)
    exact prEvent_or_le _ _ _
  have h1 : Pr{let res ← hNIFS.run}[res.1.1.isSome ∧ ¬ boundaryRunExtracted hGen uPallas uVesta res.1] ≤
      compressedSNARKTheorem4ROMError pp Q := by
    have hm := EvalDistEq.prEvent_eq hNIFS.marginal_eq
      (fun r => r.1.isSome ∧ ¬ boundaryRunExtracted hGen uPallas uVesta r)
    simp only [prEvent_norm] at hm
    rw [hm]
    exact _hRew.extraction_fails_le hGen _hUP _hUV prover _hQ
  have h2 : Pr{let res ← hNIFS.run}[
        ∃ out, res.1.2 = some out ∧ boundaryOutcomeIsDLR hGen uPallas uVesta out] =
      Pr{let r ← boundaryExperiment pp prover (rewinder pp.shapePrimary pp.shapeSecondary)}[
        ∃ out, r.2 = some out ∧ boundaryOutcomeIsDLR hGen uPallas uVesta out] := by
    have hm := EvalDistEq.prEvent_eq hNIFS.marginal_eq
      (fun r => ∃ out, r.2 = some out ∧ boundaryOutcomeIsDLR hGen uPallas uVesta out)
    simpa [prEvent_norm] using hm
  have h3 : Pr{let res ← hNIFS.run}[
        (∃ s, res.1.1 = some s ∧ s.1 ≤ N) ∧
        ∃ j, boundaryUnwindKind dec res = .pallasFoldFail j ∨
             boundaryUnwindKind dec res = .vestaFoldFail j] ≤
      2 * (N : ℝ≥0∞) * ε_nifs :=
    ivc_unwinding_foldFail_le hNIFS N
  have h4 : Pr{let res ← hNIFS.run}[boundaryUnwindKind dec res = .primaryCollision] ≤
      CollisionResistance.crAdvantage primaryIVCHashVal (crPrimOfEndToEnd hNIFS) := by
    simp only [CollisionResistance.crAdvantage, CollisionResistance.crExperiment, crPrimOfEndToEnd,
      ← prEvent_eq_evalDist_singleton, prEvent_norm]
    refine prEvent_mono _ _ _ fun res hres => ?_
    dsimp only [boundaryUnwindKind] at hres
    cases hb : boundaryRunBundle? res.1 with
    | none => simp [hb] at hres
    | some b =>
        cases hu : unwindBoundaryBundle dec res.2 b with
        | none => simp [hb, hu] at hres
        | some out =>
            cases out with
            | primaryCollision _ _ expected extracted hcoll =>
                simpa [hb, hu, PrimaryHashCollision] using hcoll
            | _ => simp [hb, hu] at hres
  have h5 : Pr{let res ← hNIFS.run}[boundaryUnwindKind dec res = .secondaryCollision] ≤
      CollisionResistance.crAdvantage secondaryIVCHashVal (crSecOfEndToEnd hNIFS) := by
    simp only [CollisionResistance.crAdvantage, CollisionResistance.crExperiment, crSecOfEndToEnd,
      ← prEvent_eq_evalDist_singleton, prEvent_norm]
    refine prEvent_mono _ _ _ fun res hres => ?_
    dsimp only [boundaryUnwindKind] at hres
    cases hb : boundaryRunBundle? res.1 with
    | none => simp [hb] at hres
    | some b =>
        cases hu : unwindBoundaryBundle dec res.2 b with
        | none => simp [hb, hu] at hres
        | some out =>
            cases out with
            | secondaryCollision _ _ expected extracted hcoll =>
                simpa [hb, hu, SecondaryHashCollision] using hcoll
            | _ => simp [hb, hu] at hres
  calc Pr{let res ← hNIFS.run}[
          (∃ s, res.1.1 = some s ∧ s.1 ≤ N) ∧ boundaryUnwindKind dec res ≠ .preValidTrace]
      ≤ _ := hDet
    _ ≤ compressedSNARKTheorem4ROMError pp Q +
          Pr{let r ← boundaryExperiment pp prover (rewinder pp.shapePrimary pp.shapeSecondary)}[
            ∃ out, r.2 = some out ∧ boundaryOutcomeIsDLR hGen uPallas uVesta out] +
          2 * (N : ℝ≥0∞) * ε_nifs +
          CollisionResistance.crAdvantage primaryIVCHashVal (crPrimOfEndToEnd hNIFS) +
          CollisionResistance.crAdvantage secondaryIVCHashVal (crSecOfEndToEnd hNIFS) := by
        rw [h2]
        exact add_le_add (add_le_add (add_le_add (add_le_add h1 le_rfl) h3) h4) h5
    _ = endToEndKnowledgeError hGen uPallas uVesta Q N prover
          (rewinder pp.shapePrimary pp.shapeSecondary) hNIFS := by
        dsimp only [endToEndKnowledgeError]
        ring

/-- **Relational Soundness Corollary of Theorem 3.4B (`StepChain`)**: in the **real** acceptance
experiment, the probability that the verifier accepts a statement `(numSteps, z0, p.zi)` with
`numSteps ≤ N`, a valid initial state `stepSpec.pre z0`, and **no** `numSteps`-step chain of
`stepSpec.post` from `z0` to `p.zi` is at most `endToEndKnowledgeError`.

The depth bound, the precondition and falsity of the statement are events on the accepted
statement; the game does not decide them, and the NIFS hypothesis is the one of Theorem 3.4B (for
the prover's own, unfiltered extraction experiment). -/
theorem compressedSNARK_endToEnd_soundness
    {arity : Nat} {UserH : Type}
    {stepSpec : Spec VestaFp UserH (Vec arity) (Vec arity)}
    {pp : PublicParams arity UserH}
    (dec : AugmentedDecoder stepSpec pp)
    (hPrePres : ∀ z z', stepSpec.pre z → stepSpec.post z z' → stepSpec.pre z')
    (hGen : ValidNovaCompressionGenerators pp)
    {uPallas : BellaNova.Pallas.Affine} (_hUP : Pallas.IPA.deriveU? = some uPallas)
    {uVesta : BellaNova.Vesta.Affine} (_hUV : Vesta.IPA.deriveU? = some uVesta)
    (Q N : Nat)
    {rewinder : (shapePrimary : R1CSShape VestaFp) → (shapeSecondary : R1CSShape PallasFp) →
      GroupBlindROMRewinder NovaROAns
        (Nat × Vector VestaFp arity × ErasedCompressedSNARK arity)
        (CompressionBoundaryOutcome shapePrimary.ipaKeySize shapeSecondary.ipaKeySize)}
    (_hRew : CompressionBoundaryRewinderSpec arity Q rewinder)
    (prover : OracleComp (unifSpec + NovaROSpec)
      (Nat × Vector VestaFp arity × CompressedSNARK arity))
    (_hQ : IsROQueryBound prover Q)
    {ε_nifs : ℝ≥0∞}
    (hNIFS : IVCNIFSKnowledgeAssumption dec
      (boundaryExperiment pp prover (rewinder pp.shapePrimary pp.shapeSecondary)) ε_nifs) :
    Pr{let x ← runCompressedSNARKROMGame pp prover}[
        ∃ numSteps z0 p, x = some (numSteps, z0, p) ∧ numSteps ≤ N ∧ stepSpec.pre z0 ∧
          ¬ StepChain stepSpec.post numSteps z0 p.zi] ≤
      endToEndKnowledgeError hGen uPallas uVesta Q N prover
        (rewinder pp.shapePrimary pp.shapeSecondary) hNIFS := by
  have hMarg :
      (fun res => res.1.1) <$> hNIFS.run =ᵈ runCompressedSNARKROMGame pp prover := by
    have h1 := EvalDistEq.map hNIFS.marginal_eq Prod.fst
    have h2 := boundaryExperiment_reference_marginal pp prover (rewinder pp.shapePrimary pp.shapeSecondary)
    simpa [Functor.map_map] using h1.trans h2
  rw [← hMarg.prEvent_eq]
  simp only [prEvent_norm]
  refine le_trans (prEvent_mono _ _ _ fun res hres => ?_)
    (compressedSNARK_endToEnd_knowledge_soundness dec hGen _hUP _hUV Q N _hRew prover _hQ hNIFS)
  rcases hres with ⟨numSteps, z0, p, hs, hsN, hPre0, hNotChain⟩
  refine ⟨⟨(numSteps, z0, p), hs, hsN⟩, fun hKind => ?_⟩
  obtain ⟨numSteps', z0', p', hs', hChain⟩ := stepChain_of_boundaryUnwindKind hPrePres hKind
  rw [hs] at hs'
  cases hs'
  exact hNotChain (hChain hPre0).2

/-- **Trivial-Precondition Paper-Parity Corollary (`D30`, `Q6`)**: when `stepSpec.pre` holds
unconditionally (`∀ z, stepSpec.pre z`, e.g. `stepSpec.pre := fun _ => True`), the precondition
and preservation hypotheses of `compressedSNARK_endToEnd_soundness` drop away, yielding the
direct Nova paper statement for `StepChain stepSpec.post`. -/
theorem compressedSNARK_endToEnd_soundness_trivialPre
    {arity : Nat} {UserH : Type}
    {stepSpec : Spec VestaFp UserH (Vec arity) (Vec arity)}
    (hPreTrue : ∀ z, stepSpec.pre z)
    {pp : PublicParams arity UserH}
    (dec : AugmentedDecoder stepSpec pp)
    (hGen : ValidNovaCompressionGenerators pp)
    {uPallas : BellaNova.Pallas.Affine} (hUP : Pallas.IPA.deriveU? = some uPallas)
    {uVesta : BellaNova.Vesta.Affine} (hUV : Vesta.IPA.deriveU? = some uVesta)
    (Q N : Nat)
    {rewinder : (shapePrimary : R1CSShape VestaFp) → (shapeSecondary : R1CSShape PallasFp) →
      GroupBlindROMRewinder NovaROAns
        (Nat × Vector VestaFp arity × ErasedCompressedSNARK arity)
        (CompressionBoundaryOutcome shapePrimary.ipaKeySize shapeSecondary.ipaKeySize)}
    (hRew : CompressionBoundaryRewinderSpec arity Q rewinder)
    (prover : OracleComp (unifSpec + NovaROSpec)
      (Nat × Vector VestaFp arity × CompressedSNARK arity))
    (hQ : IsROQueryBound prover Q)
    {ε_nifs : ℝ≥0∞}
    (hNIFS : IVCNIFSKnowledgeAssumption dec
      (boundaryExperiment pp prover (rewinder pp.shapePrimary pp.shapeSecondary)) ε_nifs) :
    Pr{let x ← runCompressedSNARKROMGame pp prover}[
        ∃ numSteps z0 p, x = some (numSteps, z0, p) ∧ numSteps ≤ N ∧
          ¬ StepChain stepSpec.post numSteps z0 p.zi] ≤
      endToEndKnowledgeError hGen uPallas uVesta Q N prover
        (rewinder pp.shapePrimary pp.shapeSecondary) hNIFS := by
  have h := compressedSNARK_endToEnd_soundness dec (fun _ z' _ _ => hPreTrue z')
    hGen hUP hUV Q N hRew prover hQ hNIFS
  simpa [hPreTrue] using h

/-- Build a `Pallas.GeneratorParams` (with matching `packedBases`) from a Weierstrass IPA basis
`Option (Fin k) ⊕ Unit → Pallas.PallasCurve` (`D29`). -/
noncomputable def pallasKeyFromBasis {k : Nat}
    (basis : Option (Fin k) ⊕ Unit → Pallas.PallasCurve) : BellaNova.Pallas.GeneratorParams :=
  BellaNova.Pallas.GeneratorParams.ofGens
    (Array.ofFn fun i : Fin k => BellaNova.Pallas.Affine.ofWeierstrass (basis (.inl (some i))))
    (BellaNova.Pallas.Affine.ofWeierstrass (basis (.inl none)))

/-- Build a `Vesta.GeneratorParams` (with matching `packedBases`) from a Weierstrass IPA basis
`Option (Fin k) ⊕ Unit → Vesta.VestaCurve` (`D29`). -/
noncomputable def vestaKeyFromBasis {k : Nat}
    (basis : Option (Fin k) ⊕ Unit → Vesta.VestaCurve) : BellaNova.Vesta.GeneratorParams :=
  BellaNova.Vesta.GeneratorParams.ofGens
    (Array.ofFn fun i : Fin k => BellaNova.Vesta.Affine.ofWeierstrass (basis (.inl (some i))))
    (BellaNova.Vesta.Affine.ofWeierstrass (basis (.inl none)))

/-- Replace `pp0`'s commitment keys `(ckPrimary, ckSecondary)` via `PublicParams.fromComponents`
with keys constructed from sampled Pallas and Vesta bases (falling back to `pp0` only if `pp0`
itself fails `fromComponents`, which never occurs for valid compression parameters) (`D29`). -/
noncomputable def publicParamsWithSampledBases {arity : Nat} {UserH : Type}
    (pp0 : PublicParams arity UserH)
    (basisP : Option (Fin pp0.shapePrimary.ipaKeySize) ⊕ Unit → Pallas.PallasCurve)
    (basisS : Option (Fin pp0.shapeSecondary.ipaKeySize) ⊕ Unit → Vesta.VestaCurve) :
    PublicParams arity UserH :=
  let ckP := pallasKeyFromBasis basisP
  let ckS := vestaKeyFromBasis basisS
  (PublicParams.fromComponents pp0.compiledPrimary pp0.compiledSecondary pp0.compiledStep
    pp0.stepOutWires ckP ckS).toOption.getD pp0

/-- Explicit 1-shot Pallas `DiffieHellman.DLogAdversary` for the sampled-basis `CompressedSNARK`
compression boundary (`D29`, `Q5`): samples the Secondary Vesta basis freshly and runs
`dlogAdversaryOfFixedUROMExperiment` on the Primary Pallas basis with fixed IPA generator `gP`. -/
noncomputable def sampledBasisPallasDLogAdversary {arity : Nat} {UserH : Type}
    (pp0 : PublicParams arity UserH)
    (hOrdP : ∀ P : Pallas.PallasCurve, Pasta.q • P = 0)
    (hOrdS : ∀ P : Vesta.VestaCurve, Pasta.p • P = 0)
    (uVestaW : Vesta.VestaCurve)
    (mkProver : PublicParams arity UserH →
      OracleComp (unifSpec + NovaROSpec)
        (Nat × Vector VestaFp arity × CompressedSNARK arity))
    (rewinder : GroupBlindROMRewinder NovaROAns
      (Nat × Vector VestaFp arity × ErasedCompressedSNARK arity)
      (CompressionBoundaryOutcome pp0.shapePrimary.ipaKeySize pp0.shapeSecondary.ipaKeySize)) :
    DiffieHellman.DLogAdversary VestaFp Pallas.PallasCurve :=
  letI : Module VestaFp Pallas.PallasCurve := FieldModel.moduleOfOrderDvd hOrdP
  letI : Module PallasFp Vesta.VestaCurve := FieldModel.moduleOfOrderDvd hOrdS
  fun gP Y => do
    let y ← $ᵗ (Option (Fin pp0.shapeSecondary.ipaKeySize) → PallasFp)
    let basisS : Option (Fin pp0.shapeSecondary.ipaKeySize) ⊕ Unit → Vesta.VestaCurve := fun
      | .inl j => y j • uVestaW
      | .inr () => uVestaW
    dlogAdversaryOfFixedUROMExperiment projNovaROAns
      (fun basisP =>
        let pp := publicParamsWithSampledBases pp0 basisP basisS
        compressedSNARKROMGame pp (mkProver pp))
      rewinder
      (fun | .pallasDLR c => some c | _ => none)
      gP Y

/-- Explicit 1-shot Vesta `DiffieHellman.DLogAdversary` for the sampled-basis `CompressedSNARK`
compression boundary (`D29`, `Q5`), symmetric to `sampledBasisPallasDLogAdversary`. -/
noncomputable def sampledBasisVestaDLogAdversary {arity : Nat} {UserH : Type}
    (pp0 : PublicParams arity UserH)
    (hOrdP : ∀ P : Pallas.PallasCurve, Pasta.q • P = 0)
    (hOrdS : ∀ P : Vesta.VestaCurve, Pasta.p • P = 0)
    (uPallasW : Pallas.PallasCurve)
    (mkProver : PublicParams arity UserH →
      OracleComp (unifSpec + NovaROSpec)
        (Nat × Vector VestaFp arity × CompressedSNARK arity))
    (rewinder : GroupBlindROMRewinder NovaROAns
      (Nat × Vector VestaFp arity × ErasedCompressedSNARK arity)
      (CompressionBoundaryOutcome pp0.shapePrimary.ipaKeySize pp0.shapeSecondary.ipaKeySize)) :
    DiffieHellman.DLogAdversary PallasFp Vesta.VestaCurve :=
  letI : Module VestaFp Pallas.PallasCurve := FieldModel.moduleOfOrderDvd hOrdP
  letI : Module PallasFp Vesta.VestaCurve := FieldModel.moduleOfOrderDvd hOrdS
  fun gS Y => do
    let x ← $ᵗ (Option (Fin pp0.shapePrimary.ipaKeySize) → VestaFp)
    let basisP : Option (Fin pp0.shapePrimary.ipaKeySize) ⊕ Unit → Pallas.PallasCurve := fun
      | .inl i => x i • uPallasW
      | .inr () => uPallasW
    dlogAdversaryOfFixedUROMExperiment projNovaROAns
      (fun basisS =>
        let pp := publicParamsWithSampledBases pp0 basisP basisS
        compressedSNARKROMGame pp (mkProver pp))
      rewinder
      (fun | .vestaDLR c => some c | _ => none)
      gS Y

private lemma prEvent_bind_mono_prop {α : Type} (mx : ProbComp α) (f g : α → ProbComp Prop)
    (h : ∀ a, prEvent (f a) ≤ prEvent (g a)) :
    prEvent (mx >>= f) ≤ prEvent (mx >>= g) := by
  let _ : MeasurableSpace α := ⊤
  rw [prEvent_bind_of_discrete, prEvent_bind_of_discrete]
  exact MeasureTheory.lintegral_mono h

private lemma prEvent_bind_le_add_const_prop {α : Type}
    (mx : ProbComp α) (f g : α → ProbComp Prop) (c : ℝ≥0∞)
    (h : ∀ a, prEvent (f a) ≤ prEvent (g a) + c) :
    prEvent (mx >>= f) ≤ prEvent (mx >>= g) + c := by
  let _ : MeasurableSpace α := ⊤
  rw [prEvent_bind_of_discrete, prEvent_bind_of_discrete]
  calc ∫⁻ a, prEvent (f a) ∂evalDist mx
      ≤ ∫⁻ a, (prEvent (g a) + c) ∂evalDist mx := MeasureTheory.lintegral_mono h
    _ = (∫⁻ a, prEvent (g a) ∂evalDist mx) + ∫⁻ _a, c ∂evalDist mx :=
        MeasureTheory.lintegral_add_right _ measurable_const
    _ = (∫⁻ a, prEvent (g a) ∂evalDist mx) + c * evalDist mx Set.univ := by
        rw [MeasureTheory.lintegral_const]
    _ ≤ (∫⁻ a, prEvent (g a) ∂evalDist mx) + c :=
        add_le_add le_rfl (mul_le_of_le_one_right' (evalDist_apply_univ_le_one mx))

/-- **Sampled-Basis `CompressedSNARK` DLR → `DiffieHellman.dlogExperiment` Bound (`D29`, `Q5`)**:
when the commitment keys `(ckPrimary, ckSecondary)` are sampled uniformly on Pallas and Vesta with
the concrete IPA generators `(uPallas, uVesta)` kept fixed (`deriveU? = some ...`, non-zero), the
combined probability that a compression-boundary rewinder outputs a non-trivial Pallas or Vesta
discrete-log relation in `boundaryExperiment` is bounded directly by the `DiffieHellman.dlogExperiment`
advantages of `sampledBasisPallasDLogAdversary` and `sampledBasisVestaDLogAdversary`, plus
`1 / Pasta.q + 1 / Pasta.p`. -/
theorem compressedSNARK_sampledBasis_dlr_le_dlog {arity : Nat} {UserH : Type}
    (pp0 : PublicParams arity UserH)
    (hOrdP : ∀ P : Pallas.PallasCurve, Pasta.q • P = 0)
    (hOrdS : ∀ P : Vesta.VestaCurve, Pasta.p • P = 0)
    {uPallas : BellaNova.Pallas.Affine} (hUPOn : uPallas.isOnCurve = true)
    (hUPNe : uPallas.toWeierstrass hUPOn ≠ 0)
    {uVesta : BellaNova.Vesta.Affine} (hUVOn : uVesta.isOnCurve = true)
    (hUVNe : uVesta.toWeierstrass hUVOn ≠ 0)
    (mkProver : PublicParams arity UserH →
      OracleComp (unifSpec + NovaROSpec)
        (Nat × Vector VestaFp arity × CompressedSNARK arity))
    (rewinder : GroupBlindROMRewinder NovaROAns
      (Nat × Vector VestaFp arity × ErasedCompressedSNARK arity)
      (CompressionBoundaryOutcome pp0.shapePrimary.ipaKeySize pp0.shapeSecondary.ipaKeySize)) :
    letI : Module VestaFp Pallas.PallasCurve := FieldModel.moduleOfOrderDvd hOrdP
    letI : Module PallasFp Vesta.VestaCurve := FieldModel.moduleOfOrderDvd hOrdS
    let uPallasW := uPallas.toWeierstrass hUPOn
    let uVestaW := uVesta.toWeierstrass hUVOn
    Pr{let hit ← do
         let x ← $ᵗ (Option (Fin pp0.shapePrimary.ipaKeySize) → VestaFp)
         let y ← $ᵗ (Option (Fin pp0.shapeSecondary.ipaKeySize) → PallasFp)
         let basisP : Option (Fin pp0.shapePrimary.ipaKeySize) ⊕ Unit → Pallas.PallasCurve := fun
           | .inl i => x i • uPallasW
           | .inr () => uPallasW
         let basisS : Option (Fin pp0.shapeSecondary.ipaKeySize) ⊕ Unit → Vesta.VestaCurve := fun
           | .inl j => y j • uVestaW
           | .inr () => uVestaW
         let pp := publicParamsWithSampledBases pp0 basisP basisS
         let (_, out?) ← boundaryExperiment pp (mkProver pp) rewinder
         pure (match out? with
           | some (.pallasDLR c) =>
               decide (c ≠ 0 ∧ DiscreteLogRelation.representationEval basisP c = 0)
           | some (.vestaDLR c) =>
               decide (c ≠ 0 ∧ DiscreteLogRelation.representationEval basisS c = 0)
           | _ => false)}[hit = true] ≤
      Pr{let b ← DiffieHellman.dlogExperiment uPallasW
          (sampledBasisPallasDLogAdversary pp0 hOrdP hOrdS uVestaW mkProver rewinder)}[
          b = true] +
        1 / (Pasta.q : ℝ≥0∞) +
      Pr{let b ← DiffieHellman.dlogExperiment uVestaW
          (sampledBasisVestaDLogAdversary pp0 hOrdP hOrdS uPallasW mkProver rewinder)}[
          b = true] +
        1 / (Pasta.p : ℝ≥0∞) := by
  let _ : Module VestaFp Pallas.PallasCurve := FieldModel.moduleOfOrderDvd hOrdP
  let _ : Module PallasFp Vesta.VestaCurve := FieldModel.moduleOfOrderDvd hOrdS
  let uPallasW := uPallas.toWeierstrass hUPOn
  let uVestaW := uVesta.toWeierstrass hUVOn
  let mkBasisP : (Option (Fin pp0.shapePrimary.ipaKeySize) → VestaFp) →
      Option (Fin pp0.shapePrimary.ipaKeySize) ⊕ Unit → Pallas.PallasCurve := fun x => fun
    | .inl i => x i • uPallasW
    | .inr () => uPallasW
  let mkBasisS : (Option (Fin pp0.shapeSecondary.ipaKeySize) → PallasFp) →
      Option (Fin pp0.shapeSecondary.ipaKeySize) ⊕ Unit → Vesta.VestaCurve := fun y => fun
    | .inl j => y j • uVestaW
    | .inr () => uVestaW
  let runPair := do
    let x ← $ᵗ (Option (Fin pp0.shapePrimary.ipaKeySize) → VestaFp)
    let y ← $ᵗ (Option (Fin pp0.shapeSecondary.ipaKeySize) → PallasFp)
    let pp := publicParamsWithSampledBases pp0 (mkBasisP x) (mkBasisS y)
    let ((_, out?), _) ←
      runROMExtractionExperiment projNovaROAns (compressedSNARKROMGame pp (mkProver pp)) rewinder
    pure (x, y, out?)
  have hSplit :
      Pr{let hit ← do
           let x ← $ᵗ (Option (Fin pp0.shapePrimary.ipaKeySize) → VestaFp)
           let y ← $ᵗ (Option (Fin pp0.shapeSecondary.ipaKeySize) → PallasFp)
           let basisP : Option (Fin pp0.shapePrimary.ipaKeySize) ⊕ Unit → Pallas.PallasCurve := fun
             | .inl i => x i • uPallasW
             | .inr () => uPallasW
           let basisS : Option (Fin pp0.shapeSecondary.ipaKeySize) ⊕ Unit → Vesta.VestaCurve := fun
             | .inl j => y j • uVestaW
             | .inr () => uVestaW
           let pp := publicParamsWithSampledBases pp0 basisP basisS
           let (_, out?) ← boundaryExperiment pp (mkProver pp) rewinder
           pure (match out? with
             | some (.pallasDLR c) =>
                 decide (c ≠ 0 ∧ DiscreteLogRelation.representationEval basisP c = 0)
             | some (.vestaDLR c) =>
                 decide (c ≠ 0 ∧ DiscreteLogRelation.representationEval basisS c = 0)
             | _ => false)}[hit = true] ≤
        Pr{let xyOut ← runPair}[
          match xyOut.2.2 with
          | some (.pallasDLR c) =>
              c ≠ 0 ∧ ∑ j, c j • mkBasisP xyOut.1 j = 0
          | _ => false] +
        Pr{let xyOut ← runPair}[
          match xyOut.2.2 with
          | some (.vestaDLR c) =>
              c ≠ 0 ∧ ∑ j, c j • mkBasisS xyOut.2.1 j = 0
          | _ => false] := by
    have hLeOr :
        Pr{let hit ← do
             let x ← $ᵗ (Option (Fin pp0.shapePrimary.ipaKeySize) → VestaFp)
             let y ← $ᵗ (Option (Fin pp0.shapeSecondary.ipaKeySize) → PallasFp)
             let basisP : Option (Fin pp0.shapePrimary.ipaKeySize) ⊕ Unit → Pallas.PallasCurve := fun
               | .inl i => x i • uPallasW
               | .inr () => uPallasW
             let basisS : Option (Fin pp0.shapeSecondary.ipaKeySize) ⊕ Unit → Vesta.VestaCurve := fun
               | .inl j => y j • uVestaW
               | .inr () => uVestaW
             let pp := publicParamsWithSampledBases pp0 basisP basisS
             let (_, out?) ← boundaryExperiment pp (mkProver pp) rewinder
             pure (match out? with
               | some (.pallasDLR c) =>
                   decide (c ≠ 0 ∧ DiscreteLogRelation.representationEval basisP c = 0)
               | some (.vestaDLR c) =>
                   decide (c ≠ 0 ∧ DiscreteLogRelation.representationEval basisS c = 0)
               | _ => false)}[hit = true] ≤
          Pr{let xyOut ← runPair}[
            (match xyOut.2.2 with
             | some (.pallasDLR c) => c ≠ 0 ∧ ∑ j, c j • mkBasisP xyOut.1 j = 0
             | _ => false) ∨
            (match xyOut.2.2 with
             | some (.vestaDLR c) => c ≠ 0 ∧ ∑ j, c j • mkBasisS xyOut.2.1 j = 0
             | _ => false)] := by
      simp only [boundaryExperiment, runPair, prEvent_norm]
      refine prEvent_bind_mono_prop _ _ _ fun x => ?_
      refine prEvent_bind_mono_prop _ _ _ fun y => ?_
      refine prEvent_mono _ _ _ fun r hr => ?_
      rcases r with ⟨⟨_, _ | out⟩, _⟩
      · simp at hr
      · cases out with
        | boundaryWitnesses => simp at hr
        | pallasDLR c =>
            left
            simpa [DiscreteLogRelation.representationEval, mkBasisP] using hr
        | vestaDLR c =>
            right
            simpa [DiscreteLogRelation.representationEval, mkBasisS] using hr
    exact hLeOr.trans (prEvent_or_le runPair _ _)
  have hPallas :
      Pr{let xyOut ← runPair}[
        match xyOut.2.2 with
        | some (.pallasDLR c) => c ≠ 0 ∧ ∑ j, c j • mkBasisP xyOut.1 j = 0
        | _ => false] ≤
      Pr{let b ← DiffieHellman.dlogExperiment uPallasW
          (sampledBasisPallasDLogAdversary pp0 hOrdP hOrdS uVestaW mkProver rewinder)}[
          b = true] +
        1 / (Pasta.q : ℝ≥0∞) := by
    have hSwapL :
        (do
          let x ← $ᵗ (Option (Fin pp0.shapePrimary.ipaKeySize) → VestaFp)
          let y ← $ᵗ (Option (Fin pp0.shapeSecondary.ipaKeySize) → PallasFp)
          let pp := publicParamsWithSampledBases pp0 (mkBasisP x) (mkBasisS y)
          let ((_, out?), _) ←
            runROMExtractionExperiment projNovaROAns
              (compressedSNARKROMGame pp (mkProver pp)) rewinder
          pure (x, y, out?)) =ᵈ
        (do
          let y ← $ᵗ (Option (Fin pp0.shapeSecondary.ipaKeySize) → PallasFp)
          let x ← $ᵗ (Option (Fin pp0.shapePrimary.ipaKeySize) → VestaFp)
          let pp := publicParamsWithSampledBases pp0 (mkBasisP x) (mkBasisS y)
          let ((_, out?), _) ←
            runROMExtractionExperiment projNovaROAns
              (compressedSNARKROMGame pp (mkProver pp)) rewinder
          pure (x, y, out?)) :=
      OracleComp.EvalDistEq.bind_bind_swap _ _ _
    have hSwapR :
        DiffieHellman.dlogExperiment uPallasW
          (sampledBasisPallasDLogAdversary pp0 hOrdP hOrdS uVestaW mkProver rewinder) =ᵈ
        (do
          let y ← $ᵗ (Option (Fin pp0.shapeSecondary.ipaKeySize) → PallasFp)
          DiffieHellman.dlogExperiment uPallasW
            (dlogAdversaryOfFixedUROMExperiment projNovaROAns
              (fun basisP =>
                let pp := publicParamsWithSampledBases pp0 basisP (mkBasisS y)
                compressedSNARKROMGame pp (mkProver pp))
              rewinder
              (fun | .pallasDLR c => some c | _ => none))) := by
      dsimp only [DiffieHellman.dlogExperiment, sampledBasisPallasDLogAdversary, mkBasisS]
      simp only [bind_assoc]
      exact OracleComp.EvalDistEq.bind_bind_swap ($ᵗ VestaFp) _ _
    rw [show Pr{let xyOut ← runPair}[
        match xyOut.2.2 with
        | some (.pallasDLR c) => c ≠ 0 ∧ ∑ j, c j • mkBasisP xyOut.1 j = 0
        | _ => false] =
      Pr{let xyOut ← (do
          let y ← $ᵗ (Option (Fin pp0.shapeSecondary.ipaKeySize) → PallasFp)
          let x ← $ᵗ (Option (Fin pp0.shapePrimary.ipaKeySize) → VestaFp)
          let pp := publicParamsWithSampledBases pp0 (mkBasisP x) (mkBasisS y)
          let ((_, out?), _) ←
            runROMExtractionExperiment projNovaROAns
              (compressedSNARKROMGame pp (mkProver pp)) rewinder
          pure (x, y, out?))}[
        match xyOut.2.2 with
        | some (.pallasDLR c) => c ≠ 0 ∧ ∑ j, c j • mkBasisP xyOut.1 j = 0
        | _ => false] from hSwapL.prEvent_eq _]
    rw [hSwapR.prEvent_eq]
    simp only [prEvent_norm]
    refine prEvent_bind_le_add_const_prop _ _ _ (1 / (Pasta.q : ℝ≥0∞)) fun y => ?_
    have hFix := romExtraction_dlrHit_fixedU_le_dlogExperiment projNovaROAns
      (fun basisP =>
        let pp := publicParamsWithSampledBases pp0 basisP (mkBasisS y)
        compressedSNARKROMGame pp (mkProver pp))
      rewinder
      (fun | .pallasDLR c => some c | _ => none)
      uPallasW hUPNe
    simp only [prEvent_norm, card_vestaFp] at hFix
    refine le_trans (le_of_eq ?_) hFix
    dsimp only [mkBasisP]
    refine congrArg prEvent (bind_congr fun x => congrArg (fun f => f <$> _) (funext fun r => ?_))
    rcases r with ⟨⟨_, _ | out⟩, _⟩ <;> simp
    cases out <;> simp
  have hVesta :
      Pr{let xyOut ← runPair}[
        match xyOut.2.2 with
        | some (.vestaDLR c) => c ≠ 0 ∧ ∑ j, c j • mkBasisS xyOut.2.1 j = 0
        | _ => false] ≤
      Pr{let b ← DiffieHellman.dlogExperiment uVestaW
          (sampledBasisVestaDLogAdversary pp0 hOrdP hOrdS uPallasW mkProver rewinder)}[
          b = true] +
        1 / (Pasta.p : ℝ≥0∞) := by
    have hSwapR :
        DiffieHellman.dlogExperiment uVestaW
          (sampledBasisVestaDLogAdversary pp0 hOrdP hOrdS uPallasW mkProver rewinder) =ᵈ
        (do
          let x ← $ᵗ (Option (Fin pp0.shapePrimary.ipaKeySize) → VestaFp)
          DiffieHellman.dlogExperiment uVestaW
            (dlogAdversaryOfFixedUROMExperiment projNovaROAns
              (fun basisS =>
                let pp := publicParamsWithSampledBases pp0 (mkBasisP x) basisS
                compressedSNARKROMGame pp (mkProver pp))
              rewinder
              (fun | .vestaDLR c => some c | _ => none))) := by
      dsimp only [DiffieHellman.dlogExperiment, sampledBasisVestaDLogAdversary, mkBasisP]
      simp only [bind_assoc]
      exact OracleComp.EvalDistEq.bind_bind_swap ($ᵗ PallasFp) _ _
    rw [hSwapR.prEvent_eq]
    dsimp only [runPair]
    simp only [prEvent_norm]
    refine prEvent_bind_le_add_const_prop _ _ _ (1 / (Pasta.p : ℝ≥0∞)) fun x => ?_
    have hFix := romExtraction_dlrHit_fixedU_le_dlogExperiment projNovaROAns
      (fun basisS =>
        let pp := publicParamsWithSampledBases pp0 (mkBasisP x) basisS
        compressedSNARKROMGame pp (mkProver pp))
      rewinder
      (fun | .vestaDLR c => some c | _ => none)
      uVestaW hUVNe
    simp only [prEvent_norm, card_pallasFp] at hFix
    refine le_trans (le_of_eq ?_) hFix
    dsimp only [mkBasisS]
    refine congrArg prEvent (bind_congr fun y => congrArg (fun f => f <$> _) (funext fun r => ?_))
    rcases r with ⟨⟨_, _ | out⟩, _⟩ <;> simp
    cases out <;> simp
  exact (hSplit.trans (add_le_add hPallas hVesta)).trans_eq (by ring)

/-! ### 4.3 Layer B — End-to-End Cycle-Boundary Hiding Simulator $\mathcal{S}_{\text{IVC}}(\text{pp}, N, z_0, z_N)$ (`D19` Layer B) -/

/-- Public IVC header fields carried into `CompressedSNARK` (excluding all step witnesses). -/
structure PublicIVCHeader (arity : Nat) where
  rU1 : Pallas.RelaxedR1CSInstance
  rU2 : Vesta.RelaxedR1CSInstance
  l_u2 : Vesta.R1CSInstance
  nifsU2 : Vesta.NIFSProof
  zi : Vector VestaFp arity
  ri1 : VestaFp
  ri2 : PallasFp

/-- Prepare `(rU1_in, rU2_for_hash, secFwd)` prior to evaluating `ivcHashPrimary` at 0-based
cycle `idx` (`stepNum = idx + 1`). -/
def prepareSimIVCStep {arity : Nat} {UserH : Type}
    (pp : PublicParams arity UserH)
    (rU1 : Pallas.RelaxedR1CSInstance) (rU2 : Vesta.RelaxedR1CSInstance)
    (l_u2 : Vesta.R1CSInstance) (idx : Nat) (b : BlindingSchedule) :
    Pallas.RelaxedR1CSInstance × Vesta.RelaxedR1CSInstance × VestaFp :=
  if idx == 0 then
    (rU1, rU2, VestaFp.zero)
  else
    let commT2 := BellaNova.Vesta.commitBlindedAffine pp.ckSecondary #[] b.rT2
    let r2 := Vesta.NIFS.challenge pp.digest.primary rU2 l_u2 commT2
    let rU2' := rU2.fold l_u2 commT2 r2
    (rU1, rU2', VestaFp.ofNat (l_u2.x.getD 1 PallasFp.zero).toNat)

/-- Complete 0-based cycle `idx` (`stepNum = idx + 1`) from pre-sampled `(rU1_in, rU2_cur, secFwd)`
and Primary hash value `h1Out`. -/
def finishSimIVCStep {arity : Nat} {UserH : Type}
    (pp : PublicParams arity UserH)
    (rU1_in : Pallas.RelaxedR1CSInstance) (rU2_cur : Vesta.RelaxedR1CSInstance)
    (secFwd : VestaFp) (idx : Nat) (b : BlindingSchedule)
    (zNext : Vector VestaFp arity) (h1Out : VestaFp) :
    Pallas.RelaxedR1CSInstance × Vesta.RelaxedR1CSInstance × Vesta.R1CSInstance ×
      Vector VestaFp arity × VestaFp × PallasFp :=
  let pub1 : Array VestaFp := #[h1Out, secFwd]
  let u1 : Pallas.R1CSInstance :=
    ⟨BellaNova.Pallas.commitBlindedAffine pp.ckPrimary #[] b.rW1, pub1⟩
  let commT1 := BellaNova.Pallas.commitBlindedAffine pp.ckPrimary #[] b.rT1
  let r1 := Pallas.NIFS.challenge pp.digest.secondary rU1_in u1 commT1
  let rU1' := rU1_in.fold u1 commT1 r1
  let h2Out := ivcHashSecondary pp.digest.secondary (idx + 1) rU1'.toCycleInstance b.rNext2
  let pub2 : Array PallasFp := #[PallasFp.ofNat h1Out.toNat, h2Out]
  let l_u2' : Vesta.R1CSInstance :=
    ⟨BellaNova.Vesta.commitBlindedAffine pp.ckSecondary #[] b.rW2, pub2⟩
  (rU1', rU2_cur, l_u2', zNext, b.rNext1, b.rNext2)

/-- Witness-free IVC header folding simulator along a state sequence `stateAt : Nat → Vector VestaFp arity`:
replaces every step commitment `(u1.commW, commT1, l_u2.commW, commT2, nifsU2.commT)` by `[r] • ck.h`
under independent `BlindingSchedule.uniform` draws while executing the exact Nova public-input & NIFS
header recurrence (`rU2 = default 2` at `N = 1`, exact `u`-sum range, exact `validateIVCHeader`). -/
def simIVCHeaderWithStates {arity : Nat} {UserH : Type}
    (pp : PublicParams arity UserH) (extraSteps : Nat)
    (z0 : Vector VestaFp arity) (stateAt : Nat → Vector VestaFp arity) :
    ProbComp (PublicIVCHeader arity) := do
  let blinds ← BlindingSchedule.uniformVec (extraSteps + 1)
  let rTnifsU2 ← $ᵗ PallasFp
  let initAcc := (Pallas.RelaxedR1CSInstance.default 2, Vesta.RelaxedR1CSInstance.default 2,
    Vesta.R1CSInstance.ofCycleInstance (defaultCycleR1CSInstance 2 4), z0, VestaFp.zero, PallasFp.zero)
  let (rU1F, rU2F, lu2F, zF, ri1F, ri2F) :=
    (List.range (extraSteps + 1)).foldl
      (fun (rU1, rU2, l_u2, _, _, _) idx =>
        let b := blinds.toArray.getD idx {}
        let (rU1_in, rU2_cur, secFwd) := prepareSimIVCStep pp rU1 rU2 l_u2 idx b
        let zNext := stateAt (idx + 1)
        let h1Out := ivcHashPrimary pp.digest.primary (idx + 1) z0 zNext
          rU2_cur.toCycleInstance b.rNext1
        finishSimIVCStep pp rU1_in rU2_cur secFwd idx b zNext h1Out)
      initAcc
  let commTnifsU2 := BellaNova.Vesta.commitBlindedAffine pp.ckSecondary #[] rTnifsU2
  pure ⟨rU1F, rU2F, lu2F, ⟨commTnifsU2⟩, zF, ri1F, ri2F⟩

/-- **Computable Witness- and Intermediate-State-Free IVC Header Simulator (`simIVCHeader`, `D19` Layer B)**:
takes **only** `(pp, extraSteps, z0, zN)` (`numSteps = extraSteps + 1`, **zero** step witnesses and
**zero** intermediate states $z_1, \dots, z_{N-1}$!), substituting dummy state `z0` at all intermediate
steps `t + 1 ≤ extraSteps` and public final state `zN` at `t + 1 = extraSteps + 1`. -/
def simIVCHeader {arity : Nat} {UserH : Type}
    (pp : PublicParams arity UserH) (extraSteps : Nat)
    (z0 zN : Vector VestaFp arity) : ProbComp (PublicIVCHeader arity) :=
  simIVCHeaderWithStates pp extraSteps z0 fun stepIdx =>
    if stepIdx == extraSteps + 1 then zN else z0

/-- **Computable End-to-End Cycle-Boundary Hiding Simulator $\mathcal{S}_{\text{IVC}}$ (`simCompressedIVC`,
`D19` Layer B, `D28`)**:
takes **only** `(pp, extraSteps, z0, zN)` (and optional pre-challenge `preCache : NovaROSpec.QueryCache`,
`numSteps = extraSteps + 1`), simulating both the `N`-step IVC boundary header (`simIVCHeader`) and
the programmable-ROM Spartan/IPA compression proof (`simCompressedLayerA`) without any step witnesses
`advs` or intermediate states $z_1, \dots, z_{N-1}$! -/
def simCompressedIVC {arity : Nat} {UserH : Type}
    (pp : PublicParams arity UserH) (extraSteps : Nat)
    (z0 zN : Vector VestaFp arity)
    (preCache : NovaROSpec.QueryCache := ∅) :
    ProbComp (CompressedSNARK arity × NovaROSpec.QueryCache) := do
  let hdr ← simIVCHeader pp extraSteps z0 zN
  simCompressedLayerA pp (extraSteps + 1) z0 hdr.zi
    hdr.rU1 hdr.rU2 hdr.l_u2 hdr.ri1 hdr.ri2 preCache

private lemma encodePub_vec2_eq_array {F : Type} (a b : F) :
    PubShape.encodePub (T := Vec 2) #v[a, b] = #[a, b] := by
  have hfold : ∀ (l : List F) (acc : Array F),
      l.foldl (fun a e => a.push e) acc = acc ++ l.toArray := fun l => by
    induction l with | nil => intro acc; simp | cons x xs ih => intro acc; simp [ih]
  change (#v[a, b] : Vector F 2).toArray.foldl (init := Array.emptyWithCapacity (2 * 1))
      (fun acc elem => acc ++ #[elem]) = #[a, b]
  simp only [Array.emptyWithCapacity_eq, Array.append_singleton]
  rw [← Array.foldl_toList, hfold]
  simp

private lemma pallas_commitBlinded_hiding
    {ck : BellaNova.Pallas.GeneratorParams} (hPed : Pallas.PedersenHomomorphic ck)
    (hBlind : ck.h ≠ BellaNova.Pallas.Affine.inf)
    (hCard : Nat.card Pallas.PallasCurve = Pasta.q)
    (v : Array VestaFp) (hlen : v.size ≤ ck.gens.size) :
    (BellaNova.Pallas.commitBlindedAffine ck v <$> ($ᵗ VestaFp)) =ᵈ
      (BellaNova.Pallas.commitBlindedAffine ck #[] <$> ($ᵗ VestaFp)) := by
  refine (pallas_pedersen_perfectlyHiding hPed hBlind hCard hlen v
    (Array.replicate v.size 0) rfl (Array.size_replicate ..)).trans ?_
  have hEq : BellaNova.Pallas.commitBlindedAffine ck (Array.replicate v.size 0) =
      BellaNova.Pallas.commitBlindedAffine ck #[] := by
    funext r
    have h0 : (#[] : Array VestaFp).size + v.size ≤ ck.gens.size := by simpa using hlen
    simpa using Pallas.commitBlindedAffine_append_replicate_zero hPed #[] v.size r h0
  rw [hEq]

private lemma vesta_commitBlinded_hiding
    {ck : BellaNova.Vesta.GeneratorParams} (hPed : Vesta.PedersenHomomorphic ck)
    (hBlind : ck.h ≠ BellaNova.Vesta.Affine.inf)
    (hCard : Nat.card Vesta.VestaCurve = Pasta.p)
    (v : Array PallasFp) (hlen : v.size ≤ ck.gens.size) :
    (BellaNova.Vesta.commitBlindedAffine ck v <$> ($ᵗ PallasFp)) =ᵈ
      (BellaNova.Vesta.commitBlindedAffine ck #[] <$> ($ᵗ PallasFp)) := by
  refine (vesta_pedersen_perfectlyHiding hPed hBlind hCard hlen v
    (Array.replicate v.size 0) rfl (Array.size_replicate ..)).trans ?_
  have hEq : BellaNova.Vesta.commitBlindedAffine ck (Array.replicate v.size 0) =
      BellaNova.Vesta.commitBlindedAffine ck #[] := by
    funext r
    have h0 : (#[] : Array PallasFp).size + v.size ≤ ck.gens.size := by simpa using hlen
    simpa using Vesta.commitBlindedAffine_append_replicate_zero hPed #[] v.size r h0
  rw [hEq]

private lemma pallas_commitBlinded_bind_hiding {γ : Type}
    {ck : BellaNova.Pallas.GeneratorParams} (hPed : Pallas.PedersenHomomorphic ck)
    (hBlind : ck.h ≠ BellaNova.Pallas.Affine.inf)
    (hCard : Nat.card Pallas.PallasCurve = Pasta.q)
    (v : Array VestaFp) (hlen : v.size ≤ ck.gens.size)
    (f : BellaNova.Pallas.Affine → ProbComp γ) :
    (($ᵗ VestaFp) >>= fun r => f (BellaNova.Pallas.commitBlindedAffine ck v r)) =ᵈ
      (($ᵗ VestaFp) >>= fun r => f (BellaNova.Pallas.commitBlindedAffine ck #[] r)) := by
  have h := EvalDistEq.bind_left (pallas_commitBlinded_hiding hPed hBlind hCard v hlen) f
  simpa [map_eq_bind_pure_comp, bind_assoc, pure_bind] using h

private lemma vesta_commitBlinded_bind_hiding {γ : Type}
    {ck : BellaNova.Vesta.GeneratorParams} (hPed : Vesta.PedersenHomomorphic ck)
    (hBlind : ck.h ≠ BellaNova.Vesta.Affine.inf)
    (hCard : Nat.card Vesta.VestaCurve = Pasta.p)
    (v : Array PallasFp) (hlen : v.size ≤ ck.gens.size)
    (f : BellaNova.Vesta.Affine → ProbComp γ) :
    (($ᵗ PallasFp) >>= fun r => f (BellaNova.Vesta.commitBlindedAffine ck v r)) =ᵈ
      (($ᵗ PallasFp) >>= fun r => f (BellaNova.Vesta.commitBlindedAffine ck #[] r)) := by
  have h := EvalDistEq.bind_left (vesta_commitBlinded_hiding hPed hBlind hCard v hlen) f
  simpa [map_eq_bind_pure_comp, bind_assoc, pure_bind] using h

private def consBlinds {n : Nat} (b : BlindingSchedule)
    (rest : Vector BlindingSchedule n) : Vector BlindingSchedule (n + 1) :=
  ⟨#[b] ++ rest.toArray, by simp [Nat.add_comm]⟩

private lemma consBlinds_getD_zero {n : Nat} (b : BlindingSchedule)
    (rest : Vector BlindingSchedule n) :
    (consBlinds b rest).toArray.getD 0 {} = b := by
  simp [consBlinds, Array.getD]

private lemma consBlinds_getD_succ {n : Nat} (b : BlindingSchedule)
    (rest : Vector BlindingSchedule n) (j : Nat) :
    (consBlinds b rest).toArray.getD (j + 1) {} = rest.toArray.getD j {} := by
  simp [consBlinds, Array.getD]
  split_ifs with h1 h2
  · rfl
  · omega
  · omega
  · rfl

private lemma uniformVec_succ_evalDistEq (n : Nat) :
    BlindingSchedule.uniformVec (n + 1) =ᵈ
      (do
        let b0 ← BlindingSchedule.uniform
        let rest ← BlindingSchedule.uniformVec n
        pure (consBlinds b0 rest)) := by
  induction n with
  | zero =>
      simp [BlindingSchedule.uniformVec, consBlinds]
  | succ m ih =>
      have hPush : ∀ (b0 : BlindingSchedule) (pref : Vector BlindingSchedule m)
          (blast : BlindingSchedule),
          (consBlinds b0 pref).push blast = consBlinds b0 (pref.push blast) := by
        intro b0 pref blast
        ext i hi
        simp [consBlinds]
      refine (EvalDistEq.bind_left ih _).trans ?_
      have hEq :
          (do
            let v ← (do
              let b0 ← BlindingSchedule.uniform
              let pref ← BlindingSchedule.uniformVec m
              pure (consBlinds b0 pref))
            let blast ← BlindingSchedule.uniform
            pure (v.push blast)) =
          (do
            let b0 ← BlindingSchedule.uniform
            let rest ← BlindingSchedule.uniformVec (m + 1)
            pure (consBlinds b0 rest)) := by
        simp only [BlindingSchedule.uniformVec, bind_assoc, pure_bind, hPush]
      rw [hEq]

private lemma uniform_ordered_evalDistEq :
    BlindingSchedule.uniform =ᵈ
      (do
        let rNext1 ← $ᵗ VestaFp
        let rNext2 ← $ᵗ PallasFp
        let rT2 ← $ᵗ PallasFp
        let rW1 ← $ᵗ VestaFp
        let rT1 ← $ᵗ VestaFp
        let rW2 ← $ᵗ PallasFp
        pure { rW1, rT1, rW2, rT2, rNext1, rNext2 }) := by
  unfold BlindingSchedule.uniform
  have h1 : ∀ rW1 rT1 rW2,
      (do let rT2 ← $ᵗ PallasFp; let rNext1 ← $ᵗ VestaFp; let rNext2 ← $ᵗ PallasFp
          pure { rW1, rT1, rW2, rT2, rNext1, rNext2 : BlindingSchedule }) =ᵈ
      (do let rNext1 ← $ᵗ VestaFp; let rNext2 ← $ᵗ PallasFp; let rT2 ← $ᵗ PallasFp
          pure { rW1, rT1, rW2, rT2, rNext1, rNext2 : BlindingSchedule }) := by
    intro rW1 rT1 rW2
    refine (OracleComp.EvalDistEq.bind_bind_swap ($ᵗ PallasFp) ($ᵗ VestaFp) _).trans ?_
    refine EvalDistEq.bind_right _ fun rNext1 => ?_
    exact OracleComp.EvalDistEq.bind_bind_swap ($ᵗ PallasFp) ($ᵗ PallasFp) _
  have h2 : ∀ rW1 rT1,
      (do let rW2 ← $ᵗ PallasFp; let rT2 ← $ᵗ PallasFp; let rNext1 ← $ᵗ VestaFp
          let rNext2 ← $ᵗ PallasFp; pure { rW1, rT1, rW2, rT2, rNext1, rNext2 : BlindingSchedule }) =ᵈ
      (do let rNext1 ← $ᵗ VestaFp; let rNext2 ← $ᵗ PallasFp; let rT2 ← $ᵗ PallasFp
          let rW2 ← $ᵗ PallasFp; pure { rW1, rT1, rW2, rT2, rNext1, rNext2 : BlindingSchedule }) := by
    intro rW1 rT1
    refine (EvalDistEq.bind_right _ fun rW2 => h1 rW1 rT1 rW2).trans ?_
    refine (OracleComp.EvalDistEq.bind_bind_swap ($ᵗ PallasFp) ($ᵗ VestaFp) _).trans ?_
    refine EvalDistEq.bind_right _ fun rNext1 => ?_
    refine (OracleComp.EvalDistEq.bind_bind_swap ($ᵗ PallasFp) ($ᵗ PallasFp) _).trans ?_
    refine EvalDistEq.bind_right _ fun rNext2 => ?_
    exact OracleComp.EvalDistEq.bind_bind_swap ($ᵗ PallasFp) ($ᵗ PallasFp) _
  have h3 : ∀ rW1,
      (do let rT1 ← $ᵗ VestaFp; let rW2 ← $ᵗ PallasFp; let rT2 ← $ᵗ PallasFp
          let rNext1 ← $ᵗ VestaFp; let rNext2 ← $ᵗ PallasFp
          pure { rW1, rT1, rW2, rT2, rNext1, rNext2 : BlindingSchedule }) =ᵈ
      (do let rNext1 ← $ᵗ VestaFp; let rNext2 ← $ᵗ PallasFp; let rT2 ← $ᵗ PallasFp
          let rT1 ← $ᵗ VestaFp; let rW2 ← $ᵗ PallasFp
          pure { rW1, rT1, rW2, rT2, rNext1, rNext2 : BlindingSchedule }) := by
    intro rW1
    refine (EvalDistEq.bind_right _ fun rT1 => h2 rW1 rT1).trans ?_
    refine (OracleComp.EvalDistEq.bind_bind_swap ($ᵗ VestaFp) ($ᵗ VestaFp) _).trans ?_
    refine EvalDistEq.bind_right _ fun rNext1 => ?_
    refine (OracleComp.EvalDistEq.bind_bind_swap ($ᵗ VestaFp) ($ᵗ PallasFp) _).trans ?_
    refine EvalDistEq.bind_right _ fun rNext2 => ?_
    exact OracleComp.EvalDistEq.bind_bind_swap ($ᵗ VestaFp) ($ᵗ PallasFp) _
  refine (EvalDistEq.bind_right _ fun rW1 => h3 rW1).trans ?_
  refine (OracleComp.EvalDistEq.bind_bind_swap ($ᵗ VestaFp) ($ᵗ VestaFp) _).trans ?_
  refine EvalDistEq.bind_right _ fun rNext1 => ?_
  refine (OracleComp.EvalDistEq.bind_bind_swap ($ᵗ VestaFp) ($ᵗ PallasFp) _).trans ?_
  refine EvalDistEq.bind_right _ fun rNext2 => ?_
  exact OracleComp.EvalDistEq.bind_bind_swap ($ᵗ VestaFp) ($ᵗ PallasFp) _

private lemma uniform4_hide_4 {α₁ α₂ α₃ α₄ β₁ β₂ β₃ β₄ γ : Type}
    (d₁ : ProbComp α₁) (d₂ : ProbComp α₂) (d₃ : ProbComp α₃) (d₄ : ProbComp α₄)
    (c₁ : α₁ → β₁) (c₂ : β₁ → α₂ → β₂) (c₃ : β₁ → β₂ → α₃ → β₃)
    (c₄ : β₁ → β₂ → β₃ → α₄ → β₄)
    (z₁ : α₁ → β₁) (z₂ : α₂ → β₂) (z₃ : α₃ → β₃) (z₄ : α₄ → β₄)
    (G : β₁ → β₂ → β₃ → β₄ → ProbComp γ)
    (h₁ : ∀ (f : β₁ → ProbComp γ), (d₁ >>= fun r => f (c₁ r)) =ᵈ (d₁ >>= fun r => f (z₁ r)))
    (h₂ : ∀ x₁ (f : β₂ → ProbComp γ),
      (d₂ >>= fun r => f (c₂ x₁ r)) =ᵈ (d₂ >>= fun r => f (z₂ r)))
    (h₃ : ∀ x₁ x₂ (f : β₃ → ProbComp γ),
      (d₃ >>= fun r => f (c₃ x₁ x₂ r)) =ᵈ (d₃ >>= fun r => f (z₃ r)))
    (h₄ : ∀ x₁ x₂ x₃ (f : β₄ → ProbComp γ),
      (d₄ >>= fun r => f (c₄ x₁ x₂ x₃ r)) =ᵈ (d₄ >>= fun r => f (z₄ r))) :
    (do let r₁ ← d₁; let r₂ ← d₂; let r₃ ← d₃; let r₄ ← d₄
        let x₁ := c₁ r₁; let x₂ := c₂ x₁ r₂; let x₃ := c₃ x₁ x₂ r₃
        G x₁ x₂ x₃ (c₄ x₁ x₂ x₃ r₄)) =ᵈ
    (do let r₁ ← d₁; let r₂ ← d₂; let r₃ ← d₃; let r₄ ← d₄
        G (z₁ r₁) (z₂ r₂) (z₃ r₃) (z₄ r₄)) := by
  have step4 :
      (do let r₁ ← d₁; let r₂ ← d₂; let r₃ ← d₃; let r₄ ← d₄
          let x₁ := c₁ r₁; let x₂ := c₂ x₁ r₂; let x₃ := c₃ x₁ x₂ r₃
          G x₁ x₂ x₃ (c₄ x₁ x₂ x₃ r₄)) =ᵈ
      (do let r₁ ← d₁; let r₂ ← d₂; let r₃ ← d₃; let r₄ ← d₄
          let x₁ := c₁ r₁; let x₂ := c₂ x₁ r₂; let x₃ := c₃ x₁ x₂ r₃
          G x₁ x₂ x₃ (z₄ r₄)) := by
    refine EvalDistEq.bind_right _ fun r₁ => ?_
    refine EvalDistEq.bind_right _ fun r₂ => ?_
    refine EvalDistEq.bind_right _ fun r₃ => ?_
    exact h₄ (c₁ r₁) (c₂ (c₁ r₁) r₂) (c₃ (c₁ r₁) (c₂ (c₁ r₁) r₂) r₃)
      (fun x₄ => G (c₁ r₁) (c₂ (c₁ r₁) r₂) (c₃ (c₁ r₁) (c₂ (c₁ r₁) r₂) r₃) x₄)
  have step3 :
      (do let r₁ ← d₁; let r₂ ← d₂; let r₃ ← d₃; let r₄ ← d₄
          let x₁ := c₁ r₁; let x₂ := c₂ x₁ r₂; let x₃ := c₃ x₁ x₂ r₃
          G x₁ x₂ x₃ (z₄ r₄)) =ᵈ
      (do let r₁ ← d₁; let r₂ ← d₂; let r₃ ← d₃; let r₄ ← d₄
          let x₁ := c₁ r₁; let x₂ := c₂ x₁ r₂
          G x₁ x₂ (z₃ r₃) (z₄ r₄)) := by
    refine EvalDistEq.bind_right _ fun r₁ => ?_
    refine EvalDistEq.bind_right _ fun r₂ => ?_
    let x₁ := c₁ r₁; let x₂ := c₂ x₁ r₂
    refine (OracleComp.EvalDistEq.bind_bind_swap d₃ d₄
      (fun r₃ r₄ => G x₁ x₂ (c₃ x₁ x₂ r₃) (z₄ r₄))).trans ?_
    refine EvalDistEq.trans ?_
      (OracleComp.EvalDistEq.bind_bind_swap d₃ d₄
        (fun r₃ r₄ => G x₁ x₂ (z₃ r₃) (z₄ r₄))).symm
    refine EvalDistEq.bind_right _ fun r₄ => ?_
    exact h₃ x₁ x₂ (fun x₃ => G x₁ x₂ x₃ (z₄ r₄))
  have step2 :
      (do let r₁ ← d₁; let r₂ ← d₂; let r₃ ← d₃; let r₄ ← d₄
          let x₁ := c₁ r₁; let x₂ := c₂ x₁ r₂
          G x₁ x₂ (z₃ r₃) (z₄ r₄)) =ᵈ
      (do let r₁ ← d₁; let r₂ ← d₂; let r₃ ← d₃; let r₄ ← d₄
          G (c₁ r₁) (z₂ r₂) (z₃ r₃) (z₄ r₄)) := by
    refine EvalDistEq.bind_right _ fun r₁ => ?_
    let x₁ := c₁ r₁
    refine (OracleComp.EvalDistEq.bind_bind_swap d₂ d₃
      (fun r₂ r₃ => do let r₄ ← d₄; G x₁ (c₂ x₁ r₂) (z₃ r₃) (z₄ r₄))).trans ?_
    refine (EvalDistEq.bind_right _ fun r₃ =>
      OracleComp.EvalDistEq.bind_bind_swap d₂ d₄
        (fun r₂ r₄ => G x₁ (c₂ x₁ r₂) (z₃ r₃) (z₄ r₄))).trans ?_
    refine EvalDistEq.trans ?_
      (OracleComp.EvalDistEq.bind_bind_swap d₂ d₃
        (fun r₂ r₃ => do let r₄ ← d₄; G x₁ (z₂ r₂) (z₃ r₃) (z₄ r₄))).symm
    refine EvalDistEq.trans ?_
      (EvalDistEq.bind_right _ fun r₃ =>
        OracleComp.EvalDistEq.bind_bind_swap d₂ d₄
          (fun r₂ r₄ => G x₁ (z₂ r₂) (z₃ r₃) (z₄ r₄))).symm
    refine EvalDistEq.bind_right _ fun r₃ => ?_
    refine EvalDistEq.bind_right _ fun r₄ => ?_
    exact h₂ x₁ (fun x₂ => G x₁ x₂ (z₃ r₃) (z₄ r₄))
  have step1 :
      (do let r₁ ← d₁; let r₂ ← d₂; let r₃ ← d₃; let r₄ ← d₄
          G (c₁ r₁) (z₂ r₂) (z₃ r₃) (z₄ r₄)) =ᵈ
      (do let r₁ ← d₁; let r₂ ← d₂; let r₃ ← d₃; let r₄ ← d₄
          G (z₁ r₁) (z₂ r₂) (z₃ r₃) (z₄ r₄)) := by
    refine (OracleComp.EvalDistEq.bind_bind_swap d₁ d₂
      (fun r₁ r₂ => do let r₃ ← d₃; let r₄ ← d₄; G (c₁ r₁) (z₂ r₂) (z₃ r₃) (z₄ r₄))).trans ?_
    refine (EvalDistEq.bind_right _ fun r₂ =>
      OracleComp.EvalDistEq.bind_bind_swap d₁ d₃
        (fun r₁ r₃ => do let r₄ ← d₄; G (c₁ r₁) (z₂ r₂) (z₃ r₃) (z₄ r₄))).trans ?_
    refine (EvalDistEq.bind_right _ fun r₂ => EvalDistEq.bind_right _ fun r₃ =>
      OracleComp.EvalDistEq.bind_bind_swap d₁ d₄
        (fun r₁ r₄ => G (c₁ r₁) (z₂ r₂) (z₃ r₃) (z₄ r₄))).trans ?_
    refine EvalDistEq.trans ?_
      (OracleComp.EvalDistEq.bind_bind_swap d₁ d₂
        (fun r₁ r₂ => do let r₃ ← d₃; let r₄ ← d₄; G (z₁ r₁) (z₂ r₂) (z₃ r₃) (z₄ r₄))).symm
    refine EvalDistEq.trans ?_
      (EvalDistEq.bind_right _ fun r₂ =>
        OracleComp.EvalDistEq.bind_bind_swap d₁ d₃
          (fun r₁ r₃ => do let r₄ ← d₄; G (z₁ r₁) (z₂ r₂) (z₃ r₃) (z₄ r₄))).symm
    refine EvalDistEq.trans ?_
      (EvalDistEq.bind_right _ fun r₂ => EvalDistEq.bind_right _ fun r₃ =>
        OracleComp.EvalDistEq.bind_bind_swap d₁ d₄
          (fun r₁ r₄ => G (z₁ r₁) (z₂ r₂) (z₃ r₃) (z₄ r₄))).symm
    refine EvalDistEq.bind_right _ fun r₂ => ?_
    refine EvalDistEq.bind_right _ fun r₃ => ?_
    refine EvalDistEq.bind_right _ fun r₄ => ?_
    exact h₁ (fun x₁ => G x₁ (z₂ r₂) (z₃ r₃) (z₄ r₄))
  exact step4.trans (step3.trans (step2.trans step1))

private lemma peel_step_blinds {arity : Nat} {UserH γ : Type}
    {pp : PublicParams arity UserH} (hGen : ValidNovaZKGenerators pp)
    (hPed1 : Pallas.PedersenHomomorphic pp.ckPrimary)
    (hPed2 : Vesta.PedersenHomomorphic pp.ckSecondary)
    (T2 : Array PallasFp) (hT2 : T2.size ≤ pp.ckSecondary.gens.size)
    (W1 : BellaNova.Vesta.Affine → VestaFp → Array VestaFp)
    (hW1 : ∀ cT2 rN1, (W1 cT2 rN1).size ≤ pp.ckPrimary.gens.size)
    (T1 : BellaNova.Vesta.Affine → VestaFp → BellaNova.Pallas.Affine → Array VestaFp)
    (hT1 : ∀ cT2 rN1 cW1, (T1 cT2 rN1 cW1).size ≤ pp.ckPrimary.gens.size)
    (W2 : BellaNova.Vesta.Affine → VestaFp → PallasFp → BellaNova.Pallas.Affine →
      BellaNova.Pallas.Affine → Array PallasFp)
    (hW2 : ∀ cT2 rN1 rN2 cW1 cT1, (W2 cT2 rN1 rN2 cW1 cT1).size ≤ pp.ckSecondary.gens.size)
    (G : BellaNova.Vesta.Affine → BellaNova.Pallas.Affine → BellaNova.Pallas.Affine →
      BellaNova.Vesta.Affine → VestaFp → PallasFp → ProbComp γ) :
    (do
      let b ← BlindingSchedule.uniform
      let cT2 := BellaNova.Vesta.commitBlindedAffine pp.ckSecondary T2 b.rT2
      let cW1 := BellaNova.Pallas.commitBlindedAffine pp.ckPrimary (W1 cT2 b.rNext1) b.rW1
      let cT1 := BellaNova.Pallas.commitBlindedAffine pp.ckPrimary (T1 cT2 b.rNext1 cW1) b.rT1
      let cW2 := BellaNova.Vesta.commitBlindedAffine pp.ckSecondary
        (W2 cT2 b.rNext1 b.rNext2 cW1 cT1) b.rW2
      G cT2 cW1 cT1 cW2 b.rNext1 b.rNext2) =ᵈ
    (do
      let b ← BlindingSchedule.uniform
      let cT2 := BellaNova.Vesta.commitBlindedAffine pp.ckSecondary #[] b.rT2
      let cW1 := BellaNova.Pallas.commitBlindedAffine pp.ckPrimary #[] b.rW1
      let cT1 := BellaNova.Pallas.commitBlindedAffine pp.ckPrimary #[] b.rT1
      let cW2 := BellaNova.Vesta.commitBlindedAffine pp.ckSecondary #[] b.rW2
      G cT2 cW1 cT1 cW2 b.rNext1 b.rNext2) := by
  refine (EvalDistEq.bind_left uniform_ordered_evalDistEq _).trans ?_
  refine EvalDistEq.trans ?_ (EvalDistEq.bind_left uniform_ordered_evalDistEq _).symm
  simp only [bind_assoc, pure_bind]
  refine EvalDistEq.bind_right _ fun rNext1 => ?_
  refine EvalDistEq.bind_right _ fun rNext2 => ?_
  exact uniform4_hide_4 ($ᵗ PallasFp) ($ᵗ VestaFp) ($ᵗ VestaFp) ($ᵗ PallasFp)
    (fun rT2 => BellaNova.Vesta.commitBlindedAffine pp.ckSecondary T2 rT2)
    (fun cT2 rW1 => BellaNova.Pallas.commitBlindedAffine pp.ckPrimary (W1 cT2 rNext1) rW1)
    (fun cT2 cW1 rT1 => BellaNova.Pallas.commitBlindedAffine pp.ckPrimary (T1 cT2 rNext1 cW1) rT1)
    (fun cT2 cW1 cT1 rW2 =>
      BellaNova.Vesta.commitBlindedAffine pp.ckSecondary (W2 cT2 rNext1 rNext2 cW1 cT1) rW2)
    (BellaNova.Vesta.commitBlindedAffine pp.ckSecondary #[])
    (BellaNova.Pallas.commitBlindedAffine pp.ckPrimary #[])
    (BellaNova.Pallas.commitBlindedAffine pp.ckPrimary #[])
    (BellaNova.Vesta.commitBlindedAffine pp.ckSecondary #[])
    (fun cT2 cW1 cT1 cW2 => G cT2 cW1 cT1 cW2 rNext1 rNext2)
    (fun f => vesta_commitBlinded_bind_hiding hPed2 hGen.blindSecondary hGen.cardSecondary T2 hT2 f)
    (fun cT2 f => pallas_commitBlinded_bind_hiding hPed1 hGen.blindPrimary hGen.cardPrimary
      (W1 cT2 rNext1) (hW1 cT2 rNext1) f)
    (fun cT2 cW1 f => pallas_commitBlinded_bind_hiding hPed1 hGen.blindPrimary hGen.cardPrimary
      (T1 cT2 rNext1 cW1) (hT1 cT2 rNext1 cW1) f)
    (fun cT2 cW1 cT1 f => vesta_commitBlinded_bind_hiding hPed2 hGen.blindSecondary
      hGen.cardSecondary (W2 cT2 rNext1 rNext2 cW1 cT1) (hW2 cT2 rNext1 rNext2 cW1 cT1) f)

private abbrev IVCHeaderAcc (arity : Nat) : Type :=
  Pallas.RelaxedR1CSInstance × Vesta.RelaxedR1CSInstance × Vesta.R1CSInstance ×
    Vector VestaFp arity × VestaFp × PallasFp

private def snarkHdrAcc {arity : Nat} (s : RecursiveSNARK arity) : IVCHeaderAcc arity :=
  (s.rU1, s.rU2, s.l_u2, s.zi, s.ri1, s.ri2)

private def simStepAcc {arity : Nat} {UserH : Type}
    (pp : PublicParams arity UserH) (z0 : Vector VestaFp arity)
    (stateAt : Nat → Vector VestaFp arity) (idx : Nat) (b : BlindingSchedule)
    (acc : IVCHeaderAcc arity) : IVCHeaderAcc arity :=
  let (rU1, rU2, l_u2, _, _, _) := acc
  let (rU1_in, rU2_cur, secFwd) := prepareSimIVCStep pp rU1 rU2 l_u2 idx b
  let zNext := stateAt (idx + 1)
  let h1Out := ivcHashPrimary pp.digest.primary (idx + 1) z0 zNext rU2_cur.toCycleInstance b.rNext1
  finishSimIVCStep pp rU1_in rU2_cur secFwd idx b zNext h1Out

private def simSuffixAcc {arity : Nat} {UserH : Type}
    (pp : PublicParams arity UserH) (z0 : Vector VestaFp arity)
    (stateAt : Nat → Vector VestaFp arity) :
    Nat → Nat → IVCHeaderAcc arity → ProbComp (PublicIVCHeader arity)
  | _, 0, (rU1F, rU2F, lu2F, zF, ri1F, ri2F) => do
      let rTnifsU2 ← $ᵗ PallasFp
      let commTnifsU2 := BellaNova.Vesta.commitBlindedAffine pp.ckSecondary #[] rTnifsU2
      pure ⟨rU1F, rU2F, lu2F, ⟨commTnifsU2⟩, zF, ri1F, ri2F⟩
  | k, m + 1, acc => do
      let b ← BlindingSchedule.uniform
      simSuffixAcc pp z0 stateAt (k + 1) m (simStepAcc pp z0 stateAt k b acc)

private noncomputable def proveStepsFrom {arity : Nat} {UserH : Type}
    (pp : PublicParams arity UserH) (advs : Nat → UserH)
    (blinds : Nat → BlindingSchedule) (k : Nat) (rem : Nat)
    (prev : RecursiveSNARK arity) : Except String (RecursiveSNARK arity) :=
  match rem with
  | 0 => pure prev
  | m + 1 => do
      let next ← RecursiveSNARK.step pp prev (advs k) (blinds 0)
      proveStepsFrom pp advs (fun j => blinds (j + 1)) (k + 1) m next

private lemma proveStepsFrom_step_append {arity : Nat} {UserH : Type}
    (pp : PublicParams arity UserH) (advs : Nat → UserH)
    (blinds : Nat → BlindingSchedule) (k m : Nat) (s : RecursiveSNARK arity) :
    (proveStepsFrom pp advs blinds k m s >>= fun prev =>
      RecursiveSNARK.step pp prev (advs (k + m)) (blinds m)) =
      proveStepsFrom pp advs blinds k (m + 1) s := by
  induction m generalizing k blinds s with
  | zero =>
      conv_lhs => rw [proveStepsFrom, pure_bind, Nat.add_zero]
      conv_rhs => rw [proveStepsFrom]
      simp only [proveStepsFrom, bind_pure]
  | succ m ih =>
      conv_lhs => rw [proveStepsFrom, bind_assoc]
      conv_rhs => rw [proveStepsFrom]
      refine bind_congr fun next => ?_
      simpa [Nat.add_assoc, Nat.add_comm 1 m] using ih (fun j => blinds (j + 1)) (k + 1) next

private lemma proveSteps_eq_init_bind_from {arity : Nat} {UserH : Type}
    (pp : PublicParams arity UserH) (z0 : Vector VestaFp arity)
    (advs : Nat → UserH) (blinds : Nat → BlindingSchedule) (m : Nat) :
    RecursiveSNARK.proveSteps pp z0 advs blinds m =
      (RecursiveSNARK.init pp z0 (advs 0) (blinds 0) >>= fun s0 =>
        proveStepsFrom pp advs (fun j => blinds (j + 1)) 1 m s0) := by
  induction m with
  | zero =>
      rw [RecursiveSNARK.proveSteps]
      simp only [proveStepsFrom, bind_pure]
  | succ m ih =>
      rw [RecursiveSNARK.proveSteps, ih, bind_assoc]
      refine bind_congr fun s0 => ?_
      simpa [Nat.add_comm 1 m] using proveStepsFrom_step_append pp advs (fun j => blinds (j + 1)) 1 m s0

private lemma except_ok_bind {ε α β : Type} (a : α) (f : α → Except ε β) :
    (Except.ok a >>= f) = f a := rfl

private lemma task_spawn_get {α : Type} (f : Unit → α) : (Task.spawn f).get = f () := rfl

private lemma except_ite_prop_throw_eq_ok {α : Type} {P : Prop} [Decidable P] (msg : String)
    (f : Unit → Except String α) (res : α) :
    (if P then (do let r ← throw msg; f r) else f ()) = Except.ok res →
    f () = Except.ok res := by
  split_ifs
  · intro h; simp [throw, throwThe, MonadExceptOf.throw] at h
  · exact id

private lemma except_ite_bool_throw_eq_ok {α : Type} (c : Bool) (msg : String)
    (f : Unit → Except String α) (res : α) :
    (if c = true then (do let r ← throw msg; f r) else f ()) = Except.ok res →
    f () = Except.ok res := by
  cases c <;> simp [throw, throwThe, MonadExceptOf.throw]

private lemma validZK_pedersen {C : Type u} {arity : Nat} {UserH : Type}
    [StepCircuit VestaFp C arity UserH] {step : C}
    {pp : PublicParams arity UserH}
    (hComp : CompiledPublicParams step pp) (hGen : ValidNovaZKGenerators pp) :
    Pallas.PedersenHomomorphic pp.ckPrimary ∧
      Vesta.PedersenHomomorphic pp.ckSecondary ∧
      pp.shapePrimary.minGenerators ≤ pp.ckPrimary.gens.size ∧
      pp.shapeSecondary.minGenerators ≤ pp.ckSecondary.gens.size := by
  have hVal := (PublicParams.isValid_eq_true_iff pp).mp hComp.valid
  refine ⟨?_, ?_, hVal.2.2.2.1, hVal.2.2.2.2.2.1⟩
  · exact Pallas.mkPedersenHomomorphic pp.ckPrimary hVal.2.2.2.2.2.2.2.1
      hGen.gensPrimary hGen.hPrimary hGen.usizePrimary hGen.orderPrimary
  · exact Vesta.mkPedersenHomomorphic pp.ckSecondary hVal.2.2.2.2.2.2.2.2.1
      hGen.gensSecondary hGen.hSecondary hGen.usizeSecondary hGen.orderSecondary

private lemma init_hdrAcc_eq {C : Type u} {arity : Nat} {UserH : Type}
    [StepCircuit VestaFp C arity UserH] {step : C}
    {stepSpec : Spec VestaFp UserH (Vec arity) (Vec arity)}
    {pp : PublicParams arity UserH}
    (_hComp : CompiledPublicParams step pp) (_hStep : LawfulStepCircuit step stepSpec)
    (hPed1 : Pallas.PedersenHomomorphic pp.ckPrimary)
    (z0 z1 : Vector VestaFp arity) (userAdvice : UserH) (b : BlindingSchedule)
    {s0 : RecursiveSNARK arity}
    (hs0 : RecursiveSNARK.init pp z0 userAdvice b = .ok s0)
    (heval : pp.evalStep userAdvice z0 = z1) :
    let rU1_0 := Pallas.RelaxedR1CSInstance.default 2
    let rW1_0 := RelaxedR1CSWitness.default pp.shapePrimary
    let rU2_0 := Vesta.RelaxedR1CSInstance.default 2
    let h1Out (rNext1 : VestaFp) :=
      ivcHashPrimary pp.digest.primary 1 z0 z1 rU2_0.toCycleInstance rNext1
    let pub1 (rNext1 : VestaFp) : Array VestaFp := #[h1Out rNext1, VestaFp.zero]
    let adv1 (rNext1 : VestaFp) : PrimaryAdvice arity UserH :=
      PrimaryAdvice.mkBase userAdvice pp.digest.primary z0 rNext1
    let W1 (rNext1 : VestaFp) : Array VestaFp := pp.compiledPrimary.witgen (adv1 rNext1) (pub1 rNext1)
    let T1 (_ : BellaNova.Vesta.Affine) (rNext1 : VestaFp) (_ : BellaNova.Pallas.Affine) :
        Array VestaFp :=
      computeCrossTerm pp.shapePrimary rU1_0.u
        (R1CSShape.assembleRelaxed rW1_0.W rU1_0.u rU1_0.x)
        (R1CSShape.assemble (W1 rNext1) (pub1 rNext1))
    let u1_of (cW1 : BellaNova.Pallas.Affine) (rNext1 : VestaFp) : Pallas.R1CSInstance :=
      ⟨cW1, pub1 rNext1⟩
    let rU1_of (cW1 cT1 : BellaNova.Pallas.Affine) (rNext1 : VestaFp) :
        Pallas.RelaxedR1CSInstance :=
      rU1_0.fold (u1_of cW1 rNext1) cT1
        (Pallas.NIFS.challenge pp.digest.secondary rU1_0 (u1_of cW1 rNext1) cT1)
    let h2Out_of (cW1 cT1 : BellaNova.Pallas.Affine) (rNext1 : VestaFp) (rNext2 : PallasFp) :=
      ivcHashSecondary pp.digest.secondary 1 (rU1_of cW1 cT1 rNext1).toCycleInstance rNext2
    let pub2_of (cW1 cT1 : BellaNova.Pallas.Affine) (rNext1 : VestaFp) (rNext2 : PallasFp) :
        Array PallasFp :=
      #[PallasFp.ofNat (h1Out rNext1).toNat, h2Out_of cW1 cT1 rNext1 rNext2]
    let adv2_of (cW1 cT1 : BellaNova.Pallas.Affine) (rNext1 : VestaFp) (rNext2 : PallasFp) :
        SecondaryAdvice :=
      SecondaryAdvice.mkBase pp.digest.secondary
        (u1_of cW1 rNext1).toCycleInstance cT1.toCurvePoint rNext2
    let W2_of (_ : BellaNova.Vesta.Affine) (rNext1 : VestaFp) (rNext2 : PallasFp)
        (cW1 cT1 : BellaNova.Pallas.Affine) : Array PallasFp :=
      pp.compiledSecondary.witgen (adv2_of cW1 cT1 rNext1 rNext2)
        (pub2_of cW1 cT1 rNext1 rNext2)
    let cW1 := BellaNova.Pallas.commitBlindedAffine pp.ckPrimary (W1 b.rNext1) b.rW1
    let cT1 := BellaNova.Pallas.commitBlindedAffine pp.ckPrimary
      (T1 BellaNova.Vesta.Affine.inf b.rNext1 cW1) b.rT1
    let cW2 := BellaNova.Vesta.commitBlindedAffine pp.ckSecondary
      (W2_of BellaNova.Vesta.Affine.inf b.rNext1 b.rNext2 cW1 cT1) b.rW2
    snarkHdrAcc s0 = (rU1_of cW1 cT1 b.rNext1, rU2_0,
      ⟨cW2, pub2_of cW1 cT1 b.rNext1 b.rNext2⟩, z1, b.rNext1, b.rNext2) ∧
    (∀ adv p, (pp.compiledPrimary.witgen adv p).size ≤ pp.ckPrimary.gens.size) ∧
    (∀ adv p, (pp.compiledSecondary.witgen adv p).size ≤ pp.ckSecondary.gens.size) := by
  dsimp only [RecursiveSNARK.init, RecursiveSNARK.proveStep] at hs0
  replace hs0 := except_ite_prop_throw_eq_ok _ _ _ hs0
  rcases (except_bind_eq_ok_iff _ _ _).mp hs0 with ⟨u1, hu1, hs0⟩
  rcases (Pallas.commitWitnessChecked_eq_ok_iff _ _ _ _).mp hu1 with ⟨hW1Sz, hu1Eq⟩
  replace hs0 := except_ite_bool_throw_eq_ok _ _ _ _ hs0
  rcases (except_bind_eq_ok_iff _ _ _).mp hs0 with ⟨⟨T1', commT1'⟩, hT1, hs0⟩
  rcases (Pallas.commitTChecked_eq_ok_iff _ _ _ _ _ _ _ _).mp hT1 with
    ⟨_, hCons1, _, _, _, _, hT1Eq⟩
  rcases (except_bind_eq_ok_iff _ _ _).mp hs0 with ⟨rU1', hrU1', hs0⟩
  rcases (Pallas.RelaxedR1CSInstance.foldChecked_eq_ok_iff _ _ _ _ _).mp hrU1' with ⟨_, hrU1Eq⟩
  rcases (except_bind_eq_ok_iff _ _ _).mp hs0 with ⟨l_u2, hl_u2, hs0⟩
  rcases (Vesta.commitWitnessChecked_eq_ok_iff _ _ _ _).mp hl_u2 with ⟨hW2Sz, hl_u2Eq⟩
  replace hs0 := except_ite_bool_throw_eq_ok _ _ _ _ hs0
  rcases (except_bind_eq_ok_iff _ _ _).mp hs0 with ⟨rW1', _, hs0⟩
  cases hs0
  have heval' : pp.evalStep userAdvice z0 = z1 := heval
  let rU1_0 := Pallas.RelaxedR1CSInstance.default 2
  let rW1_0 := RelaxedR1CSWitness.default pp.shapePrimary
  let rU2_0 := Vesta.RelaxedR1CSInstance.default 2
  let h1Out := ivcHashPrimary pp.digest.primary 1 z0 z1 rU2_0.toCycleInstance b.rNext1
  let pub1 : Array VestaFp := #[h1Out, VestaFp.zero]
  let adv1 : PrimaryAdvice arity UserH := PrimaryAdvice.mkBase userAdvice pp.digest.primary z0 b.rNext1
  let W1 : Array VestaFp := pp.compiledPrimary.witgen adv1 pub1
  let T1 := computeCrossTerm pp.shapePrimary rU1_0.u
    (R1CSShape.assembleRelaxed rW1_0.W rU1_0.u rU1_0.x) (R1CSShape.assemble W1 pub1)
  let cW1 := BellaNova.Pallas.commitBlindedAffine pp.ckPrimary W1 b.rW1
  let u1_exp : Pallas.R1CSInstance := ⟨cW1, pub1⟩
  let cT1 := BellaNova.Pallas.commitBlindedAffine pp.ckPrimary T1 b.rT1
  let rU1_exp := rU1_0.fold u1_exp cT1 (Pallas.NIFS.challenge pp.digest.secondary rU1_0 u1_exp cT1)
  let h2Out := ivcHashSecondary pp.digest.secondary 1 rU1_exp.toCycleInstance b.rNext2
  let pub2 : Array PallasFp := #[PallasFp.ofNat h1Out.toNat, h2Out]
  let adv2 : SecondaryAdvice :=
    SecondaryAdvice.mkBase pp.digest.secondary u1_exp.toCycleInstance cT1.toCurvePoint b.rNext2
  let W2 : Array PallasFp := pp.compiledSecondary.witgen adv2 pub2
  let cW2 := BellaNova.Vesta.commitBlindedAffine pp.ckSecondary W2 b.rW2
  have hu1Eq' : u1 = u1_exp := by
    rw [hu1Eq]; dsimp only [Pallas.commitWitness, u1_exp, cW1, W1, adv1, pub1, h1Out, rU2_0]
    rw [encodePub_vec2_eq_array, heval']
  let w1_0 : R1CSWitness VestaFp :=
    { W := pp.compiledPrimary.witgen (PrimaryAdvice.mkBase userAdvice pp.digest.primary z0 b.rNext1)
        (PubShape.encodePub (T := Vec 2) #v[ivcHashPrimary pp.digest.primary 1 z0
          (pp.evalStep userAdvice z0) (Vesta.RelaxedR1CSInstance.default 2).toCycleInstance
          b.rNext1, VestaFp.zero]),
      rW := b.rW1 }
  have hT1Spec := Pallas.commitT_eq_spec hPed1 pp.shapePrimary rU1_0 rW1_0 u1 w1_0 b.rT1 hCons1
  have hw1_0_W : w1_0.W = W1 := by
    dsimp only [w1_0, W1, adv1, pub1, h1Out, rU2_0]
    rw [encodePub_vec2_eq_array, heval']
  have hcommT1Eq' : commT1' = cT1 := by
    have hSnd := congrArg Prod.snd hT1Eq
    dsimp only at hSnd
    rw [hSnd, hT1Spec.2, hT1Spec.1, hu1Eq', hw1_0_W]
  have hrU1Eq' : rU1' = rU1_exp := by
    rw [hrU1Eq, hu1Eq', hcommT1Eq']
  have hl_u2Eq' : l_u2 = ⟨cW2, pub2⟩ := by
    rw [hl_u2Eq]; dsimp only [Vesta.commitWitness, cW2, W2, adv2, pub2, h2Out]
    rw [encodePub_vec2_eq_array (F := PallasFp), hu1Eq', hcommT1Eq', hrU1Eq', heval']
  refine ⟨?_, ?_, ?_⟩
  · dsimp only [snarkHdrAcc]
    rw [hrU1Eq', hl_u2Eq', heval']
  · intro adv p
    simpa only [Compiled.witgen_size] using hW1Sz
  · intro adv p
    simpa only [Compiled.witgen_size] using hW2Sz

private lemma step_hdrAcc_eq {arity : Nat} {UserH : Type}
    {pp : PublicParams arity UserH}
    (hPed2 : Vesta.PedersenHomomorphic pp.ckSecondary)
    (hVal : pp.shapePrimary.minGenerators ≤ pp.ckPrimary.gens.size ∧
      pp.shapeSecondary.minGenerators ≤ pp.ckSecondary.gens.size)
    (hPrimLe : ∀ adv p, (pp.compiledPrimary.witgen adv p).size ≤ pp.ckPrimary.gens.size)
    (hSecLe : ∀ adv p, (pp.compiledSecondary.witgen adv p).size ≤ pp.ckSecondary.gens.size)
    {z0 zNext : Vector VestaFp arity} {k : Nat} (_hk : 0 < k)
    {s s' : RecursiveSNARK arity}
    (hz0 : s.z0 = z0) (hi : s.i = k) (_hrU1x : s.rU1.x.size = 2)
    (_hrU2x : s.rU2.x.size = 2) (_hlu2x : s.l_u2.x.size = 2)
    (userAdvice : UserH) (b : BlindingSchedule)
    (hs' : RecursiveSNARK.step pp s userAdvice b = .ok s')
    (heval : pp.evalStep userAdvice s.zi = zNext) :
    let T2 : Array PallasFp :=
      computeCrossTerm pp.shapeSecondary s.rU2.u
        (R1CSShape.assembleRelaxed s.rW2.W s.rU2.u s.rU2.x)
        (R1CSShape.assemble s.l_w2.W s.l_u2.x)
    let rU2_of (cT2 : BellaNova.Vesta.Affine) : Vesta.RelaxedR1CSInstance :=
      s.rU2.fold s.l_u2 cT2 (Vesta.NIFS.challenge pp.digest.primary s.rU2 s.l_u2 cT2)
    let secFwd : VestaFp := VestaFp.ofNat (s.l_u2.x.getD 1 PallasFp.zero).toNat
    let h1Out_of (cT2 : BellaNova.Vesta.Affine) (rNext1 : VestaFp) :=
      ivcHashPrimary pp.digest.primary (k + 1) z0 zNext (rU2_of cT2).toCycleInstance rNext1
    let pub1_of (cT2 : BellaNova.Vesta.Affine) (rNext1 : VestaFp) : Array VestaFp :=
      #[h1Out_of cT2 rNext1, secFwd]
    let adv1_of (cT2 : BellaNova.Vesta.Affine) (rNext1 : VestaFp) : PrimaryAdvice arity UserH :=
      { userAdvice := userAdvice, ppDigest := pp.digest.primary, i := VestaFp.ofNat k,
        z0 := z0, zi := s.zi, U2 := s.rU2.toCycleInstance, u2 := s.l_u2.toCycleInstance,
        commT2 := cT2.toCurvePoint, ri := s.ri1, rNext := rNext1 }
    let W1_of (cT2 : BellaNova.Vesta.Affine) (rNext1 : VestaFp) : Array VestaFp :=
      pp.compiledPrimary.witgen (adv1_of cT2 rNext1) (pub1_of cT2 rNext1)
    let T1_of (cT2 : BellaNova.Vesta.Affine) (rNext1 : VestaFp) (_ : BellaNova.Pallas.Affine) :
        Array VestaFp :=
      computeCrossTerm pp.shapePrimary s.rU1.u
        (R1CSShape.assembleRelaxed s.rW1.W s.rU1.u s.rU1.x)
        (R1CSShape.assemble (W1_of cT2 rNext1) (pub1_of cT2 rNext1))
    let u1_of (cT2 : BellaNova.Vesta.Affine) (rNext1 : VestaFp) (cW1 : BellaNova.Pallas.Affine) :
        Pallas.R1CSInstance :=
      ⟨cW1, pub1_of cT2 rNext1⟩
    let rU1_of (cT2 : BellaNova.Vesta.Affine) (rNext1 : VestaFp)
        (cW1 cT1 : BellaNova.Pallas.Affine) : Pallas.RelaxedR1CSInstance :=
      s.rU1.fold (u1_of cT2 rNext1 cW1) cT1
        (Pallas.NIFS.challenge pp.digest.secondary s.rU1 (u1_of cT2 rNext1 cW1) cT1)
    let h2Out_of (cT2 : BellaNova.Vesta.Affine) (rNext1 : VestaFp) (rNext2 : PallasFp)
        (cW1 cT1 : BellaNova.Pallas.Affine) : PallasFp :=
      ivcHashSecondary pp.digest.secondary (k + 1) (rU1_of cT2 rNext1 cW1 cT1).toCycleInstance rNext2
    let pub2_of (cT2 : BellaNova.Vesta.Affine) (rNext1 : VestaFp) (rNext2 : PallasFp)
        (cW1 cT1 : BellaNova.Pallas.Affine) : Array PallasFp :=
      #[PallasFp.ofNat (h1Out_of cT2 rNext1).toNat, h2Out_of cT2 rNext1 rNext2 cW1 cT1]
    let adv2_of (cT2 : BellaNova.Vesta.Affine) (rNext1 : VestaFp) (rNext2 : PallasFp)
        (cW1 cT1 : BellaNova.Pallas.Affine) : SecondaryAdvice :=
      { ppDigest := pp.digest.secondary, i := PallasFp.ofNat k, U1 := s.rU1.toCycleInstance,
        u1 := (u1_of cT2 rNext1 cW1).toCycleInstance, commT1 := cT1.toCurvePoint,
        ri := s.ri2, rNext := rNext2 }
    let W2_of (cT2 : BellaNova.Vesta.Affine) (rNext1 : VestaFp) (rNext2 : PallasFp)
        (cW1 cT1 : BellaNova.Pallas.Affine) : Array PallasFp :=
      pp.compiledSecondary.witgen (adv2_of cT2 rNext1 rNext2 cW1 cT1)
        (pub2_of cT2 rNext1 rNext2 cW1 cT1)
    let cT2 := BellaNova.Vesta.commitBlindedAffine pp.ckSecondary T2 b.rT2
    let cW1 := BellaNova.Pallas.commitBlindedAffine pp.ckPrimary (W1_of cT2 b.rNext1) b.rW1
    let cT1 := BellaNova.Pallas.commitBlindedAffine pp.ckPrimary (T1_of cT2 b.rNext1 cW1) b.rT1
    let cW2 := BellaNova.Vesta.commitBlindedAffine pp.ckSecondary
      (W2_of cT2 b.rNext1 b.rNext2 cW1 cT1) b.rW2
    snarkHdrAcc s' = (rU1_of cT2 b.rNext1 cW1 cT1, rU2_of cT2,
      ⟨cW2, pub2_of cT2 b.rNext1 b.rNext2 cW1 cT1⟩, zNext, b.rNext1, b.rNext2) ∧
    T2.size ≤ pp.ckSecondary.gens.size ∧
    (∀ cT2' rN1, (W1_of cT2' rN1).size ≤ pp.ckPrimary.gens.size) ∧
    (∀ cT2' rN1 cW1', (T1_of cT2' rN1 cW1').size ≤ pp.ckPrimary.gens.size) ∧
    (∀ cT2' rN1 rN2 cW1' cT1', (W2_of cT2' rN1 rN2 cW1' cT1').size ≤ pp.ckSecondary.gens.size) := by
  dsimp only [RecursiveSNARK.step, RecursiveSNARK.proveStep] at hs'
  replace hs' := except_ite_bool_throw_eq_ok _ _ _ _ hs'
  replace hs' := except_ite_prop_throw_eq_ok _ _ _ hs'
  replace hs' := except_ite_bool_throw_eq_ok _ _ _ _ hs'
  rcases (except_bind_eq_ok_iff _ _ _).mp hs' with ⟨⟨T2', commT2'⟩, hT2, hs'⟩
  rcases (Vesta.commitTChecked_eq_ok_iff _ _ _ _ _ _ _ _).mp hT2 with
    ⟨_, hCons2, _, _, _, _, hT2Eq⟩
  rcases (except_bind_eq_ok_iff _ _ _).mp hs' with ⟨rU2', hrU2', hs'⟩
  rcases (Vesta.RelaxedR1CSInstance.foldChecked_eq_ok_iff _ _ _ _ _).mp hrU2' with ⟨_, hrU2Eq⟩
  replace hs' := except_ite_bool_throw_eq_ok _ _ _ _ hs'
  replace hs' := except_ite_bool_throw_eq_ok _ _ _ _ hs'
  replace hs' := except_ite_bool_throw_eq_ok _ _ _ _ hs'
  rcases (except_bind_eq_ok_iff _ _ _).mp hs' with ⟨commT1', hcommT1', hs'⟩
  rcases (Pallas.commitBlindedAffineChecked_eq_ok_iff _ _ _ _).mp hcommT1' with ⟨_, hcommT1Eq⟩
  rcases (except_bind_eq_ok_iff _ _ _).mp hs' with ⟨u1, hu1, hs'⟩
  rcases (Pallas.commitWitnessChecked_eq_ok_iff _ _ _ _).mp hu1 with ⟨_, hu1Eq⟩
  rcases (except_bind_eq_ok_iff _ _ _).mp hs' with ⟨rU1', hrU1', hs'⟩
  rcases (Pallas.RelaxedR1CSInstance.foldChecked_eq_ok_iff _ _ _ _ _).mp hrU1' with ⟨_, hrU1Eq⟩
  rcases (except_bind_eq_ok_iff _ _ _).mp hs' with ⟨l_u2, hl_u2, hs'⟩
  rcases (Vesta.commitWitnessChecked_eq_ok_iff _ _ _ _).mp hl_u2 with ⟨_, hl_u2Eq⟩
  replace hs' := except_ite_bool_throw_eq_ok _ _ _ _ hs'
  rcases (except_bind_eq_ok_iff _ _ _).mp hs' with ⟨rW1', _, hs'⟩
  rcases (except_bind_eq_ok_iff _ _ _).mp hs' with ⟨rW2', _, hs'⟩
  cases hs'
  have hT2Spec := Vesta.commitT_eq_spec hPed2 pp.shapeSecondary s.rU2 s.rW2 s.l_u2 s.l_w2 b.rT2 hCons2
  have hT2Snd : commT2' = (Vesta.commitT pp.shapeSecondary pp.ckSecondary s.rU2 s.rW2
      s.l_u2 s.l_w2 b.rT2).2 := congrArg Prod.snd hT2Eq
  let T2 := computeCrossTerm pp.shapeSecondary s.rU2.u
    (R1CSShape.assembleRelaxed s.rW2.W s.rU2.u s.rU2.x) (R1CSShape.assemble s.l_w2.W s.l_u2.x)
  let cT2 := BellaNova.Vesta.commitBlindedAffine pp.ckSecondary T2 b.rT2
  let rU2_exp := s.rU2.fold s.l_u2 cT2 (Vesta.NIFS.challenge pp.digest.primary s.rU2 s.l_u2 cT2)
  let secFwd := VestaFp.ofNat (s.l_u2.x.getD 1 PallasFp.zero).toNat
  let h1Out := ivcHashPrimary pp.digest.primary (k + 1) z0 zNext rU2_exp.toCycleInstance b.rNext1
  let pub1 : Array VestaFp := #[h1Out, secFwd]
  let adv1 : PrimaryAdvice arity UserH :=
    { userAdvice := userAdvice, ppDigest := pp.digest.primary, i := VestaFp.ofNat k,
      z0 := z0, zi := s.zi, U2 := s.rU2.toCycleInstance, u2 := s.l_u2.toCycleInstance,
      commT2 := cT2.toCurvePoint, ri := s.ri1, rNext := b.rNext1 }
  let W1 : Array VestaFp := pp.compiledPrimary.witgen adv1 pub1
  let T1 := computeCrossTerm pp.shapePrimary s.rU1.u
    (R1CSShape.assembleRelaxed s.rW1.W s.rU1.u s.rU1.x) (R1CSShape.assemble W1 pub1)
  let cW1 := BellaNova.Pallas.commitBlindedAffine pp.ckPrimary W1 b.rW1
  let cT1 := BellaNova.Pallas.commitBlindedAffine pp.ckPrimary T1 b.rT1
  let u1_exp : Pallas.R1CSInstance := ⟨cW1, pub1⟩
  let rU1_exp := s.rU1.fold u1_exp cT1 (Pallas.NIFS.challenge pp.digest.secondary s.rU1 u1_exp cT1)
  let h2Out := ivcHashSecondary pp.digest.secondary (k + 1) rU1_exp.toCycleInstance b.rNext2
  let pub2 : Array PallasFp := #[PallasFp.ofNat h1Out.toNat, h2Out]
  let adv2 : SecondaryAdvice :=
    { ppDigest := pp.digest.secondary, i := PallasFp.ofNat k, U1 := s.rU1.toCycleInstance,
      u1 := u1_exp.toCycleInstance, commT1 := cT1.toCurvePoint, ri := s.ri2, rNext := b.rNext2 }
  let W2 : Array PallasFp := pp.compiledSecondary.witgen adv2 pub2
  let cW2 := BellaNova.Vesta.commitBlindedAffine pp.ckSecondary W2 b.rW2
  have hTaskEval : (Task.spawn fun _ : Unit => pp.evalStep userAdvice s.zi).get = zNext := heval
  have hcommT2Eq' : commT2' = cT2 := by
    rw [hT2Snd, hT2Spec.2, hT2Spec.1]
  have hrU2Eq' : rU2' = rU2_exp := by
    dsimp only at hrU2Eq
    rw [hrU2Eq, hcommT2Eq']
  have hPub1Step : PubShape.encodePub (T := Vec 2)
      #v[ivcHashPrimary pp.digest.primary (s.i + 1) s.z0
        (Task.spawn fun _ => pp.evalStep userAdvice s.zi).get rU2'.toCycleInstance b.rNext1,
        VestaFp.ofNat (s.l_u2.x.getD 1 PallasFp.zero).toNat] = pub1 := by
    rw [encodePub_vec2_eq_array (F := VestaFp), hTaskEval, hz0, hi, hrU2Eq']
  have hCTfst : ∀ shape u1 z1 z2,
      (Pallas.computeCrossTermAndSatFast shape u1 z1 z2).1 =
      computeCrossTerm shape u1 z1 z2 := fun shape u1 z1 z2 =>
    (Pallas.computeCrossTermAndSatFast_spec shape u1 z1 z2).1
  have hcommT1Eq' : commT1' = cT1 := by
    dsimp only at hcommT1Eq
    rw [hcommT1Eq, hCTfst, hcommT2Eq', hPub1Step, hz0, hi]
  have hu1Eq' : u1 = u1_exp := by
    dsimp only at hu1Eq
    rw [hu1Eq]; dsimp only [Pallas.commitWitness]
    rw [hcommT2Eq', hPub1Step, hz0, hi]
  have hrU1Eq' : rU1' = rU1_exp := by
    rw [hrU1Eq, hu1Eq', hcommT1Eq']
  have hPub2Step : PubShape.encodePub (T := Vec 2)
      #v[PallasFp.ofNat (ivcHashPrimary pp.digest.primary (s.i + 1) s.z0
        (Task.spawn fun _ => pp.evalStep userAdvice s.zi).get rU2'.toCycleInstance b.rNext1).toNat,
        ivcHashSecondary pp.digest.secondary (s.i + 1) rU1'.toCycleInstance b.rNext2] = pub2 := by
    rw [encodePub_vec2_eq_array (F := PallasFp), hTaskEval, hz0, hi, hrU2Eq', hrU1Eq']
  have hl_u2Eq' : l_u2 = ⟨cW2, pub2⟩ := by
    rw [hl_u2Eq]; dsimp only [Vesta.commitWitness]
    rw [hPub2Step, hu1Eq', hcommT1Eq', hi]
  refine ⟨?_, ?_, fun _ _ => hPrimLe _ _, fun cT2' rN1 _ => ?_, fun _ _ _ _ _ => hSecLe _ _⟩
  · dsimp only [snarkHdrAcc]
    rw [hrU1Eq', hrU2Eq', hl_u2Eq', hTaskEval]
  · rw [computeCrossTerm_size]
    exact le_trans (Nat.le_max_right _ _) hVal.2
  · rw [computeCrossTerm_size]
    exact le_trans (Nat.le_max_right _ _) hVal.1

private lemma ivcInvariant_nifsU2_proveChecked_ok {C : Type u} {arity : Nat} {UserH : Type}
    [StepCircuit VestaFp C arity UserH] {step : C}
    {stepSpec : Spec VestaFp UserH (Vec arity) (Vec arity)}
    {pp : PublicParams arity UserH}
    (hComp : CompiledPublicParams step pp) (hPed2 : Vesta.PedersenHomomorphic pp.ckSecondary)
    {z0 : Vector VestaFp arity} {k : Nat} {last : RecursiveSNARK arity}
    (hInv : IVCInvariant stepSpec pp z0 k last) (rT : PallasFp) :
    Vesta.NIFS.proveChecked pp.digest.primary pp.shapeSecondary pp.ckSecondary
      last.rU2 last.rW2 last.l_u2 last.l_w2 rT =
      .ok (Vesta.NIFS.prove pp.digest.primary pp.shapeSecondary pp.ckSecondary
        last.rU2 last.rW2 last.l_u2 last.l_w2 rT) := by
  have hIsSat2 := (Vesta.isSatRelaxed_eq_true_iff hPed2 pp.shapeSecondary last.rU2 last.rW2).mp
    hInv.sat_rU2
  have hIsSatL2 := (Vesta.isSat_eq_true_iff pp.shapeSecondary pp.ckSecondary last.l_u2 last.l_w2).mp
    hInv.sat_l_u2
  have hSecPub : pp.shapeSecondary.numPub = 2 := by
    have hcomp := hComp.secComp
    unfold compileSecondaryAugmented compileWithPubShape Circuit.compile at hcomp
    rw [hComp.shapeSec]
    simpa [R1CSShape.ofCompiled, R1CSShape.numPub, pubWidth_vec] using (compileOps_spec hcomp).1
  refine (Vesta.NIFS.proveChecked_eq_ok_iff _ _ _ _ _ _ _ _ _).mpr ?_
  exact ⟨hIsSat2.2.1.1, hIsSat2.1, hIsSat2.2.1.2.1, hIsSat2.2.1.2.2.1,
    hIsSatL2.2.1.2.1, by rw [hInv.rU2_x_size, hSecPub], by rw [hInv.l_u2_x_size, hSecPub], rfl⟩

private noncomputable def realSuffixVec {arity : Nat} {UserH : Type}
    (pp : PublicParams arity UserH) (advs : Nat → UserH)
    (k rem : Nat) (prev : RecursiveSNARK arity) : ProbComp (Option (PublicIVCHeader arity)) := do
  let bs ← BlindingSchedule.uniformVec rem
  let rTnifsU2 ← $ᵗ PallasFp
  let res : Except String (PublicIVCHeader arity) := do
    let last ← proveStepsFrom pp advs (fun j => bs.toArray.getD j {}) k rem prev
    let (nifsU2, _, _) ← Vesta.NIFS.proveChecked pp.digest.primary pp.shapeSecondary
      pp.ckSecondary last.rU2 last.rW2 last.l_u2 last.l_w2 rTnifsU2
    pure ⟨last.rU1, last.rU2, last.l_u2, nifsU2, last.zi, last.ri1, last.ri2⟩
  pure res.toOption

private lemma simSuffixAcc_eq_simIVCHeaderWithStates {arity : Nat} {UserH : Type}
    (pp : PublicParams arity UserH) (z0 : Vector VestaFp arity)
    (stateAt : Nat → Vector VestaFp arity) :
    ∀ (rem k : Nat) (acc : IVCHeaderAcc arity),
      simSuffixAcc pp z0 stateAt k rem acc =ᵈ
        (do
          let bs ← BlindingSchedule.uniformVec rem
          let rTnifsU2 ← $ᵗ PallasFp
          let (rU1F, rU2F, lu2F, zF, ri1F, ri2F) :=
            (List.range rem).foldl
              (fun a idx => simStepAcc pp z0 stateAt (k + idx) (bs.toArray.getD idx {}) a) acc
          let commTnifsU2 := BellaNova.Vesta.commitBlindedAffine pp.ckSecondary #[] rTnifsU2
          pure ⟨rU1F, rU2F, lu2F, ⟨commTnifsU2⟩, zF, ri1F, ri2F⟩)
  | 0, k, (rU1F, rU2F, lu2F, zF, ri1F, ri2F) => by
      simp [simSuffixAcc, BlindingSchedule.uniformVec, pure_bind]
  | m + 1, k, acc => by
      have ih := simSuffixAcc_eq_simIVCHeaderWithStates pp z0 stateAt m (k + 1)
      refine EvalDistEq.trans ?_ (EvalDistEq.bind_left (uniformVec_succ_evalDistEq m) _).symm
      simp only [bind_assoc, pure_bind, List.range_succ_eq_map, List.foldl_cons, List.foldl_map,
        Nat.add_zero, consBlinds_getD_zero, consBlinds_getD_succ]
      refine EvalDistEq.bind_right _ fun b0 => ?_
      simpa [simStepAcc, Nat.add_assoc, Nat.add_comm 1] using ih (simStepAcc pp z0 stateAt k b0 acc)

private lemma realSuffixVec_hiding {C : Type u} {arity : Nat} {UserH : Type}
    [StepCircuit VestaFp C arity UserH] {step : C}
    {stepSpec : Spec VestaFp UserH (Vec arity) (Vec arity)}
    {pp : PublicParams arity UserH}
    (hComp : CompiledPublicParams step pp) (hStep : LawfulStepCircuit step stepSpec)
    (hGen : ValidNovaZKGenerators pp)
    (hPed1 : Pallas.PedersenHomomorphic pp.ckPrimary)
    (hPed2 : Vesta.PedersenHomomorphic pp.ckSecondary)
    (hVal : pp.shapePrimary.minGenerators ≤ pp.ckPrimary.gens.size ∧
      pp.shapeSecondary.minGenerators ≤ pp.ckSecondary.gens.size)
    (hPrimLe : ∀ adv p, (pp.compiledPrimary.witgen adv p).size ≤ pp.ckPrimary.gens.size)
    (hSecLe : ∀ adv p, (pp.compiledSecondary.witgen adv p).size ≤ pp.ckSecondary.gens.size)
    (traj : Nat → Vector VestaFp arity) (advs : Nat → UserH) (extraSteps : Nat)
    (hPre : ∀ j ≤ extraSteps, stepSpec.pre (traj j))
    (hExact : ∀ j ≤ extraSteps, ExactHonestStep step (advs j) (traj j) (traj (j + 1)))
    (hNoWrap : (extraSteps + 1) * 2 ^ nifsChallBits < min Pasta.p Pasta.q) :
    ∀ (rem k : Nat) (_hk : 1 ≤ k) (_hSum : k + rem = extraSteps + 1) (prev : RecursiveSNARK arity),
      IVCInvariant stepSpec pp (traj 0) k prev →
      prev.zi = traj k →
      realSuffixVec pp advs k rem prev =ᵈ
        (some <$> simSuffixAcc pp (traj 0) traj k rem (snarkHdrAcc prev))
  | 0, k, _hk, _hSum, last, hInv, hzi => by
      have hOk : ∀ rT : PallasFp,
          Vesta.NIFS.proveChecked pp.digest.primary pp.shapeSecondary pp.ckSecondary
            last.rU2 last.rW2 last.l_u2 last.l_w2 rT =
          .ok (Vesta.NIFS.prove pp.digest.primary pp.shapeSecondary pp.ckSecondary
            last.rU2 last.rW2 last.l_u2 last.l_w2 rT) :=
        ivcInvariant_nifsU2_proveChecked_ok hComp hPed2 hInv
      have hCT2 := fun rT =>
        Vesta.commitT_eq_spec hPed2 pp.shapeSecondary last.rU2 last.rW2 last.l_u2 last.l_w2 rT
          (le_trans (Nat.le_max_right _ _) hVal.2)
      let T : Array PallasFp := computeCrossTerm pp.shapeSecondary last.rU2.u
        (R1CSShape.assembleRelaxed last.rW2.W last.rU2.u last.rU2.x)
        (R1CSShape.assemble last.l_w2.W last.l_u2.x)
      have hTSize : T.size ≤ pp.ckSecondary.gens.size := by
        rw [computeCrossTerm_size]
        exact le_trans (Nat.le_max_right _ _) hVal.2
      simp only [realSuffixVec, simSuffixAcc, BlindingSchedule.uniformVec, proveStepsFrom,
        pure_bind, map_eq_bind_pure_comp, bind_assoc]
      have hRewrite :
          (fun rTnifsU2 : PallasFp =>
            (pure (do
              let last_1 ← Except.ok last
              let (nifsU2, _, _) ← Vesta.NIFS.proveChecked pp.digest.primary pp.shapeSecondary
                pp.ckSecondary last_1.rU2 last_1.rW2 last_1.l_u2 last_1.l_w2 rTnifsU2
              Except.ok (PublicIVCHeader.mk last_1.rU1 last_1.rU2 last_1.l_u2 nifsU2
                last_1.zi last_1.ri1 last_1.ri2)).toOption : ProbComp (Option (PublicIVCHeader arity)))) =
          (fun rTnifsU2 : PallasFp =>
            (pure (some (PublicIVCHeader.mk last.rU1 last.rU2 last.l_u2
              ⟨BellaNova.Vesta.commitBlindedAffine pp.ckSecondary T rTnifsU2⟩
              last.zi last.ri1 last.ri2)) :
              ProbComp (Option (PublicIVCHeader arity)))) := by
        funext rT
        rw [except_ok_bind, hOk rT, except_ok_bind]
        dsimp only [Vesta.NIFS.prove]
        rw [(hCT2 rT).2, (hCT2 rT).1]
        rfl
      have hFinal :
          (($ᵗ PallasFp) >>= fun rTnifsU2 =>
            (pure (some (PublicIVCHeader.mk last.rU1 last.rU2 last.l_u2
              ⟨BellaNova.Vesta.commitBlindedAffine pp.ckSecondary T rTnifsU2⟩
              last.zi last.ri1 last.ri2)) :
              ProbComp (Option (PublicIVCHeader arity)))) =ᵈ
          (($ᵗ PallasFp) >>= fun rTnifsU2 =>
            (pure (some (PublicIVCHeader.mk last.rU1 last.rU2 last.l_u2
              ⟨BellaNova.Vesta.commitBlindedAffine pp.ckSecondary #[] rTnifsU2⟩
              last.zi last.ri1 last.ri2)) :
              ProbComp (Option (PublicIVCHeader arity)))) :=
        vesta_commitBlinded_bind_hiding hPed2 hGen.blindSecondary hGen.cardSecondary T hTSize
          (fun comm => pure (some (PublicIVCHeader.mk last.rU1 last.rU2 last.l_u2
            ⟨comm⟩ last.zi last.ri1 last.ri2)))
      calc (($ᵗ PallasFp) >>= fun rTnifsU2 =>
            pure (do
              let last_1 ← Except.ok last
              let (nifsU2, _, _) ← Vesta.NIFS.proveChecked pp.digest.primary pp.shapeSecondary
                pp.ckSecondary last_1.rU2 last_1.rW2 last_1.l_u2 last_1.l_w2 rTnifsU2
              Except.ok (PublicIVCHeader.mk last_1.rU1 last_1.rU2 last_1.l_u2 nifsU2
                last_1.zi last_1.ri1 last_1.ri2)).toOption)
          = _ := by rw [hRewrite]
        _ =ᵈ _ := hFinal
        _ = (do let rTnifsU2 ← $ᵗ PallasFp; pure (some ⟨last.rU1, last.rU2, last.l_u2,
              ⟨BellaNova.Vesta.commitBlindedAffine pp.ckSecondary #[] rTnifsU2⟩,
              last.zi, last.ri1, last.ri2⟩)) := rfl
  | m + 1, k, hk, hSum, prev, hInv, hzi => by
      have hkLe : k ≤ extraSteps := by omega
      have hNoWrapNext : (k + 1) * 2 ^ nifsChallBits < min Pasta.p Pasta.q := by
        calc (k + 1) * 2 ^ nifsChallBits ≤ (extraSteps + 1) * 2 ^ nifsChallBits :=
              Nat.mul_le_mul_right _ (by omega)
          _ < min Pasta.p Pasta.q := hNoWrap
      have ih := realSuffixVec_hiding hComp hStep hGen hPed1 hPed2 hVal hPrimLe hSecLe
        traj advs extraSteps hPre hExact hNoWrap m (k + 1) (by omega) (by omega)
      refine (EvalDistEq.bind_left (uniformVec_succ_evalDistEq m) _).trans ?_
      simp only [bind_assoc, pure_bind]
      have hStepPointwise :
          (do
            let b ← BlindingSchedule.uniform
            let rest ← BlindingSchedule.uniformVec m
            let rTnifsU2 ← $ᵗ PallasFp
            let res : Except String (PublicIVCHeader arity) := do
              let last ← proveStepsFrom pp advs
                (fun j => (consBlinds b rest).toArray.getD j {}) k (m + 1) prev
              let (nifsU2, _, _) ← Vesta.NIFS.proveChecked pp.digest.primary pp.shapeSecondary
                pp.ckSecondary last.rU2 last.rW2 last.l_u2 last.l_w2 rTnifsU2
              pure ⟨last.rU1, last.rU2, last.l_u2, nifsU2, last.zi, last.ri1, last.ri2⟩
            pure res.toOption) =ᵈ
          (do
            let b ← BlindingSchedule.uniform
            let next := Classical.choose (RecursiveSNARK.step_complete_exact hComp hStep hPed1 hPed2
              hInv hNoWrapNext (advs k) (hzi ▸ hPre k hkLe) (hzi ▸ hExact k hkLe) b);
            some <$> simSuffixAcc pp (traj 0) traj (k + 1) m (snarkHdrAcc next)) := by
        refine EvalDistEq.bind_right _ fun b => ?_
        obtain ⟨hStepOk, hNextZi, hNextInv⟩ := Classical.choose_spec
          (RecursiveSNARK.step_complete_exact hComp hStep hPed1 hPed2
            hInv hNoWrapNext (advs k) (hzi ▸ hPre k hkLe) (hzi ▸ hExact k hkLe) b)
        have hEqStep :
            (do
              let rest ← BlindingSchedule.uniformVec m
              let rTnifsU2 ← $ᵗ PallasFp
              let res : Except String (PublicIVCHeader arity) := do
                let last ← proveStepsFrom pp advs
                  (fun j => (consBlinds b rest).toArray.getD j {}) k (m + 1) prev
                let (nifsU2, _, _) ← Vesta.NIFS.proveChecked pp.digest.primary pp.shapeSecondary
                  pp.ckSecondary last.rU2 last.rW2 last.l_u2 last.l_w2 rTnifsU2
                pure ⟨last.rU1, last.rU2, last.l_u2, nifsU2, last.zi, last.ri1, last.ri2⟩
              pure res.toOption) =
            realSuffixVec pp advs (k + 1) m
              (Classical.choose (RecursiveSNARK.step_complete_exact hComp hStep hPed1 hPed2
                hInv hNoWrapNext (advs k) (hzi ▸ hPre k hkLe) (hzi ▸ hExact k hkLe) b)) := by
          simp only [realSuffixVec]
          refine congrArg (BlindingSchedule.uniformVec m >>= ·) (funext fun rest => ?_)
          refine congrArg (($ᵗ PallasFp) >>= ·) (funext fun rTnifsU2 => ?_)
          refine congrArg (fun x : Except String (PublicIVCHeader arity) =>
            (pure x.toOption : ProbComp (Option (PublicIVCHeader arity)))) ?_
          conv_lhs =>
            rw [proveStepsFrom, consBlinds_getD_zero, hStepOk, except_ok_bind]
            simp only [consBlinds_getD_succ]
        rw [hEqStep]
        exact ih _ hNextInv hNextZi
      refine hStepPointwise.trans ?_
      have hevalK : pp.evalStep (advs k) prev.zi = traj (k + 1) := by
        rw [hzi]; exact (PublicParams.evalStep_exact hComp hStep (hExact k hkLe)).1
      let T2 : Array PallasFp :=
        computeCrossTerm pp.shapeSecondary prev.rU2.u
          (R1CSShape.assembleRelaxed prev.rW2.W prev.rU2.u prev.rU2.x)
          (R1CSShape.assemble prev.l_w2.W prev.l_u2.x)
      let rU2_of (cT2 : BellaNova.Vesta.Affine) : Vesta.RelaxedR1CSInstance :=
        prev.rU2.fold prev.l_u2 cT2
          (Vesta.NIFS.challenge pp.digest.primary prev.rU2 prev.l_u2 cT2)
      let secFwd : VestaFp := VestaFp.ofNat (prev.l_u2.x.getD 1 PallasFp.zero).toNat
      let h1Out_of (cT2 : BellaNova.Vesta.Affine) (rNext1 : VestaFp) :=
        ivcHashPrimary pp.digest.primary (k + 1) (traj 0) (traj (k + 1))
          (rU2_of cT2).toCycleInstance rNext1
      let pub1_of (cT2 : BellaNova.Vesta.Affine) (rNext1 : VestaFp) : Array VestaFp :=
        #[h1Out_of cT2 rNext1, secFwd]
      let adv1_of (cT2 : BellaNova.Vesta.Affine) (rNext1 : VestaFp) : PrimaryAdvice arity UserH :=
        { userAdvice := advs k, ppDigest := pp.digest.primary, i := VestaFp.ofNat k,
          z0 := traj 0, zi := prev.zi, U2 := prev.rU2.toCycleInstance,
          u2 := prev.l_u2.toCycleInstance, commT2 := cT2.toCurvePoint,
          ri := prev.ri1, rNext := rNext1 }
      let W1_of (cT2 : BellaNova.Vesta.Affine) (rNext1 : VestaFp) : Array VestaFp :=
        pp.compiledPrimary.witgen (adv1_of cT2 rNext1) (pub1_of cT2 rNext1)
      let T1_of (cT2 : BellaNova.Vesta.Affine) (rNext1 : VestaFp) (_ : BellaNova.Pallas.Affine) :
          Array VestaFp :=
        computeCrossTerm pp.shapePrimary prev.rU1.u
          (R1CSShape.assembleRelaxed prev.rW1.W prev.rU1.u prev.rU1.x)
          (R1CSShape.assemble (W1_of cT2 rNext1) (pub1_of cT2 rNext1))
      let u1_of (cT2 : BellaNova.Vesta.Affine) (rNext1 : VestaFp) (cW1 : BellaNova.Pallas.Affine) :
          Pallas.R1CSInstance :=
        ⟨cW1, pub1_of cT2 rNext1⟩
      let rU1_of (cT2 : BellaNova.Vesta.Affine) (rNext1 : VestaFp)
          (cW1 cT1 : BellaNova.Pallas.Affine) : Pallas.RelaxedR1CSInstance :=
        prev.rU1.fold (u1_of cT2 rNext1 cW1) cT1
          (Pallas.NIFS.challenge pp.digest.secondary prev.rU1 (u1_of cT2 rNext1 cW1) cT1)
      let h2Out_of (cT2 : BellaNova.Vesta.Affine) (rNext1 : VestaFp) (rNext2 : PallasFp)
          (cW1 cT1 : BellaNova.Pallas.Affine) : PallasFp :=
        ivcHashSecondary pp.digest.secondary (k + 1)
          (rU1_of cT2 rNext1 cW1 cT1).toCycleInstance rNext2
      let pub2_of (cT2 : BellaNova.Vesta.Affine) (rNext1 : VestaFp) (rNext2 : PallasFp)
          (cW1 cT1 : BellaNova.Pallas.Affine) : Array PallasFp :=
        #[PallasFp.ofNat (h1Out_of cT2 rNext1).toNat, h2Out_of cT2 rNext1 rNext2 cW1 cT1]
      let adv2_of (cT2 : BellaNova.Vesta.Affine) (rNext1 : VestaFp) (rNext2 : PallasFp)
          (cW1 cT1 : BellaNova.Pallas.Affine) : SecondaryAdvice :=
        { ppDigest := pp.digest.secondary, i := PallasFp.ofNat k, U1 := prev.rU1.toCycleInstance,
          u1 := (u1_of cT2 rNext1 cW1).toCycleInstance, commT1 := cT1.toCurvePoint,
          ri := prev.ri2, rNext := rNext2 }
      let W2_of (cT2 : BellaNova.Vesta.Affine) (rNext1 : VestaFp) (rNext2 : PallasFp)
          (cW1 cT1 : BellaNova.Pallas.Affine) : Array PallasFp :=
        pp.compiledSecondary.witgen (adv2_of cT2 rNext1 rNext2 cW1 cT1)
          (pub2_of cT2 rNext1 rNext2 cW1 cT1)
      let G : BellaNova.Vesta.Affine → BellaNova.Pallas.Affine → BellaNova.Pallas.Affine →
          BellaNova.Vesta.Affine → VestaFp → PallasFp →
          ProbComp (Option (PublicIVCHeader arity)) := fun cT2 cW1 cT1 cW2 rN1 rN2 =>
        some <$> simSuffixAcc pp (traj 0) traj (k + 1) m
          (rU1_of cT2 rN1 cW1 cT1, rU2_of cT2, ⟨cW2, pub2_of cT2 rN1 rN2 cW1 cT1⟩,
            traj (k + 1), rN1, rN2)
      have hStepBind : ∀ b,
          (let next := Classical.choose (RecursiveSNARK.step_complete_exact hComp hStep hPed1 hPed2
              hInv hNoWrapNext (advs k) (hzi ▸ hPre k hkLe) (hzi ▸ hExact k hkLe) b);
            some <$> simSuffixAcc pp (traj 0) traj (k + 1) m (snarkHdrAcc next)) =
          (let cT2 := BellaNova.Vesta.commitBlindedAffine pp.ckSecondary T2 b.rT2
            let cW1 := BellaNova.Pallas.commitBlindedAffine pp.ckPrimary (W1_of cT2 b.rNext1) b.rW1
            let cT1 := BellaNova.Pallas.commitBlindedAffine pp.ckPrimary
              (T1_of cT2 b.rNext1 cW1) b.rT1
            let cW2 := BellaNova.Vesta.commitBlindedAffine pp.ckSecondary
              (W2_of cT2 b.rNext1 b.rNext2 cW1 cT1) b.rW2
            G cT2 cW1 cT1 cW2 b.rNext1 b.rNext2) := by
        intro b
        obtain ⟨hStepOk, _⟩ := Classical.choose_spec
          (RecursiveSNARK.step_complete_exact hComp hStep hPed1 hPed2
            hInv hNoWrapNext (advs k) (hzi ▸ hPre k hkLe) (hzi ▸ hExact k hkLe) b)
        obtain ⟨hAcc, _⟩ := step_hdrAcc_eq hPed2 hVal hPrimLe hSecLe hk hInv.z0_eq hInv.step_eq
          hInv.rU1_x_size hInv.rU2_x_size hInv.l_u2_x_size (advs k) b hStepOk hevalK
        dsimp only
        rw [hAcc]
      have hT2Sz : T2.size ≤ pp.ckSecondary.gens.size := by
        rw [computeCrossTerm_size]; exact le_trans (Nat.le_max_right _ _) hVal.2
      have hT1Sz : ∀ cT2 rN1 cW1, (T1_of cT2 rN1 cW1).size ≤ pp.ckPrimary.gens.size := by
        intro cT2 rN1 cW1
        rw [computeCrossTerm_size]; exact le_trans (Nat.le_max_right _ _) hVal.1
      have hZeroEq : ∀ b : BlindingSchedule,
          (let cT2 := BellaNova.Vesta.commitBlindedAffine pp.ckSecondary #[] b.rT2
            let cW1 := BellaNova.Pallas.commitBlindedAffine pp.ckPrimary #[] b.rW1
            let cT1 := BellaNova.Pallas.commitBlindedAffine pp.ckPrimary #[] b.rT1
            let cW2 := BellaNova.Vesta.commitBlindedAffine pp.ckSecondary #[] b.rW2
            G cT2 cW1 cT1 cW2 b.rNext1 b.rNext2) =
          (some <$> simSuffixAcc pp (traj 0) traj (k + 1) m
            (simStepAcc pp (traj 0) traj k b (snarkHdrAcc prev))) := by
        intro b
        have hk0 : (k == 0) = false := by simp [show k ≠ 0 by omega]
        simp only [G, simStepAcc, snarkHdrAcc, prepareSimIVCStep, finishSimIVCStep, hk0,
          Bool.false_eq_true, ↓reduceIte, rU1_of, rU2_of, u1_of, pub1_of, pub2_of, h1Out_of,
          h2Out_of, secFwd]
      calc (do
            let b ← BlindingSchedule.uniform
            let next := Classical.choose (RecursiveSNARK.step_complete_exact hComp hStep hPed1 hPed2
              hInv hNoWrapNext (advs k) (hzi ▸ hPre k hkLe) (hzi ▸ hExact k hkLe) b);
            some <$> simSuffixAcc pp (traj 0) traj (k + 1) m (snarkHdrAcc next))
          = (do
              let b ← BlindingSchedule.uniform
              let cT2 := BellaNova.Vesta.commitBlindedAffine pp.ckSecondary T2 b.rT2
              let cW1 := BellaNova.Pallas.commitBlindedAffine pp.ckPrimary (W1_of cT2 b.rNext1) b.rW1
              let cT1 := BellaNova.Pallas.commitBlindedAffine pp.ckPrimary
                (T1_of cT2 b.rNext1 cW1) b.rT1
              let cW2 := BellaNova.Vesta.commitBlindedAffine pp.ckSecondary
                (W2_of cT2 b.rNext1 b.rNext2 cW1 cT1) b.rW2
              G cT2 cW1 cT1 cW2 b.rNext1 b.rNext2) := by
            congr 1; funext b; exact hStepBind b
        _ =ᵈ (do
              let b ← BlindingSchedule.uniform
              let cT2 := BellaNova.Vesta.commitBlindedAffine pp.ckSecondary #[] b.rT2
              let cW1 := BellaNova.Pallas.commitBlindedAffine pp.ckPrimary #[] b.rW1
              let cT1 := BellaNova.Pallas.commitBlindedAffine pp.ckPrimary #[] b.rT1
              let cW2 := BellaNova.Vesta.commitBlindedAffine pp.ckSecondary #[] b.rW2
              G cT2 cW1 cT1 cW2 b.rNext1 b.rNext2) :=
            peel_step_blinds hGen hPed1 hPed2 T2 hT2Sz W1_of (fun _ _ => hPrimLe _ _)
              T1_of hT1Sz W2_of (fun _ _ _ _ _ => hSecLe _ _) G
        _ = (some <$> simSuffixAcc pp (traj 0) traj k (m + 1) (snarkHdrAcc prev)) := by
            simp only [simSuffixAcc, map_eq_bind_pure_comp, bind_assoc]
            congr 1; funext b
            simpa [map_eq_bind_pure_comp] using hZeroEq b

/-- **Unconditional Perfect Witness Hiding of the IVC Header (All `N ≥ 1`) & Full `N = 1` Hiding (`D19`)**:
in the **standard model** (with **zero** hash or ROM assumptions, relying solely on
`pallas_pedersen_perfectlyHiding` and `vesta_pedersen_perfectlyHiding` under `ValidNovaZKGenerators pp`):
1. For **any** `extraSteps : Nat` (`N = extraSteps + 1 ≥ 1`), the real IVC header distribution
   produced by `RecursiveSNARK.proveSteps` + `Vesta.NIFS.proveChecked` under uniform blinders equals
   `simIVCHeaderWithStates pp extraSteps (traj 0) traj` (`=ᵈ`, `0` statistical distance — hence any
   two witness advice sequences `advs₁, advs₂` along `traj` yield **identical** distributions!);
2. At `N = 1` (`extraSteps = 0`), where there are no intermediate states, the real IVC header
   distribution equals `simIVCHeader pp 0 (traj 0) (traj 1)` (`=ᵈ`, **`0` statistical distance**)! -/
theorem ivcHeader_witness_perfectlyHiding {C : Type u} {arity : Nat} {UserH : Type}
    [StepCircuit VestaFp C arity UserH] {step : C}
    {stepSpec : Spec VestaFp UserH (Vec arity) (Vec arity)}
    {pp : PublicParams arity UserH}
    (hComp : CompiledPublicParams step pp) (hStep : LawfulStepCircuit step stepSpec)
    (hGen : ValidNovaZKGenerators pp)
    (traj : Nat → Vector VestaFp arity) (advs : Nat → UserH) (extraSteps : Nat)
    (hPre : ∀ j ≤ extraSteps, stepSpec.pre (traj j))
    (hExact : ∀ j ≤ extraSteps, ExactHonestStep step (advs j) (traj j) (traj (j + 1)))
    (hNoWrap : (extraSteps + 1) * 2 ^ nifsChallBits < min Pasta.p Pasta.q) :
    let realHeader : ProbComp (Option (PublicIVCHeader arity)) := do
      let blinds ← BlindingSchedule.uniformVec (extraSteps + 1)
      let rTnifsU2 ← $ᵗ PallasFp
      let res : Except String (PublicIVCHeader arity) := do
        let recSnark ← RecursiveSNARK.proveSteps pp (traj 0) advs
          (fun j => blinds.toArray.getD j {}) extraSteps
        let (nifsU2, _, _) ← Vesta.NIFS.proveChecked pp.digest.primary pp.shapeSecondary
          pp.ckSecondary recSnark.rU2 recSnark.rW2 recSnark.l_u2 recSnark.l_w2 rTnifsU2
        pure ⟨recSnark.rU1, recSnark.rU2, recSnark.l_u2, nifsU2,
              recSnark.zi, recSnark.ri1, recSnark.ri2⟩
      pure res.toOption
    (realHeader =ᵈ (some <$> simIVCHeaderWithStates pp extraSteps (traj 0) traj)) ∧
    (extraSteps = 0 →
      realHeader =ᵈ (some <$> simIVCHeader pp 0 (traj 0) (traj 1))) := by
  have ⟨hPed1, hPed2, hVal1, hVal2⟩ := validZK_pedersen hComp hGen
  have hVal : pp.shapePrimary.minGenerators ≤ pp.ckPrimary.gens.size ∧
      pp.shapeSecondary.minGenerators ≤ pp.ckSecondary.gens.size := ⟨hVal1, hVal2⟩
  have hInitZero := RecursiveSNARK.init_complete_exact hComp hStep hPed1 hPed2
    (traj 0) (traj 1) (advs 0) (hPre 0 (Nat.zero_le _)) (hExact 0 (Nat.zero_le _)) {}
  have heval0 : pp.evalStep (advs 0) (traj 0) = traj 1 :=
    (PublicParams.evalStep_exact hComp hStep (hExact 0 (Nat.zero_le _))).1
  obtain ⟨_, hPrimLe, hSecLe⟩ := init_hdrAcc_eq hComp hStep hPed1 (traj 0) (traj 1) (advs 0) {}
    (Classical.choose_spec hInitZero).1 heval0
  have hMain :
      (do
        let blinds ← BlindingSchedule.uniformVec (extraSteps + 1)
        let rTnifsU2 ← $ᵗ PallasFp
        let res : Except String (PublicIVCHeader arity) := do
          let recSnark ← RecursiveSNARK.proveSteps pp (traj 0) advs
            (fun j => blinds.toArray.getD j {}) extraSteps
          let (nifsU2, _, _) ← Vesta.NIFS.proveChecked pp.digest.primary pp.shapeSecondary
            pp.ckSecondary recSnark.rU2 recSnark.rW2 recSnark.l_u2 recSnark.l_w2 rTnifsU2
          pure ⟨recSnark.rU1, recSnark.rU2, recSnark.l_u2, nifsU2,
                recSnark.zi, recSnark.ri1, recSnark.ri2⟩
        pure res.toOption) =ᵈ
      (some <$> simIVCHeaderWithStates pp extraSteps (traj 0) traj) := by
    let rU1_0 := Pallas.RelaxedR1CSInstance.default 2
    let rW1_0 := RelaxedR1CSWitness.default pp.shapePrimary
    let rU2_0 := Vesta.RelaxedR1CSInstance.default 2
    let h1Out (rNext1 : VestaFp) :=
      ivcHashPrimary pp.digest.primary 1 (traj 0) (traj 1) rU2_0.toCycleInstance rNext1
    let pub1 (rNext1 : VestaFp) : Array VestaFp := #[h1Out rNext1, VestaFp.zero]
    let adv1 (rNext1 : VestaFp) : PrimaryAdvice arity UserH :=
      PrimaryAdvice.mkBase (advs 0) pp.digest.primary (traj 0) rNext1
    let W1 (rNext1 : VestaFp) : Array VestaFp :=
      pp.compiledPrimary.witgen (adv1 rNext1) (pub1 rNext1)
    let T1 (_ : BellaNova.Vesta.Affine) (rNext1 : VestaFp) (_ : BellaNova.Pallas.Affine) :
        Array VestaFp :=
      computeCrossTerm pp.shapePrimary rU1_0.u
        (R1CSShape.assembleRelaxed rW1_0.W rU1_0.u rU1_0.x)
        (R1CSShape.assemble (W1 rNext1) (pub1 rNext1))
    let u1_of (cW1 : BellaNova.Pallas.Affine) (rNext1 : VestaFp) : Pallas.R1CSInstance :=
      ⟨cW1, pub1 rNext1⟩
    let rU1_of (cW1 cT1 : BellaNova.Pallas.Affine) (rNext1 : VestaFp) :
        Pallas.RelaxedR1CSInstance :=
      rU1_0.fold (u1_of cW1 rNext1) cT1
        (Pallas.NIFS.challenge pp.digest.secondary rU1_0 (u1_of cW1 rNext1) cT1)
    let h2Out_of (cW1 cT1 : BellaNova.Pallas.Affine) (rNext1 : VestaFp) (rNext2 : PallasFp) :=
      ivcHashSecondary pp.digest.secondary 1 (rU1_of cW1 cT1 rNext1).toCycleInstance rNext2
    let pub2_of (cW1 cT1 : BellaNova.Pallas.Affine) (rNext1 : VestaFp) (rNext2 : PallasFp) :
        Array PallasFp :=
      #[PallasFp.ofNat (h1Out rNext1).toNat, h2Out_of cW1 cT1 rNext1 rNext2]
    let adv2_of (cW1 cT1 : BellaNova.Pallas.Affine) (rNext1 : VestaFp) (rNext2 : PallasFp) :
        SecondaryAdvice :=
      SecondaryAdvice.mkBase pp.digest.secondary
        (u1_of cW1 rNext1).toCycleInstance cT1.toCurvePoint rNext2
    let W2_of (_ : BellaNova.Vesta.Affine) (rNext1 : VestaFp) (rNext2 : PallasFp)
        (cW1 cT1 : BellaNova.Pallas.Affine) : Array PallasFp :=
      pp.compiledSecondary.witgen (adv2_of cW1 cT1 rNext1 rNext2)
        (pub2_of cW1 cT1 rNext1 rNext2)
    let G : BellaNova.Vesta.Affine → BellaNova.Pallas.Affine → BellaNova.Pallas.Affine →
        BellaNova.Vesta.Affine → VestaFp → PallasFp →
        ProbComp (Option (PublicIVCHeader arity)) := fun _ cW1 cT1 cW2 rN1 rN2 =>
      some <$> simSuffixAcc pp (traj 0) traj 1 extraSteps
        (rU1_of cW1 cT1 rN1, rU2_0, ⟨cW2, pub2_of cW1 cT1 rN1 rN2⟩, traj 1, rN1, rN2)
    have hPeel0 :
        (do
          let blinds ← BlindingSchedule.uniformVec (extraSteps + 1)
          let rTnifsU2 ← $ᵗ PallasFp
          let res : Except String (PublicIVCHeader arity) := do
            let recSnark ← RecursiveSNARK.proveSteps pp (traj 0) advs
              (fun j => blinds.toArray.getD j {}) extraSteps
            let (nifsU2, _, _) ← Vesta.NIFS.proveChecked pp.digest.primary pp.shapeSecondary
              pp.ckSecondary recSnark.rU2 recSnark.rW2 recSnark.l_u2 recSnark.l_w2 rTnifsU2
            pure ⟨recSnark.rU1, recSnark.rU2, recSnark.l_u2, nifsU2,
                  recSnark.zi, recSnark.ri1, recSnark.ri2⟩
          pure res.toOption) =ᵈ
        (do
          let b0 ← BlindingSchedule.uniform
          let s0 := Classical.choose (RecursiveSNARK.init_complete_exact hComp hStep hPed1 hPed2
            (traj 0) (traj 1) (advs 0) (hPre 0 (Nat.zero_le _)) (hExact 0 (Nat.zero_le _)) b0);
          some <$> simSuffixAcc pp (traj 0) traj 1 extraSteps (snarkHdrAcc s0)) := by
      refine (EvalDistEq.bind_left (uniformVec_succ_evalDistEq extraSteps) _).trans ?_
      simp only [bind_assoc, pure_bind]
      refine EvalDistEq.bind_right _ fun b0 => ?_
      obtain ⟨hInitOk, hs0Zi, hs0Inv⟩ := Classical.choose_spec
        (RecursiveSNARK.init_complete_exact hComp hStep hPed1 hPed2
          (traj 0) (traj 1) (advs 0) (hPre 0 (Nat.zero_le _)) (hExact 0 (Nat.zero_le _)) b0)
      let s0 := Classical.choose (RecursiveSNARK.init_complete_exact hComp hStep hPed1 hPed2
        (traj 0) (traj 1) (advs 0) (hPre 0 (Nat.zero_le _)) (hExact 0 (Nat.zero_le _)) b0)
      have hSub :
          (do
            let rest ← BlindingSchedule.uniformVec extraSteps
            let rTnifsU2 ← $ᵗ PallasFp
            let res : Except String (PublicIVCHeader arity) := do
              let recSnark ← RecursiveSNARK.proveSteps pp (traj 0) advs
                (fun j => (consBlinds b0 rest).toArray.getD j {}) extraSteps
              let (nifsU2, _, _) ← Vesta.NIFS.proveChecked pp.digest.primary pp.shapeSecondary
                pp.ckSecondary recSnark.rU2 recSnark.rW2 recSnark.l_u2 recSnark.l_w2 rTnifsU2
              pure ⟨recSnark.rU1, recSnark.rU2, recSnark.l_u2, nifsU2,
                    recSnark.zi, recSnark.ri1, recSnark.ri2⟩
            pure res.toOption) =
          realSuffixVec pp advs 1 extraSteps s0 := by
        simp only [realSuffixVec]
        refine congrArg (BlindingSchedule.uniformVec extraSteps >>= ·) (funext fun rest => ?_)
        refine congrArg (($ᵗ PallasFp) >>= ·) (funext fun rTnifsU2 => ?_)
        refine congrArg (fun x : Except String (PublicIVCHeader arity) =>
          (pure x.toOption : ProbComp (Option (PublicIVCHeader arity)))) ?_
        rw [proveSteps_eq_init_bind_from, consBlinds_getD_zero, hInitOk, except_ok_bind]
        simp only [consBlinds_getD_succ]
        dsimp only [s0]
      rw [hSub]
      exact realSuffixVec_hiding hComp hStep hGen hPed1 hPed2 hVal hPrimLe hSecLe
        traj advs extraSteps hPre hExact hNoWrap extraSteps 1 (le_refl 1) (by omega) s0 hs0Inv hs0Zi
    have hSimTop := simSuffixAcc_eq_simIVCHeaderWithStates pp (traj 0) traj (extraSteps + 1) 0
      (Pallas.RelaxedR1CSInstance.default 2, Vesta.RelaxedR1CSInstance.default 2,
        Vesta.R1CSInstance.ofCycleInstance (defaultCycleR1CSInstance 2 4),
        traj 0, VestaFp.zero, PallasFp.zero)
    simp only [Nat.zero_add] at hSimTop
    have hT1Sz : ∀ cT2 rN1 cW1, (T1 cT2 rN1 cW1).size ≤ pp.ckPrimary.gens.size := by
      intro cT2 rN1 cW1
      rw [computeCrossTerm_size]; exact le_trans (Nat.le_max_right _ _) hVal.1
    refine hPeel0.trans ?_
    have hStep0Bind :
        (do
          let b0 ← BlindingSchedule.uniform
          let s0 := Classical.choose (RecursiveSNARK.init_complete_exact hComp hStep hPed1 hPed2
            (traj 0) (traj 1) (advs 0) (hPre 0 (Nat.zero_le _)) (hExact 0 (Nat.zero_le _)) b0);
          some <$> simSuffixAcc pp (traj 0) traj 1 extraSteps (snarkHdrAcc s0)) =
        (do
          let b0 ← BlindingSchedule.uniform
          let cT2 := BellaNova.Vesta.commitBlindedAffine pp.ckSecondary #[] b0.rT2
          let cW1 := BellaNova.Pallas.commitBlindedAffine pp.ckPrimary (W1 b0.rNext1) b0.rW1
          let cT1 := BellaNova.Pallas.commitBlindedAffine pp.ckPrimary (T1 cT2 b0.rNext1 cW1) b0.rT1
          let cW2 := BellaNova.Vesta.commitBlindedAffine pp.ckSecondary
            (W2_of cT2 b0.rNext1 b0.rNext2 cW1 cT1) b0.rW2
          G cT2 cW1 cT1 cW2 b0.rNext1 b0.rNext2) := by
      congr 1; funext b0
      obtain ⟨hInitOk, _⟩ := Classical.choose_spec
        (RecursiveSNARK.init_complete_exact hComp hStep hPed1 hPed2
          (traj 0) (traj 1) (advs 0) (hPre 0 (Nat.zero_le _)) (hExact 0 (Nat.zero_le _)) b0)
      obtain ⟨hAcc, _⟩ := init_hdrAcc_eq hComp hStep hPed1 (traj 0) (traj 1) (advs 0) b0
        hInitOk heval0
      dsimp only
      rw [hAcc]
    have hPeelZero := peel_step_blinds hGen hPed1 hPed2 #[] (Nat.zero_le _)
      (fun _ => W1) (fun _ _ => hPrimLe _ _) T1 hT1Sz W2_of (fun _ _ _ _ _ => hSecLe _ _) G
    have hZeroSim :
        (do
          let b0 ← BlindingSchedule.uniform
          let cT2 := BellaNova.Vesta.commitBlindedAffine pp.ckSecondary #[] b0.rT2
          let cW1 := BellaNova.Pallas.commitBlindedAffine pp.ckPrimary #[] b0.rW1
          let cT1 := BellaNova.Pallas.commitBlindedAffine pp.ckPrimary #[] b0.rT1
          let cW2 := BellaNova.Vesta.commitBlindedAffine pp.ckSecondary #[] b0.rW2
          G cT2 cW1 cT1 cW2 b0.rNext1 b0.rNext2) =
        (some <$> simSuffixAcc pp (traj 0) traj 0 (extraSteps + 1)
          (Pallas.RelaxedR1CSInstance.default 2, Vesta.RelaxedR1CSInstance.default 2,
            Vesta.R1CSInstance.ofCycleInstance (defaultCycleR1CSInstance 2 4),
            traj 0, VestaFp.zero, PallasFp.zero)) := by
      dsimp only [G, rU1_of, u1_of, pub1, pub2_of, h2Out_of, h1Out, rU1_0, rU2_0]
      simp only [simSuffixAcc, simStepAcc, prepareSimIVCStep, finishSimIVCStep, beq_self_eq_true,
        ↓reduceIte, map_eq_bind_pure_comp, bind_assoc, Nat.zero_add]
    have hSimMap :
        (some <$> simSuffixAcc pp (traj 0) traj 0 (extraSteps + 1)
          (Pallas.RelaxedR1CSInstance.default 2, Vesta.RelaxedR1CSInstance.default 2,
            Vesta.R1CSInstance.ofCycleInstance (defaultCycleR1CSInstance 2 4),
            traj 0, VestaFp.zero, PallasFp.zero)) =ᵈ
        (some <$> simIVCHeaderWithStates pp extraSteps (traj 0) traj) := by
      have hB := EvalDistEq.bind_left hSimTop (pure ∘ some)
      simp only [simStepAcc, bind_assoc, pure_bind] at hB
      simpa only [simIVCHeaderWithStates, map_eq_bind_pure_comp, bind_assoc, pure_bind] using hB
    calc (do
          let b0 ← BlindingSchedule.uniform
          let s0 := Classical.choose (RecursiveSNARK.init_complete_exact hComp hStep hPed1 hPed2
            (traj 0) (traj 1) (advs 0) (hPre 0 (Nat.zero_le _)) (hExact 0 (Nat.zero_le _)) b0);
          some <$> simSuffixAcc pp (traj 0) traj 1 extraSteps (snarkHdrAcc s0))
        = _ := hStep0Bind
      _ =ᵈ _ := hPeelZero
      _ = _ := hZeroSim
      _ =ᵈ _ := hSimMap
  refine ⟨hMain, ?_⟩
  intro hZero
  subst hZero
  have hSim0 :
      simIVCHeader pp 0 (traj 0) (traj 1) = simIVCHeaderWithStates pp 0 (traj 0) traj := by
    simp [simIVCHeader, simIVCHeaderWithStates]
  rw [hSim0]
  exact hMain

/-- **Standalone 2-Stage Salted-`ivcHashPrimary` Hiding Adversary (`G3`, `Finding 11`, `D19` Layer B)**:
models the non-tautological cryptographic hiding game on `ivcHashPrimary` under an unrevealed
uniform 255-bit salt `rSalt ← $ᵗ VestaFp`:
1. `choose` selects the public hash context `(ppDigest, stepIdx, z0, U2)`, two candidate states
   `(zReal, zSim)`, and continuation state `st : State`;
2. Challenger draws fresh unrevealed `rSalt ← $ᵗ VestaFp` and evaluates
   `h := ivcHashPrimary ppDigest stepIdx z0 (if useReal then zReal else zSim) U2 rSalt`;
3. `distinguish h st` outputs a **bit** (without ever receiving `rSalt`).

The distinguisher outputs a single bit so that the advantage below is the usual computational
distinguishing advantage. A distinguisher with a large output type would let the total-variation
distance count every post-processing of the output at once, including inefficient ones, and a
bound in terms of it would be a statistical assumption (false for a concrete hash) rather than a
computational one. -/
structure SaltedPrimaryHashAdversary (arity : Nat) (State : Type) where
  choose : ProbComp
    ((VestaFp × Nat × Vector VestaFp arity × CycleRelaxedR1CSInstance 2 4 VestaFp) ×
     Vector VestaFp arity × Vector VestaFp arity × State)
  distinguish : VestaFp → State → ProbComp Bool

/-- Execute the Left (`useReal = true`, hashing `zReal`) or Right (`useReal = false`, hashing `zSim`)
standalone salted-`ivcHashPrimary` hiding game. -/
def saltedPrimaryHashGame {arity : Nat} {State : Type}
    (useReal : Bool) (adv : SaltedPrimaryHashAdversary arity State) : ProbComp Bool := do
  let ((ppDigest, stepIdx, z0, U2), zReal, zSim, st) ← adv.choose
  let rSalt ← $ᵗ VestaFp
  let zTarget := if useReal then zReal else zSim
  let hVal := ivcHashPrimary ppDigest stepIdx z0 zTarget U2 rSalt
  adv.distinguish hVal st

/-- Standalone distinguishing advantage of `adv : SaltedPrimaryHashAdversary arity State`: the
total-variation distance between the two output **bits**, i.e.
`|Pr[adv outputs true | zReal hashed] - Pr[adv outputs true | zSim hashed]|`. It is small for
*efficient* `adv` under the assumption that salted `ivcHashPrimary` hides its `zi` input; it is not
small for unbounded `adv`, and `ProbComp` does not record running time, so every bound stated in
terms of it is meaningful only for reductions that are efficient (see `layerBHashReduction`). -/
noncomputable def saltedPrimaryHashHidingAdvantage {arity : Nat} {State : Type}
    (adv : SaltedPrimaryHashAdversary arity State) : ℝ≥0∞ :=
  discreteETVDist (saltedPrimaryHashGame true adv) (saltedPrimaryHashGame false adv)

/-- Random-oracle specification `IVCStateHashInput arity 2 4 VestaFp →ₒ VestaFp` for the Poseidon-ROM
justification of `SaltedPrimaryHashAdversary` hiding (`D19` Layer B). -/
abbrev PrimaryHashROSpec (arity : Nat) : OracleSpec (IVCStateHashInput arity 2 4 VestaFp) :=
  IVCStateHashInput arity 2 4 VestaFp →ₒ VestaFp

private noncomputable def primaryHashROImpl (arity : Nat) :
    QueryImpl (unifSpec + PrimaryHashROSpec arity)
      (StateT (PrimaryHashROSpec arity).QueryCache ProbComp) :=
  (QueryImpl.ofLift unifSpec (StateT (PrimaryHashROSpec arity).QueryCache ProbComp)) +
    (PrimaryHashROSpec arity).randomOracle

private noncomputable def flaggedPrimaryHashImpl {arity : Nat}
    (rSalt : VestaFp) (qTarget? : Option (IVCStateHashInput arity 2 4 VestaFp))
    (hFull : VestaFp) :
    QueryImpl (unifSpec + PrimaryHashROSpec arity)
      (StateT ((PrimaryHashROSpec arity).QueryCache × Bool) ProbComp) :=
  (⟨fun i s => (fun u => (u, s)) <$> ($ᵗ unifSpec.Range i)⟩ :
      QueryImpl unifSpec (StateT ((PrimaryHashROSpec arity).QueryCache × Bool) ProbComp)) +
    (⟨fun q (c, b) =>
      let b' := b || decide (q.r = rSalt)
      match qTarget? with
      | some qT =>
          if c q = none ∧ q = qT then
            pure (hFull, (c.cacheQuery qT hFull, b'))
          else
            (fun (v, c') => (v, (c', b'))) <$> ((PrimaryHashROSpec arity).randomOracle q).run c
      | none =>
          (fun (v, c') => (v, (c', b'))) <$> ((PrimaryHashROSpec arity).randomOracle q).run c⟩ :
      QueryImpl (PrimaryHashROSpec arity)
        (StateT ((PrimaryHashROSpec arity).QueryCache × Bool) ProbComp))

private lemma flaggedPrimaryHashImpl_inl_run {arity : Nat}
    (rSalt : VestaFp) (qT? : Option (IVCStateHashInput arity 2 4 VestaFp))
    (hFull : VestaFp) (i : unifSpec.Domain)
    (c : (PrimaryHashROSpec arity).QueryCache) (b : Bool) :
    (flaggedPrimaryHashImpl rSalt qT? hFull (.inl i)).run (c, b) =
      (fun u => (u, (c, b))) <$> ($ᵗ unifSpec.Range i) := rfl

private lemma flaggedPrimaryHashImpl_inr_run {arity : Nat}
    (rSalt : VestaFp) (qT? : Option (IVCStateHashInput arity 2 4 VestaFp))
    (hFull : VestaFp) (q : IVCStateHashInput arity 2 4 VestaFp)
    (c : (PrimaryHashROSpec arity).QueryCache) (b : Bool) :
    (flaggedPrimaryHashImpl rSalt qT? hFull (.inr q)).run (c, b) =
      (let b' := b || decide (q.r = rSalt)
      match qT? with
      | some qT =>
          if c q = none ∧ q = qT then
            pure (hFull, (c.cacheQuery qT hFull, b'))
          else
            (fun (v, c') => (v, (c', b'))) <$> ((PrimaryHashROSpec arity).randomOracle q).run c
      | none =>
          (fun (v, c') => (v, (c', b'))) <$> ((PrimaryHashROSpec arity).randomOracle q).run c) := rfl

private lemma primaryHashROImpl_inl_run {arity : Nat} (i : unifSpec.Domain)
    (c : (PrimaryHashROSpec arity).QueryCache) :
    ((primaryHashROImpl arity (.inl i)).run c) =
      (fun u => (u, c)) <$> ($ᵗ unifSpec.Range i) := by
  change (liftM ($ᵗ unifSpec.Range i) : StateT _ ProbComp _).run c = _
  rw [StateT.run_liftM, bind_pure_comp]

private lemma prEvent_bind_congr_prop {α : Type} (mx : ProbComp α) (f g : α → ProbComp Prop)
    (h : ∀ a, prEvent (f a) = prEvent (g a)) :
    prEvent (mx >>= f) = prEvent (mx >>= g) := by
  let _ : MeasurableSpace α := ⊤
  rw [prEvent_bind_of_discrete, prEvent_bind_of_discrete]
  exact MeasureTheory.lintegral_congr h

private lemma prEvent_bind_le_of_support_prop {α : Type} (mx : ProbComp α) (f : α → ProbComp Prop)
    (ε : ℝ≥0∞) (h : ∀ a ∈ support mx, prEvent (f a) ≤ ε) :
    prEvent (mx >>= f) ≤ ε := by
  simpa [prEvent_norm] using prEvent_bind_le_of_forall_le_of_support mx f id (by simpa using h)

private lemma flaggedPrimaryHash_fst_eq_roImpl {arity : Nat} {α : Type}
    (rSalt : VestaFp) (qT : IVCStateHashInput arity 2 4 VestaFp) (hFull : VestaFp)
    (oa : OracleComp (unifSpec + PrimaryHashROSpec arity) α)
    (c : (PrimaryHashROSpec arity).QueryCache) (b : Bool) :
    (fun z => z.1) <$> (simulateQ (flaggedPrimaryHashImpl rSalt (some qT) hFull) oa).run (c, b) =
      (simulateQ (primaryHashROImpl arity) oa).run'
        (match c qT with | none => c.cacheQuery qT hFull | some _ => c) := by
  induction oa using OracleComp.inductionOn generalizing c b with
  | pure a =>
      simp [StateT.run'_eq]
  | query_bind t k ih =>
      simp only [simulateQ_bind, simulateQ_query, OracleQuery.input_query,
        OracleQuery.cont_query, id_map, StateT.run_bind, StateT.run'_eq, map_bind]
      cases t with
      | inl i =>
          have hl : (flaggedPrimaryHashImpl rSalt (some qT) hFull (.inl i)).run (c, b) =
              (fun u => (u, (c, b))) <$> ($ᵗ unifSpec.Range i) := rfl
          have hr : (primaryHashROImpl arity (.inl i)).run
              (match c qT with | none => c.cacheQuery qT hFull | some _ => c) =
              (fun u => (u, match c qT with | none => c.cacheQuery qT hFull | some _ => c)) <$>
                ($ᵗ unifSpec.Range i) := primaryHashROImpl_inl_run i _
          rw [hl, hr, bind_map_left, bind_map_left]
          exact bind_congr fun u => by simpa [StateT.run'_eq] using ih u c b
      | inr q =>
          cases hcT : c qT with
          | some v₀ =>
              have hne : ¬ (c q = none ∧ q = qT) := by
                rintro ⟨hcq, rfl⟩
                rw [hcT] at hcq
                cases hcq
              have hl : (flaggedPrimaryHashImpl rSalt (some qT) hFull (.inr q)).run (c, b) =
                  (fun (v, c') => (v, (c', b || decide (q.r = rSalt)))) <$>
                    ((PrimaryHashROSpec arity).randomOracle q).run c := by
                rw [flaggedPrimaryHashImpl_inr_run]
                simp [hne]
              have hr : (primaryHashROImpl arity (.inr q)).run c =
                  ((PrimaryHashROSpec arity).randomOracle q).run c := rfl
              rw [hl, hr, bind_map_left]
              cases hcq : c q with
              | some v =>
                  rw [randomOracle.run_eq, hcq, pure_bind, pure_bind]
                  simpa [hcT, StateT.run'_eq] using ih v c (b || decide (q.r = rSalt))
              | none =>
                  have hqne : q ≠ qT := by
                    rintro rfl
                    rw [hcT] at hcq
                    cases hcq
                  rw [randomOracle.run_eq, hcq, bind_assoc, bind_assoc]
                  refine bind_congr fun v => ?_
                  rw [pure_bind, pure_bind]
                  have hc'T : (c.cacheQuery q v) qT = some v₀ := by
                    rw [OracleSpec.QueryCache.cacheQuery_of_ne c v hqne.symm, hcT]
                  simpa [hc'T, StateT.run'_eq] using ih v (c.cacheQuery q v) (b || decide (q.r = rSalt))
          | none =>
              by_cases hqqT : q = qT
              · subst q
                have hcc : c qT = none ∧ qT = qT := ⟨hcT, rfl⟩
                have hl : (flaggedPrimaryHashImpl rSalt (some qT) hFull (.inr qT)).run (c, b) =
                    pure (hFull, (c.cacheQuery qT hFull, b || decide (qT.r = rSalt))) := by
                  rw [flaggedPrimaryHashImpl_inr_run]
                  simp [hcc]
                have hr : (primaryHashROImpl arity (.inr qT)).run (c.cacheQuery qT hFull) =
                    pure (hFull, c.cacheQuery qT hFull) := by
                  change ((PrimaryHashROSpec arity).randomOracle qT).run (c.cacheQuery qT hFull) = _
                  rw [randomOracle.run_eq, OracleSpec.QueryCache.cacheQuery_self]
                rw [hl, hr, pure_bind, pure_bind]
                simpa [OracleSpec.QueryCache.cacheQuery_self, StateT.run'_eq] using
                  ih hFull (c.cacheQuery qT hFull) (b || decide (qT.r = rSalt))
              · have hne : ¬ (c q = none ∧ q = qT) := fun h => hqqT h.2
                have hl : (flaggedPrimaryHashImpl rSalt (some qT) hFull (.inr q)).run (c, b) =
                    (fun (v, c') => (v, (c', b || decide (q.r = rSalt)))) <$>
                      ((PrimaryHashROSpec arity).randomOracle q).run c := by
                  rw [flaggedPrimaryHashImpl_inr_run]
                  simp [hne]
                have hr : (primaryHashROImpl arity (.inr q)).run (c.cacheQuery qT hFull) =
                    ((PrimaryHashROSpec arity).randomOracle q).run (c.cacheQuery qT hFull) := rfl
                rw [hl, hr, bind_map_left]
                have hceq : (c.cacheQuery qT hFull) q = c q :=
                  OracleSpec.QueryCache.cacheQuery_of_ne c hFull hqqT
                cases hcq : c q with
                | some v =>
                    rw [randomOracle.run_eq, hcq, randomOracle.run_eq, hceq,
                      hcq, pure_bind, pure_bind]
                    simpa [hcT, StateT.run'_eq] using ih v c (b || decide (q.r = rSalt))
                | none =>
                    rw [randomOracle.run_eq, hcq, randomOracle.run_eq, hceq,
                      hcq, bind_assoc, bind_assoc]
                    refine bind_congr fun v => ?_
                    rw [pure_bind, pure_bind]
                    have hc'T : (c.cacheQuery q v) qT = none := by
                      rw [OracleSpec.QueryCache.cacheQuery_of_ne c v (Ne.symm hqqT), hcT]
                    have hcomm : (c.cacheQuery q v).cacheQuery qT hFull =
                        (c.cacheQuery qT hFull).cacheQuery q v :=
                      c.cacheQuery_comm hqqT v hFull
                    simpa [hc'T, hcomm, StateT.run'_eq] using ih v (c.cacheQuery q v) (b || decide (q.r = rSalt))

private lemma flaggedPrimaryHash_noTarget_proj_eq_roImpl {arity : Nat} {α : Type}
    (rSalt : VestaFp) (hFull : VestaFp)
    (oa : OracleComp (unifSpec + PrimaryHashROSpec arity) α)
    (c : (PrimaryHashROSpec arity).QueryCache) (b : Bool) :
    (fun z => (z.1, z.2.1)) <$>
        (simulateQ (flaggedPrimaryHashImpl rSalt none hFull) oa).run (c, b) =
      (simulateQ (primaryHashROImpl arity) oa).run c := by
  induction oa using OracleComp.inductionOn generalizing c b with
  | pure a => simp
  | query_bind t k ih =>
      simp only [simulateQ_bind, simulateQ_query, OracleQuery.input_query,
        OracleQuery.cont_query, id_map, StateT.run_bind, map_bind]
      cases t with
      | inl i =>
          have hl : (flaggedPrimaryHashImpl rSalt none hFull (.inl i)).run (c, b) =
              (fun u => (u, (c, b))) <$> ($ᵗ unifSpec.Range i) := rfl
          have hr : (primaryHashROImpl arity (.inl i)).run c =
              (fun u => (u, c)) <$> ($ᵗ unifSpec.Range i) := primaryHashROImpl_inl_run i c
          rw [hl, hr, bind_map_left, bind_map_left]
          exact bind_congr fun u => ih u c b
      | inr q =>
          have hl : (flaggedPrimaryHashImpl rSalt none hFull (.inr q)).run (c, b) =
              (fun (v, c') => (v, (c', b || decide (q.r = rSalt)))) <$>
                ((PrimaryHashROSpec arity).randomOracle q).run c := rfl
          have hr : (primaryHashROImpl arity (.inr q)).run c =
              ((PrimaryHashROSpec arity).randomOracle q).run c := rfl
          rw [hl, hr, bind_map_left]
          exact bind_congr fun ⟨v, c'⟩ => ih v c' (b || decide (q.r = rSalt))

private lemma flaggedPrimaryHash_noTarget_bad_iff {arity : Nat} {α : Type}
    (rSalt : VestaFp) (hFull : VestaFp)
    (oa : OracleComp (unifSpec + PrimaryHashROSpec arity) α)
    (c : (PrimaryHashROSpec arity).QueryCache) (b : Bool)
    (hb : b = true ↔ ∃ q, c q ≠ none ∧ q.r = rSalt)
    {z : α × (PrimaryHashROSpec arity).QueryCache × Bool}
    (hz : z ∈ support ((simulateQ (flaggedPrimaryHashImpl rSalt none hFull) oa).run (c, b))) :
    z.2.2 = true ↔ ∃ q, z.2.1 q ≠ none ∧ q.r = rSalt := by
  induction oa using OracleComp.inductionOn generalizing c b with
  | pure a =>
      simp only [simulateQ_pure, StateT.run_pure, support_pure, Set.mem_singleton_iff] at hz
      subst hz
      exact hb
  | query_bind t k ih =>
      simp only [simulateQ_bind, simulateQ_query, OracleQuery.input_query,
        OracleQuery.cont_query, id_map, StateT.run_bind, mem_support_bind_iff] at hz
      obtain ⟨w, hw, hz⟩ := hz
      cases t with
      | inl i =>
          have hl : (flaggedPrimaryHashImpl rSalt none hFull (.inl i)).run (c, b) =
              (fun u => (u, (c, b))) <$> ($ᵗ unifSpec.Range i) := rfl
          rw [hl, support_map] at hw
          obtain ⟨u, -, rfl⟩ := hw
          exact ih u c b hb hz
      | inr q =>
          have hl : (flaggedPrimaryHashImpl rSalt none hFull (.inr q)).run (c, b) =
              (fun (v, c') => (v, (c', b || decide (q.r = rSalt)))) <$>
                ((PrimaryHashROSpec arity).randomOracle q).run c := rfl
          rw [hl, support_map] at hw
          obtain ⟨⟨v, c'⟩, hvc, rfl⟩ := hw
          refine ih v c' (b || decide (q.r = rSalt)) ?_ hz
          cases hcq : c q with
          | some v₀ =>
              rw [randomOracle.run_eq, hcq, support_pure, Set.mem_singleton_iff] at hvc
              cases hvc
              simp only [Bool.or_eq_true, decide_eq_true_eq, hb]
              constructor
              · rintro (h | h)
                · exact h
                · exact ⟨q, by simp [hcq], h⟩
              · intro h
                exact Or.inl h
          | none =>
              rw [randomOracle.run_eq, hcq, mem_support_bind_iff] at hvc
              obtain ⟨u, _, hu⟩ := hvc
              rw [support_pure, Set.mem_singleton_iff] at hu
              cases hu
              simp only [Bool.or_eq_true, decide_eq_true_eq, hb]
              constructor
              · rintro (⟨k, hk, hkr⟩ | hqr)
                · refine ⟨k, ?_, hkr⟩
                  by_cases hkq : k = q
                  · subst hkq; simp
                  · simpa [OracleSpec.QueryCache.cacheQuery_of_ne c v hkq] using hk
                · exact ⟨q, by simp, hqr⟩
              · rintro ⟨k, hk, hkr⟩
                by_cases hkq : k = q
                · exact Or.inr (hkq ▸ hkr)
                · left
                  refine ⟨k, ?_, hkr⟩
                  simpa [OracleSpec.QueryCache.cacheQuery_of_ne c v hkq] using hk

private lemma primaryHashROImpl_toSet_encard_le {arity : Nat} {α : Type}
    {oa : OracleComp (unifSpec + PrimaryHashROSpec arity) α} {Q : Nat}
    (hQ : IsROQueryBound oa Q) (c : (PrimaryHashROSpec arity).QueryCache)
    {z : α × (PrimaryHashROSpec arity).QueryCache}
    (hz : z ∈ support ((simulateQ (primaryHashROImpl arity) oa).run c)) :
    z.2.toSet.encard ≤ c.toSet.encard + Q := by
  have key := hQ.resource_le_add_of_mem_support_run_simulateQ
    (impl := primaryHashROImpl arity) (fun s => s.toSet.encard) (fun t s w hw => ?_) hz
  · exact key
  rcases t with i | q
  · rw [primaryHashROImpl_inl_run, support_map] at hw
    obtain ⟨u, -, rfl⟩ := hw
    simp
  · change w ∈ support (((PrimaryHashROSpec arity).randomOracle q).run s) at hw
    rw [randomOracle.run_eq] at hw
    cases hsq : s q with
    | some v =>
        simp only [hsq, support_pure, Set.mem_singleton_iff] at hw
        cases hw
        simp
    | none =>
        simp only [hsq, mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at hw
        obtain ⟨u, -, rfl⟩ := hw
        simpa using OracleSpec.QueryCache.toSet_encard_cacheQuery_le s q u

private lemma primaryHashROImpl_cache_mono {arity : Nat} {α : Type}
    (oa : OracleComp (unifSpec + PrimaryHashROSpec arity) α)
    (c : (PrimaryHashROSpec arity).QueryCache)
    {z : α × (PrimaryHashROSpec arity).QueryCache}
    (hz : z ∈ support ((simulateQ (primaryHashROImpl arity) oa).run c)) :
    c ≤ z.2 := by
  induction oa using OracleComp.inductionOn generalizing c with
  | pure a =>
      simp only [simulateQ_pure, StateT.run_pure, support_pure, Set.mem_singleton_iff] at hz
      subst hz
      exact le_rfl
  | query_bind t k ih =>
      simp only [simulateQ_bind, simulateQ_query, OracleQuery.input_query,
        OracleQuery.cont_query, id_map, StateT.run_bind, mem_support_bind_iff] at hz
      obtain ⟨⟨v, c'⟩, hw, hz⟩ := hz
      refine le_trans ?_ (ih v c' hz)
      rcases t with i | q
      · rw [primaryHashROImpl_inl_run, support_map] at hw
        obtain ⟨u, -, hu⟩ := hw
        cases hu
        exact le_rfl
      · change (v, c') ∈ support (((PrimaryHashROSpec arity).randomOracle q).run c) at hw
        rw [randomOracle.run_eq] at hw
        cases hcq : c q with
        | some u =>
            simp only [hcq, support_pure, Set.mem_singleton_iff] at hw
            cases hw
            exact le_rfl
        | none =>
            simp only [hcq, mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at hw
            obtain ⟨u, -, hu⟩ := hw
            cases hu
            exact c.le_cacheQuery hcq

private lemma flaggedPrimaryHash_mono {arity : Nat}
    (rSalt : VestaFp) (qT? : Option (IVCStateHashInput arity 2 4 VestaFp)) (hFull : VestaFp) :
    ∀ t s, s.2 = true →
      ∀ z ∈ support ((flaggedPrimaryHashImpl rSalt qT? hFull t).run s), z.2.2 = true := by
  rintro (i | q) ⟨c, b⟩ hb z hz
  · rw [flaggedPrimaryHashImpl_inl_run, support_map] at hz
    obtain ⟨u, -, rfl⟩ := hz
    exact hb
  · rw [flaggedPrimaryHashImpl_inr_run] at hz
    dsimp only at hz
    cases qT? with
    | none =>
        simp only [support_map] at hz
        obtain ⟨⟨v, c'⟩, -, rfl⟩ := hz
        simp [Or.inl hb]
    | some qT =>
        dsimp only at hz
        split_ifs at hz
        · simp only [support_pure, Set.mem_singleton_iff] at hz
          subst hz
          simp [Or.inl hb]
        · simp only [support_map] at hz
          obtain ⟨⟨v, c'⟩, -, rfl⟩ := hz
          simp [Or.inl hb]

private lemma flaggedPrimaryHash_agree_good {arity : Nat}
    (rSalt : VestaFp) (qT? : Option (IVCStateHashInput arity 2 4 VestaFp))
    (hqR : ∀ qT ∈ qT?, qT.r = rSalt) (hFull : VestaFp) :
    ∀ t s, ¬ (s.2 = true) →
      ∀ q : (unifSpec + PrimaryHashROSpec arity).Range t ×
            ((PrimaryHashROSpec arity).QueryCache × Bool) → Prop,
        Pr{let z ← (flaggedPrimaryHashImpl rSalt qT? hFull t).run s}[q z ∧ ¬ (z.2.2 = true)] =
          Pr{let z ← (flaggedPrimaryHashImpl rSalt none hFull t).run s}[q z ∧ ¬ (z.2.2 = true)] := by
  rintro (i | inp) ⟨c, b⟩ hb ev
  · rfl
  · by_cases hqr : inp.r = rSalt
    · have hzero₁ :
          Pr{let z ← (flaggedPrimaryHashImpl rSalt qT? hFull (.inr inp)).run (c, b)}[
            ev z ∧ ¬ (z.2.2 = true)] = 0 := by
        refine prEvent_eq_zero_of_forall_mem_support _ _ fun z hz h => h.2 ?_
        rw [flaggedPrimaryHashImpl_inr_run] at hz
        dsimp only at hz
        cases qT? with
        | none =>
            simp only [support_map] at hz
            obtain ⟨⟨v, c'⟩, -, rfl⟩ := hz
            simp [hqr]
        | some qT =>
            dsimp only at hz
            split_ifs at hz
            · simp only [support_pure, Set.mem_singleton_iff] at hz
              subst hz
              simp [hqr]
            · simp only [support_map] at hz
              obtain ⟨⟨v, c'⟩, -, rfl⟩ := hz
              simp [hqr]
      have hzero₂ :
          Pr{let z ← (flaggedPrimaryHashImpl rSalt none hFull (.inr inp)).run (c, b)}[
            ev z ∧ ¬ (z.2.2 = true)] = 0 := by
        refine prEvent_eq_zero_of_forall_mem_support _ _ fun z hz h => h.2 ?_
        rw [flaggedPrimaryHashImpl_inr_run, support_map] at hz
        obtain ⟨⟨v, c'⟩, -, rfl⟩ := hz
        simp [hqr]
      rw [hzero₁, hzero₂]
    · cases qT? with
      | none => rfl
      | some qT =>
          have hne : ¬ (c inp = none ∧ inp = qT) := by
            rintro ⟨_, rfl⟩
            exact hqr (hqR inp rfl)
          have hl : (flaggedPrimaryHashImpl rSalt (some qT) hFull (.inr inp)).run (c, b) =
              (flaggedPrimaryHashImpl rSalt none hFull (.inr inp)).run (c, b) := by
            rw [flaggedPrimaryHashImpl_inr_run, flaggedPrimaryHashImpl_inr_run]
            simp [hne]
          rw [hl]

/-- **2-Stage Adaptive Poseidon-ROM Bound on Salted `ivcHashPrimary` Hiding (`≤ (Q₁ + Q₂) / Pasta.q`,
`D19` Layer B, `G3`, `Finding 11`)**:
in `PrimaryHashROSpec`, any 2-stage adaptive adversary `(chooseRO, distRO)` making `≤ Q₁` pre-challenge
and `≤ Q₂` post-challenge Poseidon-RO queries distinguishes `zReal` from `zSim` under an unrevealed
uniform salt `rSalt ← $ᵗ VestaFp` with TV distance at most `(Q₁ + Q₂) / Pasta.q`! -/
theorem saltedPrimaryHash_poseidonROM_bound {arity : Nat} {State α : Type}
    (Q₁ Q₂ : Nat)
    (chooseRO : OracleComp (unifSpec + PrimaryHashROSpec arity)
      ((VestaFp × Nat × Vector VestaFp arity × CycleRelaxedR1CSInstance 2 4 VestaFp) ×
       Vector VestaFp arity × Vector VestaFp arity × State))
    (distRO : VestaFp → State → OracleComp (unifSpec + PrimaryHashROSpec arity) α)
    (hQ₁ : IsROQueryBound chooseRO Q₁)
    (hQ₂ : ∀ hVal st, IsROQueryBound (distRO hVal st) Q₂) :
    let roImpl :=
      (QueryImpl.ofLift unifSpec (StateT (PrimaryHashROSpec arity).QueryCache ProbComp)) +
        (PrimaryHashROSpec arity).randomOracle
    let runGame (useReal : Bool) : ProbComp α := do
      let (((ppDigest, stepIdx, z0, U2), zReal, zSim, st), cache₁) ←
        (simulateQ roImpl chooseRO).run ∅
      let rSalt ← $ᵗ VestaFp
      let zTarget := if useReal then zReal else zSim
      (simulateQ roImpl do
        let hFull ← liftM ((PrimaryHashROSpec arity).query
          { ppDigest := ppDigest, i := VestaFp.ofNat stepIdx,
            z0 := z0, zi := zTarget, U := U2, r := rSalt })
        let hTrunc := VestaFp.ofNat (hFull.toNat % 2 ^ novaHashBits)
        distRO hTrunc st).run' cache₁
    discreteETVDist (runGame true) (runGame false) ≤
      ((Q₁ + Q₂ : Nat) : ℝ≥0∞) / (Pasta.q : ℝ≥0∞) := by
  classical
  let roImpl := primaryHashROImpl arity
  let badCache (c : (PrimaryHashROSpec arity).QueryCache) (rSalt : VestaFp) : Prop :=
    ∃ q, c q ≠ none ∧ q.r = rSalt
  let qOf (ppDigest : VestaFp) (stepIdx : Nat) (z0 : Vector VestaFp arity)
      (U2 : CycleRelaxedR1CSInstance 2 4 VestaFp) (zi : Vector VestaFp arity) (rSalt : VestaFp) :
      IVCStateHashInput arity 2 4 VestaFp :=
    { ppDigest := ppDigest, i := VestaFp.ofNat stepIdx,
      z0 := z0, zi := zi, U := U2, r := rSalt }
  let augGame (useReal : Bool) : ProbComp (α × Bool) := do
    let (((ppDigest, stepIdx, z0, U2), zReal, zSim, st), cache₁) ←
      (simulateQ roImpl chooseRO).run ∅
    let rSalt ← $ᵗ VestaFp
    let qT := qOf ppDigest stepIdx z0 U2 (if useReal then zReal else zSim) rSalt
    if decide (badCache cache₁ rSalt) then
      let out ← (simulateQ roImpl do
        let hFull ← liftM ((PrimaryHashROSpec arity).query qT)
        let hTrunc := VestaFp.ofNat (hFull.toNat % 2 ^ novaHashBits)
        distRO hTrunc st).run' cache₁
      pure (out, true)
    else
      let hFull ← $ᵗ VestaFp
      let hTrunc := VestaFp.ofNat (hFull.toNat % 2 ^ novaHashBits)
      let (out, (_, bad')) ←
        (simulateQ (flaggedPrimaryHashImpl rSalt (some qT) hFull) (distRO hTrunc st)).run
          (cache₁, false)
      pure (out, bad')
  have hStage2_miss : ∀ (qT : IVCStateHashInput arity 2 4 VestaFp)
      (st : State) (c : (PrimaryHashROSpec arity).QueryCache),
      c qT = none →
      (simulateQ roImpl do
        let hFull ← liftM ((PrimaryHashROSpec arity).query qT)
        let hTrunc := VestaFp.ofNat (hFull.toNat % 2 ^ novaHashBits)
        distRO hTrunc st).run' c =
      (do
        let hFull ← $ᵗ VestaFp
        let hTrunc := VestaFp.ofNat (hFull.toNat % 2 ^ novaHashBits)
        (simulateQ roImpl (distRO hTrunc st)).run' (c.cacheQuery qT hFull)) := by
    intro qT st c hcq
    rw [simulateQ_bind]
    have hq : simulateQ roImpl (liftM ((PrimaryHashROSpec arity).query qT)) =
        (PrimaryHashROSpec arity).randomOracle qT := by
      exact QueryImpl.simulateQ_add_liftM_query_right _ _ qT
    rw [hq, StateT.run'_eq, StateT.run_bind, randomOracle.run_eq, hcq,
      map_bind, bind_assoc]
    refine bind_congr fun hFull => ?_
    simp [StateT.run'_eq]
  have hMarg : ∀ useReal : Bool,
      Prod.fst <$> augGame useReal =
        (do
          let (((ppDigest, stepIdx, z0, U2), zReal, zSim, st), cache₁) ←
            (simulateQ roImpl chooseRO).run ∅
          let rSalt ← $ᵗ VestaFp
          let zTarget := if useReal then zReal else zSim
          (simulateQ roImpl do
            let hFull ← liftM ((PrimaryHashROSpec arity).query
              (qOf ppDigest stepIdx z0 U2 zTarget rSalt))
            let hTrunc := VestaFp.ofNat (hFull.toNat % 2 ^ novaHashBits)
            distRO hTrunc st).run' cache₁) := by
    intro useReal
    dsimp only [augGame]
    rw [map_bind]
    refine bind_congr fun ⟨⟨⟨ppDigest, stepIdx, z0, U2⟩, zReal, zSim, st⟩, cache₁⟩ => ?_
    rw [map_bind]
    refine bind_congr fun rSalt => ?_
    by_cases hbad : badCache cache₁ rSalt
    · simp [hbad]
    · simp only [decide_eq_false hbad, Bool.false_eq_true, ↓reduceIte, map_bind]
      have hcq : cache₁ (qOf ppDigest stepIdx z0 U2 (if useReal then zReal else zSim) rSalt) =
          none := by
        cases h : cache₁ (qOf ppDigest stepIdx z0 U2 (if useReal then zReal else zSim) rSalt) with
        | none => rfl
        | some v => exact absurd ⟨_, Option.ne_none_iff_exists'.mpr ⟨v, h⟩, rfl⟩ hbad
      rw [hStage2_miss _ _ _ hcq]
      refine bind_congr fun hFull => ?_
      have hfst := flaggedPrimaryHash_fst_eq_roImpl rSalt
        (qOf ppDigest stepIdx z0 U2 (if useReal then zReal else zSim) rSalt) hFull
        (distRO (VestaFp.ofNat (hFull.toNat % 2 ^ novaHashBits)) st) cache₁ false
      simpa [hcq] using hfst
  have hAgree : ∀ p : α × Bool → Prop,
      Pr{let x ← augGame true}[p x ∧ ¬ (x.2 = true)] =
        Pr{let y ← augGame false}[p y ∧ ¬ (y.2 = true)] := by
    intro p
    dsimp only [augGame]
    simp only [prEvent_norm]
    refine prEvent_bind_congr_prop _ _ _ fun res₁ => ?_
    rcases res₁ with ⟨⟨⟨ppDigest, stepIdx, z0, U2⟩, zReal, zSim, st⟩, cache₁⟩
    refine prEvent_bind_congr_prop _ _ _ fun rSalt => ?_
    by_cases hbad : badCache cache₁ rSalt
    · simp [hbad]
    · simp only [decide_eq_false hbad, Bool.false_eq_true, ↓reduceIte, prEvent_norm]
      refine prEvent_bind_congr_prop _ _ _ fun hFull => ?_
      set hTrunc := VestaFp.ofNat (hFull.toNat % 2 ^ novaHashBits)
      set qR := qOf ppDigest stepIdx z0 U2 zReal rSalt
      set qS := qOf ppDigest stepIdx z0 U2 zSim rSalt
      have h1 := OracleComp.ProgramLogic.Relational.prEvent_simulateQ_run_and_not_bad_eq
        (flaggedPrimaryHashImpl rSalt (some qR) hFull)
        (flaggedPrimaryHashImpl rSalt none hFull)
        (fun s => s.2 = true)
        (flaggedPrimaryHash_agree_good rSalt (some qR) (fun _ h => Option.some.inj h ▸ rfl) hFull)
        (flaggedPrimaryHash_mono rSalt (some qR) hFull)
        (flaggedPrimaryHash_mono rSalt none hFull)
        (distRO hTrunc st) (cache₁, false) (fun z => p (z.1, z.2.2))
      have h2 := OracleComp.ProgramLogic.Relational.prEvent_simulateQ_run_and_not_bad_eq
        (flaggedPrimaryHashImpl rSalt (some qS) hFull)
        (flaggedPrimaryHashImpl rSalt none hFull)
        (fun s => s.2 = true)
        (flaggedPrimaryHash_agree_good rSalt (some qS) (fun _ h => Option.some.inj h ▸ rfl) hFull)
        (flaggedPrimaryHash_mono rSalt (some qS) hFull)
        (flaggedPrimaryHash_mono rSalt none hFull)
        (distRO hTrunc st) (cache₁, false) (fun z => p (z.1, z.2.2))
      simpa [prEvent_norm] using h1.trans h2.symm
  have hBadEq :
      Pr{let y ← augGame false}[y.2 = true] ≤
        Pr{let x ← augGame true}[x.2 = true] := by
    refine le_of_eq ?_
    dsimp only [augGame]
    simp only [prEvent_norm]
    refine prEvent_bind_congr_prop _ _ _ fun res₁ => ?_
    rcases res₁ with ⟨⟨⟨ppDigest, stepIdx, z0, U2⟩, zReal, zSim, st⟩, cache₁⟩
    refine prEvent_bind_congr_prop _ _ _ fun rSalt => ?_
    by_cases hbad : badCache cache₁ rSalt
    · simp only [decide_eq_true hbad, ↓reduceIte, prEvent_norm]
      rw [OracleComp.prEvent_true_eq_one, OracleComp.prEvent_true_eq_one]
    · simp only [decide_eq_false hbad, Bool.false_eq_true, ↓reduceIte, prEvent_norm]
      refine prEvent_bind_congr_prop _ _ _ fun hFull => ?_
      set hTrunc := VestaFp.ofNat (hFull.toNat % 2 ^ novaHashBits)
      set qR := qOf ppDigest stepIdx z0 U2 zReal rSalt
      set qS := qOf ppDigest stepIdx z0 U2 zSim rSalt
      have h1 := OracleComp.ProgramLogic.Relational.prEvent_simulateQ_run_bad_eq
        (flaggedPrimaryHashImpl rSalt (some qS) hFull)
        (flaggedPrimaryHashImpl rSalt none hFull)
        (fun s => s.2 = true)
        (flaggedPrimaryHash_agree_good rSalt (some qS) (fun _ h => Option.some.inj h ▸ rfl) hFull)
        (flaggedPrimaryHash_mono rSalt (some qS) hFull)
        (flaggedPrimaryHash_mono rSalt none hFull)
        (distRO hTrunc st) (cache₁, false)
      have h2 := OracleComp.ProgramLogic.Relational.prEvent_simulateQ_run_bad_eq
        (flaggedPrimaryHashImpl rSalt (some qR) hFull)
        (flaggedPrimaryHashImpl rSalt none hFull)
        (fun s => s.2 = true)
        (flaggedPrimaryHash_agree_good rSalt (some qR) (fun _ h => Option.some.inj h ▸ rfl) hFull)
        (flaggedPrimaryHash_mono rSalt (some qR) hFull)
        (flaggedPrimaryHash_mono rSalt none hFull)
        (distRO hTrunc st) (cache₁, false)
      simpa [prEvent_norm] using h1.trans h2.symm
  have hTV : discreteETVDist
      (do
        let (((ppDigest, stepIdx, z0, U2), zReal, zSim, st), cache₁) ←
          (simulateQ roImpl chooseRO).run ∅
        let rSalt ← $ᵗ VestaFp
        let zTarget := if true then zReal else zSim
        (simulateQ roImpl do
          let hFull ← liftM ((PrimaryHashROSpec arity).query
            (qOf ppDigest stepIdx z0 U2 zTarget rSalt))
          let hTrunc := VestaFp.ofNat (hFull.toNat % 2 ^ novaHashBits)
          distRO hTrunc st).run' cache₁)
      (do
        let (((ppDigest, stepIdx, z0, U2), zReal, zSim, st), cache₁) ←
          (simulateQ roImpl chooseRO).run ∅
        let rSalt ← $ᵗ VestaFp
        let zTarget := if false then zReal else zSim
        (simulateQ roImpl do
          let hFull ← liftM ((PrimaryHashROSpec arity).query
            (qOf ppDigest stepIdx z0 U2 zTarget rSalt))
          let hTrunc := VestaFp.ofNat (hFull.toNat % 2 ^ novaHashBits)
          distRO hTrunc st).run' cache₁) ≤
      Pr{let x ← augGame true}[x.2 = true] := by
    rw [← hMarg true, ← hMarg false]
    let _ : MeasurableSpace α := ⊤
    exact measureETVDist_map_le_prEvent_of_agree (augGame true) (augGame false) Prod.fst
      (fun x => x.2 = true) hAgree hBadEq
  have hBadEnd :
      Pr{let x ← augGame true}[x.2 = true] =
        Pr{let (((_, _, _, _), _, _, st), cache₁) ← (simulateQ roImpl chooseRO).run ∅
           let hFull ← $ᵗ VestaFp
           let (_, cache₂) ← (simulateQ roImpl
             (distRO (VestaFp.ofNat (hFull.toNat % 2 ^ novaHashBits)) st)).run cache₁
           let rSalt ← $ᵗ VestaFp}[badCache cache₂ rSalt] := by
    have h1 :
        Pr{let x ← augGame true}[x.2 = true] =
          Pr{let (((_, _, _, _), _, _, st), cache₁) ← (simulateQ roImpl chooseRO).run ∅
             let rSalt ← $ᵗ VestaFp
             let hFull ← $ᵗ VestaFp
             let (_, cache₂) ← (simulateQ roImpl
               (distRO (VestaFp.ofNat (hFull.toNat % 2 ^ novaHashBits)) st)).run cache₁}[
            badCache cache₂ rSalt] := by
      dsimp only [augGame]
      simp only [prEvent_norm]
      refine prEvent_bind_congr_prop _ _ _ fun res₁ => ?_
      rcases res₁ with ⟨⟨⟨ppDigest, stepIdx, z0, U2⟩, zReal, zSim, st⟩, cache₁⟩
      refine prEvent_bind_congr_prop _ _ _ fun rSalt => ?_
      by_cases hbad : badCache cache₁ rSalt
      · simp only [decide_eq_true hbad, ↓reduceIte, prEvent_norm]
        have hLHS : Pr{let _ ← (simulateQ roImpl do
            let hFull ← liftM ((PrimaryHashROSpec arity).query
              (qOf ppDigest stepIdx z0 U2 zReal rSalt))
            let hTrunc := VestaFp.ofNat (hFull.toNat % 2 ^ novaHashBits)
            distRO hTrunc st).run' cache₁}[True] = 1 :=
          OracleComp.prEvent_true_eq_one _
        have hRHS :
            Pr{let hFull ← $ᵗ VestaFp
               let (_, cache₂) ← (simulateQ roImpl
                 (distRO (VestaFp.ofNat (hFull.toNat % 2 ^ novaHashBits)) st)).run cache₁}[
              badCache cache₂ rSalt] = 1 := by
          refine le_antisymm (prEvent_le_one _) ?_
          rw [← OracleComp.prEvent_true_eq_one ($ᵗ VestaFp >>= fun hFull =>
            (simulateQ roImpl (distRO (VestaFp.ofNat (hFull.toNat % 2 ^ novaHashBits)) st)).run cache₁)]
          simp only [prEvent_norm]
          refine prEvent_bind_mono_prop _ _ _ fun hFull => ?_
          refine prEvent_mono_of_support _ _ _ fun z hz _ => ?_
          have hle := primaryHashROImpl_cache_mono _ cache₁ hz
          rcases hbad with ⟨q, hq, hqr⟩
          cases hcq : cache₁ q with
          | none => exact absurd hcq hq
          | some v =>
              have hq2 : z.2 q = some v := hle hcq
              exact ⟨q, Option.ne_none_iff_exists'.mpr ⟨v, hq2⟩, hqr⟩
        simpa [prEvent_norm] using hLHS.trans hRHS.symm
      · simp only [decide_eq_false hbad, Bool.false_eq_true, ↓reduceIte, prEvent_norm]
        refine prEvent_bind_congr_prop _ _ _ fun hFull => ?_
        set hTrunc := VestaFp.ofNat (hFull.toNat % 2 ^ novaHashBits)
        set qR := qOf ppDigest stepIdx z0 U2 zReal rSalt
        have hRel := OracleComp.ProgramLogic.Relational.prEvent_simulateQ_run_bad_eq
          (flaggedPrimaryHashImpl rSalt (some qR) hFull)
          (flaggedPrimaryHashImpl rSalt none hFull)
          (fun s => s.2 = true)
          (flaggedPrimaryHash_agree_good rSalt (some qR) (fun _ h => Option.some.inj h ▸ rfl) hFull)
          (flaggedPrimaryHash_mono rSalt (some qR) hFull)
          (flaggedPrimaryHash_mono rSalt none hFull)
          (distRO hTrunc st) (cache₁, false)
        have hIff : ∀ z ∈ support ((simulateQ (flaggedPrimaryHashImpl rSalt none hFull)
            (distRO hTrunc st)).run (cache₁, false)),
            z.2.2 = true ↔ badCache z.2.1 rSalt := fun z hz =>
          flaggedPrimaryHash_noTarget_bad_iff rSalt hFull (distRO hTrunc st) cache₁ false
            (by simp [badCache, hbad]) hz
        have hEqBad :
            Pr{let z ← (simulateQ (flaggedPrimaryHashImpl rSalt none hFull)
                (distRO hTrunc st)).run (cache₁, false)}[z.2.2 = true] =
              Pr{let z ← (simulateQ (flaggedPrimaryHashImpl rSalt none hFull)
                  (distRO hTrunc st)).run (cache₁, false)}[badCache z.2.1 rSalt] :=
          prEvent_congr_of_support _ _ _ hIff
        have hProj :
            Pr{let z ← (simulateQ (flaggedPrimaryHashImpl rSalt none hFull)
                (distRO hTrunc st)).run (cache₁, false)}[badCache z.2.1 rSalt] =
              Pr{let z ← (simulateQ roImpl (distRO hTrunc st)).run cache₁}[badCache z.2 rSalt] := by
          rw [← flaggedPrimaryHash_noTarget_proj_eq_roImpl rSalt hFull (distRO hTrunc st) cache₁ false]
          simp only [prEvent_norm]
        simpa [prEvent_norm] using (hRel.trans hEqBad).trans hProj
    rw [h1]
    have hSwap1 :
        (do
          let (((_, _, _, _), _, _, st), cache₁) ← (simulateQ roImpl chooseRO).run ∅
          let rSalt ← $ᵗ VestaFp
          let hFull ← $ᵗ VestaFp
          let (_, cache₂) ← (simulateQ roImpl
            (distRO (VestaFp.ofNat (hFull.toNat % 2 ^ novaHashBits)) st)).run cache₁
          pure (badCache cache₂ rSalt)) =ᵈ
        (do
          let (((_, _, _, _), _, _, st), cache₁) ← (simulateQ roImpl chooseRO).run ∅
          let hFull ← $ᵗ VestaFp
          let (_, cache₂) ← (simulateQ roImpl
            (distRO (VestaFp.ofNat (hFull.toNat % 2 ^ novaHashBits)) st)).run cache₁
          let rSalt ← $ᵗ VestaFp
          pure (badCache cache₂ rSalt)) := by
      refine EvalDistEq.bind_right _ fun ⟨⟨⟨_, _, _, _⟩, _, _, st⟩, cache₁⟩ => ?_
      refine (OracleComp.EvalDistEq.bind_bind_swap ($ᵗ VestaFp) ($ᵗ VestaFp) _).trans ?_
      refine EvalDistEq.bind_right _ fun hFull => ?_
      exact OracleComp.EvalDistEq.bind_bind_swap ($ᵗ VestaFp) _ _
    rw [prEvent_def, prEvent_def]
    exact congrArg (· {True}) hSwap1.evalDist_eq
  refine hTV.trans (hBadEnd.le.trans ?_)
  simp only [prEvent_norm]
  refine prEvent_bind_le_of_support_prop _ _ _ fun res₁ hsupp₁ => ?_
  rcases res₁ with ⟨⟨⟨_, _, _, _⟩, _, _, st⟩, cache₁⟩
  have hCard₁ : cache₁.toSet.encard ≤ (Q₁ : ℕ∞) := by
    have h := primaryHashROImpl_toSet_encard_le hQ₁ ∅ hsupp₁
    rwa [OracleSpec.QueryCache.toSet_empty, Set.encard_empty, zero_add] at h
  refine prEvent_bind_le_of_support_prop _ _ _ fun hFull _ => ?_
  set hTrunc := VestaFp.ofNat (hFull.toNat % 2 ^ novaHashBits)
  refine prEvent_bind_le_of_support_prop _ _ _ fun res₂ hsupp₂ => ?_
  rcases res₂ with ⟨_, cache₂⟩
  have hCard₂ : cache₂.toSet.encard ≤ ((Q₁ + Q₂ : Nat) : ℕ∞) := by
    have h := primaryHashROImpl_toSet_encard_le (hQ₂ hTrunc st) cache₁ hsupp₂
    rw [Nat.cast_add]
    exact h.trans (add_le_add hCard₁ le_rfl)
  let domSet : Set (IVCStateHashInput arity 2 4 VestaFp) := { q | (cache₂ q).isSome }
  have hDomCard : domSet.encard ≤ ((Q₁ + Q₂ : Nat) : ℕ∞) :=
    (OracleSpec.QueryCache.encard_le_toSet_encard domSet fun _ hq => hq).trans hCard₂
  have hDomFin : domSet.Finite := Set.finite_of_encard_le_coe hDomCard
  let rFin : Finset VestaFp := hDomFin.toFinset.image (·.r)
  have hrFinCard : rFin.card ≤ Q₁ + Q₂ := by
    refine le_trans Finset.card_image_le ?_
    have hcoe : (hDomFin.toFinset.card : ℕ∞) ≤ ((Q₁ + Q₂ : Nat) : ℕ∞) := by
      rwa [← hDomFin.encard_eq_coe_toFinset_card]
    exact_mod_cast hcoe
  have hLeMem : Pr{let rSalt ← $ᵗ VestaFp}[badCache cache₂ rSalt] ≤
      Pr{let rSalt ← $ᵗ VestaFp}[∃ r ∈ rFin, r = rSalt] := by
    refine prEvent_mono _ _ _ fun rSalt ⟨q, hq, hqr⟩ => ?_
    refine ⟨q.r, Finset.mem_image.mpr ⟨q, hDomFin.mem_toFinset.mpr ?_, rfl⟩, hqr⟩
    exact Option.isSome_iff_ne_none.mpr hq
  refine hLeMem.trans ?_
  refine (prEvent_exists_finset_le rFin ($ᵗ VestaFp) _).trans ?_
  calc ∑ r ∈ rFin, Pr{let rSalt ← $ᵗ VestaFp}[r = rSalt]
      = ∑ _r ∈ rFin, ((1 : ℝ≥0∞) / (Pasta.q : ℝ≥0∞)) := by
          refine Finset.sum_congr rfl fun r _ => ?_
          have hEq : Pr{let rSalt ← $ᵗ VestaFp}[r = rSalt] =
              Pr{let rSalt ← $ᵗ VestaFp}[rSalt = r] := by
            simp_rw [eq_comm]
          rw [hEq, SampleableType.prEvent_uniformSample_eq_singleton r, card_vestaFp, one_div]
    _ = (rFin.card : ℝ≥0∞) / (Pasta.q : ℝ≥0∞) := by
          rw [Finset.sum_const, nsmul_eq_mul, mul_one_div]
    _ ≤ ((Q₁ + Q₂ : Nat) : ℝ≥0∞) / (Pasta.q : ℝ≥0∞) :=
          ENNReal.div_le_div_right (by exact_mod_cast hrFinCard) _

/-- **Explicit Black-Box Salted-Hash Reduction `layerBHashReduction` (`G3`, `Finding 11`, `D19` Layer B)**:
for each intermediate cycle `t : Fin extraSteps` (`0 ≤ t.val < extraSteps`), converts any 2-stage
`CompressedSNARK` distinguisher `(adv₁, adv₂)` directly into a standalone `SaltedPrimaryHashAdversary`
whose Left game (`useReal = true`) equals Hybrid `t.val` and whose Right game (`useReal = false`)
equals Hybrid `t.val + 1` (because the intermediate salt `blinds[t.val].rNext1` is overwritten
before `PublicIVCHeader.ri1` and never appears outside `ivcHashPrimary` at cycle `t.val + 1`!).

The reduction runs `adv₁`, the witness checker `isValidWitness`, the simulator stages and `adv₂`
once each, with a lazily sampled `NovaROSpec` random oracle; it is efficient whenever those are. An
aborted run (`isValidWitness` rejects) outputs `false`. -/
def layerBHashReduction {arity : Nat} {UserH State : Type}
    (pp : PublicParams arity UserH) (extraSteps : Nat)
    (isValidWitness : (Nat → Vector VestaFp arity) → (Nat → UserH) → Bool)
    (adv₁ : OracleComp (unifSpec + NovaROSpec)
      ((Nat → Vector VestaFp arity) × (Nat → UserH) × State))
    (adv₂ : CompressedSNARK arity → State → OracleComp (unifSpec + NovaROSpec) Bool)
    (t : Fin extraSteps) :
    SaltedPrimaryHashAdversary arity
      (Option ((Nat → Vector VestaFp arity) × State × NovaROSpec.QueryCache ×
        Vector BlindingSchedule (extraSteps + 1) ×
        Pallas.RelaxedR1CSInstance × Vesta.RelaxedR1CSInstance × VestaFp)) where
  choose := do
    let roImpl :=
      (QueryImpl.ofLift unifSpec (StateT NovaROSpec.QueryCache ProbComp)) +
        NovaROSpec.randomOracle
    let ((traj, advs, st), cache₁) ← (simulateQ roImpl adv₁).run ∅
    if !isValidWitness traj advs then
      let zDummy := Vector.replicate arity VestaFp.zero
      pure ((pp.digest.primary, 1, zDummy, defaultCycleRelaxedInstance 2 4), zDummy, zDummy, none)
    else
      let blinds ← BlindingSchedule.uniformVec (extraSteps + 1)
      let initAcc := (Pallas.RelaxedR1CSInstance.default 2, Vesta.RelaxedR1CSInstance.default 2,
        Vesta.R1CSInstance.ofCycleInstance (defaultCycleR1CSInstance 2 4),
        traj 0, VestaFp.zero, PallasFp.zero)
      let (rU1Pre, rU2Pre, lu2Pre, _, _, _) :=
        (List.range t.val).foldl
          (fun (rU1, rU2, l_u2, _, _, _) idx =>
            let b := blinds.toArray.getD idx {}
            let (rU1_in, rU2_cur, secFwd) := prepareSimIVCStep pp rU1 rU2 l_u2 idx b
            let zNext := traj 0
            let h1Out := ivcHashPrimary pp.digest.primary (idx + 1) (traj 0) zNext
              rU2_cur.toCycleInstance b.rNext1
            finishSimIVCStep pp rU1_in rU2_cur secFwd idx b zNext h1Out)
          initAcc
      let bt := blinds[t.val]'(Nat.lt_succ_of_lt t.isLt)
      let (rU1_in, rU2_cur, secFwd) := prepareSimIVCStep pp rU1Pre rU2Pre lu2Pre t.val bt
      pure ((pp.digest.primary, t.val + 1, traj 0, rU2_cur.toCycleInstance),
            traj (t.val + 1), traj 0,
            some (traj, st, cache₁, blinds, rU1_in, rU2_cur, secFwd))
  distinguish h1Out cont? := do
    match cont? with
    | none => pure false
    | some (traj, st, cache₁, blinds, rU1_in, rU2_cur, secFwd) =>
        let roImpl :=
          (QueryImpl.ofLift unifSpec (StateT NovaROSpec.QueryCache ProbComp)) +
            NovaROSpec.randomOracle
        let bt := blinds[t.val]'(Nat.lt_succ_of_lt t.isLt)
        let midAcc := finishSimIVCStep pp rU1_in rU2_cur secFwd t.val bt (traj 0) h1Out
        let remCount := extraSteps - t.val
        let (rU1F, rU2F, lu2F, zF, ri1F, ri2F) :=
          (List.range remCount).foldl
            (fun (rU1, rU2, l_u2, _, _, _) offset =>
              let idx := t.val + 1 + offset
              let b := blinds.toArray.getD idx {}
              let (rU1_i, rU2_c, secF) := prepareSimIVCStep pp rU1 rU2 l_u2 idx b
              let zNext := traj (idx + 1)
              let h1 := ivcHashPrimary pp.digest.primary (idx + 1) (traj 0) zNext
                rU2_c.toCycleInstance b.rNext1
              finishSimIVCStep pp rU1_i rU2_c secF idx b zNext h1)
            midAcc
        let (prf, progCache) ← simCompressedLayerA pp (extraSteps + 1) (traj 0) zF
          rU1F rU2F lu2F ri1F ri2F cache₁
        (simulateQ roImpl (adv₂ prf st)).run' progCache

private lemma discreteETVDist_triangle {m : Type → Type _} [EvalDistSemantics m] {α : Type}
    (mx my mz : m α) :
    discreteETVDist mx mz ≤ discreteETVDist mx my + discreteETVDist my mz := by
  let _ : MeasurableSpace α := ⊤
  exact measureETVDist_triangle mx my mz

private lemma discreteETVDist_eq_zero_of_evalDistEq {ι : Type} {spec : OracleSpec ι}
    [spec.AnswerMeasure] {α : Type} {mx my : OracleComp spec α} (h : mx =ᵈ my) :
    discreteETVDist mx my = 0 := by
  let _ : MeasurableSpace α := ⊤
  exact (measureETVDist_eq_zero_iff mx my).2 h.evalDist_eq

private lemma discreteETVDist_congr_evalDistEq {ι : Type} {spec : OracleSpec ι}
    [spec.AnswerMeasure] {α : Type} {mx mx' my my' : OracleComp spec α}
    (hx : mx =ᵈ mx') (hy : my =ᵈ my') :
    discreteETVDist mx my = discreteETVDist mx' my' := by
  let _ : MeasurableSpace α := ⊤
  dsimp only [discreteETVDist, measureETVDist]
  rw [hx.evalDist_eq, hy.evalDist_eq]

private lemma discreteETVDist_map_le {m : Type → Type _} [Monad m] [LawfulMonad m]
    [EvalDistSemantics m] [LawfulEvalDistSemantics m] {α β : Type}
    (mx my : m α) (f : α → β) :
    discreteETVDist (f <$> mx) (f <$> my) ≤ discreteETVDist mx my := by
  let _ : MeasurableSpace α := ⊤
  let _ : MeasurableSpace β := ⊤
  exact measureETVDist_map_le mx my f .of_discrete

private lemma novaROImpl_liftM_run {α : Type} (m : ProbComp α) (c : NovaROSpec.QueryCache) :
    (simulateQ
      ((QueryImpl.ofLift unifSpec (StateT NovaROSpec.QueryCache ProbComp)) +
        NovaROSpec.randomOracle)
      (liftM m : OracleComp (unifSpec + NovaROSpec) α)).run c =
      (fun x => (x, c)) <$> m := by
  induction m using OracleComp.inductionOn with
  | pure a => simp
  | query_bind i k ih =>
      rw [liftM_bind, simulateQ_bind, StateT.run_bind]
      have hq :
          ((simulateQ
            ((QueryImpl.ofLift unifSpec (StateT NovaROSpec.QueryCache ProbComp)) +
              NovaROSpec.randomOracle)
            (liftM (liftM (OracleSpec.query i) : ProbComp (unifSpec.Range i)) :
              OracleComp (unifSpec + NovaROSpec) (unifSpec.Range i))).run c) =
            (fun u => (u, c)) <$> (liftM (OracleSpec.query i) : ProbComp (unifSpec.Range i)) := by
        simp [QueryImpl.ofLift]
      rw [hq, bind_map_left]
      exact bind_congr fun u => ih u

private lemma novaROImpl_run'_map {α β : Type}
    (impl : QueryImpl (unifSpec + NovaROSpec) (StateT NovaROSpec.QueryCache ProbComp))
    (f : α → β) (oa : OracleComp (unifSpec + NovaROSpec) α) (c : NovaROSpec.QueryCache) :
    f <$> (simulateQ impl oa).run' c = (simulateQ impl (f <$> oa)).run' c := by
  simp only [map_eq_bind_pure_comp, StateT.run'_eq, simulateQ_bind, StateT.run_bind, bind_assoc]
  rfl

private def dummyRecSnark (arity : Nat) : RecursiveSNARK arity where
  rU1 := Pallas.RelaxedR1CSInstance.default 2
  rW1 := { rW := 0, rE := 0, W := #[], E := #[] }
  rU2 := Vesta.RelaxedR1CSInstance.default 2
  rW2 := { rW := 0, rE := 0, W := #[], E := #[] }
  l_u2 := Vesta.R1CSInstance.ofCycleInstance (defaultCycleR1CSInstance 2 4)
  l_w2 := { rW := 0, W := #[] }
  z0 := Vector.replicate arity VestaFp.zero
  zi := Vector.replicate arity VestaFp.zero
  i := 0
  ri1 := VestaFp.zero
  ri2 := PallasFp.zero

private lemma dummyRecSnark_verify_ne_ok {arity : Nat} {UserH : Type}
    (pp : PublicParams arity UserH) (out : Vector VestaFp arity) :
    RecursiveSNARK.verify pp (dummyRecSnark arity) (dummyRecSnark arity).i
      (dummyRecSnark arity).z0 ≠ .ok out := by
  intro h
  obtain ⟨hvp, _⟩ := (RecursiveSNARK.verify_eq_ok_iff ..).mp h
  exact Nat.lt_irrefl 0 hvp.step_pos

private lemma uniform_replace_rNext1 :
    (do let b ← BlindingSchedule.uniform; let r ← $ᵗ VestaFp; pure { b with rNext1 := r }) =ᵈ
      BlindingSchedule.uniform := by
  dsimp only [BlindingSchedule.uniform]
  simp only [bind_assoc, pure_bind]
  refine EvalDistEq.bind_right _ fun _ => EvalDistEq.bind_right _ fun _ =>
    EvalDistEq.bind_right _ fun _ => EvalDistEq.bind_right _ fun _ => ?_
  refine (EvalDistEq.bind_right _ fun _ =>
    OracleComp.EvalDistEq.bind_bind_swap ($ᵗ PallasFp) ($ᵗ VestaFp) _).trans ?_
  exact EvalDistEq.bind_const ($ᵗ VestaFp) _

private lemma vector_set_push_eq {α : Type} {n : Nat} (v : Vector α n) (b x : α) :
    (v.push b).set n x = v.push x := by
  ext j hj
  by_cases h : j = n
  · subst h; simp
  · rw [Vector.getElem_set_ne _ _ (Ne.symm h), Vector.getElem_push_lt (by omega),
      Vector.getElem_push_lt (by omega)]

private lemma vector_set_push_lt {α : Type} {n : Nat} (v : Vector α n) (b x : α)
    {i : Nat} (hi : i < n) :
    (v.push b).set i x = (v.set i x).push b := by
  ext j hj
  by_cases hjn : j = n
  · subst hjn
    rw [Vector.getElem_set_ne _ _ (by omega : i ≠ j), Vector.getElem_push_eq, Vector.getElem_push_eq]
  · by_cases hji : j = i
    · subst hji; simp [Vector.getElem_push_lt hi]
    · rw [Vector.getElem_set_ne _ _ (by omega : i ≠ j), Vector.getElem_push_lt (by omega : j < n),
        Vector.getElem_push_lt (by omega : j < n), Vector.getElem_set_ne _ _ (by omega : i ≠ j)]

private lemma uniformVec_replace_rNext1 : ∀ (n i : Nat) (_hi : i < n),
    (do let bs ← BlindingSchedule.uniformVec n; let r ← $ᵗ VestaFp
        pure (bs.set i { bs[i] with rNext1 := r })) =ᵈ
      BlindingSchedule.uniformVec n
  | 0, _, hi => absurd hi (Nat.not_lt_zero _)
  | n + 1, i, hi => by
      simp only [BlindingSchedule.uniformVec, bind_assoc, pure_bind]
      by_cases hin : i = n
      · subst hin
        refine EvalDistEq.bind_right _ fun p => ?_
        have hLHS :
            (do
              let x ← BlindingSchedule.uniform
              let r ← $ᵗ VestaFp
              pure ((p.push x).set i { (p.push x)[i] with rNext1 := r })) =
            (do
              let x ← BlindingSchedule.uniform
              let r ← $ᵗ VestaFp
              pure (p.push { x with rNext1 := r })) := by
          refine bind_congr fun x => bind_congr fun r => congrArg pure ?_
          rw [vector_set_push_eq]
          congr 1
          rw [Vector.getElem_push_eq]
        rw [hLHS]
        exact EvalDistEq.bind_left uniform_replace_rNext1 (fun b => pure (p.push b))
      · have hil : i < n := Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp hi) hin
        have hLHS :
            (do
              let p ← BlindingSchedule.uniformVec n
              let x ← BlindingSchedule.uniform
              let r ← $ᵗ VestaFp
              pure ((p.push x).set i { (p.push x)[i] with rNext1 := r })) =
            (do
              let p ← BlindingSchedule.uniformVec n
              let x ← BlindingSchedule.uniform
              let r ← $ᵗ VestaFp
              pure ((p.set i { p[i] with rNext1 := r }).push x)) := by
          refine bind_congr fun p => bind_congr fun x => bind_congr fun r => congrArg pure ?_
          rw [vector_set_push_lt _ _ _ hil]
          congr 1
          rw [Vector.getElem_push_lt hil]
        rw [hLHS]
        refine (EvalDistEq.bind_right _ fun (p : Vector BlindingSchedule n) =>
          OracleComp.EvalDistEq.bind_bind_swap BlindingSchedule.uniform ($ᵗ VestaFp)
            (fun b r => pure ((p.set i { p[i] with rNext1 := r }).push b))).trans ?_
        have hFactor :
            (do
              let p ← BlindingSchedule.uniformVec n
              let r ← $ᵗ VestaFp
              let b ← BlindingSchedule.uniform
              pure ((p.set i { p[i] with rNext1 := r }).push b)) =
            (do
              let p' ← (do
                let p ← BlindingSchedule.uniformVec n
                let r ← $ᵗ VestaFp
                pure (p.set i { p[i] with rNext1 := r }))
              let b ← BlindingSchedule.uniform
              pure (p'.push b)) := by
          simp only [bind_assoc, pure_bind]
        rw [hFactor]
        exact EvalDistEq.bind_left (uniformVec_replace_rNext1 n i hil) _

private lemma list_foldl_congr_mem {α β : Type} (l : List α) (f g : β → α → β) (init : β)
    (h : ∀ x ∈ l, ∀ a, f a x = g a x) : l.foldl f init = l.foldl g init := by
  induction l generalizing init with
  | nil => rfl
  | cons x xs ih =>
      simp only [List.foldl_cons]
      rw [h x (by simp) init]
      exact ih _ fun y hy a => h y (by simp [hy]) a

private def hybridState {arity : Nat} (traj : Nat → Vector VestaFp arity) (k stepIdx : Nat) :
    Vector VestaFp arity :=
  if stepIdx ≤ k then traj 0 else traj stepIdx

private lemma simIVCHeaderWithStates_congr {arity : Nat} {UserH : Type}
    (pp : PublicParams arity UserH) (extraSteps : Nat) (z0 : Vector VestaFp arity)
    (st₁ st₂ : Nat → Vector VestaFp arity)
    (h : ∀ idx < extraSteps + 1, st₁ (idx + 1) = st₂ (idx + 1)) :
    simIVCHeaderWithStates pp extraSteps z0 st₁ =
      simIVCHeaderWithStates pp extraSteps z0 st₂ := by
  dsimp only [simIVCHeaderWithStates]
  refine bind_congr fun blinds => bind_congr fun rTnifsU2 => ?_
  have hFold :
      (List.range (extraSteps + 1)).foldl
        (fun (rU1, rU2, l_u2, _, _, _) idx =>
          let b := blinds.toArray.getD idx {}
          let (rU1_in, rU2_cur, secFwd) := prepareSimIVCStep pp rU1 rU2 l_u2 idx b
          let zNext := st₁ (idx + 1)
          let h1Out := ivcHashPrimary pp.digest.primary (idx + 1) z0 zNext
            rU2_cur.toCycleInstance b.rNext1
          finishSimIVCStep pp rU1_in rU2_cur secFwd idx b zNext h1Out)
        (Pallas.RelaxedR1CSInstance.default 2, Vesta.RelaxedR1CSInstance.default 2,
          Vesta.R1CSInstance.ofCycleInstance (defaultCycleR1CSInstance 2 4),
          z0, VestaFp.zero, PallasFp.zero) =
      (List.range (extraSteps + 1)).foldl
        (fun (rU1, rU2, l_u2, _, _, _) idx =>
          let b := blinds.toArray.getD idx {}
          let (rU1_in, rU2_cur, secFwd) := prepareSimIVCStep pp rU1 rU2 l_u2 idx b
          let zNext := st₂ (idx + 1)
          let h1Out := ivcHashPrimary pp.digest.primary (idx + 1) z0 zNext
            rU2_cur.toCycleInstance b.rNext1
          finishSimIVCStep pp rU1_in rU2_cur secFwd idx b zNext h1Out)
        (Pallas.RelaxedR1CSInstance.default 2, Vesta.RelaxedR1CSInstance.default 2,
          Vesta.R1CSInstance.ofCycleInstance (defaultCycleR1CSInstance 2 4),
          z0, VestaFp.zero, PallasFp.zero) := by
    refine list_foldl_congr_mem _ _ _ _ fun idx hidx a => ?_
    rw [List.mem_range] at hidx
    dsimp only
    rw [h idx hidx]
  rw [hFold]

private lemma list_range_split (n k : Nat) (hk : k < n) :
    List.range n = List.range k ++ [k] ++ (List.range (n - 1 - k)).map (fun o => k + 1 + o) := by
  have h1 : n = (k + 1) + (n - 1 - k) := by omega
  conv_lhs => rw [h1, List.range_add, List.range_succ]

private lemma vector_set_toArray_getD {α : Type} {n : Nat} (v : Vector α n)
    {i j : Nat} (hi : i < n) (x d : α) :
    (v.set i x).toArray.getD j d = if j = i then x else v.toArray.getD j d := by
  by_cases hj : j < n
  · have h1 : (v.set i x).toArray.getD j d = (v.set i x)[j] := by
      simp only [Array.getD, Vector.size_toArray, hj, dite_true]
      rfl
    have h2 : v.toArray.getD j d = v[j] := by simp [Array.getD, hj]
    rw [h1, h2]
    by_cases hji : j = i
    · subst hji; simp
    · simp [hji, Vector.getElem_set_ne _ _ (Ne.symm hji)]
  · have hne : j ≠ i := by omega
    simp [Array.getD, hj, hne]

private lemma finishSimIVCStep_fst3_congr {arity : Nat} {UserH : Type}
    (pp : PublicParams arity UserH)
    (rU1_in : Pallas.RelaxedR1CSInstance) (rU2_cur : Vesta.RelaxedR1CSInstance)
    (secFwd : VestaFp) (idx : Nat) (b₁ b₂ : BlindingSchedule)
    (zNext₁ zNext₂ : Vector VestaFp arity) (h1Out : VestaFp)
    (hbW1 : b₁.rW1 = b₂.rW1) (hbT1 : b₁.rT1 = b₂.rT1)
    (hbW2 : b₁.rW2 = b₂.rW2) (hbN2 : b₁.rNext2 = b₂.rNext2) :
    let a₁ := finishSimIVCStep pp rU1_in rU2_cur secFwd idx b₁ zNext₁ h1Out
    let a₂ := finishSimIVCStep pp rU1_in rU2_cur secFwd idx b₂ zNext₂ h1Out
    a₁.1 = a₂.1 ∧ a₁.2.1 = a₂.2.1 ∧ a₁.2.2.1 = a₂.2.2.1 := by
  simp only [finishSimIVCStep, hbW1, hbT1, hbW2, hbN2, and_self]

private lemma list_range_succ_cons : ∀ k : Nat, List.range (k + 1) = 0 :: (List.range k).map (· + 1)
  | 0 => rfl
  | k + 1 => by
      conv_lhs => rw [List.range_succ, list_range_succ_cons k]
      rw [List.range_succ, List.map_append, List.map_singleton]
      rfl

private lemma hybridStep_foldl_eq {arity : Nat} {UserH : Type}
    (pp : PublicParams arity UserH) (extraSteps : Nat)
    (traj : Nat → Vector VestaFp arity) (t : Fin extraSteps)
    (useReal : Bool) (blinds : Vector BlindingSchedule (extraSteps + 1)) (rSalt : VestaFp) :
    let blinds' := blinds.set t.val { blinds[t.val] with rNext1 := rSalt }
    let initAcc := (Pallas.RelaxedR1CSInstance.default 2, Vesta.RelaxedR1CSInstance.default 2,
      Vesta.R1CSInstance.ofCycleInstance (defaultCycleR1CSInstance 2 4),
      traj 0, VestaFp.zero, PallasFp.zero)
    let simFn (bs : Vector BlindingSchedule (extraSteps + 1)) (stFn : Nat → Vector VestaFp arity) :=
      fun (a : Pallas.RelaxedR1CSInstance × Vesta.RelaxedR1CSInstance × Vesta.R1CSInstance ×
          Vector VestaFp arity × VestaFp × PallasFp) idx =>
        let b := bs.toArray.getD idx {}
        let (rU1_in, rU2_cur, secFwd) := prepareSimIVCStep pp a.1 a.2.1 a.2.2.1 idx b
        let zNext := stFn (idx + 1)
        let h1Out := ivcHashPrimary pp.digest.primary (idx + 1) (traj 0) zNext
          rU2_cur.toCycleInstance b.rNext1
        finishSimIVCStep pp rU1_in rU2_cur secFwd idx b zNext h1Out
    (List.range (extraSteps + 1)).foldl
      (simFn blinds' (hybridState traj (if useReal then t.val else t.val + 1))) initAcc =
    (let preAcc := (List.range t.val).foldl (simFn blinds (fun _ => traj 0)) initAcc
     let bt := blinds[t.val]'(Nat.lt_succ_of_lt t.isLt)
     let (rU1_in, rU2_cur, secFwd) := prepareSimIVCStep pp preAcc.1 preAcc.2.1 preAcc.2.2.1 t.val bt
     let h1Out := ivcHashPrimary pp.digest.primary (t.val + 1) (traj 0)
       (if useReal then traj (t.val + 1) else traj 0) rU2_cur.toCycleInstance rSalt
     let midAcc := finishSimIVCStep pp rU1_in rU2_cur secFwd t.val bt (traj 0) h1Out
     (List.range (extraSteps - t.val)).foldl
       (fun a offset => simFn blinds traj a (t.val + 1 + offset)) midAcc) := by
  intro blinds' initAcc simFn
  have hSplit := list_range_split (extraSteps + 1) t.val (Nat.lt_succ_of_lt t.isLt)
  have hLen : extraSteps + 1 - 1 - t.val = extraSteps - t.val := by omega
  rw [hLen] at hSplit
  rw [hSplit, List.foldl_append, List.foldl_append]
  have hPreEq :
      (List.range t.val).foldl
        (simFn blinds' (hybridState traj (if useReal then t.val else t.val + 1))) initAcc =
      (List.range t.val).foldl (simFn blinds (fun _ => traj 0)) initAcc := by
    refine list_foldl_congr_mem _ _ _ _ fun idx hidx a => ?_
    rw [List.mem_range] at hidx
    have hne : idx ≠ t.val := by omega
    have hget : blinds'.toArray.getD idx {} = blinds.toArray.getD idx {} := by
      dsimp only [blinds']
      rw [vector_set_toArray_getD blinds (Nat.lt_succ_of_lt t.isLt)]
      simp only [hne, ite_false]
    have hst : hybridState traj (if useReal then t.val else t.val + 1) (idx + 1) = traj 0 := by
      cases useReal <;> simp [hybridState, show idx + 1 ≤ t.val by omega, show idx + 1 ≤ t.val + 1 by omega]
    dsimp only [simFn]
    rw [hget, hst]
  rw [hPreEq]
  set preAcc := (List.range t.val).foldl (simFn blinds (fun _ => traj 0)) initAcc
  simp only [List.foldl_cons, List.foldl_nil]
  set bt := blinds[t.val]'(Nat.lt_succ_of_lt t.isLt)
  have hgetT : blinds'.toArray.getD t.val {} = { bt with rNext1 := rSalt } := by
    dsimp only [blinds', bt]
    rw [vector_set_toArray_getD blinds (Nat.lt_succ_of_lt t.isLt)]
    simp
  have hprepT :
      prepareSimIVCStep pp preAcc.1 preAcc.2.1 preAcc.2.2.1 t.val { bt with rNext1 := rSalt } =
      prepareSimIVCStep pp preAcc.1 preAcc.2.1 preAcc.2.2.1 t.val bt := by
    cases hz : (t.val == 0) <;> simp [prepareSimIVCStep, hz]
  have hstT :
      hybridState traj (if useReal then t.val else t.val + 1) (t.val + 1) =
        if useReal then traj (t.val + 1) else traj 0 := by
    cases useReal <;> simp [hybridState]
  have hremPos : ∃ m, extraSteps - t.val = m + 1 :=
    ⟨extraSteps - t.val - 1, by have := t.isLt; omega⟩
  rcases hremPos with ⟨m, hm⟩
  rw [hm]
  have hSufMem : ∀ (xs : List Nat) acc,
      (∀ o ∈ xs, t.val + 1 + o ≠ t.val ∧ t.val + 1 + o + 1 > t.val + 1) →
      (xs.map (fun o => t.val + 1 + o)).foldl
        (simFn blinds' (hybridState traj (if useReal then t.val else t.val + 1))) acc =
      xs.foldl (fun a offset => simFn blinds traj a (t.val + 1 + offset)) acc := by
    intro xs acc hxs
    rw [List.foldl_map]
    refine list_foldl_congr_mem _ _ _ _ fun x hx a => ?_
    have ⟨hne, _⟩ := hxs x hx
    have hget : blinds'.toArray.getD (t.val + 1 + x) {} =
        blinds.toArray.getD (t.val + 1 + x) {} := by
      dsimp only [blinds']
      rw [vector_set_toArray_getD blinds (Nat.lt_succ_of_lt t.isLt)]
      simp only [hne, ite_false]
    have hst : hybridState traj (if useReal then t.val else t.val + 1) (t.val + 1 + x + 1) =
        traj (t.val + 1 + x + 1) := by
      cases useReal <;> simp [hybridState, show ¬ (t.val + 1 + x + 1 ≤ t.val) by omega,
        show ¬ (t.val + 1 + x + 1 ≤ t.val + 1) by omega]
    dsimp only [simFn]
    rw [hget, hst]
  rw [list_range_succ_cons m, List.map_cons, List.foldl_cons, List.foldl_cons]
  set pRes := prepareSimIVCStep pp preAcc.1 preAcc.2.1 preAcc.2.2.1 t.val bt
  set h1Val := ivcHashPrimary pp.digest.primary (t.val + 1) (traj 0)
    (if useReal then traj (t.val + 1) else traj 0) pRes.2.1.toCycleInstance rSalt
  have hAccL :
      simFn blinds' (hybridState traj (if useReal then t.val else t.val + 1)) preAcc t.val =
      finishSimIVCStep pp pRes.1 pRes.2.1 pRes.2.2 t.val { bt with rNext1 := rSalt }
        (if useReal then traj (t.val + 1) else traj 0) h1Val := by
    dsimp only [simFn]
    rw [hgetT, hprepT, hstT]
  rw [hAccL]
  have hFst3 := finishSimIVCStep_fst3_congr pp pRes.1 pRes.2.1 pRes.2.2 t.val
    { bt with rNext1 := rSalt } bt (if useReal then traj (t.val + 1) else traj 0) (traj 0)
    h1Val rfl rfl rfl rfl
  have hFirst :
      simFn blinds' (hybridState traj (if useReal then t.val else t.val + 1))
        (finishSimIVCStep pp pRes.1 pRes.2.1 pRes.2.2 t.val { bt with rNext1 := rSalt }
          (if useReal then traj (t.val + 1) else traj 0) h1Val)
        (t.val + 1 + 0) =
      simFn blinds traj
        (finishSimIVCStep pp pRes.1 pRes.2.1 pRes.2.2 t.val bt (traj 0) h1Val)
        (t.val + 1 + 0) := by
    have hne : t.val + 1 + 0 ≠ t.val := by omega
    have hget0 : blinds'.toArray.getD (t.val + 1 + 0) {} = blinds.toArray.getD (t.val + 1 + 0) {} := by
      dsimp only [blinds']
      rw [vector_set_toArray_getD blinds (Nat.lt_succ_of_lt t.isLt)]
      simp only [hne, ite_false]
    have hst0 : hybridState traj (if useReal then t.val else t.val + 1) (t.val + 1 + 0 + 1) =
        traj (t.val + 1 + 0 + 1) := by
      cases useReal <;> simp [hybridState]
    dsimp only [simFn]
    rw [hget0, hst0, hFst3.1, hFst3.2.1, hFst3.2.2]
  rw [Nat.add_zero] at hFirst ⊢
  rw [hFirst]
  exact hSufMem ((List.range m).map (· + 1)) _ (fun o ho => by
    rw [List.mem_map] at ho
    rcases ho with ⟨k, -, rfl⟩
    omega)

/-- **Layer B — End-to-End 2-Stage Adaptive Cycle-Boundary Zero-Knowledge of `CompressedSNARK`
(`D19` Layer B, `D28`, `G2`, `G3`, `Finding 9`, `Finding 10`, `Finding 11`)**:
stated in the unified `NovaROSpec` model (`romProveCompressedSNARKFull`): for any
`[StepCircuit VestaFp C arity UserH]` / `LawfulStepCircuit step stepSpec`, `ValidNovaZKGenerators pp`,
**arbitrary** `extraSteps : Nat` (`N = extraSteps + 1`, `(extraSteps + 1) * 2^128 < min p q`), and
**any** 2-stage adaptive `NovaROSpec` distinguisher `(adv₁, adv₂)` with a **bit** output (`Q₁`
pre-challenge and `Q₂` post-challenge RO queries):
the distinguishing advantage (total-variation distance of the output bit) between the real
`CompressedSNARK` execution (`romProveCompressedSNARKFull`) on `(traj, advs)` and the
computable witness-and-intermediate-state-free simulator
`simCompressedIVC pp extraSteps (traj 0) (traj (extraSteps + 1)) cache₁` (which receives **ONLY**
`(pp, N, z_0, z_N)` and `cache₁` — **zero** step advices `advs` and **zero** intermediate states
$z_1, \dots, z_{N-1}$!) is bounded by `layerAROMZKBound pp Q₁ Q₂` plus the sum of the `extraSteps`
standalone salted-hash advantages `saltedPrimaryHashHidingAdvantage (layerBHashReduction ... t)`
(vanishing identically at `N = 1`).

The witness `(traj, advs)` chosen by `adv₁` is checked by a caller-supplied Boolean test
`isValidWitness`, which only has to be **sound** (`hValid`: acceptance implies the preconditions and
exact honest steps); both games output `false` when it rejects. The test is a parameter, rather than
a classical decision of the honest-step predicate, so that the reductions `layerBHashReduction`
that run it are as efficient as the test.

The salted-hash advantages are those of the concrete Poseidon `ivcHashPrimary` against bit-output
distinguishers; they are a computational assumption of this theorem, meaningful because the named
reductions are efficient whenever `adv₁`, `adv₂` and `isValidWitness` are. `saltedPrimaryHash_poseidonROM_bound` bounds the
analogous advantage by `(Q_{P,1} + Q_{P,2}) / Pasta.q` in a separate game where the hash is the
ideal oracle `PrimaryHashROSpec`. That bound motivates the assumption but is not composed with this
theorem: the real execution here runs the concrete hash inside the augmented circuit, so no
statement of the form `≤ (N - 1) * (Q_{P,1} + Q_{P,2}) / Pasta.q` follows for it. -/
theorem compressedSNARK_endToEnd_rom_zk {C : Type u} {arity : Nat} {UserH State : Type}
    [StepCircuit VestaFp C arity UserH] {step : C}
    {stepSpec : Spec VestaFp UserH (Vec arity) (Vec arity)}
    {pp : PublicParams arity UserH}
    (hComp : CompiledPublicParams step pp) (hStep : LawfulStepCircuit step stepSpec)
    (hGen : ValidNovaZKGenerators pp)
    {uPallas : BellaNova.Pallas.Affine} (hUP : Pallas.IPA.deriveU? = some uPallas)
    {uVesta : BellaNova.Vesta.Affine} (hUV : Vesta.IPA.deriveU? = some uVesta)
    (extraSteps : Nat)
    (hNoWrap : (extraSteps + 1) * 2 ^ nifsChallBits < min Pasta.p Pasta.q)
    (harity : arity < 2 ^ 32)
    (Q₁ Q₂ : Nat)
    (adv₁ : OracleComp (unifSpec + NovaROSpec)
      ((Nat → Vector VestaFp arity) × (Nat → UserH) × State))
    (adv₂ : CompressedSNARK arity → State → OracleComp (unifSpec + NovaROSpec) Bool)
    (hQ₁ : IsROQueryBound adv₁ Q₁)
    (hQ₂ : ∀ prf st, IsROQueryBound (adv₂ prf st) Q₂)
    (isValidWitness : (Nat → Vector VestaFp arity) → (Nat → UserH) → Bool)
    (hValid : ∀ traj advs, isValidWitness traj advs = true →
      (∀ j ≤ extraSteps, stepSpec.pre (traj j)) ∧
      (∀ j ≤ extraSteps, ExactHonestStep step (advs j) (traj j) (traj (j + 1)))) :
    let roImpl :=
      (QueryImpl.ofLift unifSpec (StateT NovaROSpec.QueryCache ProbComp)) +
        NovaROSpec.randomOracle
    let realGame : ProbComp Bool := do
      let ((traj, advs, st), cache₁) ← (simulateQ roImpl adv₁).run ∅
      if !isValidWitness traj advs then pure false
      else
        let blinds ← BlindingSchedule.uniformVec (extraSteps + 1)
        let rand ← CompressRandomness.uniform pp.shapePrimary pp.shapeSecondary
        match RecursiveSNARK.proveSteps pp (traj 0) advs
                (fun j => blinds.toArray.getD j {}) extraSteps with
        | .error _ => pure false
        | .ok recSnark =>
            (simulateQ roImpl do
              let prfRes ← liftM (romProveCompressedSNARKFull pp recSnark rand)
              match prfRes with
              | .ok prf => adv₂ prf st
              | .error _ => pure false).run' cache₁
    let simGame : ProbComp Bool := do
      let ((traj, advs, st), cache₁) ← (simulateQ roImpl adv₁).run ∅
      if !isValidWitness traj advs then pure false
      else
        let (prf, progCache) ← simCompressedIVC pp extraSteps (traj 0) (traj (extraSteps + 1)) cache₁
        (simulateQ roImpl (adv₂ prf st)).run' progCache
    discreteETVDist realGame simGame ≤
      layerAROMZKBound pp Q₁ Q₂ +
        ∑ t : Fin extraSteps,
          saltedPrimaryHashHidingAdvantage
            (layerBHashReduction pp extraSteps isValidWitness adv₁ adv₂ t) := by
  intro roImpl realGame simGame
  have ⟨hPed1, hPed2, _, _⟩ := validZK_pedersen hComp hGen
  let isValidTarget (recSnark : RecursiveSNARK arity) : Bool :=
    (Classical.propDecidable
      (RecursiveSNARK.verify pp recSnark recSnark.i recSnark.z0 = .ok recSnark.zi ∧
       recSnark.rU2.u.toNat + 2 ^ nifsChallBits < min Pasta.p Pasta.q)).decide
  let adv₁' : OracleComp (unifSpec + NovaROSpec)
      (RecursiveSNARK arity × Option ((Nat → Vector VestaFp arity) × State)) := do
    let (traj, advs, st) ← adv₁
    if !isValidWitness traj advs then
      pure (dummyRecSnark arity, none)
    else
      let blinds ← liftM (BlindingSchedule.uniformVec (extraSteps + 1))
      match RecursiveSNARK.proveSteps pp (traj 0) advs
              (fun j => blinds.toArray.getD j {}) extraSteps with
      | .error _ => pure (dummyRecSnark arity, none)
      | .ok recSnark => pure (recSnark, some (traj, st))
  let adv₂' (prf : CompressedSNARK arity)
      (st? : Option ((Nat → Vector VestaFp arity) × State)) :
      OracleComp (unifSpec + NovaROSpec) Bool :=
    match st? with
    | none => pure false
    | some (_, st) => adv₂ prf st
  have hQ₁' : IsROQueryBound adv₁' Q₁ := by
    rw [show Q₁ = Q₁ + 0 from rfl]
    dsimp only [adv₁']
    refine OracleComp.isQueryBoundP_bind hQ₁ ?_
    rintro ⟨traj, advs, _⟩ _
    by_cases hVw : isValidWitness traj advs = true
    · simp only [hVw, Bool.not_true]
      rw [show (0 : Nat) = 0 + 0 from rfl]
      refine OracleComp.isQueryBoundP_bind
        (OracleComp.isQueryBoundP_liftM_isRight (BlindingSchedule.uniformVec (extraSteps + 1)))
        fun blinds _ => ?_
      cases RecursiveSNARK.proveSteps pp (traj 0) advs
          (fun j => blinds.toArray.getD j {}) extraSteps <;>
        exact OracleComp.isQueryBoundP_pure _ _ 0
    · simp only [Bool.eq_false_iff.mpr hVw, Bool.not_false, ite_true]
      exact OracleComp.isQueryBoundP_pure _ _ 0
  have hQ₂' : ∀ prf st?, IsROQueryBound (adv₂' prf st?) Q₂ := by
    intro prf st?
    cases st? with
    | none => exact OracleComp.isQueryBoundP_pure _ false Q₂
    | some p => exact hQ₂ prf p.2
  have hLayerA :=
    compressedSNARK_layerA_rom_zk (α := Bool) hGen hUP hUV harity Q₁ Q₂ adv₁' adv₂' hQ₁' hQ₂'
  let layerAReal : ProbComp (Option Bool) := do
    let ((recSnark, st'), cache₁) ← (simulateQ roImpl adv₁').run ∅
    if !isValidTarget recSnark then pure none
    else
      let rand ← CompressRandomness.uniform pp.shapePrimary pp.shapeSecondary
      (simulateQ roImpl do
        let prfRes ← liftM (romProveCompressedSNARKFull pp recSnark rand)
        match prfRes with
        | .ok prf => some <$> adv₂' prf st'
        | .error _ => pure none).run' cache₁
  let layerASim : ProbComp (Option Bool) := do
    let ((recSnark, st'), cache₁) ← (simulateQ roImpl adv₁').run ∅
    if !isValidTarget recSnark then pure none
    else
      let (prf, progCache) ← simCompressedLayerA pp recSnark.i recSnark.z0 recSnark.zi
        recSnark.rU1 recSnark.rU2 recSnark.l_u2 recSnark.ri1 recSnark.ri2 cache₁
      some <$> (simulateQ roImpl (adv₂' prf st')).run' progCache
  let simWithRealHeaderGame : ProbComp Bool := do
    let ((traj, advs, st), cache₁) ← (simulateQ roImpl adv₁).run ∅
    if !isValidWitness traj advs then pure false
    else
      let blinds ← BlindingSchedule.uniformVec (extraSteps + 1)
      match RecursiveSNARK.proveSteps pp (traj 0) advs
              (fun j => blinds.toArray.getD j {}) extraSteps with
      | .error _ => pure false
      | .ok recSnark =>
          let (prf, progCache) ← simCompressedLayerA pp (extraSteps + 1) (traj 0) recSnark.zi
            recSnark.rU1 recSnark.rU2 recSnark.l_u2 recSnark.ri1 recSnark.ri2 cache₁
          (simulateQ roImpl (adv₂ prf st)).run' progCache
  have hAdv₁Run :
      (simulateQ roImpl adv₁').run ∅ = (do
        let ((traj, advs, st), cache₁) ← (simulateQ roImpl adv₁).run ∅
        if !isValidWitness traj advs then
          pure ((dummyRecSnark arity, none), cache₁)
        else
          let blinds ← BlindingSchedule.uniformVec (extraSteps + 1)
          match RecursiveSNARK.proveSteps pp (traj 0) advs
                  (fun j => blinds.toArray.getD j {}) extraSteps with
          | .error _ => pure ((dummyRecSnark arity, none), cache₁)
          | .ok recSnark => pure ((recSnark, some (traj, st)), cache₁)) := by
    dsimp only [adv₁']
    rw [simulateQ_bind, StateT.run_bind]
    refine bind_congr ?_
    rintro ⟨⟨traj, advs, st⟩, cache₁⟩
    by_cases hVw : isValidWitness traj advs = true
    · simp only [hVw, Bool.not_true, Bool.false_eq_true, ite_false, simulateQ_bind,
        StateT.run_bind]
      dsimp only [roImpl]
      rw [novaROImpl_liftM_run, bind_map_left]
      exact bind_congr fun blinds => by
        cases RecursiveSNARK.proveSteps pp (traj 0) advs
            (fun j => blinds.toArray.getD j {}) extraSteps <;> simp
    · simp [Bool.eq_false_iff.mpr hVw]
  have hDummyBad : isValidTarget (dummyRecSnark arity) = false := by
    dsimp only [isValidTarget]
    rw [@decide_eq_false_iff_not _ (Classical.propDecidable _)]
    intro ⟨hver, _⟩
    exact dummyRecSnark_verify_ne_ok pp _ hver
  have hProveOkTarget : ∀ traj advs (blinds : Vector BlindingSchedule (extraSteps + 1)),
      isValidWitness traj advs = true →
      ∃ recSnark,
        RecursiveSNARK.proveSteps pp (traj 0) advs (fun j => blinds.toArray.getD j {}) extraSteps =
          .ok recSnark ∧
        recSnark.zi = traj (extraSteps + 1) ∧
        IVCInvariant stepSpec pp (traj 0) (extraSteps + 1) recSnark ∧
        isValidTarget recSnark = true := by
    intro traj advs blinds hVw
    obtain ⟨hPre, hExact⟩ := hValid traj advs hVw
    obtain ⟨recSnark, hOk, hZi, hInv, hVer, _⟩ :=
      RecursiveSNARK.proveSteps_complete_exact hComp hStep hPed1 hPed2 traj advs
        (fun j => blinds.toArray.getD j {}) extraSteps hPre hExact hNoWrap
    refine ⟨recSnark, hOk, hZi, hInv, ?_⟩
    dsimp only [isValidTarget]
    rw [@decide_eq_true_iff _ (Classical.propDecidable _)]
    refine ⟨by rw [hInv.step_eq, hInv.z0_eq, hZi]; exact hVer, ?_⟩
    have hu := hInv.rU2_u_le
    simp only [Nat.add_sub_cancel] at hu
    have hmul : extraSteps * 2 ^ nifsChallBits + 2 ^ nifsChallBits =
        (extraSteps + 1) * 2 ^ nifsChallBits := by ring
    omega
  have hRealMapEq : ((·.getD false) <$> layerAReal) = realGame := by
    dsimp only [layerAReal, realGame]
    rw [hAdv₁Run, map_bind, bind_assoc]
    refine bind_congr ?_
    rintro ⟨⟨traj, advs, st⟩, cache₁⟩
    by_cases hVw : isValidWitness traj advs = true
    · simp only [hVw, Bool.not_true, Bool.false_eq_true, ite_false, bind_assoc]
      refine bind_congr fun blinds => ?_
      obtain ⟨recSnark, hOk, _, _, hTgt⟩ := hProveOkTarget traj advs blinds hVw
      rw [hOk]
      simp only [hTgt, Bool.not_true, Bool.false_eq_true, ite_false, pure_bind, map_bind]
      refine bind_congr fun rand => ?_
      rw [novaROImpl_run'_map]
      refine congrArg (fun x => (simulateQ roImpl x).run' cache₁) ?_
      simp only [map_bind]
      refine bind_congr (m := OracleComp (unifSpec + NovaROSpec)) fun prfRes => ?_
      cases prfRes with
      | error _ => simp
      | ok prf =>
          change (Option.getD · false) <$> (some <$> adv₂ prf st) = adv₂ prf st
          simp
    · simp [Bool.eq_false_iff.mpr hVw, hDummyBad]
  have hSimMapEq : ((·.getD false) <$> layerASim) = simWithRealHeaderGame := by
    dsimp only [layerASim, simWithRealHeaderGame]
    rw [hAdv₁Run, map_bind, bind_assoc]
    refine bind_congr ?_
    rintro ⟨⟨traj, advs, st⟩, cache₁⟩
    by_cases hVw : isValidWitness traj advs = true
    · simp only [hVw, Bool.not_true, Bool.false_eq_true, ite_false, bind_assoc]
      refine bind_congr fun blinds => ?_
      obtain ⟨recSnark, hOk, _, hInv, hTgt⟩ := hProveOkTarget traj advs blinds hVw
      rw [hOk]
      simp only [hTgt, Bool.not_true, Bool.false_eq_true, ite_false, hInv.step_eq, hInv.z0_eq,
        pure_bind, map_bind]
      refine bind_congr fun ⟨prf, progCache⟩ => ?_
      change (Option.getD · false) <$> (some <$> (simulateQ roImpl (adv₂ prf st)).run' progCache) = _
      simp only [Functor.map_map, Option.getD_some]
      exact id_map _
    · simp [Bool.eq_false_iff.mpr hVw, hDummyBad]
  have hLayerABound : discreteETVDist realGame simWithRealHeaderGame ≤ layerAROMZKBound pp Q₁ Q₂ := by
    rw [← hRealMapEq, ← hSimMapEq]
    exact le_trans (discreteETVDist_map_le layerAReal layerASim (·.getD false)) hLayerA
  let hybridGame (k : Nat) : ProbComp Bool := do
    let ((traj, advs, st), cache₁) ← (simulateQ roImpl adv₁).run ∅
    if !isValidWitness traj advs then pure false
    else
      let hdr ← simIVCHeaderWithStates pp extraSteps (traj 0) (hybridState traj k)
      let (prf, progCache) ← simCompressedLayerA pp (extraSteps + 1) (traj 0) hdr.zi
        hdr.rU1 hdr.rU2 hdr.l_u2 hdr.ri1 hdr.ri2 cache₁
      (simulateQ roImpl (adv₂ prf st)).run' progCache
  have hHyb0 : simWithRealHeaderGame =ᵈ hybridGame 0 := by
    dsimp only [simWithRealHeaderGame, hybridGame]
    refine EvalDistEq.bind_right _ fun ((traj, advs, st), cache₁) => ?_
    by_cases hVw : isValidWitness traj advs = true
    · simp only [hVw, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      obtain ⟨hPre, hExact⟩ := hValid traj advs hVw
      let cont : Option (PublicIVCHeader arity) → ProbComp Bool := fun
        | none => pure false
        | some hdr => do
            let (prf, progCache) ← simCompressedLayerA pp (extraSteps + 1) (traj 0) hdr.zi
              hdr.rU1 hdr.rU2 hdr.l_u2 hdr.ri1 hdr.ri2 cache₁
            (simulateQ roImpl (adv₂ prf st)).run' progCache
      have hDropNifs :
          (do
            let blinds ← BlindingSchedule.uniformVec (extraSteps + 1)
            match RecursiveSNARK.proveSteps pp (traj 0) advs
                    (fun j => blinds.toArray.getD j {}) extraSteps with
            | .error _ => pure false
            | .ok recSnark =>
                let (prf, progCache) ← simCompressedLayerA pp (extraSteps + 1) (traj 0) recSnark.zi
                  recSnark.rU1 recSnark.rU2 recSnark.l_u2 recSnark.ri1 recSnark.ri2 cache₁
                (simulateQ roImpl (adv₂ prf st)).run' progCache) =ᵈ
          (do
            let hdr? ← (do
              let blinds ← BlindingSchedule.uniformVec (extraSteps + 1)
              let rTnifsU2 ← $ᵗ PallasFp
              let res : Except String (PublicIVCHeader arity) := do
                let recSnark ← RecursiveSNARK.proveSteps pp (traj 0) advs
                  (fun j => blinds.toArray.getD j {}) extraSteps
                let (nifsU2, _, _) ← Vesta.NIFS.proveChecked pp.digest.primary pp.shapeSecondary
                  pp.ckSecondary recSnark.rU2 recSnark.rW2 recSnark.l_u2 recSnark.l_w2 rTnifsU2
                pure (PublicIVCHeader.mk recSnark.rU1 recSnark.rU2 recSnark.l_u2 nifsU2
                      recSnark.zi recSnark.ri1 recSnark.ri2)
              pure res.toOption)
            cont hdr?) := by
        have hAssoc :
            (do
              let hdr? ← (do
                let blinds ← BlindingSchedule.uniformVec (extraSteps + 1)
                let rTnifsU2 ← $ᵗ PallasFp
                let res : Except String (PublicIVCHeader arity) := do
                  let recSnark ← RecursiveSNARK.proveSteps pp (traj 0) advs
                    (fun j => blinds.toArray.getD j {}) extraSteps
                  let (nifsU2, _, _) ← Vesta.NIFS.proveChecked pp.digest.primary pp.shapeSecondary
                    pp.ckSecondary recSnark.rU2 recSnark.rW2 recSnark.l_u2 recSnark.l_w2 rTnifsU2
                  pure (PublicIVCHeader.mk recSnark.rU1 recSnark.rU2 recSnark.l_u2 nifsU2
                        recSnark.zi recSnark.ri1 recSnark.ri2)
                pure res.toOption)
              cont hdr?) =
            (do
              let blinds ← BlindingSchedule.uniformVec (extraSteps + 1)
              let rTnifsU2 ← $ᵗ PallasFp
              cont ((do
                let recSnark ← RecursiveSNARK.proveSteps pp (traj 0) advs
                  (fun j => blinds.toArray.getD j {}) extraSteps
                let (nifsU2, _, _) ← Vesta.NIFS.proveChecked pp.digest.primary pp.shapeSecondary
                  pp.ckSecondary recSnark.rU2 recSnark.rW2 recSnark.l_u2 recSnark.l_w2 rTnifsU2
                pure (PublicIVCHeader.mk recSnark.rU1 recSnark.rU2 recSnark.l_u2 nifsU2
                      recSnark.zi recSnark.ri1 recSnark.ri2) : Except String (PublicIVCHeader arity)).toOption)) := by
          simp only [bind_assoc, pure_bind]
        rw [hAssoc]
        refine EvalDistEq.bind_right _ fun blinds => ?_
        obtain ⟨recSnark, hOk, _, hInv, _⟩ := hProveOkTarget traj advs blinds hVw
        rw [hOk]
        refine (EvalDistEq.bind_const ($ᵗ PallasFp) _).symm.trans ?_
        refine EvalDistEq.bind_right _ fun rTnifsU2 => ?_
        have hnifs := ivcInvariant_nifsU2_proveChecked_ok hComp hPed2 hInv rTnifsU2
        simp only [except_ok_bind, hnifs, Except.toOption]
        dsimp only [cont]
        simp only [StateT.run'_eq]
        exact EvalDistEq.refl _
      have hHiding := (ivcHeader_witness_perfectlyHiding hComp hStep hGen traj advs extraSteps
        hPre hExact hNoWrap).1
      have hHyb0State :
          simIVCHeaderWithStates pp extraSteps (traj 0) traj =
          simIVCHeaderWithStates pp extraSteps (traj 0) (hybridState traj 0) :=
        simIVCHeaderWithStates_congr pp extraSteps (traj 0) _ _ fun idx _ => by simp [hybridState]
      refine (hDropNifs.trans (EvalDistEq.bind_left hHiding cont)).trans ?_
      simp only [map_eq_bind_pure_comp, bind_assoc, cont, hHyb0State]
      exact EvalDistEq.refl _
    · simp [Bool.eq_false_iff.mpr hVw]
  have hHybRed : ∀ (t : Fin extraSteps) (useReal : Bool),
      hybridGame (if useReal then t.val else t.val + 1) =ᵈ
        saltedPrimaryHashGame useReal (layerBHashReduction pp extraSteps isValidWitness adv₁ adv₂ t) := by
    intro t useReal
    dsimp only [hybridGame, saltedPrimaryHashGame, layerBHashReduction]
    simp only [bind_assoc]
    refine EvalDistEq.bind_right _ ?_
    rintro ⟨⟨traj, advs, st⟩, cache₁⟩
    by_cases hVw : isValidWitness traj advs = true
    · simp only [hVw, Bool.not_true, Bool.false_eq_true, ite_false, bind_assoc, pure_bind]
      have hDropTop :
          (do
            let hdr ← simIVCHeaderWithStates pp extraSteps (traj 0)
              (hybridState traj (if useReal then t.val else t.val + 1))
            let (prf, progCache) ← simCompressedLayerA pp (extraSteps + 1) (traj 0) hdr.zi
              hdr.rU1 hdr.rU2 hdr.l_u2 hdr.ri1 hdr.ri2 cache₁
            (simulateQ roImpl (adv₂ prf st)).run' progCache) =ᵈ
          (do
            let blinds ← BlindingSchedule.uniformVec (extraSteps + 1)
            let (rU1F, rU2F, lu2F, zF, ri1F, ri2F) :=
              (List.range (extraSteps + 1)).foldl
                (fun (rU1, rU2, l_u2, _, _, _) idx =>
                  let b := blinds.toArray.getD idx {}
                  let (rU1_in, rU2_cur, secFwd) := prepareSimIVCStep pp rU1 rU2 l_u2 idx b
                  let zNext := hybridState traj (if useReal then t.val else t.val + 1) (idx + 1)
                  let h1Out := ivcHashPrimary pp.digest.primary (idx + 1) (traj 0) zNext
                    rU2_cur.toCycleInstance b.rNext1
                  finishSimIVCStep pp rU1_in rU2_cur secFwd idx b zNext h1Out)
                (Pallas.RelaxedR1CSInstance.default 2, Vesta.RelaxedR1CSInstance.default 2,
                  Vesta.R1CSInstance.ofCycleInstance (defaultCycleR1CSInstance 2 4),
                  traj 0, VestaFp.zero, PallasFp.zero)
            let (prf, progCache) ← simCompressedLayerA pp (extraSteps + 1) (traj 0) zF
              rU1F rU2F lu2F ri1F ri2F cache₁
            (simulateQ roImpl (adv₂ prf st)).run' progCache) := by
        dsimp only [simIVCHeaderWithStates]
        simp only [bind_assoc, pure_bind]
        refine EvalDistEq.bind_right _ fun blinds => ?_
        exact EvalDistEq.bind_const ($ᵗ PallasFp) _
      refine hDropTop.trans ?_
      have hRep := uniformVec_replace_rNext1 (extraSteps + 1) t.val (Nat.lt_succ_of_lt t.isLt)
      refine (EvalDistEq.bind_left hRep _).symm.trans ?_
      simp only [bind_assoc, pure_bind]
      refine EvalDistEq.bind_right _ fun blinds => ?_
      refine EvalDistEq.bind_right _ fun rSalt => ?_
      have hFold := hybridStep_foldl_eq pp extraSteps traj t useReal blinds rSalt
      dsimp only at hFold
      rw [hFold]
    · simp only [Bool.eq_false_iff.mpr hVw, Bool.not_false, ite_true]
      exact (EvalDistEq.bind_const ($ᵗ VestaFp) _).symm
  have hHybDist : ∀ t : Fin extraSteps,
      discreteETVDist (hybridGame t.val) (hybridGame (t.val + 1)) =
        saltedPrimaryHashHidingAdvantage
          (layerBHashReduction pp extraSteps isValidWitness adv₁ adv₂ t) := fun t => by
    dsimp only [saltedPrimaryHashHidingAdvantage]
    exact discreteETVDist_congr_evalDistEq (hHybRed t true) (hHybRed t false)
  have hTriHyb : ∀ k ≤ extraSteps,
      discreteETVDist (hybridGame 0) (hybridGame k) ≤
        ∑ t : Fin extraSteps, if t.val < k then
          saltedPrimaryHashHidingAdvantage
            (layerBHashReduction pp extraSteps isValidWitness adv₁ adv₂ t) else 0 := by
    intro k hk
    induction k with
    | zero =>
        simp [discreteETVDist, measureETVDist_self]
    | succ k ih =>
        have hkLt : k < extraSteps := hk
        let tk : Fin extraSteps := ⟨k, hkLt⟩
        have hStepK := hHybDist tk
        have hTri := discreteETVDist_triangle (hybridGame 0) (hybridGame k) (hybridGame (k + 1))
        have hSum :
            (∑ t : Fin extraSteps, if t.val < k + 1 then
              saltedPrimaryHashHidingAdvantage
                (layerBHashReduction pp extraSteps isValidWitness adv₁ adv₂ t) else 0) =
            (∑ t : Fin extraSteps, if t.val < k then
              saltedPrimaryHashHidingAdvantage
                (layerBHashReduction pp extraSteps isValidWitness adv₁ adv₂ t) else 0) +
              saltedPrimaryHashHidingAdvantage
                (layerBHashReduction pp extraSteps isValidWitness adv₁ adv₂ tk) := by
          have hSplitFin : ∀ t : Fin extraSteps,
              (if t.val < k + 1 then
                saltedPrimaryHashHidingAdvantage
                  (layerBHashReduction pp extraSteps isValidWitness adv₁ adv₂ t) else 0) =
              (if t.val < k then
                saltedPrimaryHashHidingAdvantage
                  (layerBHashReduction pp extraSteps isValidWitness adv₁ adv₂ t) else 0) +
              (if t = tk then
                saltedPrimaryHashHidingAdvantage
                  (layerBHashReduction pp extraSteps isValidWitness adv₁ adv₂ t) else 0) := by
            intro t
            by_cases htk : t = tk
            · subst htk; simp [tk]
            · have hne : t.val ≠ k := fun h => htk (Fin.ext h)
              have hiff : t.val < k + 1 ↔ t.val < k := by omega
              simp [htk, hiff]
          simp_rw [hSplitFin, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ,
            ite_true]
        rw [hSum]
        exact le_trans hTri (add_le_add (ih (Nat.le_of_lt hkLt)) hStepK.le)
  have hHybSum :
      discreteETVDist (hybridGame 0) (hybridGame extraSteps) ≤
        ∑ t : Fin extraSteps,
          saltedPrimaryHashHidingAdvantage
            (layerBHashReduction pp extraSteps isValidWitness adv₁ adv₂ t) := by
    have h := hTriHyb extraSteps le_rfl
    simpa [Fin.isLt] using h
  have hSimEq : hybridGame extraSteps = simGame := by
    dsimp only [hybridGame, simGame]
    refine bind_congr ?_
    rintro ⟨⟨traj, advs, st⟩, cache₁⟩
    by_cases hVw : isValidWitness traj advs = true
    · simp only [hVw, Bool.not_true, Bool.false_eq_true, ite_false]
      have hHdrEq :
          simIVCHeaderWithStates pp extraSteps (traj 0) (hybridState traj extraSteps) =
          simIVCHeader pp extraSteps (traj 0) (traj (extraSteps + 1)) := by
        dsimp only [simIVCHeader]
        refine simIVCHeaderWithStates_congr pp extraSteps (traj 0) _ _ fun idx hidx => ?_
        by_cases he : idx = extraSteps
        · subst he; simp [hybridState]
        · have hbeq : (idx + 1 == extraSteps + 1) = false := beq_false_of_ne (by omega)
          simp [hybridState, show idx + 1 ≤ extraSteps by omega, hbeq]
      dsimp only [simCompressedIVC]
      rw [hHdrEq]
      simp only [bind_assoc]
    · simp [Bool.eq_false_iff.mpr hVw]
  calc discreteETVDist realGame simGame
      ≤ discreteETVDist realGame simWithRealHeaderGame +
          discreteETVDist simWithRealHeaderGame simGame :=
        discreteETVDist_triangle realGame simWithRealHeaderGame simGame
    _ ≤ layerAROMZKBound pp Q₁ Q₂ +
          (discreteETVDist simWithRealHeaderGame (hybridGame 0) +
           discreteETVDist (hybridGame 0) simGame) :=
        add_le_add hLayerABound (discreteETVDist_triangle _ _ _)
    _ = layerAROMZKBound pp Q₁ Q₂ + discreteETVDist (hybridGame 0) (hybridGame extraSteps) := by
        rw [discreteETVDist_eq_zero_of_evalDistEq hHyb0, zero_add, hSimEq]
    _ ≤ layerAROMZKBound pp Q₁ Q₂ +
          ∑ t : Fin extraSteps,
            saltedPrimaryHashHidingAdvantage
              (layerBHashReduction pp extraSteps isValidWitness adv₁ adv₂ t) :=
        add_le_add le_rfl hHybSum

end BellaNova.Nova.Protocol

end
