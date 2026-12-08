module

public import BellaNovaProofs.Nova.Protocol.Defs
public import BellaNovaProofs.Nova.Protocol.PedersenSecurity
public import BellaNovaProofs.Nova.Protocol.TranscriptROM
public import BellaNovaProofs.Nova.Protocol.Completeness
public import BellaNovaProofs.Nova.Protocol.ROMSoundness
public import BellaNovaProofs.Nova.Protocol.ROMZK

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
  sorry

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
  sorry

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
  sorry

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
  sorry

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
  sorry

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
  sorry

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
  sorry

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
  sorry

end BellaNova.Nova.Protocol

end
