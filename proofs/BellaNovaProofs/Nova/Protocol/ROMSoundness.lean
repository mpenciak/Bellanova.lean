module

public import BellaNovaProofs.Nova.Protocol.Defs
public import BellaNovaProofs.Nova.Protocol.TranscriptROM
public import BellaNovaProofs.Nova.Protocol.SpartanSecurity

/-!
# Group-Blind Black-Box ROM Rewinding & Adaptive Sub-Protocol ROM Soundness (`I3b`)

Wave `I3b` specification and proofs: the coupled group-blind ROM rewinding harness
(`evalSeededRerunSpec`, `runROMExtractionExperiment`), reference-run marginal equivalence,
uniform-basis `DiscreteLogRelation` → `DiffieHellman.dlogExperiment` reduction (proved), and the
8 adaptive ROM knowledge-soundness theorems for `Pallas`/`Vesta` `NIFS`, `RelaxedNIFS`, `IPA`,
and `Spartan`.
-/

@[expose] public section

namespace BellaNova.Nova.Protocol

open BellaNova BellaNova.Nova OracleComp OracleSpec
open scoped ENNReal


/-- `Q`-query Poseidon-ROM knowledge error for single-step `NIFS` (including `2 / cardBase`
modulo-`2^128` truncation bias from a uniform base-field sponge output). -/
noncomputable def nifsROMError (cardBase Q : Nat) : ℝ≥0∞ :=
  (Q + 1 : ℝ≥0∞) * (nifsInteractiveError + 2 / (cardBase : ℝ≥0∞))

/-- `Q`-query `Sha256ROSpec` knowledge error for `RelaxedNIFS`. -/
noncomputable def rnifsROMError (cardF Q : Nat) : ℝ≥0∞ :=
  (Q + 1 : ℝ≥0∞) * rnifsInteractiveError cardF +
    (Q + 2 : ℝ≥0∞) * squeezeTailBound +
    sha256BirthdayBound (Q + 2 * (1 + transcriptSqueezeMaxAttempts))

/-- `Q`-query `Sha256ROSpec` knowledge error for `IPACore` (`k` halving rounds). -/
noncomputable def ipaROMError (cardF k Q : Nat) : ℝ≥0∞ :=
  (Q + 1 : ℝ≥0∞) * ipaInteractiveError cardF k +
    (Q + k + 3 : ℝ≥0∞) * squeezeTailBound +
    sha256BirthdayBound (Q + (k + 3) * (1 + transcriptSqueezeMaxAttempts))

/-- `Q`-query `Sha256ROSpec` knowledge error for `RelaxedR1CSSNARK` (`Spartan + IPA`). -/
noncomputable def spartanROMError (cardF : Nat) {Scalar : Type}
    (shape : R1CSShape Scalar) (Q : Nat) : ℝ≥0∞ :=
  let rSq := shape.numRoundsX + shape.numRoundsX + 1 + shape.numRoundsY + 1 +
    shape.numRoundsK + 1 + (1 + shape.numRoundsK + 1)
  (Q + 1 : ℝ≥0∞) * spartanInteractiveError cardF shape +
    (Q + rSq + 1 : ℝ≥0∞) * squeezeTailBound +
    sha256BirthdayBound (Q + (rSq + 1) * (1 + transcriptSqueezeMaxAttempts))

/-! ### 3.3 Group-Blind Black-Box ROM Rewinding Interface & Adaptive Sub-Protocol ROM Soundness (`I3`)

**Status of the constants in this section (`Q1`).** The Fiat–Shamir error terms
(`nifsROMError`, `rnifsROMError`, `ipaROMError`, `spartanROMError`, `compressedSNARKTheorem4ROMError`,
all of the form `(Q + 1) · κ_interactive + collision terms`) and the expected-call budgets
(`6`, `5`, `18` and `162` times `(Q + 1)` times the tree size) are the targets suggested by the
Attema–Fehr–Klooß analysis of multi-round Fiat–Shamir. They have not been derived for the
index-based rerun harness below (`evalSeededRerunSpec` / `runROMExtractionExperiment`), whose
rewinder replays answers by birth index and shares a frozen coin cache. Proving the theorems of
this section (`I3`) may change these constants; nothing downstream depends on their exact values,
only on their appearing in `compressedSNARKTheorem4ROMError` and `endToEndKnowledgeError`. -/

/-- Indexed private-coin specification `(n, callIdx) ↦ Fin (n + 1)` used to lazily freeze one
shared private randomness tape across all reruns of a ROM prover without enumerating `unifSpec`
indices up front. -/
abbrev IndexedUnifSpec : OracleSpec (Nat × Nat) :=
  fun p => Fin (p.1 + 1)

/-- Group-blind rerun view returned to a `GroupBlindROMRewinder`:
`Option (Proj × List Nat) × List Ans`, consisting of the group-erased scalar projection `Proj`
and pure `Nat` birth indices `forkSlots : List Nat` of the verifier's challenge queries (or `none`
on rejection), paired with the realized random-oracle answer list `List Ans` (containing **only**
digests / field scalars and **zero** group elements or commitment keys). -/
abbrev RerunView (Ans Proj : Type) : Type :=
  Option (Proj × List Nat) × List Ans

/-- Oracle specification for group-blind seeded reruns: a rewinder supplies a prefix/override list
of random-oracle answers `List Ans` and receives `RerunView Ans Proj`. -/
abbrev SeededRerunSpec (Ans Proj : Type) : OracleSpec (List Ans) :=
  List Ans →ₒ RerunView Ans Proj

/-- A group-blind black-box ROM rewinder: given the initial accepting run's group-erased view
`(proj₀, slots₀, ans₀) : Proj × List Nat × List Ans`, interacts **exclusively** with `unifSpec`
and `SeededRerunSpec Ans Proj` (never receiving commitment keys `ck`, curve points `G`, or raw
oracle query keys containing curve coordinates!), returning `Option Out`. Every execution of the
underlying prover/verifier (the initial reference run plus every `SeededRerunSpec` query) is
counted in `Nat` for `Rewinding.expectedCalls`. -/
abbrev GroupBlindROMRewinder (Ans Proj Out : Type) : Type :=
  (Proj × List Nat × List Ans) → OracleComp (unifSpec + SeededRerunSpec Ans Proj) (Option Out)

/-- Product answer bundle for heterogeneous `NovaROSpec` seeded reruns (`SampleableType` synthesizes
automatically on `Digest32 × PallasFp × VestaFp` with exact uniform marginals on all 3 branches). -/
abbrev NovaROAns : Type :=
  Digest32 × PallasFp × VestaFp

/-- Project a `NovaROAns` override entry onto the appropriate `NovaROSpec` oracle range. -/
def projNovaROAns :
    (q : ByteArray ⊕ (CycleNovaNIFSInput 2 4 PallasFp ⊕ CycleNovaNIFSInput 2 4 VestaFp)) →
    NovaROAns → NovaROSpec.Range q
  | .inl _, (d, _, _) => d
  | .inr (.inl _), (_, fp, _) => fp
  | .inr (.inr _), (_, _, fq) => fq

/-- Each component of a uniform `NovaROAns` is uniform on the corresponding `NovaROSpec` range, so
seeded reruns that draw `NovaROAns` answers simulate the lazy random oracle exactly
(hypothesis of `runROMExtractionExperiment_reference_marginal`). -/
theorem projNovaROAns_uniform
    (q : ByteArray ⊕ (CycleNovaNIFSInput 2 4 PallasFp ⊕ CycleNovaNIFSInput 2 4 VestaFp)) :
    (projNovaROAns q <$> ($ᵗ NovaROAns)) =ᵈ ($ᵗ (NovaROSpec.Range q)) := by
  sorry

/-- Run a verifier `OracleComp roSpec β` inside `OracleComp (unifSpec + roSpec)` while recording
the exact chronological list of `roSpec` query keys `List ι` issued by the verifier (mapped by
`evalSeededRerunSpec` to pure `Nat` birth indices `List Nat` before reaching `rewinder`). -/
def withVerifierForkQueries {ι β : Type} {roSpec : OracleSpec ι}
    (ver : OracleComp roSpec β) :
    OracleComp (unifSpec + roSpec) (β × List ι) :=
  let logger : QueryImpl roSpec (StateT (Array ι) (OracleComp (unifSpec + roSpec))) :=
    ⟨fun q => do
      modify (·.push q)
      StateT.lift (liftM (roSpec.query q))⟩
  Prod.map id Array.toList <$> (simulateQ logger ver).run #[]

/-- Execute one run of `progFull : OracleComp (unifSpec + roSpec) (Option (Full × Proj × List ι))`
against a lazily frozen private randomness cache `IndexedUnifSpec.QueryCache` and an override list
`ansSeed : List Ans` (serving `projAns q ansSeed[idx]` for `idx < ansSeed.length` and fresh
`projAns q <$> ($ᵗ Ans)` for `idx ≥ ansSeed.length`), returning
`(Option (Full × Proj × List Nat) × List Ans)` where `List Nat` maps each verifier query key in
`List ι` to its 0-based sequential miss birth index and `List Ans` records all realized `Ans` draws. -/
def evalSeededRerunSpec {ι Ans Full Proj : Type} [DecidableEq ι] [SampleableType Ans]
    {roSpec : OracleSpec ι}
    (projAns : (i : ι) → Ans → roSpec.Range i)
    (progFull : OracleComp (unifSpec + roSpec) (Option (Full × Proj × List ι)))
    (ansSeed : List Ans) :
    StateT IndexedUnifSpec.QueryCache ProbComp
      (Option (Full × Proj × List Nat) × List Ans) := do
  let coinCache ← get
  let stepUnif : QueryImpl unifSpec
      (StateT (IndexedUnifSpec.QueryCache × (Nat → Nat))
        (StateT (roSpec.QueryCache × (ι → Option Nat) × Array Ans) ProbComp)) :=
    ⟨fun n => do
      let (cc, ctr) ← get
      let k := ctr n
      let ctr' := Function.update ctr n (k + 1)
      match cc (n, k) with
      | some u =>
          set (cc, ctr')
          pure u
      | none =>
          let u ← StateT.lift (StateT.lift ($[0..n]))
          set (cc.cacheQuery (n, k) u, ctr')
          pure u⟩
  let stepRO : QueryImpl roSpec
      (StateT (roSpec.QueryCache × (ι → Option Nat) × Array Ans) ProbComp) :=
    ⟨fun q => do
      let (cache, births, realized) ← get
      match cache q with
      | some v => pure v
      | none =>
          let idx := realized.size
          let a ← match ansSeed[idx]? with
            | some aSeed => pure aSeed
            | none => StateT.lift ($ᵗ Ans)
          let v := projAns q a
          set (cache.cacheQuery q v, Function.update births q (some idx), realized.push a)
          pure v⟩
  let liftRO : QueryImpl roSpec
      (StateT (IndexedUnifSpec.QueryCache × (Nat → Nat))
        (StateT (roSpec.QueryCache × (ι → Option Nat) × Array Ans) ProbComp)) :=
    ⟨fun q => StateT.lift (stepRO q)⟩
  let ((out, (coinCache', _)), (_, births', realized')) ←
    StateT.lift (((simulateQ (stepUnif + liftRO) progFull).run (coinCache, fun _ => 0)).run
      (∅, fun _ => none, #[]))
  set coinCache'
  let mapped := out.map fun (full, proj, forkQs) =>
    (full, proj, forkQs.filterMap births')
  pure (mapped, realized'.toList)

/-- **Coupled Group-Blind ROM Extraction Experiment (`Finding 2`, `S4`, `I3`)**:
1. Executes **one designated reference run** (`ansSeed = []`, fresh `coinCache = ∅`). When
   `projAns q` maps a uniform `Ans` to a uniform element of `roSpec.Range q` for every `q`, its
   `Full` marginal is identically distributed (`=ᵈ`) to a run against
   `(QueryImpl.ofLift unifSpec + roSpec.randomOracle)`
   (`runROMExtractionExperiment_reference_marginal`); without that hypothesis the reference run is
   a run against a differently distributed oracle;
2. If the reference run rejects (`none`), halts immediately returning `((none, none), 1)`;
3. If the reference run accepts with `(full₀, proj₀, slots₀)` and realized answers `ans₀`, invokes
   group-blind `rewinder (proj₀, slots₀, ans₀)` with `coinCache` frozen across all reruns, returning
   `((some full₀, out?), 1 + extraCalls)` so extracted witnesses are coupled directly to `full₀`! -/
def runROMExtractionExperiment {ι Ans Full Proj Out : Type} [DecidableEq ι] [SampleableType Ans]
    {roSpec : OracleSpec ι}
    (projAns : (i : ι) → Ans → roSpec.Range i)
    (progFull : OracleComp (unifSpec + roSpec) (Option (Full × Proj × List ι)))
    (rewinder : GroupBlindROMRewinder Ans Proj Out) :
    ProbComp ((Option Full × Option Out) × Nat) := do
  let ((initOpt, ans0), cc0) ← (evalSeededRerunSpec projAns progFull []).run ∅
  match initOpt with
  | none => pure ((none, none), 1)
  | some (full0, proj0, slots0) =>
      let liftCoins : QueryImpl unifSpec
          (StateT IndexedUnifSpec.QueryCache (StateT Nat ProbComp)) :=
        ⟨fun n => StateT.lift (StateT.lift ($[0..n]))⟩
      let runHandler : QueryImpl (SeededRerunSpec Ans Proj)
          (StateT IndexedUnifSpec.QueryCache (StateT Nat ProbComp)) :=
        ⟨fun ansSeed => do
          StateT.lift (modify (· + 1))
          let cc ← get
          let ((optTriple, ansList), cc') ←
            StateT.lift (StateT.lift ((evalSeededRerunSpec projAns progFull ansSeed).run cc))
          set cc'
          let viewProj := optTriple.map fun (_, proj, slots) => (proj, slots)
          pure (viewProj, ansList)⟩
      let ((out?, _), extraCalls) ←
        (((simulateQ (liftCoins + runHandler) (rewinder (proj0, slots0, ans0))).run cc0).run 0)
      pure ((some full0, out?), 1 + extraCalls)

/-- **Reference-run marginal of `runROMExtractionExperiment`**: if every `projAns q` pushes the
uniform distribution on `Ans` forward to the uniform distribution on `roSpec.Range q`, then the
reference run's accept/reject outcome and `Full` output are distributed exactly as in a run of
`progFull` against the lazy random oracle. This is the bridge between "probability in the
extraction experiment" and "probability that the real verifier accepts". -/
theorem runROMExtractionExperiment_reference_marginal
    {ι Ans Full Proj Out : Type} [DecidableEq ι] [SampleableType Ans]
    {roSpec : OracleSpec ι} [∀ i, SampleableType (roSpec.Range i)]
    (projAns : (i : ι) → Ans → roSpec.Range i)
    (_hproj : ∀ i, (projAns i <$> ($ᵗ Ans)) =ᵈ ($ᵗ (roSpec.Range i)))
    (progFull : OracleComp (unifSpec + roSpec) (Option (Full × Proj × List ι)))
    (rewinder : GroupBlindROMRewinder Ans Proj Out) :
    ((fun r => r.1.1) <$> runROMExtractionExperiment projAns progFull rewinder) =ᵈ
      ((fun x => x.map (·.1)) <$>
        (simulateQ
          ((QueryImpl.ofLift unifSpec (StateT roSpec.QueryCache ProbComp)) +
            roSpec.randomOracle) progFull).run' ∅) := by
  sorry

/-- Construct an explicit black-box `DiscreteLogRelation.Adversary` (and hence a
`DiffieHellman.DLogAdversary` via `DiscreteLogRelation.plainReduction`) from any
`runROMExtractionExperiment` via a group-free coefficient selector `toCoeffs?`. -/
def dlrAdversaryOfROMExperiment {ι Ans Full Proj Out ιBasis F G : Type}
    [DecidableEq ι] [SampleableType Ans] [Zero F]
    {roSpec : OracleSpec ι}
    (projAns : (i : ι) → Ans → roSpec.Range i)
    (mkProgFull : (ιBasis → G) → OracleComp (unifSpec + roSpec) (Option (Full × Proj × List ι)))
    (rewinder : GroupBlindROMRewinder Ans Proj Out)
    (toCoeffs? : Out → Option (ιBasis → F)) :
    DiscreteLogRelation.Adversary F G ιBasis unifSpec :=
  fun basis => do
    let ((_, out?), _) ← runROMExtractionExperiment projAns (mkProgFull basis) rewinder
    match out? >>= toCoeffs? with
    | some coeffs => pure coeffs
    | none => pure 0

/-- **Uniform-Basis Relation Hits of a ROM Extraction Experiment Reduce to `dlogExperiment`
(`I2a`, `D20`)**: sample the basis as `fun i => x i • g` for uniform `x` (the distribution of
`DiscreteLogRelation.experiment`, and of a group-valued generator oracle by
`rom_generator_setup_evalDistEq`), run the extraction experiment of the basis-indexed program
`mkProgFull basis` with a fixed `rewinder`, and call the run a hit when `toCoeffs?` selects a
non-trivial relation on that basis. The hit probability is at most the `DiffieHellman.dlogExperiment`
success of the explicit solver
`DiscreteLogRelation.plainReduction (dlrAdversaryOfROMExperiment projAns mkProgFull rewinder toCoeffs?)`
plus `1 / |F|`.

The basis must be sampled inside the experiment: for a fixed basis (such as the `"ck"`-derived
generators of a concrete `PublicParams`) the hit probability is not bounded by any discrete-log
experiment without modelling the generator derivation as a random oracle. -/
theorem romExtraction_dlrHit_le_dlogExperiment
    {ι Ans Full Proj Out ιBasis F G : Type} [DecidableEq ι] [SampleableType Ans]
    [FinEnum ιBasis] [Field F] [Fintype F] [DecidableEq F] [SampleableType F]
    [AddCommGroup G] [Module F G] [DecidableEq G]
    {roSpec : OracleSpec ι}
    (projAns : (i : ι) → Ans → roSpec.Range i)
    (mkProgFull : (ιBasis → G) → OracleComp (unifSpec + roSpec) (Option (Full × Proj × List ι)))
    (rewinder : GroupBlindROMRewinder Ans Proj Out)
    (toCoeffs? : Out → Option (ιBasis → F))
    (g : G) (hg : g ≠ 0) :
    Pr{let hit ← do
         let x ← $ᵗ (ιBasis → F)
         let ((_, out?), _) ←
           runROMExtractionExperiment projAns (mkProgFull (fun i => x i • g)) rewinder
         pure (match out? >>= toCoeffs? with
           | some coeffs => decide (coeffs ≠ 0 ∧ ∑ i, coeffs i • (x i • g) = 0)
           | none => false)}[hit = true] ≤
      Pr{let b ← DiffieHellman.dlogExperiment g
          (DiscreteLogRelation.plainReduction
            (dlrAdversaryOfROMExperiment projAns mkProgFull rewinder toCoeffs?))}[b = true] +
        1 / (Fintype.card F : ℝ≥0∞) := by
  refine le_trans ?_ (DiscreteLogRelation.experiment_le DiscreteLogRelation.plainImpl () g hg
    (DiscreteLogRelation.plainAdversary
      (dlrAdversaryOfROMExperiment projAns mkProgFull rewinder toCoeffs?)))
  have key : ∀ {α : Type} (mx : ProbComp α) (f k : α → ProbComp Prop),
      (∀ a, prEvent (f a) ≤ prEvent (k a)) → prEvent (mx >>= f) ≤ prEvent (mx >>= k) :=
    fun mx f k h => by
      simpa using prEvent_bind_mono_of_forall_le mx f k (fun p => p) (fun p => p) (by simpa using h)
  have hrun : ∀ x : ιBasis → F, (simulateQ DiscreteLogRelation.plainImpl
      (DiscreteLogRelation.plainAdversary
        (dlrAdversaryOfROMExperiment projAns mkProgFull rewinder toCoeffs?)
        (fun i => x i • g))).run' () =
      dlrAdversaryOfROMExperiment projAns mkProgFull rewinder toCoeffs? (fun i => x i • g) :=
    fun x => DiscreteLogRelation.map_run_plainImpl _
  simp only [DiscreteLogRelation.experiment, hrun, dlrAdversaryOfROMExperiment, prEvent_norm,
    bind_assoc, pure_bind]
  refine key _ _ _ fun x => ?_
  simp only [← bind_pure_comp]
  refine key _ _ _ fun r => ?_
  cases r.1.2 >>= toCoeffs? <;> simp

/-- Explicit 1-shot `DiffieHellman.DLogAdversary` for a `GroupBlindROMRewinder` operating on a
basis `Option (Fin k) ⊕ Unit → G` where the `.inr ()` slot is fixed to the DLog base generator
`g` (matching the fixed IPA generator `Pallas.IPA.deriveU?` / `Vesta.IPA.deriveU?`) and the
`k + 1` commitment-key slots `.inl i` are rerandomized as `a i • Y + b i • g` (`D29`). -/
def dlogAdversaryOfFixedUROMExperiment {ι Ans Full Proj Out F G : Type} {k : Nat}
    [DecidableEq ι] [SampleableType Ans]
    [Field F] [Fintype F] [DecidableEq F] [SampleableType F]
    [AddCommGroup G] [Module F G]
    {roSpec : OracleSpec ι}
    (projAns : (i : ι) → Ans → roSpec.Range i)
    (mkProgFull : (Option (Fin k) ⊕ Unit → G) →
      OracleComp (unifSpec + roSpec) (Option (Full × Proj × List ι)))
    (rewinder : GroupBlindROMRewinder Ans Proj Out)
    (toCoeffs? : Out → Option (Option (Fin k) ⊕ Unit → F)) :
    DiffieHellman.DLogAdversary F G :=
  fun g Y => do
    let a ← $ᵗ (Option (Fin k) → F)
    let b ← $ᵗ (Option (Fin k) → F)
    let basis : Option (Fin k) ⊕ Unit → G := fun
      | .inl i => a i • Y + b i • g
      | .inr () => g
    let ((_, out?), _) ← runROMExtractionExperiment projAns (mkProgFull basis) rewinder
    match out? >>= toCoeffs? with
    | none => pure 0
    | some c =>
        let num : F := -(∑ i : Option (Fin k), c (.inl i) * b i) - c (.inr ())
        let den : F := ∑ i : Option (Fin k), c (.inl i) * a i
        pure (num / den)

/-- **Fixed-`u`, Sampled-Key Relation Hits of a ROM Extraction Experiment Reduce to `dlogExperiment`
(`D29`, `Q5`)**: when the commitment key `(gens, h)` is sampled uniformly as `x i • g` while the
IPA generator slot `.inr ()` stays fixed at the non-zero group generator `g` (e.g. `deriveU?`),
every non-trivial relation `c ≠ 0` must have some `c (.inl i) ≠ 0` (since `c (.inr ()) • g = 0`
implies `c (.inr ()) = 0`), so the 1-shot solver `dlogAdversaryOfFixedUROMExperiment` solves
`DiffieHellman.dlogExperiment g` with loss at most `1 / |F|` (zero `1 / (k + 1)` loss). -/
theorem romExtraction_dlrHit_fixedU_le_dlogExperiment
    {ι Ans Full Proj Out F G : Type} {k : Nat} [DecidableEq ι] [SampleableType Ans]
    [Field F] [Fintype F] [DecidableEq F] [SampleableType F]
    [AddCommGroup G] [Module F G] [DecidableEq G]
    {roSpec : OracleSpec ι}
    (projAns : (i : ι) → Ans → roSpec.Range i)
    (mkProgFull : (Option (Fin k) ⊕ Unit → G) →
      OracleComp (unifSpec + roSpec) (Option (Full × Proj × List ι)))
    (rewinder : GroupBlindROMRewinder Ans Proj Out)
    (toCoeffs? : Out → Option (Option (Fin k) ⊕ Unit → F))
    (g : G) (hg : g ≠ 0) :
    Pr{let hit ← do
         let x ← $ᵗ (Option (Fin k) → F)
         let basis : Option (Fin k) ⊕ Unit → G := fun
           | .inl i => x i • g
           | .inr () => g
         let ((_, out?), _) ←
           runROMExtractionExperiment projAns (mkProgFull basis) rewinder
         pure (match out? >>= toCoeffs? with
           | some coeffs => decide (coeffs ≠ 0 ∧ ∑ j, coeffs j • basis j = 0)
           | none => false)}[hit = true] ≤
      Pr{let b ← DiffieHellman.dlogExperiment g
          (dlogAdversaryOfFixedUROMExperiment projAns mkProgFull rewinder toCoeffs?)}[b = true] +
        1 / (Fintype.card F : ℝ≥0∞) := by
  sorry

/-- Group-erase curve points from a `RelaxedR1CSSNARK` while retaining all Sumcheck and Schnorr scalars. -/
def eraseSpartanSNARK {Affine Scalar : Type} (p : RelaxedR1CSSNARK Affine Scalar) :
    RelaxedR1CSSNARK Unit Scalar where
  outerProof := p.outerProof; vA := p.vA; vB := p.vB; vC := p.vC; vE := p.vE
  innerProof := p.innerProof; vW := p.vW; batchProof := p.batchProof; wU := p.wU; eU := p.eU
  ipaProof := ⟨p.ipaProof.L.map (fun _ => ()), p.ipaProof.R.map (fun _ => ()), (),
    p.ipaProof.z1, p.ipaProof.z2⟩

/-- Group-erase curve points from an `IPAProof` while retaining `(k, z1, z2)`. -/
def eraseIPAProof {Affine Scalar : Type} (p : IPAProof Affine Scalar) :
    IPAProof Unit Scalar :=
  ⟨p.L.map (fun _ => ()), p.R.map (fun _ => ()), (), p.z1, p.z2⟩

/-- **Adaptive ROM Knowledge Soundness of Single-Step `Pallas.NIFS` (`PallasNIFSROSpec`, `I2b` + `I3`, `D18`)**:
a group-blind 3-fork ROM rewinder (`expectedCalls ≤ 6 * (Q + 1)`) extracts from any `Q`-RO-query
adaptive `Pallas.NIFS` prover choosing `(U1, u2, commT, wOut)` either valid
`(pallasSatRelaxedAt, pallasSatAt)` openings of that reference run's `(U1, u2)` or a non-trivial
`DiscreteLogRelation` on `pallasPedersenBasis ck (max wLen eLen)` (for a uniformly sampled basis the probability of this branch is bounded by a
`DiffieHellman.dlogExperiment` via `romExtraction_dlrHit_le_dlogExperiment`; for a fixed `ck` it is a
separate term of the bound).

The accepting game replays **every** native `Pallas.NIFS.verify` guard, including the cycle no-wrap
guard `U1.u.toNat + 2 ^ nifsChallBits < min Pasta.p Pasta.q`. That guard is load-bearing here: the
relaxed scalar `U1.u : VestaFp` is cast to `PallasFp` inside `Pallas.toCycleNIFSInput`, and
`Pasta.p < Pasta.q`, so without it `u = 0` and `u = Pasta.p` would be two distinct statements with
the same oracle query (hence the same challenge), which the extraction bound does not cover. -/
theorem pallas_nifs_rom_knowledge_soundness
    (shape : R1CSShape VestaFp) (wLen eLen Q : Nat) :
    ∃ rewinder : GroupBlindROMRewinder PallasFp (VestaFp × RelaxedR1CSWitness VestaFp)
        ((RelaxedR1CSWitness VestaFp × R1CSWitness VestaFp) ⊕
          (Option (Fin (max wLen eLen)) → VestaFp)),
      ∀ {ck : BellaNova.Pallas.GeneratorParams} (hPed : Pallas.PedersenHomomorphic ck)
        (hlen : max wLen eLen ≤ ck.gens.size)
        (ppSecondary : PallasFp)
        (prover : OracleComp (unifSpec + PallasNIFSROSpec)
          (Pallas.RelaxedR1CSInstance × Pallas.R1CSInstance ×
            BellaNova.Pallas.Affine × RelaxedR1CSWitness VestaFp)),
        IsROQueryBound prover Q →
        letI : Module VestaFp Pallas.PallasCurve := FieldModel.moduleOfOrderDvd hPed.order_dvd
        let progFull : OracleComp (unifSpec + PallasNIFSROSpec)
            (Option ((Pallas.RelaxedR1CSInstance × Pallas.R1CSInstance) ×
              (VestaFp × RelaxedR1CSWitness VestaFp) × List PallasNIFSROSpec.Domain)) := do
          let (U1, u2, commT, wOut) ← prover
          if U1.x.size != 2 || u2.x.size != 2 ||
              !U1.commW.isOnCurve || !U1.commE.isOnCurve ||
              !u2.commW.isOnCurve || !commT.isOnCurve then
            return none
          if U1.u.toNat + 2 ^ nifsChallBits ≥ min Pasta.p Pasta.q then
            return none
          let q := Pallas.toCycleNIFSInput ppSecondary U1 u2 commT
          let rFull ← liftM (PallasNIFSROSpec.query q)
          let r := VestaFp.ofNat (rFull.toNat % 2 ^ nifsChallBits)
          let uFold := U1.fold u2 commT r
          return if (Classical.propDecidable (pallasSatRelaxedAt wLen eLen shape ck uFold wOut)).decide
            then some ((U1, u2), (r, wOut), [q]) else none
        Rewinding.expectedCalls (runROMExtractionExperiment (fun _ a => a) progFull rewinder) ≤
          6 * (Q + 1 : ℝ≥0∞) ∧
        Pr{let x ← (simulateQ
            ((QueryImpl.ofLift unifSpec (StateT PallasNIFSROSpec.QueryCache ProbComp)) +
              PallasNIFSROSpec.randomOracle) progFull).run' ∅}[x.isSome] ≤
          nifsROMError Pasta.p Q +
          Pr{let ok ← do
               let ((full?, out?), _) ← runROMExtractionExperiment (fun _ a => a) progFull rewinder
               pure (match full?, out? with
                 | some (U1, u2), some (.inl (W1, W2)) =>
                     (Classical.propDecidable
                       (pallasSatRelaxedAt wLen eLen shape ck U1 W1 ∧
                        pallasSatAt wLen shape ck u2 W2)).decide
                 | some _, some (.inr coeffs) =>
                     (Classical.propDecidable (coeffs ≠ 0 ∧
                       DiscreteLogRelation.representationEval
                         (pallasPedersenBasis ck (max wLen eLen) hlen) coeffs = 0)).decide
                 | _, _ => false)}[ok = true] := by
  sorry

/-- **Adaptive ROM Knowledge Soundness of Single-Step `Vesta.NIFS` (`VestaNIFSROSpec`, `I2b` + `I3`, `D18`)**:
mirror of `pallas_nifs_rom_knowledge_soundness`, replaying every native `Vesta.NIFS.verify` guard
(including `U1.u.toNat + 2 ^ nifsChallBits < min Pasta.p Pasta.q`). -/
theorem vesta_nifs_rom_knowledge_soundness
    (shape : R1CSShape PallasFp) (wLen eLen Q : Nat) :
    ∃ rewinder : GroupBlindROMRewinder VestaFp (PallasFp × RelaxedR1CSWitness PallasFp)
        ((RelaxedR1CSWitness PallasFp × R1CSWitness PallasFp) ⊕
          (Option (Fin (max wLen eLen)) → PallasFp)),
      ∀ {ck : BellaNova.Vesta.GeneratorParams} (hPed : Vesta.PedersenHomomorphic ck)
        (hlen : max wLen eLen ≤ ck.gens.size)
        (ppPrimary : VestaFp)
        (prover : OracleComp (unifSpec + VestaNIFSROSpec)
          (Vesta.RelaxedR1CSInstance × Vesta.R1CSInstance ×
            BellaNova.Vesta.Affine × RelaxedR1CSWitness PallasFp)),
        IsROQueryBound prover Q →
        letI : Module PallasFp Vesta.VestaCurve := FieldModel.moduleOfOrderDvd hPed.order_dvd
        let progFull : OracleComp (unifSpec + VestaNIFSROSpec)
            (Option ((Vesta.RelaxedR1CSInstance × Vesta.R1CSInstance) ×
              (PallasFp × RelaxedR1CSWitness PallasFp) × List VestaNIFSROSpec.Domain)) := do
          let (U1, u2, commT, wOut) ← prover
          if U1.x.size != 2 || u2.x.size != 2 ||
              !U1.commW.isOnCurve || !U1.commE.isOnCurve ||
              !u2.commW.isOnCurve || !commT.isOnCurve then
            return none
          if U1.u.toNat + 2 ^ nifsChallBits ≥ min Pasta.p Pasta.q then
            return none
          let q := Vesta.toCycleNIFSInput ppPrimary U1 u2 commT
          let rFull ← liftM (VestaNIFSROSpec.query q)
          let r := PallasFp.ofNat (rFull.toNat % 2 ^ nifsChallBits)
          let uFold := U1.fold u2 commT r
          return if (Classical.propDecidable (vestaSatRelaxedAt wLen eLen shape ck uFold wOut)).decide
            then some ((U1, u2), (r, wOut), [q]) else none
        Rewinding.expectedCalls (runROMExtractionExperiment (fun _ a => a) progFull rewinder) ≤
          6 * (Q + 1 : ℝ≥0∞) ∧
        Pr{let x ← (simulateQ
            ((QueryImpl.ofLift unifSpec (StateT VestaNIFSROSpec.QueryCache ProbComp)) +
              VestaNIFSROSpec.randomOracle) progFull).run' ∅}[x.isSome] ≤
          nifsROMError Pasta.q Q +
          Pr{let ok ← do
               let ((full?, out?), _) ← runROMExtractionExperiment (fun _ a => a) progFull rewinder
               pure (match full?, out? with
                 | some (U1, u2), some (.inl (W1, W2)) =>
                     (Classical.propDecidable
                       (vestaSatRelaxedAt wLen eLen shape ck U1 W1 ∧
                        vestaSatAt wLen shape ck u2 W2)).decide
                 | some _, some (.inr coeffs) =>
                     (Classical.propDecidable (coeffs ≠ 0 ∧
                       DiscreteLogRelation.representationEval
                         (vestaPedersenBasis ck (max wLen eLen) hlen) coeffs = 0)).decide
                 | _, _ => false)}[ok = true] := by
  sorry

/-- **Adaptive ROM Knowledge Soundness of `Pallas.RelaxedNIFS` (`Sha256ROSpec`, `I2b` + `I3`, `D18`)**:
a group-blind 3-fork ROM rewinder (`expectedCalls ≤ 6 * (Q + 1)`) extracts from any `Q`-RO-query
adaptive prover choosing `(tr0, U1, prf, wStar)` either valid `(pallasSatRelaxedAt, pallasSatRelaxedAt)`
openings `(W1, W2)` for **both** `U1` and `prf.U2` (`S4`) or a non-trivial `DiscreteLogRelation`
on `pallasPedersenBasis ck (max wLen eLen)`. -/
theorem pallas_relaxedNIFS_rom_knowledge_soundness
    (shape : R1CSShape VestaFp) (wLen eLen Q : Nat) :
    ∃ rewinder : GroupBlindROMRewinder Digest32 (VestaFp × RelaxedR1CSWitness VestaFp)
        ((RelaxedR1CSWitness VestaFp × RelaxedR1CSWitness VestaFp) ⊕
          (Option (Fin (max wLen eLen)) → VestaFp)),
      ∀ {ck : BellaNova.Pallas.GeneratorParams} (hPed : Pallas.PedersenHomomorphic ck)
        (hlen : max wLen eLen ≤ ck.gens.size)
        (prover : OracleComp (unifSpec + Sha256ROSpec)
          (ROTranscript × Pallas.RelaxedR1CSInstance ×
            RelaxedNIFSProof Pallas.RelaxedR1CSInstance BellaNova.Pallas.Affine ×
            RelaxedR1CSWitness VestaFp)),
        IsROQueryBound prover Q →
        letI : Module VestaFp Pallas.PallasCurve := FieldModel.moduleOfOrderDvd hPed.order_dvd
        let progFull : OracleComp (unifSpec + Sha256ROSpec)
            (Option ((Pallas.RelaxedR1CSInstance × Pallas.RelaxedR1CSInstance) ×
              (VestaFp × RelaxedR1CSWitness VestaFp) × List ByteArray)) := do
          let (tr0, U1, prf, wStar) ← prover
          if U1.x.size != shape.numPub then return none
          let ((ver, rho), forkQs) ← withVerifierForkQueries do
            let ver ← romVerifyRelaxedNIFS "Pallas" Pallas.relaxedNIFSOps vestaROTranscriptOps tr0 U1 prf
            let tr9 := vestaROTranscriptOps.absorbPoint (vestaROTranscriptOps.absorbScalarArray
              (vestaROTranscriptOps.absorbScalar (vestaROTranscriptOps.absorbPoint
                (vestaROTranscriptOps.absorbPoint (vestaROTranscriptOps.absorbScalarArray
                  (vestaROTranscriptOps.absorbScalar (vestaROTranscriptOps.absorbPoint
                    (vestaROTranscriptOps.absorbPoint tr0 "rnifs_U1_commW" U1.commW)
                    "rnifs_U1_commE" U1.commE) "rnifs_U1_u" U1.u) "rnifs_U1_x" U1.x)
                "rnifs_U2_commW" prf.U2.commW) "rnifs_U2_commE" prf.U2.commE)
              "rnifs_U2_u" prf.U2.u) "rnifs_U2_x" prf.U2.x) "rnifs_commT" prf.commT
            let (rho, _) ← vestaROTranscriptOps.squeezeNonZero tr9 "rnifs_rho"
            pure (ver, rho)
          let .ok (uStar, _) := ver | return none
          return if (Classical.propDecidable (pallasSatRelaxedAt wLen eLen shape ck uStar wStar)).decide
            then some ((U1, prf.U2), (rho, wStar), forkQs) else none
        Rewinding.expectedCalls (runROMExtractionExperiment (fun _ a => a) progFull rewinder) ≤
          6 * (Q + 1 : ℝ≥0∞) ∧
        Pr{let x ← (simulateQ
            ((QueryImpl.ofLift unifSpec (StateT Sha256ROSpec.QueryCache ProbComp)) +
              Sha256ROSpec.randomOracle) progFull).run' ∅}[x.isSome] ≤
          rnifsROMError Pasta.q Q +
          Pr{let ok ← do
               let ((full?, out?), _) ← runROMExtractionExperiment (fun _ a => a) progFull rewinder
               pure (match full?, out? with
                 | some (U1, U2), some (.inl (W1, W2)) =>
                     (Classical.propDecidable
                       (pallasSatRelaxedAt wLen eLen shape ck U1 W1 ∧
                        pallasSatRelaxedAt wLen eLen shape ck U2 W2)).decide
                 | some _, some (.inr coeffs) =>
                     (Classical.propDecidable (coeffs ≠ 0 ∧
                       DiscreteLogRelation.representationEval
                         (pallasPedersenBasis ck (max wLen eLen) hlen) coeffs = 0)).decide
                 | _, _ => false)}[ok = true] := by
  sorry

/-- **Adaptive ROM Knowledge Soundness of `Vesta.RelaxedNIFS` (`Sha256ROSpec`, `I2b` + `I3`, `D18`)**. -/
theorem vesta_relaxedNIFS_rom_knowledge_soundness
    (shape : R1CSShape PallasFp) (wLen eLen Q : Nat) :
    ∃ rewinder : GroupBlindROMRewinder Digest32 (PallasFp × RelaxedR1CSWitness PallasFp)
        ((RelaxedR1CSWitness PallasFp × RelaxedR1CSWitness PallasFp) ⊕
          (Option (Fin (max wLen eLen)) → PallasFp)),
      ∀ {ck : BellaNova.Vesta.GeneratorParams} (hPed : Vesta.PedersenHomomorphic ck)
        (hlen : max wLen eLen ≤ ck.gens.size)
        (prover : OracleComp (unifSpec + Sha256ROSpec)
          (ROTranscript × Vesta.RelaxedR1CSInstance ×
            RelaxedNIFSProof Vesta.RelaxedR1CSInstance BellaNova.Vesta.Affine ×
            RelaxedR1CSWitness PallasFp)),
        IsROQueryBound prover Q →
        letI : Module PallasFp Vesta.VestaCurve := FieldModel.moduleOfOrderDvd hPed.order_dvd
        let progFull : OracleComp (unifSpec + Sha256ROSpec)
            (Option ((Vesta.RelaxedR1CSInstance × Vesta.RelaxedR1CSInstance) ×
              (PallasFp × RelaxedR1CSWitness PallasFp) × List ByteArray)) := do
          let (tr0, U1, prf, wStar) ← prover
          if U1.x.size != shape.numPub then return none
          let ((ver, rho), forkQs) ← withVerifierForkQueries do
            let ver ← romVerifyRelaxedNIFS "Vesta" Vesta.relaxedNIFSOps pallasROTranscriptOps tr0 U1 prf
            let tr9 := pallasROTranscriptOps.absorbPoint (pallasROTranscriptOps.absorbScalarArray
              (pallasROTranscriptOps.absorbScalar (pallasROTranscriptOps.absorbPoint
                (pallasROTranscriptOps.absorbPoint (pallasROTranscriptOps.absorbScalarArray
                  (pallasROTranscriptOps.absorbScalar (pallasROTranscriptOps.absorbPoint
                    (pallasROTranscriptOps.absorbPoint tr0 "rnifs_U1_commW" U1.commW)
                    "rnifs_U1_commE" U1.commE) "rnifs_U1_u" U1.u) "rnifs_U1_x" U1.x)
                "rnifs_U2_commW" prf.U2.commW) "rnifs_U2_commE" prf.U2.commE)
              "rnifs_U2_u" prf.U2.u) "rnifs_U2_x" prf.U2.x) "rnifs_commT" prf.commT
            let (rho, _) ← pallasROTranscriptOps.squeezeNonZero tr9 "rnifs_rho"
            pure (ver, rho)
          let .ok (uStar, _) := ver | return none
          return if (Classical.propDecidable (vestaSatRelaxedAt wLen eLen shape ck uStar wStar)).decide
            then some ((U1, prf.U2), (rho, wStar), forkQs) else none
        Rewinding.expectedCalls (runROMExtractionExperiment (fun _ a => a) progFull rewinder) ≤
          6 * (Q + 1 : ℝ≥0∞) ∧
        Pr{let x ← (simulateQ
            ((QueryImpl.ofLift unifSpec (StateT Sha256ROSpec.QueryCache ProbComp)) +
              Sha256ROSpec.randomOracle) progFull).run' ∅}[x.isSome] ≤
          rnifsROMError Pasta.p Q +
          Pr{let ok ← do
               let ((full?, out?), _) ← runROMExtractionExperiment (fun _ a => a) progFull rewinder
               pure (match full?, out? with
                 | some (U1, U2), some (.inl (W1, W2)) =>
                     (Classical.propDecidable
                       (vestaSatRelaxedAt wLen eLen shape ck U1 W1 ∧
                        vestaSatRelaxedAt wLen eLen shape ck U2 W2)).decide
                 | some _, some (.inr coeffs) =>
                     (Classical.propDecidable (coeffs ≠ 0 ∧
                       DiscreteLogRelation.representationEval
                         (vestaPedersenBasis ck (max wLen eLen) hlen) coeffs = 0)).decide
                 | _, _ => false)}[ok = true] := by
  sorry

/-- **Adaptive ROM Knowledge Soundness of `Pallas.IPA` (`Sha256ROSpec`, `I2c` + `I3`, `D18`)**:
a group-blind `(2, 5^k, 2)` ROM rewinder (`expectedCalls ≤ 5 * (Q + 1) * 5 ^ k`) extracts from any
`Q`-RO-query adaptive ROM IPA prover choosing `(tr0, comm, rPoint, vEval, prf)` (`rPoint.size = k`)
either a valid multilinear Pedersen opening `(a, rA)` of `comm` at `rPoint` to `vEval` or a
non-trivial `DiscreteLogRelation` on `pallasIPABasis ck uIpa (2 ^ k)`. -/
theorem pallas_ipa_rom_knowledge_soundness
    (k : Nat) (hkPos : 1 ≤ k) (hk62 : k ≤ 62) (Q : Nat) :
    ∃ rewinder : GroupBlindROMRewinder Digest32 (Array VestaFp × VestaFp × IPAProof Unit VestaFp)
        ((Array VestaFp × VestaFp) ⊕ (Option (Fin (2 ^ k)) ⊕ Unit → VestaFp)),
      ∀ {ck : BellaNova.Pallas.GeneratorParams} (hPed : Pallas.PedersenHomomorphic ck)
        {uIpa : BellaNova.Pallas.Affine} (hU : Pallas.IPA.deriveU? = some uIpa)
        (hlen : 2 ^ k ≤ ck.gens.size) (hUS : 2 ^ k * 64 < USize.size)
        (prover : OracleComp (unifSpec + Sha256ROSpec)
          (ROTranscript × BellaNova.Pallas.Affine × Array VestaFp × VestaFp ×
            IPAProof BellaNova.Pallas.Affine VestaFp)),
        IsROQueryBound prover Q →
        letI : Module VestaFp Pallas.PallasCurve := FieldModel.moduleOfOrderDvd hPed.order_dvd
        let progFull : OracleComp (unifSpec + Sha256ROSpec)
            (Option ((BellaNova.Pallas.Affine × Array VestaFp × VestaFp) ×
              (Array VestaFp × VestaFp × IPAProof Unit VestaFp) × List ByteArray)) := do
          let (tr0, comm, rPoint, vEval, prf) ← prover
          if rPoint.size != k then return none
          let (ver, forkQs) ← withVerifierForkQueries (romVerifyIPA Pallas.IPA.ops vestaROTranscriptOps
            "Pallas" Pallas.IPA.deriveU? ck.gens.size ck.h (BellaNova.Pallas.commitChecked ck)
            tr0 comm rPoint vEval prf)
          return if ver.isOk
            then some ((comm, rPoint, vEval), (rPoint, vEval, eraseIPAProof prf), forkQs)
            else none
        Rewinding.expectedCalls (runROMExtractionExperiment (fun _ a => a) progFull rewinder) ≤
          5 * (Q + 1 : ℝ≥0∞) * (5 : ℝ≥0∞) ^ k ∧
        Pr{let x ← (simulateQ
            ((QueryImpl.ofLift unifSpec (StateT Sha256ROSpec.QueryCache ProbComp)) +
              Sha256ROSpec.randomOracle) progFull).run' ∅}[x.isSome] ≤
          ipaROMError Pasta.q k Q +
          Pr{let ok ← do
               let ((full?, out?), _) ← runROMExtractionExperiment (fun _ a => a) progFull rewinder
               pure (match full?, out? with
                 | some (comm, rPoint, vEval), some (.inl (a, rA)) =>
                     (Classical.propDecidable
                       (a.size = 2 ^ k ∧
                        comm = BellaNova.Pallas.commitBlindedAffine ck a rA ∧
                        vEval = MLE.innerProd a (EqPoly.evals rPoint))).decide
                 | some _, some (.inr coeffs) =>
                     (Classical.propDecidable (coeffs ≠ 0 ∧
                       DiscreteLogRelation.representationEval
                         (pallasIPABasis ck uIpa (2 ^ k) hlen) coeffs = 0)).decide
                 | _, _ => false)}[ok = true] := by
  sorry

/-- **Adaptive ROM Knowledge Soundness of `Vesta.IPA` (`Sha256ROSpec`, `I2c` + `I3`, `D18`)**. -/
theorem vesta_ipa_rom_knowledge_soundness
    (k : Nat) (hkPos : 1 ≤ k) (hk62 : k ≤ 62) (Q : Nat) :
    ∃ rewinder : GroupBlindROMRewinder Digest32 (Array PallasFp × PallasFp × IPAProof Unit PallasFp)
        ((Array PallasFp × PallasFp) ⊕ (Option (Fin (2 ^ k)) ⊕ Unit → PallasFp)),
      ∀ {ck : BellaNova.Vesta.GeneratorParams} (hPed : Vesta.PedersenHomomorphic ck)
        {uIpa : BellaNova.Vesta.Affine} (hU : Vesta.IPA.deriveU? = some uIpa)
        (hlen : 2 ^ k ≤ ck.gens.size) (hUS : 2 ^ k * 64 < USize.size)
        (prover : OracleComp (unifSpec + Sha256ROSpec)
          (ROTranscript × BellaNova.Vesta.Affine × Array PallasFp × PallasFp ×
            IPAProof BellaNova.Vesta.Affine PallasFp)),
        IsROQueryBound prover Q →
        letI : Module PallasFp Vesta.VestaCurve := FieldModel.moduleOfOrderDvd hPed.order_dvd
        let progFull : OracleComp (unifSpec + Sha256ROSpec)
            (Option ((BellaNova.Vesta.Affine × Array PallasFp × PallasFp) ×
              (Array PallasFp × PallasFp × IPAProof Unit PallasFp) × List ByteArray)) := do
          let (tr0, comm, rPoint, vEval, prf) ← prover
          if rPoint.size != k then return none
          let (ver, forkQs) ← withVerifierForkQueries (romVerifyIPA Vesta.IPA.ops pallasROTranscriptOps
            "Vesta" Vesta.IPA.deriveU? ck.gens.size ck.h (BellaNova.Vesta.commitChecked ck)
            tr0 comm rPoint vEval prf)
          return if ver.isOk
            then some ((comm, rPoint, vEval), (rPoint, vEval, eraseIPAProof prf), forkQs)
            else none
        Rewinding.expectedCalls (runROMExtractionExperiment (fun _ a => a) progFull rewinder) ≤
          5 * (Q + 1 : ℝ≥0∞) * (5 : ℝ≥0∞) ^ k ∧
        Pr{let x ← (simulateQ
            ((QueryImpl.ofLift unifSpec (StateT Sha256ROSpec.QueryCache ProbComp)) +
              Sha256ROSpec.randomOracle) progFull).run' ∅}[x.isSome] ≤
          ipaROMError Pasta.p k Q +
          Pr{let ok ← do
               let ((full?, out?), _) ← runROMExtractionExperiment (fun _ a => a) progFull rewinder
               pure (match full?, out? with
                 | some (comm, rPoint, vEval), some (.inl (a, rA)) =>
                     (Classical.propDecidable
                       (a.size = 2 ^ k ∧
                        comm = BellaNova.Vesta.commitBlindedAffine ck a rA ∧
                        vEval = MLE.innerProd a (EqPoly.evals rPoint))).decide
                 | some _, some (.inr coeffs) =>
                     (Classical.propDecidable (coeffs ≠ 0 ∧
                       DiscreteLogRelation.representationEval
                         (vestaIPABasis ck uIpa (2 ^ k) hlen) coeffs = 0)).decide
                 | _, _ => false)}[ok = true] := by
  sorry

/-- **Adaptive ROM Knowledge Soundness of `Pallas.RelaxedR1CSSNARK` (`Spartan + ZK-IPA`, `I2d` + `I3`)**:
there exists a group-blind ROM rewinder `rewinder` with expected prover executions
`≤ 18 * (Q + 1) * 5 ^ shape.numRoundsK` (incorporating `spartanStage4DoubleCheck`) such that for
any valid commitment key `ck` (`Pallas`) and any `Q`-RO-query adaptive ROM prover choosing
`(tr0, U, prf)`, `rewinder` succeeds with probability at least
`Pr[prover produces an accepting proof] - spartanROMError Pasta.q shape Q` in extracting either a
satisfying padded witness `Pallas.isSatRelaxedPadded shape ck U W` for that reference run's `U` or
a non-trivial `DiscreteLogRelation` on `pallasIPABasis ck uIpa shape.ipaKeySize` (for a uniformly sampled basis the probability of this branch is bounded by a
`DiffieHellman.dlogExperiment` via `romExtraction_dlrHit_fixedU_le_dlogExperiment`; for a fixed `ck` it is a
separate term of the bound). -/
theorem pallas_spartan_rom_knowledge_soundness
    (shape : R1CSShape VestaFp) (hwf : shape.isWellFormed = true) (Q : Nat) :
    ∃ rewinder : GroupBlindROMRewinder Digest32
        (VestaFp × Array VestaFp × RelaxedR1CSSNARK Unit VestaFp)
        (RelaxedR1CSWitness VestaFp ⊕ (Option (Fin shape.ipaKeySize) ⊕ Unit → VestaFp)),
      ∀ {ck : BellaNova.Pallas.GeneratorParams} (hPed : Pallas.PedersenHomomorphic ck)
        {uIpa : BellaNova.Pallas.Affine} (hU : Pallas.IPA.deriveU? = some uIpa)
        (hck : shape.ipaKeySize ≤ ck.gens.size) (hUS : shape.ipaKeySize * 64 < USize.size)
        (prover : OracleComp (unifSpec + Sha256ROSpec)
          (ROTranscript × Pallas.RelaxedR1CSInstance ×
            RelaxedR1CSSNARK BellaNova.Pallas.Affine VestaFp)),
        IsROQueryBound prover Q →
        letI : Module VestaFp Pallas.PallasCurve := FieldModel.moduleOfOrderDvd hPed.order_dvd
        let progFull : OracleComp (unifSpec + Sha256ROSpec)
            (Option (Pallas.RelaxedR1CSInstance ×
              (VestaFp × Array VestaFp × RelaxedR1CSSNARK Unit VestaFp) × List ByteArray)) := do
          let (tr0, U, prf) ← prover
          let (ver, forkQs) ← withVerifierForkQueries (romVerifySpartan Pallas.RelaxedR1CSSNARK.ops
            vestaROTranscriptOps "Pallas" Pallas.IPA.deriveU? (·.h) BellaNova.Pallas.commitChecked
            shape ck tr0 U prf)
          pure (if ver.isOk then some (U, (U.u, U.x, eraseSpartanSNARK prf), forkQs) else none)
        Rewinding.expectedCalls (runROMExtractionExperiment (fun _ a => a) progFull rewinder) ≤
          18 * (Q + 1 : ℝ≥0∞) * (5 : ℝ≥0∞) ^ shape.numRoundsK ∧
        Pr{let x ← (simulateQ
            ((QueryImpl.ofLift unifSpec (StateT Sha256ROSpec.QueryCache ProbComp)) +
              Sha256ROSpec.randomOracle) progFull).run' ∅}[x.isSome] ≤
          spartanROMError Pasta.q shape Q +
          Pr{let ok ← do
               let ((full?, out?), _) ← runROMExtractionExperiment (fun _ a => a) progFull rewinder
               pure (match full?, out? with
                 | some U, some (.inl W) =>
                     (Classical.propDecidable (Pallas.isSatRelaxedPadded shape ck U W)).decide
                 | some _, some (.inr coeffs) =>
                     (Classical.propDecidable (coeffs ≠ 0 ∧
                       DiscreteLogRelation.representationEval
                         (pallasIPABasis ck uIpa shape.ipaKeySize hck) coeffs = 0)).decide
                 | _, _ => false)}[ok = true] := by
  sorry

/-- **Adaptive ROM Knowledge Soundness of `Vesta.RelaxedR1CSSNARK` (`Spartan + ZK-IPA`, `I2d` + `I3`)**. -/
theorem vesta_spartan_rom_knowledge_soundness
    (shape : R1CSShape PallasFp) (hwf : shape.isWellFormed = true) (Q : Nat) :
    ∃ rewinder : GroupBlindROMRewinder Digest32
        (PallasFp × Array PallasFp × RelaxedR1CSSNARK Unit PallasFp)
        (RelaxedR1CSWitness PallasFp ⊕ (Option (Fin shape.ipaKeySize) ⊕ Unit → PallasFp)),
      ∀ {ck : BellaNova.Vesta.GeneratorParams} (hPed : Vesta.PedersenHomomorphic ck)
        {uIpa : BellaNova.Vesta.Affine} (hU : Vesta.IPA.deriveU? = some uIpa)
        (hck : shape.ipaKeySize ≤ ck.gens.size) (hUS : shape.ipaKeySize * 64 < USize.size)
        (prover : OracleComp (unifSpec + Sha256ROSpec)
          (ROTranscript × Vesta.RelaxedR1CSInstance ×
            RelaxedR1CSSNARK BellaNova.Vesta.Affine PallasFp)),
        IsROQueryBound prover Q →
        letI : Module PallasFp Vesta.VestaCurve := FieldModel.moduleOfOrderDvd hPed.order_dvd
        let progFull : OracleComp (unifSpec + Sha256ROSpec)
            (Option (Vesta.RelaxedR1CSInstance ×
              (PallasFp × Array PallasFp × RelaxedR1CSSNARK Unit PallasFp) × List ByteArray)) := do
          let (tr0, U, prf) ← prover
          let (ver, forkQs) ← withVerifierForkQueries (romVerifySpartan Vesta.RelaxedR1CSSNARK.ops
            pallasROTranscriptOps "Vesta" Vesta.IPA.deriveU? (·.h) BellaNova.Vesta.commitChecked
            shape ck tr0 U prf)
          pure (if ver.isOk then some (U, (U.u, U.x, eraseSpartanSNARK prf), forkQs) else none)
        Rewinding.expectedCalls (runROMExtractionExperiment (fun _ a => a) progFull rewinder) ≤
          18 * (Q + 1 : ℝ≥0∞) * (5 : ℝ≥0∞) ^ shape.numRoundsK ∧
        Pr{let x ← (simulateQ
            ((QueryImpl.ofLift unifSpec (StateT Sha256ROSpec.QueryCache ProbComp)) +
              Sha256ROSpec.randomOracle) progFull).run' ∅}[x.isSome] ≤
          spartanROMError Pasta.p shape Q +
          Pr{let ok ← do
               let ((full?, out?), _) ← runROMExtractionExperiment (fun _ a => a) progFull rewinder
               pure (match full?, out? with
                 | some U, some (.inl W) =>
                     (Classical.propDecidable (Vesta.isSatRelaxedPadded shape ck U W)).decide
                 | some _, some (.inr coeffs) =>
                     (Classical.propDecidable (coeffs ≠ 0 ∧
                       DiscreteLogRelation.representationEval
                         (vestaIPABasis ck uIpa shape.ipaKeySize hck) coeffs = 0)).decide
                 | _, _ => false)}[ok = true] := by
  sorry

end BellaNova.Nova.Protocol

end
