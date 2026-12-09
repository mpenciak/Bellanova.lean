module

public import BellaNovaProofs.Nova.Protocol.Defs
public import BellaNovaProofs.Nova.Protocol.TranscriptROM
public import BellaNovaProofs.Nova.Protocol.SpartanSecurity
import BellaNovaProofs.Nova.Protocol.Internal.ROMSoundnessCore
import BellaNovaProofs.Nova.Protocol.Internal.ROMSoundnessStage4
import BellaNovaProofs.Nova.Protocol.Internal.ROMSoundnessStage4Err
import BellaNovaProofs.Nova.Protocol.Internal.ROMSoundnessIPA
import BellaNovaProofs.Nova.Protocol.Internal.ROMSoundnessSpartan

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
private theorem evalDistEq_uniformSample_pair {α β : Type}
    [SampleableType α] [SampleableType β] :
    ($ᵗ (α × β) : ProbComp (α × β)) =ᵈ (do let a ← $ᵗ α; let b ← $ᵗ β; pure (a, b)) :=
  (SampleableType.evalDistEq_uniformSample_pair_of_bijective (f := Prod.mk)
    Function.bijective_id).symm

private theorem evalDistEq_map_fst_uniformSample_pair {α β : Type}
    [SampleableType α] [SampleableType β] :
    (Prod.fst <$> ($ᵗ (α × β) : ProbComp (α × β))) =ᵈ ($ᵗ α : ProbComp α) := by
  refine ((evalDistEq_uniformSample_pair (α := α) (β := β)).map Prod.fst).trans ?_
  simp only [map_bind, map_pure]
  exact (EvalDistEq.bind_right ($ᵗ α) fun a =>
    OracleComp.EvalDistEq.bind_const ($ᵗ β) (pure a)).trans (by simp)

private theorem evalDistEq_map_snd_uniformSample_pair {α β : Type}
    [SampleableType α] [SampleableType β] :
    (Prod.snd <$> ($ᵗ (α × β) : ProbComp (α × β))) =ᵈ ($ᵗ β : ProbComp β) := by
  refine ((evalDistEq_uniformSample_pair (α := α) (β := β)).map Prod.snd).trans ?_
  simp only [map_bind, map_pure, bind_pure]
  exact OracleComp.EvalDistEq.bind_const ($ᵗ α) ($ᵗ β)

theorem projNovaROAns_uniform
    (q : ByteArray ⊕ (CycleNovaNIFSInput 2 4 PallasFp ⊕ CycleNovaNIFSInput 2 4 VestaFp)) :
    (projNovaROAns q <$> ($ᵗ NovaROAns)) =ᵈ ($ᵗ (NovaROSpec.Range q)) := by
  cases q with
  | inl _ =>
      exact evalDistEq_map_fst_uniformSample_pair
  | inr q =>
      cases q with
      | inl _ =>
          have h1 : (projNovaROAns (.inr (.inl ‹_›)) <$> ($ᵗ NovaROAns)) =
              ((Prod.fst : PallasFp × VestaFp → PallasFp) <$>
                ((Prod.snd : NovaROAns → PallasFp × VestaFp) <$> ($ᵗ NovaROAns))) := by
            simp only [Functor.map_map]
            rfl
          rw [h1]
          exact ((evalDistEq_map_snd_uniformSample_pair).map Prod.fst).trans
            evalDistEq_map_fst_uniformSample_pair
      | inr _ =>
          have h2 : (projNovaROAns (.inr (.inr ‹_›)) <$> ($ᵗ NovaROAns)) =
              ((Prod.snd : PallasFp × VestaFp → VestaFp) <$>
                ((Prod.snd : NovaROAns → PallasFp × VestaFp) <$> ($ᵗ NovaROAns))) := by
            simp only [Functor.map_map]
            rfl
          rw [h2]
          exact ((evalDistEq_map_snd_uniformSample_pair).map Prod.snd).trans
            evalDistEq_map_snd_uniformSample_pair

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
private def seedStepUnif {ι : Type} (Ans : Type) (roSpec : OracleSpec ι) :
    QueryImpl unifSpec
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

private def seedStepRO {ι Ans : Type} [DecidableEq ι] [SampleableType Ans]
    {roSpec : OracleSpec ι} (projAns : (i : ι) → Ans → roSpec.Range i) (ansSeed : List Ans) :
    QueryImpl roSpec (StateT (roSpec.QueryCache × (ι → Option Nat) × Array Ans) ProbComp) :=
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

private def seedLiftRO {ι Ans : Type} [DecidableEq ι] [SampleableType Ans]
    {roSpec : OracleSpec ι} (projAns : (i : ι) → Ans → roSpec.Range i) (ansSeed : List Ans) :
    QueryImpl roSpec
      (StateT (IndexedUnifSpec.QueryCache × (Nat → Nat))
        (StateT (roSpec.QueryCache × (ι → Option Nat) × Array Ans) ProbComp)) :=
  ⟨fun q => StateT.lift (seedStepRO projAns ansSeed q)⟩

private theorem evalSeededRerunSpec_empty_evalDistEq {ι Ans α : Type}
    [DecidableEq ι] [SampleableType Ans]
    {roSpec : OracleSpec ι} [∀ i, SampleableType (roSpec.Range i)]
    (projAns : (i : ι) → Ans → roSpec.Range i)
    (hproj : ∀ i, (projAns i <$> ($ᵗ Ans)) =ᵈ ($ᵗ (roSpec.Range i)))
    (oa : OracleComp (unifSpec + roSpec) α) :
    ∀ (cc : IndexedUnifSpec.QueryCache) (ctr : Nat → Nat),
      (∀ n k, ctr n ≤ k → cc (n, k) = none) →
      ∀ (cache : roSpec.QueryCache) (births : ι → Option Nat) (realized : Array Ans),
      ((fun z => z.1.1) <$>
        (((simulateQ (seedStepUnif Ans roSpec + seedLiftRO projAns []) oa).run (cc, ctr)).run
          (cache, births, realized))) =ᵈ
        (simulateQ
          ((QueryImpl.ofLift unifSpec (StateT roSpec.QueryCache ProbComp)) +
            roSpec.randomOracle) oa).run' cache := by
  intro cc ctr hfresh cache births realized
  have hstepU (n : Nat) (cc : IndexedUnifSpec.QueryCache) (ctr : Nat → Nat)
      (hcc : cc (n, ctr n) = none)
      (st : roSpec.QueryCache × (ι → Option Nat) × Array Ans) :
      (((seedStepUnif Ans roSpec n).run (cc, ctr)).run st) =
        (fun u => ((u, (cc.cacheQuery (n, ctr n) u, Function.update ctr n (ctr n + 1))), st)) <$>
          ($[0..n] : ProbComp _) := by
    dsimp only [seedStepUnif]
    simp only [StateT.run_bind, StateT.run_get, pure_bind, hcc,
      StateT.run_lift, StateT.run_set, StateT.run_pure, bind_assoc]
    rfl
  have hstepRO_some (q : ι) (cc : IndexedUnifSpec.QueryCache) (ctr : Nat → Nat)
      (cache : roSpec.QueryCache) (births : ι → Option Nat) (realized : Array Ans)
      {v : roSpec.Range q} (hq : cache q = some v) :
      (((seedLiftRO projAns [] q).run (cc, ctr)).run (cache, births, realized)) =
        pure ((v, (cc, ctr)), (cache, births, realized)) := by
    have hq' : cache.toFn q = some v := hq
    dsimp only [seedLiftRO, seedStepRO]
    simp only [StateT.run_lift, StateT.run_bind, StateT.run_get, pure_bind,
      hq', StateT.run_pure, bind_assoc]
  have hstepRO_none (q : ι) (cc : IndexedUnifSpec.QueryCache) (ctr : Nat → Nat)
      (cache : roSpec.QueryCache) (births : ι → Option Nat) (realized : Array Ans)
      (hq : cache q = none) :
      (((seedLiftRO projAns [] q).run (cc, ctr)).run (cache, births, realized)) =
        (fun a =>
          let v := projAns q a
          ((v, (cc, ctr)),
            (cache.cacheQuery q v, Function.update births q (some realized.size),
              realized.push a))) <$> ($ᵗ Ans : ProbComp Ans) := by
    have hq' : cache.toFn q = none := hq
    dsimp only [seedLiftRO, seedStepRO]
    simp only [StateT.run_lift, StateT.run_bind, StateT.run_get, pure_bind, hq',
      List.getElem?_nil, StateT.run_set, StateT.run_pure, bind_assoc]
    rw [map_eq_bind_pure_comp]
    rfl
  induction oa using OracleComp.inductionOn generalizing cc ctr cache births realized with
  | pure a =>
      simp only [simulateQ_pure, StateT.run_pure, StateT.run'_pure', map_pure, EvalDistEq.refl]
  | query_bind q k ih =>
      cases q with
      | inl n =>
          have hcc : cc (n, ctr n) = none := hfresh n (ctr n) le_rfl
          have hLHS :
              (((simulateQ (seedStepUnif Ans roSpec + seedLiftRO projAns [])
                  (liftM (OracleSpec.query (Sum.inl n)) >>= k)).run (cc, ctr)).run
                (cache, births, realized)) =
              ($[0..n] : ProbComp _) >>= fun u =>
                (((simulateQ (seedStepUnif Ans roSpec + seedLiftRO projAns []) (k u)).run
                  (cc.cacheQuery (n, ctr n) u, Function.update ctr n (ctr n + 1))).run
                  (cache, births, realized)) := by
            rw [simulateQ_bind, simulateQ_spec_query, QueryImpl.add_apply_inl,
              StateT.run_bind, StateT.run_bind, hstepU n cc ctr hcc, bind_map_left]
          have hRHS :
              (simulateQ
                ((QueryImpl.ofLift unifSpec (StateT roSpec.QueryCache ProbComp)) +
                  roSpec.randomOracle) (liftM (OracleSpec.query (Sum.inl n)) >>= k)).run' cache =
              ($[0..n] : ProbComp _) >>= fun u =>
                (simulateQ
                  ((QueryImpl.ofLift unifSpec (StateT roSpec.QueryCache ProbComp)) +
                    roSpec.randomOracle) (k u)).run' cache := by
            rw [simulateQ_bind, simulateQ_spec_query, QueryImpl.add_apply_inl,
              QueryImpl.ofLift_apply]
            exact StateT.run'_liftM_bind _ _ cache
          have hLHS_map : ((fun z => z.1.1) <$>
              (((simulateQ (seedStepUnif Ans roSpec + seedLiftRO projAns [])
                  (liftM (OracleSpec.query (Sum.inl n)) >>= k)).run (cc, ctr)).run
                (cache, births, realized))) =
              ($[0..n] : ProbComp _) >>= fun u =>
                ((fun z => z.1.1) <$>
                  (((simulateQ (seedStepUnif Ans roSpec + seedLiftRO projAns []) (k u)).run
                    (cc.cacheQuery (n, ctr n) u, Function.update ctr n (ctr n + 1))).run
                    (cache, births, realized))) := by
            rw [hLHS, map_bind]
          change ((fun z => z.1.1) <$>
              (((simulateQ (seedStepUnif Ans roSpec + seedLiftRO projAns [])
                  (liftM (OracleSpec.query (Sum.inl n)) >>= k)).run (cc, ctr)).run
                (cache, births, realized))) =ᵈ
              (simulateQ
                ((QueryImpl.ofLift unifSpec (StateT roSpec.QueryCache ProbComp)) +
                  roSpec.randomOracle) (liftM (OracleSpec.query (Sum.inl n)) >>= k)).run' cache
          rw [hLHS_map, hRHS]
          refine EvalDistEq.bind_right ($[0..n]) fun u => ?_
          apply ih u (cc.cacheQuery (n, ctr n) u) (Function.update ctr n (ctr n + 1)) ?_
            cache births realized
          intro m j hm
          have hne : (m, j) ≠ (n, ctr n) := by
            intro heq
            cases heq
            simp [Function.update_self] at hm
          rw [QueryCache.cacheQuery_of_ne _ _ hne]
          apply hfresh m j
          by_cases hmn : m = n
          · subst hmn; simp only [Function.update_self] at hm; omega
          · simpa only [Function.update_of_ne hmn] using hm
      | inr q =>
          have hRHS :
              (simulateQ
                ((QueryImpl.ofLift unifSpec (StateT roSpec.QueryCache ProbComp)) +
                  roSpec.randomOracle) (liftM (OracleSpec.query (Sum.inr q)) >>= k)).run' cache =
              (roSpec.randomOracle q).run cache >>= fun p =>
                (simulateQ
                  ((QueryImpl.ofLift unifSpec (StateT roSpec.QueryCache ProbComp)) +
                    roSpec.randomOracle) (k p.1)).run' p.2 := by
            rw [simulateQ_bind, simulateQ_spec_query, QueryImpl.add_apply_inr, StateT.run'_bind']
            rfl
          change ((fun z => z.1.1) <$>
              (((simulateQ (seedStepUnif Ans roSpec + seedLiftRO projAns [])
                  (liftM (OracleSpec.query (Sum.inr q)) >>= k)).run (cc, ctr)).run
                (cache, births, realized))) =ᵈ
              (simulateQ
                ((QueryImpl.ofLift unifSpec (StateT roSpec.QueryCache ProbComp)) +
                  roSpec.randomOracle) (liftM (OracleSpec.query (Sum.inr q)) >>= k)).run' cache
          rw [hRHS, randomOracle.run_eq]
          cases hq : cache q with
          | some v =>
              have hLHS :
                  (((simulateQ (seedStepUnif Ans roSpec + seedLiftRO projAns [])
                      (liftM (OracleSpec.query (Sum.inr q)) >>= k)).run (cc, ctr)).run
                    (cache, births, realized)) =
                  (((simulateQ (seedStepUnif Ans roSpec + seedLiftRO projAns []) (k v)).run
                    (cc, ctr)).run (cache, births, realized)) := by
                rw [simulateQ_bind, simulateQ_spec_query, QueryImpl.add_apply_inr,
                  StateT.run_bind, StateT.run_bind, hstepRO_some q cc ctr cache births realized hq,
                  pure_bind]
              rw [hLHS, pure_bind]
              exact ih v cc ctr hfresh cache births realized
          | none =>
              have hLHS :
                  (((simulateQ (seedStepUnif Ans roSpec + seedLiftRO projAns [])
                      (liftM (OracleSpec.query (Sum.inr q)) >>= k)).run (cc, ctr)).run
                    (cache, births, realized)) =
                  ($ᵗ Ans : ProbComp Ans) >>= fun a =>
                    (((simulateQ (seedStepUnif Ans roSpec + seedLiftRO projAns [])
                        (k (projAns q a))).run (cc, ctr)).run
                      (cache.cacheQuery q (projAns q a),
                        Function.update births q (some realized.size), realized.push a)) := by
                rw [simulateQ_bind, simulateQ_spec_query, QueryImpl.add_apply_inr,
                  StateT.run_bind, StateT.run_bind, hstepRO_none q cc ctr cache births realized hq,
                  bind_map_left]
              rw [hLHS, map_bind]
              have hstep : (do
                  let a ← $ᵗ Ans
                  (fun (z : (α × (IndexedUnifSpec.QueryCache × (Nat → Nat))) ×
                      (roSpec.QueryCache × (ι → Option Nat) × Array Ans)) => z.1.1) <$>
                    (((simulateQ (seedStepUnif Ans roSpec + seedLiftRO projAns [])
                        (k (projAns q a))).run (cc, ctr)).run
                      (cache.cacheQuery q (projAns q a),
                        Function.update births q (some realized.size),
                        realized.push a))) =ᵈ
                  (do
                    let a ← $ᵗ Ans
                    (simulateQ
                      ((QueryImpl.ofLift unifSpec (StateT roSpec.QueryCache ProbComp)) +
                        roSpec.randomOracle) (k (projAns q a))).run'
                      (cache.cacheQuery q (projAns q a))) :=
                EvalDistEq.bind_right ($ᵗ Ans) fun a =>
                  ih (projAns q a) cc ctr hfresh (cache.cacheQuery q (projAns q a))
                    (Function.update births q (some realized.size)) (realized.push a)
              refine hstep.trans ?_
              have hmap : (do
                  let a ← $ᵗ Ans
                  (simulateQ
                    ((QueryImpl.ofLift unifSpec (StateT roSpec.QueryCache ProbComp)) +
                      roSpec.randomOracle) (k (projAns q a))).run'
                    (cache.cacheQuery q (projAns q a))) =
                  ((projAns q <$> ($ᵗ Ans)) >>= fun v =>
                    (simulateQ
                      ((QueryImpl.ofLift unifSpec (StateT roSpec.QueryCache ProbComp)) +
                        roSpec.randomOracle) (k v)).run' (cache.cacheQuery q v)) := by
                rw [bind_map_left]
              rw [hmap]
              simp only [bind_assoc, pure_bind]
              exact EvalDistEq.bind_left (hproj q) fun v =>
                (simulateQ
                  ((QueryImpl.ofLift unifSpec (StateT roSpec.QueryCache ProbComp)) +
                    roSpec.randomOracle) (k v)).run' (cache.cacheQuery q v)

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
  have hdrop :
      ((fun r => r.1.1) <$> runROMExtractionExperiment projAns progFull rewinder) =ᵈ
        ((fun z => z.1.1.map (·.1)) <$> (evalSeededRerunSpec projAns progFull []).run ∅) := by
    simp only [runROMExtractionExperiment, map_bind]
    rw [map_eq_bind_pure_comp]
    refine EvalDistEq.bind_right ((evalSeededRerunSpec projAns progFull []).run ∅) ?_
    rintro ⟨⟨initOpt, ans0⟩, cc0⟩
    cases initOpt with
    | none =>
        simp only [map_pure]
        exact EvalDistEq.rfl
    | some triple =>
        rcases triple with ⟨full0, proj0, slots0⟩
        simp only [map_bind, map_pure]
        exact OracleComp.EvalDistEq.bind_const _ (pure (some full0))
  refine hdrop.trans ?_
  have hinner := evalSeededRerunSpec_empty_evalDistEq projAns _hproj progFull
    ∅ (fun _ => 0) (fun _ _ _ => rfl) ∅ (fun _ => none) #[]
  have hmap := hinner.map (fun x => x.map (·.1))
  have hrunEq :
      ((fun z => z.1.1.map (·.1)) <$> (evalSeededRerunSpec projAns progFull []).run ∅) =
        ((fun x => x.map (·.1)) <$> ((fun (z : (Option (Full × Proj × List ι) ×
            (IndexedUnifSpec.QueryCache × (Nat → Nat))) ×
            (roSpec.QueryCache × (ι → Option Nat) × Array Ans)) => z.1.1) <$>
          (((simulateQ (seedStepUnif Ans roSpec + seedLiftRO projAns []) progFull).run
            (∅, fun _ => 0)).run (∅, fun _ => none, #[])))) := by
    dsimp only [evalSeededRerunSpec]
    simp only [StateT.run_bind, StateT.run_get, StateT.run_lift, StateT.run_set,
      StateT.run_pure, bind_assoc, pure_bind, map_bind, map_pure, Functor.map_map]
    rw [map_eq_bind_pure_comp]
    refine bind_congr fun res => ?_
    cases hres : res.1.1 <;> simp [hres]
  rw [hrunEq]
  exact hmap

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
  let runExp (basis : Option (Fin k) ⊕ Unit → G) :
      ProbComp (Option (Option (Fin k) ⊕ Unit → F)) := do
    let ((_, out?), _) ← runROMExtractionExperiment projAns (mkProgFull basis) rewinder
    pure (out? >>= toCoeffs?)
  let basisOf (x : Option (Fin k) → F) : Option (Fin k) ⊕ Unit → G
    | .inl i => x i • g
    | .inr () => g
  have hprog (z : F) :
      (do
        let a ← $ᵗ (Option (Fin k) → F)
        let b ← $ᵗ (Option (Fin k) → F)
        let c? ← runExp (fun
          | .inl i => a i • (z • g) + b i • g
          | .inr () => g)
        pure (a, b, c?)) =ᵈ
      (do
        let x ← $ᵗ (Option (Fin k) → F)
        let c? ← runExp (basisOf x)
        let a ← $ᵗ (Option (Fin k) → F)
        pure (a, (fun i => x i - a i * z), c?)) := by
    let f (a b : Option (Fin k) → F) := do
      let c? ← runExp (fun
        | .inl i => a i • (z • g) + b i • g
        | .inr () => g)
      pure (a, b, c?)
    let gfn (a x : Option (Fin k) → F) := do
      let c? ← runExp (basisOf x)
      pure (a, (fun i => x i - a i * z), c?)
    have hshift (a : Option (Fin k) → F) :
        (($ᵗ (Option (Fin k) → F)) >>= fun b => f a b) =ᵈ
          (($ᵗ (Option (Fin k) → F)) >>= fun x => gfn a x) := by
      have hb : Function.Bijective (fun x : Option (Fin k) → F => fun i => x i - a i * z) := by
        constructor
        · intro x y h
          funext i
          exact sub_left_inj.mp (congrFun h i)
        · intro b
          exact ⟨fun i => b i + a i * z, funext fun i => by ring⟩
      have h := (SampleableType.map_uniformSample_evalDistEq_of_bijective hb).bind_left
        (fun b => f a b)
      have heq : (fun x : Option (Fin k) → F => f a (fun i => x i - a i * z)) = gfn a := by
        funext x
        simp only [f, gfn]
        have hbEq : (fun j : Option (Fin k) ⊕ Unit =>
            match j with
            | .inl i => a i • (z • g) + (x i - a i * z) • g
            | .inr () => g) = basisOf x := by
          funext j
          cases j with
          | inl i =>
              simp only [basisOf, smul_smul, ← add_smul]
              congr 1
              ring
          | inr _ => rfl
        rw [hbEq]
      simpa only [bind_map_left, heq] using h.symm
    refine (EvalDistEq.bind_right ($ᵗ (Option (Fin k) → F)) hshift).trans ?_
    refine (OracleComp.EvalDistEq.bind_bind_swap _ _ gfn).trans ?_
    exact EvalDistEq.bind_right ($ᵗ (Option (Fin k) → F)) fun x =>
      OracleComp.EvalDistEq.bind_bind_swap ($ᵗ (Option (Fin k) → F)) (runExp (basisOf x))
        (fun a c? => pure (a, (fun i => x i - a i * z), c?))
  let R : ProbComp
      (F × (Option (Fin k) → F) × (Option (Fin k) → F) ×
        Option (Option (Fin k) ⊕ Unit → F)) := do
    let z ← $ᵗ F
    let x ← $ᵗ (Option (Fin k) → F)
    let c? ← runExp (basisOf x)
    let a ← $ᵗ (Option (Fin k) → F)
    pure (z, x, a, c?)
  let win (w : F × (Option (Fin k) → F) × (Option (Fin k) → F) ×
      Option (Option (Fin k) ⊕ Unit → F)) : Prop :=
    match w.2.2.2 with
    | some c => c ≠ 0 ∧ ∑ j, c j • basisOf w.2.1 j = 0
    | none => False
  let success (w : F × (Option (Fin k) → F) × (Option (Fin k) → F) ×
      Option (Option (Fin k) ⊕ Unit → F)) : Prop :=
    (match w.2.2.2 with
    | none => (0 : F)
    | some c =>
        (-(∑ i : Option (Fin k), c (.inl i) * (w.2.1 i - w.2.2.1 i * w.1)) - c (.inr ())) /
          (∑ i : Option (Fin k), c (.inl i) * w.2.2.1 i)) = w.1
  have hgroup (x : Option (Fin k) → F) (c : Option (Fin k) ⊕ Unit → F) :
      (∑ j, c j • basisOf x j = 0) ↔ (∑ i : Option (Fin k), c (.inl i) * x i) + c (.inr ()) = 0 := by
    have hsum : (∑ j : Option (Fin k) ⊕ Unit, c j • basisOf x j) =
        ((∑ i : Option (Fin k), c (.inl i) * x i) + c (.inr ())) • g := by
      rw [Fintype.sum_sum_type]
      simp only [Finset.univ_unique, PUnit.default_eq_unit, Finset.sum_singleton, basisOf,
        smul_smul]
      rw [← Finset.sum_smul, ← add_smul]
    rw [hsum]
    exact ⟨fun h => smul_left_injective F hg (h.trans (zero_smul F g).symm),
      fun h => by rw [h, zero_smul]⟩
  have hw : Pr{let w ← R}[win w] =
      Pr{let hit ← do
          let x ← $ᵗ (Option (Fin k) → F)
          let basis : Option (Fin k) ⊕ Unit → G := fun
            | .inl i => x i • g
            | .inr () => g
          let ((_, out?), _) ←
            runROMExtractionExperiment projAns (mkProgFull basis) rewinder
          pure (match out? >>= toCoeffs? with
            | some coeffs => decide (coeffs ≠ 0 ∧ ∑ j, coeffs j • basis j = 0)
            | none => false)}[hit = true] := by
    have hrw1 : (win <$> R) =ᵈ
        (do
          let x ← $ᵗ (Option (Fin k) → F)
          let r ← runROMExtractionExperiment projAns (mkProgFull (basisOf x)) rewinder
          pure (match r.1.2 >>= toCoeffs? with
            | some c => c ≠ 0 ∧ ∑ j, c j • basisOf x j = 0
            | none => False)) := by
      dsimp only [R, runExp, win]
      simp only [map_bind, map_pure, bind_assoc, pure_bind]
      refine (OracleComp.EvalDistEq.bind_const ($ᵗ F : ProbComp F)
        ((do
          let x ← $ᵗ (Option (Fin k) → F)
          let r ← runROMExtractionExperiment projAns (mkProgFull (basisOf x)) rewinder
          let _ ← $ᵗ (Option (Fin k) → F)
          pure (match r.1.2 >>= toCoeffs? with
            | some c => c ≠ 0 ∧ ∑ j, c j • basisOf x j = 0
            | none => False)) : ProbComp Prop)).trans ?_
      refine EvalDistEq.bind_right ($ᵗ (Option (Fin k) → F)) fun x => ?_
      exact EvalDistEq.bind_right (runROMExtractionExperiment projAns (mkProgFull (basisOf x))
        rewinder) fun r => OracleComp.EvalDistEq.bind_const
        ($ᵗ (Option (Fin k) → F) : ProbComp _)
        (pure (match r.1.2 >>= toCoeffs? with
          | some c => c ≠ 0 ∧ ∑ j, c j • basisOf x j = 0
          | none => False) : ProbComp Prop)
    have hEq := hrw1.prEvent_eq id
    simp only [id_map] at hEq
    rw [hEq]
    simp only [prEvent_norm]
    refine prEvent_bind_congr_of_support _ _ _ fun x _ => ?_
    have hbasis : (fun | .inl i => x i • g | .inr () => g) = basisOf x := by
      funext j; cases j <;> rfl
    simp only [hbasis]
    have hmatch : (fun r : (Option Full × Option Out) × Nat =>
        match r.1.2 >>= toCoeffs? with
        | some c => c ≠ 0 ∧ ∑ j, c j • basisOf x j = 0
        | none => False) =
        (fun r : (Option Full × Option Out) × Nat =>
          (match r.1.2 >>= toCoeffs? with
          | some coeffs => decide (coeffs ≠ 0 ∧ ∑ j, coeffs j • basisOf x j = 0)
          | none => false) = true) := by
      funext r
      cases r.1.2 >>= toCoeffs? <;> simp
    rw [hmatch]
  have hs : Pr{let w ← R}[success w] =
      Pr{let b ← DiffieHellman.dlogExperiment g
          (dlogAdversaryOfFixedUROMExperiment projAns mkProgFull rewinder toCoeffs?)}[b = true] := by
    simp only [R, success, DiffieHellman.dlogExperiment, dlogAdversaryOfFixedUROMExperiment,
      prEvent_norm, decide_eq_true_eq, bind_assoc]
    refine prEvent_bind_congr_of_support _ _ _ fun z _ => ?_
    have h := (hprog z).prEvent_eq (fun t =>
      (match t.2.2 with
      | none => (0 : F)
      | some c =>
          (-(∑ i : Option (Fin k), c (.inl i) * t.2.1 i) - c (.inr ())) /
            (∑ i : Option (Fin k), c (.inl i) * t.1 i)) = z)
    simp only [prEvent_norm] at h
    rw [← h]
    dsimp only [runExp]
    simp only [prEvent_norm]
    refine prEvent_bind_congr_of_support ($ᵗ (Option (Fin k) → F) : ProbComp _) _ _ fun a _ => ?_
    refine prEvent_bind_congr_of_support ($ᵗ (Option (Fin k) → F) : ProbComp _) _ _ fun b _ => ?_
    rw [map_eq_bind_pure_comp]
    refine prEvent_bind_congr_of_support (runROMExtractionExperiment projAns
      (mkProgFull fun x => match x with | .inl i => a i • z • g + b i • g | .inr () => g)
      rewinder) _ _ fun r _ => ?_
    dsimp only [Function.comp]
    cases r.1.2 >>= toCoeffs? <;> simp
  have hb : Pr{let w ← R}[win w ∧ ¬ success w] ≤ 1 / (Fintype.card F : ℝ≥0∞) := by
    have bind_le {α : Type} (mx : ProbComp α) (f : α → ProbComp Prop)
        (h : ∀ a, prEvent (f a) ≤ 1 / (Fintype.card F : ℝ≥0∞)) :
        prEvent (mx >>= f) ≤ 1 / (Fintype.card F : ℝ≥0∞) := by
      simpa only [id_map] using prEvent_bind_le_of_forall_le mx f id
        (fun a => by simpa only [id_map] using h a)
    simp only [R, prEvent_norm]
    refine bind_le _ _ fun z => bind_le _ _ fun x => bind_le _ _ fun c? => ?_
    cases c? with
    | none => simp [win]
    | some c =>
        by_cases hc : c ≠ 0 ∧ ∑ j, c j • basisOf x j = 0
        · have hsum : (∑ i : Option (Fin k), c (.inl i) * x i) + c (.inr ()) = 0 :=
            (hgroup x c).mp hc.2
          let cInl : Option (Fin k) → F := fun i => c (.inl i)
          have hcInl : cInl ≠ 0 := by
            intro hzero
            apply hc.1
            funext j
            cases j with
            | inl i => exact congrFun hzero i
            | inr _ =>
                have h0 : (∑ i : Option (Fin k), cInl i * x i) + c (.inr ()) = 0 := hsum
                simpa [cInl, hzero] using h0
          refine (prEvent_mono ($ᵗ (Option (Fin k) → F) : ProbComp _)
            (fun a => win (z, x, a, some c) ∧ ¬ success (z, x, a, some c))
            (fun a => ∑ i : Option (Fin k), cInl i * a i = 0) ?_).trans
            (DiscreteLogRelation.prEvent_sum_mul_eq_zero_le cInl hcInl)
          intro a ⟨_, hnot⟩
          by_contra hden
          have hden' : (∑ i : Option (Fin k), c (.inl i) * a i) ≠ 0 := hden
          have hex : (-(∑ i : Option (Fin k), c (.inl i) * (x i - a i * z)) - c (.inr ())) /
              (∑ i : Option (Fin k), c (.inl i) * a i) = z := by
            have hlin : -(∑ i : Option (Fin k), c (.inl i) * (x i - a i * z)) - c (.inr ()) =
                (∑ i : Option (Fin k), c (.inl i) * a i) * z := by
              have hsplit : (∑ i : Option (Fin k), c (.inl i) * (x i - a i * z)) =
                  (∑ i : Option (Fin k), c (.inl i) * x i) -
                    (∑ i : Option (Fin k), c (.inl i) * a i) * z := by
                simp only [mul_sub, Finset.sum_sub_distrib, Finset.sum_mul, mul_assoc]
              rw [hsplit]
              linear_combination -hsum
            rw [hlin, mul_div_cancel_left₀ _ hden']
          exact hnot hex
        · have hzero : (fun a => win (z, x, a, some c) ∧ ¬ success (z, x, a, some c)) =
              (fun _ => False) := by
            funext a
            exact propext ⟨fun ⟨h1, _⟩ => hc h1, fun h => False.elim h⟩
          rw [hzero]
          simp
  rw [← hw, ← hs]
  exact (prEvent_le_prEvent_add_prEvent_and_not R win success).trans (add_le_add le_rfl hb)

/-! ### Step 2: Deterministic-Coin Reduction for Seeded ROM Reruns (`private`) -/

private noncomputable def neededCoinKeys {ι α : Type} {roSpec : OracleSpec ι}
    [∀ i, Fintype (roSpec.Range i)]
    (oa : OracleComp (unifSpec + roSpec) α) (ctr : Nat → Nat) : Finset (Nat × Nat) :=
  OracleComp.construct
    (fun _ _ => ∅)
    (fun q _ ih ctr =>
      match q with
      | .inl n =>
          insert (n, ctr n) (Finset.univ.biUnion fun u : Fin (n + 1) =>
            ih u (Function.update ctr n (ctr n + 1)))
      | .inr _ => Finset.univ.biUnion fun v => ih v ctr)
    oa ctr

private def freezeCoins {ι α : Type} {roSpec : OracleSpec ι}
    (tape : (p : Nat × Nat) → Fin (p.1 + 1))
    (oa : OracleComp (unifSpec + roSpec) α) (ctr : Nat → Nat) : OracleComp roSpec α :=
  OracleComp.construct
    (fun x _ => pure x)
    (fun q _ ih ctr =>
      match q with
      | .inl n => ih (tape (n, ctr n)) (Function.update ctr n (ctr n + 1))
      | .inr i => liftM (roSpec.query i) >>= fun v => ih v ctr)
    oa ctr

private lemma isTotalQueryBound_freezeCoins {ι α : Type} {roSpec : OracleSpec ι}
    (tape : (p : Nat × Nat) → Fin (p.1 + 1))
    (oa : OracleComp (unifSpec + roSpec) α) (ctr : Nat → Nat) (Q : Nat)
    (hQ : IsROQueryBound oa Q) :
    OracleComp.IsTotalQueryBound (freezeCoins tape oa ctr) Q := by
  induction oa using OracleComp.inductionOn generalizing ctr Q with
  | pure x =>
      change OracleComp.IsTotalQueryBound (pure x : OracleComp roSpec α) Q
      trivial
  | query_bind q k ih =>
      dsimp only [IsROQueryBound] at hQ
      rw [isQueryBoundP_query_bind_iff] at hQ
      cases q with
      | inl n =>
          simpa [freezeCoins] using ih (tape (n, ctr n)) (Function.update ctr n (ctr n + 1)) Q (hQ.2 _)
      | inr i =>
          have hpos : 0 < Q := by simpa using hQ.1
          change OracleComp.IsTotalQueryBound (liftM (roSpec.query i) >>= fun v =>
            freezeCoins tape (k v) ctr) Q
          rw [isTotalQueryBound_query_bind_iff]
          exact ⟨hpos, fun v => ih v ctr (Q - 1) (by simpa using hQ.2 v)⟩

private def seededComp {ι Ans α : Type} [DecidableEq ι] [SampleableType Ans]
    {roSpec : OracleSpec ι} (projAns : (i : ι) → Ans → roSpec.Range i)
    (ansSeed : List Ans) (oa : OracleComp (unifSpec + roSpec) α)
    (ctr : Nat → Nat) (cache : roSpec.QueryCache) (births : ι → Option Nat)
    (realized : Array Ans) :
    OracleComp (unifSpec + IndexedUnifSpec) (α × (ι → Option Nat) × Array Ans) :=
  OracleComp.construct
    (fun x _ _ births realized => pure (x, births, realized))
    (fun q _ ih ctr cache births realized =>
      match q with
      | .inl n => do
          let u ← liftM ((unifSpec + IndexedUnifSpec).query (Sum.inr (n, ctr n)))
          ih u (Function.update ctr n (ctr n + 1)) cache births realized
      | .inr q =>
          match cache q with
          | some v => ih v ctr cache births realized
          | none => do
              let idx := realized.size
              let a ← match ansSeed[idx]? with
                | some aSeed => pure aSeed
                | none => OracleComp.liftComp ($ᵗ Ans) (unifSpec + IndexedUnifSpec)
              let v := projAns q a
              ih v ctr (cache.cacheQuery q v) (Function.update births q (some idx))
                (realized.push a))
    oa ctr cache births realized

private def evalSeededComp {ι Ans Full Proj : Type} [DecidableEq ι] [SampleableType Ans]
    {roSpec : OracleSpec ι} (projAns : (i : ι) → Ans → roSpec.Range i)
    (progFull : OracleComp (unifSpec + roSpec) (Option (Full × Proj × List ι)))
    (ansSeed : List Ans) :
    OracleComp (unifSpec + IndexedUnifSpec) (Option (Full × Proj × List Nat) × List Ans) := do
  let (out, births', realized') ←
    seededComp projAns ansSeed progFull (fun _ => 0) ∅ (fun _ => none) #[]
  let mapped := out.map fun (full, proj, forkQs) => (full, proj, forkQs.filterMap births')
  pure (mapped, realized'.toList)

private def runRewinderComp {ι Ans Full Proj Out : Type}
    [DecidableEq ι] [SampleableType Ans] {roSpec : OracleSpec ι}
    (projAns : (i : ι) → Ans → roSpec.Range i)
    (progFull : OracleComp (unifSpec + roSpec) (Option (Full × Proj × List ι)))
    (rew : OracleComp (unifSpec + SeededRerunSpec Ans Proj) (Option Out)) (count : Nat) :
    OracleComp (unifSpec + IndexedUnifSpec) (Option Out × Nat) :=
  OracleComp.construct
    (fun out? count => pure (out?, count))
    (fun q _ ih count =>
      match q with
      | .inl n => do
          let u ← liftM ((unifSpec + IndexedUnifSpec).query (Sum.inl n))
          ih u count
      | .inr ansSeed => do
          let (optTriple, ansList) ← evalSeededComp projAns progFull ansSeed
          let viewProj := optTriple.map fun (_, proj, slots) => (proj, slots)
          ih (viewProj, ansList) (count + 1))
    rew count

private def runROMExtractionComp {ι Ans Full Proj Out : Type}
    [DecidableEq ι] [SampleableType Ans] {roSpec : OracleSpec ι}
    (projAns : (i : ι) → Ans → roSpec.Range i)
    (progFull : OracleComp (unifSpec + roSpec) (Option (Full × Proj × List ι)))
    (rewinder : GroupBlindROMRewinder Ans Proj Out) :
    OracleComp (unifSpec + IndexedUnifSpec) ((Option Full × Option Out) × Nat) := do
  let (initOpt, ans0) ← evalSeededComp projAns progFull []
  match initOpt with
  | none => pure ((none, none), 1)
  | some (full0, proj0, slots0) =>
      let (out?, extraCalls) ← runRewinderComp projAns progFull (rewinder (proj0, slots0, ans0)) 0
      pure ((some full0, out?), 1 + extraCalls)

private lemma seededComp_query_bind_inl {ι Ans α : Type} [DecidableEq ι] [SampleableType Ans]
    {roSpec : OracleSpec ι} (projAns : (i : ι) → Ans → roSpec.Range i)
    (ansSeed : List Ans) (n : Nat)
    (k : (unifSpec + roSpec).Range (Sum.inl n) → OracleComp (unifSpec + roSpec) α)
    (ctr : Nat → Nat) (cache : roSpec.QueryCache) (births : ι → Option Nat)
    (realized : Array Ans) :
    seededComp projAns ansSeed (liftM ((unifSpec + roSpec).query (Sum.inl n)) >>= k)
      ctr cache births realized =
      (do
        let u ← liftM ((unifSpec + IndexedUnifSpec).query (Sum.inr (n, ctr n)))
        seededComp projAns ansSeed (k u)
          (Function.update ctr n (ctr n + 1)) cache births realized) := rfl

private lemma seededComp_query_bind_inr {ι Ans α : Type} [DecidableEq ι] [SampleableType Ans]
    {roSpec : OracleSpec ι} (projAns : (i : ι) → Ans → roSpec.Range i)
    (ansSeed : List Ans) (q : ι)
    (k : (unifSpec + roSpec).Range (Sum.inr q) → OracleComp (unifSpec + roSpec) α)
    (ctr : Nat → Nat) (cache : roSpec.QueryCache) (births : ι → Option Nat)
    (realized : Array Ans) :
    seededComp projAns ansSeed (liftM ((unifSpec + roSpec).query (Sum.inr q)) >>= k)
      ctr cache births realized =
      (match cache q with
      | some v => seededComp projAns ansSeed (k v) ctr cache births realized
      | none => do
          let idx := realized.size
          let a ← match ansSeed[idx]? with
            | some aSeed => pure aSeed
            | none => OracleComp.liftComp ($ᵗ Ans) (unifSpec + IndexedUnifSpec)
          let v := projAns q a
          seededComp projAns ansSeed (k v) ctr (cache.cacheQuery q v)
            (Function.update births q (some idx)) (realized.push a)) := rfl

private lemma runRewinderComp_query_bind_inl {ι Ans Full Proj Out : Type}
    [DecidableEq ι] [SampleableType Ans] {roSpec : OracleSpec ι}
    (projAns : (i : ι) → Ans → roSpec.Range i)
    (progFull : OracleComp (unifSpec + roSpec) (Option (Full × Proj × List ι)))
    (n : Nat)
    (k : (unifSpec + SeededRerunSpec Ans Proj).Range (Sum.inl n) →
      OracleComp (unifSpec + SeededRerunSpec Ans Proj) (Option Out))
    (count : Nat) :
    runRewinderComp projAns progFull
      (liftM ((unifSpec + SeededRerunSpec Ans Proj).query (Sum.inl n)) >>= k) count =
      (do
        let u ← liftM ((unifSpec + IndexedUnifSpec).query (Sum.inl n))
        runRewinderComp projAns progFull (k u) count) := rfl

private lemma runRewinderComp_query_bind_inr {ι Ans Full Proj Out : Type}
    [DecidableEq ι] [SampleableType Ans] {roSpec : OracleSpec ι}
    (projAns : (i : ι) → Ans → roSpec.Range i)
    (progFull : OracleComp (unifSpec + roSpec) (Option (Full × Proj × List ι)))
    (ansSeed : List Ans)
    (k : (unifSpec + SeededRerunSpec Ans Proj).Range (Sum.inr ansSeed) →
      OracleComp (unifSpec + SeededRerunSpec Ans Proj) (Option Out))
    (count : Nat) :
    runRewinderComp projAns progFull
      (liftM ((unifSpec + SeededRerunSpec Ans Proj).query (Sum.inr ansSeed)) >>= k) count =
      (do
        let (optTriple, ansList) ← evalSeededComp projAns progFull ansSeed
        let viewProj := optTriple.map fun (_, proj, slots) => (proj, slots)
        runRewinderComp projAns progFull (k (viewProj, ansList)) (count + 1)) := rfl

private lemma simulateQ_add_ofLift_liftComp {α : Type} (mx : ProbComp α)
    (cc : IndexedUnifSpec.QueryCache) :
    (simulateQ
      (QueryImpl.ofLift unifSpec (StateT IndexedUnifSpec.QueryCache ProbComp) +
        IndexedUnifSpec.randomOracle)
      (OracleComp.liftComp mx (unifSpec + IndexedUnifSpec))).run cc =
      (fun a => (a, cc)) <$> mx := by
  rw [QueryImpl.simulateQ_add_liftComp_left]
  induction mx using OracleComp.inductionOn with
  | pure a => simp [simulateQ_pure, StateT.run_pure, map_pure]
  | query_bind n k ih =>
      have hstep :
          (liftM (unifSpec.query n) : StateT IndexedUnifSpec.QueryCache ProbComp _).run cc =
            (liftM (unifSpec.query n) : ProbComp _) >>= fun a => pure (a, cc) := rfl
      rw [simulateQ_bind, simulateQ_spec_query, QueryImpl.ofLift_apply, StateT.run_bind,
        hstep, bind_assoc]
      simp only [pure_bind, map_bind]
      exact bind_congr fun u => ih u

private lemma seededComp_eq_evalSeededRerun {ι Ans α : Type}
    [DecidableEq ι] [SampleableType Ans] {roSpec : OracleSpec ι}
    (projAns : (i : ι) → Ans → roSpec.Range i) (ansSeed : List Ans)
    (oa : OracleComp (unifSpec + roSpec) α) :
    ∀ (ctr : Nat → Nat) (cache : roSpec.QueryCache) (births : ι → Option Nat)
      (realized : Array Ans) (cc : IndexedUnifSpec.QueryCache),
      (simulateQ
        (QueryImpl.ofLift unifSpec (StateT IndexedUnifSpec.QueryCache ProbComp) +
          IndexedUnifSpec.randomOracle)
        (seededComp projAns ansSeed oa ctr cache births realized)).run cc =
      (fun res => ((res.1.1, res.2.2.1, res.2.2.2), res.1.2.1)) <$>
        (((simulateQ (seedStepUnif Ans roSpec + seedLiftRO projAns ansSeed) oa).run (cc, ctr)).run
          (cache, births, realized)) := by
  induction oa using OracleComp.inductionOn with
  | pure x =>
      intro ctr cache births realized cc
      simp [seededComp, simulateQ_pure, StateT.run_pure, map_pure]
  | query_bind q k ih =>
      intro ctr cache births realized cc
      cases q with
      | inl n =>
          have hstepL :
              (simulateQ
                (QueryImpl.ofLift unifSpec (StateT IndexedUnifSpec.QueryCache ProbComp) +
                  IndexedUnifSpec.randomOracle)
                (seededComp projAns ansSeed (liftM ((unifSpec + roSpec).query (Sum.inl n)) >>= k)
                  ctr cache births realized)).run cc =
              (IndexedUnifSpec.randomOracle (n, ctr n)).run cc >>= fun p =>
                (simulateQ
                  (QueryImpl.ofLift unifSpec (StateT IndexedUnifSpec.QueryCache ProbComp) +
                    IndexedUnifSpec.randomOracle)
                  (seededComp projAns ansSeed (k p.1)
                    (Function.update ctr n (ctr n + 1)) cache births realized)).run p.2 := by
            rw [seededComp_query_bind_inl, simulateQ_bind, simulateQ_spec_query,
              QueryImpl.add_apply_inr, StateT.run_bind]
            rfl
          have hstepR :
              (((simulateQ (seedStepUnif Ans roSpec + seedLiftRO projAns ansSeed)
                  (liftM ((unifSpec + roSpec).query (Sum.inl n)) >>= k)).run (cc, ctr)).run
                (cache, births, realized)) =
              (IndexedUnifSpec.randomOracle (n, ctr n)).run cc >>= fun p =>
                (((simulateQ (seedStepUnif Ans roSpec + seedLiftRO projAns ansSeed) (k p.1)).run
                  (p.2, Function.update ctr n (ctr n + 1))).run (cache, births, realized)) := by
            rw [simulateQ_bind, simulateQ_spec_query, QueryImpl.add_apply_inl,
              StateT.run_bind, StateT.run_bind]
            dsimp only [seedStepUnif]
            simp only [StateT.run_bind, StateT.run_get, pure_bind, randomOracle.run_eq]
            cases hcc : cc (n, ctr n) with
            | some u =>
                simp only [StateT.run_bind, StateT.run_set, StateT.run_pure, pure_bind]
            | none =>
                simp only [StateT.run_bind]
                rfl
          rw [hstepL, hstepR, map_bind]
          exact bind_congr fun p => ih p.1 (Function.update ctr n (ctr n + 1)) cache births realized p.2
      | inr q =>
          have hRHS_q :
              (((simulateQ (seedStepUnif Ans roSpec + seedLiftRO projAns ansSeed)
                  (liftM ((unifSpec + roSpec).query (Sum.inr q)) >>= k)).run (cc, ctr)).run
                (cache, births, realized)) =
              (match cache q with
              | some v =>
                  (((simulateQ (seedStepUnif Ans roSpec + seedLiftRO projAns ansSeed) (k v)).run
                    (cc, ctr)).run (cache, births, realized))
              | none =>
                  (match ansSeed[realized.size]? with
                    | some aSeed => pure aSeed
                    | none => ($ᵗ Ans : ProbComp Ans)) >>= fun a =>
                    (((simulateQ (seedStepUnif Ans roSpec + seedLiftRO projAns ansSeed)
                        (k (projAns q a))).run (cc, ctr)).run
                      (cache.cacheQuery q (projAns q a),
                        Function.update births q (some realized.size), realized.push a))) := by
            rw [simulateQ_bind, simulateQ_spec_query, QueryImpl.add_apply_inr, StateT.run_bind,
              StateT.run_bind]
            dsimp only [seedLiftRO, seedStepRO]
            simp only [StateT.run_bind, StateT.run_lift, StateT.run_get, pure_bind]
            cases hq : cache.toFn q with
            | some v =>
                simp only [StateT.run_pure, pure_bind]
            | none =>
                cases hseed : ansSeed[realized.size]? with
                | some aSeed =>
                    simp only [StateT.run_bind, StateT.run_set, StateT.run_pure, pure_bind]
                | none =>
                    simp only [StateT.run_bind, StateT.run_lift, StateT.run_set, StateT.run_pure,
                      bind_assoc, pure_bind]
          rw [seededComp_query_bind_inr, hRHS_q]
          dsimp only
          cases hq : cache q with
          | some v => exact ih v ctr cache births realized cc
          | none =>
              cases hseed : ansSeed[realized.size]? with
              | some aSeed =>
                  exact ih (projAns q aSeed) ctr (cache.cacheQuery q (projAns q aSeed))
                    (Function.update births q (some realized.size)) (realized.push aSeed) cc
              | none =>
                  simp only [simulateQ_bind, StateT.run_bind,
                    simulateQ_add_ofLift_liftComp, bind_map_left, map_bind]
                  exact bind_congr fun a =>
                    ih (projAns q a) ctr (cache.cacheQuery q (projAns q a))
                      (Function.update births q (some realized.size)) (realized.push a) cc

private lemma evalSeededComp_eq {ι Ans Full Proj : Type} [DecidableEq ι] [SampleableType Ans]
    {roSpec : OracleSpec ι} (projAns : (i : ι) → Ans → roSpec.Range i)
    (progFull : OracleComp (unifSpec + roSpec) (Option (Full × Proj × List ι)))
    (ansSeed : List Ans) (cc : IndexedUnifSpec.QueryCache) :
    (simulateQ
      (QueryImpl.ofLift unifSpec (StateT IndexedUnifSpec.QueryCache ProbComp) +
        IndexedUnifSpec.randomOracle)
      (evalSeededComp projAns progFull ansSeed)).run cc =
      (evalSeededRerunSpec projAns progFull ansSeed).run cc := by
  dsimp only [evalSeededComp, evalSeededRerunSpec]
  simp only [simulateQ_bind, simulateQ_pure, StateT.run_bind, StateT.run_get,
    StateT.run_lift, StateT.run_set, StateT.run_pure, bind_assoc, pure_bind]
  rw [seededComp_eq_evalSeededRerun projAns ansSeed progFull (fun _ => 0) ∅ (fun _ => none) #[] cc,
    bind_map_left]
  refine bind_congr fun res => ?_
  cases res.1.1 <;> rfl

private lemma runRewinderComp_eq {ι Ans Full Proj Out : Type}
    [DecidableEq ι] [SampleableType Ans] {roSpec : OracleSpec ι}
    (projAns : (i : ι) → Ans → roSpec.Range i)
    (progFull : OracleComp (unifSpec + roSpec) (Option (Full × Proj × List ι)))
    (rew : OracleComp (unifSpec + SeededRerunSpec Ans Proj) (Option Out)) :
    ∀ (cc : IndexedUnifSpec.QueryCache) (count : Nat),
      Prod.fst <$> (simulateQ
        (QueryImpl.ofLift unifSpec (StateT IndexedUnifSpec.QueryCache ProbComp) +
          IndexedUnifSpec.randomOracle)
        (runRewinderComp projAns progFull rew count)).run cc =
      (fun (z : (Option Out × IndexedUnifSpec.QueryCache) × Nat) => (z.1.1, z.2)) <$>
        ((simulateQ
          ((⟨fun n => StateT.lift (StateT.lift ($[0..n]))⟩ :
              QueryImpl unifSpec (StateT IndexedUnifSpec.QueryCache (StateT Nat ProbComp))) +
            (⟨fun ansSeed => do
              StateT.lift (modify (· + 1))
              let cc ← get
              let ((optTriple, ansList), cc') ←
                StateT.lift (StateT.lift ((evalSeededRerunSpec projAns progFull ansSeed).run cc))
              set cc'
              let viewProj := optTriple.map fun (_, proj, slots) => (proj, slots)
              pure (viewProj, ansList)⟩ :
              QueryImpl (SeededRerunSpec Ans Proj)
                (StateT IndexedUnifSpec.QueryCache (StateT Nat ProbComp))))
          rew).run cc).run count := by
  induction rew using OracleComp.inductionOn with
  | pure out? =>
      intro cc count
      simp [runRewinderComp, simulateQ_pure, StateT.run_pure]
  | query_bind q k ih =>
      intro cc count
      let rewImpl :
          QueryImpl (unifSpec + SeededRerunSpec Ans Proj)
            (StateT IndexedUnifSpec.QueryCache (StateT Nat ProbComp)) :=
        (⟨fun n => StateT.lift (StateT.lift ($[0..n]))⟩ :
            QueryImpl unifSpec (StateT IndexedUnifSpec.QueryCache (StateT Nat ProbComp))) +
          (⟨fun ansSeed => do
            StateT.lift (modify (· + 1))
            let cc ← get
            let ((optTriple, ansList), cc') ←
              StateT.lift (StateT.lift ((evalSeededRerunSpec projAns progFull ansSeed).run cc))
            set cc'
            let viewProj := optTriple.map fun (_, proj, slots) => (proj, slots)
            pure (viewProj, ansList)⟩ :
            QueryImpl (SeededRerunSpec Ans Proj)
              (StateT IndexedUnifSpec.QueryCache (StateT Nat ProbComp)))
      change Prod.fst <$> (simulateQ
          (QueryImpl.ofLift unifSpec (StateT IndexedUnifSpec.QueryCache ProbComp) +
            IndexedUnifSpec.randomOracle)
          (runRewinderComp projAns progFull (liftM ((unifSpec + SeededRerunSpec Ans Proj).query q) >>= k)
            count)).run cc =
        (fun (z : (Option Out × IndexedUnifSpec.QueryCache) × Nat) => (z.1.1, z.2)) <$>
          ((simulateQ rewImpl
            (liftM ((unifSpec + SeededRerunSpec Ans Proj).query q) >>= k)).run cc).run count
      cases q with
      | inl n =>
          have hstep :
              (liftM (unifSpec.query n) : StateT IndexedUnifSpec.QueryCache ProbComp _).run cc =
                ($[0..n] : ProbComp _) >>= fun a => pure (a, cc) := rfl
          have hL :
              (simulateQ
                (QueryImpl.ofLift unifSpec (StateT IndexedUnifSpec.QueryCache ProbComp) +
                  IndexedUnifSpec.randomOracle)
                (runRewinderComp projAns progFull
                  (liftM ((unifSpec + SeededRerunSpec Ans Proj).query (Sum.inl n)) >>= k)
                  count)).run cc =
              ($[0..n] : ProbComp _) >>= fun u =>
                (simulateQ
                  (QueryImpl.ofLift unifSpec (StateT IndexedUnifSpec.QueryCache ProbComp) +
                    IndexedUnifSpec.randomOracle)
                  (runRewinderComp projAns progFull (k u) count)).run cc := by
            rw [runRewinderComp_query_bind_inl, simulateQ_bind, simulateQ_spec_query,
              QueryImpl.add_apply_inl, QueryImpl.ofLift_apply, StateT.run_bind,
              hstep, bind_assoc]
            simp only [pure_bind]
          have hR :
              ((simulateQ rewImpl
                  (liftM ((unifSpec + SeededRerunSpec Ans Proj).query (Sum.inl n)) >>= k)).run
                cc).run count =
              ($[0..n] : ProbComp _) >>= fun u =>
                ((simulateQ rewImpl (k u)).run cc).run count := by
            rw [simulateQ_bind, simulateQ_spec_query]
            dsimp only [rewImpl]
            simp only [QueryImpl.add_apply_inl, StateT.run_bind, StateT.run_lift, bind_assoc,
              pure_bind]
            rfl
          rw [hL, hR, map_bind, map_bind]
          dsimp only [rewImpl]
          exact bind_congr fun u => ih u cc count
      | inr ansSeed =>
          have hL :
              (simulateQ
                (QueryImpl.ofLift unifSpec (StateT IndexedUnifSpec.QueryCache ProbComp) +
                  IndexedUnifSpec.randomOracle)
                (runRewinderComp projAns progFull
                  (liftM ((unifSpec + SeededRerunSpec Ans Proj).query (Sum.inr ansSeed)) >>= k)
                  count)).run cc =
              (evalSeededRerunSpec projAns progFull ansSeed).run cc >>= fun p =>
                (simulateQ
                  (QueryImpl.ofLift unifSpec (StateT IndexedUnifSpec.QueryCache ProbComp) +
                    IndexedUnifSpec.randomOracle)
                  (runRewinderComp projAns progFull
                    (k (p.1.1.map fun (_, proj, slots) => (proj, slots), p.1.2))
                    (count + 1))).run p.2 := by
            rw [runRewinderComp_query_bind_inr, simulateQ_bind, StateT.run_bind, evalSeededComp_eq]
          have hR :
              ((simulateQ rewImpl
                  (liftM ((unifSpec + SeededRerunSpec Ans Proj).query (Sum.inr ansSeed)) >>= k)).run
                cc).run count =
              (evalSeededRerunSpec projAns progFull ansSeed).run cc >>= fun p =>
                ((simulateQ rewImpl
                  (k (p.1.1.map fun (_, proj, slots) => (proj, slots), p.1.2))).run p.2).run
                  (count + 1) := by
            rw [simulateQ_bind, simulateQ_spec_query, StateT.run_bind, StateT.run_bind]
            dsimp only [rewImpl]
            rw [QueryImpl.add_apply_inr]
            simp only [StateT.run_bind, StateT.run_lift, StateT.run_get, StateT.run_set,
              StateT.run_modify, StateT.run_pure, bind_assoc, pure_bind]
          rw [hL, hR, map_bind, map_bind]
          dsimp only [rewImpl]
          exact bind_congr fun p => ih _ p.2 (count + 1)

private lemma runROMExtractionComp_eq {ι Ans Full Proj Out : Type}
    [DecidableEq ι] [SampleableType Ans] {roSpec : OracleSpec ι}
    (projAns : (i : ι) → Ans → roSpec.Range i)
    (progFull : OracleComp (unifSpec + roSpec) (Option (Full × Proj × List ι)))
    (rewinder : GroupBlindROMRewinder Ans Proj Out) :
    (simulateQ
      (QueryImpl.ofLift unifSpec (StateT IndexedUnifSpec.QueryCache ProbComp) +
        IndexedUnifSpec.randomOracle)
      (runROMExtractionComp projAns progFull rewinder)).run' ∅ =
      runROMExtractionExperiment projAns progFull rewinder := by
  dsimp only [runROMExtractionComp, runROMExtractionExperiment]
  rw [simulateQ_bind, StateT.run'_bind', evalSeededComp_eq]
  refine bind_congr fun ⟨⟨initOpt, ans0⟩, cc0⟩ => ?_
  cases initOpt with
  | none =>
      simp [simulateQ_pure]
  | some triple =>
      rcases triple with ⟨full0, proj0, slots0⟩
      dsimp only
      rw [simulateQ_bind, StateT.run'_bind']
      simp only [simulateQ_pure, StateT.run'_pure']
      have hrew := runRewinderComp_eq projAns progFull (rewinder (proj0, slots0, ans0)) cc0 0
      have hm :
          (simulateQ
            (QueryImpl.ofLift unifSpec (StateT IndexedUnifSpec.QueryCache ProbComp) +
              IndexedUnifSpec.randomOracle)
            (runRewinderComp projAns progFull (rewinder (proj0, slots0, ans0)) 0)).run cc0 >>=
            (fun z => (pure ((some full0, z.1.1), 1 + z.1.2) : ProbComp _)) =
          (Prod.fst <$> (simulateQ
            (QueryImpl.ofLift unifSpec (StateT IndexedUnifSpec.QueryCache ProbComp) +
              IndexedUnifSpec.randomOracle)
            (runRewinderComp projAns progFull (rewinder (proj0, slots0, ans0)) 0)).run cc0) >>=
            fun p => pure ((some full0, p.1), 1 + p.2) := by
        rw [bind_map_left]
      rw [hm, hrew, bind_map_left]

private lemma evalDistEq_commute_ofLift_randomOracle {α β γ : Type} [MeasurableSpace γ]
    (oa : OracleComp (unifSpec + IndexedUnifSpec) α)
    (ob : OracleComp IndexedUnifSpec β)
    (cc : IndexedUnifSpec.QueryCache)
    (f : α → β → IndexedUnifSpec.QueryCache → ProbComp γ) :
    𝒟[(simulateQ
          (QueryImpl.ofLift unifSpec (StateT IndexedUnifSpec.QueryCache ProbComp) +
            IndexedUnifSpec.randomOracle) oa).run cc >>= fun w =>
        (simulateQ IndexedUnifSpec.randomOracle ob).run w.2 >>= fun v => f w.1 v.1 v.2] =
      𝒟[(simulateQ IndexedUnifSpec.randomOracle ob).run cc >>= fun v =>
        (simulateQ
          (QueryImpl.ofLift unifSpec (StateT IndexedUnifSpec.QueryCache ProbComp) +
            IndexedUnifSpec.randomOracle) oa).run v.2 >>= fun w => f w.1 v.1 w.2] := by
  induction oa using OracleComp.inductionOn generalizing cc with
  | pure a => simp [simulateQ_pure, StateT.run_pure]
  | query_bind q k ih =>
      cases q with
      | inl n =>
          have hstep :
              (liftM (unifSpec.query n) : StateT IndexedUnifSpec.QueryCache ProbComp _).run cc =
                ($[0..n] : ProbComp _) >>= fun a => pure (a, cc) := rfl
          simp only [simulateQ_bind, simulateQ_spec_query, QueryImpl.add_apply_inl,
            QueryImpl.ofLift_apply, StateT.run_bind, hstep, bind_assoc, pure_bind]
          calc
            𝒟[($[0..n] : ProbComp _) >>= fun u =>
                (simulateQ
                  (QueryImpl.ofLift unifSpec (StateT IndexedUnifSpec.QueryCache ProbComp) +
                    IndexedUnifSpec.randomOracle) (k u)).run cc >>= fun w =>
                (simulateQ IndexedUnifSpec.randomOracle ob).run w.2 >>= fun v => f w.1 v.1 v.2]
              = 𝒟[($[0..n] : ProbComp _) >>= fun u =>
                  (simulateQ IndexedUnifSpec.randomOracle ob).run cc >>= fun v =>
                  (simulateQ
                    (QueryImpl.ofLift unifSpec (StateT IndexedUnifSpec.QueryCache ProbComp) +
                      IndexedUnifSpec.randomOracle) (k u)).run v.2 >>= fun w =>
                  f w.1 v.1 w.2] :=
                evalDist_bind_congr_of_support _ _ _ fun u _ => ih u cc
            _ = _ :=
                evalDist_bind_bind_swap_of_uniform ($[0..n] : ProbComp _)
                  ((simulateQ IndexedUnifSpec.randomOracle ob).run cc)
                  fun u v =>
                    (simulateQ
                      (QueryImpl.ofLift unifSpec (StateT IndexedUnifSpec.QueryCache ProbComp) +
                        IndexedUnifSpec.randomOracle) (k u)).run v.2 >>= fun w =>
                    f w.1 v.1 w.2
      | inr p =>
          simp only [simulateQ_bind, simulateQ_spec_query, QueryImpl.add_apply_inr,
            StateT.run_bind, bind_assoc]
          calc
            𝒟[(IndexedUnifSpec.randomOracle p).run cc >>= fun z =>
                (simulateQ
                  (QueryImpl.ofLift unifSpec (StateT IndexedUnifSpec.QueryCache ProbComp) +
                    IndexedUnifSpec.randomOracle) (k z.1)).run z.2 >>= fun w =>
                (simulateQ IndexedUnifSpec.randomOracle ob).run w.2 >>= fun v => f w.1 v.1 v.2]
              = 𝒟[(IndexedUnifSpec.randomOracle p).run cc >>= fun z =>
                  (simulateQ IndexedUnifSpec.randomOracle ob).run z.2 >>= fun v =>
                  (simulateQ
                    (QueryImpl.ofLift unifSpec (StateT IndexedUnifSpec.QueryCache ProbComp) +
                      IndexedUnifSpec.randomOracle) (k z.1)).run v.2 >>= fun w =>
                  f w.1 v.1 w.2] :=
                evalDist_bind_congr_of_support _ _ _ fun z _ => ih z.1 z.2
            _ = _ := by
                exact randomOracle.evalDist_run_bind_simulateQ_run_swap p ob cc
                  fun u b c =>
                    (simulateQ
                      (QueryImpl.ofLift unifSpec (StateT IndexedUnifSpec.QueryCache ProbComp) +
                        IndexedUnifSpec.randomOracle) (k u)).run c >>= fun w =>
                    f w.1 b w.2

private def queryCoinList : List (Nat × Nat) → OracleComp IndexedUnifSpec Unit
  | [] => pure ()
  | p :: ps => do
      let _ ← liftM (IndexedUnifSpec.query p)
      queryCoinList ps

private noncomputable def sampleCoinCache (S : Finset (Nat × Nat)) :
    ProbComp IndexedUnifSpec.QueryCache :=
  Prod.snd <$> (simulateQ IndexedUnifSpec.randomOracle (queryCoinList S.toList)).run ∅

private noncomputable def tapeOfCache (cc : IndexedUnifSpec.QueryCache) :
    (p : Nat × Nat) → Fin (p.1 + 1) :=
  fun p => (cc p).getD 0

private lemma queryCoinList_mem_isSome :
    ∀ (ps : List (Nat × Nat)) (cc cc' : IndexedUnifSpec.QueryCache),
      ((), cc') ∈ support ((simulateQ IndexedUnifSpec.randomOracle (queryCoinList ps)).run cc) →
      (∀ p, (cc p).isSome → (cc' p).isSome) ∧ ∀ p ∈ ps, (cc' p).isSome := by
  intro ps
  induction ps with
  | nil =>
      intro cc cc' hmem
      simp only [queryCoinList, simulateQ_pure, StateT.run_pure, support_pure,
        Set.mem_singleton_iff] at hmem
      cases hmem
      exact ⟨fun _ hp => hp, fun _ hp => by simp at hp⟩
  | cons q qs ih =>
      intro cc cc' hmem
      simp only [queryCoinList, simulateQ_bind, simulateQ_spec_query, StateT.run_bind,
        support_bind, Set.mem_iUnion, exists_prop] at hmem
      obtain ⟨⟨u, cc1⟩, hq, hrest⟩ := hmem
      have h1 : (cc1 q).isSome := by
        rw [QueryImpl.withCaching_run_caches uniformSampleImpl q cc (u, cc1) hq]
        rfl
      have hmono : ∀ p, (cc p).isSome → (cc1 p).isSome := fun p hp => by
        cases hcp : cc p with
        | none => simp [hcp] at hp
        | some w =>
            rw [QueryImpl.withCaching_cache_le uniformSampleImpl q cc (u, cc1) hq hcp]
            rfl
      obtain ⟨hih1, hih2⟩ := ih cc1 cc' hrest
      refine ⟨fun p hp => hih1 p (hmono p hp), fun p hp => ?_⟩
      rcases List.mem_cons.mp hp with rfl | hmem_qs
      · exact hih1 p h1
      · exact hih2 p hmem_qs

private lemma mem_support_sampleCoinCache {S : Finset (Nat × Nat)} {cc : IndexedUnifSpec.QueryCache}
    (hcc : cc ∈ support (sampleCoinCache S)) :
    ∀ p ∈ S, cc p = some (tapeOfCache cc p) := by
  intro p hp
  rw [sampleCoinCache, support_map] at hcc
  obtain ⟨⟨u, cc'⟩, hmem, rfl⟩ := hcc
  cases u
  have hsome := (queryCoinList_mem_isSome S.toList ∅ cc' hmem).2 p (Finset.mem_toList.mpr hp)
  cases hcp : cc' p with
  | none => simp [hcp] at hsome
  | some v => simp [tapeOfCache, hcp]

private lemma seededComp_frozen {ι Ans α : Type} [DecidableEq ι] [SampleableType Ans]
    {roSpec : OracleSpec ι} [∀ i, Fintype (roSpec.Range i)]
    (projAns : (i : ι) → Ans → roSpec.Range i) (ansSeed : List Ans)
    (tape : (p : Nat × Nat) → Fin (p.1 + 1))
    (cc : IndexedUnifSpec.QueryCache)
    (oa : OracleComp (unifSpec + roSpec) α) :
    ∀ (ctr : Nat → Nat) (cache : roSpec.QueryCache) (births : ι → Option Nat)
      (realized : Array Ans),
      (∀ p ∈ neededCoinKeys oa ctr, cc p = some (tape p)) →
      (simulateQ
        (QueryImpl.ofLift unifSpec (StateT IndexedUnifSpec.QueryCache ProbComp) +
          IndexedUnifSpec.randomOracle)
        (seededComp projAns ansSeed oa ctr cache births realized)).run cc =
      (fun res => ((res.1, res.2.2.1, res.2.2.2), cc)) <$>
        ((simulateQ (detStepRO projAns ansSeed) (freezeCoins tape oa ctr)).run
          (cache, births, realized)) := by
  induction oa using OracleComp.inductionOn with
  | pure x =>
      intro ctr cache births realized _
      simp [seededComp, freezeCoins, simulateQ_pure, StateT.run_pure, map_pure]
  | query_bind q k ih =>
      intro ctr cache births realized hkeys
      cases q with
      | inl n =>
          have hmem :
              (n, ctr n) ∈ neededCoinKeys (liftM ((unifSpec + roSpec).query (Sum.inl n)) >>= k)
                ctr := by
            change (n, ctr n) ∈ insert (n, ctr n) _
            exact Finset.mem_insert_self _ _
          have hcc : cc (n, ctr n) = some (tape (n, ctr n)) := hkeys (n, ctr n) hmem
          have hsub : ∀ p ∈ neededCoinKeys (k (tape (n, ctr n))) (Function.update ctr n (ctr n + 1)),
              cc p = some (tape p) := by
            intro p hp
            apply hkeys p
            change p ∈ insert (n, ctr n) (Finset.univ.biUnion fun u : Fin (n + 1) =>
              neededCoinKeys (k u) (Function.update ctr n (ctr n + 1)))
            exact Finset.mem_insert_of_mem (Finset.mem_biUnion.mpr
              ⟨tape (n, ctr n), Finset.mem_univ _, hp⟩)
          have hL :
              (simulateQ
                (QueryImpl.ofLift unifSpec (StateT IndexedUnifSpec.QueryCache ProbComp) +
                  IndexedUnifSpec.randomOracle)
                (seededComp projAns ansSeed
                  (liftM ((unifSpec + roSpec).query (Sum.inl n)) >>= k)
                  ctr cache births realized)).run cc =
              (simulateQ
                (QueryImpl.ofLift unifSpec (StateT IndexedUnifSpec.QueryCache ProbComp) +
                  IndexedUnifSpec.randomOracle)
                (seededComp projAns ansSeed (k (tape (n, ctr n)))
                  (Function.update ctr n (ctr n + 1)) cache births realized)).run cc := by
            rw [seededComp_query_bind_inl, simulateQ_bind, simulateQ_spec_query,
              QueryImpl.add_apply_inr, StateT.run_bind, randomOracle.run_eq, hcc, pure_bind]
          have hR :
              freezeCoins tape (liftM ((unifSpec + roSpec).query (Sum.inl n)) >>= k) ctr =
                freezeCoins tape (k (tape (n, ctr n))) (Function.update ctr n (ctr n + 1)) := rfl
          rw [hL, hR]
          exact ih (tape (n, ctr n)) (Function.update ctr n (ctr n + 1)) cache births realized hsub
      | inr q =>
          have hsub : ∀ (v : roSpec.Range q), ∀ p ∈ neededCoinKeys (k v) ctr,
              cc p = some (tape p) := by
            intro v p hp
            apply hkeys p
            change p ∈ Finset.univ.biUnion fun w => neededCoinKeys (k w) ctr
            exact Finset.mem_biUnion.mpr ⟨v, Finset.mem_univ _, hp⟩
          have hR_q :
              (simulateQ (detStepRO projAns ansSeed)
                (freezeCoins tape (liftM ((unifSpec + roSpec).query (Sum.inr q)) >>= k) ctr)).run
                (cache, births, realized) =
              (match cache q with
              | some v =>
                  (simulateQ (detStepRO projAns ansSeed) (freezeCoins tape (k v) ctr)).run
                    (cache, births, realized)
              | none =>
                  (match ansSeed[realized.size]? with
                    | some aSeed => pure aSeed
                    | none => ($ᵗ Ans : ProbComp Ans)) >>= fun a =>
                    (simulateQ (detStepRO projAns ansSeed) (freezeCoins tape (k (projAns q a)) ctr)).run
                      (cache.cacheQuery q (projAns q a),
                        Function.update births q (some realized.size), realized.push a)) := by
            change (simulateQ (detStepRO projAns ansSeed)
                (liftM (roSpec.query q) >>= fun v => freezeCoins tape (k v) ctr)).run
                (cache, births, realized) = _
            rw [simulateQ_bind, simulateQ_spec_query, StateT.run_bind]
            dsimp only [detStepRO]
            simp only [StateT.run_bind, StateT.run_get, pure_bind]
            cases hq : cache.toFn q with
            | some v =>
                simp only [StateT.run_pure, pure_bind]
            | none =>
                cases hseed : ansSeed[realized.size]? with
                | some aSeed =>
                    simp only [StateT.run_bind, StateT.run_set, StateT.run_pure, pure_bind]
                | none =>
                    simp only [StateT.run_bind, StateT.run_lift, StateT.run_set, StateT.run_pure,
                      bind_assoc, pure_bind]
          rw [seededComp_query_bind_inr, hR_q]
          dsimp only
          cases hq : cache q with
          | some v =>
              exact ih v ctr cache births realized (hsub v)
          | none =>
              cases hseed : ansSeed[realized.size]? with
              | some aSeed =>
                  exact ih (projAns q aSeed) ctr (cache.cacheQuery q (projAns q aSeed))
                    (Function.update births q (some realized.size)) (realized.push aSeed)
                    (hsub (projAns q aSeed))
              | none =>
                  simp only [simulateQ_bind, StateT.run_bind,
                    simulateQ_add_ofLift_liftComp, bind_map_left, map_bind]
                  exact bind_congr fun a =>
                    ih (projAns q a) ctr (cache.cacheQuery q (projAns q a))
                      (Function.update births q (some realized.size)) (realized.push a)
                      (hsub (projAns q a))

private lemma evalSeededComp_frozen {ι Ans Full Proj : Type}
    [DecidableEq ι] [SampleableType Ans]
    {roSpec : OracleSpec ι} [∀ i, Fintype (roSpec.Range i)]
    (projAns : (i : ι) → Ans → roSpec.Range i)
    (progFull : OracleComp (unifSpec + roSpec) (Option (Full × Proj × List ι)))
    (ansSeed : List Ans)
    (tape : (p : Nat × Nat) → Fin (p.1 + 1)) (cc : IndexedUnifSpec.QueryCache)
    (hcc : ∀ p ∈ neededCoinKeys progFull (fun _ => 0), cc p = some (tape p)) :
    (simulateQ
      (QueryImpl.ofLift unifSpec (StateT IndexedUnifSpec.QueryCache ProbComp) +
        IndexedUnifSpec.randomOracle)
      (evalSeededComp projAns progFull ansSeed)).run cc =
      (fun r => (r, cc)) <$>
        evalDetSeededRerunSpec projAns (freezeCoins tape progFull (fun _ => 0)) ansSeed := by
  dsimp only [evalSeededComp, evalDetSeededRerunSpec]
  simp only [simulateQ_bind, simulateQ_pure, StateT.run_bind, StateT.run_pure, map_bind]
  rw [seededComp_frozen projAns ansSeed tape cc progFull (fun _ => 0) ∅ (fun _ => none) #[] hcc,
    bind_map_left]
  refine bind_congr fun res => ?_
  cases res.1 <;> rfl

private lemma runRewinderComp_frozen {ι Ans Full Proj Out : Type}
    [DecidableEq ι] [SampleableType Ans]
    {roSpec : OracleSpec ι} [∀ i, Fintype (roSpec.Range i)]
    (projAns : (i : ι) → Ans → roSpec.Range i)
    (progFull : OracleComp (unifSpec + roSpec) (Option (Full × Proj × List ι)))
    (tape : (p : Nat × Nat) → Fin (p.1 + 1)) (cc : IndexedUnifSpec.QueryCache)
    (hcc : ∀ p ∈ neededCoinKeys progFull (fun _ => 0), cc p = some (tape p))
    (rew : OracleComp (unifSpec + SeededRerunSpec Ans Proj) (Option Out)) :
    ∀ (count : Nat),
      (simulateQ
        (QueryImpl.ofLift unifSpec (StateT IndexedUnifSpec.QueryCache ProbComp) +
          IndexedUnifSpec.randomOracle)
        (runRewinderComp projAns progFull rew count)).run cc =
      (fun r => (r, cc)) <$>
        (simulateQ
          ((⟨fun n => StateT.lift ($[0..n])⟩ : QueryImpl unifSpec (StateT Nat ProbComp)) +
            (⟨fun ansSeed => do
              modify (· + 1)
              let (optTriple, ansList) ← StateT.lift
                (evalDetSeededRerunSpec projAns (freezeCoins tape progFull (fun _ => 0)) ansSeed)
              pure (optTriple.map fun (_, proj, slots) => (proj, slots), ansList)⟩ :
              QueryImpl (SeededRerunSpec Ans Proj) (StateT Nat ProbComp)))
          rew).run count := by
  induction rew using OracleComp.inductionOn with
  | pure out? =>
      intro count
      simp [runRewinderComp, simulateQ_pure, StateT.run_pure]
  | query_bind q k ih =>
      intro count
      let detImpl : QueryImpl (unifSpec + SeededRerunSpec Ans Proj) (StateT Nat ProbComp) :=
        (⟨fun n => StateT.lift ($[0..n])⟩ : QueryImpl unifSpec (StateT Nat ProbComp)) +
          (⟨fun ansSeed => do
            modify (· + 1)
            let (optTriple, ansList) ← StateT.lift
              (evalDetSeededRerunSpec projAns (freezeCoins tape progFull (fun _ => 0)) ansSeed)
            pure (optTriple.map fun (_, proj, slots) => (proj, slots), ansList)⟩ :
            QueryImpl (SeededRerunSpec Ans Proj) (StateT Nat ProbComp))
      change (simulateQ
          (QueryImpl.ofLift unifSpec (StateT IndexedUnifSpec.QueryCache ProbComp) +
            IndexedUnifSpec.randomOracle)
          (runRewinderComp projAns progFull
            (liftM ((unifSpec + SeededRerunSpec Ans Proj).query q) >>= k) count)).run cc =
        (fun r => (r, cc)) <$>
          (simulateQ detImpl
            (liftM ((unifSpec + SeededRerunSpec Ans Proj).query q) >>= k)).run count
      cases q with
      | inl n =>
          have hstep :
              (liftM (unifSpec.query n) : StateT IndexedUnifSpec.QueryCache ProbComp _).run cc =
                ($[0..n] : ProbComp _) >>= fun a => pure (a, cc) := rfl
          have hL :
              (simulateQ
                (QueryImpl.ofLift unifSpec (StateT IndexedUnifSpec.QueryCache ProbComp) +
                  IndexedUnifSpec.randomOracle)
                (runRewinderComp projAns progFull
                  (liftM ((unifSpec + SeededRerunSpec Ans Proj).query (Sum.inl n)) >>= k)
                  count)).run cc =
              ($[0..n] : ProbComp _) >>= fun u =>
                (simulateQ
                  (QueryImpl.ofLift unifSpec (StateT IndexedUnifSpec.QueryCache ProbComp) +
                    IndexedUnifSpec.randomOracle)
                  (runRewinderComp projAns progFull (k u) count)).run cc := by
            rw [runRewinderComp_query_bind_inl, simulateQ_bind, simulateQ_spec_query,
              QueryImpl.add_apply_inl, QueryImpl.ofLift_apply, StateT.run_bind,
              hstep, bind_assoc]
            simp only [pure_bind]
          have hR :
              (simulateQ detImpl
                  (liftM ((unifSpec + SeededRerunSpec Ans Proj).query (Sum.inl n)) >>= k)).run
                count =
              ($[0..n] : ProbComp _) >>= fun u => (simulateQ detImpl (k u)).run count := by
            rw [simulateQ_bind, simulateQ_spec_query]
            dsimp only [detImpl]
            simp only [QueryImpl.add_apply_inl, StateT.run_bind, StateT.run_lift, bind_assoc,
              pure_bind]
            rfl
          rw [hL, hR, map_bind]
          dsimp only [detImpl]
          exact bind_congr fun u => ih u count
      | inr ansSeed =>
          have hL :
              (simulateQ
                (QueryImpl.ofLift unifSpec (StateT IndexedUnifSpec.QueryCache ProbComp) +
                  IndexedUnifSpec.randomOracle)
                (runRewinderComp projAns progFull
                  (liftM ((unifSpec + SeededRerunSpec Ans Proj).query (Sum.inr ansSeed)) >>= k)
                  count)).run cc =
              evalDetSeededRerunSpec projAns (freezeCoins tape progFull (fun _ => 0)) ansSeed >>=
                fun p =>
                  (simulateQ
                    (QueryImpl.ofLift unifSpec (StateT IndexedUnifSpec.QueryCache ProbComp) +
                      IndexedUnifSpec.randomOracle)
                    (runRewinderComp projAns progFull
                      (k (p.1.map fun (_, proj, slots) => (proj, slots), p.2))
                      (count + 1))).run cc := by
            rw [runRewinderComp_query_bind_inr, simulateQ_bind, StateT.run_bind,
              evalSeededComp_frozen projAns progFull ansSeed tape cc hcc, bind_map_left]
          have hR :
              (simulateQ detImpl
                  (liftM ((unifSpec + SeededRerunSpec Ans Proj).query (Sum.inr ansSeed)) >>= k)).run
                count =
              evalDetSeededRerunSpec projAns (freezeCoins tape progFull (fun _ => 0)) ansSeed >>=
                fun p =>
                  (simulateQ detImpl
                    (k (p.1.map fun (_, proj, slots) => (proj, slots), p.2))).run
                    (count + 1) := by
            rw [simulateQ_bind, simulateQ_spec_query, StateT.run_bind]
            dsimp only [detImpl]
            rw [QueryImpl.add_apply_inr]
            simp only [StateT.run_bind, StateT.run_modify, StateT.run_lift, StateT.run_pure,
              bind_assoc, pure_bind]
          rw [hL, hR, map_bind]
          dsimp only [detImpl]
          exact bind_congr fun p => ih _ (count + 1)

private lemma runROMExtractionComp_frozen {ι Ans Full Proj Out : Type}
    [DecidableEq ι] [SampleableType Ans]
    {roSpec : OracleSpec ι} [∀ i, Fintype (roSpec.Range i)]
    (projAns : (i : ι) → Ans → roSpec.Range i)
    (progFull : OracleComp (unifSpec + roSpec) (Option (Full × Proj × List ι)))
    (rewinder : GroupBlindROMRewinder Ans Proj Out)
    (tape : (p : Nat × Nat) → Fin (p.1 + 1)) (cc : IndexedUnifSpec.QueryCache)
    (hcc : ∀ p ∈ neededCoinKeys progFull (fun _ => 0), cc p = some (tape p)) :
    (simulateQ
      (QueryImpl.ofLift unifSpec (StateT IndexedUnifSpec.QueryCache ProbComp) +
        IndexedUnifSpec.randomOracle)
      (runROMExtractionComp projAns progFull rewinder)).run' cc =
      runDetROMExtractionExperiment projAns (freezeCoins tape progFull (fun _ => 0)) rewinder := by
  dsimp only [runROMExtractionComp, runDetROMExtractionExperiment]
  rw [simulateQ_bind, StateT.run'_bind',
    evalSeededComp_frozen projAns progFull [] tape cc hcc, bind_map_left]
  refine bind_congr fun ⟨initOpt, ans0⟩ => ?_
  cases initOpt with
  | none =>
      simp [simulateQ_pure]
  | some triple =>
      rcases triple with ⟨full0, proj0, slots0⟩
      dsimp only
      rw [simulateQ_bind, StateT.run'_bind',
        runRewinderComp_frozen projAns progFull tape cc hcc, bind_map_left]
      rfl

private theorem evalDistEq_runROMExtractionExperiment_freezeCoins {ι Ans Full Proj Out : Type}
    [DecidableEq ι] [SampleableType Ans]
    {roSpec : OracleSpec ι} [∀ i, Fintype (roSpec.Range i)]
    (projAns : (i : ι) → Ans → roSpec.Range i)
    (progFull : OracleComp (unifSpec + roSpec) (Option (Full × Proj × List ι)))
    (rewinder : GroupBlindROMRewinder Ans Proj Out) :
    runROMExtractionExperiment projAns progFull rewinder =ᵈ
      (sampleCoinCache (neededCoinKeys progFull (fun _ => 0)) >>= fun cc =>
        runDetROMExtractionExperiment projAns
          (freezeCoins (tapeOfCache cc) progFull (fun _ => 0)) rewinder) := by
  let S := neededCoinKeys progFull (fun _ => 0)
  rw [← runROMExtractionComp_eq projAns progFull rewinder]
  let : MeasurableSpace ((Option Full × Option Out) × Nat) := ⊤
  refine EvalDistEq.of_evalDist_eq ?_
  have h1 :
      𝒟[(simulateQ
          (QueryImpl.ofLift unifSpec (StateT IndexedUnifSpec.QueryCache ProbComp) +
            IndexedUnifSpec.randomOracle)
          (runROMExtractionComp projAns progFull rewinder)).run' ∅] =
      𝒟[(simulateQ
          (QueryImpl.ofLift unifSpec (StateT IndexedUnifSpec.QueryCache ProbComp) +
            IndexedUnifSpec.randomOracle)
          (runROMExtractionComp projAns progFull rewinder)).run ∅ >>= fun w =>
        (simulateQ IndexedUnifSpec.randomOracle (queryCoinList S.toList)).run w.2 >>= fun _ =>
          pure w.1] := by
    refine EvalDistEq.evalDist_eq ?_
    rw [StateT.run'_eq, map_eq_bind_pure_comp]
    refine EvalDistEq.bind_right _ fun w => ?_
    exact (OracleComp.EvalDistEq.bind_const _ (pure w.1)).symm
  rw [h1, evalDistEq_commute_ofLift_randomOracle
    (f := fun w _ _ => (pure w : ProbComp _))]
  simp only [sampleCoinCache, bind_map_left]
  refine evalDist_bind_congr_of_support _ _ _ fun v hv => ?_
  have hv' : v.2 ∈ support (sampleCoinCache S) := by
    rw [sampleCoinCache, support_map]
    exact ⟨v, hv, rfl⟩
  have hcc : ∀ p ∈ S, v.2 p = some (tapeOfCache v.2 p) := mem_support_sampleCoinCache hv'
  have hfrz := runROMExtractionComp_frozen projAns progFull rewinder
    (tapeOfCache v.2) v.2 hcc
  have hmap :
      (simulateQ
        (QueryImpl.ofLift unifSpec (StateT IndexedUnifSpec.QueryCache ProbComp) +
          IndexedUnifSpec.randomOracle)
        (runROMExtractionComp projAns progFull rewinder)).run v.2 >>= (fun w => pure w.1) =
      (simulateQ
        (QueryImpl.ofLift unifSpec (StateT IndexedUnifSpec.QueryCache ProbComp) +
          IndexedUnifSpec.randomOracle)
        (runROMExtractionComp projAns progFull rewinder)).run' v.2 := by
    rw [StateT.run'_eq, map_eq_bind_pure_comp]
    rfl
  rw [hmap, hfrz]

private theorem expectedCalls_bind_le_of_forall {α β : Type}
    (mx : ProbComp α) (f : α → ProbComp (β × ℕ)) (B : ℝ≥0∞)
    (h : ∀ x ∈ support mx, Rewinding.expectedCalls (f x) ≤ B) :
    Rewinding.expectedCalls (mx >>= f) ≤ B := by
  let : MeasurableSpace α := ⊤
  rw [Rewinding.expectedCalls_bind]
  calc
    (∫⁻ x, Rewinding.expectedCalls (f x) ∂𝒟[mx])
        ≤ ∫⁻ _x, B ∂𝒟[mx] := by
          apply MeasureTheory.lintegral_mono_ae
          exact evalDist.ae_of_forall_mem_support mx _ MeasurableSet.of_discrete h
      _ = B * 𝒟[mx] Set.univ := MeasureTheory.lintegral_const _
      _ ≤ B * 1 := by gcongr; exact evalDist_apply_univ_le_one mx
      _ = B := mul_one _

private theorem evalDetSeededRerunSpec_empty_evalDistEq {ι Ans α : Type}
    [DecidableEq ι] [SampleableType Ans]
    {roSpec : OracleSpec ι} [∀ i, SampleableType (roSpec.Range i)]
    (projAns : (i : ι) → Ans → roSpec.Range i)
    (hproj : ∀ i, (projAns i <$> ($ᵗ Ans)) =ᵈ ($ᵗ (roSpec.Range i)))
    (oa : OracleComp roSpec α) :
    ∀ (cache : roSpec.QueryCache) (births : ι → Option Nat) (realized : Array Ans),
      (Prod.fst <$> (simulateQ (detStepRO projAns []) oa).run (cache, births, realized)) =ᵈ
        (simulateQ roSpec.randomOracle oa).run' cache := by
  intro cache births realized
  induction oa using OracleComp.inductionOn generalizing cache births realized with
  | pure a =>
      simp [simulateQ_pure, StateT.run_pure, map_pure]
  | query_bind q k ih =>
      have hRHS :
          (simulateQ roSpec.randomOracle (liftM (roSpec.query q) >>= k)).run' cache =
            (roSpec.randomOracle q).run cache >>= fun p =>
              (simulateQ roSpec.randomOracle (k p.1)).run' p.2 := by
        rw [simulateQ_bind, simulateQ_spec_query, StateT.run'_bind']
      rw [hRHS, randomOracle.run_eq]
      cases hq : cache q with
      | some v =>
          have hq' : cache.toFn q = some v := hq
          have hLHS :
              (simulateQ (detStepRO projAns []) (liftM (roSpec.query q) >>= k)).run
                (cache, births, realized) =
              (simulateQ (detStepRO projAns []) (k v)).run (cache, births, realized) := by
            rw [simulateQ_bind, simulateQ_spec_query, StateT.run_bind]
            dsimp only [detStepRO]
            simp only [StateT.run_bind, StateT.run_get, pure_bind, hq', StateT.run_pure]
          rw [hLHS, pure_bind]
          exact ih v cache births realized
      | none =>
          have hq' : cache.toFn q = none := hq
          have hLHS :
              (simulateQ (detStepRO projAns []) (liftM (roSpec.query q) >>= k)).run
                (cache, births, realized) =
              ($ᵗ Ans : ProbComp Ans) >>= fun a =>
                let v := projAns q a
                (simulateQ (detStepRO projAns []) (k v)).run
                  (cache.cacheQuery q v, Function.update births q (some realized.size),
                    realized.push a) := by
            rw [simulateQ_bind, simulateQ_spec_query, StateT.run_bind]
            dsimp only [detStepRO]
            simp only [StateT.run_bind, StateT.run_get, pure_bind, hq', List.getElem?_nil,
              StateT.run_lift, StateT.run_set, StateT.run_pure, bind_assoc]
          rw [hLHS, map_bind]
          have hstep :
              (do
                let a ← ($ᵗ Ans : ProbComp Ans)
                Prod.fst <$> (simulateQ (detStepRO projAns []) (k (projAns q a))).run
                  (cache.cacheQuery q (projAns q a),
                    Function.update births q (some realized.size), realized.push a)) =ᵈ
              (do
                let a ← ($ᵗ Ans : ProbComp Ans)
                (simulateQ roSpec.randomOracle (k (projAns q a))).run'
                  (cache.cacheQuery q (projAns q a))) :=
            EvalDistEq.bind_right ($ᵗ Ans) fun a =>
              ih (projAns q a) (cache.cacheQuery q (projAns q a))
                (Function.update births q (some realized.size)) (realized.push a)
          refine hstep.trans ?_
          rw [show (do
              let a ← ($ᵗ Ans : ProbComp Ans)
              (simulateQ roSpec.randomOracle (k (projAns q a))).run'
                (cache.cacheQuery q (projAns q a))) =
              ((projAns q <$> ($ᵗ Ans)) >>= fun v =>
                (simulateQ roSpec.randomOracle (k v)).run' (cache.cacheQuery q v)) by
            rw [bind_map_left]]
          simp only [bind_assoc, pure_bind]
          exact EvalDistEq.bind_left (hproj q) fun v =>
            (simulateQ roSpec.randomOracle (k v)).run' (cache.cacheQuery q v)

private theorem runDetROMExtractionExperiment_reference_marginal {ι Ans Full Proj Out : Type}
    [DecidableEq ι] [SampleableType Ans]
    {roSpec : OracleSpec ι} [∀ i, SampleableType (roSpec.Range i)]
    (projAns : (i : ι) → Ans → roSpec.Range i)
    (hproj : ∀ i, (projAns i <$> ($ᵗ Ans)) =ᵈ ($ᵗ (roSpec.Range i)))
    (progDet : OracleComp roSpec (Option (Full × Proj × List ι)))
    (rewinder : GroupBlindROMRewinder Ans Proj Out) :
    ((fun r => r.1.1) <$> runDetROMExtractionExperiment projAns progDet rewinder) =ᵈ
      ((fun x => x.map (·.1)) <$> (simulateQ roSpec.randomOracle progDet).run' ∅) := by
  have hdrop :
      ((fun r => r.1.1) <$> runDetROMExtractionExperiment projAns progDet rewinder) =ᵈ
        ((fun z => z.1.map (·.1)) <$> evalDetSeededRerunSpec projAns progDet []) := by
    simp only [runDetROMExtractionExperiment, map_bind]
    rw [map_eq_bind_pure_comp]
    refine EvalDistEq.bind_right (evalDetSeededRerunSpec projAns progDet []) ?_
    rintro ⟨initOpt, ans0⟩
    cases initOpt with
    | none =>
        simp only [map_pure]
        exact EvalDistEq.rfl
    | some triple =>
        rcases triple with ⟨full0, proj0, slots0⟩
        simp only [map_bind, map_pure]
        exact OracleComp.EvalDistEq.bind_const _ (pure (some full0))
  refine hdrop.trans ?_
  have hinner := evalDetSeededRerunSpec_empty_evalDistEq projAns hproj progDet ∅ (fun _ => none) #[]
  have hmap := hinner.map (fun x => x.map (·.1))
  have hrunEq :
      ((fun z => z.1.map (·.1)) <$> evalDetSeededRerunSpec projAns progDet []) =
        ((fun x => x.map (·.1)) <$>
          (Prod.fst <$> (simulateQ (detStepRO projAns []) progDet).run (∅, fun _ => none, #[]))) := by
    dsimp only [evalDetSeededRerunSpec]
    simp only [map_bind, map_pure, Functor.map_map]
    rw [map_eq_bind_pure_comp]
    refine bind_congr fun res => ?_
    cases hres : res.1 <;> simp [hres]
  rw [hrunEq]
  exact hmap

private lemma nifsScalarExtract3_sound
    {F Comm Jac CK StdInst RelInst G : Type}
    [FieldModel F] [TranscriptField F] [AddCommGroup G]
    [C : LawfulCommitmentCurve F Comm Jac CK StdInst RelInst G]
    {ck : CK} (hKey : LawfulCommitmentKey (C := C) ck)
    (shape : R1CSShape F) {wLen eLen : Nat}
    (hlen : max wLen eLen ≤ (C.ckGens ck).size)
    (U1 : RelInst) (u2 : StdInst) (commT : Comm)
    (hU1W : C.ipaOps.affineIsOnCurve (C.rnifsOps.instCommW U1) = true)
    (hU1E : C.ipaOps.affineIsOnCurve (C.rnifsOps.instCommE U1) = true)
    (hu2W : C.ipaOps.affineIsOnCurve (C.stdCommW u2) = true)
    (hpT : C.ipaOps.affineIsOnCurve commT = true)
    {r0 r1 r2 : F} (h01 : r0 ≠ r1) (h02 : r0 ≠ r2) (h12 : r1 ≠ r2)
    {wOut0 wOut1 wOut2 : RelaxedR1CSWitness F}
    (hs0 : CommitmentModel.SatRelaxedAt (C := C) wLen eLen shape ck (C.relFold U1 u2 commT r0) wOut0)
    (hs1 : CommitmentModel.SatRelaxedAt (C := C) wLen eLen shape ck (C.relFold U1 u2 commT r1) wOut1)
    (hs2 : CommitmentModel.SatRelaxedAt (C := C) wLen eLen shape ck (C.relFold U1 u2 commT r2) wOut2)
    (hX1 : (C.rnifsOps.instX U1).size = shape.numPub)
    (hX2 : (C.stdX u2).size = shape.numPub) :
    let : Module F G := FieldModel.moduleOfOrderDvd hKey.order_dvd
    match nifsScalarExtract3 wLen eLen r0 r1 r2 wOut0 wOut1 wOut2 with
    | .inl (W1, W2) =>
        CommitmentModel.SatRelaxedAt (C := C) wLen eLen shape ck U1 W1 ∧
        CommitmentModel.SatAt (C := C) wLen shape ck u2 W2
    | .inr coeffs =>
        coeffs ≠ 0 ∧
        DiscreteLogRelation.representationEval
          (pedersenBasis (F := F) (G := G) (C := C) ck (max wLen eLen) hlen) coeffs = 0 := by
  let : Module F G := FieldModel.moduleOfOrderDvd hKey.order_dvd
  have hrf0 := CommitmentModel.relFold_spec (C := C) U1 u2 commT r0 hU1W hU1E hu2W hpT
  have hrf1 := CommitmentModel.relFold_spec (C := C) U1 u2 commT r1 hU1W hU1E hu2W hpT
  have hrf2 := CommitmentModel.relFold_spec (C := C) U1 u2 commT r2 hU1W hU1E hu2W hpT
  obtain ⟨_, haux, hcons, hW0sz, hE0sz, hsat0, hW0c, hE0c⟩ := hs0
  obtain ⟨_, _, _, hW1sz, hE1sz, hsat1, hW1c, hE1c⟩ := hs1
  obtain ⟨_, _, _, hW2sz, hE2sz, hsat2, hW2c, hE2c⟩ := hs2
  have hWck : wLen ≤ (C.ckGens ck).size := le_trans (le_max_left _ _) hlen
  have hEck : eLen ≤ (C.ckGens ck).size := le_trans (le_max_right _ _) hlen
  let w1Vec := (extractVec2 wLen r0 r1 wOut0.W wOut1.W).1
  let w2Vec := (extractVec2 wLen r0 r1 wOut0.W wOut1.W).2
  let rW1 := (vdm2Coeff r0 r1 wOut0.rW wOut1.rW).1
  let rW2 := (vdm2Coeff r0 r1 wOut0.rW wOut1.rW).2
  let e1Vec := (extractVec2 eLen r0 r1 wOut0.E wOut1.E).1
  let tVec := (extractVec2 eLen r0 r1 wOut0.E wOut1.E).2
  let rE1 := (vdm2Coeff r0 r1 wOut0.rE wOut1.rE).1
  let rT := (vdm2Coeff r0 r1 wOut0.rE wOut1.rE).2
  let gen : Nat → G := fun i => C.toG ((C.ckGens ck).getD i C.ipaOps.affineInf)
  have hordG : ∀ i, FieldModel.modulus F • gen i = 0 := fun i => hKey.order_dvd _
  have hordH : FieldModel.modulus F • C.toG (C.ckH ck) = 0 := hKey.order_dvd _
  have hW0G :
      C.toG (C.rnifsOps.instCommW U1) + FieldModel.toNat r0 • C.toG (C.stdCommW u2) =
        (∑ i ∈ Finset.range wLen, FieldModel.toNat (wOut0.W.getD i 0) • gen i) +
        FieldModel.toNat wOut0.rW • C.toG (C.ckH ck) := by
    rw [← hrf0.2.2.1, hW0c, hKey.commitBlindedAffine_toG wOut0.W wOut0.rW (hW0sz ▸ hWck), hW0sz]
  have hW1G :
      C.toG (C.rnifsOps.instCommW U1) + FieldModel.toNat r1 • C.toG (C.stdCommW u2) =
        (∑ i ∈ Finset.range wLen, FieldModel.toNat (wOut1.W.getD i 0) • gen i) +
        FieldModel.toNat wOut1.rW • C.toG (C.ckH ck) := by
    rw [← hrf1.2.2.1, hW1c, hKey.commitBlindedAffine_toG wOut1.W wOut1.rW (hW1sz ▸ hWck), hW1sz]
  have ⟨hU1WG, hu2WG⟩ := pedersen_extract_two_challenges_rnifs hKey.order_dvd gen (C.toG (C.ckH ck))
    (C.toG (C.rnifsOps.instCommW U1)) (C.toG (C.stdCommW u2)) h01 hW0sz hW1sz hW0G hW1G
  have hw1sz : w1Vec.size = wLen := extractVec2_fst_size ..
  have hw2sz : w2Vec.size = wLen := extractVec2_snd_size ..
  have he1sz : e1Vec.size = eLen := extractVec2_fst_size ..
  have htsz : tVec.size = eLen := extractVec2_snd_size ..
  have hU1Wc : C.rnifsOps.instCommW U1 = C.commitBlindedAffine ck w1Vec rW1 :=
    C.toG_injective hU1W (hKey.commitBlindedAffine_isOnCurve w1Vec rW1 (hw1sz ▸ hWck))
      (by rw [hU1WG, hKey.commitBlindedAffine_toG w1Vec rW1 (hw1sz ▸ hWck), hw1sz])
  have hu2Wc : C.stdCommW u2 = C.commitBlindedAffine ck w2Vec rW2 :=
    C.toG_injective hu2W (hKey.commitBlindedAffine_isOnCurve w2Vec rW2 (hw2sz ▸ hWck))
      (by rw [hu2WG, hKey.commitBlindedAffine_toG w2Vec rW2 (hw2sz ▸ hWck), hw2sz])
  have hE0G :
      C.toG (C.rnifsOps.instCommE U1) + FieldModel.toNat r0 • C.toG commT =
        (∑ i ∈ Finset.range eLen, FieldModel.toNat (wOut0.E.getD i 0) • gen i) +
        FieldModel.toNat wOut0.rE • C.toG (C.ckH ck) := by
    rw [← hrf0.2.2.2.1, hE0c, hKey.commitBlindedAffine_toG wOut0.E wOut0.rE (hE0sz ▸ hEck), hE0sz]
  have hE1G :
      C.toG (C.rnifsOps.instCommE U1) + FieldModel.toNat r1 • C.toG commT =
        (∑ i ∈ Finset.range eLen, FieldModel.toNat (wOut1.E.getD i 0) • gen i) +
        FieldModel.toNat wOut1.rE • C.toG (C.ckH ck) := by
    rw [← hrf1.2.2.2.1, hE1c, hKey.commitBlindedAffine_toG wOut1.E wOut1.rE (hE1sz ▸ hEck), hE1sz]
  have ⟨hU1EG, hTG⟩ := pedersen_extract_two_challenges_rnifs hKey.order_dvd gen (C.toG (C.ckH ck))
    (C.toG (C.rnifsOps.instCommE U1)) (C.toG commT) h01 hE0sz hE1sz hE0G hE1G
  have hU1Ec : C.rnifsOps.instCommE U1 = C.commitBlindedAffine ck e1Vec rE1 :=
    C.toG_injective hU1E (hKey.commitBlindedAffine_isOnCurve e1Vec rE1 (he1sz ▸ hEck))
      (by rw [hU1EG, hKey.commitBlindedAffine_toG e1Vec rE1 (he1sz ▸ hEck), he1sz])
  have hTc : commT = C.commitBlindedAffine ck tVec rT :=
    C.toG_injective hpT (hKey.commitBlindedAffine_isOnCurve tVec rT (htsz ▸ hEck))
      (by rw [hTG, hKey.commitBlindedAffine_toG tVec rT (htsz ▸ hEck), htsz])
  let W1 : RelaxedR1CSWitness F := { W := w1Vec, E := e1Vec, rW := rW1, rE := rE1 }
  let W2 : R1CSWitness F := { W := w2Vec, rW := rW2 }
  have hfold_comm := fun r => CommitmentModel.fold_preserves_commitments (C := C) hKey
    (U1 := U1) (u2 := u2) (W1 := W1) (w2 := W2) (T := tVec) (commT := commT) (rT := rT) (r := r)
    (hw1sz.trans hw2sz.symm) (he1sz.trans htsz.symm) (hw1sz ▸ hWck) (he1sz ▸ hEck)
    hU1Wc hU1Ec hu2Wc hTc
  have hfold_spec : ∀ r, (W1.fold W2 tVec rT r).W = vecAddScaled w1Vec w2Vec r ∧
      (W1.fold W2 tVec rT r).E = vecAddScaled e1Vec tVec r ∧
      (W1.fold W2 tVec rT r).rW = rW1 + r * rW2 ∧
      (W1.fold W2 tVec rT r).rE = rE1 + r * rT := by
    intro r
    unfold RelaxedR1CSWitness.fold
    split <;> exact ⟨rfl, rfl, rfl, rfl⟩
  have hsatFold0 : CommitmentModel.SatRelaxedAt (C := C) wLen eLen shape ck
      (C.relFold U1 u2 commT r0) (W1.fold W2 tVec rT r0) := by
    have hfw : (W1.fold W2 tVec rT r0).W = wOut0.W := by
      rw [(hfold_spec r0).1]; exact extractVec2_eval0 h01 hW0sz
    have hfe : (W1.fold W2 tVec rT r0).E = wOut0.E := by
      rw [(hfold_spec r0).2.1]; exact extractVec2_eval0 h01 hE0sz
    exact ⟨hlen, haux, hcons, by rw [hfw, hW0sz], by rw [hfe, hE0sz],
      by rw [hfw, hfe]; exact hsat0, (hfold_comm r0).1, (hfold_comm r0).2⟩
  have hsatFold1 : CommitmentModel.SatRelaxedAt (C := C) wLen eLen shape ck
      (C.relFold U1 u2 commT r1) (W1.fold W2 tVec rT r1) := by
    have hfw : (W1.fold W2 tVec rT r1).W = wOut1.W := by
      rw [(hfold_spec r1).1]; exact extractVec2_eval1 h01 hW1sz
    have hfe : (W1.fold W2 tVec rT r1).E = wOut1.E := by
      rw [(hfold_spec r1).2.1]; exact extractVec2_eval1 h01 hE1sz
    exact ⟨hlen, haux, hcons, by rw [hfw, hW1sz], by rw [hfe, hE1sz],
      by rw [hfw, hfe]; exact hsat1, (hfold_comm r1).1, (hfold_comm r1).2⟩
  let expW2 := vecAddScaled w1Vec w2Vec r2
  let expRW2 := rW1 + r2 * rW2
  let expE2 := vecAddScaled e1Vec tVec r2
  let expRE2 := rE1 + r2 * rT
  have hexpW2sz : expW2.size = wLen := by simp [expW2, vecAddScaled_size, hw1sz, hw2sz]
  have hexpE2sz : expE2.size = eLen := by simp [expE2, vecAddScaled_size, he1sz, htsz]
  have hcommW2_eq : C.commitBlindedAffine ck wOut2.W wOut2.rW = C.commitBlindedAffine ck expW2 expRW2 := by
    rw [← hW2c, (hfold_comm r2).1, (hfold_spec r2).1, (hfold_spec r2).2.2.1]
  have hcommE2_eq : C.commitBlindedAffine ck wOut2.E wOut2.rE = C.commitBlindedAffine ck expE2 expRE2 := by
    rw [← hE2c, (hfold_comm r2).2, (hfold_spec r2).2.1, (hfold_spec r2).2.2.2]
  unfold nifsScalarExtract3
  dsimp only
  split_ifs with hWdiff hEdiff
  · exact pedersenOpeningDiff_dlr_of_commit_eq hKey hlen
      (le_trans (le_of_eq hW2sz) (le_max_left _ _))
      (le_trans (le_of_eq hexpW2sz) (le_max_left _ _)) hcommW2_eq hWdiff
  · exact pedersenOpeningDiff_dlr_of_commit_eq hKey hlen
      (le_trans (le_of_eq hE2sz) (le_max_right _ _))
      (le_trans (le_of_eq hexpE2sz) (le_max_right _ _)) hcommE2_eq hEdiff
  · have hWfalse : ((List.finRange (max wLen eLen)).any
        (fun i => wOut2.W.getD i.val 0 != expW2.getD i.val 0) || wOut2.rW != expRW2) = false :=
      Bool.eq_false_iff.mpr hWdiff
    have hEfalse : ((List.finRange (max wLen eLen)).any
        (fun i => wOut2.E.getD i.val 0 != expE2.getD i.val 0) || wOut2.rE != expRE2) = false :=
      Bool.eq_false_iff.mpr hEdiff
    have hWeq : wOut2.W = expW2 := by
      refine Array.ext (hW2sz.trans hexpW2sz.symm) fun i hi1 hi2 => ?_
      have hiMax : i < max wLen eLen := lt_of_lt_of_le (hW2sz ▸ hi1) (le_max_left _ _)
      simp only [Bool.or_eq_false_iff, List.any_eq_false] at hWfalse
      have heq : (wOut2.W.getD i 0 != expW2.getD i 0) = false := by
        simpa using hWfalse.1 ⟨i, hiMax⟩ (List.mem_finRange _)
      rw [bne_eq_false_iff_eq, ArrayLemmas.array_getD_eq_getElem _ _ _ hi1,
        ArrayLemmas.array_getD_eq_getElem _ _ _ hi2] at heq
      exact heq
    have hEeq : wOut2.E = expE2 := by
      refine Array.ext (hE2sz.trans hexpE2sz.symm) fun i hi1 hi2 => ?_
      have hiMax : i < max wLen eLen := lt_of_lt_of_le (hE2sz ▸ hi1) (le_max_right _ _)
      simp only [Bool.or_eq_false_iff, List.any_eq_false] at hEfalse
      have heq : (wOut2.E.getD i 0 != expE2.getD i 0) = false := by
        simpa using hEfalse.1 ⟨i, hiMax⟩ (List.mem_finRange _)
      rw [bne_eq_false_iff_eq, ArrayLemmas.array_getD_eq_getElem _ _ _ hi1,
        ArrayLemmas.array_getD_eq_getElem _ _ _ hi2] at heq
      exact heq
    have hsatFold2 : CommitmentModel.SatRelaxedAt (C := C) wLen eLen shape ck
        (C.relFold U1 u2 commT r2) (W1.fold W2 tVec rT r2) := by
      refine ⟨hlen, haux, hcons, by rw [(hfold_spec r2).1]; exact hexpW2sz,
        by rw [(hfold_spec r2).2.1]; exact hexpE2sz, ?_,
        (hfold_comm r2).1, (hfold_comm r2).2⟩
      rw [(hfold_spec r2).1, (hfold_spec r2).2.1]
      change shape.SatRelaxedConstraints (expW2.extract 0 shape.numAux)
        (expE2.extract 0 shape.numCons) _ _
      rwa [← hWeq, ← hEeq]
    have hext := CommitmentModel.extract_std_of_three_challenges_folded (C := C) hKey shape
      wLen eLen hU1W hU1E hu2W hpT hw1sz hw2sz he1sz htsz hX1 hX2 h01 h02 h12
      hsatFold0 hsatFold1 hsatFold2
    exact ⟨hext.1, hext.2.1⟩

private lemma oneRound_weighted_collect_bounds {W : Type} (n : Nat)
    (w : Fin (n + 1) → ℝ≥0∞) (wMax wMul : ℝ≥0∞)
    (hwMax : ∀ c, w c ≤ wMax) (hwMul : ∀ c, w c ≤ wMul / (n + 1 : ℝ≥0∞))
    (child : Fin (n + 1) → ProbComp (Option W × Nat))
    (hcost1 : ∀ c z, z ∈ support (child c) → z.2 = 1) :
    let coll : Fin (n + 1) → ProbComp (List W × Nat) := fun c0 =>
      (Rewinding.collectChildren (fun m => StateT.lift $[0..m])
        (Rewinding.chargedChild child) 2 ((List.finRange (n + 1)).erase c0)).run 0
    (∑ c0 : Fin (n + 1), w c0 *
      Pr{let z ← child c0}[z.1.isSome] * Rewinding.expectedCalls (coll c0)) ≤ 2 * wMul ∧
    (∑ c0 : Fin (n + 1), w c0 *
      Pr{let z ← child c0}[z.1.isSome] *
        (1 - Pr{let t ← coll c0}[t.1.length = 2])) ≤ 2 * wMax := by
  intro coll
  let : MeasurableSpace (Option W × Nat) := ⊤
  let : MeasurableSpace (List W × Nat) := ⊤
  let : MeasurableSpace (Fin (n + 1)) := ⊤
  let pool := List.finRange (n + 1)
  have hpool_len : pool.length = n + 1 := List.length_finRange
  have hchild_exp : ∀ c : Fin (n + 1), Rewinding.expectedCalls (child c) = 1 := by
    intro c
    rw [Rewinding.expectedCalls_eq_lintegral_counter, lintegral_evalDist_map_of_discrete]
    have h1 : ∀ z ∈ support (child c), (z.2 : ℝ≥0∞) = 1 := fun z hz => by
      rw [hcost1 c z hz]; simp
    have hae : (fun z : Option W × Nat => (z.2 : ℝ≥0∞)) =ᵐ[𝒟[child c]] fun _ => 1 :=
      evalDist.ae_of_forall_mem_support _ _ MeasurableSet.of_discrete h1
    rw [MeasureTheory.lintegral_congr_ae hae, MeasureTheory.lintegral_const,
      evalDist_apply_univ_eq_one, mul_one]
  have hstep := thresholdChildren_run_step_local ProbComp.uniformFin
    (Rewinding.chargedChild child) 2 pool n hpool_len 0
  have hpool_get : ∀ i : Fin (n + 1), pool[(i : Nat)]'(by omega) = i := fun i =>
    List.getElem_finRange (by simpa [pool] using i.isLt)
  have herase : ∀ i : Fin (n + 1),
      pool.eraseIdx (i : Nat) = pool.erase (pool[(i : Nat)]'(by omega)) := fun i => by
    rw [hpool_get i, ← List.idxOf_finRange i]
    exact List.eraseIdx_idxOf_eq_erase i pool
  have hplen : (pool.length : ℝ≥0∞) = (n + 1 : ℝ≥0∞) := by
    rw [hpool_len]; push_cast; rfl
  have hne0 : (n + 1 : ℝ≥0∞) ≠ 0 := by simp
  have hnet : (n + 1 : ℝ≥0∞) ≠ ⊤ := by finiteness
  have hthresh_cost :
      Rewinding.expectedCalls
        ((Rewinding.thresholdChildren (fun m => StateT.lift $[0..m])
          (Rewinding.chargedChild child) 3 pool).run 0) ≤ 3 := by
    refine (Rewinding.expectedCalls_thresholdChildren child 3 pool).trans ?_
    have hsum : (pool.map fun c => Rewinding.expectedCalls (child c)).sum = (n + 1 : ℝ≥0∞) := by
      have hmap : (pool.map fun c => Rewinding.expectedCalls (child c)) =
          List.replicate (n + 1) (1 : ℝ≥0∞) := by
        refine List.ext_getElem (by simp [pool]) fun k hk1 hk2 => ?_
        simp [hchild_exp]
      rw [hmap, List.sum_replicate, nsmul_eq_mul, mul_one]; push_cast; rfl
    rw [hsum, hplen, ENNReal.mul_div_cancel_right hne0 hnet]
    norm_num
  have hlen_erase : ∀ i : Fin (n + 1), (pool.eraseIdx (i : Nat)).length = n := fun i => by
    have hi : (i : Nat) < pool.length := by rw [hpool_len]; exact i.isLt
    rw [List.length_eraseIdx_of_lt hi, hpool_len]; omega
  have hexp_split :
      Rewinding.expectedCalls
        ((Rewinding.thresholdChildren (fun m => StateT.lift $[0..m])
          (Rewinding.chargedChild child) 3 pool).run 0) =
      1 + (∑ c0 : Fin (n + 1),
        Pr{let z ← child c0}[z.1.isSome] * Rewinding.expectedCalls (coll c0)) /
        (n + 1 : ℝ≥0∞) := by
    rw [hstep]
    rw [Rewinding.expectedCalls_bind, ProbComp.lintegral_evalDist_uniformFin]
    have hinner : ∀ i : Fin (n + 1),
        Rewinding.expectedCalls
          ((Rewinding.chargedChild child (pool[(i : Nat)]'(by omega))).run 0 >>= fun z =>
            match z.1 with
            | none => pure (none, z.2)
            | some w => (fun t : List W × Nat =>
                (if t.1.length = 2 then some (w :: t.1) else none, t.2)) <$>
              (Rewinding.collectChildren (fun m => StateT.lift $[0..m])
                (Rewinding.chargedChild child) 2 (pool.eraseIdx i)).run z.2) =
        1 + Pr{let z ← child i}[z.1.isSome] * Rewinding.expectedCalls (coll i) := by
      intro i
      rw [hpool_get i]
      simp only [Rewinding.chargedChild, StateT.run_mk, Nat.zero_add, bind_map_left]
      rw [Rewinding.expectedCalls_bind]
      have hterm : ∀ z ∈ support (child i),
          Rewinding.expectedCalls (match z.1 with
            | none => pure (none, z.2)
            | some w => (fun t : List W × Nat =>
                (if t.1.length = 2 then some (w :: t.1) else none, t.2)) <$>
              (Rewinding.collectChildren (fun m => StateT.lift $[0..m])
                (Rewinding.chargedChild child) 2 (pool.eraseIdx i)).run z.2) =
          1 + (if z.1.isSome then Rewinding.expectedCalls (coll i) else 0) := by
        intro z hz
        have hz2 : z.2 = 1 := hcost1 i z hz
        cases hopt : z.1 with
        | none =>
            simp [Rewinding.expectedCalls_pure, hz2]
        | some w =>
            simp only [Option.isSome_some, ↓reduceIte]
            rw [Rewinding.expectedCalls_map_output (g := fun xs : List W =>
                if xs.length = 2 then some (w :: xs) else none),
              collectChildren_run_add ProbComp.uniformFin child n 2 (pool.eraseIdx (i : Nat))
                (hlen_erase i) z.2]
            have heq_erase : pool.eraseIdx (i : Nat) = pool.erase i := by
              rw [herase i, hpool_get i]
            rw [heq_erase]
            have hadd_comm :
                (fun t : List W × Nat => (t.1, z.2 + t.2)) =
                (fun t : List W × Nat => (t.1, t.2 + z.2)) := by
              funext t; simp [Nat.add_comm]
            rw [hadd_comm, expectedCalls_map_add_const, hz2, add_comm]
            simp [coll, pool]
      have hae := evalDist.ae_of_forall_mem_support (child i) _ MeasurableSet.of_discrete hterm
      rw [MeasureTheory.lintegral_congr_ae hae,
        MeasureTheory.lintegral_add_left measurable_const, MeasureTheory.lintegral_const,
        evalDist_apply_univ_eq_one, mul_one]
      congr 1
      rw [prEvent_eq_evalDist_of_discrete]
      have hind :
          (fun z : Option W × Nat =>
            if z.1.isSome then Rewinding.expectedCalls (coll i) else 0) =
          Set.indicator {z : Option W × Nat | z.1.isSome}
            (fun _ => Rewinding.expectedCalls (coll i)) := by
        ext z
        simp [Set.indicator]
      rw [hind, MeasureTheory.lintegral_indicator_const MeasurableSet.of_discrete, mul_comm]
    trans (∑ i : Fin (n + 1), (1 + Pr{let z ← child i}[z.1.isSome] * Rewinding.expectedCalls (coll i))) / (n + 1 : ℝ≥0∞)
    · congr 1; exact Finset.sum_congr rfl fun i _ => hinner i
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      mul_one, div_eq_mul_inv, add_mul]
    have hnat : ((n + 1 : Nat) : ℝ≥0∞) = (n + 1 : ℝ≥0∞) := by push_cast; rfl
    rw [hnat, ENNReal.mul_inv_cancel hne0 hnet, ← div_eq_mul_inv]
  have hsum_exp_div_le :
      (∑ c0 : Fin (n + 1),
        Pr{let z ← child c0}[z.1.isSome] * Rewinding.expectedCalls (coll c0)) /
        (n + 1 : ℝ≥0∞) ≤ 2 := by
    have hle : 1 + (∑ c0 : Fin (n + 1),
        Pr{let z ← child c0}[z.1.isSome] * Rewinding.expectedCalls (coll c0)) /
        (n + 1 : ℝ≥0∞) ≤ 1 + 2 := by
      rw [← hexp_split]; exact hthresh_cost.trans_eq (by norm_num)
    exact (ENNReal.add_le_add_iff_left (by norm_num)).mp hle
  have hcost_bound :
      (∑ c0 : Fin (n + 1), w c0 *
        Pr{let z ← child c0}[z.1.isSome] * Rewinding.expectedCalls (coll c0)) ≤ 2 * wMul := by
    calc
      ∑ c0 : Fin (n + 1), w c0 *
          Pr{let z ← child c0}[z.1.isSome] * Rewinding.expectedCalls (coll c0)
        ≤ ∑ c0 : Fin (n + 1), (wMul / (n + 1 : ℝ≥0∞)) *
            (Pr{let z ← child c0}[z.1.isSome] * Rewinding.expectedCalls (coll c0)) := by
            refine Finset.sum_le_sum fun c0 _ => ?_
            rw [mul_assoc]
            gcongr
            exact hwMul c0
      _ = wMul * ((∑ c0 : Fin (n + 1),
            Pr{let z ← child c0}[z.1.isSome] * Rewinding.expectedCalls (coll c0)) /
            (n + 1 : ℝ≥0∞)) := by
            rw [← Finset.mul_sum, div_eq_mul_inv, div_eq_mul_inv]; ring
      _ ≤ wMul * 2 := by gcongr
      _ = 2 * wMul := mul_comm _ _
  have hsucc_scaled := Rewinding.thresholdChildren_success_scaled child 3 pool (by omega)
  have hsucc_split :
      Pr{let z ← (Rewinding.thresholdChildren (fun m => StateT.lift $[0..m])
          (Rewinding.chargedChild child) 3 pool).run 0}[z.1.isSome] =
      (∑ c0 : Fin (n + 1),
        Pr{let z ← child c0}[z.1.isSome] * Pr{let t ← coll c0}[t.1.length = 2]) /
        (n + 1 : ℝ≥0∞) := by
    rw [hstep]
    let : MeasurableSpace (Fin (n + 1)) := ⊤
    let : MeasurableSpace (Option W × Nat) := ⊤
    rw [prEvent_bind_eq_lintegral_of_discrete, ProbComp.lintegral_evalDist_uniformFin]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hpool_get i]
    simp only [Rewinding.chargedChild, StateT.run_mk, Nat.zero_add, bind_map_left]
    rw [prEvent_bind_eq_lintegral_of_discrete]
    trans (∫⁻ z : Option W × Nat,
        (if z.1.isSome then Pr{let t ← coll i}[t.1.length = 2] else 0) ∂𝒟[child i])
    · refine MeasureTheory.lintegral_congr_ae (Filter.Eventually.of_forall fun z => ?_)
      cases hopt : z.1 with
      | none => simp [hopt]
      | some w =>
          simp only [hopt, Option.isSome_some, ↓reduceIte]
          rw [collectChildren_run_add ProbComp.uniformFin child n 2 (pool.eraseIdx (i : Nat))
              (hlen_erase i) z.2,
            herase i, hpool_get i]
          dsimp only [coll, pool]
          simp only [Functor.map_map]
          refine congrArg prEvent (congrArg (· <$> _) (funext fun t => ?_))
          by_cases h2 : t.1.length = 2 <;> simp [h2]
    have hind :
        (fun z : Option W × Nat =>
          if z.1.isSome then Pr{let t ← coll i}[t.1.length = 2] else 0) =
        Set.indicator {z : Option W × Nat | z.1.isSome}
          (fun _ => Pr{let t ← coll i}[t.1.length = 2]) := by
      ext z; simp [Set.indicator]
    rw [hind, MeasureTheory.lintegral_indicator_const MeasurableSet.of_discrete,
      ← prEvent_eq_evalDist_of_discrete, mul_comm]
  have hmap_sum :
      (pool.map fun c => Pr{let z ← child c}[z.1.isSome]).sum =
        ∑ c0 : Fin (n + 1), Pr{let z ← child c0}[z.1.isSome] := by
    change ((List.finRange (n + 1)).map fun c => Pr{let z ← child c}[z.1.isSome]).sum = _
    rw [← List.ofFn_eq_map, List.sum_ofFn]
  have havg_le :
      (∑ c0 : Fin (n + 1), Pr{let z ← child c0}[z.1.isSome]) / (n + 1 : ℝ≥0∞) ≤
        2 / (n + 1 : ℝ≥0∞) +
        (∑ c0 : Fin (n + 1),
          Pr{let z ← child c0}[z.1.isSome] * Pr{let t ← coll c0}[t.1.length = 2]) /
          (n + 1 : ℝ≥0∞) := by
    rw [← hplen, ← hmap_sum]
    refine hsucc_scaled.trans ?_
    rw [hsucc_split, hplen]
    norm_num
    gcongr
    exact mul_le_of_le_one_left' tsub_le_self
  have hsum_le :
      ∑ c0 : Fin (n + 1), Pr{let z ← child c0}[z.1.isSome] ≤
        2 + ∑ c0 : Fin (n + 1),
          Pr{let z ← child c0}[z.1.isSome] * Pr{let t ← coll c0}[t.1.length = 2] := by
    have hm : ((∑ c0 : Fin (n + 1), Pr{let z ← child c0}[z.1.isSome]) / (n + 1 : ℝ≥0∞)) *
          (n + 1 : ℝ≥0∞) ≤
        (2 / (n + 1 : ℝ≥0∞) +
          (∑ c0 : Fin (n + 1),
            Pr{let z ← child c0}[z.1.isSome] * Pr{let t ← coll c0}[t.1.length = 2]) /
            (n + 1 : ℝ≥0∞)) * (n + 1 : ℝ≥0∞) := by
      gcongr
    rwa [ENNReal.div_mul_cancel hne0 hnet, add_mul,
      ENNReal.div_mul_cancel hne0 hnet, ENNReal.div_mul_cancel hne0 hnet] at hm
  have hsum_decomp :
      ∑ c0 : Fin (n + 1), Pr{let z ← child c0}[z.1.isSome] =
        (∑ c0 : Fin (n + 1),
          Pr{let z ← child c0}[z.1.isSome] * Pr{let t ← coll c0}[t.1.length = 2]) +
        (∑ c0 : Fin (n + 1),
          Pr{let z ← child c0}[z.1.isSome] * (1 - Pr{let t ← coll c0}[t.1.length = 2])) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun c0 _ => ?_
    have hle1 : Pr{let t ← coll c0}[t.1.length = 2] ≤ 1 := prEvent_le_one _
    rw [← mul_add, add_tsub_cancel_of_le hle1, mul_one]
  have hfin_sum :
      ∑ c0 : Fin (n + 1),
        Pr{let z ← child c0}[z.1.isSome] * Pr{let t ← coll c0}[t.1.length = 2] ≠ ⊤ := by
    refine ne_of_lt (lt_of_le_of_lt (Finset.sum_le_sum fun c0 _ =>
      mul_le_one' (prEvent_le_one _) (prEvent_le_one _)) ?_)
    simp [ENNReal.natCast_lt_top]
  have hsub_le :
      ∑ c0 : Fin (n + 1),
        Pr{let z ← child c0}[z.1.isSome] * (1 - Pr{let t ← coll c0}[t.1.length = 2]) ≤ 2 := by
    rw [hsum_decomp, add_comm 2 _] at hsum_le
    exact (ENNReal.add_le_add_iff_left hfin_sum).mp hsum_le
  have hfail_bound :
      (∑ c0 : Fin (n + 1), w c0 *
        Pr{let z ← child c0}[z.1.isSome] *
          (1 - Pr{let t ← coll c0}[t.1.length = 2])) ≤ 2 * wMax := by
    calc
      ∑ c0 : Fin (n + 1), w c0 *
          Pr{let z ← child c0}[z.1.isSome] * (1 - Pr{let t ← coll c0}[t.1.length = 2])
        ≤ ∑ c0 : Fin (n + 1), wMax *
            (Pr{let z ← child c0}[z.1.isSome] * (1 - Pr{let t ← coll c0}[t.1.length = 2])) := by
            refine Finset.sum_le_sum fun c0 _ => ?_
            rw [mul_assoc]
            gcongr
            exact hwMax c0
      _ = wMax * ∑ c0 : Fin (n + 1),
            Pr{let z ← child c0}[z.1.isSome] * (1 - Pr{let t ← coll c0}[t.1.length = 2]) := by
            rw [← Finset.mul_sum]
      _ ≤ wMax * 2 := by gcongr
      _ = 2 * wMax := mul_comm _ _
  exact ⟨hcost_bound, hfail_bound⟩

private def truncFiberSize (M N : Nat) (c : Fin N) : Nat :=
  (M - 1 - c.val) / N + 1

private def sampleTruncFiber (F_base : Type) [FieldModel F_base] (N : Nat)
    (c : Fin N) : OracleComp unifSpec F_base := do
  let k ← $[0..(truncFiberSize (FieldModel.modulus F_base) N c - 1)]
  pure (((c.val + k.val * N : Nat) : F_base))

private lemma sampleTruncFiber_mod {F_base : Type} [FieldModel F_base] (N : Nat)
    (hNM : N < FieldModel.modulus F_base) (c : Fin N) :
    ∀ a ∈ support (sampleTruncFiber F_base N c),
      (FieldModel.toNat a) % N = c.val := by
  intro a ha
  simp only [sampleTruncFiber, mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at ha
  obtain ⟨k, _, rfl⟩ := ha
  have hk_lt : k.val < truncFiberSize (FieldModel.modulus F_base) N c := by
    simpa [truncFiberSize] using k.isLt
  have hk_le : k.val ≤ (FieldModel.modulus F_base - 1 - c.val) / N := by
    simp only [truncFiberSize] at hk_lt; omega
  have hmul : k.val * N ≤ FieldModel.modulus F_base - 1 - c.val :=
    Nat.le_div_iff_mul_le (Nat.zero_lt_of_lt c.isLt) |>.mp hk_le
  have hltM : c.val + k.val * N < FieldModel.modulus F_base := by omega
  rw [FieldModel.toNat_natCast_of_lt hltM, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt c.isLt]

private lemma truncFiberSize_le {M N : Nat} (hNM : N < M) (hN : 0 < N) (c : Fin N) :
    (truncFiberSize M N c : ℝ≥0∞) / (M : ℝ≥0∞) ≤
      1 / (N : ℝ≥0∞) + 1 / (M : ℝ≥0∞) ∧
    (truncFiberSize M N c : ℝ≥0∞) / (M : ℝ≥0∞) ≤ 2 / (N : ℝ≥0∞) := by
  have hdiv_le : truncFiberSize M N c ≤ M / N + 1 := by
    simp only [truncFiberSize]
    exact Nat.add_le_add_right (Nat.div_le_div_right (by omega)) 1
  have hM0 : (M : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hMt : (M : ℝ≥0∞) ≠ ⊤ := by finiteness
  have hN0 : (N : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hNt : (N : ℝ≥0∞) ≠ ⊤ := by finiteness
  have hq : ((M / N : Nat) : ℝ≥0∞) / (M : ℝ≥0∞) ≤ 1 / (N : ℝ≥0∞) := by
    calc
      ((M / N : Nat) : ℝ≥0∞) / (M : ℝ≥0∞)
        = (((M / N : Nat) : ℝ≥0∞) / (M : ℝ≥0∞)) * ((N : ℝ≥0∞) / (N : ℝ≥0∞)) := by
            rw [ENNReal.div_self hN0 hNt, mul_one]
      _ = (((M / N : Nat) * N : Nat) : ℝ≥0∞) * ((M : ℝ≥0∞)⁻¹ * (N : ℝ≥0∞)⁻¹) := by
            push_cast; simp only [div_eq_mul_inv]; ring
      _ ≤ (M : ℝ≥0∞) * ((M : ℝ≥0∞)⁻¹ * (N : ℝ≥0∞)⁻¹) := by
            gcongr; exact_mod_cast Nat.div_mul_le_self M N
      _ = ((M : ℝ≥0∞) * (M : ℝ≥0∞)⁻¹) * (N : ℝ≥0∞)⁻¹ := by ring
      _ = 1 / (N : ℝ≥0∞) := by
            rw [ENNReal.mul_inv_cancel hM0 hMt, one_mul, one_div]
  have h1 : (truncFiberSize M N c : ℝ≥0∞) / (M : ℝ≥0∞) ≤ 1 / (N : ℝ≥0∞) + 1 / (M : ℝ≥0∞) := by
    calc
      (truncFiberSize M N c : ℝ≥0∞) / (M : ℝ≥0∞)
        ≤ ((M / N + 1 : Nat) : ℝ≥0∞) / (M : ℝ≥0∞) := by gcongr
      _ = ((M / N : Nat) : ℝ≥0∞) / (M : ℝ≥0∞) + 1 / (M : ℝ≥0∞) := by
            push_cast; simp only [div_eq_mul_inv]; ring
      _ ≤ 1 / (N : ℝ≥0∞) + 1 / (M : ℝ≥0∞) := by gcongr
  have hNM_le : 1 / (M : ℝ≥0∞) ≤ 1 / (N : ℝ≥0∞) := by gcongr
  have h2 : (truncFiberSize M N c : ℝ≥0∞) / (M : ℝ≥0∞) ≤ 2 / (N : ℝ≥0∞) := by
    calc
      (truncFiberSize M N c : ℝ≥0∞) / (M : ℝ≥0∞)
        ≤ 1 / (N : ℝ≥0∞) + 1 / (M : ℝ≥0∞) := h1
      _ ≤ 1 / (N : ℝ≥0∞) + 1 / (N : ℝ≥0∞) := by gcongr
      _ = 2 / (N : ℝ≥0∞) := by simp only [div_eq_mul_inv]; ring
  exact ⟨h1, h2⟩

private def truncFiberEquiv (F_base : Type) [FieldModel F_base] (N : Nat)
    (hN : 0 < N) (hNM : N < FieldModel.modulus F_base) :
    (Σ c : Fin N, Fin (truncFiberSize (FieldModel.modulus F_base) N c)) ≃ F_base where
  toFun p := ((p.1.val + p.2.val * N : Nat) : F_base)
  invFun a :=
    let c : Fin N := ⟨(FieldModel.toNat a) % N, Nat.mod_lt _ hN⟩
    have ha : FieldModel.toNat a < FieldModel.modulus F_base := FieldModel.toNat_lt a
    have hk : (FieldModel.toNat a) / N <
        truncFiberSize (FieldModel.modulus F_base) N c := by
      simp only [truncFiberSize, c]
      have hrem : FieldModel.toNat a % N < N := Nat.mod_lt _ hN
      have hq : (FieldModel.toNat a / N) * N + FieldModel.toNat a % N = FieldModel.toNat a := by
        rw [Nat.mul_comm]; exact Nat.div_add_mod _ _
      have hmul : (FieldModel.toNat a / N) * N ≤
          FieldModel.modulus F_base - 1 - (FieldModel.toNat a % N) := by omega
      have hle := Nat.le_div_iff_mul_le hN |>.mpr hmul
      omega
    ⟨c, ⟨(FieldModel.toNat a) / N, hk⟩⟩
  left_inv p := by
    rcases p with ⟨c, k⟩
    have hk_lt : k.val < truncFiberSize (FieldModel.modulus F_base) N c := k.isLt
    have hk_le : k.val ≤ (FieldModel.modulus F_base - 1 - c.val) / N := by
      simp only [truncFiberSize] at hk_lt; omega
    have hmul : k.val * N ≤ FieldModel.modulus F_base - 1 - c.val :=
      Nat.le_div_iff_mul_le hN |>.mp hk_le
    have hltM : c.val + k.val * N < FieldModel.modulus F_base := by omega
    have hc : (⟨(FieldModel.toNat (((c.val + k.val * N : Nat) : F_base))) % N,
        Nat.mod_lt _ hN⟩ : Fin N) = c := by
      ext
      simp only [FieldModel.toNat_natCast_of_lt hltM, Nat.add_mul_mod_self_right,
        Nat.mod_eq_of_lt c.isLt]
    have hk_val : FieldModel.toNat (((c.val + k.val * N : Nat) : F_base)) / N = k.val := by
      simp only [FieldModel.toNat_natCast_of_lt hltM, Nat.add_mul_div_right _ _ hN,
        Nat.div_eq_of_lt c.isLt, Nat.zero_add]
    have hfin_heq : ∀ {a b : Nat} (ha : a = b) (x : Fin a) (y : Fin b),
        x.val = y.val → HEq x y := by
      rintro a _ rfl x y h; exact heq_of_eq (Fin.ext h)
    refine Sigma.ext hc ?_
    exact hfin_heq (congrArg (truncFiberSize (FieldModel.modulus F_base) N) hc) _ k hk_val
  right_inv a := by
    dsimp only
    have hdiv : (FieldModel.toNat a) % N + ((FieldModel.toNat a) / N) * N =
        FieldModel.toNat a := by
      rw [Nat.mul_comm, Nat.add_comm]; exact Nat.div_add_mod _ _
    rw [hdiv]
    exact FieldModel.cast_toNat a

private lemma lintegral_uniformSample_fiberMixture (F_base : Type)
    [FieldModel F_base] [SampleableType F_base]
    [MeasurableSpace F_base] [DiscreteMeasurableSpace F_base]
    (N : Nat) (hN : 0 < N) (hNM : N < FieldModel.modulus F_base)
    (f : F_base → ℝ≥0∞) :
    (∫⁻ a, f a ∂𝒟[($ᵗ F_base : ProbComp F_base)]) =
      ∑ c : Fin N, ((truncFiberSize (FieldModel.modulus F_base) N c : ℝ≥0∞) /
        (FieldModel.modulus F_base : ℝ≥0∞)) *
        (∫⁻ a, f a ∂𝒟[sampleTruncFiber F_base N c]) := by
  let : Fintype F_base := Fintype.ofEquiv (Fin (FieldModel.modulus F_base))
    (FieldModel.equivFin (F := F_base))
  have hcard : Fintype.card F_base = FieldModel.modulus F_base := by
    rw [Fintype.card_congr (FieldModel.equivFin (F := F_base)).symm, Fintype.card_fin]
  have hLHS :
      (∫⁻ a, f a ∂𝒟[($ᵗ F_base : ProbComp F_base)]) =
        (∑ a : F_base, f a) / (FieldModel.modulus F_base : ℝ≥0∞) := by
    rw [MeasureTheory.lintegral_fintype]
    simp_rw [SampleableType.evalDist_uniformSample, ProbabilityTheory.uniformOn_univ_apply_singleton,
      hcard, div_eq_mul_inv, ← Finset.sum_mul]
  have hRHS_term : ∀ c : Fin N,
      ((truncFiberSize (FieldModel.modulus F_base) N c : ℝ≥0∞) /
        (FieldModel.modulus F_base : ℝ≥0∞)) *
        (∫⁻ a, f a ∂𝒟[sampleTruncFiber F_base N c]) =
      (∑ k : Fin (truncFiberSize (FieldModel.modulus F_base) N c),
        f (((c.val + k.val * N : Nat) : F_base))) /
        (FieldModel.modulus F_base : ℝ≥0∞) := by
    intro c
    let m := truncFiberSize (FieldModel.modulus F_base) N c
    have hm : 1 ≤ m := by simp [m, truncFiberSize]
    have hm1 : m - 1 + 1 = m := Nat.sub_add_cancel hm
    have hm1_cast : ((m - 1 : Nat) : ℝ≥0∞) + 1 = (m : ℝ≥0∞) := by exact_mod_cast hm1
    have hs : sampleTruncFiber F_base N c =
        (fun k : Fin (m - 1 + 1) => ((c.val + k.val * N : Nat) : F_base)) <$> $[0..(m - 1)] := by
      dsimp only [sampleTruncFiber]
      rw [map_eq_bind_pure_comp]
      rfl
    rw [hs, lintegral_evalDist_map _ Measurable.of_discrete (by fun_prop),
      ProbComp.lintegral_evalDist_uniformFin]
    have hsum_cast :
        (∑ i : Fin (m - 1 + 1), f (((c.val + i.val * N : Nat) : F_base))) =
          ∑ k : Fin m, f (((c.val + k.val * N : Nat) : F_base)) :=
      Fintype.sum_equiv (finCongr hm1) _ _ fun i => rfl
    rw [hsum_cast, hm1_cast]
    have hm0 : (m : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hmt : (m : ℝ≥0∞) ≠ ⊤ := by finiteness
    calc
      ((m : ℝ≥0∞) / (FieldModel.modulus F_base : ℝ≥0∞)) *
          ((∑ k : Fin m, f (((c.val + k.val * N : Nat) : F_base))) / (m : ℝ≥0∞))
        = (∑ k : Fin m, f (((c.val + k.val * N : Nat) : F_base))) /
            (FieldModel.modulus F_base : ℝ≥0∞) * ((m : ℝ≥0∞) / (m : ℝ≥0∞)) := by
            simp only [div_eq_mul_inv]; ring
      _ = _ := by rw [ENNReal.div_self hm0 hmt, mul_one]
  simp_rw [hRHS_term]
  rw [hLHS, div_eq_mul_inv]
  simp_rw [div_eq_mul_inv]
  rw [← Finset.sum_mul]
  congr 1
  rw [← Fintype.sum_equiv (truncFiberEquiv F_base N hN hNM)
    (fun p => f (truncFiberEquiv F_base N hN hNM p)) f (fun _ => rfl), Fintype.sum_sigma]
  rfl

private lemma freezeCoins_pure {ι α : Type} {roSpec : OracleSpec ι}
    (tape : (p : Nat × Nat) → Fin (p.1 + 1)) (x : α) (ctr : Nat → Nat) :
    freezeCoins (roSpec := roSpec) tape (pure x) ctr = pure x := rfl

private lemma freezeCoins_liftRO_query_bind {ι α : Type} {roSpec : OracleSpec ι}
    (tape : (p : Nat × Nat) → Fin (p.1 + 1)) (q : ι)
    (k : roSpec.Range q → OracleComp (unifSpec + roSpec) α) (ctr : Nat → Nat) :
    freezeCoins tape ((liftM (roSpec.query q) : OracleComp (unifSpec + roSpec) _) >>= k) ctr =
      liftM (roSpec.query q) >>= fun v => freezeCoins tape (k v) ctr := rfl

private lemma freezeCoins_bind_pureRO {ι α β : Type} {roSpec : OracleSpec ι}
    (tape : (p : Nat × Nat) → Fin (p.1 + 1))
    (oa : OracleComp (unifSpec + roSpec) α)
    (k : α → OracleComp (unifSpec + roSpec) β)
    (hk : ∀ a c1 c2, freezeCoins tape (k a) c1 = freezeCoins tape (k a) c2) :
    ∀ ctr, freezeCoins tape (oa >>= k) ctr =
      freezeCoins tape oa ctr >>= fun a => freezeCoins tape (k a) ctr := by
  induction oa using OracleComp.inductionOn with
  | pure x =>
      intro ctr
      simp [freezeCoins]
  | query_bind q f ih =>
      intro ctr
      rw [bind_assoc]
      cases q with
      | inl n =>
          have hih := ih (tape (n, ctr n)) (Function.update ctr n (ctr n + 1))
          refine (by simp [freezeCoins] : freezeCoins tape ((do
            let v ← liftM ((unifSpec + roSpec).query (.inl n))
            f v) >>= k) ctr = freezeCoins tape (f (tape (n, ctr n)) >>= k)
              (Function.update ctr n (ctr n + 1))).trans ?_
          refine hih.trans ?_
          have hL :
              freezeCoins tape (liftM ((unifSpec + roSpec).query (.inl n)) >>= f) ctr =
                freezeCoins tape (f (tape (n, ctr n))) (Function.update ctr n (ctr n + 1)) := by
            simp [freezeCoins]
          rw [hL]
          exact bind_congr fun a => hk a _ ctr
      | inr i =>
          have hStep :
              freezeCoins tape (liftM ((unifSpec + roSpec).query (.inr i)) >>= fun v => f v >>= k) ctr =
                liftM (roSpec.query i) >>= fun v => freezeCoins tape (f v >>= k) ctr := by
            simp [freezeCoins]
          have hLeft :
              freezeCoins tape (liftM ((unifSpec + roSpec).query (.inr i)) >>= f) ctr =
                liftM (roSpec.query i) >>= fun v => freezeCoins tape (f v) ctr := by
            simp [freezeCoins]
          rw [hStep, hLeft, bind_assoc]
          refine bind_congr fun v => ?_
          exact ih v ctr

private lemma evalDetSeededRerunSpec_slot_split {ι Ans Full Proj : Type}
    [DecidableEq ι] [SampleableType Ans] {roSpec : OracleSpec ι}
    (projAns : (i : ι) → Ans → roSpec.Range i) (aDef : Ans)
    (progDet : OracleComp roSpec (Option (Full × Proj × List ι))) (Q j : Nat)
    (hrem : OracleComp.IsTotalQueryBound progDet (Q + 1))
    (hj : j ≤ Q) (pref : List Ans) (hpref : pref.length = j) (a' : Ans) :
    evalDetSeededRerunSpec projAns progDet (pref ++ [a']) =ᵈ
      ((fun rest => evalDetPure projAns aDef progDet (pref ++ a' :: rest)) <$>
        sampleList (Q - j)) := by
  refine (evalDetSeededRerunSpec_evalDistEq_evalDetPure projAns aDef progDet (Q + 1) hrem
    (pref ++ [a'])).trans ?_
  have hlenEq : Q + 1 = (Q - j) + (j + 1) := by omega
  have hadd := evalDistEq_sampleList_add (Ans := Ans) (Q - j) (j + 1)
  rw [← hlenEq] at hadd
  refine (hadd.map _).trans ?_
  rw [map_eq_bind_pure_comp, map_eq_bind_pure_comp]
  simp only [Function.comp_def, bind_assoc, pure_bind]
  refine EvalDistEq.bind_congr_of_support (sampleList (Q - j)) fun xs hxs => ?_
  have hxslen : xs.length = Q - j := length_of_mem_support_sampleList (Q - j) xs hxs
  have heq : ∀ ys, evalDetPure projAns aDef progDet ((pref ++ [a']) ++ (xs ++ ys)) =
      evalDetPure projAns aDef progDet (pref ++ a' :: xs) := fun ys => by
    have hap : (pref ++ [a']) ++ (xs ++ ys) = (pref ++ a' :: xs) ++ ys := by simp [List.append_assoc]
    have hlen : 0 + (Q + 1) ≤ (pref ++ a' :: xs).length := by simp [hpref, hxslen]; omega
    simp only [evalDetPure, hap]
    rw [detEval_append_extra projAns aDef progDet (Q + 1) hrem (pref ++ a' :: xs) ys ∅
      (fun _ => none) #[] hlen]
  have hcongr :
      (sampleList (Ans := Ans) (j + 1) >>= fun ys =>
        pure (evalDetPure projAns aDef progDet ((pref ++ [a']) ++ (xs ++ ys)))) =
      (sampleList (Ans := Ans) (j + 1) >>= fun _ =>
        pure (evalDetPure projAns aDef progDet (pref ++ a' :: xs))) := by
    refine bind_congr fun ys => ?_
    rw [heq ys]
  rw [hcongr]
  exact OracleComp.EvalDistEq.bind_const (sampleList (j + 1)) _

private lemma simulateQ_collectChildren_chargedChild {Ans Proj C W : Type}
    (liftCoins : QueryImpl unifSpec (StateT Nat ProbComp))
    (runHandler : QueryImpl (SeededRerunSpec Ans Proj) (StateT Nat ProbComp))
    (hlift : ∀ n, liftCoins n = StateT.lift ($[0..n]))
    (childOC : C → OracleComp (unifSpec + SeededRerunSpec Ans Proj) (Option W))
    (childDet : C → ProbComp (Option W × Nat))
    (hchild : ∀ c count,
      (simulateQ (liftCoins + runHandler) (childOC c)).run count =
        (Rewinding.chargedChild childDet c).run count) :
    ∀ (r : Nat) (pool : List C) (count : Nat),
      (simulateQ (liftCoins + runHandler)
        (Rewinding.collectChildren (fun m => liftM ((unifSpec + SeededRerunSpec Ans Proj).query (.inl m)))
          childOC r pool)).run count =
      (Rewinding.collectChildren (fun m => StateT.lift ($[0..m]))
        (Rewinding.chargedChild childDet) r pool).run count := by
  intro r pool
  induction hlen : pool.length using Nat.strong_induction_on generalizing r pool with
  | ind len ih =>
      intro count
      cases r with
      | zero =>
          simp [StateT.run_pure]
      | succ r =>
          cases pool with
          | nil =>
              simp [StateT.run_pure]
          | cons c cs =>
              rw [Rewinding.collectChildren, Rewinding.collectChildren,
                simulateQ_bind, simulateQ_spec_query, StateT.run_bind, StateT.run_bind]
              have hq : (liftCoins + runHandler) (.inl cs.length) = StateT.lift ($[0..cs.length]) := by
                rw [QueryImpl.add_apply_inl]; exact hlift cs.length
              rw [hq]
              simp only [StateT.run_lift, bind_assoc, pure_bind]
              refine bind_congr fun i => ?_
              rw [simulateQ_bind, StateT.run_bind, StateT.run_bind, hchild]
              refine bind_congr fun z => ?_
              have hlt : ((c :: cs).eraseIdx (i : Nat)).length < len := by
                have hi : (i : Nat) < (c :: cs).length := by simpa using i.isLt
                rw [List.length_eraseIdx_of_lt hi, ← hlen]; omega
              cases hz : z.1 with
              | none =>
                  exact ih _ hlt (r + 1) _ rfl z.2
              | some w =>
                  rw [simulateQ_map, StateT.run_map, StateT.run_map]
                  exact congrArg ((fun t : List W × Nat => (w :: t.1, t.2)) <$> ·)
                    (ih _ hlt r _ rfl z.2)

private lemma collectChildren_evalDistEq {C W : Type}
    (sample : (n : Nat) → ProbComp (Fin (n + 1)))
    (child1 child2 : C → ProbComp (Option W × Nat))
    (hchild : ∀ c, child1 c =ᵈ child2 c) :
    ∀ (r : Nat) (pool : List C) (count : Nat),
      (Rewinding.collectChildren (fun m => StateT.lift (sample m))
        (Rewinding.chargedChild child1) r pool).run count =ᵈ
      (Rewinding.collectChildren (fun m => StateT.lift (sample m))
        (Rewinding.chargedChild child2) r pool).run count := by
  intro r pool
  induction hlen : pool.length using Nat.strong_induction_on generalizing r pool with
  | ind len ih =>
      intro count
      cases r with
      | zero =>
          simp [StateT.run_pure]
      | succ r =>
          cases pool with
          | nil =>
              simp [StateT.run_pure]
          | cons c cs =>
              rw [Rewinding.collectChildren, Rewinding.collectChildren, StateT.run_bind, StateT.run_bind]
              simp only [StateT.run_lift, bind_assoc, pure_bind]
              refine EvalDistEq.bind_right (sample cs.length) fun i => ?_
              rw [StateT.run_bind, StateT.run_bind]
              have hc : (Rewinding.chargedChild child1
                    ((c :: cs)[(i : Nat)]'(by simpa using i.isLt))).run count =ᵈ
                  (Rewinding.chargedChild child2
                    ((c :: cs)[(i : Nat)]'(by simpa using i.isLt))).run count := by
                simp only [Rewinding.chargedChild, StateT.run_mk]
                exact (hchild _).map _
              refine EvalDistEq.bind_congr hc fun z => ?_
              have hlt : ((c :: cs).eraseIdx (i : Nat)).length < len := by
                have hi : (i : Nat) < (c :: cs).length := by simpa using i.isLt
                rw [List.length_eraseIdx_of_lt hi, ← hlen]; omega
              cases hz : z.1 with
              | none => exact ih _ hlt (r + 1) _ rfl z.2
              | some w =>
                  rw [StateT.run_map, StateT.run_map]
                  exact (ih _ hlt r _ rfl z.2).map _

private lemma collectChildren_pairwise_distinct {C W : Type} [DecidableEq C]
    (sample : (n : Nat) → ProbComp (Fin (n + 1)))
    (child : C → ProbComp (Option W × Nat))
    (f : W → C)
    (hf : ∀ c z w, z ∈ support (child c) → z.1 = some w → f w = c) :
    ∀ (r : Nat) (pool : List C) (count : Nat) (t : List W × Nat),
      pool.Nodup →
      t ∈ support ((Rewinding.collectChildren (fun m => StateT.lift (sample m))
        (Rewinding.chargedChild child) r pool).run count) →
      (∀ w ∈ t.1, f w ∈ pool) ∧ (t.1.map f).Nodup := by
  intro r pool
  induction hlen : pool.length using Nat.strong_induction_on generalizing r pool with
  | ind len ih =>
      intro count t hnd ht
      cases r with
      | zero =>
          simp only [Rewinding.collectChildren, StateT.run_pure, support_pure,
            Set.mem_singleton_iff] at ht
          subst ht
          simp
      | succ r =>
          cases pool with
          | nil =>
              simp only [Rewinding.collectChildren, StateT.run_pure, support_pure,
                Set.mem_singleton_iff] at ht
              subst ht
              simp
          | cons c cs =>
              rw [Rewinding.collectChildren, StateT.run_bind] at ht
              simp only [StateT.run_lift, bind_assoc, pure_bind] at ht
              simp only [support_bind, Set.mem_iUnion, exists_prop] at ht
              obtain ⟨i, _, ht1⟩ := ht
              rw [StateT.run_bind] at ht1
              simp only [support_bind, Set.mem_iUnion, exists_prop] at ht1
              obtain ⟨z, hz, ht2⟩ := ht1
              simp only [Rewinding.chargedChild, StateT.run_mk, support_map,
                Set.mem_image, Prod.exists] at hz
              obtain ⟨z01, z02, hz0, rfl⟩ := hz
              have hi : (i : Nat) < (c :: cs).length := by simpa using i.isLt
              have hlt : ((c :: cs).eraseIdx (i : Nat)).length < len := by
                rw [List.length_eraseIdx_of_lt hi, ← hlen]; omega
              have hnd' : ((c :: cs).eraseIdx (i : Nat)).Nodup :=
                hnd.sublist (List.eraseIdx_sublist _ _)
              cases hz1 : z01 with
              | none =>
                  simp only [hz1] at ht2
                  obtain ⟨hmem, hnd_t⟩ := ih _ hlt (r + 1) _ rfl _ t hnd' ht2
                  exact ⟨fun w hw => List.eraseIdx_subset (hmem w hw), hnd_t⟩
              | some w =>
                  simp only [hz1, StateT.run_map, support_map, Set.mem_image] at ht2
                  obtain ⟨t', ht', rfl⟩ := ht2
                  obtain ⟨hmem', hnd_t'⟩ := ih _ hlt r _ rfl _ t' hnd' ht'
                  have hfw : f w = (c :: cs)[(i : Nat)]'hi := hf _ _ w hz0 hz1
                  have hnotmem : f w ∉ (c :: cs).eraseIdx (i : Nat) := by
                    rw [hfw, List.mem_eraseIdx_iff_getElem]
                    rintro ⟨j, hj, hne, heq⟩
                    exact hne ((hnd.getElem_inj_iff).mp heq)
                  refine ⟨fun w' hw' => ?_, ?_⟩
                  · rcases List.mem_cons.mp hw' with rfl | hw't
                    · rw [hfw]; exact List.getElem_mem hi
                    · exact List.eraseIdx_subset (hmem' w' hw't)
                  · simp only [List.map_cons, List.nodup_cons]
                    refine ⟨fun hmem_map => hnotmem ?_, hnd_t'⟩
                    obtain ⟨w', hw't, hfw'⟩ := List.mem_map.mp hmem_map
                    rw [← hfw']
                    exact hmem' w' hw't

private lemma prEvent_le_and_not_add {α : Type} (mx : ProbComp α) (A B : α → Bool) :
    Pr{let x ← mx}[A x = true] ≤
      Pr{let x ← mx}[(A x && !B x) = true] + Pr{let x ← mx}[B x = true] := by
  let : MeasurableSpace α := ⊤
  rw [prEvent_eq_evalDist_of_discrete, prEvent_eq_evalDist_of_discrete,
    prEvent_eq_evalDist_of_discrete]
  have hind :
      (Set.indicator {x | A x = true} (fun _ => (1 : ℝ≥0∞))) ≤
      (Set.indicator {x | (A x && !B x) = true} (fun _ => (1 : ℝ≥0∞))) +
      (Set.indicator {x | B x = true} (fun _ => (1 : ℝ≥0∞))) := by
    intro x
    by_cases ha : A x = true <;> by_cases hb : B x = true <;> simp [Set.indicator, ha, hb]
  calc
    𝒟[mx] {x | A x = true}
        = ∫⁻ x, Set.indicator {x | A x = true} (fun _ => (1 : ℝ≥0∞)) x ∂𝒟[mx] := by
            rw [MeasureTheory.lintegral_indicator_const MeasurableSet.of_discrete, one_mul]
    _ ≤ ∫⁻ x, ((Set.indicator {x | (A x && !B x) = true} (fun _ => (1 : ℝ≥0∞))) x +
          (Set.indicator {x | B x = true} (fun _ => (1 : ℝ≥0∞))) x) ∂𝒟[mx] :=
          MeasureTheory.lintegral_mono hind
    _ = 𝒟[mx] {x | (A x && !B x) = true} + 𝒟[mx] {x | B x = true} := by
          rw [MeasureTheory.lintegral_add_left Measurable.of_discrete,
            MeasureTheory.lintegral_indicator_const MeasurableSet.of_discrete,
            MeasureTheory.lintegral_indicator_const MeasurableSet.of_discrete, one_mul, one_mul]

private lemma prEvent_bind_le_of_forall {α β : Type} (mx : ProbComp α)
    (f : α → ProbComp β) (p : β → Bool) (B : ℝ≥0∞)
    (h : ∀ x ∈ support mx, Pr{let y ← f x}[p y = true] ≤ B) :
    Pr{let y ← (mx >>= f)}[p y = true] ≤ B := by
  let : MeasurableSpace α := ⊤
  let : MeasurableSpace β := ⊤
  rw [prEvent_bind_eq_lintegral_of_discrete]
  calc
    (∫⁻ x, Pr{let y ← f x}[p y = true] ∂𝒟[mx])
        ≤ ∫⁻ _x, B ∂𝒟[mx] := by
          apply MeasureTheory.lintegral_mono_ae
          exact evalDist.ae_of_forall_mem_support mx _ MeasurableSet.of_discrete h
    _ = B * 𝒟[mx] Set.univ := MeasureTheory.lintegral_const _
    _ ≤ B * 1 := by gcongr; exact evalDist_apply_univ_le_one mx
    _ = B := mul_one _

private lemma collectChildren_mem_support {C W : Type}
    (sample : (n : Nat) → ProbComp (Fin (n + 1)))
    (child : C → ProbComp (Option W × Nat)) :
    ∀ (r : Nat) (pool : List C) (count : Nat) (t : List W × Nat),
      t ∈ support ((Rewinding.collectChildren (fun m => StateT.lift (sample m))
        (Rewinding.chargedChild child) r pool).run count) →
      ∀ w ∈ t.1, ∃ c ∈ pool, ∃ z ∈ support (child c), z.1 = some w := by
  intro r pool
  induction hlen : pool.length using Nat.strong_induction_on generalizing r pool with
  | ind len ih =>
      intro count t ht w hw
      cases r with
      | zero => simp [StateT.run_pure] at ht; subst ht; simp at hw
      | succ r =>
          cases pool with
          | nil => simp [StateT.run_pure] at ht; subst ht; simp at hw
          | cons c cs =>
              rw [Rewinding.collectChildren, StateT.run_bind] at ht
              simp only [StateT.run_lift, bind_assoc, pure_bind, support_bind,
                Set.mem_iUnion, exists_prop] at ht
              obtain ⟨i, _, ht1⟩ := ht
              rw [StateT.run_bind] at ht1
              simp only [support_bind, Set.mem_iUnion, exists_prop] at ht1
              obtain ⟨z, hz, ht2⟩ := ht1
              simp only [Rewinding.chargedChild, StateT.run_mk, support_map,
                Set.mem_image, Prod.exists] at hz
              obtain ⟨z01, z02, hz0, rfl⟩ := hz
              have hi : (i : Nat) < (c :: cs).length := by simpa using i.isLt
              have hlt : ((c :: cs).eraseIdx (i : Nat)).length < len := by
                rw [List.length_eraseIdx_of_lt hi, ← hlen]; omega
              cases hz1 : z01 with
              | none =>
                  simp only [hz1] at ht2
                  obtain ⟨c', hc', z', hz', hzw⟩ := ih _ hlt (r + 1) _ rfl _ t ht2 w hw
                  exact ⟨c', List.eraseIdx_subset hc', z', hz', hzw⟩
              | some w0 =>
                  simp only [hz1, StateT.run_map, support_map, Set.mem_image] at ht2
                  obtain ⟨t', ht', rfl⟩ := ht2
                  rcases List.mem_cons.mp hw with rfl | hw'
                  · exact ⟨(c :: cs)[(i : Nat)]'hi, List.getElem_mem hi, (some w, z02), hz1 ▸ hz0, rfl⟩
                  · obtain ⟨c', hc', z', hz', hzw⟩ := ih _ hlt r _ rfl _ t' ht' w hw'
                    exact ⟨c', List.eraseIdx_subset hc', z', hz', hzw⟩

@[irreducible] private def nifsBins : Nat := 2 ^ nifsChallBits - 1

private lemma nifsBins_add_one : nifsBins + 1 = 2 ^ nifsChallBits := by
  unfold nifsBins
  exact Nat.sub_add_cancel (Nat.two_pow_pos nifsChallBits)

private noncomputable def nifsRewinder (F_base F_scalar : Type)
    [FieldModel F_base] [FieldModel F_scalar] (nBins wLen eLen : Nat) :
    GroupBlindROMRewinder F_base (F_scalar × RelaxedR1CSWitness F_scalar)
      ((RelaxedR1CSWitness F_scalar × R1CSWitness F_scalar) ⊕
        (Option (Fin (max wLen eLen)) → F_scalar)) :=
  fun ((r0, wOut0), slots0, ans0) => do
    match slots0 with
    | [j] =>
        if hj : j < ans0.length then
          let c0 : Fin (nBins + 1) :=
            ⟨(FieldModel.toNat (ans0[j]'hj)) % (nBins + 1),
              Nat.mod_lt _ (Nat.succ_pos nBins)⟩
          let childOC : Fin (nBins + 1) →
              OracleComp (unifSpec + SeededRerunSpec F_base (F_scalar × RelaxedR1CSWitness F_scalar))
                (Option (Fin (nBins + 1) × F_scalar × RelaxedR1CSWitness F_scalar)) :=
            fun c => do
              let k ← liftM ((unifSpec + SeededRerunSpec F_base
                (F_scalar × RelaxedR1CSWitness F_scalar)).query
                  (.inl (truncFiberSize (FieldModel.modulus F_base) (nBins + 1) c - 1)))
              let a' : F_base := ((c.val + k.val * (nBins + 1) : Nat) : F_base)
              let (view?, _) ← liftM ((unifSpec + SeededRerunSpec F_base
                (F_scalar × RelaxedR1CSWitness F_scalar)).query
                  (.inr (ans0.take j ++ [a'])))
              match view? with
              | some ((r', wOut'), slots') =>
                  if slots' = [j] then pure (some (c, r', wOut')) else pure none
              | none => pure none
          let rest ← Rewinding.collectChildren
            (fun m => liftM ((unifSpec + SeededRerunSpec F_base
              (F_scalar × RelaxedR1CSWitness F_scalar)).query (.inl m)))
            childOC 2 ((List.finRange (nBins + 1)).erase c0)
          match rest with
          | [(_, r1, wOut1), (_, r2, wOut2)] =>
              pure (some (nifsScalarExtract3 wLen eLen r0 r1 r2 wOut0 wOut1 wOut2))
          | _ => pure none
        else pure none
    | _ => pure none

private noncomputable def nifsProgFull
    {F_base F_scalar Comm Jac CK StdInst RelInst G QueryDom : Type}
    [FieldModel F_base] [FieldModel F_scalar] [TranscriptField F_scalar] [AddCommGroup G]
    [C : LawfulCommitmentCurve F_scalar Comm Jac CK StdInst RelInst G]
    (ck : CK) (shape : R1CSShape F_scalar) (wLen eLen : Nat)
    (guards : RelInst → StdInst → Comm → Bool)
    (toQ : RelInst → StdInst → Comm → QueryDom)
    (prover : OracleComp (unifSpec + (QueryDom →ₒ F_base))
      (RelInst × StdInst × Comm × RelaxedR1CSWitness F_scalar)) :
    OracleComp (unifSpec + (QueryDom →ₒ F_base))
      (Option ((RelInst × StdInst) × (F_scalar × RelaxedR1CSWitness F_scalar) × List QueryDom)) := do
  let (U1, u2, commT, wOut) ← prover
  if !guards U1 u2 commT then
    return none
  let q := toQ U1 u2 commT
  let rFull ← liftM ((QueryDom →ₒ F_base).query q)
  let r : F_scalar := ((FieldModel.toNat rFull % 2 ^ nifsChallBits : Nat) : F_scalar)
  let uFold := C.relFold U1 u2 commT r
  return if (Classical.propDecidable
      (CommitmentModel.SatRelaxedAt (C := C) wLen eLen shape ck uFold wOut)).decide
    then some ((U1, u2), (r, wOut), [q]) else none

private def nifsFromDetView {Ans Full Proj Out : Type}
    (eval : List Ans → ProbComp (Option (Full × Proj × List Nat) × List Ans))
    (rewinder : GroupBlindROMRewinder Ans Proj Out)
    (v : Option (Full × Proj × List Nat) × List Ans) :
    ProbComp ((Option Full × Option Out) × Nat) :=
  match v.1 with
  | none => pure ((none, none), 1)
  | some (full0, proj0, slots0) => do
      let liftCoins : QueryImpl unifSpec (StateT Nat ProbComp) :=
        ⟨fun n => StateT.lift ($[0..n])⟩
      let runHandler : QueryImpl (SeededRerunSpec Ans Proj) (StateT Nat ProbComp) :=
        ⟨fun ansSeed => do
          modify (· + 1)
          let (optTriple, ansList) ← StateT.lift (eval ansSeed)
          pure (optTriple.map fun (_, proj, slots) => (proj, slots), ansList)⟩
      let (out?, extraCalls) ←
        (simulateQ (liftCoins + runHandler) (rewinder (proj0, slots0, v.2))).run 0
      pure ((some full0, out?), 1 + extraCalls)

private lemma nifs_detEval_accept_spec
    {F_base F_scalar Comm Jac CK StdInst RelInst G QueryDom : Type}
    [FieldModel F_base] [FieldModel F_scalar] [TranscriptField F_scalar] [AddCommGroup G]
    [C : LawfulCommitmentCurve F_scalar Comm Jac CK StdInst RelInst G]
    [DecidableEq QueryDom]
    (ck : CK) (shape : R1CSShape F_scalar) (wLen eLen Q : Nat)
    (guards : RelInst → StdInst → Comm → Bool)
    (toQ : RelInst → StdInst → Comm → QueryDom)
    (oaDet : OracleComp (QueryDom →ₒ F_base)
      (RelInst × StdInst × Comm × RelaxedR1CSWitness F_scalar))
    (hQdet : OracleComp.IsTotalQueryBound oaDet Q)
    (aDef : F_base) (tape : List F_base) (htape : Q + 1 ≤ tape.length)
    (full0 : RelInst × StdInst) (r0 : F_scalar) (wOut0 : RelaxedR1CSWitness F_scalar)
    (slots0 : List Nat)
    (hacc : (evalDetPure (fun (_ : QueryDom) (a : F_base) => a) aDef
      (oaDet >>= fun (U1, u2, commT, wOut) =>
        if !guards U1 u2 commT then pure none else
          let q := toQ U1 u2 commT
          liftM ((QueryDom →ₒ F_base).query q) >>= fun rFull =>
            let r : F_scalar := ((FieldModel.toNat rFull % 2 ^ nifsChallBits : Nat) : F_scalar)
            let uFold := C.relFold U1 u2 commT r
            pure (if (Classical.propDecidable
              (CommitmentModel.SatRelaxedAt (C := C) wLen eLen shape ck uFold wOut)).decide
              then some ((U1, u2), (r, wOut), [q]) else none)) tape).1 =
      some (full0, (r0, wOut0), slots0)) :
    let progDet : OracleComp (QueryDom →ₒ F_base)
        (Option ((RelInst × StdInst) × (F_scalar × RelaxedR1CSWitness F_scalar) × List QueryDom)) :=
      oaDet >>= fun (U1, u2, commT, wOut) =>
        if !guards U1 u2 commT then pure none else
          let q := toQ U1 u2 commT
          liftM ((QueryDom →ₒ F_base).query q) >>= fun rFull =>
            let r : F_scalar := ((FieldModel.toNat rFull % 2 ^ nifsChallBits : Nat) : F_scalar)
            let uFold := C.relFold U1 u2 commT r
            pure (if (Classical.propDecidable
              (CommitmentModel.SatRelaxedAt (C := C) wLen eLen shape ck uFold wOut)).decide
              then some ((U1, u2), (r, wOut), [q]) else none)
    let resFull := evalDetPure (fun (_ : QueryDom) (a : F_base) => a) aDef progDet tape
    let detFull := detEval (fun (_ : QueryDom) (a : F_base) => a) aDef tape progDet ∅ (fun _ => none) #[]
    ∃ (commT : Comm) (j : Fin (Q + 1)),
      guards full0.1 full0.2 commT = true ∧
      slots0 = [j.val] ∧
      j.val < resFull.2.length ∧
      resFull.2.take j.val = tape.take j.val ∧
      resFull.2[j.val]?.getD aDef = tape.getD j.val aDef ∧
      r0 = ((FieldModel.toNat (tape.getD j.val aDef) % 2 ^ nifsChallBits : Nat) : F_scalar) ∧
      CommitmentModel.SatRelaxedAt (C := C) wLen eLen shape ck
        (C.relFold full0.1 full0.2 commT r0) wOut0 ∧
      detFull.2.2.1 (toQ full0.1 full0.2 commT) = some j.val := by
  intro progDet resFull detFull
  have hinv := detEval_invariants (fun (_ : QueryDom) (a : F_base) => a) aDef tape oaDet Q hQdet
    ∅ (fun _ => none) #[] (by simp; omega) rfl (fun _ _ h => by cases h)
  have hcb := detEval_cache_births_inv (fun (_ : QueryDom) (a : F_base) => a) aDef tape oaDet
    ∅ (fun _ => none) #[] (fun q => ⟨by simp, fun _ _ h => by cases h⟩)
  dsimp only [evalDetPure, resFull, detFull] at hacc ⊢
  rw [detEval_bind] at hacc ⊢
  set resP := detEval (fun (_ : QueryDom) (a : F_base) => a) aDef tape oaDet ∅ (fun _ => none) #[]
  rcases resP with ⟨⟨U1, u2, commT, wOut⟩, cache1, births1, realized1⟩
  dsimp only at hacc hinv hcb ⊢
  by_cases hg : guards U1 u2 commT = true
  · have hg' : (!guards U1 u2 commT) = false := by simp [hg]
    simp only [hg', Bool.false_eq_true, ↓reduceIte] at hacc ⊢
    rw [detEval_query_bind] at hacc ⊢
    cases hq : cache1 (toQ U1 u2 commT) with
    | some rFull =>
        rw [hq] at hacc
        dsimp only at hacc ⊢
        rw [detEval_pure] at hacc ⊢
        dsimp only at hacc ⊢
        have hbn : births1 (toQ U1 u2 commT) ≠ none := by
          intro hnone
          have hc := (hcb (toQ U1 u2 commT)).1.mpr hnone
          rw [hq] at hc; cases hc
        obtain ⟨jNat, hj⟩ := Option.ne_none_iff_exists'.mp hbn
        have hjlt : jNat < realized1.size := hinv.2.2.2 _ _ hj
        have hszQ : realized1.size ≤ Q := by simpa using hinv.2.1
        have hjQ : jNat < Q + 1 := Nat.lt_succ_of_le (le_trans (Nat.le_of_lt hjlt) hszQ)
        have hrFull : rFull = tape.getD jNat aDef := (hcb (toQ U1 u2 commT)).2 rFull jNat hq hj
        by_cases hsat : CommitmentModel.SatRelaxedAt (C := C) wLen eLen shape ck
            (C.relFold U1 u2 commT ((FieldModel.toNat rFull % 2 ^ nifsChallBits : Nat) : F_scalar))
            wOut
        · simp only [hsat, decide_true, ↓reduceIte, Option.map_some, Option.some.injEq,
            Prod.mk.injEq] at hacc
          rcases hacc with ⟨hfull, ⟨rfl, rfl⟩, rfl⟩
          obtain rfl := hfull
          have htake1 : realized1.toList.take jNat = tape.take jNat := by
            rw [hinv.2.2.1, List.take_take, Nat.min_eq_left (Nat.le_of_lt hjlt)]
          have hget1 : realized1.toList[jNat]?.getD aDef = tape.getD jNat aDef := by
            have hjlt_t : jNat < tape.length := lt_of_lt_of_le hjQ htape
            rw [hinv.2.2.1, List.getElem?_take_of_lt hjlt, List.getElem?_eq_getElem hjlt_t,
              List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hjlt_t]
          refine ⟨commT, ⟨jNat, hjQ⟩, hg, ?_, hjlt, htake1, hget1, ?_, ?_, ?_⟩
          · simp [hj]
          · rw [hrFull]
          · exact hsat
          · simpa using hj
        · simp only [hsat, decide_false, Bool.false_eq_true, ↓reduceIte, Option.map_none] at hacc
          cases hacc
    | none =>
        rw [hq] at hacc
        dsimp only at hacc ⊢
        rw [detEval_pure] at hacc ⊢
        dsimp only at hacc ⊢
        have hszQ : realized1.size ≤ Q := by simpa using hinv.2.1
        have hjQ : realized1.size < Q + 1 := Nat.lt_succ_of_le hszQ
        have hjlt_t : realized1.size < tape.length := lt_of_lt_of_le hjQ htape
        by_cases hsat : CommitmentModel.SatRelaxedAt (C := C) wLen eLen shape ck
            (C.relFold U1 u2 commT
              ((FieldModel.toNat (tape.getD realized1.size aDef) % 2 ^ nifsChallBits : Nat) : F_scalar))
            wOut
        · simp only [hsat, decide_true, ↓reduceIte, Option.map_some, Option.some.injEq,
            Prod.mk.injEq] at hacc
          rcases hacc with ⟨hfull, ⟨rfl, rfl⟩, rfl⟩
          obtain rfl := hfull
          have htake_push : (realized1.push (tape.getD realized1.size aDef)).toList.take realized1.size =
              tape.take realized1.size := by
            rw [Array.toList_push, List.take_append_of_le_length (by simp),
              hinv.2.2.1, List.take_take, Nat.min_self]
          have hget_push : (realized1.push (tape.getD realized1.size aDef)).toList[realized1.size]?.getD aDef =
              tape.getD realized1.size aDef := by
            rw [Array.toList_push, List.getElem?_append_right (by simp),
              Array.length_toList, Nat.sub_self, List.getElem?_cons_zero]
            rfl
          refine ⟨commT, ⟨realized1.size, hjQ⟩, hg, ?_, by simp, htake_push,
            hget_push, rfl, hsat, by simp [Function.update_self]⟩
          simp [Function.update_self]
        · simp only [hsat, decide_false, Bool.false_eq_true, ↓reduceIte, Option.map_none] at hacc
          cases hacc
  · have hg' : (!guards U1 u2 commT) = true := by simp [hg]
    simp only [hg', ↓reduceIte, detEval_pure] at hacc
    cases hacc

private noncomputable def nifsProgDet
    {F_base F_scalar Comm Jac CK StdInst RelInst G QueryDom : Type}
    [FieldModel F_base] [FieldModel F_scalar] [TranscriptField F_scalar] [AddCommGroup G]
    [C : LawfulCommitmentCurve F_scalar Comm Jac CK StdInst RelInst G]
    (ck : CK) (shape : R1CSShape F_scalar) (wLen eLen : Nat)
    (guards : RelInst → StdInst → Comm → Bool)
    (toQ : RelInst → StdInst → Comm → QueryDom)
    (oaDet : OracleComp (QueryDom →ₒ F_base)
      (RelInst × StdInst × Comm × RelaxedR1CSWitness F_scalar)) :
    OracleComp (QueryDom →ₒ F_base)
      (Option ((RelInst × StdInst) × (F_scalar × RelaxedR1CSWitness F_scalar) × List QueryDom)) :=
  oaDet >>= fun (U1, u2, commT, wOut) =>
    if !guards U1 u2 commT then pure none else
      let q := toQ U1 u2 commT
      liftM ((QueryDom →ₒ F_base).query q) >>= fun rFull =>
        let r : F_scalar := ((FieldModel.toNat rFull % 2 ^ nifsChallBits : Nat) : F_scalar)
        let uFold := C.relFold U1 u2 commT r
        pure (if (Classical.propDecidable
          (CommitmentModel.SatRelaxedAt (C := C) wLen eLen shape ck uFold wOut)).decide
          then some ((U1, u2), (r, wOut), [q]) else none)

private noncomputable def nifsOkPred
    {F_scalar Comm Jac CK StdInst RelInst G : Type}
    [FieldModel F_scalar] [TranscriptField F_scalar] [AddCommGroup G]
    [C : LawfulCommitmentCurve F_scalar Comm Jac CK StdInst RelInst G]
    [Module F_scalar G]
    (ck : CK) (shape : R1CSShape F_scalar) (wLen eLen : Nat)
    (hlen : max wLen eLen ≤ (C.ckGens ck).size)
    (p : Option (RelInst × StdInst) ×
      Option ((RelaxedR1CSWitness F_scalar × R1CSWitness F_scalar) ⊕
        (Option (Fin (max wLen eLen)) → F_scalar))) : Bool :=
  match p.1, p.2 with
  | some (U1, u2), some (.inl (W1, W2)) =>
      (Classical.propDecidable
        (CommitmentModel.SatRelaxedAt (C := C) wLen eLen shape ck U1 W1 ∧
         CommitmentModel.SatAt (C := C) wLen shape ck u2 W2)).decide
  | some _, some (.inr coeffs) =>
      (Classical.propDecidable (coeffs ≠ 0 ∧
        DiscreteLogRelation.representationEval
          (pedersenBasis (F := F_scalar) (G := G) (C := C) ck (max wLen eLen) hlen)
          coeffs = 0)).decide
  | _, _ => false

private noncomputable def nifsChildPure
    {F_base F_scalar StdInst RelInst QueryDom : Type}
    [FieldModel F_base] [SampleableType F_base]
    [DecidableEq QueryDom]
    (nBins : Nat)
    (progDet : OracleComp (QueryDom →ₒ F_base)
      (Option ((RelInst × StdInst) × (F_scalar × RelaxedR1CSWitness F_scalar) × List QueryDom)))
    (Q : Nat) (j : Fin (Q + 1)) (pref : List F_base) :
    Fin (nBins + 1) →
      ProbComp (Option (Fin (nBins + 1) × F_scalar × RelaxedR1CSWitness F_scalar) × Nat) :=
  fun c => do
    let a' ← sampleTruncFiber F_base (nBins + 1) c
    let rest' ← sampleList (Ans := F_base) (Q - j.val)
    let res := evalDetPure (fun _ a => a) (0 : F_base) progDet (pref ++ a' :: rest')
    match res.1 with
    | some (_, (r', wOut'), slots') =>
        if slots' = [j.val] then pure (some (c, r', wOut'), 1) else pure (none, 1)
    | none => pure (none, 1)

private lemma nifsChildPure_mem_support
    {F_base F_scalar StdInst RelInst QueryDom : Type}
    [FieldModel F_base] [SampleableType F_base]
    [DecidableEq QueryDom]
    (nBins : Nat)
    (progDet : OracleComp (QueryDom →ₒ F_base)
      (Option ((RelInst × StdInst) × (F_scalar × RelaxedR1CSWitness F_scalar) × List QueryDom)))
    (Q : Nat) (j : Fin (Q + 1)) (pref : List F_base) :
    ∀ c z, z ∈ support (nifsChildPure nBins progDet Q j pref c) →
      z.2 = 1 ∧ ∀ w, z.1 = some w → w.1 = c := by
  intro c z hz
  simp only [nifsChildPure, support_bind, Set.mem_iUnion, exists_prop] at hz
  obtain ⟨a', _, rest', _, hz'⟩ := hz
  rcases hres : (evalDetPure (fun _ a => a) (0 : F_base) progDet (pref ++ a' :: rest')).1 with
    _ | ⟨_, _, slots'⟩
  · rw [hres] at hz'
    simp only [support_pure, Set.mem_singleton_iff] at hz'; rw [hz']; simp
  · rw [hres] at hz'
    by_cases hsl : slots' = [j.val]
    · simp only [hsl, ↓reduceIte, support_pure, Set.mem_singleton_iff] at hz'; rw [hz']; simp
    · simp only [hsl, ite_false, support_pure, Set.mem_singleton_iff] at hz'; rw [hz']; simp

private lemma nifs_fiber_run_law
    {F_base F_scalar StdInst RelInst QueryDom : Type}
    [FieldModel F_base] [SampleableType F_base] [FieldModel F_scalar]
    [DecidableEq QueryDom]
    (nBins : Nat)
    (progDet : OracleComp (QueryDom →ₒ F_base)
      (Option ((RelInst × StdInst) × (F_scalar × RelaxedR1CSWitness F_scalar) × List QueryDom)))
    (wLen eLen Q : Nat)
    (j : Fin (Q + 1)) (pref : List F_base) (hpref : pref.length = j.val)
    (hQprog : OracleComp.IsTotalQueryBound progDet (Q + 1))
    (hNpos : 0 < nBins + 1)
    (c0 : Fin (nBins + 1)) (a0 : F_base) (rest0 : List F_base)
    (full0 : RelInst × StdInst) (r0 : F_scalar) (wOut0 : RelaxedR1CSWitness F_scalar)
    (slots0 : List Nat)
    (hres0 : (evalDetPure (fun _ a => a) (0 : F_base) progDet (pref ++ a0 :: rest0)).1 =
      some (full0, (r0, wOut0), slots0))
    (hsl0 : slots0 = [j.val])
    (hjlt_ans : j.val < (evalDetPure (fun _ a => a) (0 : F_base) progDet (pref ++ a0 :: rest0)).2.length)
    (htake_pref : (evalDetPure (fun _ a => a) (0 : F_base) progDet (pref ++ a0 :: rest0)).2.take j.val = pref)
    (hc0_eq : (⟨(FieldModel.toNat ((evalDetPure (fun _ a => a) (0 : F_base) progDet
      (pref ++ a0 :: rest0)).2[j.val]'hjlt_ans)) % (nBins + 1),
      Nat.mod_lt _ hNpos⟩ : Fin (nBins + 1)) = c0) :
    let rewinder := nifsRewinder F_base F_scalar nBins wLen eLen
    let runTape0 : List F_base → ProbComp ((Option (RelInst × StdInst) × Option _) × Nat) :=
      fun tape0 => nifsFromDetView (evalDetSeededRerunSpec (fun _ a => a) progDet) rewinder
        (evalDetPure (fun _ a => a) (0 : F_base) progDet tape0)
    let childPure := nifsChildPure nBins progDet Q j pref
    let coll : Fin (nBins + 1) →
        ProbComp (List (Fin (nBins + 1) × F_scalar × RelaxedR1CSWitness F_scalar) × Nat) :=
      fun c => (Rewinding.collectChildren (fun m => StateT.lift $[0..m])
        (Rewinding.chargedChild childPure) 2 ((List.finRange (nBins + 1)).erase c)).run 0
    (runTape0 (pref ++ a0 :: rest0) =ᵈ
      ((fun t : List (Fin (nBins + 1) × F_scalar × RelaxedR1CSWitness F_scalar) × Nat =>
        ((some full0, match t.1 with
          | [(_, r1, wOut1), (_, r2, wOut2)] =>
              some (nifsScalarExtract3 wLen eLen r0 r1 r2 wOut0 wOut1 wOut2)
          | _ => none), 1 + t.2)) <$> coll c0)) ∧
    Rewinding.expectedCalls (runTape0 (pref ++ a0 :: rest0)) =
      1 + Rewinding.expectedCalls (coll c0) := by
  intro rewinder runTape0 childPure coll
  let detChild : Fin (nBins + 1) →
      ProbComp (Option (Fin (nBins + 1) × F_scalar × RelaxedR1CSWitness F_scalar) × Nat) :=
    fun c => do
      let a' ← sampleTruncFiber F_base (nBins + 1) c
      let (optTriple, _) ← evalDetSeededRerunSpec (fun _ a => a) progDet (pref ++ [a'])
      pure (match optTriple with
        | some (_, (r', wOut'), slots') =>
            if slots' = [j.val] then some (c, r', wOut') else none
        | none => none, 1)
  have hdetChild_eq : ∀ c, detChild c =ᵈ childPure c := by
    intro c
    dsimp only [detChild, childPure, nifsChildPure]
    refine EvalDistEq.bind_right (sampleTruncFiber F_base (nBins + 1) c) fun a' => ?_
    have hsp := evalDetSeededRerunSpec_slot_split (fun (_ : QueryDom) (a : F_base) => a)
      (0 : F_base) progDet Q j.val hQprog (Nat.le_of_lt_succ j.isLt) pref hpref a'
    refine (hsp.bind_left _).trans ?_
    rw [map_eq_bind_pure_comp, bind_assoc]
    simp only [Function.comp_def, pure_bind]
    refine EvalDistEq.bind_right (sampleList (Ans := F_base) (Q - j.val)) fun rest' => ?_
    rcases (evalDetPure (fun _ a => a) (0 : F_base) progDet (pref ++ a' :: rest')).1 with
      _ | ⟨_, _, slots'⟩
    · exact EvalDistEq.rfl
    · by_cases hsl : slots' = [j.val] <;> simp [hsl]
  let liftCoins : QueryImpl unifSpec (StateT Nat ProbComp) := ⟨fun n => StateT.lift ($[0..n])⟩
  let runHandler : QueryImpl (SeededRerunSpec F_base (F_scalar × RelaxedR1CSWitness F_scalar))
      (StateT Nat ProbComp) :=
    ⟨fun ansSeed => do
      modify (· + 1)
      let (optTriple, ansList) ← StateT.lift (evalDetSeededRerunSpec (fun _ a => a) progDet ansSeed)
      pure (optTriple.map fun (_, proj, slots) => (proj, slots), ansList)⟩
  let res0 := evalDetPure (fun _ a => a) (0 : F_base) progDet (pref ++ a0 :: rest0)
  let childOC : Fin (nBins + 1) →
      OracleComp (unifSpec + SeededRerunSpec F_base (F_scalar × RelaxedR1CSWitness F_scalar))
        (Option (Fin (nBins + 1) × F_scalar × RelaxedR1CSWitness F_scalar)) :=
    fun c => do
      let k ← liftM ((unifSpec + SeededRerunSpec F_base
        (F_scalar × RelaxedR1CSWitness F_scalar)).query
          (.inl (truncFiberSize (FieldModel.modulus F_base) (nBins + 1) c - 1)))
      let a' : F_base := ((c.val + k.val * (nBins + 1) : Nat) : F_base)
      let (view?, _) ← liftM ((unifSpec + SeededRerunSpec F_base
        (F_scalar × RelaxedR1CSWitness F_scalar)).query
          (.inr (res0.2.take j.val ++ [a'])))
      match view? with
      | some ((r', wOut'), slots') =>
          if slots' = [j.val] then pure (some (c, r', wOut')) else pure none
      | none => pure none
  have hchild_sim : ∀ c count,
      (simulateQ (liftCoins + runHandler) (childOC c)).run count =
        (Rewinding.chargedChild detChild c).run count := by
    intro c count
    dsimp only [childOC, detChild, Rewinding.chargedChild, sampleTruncFiber]
    simp only [simulateQ_bind, simulateQ_spec_query, QueryImpl.add_apply_inl,
      QueryImpl.add_apply_inr, StateT.run_bind, bind_assoc, pure_bind, map_bind]
    dsimp only [liftCoins, runHandler]
    simp only [StateT.run_mk, StateT.run_bind, StateT.run_lift, StateT.run_modify,
      StateT.run_pure, bind_assoc, pure_bind]
    refine bind_congr fun k => ?_
    rw [htake_pref]
    refine bind_congr fun res => ?_
    cases hropt : res.1 with
    | none => simp
    | some triple =>
        rcases triple with ⟨_, ⟨r', wOut'⟩, slots'⟩
        by_cases hsl : slots' = [j.val] <;> simp [hsl]
  have hsim_coll :
      (simulateQ (liftCoins + runHandler)
        (Rewinding.collectChildren
          (fun m => liftM ((unifSpec + SeededRerunSpec F_base
            (F_scalar × RelaxedR1CSWitness F_scalar)).query (.inl m)))
          childOC 2 ((List.finRange (nBins + 1)).erase c0))).run 0 =ᵈ
      coll c0 := by
    rw [simulateQ_collectChildren_chargedChild liftCoins runHandler (fun _ => rfl)
      childOC detChild hchild_sim]
    exact collectChildren_evalDistEq ProbComp.uniformFin detChild childPure hdetChild_eq
      2 ((List.finRange (nBins + 1)).erase c0) 0
  have hrun_eq :
      runTape0 (pref ++ a0 :: rest0) =
        (do
          let rest ← (simulateQ (liftCoins + runHandler)
            (Rewinding.collectChildren
              (fun m => liftM ((unifSpec + SeededRerunSpec F_base
                (F_scalar × RelaxedR1CSWitness F_scalar)).query (.inl m)))
              childOC 2 ((List.finRange (nBins + 1)).erase c0))).run 0
          let out? := match rest.1 with
            | [(_, r1, wOut1), (_, r2, wOut2)] =>
                some (nifsScalarExtract3 wLen eLen r0 r1 r2 wOut0 wOut1 wOut2)
            | _ => none
          pure ((some full0, out?), 1 + rest.2)) := by
    dsimp only [runTape0, nifsFromDetView]
    rw [hres0]
    dsimp only [rewinder, nifsRewinder]
    rw [hsl0]
    simp only [hjlt_ans, ↓reduceDIte]
    rw [hc0_eq, simulateQ_bind, StateT.run_bind (m := ProbComp), bind_assoc]
    refine bind_congr fun rest => ?_
    rcases rest with ⟨xs, extraCalls⟩
    rcases xs with _ | ⟨x1, _ | ⟨x2, _ | xs⟩⟩ <;> simp [simulateQ_pure, StateT.run_pure]
  have hrun_law :
      runTape0 (pref ++ a0 :: rest0) =ᵈ
        ((fun t : List (Fin (nBins + 1) × F_scalar × RelaxedR1CSWitness F_scalar) × Nat =>
          ((some full0, match t.1 with
            | [(_, r1, wOut1), (_, r2, wOut2)] =>
                some (nifsScalarExtract3 wLen eLen r0 r1 r2 wOut0 wOut1 wOut2)
            | _ => none), 1 + t.2)) <$> coll c0) := by
    rw [hrun_eq, map_eq_bind_pure_comp]
    exact EvalDistEq.bind_left hsim_coll _
  refine ⟨hrun_law, ?_⟩
  rw [Rewinding.expectedCalls_eq_of_evalDistEq hrun_law]
  have hmap_out := Rewinding.expectedCalls_map_output
    (g := fun xs : List (Fin (nBins + 1) × F_scalar × RelaxedR1CSWitness F_scalar) =>
      match xs with
      | [(_, r1, wOut1), (_, r2, wOut2)] =>
          (some full0, some (nifsScalarExtract3 wLen eLen r0 r1 r2 wOut0 wOut1 wOut2))
      | _ => (some full0, none))
    ((fun t : List (Fin (nBins + 1) × F_scalar × RelaxedR1CSWitness F_scalar) × Nat =>
      (t.1, t.2 + 1)) <$> coll c0)
  have hcomp :
      ((fun t : List (Fin (nBins + 1) × F_scalar × RelaxedR1CSWitness F_scalar) × Nat =>
        ((some full0, match t.1 with
          | [(_, r1, wOut1), (_, r2, wOut2)] =>
              some (nifsScalarExtract3 wLen eLen r0 r1 r2 wOut0 wOut1 wOut2)
          | _ => none), 1 + t.2)) <$> coll c0) =
      ((fun z => (match z.1 with
        | [(_, r1, wOut1), (_, r2, wOut2)] =>
            (some full0, some (nifsScalarExtract3 wLen eLen r0 r1 r2 wOut0 wOut1 wOut2))
        | _ => (some full0, none), z.2)) <$>
        ((fun t => (t.1, t.2 + 1)) <$> coll c0)) := by
    rw [Functor.map_map]; exact congrArg (· <$> coll c0) (funext fun t => by
      rcases t with ⟨xs, n⟩
      rcases xs with _ | ⟨a, _ | ⟨b, _ | c⟩⟩ <;> exact Prod.ext rfl (Nat.add_comm 1 n))
  rw [hcomp, hmap_out, expectedCalls_map_add_const, Nat.cast_one, add_comm]

private lemma nifs_fiber_supp_ok
    {F_base F_scalar Comm Jac CK StdInst RelInst G QueryDom : Type}
    [FieldModel F_base] [SampleableType F_base]
    [FieldModel F_scalar] [TranscriptField F_scalar] [AddCommGroup G]
    [C : LawfulCommitmentCurve F_scalar Comm Jac CK StdInst RelInst G]
    [DecidableEq QueryDom]
    [instMod : Module F_scalar G]
    (nBins : Nat) (hBins : nBins + 1 = 2 ^ nifsChallBits)
    (hBaseMod : 2 ^ nifsChallBits < FieldModel.modulus F_base)
    (hScalMod : 2 ^ nifsChallBits < FieldModel.modulus F_scalar)
    (ck : CK) (hKey : LawfulCommitmentKey (C := C) ck)
    (hMod : instMod = FieldModel.moduleOfOrderDvd hKey.order_dvd)
    (shape : R1CSShape F_scalar) (wLen eLen Q : Nat)
    (hlen : max wLen eLen ≤ (C.ckGens ck).size)
    (guards : RelInst → StdInst → Comm → Bool)
    (toQ : RelInst → StdInst → Comm → QueryDom)
    (hGuards : ∀ U1 u2 commT, guards U1 u2 commT = true →
      C.ipaOps.affineIsOnCurve (C.rnifsOps.instCommW U1) = true ∧
      C.ipaOps.affineIsOnCurve (C.rnifsOps.instCommE U1) = true ∧
      C.ipaOps.affineIsOnCurve (C.stdCommW u2) = true ∧
      C.ipaOps.affineIsOnCurve commT = true ∧
      (C.rnifsOps.instX U1).size = 2 ∧ (C.stdX u2).size = 2)
    (hInj : ∀ U1 U1' u2 u2' commT commT',
      guards U1 u2 commT = true → guards U1' u2' commT' = true →
      toQ U1 u2 commT = toQ U1' u2' commT' →
      U1 = U1' ∧ u2 = u2' ∧ commT = commT')
    (oaDet : OracleComp (QueryDom →ₒ F_base)
      (RelInst × StdInst × Comm × RelaxedR1CSWitness F_scalar))
    (hQoa : OracleComp.IsTotalQueryBound oaDet Q)
    (j : Fin (Q + 1)) (pref : List F_base) (hpref : pref.length = j.val)
    (hQprog : OracleComp.IsTotalQueryBound
      (nifsProgDet (Jac := Jac) (G := G) ck shape wLen eLen guards toQ oaDet) (Q + 1))
    (c0 : Fin (nBins + 1)) (a0 : F_base) (rest0 : List F_base)
    (ha0 : a0 ∈ support (sampleTruncFiber F_base (nBins + 1) c0))
    (hlen_tape : Q + 1 ≤ (pref ++ a0 :: rest0).length)
    (full0 : RelInst × StdInst) (r0 : F_scalar) (wOut0 : RelaxedR1CSWitness F_scalar)
    (commT0 : Comm) (j' : Fin (Q + 1))
    (hg0 : guards full0.1 full0.2 commT0 = true)
    (hj'_eq : j'.val = j.val)
    (hr0_eq : r0 = ((FieldModel.toNat ((pref ++ a0 :: rest0).getD j'.val (0 : F_base)) %
      2 ^ nifsChallBits : Nat) : F_scalar))
    (hsat0 : CommitmentModel.SatRelaxedAt (C := C) wLen eLen shape ck
      (C.relFold full0.1 full0.2 commT0 r0) wOut0)
    (hbirth0 : (detEval (fun _ a => a) (0 : F_base) (pref ++ a0 :: rest0)
      (nifsProgDet (Jac := Jac) (G := G) ck shape wLen eLen guards toQ oaDet)
      ∅ (fun _ => none) #[]).2.2.1 (toQ full0.1 full0.2 commT0) = some j'.val) :
    let progDet := nifsProgDet (Jac := Jac) (G := G) ck shape wLen eLen guards toQ oaDet
    let okPred := nifsOkPred (C := C) ck shape wLen eLen hlen
    let childPure := nifsChildPure nBins progDet Q j pref
    let coll : Fin (nBins + 1) →
        ProbComp (List (Fin (nBins + 1) × F_scalar × RelaxedR1CSWitness F_scalar) × Nat) :=
      fun c => (Rewinding.collectChildren (fun m => StateT.lift $[0..m])
        (Rewinding.chargedChild childPure) 2 ((List.finRange (nBins + 1)).erase c)).run 0
    ∀ t ∈ support (coll c0), t.1.length = 2 →
      okPred (some full0, match t.1 with
        | [(_, r1, wOut1), (_, r2, wOut2)] =>
            some (nifsScalarExtract3 wLen eLen r0 r1 r2 wOut0 wOut1 wOut2)
        | _ => none) = true := by
  subst hMod
  intro progDet okPred childPure coll t ht hlen2
  have hNM : nBins + 1 < FieldModel.modulus F_base := by rw [hBins]; exact hBaseMod
  have hchild_mem : ∀ c z, z ∈ support (childPure c) → z.2 = 1 ∧ ∀ w, z.1 = some w → w.1 = c :=
    nifsChildPure_mem_support nBins progDet Q j pref
  have hcost1 : ∀ c z, z ∈ support (childPure c) → z.2 = 1 :=
    fun c z hz => (hchild_mem c z hz).1
  rcases hts : t.1 with _ | ⟨⟨c1, r1, wOut1⟩, _ | ⟨⟨c2, r2, wOut2⟩, _ | _⟩⟩
  · rw [hts] at hlen2; simp at hlen2
  · rw [hts] at hlen2; simp at hlen2
  · have hpwd := collectChildren_pairwise_distinct ProbComp.uniformFin childPure Prod.fst
      (fun c z w hz hzw => (hchild_mem c z hz).2 w hzw)
      2 ((List.finRange (nBins + 1)).erase c0) 0 t
      ((List.nodup_finRange (nBins + 1)).sublist List.erase_sublist) ht
    rw [hts] at hpwd
    have hc1_mem : c1 ∈ (List.finRange (nBins + 1)).erase c0 := hpwd.1 ⟨c1, r1, wOut1⟩ (by simp)
    have hc2_mem : c2 ∈ (List.finRange (nBins + 1)).erase c0 := hpwd.1 ⟨c2, r2, wOut2⟩ (by simp)
    have hne01 : c0 ≠ c1 := ((List.nodup_finRange (nBins + 1)).mem_erase_iff.mp hc1_mem).1.symm
    have hne02 : c0 ≠ c2 := ((List.nodup_finRange (nBins + 1)).mem_erase_iff.mp hc2_mem).1.symm
    have hne12 : c1 ≠ c2 := by simpa [List.nodup_cons] using hpwd.2
    have hchild_acc : ∀ c r' wOut',
        (some (c, r', wOut'), 1) ∈ support (childPure c) →
        ((r' = ((c.val : Nat) : F_scalar)) ∧
          CommitmentModel.SatRelaxedAt (C := C) wLen eLen shape ck
            (C.relFold full0.1 full0.2 commT0 r') wOut') := by
      intro c r' wOut' hmem
      simp only [childPure, nifsChildPure, support_bind, Set.mem_iUnion, exists_prop] at hmem
      obtain ⟨a', ha', rest', hrest', hz'⟩ := hmem
      set res' := evalDetPure (fun _ a => a) (0 : F_base) progDet (pref ++ a' :: rest')
      rcases hres' : res'.1 with _ | ⟨full', ⟨r'', wOut''⟩, slots'⟩
      · simp [hres'] at hz'
      · have hsl' : slots' = [j.val] := by
          by_cases h : slots' = [j.val]
          · exact h
          · simp [hres', h] at hz'
        simp only [hres', hsl', ↓reduceIte, support_pure, Set.mem_singleton_iff,
          Prod.mk.injEq, Option.some.injEq] at hz'
        obtain ⟨⟨_, rfl, rfl⟩, _⟩ := hz'
        have hlen' : Q + 1 ≤ (pref ++ a' :: rest').length := by
          have hrl' := length_of_mem_support_sampleList (Q - j.val) rest' hrest'
          simp only [List.length_append, List.length_cons, hpref, hrl']; omega
        have hres'' := hres'
        obtain ⟨commT', j'', hg', hsl'', _, _, _, hr'_eq, hsat', hbirth'⟩ :=
          nifs_detEval_accept_spec ck shape wLen eLen Q guards toQ oaDet hQoa (0 : F_base)
            (pref ++ a' :: rest') hlen' full' r' wOut' slots' hres''
        have hj''_eq : j''.val = j.val := by rw [hsl'] at hsl''; simpa using hsl''.symm
        have htake_agree : ∀ t < j'.val,
            (pref ++ a0 :: rest0).getD t (0 : F_base) =
              (pref ++ a' :: rest').getD t (0 : F_base) := by
          intro t ht
          have ht' : t < pref.length := by omega
          rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
            List.getElem?_append_left ht', List.getElem?_append_left ht']
        have huniq := (detEval_slot_unique (fun (_ : QueryDom) (a : F_base) => a) (0 : F_base)
          progDet (Q + 1) hQprog (pref ++ a0 :: rest0) hlen_tape hbirth0
          (pref ++ a' :: rest') htake_agree (by rw [hj''_eq, ← hj'_eq] at hbirth'; exact hbirth')).2.2
        have hinj := hInj full0.1 full'.1 full0.2 full'.2 commT0 commT' hg0 hg' huniq
        have hget_a' : (pref ++ a' :: rest').getD j''.val (0 : F_base) = a' := by
          rw [hj''_eq, List.getD_eq_getElem?_getD, List.getElem?_append_right (by omega), hpref,
            Nat.sub_self, List.getElem?_cons_zero]
          rfl
        have hr'_val : r' = ((c.val : Nat) : F_scalar) := by
          rw [hr'_eq, hget_a', ← hBins,
            sampleTruncFiber_mod (nBins + 1) hNM c a' ha']
        refine ⟨hr'_val, ?_⟩
        rw [hinj.1, hinj.2.1, hinj.2.2]
        exact hsat'
    have hmem_res := collectChildren_mem_support ProbComp.uniformFin childPure 2
      ((List.finRange (nBins + 1)).erase c0) 0 t ht
    obtain ⟨c1', _, z1, hz1, hzw1⟩ := hmem_res (c1, r1, wOut1) (by rw [hts]; simp)
    obtain ⟨c2', _, z2, hz2, hzw2⟩ := hmem_res (c2, r2, wOut2) (by rw [hts]; simp)
    have hc1_eq : c1 = c1' := (hchild_mem c1' z1 hz1).2 (c1, r1, wOut1) hzw1
    have hc2_eq : c2 = c2' := (hchild_mem c2' z2 hz2).2 (c2, r2, wOut2) hzw2
    rw [hc1_eq] at hne01
    rw [hc2_eq] at hne02
    rw [hc1_eq, hc2_eq] at hne12
    have hz1' : (some (c1', r1, wOut1), 1) ∈ support (childPure c1') := by
      rcases z1 with ⟨z1a, z1b⟩
      have h2 := hcost1 c1' (z1a, z1b) hz1
      dsimp only at h2 hzw1
      rw [hc1_eq] at hzw1
      rw [hzw1, h2] at hz1
      exact hz1
    have hz2' : (some (c2', r2, wOut2), 1) ∈ support (childPure c2') := by
      rcases z2 with ⟨z2a, z2b⟩
      have h2 := hcost1 c2' (z2a, z2b) hz2
      dsimp only at h2 hzw2
      rw [hc2_eq] at hzw2
      rw [hzw2, h2] at hz2
      exact hz2
    obtain ⟨hr1_val, hsat1⟩ := hchild_acc c1' r1 wOut1 hz1'
    obtain ⟨hr2_val, hsat2⟩ := hchild_acc c2' r2 wOut2 hz2'
    have hr0_val : r0 = ((c0.val : Nat) : F_scalar) := by
      have ha0_eq : (pref ++ a0 :: rest0).getD j'.val (0 : F_base) = a0 := by
        rw [hj'_eq, List.getD_eq_getElem?_getD, List.getElem?_append_right (by omega), hpref,
          Nat.sub_self, List.getElem?_cons_zero]
        rfl
      rw [hr0_eq, ha0_eq, ← hBins,
        sampleTruncFiber_mod (nBins + 1) hNM c0 a0 ha0]
    have hS_lt : nBins + 1 < FieldModel.modulus F_scalar := by
      rw [hBins]; exact hScalMod
    have h01 : r0 ≠ r1 := by
      rw [hr0_val, hr1_val]
      intro heq
      exact hne01 (Fin.ext (FieldModel.natCast_injective_of_lt
        (lt_trans c0.isLt hS_lt) (lt_trans c1'.isLt hS_lt) heq))
    have h02 : r0 ≠ r2 := by
      rw [hr0_val, hr2_val]
      intro heq
      exact hne02 (Fin.ext (FieldModel.natCast_injective_of_lt
        (lt_trans c0.isLt hS_lt) (lt_trans c2'.isLt hS_lt) heq))
    have h12 : r1 ≠ r2 := by
      rw [hr1_val, hr2_val]
      intro heq
      exact hne12 (Fin.ext (FieldModel.natCast_injective_of_lt
        (lt_trans c1'.isLt hS_lt) (lt_trans c2'.isLt hS_lt) heq))
    obtain ⟨hU1W, hU1E, hu2W, hpT, hU1x, hu2x⟩ := hGuards full0.1 full0.2 commT0 hg0
    have hrf0 := CommitmentModel.relFold_spec (C := C) full0.1 full0.2 commT0 r0
      hU1W hU1E hu2W hpT
    have hxFoldSize : (C.rnifsOps.instX (C.relFold full0.1 full0.2 commT0 r0)).size =
        shape.numPub := hsat0.2.2.2.2.2.1.2.2.2.1
    have hnp2 : shape.numPub = 2 := by
      rw [← hxFoldSize, hrf0.2.2.2.2.2, vecAddScaled_size, hU1x, hu2x, max_self]
    have hX1 : (C.rnifsOps.instX full0.1).size = shape.numPub := by rw [hU1x, hnp2]
    have hX2 : (C.stdX full0.2).size = shape.numPub := by rw [hu2x, hnp2]
    have hs0' : CommitmentModel.SatRelaxedAt (C := C) wLen eLen shape ck
        (C.relFold full0.1 full0.2 commT0 r0) wOut0 := hsat0
    have hsound := nifsScalarExtract3_sound hKey shape hlen full0.1 full0.2 commT0
      hU1W hU1E hu2W hpT h01 h02 h12 hs0' hsat1 hsat2 hX1 hX2
    dsimp only [okPred, nifsOkPred]
    rcases hres : nifsScalarExtract3 wLen eLen r0 r1 r2 wOut0 wOut1 wOut2 with
      ⟨W1, W2⟩ | coeffs <;> rw [hres] at hsound <;> simp [hsound]
  · rw [hts] at hlen2; simp at hlen2

private lemma nifs_bad_le_not_len2
    {F_scalar StdInst RelInst Out : Type} (nBins : Nat)
    (coll0 : ProbComp (List (Fin (nBins + 1) × F_scalar × RelaxedR1CSWitness F_scalar) × Nat))
    (full0 : RelInst × StdInst)
    (extract : List (Fin (nBins + 1) × F_scalar × RelaxedR1CSWitness F_scalar) → Option Out)
    (okPred : Option (RelInst × StdInst) × Option Out → Bool)
    (hsupp : ∀ t ∈ support coll0, t.1.length = 2 → okPred (some full0, extract t.1) = true) :
    let : MeasurableSpace (List (Fin (nBins + 1) × F_scalar × RelaxedR1CSWitness F_scalar) × Nat) := ⊤
    𝒟[coll0] {t | ((some full0, extract t.1).1.isSome && !(okPred (some full0, extract t.1))) = true} ≤
      1 - Pr{let t ← coll0}[t.1.length = 2] := by
  intro _
  let : MeasurableSpace (List (Fin (nBins + 1) × F_scalar × RelaxedR1CSWitness F_scalar) × Nat) := ⊤
  have hsub :
      𝒟[coll0] {t | t ∈ support coll0 ∧
        ((some full0, extract t.1).1.isSome && !(okPred (some full0, extract t.1))) = true} ≤
      𝒟[coll0] {t | t.1.length ≠ 2} := by
    refine MeasureTheory.measure_mono fun t ht hlen2 => ?_
    have hok := hsupp t ht.1 hlen2
    simp [hok] at ht
  have heq_supp :
      𝒟[coll0] {t | ((some full0, extract t.1).1.isSome &&
          !(okPred (some full0, extract t.1))) = true} =
      𝒟[coll0] {t | t ∈ support coll0 ∧
        ((some full0, extract t.1).1.isSome && !(okPred (some full0, extract t.1))) = true} := by
    refine MeasureTheory.measure_congr ?_
    filter_upwards [evalDist.ae_of_forall_mem_support _ _
      MeasurableSet.of_discrete fun t ht => ht] with t ht
    exact ⟨fun h => ⟨ht, h⟩, fun h => h.2⟩
  have hcomp : 𝒟[coll0] {t | t.1.length ≠ 2} = 1 - 𝒟[coll0] {t | t.1.length = 2} := by
    rw [show ({t : List (Fin (nBins + 1) × F_scalar × RelaxedR1CSWitness F_scalar) × Nat |
        t.1.length ≠ 2}) = ({t | t.1.length = 2})ᶜ from rfl,
      MeasureTheory.measure_compl MeasurableSet.of_discrete (MeasureTheory.measure_ne_top _ _),
      evalDist_apply_univ_eq_one]
  calc
    𝒟[coll0] {t | ((some full0, extract t.1).1.isSome && !(okPred (some full0, extract t.1))) = true}
      = 𝒟[coll0] {t | t ∈ support coll0 ∧
          ((some full0, extract t.1).1.isSome && !(okPred (some full0, extract t.1))) = true} := heq_supp
    _ ≤ 𝒟[coll0] {t | t.1.length ≠ 2} := hsub
    _ = 1 - Pr{let t ← coll0}[t.1.length = 2] := by
          rw [hcomp, prEvent_eq_evalDist_of_discrete]

private lemma nifs_fiber_bridge
    {F_base F_scalar Comm Jac CK StdInst RelInst G QueryDom : Type}
    [FieldModel F_base] [SampleableType F_base]
    [FieldModel F_scalar] [TranscriptField F_scalar] [AddCommGroup G]
    [C : LawfulCommitmentCurve F_scalar Comm Jac CK StdInst RelInst G]
    [DecidableEq QueryDom]
    [instMod : Module F_scalar G]
    (nBins : Nat) (hBins : nBins + 1 = 2 ^ nifsChallBits)
    (hBaseMod : 2 ^ nifsChallBits < FieldModel.modulus F_base)
    (hScalMod : 2 ^ nifsChallBits < FieldModel.modulus F_scalar)
    (ck : CK) (hKey : LawfulCommitmentKey (C := C) ck)
    (hMod : instMod = FieldModel.moduleOfOrderDvd hKey.order_dvd)
    (shape : R1CSShape F_scalar) (wLen eLen Q : Nat)
    (hlen : max wLen eLen ≤ (C.ckGens ck).size)
    (guards : RelInst → StdInst → Comm → Bool)
    (toQ : RelInst → StdInst → Comm → QueryDom)
    (hGuards : ∀ U1 u2 commT, guards U1 u2 commT = true →
      C.ipaOps.affineIsOnCurve (C.rnifsOps.instCommW U1) = true ∧
      C.ipaOps.affineIsOnCurve (C.rnifsOps.instCommE U1) = true ∧
      C.ipaOps.affineIsOnCurve (C.stdCommW u2) = true ∧
      C.ipaOps.affineIsOnCurve commT = true ∧
      (C.rnifsOps.instX U1).size = 2 ∧ (C.stdX u2).size = 2)
    (hInj : ∀ U1 U1' u2 u2' commT commT',
      guards U1 u2 commT = true → guards U1' u2' commT' = true →
      toQ U1 u2 commT = toQ U1' u2' commT' →
      U1 = U1' ∧ u2 = u2' ∧ commT = commT')
    (oaDet : OracleComp (QueryDom →ₒ F_base)
      (RelInst × StdInst × Comm × RelaxedR1CSWitness F_scalar))
    (hQoa : OracleComp.IsTotalQueryBound oaDet Q)
    (j : Fin (Q + 1)) (pref : List F_base) (hpref : pref.length = j.val)
    (hQprog : OracleComp.IsTotalQueryBound
      (nifsProgDet (Jac := Jac) (G := G) ck shape wLen eLen guards toQ oaDet) (Q + 1))
    (c0 : Fin (nBins + 1)) (a0 : F_base) (rest0 : List F_base)
    (ha0 : a0 ∈ support (sampleTruncFiber F_base (nBins + 1) c0))
    (hrest0 : rest0 ∈ support (sampleList (Ans := F_base) (Q - j.val))) :
    let rewinder := nifsRewinder F_base F_scalar nBins wLen eLen
    let progDet := nifsProgDet (Jac := Jac) (G := G) ck shape wLen eLen guards toQ oaDet
    let okPred := nifsOkPred (C := C) ck shape wLen eLen hlen
    let slotOf : List F_base → Option (Fin (Q + 1)) := fun tape0 =>
      match (evalDetPure (fun _ a => a) (0 : F_base) progDet tape0).1 with
      | some (_, _, [k]) => if hk : k < Q + 1 then some ⟨k, hk⟩ else none
      | _ => none
    let runTape0 : List F_base → ProbComp ((Option (RelInst × StdInst) × Option _) × Nat) :=
      fun tape0 => nifsFromDetView (evalDetSeededRerunSpec (fun _ a => a) progDet) rewinder
        (evalDetPure (fun _ a => a) (0 : F_base) progDet tape0)
    let childPure := nifsChildPure nBins progDet Q j pref
    let coll : Fin (nBins + 1) →
        ProbComp (List (Fin (nBins + 1) × F_scalar × RelaxedR1CSWitness F_scalar) × Nat) :=
      fun c => (Rewinding.collectChildren (fun m => StateT.lift $[0..m])
        (Rewinding.chargedChild childPure) 2 ((List.finRange (nBins + 1)).erase c)).run 0
    slotOf (pref ++ a0 :: rest0) = some j →
    Rewinding.expectedCalls (runTape0 (pref ++ a0 :: rest0)) =
      1 + Rewinding.expectedCalls (coll c0) ∧
    Pr{let r ← runTape0 (pref ++ a0 :: rest0)}[(r.1.1.isSome && !okPred r.1) = true] ≤
      1 - Pr{let t ← coll c0}[t.1.length = 2] := by
  subst hMod
  intro rewinder progDet okPred slotOf runTape0 childPure coll hslot
  have hNM : nBins + 1 < FieldModel.modulus F_base := by rw [hBins]; exact hBaseMod
  have hNpos : 0 < nBins + 1 := Nat.succ_pos nBins
  have hlen_tape : Q + 1 ≤ (pref ++ a0 :: rest0).length := by
    have hrl := length_of_mem_support_sampleList (Q - j.val) rest0 hrest0
    simp only [List.length_append, List.length_cons, hpref, hrl]
    omega
  simp only [slotOf] at hslot
  set res0 := evalDetPure (fun _ a => a) (0 : F_base) progDet (pref ++ a0 :: rest0)
  rcases hres0 : res0.1 with _ | ⟨full0, ⟨r0, wOut0⟩, slots0⟩
  · simp [hres0] at hslot
  · have hsl0 : slots0 = [j.val] := by
      rcases slots0 with _ | ⟨s0, _ | ⟨s1, sr⟩⟩
      · simp [hres0] at hslot
      · simp only [hres0] at hslot
        split_ifs at hslot with hs0
        simp only [Option.some.injEq, Fin.ext_iff] at hslot
        exact congrArg List.singleton hslot
      · simp [hres0] at hslot
    have hres0' : (evalDetPure (fun _ a => a) (0 : F_base)
        (nifsProgDet ck shape wLen eLen guards toQ oaDet) (pref ++ a0 :: rest0)).1 =
        some (full0, (r0, wOut0), slots0) := hres0
    obtain ⟨commT0, j', hg0, hsl0', hj0lt, htake0, hget0, hr0_eq, hsat0, hbirth0⟩ :=
      nifs_detEval_accept_spec ck shape wLen eLen Q guards toQ oaDet hQoa (0 : F_base)
        (pref ++ a0 :: rest0) hlen_tape full0 r0 wOut0 slots0 hres0'
    have hj'_eq : j'.val = j.val := by rw [hsl0] at hsl0'; simpa using hsl0'.symm
    have hjlt_ans : j.val < res0.2.length := by rwa [← hj'_eq]
    have htake_pref : res0.2.take j.val = pref := by
      dsimp only [res0, progDet, nifsProgDet]
      rw [hj'_eq] at htake0
      rw [htake0, List.take_append_of_le_length (by omega), ← hpref, List.take_length]
    have ha0_at : res0.2[j.val]'hjlt_ans = a0 := by
      have hgetd : res0.2[j.val]?.getD (0 : F_base) =
          (pref ++ a0 :: rest0).getD j.val (0 : F_base) := by
        dsimp only [res0, progDet, nifsProgDet]
        simpa [hj'_eq] using hget0
      rw [List.getElem?_eq_getElem hjlt_ans] at hgetd
      have hget_tape : (pref ++ a0 :: rest0).getD j.val (0 : F_base) = a0 := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by omega), hpref,
          Nat.sub_self, List.getElem?_cons_zero]
        rfl
      rw [List.getD_eq_getElem?_getD] at hget_tape
      exact hgetd.trans hget_tape
    have hc0_eq : (⟨(FieldModel.toNat (res0.2[j.val]'hjlt_ans)) % (nBins + 1),
        Nat.mod_lt _ hNpos⟩ : Fin (nBins + 1)) = c0 := by
      ext; simp [ha0_at, sampleTruncFiber_mod (nBins + 1) hNM c0 a0 ha0]
    obtain ⟨hrun_law, hexp⟩ := nifs_fiber_run_law nBins progDet wLen eLen Q j pref hpref hQprog hNpos
      c0 a0 rest0 full0 r0 wOut0 slots0 hres0 hsl0 hjlt_ans htake_pref hc0_eq
    refine ⟨hexp, ?_⟩
    rw [hrun_law.prEvent_eq]
    let : MeasurableSpace (List (Fin (nBins + 1) × F_scalar × RelaxedR1CSWitness F_scalar) × Nat) := ⊤
    rw [prEvent_map, prEvent_eq_evalDist_of_discrete]
    have hsupp_ok := nifs_fiber_supp_ok (instMod := FieldModel.moduleOfOrderDvd hKey.order_dvd)
      nBins hBins hBaseMod hScalMod ck hKey rfl shape wLen eLen Q hlen guards toQ hGuards hInj
      oaDet hQoa j pref hpref hQprog c0 a0 rest0 ha0 hlen_tape full0 r0 wOut0 commT0 j'
      hg0 hj'_eq hr0_eq hsat0 hbirth0
    exact nifs_bad_le_not_len2 nBins (coll c0) full0
      (fun xs => match xs with
        | [(_, r1, wOut1), (_, r2, wOut2)] =>
            some (nifsScalarExtract3 wLen eLen r0 r1 r2 wOut0 wOut1 wOut2)
        | _ => none)
      okPred hsupp_ok

private lemma nifs_slot_cost_bound
    {F_base F_scalar Comm Jac CK StdInst RelInst G QueryDom : Type}
    [FieldModel F_base] [SampleableType F_base]
    [FieldModel F_scalar] [TranscriptField F_scalar] [AddCommGroup G]
    [C : LawfulCommitmentCurve F_scalar Comm Jac CK StdInst RelInst G]
    [DecidableEq QueryDom]
    [instMod : Module F_scalar G]
    (nBins : Nat) (hBins : nBins + 1 = 2 ^ nifsChallBits)
    (hBaseMod : 2 ^ nifsChallBits < FieldModel.modulus F_base)
    (hScalMod : 2 ^ nifsChallBits < FieldModel.modulus F_scalar)
    (ck : CK) (hKey : LawfulCommitmentKey (C := C) ck)
    (hMod : instMod = FieldModel.moduleOfOrderDvd hKey.order_dvd)
    (shape : R1CSShape F_scalar) (wLen eLen Q : Nat)
    (hlen : max wLen eLen ≤ (C.ckGens ck).size)
    (guards : RelInst → StdInst → Comm → Bool)
    (toQ : RelInst → StdInst → Comm → QueryDom)
    (hGuards : ∀ U1 u2 commT, guards U1 u2 commT = true →
      C.ipaOps.affineIsOnCurve (C.rnifsOps.instCommW U1) = true ∧
      C.ipaOps.affineIsOnCurve (C.rnifsOps.instCommE U1) = true ∧
      C.ipaOps.affineIsOnCurve (C.stdCommW u2) = true ∧
      C.ipaOps.affineIsOnCurve commT = true ∧
      (C.rnifsOps.instX U1).size = 2 ∧ (C.stdX u2).size = 2)
    (hInj : ∀ U1 U1' u2 u2' commT commT',
      guards U1 u2 commT = true → guards U1' u2' commT' = true →
      toQ U1 u2 commT = toQ U1' u2' commT' →
      U1 = U1' ∧ u2 = u2' ∧ commT = commT')
    (oaDet : OracleComp (QueryDom →ₒ F_base)
      (RelInst × StdInst × Comm × RelaxedR1CSWitness F_scalar))
    (hQoa : OracleComp.IsTotalQueryBound oaDet Q)
    (j : Fin (Q + 1)) (pref : List F_base) (hpref : pref.length = j.val) :
    let rewinder := nifsRewinder F_base F_scalar nBins wLen eLen
    let progDet := nifsProgDet (Jac := Jac) (G := G) ck shape wLen eLen guards toQ oaDet
    let okPred := nifsOkPred (C := C) ck shape wLen eLen hlen
    let slotOf : List F_base → Option (Fin (Q + 1)) := fun tape0 =>
      match (evalDetPure (fun _ a => a) (0 : F_base) progDet tape0).1 with
      | some (_, _, [k]) => if hk : k < Q + 1 then some ⟨k, hk⟩ else none
      | _ => none
    let runTape0 : List F_base → ProbComp ((Option (RelInst × StdInst) × Option _) × Nat) :=
      fun tape0 => nifsFromDetView (evalDetSeededRerunSpec (fun _ a => a) progDet) rewinder
        (evalDetPure (fun _ a => a) (0 : F_base) progDet tape0)
    let : MeasurableSpace F_base := ⊤
    let : MeasurableSpace (List F_base) := ⊤
    (∫⁻ a0, ∫⁻ rest, (if slotOf (pref ++ a0 :: rest) = some j then
        Rewinding.expectedCalls (runTape0 (pref ++ a0 :: rest)) else 0)
        ∂𝒟[sampleList (Ans := F_base) (Q - j.val)] ∂𝒟[($ᵗ F_base : ProbComp F_base)]) ≤ 5 ∧
    (∫⁻ a0, ∫⁻ rest, (if slotOf (pref ++ a0 :: rest) = some j then
        Pr{let r ← runTape0 (pref ++ a0 :: rest)}[(r.1.1.isSome && !okPred r.1) = true] else 0)
        ∂𝒟[sampleList (Ans := F_base) (Q - j.val)] ∂𝒟[($ᵗ F_base : ProbComp F_base)]) ≤
      2 / (2 ^ nifsChallBits : ℝ≥0∞) + 2 / (FieldModel.modulus F_base : ℝ≥0∞) := by
  subst hMod
  intro rewinder progDet okPred slotOf runTape0 _ _
  let : MeasurableSpace ((Option (RelInst × StdInst) × Option ((RelaxedR1CSWitness F_scalar × R1CSWitness F_scalar) ⊕ (Option (Fin (max wLen eLen)) → F_scalar))) × Nat) := ⊤
  have hQprog : OracleComp.IsTotalQueryBound progDet (Q + 1) := by
    dsimp only [progDet, nifsProgDet]
    refine isTotalQueryBound_bind hQoa fun ⟨U1, u2, commT, wOut⟩ => ?_
    by_cases hg : guards U1 u2 commT = true
    · simp only [hg, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      rw [isTotalQueryBound_query_bind_iff]
      exact ⟨Nat.zero_lt_one, fun _ => trivial⟩
    · simp only [hg, Bool.not_false, ↓reduceIte]
      trivial
  let childPure := nifsChildPure nBins progDet Q j pref
  have hcost1 : ∀ c z, z ∈ support (childPure c) → z.2 = 1 :=
    fun c z hz => (nifsChildPure_mem_support nBins progDet Q j pref c z hz).1
  let coll : Fin (nBins + 1) →
      ProbComp (List (Fin (nBins + 1) × F_scalar × RelaxedR1CSWitness F_scalar) × Nat) :=
    fun c0 => (Rewinding.collectChildren (fun m => StateT.lift $[0..m])
      (Rewinding.chargedChild childPure) 2 ((List.finRange (nBins + 1)).erase c0)).run 0
  let w : Fin (nBins + 1) → ℝ≥0∞ := fun c =>
    (truncFiberSize (FieldModel.modulus F_base) (nBins + 1) c : ℝ≥0∞) /
      (FieldModel.modulus F_base : ℝ≥0∞)
  have hNM : nBins + 1 < FieldModel.modulus F_base := by rw [hBins]; exact hBaseMod
  have hNpos : 0 < nBins + 1 := Nat.succ_pos nBins
  have hwMax : ∀ c, w c ≤ 1 / (nBins + 1 : ℝ≥0∞) + 1 / (FieldModel.modulus F_base : ℝ≥0∞) := by
    intro c
    have h := (truncFiberSize_le hNM hNpos c).1
    simpa [w, Nat.cast_add, Nat.cast_one] using h
  have hwMul : ∀ c, w c ≤ 2 / (nBins + 1 : ℝ≥0∞) := by
    intro c
    have h := (truncFiberSize_le hNM hNpos c).2
    simpa [w, Nat.cast_add, Nat.cast_one] using h
  have hbounds := oneRound_weighted_collect_bounds nBins w
    (1 / (nBins + 1 : ℝ≥0∞) + 1 / (FieldModel.modulus F_base : ℝ≥0∞)) 2 hwMax hwMul childPure hcost1
  dsimp only at hbounds
  have hfiber_bridge : ∀ (c0 : Fin (nBins + 1)) (a0 : F_base) (rest0 : List F_base),
      a0 ∈ support (sampleTruncFiber F_base (nBins + 1) c0) →
      rest0 ∈ support (sampleList (Ans := F_base) (Q - j.val)) →
      slotOf (pref ++ a0 :: rest0) = some j →
      Rewinding.expectedCalls (runTape0 (pref ++ a0 :: rest0)) =
        1 + Rewinding.expectedCalls (coll c0) ∧
      Pr{let r ← runTape0 (pref ++ a0 :: rest0)}[(r.1.1.isSome && !okPred r.1) = true] ≤
        1 - Pr{let t ← coll c0}[t.1.length = 2] :=
    fun c0 a0 rest0 ha0 hrest0 hslot =>
      nifs_fiber_bridge (instMod := FieldModel.moduleOfOrderDvd hKey.order_dvd)
        nBins hBins hBaseMod hScalMod ck hKey rfl shape wLen eLen Q hlen guards toQ hGuards hInj
        oaDet hQoa j pref hpref hQprog c0 a0 rest0 ha0 hrest0 hslot
  let : MeasurableSpace F_base := ⊤
  let : MeasurableSpace (List F_base) := ⊤
  have hchild_prob : ∀ (c0 : Fin (nBins + 1)),
      Pr{let z ← childPure c0}[z.1.isSome] =
        ∫⁻ a0, ∫⁻ rest, (if slotOf (pref ++ a0 :: rest) = some j then (1 : ℝ≥0∞) else 0)
          ∂𝒟[sampleList (Ans := F_base) (Q - j.val)]
          ∂𝒟[sampleTruncFiber F_base (nBins + 1) c0] := by
    intro c0
    dsimp only [childPure, nifsChildPure]
    rw [prEvent_bind_eq_lintegral_of_discrete]
    refine MeasureTheory.lintegral_congr_ae (Filter.Eventually.of_forall fun a0 => ?_)
    dsimp only
    rw [prEvent_bind_eq_lintegral_of_discrete]
    refine MeasureTheory.lintegral_congr_ae (Filter.Eventually.of_forall fun rest => ?_)
    dsimp only [slotOf, progDet]
    obtain hopt | ⟨⟨full', ⟨r', wOut'⟩, slots'⟩, hopt⟩ :=
      (show ∀ o : Option ((RelInst × StdInst) × (F_scalar × RelaxedR1CSWitness F_scalar) × List Nat),
          o = none ∨ ∃ v, o = some v from fun o => by cases o <;> simp)
        (evalDetPure (fun _ a => a) (0 : F_base)
          (nifsProgDet (Jac := Jac) (G := G) ck shape wLen eLen guards toQ oaDet)
          (pref ++ a0 :: rest)).1
    · simp [hopt]
    · simp only [hopt]
      by_cases hsl : slots' = [j.val]
      · simp [hsl, j.isLt]
      · have hne : (match (some (full', (r', wOut'), slots') :
            Option ((RelInst × StdInst) × (F_scalar × RelaxedR1CSWitness F_scalar) × List Nat)) with
          | some (_, _, [k]) => if hk : k < Q + 1 then some ⟨k, hk⟩ else none
          | _ => none) ≠ some j := by
          rcases slots' with _ | ⟨s0, _ | ⟨s1, sr⟩⟩
          · simp
          · by_cases hs0 : s0 = j.val
            · exact False.elim (hsl (by simp [hs0]))
            · simp [Fin.ext_iff, hs0]
          · simp
        have hne_ite : (if (match (some (full', (r', wOut'), slots') :
              Option ((RelInst × StdInst) × (F_scalar × RelaxedR1CSWitness F_scalar) × List Nat)) with
            | some (_, _, [k]) => if hk : k < Q + 1 then some ⟨k, hk⟩ else none
            | _ => none) = some j then (1 : ℝ≥0∞) else 0) = 0 := by
          split_ifs with h
          · exact absurd h hne
          · rfl
        simp only [hsl, ite_false, hne_ite]
        simp
  have hcost_inner : ∀ (c0 : Fin (nBins + 1)),
      (∫⁻ a0, ∫⁻ rest, (if slotOf (pref ++ a0 :: rest) = some j then
          Rewinding.expectedCalls (runTape0 (pref ++ a0 :: rest)) else 0)
          ∂𝒟[sampleList (Ans := F_base) (Q - j.val)]
          ∂𝒟[sampleTruncFiber F_base (nBins + 1) c0]) ≤
        (1 + Rewinding.expectedCalls (coll c0)) * Pr{let z ← childPure c0}[z.1.isSome] := by
    intro c0
    have h1 : ∀ a0 ∈ support (sampleTruncFiber F_base (nBins + 1) c0),
        (∫⁻ rest, (if slotOf (pref ++ a0 :: rest) = some j then
            Rewinding.expectedCalls (runTape0 (pref ++ a0 :: rest)) else 0)
            ∂𝒟[sampleList (Ans := F_base) (Q - j.val)]) ≤
          (∫⁻ rest, (if slotOf (pref ++ a0 :: rest) = some j then
              (1 + Rewinding.expectedCalls (coll c0)) else 0)
              ∂𝒟[sampleList (Ans := F_base) (Q - j.val)]) := by
      intro a0 ha0
      refine MeasureTheory.lintegral_mono_ae (evalDist.ae_of_forall_mem_support _ _
        MeasurableSet.of_discrete fun rest hrest => ?_)
      by_cases hs : slotOf (pref ++ a0 :: rest) = some j
      · simp only [hs, ↓reduceIte]
        exact (hfiber_bridge c0 a0 rest ha0 hrest hs).1.le
      · simp [hs]
    have h2 :
        (∫⁻ a0, ∫⁻ rest, (if slotOf (pref ++ a0 :: rest) = some j then
            Rewinding.expectedCalls (runTape0 (pref ++ a0 :: rest)) else 0)
            ∂𝒟[sampleList (Ans := F_base) (Q - j.val)]
            ∂𝒟[sampleTruncFiber F_base (nBins + 1) c0]) ≤
          ∫⁻ a0, ∫⁻ rest, (if slotOf (pref ++ a0 :: rest) = some j then
              (1 + Rewinding.expectedCalls (coll c0)) else 0)
              ∂𝒟[sampleList (Ans := F_base) (Q - j.val)]
              ∂𝒟[sampleTruncFiber F_base (nBins + 1) c0] :=
      MeasureTheory.lintegral_mono_ae (evalDist.ae_of_forall_mem_support _ _
        MeasurableSet.of_discrete h1)
    refine h2.trans_eq ?_
    have hind_eq :
        (∫⁻ a0, ∫⁻ rest, (if slotOf (pref ++ a0 :: rest) = some j then
            (1 + Rewinding.expectedCalls (coll c0)) else 0)
            ∂𝒟[sampleList (Ans := F_base) (Q - j.val)]
            ∂𝒟[sampleTruncFiber F_base (nBins + 1) c0]) =
          (1 + Rewinding.expectedCalls (coll c0)) *
            ∫⁻ a0, ∫⁻ rest, (if slotOf (pref ++ a0 :: rest) = some j then (1 : ℝ≥0∞) else 0)
              ∂𝒟[sampleList (Ans := F_base) (Q - j.val)]
              ∂𝒟[sampleTruncFiber F_base (nBins + 1) c0] := by
      rw [← MeasureTheory.lintegral_const_mul _ Measurable.of_discrete]
      congr 1; ext a0
      rw [← MeasureTheory.lintegral_const_mul _ Measurable.of_discrete]
      congr 1; ext rest
      split <;> simp
    rw [hind_eq, hchild_prob c0]
  have hbad_inner : ∀ (c0 : Fin (nBins + 1)),
      (∫⁻ a0, ∫⁻ rest, (if slotOf (pref ++ a0 :: rest) = some j then
          Pr{let r ← runTape0 (pref ++ a0 :: rest)}[(r.1.1.isSome && !okPred r.1) = true] else 0)
          ∂𝒟[sampleList (Ans := F_base) (Q - j.val)]
          ∂𝒟[sampleTruncFiber F_base (nBins + 1) c0]) ≤
        (1 - Pr{let t ← coll c0}[t.1.length = 2]) * Pr{let z ← childPure c0}[z.1.isSome] := by
    intro c0
    have h1 : ∀ a0 ∈ support (sampleTruncFiber F_base (nBins + 1) c0),
        (∫⁻ rest, (if slotOf (pref ++ a0 :: rest) = some j then
            Pr{let r ← runTape0 (pref ++ a0 :: rest)}[(r.1.1.isSome && !okPred r.1) = true] else 0)
            ∂𝒟[sampleList (Ans := F_base) (Q - j.val)]) ≤
          (∫⁻ rest, (if slotOf (pref ++ a0 :: rest) = some j then
              (1 - Pr{let t ← coll c0}[t.1.length = 2]) else 0)
              ∂𝒟[sampleList (Ans := F_base) (Q - j.val)]) := by
      intro a0 ha0
      refine MeasureTheory.lintegral_mono_ae (evalDist.ae_of_forall_mem_support _ _
        MeasurableSet.of_discrete fun rest hrest => ?_)
      by_cases hs : slotOf (pref ++ a0 :: rest) = some j
      · simp only [hs, ↓reduceIte]
        exact (hfiber_bridge c0 a0 rest ha0 hrest hs).2
      · simp [hs]
    have h2 :
        (∫⁻ a0, ∫⁻ rest, (if slotOf (pref ++ a0 :: rest) = some j then
            Pr{let r ← runTape0 (pref ++ a0 :: rest)}[(r.1.1.isSome && !okPred r.1) = true] else 0)
            ∂𝒟[sampleList (Ans := F_base) (Q - j.val)]
            ∂𝒟[sampleTruncFiber F_base (nBins + 1) c0]) ≤
          ∫⁻ a0, ∫⁻ rest, (if slotOf (pref ++ a0 :: rest) = some j then
              (1 - Pr{let t ← coll c0}[t.1.length = 2]) else 0)
              ∂𝒟[sampleList (Ans := F_base) (Q - j.val)]
              ∂𝒟[sampleTruncFiber F_base (nBins + 1) c0] :=
      MeasureTheory.lintegral_mono_ae (evalDist.ae_of_forall_mem_support _ _
        MeasurableSet.of_discrete h1)
    refine h2.trans_eq ?_
    have hind_eq :
        (∫⁻ a0, ∫⁻ rest, (if slotOf (pref ++ a0 :: rest) = some j then
            (1 - Pr{let t ← coll c0}[t.1.length = 2]) else 0)
            ∂𝒟[sampleList (Ans := F_base) (Q - j.val)]
            ∂𝒟[sampleTruncFiber F_base (nBins + 1) c0]) =
          (1 - Pr{let t ← coll c0}[t.1.length = 2]) *
            ∫⁻ a0, ∫⁻ rest, (if slotOf (pref ++ a0 :: rest) = some j then (1 : ℝ≥0∞) else 0)
              ∂𝒟[sampleList (Ans := F_base) (Q - j.val)]
              ∂𝒟[sampleTruncFiber F_base (nBins + 1) c0] := by
      rw [← MeasureTheory.lintegral_const_mul _ Measurable.of_discrete]
      congr 1; ext a0
      rw [← MeasureTheory.lintegral_const_mul _ Measurable.of_discrete]
      congr 1; ext rest
      split <;> simp
    rw [hind_eq, hchild_prob c0]
  have hw_sum_le_one : (∑ c0 : Fin (nBins + 1), w c0) = 1 := by
    have hmix := lintegral_uniformSample_fiberMixture F_base (nBins + 1) hNpos hNM (fun _ => 1)
    simp only [MeasureTheory.lintegral_const, evalDist_apply_univ_eq_one, mul_one] at hmix
    exact hmix.symm
  refine ⟨?_, ?_⟩
  · rw [lintegral_uniformSample_fiberMixture F_base (nBins + 1) hNpos hNM]
    calc
      ∑ c0 : Fin (nBins + 1), w c0 *
          ∫⁻ a0, ∫⁻ rest, (if slotOf (pref ++ a0 :: rest) = some j then
              Rewinding.expectedCalls (runTape0 (pref ++ a0 :: rest)) else 0)
              ∂𝒟[sampleList (Ans := F_base) (Q - j.val)]
              ∂𝒟[sampleTruncFiber F_base (nBins + 1) c0]
        ≤ ∑ c0 : Fin (nBins + 1), w c0 *
            ((1 + Rewinding.expectedCalls (coll c0)) * Pr{let z ← childPure c0}[z.1.isSome]) := by
            refine Finset.sum_le_sum fun c0 _ => by gcongr; exact hcost_inner c0
      _ = (∑ c0 : Fin (nBins + 1), w c0 * Pr{let z ← childPure c0}[z.1.isSome]) +
          (∑ c0 : Fin (nBins + 1), w c0 *
            Pr{let z ← childPure c0}[z.1.isSome] * Rewinding.expectedCalls (coll c0)) := by
            rw [← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun c0 _ => by ring
      _ ≤ (∑ c0 : Fin (nBins + 1), w c0 * 1) + 2 * 2 := by
            refine add_le_add (Finset.sum_le_sum fun c0 _ => ?_) hbounds.1
            gcongr; exact prEvent_le_one _
      _ = 5 := by simp only [mul_one, hw_sum_le_one]; norm_num
  · rw [lintegral_uniformSample_fiberMixture F_base (nBins + 1) hNpos hNM]
    calc
      ∑ c0 : Fin (nBins + 1), w c0 *
          ∫⁻ a0, ∫⁻ rest, (if slotOf (pref ++ a0 :: rest) = some j then
              Pr{let r ← runTape0 (pref ++ a0 :: rest)}[(r.1.1.isSome && !okPred r.1) = true]
            else 0)
              ∂𝒟[sampleList (Ans := F_base) (Q - j.val)]
              ∂𝒟[sampleTruncFiber F_base (nBins + 1) c0]
        ≤ ∑ c0 : Fin (nBins + 1), w c0 *
            ((1 - Pr{let t ← coll c0}[t.1.length = 2]) * Pr{let z ← childPure c0}[z.1.isSome]) := by
            refine Finset.sum_le_sum fun c0 _ => by gcongr; exact hbad_inner c0
      _ = ∑ c0 : Fin (nBins + 1), w c0 *
            Pr{let z ← childPure c0}[z.1.isSome] * (1 - Pr{let t ← coll c0}[t.1.length = 2]) := by
            refine Finset.sum_congr rfl fun c0 _ => by ring
      _ ≤ 2 * (1 / (nBins + 1 : ℝ≥0∞) + 1 / (FieldModel.modulus F_base : ℝ≥0∞)) := hbounds.2
      _ = 2 / (2 ^ nifsChallBits : ℝ≥0∞) + 2 / (FieldModel.modulus F_base : ℝ≥0∞) := by
            have hnb : (nBins + 1 : ℝ≥0∞) = (2 ^ nifsChallBits : ℝ≥0∞) := by
              exact_mod_cast hBins
            rw [hnb]; simp only [div_eq_mul_inv]; ring

private theorem generic_nifs_rom_knowledge_soundness
    {F_base F_scalar Comm Jac CK StdInst RelInst G QueryDom : Type}
    [FieldModel F_base] [SampleableType F_base]
    [FieldModel F_scalar] [TranscriptField F_scalar] [AddCommGroup G]
    [C : LawfulCommitmentCurve F_scalar Comm Jac CK StdInst RelInst G]
    [DecidableEq QueryDom]
    [instMod : Module F_scalar G]
    (nBins : Nat) (hBins : nBins + 1 = 2 ^ nifsChallBits)
    (hBaseMod : 2 ^ nifsChallBits < FieldModel.modulus F_base)
    (hScalMod : 2 ^ nifsChallBits < FieldModel.modulus F_scalar)
    (ck : CK) (hKey : LawfulCommitmentKey (C := C) ck)
    (hMod : instMod = FieldModel.moduleOfOrderDvd hKey.order_dvd)
    (shape : R1CSShape F_scalar) (wLen eLen Q : Nat)
    (hlen : max wLen eLen ≤ (C.ckGens ck).size)
    (guards : RelInst → StdInst → Comm → Bool)
    (toQ : RelInst → StdInst → Comm → QueryDom)
    (hGuards : ∀ U1 u2 commT, guards U1 u2 commT = true →
      C.ipaOps.affineIsOnCurve (C.rnifsOps.instCommW U1) = true ∧
      C.ipaOps.affineIsOnCurve (C.rnifsOps.instCommE U1) = true ∧
      C.ipaOps.affineIsOnCurve (C.stdCommW u2) = true ∧
      C.ipaOps.affineIsOnCurve commT = true ∧
      (C.rnifsOps.instX U1).size = 2 ∧ (C.stdX u2).size = 2)
    (hInj : ∀ U1 U1' u2 u2' commT commT',
      guards U1 u2 commT = true → guards U1' u2' commT' = true →
      toQ U1 u2 commT = toQ U1' u2' commT' →
      U1 = U1' ∧ u2 = u2' ∧ commT = commT')
    (prover : OracleComp (unifSpec + (QueryDom →ₒ F_base))
      (RelInst × StdInst × Comm × RelaxedR1CSWitness F_scalar))
    (hQ : IsROQueryBound prover Q) :
    Rewinding.expectedCalls (runROMExtractionExperiment (fun _ a => a)
        (nifsProgFull (Jac := Jac) (G := G) ck shape wLen eLen guards toQ prover)
        (nifsRewinder F_base F_scalar nBins wLen eLen)) ≤
      6 * (Q + 1 : ℝ≥0∞) ∧
    Pr{let x ← (simulateQ
        ((QueryImpl.ofLift unifSpec (StateT (QueryDom →ₒ F_base).QueryCache ProbComp)) +
          (QueryDom →ₒ F_base).randomOracle)
        (nifsProgFull (Jac := Jac) (G := G) ck shape wLen eLen guards toQ prover)).run' ∅}[x.isSome] ≤
      nifsROMError (FieldModel.modulus F_base) Q +
      Pr{let ok ← do
           let ((full?, out?), _) ← runROMExtractionExperiment (fun _ a => a)
             (nifsProgFull (Jac := Jac) (G := G) ck shape wLen eLen guards toQ prover)
             (nifsRewinder F_base F_scalar nBins wLen eLen)
           pure (match full?, out? with
             | some (U1, u2), some (.inl (W1, W2)) =>
                 (Classical.propDecidable
                   (CommitmentModel.SatRelaxedAt (C := C) wLen eLen shape ck U1 W1 ∧
                    CommitmentModel.SatAt (C := C) wLen shape ck u2 W2)).decide
             | some _, some (.inr coeffs) =>
                 (Classical.propDecidable (coeffs ≠ 0 ∧
                   DiscreteLogRelation.representationEval
                     (pedersenBasis (F := F_scalar) (G := G) (C := C) ck (max wLen eLen) hlen)
                     coeffs = 0)).decide
             | _, _ => false)}[ok = true] := by
  subst hMod
  let : Module F_scalar G := FieldModel.moduleOfOrderDvd hKey.order_dvd
  let rewinder := nifsRewinder F_base F_scalar nBins wLen eLen
  let progFull := nifsProgFull (Jac := Jac) (G := G) ck shape wLen eLen guards toQ prover
  let roSpec : OracleSpec QueryDom := QueryDom →ₒ F_base
  let okPred := nifsOkPred (C := C) ck shape wLen eLen hlen
  let : MeasurableSpace F_base := ⊤
  let : MeasurableSpace (List F_base) := ⊤
  let : MeasurableSpace ((Option (RelInst × StdInst) × Option ((RelaxedR1CSWitness F_scalar × R1CSWitness F_scalar) ⊕ (Option (Fin (max wLen eLen)) → F_scalar))) × Nat) := ⊤
  have hBound_core : ∀ (cc : IndexedUnifSpec.QueryCache),
      let progDet := freezeCoins (tapeOfCache cc) progFull (fun _ => 0)
      Rewinding.expectedCalls (runDetROMExtractionExperiment (fun _ a => a) progDet rewinder) ≤
        6 * (Q + 1 : ℝ≥0∞) ∧
      Pr{let r ← runDetROMExtractionExperiment (fun _ a => a) progDet rewinder}[
          (r.1.1.isSome && !okPred r.1) = true] ≤
        nifsROMError (FieldModel.modulus F_base) Q := by
    intro cc progDet
    let tape := tapeOfCache cc
    let oaDet := freezeCoins tape prover (fun _ => 0)
    have hQoa : OracleComp.IsTotalQueryBound oaDet Q :=
      isTotalQueryBound_freezeCoins tape prover (fun _ => 0) Q hQ
    have hprog_eq : progDet =
        nifsProgDet (Jac := Jac) (G := G) ck shape wLen eLen guards toQ oaDet := by
      dsimp only [progDet, progFull, nifsProgFull, nifsProgDet, oaDet]
      refine (freezeCoins_bind_pureRO tape prover _ ?_ (fun _ => 0)).trans ?_
      · intro ⟨U1, u2, commT, wOut⟩ c1 c2
        by_cases hg : guards U1 u2 commT = true
        · have hg' : (!guards U1 u2 commT) = false := by simp [hg]
          simp only [hg', Bool.false_eq_true, ↓reduceIte]
          rw [freezeCoins_liftRO_query_bind, freezeCoins_liftRO_query_bind]
          refine bind_congr fun rFull => ?_
          rw [freezeCoins_pure, freezeCoins_pure]
        · have hg' : (!guards U1 u2 commT) = true := by simp [hg]
          simp only [hg', ↓reduceIte, freezeCoins_pure]
      · refine bind_congr fun ⟨U1, u2, commT, wOut⟩ => ?_
        by_cases hg : guards U1 u2 commT = true
        · have hg' : (!guards U1 u2 commT) = false := by simp [hg]
          simp only [hg', Bool.false_eq_true, ↓reduceIte]
          rw [freezeCoins_liftRO_query_bind]
          refine bind_congr fun rFull => ?_
          rw [freezeCoins_pure]
        · have hg' : (!guards U1 u2 commT) = true := by simp [hg]
          simp only [hg', ↓reduceIte, freezeCoins_pure]
    have hQprog : OracleComp.IsTotalQueryBound progDet (Q + 1) := by
      rw [hprog_eq]
      dsimp only [nifsProgDet]
      refine isTotalQueryBound_bind hQoa fun ⟨U1, u2, commT, wOut⟩ => ?_
      by_cases hg : guards U1 u2 commT = true
      · simp only [hg, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
        rw [isTotalQueryBound_query_bind_iff]
        exact ⟨Nat.zero_lt_one, fun _ => trivial⟩
      · simp only [hg, Bool.not_false, ↓reduceIte]
        trivial
    have hdet_law :
        runDetROMExtractionExperiment (fun _ a => a) progDet rewinder =ᵈ
          (sampleList (Ans := F_base) (Q + 1) >>= fun tape0 =>
            nifsFromDetView (evalDetSeededRerunSpec (fun _ a => a) progDet) rewinder
              (evalDetPure (fun _ a => a) (0 : F_base) progDet tape0)) := by
      dsimp only [runDetROMExtractionExperiment]
      have hseed := evalDetSeededRerunSpec_evalDistEq_evalDetPure (fun (_ : QueryDom) (a : F_base) => a)
        (0 : F_base) progDet (Q + 1) hQprog []
      simp only [List.nil_append] at hseed
      refine (EvalDistEq.bind_left hseed _).trans ?_
      rw [map_eq_bind_pure_comp, bind_assoc]
      refine EvalDistEq.bind_right (sampleList (Q + 1)) fun tape0 => ?_
      simp only [Function.comp_def, pure_bind]
      rcases evalDetPure (fun _ a => a) (0 : F_base) progDet tape0 with ⟨initOpt, ans0⟩
      cases initOpt with
      | none => exact EvalDistEq.rfl
      | some triple =>
          rcases triple with ⟨full0, proj0, slots0⟩
          exact EvalDistEq.rfl
    let slotOf : List F_base → Option (Fin (Q + 1)) := fun tape0 =>
      match (evalDetPure (fun _ a => a) (0 : F_base) progDet tape0).1 with
      | some (_, _, [k]) => if hk : k < Q + 1 then some ⟨k, hk⟩ else none
      | _ => none
    let runTape0 : List F_base → ProbComp ((Option (RelInst × StdInst) × Option _) × Nat) :=
      fun tape0 => nifsFromDetView (evalDetSeededRerunSpec (fun _ a => a) progDet) rewinder
        (evalDetPure (fun _ a => a) (0 : F_base) progDet tape0)
    have hacc_slot : ∀ tape0 ∈ support (sampleList (Ans := F_base) (Q + 1)),
        ∀ full0 r0 wOut0 slots0,
          (evalDetPure (fun _ a => a) (0 : F_base) progDet tape0).1 = some (full0, (r0, wOut0), slots0) →
          ∃ j : Fin (Q + 1), slots0 = [j.val] ∧ slotOf tape0 = some j := by
      intro tape0 ht0 full0 r0 wOut0 slots0 h1
      have hlen0 : Q + 1 ≤ tape0.length := by
        rw [length_of_mem_support_sampleList (Q + 1) tape0 ht0]
      have h1' := h1
      rw [hprog_eq] at h1'
      obtain ⟨_, j, _, hsl, _⟩ := nifs_detEval_accept_spec ck shape wLen eLen Q guards toQ
        oaDet hQoa (0 : F_base) tape0 hlen0 full0 r0 wOut0 slots0 h1'
      refine ⟨j, hsl, ?_⟩
      simp only [slotOf, h1, hsl, j.isLt, ↓reduceDIte]
    have hslot_cost : ∀ (j : Fin (Q + 1)) (pref : List F_base),
        pref.length = j.val →
        (∫⁻ a0, ∫⁻ rest, (if slotOf (pref ++ a0 :: rest) = some j then
            Rewinding.expectedCalls (runTape0 (pref ++ a0 :: rest)) else 0)
            ∂𝒟[sampleList (Ans := F_base) (Q - j.val)] ∂𝒟[($ᵗ F_base : ProbComp F_base)]) ≤ 5 ∧
        (∫⁻ a0, ∫⁻ rest, (if slotOf (pref ++ a0 :: rest) = some j then
            Pr{let r ← runTape0 (pref ++ a0 :: rest)}[(r.1.1.isSome && !okPred r.1) = true] else 0)
            ∂𝒟[sampleList (Ans := F_base) (Q - j.val)] ∂𝒟[($ᵗ F_base : ProbComp F_base)]) ≤
          2 / (2 ^ nifsChallBits : ℝ≥0∞) + 2 / (FieldModel.modulus F_base : ℝ≥0∞) := by
      intro j pref hpref
      dsimp only [slotOf, runTape0, okPred]
      simp_rw [hprog_eq]
      exact nifs_slot_cost_bound (C := C) nBins hBins hBaseMod hScalMod ck hKey rfl shape wLen eLen Q hlen
        guards toQ hGuards hInj oaDet hQoa j pref hpref
    have hslot_sum_cost : ∀ (j : Fin (Q + 1)),
        (∫⁻ tape0, (if slotOf tape0 = some j then Rewinding.expectedCalls (runTape0 tape0) else 0)
            ∂𝒟[sampleList (Ans := F_base) (Q + 1)]) ≤ 5 := by
      intro j
      have hsp := evalDistEq_sampleList_split (Ans := F_base) j.val (Q - j.val)
      have hlen_eq : j.val + 1 + (Q - j.val) = Q + 1 := by omega
      rw [hlen_eq] at hsp
      rw [hsp.evalDist_eq, lintegral_evalDist_bind_of_discrete _ _ Measurable.of_discrete]
      calc
        (∫⁻ pref, ∫⁻ y, (if slotOf y = some j then
            Rewinding.expectedCalls (runTape0 y) else 0)
            ∂𝒟[do let a0 ← $ᵗ F_base; let rest ← sampleList (Q - j.val); pure (pref ++ [a0] ++ rest)]
            ∂𝒟[sampleList (Ans := F_base) j.val])
          ≤ ∫⁻ _pref, (5 : ℝ≥0∞) ∂𝒟[sampleList (Ans := F_base) j.val] := by
              refine MeasureTheory.lintegral_mono_ae (evalDist.ae_of_forall_mem_support _ _
                MeasurableSet.of_discrete fun pref hpref_mem => ?_)
              rw [lintegral_evalDist_bind_of_discrete _ _ Measurable.of_discrete]
              have heq_in : ∀ a0 : F_base,
                  (∫⁻ y, (if slotOf y = some j then
                      Rewinding.expectedCalls (runTape0 y) else 0)
                      ∂𝒟[do let rest ← sampleList (Q - j.val); pure (pref ++ [a0] ++ rest)]) =
                    ∫⁻ rest, (if slotOf (pref ++ a0 :: rest) = some j then
                      Rewinding.expectedCalls (runTape0 (pref ++ a0 :: rest)) else 0)
                      ∂𝒟[sampleList (Ans := F_base) (Q - j.val)] := by
                intro a0
                rw [lintegral_evalDist_bind_of_discrete _ _ Measurable.of_discrete]
                simp [List.append_assoc]
              simp_rw [heq_in]
              exact (hslot_cost j pref (length_of_mem_support_sampleList j.val pref hpref_mem)).1
        _ = (5 : ℝ≥0∞) * 𝒟[sampleList (Ans := F_base) j.val] Set.univ := MeasureTheory.lintegral_const _
        _ ≤ 5 * 1 := by gcongr; exact evalDist_apply_univ_le_one _
        _ = 5 := mul_one _
    have hslot_sum_bad : ∀ (j : Fin (Q + 1)),
        (∫⁻ tape0, (if slotOf tape0 = some j then
            Pr{let r ← runTape0 tape0}[(r.1.1.isSome && !okPred r.1) = true] else 0)
            ∂𝒟[sampleList (Ans := F_base) (Q + 1)]) ≤
          2 / (2 ^ nifsChallBits : ℝ≥0∞) + 2 / (FieldModel.modulus F_base : ℝ≥0∞) := by
      intro j
      have hsp := evalDistEq_sampleList_split (Ans := F_base) j.val (Q - j.val)
      have hlen_eq : j.val + 1 + (Q - j.val) = Q + 1 := by omega
      rw [hlen_eq] at hsp
      rw [hsp.evalDist_eq, lintegral_evalDist_bind_of_discrete _ _ Measurable.of_discrete]
      calc
        (∫⁻ pref, ∫⁻ y, (if slotOf y = some j then
            Pr{let r ← runTape0 y}[(r.1.1.isSome && !okPred r.1) = true] else 0)
            ∂𝒟[do let a0 ← $ᵗ F_base; let rest ← sampleList (Q - j.val); pure (pref ++ [a0] ++ rest)]
            ∂𝒟[sampleList (Ans := F_base) j.val])
          ≤ ∫⁻ _pref, (2 / (2 ^ nifsChallBits : ℝ≥0∞) + 2 / (FieldModel.modulus F_base : ℝ≥0∞))
              ∂𝒟[sampleList (Ans := F_base) j.val] := by
              refine MeasureTheory.lintegral_mono_ae (evalDist.ae_of_forall_mem_support _ _
                MeasurableSet.of_discrete fun pref hpref_mem => ?_)
              rw [lintegral_evalDist_bind_of_discrete _ _ Measurable.of_discrete]
              have heq_in : ∀ a0 : F_base,
                  (∫⁻ y, (if slotOf y = some j then
                      Pr{let r ← runTape0 y}[(r.1.1.isSome && !okPred r.1) = true] else 0)
                      ∂𝒟[do let rest ← sampleList (Q - j.val); pure (pref ++ [a0] ++ rest)]) =
                    ∫⁻ rest, (if slotOf (pref ++ a0 :: rest) = some j then
                      Pr{let r ← runTape0 (pref ++ a0 :: rest)}[(r.1.1.isSome && !okPred r.1) = true] else 0)
                      ∂𝒟[sampleList (Ans := F_base) (Q - j.val)] := by
                intro a0
                rw [lintegral_evalDist_bind_of_discrete _ _ Measurable.of_discrete]
                simp [List.append_assoc]
              simp_rw [heq_in]
              exact (hslot_cost j pref (length_of_mem_support_sampleList j.val pref hpref_mem)).2
        _ = (2 / (2 ^ nifsChallBits : ℝ≥0∞) + 2 / (FieldModel.modulus F_base : ℝ≥0∞)) *
            𝒟[sampleList (Ans := F_base) j.val] Set.univ := MeasureTheory.lintegral_const _
        _ ≤ _ := mul_le_of_le_one_right zero_le (evalDist_apply_univ_le_one _)
    refine ⟨?_, ?_⟩
    · rw [Rewinding.expectedCalls_eq_of_evalDistEq hdet_law, Rewinding.expectedCalls_bind]
      calc
        (∫⁻ tape0, Rewinding.expectedCalls (runTape0 tape0) ∂𝒟[sampleList (Ans := F_base) (Q + 1)])
          ≤ ∫⁻ tape0, (1 + ∑ j : Fin (Q + 1),
              if slotOf tape0 = some j then Rewinding.expectedCalls (runTape0 tape0) else 0)
              ∂𝒟[sampleList (Ans := F_base) (Q + 1)] := by
              refine MeasureTheory.lintegral_mono_ae (evalDist.ae_of_forall_mem_support _ _
                MeasurableSet.of_discrete fun tape0 ht0 => ?_)
              rcases hres : (evalDetPure (fun (_ : QueryDom) (a : F_base) => a) (0 : F_base) progDet tape0).1 with
                _ | ⟨full0, ⟨r0, wOut0⟩, slots0⟩
              · have h1 : Rewinding.expectedCalls (runTape0 tape0) = 1 := by
                  simp [runTape0, nifsFromDetView, hres, Rewinding.expectedCalls_pure]
                rw [h1]; exact le_add_right le_rfl
              · obtain ⟨j, _, hs⟩ := hacc_slot tape0 ht0 full0 r0 wOut0 slots0 hres
                refine le_trans (Finset.single_le_sum (f := fun j =>
                    if slotOf tape0 = some j then Rewinding.expectedCalls (runTape0 tape0) else 0)
                    (fun _ _ => zero_le) (Finset.mem_univ j) |>.trans_eq' (by simp [hs])) ?_
                exact le_add_self
          _ = (∫⁻ _tape0, (1 : ℝ≥0∞) ∂𝒟[sampleList (Ans := F_base) (Q + 1)]) +
              ∑ j : Fin (Q + 1), ∫⁻ tape0, (if slotOf tape0 = some j then
                Rewinding.expectedCalls (runTape0 tape0) else 0) ∂𝒟[sampleList (Ans := F_base) (Q + 1)] := by
              rw [MeasureTheory.lintegral_add_left measurable_const,
                MeasureTheory.lintegral_finsetSum _ fun _ _ => Measurable.of_discrete]
          _ ≤ 1 + ∑ _j : Fin (Q + 1), (5 : ℝ≥0∞) := by
              gcongr
              · simp [MeasureTheory.lintegral_const]
              · exact hslot_sum_cost _
          _ ≤ 6 * (Q + 1 : ℝ≥0∞) := by
              rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
              push_cast
              calc
                1 + (Q + 1 : ℝ≥0∞) * 5 ≤ (Q + 1 : ℝ≥0∞) + (Q + 1 : ℝ≥0∞) * 5 := by
                    gcongr; exact le_add_self
                _ = 6 * (Q + 1 : ℝ≥0∞) := by ring
    · rw [hdet_law.prEvent_eq, prEvent_bind_eq_lintegral_of_discrete]
      calc
        (∫⁻ tape0, Pr{let r ← runTape0 tape0}[(r.1.1.isSome && !okPred r.1) = true]
            ∂𝒟[sampleList (Ans := F_base) (Q + 1)])
          ≤ ∫⁻ tape0, (∑ j : Fin (Q + 1), if slotOf tape0 = some j then
              Pr{let r ← runTape0 tape0}[(r.1.1.isSome && !okPred r.1) = true] else 0)
              ∂𝒟[sampleList (Ans := F_base) (Q + 1)] := by
              refine MeasureTheory.lintegral_mono_ae (evalDist.ae_of_forall_mem_support _ _
                MeasurableSet.of_discrete fun tape0 ht0 => ?_)
              rcases hres : (evalDetPure (fun (_ : QueryDom) (a : F_base) => a) (0 : F_base) progDet tape0).1 with
                _ | ⟨full0, ⟨r0, wOut0⟩, slots0⟩
              · have h0 : Pr{let r ← runTape0 tape0}[(r.1.1.isSome && !okPred r.1) = true] = 0 := by
                  simp [runTape0, nifsFromDetView, hres]
                rw [h0]; exact zero_le
              · obtain ⟨j, _, hs⟩ := hacc_slot tape0 ht0 full0 r0 wOut0 slots0 hres
                exact (Finset.single_le_sum (f := fun j => if slotOf tape0 = some j then
                    Pr{let r ← runTape0 tape0}[(r.1.1.isSome && !okPred r.1) = true] else 0)
                    (fun _ _ => zero_le) (Finset.mem_univ j)).trans_eq' (by simp [hs])
          _ = ∑ j : Fin (Q + 1), ∫⁻ tape0, (if slotOf tape0 = some j then
              Pr{let r ← runTape0 tape0}[(r.1.1.isSome && !okPred r.1) = true] else 0)
              ∂𝒟[sampleList (Ans := F_base) (Q + 1)] :=
              MeasureTheory.lintegral_finsetSum _ fun _ _ => Measurable.of_discrete
          _ ≤ ∑ _j : Fin (Q + 1),
              (2 / (2 ^ nifsChallBits : ℝ≥0∞) + 2 / (FieldModel.modulus F_base : ℝ≥0∞)) :=
              Finset.sum_le_sum fun j _ => hslot_sum_bad j
          _ = nifsROMError (FieldModel.modulus F_base) Q := by
              rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, nifsROMError,
                nifsInteractiveError]
              push_cast
              rfl
  let : Fintype F_base := Fintype.ofEquiv (Fin (FieldModel.modulus F_base))
    (FieldModel.equivFin (F := F_base))
  have hfreeze := evalDistEq_runROMExtractionExperiment_freezeCoins
    (fun (_ : QueryDom) (a : F_base) => a) progFull rewinder
  refine ⟨?_, ?_⟩
  · rw [Rewinding.expectedCalls_eq_of_evalDistEq hfreeze]
    exact expectedCalls_bind_le_of_forall _ _ (6 * (Q + 1 : ℝ≥0∞)) fun cc _ => (hBound_core cc).1
  · have hmarg := runROMExtractionExperiment_reference_marginal
      (fun (_ : QueryDom) (a : F_base) => a)
      (fun _ => by rw [id_map']) progFull rewinder
    have haccept_eq :
        Pr{let x ← (simulateQ
            ((QueryImpl.ofLift unifSpec (StateT roSpec.QueryCache ProbComp)) +
              roSpec.randomOracle) progFull).run' ∅}[x.isSome] =
          Pr{let r ← runROMExtractionExperiment (fun _ a => a) progFull rewinder}[r.1.1.isSome] := by
      have h1 := hmarg.prEvent_eq (fun o => o.isSome = true)
      rw [prEvent_map, prEvent_map] at h1
      refine Eq.trans ?_ h1.symm
      exact _root_.prEvent_congr _ _ _ fun x => by simp [Option.isSome_map]
    have hbad_full :
        Pr{let r ← runROMExtractionExperiment (fun _ a => a) progFull rewinder}[
            (r.1.1.isSome && !okPred r.1) = true] ≤
          nifsROMError (FieldModel.modulus F_base) Q := by
      rw [hfreeze.prEvent_eq]
      exact prEvent_bind_le_of_forall _ _ _ _ fun cc _ => (hBound_core cc).2
    calc
      Pr{let x ← (simulateQ
          ((QueryImpl.ofLift unifSpec (StateT roSpec.QueryCache ProbComp)) +
            roSpec.randomOracle) progFull).run' ∅}[x.isSome]
        = Pr{let r ← runROMExtractionExperiment (fun _ a => a) progFull rewinder}[r.1.1.isSome] :=
            haccept_eq
      _ ≤ Pr{let r ← runROMExtractionExperiment (fun _ a => a) progFull rewinder}[
              (r.1.1.isSome && !okPred r.1) = true] +
            Pr{let r ← runROMExtractionExperiment (fun _ a => a) progFull rewinder}[
              okPred r.1 = true] :=
            prEvent_le_and_not_add (runROMExtractionExperiment (fun _ a => a) progFull rewinder)
              (fun r => r.1.1.isSome) (fun r => okPred r.1)
      _ ≤ nifsROMError (FieldModel.modulus F_base) Q + _ := by
            gcongr
            refine le_of_eq ?_
            rw [map_eq_bind_pure_comp]
            refine congrArg prEvent (bind_congr fun ⟨⟨full?, out?⟩, _⟩ => ?_)
            rfl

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
  refine ⟨nifsRewinder PallasFp VestaFp nifsBins wLen eLen, ?_⟩
  intro ck hPed hlen ppSecondary prover hQ
  dsimp only
  let : Module VestaFp Pallas.PallasCurve := FieldModel.moduleOfOrderDvd hPed.order_dvd
  let guards : Pallas.RelaxedR1CSInstance → Pallas.R1CSInstance → BellaNova.Pallas.Affine → Bool :=
    fun U1 u2 commT =>
      !(U1.x.size != 2 || u2.x.size != 2 ||
        !U1.commW.isOnCurve || !U1.commE.isOnCurve ||
        !u2.commW.isOnCurve || !commT.isOnCurve ||
        decide (U1.u.toNat + 2 ^ nifsChallBits ≥ min Pasta.p Pasta.q))
  have hGuards : ∀ U1 u2 commT, guards U1 u2 commT = true →
      U1.commW.isOnCurve = true ∧ U1.commE.isOnCurve = true ∧
      u2.commW.isOnCurve = true ∧ commT.isOnCurve = true ∧
      U1.x.size = 2 ∧ u2.x.size = 2 := by
    intro U1 u2 commT hg
    simp only [guards, Bool.not_eq_true', Bool.or_eq_false_iff, bne_eq_false_iff_eq,
      Bool.not_eq_false'] at hg
    exact ⟨hg.1.1.1.1.2, hg.1.1.1.2, hg.1.1.2, hg.1.2, hg.1.1.1.1.1.1, hg.1.1.1.1.1.2⟩
  have hInj : ∀ U1 U1' u2 u2' commT commT',
      guards U1 u2 commT = true → guards U1' u2' commT' = true →
      Pallas.toCycleNIFSInput ppSecondary U1 u2 commT =
        Pallas.toCycleNIFSInput ppSecondary U1' u2' commT' →
      U1 = U1' ∧ u2 = u2' ∧ commT = commT' := by
    intro U1 U1' u2 u2' commT commT' hg hg' hq
    simp only [guards, Bool.not_eq_true', Bool.or_eq_false_iff, bne_eq_false_iff_eq,
      Bool.not_eq_false', decide_eq_false_iff_not, not_le] at hg hg'
    have hu1 : U1.u.toNat < Pasta.p :=
      lt_of_le_of_lt (Nat.le_add_right _ _) (lt_of_lt_of_le hg.2 (Nat.min_le_left _ _))
    have hu1' : U1'.u.toNat < Pasta.p :=
      lt_of_le_of_lt (Nat.le_add_right _ _) (lt_of_lt_of_le hg'.2 (Nat.min_le_left _ _))
    have hr1 : U1.toCycleInstanceWith 2 = U1'.toCycleInstanceWith 2 := congrArg (·.running) hq
    have hf1 : u2.toCycleInstanceWith 2 = u2'.toCycleInstanceWith 2 := congrArg (·.fresh) hq
    have hc1 : commT.toCurvePoint = commT'.toCurvePoint := congrArg (·.commT) hq
    refine ⟨?_, ?_, ?_⟩
    · rw [← Pallas.ofCycleInstance_toCycleInstanceWith_relaxed
          hg.1.1.1.1.2 hg.1.1.1.2 hu1 hg.1.1.1.1.1.1,
        ← Pallas.ofCycleInstance_toCycleInstanceWith_relaxed
          hg'.1.1.1.1.2 hg'.1.1.1.2 hu1' hg'.1.1.1.1.1.1, hr1]
    · rw [← Pallas.ofCycleInstance_toCycleInstanceWith_r1cs hg.1.1.2 hg.1.1.1.1.1.2,
        ← Pallas.ofCycleInstance_toCycleInstanceWith_r1cs hg'.1.1.2 hg'.1.1.1.1.1.2, hf1]
    · rw [← BellaNova.Pallas.Affine.ofCurvePoint_toCurvePoint hg.1.2,
        ← BellaNova.Pallas.Affine.ofCurvePoint_toCurvePoint hg'.1.2, hc1]
  have hprog_eq :
      (do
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
          then some ((U1, u2), (r, wOut), [q]) else none) =
      nifsProgFull (F_base := PallasFp) (F_scalar := VestaFp)
        (Comm := BellaNova.Pallas.Affine) (Jac := BellaNova.Pallas.Jacobian)
        (CK := BellaNova.Pallas.GeneratorParams) (StdInst := Pallas.R1CSInstance)
        (RelInst := Pallas.RelaxedR1CSInstance) (G := Pallas.PallasCurve)
        ck shape wLen eLen guards (Pallas.toCycleNIFSInput ppSecondary) prover := by
    refine bind_congr fun ⟨U1, u2, commT, wOut⟩ => ?_
    dsimp only [guards]
    by_cases h1 : (U1.x.size != 2 || u2.x.size != 2 ||
        !U1.commW.isOnCurve || !U1.commE.isOnCurve ||
        !u2.commW.isOnCurve || !commT.isOnCurve) = true
    · simp [h1]
    · have h1f : (U1.x.size != 2 || u2.x.size != 2 ||
          !U1.commW.isOnCurve || !U1.commE.isOnCurve ||
          !u2.commW.isOnCurve || !commT.isOnCurve) = false := Bool.eq_false_iff.mpr h1
      by_cases h2 : U1.u.toNat + 2 ^ nifsChallBits ≥ min Pasta.p Pasta.q <;> simp [h1f, h2]
      rfl
  rw [hprog_eq]
  have hres := generic_nifs_rom_knowledge_soundness
    (F_base := PallasFp) (F_scalar := VestaFp) (C := Pallas.instLawfulCommitmentCurvePallas)
    (instMod := FieldModel.moduleOfOrderDvd hPed.order_dvd)
    nifsBins nifsBins_add_one
    (by change 2 ^ 128 < Pasta.p; decide) (by change 2 ^ 128 < Pasta.q; decide)
    ck hPed rfl shape wLen eLen Q hlen guards (Pallas.toCycleNIFSInput ppSecondary) hGuards hInj prover hQ
  dsimp only at hres
  dsimp only [PallasNIFSROSpec, pallasSatRelaxedAt, pallasSatAt, pallasPedersenBasis]
  rw [show FieldModel.modulus PallasFp = Pasta.p from rfl] at hres
  refine ⟨hres.1, hres.2.trans_eq ?_⟩
  refine congrArg (nifsROMError Pasta.p Q + ·) ?_
  refine congrArg prEvent (bind_congr fun ⟨⟨full?, out?⟩, _⟩ => ?_)
  simp only [pure_bind]
  rcases full? with _ | ⟨U1, u2⟩ <;> rcases out? with _ | ⟨⟨W1, W2⟩ | coeffs⟩ <;> rfl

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
  refine ⟨nifsRewinder VestaFp PallasFp nifsBins wLen eLen, ?_⟩
  intro ck hPed hlen ppPrimary prover hQ
  dsimp only
  let : Module PallasFp Vesta.VestaCurve := FieldModel.moduleOfOrderDvd hPed.order_dvd
  let guards : Vesta.RelaxedR1CSInstance → Vesta.R1CSInstance → BellaNova.Vesta.Affine → Bool :=
    fun U1 u2 commT =>
      !(U1.x.size != 2 || u2.x.size != 2 ||
        !U1.commW.isOnCurve || !U1.commE.isOnCurve ||
        !u2.commW.isOnCurve || !commT.isOnCurve ||
        decide (U1.u.toNat + 2 ^ nifsChallBits ≥ min Pasta.p Pasta.q))
  have hGuards : ∀ U1 u2 commT, guards U1 u2 commT = true →
      U1.commW.isOnCurve = true ∧ U1.commE.isOnCurve = true ∧
      u2.commW.isOnCurve = true ∧ commT.isOnCurve = true ∧
      U1.x.size = 2 ∧ u2.x.size = 2 := by
    intro U1 u2 commT hg
    simp only [guards, Bool.not_eq_true', Bool.or_eq_false_iff, bne_eq_false_iff_eq,
      Bool.not_eq_false'] at hg
    exact ⟨hg.1.1.1.1.2, hg.1.1.1.2, hg.1.1.2, hg.1.2, hg.1.1.1.1.1.1, hg.1.1.1.1.1.2⟩
  have hInj : ∀ U1 U1' u2 u2' commT commT',
      guards U1 u2 commT = true → guards U1' u2' commT' = true →
      Vesta.toCycleNIFSInput ppPrimary U1 u2 commT =
        Vesta.toCycleNIFSInput ppPrimary U1' u2' commT' →
      U1 = U1' ∧ u2 = u2' ∧ commT = commT' := by
    intro U1 U1' u2 u2' commT commT' hg hg' hq
    simp only [guards, Bool.not_eq_true', Bool.or_eq_false_iff, bne_eq_false_iff_eq,
      Bool.not_eq_false', decide_eq_false_iff_not, not_le] at hg hg'
    have hr1 : U1.toCycleInstanceWith 2 = U1'.toCycleInstanceWith 2 := congrArg (·.running) hq
    have hf1 : u2.toCycleInstanceWith 2 = u2'.toCycleInstanceWith 2 := congrArg (·.fresh) hq
    have hc1 : commT.toCurvePoint = commT'.toCurvePoint := congrArg (·.commT) hq
    refine ⟨?_, ?_, ?_⟩
    · rw [← Vesta.ofCycleInstance_toCycleInstanceWith_relaxed
          hg.1.1.1.1.2 hg.1.1.1.2 hg.1.1.1.1.1.1,
        ← Vesta.ofCycleInstance_toCycleInstanceWith_relaxed
          hg'.1.1.1.1.2 hg'.1.1.1.2 hg'.1.1.1.1.1.1, hr1]
    · rw [← Vesta.ofCycleInstance_toCycleInstanceWith_r1cs hg.1.1.2 hg.1.1.1.1.1.2,
        ← Vesta.ofCycleInstance_toCycleInstanceWith_r1cs hg'.1.1.2 hg'.1.1.1.1.1.2, hf1]
    · rw [← BellaNova.Vesta.Affine.ofCurvePoint_toCurvePoint hg.1.2,
        ← BellaNova.Vesta.Affine.ofCurvePoint_toCurvePoint hg'.1.2, hc1]
  have hprog_eq :
      (do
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
          then some ((U1, u2), (r, wOut), [q]) else none) =
      nifsProgFull (F_base := VestaFp) (F_scalar := PallasFp)
        (Comm := BellaNova.Vesta.Affine) (Jac := BellaNova.Vesta.Jacobian)
        (CK := BellaNova.Vesta.GeneratorParams) (StdInst := Vesta.R1CSInstance)
        (RelInst := Vesta.RelaxedR1CSInstance) (G := Vesta.VestaCurve)
        ck shape wLen eLen guards (Vesta.toCycleNIFSInput ppPrimary) prover := by
    refine bind_congr fun ⟨U1, u2, commT, wOut⟩ => ?_
    dsimp only [guards]
    by_cases h1 : (U1.x.size != 2 || u2.x.size != 2 ||
        !U1.commW.isOnCurve || !U1.commE.isOnCurve ||
        !u2.commW.isOnCurve || !commT.isOnCurve) = true
    · simp [h1]
    · have h1f : (U1.x.size != 2 || u2.x.size != 2 ||
          !U1.commW.isOnCurve || !U1.commE.isOnCurve ||
          !u2.commW.isOnCurve || !commT.isOnCurve) = false := Bool.eq_false_iff.mpr h1
      by_cases h2 : U1.u.toNat + 2 ^ nifsChallBits ≥ min Pasta.p Pasta.q <;> simp [h1f, h2]
      rfl
  rw [hprog_eq]
  have hres := generic_nifs_rom_knowledge_soundness
    (F_base := VestaFp) (F_scalar := PallasFp) (C := Vesta.instLawfulCommitmentCurveVesta)
    (instMod := FieldModel.moduleOfOrderDvd hPed.order_dvd)
    nifsBins nifsBins_add_one
    (by change 2 ^ 128 < Pasta.q; decide) (by change 2 ^ 128 < Pasta.p; decide)
    ck hPed rfl shape wLen eLen Q hlen guards (Vesta.toCycleNIFSInput ppPrimary) hGuards hInj prover hQ
  dsimp only at hres
  dsimp only [VestaNIFSROSpec, vestaSatRelaxedAt, vestaSatAt, vestaPedersenBasis]
  rw [show FieldModel.modulus VestaFp = Pasta.q from rfl] at hres
  refine ⟨hres.1, hres.2.trans_eq ?_⟩
  refine congrArg (nifsROMError Pasta.q Q + ·) ?_
  refine congrArg prEvent (bind_congr fun ⟨⟨full?, out?⟩, _⟩ => ?_)
  simp only [pure_bind]
  rcases full? with _ | ⟨U1, u2⟩ <;> rcases out? with _ | ⟨⟨W1, W2⟩ | coeffs⟩ <;> rfl

private lemma freezeCoins_map {ι α β : Type} {roSpec : OracleSpec ι}
    (tape : (p : Nat × Nat) → Fin (p.1 + 1)) (f : α → β)
    (oa : OracleComp (unifSpec + roSpec) α) (ctr : Nat → Nat) :
    freezeCoins tape (f <$> oa) ctr = f <$> freezeCoins tape oa ctr := by
  rw [map_eq_bind_pure_comp, freezeCoins_bind_pureRO _ _ _ (fun _ _ _ => rfl)]
  simp only [Function.comp_def, freezeCoins_pure]
  rw [map_eq_bind_pure_comp]
  rfl

private lemma freezeCoins_withVerifierForkQueries {ι α : Type} {roSpec : OracleSpec ι}
    (tape : (p : Nat × Nat) → Fin (p.1 + 1)) (oa : OracleComp roSpec α) (ctr : Nat → Nat) :
    freezeCoins tape (withVerifierForkQueries oa) ctr = withForkLog oa := by
  let logger : QueryImpl roSpec (StateT (Array ι) (OracleComp (unifSpec + roSpec))) :=
    ⟨fun q => do modify (·.push q); StateT.lift (liftM (roSpec.query q))⟩
  have hlog : ∀ {γ : Type} (ob : OracleComp roSpec γ) (arr : Array ι) (c : Nat → Nat),
      freezeCoins tape (Prod.map id Array.toList <$> (simulateQ logger ob).run arr) c =
        (fun p => (p.1, arr.toList ++ p.2)) <$> withForkLog ob := by
    intro γ ob
    induction ob using OracleComp.inductionOn with
    | pure x =>
        intro arr c
        rw [simulateQ_pure, StateT.run_pure, map_pure, withForkLog_pure, map_pure, freezeCoins_pure]
        simp
    | query_bind q k ih =>
        intro arr c
        rw [simulateQ_bind, simulateQ_spec_query, StateT.run_bind]
        simp only [logger, StateT.run_bind, StateT.run_modify, StateT.run_lift,
          bind_assoc, pure_bind, map_bind]
        rw [freezeCoins_liftRO_query_bind, withForkLog_query_bind, map_bind]
        refine bind_congr fun v => ?_
        rw [ih v (arr.push q) c]
        simp only [map_eq_bind_pure_comp, Function.comp_def, bind_assoc, pure_bind,
          Array.toList_push, List.append_assoc, List.singleton_append]
  have h0 := hlog oa #[] ctr
  simpa [withVerifierForkQueries] using h0

private def rnifsTr9 {F_scalar Comm Jac CK StdInst RelInst G : Type} [FieldModel F_scalar]
    [TranscriptField F_scalar] [AddCommGroup G] [C : LawfulCommitmentCurve F_scalar Comm Jac CK StdInst RelInst G]
    (trOps : ROTranscriptOps F_scalar Comm) (tr0 : ROTranscript)
    (U1 : RelInst) (prf : RelaxedNIFSProof RelInst Comm) : ROTranscript :=
  let ops := C.rnifsOps
  let tr1 := trOps.absorbPoint tr0 "rnifs_U1_commW" (ops.instCommW U1)
  let tr2 := trOps.absorbPoint tr1 "rnifs_U1_commE" (ops.instCommE U1)
  let tr3 := trOps.absorbScalar tr2 "rnifs_U1_u" (ops.instU U1)
  let tr4 := trOps.absorbScalarArray tr3 "rnifs_U1_x" (ops.instX U1)
  let tr5 := trOps.absorbPoint tr4 "rnifs_U2_commW" (ops.instCommW prf.U2)
  let tr6 := trOps.absorbPoint tr5 "rnifs_U2_commE" (ops.instCommE prf.U2)
  let tr7 := trOps.absorbScalar tr6 "rnifs_U2_u" (ops.instU prf.U2)
  let tr8 := trOps.absorbScalarArray tr7 "rnifs_U2_x" (ops.instX prf.U2)
  trOps.absorbPoint tr8 "rnifs_commT" prf.commT

private lemma rnifsTr9_size_gt_68 {F_scalar Comm Jac CK StdInst RelInst G : Type}
    [FieldModel F_scalar] [TranscriptField F_scalar] [AddCommGroup G]
    [C : LawfulCommitmentCurve F_scalar Comm Jac CK StdInst RelInst G]
    {trOps : ROTranscriptOps F_scalar Comm}
    (hTrOps : LawfulROTranscriptOps F_scalar Comm (C.ipaOps).affineIsOnCurve trOps)
    (tr0 : ROTranscript) (U1 : RelInst) (prf : RelaxedNIFSProof RelInst Comm) :
    68 < (rnifsTr9 (C := C) trOps tr0 U1 prf).buf.size := by
  dsimp only [rnifsTr9]
  rw [hTrOps.absorbPoint_eq, ByteArray.size_append, hTrOps.pointEnc_size]
  omega

private lemma isFirstRatchetQuery_rnifs (buf : ByteArray) (hbuf : 68 < buf.size) :
    isFirstRatchetQuery ["rnifs_rho"] (buf ++ encodeFramedHeaderBytes transcriptTagRatchet "rnifs_rho") = true :=
  isFirstRatchetQuery_of_mem (by simp)
    (isExpandQuery_false_of_size_lt (by rw [ByteArray.size_append, encodeFramedHeaderBytes_size]; omega))

private lemma rnifs_accepted_ofCanonical_ne_zero {F : Type} [FieldModel F]
    {modLimbs : Limbs4} {ofCanonical : Limbs4 → F}
    (hMod : modLimbs.toNat = FieldModel.modulus F)
    (hBound : FieldModel.modulus F < 2 ^ 255)
    (hPos : 1 < FieldModel.modulus F)
    (hof : ∀ l : Limbs4, l.toNat < FieldModel.modulus F → ofCanonical l = (l.toNat : F))
    {d : Digest32} (hacc : digestAccepted modLimbs true d = true) :
    ofCanonical (bytesTo255BitLimbs4 d.toByteArray) ≠ 0 := by
  have hd := digestAccepted_digestIdx_eq hMod hBound hPos true hacc
  have hlt_idx := (digestIdx (FieldModel.modulus F) hPos true d).isLt
  simp only [↓reduceIte] at hlt_idx hd
  have h1 : 1 ≤ (bytesTo255BitLimbs4 d.toByteArray).toNat := by rw [hd.2]; omega
  have hlt : (bytesTo255BitLimbs4 d.toByteArray).toNat < FieldModel.modulus F := by rw [hd.2]; omega
  rw [hof _ hlt]
  intro h0
  have htn := congrArg FieldModel.toNat h0
  rw [FieldModel.toNat_natCast_of_lt hlt, FieldModel.toNat_zero] at htn
  omega

private lemma rnifs_transcript_extract_of_q_eq {F_scalar Comm Jac CK StdInst RelInst G : Type}
    [FieldModel F_scalar] [TranscriptField F_scalar] [AddCommGroup G]
    [C : LawfulCommitmentCurve F_scalar Comm Jac CK StdInst RelInst G]
    {trOps : ROTranscriptOps F_scalar Comm}
    (hTrOps : LawfulROTranscriptOps F_scalar Comm (C.ipaOps).affineIsOnCurve trOps)
    {tr0 tr0' : ROTranscript} {U1 U1' : RelInst} {prf prf' : RelaxedNIFSProof RelInst Comm}
    (h1W : C.ipaOps.affineIsOnCurve (C.rnifsOps.instCommW U1) = true)
    (h1E : C.ipaOps.affineIsOnCurve (C.rnifsOps.instCommE U1) = true)
    (h2W : C.ipaOps.affineIsOnCurve (C.rnifsOps.instCommW prf.U2) = true)
    (h2E : C.ipaOps.affineIsOnCurve (C.rnifsOps.instCommE prf.U2) = true)
    (hT : C.ipaOps.affineIsOnCurve prf.commT = true)
    (h1W' : C.ipaOps.affineIsOnCurve (C.rnifsOps.instCommW U1') = true)
    (h1E' : C.ipaOps.affineIsOnCurve (C.rnifsOps.instCommE U1') = true)
    (h2W' : C.ipaOps.affineIsOnCurve (C.rnifsOps.instCommW prf'.U2) = true)
    (h2E' : C.ipaOps.affineIsOnCurve (C.rnifsOps.instCommE prf'.U2) = true)
    (hT' : C.ipaOps.affineIsOnCurve prf'.commT = true)
    (hx1 : (C.rnifsOps.instX U1).size = (C.rnifsOps.instX U1').size)
    (hx2 : (C.rnifsOps.instX prf.U2).size = (C.rnifsOps.instX prf'.U2).size)
    (hq : (rnifsTr9 (C := C) trOps tr0 U1 prf).buf ++ encodeFramedHeaderBytes transcriptTagRatchet "rnifs_rho" =
      (rnifsTr9 (C := C) trOps tr0' U1' prf').buf ++ encodeFramedHeaderBytes transcriptTagRatchet "rnifs_rho") :
    U1 = U1' ∧ prf.U2 = prf'.U2 ∧ prf.commT = prf'.commT := by
  have hbuf9 : (rnifsTr9 (C := C) trOps tr0 U1 prf).buf = (rnifsTr9 (C := C) trOps tr0' U1' prf').buf :=
    (byteArray_append_right_inj_of_size_eq rfl hq).1
  dsimp only [rnifsTr9] at hbuf9
  obtain ⟨ht8, hcommT⟩ := lawfulROTranscriptOps_absorbPoint_inj hTrOps "rnifs_commT" hT hT' hbuf9
  obtain ⟨ht7, hx2_eq⟩ := lawfulROTranscriptOps_absorbScalarArray_inj hTrOps "rnifs_U2_x" hx2 (congrArg ROTranscript.buf ht8)
  obtain ⟨ht6, hu2_eq⟩ := lawfulROTranscriptOps_absorbScalar_inj hTrOps "rnifs_U2_u" (congrArg ROTranscript.buf ht7)
  obtain ⟨ht5, he2_eq⟩ := lawfulROTranscriptOps_absorbPoint_inj hTrOps "rnifs_U2_commE" h2E h2E' (congrArg ROTranscript.buf ht6)
  obtain ⟨ht4, hw2_eq⟩ := lawfulROTranscriptOps_absorbPoint_inj hTrOps "rnifs_U2_commW" h2W h2W' (congrArg ROTranscript.buf ht5)
  obtain ⟨ht3, hx1_eq⟩ := lawfulROTranscriptOps_absorbScalarArray_inj hTrOps "rnifs_U1_x" hx1 (congrArg ROTranscript.buf ht4)
  obtain ⟨ht2, hu1_eq⟩ := lawfulROTranscriptOps_absorbScalar_inj hTrOps "rnifs_U1_u" (congrArg ROTranscript.buf ht3)
  obtain ⟨ht1, he1_eq⟩ := lawfulROTranscriptOps_absorbPoint_inj hTrOps "rnifs_U1_commE" h1E h1E' (congrArg ROTranscript.buf ht2)
  obtain ⟨_, hw1_eq⟩ := lawfulROTranscriptOps_absorbPoint_inj hTrOps "rnifs_U1_commW" h1W h1W' (congrArg ROTranscript.buf ht1)
  exact ⟨C.relInst_ext hw1_eq he1_eq hu1_eq hx1_eq, C.relInst_ext hw2_eq he2_eq hu2_eq hx2_eq, hcommT⟩

private noncomputable def rnifsProgFull {F_scalar Comm Jac CK StdInst RelInst G : Type} [FieldModel F_scalar]
    [TranscriptField F_scalar] [AddCommGroup G] [C : LawfulCommitmentCurve F_scalar Comm Jac CK StdInst RelInst G]
    (ck : CK) (shape : R1CSShape F_scalar) (wLen eLen : Nat) (prefix_ : String)
    (trOps : ROTranscriptOps F_scalar Comm)
    (prover : OracleComp (unifSpec + Sha256ROSpec)
      (ROTranscript × RelInst × RelaxedNIFSProof RelInst Comm × RelaxedR1CSWitness F_scalar)) :
    OracleComp (unifSpec + Sha256ROSpec)
      (Option ((RelInst × RelInst) × (F_scalar × RelaxedR1CSWitness F_scalar) × List Sha256ROSpec.Domain)) := do
  let (tr0, U1, prf, wStar) ← prover
  if (C.rnifsOps.instX U1).size != shape.numPub then pure none
  else
    let ((ver, rho), forkQs) ← withVerifierForkQueries do
      let ver ← romVerifyRelaxedNIFS prefix_ C.rnifsOps trOps tr0 U1 prf
      let tr9 := rnifsTr9 (C := C) trOps tr0 U1 prf
      let (rho, _) ← trOps.squeezeNonZero tr9 "rnifs_rho"
      pure (ver, rho)
    match ver with
    | Except.ok (uStar, _) =>
        pure (if (Classical.propDecidable
            (@CommitmentModel.SatRelaxedAt F_scalar Comm Jac CK StdInst RelInst G _ _ _ C
              wLen eLen shape ck uStar wStar)).decide
          then some ((U1, prf.U2), (rho, wStar), forkQs)
          else none)
    | Except.error _ => pure none

private noncomputable def rnifsProgDet {F_scalar Comm Jac CK StdInst RelInst G : Type} [FieldModel F_scalar]
    [TranscriptField F_scalar] [AddCommGroup G] [C : LawfulCommitmentCurve F_scalar Comm Jac CK StdInst RelInst G]
    (ck : CK) (shape : R1CSShape F_scalar) (wLen eLen : Nat) (prefix_ : String)
    (trOps : ROTranscriptOps F_scalar Comm)
    (oaDet : OracleComp Sha256ROSpec
      (ROTranscript × RelInst × RelaxedNIFSProof RelInst Comm × RelaxedR1CSWitness F_scalar)) :
    OracleComp Sha256ROSpec
      (Option ((RelInst × RelInst) × (F_scalar × RelaxedR1CSWitness F_scalar) × List Sha256ROSpec.Domain)) := do
  let (tr0, U1, prf, wStar) ← oaDet
  if (C.rnifsOps.instX U1).size != shape.numPub then pure none
  else
    let ((ver, rho), forkQs) ← withForkLog do
      let ver ← romVerifyRelaxedNIFS prefix_ C.rnifsOps trOps tr0 U1 prf
      let tr9 := rnifsTr9 (C := C) trOps tr0 U1 prf
      let (rho, _) ← trOps.squeezeNonZero tr9 "rnifs_rho"
      pure (ver, rho)
    match ver with
    | Except.ok (uStar, _) =>
        pure (if (Classical.propDecidable
            (@CommitmentModel.SatRelaxedAt F_scalar Comm Jac CK StdInst RelInst G _ _ _ C
              wLen eLen shape ck uStar wStar)).decide
          then some ((U1, prf.U2), (rho, wStar), forkQs)
          else none)
    | Except.error _ => pure none

private lemma freezeCoins_rnifsProgFull {F_scalar Comm Jac CK StdInst RelInst G : Type}
    [FieldModel F_scalar] [TranscriptField F_scalar] [AddCommGroup G]
    [C : LawfulCommitmentCurve F_scalar Comm Jac CK StdInst RelInst G]
    (ck : CK) (shape : R1CSShape F_scalar) (wLen eLen : Nat) (prefix_ : String)
    (trOps : ROTranscriptOps F_scalar Comm)
    (prover : OracleComp (unifSpec + Sha256ROSpec)
      (ROTranscript × RelInst × RelaxedNIFSProof RelInst Comm × RelaxedR1CSWitness F_scalar))
    (tape : (p : Nat × Nat) → Fin (p.1 + 1)) (ctr : Nat → Nat) :
    freezeCoins tape (rnifsProgFull (C := C) ck shape wLen eLen prefix_ trOps prover) ctr =
      rnifsProgDet (C := C) ck shape wLen eLen prefix_ trOps (freezeCoins tape prover ctr) := by
  dsimp only [rnifsProgFull, rnifsProgDet]
  rw [freezeCoins_bind_pureRO]
  · congr 1; funext ⟨tr0, U1, prf, wStar⟩
    by_cases hsz : ((C.rnifsOps.instX U1).size != shape.numPub) = true
    · simp [hsz, freezeCoins_pure]
    · simp only [hsz, Bool.false_eq_true, ↓reduceIte]
      rw [freezeCoins_bind_pureRO]
      · rw [freezeCoins_withVerifierForkQueries]
        congr 1; funext ⟨⟨ver, rho⟩, forkQs⟩
        cases ver <;> simp [freezeCoins_pure]
      · intro ⟨⟨ver, rho⟩, forkQs⟩ c1 c2
        cases ver <;> simp [freezeCoins_pure]
  · intro ⟨tr0, U1, prf, wStar⟩ c1 c2
    by_cases hsz : ((C.rnifsOps.instX U1).size != shape.numPub) = true
    · simp [hsz, freezeCoins_pure]
    · simp only [hsz, Bool.false_eq_true, ↓reduceIte]
      rw [freezeCoins_bind_pureRO _ _ _ _ c1, freezeCoins_bind_pureRO _ _ _ _ c2]
      · simp only [freezeCoins_withVerifierForkQueries]
        congr 1; funext ⟨⟨ver, rho⟩, forkQs⟩
        cases ver <;> simp [freezeCoins_pure]
      · intro ⟨⟨ver, rho⟩, forkQs⟩ d1 d2; cases ver <;> simp [freezeCoins_pure]
      · intro ⟨⟨ver, rho⟩, forkQs⟩ d1 d2; cases ver <;> simp [freezeCoins_pure]

private lemma isTotalQueryBound_romVerifyRelaxedNIFS {F_scalar Comm Jac CK StdInst RelInst G : Type}
    [FieldModel F_scalar] [TranscriptField F_scalar] [AddCommGroup G]
    [C : LawfulCommitmentCurve F_scalar Comm Jac CK StdInst RelInst G]
    {trOps : ROTranscriptOps F_scalar Comm}
    (hTrOps : LawfulROTranscriptOps F_scalar Comm (C.ipaOps).affineIsOnCurve trOps)
    (prefix_ : String) (tr0 : ROTranscript) (U1 : RelInst) (prf : RelaxedNIFSProof RelInst Comm) :
    (romVerifyRelaxedNIFS prefix_ C.rnifsOps trOps tr0 U1 prf).IsTotalQueryBound
      (1 + transcriptSqueezeMaxAttempts) := by
  dsimp only [romVerifyRelaxedNIFS]
  split_ifs
  · exact (show (pure _ : OracleComp Sha256ROSpec _).IsTotalQueryBound 0 from by
      dsimp only [OracleComp.IsTotalQueryBound, OracleComp.IsQueryBound]; trivial).mono (Nat.zero_le _)
  · rw [← Nat.add_zero (1 + transcriptSqueezeMaxAttempts)]
    refine isTotalQueryBound_bind ?_ fun p => ?_
    · rw [hTrOps.squeezeNonZero_eq]
      exact isTotalQueryBound_squeezeWith hTrOps.modLimbs hTrOps.ofCanonical hTrOps.fallbackOne true _ _
    · split_ifs <;> (dsimp only [OracleComp.IsTotalQueryBound, OracleComp.IsQueryBound]; trivial)

private lemma isTotalQueryBound_rnifsProgDet {F_scalar Comm Jac CK StdInst RelInst G : Type}
    [FieldModel F_scalar] [TranscriptField F_scalar] [AddCommGroup G]
    [C : LawfulCommitmentCurve F_scalar Comm Jac CK StdInst RelInst G]
    {trOps : ROTranscriptOps F_scalar Comm}
    (hTrOps : LawfulROTranscriptOps F_scalar Comm (C.ipaOps).affineIsOnCurve trOps)
    (ck : CK) (shape : R1CSShape F_scalar) (wLen eLen Q : Nat) (prefix_ : String)
    (oaDet : OracleComp Sha256ROSpec
      (ROTranscript × RelInst × RelaxedNIFSProof RelInst Comm × RelaxedR1CSWitness F_scalar))
    (hQ : oaDet.IsTotalQueryBound Q) :
    (rnifsProgDet (C := C) ck shape wLen eLen prefix_ trOps oaDet).IsTotalQueryBound
      (Q + 2 * (1 + transcriptSqueezeMaxAttempts)) := by
  dsimp only [rnifsProgDet]
  refine isTotalQueryBound_bind hQ fun ⟨tr0, U1, prf, wStar⟩ => ?_
  split_ifs
  · exact (show (pure none : OracleComp Sha256ROSpec _).IsTotalQueryBound 0 from by
      dsimp only [OracleComp.IsTotalQueryBound, OracleComp.IsQueryBound]; trivial).mono (Nat.zero_le _)
  · rw [Nat.two_mul, ← Nat.add_zero ((1 + transcriptSqueezeMaxAttempts) + (1 + transcriptSqueezeMaxAttempts))]
    refine isTotalQueryBound_bind ?_ fun ⟨⟨ver, _⟩, _⟩ => ?_
    · refine isTotalQueryBound_withForkLog _ _ ?_
      refine isTotalQueryBound_bind (isTotalQueryBound_romVerifyRelaxedNIFS (C := C) hTrOps prefix_ tr0 U1 prf)
        fun _ => ?_
      rw [← Nat.add_zero (1 + transcriptSqueezeMaxAttempts)]
      refine isTotalQueryBound_bind ?_ fun _ => ?_
      · rw [hTrOps.squeezeNonZero_eq]
        exact isTotalQueryBound_squeezeWith hTrOps.modLimbs hTrOps.ofCanonical hTrOps.fallbackOne true _ _
      · dsimp only [OracleComp.IsTotalQueryBound, OracleComp.IsQueryBound]; trivial
    · cases ver <;> (dsimp only [OracleComp.IsTotalQueryBound, OracleComp.IsQueryBound]; trivial)

private def rnifsChildOC {F_scalar : Type} [FieldModel F_scalar]
    (modLimbs : Limbs4) (N : Nat)
    (pref : List Digest32) (b_r0 b_e0 : Nat) :
    Fin N → OracleComp (unifSpec + SeededRerunSpec Digest32 (F_scalar × RelaxedR1CSWitness F_scalar))
      (Option (Fin N × F_scalar × RelaxedR1CSWitness F_scalar)) := fun c => do
  let b : Fin 2 ← liftM (@OracleSpec.query _
    (unifSpec + SeededRerunSpec Digest32 (F_scalar × RelaxedR1CSWitness F_scalar)) (Sum.inl 1))
  let a' := digestWithIdx true c.val b
  let (res?, tape') ← liftM (@OracleSpec.query _
    (unifSpec + SeededRerunSpec Digest32 (F_scalar × RelaxedR1CSWitness F_scalar)) (Sum.inr (pref ++ [a'])))
  match res? with
  | some ((r', wOut'), slots') =>
      match scanSqueeze modLimbs true tape' slots' with
      | some (b_r', b_e', _) =>
          if b_r' == b_r0 && b_e' == b_e0 then pure (some (c, r', wOut')) else pure none
      | none => pure none
  | none => pure none

private def rnifsCoreRewinder {F_scalar : Type} [FieldModel F_scalar]
    (modLimbs : Limbs4) (nMod : Nat) (hPos : 1 < nMod) (wLen eLen : Nat) :
    GroupBlindROMRewinder Digest32 (F_scalar × RelaxedR1CSWitness F_scalar)
      ((RelaxedR1CSWitness F_scalar × RelaxedR1CSWitness F_scalar) ⊕
        (Option (Fin (max wLen eLen)) → F_scalar)) := fun ((r0, wOut0), slots0, tape0) =>
  match scanSqueeze modLimbs true tape0 slots0 with
  | none => pure none
  | some (b_r0, b_e0, _) =>
      if !(b_r0 < b_e0 && b_e0 < tape0.length) then pure none
      else
        let d0 := tape0.getD b_e0 default
        let c0 := digestIdx nMod hPos true d0
        let pref := tape0.take b_e0
        do
          let rest ← Rewinding.collectChildren
            (fun m => liftM (@OracleSpec.query _
              (unifSpec + SeededRerunSpec Digest32 (F_scalar × RelaxedR1CSWitness F_scalar)) (Sum.inl m)))
            (rnifsChildOC modLimbs (nMod - 1) pref b_r0 b_e0) 2
            ((List.finRange (nMod - 1)).erase c0)
          match rest with
          | [(_, r1, wOut1), (_, r2, wOut2)] =>
              pure (some (rnifsScalarExtract3 wLen eLen r0 r1 r2 wOut0 wOut1 wOut2))
          | _ => pure none

private def rnifsRewinder {F_scalar : Type} [FieldModel F_scalar]
    (modLimbs : Limbs4) (nMod : Nat) (hPos : 1 < nMod) (wLen eLen Q : Nat) :
    GroupBlindROMRewinder Digest32 (F_scalar × RelaxedR1CSWitness F_scalar)
      ((RelaxedR1CSWitness F_scalar × RelaxedR1CSWitness F_scalar) ⊕
        (Option (Fin (max wLen eLen)) → F_scalar)) := fun inp =>
  if 3 * 2 ^ 127 ≤ Q then pure none else rnifsCoreRewinder modLimbs nMod hPos wLen eLen inp

private lemma detTrackedEval_repeat_eq (B : Nat) (modLimbs : Limbs4) (firstLabels : List String)
    (tape : List Digest32) {α : Type} (oa : OracleComp Sha256ROSpec α) (st : ROTrackState)
    (hc : CacheTapeInv tape st) :
    let res := detTrackedEval B modLimbs firstLabels tape oa st
    detTrackedEval B modLimbs firstLabels tape oa res.2 = res := by
  induction oa using OracleComp.inductionOn generalizing st with
  | pure x => simp [detTrackedEval_pure]
  | query_bind q k ih =>
      rw [detTrackedEval_query_bind]
      cases hq : st.cache.toFn q with
      | some v =>
          dsimp only
          have hpres := (detTrackedEval_cache_births_preserved B modLimbs firstLabels tape (k v) st q
            (by simp [hq])).1
          rw [detTrackedEval_query_bind, hpres, hq]
          exact ih v st hc
      | none =>
          dsimp only
          let d := tape.getD st.realized.size default
          let st1 := roTrackStep B modLimbs firstLabels q d st
          have hst1_q : st1.cache.toFn q = some d := by
            dsimp only [st1]; rw [roTrackStep_cache]; change Function.update st.cache.toFn q (some d) q = some d
            exact Function.update_self _ _ _
          have hpres := (detTrackedEval_cache_births_preserved B modLimbs firstLabels tape (k d) st1 q
            (by simp [hst1_q])).1
          rw [detTrackedEval_query_bind, hpres, hst1_q]
          exact ih d st1 (cacheTapeInv_step B modLimbs firstLabels tape q st hq hc)

private noncomputable def rnifsOkPred {F_scalar Comm Jac CK StdInst RelInst G : Type}
    [FieldModel F_scalar] [TranscriptField F_scalar] [AddCommGroup G]
    [C : LawfulCommitmentCurve F_scalar Comm Jac CK StdInst RelInst G]
    (ck : CK) (shape : R1CSShape F_scalar) (wLen eLen : Nat)
    (hlen : max wLen eLen ≤ (C.ckGens ck).size)
    (instMod : Module F_scalar G) :
    Option (RelInst × RelInst) ×
      Option ((RelaxedR1CSWitness F_scalar × RelaxedR1CSWitness F_scalar) ⊕
        (Option (Fin (max wLen eLen)) → F_scalar)) → Bool
  | (some (U1, U2), some (Sum.inl (W1, W2))) =>
      (Classical.propDecidable
        (@CommitmentModel.SatRelaxedAt F_scalar Comm Jac CK StdInst RelInst G _ _ _ C wLen eLen shape ck U1 W1 ∧
         @CommitmentModel.SatRelaxedAt F_scalar Comm Jac CK StdInst RelInst G _ _ _ C wLen eLen shape ck U2 W2)).decide
  | (some _, some (Sum.inr coeffs)) =>
      (Classical.propDecidable
        (coeffs ≠ 0 ∧ DiscreteLogRelation.representationEval (pedersenBasis ck (max wLen eLen) hlen) coeffs = 0)).decide
  | (_, _) => false

private lemma rnifs_detEval_accept_spec {F_scalar Comm Jac CK StdInst RelInst G : Type}
    [FieldModel F_scalar] [TranscriptField F_scalar] [AddCommGroup G]
    [C : LawfulCommitmentCurve F_scalar Comm Jac CK StdInst RelInst G]
    {trOps : ROTranscriptOps F_scalar Comm}
    (hTrOps : LawfulROTranscriptOps F_scalar Comm (C.ipaOps).affineIsOnCurve trOps)
    (ck : CK) (shape : R1CSShape F_scalar) (wLen eLen : Nat) (prefix_ : String)
    (oaDet : OracleComp Sha256ROSpec
      (ROTranscript × RelInst × RelaxedNIFSProof RelInst Comm × RelaxedR1CSWitness F_scalar))
    (tape : List Digest32) {U1 U2 : RelInst} {r0 : F_scalar}
    {wOut0 : RelaxedR1CSWitness F_scalar} {slots0 : List Nat}
    (hacc : (evalDetPure (fun _ d => d) default
      (rnifsProgDet (C := C) ck shape wLen eLen prefix_ trOps oaDet) tape).1 =
      some ((U1, U2), (r0, wOut0), slots0)) :
    let res_prv := detTrackedEval 1024 hTrOps.modLimbs ["rnifs_rho"] tape oaDet {}
    let st_full := (detTrackedEval 1024 hTrOps.modLimbs ["rnifs_rho"] tape
      (rnifsProgDet (C := C) ck shape wLen eLen prefix_ trOps oaDet) {}).2
    ∃ (tr0 : ROTranscript) (prf : RelaxedNIFSProof RelInst Comm),
      res_prv.1 = (tr0, U1, prf, wOut0) ∧ prf.U2 = U2 ∧
      (C.rnifsOps.instX U1).size = shape.numPub ∧
      (C.rnifsOps.instX prf.U2).size = shape.numPub ∧
      C.ipaOps.affineIsOnCurve (C.rnifsOps.instCommW U1) = true ∧
      C.ipaOps.affineIsOnCurve (C.rnifsOps.instCommE U1) = true ∧
      C.ipaOps.affineIsOnCurve (C.rnifsOps.instCommW prf.U2) = true ∧
      C.ipaOps.affineIsOnCurve (C.rnifsOps.instCommE prf.U2) = true ∧
      C.ipaOps.affineIsOnCurve prf.commT = true ∧
      @CommitmentModel.SatRelaxedAt F_scalar Comm Jac CK StdInst RelInst G _ _ _ C wLen eLen shape ck
        (RelaxedNIFSCore.foldInstance C.rnifsOps U1 prf.U2 prf.commT r0) wOut0 ∧
      match scanSqueeze hTrOps.modLimbs true tape slots0 with
      | none => 1 ≤ wBlock 1024 st_full
      | some (b_r0, b_e0, _) =>
          let q_r := (rnifsTr9 (C := C) trOps tr0 U1 prf).buf ++
            encodeFramedHeaderBytes transcriptTagRatchet "rnifs_rho"
          st_full.births q_r = some b_r0 ∧
          b_e0 < st_full.realized.size ∧
          digestAccepted hTrOps.modLimbs true (tape.getD b_e0 default) = true ∧
          r0 = hTrOps.ofCanonical (bytesTo255BitLimbs4 (tape.getD b_e0 default).toByteArray) ∧
          (∃ seed0 t0 d0, t0 < transcriptSqueezeMaxAttempts ∧
            st_full.cache.toFn q_r = some seed0 ∧
            tape.getD b_r0 default = seed0 ∧
            st_full.births (encodeExpandQueryBytes transcriptExpandDomainTag seed0 (UInt64.ofNat t0)) = some b_e0 ∧
            st_full.cache.toFn (encodeExpandQueryBytes transcriptExpandDomainTag seed0 (UInt64.ofNat t0)) = some d0 ∧
            tape.getD b_e0 default = d0) ∧
          (st_full.forbHit = false → b_r0 < b_e0) := by
  dsimp only
  let prog := rnifsProgDet (C := C) ck shape wLen eLen prefix_ trOps oaDet
  have hde := detTrackedEval_detEval 1024 hTrOps.modLimbs ["rnifs_rho"] tape prog {}
  dsimp only [evalDetPure] at hacc
  have hde_match : detEval (fun _ d => d) default tape prog ∅ (fun _ => none) #[] =
      ((detTrackedEval 1024 hTrOps.modLimbs ["rnifs_rho"] tape prog {}).1,
       (detTrackedEval 1024 hTrOps.modLimbs ["rnifs_rho"] tape prog {}).2.cache,
       (detTrackedEval 1024 hTrOps.modLimbs ["rnifs_rho"] tape prog {}).2.births,
       (detTrackedEval 1024 hTrOps.modLimbs ["rnifs_rho"] tape prog {}).2.realized) := hde.symm
  rw [hde_match] at hacc
  dsimp only at hacc
  let res_prv := detTrackedEval 1024 hTrOps.modLimbs ["rnifs_rho"] tape oaDet {}
  let tr0 := res_prv.1.1
  let U1' := res_prv.1.2.1
  let prf := res_prv.1.2.2.1
  let wStar := res_prv.1.2.2.2
  have hprv_out : res_prv.1 = (tr0, U1', prf, wStar) := rfl
  have hinv_prv := detTrackedEval_invariants 1024 hTrOps.modLimbs ["rnifs_rho"] tape oaDet {}
    (wellFormedWBlock_empty 1024 hTrOps.modLimbs) (cacheTapeInv_empty tape)
    (fun _ => forbOrderInv_empty ["rnifs_rho"])
  have hwf_prv : WellFormedWBlock 1024 hTrOps.modLimbs res_prv.2 := hinv_prv.1
  have hc_prv : CacheTapeInv tape res_prv.2 := hinv_prv.2.1
  have hfo_prv : res_prv.2.forbHit = false → ForbOrderInv ["rnifs_rho"] res_prv.2 := hinv_prv.2.2.1
  have hstep1 : detTrackedEval 1024 hTrOps.modLimbs ["rnifs_rho"] tape prog {} =
      detTrackedEval 1024 hTrOps.modLimbs ["rnifs_rho"] tape
        (if (C.rnifsOps.instX U1').size != shape.numPub then pure none
         else do
           let ((ver, rho), forkQs) ← withForkLog do
             let ver ← romVerifyRelaxedNIFS prefix_ C.rnifsOps trOps tr0 U1' prf
             let tr9 := rnifsTr9 (C := C) trOps tr0 U1' prf
             let (rho, _) ← trOps.squeezeNonZero tr9 "rnifs_rho"
             pure (ver, rho)
           match ver with
           | Except.ok (uStar, _) =>
               pure (if (Classical.propDecidable
                   (@CommitmentModel.SatRelaxedAt F_scalar Comm Jac CK StdInst RelInst G _ _ _ C
                     wLen eLen shape ck uStar wStar)).decide
                 then some ((U1', prf.U2), (rho, wStar), forkQs)
                 else none)
           | Except.error _ => pure none) res_prv.2 := by
    dsimp only [prog, rnifsProgDet]
    rw [detTrackedEval_bind]
  by_cases hsz1 : ((C.rnifsOps.instX U1').size != shape.numPub) = true
  · simp only [hstep1, hsz1, ↓reduceIte, detTrackedEval_pure] at hacc; simp at hacc
  · have hx1_size : (C.rnifsOps.instX U1').size = shape.numPub := by
      simpa [bne_iff_ne] using hsz1
    have hstep1' : detTrackedEval 1024 hTrOps.modLimbs ["rnifs_rho"] tape prog {} =
        detTrackedEval 1024 hTrOps.modLimbs ["rnifs_rho"] tape
          (do
            let ((ver, rho), forkQs) ← withForkLog do
              let ver ← romVerifyRelaxedNIFS prefix_ C.rnifsOps trOps tr0 U1' prf
              let tr9 := rnifsTr9 (C := C) trOps tr0 U1' prf
              let (rho, _) ← trOps.squeezeNonZero tr9 "rnifs_rho"
              pure (ver, rho)
            match ver with
            | Except.ok (uStar, _) =>
                pure (if (Classical.propDecidable
                    (@CommitmentModel.SatRelaxedAt F_scalar Comm Jac CK StdInst RelInst G _ _ _ C
                      wLen eLen shape ck uStar wStar)).decide
                  then some ((U1', prf.U2), (rho, wStar), forkQs)
                  else none)
            | Except.error _ => pure none) res_prv.2 := by
      simp only [hstep1, hsz1, Bool.false_eq_true, ↓reduceIte]
    by_cases hguard : (!C.rnifsOps.affineIsOnCurve (C.rnifsOps.instCommW U1') ||
        !C.rnifsOps.affineIsOnCurve (C.rnifsOps.instCommE U1') ||
        !C.rnifsOps.affineIsOnCurve (C.rnifsOps.instCommW prf.U2) ||
        !C.rnifsOps.affineIsOnCurve (C.rnifsOps.instCommE prf.U2) ||
        !C.rnifsOps.affineIsOnCurve prf.commT ||
        (C.rnifsOps.instX U1').size != (C.rnifsOps.instX prf.U2).size) = true
    · have hver_err : romVerifyRelaxedNIFS prefix_ C.rnifsOps trOps tr0 U1' prf =
          pure (Except.error (toString prefix_ ++ toString ".RelaxedNIFS.verify: invalid instance or commitment")) := by
        dsimp only [romVerifyRelaxedNIFS]; simp only [hguard, ↓reduceIte]
      rw [hstep1', hver_err] at hacc
      simp only [pure_bind, withForkLog_bind, withForkLog_pure, detTrackedEval_bind,
        detTrackedEval_pure] at hacc
      simp at hacc
    · have hg_parts : C.ipaOps.affineIsOnCurve (C.rnifsOps.instCommW U1') = true ∧
          C.ipaOps.affineIsOnCurve (C.rnifsOps.instCommE U1') = true ∧
          C.ipaOps.affineIsOnCurve (C.rnifsOps.instCommW prf.U2) = true ∧
          C.ipaOps.affineIsOnCurve (C.rnifsOps.instCommE prf.U2) = true ∧
          C.ipaOps.affineIsOnCurve prf.commT = true ∧
          (C.rnifsOps.instX U1').size = (C.rnifsOps.instX prf.U2).size := by
        have hgf : (!C.rnifsOps.affineIsOnCurve (C.rnifsOps.instCommW U1') ||
            !C.rnifsOps.affineIsOnCurve (C.rnifsOps.instCommE U1') ||
            !C.rnifsOps.affineIsOnCurve (C.rnifsOps.instCommW prf.U2) ||
            !C.rnifsOps.affineIsOnCurve (C.rnifsOps.instCommE prf.U2) ||
            !C.rnifsOps.affineIsOnCurve prf.commT ||
            (C.rnifsOps.instX U1').size != (C.rnifsOps.instX prf.U2).size) = false := by
          cases h : (!C.rnifsOps.affineIsOnCurve (C.rnifsOps.instCommW U1') ||
            !C.rnifsOps.affineIsOnCurve (C.rnifsOps.instCommE U1') ||
            !C.rnifsOps.affineIsOnCurve (C.rnifsOps.instCommW prf.U2) ||
            !C.rnifsOps.affineIsOnCurve (C.rnifsOps.instCommE prf.U2) ||
            !C.rnifsOps.affineIsOnCurve prf.commT ||
            (C.rnifsOps.instX U1').size != (C.rnifsOps.instX prf.U2).size) <;> simp_all
        simp only [Bool.or_eq_false_iff, Bool.not_eq_false', bne_eq_false_iff_eq] at hgf
        rw [C.rnifsOps_affineIsOnCurve] at hgf
        exact ⟨hgf.1.1.1.1.1, hgf.1.1.1.1.2, hgf.1.1.1.2, hgf.1.1.2, hgf.1.2, hgf.2⟩
      have hx2_size : (C.rnifsOps.instX prf.U2).size = shape.numPub :=
        hg_parts.2.2.2.2.2.symm.trans hx1_size
      let tr9 := rnifsTr9 (C := C) trOps tr0 U1' prf
      have htr9_sz : 68 < tr9.buf.size := rnifsTr9_size_gt_68 hTrOps tr0 U1' prf
      have hver_eq : romVerifyRelaxedNIFS prefix_ C.rnifsOps trOps tr0 U1' prf =
          (do let p ← trOps.squeezeNonZero tr9 "rnifs_rho"
              if (p.1 == 0) = true then
                pure (Except.error (toString prefix_ ++ toString ".RelaxedNIFS.verify: derived zero challenge"))
              else pure (Except.ok (RelaxedNIFSCore.foldInstance C.rnifsOps U1' prf.U2 prf.commT p.1, p.2))) := by
        dsimp only [romVerifyRelaxedNIFS]; simp only [hguard, Bool.false_eq_true, ↓reduceIte]; rfl
      let sq := trOps.squeezeNonZero tr9 "rnifs_rho"
      let res1 := detTrackedEval 1024 hTrOps.modLimbs ["rnifs_rho"] tape (withForkLog sq) res_prv.2
      have hsq_eq : sq = ROTranscript.squeezeWith hTrOps.modLimbs hTrOps.ofCanonical
          hTrOps.fallbackOne true tr9 "rnifs_rho" := by
        dsimp only [sq]; rw [hTrOps.squeezeNonZero_eq]
      have hres1_inv := detTrackedEval_invariants 1024 hTrOps.modLimbs ["rnifs_rho"] tape
        (withForkLog sq) res_prv.2 hwf_prv hc_prv hfo_prv
      have hres1_eq := detTrackedEval_withForkLog_eq 1024 hTrOps.modLimbs ["rnifs_rho"] tape sq res_prv.2
      have hrep := detTrackedEval_repeat_eq 1024 hTrOps.modLimbs ["rnifs_rho"] tape sq res_prv.2 hc_prv
      let res2 := detTrackedEval 1024 hTrOps.modLimbs ["rnifs_rho"] tape (withForkLog sq) res1.2
      have hres2_eq := detTrackedEval_withForkLog_eq 1024 hTrOps.modLimbs ["rnifs_rho"] tape sq res1.2
      have hst1_eq : (detTrackedEval 1024 hTrOps.modLimbs ["rnifs_rho"] tape sq res_prv.2).2 = res1.2 := by
        have := congrArg Prod.snd hres1_eq; exact this.symm
      have hres2_st : res2.2 = res1.2 :=
        calc res2.2
            = (detTrackedEval 1024 hTrOps.modLimbs ["rnifs_rho"] tape sq res1.2).2 :=
                congrArg Prod.snd hres2_eq
          _ = (detTrackedEval 1024 hTrOps.modLimbs ["rnifs_rho"] tape sq
                (detTrackedEval 1024 hTrOps.modLimbs ["rnifs_rho"] tape sq res_prv.2).2).2 := by
                rw [hst1_eq]
          _ = (detTrackedEval 1024 hTrOps.modLimbs ["rnifs_rho"] tape sq res_prv.2).2 :=
                congrArg Prod.snd hrep
          _ = res1.2 := hst1_eq
      have hres2_val : res2.1.1 = res1.1.1 :=
        calc res2.1.1
            = (detTrackedEval 1024 hTrOps.modLimbs ["rnifs_rho"] tape sq res1.2).1 :=
                congrArg Prod.fst hres2_eq
          _ = (detTrackedEval 1024 hTrOps.modLimbs ["rnifs_rho"] tape sq
                (detTrackedEval 1024 hTrOps.modLimbs ["rnifs_rho"] tape sq res_prv.2).2).1 := by
                rw [hst1_eq]
          _ = (detTrackedEval 1024 hTrOps.modLimbs ["rnifs_rho"] tape sq res_prv.2).1 :=
                congrArg Prod.fst hrep
          _ = res1.1.1 := (congrArg Prod.fst hres1_eq).symm
      rw [hver_eq] at hstep1'
      have hstep_sq : detTrackedEval 1024 hTrOps.modLimbs ["rnifs_rho"] tape prog {} =
          detTrackedEval 1024 hTrOps.modLimbs ["rnifs_rho"] tape
            (if (res1.1.1.1 == 0) = true then pure none
             else pure (if (Classical.propDecidable
                 (@CommitmentModel.SatRelaxedAt F_scalar Comm Jac CK StdInst RelInst G _ _ _ C
                   wLen eLen shape ck
                   (RelaxedNIFSCore.foldInstance C.rnifsOps U1' prf.U2 prf.commT res1.1.1.1) wStar)).decide
               then some ((U1', prf.U2), (res2.1.1.1, wStar), res1.1.2 ++ res2.1.2)
               else none)) res1.2 := by
        have htr9_fold : rnifsTr9 (C := C) trOps tr0 U1' prf = tr9 := rfl
        have hres1_fold : detTrackedEval 1024 hTrOps.modLimbs ["rnifs_rho"] tape
            (withForkLog (trOps.squeezeNonZero tr9 "rnifs_rho")) res_prv.2 = res1 := rfl
        have hres2_fold : detTrackedEval 1024 hTrOps.modLimbs ["rnifs_rho"] tape
            (withForkLog (trOps.squeezeNonZero tr9 "rnifs_rho")) res1.2 = res2 := rfl
        rw [hstep1']
        simp only [withForkLog_bind, detTrackedEval_bind, htr9_fold, hres1_fold]
        by_cases hz' : (res1.1.1.1 == 0) = true
        · simp only [hz', ↓reduceIte, withForkLog_pure, detTrackedEval_pure]
          rw [hres2_fold, hres2_st]
        · simp only [hz', Bool.false_eq_true, ↓reduceIte, withForkLog_pure, detTrackedEval_pure]
          rw [hres2_fold, hres2_st]
          simp only [List.append_nil]
      rw [hstep_sq] at hacc
      by_cases hz : (res1.1.1.1 == 0) = true
      · simp only [hz, ↓reduceIte, detTrackedEval_pure] at hacc; simp at hacc
      · simp only [hz, Bool.false_eq_true, ↓reduceIte, detTrackedEval_pure] at hacc
        by_cases hsat_b : (Classical.propDecidable
            (@CommitmentModel.SatRelaxedAt F_scalar Comm Jac CK StdInst RelInst G _ _ _ C
              wLen eLen shape ck
              (RelaxedNIFSCore.foldInstance C.rnifsOps U1' prf.U2 prf.commT res1.1.1.1) wStar)).decide = true
        · simp only [hsat_b, ↓reduceIte, Option.map_some, Option.some.injEq, Prod.mk.injEq] at hacc
          rcases hacc with ⟨⟨hU1eq, rfl⟩, ⟨hr0eq, hw0eq⟩, hsl0⟩
          have hst_full_eq : (detTrackedEval 1024 hTrOps.modLimbs ["rnifs_rho"] tape prog {}).2 = res1.2 := by
            rw [hstep_sq]; simp only [hz, Bool.false_eq_true, ↓reduceIte, detTrackedEval_pure]
          have hsat : @CommitmentModel.SatRelaxedAt F_scalar Comm Jac CK StdInst RelInst G _ _ _ C
              wLen eLen shape ck
              (RelaxedNIFSCore.foldInstance C.rnifsOps U1 prf.U2 prf.commT r0) wOut0 := by
            rw [← hU1eq, ← hw0eq, ← hr0eq, hres2_val]
            exact @of_decide_eq_true _ (Classical.propDecidable _) hsat_b
          have hprv_out' : res_prv.1 = (tr0, U1, prf, wOut0) := by
            rw [← hU1eq, ← hw0eq]
          have htr9_eq : rnifsTr9 (C := C) trOps tr0 U1 prf = tr9 := by
            dsimp only [tr9]; rw [← hU1eq]
          refine ⟨tr0, prf, hprv_out', rfl, by rw [← hU1eq]; exact hx1_size, hx2_size,
            by rw [← hU1eq]; exact hg_parts.1, by rw [← hU1eq]; exact hg_parts.2.1,
            hg_parts.2.2.1, hg_parts.2.2.2.1, hg_parts.2.2.2.2.1, hsat, ?_⟩
          have hsqw := detTrackedEval_withForkLog_squeezeWith 1024 ["rnifs_rho"] hTrOps.modLimbs
            hTrOps.ofCanonical hTrOps.fallbackOne true tr9 "rnifs_rho" tape res_prv.2 hc_prv hwf_prv hfo_prv
          rw [← hsq_eq] at hsqw
          rcases hsqw with ⟨seed0, b_r0, _, _, hcached, hbr, hseed, hrseed, _, _, hscan⟩
          have hst_ext := hscan res1.2 (res2.1.2.filterMap res1.2.births) fun q hq => by
            have hne := hcached q hq
            obtain ⟨b, hb⟩ : ∃ b, res1.2.births q = some b := by
              cases hb : res1.2.births q with
              | none => exact False.elim (hne ((hres1_inv.2.1.none_iff q).mpr hb))
              | some b => exact ⟨b, rfl⟩
            exact ⟨rfl, b, hb, (hres1_inv.2.1.births_ok q b hb).2.1⟩
          rw [List.filterMap_append] at hsl0
          have hsl0' : List.filterMap res1.2.births res1.1.2 ++ List.filterMap res1.2.births res2.1.2 = slots0 := hsl0
          have hst_ext' : match scanSqueeze hTrOps.modLimbs true tape slots0 with
              | none => res1.1.1.1 = hTrOps.fallbackOne ∧
                  ∀ t < transcriptSqueezeMaxAttempts, ∃ d,
                    res1.2.cache.toFn (encodeExpandQueryBytes transcriptExpandDomainTag seed0 (UInt64.ofNat t)) = some d ∧
                    digestAccepted hTrOps.modLimbs true d = false
              | some (b_r', b_e, tail') => b_r' = b_r0 ∧ tail' = res2.1.2.filterMap res1.2.births ∧
                  ∃ t, ∃ (_ : t < transcriptSqueezeMaxAttempts), ∃ d,
                    let q_t := encodeExpandQueryBytes transcriptExpandDomainTag seed0 (UInt64.ofNat t)
                    res1.2.births q_t = some b_e ∧ res1.2.cache.toFn q_t = some d ∧
                    tape.getD b_e default = d ∧ digestAccepted hTrOps.modLimbs true d = true ∧
                    res1.1.1.1 = hTrOps.ofCanonical (bytesTo255BitLimbs4 d.toByteArray) ∧
                    (res1.2.forbHit = false →
                      (isFirstRatchetQuery ["rnifs_rho"] (tr9.buf ++ encodeFramedHeaderBytes transcriptTagRatchet "rnifs_rho") = true ∨
                        ∃ s, ratchetSeedOf (tr9.buf ++ encodeFramedHeaderBytes transcriptTagRatchet "rnifs_rho") = some s ∧
                          s ∈ res1.2.reachable) →
                      seed0 ∈ res1.2.reachable ∧ b_r0 < b_e) := by
            rw [← hsl0']
            exact hst_ext
          rw [hst_full_eq]
          cases hsc : scanSqueeze hTrOps.modLimbs true tape slots0 with
          | none =>
              rw [hsc] at hst_ext'
              exact one_le_wBlock1024_of_missed_1024 hTrOps.modLimbs true res1.2 hres1_inv.1 seed0 hst_ext'.2
          | some p =>
              rcases p with ⟨b_r', b_e', tail'⟩
              rw [hsc] at hst_ext'
              rcases hst_ext' with ⟨rfl, _, t0, ht0, d0, hbe, hd0, htd, hacc_d, hr1, hforb_b⟩
              have hbe_lt : b_e' < res1.2.realized.size := (hres1_inv.2.1.births_ok _ b_e' hbe).1
              have hq_r_mem : isFirstRatchetQuery ["rnifs_rho"]
                  (tr9.buf ++ encodeFramedHeaderBytes transcriptTagRatchet "rnifs_rho") = true :=
                isFirstRatchetQuery_rnifs tr9.buf htr9_sz
              refine ⟨by rw [htr9_eq]; exact hbr, hbe_lt, by rw [htd]; exact hacc_d,
                by rw [← hr0eq, hres2_val, hr1, ← htd],
                ⟨seed0, t0, d0, ht0, by rw [htr9_eq]; exact hseed, hrseed, hbe, hd0, htd⟩,
                fun hnf => (hforb_b hnf (Or.inl hq_r_mem)).2⟩
        · simp only [hsat_b, Bool.false_eq_true, ↓reduceIte] at hacc; simp at hacc

private lemma rnifs_extracted_ok_of_forbHit_false {F_scalar Comm Jac CK StdInst RelInst G : Type}
    [FieldModel F_scalar] [TranscriptField F_scalar] [AddCommGroup G]
    [C : LawfulCommitmentCurve F_scalar Comm Jac CK StdInst RelInst G]
    {trOps : ROTranscriptOps F_scalar Comm}
    (hTrOps : LawfulROTranscriptOps F_scalar Comm (C.ipaOps).affineIsOnCurve trOps)
    (ck : CK) (hKey : LawfulCommitmentKey (C := C) ck) (shape : R1CSShape F_scalar) (wLen eLen : Nat)
    (hlen : max wLen eLen ≤ (C.ckGens ck).size) (prefix_ : String)
    (oaDet : OracleComp Sha256ROSpec
      (ROTranscript × RelInst × RelaxedNIFSProof RelInst Comm × RelaxedR1CSWitness F_scalar))
    (instMod : Module F_scalar G) (hMod : instMod = FieldModel.moduleOfOrderDvd hKey.order_dvd)
    (tape : List Digest32) {U1 U2 : RelInst} {r0 : F_scalar}
    {wOut0 : RelaxedR1CSWitness F_scalar} {slots0 : List Nat}
    (hacc0 : (evalDetPure (fun _ d => d) default
      (rnifsProgDet (C := C) ck shape wLen eLen prefix_ trOps oaDet) tape).1 =
      some ((U1, U2), (r0, wOut0), slots0))
    (hnf0 : (detTrackedEval 1024 hTrOps.modLimbs ["rnifs_rho"] tape
      (rnifsProgDet (C := C) ck shape wLen eLen prefix_ trOps oaDet) {}).2.forbHit = false)
    {b_r0 b_e0 : Nat} {tail0 : List Nat}
    (hscan0 : scanSqueeze hTrOps.modLimbs true tape slots0 = some (b_r0, b_e0, tail0))
    (Qrem : Nat)
    (hQrem : (rnifsProgDet (C := C) ck shape wLen eLen prefix_ trOps oaDet).IsTotalQueryBound Qrem)
    (hlen_tape : Qrem ≤ tape.length)
    (hPos : 1 < FieldModel.modulus F_scalar)
    {c1 c2 : Fin (FieldModel.modulus F_scalar - 1)} {b1 b2 : Fin 2}
    (hc01 : digestIdx (FieldModel.modulus F_scalar) hPos true (tape.getD b_e0 default) ≠ c1)
    (hc02 : digestIdx (FieldModel.modulus F_scalar) hPos true (tape.getD b_e0 default) ≠ c2)
    (hc12 : c1 ≠ c2)
    {rest1 rest2 : List Digest32} (hlen1 : Qrem ≤ (tape.take b_e0 ++ digestWithIdx true c1.val b1 :: rest1).length)
    (hlen2 : Qrem ≤ (tape.take b_e0 ++ digestWithIdx true c2.val b2 :: rest2).length)
    {full1 full2 : RelInst × RelInst} {r1 r2 : F_scalar} {wOut1 wOut2 : RelaxedR1CSWitness F_scalar}
    {slots1 slots2 : List Nat}
    (hacc1 : (evalDetPure (fun _ d => d) default
      (rnifsProgDet (C := C) ck shape wLen eLen prefix_ trOps oaDet)
      (tape.take b_e0 ++ digestWithIdx true c1.val b1 :: rest1)).1 =
      some (full1, (r1, wOut1), slots1))
    (hacc2 : (evalDetPure (fun _ d => d) default
      (rnifsProgDet (C := C) ck shape wLen eLen prefix_ trOps oaDet)
      (tape.take b_e0 ++ digestWithIdx true c2.val b2 :: rest2)).1 =
      some (full2, (r2, wOut2), slots2))
    {t1 t2 : List Nat}
    (hscan1 : scanSqueeze hTrOps.modLimbs true (tape.take b_e0 ++ digestWithIdx true c1.val b1 :: rest1) slots1 =
      some (b_r0, b_e0, t1))
    (hscan2 : scanSqueeze hTrOps.modLimbs true (tape.take b_e0 ++ digestWithIdx true c2.val b2 :: rest2) slots2 =
      some (b_r0, b_e0, t2)) :
    rnifsOkPred (C := C) ck shape wLen eLen hlen instMod
      (some (U1, U2), some (rnifsScalarExtract3 wLen eLen r0 r1 r2 wOut0 wOut1 wOut2)) = true := by
  have hsp0 := rnifs_detEval_accept_spec (C := C) hTrOps ck shape wLen eLen prefix_ oaDet tape hacc0
  rcases hsp0 with ⟨tr0, prf0, _, hU2_0, hx1_0, hx2_0, h1W0, h1E0, h2W0, h2E0, hT0, hsat0, hsc0⟩
  rw [hscan0] at hsc0
  rcases hsc0 with ⟨hbr0, hbe0_lt, hacc_d0, hr0_eq, _, hforb0⟩
  have hlt0 : b_r0 < b_e0 := hforb0 hnf0
  have hbe0_le_tape : b_e0 ≤ tape.length := by
    have hrl := detTrackedEval_realized_le 1024 hTrOps.modLimbs ["rnifs_rho"] tape
      (rnifsProgDet (C := C) ck shape wLen eLen prefix_ trOps oaDet) Qrem hQrem {}
    simp only [Array.size_empty, Nat.zero_add] at hrl
    omega
  have hchild : ∀ (c : Fin (FieldModel.modulus F_scalar - 1)) (b : Fin 2) (rest : List Digest32)
      (full' : RelInst × RelInst) (r' : F_scalar) (wOut' : RelaxedR1CSWitness F_scalar)
      (slots' : List Nat) (t' : List Nat),
      let tape' := tape.take b_e0 ++ digestWithIdx true c.val b :: rest
      Qrem ≤ tape'.length →
      (evalDetPure (fun _ d => d) default (rnifsProgDet (C := C) ck shape wLen eLen prefix_ trOps oaDet) tape').1 =
        some (full', (r', wOut'), slots') →
      scanSqueeze hTrOps.modLimbs true tape' slots' = some (b_r0, b_e0, t') →
      r' = hTrOps.ofCanonical (bytesTo255BitLimbs4 (digestWithIdx true c.val b).toByteArray) ∧
      @CommitmentModel.SatRelaxedAt F_scalar Comm Jac CK StdInst RelInst G _ _ _ C wLen eLen shape ck
        (RelaxedNIFSCore.foldInstance C.rnifsOps U1 U2 prf0.commT r') wOut' := by
    intro c b rest full' r' wOut' slots' t' tape' hlen' hacc' hscan'
    have hsp' := rnifs_detEval_accept_spec (C := C) hTrOps ck shape wLen eLen prefix_ oaDet tape' hacc'
    rcases hsp' with ⟨tr', prf', _, _, hx1', hx2', h1W', h1E', h2W', h2E', hT', hsat', hsc'⟩
    rw [hscan'] at hsc'
    rcases hsc' with ⟨hbr', _, _, hr'_eq, _, _⟩
    have htake_eq : ∀ t < b_r0, tape.getD t default = tape'.getD t default := by
      intro t ht
      have htb : t < (tape.take b_e0).length := by simp [List.length_take]; omega
      simp [tape', List.getD_eq_getElem?_getD, List.getElem?_append_left htb, List.getElem?_take_of_lt (by omega : t < b_e0)]
    have hb_eq0 := congrArg (fun x => x.2.2.1) (detTrackedEval_detEval 1024 hTrOps.modLimbs ["rnifs_rho"] tape
      (rnifsProgDet (C := C) ck shape wLen eLen prefix_ trOps oaDet) {})
    dsimp only at hb_eq0
    have hb_det0 : (detEval (fun _ d => d) default tape
        (rnifsProgDet (C := C) ck shape wLen eLen prefix_ trOps oaDet) ∅ (fun _ => none) #[]).2.2.1
        ((rnifsTr9 (C := C) trOps tr0 U1 prf0).buf ++
          encodeFramedHeaderBytes transcriptTagRatchet "rnifs_rho") = some b_r0 := by
      rw [← hb_eq0]; exact hbr0
    have hb_eq' := congrArg (fun x => x.2.2.1) (detTrackedEval_detEval 1024 hTrOps.modLimbs ["rnifs_rho"] tape'
      (rnifsProgDet (C := C) ck shape wLen eLen prefix_ trOps oaDet) {})
    dsimp only at hb_eq'
    have hb_det' : (detEval (fun _ d => d) default tape'
        (rnifsProgDet (C := C) ck shape wLen eLen prefix_ trOps oaDet) ∅ (fun _ => none) #[]).2.2.1
        ((rnifsTr9 (C := C) trOps tr' full'.1 prf').buf ++
          encodeFramedHeaderBytes transcriptTagRatchet "rnifs_rho") = some b_r0 := by
      rw [← hb_eq']; exact hbr'
    have hqr_eq := (detEval_slot_unique (fun _ d => d) default _ Qrem hQrem tape hlen_tape hb_det0
      tape' htake_eq hb_det').2.2
    have hx1_eq : (C.rnifsOps.instX U1).size = (C.rnifsOps.instX full'.1).size := hx1_0.trans hx1'.symm
    have hx2_eq : (C.rnifsOps.instX prf0.U2).size = (C.rnifsOps.instX prf'.U2).size := hx2_0.trans hx2'.symm
    obtain ⟨hU1_eq, hU2_eq, hT_eq⟩ := rnifs_transcript_extract_of_q_eq (C := C) hTrOps
      h1W0 h1E0 h2W0 h2E0 hT0 h1W' h1E' h2W' h2E' hT' hx1_eq hx2_eq hqr_eq
    have hget_be : tape'.getD b_e0 default = digestWithIdx true c.val b := by
      have hlen_take : (tape.take b_e0).length = b_e0 := by simp [List.length_take, hbe0_le_tape]
      simp [tape', List.getD_eq_getElem?_getD, hlen_take]
    refine ⟨by rw [hr'_eq, hget_be], ?_⟩
    rw [← hU1_eq, ← hU2_eq, hU2_0, ← hT_eq] at hsat'
    exact hsat'
  obtain ⟨hr1_eq, hsat1⟩ := hchild c1 b1 rest1 full1 r1 wOut1 slots1 t1 hlen1 hacc1 hscan1
  obtain ⟨hr2_eq, hsat2⟩ := hchild c2 b2 rest2 full2 r2 wOut2 slots2 t2 hlen2 hacc2 hscan2
  have hMod_lt : FieldModel.modulus F_scalar < 2 ^ 255 := by
    rw [← hTrOps.modLimbs_toNat]; exact hTrOps.modLimbs_lt
  have hd0 := digestAccepted_digestIdx_eq hTrOps.modLimbs_toNat hMod_lt hPos true hacc_d0
  have hr0_canon : r0 = hTrOps.ofCanonical (bytesTo255BitLimbs4
      (digestWithIdx true (digestIdx (FieldModel.modulus F_scalar) hPos true (tape.getD b_e0 default)).val
        (digestTopBit (tape.getD b_e0 default))).toByteArray) := by
    rw [hd0.1]; exact hr0_eq
  have h01 : r0 ≠ r1 := by
    rw [hr0_canon, hr1_eq]
    exact ofCanonical_digestWithIdx_ne hTrOps.ofCanonical hTrOps.ofCanonical_eq hMod_lt true hc01 _ _
  have h02 : r0 ≠ r2 := by
    rw [hr0_canon, hr2_eq]
    exact ofCanonical_digestWithIdx_ne hTrOps.ofCanonical hTrOps.ofCanonical_eq hMod_lt true hc02 _ _
  have h12 : r1 ≠ r2 := by
    rw [hr1_eq, hr2_eq]
    exact ofCanonical_digestWithIdx_ne hTrOps.ofCanonical hTrOps.ofCanonical_eq hMod_lt true hc12 _ _
  rw [← hU2_0] at hsat1 hsat2
  have hsound := rnifsScalarExtract3_sound (C := C) hKey shape hlen U1 prf0.U2 prf0.commT
    h1W0 h1E0 h2W0 h2E0 hT0 hx1_0 hx2_0 h01 h02 h12 hsat0 hsat1 hsat2
  subst hMod
  cases hx : rnifsScalarExtract3 wLen eLen r0 r1 r2 wOut0 wOut1 wOut2 with
  | inl p =>
      rcases p with ⟨W1, W2⟩
      rw [hx] at hsound
      dsimp only [rnifsOkPred]
      simp only [decide_eq_true_eq]
      rw [← hU2_0]
      exact hsound
  | inr coeffs =>
      rw [hx] at hsound
      dsimp only [rnifsOkPred]
      simp only [decide_eq_true_eq]
      exact hsound

private lemma rnifs_wBlock1024_le {F_scalar Comm Jac CK StdInst RelInst G : Type}
    [FieldModel F_scalar] [TranscriptField F_scalar] [AddCommGroup G]
    [C : LawfulCommitmentCurve F_scalar Comm Jac CK StdInst RelInst G]
    {trOps : ROTranscriptOps F_scalar Comm}
    (hTrOps : LawfulROTranscriptOps F_scalar Comm (C.ipaOps).affineIsOnCurve trOps)
    (ck : CK) (shape : R1CSShape F_scalar) (wLen eLen Q : Nat) (prefix_ : String)
    (oaDet : OracleComp Sha256ROSpec
      (ROTranscript × RelInst × RelaxedNIFSProof RelInst Comm × RelaxedR1CSWitness F_scalar))
    (hQ : oaDet.IsTotalQueryBound Q) :
    let : MeasurableSpace (List Digest32) := ⊤
    (∫⁻ tape : List Digest32,
      wBlock 1024 (detTrackedEval 1024 hTrOps.modLimbs ["rnifs_rho"] tape
        (rnifsProgDet (C := C) ck shape wLen eLen prefix_ trOps oaDet) {}).2
      ∂𝒟[sampleList (Ans := Digest32) (Q + 2 * (1 + transcriptSqueezeMaxAttempts))]) ≤
      ((Q : ℝ≥0∞) + 2) * squeezeTailBound := by
  dsimp only
  let : MeasurableSpace (List Digest32) := ⊤
  have hMod : hTrOps.modLimbs.toNat = FieldModel.modulus F_scalar := hTrOps.modLimbs_toNat
  have hBound : FieldModel.modulus F_scalar < 2 ^ 255 := by rw [← hMod]; exact hTrOps.modLimbs_lt
  have h254 : 2 ^ 254 < FieldModel.modulus F_scalar := hTrOps.two_pow_254_lt_mod
  let k1 : ROTranscript × RelInst × RelaxedNIFSProof RelInst Comm × RelaxedR1CSWitness F_scalar →
      OracleComp Sha256ROSpec Unit := fun (tr0, U1, prf, _) =>
    if (C.rnifsOps.instX U1).size != shape.numPub then pure ()
    else do
      let _ ← ROTranscript.squeezeWith hTrOps.modLimbs hTrOps.ofCanonical hTrOps.fallbackOne true
        (rnifsTr9 (C := C) trOps tr0 U1 prf) "rnifs_rho"
      pure ()
  have hk1_Q : ∀ a, (k1 a).IsTotalQueryBound (1 + transcriptSqueezeMaxAttempts) := by
    intro ⟨tr0, U1, prf, _⟩
    dsimp only [k1]
    split_ifs
    · exact (show (pure () : OracleComp Sha256ROSpec Unit).IsTotalQueryBound 0 from by
        dsimp only [OracleComp.IsTotalQueryBound, OracleComp.IsQueryBound]; trivial).mono (Nat.zero_le _)
    · rw [← Nat.add_zero (1 + transcriptSqueezeMaxAttempts)]
      exact isTotalQueryBound_bind (isTotalQueryBound_squeezeWith hTrOps.modLimbs hTrOps.ofCanonical
        hTrOps.fallbackOne true _ _) fun _ => by
        dsimp only [OracleComp.IsTotalQueryBound, OracleComp.IsQueryBound]; trivial
  have heq_st : ∀ tape : List Digest32,
      (detTrackedEval 1024 hTrOps.modLimbs ["rnifs_rho"] tape
        (rnifsProgDet (C := C) ck shape wLen eLen prefix_ trOps oaDet) {}).2 =
      (detTrackedEval 1024 hTrOps.modLimbs ["rnifs_rho"] tape (oaDet >>= k1) {}).2 := by
    intro tape
    dsimp only [rnifsProgDet]
    rw [detTrackedEval_bind, detTrackedEval_bind]
    let res_prv := detTrackedEval 1024 hTrOps.modLimbs ["rnifs_rho"] tape oaDet {}
    have hc_prv : CacheTapeInv tape res_prv.2 :=
      (detTrackedEval_invariants 1024 hTrOps.modLimbs ["rnifs_rho"] tape oaDet {}
        (wellFormedWBlock_empty 1024 hTrOps.modLimbs) (cacheTapeInv_empty tape)
        (fun _ => forbOrderInv_empty ["rnifs_rho"])).2.1
    change (detTrackedEval 1024 hTrOps.modLimbs ["rnifs_rho"] tape _ res_prv.2).2 =
      (detTrackedEval 1024 hTrOps.modLimbs ["rnifs_rho"] tape (k1 res_prv.1) res_prv.2).2
    rcases res_prv.1 with ⟨tr0, U1, prf, wStar⟩
    dsimp only [k1]
    by_cases hsz : ((C.rnifsOps.instX U1).size != shape.numPub) = true
    · simp [hsz, detTrackedEval_pure]
    · simp only [hsz, Bool.false_eq_true, ↓reduceIte]
      let tr9 := rnifsTr9 (C := C) trOps tr0 U1 prf
      let sq := ROTranscript.squeezeWith hTrOps.modLimbs hTrOps.ofCanonical hTrOps.fallbackOne true tr9 "rnifs_rho"
      have hsq_eq : trOps.squeezeNonZero tr9 "rnifs_rho" = sq := hTrOps.squeezeNonZero_eq.symm ▸ rfl
      by_cases hguard : (!C.rnifsOps.affineIsOnCurve (C.rnifsOps.instCommW U1) ||
          !C.rnifsOps.affineIsOnCurve (C.rnifsOps.instCommE U1) ||
          !C.rnifsOps.affineIsOnCurve (C.rnifsOps.instCommW prf.U2) ||
          !C.rnifsOps.affineIsOnCurve (C.rnifsOps.instCommE prf.U2) ||
          !C.rnifsOps.affineIsOnCurve prf.commT ||
          (C.rnifsOps.instX U1).size != (C.rnifsOps.instX prf.U2).size) = true
      · have hver_err : romVerifyRelaxedNIFS prefix_ C.rnifsOps trOps tr0 U1 prf =
            pure (Except.error (toString prefix_ ++ toString ".RelaxedNIFS.verify: invalid instance or commitment")) := by
          dsimp only [romVerifyRelaxedNIFS]; simp only [hguard, ↓reduceIte]
        dsimp only [tr9, sq] at hsq_eq
        rw [hver_err]
        simp only [pure_bind, withForkLog_bind, withForkLog_pure, detTrackedEval_bind, detTrackedEval_pure]
        have h1 := congrArg Prod.snd (detTrackedEval_withForkLog_eq 1024 hTrOps.modLimbs ["rnifs_rho"] tape
          (trOps.squeezeNonZero (rnifsTr9 (C := C) trOps tr0 U1 prf) "rnifs_rho") res_prv.2)
        dsimp only at h1
        rw [← hsq_eq]
        exact h1
      · have hver_eq : romVerifyRelaxedNIFS prefix_ C.rnifsOps trOps tr0 U1 prf =
            (do let p ← trOps.squeezeNonZero tr9 "rnifs_rho"
                if (p.1 == 0) = true then
                  pure (Except.error (toString prefix_ ++ toString ".RelaxedNIFS.verify: derived zero challenge"))
                else pure (Except.ok (RelaxedNIFSCore.foldInstance C.rnifsOps U1 prf.U2 prf.commT p.1, p.2))) := by
          dsimp only [romVerifyRelaxedNIFS]; simp only [hguard, Bool.false_eq_true, ↓reduceIte]; rfl
        rw [hver_eq, withForkLog_bind, detTrackedEval_bind]
        let res1 := detTrackedEval 1024 hTrOps.modLimbs ["rnifs_rho"] tape
          (withForkLog (trOps.squeezeNonZero tr9 "rnifs_rho")) res_prv.2
        have h1 := congrArg Prod.snd (detTrackedEval_withForkLog_eq 1024 hTrOps.modLimbs ["rnifs_rho"] tape
          (trOps.squeezeNonZero tr9 "rnifs_rho") res_prv.2)
        have hst1_eq : res1.2 = (detTrackedEval 1024 hTrOps.modLimbs ["rnifs_rho"] tape sq res_prv.2).2 := by
          dsimp only [res1]; rw [← hsq_eq]; exact h1
        have hrep := congrArg Prod.snd (detTrackedEval_repeat_eq 1024 hTrOps.modLimbs ["rnifs_rho"] tape sq res_prv.2 hc_prv)
        have h2 := congrArg Prod.snd (detTrackedEval_withForkLog_eq 1024 hTrOps.modLimbs ["rnifs_rho"] tape
          (trOps.squeezeNonZero tr9 "rnifs_rho") res1.2)
        have hst2_eq : (detTrackedEval 1024 hTrOps.modLimbs ["rnifs_rho"] tape
            (withForkLog (trOps.squeezeNonZero tr9 "rnifs_rho")) res1.2).2 = res1.2 :=
          calc (detTrackedEval 1024 hTrOps.modLimbs ["rnifs_rho"] tape
                (withForkLog (trOps.squeezeNonZero tr9 "rnifs_rho")) res1.2).2
              = (detTrackedEval 1024 hTrOps.modLimbs ["rnifs_rho"] tape
                  (trOps.squeezeNonZero tr9 "rnifs_rho") res1.2).2 := h2
            _ = (detTrackedEval 1024 hTrOps.modLimbs ["rnifs_rho"] tape sq res1.2).2 := by rw [← hsq_eq]
            _ = (detTrackedEval 1024 hTrOps.modLimbs ["rnifs_rho"] tape sq
                  (detTrackedEval 1024 hTrOps.modLimbs ["rnifs_rho"] tape sq res_prv.2).2).2 := by rw [hst1_eq]
            _ = (detTrackedEval 1024 hTrOps.modLimbs ["rnifs_rho"] tape sq res_prv.2).2 := hrep
            _ = res1.2 := hst1_eq.symm
        rw [detTrackedEval_bind (oa := sq) (k := fun _ => pure ()), detTrackedEval_pure]
        dsimp only
        by_cases hz : ((detTrackedEval 1024 hTrOps.modLimbs ["rnifs_rho"] tape
            (withForkLog (trOps.squeezeNonZero tr9 "rnifs_rho")) res_prv.2).1.1.1 == 0) = true
        · simp only [hz, ↓reduceIte, withForkLog_bind, withForkLog_pure, pure_bind, detTrackedEval_bind,
            detTrackedEval_pure]
          dsimp only [res1] at hst2_eq hst1_eq
          exact hst2_eq.trans hst1_eq
        · simp only [hz, Bool.false_eq_true, ↓reduceIte, withForkLog_bind, withForkLog_pure, pure_bind,
            detTrackedEval_bind, detTrackedEval_pure]
          dsimp only [res1] at hst2_eq hst1_eq
          exact hst2_eq.trans hst1_eq
  simp_rw [heq_st]
  have hsmp : sampleList (Ans := Digest32) (Q + 2 * (1 + transcriptSqueezeMaxAttempts)) =ᵈ
      (do let pref ← sampleList (Q + (1 + transcriptSqueezeMaxAttempts))
          let extra ← sampleList (1 + transcriptSqueezeMaxAttempts)
          pure (pref ++ extra)) := by
    rw [show Q + 2 * (1 + transcriptSqueezeMaxAttempts) =
      (Q + (1 + transcriptSqueezeMaxAttempts)) + (1 + transcriptSqueezeMaxAttempts) by omega]
    exact evalDistEq_sampleList_add _ _
  rw [hsmp.evalDist_eq, lintegral_evalDist_bind_of_discrete _ _ Measurable.of_discrete]
  have hQ_full : (oaDet >>= k1).IsTotalQueryBound (Q + (1 + transcriptSqueezeMaxAttempts)) :=
    isTotalQueryBound_bind hQ hk1_Q
  have hdrop : ∀ pref ∈ support (sampleList (Ans := Digest32) (Q + (1 + transcriptSqueezeMaxAttempts))),
      (∫⁻ x : List Digest32,
        wBlock 1024 (detTrackedEval 1024 hTrOps.modLimbs ["rnifs_rho"] x (oaDet >>= k1) {}).2
        ∂𝒟[do let extra ← sampleList (1 + transcriptSqueezeMaxAttempts); pure (pref ++ extra)]) =
      wBlock 1024 (detTrackedEval 1024 hTrOps.modLimbs ["rnifs_rho"] pref (oaDet >>= k1) {}).2 := by
    intro pref hpref
    have hlen_p := length_of_mem_support_sampleList (Q + (1 + transcriptSqueezeMaxAttempts)) pref hpref
    rw [lintegral_evalDist_bind_of_discrete _ _ Measurable.of_discrete]
    have hc : ∀ extra ∈ support (sampleList (Ans := Digest32) (1 + transcriptSqueezeMaxAttempts)),
        (∫⁻ x : List Digest32,
          wBlock 1024 (detTrackedEval 1024 hTrOps.modLimbs ["rnifs_rho"] x (oaDet >>= k1) {}).2
          ∂𝒟[(pure (pref ++ extra) : ProbComp (List Digest32))]) =
        wBlock 1024 (detTrackedEval 1024 hTrOps.modLimbs ["rnifs_rho"] pref (oaDet >>= k1) {}).2 := by
      intro extra _
      rw [evalDist_pure, MeasureTheory.lintegral_dirac,
        detTrackedEval_append_extra 1024 hTrOps.modLimbs ["rnifs_rho"] (oaDet >>= k1)
          (Q + (1 + transcriptSqueezeMaxAttempts)) hQ_full pref extra {} (by simp [hlen_p])]
    rw [MeasureTheory.lintegral_congr_ae (evalDist.ae_of_forall_mem_support _ _ MeasurableSet.of_discrete hc),
      MeasureTheory.lintegral_const, evalDist_apply_univ_eq_one, mul_one]
  rw [MeasureTheory.lintegral_congr_ae (evalDist.ae_of_forall_mem_support _ _ MeasurableSet.of_discrete hdrop)]
  have hk1_C : ∀ a (pref : List Digest32) (st : ROTrackState),
      st.realized.size = pref.length → WellFormedWBlock 1024 hTrOps.modLimbs st →
      (∫⁻ suff : List Digest32,
        wBlock 1024 (detTrackedEval 1024 hTrOps.modLimbs ["rnifs_rho"] (pref ++ suff) (k1 a) st).2
        ∂𝒟[sampleList (Ans := Digest32) (1 + transcriptSqueezeMaxAttempts)]) ≤
        wBlock 1024 st + squeezeTailBound := by
    intro ⟨tr0, U1, prf, _⟩ pref st hlen hwf
    dsimp only [k1]
    split_ifs
    · simp only [detTrackedEval_pure]
      rw [MeasureTheory.lintegral_const, evalDist_apply_univ_eq_one, mul_one]
      exact le_self_add
    · have hcongr : ∀ suff : List Digest32,
          wBlock 1024 (detTrackedEval 1024 hTrOps.modLimbs ["rnifs_rho"] (pref ++ suff)
            (do let _ ← ROTranscript.squeezeWith hTrOps.modLimbs hTrOps.ofCanonical hTrOps.fallbackOne true
                  (rnifsTr9 (C := C) trOps tr0 U1 prf) "rnifs_rho"
                pure ()) st).2 =
          wBlock 1024 (detTrackedEval 1024 hTrOps.modLimbs ["rnifs_rho"] (pref ++ suff)
            (ROTranscript.squeezeWith hTrOps.modLimbs hTrOps.ofCanonical hTrOps.fallbackOne true
              (rnifsTr9 (C := C) trOps tr0 U1 prf) "rnifs_rho") st).2 := fun suff => by
        rw [detTrackedEval_bind]; simp [detTrackedEval_pure]
      simp_rw [hcongr]
      exact lintegral_detTrackedEval_squeezeWith_wBlock1024_le hTrOps.modLimbs (FieldModel.modulus F_scalar)
        hMod hBound h254 hTrOps.ofCanonical hTrOps.fallbackOne true ["rnifs_rho"]
        (rnifsTr9 (C := C) trOps tr0 U1 prf) "rnifs_rho"
        (rnifsTr9_size_gt_68 hTrOps tr0 U1 prf) pref st hlen hwf
  have htop := lintegral_detTrackedEval_bind_wBlock1024_le hTrOps.modLimbs (FieldModel.modulus F_scalar)
    hMod hBound h254 ["rnifs_rho"] oaDet k1 (1 + transcriptSqueezeMaxAttempts) hk1_Q
    squeezeTailBound hk1_C Q hQ [] {} rfl (wellFormedWBlock_empty 1024 hTrOps.modLimbs)
  simp only [List.nil_append] at htop
  have hw0 : wBlock 1024 ({} : ROTrackState) = 0 := by simp [wBlock]
  rw [hw0, zero_add] at htop
  have hmul : (Q : ℝ≥0∞) * squeezeTailBound + squeezeTailBound ≤ ((Q : ℝ≥0∞) + 2) * squeezeTailBound := by
    rw [add_mul, two_mul]
    exact add_le_add le_rfl (by exact le_self_add)
  exact htop.trans hmul

private lemma rnifs_forbHit_le {F_scalar Comm Jac CK StdInst RelInst G : Type}
    [FieldModel F_scalar] [TranscriptField F_scalar] [AddCommGroup G]
    [C : LawfulCommitmentCurve F_scalar Comm Jac CK StdInst RelInst G]
    {trOps : ROTranscriptOps F_scalar Comm}
    (hTrOps : LawfulROTranscriptOps F_scalar Comm (C.ipaOps).affineIsOnCurve trOps)
    (ck : CK) (shape : R1CSShape F_scalar) (wLen eLen Q : Nat) (prefix_ : String)
    (oaDet : OracleComp Sha256ROSpec
      (ROTranscript × RelInst × RelaxedNIFSProof RelInst Comm × RelaxedR1CSWitness F_scalar))
    (hQ : oaDet.IsTotalQueryBound Q) :
    Pr{let tape ← sampleList (Ans := Digest32) (Q + 2 * (1 + transcriptSqueezeMaxAttempts))}[
      (detTrackedEval 1024 hTrOps.modLimbs ["rnifs_rho"] tape
        (rnifsProgDet (C := C) ck shape wLen eLen prefix_ trOps oaDet) {}).2.forbHit = true] ≤
      sha256BirthdayBound (Q + 2 * (1 + transcriptSqueezeMaxAttempts)) := by
  let rem := Q + 2 * (1 + transcriptSqueezeMaxAttempts)
  have hQprog := isTotalQueryBound_rnifsProgDet (C := C) hTrOps ck shape wLen eLen Q prefix_ oaDet hQ
  have hfb := prEvent_detTrackedEval_forbHit_le 1024 hTrOps.modLimbs ["rnifs_rho"]
    (rnifsProgDet (C := C) ck shape wLen eLen prefix_ trOps oaDet) rem hQprog [] {} rfl
  simp only [List.nil_append, Finset.card_empty, Nat.zero_mul, Nat.zero_add,
    show (false = true) ↔ False from by decide, ↓reduceIte] at hfb
  refine hfb.trans ?_
  dsimp only [sha256BirthdayBound]
  have hnum : (rem * (rem - 1) / 2) * 2 ≤ (rem + 2) * (rem + 1) :=
    (Nat.div_mul_le_self _ 2).trans (Nat.mul_le_mul (by omega) (by omega))
  calc ((rem * (rem - 1) / 2 : Nat) : ℝ≥0∞) / (2 ^ 256 : ℝ≥0∞)
      = ((rem * (rem - 1) / 2 : Nat) : ℝ≥0∞) * 2 / (2 * 2 ^ 256 : ℝ≥0∞) := by
          rw [mul_comm (2 : ℝ≥0∞) (2 ^ 256 : ℝ≥0∞), ENNReal.mul_div_mul_right _ _ (by norm_num) (by norm_num)]
    _ ≤ ((rem + 2) * (rem + 1) : Nat) / (2 * 2 ^ 256 : ℝ≥0∞) :=
          ENNReal.div_le_div_right (by exact_mod_cast hnum) _

private lemma digest32_toByteArray_inj : Function.Injective Digest32.toByteArray := by
  intro a b h
  have ha : a.toArray = b.toArray := congrArg ByteArray.data h
  exact Vector.toArray_inj.mp ha

private lemma encodeExpandQueryBytes_inj (tag : String) {s1 s2 : Digest32} {c1 c2 : UInt64}
    (h : encodeExpandQueryBytes tag s1 c1 = encodeExpandQueryBytes tag s2 c2) :
    s1 = s2 ∧ c1 = c2 := by
  dsimp only [encodeExpandQueryBytes] at h
  have hs_eq : (encodeUInt64LE c1).size = (encodeUInt64LE c2).size := by
    simp [encodeUInt64LE_size]
  obtain ⟨hpre, hc⟩ := byteArray_append_right_inj_of_size_eq hs_eq h
  have ht_eq : tag.toUTF8.size = tag.toUTF8.size := rfl
  obtain ⟨_, hs⟩ := byteArray_append_left_inj_of_size_eq ht_eq hpre
  exact ⟨digest32_toByteArray_inj hs, encodeUInt64LE_inj hc⟩

private lemma rnifs_evalDetPure_realized_eq {F_scalar Comm Jac CK StdInst RelInst G : Type}
    [FieldModel F_scalar] [TranscriptField F_scalar] [AddCommGroup G]
    [C : LawfulCommitmentCurve F_scalar Comm Jac CK StdInst RelInst G]
    {trOps : ROTranscriptOps F_scalar Comm}
    (hTrOps : LawfulROTranscriptOps F_scalar Comm (C.ipaOps).affineIsOnCurve trOps)
    (ck : CK) (shape : R1CSShape F_scalar) (wLen eLen : Nat) (prefix_ : String)
    (oaDet : OracleComp Sha256ROSpec
      (ROTranscript × RelInst × RelaxedNIFSProof RelInst Comm × RelaxedR1CSWitness F_scalar))
    (Q_full : Nat)
    (hQprog : (rnifsProgDet (C := C) ck shape wLen eLen prefix_ trOps oaDet).IsTotalQueryBound Q_full)
    (tape : List Digest32) (hlen : Q_full ≤ tape.length) :
    let prog := rnifsProgDet (C := C) ck shape wLen eLen prefix_ trOps oaDet
    let st_full := (detTrackedEval 1024 hTrOps.modLimbs ["rnifs_rho"] tape prog {}).2
    let res0 := evalDetPure (fun (_ : Sha256ROSpec.Domain) (d : Digest32) => d) default prog tape
    st_full.realized.size ≤ Q_full ∧
    res0.2 = tape.take st_full.realized.size ∧
    res0.2.length = st_full.realized.size ∧
    (∀ i < st_full.realized.size, res0.2.getD i default = tape.getD i default) ∧
    (∀ j ≤ st_full.realized.size, res0.2.take j = tape.take j) ∧
    (∀ {full0 r0 wOut0 slots0},
      res0.1 = some (full0, (r0, wOut0), slots0) →
      (∀ s ∈ slots0, s < st_full.realized.size) ∧
      scanSqueeze hTrOps.modLimbs true res0.2 slots0 =
        scanSqueeze hTrOps.modLimbs true tape slots0) := by
  dsimp only
  let prog := rnifsProgDet (C := C) ck shape wLen eLen prefix_ trOps oaDet
  have hde := detTrackedEval_detEval 1024 hTrOps.modLimbs ["rnifs_rho"] tape prog {}
  have hinv := detEval_invariants (fun (_ : Sha256ROSpec.Domain) (d : Digest32) => d) default tape
    prog Q_full hQprog ∅ (fun _ => none) #[] (by simpa using hlen) rfl (fun _ _ h => by simp at h)
  have hst_inv := detTrackedEval_invariants 1024 hTrOps.modLimbs ["rnifs_rho"] tape prog {}
    (wellFormedWBlock_empty 1024 hTrOps.modLimbs) (cacheTapeInv_empty tape)
    (fun _ => forbOrderInv_empty ["rnifs_rho"])
  have hsz_le : (detTrackedEval 1024 hTrOps.modLimbs ["rnifs_rho"] tape prog {}).2.realized.size ≤ Q_full := by
    have h := hinv.2.1
    rw [← hde] at h
    simpa using h
  have htake : (evalDetPure (fun (_ : Sha256ROSpec.Domain) (d : Digest32) => d) default prog tape).2 =
      tape.take (detTrackedEval 1024 hTrOps.modLimbs ["rnifs_rho"] tape prog {}).2.realized.size := by
    dsimp only [evalDetPure]
    rw [show (detTrackedEval 1024 hTrOps.modLimbs ["rnifs_rho"] tape prog {}).2.realized.size =
        (detEval (fun (_ : Sha256ROSpec.Domain) (d : Digest32) => d) default tape prog ∅ (fun _ => none) #[]).2.2.2.size from
      congrArg (fun x => x.2.2.2.size) hde]
    exact hinv.2.2.1
  have hlen_r : (evalDetPure (fun (_ : Sha256ROSpec.Domain) (d : Digest32) => d) default prog tape).2.length =
      (detTrackedEval 1024 hTrOps.modLimbs ["rnifs_rho"] tape prog {}).2.realized.size := by
    rw [htake, List.length_take]
    omega
  have hget : ∀ i < (detTrackedEval 1024 hTrOps.modLimbs ["rnifs_rho"] tape prog {}).2.realized.size,
      (evalDetPure (fun (_ : Sha256ROSpec.Domain) (d : Digest32) => d) default prog tape).2.getD i default =
        tape.getD i default := by
    intro i hi
    rw [htake, List.getD_eq_getElem?_getD, List.getElem?_take_of_lt hi, ← List.getD_eq_getElem?_getD]
  have htake_j : ∀ j ≤ (detTrackedEval 1024 hTrOps.modLimbs ["rnifs_rho"] tape prog {}).2.realized.size,
      (evalDetPure (fun (_ : Sha256ROSpec.Domain) (d : Digest32) => d) default prog tape).2.take j =
        tape.take j := by
    intro j hj
    rw [htake, List.take_take, Nat.min_eq_left hj]
  refine ⟨hsz_le, htake, hlen_r, hget, htake_j, ?_⟩
  intro full0 r0 wOut0 slots0 hacc
  dsimp only [evalDetPure] at hacc
  rw [← hde] at hacc
  dsimp only at hacc
  cases hout : (detTrackedEval 1024 hTrOps.modLimbs ["rnifs_rho"] tape prog {}).1 with
  | none => simp [hout] at hacc
  | some triple =>
      rcases triple with ⟨full', ⟨r', w'⟩, forkQs⟩
      simp only [hout, Option.map_some, Option.some.injEq, Prod.mk.injEq] at hacc
      rcases hacc with ⟨_, _, hsl⟩
      have hslots_lt : ∀ s ∈ slots0,
          s < (detTrackedEval 1024 hTrOps.modLimbs ["rnifs_rho"] tape prog {}).2.realized.size := by
        intro s hs
        rw [← hsl, List.mem_filterMap] at hs
        rcases hs with ⟨q, _, hbq⟩
        exact (hst_inv.2.1.births_ok q s hbq).1
      exact ⟨hslots_lt, scanSqueeze_eq_of_lt hTrOps.modLimbs true _ tape _ hget slots0 hslots_lt⟩

private noncomputable def rnifsExtraCalls {Full Proj Out : Type}
    (rerun : List Digest32 → ProbComp (Option (Full × Proj × List Nat) × List Digest32))
    (rewinder : GroupBlindROMRewinder Digest32 Proj Out)
    (v : Option (Full × Proj × List Nat) × List Digest32) : ℝ≥0∞ :=
  match v.1 with
  | none => 0
  | some (_, proj0, slots0) =>
      let liftCoins : QueryImpl unifSpec (StateT Nat ProbComp) :=
        { toFun := fun n => StateT.lift $[0..n] }
      let runHandler : QueryImpl (SeededRerunSpec Digest32 Proj) (StateT Nat ProbComp) :=
        { toFun := fun seed => do
            modify (· + 1)
            let (opt, ans) ← StateT.lift (rerun seed)
            pure (Option.map (fun x => (x.2.1, x.2.2)) opt, ans) }
      Rewinding.expectedCalls ((simulateQ (liftCoins + runHandler) (rewinder (proj0, slots0, v.2))).run 0)

private lemma expectedCalls_nifsFromDetView {Full Proj Out : Type}
    (rerun : List Digest32 → ProbComp (Option (Full × Proj × List Nat) × List Digest32))
    (rewinder : GroupBlindROMRewinder Digest32 Proj Out)
    (v : Option (Full × Proj × List Nat) × List Digest32) :
    Rewinding.expectedCalls (nifsFromDetView rerun rewinder v) =
      1 + rnifsExtraCalls rerun rewinder v := by
  rcases v with ⟨v1, v2⟩
  rcases v1 with _ | ⟨full0, proj0, slots0⟩
  · simp [nifsFromDetView, rnifsExtraCalls, Rewinding.expectedCalls_pure]
  · dsimp only [nifsFromDetView, rnifsExtraCalls]
    set mx := (simulateQ
      (({ toFun := fun n => StateT.lift $[0..n] } : QueryImpl unifSpec (StateT Nat ProbComp)) +
        ({ toFun := fun seed => do
            modify (· + 1)
            let x ← StateT.lift (rerun seed)
            pure (Option.map (fun y => (y.2.1, y.2.2)) x.1, x.2) } :
          QueryImpl (SeededRerunSpec Digest32 Proj) (StateT Nat ProbComp)))
      (rewinder (proj0, slots0, v2))).run 0
    have hcomp :
        (do let x ← mx; pure ((some full0, x.1), 1 + x.2)) =
          ((fun z : Option Out × Nat => ((some full0, z.1), z.2)) <$>
            ((fun z : Option Out × Nat => (z.1, z.2 + 1)) <$> mx)) := by
      rw [Functor.map_map]
      simp only [map_eq_bind_pure_comp]
      refine bind_congr fun ⟨o, c⟩ => ?_
      simp [Nat.add_comm]
    rw [hcomp, Rewinding.expectedCalls_map_output, expectedCalls_map_add_const, Nat.cast_one, add_comm]

private noncomputable def rnifsChildPure {F_scalar Comm Jac CK StdInst RelInst G : Type}
    [FieldModel F_scalar] [TranscriptField F_scalar] [AddCommGroup G]
    [C : LawfulCommitmentCurve F_scalar Comm Jac CK StdInst RelInst G]
    {trOps : ROTranscriptOps F_scalar Comm}
    (ck : CK) (shape : R1CSShape F_scalar) (wLen eLen : Nat) (prefix_ : String)
    (oaDet : OracleComp Sha256ROSpec
      (ROTranscript × RelInst × RelaxedNIFSProof RelInst Comm × RelaxedR1CSWitness F_scalar))
    (modLimbs : Limbs4) (N Q_full j : Nat)
    (pref : List Digest32) (b_r0 : Nat) :
    Fin N → ProbComp (Option (Fin N × F_scalar × RelaxedR1CSWitness F_scalar) × Nat) := fun c => do
  let a' ← sampleDigestFiber true N c
  let rest ← sampleList (Ans := Digest32) (Q_full - 1 - j)
  let res := evalDetPure (fun (_ : Sha256ROSpec.Domain) (d : Digest32) => d) default
    (rnifsProgDet (C := C) ck shape wLen eLen prefix_ trOps oaDet) (pref ++ a' :: rest)
  pure (match res.1 with
    | some (_, (r', wOut'), slots') =>
        match scanSqueeze modLimbs true (pref ++ a' :: rest) slots' with
        | some (b_r', b_e', _) => if b_r' == b_r0 && b_e' == j then some (c, r', wOut') else none
        | none => none
    | none => none, 1)

private lemma expectedCalls_rnifsChildPure {F_scalar Comm Jac CK StdInst RelInst G : Type}
    [FieldModel F_scalar] [TranscriptField F_scalar] [AddCommGroup G]
    [C : LawfulCommitmentCurve F_scalar Comm Jac CK StdInst RelInst G]
    {trOps : ROTranscriptOps F_scalar Comm}
    (ck : CK) (shape : R1CSShape F_scalar) (wLen eLen : Nat) (prefix_ : String)
    (oaDet : OracleComp Sha256ROSpec
      (ROTranscript × RelInst × RelaxedNIFSProof RelInst Comm × RelaxedR1CSWitness F_scalar))
    (modLimbs : Limbs4) (N Q_full j : Nat)
    (pref : List Digest32) (b_r0 : Nat) (c : Fin N) :
    Rewinding.expectedCalls (rnifsChildPure (C := C) (trOps := trOps)
      ck shape wLen eLen prefix_ oaDet modLimbs N Q_full j pref b_r0 c) = 1 := by
  let : MeasurableSpace Digest32 := ⊤
  let : DiscreteMeasurableSpace Digest32 := ⟨fun _ => trivial⟩
  let : MeasurableSpace (List Digest32) := ⊤
  let : DiscreteMeasurableSpace (List Digest32) := ⟨fun _ => trivial⟩
  dsimp only [rnifsChildPure]
  rw [Rewinding.expectedCalls_bind]
  calc ∫⁻ a', Rewinding.expectedCalls (do
          let rest ← sampleList (Ans := Digest32) (Q_full - 1 - j)
          let res := evalDetPure (fun _ d => d) default
            (rnifsProgDet (C := C) ck shape wLen eLen prefix_ trOps oaDet) (pref ++ a' :: rest)
          pure (_, 1)) ∂𝒟[sampleDigestFiber true N c]
      = ∫⁻ _, (1 : ℝ≥0∞) ∂𝒟[sampleDigestFiber true N c] := by
          refine MeasureTheory.lintegral_congr_ae (Filter.Eventually.of_forall fun a' => ?_)
          dsimp only
          rw [Rewinding.expectedCalls_bind]
          calc ∫⁻ rest, Rewinding.expectedCalls (pure (_, 1)) ∂𝒟[sampleList (Ans := Digest32) (Q_full - 1 - j)]
              = ∫⁻ _, (1 : ℝ≥0∞) ∂𝒟[sampleList (Ans := Digest32) (Q_full - 1 - j)] := by
                  simp [Rewinding.expectedCalls_pure]
            _ = 1 := by rw [MeasureTheory.lintegral_const, evalDist_apply_univ_eq_one, mul_one]
    _ = 1 := by rw [MeasureTheory.lintegral_const, evalDist_apply_univ_eq_one, mul_one]

private lemma rnifs_fiber_run_law {F_scalar Comm Jac CK StdInst RelInst G : Type}
    [FieldModel F_scalar] [TranscriptField F_scalar] [AddCommGroup G]
    [C : LawfulCommitmentCurve F_scalar Comm Jac CK StdInst RelInst G]
    {trOps : ROTranscriptOps F_scalar Comm}
    (hTrOps : LawfulROTranscriptOps F_scalar Comm (C.ipaOps).affineIsOnCurve trOps)
    (ck : CK) (hKey : LawfulCommitmentKey (C := C) ck) (shape : R1CSShape F_scalar)
    (wLen eLen Q Q_full : Nat)
    (hQlt_cut : Q < 3 * 2 ^ 127)
    (hlen : max wLen eLen ≤ (C.ckGens ck).size) (prefix_ : String)
    (instMod : Module F_scalar G) (hMod_inst : instMod = FieldModel.moduleOfOrderDvd hKey.order_dvd)
    (_hMod : hTrOps.modLimbs.toNat = FieldModel.modulus F_scalar)
    (hBound : FieldModel.modulus F_scalar < 2 ^ 255) (hPos : 1 < FieldModel.modulus F_scalar)
    (oaDet : OracleComp Sha256ROSpec
      (ROTranscript × RelInst × RelaxedNIFSProof RelInst Comm × RelaxedR1CSWitness F_scalar))
    (hQprog : (rnifsProgDet (C := C) ck shape wLen eLen prefix_ trOps oaDet).IsTotalQueryBound Q_full)
    (j : Nat) (hj : j < Q_full) (pref : List Digest32) (hpref : pref.length = j)
    (b_r0 : Nat) (hb_r0 : b_r0 < j)
    (c0 : Fin (FieldModel.modulus F_scalar - 1)) (a0 : Digest32) (rest0 : List Digest32)
    (ha0 : a0 ∈ support (sampleDigestFiber true (FieldModel.modulus F_scalar - 1) c0))
    (hrest0 : rest0 ∈ support (sampleList (Ans := Digest32) (Q_full - 1 - j))) :
    let progDet := rnifsProgDet (C := C) ck shape wLen eLen prefix_ trOps oaDet
    let rewinder := rnifsRewinder (F_scalar := F_scalar) hTrOps.modLimbs (FieldModel.modulus F_scalar) hPos wLen eLen Q
    let okPred := rnifsOkPred (C := C) ck shape wLen eLen hlen instMod
    let tape0 := pref ++ a0 :: rest0
    let res0 := evalDetPure (fun (_ : Sha256ROSpec.Domain) (d : Digest32) => d) default progDet tape0
    let runTape0 := nifsFromDetView (evalDetSeededRerunSpec (fun _ d => d) progDet) rewinder res0
    let childPure := rnifsChildPure (C := C) (trOps := trOps)
      ck shape wLen eLen prefix_ oaDet hTrOps.modLimbs (FieldModel.modulus F_scalar - 1) Q_full j pref b_r0
    let coll : Fin (FieldModel.modulus F_scalar - 1) →
        ProbComp (List (Fin (FieldModel.modulus F_scalar - 1) × F_scalar × RelaxedR1CSWitness F_scalar) × Nat) :=
      fun c => (Rewinding.collectChildren (fun m => StateT.lift $[0..m])
        (Rewinding.chargedChild childPure) 2
        ((List.finRange (FieldModel.modulus F_scalar - 1)).erase c)).run 0
    ∀ {full0 r0 wOut0 slots0 tail0},
      res0.1 = some (full0, (r0, wOut0), slots0) →
      scanSqueeze hTrOps.modLimbs true tape0 slots0 = some (b_r0, j, tail0) →
      j < res0.2.length →
      rnifsExtraCalls (evalDetSeededRerunSpec (fun _ d => d) progDet) rewinder res0 =
        Rewinding.expectedCalls (coll c0) ∧
      ((detTrackedEval 1024 hTrOps.modLimbs ["rnifs_rho"] tape0 progDet {}).2.forbHit = false →
        Pr{let r ← runTape0}[(r.1.1.isSome && !okPred r.1) = true] ≤
          1 - Pr{let t ← coll c0}[t.1.length = 2]) := by
  subst hMod_inst
  let : MeasurableSpace (List Digest32) := ⊤
  let : DiscreteMeasurableSpace (List Digest32) := ⟨fun _ => trivial⟩
  let : MeasurableSpace
      (Option (Fin (FieldModel.modulus F_scalar - 1) × F_scalar × RelaxedR1CSWitness F_scalar) × Nat) := ⊤
  let : DiscreteMeasurableSpace
      (Option (Fin (FieldModel.modulus F_scalar - 1) × F_scalar × RelaxedR1CSWitness F_scalar) × Nat) :=
    ⟨fun _ => trivial⟩
  intro progDet rewinder okPred tape0 res0 runTape0 childPure coll
    full0 r0 wOut0 slots0 tail0 hres0 hscan0 hjlt_real
  have hnot_cut : ¬ 3 * 2 ^ 127 ≤ Q := Nat.not_le.mpr hQlt_cut
  have hrl0 : rest0.length = Q_full - 1 - j := length_of_mem_support_sampleList _ rest0 hrest0
  have hlen_tape0 : Q_full ≤ tape0.length := by
    simp only [tape0, List.length_append, List.length_cons, hpref, hrl0]; omega
  have hreal0 := rnifs_evalDetPure_realized_eq (C := C) hTrOps ck shape wLen eLen prefix_ oaDet Q_full
    hQprog tape0 hlen_tape0
  have hscan0_real : scanSqueeze hTrOps.modLimbs true res0.2 slots0 = some (b_r0, j, tail0) := by
    rw [(hreal0.2.2.2.2.2 hres0).2, hscan0]
  have htake_pref : res0.2.take j = pref := by
    have hj_le : j ≤ (detTrackedEval 1024 hTrOps.modLimbs ["rnifs_rho"] tape0 progDet {}).2.realized.size := by
      rw [← hreal0.2.2.1]; exact hjlt_real.le
    rw [hreal0.2.2.2.2.1 j hj_le]
    simp [tape0, hpref]
  have hc0_eq : digestIdx (FieldModel.modulus F_scalar) hPos true (res0.2.getD j default) = c0 := by
    have hgetj : res0.2.getD j default = tape0.getD j default :=
      hreal0.2.2.2.1 j (by rw [← hreal0.2.2.1]; exact hjlt_real)
    have htapej : tape0.getD j default = a0 := by
      simp [tape0, List.getD_eq_getElem?_getD, hpref]
    dsimp only [sampleDigestFiber] at ha0
    simp only [mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at ha0
    rcases ha0 with ⟨b, _, rfl⟩
    rw [hgetj, htapej]
    have hfin := digestIdx_digestWithIdx (nMod := FieldModel.modulus F_scalar) hBound hPos true c0
      ⟨b.val, b.isLt⟩
    simpa using hfin
  let liftCoins : QueryImpl unifSpec (StateT Nat ProbComp) :=
    { toFun := fun n => StateT.lift $[0..n] }
  let runHandler :
      QueryImpl (SeededRerunSpec Digest32 (F_scalar × RelaxedR1CSWitness F_scalar)) (StateT Nat ProbComp) :=
    { toFun := fun seed => do
        modify (· + 1)
        let x ← StateT.lift (evalDetSeededRerunSpec (fun _ d => d) progDet seed)
        pure (Option.map (fun y => (y.2.1, y.2.2)) x.1, x.2) }
  let childOC := rnifsChildOC (F_scalar := F_scalar) hTrOps.modLimbs (FieldModel.modulus F_scalar - 1) pref b_r0 j
  let detChild : Fin (FieldModel.modulus F_scalar - 1) →
      ProbComp (Option (Fin (FieldModel.modulus F_scalar - 1) × F_scalar × RelaxedR1CSWitness F_scalar) × Nat) :=
    fun c => do
      let b : Fin 2 ← $[0..1]
      let a' := digestWithIdx true c.val b
      let (res?, tape') ← evalDetSeededRerunSpec (fun _ d => d) progDet (pref ++ [a'])
      let ansOpt := match res? with
        | some (_, (r', wOut'), slots') =>
            match scanSqueeze hTrOps.modLimbs true tape' slots' with
            | some (b_r', b_e', _) =>
                if b_r' == b_r0 && b_e' == j then some (c, r', wOut') else none
            | none => none
        | none => none
      pure (ansOpt, 1)
  have hchild_sim : ∀ c count,
      (simulateQ (liftCoins + runHandler) (childOC c)).run count =
        (Rewinding.chargedChild detChild c).run count := by
    intro c count
    dsimp only [childOC, rnifsChildOC, detChild, Rewinding.chargedChild]
    simp only [simulateQ_bind, simulateQ_spec_query, QueryImpl.add_apply_inl,
      QueryImpl.add_apply_inr, StateT.run_bind, map_bind]
    dsimp only [liftCoins, runHandler]
    simp only [StateT.run_mk, StateT.run_bind, StateT.run_lift, StateT.run_modify,
      StateT.run_pure, bind_assoc, pure_bind]
    refine bind_congr fun b => ?_
    refine bind_congr fun ⟨opt, ans⟩ => ?_
    rcases opt with _ | ⟨_, ⟨r', wOut'⟩, slots'⟩
    · simp
    · cases hsc : scanSqueeze hTrOps.modLimbs true ans slots' with
      | none => simp [hsc, simulateQ_pure, StateT.run_pure]
      | some p =>
          rcases p with ⟨b_r', b_e', t'⟩
          by_cases hcond : (b_r' == b_r0 && b_e' == j) = true <;>
            simp [hsc, hcond, simulateQ_pure, StateT.run_pure]
  have hdetChild_eq : ∀ c, detChild c =ᵈ childPure c := by
    intro c
    dsimp only [detChild, childPure, rnifsChildPure, sampleDigestFiber]
    rw [bind_assoc]
    refine EvalDistEq.bind_right _ fun b => ?_
    simp only [pure_bind]
    have hQ1 : progDet.IsTotalQueryBound ((Q_full - 1) + 1) := by
      rwa [Nat.sub_add_cancel (Nat.lt_of_le_of_lt (Nat.zero_le _) hj)]
    have hj_le : j ≤ Q_full - 1 := Nat.le_pred_of_lt hj
    have hsplit := evalDetSeededRerunSpec_slot_split (fun (_ : Sha256ROSpec.Domain) (d : Digest32) => d)
      default progDet (Q_full - 1) j hQ1 hj_le pref hpref (digestWithIdx true c.val ⟨b.val, b.isLt⟩)
    rw [show (Q_full - 1) - j = Q_full - 1 - j from rfl] at hsplit
    rw [map_eq_bind_pure_comp] at hsplit
    refine EvalDistEq.trans (EvalDistEq.bind_left hsplit _) ?_
    rw [bind_assoc]
    refine EvalDistEq.of_evalDist_eq ?_
    refine evalDist_bind_congr_of_support _ _ _ fun rest hrest => ?_
    simp only [Function.comp_apply, pure_bind]
    set a' := digestWithIdx true c.val ⟨b.val, b.isLt⟩
    set res' := evalDetPure (fun (_ : Sha256ROSpec.Domain) (d : Digest32) => d) default
      progDet (pref ++ a' :: rest)
    rcases hopt' : res'.1 with _ | ⟨full', ⟨r', wOut'⟩, slots'⟩
    · rfl
    · have hrl : rest.length = Q_full - 1 - j := length_of_mem_support_sampleList _ rest hrest
      have hlen' : Q_full ≤ (pref ++ a' :: rest).length := by
        simp only [List.length_append, List.length_cons, hpref, hrl]; omega
      have hreal' := rnifs_evalDetPure_realized_eq (C := C) hTrOps ck shape wLen eLen prefix_ oaDet
        Q_full hQprog (pref ++ a' :: rest) hlen'
      dsimp only [res', progDet] at hopt' ⊢
      rw [(hreal'.2.2.2.2.2 hopt').2]
  have hsim_coll :
      (simulateQ (liftCoins + runHandler)
        (Rewinding.collectChildren
          (fun m => liftM (@OracleSpec.query _
            (unifSpec + SeededRerunSpec Digest32 (F_scalar × RelaxedR1CSWitness F_scalar))
            (Sum.inl m)))
          childOC 2 ((List.finRange (FieldModel.modulus F_scalar - 1)).erase c0))).run 0 =ᵈ
      coll c0 := by
    rw [simulateQ_collectChildren_chargedChild liftCoins runHandler (fun _ => rfl)
      childOC detChild hchild_sim]
    exact collectChildren_evalDistEq ProbComp.uniformFin detChild childPure hdetChild_eq
      2 ((List.finRange (FieldModel.modulus F_scalar - 1)).erase c0) 0
  have hrun_eq :
      runTape0 =
        (do
          let rest ← (simulateQ (liftCoins + runHandler)
            (Rewinding.collectChildren
              (fun m => liftM (@OracleSpec.query _
                (unifSpec + SeededRerunSpec Digest32 (F_scalar × RelaxedR1CSWitness F_scalar))
                (Sum.inl m)))
              childOC 2 ((List.finRange (FieldModel.modulus F_scalar - 1)).erase c0))).run 0
          let out? := match rest.1 with
            | [(_, r1, wOut1), (_, r2, wOut2)] =>
                some (rnifsScalarExtract3 wLen eLen r0 r1 r2 wOut0 wOut1 wOut2)
            | _ => none
          pure ((some full0, out?), 1 + rest.2)) := by
    dsimp only [runTape0, nifsFromDetView]
    rw [hres0]
    dsimp only [rewinder, rnifsRewinder]
    simp only [hnot_cut, ↓reduceIte]
    dsimp only [rnifsCoreRewinder]
    rw [hscan0_real]
    have hlt_both : (b_r0 < j && j < res0.2.length) = true := by
      simp [hb_r0, hjlt_real]
    simp only [hlt_both, Bool.not_true, Bool.false_eq_true, ↓reduceIte, hc0_eq, htake_pref]
    rw [simulateQ_bind, StateT.run_bind (m := ProbComp), bind_assoc]
    refine bind_congr fun ⟨xs, extraCalls⟩ => ?_
    rcases xs with _ | ⟨x1, _ | ⟨x2, _ | xs⟩⟩ <;> simp [simulateQ_pure, StateT.run_pure]
  have hrun_law :
      runTape0 =ᵈ
        ((fun t : List (Fin (FieldModel.modulus F_scalar - 1) × F_scalar × RelaxedR1CSWitness F_scalar) × Nat =>
          ((some full0, match t.1 with
            | [(_, r1, wOut1), (_, r2, wOut2)] =>
                some (rnifsScalarExtract3 wLen eLen r0 r1 r2 wOut0 wOut1 wOut2)
            | _ => none), 1 + t.2)) <$> coll c0) := by
    rw [hrun_eq, map_eq_bind_pure_comp]
    exact EvalDistEq.bind_left hsim_coll _
  refine ⟨?_, ?_⟩
  · have hcomp := expectedCalls_nifsFromDetView
      (evalDetSeededRerunSpec (fun (_ : Sha256ROSpec.Domain) (d : Digest32) => d) progDet) rewinder res0
    have hex_eq : Rewinding.expectedCalls runTape0 = 1 + Rewinding.expectedCalls (coll c0) := by
      rw [Rewinding.expectedCalls_eq_of_evalDistEq hrun_law]
      have hmap_out := Rewinding.expectedCalls_map_output
        (g := fun xs : List (Fin (FieldModel.modulus F_scalar - 1) × F_scalar × RelaxedR1CSWitness F_scalar) =>
          match xs with
          | [(_, r1, wOut1), (_, r2, wOut2)] =>
              (some full0, some (rnifsScalarExtract3 wLen eLen r0 r1 r2 wOut0 wOut1 wOut2))
          | _ => (some full0, none))
        ((fun t : List (Fin (FieldModel.modulus F_scalar - 1) × F_scalar × RelaxedR1CSWitness F_scalar) × Nat =>
          (t.1, t.2 + 1)) <$> coll c0)
      have hcomp2 :
          ((fun t : List (Fin (FieldModel.modulus F_scalar - 1) × F_scalar × RelaxedR1CSWitness F_scalar) × Nat =>
            ((some full0, match t.1 with
              | [(_, r1, wOut1), (_, r2, wOut2)] =>
                  some (rnifsScalarExtract3 wLen eLen r0 r1 r2 wOut0 wOut1 wOut2)
              | _ => none), 1 + t.2)) <$> coll c0) =
          ((fun z => (match z.1 with
            | [(_, r1, wOut1), (_, r2, wOut2)] =>
                (some full0, some (rnifsScalarExtract3 wLen eLen r0 r1 r2 wOut0 wOut1 wOut2))
            | _ => (some full0, none), z.2)) <$>
            ((fun t => (t.1, t.2 + 1)) <$> coll c0)) := by
        rw [Functor.map_map]; exact congrArg (· <$> coll c0) (funext fun t => by
          rcases t with ⟨xs, n⟩
          rcases xs with _ | ⟨a, _ | ⟨b, _ | c⟩⟩ <;> exact Prod.ext rfl (Nat.add_comm 1 n))
      rw [hcomp2, hmap_out, expectedCalls_map_add_const, Nat.cast_one, add_comm]
    rw [hcomp] at hex_eq
    exact (ENNReal.add_right_inj (by simp : (1 : ℝ≥0∞) ≠ ∞)).mp hex_eq
  · intro hnf0
    let : MeasurableSpace (List (Fin (FieldModel.modulus F_scalar - 1) × F_scalar × RelaxedR1CSWitness F_scalar) × Nat) := ⊤
    let : DiscreteMeasurableSpace (List (Fin (FieldModel.modulus F_scalar - 1) × F_scalar × RelaxedR1CSWitness F_scalar) × Nat) :=
      ⟨fun _ => trivial⟩
    let extractFn : List (Fin (FieldModel.modulus F_scalar - 1) × F_scalar × RelaxedR1CSWitness F_scalar) →
        Option ((RelaxedR1CSWitness F_scalar × RelaxedR1CSWitness F_scalar) ⊕ (Option (Fin (max wLen eLen)) → F_scalar)) :=
      fun xs => match xs with
        | [(_, r1, wOut1), (_, r2, wOut2)] =>
            some (rnifsScalarExtract3 wLen eLen r0 r1 r2 wOut0 wOut1 wOut2)
        | _ => none
    have hsupp_ok : ∀ t ∈ support (coll c0), t.1.length = 2 →
        okPred (some full0, extractFn t.1) = true := by
      intro t ht_supp hlen2
      rcases t with ⟨xs, extraCalls⟩
      rcases xs with _ | ⟨⟨c1, r1, wOut1⟩, xs1⟩
      · simp at hlen2
      · rcases xs1 with _ | ⟨⟨c2, r2, wOut2⟩, xs2⟩
        · simp at hlen2
        · rcases xs2 with _ | ⟨_, _⟩
          · have hproj : ∀ (c : Fin (FieldModel.modulus F_scalar - 1)) z
                (w : Fin (FieldModel.modulus F_scalar - 1) × F_scalar × RelaxedR1CSWitness F_scalar),
                z ∈ support (childPure c) → z.1 = some w → w.1 = c := by
              intro c z w hz hzw
              dsimp only [childPure, rnifsChildPure, sampleDigestFiber] at hz
              simp only [bind_assoc, pure_bind, mem_support_bind_iff, support_pure,
                Set.mem_singleton_iff] at hz
              rcases hz with ⟨b, _, rest, _, rfl⟩
              dsimp only at hzw
              cases hres : (evalDetPure (fun _ d => d) default
                  (rnifsProgDet (C := C) ck shape wLen eLen prefix_ trOps oaDet)
                  (pref ++ digestWithIdx true c.val ⟨b.val, b.isLt⟩ :: rest)).1 with
              | none => rw [hres] at hzw; simp at hzw
              | some p =>
                  rcases p with ⟨_, ⟨r', wOut'⟩, slots'⟩
                  rw [hres] at hzw; dsimp only at hzw
                  cases hsc : scanSqueeze hTrOps.modLimbs true
                      (pref ++ digestWithIdx true c.val ⟨b.val, b.isLt⟩ :: rest) slots' with
                  | none => rw [hsc] at hzw; simp at hzw
                  | some q =>
                      rcases q with ⟨b_r', b_e', t'⟩
                      rw [hsc] at hzw; dsimp only at hzw
                      split_ifs at hzw
                      · cases hzw; rfl
            have hdist := collectChildren_pairwise_distinct ProbComp.uniformFin childPure
              (fun w => w.1) hproj 2 ((List.finRange (FieldModel.modulus F_scalar - 1)).erase c0) 0
              ([(c1, r1, wOut1), (c2, r2, wOut2)], extraCalls)
              (List.Nodup.erase _ (List.nodup_finRange _)) ht_supp
            have hc12 : c1 ≠ c2 := by simpa using hdist.2
            have hc1_ne : c1 ≠ c0 := ((List.nodup_finRange (FieldModel.modulus F_scalar - 1)).mem_erase_iff.mp
              (hdist.1 (c1, r1, wOut1) (by simp))).1
            have hc2_ne : c2 ≠ c0 := ((List.nodup_finRange (FieldModel.modulus F_scalar - 1)).mem_erase_iff.mp
              (hdist.1 (c2, r2, wOut2) (by simp))).1
            have hmem := collectChildren_mem_support ProbComp.uniformFin childPure 2
              ((List.finRange (FieldModel.modulus F_scalar - 1)).erase c0) 0
              ([(c1, r1, wOut1), (c2, r2, wOut2)], extraCalls) ht_supp
            obtain ⟨c1', _, z1, hz1, hzw1⟩ := hmem (c1, r1, wOut1) (by simp)
            obtain ⟨c2', _, z2, hz2, hzw2⟩ := hmem (c2, r2, wOut2) (by simp)
            have hc1_eq : c1 = c1' := hproj c1' z1 (c1, r1, wOut1) hz1 hzw1
            have hc2_eq : c2 = c2' := hproj c2' z2 (c2, r2, wOut2) hz2 hzw2
            subst hc1_eq hc2_eq
            have parse_child : ∀ {c : Fin (FieldModel.modulus F_scalar - 1)}
                {r' : F_scalar} {wOut' : RelaxedR1CSWitness F_scalar}
                {z : Option (Fin (FieldModel.modulus F_scalar - 1) × F_scalar × RelaxedR1CSWitness F_scalar) × Nat},
                z ∈ support (childPure c) → z.1 = some (c, r', wOut') →
                ∃ (b : Fin 2) (rest : List Digest32), ∃ full' slots' t',
                  rest ∈ support (sampleList (Ans := Digest32) (Q_full - 1 - j)) ∧
                  (evalDetPure (fun _ d => d) default progDet
                    (pref ++ digestWithIdx true c.val b :: rest)).1 = some (full', (r', wOut'), slots') ∧
                  scanSqueeze hTrOps.modLimbs true
                    (pref ++ digestWithIdx true c.val b :: rest) slots' = some (b_r0, j, t') := by
              intro c r' wOut' z hz hzw
              dsimp only [childPure, rnifsChildPure, sampleDigestFiber] at hz
              simp only [bind_assoc, pure_bind, mem_support_bind_iff, support_pure,
                Set.mem_singleton_iff] at hz
              rcases hz with ⟨b, _, rest, hrest, rfl⟩
              dsimp only at hzw
              cases hres : (evalDetPure (fun _ d => d) default
                  (rnifsProgDet (C := C) ck shape wLen eLen prefix_ trOps oaDet)
                  (pref ++ digestWithIdx true c.val ⟨b.val, b.isLt⟩ :: rest)).1 with
              | none => rw [hres] at hzw; simp at hzw
              | some p =>
                  rcases p with ⟨full', ⟨r'', wOut''⟩, slots''⟩
                  rw [hres] at hzw; dsimp only at hzw
                  cases hsc : scanSqueeze hTrOps.modLimbs true
                      (pref ++ digestWithIdx true c.val ⟨b.val, b.isLt⟩ :: rest) slots'' with
                  | none => rw [hsc] at hzw; simp at hzw
                  | some q =>
                      rcases q with ⟨b_r'', b_e'', t''⟩
                      rw [hsc] at hzw; dsimp only at hzw
                      split_ifs at hzw with hbe
                      · simp only [Bool.and_eq_true, beq_iff_eq] at hbe
                        rcases Option.some.inj hzw with h_tup
                        rcases Prod.mk.inj h_tup with ⟨_, h_rw⟩
                        rcases Prod.mk.inj h_rw with ⟨hr_eq, hw_eq⟩
                        rcases hbe with ⟨rfl, rfl⟩
                        subst hr_eq hw_eq
                        exact ⟨⟨b.val, b.isLt⟩, rest, full', slots'', t'', hrest, hres, hsc⟩
            obtain ⟨b1, rest1, full1, slots1, t1, hrest1, hacc1, hscan1⟩ := parse_child hz1 hzw1
            obtain ⟨b2, rest2, full2, slots2, t2, hrest2, hacc2, hscan2⟩ := parse_child hz2 hzw2
            have htake_tape0 : tape0.take j = pref := by
              simp [tape0, List.take_append_of_le_length (le_of_eq hpref.symm), hpref]
            have hc0_at : digestIdx (FieldModel.modulus F_scalar) hPos true (tape0.getD j default) = c0 := by
              have := hc0_eq
              rw [hreal0.2.2.2.1 j (by rw [← hreal0.2.2.1]; exact hjlt_real)] at this
              exact this
            have hc01 : digestIdx (FieldModel.modulus F_scalar) hPos true (tape0.getD j default) ≠ c1 := by
              rw [hc0_at]; exact hc1_ne.symm
            have hc02 : digestIdx (FieldModel.modulus F_scalar) hPos true (tape0.getD j default) ≠ c2 := by
              rw [hc0_at]; exact hc2_ne.symm
            have hlen1 : Q_full ≤ (tape0.take j ++ digestWithIdx true c1.val b1 :: rest1).length := by
              rw [htake_tape0]
              have hrl1 := length_of_mem_support_sampleList _ rest1 hrest1
              simp only [List.length_append, List.length_cons, hpref, hrl1]; omega
            have hlen2 : Q_full ≤ (tape0.take j ++ digestWithIdx true c2.val b2 :: rest2).length := by
              rw [htake_tape0]
              have hrl2 := length_of_mem_support_sampleList _ rest2 hrest2
              simp only [List.length_append, List.length_cons, hpref, hrl2]; omega
            have hok := rnifs_extracted_ok_of_forbHit_false (C := C) hTrOps ck hKey shape wLen eLen hlen
              prefix_ oaDet (FieldModel.moduleOfOrderDvd hKey.order_dvd) rfl tape0 hres0 hnf0
              hscan0 Q_full hQprog hlen_tape0 hPos hc01 hc02 hc12
              (by simpa [htake_tape0] using hlen1) (by simpa [htake_tape0] using hlen2)
              (by simpa [htake_tape0] using hacc1) (by simpa [htake_tape0] using hacc2)
              (by simpa [htake_tape0] using hscan1) (by simpa [htake_tape0] using hscan2)
            exact hok
          · simp at hlen2
    rw [hrun_law.prEvent_eq, prEvent_map, prEvent_eq_evalDist_of_discrete]
    have hsub :
        𝒟[coll c0] {t | t ∈ support (coll c0) ∧
          ((some full0, extractFn t.1).1.isSome && !(okPred (some full0, extractFn t.1))) = true} ≤
        𝒟[coll c0] {t | t.1.length ≠ 2} := by
      refine MeasureTheory.measure_mono fun t ht hlen2 => ?_
      have hok := hsupp_ok t ht.1 hlen2
      simp [hok] at ht
    have heq_supp :
        𝒟[coll c0] {t | ((some full0, extractFn t.1).1.isSome && !(okPred (some full0, extractFn t.1))) = true} =
        𝒟[coll c0] {t | t ∈ support (coll c0) ∧
          ((some full0, extractFn t.1).1.isSome && !(okPred (some full0, extractFn t.1))) = true} := by
      refine MeasureTheory.measure_congr ?_
      filter_upwards [evalDist.ae_of_forall_mem_support _ _ MeasurableSet.of_discrete fun t ht => ht] with t ht
      exact ⟨fun h => ⟨ht, h⟩, fun h => h.2⟩
    have hcomp : 𝒟[coll c0] {t | t.1.length ≠ 2} = 1 - 𝒟[coll c0] {t | t.1.length = 2} := by
      rw [show ({t : List (Fin (FieldModel.modulus F_scalar - 1) × F_scalar × RelaxedR1CSWitness F_scalar) × Nat |
          t.1.length ≠ 2}) = ({t | t.1.length = 2})ᶜ from rfl,
        MeasureTheory.measure_compl MeasurableSet.of_discrete (MeasureTheory.measure_ne_top _ _),
        evalDist_apply_univ_eq_one]
    calc 𝒟[coll c0] {t | ((some full0, extractFn t.1).1.isSome &&
            !(okPred (some full0, extractFn t.1))) = true}
        = 𝒟[coll c0] {t | t ∈ support (coll c0) ∧
            ((some full0, extractFn t.1).1.isSome && !(okPred (some full0, extractFn t.1))) = true} := heq_supp
      _ ≤ 𝒟[coll c0] {t | t.1.length ≠ 2} := hsub
      _ = 1 - Pr{let t ← coll c0}[t.1.length = 2] := by rw [hcomp, prEvent_eq_evalDist_of_discrete]

private lemma rnifs_oneRound_at_slot {F_scalar Comm Jac CK StdInst RelInst G : Type}
    [FieldModel F_scalar] [TranscriptField F_scalar] [AddCommGroup G]
    [C : LawfulCommitmentCurve F_scalar Comm Jac CK StdInst RelInst G]
    {trOps : ROTranscriptOps F_scalar Comm}
    (hTrOps : LawfulROTranscriptOps F_scalar Comm (C.ipaOps).affineIsOnCurve trOps)
    (ck : CK) (hKey : LawfulCommitmentKey (C := C) ck) (shape : R1CSShape F_scalar)
    (wLen eLen Q Q_full : Nat)
    (hQlt_cut : Q < 3 * 2 ^ 127)
    (hlen : max wLen eLen ≤ (C.ckGens ck).size) (prefix_ : String)
    (instMod : Module F_scalar G) (hMod_inst : instMod = FieldModel.moduleOfOrderDvd hKey.order_dvd)
    (hMod : hTrOps.modLimbs.toNat = FieldModel.modulus F_scalar)
    (hBound : FieldModel.modulus F_scalar < 2 ^ 255) (hPos : 1 < FieldModel.modulus F_scalar)
    (oaDet : OracleComp Sha256ROSpec
      (ROTranscript × RelInst × RelaxedNIFSProof RelInst Comm × RelaxedR1CSWitness F_scalar))
    (hQprog : (rnifsProgDet (C := C) ck shape wLen eLen prefix_ trOps oaDet).IsTotalQueryBound Q_full)
    (j : Nat) (hj : j < Q_full) (pref : List Digest32) (hpref : pref.length = j)
    (b_r0 : Nat) (hb_r0 : b_r0 < j)
    (Event : List Digest32 → Bool)
    (hEv : ∀ (a0 : Digest32) (rest0 : List Digest32),
      rest0 ∈ support (sampleList (Ans := Digest32) (Q_full - 1 - j)) →
      Event (pref ++ a0 :: rest0) = true →
      ∃ full0 r0 wOut0 slots0 tail0,
        (evalDetPure (fun (_ : Sha256ROSpec.Domain) (d : Digest32) => d) default
          (rnifsProgDet (C := C) ck shape wLen eLen prefix_ trOps oaDet) (pref ++ a0 :: rest0)).1 =
          some (full0, (r0, wOut0), slots0) ∧
        scanSqueeze hTrOps.modLimbs true (pref ++ a0 :: rest0) slots0 = some (b_r0, j, tail0) ∧
        j < (evalDetPure (fun (_ : Sha256ROSpec.Domain) (d : Digest32) => d) default
          (rnifsProgDet (C := C) ck shape wLen eLen prefix_ trOps oaDet) (pref ++ a0 :: rest0)).2.length ∧
        digestAccepted hTrOps.modLimbs true a0 = true) :
    letI : MeasurableSpace Digest32 := ⊤
    letI : MeasurableSpace (List Digest32) := ⊤
    let progDet := rnifsProgDet (C := C) ck shape wLen eLen prefix_ trOps oaDet
    let rewinder := rnifsRewinder (F_scalar := F_scalar) hTrOps.modLimbs (FieldModel.modulus F_scalar) hPos wLen eLen Q
    let okPred := rnifsOkPred (C := C) ck shape wLen eLen hlen instMod
    let runTape0 := fun tape0 => nifsFromDetView (evalDetSeededRerunSpec (fun _ d => d) progDet) rewinder
      (evalDetPure (fun (_ : Sha256ROSpec.Domain) (d : Digest32) => d) default progDet tape0)
    let pAcc : ℝ≥0∞ := ↑(FieldModel.modulus F_scalar - 1) * (2 / 2 ^ 256)
    (∫⁻ (a0 : Digest32),
      ∫⁻ (rest : List Digest32),
        if Event (pref ++ a0 :: rest) = true then
          rnifsExtraCalls (evalDetSeededRerunSpec (fun _ d => d) progDet) rewinder
            (evalDetPure (fun (_ : Sha256ROSpec.Domain) (d : Digest32) => d) default progDet (pref ++ a0 :: rest))
        else 0 ∂𝒟[sampleList (Ans := Digest32) (Q_full - 1 - j)] ∂𝒟[$ᵗ Digest32]) ≤ 2 * pAcc ∧
    (∫⁻ (a0 : Digest32),
      ∫⁻ (rest : List Digest32),
        if (Event (pref ++ a0 :: rest) &&
            !(detTrackedEval 1024 hTrOps.modLimbs ["rnifs_rho"] (pref ++ a0 :: rest) progDet {}).2.forbHit) = true then
          Pr{let r ← runTape0 (pref ++ a0 :: rest)}[(r.1.1.isSome && !okPred r.1) = true]
        else 0 ∂𝒟[sampleList (Ans := Digest32) (Q_full - 1 - j)] ∂𝒟[$ᵗ Digest32]) ≤
      pAcc * (2 / ↑(FieldModel.modulus F_scalar - 1)) := by
  let : MeasurableSpace Digest32 := ⊤
  let : DiscreteMeasurableSpace Digest32 := ⟨fun _ => trivial⟩
  let : MeasurableSpace (List Digest32) := ⊤
  let : DiscreteMeasurableSpace (List Digest32) := ⟨fun _ => trivial⟩
  let : MeasurableSpace (Option (Fin (FieldModel.modulus F_scalar - 1) × F_scalar × RelaxedR1CSWitness F_scalar) × Nat) := ⊤
  let : DiscreteMeasurableSpace (Option (Fin (FieldModel.modulus F_scalar - 1) × F_scalar × RelaxedR1CSWitness F_scalar) × Nat) := ⟨fun _ => trivial⟩
  intro progDet rewinder okPred runTape0 pAcc
  let childPure := rnifsChildPure (C := C) (trOps := trOps)
    ck shape wLen eLen prefix_ oaDet hTrOps.modLimbs (FieldModel.modulus F_scalar - 1) Q_full j pref b_r0
  have hE : (∑ c : Fin (FieldModel.modulus F_scalar - 1), Rewinding.expectedCalls (childPure c)) /
      ↑(FieldModel.modulus F_scalar - 1) ≤ (1 : ℝ≥0∞) := by
    have hsum : ∑ c : Fin (FieldModel.modulus F_scalar - 1), Rewinding.expectedCalls (childPure c) =
        ↑(FieldModel.modulus F_scalar - 1) := by
      dsimp only [childPure]
      simp_rw [expectedCalls_rnifsChildPure]
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
    rw [hsum]
    have hN0 : ((FieldModel.modulus F_scalar - 1 : Nat) : ℝ≥0∞) ≠ 0 := by
      exact_mod_cast Nat.ne_of_gt (Nat.sub_pos_of_lt hPos)
    have hNtop : ((FieldModel.modulus F_scalar - 1 : Nat) : ℝ≥0∞) ≠ ∞ := ENNReal.natCast_ne_top _
    rw [ENNReal.div_self hN0 hNtop]
  have hwb := oneRound_digest_weighted_bounds 2 hTrOps.modLimbs (FieldModel.modulus F_scalar)
    hMod hBound hPos true childPure 1 (by simp) hE
  simp only [↓reduceIte, mul_one] at hwb
  have hcalls_rewrite :
      (∫⁻ a0 : Digest32,
        ∫⁻ rest : List Digest32,
          if Event (pref ++ a0 :: rest) = true then
            rnifsExtraCalls (evalDetSeededRerunSpec (fun _ d => d) progDet) rewinder
              (evalDetPure (fun _ d => d) default progDet (pref ++ a0 :: rest))
          else 0 ∂𝒟[sampleList (Ans := Digest32) (Q_full - 1 - j)] ∂𝒟[$ᵗ Digest32]) =
      (∫⁻ a0 : Digest32,
        if digestAccepted hTrOps.modLimbs true a0 = true then
          ∫⁻ rest : List Digest32,
            if Event (pref ++ a0 :: rest) = true then
              rnifsExtraCalls (evalDetSeededRerunSpec (fun _ d => d) progDet) rewinder
                (evalDetPure (fun _ d => d) default progDet (pref ++ a0 :: rest))
            else 0 ∂𝒟[sampleList (Ans := Digest32) (Q_full - 1 - j)]
        else 0 ∂𝒟[$ᵗ Digest32]) := by
    refine MeasureTheory.lintegral_congr_ae (Filter.Eventually.of_forall fun a0 => ?_)
    by_cases hda : digestAccepted hTrOps.modLimbs true a0 = true
    · simp [hda]
    · simp only [hda, Bool.false_eq_true, ↓reduceIte]
      rw [MeasureTheory.lintegral_eq_zero_iff' Measurable.of_discrete.aemeasurable]
      exact evalDist.ae_of_forall_mem_support _ _ MeasurableSet.of_discrete fun rest hrest => by
        by_cases he : Event (pref ++ a0 :: rest) = true
        · obtain ⟨_, _, _, _, _, _, _, _, hd⟩ := hEv a0 rest hrest he
          exact False.elim (hda hd)
        · simp [he]
  have herr_rewrite :
      (∫⁻ a0 : Digest32,
        ∫⁻ rest : List Digest32,
          if (Event (pref ++ a0 :: rest) &&
              !(detTrackedEval 1024 hTrOps.modLimbs ["rnifs_rho"] (pref ++ a0 :: rest) progDet {}).2.forbHit) = true then
            Pr{let r ← runTape0 (pref ++ a0 :: rest)}[(r.1.1.isSome && !okPred r.1) = true]
          else 0 ∂𝒟[sampleList (Ans := Digest32) (Q_full - 1 - j)] ∂𝒟[$ᵗ Digest32]) =
      (∫⁻ a0 : Digest32,
        if digestAccepted hTrOps.modLimbs true a0 = true then
          ∫⁻ rest : List Digest32,
            if (Event (pref ++ a0 :: rest) &&
                !(detTrackedEval 1024 hTrOps.modLimbs ["rnifs_rho"] (pref ++ a0 :: rest) progDet {}).2.forbHit) = true then
              Pr{let r ← runTape0 (pref ++ a0 :: rest)}[(r.1.1.isSome && !okPred r.1) = true]
            else 0 ∂𝒟[sampleList (Ans := Digest32) (Q_full - 1 - j)]
        else 0 ∂𝒟[$ᵗ Digest32]) := by
    refine MeasureTheory.lintegral_congr_ae (Filter.Eventually.of_forall fun a0 => ?_)
    by_cases hda : digestAccepted hTrOps.modLimbs true a0 = true
    · simp [hda]
    · simp only [hda, Bool.false_eq_true, ↓reduceIte]
      rw [MeasureTheory.lintegral_eq_zero_iff' Measurable.of_discrete.aemeasurable]
      exact evalDist.ae_of_forall_mem_support _ _ MeasurableSet.of_discrete fun rest hrest => by
        by_cases he : (Event (pref ++ a0 :: rest) &&
            !(detTrackedEval 1024 hTrOps.modLimbs ["rnifs_rho"] (pref ++ a0 :: rest) progDet {}).2.forbHit) = true
        · simp only [Bool.and_eq_true] at he
          obtain ⟨_, _, _, _, _, _, _, _, hd⟩ := hEv a0 rest hrest he.1
          exact False.elim (hda hd)
        · simp [he]
  have hchild_acc : ∀ c0 : Fin (FieldModel.modulus F_scalar - 1),
      Pr{let z ← childPure c0}[z.1.isSome = true] =
        ∫⁻ a0 : Digest32,
          ∫⁻ rest : List Digest32,
            if (match (evalDetPure (fun _ d => d) default progDet (pref ++ a0 :: rest)).1 with
                | some (_, (_, _), slots') =>
                    match scanSqueeze hTrOps.modLimbs true (pref ++ a0 :: rest) slots' with
                    | some (b_r', b_e', _) => b_r' == b_r0 && b_e' == j
                    | none => false
                | none => false) = true
            then (1 : ℝ≥0∞) else 0
            ∂𝒟[sampleList (Ans := Digest32) (Q_full - 1 - j)]
          ∂𝒟[sampleDigestFiber true (FieldModel.modulus F_scalar - 1) c0] := by
    intro c0
    dsimp only [childPure, rnifsChildPure]
    rw [prEvent_bind_eq_lintegral_of_discrete]
    refine MeasureTheory.lintegral_congr_ae (Filter.Eventually.of_forall fun a0 => ?_)
    dsimp only
    rw [prEvent_bind_eq_lintegral_of_discrete]
    refine MeasureTheory.lintegral_congr_ae (Filter.Eventually.of_forall fun rest => ?_)
    dsimp only
    rw [prEvent_eq_evalDist_of_discrete, evalDist_pure,
      MeasureTheory.Measure.dirac_apply' _ MeasurableSet.of_discrete, Set.indicator_apply]
    cases hres : (evalDetPure (fun _ d => d) default progDet (pref ++ a0 :: rest)).1 with
    | none => simp
    | some p =>
        rcases p with ⟨_, ⟨r', wOut'⟩, slots'⟩
        cases hsc : scanSqueeze hTrOps.modLimbs true (pref ++ a0 :: rest) slots' with
        | none => simp [hsc]
        | some q =>
            rcases q with ⟨b_r', b_e', t'⟩
            by_cases hcnd : b_r' = b_r0 ∧ b_e' = j <;> simp [hsc, hcnd]
  have hfib_calls :
      ∀ c0 : Fin (FieldModel.modulus F_scalar - 1),
        (∫⁻ a0 : Digest32,
          ∫⁻ rest : List Digest32,
            if Event (pref ++ a0 :: rest) = true then
              rnifsExtraCalls (evalDetSeededRerunSpec (fun _ d => d) progDet) rewinder
                (evalDetPure (fun _ d => d) default progDet (pref ++ a0 :: rest))
            else 0 ∂𝒟[sampleList (Ans := Digest32) (Q_full - 1 - j)]
          ∂𝒟[sampleDigestFiber true (FieldModel.modulus F_scalar - 1) c0]) ≤
        Pr{let z ← childPure c0}[z.1.isSome = true] *
          Rewinding.expectedCalls ((Rewinding.collectChildren (fun m => StateT.lift $[0..m])
            (Rewinding.chargedChild childPure) 2
            ((List.finRange (FieldModel.modulus F_scalar - 1)).erase c0)).run 0) := by
    intro c0
    set collC0 := (Rewinding.collectChildren (fun m => StateT.lift $[0..m])
      (Rewinding.chargedChild childPure) 2
      ((List.finRange (FieldModel.modulus F_scalar - 1)).erase c0)).run 0
    calc (∫⁻ a0 : Digest32,
            ∫⁻ rest : List Digest32,
              if Event (pref ++ a0 :: rest) = true then
                rnifsExtraCalls (evalDetSeededRerunSpec (fun _ d => d) progDet) rewinder
                  (evalDetPure (fun _ d => d) default progDet (pref ++ a0 :: rest))
              else 0 ∂𝒟[sampleList (Ans := Digest32) (Q_full - 1 - j)]
            ∂𝒟[sampleDigestFiber true (FieldModel.modulus F_scalar - 1) c0])
        ≤ ∫⁻ a0 : Digest32,
            ∫⁻ rest : List Digest32,
              (if (match (evalDetPure (fun _ d => d) default progDet (pref ++ a0 :: rest)).1 with
                  | some (_, (_, _), slots') =>
                      match scanSqueeze hTrOps.modLimbs true (pref ++ a0 :: rest) slots' with
                      | some (b_r', b_e', _) => b_r' == b_r0 && b_e' == j
                      | none => false
                  | none => false) = true
              then (1 : ℝ≥0∞) else 0) * Rewinding.expectedCalls collC0
              ∂𝒟[sampleList (Ans := Digest32) (Q_full - 1 - j)]
            ∂𝒟[sampleDigestFiber true (FieldModel.modulus F_scalar - 1) c0] := by
              refine MeasureTheory.lintegral_mono_ae (evalDist.ae_of_forall_mem_support _ _
                MeasurableSet.of_discrete fun a0 ha0 => ?_)
              refine MeasureTheory.lintegral_mono_ae (evalDist.ae_of_forall_mem_support _ _
                MeasurableSet.of_discrete fun rest hrest => ?_)
              by_cases he : Event (pref ++ a0 :: rest) = true
              · obtain ⟨full0, r0, wOut0, slots0, tail0, hacc0, hscan0, hjlt, _⟩ := hEv a0 rest hrest he
                have hfl := rnifs_fiber_run_law (C := C) hTrOps ck hKey shape wLen eLen Q Q_full
                  hQlt_cut hlen prefix_ instMod hMod_inst hMod hBound hPos oaDet hQprog j hj pref hpref
                  b_r0 hb_r0 c0 a0 rest ha0 hrest hacc0 hscan0 hjlt
                dsimp only [progDet, rewinder, okPred, runTape0, collC0] at hfl ⊢
                simp only [he, ↓reduceIte, hacc0, hscan0, beq_self_eq_true, Bool.and_self, one_mul]
                exact hfl.1.le
              · simp [he]
      _ = Pr{let z ← childPure c0}[z.1.isSome = true] * Rewinding.expectedCalls collC0 := by
          simp_rw [MeasureTheory.lintegral_mul_const _ Measurable.of_discrete]
          rw [hchild_acc c0]
  have hfib_err :
      ∀ c0 : Fin (FieldModel.modulus F_scalar - 1),
        (∫⁻ a0 : Digest32,
          ∫⁻ rest : List Digest32,
            if (Event (pref ++ a0 :: rest) &&
                !(detTrackedEval 1024 hTrOps.modLimbs ["rnifs_rho"] (pref ++ a0 :: rest) progDet {}).2.forbHit) = true then
              Pr{let r ← runTape0 (pref ++ a0 :: rest)}[(r.1.1.isSome && !okPred r.1) = true]
            else 0 ∂𝒟[sampleList (Ans := Digest32) (Q_full - 1 - j)]
          ∂𝒟[sampleDigestFiber true (FieldModel.modulus F_scalar - 1) c0]) ≤
        Pr{let z ← childPure c0}[z.1.isSome = true] *
          (1 - Pr{let xs ← (Rewinding.collectChildren (fun m => StateT.lift $[0..m])
            (Rewinding.chargedChild childPure) 2
            ((List.finRange (FieldModel.modulus F_scalar - 1)).erase c0)).run 0}[xs.1.length = 2]) := by
    intro c0
    set collC0 := (Rewinding.collectChildren (fun m => StateT.lift $[0..m])
      (Rewinding.chargedChild childPure) 2
      ((List.finRange (FieldModel.modulus F_scalar - 1)).erase c0)).run 0
    calc (∫⁻ a0 : Digest32,
            ∫⁻ rest : List Digest32,
              if (Event (pref ++ a0 :: rest) &&
                  !(detTrackedEval 1024 hTrOps.modLimbs ["rnifs_rho"] (pref ++ a0 :: rest) progDet {}).2.forbHit) = true then
                Pr{let r ← runTape0 (pref ++ a0 :: rest)}[(r.1.1.isSome && !okPred r.1) = true]
              else 0 ∂𝒟[sampleList (Ans := Digest32) (Q_full - 1 - j)]
            ∂𝒟[sampleDigestFiber true (FieldModel.modulus F_scalar - 1) c0])
        ≤ ∫⁻ a0 : Digest32,
            ∫⁻ rest : List Digest32,
              (if (match (evalDetPure (fun _ d => d) default progDet (pref ++ a0 :: rest)).1 with
                  | some (_, (_, _), slots') =>
                      match scanSqueeze hTrOps.modLimbs true (pref ++ a0 :: rest) slots' with
                      | some (b_r', b_e', _) => b_r' == b_r0 && b_e' == j
                      | none => false
                  | none => false) = true
              then (1 : ℝ≥0∞) else 0) * (1 - Pr{let xs ← collC0}[xs.1.length = 2])
              ∂𝒟[sampleList (Ans := Digest32) (Q_full - 1 - j)]
            ∂𝒟[sampleDigestFiber true (FieldModel.modulus F_scalar - 1) c0] := by
              refine MeasureTheory.lintegral_mono_ae (evalDist.ae_of_forall_mem_support _ _
                MeasurableSet.of_discrete fun a0 ha0 => ?_)
              refine MeasureTheory.lintegral_mono_ae (evalDist.ae_of_forall_mem_support _ _
                MeasurableSet.of_discrete fun rest hrest => ?_)
              by_cases he : (Event (pref ++ a0 :: rest) &&
                  !(detTrackedEval 1024 hTrOps.modLimbs ["rnifs_rho"] (pref ++ a0 :: rest) progDet {}).2.forbHit) = true
              · simp only [Bool.and_eq_true, Bool.not_eq_true'] at he
                obtain ⟨full0, r0, wOut0, slots0, tail0, hacc0, hscan0, hjlt, _⟩ :=
                  hEv a0 rest hrest he.1
                have hfl := rnifs_fiber_run_law (C := C) hTrOps ck hKey shape wLen eLen Q Q_full
                  hQlt_cut hlen prefix_ instMod hMod_inst hMod hBound hPos oaDet hQprog j hj pref hpref
                  b_r0 hb_r0 c0 a0 rest ha0 hrest hacc0 hscan0 hjlt
                dsimp only [progDet, rewinder, okPred, runTape0, collC0] at hfl ⊢
                dsimp only [progDet] at he
                simp only [he.1, he.2, Bool.and_self, ↓reduceIte, hacc0, hscan0,
                  beq_self_eq_true, one_mul]
                exact hfl.2 he.2
              · simp [he]
      _ = Pr{let z ← childPure c0}[z.1.isSome = true] * (1 - Pr{let xs ← collC0}[xs.1.length = 2]) := by
          simp_rw [MeasureTheory.lintegral_mul_const _ Measurable.of_discrete]
          rw [hchild_acc c0]
  refine ⟨?_, ?_⟩
  · rw [hcalls_rewrite, lintegral_uniformDigest32_accepted_fibers hTrOps.modLimbs
      (FieldModel.modulus F_scalar) hMod hBound true]
    calc ∑ c0 : Fin (FieldModel.modulus F_scalar - 1),
          2 / 2 ^ 256 *
            (∫⁻ a0 : Digest32,
              ∫⁻ rest : List Digest32,
                if Event (pref ++ a0 :: rest) = true then
                  rnifsExtraCalls (evalDetSeededRerunSpec (fun _ d => d) progDet) rewinder
                    (evalDetPure (fun _ d => d) default progDet (pref ++ a0 :: rest))
                else 0 ∂𝒟[sampleList (Ans := Digest32) (Q_full - 1 - j)]
              ∂𝒟[sampleDigestFiber true (FieldModel.modulus F_scalar - 1) c0])
        ≤ ∑ c0 : Fin (FieldModel.modulus F_scalar - 1),
            2 / 2 ^ 256 * Pr{let z ← childPure c0}[z.1.isSome = true] *
              Rewinding.expectedCalls ((Rewinding.collectChildren (fun m => StateT.lift $[0..m])
                (Rewinding.chargedChild childPure) 2
                ((List.finRange (FieldModel.modulus F_scalar - 1)).erase c0)).run 0) := by
          refine Finset.sum_le_sum fun c0 _ => ?_
          rw [mul_assoc]
          gcongr
          exact hfib_calls c0
      _ ≤ 2 * pAcc := hwb.1
  · rw [herr_rewrite, lintegral_uniformDigest32_accepted_fibers hTrOps.modLimbs
      (FieldModel.modulus F_scalar) hMod hBound true]
    calc ∑ c0 : Fin (FieldModel.modulus F_scalar - 1),
          2 / 2 ^ 256 *
            (∫⁻ a0 : Digest32,
              ∫⁻ rest : List Digest32,
                if (Event (pref ++ a0 :: rest) &&
                    !(detTrackedEval 1024 hTrOps.modLimbs ["rnifs_rho"] (pref ++ a0 :: rest) progDet {}).2.forbHit) = true then
                  Pr{let r ← runTape0 (pref ++ a0 :: rest)}[(r.1.1.isSome && !okPred r.1) = true]
                else 0 ∂𝒟[sampleList (Ans := Digest32) (Q_full - 1 - j)]
              ∂𝒟[sampleDigestFiber true (FieldModel.modulus F_scalar - 1) c0])
        ≤ ∑ c0 : Fin (FieldModel.modulus F_scalar - 1),
            2 / 2 ^ 256 * Pr{let z ← childPure c0}[z.1.isSome = true] *
              (1 - Pr{let xs ← (Rewinding.collectChildren (fun m => StateT.lift $[0..m])
                (Rewinding.chargedChild childPure) 2
                ((List.finRange (FieldModel.modulus F_scalar - 1)).erase c0)).run 0}[xs.1.length = 2]) := by
          refine Finset.sum_le_sum fun c0 _ => ?_
          rw [mul_assoc]
          gcongr
          exact hfib_err c0
      _ ≤ pAcc * (2 / ↑(FieldModel.modulus F_scalar - 1)) := hwb.2

private noncomputable def rnifsCaseAPred {F_scalar Comm Jac CK StdInst RelInst G : Type}
    [FieldModel F_scalar] [TranscriptField F_scalar] [AddCommGroup G]
    [C : LawfulCommitmentCurve F_scalar Comm Jac CK StdInst RelInst G]
    {trOps : ROTranscriptOps F_scalar Comm}
    (hTrOps : LawfulROTranscriptOps F_scalar Comm (C.ipaOps).affineIsOnCurve trOps)
    (ck : CK) (shape : R1CSShape F_scalar) (wLen eLen : Nat) (prefix_ : String)
    (oaDet : OracleComp Sha256ROSpec
      (ROTranscript × RelInst × RelaxedNIFSProof RelInst Comm × RelaxedR1CSWitness F_scalar))
    (j : Nat) (tape : List Digest32) : Bool :=
  let prog := rnifsProgDet (C := C) ck shape wLen eLen prefix_ trOps oaDet
  let res := evalDetPure (fun (_ : Sha256ROSpec.Domain) (d : Digest32) => d) default prog tape
  let st_prv := (detTrackedEval 1024 hTrOps.modLimbs ["rnifs_rho"] tape oaDet {}).2
  match res.1 with
  | none => false
  | some (_, _, slots0) =>
      match scanSqueeze hTrOps.modLimbs true res.2 slots0 with
      | none => false
      | some (b_r0, b_e0, _) =>
          decide (b_r0 < b_e0 ∧ b_e0 = j ∧ j < res.2.length ∧ j < st_prv.realized.size)

private lemma rnifs_caseA_slot_seed_unique {F_scalar Comm Jac CK StdInst RelInst G : Type}
    [FieldModel F_scalar] [TranscriptField F_scalar] [AddCommGroup G]
    [C : LawfulCommitmentCurve F_scalar Comm Jac CK StdInst RelInst G]
    {trOps : ROTranscriptOps F_scalar Comm}
    (hTrOps : LawfulROTranscriptOps F_scalar Comm (C.ipaOps).affineIsOnCurve trOps)
    (ck : CK) (shape : R1CSShape F_scalar) (wLen eLen : Nat) (prefix_ : String)
    (oaDet : OracleComp Sha256ROSpec
      (ROTranscript × RelInst × RelaxedNIFSProof RelInst Comm × RelaxedR1CSWitness F_scalar))
    (Q_full : Nat)
    (hQprog : (rnifsProgDet (C := C) ck shape wLen eLen prefix_ trOps oaDet).IsTotalQueryBound Q_full)
    (j : Nat) (pref : List Digest32) (hpref : pref.length = j)
    {a1 a2 : Digest32} {rest1 rest2 : List Digest32}
    (hlen1 : Q_full ≤ (pref ++ a1 :: rest1).length)
    (_hlen2 : Q_full ≤ (pref ++ a2 :: rest2).length)
    (hA1 : rnifsCaseAPred (C := C) hTrOps ck shape wLen eLen prefix_ oaDet j (pref ++ a1 :: rest1) = true)
    (hA2 : rnifsCaseAPred (C := C) hTrOps ck shape wLen eLen prefix_ oaDet j (pref ++ a2 :: rest2) = true) :
    ∃ seed_u : Digest32,
      ∀ {a : Digest32} {rest : List Digest32},
        Q_full ≤ (pref ++ a :: rest).length →
        rnifsCaseAPred (C := C) hTrOps ck shape wLen eLen prefix_ oaDet j (pref ++ a :: rest) = true →
        ∃ (full : RelInst × RelInst) (r : F_scalar) (wOut : RelaxedR1CSWitness F_scalar)
          (slots tail : List Nat) (b_r : Nat),
          (evalDetPure (fun (_ : Sha256ROSpec.Domain) (d : Digest32) => d) default
            (rnifsProgDet (C := C) ck shape wLen eLen prefix_ trOps oaDet) (pref ++ a :: rest)).1 =
            some (full, (r, wOut), slots) ∧
          scanSqueeze hTrOps.modLimbs true (pref ++ a :: rest) slots = some (b_r, j, tail) ∧
          b_r < j ∧ j < (evalDetPure (fun (_ : Sha256ROSpec.Domain) (d : Digest32) => d) default
            (rnifsProgDet (C := C) ck shape wLen eLen prefix_ trOps oaDet) (pref ++ a :: rest)).2.length ∧
          pref.getD b_r default = seed_u ∧
          digestAccepted hTrOps.modLimbs true a = true := by
  let prog := rnifsProgDet (C := C) ck shape wLen eLen prefix_ trOps oaDet
  have get_spec : ∀ {a : Digest32} {rest : List Digest32},
      Q_full ≤ (pref ++ a :: rest).length →
      rnifsCaseAPred (C := C) hTrOps ck shape wLen eLen prefix_ oaDet j (pref ++ a :: rest) = true →
      ∃ (full : RelInst × RelInst) (r : F_scalar) (wOut : RelaxedR1CSWitness F_scalar)
        (slots tail : List Nat) (b_r : Nat) (seed0 : Digest32) (t0 : Nat) (q_r : ByteArray),
        (evalDetPure (fun _ d => d) default prog (pref ++ a :: rest)).1 = some (full, (r, wOut), slots) ∧
        scanSqueeze hTrOps.modLimbs true (pref ++ a :: rest) slots = some (b_r, j, tail) ∧
        b_r < j ∧
        j < (evalDetPure (fun _ d => d) default prog (pref ++ a :: rest)).2.length ∧
        isFirstRatchetQuery ["rnifs_rho"] q_r = true ∧
        (detTrackedEval 1024 hTrOps.modLimbs ["rnifs_rho"] (pref ++ a :: rest) prog {}).2.births q_r =
          some b_r ∧
        (detTrackedEval 1024 hTrOps.modLimbs ["rnifs_rho"] (pref ++ a :: rest) prog {}).2.cache.toFn q_r =
          some seed0 ∧
        pref.getD b_r default = seed0 ∧
        (detTrackedEval 1024 hTrOps.modLimbs ["rnifs_rho"] (pref ++ a :: rest) prog {}).2.births
          (encodeExpandQueryBytes transcriptExpandDomainTag seed0 (UInt64.ofNat t0)) = some j ∧
        digestAccepted hTrOps.modLimbs true a = true := by
    intro a rest hlen hA
    dsimp only [rnifsCaseAPred] at hA
    change (match (evalDetPure (fun _ d => d) default prog (pref ++ a :: rest)).1 with
      | none => false
      | some (_, _, slots0) =>
          match scanSqueeze hTrOps.modLimbs true (evalDetPure (fun _ d => d) default prog (pref ++ a :: rest)).2 slots0 with
          | none => false
          | some (b_r0, b_e0, _) =>
              decide (b_r0 < b_e0 ∧ b_e0 = j ∧
                j < (evalDetPure (fun _ d => d) default prog (pref ++ a :: rest)).2.length ∧
                j < (detTrackedEval 1024 hTrOps.modLimbs ["rnifs_rho"] (pref ++ a :: rest) oaDet {}).2.realized.size)) = true at hA
    cases hres : (evalDetPure (fun _ d => d) default prog (pref ++ a :: rest)).1 with
    | none => simp [hres] at hA
    | some p =>
        rcases p with ⟨full, ⟨r, wOut⟩, slots⟩
        rw [hres] at hA
        dsimp only at hA
        have hreal := rnifs_evalDetPure_realized_eq (C := C) hTrOps ck shape wLen eLen prefix_ oaDet
          Q_full hQprog (pref ++ a :: rest) hlen
        rw [(hreal.2.2.2.2.2 hres).2] at hA
        cases hsc : scanSqueeze hTrOps.modLimbs true (pref ++ a :: rest) slots with
        | none => simp [hsc] at hA
        | some q =>
            rcases q with ⟨b_r, b_e, tail⟩
            simp only [hsc, decide_eq_true_eq] at hA
            rcases hA with ⟨hbr_lt, rfl, hj_real, _⟩
            have hspec := rnifs_detEval_accept_spec (C := C) hTrOps ck shape wLen eLen prefix_ oaDet
              (pref ++ a :: rest) hres
            rcases hspec with ⟨tr0, prf, _, _, _, _, _, _, _, _, _, _, hsq⟩
            rw [hsc] at hsq
            rcases hsq with ⟨hbr_birth, _, hacc_a, _, ⟨seed0, t0, d0, _, hq_seed, hbr_seed, hj_birth, _, _⟩, _⟩
            have htr9_sz : 68 < (rnifsTr9 (C := C) trOps tr0 full.1 prf).buf.size :=
              rnifsTr9_size_gt_68 hTrOps tr0 full.1 prf
            have hfirst : isFirstRatchetQuery ["rnifs_rho"]
                ((rnifsTr9 (C := C) trOps tr0 full.1 prf).buf ++
                  encodeFramedHeaderBytes transcriptTagRatchet "rnifs_rho") = true :=
              isFirstRatchetQuery_rnifs _ htr9_sz
            have hpref_br : pref.getD b_r default = seed0 := by
              have hget_eq : (pref ++ a :: rest).getD b_r default = pref.getD b_r default := by
                simp [List.getD_eq_getElem?_getD, List.getElem?_append_left (by omega : b_r < pref.length)]
              rw [← hget_eq, hbr_seed]
            have hget_j : (pref ++ a :: rest).getD b_e default = a := by
              simp [List.getD_eq_getElem?_getD, hpref]
            refine ⟨full, r, wOut, slots, tail, b_r, seed0, t0, _, rfl, hsc, hbr_lt, hj_real,
              hfirst, hbr_birth, hq_seed, hpref_br, hj_birth, by rwa [hget_j] at hacc_a⟩
  obtain ⟨_, _, _, _, _, _, seed1, t1, _, _, _, _, _, _, _, _, _, hj1, _⟩ := get_spec hlen1 hA1
  refine ⟨seed1, fun {a} {rest} hlen hA => ?_⟩
  obtain ⟨full, r, wOut, slots, tail, b_r, seed, t, _, hres, hsc, hbr_lt, hj_real, _, _, _,
    hpref_br, hj, hacc_a⟩ := get_spec hlen hA
  have hde1 := detTrackedEval_detEval 1024 hTrOps.modLimbs ["rnifs_rho"] (pref ++ a1 :: rest1) prog {}
  have hde := detTrackedEval_detEval 1024 hTrOps.modLimbs ["rnifs_rho"] (pref ++ a :: rest) prog {}
  have hb1 : (detEval (fun _ d => d) default (pref ++ a1 :: rest1) prog ∅ (fun _ => none) #[]).2.2.1
      (encodeExpandQueryBytes transcriptExpandDomainTag seed1 (UInt64.ofNat t1)) = some j := by
    rw [← hde1]; exact hj1
  have hb : (detEval (fun _ d => d) default (pref ++ a :: rest) prog ∅ (fun _ => none) #[]).2.2.1
      (encodeExpandQueryBytes transcriptExpandDomainTag seed (UInt64.ofNat t)) = some j := by
    rw [← hde]; exact hj
  have hagree : ∀ i < j, (pref ++ a1 :: rest1).getD i default = (pref ++ a :: rest).getD i default := by
    intro i hi
    simp [List.getD_eq_getElem?_getD, List.getElem?_append_left (by omega : i < pref.length)]
  have hqeq := detEval_birth_unique_agree (fun _ d => d) default
    (pref ++ a1 :: rest1) (pref ++ a :: rest) j hagree prog ∅ (fun _ => none) #[]
    (by simp) (by simp) _ _ hb1 hb
  obtain ⟨hseq, _⟩ := encodeExpandQueryBytes_inj transcriptExpandDomainTag hqeq
  subst hseq
  exact ⟨full, r, wOut, slots, tail, b_r, hres, hsc, hbr_lt, hj_real, hpref_br, hacc_a⟩

private lemma rnifs_caseA_forbFalse_b_r_unique {F_scalar Comm Jac CK StdInst RelInst G : Type}
    [FieldModel F_scalar] [TranscriptField F_scalar] [AddCommGroup G]
    [C : LawfulCommitmentCurve F_scalar Comm Jac CK StdInst RelInst G]
    {trOps : ROTranscriptOps F_scalar Comm}
    (hTrOps : LawfulROTranscriptOps F_scalar Comm (C.ipaOps).affineIsOnCurve trOps)
    (ck : CK) (shape : R1CSShape F_scalar) (wLen eLen : Nat) (prefix_ : String)
    (oaDet : OracleComp Sha256ROSpec
      (ROTranscript × RelInst × RelaxedNIFSProof RelInst Comm × RelaxedR1CSWitness F_scalar))
    (Q_full : Nat)
    (hQprog : (rnifsProgDet (C := C) ck shape wLen eLen prefix_ trOps oaDet).IsTotalQueryBound Q_full)
    (j : Nat) (pref : List Digest32) (hpref : pref.length = j)
    {a1 a2 : Digest32} {rest1 rest2 : List Digest32}
    (hlen1 : Q_full ≤ (pref ++ a1 :: rest1).length)
    (hlen2 : Q_full ≤ (pref ++ a2 :: rest2).length)
    (hA1 : rnifsCaseAPred (C := C) hTrOps ck shape wLen eLen prefix_ oaDet j (pref ++ a1 :: rest1) = true)
    (hA2 : rnifsCaseAPred (C := C) hTrOps ck shape wLen eLen prefix_ oaDet j (pref ++ a2 :: rest2) = true)
    (hnf1 : (detTrackedEval 1024 hTrOps.modLimbs ["rnifs_rho"] (pref ++ a1 :: rest1)
      (rnifsProgDet (C := C) ck shape wLen eLen prefix_ trOps oaDet) {}).2.forbHit = false) :
    ∀ {full1 full2 : RelInst × RelInst} {r1 r2 : F_scalar} {wOut1 wOut2 : RelaxedR1CSWitness F_scalar}
      {slots1 slots2 tail1 tail2 : List Nat} {b_r1 b_r2 : Nat},
      (evalDetPure (fun _ d => d) default
        (rnifsProgDet (C := C) ck shape wLen eLen prefix_ trOps oaDet) (pref ++ a1 :: rest1)).1 =
          some (full1, (r1, wOut1), slots1) →
      (evalDetPure (fun _ d => d) default
        (rnifsProgDet (C := C) ck shape wLen eLen prefix_ trOps oaDet) (pref ++ a2 :: rest2)).1 =
          some (full2, (r2, wOut2), slots2) →
      scanSqueeze hTrOps.modLimbs true (pref ++ a1 :: rest1) slots1 = some (b_r1, j, tail1) →
      scanSqueeze hTrOps.modLimbs true (pref ++ a2 :: rest2) slots2 = some (b_r2, j, tail2) →
      b_r1 = b_r2 := by
  let prog := rnifsProgDet (C := C) ck shape wLen eLen prefix_ trOps oaDet
  intro full1 full2 r1 r2 wOut1 wOut2 slots1 slots2 tail1 tail2 b_r1 b_r2 hres1_in hres2_in hsc1 hsc2
  obtain ⟨seed_u, hseed⟩ := rnifs_caseA_slot_seed_unique (C := C) hTrOps ck shape wLen eLen prefix_ oaDet
    Q_full hQprog j pref hpref hlen1 hlen2 hA1 hA2
  obtain ⟨full1', r1', wOut1', slots1', tail1', b_r1', hres1, hsc1', hb_r1_lt, hj_real1, hpref1, _⟩ :=
    hseed hlen1 hA1
  obtain ⟨full2', r2', wOut2', slots2', tail2', b_r2', hres2, hsc2', hb_r2_lt, _, hpref2, _⟩ :=
    hseed hlen2 hA2
  have hsc1_slots : slots1 = slots1' := by
    change (evalDetPure (fun _ d => d) default prog (pref ++ a1 :: rest1)).1 = _ at hres1_in
    rw [hres1_in] at hres1
    rcases Option.some.inj hres1 with h_eq
    exact (Prod.mk.inj (Prod.mk.inj h_eq).2).2
  have hsc2_slots : slots2 = slots2' := by
    change (evalDetPure (fun _ d => d) default prog (pref ++ a2 :: rest2)).1 = _ at hres2_in
    rw [hres2_in] at hres2
    rcases Option.some.inj hres2 with h_eq
    exact (Prod.mk.inj (Prod.mk.inj h_eq).2).2
  have hbr1_eq : b_r1 = b_r1' := by
    rw [hsc1_slots] at hsc1; rw [hsc1] at hsc1'; exact (Prod.mk.inj (Option.some.inj hsc1')).1
  have hbr2_eq : b_r2 = b_r2' := by
    rw [hsc2_slots] at hsc2; rw [hsc2] at hsc2'; exact (Prod.mk.inj (Option.some.inj hsc2')).1
  rw [hbr1_eq, hbr2_eq]
  have get_qr : ∀ {a : Digest32} {rest : List Digest32} {full : RelInst × RelInst}
      {r : F_scalar} {wOut : RelaxedR1CSWitness F_scalar} {slots tail : List Nat} {b_r : Nat},
      (evalDetPure (fun _ d => d) default prog (pref ++ a :: rest)).1 = some (full, (r, wOut), slots) →
      scanSqueeze hTrOps.modLimbs true (pref ++ a :: rest) slots = some (b_r, j, tail) →
      b_r < j →
      ∃ q_r : ByteArray,
        isFirstRatchetQuery ["rnifs_rho"] q_r = true ∧
        isExpandQuery q_r = false ∧
        (detTrackedEval 1024 hTrOps.modLimbs ["rnifs_rho"] (pref ++ a :: rest) prog {}).2.births q_r =
          some b_r ∧
        (detTrackedEval 1024 hTrOps.modLimbs ["rnifs_rho"] (pref ++ a :: rest) prog {}).2.cache.toFn q_r =
          some ((pref ++ a :: rest).getD b_r default) := by
    intro a rest full r wOut slots tail b_r hres hsc hbr
    obtain ⟨tr0, prf, _, _, _, _, _, _, _, _, _, _, hsq⟩ :=
      rnifs_detEval_accept_spec (C := C) hTrOps ck shape wLen eLen prefix_ oaDet (pref ++ a :: rest) hres
    rw [hsc] at hsq
    rcases hsq with ⟨hbr_b, _, _, _, ⟨seed0, _, _, _, _, hbr_s, _, _, _⟩, _⟩
    have htr9_sz : 68 < (rnifsTr9 (C := C) trOps tr0 full.1 prf).buf.size :=
      rnifsTr9_size_gt_68 hTrOps tr0 full.1 prf
    have hfirst := isFirstRatchetQuery_rnifs _ htr9_sz
    have hne_exp : isExpandQuery ((rnifsTr9 (C := C) trOps tr0 full.1 prf).buf ++
        encodeFramedHeaderBytes transcriptTagRatchet "rnifs_rho") = false := by
      dsimp only [isFirstRatchetQuery] at hfirst
      simp only [Bool.and_eq_true, Bool.not_eq_true'] at hfirst
      exact hfirst.1
    have hc_ok := (detTrackedEval_invariants 1024 hTrOps.modLimbs ["rnifs_rho"] (pref ++ a :: rest) prog {}
      (wellFormedWBlock_empty 1024 hTrOps.modLimbs) (cacheTapeInv_empty _)
      (fun _ => forbOrderInv_empty ["rnifs_rho"])).2.1
    exact ⟨_, hfirst, hne_exp, hbr_b, (hc_ok.births_ok _ b_r hbr_b).2.1⟩
  obtain ⟨q_r1, hfr1, hne1, hbr1_b, hbr1_c⟩ := get_qr hres1 hsc1' hb_r1_lt
  obtain ⟨q_r2, hfr2, hne2, hbr2_b, hbr2_c⟩ := get_qr hres2 hsc2' hb_r2_lt
  have hreal1 := rnifs_evalDetPure_realized_eq (C := C) hTrOps ck shape wLen eLen prefix_ oaDet
    Q_full hQprog (pref ++ a1 :: rest1) hlen1
  have hj_lt_st1 : j < (detTrackedEval 1024 hTrOps.modLimbs ["rnifs_rho"] (pref ++ a1 :: rest1) prog {}).2.realized.size := by
    rw [← hreal1.2.2.1]; exact hj_real1
  obtain ⟨q1, hq1_b⟩ := detTrackedEval_realized_has_birth 1024 hTrOps.modLimbs ["rnifs_rho"]
    (pref ++ a1 :: rest1) prog {} (cacheTapeInv_empty _) (fun k hk => by simp at hk)
    b_r2' (lt_trans hb_r2_lt hj_lt_st1)
  have hde1 := detTrackedEval_detEval 1024 hTrOps.modLimbs ["rnifs_rho"] (pref ++ a1 :: rest1) prog {}
  have hde2 := detTrackedEval_detEval 1024 hTrOps.modLimbs ["rnifs_rho"] (pref ++ a2 :: rest2) prog {}
  have hagree : ∀ i < b_r2', (pref ++ a1 :: rest1).getD i default = (pref ++ a2 :: rest2).getD i default := by
    intro i hi
    simp [List.getD_eq_getElem?_getD, List.getElem?_append_left (lt_trans hi (by omega : b_r2' < pref.length))]
  have hq1_eq_qr2 : q1 = q_r2 := detEval_birth_unique_agree (fun _ d => d) default
    (pref ++ a1 :: rest1) (pref ++ a2 :: rest2) b_r2' hagree prog ∅ (fun _ => none) #[]
    (by simp) (by simp) q1 q_r2 (by rw [← hde1]; exact hq1_b) (by rw [← hde2]; exact hbr2_b)
  rw [hq1_eq_qr2] at hq1_b
  have hinv1 := detTrackedEval_invariants 1024 hTrOps.modLimbs ["rnifs_rho"] (pref ++ a1 :: rest1) prog {}
    (wellFormedWBlock_empty 1024 hTrOps.modLimbs) (cacheTapeInv_empty _)
    (fun _ => forbOrderInv_empty ["rnifs_rho"])
  have hc_qr2_1 : (detTrackedEval 1024 hTrOps.modLimbs ["rnifs_rho"] (pref ++ a1 :: rest1) prog {}).2.cache.toFn q_r2 =
      some seed_u := by
    have hb_ok := (hinv1.2.1.births_ok q_r2 b_r2' hq1_b).2.1
    have hget_b2 : (pref ++ a1 :: rest1).getD b_r2' default = pref.getD b_r2' default := by
      simp [List.getD_eq_getElem?_getD, List.getElem?_append_left (by omega : b_r2' < pref.length)]
    rw [hb_ok, hget_b2, hpref2]
  have hc_qr1_1 : (detTrackedEval 1024 hTrOps.modLimbs ["rnifs_rho"] (pref ++ a1 :: rest1) prog {}).2.cache.toFn q_r1 =
      some seed_u := by
    have hget_b1 : (pref ++ a1 :: rest1).getD b_r1' default = pref.getD b_r1' default := by
      simp [List.getD_eq_getElem?_getD, List.getElem?_append_left (by omega : b_r1' < pref.length)]
    rwa [hget_b1, hpref1] at hbr1_c
  have hinj1 := detTrackedEval_firstRatchetInjInv 1024 hTrOps.modLimbs ["rnifs_rho"] (pref ++ a1 :: rest1) prog {}
    (wellFormedWBlock_empty 1024 hTrOps.modLimbs) (cacheTapeInv_empty _)
    (fun _ => forbOrderInv_empty ["rnifs_rho"]) (fun _ => firstRatchetInjInv_empty ["rnifs_rho"]) hnf1
  have hqr_eq : q_r1 = q_r2 := hinj1 q_r1 q_r2 seed_u hc_qr1_1 hc_qr2_1 hne1 hne2 hfr1 hfr2
  rw [← hqr_eq, hbr1_b] at hq1_b
  exact Option.some.inj hq1_b

private lemma rnifs_caseA_bounds {F_scalar Comm Jac CK StdInst RelInst G : Type}
    [FieldModel F_scalar] [TranscriptField F_scalar] [AddCommGroup G]
    [C : LawfulCommitmentCurve F_scalar Comm Jac CK StdInst RelInst G]
    {trOps : ROTranscriptOps F_scalar Comm}
    (hTrOps : LawfulROTranscriptOps F_scalar Comm (C.ipaOps).affineIsOnCurve trOps)
    (ck : CK) (hKey : LawfulCommitmentKey (C := C) ck) (shape : R1CSShape F_scalar)
    (wLen eLen Q : Nat) (hQlt_cut : Q < 3 * 2 ^ 127)
    (hlen : max wLen eLen ≤ (C.ckGens ck).size) (prefix_ : String)
    (instMod : Module F_scalar G) (hMod_inst : instMod = FieldModel.moduleOfOrderDvd hKey.order_dvd)
    (hMod : hTrOps.modLimbs.toNat = FieldModel.modulus F_scalar)
    (hBound : FieldModel.modulus F_scalar < 2 ^ 255) (hPos : 1 < FieldModel.modulus F_scalar)
    (oaDet : OracleComp Sha256ROSpec
      (ROTranscript × RelInst × RelaxedNIFSProof RelInst Comm × RelaxedR1CSWitness F_scalar))
    (hQoa : oaDet.IsTotalQueryBound Q) :
    letI : MeasurableSpace (List Digest32) := ⊤
    let progDet := rnifsProgDet (C := C) ck shape wLen eLen prefix_ trOps oaDet
    let rewinder := rnifsRewinder (F_scalar := F_scalar) hTrOps.modLimbs (FieldModel.modulus F_scalar) hPos wLen eLen Q
    let okPred := rnifsOkPred (C := C) ck shape wLen eLen hlen instMod
    let runTape0 := fun tape0 => nifsFromDetView (evalDetSeededRerunSpec (fun _ d => d) progDet) rewinder
      (evalDetPure (fun (_ : Sha256ROSpec.Domain) (d : Digest32) => d) default progDet tape0)
    let Q_full := Q + 2 * (1 + transcriptSqueezeMaxAttempts)
    (∫⁻ tape : List Digest32,
      ∑ j : Fin Q,
        if rnifsCaseAPred (C := C) hTrOps ck shape wLen eLen prefix_ oaDet j.val tape = true then
          rnifsExtraCalls (evalDetSeededRerunSpec (fun _ d => d) progDet) rewinder
            (evalDetPure (fun (_ : Sha256ROSpec.Domain) (d : Digest32) => d) default progDet tape)
        else 0 ∂𝒟[sampleList (Ans := Digest32) Q_full]) ≤ 4 * (Q : ℝ≥0∞) ∧
    (∫⁻ tape : List Digest32,
      ∑ j : Fin Q,
        if (rnifsCaseAPred (C := C) hTrOps ck shape wLen eLen prefix_ oaDet j.val tape &&
            !(detTrackedEval 1024 hTrOps.modLimbs ["rnifs_rho"] tape progDet {}).2.forbHit) = true then
          Pr{let r ← runTape0 tape}[(r.1.1.isSome && !okPred r.1) = true]
        else 0 ∂𝒟[sampleList (Ans := Digest32) Q_full]) ≤
      (Q : ℝ≥0∞) * (2 / ↑(FieldModel.modulus F_scalar - 1)) := by
  let : MeasurableSpace Digest32 := ⊤
  let : DiscreteMeasurableSpace Digest32 := ⟨fun _ => trivial⟩
  let : MeasurableSpace (List Digest32) := ⊤
  let : DiscreteMeasurableSpace (List Digest32) := ⟨fun _ => trivial⟩
  intro progDet rewinder okPred runTape0 Q_full
  have hQprog : progDet.IsTotalQueryBound Q_full :=
    isTotalQueryBound_rnifsProgDet (C := C) hTrOps ck shape wLen eLen Q prefix_ oaDet hQoa
  have hpAcc_le : ↑(FieldModel.modulus F_scalar - 1) * (2 / (2 ^ 256 : ℝ≥0∞)) ≤ 1 := by
    have hmul : (FieldModel.modulus F_scalar - 1) * 2 ≤ 2 ^ 256 := by omega
    rw [← mul_div_assoc, ENNReal.div_le_iff (by norm_num) (by norm_num), one_mul]
    exact_mod_cast hmul
  have hslot : ∀ j : Fin Q,
      (∫⁻ tape : List Digest32,
        if rnifsCaseAPred (C := C) hTrOps ck shape wLen eLen prefix_ oaDet j.val tape = true then
          rnifsExtraCalls (evalDetSeededRerunSpec (fun _ d => d) progDet) rewinder
            (evalDetPure (fun _ d => d) default progDet tape)
        else 0 ∂𝒟[sampleList (Ans := Digest32) Q_full]) ≤
        2 + 2 * (↑(j.val * (j.val - 1)) / (2 ^ 256 : ℝ≥0∞)) ∧
      (∫⁻ tape : List Digest32,
        if (rnifsCaseAPred (C := C) hTrOps ck shape wLen eLen prefix_ oaDet j.val tape &&
            !(detTrackedEval 1024 hTrOps.modLimbs ["rnifs_rho"] tape progDet {}).2.forbHit) = true then
          Pr{let r ← runTape0 tape}[(r.1.1.isSome && !okPred r.1) = true]
        else 0 ∂𝒟[sampleList (Ans := Digest32) Q_full]) ≤
        ↑(FieldModel.modulus F_scalar - 1) * (2 / 2 ^ 256) * (2 / ↑(FieldModel.modulus F_scalar - 1)) := by
    intro j
    have hj_lt : j.val < Q_full := by dsimp [Q_full]; omega
    have hsplit : sampleList (Ans := Digest32) Q_full =ᵈ
        (do let pref ← sampleList (Ans := Digest32) j.val
            let a0 ← $ᵗ Digest32
            let rest ← sampleList (Ans := Digest32) (Q_full - 1 - j.val)
            pure (pref ++ [a0] ++ rest)) := by
      have hq : Q_full = j.val + 1 + (Q_full - 1 - j.val) := by omega
      conv_lhs => rw [hq]
      exact evalDistEq_sampleList_split j.val (Q_full - 1 - j.val)
    have hsplit2 :
        (∫⁻ tape : List Digest32,
          if (rnifsCaseAPred (C := C) hTrOps ck shape wLen eLen prefix_ oaDet j.val tape &&
              !(detTrackedEval 1024 hTrOps.modLimbs ["rnifs_rho"] tape progDet {}).2.forbHit) = true then
            Pr{let r ← runTape0 tape}[(r.1.1.isSome && !okPred r.1) = true]
          else 0 ∂𝒟[sampleList (Ans := Digest32) Q_full]) =
        (∫⁻ pref : List Digest32,
          ∫⁻ a0 : Digest32,
            ∫⁻ rest : List Digest32,
              if (rnifsCaseAPred (C := C) hTrOps ck shape wLen eLen prefix_ oaDet j.val (pref ++ a0 :: rest) &&
                  !(detTrackedEval 1024 hTrOps.modLimbs ["rnifs_rho"] (pref ++ a0 :: rest) progDet {}).2.forbHit) = true then
                Pr{let r ← runTape0 (pref ++ a0 :: rest)}[(r.1.1.isSome && !okPred r.1) = true]
              else 0 ∂𝒟[sampleList (Ans := Digest32) (Q_full - 1 - j.val)] ∂𝒟[$ᵗ Digest32]
          ∂𝒟[sampleList (Ans := Digest32) j.val]) := by
      rw [hsplit.evalDist_eq, lintegral_evalDist_bind_of_discrete _ _ Measurable.of_discrete]
      refine MeasureTheory.lintegral_congr_ae (Filter.Eventually.of_forall fun pref => ?_)
      dsimp only
      rw [lintegral_evalDist_bind_of_discrete _ _ Measurable.of_discrete]
      refine MeasureTheory.lintegral_congr_ae (Filter.Eventually.of_forall fun a0 => ?_)
      dsimp only
      rw [lintegral_evalDist_bind_of_discrete _ _ Measurable.of_discrete]
      simp [List.append_assoc]
    have hsplit1 :
        (∫⁻ tape : List Digest32,
          if rnifsCaseAPred (C := C) hTrOps ck shape wLen eLen prefix_ oaDet j.val tape = true then
            rnifsExtraCalls (evalDetSeededRerunSpec (fun _ d => d) progDet) rewinder
              (evalDetPure (fun _ d => d) default progDet tape)
          else 0 ∂𝒟[sampleList (Ans := Digest32) Q_full]) =
        (∫⁻ pref : List Digest32,
          ∫⁻ a0 : Digest32,
            ∫⁻ rest : List Digest32,
              if rnifsCaseAPred (C := C) hTrOps ck shape wLen eLen prefix_ oaDet j.val (pref ++ a0 :: rest) = true then
                rnifsExtraCalls (evalDetSeededRerunSpec (fun _ d => d) progDet) rewinder
                  (evalDetPure (fun _ d => d) default progDet (pref ++ a0 :: rest))
              else 0 ∂𝒟[sampleList (Ans := Digest32) (Q_full - 1 - j.val)] ∂𝒟[$ᵗ Digest32]
          ∂𝒟[sampleList (Ans := Digest32) j.val]) := by
      rw [hsplit.evalDist_eq, lintegral_evalDist_bind_of_discrete _ _ Measurable.of_discrete]
      refine MeasureTheory.lintegral_congr_ae (Filter.Eventually.of_forall fun pref => ?_)
      dsimp only
      rw [lintegral_evalDist_bind_of_discrete _ _ Measurable.of_discrete]
      refine MeasureTheory.lintegral_congr_ae (Filter.Eventually.of_forall fun a0 => ?_)
      dsimp only
      rw [lintegral_evalDist_bind_of_discrete _ _ Measurable.of_discrete]
      simp [List.append_assoc]
    rw [hsplit1, hsplit2]
    refine ⟨?_, ?_⟩
    · have hpref_calls : ∀ pref ∈ support (sampleList (Ans := Digest32) j.val),
          (∫⁻ a0 : Digest32,
            ∫⁻ rest : List Digest32,
              if rnifsCaseAPred (C := C) hTrOps ck shape wLen eLen prefix_ oaDet j.val (pref ++ a0 :: rest) = true then
                rnifsExtraCalls (evalDetSeededRerunSpec (fun _ d => d) progDet) rewinder
                  (evalDetPure (fun _ d => d) default progDet (pref ++ a0 :: rest))
              else 0 ∂𝒟[sampleList (Ans := Digest32) (Q_full - 1 - j.val)] ∂𝒟[$ᵗ Digest32]) ≤
          2 * ((1 : ℝ≥0∞) + ∑ i : Fin j.val, ∑ k : Fin j.val,
            if i ≠ k ∧ pref.getD i.val default = pref.getD k.val default then 1 else 0) := by
        intro pref hpref_mem
        have hpref := length_of_mem_support_sampleList j.val pref hpref_mem
        by_cases hex : ∃ (a0 : Digest32) (rest0 : List Digest32),
            rest0 ∈ support (sampleList (Ans := Digest32) (Q_full - 1 - j.val)) ∧
            rnifsCaseAPred (C := C) hTrOps ck shape wLen eLen prefix_ oaDet j.val (pref ++ a0 :: rest0) = true
        · rcases hex with ⟨aw, rw0, hrw0, hAw⟩
          have hlenw : Q_full ≤ (pref ++ aw :: rw0).length := by
            have hrl := length_of_mem_support_sampleList _ rw0 hrw0
            simp only [List.length_append, List.length_cons, hpref, hrl]; omega
          obtain ⟨seed_u, hseed⟩ := rnifs_caseA_slot_seed_unique (C := C) hTrOps ck shape wLen eLen prefix_
            oaDet Q_full hQprog j.val pref hpref hlenw hlenw hAw hAw
          let S : Finset (Fin j.val) := Finset.univ.filter fun b_r => pref.getD b_r.val default = seed_u
          let EvAt := fun (b_r : Fin j.val) (tape : List Digest32) =>
            rnifsCaseAPred (C := C) hTrOps ck shape wLen eLen prefix_ oaDet j.val tape &&
            match (evalDetPure (fun _ d => d) default progDet tape).1 with
            | some (_, _, slots) =>
                match scanSqueeze hTrOps.modLimbs true tape slots with
                | some (b_r', _, _) => decide (b_r' = b_r.val)
                | none => false
            | none => false
          have hper_br : ∀ b_r : Fin j.val,
              (∫⁻ a0 : Digest32,
                ∫⁻ rest : List Digest32,
                  if EvAt b_r (pref ++ a0 :: rest) = true then
                    rnifsExtraCalls (evalDetSeededRerunSpec (fun _ d => d) progDet) rewinder
                      (evalDetPure (fun _ d => d) default progDet (pref ++ a0 :: rest))
                  else 0 ∂𝒟[sampleList (Ans := Digest32) (Q_full - 1 - j.val)] ∂𝒟[$ᵗ Digest32]) ≤ 2 := by
            intro b_r
            have h1 := rnifs_oneRound_at_slot (C := C) hTrOps ck hKey shape wLen eLen Q Q_full hQlt_cut hlen
              prefix_ instMod hMod_inst hMod hBound hPos oaDet hQprog j.val hj_lt pref hpref b_r.val b_r.isLt
              (EvAt b_r) fun a0 rest0 hr0 hev => by
              simp only [EvAt, Bool.and_eq_true] at hev
              have hlen0 : Q_full ≤ (pref ++ a0 :: rest0).length := by
                have hrl := length_of_mem_support_sampleList _ rest0 hr0
                simp only [List.length_append, List.length_cons, hpref, hrl]; omega
              obtain ⟨full0, r0, wOut0, slots0, tail0, b_r', hacc0, hsc0, _, hj_real, _, hacc_a⟩ :=
                hseed hlen0 hev.1
              have hb_eq : b_r' = b_r.val := by
                have h2 := hev.2
                dsimp only [progDet] at h2
                rw [hacc0] at h2
                dsimp only at h2
                rw [hsc0] at h2
                simpa using h2
              subst hb_eq
              exact ⟨full0, r0, wOut0, slots0, tail0, hacc0, hsc0, hj_real, hacc_a⟩
            exact h1.1.trans (mul_le_of_le_one_right zero_le hpAcc_le)
          have hpoint :
              (∫⁻ a0 : Digest32,
                ∫⁻ rest : List Digest32,
                  if rnifsCaseAPred (C := C) hTrOps ck shape wLen eLen prefix_ oaDet j.val (pref ++ a0 :: rest) = true then
                    rnifsExtraCalls (evalDetSeededRerunSpec (fun _ d => d) progDet) rewinder
                      (evalDetPure (fun _ d => d) default progDet (pref ++ a0 :: rest))
                  else 0 ∂𝒟[sampleList (Ans := Digest32) (Q_full - 1 - j.val)] ∂𝒟[$ᵗ Digest32]) ≤
              ∑ b_r ∈ S,
                ∫⁻ a0 : Digest32,
                  ∫⁻ rest : List Digest32,
                    if EvAt b_r (pref ++ a0 :: rest) = true then
                      rnifsExtraCalls (evalDetSeededRerunSpec (fun _ d => d) progDet) rewinder
                        (evalDetPure (fun _ d => d) default progDet (pref ++ a0 :: rest))
                    else 0 ∂𝒟[sampleList (Ans := Digest32) (Q_full - 1 - j.val)] ∂𝒟[$ᵗ Digest32] := by
            rw [← MeasureTheory.lintegral_finsetSum _ fun _ _ => Measurable.of_discrete]
            refine MeasureTheory.lintegral_mono_ae (Filter.Eventually.of_forall fun a0 => ?_)
            rw [← MeasureTheory.lintegral_finsetSum _ fun _ _ => Measurable.of_discrete]
            refine MeasureTheory.lintegral_mono_ae (evalDist.ae_of_forall_mem_support _ _
              MeasurableSet.of_discrete fun rest hr0 => ?_)
            by_cases hA : rnifsCaseAPred (C := C) hTrOps ck shape wLen eLen prefix_ oaDet j.val (pref ++ a0 :: rest) = true
            · have hlen0 : Q_full ≤ (pref ++ a0 :: rest).length := by
                have hrl := length_of_mem_support_sampleList _ rest hr0
                simp only [List.length_append, List.length_cons, hpref, hrl]; omega
              obtain ⟨full0, r0, wOut0, slots0, tail0, b_r', hacc0, hsc0, hb_r_lt, _, hpref_br, _⟩ :=
                hseed hlen0 hA
              let bf : Fin j.val := ⟨b_r', hb_r_lt⟩
              have hbfS : bf ∈ S := by
                dsimp only [S, bf]
                rw [Finset.mem_filter]
                exact ⟨Finset.mem_univ _, hpref_br⟩
              have hev : EvAt bf (pref ++ a0 :: rest) = true := by
                dsimp only [EvAt, progDet]
                rw [hA, hacc0]
                dsimp only
                rw [hsc0]
                simp [bf]
              refine le_trans ?_ (Finset.single_le_sum (fun _ _ => zero_le) hbfS)
              simp [hA, hev]
            · simp [hA]
          have hS_card : (S.card : ℝ≥0∞) ≤ (1 : ℝ≥0∞) + ∑ i : Fin j.val, ∑ k : Fin j.val,
              if i ≠ k ∧ pref.getD i.val default = pref.getD k.val default then 1 else 0 := by
            have hcard_nat : S.card ≤ 1 + ∑ i : Fin j.val, ∑ k : Fin j.val,
                if i ≠ k ∧ pref.getD i.val default = pref.getD k.val default then 1 else 0 := by
              have h1 : S.card ≤ 1 + S.card * (S.card - 1) := by
                rcases Nat.lt_trichotomy S.card 1 with hc | hc | hc
                · have : S.card = 0 := by omega
                  simp [this]
                · simp [hc]
                · have hge2 : 2 ≤ S.card := hc
                  have := Nat.le_mul_of_pos_right S.card (by omega : 0 < S.card - 1)
                  omega
              refine h1.trans (Nat.add_le_add_left ?_ 1)
              have hsub : S.card * (S.card - 1) = ∑ i ∈ S, ∑ k ∈ S, if i ≠ k then 1 else 0 := by
                have hin : ∀ i ∈ S, (∑ k ∈ S, if i ≠ k then 1 else 0) = S.card - 1 := by
                  intro i hi
                  have hflt : S.filter (fun k => i ≠ k) = S.erase i := by
                    ext k; simp only [Finset.mem_filter, Finset.mem_erase, ne_comm]; tauto
                  rw [← Finset.sum_filter, hflt, Finset.sum_const, smul_eq_mul, mul_one,
                    Finset.card_erase_of_mem hi]
                rw [Finset.sum_congr rfl hin, Finset.sum_const, smul_eq_mul]
              rw [hsub]
              have hstep1 : ∑ i ∈ S, ∑ k ∈ S, (if i ≠ k then 1 else 0) ≤
                  ∑ i ∈ S, ∑ k : Fin j.val,
                    if i ≠ k ∧ pref.getD i.val default = pref.getD k.val default then 1 else 0 := by
                refine Finset.sum_le_sum fun i hi => ?_
                have hsame : ∑ k ∈ S, (if i ≠ k then 1 else 0) =
                    ∑ k ∈ S, (if i ≠ k ∧ pref.getD i.val default = pref.getD k.val default then 1 else 0) := by
                  refine Finset.sum_congr rfl fun k hk => ?_
                  have hiS : pref.getD i.val default = seed_u := (Finset.mem_filter.mp hi).2
                  have hkS : pref.getD k.val default = seed_u := (Finset.mem_filter.mp hk).2
                  rw [hiS, hkS]
                  by_cases hik : i = k <;> simp [hik]
                rw [hsame]
                exact Finset.sum_le_sum_of_subset (Finset.subset_univ S)
              exact hstep1.trans (Finset.sum_le_sum_of_subset (Finset.subset_univ S))
            exact_mod_cast hcard_nat
          calc (∫⁻ a0 : Digest32,
                  ∫⁻ rest : List Digest32,
                    if rnifsCaseAPred (C := C) hTrOps ck shape wLen eLen prefix_ oaDet j.val (pref ++ a0 :: rest) = true then
                      rnifsExtraCalls (evalDetSeededRerunSpec (fun _ d => d) progDet) rewinder
                        (evalDetPure (fun _ d => d) default progDet (pref ++ a0 :: rest))
                    else 0 ∂𝒟[sampleList (Ans := Digest32) (Q_full - 1 - j.val)] ∂𝒟[$ᵗ Digest32])
              ≤ ∑ _b_r ∈ S, (2 : ℝ≥0∞) :=
                hpoint.trans (Finset.sum_le_sum fun b_r _ => hper_br b_r)
            _ = (S.card : ℝ≥0∞) * 2 := by rw [Finset.sum_const, nsmul_eq_mul]
            _ = 2 * (S.card : ℝ≥0∞) := mul_comm _ _
            _ ≤ 2 * _ := by gcongr
        · have hzero : (∫⁻ a0 : Digest32,
              ∫⁻ rest : List Digest32,
                if rnifsCaseAPred (C := C) hTrOps ck shape wLen eLen prefix_ oaDet j.val (pref ++ a0 :: rest) = true then
                  rnifsExtraCalls (evalDetSeededRerunSpec (fun _ d => d) progDet) rewinder
                    (evalDetPure (fun _ d => d) default progDet (pref ++ a0 :: rest))
                else 0 ∂𝒟[sampleList (Ans := Digest32) (Q_full - 1 - j.val)] ∂𝒟[$ᵗ Digest32]) = 0 := by
            rw [MeasureTheory.lintegral_eq_zero_iff' Measurable.of_discrete.aemeasurable]
            refine Filter.Eventually.of_forall fun a0 => ?_
            dsimp only
            change _ = 0
            rw [MeasureTheory.lintegral_eq_zero_iff' Measurable.of_discrete.aemeasurable]
            exact evalDist.ae_of_forall_mem_support _ _ MeasurableSet.of_discrete fun rest hrest => by
              by_cases hA : rnifsCaseAPred (C := C) hTrOps ck shape wLen eLen prefix_ oaDet j.val (pref ++ a0 :: rest) = true
              · exact False.elim (hex ⟨a0, rest, hrest, hA⟩)
              · simp [hA]
          rw [hzero]; exact zero_le
      calc (∫⁻ pref : List Digest32,
              ∫⁻ a0 : Digest32,
                ∫⁻ rest : List Digest32,
                  if rnifsCaseAPred (C := C) hTrOps ck shape wLen eLen prefix_ oaDet j.val (pref ++ a0 :: rest) = true then
                    rnifsExtraCalls (evalDetSeededRerunSpec (fun _ d => d) progDet) rewinder
                      (evalDetPure (fun _ d => d) default progDet (pref ++ a0 :: rest))
                  else 0 ∂𝒟[sampleList (Ans := Digest32) (Q_full - 1 - j.val)] ∂𝒟[$ᵗ Digest32]
              ∂𝒟[sampleList (Ans := Digest32) j.val])
          ≤ ∫⁻ pref : List Digest32, 2 * ((1 : ℝ≥0∞) + ∑ i : Fin j.val, ∑ k : Fin j.val,
              if i ≠ k ∧ pref.getD i.val default = pref.getD k.val default then 1 else 0)
              ∂𝒟[sampleList (Ans := Digest32) j.val] :=
            MeasureTheory.lintegral_mono_ae (evalDist.ae_of_forall_mem_support _ _
              MeasurableSet.of_discrete hpref_calls)
        _ = 2 * ((∫⁻ _pref, (1 : ℝ≥0∞) ∂𝒟[sampleList (Ans := Digest32) j.val]) +
              ∫⁻ pref : List Digest32, ∑ i : Fin j.val, ∑ k : Fin j.val,
                if i ≠ k ∧ pref.getD i.val default = pref.getD k.val default then 1 else 0
                ∂𝒟[sampleList (Ans := Digest32) j.val]) := by
            rw [MeasureTheory.lintegral_const_mul _ Measurable.of_discrete,
              MeasureTheory.lintegral_add_left measurable_const]
        _ ≤ 2 * (1 + ↑(j.val * (j.val - 1)) / (2 ^ 256 : ℝ≥0∞)) := by
            gcongr
            · rw [MeasureTheory.lintegral_const, evalDist_apply_univ_eq_one, mul_one]
            · exact lintegral_pairs_sampleList j.val
        _ = 2 + 2 * (↑(j.val * (j.val - 1)) / (2 ^ 256 : ℝ≥0∞)) := by ring
    · have hpref_err : ∀ pref ∈ support (sampleList (Ans := Digest32) j.val),
          (∫⁻ a0 : Digest32,
            ∫⁻ rest : List Digest32,
              if (rnifsCaseAPred (C := C) hTrOps ck shape wLen eLen prefix_ oaDet j.val (pref ++ a0 :: rest) &&
                  !(detTrackedEval 1024 hTrOps.modLimbs ["rnifs_rho"] (pref ++ a0 :: rest) progDet {}).2.forbHit) = true then
                Pr{let r ← runTape0 (pref ++ a0 :: rest)}[(r.1.1.isSome && !okPred r.1) = true]
              else 0 ∂𝒟[sampleList (Ans := Digest32) (Q_full - 1 - j.val)] ∂𝒟[$ᵗ Digest32]) ≤
          ↑(FieldModel.modulus F_scalar - 1) * (2 / 2 ^ 256) * (2 / ↑(FieldModel.modulus F_scalar - 1)) := by
        intro pref hpref_mem
        have hpref := length_of_mem_support_sampleList j.val pref hpref_mem
        by_cases hex : ∃ (a0 : Digest32) (rest0 : List Digest32),
            rest0 ∈ support (sampleList (Ans := Digest32) (Q_full - 1 - j.val)) ∧
            (rnifsCaseAPred (C := C) hTrOps ck shape wLen eLen prefix_ oaDet j.val (pref ++ a0 :: rest0) &&
              !(detTrackedEval 1024 hTrOps.modLimbs ["rnifs_rho"] (pref ++ a0 :: rest0) progDet {}).2.forbHit) = true
        · rcases hex with ⟨aw, rw0, hrw0, hAw_both⟩
          simp only [Bool.and_eq_true, Bool.not_eq_true'] at hAw_both
          rcases hAw_both with ⟨hAw, hnfw⟩
          have hlenw : Q_full ≤ (pref ++ aw :: rw0).length := by
            have hrl := length_of_mem_support_sampleList _ rw0 hrw0
            simp only [List.length_append, List.length_cons, hpref, hrl]; omega
          obtain ⟨seed_u, hseed⟩ := rnifs_caseA_slot_seed_unique (C := C) hTrOps ck shape wLen eLen prefix_
            oaDet Q_full hQprog j.val pref hpref hlenw hlenw hAw hAw
          obtain ⟨fullw, rwv, wOutw, slotsw, tailw, b_rw, hresw, hscw, hb_rw_lt, _, _, _⟩ :=
            hseed hlenw hAw
          have hEv_all : ∀ (a0 : Digest32) (rest0 : List Digest32),
              rest0 ∈ support (sampleList (Ans := Digest32) (Q_full - 1 - j.val)) →
              rnifsCaseAPred (C := C) hTrOps ck shape wLen eLen prefix_ oaDet j.val (pref ++ a0 :: rest0) = true →
              ∃ full0 r0 wOut0 slots0 tail0,
                (evalDetPure (fun _ d => d) default progDet (pref ++ a0 :: rest0)).1 =
                  some (full0, (r0, wOut0), slots0) ∧
                scanSqueeze hTrOps.modLimbs true (pref ++ a0 :: rest0) slots0 = some (b_rw, j.val, tail0) ∧
                j.val < (evalDetPure (fun _ d => d) default progDet (pref ++ a0 :: rest0)).2.length ∧
                digestAccepted hTrOps.modLimbs true a0 = true := by
            intro a0 rest0 hr0 hev
            have hlen0 : Q_full ≤ (pref ++ a0 :: rest0).length := by
              have hrl := length_of_mem_support_sampleList _ rest0 hr0
              simp only [List.length_append, List.length_cons, hpref, hrl]; omega
            obtain ⟨full0, r0, wOut0, slots0, tail0, b_r0, hacc0, hsc0, _, hj_real, _, hacc_a⟩ :=
              hseed hlen0 hev
            have hbr_eq : b_rw = b_r0 := rnifs_caseA_forbFalse_b_r_unique (C := C) hTrOps ck shape
              wLen eLen prefix_ oaDet Q_full hQprog j.val pref hpref hlenw hlen0 hAw hev hnfw
              hresw hacc0 hscw hsc0
            subst hbr_eq
            exact ⟨full0, r0, wOut0, slots0, tail0, hacc0, hsc0, hj_real, hacc_a⟩
          have h1 := rnifs_oneRound_at_slot (C := C) hTrOps ck hKey shape wLen eLen Q Q_full hQlt_cut hlen
            prefix_ instMod hMod_inst hMod hBound hPos oaDet hQprog j.val hj_lt pref hpref b_rw hb_rw_lt
            (rnifsCaseAPred (C := C) hTrOps ck shape wLen eLen prefix_ oaDet j.val) hEv_all
          dsimp only [progDet, rewinder, okPred, runTape0] at h1 ⊢
          exact h1.2
        · have hzero : (∫⁻ a0 : Digest32,
              ∫⁻ rest : List Digest32,
                if (rnifsCaseAPred (C := C) hTrOps ck shape wLen eLen prefix_ oaDet j.val (pref ++ a0 :: rest) &&
                    !(detTrackedEval 1024 hTrOps.modLimbs ["rnifs_rho"] (pref ++ a0 :: rest) progDet {}).2.forbHit) = true then
                  Pr{let r ← runTape0 (pref ++ a0 :: rest)}[(r.1.1.isSome && !okPred r.1) = true]
                else 0 ∂𝒟[sampleList (Ans := Digest32) (Q_full - 1 - j.val)] ∂𝒟[$ᵗ Digest32]) = 0 := by
            rw [MeasureTheory.lintegral_eq_zero_iff' Measurable.of_discrete.aemeasurable]
            refine Filter.Eventually.of_forall fun a0 => ?_
            dsimp only
            change _ = 0
            rw [MeasureTheory.lintegral_eq_zero_iff' Measurable.of_discrete.aemeasurable]
            exact evalDist.ae_of_forall_mem_support _ _ MeasurableSet.of_discrete fun rest hrest => by
              by_cases hA : (rnifsCaseAPred (C := C) hTrOps ck shape wLen eLen prefix_ oaDet j.val (pref ++ a0 :: rest) &&
                  !(detTrackedEval 1024 hTrOps.modLimbs ["rnifs_rho"] (pref ++ a0 :: rest) progDet {}).2.forbHit) = true
              · exact False.elim (hex ⟨a0, rest, hrest, hA⟩)
              · simp [hA]
          rw [hzero]; exact zero_le
      calc (∫⁻ pref : List Digest32,
              ∫⁻ a0 : Digest32,
                ∫⁻ rest : List Digest32,
                  if (rnifsCaseAPred (C := C) hTrOps ck shape wLen eLen prefix_ oaDet j.val (pref ++ a0 :: rest) &&
                      !(detTrackedEval 1024 hTrOps.modLimbs ["rnifs_rho"] (pref ++ a0 :: rest) progDet {}).2.forbHit) = true then
                    Pr{let r ← runTape0 (pref ++ a0 :: rest)}[(r.1.1.isSome && !okPred r.1) = true]
                  else 0 ∂𝒟[sampleList (Ans := Digest32) (Q_full - 1 - j.val)] ∂𝒟[$ᵗ Digest32]
              ∂𝒟[sampleList (Ans := Digest32) j.val])
          ≤ ∫⁻ _pref : List Digest32,
              ↑(FieldModel.modulus F_scalar - 1) * (2 / 2 ^ 256) * (2 / ↑(FieldModel.modulus F_scalar - 1))
              ∂𝒟[sampleList (Ans := Digest32) j.val] :=
            MeasureTheory.lintegral_mono_ae (evalDist.ae_of_forall_mem_support _ _
              MeasurableSet.of_discrete hpref_err)
        _ ≤ ↑(FieldModel.modulus F_scalar - 1) * (2 / 2 ^ 256) * (2 / ↑(FieldModel.modulus F_scalar - 1)) := by
            rw [MeasureTheory.lintegral_const]
            exact mul_le_of_le_one_right zero_le (evalDist_apply_univ_le_one _)
  refine ⟨?_, ?_⟩
  · rw [MeasureTheory.lintegral_finsetSum _ fun _ _ => Measurable.of_discrete]
    calc ∑ j : Fin Q,
          (∫⁻ tape : List Digest32,
            if rnifsCaseAPred (C := C) hTrOps ck shape wLen eLen prefix_ oaDet j.val tape = true then
              rnifsExtraCalls (evalDetSeededRerunSpec (fun _ d => d) progDet) rewinder
                (evalDetPure (fun _ d => d) default progDet tape)
            else 0 ∂𝒟[sampleList (Ans := Digest32) Q_full])
        ≤ ∑ j : Fin Q, ((2 : ℝ≥0∞) + 2 * (↑(j.val * (j.val - 1)) / (2 ^ 256 : ℝ≥0∞))) :=
          Finset.sum_le_sum fun j _ => (hslot j).1
      _ = 2 * (Q : ℝ≥0∞) + 2 * ((∑ j ∈ Finset.range Q, (j * (j - 1) : Nat) : ℝ≥0∞) / (2 ^ 256 : ℝ≥0∞)) := by
          rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
            nsmul_eq_mul, mul_comm (Q : ℝ≥0∞) 2, ← Finset.mul_sum]
          simp_rw [div_eq_mul_inv]
          rw [← Finset.sum_mul, Fin.sum_univ_eq_sum_range (fun n => ((n * (n - 1) : Nat) : ℝ≥0∞)) Q]
      _ ≤ 2 * (Q : ℝ≥0∞) + 2 * (Q : ℝ≥0∞) := by
          gcongr
          have hsum3 := three_mul_sum_mul_sub_one_le Q
          have hq2 : Q * Q ≤ 9 * 2 ^ 254 := by
            have : Q ≤ 3 * 2 ^ 127 - 1 := Nat.le_pred_of_lt hQlt_cut
            nlinarith
          have hnum : (∑ j ∈ Finset.range Q, j * (j - 1)) * 3 ≤ (Q * 2 ^ 256) * 3 := by
            calc (∑ j ∈ Finset.range Q, j * (j - 1)) * 3
                = 3 * ∑ j ∈ Finset.range Q, j * (j - 1) := Nat.mul_comm _ 3
              _ ≤ Q ^ 3 := hsum3
              _ = (Q * Q) * Q := by ring
              _ ≤ (9 * 2 ^ 254) * Q := Nat.mul_le_mul_right Q hq2
              _ ≤ (3 * 2 ^ 256) * Q := by
                  refine Nat.mul_le_mul_right Q ?_
                  norm_num
              _ = (Q * 2 ^ 256) * 3 := by ring
          have hnat : ∑ j ∈ Finset.range Q, j * (j - 1) ≤ Q * 2 ^ 256 :=
            Nat.le_of_mul_le_mul_right hnum (by decide)
          rw [ENNReal.div_le_iff (by norm_num) (by norm_num)]
          exact_mod_cast hnat
      _ = 4 * (Q : ℝ≥0∞) := by ring
  · rw [MeasureTheory.lintegral_finsetSum _ fun _ _ => Measurable.of_discrete]
    calc ∑ j : Fin Q,
          (∫⁻ tape : List Digest32,
            if (rnifsCaseAPred (C := C) hTrOps ck shape wLen eLen prefix_ oaDet j.val tape &&
                !(detTrackedEval 1024 hTrOps.modLimbs ["rnifs_rho"] tape progDet {}).2.forbHit) = true then
              Pr{let r ← runTape0 tape}[(r.1.1.isSome && !okPred r.1) = true]
            else 0 ∂𝒟[sampleList (Ans := Digest32) Q_full])
        ≤ ∑ _j : Fin Q,
            ↑(FieldModel.modulus F_scalar - 1) * (2 / 2 ^ 256) * (2 / ↑(FieldModel.modulus F_scalar - 1)) :=
          Finset.sum_le_sum fun j _ => (hslot j).2
      _ ≤ ∑ _j : Fin Q, (2 / ↑(FieldModel.modulus F_scalar - 1) : ℝ≥0∞) :=
          Finset.sum_le_sum fun _ _ => mul_le_of_le_one_left zero_le hpAcc_le
      _ = (Q : ℝ≥0∞) * (2 / ↑(FieldModel.modulus F_scalar - 1)) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]

private lemma cacheTapeInv_append (pref suff : List Digest32) (st : ROTrackState)
    (hc : CacheTapeInv pref st) (hle : st.realized.size ≤ pref.length) :
    CacheTapeInv (pref ++ suff) st where
  none_iff := hc.none_iff
  births_ok q b hb := by
    obtain ⟨hlt, hca, hre⟩ := hc.births_ok q b hb
    have hget : (pref ++ suff).getD b default = pref.getD b default := by
      simp [List.getD_eq_getElem?_getD, List.getElem?_append_left (lt_of_lt_of_le hlt hle)]
    rw [hget]
    exact ⟨hlt, hca, hre⟩

private lemma detTrackedEval_births_ge_of_none (B : Nat) (modLimbs : Limbs4)
    (firstLabels : List String) (tape : List Digest32) {α : Type}
    (oa : OracleComp Sha256ROSpec α) (q : ByteArray) (b : Nat) :
    ∀ (st : ROTrackState),
      st.cache.toFn q = none → CacheTapeInv tape st →
      (detTrackedEval B modLimbs firstLabels tape oa st).2.births q = some b →
      st.realized.size ≤ b := by
  induction oa using OracleComp.inductionOn with
  | pure x =>
      intro st hnone hc hb
      rw [detTrackedEval_pure] at hb
      have hn : st.births q = none := (hc.none_iff q).mp hnone
      rw [hn] at hb; cases hb
  | query_bind q' k ih =>
      intro st hnone hc hb
      rw [detTrackedEval_query_bind] at hb
      cases hq' : st.cache.toFn q' with
      | some v =>
          have hq'' : st.cache q' = some v := hq'
          simp only [hq''] at hb
          exact ih v st hnone hc hb
      | none =>
          have hq'' : st.cache q' = none := hq'
          simp only [hq''] at hb
          let d := tape.getD st.realized.size default
          let st1 := roTrackStep B modLimbs firstLabels q' d st
          have hc1 : CacheTapeInv tape st1 := cacheTapeInv_step B modLimbs firstLabels tape q' st hq'' hc
          by_cases heq : q' = q
          · subst heq
            have hbq : st1.births q' = some st.realized.size := by
              simp [st1, roTrackStep_births]
            have hcq : st1.cache q' = some d := by
              rw [roTrackStep_cache]
              dsimp [OracleSpec.QueryCache.cacheQuery]
              simp
            have hpres := (detTrackedEval_cache_births_preserved B modLimbs firstLabels tape
              (k d) st1 q' (by simp [hcq])).2
            rw [hpres, hbq] at hb
            exact (Option.some.inj hb).le
          · have hnone1 : st1.cache.toFn q = none := by
              rw [roTrackStep_cache]
              dsimp [OracleSpec.QueryCache.cacheQuery]
              simp only [Function.update, Ne.symm heq]
              exact hnone
            have hle : st.realized.size ≤ st1.realized.size := by
              rw [roTrackStep_realized, Array.size_push]; omega
            exact hle.trans (ih d st1 hnone1 hc1 hb)

private def firstUncachedAcceptedSlot (modLimbs : Limbs4) (seed0 : Digest32)
    (st : ROTrackState) (ctr : Nat) : Nat → List Digest32 → Option Nat
  | 0, _ => none
  | m + 1, suff =>
      let q_t := encodeExpandQueryBytes transcriptExpandDomainTag seed0 (UInt64.ofNat ctr)
      match st.cache.toFn q_t with
      | some d =>
          if digestAccepted modLimbs true d then none
          else firstUncachedAcceptedSlot modLimbs seed0 st (ctr + 1) m suff
      | none =>
          match suff with
          | [] => none
          | d :: rest =>
              if digestAccepted modLimbs true d then some st.realized.size
              else firstUncachedAcceptedSlot modLimbs seed0
                (roTrackStep 1024 modLimbs ["rnifs_rho"] q_t d st) (ctr + 1) m rest

private lemma romSampleFromBase_firstUncached_eq_of_birth_ge
    {F : Type} (modLimbs : Limbs4) (ofCanonical : Limbs4 → F) (fallback : F)
    (seed0 : Digest32) :
    ∀ (m ctr : Nat) (pref suff : List Digest32) (st : ROTrackState) (t b_e : Nat),
      CacheTapeInv (pref ++ suff) st →
      st.realized.size = pref.length →
      ctr + m ≤ transcriptSqueezeMaxAttempts →
      t < m →
      (detTrackedEval 1024 modLimbs ["rnifs_rho"] (pref ++ suff)
        (romSampleFromBase modLimbs ofCanonical fallback true
          transcriptExpandDomainTag seed0 (UInt64.ofNat ctr) m) st).2.births
        (encodeExpandQueryBytes transcriptExpandDomainTag seed0 (UInt64.ofNat (ctr + t))) = some b_e →
      st.realized.size ≤ b_e →
      b_e < (pref ++ suff).length →
      digestAccepted modLimbs true ((pref ++ suff).getD b_e default) = true →
      firstUncachedAcceptedSlot modLimbs seed0 st ctr m suff = some b_e
  | 0, _, _, _, _, _, _, _, _, _, ht, _, _, _, _ => by cases ht
  | m + 1, ctr, pref, suff, st, t, b_e, hc, hreal, hctr, ht, hb, hge, hlt, hacc => by
      have hmax : transcriptSqueezeMaxAttempts = 1024 := rfl
      let q0 := encodeExpandQueryBytes transcriptExpandDomainTag seed0 (UInt64.ofNat ctr)
      have hsucc_u64 : UInt64.ofNat ctr + 1 = UInt64.ofNat (ctr + 1) := by
        apply UInt64.toNat_inj.mp
        rw [UInt64.toNat_add, UInt64.toNat_one, UInt64.toNat_ofNat', UInt64.toNat_ofNat']
        have hc1 : ctr % 2 ^ 64 = ctr := Nat.mod_eq_of_lt (by omega)
        have hc2 : (ctr + 1) % 2 ^ 64 = ctr + 1 := Nat.mod_eq_of_lt (by omega)
        rw [hc1, hc2]
      have hqt_ne_q0 : ∀ {k : Nat}, 0 < k → ctr + k < transcriptSqueezeMaxAttempts →
          encodeExpandQueryBytes transcriptExpandDomainTag seed0 (UInt64.ofNat (ctr + k)) ≠ q0 := by
        intro k hk hlt_k heq
        have hu := (encodeExpandQueryBytes_inj transcriptExpandDomainTag heq).2
        have h1 : (UInt64.ofNat (ctr + k)).toNat = ctr + k := by
          rw [UInt64.toNat_ofNat']
          exact Nat.mod_eq_of_lt (by omega)
        have h2 : (UInt64.ofNat ctr).toNat = ctr := by
          rw [UInt64.toNat_ofNat']
          exact Nat.mod_eq_of_lt (by omega)
        have := congrArg UInt64.toNat hu
        rw [h1, h2] at this
        omega
      dsimp only [romSampleFromBase] at hb
      rw [detTrackedEval_query_bind] at hb
      dsimp only [firstUncachedAcceptedSlot]
      cases hq : st.cache.toFn q0 with
      | some d0 =>
          have hq' : st.cache q0 = some d0 := hq
          have hq_raw : st.cache.toFn (encodeExpandQueryBytes transcriptExpandDomainTag seed0 (UInt64.ofNat ctr)) =
              some d0 := hq
          rw [hq_raw] at hb; dsimp only at hb
          by_cases hacc0 : digestAccepted modLimbs true d0 = true
          · have hacc_if : (Limbs4.lt (bytesTo255BitLimbs4 d0.toByteArray) modLimbs &&
                (!true || !limbs4IsZero (bytesTo255BitLimbs4 d0.toByteArray))) = true := hacc0
            simp only [hacc_if, ↓reduceIte, detTrackedEval_pure] at hb
            have hlt_b := (hc.births_ok _ b_e hb).1
            omega
          · have hacc_if : (Limbs4.lt (bytesTo255BitLimbs4 d0.toByteArray) modLimbs &&
                (!true || !limbs4IsZero (bytesTo255BitLimbs4 d0.toByteArray))) = false :=
              Bool.eq_false_iff.mpr hacc0
            simp only [hacc_if, Bool.false_eq_true, ↓reduceIte, hsucc_u64] at hb
            have hne0 : t ≠ 0 := by
              intro ht0; subst ht0
              have hb0_ne : st.births q0 ≠ none := by
                intro hn; rw [← hc.none_iff q0] at hn; simp [hn] at hq'
              obtain ⟨b0, hb0⟩ := Option.ne_none_iff_exists'.mp hb0_ne
              have hlt0 := (hc.births_ok q0 b0 hb0).1
              have hpres := (detTrackedEval_cache_births_preserved 1024 modLimbs ["rnifs_rho"] (pref ++ suff)
                (romSampleFromBase modLimbs ofCanonical fallback true transcriptExpandDomainTag
                  seed0 (UInt64.ofNat (ctr + 1)) m) st q0 (by simp [hq'])).2
              rw [Nat.add_zero] at hb
              change (detTrackedEval 1024 modLimbs ["rnifs_rho"] (pref ++ suff)
                (romSampleFromBase modLimbs ofCanonical fallback true transcriptExpandDomainTag
                  seed0 (UInt64.ofNat (ctr + 1)) m) st).2.births q0 = some b_e at hb
              rw [hpres, hb0] at hb
              rcases Option.some.inj hb with rfl
              omega
            obtain ⟨t', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hne0
            have hsum_eq : ctr + (t' + 1) = (ctr + 1) + t' := by omega
            rw [hsum_eq] at hb
            simp only [hacc0, Bool.false_eq_true, ↓reduceIte]
            exact romSampleFromBase_firstUncached_eq_of_birth_ge modLimbs ofCanonical fallback seed0
              m (ctr + 1) pref suff st t' b_e hc hreal (by omega) (by omega) hb hge hlt hacc
      | none =>
          have hq' : st.cache q0 = none := hq
          have hq_raw : st.cache.toFn (encodeExpandQueryBytes transcriptExpandDomainTag seed0 (UInt64.ofNat ctr)) =
              none := hq
          rw [hq_raw] at hb; dsimp only at hb
          rcases suff with _ | ⟨d, rest⟩
          · simp only [List.append_nil] at hlt
            omega
          · have hget_r : (pref ++ d :: rest).getD st.realized.size default = d := by
              rw [hreal]
              simp [List.getD_eq_getElem?_getD]
            rw [hget_r] at hb
            let st1 := roTrackStep 1024 modLimbs ["rnifs_rho"] q0 d st
            have hreal1 : st1.realized.size = pref.length + 1 := by
              rw [roTrackStep_realized, Array.size_push, hreal]
            have hc1 : CacheTapeInv (pref ++ d :: rest) st1 := by
              have htmp := cacheTapeInv_step 1024 modLimbs ["rnifs_rho"] (pref ++ d :: rest) q0 st hq' hc
              rw [hget_r] at htmp
              exact htmp
            by_cases hacc0 : digestAccepted modLimbs true d = true
            · have hacc_if : (Limbs4.lt (bytesTo255BitLimbs4 d.toByteArray) modLimbs &&
                  (!true || !limbs4IsZero (bytesTo255BitLimbs4 d.toByteArray))) = true := hacc0
              simp only [hacc_if, ↓reduceIte, detTrackedEval_pure] at hb
              by_cases ht0 : t = 0
              · subst ht0
                have hbq0 : st1.births q0 = some st.realized.size := by
                  simp [st1, roTrackStep_births]
                rw [Nat.add_zero] at hb
                change st1.births q0 = some b_e at hb
                rw [hbq0] at hb
                simp only [hacc0, ↓reduceIte, Option.some.injEq] at hb ⊢
                exact hb
              · have hne : encodeExpandQueryBytes transcriptExpandDomainTag seed0 (UInt64.ofNat (ctr + t)) ≠ q0 :=
                  hqt_ne_q0 (Nat.pos_of_ne_zero ht0) (by omega)
                have hst1_b : st1.births (encodeExpandQueryBytes transcriptExpandDomainTag seed0
                    (UInt64.ofNat (ctr + t))) =
                    st.births (encodeExpandQueryBytes transcriptExpandDomainTag seed0 (UInt64.ofNat (ctr + t))) := by
                  rw [roTrackStep_births, Function.update_of_ne hne]
                change st1.births _ = some b_e at hb
                rw [hst1_b] at hb
                have hlt_b := (hc.births_ok _ b_e hb).1
                omega
            · have hacc_if : (Limbs4.lt (bytesTo255BitLimbs4 d.toByteArray) modLimbs &&
                  (!true || !limbs4IsZero (bytesTo255BitLimbs4 d.toByteArray))) = false :=
                Bool.eq_false_iff.mpr hacc0
              simp only [hacc_if, Bool.false_eq_true, ↓reduceIte, hsucc_u64] at hb
              have hne0 : t ≠ 0 := by
                intro ht0; subst ht0
                have hbq0 : st1.births q0 = some st.realized.size := by
                  simp [st1, roTrackStep_births]
                have hcq0 : st1.cache q0 = some d := by
                  rw [roTrackStep_cache]; dsimp [OracleSpec.QueryCache.cacheQuery]; simp
                have hpres := (detTrackedEval_cache_births_preserved 1024 modLimbs ["rnifs_rho"] (pref ++ d :: rest)
                  (romSampleFromBase modLimbs ofCanonical fallback true transcriptExpandDomainTag
                    seed0 (UInt64.ofNat (ctr + 1)) m) st1 q0 (by simp [hcq0])).2
                rw [Nat.add_zero] at hb
                change (detTrackedEval 1024 modLimbs ["rnifs_rho"] (pref ++ d :: rest)
                  (romSampleFromBase modLimbs ofCanonical fallback true transcriptExpandDomainTag
                    seed0 (UInt64.ofNat (ctr + 1)) m) st1).2.births q0 = some b_e at hb
                rw [hpres, hbq0] at hb
                rcases Option.some.inj hb with rfl
                rw [hget_r] at hacc
                exact hacc0 hacc
              obtain ⟨t', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hne0
              have hne : encodeExpandQueryBytes transcriptExpandDomainTag seed0
                  (UInt64.ofNat (ctr + (t' + 1))) ≠ q0 :=
                hqt_ne_q0 (Nat.succ_pos t') (by omega)
              have hnone1 : st1.cache.toFn (encodeExpandQueryBytes transcriptExpandDomainTag seed0
                  (UInt64.ofNat (ctr + (t' + 1)))) = none := by
                rw [roTrackStep_cache]
                dsimp [OracleSpec.QueryCache.cacheQuery]
                simp only [Function.update, hne]
                by_contra hsome
                obtain ⟨dv, hdv⟩ := Option.ne_none_iff_exists'.mp hsome
                have hbn : st.births (encodeExpandQueryBytes transcriptExpandDomainTag seed0
                    (UInt64.ofNat (ctr + (t' + 1)))) ≠ none := by
                  intro hn; rw [← hc.none_iff _] at hn; simp [hn] at hdv
                obtain ⟨b_old, hbold⟩ := Option.ne_none_iff_exists'.mp hbn
                have hlt_old := (hc.births_ok _ b_old hbold).1
                have hbold1 : st1.births (encodeExpandQueryBytes transcriptExpandDomainTag seed0
                    (UInt64.ofNat (ctr + (t' + 1)))) = some b_old := by
                  rw [roTrackStep_births, Function.update_of_ne hne, hbold]
                have hcold1 : st1.cache (encodeExpandQueryBytes transcriptExpandDomainTag seed0
                    (UInt64.ofNat (ctr + (t' + 1)))) = some dv := by
                  rw [roTrackStep_cache]; dsimp [OracleSpec.QueryCache.cacheQuery]
                  simp only [Function.update, hne]; exact hdv
                have hpres := (detTrackedEval_cache_births_preserved 1024 modLimbs ["rnifs_rho"] (pref ++ d :: rest)
                  (romSampleFromBase modLimbs ofCanonical fallback true transcriptExpandDomainTag
                    seed0 (UInt64.ofNat (ctr + 1)) m) st1
                  (encodeExpandQueryBytes transcriptExpandDomainTag seed0 (UInt64.ofNat (ctr + (t' + 1))))
                  (by simp [hcold1])).2
                change (detTrackedEval 1024 modLimbs ["rnifs_rho"] (pref ++ d :: rest)
                  (romSampleFromBase modLimbs ofCanonical fallback true transcriptExpandDomainTag
                    seed0 (UInt64.ofNat (ctr + 1)) m) st1).2.births _ = some b_e at hb
                rw [hpres, hbold1] at hb
                rcases Option.some.inj hb with rfl
                omega
              have hge1 : st1.realized.size ≤ b_e := by
                have hb' : (detTrackedEval 1024 modLimbs ["rnifs_rho"] (pref ++ d :: rest)
                    (romSampleFromBase modLimbs ofCanonical fallback true transcriptExpandDomainTag
                      seed0 (UInt64.ofNat (ctr + 1)) m) st1).2.births
                    (encodeExpandQueryBytes transcriptExpandDomainTag seed0 (UInt64.ofNat (ctr + (t' + 1)))) = some b_e := hb
                exact detTrackedEval_births_ge_of_none 1024 modLimbs ["rnifs_rho"] (pref ++ d :: rest) _ _ b_e st1
                  hnone1 hc1 hb'
              have hsum_eq : ctr + (t' + 1) = (ctr + 1) + t' := by omega
              change (detTrackedEval 1024 modLimbs ["rnifs_rho"] (pref ++ d :: rest)
                  (romSampleFromBase modLimbs ofCanonical fallback true transcriptExpandDomainTag
                    seed0 (UInt64.ofNat (ctr + 1)) m) st1).2.births
                  (encodeExpandQueryBytes transcriptExpandDomainTag seed0 (UInt64.ofNat (ctr + (t' + 1)))) = some b_e at hb
              rw [hsum_eq] at hb
              have hrec : (pref ++ [d]) ++ rest = pref ++ d :: rest := List.append_assoc pref [d] rest
              rw [← hrec] at hc1 hb hlt hacc
              simp only [hacc0, Bool.false_eq_true, ↓reduceIte]
              exact romSampleFromBase_firstUncached_eq_of_birth_ge modLimbs ofCanonical fallback seed0
                m (ctr + 1) (pref ++ [d]) rest st1 t' b_e hc1
                (by rw [hreal1, List.length_append, List.length_singleton]) (by omega) (by omega) hb hge1 hlt hacc

private lemma prEvent_digestAccepted_false_eq (modLimbs : Limbs4) (nMod : Nat)
    (hMod : modLimbs.toNat = nMod) (hBound : nMod < 2 ^ 255) (nonZero : Bool) :
    Pr{let d ← ($ᵗ Digest32 : ProbComp Digest32)}[digestAccepted modLimbs nonZero d = false] =
      1 - ((if nonZero then nMod - 1 else nMod : Nat) : ℝ≥0∞) * (2 / (2 ^ 256 : ℝ≥0∞)) := by
  let : MeasurableSpace Digest32 := ⊤
  let : DiscreteMeasurableSpace Digest32 := ⟨fun _ => trivial⟩
  rw [prEvent_eq_evalDist_of_discrete]
  have hcomp : {d : Digest32 | digestAccepted modLimbs nonZero d = false} =
      ({d : Digest32 | digestAccepted modLimbs nonZero d = true})ᶜ := by
    ext d; simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, Bool.not_eq_true]
  rw [hcomp, MeasureTheory.measure_compl MeasurableSet.of_discrete (MeasureTheory.measure_ne_top _ _),
    evalDist_apply_univ_eq_one, ← prEvent_eq_evalDist_of_discrete,
    SampleableType.prEvent_uniformSample, digest32_card, card_digestAccepted_eq modLimbs nMod hMod hBound nonZero,
    Nat.cast_mul, Nat.cast_ofNat, mul_comm (2 : ℝ≥0∞), mul_div_assoc, Nat.cast_pow, Nat.cast_ofNat]

private lemma rnifs_firstUncached_ind {F_scalar Comm Jac CK StdInst RelInst G : Type}
    [FieldModel F_scalar] [TranscriptField F_scalar] [AddCommGroup G]
    [C : LawfulCommitmentCurve F_scalar Comm Jac CK StdInst RelInst G]
    {trOps : ROTranscriptOps F_scalar Comm}
    (hTrOps : LawfulROTranscriptOps F_scalar Comm (C.ipaOps).affineIsOnCurve trOps)
    (ck : CK) (hKey : LawfulCommitmentKey (C := C) ck) (shape : R1CSShape F_scalar)
    (wLen eLen Q Q_full : Nat) (hQlt_cut : Q < 3 * 2 ^ 127)
    (hlen : max wLen eLen ≤ (C.ckGens ck).size) (prefix_ : String)
    (instMod : Module F_scalar G) (hMod_inst : instMod = FieldModel.moduleOfOrderDvd hKey.order_dvd)
    (hMod : hTrOps.modLimbs.toNat = FieldModel.modulus F_scalar)
    (hBound : FieldModel.modulus F_scalar < 2 ^ 255) (hPos : 1 < FieldModel.modulus F_scalar)
    (oaDet : OracleComp Sha256ROSpec
      (ROTranscript × RelInst × RelaxedNIFSProof RelInst Comm × RelaxedR1CSWitness F_scalar))
    (hQprog : (rnifsProgDet (C := C) ck shape wLen eLen prefix_ trOps oaDet).IsTotalQueryBound Q_full)
    (b_r0 : Nat) (seed0 : Digest32) (Event : List Digest32 → Bool) :
    let progDet := rnifsProgDet (C := C) ck shape wLen eLen prefix_ trOps oaDet
    let rewinder := rnifsRewinder (F_scalar := F_scalar) hTrOps.modLimbs (FieldModel.modulus F_scalar) hPos wLen eLen Q
    let okPred := rnifsOkPred (C := C) ck shape wLen eLen hlen instMod
    let runTape0 := fun tape0 => nifsFromDetView (evalDetSeededRerunSpec (fun _ d => d) progDet) rewinder
      (evalDetPure (fun _ d => d) default progDet tape0)
    let : MeasurableSpace (List Digest32) := ⊤
    ∀ (m ctr : Nat) (pref : List Digest32) (st : ROTrackState),
      ctr + m ≤ transcriptSqueezeMaxAttempts →
      st.realized.size = pref.length →
      b_r0 < pref.length →
      (∀ suff, CacheTapeInv (pref ++ suff) st) →
      (∀ suff ∈ support (sampleList (Ans := Digest32) (Q_full - pref.length)),
        Event (pref ++ suff) = true →
        ∃ full0 r0 wOut0 slots0 tail0 b_e,
          (evalDetPure (fun (_ : Sha256ROSpec.Domain) (d : Digest32) => d) default
            progDet (pref ++ suff)).1 =
            some (full0, (r0, wOut0), slots0) ∧
          scanSqueeze hTrOps.modLimbs true (pref ++ suff) slots0 = some (b_r0, b_e, tail0) ∧
          b_r0 < b_e ∧
          b_e < (evalDetPure (fun (_ : Sha256ROSpec.Domain) (d : Digest32) => d) default
            progDet (pref ++ suff)).2.length ∧
          firstUncachedAcceptedSlot hTrOps.modLimbs seed0 st ctr m suff = some b_e ∧
          digestAccepted hTrOps.modLimbs true ((pref ++ suff).getD b_e default) = true) →
      (∫⁻ suff : List Digest32,
        if Event (pref ++ suff) = true then
          rnifsExtraCalls (evalDetSeededRerunSpec (fun _ d => d) progDet) rewinder
            (evalDetPure (fun _ d => d) default progDet (pref ++ suff))
        else 0 ∂𝒟[sampleList (Ans := Digest32) (Q_full - pref.length)]) ≤ 2 ∧
      (∫⁻ suff : List Digest32,
        if (Event (pref ++ suff) &&
            !(detTrackedEval 1024 hTrOps.modLimbs ["rnifs_rho"] (pref ++ suff) progDet {}).2.forbHit) = true then
          Pr{let r ← runTape0 (pref ++ suff)}[(r.1.1.isSome && !okPred r.1) = true]
        else 0 ∂𝒟[sampleList (Ans := Digest32) (Q_full - pref.length)]) ≤
        2 / ↑(FieldModel.modulus F_scalar - 1) := by
  let : MeasurableSpace Digest32 := ⊤
  let : DiscreteMeasurableSpace Digest32 := ⟨fun _ => trivial⟩
  let : MeasurableSpace (List Digest32) := ⊤
  let : DiscreteMeasurableSpace (List Digest32) := ⟨fun _ => trivial⟩
  intro progDet rewinder okPred runTape0 _ m
  induction m with
  | zero =>
      intro ctr pref st _ _ _ _ hMatch
      have hnone : ∀ suff ∈ support (sampleList (Ans := Digest32) (Q_full - pref.length)),
          Event (pref ++ suff) = false := by
        intro suff hsuff
        cases hev : Event (pref ++ suff)
        · rfl
        · obtain ⟨_, _, _, _, _, _, _, _, _, _, hfu, _⟩ := hMatch suff hsuff hev
          simp [firstUncachedAcceptedSlot] at hfu
      refine ⟨?_, ?_⟩
      · have hz : (∫⁻ suff : List Digest32,
            if Event (pref ++ suff) = true then
              rnifsExtraCalls (evalDetSeededRerunSpec (fun _ d => d) progDet) rewinder
                (evalDetPure (fun _ d => d) default progDet (pref ++ suff))
            else 0 ∂𝒟[sampleList (Ans := Digest32) (Q_full - pref.length)]) = 0 := by
          rw [MeasureTheory.lintegral_eq_zero_iff' Measurable.of_discrete.aemeasurable]
          exact evalDist.ae_of_forall_mem_support _ _ MeasurableSet.of_discrete fun suff hsuff => by
            simp [hnone suff hsuff]
        rw [hz]; exact zero_le
      · have hz : (∫⁻ suff : List Digest32,
            if (Event (pref ++ suff) &&
                !(detTrackedEval 1024 hTrOps.modLimbs ["rnifs_rho"] (pref ++ suff) progDet {}).2.forbHit) = true then
              Pr{let r ← runTape0 (pref ++ suff)}[(r.1.1.isSome && !okPred r.1) = true]
            else 0 ∂𝒟[sampleList (Ans := Digest32) (Q_full - pref.length)]) = 0 := by
          rw [MeasureTheory.lintegral_eq_zero_iff' Measurable.of_discrete.aemeasurable]
          exact evalDist.ae_of_forall_mem_support _ _ MeasurableSet.of_discrete fun suff hsuff => by
            simp [hnone suff hsuff]
        rw [hz]; exact zero_le
  | succ m ih =>
      intro ctr pref st hctr hreal hb_r0 hc hMatch
      let q_t := encodeExpandQueryBytes transcriptExpandDomainTag seed0 (UInt64.ofNat ctr)
      cases hq : st.cache.toFn q_t with
      | some d =>
          by_cases hacc : digestAccepted hTrOps.modLimbs true d = true
          · have hnone : ∀ suff ∈ support (sampleList (Ans := Digest32) (Q_full - pref.length)),
                Event (pref ++ suff) = false := by
              intro suff hsuff
              cases hev : Event (pref ++ suff)
              · rfl
              · obtain ⟨_, _, _, _, _, _, _, _, _, _, hfu, _⟩ := hMatch suff hsuff hev
                simp [firstUncachedAcceptedSlot, q_t, hq, hacc] at hfu
            refine ⟨?_, ?_⟩
            · have hz : (∫⁻ suff : List Digest32,
                  if Event (pref ++ suff) = true then
                    rnifsExtraCalls (evalDetSeededRerunSpec (fun _ d => d) progDet) rewinder
                      (evalDetPure (fun _ d => d) default progDet (pref ++ suff))
                  else 0 ∂𝒟[sampleList (Ans := Digest32) (Q_full - pref.length)]) = 0 := by
                rw [MeasureTheory.lintegral_eq_zero_iff' Measurable.of_discrete.aemeasurable]
                exact evalDist.ae_of_forall_mem_support _ _ MeasurableSet.of_discrete fun suff hsuff => by
                  simp [hnone suff hsuff]
              rw [hz]; exact zero_le
            · have hz : (∫⁻ suff : List Digest32,
                  if (Event (pref ++ suff) &&
                      !(detTrackedEval 1024 hTrOps.modLimbs ["rnifs_rho"] (pref ++ suff) progDet {}).2.forbHit) = true then
                    Pr{let r ← runTape0 (pref ++ suff)}[(r.1.1.isSome && !okPred r.1) = true]
                  else 0 ∂𝒟[sampleList (Ans := Digest32) (Q_full - pref.length)]) = 0 := by
                rw [MeasureTheory.lintegral_eq_zero_iff' Measurable.of_discrete.aemeasurable]
                exact evalDist.ae_of_forall_mem_support _ _ MeasurableSet.of_discrete fun suff hsuff => by
                  simp [hnone suff hsuff]
              rw [hz]; exact zero_le
          · have hMatch' : ∀ suff ∈ support (sampleList (Ans := Digest32) (Q_full - pref.length)),
                Event (pref ++ suff) = true →
                ∃ full0 r0 wOut0 slots0 tail0 b_e,
                  (evalDetPure (fun (_ : Sha256ROSpec.Domain) (d : Digest32) => d) default
                    progDet (pref ++ suff)).1 =
                    some (full0, (r0, wOut0), slots0) ∧
                  scanSqueeze hTrOps.modLimbs true (pref ++ suff) slots0 = some (b_r0, b_e, tail0) ∧
                  b_r0 < b_e ∧
                  b_e < (evalDetPure (fun (_ : Sha256ROSpec.Domain) (d : Digest32) => d) default
                    progDet (pref ++ suff)).2.length ∧
                  firstUncachedAcceptedSlot hTrOps.modLimbs seed0 st (ctr + 1) m suff = some b_e ∧
                  digestAccepted hTrOps.modLimbs true ((pref ++ suff).getD b_e default) = true := by
              intro suff hsuff hev
              obtain ⟨full0, r0, wOut0, slots0, tail0, b_e, h1, h2, h3, h4, hfu, h6⟩ :=
                hMatch suff hsuff hev
              simp only [firstUncachedAcceptedSlot, q_t, hq, hacc, Bool.false_eq_true, ↓reduceIte] at hfu
              exact ⟨full0, r0, wOut0, slots0, tail0, b_e, h1, h2, h3, h4, hfu, h6⟩
            exact ih (ctr + 1) pref st (by omega) hreal hb_r0 hc hMatch'
      | none =>
          by_cases hrem : pref.length < Q_full
          · let j := pref.length
            have hj_eq : j = pref.length := rfl
            have hrem_eq : Q_full - pref.length = (Q_full - 1 - pref.length) + 1 := by omega
            have hsmp : sampleList (Ans := Digest32) (Q_full - pref.length) =
                (do let a0 ← ($ᵗ Digest32 : ProbComp Digest32)
                    let rest ← sampleList (Ans := Digest32) (Q_full - 1 - pref.length)
                    pure (a0 :: rest)) := by
              rw [hrem_eq]; rfl
            have hpAcc_le : ↑(FieldModel.modulus F_scalar - 1) * (2 / (2 ^ 256 : ℝ≥0∞)) ≤ 1 := by
              have h2 : (FieldModel.modulus F_scalar - 1) * 2 ≤ 2 ^ 255 * 2 :=
                Nat.mul_le_mul_right 2 (by omega)
              have hmul : (FieldModel.modulus F_scalar - 1) * 2 ≤ 2 ^ 256 :=
                h2.trans (by norm_num)
              rw [← mul_div_assoc, ENNReal.div_le_iff (by norm_num) (by norm_num), one_mul]
              exact_mod_cast hmul
            let EvHere := fun tape : List Digest32 =>
              Event tape && digestAccepted hTrOps.modLimbs true (tape.getD j default)
            have hEvHere : ∀ (a0 : Digest32) (rest0 : List Digest32),
                rest0 ∈ support (sampleList (Ans := Digest32) (Q_full - 1 - j)) →
                EvHere (pref ++ a0 :: rest0) = true →
                ∃ full0 r0 wOut0 slots0 tail0,
                  (evalDetPure (fun (_ : Sha256ROSpec.Domain) (d : Digest32) => d) default
                    progDet (pref ++ a0 :: rest0)).1 = some (full0, (r0, wOut0), slots0) ∧
                  scanSqueeze hTrOps.modLimbs true (pref ++ a0 :: rest0) slots0 = some (b_r0, j, tail0) ∧
                  j < (evalDetPure (fun (_ : Sha256ROSpec.Domain) (d : Digest32) => d) default
                    progDet (pref ++ a0 :: rest0)).2.length ∧
                  digestAccepted hTrOps.modLimbs true a0 = true := by
              intro a0 rest0 hrest0 hevh
              simp only [EvHere, Bool.and_eq_true] at hevh
              have hgetj : (pref ++ a0 :: rest0).getD j default = a0 := by
                simp only [j, List.getD_eq_getElem?_getD, List.getElem?_append_right (le_refl _),
                  Nat.sub_self, List.getElem?_cons_zero, Option.getD_some]
              rw [hgetj] at hevh
              have hm_mem : (a0 :: rest0) ∈ support (sampleList (Ans := Digest32) (Q_full - pref.length)) := by
                rw [hsmp]
                simp only [mem_support_bind_iff, support_pure, Set.mem_singleton_iff]
                exact ⟨a0, mem_support_uniformSample _, rest0, hrest0, rfl⟩
              obtain ⟨full0, r0, wOut0, slots0, tail0, b_e, h1, h2, _, h4, hfu, _⟩ :=
                hMatch (a0 :: rest0) hm_mem hevh.1
              simp only [firstUncachedAcceptedSlot, q_t, hq, hevh.2, ↓reduceIte, hreal] at hfu
              rcases Option.some.inj hfu with rfl
              exact ⟨full0, r0, wOut0, slots0, tail0, h1, h2, h4, hevh.2⟩
            have h1R := rnifs_oneRound_at_slot (C := C) hTrOps ck hKey shape wLen eLen Q Q_full hQlt_cut hlen
              prefix_ instMod hMod_inst hMod hBound hPos oaDet hQprog j hrem pref hj_eq.symm b_r0 hb_r0
              EvHere hEvHere
            have hFalse_bound : ∀ a0 : Digest32,
                digestAccepted hTrOps.modLimbs true a0 = false →
                (∫⁻ rest : List Digest32,
                  if Event (pref ++ a0 :: rest) = true then
                    rnifsExtraCalls (evalDetSeededRerunSpec (fun _ d => d) progDet) rewinder
                      (evalDetPure (fun _ d => d) default progDet (pref ++ a0 :: rest))
                  else 0 ∂𝒟[sampleList (Ans := Digest32) (Q_full - 1 - j)]) ≤ 2 ∧
                (∫⁻ rest : List Digest32,
                  if (Event (pref ++ a0 :: rest) &&
                      !(detTrackedEval 1024 hTrOps.modLimbs ["rnifs_rho"]
                        (pref ++ a0 :: rest) progDet {}).2.forbHit) = true then
                    Pr{let r ← runTape0 (pref ++ a0 :: rest)}[(r.1.1.isSome && !okPred r.1) = true]
                  else 0 ∂𝒟[sampleList (Ans := Digest32) (Q_full - 1 - j)]) ≤
                  2 / ↑(FieldModel.modulus F_scalar - 1) := by
              intro a0 hda0
              let pref' := pref ++ [a0]
              let st' := roTrackStep 1024 hTrOps.modLimbs ["rnifs_rho"] q_t a0 st
              have hlen_rem : Q_full - pref'.length = Q_full - 1 - j := by
                simp only [pref', List.length_append, List.length_cons, List.length_nil, j]; omega
              have hreal' : st'.realized.size = pref'.length := by
                rw [roTrackStep_realized, Array.size_push, hreal]
                simp [pref']
              have hc' : ∀ rest : List Digest32, CacheTapeInv (pref' ++ rest) st' := by
                intro rest
                have hget : (pref' ++ rest).getD st.realized.size default = a0 := by
                  rw [hreal]; simp [pref', List.getD_eq_getElem?_getD]
                have hca := hc (a0 :: rest)
                have happ : pref ++ a0 :: rest = pref' ++ rest := by simp [pref']
                rw [happ] at hca
                have hst := cacheTapeInv_step 1024 hTrOps.modLimbs ["rnifs_rho"] (pref' ++ rest) q_t st hq hca
                rw [hget] at hst
                exact hst
              have hMatch' : ∀ rest ∈ support (sampleList (Ans := Digest32) (Q_full - pref'.length)),
                  Event (pref' ++ rest) = true →
                  ∃ full0 r0 wOut0 slots0 tail0 b_e,
                    (evalDetPure (fun (_ : Sha256ROSpec.Domain) (d : Digest32) => d) default
                      progDet (pref' ++ rest)).1 =
                      some (full0, (r0, wOut0), slots0) ∧
                    scanSqueeze hTrOps.modLimbs true (pref' ++ rest) slots0 = some (b_r0, b_e, tail0) ∧
                    b_r0 < b_e ∧
                    b_e < (evalDetPure (fun (_ : Sha256ROSpec.Domain) (d : Digest32) => d) default
                      progDet (pref' ++ rest)).2.length ∧
                    firstUncachedAcceptedSlot hTrOps.modLimbs seed0 st' (ctr + 1) m rest = some b_e ∧
                    digestAccepted hTrOps.modLimbs true ((pref' ++ rest).getD b_e default) = true := by
                intro rest hrest hev
                have hrest_j : rest ∈ support (sampleList (Ans := Digest32) (Q_full - 1 - j)) := by
                  rwa [← hlen_rem]
                have hm_mem : (a0 :: rest) ∈ support (sampleList (Ans := Digest32) (Q_full - pref.length)) := by
                  rw [hsmp]
                  simp only [mem_support_bind_iff, support_pure, Set.mem_singleton_iff]
                  exact ⟨a0, mem_support_uniformSample _, rest, hrest_j, rfl⟩
                have hhapp : pref' ++ rest = pref ++ a0 :: rest := by simp [pref']
                rw [hhapp] at hev ⊢
                obtain ⟨full0, r0, wOut0, slots0, tail0, b_e, h1, h2, h3, h4, hfu, h6⟩ :=
                  hMatch (a0 :: rest) hm_mem hev
                simp only [firstUncachedAcceptedSlot, q_t, hq, hda0, Bool.false_eq_true, ↓reduceIte] at hfu
                exact ⟨full0, r0, wOut0, slots0, tail0, b_e, h1, h2, h3, h4, hfu, h6⟩
              have hih := ih (ctr + 1) pref' st' (by omega) hreal'
                (by simp [pref']; omega) hc' hMatch'
              rw [hlen_rem] at hih
              simp only [pref', List.append_assoc, List.cons_append, List.nil_append] at hih
              exact hih
            have hf_false_eq :
                Pr{let a0 ← ($ᵗ Digest32 : ProbComp Digest32)}[digestAccepted hTrOps.modLimbs true a0 = false] =
                  1 - ↑(FieldModel.modulus F_scalar - 1) * (2 / (2 ^ 256 : ℝ≥0∞)) := by
              simpa only [↓reduceIte] using prEvent_digestAccepted_false_eq hTrOps.modLimbs
                (FieldModel.modulus F_scalar) hMod hBound true
            refine ⟨?_, ?_⟩
            · rw [hsmp, lintegral_evalDist_bind_of_discrete _ _ Measurable.of_discrete]
              have hrewrite :
                  (∫⁻ a0 : Digest32, ∫⁻ y : List Digest32,
                    if Event (pref ++ y) = true then
                      rnifsExtraCalls (evalDetSeededRerunSpec (fun _ d => d) progDet) rewinder
                        (evalDetPure (fun _ d => d) default progDet (pref ++ y))
                    else 0 ∂𝒟[do let rest ← sampleList (Ans := Digest32) (Q_full - 1 - j); pure (a0 :: rest)]
                    ∂𝒟[($ᵗ Digest32 : ProbComp Digest32)]) =
                  (∫⁻ a0 : Digest32,
                    if digestAccepted hTrOps.modLimbs true a0 = true then
                      ∫⁻ rest : List Digest32,
                        if EvHere (pref ++ a0 :: rest) = true then
                          rnifsExtraCalls (evalDetSeededRerunSpec (fun _ d => d) progDet) rewinder
                            (evalDetPure (fun _ d => d) default progDet (pref ++ a0 :: rest))
                        else 0 ∂𝒟[sampleList (Ans := Digest32) (Q_full - 1 - j)]
                    else 0 ∂𝒟[($ᵗ Digest32 : ProbComp Digest32)]) +
                  (∫⁻ a0 : Digest32,
                    if digestAccepted hTrOps.modLimbs true a0 = false then
                      ∫⁻ rest : List Digest32,
                        if Event (pref ++ a0 :: rest) = true then
                          rnifsExtraCalls (evalDetSeededRerunSpec (fun _ d => d) progDet) rewinder
                            (evalDetPure (fun _ d => d) default progDet (pref ++ a0 :: rest))
                        else 0 ∂𝒟[sampleList (Ans := Digest32) (Q_full - 1 - j)]
                    else 0 ∂𝒟[($ᵗ Digest32 : ProbComp Digest32)]) := by
                rw [← MeasureTheory.lintegral_add_left Measurable.of_discrete]
                refine MeasureTheory.lintegral_congr_ae (Filter.Eventually.of_forall fun a0 => ?_)
                dsimp only
                rw [lintegral_evalDist_bind_of_discrete _ _ Measurable.of_discrete]
                by_cases ha : digestAccepted hTrOps.modLimbs true a0 = true
                · have hget_eq : ∀ rest, EvHere (pref ++ a0 :: rest) = Event (pref ++ a0 :: rest) := fun rest => by
                    simp only [EvHere, j, List.getD_eq_getElem?_getD, List.getElem?_append_right (le_refl _),
                      Nat.sub_self, List.getElem?_cons_zero, Option.getD_some, ha, Bool.and_true]
                  simp only [evalDist_pure, MeasureTheory.lintegral_dirac, ha, Bool.true_eq_false,
                    ↓reduceIte, hget_eq, add_zero]
                · simp only [evalDist_pure, MeasureTheory.lintegral_dirac, ha, Bool.false_eq_true,
                    ↓reduceIte, zero_add]
              rw [hrewrite]
              have hpart1 :
                  (∫⁻ a0 : Digest32,
                    if digestAccepted hTrOps.modLimbs true a0 = true then
                      ∫⁻ rest : List Digest32,
                        if EvHere (pref ++ a0 :: rest) = true then
                          rnifsExtraCalls (evalDetSeededRerunSpec (fun _ d => d) progDet) rewinder
                            (evalDetPure (fun _ d => d) default progDet (pref ++ a0 :: rest))
                        else 0 ∂𝒟[sampleList (Ans := Digest32) (Q_full - 1 - j)]
                    else 0 ∂𝒟[($ᵗ Digest32 : ProbComp Digest32)]) ≤
                    2 * (↑(FieldModel.modulus F_scalar - 1) * (2 / (2 ^ 256 : ℝ≥0∞))) := by
                refine le_trans ?_ h1R.1
                refine MeasureTheory.lintegral_mono_ae (Filter.Eventually.of_forall fun a0 => ?_)
                by_cases ha : digestAccepted hTrOps.modLimbs true a0 = true
                · simp only [ha, ↓reduceIte]; exact le_rfl
                · simp only [ha, Bool.false_eq_true, ↓reduceIte, zero_le]
              have hpart2 :
                  (∫⁻ a0 : Digest32,
                    if digestAccepted hTrOps.modLimbs true a0 = false then
                      ∫⁻ rest : List Digest32,
                        if Event (pref ++ a0 :: rest) = true then
                          rnifsExtraCalls (evalDetSeededRerunSpec (fun _ d => d) progDet) rewinder
                            (evalDetPure (fun _ d => d) default progDet (pref ++ a0 :: rest))
                        else 0 ∂𝒟[sampleList (Ans := Digest32) (Q_full - 1 - j)]
                    else 0 ∂𝒟[($ᵗ Digest32 : ProbComp Digest32)]) ≤
                    2 * (1 - ↑(FieldModel.modulus F_scalar - 1) * (2 / (2 ^ 256 : ℝ≥0∞))) := by
                calc (∫⁻ a0 : Digest32,
                        if digestAccepted hTrOps.modLimbs true a0 = false then
                          ∫⁻ rest : List Digest32,
                            if Event (pref ++ a0 :: rest) = true then
                              rnifsExtraCalls (evalDetSeededRerunSpec (fun _ d => d) progDet) rewinder
                                (evalDetPure (fun _ d => d) default progDet (pref ++ a0 :: rest))
                            else 0 ∂𝒟[sampleList (Ans := Digest32) (Q_full - 1 - j)]
                        else 0 ∂𝒟[($ᵗ Digest32 : ProbComp Digest32)])
                    ≤ ∫⁻ a0 : Digest32,
                        (if digestAccepted hTrOps.modLimbs true a0 = false then (1 : ℝ≥0∞) else 0) * 2
                        ∂𝒟[($ᵗ Digest32 : ProbComp Digest32)] := by
                      refine MeasureTheory.lintegral_mono_ae (Filter.Eventually.of_forall fun a0 => ?_)
                      by_cases ha : digestAccepted hTrOps.modLimbs true a0 = false
                      · simp only [ha, ↓reduceIte, one_mul]
                        exact (hFalse_bound a0 ha).1
                      · simp [ha]
                  _ = Pr{let a0 ← ($ᵗ Digest32 : ProbComp Digest32)}[digestAccepted hTrOps.modLimbs true a0 = false] * 2 := by
                      rw [MeasureTheory.lintegral_mul_const _ Measurable.of_discrete, prEvent_eq_evalDist_of_discrete,
                        ← MeasureTheory.lintegral_indicator_one MeasurableSet.of_discrete]
                      refine congrArg (· * 2) (MeasureTheory.lintegral_congr fun a0 => ?_)
                      simp only [Set.indicator_apply, Pi.one_apply, Set.mem_ofPred_eq]
                  _ = 2 * (1 - ↑(FieldModel.modulus F_scalar - 1) * (2 / (2 ^ 256 : ℝ≥0∞))) := by
                      rw [hf_false_eq, mul_comm]
              calc _ ≤ 2 * (↑(FieldModel.modulus F_scalar - 1) * (2 / (2 ^ 256 : ℝ≥0∞))) +
                        2 * (1 - ↑(FieldModel.modulus F_scalar - 1) * (2 / (2 ^ 256 : ℝ≥0∞))) :=
                      add_le_add hpart1 hpart2
                _ = 2 * (↑(FieldModel.modulus F_scalar - 1) * (2 / (2 ^ 256 : ℝ≥0∞)) +
                        (1 - ↑(FieldModel.modulus F_scalar - 1) * (2 / (2 ^ 256 : ℝ≥0∞)))) :=
                      (mul_add _ _ _).symm
                _ = 2 := by rw [add_tsub_cancel_of_le hpAcc_le, mul_one]
            · rw [hsmp, lintegral_evalDist_bind_of_discrete _ _ Measurable.of_discrete]
              have hrewrite :
                  (∫⁻ a0 : Digest32, ∫⁻ y : List Digest32,
                    if (Event (pref ++ y) &&
                        !(detTrackedEval 1024 hTrOps.modLimbs ["rnifs_rho"] (pref ++ y) progDet {}).2.forbHit) = true then
                      Pr{let r ← runTape0 (pref ++ y)}[(r.1.1.isSome && !okPred r.1) = true]
                    else 0 ∂𝒟[do let rest ← sampleList (Ans := Digest32) (Q_full - 1 - j); pure (a0 :: rest)]
                    ∂𝒟[($ᵗ Digest32 : ProbComp Digest32)]) =
                  (∫⁻ a0 : Digest32,
                    if digestAccepted hTrOps.modLimbs true a0 = true then
                      ∫⁻ rest : List Digest32,
                        if (EvHere (pref ++ a0 :: rest) &&
                            !(detTrackedEval 1024 hTrOps.modLimbs ["rnifs_rho"] (pref ++ a0 :: rest) progDet {}).2.forbHit) = true then
                          Pr{let r ← runTape0 (pref ++ a0 :: rest)}[(r.1.1.isSome && !okPred r.1) = true]
                        else 0 ∂𝒟[sampleList (Ans := Digest32) (Q_full - 1 - j)]
                    else 0 ∂𝒟[($ᵗ Digest32 : ProbComp Digest32)]) +
                  (∫⁻ a0 : Digest32,
                    if digestAccepted hTrOps.modLimbs true a0 = false then
                      ∫⁻ rest : List Digest32,
                        if (Event (pref ++ a0 :: rest) &&
                            !(detTrackedEval 1024 hTrOps.modLimbs ["rnifs_rho"] (pref ++ a0 :: rest) progDet {}).2.forbHit) = true then
                          Pr{let r ← runTape0 (pref ++ a0 :: rest)}[(r.1.1.isSome && !okPred r.1) = true]
                        else 0 ∂𝒟[sampleList (Ans := Digest32) (Q_full - 1 - j)]
                    else 0 ∂𝒟[($ᵗ Digest32 : ProbComp Digest32)]) := by
                rw [← MeasureTheory.lintegral_add_left Measurable.of_discrete]
                refine MeasureTheory.lintegral_congr_ae (Filter.Eventually.of_forall fun a0 => ?_)
                dsimp only
                rw [lintegral_evalDist_bind_of_discrete _ _ Measurable.of_discrete]
                by_cases ha : digestAccepted hTrOps.modLimbs true a0 = true
                · have hget_eq : ∀ rest, EvHere (pref ++ a0 :: rest) = Event (pref ++ a0 :: rest) := fun rest => by
                    simp only [EvHere, j, List.getD_eq_getElem?_getD, List.getElem?_append_right (le_refl _),
                      Nat.sub_self, List.getElem?_cons_zero, Option.getD_some, ha, Bool.and_true]
                  simp only [evalDist_pure, MeasureTheory.lintegral_dirac, ha, Bool.true_eq_false,
                    ↓reduceIte, hget_eq, add_zero]
                · simp only [evalDist_pure, MeasureTheory.lintegral_dirac, ha, Bool.false_eq_true,
                    ↓reduceIte, zero_add]
              rw [hrewrite]
              have hpart1 :
                  (∫⁻ a0 : Digest32,
                    if digestAccepted hTrOps.modLimbs true a0 = true then
                      ∫⁻ rest : List Digest32,
                        if (EvHere (pref ++ a0 :: rest) &&
                            !(detTrackedEval 1024 hTrOps.modLimbs ["rnifs_rho"] (pref ++ a0 :: rest) progDet {}).2.forbHit) = true then
                          Pr{let r ← runTape0 (pref ++ a0 :: rest)}[(r.1.1.isSome && !okPred r.1) = true]
                        else 0 ∂𝒟[sampleList (Ans := Digest32) (Q_full - 1 - j)]
                    else 0 ∂𝒟[($ᵗ Digest32 : ProbComp Digest32)]) ≤
                    (↑(FieldModel.modulus F_scalar - 1) * (2 / (2 ^ 256 : ℝ≥0∞))) *
                      (2 / ↑(FieldModel.modulus F_scalar - 1)) := by
                refine le_trans ?_ h1R.2
                refine MeasureTheory.lintegral_mono_ae (Filter.Eventually.of_forall fun a0 => ?_)
                by_cases ha : digestAccepted hTrOps.modLimbs true a0 = true
                · simp only [ha, ↓reduceIte]; exact le_rfl
                · simp only [ha, Bool.false_eq_true, ↓reduceIte, zero_le]
              have hpart2 :
                  (∫⁻ a0 : Digest32,
                    if digestAccepted hTrOps.modLimbs true a0 = false then
                      ∫⁻ rest : List Digest32,
                        if (Event (pref ++ a0 :: rest) &&
                            !(detTrackedEval 1024 hTrOps.modLimbs ["rnifs_rho"] (pref ++ a0 :: rest) progDet {}).2.forbHit) = true then
                          Pr{let r ← runTape0 (pref ++ a0 :: rest)}[(r.1.1.isSome && !okPred r.1) = true]
                        else 0 ∂𝒟[sampleList (Ans := Digest32) (Q_full - 1 - j)]
                    else 0 ∂𝒟[($ᵗ Digest32 : ProbComp Digest32)]) ≤
                    (1 - ↑(FieldModel.modulus F_scalar - 1) * (2 / (2 ^ 256 : ℝ≥0∞))) *
                      (2 / ↑(FieldModel.modulus F_scalar - 1)) := by
                calc (∫⁻ a0 : Digest32,
                        if digestAccepted hTrOps.modLimbs true a0 = false then
                          ∫⁻ rest : List Digest32,
                            if (Event (pref ++ a0 :: rest) &&
                                !(detTrackedEval 1024 hTrOps.modLimbs ["rnifs_rho"] (pref ++ a0 :: rest) progDet {}).2.forbHit) = true then
                              Pr{let r ← runTape0 (pref ++ a0 :: rest)}[(r.1.1.isSome && !okPred r.1) = true]
                            else 0 ∂𝒟[sampleList (Ans := Digest32) (Q_full - 1 - j)]
                        else 0 ∂𝒟[($ᵗ Digest32 : ProbComp Digest32)])
                    ≤ ∫⁻ a0 : Digest32,
                        (if digestAccepted hTrOps.modLimbs true a0 = false then (1 : ℝ≥0∞) else 0) *
                          (2 / ↑(FieldModel.modulus F_scalar - 1))
                        ∂𝒟[($ᵗ Digest32 : ProbComp Digest32)] := by
                      refine MeasureTheory.lintegral_mono_ae (Filter.Eventually.of_forall fun a0 => ?_)
                      by_cases ha : digestAccepted hTrOps.modLimbs true a0 = false
                      · simp only [ha, ↓reduceIte, one_mul]
                        exact (hFalse_bound a0 ha).2
                      · simp [ha]
                  _ = Pr{let a0 ← ($ᵗ Digest32 : ProbComp Digest32)}[digestAccepted hTrOps.modLimbs true a0 = false] *
                        (2 / ↑(FieldModel.modulus F_scalar - 1)) := by
                      rw [MeasureTheory.lintegral_mul_const _ Measurable.of_discrete, prEvent_eq_evalDist_of_discrete,
                        ← MeasureTheory.lintegral_indicator_one MeasurableSet.of_discrete]
                      exact congrArg (fun x : ℝ≥0∞ => x * _) (MeasureTheory.lintegral_congr fun a0 => by
                        simp only [Set.indicator_apply, Pi.one_apply, Set.mem_ofPred_eq])
                  _ = (1 - ↑(FieldModel.modulus F_scalar - 1) * (2 / (2 ^ 256 : ℝ≥0∞))) *
                        (2 / ↑(FieldModel.modulus F_scalar - 1)) := by rw [hf_false_eq]
              calc _ ≤ (↑(FieldModel.modulus F_scalar - 1) * (2 / (2 ^ 256 : ℝ≥0∞))) *
                        (2 / ↑(FieldModel.modulus F_scalar - 1)) +
                      (1 - ↑(FieldModel.modulus F_scalar - 1) * (2 / (2 ^ 256 : ℝ≥0∞))) *
                        (2 / ↑(FieldModel.modulus F_scalar - 1)) :=
                      add_le_add hpart1 hpart2
                _ = (↑(FieldModel.modulus F_scalar - 1) * (2 / (2 ^ 256 : ℝ≥0∞)) +
                      (1 - ↑(FieldModel.modulus F_scalar - 1) * (2 / (2 ^ 256 : ℝ≥0∞)))) *
                      (2 / ↑(FieldModel.modulus F_scalar - 1)) := (add_mul _ _ _).symm
                _ = 2 / ↑(FieldModel.modulus F_scalar - 1) := by
                      rw [add_tsub_cancel_of_le hpAcc_le, one_mul]
          · have hzero_rem : Q_full - pref.length = 0 := by omega
            have hnone : ∀ suff ∈ support (sampleList (Ans := Digest32) (Q_full - pref.length)),
                Event (pref ++ suff) = false := by
              intro suff hsuff
              have hsl : suff.length = 0 := by
                simpa [hzero_rem] using length_of_mem_support_sampleList _ suff hsuff
              obtain rfl := List.length_eq_zero_iff.mp hsl
              cases hev : Event (pref ++ [])
              · rfl
              · obtain ⟨_, _, _, _, _, _, _, _, _, _, hfu, _⟩ := hMatch [] hsuff hev
                simp [firstUncachedAcceptedSlot, q_t, hq] at hfu
            refine ⟨?_, ?_⟩
            · have hz : (∫⁻ suff : List Digest32,
                  if Event (pref ++ suff) = true then
                    rnifsExtraCalls (evalDetSeededRerunSpec (fun _ d => d) progDet) rewinder
                      (evalDetPure (fun _ d => d) default progDet (pref ++ suff))
                  else 0 ∂𝒟[sampleList (Ans := Digest32) (Q_full - pref.length)]) = 0 := by
                rw [MeasureTheory.lintegral_eq_zero_iff' Measurable.of_discrete.aemeasurable]
                exact evalDist.ae_of_forall_mem_support _ _ MeasurableSet.of_discrete fun suff hsuff => by
                  simp [hnone suff hsuff]
              rw [hz]; exact zero_le
            · have hz : (∫⁻ suff : List Digest32,
                  if (Event (pref ++ suff) &&
                      !(detTrackedEval 1024 hTrOps.modLimbs ["rnifs_rho"] (pref ++ suff) progDet {}).2.forbHit) = true then
                    Pr{let r ← runTape0 (pref ++ suff)}[(r.1.1.isSome && !okPred r.1) = true]
                  else 0 ∂𝒟[sampleList (Ans := Digest32) (Q_full - pref.length)]) = 0 := by
                rw [MeasureTheory.lintegral_eq_zero_iff' Measurable.of_discrete.aemeasurable]
                exact evalDist.ae_of_forall_mem_support _ _ MeasurableSet.of_discrete fun suff hsuff => by
                  simp [hnone suff hsuff]
              rw [hz]; exact zero_le

private noncomputable def rnifsCaseBPred {F_scalar Comm Jac CK StdInst RelInst G : Type}
    [FieldModel F_scalar] [TranscriptField F_scalar] [AddCommGroup G]
    [C : LawfulCommitmentCurve F_scalar Comm Jac CK StdInst RelInst G]
    {trOps : ROTranscriptOps F_scalar Comm}
    (hTrOps : LawfulROTranscriptOps F_scalar Comm (C.ipaOps).affineIsOnCurve trOps)
    (ck : CK) (shape : R1CSShape F_scalar) (wLen eLen : Nat) (prefix_ : String)
    (oaDet : OracleComp Sha256ROSpec
      (ROTranscript × RelInst × RelaxedNIFSProof RelInst Comm × RelaxedR1CSWitness F_scalar))
    (tape : List Digest32) : Bool :=
  let prog := rnifsProgDet (C := C) ck shape wLen eLen prefix_ trOps oaDet
  let res := evalDetPure (fun (_ : Sha256ROSpec.Domain) (d : Digest32) => d) default prog tape
  let st_prv := (detTrackedEval 1024 hTrOps.modLimbs ["rnifs_rho"] tape oaDet {}).2
  match res.1 with
  | none => false
  | some (_, _, slots0) =>
      match scanSqueeze hTrOps.modLimbs true res.2 slots0 with
      | none => false
      | some (b_r0, b_e0, _) =>
          decide (b_r0 < b_e0 ∧ b_e0 < res.2.length ∧ st_prv.realized.size ≤ b_e0)

private lemma rnifsProgDet_squeeze_state_eq {F_scalar Comm Jac CK StdInst RelInst G : Type}
    [FieldModel F_scalar] [TranscriptField F_scalar] [AddCommGroup G]
    [C : LawfulCommitmentCurve F_scalar Comm Jac CK StdInst RelInst G]
    {trOps : ROTranscriptOps F_scalar Comm}
    (hTrOps : LawfulROTranscriptOps F_scalar Comm (C.ipaOps).affineIsOnCurve trOps)
    (ck : CK) (shape : R1CSShape F_scalar) (wLen eLen : Nat) (prefix_ : String)
    (oaDet : OracleComp Sha256ROSpec
      (ROTranscript × RelInst × RelaxedNIFSProof RelInst Comm × RelaxedR1CSWitness F_scalar))
    (tape : List Digest32) {U1 U2 : RelInst} {r0 : F_scalar}
    {wOut0 : RelaxedR1CSWitness F_scalar} {slots0 : List Nat}
    (hacc : (evalDetPure (fun _ d => d) default
      (rnifsProgDet (C := C) ck shape wLen eLen prefix_ trOps oaDet) tape).1 =
      some ((U1, U2), (r0, wOut0), slots0)) :
    let res_prv := detTrackedEval 1024 hTrOps.modLimbs ["rnifs_rho"] tape oaDet {}
    let tr0 := res_prv.1.1
    let prf := res_prv.1.2.2.1
    let tr9 := rnifsTr9 (C := C) trOps tr0 U1 prf
    let q_r := tr9.buf ++ encodeFramedHeaderBytes transcriptTagRatchet "rnifs_rho"
    let r1 := detTrackedEval 1024 hTrOps.modLimbs ["rnifs_rho"] tape
      (withForkLog (tr9.ratchet "rnifs_rho")) res_prv.2
    let st_full := (detTrackedEval 1024 hTrOps.modLimbs ["rnifs_rho"] tape
      (rnifsProgDet (C := C) ck shape wLen eLen prefix_ trOps oaDet) {}).2
    ∃ (seed0 : Digest32) (b_r0 : Nat),
      r1.2.births q_r = some b_r0 ∧
      r1.2.cache q_r = some seed0 ∧
      r1.1.1.1 = seed0 ∧
      (res_prv.2.cache q_r = none →
        b_r0 = res_prv.2.realized.size ∧
        r1.2 = roTrackStep 1024 hTrOps.modLimbs ["rnifs_rho"] q_r
          (tape.getD res_prv.2.realized.size default) res_prv.2) ∧
      (∀ d, res_prv.2.cache q_r = some d → r1.2 = res_prv.2 ∧ seed0 = d) ∧
      st_full = (detTrackedEval 1024 hTrOps.modLimbs ["rnifs_rho"] tape
        (romSampleFromBase hTrOps.modLimbs hTrOps.ofCanonical hTrOps.fallbackOne true
          transcriptExpandDomainTag seed0 0 transcriptSqueezeMaxAttempts) r1.2).2 := by
  dsimp only
  let prog := rnifsProgDet (C := C) ck shape wLen eLen prefix_ trOps oaDet
  let res_prv := detTrackedEval 1024 hTrOps.modLimbs ["rnifs_rho"] tape oaDet {}
  let tr0 := res_prv.1.1
  let U1' := res_prv.1.2.1
  let prf := res_prv.1.2.2.1
  let wStar := res_prv.1.2.2.2
  have hde := detTrackedEval_detEval 1024 hTrOps.modLimbs ["rnifs_rho"] tape prog {}
  have hde_match : detEval (fun _ d => d) default tape prog ∅ (fun _ => none) #[] =
      ((detTrackedEval 1024 hTrOps.modLimbs ["rnifs_rho"] tape prog {}).1,
       (detTrackedEval 1024 hTrOps.modLimbs ["rnifs_rho"] tape prog {}).2.cache,
       (detTrackedEval 1024 hTrOps.modLimbs ["rnifs_rho"] tape prog {}).2.births,
       (detTrackedEval 1024 hTrOps.modLimbs ["rnifs_rho"] tape prog {}).2.realized) := hde.symm
  dsimp only [evalDetPure] at hacc
  rw [hde_match] at hacc
  dsimp only at hacc
  have hinv_prv := detTrackedEval_invariants 1024 hTrOps.modLimbs ["rnifs_rho"] tape oaDet {}
    (wellFormedWBlock_empty 1024 hTrOps.modLimbs) (cacheTapeInv_empty tape)
    (fun _ => forbOrderInv_empty ["rnifs_rho"])
  have hwf_prv := hinv_prv.1
  have hc_prv := hinv_prv.2.1
  have hfo_prv := hinv_prv.2.2.1
  have hstep1 : detTrackedEval 1024 hTrOps.modLimbs ["rnifs_rho"] tape prog {} =
      detTrackedEval 1024 hTrOps.modLimbs ["rnifs_rho"] tape
        (if (C.rnifsOps.instX U1').size != shape.numPub then pure none
         else do
           let ((ver, rho), forkQs) ← withForkLog do
             let ver ← romVerifyRelaxedNIFS prefix_ C.rnifsOps trOps tr0 U1' prf
             let tr9 := rnifsTr9 (C := C) trOps tr0 U1' prf
             let (rho, _) ← trOps.squeezeNonZero tr9 "rnifs_rho"
             pure (ver, rho)
           match ver with
           | Except.ok (uStar, _) =>
               pure (if (Classical.propDecidable
                   (@CommitmentModel.SatRelaxedAt F_scalar Comm Jac CK StdInst RelInst G _ _ _ C
                     wLen eLen shape ck uStar wStar)).decide
                 then some ((U1', prf.U2), (rho, wStar), forkQs) else none)
           | Except.error _ => pure none) res_prv.2 := by
    dsimp only [prog, rnifsProgDet]; rw [detTrackedEval_bind]
  by_cases hsz1 : ((C.rnifsOps.instX U1').size != shape.numPub) = true
  · simp only [hstep1, hsz1, ↓reduceIte, detTrackedEval_pure] at hacc; simp at hacc
  · have hstep1' : detTrackedEval 1024 hTrOps.modLimbs ["rnifs_rho"] tape prog {} =
        detTrackedEval 1024 hTrOps.modLimbs ["rnifs_rho"] tape
          (do
            let ((ver, rho), forkQs) ← withForkLog do
              let ver ← romVerifyRelaxedNIFS prefix_ C.rnifsOps trOps tr0 U1' prf
              let tr9 := rnifsTr9 (C := C) trOps tr0 U1' prf
              let (rho, _) ← trOps.squeezeNonZero tr9 "rnifs_rho"
              pure (ver, rho)
            match ver with
            | Except.ok (uStar, _) =>
                pure (if (Classical.propDecidable
                    (@CommitmentModel.SatRelaxedAt F_scalar Comm Jac CK StdInst RelInst G _ _ _ C
                      wLen eLen shape ck uStar wStar)).decide
                  then some ((U1', prf.U2), (rho, wStar), forkQs) else none)
            | Except.error _ => pure none) res_prv.2 := by
      simp only [hstep1, hsz1, Bool.false_eq_true, ↓reduceIte]
    by_cases hguard : (!C.rnifsOps.affineIsOnCurve (C.rnifsOps.instCommW U1') ||
        !C.rnifsOps.affineIsOnCurve (C.rnifsOps.instCommE U1') ||
        !C.rnifsOps.affineIsOnCurve (C.rnifsOps.instCommW prf.U2) ||
        !C.rnifsOps.affineIsOnCurve (C.rnifsOps.instCommE prf.U2) ||
        !C.rnifsOps.affineIsOnCurve prf.commT ||
        (C.rnifsOps.instX U1').size != (C.rnifsOps.instX prf.U2).size) = true
    · have hver_err : romVerifyRelaxedNIFS prefix_ C.rnifsOps trOps tr0 U1' prf =
          pure (Except.error (toString prefix_ ++ toString ".RelaxedNIFS.verify: invalid instance or commitment")) := by
        dsimp only [romVerifyRelaxedNIFS]; simp only [hguard, ↓reduceIte]
      rw [hstep1', hver_err] at hacc
      simp only [pure_bind, withForkLog_bind, withForkLog_pure, detTrackedEval_bind, detTrackedEval_pure] at hacc
      simp at hacc
    · let tr9' := rnifsTr9 (C := C) trOps tr0 U1' prf
      have hver_eq : romVerifyRelaxedNIFS prefix_ C.rnifsOps trOps tr0 U1' prf =
          (do let p ← trOps.squeezeNonZero tr9' "rnifs_rho"
              if (p.1 == 0) = true then
                pure (Except.error (toString prefix_ ++ toString ".RelaxedNIFS.verify: derived zero challenge"))
              else pure (Except.ok (RelaxedNIFSCore.foldInstance C.rnifsOps U1' prf.U2 prf.commT p.1, p.2))) := by
        dsimp only [romVerifyRelaxedNIFS]; simp only [hguard, Bool.false_eq_true, ↓reduceIte]; rfl
      let sq := trOps.squeezeNonZero tr9' "rnifs_rho"
      let res1 := detTrackedEval 1024 hTrOps.modLimbs ["rnifs_rho"] tape (withForkLog sq) res_prv.2
      have hres1_eq := detTrackedEval_withForkLog_eq 1024 hTrOps.modLimbs ["rnifs_rho"] tape sq res_prv.2
      have hrep := detTrackedEval_repeat_eq 1024 hTrOps.modLimbs ["rnifs_rho"] tape sq res_prv.2 hc_prv
      let res2 := detTrackedEval 1024 hTrOps.modLimbs ["rnifs_rho"] tape (withForkLog sq) res1.2
      have hres2_eq := detTrackedEval_withForkLog_eq 1024 hTrOps.modLimbs ["rnifs_rho"] tape sq res1.2
      have hst1_eq : (detTrackedEval 1024 hTrOps.modLimbs ["rnifs_rho"] tape sq res_prv.2).2 = res1.2 :=
        (congrArg Prod.snd hres1_eq).symm
      have hres2_st : res2.2 = res1.2 := by
        calc res2.2 = (detTrackedEval 1024 hTrOps.modLimbs ["rnifs_rho"] tape sq res1.2).2 :=
              congrArg Prod.snd hres2_eq
          _ = (detTrackedEval 1024 hTrOps.modLimbs ["rnifs_rho"] tape sq
                (detTrackedEval 1024 hTrOps.modLimbs ["rnifs_rho"] tape sq res_prv.2).2).2 := by rw [hst1_eq]
          _ = (detTrackedEval 1024 hTrOps.modLimbs ["rnifs_rho"] tape sq res_prv.2).2 := congrArg Prod.snd hrep
          _ = res1.2 := hst1_eq
      rw [hver_eq] at hstep1'
      have hres2_val : res2.1.1 = res1.1.1 :=
        calc res2.1.1
            = (detTrackedEval 1024 hTrOps.modLimbs ["rnifs_rho"] tape sq res1.2).1 :=
                congrArg Prod.fst hres2_eq
          _ = (detTrackedEval 1024 hTrOps.modLimbs ["rnifs_rho"] tape sq
                (detTrackedEval 1024 hTrOps.modLimbs ["rnifs_rho"] tape sq res_prv.2).2).1 := by
                rw [hst1_eq]
          _ = (detTrackedEval 1024 hTrOps.modLimbs ["rnifs_rho"] tape sq res_prv.2).1 :=
                congrArg Prod.fst hrep
          _ = res1.1.1 := (congrArg Prod.fst hres1_eq).symm
      have hstep_sq : detTrackedEval 1024 hTrOps.modLimbs ["rnifs_rho"] tape prog {} =
          detTrackedEval 1024 hTrOps.modLimbs ["rnifs_rho"] tape
            (if (res1.1.1.1 == 0) = true then pure none
             else pure (if (Classical.propDecidable
                 (@CommitmentModel.SatRelaxedAt F_scalar Comm Jac CK StdInst RelInst G _ _ _ C
                   wLen eLen shape ck
                   (RelaxedNIFSCore.foldInstance C.rnifsOps U1' prf.U2 prf.commT res1.1.1.1) wStar)).decide
               then some ((U1', prf.U2), (res2.1.1.1, wStar), res1.1.2 ++ res2.1.2)
               else none)) res1.2 := by
        have htr9_fold : rnifsTr9 (C := C) trOps tr0 U1' prf = tr9' := rfl
        have hres1_fold : detTrackedEval 1024 hTrOps.modLimbs ["rnifs_rho"] tape
            (withForkLog (trOps.squeezeNonZero tr9' "rnifs_rho")) res_prv.2 = res1 := rfl
        have hres2_fold : detTrackedEval 1024 hTrOps.modLimbs ["rnifs_rho"] tape
            (withForkLog (trOps.squeezeNonZero tr9' "rnifs_rho")) res1.2 = res2 := rfl
        rw [hstep1']
        simp only [withForkLog_bind, detTrackedEval_bind, htr9_fold, hres1_fold]
        by_cases hz' : (res1.1.1.1 == 0) = true
        · simp only [hz', ↓reduceIte, withForkLog_pure, detTrackedEval_pure]
          rw [hres2_fold, hres2_st]
        · simp only [hz', Bool.false_eq_true, ↓reduceIte, withForkLog_pure, detTrackedEval_pure]
          rw [hres2_fold, hres2_st]
          simp only [List.append_nil]
      rw [hstep_sq] at hacc
      have ⟨hU1_eq, hst_full_eq⟩ : U1' = U1 ∧
          (detTrackedEval 1024 hTrOps.modLimbs ["rnifs_rho"] tape prog {}).2 = res1.2 := by
        by_cases hz : (res1.1.1.1 == 0) = true
        · simp only [hz, ↓reduceIte, detTrackedEval_pure] at hacc; simp at hacc
        · simp only [hz, Bool.false_eq_true, ↓reduceIte, detTrackedEval_pure] at hacc
          by_cases hsat_b : (Classical.propDecidable
              (@CommitmentModel.SatRelaxedAt F_scalar Comm Jac CK StdInst RelInst G _ _ _ C
                wLen eLen shape ck
                (RelaxedNIFSCore.foldInstance C.rnifsOps U1' prf.U2 prf.commT res1.1.1.1) wStar)).decide = true
          · simp only [hsat_b, ↓reduceIte, Option.map_some, Option.some.injEq, Prod.mk.injEq] at hacc
            refine ⟨hacc.1.1, ?_⟩
            rw [hstep_sq]; simp only [hz, Bool.false_eq_true, ↓reduceIte, hsat_b, ↓reduceIte, detTrackedEval_pure]
          · simp only [hsat_b, Bool.false_eq_true, ↓reduceIte] at hacc; simp at hacc
      have hres1_expand : res1 =
          let r1 := detTrackedEval 1024 hTrOps.modLimbs ["rnifs_rho"] tape
            (withForkLog (tr9'.ratchet "rnifs_rho")) res_prv.2
          let r2 := detTrackedEval 1024 hTrOps.modLimbs ["rnifs_rho"] tape
            (withForkLog (romSampleFromBase hTrOps.modLimbs hTrOps.ofCanonical hTrOps.fallbackOne true
              transcriptExpandDomainTag r1.1.1.1 0 transcriptSqueezeMaxAttempts)) r1.2
          (((r2.1.1.1, r1.1.1.2), r1.1.2 ++ r2.1.2), r2.2) := by
        dsimp only [res1, sq]
        rw [hTrOps.squeezeNonZero_eq]
        dsimp only [ROTranscript.squeezeWith]
        rw [withForkLog_bind, detTrackedEval_bind]
        dsimp only
        rw [withForkLog_bind, detTrackedEval_bind]
        simp only [withForkLog_pure, pure_bind, List.append_nil]
        rw [detTrackedEval_bind]
        simp only [detTrackedEval_pure]
      obtain ⟨seed0, b_r0, _, hbr, hcr, _, hres_r1, hnone_r1, hsome_r1⟩ :=
        detTrackedEval_withForkLog_ratchet 1024 hTrOps.modLimbs ["rnifs_rho"] tape tr9' "rnifs_rho"
          res_prv.2 hc_prv
      let r1 := detTrackedEval 1024 hTrOps.modLimbs ["rnifs_rho"] tape
        (withForkLog (tr9'.ratchet "rnifs_rho")) res_prv.2
      have hseed_eq : r1.1.1.1 = seed0 := congrArg Prod.fst hres_r1
      have hst_full_eq2 : (detTrackedEval 1024 hTrOps.modLimbs ["rnifs_rho"] tape prog {}).2 =
          (detTrackedEval 1024 hTrOps.modLimbs ["rnifs_rho"] tape
            (romSampleFromBase hTrOps.modLimbs hTrOps.ofCanonical hTrOps.fallbackOne true
              transcriptExpandDomainTag seed0 0 transcriptSqueezeMaxAttempts) r1.2).2 := by
        have h1 : res1.2 = (detTrackedEval 1024 hTrOps.modLimbs ["rnifs_rho"] tape
            (withForkLog (romSampleFromBase hTrOps.modLimbs hTrOps.ofCanonical hTrOps.fallbackOne true
              transcriptExpandDomainTag r1.1.1.1 0 transcriptSqueezeMaxAttempts)) r1.2).2 :=
          congrArg Prod.snd hres1_expand
        have h2 := congrArg Prod.snd (detTrackedEval_withForkLog_eq 1024 hTrOps.modLimbs ["rnifs_rho"] tape
          (romSampleFromBase hTrOps.modLimbs hTrOps.ofCanonical hTrOps.fallbackOne true
            transcriptExpandDomainTag r1.1.1.1 0 transcriptSqueezeMaxAttempts) r1.2)
        rw [hst_full_eq, h1, h2, hseed_eq]
      have htr9_goal : rnifsTr9 (C := C) trOps (detTrackedEval 1024 hTrOps.modLimbs ["rnifs_rho"] tape oaDet {}).1.1
          U1 (detTrackedEval 1024 hTrOps.modLimbs ["rnifs_rho"] tape oaDet {}).1.2.2.1 = tr9' := by
        rw [← hU1_eq]
      rw [htr9_goal]
      exact ⟨seed0, b_r0, hbr, hcr, hseed_eq, hnone_r1, hsome_r1, hst_full_eq2⟩

private lemma rnifs_caseB_bounds {F_scalar Comm Jac CK StdInst RelInst G : Type}
    [FieldModel F_scalar] [TranscriptField F_scalar] [AddCommGroup G]
    [C : LawfulCommitmentCurve F_scalar Comm Jac CK StdInst RelInst G]
    {trOps : ROTranscriptOps F_scalar Comm}
    (hTrOps : LawfulROTranscriptOps F_scalar Comm (C.ipaOps).affineIsOnCurve trOps)
    (ck : CK) (hKey : LawfulCommitmentKey (C := C) ck) (shape : R1CSShape F_scalar)
    (wLen eLen Q : Nat) (hQlt_cut : Q < 3 * 2 ^ 127)
    (hlen : max wLen eLen ≤ (C.ckGens ck).size) (prefix_ : String)
    (instMod : Module F_scalar G) (hMod_inst : instMod = FieldModel.moduleOfOrderDvd hKey.order_dvd)
    (hMod : hTrOps.modLimbs.toNat = FieldModel.modulus F_scalar)
    (hBound : FieldModel.modulus F_scalar < 2 ^ 255) (hPos : 1 < FieldModel.modulus F_scalar)
    (oaDet : OracleComp Sha256ROSpec
      (ROTranscript × RelInst × RelaxedNIFSProof RelInst Comm × RelaxedR1CSWitness F_scalar))
    (hQoa : oaDet.IsTotalQueryBound Q) :
    let : MeasurableSpace (List Digest32) := ⊤
    let progDet := rnifsProgDet (C := C) ck shape wLen eLen prefix_ trOps oaDet
    let rewinder := rnifsRewinder (F_scalar := F_scalar) hTrOps.modLimbs (FieldModel.modulus F_scalar) hPos wLen eLen Q
    let okPred := rnifsOkPred (C := C) ck shape wLen eLen hlen instMod
    let runTape0 := fun tape0 => nifsFromDetView (evalDetSeededRerunSpec (fun _ d => d) progDet) rewinder
      (evalDetPure (fun _ d => d) default progDet tape0)
    let Q_full := Q + 2 * (1 + transcriptSqueezeMaxAttempts)
    (∫⁻ tape : List Digest32,
      if rnifsCaseBPred (C := C) hTrOps ck shape wLen eLen prefix_ oaDet tape = true then
        rnifsExtraCalls (evalDetSeededRerunSpec (fun _ d => d) progDet) rewinder
          (evalDetPure (fun _ d => d) default progDet tape)
      else 0 ∂𝒟[sampleList (Ans := Digest32) Q_full]) ≤ 2 ∧
    (∫⁻ tape : List Digest32,
      if (rnifsCaseBPred (C := C) hTrOps ck shape wLen eLen prefix_ oaDet tape &&
          !(detTrackedEval 1024 hTrOps.modLimbs ["rnifs_rho"] tape progDet {}).2.forbHit) = true then
        Pr{let r ← runTape0 tape}[(r.1.1.isSome && !okPred r.1) = true]
      else 0 ∂𝒟[sampleList (Ans := Digest32) Q_full]) ≤
      2 / ↑(FieldModel.modulus F_scalar - 1) := by
  let : MeasurableSpace Digest32 := ⊤
  let : DiscreteMeasurableSpace Digest32 := ⟨fun _ => trivial⟩
  let : MeasurableSpace (List Digest32) := ⊤
  let : DiscreteMeasurableSpace (List Digest32) := ⟨fun _ => trivial⟩
  intro _ progDet rewinder okPred runTape0 Q_full
  have hQprog : progDet.IsTotalQueryBound Q_full :=
    isTotalQueryBound_rnifsProgDet (C := C) hTrOps ck shape wLen eLen Q prefix_ oaDet hQoa
  let StopAt : Nat → List Digest32 → Bool := fun j_prv tape =>
    decide ((detTrackedEval 1024 hTrOps.modLimbs ["rnifs_rho"] tape oaDet {}).2.realized.size = j_prv)
  have hprv_le : ∀ tape,
      (detTrackedEval 1024 hTrOps.modLimbs ["rnifs_rho"] tape oaDet {}).2.realized.size ≤ Q := by
    intro tape
    simpa using detTrackedEval_realized_le 1024 hTrOps.modLimbs ["rnifs_rho"] tape oaDet Q hQoa {}
  have hsum_le : ∀ (P : List Digest32 → Bool) (F : List Digest32 → ℝ≥0∞) (tape : List Digest32),
      (if P tape = true then F tape else 0) ≤
        ∑ j_prv : Fin (Q + 1), if (StopAt j_prv.val tape && P tape) = true then F tape else 0 := by
    intro P F tape
    by_cases hP : P tape = true
    · simp only [hP, ↓reduceIte]
      let j_prv : Fin (Q + 1) :=
        ⟨(detTrackedEval 1024 hTrOps.modLimbs ["rnifs_rho"] tape oaDet {}).2.realized.size,
          Nat.lt_succ_of_le (hprv_le tape)⟩
      have hst : StopAt j_prv.val tape = true := by simp [StopAt, j_prv]
      refine le_trans ?_ (Finset.single_le_sum (fun _ _ => zero_le) (Finset.mem_univ j_prv))
      simp [hst]
    · simp [hP]
  have hslot : ∀ j_prv : Fin (Q + 1),
      (∫⁻ tape : List Digest32,
        if (StopAt j_prv.val tape &&
            rnifsCaseBPred (C := C) hTrOps ck shape wLen eLen prefix_ oaDet tape) = true then
          rnifsExtraCalls (evalDetSeededRerunSpec (fun _ d => d) progDet) rewinder
            (evalDetPure (fun _ d => d) default progDet tape)
        else 0 ∂𝒟[sampleList (Ans := Digest32) Q_full]) ≤
        2 * Pr{let tape ← sampleList (Ans := Digest32) Q_full}[StopAt j_prv.val tape = true] ∧
      (∫⁻ tape : List Digest32,
        if ((StopAt j_prv.val tape &&
            rnifsCaseBPred (C := C) hTrOps ck shape wLen eLen prefix_ oaDet tape) &&
            !(detTrackedEval 1024 hTrOps.modLimbs ["rnifs_rho"] tape progDet {}).2.forbHit) = true then
          Pr{let r ← runTape0 tape}[(r.1.1.isSome && !okPred r.1) = true]
        else 0 ∂𝒟[sampleList (Ans := Digest32) Q_full]) ≤
        (2 / ↑(FieldModel.modulus F_scalar - 1)) *
          Pr{let tape ← sampleList (Ans := Digest32) Q_full}[StopAt j_prv.val tape = true] := by
    intro j_prv
    have hj_le : j_prv.val + (Q_full - j_prv.val) = Q_full := by dsimp [Q_full]; omega
    have hj_lt : j_prv.val < Q_full := by dsimp [Q_full]; omega
    have hsmp_split := evalDistEq_sampleList_add (Ans := Digest32) j_prv.val (Q_full - j_prv.val)
    rw [hj_le] at hsmp_split
    have hStopAt_pref : ∀ (pref : List Digest32), pref.length = j_prv.val → ∀ suff : List Digest32,
        StopAt j_prv.val (pref ++ suff) = StopAt j_prv.val pref := by
      intro pref hplen suff
      by_cases hs : StopAt j_prv.val pref = true
      · have hsz : (detTrackedEval 1024 hTrOps.modLimbs ["rnifs_rho"] pref oaDet {}).2.realized.size ≤ pref.length := by
          simp only [StopAt, decide_eq_true_eq] at hs; omega
        have heq := detTrackedEval_eq_of_realized_le 1024 hTrOps.modLimbs ["rnifs_rho"] oaDet pref [] suff {}
          (by simpa using hsz)
        simp only [List.append_nil] at heq
        simp only [StopAt, heq, hs]
      · have hs' : StopAt j_prv.val pref = false := Bool.eq_false_iff.mpr hs
        rw [hs']
        cases hss : StopAt j_prv.val (pref ++ suff)
        · rfl
        · have hsz : (detTrackedEval 1024 hTrOps.modLimbs ["rnifs_rho"] (pref ++ suff) oaDet {}).2.realized.size ≤ pref.length := by
            simp only [StopAt, decide_eq_true_eq] at hss; omega
          have heq := detTrackedEval_eq_of_realized_le 1024 hTrOps.modLimbs ["rnifs_rho"] oaDet pref suff [] {} hsz
          simp only [List.append_nil] at heq
          simp only [StopAt, decide_eq_true_eq] at hs hss
          exact False.elim (hs (by rw [heq]; exact hss))
    have hPr_stop :
        Pr{let tape ← sampleList (Ans := Digest32) Q_full}[StopAt j_prv.val tape = true] =
          Pr{let pref ← sampleList (Ans := Digest32) j_prv.val}[StopAt j_prv.val pref = true] := by
      rw [hsmp_split.prEvent_eq, prEvent_bind_eq_lintegral_of_discrete]
      symm
      rw [prEvent_eq_evalDist_of_discrete, ← MeasureTheory.lintegral_indicator_one MeasurableSet.of_discrete]
      refine MeasureTheory.lintegral_congr_ae (evalDist.ae_of_forall_mem_support _ _
        MeasurableSet.of_discrete fun pref hpm => ?_)
      have hplen := length_of_mem_support_sampleList j_prv.val pref hpm
      simp only [Set.indicator_apply, Pi.one_apply, Set.mem_ofPred_eq]
      rw [prEvent_bind_eq_lintegral_of_discrete]
      simp_rw [prEvent_pure, hStopAt_pref pref hplen]
      rw [MeasureTheory.lintegral_const, evalDist_apply_univ_eq_one, mul_one]
    have hpref_bound : ∀ pref ∈ support (sampleList (Ans := Digest32) j_prv.val),
        StopAt j_prv.val pref = true →
        (∫⁻ suff : List Digest32,
          if rnifsCaseBPred (C := C) hTrOps ck shape wLen eLen prefix_ oaDet (pref ++ suff) = true then
            rnifsExtraCalls (evalDetSeededRerunSpec (fun _ d => d) progDet) rewinder
              (evalDetPure (fun _ d => d) default progDet (pref ++ suff))
          else 0 ∂𝒟[sampleList (Ans := Digest32) (Q_full - j_prv.val)]) ≤ 2 ∧
        (∫⁻ suff : List Digest32,
          if (rnifsCaseBPred (C := C) hTrOps ck shape wLen eLen prefix_ oaDet (pref ++ suff) &&
              !(detTrackedEval 1024 hTrOps.modLimbs ["rnifs_rho"] (pref ++ suff) progDet {}).2.forbHit) = true then
            Pr{let r ← runTape0 (pref ++ suff)}[(r.1.1.isSome && !okPred r.1) = true]
          else 0 ∂𝒟[sampleList (Ans := Digest32) (Q_full - j_prv.val)]) ≤
          2 / ↑(FieldModel.modulus F_scalar - 1) := by
      intro pref hpref_mem hstop_pref
      have hpref_len : pref.length = j_prv.val :=
        length_of_mem_support_sampleList j_prv.val pref hpref_mem
      let res_prv := detTrackedEval 1024 hTrOps.modLimbs ["rnifs_rho"] pref oaDet {}
      have hsz_prv : res_prv.2.realized.size = pref.length := by
        simp only [StopAt, decide_eq_true_eq] at hstop_pref
        exact hstop_pref.trans hpref_len.symm
      have hprv_const : ∀ suff : List Digest32,
          detTrackedEval 1024 hTrOps.modLimbs ["rnifs_rho"] (pref ++ suff) oaDet {} = res_prv := by
        intro suff
        have heq := detTrackedEval_eq_of_realized_le 1024 hTrOps.modLimbs ["rnifs_rho"] oaDet pref [] suff {}
          (by simpa using le_of_eq hsz_prv)
        simpa using heq
      have hinv_prv := detTrackedEval_invariants 1024 hTrOps.modLimbs ["rnifs_rho"] pref oaDet {}
        (wellFormedWBlock_empty 1024 hTrOps.modLimbs) (cacheTapeInv_empty pref)
        (fun _ => forbOrderInv_empty ["rnifs_rho"])
      have hc_all : ∀ suff : List Digest32, CacheTapeInv (pref ++ suff) res_prv.2 := fun suff =>
        cacheTapeInv_append pref suff res_prv.2 hinv_prv.2.1 (le_of_eq hsz_prv)
      let tr0 := res_prv.1.1
      let U1 := res_prv.1.2.1
      let prf := res_prv.1.2.2.1
      let tr9 := rnifsTr9 (C := C) trOps tr0 U1 prf
      let q_r := tr9.buf ++ encodeFramedHeaderBytes transcriptTagRatchet "rnifs_rho"
      have extract_suff : ∀ (suff : List Digest32),
          (Q_full - j_prv.val) ≤ suff.length →
          rnifsCaseBPred (C := C) hTrOps ck shape wLen eLen prefix_ oaDet (pref ++ suff) = true →
          ∃ full0 r0 wOut0 slots0 tail0 b_r0 b_e0 seed0 t0,
            (evalDetPure (fun _ d => d) default progDet (pref ++ suff)).1 =
              some (full0, (r0, wOut0), slots0) ∧
            scanSqueeze hTrOps.modLimbs true (pref ++ suff) slots0 = some (b_r0, b_e0, tail0) ∧
            b_r0 < b_e0 ∧
            b_e0 < (evalDetPure (fun _ d => d) default progDet (pref ++ suff)).2.length ∧
            pref.length ≤ b_e0 ∧
            t0 < transcriptSqueezeMaxAttempts ∧
            (detTrackedEval 1024 hTrOps.modLimbs ["rnifs_rho"] (pref ++ suff)
              (withForkLog (tr9.ratchet "rnifs_rho")) res_prv.2).2.births q_r = some b_r0 ∧
            (detTrackedEval 1024 hTrOps.modLimbs ["rnifs_rho"] (pref ++ suff)
              (withForkLog (tr9.ratchet "rnifs_rho")) res_prv.2).2.cache q_r = some seed0 ∧
            (detTrackedEval 1024 hTrOps.modLimbs ["rnifs_rho"] (pref ++ suff)
              (withForkLog (tr9.ratchet "rnifs_rho")) res_prv.2).1.1.1 = seed0 ∧
            (res_prv.2.cache q_r = none →
              b_r0 = pref.length ∧
              (detTrackedEval 1024 hTrOps.modLimbs ["rnifs_rho"] (pref ++ suff)
                (withForkLog (tr9.ratchet "rnifs_rho")) res_prv.2).2 =
                roTrackStep 1024 hTrOps.modLimbs ["rnifs_rho"] q_r
                  ((pref ++ suff).getD pref.length default) res_prv.2) ∧
            (∀ d, res_prv.2.cache q_r = some d →
              (detTrackedEval 1024 hTrOps.modLimbs ["rnifs_rho"] (pref ++ suff)
                (withForkLog (tr9.ratchet "rnifs_rho")) res_prv.2).2 = res_prv.2 ∧
              seed0 = d) ∧
            (detTrackedEval 1024 hTrOps.modLimbs ["rnifs_rho"] (pref ++ suff) progDet {}).2.births
              (encodeExpandQueryBytes transcriptExpandDomainTag seed0 (UInt64.ofNat t0)) = some b_e0 ∧
            (detTrackedEval 1024 hTrOps.modLimbs ["rnifs_rho"] (pref ++ suff) progDet {}).2 =
              (detTrackedEval 1024 hTrOps.modLimbs ["rnifs_rho"] (pref ++ suff)
                (romSampleFromBase hTrOps.modLimbs hTrOps.ofCanonical hTrOps.fallbackOne true
                  transcriptExpandDomainTag seed0 0 transcriptSqueezeMaxAttempts)
                (detTrackedEval 1024 hTrOps.modLimbs ["rnifs_rho"] (pref ++ suff)
                  (withForkLog (tr9.ratchet "rnifs_rho")) res_prv.2).2).2 ∧
            digestAccepted hTrOps.modLimbs true ((pref ++ suff).getD b_e0 default) = true := by
        intro suff hsuff_len hB
        dsimp only [rnifsCaseBPred] at hB
        change (match (evalDetPure (fun _ d => d) default progDet (pref ++ suff)).1 with
          | none => false
          | some (_, _, slots0) =>
              match scanSqueeze hTrOps.modLimbs true
                  (evalDetPure (fun _ d => d) default progDet (pref ++ suff)).2 slots0 with
              | none => false
              | some (b_r0, b_e0, _) =>
                  decide (b_r0 < b_e0 ∧
                    b_e0 < (evalDetPure (fun _ d => d) default progDet (pref ++ suff)).2.length ∧
                    (detTrackedEval 1024 hTrOps.modLimbs ["rnifs_rho"] (pref ++ suff) oaDet {}).2.realized.size ≤ b_e0)) = true at hB
        have hlen_full : Q_full ≤ (pref ++ suff).length := by
          simp only [List.length_append, hpref_len]; omega
        have hreal_eq := rnifs_evalDetPure_realized_eq (C := C) hTrOps ck shape wLen eLen prefix_ oaDet
          Q_full hQprog (pref ++ suff) hlen_full
        cases hacc : (evalDetPure (fun _ d => d) default progDet (pref ++ suff)).1 with
        | none => simp [hacc] at hB
        | some triple =>
            rcases triple with ⟨⟨U1', U2'⟩, ⟨r0, wOut0⟩, slots0⟩
            rw [hacc] at hB
            dsimp only at hB
            rw [(hreal_eq.2.2.2.2.2 hacc).2] at hB
            cases hsc : scanSqueeze hTrOps.modLimbs true (pref ++ suff) slots0 with
            | none => simp [hsc] at hB
            | some psc =>
                rcases psc with ⟨b_r0, b_e0, tail0⟩
                simp only [hsc, decide_eq_true_eq] at hB
                rcases hB with ⟨hbr_lt, hbe_len, hbe_ge⟩
                have hbe_pref : pref.length ≤ b_e0 := by
                  rw [hprv_const suff, hsz_prv] at hbe_ge; exact hbe_ge
                have hspec := rnifs_detEval_accept_spec (C := C) hTrOps ck shape wLen eLen prefix_ oaDet
                  (pref ++ suff) hacc
                rcases hspec with ⟨tr0', prf', hprv_out', _, _, _, _, _, _, _, _, _, hsq⟩
                rw [hsc] at hsq
                rcases hsq with ⟨hbr_birth_sq, _, hacc_be, _, ⟨seed_sq, t0, _, ht0_lt, hq_seed_sq, _, hbe_birth, _, _⟩, _⟩
                have hsq_eq := rnifsProgDet_squeeze_state_eq (C := C) hTrOps ck shape wLen eLen prefix_ oaDet
                  (pref ++ suff) hacc
                have hconst := hprv_const suff
                have htr0_eq : tr0' = tr0 := by
                  have h1 : (detTrackedEval 1024 hTrOps.modLimbs ["rnifs_rho"] (pref ++ suff) oaDet {}).1 =
                      res_prv.1 := congrArg Prod.fst hconst
                  rw [hprv_out'] at h1
                  exact (congrArg Prod.fst h1)
                have hU1_eq : U1' = U1 := by
                  have h1 : (detTrackedEval 1024 hTrOps.modLimbs ["rnifs_rho"] (pref ++ suff) oaDet {}).1 =
                      res_prv.1 := congrArg Prod.fst hconst
                  rw [hprv_out'] at h1
                  exact congrArg (fun x => x.2.1) h1
                have hprf_eq : prf' = prf := by
                  have h1 : (detTrackedEval 1024 hTrOps.modLimbs ["rnifs_rho"] (pref ++ suff) oaDet {}).1 =
                      res_prv.1 := congrArg Prod.fst hconst
                  rw [hprv_out'] at h1
                  exact congrArg (fun x => x.2.2.1) h1
                have hq_r_eq : rnifsTr9 (C := C) trOps tr0' U1' prf' = tr9 := by
                  dsimp only [tr9]; rw [htr0_eq, hU1_eq, hprf_eq]
                have hq_r_sq : (rnifsTr9 (C := C) trOps tr0' U1' prf').buf ++
                    encodeFramedHeaderBytes transcriptTagRatchet "rnifs_rho" = q_r := by
                  dsimp only [q_r]; rw [hq_r_eq]
                rw [hq_r_sq] at hbr_birth_sq hq_seed_sq
                have htr0_sq : (detTrackedEval 1024 hTrOps.modLimbs ["rnifs_rho"] (pref ++ suff) oaDet {}).1.1 = tr0 :=
                  congrArg (fun x => x.1.1) hconst
                have hprf_sq : (detTrackedEval 1024 hTrOps.modLimbs ["rnifs_rho"] (pref ++ suff) oaDet {}).1.2.2.1 = prf :=
                  congrArg (fun x => x.1.2.2.1) hconst
                have htr9_sq : rnifsTr9 (C := C) trOps
                    (detTrackedEval 1024 hTrOps.modLimbs ["rnifs_rho"] (pref ++ suff) oaDet {}).1.1 U1'
                    (detTrackedEval 1024 hTrOps.modLimbs ["rnifs_rho"] (pref ++ suff) oaDet {}).1.2.2.1 = tr9 := by
                  dsimp only [tr9]; rw [htr0_sq, hU1_eq, hprf_sq]
                dsimp only at hsq_eq
                rw [htr9_sq, hconst] at hsq_eq
                rcases hsq_eq with ⟨seed0, b_r1, hbr1, hcr1, hseed_r1, hnone_r1, hsome_r1, hst_full⟩
                have hpres := detTrackedEval_cache_births_preserved 1024 hTrOps.modLimbs ["rnifs_rho"] (pref ++ suff)
                  (romSampleFromBase hTrOps.modLimbs hTrOps.ofCanonical hTrOps.fallbackOne true
                    transcriptExpandDomainTag seed0 0 transcriptSqueezeMaxAttempts)
                  (detTrackedEval 1024 hTrOps.modLimbs ["rnifs_rho"] (pref ++ suff)
                    (withForkLog (tr9.ratchet "rnifs_rho")) res_prv.2).2 q_r
                  (by dsimp only [q_r]; simp [hcr1])
                have hst_cache_qr : (detTrackedEval 1024 hTrOps.modLimbs ["rnifs_rho"] (pref ++ suff) progDet {}).2.cache q_r =
                    some seed0 := by
                  rw [hst_full, hpres.1, hcr1]
                have hst_birth_qr : (detTrackedEval 1024 hTrOps.modLimbs ["rnifs_rho"] (pref ++ suff) progDet {}).2.births q_r =
                    some b_r1 := by
                  rw [hst_full, hpres.2, hbr1]
                have hseed_eq : seed0 = seed_sq := by
                  have h1 : (detTrackedEval 1024 hTrOps.modLimbs ["rnifs_rho"] (pref ++ suff) progDet {}).2.cache q_r =
                      some seed_sq := hq_seed_sq
                  rw [hst_cache_qr] at h1
                  exact Option.some.inj h1
                have hbr_eq : b_r1 = b_r0 := by
                  rw [hst_birth_qr] at hbr_birth_sq
                  exact Option.some.inj hbr_birth_sq
                rw [hbr_eq] at hbr1 hnone_r1
                rw [hseed_eq] at hcr1 hseed_r1 hsome_r1 hst_full
                refine ⟨(U1', U2'), r0, wOut0, slots0, tail0, b_r0, b_e0, seed_sq, t0,
                  rfl, hsc, hbr_lt, hbe_len, hbe_pref, ht0_lt, hbr1, hcr1, hseed_r1,
                  fun hn => ?_, hsome_r1, hbe_birth, hst_full, hacc_be⟩
                have hnr := hnone_r1 hn
                refine ⟨hnr.1.trans hsz_prv, ?_⟩
                rw [hnr.2, hsz_prv]
      cases hqr : res_prv.2.cache.toFn q_r with
      | some seed_c =>
          have hne_qr : res_prv.2.births q_r ≠ none := by
            intro hn
            have hq_none : res_prv.2.cache q_r = none := (hinv_prv.2.1.none_iff q_r).mpr hn
            change res_prv.2.cache.toFn q_r = none at hq_none
            rw [hq_none] at hqr; cases hqr
          obtain ⟨b_r_c, hbr_c⟩ := Option.ne_none_iff_exists'.mp hne_qr
          have hbr_c_lt : b_r_c < pref.length := by
            have h1 := (hinv_prv.2.1.births_ok q_r b_r_c hbr_c).1
            exact h1.trans_eq hsz_prv
          have hrem_len : Q_full - pref.length = Q_full - j_prv.val := by rw [hpref_len]
          have hind := rnifs_firstUncached_ind (C := C) hTrOps ck hKey shape wLen eLen Q Q_full hQlt_cut
            hlen prefix_ instMod hMod_inst hMod hBound hPos oaDet hQprog b_r_c seed_c
            (rnifsCaseBPred (C := C) hTrOps ck shape wLen eLen prefix_ oaDet)
            transcriptSqueezeMaxAttempts 0 pref res_prv.2 (by simp) hsz_prv hbr_c_lt hc_all
            (fun suff hsuff hB => by
              have hsuff_len : Q_full - j_prv.val ≤ suff.length := by
                have := length_of_mem_support_sampleList _ suff hsuff
                rw [hrem_len] at this; exact le_of_eq this.symm
              obtain ⟨full0, r0, wOut0, slots0, tail0, b_r0, b_e0, seed0, t0,
                hacc, hsc, hbr_lt, hbe_len, hbe_pref, ht0_lt, hbr1, _, _, _, hsome_r1,
                hbe_birth, hst_full, hacc_be⟩ := extract_suff suff hsuff_len hB
              have hsc_c := hsome_r1 seed_c hqr
              have hbr_eq : b_r0 = b_r_c := by
                rw [hsc_c.1, hbr_c] at hbr1
                exact (Option.some.inj hbr1).symm
              have hseed_eq : seed0 = seed_c := hsc_c.2
              rw [hbr_eq] at hsc hbr_lt
              rw [hseed_eq] at hbe_birth hst_full
              have hbirth_rom :
                  (detTrackedEval 1024 hTrOps.modLimbs ["rnifs_rho"] (pref ++ suff)
                    (romSampleFromBase hTrOps.modLimbs hTrOps.ofCanonical hTrOps.fallbackOne true
                      transcriptExpandDomainTag seed_c (UInt64.ofNat 0) transcriptSqueezeMaxAttempts)
                    res_prv.2).2.births
                    (encodeExpandQueryBytes transcriptExpandDomainTag seed_c (UInt64.ofNat (0 + t0))) =
                    some b_e0 := by
                have h0 : UInt64.ofNat 0 = 0 := rfl
                rw [h0, Nat.zero_add, ← hsc_c.1, ← hst_full]
                exact hbe_birth
              have hbe_lt_len : b_e0 < (pref ++ suff).length := by
                have hlen_full : Q_full ≤ (pref ++ suff).length := by
                  simp only [List.length_append, hpref_len]; omega
                have hre := rnifs_evalDetPure_realized_eq (C := C) hTrOps ck shape wLen eLen prefix_ oaDet
                  Q_full hQprog (pref ++ suff) hlen_full
                have h1 := hre.1
                have h2 := hre.2.2.1
                exact lt_of_lt_of_le (hbe_len.trans_eq h2) (h1.trans hlen_full)
              have hfu := romSampleFromBase_firstUncached_eq_of_birth_ge hTrOps.modLimbs hTrOps.ofCanonical
                hTrOps.fallbackOne seed_c transcriptSqueezeMaxAttempts 0 pref suff res_prv.2 t0 b_e0
                (hc_all suff) hsz_prv (by simp) ht0_lt hbirth_rom (by omega) hbe_lt_len hacc_be
              exact ⟨full0, r0, wOut0, slots0, tail0, b_e0, hacc, hsc, hbr_lt, hbe_len, hfu, hacc_be⟩)
          simpa [hrem_len] using hind
      | none =>
          have hrem_eq : Q_full - j_prv.val = (Q_full - 1 - j_prv.val) + 1 := by omega
          have hsmp_s : sampleList (Ans := Digest32) (Q_full - j_prv.val) =
              (do let seed_c ← ($ᵗ Digest32 : ProbComp Digest32)
                  let rest ← sampleList (Ans := Digest32) (Q_full - 1 - j_prv.val)
                  pure (seed_c :: rest)) := by
            rw [hrem_eq]; rfl
          have hseed_c_bound : ∀ seed_c : Digest32,
              (∫⁻ rest : List Digest32,
                if rnifsCaseBPred (C := C) hTrOps ck shape wLen eLen prefix_ oaDet
                    (pref ++ seed_c :: rest) = true then
                  rnifsExtraCalls (evalDetSeededRerunSpec (fun _ d => d) progDet) rewinder
                    (evalDetPure (fun _ d => d) default progDet (pref ++ seed_c :: rest))
                else 0 ∂𝒟[sampleList (Ans := Digest32) (Q_full - 1 - j_prv.val)]) ≤ 2 ∧
              (∫⁻ rest : List Digest32,
                if (rnifsCaseBPred (C := C) hTrOps ck shape wLen eLen prefix_ oaDet
                    (pref ++ seed_c :: rest) &&
                    !(detTrackedEval 1024 hTrOps.modLimbs ["rnifs_rho"]
                      (pref ++ seed_c :: rest) progDet {}).2.forbHit) = true then
                  Pr{let r ← runTape0 (pref ++ seed_c :: rest)}[(r.1.1.isSome && !okPred r.1) = true]
                else 0 ∂𝒟[sampleList (Ans := Digest32) (Q_full - 1 - j_prv.val)]) ≤
                2 / ↑(FieldModel.modulus F_scalar - 1) := by
            intro seed_c
            let pref' := pref ++ [seed_c]
            let st1 := roTrackStep 1024 hTrOps.modLimbs ["rnifs_rho"] q_r seed_c res_prv.2
            let b_r_c := pref.length
            have hrem_len : Q_full - pref'.length = Q_full - 1 - j_prv.val := by
              simp only [pref', List.length_append, List.length_cons, List.length_nil, hpref_len]; omega
            have hsz1 : st1.realized.size = pref'.length := by
              rw [roTrackStep_realized, Array.size_push, hsz_prv]
              simp [pref']
            have hc1 : ∀ rest : List Digest32, CacheTapeInv (pref' ++ rest) st1 := by
              intro rest
              have hget : (pref' ++ rest).getD res_prv.2.realized.size default = seed_c := by
                rw [hsz_prv]; simp [pref', List.getD_eq_getElem?_getD]
              have hst := cacheTapeInv_step 1024 hTrOps.modLimbs ["rnifs_rho"] (pref' ++ rest) q_r
                res_prv.2 hqr (by simpa [pref'] using hc_all (seed_c :: rest))
              rw [hget] at hst; exact hst
            have hind := rnifs_firstUncached_ind (C := C) hTrOps ck hKey shape wLen eLen Q Q_full hQlt_cut
              hlen prefix_ instMod hMod_inst hMod hBound hPos oaDet hQprog b_r_c seed_c
              (rnifsCaseBPred (C := C) hTrOps ck shape wLen eLen prefix_ oaDet)
              transcriptSqueezeMaxAttempts 0 pref' st1 (by simp) hsz1
              (by simp [pref', b_r_c]) hc1
              (fun rest hrest hB => by
                have hrest_len : Q_full - 1 - j_prv.val ≤ rest.length := by
                  have := length_of_mem_support_sampleList _ rest hrest
                  rw [hrem_len] at this; exact le_of_eq this.symm
                have hsuff_len : Q_full - j_prv.val ≤ (seed_c :: rest).length := by
                  simp only [List.length_cons]; omega
                have hhapp : pref' ++ rest = pref ++ seed_c :: rest := by simp [pref']
                rw [hhapp] at hB ⊢
                obtain ⟨full0, r0, wOut0, slots0, tail0, b_r0, b_e0, seed0, t0,
                  hacc, hsc, hbr_lt, hbe_len, hbe_pref, ht0_lt, _, hcr1, _, hnone_r1, _,
                  hbe_birth, hst_full, hacc_be⟩ := extract_suff (seed_c :: rest) hsuff_len hB
                have hget_seed : (pref ++ seed_c :: rest).getD pref.length default = seed_c := by
                  simp [List.getD_eq_getElem?_getD]
                have hnr := hnone_r1 hqr
                have hbr_eq : b_r0 = b_r_c := hnr.1
                have hr1_eq : (detTrackedEval 1024 hTrOps.modLimbs ["rnifs_rho"] (pref ++ seed_c :: rest)
                    (withForkLog (tr9.ratchet "rnifs_rho")) res_prv.2).2 = st1 := by
                  rw [hnr.2, hget_seed]
                have hst1_c : st1.cache q_r = some seed_c := by
                  rw [roTrackStep_cache]; simp [OracleSpec.QueryCache.cacheQuery]
                have hseed_eq : seed0 = seed_c :=
                  Option.some.inj (by rw [← hcr1, hr1_eq, hst1_c])
                rw [hbr_eq] at hsc hbr_lt
                rw [hseed_eq] at hbe_birth hst_full
                have hbirth_rom :
                    (detTrackedEval 1024 hTrOps.modLimbs ["rnifs_rho"] (pref ++ seed_c :: rest)
                      (romSampleFromBase hTrOps.modLimbs hTrOps.ofCanonical hTrOps.fallbackOne true
                        transcriptExpandDomainTag seed_c (UInt64.ofNat 0) transcriptSqueezeMaxAttempts)
                      st1).2.births
                      (encodeExpandQueryBytes transcriptExpandDomainTag seed_c (UInt64.ofNat (0 + t0))) =
                      some b_e0 := by
                  have h0 : UInt64.ofNat 0 = 0 := rfl
                  rw [h0, Nat.zero_add, ← hr1_eq, ← hst_full]; exact hbe_birth
                have hbe_lt_len : b_e0 < (pref ++ seed_c :: rest).length := by
                  have hlen_full : Q_full ≤ (pref ++ seed_c :: rest).length := by
                    simp only [List.length_append, List.length_cons, hpref_len]; omega
                  have hre := rnifs_evalDetPure_realized_eq (C := C) hTrOps ck shape wLen eLen prefix_ oaDet
                    Q_full hQprog (pref ++ seed_c :: rest) hlen_full
                  have h1 := hre.1
                  have h2 := hre.2.2.1
                  exact lt_of_lt_of_le (hbe_len.trans_eq h2) (h1.trans hlen_full)
                have hfu := romSampleFromBase_firstUncached_eq_of_birth_ge hTrOps.modLimbs hTrOps.ofCanonical
                  hTrOps.fallbackOne seed_c transcriptSqueezeMaxAttempts 0 pref' rest st1 t0 b_e0
                  (hc1 rest) hsz1 (by simp) ht0_lt
                  (by rw [hhapp]; exact hbirth_rom)
                  (by rw [hsz1]; simp only [pref', List.length_append, List.length_cons, List.length_nil]; omega)
                  (by rw [hhapp]; exact hbe_lt_len) (by rw [hhapp]; exact hacc_be)
                exact ⟨full0, r0, wOut0, slots0, tail0, b_e0, hacc, hsc, hbr_lt, hbe_len, hfu, hacc_be⟩)
            rw [hrem_len] at hind
            simp only [pref', List.append_assoc, List.cons_append, List.nil_append] at hind
            exact hind
          refine ⟨?_, ?_⟩
          · rw [hsmp_s, lintegral_evalDist_bind_of_discrete _ _ Measurable.of_discrete]
            calc (∫⁻ seed_c : Digest32, ∫⁻ y : List Digest32,
                    if rnifsCaseBPred (C := C) hTrOps ck shape wLen eLen prefix_ oaDet
                        (pref ++ y) = true then
                      rnifsExtraCalls (evalDetSeededRerunSpec (fun _ d => d) progDet) rewinder
                        (evalDetPure (fun _ d => d) default progDet (pref ++ y))
                    else 0 ∂𝒟[do let rest ← sampleList (Ans := Digest32) (Q_full - 1 - j_prv.val); pure (seed_c :: rest)]
                    ∂𝒟[($ᵗ Digest32 : ProbComp Digest32)])
                ≤ ∫⁻ _seed_c : Digest32, (2 : ℝ≥0∞) ∂𝒟[($ᵗ Digest32 : ProbComp Digest32)] := by
                  refine MeasureTheory.lintegral_mono_ae (Filter.Eventually.of_forall fun seed_c => ?_)
                  rw [lintegral_evalDist_bind_of_discrete _ _ Measurable.of_discrete]
                  simp only [evalDist_pure, MeasureTheory.lintegral_dirac]
                  exact (hseed_c_bound seed_c).1
              _ = 2 * 𝒟[($ᵗ Digest32 : ProbComp Digest32)] Set.univ := MeasureTheory.lintegral_const _
              _ = 2 := by rw [evalDist_apply_univ_eq_one, mul_one]
          · rw [hsmp_s, lintegral_evalDist_bind_of_discrete _ _ Measurable.of_discrete]
            calc (∫⁻ seed_c : Digest32, ∫⁻ y : List Digest32,
                    if (rnifsCaseBPred (C := C) hTrOps ck shape wLen eLen prefix_ oaDet (pref ++ y) &&
                        !(detTrackedEval 1024 hTrOps.modLimbs ["rnifs_rho"]
                          (pref ++ y) progDet {}).2.forbHit) = true then
                      Pr{let r ← runTape0 (pref ++ y)}[(r.1.1.isSome && !okPred r.1) = true]
                    else 0 ∂𝒟[do let rest ← sampleList (Ans := Digest32) (Q_full - 1 - j_prv.val); pure (seed_c :: rest)]
                    ∂𝒟[($ᵗ Digest32 : ProbComp Digest32)])
                ≤ ∫⁻ _seed_c : Digest32, (2 / ↑(FieldModel.modulus F_scalar - 1) : ℝ≥0∞)
                    ∂𝒟[($ᵗ Digest32 : ProbComp Digest32)] := by
                  refine MeasureTheory.lintegral_mono_ae (Filter.Eventually.of_forall fun seed_c => ?_)
                  rw [lintegral_evalDist_bind_of_discrete _ _ Measurable.of_discrete]
                  simp only [evalDist_pure, MeasureTheory.lintegral_dirac]
                  exact (hseed_c_bound seed_c).2
              _ = (2 / ↑(FieldModel.modulus F_scalar - 1)) * 𝒟[($ᵗ Digest32 : ProbComp Digest32)] Set.univ :=
                  MeasureTheory.lintegral_const _
              _ = 2 / ↑(FieldModel.modulus F_scalar - 1) := by rw [evalDist_apply_univ_eq_one, mul_one]
    refine ⟨?_, ?_⟩
    · rw [hsmp_split.evalDist_eq, lintegral_evalDist_bind_of_discrete _ _ Measurable.of_discrete]
      rw [hPr_stop, mul_comm, prEvent_eq_evalDist_of_discrete,
        ← MeasureTheory.lintegral_indicator_one MeasurableSet.of_discrete,
        ← MeasureTheory.lintegral_mul_const _ Measurable.of_discrete]
      refine MeasureTheory.lintegral_mono_ae (evalDist.ae_of_forall_mem_support _ _
        MeasurableSet.of_discrete fun pref hpref_mem => ?_)
      have hplen := length_of_mem_support_sampleList j_prv.val pref hpref_mem
      rw [lintegral_evalDist_bind_of_discrete _ _ Measurable.of_discrete]
      simp only [evalDist_pure, MeasureTheory.lintegral_dirac, hStopAt_pref pref hplen,
        Set.indicator_apply, Pi.one_apply, Set.mem_ofPred_eq]
      by_cases hs : StopAt j_prv.val pref = true
      · simp only [hs, ↓reduceIte, Bool.true_and, one_mul]
        exact (hpref_bound pref hpref_mem hs).1
      · simp [hs]
    · rw [hsmp_split.evalDist_eq, lintegral_evalDist_bind_of_discrete _ _ Measurable.of_discrete]
      rw [hPr_stop, mul_comm, prEvent_eq_evalDist_of_discrete,
        ← MeasureTheory.lintegral_indicator_one MeasurableSet.of_discrete,
        ← MeasureTheory.lintegral_mul_const _ Measurable.of_discrete]
      refine MeasureTheory.lintegral_mono_ae (evalDist.ae_of_forall_mem_support _ _
        MeasurableSet.of_discrete fun pref hpref_mem => ?_)
      have hplen := length_of_mem_support_sampleList j_prv.val pref hpref_mem
      rw [lintegral_evalDist_bind_of_discrete _ _ Measurable.of_discrete]
      simp only [evalDist_pure, MeasureTheory.lintegral_dirac, hStopAt_pref pref hplen,
        Set.indicator_apply, Pi.one_apply, Set.mem_ofPred_eq]
      by_cases hs : StopAt j_prv.val pref = true
      · simp only [hs, ↓reduceIte, Bool.true_and, one_mul]
        exact (hpref_bound pref hpref_mem hs).2
      · simp [hs]
  have hsum_pr_le_one :
      (∑ j_prv : Fin (Q + 1),
        Pr{let tape ← sampleList (Ans := Digest32) Q_full}[StopAt j_prv.val tape = true]) ≤ 1 := by
    have hdisj : (↑(Finset.univ : Finset (Fin (Q + 1))) : Set (Fin (Q + 1))).PairwiseDisjoint
        fun j_prv : Fin (Q + 1) =>
        {tape : List Digest32 | StopAt j_prv.val tape = true} := by
      intro i _ k _ hne
      rw [Function.onFun, Set.disjoint_left]
      intro tape hi hk
      simp only [Set.mem_ofPred_eq, StopAt, decide_eq_true_eq] at hi hk
      exact hne (Fin.ext (hi.symm.trans hk))
    simp_rw [prEvent_eq_evalDist_of_discrete]
    rw [← MeasureTheory.measure_biUnion_finset hdisj (fun _ _ => MeasurableSet.of_discrete)]
    exact (MeasureTheory.measure_mono (Set.subset_univ _)).trans (evalDist_apply_univ_le_one _)
  refine ⟨?_, ?_⟩
  · calc (∫⁻ tape : List Digest32,
            if rnifsCaseBPred (C := C) hTrOps ck shape wLen eLen prefix_ oaDet tape = true then
              rnifsExtraCalls (evalDetSeededRerunSpec (fun _ d => d) progDet) rewinder
                (evalDetPure (fun _ d => d) default progDet tape)
            else 0 ∂𝒟[sampleList (Ans := Digest32) Q_full])
        ≤ ∫⁻ tape : List Digest32,
            ∑ j_prv : Fin (Q + 1),
              if (StopAt j_prv.val tape &&
                  rnifsCaseBPred (C := C) hTrOps ck shape wLen eLen prefix_ oaDet tape) = true then
                rnifsExtraCalls (evalDetSeededRerunSpec (fun _ d => d) progDet) rewinder
                  (evalDetPure (fun _ d => d) default progDet tape)
              else 0 ∂𝒟[sampleList (Ans := Digest32) Q_full] :=
          MeasureTheory.lintegral_mono fun tape =>
            hsum_le (rnifsCaseBPred (C := C) hTrOps ck shape wLen eLen prefix_ oaDet)
              (fun t => rnifsExtraCalls (evalDetSeededRerunSpec (fun _ d => d) progDet) rewinder
                (evalDetPure (fun _ d => d) default progDet t)) tape
      _ = ∑ j_prv : Fin (Q + 1),
            ∫⁻ tape : List Digest32,
              if (StopAt j_prv.val tape &&
                  rnifsCaseBPred (C := C) hTrOps ck shape wLen eLen prefix_ oaDet tape) = true then
                rnifsExtraCalls (evalDetSeededRerunSpec (fun _ d => d) progDet) rewinder
                  (evalDetPure (fun _ d => d) default progDet tape)
              else 0 ∂𝒟[sampleList (Ans := Digest32) Q_full] :=
          MeasureTheory.lintegral_finsetSum _ fun _ _ => Measurable.of_discrete
      _ ≤ ∑ j_prv : Fin (Q + 1),
            2 * Pr{let tape ← sampleList (Ans := Digest32) Q_full}[StopAt j_prv.val tape = true] :=
          Finset.sum_le_sum fun j_prv _ => (hslot j_prv).1
      _ = 2 * ∑ j_prv : Fin (Q + 1),
            Pr{let tape ← sampleList (Ans := Digest32) Q_full}[StopAt j_prv.val tape = true] :=
          (Finset.mul_sum _ _ _).symm
      _ ≤ 2 * 1 := mul_le_mul_of_nonneg_left hsum_pr_le_one zero_le
      _ = 2 := mul_one _
  · calc (∫⁻ tape : List Digest32,
            if (rnifsCaseBPred (C := C) hTrOps ck shape wLen eLen prefix_ oaDet tape &&
                !(detTrackedEval 1024 hTrOps.modLimbs ["rnifs_rho"] tape progDet {}).2.forbHit) = true then
              Pr{let r ← runTape0 tape}[(r.1.1.isSome && !okPred r.1) = true]
            else 0 ∂𝒟[sampleList (Ans := Digest32) Q_full])
        ≤ ∫⁻ tape : List Digest32,
            ∑ j_prv : Fin (Q + 1),
              if ((StopAt j_prv.val tape &&
                  rnifsCaseBPred (C := C) hTrOps ck shape wLen eLen prefix_ oaDet tape) &&
                  !(detTrackedEval 1024 hTrOps.modLimbs ["rnifs_rho"] tape progDet {}).2.forbHit) = true then
                Pr{let r ← runTape0 tape}[(r.1.1.isSome && !okPred r.1) = true]
              else 0 ∂𝒟[sampleList (Ans := Digest32) Q_full] := by
          refine MeasureTheory.lintegral_mono fun tape => ?_
          simpa only [Bool.and_assoc] using
            hsum_le (fun t => rnifsCaseBPred (C := C) hTrOps ck shape wLen eLen prefix_ oaDet t &&
                !(detTrackedEval 1024 hTrOps.modLimbs ["rnifs_rho"] t progDet {}).2.forbHit)
              (fun t => Pr{let r ← runTape0 t}[(r.1.1.isSome && !okPred r.1) = true]) tape
      _ = ∑ j_prv : Fin (Q + 1),
            ∫⁻ tape : List Digest32,
              if ((StopAt j_prv.val tape &&
                  rnifsCaseBPred (C := C) hTrOps ck shape wLen eLen prefix_ oaDet tape) &&
                  !(detTrackedEval 1024 hTrOps.modLimbs ["rnifs_rho"] tape progDet {}).2.forbHit) = true then
                Pr{let r ← runTape0 tape}[(r.1.1.isSome && !okPred r.1) = true]
              else 0 ∂𝒟[sampleList (Ans := Digest32) Q_full] :=
          MeasureTheory.lintegral_finsetSum _ fun _ _ => Measurable.of_discrete
      _ ≤ ∑ j_prv : Fin (Q + 1),
            (2 / ↑(FieldModel.modulus F_scalar - 1)) *
              Pr{let tape ← sampleList (Ans := Digest32) Q_full}[StopAt j_prv.val tape = true] :=
          Finset.sum_le_sum fun j_prv _ => (hslot j_prv).2
      _ = (2 / ↑(FieldModel.modulus F_scalar - 1)) * ∑ j_prv : Fin (Q + 1),
            Pr{let tape ← sampleList (Ans := Digest32) Q_full}[StopAt j_prv.val tape = true] :=
          (Finset.mul_sum _ _ _).symm
      _ ≤ (2 / ↑(FieldModel.modulus F_scalar - 1)) * 1 := mul_le_mul_of_nonneg_left hsum_pr_le_one zero_le
      _ = 2 / ↑(FieldModel.modulus F_scalar - 1) := mul_one _

private lemma rnifs_det_bounds
    {F_scalar Comm Jac CK StdInst RelInst G : Type}
    [FieldModel F_scalar] [TranscriptField F_scalar] [AddCommGroup G]
    [C : LawfulCommitmentCurve F_scalar Comm Jac CK StdInst RelInst G]
    {trOps : ROTranscriptOps F_scalar Comm}
    (hTrOps : LawfulROTranscriptOps F_scalar Comm (C.ipaOps).affineIsOnCurve trOps)
    (ck : CK) (hKey : LawfulCommitmentKey (C := C) ck) (shape : R1CSShape F_scalar)
    (wLen eLen Q : Nat) (hlen : max wLen eLen ≤ (C.ckGens ck).size) (prefix_ : String)
    (instMod : Module F_scalar G) (hMod_inst : instMod = FieldModel.moduleOfOrderDvd hKey.order_dvd)
    (oaDet : OracleComp Sha256ROSpec
      (ROTranscript × RelInst × RelaxedNIFSProof RelInst Comm × RelaxedR1CSWitness F_scalar))
    (hQoa : OracleComp.IsTotalQueryBound oaDet Q) :
    let hPos : 1 < FieldModel.modulus F_scalar :=
      lt_trans (by decide : 1 < 2 ^ 254) hTrOps.two_pow_254_lt_mod
    let rewinder := rnifsRewinder (F_scalar := F_scalar) hTrOps.modLimbs (FieldModel.modulus F_scalar) hPos wLen eLen Q
    let progDet := rnifsProgDet (C := C) ck shape wLen eLen prefix_ trOps oaDet
    let okPred := rnifsOkPred (C := C) ck shape wLen eLen hlen instMod
    Rewinding.expectedCalls (runDetROMExtractionExperiment (fun _ a => a) progDet rewinder) ≤
      6 * (Q + 1 : ℝ≥0∞) ∧
    Pr{let r ← runDetROMExtractionExperiment (fun _ a => a) progDet rewinder}[
        (r.1.1.isSome && !okPred r.1) = true] ≤
      rnifsROMError (FieldModel.modulus F_scalar) Q := by
  intro hPos rewinder progDet okPred
  have hMod : hTrOps.modLimbs.toNat = FieldModel.modulus F_scalar := hTrOps.modLimbs_toNat
  have hBound : FieldModel.modulus F_scalar < 2 ^ 255 := by rw [← hMod]; exact hTrOps.modLimbs_lt
  let : MeasurableSpace Digest32 := ⊤
  let : DiscreteMeasurableSpace Digest32 := ⟨fun _ => trivial⟩
  let : MeasurableSpace (List Digest32) := ⊤
  let : DiscreteMeasurableSpace (List Digest32) := ⟨fun _ => trivial⟩
  let Q_full := Q + 2 * (1 + transcriptSqueezeMaxAttempts)
  have hQprog : OracleComp.IsTotalQueryBound progDet Q_full :=
    isTotalQueryBound_rnifsProgDet (C := C) hTrOps ck shape wLen eLen Q prefix_ oaDet hQoa
  have hdet_law :
      runDetROMExtractionExperiment (fun _ a => a) progDet rewinder =ᵈ
        (sampleList (Ans := Digest32) Q_full >>= fun tape0 =>
          nifsFromDetView (evalDetSeededRerunSpec (fun _ a => a) progDet) rewinder
            (evalDetPure (fun _ a => a) default progDet tape0)) := by
    dsimp only [runDetROMExtractionExperiment]
    have hseed := evalDetSeededRerunSpec_evalDistEq_evalDetPure (fun (_ : Sha256ROSpec.Domain) (d : Digest32) => d)
      default progDet Q_full hQprog []
    simp only [List.nil_append] at hseed
    refine (EvalDistEq.bind_left hseed _).trans ?_
    rw [map_eq_bind_pure_comp, bind_assoc]
    refine EvalDistEq.bind_right (sampleList Q_full) fun tape0 => ?_
    simp only [Function.comp_def, pure_bind]
    rcases evalDetPure (fun _ a => a) default progDet tape0 with ⟨initOpt, ans0⟩
    cases initOpt with
    | none => exact EvalDistEq.rfl
    | some triple => rcases triple with ⟨_, _, _⟩; exact EvalDistEq.rfl
  let runTape0 := fun tape0 =>
    nifsFromDetView (evalDetSeededRerunSpec (fun _ a => a) progDet) rewinder
      (evalDetPure (fun _ a => a) default progDet tape0)
  by_cases hcut : 3 * 2 ^ 127 ≤ Q
  · refine ⟨?_, ?_⟩
    · rw [Rewinding.expectedCalls_eq_of_evalDistEq hdet_law, Rewinding.expectedCalls_bind]
      calc (∫⁻ tape0, Rewinding.expectedCalls (runTape0 tape0) ∂𝒟[sampleList (Ans := Digest32) Q_full])
          = ∫⁻ _tape0, (1 : ℝ≥0∞) ∂𝒟[sampleList (Ans := Digest32) Q_full] := by
              refine MeasureTheory.lintegral_congr_ae (Filter.Eventually.of_forall fun tape0 => ?_)
              have hec := expectedCalls_nifsFromDetView
                (evalDetSeededRerunSpec (fun _ d => d) progDet) rewinder
                (evalDetPure (fun _ d => d) default progDet tape0)
              have hextra : rnifsExtraCalls (evalDetSeededRerunSpec (fun _ d => d) progDet) rewinder
                  (evalDetPure (fun _ d => d) default progDet tape0) = 0 := by
                cases hres : (evalDetPure (fun _ d => d) default progDet tape0).1 with
                | none => simp [rnifsExtraCalls, hres]
                | some _ =>
                    dsimp only [rnifsExtraCalls]
                    rw [hres]
                    dsimp only [rewinder, rnifsRewinder]
                    split_ifs
                    simp [Rewinding.expectedCalls_pure]
              change Rewinding.expectedCalls (nifsFromDetView _ _ _) = 1
              rw [hec, hextra, add_zero]
        _ ≤ 1 := by
            rw [MeasureTheory.lintegral_const, one_mul]
            exact evalDist_apply_univ_le_one _
        _ ≤ 6 * (Q + 1 : ℝ≥0∞) := by
            calc (1 : ℝ≥0∞) ≤ (Q + 1 : ℝ≥0∞) := le_add_self
              _ ≤ 6 * (Q + 1 : ℝ≥0∞) := by nth_rw 1 [← one_mul (Q + 1 : ℝ≥0∞)]; gcongr; norm_num
    · have hle1 : Pr{let r ← runDetROMExtractionExperiment (fun _ a => a) progDet rewinder}[
          (r.1.1.isSome && !okPred r.1) = true] ≤ 1 := prEvent_le_one _
      have hbir_ge : 1 ≤ sha256BirthdayBound Q_full := by
        have hrem_ge : 3 * 2 ^ 127 ≤ Q_full := le_trans hcut (Nat.le_add_right _ _)
        have hmul_ge : 2 * 2 ^ 256 ≤ (Q_full + 2) * (Q_full + 1) := by
          calc 2 * 2 ^ 256 = 8 * 2 ^ 254 := by norm_num
            _ ≤ 9 * 2 ^ 254 := by norm_num
            _ = (3 * 2 ^ 127) * (3 * 2 ^ 127) := by norm_num
            _ ≤ (Q_full + 2) * (Q_full + 1) := Nat.mul_le_mul (by omega) (by omega)
        rw [sha256BirthdayBound, ENNReal.le_div_iff_mul_le (Or.inl (by norm_num)) (Or.inl (by norm_num)), one_mul]
        exact_mod_cast hmul_ge
      exact hle1.trans (hbir_ge.trans (le_add_left le_rfl))
  · have hQlt_cut : Q < 3 * 2 ^ 127 := Nat.lt_of_not_le hcut
    have hA := rnifs_caseA_bounds (C := C) hTrOps ck hKey shape wLen eLen Q hQlt_cut hlen prefix_
      instMod hMod_inst hMod hBound hPos oaDet hQoa
    have hB := rnifs_caseB_bounds (C := C) hTrOps ck hKey shape wLen eLen Q hQlt_cut hlen prefix_
      instMod hMod_inst hMod hBound hPos oaDet hQoa
    have hW := rnifs_wBlock1024_le (C := C) hTrOps ck shape wLen eLen Q prefix_ oaDet hQoa
    have hF := rnifs_forbHit_le (C := C) hTrOps ck shape wLen eLen Q prefix_ oaDet hQoa
    refine ⟨?_, ?_⟩
    · rw [Rewinding.expectedCalls_eq_of_evalDistEq hdet_law, Rewinding.expectedCalls_bind]
      have hpoint : ∀ tape0 ∈ support (sampleList (Ans := Digest32) Q_full),
          Rewinding.expectedCalls (runTape0 tape0) ≤
            1 + ((∑ j : Fin Q,
              if rnifsCaseAPred (C := C) hTrOps ck shape wLen eLen prefix_ oaDet j.val tape0 = true then
                rnifsExtraCalls (evalDetSeededRerunSpec (fun _ d => d) progDet) rewinder
                  (evalDetPure (fun _ d => d) default progDet tape0)
              else 0) +
              if rnifsCaseBPred (C := C) hTrOps ck shape wLen eLen prefix_ oaDet tape0 = true then
                rnifsExtraCalls (evalDetSeededRerunSpec (fun _ d => d) progDet) rewinder
                  (evalDetPure (fun _ d => d) default progDet tape0)
              else 0) := by
        intro tape0 _
        have hec := expectedCalls_nifsFromDetView
          (evalDetSeededRerunSpec (fun _ d => d) progDet) rewinder
          (evalDetPure (fun _ d => d) default progDet tape0)
        change Rewinding.expectedCalls (nifsFromDetView _ _ _) = _ at hec
        rw [hec]
        gcongr
        rcases hres : (evalDetPure (fun _ d => d) default progDet tape0).1 with
          _ | ⟨full0, ⟨r0, wOut0⟩, slots0⟩
        · simp [rnifsExtraCalls, hres]
        · cases hsc : scanSqueeze hTrOps.modLimbs true
              (evalDetPure (fun _ d => d) default progDet tape0).2 slots0 with
          | none =>
              have hex0 : rnifsExtraCalls (evalDetSeededRerunSpec (fun _ d => d) progDet) rewinder
                  (evalDetPure (fun _ d => d) default progDet tape0) = 0 := by
                dsimp only [rnifsExtraCalls]
                rw [hres]
                dsimp only
                dsimp only [rewinder, rnifsRewinder]
                split_ifs
                simp [rnifsCoreRewinder, hsc, simulateQ_pure, StateT.run_pure, Rewinding.expectedCalls_pure]
              rw [hex0]; exact zero_le
          | some psc =>
              rcases psc with ⟨b_r0, b_e0, tail0⟩
              by_cases hcond : (b_r0 < b_e0 &&
                  b_e0 < (evalDetPure (fun _ d => d) default progDet tape0).2.length) = true
              · simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond
                have hst_prv_le : (detTrackedEval 1024 hTrOps.modLimbs ["rnifs_rho"] tape0 oaDet {}).2.realized.size ≤ Q :=
                  by simpa using detTrackedEval_realized_le 1024 hTrOps.modLimbs ["rnifs_rho"] tape0 oaDet Q hQoa {}
                by_cases hlt_prv : b_e0 <
                    (detTrackedEval 1024 hTrOps.modLimbs ["rnifs_rho"] tape0 oaDet {}).2.realized.size
                · have hbe_Q : b_e0 < Q := lt_of_lt_of_le hlt_prv hst_prv_le
                  let j : Fin Q := ⟨b_e0, hbe_Q⟩
                  have hAj : rnifsCaseAPred (C := C) hTrOps ck shape wLen eLen prefix_ oaDet j.val tape0 = true := by
                    dsimp only [rnifsCaseAPred]
                    dsimp only [progDet] at hres hsc
                    have hlen' : b_e0 < (evalDetPure (fun _ d => d) default
                        (rnifsProgDet (C := C) ck shape wLen eLen prefix_ trOps oaDet) tape0).2.length := hcond.2
                    rw [hres]
                    dsimp only
                    rw [hsc]
                    simp [j, hcond.1, hlen', hlt_prv]
                  have hs1 := Finset.single_le_sum (f := fun j : Fin Q =>
                      if rnifsCaseAPred (C := C) hTrOps ck shape wLen eLen prefix_ oaDet j.val tape0 = true then
                        rnifsExtraCalls (evalDetSeededRerunSpec (fun _ d => d) progDet) rewinder
                          (evalDetPure (fun _ d => d) default progDet tape0)
                      else 0) (fun _ _ => zero_le) (Finset.mem_univ j)
                  simp only [hAj, ↓reduceIte] at hs1
                  exact le_trans hs1 le_self_add
                · have hge_prv : (detTrackedEval 1024 hTrOps.modLimbs ["rnifs_rho"] tape0 oaDet {}).2.realized.size ≤ b_e0 :=
                    Nat.le_of_not_lt hlt_prv
                  have hB_t : rnifsCaseBPred (C := C) hTrOps ck shape wLen eLen prefix_ oaDet tape0 = true := by
                    dsimp only [rnifsCaseBPred]
                    dsimp only [progDet] at hres hsc
                    have hlen' : b_e0 < (evalDetPure (fun _ d => d) default
                        (rnifsProgDet (C := C) ck shape wLen eLen prefix_ trOps oaDet) tape0).2.length := hcond.2
                    rw [hres]
                    dsimp only
                    rw [hsc]
                    simp [hcond.1, hlen', hge_prv]
                  simp only [hB_t, ↓reduceIte]
                  exact le_add_self
              · have hcond_f : (b_r0 < b_e0 &&
                    b_e0 < (evalDetPure (fun _ d => d) default progDet tape0).2.length) = false :=
                  Bool.eq_false_iff.mpr hcond
                have hex0 : rnifsExtraCalls (evalDetSeededRerunSpec (fun _ d => d) progDet) rewinder
                    (evalDetPure (fun _ d => d) default progDet tape0) = 0 := by
                  dsimp only [rnifsExtraCalls]
                  rw [hres]
                  dsimp only
                  dsimp only [rewinder, rnifsRewinder]
                  split_ifs
                  simp [rnifsCoreRewinder, hsc, hcond_f, simulateQ_pure, StateT.run_pure, Rewinding.expectedCalls_pure]
                rw [hex0]; exact zero_le
      calc (∫⁻ tape0, Rewinding.expectedCalls (runTape0 tape0) ∂𝒟[sampleList (Ans := Digest32) Q_full])
          ≤ ∫⁻ tape0, (1 + ((∑ j : Fin Q,
              if rnifsCaseAPred (C := C) hTrOps ck shape wLen eLen prefix_ oaDet j.val tape0 = true then
                rnifsExtraCalls (evalDetSeededRerunSpec (fun _ d => d) progDet) rewinder
                  (evalDetPure (fun _ d => d) default progDet tape0)
              else 0) +
              if rnifsCaseBPred (C := C) hTrOps ck shape wLen eLen prefix_ oaDet tape0 = true then
                rnifsExtraCalls (evalDetSeededRerunSpec (fun _ d => d) progDet) rewinder
                  (evalDetPure (fun _ d => d) default progDet tape0)
              else 0)) ∂𝒟[sampleList (Ans := Digest32) Q_full] :=
            MeasureTheory.lintegral_mono_ae (evalDist.ae_of_forall_mem_support _ _
              MeasurableSet.of_discrete hpoint)
        _ = (∫⁻ _tape0, (1 : ℝ≥0∞) ∂𝒟[sampleList (Ans := Digest32) Q_full]) +
            ((∫⁻ tape0, ∑ j : Fin Q,
              if rnifsCaseAPred (C := C) hTrOps ck shape wLen eLen prefix_ oaDet j.val tape0 = true then
                rnifsExtraCalls (evalDetSeededRerunSpec (fun _ d => d) progDet) rewinder
                  (evalDetPure (fun _ d => d) default progDet tape0)
              else 0 ∂𝒟[sampleList (Ans := Digest32) Q_full]) +
             (∫⁻ tape0,
              if rnifsCaseBPred (C := C) hTrOps ck shape wLen eLen prefix_ oaDet tape0 = true then
                rnifsExtraCalls (evalDetSeededRerunSpec (fun _ d => d) progDet) rewinder
                  (evalDetPure (fun _ d => d) default progDet tape0)
              else 0 ∂𝒟[sampleList (Ans := Digest32) Q_full])) := by
            rw [MeasureTheory.lintegral_add_left measurable_const,
              MeasureTheory.lintegral_add_left Measurable.of_discrete]
        _ ≤ 1 + (4 * (Q : ℝ≥0∞) + 2) := by
            gcongr
            · rw [MeasureTheory.lintegral_const, one_mul]
              exact evalDist_apply_univ_le_one _
            · exact hA.1
            · exact hB.1
        _ ≤ 6 * (Q + 1 : ℝ≥0∞) := by
            calc (1 : ℝ≥0∞) + (4 * (Q : ℝ≥0∞) + 2) = 4 * (Q : ℝ≥0∞) + 3 := by ring
              _ ≤ 6 * (Q : ℝ≥0∞) + 6 := by gcongr <;> norm_num
              _ = 6 * (Q + 1 : ℝ≥0∞) := by ring
    · rw [hdet_law.prEvent_eq, prEvent_bind_eq_lintegral_of_discrete]
      have hpoint : ∀ tape0 ∈ support (sampleList (Ans := Digest32) Q_full),
          Pr{let r ← runTape0 tape0}[(r.1.1.isSome && !okPred r.1) = true] ≤
            (∑ j : Fin Q,
              if (rnifsCaseAPred (C := C) hTrOps ck shape wLen eLen prefix_ oaDet j.val tape0 &&
                  !(detTrackedEval 1024 hTrOps.modLimbs ["rnifs_rho"] tape0 progDet {}).2.forbHit) = true then
                Pr{let r ← runTape0 tape0}[(r.1.1.isSome && !okPred r.1) = true]
              else 0) +
            ((if (rnifsCaseBPred (C := C) hTrOps ck shape wLen eLen prefix_ oaDet tape0 &&
                  !(detTrackedEval 1024 hTrOps.modLimbs ["rnifs_rho"] tape0 progDet {}).2.forbHit) = true then
                Pr{let r ← runTape0 tape0}[(r.1.1.isSome && !okPred r.1) = true]
              else 0) +
             (wBlock 1024 (detTrackedEval 1024 hTrOps.modLimbs ["rnifs_rho"] tape0 progDet {}).2 +
              if (detTrackedEval 1024 hTrOps.modLimbs ["rnifs_rho"] tape0 progDet {}).2.forbHit = true then
                (1 : ℝ≥0∞)
              else 0)) := by
        intro tape0 ht0
        have hlen0 : Q_full ≤ tape0.length := by
          rw [length_of_mem_support_sampleList Q_full tape0 ht0]
        by_cases hfh : (detTrackedEval 1024 hTrOps.modLimbs ["rnifs_rho"] tape0 progDet {}).2.forbHit = true
        · refine le_trans (prEvent_le_one _) ?_
          calc
            (1 : ℝ≥0∞)
                = if (detTrackedEval 1024 hTrOps.modLimbs ["rnifs_rho"] tape0 progDet {}).2.forbHit = true then
                    (1 : ℝ≥0∞) else 0 := by simp [hfh]
            _ ≤ wBlock 1024 (detTrackedEval 1024 hTrOps.modLimbs ["rnifs_rho"] tape0 progDet {}).2 +
                  if (detTrackedEval 1024 hTrOps.modLimbs ["rnifs_rho"] tape0 progDet {}).2.forbHit = true then
                    (1 : ℝ≥0∞) else 0 := le_add_self
            _ ≤ (if (rnifsCaseBPred (C := C) hTrOps ck shape wLen eLen prefix_ oaDet tape0 &&
                    !(detTrackedEval 1024 hTrOps.modLimbs ["rnifs_rho"] tape0 progDet {}).2.forbHit) = true then
                    Pr{let r ← runTape0 tape0}[(r.1.1.isSome && !okPred r.1) = true] else 0) +
                  (wBlock 1024 (detTrackedEval 1024 hTrOps.modLimbs ["rnifs_rho"] tape0 progDet {}).2 +
                    if (detTrackedEval 1024 hTrOps.modLimbs ["rnifs_rho"] tape0 progDet {}).2.forbHit = true then
                      (1 : ℝ≥0∞) else 0) := le_add_self
            _ ≤ _ := le_add_self
        · have hfh_f : (detTrackedEval 1024 hTrOps.modLimbs ["rnifs_rho"] tape0 progDet {}).2.forbHit = false :=
            Bool.eq_false_iff.mpr hfh
          rcases hres : (evalDetPure (fun _ d => d) default progDet tape0).1 with
            _ | ⟨⟨U1', U2'⟩, ⟨r0, wOut0⟩, slots0⟩
          · have h0 : Pr{let r ← runTape0 tape0}[(r.1.1.isSome && !okPred r.1) = true] = 0 := by
              simp [runTape0, nifsFromDetView, hres]
            rw [h0]; exact zero_le
          · have hre := rnifs_evalDetPure_realized_eq (C := C) hTrOps ck shape wLen eLen prefix_ oaDet
              Q_full hQprog tape0 hlen0
            have hspec := rnifs_detEval_accept_spec (C := C) hTrOps ck shape wLen eLen prefix_ oaDet
              tape0 hres
            rcases hspec with ⟨_, _, _, _, _, _, _, _, _, _, _, _, hsq_spec⟩
            have hsc_eq := (hre.2.2.2.2.2 hres).2
            cases hsc : scanSqueeze hTrOps.modLimbs true
                (evalDetPure (fun _ d => d) default progDet tape0).2 slots0 with
            | none =>
                have hsc_tape : scanSqueeze hTrOps.modLimbs true tape0 slots0 = none := by
                  rwa [← hsc_eq]
                have hw_ge : (1 : ℝ≥0∞) ≤ wBlock 1024
                    (detTrackedEval 1024 hTrOps.modLimbs ["rnifs_rho"] tape0 progDet {}).2 := by
                  rw [hsc_tape] at hsq_spec
                  exact hsq_spec
                refine le_trans (prEvent_le_one _) (le_trans hw_ge ?_)
                calc
                  wBlock 1024 (detTrackedEval 1024 hTrOps.modLimbs ["rnifs_rho"] tape0 progDet {}).2
                      ≤ wBlock 1024 (detTrackedEval 1024 hTrOps.modLimbs ["rnifs_rho"] tape0 progDet {}).2 +
                          if (detTrackedEval 1024 hTrOps.modLimbs ["rnifs_rho"] tape0 progDet {}).2.forbHit = true then
                            (1 : ℝ≥0∞) else 0 := le_self_add
                  _ ≤ (if (rnifsCaseBPred (C := C) hTrOps ck shape wLen eLen prefix_ oaDet tape0 &&
                          !(detTrackedEval 1024 hTrOps.modLimbs ["rnifs_rho"] tape0 progDet {}).2.forbHit) = true then
                          Pr{let r ← runTape0 tape0}[(r.1.1.isSome && !okPred r.1) = true] else 0) +
                        (wBlock 1024 (detTrackedEval 1024 hTrOps.modLimbs ["rnifs_rho"] tape0 progDet {}).2 +
                          if (detTrackedEval 1024 hTrOps.modLimbs ["rnifs_rho"] tape0 progDet {}).2.forbHit = true then
                            (1 : ℝ≥0∞) else 0) := le_add_self
                  _ ≤ _ := le_add_self
            | some psc =>
                rcases psc with ⟨b_r0, b_e0, tail0⟩
                have hsc_tape : scanSqueeze hTrOps.modLimbs true tape0 slots0 = some (b_r0, b_e0, tail0) := by
                  rwa [← hsc_eq]
                rw [hsc_tape] at hsq_spec
                dsimp only at hsq_spec
                rcases hsq_spec with ⟨_, hbe_sz, _, _, _, hbr_lt_fn⟩
                have hbr_lt : b_r0 < b_e0 := hbr_lt_fn hfh_f
                have hbe_len : b_e0 < (evalDetPure (fun _ d => d) default progDet tape0).2.length := by
                  rw [hre.2.2.1]; exact hbe_sz
                have hst_prv_le : (detTrackedEval 1024 hTrOps.modLimbs ["rnifs_rho"] tape0 oaDet {}).2.realized.size ≤ Q :=
                  by simpa using detTrackedEval_realized_le 1024 hTrOps.modLimbs ["rnifs_rho"] tape0 oaDet Q hQoa {}
                by_cases hlt_prv : b_e0 <
                    (detTrackedEval 1024 hTrOps.modLimbs ["rnifs_rho"] tape0 oaDet {}).2.realized.size
                · have hbe_Q : b_e0 < Q := lt_of_lt_of_le hlt_prv hst_prv_le
                  let j : Fin Q := ⟨b_e0, hbe_Q⟩
                  have hAj : rnifsCaseAPred (C := C) hTrOps ck shape wLen eLen prefix_ oaDet j.val tape0 = true := by
                    dsimp only [rnifsCaseAPred]
                    dsimp only [progDet] at hres hsc
                    have hlen' : b_e0 < (evalDetPure (fun _ d => d) default
                        (rnifsProgDet (C := C) ck shape wLen eLen prefix_ trOps oaDet) tape0).2.length := hbe_len
                    rw [hres]
                    dsimp only
                    rw [hsc]
                    simp [j, hbr_lt, hlen', hlt_prv]
                  have hs1 := Finset.single_le_sum (f := fun j : Fin Q =>
                      if (rnifsCaseAPred (C := C) hTrOps ck shape wLen eLen prefix_ oaDet j.val tape0 &&
                          !(detTrackedEval 1024 hTrOps.modLimbs ["rnifs_rho"] tape0 progDet {}).2.forbHit) = true then
                        Pr{let r ← runTape0 tape0}[(r.1.1.isSome && !okPred r.1) = true]
                      else 0) (fun _ _ => zero_le) (Finset.mem_univ j)
                  simp only [hAj, hfh_f, Bool.not_false, Bool.and_true, ↓reduceIte] at hs1
                  simp only [hfh_f, Bool.not_false, Bool.and_true]
                  exact le_trans hs1 le_self_add
                · have hge_prv : (detTrackedEval 1024 hTrOps.modLimbs ["rnifs_rho"] tape0 oaDet {}).2.realized.size ≤ b_e0 :=
                    Nat.le_of_not_lt hlt_prv
                  have hB_t : rnifsCaseBPred (C := C) hTrOps ck shape wLen eLen prefix_ oaDet tape0 = true := by
                    dsimp only [rnifsCaseBPred]
                    dsimp only [progDet] at hres hsc
                    have hlen' : b_e0 < (evalDetPure (fun _ d => d) default
                        (rnifsProgDet (C := C) ck shape wLen eLen prefix_ trOps oaDet) tape0).2.length := hbe_len
                    rw [hres]
                    dsimp only
                    rw [hsc]
                    simp [hbr_lt, hlen', hge_prv]
                  simp only [hB_t, hfh_f, Bool.not_false, Bool.and_true, ↓reduceIte]
                  exact le_trans le_self_add le_add_self
      calc (∫⁻ tape0, Pr{let r ← runTape0 tape0}[(r.1.1.isSome && !okPred r.1) = true]
              ∂𝒟[sampleList (Ans := Digest32) Q_full])
          ≤ ∫⁻ tape0, ((∑ j : Fin Q,
              if (rnifsCaseAPred (C := C) hTrOps ck shape wLen eLen prefix_ oaDet j.val tape0 &&
                  !(detTrackedEval 1024 hTrOps.modLimbs ["rnifs_rho"] tape0 progDet {}).2.forbHit) = true then
                Pr{let r ← runTape0 tape0}[(r.1.1.isSome && !okPred r.1) = true]
              else 0) +
              ((if (rnifsCaseBPred (C := C) hTrOps ck shape wLen eLen prefix_ oaDet tape0 &&
                  !(detTrackedEval 1024 hTrOps.modLimbs ["rnifs_rho"] tape0 progDet {}).2.forbHit) = true then
                Pr{let r ← runTape0 tape0}[(r.1.1.isSome && !okPred r.1) = true]
              else 0) +
               (wBlock 1024 (detTrackedEval 1024 hTrOps.modLimbs ["rnifs_rho"] tape0 progDet {}).2 +
                if (detTrackedEval 1024 hTrOps.modLimbs ["rnifs_rho"] tape0 progDet {}).2.forbHit = true then
                  (1 : ℝ≥0∞)
                else 0))) ∂𝒟[sampleList (Ans := Digest32) Q_full] :=
            MeasureTheory.lintegral_mono_ae (evalDist.ae_of_forall_mem_support _ _
              MeasurableSet.of_discrete hpoint)
        _ = (∫⁻ tape0, ∑ j : Fin Q,
              if (rnifsCaseAPred (C := C) hTrOps ck shape wLen eLen prefix_ oaDet j.val tape0 &&
                  !(detTrackedEval 1024 hTrOps.modLimbs ["rnifs_rho"] tape0 progDet {}).2.forbHit) = true then
                Pr{let r ← runTape0 tape0}[(r.1.1.isSome && !okPred r.1) = true]
              else 0 ∂𝒟[sampleList (Ans := Digest32) Q_full]) +
            ((∫⁻ tape0,
              if (rnifsCaseBPred (C := C) hTrOps ck shape wLen eLen prefix_ oaDet tape0 &&
                  !(detTrackedEval 1024 hTrOps.modLimbs ["rnifs_rho"] tape0 progDet {}).2.forbHit) = true then
                Pr{let r ← runTape0 tape0}[(r.1.1.isSome && !okPred r.1) = true]
              else 0 ∂𝒟[sampleList (Ans := Digest32) Q_full]) +
             ((∫⁻ tape0, wBlock 1024 (detTrackedEval 1024 hTrOps.modLimbs ["rnifs_rho"] tape0 progDet {}).2
                ∂𝒟[sampleList (Ans := Digest32) Q_full]) +
              Pr{let tape ← sampleList (Ans := Digest32) Q_full}[
                (detTrackedEval 1024 hTrOps.modLimbs ["rnifs_rho"] tape progDet {}).2.forbHit = true])) := by
            rw [MeasureTheory.lintegral_add_left Measurable.of_discrete,
              MeasureTheory.lintegral_add_left Measurable.of_discrete,
              MeasureTheory.lintegral_add_left Measurable.of_discrete]
            congr 3
            rw [prEvent_eq_evalDist_of_discrete, ← MeasureTheory.lintegral_indicator_one MeasurableSet.of_discrete]
            refine MeasureTheory.lintegral_congr fun _ => ?_
            simp only [Set.indicator_apply, Pi.one_apply, Set.mem_ofPred_eq]
        _ ≤ (Q : ℝ≥0∞) * (2 / ↑(FieldModel.modulus F_scalar - 1)) +
            (2 / ↑(FieldModel.modulus F_scalar - 1) +
             (((Q : ℝ≥0∞) + 2) * squeezeTailBound +
              sha256BirthdayBound Q_full)) := by
            gcongr
            · exact hA.2
            · exact hB.2
        _ = rnifsROMError (FieldModel.modulus F_scalar) Q := by
            dsimp only [rnifsROMError, rnifsInteractiveError, Q_full]
            ring

private theorem generic_relaxedNIFS_rom_knowledge_soundness
    {F_scalar Comm Jac CK StdInst RelInst G : Type}
    [FieldModel F_scalar] [TranscriptField F_scalar] [AddCommGroup G]
    [C : LawfulCommitmentCurve F_scalar Comm Jac CK StdInst RelInst G]
    {trOps : ROTranscriptOps F_scalar Comm}
    (hTrOps : LawfulROTranscriptOps F_scalar Comm (C.ipaOps).affineIsOnCurve trOps)
    (ck : CK) (hKey : LawfulCommitmentKey (C := C) ck) (shape : R1CSShape F_scalar)
    (wLen eLen Q : Nat) (hlen : max wLen eLen ≤ (C.ckGens ck).size) (prefix_ : String)
    (instMod : Module F_scalar G) (hMod_inst : instMod = FieldModel.moduleOfOrderDvd hKey.order_dvd)
    (prover : OracleComp (unifSpec + Sha256ROSpec)
      (ROTranscript × RelInst × RelaxedNIFSProof RelInst Comm × RelaxedR1CSWitness F_scalar))
    (hQ : IsROQueryBound prover Q) :
    let hPos : 1 < FieldModel.modulus F_scalar :=
      lt_trans (by decide : 1 < 2 ^ 254) hTrOps.two_pow_254_lt_mod
    let rewinder := rnifsRewinder (F_scalar := F_scalar) hTrOps.modLimbs (FieldModel.modulus F_scalar) hPos wLen eLen Q
    let progFull := rnifsProgFull (C := C) ck shape wLen eLen prefix_ trOps prover
    Rewinding.expectedCalls (runROMExtractionExperiment (fun _ a => a) progFull rewinder) ≤
      6 * (Q + 1 : ℝ≥0∞) ∧
    Pr{let x ← (simulateQ
        ((QueryImpl.ofLift unifSpec (StateT Sha256ROSpec.QueryCache ProbComp)) +
          Sha256ROSpec.randomOracle) progFull).run' ∅}[x.isSome] ≤
      rnifsROMError (FieldModel.modulus F_scalar) Q +
      Pr{let ok ← do
           let ((full?, out?), _) ← runROMExtractionExperiment (fun _ a => a) progFull rewinder
           pure (match full?, out? with
             | some (U1, U2), some (.inl (W1, W2)) =>
                 (Classical.propDecidable
                   (@CommitmentModel.SatRelaxedAt F_scalar Comm Jac CK StdInst RelInst G _ _ _ C wLen eLen shape ck U1 W1 ∧
                    @CommitmentModel.SatRelaxedAt F_scalar Comm Jac CK StdInst RelInst G _ _ _ C wLen eLen shape ck U2 W2)).decide
             | some _, some (.inr coeffs) =>
                 (Classical.propDecidable (coeffs ≠ 0 ∧
                   DiscreteLogRelation.representationEval (pedersenBasis ck (max wLen eLen) hlen) coeffs = 0)).decide
             | _, _ => false)}[ok = true] := by
  intro hPos rewinder progFull
  let okPred := rnifsOkPred (C := C) ck shape wLen eLen hlen instMod
  let : MeasurableSpace ((Option (RelInst × RelInst) × Option ((RelaxedR1CSWitness F_scalar × RelaxedR1CSWitness F_scalar) ⊕ (Option (Fin (max wLen eLen)) → F_scalar))) × Nat) := ⊤
  have hBound_core : ∀ (cc : IndexedUnifSpec.QueryCache),
      let progDet := freezeCoins (tapeOfCache cc) progFull (fun _ => 0)
      Rewinding.expectedCalls (runDetROMExtractionExperiment (fun _ a => a) progDet rewinder) ≤
        6 * (Q + 1 : ℝ≥0∞) ∧
      Pr{let r ← runDetROMExtractionExperiment (fun _ a => a) progDet rewinder}[
          (r.1.1.isSome && !okPred r.1) = true] ≤
        rnifsROMError (FieldModel.modulus F_scalar) Q := by
    intro cc progDet
    let tape := tapeOfCache cc
    let oaDet := freezeCoins tape prover (fun _ => 0)
    have hQoa : OracleComp.IsTotalQueryBound oaDet Q :=
      isTotalQueryBound_freezeCoins tape prover (fun _ => 0) Q hQ
    have hprog_eq : progDet = rnifsProgDet (C := C) ck shape wLen eLen prefix_ trOps oaDet :=
      freezeCoins_rnifsProgFull (C := C) ck shape wLen eLen prefix_ trOps prover tape (fun _ => 0)
    rw [hprog_eq]
    exact rnifs_det_bounds (C := C) hTrOps ck hKey shape wLen eLen Q hlen prefix_ instMod hMod_inst oaDet hQoa
  have hfreeze := evalDistEq_runROMExtractionExperiment_freezeCoins
    (fun (_ : Sha256ROSpec.Domain) (a : Digest32) => a) progFull rewinder
  refine ⟨?_, ?_⟩
  · rw [Rewinding.expectedCalls_eq_of_evalDistEq hfreeze]
    exact expectedCalls_bind_le_of_forall _ _ (6 * (Q + 1 : ℝ≥0∞)) fun cc _ => (hBound_core cc).1
  · have hmarg := runROMExtractionExperiment_reference_marginal
      (fun (_ : Sha256ROSpec.Domain) (a : Digest32) => a)
      (fun _ => by rw [id_map']) progFull rewinder
    have haccept_eq :
        Pr{let x ← (simulateQ
            ((QueryImpl.ofLift unifSpec (StateT Sha256ROSpec.QueryCache ProbComp)) +
              Sha256ROSpec.randomOracle) progFull).run' ∅}[x.isSome] =
          Pr{let r ← runROMExtractionExperiment (fun _ a => a) progFull rewinder}[r.1.1.isSome] := by
      have h1 := hmarg.prEvent_eq (fun o => o.isSome = true)
      rw [prEvent_map, prEvent_map] at h1
      refine Eq.trans ?_ h1.symm
      exact _root_.prEvent_congr _ _ _ fun x => by simp [Option.isSome_map]
    have hbad_full :
        Pr{let r ← runROMExtractionExperiment (fun _ a => a) progFull rewinder}[
            (r.1.1.isSome && !okPred r.1) = true] ≤
          rnifsROMError (FieldModel.modulus F_scalar) Q := by
      rw [hfreeze.prEvent_eq]
      exact prEvent_bind_le_of_forall _ _ _ _ fun cc _ => (hBound_core cc).2
    calc Pr{let x ← (simulateQ
            ((QueryImpl.ofLift unifSpec (StateT Sha256ROSpec.QueryCache ProbComp)) +
              Sha256ROSpec.randomOracle) progFull).run' ∅}[x.isSome]
        = Pr{let r ← runROMExtractionExperiment (fun _ a => a) progFull rewinder}[r.1.1.isSome] :=
            haccept_eq
      _ ≤ Pr{let r ← runROMExtractionExperiment (fun _ a => a) progFull rewinder}[
              (r.1.1.isSome && !okPred r.1) = true] +
            Pr{let r ← runROMExtractionExperiment (fun _ a => a) progFull rewinder}[
              okPred r.1 = true] :=
            prEvent_le_and_not_add (runROMExtractionExperiment (fun _ a => a) progFull rewinder)
              (fun r => r.1.1.isSome) (fun r => okPred r.1)
      _ ≤ rnifsROMError (FieldModel.modulus F_scalar) Q + _ := by
            gcongr
            refine le_of_eq ?_
            rw [map_eq_bind_pure_comp]
            refine congrArg prEvent (bind_congr fun ⟨⟨full?, out?⟩, _⟩ => ?_)
            simp only [Function.comp_def, okPred, rnifsOkPred]
            rcases full? with _ | ⟨U1, U2⟩ <;> rcases out? with _ | ⟨⟨W1, W2⟩ | coeffs⟩ <;> rfl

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
  refine ⟨rnifsRewinder (F_scalar := VestaFp) Pasta.qLimbs Pasta.q (by decide) wLen eLen Q, ?_⟩
  intro ck hPed hlen prover hQ progFull
  let : Module VestaFp Pallas.PallasCurve := FieldModel.moduleOfOrderDvd hPed.order_dvd
  have hres := generic_relaxedNIFS_rom_knowledge_soundness
    (F_scalar := VestaFp) (C := Pallas.instLawfulCommitmentCurvePallas)
    lawfulVestaROTranscriptOps ck hPed shape wLen eLen Q hlen "Pallas"
    (FieldModel.moduleOfOrderDvd hPed.order_dvd) rfl prover hQ
  have hrew_eq :
      rnifsRewinder (F_scalar := VestaFp) lawfulVestaROTranscriptOps.modLimbs
        (FieldModel.modulus VestaFp)
        (lt_trans (by decide : 1 < 2 ^ 254) lawfulVestaROTranscriptOps.two_pow_254_lt_mod)
        wLen eLen Q =
      rnifsRewinder (F_scalar := VestaFp) Pasta.qLimbs Pasta.q (by decide) wLen eLen Q := rfl
  have herr_eq : rnifsROMError (FieldModel.modulus VestaFp) Q = rnifsROMError Pasta.q Q := rfl
  dsimp only at hres
  rw [hrew_eq, herr_eq] at hres
  have hprog_eq :
      progFull =
      rnifsProgFull (C := Pallas.instLawfulCommitmentCurvePallas) ck shape wLen eLen "Pallas"
        vestaROTranscriptOps prover := by
    dsimp only [progFull, rnifsProgFull]
    refine bind_congr fun ⟨tr0, U1, prf, wStar⟩ => ?_
    refine ite_congr rfl (fun _ => rfl) fun _ => ?_
    refine bind_congr fun ⟨⟨ver, rho⟩, forkQs⟩ => ?_
    cases ver <;> rfl
  rw [hprog_eq]
  refine ⟨hres.1, hres.2.trans_eq ?_⟩
  refine congrArg (rnifsROMError Pasta.q Q + ·) ?_
  refine congrArg prEvent (bind_congr fun ⟨⟨full?, out?⟩, _⟩ => ?_)
  simp only [pure_bind]
  rcases full? with _ | ⟨U1, U2⟩ <;> rcases out? with _ | ⟨⟨W1, W2⟩ | coeffs⟩ <;> rfl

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
  refine ⟨rnifsRewinder (F_scalar := PallasFp) Pasta.pLimbs Pasta.p (by decide) wLen eLen Q, ?_⟩
  intro ck hPed hlen prover hQ progFull
  let : Module PallasFp Vesta.VestaCurve := FieldModel.moduleOfOrderDvd hPed.order_dvd
  have hres := generic_relaxedNIFS_rom_knowledge_soundness
    (F_scalar := PallasFp) (C := Vesta.instLawfulCommitmentCurveVesta)
    lawfulPallasROTranscriptOps ck hPed shape wLen eLen Q hlen "Vesta"
    (FieldModel.moduleOfOrderDvd hPed.order_dvd) rfl prover hQ
  have hrew_eq :
      rnifsRewinder (F_scalar := PallasFp) lawfulPallasROTranscriptOps.modLimbs
        (FieldModel.modulus PallasFp)
        (lt_trans (by decide : 1 < 2 ^ 254) lawfulPallasROTranscriptOps.two_pow_254_lt_mod)
        wLen eLen Q =
      rnifsRewinder (F_scalar := PallasFp) Pasta.pLimbs Pasta.p (by decide) wLen eLen Q := rfl
  have herr_eq : rnifsROMError (FieldModel.modulus PallasFp) Q = rnifsROMError Pasta.p Q := rfl
  dsimp only at hres
  rw [hrew_eq, herr_eq] at hres
  have hprog_eq :
      progFull =
      rnifsProgFull (C := Vesta.instLawfulCommitmentCurveVesta) ck shape wLen eLen "Vesta"
        pallasROTranscriptOps prover := by
    dsimp only [progFull, rnifsProgFull]
    refine bind_congr fun ⟨tr0, U1, prf, wStar⟩ => ?_
    refine ite_congr rfl (fun _ => rfl) fun _ => ?_
    refine bind_congr fun ⟨⟨ver, rho⟩, forkQs⟩ => ?_
    cases ver <;> rfl
  rw [hprog_eq]
  refine ⟨hres.1, hres.2.trans_eq ?_⟩
  refine congrArg (rnifsROMError Pasta.p Q + ·) ?_
  refine congrArg prEvent (bind_congr fun ⟨⟨full?, out?⟩, _⟩ => ?_)
  simp only [pure_bind]
  rcases full? with _ | ⟨U1, U2⟩ <;> rcases out? with _ | ⟨⟨W1, W2⟩ | coeffs⟩ <;> rfl

/-! ### Adaptive ROM Knowledge Soundness of `IPACore` (`Pallas` & `Vesta`) -/

private lemma stage4SeedDecided_of_ipaSeedDecidedProp
    (modLimbs : Limbs4) (nonZero : Bool)
    (cache : Sha256ROSpec.QueryCache) (seed : Digest32)
    (hProp : ipaSeedDecidedProp modLimbs nonZero cache seed) :
    stage4SeedDecided modLimbs nonZero cache seed = true := by
  have hAux : ∀ (m n : Nat), transcriptSqueezeMaxAttempts - n = m →
      n ≤ transcriptSqueezeMaxAttempts →
      (∀ i < n, ∃ d,
        cache (encodeExpandQueryBytes transcriptExpandDomainTag seed i.toUInt64) = some d ∧
        digestAccepted modLimbs nonZero d = false) →
      stage4KeysDecided modLimbs nonZero cache
        (((List.range transcriptSqueezeMaxAttempts).drop n).map fun i =>
          encodeExpandQueryBytes transcriptExpandDomainTag seed i.toUInt64) = true := by
    intro m
    induction m with
    | zero =>
        intro n hmn hle _
        have hEq : n = transcriptSqueezeMaxAttempts := by omega
        subst hEq
        have hNil : (List.range transcriptSqueezeMaxAttempts).drop transcriptSqueezeMaxAttempts = [] := by
          simp
        rw [hNil, List.map_nil]
        rfl
    | succ m ih =>
        intro n hmn hle hPrev
        have hlt : n < transcriptSqueezeMaxAttempts := by omega
        have hDrop : (List.range transcriptSqueezeMaxAttempts).drop n =
            n :: (List.range transcriptSqueezeMaxAttempts).drop (n + 1) := by
          rw [List.drop_eq_getElem_cons (by simp [hlt])]
          simp
        rw [hDrop, List.map_cons, stage4KeysDecided]
        have hSome := hProp n hlt hPrev
        cases hC : cache (encodeExpandQueryBytes transcriptExpandDomainTag seed n.toUInt64) with
        | none => simp [hC] at hSome
        | some d =>
            dsimp only
            cases hAcc : digestAccepted modLimbs nonZero d with
            | true => rfl
            | false =>
                simp only [Bool.false_eq_true, ↓reduceIte]
                refine ih (n + 1) (by omega) (by omega) fun i hi => ?_
                by_cases hin : i < n
                · exact hPrev i hin
                · have hieq : i = n := by omega
                  subst hieq
                  exact ⟨d, hC, hAcc⟩
  simpa [stage4SeedDecided, stage4ExpandKeys] using
    hAux transcriptSqueezeMaxAttempts 0 (by omega) (Nat.zero_le _) (fun _ h => by omega)

private def ipaProgFull {F Comm Jac CK StdInst RelInst G : Type}
    [FieldModel F] [TranscriptField F] [AddCommGroup G]
    [C : LawfulCommitmentCurve F Comm Jac CK StdInst RelInst G]
    (trOps : ROTranscriptOps F Comm) (side : String)
    (deriveU? : Option Comm) (ck : CK) (k : Nat)
    (prover : OracleComp (unifSpec + Sha256ROSpec)
      (ROTranscript × Comm × Array F × F × IPAProof Comm F)) :
    OracleComp (unifSpec + Sha256ROSpec)
      (Option ((Comm × Array F × F) × (Array F × F × IPAProof Unit F) × List ByteArray)) := do
  let (tr0, comm, rPoint, vEval, prf) ← prover
  if rPoint.size != k then return none
  let (ver, forkQs) ← withVerifierForkQueries (romVerifyIPA C.ipaOps trOps side deriveU?
    (C.ckGens ck).size (C.ckH ck) (C.commitChecked ck) tr0 comm rPoint vEval prf)
  return if ver.isOk
    then some ((comm, rPoint, vEval), (rPoint, vEval, eraseIPAProof prf), forkQs)
    else none

private lemma freezeCoins_ipaProgFull {F Comm Jac CK StdInst RelInst G : Type}
    [FieldModel F] [TranscriptField F] [AddCommGroup G]
    [C : LawfulCommitmentCurve F Comm Jac CK StdInst RelInst G]
    (trOps : ROTranscriptOps F Comm) (side : String)
    (deriveU? : Option Comm) (ck : CK) (k : Nat)
    (prover : OracleComp (unifSpec + Sha256ROSpec)
      (ROTranscript × Comm × Array F × F × IPAProof Comm F))
    (tape : (p : Nat × Nat) → Fin (p.1 + 1)) (ctr : Nat → Nat) :
    freezeCoins tape (ipaProgFull (C := C) trOps side deriveU? ck k prover) ctr =
      ipaProgDet (C := C) trOps side deriveU? ck k (freezeCoins tape prover ctr) := by
  dsimp only [ipaProgFull, ipaProgDet]
  rw [freezeCoins_bind_pureRO]
  · congr 1; funext ⟨tr0, comm, rPoint, vEval, prf⟩
    dsimp only [ipaVerifDet]
    by_cases hsz : (rPoint.size != k) = true
    · simp [hsz, freezeCoins_pure]
    · simp only [hsz, Bool.false_eq_true, ↓reduceIte]
      rw [freezeCoins_bind_pureRO]
      · rw [freezeCoins_withVerifierForkQueries]
        rfl
      · intro ⟨ver, forkQs⟩ c1 c2
        simp [freezeCoins_pure]
  · intro ⟨tr0, comm, rPoint, vEval, prf⟩ c1 c2
    by_cases hsz : (rPoint.size != k) = true
    · simp [hsz, freezeCoins_pure]
    · simp only [hsz, Bool.false_eq_true, ↓reduceIte]
      rw [freezeCoins_bind_pureRO _ _ _ _ c1, freezeCoins_bind_pureRO _ _ _ _ c2]
      · simp only [freezeCoins_withVerifierForkQueries]
        rfl
      · intro ⟨ver, forkQs⟩ d1 d2; simp [freezeCoins_pure]
      · intro ⟨ver, forkQs⟩ d1 d2; simp [freezeCoins_pure]

private noncomputable def ipaOkPred {F Comm Jac CK StdInst RelInst G : Type}
    [FieldModel F] [TranscriptField F] [AddCommGroup G]
    [C : LawfulCommitmentCurve F Comm Jac CK StdInst RelInst G]
    (ck : CK) (uIpa : Comm) (k : Nat) (hlen : 2 ^ k ≤ (C.ckGens ck).size)
    (_instMod : Module F G) :
    Option (Comm × Array F × F) ×
      Option ((Array F × F) ⊕ (Option (Fin (2 ^ k)) ⊕ Unit → F)) → Bool
  | (some (comm, rPoint, vEval), some (.inl (a, rA))) =>
      (Classical.propDecidable
        (a.size = 2 ^ k ∧
         comm = C.commitBlindedAffine ck a rA ∧
         vEval = MLE.innerProd a (EqPoly.evals rPoint))).decide
  | (some _, some (.inr coeffs)) =>
      (Classical.propDecidable
        (coeffs ≠ 0 ∧
         DiscreteLogRelation.representationEval
           (ipaBasis (F := F) (G := G) (C := C) ck uIpa (2 ^ k) hlen) coeffs = 0)).decide
  | _ => false

private lemma ipa_stage4TraceHyp {F Comm Jac CK StdInst RelInst G : Type}
    [FieldModel F] [Fintype F] [TranscriptField F] [AddCommGroup G]
    [C : LawfulCommitmentCurve F Comm Jac CK StdInst RelInst G]
    {trOps : ROTranscriptOps F Comm}
    (hTrOps : LawfulROTranscriptOps F Comm C.ipaOps.affineIsOnCurve trOps)
    (h3 : 3 * (FieldModel.modulus F - 1) ≤ 2 ^ 256)
    (side : String) (uIpa : Comm) (ck : CK)
    {k Q : Nat} (hk1 : 1 ≤ k) (hk62 : k ≤ 62)
    (hSmall : ¬ 182 * 2 ^ 121 ≤ Q + (k + 3) * (1 + transcriptSqueezeMaxAttempts))
    (detProver : OracleComp Sha256ROSpec (ROTranscript × Comm × Array F × F × IPAProof Comm F))
    (hQ : detProver.IsTotalQueryBound Q) :
    Stage4TraceHyp hTrOps.modLimbs hTrOps.ofCanonical hTrOps.fallbackZero hTrOps.fallbackOne
      detProver (ipaVerifDet (C := C) trOps side (some uIpa) ck k)
      (ipaDecodeStage4 k hTrOps.modLimbs hTrOps.ofCanonical hTrOps.fallbackZero hTrOps.fallbackOne)
      Q (Q + (k + 2) * (1 + transcriptSqueezeMaxAttempts)) := by
  set N_max := Q + (k + 2) * (1 + transcriptSqueezeMaxAttempts)
  set progDet := ipaProgDet (C := C) trOps side (some uIpa) ck k detProver
  have hQG : progDet.IsTotalQueryBound N_max :=
    isTotalQueryBound_ipaProgDet hTrOps side (some uIpa) ck detProver hQ
  have hLenLe : ∀ (ω : List Digest32) (v : Stage4View (Array F × F × IPAProof Unit F)),
      ω.length = N_max → runView progDet ω = some v → v.2.2.length ≤ ω.length := by
    intro ω v hLen hRun
    have hInv := detEval_invariants (fun _ d => d) default ω progDet N_max hQG
      ∅ (fun _ => none) #[] (by simp [hLen]) (by simp) (fun _ _ h => by cases h)
    dsimp only [runView, evalDetPure] at hRun
    cases h1 : (detEval (fun _ d => d) default ω progDet ∅ (fun _ => none) #[]).1 with
    | none => simp [h1] at hRun
    | some triple =>
        rcases triple with ⟨full, proj, forkQs⟩
        simp only [h1, Option.map_some, Option.some.injEq] at hRun
        rw [← hRun]
        have hSz : (detEval (fun _ d => d) default ω progDet ∅ (fun _ => none) #[]).2.2.2.size ≤ N_max := by
          simpa using hInv.2.1
        simpa [hLen] using hSz
  exact {
    hMod := hTrOps.modLimbs_toNat
    hof := hTrOps.ofCanonical_eq
    hBound := hTrOps.modLimbs_toNat ▸ hTrOps.modLimbs_lt
    h254 := hTrOps.two_pow_254_lt_mod
    h3 := h3
    hk1 := hk1
    hk62 := hk62
    hQ := hQ
    hQG := hQG
    hQle := by omega
    hNmax := by
      dsimp only [N_max, transcriptSqueezeMaxAttempts] at hSmall ⊢
      omega
    hGap := by
      have hpow : 64 * 1025 ≤ 2 ^ 121 := by norm_num
      dsimp only [N_max, transcriptSqueezeMaxAttempts]
      nlinarith
    hUniqW := ipa_slotUniqueAfterProver_w hTrOps side uIpa ck hk1 detProver
    hUniqC := ipa_slotUniqueAfterProver_c hTrOps side uIpa ck hk1 detProver
    hUniqU := ipa_slotUniqueAfterProver_u hTrOps side uIpa ck hk1 detProver
    hKeyC := ipa_keyMultiplicityBound_c hTrOps side uIpa ck hk1 detProver
    hKeyU := ipa_keyMultiplicityBound_u hTrOps side uIpa ck hk1 detProver
    hKeyAllU := ipa_keyMultiplicityBound_allU hTrOps side uIpa ck hk1 detProver
    hTrace := by
      intro ω v hLen hRun
      obtain ⟨tr⟩ := ipaProgDet_accept_trace hTrOps side uIpa ck hk1 detProver ω v hRun
      have hVle : v.2.2.length ≤ ω.length := hLenLe ω v hLen hRun
      have hDecSeed := ipa_trace_seed_decided hk1 tr
      have hNotExp := ipa_runPrefix_not_expand_of_accept hTrOps side uIpa ck hk1 detProver ω v hRun tr.sp tr.decode_eq
      refine ⟨tr.sp, tr.decode_eq, tr.sp_fields.2.2.2.1 ▸ tr.rPoint_size, tr.w_ne, tr.us_ne,
        tr.wSlot_lt, tr.uSlots_lt, tr.cSlot_lt, ?_, ?_, ?_⟩
      · intro _
        refine ⟨?_, stage4SeedDecided_of_ipaSeedDecidedProp _ _ _ _ hDecSeed.1, ?_⟩
        · have hw1 := tr.w_firstAcc.1
          dsimp only [ipaProgDet] at hw1
          rw [hw1]
          unfold stage4DecodeSeed stage4ExpandKeys
          cases firstAcceptedDigest hTrOps.modLimbs true
            (((List.range transcriptSqueezeMaxAttempts).map fun i =>
              encodeExpandQueryBytes transcriptExpandDomainTag (ω.getD tr.sp.wSlot default) i.toUInt64).map fun q =>
              ((detEval (fun _ d => d) default ω (detProver >>= ipaVerifDet (C := C) trOps side (some uIpa) ck k)
                ∅ (fun _ => none) #[]).2.1 q).getD default) <;> rfl
        · intro q k' c' b' r' hRP
          obtain ⟨q0, k0, c0, b0, r0, hRP0, hNE0⟩ := hNotExp.1 (lt_of_lt_of_le tr.wSlot_lt hVle)
          have hEq := Sum.inr.inj (hRP.symm.trans hRP0)
          have hqEq : q = q0 := congrArg (fun p => p.1) hEq
          exact hqEq ▸ hNE0
      · intro j _
        refine ⟨?_, stage4SeedDecided_of_ipaSeedDecidedProp _ _ _ _ (hDecSeed.2.1 j), ?_⟩
        · have hu1 := (tr.u_firstAcc j).1
          dsimp only [ipaProgDet] at hu1
          rw [hu1]
          unfold stage4DecodeSeed stage4ExpandKeys
          cases firstAcceptedDigest hTrOps.modLimbs true
            (((List.range transcriptSqueezeMaxAttempts).map fun i =>
              encodeExpandQueryBytes transcriptExpandDomainTag (ω.getD (tr.sp.uSlots j) default) i.toUInt64).map fun q =>
              ((detEval (fun _ d => d) default ω (detProver >>= ipaVerifDet (C := C) trOps side (some uIpa) ck k)
                ∅ (fun _ => none) #[]).2.1 q).getD default) <;> rfl
        · intro q k' c' b' r' hRP
          obtain ⟨q0, k0, c0, b0, r0, hRP0, hNE0⟩ := hNotExp.2.1 j (lt_of_lt_of_le (tr.uSlots_lt j) hVle)
          have hEq := Sum.inr.inj (hRP.symm.trans hRP0)
          have hqEq : q = q0 := congrArg (fun p => p.1) hEq
          exact hqEq ▸ hNE0
      · intro _
        refine ⟨?_, stage4SeedDecided_of_ipaSeedDecidedProp _ _ _ _ hDecSeed.2.2, ?_⟩
        · have hc1 := tr.c_firstAcc.1
          dsimp only [ipaProgDet] at hc1
          rw [hc1]
          unfold stage4DecodeSeed stage4ExpandKeys
          cases firstAcceptedDigest hTrOps.modLimbs false
            (((List.range transcriptSqueezeMaxAttempts).map fun i =>
              encodeExpandQueryBytes transcriptExpandDomainTag (ω.getD tr.sp.cSlot default) i.toUInt64).map fun q =>
              ((detEval (fun _ d => d) default ω (detProver >>= ipaVerifDet (C := C) trOps side (some uIpa) ck k)
                ∅ (fun _ => none) #[]).2.1 q).getD default) <;> rfl
        · intro q k' c' b' r' hRP
          obtain ⟨q0, k0, c0, b0, r0, hRP0, hNE0⟩ := hNotExp.2.2 (lt_of_lt_of_le tr.cSlot_lt hVle)
          have hEq := Sum.inr.inj (hRP.symm.trans hRP0)
          have hqEq : q = q0 := congrArg (fun p => p.1) hEq
          exact hqEq ▸ hNE0
    hWFixed := by
      intro b pref tail1 tail2 v1 v2 sp1 sp2 hPrefLen hRun1 hOk1 hDec1 hRun2 hOk2 hDec2
      obtain ⟨tr1⟩ := ipaProgDet_accept_trace hTrOps side uIpa ck hk1 detProver (pref ++ tail1) v1 hRun1
      obtain ⟨tr2⟩ := ipaProgDet_accept_trace hTrOps side uIpa ck hk1 detProver (pref ++ tail2) v2 hRun2
      have hsp1 : sp1 = tr1.sp := Option.some.inj (hDec1.symm.trans tr1.decode_eq)
      have hsp2 : sp2 = tr2.sp := Option.some.inj (hDec2.symm.trans tr2.decode_eq)
      subst hsp1 hsp2
      dsimp only [stage4OkW] at hOk1 hOk2
      rw [tr1.decode_eq] at hOk1; rw [tr2.decode_eq] at hOk2
      have hb1 : tr1.sp.wSlot = b := by
        simpa [Bool.and_eq_true, beq_iff_eq] using (Bool.and_eq_true _ _).mp hOk1 |>.1
      have hb2 : tr2.sp.wSlot = b := by
        simpa [Bool.and_eq_true, beq_iff_eq] using (Bool.and_eq_true _ _).mp hOk2 |>.1
      have hagree : ∀ t < b, (pref ++ tail1).getD t default = (pref ++ tail2).getD t default := by
        intro t ht
        have htP : t < pref.length := hPrefLen.symm ▸ ht
        simp [List.getD_eq_getElem?_getD, List.getElem?_append_left htP]
      obtain ⟨_, hrEq, hvEq⟩ := ipa_wSlot_agree_statement tr1 tr2 hagree hb1 hb2
      refine ⟨by rw [tr1.sp_fields.2.2.2.1, tr2.sp_fields.2.2.2.1, hrEq], ?_⟩
      rw [tr1.sp_fields.2.2.2.2.1, tr2.sp_fields.2.2.2.2.1,
        tr1.sp_fields.2.2.2.2.2.1, tr2.sp_fields.2.2.2.2.2.1, hvEq, mul_zero, mul_zero]
    hVerifOrderU := by
      intro ω v sp j hj hLen hRun hDec hInc hqp q k' cPre0 bPre0 rPre0 hRP
      obtain ⟨tr⟩ := ipaProgDet_accept_trace hTrOps side uIpa ck hk1 detProver ω v hRun
      have hsp : sp = tr.sp := Option.some.inj (hDec.symm.trans tr.decode_eq)
      subst hsp
      have hltLen : tr.sp.uSlots ⟨j.val + 1, hj⟩ < ω.length :=
        lt_of_lt_of_le (tr.uSlots_lt ⟨j.val + 1, hj⟩) (hLenLe ω v hLen hRun)
      exact stage4SeedDecided_of_ipaSeedDecidedProp _ _ _ _
        (ipa_verifOrderU_decided hk1 tr j hj hInc hqp hltLen hRP)
  }

private lemma ipa_det_bounds {F Comm Jac CK StdInst RelInst G : Type}
    [FieldModel F] [Fintype F] [TranscriptField F] [AddCommGroup G]
    [C : LawfulCommitmentCurve F Comm Jac CK StdInst RelInst G]
    {trOps : ROTranscriptOps F Comm}
    (hTrOps : LawfulROTranscriptOps F Comm C.ipaOps.affineIsOnCurve trOps)
    (h3 : 3 * (FieldModel.modulus F - 1) ≤ 2 ^ 256)
    (side : String) (uIpa : Comm) (ck : CK) (hKey : LawfulCommitmentKey (C := C) ck)
    {k Q : Nat} (hk1 : 1 ≤ k) (hk62 : k ≤ 62) (hlen : 2 ^ k ≤ (C.ckGens ck).size)
    (instMod : Module F G) (hMod_inst : instMod = FieldModel.moduleOfOrderDvd hKey.order_dvd)
    (detProver : OracleComp Sha256ROSpec (ROTranscript × Comm × Array F × F × IPAProof Comm F))
    (hQ : detProver.IsTotalQueryBound Q) :
    let progDet := ipaProgDet (C := C) trOps side (some uIpa) ck k detProver
    let rewinder := ipaRewinder k Q (FieldModel.modulus F) hTrOps.modLimbs hTrOps.ofCanonical
      hTrOps.fallbackZero hTrOps.fallbackOne
    let okPred := ipaOkPred (C := C) ck uIpa k hlen instMod
    Rewinding.expectedCalls (runDetROMExtractionExperiment (fun _ d => d) progDet rewinder) ≤
      5 * (Q + 1 : ℝ≥0∞) * (5 : ℝ≥0∞) ^ k ∧
    Pr{let r ← runDetROMExtractionExperiment (fun _ d => d) progDet rewinder}[
        (r.1.1.isSome && !okPred r.1) = true] ≤
      ipaROMError (FieldModel.modulus F) k Q := by
  intro progDet rewinder okPred
  refine ⟨ipa_expectedCalls_le hTrOps side uIpa ck hk1 hk62 detProver hQ, ?_⟩
  by_cases hLarge : 182 * 2 ^ 121 ≤ Q + (k + 3) * (1 + transcriptSqueezeMaxAttempts)
  · have hGe1 := sha256BirthdayBound_ge_one_of_ge hLarge
    calc Pr{let r ← runDetROMExtractionExperiment (fun _ d => d) progDet rewinder}[
            (r.1.1.isSome && !okPred r.1) = true]
        ≤ 1 := prEvent_le_one _
      _ ≤ sha256BirthdayBound (Q + (k + 3) * (1 + transcriptSqueezeMaxAttempts)) := hGe1
      _ ≤ ipaROMError (FieldModel.modulus F) k Q := by
            dsimp only [ipaROMError]; exact le_add_self
  · set N_max := Q + (k + 2) * (1 + transcriptSqueezeMaxAttempts)
    set decode := ipaDecodeStage4 k hTrOps.modLimbs hTrOps.ofCanonical hTrOps.fallbackZero hTrOps.fallbackOne
    have hQG : progDet.IsTotalQueryBound N_max :=
      isTotalQueryBound_ipaProgDet hTrOps side (some uIpa) ck detProver hQ
    have hEq := runDetROMExtractionExperiment_evalDistEq_evalPureRew progDet hQG rewinder
    rw [hEq.prEvent_eq]
    let : MeasurableSpace (List Digest32) := ⊤
    let : MeasurableSpace (Option (Stage4Out F (2 ^ k)) × Nat) := ⊤
    rw [prEvent_bind_eq_lintegral]
    swap
    · exact Measurable.of_discrete
    have hH := ipa_stage4TraceHyp hTrOps h3 side uIpa ck hk1 hk62 hLarge detProver hQ
    have hStage4 := stage4SolveW_fail_le hH (FieldModel.modulus F - 1) le_rfl
    have hForb := ipa_forbHit_le hTrOps side (some uIpa) ck (k := k) detProver hQ
    have hArith := ipa_error_arith hTrOps.two_pow_254_lt_mod h3 hk1 hk62 (Q := Q)
    refine (MeasureTheory.lintegral_mono_ae
      (evalDist.ae_of_forall_mem_support _ _ MeasurableSet.of_discrete fun ω hωSup => ?_)).trans
      (show (∫⁻ ω, ((if (ratchetTrackEval ["ipa_u_scale"] ω progDet {}).2.forbHit = true then (1 : ℝ≥0∞) else 0) +
          (match runView progDet ω with
           | none => 0
           | some v0 =>
               match decode v0 with
               | none => 0
               | some sp0 =>
                   if listStrictlyInc sp0.slotsThroughC = true then
                     Pr{let x ← evalPureRew progDet N_max (stage4SolveW decode (FieldModel.modulus F - 1) v0)}[x.1 = none]
                   else 0)) ∂𝒟[sampleList (Ans := Digest32) N_max]) ≤
        ipaROMError (FieldModel.modulus F) k Q from ?_)
    · have hLen0 : ω.length = N_max := length_of_mem_support_sampleList _ _ hωSup
      cases hDet : evalDetPure (fun _ d => d) default progDet ω with
      | mk initOpt ans0 =>
          cases initOpt with
          | none =>
              simp only [prEvent_pure, Option.isSome_none, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
              exact zero_le
          | some triple =>
              rcases triple with ⟨full0, proj0, slots0⟩
              let v0 : Stage4View (Array F × F × IPAProof Unit F) := (proj0, slots0, ans0)
              have hRun0 : runView progDet ω = some v0 := by
                simp only [runView, hDet, Option.map_some]; rfl
              obtain ⟨tr0⟩ := ipaProgDet_accept_trace hTrOps side uIpa ck hk1 detProver ω v0 hRun0
              have hFullEq : full0 = (tr0.comm, tr0.rPoint, tr0.vEval) := by
                have h1 : some (full0, proj0, slots0) = some ((tr0.comm, tr0.rPoint, tr0.vEval), v0.1, v0.2.1) := by
                  have h1' : (evalDetPure (fun _ d => d) default progDet ω).1 = some (full0, proj0, slots0) :=
                    congrArg Prod.fst hDet
                  exact h1'.symm.trans tr0.full_eq
                exact (Prod.mk.inj (Option.some.inj h1)).1
              by_cases hfh : (ratchetTrackEval ["ipa_u_scale"] ω progDet {}).2.forbHit = true
              · simp only [hfh, ↓reduceIte]
                exact (prEvent_le_one _).trans le_self_add
              · have hfh_f : (ratchetTrackEval ["ipa_u_scale"] ω progDet {}).2.forbHit = false :=
                  Bool.eq_false_iff.mpr hfh
                have hInc : listStrictlyInc tr0.sp.slotsThroughC = true :=
                  ipa_slotsThroughC_strictlyInc_of_not_forbHit hk1 tr0 hfh_f
                have hDec0 : decode v0 = some tr0.sp := tr0.decode_eq
                simp only [hfh_f, Bool.false_eq_true, ↓reduceIte, zero_add, hRun0, hDec0, hInc]
                have hRewUnf : rewinder v0 =
                    stage4SolveW decode (FieldModel.modulus F - 1) v0 >>= fun opt =>
                      match opt with
                      | some (.single a r) => pure (some (.inl (a, r)))
                      | some (.dlr d) => pure (some (.inr d))
                      | _ => pure none := by
                  dsimp only [rewinder, ipaRewinder, decode]
                  simp only [hLarge, ↓reduceIte]
                  rfl
                change Pr{let r ← (evalPureRew progDet N_max (rewinder v0) >>= fun p =>
                    pure ((some full0, p.1), 1 + p.2))}[(r.1.1.isSome && !okPred r.1) = true] ≤ _
                rw [hRewUnf, evalPureRew_bind, bind_assoc, prEvent_bind_eq_lintegral]
                swap
                · exact Measurable.of_discrete
                have hProbEq :
                    Pr{let x ← evalPureRew progDet N_max (stage4SolveW decode (FieldModel.modulus F - 1) v0)}[x.1 = none] =
                      ∫⁻ x, (if x.1 = none then (1 : ℝ≥0∞) else 0)
                        ∂𝒟[evalPureRew progDet N_max (stage4SolveW decode (FieldModel.modulus F - 1) v0)] := by
                  rw [prEvent_eq_evalDist_of_discrete, ← MeasureTheory.lintegral_indicator_one MeasurableSet.of_discrete]
                  refine MeasureTheory.lintegral_congr fun _ => ?_
                  simp only [Set.indicator_apply, Pi.one_apply, Set.mem_ofPred_eq]
                rw [hProbEq]
                refine MeasureTheory.lintegral_mono_ae
                  (evalDist.ae_of_forall_mem_support _ _ MeasurableSet.of_discrete fun ⟨opt, c1⟩ hmem => ?_)
                cases opt with
                | none =>
                    simp only [↓reduceIte]
                    exact prEvent_le_one _
                | some out =>
                    have hSnd := ipa_stage4SolveW_sound hKey hk1 hk62 hlen hQG hLen0 hRun0 tr0 hmem
                    subst hMod_inst
                    cases out with
                    | single a r =>
                        simp only [evalPureRew_pure, pure_bind, prEvent_pure, Option.isSome_some,
                          Bool.true_and, reduceCtorEq, ↓reduceIte]
                        have hOkT : okPred (some full0, some (.inl (a, r))) = true := by
                          rw [hFullEq]
                          dsimp only [okPred, ipaOkPred]
                          exact @decide_eq_true _ (Classical.propDecidable _) hSnd
                        simp [hOkT]
                    | dlr d =>
                        simp only [evalPureRew_pure, pure_bind, prEvent_pure, Option.isSome_some,
                          Bool.true_and, reduceCtorEq, ↓reduceIte]
                        have hOkT : okPred (some full0, some (.inr d)) = true := by
                          rw [hFullEq]
                          dsimp only [okPred, ipaOkPred]
                          exact @decide_eq_true _ (Classical.propDecidable _) hSnd
                        simp [hOkT]
                    | splitWE _ _ _ _ => exact False.elim hSnd
    · calc (∫⁻ ω, ((if (ratchetTrackEval ["ipa_u_scale"] ω progDet {}).2.forbHit = true then (1 : ℝ≥0∞) else 0) +
              (match runView progDet ω with
               | none => 0
               | some v0 =>
                   match decode v0 with
                   | none => 0
                   | some sp0 =>
                       if listStrictlyInc sp0.slotsThroughC = true then
                         Pr{let x ← evalPureRew progDet N_max (stage4SolveW decode (FieldModel.modulus F - 1) v0)}[x.1 = none]
                       else 0)) ∂𝒟[sampleList (Ans := Digest32) N_max])
          = Pr{let ω ← sampleList (Ans := Digest32) N_max}[
              (ratchetTrackEval ["ipa_u_scale"] ω progDet {}).2.forbHit = true] +
            (∫⁻ ω, (match runView progDet ω with
               | none => 0
               | some v0 =>
                   match decode v0 with
                   | none => 0
                   | some sp0 =>
                       if listStrictlyInc sp0.slotsThroughC = true then
                         Pr{let x ← evalPureRew progDet N_max (stage4SolveW decode (FieldModel.modulus F - 1) v0)}[x.1 = none]
                       else 0) ∂𝒟[sampleList (Ans := Digest32) N_max]) := by
            rw [MeasureTheory.lintegral_add_left Measurable.of_discrete]
            congr 1
            rw [prEvent_eq_evalDist_of_discrete, ← MeasureTheory.lintegral_indicator_one MeasurableSet.of_discrete]
            refine MeasureTheory.lintegral_congr fun _ => ?_
            simp only [Set.indicator_apply, Pi.one_apply, Set.mem_ofPred_eq]
        _ ≤ (((Q + (k + 2)) * (Q + (k + 2) - 1) / 2 : Nat) : ℝ≥0∞) / (2 ^ 256 : ℝ≥0∞) +
            ((2 * k * (40 + k) + 6 * k + 180 : Nat) : ℝ≥0∞) * (Q + 1 : ℝ≥0∞) /
              ((FieldModel.modulus F - 1 : Nat) : ℝ≥0∞) := by
            refine add_le_add hForb (le_trans (le_of_eq (MeasureTheory.lintegral_congr fun ω => ?_)) hStage4)
            dsimp only [progDet, ipaProgDet, decode, N_max]
            cases runView (detProver >>= ipaVerifDet (C := C) trOps side (some uIpa) ck k) ω with
            | none => rfl
            | some v0 => cases ipaDecodeStage4 k hTrOps.modLimbs hTrOps.ofCanonical hTrOps.fallbackZero hTrOps.fallbackOne v0 <;> rfl
        _ ≤ (((Q + (k + 2)) * (Q + (k + 2) - 1) / 2 : Nat) : ℝ≥0∞) / (2 ^ 256 : ℝ≥0∞) +
            ((Q + k + 2 : Nat) : ℝ≥0∞) * squeezeTailBound +
            ((2 * k * (40 + k) + 6 * k + 220 : Nat) : ℝ≥0∞) * (Q + 1 : ℝ≥0∞) /
              ((FieldModel.modulus F - 1 : Nat) : ℝ≥0∞) := by
            have h180 : ((2 * k * (40 + k) + 6 * k + 180 : Nat) : ℝ≥0∞) * (Q + 1 : ℝ≥0∞) /
                  ((FieldModel.modulus F - 1 : Nat) : ℝ≥0∞) ≤
                ((2 * k * (40 + k) + 6 * k + 220 : Nat) : ℝ≥0∞) * (Q + 1 : ℝ≥0∞) /
                  ((FieldModel.modulus F - 1 : Nat) : ℝ≥0∞) := by
              have hNat : ((2 * k * (40 + k) + 6 * k + 180 : Nat) : ℝ≥0∞) ≤
                  ((2 * k * (40 + k) + 6 * k + 220 : Nat) : ℝ≥0∞) := by
                exact_mod_cast (by omega : 2 * k * (40 + k) + 6 * k + 180 ≤ 2 * k * (40 + k) + 6 * k + 220)
              gcongr
            exact add_le_add le_self_add h180
        _ ≤ ipaROMError (FieldModel.modulus F) k Q := hArith

private theorem generic_ipa_rom_knowledge_soundness
    {F Comm Jac CK StdInst RelInst G : Type}
    [FieldModel F] [Fintype F] [TranscriptField F] [AddCommGroup G]
    [C : LawfulCommitmentCurve F Comm Jac CK StdInst RelInst G]
    {trOps : ROTranscriptOps F Comm}
    (hTrOps : LawfulROTranscriptOps F Comm C.ipaOps.affineIsOnCurve trOps)
    (h3 : 3 * (FieldModel.modulus F - 1) ≤ 2 ^ 256)
    (side : String) (uIpa : Comm) (ck : CK) (hKey : LawfulCommitmentKey (C := C) ck)
    (k Q : Nat) (hk1 : 1 ≤ k) (hk62 : k ≤ 62) (hlen : 2 ^ k ≤ (C.ckGens ck).size)
    (instMod : Module F G) (hMod_inst : instMod = FieldModel.moduleOfOrderDvd hKey.order_dvd)
    (prover : OracleComp (unifSpec + Sha256ROSpec)
      (ROTranscript × Comm × Array F × F × IPAProof Comm F))
    (hQ : IsROQueryBound prover Q) :
    let rewinder := ipaRewinder k Q (FieldModel.modulus F) hTrOps.modLimbs hTrOps.ofCanonical
      hTrOps.fallbackZero hTrOps.fallbackOne
    let progFull := ipaProgFull (C := C) trOps side (some uIpa) ck k prover
    Rewinding.expectedCalls (runROMExtractionExperiment (fun _ a => a) progFull rewinder) ≤
      5 * (Q + 1 : ℝ≥0∞) * (5 : ℝ≥0∞) ^ k ∧
    Pr{let x ← (simulateQ
        ((QueryImpl.ofLift unifSpec (StateT Sha256ROSpec.QueryCache ProbComp)) +
          Sha256ROSpec.randomOracle) progFull).run' ∅}[x.isSome] ≤
      ipaROMError (FieldModel.modulus F) k Q +
      Pr{let ok ← do
           let ((full?, out?), _) ← runROMExtractionExperiment (fun _ a => a) progFull rewinder
           pure (match full?, out? with
             | some (comm, rPoint, vEval), some (.inl (a, rA)) =>
                 (Classical.propDecidable
                   (a.size = 2 ^ k ∧
                    comm = C.commitBlindedAffine ck a rA ∧
                    vEval = MLE.innerProd a (EqPoly.evals rPoint))).decide
             | some _, some (.inr coeffs) =>
                 (Classical.propDecidable (coeffs ≠ 0 ∧
                   DiscreteLogRelation.representationEval
                     (ipaBasis (F := F) (G := G) (C := C) ck uIpa (2 ^ k) hlen) coeffs = 0)).decide
             | _, _ => false)}[ok = true] := by
  intro rewinder progFull
  let okPred := ipaOkPred (C := C) ck uIpa k hlen instMod
  have hBound_core : ∀ (cc : IndexedUnifSpec.QueryCache),
      let progDet := freezeCoins (tapeOfCache cc) progFull (fun _ => 0)
      Rewinding.expectedCalls (runDetROMExtractionExperiment (fun _ a => a) progDet rewinder) ≤
        5 * (Q + 1 : ℝ≥0∞) * (5 : ℝ≥0∞) ^ k ∧
      Pr{let r ← runDetROMExtractionExperiment (fun _ a => a) progDet rewinder}[
          (r.1.1.isSome && !okPred r.1) = true] ≤
        ipaROMError (FieldModel.modulus F) k Q := by
    intro cc progDet
    let tape := tapeOfCache cc
    let oaDet := freezeCoins tape prover (fun _ => 0)
    have hQoa : OracleComp.IsTotalQueryBound oaDet Q :=
      isTotalQueryBound_freezeCoins tape prover (fun _ => 0) Q hQ
    have hprog_eq : progDet = ipaProgDet (C := C) trOps side (some uIpa) ck k oaDet :=
      freezeCoins_ipaProgFull (C := C) trOps side (some uIpa) ck k prover tape (fun _ => 0)
    rw [hprog_eq]
    exact ipa_det_bounds (C := C) hTrOps h3 side uIpa ck hKey hk1 hk62 hlen instMod hMod_inst oaDet hQoa
  have hfreeze := evalDistEq_runROMExtractionExperiment_freezeCoins
    (fun (_ : Sha256ROSpec.Domain) (a : Digest32) => a) progFull rewinder
  refine ⟨?_, ?_⟩
  · rw [Rewinding.expectedCalls_eq_of_evalDistEq hfreeze]
    exact expectedCalls_bind_le_of_forall _ _ (5 * (Q + 1 : ℝ≥0∞) * (5 : ℝ≥0∞) ^ k)
      fun cc _ => (hBound_core cc).1
  · have hmarg := runROMExtractionExperiment_reference_marginal
      (fun (_ : Sha256ROSpec.Domain) (a : Digest32) => a)
      (fun _ => by rw [id_map']) progFull rewinder
    have haccept_eq :
        Pr{let x ← (simulateQ
            ((QueryImpl.ofLift unifSpec (StateT Sha256ROSpec.QueryCache ProbComp)) +
              Sha256ROSpec.randomOracle) progFull).run' ∅}[x.isSome] =
          Pr{let r ← runROMExtractionExperiment (fun _ a => a) progFull rewinder}[r.1.1.isSome] := by
      have h1 := hmarg.prEvent_eq (fun o => o.isSome = true)
      rw [prEvent_map, prEvent_map] at h1
      refine Eq.trans ?_ h1.symm
      exact _root_.prEvent_congr _ _ _ fun x => by simp [Option.isSome_map]
    have hbad_full :
        Pr{let r ← runROMExtractionExperiment (fun _ a => a) progFull rewinder}[
            (r.1.1.isSome && !okPred r.1) = true] ≤
          ipaROMError (FieldModel.modulus F) k Q := by
      rw [hfreeze.prEvent_eq]
      exact prEvent_bind_le_of_forall _ _ _ _ fun cc _ => (hBound_core cc).2
    calc Pr{let x ← (simulateQ
            ((QueryImpl.ofLift unifSpec (StateT Sha256ROSpec.QueryCache ProbComp)) +
              Sha256ROSpec.randomOracle) progFull).run' ∅}[x.isSome]
        = Pr{let r ← runROMExtractionExperiment (fun _ a => a) progFull rewinder}[r.1.1.isSome] :=
            haccept_eq
      _ ≤ Pr{let r ← runROMExtractionExperiment (fun _ a => a) progFull rewinder}[
              (r.1.1.isSome && !okPred r.1) = true] +
            Pr{let r ← runROMExtractionExperiment (fun _ a => a) progFull rewinder}[
              okPred r.1 = true] :=
            prEvent_le_and_not_add (runROMExtractionExperiment (fun _ a => a) progFull rewinder)
              (fun r => r.1.1.isSome) (fun r => okPred r.1)
      _ ≤ ipaROMError (FieldModel.modulus F) k Q + _ := by
            gcongr
            refine le_of_eq ?_
            rw [map_eq_bind_pure_comp]
            refine congrArg prEvent (bind_congr fun ⟨⟨full?, out?⟩, _⟩ => ?_)
            simp only [Function.comp_def, okPred, ipaOkPred]
            rcases full? with _ | ⟨comm, rPoint, vEval⟩ <;>
              rcases out? with _ | ⟨⟨a, rA⟩ | coeffs⟩ <;> rfl

set_option linter.unusedVariables false in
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
  refine ⟨ipaRewinder k Q Pasta.q lawfulVestaROTranscriptOps.modLimbs
    lawfulVestaROTranscriptOps.ofCanonical lawfulVestaROTranscriptOps.fallbackZero
    lawfulVestaROTranscriptOps.fallbackOne, ?_⟩
  intro ck hPed uIpa hU hlen _hUS prover hQ progFull
  let : Module VestaFp Pallas.PallasCurve := FieldModel.moduleOfOrderDvd hPed.order_dvd
  have hres := generic_ipa_rom_knowledge_soundness
    (F := VestaFp) (C := Pallas.instLawfulCommitmentCurvePallas)
    lawfulVestaROTranscriptOps three_mul_pasta_q_sub_one_le
    "Pallas" uIpa ck hPed k Q hkPos hk62 hlen
    (FieldModel.moduleOfOrderDvd hPed.order_dvd) rfl prover hQ
  have hrew_eq :
      ipaRewinder k Q (FieldModel.modulus VestaFp) lawfulVestaROTranscriptOps.modLimbs
        lawfulVestaROTranscriptOps.ofCanonical lawfulVestaROTranscriptOps.fallbackZero
        lawfulVestaROTranscriptOps.fallbackOne =
      ipaRewinder k Q Pasta.q lawfulVestaROTranscriptOps.modLimbs
        lawfulVestaROTranscriptOps.ofCanonical lawfulVestaROTranscriptOps.fallbackZero
        lawfulVestaROTranscriptOps.fallbackOne := rfl
  have herr_eq : ipaROMError (FieldModel.modulus VestaFp) k Q = ipaROMError Pasta.q k Q := rfl
  dsimp only at hres
  rw [hrew_eq, herr_eq] at hres
  have hprog_eq :
      progFull =
      ipaProgFull (C := Pallas.instLawfulCommitmentCurvePallas)
        vestaROTranscriptOps "Pallas" (some uIpa) ck k prover := by
    dsimp only [progFull, ipaProgFull]
    rw [hU]
    rfl
  rw [hprog_eq]
  refine ⟨hres.1, hres.2.trans_eq ?_⟩
  refine congrArg (ipaROMError Pasta.q k Q + ·) ?_
  refine congrArg prEvent (bind_congr fun ⟨⟨full?, out?⟩, _⟩ => ?_)
  simp only [pure_bind]
  rcases full? with _ | ⟨comm, rPoint, vEval⟩ <;>
    rcases out? with _ | ⟨⟨a, rA⟩ | coeffs⟩ <;> rfl

set_option linter.unusedVariables false in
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
  refine ⟨ipaRewinder k Q Pasta.p lawfulPallasROTranscriptOps.modLimbs
    lawfulPallasROTranscriptOps.ofCanonical lawfulPallasROTranscriptOps.fallbackZero
    lawfulPallasROTranscriptOps.fallbackOne, ?_⟩
  intro ck hPed uIpa hU hlen _hUS prover hQ progFull
  let : Module PallasFp Vesta.VestaCurve := FieldModel.moduleOfOrderDvd hPed.order_dvd
  have hres := generic_ipa_rom_knowledge_soundness
    (F := PallasFp) (C := Vesta.instLawfulCommitmentCurveVesta)
    lawfulPallasROTranscriptOps three_mul_pasta_p_sub_one_le
    "Vesta" uIpa ck hPed k Q hkPos hk62 hlen
    (FieldModel.moduleOfOrderDvd hPed.order_dvd) rfl prover hQ
  have hrew_eq :
      ipaRewinder k Q (FieldModel.modulus PallasFp) lawfulPallasROTranscriptOps.modLimbs
        lawfulPallasROTranscriptOps.ofCanonical lawfulPallasROTranscriptOps.fallbackZero
        lawfulPallasROTranscriptOps.fallbackOne =
      ipaRewinder k Q Pasta.p lawfulPallasROTranscriptOps.modLimbs
        lawfulPallasROTranscriptOps.ofCanonical lawfulPallasROTranscriptOps.fallbackZero
        lawfulPallasROTranscriptOps.fallbackOne := rfl
  have herr_eq : ipaROMError (FieldModel.modulus PallasFp) k Q = ipaROMError Pasta.p k Q := rfl
  dsimp only at hres
  rw [hrew_eq, herr_eq] at hres
  have hprog_eq :
      progFull =
      ipaProgFull (C := Vesta.instLawfulCommitmentCurveVesta)
        pallasROTranscriptOps "Vesta" (some uIpa) ck k prover := by
    dsimp only [progFull, ipaProgFull]
    rw [hU]
    rfl
  rw [hprog_eq]
  refine ⟨hres.1, hres.2.trans_eq ?_⟩
  refine congrArg (ipaROMError Pasta.p k Q + ·) ?_
  refine congrArg prEvent (bind_congr fun ⟨⟨full?, out?⟩, _⟩ => ?_)
  simp only [pure_bind]
  rcases full? with _ | ⟨comm, rPoint, vEval⟩ <;>
    rcases out? with _ | ⟨⟨a, rA⟩ | coeffs⟩ <;> rfl

/-! ### Adaptive ROM Knowledge Soundness of `RelaxedR1CSSNARK` (`Spartan + ZK-IPA`, `Pallas` & `Vesta`) -/

private lemma spartanDecodeSeed_eq_stage4DecodeSeed {F : Type}
    (modLimbs : Limbs4) (ofCanonical : Limbs4 → F) (fallback : F) (nonZero : Bool)
    (cache : Sha256ROSpec.QueryCache) (seed : Digest32) :
    spartanDecodeSeed modLimbs ofCanonical fallback nonZero cache seed =
      stage4DecodeSeed modLimbs ofCanonical fallback nonZero cache seed := by
  unfold spartanDecodeSeed stage4DecodeSeed spartanExpandKeys stage4ExpandKeys
  cases firstAcceptedDigest modLimbs nonZero
    (((List.range transcriptSqueezeMaxAttempts).map fun i =>
      encodeExpandQueryBytes transcriptExpandDomainTag seed i.toUInt64).map fun q =>
      (cache q).getD default) <;> rfl

private lemma spartanKeysDecided_eq_stage4KeysDecided
    (modLimbs : Limbs4) (nonZero : Bool) (cache : Sha256ROSpec.QueryCache) :
    ∀ qs : List ByteArray,
      spartanKeysDecided modLimbs nonZero cache qs =
        stage4KeysDecided modLimbs nonZero cache qs
  | [] => rfl
  | q :: rest => by
      dsimp only [spartanKeysDecided, stage4KeysDecided]
      cases cache q with
      | none => rfl
      | some d =>
          dsimp only
          split_ifs
          · rfl
          · exact spartanKeysDecided_eq_stage4KeysDecided modLimbs nonZero cache rest

private lemma spartanSeedDecided_eq_stage4SeedDecided
    (modLimbs : Limbs4) (nonZero : Bool) (cache : Sha256ROSpec.QueryCache) (seed : Digest32) :
    spartanSeedDecided modLimbs nonZero cache seed =
      stage4SeedDecided modLimbs nonZero cache seed :=
  spartanKeysDecided_eq_stage4KeysDecided modLimbs nonZero cache (spartanExpandKeys seed)

private lemma stage4DoubleCheck_ne_single {F Full Proj : Type} [FieldModel F] {k : Nat}
    (progDet : OracleComp Sha256ROSpec (Option (Full × Proj × List ByteArray)))
    (N_max : Nat)
    (decode : Stage4View Proj → Option (DecodedStage4 F k))
    (rootSlotOf : Stage4View Proj → Option Nat)
    (isSat : Stage4View Proj → Array F → F → Array F → F → Bool)
    (B : Nat) (v0 : Stage4View Proj)
    (a : Array F) (r : F) (c : Nat)
    (hMem : (some (.single a r), c) ∈ support (evalPureRew progDet N_max
      (stage4DoubleCheck decode rootSlotOf isSat B v0))) : False := by
  dsimp only [stage4DoubleCheck] at hMem
  obtain ⟨optA, _, _, _, hCont, _⟩ := (SpartanAux.mem_support_evalPureRew_bind _ _ _ _ _ _).mp hMem
  cases optA with
  | none => simp [evalPureRew_pure] at hCont
  | some outA =>
      cases outA with
      | dlr _ => simp [evalPureRew_pure] at hCont
      | single _ _ => simp [evalPureRew_pure] at hCont
      | splitWE w1 rW1 e1 rE1 =>
          dsimp only at hCont
          split_ifs at hCont
          · simp [evalPureRew_pure] at hCont
          · cases hR : rootSlotOf v0 with
            | none => simp [hR, evalPureRew_pure] at hCont
            | some b_root =>
                simp only [hR] at hCont
                split_ifs at hCont
                · simp [evalPureRew_pure] at hCont
                · obtain ⟨optF, _, _, _, hContF, _⟩ :=
                    (SpartanAux.mem_support_evalPureRew_bind _ _ _ _ _ _).mp hCont
                  cases optF with
                  | none => simp [evalPureRew_pure] at hContF
                  | some pair =>
                      rcases pair with ⟨alpha2, out2⟩
                      cases out2 with
                      | dlr _ => simp [evalPureRew_pure] at hContF
                      | splitWE _ _ _ _ => simp [evalPureRew_pure] at hContF
                      | single a2 r2 =>
                          dsimp only at hContF
                          split_ifs at hContF <;> simp [evalPureRew_pure] at hContF

private def spartanProgFull {F Comm Jac CK StdInst RelInst G : Type}
    [FieldModel F] [TranscriptField F] [AddCommGroup G]
    [C : LawfulCommitmentCurve F Comm Jac CK StdInst RelInst G]
    (trOps : ROTranscriptOps F Comm) (shape : R1CSShape F) (ck : CK)
    (prover : OracleComp (unifSpec + Sha256ROSpec)
      (ROTranscript × RelInst × RelaxedR1CSSNARK Comm F)) :
    OracleComp (unifSpec + Sha256ROSpec)
      (Option (RelInst × (F × Array F × RelaxedR1CSSNARK Unit F) × List ByteArray)) := do
  let (tr0, U, prf) ← prover
  let (ver, forkQs) ← withVerifierForkQueries (romVerifySpartan C.spartanOps trOps C.side C.deriveU? C.ckH
    C.commitChecked shape ck tr0 U prf)
  pure (if ver.isOk
    then some (U, (C.rnifsOps.instU U, C.rnifsOps.instX U, eraseSpartanSNARK prf), forkQs)
    else none)

private lemma freezeCoins_spartanProgFull {F Comm Jac CK StdInst RelInst G : Type}
    [FieldModel F] [TranscriptField F] [AddCommGroup G]
    [C : LawfulCommitmentCurve F Comm Jac CK StdInst RelInst G]
    (trOps : ROTranscriptOps F Comm) (shape : R1CSShape F) (ck : CK)
    (prover : OracleComp (unifSpec + Sha256ROSpec)
      (ROTranscript × RelInst × RelaxedR1CSSNARK Comm F))
    (tape : (p : Nat × Nat) → Fin (p.1 + 1)) (ctr : Nat → Nat) :
    freezeCoins tape (spartanProgFull (C := C) trOps shape ck prover) ctr =
      spartanProgDet (C := C) trOps shape ck (freezeCoins tape prover ctr) := by
  dsimp only [spartanProgFull, spartanProgDet]
  rw [freezeCoins_bind_pureRO]
  · congr 1; funext ⟨tr0, U, prf⟩
    dsimp only [spartanVerifDet]
    rw [freezeCoins_bind_pureRO]
    · rw [freezeCoins_withVerifierForkQueries]; rfl
    · intro ⟨ver, forkQs⟩ c1 c2; simp [freezeCoins_pure]
  · intro ⟨tr0, U, prf⟩ c1 c2
    rw [freezeCoins_bind_pureRO _ _ _ _ c1, freezeCoins_bind_pureRO _ _ _ _ c2]
    · simp only [freezeCoins_withVerifierForkQueries]; rfl
    · intro ⟨ver, forkQs⟩ d1 d2; simp [freezeCoins_pure]
    · intro ⟨ver, forkQs⟩ d1 d2; simp [freezeCoins_pure]

private noncomputable def spartanOkPred {F Comm Jac CK StdInst RelInst G : Type}
    [FieldModel F] [TranscriptField F] [AddCommGroup G]
    [C : LawfulCommitmentCurve F Comm Jac CK StdInst RelInst G]
    (shape : R1CSShape F) (ck : CK) (uIpa : Comm) (hck : shape.ipaKeySize ≤ (C.ckGens ck).size)
    (_instMod : Module F G) :
    Option RelInst ×
      Option (RelaxedR1CSWitness F ⊕ (Option (Fin shape.ipaKeySize) ⊕ Unit → F)) → Bool
  | (some U, some (.inl W)) =>
      (Classical.propDecidable
        (CommitmentModel.SatRelaxedAt (C := C) shape.ipaKeySize shape.ipaKeySize shape ck U W)).decide
  | (some _, some (.inr coeffs)) =>
      (Classical.propDecidable
        (coeffs ≠ 0 ∧
         DiscreteLogRelation.representationEval
           (ipaBasis (F := F) (G := G) (C := C) ck uIpa shape.ipaKeySize hck) coeffs = 0)).decide
  | _ => false

private lemma spartan_stage4TraceHyp {F Comm Jac CK StdInst RelInst G : Type}
    [FieldModel F] [Fintype F] [TranscriptField F] [AddCommGroup G]
    [C : LawfulCommitmentCurve F Comm Jac CK StdInst RelInst G]
    {trOps : ROTranscriptOps F Comm}
    (hTrOps : LawfulROTranscriptOps F Comm C.ipaOps.affineIsOnCurve trOps)
    (h3 : 3 * (FieldModel.modulus F - 1) ≤ 2 ^ 256)
    (shape : R1CSShape F) (ck : CK) {Q : Nat}
    (hK62 : shape.numRoundsK ≤ 62)
    (hSmall : ¬ 182 * 2 ^ 121 ≤ Q + spartanVerifQueryBound shape)
    (detProver : OracleComp Sha256ROSpec (ROTranscript × RelInst × RelaxedR1CSSNARK Comm F))
    (hQ : detProver.IsTotalQueryBound Q) :
    Stage4TraceHyp hTrOps.modLimbs hTrOps.ofCanonical hTrOps.fallbackZero hTrOps.fallbackOne
      detProver (spartanVerifDet (C := C) trOps shape ck)
      (spartanDecodeStage4 hTrOps.modLimbs hTrOps.ofCanonical hTrOps.fallbackZero hTrOps.fallbackOne shape)
      Q (Q + spartanVerifQueryBound shape) := by
  have hD := SpartanAux.shape_ipaKeySize_eq_pow2 shape
  have hK1 : 1 ≤ shape.numRoundsK := hD.2.2.2.2.2.2
  have hsX62 : shape.numRoundsX ≤ 62 := le_trans hD.2.1 hK62
  have hsY63 : shape.numRoundsY ≤ 63 := by unfold R1CSShape.numRoundsY; have := hD.2.2.1; omega
  exact {
    hMod := hTrOps.modLimbs_toNat
    hof := hTrOps.ofCanonical_eq
    hBound := hTrOps.modLimbs_toNat ▸ hTrOps.modLimbs_lt
    h254 := hTrOps.two_pow_254_lt_mod
    h3 := h3
    hk1 := hK1
    hk62 := hK62
    hQ := hQ
    hQG := isTotalQueryBound_spartanProgDet hTrOps shape ck detProver hQ
    hQle := Nat.le_add_right Q _
    hNmax := Nat.lt_of_not_ge hSmall
    hGap := by
      have hSq : spartanNumSqueezes shape + 1 ≤ 318 := by unfold spartanNumSqueezes; omega
      have hV1 : spartanVerifQueryBound shape ≤ 318 * 1025 := by
        unfold spartanVerifQueryBound transcriptSqueezeMaxAttempts
        exact Nat.mul_le_mul_right _ hSq
      have hV2 : 318 * 1025 ≤ 2 ^ 20 := by norm_num
      have hVerif : spartanVerifQueryBound shape ≤ 2 ^ 121 :=
        (hV1.trans hV2).trans (Nat.pow_le_pow_right (by norm_num) (by norm_num))
      omega
    hUniqW := spartan_slotUniqueAfterProver_w hTrOps shape ck detProver
    hUniqC := spartan_slotUniqueAfterProver_c hTrOps shape ck detProver
    hUniqU := spartan_slotUniqueAfterProver_u hTrOps shape ck detProver
    hKeyC := spartan_keyMultiplicityBound_c hTrOps shape ck detProver
    hKeyU := spartan_keyMultiplicityBound_u hTrOps shape ck detProver
    hKeyAllU := spartan_keyMultiplicityBound_allU hTrOps shape ck detProver
    hTrace := by
      intro ω v hLen hRun
      obtain ⟨sp, hDec, _, hRU, hWnz, hUsnz, _, hWLt, hULt, hCLt, _, hW, hU, hC⟩ :=
        spartan_trace_seed_decided hTrOps shape ck detProver hQ ω v hLen hRun
      refine ⟨sp, hDec, hRU, hWnz, hUsnz, hWLt, hULt, hCLt, ?_, ?_, ?_⟩
      · intro _
        exact ⟨hW.1.trans (spartanDecodeSeed_eq_stage4DecodeSeed ..),
          (spartanSeedDecided_eq_stage4SeedDecided ..).symm.trans hW.2.1, hW.2.2⟩
      · intro j _
        exact ⟨(hU j).1.trans (spartanDecodeSeed_eq_stage4DecodeSeed ..),
          (spartanSeedDecided_eq_stage4SeedDecided ..).symm.trans (hU j).2.1, (hU j).2.2⟩
      · intro _
        exact ⟨hC.1.trans (spartanDecodeSeed_eq_stage4DecodeSeed ..),
          (spartanSeedDecided_eq_stage4SeedDecided ..).symm.trans hC.2.1, hC.2.2⟩
    hWFixed := spartan_wFixed hTrOps shape ck detProver
    hVerifOrderU := by
      intro ω v sp j hj hLen hRun hDec hInc hqp q k' cPre0 bPre0 rPre0 hRP
      exact (spartanSeedDecided_eq_stage4SeedDecided ..).symm.trans
        (spartan_verifOrderU_decided hTrOps shape ck detProver hQ ω v sp j hj hLen hRun hDec hInc hqp hRP)
  }

private lemma spartan_stage4AlphaHyp {F Comm Jac CK StdInst RelInst G : Type}
    [FieldModel F] [Fintype F] [TranscriptField F] [AddCommGroup G]
    [C : LawfulCommitmentCurve F Comm Jac CK StdInst RelInst G]
    {trOps : ROTranscriptOps F Comm}
    (hTrOps : LawfulROTranscriptOps F Comm C.ipaOps.affineIsOnCurve trOps)
    (shape : R1CSShape F) (ck : CK) {Q : Nat}
    (detProver : OracleComp Sha256ROSpec (ROTranscript × RelInst × RelaxedR1CSSNARK Comm F))
    (hQ : detProver.IsTotalQueryBound Q) :
    Stage4AlphaHyp hTrOps.modLimbs hTrOps.ofCanonical hTrOps.fallbackZero
      detProver (spartanVerifDet (C := C) trOps shape ck)
      (spartanDecodeStage4 hTrOps.modLimbs hTrOps.ofCanonical hTrOps.fallbackZero hTrOps.fallbackOne shape)
      (Q + spartanVerifQueryBound shape) := {
  hUniqA := spartan_slotUniqueAfterProver_alpha hTrOps shape ck detProver
  hKeyA := spartan_keyMultiplicityBound_alpha hTrOps shape ck detProver
  hTraceA := by
    intro ω v sp hLen hRun hDec _
    obtain ⟨sp', hDec', _, _, _, _, hAlphaLt, _, _, _, hA, _, _, _⟩ :=
      spartan_trace_seed_decided hTrOps shape ck detProver hQ ω v hLen hRun
    have hspEq : sp = sp' := Option.some.inj (hDec.symm.trans hDec')
    subst hspEq
    refine ⟨hAlphaLt, fun _ => ?_⟩
    exact ⟨hA.1.trans (spartanDecodeSeed_eq_stage4DecodeSeed ..),
      (spartanSeedDecided_eq_stage4SeedDecided ..).symm.trans hA.2.1, hA.2.2⟩
}

private lemma spartan_det_bounds {F Comm Jac CK StdInst RelInst G : Type}
    [FieldModel F] [Fintype F] [TranscriptField F] [AddCommGroup G]
    [C : LawfulCommitmentCurve F Comm Jac CK StdInst RelInst G]
    {trOps : ROTranscriptOps F Comm}
    (hTrOps : LawfulROTranscriptOps F Comm C.ipaOps.affineIsOnCurve trOps)
    (h3 : 3 * (FieldModel.modulus F - 1) ≤ 2 ^ 256)
    (shape : R1CSShape F) (hwf : shape.isWellFormed = true)
    (ck : CK) (hKey : LawfulCommitmentKey (C := C) ck)
    (uIpa : Comm) (hU : C.deriveU? = some uIpa)
    (hck : shape.ipaKeySize ≤ (C.ckGens ck).size) (hUS : shape.ipaKeySize * 64 < USize.size)
    {Q : Nat}
    (instMod : Module F G) (hMod_inst : instMod = FieldModel.moduleOfOrderDvd hKey.order_dvd)
    (detProver : OracleComp Sha256ROSpec (ROTranscript × RelInst × RelaxedR1CSSNARK Comm F))
    (hQ : detProver.IsTotalQueryBound Q) :
    let progDet := spartanProgDet (C := C) trOps shape ck detProver
    let rewinder := spartanRewinder hTrOps.modLimbs hTrOps.ofCanonical
      hTrOps.fallbackZero hTrOps.fallbackOne (FieldModel.modulus F) shape Q
    let okPred := spartanOkPred (C := C) shape ck uIpa hck instMod
    Rewinding.expectedCalls (runDetROMExtractionExperiment (fun _ d => d) progDet rewinder) ≤
      18 * (Q + 1 : ℝ≥0∞) * (5 : ℝ≥0∞) ^ shape.numRoundsK ∧
    Pr{let r ← runDetROMExtractionExperiment (fun _ d => d) progDet rewinder}[
        (r.1.1.isSome && !okPred r.1) = true] ≤
      spartanROMError (FieldModel.modulus F) shape Q := by
  intro progDet rewinder okPred
  have hK62 : shape.numRoundsK ≤ 62 := (SpartanAux.shape_numRoundsK_le_62 shape hUS).1
  refine ⟨spartan_expectedCalls_le hTrOps shape ck (FieldModel.modulus F) detProver hQ hK62, ?_⟩
  by_cases hLarge : 182 * 2 ^ 121 ≤ Q + spartanVerifQueryBound shape
  · have hGe1 := sha256BirthdayBound_ge_one_of_ge hLarge
    calc Pr{let r ← runDetROMExtractionExperiment (fun _ d => d) progDet rewinder}[
            (r.1.1.isSome && !okPred r.1) = true]
        ≤ 1 := prEvent_le_one _
      _ ≤ sha256BirthdayBound (Q + spartanVerifQueryBound shape) := hGe1
      _ ≤ spartanROMError (FieldModel.modulus F) shape Q := by
            dsimp only [spartanROMError, spartanVerifQueryBound, spartanNumSqueezes]
            exact le_add_self
  · set N_max := Q + spartanVerifQueryBound shape
    set decode := spartanDecodeStage4 hTrOps.modLimbs hTrOps.ofCanonical
      hTrOps.fallbackZero hTrOps.fallbackOne shape
    set rootSlotOf := spartanRootSlotOf hTrOps.modLimbs hTrOps.ofCanonical
      hTrOps.fallbackZero hTrOps.fallbackOne shape
    have hNmax : N_max < 182 * 2 ^ 121 := Nat.lt_of_not_ge hLarge
    have hQG : progDet.IsTotalQueryBound N_max :=
      isTotalQueryBound_spartanProgDet hTrOps shape ck detProver hQ
    have hEq := runDetROMExtractionExperiment_evalDistEq_evalPureRew progDet hQG rewinder
    rw [hEq.prEvent_eq]
    let : MeasurableSpace (List Digest32) := ⊤
    let : MeasurableSpace (Option (Stage4Out F (2 ^ shape.numRoundsK)) × Nat) := ⊤
    rw [prEvent_bind_eq_lintegral]
    swap
    · exact Measurable.of_discrete
    have hH := spartan_stage4TraceHyp hTrOps h3 shape ck hK62 hLarge detProver hQ
    have hA := spartan_stage4AlphaHyp hTrOps shape ck detProver hQ
    have hRootSlot : ∀ ω v sp, ω.length = N_max →
        runView (detProver >>= spartanVerifDet (C := C) trOps shape ck) ω = some v →
        decode v = some sp → listStrictlyInc sp.slotsThroughC = true → sp.hasAlpha = true →
        ∃ b_root, rootSlotOf v = some b_root ∧ b_root < v.2.2.length := by
      intro ω v sp _ hRun _ _ _
      have td := Classical.choice (spartan_trace_spec hTrOps shape ck detProver ω v hRun)
      refine ⟨td.df.rootSlot, by simp [rootSlotOf, spartanRootSlotOf, td.hDecodeFull], ?_⟩
      have hKeys := SpartanAux.decodedSpartan_slotsThroughC_getD_key td.df
      rw [td.hViewAns, Array.length_toList, ← hKeys.1]
      exact (td.hRatchetBirth ⟨0, by dsimp [spartanNumRatchets]; omega⟩).2.1
    let rbrBound : ℝ≥0∞ :=
      ((207 * shape.numRoundsX + 204 * shape.numRoundsY + 204 * shape.numRoundsK + 608 : Nat) : ℝ≥0∞) *
        (Q + 1 : ℝ≥0∞) / ((FieldModel.modulus F - 1 : Nat) : ℝ≥0∞) +
      ((Q + spartanVerifQueryBound shape : Nat) : ℝ≥0∞) * (1 / 2 : ℝ≥0∞) ^ 512
    let stages123Err : ℝ≥0∞ :=
      Pr{let ω ← sampleList (Ans := Digest32) N_max}[
        (spartanCombEval ω progDet {}).2.rootExpHit = true] + rbrBound
    have hStages123 :
        ∀ (candOf : Nat → List Digest32 → Option (Array F × F × Array F × F)),
          (∀ b pref w1 rW1 e1 rE1, candOf b pref = some (w1, rW1, e1, rE1) →
            pref.length = b ∧ w1.size = 2 ^ shape.numRoundsK ∧ e1.size = 2 ^ shape.numRoundsK ∧
            ∃ tail v0 sp0 m0, (pref ++ tail).length = N_max ∧
              runView (detProver >>= spartanVerifDet (C := C) trOps shape ck) (pref ++ tail) = some v0 ∧
              rootSlotOf v0 = some b ∧ decode v0 = some sp0 ∧
              listStrictlyInc sp0.slotsThroughC = true ∧ sp0.hasAlpha = true ∧
              (some (.splitWE w1 rW1 e1 rE1), m0) ∈
                support (evalPureRew (detProver >>= spartanVerifDet (C := C) trOps shape ck) N_max
                  (stage4SolveAlpha decode (FieldModel.modulus F - 1) v0)) ∧
              spartanIsSat shape v0 w1 rW1 e1 rE1 = false) →
          Pr{let ω ← sampleList (Ans := Digest32) N_max}[
            ∃ b v sp w1 rW1 e1 rE1,
              b < N_max ∧ runView (detProver >>= spartanVerifDet (C := C) trOps shape ck) ω = some v ∧
              rootSlotOf v = some b ∧ decode v = some sp ∧
              listStrictlyInc sp.slotsThroughC = true ∧ sp.rU.size = shape.numRoundsK ∧
              candOf b (ω.take b) = some (w1, rW1, e1, rE1) ∧
              MLE.innerProd w1 (EqPoly.evals sp.rU) + sp.alpha * MLE.innerProd e1 (EqPoly.evals sp.rU) =
                sp.wU + sp.alpha * sp.eU] ≤ stages123Err := by
      intro candOf hCand
      let yStar : Nat → List Digest32 → Array F × Array F := fun b pref =>
        match candOf b pref with
        | none => (#[], #[])
        | some (w1, _, e1, _) => (w1, e1)
      have hRbr := spartan_rom_stages123_rbr_le hTrOps shape ck detProver hQ hwf hK62 hNmax yStar
      have hSub : Pr{let ω ← sampleList (Ans := Digest32) N_max}[
            ∃ b v sp w1 rW1 e1 rE1,
              b < N_max ∧ runView progDet ω = some v ∧
              rootSlotOf v = some b ∧ decode v = some sp ∧
              listStrictlyInc sp.slotsThroughC = true ∧ sp.rU.size = shape.numRoundsK ∧
              candOf b (ω.take b) = some (w1, rW1, e1, rE1) ∧
              MLE.innerProd w1 (EqPoly.evals sp.rU) + sp.alpha * MLE.innerProd e1 (EqPoly.evals sp.rU) =
                sp.wU + sp.alpha * sp.eU] ≤
          Pr{let ω ← sampleList (Ans := Digest32) N_max}[
            (spartanCombEval ω progDet {}).2.rootExpHit = true ∨
            ((spartanCombEval ω progDet {}).2.rootExpHit = false ∧
             ∃ v, runView progDet ω = some v ∧
               ∃ td : SpartanTraceData (C := C) hTrOps shape ck detProver ω v,
                 listStrictlyInc td.df.toStage4.slotsThroughAlpha = true ∧
                 let (W_star, E_star) := yStar td.df.rootSlot (ω.take td.df.rootSlot)
                 W_star.size = 2 ^ shape.numRoundsK ∧
                 E_star.size = 2 ^ shape.numRoundsK ∧
                 ¬ shape.SatRelaxedConstraints (W_star.extract 0 shape.numAux) (E_star.extract 0 shape.numCons)
                     (C.rnifsOps.instU td.U) (C.rnifsOps.instX td.U) ∧
                 MLE.innerProd W_star (EqPoly.evals td.df.rU) +
                     td.df.alpha * MLE.innerProd E_star (EqPoly.evals td.df.rU) =
                   td.prf.wU + td.df.alpha * td.prf.eU)] := by
        refine prEvent_mono _ _ _ fun ω hEv => ?_
        by_cases hRE : (spartanCombEval ω progDet {}).2.rootExpHit = true
        · exact Or.inl hRE
        · right
          have hRE_f : (spartanCombEval ω progDet {}).2.rootExpHit = false := Bool.eq_false_iff.mpr hRE
          rcases hEv with ⟨b, v, sp, w1, rW1, e1, rE1, _, hRun, hRoot, hDec, hIncC, _, hCandEq, hEvalEq⟩
          have td := Classical.choice (spartan_trace_spec hTrOps shape ck detProver ω v hRun)
          have hspEq : sp = td.df.toStage4 :=
            Option.some.inj (hDec.symm.trans (by simp [decode, spartanDecodeStage4, td.hDecodeFull]))
          subst hspEq
          have hbEq : b = td.df.rootSlot :=
            Option.some.inj (hRoot.symm.trans (by simp [rootSlotOf, spartanRootSlotOf, td.hDecodeFull]))
          subst hbEq
          have hIncA : listStrictlyInc td.df.toStage4.slotsThroughAlpha = true := by
            rw [SpartanAux.decodedSpartan_slotsThroughAlpha_eq_take td.df]
            exact SpartanAux.listStrictlyInc_take_of_listStrictlyInc _ _ hIncC
          obtain ⟨hPrefLen, hWSz, hESz, tail, v0, _, _, _, hRun0, hRoot0, _, _, _, _, hUnsat0⟩ :=
            hCand td.df.rootSlot (ω.take td.df.rootSlot) w1 rW1 e1 rE1 hCandEq
          have td0 := Classical.choice (spartan_trace_spec hTrOps shape ck detProver
            (ω.take td.df.rootSlot ++ tail) v0 hRun0)
          have hRoot0Eq : td0.df.rootSlot = td.df.rootSlot :=
            Option.some.inj ((by simp [rootSlotOf, spartanRootSlotOf, td0.hDecodeFull] :
              rootSlotOf v0 = some td0.df.rootSlot).symm.trans hRoot0)
          have hAgree : ∀ i < td0.df.rootSlot,
              (ω.take td.df.rootSlot ++ tail).getD i default = ω.getD i default := by
            intro i hi
            have hi' : i < (ω.take td.df.rootSlot).length := by omega
            have hi2 : i < td.df.rootSlot := by omega
            simp only [List.getD_eq_getElem?_getD, List.getElem?_append_left hi',
              List.getElem?_take_of_lt hi2]
          have hUEq : td0.U = td.U := SpartanAux.spartan_trace_U_eq_of_root_agree td0 td hRoot0Eq hAgree
          have hNotSat0 : ¬ shape.SatRelaxedConstraints
              (w1.extract 0 shape.numAux) (e1.extract 0 shape.numCons) v0.1.1 v0.1.2.1 := by
            intro hSat
            have ht := (spartanIsSat_eq_true_iff shape v0 w1 rW1 e1 rE1).mpr hSat
            simp [hUnsat0] at ht
          rw [td0.hViewProj, hUEq] at hNotSat0
          obtain ⟨_, _, hwU, heU⟩ := SpartanAux.spartanDecodeFull_fields hTrOps.modLimbs hTrOps.ofCanonical
            hTrOps.fallbackZero hTrOps.fallbackOne _ _ _ _ td.df td.hDecodeFull
          rw [td.hViewProj] at hwU heU
          dsimp only [spartanEraseSNARK] at hwU heU
          refine ⟨hRE_f, v, hRun, td, hIncA, ?_⟩
          have hyEq : yStar td.df.rootSlot (ω.take td.df.rootSlot) = (w1, e1) := by
            dsimp only [yStar]; rw [hCandEq]
          rw [hyEq]
          refine ⟨hWSz, hESz, hNotSat0, ?_⟩
          simpa only [DecodedSpartanFull.toStage4, hwU, heU] using hEvalEq
      refine hSub.trans ?_
      have hUnionOr : ∀ (P R : List Digest32 → Prop),
          Pr{let ω ← sampleList (Ans := Digest32) N_max}[P ω ∨ R ω] ≤
          Pr{let ω ← sampleList (Ans := Digest32) N_max}[P ω] +
          Pr{let ω ← sampleList (Ans := Digest32) N_max}[R ω] := fun P R => by
        simp_rw [prEvent_eq_evalDist_of_discrete]
        exact MeasureTheory.measure_union_le _ _
      exact (hUnionOr _ _).trans (add_le_add le_rfl hRbr)
    have hStage4 := stage4DoubleCheck_fail_le hH hA rootSlotOf (spartanIsSat shape)
      (spartan_slotUniqueAfterProver_root hTrOps shape ck detProver)
      hRootSlot (FieldModel.modulus F - 1) le_rfl stages123Err hStages123
    have hComb := spartan_combined_rForb_rootExp_le hTrOps shape ck detProver hQ
    have hArith := spartan_error_arith shape (nMod := FieldModel.modulus F) (Q := Q)
      hTrOps.two_pow_254_lt_mod (hTrOps.modLimbs_toNat ▸ hTrOps.modLimbs_lt) hK62 hNmax
    refine (MeasureTheory.lintegral_mono_ae
      (evalDist.ae_of_forall_mem_support _ _ MeasurableSet.of_discrete fun ω hωSup => ?_)).trans
      (show (∫⁻ ω, ((if (spartanCombEval ω progDet {}).2.rForbHit = true then (1 : ℝ≥0∞) else 0) +
          (match runView progDet ω with
           | none => 0
           | some v0 =>
               match decode v0 with
               | none => 0
               | some sp0 =>
                   if listStrictlyInc sp0.slotsThroughC = true ∧ sp0.hasAlpha = true then
                     Pr{let x ← (evalPureRew progDet N_max
                       (stage4DoubleCheck decode rootSlotOf (spartanIsSat shape)
                         (FieldModel.modulus F - 1) v0))}[x.1 = none]
                   else 0)) ∂𝒟[sampleList (Ans := Digest32) N_max]) ≤
        spartanROMError (FieldModel.modulus F) shape Q from ?_)
    · cases hDet : evalDetPure (fun _ d => d) default progDet ω with
      | mk initOpt ans0 =>
          cases initOpt with
          | none =>
              simp only [prEvent_pure, Option.isSome_none, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
              exact zero_le
          | some triple =>
              rcases triple with ⟨U0, proj0, slots0⟩
              let v0 : Stage4View (F × Array F × RelaxedR1CSSNARK Unit F) := (proj0, slots0, ans0)
              have hRun0 : runView progDet ω = some v0 := by
                simp only [runView, hDet, Option.map_some]; rfl
              have td0 := Classical.choice (spartan_trace_spec hTrOps shape ck detProver ω v0 hRun0)
              have hU0Eq : U0 = td0.U := by
                have h1 : (evalDetPure (fun _ d => d) default progDet ω).1 = some (U0, proj0, slots0) :=
                  congrArg Prod.fst hDet
                dsimp only [evalDetPure] at h1
                rw [td0.hOut] at h1
                simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at h1
                exact h1.1.symm
              by_cases hfh : (spartanCombEval ω progDet {}).2.rForbHit = true
              · simp only [hfh, ↓reduceIte]
                exact (prEvent_le_one _).trans le_self_add
              · have hfh_f : (spartanCombEval ω progDet {}).2.rForbHit = false :=
                  Bool.eq_false_iff.mpr hfh
                have hInc : listStrictlyInc td0.df.toStage4.slotsThroughC = true :=
                  spartan_slotsThroughC_strictlyInc_of_not_rForbHit hTrOps shape ck detProver ω v0 td0 hfh_f
                have hDec0 : decode v0 = some td0.df.toStage4 := by
                  simp [decode, spartanDecodeStage4, td0.hDecodeFull]
                have hHasA : td0.df.toStage4.hasAlpha = true := rfl
                simp only [hfh_f, Bool.false_eq_true, ↓reduceIte, zero_add, hRun0, hDec0, hInc, hHasA,
                  and_self]
                have hRewUnf : rewinder v0 =
                    stage4DoubleCheck decode rootSlotOf (spartanIsSat shape) (FieldModel.modulus F - 1) v0 >>=
                      fun out? =>
                        match out? with
                        | none => pure none
                        | some (.dlr coeffs) =>
                            pure (some (.inr (castIPABasisDlr (SpartanAux.shape_ipaKeySize_eq_pow2 shape).1.symm coeffs)))
                        | some (.single _ _) => pure none
                        | some (.splitWE wVec rW eVec rE) =>
                            pure (some (.inl { W := wVec, E := eVec, rW := rW, rE := rE })) := by
                  dsimp only [rewinder, spartanRewinder, decode, rootSlotOf]
                  rw [ite_eq_right (show ¬ 182 * 2 ^ 121 ≤ Q + spartanVerifQueryBound shape from hLarge)]
                  rfl
                change Pr{let r ← (evalPureRew progDet N_max (rewinder v0) >>= fun p =>
                    pure ((some U0, p.1), 1 + p.2))}[(r.1.1.isSome && !okPred r.1) = true] ≤ _
                rw [hRewUnf, evalPureRew_bind, bind_assoc, prEvent_bind_eq_lintegral]
                swap
                · exact Measurable.of_discrete
                have hProbEq :
                    Pr{let x ← (evalPureRew progDet N_max
                        (stage4DoubleCheck decode rootSlotOf (spartanIsSat shape)
                          (FieldModel.modulus F - 1) v0))}[x.1 = none] =
                      ∫⁻ x, (if x.1 = none then (1 : ℝ≥0∞) else 0)
                        ∂𝒟[evalPureRew progDet N_max
                          (stage4DoubleCheck decode rootSlotOf (spartanIsSat shape)
                            (FieldModel.modulus F - 1) v0)] := by
                  rw [prEvent_eq_evalDist_of_discrete, ← MeasureTheory.lintegral_indicator_one MeasurableSet.of_discrete]
                  refine MeasureTheory.lintegral_congr fun _ => ?_
                  simp only [Set.indicator_apply, Pi.one_apply, Set.mem_ofPred_eq]
                rw [hProbEq]
                refine MeasureTheory.lintegral_mono_ae
                  (evalDist.ae_of_forall_mem_support _ _ MeasurableSet.of_discrete fun ⟨opt, c1⟩ hmem => ?_)
                cases opt with
                | none =>
                    simp only [↓reduceIte]
                    exact prEvent_le_one _
                | some out =>
                    cases out with
                    | single a r =>
                        exact False.elim (stage4DoubleCheck_ne_single progDet N_max decode rootSlotOf
                          (spartanIsSat shape) (FieldModel.modulus F - 1) v0 a r c1 hmem)
                    | dlr coeffs =>
                        simp only [evalPureRew_pure, pure_bind, prEvent_pure, Option.isSome_some,
                          Bool.true_and, reduceCtorEq, ↓reduceIte]
                        have hMemRew : (some (.inr (castIPABasisDlr
                            (SpartanAux.shape_ipaKeySize_eq_pow2 shape).1.symm coeffs)), c1 + 0) ∈
                            support (evalPureRew progDet N_max (rewinder v0)) := by
                          rw [hRewUnf]
                          exact (SpartanAux.mem_support_evalPureRew_bind _ _ _ _ _ _).mpr
                            ⟨some (.dlr coeffs), c1, 0, hmem, by simp [evalPureRew_pure], rfl⟩
                        obtain ⟨U0', uIpa', hlen', hU0'Eq, hDeriveU', hSnd⟩ :=
                          spartan_stage4DoubleCheck_sound hTrOps shape ck hKey detProver
                            (FieldModel.modulus F) Q N_max ω v0 hRun0 _ _ hMemRew
                        have hUeq : uIpa' = uIpa := Option.some.inj (hDeriveU'.symm.trans hU)
                        subst hUeq
                        subst hMod_inst
                        have hOkT : okPred (some U0, some (.inr (castIPABasisDlr
                            (SpartanAux.shape_ipaKeySize_eq_pow2 shape).1.symm coeffs))) = true := by
                          dsimp only [okPred, spartanOkPred]
                          exact @decide_eq_true _ (Classical.propDecidable _) hSnd
                        simp [hOkT]
                    | splitWE wVec rW eVec rE =>
                        simp only [evalPureRew_pure, pure_bind, prEvent_pure, Option.isSome_some,
                          Bool.true_and, reduceCtorEq, ↓reduceIte]
                        have hMemRew : (some (.inl ({ W := wVec, E := eVec, rW := rW, rE := rE } : RelaxedR1CSWitness F)), c1 + 0) ∈
                            support (evalPureRew progDet N_max (rewinder v0)) := by
                          rw [hRewUnf]
                          exact (SpartanAux.mem_support_evalPureRew_bind _ _ _ _ _ _).mpr
                            ⟨some (.splitWE wVec rW eVec rE), c1, 0, hmem, by simp [evalPureRew_pure], rfl⟩
                        obtain ⟨U0', _, _, hU0'Eq, _, hSnd⟩ :=
                          spartan_stage4DoubleCheck_sound hTrOps shape ck hKey detProver
                            (FieldModel.modulus F) Q N_max ω v0 hRun0 _ _ hMemRew
                        have hU0'Is : U0' = U0 := by
                          rw [td0.hOut] at hU0'Eq
                          simp only [Option.map_some, Option.some.injEq] at hU0'Eq
                          exact hU0'Eq.symm.trans hU0Eq.symm
                        subst hU0'Is
                        have hOkT : okPred (some U0', some (.inl { W := wVec, E := eVec, rW := rW, rE := rE })) = true := by
                          dsimp only [okPred, spartanOkPred]
                          exact @decide_eq_true _ (Classical.propDecidable _) hSnd
                        simp [hOkT]
    · calc (∫⁻ ω, ((if (spartanCombEval ω progDet {}).2.rForbHit = true then (1 : ℝ≥0∞) else 0) +
              (match runView progDet ω with
               | none => 0
               | some v0 =>
                   match decode v0 with
                   | none => 0
                   | some sp0 =>
                       if listStrictlyInc sp0.slotsThroughC = true ∧ sp0.hasAlpha = true then
                         Pr{let x ← (evalPureRew progDet N_max
                           (stage4DoubleCheck decode rootSlotOf (spartanIsSat shape)
                             (FieldModel.modulus F - 1) v0))}[x.1 = none]
                       else 0)) ∂𝒟[sampleList (Ans := Digest32) N_max])
          = Pr{let ω ← sampleList (Ans := Digest32) N_max}[
              (spartanCombEval ω progDet {}).2.rForbHit = true] +
            (∫⁻ ω, (match runView progDet ω with
               | none => 0
               | some v0 =>
                   match decode v0 with
                   | none => 0
                   | some sp0 =>
                       if listStrictlyInc sp0.slotsThroughC = true ∧ sp0.hasAlpha = true then
                         Pr{let x ← (evalPureRew progDet N_max
                           (stage4DoubleCheck decode rootSlotOf (spartanIsSat shape)
                             (FieldModel.modulus F - 1) v0))}[x.1 = none]
                       else 0) ∂𝒟[sampleList (Ans := Digest32) N_max]) := by
            rw [MeasureTheory.lintegral_add_left Measurable.of_discrete]
            congr 1
            rw [prEvent_eq_evalDist_of_discrete, ← MeasureTheory.lintegral_indicator_one MeasurableSet.of_discrete]
            refine MeasureTheory.lintegral_congr fun _ => ?_
            simp only [Set.indicator_apply, Pi.one_apply, Set.mem_ofPred_eq]
        _ ≤ Pr{let ω ← sampleList (Ans := Digest32) N_max}[
              (spartanCombEval ω progDet {}).2.rForbHit = true] +
            (((2 * shape.numRoundsK * (40 + shape.numRoundsK) + 6 * shape.numRoundsK + 201 : Nat) : ℝ≥0∞) *
                (Q + 1 : ℝ≥0∞) / ((FieldModel.modulus F - 1 : Nat) : ℝ≥0∞) +
              (Pr{let ω ← sampleList (Ans := Digest32) N_max}[
                (spartanCombEval ω progDet {}).2.rootExpHit = true] + rbrBound)) := by
            refine add_le_add le_rfl (le_trans (le_of_eq (MeasureTheory.lintegral_congr fun ω => ?_)) hStage4)
            dsimp only [progDet, spartanProgDet, decode, rootSlotOf, N_max]
            cases runView (detProver >>= spartanVerifDet (C := C) trOps shape ck) ω with
            | none => rfl
            | some v0 =>
                dsimp only
                cases spartanDecodeStage4 hTrOps.modLimbs hTrOps.ofCanonical
                  hTrOps.fallbackZero hTrOps.fallbackOne shape v0 <;> rfl
        _ = (Pr{let ω ← sampleList (Ans := Digest32) N_max}[
                (spartanCombEval ω progDet {}).2.rForbHit = true] +
             Pr{let ω ← sampleList (Ans := Digest32) N_max}[
                (spartanCombEval ω progDet {}).2.rootExpHit = true]) +
            ((2 * shape.numRoundsK * (40 + shape.numRoundsK) + 6 * shape.numRoundsK + 201 : Nat) : ℝ≥0∞) *
              (Q + 1 : ℝ≥0∞) / ((FieldModel.modulus F - 1 : Nat) : ℝ≥0∞) +
            rbrBound := by ring
        _ ≤ (((Q + spartanNumRatchets shape) * (Q + spartanNumRatchets shape - 1) / 2 : Nat) : ℝ≥0∞) /
              (2 ^ 256 : ℝ≥0∞) +
            ((Q + spartanNumSqueezes shape : Nat) : ℝ≥0∞) * squeezeTailBound +
            ((2 * shape.numRoundsK * (40 + shape.numRoundsK) + 6 * shape.numRoundsK + 201 : Nat) : ℝ≥0∞) *
              (Q + 1 : ℝ≥0∞) / ((FieldModel.modulus F - 1 : Nat) : ℝ≥0∞) +
            rbrBound := by
            refine add_le_add (add_le_add (hComb.trans le_self_add) le_rfl) le_rfl
        _ ≤ spartanROMError (FieldModel.modulus F) shape Q := hArith

private theorem generic_spartan_rom_knowledge_soundness
    {F Comm Jac CK StdInst RelInst G : Type}
    [FieldModel F] [Fintype F] [TranscriptField F] [AddCommGroup G]
    [C : LawfulCommitmentCurve F Comm Jac CK StdInst RelInst G]
    {trOps : ROTranscriptOps F Comm}
    (hTrOps : LawfulROTranscriptOps F Comm C.ipaOps.affineIsOnCurve trOps)
    (h3 : 3 * (FieldModel.modulus F - 1) ≤ 2 ^ 256)
    (shape : R1CSShape F) (hwf : shape.isWellFormed = true)
    (ck : CK) (hKey : LawfulCommitmentKey (C := C) ck)
    (uIpa : Comm) (hU : C.deriveU? = some uIpa)
    (hck : shape.ipaKeySize ≤ (C.ckGens ck).size) (hUS : shape.ipaKeySize * 64 < USize.size)
    (Q : Nat)
    (instMod : Module F G) (hMod_inst : instMod = FieldModel.moduleOfOrderDvd hKey.order_dvd)
    (prover : OracleComp (unifSpec + Sha256ROSpec)
      (ROTranscript × RelInst × RelaxedR1CSSNARK Comm F))
    (hQ : IsROQueryBound prover Q) :
    let rewinder := spartanRewinder hTrOps.modLimbs hTrOps.ofCanonical
      hTrOps.fallbackZero hTrOps.fallbackOne (FieldModel.modulus F) shape Q
    let progFull := spartanProgFull (C := C) trOps shape ck prover
    Rewinding.expectedCalls (runROMExtractionExperiment (fun _ a => a) progFull rewinder) ≤
      18 * (Q + 1 : ℝ≥0∞) * (5 : ℝ≥0∞) ^ shape.numRoundsK ∧
    Pr{let x ← (simulateQ
        ((QueryImpl.ofLift unifSpec (StateT Sha256ROSpec.QueryCache ProbComp)) +
          Sha256ROSpec.randomOracle) progFull).run' ∅}[x.isSome] ≤
      spartanROMError (FieldModel.modulus F) shape Q +
      Pr{let ok ← do
           let ((full?, out?), _) ← runROMExtractionExperiment (fun _ a => a) progFull rewinder
           pure (match full?, out? with
             | some U, some (.inl W) =>
                 (Classical.propDecidable
                   (CommitmentModel.SatRelaxedAt (C := C) shape.ipaKeySize shape.ipaKeySize shape ck U W)).decide
             | some _, some (.inr coeffs) =>
                 (Classical.propDecidable (coeffs ≠ 0 ∧
                   DiscreteLogRelation.representationEval
                     (ipaBasis (F := F) (G := G) (C := C) ck uIpa shape.ipaKeySize hck) coeffs = 0)).decide
             | _, _ => false)}[ok = true] := by
  intro rewinder progFull
  let okPred := spartanOkPred (C := C) shape ck uIpa hck instMod
  have hBound_core : ∀ (cc : IndexedUnifSpec.QueryCache),
      let progDet := freezeCoins (tapeOfCache cc) progFull (fun _ => 0)
      Rewinding.expectedCalls (runDetROMExtractionExperiment (fun _ a => a) progDet rewinder) ≤
        18 * (Q + 1 : ℝ≥0∞) * (5 : ℝ≥0∞) ^ shape.numRoundsK ∧
      Pr{let r ← runDetROMExtractionExperiment (fun _ a => a) progDet rewinder}[
          (r.1.1.isSome && !okPred r.1) = true] ≤
        spartanROMError (FieldModel.modulus F) shape Q := by
    intro cc progDet
    let tape := tapeOfCache cc
    let oaDet := freezeCoins tape prover (fun _ => 0)
    have hQoa : OracleComp.IsTotalQueryBound oaDet Q :=
      isTotalQueryBound_freezeCoins tape prover (fun _ => 0) Q hQ
    have hprog_eq : progDet = spartanProgDet (C := C) trOps shape ck oaDet :=
      freezeCoins_spartanProgFull (C := C) trOps shape ck prover tape (fun _ => 0)
    rw [hprog_eq]
    exact spartan_det_bounds (C := C) hTrOps h3 shape hwf ck hKey uIpa hU hck hUS instMod hMod_inst oaDet hQoa
  have hfreeze := evalDistEq_runROMExtractionExperiment_freezeCoins
    (fun (_ : Sha256ROSpec.Domain) (a : Digest32) => a) progFull rewinder
  refine ⟨?_, ?_⟩
  · rw [Rewinding.expectedCalls_eq_of_evalDistEq hfreeze]
    exact expectedCalls_bind_le_of_forall _ _ (18 * (Q + 1 : ℝ≥0∞) * (5 : ℝ≥0∞) ^ shape.numRoundsK)
      fun cc _ => (hBound_core cc).1
  · have hmarg := runROMExtractionExperiment_reference_marginal
      (fun (_ : Sha256ROSpec.Domain) (a : Digest32) => a)
      (fun _ => by rw [id_map']) progFull rewinder
    have haccept_eq :
        Pr{let x ← (simulateQ
            ((QueryImpl.ofLift unifSpec (StateT Sha256ROSpec.QueryCache ProbComp)) +
              Sha256ROSpec.randomOracle) progFull).run' ∅}[x.isSome] =
          Pr{let r ← runROMExtractionExperiment (fun _ a => a) progFull rewinder}[r.1.1.isSome] := by
      have h1 := hmarg.prEvent_eq (fun o => o.isSome = true)
      rw [prEvent_map, prEvent_map] at h1
      refine Eq.trans ?_ h1.symm
      exact _root_.prEvent_congr _ _ _ fun x => by simp [Option.isSome_map]
    have hbad_full :
        Pr{let r ← runROMExtractionExperiment (fun _ a => a) progFull rewinder}[
            (r.1.1.isSome && !okPred r.1) = true] ≤
          spartanROMError (FieldModel.modulus F) shape Q := by
      rw [hfreeze.prEvent_eq]
      exact prEvent_bind_le_of_forall _ _ _ _ fun cc _ => (hBound_core cc).2
    calc Pr{let x ← (simulateQ
            ((QueryImpl.ofLift unifSpec (StateT Sha256ROSpec.QueryCache ProbComp)) +
              Sha256ROSpec.randomOracle) progFull).run' ∅}[x.isSome]
        = Pr{let r ← runROMExtractionExperiment (fun _ a => a) progFull rewinder}[r.1.1.isSome] :=
            haccept_eq
      _ ≤ Pr{let r ← runROMExtractionExperiment (fun _ a => a) progFull rewinder}[
              (r.1.1.isSome && !okPred r.1) = true] +
            Pr{let r ← runROMExtractionExperiment (fun _ a => a) progFull rewinder}[
              okPred r.1 = true] :=
            prEvent_le_and_not_add (runROMExtractionExperiment (fun _ a => a) progFull rewinder)
              (fun r => r.1.1.isSome) (fun r => okPred r.1)
      _ ≤ spartanROMError (FieldModel.modulus F) shape Q + _ := by
            gcongr
            refine le_of_eq ?_
            rw [map_eq_bind_pure_comp]
            refine congrArg prEvent (bind_congr fun ⟨⟨full?, out?⟩, _⟩ => ?_)
            simp only [Function.comp_def, okPred, spartanOkPred]
            rcases full? with _ | U <;> rcases out? with _ | ⟨W | coeffs⟩ <;> rfl

set_option linter.unusedVariables false in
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
  refine ⟨spartanRewinder lawfulVestaROTranscriptOps.modLimbs
    lawfulVestaROTranscriptOps.ofCanonical lawfulVestaROTranscriptOps.fallbackZero
    lawfulVestaROTranscriptOps.fallbackOne Pasta.q shape Q, ?_⟩
  intro ck hPed uIpa hU hck hUS prover hQ progFull
  let : Module VestaFp Pallas.PallasCurve := FieldModel.moduleOfOrderDvd hPed.order_dvd
  have hres := generic_spartan_rom_knowledge_soundness
    (F := VestaFp) (C := Pallas.instLawfulCommitmentCurvePallas)
    lawfulVestaROTranscriptOps spartan_three_mul_pasta_q_sub_one_le
    shape hwf ck hPed uIpa hU hck hUS Q
    (FieldModel.moduleOfOrderDvd hPed.order_dvd) rfl prover hQ
  have hrew_eq :
      spartanRewinder lawfulVestaROTranscriptOps.modLimbs lawfulVestaROTranscriptOps.ofCanonical
        lawfulVestaROTranscriptOps.fallbackZero lawfulVestaROTranscriptOps.fallbackOne
        (FieldModel.modulus VestaFp) shape Q =
      spartanRewinder lawfulVestaROTranscriptOps.modLimbs lawfulVestaROTranscriptOps.ofCanonical
        lawfulVestaROTranscriptOps.fallbackZero lawfulVestaROTranscriptOps.fallbackOne
        Pasta.q shape Q := rfl
  have herr_eq : spartanROMError (FieldModel.modulus VestaFp) shape Q = spartanROMError Pasta.q shape Q := rfl
  dsimp only at hres
  rw [hrew_eq, herr_eq] at hres
  have hprog_eq :
      progFull =
      spartanProgFull (C := Pallas.instLawfulCommitmentCurvePallas)
        vestaROTranscriptOps shape ck prover := rfl
  rw [hprog_eq]
  refine ⟨hres.1, hres.2.trans_eq ?_⟩
  refine congrArg (spartanROMError Pasta.q shape Q + ·) ?_
  refine congrArg prEvent (bind_congr fun ⟨⟨full?, out?⟩, _⟩ => ?_)
  simp only [pure_bind]
  rcases full? with _ | U <;> rcases out? with _ | ⟨W | coeffs⟩ <;> rfl

set_option linter.unusedVariables false in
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
  refine ⟨spartanRewinder lawfulPallasROTranscriptOps.modLimbs
    lawfulPallasROTranscriptOps.ofCanonical lawfulPallasROTranscriptOps.fallbackZero
    lawfulPallasROTranscriptOps.fallbackOne Pasta.p shape Q, ?_⟩
  intro ck hPed uIpa hU hck hUS prover hQ progFull
  let : Module PallasFp Vesta.VestaCurve := FieldModel.moduleOfOrderDvd hPed.order_dvd
  have hres := generic_spartan_rom_knowledge_soundness
    (F := PallasFp) (C := Vesta.instLawfulCommitmentCurveVesta)
    lawfulPallasROTranscriptOps spartan_three_mul_pasta_p_sub_one_le
    shape hwf ck hPed uIpa hU hck hUS Q
    (FieldModel.moduleOfOrderDvd hPed.order_dvd) rfl prover hQ
  have hrew_eq :
      spartanRewinder lawfulPallasROTranscriptOps.modLimbs lawfulPallasROTranscriptOps.ofCanonical
        lawfulPallasROTranscriptOps.fallbackZero lawfulPallasROTranscriptOps.fallbackOne
        (FieldModel.modulus PallasFp) shape Q =
      spartanRewinder lawfulPallasROTranscriptOps.modLimbs lawfulPallasROTranscriptOps.ofCanonical
        lawfulPallasROTranscriptOps.fallbackZero lawfulPallasROTranscriptOps.fallbackOne
        Pasta.p shape Q := rfl
  have herr_eq : spartanROMError (FieldModel.modulus PallasFp) shape Q = spartanROMError Pasta.p shape Q := rfl
  dsimp only at hres
  rw [hrew_eq, herr_eq] at hres
  have hprog_eq :
      progFull =
      spartanProgFull (C := Vesta.instLawfulCommitmentCurveVesta)
        pallasROTranscriptOps shape ck prover := rfl
  rw [hprog_eq]
  refine ⟨hres.1, hres.2.trans_eq ?_⟩
  refine congrArg (spartanROMError Pasta.p shape Q + ·) ?_
  refine congrArg prEvent (bind_congr fun ⟨⟨full?, out?⟩, _⟩ => ?_)
  simp only [pure_bind]
  rcases full? with _ | U <;> rcases out? with _ | ⟨W | coeffs⟩ <;> rfl

end BellaNova.Nova.Protocol

end
