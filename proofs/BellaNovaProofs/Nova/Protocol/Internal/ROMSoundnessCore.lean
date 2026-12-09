module

public import BellaNovaProofs.Nova.Protocol.Defs
public import BellaNovaProofs.Nova.Protocol.TranscriptROM
public import BellaNovaProofs.Nova.Protocol.SpartanSecurity

/-!
# Internal Core Engine for Adaptive ROM Soundness (`ROMSoundnessCore`)

Frozen internal building blocks shared across `ROMSoundness`, `ROMSoundnessEngine`,
`ROMSoundnessIPA`, and `ROMSoundnessSpartan`: eager-tape `detEval`, `Sha256ROSpec`
tracked evaluation (`detTrackedEval`), 255-bit digest splitting, pre-sampling uniformity,
`collectLGood` stopping-time engine, arbitrary-pivot `RowBasis` linear algebra, and
generalized `foldedTargetSet` / `ValidBlockResSet` combiners.
-/

@[expose] public section

namespace BellaNova.Nova.Protocol

open BellaNova BellaNova.Nova OracleComp OracleSpec
open scoped ENNReal

/-- Internal alias definitionally equal to `SeededRerunSpec`. -/
abbrev InternalSeededRerunSpec (Ans Proj : Type) : OracleSpec (List Ans) :=
  List Ans →ₒ (Option (Proj × List Nat) × List Ans)

/-- Internal alias definitionally equal to `GroupBlindROMRewinder`. -/
abbrev InternalROMRewinder (Ans Proj Out : Type) : Type :=
  (Proj × List Nat × List Ans) → OracleComp (unifSpec + InternalSeededRerunSpec Ans Proj) (Option Out)

def detStepRO {ι Ans : Type} [DecidableEq ι] [SampleableType Ans]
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

def evalDetSeededRerunSpec {ι Ans Full Proj : Type} [DecidableEq ι] [SampleableType Ans]
    {roSpec : OracleSpec ι}
    (projAns : (i : ι) → Ans → roSpec.Range i)
    (progDet : OracleComp roSpec (Option (Full × Proj × List ι)))
    (ansSeed : List Ans) :
    ProbComp (Option (Full × Proj × List Nat) × List Ans) := do
  let (out, (_, births', realized')) ←
    (simulateQ (detStepRO projAns ansSeed) progDet).run (∅, fun _ => none, #[])
  let mapped := out.map fun (full, proj, forkQs) =>
    (full, proj, forkQs.filterMap births')
  pure (mapped, realized'.toList)

def runDetROMExtractionExperiment {ι Ans Full Proj Out : Type}
    [DecidableEq ι] [SampleableType Ans] {roSpec : OracleSpec ι}
    (projAns : (i : ι) → Ans → roSpec.Range i)
    (progDet : OracleComp roSpec (Option (Full × Proj × List ι)))
    (rewinder : InternalROMRewinder Ans Proj Out) :
    ProbComp ((Option Full × Option Out) × Nat) := do
  let (initOpt, ans0) ← evalDetSeededRerunSpec projAns progDet []
  match initOpt with
  | none => pure ((none, none), 1)
  | some (full0, proj0, slots0) =>
      let liftCoins : QueryImpl unifSpec (StateT Nat ProbComp) :=
        ⟨fun n => StateT.lift ($[0..n])⟩
      let runHandler : QueryImpl (InternalSeededRerunSpec Ans Proj) (StateT Nat ProbComp) :=
        ⟨fun ansSeed => do
          modify (· + 1)
          let (optTriple, ansList) ← StateT.lift (evalDetSeededRerunSpec projAns progDet ansSeed)
          pure (optTriple.map fun (_, proj, slots) => (proj, slots), ansList)⟩
      let (out?, extraCalls) ←
        (simulateQ (liftCoins + runHandler) (rewinder (proj0, slots0, ans0))).run 0
      pure ((some full0, out?), 1 + extraCalls)


/-! ### Step 3a: Pure Eager-Tape Equivalence (`detEval` / `sampleList`) (`private`) -/

def sampleList {Ans : Type} [SampleableType Ans] : Nat → ProbComp (List Ans)
  | 0 => pure []
  | n + 1 => do
      let a ← ($ᵗ Ans : ProbComp Ans)
      let rest ← sampleList n
      pure (a :: rest)

lemma length_of_mem_support_sampleList {Ans : Type} [SampleableType Ans] :
    ∀ (n : Nat) (xs : List Ans), xs ∈ support (sampleList n) → xs.length = n
  | 0, xs, hx => by
      simp only [sampleList, support_pure, Set.mem_singleton_iff] at hx
      subst hx
      rfl
  | n + 1, xs, hx => by
      simp only [sampleList, mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at hx
      obtain ⟨a, _, rest, hrest, rfl⟩ := hx
      simp [length_of_mem_support_sampleList n rest hrest]

lemma evalDistEq_sampleList_add {Ans : Type} [SampleableType Ans] (m n : Nat) :
    (sampleList (Ans := Ans) (m + n)) =ᵈ
      (do
        let xs ← (sampleList (Ans := Ans) m)
        let ys ← (sampleList (Ans := Ans) n)
        pure (xs ++ ys)) := by
  induction m with
  | zero =>
      simp only [Nat.zero_add, sampleList, pure_bind, List.nil_append]
      simp [bind_pure]
  | succ m ih =>
      simp only [Nat.succ_add, sampleList, bind_assoc]
      refine EvalDistEq.bind_right ($ᵗ Ans) fun a => ?_
      refine ((ih.bind_left fun ys => pure (a :: ys))).trans ?_
      simp [pure_bind]

lemma evalDistEq_sampleList_split {Ans : Type} [SampleableType Ans] (j k : Nat) :
    (sampleList (Ans := Ans) (j + 1 + k)) =ᵈ
      (do
        let pref ← (sampleList (Ans := Ans) j)
        let a ← ($ᵗ Ans : ProbComp Ans)
        let suff ← (sampleList (Ans := Ans) k)
        pure (pref ++ [a] ++ suff)) := by
  refine (evalDistEq_sampleList_add (Ans := Ans) (j + 1) k).trans ?_
  have h1 : (sampleList (Ans := Ans) (j + 1)) =ᵈ
      (do let pref ← (sampleList (Ans := Ans) j); let a ← ($ᵗ Ans : ProbComp Ans); pure (pref ++ [a])) := by
    refine (evalDistEq_sampleList_add (Ans := Ans) j 1).trans ?_
    refine EvalDistEq.bind_right (sampleList (Ans := Ans) j) fun pref => ?_
    simp [sampleList]
  refine (h1.bind_left fun prefA =>
    (do let suff ← (sampleList (Ans := Ans) k); pure (prefA ++ suff))).trans ?_
  simp only [bind_assoc, pure_bind]
  exact EvalDistEq.rfl

def detEval {ι Ans α : Type} [DecidableEq ι] {roSpec : OracleSpec ι}
    (projAns : (i : ι) → Ans → roSpec.Range i) (aDef : Ans)
    (tape : List Ans) (oa : OracleComp roSpec α)
    (cache : roSpec.QueryCache) (births : ι → Option Nat) (realized : Array Ans) :
    α × roSpec.QueryCache × (ι → Option Nat) × Array Ans :=
  OracleComp.construct
    (fun x cache births realized => (x, cache, births, realized))
    (fun q _ ih cache births realized =>
      match cache q with
      | some v => ih v cache births realized
      | none =>
          let a := tape.getD realized.size aDef
          let v := projAns q a
          ih v (cache.cacheQuery q v) (Function.update births q (some realized.size))
            (realized.push a))
    oa cache births realized

lemma detEval_pure {ι Ans α : Type} [DecidableEq ι] {roSpec : OracleSpec ι}
    (projAns : (i : ι) → Ans → roSpec.Range i) (aDef : Ans)
    (tape : List Ans) (x : α) (cache : roSpec.QueryCache) (births : ι → Option Nat)
    (realized : Array Ans) :
    detEval projAns aDef tape (pure x) cache births realized = (x, cache, births, realized) :=
  rfl

lemma detEval_query_bind {ι Ans α : Type} [DecidableEq ι] {roSpec : OracleSpec ι}
    (projAns : (i : ι) → Ans → roSpec.Range i) (aDef : Ans)
    (tape : List Ans) (q : ι) (k : roSpec.Range q → OracleComp roSpec α)
    (cache : roSpec.QueryCache) (births : ι → Option Nat) (realized : Array Ans) :
    detEval projAns aDef tape (liftM (roSpec.query q) >>= k) cache births realized =
      match cache q with
      | some v => detEval projAns aDef tape (k v) cache births realized
      | none =>
          let a := tape.getD realized.size aDef
          let v := projAns q a
          detEval projAns aDef tape (k v) (cache.cacheQuery q v)
            (Function.update births q (some realized.size)) (realized.push a) :=
  rfl

lemma detEval_invariants {ι Ans α : Type} [DecidableEq ι]
    {roSpec : OracleSpec ι} (projAns : (i : ι) → Ans → roSpec.Range i) (aDef : Ans)
    (tape : List Ans) (oa : OracleComp roSpec α) :
    ∀ (rem : Nat), OracleComp.IsTotalQueryBound oa rem →
      ∀ (cache : roSpec.QueryCache) (births : ι → Option Nat) (realized : Array Ans),
        realized.size + rem ≤ tape.length →
        realized.toList = tape.take realized.size →
        (∀ q m, births q = some m → m < realized.size) →
        let res := detEval projAns aDef tape oa cache births realized
        realized.size ≤ res.2.2.2.size ∧
        res.2.2.2.size ≤ realized.size + rem ∧
        res.2.2.2.toList = tape.take res.2.2.2.size ∧
        (∀ q m, res.2.2.1 q = some m → m < res.2.2.2.size) := by
  induction oa using OracleComp.inductionOn with
  | pure x =>
      intro rem _ cache births realized _ htake hb
      exact ⟨le_rfl, Nat.le_add_right _ _, htake, hb⟩
  | query_bind q k ih =>
      intro rem hrem cache births realized hlen htake hb
      rw [isTotalQueryBound_query_bind_iff] at hrem
      have hpos : 0 < rem := hrem.1
      rw [detEval_query_bind]
      cases hq : cache q with
      | some v =>
          obtain ⟨h1, h2, h3, h4⟩ :=
            ih v (rem - 1) (hrem.2 v) cache births realized (by omega) htake hb
          exact ⟨h1, le_trans h2 (by omega), h3, h4⟩
      | none =>
          have hlt : realized.size < tape.length := by omega
          let a := tape.getD realized.size aDef
          let v := projAns q a
          have ha : a = tape[realized.size]'hlt := by simp [a, List.getD_eq_getElem?_getD, hlt]
          have htake' : (realized.push a).toList = tape.take (realized.push a).size := by
            simp only [Array.toList_push, Array.size_push]
            rw [List.take_add_one, htake, ha, List.getElem?_eq_getElem hlt]
            simp
          have hb' : ∀ q' m, Function.update births q (some realized.size) q' = some m →
              m < (realized.push a).size := by
            intro q' m hm
            by_cases hqq : q' = q
            · subst hqq
              simp only [Function.update_self, Option.some.injEq] at hm
              subst hm
              simp
            · simp only [Function.update_of_ne hqq] at hm
              have hlt' := hb q' m hm
              simp; omega
          obtain ⟨h1, h2, h3, h4⟩ := ih v (rem - 1) (hrem.2 v) (cache.cacheQuery q v)
            (Function.update births q (some realized.size)) (realized.push a)
            (by simp; omega) htake' hb'
          refine ⟨le_trans (by simp) h1, le_trans h2 (by simp; omega), h3, h4⟩

lemma detEval_birth_unique_agree {ι Ans α : Type} [DecidableEq ι]
    {roSpec : OracleSpec ι} (projAns : (i : ι) → Ans → roSpec.Range i) (aDef : Ans)
    (tape1 tape2 : List Ans) (j : Nat) (htake : ∀ i < j, tape1.getD i aDef = tape2.getD i aDef)
    (oa : OracleComp roSpec α) :
    ∀ (cache : roSpec.QueryCache) (births : ι → Option Nat) (realized : Array Ans),
      realized.size ≤ j →
      (∀ q m, births q = some m → m < realized.size) →
      ∀ (q1 q2 : ι),
        (detEval projAns aDef tape1 oa cache births realized).2.2.1 q1 = some j →
        (detEval projAns aDef tape2 oa cache births realized).2.2.1 q2 = some j →
        q1 = q2 := by
  have hge_stay : ∀ (tape : List Ans) (ob : OracleComp roSpec α) (cache : roSpec.QueryCache)
      (births : ι → Option Nat) (realized : Array Ans),
      j < realized.size →
      ∀ q, births q ≠ some j →
        (detEval projAns aDef tape ob cache births realized).2.2.1 q ≠ some j := by
    intro tape ob
    induction ob using OracleComp.inductionOn with
    | pure x =>
        intro cache births realized _ q hne
        exact hne
    | query_bind q k ih =>
        intro cache births realized hgt q0 hne
        rw [detEval_query_bind]
        cases hq : cache q with
        | some v => exact ih v cache births realized hgt q0 hne
        | none =>
            refine ih _ _ _ _ (by simp; omega) q0 ?_
            by_cases hqq : q0 = q
            · subst hqq
              simp [Function.update_self]; omega
            · simp [Function.update_of_ne hqq, hne]
  induction oa using OracleComp.inductionOn with
  | pure x =>
      intro cache births realized hle hb q1 q2 h1 _
      have := hb q1 j h1
      omega
  | query_bind q k ih =>
      intro cache births realized hle hb q1 q2 h1 h2
      rw [detEval_query_bind] at h1 h2
      cases hq : cache q with
      | some v =>
          rw [hq] at h1 h2
          exact ih v cache births realized hle hb q1 q2 h1 h2
      | none =>
          rw [hq] at h1 h2
          dsimp only at h1 h2
          rcases Nat.lt_or_eq_of_le hle with hlt | heq
          · have ha : tape1.getD realized.size aDef = tape2.getD realized.size aDef :=
              htake realized.size hlt
            rw [← ha] at h2
            refine ih (projAns q (tape1.getD realized.size aDef)) (cache.cacheQuery q _)
              (Function.update births q (some realized.size)) (realized.push _)
              (by simp; omega) ?_ q1 q2 h1 h2
            intro q' m hm
            by_cases hqq : q' = q
            · subst hqq
              simp only [Function.update_self, Option.some.injEq] at hm
              subst hm; simp
            · simp only [Function.update_of_ne hqq] at hm
              have := hb q' m hm; simp; omega
          · rw [heq] at h1 h2
            have hq1 : q1 = q := by
              by_contra hne
              refine hge_stay tape1 (k (projAns q (tape1.getD j aDef))) (cache.cacheQuery q _)
                (Function.update births q (some j)) (realized.push _) (by simp [heq]) q1 ?_ h1
              simp only [Function.update_of_ne hne]
              intro hm
              have := hb q1 j hm; omega
            have hq2 : q2 = q := by
              by_contra hne
              refine hge_stay tape2 (k (projAns q (tape2.getD j aDef))) (cache.cacheQuery q _)
                (Function.update births q (some j)) (realized.push _) (by simp [heq]) q2 ?_ h2
              simp only [Function.update_of_ne hne]
              intro hm
              have := hb q2 j hm; omega
            exact hq1.trans hq2.symm

lemma simulateQ_detStepRO_congr_ge {ι Ans α : Type}
    [DecidableEq ι] [SampleableType Ans] {roSpec : OracleSpec ι}
    (projAns : (i : ι) → Ans → roSpec.Range i) (oa : OracleComp roSpec α) :
    ∀ (pref1 pref2 : List Ans) (cache : roSpec.QueryCache) (births : ι → Option Nat)
      (realized : Array Ans),
      (∀ idx, realized.size ≤ idx → pref1[idx]? = pref2[idx]?) →
      (simulateQ (detStepRO projAns pref1) oa).run (cache, births, realized) =
        (simulateQ (detStepRO projAns pref2) oa).run (cache, births, realized) := by
  induction oa using OracleComp.inductionOn with
  | pure x =>
      intro pref1 pref2 cache births realized _
      simp [simulateQ_pure, StateT.run_pure]
  | query_bind q k ih =>
      intro pref1 pref2 cache births realized hge
      have step_eq : ∀ pref,
          (simulateQ (detStepRO projAns pref) (liftM (roSpec.query q) >>= k)).run
            (cache, births, realized) =
          (match cache q with
          | some v => (simulateQ (detStepRO projAns pref) (k v)).run (cache, births, realized)
          | none =>
              (match pref[realized.size]? with
                | some aSeed => pure aSeed
                | none => ($ᵗ Ans : ProbComp Ans)) >>= fun a =>
                (simulateQ (detStepRO projAns pref) (k (projAns q a))).run
                  (cache.cacheQuery q (projAns q a),
                    Function.update births q (some realized.size), realized.push a)) := by
        intro pref
        rw [simulateQ_bind, simulateQ_spec_query, StateT.run_bind]
        dsimp only [detStepRO]
        simp only [StateT.run_bind, StateT.run_get, pure_bind]
        cases hq : cache.toFn q with
        | some v => simp only [StateT.run_pure, pure_bind]
        | none =>
            cases hseed : pref[realized.size]? with
            | some aSeed => simp only [StateT.run_bind, StateT.run_set, StateT.run_pure, pure_bind]
            | none =>
                simp only [StateT.run_bind, StateT.run_lift, StateT.run_set, StateT.run_pure,
                  bind_assoc, pure_bind]
      rw [step_eq pref1, step_eq pref2]
      cases hq : cache q with
      | some v => exact ih v pref1 pref2 cache births realized hge
      | none =>
          rw [hge realized.size le_rfl]
          refine bind_congr fun a => ?_
          exact ih (projAns q a) pref1 pref2 (cache.cacheQuery q (projAns q a))
            (Function.update births q (some realized.size)) (realized.push a)
            (fun idx hidx => hge idx (by simp at hidx; omega))

lemma detEval_append_extra {ι Ans α : Type} [DecidableEq ι] {roSpec : OracleSpec ι}
    (projAns : (i : ι) → Ans → roSpec.Range i) (aDef : Ans)
    (oa : OracleComp roSpec α) :
    ∀ (rem : Nat), OracleComp.IsTotalQueryBound oa rem →
      ∀ (tape extra : List Ans) (cache : roSpec.QueryCache) (births : ι → Option Nat)
        (realized : Array Ans),
        realized.size + rem ≤ tape.length →
        detEval projAns aDef (tape ++ extra) oa cache births realized =
          detEval projAns aDef tape oa cache births realized := by
  induction oa using OracleComp.inductionOn with
  | pure x =>
      intro _ _ _ _ _ _ _ _
      rfl
  | query_bind q k ih =>
      intro rem hrem tape extra cache births realized hlen
      rw [isTotalQueryBound_query_bind_iff] at hrem
      have hpos : 0 < rem := hrem.1
      rw [detEval_query_bind, detEval_query_bind]
      cases hq : cache q with
      | some v =>
          exact ih v (rem - 1) (hrem.2 v) tape extra cache births realized (by omega)
      | none =>
          have hlt : realized.size < tape.length := by omega
          have hget : (tape ++ extra).getD realized.size aDef = tape.getD realized.size aDef := by
            rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
              List.getElem?_append_left hlt]
          dsimp only
          rw [hget]
          exact ih _ (rem - 1) (hrem.2 _) tape extra (cache.cacheQuery q _)
            (Function.update births q (some realized.size)) (realized.push _)
            (by simp; omega)

lemma simulateQ_detStepRO_evalDistEq_detEval {ι Ans α : Type}
    [DecidableEq ι] [SampleableType Ans] {roSpec : OracleSpec ι}
    (projAns : (i : ι) → Ans → roSpec.Range i) (aDef : Ans)
    (oa : OracleComp roSpec α) :
    ∀ (rem : Nat), OracleComp.IsTotalQueryBound oa rem →
      ∀ (pref : List Ans) (cache : roSpec.QueryCache) (births : ι → Option Nat)
        (realized : Array Ans),
        realized.size ≤ pref.length →
        (simulateQ (detStepRO projAns pref) oa).run (cache, births, realized) =ᵈ
          ((fun suff => detEval projAns aDef (pref ++ suff) oa cache births realized) <$>
            sampleList rem) := by
  induction oa using OracleComp.inductionOn with
  | pure x =>
      intro rem _ pref cache births realized _
      simp only [simulateQ_pure, StateT.run_pure, detEval_pure, map_eq_bind_pure_comp,
        Function.comp_def]
      exact (OracleComp.EvalDistEq.bind_const (sampleList rem) (pure _)).symm
  | query_bind q k ih =>
      intro rem hrem pref cache births realized hpref
      rw [isTotalQueryBound_query_bind_iff] at hrem
      have hpos : 0 < rem := hrem.1
      obtain ⟨rem', rfl⟩ : ∃ rem', rem = rem' + 1 := ⟨rem - 1, by omega⟩
      have hLHS :
          (simulateQ (detStepRO projAns pref) (liftM (roSpec.query q) >>= k)).run
            (cache, births, realized) =
          (match cache q with
          | some v =>
              (simulateQ (detStepRO projAns pref) (k v)).run (cache, births, realized)
          | none =>
              (match pref[realized.size]? with
                | some aSeed => pure aSeed
                | none => ($ᵗ Ans : ProbComp Ans)) >>= fun a =>
                (simulateQ (detStepRO projAns pref) (k (projAns q a))).run
                  (cache.cacheQuery q (projAns q a),
                    Function.update births q (some realized.size), realized.push a)) := by
        rw [simulateQ_bind, simulateQ_spec_query, StateT.run_bind]
        dsimp only [detStepRO]
        simp only [StateT.run_bind, StateT.run_get, pure_bind]
        cases hq : cache.toFn q with
        | some v => simp only [StateT.run_pure, pure_bind]
        | none =>
            cases hseed : pref[realized.size]? with
            | some aSeed => simp only [StateT.run_bind, StateT.run_set, StateT.run_pure, pure_bind]
            | none =>
                simp only [StateT.run_bind, StateT.run_lift, StateT.run_set, StateT.run_pure,
                  bind_assoc, pure_bind]
      rw [hLHS]
      cases hq : cache q with
      | some v =>
          have hstep := ih v rem' (hrem.2 v) pref cache births realized hpref
          refine hstep.trans ?_
          refine EvalDistEq.trans ?_
            ((evalDistEq_sampleList_add (Ans := Ans) rem' 1).symm.map
              (fun suff => detEval projAns aDef (pref ++ suff) (liftM (roSpec.query q) >>= k)
                cache births realized))
          rw [map_eq_bind_pure_comp]
          have hright :
              ((fun suff => detEval projAns aDef (pref ++ suff)
                  (liftM (roSpec.query q) >>= k) cache births realized) <$>
                (do let xs ← sampleList (Ans := Ans) rem'
                    let ys ← sampleList (Ans := Ans) 1
                    pure (xs ++ ys))) =ᵈ
              (do
                let xs ← sampleList (Ans := Ans) rem'
                let a ← ($ᵗ Ans : ProbComp Ans)
                pure (detEval projAns aDef (pref ++ (xs ++ [a]))
                  (liftM (roSpec.query q) >>= k) cache births realized)) := by
            simp only [sampleList, map_bind, map_pure, bind_assoc, pure_bind]
            exact EvalDistEq.rfl
          refine EvalDistEq.trans ?_ hright.symm
          refine EvalDistEq.bind_congr_of_support (sampleList (Ans := Ans) rem') fun suff hsuff => ?_
          have hslen := length_of_mem_support_sampleList rem' suff hsuff
          refine (OracleComp.EvalDistEq.bind_const ($ᵗ Ans : ProbComp Ans) _).symm.trans ?_
          refine EvalDistEq.bind_right ($ᵗ Ans : ProbComp Ans) fun a => ?_
          rw [Function.comp_def, detEval_query_bind, hq]
          dsimp only
          rw [← List.append_assoc,
            detEval_append_extra projAns aDef (k v) rem' (hrem.2 v) (pref ++ suff) [a]
              cache births realized (by simp [hslen]; omega)]
      | none =>
          by_cases hlt : realized.size < pref.length
          · have hsome : pref[realized.size]? = some (pref[realized.size]'hlt) :=
              List.getElem?_eq_getElem hlt
            rw [hsome, pure_bind]
            have hstep := ih (projAns q (pref[realized.size]'hlt)) rem'
              (hrem.2 (projAns q (pref[realized.size]'hlt))) pref
              (cache.cacheQuery q (projAns q (pref[realized.size]'hlt)))
              (Function.update births q (some realized.size))
              (realized.push (pref[realized.size]'hlt))
              (by rw [Array.size_push]; omega)
            refine hstep.trans ?_
            refine EvalDistEq.trans ?_
              ((evalDistEq_sampleList_add (Ans := Ans) rem' 1).symm.map
                (fun suff => detEval projAns aDef (pref ++ suff) (liftM (roSpec.query q) >>= k)
                  cache births realized))
            rw [map_eq_bind_pure_comp]
            have hright :
                ((fun suff => detEval projAns aDef (pref ++ suff)
                    (liftM (roSpec.query q) >>= k) cache births realized) <$>
                  (do let xs ← sampleList (Ans := Ans) rem'
                      let ys ← sampleList (Ans := Ans) 1
                      pure (xs ++ ys))) =ᵈ
                (do
                  let xs ← sampleList (Ans := Ans) rem'
                  let a ← ($ᵗ Ans : ProbComp Ans)
                  pure (detEval projAns aDef (pref ++ (xs ++ [a]))
                    (liftM (roSpec.query q) >>= k) cache births realized)) := by
              simp only [sampleList, map_bind, map_pure, bind_assoc, pure_bind]
              exact EvalDistEq.rfl
            refine EvalDistEq.trans ?_ hright.symm
            refine EvalDistEq.bind_congr_of_support (sampleList (Ans := Ans) rem') fun suff hsuff => ?_
            have hslen := length_of_mem_support_sampleList rem' suff hsuff
            refine (OracleComp.EvalDistEq.bind_const ($ᵗ Ans : ProbComp Ans) _).symm.trans ?_
            refine EvalDistEq.bind_right ($ᵗ Ans : ProbComp Ans) fun a => ?_
            have hget : ((pref ++ suff) ++ [a]).getD realized.size aDef = pref[realized.size]'hlt := by
              rw [List.getD_eq_getElem?_getD, List.getElem?_append_left (by simp; omega),
                List.getElem?_append_left hlt, hsome]
              rfl
            rw [Function.comp_def, detEval_query_bind, hq]
            dsimp only
            rw [← List.append_assoc, hget,
              detEval_append_extra projAns aDef (k (projAns q (pref[realized.size]'hlt))) rem'
                (hrem.2 (projAns q (pref[realized.size]'hlt))) (pref ++ suff) [a]
                _ _ _ (by simp [hslen]; omega)]
          · have heq : pref.length = realized.size := by omega
            have hnone : pref[realized.size]? = none := List.getElem?_eq_none (by omega)
            rw [hnone]
            dsimp only [sampleList]
            rw [map_bind]
            refine EvalDistEq.bind_right ($ᵗ Ans : ProbComp Ans) fun a => ?_
            have hcongr :
                (simulateQ (detStepRO projAns pref) (k (projAns q a))).run
                  (cache.cacheQuery q (projAns q a),
                    Function.update births q (some realized.size), realized.push a) =
                (simulateQ (detStepRO projAns (pref ++ [a])) (k (projAns q a))).run
                  (cache.cacheQuery q (projAns q a),
                    Function.update births q (some realized.size), realized.push a) := by
              refine simulateQ_detStepRO_congr_ge projAns (k (projAns q a)) pref (pref ++ [a])
                _ _ _ fun idx hidx => ?_
              rw [Array.size_push] at hidx
              have h1 : pref[idx]? = none := List.getElem?_eq_none (by omega)
              have h2 : (pref ++ [a])[idx]? = none := List.getElem?_eq_none (by simp; omega)
              rw [h1, h2]
            rw [hcongr]
            have hstep := ih (projAns q a) rem' (hrem.2 _) (pref ++ [a])
              (cache.cacheQuery q (projAns q a))
              (Function.update births q (some realized.size)) (realized.push a)
              (by simp [heq])
            refine hstep.trans ?_
            rw [map_bind]
            simp only [map_eq_bind_pure_comp, Function.comp_def, pure_bind]
            refine EvalDistEq.bind_right (sampleList (Ans := Ans) rem') fun suff => ?_
            have hget : (pref ++ a :: suff).getD realized.size aDef = a := by
              rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by omega), heq,
                Nat.sub_self, List.getElem?_cons_zero]
              rfl
            rw [detEval_query_bind, hq]
            dsimp only
            rw [hget]
            simp only [List.append_assoc, List.singleton_append]
            exact EvalDistEq.rfl

def evalDetPure {ι Ans Full Proj : Type} [DecidableEq ι] {roSpec : OracleSpec ι}
    (projAns : (i : ι) → Ans → roSpec.Range i) (aDef : Ans)
    (progDet : OracleComp roSpec (Option (Full × Proj × List ι)))
    (tape : List Ans) : Option (Full × Proj × List Nat) × List Ans :=
  let (out, (_, births', realized')) := detEval projAns aDef tape progDet ∅ (fun _ => none) #[]
  let mapped := out.map fun (full, proj, forkQs) => (full, proj, forkQs.filterMap births')
  (mapped, realized'.toList)

lemma evalDetSeededRerunSpec_evalDistEq_evalDetPure {ι Ans Full Proj : Type}
    [DecidableEq ι] [SampleableType Ans] {roSpec : OracleSpec ι}
    (projAns : (i : ι) → Ans → roSpec.Range i) (aDef : Ans)
    (progDet : OracleComp roSpec (Option (Full × Proj × List ι))) (rem : Nat)
    (hrem : OracleComp.IsTotalQueryBound progDet rem) (pref : List Ans) :
    evalDetSeededRerunSpec projAns progDet pref =ᵈ
      ((fun suff => evalDetPure projAns aDef progDet (pref ++ suff)) <$> sampleList rem) := by
  have hsim := simulateQ_detStepRO_evalDistEq_detEval projAns aDef progDet rem hrem
    pref ∅ (fun _ => none) #[] (by simp)
  dsimp only [evalDetSeededRerunSpec, evalDetPure]
  have hmap := hsim.map (fun res =>
    (res.1.map fun (full, proj, forkQs) => (full, proj, forkQs.filterMap res.2.2.1),
      res.2.2.2.toList))
  rw [map_eq_bind_pure_comp, Functor.map_map] at hmap
  exact hmap

/-- Any `detEval` query key appearing in `forkQs.filterMap births'` has birth index `< realized'.size`
and uniquely identifies that query key across any replay agreeing on `tape.take slot`. -/
lemma detEval_slot_unique {ι Ans Full Proj : Type} [DecidableEq ι]
    {roSpec : OracleSpec ι} (projAns : (i : ι) → Ans → roSpec.Range i) (aDef : Ans)
    (progDet : OracleComp roSpec (Option (Full × Proj × List ι))) (rem : Nat)
    (hrem : OracleComp.IsTotalQueryBound progDet rem)
    (tape1 : List Ans) (hlen1 : rem ≤ tape1.length)
    {q1 : ι} {j : Nat}
    (hb1 : (detEval projAns aDef tape1 progDet ∅ (fun _ => none) #[]).2.2.1 q1 = some j)
    (tape2 : List Ans) (htake : ∀ t < j, tape1.getD t aDef = tape2.getD t aDef)
    {q2 : ι}
    (hb2 : (detEval projAns aDef tape2 progDet ∅ (fun _ => none) #[]).2.2.1 q2 = some j) :
    j < (detEval projAns aDef tape1 progDet ∅ (fun _ => none) #[]).2.2.2.size ∧
    (detEval projAns aDef tape1 progDet ∅ (fun _ => none) #[]).2.2.2.toList.take j =
      tape1.take j ∧
    q1 = q2 := by
  have hinv := detEval_invariants projAns aDef tape1 progDet rem hrem ∅ (fun _ => none) #[]
    (by simpa using hlen1) rfl (fun _ _ h => by cases h)
  have hjlt : j < (detEval projAns aDef tape1 progDet ∅ (fun _ => none) #[]).2.2.2.size :=
    hinv.2.2.2 q1 j hb1
  have htake1 :
      (detEval projAns aDef tape1 progDet ∅ (fun _ => none) #[]).2.2.2.toList.take j =
        tape1.take j := by
    rw [hinv.2.2.1, List.take_take, Nat.min_eq_left (Nat.le_of_lt hjlt)]
  have huniq := detEval_birth_unique_agree projAns aDef tape1 tape2 j htake progDet
    ∅ (fun _ => none) #[] (Nat.zero_le _) (fun _ _ h => by cases h) q1 q2 hb1 hb2
  exact ⟨hjlt, htake1, huniq⟩

/-! ### Step 3b: Shared Pedersen / `NIFS` Algebraic Extraction & 1-Round `collectChildren` (`private`) -/

lemma pedersenOpeningDiff_dlr_of_commit_eq
    {F Comm Jac CK StdInst RelInst G : Type}
    [FieldModel F] [TranscriptField F] [AddCommGroup G]
    [C : LawfulCommitmentCurve F Comm Jac CK StdInst RelInst G]
    {ck : CK} (hKey : LawfulCommitmentKey (C := C) ck)
    {n : Nat} (hlen : n ≤ (C.ckGens ck).size)
    {v1 v2 : Array F} {r1 r2 : F}
    (hv1 : v1.size ≤ n) (hv2 : v2.size ≤ n)
    (hcomm : C.commitBlindedAffine ck v1 r1 = C.commitBlindedAffine ck v2 r2)
    (hdiff : ((List.finRange n).any (fun i => v1.getD i.val 0 != v2.getD i.val 0) ||
      r1 != r2) = true) :
    let : Module F G := FieldModel.moduleOfOrderDvd hKey.order_dvd
    let d := pedersenOpeningDiff n v1 v2 r1 r2
    d ≠ 0 ∧ DiscreteLogRelation.representationEval
      (pedersenBasis (F := F) (G := G) (C := C) ck n hlen) d = 0 := by
  let : Module F G := FieldModel.moduleOfOrderDvd hKey.order_dvd
  set d := pedersenOpeningDiff n v1 v2 r1 r2
  have hne : d ≠ 0 := by
    intro hd
    simp only [Bool.or_eq_true, List.any_eq_true, List.mem_finRange, true_and,
      bne_iff_ne, ne_eq] at hdiff
    rcases hdiff with ⟨i, hi⟩ | hr
    · have hdi : d (some i) = 0 := congrFun hd (some i)
      exact hi (sub_eq_zero.mp hdi)
    · have hdr : d none = 0 := congrFun hd none
      exact hr (sub_eq_zero.mp hdr)
  have hcommitToG :
      ∀ (v : Array F) (r : F) (hv : v.size ≤ n),
        C.toG (C.commitBlindedAffine ck v r) =
          (∑ i : Fin n, FieldModel.toNat (v.getD i.val 0) •
            C.toG ((C.ckGens ck)[i.val]'(lt_of_lt_of_le i.isLt hlen))) +
          FieldModel.toNat r • C.toG (C.ckH ck) := by
    intro v r hv
    rw [hKey.commitBlindedAffine_toG v r (le_trans hv hlen), ← Fin.sum_univ_eq_sum_range]
    have hsplit :
        (∑ i : Fin n, FieldModel.toNat (v.getD i.val 0) •
          C.toG ((C.ckGens ck)[i.val]'(lt_of_lt_of_le i.isLt hlen))) =
        ∑ i : Fin v.size, FieldModel.toNat (v.getD i.val 0) •
          C.toG ((C.ckGens ck).getD i.val C.ipaOps.affineInf) := by
      have hLHS :
          (∑ i : Fin n, FieldModel.toNat (v.getD i.val 0) •
            C.toG ((C.ckGens ck)[i.val]'(lt_of_lt_of_le i.isLt hlen))) =
          ∑ i : Fin n, FieldModel.toNat (v.getD i.val 0) •
            C.toG ((C.ckGens ck).getD i.val C.ipaOps.affineInf) := by
        refine Finset.sum_congr rfl fun i _ => ?_
        have hig : i.val < (C.ckGens ck).size := lt_of_lt_of_le i.isLt hlen
        rw [ArrayLemmas.array_getD_eq_getElem _ i.val _ hig]
      have hsub :
          (∑ i ∈ Finset.range n, FieldModel.toNat (v.getD i 0) •
            C.toG ((C.ckGens ck).getD i C.ipaOps.affineInf)) =
          ∑ i ∈ Finset.range v.size, FieldModel.toNat (v.getD i 0) •
            C.toG ((C.ckGens ck).getD i C.ipaOps.affineInf) := by
        symm
        refine Finset.sum_subset (Finset.range_mono hv) fun i _ hni => ?_
        simp only [Finset.mem_range, not_lt] at hni
        have hzero : v.getD i 0 = 0 := by simp [Array.getD, not_lt.mpr hni]
        simp [hzero, FieldModel.toNat_zero]
      rw [← Fin.sum_univ_eq_sum_range, ← Fin.sum_univ_eq_sum_range] at hsub
      exact hLHS.trans hsub
    rw [hsplit]
  have heval :
      DiscreteLogRelation.representationEval
        (pedersenBasis (F := F) (G := G) (C := C) ck n hlen) d =
      C.toG (C.commitBlindedAffine ck v1 r1) - C.toG (C.commitBlindedAffine ck v2 r2) := by
    rw [DiscreteLogRelation.representationEval, Fintype.sum_option]
    have hnone :
        d none • pedersenBasis (F := F) (G := G) (C := C) ck n hlen none =
          FieldModel.toNat r1 • C.toG (C.ckH ck) - FieldModel.toNat r2 • C.toG (C.ckH ck) := by
      simp only [d, pedersenOpeningDiff, pedersenBasis, FieldModel.moduleOfOrderDvd_smul]
      rw [toNat_sub_smul (hKey.order_dvd _)]
    have hsome :
        (∑ i : Fin n, d (some i) • pedersenBasis (F := F) (G := G) (C := C) ck n hlen (some i)) =
          (∑ i : Fin n, FieldModel.toNat (v1.getD i.val 0) •
            C.toG ((C.ckGens ck)[i.val]'(lt_of_lt_of_le i.isLt hlen))) -
          (∑ i : Fin n, FieldModel.toNat (v2.getD i.val 0) •
            C.toG ((C.ckGens ck)[i.val]'(lt_of_lt_of_le i.isLt hlen))) := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp only [d, pedersenOpeningDiff, pedersenBasis, FieldModel.moduleOfOrderDvd_smul]
      rw [toNat_sub_smul (hKey.order_dvd _)]
    rw [hnone, hsome, hcommitToG v1 r1 hv1, hcommitToG v2 r2 hv2]
    abel
  refine ⟨hne, ?_⟩
  rw [heval, hcomm, sub_self]


lemma collectChildren_run_add {C W : Type}
    (sample : (n : Nat) → ProbComp (Fin (n + 1)))
    (child : C → ProbComp (Option W × Nat)) (n : Nat) :
    ∀ (r : Nat) (pool : List C), pool.length = n → ∀ count : Nat,
      (Rewinding.collectChildren (fun m => StateT.lift (sample m))
          (Rewinding.chargedChild child) r pool).run count =
        (fun t => (t.1, count + t.2)) <$>
          (Rewinding.collectChildren (fun m => StateT.lift (sample m))
            (Rewinding.chargedChild child) r pool).run 0 := by
  induction n with
  | zero =>
      intro r pool hp count
      obtain rfl := List.length_eq_zero_iff.mp hp
      simp
  | succ n ih =>
      intro r pool hp count
      cases r with
      | zero => simp
      | succ r =>
          cases pool with
          | nil => simp at hp
          | cons c cs =>
              rw [Rewinding.collectChildren_run_step sample (Rewinding.chargedChild child) r
                  (c :: cs) n hp count,
                Rewinding.collectChildren_run_step sample (Rewinding.chargedChild child) r
                  (c :: cs) n hp 0,
                map_bind]
              refine bind_congr fun i => ?_
              have hi : (i : Nat) < (c :: cs).length := by rw [hp]; exact i.isLt
              have hlen : ((c :: cs).eraseIdx i).length = n := by
                rw [List.length_eraseIdx_of_lt hi, hp]; omega
              simp only [Rewinding.chargedChild, StateT.run_mk, map_bind, bind_map_left]
              refine bind_congr fun z => ?_
              cases hz : z.1 with
              | none =>
                  rw [ih (r + 1) _ hlen (count + z.2), ih (r + 1) _ hlen (0 + z.2)]
                  simp [Functor.map_map, Nat.add_assoc]
              | some w =>
                  rw [ih r _ hlen (count + z.2), ih r _ hlen (0 + z.2)]
                  simp [Functor.map_map, Nat.add_assoc]

lemma thresholdChildren_run_step_local {C W : Type}
    (sample : (n : Nat) → ProbComp (Fin (n + 1)))
    (child : C → StateT Nat ProbComp (Option W)) (r : Nat) (pool : List C)
    (n : Nat) (hlen : pool.length = n + 1) (count : Nat) :
    (Rewinding.thresholdChildren (fun m => StateT.lift (sample m)) child (r + 1) pool).run count =
      (do
        let i ← sample n
        let z ← (child (pool[(i : Nat)]'(by omega))).run count
        match z.1 with
        | none => pure (none, z.2)
        | some w =>
            (fun t : List W × Nat =>
              (if t.1.length = r then some (w :: t.1) else none, t.2)) <$>
              (Rewinding.collectChildren (fun m => StateT.lift (sample m)) child r
                (pool.eraseIdx i)).run z.2) := by
  cases pool with
  | nil => simp at hlen
  | cons c cs =>
      have hn : n = cs.length := by simpa using hlen.symm
      subst n
      simp only [Rewinding.thresholdChildren, StateT.run_bind, StateT.run_lift,
        bind_assoc, pure_bind]
      congr 1
      funext i
      congr 1
      funext z
      cases z.1 with
      | none => rfl
      | some w =>
          rw [StateT.run_bind]
          simp only [StateT.run_pure, bind_pure_comp]

lemma expectedCalls_map_add_const {β : Type} (mx : ProbComp (β × Nat)) (k : Nat) :
    Rewinding.expectedCalls ((fun t : β × Nat => (t.1, t.2 + k)) <$> mx) =
      Rewinding.expectedCalls mx + k := by
  let : MeasurableSpace (β × Nat) := ⊤
  rw [Rewinding.expectedCalls_eq_lintegral_counter, Functor.map_map]
  change (∫⁻ n : Nat, (n : ℝ≥0∞) ∂𝒟[(fun z : β × Nat => z.2 + k) <$> mx]) = _
  rw [lintegral_evalDist_map_of_discrete]
  simp only [Nat.cast_add]
  rw [MeasureTheory.lintegral_add_right _ measurable_const, MeasureTheory.lintegral_const,
    evalDist_apply_univ_eq_one, mul_one, ← lintegral_evalDist_map_of_discrete,
    ← Rewinding.expectedCalls_eq_lintegral_counter]


lemma detEval_bind {ι Ans α β : Type} [DecidableEq ι] {roSpec : OracleSpec ι}
    (projAns : (i : ι) → Ans → roSpec.Range i) (aDef : Ans) (tape : List Ans)
    (oa : OracleComp roSpec α) (f : α → OracleComp roSpec β) :
    ∀ (cache : roSpec.QueryCache) (births : ι → Option Nat) (realized : Array Ans),
      detEval projAns aDef tape (oa >>= f) cache births realized =
        let res := detEval projAns aDef tape oa cache births realized
        detEval projAns aDef tape (f res.1) res.2.1 res.2.2.1 res.2.2.2 := by
  induction oa using OracleComp.inductionOn with
  | pure x =>
      intro cache births realized
      rfl
  | query_bind q k ih =>
      intro cache births realized
      rw [bind_assoc, detEval_query_bind, detEval_query_bind]
      cases hq : cache q with
      | some v => exact ih v cache births realized
      | none => exact ih _ _ _ _

def DetCacheBirthInv {ι Ans : Type} {roSpec : OracleSpec ι}
    (projAns : (i : ι) → Ans → roSpec.Range i) (aDef : Ans) (tape : List Ans)
    (cache : roSpec.QueryCache) (births : ι → Option Nat) : Prop :=
  ∀ q, (cache q = none ↔ births q = none) ∧
    (∀ v j, cache q = some v → births q = some j → v = projAns q (tape.getD j aDef))

lemma detEval_cache_births_inv {ι Ans α : Type} [DecidableEq ι] {roSpec : OracleSpec ι}
    (projAns : (i : ι) → Ans → roSpec.Range i) (aDef : Ans) (tape : List Ans)
    (oa : OracleComp roSpec α) :
    ∀ (cache : roSpec.QueryCache) (births : ι → Option Nat) (realized : Array Ans),
      DetCacheBirthInv projAns aDef tape cache births →
      let res := detEval projAns aDef tape oa cache births realized
      DetCacheBirthInv projAns aDef tape res.2.1 res.2.2.1 := by
  induction oa using OracleComp.inductionOn with
  | pure x =>
      intro cache births realized hinv
      exact hinv
  | query_bind q k ih =>
      intro cache births realized hinv
      rw [detEval_query_bind]
      cases hq : cache q with
      | some v => exact ih v cache births realized hinv
      | none =>
          refine ih _ _ _ _ fun q' => ?_
          by_cases hqq : q' = q
          · subst hqq
            refine ⟨?_, ?_⟩
            · simp [QueryCache.cacheQuery_self, Function.update_self]
            · intro v j hv hj
              simp only [QueryCache.cacheQuery_self, Option.some.injEq] at hv
              simp only [Function.update_self, Option.some.injEq] at hj
              subst hv hj
              rfl
          · have hqinv := hinv q'
            refine ⟨?_, ?_⟩
            · simp only [QueryCache.cacheQuery_of_ne _ _ hqq, Function.update_of_ne hqq]
              exact hqinv.1
            · intro v j hv hj
              rw [QueryCache.cacheQuery_of_ne _ _ hqq] at hv
              rw [Function.update_of_ne hqq] at hj
              exact hqinv.2 v j hv hj


/-! ### 3.3c `Sha256ROSpec` Framing Injectivity, 255-Bit Digest Bijection, & Variable-Cost Threshold Rewinding -/

lemma byteArray_append_right_inj_of_size_eq {a1 a2 b1 b2 : ByteArray}
    (hs : b1.size = b2.size) (heq : a1 ++ b1 = a2 ++ b2) : a1 = a2 ∧ b1 = b2 := by
  have hd : a1.data.toList ++ b1.data.toList = a2.data.toList ++ b2.data.toList := by
    have := congrArg (fun ba : ByteArray => ba.data.toList) heq
    simpa [ByteArray.data_append, Array.toList_append] using this
  have hlen : b1.data.toList.length = b2.data.toList.length := by
    rw [Array.length_toList, Array.length_toList]
    exact hs
  have hlen_a : a1.data.toList.length = a2.data.toList.length := by
    have hl := congrArg List.length hd
    simp only [List.length_append, hlen] at hl
    omega
  obtain ⟨haL, hbL⟩ := List.append_inj hd hlen_a
  exact ⟨ByteArray.ext (Array.toList_inj.mp haL), ByteArray.ext (Array.toList_inj.mp hbL)⟩

lemma byteArray_append_left_inj_of_size_eq {a1 a2 b1 b2 : ByteArray}
    (hs : a1.size = a2.size) (heq : a1 ++ b1 = a2 ++ b2) : a1 = a2 ∧ b1 = b2 := by
  have hd : a1.data.toList ++ b1.data.toList = a2.data.toList ++ b2.data.toList := by
    have := congrArg (fun ba : ByteArray => ba.data.toList) heq
    simpa [ByteArray.data_append, Array.toList_append] using this
  have hlen : a1.data.toList.length = a2.data.toList.length := by
    rw [Array.length_toList, Array.length_toList]
    exact hs
  obtain ⟨haL, hbL⟩ := List.append_inj hd hlen
  exact ⟨ByteArray.ext (Array.toList_inj.mp haL), ByteArray.ext (Array.toList_inj.mp hbL)⟩

lemma encodeUInt64LE_size (x : UInt64) : (encodeUInt64LE x).size = 8 := rfl

lemma uInt64_mask8_toNat (w : UInt64) :
    (UInt8.ofNat (w.toNat &&& 0xff)).toNat = w.toNat % 256 := by
  rw [UInt8.toNat_ofNat', show (0xff : Nat) = 2 ^ 8 - 1 from rfl,
    Nat.and_two_pow_sub_one_eq_mod, Nat.mod_mod]

lemma encodeUInt64LE_inj {x y : UInt64} (h : encodeUInt64LE x = encodeUInt64LE y) :
    x = y := by
  have hl : (encodeUInt64LE x).data.toList.map UInt8.toNat =
      (encodeUInt64LE y).data.toList.map UInt8.toNat :=
    congrArg (fun ba : ByteArray => ba.data.toList.map UInt8.toNat) h
  change [
    (UInt8.ofNat (x.toNat &&& 0xff)).toNat,
    (UInt8.ofNat ((x.toNat >>> 8) &&& 0xff)).toNat,
    (UInt8.ofNat ((x.toNat >>> 16) &&& 0xff)).toNat,
    (UInt8.ofNat ((x.toNat >>> 24) &&& 0xff)).toNat,
    (UInt8.ofNat ((x.toNat >>> 32) &&& 0xff)).toNat,
    (UInt8.ofNat ((x.toNat >>> 40) &&& 0xff)).toNat,
    (UInt8.ofNat ((x.toNat >>> 48) &&& 0xff)).toNat,
    (UInt8.ofNat ((x.toNat >>> 56) &&& 0xff)).toNat] =
   [(UInt8.ofNat (y.toNat &&& 0xff)).toNat,
    (UInt8.ofNat ((y.toNat >>> 8) &&& 0xff)).toNat,
    (UInt8.ofNat ((y.toNat >>> 16) &&& 0xff)).toNat,
    (UInt8.ofNat ((y.toNat >>> 24) &&& 0xff)).toNat,
    (UInt8.ofNat ((y.toNat >>> 32) &&& 0xff)).toNat,
    (UInt8.ofNat ((y.toNat >>> 40) &&& 0xff)).toNat,
    (UInt8.ofNat ((y.toNat >>> 48) &&& 0xff)).toNat,
    (UInt8.ofNat ((y.toNat >>> 56) &&& 0xff)).toNat] at hl
  simp only [List.cons.injEq, UInt8.toNat_ofNat',
    show (0xff : Nat) = 2 ^ 8 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod,
    Nat.mod_mod, Nat.shiftRight_eq_div_pow] at hl
  rcases hl with ⟨h0, h1, h2, h3, h4, h5, h6, h7, _⟩
  apply UInt64.toNat_inj.mp
  have hx := x.toNat_lt_size; have hy := y.toNat_lt_size
  have hsz : UInt64.size = 2 ^ 64 := rfl
  rw [hsz] at hx hy
  omega

lemma pushU64LE_eq (ba : ByteArray) (v : UInt64) :
    BellaNova.MSM.pushU64LE ba v = ba ++ encodeUInt64LE v := by
  apply ByteArray.ext
  apply Array.toList_inj.mp
  have hpush : ∀ (b : ByteArray) (u : UInt8), (b.push u).data.toList = b.data.toList ++ [u] :=
    fun _ _ => by simp [ByteArray.push]
  simp only [BellaNova.MSM.pushU64LE, hpush, List.append_assoc, List.cons_append, List.nil_append]
  rw [ByteArray.data_append, Array.toList_append]
  congr 1
  simp only [encodeUInt64LE, List.cons.injEq, and_true]
  have hf : ∀ (w : UInt64), w.toUInt8 = UInt8.ofNat (w.toNat &&& 0xff) := fun w => by
    apply UInt8.toNat_inj.mp
    rw [UInt64.toNat_toUInt8, uInt64_mask8_toNat]
  refine ⟨hf v, hf (v >>> 8), hf (v >>> 16), hf (v >>> 24), hf (v >>> 32), hf (v >>> 40),
    hf (v >>> 48), ?_⟩
  simpa using hf (v >>> 56)

lemma pushLimbs4LE_eq (ba : ByteArray) (v : Limbs4) :
    BellaNova.MSM.pushLimbs4LE ba v =
      ba ++ (encodeUInt64LE v.l0 ++ encodeUInt64LE v.l1 ++
        encodeUInt64LE v.l2 ++ encodeUInt64LE v.l3) := by
  simp only [BellaNova.MSM.pushLimbs4LE, pushU64LE_eq, ByteArray.append_assoc]

lemma pushLimbs4LE_size (ba : ByteArray) (v : Limbs4) :
    (BellaNova.MSM.pushLimbs4LE ba v).size = ba.size + 32 := by
  rw [pushLimbs4LE_eq, ByteArray.size_append, ByteArray.size_append, ByteArray.size_append,
    ByteArray.size_append, encodeUInt64LE_size, encodeUInt64LE_size, encodeUInt64LE_size,
    encodeUInt64LE_size]

lemma pushLimbs4LE_inj_right {ba1 ba2 : ByteArray} {v1 v2 : Limbs4}
    (h : BellaNova.MSM.pushLimbs4LE ba1 v1 = BellaNova.MSM.pushLimbs4LE ba2 v2) :
    ba1 = ba2 ∧ v1 = v2 := by
  rw [pushLimbs4LE_eq, pushLimbs4LE_eq] at h
  have hs3 : (encodeUInt64LE v1.l0 ++ encodeUInt64LE v1.l1 ++ encodeUInt64LE v1.l2 ++
      encodeUInt64LE v1.l3).size =
      (encodeUInt64LE v2.l0 ++ encodeUInt64LE v2.l1 ++ encodeUInt64LE v2.l2 ++
        encodeUInt64LE v2.l3).size := by
    simp only [ByteArray.size_append, encodeUInt64LE_size]
  obtain ⟨hba, hl⟩ := byteArray_append_right_inj_of_size_eq hs3 h
  obtain ⟨hl012, hl3⟩ := byteArray_append_right_inj_of_size_eq
    (by rw [encodeUInt64LE_size, encodeUInt64LE_size]) hl
  obtain ⟨hl01, hl2⟩ := byteArray_append_right_inj_of_size_eq
    (by rw [encodeUInt64LE_size, encodeUInt64LE_size]) hl012
  obtain ⟨hl0, hl1⟩ := byteArray_append_right_inj_of_size_eq
    (by rw [encodeUInt64LE_size, encodeUInt64LE_size]) hl01
  refine ⟨hba, ?_⟩
  cases v1; cases v2
  congr 1
  · exact encodeUInt64LE_inj hl0
  · exact encodeUInt64LE_inj hl1
  · exact encodeUInt64LE_inj hl2
  · exact encodeUInt64LE_inj hl3

lemma encodeCanonicalPointBytes_size {F : Type} (toLimbs : F → Limbs4)
    (isInf : Bool) (x y : F) :
    (encodeCanonicalPointBytes toLimbs isInf x y).size = 65 := by
  unfold encodeCanonicalPointBytes
  split_ifs <;> rw [pushLimbs4LE_size, pushLimbs4LE_size] <;> exact rfl

lemma encodeFramedHeaderBytes_size (tag : UInt8) (label : String) :
    (encodeFramedHeaderBytes tag label).size = 9 + label.toUTF8.size := by
  rw [encodeFramedHeaderBytes, ByteArray.size_append, ByteArray.size_append, encodeUInt64LE_size]
  have hs : (ByteArray.mk #[tag]).size = 1 := rfl
  rw [hs]

lemma vestaFp_toLimbs4_inj : Function.Injective VestaFp.toLimbs4 := by
  intro a b h
  have hnat : a.toNat = b.toNat := by
    have := congrArg Limbs4.toNat h
    exact this
  exact VestaFp.toZMod_injective (by simp [VestaFp.toZMod, hnat])

lemma pallasFp_toLimbs4_inj : Function.Injective PallasFp.toLimbs4 := by
  intro a b h
  have hnat : a.toNat = b.toNat := by
    have := congrArg Limbs4.toNat h
    exact this
  exact PallasFp.toZMod_injective (by simp [PallasFp.toZMod, hnat])

lemma encodeCanonicalPointBytes_inj_aux {F : Type} (toLimbs : F → Limbs4)
    (hinj : Function.Injective toLimbs) {inf1 inf2 : Bool} {x1 y1 x2 y2 : F}
    (h : encodeCanonicalPointBytes toLimbs inf1 x1 y1 =
      encodeCanonicalPointBytes toLimbs inf2 x2 y2) :
    inf1 = inf2 ∧ (inf1 = false → x1 = x2 ∧ y1 = y2) := by
  unfold encodeCanonicalPointBytes at h
  have hhead : ∀ b : UInt8, (ByteArray.mk #[b]).size = 1 := fun _ => rfl
  have h64 : ∀ l1 l2 : Limbs4,
      (BellaNova.MSM.pushLimbs4LE (BellaNova.MSM.pushLimbs4LE (ByteArray.mk #[0]) l1) l2).size = 65 :=
    fun _ _ => by rw [pushLimbs4LE_size, pushLimbs4LE_size]; rfl
  have h64_1 : ∀ l1 l2 : Limbs4,
      (BellaNova.MSM.pushLimbs4LE (BellaNova.MSM.pushLimbs4LE (ByteArray.mk #[1]) l1) l2).size = 65 :=
    fun _ _ => by rw [pushLimbs4LE_size, pushLimbs4LE_size]; rfl
  cases inf1 <;> cases inf2 <;> simp only [Bool.false_eq_true, ↓reduceIte] at h
  · obtain ⟨hxy, hy⟩ := pushLimbs4LE_inj_right h
    obtain ⟨_, hx⟩ := pushLimbs4LE_inj_right hxy
    exact ⟨rfl, fun _ => ⟨hinj hx, hinj hy⟩⟩
  · have hbyte :
        (BellaNova.MSM.pushLimbs4LE (BellaNova.MSM.pushLimbs4LE (ByteArray.mk #[0]) (toLimbs x1))
          (toLimbs y1))[0]'(by rw [h64]; omega) =
        (BellaNova.MSM.pushLimbs4LE (BellaNova.MSM.pushLimbs4LE (ByteArray.mk #[1]) Limbs4.zero)
          Limbs4.zero)[0]'(by rw [← h, h64]; omega) := by
      congr 1
    simp only [pushLimbs4LE_eq, ByteArray.append_assoc] at hbyte
    have : (0 : UInt8) = 1 := hbyte
    cases this
  · have hbyte :
        (BellaNova.MSM.pushLimbs4LE (BellaNova.MSM.pushLimbs4LE (ByteArray.mk #[1]) Limbs4.zero)
          Limbs4.zero)[0]'(by rw [h, h64]; omega) =
        (BellaNova.MSM.pushLimbs4LE (BellaNova.MSM.pushLimbs4LE (ByteArray.mk #[0]) (toLimbs x2))
          (toLimbs y2))[0]'(by rw [h64]; omega) := by
      congr 1
    simp only [pushLimbs4LE_eq, ByteArray.append_assoc] at hbyte
    have : (1 : UInt8) = 0 := hbyte
    cases this
  · exact ⟨rfl, fun hfalse => by cases hfalse⟩

lemma pallasPoint_toG_of_encode_eq {p1 p2 : BellaNova.Pallas.Affine}
    (hp1 : p1.isOnCurve = true) (hp2 : p2.isOnCurve = true)
    (h : encodeCanonicalPointBytes PallasFp.toLimbs4 p1.isInf p1.x p1.y =
      encodeCanonicalPointBytes PallasFp.toLimbs4 p2.isInf p2.x p2.y) :
    p1 = p2 := by
  obtain ⟨hinf, hxy⟩ := encodeCanonicalPointBytes_inj_aux PallasFp.toLimbs4 pallasFp_toLimbs4_inj h
  refine Pallas.toMathlib_injective hp1 hp2 ?_
  rw [Pallas.toMathlib_eq_toWeierstrass hp1, Pallas.toMathlib_eq_toWeierstrass hp2]
  have hcp : p1.toCurvePoint = p2.toCurvePoint := by
    cases hp1i : p1.isInf
    · have hp2i : p2.isInf = false := by rw [← hinf, hp1i]
      obtain ⟨hx, hy⟩ := hxy hp1i
      simp [BellaNova.Pallas.Affine.toCurvePoint, hp1i, hp2i, hx, hy]
    · have hp2i : p2.isInf = true := by rw [← hinf, hp1i]
      simp [BellaNova.Pallas.Affine.toCurvePoint, hp1i, hp2i]
  simp only [BellaNova.Pallas.Affine.toWeierstrass, hcp]

lemma vestaPoint_toG_of_encode_eq {p1 p2 : BellaNova.Vesta.Affine}
    (hp1 : p1.isOnCurve = true) (hp2 : p2.isOnCurve = true)
    (h : encodeCanonicalPointBytes VestaFp.toLimbs4 p1.isInf p1.x p1.y =
      encodeCanonicalPointBytes VestaFp.toLimbs4 p2.isInf p2.x p2.y) :
    p1 = p2 := by
  obtain ⟨hinf, hxy⟩ := encodeCanonicalPointBytes_inj_aux VestaFp.toLimbs4 vestaFp_toLimbs4_inj h
  refine Vesta.toMathlib_injective hp1 hp2 ?_
  rw [Vesta.toMathlib_eq_toWeierstrass hp1, Vesta.toMathlib_eq_toWeierstrass hp2]
  have hcp : p1.toCurvePoint = p2.toCurvePoint := by
    cases hp1i : p1.isInf
    · have hp2i : p2.isInf = false := by rw [← hinf, hp1i]
      obtain ⟨hx, hy⟩ := hxy hp1i
      simp [BellaNova.Vesta.Affine.toCurvePoint, hp1i, hp2i, hx, hy]
    · have hp2i : p2.isInf = true := by rw [← hinf, hp1i]
      simp [BellaNova.Vesta.Affine.toCurvePoint, hp1i, hp2i]
  simp only [BellaNova.Vesta.Affine.toWeierstrass, hcp]

lemma list_foldl_pushLimbs4LE_append {F : Type} (toLimbs : F → Limbs4)
    (l : List F) (a : ByteArray) :
    l.foldl (fun acc x => BellaNova.MSM.pushLimbs4LE acc (toLimbs x)) a =
      a ++ l.foldl (fun acc x => BellaNova.MSM.pushLimbs4LE acc (toLimbs x)) ByteArray.empty := by
  induction l generalizing a with
  | nil => simp [ByteArray.append_empty]
  | cons x xs ih =>
      simp only [List.foldl_cons]
      rw [ih (BellaNova.MSM.pushLimbs4LE a (toLimbs x)),
        ih (BellaNova.MSM.pushLimbs4LE ByteArray.empty (toLimbs x))]
      rw [pushLimbs4LE_eq a, pushLimbs4LE_eq ByteArray.empty, ByteArray.empty_append,
        ByteArray.append_assoc]

lemma list_foldl_pushLimbs4LE_size {F : Type} (toLimbs : F → Limbs4)
    (l : List F) (a : ByteArray) :
    (l.foldl (fun acc x => BellaNova.MSM.pushLimbs4LE acc (toLimbs x)) a).size =
      a.size + 32 * l.length := by
  induction l generalizing a with
  | nil => simp
  | cons x xs ih =>
      simp only [List.foldl_cons, List.length_cons, ih, pushLimbs4LE_size]
      omega

lemma list_foldl_pushLimbs4LE_inj {F : Type} (toLimbs : F → Limbs4)
    (hinj : Function.Injective toLimbs) :
    ∀ {xs ys : List F}, xs.length = ys.length →
      xs.foldl (fun acc x => BellaNova.MSM.pushLimbs4LE acc (toLimbs x)) ByteArray.empty =
      ys.foldl (fun acc x => BellaNova.MSM.pushLimbs4LE acc (toLimbs x)) ByteArray.empty →
      xs = ys
  | [], [], _, _ => rfl
  | x :: xs, y :: ys, hlen, heq => by
      simp only [List.foldl_cons] at heq
      rw [list_foldl_pushLimbs4LE_append toLimbs xs,
        list_foldl_pushLimbs4LE_append toLimbs ys] at heq
      have hs : (BellaNova.MSM.pushLimbs4LE ByteArray.empty (toLimbs x)).size =
          (BellaNova.MSM.pushLimbs4LE ByteArray.empty (toLimbs y)).size := by
        simp [pushLimbs4LE_size]
      obtain ⟨hhead, htail⟩ := byteArray_append_left_inj_of_size_eq hs heq
      have hxy := hinj (pushLimbs4LE_inj_right hhead).2
      have hxs : xs = ys :=
        list_foldl_pushLimbs4LE_inj toLimbs hinj (by simpa using hlen) htail
      rw [hxy, hxs]

lemma array_foldl_pushLimbs4LE_size {F : Type} (toLimbs : F → Limbs4)
    (xs : Array F) (a : ByteArray) :
    (xs.foldl (fun acc x => BellaNova.MSM.pushLimbs4LE acc (toLimbs x)) a).size =
      a.size + 32 * xs.size := by
  rw [← Array.foldl_toList]
  simpa using list_foldl_pushLimbs4LE_size toLimbs xs.toList a

lemma array_foldl_pushLimbs4LE_append {F : Type} (toLimbs : F → Limbs4)
    (xs : Array F) (a : ByteArray) :
    xs.foldl (fun acc x => BellaNova.MSM.pushLimbs4LE acc (toLimbs x)) a =
      a ++ xs.foldl (fun acc x => BellaNova.MSM.pushLimbs4LE acc (toLimbs x)) ByteArray.empty := by
  rw [← Array.foldl_toList, ← Array.foldl_toList]
  exact list_foldl_pushLimbs4LE_append toLimbs xs.toList a

lemma array_foldl_pushLimbs4LE_inj {F : Type} (toLimbs : F → Limbs4)
    (hinj : Function.Injective toLimbs) {xs ys : Array F}
    (hsz : xs.size = ys.size) {a : ByteArray}
    (h : xs.foldl (fun acc x => BellaNova.MSM.pushLimbs4LE acc (toLimbs x)) a =
      ys.foldl (fun acc x => BellaNova.MSM.pushLimbs4LE acc (toLimbs x)) a) : xs = ys := by
  rw [array_foldl_pushLimbs4LE_append toLimbs xs a,
    array_foldl_pushLimbs4LE_append toLimbs ys a] at h
  obtain ⟨_, htail⟩ := byteArray_append_left_inj_of_size_eq rfl h
  rw [← Array.foldl_toList, ← Array.foldl_toList] at htail
  have hlist := list_foldl_pushLimbs4LE_inj toLimbs hinj (by simpa using hsz) htail
  exact Array.toList_inj.mp hlist

lemma vestaFp_encodeBytes_inj {l : String} {x y : VestaFp}
    (h : (TranscriptItem.vesta l x).encodeBytes = (TranscriptItem.vesta l y).encodeBytes) :
    x = y :=
  vestaFp_toLimbs4_inj (pushLimbs4LE_inj_right h).2

lemma pallasFp_encodeBytes_inj {l : String} {x y : PallasFp}
    (h : (TranscriptItem.pallas l x).encodeBytes = (TranscriptItem.pallas l y).encodeBytes) :
    x = y :=
  pallasFp_toLimbs4_inj (pushLimbs4LE_inj_right h).2

lemma vestaFp_encodeBytes_size (l : String) (x : VestaFp) :
    (TranscriptItem.vesta l x).encodeBytes.size = 9 + l.toUTF8.size + 32 := by
  rw [TranscriptItem.encodeBytes, pushLimbs4LE_size, encodeFramedHeaderBytes_size]

lemma pallasFp_encodeBytes_size (l : String) (x : PallasFp) :
    (TranscriptItem.pallas l x).encodeBytes.size = 9 + l.toUTF8.size + 32 := by
  rw [TranscriptItem.encodeBytes, pushLimbs4LE_size, encodeFramedHeaderBytes_size]

lemma vestaArray_encodeBytes_size (l : String) (xs : Array VestaFp) :
    (TranscriptItem.vestaArray l xs).encodeBytes.size = 9 + l.toUTF8.size + 8 + 32 * xs.size := by
  rw [TranscriptItem.encodeBytes, array_foldl_pushLimbs4LE_size, ByteArray.size_append,
    encodeFramedHeaderBytes_size, encodeUInt64LE_size]

lemma pallasArray_encodeBytes_size (l : String) (xs : Array PallasFp) :
    (TranscriptItem.pallasArray l xs).encodeBytes.size = 9 + l.toUTF8.size + 8 + 32 * xs.size := by
  rw [TranscriptItem.encodeBytes, array_foldl_pushLimbs4LE_size, ByteArray.size_append,
    encodeFramedHeaderBytes_size, encodeUInt64LE_size]

lemma vestaArray_encodeBytes_inj (l : String) {xs ys : Array VestaFp}
    (hsz : xs.size = ys.size)
    (h : (TranscriptItem.vestaArray l xs).encodeBytes =
      (TranscriptItem.vestaArray l ys).encodeBytes) : xs = ys := by
  change xs.foldl (fun acc x => BellaNova.MSM.pushLimbs4LE acc x.toLimbs4)
      (encodeFramedHeaderBytes (transcriptTagArrayMask ||| transcriptTagVesta) l ++
        encodeUInt64LE xs.size.toUInt64) =
    ys.foldl (fun acc x => BellaNova.MSM.pushLimbs4LE acc x.toLimbs4)
      (encodeFramedHeaderBytes (transcriptTagArrayMask ||| transcriptTagVesta) l ++
        encodeUInt64LE ys.size.toUInt64) at h
  rw [← Array.foldl_toList, ← Array.foldl_toList] at h
  rw [hsz] at h
  rw [list_foldl_pushLimbs4LE_append VestaFp.toLimbs4 xs.toList,
    list_foldl_pushLimbs4LE_append VestaFp.toLimbs4 ys.toList] at h
  obtain ⟨_, htail⟩ := byteArray_append_left_inj_of_size_eq rfl h
  exact Array.toList_inj.mp (list_foldl_pushLimbs4LE_inj VestaFp.toLimbs4 vestaFp_toLimbs4_inj
    (by simpa using hsz) htail)

lemma pallasArray_encodeBytes_inj (l : String) {xs ys : Array PallasFp}
    (hsz : xs.size = ys.size)
    (h : (TranscriptItem.pallasArray l xs).encodeBytes =
      (TranscriptItem.pallasArray l ys).encodeBytes) : xs = ys := by
  change xs.foldl (fun acc x => BellaNova.MSM.pushLimbs4LE acc x.toLimbs4)
      (encodeFramedHeaderBytes (transcriptTagArrayMask ||| transcriptTagPallas) l ++
        encodeUInt64LE xs.size.toUInt64) =
    ys.foldl (fun acc x => BellaNova.MSM.pushLimbs4LE acc x.toLimbs4)
      (encodeFramedHeaderBytes (transcriptTagArrayMask ||| transcriptTagPallas) l ++
        encodeUInt64LE ys.size.toUInt64) at h
  rw [← Array.foldl_toList, ← Array.foldl_toList] at h
  rw [hsz] at h
  rw [list_foldl_pushLimbs4LE_append PallasFp.toLimbs4 xs.toList,
    list_foldl_pushLimbs4LE_append PallasFp.toLimbs4 ys.toList] at h
  obtain ⟨_, htail⟩ := byteArray_append_left_inj_of_size_eq rfl h
  exact Array.toList_inj.mp (list_foldl_pushLimbs4LE_inj PallasFp.toLimbs4 pallasFp_toLimbs4_inj
    (by simpa using hsz) htail)

lemma pallasPoint_encodeBytes_size (l : String) (p : BellaNova.Pallas.Affine) :
    (TranscriptItem.pallasPoint l p).encodeBytes.size = 9 + l.toUTF8.size + 65 := by
  rw [TranscriptItem.encodeBytes, ByteArray.size_append, encodeFramedHeaderBytes_size,
    encodeCanonicalPointBytes_size]

lemma vestaPoint_encodeBytes_size (l : String) (p : BellaNova.Vesta.Affine) :
    (TranscriptItem.vestaPoint l p).encodeBytes.size = 9 + l.toUTF8.size + 65 := by
  rw [TranscriptItem.encodeBytes, ByteArray.size_append, encodeFramedHeaderBytes_size,
    encodeCanonicalPointBytes_size]

lemma pallasPoint_encodeBytes_inj (l : String) {p1 p2 : BellaNova.Pallas.Affine}
    (hp1 : p1.isOnCurve = true) (hp2 : p2.isOnCurve = true)
    (h : (TranscriptItem.pallasPoint l p1).encodeBytes =
      (TranscriptItem.pallasPoint l p2).encodeBytes) : p1 = p2 := by
  change encodeFramedHeaderBytes transcriptTagPallasPoint l ++
      encodeCanonicalPointBytes PallasFp.toLimbs4 p1.isInf p1.x p1.y =
    encodeFramedHeaderBytes transcriptTagPallasPoint l ++
      encodeCanonicalPointBytes PallasFp.toLimbs4 p2.isInf p2.x p2.y at h
  obtain ⟨_, hpt⟩ := byteArray_append_left_inj_of_size_eq rfl h
  exact pallasPoint_toG_of_encode_eq hp1 hp2 hpt

lemma vestaPoint_encodeBytes_inj (l : String) {p1 p2 : BellaNova.Vesta.Affine}
    (hp1 : p1.isOnCurve = true) (hp2 : p2.isOnCurve = true)
    (h : (TranscriptItem.vestaPoint l p1).encodeBytes =
      (TranscriptItem.vestaPoint l p2).encodeBytes) : p1 = p2 := by
  change encodeFramedHeaderBytes transcriptTagVestaPoint l ++
      encodeCanonicalPointBytes VestaFp.toLimbs4 p1.isInf p1.x p1.y =
    encodeFramedHeaderBytes transcriptTagVestaPoint l ++
      encodeCanonicalPointBytes VestaFp.toLimbs4 p2.isInf p2.x p2.y at h
  obtain ⟨_, hpt⟩ := byteArray_append_left_inj_of_size_eq rfl h
  exact vestaPoint_toG_of_encode_eq hp1 hp2 hpt

structure LawfulROTranscriptOps (F Affine : Type) [FieldModel F]
    (isOn : Affine → Bool) (trOps : ROTranscriptOps F Affine) where
  modLimbs : Limbs4
  modLimbs_toNat : modLimbs.toNat = FieldModel.modulus F
  modLimbs_lt : modLimbs.toNat < 2 ^ 255
  two_pow_254_lt_mod : 2 ^ 254 < FieldModel.modulus F
  ofCanonical : Limbs4 → F
  ofCanonical_eq : ∀ l : Limbs4, l.toNat < FieldModel.modulus F →
    ofCanonical l = (l.toNat : F)
  fallbackZero : F
  fallbackOne : F
  squeeze_eq : trOps.squeeze =
    ROTranscript.squeezeWith modLimbs ofCanonical fallbackZero false
  squeezeNonZero_eq : trOps.squeezeNonZero =
    ROTranscript.squeezeWith modLimbs ofCanonical fallbackOne true
  squeezeArray_eq : trOps.squeezeArray =
    ROTranscript.squeezeArrayWith modLimbs ofCanonical fallbackZero
  scalarEnc : String → F → ByteArray
  scalarEnc_size : ∀ l x, (scalarEnc l x).size = 9 + l.toUTF8.size + 32
  scalarEnc_inj : ∀ l {x y}, scalarEnc l x = scalarEnc l y → x = y
  absorbScalar_eq : ∀ tr l x, (trOps.absorbScalar tr l x).buf = tr.buf ++ scalarEnc l x
  arrayEnc : String → Array F → ByteArray
  arrayEnc_size : ∀ l xs, (arrayEnc l xs).size = 9 + l.toUTF8.size + 8 + 32 * xs.size
  arrayEnc_inj : ∀ l {xs ys}, xs.size = ys.size → arrayEnc l xs = arrayEnc l ys → xs = ys
  absorbScalarArray_eq : ∀ tr l xs,
    (trOps.absorbScalarArray tr l xs).buf = tr.buf ++ arrayEnc l xs
  pointEnc : String → Affine → ByteArray
  pointEnc_size : ∀ l p, (pointEnc l p).size = 9 + l.toUTF8.size + 65
  pointEnc_inj : ∀ l {p1 p2}, isOn p1 = true → isOn p2 = true →
    pointEnc l p1 = pointEnc l p2 → p1 = p2
  absorbPoint_eq : ∀ tr l p, (trOps.absorbPoint tr l p).buf = tr.buf ++ pointEnc l p

lemma limbs4_ofNat_toNat_of_lt (l : Limbs4) : Limbs4.ofNat l.toNat = l := by
  rcases l with ⟨l0, l1, l2, l3⟩
  have h0 := l0.toNat_lt_size; have h1 := l1.toNat_lt_size
  have h2 := l2.toNat_lt_size; have h3 := l3.toNat_lt_size
  have hsz : UInt64.size = 2 ^ 64 := rfl
  rw [hsz] at h0 h1 h2 h3
  dsimp only [Limbs4.ofNat, Limbs4.toNat]
  congr 1 <;> apply UInt64.toNat_inj.mp <;>
    simp only [UInt64.toNat_ofNat', Nat.shiftRight_eq_div_pow] <;> omega

lemma vestaOfCanonicalLimbs4_eq (l : Limbs4) (hl : l.toNat < Pasta.q) :
    vestaOfCanonicalLimbs4 l = (l.toNat : VestaFp) := by
  have h1 : (VestaFp.ofNat l.toNat).val =
      Limbs4.montMul Pasta.qLimbs Pasta.qNegInv (Limbs4.ofNat (l.toNat % Pasta.q)) Pasta.qR2Mod := rfl
  have harg : Limbs4.ofNat (l.toNat % Pasta.q) = l := by
    rw [Nat.mod_eq_of_lt hl, limbs4_ofNat_toNat_of_lt l]
  apply VestaFp.ext
  change Limbs4.montMul Pasta.qLimbs Pasta.qNegInv l Pasta.qR2Mod = (VestaFp.ofNat l.toNat).val
  rw [h1, harg]

lemma pallasOfCanonicalLimbs4_eq (l : Limbs4) (hl : l.toNat < Pasta.p) :
    pallasOfCanonicalLimbs4 l = (l.toNat : PallasFp) := by
  have h1 : (PallasFp.ofNat l.toNat).val =
      Limbs4.montMul Pasta.pLimbs Pasta.pNegInv (Limbs4.ofNat (l.toNat % Pasta.p)) Pasta.pR2Mod := rfl
  have harg : Limbs4.ofNat (l.toNat % Pasta.p) = l := by
    rw [Nat.mod_eq_of_lt hl, limbs4_ofNat_toNat_of_lt l]
  apply PallasFp.ext
  change Limbs4.montMul Pasta.pLimbs Pasta.pNegInv l Pasta.pR2Mod = (PallasFp.ofNat l.toNat).val
  rw [h1, harg]

def lawfulVestaROTranscriptOps :
    LawfulROTranscriptOps VestaFp BellaNova.Pallas.Affine
      BellaNova.Pallas.Affine.isOnCurve vestaROTranscriptOps where
  modLimbs := Pasta.qLimbs
  modLimbs_toNat := Pasta.qLimbs_toNat
  modLimbs_lt := Pasta.qLimbs_toNat ▸ Pasta.qLimbs_lt
  two_pow_254_lt_mod := by change 2 ^ 254 < Pasta.q; decide
  ofCanonical := vestaOfCanonicalLimbs4
  ofCanonical_eq := vestaOfCanonicalLimbs4_eq
  fallbackZero := VestaFp.zero
  fallbackOne := VestaFp.one
  squeeze_eq := rfl
  squeezeNonZero_eq := rfl
  squeezeArray_eq := rfl
  scalarEnc l x := (TranscriptItem.vesta l x).encodeBytes
  scalarEnc_size := vestaFp_encodeBytes_size
  scalarEnc_inj _ := vestaFp_encodeBytes_inj
  absorbScalar_eq _ _ _ := rfl
  arrayEnc l xs := (TranscriptItem.vestaArray l xs).encodeBytes
  arrayEnc_size := vestaArray_encodeBytes_size
  arrayEnc_inj := vestaArray_encodeBytes_inj
  absorbScalarArray_eq _ _ _ := rfl
  pointEnc l p := (TranscriptItem.pallasPoint l p).encodeBytes
  pointEnc_size := pallasPoint_encodeBytes_size
  pointEnc_inj := pallasPoint_encodeBytes_inj
  absorbPoint_eq _ _ _ := rfl

def lawfulPallasROTranscriptOps :
    LawfulROTranscriptOps PallasFp BellaNova.Vesta.Affine
      BellaNova.Vesta.Affine.isOnCurve pallasROTranscriptOps where
  modLimbs := Pasta.pLimbs
  modLimbs_toNat := Pasta.pLimbs_toNat
  modLimbs_lt := Pasta.pLimbs_toNat ▸ Pasta.pLimbs_lt
  two_pow_254_lt_mod := by change 2 ^ 254 < Pasta.p; decide
  ofCanonical := pallasOfCanonicalLimbs4
  ofCanonical_eq := pallasOfCanonicalLimbs4_eq
  fallbackZero := PallasFp.zero
  fallbackOne := PallasFp.one
  squeeze_eq := rfl
  squeezeNonZero_eq := rfl
  squeezeArray_eq := rfl
  scalarEnc l x := (TranscriptItem.pallas l x).encodeBytes
  scalarEnc_size := pallasFp_encodeBytes_size
  scalarEnc_inj _ := pallasFp_encodeBytes_inj
  absorbScalar_eq _ _ _ := rfl
  arrayEnc l xs := (TranscriptItem.pallasArray l xs).encodeBytes
  arrayEnc_size := pallasArray_encodeBytes_size
  arrayEnc_inj := pallasArray_encodeBytes_inj
  absorbScalarArray_eq _ _ _ := rfl
  pointEnc l p := (TranscriptItem.vestaPoint l p).encodeBytes
  pointEnc_size := vestaPoint_encodeBytes_size
  pointEnc_inj := vestaPoint_encodeBytes_inj
  absorbPoint_eq _ _ _ := rfl

lemma nat_or_mul_two_pow : ∀ (s a b : Nat), a < 2 ^ s →
    a ||| (b * 2 ^ s) = a + b * 2 ^ s
  | 0, a, b, ha => by
      have ha0 : a = 0 := by omega
      subst ha0; simp
  | s + 1, a, b, ha => by
      have ih := nat_or_mul_two_pow s (a / 2) b (by omega)
      have hm : (b * 2 ^ (s + 1)) % 2 = 0 := by
        rw [pow_succ, ← mul_assoc]; omega
      have hd : (b * 2 ^ (s + 1)) / 2 = b * 2 ^ s := by
        rw [pow_succ, ← mul_assoc]; omega
      have hdiv : (a ||| (b * 2 ^ (s + 1))) / 2 = (a / 2) ||| (b * 2 ^ s) := by
        rw [Nat.or_div_two, hd]
      have hmod : (a ||| (b * 2 ^ (s + 1))) % 2 = a % 2 := by
        rw [Nat.or_mod_two, hm]
        rcases (by omega : a % 2 = 0 ∨ a % 2 = 1) with h | h <;> rw [h] <;> rfl
      omega

lemma uInt64_or_shift_mul8 (a b s : UInt64) (hs : s.toNat < 64)
    (ha : a.toNat < 2 ^ s.toNat) (hb : b.toNat * 2 ^ s.toNat < 2 ^ 64) :
    (a ||| (b <<< s)).toNat = a.toNat + b.toNat * 2 ^ s.toNat := by
  rw [UInt64.toNat_or, UInt64.toNat_shiftLeft, Nat.mod_eq_of_lt hs,
    Nat.shiftLeft_eq, Nat.mod_eq_of_lt hb]
  exact nat_or_mul_two_pow s.toNat a.toNat b.toNat ha

lemma uInt64_extract_byte8 (w s : UInt64) (hs : s.toNat < 64) :
    (((w >>> s) &&& 0xff).toUInt8).toNat = (w.toNat / 2 ^ s.toNat) % 256 := by
  rw [UInt64.toNat_toUInt8, UInt64.toNat_and, UInt64.toNat_shiftRight,
    Nat.mod_eq_of_lt hs, Nat.shiftRight_eq_div_pow]
  have hff : (0xff : UInt64).toNat = 2 ^ 8 - 1 := rfl
  rw [hff, Nat.and_two_pow_sub_one_eq_mod, Nat.mod_mod]

lemma uInt64_and_ff_toUInt8_toNat (w : UInt64) :
    ((w &&& 0xff).toUInt8).toNat = w.toNat % 256 := by
  have hz : w >>> (0 : UInt64) = w := by
    apply UInt64.toNat_inj.mp
    rw [UInt64.toNat_shiftRight]
    simp
  have h := uInt64_extract_byte8 w 0 (by decide)
  rw [hz] at h
  simpa using h

lemma reconstruct_uInt64LE (w : UInt64) :
    ((w &&& 0xff).toUInt8.toUInt64 |||
     (((w >>> 8) &&& 0xff).toUInt8.toUInt64 <<< 8) |||
     (((w >>> 16) &&& 0xff).toUInt8.toUInt64 <<< 16) |||
     (((w >>> 24) &&& 0xff).toUInt8.toUInt64 <<< 24) |||
     (((w >>> 32) &&& 0xff).toUInt8.toUInt64 <<< 32) |||
     (((w >>> 40) &&& 0xff).toUInt8.toUInt64 <<< 40) |||
     (((w >>> 48) &&& 0xff).toUInt8.toUInt64 <<< 48) |||
     (((w >>> 56) &&& 0xff).toUInt8.toUInt64 <<< 56)) = w := by
  have hw_lt : w.toNat < 2 ^ 64 := by simpa [UInt64.size] using w.toNat_lt_size
  have h0eq : (w &&& 0xff).toUInt8.toUInt64.toNat = w.toNat % 256 := by
    rw [UInt8.toNat_toUInt64, uInt64_and_ff_toUInt8_toNat]
  have hb : ∀ (s : UInt64), s.toNat < 64 →
      (((w >>> s) &&& 0xff).toUInt8.toUInt64).toNat = (w.toNat / 2 ^ s.toNat) % 256 := fun s hs => by
    rw [UInt8.toNat_toUInt64]
    exact uInt64_extract_byte8 w s hs
  have b1 := hb 8 (by decide); have b2 := hb 16 (by decide)
  have b3 := hb 24 (by decide); have b4 := hb 32 (by decide)
  have b5 := hb 40 (by decide); have b6 := hb 48 (by decide)
  have b7 := hb 56 (by decide)
  have s8 : (8 : UInt64).toNat = 8 := rfl
  have s16 : (16 : UInt64).toNat = 16 := rfl
  have s24 : (24 : UInt64).toNat = 24 := rfl
  have s32 : (32 : UInt64).toNat = 32 := rfl
  have s40 : (40 : UInt64).toNat = 40 := rfl
  have s48 : (48 : UInt64).toNat = 48 := rfl
  have s56 : (56 : UInt64).toNat = 56 := rfl
  rw [s8] at b1; rw [s16] at b2; rw [s24] at b3; rw [s32] at b4
  rw [s40] at b5; rw [s48] at b6; rw [s56] at b7
  apply UInt64.toNat_inj.mp
  let u0 := (w &&& 0xff).toUInt8.toUInt64
  let u1 := u0 ||| (((w >>> 8) &&& 0xff).toUInt8.toUInt64 <<< 8)
  let u2 := u1 ||| (((w >>> 16) &&& 0xff).toUInt8.toUInt64 <<< 16)
  let u3 := u2 ||| (((w >>> 24) &&& 0xff).toUInt8.toUInt64 <<< 24)
  let u4 := u3 ||| (((w >>> 32) &&& 0xff).toUInt8.toUInt64 <<< 32)
  let u5 := u4 ||| (((w >>> 40) &&& 0xff).toUInt8.toUInt64 <<< 40)
  let u6 := u5 ||| (((w >>> 48) &&& 0xff).toUInt8.toUInt64 <<< 48)
  have hu0 : u0.toNat < 2 ^ 8 := by dsimp [u0]; omega
  have r1 : u1.toNat = u0.toNat + ((w >>> 8 &&& 0xff).toUInt8.toUInt64).toNat * 2 ^ 8 := by
    have h := uInt64_or_shift_mul8 u0 (((w >>> 8) &&& 0xff).toUInt8.toUInt64) 8
      (by decide) (by rw [s8]; exact hu0) (by rw [s8]; omega)
    rw [s8] at h; exact h
  have hu1 : u1.toNat < 2 ^ 16 := by rw [r1]; dsimp [u0]; omega
  have r2 : u2.toNat = u1.toNat + ((w >>> 16 &&& 0xff).toUInt8.toUInt64).toNat * 2 ^ 16 := by
    have h := uInt64_or_shift_mul8 u1 (((w >>> 16) &&& 0xff).toUInt8.toUInt64) 16
      (by decide) (by rw [s16]; exact hu1) (by rw [s16]; omega)
    rw [s16] at h; exact h
  have hu2 : u2.toNat < 2 ^ 24 := by rw [r2]; omega
  have r3 : u3.toNat = u2.toNat + ((w >>> 24 &&& 0xff).toUInt8.toUInt64).toNat * 2 ^ 24 := by
    have h := uInt64_or_shift_mul8 u2 (((w >>> 24) &&& 0xff).toUInt8.toUInt64) 24
      (by decide) (by rw [s24]; exact hu2) (by rw [s24]; omega)
    rw [s24] at h; exact h
  have hu3 : u3.toNat < 2 ^ 32 := by rw [r3]; omega
  have r4 : u4.toNat = u3.toNat + ((w >>> 32 &&& 0xff).toUInt8.toUInt64).toNat * 2 ^ 32 := by
    have h := uInt64_or_shift_mul8 u3 (((w >>> 32) &&& 0xff).toUInt8.toUInt64) 32
      (by decide) (by rw [s32]; exact hu3) (by rw [s32]; omega)
    rw [s32] at h; exact h
  have hu4 : u4.toNat < 2 ^ 40 := by rw [r4]; omega
  have r5 : u5.toNat = u4.toNat + ((w >>> 40 &&& 0xff).toUInt8.toUInt64).toNat * 2 ^ 40 := by
    have h := uInt64_or_shift_mul8 u4 (((w >>> 40) &&& 0xff).toUInt8.toUInt64) 40
      (by decide) (by rw [s40]; exact hu4) (by rw [s40]; omega)
    rw [s40] at h; exact h
  have hu5 : u5.toNat < 2 ^ 48 := by rw [r5]; omega
  have r6 : u6.toNat = u5.toNat + ((w >>> 48 &&& 0xff).toUInt8.toUInt64).toNat * 2 ^ 48 := by
    have h := uInt64_or_shift_mul8 u5 (((w >>> 48) &&& 0xff).toUInt8.toUInt64) 48
      (by decide) (by rw [s48]; exact hu5) (by rw [s48]; omega)
    rw [s48] at h; exact h
  have hu6 : u6.toNat < 2 ^ 56 := by rw [r6]; omega
  have r7 := uInt64_or_shift_mul8 u6 (((w >>> 56) &&& 0xff).toUInt8.toUInt64) 56
    (by decide) (by rw [s56]; exact hu6) (by rw [s56]; omega)
  rw [s56] at r7
  change (u6 ||| (((w >>> 56) &&& 0xff).toUInt8.toUInt64 <<< 56)).toNat = w.toNat
  rw [r7, r6, r5, r4, r3, r2, r1]
  dsimp only [u0]
  rw [h0eq, b1, b2, b3, b4, b5, b6, b7]
  omega

lemma uInt64_load_bytes (b0 b1 b2 b3 b4 b5 b6 b7 : UInt8) :
    let w := b0.toUInt64 ||| (b1.toUInt64 <<< 8) ||| (b2.toUInt64 <<< 16) |||
      (b3.toUInt64 <<< 24) ||| (b4.toUInt64 <<< 32) ||| (b5.toUInt64 <<< 40) |||
      (b6.toUInt64 <<< 48) ||| (b7.toUInt64 <<< 56)
    w.toNat = b0.toNat + b1.toNat * 2 ^ 8 + b2.toNat * 2 ^ 16 + b3.toNat * 2 ^ 24 +
      b4.toNat * 2 ^ 32 + b5.toNat * 2 ^ 40 + b6.toNat * 2 ^ 48 + b7.toNat * 2 ^ 56 ∧
    (w &&& 0xff).toUInt8 = b0 ∧
    ((w >>> 8) &&& 0xff).toUInt8 = b1 ∧
    ((w >>> 16) &&& 0xff).toUInt8 = b2 ∧
    ((w >>> 24) &&& 0xff).toUInt8 = b3 ∧
    ((w >>> 32) &&& 0xff).toUInt8 = b4 ∧
    ((w >>> 40) &&& 0xff).toUInt8 = b5 ∧
    ((w >>> 48) &&& 0xff).toUInt8 = b6 ∧
    ((w >>> 56) &&& 0xff).toUInt8 = b7 := by
  have hb0 : b0.toUInt64.toNat = b0.toNat := UInt8.toNat_toUInt64 b0
  have hb1 : b1.toUInt64.toNat = b1.toNat := UInt8.toNat_toUInt64 b1
  have hb2 : b2.toUInt64.toNat = b2.toNat := UInt8.toNat_toUInt64 b2
  have hb3 : b3.toUInt64.toNat = b3.toNat := UInt8.toNat_toUInt64 b3
  have hb4 : b4.toUInt64.toNat = b4.toNat := UInt8.toNat_toUInt64 b4
  have hb5 : b5.toUInt64.toNat = b5.toNat := UInt8.toNat_toUInt64 b5
  have hb6 : b6.toUInt64.toNat = b6.toNat := UInt8.toNat_toUInt64 b6
  have hb7 : b7.toUInt64.toNat = b7.toNat := UInt8.toNat_toUInt64 b7
  have hlt0 : b0.toNat < 256 := b0.toNat_lt; have hlt1 : b1.toNat < 256 := b1.toNat_lt
  have hlt2 : b2.toNat < 256 := b2.toNat_lt; have hlt3 : b3.toNat < 256 := b3.toNat_lt
  have hlt4 : b4.toNat < 256 := b4.toNat_lt; have hlt5 : b5.toNat < 256 := b5.toNat_lt
  have hlt6 : b6.toNat < 256 := b6.toNat_lt; have hlt7 : b7.toNat < 256 := b7.toNat_lt
  have s8 : (8 : UInt64).toNat = 8 := rfl
  have s16 : (16 : UInt64).toNat = 16 := rfl
  have s24 : (24 : UInt64).toNat = 24 := rfl
  have s32 : (32 : UInt64).toNat = 32 := rfl
  have s40 : (40 : UInt64).toNat = 40 := rfl
  have s48 : (48 : UInt64).toNat = 48 := rfl
  have s56 : (56 : UInt64).toNat = 56 := rfl
  let w1 := b0.toUInt64 ||| (b1.toUInt64 <<< 8)
  let w2 := w1 ||| (b2.toUInt64 <<< 16)
  let w3 := w2 ||| (b3.toUInt64 <<< 24)
  let w4 := w3 ||| (b4.toUInt64 <<< 32)
  let w5 := w4 ||| (b5.toUInt64 <<< 40)
  let w6 := w5 ||| (b6.toUInt64 <<< 48)
  have r1 : w1.toNat = b0.toUInt64.toNat + b1.toUInt64.toNat * 2 ^ 8 := by
    have h := uInt64_or_shift_mul8 b0.toUInt64 b1.toUInt64 8 (by decide)
      (by rw [s8, hb0]; omega) (by rw [s8, hb1]; omega)
    rw [s8] at h; exact h
  have hw1 : w1.toNat < 2 ^ 16 := by rw [r1, hb0, hb1]; omega
  have r2 : w2.toNat = w1.toNat + b2.toUInt64.toNat * 2 ^ 16 := by
    have h := uInt64_or_shift_mul8 w1 b2.toUInt64 16 (by decide)
      (by rw [s16]; exact hw1) (by rw [s16, hb2]; omega)
    rw [s16] at h; exact h
  have hw2 : w2.toNat < 2 ^ 24 := by rw [r2, hb2]; omega
  have r3 : w3.toNat = w2.toNat + b3.toUInt64.toNat * 2 ^ 24 := by
    have h := uInt64_or_shift_mul8 w2 b3.toUInt64 24 (by decide)
      (by rw [s24]; exact hw2) (by rw [s24, hb3]; omega)
    rw [s24] at h; exact h
  have hw3 : w3.toNat < 2 ^ 32 := by rw [r3, hb3]; omega
  have r4 : w4.toNat = w3.toNat + b4.toUInt64.toNat * 2 ^ 32 := by
    have h := uInt64_or_shift_mul8 w3 b4.toUInt64 32 (by decide)
      (by rw [s32]; exact hw3) (by rw [s32, hb4]; omega)
    rw [s32] at h; exact h
  have hw4 : w4.toNat < 2 ^ 40 := by rw [r4, hb4]; omega
  have r5 : w5.toNat = w4.toNat + b5.toUInt64.toNat * 2 ^ 40 := by
    have h := uInt64_or_shift_mul8 w4 b5.toUInt64 40 (by decide)
      (by rw [s40]; exact hw4) (by rw [s40, hb5]; omega)
    rw [s40] at h; exact h
  have hw5 : w5.toNat < 2 ^ 48 := by rw [r5, hb5]; omega
  have r6 : w6.toNat = w5.toNat + b6.toUInt64.toNat * 2 ^ 48 := by
    have h := uInt64_or_shift_mul8 w5 b6.toUInt64 48 (by decide)
      (by rw [s48]; exact hw5) (by rw [s48, hb6]; omega)
    rw [s48] at h; exact h
  have hw6 : w6.toNat < 2 ^ 56 := by rw [r6, hb6]; omega
  have r7 := uInt64_or_shift_mul8 w6 b7.toUInt64 56 (by decide)
    (by rw [s56]; exact hw6) (by rw [s56, hb7]; omega)
  rw [s56] at r7
  have hw : (b0.toUInt64 ||| b1.toUInt64 <<< 8 ||| b2.toUInt64 <<< 16 ||| b3.toUInt64 <<< 24 |||
      b4.toUInt64 <<< 32 ||| b5.toUInt64 <<< 40 ||| b6.toUInt64 <<< 48 |||
      b7.toUInt64 <<< 56).toNat =
      b0.toNat + b1.toNat * 2 ^ 8 + b2.toNat * 2 ^ 16 + b3.toNat * 2 ^ 24 +
      b4.toNat * 2 ^ 32 + b5.toNat * 2 ^ 40 + b6.toNat * 2 ^ 48 + b7.toNat * 2 ^ 56 := by
    change (w6 ||| (b7.toUInt64 <<< 56)).toNat = _
    rw [r7, r6, r5, r4, r3, r2, r1, hb0, hb1, hb2, hb3, hb4, hb5, hb6, hb7]
  refine ⟨hw, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · apply UInt8.toNat_inj.mp; rw [uInt64_and_ff_toUInt8_toNat, hw]; omega
  · apply UInt8.toNat_inj.mp; rw [uInt64_extract_byte8 _ 8 (by decide), s8, hw]; omega
  · apply UInt8.toNat_inj.mp; rw [uInt64_extract_byte8 _ 16 (by decide), s16, hw]; omega
  · apply UInt8.toNat_inj.mp; rw [uInt64_extract_byte8 _ 24 (by decide), s24, hw]; omega
  · apply UInt8.toNat_inj.mp; rw [uInt64_extract_byte8 _ 32 (by decide), s32, hw]; omega
  · apply UInt8.toNat_inj.mp; rw [uInt64_extract_byte8 _ 40 (by decide), s40, hw]; omega
  · apply UInt8.toNat_inj.mp; rw [uInt64_extract_byte8 _ 48 (by decide), s48, hw]; omega
  · apply UInt8.toNat_inj.mp; rw [uInt64_extract_byte8 _ 56 (by decide), s56, hw]; omega

lemma uInt64_load_clearTopBit (b0 b1 b2 b3 b4 b5 b6 b7 : UInt8) :
    let w := b0.toUInt64 ||| (b1.toUInt64 <<< 8) ||| (b2.toUInt64 <<< 16) |||
      (b3.toUInt64 <<< 24) ||| (b4.toUInt64 <<< 32) ||| (b5.toUInt64 <<< 40) |||
      (b6.toUInt64 <<< 48) ||| (b7.toUInt64 <<< 56)
    let w2 := w &&& (0x7fffffffffffffff : UInt64)
    let bTop : UInt64 := (b7.toNat / 128).toUInt64
    let w3 := w2 ||| (bTop <<< 63)
    bTop.toNat < 2 ∧
    (w3 &&& 0xff).toUInt8 = b0 ∧
    ((w3 >>> 8) &&& 0xff).toUInt8 = b1 ∧
    ((w3 >>> 16) &&& 0xff).toUInt8 = b2 ∧
    ((w3 >>> 24) &&& 0xff).toUInt8 = b3 ∧
    ((w3 >>> 32) &&& 0xff).toUInt8 = b4 ∧
    ((w3 >>> 40) &&& 0xff).toUInt8 = b5 ∧
    ((w3 >>> 48) &&& 0xff).toUInt8 = b6 ∧
    ((w3 >>> 56) &&& 0xff).toUInt8 = b7 := by
  dsimp only
  have hlb := uInt64_load_bytes b0 b1 b2 b3 b4 b5 b6 b7
  have hw := hlb.1
  have hw2 : ((b0.toUInt64 ||| b1.toUInt64 <<< 8 ||| b2.toUInt64 <<< 16 |||
      b3.toUInt64 <<< 24 ||| b4.toUInt64 <<< 32 ||| b5.toUInt64 <<< 40 |||
      b6.toUInt64 <<< 48 ||| b7.toUInt64 <<< 56) &&& (0x7fffffffffffffff : UInt64)).toNat =
      (b0.toNat + b1.toNat * 2 ^ 8 + b2.toNat * 2 ^ 16 + b3.toNat * 2 ^ 24 +
       b4.toNat * 2 ^ 32 + b5.toNat * 2 ^ 40 + b6.toNat * 2 ^ 48 + b7.toNat * 2 ^ 56) % 2 ^ 63 := by
    rw [UInt64.toNat_and, hw]
    change _ &&& (2 ^ 63 - 1) = _
    exact Nat.and_two_pow_sub_one_eq_mod _ 63
  have hlt0 : b0.toNat < 256 := b0.toNat_lt; have hlt1 : b1.toNat < 256 := b1.toNat_lt
  have hlt2 : b2.toNat < 256 := b2.toNat_lt; have hlt3 : b3.toNat < 256 := b3.toNat_lt
  have hlt4 : b4.toNat < 256 := b4.toNat_lt; have hlt5 : b5.toNat < 256 := b5.toNat_lt
  have hlt6 : b6.toNat < 256 := b6.toNat_lt; have hlt7 : b7.toNat < 256 := b7.toNat_lt
  have hbTop : ((b7.toNat / 128).toUInt64).toNat = b7.toNat / 128 := by
    rw [UInt64.toNat_ofNat']
    exact Nat.mod_eq_of_lt (by have : UInt64.size = 2 ^ 64 := rfl; omega)
  have s8 : (8 : UInt64).toNat = 8 := rfl
  have s16 : (16 : UInt64).toNat = 16 := rfl
  have s24 : (24 : UInt64).toNat = 24 := rfl
  have s32 : (32 : UInt64).toNat = 32 := rfl
  have s40 : (40 : UInt64).toNat = 40 := rfl
  have s48 : (48 : UInt64).toNat = 48 := rfl
  have s56 : (56 : UInt64).toNat = 56 := rfl
  have s63 : (63 : UInt64).toNat = 63 := rfl
  have hjoin : (((b0.toUInt64 ||| b1.toUInt64 <<< 8 ||| b2.toUInt64 <<< 16 |||
      b3.toUInt64 <<< 24 ||| b4.toUInt64 <<< 32 ||| b5.toUInt64 <<< 40 |||
      b6.toUInt64 <<< 48 ||| b7.toUInt64 <<< 56) &&& (0x7fffffffffffffff : UInt64)) |||
      ((b7.toNat / 128).toUInt64 <<< 63)).toNat =
      b0.toNat + b1.toNat * 2 ^ 8 + b2.toNat * 2 ^ 16 + b3.toNat * 2 ^ 24 +
      b4.toNat * 2 ^ 32 + b5.toNat * 2 ^ 40 + b6.toNat * 2 ^ 48 + b7.toNat * 2 ^ 56 := by
    rw [uInt64_or_shift_mul8 _ _ 63 (by decide) (by rw [s63, hw2]; exact Nat.mod_lt _ (by norm_num))
      (by rw [s63, hbTop]; omega), s63, hw2, hbTop]
    omega
  refine ⟨by rw [hbTop]; omega, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · apply UInt8.toNat_inj.mp; rw [uInt64_and_ff_toUInt8_toNat, hjoin]; omega
  · apply UInt8.toNat_inj.mp; rw [uInt64_extract_byte8 _ 8 (by decide), s8, hjoin]; omega
  · apply UInt8.toNat_inj.mp; rw [uInt64_extract_byte8 _ 16 (by decide), s16, hjoin]; omega
  · apply UInt8.toNat_inj.mp; rw [uInt64_extract_byte8 _ 24 (by decide), s24, hjoin]; omega
  · apply UInt8.toNat_inj.mp; rw [uInt64_extract_byte8 _ 32 (by decide), s32, hjoin]; omega
  · apply UInt8.toNat_inj.mp; rw [uInt64_extract_byte8 _ 40 (by decide), s40, hjoin]; omega
  · apply UInt8.toNat_inj.mp; rw [uInt64_extract_byte8 _ 48 (by decide), s48, hjoin]; omega
  · apply UInt8.toNat_inj.mp; rw [uInt64_extract_byte8 _ 56 (by decide), s56, hjoin]; omega

def digestWithTopBit (l : Limbs4) (b : Fin 2) : Digest32 :=
  let w3 : UInt64 := (l.l3 &&& (0x7fffffffffffffff : UInt64)) ||| (b.val.toUInt64 <<< 63)
  Vector.ofFn fun i : Fin 32 =>
    let w := match i.val / 8 with | 0 => l.l0 | 1 => l.l1 | 2 => l.l2 | _ => w3
    ((w >>> ((i.val % 8 * 8).toUInt64)) &&& 0xff).toUInt8

def digestTopBit (d : Digest32) : Fin 2 :=
  ⟨d[31].toNat / 128, by
    have h : d[31].toNat < 256 := d[31].toNat_lt
    omega⟩

lemma digest32_get!_eq (d : Digest32) (i : Nat) (hi : i < 32) :
    d.toByteArray.get! i = d[i] := by
  simp [ByteArray.get!, Digest32.toByteArray, hi]

lemma limbs255_iff (l : Limbs4) :
    l.toNat < 2 ^ 255 ↔ l.l3 &&& (0x7fffffffffffffff : UInt64) = l.l3 := by
  have h0 := l.l0.toNat_lt_size; have h1 := l.l1.toNat_lt_size
  have h2 := l.l2.toNat_lt_size; have h3 := l.l3.toNat_lt_size
  have hsz : UInt64.size = 2 ^ 64 := rfl
  rw [hsz] at h0 h1 h2 h3
  have hand : (l.l3 &&& (0x7fffffffffffffff : UInt64)).toNat = l.l3.toNat % 2 ^ 63 := by
    rw [UInt64.toNat_and]
    change l.l3.toNat &&& (2 ^ 63 - 1) = l.l3.toNat % 2 ^ 63
    exact Nat.and_two_pow_sub_one_eq_mod l.l3.toNat 63
  constructor
  · intro hlt
    have hl3 : l.l3.toNat < 2 ^ 63 := by
      unfold Limbs4.toNat at hlt
      omega
    apply UInt64.toNat_inj.mp
    rw [hand, Nat.mod_eq_of_lt hl3]
  · intro heq
    have hl3 : l.l3.toNat < 2 ^ 63 := by
      have hn := congrArg UInt64.toNat heq
      rw [hand] at hn
      rw [← hn]
      exact Nat.mod_lt _ (by norm_num)
    unfold Limbs4.toNat
    omega

lemma bytesTo255BitLimbs4_digestWithTopBit (l : Limbs4) (hl : l.toNat < 2 ^ 255)
    (b : Fin 2) :
    bytesTo255BitLimbs4 (digestWithTopBit l b).toByteArray = l ∧
      digestTopBit (digestWithTopBit l b) = b := by
  have hl3 : l.l3 &&& (0x7fffffffffffffff : UInt64) = l.l3 := (limbs255_iff l).mp hl
  let w3 : UInt64 := l.l3 ||| (b.val.toUInt64 <<< 63)
  have hshr0 : ∀ w : UInt64, w >>> (0 : UInt64) = w := fun w => by
    apply UInt64.toNat_inj.mp
    rw [UInt64.toNat_shiftRight]
    simp
  have hget : ∀ (k : Nat) (hk : k < 32), (digestWithTopBit l b).toByteArray.get! k =
      let w := match k / 8 with | 0 => l.l0 | 1 => l.l1 | 2 => l.l2 | _ => w3
      ((w >>> ((k % 8 * 8).toUInt64)) &&& 0xff).toUInt8 := fun k hk => by
    rw [digest32_get!_eq _ k hk]
    simp only [digestWithTopBit, Vector.getElem_ofFn, w3, hl3]
  have hw3 : w3 &&& (0x7fffffffffffffff : UInt64) = l.l3 := by
    have hl3_lt : l.l3.toNat < 2 ^ 63 := by unfold Limbs4.toNat at hl; omega
    have hb64 : b.val.toUInt64.toNat = b.val := by
      rw [UInt64.toNat_ofNat']
      exact Nat.mod_eq_of_lt (by have : UInt64.size = 2 ^ 64 := rfl; omega)
    have s63 : (63 : UInt64).toNat = 63 := rfl
    have hj := uInt64_or_shift_mul8 l.l3 b.val.toUInt64 63
      (by decide) (by rw [s63]; exact hl3_lt) (by rw [s63, hb64]; omega)
    rw [s63, hb64] at hj
    apply UInt64.toNat_inj.mp
    rw [UInt64.toNat_and, hj]
    change (l.l3.toNat + b.val * 2 ^ 63) &&& (2 ^ 63 - 1) = l.l3.toNat
    rw [Nat.and_two_pow_sub_one_eq_mod]
    omega
  have hload0 : loadUInt64LE (digestWithTopBit l b).toByteArray 0 = l.l0 := by
    unfold loadUInt64LE
    rw [hget 0 (by omega), hget 1 (by omega), hget 2 (by omega), hget 3 (by omega),
      hget 4 (by omega), hget 5 (by omega), hget 6 (by omega), hget 7 (by omega)]
    simpa [hshr0] using reconstruct_uInt64LE l.l0
  have hload8 : loadUInt64LE (digestWithTopBit l b).toByteArray 8 = l.l1 := by
    unfold loadUInt64LE
    rw [hget 8 (by omega), hget 9 (by omega), hget 10 (by omega), hget 11 (by omega),
      hget 12 (by omega), hget 13 (by omega), hget 14 (by omega), hget 15 (by omega)]
    simpa [hshr0] using reconstruct_uInt64LE l.l1
  have hload16 : loadUInt64LE (digestWithTopBit l b).toByteArray 16 = l.l2 := by
    unfold loadUInt64LE
    rw [hget 16 (by omega), hget 17 (by omega), hget 18 (by omega), hget 19 (by omega),
      hget 20 (by omega), hget 21 (by omega), hget 22 (by omega), hget 23 (by omega)]
    simpa [hshr0] using reconstruct_uInt64LE l.l2
  have hb24 : (digestWithTopBit l b).toByteArray.get! 24 = (w3 &&& 0xff).toUInt8 := by
    rw [hget 24 (by omega)]; rfl
  have hb25 : (digestWithTopBit l b).toByteArray.get! 25 = ((w3 >>> 8) &&& 0xff).toUInt8 := by
    rw [hget 25 (by omega)]; rfl
  have hb26 : (digestWithTopBit l b).toByteArray.get! 26 = ((w3 >>> 16) &&& 0xff).toUInt8 := by
    rw [hget 26 (by omega)]; rfl
  have hb27 : (digestWithTopBit l b).toByteArray.get! 27 = ((w3 >>> 24) &&& 0xff).toUInt8 := by
    rw [hget 27 (by omega)]; rfl
  have hb28 : (digestWithTopBit l b).toByteArray.get! 28 = ((w3 >>> 32) &&& 0xff).toUInt8 := by
    rw [hget 28 (by omega)]; rfl
  have hb29 : (digestWithTopBit l b).toByteArray.get! 29 = ((w3 >>> 40) &&& 0xff).toUInt8 := by
    rw [hget 29 (by omega)]; rfl
  have hb30 : (digestWithTopBit l b).toByteArray.get! 30 = ((w3 >>> 48) &&& 0xff).toUInt8 := by
    rw [hget 30 (by omega)]; rfl
  have hb31 : (digestWithTopBit l b).toByteArray.get! 31 = ((w3 >>> 56) &&& 0xff).toUInt8 := by
    rw [hget 31 (by omega)]; rfl
  have hload24 : loadUInt64LE (digestWithTopBit l b).toByteArray 24 &&&
      (0x7fffffffffffffff : UInt64) = l.l3 := by
    unfold loadUInt64LE
    rw [hb24, hb25, hb26, hb27, hb28, hb29, hb30, hb31, reconstruct_uInt64LE w3, hw3]
  constructor
  · unfold bytesTo255BitLimbs4
    rw [hload0, hload8, hload16, hload24]
  · ext
    simp only [digestTopBit]
    have hd31 : (digestWithTopBit l b)[31] = ((w3 >>> 56) &&& 0xff).toUInt8 := by
      simp [digestWithTopBit, hl3, w3]
    have s56 : (56 : UInt64).toNat = 56 := rfl
    have s63 : (63 : UInt64).toNat = 63 := rfl
    rw [hd31, uInt64_extract_byte8 _ 56 (by decide), s56]
    have hl3_lt : l.l3.toNat < 2 ^ 63 := by unfold Limbs4.toNat at hl; omega
    have hb64 : b.val.toUInt64.toNat = b.val := by
      rw [UInt64.toNat_ofNat']
      exact Nat.mod_eq_of_lt (by have : UInt64.size = 2 ^ 64 := rfl; omega)
    have hj := uInt64_or_shift_mul8 l.l3 b.val.toUInt64 63 (by decide)
      (by rw [s63]; exact hl3_lt) (by rw [s63, hb64]; omega)
    rw [s63, hb64] at hj
    change (w3.toNat / 2 ^ 56) % 256 / 128 = b.val
    rw [hj]
    omega

lemma digestWithTopBit_bytesTo255BitLimbs4 (d : Digest32) :
    digestWithTopBit (bytesTo255BitLimbs4 d.toByteArray) (digestTopBit d) = d := by
  ext i hi
  have hget : ∀ (k : Nat) (hk : k < 32), d.toByteArray.get! k = d[k] := fun k hk =>
    digest32_get!_eq d k hk
  have hb0 := (uInt64_load_bytes d[0] d[1] d[2] d[3] d[4] d[5] d[6] d[7]).2
  have hb1 := (uInt64_load_bytes d[8] d[9] d[10] d[11] d[12] d[13] d[14] d[15]).2
  have hb2 := (uInt64_load_bytes d[16] d[17] d[18] d[19] d[20] d[21] d[22] d[23]).2
  have hb3 := (uInt64_load_clearTopBit d[24] d[25] d[26] d[27] d[28] d[29] d[30] d[31]).2
  have hl0 : (bytesTo255BitLimbs4 d.toByteArray).l0 =
      d[0].toUInt64 ||| (d[1].toUInt64 <<< 8) ||| (d[2].toUInt64 <<< 16) |||
      (d[3].toUInt64 <<< 24) ||| (d[4].toUInt64 <<< 32) ||| (d[5].toUInt64 <<< 40) |||
      (d[6].toUInt64 <<< 48) ||| (d[7].toUInt64 <<< 56) := by
    unfold bytesTo255BitLimbs4 loadUInt64LE
    rw [hget 0 (by omega), hget 1 (by omega), hget 2 (by omega), hget 3 (by omega),
      hget 4 (by omega), hget 5 (by omega), hget 6 (by omega), hget 7 (by omega)]
  have hl1 : (bytesTo255BitLimbs4 d.toByteArray).l1 =
      d[8].toUInt64 ||| (d[9].toUInt64 <<< 8) ||| (d[10].toUInt64 <<< 16) |||
      (d[11].toUInt64 <<< 24) ||| (d[12].toUInt64 <<< 32) ||| (d[13].toUInt64 <<< 40) |||
      (d[14].toUInt64 <<< 48) ||| (d[15].toUInt64 <<< 56) := by
    unfold bytesTo255BitLimbs4 loadUInt64LE
    rw [hget 8 (by omega), hget 9 (by omega), hget 10 (by omega), hget 11 (by omega),
      hget 12 (by omega), hget 13 (by omega), hget 14 (by omega), hget 15 (by omega)]
  have hl2 : (bytesTo255BitLimbs4 d.toByteArray).l2 =
      d[16].toUInt64 ||| (d[17].toUInt64 <<< 8) ||| (d[18].toUInt64 <<< 16) |||
      (d[19].toUInt64 <<< 24) ||| (d[20].toUInt64 <<< 32) ||| (d[21].toUInt64 <<< 40) |||
      (d[22].toUInt64 <<< 48) ||| (d[23].toUInt64 <<< 56) := by
    unfold bytesTo255BitLimbs4 loadUInt64LE
    rw [hget 16 (by omega), hget 17 (by omega), hget 18 (by omega), hget 19 (by omega),
      hget 20 (by omega), hget 21 (by omega), hget 22 (by omega), hget 23 (by omega)]
  have hl3 : (bytesTo255BitLimbs4 d.toByteArray).l3 =
      (d[24].toUInt64 ||| (d[25].toUInt64 <<< 8) ||| (d[26].toUInt64 <<< 16) |||
       (d[27].toUInt64 <<< 24) ||| (d[28].toUInt64 <<< 32) ||| (d[29].toUInt64 <<< 40) |||
       (d[30].toUInt64 <<< 48) ||| (d[31].toUInt64 <<< 56)) &&& (0x7fffffffffffffff : UInt64) := by
    unfold bytesTo255BitLimbs4 loadUInt64LE
    rw [hget 24 (by omega), hget 25 (by omega), hget 26 (by omega), hget 27 (by omega),
      hget 28 (by omega), hget 29 (by omega), hget 30 (by omega), hget 31 (by omega)]
  have hl3_idem : (bytesTo255BitLimbs4 d.toByteArray).l3 &&& (0x7fffffffffffffff : UInt64) =
      (bytesTo255BitLimbs4 d.toByteArray).l3 := by
    apply UInt64.toNat_inj.mp
    rw [UInt64.toNat_and, hl3, UInt64.toNat_and]
    change ((_ &&& (2 ^ 63 - 1)) &&& (2 ^ 63 - 1)) = _ &&& (2 ^ 63 - 1)
    rw [Nat.and_two_pow_sub_one_eq_mod, Nat.and_two_pow_sub_one_eq_mod, Nat.mod_mod]
  simp only [digestWithTopBit, Vector.getElem_ofFn]
  have hidiv : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨
      i = 8 ∨ i = 9 ∨ i = 10 ∨ i = 11 ∨ i = 12 ∨ i = 13 ∨ i = 14 ∨ i = 15 ∨
      i = 16 ∨ i = 17 ∨ i = 18 ∨ i = 19 ∨ i = 20 ∨ i = 21 ∨ i = 22 ∨ i = 23 ∨
      i = 24 ∨ i = 25 ∨ i = 26 ∨ i = 27 ∨ i = 28 ∨ i = 29 ∨ i = 30 ∨ i = 31 := by omega
  rcases hidiv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [hl0]; exact hb0.1
  · rw [hl0]; exact hb0.2.1
  · rw [hl0]; exact hb0.2.2.1
  · rw [hl0]; exact hb0.2.2.2.1
  · rw [hl0]; exact hb0.2.2.2.2.1
  · rw [hl0]; exact hb0.2.2.2.2.2.1
  · rw [hl0]; exact hb0.2.2.2.2.2.2.1
  · rw [hl0]; exact hb0.2.2.2.2.2.2.2
  · rw [hl1]; exact hb1.1
  · rw [hl1]; exact hb1.2.1
  · rw [hl1]; exact hb1.2.2.1
  · rw [hl1]; exact hb1.2.2.2.1
  · rw [hl1]; exact hb1.2.2.2.2.1
  · rw [hl1]; exact hb1.2.2.2.2.2.1
  · rw [hl1]; exact hb1.2.2.2.2.2.2.1
  · rw [hl1]; exact hb1.2.2.2.2.2.2.2
  · rw [hl2]; exact hb2.1
  · rw [hl2]; exact hb2.2.1
  · rw [hl2]; exact hb2.2.2.1
  · rw [hl2]; exact hb2.2.2.2.1
  · rw [hl2]; exact hb2.2.2.2.2.1
  · rw [hl2]; exact hb2.2.2.2.2.2.1
  · rw [hl2]; exact hb2.2.2.2.2.2.2.1
  · rw [hl2]; exact hb2.2.2.2.2.2.2.2
  · rw [hl3_idem, hl3]; exact hb3.1
  · rw [hl3_idem, hl3]; exact hb3.2.1
  · rw [hl3_idem, hl3]; exact hb3.2.2.1
  · rw [hl3_idem, hl3]; exact hb3.2.2.2.1
  · rw [hl3_idem, hl3]; exact hb3.2.2.2.2.1
  · rw [hl3_idem, hl3]; exact hb3.2.2.2.2.2.1
  · rw [hl3_idem, hl3]; exact hb3.2.2.2.2.2.2.1
  · rw [hl3_idem, hl3]; exact hb3.2.2.2.2.2.2.2

lemma oneRound_weighted_collect_bounds_var {W : Type} (t n : Nat)
    (w : Fin (n + 1) → ℝ≥0∞) (wMax wMul : ℝ≥0∞)
    (hwMax : ∀ c, w c ≤ wMax) (hwMul : ∀ c, w c ≤ wMul / (n + 1 : ℝ≥0∞))
    (child : Fin (n + 1) → ProbComp (Option W × Nat))
    (E : ℝ≥0∞) (hE_lt : E ≠ ⊤)
    (hE_eq : (∑ c : Fin (n + 1), Rewinding.expectedCalls (child c)) / (n + 1 : ℝ≥0∞) ≤ E) :
    let coll : Fin (n + 1) → ProbComp (List W × Nat) := fun c0 =>
      (Rewinding.collectChildren (fun m => StateT.lift $[0..m])
        (Rewinding.chargedChild child) t ((List.finRange (n + 1)).erase c0)).run 0
    (∑ c0 : Fin (n + 1), w c0 *
      Pr{let z ← child c0}[z.1.isSome] * Rewinding.expectedCalls (coll c0)) ≤
      (t : ℝ≥0∞) * wMul * E ∧
    (∑ c0 : Fin (n + 1), w c0 *
      Pr{let z ← child c0}[z.1.isSome] *
        (1 - Pr{let xs ← coll c0}[xs.1.length = t])) ≤ (t : ℝ≥0∞) * wMax := by
  intro coll
  let : MeasurableSpace (Option W × Nat) := ⊤
  let : MeasurableSpace (List W × Nat) := ⊤
  let : MeasurableSpace (Fin (n + 1)) := ⊤
  let pool := List.finRange (n + 1)
  have hpool_len : pool.length = n + 1 := List.length_finRange
  let E_avg : ℝ≥0∞ := (∑ c : Fin (n + 1), Rewinding.expectedCalls (child c)) / (n + 1 : ℝ≥0∞)
  have hE_avg_le : E_avg ≤ E := hE_eq
  have hE_avg_lt : E_avg ≠ ⊤ := ne_top_of_le_ne_top hE_lt hE_avg_le
  have hstep := thresholdChildren_run_step_local ProbComp.uniformFin
    (Rewinding.chargedChild child) t pool n hpool_len 0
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
          (Rewinding.chargedChild child) (t + 1) pool).run 0) ≤
        ((t + 1 : Nat) : ℝ≥0∞) * E_avg := by
    refine (Rewinding.expectedCalls_thresholdChildren child (t + 1) pool).trans ?_
    have hsum : (pool.map fun c => Rewinding.expectedCalls (child c)).sum =
        ∑ c : Fin (n + 1), Rewinding.expectedCalls (child c) := by
      change ((List.finRange (n + 1)).map fun c => Rewinding.expectedCalls (child c)).sum = _
      rw [← List.ofFn_eq_map, List.sum_ofFn]
    rw [hsum, hplen]
    change ((t + 1 : Nat) : ℝ≥0∞) * (∑ c, Rewinding.expectedCalls (child c)) / (n + 1 : ℝ≥0∞) ≤ _
    rw [mul_div_assoc]
  have hlen_erase : ∀ i : Fin (n + 1), (pool.eraseIdx (i : Nat)).length = n := fun i => by
    have hi : (i : Nat) < pool.length := by rw [hpool_len]; exact i.isLt
    rw [List.length_eraseIdx_of_lt hi, hpool_len]; omega
  have hexp_split :
      Rewinding.expectedCalls
        ((Rewinding.thresholdChildren (fun m => StateT.lift $[0..m])
          (Rewinding.chargedChild child) (t + 1) pool).run 0) =
      E_avg + (∑ c0 : Fin (n + 1),
        Pr{let z ← child c0}[z.1.isSome] * Rewinding.expectedCalls (coll c0)) /
        (n + 1 : ℝ≥0∞) := by
    rw [hstep, Rewinding.expectedCalls_bind, ProbComp.lintegral_evalDist_uniformFin]
    have hinner : ∀ i : Fin (n + 1),
        Rewinding.expectedCalls
          ((Rewinding.chargedChild child (pool[(i : Nat)]'(by omega))).run 0 >>= fun z =>
            match z.1 with
            | none => pure (none, z.2)
            | some w => (fun xs : List W × Nat =>
                (if xs.1.length = t then some (w :: xs.1) else none, xs.2)) <$>
              (Rewinding.collectChildren (fun m => StateT.lift $[0..m])
                (Rewinding.chargedChild child) t (pool.eraseIdx i)).run z.2) =
        Rewinding.expectedCalls (child i) +
          Pr{let z ← child i}[z.1.isSome] * Rewinding.expectedCalls (coll i) := by
      intro i
      rw [hpool_get i]
      simp only [Rewinding.chargedChild, StateT.run_mk, Nat.zero_add, bind_map_left]
      rw [Rewinding.expectedCalls_bind]
      have hterm : ∀ z ∈ support (child i),
          Rewinding.expectedCalls (match z.1 with
            | none => pure (none, z.2)
            | some w => (fun xs : List W × Nat =>
                (if xs.1.length = t then some (w :: xs.1) else none, xs.2)) <$>
              (Rewinding.collectChildren (fun m => StateT.lift $[0..m])
                (Rewinding.chargedChild child) t (pool.eraseIdx i)).run z.2) =
          (z.2 : ℝ≥0∞) + (if z.1.isSome then Rewinding.expectedCalls (coll i) else 0) := by
        intro z _
        cases hopt : z.1 with
        | none => simp [Rewinding.expectedCalls_pure]
        | some w =>
            simp only [Option.isSome_some, ↓reduceIte]
            rw [Rewinding.expectedCalls_map_output (g := fun xs : List W =>
                if xs.length = t then some (w :: xs) else none),
              collectChildren_run_add ProbComp.uniformFin child n t (pool.eraseIdx (i : Nat))
                (hlen_erase i) z.2]
            have heq_erase : pool.eraseIdx (i : Nat) = pool.erase i := by
              rw [herase i, hpool_get i]
            rw [heq_erase]
            have hadd_comm :
                (fun xs : List W × Nat => (xs.1, z.2 + xs.2)) =
                (fun xs : List W × Nat => (xs.1, xs.2 + z.2)) := by
              funext xs; simp [Nat.add_comm]
            rw [hadd_comm, expectedCalls_map_add_const, add_comm]
      have hae := evalDist.ae_of_forall_mem_support (child i) _ MeasurableSet.of_discrete hterm
      rw [MeasureTheory.lintegral_congr_ae hae,
        MeasureTheory.lintegral_add_left Measurable.of_discrete,
        ← lintegral_evalDist_map_of_discrete, ← Rewinding.expectedCalls_eq_lintegral_counter]
      congr 1
      rw [prEvent_eq_evalDist_of_discrete]
      have hind :
          (fun z : Option W × Nat =>
            if z.1.isSome then Rewinding.expectedCalls (coll i) else 0) =
          Set.indicator {z : Option W × Nat | z.1.isSome}
            (fun _ => Rewinding.expectedCalls (coll i)) := by
        ext z; simp [Set.indicator]
      rw [hind, MeasureTheory.lintegral_indicator_const MeasurableSet.of_discrete, mul_comm]
    simp_rw [hinner]
    rw [Finset.sum_add_distrib, div_eq_mul_inv, add_mul, ← div_eq_mul_inv, ← div_eq_mul_inv]
  have hsum_exp_div_le :
      (∑ c0 : Fin (n + 1),
        Pr{let z ← child c0}[z.1.isSome] * Rewinding.expectedCalls (coll c0)) /
        (n + 1 : ℝ≥0∞) ≤ (t : ℝ≥0∞) * E := by
    have h1 : E_avg + (∑ c0 : Fin (n + 1),
        Pr{let z ← child c0}[z.1.isSome] * Rewinding.expectedCalls (coll c0)) /
        (n + 1 : ℝ≥0∞) ≤ E_avg + (t : ℝ≥0∞) * E_avg := by
      rw [← hexp_split]
      refine hthresh_cost.trans_eq ?_
      push_cast
      ring
    have h2 := (ENNReal.add_le_add_iff_left hE_avg_lt).mp h1
    exact h2.trans (by gcongr)
  have hcost_bound :
      (∑ c0 : Fin (n + 1), w c0 *
        Pr{let z ← child c0}[z.1.isSome] * Rewinding.expectedCalls (coll c0)) ≤
        (t : ℝ≥0∞) * wMul * E := by
    calc
      ∑ c0 : Fin (n + 1), w c0 *
          Pr{let z ← child c0}[z.1.isSome] * Rewinding.expectedCalls (coll c0)
        ≤ ∑ c0 : Fin (n + 1), (wMul / (n + 1 : ℝ≥0∞)) *
            (Pr{let z ← child c0}[z.1.isSome] * Rewinding.expectedCalls (coll c0)) := by
            refine Finset.sum_le_sum fun c0 _ => ?_
            rw [mul_assoc]; gcongr; exact hwMul c0
      _ = wMul * ((∑ c0 : Fin (n + 1),
            Pr{let z ← child c0}[z.1.isSome] * Rewinding.expectedCalls (coll c0)) /
            (n + 1 : ℝ≥0∞)) := by
            rw [← Finset.mul_sum, div_eq_mul_inv, div_eq_mul_inv]; ring
      _ ≤ wMul * ((t : ℝ≥0∞) * E) := by gcongr
      _ = (t : ℝ≥0∞) * wMul * E := by ring
  have hsucc_scaled := Rewinding.thresholdChildren_success_scaled child (t + 1) pool (by omega)
  have hsucc_split :
      Pr{let z ← (Rewinding.thresholdChildren (fun m => StateT.lift $[0..m])
          (Rewinding.chargedChild child) (t + 1) pool).run 0}[z.1.isSome] =
      (∑ c0 : Fin (n + 1),
        Pr{let z ← child c0}[z.1.isSome] * Pr{let xs ← coll c0}[xs.1.length = t]) /
        (n + 1 : ℝ≥0∞) := by
    rw [hstep]
    rw [prEvent_bind_eq_lintegral_of_discrete, ProbComp.lintegral_evalDist_uniformFin]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hpool_get i]
    simp only [Rewinding.chargedChild, StateT.run_mk, Nat.zero_add, bind_map_left]
    rw [prEvent_bind_eq_lintegral_of_discrete]
    trans (∫⁻ z : Option W × Nat,
        (if z.1.isSome then Pr{let xs ← coll i}[xs.1.length = t] else 0) ∂𝒟[child i])
    · refine MeasureTheory.lintegral_congr_ae (Filter.Eventually.of_forall fun z => ?_)
      cases hopt : z.1 with
      | none => simp [hopt]
      | some w =>
          simp only [hopt, Option.isSome_some, ↓reduceIte]
          rw [collectChildren_run_add ProbComp.uniformFin child n t (pool.eraseIdx (i : Nat))
              (hlen_erase i) z.2,
            herase i, hpool_get i]
          dsimp only [coll, pool]
          simp only [Functor.map_map]
          refine congrArg prEvent (congrArg (· <$> _) (funext fun xs => ?_))
          by_cases ht : xs.1.length = t <;> simp [ht]
    have hind :
        (fun z : Option W × Nat =>
          if z.1.isSome then Pr{let xs ← coll i}[xs.1.length = t] else 0) =
        Set.indicator {z : Option W × Nat | z.1.isSome}
          (fun _ => Pr{let xs ← coll i}[xs.1.length = t]) := by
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
        (t : ℝ≥0∞) / (n + 1 : ℝ≥0∞) +
        (∑ c0 : Fin (n + 1),
          Pr{let z ← child c0}[z.1.isSome] * Pr{let xs ← coll c0}[xs.1.length = t]) /
          (n + 1 : ℝ≥0∞) := by
    rw [← hplen, ← hmap_sum]
    refine hsucc_scaled.trans ?_
    rw [hsucc_split, hplen]
    simp only [Nat.add_sub_cancel]
    gcongr
    exact mul_le_of_le_one_left' tsub_le_self
  have hsum_le :
      ∑ c0 : Fin (n + 1), Pr{let z ← child c0}[z.1.isSome] ≤
        (t : ℝ≥0∞) + ∑ c0 : Fin (n + 1),
          Pr{let z ← child c0}[z.1.isSome] * Pr{let xs ← coll c0}[xs.1.length = t] := by
    have hm : ((∑ c0 : Fin (n + 1), Pr{let z ← child c0}[z.1.isSome]) / (n + 1 : ℝ≥0∞)) *
          (n + 1 : ℝ≥0∞) ≤
        ((t : ℝ≥0∞) / (n + 1 : ℝ≥0∞) +
          (∑ c0 : Fin (n + 1),
            Pr{let z ← child c0}[z.1.isSome] * Pr{let xs ← coll c0}[xs.1.length = t]) /
            (n + 1 : ℝ≥0∞)) * (n + 1 : ℝ≥0∞) := by
      gcongr
    rwa [ENNReal.div_mul_cancel hne0 hnet, add_mul,
      ENNReal.div_mul_cancel hne0 hnet, ENNReal.div_mul_cancel hne0 hnet] at hm
  have hsum_decomp :
      ∑ c0 : Fin (n + 1), Pr{let z ← child c0}[z.1.isSome] =
        (∑ c0 : Fin (n + 1),
          Pr{let z ← child c0}[z.1.isSome] * Pr{let xs ← coll c0}[xs.1.length = t]) +
        (∑ c0 : Fin (n + 1),
          Pr{let z ← child c0}[z.1.isSome] * (1 - Pr{let xs ← coll c0}[xs.1.length = t])) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun c0 _ => ?_
    have hle1 : Pr{let xs ← coll c0}[xs.1.length = t] ≤ 1 := prEvent_le_one _
    rw [← mul_add, add_tsub_cancel_of_le hle1, mul_one]
  have hfin_sum :
      ∑ c0 : Fin (n + 1),
        Pr{let z ← child c0}[z.1.isSome] * Pr{let xs ← coll c0}[xs.1.length = t] ≠ ⊤ := by
    refine ne_of_lt (lt_of_le_of_lt (Finset.sum_le_sum fun c0 _ =>
      mul_le_one' (prEvent_le_one _) (prEvent_le_one _)) ?_)
    simp [ENNReal.natCast_lt_top]
  have hsub_le :
      ∑ c0 : Fin (n + 1),
        Pr{let z ← child c0}[z.1.isSome] * (1 - Pr{let xs ← coll c0}[xs.1.length = t]) ≤ t := by
    rw [hsum_decomp, add_comm (t : ℝ≥0∞) _] at hsum_le
    exact (ENNReal.add_le_add_iff_left hfin_sum).mp hsum_le
  have hfail_bound :
      (∑ c0 : Fin (n + 1), w c0 *
        Pr{let z ← child c0}[z.1.isSome] *
          (1 - Pr{let xs ← coll c0}[xs.1.length = t])) ≤ (t : ℝ≥0∞) * wMax := by
    calc
      ∑ c0 : Fin (n + 1), w c0 *
          Pr{let z ← child c0}[z.1.isSome] * (1 - Pr{let xs ← coll c0}[xs.1.length = t])
        ≤ ∑ c0 : Fin (n + 1), wMax *
            (Pr{let z ← child c0}[z.1.isSome] *
              (1 - Pr{let xs ← coll c0}[xs.1.length = t])) := by
            refine Finset.sum_le_sum fun c0 _ => ?_
            rw [mul_assoc]; gcongr; exact hwMax c0
      _ = wMax * ∑ c0 : Fin (n + 1),
            Pr{let z ← child c0}[z.1.isSome] * (1 - Pr{let xs ← coll c0}[xs.1.length = t]) := by
            rw [← Finset.mul_sum]
      _ ≤ wMax * t := by gcongr
      _ = (t : ℝ≥0∞) * wMax := mul_comm _ _
  exact ⟨hcost_bound, hfail_bound⟩

/-! ### 3.3d Modular 2-to-1 Digest32 Splitting, Forbidden-Hit & Tail-Fail Engine, and Segment Parsing -/

lemma limbs4IsZero_eq_true_iff (l : Limbs4) :
    limbs4IsZero l = true ↔ l.toNat = 0 := by
  have hor : ∀ x y : UInt64, x ||| y = 0 ↔ x = 0 ∧ y = 0 :=
    fun _ _ => by constructor <;> bv_normalize
  have hz0 : (0 : UInt64).toNat = 0 := rfl
  simp only [limbs4IsZero, Limbs4.toNat, beq_iff_eq, hor, ← UInt64.toNat_inj, hz0]
  have h0 := l.l0.toNat_lt_size; have h1 := l.l1.toNat_lt_size
  have h2 := l.l2.toNat_lt_size; have h3 := l.l3.toNat_lt_size
  have hsz : UInt64.size = 2 ^ 64 := rfl
  rw [hsz] at h0 h1 h2 h3
  omega

def digestAccepted (modLimbs : Limbs4) (nonZero : Bool) (d : Digest32) : Bool :=
  let l := bytesTo255BitLimbs4 d.toByteArray
  Limbs4.lt l modLimbs && (!nonZero || !limbs4IsZero l)

lemma bytesTo255BitLimbs4_lt_255 (d : Digest32) :
    (bytesTo255BitLimbs4 d.toByteArray).toNat < 2 ^ 255 := by
  refine (limbs255_iff _).mpr ?_
  unfold bytesTo255BitLimbs4
  dsimp only
  apply UInt64.toNat_inj.mp
  rw [UInt64.toNat_and, UInt64.toNat_and]
  change ((_ &&& (2 ^ 63 - 1)) &&& (2 ^ 63 - 1)) = _ &&& (2 ^ 63 - 1)
  rw [Nat.and_two_pow_sub_one_eq_mod, Nat.and_two_pow_sub_one_eq_mod, Nat.mod_mod]

lemma digestAccepted_iff (modLimbs : Limbs4) (nonZero : Bool) (d : Digest32) :
    digestAccepted modLimbs nonZero d = true ↔
      (bytesTo255BitLimbs4 d.toByteArray).toNat < modLimbs.toNat ∧
      (nonZero = true → 0 < (bytesTo255BitLimbs4 d.toByteArray).toNat) := by
  cases nonZero with
  | false => simp [digestAccepted, Limbs4.lt_iff]
  | true =>
      simp only [digestAccepted, Bool.not_true, Bool.false_or, Bool.and_eq_true,
        Bool.not_eq_true', Limbs4.lt_iff]
      have hz := limbs4IsZero_eq_true_iff (bytesTo255BitLimbs4 d.toByteArray)
      cases h : limbs4IsZero (bytesTo255BitLimbs4 d.toByteArray) <;> simp [h] at hz ⊢ <;> omega

def digestWithIdx (nonZero : Bool) (i : Nat) (b : Fin 2) : Digest32 :=
  digestWithTopBit (Limbs4.ofNat (if nonZero then i + 1 else i)) b

lemma bytesTo255BitLimbs4_digestWithIdx {nMod : Nat} (nonZero : Bool)
    (hBound : nMod < 2 ^ 255) {i : Nat}
    (hi : i < if nonZero then nMod - 1 else nMod) (b : Fin 2) :
    bytesTo255BitLimbs4 (digestWithIdx nonZero i b).toByteArray =
      Limbs4.ofNat (if nonZero then i + 1 else i) ∧
    digestTopBit (digestWithIdx nonZero i b) = b ∧
    (bytesTo255BitLimbs4 (digestWithIdx nonZero i b).toByteArray).toNat =
      (if nonZero then i + 1 else i) := by
  let natVal := if nonZero then i + 1 else i
  have hlt_nMod : natVal < nMod := by
    dsimp only [natVal]
    cases nonZero <;> simp at hi ⊢ <;> omega
  have hlt255 : (Limbs4.ofNat natVal).toNat < 2 ^ 255 := by
    rw [Limbs4.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    omega
  have hb := bytesTo255BitLimbs4_digestWithTopBit (Limbs4.ofNat natVal) hlt255 b
  refine ⟨by simpa [digestWithIdx, natVal] using hb.1,
    by simpa [digestWithIdx, natVal] using hb.2, ?_⟩
  have h1 : bytesTo255BitLimbs4 (digestWithIdx nonZero i b).toByteArray = Limbs4.ofNat natVal := by
    simpa [digestWithIdx, natVal] using hb.1
  rw [h1, Limbs4.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]

lemma digestAccepted_digestWithIdx {modLimbs : Limbs4} {nMod : Nat}
    (hMod : modLimbs.toNat = nMod) (hBound : nMod < 2 ^ 255) (nonZero : Bool)
    {i : Nat} (hi : i < if nonZero then nMod - 1 else nMod) (b : Fin 2) :
    digestAccepted modLimbs nonZero (digestWithIdx nonZero i b) = true := by
  have hb := (bytesTo255BitLimbs4_digestWithIdx nonZero hBound hi b).2.2
  rw [digestAccepted_iff, hMod, hb]
  cases nonZero <;> simp at hi ⊢ <;> omega

def digestAcceptedEquiv (modLimbs : Limbs4) (nMod : Nat)
    (hMod : modLimbs.toNat = nMod) (hBound : nMod < 2 ^ 255) (nonZero : Bool) :
    {d : Digest32 // digestAccepted modLimbs nonZero d = true} ≃
      Fin (if nonZero then nMod - 1 else nMod) × Fin 2 where
  toFun d :=
    have hd := (digestAccepted_iff modLimbs nonZero d.1).mp d.2
    (⟨if nonZero then (bytesTo255BitLimbs4 d.1.toByteArray).toNat - 1
        else (bytesTo255BitLimbs4 d.1.toByteArray).toNat, by
      cases nonZero with
      | false => simpa [hMod] using hd.1
      | true =>
          have hlt := hd.1
          have hpos := hd.2 rfl
          simp only [↓reduceIte] at hlt hpos ⊢
          omega⟩, digestTopBit d.1)
  invFun p := ⟨digestWithIdx nonZero p.1.val p.2,
    digestAccepted_digestWithIdx hMod hBound nonZero p.1.isLt p.2⟩
  left_inv d := by
    ext1
    have hd := (digestAccepted_iff modLimbs nonZero d.1).mp d.2
    have hnat : (if nonZero then (bytesTo255BitLimbs4 d.1.toByteArray).toNat - 1 + 1
        else (bytesTo255BitLimbs4 d.1.toByteArray).toNat) =
        (bytesTo255BitLimbs4 d.1.toByteArray).toNat := by
      cases nonZero with
      | false => rfl
      | true => have := hd.2 rfl; simp only [↓reduceIte]; omega
    have hlt255 := bytesTo255BitLimbs4_lt_255 d.1
    dsimp only [digestWithIdx]
    have hof : Limbs4.ofNat (bytesTo255BitLimbs4 d.1.toByteArray).toNat =
        bytesTo255BitLimbs4 d.1.toByteArray := limbs4_ofNat_toNat_of_lt _
    cases nonZero with
    | false =>
        simp only [Bool.false_eq_true, ↓reduceIte]
        rw [hof, digestWithTopBit_bytesTo255BitLimbs4]
    | true =>
        simp only [↓reduceIte]
        have h1 : (bytesTo255BitLimbs4 d.1.toByteArray).toNat - 1 + 1 =
            (bytesTo255BitLimbs4 d.1.toByteArray).toNat := by
          have := hd.2 rfl; omega
        rw [h1, hof, digestWithTopBit_bytesTo255BitLimbs4]
  right_inv p := by
    rcases p with ⟨i, b⟩
    have hbij := bytesTo255BitLimbs4_digestWithIdx nonZero hBound i.isLt b
    ext
    · simp only [hbij.2.2]
      cases nonZero <;> simp
    · exact congrArg Fin.val hbij.2.1

lemma digest32_card : Fintype.card Digest32 = 2 ^ 256 := by
  have e : Digest32 ≃ (Fin 32 → UInt8) :=
    ⟨fun v i => v[i], Vector.ofFn, fun v => by ext i hi; simp, fun f => by ext i; simp⟩
  rw [Fintype.card_congr e, Fintype.card_fun, Fintype.card_fin,
    Fintype.card_congr equivFinUInt8.symm, Fintype.card_fin]
  norm_num

lemma card_digestAccepted_eq (modLimbs : Limbs4) (nMod : Nat)
    (hMod : modLimbs.toNat = nMod) (hBound : nMod < 2 ^ 255) (nonZero : Bool) :
    (Finset.univ.filter fun d : Digest32 => digestAccepted modLimbs nonZero d = true).card =
      2 * (if nonZero then nMod - 1 else nMod) := by
  have he := Fintype.card_congr (digestAcceptedEquiv modLimbs nMod hMod hBound nonZero)
  rw [Fintype.card_subtype, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, mul_comm] at he
  exact he

lemma prEvent_digestAccepted_false_le_half (modLimbs : Limbs4) (nMod : Nat)
    (hMod : modLimbs.toNat = nMod) (hLow : 2 ^ 254 + 1 ≤ nMod) (hBound : nMod < 2 ^ 255)
    (nonZero : Bool) :
    Pr{let d ← ($ᵗ Digest32 : ProbComp Digest32)}[digestAccepted modLimbs nonZero d = false] ≤
      (1 / 2 : ℝ≥0∞) := by
  rw [SampleableType.prEvent_uniformSample, digest32_card]
  have hpart :
      (Finset.univ.filter fun d : Digest32 => digestAccepted modLimbs nonZero d = true).card +
      (Finset.univ.filter fun d : Digest32 => digestAccepted modLimbs nonZero d = false).card =
      2 ^ 256 := by
    have hdisj : Disjoint
        (Finset.univ.filter fun d : Digest32 => digestAccepted modLimbs nonZero d = true)
        (Finset.univ.filter fun d : Digest32 => digestAccepted modLimbs nonZero d = false) := by
      rw [Finset.disjoint_filter]
      intro d _ h1 h2; rw [h1] at h2; cases h2
    have hunion :
        (Finset.univ.filter fun d : Digest32 => digestAccepted modLimbs nonZero d = true) ∪
        (Finset.univ.filter fun d : Digest32 => digestAccepted modLimbs nonZero d = false) =
        Finset.univ := by
      ext d
      simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
      cases digestAccepted modLimbs nonZero d <;> simp
    rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_univ, digest32_card]
  have hacc := card_digestAccepted_eq modLimbs nMod hMod hBound nonZero
  have hhalf : 2 ^ 255 ≤ 2 * (if nonZero then nMod - 1 else nMod) := by
    cases nonZero <;> simp <;> omega
  have hrej_le :
      (Finset.univ.filter fun d : Digest32 => digestAccepted modLimbs nonZero d = false).card ≤
        2 ^ 255 := by omega
  have h255_ne0 : (2 ^ 255 : ℝ≥0∞) ≠ 0 := by positivity
  have h255_net : (2 ^ 255 : ℝ≥0∞) ≠ ⊤ := by norm_num
  calc
    ((Finset.univ.filter fun d : Digest32 => digestAccepted modLimbs nonZero d = false).card :
        ℝ≥0∞) / (2 ^ 256 : Nat)
      ≤ ((2 ^ 255 : Nat) : ℝ≥0∞) / (2 ^ 256 : Nat) := by gcongr
    _ = ((2 ^ 255 : ℝ≥0∞) * 1) / ((2 ^ 255 : ℝ≥0∞) * 2) := by
        rw [Nat.cast_pow, Nat.cast_ofNat, Nat.cast_pow, Nat.cast_ofNat, mul_one,
          show (2 ^ 256 : ℝ≥0∞) = 2 ^ 255 * 2 by ring]
    _ = 1 / 2 := ENNReal.mul_div_mul_left _ _ h255_ne0 h255_net

lemma lintegral_uniformDigest32_accepted (modLimbs : Limbs4) (nMod : Nat)
    (hMod : modLimbs.toNat = nMod) (hBound : nMod < 2 ^ 255) (nonZero : Bool)
    (f : Digest32 → ℝ≥0∞) :
    letI : MeasurableSpace Digest32 := ⊤
    letI : MeasurableSpace (Fin 2) := ⊤
    (∫⁻ d, (if digestAccepted modLimbs nonZero d = true then f d else 0)
        ∂𝒟[($ᵗ Digest32 : ProbComp Digest32)]) =
      ∑ i : Fin (if nonZero then nMod - 1 else nMod), (2 / (2 ^ 256 : ℝ≥0∞)) *
        (∫⁻ b : Fin 2, f (digestWithIdx nonZero i.val b) ∂𝒟[($ᵗ Fin 2 : ProbComp (Fin 2))]) := by
  let : MeasurableSpace Digest32 := ⊤
  let : MeasurableSpace (Fin 2) := ⊤
  rw [MeasureTheory.lintegral_fintype]
  simp_rw [SampleableType.evalDist_uniformSample, ProbabilityTheory.uniformOn_univ_apply_singleton,
    digest32_card, Nat.cast_pow, Nat.cast_ofNat]
  have hsum_d :
      (∑ d : Digest32, (if digestAccepted modLimbs nonZero d = true then f d else 0) *
          ((2 ^ 256 : ℝ≥0∞)⁻¹)) =
        (∑ p : Fin (if nonZero then nMod - 1 else nMod) × Fin 2,
            f (digestWithIdx nonZero p.1.val p.2)) *
          (2 ^ 256 : ℝ≥0∞)⁻¹ := by
    have hsub : (∑ d : Digest32, if digestAccepted modLimbs nonZero d = true then f d else 0) =
        ∑ d : {d : Digest32 // digestAccepted modLimbs nonZero d = true}, f d.1 := by
      have hadd := Fintype.sum_subtype_add_sum_subtype
        (fun d : Digest32 => digestAccepted modLimbs nonZero d = true)
        (fun d => if digestAccepted modLimbs nonZero d = true then f d else 0)
      have hp : (∑ i : {d : Digest32 // digestAccepted modLimbs nonZero d = true},
          if digestAccepted modLimbs nonZero i.1 = true then f i.1 else 0) =
          ∑ i : {d : Digest32 // digestAccepted modLimbs nonZero d = true}, f i.1 :=
        Finset.sum_congr rfl fun i _ => by simp only [i.2, ↓reduceIte]
      have hn : (∑ i : {d : Digest32 // ¬ digestAccepted modLimbs nonZero d = true},
          if digestAccepted modLimbs nonZero i.1 = true then f i.1 else 0) = 0 :=
        Finset.sum_eq_zero fun i _ => by simp only [i.2, Bool.false_eq_true, ↓reduceIte]
      rw [← hadd, hp, hn, add_zero]
    have heqv_d := Fintype.sum_equiv (digestAcceptedEquiv modLimbs nMod hMod hBound nonZero).symm
      (fun p : Fin (if nonZero then nMod - 1 else nMod) × Fin 2 =>
        f (digestWithIdx nonZero p.1.val p.2))
      (fun d : {d : Digest32 // digestAccepted modLimbs nonZero d = true} => f d.1)
      (fun _ => rfl)
    rw [← Finset.sum_mul, hsub, ← heqv_d]
  rw [hsum_d]
  have heqv := Fintype.sum_prod_type (fun p : Fin (if nonZero then nMod - 1 else nMod) × Fin 2 =>
    f (digestWithIdx nonZero p.1.val p.2))
  rw [heqv, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [MeasureTheory.lintegral_fintype]
  simp_rw [@ProbabilityTheory.uniformOn_univ_apply_singleton (Fin 2) _ ⟨fun _ => trivial⟩,
    Fintype.card_fin]
  have hcast2 : ((2 : Nat) : ℝ≥0∞) = (2 : ℝ≥0∞) := rfl
  rw [hcast2]
  have h2 : ∀ g : Fin 2 → ℝ≥0∞, (∑ b : Fin 2, g b * ((2 : ℝ≥0∞)⁻¹)) =
      (∑ b : Fin 2, g b) * (2 : ℝ≥0∞)⁻¹ := fun g => by rw [Finset.sum_mul]
  rw [h2]
  have hmul : (2 / (2 ^ 256 : ℝ≥0∞)) * ((∑ b : Fin 2, f (digestWithIdx nonZero i.val b)) *
      (2 : ℝ≥0∞)⁻¹) =
      (∑ b : Fin 2, f (digestWithIdx nonZero i.val b)) * (2 ^ 256 : ℝ≥0∞)⁻¹ := by
    have h2ne0 : (2 : ℝ≥0∞) ≠ 0 := by norm_num
    have h2net : (2 : ℝ≥0∞) ≠ ⊤ := by norm_num
    calc
      (2 / (2 ^ 256 : ℝ≥0∞)) * ((∑ b : Fin 2, f (digestWithIdx nonZero i.val b)) * (2 : ℝ≥0∞)⁻¹)
        = (2 * (2 : ℝ≥0∞)⁻¹) *
            ((∑ b : Fin 2, f (digestWithIdx nonZero i.val b)) * (2 ^ 256 : ℝ≥0∞)⁻¹) := by
            simp only [div_eq_mul_inv]; ring
      _ = 1 * ((∑ b : Fin 2, f (digestWithIdx nonZero i.val b)) * (2 ^ 256 : ℝ≥0∞)⁻¹) := by
            rw [ENNReal.mul_inv_cancel h2ne0 h2net]
      _ = _ := one_mul _
  exact hmul.symm

lemma byteArray_ext_iff (a b : ByteArray) :
    a = b ↔ a.size = b.size ∧
      ∀ i (ha : i < a.size) (hb : i < b.size), a[i]'ha = b[i]'hb := by
  constructor
  · rintro rfl; exact ⟨rfl, fun _ _ _ => rfl⟩
  · rintro ⟨hsz, hget⟩
    apply ByteArray.ext
    apply Array.ext hsz
    exact hget

lemma byteArray_extract_append_left (a b : ByteArray) :
    (a ++ b).extract 0 a.size = a := by
  apply (byteArray_ext_iff _ _).mpr
  refine ⟨by rw [ByteArray.size_extract, ByteArray.size_append]; omega, fun i hi1 hi2 => ?_⟩
  simp only [ByteArray.getElem_extract, Nat.zero_add, ByteArray.getElem_append_left hi2]

lemma byteArray_extract_append_mid (a b c : ByteArray) :
    (a ++ b ++ c).extract a.size (a.size + b.size) = b := by
  apply (byteArray_ext_iff _ _).mpr
  refine ⟨by rw [ByteArray.size_extract, ByteArray.size_append, ByteArray.size_append]; omega,
    fun i hi1 hi2 => ?_⟩
  have hlt1 : a.size + i < (a ++ b).size := by rw [ByteArray.size_append]; omega
  simp only [ByteArray.getElem_extract, ByteArray.getElem_append_left hlt1,
    ByteArray.getElem_append_right (by omega : a.size ≤ a.size + i), Nat.add_sub_cancel_left]

lemma digest32_ofByteArray_toByteArray (d : Digest32) :
    Digest32.ofByteArray d.toByteArray = d := by
  ext i hi
  simp [Digest32.ofByteArray, Digest32.toByteArray]

lemma digest32_toByteArray_size (d : Digest32) :
    d.toByteArray.size = 32 := by
  simp [ByteArray.size, Digest32.toByteArray]

lemma expandTag_size : transcriptExpandDomainTag.toUTF8.size = 28 := by decide
lemma ratchetTag_size : transcriptRatchetDomainTag.toUTF8.size = 28 := by decide
lemma ratchetTag_ne_expandTag_at18 :
    transcriptRatchetDomainTag.toUTF8[18]'(by rw [ratchetTag_size]; omega) ≠
      transcriptExpandDomainTag.toUTF8[18]'(by rw [expandTag_size]; omega) := by decide

def expandSeedOf (q : ByteArray) : Option (Digest32 × UInt64) :=
  let tag := transcriptExpandDomainTag.toUTF8
  if q.size == tag.size + 40 && q.extract 0 tag.size == tag then
    some (Digest32.ofByteArray (q.extract tag.size (tag.size + 32)), loadUInt64LE q (tag.size + 32))
  else none

def isExpandQuery (q : ByteArray) : Bool := (expandSeedOf q).isSome

def ratchetSeedOf (q : ByteArray) : Option Digest32 :=
  let tag := transcriptRatchetDomainTag.toUTF8
  if !isExpandQuery q && tag.size + 32 ≤ q.size && q.extract 0 tag.size == tag then
    some (Digest32.ofByteArray (q.extract tag.size (tag.size + 32)))
  else none

def isFirstRatchetQuery (firstLabels : List String) (q : ByteArray) : Bool :=
  !isExpandQuery q &&
    firstLabels.any fun lbl =>
      let suf := encodeFramedHeaderBytes transcriptTagRatchet lbl
      suf.size ≤ q.size && q.extract (q.size - suf.size) q.size == suf

lemma byteArray_getBang_eq (b : ByteArray) (i : Nat) (hi : i < b.size) :
    b.get! i = b[i]'hi := by
  simp [ByteArray.get!, getElem!_pos, hi]; rfl

lemma loadUInt64LE_append_exact (p : ByteArray) (w : UInt64) :
    loadUInt64LE (p ++ encodeUInt64LE w) p.size = w := by
  have hget : ∀ (k : Nat) (hk : k < 8),
      (p ++ encodeUInt64LE w).get! (p.size + k) =
        (encodeUInt64LE w)[k]'(by rw [encodeUInt64LE_size]; exact hk) := fun k hk => by
    have hlt : p.size + k < (p ++ encodeUInt64LE w).size := by
      rw [ByteArray.size_append, encodeUInt64LE_size]; omega
    rw [byteArray_getBang_eq _ _ hlt,
      ByteArray.getElem_append_right (by omega : p.size ≤ p.size + k)]
    simp only [Nat.add_sub_cancel_left]
  have hget0 : (p ++ encodeUInt64LE w).get! p.size =
      (encodeUInt64LE w)[0]'(by rw [encodeUInt64LE_size]; omega) := by
    simpa using hget 0 (by omega)
  unfold loadUInt64LE
  rw [hget0, hget 1 (by omega), hget 2 (by omega), hget 3 (by omega),
    hget 4 (by omega), hget 5 (by omega), hget 6 (by omega), hget 7 (by omega)]
  unfold encodeUInt64LE
  exact reconstruct_uInt64LE w

lemma expandSeedOf_encodeExpandQueryBytes (seed : Digest32) (ctr : UInt64) :
    expandSeedOf (encodeExpandQueryBytes transcriptExpandDomainTag seed ctr) = some (seed, ctr) := by
  have hsz : (encodeExpandQueryBytes transcriptExpandDomainTag seed ctr).size =
      transcriptExpandDomainTag.toUTF8.size + 40 := by
    rw [encodeExpandQueryBytes, ByteArray.size_append, ByteArray.size_append,
      digest32_toByteArray_size, encodeUInt64LE_size]
  have hpref : (encodeExpandQueryBytes transcriptExpandDomainTag seed ctr).extract 0
      transcriptExpandDomainTag.toUTF8.size = transcriptExpandDomainTag.toUTF8 := by
    rw [encodeExpandQueryBytes, ByteArray.append_assoc]
    exact byteArray_extract_append_left _ _
  have hseed : (encodeExpandQueryBytes transcriptExpandDomainTag seed ctr).extract
      transcriptExpandDomainTag.toUTF8.size (transcriptExpandDomainTag.toUTF8.size + 32) =
      seed.toByteArray := by
    rw [encodeExpandQueryBytes]
    have hs : seed.toByteArray.size = 32 := digest32_toByteArray_size seed
    rw [← hs]
    exact byteArray_extract_append_mid _ _ _
  have hctr : loadUInt64LE (encodeExpandQueryBytes transcriptExpandDomainTag seed ctr)
      (transcriptExpandDomainTag.toUTF8.size + 32) = ctr := by
    rw [encodeExpandQueryBytes]
    have hps : (transcriptExpandDomainTag.toUTF8 ++ seed.toByteArray).size =
        transcriptExpandDomainTag.toUTF8.size + 32 := by
      rw [ByteArray.size_append, digest32_toByteArray_size]
    rw [← hps]
    exact loadUInt64LE_append_exact _ ctr
  unfold expandSeedOf
  dsimp only
  have hcond : ((encodeExpandQueryBytes transcriptExpandDomainTag seed ctr).size ==
      transcriptExpandDomainTag.toUTF8.size + 40 &&
      (encodeExpandQueryBytes transcriptExpandDomainTag seed ctr).extract 0
        transcriptExpandDomainTag.toUTF8.size == transcriptExpandDomainTag.toUTF8) = true := by
    simp only [hsz, beq_self_eq_true, hpref, Bool.and_self]
  simp only [hcond, ↓reduceIte, hseed, digest32_ofByteArray_toByteArray, hctr]

lemma byteArray_split_three {q : ByteArray} {a b : Nat}
    (ha : a ≤ b) (hb : b ≤ q.size) :
    (q.extract 0 a ++ q.extract a b) ++ q.extract b q.size = q := by
  have hsz1 : (q.extract 0 a ++ q.extract a b).size = b := by
    rw [ByteArray.size_append, ByteArray.size_extract, ByteArray.size_extract]; omega
  apply (byteArray_ext_iff _ _).mpr
  refine ⟨by rw [ByteArray.size_append, hsz1, ByteArray.size_extract]; omega, fun i hi1 hi2 => ?_⟩
  by_cases h1 : i < a
  · have hlt1 : i < (q.extract 0 a ++ q.extract a b).size := by omega
    have hlt2 : i < (q.extract 0 a).size := by rw [ByteArray.size_extract]; omega
    simp only [ByteArray.getElem_append_left hlt1, ByteArray.getElem_append_left hlt2,
      ByteArray.getElem_extract, Nat.zero_add]
  · by_cases h2 : i < b
    · have hlt1 : i < (q.extract 0 a ++ q.extract a b).size := by omega
      have hge2 : (q.extract 0 a).size ≤ i := by rw [ByteArray.size_extract]; omega
      simp only [ByteArray.getElem_append_left hlt1, ByteArray.getElem_append_right hge2,
        ByteArray.getElem_extract, ByteArray.size_extract, Nat.min_eq_left (by omega : a ≤ q.size),
        Nat.sub_zero, Nat.add_sub_cancel' (by omega : a ≤ i)]
    · have hge1 : (q.extract 0 a ++ q.extract a b).size ≤ i := by rw [hsz1]; omega
      simp only [ByteArray.getElem_append_right hge1, hsz1, ByteArray.getElem_extract,
        Nat.add_sub_cancel' (by omega : b ≤ i)]

lemma digest32_toByteArray_ofByteArray_of_size {b : ByteArray} (hb : b.size = 32) :
    (Digest32.ofByteArray b).toByteArray = b := by
  have hv : Digest32.ofByteArray b = ⟨b.data, hb⟩ := by
    ext i hi
    simp [Digest32.ofByteArray, Array.getD, hb]
  exact congrArg Digest32.toByteArray hv

lemma encodeUInt64LE_of_bytes_eq (b0 b1 b2 b3 b4 b5 b6 b7 : UInt8) :
    encodeUInt64LE (b0.toUInt64 ||| (b1.toUInt64 <<< 8) ||| (b2.toUInt64 <<< 16) |||
        (b3.toUInt64 <<< 24) ||| (b4.toUInt64 <<< 32) ||| (b5.toUInt64 <<< 40) |||
        (b6.toUInt64 <<< 48) ||| (b7.toUInt64 <<< 56)) =
      ByteArray.mk #[b0, b1, b2, b3, b4, b5, b6, b7] := by
  have hw := (uInt64_load_bytes b0 b1 b2 b3 b4 b5 b6 b7).1
  have hlt0 := b0.toNat_lt; have hlt1 := b1.toNat_lt; have hlt2 := b2.toNat_lt; have hlt3 := b3.toNat_lt
  have hlt4 := b4.toNat_lt; have hlt5 := b5.toNat_lt; have hlt6 := b6.toNat_lt; have hlt7 := b7.toNat_lt
  unfold encodeUInt64LE
  congr 2
  simp only [List.cons.injEq, and_true]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    (apply UInt8.toNat_inj.mp;
      simp only [UInt8.toNat_ofNat', Nat.shiftRight_eq_div_pow,
        show (255 : Nat) = 2 ^ 8 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod];
      rw [hw]; omega)

lemma byteArray_mk8_eq_extract (q : ByteArray) (k : Nat) (hk : k + 8 ≤ q.size) :
    ByteArray.mk #[q[k]'(by omega), q[k + 1]'(by omega), q[k + 2]'(by omega),
        q[k + 3]'(by omega), q[k + 4]'(by omega), q[k + 5]'(by omega),
        q[k + 6]'(by omega), q[k + 7]'(by omega)] =
      q.extract k (k + 8) := by
  have h8 : ∀ a0 a1 a2 a3 a4 a5 a6 a7 : UInt8,
      (ByteArray.mk #[a0, a1, a2, a3, a4, a5, a6, a7]).size = 8 := fun _ _ _ _ _ _ _ _ => rfl
  apply (byteArray_ext_iff _ _).mpr
  refine ⟨by rw [h8, ByteArray.size_extract]; omega, fun i hi1 hi2 => ?_⟩
  have hi8 : i < 8 := by rw [h8] at hi1; exact hi1
  rw [ByteArray.getElem_extract]
  rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7) with
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl

lemma encodeUInt64LE_loadUInt64LE_of_size {q : ByteArray} {k : Nat}
    (hk : k + 8 ≤ q.size) :
    encodeUInt64LE (loadUInt64LE q k) = q.extract k (k + 8) := by
  have hw : loadUInt64LE q k =
      (q[k]'(by omega)).toUInt64 ||| ((q[k + 1]'(by omega)).toUInt64 <<< 8) |||
        ((q[k + 2]'(by omega)).toUInt64 <<< 16) ||| ((q[k + 3]'(by omega)).toUInt64 <<< 24) |||
        ((q[k + 4]'(by omega)).toUInt64 <<< 32) ||| ((q[k + 5]'(by omega)).toUInt64 <<< 40) |||
        ((q[k + 6]'(by omega)).toUInt64 <<< 48) ||| ((q[k + 7]'(by omega)).toUInt64 <<< 56) := by
    unfold loadUInt64LE
    rw [byteArray_getBang_eq q k (by omega), byteArray_getBang_eq q (k + 1) (by omega),
      byteArray_getBang_eq q (k + 2) (by omega), byteArray_getBang_eq q (k + 3) (by omega),
      byteArray_getBang_eq q (k + 4) (by omega), byteArray_getBang_eq q (k + 5) (by omega),
      byteArray_getBang_eq q (k + 6) (by omega), byteArray_getBang_eq q (k + 7) (by omega)]
  rw [hw, encodeUInt64LE_of_bytes_eq, byteArray_mk8_eq_extract q k hk]

lemma expandSeedOf_eq_some_iff (q : ByteArray) (seed : Digest32) (ctr : UInt64) :
    expandSeedOf q = some (seed, ctr) ↔
      q = encodeExpandQueryBytes transcriptExpandDomainTag seed ctr := by
  constructor
  · intro h
    unfold expandSeedOf at h
    dsimp only at h
    split_ifs at h with hcond
    · simp only [Option.some.injEq, Prod.mk.injEq] at h
      rcases h with ⟨rfl, rfl⟩
      simp only [Bool.and_eq_true, beq_iff_eq] at hcond
      rcases hcond with ⟨hqsz, hpref⟩
      have hsp := byteArray_split_three (q := q)
        (a := transcriptExpandDomainTag.toUTF8.size)
        (b := transcriptExpandDomainTag.toUTF8.size + 32)
        (by omega) (by rw [hqsz]; omega)
      have hmid : (Digest32.ofByteArray (q.extract transcriptExpandDomainTag.toUTF8.size
          (transcriptExpandDomainTag.toUTF8.size + 32))).toByteArray =
          q.extract transcriptExpandDomainTag.toUTF8.size
            (transcriptExpandDomainTag.toUTF8.size + 32) := by
        apply digest32_toByteArray_ofByteArray_of_size
        rw [ByteArray.size_extract, hqsz]
        omega
      have htail : encodeUInt64LE (loadUInt64LE q (transcriptExpandDomainTag.toUTF8.size + 32)) =
          q.extract (transcriptExpandDomainTag.toUTF8.size + 32) q.size := by
        rw [encodeUInt64LE_loadUInt64LE_of_size (by rw [hqsz])]
        congr 1
        rw [hqsz]
      rw [encodeExpandQueryBytes]
      calc
        q = q.extract 0 transcriptExpandDomainTag.toUTF8.size ++
              q.extract transcriptExpandDomainTag.toUTF8.size
                (transcriptExpandDomainTag.toUTF8.size + 32) ++
              q.extract (transcriptExpandDomainTag.toUTF8.size + 32) q.size := hsp.symm
        _ = _ := by rw [hpref, hmid, htail]
  · rintro rfl; exact expandSeedOf_encodeExpandQueryBytes seed ctr

lemma isExpandQuery_encodeExpandQueryBytes (seed : Digest32) (ctr : UInt64) :
    isExpandQuery (encodeExpandQueryBytes transcriptExpandDomainTag seed ctr) = true := by
  simp [isExpandQuery, expandSeedOf_encodeExpandQueryBytes]

lemma ratchet_not_expand_abstract (tagR tagE rest1 rest2 : ByteArray)
    (ht18 : 18 < tagR.size) (he18 : 18 < tagE.size)
    (hne : tagR[18]'ht18 ≠ tagE[18]'he18)
    (hsz : (tagR ++ rest1 ++ rest2).size = tagE.size + 40)
    (hex : (tagR ++ rest1 ++ rest2).extract 0 tagE.size = tagE) : False := by
  have h18_ex : 18 < ((tagR ++ rest1 ++ rest2).extract 0 tagE.size).size := by
    rw [ByteArray.size_extract, hsz]; omega
  have h18 : ((tagR ++ rest1 ++ rest2).extract 0 tagE.size)[18]'h18_ex = tagE[18]'he18 := by
    have hcongr : ∀ {a b : ByteArray} {k : Nat} (ha : k < a.size) (hb : k < b.size),
        a = b → a[k]'ha = b[k]'hb := by rintro a _ k ha _ rfl; rfl
    exact hcongr h18_ex he18 hex
  have hpre : 18 < (tagR ++ rest1).size := by rw [ByteArray.size_append]; omega
  simp only [ByteArray.getElem_extract, Nat.zero_add, ByteArray.getElem_append_left hpre,
    ByteArray.getElem_append_left ht18] at h18
  exact hne h18

lemma ratchetSeedOf_append_ratchet (seed : Digest32) (rest : ByteArray) (lbl : String) :
    ratchetSeedOf (transcriptRatchetDomainTag.toUTF8 ++ seed.toByteArray ++ rest ++
        encodeFramedHeaderBytes transcriptTagRatchet lbl) = some seed := by
  have hnot_exp : isExpandQuery (transcriptRatchetDomainTag.toUTF8 ++ seed.toByteArray ++ rest ++
      encodeFramedHeaderBytes transcriptTagRatchet lbl) = false := by
    by_contra hexp
    have hexp' : isExpandQuery _ = true := Bool.eq_true_of_not_eq_false hexp
    unfold isExpandQuery expandSeedOf at hexp'
    dsimp only at hexp'
    split_ifs at hexp' with hcond
    · simp only [Bool.and_eq_true, beq_iff_eq] at hcond
      exact ratchet_not_expand_abstract transcriptRatchetDomainTag.toUTF8
        transcriptExpandDomainTag.toUTF8 (seed.toByteArray ++ rest)
        (encodeFramedHeaderBytes transcriptTagRatchet lbl)
        (by rw [ratchetTag_size]; omega) (by rw [expandTag_size]; omega)
        ratchetTag_ne_expandTag_at18
        (by simpa [ByteArray.append_assoc] using hcond.1)
        (by simpa [ByteArray.append_assoc] using hcond.2)
    · cases hexp'
  have hsz : transcriptRatchetDomainTag.toUTF8.size + 32 ≤
      (transcriptRatchetDomainTag.toUTF8 ++ seed.toByteArray ++ rest ++
        encodeFramedHeaderBytes transcriptTagRatchet lbl).size := by
    rw [ByteArray.size_append, ByteArray.size_append, ByteArray.size_append,
      digest32_toByteArray_size]
    omega
  have hpref : (transcriptRatchetDomainTag.toUTF8 ++ seed.toByteArray ++ rest ++
      encodeFramedHeaderBytes transcriptTagRatchet lbl).extract 0
      transcriptRatchetDomainTag.toUTF8.size = transcriptRatchetDomainTag.toUTF8 := by
    rw [ByteArray.append_assoc, ByteArray.append_assoc]
    exact byteArray_extract_append_left _ _
  have hmid : (transcriptRatchetDomainTag.toUTF8 ++ seed.toByteArray ++ rest ++
      encodeFramedHeaderBytes transcriptTagRatchet lbl).extract
      transcriptRatchetDomainTag.toUTF8.size
      (transcriptRatchetDomainTag.toUTF8.size + 32) = seed.toByteArray := by
    rw [ByteArray.append_assoc]
    have hs : seed.toByteArray.size = 32 := digest32_toByteArray_size seed
    rw [← hs]
    exact byteArray_extract_append_mid _ _ _
  unfold ratchetSeedOf
  dsimp only
  have hcond : (!isExpandQuery (transcriptRatchetDomainTag.toUTF8 ++ seed.toByteArray ++ rest ++
      encodeFramedHeaderBytes transcriptTagRatchet lbl) &&
      decide (transcriptRatchetDomainTag.toUTF8.size + 32 ≤
        (transcriptRatchetDomainTag.toUTF8 ++ seed.toByteArray ++ rest ++
          encodeFramedHeaderBytes transcriptTagRatchet lbl).size) &&
      ((transcriptRatchetDomainTag.toUTF8 ++ seed.toByteArray ++ rest ++
        encodeFramedHeaderBytes transcriptTagRatchet lbl).extract 0
        transcriptRatchetDomainTag.toUTF8.size ==
        transcriptRatchetDomainTag.toUTF8)) = true := by
    simp only [hnot_exp, Bool.not_false, hsz, decide_true,
      hpref, beq_self_eq_true, Bool.and_self]
  simp only [hcond, ↓reduceIte, hmid, digest32_ofByteArray_toByteArray]

lemma isFirstRatchetQuery_of_mem {firstLabels : List String} {pref : ByteArray}
    {lbl : String} (hlbl : lbl ∈ firstLabels)
    (hnot : isExpandQuery (pref ++ encodeFramedHeaderBytes transcriptTagRatchet lbl) = false) :
    isFirstRatchetQuery firstLabels (pref ++ encodeFramedHeaderBytes transcriptTagRatchet lbl) = true := by
  let suf := encodeFramedHeaderBytes transcriptTagRatchet lbl
  have hle : suf.size ≤ (pref ++ suf).size := by rw [ByteArray.size_append]; omega
  have hqsz : (pref ++ suf).size - suf.size = pref.size := by rw [ByteArray.size_append]; omega
  have hsuf : (pref ++ suf).extract ((pref ++ suf).size - suf.size) (pref ++ suf).size = suf := by
    rw [hqsz]
    apply (byteArray_ext_iff _ _).mpr
    refine ⟨by rw [ByteArray.size_extract, ByteArray.size_append]; omega, fun i hi1 hi2 => ?_⟩
    simp only [ByteArray.getElem_extract, ByteArray.getElem_append_right (by omega : pref.size ≤ pref.size + i),
      Nat.add_sub_cancel_left]
  simp only [isFirstRatchetQuery, hnot, Bool.not_false, Bool.true_and, List.any_eq_true,
    Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq]
  exact ⟨lbl, hlbl, hle, hsuf⟩

lemma encodeFramedHeaderBytes_last (tag : UInt8) (lbl : String)
    (hlbl : 0 < lbl.toUTF8.size) :
    (encodeFramedHeaderBytes tag lbl)[(encodeFramedHeaderBytes tag lbl).size - 1]'(by
      rw [encodeFramedHeaderBytes_size]; omega) =
      lbl.toUTF8[lbl.toUTF8.size - 1]'(by omega) := by
  have hhdr : (ByteArray.mk #[tag] ++ encodeUInt64LE lbl.toUTF8.size.toUInt64).size = 9 := by
    rw [ByteArray.size_append, encodeUInt64LE_size]
    have hs1 : (ByteArray.mk #[tag]).size = 1 := rfl
    rw [hs1]
  have happ : ((ByteArray.mk #[tag] ++ encodeUInt64LE lbl.toUTF8.size.toUInt64) ++ lbl.toUTF8).size =
      9 + lbl.toUTF8.size := by
    rw [← hhdr]
    exact ByteArray.size_append
  have hge : (ByteArray.mk #[tag] ++ encodeUInt64LE lbl.toUTF8.size.toUInt64).size ≤
      ((ByteArray.mk #[tag] ++ encodeUInt64LE lbl.toUTF8.size.toUInt64) ++ lbl.toUTF8).size - 1 := by
    omega
  have hidx : ((ByteArray.mk #[tag] ++ encodeUInt64LE lbl.toUTF8.size.toUInt64) ++ lbl.toUTF8).size - 1 -
      (ByteArray.mk #[tag] ++ encodeUInt64LE lbl.toUTF8.size.toUInt64).size =
      lbl.toUTF8.size - 1 := by
    omega
  have h2 : (encodeFramedHeaderBytes tag lbl)[(encodeFramedHeaderBytes tag lbl).size - 1]'(by
      rw [encodeFramedHeaderBytes_size]; omega) =
      ((ByteArray.mk #[tag] ++ encodeUInt64LE lbl.toUTF8.size.toUInt64) ++ lbl.toUTF8)[
        ((ByteArray.mk #[tag] ++ encodeUInt64LE lbl.toUTF8.size.toUInt64) ++ lbl.toUTF8).size - 1]'(by omega) := by
    simp only [encodeFramedHeaderBytes]
  rw [h2, ByteArray.getElem_append_right hge]
  simp only [hidx]

lemma suffix_lastByte_eq_of_extract (pref suf suf0 : ByteArray)
    (hs : 1 ≤ suf.size) (hs0 : 1 ≤ suf0.size) (hle : suf.size ≤ (pref ++ suf0).size)
    (hex : (pref ++ suf0).extract ((pref ++ suf0).size - suf.size) (pref ++ suf0).size = suf) :
    suf[suf.size - 1]'(by omega) = suf0[suf0.size - 1]'(by omega) := by
  have hex_sz : ((pref ++ suf0).extract ((pref ++ suf0).size - suf.size) (pref ++ suf0).size).size =
      suf.size := by rw [ByteArray.size_extract]; omega
  have hidx1 : suf.size - 1 <
      ((pref ++ suf0).extract ((pref ++ suf0).size - suf.size) (pref ++ suf0).size).size := by omega
  have hidx2 : suf.size - 1 < suf.size := by omega
  have hcongr : ∀ {a b : ByteArray} {k : Nat} (ha : k < a.size) (hb : k < b.size),
      a = b → a[k]'ha = b[k]'hb := by rintro a _ k ha _ rfl; rfl
  have hbyte := hcongr hidx1 hidx2 hex
  rw [ByteArray.getElem_extract] at hbyte
  have hsz : (pref ++ suf0).size = pref.size + suf0.size := ByteArray.size_append
  have hge : pref.size ≤ (pref ++ suf0).size - suf.size + (suf.size - 1) := by omega
  rw [ByteArray.getElem_append_right hge] at hbyte
  have hsub : (pref ++ suf0).size - suf.size + (suf.size - 1) - pref.size = suf0.size - 1 := by omega
  rw [← hbyte]
  simp only [hsub]

lemma isFirstRatchetQuery_false_of_lastByte_ne {firstLabels : List String}
    {pref : ByteArray} {lbl : String} (hlbl : 0 < lbl.toUTF8.size)
    (hne : ∀ s ∈ firstLabels, ∃ (hs : 0 < s.toUTF8.size),
      s.toUTF8[s.toUTF8.size - 1]'(by omega) ≠ lbl.toUTF8[lbl.toUTF8.size - 1]'(by omega)) :
    isFirstRatchetQuery firstLabels (pref ++ encodeFramedHeaderBytes transcriptTagRatchet lbl) = false := by
  by_contra htrue
  have htrue' := Bool.eq_true_of_not_eq_false htrue
  simp only [isFirstRatchetQuery, Bool.and_eq_true, Bool.not_eq_true', List.any_eq_true,
    decide_eq_true_eq, beq_iff_eq] at htrue'
  rcases htrue'.2 with ⟨s, hs_mem, hle, hsuf⟩
  obtain ⟨hs_pos, hne_byte⟩ := hne s hs_mem
  have hs_sz : 1 ≤ (encodeFramedHeaderBytes transcriptTagRatchet s).size := by
    rw [encodeFramedHeaderBytes_size]; omega
  have hlbl_sz : 1 ≤ (encodeFramedHeaderBytes transcriptTagRatchet lbl).size := by
    rw [encodeFramedHeaderBytes_size]; omega
  have hbyte := suffix_lastByte_eq_of_extract pref
    (encodeFramedHeaderBytes transcriptTagRatchet s)
    (encodeFramedHeaderBytes transcriptTagRatchet lbl) hs_sz hlbl_sz hle hsuf
  rw [encodeFramedHeaderBytes_last transcriptTagRatchet s hs_pos,
    encodeFramedHeaderBytes_last transcriptTagRatchet lbl hlbl] at hbyte
  exact hne_byte hbyte

structure ROTrackState where
  cache : Sha256ROSpec.QueryCache := ∅
  births : ByteArray → Option Nat := fun _ => none
  realized : Array Digest32 := #[]
  forbHit : Bool := false
  forbidden : Finset Digest32 := ∅
  reachable : Finset Digest32 := ∅
  seenExpand : Finset ByteArray := ∅
  active : Finset (Digest32 × Nat) := ∅
  counts : (Digest32 × Nat) → Nat := fun _ => 0
  killed : Finset (Digest32 × Nat) := ∅

def roTrackStep (B : Nat) (modLimbs : Limbs4) (firstLabels : List String)
    (q : ByteArray) (d : Digest32) (st : ROTrackState) : ROTrackState :=
  let forbHit' := st.forbHit || (d ∈ st.forbidden)
  let isReach := !isExpandQuery q &&
    (isFirstRatchetQuery firstLabels q ||
      match ratchetSeedOf q with
      | some s => s ∈ st.reachable
      | none => false)
  let forbidden' := if isReach then insert d st.forbidden else
    match expandSeedOf q with
    | some (s, _) => insert s st.forbidden
    | none => match ratchetSeedOf q with
      | some s => insert s st.forbidden
      | none => insert d st.forbidden
  let reachable' := if isReach then insert d st.reachable else st.reachable
  let hitMiss := !digestAccepted modLimbs true d
  let (seenExpand', active', counts', killed') :=
    match expandSeedOf q with
    | some (s, ctr) =>
        let key := (s, ctr.toNat / B)
        let seen' := insert q st.seenExpand
        let counts1 := Function.update st.counts key (st.counts key + 1)
        if hitMiss then (seen', insert key st.active, counts1, st.killed)
        else (seen', st.active, counts1, insert key st.killed)
    | none => (st.seenExpand, st.active, st.counts, st.killed)
  { cache := st.cache.cacheQuery q d
    births := Function.update st.births q (some st.realized.size)
    realized := st.realized.push d
    forbHit := forbHit'
    forbidden := forbidden'
    reachable := reachable'
    seenExpand := seenExpand'
    active := active'
    counts := counts'
    killed := killed' }

lemma roTrackStep_cache (B : Nat) (modLimbs : Limbs4) (firstLabels : List String)
    (q : ByteArray) (d : Digest32) (st : ROTrackState) :
    (roTrackStep B modLimbs firstLabels q d st).cache = st.cache.cacheQuery q d := rfl

lemma roTrackStep_births (B : Nat) (modLimbs : Limbs4) (firstLabels : List String)
    (q : ByteArray) (d : Digest32) (st : ROTrackState) :
    (roTrackStep B modLimbs firstLabels q d st).births =
      Function.update st.births q (some st.realized.size) := rfl

lemma roTrackStep_realized (B : Nat) (modLimbs : Limbs4) (firstLabels : List String)
    (q : ByteArray) (d : Digest32) (st : ROTrackState) :
    (roTrackStep B modLimbs firstLabels q d st).realized = st.realized.push d := rfl

lemma roTrackStep_forbHit (B : Nat) (modLimbs : Limbs4) (firstLabels : List String)
    (q : ByteArray) (d : Digest32) (st : ROTrackState) :
    (roTrackStep B modLimbs firstLabels q d st).forbHit = (st.forbHit || (d ∈ st.forbidden)) := rfl

lemma roTrackStep_forbidden (B : Nat) (modLimbs : Limbs4) (firstLabels : List String)
    (q : ByteArray) (d : Digest32) (st : ROTrackState) :
    (roTrackStep B modLimbs firstLabels q d st).forbidden =
      if !isExpandQuery q && (isFirstRatchetQuery firstLabels q ||
          match ratchetSeedOf q with | some s => s ∈ st.reachable | none => false)
      then insert d st.forbidden
      else match expandSeedOf q with
        | some (s, _) => insert s st.forbidden
        | none => match ratchetSeedOf q with
          | some s => insert s st.forbidden
          | none => insert d st.forbidden := rfl

lemma roTrackStep_reachable (B : Nat) (modLimbs : Limbs4) (firstLabels : List String)
    (q : ByteArray) (d : Digest32) (st : ROTrackState) :
    (roTrackStep B modLimbs firstLabels q d st).reachable =
      if !isExpandQuery q && (isFirstRatchetQuery firstLabels q ||
          match ratchetSeedOf q with | some s => s ∈ st.reachable | none => false)
      then insert d st.reachable
      else st.reachable := rfl

lemma roTrackStep_seenExpand_none (B : Nat) (modLimbs : Limbs4) (firstLabels : List String)
    (q : ByteArray) (d : Digest32) (st : ROTrackState) (h : expandSeedOf q = none) :
    (roTrackStep B modLimbs firstLabels q d st).seenExpand = st.seenExpand := by
  dsimp [roTrackStep]; simp [h]

lemma roTrackStep_active_none (B : Nat) (modLimbs : Limbs4) (firstLabels : List String)
    (q : ByteArray) (d : Digest32) (st : ROTrackState) (h : expandSeedOf q = none) :
    (roTrackStep B modLimbs firstLabels q d st).active = st.active := by
  dsimp [roTrackStep]; simp [h]

lemma roTrackStep_counts_none (B : Nat) (modLimbs : Limbs4) (firstLabels : List String)
    (q : ByteArray) (d : Digest32) (st : ROTrackState) (h : expandSeedOf q = none) :
    (roTrackStep B modLimbs firstLabels q d st).counts = st.counts := by
  dsimp [roTrackStep]; simp [h]

lemma roTrackStep_killed_none (B : Nat) (modLimbs : Limbs4) (firstLabels : List String)
    (q : ByteArray) (d : Digest32) (st : ROTrackState) (h : expandSeedOf q = none) :
    (roTrackStep B modLimbs firstLabels q d st).killed = st.killed := by
  dsimp [roTrackStep]; simp [h]

lemma roTrackStep_seenExpand_some (B : Nat) (modLimbs : Limbs4) (firstLabels : List String)
    (q : ByteArray) (d : Digest32) (st : ROTrackState) {s : Digest32} {ctr : UInt64}
    (h : expandSeedOf q = some (s, ctr)) :
    (roTrackStep B modLimbs firstLabels q d st).seenExpand = insert q st.seenExpand := by
  dsimp [roTrackStep]; simp only [h]; split_ifs <;> rfl

lemma roTrackStep_counts_some (B : Nat) (modLimbs : Limbs4) (firstLabels : List String)
    (q : ByteArray) (d : Digest32) (st : ROTrackState) {s : Digest32} {ctr : UInt64}
    (h : expandSeedOf q = some (s, ctr)) :
    (roTrackStep B modLimbs firstLabels q d st).counts =
      Function.update st.counts (s, ctr.toNat / B) (st.counts (s, ctr.toNat / B) + 1) := by
  dsimp [roTrackStep]; simp only [h]; split_ifs <;> rfl

lemma roTrackStep_active_some (B : Nat) (modLimbs : Limbs4) (firstLabels : List String)
    (q : ByteArray) (d : Digest32) (st : ROTrackState) {s : Digest32} {ctr : UInt64}
    (h : expandSeedOf q = some (s, ctr)) :
    (roTrackStep B modLimbs firstLabels q d st).active =
      if digestAccepted modLimbs true d then st.active else insert (s, ctr.toNat / B) st.active := by
  dsimp [roTrackStep]; simp only [h]
  cases digestAccepted modLimbs true d <;> rfl

lemma roTrackStep_killed_some (B : Nat) (modLimbs : Limbs4) (firstLabels : List String)
    (q : ByteArray) (d : Digest32) (st : ROTrackState) {s : Digest32} {ctr : UInt64}
    (h : expandSeedOf q = some (s, ctr)) :
    (roTrackStep B modLimbs firstLabels q d st).killed =
      if digestAccepted modLimbs true d then insert (s, ctr.toNat / B) st.killed else st.killed := by
  dsimp [roTrackStep]; simp only [h]
  cases digestAccepted modLimbs true d <;> rfl

def detTrackedEval (B : Nat) (modLimbs : Limbs4) (firstLabels : List String)
    (tape : List Digest32) : ∀ {α : Type}, OracleComp Sha256ROSpec α → ROTrackState → α × ROTrackState
  | _, oa, st =>
      OracleComp.construct
        (fun x st => (x, st))
        (fun q _ ih st =>
          match st.cache q with
          | some v => ih v st
          | none =>
              let d := tape.getD st.realized.size default
              ih d (roTrackStep B modLimbs firstLabels q d st))
        oa st

lemma detTrackedEval_pure (B : Nat) (modLimbs : Limbs4) (firstLabels : List String)
    (tape : List Digest32) {α : Type} (x : α) (st : ROTrackState) :
    detTrackedEval B modLimbs firstLabels tape (pure x) st = (x, st) := rfl

lemma detTrackedEval_query_bind (B : Nat) (modLimbs : Limbs4) (firstLabels : List String)
    (tape : List Digest32) {α : Type} (q : ByteArray) (k : Digest32 → OracleComp Sha256ROSpec α)
    (st : ROTrackState) :
    detTrackedEval B modLimbs firstLabels tape (liftM (Sha256ROSpec.query q) >>= k) st =
      match st.cache q with
      | some v => detTrackedEval B modLimbs firstLabels tape (k v) st
      | none =>
          let d := tape.getD st.realized.size default
          detTrackedEval B modLimbs firstLabels tape (k d)
            (roTrackStep B modLimbs firstLabels q d st) := rfl

lemma detTrackedEval_bind (B : Nat) (modLimbs : Limbs4) (firstLabels : List String)
    (tape : List Digest32) {α β : Type} (oa : OracleComp Sha256ROSpec α)
    (k : α → OracleComp Sha256ROSpec β) (st : ROTrackState) :
    detTrackedEval B modLimbs firstLabels tape (oa >>= k) st =
      let res := detTrackedEval B modLimbs firstLabels tape oa st
      detTrackedEval B modLimbs firstLabels tape (k res.1) res.2 := by
  induction oa using OracleComp.inductionOn generalizing st with
  | pure x =>
      simp only [pure_bind, detTrackedEval_pure]
  | query_bind q k0 ih =>
      rw [bind_assoc, detTrackedEval_query_bind, detTrackedEval_query_bind]
      cases hq : st.cache q with
      | some v => exact ih v st
      | none => exact ih _ _

lemma detTrackedEval_detEval (B : Nat) (modLimbs : Limbs4) (firstLabels : List String)
    (tape : List Digest32) {α : Type} (oa : OracleComp Sha256ROSpec α) (st : ROTrackState) :
    let res := detTrackedEval B modLimbs firstLabels tape oa st
    (res.1, res.2.cache, res.2.births, res.2.realized) =
      detEval (fun _ d => d) default tape oa st.cache st.births st.realized := by
  induction oa using OracleComp.inductionOn generalizing st with
  | pure x => rfl
  | query_bind q k ih =>
      rw [detTrackedEval_query_bind, detEval_query_bind]
      cases hq : st.cache q with
      | some v =>
          dsimp only
          exact ih v st
      | none =>
          dsimp only
          exact ih _ (roTrackStep B modLimbs firstLabels q (tape.getD st.realized.size default) st)

lemma detTrackedEval_append_extra (B : Nat) (modLimbs : Limbs4) (firstLabels : List String)
    {α : Type} (oa : OracleComp Sha256ROSpec α) :
    ∀ (rem : Nat), OracleComp.IsTotalQueryBound oa rem →
    ∀ (pref extra : List Digest32) (st : ROTrackState),
      st.realized.size + rem ≤ pref.length →
      detTrackedEval B modLimbs firstLabels (pref ++ extra) oa st =
        detTrackedEval B modLimbs firstLabels pref oa st := by
  induction oa using OracleComp.inductionOn with
  | pure x =>
      intro rem _ pref extra st _
      simp only [detTrackedEval_pure]
  | query_bind q k ih =>
      intro rem hrem pref extra st hlen
      rw [isTotalQueryBound_query_bind_iff] at hrem
      have hpos : 0 < rem := hrem.1
      rw [detTrackedEval_query_bind, detTrackedEval_query_bind]
      cases hq : st.cache q with
      | some v =>
          exact ih v (rem - 1) (hrem.2 v) pref extra st (by omega)
      | none =>
          have hlt : st.realized.size < pref.length := by omega
          have hget : (pref ++ extra).getD st.realized.size default =
              pref.getD st.realized.size default := by
            rw [List.getD_eq_getElem?_getD, List.getElem?_append_left hlt, List.getD_eq_getElem?_getD]
          rw [hget]
          exact ih _ (rem - 1) (hrem.2 _) pref extra _
            (by rw [roTrackStep_realized, Array.size_push]; omega)

lemma detTrackedEval_realized_le (B : Nat) (modLimbs : Limbs4) (firstLabels : List String)
    (tape : List Digest32) {α : Type} (oa : OracleComp Sha256ROSpec α) :
    ∀ (rem : Nat), OracleComp.IsTotalQueryBound oa rem →
    ∀ (st : ROTrackState),
      (detTrackedEval B modLimbs firstLabels tape oa st).2.realized.size ≤ st.realized.size + rem := by
  induction oa using OracleComp.inductionOn with
  | pure x =>
      intro rem _ st
      rw [detTrackedEval_pure]
      exact Nat.le_add_right _ _
  | query_bind q k ih =>
      intro rem hrem st
      rw [isTotalQueryBound_query_bind_iff] at hrem
      have hpos : 0 < rem := hrem.1
      rw [detTrackedEval_query_bind]
      cases hq : st.cache q with
      | some v =>
          exact (ih v (rem - 1) (hrem.2 v) st).trans (by omega)
      | none =>
          refine (ih _ (rem - 1) (hrem.2 _) _).trans ?_
          rw [roTrackStep_realized, Array.size_push]
          omega

lemma roTrackStep_forbidden_card_le (B : Nat) (modLimbs : Limbs4)
    (firstLabels : List String) (q : ByteArray) (d : Digest32) (st : ROTrackState) :
    (roTrackStep B modLimbs firstLabels q d st).forbidden.card ≤ st.forbidden.card + 1 := by
  rw [roTrackStep_forbidden]
  split_ifs
  · exact Finset.card_insert_le _ _
  · cases expandSeedOf q with
    | some _ => exact Finset.card_insert_le _ _
    | none =>
        cases ratchetSeedOf q with
        | some _ => exact Finset.card_insert_le _ _
        | none => exact Finset.card_insert_le _ _

lemma prEvent_detTrackedEval_forbHit_le (B : Nat) (modLimbs : Limbs4)
    (firstLabels : List String) {α : Type} (oa : OracleComp Sha256ROSpec α) :
    ∀ (rem : Nat), OracleComp.IsTotalQueryBound oa rem →
    ∀ (pref : List Digest32) (st : ROTrackState),
      st.realized.size = pref.length →
      Pr{let suff ← sampleList (Ans := Digest32) rem}[
          (detTrackedEval B modLimbs firstLabels (pref ++ suff) oa st).2.forbHit = true] ≤
        if st.forbHit then 1
        else ((st.forbidden.card * rem + rem * (rem - 1) / 2 : Nat) : ℝ≥0∞) /
          (2 ^ 256 : ℝ≥0∞) := by
  let : MeasurableSpace Digest32 := ⊤
  let : MeasurableSpace (List Digest32) := ⊤
  induction oa using OracleComp.inductionOn with
  | pure x =>
      intro rem _ pref st _
      simp only [detTrackedEval_pure, prEvent_eq_evalDist_of_discrete]
      split_ifs with h
      · simp [h]
      · simp [h]
  | query_bind q k ih =>
      intro rem hrem pref st hlen
      rw [isTotalQueryBound_query_bind_iff] at hrem
      have hpos : 0 < rem := hrem.1
      obtain ⟨rem', rfl⟩ : ∃ rem', rem = rem' + 1 := ⟨rem - 1, by omega⟩
      have hsmp : (sampleList (Ans := Digest32) (rem' + 1)) =
          (do let d ← $ᵗ Digest32; let suff ← sampleList rem'; pure (d :: suff)) := rfl
      cases hq : st.cache.toFn q with
      | some v =>
          have hq' : st.cache q = some v := hq
          have hset_eq : ∀ (mx : ProbComp (List Digest32)) (f : List Digest32 → Bool),
              𝒟[mx] {x | f x = true} =
                ∫⁻ x, (if f x = true then (1 : ℝ≥0∞) else 0) ∂𝒟[mx] := by
            intro mx f
            have hind : (fun x => if f x = true then (1 : ℝ≥0∞) else 0) =
                Set.indicator {x | f x = true} (fun _ => (1 : ℝ≥0∞)) := by
              ext x; by_cases hx : f x = true <;> simp [hx]
            rw [hind, MeasureTheory.lintegral_indicator_const MeasurableSet.of_discrete, one_mul]
          have hcongr :
              Pr{let suff ← sampleList (Ans := Digest32) (rem' + 1)}[
                (detTrackedEval B modLimbs firstLabels (pref ++ suff)
                  (liftM (Sha256ROSpec.query q) >>= k) st).2.forbHit = true] =
              Pr{let suff ← sampleList (Ans := Digest32) rem'}[
                (detTrackedEval B modLimbs firstLabels (pref ++ suff) (k v) st).2.forbHit = true] := by
            rw [prEvent_eq_evalDist_of_discrete, prEvent_eq_evalDist_of_discrete,
              (evalDistEq_sampleList_add (Ans := Digest32) rem' 1).evalDist_eq,
              hset_eq, hset_eq, lintegral_evalDist_bind_of_discrete _ _ Measurable.of_discrete]
            refine MeasureTheory.lintegral_congr_ae (evalDist.ae_of_forall_mem_support _ _
              MeasurableSet.of_discrete fun s1 hs1 => ?_)
            have hslen := length_of_mem_support_sampleList rem' s1 hs1
            dsimp only
            rw [lintegral_evalDist_bind_of_discrete _ _ Measurable.of_discrete]
            have hrem_v : OracleComp.IsTotalQueryBound (k v) rem' := by simpa using hrem.2 v
            have hfx : ∀ s2 ∈ support (sampleList (Ans := Digest32) 1),
                (∫⁻ s3 : List Digest32,
                  (if (detTrackedEval B modLimbs firstLabels (pref ++ s3)
                      (liftM (Sha256ROSpec.query q) >>= k) st).2.forbHit = true then (1 : ℝ≥0∞) else 0)
                  ∂𝒟[(pure (s1 ++ s2) : ProbComp (List Digest32))]) =
                if (detTrackedEval B modLimbs firstLabels (pref ++ s1) (k v) st).2.forbHit = true
                then 1 else 0 := by
              intro s2 _
              rw [evalDist_pure, MeasureTheory.lintegral_dirac, detTrackedEval_query_bind, hq']
              dsimp only
              simp only [← List.append_assoc,
                detTrackedEval_append_extra B modLimbs firstLabels (k v) rem' hrem_v
                  (pref ++ s1) s2 st (by simp [hlen, hslen])]
            rw [MeasureTheory.lintegral_congr_ae (evalDist.ae_of_forall_mem_support _ _
              MeasurableSet.of_discrete hfx),
              MeasureTheory.lintegral_const, evalDist_apply_univ_eq_one, mul_one]
          rw [hcongr]
          have hrem_v : OracleComp.IsTotalQueryBound (k v) rem' := by simpa using hrem.2 v
          refine (ih v rem' hrem_v pref st hlen).trans ?_
          split_ifs with hf
          · exact le_rfl
          · gcongr <;> omega
      | none =>
          have hq' : st.cache q = none := hq
          have hstep_rw : ∀ d (suff : List Digest32),
              (detTrackedEval B modLimbs firstLabels (pref ++ d :: suff)
                (liftM (Sha256ROSpec.query q) >>= k) st).2.forbHit =
              (detTrackedEval B modLimbs firstLabels ((pref ++ [d]) ++ suff) (k d)
                (roTrackStep B modLimbs firstLabels q d st)).2.forbHit := by
            intro d suff
            rw [detTrackedEval_query_bind, hq']
            dsimp only
            have hget : (pref ++ d :: suff).getD st.realized.size default = d := by
              rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by omega), hlen,
                Nat.sub_self, List.getElem?_cons_zero]
              rfl
            rw [hget, List.append_assoc, List.singleton_append]
          by_cases hf : st.forbHit = true
          · simp only [hf, ↓reduceIte]
            exact prEvent_le_one _
          · simp only [hf, Bool.false_eq_true, ↓reduceIte]
            rw [hsmp, prEvent_bind_eq_lintegral_of_discrete]
            have hbd_d : ∀ d : Digest32,
                Pr{let x ← (do let suff ← sampleList (Ans := Digest32) rem'; pure (d :: suff))}[
                  (detTrackedEval B modLimbs firstLabels (pref ++ x)
                    (liftM (Sha256ROSpec.query q) >>= k) st).2.forbHit = true] ≤
                  (if d ∈ st.forbidden then 1
                   else (((st.forbidden.card + 1) * rem' + rem' * (rem' - 1) / 2 : Nat) :
                     ℝ≥0∞) / (2 ^ 256 : ℝ≥0∞)) := by
              intro d
              have hmap_eq : (do let suff ← sampleList (Ans := Digest32) rem'; pure (d :: suff)) =
                  (fun suff => d :: suff) <$> sampleList (Ans := Digest32) rem' := by
                rw [map_eq_bind_pure_comp]; rfl
              rw [hmap_eq, prEvent_map]
              simp_rw [hstep_rw d]
              have hrem_d : OracleComp.IsTotalQueryBound (k d) rem' := by simpa using hrem.2 d
              have hih := ih d rem' hrem_d (pref ++ [d])
                (roTrackStep B modLimbs firstLabels q d st)
                (by rw [roTrackStep_realized, Array.size_push, List.length_append, List.length_singleton, hlen])
              refine hih.trans ?_
              have hfh : (roTrackStep B modLimbs firstLabels q d st).forbHit =
                  decide (d ∈ st.forbidden) := by
                rw [roTrackStep_forbHit, Bool.eq_false_iff.mpr hf, Bool.false_or]
              rw [hfh]
              by_cases hd : d ∈ st.forbidden
              · simp [hd]
              · simp only [hd, decide_false, Bool.false_eq_true, ↓reduceIte]
                have hcard := roTrackStep_forbidden_card_le B modLimbs firstLabels q d st
                gcongr
            refine (MeasureTheory.lintegral_mono hbd_d).trans ?_
            rw [MeasureTheory.lintegral_fintype]
            simp_rw [SampleableType.evalDist_uniformSample,
              ProbabilityTheory.uniformOn_univ_apply_singleton,
              digest32_card, Nat.cast_pow, Nat.cast_ofNat]
            have hadd :
                (∑ d : Digest32, (if d ∈ st.forbidden then (1 : ℝ≥0∞)
                   else (((st.forbidden.card + 1) * rem' + rem' * (rem' - 1) / 2 : Nat) :
                     ℝ≥0∞) / (2 ^ 256 : ℝ≥0∞)) * (2 ^ 256 : ℝ≥0∞)⁻¹) ≤
                ((st.forbidden.card : ℝ≥0∞) / (2 ^ 256 : ℝ≥0∞)) +
                  (((st.forbidden.card + 1) * rem' + rem' * (rem' - 1) / 2 : Nat) :
                    ℝ≥0∞) / (2 ^ 256 : ℝ≥0∞) := by
              have hle_sum :
                  (∑ d : Digest32, (if d ∈ st.forbidden then (1 : ℝ≥0∞)
                     else (((st.forbidden.card + 1) * rem' + rem' * (rem' - 1) / 2 : Nat) :
                       ℝ≥0∞) / (2 ^ 256 : ℝ≥0∞)) * (2 ^ 256 : ℝ≥0∞)⁻¹) ≤
                    (∑ d : Digest32, (if d ∈ st.forbidden then (1 : ℝ≥0∞) else 0) *
                      (2 ^ 256 : ℝ≥0∞)⁻¹) +
                    (∑ _d : Digest32,
                      ((((st.forbidden.card + 1) * rem' + rem' * (rem' - 1) / 2 : Nat) :
                        ℝ≥0∞) / (2 ^ 256 : ℝ≥0∞)) * (2 ^ 256 : ℝ≥0∞)⁻¹) := by
                rw [← Finset.sum_add_distrib]
                refine Finset.sum_le_sum fun d _ => ?_
                by_cases hd : d ∈ st.forbidden
                · simp [hd]
                · simp [hd]
              refine hle_sum.trans ?_
              have h1 :
                  (∑ d : Digest32, (if d ∈ st.forbidden then (1 : ℝ≥0∞) else 0) *
                    (2 ^ 256 : ℝ≥0∞)⁻¹) =
                    (st.forbidden.card : ℝ≥0∞) / (2 ^ 256 : ℝ≥0∞) := by
                rw [← Finset.sum_mul, ← Finset.sum_filter]
                have hfilt : Finset.univ.filter (fun d : Digest32 => d ∈ st.forbidden) =
                    st.forbidden := by
                  ext d; simp
                rw [Finset.sum_const, nsmul_eq_mul, mul_one, hfilt, div_eq_mul_inv]
              have h2 :
                  (∑ _d : Digest32,
                    ((((st.forbidden.card + 1) * rem' + rem' * (rem' - 1) / 2 : Nat) :
                      ℝ≥0∞) / (2 ^ 256 : ℝ≥0∞)) * (2 ^ 256 : ℝ≥0∞)⁻¹) =
                    (((st.forbidden.card + 1) * rem' + rem' * (rem' - 1) / 2 : Nat) :
                      ℝ≥0∞) / (2 ^ 256 : ℝ≥0∞) := by
                rw [Finset.sum_const, Finset.card_univ, digest32_card, nsmul_eq_mul]
                have hne0 : (2 ^ 256 : ℝ≥0∞) ≠ 0 := by positivity
                have hnet : (2 ^ 256 : ℝ≥0∞) ≠ ⊤ := by finiteness
                have hc256 : ((2 ^ 256 : Nat) : ℝ≥0∞) = (2 ^ 256 : ℝ≥0∞) := by
                  rw [Nat.cast_pow, Nat.cast_ofNat]
                rw [hc256, div_eq_mul_inv]
                calc
                  (2 ^ 256 : ℝ≥0∞) *
                      ((((st.forbidden.card + 1) * rem' + rem' * (rem' - 1) / 2 : Nat) : ℝ≥0∞) *
                        (2 ^ 256 : ℝ≥0∞)⁻¹ * (2 ^ 256 : ℝ≥0∞)⁻¹)
                    = ((((st.forbidden.card + 1) * rem' + rem' * (rem' - 1) / 2 : Nat) : ℝ≥0∞) *
                        (2 ^ 256 : ℝ≥0∞)⁻¹) * ((2 ^ 256 : ℝ≥0∞) * (2 ^ 256 : ℝ≥0∞)⁻¹) := by ring
                  _ = _ := by rw [ENNReal.mul_inv_cancel hne0 hnet, mul_one]
              rw [h1, h2]
            refine hadd.trans_eq ?_
            have hnat : st.forbidden.card + ((st.forbidden.card + 1) * rem' + rem' * (rem' - 1) / 2) =
                st.forbidden.card * (rem' + 1) + (rem' + 1) * rem' / 2 := by
              cases rem' with
              | zero => simp
              | succ m =>
                  have hdiv : m + 1 + (m + 1) * m / 2 = (m + 2) * (m + 1) / 2 := by
                    have hmul : (m + 2) * (m + 1) = (m + 1) * m + 2 * (m + 1) := by ring
                    rw [hmul, Nat.add_mul_div_left _ _ (by omega), add_comm]
                  have hst : st.forbidden.card + ((st.forbidden.card + 1) * (m + 1) + (m + 1) * m / 2) =
                      st.forbidden.card * (m + 1 + 1) + (m + 2) * (m + 1) / 2 := by
                    rw [← hdiv]; ring
                  simpa using hst
            rw [← ENNReal.add_div, ← Nat.cast_add, hnat]
            simp

lemma prEvent_detTrackedEval_forbHit_empty_le (B : Nat) (modLimbs : Limbs4)
    (firstLabels : List String) {α : Type} (oa : OracleComp Sha256ROSpec α) (rem : Nat)
    (hrem : OracleComp.IsTotalQueryBound oa rem) :
    Pr{let suff ← sampleList (Ans := Digest32) rem}[
        (detTrackedEval B modLimbs firstLabels suff oa {}).2.forbHit = true] ≤
      sha256BirthdayBound rem := by
  have h := prEvent_detTrackedEval_forbHit_le B modLimbs firstLabels oa rem hrem [] {} rfl
  simp only [List.nil_append, Finset.card_empty, Nat.zero_mul, Nat.zero_add,
    Bool.false_eq_true, ↓reduceIte] at h
  refine h.trans ?_
  dsimp only [sha256BirthdayBound]
  have hnum : (rem * (rem - 1) / 2) * 2 ≤ (rem + 2) * (rem + 1) := by
    have h1 := Nat.div_mul_le_self (rem * (rem - 1)) 2
    have h2 : rem * (rem - 1) ≤ (rem + 2) * (rem + 1) :=
      Nat.mul_le_mul (by omega) (by omega)
    omega
  calc
    ((rem * (rem - 1) / 2 : Nat) : ℝ≥0∞) / (2 ^ 256 : ℝ≥0∞)
      = (((rem * (rem - 1) / 2 : Nat) : ℝ≥0∞) * 2) / ((2 ^ 256 : ℝ≥0∞) * 2) := by
          rw [ENNReal.mul_div_mul_right _ _ (by norm_num) (by norm_num)]
    _ ≤ (((rem + 2) * (rem + 1) : Nat) : ℝ≥0∞) / (2 * (2 ^ 256 : ℝ≥0∞)) := by
          rw [mul_comm (2 ^ 256 : ℝ≥0∞) 2]
          gcongr
          exact_mod_cast hnum

noncomputable def wBlock (B : Nat) (st : ROTrackState) : ℝ≥0∞ :=
  ∑ k ∈ st.active \ st.killed, (1 / 2 : ℝ≥0∞) ^ (B - st.counts k)

def expandKeyPred (B : Nat) (k : Digest32 × Nat) (q : ByteArray) : Bool :=
  match expandSeedOf q with
  | some (s, ctr) => (s, ctr.toNat / B) == k
  | none => false

structure WellFormedWBlock (B : Nat) (modLimbs : Limbs4) (st : ROTrackState) : Prop where
  zero_of_not_ak : ∀ k, k ∉ st.active → k ∉ st.killed → st.counts k = 0
  seen_iff : ∀ q, q ∈ st.seenExpand ↔ st.cache q ≠ none ∧ isExpandQuery q = true
  counts_eq : ∀ k, st.counts k = (st.seenExpand.filter (fun q => expandKeyPred B k q)).card
  active_iff : ∀ k, k ∈ st.active ↔
    ∃ q ∈ st.seenExpand, ∃ d, st.cache q = some d ∧
      expandKeyPred B k q = true ∧ digestAccepted modLimbs true d = false
  killed_iff : ∀ k, k ∈ st.killed ↔
    ∃ q ∈ st.seenExpand, ∃ d, st.cache q = some d ∧
      expandKeyPred B k q = true ∧ digestAccepted modLimbs true d = true

lemma wellFormedWBlock_empty (B : Nat) (modLimbs : Limbs4) :
    WellFormedWBlock B modLimbs {} where
  zero_of_not_ak _ _ _ := rfl
  seen_iff q := by simp
  counts_eq k := by simp
  active_iff k := by simp
  killed_iff k := by simp

lemma wellFormedWBlock_step (B : Nat) (modLimbs : Limbs4) (firstLabels : List String)
    (q : ByteArray) (d : Digest32) (st : ROTrackState) (hq : st.cache q = none)
    (hwf : WellFormedWBlock B modLimbs st) :
    WellFormedWBlock B modLimbs (roTrackStep B modLimbs firstLabels q d st) := by
  let st' := roTrackStep B modLimbs firstLabels q d st
  have hseen_not : q ∉ st.seenExpand := fun hm => ((hwf.seen_iff q).mp hm).1 hq
  have hcache_eq : ∀ q', st'.cache q' = if q' = q then some d else st.cache q' := fun q' => by
    rw [show st'.cache = st.cache.cacheQuery q d from roTrackStep_cache B modLimbs firstLabels q d st]
    dsimp [OracleSpec.QueryCache.cacheQuery]
    by_cases hqq : q' = q
    · subst hqq; simp
    · simp [Function.update, hqq]
  cases hexp : expandSeedOf q with
  | none =>
      have hne_exp : isExpandQuery q = false := by simp [isExpandQuery, hexp]
      have hst'_seen : st'.seenExpand = st.seenExpand :=
        roTrackStep_seenExpand_none B modLimbs firstLabels q d st hexp
      have hst'_act : st'.active = st.active :=
        roTrackStep_active_none B modLimbs firstLabels q d st hexp
      have hst'_kil : st'.killed = st.killed :=
        roTrackStep_killed_none B modLimbs firstLabels q d st hexp
      have hst'_cnt : st'.counts = st.counts :=
        roTrackStep_counts_none B modLimbs firstLabels q d st hexp
      refine ⟨?_, ?_, ?_, ?_, ?_⟩
      · intro k ha hk; rw [hst'_cnt]; exact hwf.zero_of_not_ak k (by rwa [← hst'_act]) (by rwa [← hst'_kil])
      · intro q'
        rw [hst'_seen, hwf.seen_iff, hcache_eq]
        by_cases hqq : q' = q
        · subst hqq; simp [hq, hne_exp]
        · simp [hqq]
      · intro k; rw [hst'_cnt, hst'_seen]; exact hwf.counts_eq k
      · intro k
        rw [hst'_act, hst'_seen, hwf.active_iff]
        constructor
        · rintro ⟨q', hqm, d', hc', hm, hacc⟩
          have hne : q' ≠ q := fun hqq => by subst hqq; exact hseen_not hqm
          exact ⟨q', hqm, d', by rwa [hcache_eq, ite_eq_right hne], hm, hacc⟩
        · rintro ⟨q', hqm, d', hc', hm, hacc⟩
          have hne : q' ≠ q := fun hqq => by subst hqq; exact hseen_not hqm
          exact ⟨q', hqm, d', by rw [hcache_eq, ite_eq_right hne] at hc'; exact hc', hm, hacc⟩
      · intro k
        rw [hst'_kil, hst'_seen, hwf.killed_iff]
        constructor
        · rintro ⟨q', hqm, d', hc', hm, hacc⟩
          have hne : q' ≠ q := fun hqq => by subst hqq; exact hseen_not hqm
          exact ⟨q', hqm, d', by rwa [hcache_eq, ite_eq_right hne], hm, hacc⟩
        · rintro ⟨q', hqm, d', hc', hm, hacc⟩
          have hne : q' ≠ q := fun hqq => by subst hqq; exact hseen_not hqm
          exact ⟨q', hqm, d', by rw [hcache_eq, ite_eq_right hne] at hc'; exact hc', hm, hacc⟩
  | some p =>
      rcases p with ⟨s, ctr⟩
      have his_exp : isExpandQuery q = true := by simp [isExpandQuery, hexp]
      let key := (s, ctr.toNat / B)
      have hst'_seen : st'.seenExpand = insert q st.seenExpand :=
        roTrackStep_seenExpand_some B modLimbs firstLabels q d st hexp
      have hst'_cnt : st'.counts = Function.update st.counts key (st.counts key + 1) :=
        roTrackStep_counts_some B modLimbs firstLabels q d st hexp
      have hst'_act : st'.active =
          if digestAccepted modLimbs true d then st.active else insert key st.active :=
        roTrackStep_active_some B modLimbs firstLabels q d st hexp
      have hst'_kil : st'.killed =
          if digestAccepted modLimbs true d then insert key st.killed else st.killed :=
        roTrackStep_killed_some B modLimbs firstLabels q d st hexp
      refine ⟨?_, ?_, ?_, ?_, ?_⟩
      · intro k ha hk
        have hne : k ≠ key := by
          intro hkk; subst hkk
          rw [hst'_act] at ha
          rw [hst'_kil] at hk
          cases hd : digestAccepted modLimbs true d <;> simp [hd] at ha hk
        rw [hst'_cnt, Function.update_of_ne hne]
        apply hwf.zero_of_not_ak
        · rw [hst'_act] at ha
          cases hd : digestAccepted modLimbs true d
          · simp [hd] at ha; exact ha.2
          · simp [hd] at ha; exact ha
        · rw [hst'_kil] at hk
          cases hd : digestAccepted modLimbs true d
          · simp [hd] at hk; exact hk
          · simp [hd] at hk; exact hk.2
      · intro q'
        rw [hst'_seen, Finset.mem_insert, hwf.seen_iff, hcache_eq]
        by_cases hqq : q' = q
        · subst hqq; simp [hq, his_exp]
        · simp [hqq]
      · intro k
        rw [hst'_seen, hst'_cnt, Finset.filter_insert]
        have hpred : expandKeyPred B k q = (key == k) := by simp [expandKeyPred, hexp, key]
        rw [hpred]
        by_cases hkk : k = key
        · subst hkk
          simp only [beq_self_eq_true, ↓reduceIte, Function.update_self]
          rw [Finset.card_insert_of_notMem (by simp [hseen_not]), hwf.counts_eq key]
        · have hkb : (key == k) = false := beq_false_of_ne (Ne.symm hkk)
          simp only [hkb, Bool.false_eq_true, ↓reduceIte, Function.update_of_ne hkk]
          exact hwf.counts_eq k
      · intro k
        have hact_eq : (k ∈ st'.active) ↔
            (k ∈ st.active ∨ (k = key ∧ digestAccepted modLimbs true d = false)) := by
          rw [hst'_act]
          cases hd : digestAccepted modLimbs true d <;> simp [Finset.mem_insert, or_comm]
        rw [hact_eq, hst'_seen, hwf.active_iff]
        constructor
        · rintro (⟨q', hqm, d', hc', hm, hacc⟩ | ⟨rfl, hacc⟩)
          · have hne : q' ≠ q := fun hqq => hseen_not (hqq ▸ hqm)
            exact ⟨q', Finset.mem_insert_of_mem hqm, d', by rwa [hcache_eq, ite_eq_right hne], hm, hacc⟩
          · exact ⟨q, Finset.mem_insert_self q _, d, by rw [hcache_eq, ite_eq_left rfl],
              by simp [expandKeyPred, hexp, key], hacc⟩
        · rintro ⟨q', hqm, d', hc', hm, hacc⟩
          rcases Finset.mem_insert.mp hqm with rfl | hqm
          · rw [hcache_eq, ite_eq_left rfl, Option.some.injEq] at hc'; subst hc'
            simp only [expandKeyPred, hexp, beq_iff_eq] at hm
            exact Or.inr ⟨hm.symm, hacc⟩
          · have hne : q' ≠ q := fun hqq => hseen_not (hqq ▸ hqm)
            rw [hcache_eq, ite_eq_right hne] at hc'
            exact Or.inl ⟨q', hqm, d', hc', hm, hacc⟩
      · intro k
        have hkil_eq : (k ∈ st'.killed) ↔
            (k ∈ st.killed ∨ (k = key ∧ digestAccepted modLimbs true d = true)) := by
          rw [hst'_kil]
          cases hd : digestAccepted modLimbs true d <;> simp [Finset.mem_insert, or_comm]
        rw [hkil_eq, hst'_seen, hwf.killed_iff]
        constructor
        · rintro (⟨q', hqm, d', hc', hm, hacc⟩ | ⟨rfl, hacc⟩)
          · have hne : q' ≠ q := fun hqq => hseen_not (hqq ▸ hqm)
            exact ⟨q', Finset.mem_insert_of_mem hqm, d', by rwa [hcache_eq, ite_eq_right hne], hm, hacc⟩
          · exact ⟨q, Finset.mem_insert_self q _, d, by rw [hcache_eq, ite_eq_left rfl],
              by simp [expandKeyPred, hexp, key], hacc⟩
        · rintro ⟨q', hqm, d', hc', hm, hacc⟩
          rcases Finset.mem_insert.mp hqm with rfl | hqm
          · rw [hcache_eq, ite_eq_left rfl, Option.some.injEq] at hc'; subst hc'
            simp only [expandKeyPred, hexp, beq_iff_eq] at hm
            exact Or.inr ⟨hm.symm, hacc⟩
          · have hne : q' ≠ q := fun hqq => hseen_not (hqq ▸ hqm)
            rw [hcache_eq, ite_eq_right hne] at hc'
            exact Or.inl ⟨q', hqm, d', hc', hm, hacc⟩

lemma wBlock_step_lintegral_le (B : Nat) (hB : 0 < B)
    (modLimbs : Limbs4) (nMod : Nat)
    (hMod : modLimbs.toNat = nMod) (hBound : nMod < 2 ^ 255) (h254 : 2 ^ 254 < nMod)
    (firstLabels : List String) (q : ByteArray) (st : ROTrackState)
    (hwf : WellFormedWBlock B modLimbs st) :
    let : MeasurableSpace Digest32 := ⊤
    (∫⁻ d : Digest32, wBlock B (roTrackStep B modLimbs firstLabels q d st)
      ∂𝒟[($ᵗ Digest32 : ProbComp Digest32)]) ≤
      wBlock B st +
        match expandSeedOf q with
        | none => 0
        | some (s, ctr) =>
            if (s, ctr.toNat / B) ∈ st.active ∨ (s, ctr.toNat / B) ∈ st.killed then 0
            else (1 / 2 : ℝ≥0∞) ^ B := by
  intro _
  cases hexp : expandSeedOf q with
  | none =>
      have hcon : ∀ d, wBlock B (roTrackStep B modLimbs firstLabels q d st) = wBlock B st := fun d => by
        dsimp only [wBlock]
        rw [roTrackStep_active_none B modLimbs firstLabels q d st hexp,
          roTrackStep_killed_none B modLimbs firstLabels q d st hexp,
          roTrackStep_counts_none B modLimbs firstLabels q d st hexp]
      simp_rw [hcon]
      rw [MeasureTheory.lintegral_const, evalDist_apply_univ_eq_one, mul_one, add_zero]
  | some p =>
      rcases p with ⟨s, ctr⟩
      let k0 := (s, ctr.toNat / B)
      have hdiff : ∀ d, wBlock B (roTrackStep B modLimbs firstLabels q d st) ≤
          ((st.active \ st.killed) \ {k0}).sum
            (fun k => (1 / 2 : ℝ≥0∞) ^ (B - st.counts k)) +
          (if k0 ∈ st.killed then 0
           else if digestAccepted modLimbs true d = false then
             (1 / 2 : ℝ≥0∞) ^ (B - (st.counts k0 + 1))
           else 0) := by
        intro d
        let st' := roTrackStep B modLimbs firstLabels q d st
        have hst'_act : st'.active =
            if digestAccepted modLimbs true d then st.active else insert k0 st.active :=
          roTrackStep_active_some B modLimbs firstLabels q d st hexp
        have hst'_kil : st'.killed =
            if digestAccepted modLimbs true d then insert k0 st.killed else st.killed :=
          roTrackStep_killed_some B modLimbs firstLabels q d st hexp
        have hst'_cnt : st'.counts = Function.update st.counts k0 (st.counts k0 + 1) :=
          roTrackStep_counts_some B modLimbs firstLabels q d st hexp
        have hother : ∀ k ∈ (st'.active \ st'.killed) \ {k0},
            (1 / 2 : ℝ≥0∞) ^ (B - st'.counts k) = (1 / 2 : ℝ≥0∞) ^ (B - st.counts k) := by
          intro k hk
          have hne : k ≠ k0 := (Finset.mem_singleton.not.mp (Finset.mem_sdiff.mp hk).2)
          rw [hst'_cnt, Function.update_of_ne hne]
        have hsub : (st'.active \ st'.killed) \ {k0} ⊆ (st.active \ st.killed) \ {k0} := by
          intro k hk
          rcases Finset.mem_sdiff.mp hk with ⟨hk1, hk2⟩
          rcases Finset.mem_sdiff.mp hk1 with ⟨ha', hkil'⟩
          have hne : k ≠ k0 := by simpa using hk2
          refine Finset.mem_sdiff.mpr ⟨Finset.mem_sdiff.mpr ⟨?_, ?_⟩, hk2⟩
          · rw [hst'_act] at ha'
            cases hd : digestAccepted modLimbs true d
            · simp only [hd, Bool.false_eq_true, ↓reduceIte, Finset.mem_insert] at ha'
              exact ha'.resolve_left hne
            · simp only [hd, ↓reduceIte] at ha'; exact ha'
          · intro hkil
            apply hkil'
            rw [hst'_kil]
            cases hd : digestAccepted modLimbs true d
            · simp only [Bool.false_eq_true, ↓reduceIte]; exact hkil
            · simp only [↓reduceIte, Finset.mem_insert]; exact Or.inr hkil
        have hsplit : wBlock B st' =
            ((st'.active \ st'.killed) \ {k0}).sum (fun k => (1 / 2 : ℝ≥0∞) ^ (B - st'.counts k)) +
            (if k0 ∈ st'.active \ st'.killed then (1 / 2 : ℝ≥0∞) ^ (B - st'.counts k0) else 0) := by
          dsimp [wBlock]
          by_cases hk0 : k0 ∈ st'.active \ st'.killed
          · have her : (st'.active \ st'.killed).erase k0 = (st'.active \ st'.killed) \ {k0} :=
              Finset.erase_eq _ _
            rw [ite_eq_left hk0, ← her, Finset.sum_erase_add _ _ hk0]
          · have her : (st'.active \ st'.killed) \ {k0} = st'.active \ st'.killed := by
              rw [← Finset.erase_eq, Finset.erase_eq_self.mpr hk0]
            rw [ite_eq_right hk0, add_zero, her]
        have hpart1 : ((st'.active \ st'.killed) \ {k0}).sum
            (fun k => (1 / 2 : ℝ≥0∞) ^ (B - st'.counts k)) ≤
            ((st.active \ st.killed) \ {k0}).sum (fun k => (1 / 2 : ℝ≥0∞) ^ (B - st.counts k)) := by
          rw [Finset.sum_congr rfl hother]
          exact Finset.sum_le_sum_of_subset hsub
        have hpart2 :
            (if k0 ∈ st'.active \ st'.killed then (1 / 2 : ℝ≥0∞) ^ (B - st'.counts k0) else 0) ≤
              if k0 ∈ st.killed then 0
              else if digestAccepted modLimbs true d = false then
                (1 / 2 : ℝ≥0∞) ^ (B - (st.counts k0 + 1))
              else 0 := by
          have hcnt0 : st'.counts k0 = st.counts k0 + 1 := by
            rw [hst'_cnt, Function.update_self]
          by_cases hkil : k0 ∈ st.killed
          · have hkil' : k0 ∈ st'.killed := by
              rw [hst'_kil]; cases hd : digestAccepted modLimbs true d <;> simp [hkil]
            have hnot : k0 ∉ st'.active \ st'.killed := fun h => (Finset.mem_sdiff.mp h).2 hkil'
            simp [hkil, hnot]
          · simp only [hkil, ↓reduceIte]
            cases hacc : digestAccepted modLimbs true d
            · have hact' : k0 ∈ st'.active \ st'.killed := by
                refine Finset.mem_sdiff.mpr ⟨?_, ?_⟩
                · rw [hst'_act, hacc]; exact Finset.mem_insert_self _ _
                · rw [hst'_kil, hacc]; exact hkil
              simp [hact', hcnt0]
            · have hkil' : k0 ∈ st'.killed := by
                rw [hst'_kil, hacc]; exact Finset.mem_insert_self _ _
              have hnot : k0 ∉ st'.active \ st'.killed := fun h => (Finset.mem_sdiff.mp h).2 hkil'
              simp [hnot]
        rw [hsplit]
        exact add_le_add hpart1 hpart2
      refine (MeasureTheory.lintegral_mono hdiff).trans ?_
      rw [MeasureTheory.lintegral_add_left Measurable.of_discrete,
        MeasureTheory.lintegral_const, evalDist_apply_univ_eq_one, mul_one]
      have hp : Pr{let d ← ($ᵗ Digest32 : ProbComp Digest32)}[
          digestAccepted modLimbs true d = false] ≤ (1 / 2 : ℝ≥0∞) :=
        prEvent_digestAccepted_false_le_half modLimbs nMod hMod (by omega) hBound true
      have hterm :
          (∫⁻ d : Digest32, (if k0 ∈ st.killed then (0 : ℝ≥0∞)
             else if digestAccepted modLimbs true d = false then
               (1 / 2 : ℝ≥0∞) ^ (B - (st.counts k0 + 1))
             else 0) ∂𝒟[($ᵗ Digest32 : ProbComp Digest32)]) ≤
            (if k0 ∈ st.killed then 0
             else (1 / 2 : ℝ≥0∞) * (1 / 2 : ℝ≥0∞) ^ (B - (st.counts k0 + 1))) := by
        by_cases hkil : k0 ∈ st.killed
        · simp [hkil]
        · simp only [hkil, ↓reduceIte]
          have hfn : ∀ d : Digest32,
              (if digestAccepted modLimbs true d = false then
                 (1 / 2 : ℝ≥0∞) ^ (B - (st.counts k0 + 1)) else 0) =
                ((1 / 2 : ℝ≥0∞) ^ (B - (st.counts k0 + 1))) *
                  (Set.indicator {d | digestAccepted modLimbs true d = false} (fun _ => (1 : ℝ≥0∞)) d) := by
            intro d
            by_cases hd : digestAccepted modLimbs true d = false <;> simp [hd]
          simp_rw [hfn]
          rw [MeasureTheory.lintegral_const_mul _ Measurable.of_discrete,
            MeasureTheory.lintegral_indicator MeasurableSet.of_discrete, MeasureTheory.lintegral_one,
            MeasureTheory.Measure.restrict_apply_univ]
          have hmeas : 𝒟[($ᵗ Digest32 : ProbComp Digest32)] {d | digestAccepted modLimbs true d = false} =
              Pr{let d ← ($ᵗ Digest32 : ProbComp Digest32)}[
                digestAccepted modLimbs true d = false] := by
            rw [prEvent_eq_evalDist_of_discrete]
          rw [hmeas, mul_comm]
          exact mul_le_mul_of_nonneg_right hp zero_le
      have hwb_split :
          ((st.active \ st.killed) \ {k0}).sum (fun k => (1 / 2 : ℝ≥0∞) ^ (B - st.counts k)) +
          (if k0 ∈ st.active \ st.killed then (1 / 2 : ℝ≥0∞) ^ (B - st.counts k0) else 0) = wBlock B st := by
        dsimp [wBlock]
        by_cases hk0 : k0 ∈ st.active \ st.killed
        · have her : (st.active \ st.killed).erase k0 = (st.active \ st.killed) \ {k0} :=
            Finset.erase_eq _ _
          rw [ite_eq_left hk0, ← her, Finset.sum_erase_add _ _ hk0]
        · have her : (st.active \ st.killed) \ {k0} = st.active \ st.killed := by
            rw [← Finset.erase_eq, Finset.erase_eq_self.mpr hk0]
          rw [ite_eq_right hk0, add_zero, her]
      refine (add_le_add le_rfl hterm).trans ?_
      rw [← hwb_split]
      by_cases hkil : k0 ∈ st.killed
      · have hk0_not : k0 ∉ st.active \ st.killed := fun h => (Finset.mem_sdiff.mp h).2 hkil
        simp only [hkil, ↓reduceIte, hk0_not, show (s, ctr.toNat / B) = k0 from rfl, or_true,
          add_zero, le_rfl]
      · simp only [hkil, ↓reduceIte]
        by_cases hact : k0 ∈ st.active
        · have hk0_in : k0 ∈ st.active \ st.killed := Finset.mem_sdiff.mpr ⟨hact, hkil⟩
          have hpow : (1 / 2 : ℝ≥0∞) * (1 / 2 : ℝ≥0∞) ^ (B - (st.counts k0 + 1)) ≤
              (1 / 2 : ℝ≥0∞) ^ (B - st.counts k0) := by
            by_cases hlt : st.counts k0 < B
            · have hsub : B - st.counts k0 = (B - (st.counts k0 + 1)) + 1 := by omega
              rw [hsub, pow_succ']
            · have h1 : B - (st.counts k0 + 1) = 0 := by omega
              have h2 : B - st.counts k0 = 0 := by omega
              rw [h1, h2, pow_zero, mul_one, one_div]
              exact ENNReal.inv_le_one.mpr (by norm_num)
          have hsum_step :
              ((st.active \ st.killed) \ {k0}).sum (fun k => (1 / 2 : ℝ≥0∞) ^ (B - st.counts k)) +
                  (1 / 2 : ℝ≥0∞) * (1 / 2 : ℝ≥0∞) ^ (B - (st.counts k0 + 1)) ≤
                ((st.active \ st.killed) \ {k0}).sum (fun k => (1 / 2 : ℝ≥0∞) ^ (B - st.counts k)) +
                  (1 / 2 : ℝ≥0∞) ^ (B - st.counts k0) := by
            gcongr
          refine hsum_step.trans_eq ?_
          simp only [ite_eq_left hk0_in, show (s, ctr.toNat / B) = k0 from rfl, hact, true_or,
            ↓reduceIte, add_zero]
        · have hk0_not : k0 ∉ st.active \ st.killed := fun h => hact (Finset.mem_sdiff.mp h).1
          have hcz : st.counts k0 = 0 := hwf.zero_of_not_ak k0 hact hkil
          have hsub : (1 / 2 : ℝ≥0∞) * (1 / 2 : ℝ≥0∞) ^ (B - 1) = (1 / 2 : ℝ≥0∞) ^ B := by
            rw [← pow_succ', Nat.sub_add_cancel hB]
          simp only [ite_eq_right hk0_not, show (s, ctr.toNat / B) = k0 from rfl, hact, hkil,
            or_self, ↓reduceIte, hcz, Nat.zero_add, hsub, add_zero]
          exact le_rfl

lemma lintegral_detTrackedEval_wBlock_le (B : Nat) (hB : 0 < B)
    (modLimbs : Limbs4) (nMod : Nat)
    (hMod : modLimbs.toNat = nMod) (hBound : nMod < 2 ^ 255) (h254 : 2 ^ 254 < nMod)
    (firstLabels : List String) {α : Type} (oa : OracleComp Sha256ROSpec α) :
    ∀ (rem : Nat), OracleComp.IsTotalQueryBound oa rem →
    ∀ (pref : List Digest32) (st : ROTrackState),
      st.realized.size = pref.length →
      WellFormedWBlock B modLimbs st →
      let : MeasurableSpace (List Digest32) := ⊤
      (∫⁻ suff : List Digest32,
          wBlock B (detTrackedEval B modLimbs firstLabels (pref ++ suff) oa st).2
        ∂𝒟[sampleList (Ans := Digest32) rem]) ≤
        wBlock B st + (rem : ℝ≥0∞) * (1 / 2 : ℝ≥0∞) ^ B := by
  let : MeasurableSpace Digest32 := ⊤
  induction oa using OracleComp.inductionOn with
  | pure x =>
      intro rem _ pref st _ _ _
      simp only [detTrackedEval_pure, MeasureTheory.lintegral_const, evalDist_apply_univ_eq_one,
        mul_one]
      exact le_add_of_nonneg_right zero_le
  | query_bind q k ih =>
      intro rem hrem pref st hlen hwf _
      rw [isTotalQueryBound_query_bind_iff] at hrem
      have hpos : 0 < rem := hrem.1
      obtain ⟨rem', rfl⟩ : ∃ rem', rem = rem' + 1 := ⟨rem - 1, by omega⟩
      have hrem_q : ∀ v, OracleComp.IsTotalQueryBound (k v) rem' := fun v => by
        simpa using hrem.2 v
      cases hq : st.cache.toFn q with
      | some v =>
          have hq' : st.cache q = some v := hq
          have heqv := evalDistEq_sampleList_add (Ans := Digest32) rem' 1
          have hcongr :
              (∫⁻ suff : List Digest32,
                  wBlock B (detTrackedEval B modLimbs firstLabels (pref ++ suff)
                    (liftM (Sha256ROSpec.query q) >>= k) st).2
                ∂𝒟[sampleList (Ans := Digest32) (rem' + 1)]) =
              (∫⁻ suff : List Digest32,
                  wBlock B (detTrackedEval B modLimbs firstLabels (pref ++ suff) (k v) st).2
                ∂𝒟[sampleList (Ans := Digest32) rem']) := by
            rw [heqv.evalDist_eq, lintegral_evalDist_bind_of_discrete _ _ Measurable.of_discrete]
            refine MeasureTheory.lintegral_congr_ae (evalDist.ae_of_forall_mem_support _ _
              MeasurableSet.of_discrete fun s1 hs1 => ?_)
            have hslen := length_of_mem_support_sampleList rem' s1 hs1
            dsimp only []
            rw [lintegral_evalDist_bind_of_discrete _ _ Measurable.of_discrete]
            have hconst : ∀ s2 : List Digest32,
                wBlock B (detTrackedEval B modLimbs firstLabels (pref ++ (s1 ++ s2))
                  (liftM (Sha256ROSpec.query q) >>= k) st).2 =
                wBlock B (detTrackedEval B modLimbs firstLabels (pref ++ s1) (k v) st).2 :=
              fun s2 => by
                rw [detTrackedEval_query_bind, hq']
                dsimp only
                rw [← List.append_assoc,
                  detTrackedEval_append_extra B modLimbs firstLabels (k v) rem' (hrem_q v)
                    (pref ++ s1) s2 st (by simp [hlen, hslen])]
            have hconst2 : ∀ s2 ∈ support (sampleList (Ans := Digest32) 1),
                (∫⁻ s3 : List Digest32,
                  wBlock B (detTrackedEval B modLimbs firstLabels (pref ++ s3)
                    (liftM (Sha256ROSpec.query q) >>= k) st).2
                  ∂𝒟[(pure (s1 ++ s2) : ProbComp (List Digest32))]) =
                wBlock B (detTrackedEval B modLimbs firstLabels (pref ++ s1) (k v) st).2 := by
              intro s2 _
              rw [evalDist_pure, MeasureTheory.lintegral_dirac]
              exact hconst s2
            rw [MeasureTheory.lintegral_congr_ae (evalDist.ae_of_forall_mem_support _ _
              MeasurableSet.of_discrete hconst2),
              MeasureTheory.lintegral_const, evalDist_apply_univ_eq_one, mul_one]
          rw [hcongr]
          refine (ih v rem' (hrem_q v) pref st hlen hwf).trans ?_
          have hrem_le : (rem' : ℝ≥0∞) ≤ ((rem' + 1 : Nat) : ℝ≥0∞) := by
            exact_mod_cast Nat.le_succ rem'
          gcongr
      | none =>
          have hq' : st.cache q = none := hq
          have hsmp : (sampleList (Ans := Digest32) (rem' + 1)) =
              (do let d ← $ᵗ Digest32; let suff ← sampleList rem'; pure (d :: suff)) := rfl
          rw [hsmp, lintegral_evalDist_bind_of_discrete _ _ Measurable.of_discrete]
          have hinner : ∀ d : Digest32,
              (∫⁻ x : List Digest32,
                wBlock B (detTrackedEval B modLimbs firstLabels (pref ++ x)
                  (liftM (Sha256ROSpec.query q) >>= k) st).2
                ∂𝒟[(do let suff ← sampleList (Ans := Digest32) rem'; pure (d :: suff))]) =
              ∫⁻ suff : List Digest32,
                wBlock B (detTrackedEval B modLimbs firstLabels ((pref ++ [d]) ++ suff) (k d)
                  (roTrackStep B modLimbs firstLabels q d st)).2
                ∂𝒟[sampleList (Ans := Digest32) rem'] := by
            intro d
            rw [lintegral_evalDist_bind_of_discrete _ _ Measurable.of_discrete]
            refine MeasureTheory.lintegral_congr_ae (evalDist.ae_of_forall_mem_support _ _
              MeasurableSet.of_discrete fun suff _ => ?_)
            dsimp only []
            rw [evalDist_pure, MeasureTheory.lintegral_dirac, detTrackedEval_query_bind, hq']
            dsimp only []
            have hget : (pref ++ d :: suff).getD st.realized.size default = d := by
              rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by omega), hlen,
                Nat.sub_self, List.getElem?_cons_zero]
              rfl
            rw [hget, List.append_assoc, List.singleton_append]
          simp_rw [hinner]
          have hstep_ih : ∀ d : Digest32,
              (∫⁻ suff : List Digest32,
                wBlock B (detTrackedEval B modLimbs firstLabels ((pref ++ [d]) ++ suff) (k d)
                  (roTrackStep B modLimbs firstLabels q d st)).2
                ∂𝒟[sampleList (Ans := Digest32) rem']) ≤
                wBlock B (roTrackStep B modLimbs firstLabels q d st) +
                  (rem' : ℝ≥0∞) * (1 / 2 : ℝ≥0∞) ^ B := fun d =>
            ih d rem' (hrem_q d) (pref ++ [d]) (roTrackStep B modLimbs firstLabels q d st)
              (by rw [roTrackStep_realized, Array.size_push, List.length_append, List.length_singleton, hlen])
              (wellFormedWBlock_step B modLimbs firstLabels q d st hq' hwf)
          refine (MeasureTheory.lintegral_mono hstep_ih).trans ?_
          rw [MeasureTheory.lintegral_add_right _ Measurable.of_discrete,
            MeasureTheory.lintegral_const, evalDist_apply_univ_eq_one, mul_one]
          have hwb := wBlock_step_lintegral_le B hB modLimbs nMod hMod hBound h254
            firstLabels q st hwf
          have hexp_le : (match expandSeedOf q with
              | none => (0 : ℝ≥0∞)
              | some (s, ctr) =>
                  if (s, ctr.toNat / B) ∈ st.active ∨ (s, ctr.toNat / B) ∈ st.killed then 0
                  else (1 / 2 : ℝ≥0∞) ^ B) ≤ (1 / 2 : ℝ≥0∞) ^ B := by
            cases expandSeedOf q with
            | none => exact zero_le
            | some p => by_cases hp : (p.1, p.2.toNat / B) ∈ st.active ∨ (p.1, p.2.toNat / B) ∈ st.killed <;> simp [hp]
          calc
            (∫⁻ d : Digest32, wBlock B (roTrackStep B modLimbs firstLabels q d st)
                ∂𝒟[($ᵗ Digest32 : ProbComp Digest32)]) +
                (rem' : ℝ≥0∞) * (1 / 2 : ℝ≥0∞) ^ B
              ≤ (wBlock B st + (1 / 2 : ℝ≥0∞) ^ B) + (rem' : ℝ≥0∞) * (1 / 2 : ℝ≥0∞) ^ B := by
                  gcongr; exact hwb.trans (add_le_add le_rfl hexp_le)
            _ = wBlock B st + ((rem' + 1 : Nat) : ℝ≥0∞) * (1 / 2 : ℝ≥0∞) ^ B := by
                  push_cast; ring

lemma lintegral_detTrackedEval_romSampleFromBase_wBlock_le
    {F : Type} (modLimbs : Limbs4) (nMod : Nat)
    (hMod : modLimbs.toNat = nMod) (hBound : nMod < 2 ^ 255) (h254 : 2 ^ 254 < nMod)
    (ofCanonical : Limbs4 → F) (fallback : F) (nonZero : Bool) (firstLabels : List String)
    (seed : Digest32) (ctr : UInt64) (m : Nat) :
    ctr.toNat + m ≤ 1024 →
    ∀ (pref : List Digest32) (st : ROTrackState),
      st.realized.size = pref.length →
      WellFormedWBlock 1024 modLimbs st →
      let : MeasurableSpace (List Digest32) := ⊤
      (∫⁻ suff : List Digest32,
          wBlock 1024 (detTrackedEval 1024 modLimbs firstLabels (pref ++ suff)
            (romSampleFromBase modLimbs ofCanonical fallback nonZero
              transcriptExpandDomainTag seed ctr m) st).2
        ∂𝒟[sampleList (Ans := Digest32) m]) ≤
        wBlock 1024 st +
          if (seed, 0) ∈ st.active ∨ (seed, 0) ∈ st.killed then 0 else squeezeTailBound := by
  let : MeasurableSpace Digest32 := ⊤
  induction m generalizing ctr with
  | zero =>
      intro _ pref st _ _ _
      simp only [romSampleFromBase, detTrackedEval_pure, MeasureTheory.lintegral_const,
        evalDist_apply_univ_eq_one, mul_one]
      split_ifs <;> simp
  | succ m' ih =>
      intro hm pref st hlen hwf _
      have hdiv0 : ctr.toNat / 1024 = 0 := Nat.div_eq_of_lt (by omega)
      let q := encodeExpandQueryBytes transcriptExpandDomainTag seed ctr
      have hexp_q : expandSeedOf q = some (seed, ctr) :=
        expandSeedOf_encodeExpandQueryBytes seed ctr
      have hstep_eq : ∀ tape : List Digest32, ∀ st0 : ROTrackState,
          detTrackedEval 1024 modLimbs firstLabels tape
            (romSampleFromBase modLimbs ofCanonical fallback nonZero
              transcriptExpandDomainTag seed ctr (m' + 1)) st0 =
          detTrackedEval 1024 modLimbs firstLabels tape
            (liftM (Sha256ROSpec.query q) >>= fun d =>
              let l := bytesTo255BitLimbs4 d.toByteArray
              if Limbs4.lt l modLimbs && (!nonZero || !limbs4IsZero l) then
                pure (ofCanonical l, ctr + 1)
              else
                romSampleFromBase modLimbs ofCanonical fallback nonZero
                  transcriptExpandDomainTag seed (ctr + 1) m') st0 := fun _ _ => rfl
      have hctr_next : (ctr + 1).toNat + m' ≤ 1024 := by
        have hsz : UInt64.size = 2 ^ 64 := rfl
        have h1 : (ctr + 1).toNat = ctr.toNat + 1 := by
          rw [UInt64.toNat_add, UInt64.toNat_one, Nat.mod_eq_of_lt (by omega)]
        omega
      have hqb_k : ∀ d : Digest32,
          OracleComp.IsTotalQueryBound
            (let l := bytesTo255BitLimbs4 d.toByteArray
             if Limbs4.lt l modLimbs && (!nonZero || !limbs4IsZero l) then
               pure (ofCanonical l, ctr + 1)
             else
               romSampleFromBase modLimbs ofCanonical fallback nonZero
                 transcriptExpandDomainTag seed (ctr + 1) m') m' := by
        intro d
        have hqb_rs : ∀ (c : UInt64) (n : Nat),
            OracleComp.IsTotalQueryBound
              (romSampleFromBase modLimbs ofCanonical fallback nonZero
                transcriptExpandDomainTag seed c n) n := by
          intro c n
          induction n generalizing c with
          | zero => trivial
          | succ n' ihn =>
              dsimp only [romSampleFromBase]
              rw [isTotalQueryBound_query_bind_iff]
              refine ⟨Nat.zero_lt_succ _, fun d' => ?_⟩
              by_cases hacc' : Limbs4.lt (bytesTo255BitLimbs4 d'.toByteArray) modLimbs &&
                  (!nonZero || !limbs4IsZero (bytesTo255BitLimbs4 d'.toByteArray))
              · simp only [hacc', ↓reduceIte]
                trivial
              · simp only [hacc', Bool.false_eq_true, ↓reduceIte]
                exact ihn (c + 1)
        by_cases hacc : Limbs4.lt (bytesTo255BitLimbs4 d.toByteArray) modLimbs &&
            (!nonZero || !limbs4IsZero (bytesTo255BitLimbs4 d.toByteArray))
        · simp only [hacc, ↓reduceIte]
          trivial
        · simp only [hacc, Bool.false_eq_true, ↓reduceIte]
          exact hqb_rs (ctr + 1) m'
      cases hq : st.cache.toFn q with
      | some d =>
          have hq' : st.cache q = some d := hq
          have heqv := evalDistEq_sampleList_add (Ans := Digest32) m' 1
          have hcongr :
              (∫⁻ suff : List Digest32,
                wBlock 1024 (detTrackedEval 1024 modLimbs firstLabels (pref ++ suff)
                  (romSampleFromBase modLimbs ofCanonical fallback nonZero
                    transcriptExpandDomainTag seed ctr (m' + 1)) st).2
                ∂𝒟[sampleList (Ans := Digest32) (m' + 1)]) =
              ∫⁻ suff : List Digest32,
                wBlock 1024 (detTrackedEval 1024 modLimbs firstLabels (pref ++ suff)
                  (let l := bytesTo255BitLimbs4 d.toByteArray
                   if Limbs4.lt l modLimbs && (!nonZero || !limbs4IsZero l) then
                     pure (ofCanonical l, ctr + 1)
                   else
                     romSampleFromBase modLimbs ofCanonical fallback nonZero
                       transcriptExpandDomainTag seed (ctr + 1) m') st).2
                ∂𝒟[sampleList (Ans := Digest32) m'] := by
            rw [heqv.evalDist_eq, lintegral_evalDist_bind_of_discrete _ _ Measurable.of_discrete]
            refine MeasureTheory.lintegral_congr_ae (evalDist.ae_of_forall_mem_support _ _
              MeasurableSet.of_discrete fun s1 hs1 => ?_)
            have hslen := length_of_mem_support_sampleList m' s1 hs1
            dsimp only []
            rw [lintegral_evalDist_bind_of_discrete _ _ Measurable.of_discrete]
            have hconst2 : ∀ s2 ∈ support (sampleList (Ans := Digest32) 1),
                (∫⁻ s3 : List Digest32,
                  wBlock 1024 (detTrackedEval 1024 modLimbs firstLabels (pref ++ s3)
                    (romSampleFromBase modLimbs ofCanonical fallback nonZero
                      transcriptExpandDomainTag seed ctr (m' + 1)) st).2
                  ∂𝒟[(pure (s1 ++ s2) : ProbComp (List Digest32))]) =
                wBlock 1024 (detTrackedEval 1024 modLimbs firstLabels (pref ++ s1)
                  (let l := bytesTo255BitLimbs4 d.toByteArray
                   if Limbs4.lt l modLimbs && (!nonZero || !limbs4IsZero l) then
                     pure (ofCanonical l, ctr + 1)
                   else
                     romSampleFromBase modLimbs ofCanonical fallback nonZero
                       transcriptExpandDomainTag seed (ctr + 1) m') st).2 := by
              intro s2 _
              rw [evalDist_pure, MeasureTheory.lintegral_dirac, hstep_eq, detTrackedEval_query_bind,
                hq', ← List.append_assoc]
              dsimp only
              rw [detTrackedEval_append_extra 1024 modLimbs firstLabels _ m' (hqb_k d)
                (pref ++ s1) s2 st (by simp [hlen, hslen])]
            rw [MeasureTheory.lintegral_congr_ae (evalDist.ae_of_forall_mem_support _ _
              MeasurableSet.of_discrete hconst2),
              MeasureTheory.lintegral_const, evalDist_apply_univ_eq_one, mul_one]
          have hin : (seed, 0) ∈ st.active ∨ (seed, 0) ∈ st.killed := by
            have hseen : q ∈ st.seenExpand := (hwf.seen_iff q).mpr ⟨by simp [hq'],
              isExpandQuery_encodeExpandQueryBytes seed ctr⟩
            by_cases hm_d : digestAccepted modLimbs true d = true
            · exact Or.inr ((hwf.killed_iff (seed, 0)).mpr
                ⟨q, hseen, d, hq', by simp [expandKeyPred, hexp_q, hdiv0], hm_d⟩)
            · have hmf : digestAccepted modLimbs true d = false := Bool.eq_false_iff.mpr hm_d
              exact Or.inl ((hwf.active_iff (seed, 0)).mpr
                ⟨q, hseen, d, hq', by simp [expandKeyPred, hexp_q, hdiv0], hmf⟩)
          simp only [hin, ↓reduceIte]
          rw [hcongr]
          dsimp only
          by_cases hacc : Limbs4.lt (bytesTo255BitLimbs4 d.toByteArray) modLimbs &&
              (!nonZero || !limbs4IsZero (bytesTo255BitLimbs4 d.toByteArray))
          · simp only [hacc, ↓reduceIte, detTrackedEval_pure, MeasureTheory.lintegral_const,
              evalDist_apply_univ_eq_one, mul_one, add_zero, le_rfl]
          · simp only [hacc, Bool.false_eq_true, ↓reduceIte]
            refine (ih (ctr + 1) hctr_next pref st hlen hwf).trans ?_
            simp only [hin, ↓reduceIte, le_rfl]
      | none =>
          have hq' : st.cache q = none := hq
          have hsmp : (sampleList (Ans := Digest32) (m' + 1)) =
              (do let d ← $ᵗ Digest32; let suff ← sampleList m'; pure (d :: suff)) := rfl
          rw [hsmp, lintegral_evalDist_bind_of_discrete _ _ Measurable.of_discrete]
          have hinner : ∀ d : Digest32,
              (∫⁻ x : List Digest32,
                wBlock 1024 (detTrackedEval 1024 modLimbs firstLabels (pref ++ x)
                  (romSampleFromBase modLimbs ofCanonical fallback nonZero
                    transcriptExpandDomainTag seed ctr (m' + 1)) st).2
                ∂𝒟[(do let suff ← sampleList (Ans := Digest32) m'; pure (d :: suff))]) =
              ∫⁻ suff : List Digest32,
                wBlock 1024 (detTrackedEval 1024 modLimbs firstLabels ((pref ++ [d]) ++ suff)
                  (let l := bytesTo255BitLimbs4 d.toByteArray
                   if Limbs4.lt l modLimbs && (!nonZero || !limbs4IsZero l) then
                     pure (ofCanonical l, ctr + 1)
                   else
                     romSampleFromBase modLimbs ofCanonical fallback nonZero
                       transcriptExpandDomainTag seed (ctr + 1) m')
                  (roTrackStep 1024 modLimbs firstLabels q d st)).2
                ∂𝒟[sampleList (Ans := Digest32) m'] := by
            intro d
            rw [lintegral_evalDist_bind_of_discrete _ _ Measurable.of_discrete]
            refine MeasureTheory.lintegral_congr_ae (evalDist.ae_of_forall_mem_support _ _
              MeasurableSet.of_discrete fun suff _ => ?_)
            dsimp only []
            rw [evalDist_pure, MeasureTheory.lintegral_dirac, hstep_eq, detTrackedEval_query_bind,
              hq']
            dsimp only []
            have hget : (pref ++ d :: suff).getD st.realized.size default = d := by
              rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by omega), hlen,
                Nat.sub_self, List.getElem?_cons_zero]
              rfl
            rw [hget, List.append_assoc, List.singleton_append]
          simp_rw [hinner]
          have hstep_ih : ∀ d : Digest32,
              (∫⁻ suff : List Digest32,
                wBlock 1024 (detTrackedEval 1024 modLimbs firstLabels ((pref ++ [d]) ++ suff)
                  (let l := bytesTo255BitLimbs4 d.toByteArray
                   if Limbs4.lt l modLimbs && (!nonZero || !limbs4IsZero l) then
                     pure (ofCanonical l, ctr + 1)
                   else
                     romSampleFromBase modLimbs ofCanonical fallback nonZero
                       transcriptExpandDomainTag seed (ctr + 1) m')
                  (roTrackStep 1024 modLimbs firstLabels q d st)).2
                ∂𝒟[sampleList (Ans := Digest32) m']) ≤
                wBlock 1024 (roTrackStep 1024 modLimbs firstLabels q d st) := by
            intro d
            let st1 := roTrackStep 1024 modLimbs firstLabels q d st
            have hwf1 : WellFormedWBlock 1024 modLimbs st1 :=
              wellFormedWBlock_step 1024 modLimbs firstLabels q d st hq' hwf
            have hin1 : (seed, 0) ∈ st1.active ∨ (seed, 0) ∈ st1.killed := by
              by_cases hm_d : digestAccepted modLimbs true d = true
              · right
                rw [show st1.killed = _ from roTrackStep_killed_some 1024 modLimbs firstLabels q d st hexp_q,
                  ite_eq_left hm_d, hdiv0]
                exact Finset.mem_insert_self _ _
              · left
                have hmf : digestAccepted modLimbs true d = false := Bool.eq_false_iff.mpr hm_d
                rw [show st1.active = _ from roTrackStep_active_some 1024 modLimbs firstLabels q d st hexp_q,
                  ite_eq_right (by simp [hmf]), hdiv0]
                exact Finset.mem_insert_self _ _
            dsimp only []
            by_cases hacc : Limbs4.lt (bytesTo255BitLimbs4 d.toByteArray) modLimbs &&
                (!nonZero || !limbs4IsZero (bytesTo255BitLimbs4 d.toByteArray))
            · simp only [hacc, ↓reduceIte, detTrackedEval_pure, MeasureTheory.lintegral_const,
                evalDist_apply_univ_eq_one, mul_one]
              exact le_rfl
            · simp only [hacc, Bool.false_eq_true, ↓reduceIte]
              refine (ih (ctr + 1) hctr_next (pref ++ [d]) st1
                (by rw [roTrackStep_realized, Array.size_push, List.length_append, List.length_singleton, hlen])
                hwf1).trans ?_
              simp only [hin1, ↓reduceIte, add_zero]
              exact le_rfl
          refine (MeasureTheory.lintegral_mono hstep_ih).trans ?_
          have hwb := wBlock_step_lintegral_le 1024 (by omega) modLimbs nMod hMod hBound h254
            firstLabels q st hwf
          refine hwb.trans_eq ?_
          rw [hexp_q]
          dsimp only []
          rw [hdiv0]
          have hst_eq : (1 / 2 : ℝ≥0∞) ^ 1024 = squeezeTailBound := rfl
          rw [hst_eq]

lemma one_le_wBlock_of_block_all_missed (B : Nat) (hB : 0 < B) (modLimbs : Limbs4)
    (st : ROTrackState) (hwf : WellFormedWBlock B modLimbs st)
    (seed : Digest32) (b : Nat) (hbound : b * B + B ≤ UInt64.size)
    (hmiss : ∀ i : Fin B, ∃ d,
      st.cache (encodeExpandQueryBytes transcriptExpandDomainTag seed (UInt64.ofNat (b * B + i.val))) =
        some d ∧ digestAccepted modLimbs true d = false) :
    1 ≤ wBlock B st := by
  have hsz : UInt64.size = 18446744073709551616 := rfl
  have h264 : (2 : Nat) ^ 64 = 18446744073709551616 := by norm_num
  rw [hsz] at hbound
  have hmod_u : ∀ x, x < 18446744073709551616 → (UInt64.ofNat x).toNat = x := by
    intro x hx
    rw [UInt64.toNat_ofNat']
    exact Nat.mod_eq_of_lt (by omega)
  let f : Fin B → ByteArray := fun i =>
    encodeExpandQueryBytes transcriptExpandDomainTag seed (UInt64.ofNat (b * B + i.val))
  have hf_inj : Function.Injective f := by
    intro i j hij
    have heq := expandSeedOf_encodeExpandQueryBytes seed (UInt64.ofNat (b * B + j.val))
    rw [show encodeExpandQueryBytes transcriptExpandDomainTag seed (UInt64.ofNat (b * B + j.val)) =
      f j from rfl, ← hij, show f i = encodeExpandQueryBytes transcriptExpandDomainTag seed
      (UInt64.ofNat (b * B + i.val)) from rfl, expandSeedOf_encodeExpandQueryBytes] at heq
    have hctr : UInt64.ofNat (b * B + i.val) = UInt64.ofNat (b * B + j.val) := by
      simpa using congrArg Prod.snd (Option.some.inj heq)
    have hnat := congrArg UInt64.toNat hctr
    rw [hmod_u _ (by have := i.isLt; omega), hmod_u _ (by have := j.isLt; omega)] at hnat
    ext; omega
  obtain ⟨d0, hc0, ha0⟩ := hmiss ⟨0, hB⟩
  have hmem0 : f ⟨0, hB⟩ ∈ st.seenExpand := (hwf.seen_iff _).mpr
    ⟨by rw [show f ⟨0, hB⟩ = encodeExpandQueryBytes transcriptExpandDomainTag seed (UInt64.ofNat (b * B + 0)) from rfl, hc0]; simp,
     isExpandQuery_encodeExpandQueryBytes _ _⟩
  have hdiv0 : (UInt64.ofNat (b * B + 0)).toNat / B = b := by
    rw [hmod_u _ (by omega), Nat.add_zero, Nat.mul_div_cancel _ hB]
  have hact : (seed, b) ∈ st.active := (hwf.active_iff (seed, b)).mpr
    ⟨f ⟨0, hB⟩, hmem0, d0, hc0, by
      simp only [f, expandKeyPred, expandSeedOf_encodeExpandQueryBytes, beq_iff_eq, Prod.mk.injEq,
        true_and]
      exact hdiv0, ha0⟩
  have hnot_kil : (seed, b) ∉ st.killed := by
    intro hkil
    obtain ⟨q, _, d, hcq, hpred, hacc⟩ := (hwf.killed_iff (seed, b)).mp hkil
    dsimp only [expandKeyPred] at hpred
    cases hexp : expandSeedOf q with
    | none => simp [hexp] at hpred
    | some p =>
        rcases p with ⟨s', ctr'⟩
        simp only [hexp, beq_iff_eq, Prod.mk.injEq] at hpred
        rcases hpred with ⟨rfl, hdiv⟩
        have hq_eq : q = encodeExpandQueryBytes transcriptExpandDomainTag s' ctr' :=
          (expandSeedOf_eq_some_iff q s' ctr').mp hexp
        have hrem_lt : ctr'.toNat % B < B := Nat.mod_lt _ hB
        have hctr_nat : ctr'.toNat = b * B + ctr'.toNat % B := by
          have := Nat.div_add_mod ctr'.toNat B
          rw [hdiv, mul_comm B b] at this
          exact this.symm
        have hctr_u : ctr' = UInt64.ofNat (b * B + ctr'.toNat % B) :=
          UInt64.toNat_inj.mp (by rw [hmod_u _ (by omega)]; exact hctr_nat)
        obtain ⟨di, hci, hai⟩ := hmiss ⟨ctr'.toNat % B, hrem_lt⟩
        rw [hq_eq, hctr_u] at hcq
        rw [hci, Option.some.injEq] at hcq
        subst hcq
        rw [hai] at hacc
        cases hacc
  have hsub : Finset.image f Finset.univ ⊆ st.seenExpand.filter (fun q => expandKeyPred B (seed, b) q) := by
    intro q hq
    rcases Finset.mem_image.mp hq with ⟨i, _, rfl⟩
    obtain ⟨di, hci, _⟩ := hmiss i
    have hmem : f i ∈ st.seenExpand := (hwf.seen_iff _).mpr
      ⟨by rw [show f i = encodeExpandQueryBytes transcriptExpandDomainTag seed (UInt64.ofNat (b * B + i.val)) from rfl, hci]; simp,
       isExpandQuery_encodeExpandQueryBytes _ _⟩
    have hdivi : (UInt64.ofNat (b * B + i.val)).toNat / B = b := by
      rw [hmod_u _ (by have := i.isLt; omega),
        add_comm (b * B) _, Nat.add_mul_div_right _ _ hB, Nat.div_eq_of_lt i.isLt, Nat.zero_add]
    exact Finset.mem_filter.mpr
      ⟨hmem, by
        simp only [f, expandKeyPred, expandSeedOf_encodeExpandQueryBytes, beq_iff_eq, Prod.mk.injEq,
          true_and]
        exact hdivi⟩
  have hcnt_ge : B ≤ st.counts (seed, b) := by
    rw [hwf.counts_eq]
    have hc := Finset.card_le_card hsub
    rw [Finset.card_image_of_injective _ hf_inj, Finset.card_univ, Fintype.card_fin] at hc
    exact hc
  have hsub0 : B - st.counts (seed, b) = 0 := by omega
  have hterm : (1 : ℝ≥0∞) = (1 / 2 : ℝ≥0∞) ^ (B - st.counts (seed, b)) := by
    rw [hsub0, pow_zero]
  rw [hterm]
  exact Finset.single_le_sum (f := fun k => (1 / 2 : ℝ≥0∞) ^ (B - st.counts k))
    (fun _ _ => zero_le) (Finset.mem_sdiff.mpr ⟨hact, hnot_kil⟩)

lemma spartan_birthday_plus_wBlock512_le (M : Nat) :
    sha256BirthdayBound M + (M : ℝ≥0∞) * (1 / 2 : ℝ≥0∞) ^ 512 ≤
      sha256BirthdayBound (M + 1025) := by
  dsimp only [sha256BirthdayBound]
  have hpow512 : (1 / 2 : ℝ≥0∞) ^ 512 = (2 ^ 256 * 2 ^ 256 : ℝ≥0∞)⁻¹ := by
    have hinv_pow : ∀ n : Nat, (2⁻¹ : ℝ≥0∞) ^ n = (2 ^ n : ℝ≥0∞)⁻¹ := by
      intro n
      induction n with
      | zero => simp
      | succ k ihk =>
          rw [pow_succ, pow_succ, ihk,
            ENNReal.mul_inv (Or.inl (by positivity)) (Or.inl (by finiteness)), mul_comm]
    rw [one_div, hinv_pow, show (512 : Nat) = 256 + 256 from rfl, pow_add]
  rw [hpow512]
  have hc1 : (((M + 2) * (M + 1) : Nat) : ℝ≥0∞) / (2 * (2 ^ 256 : ℝ≥0∞)) =
      (((M + 2) * (M + 1) : Nat) : ℝ≥0∞) * (2 ^ 256 : ℝ≥0∞) /
        ((2 * (2 ^ 256 : ℝ≥0∞)) * (2 ^ 256 : ℝ≥0∞)) := by
    rw [ENNReal.mul_div_mul_right _ _ (by positivity) (by finiteness)]
  have hc2 : (M : ℝ≥0∞) * (2 ^ 256 * 2 ^ 256 : ℝ≥0∞)⁻¹ =
      (2 * (M : ℝ≥0∞)) / ((2 * (2 ^ 256 : ℝ≥0∞)) * (2 ^ 256 : ℝ≥0∞)) := by
    rw [div_eq_mul_inv, mul_assoc (2 : ℝ≥0∞) (2 ^ 256 : ℝ≥0∞) (2 ^ 256 : ℝ≥0∞),
      ENNReal.mul_inv (a := (2 : ℝ≥0∞)) (Or.inl (by norm_num)) (Or.inl (by norm_num))]
    calc
      (M : ℝ≥0∞) * (2 ^ 256 * 2 ^ 256 : ℝ≥0∞)⁻¹
        = (2 * (2 : ℝ≥0∞)⁻¹) * ((M : ℝ≥0∞) * (2 ^ 256 * 2 ^ 256 : ℝ≥0∞)⁻¹) := by
            rw [ENNReal.mul_inv_cancel (by norm_num) (by norm_num), one_mul]
      _ = 2 * (M : ℝ≥0∞) * ((2 : ℝ≥0∞)⁻¹ * (2 ^ 256 * 2 ^ 256 : ℝ≥0∞)⁻¹) := by ring
  have hc3 : (((M + 1025 + 2) * (M + 1025 + 1) : Nat) : ℝ≥0∞) / (2 * (2 ^ 256 : ℝ≥0∞)) =
      (((M + 1025 + 2) * (M + 1025 + 1) : Nat) : ℝ≥0∞) * (2 ^ 256 : ℝ≥0∞) /
        ((2 * (2 ^ 256 : ℝ≥0∞)) * (2 ^ 256 : ℝ≥0∞)) := by
    rw [ENNReal.mul_div_mul_right _ _ (by positivity) (by finiteness)]
  rw [hc1, hc2, hc3, ← ENNReal.add_div]
  refine ENNReal.div_le_div_right ?_ _
  have h256_ge : (1 : ℝ≥0∞) ≤ (2 ^ 256 : ℝ≥0∞) := by norm_num
  have hnat_ineq : (M + 2) * (M + 1) + 2 * M ≤ (M + 1025 + 2) * (M + 1025 + 1) := by nlinarith
  have h2m_le : 2 * (M : ℝ≥0∞) ≤ 2 * (M : ℝ≥0∞) * (2 ^ 256 : ℝ≥0∞) := by
    conv_lhs => rw [← mul_one (2 * (M : ℝ≥0∞))]
    exact mul_le_mul_of_nonneg_left h256_ge zero_le
  calc
    (((M + 2) * (M + 1) : Nat) : ℝ≥0∞) * (2 ^ 256 : ℝ≥0∞) + 2 * (M : ℝ≥0∞)
      ≤ (((M + 2) * (M + 1) : Nat) : ℝ≥0∞) * (2 ^ 256 : ℝ≥0∞) +
          2 * (M : ℝ≥0∞) * (2 ^ 256 : ℝ≥0∞) := by gcongr
    _ = (((M + 2) * (M + 1) + 2 * M : Nat) : ℝ≥0∞) * (2 ^ 256 : ℝ≥0∞) := by push_cast; ring
    _ ≤ (((M + 1025 + 2) * (M + 1025 + 1) : Nat) : ℝ≥0∞) * (2 ^ 256 : ℝ≥0∞) := by
          gcongr

structure ForbOrderInv (firstLabels : List String) (st : ROTrackState) : Prop where
  reach_sub : st.reachable ⊆ st.forbidden
  expand_in_forb : ∀ q, st.cache q ≠ none → ∀ s ctr, expandSeedOf q = some (s, ctr) →
    s ∈ st.forbidden
  ratchet_in_forb : ∀ q d, st.cache q = some d → !isExpandQuery q = true →
    !isFirstRatchetQuery firstLabels q = true → ∀ s, ratchetSeedOf q = some s → s ∈ st.forbidden
  reach_mem : ∀ q d, st.cache q = some d → !isExpandQuery q = true →
    (isFirstRatchetQuery firstLabels q = true ∨ ∃ s, ratchetSeedOf q = some s ∧ s ∈ st.reachable) →
    d ∈ st.reachable
  order_lt : ∀ q1 d1, st.cache q1 = some d1 → !isExpandQuery q1 = true →
    (isFirstRatchetQuery firstLabels q1 = true ∨ ∃ s, ratchetSeedOf q1 = some s ∧ s ∈ st.reachable) →
    ∀ q2, st.cache q2 ≠ none →
      ((∃ ctr, expandSeedOf q2 = some (d1, ctr)) ∨
        (!isExpandQuery q2 = true ∧ !isFirstRatchetQuery firstLabels q2 = true ∧
          ratchetSeedOf q2 = some d1)) →
      ∃ b1 b2, st.births q1 = some b1 ∧ st.births q2 = some b2 ∧ b1 < b2

structure CacheTapeInv (tape : List Digest32) (st : ROTrackState) : Prop where
  none_iff : ∀ q, st.cache q = none ↔ st.births q = none
  births_ok : ∀ q b, st.births q = some b →
    b < st.realized.size ∧ st.cache q = some (tape.getD b default) ∧
      st.realized[b]? = some (tape.getD b default)

lemma cacheTapeInv_empty (tape : List Digest32) : CacheTapeInv tape {} where
  none_iff _ := ⟨fun _ => rfl, fun _ => rfl⟩
  births_ok _ _ h := by cases h

lemma cacheTapeInv_step (B : Nat) (modLimbs : Limbs4) (firstLabels : List String)
    (tape : List Digest32) (q : ByteArray) (st : ROTrackState) (hq : st.cache q = none)
    (hinv : CacheTapeInv tape st) :
    CacheTapeInv tape (roTrackStep B modLimbs firstLabels q (tape.getD st.realized.size default) st) := by
  let d := tape.getD st.realized.size default
  let st' := roTrackStep B modLimbs firstLabels q d st
  have hcache_eq : ∀ q', st'.cache q' = if q' = q then some d else st.cache q' := fun q' => by
    rw [show st'.cache = st.cache.cacheQuery q d from roTrackStep_cache B modLimbs firstLabels q d st]
    dsimp [OracleSpec.QueryCache.cacheQuery]
    by_cases hqq : q' = q
    · subst hqq; simp
    · simp [Function.update, hqq]
  have hbirths_eq : ∀ q', st'.births q' = if q' = q then some st.realized.size else st.births q' :=
    fun q' => by
      rw [show st'.births = Function.update st.births q (some st.realized.size) from
        roTrackStep_births B modLimbs firstLabels q d st]
      by_cases hqq : q' = q <;> simp [hqq, Function.update]
  refine ⟨?_, ?_⟩
  · intro q'
    rw [hcache_eq, hbirths_eq]
    by_cases hqq : q' = q
    · simp [hqq]
    · simp [hqq, hinv.none_iff q']
  · intro q' b hb
    rw [hbirths_eq] at hb
    by_cases hqq : q' = q
    · subst hqq
      simp only [↓reduceIte, Option.some.injEq] at hb
      subst hb
      refine ⟨by rw [roTrackStep_realized, Array.size_push]; omega, ?_, ?_⟩
      · rw [hcache_eq, ite_eq_left rfl]
      · rw [roTrackStep_realized, Array.getElem?_push_size]
    · simp only [hqq, ↓reduceIte] at hb
      obtain ⟨hlt, hcq, hreal⟩ := hinv.births_ok q' b hb
      refine ⟨by rw [roTrackStep_realized, Array.size_push]; omega, ?_, ?_⟩
      · rwa [hcache_eq, ite_eq_right hqq]
      · rw [roTrackStep_realized, Array.getElem?_push_lt hlt, ← Array.getElem?_eq_getElem hlt]
        exact hreal

lemma forbOrderInv_empty (firstLabels : List String) :
    ForbOrderInv firstLabels {} where
  reach_sub _ h := by simp at h
  expand_in_forb _ h := by simp at h
  ratchet_in_forb _ _ h := by simp at h
  reach_mem _ _ h := by simp at h
  order_lt _ _ h := by simp at h

lemma forbOrderInv_step (B : Nat) (modLimbs : Limbs4) (firstLabels : List String)
    (tape : List Digest32) (q : ByteArray) (st : ROTrackState) (hq : st.cache q = none)
    (hc : CacheTapeInv tape st) (hfo : ForbOrderInv firstLabels st)
    (hfh' : (roTrackStep B modLimbs firstLabels q (tape.getD st.realized.size default) st).forbHit = false) :
    ForbOrderInv firstLabels
      (roTrackStep B modLimbs firstLabels q (tape.getD st.realized.size default) st) := by
  let d := tape.getD st.realized.size default
  let st' := roTrackStep B modLimbs firstLabels q d st
  have hd_not : d ∉ st.forbidden := by
    have h := hfh'
    rw [roTrackStep_forbHit, Bool.or_eq_false_iff, decide_eq_false_iff_not] at h
    exact h.2
  have hcache_eq : ∀ q', st'.cache q' = if q' = q then some d else st.cache q' := fun q' => by
    rw [show st'.cache = st.cache.cacheQuery q d from roTrackStep_cache B modLimbs firstLabels q d st]
    dsimp [OracleSpec.QueryCache.cacheQuery]
    by_cases hqq : q' = q
    · subst hqq; simp
    · simp [Function.update, hqq]
  have hbirths_eq : ∀ q', st'.births q' = if q' = q then some st.realized.size else st.births q' :=
    fun q' => by
      rw [show st'.births = Function.update st.births q (some st.realized.size) from
        roTrackStep_births B modLimbs firstLabels q d st]
      by_cases hqq : q' = q <;> simp [hqq, Function.update]
  have hst'_forb : st'.forbidden =
      if !isExpandQuery q && (isFirstRatchetQuery firstLabels q ||
          match ratchetSeedOf q with | some s => s ∈ st.reachable | none => false)
      then insert d st.forbidden
      else match expandSeedOf q with
        | some (s, _) => insert s st.forbidden
        | none => match ratchetSeedOf q with
          | some s => insert s st.forbidden
          | none => insert d st.forbidden :=
    roTrackStep_forbidden B modLimbs firstLabels q d st
  have hst'_reach : st'.reachable =
      if !isExpandQuery q && (isFirstRatchetQuery firstLabels q ||
          match ratchetSeedOf q with | some s => s ∈ st.reachable | none => false)
      then insert d st.reachable
      else st.reachable :=
    roTrackStep_reachable B modLimbs firstLabels q d st
  have hforb_sub : st.forbidden ⊆ st'.forbidden := by
    intro x hx
    rw [hst'_forb]
    split_ifs
    · exact Finset.mem_insert_of_mem hx
    · cases expandSeedOf q with
      | some _ => exact Finset.mem_insert_of_mem hx
      | none => cases ratchetSeedOf q with
          | some _ => exact Finset.mem_insert_of_mem hx
          | none => exact Finset.mem_insert_of_mem hx
  have hreach_sub : st.reachable ⊆ st'.reachable := by
    intro x hx
    rw [hst'_reach]
    split_ifs
    · exact Finset.mem_insert_of_mem hx
    · exact hx
  have hreach_q : d ∈ st'.reachable ↔
      (!isExpandQuery q && (isFirstRatchetQuery firstLabels q ||
        match ratchetSeedOf q with | some s => s ∈ st.reachable | none => false)) = true := by
    rw [hst'_reach]
    by_cases hr : (!isExpandQuery q && (isFirstRatchetQuery firstLabels q ||
        match ratchetSeedOf q with | some s => s ∈ st.reachable | none => false)) = true
    · simp [hr]
    · simp only [hr, Bool.false_eq_true, ↓reduceIte]
      exact ⟨fun hm => False.elim (hd_not (hfo.reach_sub hm)), False.elim⟩
  have hbirth_lt : ∀ q0 b0, st.births q0 = some b0 → b0 < st.realized.size := fun q0 b0 hb0 =>
    (hc.births_ok q0 b0 hb0).1
  have hold_cond : ∀ q1 d1, st.cache q1 = some d1 → !isExpandQuery q1 = true →
      (isFirstRatchetQuery firstLabels q1 = true ∨ ∃ s, ratchetSeedOf q1 = some s ∧ s ∈ st'.reachable) →
      (isFirstRatchetQuery firstLabels q1 = true ∨ ∃ s, ratchetSeedOf q1 = some s ∧ s ∈ st.reachable) := by
    intro q1 d1 hc1 hne1 hcond
    rcases hcond with hf | ⟨s, hrat, hs⟩
    · exact Or.inl hf
    · rw [hst'_reach] at hs
      split_ifs at hs
      · rcases Finset.mem_insert.mp hs with rfl | hs0
        · by_cases hf' : isFirstRatchetQuery firstLabels q1 = true
          · exact Or.inl hf'
          · have hnf' : (!isFirstRatchetQuery firstLabels q1) = true := by simp [hf']
            exact False.elim (hd_not (hfo.ratchet_in_forb q1 d1 hc1 hne1 hnf' d hrat))
        · exact Or.inr ⟨s, hrat, hs0⟩
      · exact Or.inr ⟨s, hrat, hs⟩
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro x hx
    have hx' := hx
    rw [hst'_reach] at hx'
    split_ifs at hx' with hr
    · rw [hst'_forb, ite_eq_left hr]
      rcases Finset.mem_insert.mp hx' with rfl | hx0
      · exact Finset.mem_insert_self _ _
      · exact Finset.mem_insert_of_mem (hfo.reach_sub hx0)
    · exact hforb_sub (hfo.reach_sub hx')
  · intro q' hne s ctr hexp
    rw [hcache_eq] at hne
    by_cases hqq : q' = q
    · subst hqq
      have hne_reach : (!isExpandQuery q' && (isFirstRatchetQuery firstLabels q' ||
          match ratchetSeedOf q' with | some s => s ∈ st.reachable | none => false)) = false := by
        simp [isExpandQuery, hexp]
      rw [hst'_forb, ite_eq_right (by simp [hne_reach]), hexp]
      exact Finset.mem_insert_self _ _
    · simp only [hqq, ↓reduceIte] at hne
      exact hforb_sub (hfo.expand_in_forb q' hne s ctr hexp)
  · intro q' d' hc' hne_exp hnf s hrat
    have hne_exp_b : isExpandQuery q' = false := Bool.eq_false_iff.mpr (by intro h; simp [h] at hne_exp)
    rw [hcache_eq] at hc'
    by_cases hqq : q' = q
    · subst hqq
      simp only [↓reduceIte, Option.some.injEq] at hc'
      subst hc'
      rw [hst'_forb]
      split_ifs with hr
      · have hnf' : isFirstRatchetQuery firstLabels q' = false := Bool.eq_false_iff.mpr (by
          intro ht; rw [ht] at hnf; simp at hnf)
        exact Finset.mem_insert_of_mem
          (hfo.reach_sub (by simpa [hne_exp, hnf', hrat] using hr : _ ∧ _ ∈ st.reachable).2)
      · have hexp_none : expandSeedOf q' = none := by
          cases h : expandSeedOf q' with
          | none => rfl
          | some _ => simp [isExpandQuery, h] at hne_exp_b
        simp only [hexp_none, hrat]
        exact Finset.mem_insert_self _ _
    · simp only [hqq, ↓reduceIte] at hc'
      exact hforb_sub (hfo.ratchet_in_forb q' d' hc' hne_exp hnf s hrat)
  · intro q' d' hc' hne_exp hcond
    have hne_exp_b : isExpandQuery q' = false := Bool.eq_false_iff.mpr (by intro h; simp [h] at hne_exp)
    rw [hcache_eq] at hc'
    by_cases hqq : q' = q
    · subst hqq
      simp only [↓reduceIte, Option.some.injEq] at hc'
      subst hc'
      rcases hcond with hf | ⟨s, hrat, hs⟩
      · exact hreach_q.mpr (by simp [hne_exp_b, hf])
      · rw [hst'_reach] at hs
        split_ifs at hs with hr
        · rcases Finset.mem_insert.mp hs with rfl | hs0
          · rw [hst'_reach, ite_eq_left hr]; exact Finset.mem_insert_self _ _
          · exact hreach_q.mpr (by simp [hne_exp_b, hrat, hs0])
        · exact hreach_q.mpr (by simp [hne_exp_b, hrat, hs])
    · simp only [hqq, ↓reduceIte] at hc'
      exact hreach_sub (hfo.reach_mem q' d' hc' hne_exp (hold_cond q' d' hc' hne_exp hcond))
  · intro q1 d1 hc1 hne1 hcond1 q2 hne2 hrel
    have hne1_b : isExpandQuery q1 = false := Bool.eq_false_iff.mpr (by intro h; simp [h] at hne1)
    rw [hcache_eq] at hc1 hne2
    by_cases h1 : q1 = q
    · subst h1
      simp only [↓reduceIte, Option.some.injEq] at hc1
      subst hc1
      have hd1 : d ∈ st'.reachable := by
        rcases hcond1 with hf | ⟨s, hrat, hs⟩
        · exact hreach_q.mpr (by simp [hne1_b, hf])
        · rw [hst'_reach] at hs
          split_ifs at hs with hr
          · rcases Finset.mem_insert.mp hs with rfl | hs0
            · rw [hst'_reach, ite_eq_left hr]; exact Finset.mem_insert_self _ _
            · exact hreach_q.mpr (by simp [hne1_b, hrat, hs0])
          · exact hreach_q.mpr (by simp [hne1_b, hrat, hs])
      by_cases h2 : q2 = q1
      · subst h2
        exfalso
        rcases hrel with ⟨ctr, hexp⟩ | ⟨hne_exp, hnf, hrat⟩
        · have hexp1 : isExpandQuery q2 = true := by simp [isExpandQuery, hexp]
          simp [hexp1] at hne1_b
        · have hre := hreach_q.mp hd1
          have hnf' : isFirstRatchetQuery firstLabels q2 = false := Bool.eq_false_iff.mpr (by
            intro ht; rw [ht] at hnf; simp at hnf)
          exact hd_not
            (hfo.reach_sub (by simpa [hne_exp, hnf', hrat] using hre : _ ∧ _ ∈ st.reachable).2)
      · exfalso
        simp only [h2, ↓reduceIte] at hne2
        rcases hrel with ⟨ctr, hexp⟩ | ⟨hne_exp, hnf, hrat⟩
        · exact hd_not (hfo.expand_in_forb q2 hne2 d ctr hexp)
        · cases hq2 : st.cache q2 with
          | none => exact hne2 hq2
          | some d2 => exact hd_not (hfo.ratchet_in_forb q2 d2 hq2 hne_exp hnf d hrat)
    · simp only [h1, ↓reduceIte] at hc1
      have hcond1_old := hold_cond q1 d1 hc1 hne1 hcond1
      by_cases h2 : q2 = q
      · subst h2
        have hq1_ne : st.births q1 ≠ none := fun hb => by
          rw [← hc.none_iff q1] at hb; simp [hb] at hc1
        obtain ⟨b1, hb1⟩ := Option.ne_none_iff_exists'.mp hq1_ne
        refine ⟨b1, st.realized.size, ?_, ?_, hbirth_lt q1 b1 hb1⟩
        · rwa [hbirths_eq, ite_eq_right h1]
        · rw [hbirths_eq, ite_eq_left rfl]
      · simp only [h2, ↓reduceIte] at hne2
        obtain ⟨b1, b2, hb1, hb2, hlt⟩ := hfo.order_lt q1 d1 hc1 hne1 hcond1_old q2 hne2 hrel
        exact ⟨b1, b2, by rwa [hbirths_eq, ite_eq_right h1], by rwa [hbirths_eq, ite_eq_right h2], hlt⟩

lemma detTrackedEval_invariants (B : Nat) (modLimbs : Limbs4) (firstLabels : List String)
    (tape : List Digest32) {α : Type} (oa : OracleComp Sha256ROSpec α) (st : ROTrackState)
    (hwf : WellFormedWBlock B modLimbs st) (hc : CacheTapeInv tape st)
    (hfo : st.forbHit = false → ForbOrderInv firstLabels st) :
    let st' := (detTrackedEval B modLimbs firstLabels tape oa st).2
    WellFormedWBlock B modLimbs st' ∧ CacheTapeInv tape st' ∧
      (st'.forbHit = false → ForbOrderInv firstLabels st') ∧
      (st.forbHit = true → st'.forbHit = true) := by
  induction oa using OracleComp.inductionOn generalizing st with
  | pure x =>
      exact ⟨hwf, hc, hfo, id⟩
  | query_bind q k ih =>
      dsimp only
      rw [detTrackedEval_query_bind]
      cases hq : st.cache q with
      | some v =>
          exact ih v st hwf hc hfo
      | none =>
          dsimp only
          let d := tape.getD st.realized.size default
          let st1 := roTrackStep B modLimbs firstLabels q d st
          have hwf1 := wellFormedWBlock_step B modLimbs firstLabels q d st hq hwf
          have hc1 := cacheTapeInv_step B modLimbs firstLabels tape q st hq hc
          have hfo1 : st1.forbHit = false → ForbOrderInv firstLabels st1 := fun hfh1 =>
            have hfh0 : st.forbHit = false := by
              have h := hfh1
              rw [show st1.forbHit = _ from roTrackStep_forbHit B modLimbs firstLabels q d st,
                Bool.or_eq_false_iff] at h
              exact h.1
            forbOrderInv_step B modLimbs firstLabels tape q st hq hc (hfo hfh0) hfh1
          obtain ⟨hwf2, hc2, hfo2, hmono2⟩ := ih d st1 hwf1 hc1 hfo1
          refine ⟨hwf2, hc2, hfo2, fun hfh0 => hmono2 ?_⟩
          rw [show st1.forbHit = _ from roTrackStep_forbHit B modLimbs firstLabels q d st]
          simp [hfh0]

lemma detTrackedEval_cache_births_preserved (B : Nat) (modLimbs : Limbs4)
    (firstLabels : List String) (tape : List Digest32) {α : Type}
    (oa : OracleComp Sha256ROSpec α) (st : ROTrackState) (q : ByteArray) :
    st.cache q ≠ none →
    let st' := (detTrackedEval B modLimbs firstLabels tape oa st).2
    st'.cache q = st.cache q ∧ st'.births q = st.births q := by
  induction oa using OracleComp.inductionOn generalizing st with
  | pure x => intro _; exact ⟨rfl, rfl⟩
  | query_bind q0 k ih =>
      intro hne
      dsimp only
      rw [detTrackedEval_query_bind]
      cases hq0 : st.cache q0 with
      | some v =>
          exact ih v st hne
      | none =>
          dsimp only
          have hne_q : q ≠ q0 := fun hqq => by subst hqq; exact hne hq0
          let d0 := tape.getD st.realized.size default
          have h1 : (roTrackStep B modLimbs firstLabels q0 d0 st).cache q = st.cache q := by
            rw [roTrackStep_cache]; dsimp [OracleSpec.QueryCache.cacheQuery]; simp [hne_q]
          have h2 : (roTrackStep B modLimbs firstLabels q0 d0 st).births q = st.births q := by
            rw [roTrackStep_births]; simp [Function.update, hne_q]
          have hne1 : (roTrackStep B modLimbs firstLabels q0 d0 st).cache q ≠ none := by
            rw [h1]; exact hne
          obtain ⟨hc', hb'⟩ := ih d0 (roTrackStep B modLimbs firstLabels q0 d0 st) hne1
          exact ⟨hc'.trans h1, hb'.trans h2⟩

def scanExpand (modLimbs : Limbs4) (nonZero : Bool) (ans : List Digest32) :
    Nat → List Nat → Option (Nat × List Nat)
  | 0, _ => none
  | rem + 1, j :: rest =>
      if digestAccepted modLimbs nonZero (ans.getD j default) then some (j, rest)
      else scanExpand modLimbs nonZero ans rem rest
  | _ + 1, [] => none

def scanSqueeze (modLimbs : Limbs4) (nonZero : Bool) (ans : List Digest32) :
    List Nat → Option (Nat × Nat × List Nat)
  | [] => none
  | r :: rest => do
      let (e, tail) ← scanExpand modLimbs nonZero ans transcriptSqueezeMaxAttempts rest
      pure (r, e, tail)

def scanSqueezeArrayLoop (modLimbs : Limbs4) (ans : List Digest32) :
    Nat → List Nat → Option (List Nat × List Nat)
  | 0, s => some ([], s)
  | m + 1, s => do
      let (e, tail) ← scanExpand modLimbs false ans transcriptSqueezeMaxAttempts s
      let (es, tail') ← scanSqueezeArrayLoop modLimbs ans m tail
      pure (e :: es, tail')

def scanSqueezeArray (modLimbs : Limbs4) (ans : List Digest32) (n : Nat) :
    List Nat → Option (Nat × List Nat × List Nat)
  | [] => none
  | r :: rest => do
      let (es, tail) ← scanSqueezeArrayLoop modLimbs ans n rest
      pure (r, es, tail)

def withForkLog {ι α : Type} {roSpec : OracleSpec ι} (oa : OracleComp roSpec α) :
    OracleComp roSpec (α × List ι) :=
  OracleComp.construct
    (fun x => pure (x, []))
    (fun q _ ih => liftM (roSpec.query q) >>= fun v => do
      let (y, qs) ← ih v
      pure (y, q :: qs))
    oa

lemma withForkLog_pure {ι α : Type} {roSpec : OracleSpec ι} (x : α) :
    withForkLog (roSpec := roSpec) (pure x) = pure (x, []) := rfl

lemma withForkLog_query_bind {ι α : Type} {roSpec : OracleSpec ι}
    (q : ι) (k : roSpec.Range q → OracleComp roSpec α) :
    withForkLog (liftM (roSpec.query q) >>= k) =
      (liftM (roSpec.query q) >>= fun v => do
        let (y, qs) ← withForkLog (k v)
        pure (y, q :: qs)) := rfl

lemma withForkLog_bind {ι α β : Type} {roSpec : OracleSpec ι}
    (oa : OracleComp roSpec α) (k : α → OracleComp roSpec β) :
    withForkLog (oa >>= k) =
      (do
        let (x, qs1) ← withForkLog oa
        let (y, qs2) ← withForkLog (k x)
        pure (y, qs1 ++ qs2)) := by
  induction oa using OracleComp.inductionOn with
  | pure x =>
      simp only [withForkLog_pure, pure_bind, List.nil_append, Prod.eta, bind_pure]
  | query_bind q k0 ih =>
      rw [bind_assoc, withForkLog_query_bind, withForkLog_query_bind]
      simp only [bind_assoc, pure_bind]
      refine bind_congr fun v => ?_
      rw [ih v]
      simp only [bind_assoc, pure_bind, List.cons_append]


lemma detTrackedEval_withForkLog_romSampleFromBase (B : Nat) (firstLabels : List String)
    {F : Type} (modLimbs : Limbs4) (ofCanonical : Limbs4 → F) (fallback : F)
    (nonZero : Bool) (seed : Digest32) (ctr : UInt64) (m : Nat)
    (tape : List Digest32) (st : ROTrackState) (hc : CacheTapeInv tape st) :
    ctr.toNat + m < UInt64.size →
    let res := detTrackedEval B modLimbs firstLabels tape
      (withForkLog (romSampleFromBase modLimbs ofCanonical fallback nonZero
        transcriptExpandDomainTag seed ctr m)) st
    (∀ q ∈ res.1.2, ∃ t < m,
      q = encodeExpandQueryBytes transcriptExpandDomainTag seed (ctr + UInt64.ofNat t)) ∧
    res.1.2.length ≤ m ∧
    (∀ q ∈ res.1.2, res.2.cache q ≠ none) ∧
    (∀ (st_ext : ROTrackState) (tail : List Nat),
      (∀ q ∈ res.1.2, st_ext.births q = res.2.births q ∧
        ∃ b, st_ext.births q = some b ∧ st_ext.cache q = some (tape.getD b default)) →
      let slots := res.1.2.filterMap st_ext.births
      match scanExpand modLimbs nonZero tape m (slots ++ tail) with
      | none =>
          res.1.1 = (fallback, ctr + UInt64.ofNat m) ∧
          ∀ t < m, ∃ d,
            res.2.cache (encodeExpandQueryBytes transcriptExpandDomainTag seed (ctr + UInt64.ofNat t)) =
              some d ∧ digestAccepted modLimbs nonZero d = false
      | some (j, tail') =>
          tail' = tail ∧
          ∃ (t : Nat) (_ht : t < m) (d : Digest32),
            let q_t := encodeExpandQueryBytes transcriptExpandDomainTag seed (ctr + UInt64.ofNat t)
            res.2.births q_t = some j ∧
            res.2.cache q_t = some d ∧
            tape.getD j default = d ∧
            digestAccepted modLimbs nonZero d = true ∧
            res.1.1.1 = ofCanonical (bytesTo255BitLimbs4 d.toByteArray) ∧
            res.1.1.2 = ctr + UInt64.ofNat (t + 1)) := by
  have hsz : UInt64.size = 18446744073709551616 := rfl
  have h264 : (2 : Nat) ^ 64 = 18446744073709551616 := by norm_num
  induction m generalizing ctr st with
  | zero =>
      intro _
      have hres0 : detTrackedEval B modLimbs firstLabels tape
          (withForkLog (romSampleFromBase modLimbs ofCanonical fallback nonZero
            transcriptExpandDomainTag seed ctr 0)) st =
          (((fallback, ctr), ([] : List ByteArray)), st) := rfl
      dsimp only
      rw [hres0]
      refine ⟨by simp, by simp, by simp, ?_⟩
      intro st_ext tail _
      simp [scanExpand]
  | succ m' ih =>
      intro hctr
      dsimp only
      let q0 := encodeExpandQueryBytes transcriptExpandDomainTag seed ctr
      have hctr_next : (ctr + 1).toNat + m' < UInt64.size := by
        have h1 : (ctr + 1).toNat = ctr.toNat + 1 := by
          rw [UInt64.toNat_add, UInt64.toNat_one, h264, Nat.mod_eq_of_lt (by rw [hsz] at hctr; omega)]
        omega
      have hadd_u_fn : ∀ t, t ≤ m' →
          ctr + 1 + UInt64.ofNat t = ctr + UInt64.ofNat (t + 1) := by
        intro t ht
        apply UInt64.toNat_inj.mp
        have h1 : (ctr + 1).toNat = ctr.toNat + 1 := by
          rw [UInt64.toNat_add, UInt64.toNat_one, h264, Nat.mod_eq_of_lt (by rw [hsz] at hctr; omega)]
        have ht1 : (UInt64.ofNat t).toNat = t := by
          rw [UInt64.toNat_ofNat', h264, Nat.mod_eq_of_lt (by rw [hsz] at hctr; omega)]
        have ht2 : (UInt64.ofNat (t + 1)).toNat = t + 1 := by
          rw [UInt64.toNat_ofNat', h264, Nat.mod_eq_of_lt (by rw [hsz] at hctr; omega)]
        rw [UInt64.toNat_add, h1, ht1, h264, Nat.mod_eq_of_lt (by rw [hsz] at hctr; omega),
          UInt64.toNat_add, ht2, h264, Nat.mod_eq_of_lt (by rw [hsz] at hctr; omega)]
        omega
      have hstep :
          detTrackedEval B modLimbs firstLabels tape
            (withForkLog (romSampleFromBase modLimbs ofCanonical fallback nonZero
              transcriptExpandDomainTag seed ctr (m' + 1))) st =
          detTrackedEval B modLimbs firstLabels tape
            ((liftM (Sha256ROSpec.query q0)) >>= fun d =>
              let l := bytesTo255BitLimbs4 d.toByteArray
              if Limbs4.lt l modLimbs && (!nonZero || !limbs4IsZero l) then
                pure ((ofCanonical l, ctr + 1), [q0])
              else do
                let (p, qs) ← withForkLog (romSampleFromBase modLimbs ofCanonical fallback
                  nonZero transcriptExpandDomainTag seed (ctr + 1) m')
                pure (p, q0 :: qs)) st := by
        dsimp only [romSampleFromBase]
        rw [withForkLog_query_bind]
        congr 2
        funext d
        split_ifs
        · rw [withForkLog_pure]
          rfl
        · rfl
      have hstep1 : ∃ d st1,
          st1.cache q0 = some d ∧
          (∃ b0, st1.births q0 = some b0 ∧ st1.cache q0 = some (tape.getD b0 default)) ∧
          CacheTapeInv tape st1 ∧
          detTrackedEval B modLimbs firstLabels tape
            (withForkLog (romSampleFromBase modLimbs ofCanonical fallback nonZero
              transcriptExpandDomainTag seed ctr (m' + 1))) st =
          detTrackedEval B modLimbs firstLabels tape
            (let l := bytesTo255BitLimbs4 d.toByteArray
             if Limbs4.lt l modLimbs && (!nonZero || !limbs4IsZero l) then
               pure ((ofCanonical l, ctr + 1), [q0])
             else do
               let (p, qs) ← withForkLog (romSampleFromBase modLimbs ofCanonical fallback
                 nonZero transcriptExpandDomainTag seed (ctr + 1) m')
               pure (p, q0 :: qs)) st1 := by
        rw [hstep, detTrackedEval_query_bind]
        cases hq : st.cache q0 with
        | some d =>
            have hne_b : st.births q0 ≠ none := fun hb => by
              rw [← hc.none_iff q0] at hb; simp [hb] at hq
            obtain ⟨b0, hb0⟩ := Option.ne_none_iff_exists'.mp hne_b
            have hb0_ok := hc.births_ok q0 b0 hb0
            exact ⟨d, st, hq, ⟨b0, hb0, hb0_ok.2.1⟩, hc, rfl⟩
        | none =>
            let d := tape.getD st.realized.size default
            let st1 := roTrackStep B modLimbs firstLabels q0 d st
            have hc1 : CacheTapeInv tape st1 := cacheTapeInv_step B modLimbs firstLabels tape q0 st hq hc
            have hcq0 : st1.cache q0 = some d := by
              rw [roTrackStep_cache]; dsimp [OracleSpec.QueryCache.cacheQuery]; simp
            have hbq0 : st1.births q0 = some st.realized.size := by
              rw [roTrackStep_births]; simp [Function.update]
            exact ⟨d, st1, hcq0, ⟨st.realized.size, hbq0, hcq0⟩, hc1, rfl⟩
      rcases hstep1 with ⟨d, st1, hcq0, ⟨b0, hbq0, hcb0⟩, hc1, heq⟩
      rw [heq]
      by_cases hacc : digestAccepted modLimbs nonZero d = true
      · have hcond : (Limbs4.lt (bytesTo255BitLimbs4 d.toByteArray) modLimbs &&
            (!nonZero || !limbs4IsZero (bytesTo255BitLimbs4 d.toByteArray))) = true := hacc
        simp only [hcond, ↓reduceIte, detTrackedEval_pure]
        refine ⟨?_, by simp, ?_, ?_⟩
        · intro q hq
          simp only [List.mem_singleton] at hq
          subst hq
          exact ⟨0, Nat.zero_lt_succ m', by simp [q0]⟩
        · intro q hq
          simp only [List.mem_singleton] at hq
          subst hq
          rw [hcq0]; simp
        · intro st_ext tail hst_ext
          obtain ⟨hb_ext, b', hb'_eq, hc'_eq⟩ := hst_ext q0 (by simp)
          rw [hbq0] at hb_ext
          have hb'_b0 : b' = b0 := by
            rw [hb_ext, Option.some.injEq] at hb'_eq
            exact hb'_eq.symm
          subst hb'_b0
          have hd_eq : tape.getD b' default = d := by
            rw [hcq0, Option.some.injEq] at hcb0; exact hcb0.symm
          rw [List.filterMap_cons, hb_ext]
          dsimp only []
          rw [List.filterMap_nil, List.cons_append, List.nil_append, scanExpand,
            ite_eq_left (by rw [hd_eq, hacc])]
          dsimp only []
          refine ⟨rfl, 0, Nat.zero_lt_succ m', d, ?_, ?_, hd_eq, hacc, rfl, by simp⟩
          · rw [show ctr + UInt64.ofNat 0 = ctr from by simp]; exact hbq0
          · rw [show ctr + UInt64.ofNat 0 = ctr from by simp]; exact hcq0
      · have haccf : digestAccepted modLimbs nonZero d = false := Bool.eq_false_iff.mpr hacc
        have hcond : (Limbs4.lt (bytesTo255BitLimbs4 d.toByteArray) modLimbs &&
            (!nonZero || !limbs4IsZero (bytesTo255BitLimbs4 d.toByteArray))) = false := haccf
        simp only [hcond, Bool.false_eq_true, ↓reduceIte, detTrackedEval_bind, detTrackedEval_pure]
        let res_sub := detTrackedEval B modLimbs firstLabels tape
          (withForkLog (romSampleFromBase modLimbs ofCanonical fallback nonZero
            transcriptExpandDomainTag seed (ctr + 1) m')) st1
        have hih := ih (ctr + 1) st1 hc1 hctr_next
        change (∀ q ∈ res_sub.1.2, ∃ t < m',
            q = encodeExpandQueryBytes transcriptExpandDomainTag seed ((ctr + 1) + UInt64.ofNat t)) ∧
          res_sub.1.2.length ≤ m' ∧
          (∀ q ∈ res_sub.1.2, res_sub.2.cache q ≠ none) ∧
          (∀ (st_ext : ROTrackState) (tail : List Nat),
            (∀ q ∈ res_sub.1.2, st_ext.births q = res_sub.2.births q ∧
              ∃ b, st_ext.births q = some b ∧ st_ext.cache q = some (tape.getD b default)) →
            let slots := res_sub.1.2.filterMap st_ext.births
            match scanExpand modLimbs nonZero tape m' (slots ++ tail) with
            | none =>
                res_sub.1.1 = (fallback, (ctr + 1) + UInt64.ofNat m') ∧
                ∀ t < m', ∃ d,
                  res_sub.2.cache (encodeExpandQueryBytes transcriptExpandDomainTag seed
                    ((ctr + 1) + UInt64.ofNat t)) = some d ∧
                    digestAccepted modLimbs nonZero d = false
            | some (j, tail') =>
                tail' = tail ∧
                ∃ (t : Nat) (_ht : t < m') (d : Digest32),
                  let q_t := encodeExpandQueryBytes transcriptExpandDomainTag seed
                    ((ctr + 1) + UInt64.ofNat t)
                  res_sub.2.births q_t = some j ∧
                  res_sub.2.cache q_t = some d ∧
                  tape.getD j default = d ∧
                  digestAccepted modLimbs nonZero d = true ∧
                  res_sub.1.1.1 = ofCanonical (bytesTo255BitLimbs4 d.toByteArray) ∧
                  res_sub.1.1.2 = (ctr + 1) + UInt64.ofNat (t + 1)) at hih
        rcases hih with ⟨hqs_sub, hlen_sub, hc_sub, hscan_sub⟩
        have hpres0 : res_sub.2.cache q0 = st1.cache q0 ∧ res_sub.2.births q0 = st1.births q0 :=
          detTrackedEval_cache_births_preserved B modLimbs firstLabels tape
            (withForkLog (romSampleFromBase modLimbs ofCanonical fallback nonZero
              transcriptExpandDomainTag seed (ctr + 1) m')) st1 q0 (by simp [hcq0])
        refine ⟨?_, ?_, ?_, ?_⟩
        · intro q hq
          rcases List.mem_cons.mp hq with rfl | hqm
          · exact ⟨0, Nat.zero_lt_succ m', by simp [q0]⟩
          · obtain ⟨t, ht, hqt⟩ := hqs_sub q hqm
            refine ⟨t + 1, Nat.succ_lt_succ ht, ?_⟩
            rw [hqt, hadd_u_fn t (by omega)]
        · change (q0 :: res_sub.1.2).length ≤ m' + 1
          rw [List.length_cons]
          omega
        · intro q hq
          rcases List.mem_cons.mp hq with rfl | hqm
          · rw [hpres0.1]; simp [hcq0]
          · exact hc_sub q hqm
        · intro st_ext tail hst_ext
          obtain ⟨hb_ext0, b', hb'_eq0, hc'_eq0⟩ := hst_ext q0 (List.mem_cons_self)
          have hb_ext0' : st_ext.births q0 = some b0 := hb_ext0.trans (hpres0.2.trans hbq0)
          have hd_eq0 : tape.getD b0 default = d := by
            rw [hcq0, Option.some.injEq] at hcb0; exact hcb0.symm
          have hsub_arg := hscan_sub st_ext tail (fun q hq => hst_ext q (List.mem_cons_of_mem _ hq))
          dsimp only at hsub_arg
          rw [List.filterMap_cons, hb_ext0']
          dsimp only [Option.toList]
          rw [List.cons_append]
          simp only [scanExpand, hd_eq0, haccf, Bool.false_eq_true, ↓reduceIte]
          cases hs_sub : scanExpand modLimbs nonZero tape m'
              (res_sub.1.2.filterMap st_ext.births ++ tail) with
          | none =>
              rw [hs_sub] at hsub_arg
              rcases hsub_arg with ⟨hval, hall⟩
              refine ⟨?_, ?_⟩
              · rw [hval]
                congr 1
                exact hadd_u_fn m' le_rfl
              · intro t ht
                cases t with
                | zero =>
                    refine ⟨d, ?_, haccf⟩
                    rw [show ctr + UInt64.ofNat 0 = ctr from by simp]
                    exact hpres0.1.trans hcq0
                | succ t' =>
                    obtain ⟨dt, hcdt, hadt⟩ := hall t' (Nat.lt_of_succ_lt_succ ht)
                    refine ⟨dt, ?_, hadt⟩
                    rw [← hadd_u_fn t' (by omega)]
                    exact hcdt
          | some p =>
              rcases p with ⟨j, tail'⟩
              rw [hs_sub] at hsub_arg
              rcases hsub_arg with ⟨rfl, t', ht', dt, hbt, hct, hdt, hadt, hv1, hv2⟩
              exact ⟨rfl, t' + 1, Nat.succ_lt_succ ht', dt,
                by rw [← hadd_u_fn t' (by omega)]; exact hbt,
                by rw [← hadd_u_fn t' (by omega)]; exact hct,
                hdt, hadt, hv1, by rw [hv2, hadd_u_fn (t' + 1) (by omega)]⟩

/-! ### 3.3d Part 3: Generic `ROTranscript` Fork-Log, Chain-Ordering, and `LawfulROTranscriptOps` Bridges (`private`) -/

lemma digestAccepted_false_imp_true (modLimbs : Limbs4) (nonZero : Bool) (d : Digest32) :
    digestAccepted modLimbs nonZero d = false → digestAccepted modLimbs true d = false := by
  intro h
  cases nonZero with
  | true => exact h
  | false =>
      have hlt : Limbs4.lt (bytesTo255BitLimbs4 d.toByteArray) modLimbs = false := by
        simpa [digestAccepted] using h
      simp [digestAccepted, hlt]

lemma digestWithIdx_weight_bounds (modLimbs : Limbs4) (nMod : Nat)
    (_hMod : modLimbs.toNat = nMod) (hBound : nMod < 2 ^ 255) (hPos : 1 < nMod) (nonZero : Bool) :
    let N := if nonZero then nMod - 1 else nMod
    0 < N ∧
    (Fin N → ((2 : ℝ≥0∞) / (2 ^ 256 : ℝ≥0∞)) ≤ 1 / (N : ℝ≥0∞)) ∧
    ((N : ℝ≥0∞) * ((2 : ℝ≥0∞) / (2 ^ 256 : ℝ≥0∞)) ≤ 1) := by
  intro N
  have hNpos : 0 < N := by
    dsimp only [N]
    cases nonZero <;> simp <;> omega
  have hNle : 2 * N ≤ 2 ^ 256 := by
    dsimp only [N]
    cases nonZero with
    | false => simp only [Bool.false_eq_true, ↓reduceIte]; omega
    | true => simp only [↓reduceIte]; omega
  have hN0 : (N : ℝ≥0∞) ≠ 0 := by exact_mod_cast hNpos.ne'
  have hNt : (N : ℝ≥0∞) ≠ ⊤ := by finiteness
  have hmul_le : ((N : ℝ≥0∞) * 2) ≤ (2 ^ 256 : ℝ≥0∞) := by
    exact_mod_cast (by omega : N * 2 ≤ 2 ^ 256)
  have hsum : (N : ℝ≥0∞) * ((2 : ℝ≥0∞) / (2 ^ 256 : ℝ≥0∞)) ≤ 1 := by
    rw [mul_div_assoc']
    exact ENNReal.div_le_of_le_mul (by simpa using hmul_le)
  have hc : ∀ _c : Fin N, ((2 : ℝ≥0∞) / (2 ^ 256 : ℝ≥0∞)) ≤ 1 / (N : ℝ≥0∞) := fun _ => by
    calc
      ((2 : ℝ≥0∞) / (2 ^ 256 : ℝ≥0∞))
        = (N : ℝ≥0∞)⁻¹ * ((N : ℝ≥0∞) * ((2 : ℝ≥0∞) / (2 ^ 256 : ℝ≥0∞))) := by
            rw [← mul_assoc, ENNReal.inv_mul_cancel hN0 hNt, one_mul]
      _ ≤ (N : ℝ≥0∞)⁻¹ * 1 := by gcongr
      _ = 1 / (N : ℝ≥0∞) := by rw [mul_one, one_div]
  exact ⟨hNpos, hc, hsum⟩

lemma detTrackedEval_withForkLog_ratchet (B : Nat) (modLimbs : Limbs4)
    (firstLabels : List String) (tape : List Digest32) (tr : ROTranscript) (label : String)
    (st : ROTrackState) (hc : CacheTapeInv tape st) :
    let q_r := tr.buf ++ encodeFramedHeaderBytes transcriptTagRatchet label
    let res := detTrackedEval B modLimbs firstLabels tape (withForkLog (tr.ratchet label)) st
    ∃ (seed : Digest32) (b_r : Nat),
      res.1.2 = [q_r] ∧
      res.2.births q_r = some b_r ∧
      res.2.cache q_r = some seed ∧
      tape.getD b_r default = seed ∧
      res.1.1 = (seed, ⟨transcriptRatchetDomainTag.toUTF8 ++ seed.toByteArray⟩) ∧
      (st.cache q_r = none →
        b_r = st.realized.size ∧
        res.2 = roTrackStep B modLimbs firstLabels q_r (tape.getD st.realized.size default) st) ∧
      (∀ d, st.cache q_r = some d →
        res.2 = st ∧ seed = d) := by
  intro q_r res
  dsimp only [res, ROTranscript.ratchet]
  rw [withForkLog_query_bind, detTrackedEval_query_bind]
  cases hq : st.cache q_r with
  | some d =>
      simp only [withForkLog_pure, pure_bind, detTrackedEval_pure]
      have hne : st.births q_r ≠ none := by
        intro hn; have := (hc.none_iff q_r).mpr hn; rw [this] at hq; cases hq
      obtain ⟨b_r, hbr⟩ := Option.ne_none_iff_exists'.mp hne
      have hok := hc.births_ok q_r b_r hbr
      have hd : d = tape.getD b_r default := by
        rw [hq] at hok; exact Option.some.inj hok.2.1
      refine ⟨d, b_r, rfl, hbr, hq, hd.symm, rfl, ?_, ?_⟩
      · intro h; cases h
      · intro d' hd'; exact ⟨by simp, Option.some.inj (by simpa [hq] using hd')⟩
  | none =>
      let d := tape.getD st.realized.size default
      dsimp only
      simp only [withForkLog_pure, pure_bind, detTrackedEval_pure]
      have hbr : (roTrackStep B modLimbs firstLabels q_r d st).births q_r = some st.realized.size := by
        rw [roTrackStep_births, Function.update_self]
      have hcr : (roTrackStep B modLimbs firstLabels q_r d st).cache q_r = some d := by
        rw [roTrackStep_cache]; simp [OracleSpec.QueryCache.cacheQuery]
      refine ⟨d, st.realized.size, rfl, hbr, hcr, rfl, rfl, ?_, ?_⟩
      · intro _; exact ⟨rfl, rfl⟩
      · intro _ h; cases h

lemma detTrackedEval_withForkLog_squeezeWith (B : Nat) (firstLabels : List String)
    {F : Type} (modLimbs : Limbs4) (ofCanonical : Limbs4 → F) (fallback : F)
    (nonZero : Bool) (tr : ROTranscript) (label : String)
    (tape : List Digest32) (st : ROTrackState) (hc : CacheTapeInv tape st)
    (hwf : WellFormedWBlock B modLimbs st) (hfo : st.forbHit = false → ForbOrderInv firstLabels st) :
    let q_r := tr.buf ++ encodeFramedHeaderBytes transcriptTagRatchet label
    let res := detTrackedEval B modLimbs firstLabels tape
      (withForkLog (ROTranscript.squeezeWith modLimbs ofCanonical fallback nonZero tr label)) st
    ∃ (seed : Digest32) (b_r : Nat),
      res.1.2.head? = some q_r ∧
      res.1.2.length ≤ 1 + transcriptSqueezeMaxAttempts ∧
      (∀ q ∈ res.1.2, res.2.cache q ≠ none) ∧
      res.2.births q_r = some b_r ∧
      res.2.cache q_r = some seed ∧
      tape.getD b_r default = seed ∧
      res.1.1.2 = ⟨transcriptRatchetDomainTag.toUTF8 ++ seed.toByteArray⟩ ∧
      (∀ q ∈ res.1.2, q = q_r ∨ ∃ t < transcriptSqueezeMaxAttempts,
        q = encodeExpandQueryBytes transcriptExpandDomainTag seed (UInt64.ofNat t)) ∧
      (∀ (st_ext : ROTrackState) (tail : List Nat),
        (∀ q ∈ res.1.2, st_ext.births q = res.2.births q ∧
          ∃ b, st_ext.births q = some b ∧ st_ext.cache q = some (tape.getD b default)) →
        let slots := res.1.2.filterMap st_ext.births
        match scanSqueeze modLimbs nonZero tape (slots ++ tail) with
        | none =>
            res.1.1.1 = fallback ∧
            ∀ t < transcriptSqueezeMaxAttempts, ∃ d,
              res.2.cache (encodeExpandQueryBytes transcriptExpandDomainTag seed (UInt64.ofNat t)) =
                some d ∧ digestAccepted modLimbs nonZero d = false
        | some (b_r', b_e, tail') =>
            b_r' = b_r ∧ tail' = tail ∧
            ∃ (t : Nat) (_ht : t < transcriptSqueezeMaxAttempts) (d : Digest32),
              let q_t := encodeExpandQueryBytes transcriptExpandDomainTag seed (UInt64.ofNat t)
              res.2.births q_t = some b_e ∧
              res.2.cache q_t = some d ∧
              tape.getD b_e default = d ∧
              digestAccepted modLimbs nonZero d = true ∧
              res.1.1.1 = ofCanonical (bytesTo255BitLimbs4 d.toByteArray) ∧
              (res.2.forbHit = false →
                (isFirstRatchetQuery firstLabels q_r = true ∨
                  ∃ s, ratchetSeedOf q_r = some s ∧ s ∈ res.2.reachable) →
                seed ∈ res.2.reachable ∧ b_r < b_e)) := by
  intro q_r res
  have hsz : (0 : UInt64).toNat + transcriptSqueezeMaxAttempts < UInt64.size := by
    have h0 : (0 : UInt64).toNat = 0 := rfl
    have h1 : UInt64.size = 18446744073709551616 := rfl
    have h2 : transcriptSqueezeMaxAttempts = 1024 := rfl
    omega
  have hbind1 :
      detTrackedEval B modLimbs firstLabels tape
        (withForkLog (ROTranscript.squeezeWith modLimbs ofCanonical fallback nonZero tr label)) st =
      let r1 := detTrackedEval B modLimbs firstLabels tape (withForkLog (tr.ratchet label)) st
      let r2 := detTrackedEval B modLimbs firstLabels tape
        (withForkLog (romSampleFromBase modLimbs ofCanonical fallback nonZero
          transcriptExpandDomainTag r1.1.1.1 0 transcriptSqueezeMaxAttempts)) r1.2
      (((r2.1.1.1, r1.1.1.2), r1.1.2 ++ r2.1.2), r2.2) := by
    dsimp only [ROTranscript.squeezeWith]
    rw [withForkLog_bind, detTrackedEval_bind]
    dsimp only
    rw [withForkLog_bind, detTrackedEval_bind]
    simp only [withForkLog_pure, pure_bind, List.append_nil]
    rw [detTrackedEval_bind]
    simp only [detTrackedEval_pure]
  obtain ⟨seed, b_r, hqs1, hbr1, hcr1, htr1, hres1, _, _⟩ :=
    detTrackedEval_withForkLog_ratchet B modLimbs firstLabels tape tr label st hc
  let r1 := detTrackedEval B modLimbs firstLabels tape (withForkLog (tr.ratchet label)) st
  have hinv1 := detTrackedEval_invariants B modLimbs firstLabels tape (withForkLog (tr.ratchet label)) st hwf hc hfo
  have hc1 : CacheTapeInv tape r1.2 := hinv1.2.1
  have hwf1 : WellFormedWBlock B modLimbs r1.2 := hinv1.1
  have hfo1 : r1.2.forbHit = false → ForbOrderInv firstLabels r1.2 := hinv1.2.2.1
  have hr1_seed : r1.1.1.1 = seed := by rw [hres1]
  have hr1_tr : r1.1.1.2 = ⟨transcriptRatchetDomainTag.toUTF8 ++ seed.toByteArray⟩ := by rw [hres1]
  have hexp := detTrackedEval_withForkLog_romSampleFromBase B firstLabels modLimbs ofCanonical fallback
    nonZero seed 0 transcriptSqueezeMaxAttempts tape r1.2 hc1 hsz
  dsimp only at hexp
  let r2 := detTrackedEval B modLimbs firstLabels tape
    (withForkLog (romSampleFromBase modLimbs ofCanonical fallback nonZero
      transcriptExpandDomainTag seed 0 transcriptSqueezeMaxAttempts)) r1.2
  have hres_eq : res = (((r2.1.1.1, r1.1.1.2), r1.1.2 ++ r2.1.2), r2.2) := by
    change detTrackedEval B modLimbs firstLabels tape
      (withForkLog (ROTranscript.squeezeWith modLimbs ofCanonical fallback nonZero tr label)) st = _
    rw [hbind1]
    dsimp only [r1, r2]
    rw [hr1_seed]
  have hqs_eq : res.1.2 = q_r :: r2.1.2 := by
    rw [hres_eq]; dsimp only; rw [hqs1]; rfl
  have hst_eq : res.2 = r2.2 := by rw [hres_eq]
  have hpres_r := detTrackedEval_cache_births_preserved B modLimbs firstLabels tape
    (withForkLog (romSampleFromBase modLimbs ofCanonical fallback nonZero
      transcriptExpandDomainTag seed 0 transcriptSqueezeMaxAttempts)) r1.2 q_r
    (by rw [hcr1]; simp)
  have hinv2 := detTrackedEval_invariants B modLimbs firstLabels tape
    (withForkLog (romSampleFromBase modLimbs ofCanonical fallback nonZero
      transcriptExpandDomainTag seed 0 transcriptSqueezeMaxAttempts)) r1.2 hwf1 hc1 hfo1
  refine ⟨seed, b_r, ?_, ?_, ?_, ?_, ?_, htr1, ?_, ?_, ?_⟩
  · rw [hqs_eq]; rfl
  · rw [hqs_eq, List.length_cons, Nat.add_comm]; exact Nat.add_le_add_left hexp.2.1 1
  · intro q hq
    rw [hqs_eq] at hq
    rcases List.mem_cons.mp hq with rfl | hq2
    · rw [hst_eq]; dsimp only [r2]; rw [hpres_r.1, hcr1]; simp
    · rw [hst_eq]; exact hexp.2.2.1 q hq2
  · rw [hst_eq]; dsimp only [r2]; rw [hpres_r.2]; exact hbr1
  · rw [hst_eq]; dsimp only [r2]; rw [hpres_r.1]; exact hcr1
  · rw [hres_eq]; exact hr1_tr
  · intro q hq
    rw [hqs_eq] at hq
    rcases List.mem_cons.mp hq with rfl | hq2
    · exact .inl rfl
    · obtain ⟨t, ht, hqt⟩ := hexp.1 q hq2
      refine .inr ⟨t, ht, ?_⟩
      simpa using hqt
  · intro st_ext tail hExt
    have hqr_mem : q_r ∈ res.1.2 := by rw [hqs_eq]; simp
    obtain ⟨hb_ext_r, _, _, _⟩ := hExt q_r hqr_mem
    have hbr_eq : st_ext.births q_r = some b_r := by
      rw [hb_ext_r, hst_eq]; dsimp only [r2]; rw [hpres_r.2]; exact hbr1
    have hslots : res.1.2.filterMap st_ext.births ++ tail =
        b_r :: (r2.1.2.filterMap st_ext.births ++ tail) := by
      rw [hqs_eq, List.filterMap_cons, hbr_eq]
      rfl
    have hExt2 : ∀ q ∈ r2.1.2, st_ext.births q = r2.2.births q ∧
        ∃ b, st_ext.births q = some b ∧ st_ext.cache q = some (tape.getD b default) := by
      intro q hq
      have hq' : q ∈ res.1.2 := by rw [hqs_eq]; exact List.mem_cons_of_mem _ hq
      obtain ⟨h1, h2⟩ := hExt q hq'
      rw [hst_eq] at h1
      exact ⟨h1, h2⟩
    have hscan := hexp.2.2.2 st_ext tail hExt2
    dsimp only [scanSqueeze]
    rw [hslots]
    dsimp only
    cases hs_e : scanExpand modLimbs nonZero tape transcriptSqueezeMaxAttempts
        (r2.1.2.filterMap st_ext.births ++ tail) with
    | none =>
        rw [hs_e] at hscan
        refine ⟨?_, ?_⟩
        · rw [hres_eq]; exact congrArg Prod.fst hscan.1
        · intro t ht
          obtain ⟨d, hd, ha⟩ := hscan.2 t ht
          refine ⟨d, ?_, ha⟩
          rw [hst_eq, ← UInt64.zero_add (UInt64.ofNat t)]
          exact hd
    | some p =>
        rcases p with ⟨b_e, tail'⟩
        rw [hs_e] at hscan
        rcases hscan with ⟨rfl, t, ht, d, hbt, hct, hdt, hadt, hv1, _⟩
        rw [show (0 : UInt64) + UInt64.ofNat t = UInt64.ofNat t from UInt64.zero_add _] at hbt hct
        refine ⟨rfl, rfl, t, ht, d, ?_, ?_, hdt, hadt, ?_, ?_⟩
        · rw [hst_eq]; exact hbt
        · rw [hst_eq]; exact hct
        · rw [hres_eq]; exact hv1
        · intro hfh hreach
          have hinv_f := hinv2.2.2.1 (by rwa [← hst_eq])
          have hqr_not_exp : !isExpandQuery q_r = true := by
            rcases hreach with hfr | ⟨s, hrs, _⟩
            · simp only [isFirstRatchetQuery, Bool.and_eq_true] at hfr; exact hfr.1
            · unfold ratchetSeedOf at hrs; dsimp only at hrs
              split_ifs at hrs with hcond; simp_all
          have hreach_res : isFirstRatchetQuery firstLabels q_r = true ∨
              ∃ s, ratchetSeedOf q_r = some s ∧ s ∈ r2.2.reachable := by
            simpa [hst_eq] using hreach
          have hseed_reach : seed ∈ res.2.reachable := by
            rw [hst_eq]
            apply hinv_f.reach_mem q_r seed
            · rw [hpres_r.1]; exact hcr1
            · exact hqr_not_exp
            · exact hreach_res
          have hord := hinv_f.order_lt q_r seed
            (by rw [hpres_r.1]; exact hcr1)
            hqr_not_exp hreach_res
            (encodeExpandQueryBytes transcriptExpandDomainTag seed (UInt64.ofNat t))
            (by rw [hct]; simp)
            (.inl ⟨UInt64.ofNat t, expandSeedOf_encodeExpandQueryBytes _ _⟩)
          obtain ⟨b1, b2, hb1, hb2, hlt⟩ := hord
          have hb1' : b1 = b_r := by
            have : some b1 = some b_r := by
              rw [← hb1, hpres_r.2, hbr1]
            exact Option.some.inj this
          have hb2' : b2 = b_e := by
            have : some b2 = some b_e := by
              rw [← hb2, hbt]
            exact Option.some.inj this
          exact ⟨hseed_reach, hb1' ▸ hb2' ▸ hlt⟩

lemma isExpandQuery_false_of_size_lt {q : ByteArray} (hq : 68 < q.size) :
    isExpandQuery q = false := by
  unfold isExpandQuery expandSeedOf
  dsimp only
  have hexp : transcriptExpandDomainTag.toUTF8.size = 28 := expandTag_size
  split_ifs with hcond
  · simp only [Bool.and_eq_true, beq_iff_eq] at hcond; omega
  · rfl

lemma one_le_wBlock_of_missed_1024 (modLimbs : Limbs4) (nonZero : Bool)
    (st : ROTrackState) (hwf : WellFormedWBlock 512 modLimbs st)
    (seed : Digest32) (ctr0 : UInt64) (hbound : ctr0.toNat + 1024 < UInt64.size)
    (hmiss : ∀ t < 1024, ∃ d,
      st.cache (encodeExpandQueryBytes transcriptExpandDomainTag seed (ctr0 + UInt64.ofNat t)) =
        some d ∧ digestAccepted modLimbs nonZero d = false) :
    1 ≤ wBlock 512 st := by
  have h264 : (2 : Nat) ^ 64 = 18446744073709551616 := by norm_num
  have hsz : UInt64.size = 18446744073709551616 := rfl
  let b := (ctr0.toNat + 511) / 512
  have hb_ge : ctr0.toNat ≤ b * 512 := by omega
  have hb_lt : b * 512 + 512 ≤ ctr0.toNat + 1024 := by omega
  have hbound_b : b * 512 + 512 ≤ UInt64.size := by omega
  refine one_le_wBlock_of_block_all_missed 512 (by omega) modLimbs st hwf seed b hbound_b fun i => ?_
  let t := b * 512 + i.val - ctr0.toNat
  have ht : t < 1024 := by have := i.isLt; omega
  obtain ⟨d, hcd, had⟩ := hmiss t ht
  have heq : ctr0 + UInt64.ofNat t = UInt64.ofNat (b * 512 + i.val) := by
    apply UInt64.toNat_inj.mp
    have ht_lt : t < 18446744073709551616 := by rw [hsz] at hbound; omega
    have hbi_lt : b * 512 + i.val < 18446744073709551616 := by
      have := i.isLt; rw [hsz] at hbound; omega
    have hctr_lt : ctr0.toNat + t < 18446744073709551616 := by rw [hsz] at hbound; omega
    rw [UInt64.toNat_add, UInt64.toNat_ofNat', UInt64.toNat_ofNat', h264,
      Nat.mod_eq_of_lt ht_lt, Nat.mod_eq_of_lt hctr_lt, Nat.mod_eq_of_lt hbi_lt]
    omega
  rw [← heq]
  exact ⟨d, hcd, digestAccepted_false_imp_true modLimbs nonZero d had⟩

lemma detTrackedEval_withForkLog_squeezeWith_cached (B : Nat) (firstLabels : List String)
    {F : Type} (modLimbs : Limbs4) (ofCanonical : Limbs4 → F) (fallback : F)
    (nonZero : Bool) (tr : ROTranscript) (label : String)
    (tape : List Digest32) (st : ROTrackState) (_hc : CacheTapeInv tape st)
    (seed : Digest32) (hqr : st.cache (tr.buf ++ encodeFramedHeaderBytes transcriptTagRatchet label) = some seed)
    (t0 : Nat) (ht0 : t0 < transcriptSqueezeMaxAttempts)
    (hpre : ∀ t < t0, ∃ d,
      st.cache (encodeExpandQueryBytes transcriptExpandDomainTag seed (UInt64.ofNat t)) = some d ∧
      digestAccepted modLimbs nonZero d = false)
    (d0 : Digest32)
    (hd0 : st.cache (encodeExpandQueryBytes transcriptExpandDomainTag seed (UInt64.ofNat t0)) = some d0)
    (hacc0 : digestAccepted modLimbs nonZero d0 = true) :
    let res := detTrackedEval B modLimbs firstLabels tape
      (withForkLog (ROTranscript.squeezeWith modLimbs ofCanonical fallback nonZero tr label)) st
    res.2 = st ∧
    res.1.1 = (ofCanonical (bytesTo255BitLimbs4 d0.toByteArray),
      ⟨transcriptRatchetDomainTag.toUTF8 ++ seed.toByteArray⟩) := by
  have h264 : (2 : Nat) ^ 64 = 18446744073709551616 := by norm_num
  have htr1 :
      detTrackedEval B modLimbs firstLabels tape (withForkLog (tr.ratchet label)) st =
      (((seed, ⟨transcriptRatchetDomainTag.toUTF8 ++ seed.toByteArray⟩),
        [tr.buf ++ encodeFramedHeaderBytes transcriptTagRatchet label]), st) := by
    dsimp only [ROTranscript.ratchet]
    rw [withForkLog_query_bind, detTrackedEval_query_bind, hqr]
    simp only [withForkLog_pure, pure_bind, detTrackedEval_pure]
  have hexp_loop : ∀ (k : Nat) (hk : k ≤ t0),
      detTrackedEval B modLimbs firstLabels tape
        (withForkLog (romSampleFromBase modLimbs ofCanonical fallback nonZero
          transcriptExpandDomainTag seed (UInt64.ofNat k) (transcriptSqueezeMaxAttempts - k))) st =
      (((ofCanonical (bytesTo255BitLimbs4 d0.toByteArray), UInt64.ofNat (t0 + 1)),
        List.ofFn fun i : Fin (t0 - k + 1) =>
          encodeExpandQueryBytes transcriptExpandDomainTag seed (UInt64.ofNat (k + i.val))), st) := by
    intro k hk
    induction hdiff : t0 - k generalizing k with
    | zero =>
        have hkeq : k = t0 := by omega
        subst hkeq
        have hpos : 0 < transcriptSqueezeMaxAttempts - k := by
          have : transcriptSqueezeMaxAttempts = 1024 := rfl; omega
        obtain ⟨rem, hrem_eq⟩ := Nat.exists_eq_succ_of_ne_zero hpos.ne'
        rw [hrem_eq]
        dsimp only [romSampleFromBase]
        rw [withForkLog_query_bind, detTrackedEval_query_bind, hd0]
        have hcond : (Limbs4.lt (bytesTo255BitLimbs4 d0.toByteArray) modLimbs &&
            (!nonZero || !limbs4IsZero (bytesTo255BitLimbs4 d0.toByteArray))) = true := by
          simpa [digestAccepted] using hacc0
        simp only [hcond, ↓reduceIte]
        have hadd1 : UInt64.ofNat k + 1 = UInt64.ofNat (k + 1) := by
          apply UInt64.toNat_inj.mp
          have hk0 : k < 18446744073709551616 := by
            have : transcriptSqueezeMaxAttempts = 1024 := rfl; omega
          have hk1 : k + 1 < 18446744073709551616 := by
            have : transcriptSqueezeMaxAttempts = 1024 := rfl; omega
          rw [UInt64.toNat_add, UInt64.toNat_one, UInt64.toNat_ofNat', UInt64.toNat_ofNat', h264,
            Nat.mod_eq_of_lt hk0, Nat.mod_eq_of_lt hk1]
        rw [withForkLog_pure, pure_bind, detTrackedEval_pure, hadd1]
        simp
    | succ d ih =>
        have hlt : k < t0 := by omega
        have hpos : 0 < transcriptSqueezeMaxAttempts - k := by
          have : transcriptSqueezeMaxAttempts = 1024 := rfl; omega
        obtain ⟨rem, hrem_eq⟩ := Nat.exists_eq_succ_of_ne_zero hpos.ne'
        rw [hrem_eq]
        dsimp only [romSampleFromBase]
        obtain ⟨dk, hcdk, hadk⟩ := hpre k hlt
        rw [withForkLog_query_bind, detTrackedEval_query_bind, hcdk]
        have hcond : (Limbs4.lt (bytesTo255BitLimbs4 dk.toByteArray) modLimbs &&
            (!nonZero || !limbs4IsZero (bytesTo255BitLimbs4 dk.toByteArray))) = false := by
          simpa [digestAccepted] using hadk
        simp only [hcond, Bool.false_eq_true, ↓reduceIte]
        have hadd1 : UInt64.ofNat k + 1 = UInt64.ofNat (k + 1) := by
          apply UInt64.toNat_inj.mp
          have hk0 : k < 18446744073709551616 := by
            have : transcriptSqueezeMaxAttempts = 1024 := rfl; omega
          have hk1 : k + 1 < 18446744073709551616 := by
            have : transcriptSqueezeMaxAttempts = 1024 := rfl; omega
          rw [UInt64.toNat_add, UInt64.toNat_one, UInt64.toNat_ofNat', UInt64.toNat_ofNat', h264,
            Nat.mod_eq_of_lt hk0, Nat.mod_eq_of_lt hk1]
        have hsub : rem = transcriptSqueezeMaxAttempts - (k + 1) := by omega
        rw [hadd1, hsub]
        have hih := ih (k + 1) (by omega) (by omega)
        rw [detTrackedEval_bind, hih, detTrackedEval_pure]
        refine congrArg (fun l => (((ofCanonical (bytesTo255BitLimbs4 d0.toByteArray),
          UInt64.ofNat (t0 + 1)), l), st)) ?_
        apply List.ext_getElem
        · simp [List.length_ofFn]
        · intro i _ _
          cases i with
          | zero => simp
          | succ i' =>
              simp only [List.getElem_cons_succ, List.getElem_ofFn]
              exact congrArg (fun n => encodeExpandQueryBytes transcriptExpandDomainTag seed (UInt64.ofNat n)) (by omega)
  dsimp only [ROTranscript.squeezeWith]
  rw [withForkLog_bind, detTrackedEval_bind, htr1]
  dsimp only
  rw [withForkLog_bind, detTrackedEval_bind]
  dsimp only
  rw [detTrackedEval_bind]
  have hexp0 := hexp_loop 0 (Nat.zero_le t0)
  simp only [Nat.sub_zero, show (UInt64.ofNat 0 : UInt64) = (0 : UInt64) from rfl] at hexp0
  rw [hexp0]
  simp only [withForkLog_pure, pure_bind, detTrackedEval_pure, List.append_nil]
  exact ⟨by simp, by simp⟩

lemma scanSqueezeArrayLoop_step_snoc (modLimbs : Limbs4) (ans : List Digest32) :
    ∀ (m : Nat) (s : List Nat),
      scanSqueezeArrayLoop modLimbs ans (m + 1) s =
        match scanSqueezeArrayLoop modLimbs ans m s with
        | none => none
        | some (es, t1) => do
            let (e_last, t2) ← scanExpand modLimbs false ans transcriptSqueezeMaxAttempts t1
            pure (es ++ [e_last], t2)
  | 0, s => by
      dsimp only [scanSqueezeArrayLoop]
      cases scanExpand modLimbs false ans transcriptSqueezeMaxAttempts s <;> rfl
  | m + 1, s => by
      have ih := scanSqueezeArrayLoop_step_snoc modLimbs ans m
      change (do
        let (e, tail) ← scanExpand modLimbs false ans transcriptSqueezeMaxAttempts s
        let (es, tail') ← scanSqueezeArrayLoop modLimbs ans (m + 1) tail
        pure (e :: es, tail')) =
        match (do
          let (e, tail) ← scanExpand modLimbs false ans transcriptSqueezeMaxAttempts s
          let (es, tail') ← scanSqueezeArrayLoop modLimbs ans m tail
          pure (e :: es, tail')) with
        | none => none
        | some (es, t1) => do
            let (e_last, t2) ← scanExpand modLimbs false ans transcriptSqueezeMaxAttempts t1
            pure (es ++ [e_last], t2)
      cases hs : scanExpand modLimbs false ans transcriptSqueezeMaxAttempts s with
      | none => rfl
      | some p =>
          rcases p with ⟨e, tail⟩
          simp only [Option.bind_eq_bind, Option.bind_some]
          rw [ih tail]
          cases hloop : scanSqueezeArrayLoop modLimbs ans m tail with
          | none => simp
          | some q =>
              rcases q with ⟨es, t1⟩
              cases h2 : scanExpand modLimbs false ans transcriptSqueezeMaxAttempts t1 <;>
                simp [h2]

lemma detTrackedEval_withForkLog_squeezeArrayLoop (B : Nat) (firstLabels : List String)
    {F : Type} (modLimbs : Limbs4) (ofCanonical : Limbs4 → F) (fallback : F)
    (seed : Digest32) (initCtr : UInt64) (n : Nat)
    (tape : List Digest32) (st : ROTrackState)
    (hwf : WellFormedWBlock B modLimbs st) (hc : CacheTapeInv tape st)
    (hfo : st.forbHit = false → ForbOrderInv firstLabels st) :
    initCtr.toNat + n * transcriptSqueezeMaxAttempts < UInt64.size →
    let res := detTrackedEval B modLimbs firstLabels tape
      (withForkLog (romSampleArrayFromBase modLimbs ofCanonical fallback
        transcriptExpandDomainTag seed initCtr n)) st
    res.1.1.1.size = n ∧
      initCtr.toNat ≤ res.1.1.2.toNat ∧
      res.1.1.2.toNat ≤ initCtr.toNat + n * transcriptSqueezeMaxAttempts ∧
      res.1.2.length ≤ n * transcriptSqueezeMaxAttempts ∧
      (∀ q ∈ res.1.2, ∃ ctr : UInt64,
        initCtr.toNat ≤ ctr.toNat ∧ ctr.toNat < initCtr.toNat + n * transcriptSqueezeMaxAttempts ∧
        q = encodeExpandQueryBytes transcriptExpandDomainTag seed ctr) ∧
      (∀ q ∈ res.1.2, res.2.cache q ≠ none) ∧
      (∀ (st_ext : ROTrackState) (tail : List Nat),
        (∀ q ∈ res.1.2, st_ext.births q = res.2.births q ∧
          ∃ b, st_ext.births q = some b ∧ st_ext.cache q = some (tape.getD b default)) →
        let slots := res.1.2.filterMap st_ext.births
        match scanSqueezeArrayLoop modLimbs tape n (slots ++ tail) with
        | none =>
            ∃ (ctr_fail : UInt64),
              initCtr.toNat ≤ ctr_fail.toNat ∧
              ctr_fail.toNat + transcriptSqueezeMaxAttempts ≤ initCtr.toNat + n * transcriptSqueezeMaxAttempts ∧
              ∀ t < transcriptSqueezeMaxAttempts, ∃ d,
                res.2.cache (encodeExpandQueryBytes transcriptExpandDomainTag seed (ctr_fail + UInt64.ofNat t)) =
                  some d ∧ digestAccepted modLimbs false d = false
        | some (es, tail') =>
            es.length = n ∧ tail' = tail ∧
            ∀ i : Fin n, ∃ (t : Nat) (_ht : t < transcriptSqueezeMaxAttempts) (ctr_i : UInt64) (d : Digest32) (b_i : Nat),
              initCtr.toNat ≤ ctr_i.toNat ∧
              ctr_i.toNat + t < initCtr.toNat + n * transcriptSqueezeMaxAttempts ∧
              let q_i := encodeExpandQueryBytes transcriptExpandDomainTag seed (ctr_i + UInt64.ofNat t)
              es[i.val]? = some b_i ∧
              res.2.births q_i = some b_i ∧
              res.2.cache q_i = some d ∧
              tape.getD b_i default = d ∧
              digestAccepted modLimbs false d = true ∧
              res.1.1.1[i.val]? = some (ofCanonical (bytesTo255BitLimbs4 d.toByteArray))) := by
  have h264 : (2 : Nat) ^ 64 = 18446744073709551616 := by norm_num
  have hsz_u : UInt64.size = 18446744073709551616 := rfl
  induction n with
  | zero =>
      intro hn
      have hres0 : detTrackedEval B modLimbs firstLabels tape
          (withForkLog (romSampleArrayFromBase modLimbs ofCanonical fallback
            transcriptExpandDomainTag seed initCtr 0)) st =
          (((#[] , initCtr), ([] : List ByteArray)), st) := rfl
      dsimp only
      rw [hres0]
      refine ⟨rfl, le_rfl, Nat.le_add_right _ _, by simp, by simp, by simp, fun st_ext tail _ => ?_⟩
      simp only [scanSqueezeArrayLoop]
      exact ⟨rfl, rfl, fun i => Fin.elim0 i⟩
  | succ m ih =>
      intro hn
      have hmul : (m + 1) * transcriptSqueezeMaxAttempts =
          m * transcriptSqueezeMaxAttempts + transcriptSqueezeMaxAttempts := Nat.succ_mul _ _
      have hm_lt : initCtr.toNat + m * transcriptSqueezeMaxAttempts < UInt64.size := by
        have : 1 ≤ transcriptSqueezeMaxAttempts := by decide
        omega
      obtain ⟨hsz1, hctr1_ge, hctr1_le, hlen1, hqs1, hcache1, hscan1⟩ := ih hm_lt
      let r1 := detTrackedEval B modLimbs firstLabels tape
        (withForkLog (romSampleArrayFromBase modLimbs ofCanonical fallback
          transcriptExpandDomainTag seed initCtr m)) st
      change initCtr.toNat ≤ r1.1.1.2.toNat at hctr1_ge
      change r1.1.1.2.toNat ≤ initCtr.toNat + m * transcriptSqueezeMaxAttempts at hctr1_le
      have hinv1 := detTrackedEval_invariants B modLimbs firstLabels tape
        (withForkLog (romSampleArrayFromBase modLimbs ofCanonical fallback
          transcriptExpandDomainTag seed initCtr m)) st hwf hc hfo
      have hc1 : CacheTapeInv tape r1.2 := hinv1.2.1
      have hctr_last : r1.1.1.2.toNat + transcriptSqueezeMaxAttempts < UInt64.size := by omega
      have hexp :=
        detTrackedEval_withForkLog_romSampleFromBase B firstLabels modLimbs ofCanonical fallback
          false seed r1.1.1.2 transcriptSqueezeMaxAttempts tape r1.2 hc1 hctr_last
      dsimp only at hexp
      let r2 := detTrackedEval B modLimbs firstLabels tape
        (withForkLog (romSampleFromBase modLimbs ofCanonical fallback false
          transcriptExpandDomainTag seed r1.1.1.2 transcriptSqueezeMaxAttempts)) r1.2
      have hbind_eq :
          detTrackedEval B modLimbs firstLabels tape
            (withForkLog (romSampleArrayFromBase modLimbs ofCanonical fallback
              transcriptExpandDomainTag seed initCtr (m + 1))) st =
          (((r1.1.1.1.push r2.1.1.1, r2.1.1.2), r1.1.2 ++ r2.1.2), r2.2) := by
        dsimp only [romSampleArrayFromBase]
        rw [withForkLog_bind, detTrackedEval_bind]
        dsimp only [r1]
        rw [withForkLog_bind, detTrackedEval_bind]
        simp only [withForkLog_pure, pure_bind, List.append_nil]
        rw [detTrackedEval_bind]
        simp only [detTrackedEval_pure]
        rfl
      change r1.1.1.1.size = m at hsz1
      have hsz_res : (r1.1.1.1.push r2.1.1.1).size = m + 1 := by simp [hsz1]
      have hlen_res : (r1.1.2 ++ r2.1.2).length ≤ (m + 1) * transcriptSqueezeMaxAttempts := by
        rw [List.length_append, hmul]; exact Nat.add_le_add hlen1 hexp.2.1
      have hpres : ∀ q ∈ r1.1.2, r2.2.cache q = r1.2.cache q ∧ r2.2.births q = r1.2.births q := fun q hq =>
        detTrackedEval_cache_births_preserved B modLimbs firstLabels tape _ r1.2 q (hcache1 q hq)
      have hctr_res_bounds :
          initCtr.toNat ≤ r2.1.1.2.toNat ∧
          r2.1.1.2.toNat ≤ initCtr.toNat + (m + 1) * transcriptSqueezeMaxAttempts := by
        have hr1_lt : r1.1.1.2.toNat + transcriptSqueezeMaxAttempts < 18446744073709551616 := by
          rw [← hsz_u]; exact hctr_last
        have hinv2 := detTrackedEval_invariants B modLimbs firstLabels tape
          (withForkLog (romSampleFromBase modLimbs ofCanonical fallback false
            transcriptExpandDomainTag seed r1.1.1.2 transcriptSqueezeMaxAttempts))
          r1.2 hinv1.1 hc1 hinv1.2.2.1
        have hExt_self : ∀ q ∈ r2.1.2, r2.2.births q = r2.2.births q ∧
            ∃ b, r2.2.births q = some b ∧ r2.2.cache q = some (tape.getD b default) := fun q hq => by
          have hne : r2.2.cache q ≠ none := hexp.2.2.1 q hq
          have hne_b : r2.2.births q ≠ none := by
            intro hn'; exact absurd ((hinv2.2.1.none_iff q).mpr hn') hne
          obtain ⟨b, hb⟩ := Option.ne_none_iff_exists'.mp hne_b
          exact ⟨rfl, b, hb, (hinv2.2.1.births_ok q b hb).2.1⟩
        have hscan2 := hexp.2.2.2 r2.2 [] hExt_self
        simp only [List.append_nil] at hscan2
        cases hs2 : scanExpand modLimbs false tape transcriptSqueezeMaxAttempts
            (r2.1.2.filterMap r2.2.births) with
        | none =>
            rw [hs2] at hscan2
            have h2 := congrArg Prod.snd hscan2.1
            change r2.1.1.2 = r1.1.1.2 + UInt64.ofNat transcriptSqueezeMaxAttempts at h2
            have hmod : (r1.1.1.2 + UInt64.ofNat transcriptSqueezeMaxAttempts).toNat =
                r1.1.1.2.toNat + transcriptSqueezeMaxAttempts := by
              have ht1024 : transcriptSqueezeMaxAttempts < 18446744073709551616 := by
                have : transcriptSqueezeMaxAttempts = 1024 := rfl; omega
              rw [UInt64.toNat_add, UInt64.toNat_ofNat', h264, Nat.mod_eq_of_lt ht1024,
                Nat.mod_eq_of_lt hr1_lt]
            rw [h2, hmod]
            omega
        | some p =>
            rcases p with ⟨b2, t2⟩
            rw [hs2] at hscan2
            rcases hscan2 with ⟨_, t, ht, _, _, _, _, _, _, hr2⟩
            change r2.1.1.2 = r1.1.1.2 + UInt64.ofNat (t + 1) at hr2
            have hmod : (r1.1.1.2 + UInt64.ofNat (t + 1)).toNat = r1.1.1.2.toNat + (t + 1) := by
              have ht1 : t + 1 < 18446744073709551616 := by omega
              have hsum1 : r1.1.1.2.toNat + (t + 1) < 18446744073709551616 := by omega
              rw [UInt64.toNat_add, UInt64.toNat_ofNat', h264, Nat.mod_eq_of_lt ht1, Nat.mod_eq_of_lt hsum1]
            rw [hr2, hmod]
            omega
      dsimp only
      rw [hbind_eq]
      dsimp only
      refine ⟨hsz_res, hctr_res_bounds.1, hctr_res_bounds.2, hlen_res, ?_, ?_, ?_⟩
      · intro q hq
        rcases List.mem_append.mp hq with h1 | h2
        · obtain ⟨ctr, hc_ge, hc_lt, hqeq⟩ := hqs1 q h1
          exact ⟨ctr, hc_ge, by omega, hqeq⟩
        · obtain ⟨t, ht, hqt⟩ := hexp.1 q h2
          have hadd_lt : r1.1.1.2.toNat + t < 18446744073709551616 := by rw [← hsz_u]; omega
          have hsum_eq : (r1.1.1.2 + UInt64.ofNat t).toNat = r1.1.1.2.toNat + t := by
            have ht_u : t < 18446744073709551616 := by omega
            rw [UInt64.toNat_add, UInt64.toNat_ofNat', h264, Nat.mod_eq_of_lt ht_u, Nat.mod_eq_of_lt hadd_lt]
          exact ⟨r1.1.1.2 + UInt64.ofNat t, by omega, by omega, hqt⟩
      · intro q hq
        rcases List.mem_append.mp hq with h1 | h2
        · rw [(hpres q h1).1]; exact hcache1 q h1
        · exact hexp.2.2.1 q h2
      · intro st_ext tail hExt
        have hExt1 : ∀ q ∈ r1.1.2, st_ext.births q = r1.2.births q ∧
            ∃ b, st_ext.births q = some b ∧ st_ext.cache q = some (tape.getD b default) := fun q hq => by
          obtain ⟨hb, b, hbb, hcb⟩ := hExt q (List.mem_append_left _ hq)
          exact ⟨hb.trans (hpres q hq).2, b, hbb, hcb⟩
        have hExt2 : ∀ q ∈ r2.1.2, st_ext.births q = r2.2.births q ∧
            ∃ b, st_ext.births q = some b ∧ st_ext.cache q = some (tape.getD b default) := fun q hq =>
          hExt q (List.mem_append_right _ hq)
        have hslots : (r1.1.2 ++ r2.1.2).filterMap st_ext.births ++ tail =
            r1.1.2.filterMap st_ext.births ++ (r2.1.2.filterMap st_ext.births ++ tail) := by
          rw [List.filterMap_append, List.append_assoc]
        rw [hslots, scanSqueezeArrayLoop_step_snoc]
        have h1 := hscan1 st_ext (r2.1.2.filterMap st_ext.births ++ tail) hExt1
        dsimp only at h1
        cases hs1 : scanSqueezeArrayLoop modLimbs tape m
            (r1.1.2.filterMap st_ext.births ++ (r2.1.2.filterMap st_ext.births ++ tail)) with
        | none =>
            dsimp only [r1, r2] at hs1
            rw [hs1] at h1
            obtain ⟨ctr_f, hcf_ge, hcf_lt, hmiss⟩ := h1
            refine ⟨ctr_f, hcf_ge, by omega, fun t ht => ?_⟩
            obtain ⟨d, hcd, had⟩ := hmiss t ht
            have hpres_f := detTrackedEval_cache_births_preserved B modLimbs firstLabels tape
              (withForkLog (romSampleFromBase modLimbs ofCanonical fallback false
                transcriptExpandDomainTag seed r1.1.1.2 transcriptSqueezeMaxAttempts)) r1.2
              (encodeExpandQueryBytes transcriptExpandDomainTag seed (ctr_f + UInt64.ofNat t))
              (by rw [hcd]; simp)
            rw [hpres_f.1]
            exact ⟨d, hcd, had⟩
        | some p1 =>
            rcases p1 with ⟨es, t1⟩
            dsimp only [r1, r2] at hs1
            rw [hs1] at h1
            rcases h1 with ⟨hes, rfl, hitems⟩
            have h2 := hexp.2.2.2 st_ext tail hExt2
            dsimp only at h2 ⊢
            cases hs2 : scanExpand modLimbs false tape transcriptSqueezeMaxAttempts
                (r2.1.2.filterMap st_ext.births ++ tail) with
            | none =>
                dsimp only [r2] at hs2
                rw [hs2] at h2
                refine ⟨r1.1.1.2, hctr1_ge, by omega, fun t ht => h2.2 t ht⟩
            | some p2 =>
                rcases p2 with ⟨e_last, tail'⟩
                dsimp only [r2] at hs2
                rw [hs2] at h2
                rcases h2 with ⟨rfl, t_last, ht_last, d_last, hbt_last, hct_last, hdt_last, hadt_last, hv1_last, _⟩
                have hes_snoc : (es ++ [e_last]).length = m + 1 := by simp [hes]
                refine ⟨hes_snoc, rfl, fun i => ?_⟩
                by_cases him : i.val < m
                · obtain ⟨t, ht, ctr_i, d, b_i, hci_ge, hci_lt, hbi_get, hbi, hci, hdi, hadi, hvi⟩ :=
                    hitems ⟨i.val, him⟩
                  have hne_c : r1.2.cache (encodeExpandQueryBytes transcriptExpandDomainTag seed
                      (ctr_i + UInt64.ofNat t)) ≠ none := by rw [hci]; simp
                  have hpres_i := detTrackedEval_cache_births_preserved B modLimbs firstLabels tape
                    (withForkLog (romSampleFromBase modLimbs ofCanonical fallback false
                      transcriptExpandDomainTag seed r1.1.1.2 transcriptSqueezeMaxAttempts)) r1.2
                    (encodeExpandQueryBytes transcriptExpandDomainTag seed (ctr_i + UInt64.ofNat t)) hne_c
                  have hget_es : (es ++ [e_last])[i.val]? = some b_i := by
                    rw [List.getElem?_append_left (hes ▸ him)]; exact hbi_get
                  have hget_arr : (r1.1.1.1.push r2.1.1.1)[i.val]? =
                      some (ofCanonical (bytesTo255BitLimbs4 d.toByteArray)) := by
                    simp only [Array.getElem?_push, hsz1, Nat.ne_of_lt him, ↓reduceIte]; exact hvi
                  refine ⟨t, ht, ctr_i, d, b_i, hci_ge, by omega, hget_es, ?_, ?_, hdi, hadi, hget_arr⟩
                  · rw [hpres_i.2]; exact hbi
                  · rw [hpres_i.1]; exact hci
                · have him_eq : i.val = m := by omega
                  have hget_es : (es ++ [e_last])[i.val]? = some e_last := by
                    rw [him_eq, ← hes, List.getElem?_append_right le_rfl, Nat.sub_self]; rfl
                  have hget_arr : (r1.1.1.1.push r2.1.1.1)[i.val]? =
                      some (ofCanonical (bytesTo255BitLimbs4 d_last.toByteArray)) := by
                    simp only [him_eq, Array.getElem?_push, hsz1, ↓reduceIte,
                      Option.some.injEq]
                    dsimp only [r2]; exact hv1_last
                  have hsum_lt : r1.1.1.2.toNat + t_last < initCtr.toNat + (m + 1) * transcriptSqueezeMaxAttempts := by
                    omega
                  refine ⟨t_last, ht_last, r1.1.1.2, d_last, e_last, hctr1_ge, hsum_lt, hget_es,
                    hbt_last, hct_last, hdt_last, hadt_last, hget_arr⟩

lemma detTrackedEval_withForkLog_squeezeArrayWith (B : Nat) (firstLabels : List String)
    {F : Type} (modLimbs : Limbs4) (ofCanonical : Limbs4 → F) (fallback : F)
    (tr : ROTranscript) (label : String) (n : Nat)
    (tape : List Digest32) (st : ROTrackState)
    (hwf : WellFormedWBlock B modLimbs st) (hc : CacheTapeInv tape st)
    (hfo : st.forbHit = false → ForbOrderInv firstLabels st) :
    n * transcriptSqueezeMaxAttempts < UInt64.size →
    let q_r := tr.buf ++ encodeFramedHeaderBytes transcriptTagRatchet label
    let res := detTrackedEval B modLimbs firstLabels tape
      (withForkLog (ROTranscript.squeezeArrayWith modLimbs ofCanonical fallback tr label n)) st
    ∃ (seed : Digest32) (b_r : Nat),
      res.1.1.1.size = n ∧
      res.1.2.head? = some q_r ∧
      res.1.2.length ≤ 1 + n * transcriptSqueezeMaxAttempts ∧
      (∀ q ∈ res.1.2, res.2.cache q ≠ none) ∧
      res.2.births q_r = some b_r ∧
      res.2.cache q_r = some seed ∧
      tape.getD b_r default = seed ∧
      res.1.1.2 = ⟨transcriptRatchetDomainTag.toUTF8 ++ seed.toByteArray⟩ ∧
      (∀ (st_ext : ROTrackState) (tail : List Nat),
        (∀ q ∈ res.1.2, st_ext.births q = res.2.births q ∧
          ∃ b, st_ext.births q = some b ∧ st_ext.cache q = some (tape.getD b default)) →
        let slots := res.1.2.filterMap st_ext.births
        match scanSqueezeArray modLimbs tape n (slots ++ tail) with
        | none =>
            ∃ (ctr_fail : UInt64),
              ctr_fail.toNat + transcriptSqueezeMaxAttempts ≤ n * transcriptSqueezeMaxAttempts ∧
              ∀ t < transcriptSqueezeMaxAttempts, ∃ d,
                res.2.cache (encodeExpandQueryBytes transcriptExpandDomainTag seed (ctr_fail + UInt64.ofNat t)) =
                  some d ∧ digestAccepted modLimbs false d = false
        | some (b_r', es, tail') =>
            b_r' = b_r ∧ es.length = n ∧ tail' = tail ∧
            ∀ i : Fin n, ∃ (t : Nat) (_ht : t < transcriptSqueezeMaxAttempts) (ctr_i : UInt64) (d : Digest32) (b_i : Nat),
              ctr_i.toNat + t < n * transcriptSqueezeMaxAttempts ∧
              let q_i := encodeExpandQueryBytes transcriptExpandDomainTag seed (ctr_i + UInt64.ofNat t)
              es[i.val]? = some b_i ∧
              res.2.births q_i = some b_i ∧
              res.2.cache q_i = some d ∧
              tape.getD b_i default = d ∧
              digestAccepted modLimbs false d = true ∧
              res.1.1.1[i.val]? = some (ofCanonical (bytesTo255BitLimbs4 d.toByteArray)) ∧
              (res.2.forbHit = false →
                (isFirstRatchetQuery firstLabels q_r = true ∨
                  ∃ s, ratchetSeedOf q_r = some s ∧ s ∈ res.2.reachable) →
                seed ∈ res.2.reachable ∧ b_r < b_i)) := by
  intro hn q_r res
  have h0 : (0 : UInt64).toNat + n * transcriptSqueezeMaxAttempts < UInt64.size := by
    have : (0 : UInt64).toNat = 0 := rfl; omega
  have hbind1 :
      detTrackedEval B modLimbs firstLabels tape
        (withForkLog (ROTranscript.squeezeArrayWith modLimbs ofCanonical fallback tr label n)) st =
      let r1 := detTrackedEval B modLimbs firstLabels tape (withForkLog (tr.ratchet label)) st
      let r2 := detTrackedEval B modLimbs firstLabels tape
        (withForkLog (romSampleArrayFromBase modLimbs ofCanonical fallback
          transcriptExpandDomainTag r1.1.1.1 0 n)) r1.2
      (((r2.1.1.1, r1.1.1.2), r1.1.2 ++ r2.1.2), r2.2) := by
    dsimp only [ROTranscript.squeezeArrayWith]
    rw [withForkLog_bind, detTrackedEval_bind]
    dsimp only
    rw [withForkLog_bind, detTrackedEval_bind]
    simp only [withForkLog_pure, pure_bind, List.append_nil]
    rw [detTrackedEval_bind]
    simp only [detTrackedEval_pure]
  obtain ⟨seed, b_r, hqs1, hbr1, hcr1, htr1, hres1, _, _⟩ :=
    detTrackedEval_withForkLog_ratchet B modLimbs firstLabels tape tr label st hc
  let r1 := detTrackedEval B modLimbs firstLabels tape (withForkLog (tr.ratchet label)) st
  have hinv1 := detTrackedEval_invariants B modLimbs firstLabels tape (withForkLog (tr.ratchet label)) st hwf hc hfo
  have hc1 : CacheTapeInv tape r1.2 := hinv1.2.1
  have hwf1 : WellFormedWBlock B modLimbs r1.2 := hinv1.1
  have hfo1 : r1.2.forbHit = false → ForbOrderInv firstLabels r1.2 := hinv1.2.2.1
  have hr1_seed : r1.1.1.1 = seed := by rw [hres1]
  have hr1_tr : r1.1.1.2 = ⟨transcriptRatchetDomainTag.toUTF8 ++ seed.toByteArray⟩ := by rw [hres1]
  obtain ⟨hsz2, _, _, hlen2, hqs2, hcache2, hscan2⟩ :=
    detTrackedEval_withForkLog_squeezeArrayLoop B firstLabels modLimbs ofCanonical fallback
      seed 0 n tape r1.2 hwf1 hc1 hfo1 h0
  let r2 := detTrackedEval B modLimbs firstLabels tape
    (withForkLog (romSampleArrayFromBase modLimbs ofCanonical fallback
      transcriptExpandDomainTag seed 0 n)) r1.2
  have hres_eq : res = (((r2.1.1.1, r1.1.1.2), r1.1.2 ++ r2.1.2), r2.2) := by
    change detTrackedEval B modLimbs firstLabels tape
      (withForkLog (ROTranscript.squeezeArrayWith modLimbs ofCanonical fallback tr label n)) st = _
    rw [hbind1]; dsimp only [r1, r2]; rw [hr1_seed]
  have hqs_eq : res.1.2 = q_r :: r2.1.2 := by rw [hres_eq]; dsimp only; rw [hqs1]; rfl
  have hst_eq : res.2 = r2.2 := by rw [hres_eq]
  have hpres_r := detTrackedEval_cache_births_preserved B modLimbs firstLabels tape
    (withForkLog (romSampleArrayFromBase modLimbs ofCanonical fallback
      transcriptExpandDomainTag seed 0 n)) r1.2 q_r (by rw [hcr1]; simp)
  have hinv2 := detTrackedEval_invariants B modLimbs firstLabels tape
    (withForkLog (romSampleArrayFromBase modLimbs ofCanonical fallback
      transcriptExpandDomainTag seed 0 n)) r1.2 hwf1 hc1 hfo1
  have hsz_res : res.1.1.1.size = n := by rw [hres_eq]; exact hsz2
  refine ⟨seed, b_r, hsz_res, by rw [hqs_eq]; rfl, ?_, ?_, ?_, ?_, htr1, ?_, ?_⟩
  · rw [hqs_eq, List.length_cons, Nat.add_comm]; exact Nat.add_le_add_left hlen2 1
  · intro q hq
    rw [hqs_eq] at hq
    rcases List.mem_cons.mp hq with rfl | hq2
    · rw [hst_eq]; dsimp only [r2]; rw [hpres_r.1, hcr1]; simp
    · rw [hst_eq]; exact hcache2 q hq2
  · rw [hst_eq]; dsimp only [r2]; rw [hpres_r.2]; exact hbr1
  · rw [hst_eq]; dsimp only [r2]; rw [hpres_r.1]; exact hcr1
  · rw [hres_eq]; exact hr1_tr
  · intro st_ext tail hExt
    have hqr_mem : q_r ∈ res.1.2 := by rw [hqs_eq]; simp
    obtain ⟨hb_ext_r, _, _, _⟩ := hExt q_r hqr_mem
    have hbr_eq : st_ext.births q_r = some b_r := by
      rw [hb_ext_r, hst_eq]; dsimp only [r2]; rw [hpres_r.2]; exact hbr1
    have hslots : res.1.2.filterMap st_ext.births ++ tail =
        b_r :: (r2.1.2.filterMap st_ext.births ++ tail) := by
      rw [hqs_eq, List.filterMap_cons, hbr_eq]; rfl
    have hExt2 : ∀ q ∈ r2.1.2, st_ext.births q = r2.2.births q ∧
        ∃ b, st_ext.births q = some b ∧ st_ext.cache q = some (tape.getD b default) := fun q hq => by
      have hq' : q ∈ res.1.2 := by rw [hqs_eq]; exact List.mem_cons_of_mem _ hq
      obtain ⟨h1, h2⟩ := hExt q hq'
      rw [hst_eq] at h1
      exact ⟨h1, h2⟩
    have hscan := hscan2 st_ext tail hExt2
    dsimp only at hscan
    dsimp only [scanSqueezeArray]
    rw [hslots]
    dsimp only
    cases hs_loop : scanSqueezeArrayLoop modLimbs tape n (r2.1.2.filterMap st_ext.births ++ tail) with
    | none =>
        dsimp only [r2] at hs_loop
        rw [hs_loop] at hscan
        obtain ⟨ctr_f, _, hcf_lt, hmiss⟩ := hscan
        have h0_nat : (0 : UInt64).toNat = 0 := rfl
        refine ⟨ctr_f, by omega, fun t ht => ?_⟩
        obtain ⟨d, hcd, had⟩ := hmiss t ht
        exact ⟨d, by rw [hst_eq]; exact hcd, had⟩
    | some p =>
        rcases p with ⟨es, tail'⟩
        dsimp only [r2] at hs_loop
        rw [hs_loop] at hscan
        rcases hscan with ⟨hes, rfl, hitems⟩
        refine ⟨rfl, hes, rfl, fun i => ?_⟩
        obtain ⟨t, ht, ctr_i, d, b_i, _, hci_lt, hbi_get, hbi, hci, hdi, hadi, hvi⟩ := hitems i
        have h0_nat : (0 : UInt64).toNat = 0 := rfl
        refine ⟨t, ht, ctr_i, d, b_i, by omega, hbi_get, ?_, ?_, hdi, hadi, ?_, ?_⟩
        · rw [hst_eq]; exact hbi
        · rw [hst_eq]; exact hci
        · rw [hres_eq]; exact hvi
        · intro hfh hreach
          have hinv_f := hinv2.2.2.1 (by rwa [← hst_eq])
          have hqr_not_exp : !isExpandQuery q_r = true := by
            rcases hreach with hfr | ⟨s, hrs, _⟩
            · simp only [isFirstRatchetQuery, Bool.and_eq_true] at hfr; exact hfr.1
            · unfold ratchetSeedOf at hrs; dsimp only at hrs
              split_ifs at hrs with hcond; simp_all
          have hreach_res : isFirstRatchetQuery firstLabels q_r = true ∨
              ∃ s, ratchetSeedOf q_r = some s ∧ s ∈ r2.2.reachable := by
            simpa [hst_eq] using hreach
          have hseed_reach : seed ∈ res.2.reachable := by
            rw [hst_eq]
            apply hinv_f.reach_mem q_r seed
            · rw [hpres_r.1]; exact hcr1
            · exact hqr_not_exp
            · exact hreach_res
          have hord := hinv_f.order_lt q_r seed
            (by rw [hpres_r.1]; exact hcr1)
            hqr_not_exp hreach_res
            (encodeExpandQueryBytes transcriptExpandDomainTag seed (ctr_i + UInt64.ofNat t))
            (by rw [hci]; simp)
            (.inl ⟨ctr_i + UInt64.ofNat t, expandSeedOf_encodeExpandQueryBytes _ _⟩)
          obtain ⟨b1, b2, hb1, hb2, hlt⟩ := hord
          have hb1' : b1 = b_r := by
            have : some b1 = some b_r := by rw [← hb1, hpres_r.2, hbr1]
            exact Option.some.inj this
          have hb2' : b2 = b_i := by
            have : some b2 = some b_i := by rw [← hb2, hbi]
            exact Option.some.inj this
          exact ⟨hseed_reach, hb1' ▸ hb2' ▸ hlt⟩

lemma lawfulROTranscriptOps_absorbPoint_inj {F Affine : Type} [FieldModel F]
    {isOn : Affine → Bool} {trOps : ROTranscriptOps F Affine}
    (hOps : LawfulROTranscriptOps F Affine isOn trOps)
    (l : String) {tr1 tr2 : ROTranscript} {p1 p2 : Affine}
    (hp1 : isOn p1 = true) (hp2 : isOn p2 = true)
    (heq : (trOps.absorbPoint tr1 l p1).buf = (trOps.absorbPoint tr2 l p2).buf) :
    tr1 = tr2 ∧ p1 = p2 := by
  rw [hOps.absorbPoint_eq, hOps.absorbPoint_eq] at heq
  have hsz : (hOps.pointEnc l p1).size = (hOps.pointEnc l p2).size := by
    rw [hOps.pointEnc_size, hOps.pointEnc_size]
  obtain ⟨htr, hp⟩ := byteArray_append_right_inj_of_size_eq hsz heq
  exact ⟨by cases tr1; cases tr2; cases htr; rfl, hOps.pointEnc_inj l hp1 hp2 hp⟩

lemma lawfulROTranscriptOps_absorbScalar_inj {F Affine : Type} [FieldModel F]
    {isOn : Affine → Bool} {trOps : ROTranscriptOps F Affine}
    (hOps : LawfulROTranscriptOps F Affine isOn trOps)
    (l : String) {tr1 tr2 : ROTranscript} {x1 x2 : F}
    (heq : (trOps.absorbScalar tr1 l x1).buf = (trOps.absorbScalar tr2 l x2).buf) :
    tr1 = tr2 ∧ x1 = x2 := by
  rw [hOps.absorbScalar_eq, hOps.absorbScalar_eq] at heq
  have hsz : (hOps.scalarEnc l x1).size = (hOps.scalarEnc l x2).size := by
    rw [hOps.scalarEnc_size, hOps.scalarEnc_size]
  obtain ⟨htr, hx⟩ := byteArray_append_right_inj_of_size_eq hsz heq
  exact ⟨by cases tr1; cases tr2; cases htr; rfl, hOps.scalarEnc_inj l hx⟩

lemma lawfulROTranscriptOps_absorbScalarArray_inj {F Affine : Type} [FieldModel F]
    {isOn : Affine → Bool} {trOps : ROTranscriptOps F Affine}
    (hOps : LawfulROTranscriptOps F Affine isOn trOps)
    (l : String) {tr1 tr2 : ROTranscript} {xs1 xs2 : Array F}
    (hxs : xs1.size = xs2.size)
    (heq : (trOps.absorbScalarArray tr1 l xs1).buf = (trOps.absorbScalarArray tr2 l xs2).buf) :
    tr1 = tr2 ∧ xs1 = xs2 := by
  rw [hOps.absorbScalarArray_eq, hOps.absorbScalarArray_eq] at heq
  have hsz : (hOps.arrayEnc l xs1).size = (hOps.arrayEnc l xs2).size := by
    rw [hOps.arrayEnc_size, hOps.arrayEnc_size, hxs]
  obtain ⟨htr, hx⟩ := byteArray_append_right_inj_of_size_eq hsz heq
  exact ⟨by cases tr1; cases tr2; cases htr; rfl, hOps.arrayEnc_inj l hxs hx⟩

/-! ### 3.4 Adaptive ROM Knowledge Soundness of `RelaxedNIFS`, `IPA`, and `Spartan` -/

lemma local_extract_vecAddScaled {F : Type} [FieldModel F]
    {a b : Array F} {n len : Nat} (ha : a.size = n) (hb : b.size = n) (hle : len ≤ n) (r : F) :
    (vecAddScaled a b r).extract 0 len = vecAddScaled (a.extract 0 len) (b.extract 0 len) r := by
  refine Array.ext (by simp [vecAddScaled_size, ha, hb, Nat.min_eq_left hle]) fun i hi1 _ => ?_
  have hil : i < len := by simpa [vecAddScaled_size, ha, hb, Nat.min_eq_left hle] using hi1
  have hin : i < n := lt_of_lt_of_le hil hle
  simp only [Array.getElem_extract, Nat.zero_add]
  rw [vecAddScaled_getElem, vecAddScaled_getElem]
  simp [Array.getD, ha, hb, hil, hin, Nat.min_eq_left hle]

lemma local_jacAddScaled_spec {F Comm Jac CK StdInst RelInst G : Type}
    [FieldModel F] [TranscriptField F] [AddCommGroup G]
    [C : LawfulCommitmentCurve F Comm Jac CK StdInst RelInst G]
    (j : Jac) (P : Comm) (s : F)
    (hj : C.isOnJac j) (hP : C.ipaOps.affineIsOnCurve P = true) :
    let j' := if (s == 0) = true then j else C.ipaOps.jacAdd j (C.ipaOps.affineScalarMul P s)
    C.isOnJac j' ∧ C.toGJ j' = C.toGJ j + (FieldModel.toNat s) • C.toG P := by
  dsimp only; split_ifs with hs
  · have hs0 : s = 0 := by simpa [beq_iff_eq] using hs
    rw [hs0, FieldModel.toNat_zero, zero_smul, add_zero]; exact ⟨hj, rfl⟩
  · exact ⟨C.jacAdd_onCurve _ _ hj (C.affineScalarMul_onCurve P s hP),
      by rw [C.jacAdd_toG _ _ hj (C.affineScalarMul_onCurve P s hP), C.affineScalarMul_toG P s hP]⟩

lemma rnifs_foldInstance_spec {F Comm Jac CK StdInst RelInst G : Type}
    [FieldModel F] [TranscriptField F] [AddCommGroup G]
    [C : LawfulCommitmentCurve F Comm Jac CK StdInst RelInst G]
    (U1 U2 : RelInst) (commT : Comm) (rho : F)
    (hW1 : C.ipaOps.affineIsOnCurve (C.rnifsOps.instCommW U1) = true)
    (hE1 : C.ipaOps.affineIsOnCurve (C.rnifsOps.instCommE U1) = true)
    (hW2 : C.ipaOps.affineIsOnCurve (C.rnifsOps.instCommW U2) = true)
    (hE2 : C.ipaOps.affineIsOnCurve (C.rnifsOps.instCommE U2) = true)
    (hT : C.ipaOps.affineIsOnCurve commT = true) :
    let UStar := RelaxedNIFSCore.foldInstance C.rnifsOps U1 U2 commT rho
    C.ipaOps.affineIsOnCurve (C.rnifsOps.instCommW UStar) = true ∧
    C.ipaOps.affineIsOnCurve (C.rnifsOps.instCommE UStar) = true ∧
    C.rnifsOps.instU UStar = C.rnifsOps.instU U1 + rho * C.rnifsOps.instU U2 ∧
    C.rnifsOps.instX UStar = vecAddScaled (C.rnifsOps.instX U1) (C.rnifsOps.instX U2) rho ∧
    C.toG (C.rnifsOps.instCommW UStar) =
      C.toG (C.rnifsOps.instCommW U1) + (FieldModel.toNat rho) • C.toG (C.rnifsOps.instCommW U2) ∧
    C.toG (C.rnifsOps.instCommE UStar) =
      C.toG (C.rnifsOps.instCommE U1) + (FieldModel.toNat rho) • C.toG commT +
        (FieldModel.toNat (rho * rho)) • C.toG (C.rnifsOps.instCommE U2) := by
  dsimp only [RelaxedNIFSCore.foldInstance]
  rw [C.rnifsOps_affineToJac, C.rnifsOps_jacAdd, C.rnifsOps_affineScalarMul,
      C.rnifsOps_batchToAffine, C.rnifsOps_affineInf,
      C.relCommW_mk, C.relCommE_mk, C.relU_mk, C.relX_mk]
  have ⟨hjW1, hjW2⟩ := local_jacAddScaled_spec (C := C) (C.ipaOps.affineToJac (C.rnifsOps.instCommW U1))
    (C.rnifsOps.instCommW U2) rho (C.affineToJac_onCurve _ hW1) hW2
  have ⟨hjEb1, hjEb2⟩ := local_jacAddScaled_spec (C := C) (C.ipaOps.affineToJac (C.rnifsOps.instCommE U1))
    commT rho (C.affineToJac_onCurve _ hE1) hT
  have ⟨hjE1, hjE2⟩ := local_jacAddScaled_spec (C := C) _ (C.rnifsOps.instCommE U2) (rho * rho) hjEb1 hE2
  rw [C.affineToJac_toG _ hW1] at hjW2
  rw [C.affineToJac_toG _ hE1] at hjEb2; rw [hjEb2] at hjE2
  have hgetD_arr : ∀ (xs : Array Comm) (i : Nat) (hi : i < xs.size),
      xs.getD i C.ipaOps.affineInf = xs[i] := fun xs i hi => by
    simp [Array.getD, hi]
  rw [hgetD_arr _ 0 (by simp [C.batchToAffine_size]), C.batchToAffine_getElem _ 0 (by simp),
    hgetD_arr _ 1 (by simp [C.batchToAffine_size]), C.batchToAffine_getElem _ 1 (by simp)]
  exact ⟨C.jacToAffine_onCurve _ hjW1, C.jacToAffine_onCurve _ hjE1, rfl, rfl,
    (C.jacToAffine_toG _ hjW1).trans hjW2, (C.jacToAffine_toG _ hjE1).trans hjE2⟩

lemma rnifsScalarExtract3_sound
    {F Comm Jac CK StdInst RelInst G : Type}
    [FieldModel F] [TranscriptField F] [AddCommGroup G]
    [C : LawfulCommitmentCurve F Comm Jac CK StdInst RelInst G]
    {ck : CK} (hKey : LawfulCommitmentKey (C := C) ck)
    (shape : R1CSShape F) {wLen eLen : Nat}
    (hlen : max wLen eLen ≤ (C.ckGens ck).size)
    (U1 U2 : RelInst) (commT : Comm)
    (hpW1 : C.ipaOps.affineIsOnCurve (C.rnifsOps.instCommW U1) = true)
    (hpE1 : C.ipaOps.affineIsOnCurve (C.rnifsOps.instCommE U1) = true)
    (hpW2 : C.ipaOps.affineIsOnCurve (C.rnifsOps.instCommW U2) = true)
    (hpE2 : C.ipaOps.affineIsOnCurve (C.rnifsOps.instCommE U2) = true)
    (hpT : C.ipaOps.affineIsOnCurve commT = true)
    (hX1 : (C.rnifsOps.instX U1).size = shape.numPub)
    (hX2 : (C.rnifsOps.instX U2).size = shape.numPub)
    {r0 r1 r2 : F} (h01 : r0 ≠ r1) (h02 : r0 ≠ r2) (h12 : r1 ≠ r2)
    {wStar0 wStar1 wStar2 : RelaxedR1CSWitness F}
    (hsat0 : CommitmentModel.SatRelaxedAt (C := C) wLen eLen shape ck
      (RelaxedNIFSCore.foldInstance C.rnifsOps U1 U2 commT r0) wStar0)
    (hsat1 : CommitmentModel.SatRelaxedAt (C := C) wLen eLen shape ck
      (RelaxedNIFSCore.foldInstance C.rnifsOps U1 U2 commT r1) wStar1)
    (hsat2 : CommitmentModel.SatRelaxedAt (C := C) wLen eLen shape ck
      (RelaxedNIFSCore.foldInstance C.rnifsOps U1 U2 commT r2) wStar2) :
    let : Module F G := FieldModel.moduleOfOrderDvd hKey.order_dvd
    match rnifsScalarExtract3 wLen eLen r0 r1 r2 wStar0 wStar1 wStar2 with
    | .inl (W1, W2) =>
        CommitmentModel.SatRelaxedAt (C := C) wLen eLen shape ck U1 W1 ∧
        CommitmentModel.SatRelaxedAt (C := C) wLen eLen shape ck U2 W2
    | .inr coeffs =>
        coeffs ≠ 0 ∧
        DiscreteLogRelation.representationEval
          (pedersenBasis (F := F) (G := G) (C := C) ck (max wLen eLen) hlen) coeffs = 0 := by
  let : Module F G := FieldModel.moduleOfOrderDvd hKey.order_dvd
  obtain ⟨hck, hAuxLe, hConsLe, hW0sz, hE0sz, hsatC0, hcW0, hcE0⟩ := hsat0
  obtain ⟨_, _, _, hW1sz, hE1sz, hsatC1, hcW1, hcE1⟩ := hsat1
  obtain ⟨_, _, _, hW2sz, hE2sz, hsatC2, hcW2, hcE2⟩ := hsat2
  have hwLe : wLen ≤ (C.ckGens ck).size := le_trans (le_max_left _ _) hck
  have heLe : eLen ≤ (C.ckGens ck).size := le_trans (le_max_right _ _) hck
  have hf0 := rnifs_foldInstance_spec U1 U2 commT r0 hpW1 hpE1 hpW2 hpE2 hpT
  have hf1 := rnifs_foldInstance_spec U1 U2 commT r1 hpW1 hpE1 hpW2 hpE2 hpT
  have hf2 := rnifs_foldInstance_spec U1 U2 commT r2 hpW1 hpE1 hpW2 hpE2 hpT
  let gen : Nat → G := fun i => C.toG ((C.ckGens ck).getD i C.ipaOps.affineInf)
  let H : G := C.toG (C.ckH ck)
  let W1W := (extractVec2 wLen r0 r1 wStar0.W wStar1.W).1
  let W2W := (extractVec2 wLen r0 r1 wStar0.W wStar1.W).2
  let rW1 := (vdm2Coeff r0 r1 wStar0.rW wStar1.rW).1
  let rW2 := (vdm2Coeff r0 r1 wStar0.rW wStar1.rW).2
  have hW1sz' : W1W.size = wLen := extractVec2_fst_size ..
  have hW2sz' : W2W.size = wLen := extractVec2_snd_size ..
  have ⟨hGW1, hGW2⟩ := pedersen_extract_two_challenges_rnifs hKey.order_dvd gen H
    (C.toG (C.rnifsOps.instCommW U1)) (C.toG (C.rnifsOps.instCommW U2))
    h01 (s0 := wStar0.rW) (s1 := wStar1.rW) hW0sz hW1sz
    (by rw [← hf0.2.2.2.2.1, hcW0, hKey.commitBlindedAffine_toG _ _ (hW0sz ▸ hwLe), hW0sz])
    (by rw [← hf1.2.2.2.2.1, hcW1, hKey.commitBlindedAffine_toG _ _ (hW1sz ▸ hwLe), hW1sz])
  have mkComm : ∀ {P : Comm} {v : Array F} {r : F} {len : Nat},
      C.ipaOps.affineIsOnCurve P = true → v.size = len → len ≤ (C.ckGens ck).size →
      C.toG P = (∑ i ∈ Finset.range len, (FieldModel.toNat (v.getD i 0)) • gen i) + (FieldModel.toNat r) • H →
      P = C.commitBlindedAffine ck v r := fun {P v r len} hP hv hle hG =>
    C.toG_injective hP (hKey.commitBlindedAffine_isOnCurve v r (hv ▸ hle))
      (by rw [hKey.commitBlindedAffine_toG v r (hv ▸ hle), hv]; exact hG)
  have hCommW1 := mkComm hpW1 hW1sz' hwLe hGW1
  have hCommW2 := mkComm hpW2 hW2sz' hwLe hGW2
  let W2pred := vecAddScaled W1W W2W r2
  let rW2pred := rW1 + r2 * rW2
  have hW2predSz : W2pred.size = wLen := by simp [W2pred, vecAddScaled_size, hW1sz', hW2sz']
  have hW2predComm : C.commitBlindedAffine ck W2pred rW2pred = C.commitBlindedAffine ck wStar2.W wStar2.rW := by
    refine C.toG_injective (hKey.commitBlindedAffine_isOnCurve _ _ (hW2predSz ▸ hwLe))
      (hKey.commitBlindedAffine_isOnCurve _ _ (hW2sz ▸ hwLe)) ?_
    rw [CommitmentModel.commitBlindedAffine_vecAddScaled_toG hKey rW1 rW2 r2
      (hW1sz'.trans hW2sz'.symm) (hW1sz' ▸ hwLe), ← hCommW1, ← hCommW2, ← hf2.2.2.2.2.1, hcW2]
  let E1 := (extractVec3 eLen r0 r1 r2 wStar0.E wStar1.E wStar2.E).1
  let T := (extractVec3 eLen r0 r1 r2 wStar0.E wStar1.E wStar2.E).2.1
  let E2 := (extractVec3 eLen r0 r1 r2 wStar0.E wStar1.E wStar2.E).2.2
  let rE1 := (vdm3Coeff r0 r1 r2 wStar0.rE wStar1.rE wStar2.rE).1
  let rE2 := (vdm3Coeff r0 r1 r2 wStar0.rE wStar1.rE wStar2.rE).2.2
  by_cases hdiff : (((List.finRange (max wLen eLen)).any fun i =>
      wStar2.W.getD i.val 0 != W2pred.getD i.val 0) || wStar2.rW != rW2pred) = true
  · have hdiff_u : (((List.finRange (max wLen eLen)).any fun i =>
        wStar2.W.getD i.val 0 != (vecAddScaled W1W W2W r2).getD i.val 0) ||
        wStar2.rW != (rW1 + r2 * rW2)) = true := hdiff
    dsimp only [W1W, W2W, rW1, rW2] at hdiff_u
    dsimp only [rnifsScalarExtract3]
    rw [ite_eq_left hdiff_u]
    have hdlr := pedersenOpeningDiff_dlr_of_commit_eq hKey hlen
      (hW2sz ▸ le_max_left wLen eLen) (hW2predSz ▸ le_max_left wLen eLen)
      hW2predComm.symm hdiff
    dsimp only [W2pred, rW2pred, W1W, W2W, rW1, rW2] at hdlr
    exact hdlr
  · have hdiff_u : ¬ (((List.finRange (max wLen eLen)).any fun i =>
        wStar2.W.getD i.val 0 != (vecAddScaled W1W W2W r2).getD i.val 0) ||
        wStar2.rW != (rW1 + r2 * rW2)) = true := hdiff
    dsimp only [W1W, W2W, rW1, rW2] at hdiff_u
    dsimp only [rnifsScalarExtract3]
    rw [ite_eq_right hdiff_u]
    have hdiff_f : (((List.finRange (max wLen eLen)).any fun i =>
        wStar2.W.getD i.val 0 != W2pred.getD i.val 0) || wStar2.rW != rW2pred) = false :=
      Bool.eq_false_iff.mpr hdiff
    simp only [Bool.or_eq_false_iff, List.any_eq_false] at hdiff_f
    have hW2eq : W2pred = wStar2.W := by
      refine Array.ext (hW2predSz.trans hW2sz.symm) fun i hi1 hi2 => ?_
      have hi_max : i < max wLen eLen := lt_of_lt_of_le (hW2predSz ▸ hi1) (le_max_left _ _)
      have hget : (wStar2.W.getD i 0 != W2pred.getD i 0) = false := by
        simpa using hdiff_f.1 ⟨i, hi_max⟩ (List.mem_finRange _)
      rw [bne_eq_false_iff_eq, ArrayLemmas.array_getD_eq_getElem _ _ _ hi2,
        ArrayLemmas.array_getD_eq_getElem _ _ _ hi1] at hget
      exact hget.symm
    have hE1sz' : E1.size = eLen := extractVec3_fst_size ..
    have hTsz' : T.size = eLen := extractVec3_snd_size ..
    have hE2sz' : E2.size = eLen := extractVec3_thd_size ..
    have ⟨hGE1, _hGT, hGE2⟩ := pedersen_extract_three_challenges_rnifs hKey.order_dvd gen H
      (C.toG (C.rnifsOps.instCommE U1)) (C.toG commT) (C.toG (C.rnifsOps.instCommE U2))
      h01 h02 h12 (s0 := wStar0.rE) (s1 := wStar1.rE) (s2 := wStar2.rE) hE0sz hE1sz hE2sz
      (by rw [← hf0.2.2.2.2.2, hcE0, hKey.commitBlindedAffine_toG _ _ (hE0sz ▸ heLe), hE0sz])
      (by rw [← hf1.2.2.2.2.2, hcE1, hKey.commitBlindedAffine_toG _ _ (hE1sz ▸ heLe), hE1sz])
      (by rw [← hf2.2.2.2.2.2, hcE2, hKey.commitBlindedAffine_toG _ _ (hE2sz ▸ heLe), hE2sz])
    have hEev : ∀ (r : F) (Estar : Array F),
        vecAddScaled (vecAddScaled E1 T r) E2 (r * r) = Estar →
        Estar.extract 0 shape.numCons =
          vecAddScaled (vecAddScaled (E1.extract 0 shape.numCons) (T.extract 0 shape.numCons) r)
            (E2.extract 0 shape.numCons) (r * r) := fun r _ hev => by
      have hsz1 : (vecAddScaled E1 T r).size = eLen := by simp [vecAddScaled_size, hE1sz', hTsz']
      rw [← hev, local_extract_vecAddScaled hsz1 hE2sz' hConsLe (r * r),
        local_extract_vecAddScaled hE1sz' hTsz' hConsLe r]
    rw [hf0.2.2.1, hf0.2.2.2.1, ← extractVec2_eval0 h01 hW0sz,
      local_extract_vecAddScaled hW1sz' hW2sz' hAuxLe r0,
      hEev r0 wStar0.E (extractVec3_eval0 h01 h02 h12 hE0sz)] at hsatC0
    rw [hf1.2.2.1, hf1.2.2.2.1, ← extractVec2_eval1 h01 hW1sz,
      local_extract_vecAddScaled hW1sz' hW2sz' hAuxLe r1,
      hEev r1 wStar1.E (extractVec3_eval1 h01 h02 h12 hE1sz)] at hsatC1
    rw [hf2.2.2.1, hf2.2.2.2.1, ← hW2eq,
      local_extract_vecAddScaled hW1sz' hW2sz' hAuxLe r2,
      hEev r2 wStar2.E (extractVec3_eval2 h01 h02 h12 hE2sz)] at hsatC2
    have ⟨hC1, hC2, _⟩ := satRelaxedConstraints_extract_three_challenges shape h01 h02 h12
      (by simp [hW1sz', hAuxLe]) (by simp [hW2sz', hAuxLe])
      (by simp [hE1sz', hConsLe]) (by simp [hE2sz', hConsLe]) (by simp [hTsz', hConsLe])
      hX1 hX2 hsatC0 hsatC1 hsatC2
    exact ⟨⟨hck, hAuxLe, hConsLe, hW1sz', hE1sz', hC1, hCommW1, mkComm hpE1 hE1sz' heLe hGE1⟩,
      ⟨hck, hAuxLe, hConsLe, hW2sz', hE2sz', hC2, hCommW2, mkComm hpE2 hE2sz' heLe hGE2⟩⟩

lemma geom_sum_mul_le_one (p : ℝ≥0∞) (hp : p ≤ 1) :
    ∀ L : Nat, (∑ k ∈ Finset.range L, (1 - p) ^ k * p) ≤ 1
  | 0 => by simp
  | L + 1 => by
      have ih := geom_sum_mul_le_one p hp L
      have hsplit : (∑ k ∈ Finset.range (L + 1), (1 - p) ^ k * p) =
          p + (1 - p) * (∑ k ∈ Finset.range L, (1 - p) ^ k * p) := by
        rw [Finset.sum_range_succ']
        simp only [pow_zero, one_mul, Finset.mul_sum]
        rw [add_comm]
        refine congrArg (p + ·) (Finset.sum_congr rfl fun k _ => ?_)
        rw [pow_succ', mul_assoc]
      rw [hsplit]
      calc
        p + (1 - p) * (∑ k ∈ Finset.range L, (1 - p) ^ k * p)
          ≤ p + (1 - p) * 1 := by gcongr
        _ = p + (1 - p) := by rw [mul_one]
        _ = 1 := by rw [add_tsub_cancel_of_le hp]

def digestIdx (nMod : Nat) (hPos : 1 < nMod) (nonZero : Bool) (d : Digest32) :
    Fin (if nonZero then nMod - 1 else nMod) :=
  let v := (bytesTo255BitLimbs4 d.toByteArray).toNat
  ⟨(if nonZero then v - 1 else v) % (if nonZero then nMod - 1 else nMod),
    Nat.mod_lt _ (by cases nonZero <;> simp <;> omega)⟩

lemma digestIdx_digestWithIdx {nMod : Nat} (hBound : nMod < 2 ^ 255) (hPos : 1 < nMod)
    (nonZero : Bool) (c : Fin (if nonZero then nMod - 1 else nMod)) (b : Fin 2) :
    digestIdx nMod hPos nonZero (digestWithIdx nonZero c.val b) = c := by
  revert c
  cases nonZero with
  | false =>
      intro c
      have hb := (bytesTo255BitLimbs4_digestWithIdx false hBound c.isLt b).2.2
      ext; dsimp only [digestIdx]; rw [hb]; exact Nat.mod_eq_of_lt c.isLt
  | true =>
      intro c
      have hb := (bytesTo255BitLimbs4_digestWithIdx true hBound c.isLt b).2.2
      ext; dsimp only [digestIdx]; rw [hb]; simpa using Nat.mod_eq_of_lt c.isLt

lemma digestAccepted_digestIdx_eq {modLimbs : Limbs4} {nMod : Nat}
    (hMod : modLimbs.toNat = nMod) (hBound : nMod < 2 ^ 255) (hPos : 1 < nMod)
    (nonZero : Bool) {d : Digest32} (hacc : digestAccepted modLimbs nonZero d = true) :
    digestWithIdx nonZero (digestIdx nMod hPos nonZero d).val (digestTopBit d) = d ∧
    (bytesTo255BitLimbs4 d.toByteArray).toNat =
      (digestIdx nMod hPos nonZero d).val + (if nonZero then 1 else 0) := by
  have hiff := (digestAccepted_iff modLimbs nonZero d).mp hacc
  rw [hMod] at hiff
  have hidx_lt : (if nonZero then (bytesTo255BitLimbs4 d.toByteArray).toNat - 1
      else (bytesTo255BitLimbs4 d.toByteArray).toNat) < if nonZero then nMod - 1 else nMod := by
    cases nonZero <;> simp_all; omega
  have hval_eq : (digestIdx nMod hPos nonZero d).val =
      if nonZero then (bytesTo255BitLimbs4 d.toByteArray).toNat - 1
      else (bytesTo255BitLimbs4 d.toByteArray).toNat := by
    dsimp only [digestIdx]
    exact Nat.mod_eq_of_lt hidx_lt
  have hnat_eq : (bytesTo255BitLimbs4 d.toByteArray).toNat =
      (digestIdx nMod hPos nonZero d).val + (if nonZero then 1 else 0) := by
    rw [hval_eq]
    rcases Bool.eq_false_or_eq_true nonZero with rfl | rfl
    · simp at hiff ⊢; omega
    · simp
  have hlim_eq : Limbs4.ofNat (if nonZero then (digestIdx nMod hPos nonZero d).val + 1
      else (digestIdx nMod hPos nonZero d).val) = bytesTo255BitLimbs4 d.toByteArray := by
    have hcond_eq : (if nonZero then (digestIdx nMod hPos nonZero d).val + 1
        else (digestIdx nMod hPos nonZero d).val) = (bytesTo255BitLimbs4 d.toByteArray).toNat := by
      rw [hnat_eq]; cases nonZero; simp; simp
    rw [hcond_eq, limbs4_ofNat_toNat_of_lt]
  refine ⟨?_, hnat_eq⟩
  dsimp only [digestWithIdx]
  rw [hlim_eq]
  exact digestWithTopBit_bytesTo255BitLimbs4 d

lemma ofCanonical_digestWithIdx_ne {F : Type} [FieldModel F]
    (ofCanonical : Limbs4 → F)
    (hof : ∀ l : Limbs4, l.toNat < FieldModel.modulus F →
      ofCanonical l = (l.toNat : F))
    (hBound : FieldModel.modulus F < 2 ^ 255) (nonZero : Bool)
    {c1 c2 : Fin (if nonZero then FieldModel.modulus F - 1 else FieldModel.modulus F)}
    (hc : c1 ≠ c2) (b1 b2 : Fin 2) :
    ofCanonical (bytesTo255BitLimbs4 (digestWithIdx nonZero c1.val b1).toByteArray) ≠
    ofCanonical (bytesTo255BitLimbs4 (digestWithIdx nonZero c2.val b2).toByteArray) := by
  revert c1 c2 hc b1 b2
  cases nonZero with
  | false =>
      intro c1 c2 hc b1 b2
      have hb1 := (bytesTo255BitLimbs4_digestWithIdx false hBound c1.isLt b1).2.2
      have hb2 := (bytesTo255BitLimbs4_digestWithIdx false hBound c2.isLt b2).2.2
      have hlt1 : (bytesTo255BitLimbs4 (digestWithIdx false c1.val b1).toByteArray).toNat <
          FieldModel.modulus F := by rw [hb1]; exact c1.isLt
      have hlt2 : (bytesTo255BitLimbs4 (digestWithIdx false c2.val b2).toByteArray).toNat <
          FieldModel.modulus F := by rw [hb2]; exact c2.isLt
      rw [hof _ hlt1, hof _ hlt2, hb1, hb2]
      intro heq
      have hinj := FieldModel.natCast_injective_of_lt (F := F) c1.isLt c2.isLt heq
      exact hc (Fin.ext (by simpa using hinj))
  | true =>
      intro c1 c2 hc b1 b2
      have hc1 : c1.val < FieldModel.modulus F - 1 := by simpa only [↓reduceIte] using c1.isLt
      have hc2 : c2.val < FieldModel.modulus F - 1 := by simpa only [↓reduceIte] using c2.isLt
      have hb1 := (bytesTo255BitLimbs4_digestWithIdx true hBound c1.isLt b1).2.2
      have hb2 := (bytesTo255BitLimbs4_digestWithIdx true hBound c2.isLt b2).2.2
      have hlt1 : (bytesTo255BitLimbs4 (digestWithIdx true c1.val b1).toByteArray).toNat <
          FieldModel.modulus F := by rw [hb1]; simp only [↓reduceIte]; omega
      have hlt2 : (bytesTo255BitLimbs4 (digestWithIdx true c2.val b2).toByteArray).toNat <
          FieldModel.modulus F := by rw [hb2]; simp only [↓reduceIte]; omega
      rw [hof _ hlt1, hof _ hlt2, hb1, hb2]
      intro heq
      simp only [↓reduceIte] at heq
      have hinj := FieldModel.natCast_injective_of_lt (F := F) (by omega) (by omega) heq
      exact hc (Fin.ext (by omega))

def sampleDigestFiber (nonZero : Bool) (N : Nat) (c : Fin N) : ProbComp Digest32 := do
  let b ← $[0..1]
  pure (digestWithIdx nonZero c.val ⟨b.val, b.isLt⟩)

lemma lintegral_uniformDigest32_accepted_fibers (modLimbs : Limbs4) (nMod : Nat)
    (hMod : modLimbs.toNat = nMod) (hBound : nMod < 2 ^ 255) (nonZero : Bool)
    (f : Digest32 → ℝ≥0∞) :
    let : MeasurableSpace Digest32 := ⊤
    (∫⁻ d : Digest32, (if digestAccepted modLimbs nonZero d = true then f d else 0)
        ∂𝒟[($ᵗ Digest32 : ProbComp Digest32)]) =
      ∑ c : Fin (if nonZero then nMod - 1 else nMod),
        ((2 : ℝ≥0∞) / (2 ^ 256 : ℝ≥0∞)) *
          ∫⁻ d : Digest32, f d ∂𝒟[sampleDigestFiber nonZero (if nonZero then nMod - 1 else nMod) c] := by
  dsimp only
  let : MeasurableSpace Digest32 := ⊤
  let : MeasurableSpace (Fin 2) := ⊤
  rw [lintegral_uniformDigest32_accepted modLimbs nMod hMod hBound nonZero f]
  refine Finset.sum_congr rfl fun c _ => ?_
  congr 1
  rw [MeasureTheory.lintegral_fintype]
  simp only [SampleableType.evalDist_uniformSample, ProbabilityTheory.uniformOn_univ_apply_singleton,
    Fintype.card_fin, Nat.cast_ofNat, ← Finset.sum_mul]
  dsimp only [sampleDigestFiber]
  rw [lintegral_evalDist_bind_of_discrete _ _ Measurable.of_discrete,
    ProbComp.lintegral_evalDist_uniformFin, div_eq_mul_inv]
  simp only [evalDist_pure, MeasureTheory.lintegral_dirac, Fin.eta, Nat.cast_one]
  rw [Fin.sum_univ_two]
  norm_num

lemma oneRound_weighted_collect_bounds_pos {W : Type} (t N : Nat) (hN : 0 < N)
    (w : Fin N → ℝ≥0∞) (wMax wMul : ℝ≥0∞)
    (hwMax : ∀ c : Fin N, w c ≤ wMax) (hwMul : ∀ c : Fin N, w c ≤ wMul / (N : ℝ≥0∞))
    (child : Fin N → ProbComp (Option W × Nat)) (E : ℝ≥0∞) (hE_lt : E ≠ ⊤)
    (hE_eq : (∑ c, Rewinding.expectedCalls (child c)) / (N : ℝ≥0∞) ≤ E) :
    let coll := fun c0 : Fin N =>
      (Rewinding.collectChildren (fun m => StateT.lift $[0..m])
        (Rewinding.chargedChild child) t ((List.finRange N).erase c0)).run 0
    (∑ c0 : Fin N, w c0 * Pr{let z ← child c0}[z.1.isSome = true] * Rewinding.expectedCalls (coll c0) ≤
      (t : ℝ≥0∞) * wMul * E) ∧
    (∑ c0 : Fin N, w c0 * Pr{let z ← child c0}[z.1.isSome = true] * (1 - Pr{let xs ← coll c0}[xs.1.length = t]) ≤
      (t : ℝ≥0∞) * wMax) := by
  cases N with
  | zero => exact absurd hN (Nat.not_lt_zero 0)
  | succ n =>
      exact oneRound_weighted_collect_bounds_var t n w wMax wMul hwMax
        (by simpa [Nat.cast_succ] using hwMul) child E hE_lt
        (by simpa [Nat.cast_succ] using hE_eq)

lemma oneRound_digest_weighted_bounds {W : Type} (t : Nat) (modLimbs : Limbs4) (nMod : Nat)
    (hMod : modLimbs.toNat = nMod) (hBound : nMod < 2 ^ 255) (hPos : 1 < nMod) (nonZero : Bool)
    (child : Fin (if nonZero then nMod - 1 else nMod) → ProbComp (Option W × Nat))
    (E : ℝ≥0∞) (hE_lt : E ≠ ⊤)
    (hE_eq : (∑ c, Rewinding.expectedCalls (child c)) /
      ((if nonZero then nMod - 1 else nMod : Nat) : ℝ≥0∞) ≤ E) :
    let N := if nonZero then nMod - 1 else nMod
    let pAcc : ℝ≥0∞ := (N : ℝ≥0∞) * ((2 : ℝ≥0∞) / (2 ^ 256 : ℝ≥0∞))
    let coll := fun c0 : Fin N =>
      (Rewinding.collectChildren (fun m => StateT.lift $[0..m])
        (Rewinding.chargedChild child) t ((List.finRange N).erase c0)).run 0
    (∑ c0 : Fin N, ((2 : ℝ≥0∞) / (2 ^ 256 : ℝ≥0∞)) *
      Pr{let z ← child c0}[z.1.isSome = true] * Rewinding.expectedCalls (coll c0) ≤
      (t : ℝ≥0∞) * pAcc * E) ∧
    (∑ c0 : Fin N, ((2 : ℝ≥0∞) / (2 ^ 256 : ℝ≥0∞)) *
      Pr{let z ← child c0}[z.1.isSome = true] * (1 - Pr{let xs ← coll c0}[xs.1.length = t]) ≤
      pAcc * ((t : ℝ≥0∞) / (N : ℝ≥0∞))) := by
  intro N pAcc coll
  have hw := digestWithIdx_weight_bounds modLimbs nMod hMod hBound hPos nonZero
  have hNpos : 0 < N := hw.1
  have hN0 : (N : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr hNpos.ne'
  have hNt : (N : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top N
  have hwMul : ∀ _c : Fin N, ((2 : ℝ≥0∞) / (2 ^ 256 : ℝ≥0∞)) ≤ pAcc / (N : ℝ≥0∞) := fun _ =>
    calc ((2 : ℝ≥0∞) / (2 ^ 256 : ℝ≥0∞))
        ≤ ((N : ℝ≥0∞) * (N : ℝ≥0∞)⁻¹) * ((2 : ℝ≥0∞) / (2 ^ 256 : ℝ≥0∞)) := by
            rw [ENNReal.mul_inv_cancel hN0 hNt, one_mul]
      _ = pAcc / (N : ℝ≥0∞) := by
            dsimp only [pAcc]; simp only [div_eq_mul_inv]; ac_rfl
  have hb := oneRound_weighted_collect_bounds_pos t N hNpos (fun _ => (2 : ℝ≥0∞) / (2 ^ 256 : ℝ≥0∞))
    ((2 : ℝ≥0∞) / (2 ^ 256 : ℝ≥0∞)) pAcc (fun _ => le_rfl) hwMul child E hE_lt hE_eq
  refine ⟨hb.1, hb.2.trans_eq ?_⟩
  rw [div_eq_mul_inv (t : ℝ≥0∞)]
  calc (t : ℝ≥0∞) * ((2 : ℝ≥0∞) / (2 ^ 256 : ℝ≥0∞))
      = ((2 : ℝ≥0∞) / (2 ^ 256 : ℝ≥0∞)) * ((N : ℝ≥0∞) * (N : ℝ≥0∞)⁻¹) * (t : ℝ≥0∞) := by
          rw [ENNReal.mul_inv_cancel hN0 hNt, mul_one, mul_comm]
    _ = pAcc * ((t : ℝ≥0∞) * (N : ℝ≥0∞)⁻¹) := by
          dsimp only [pAcc]; ac_rfl

lemma detTrackedEval_realized_mono (B : Nat) (modLimbs : Limbs4)
    (firstLabels : List String) (tape : List Digest32) {α : Type}
    (oa : OracleComp Sha256ROSpec α) (st : ROTrackState) :
    st.realized.size ≤ (detTrackedEval B modLimbs firstLabels tape oa st).2.realized.size := by
  induction oa using OracleComp.inductionOn generalizing st with
  | pure x => rw [detTrackedEval_pure]
  | query_bind q k ih =>
      rw [detTrackedEval_query_bind]
      cases hq : st.cache q with
      | some v => exact ih v st
      | none =>
          refine le_trans ?_ (ih _ _)
          rw [roTrackStep_realized, Array.size_push]
          exact Nat.le_succ _

lemma detTrackedEval_eq_of_realized_le (B : Nat) (modLimbs : Limbs4)
    (firstLabels : List String) {α : Type} (oa : OracleComp Sha256ROSpec α)
    (pref suff1 suff2 : List Digest32) (st : ROTrackState)
    (hle : (detTrackedEval B modLimbs firstLabels (pref ++ suff1) oa st).2.realized.size ≤
      pref.length) :
    detTrackedEval B modLimbs firstLabels (pref ++ suff2) oa st =
      detTrackedEval B modLimbs firstLabels (pref ++ suff1) oa st := by
  induction oa using OracleComp.inductionOn generalizing st with
  | pure x => simp only [detTrackedEval_pure]
  | query_bind q k ih =>
      rw [detTrackedEval_query_bind, detTrackedEval_query_bind]
      rw [detTrackedEval_query_bind] at hle
      cases hq : st.cache.toFn q with
      | some v =>
          have hq' : st.cache q = some v := hq
          simp only [hq'] at hle ⊢
          exact ih v st hle
      | none =>
          have hq' : st.cache q = none := hq
          simp only [hq'] at hle ⊢
          have hmono := detTrackedEval_realized_mono B modLimbs firstLabels (pref ++ suff1)
            (k ((pref ++ suff1).getD st.realized.size default))
            (roTrackStep B modLimbs firstLabels q ((pref ++ suff1).getD st.realized.size default) st)
          have hlt : st.realized.size < pref.length := by
            have := roTrackStep_realized B modLimbs firstLabels q
              ((pref ++ suff1).getD st.realized.size default) st
            rw [this, Array.size_push] at hmono
            omega
          have hget : (pref ++ suff2).getD st.realized.size default =
              (pref ++ suff1).getD st.realized.size default := by
            rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
              List.getElem?_append_left hlt, List.getElem?_append_left hlt]
          rw [hget]
          exact ih ((pref ++ suff1).getD st.realized.size default)
            (roTrackStep B modLimbs firstLabels q ((pref ++ suff1).getD st.realized.size default) st) hle

lemma wBlock_roTrackStep_of_expand_none (B : Nat) (modLimbs : Limbs4)
    (firstLabels : List String) (q : ByteArray) (d : Digest32) (st : ROTrackState)
    (hnone : expandSeedOf q = none) :
    wBlock B (roTrackStep B modLimbs firstLabels q d st) = wBlock B st := by
  dsimp only [wBlock]
  rw [roTrackStep_active_none B modLimbs firstLabels q d st hnone,
    roTrackStep_killed_none B modLimbs firstLabels q d st hnone,
    roTrackStep_counts_none B modLimbs firstLabels q d st hnone]

lemma isTotalQueryBound_romSampleFromBase {F : Type} (modLimbs : Limbs4)
    (ofCanonical : Limbs4 → F) (fallback : F) (nonZero : Bool)
    (tag : String) (seed : Digest32) (ctr : UInt64) :
    ∀ m : Nat, OracleComp.IsTotalQueryBound
      (romSampleFromBase modLimbs ofCanonical fallback nonZero tag seed ctr m) m
  | 0 => by dsimp only [romSampleFromBase]; trivial
  | m + 1 => by
      dsimp only [romSampleFromBase]
      rw [isTotalQueryBound_query_bind_iff]
      refine ⟨Nat.zero_lt_succ _, fun d => ?_⟩
      split_ifs
      · trivial
      · exact isTotalQueryBound_romSampleFromBase modLimbs ofCanonical fallback nonZero tag seed _ m

lemma isTotalQueryBound_squeezeWith {F : Type} (modLimbs : Limbs4)
    (ofCanonical : Limbs4 → F) (fallback : F) (nonZero : Bool)
    (tr : ROTranscript) (label : String) :
    OracleComp.IsTotalQueryBound
      (ROTranscript.squeezeWith modLimbs ofCanonical fallback nonZero tr label)
      (1 + transcriptSqueezeMaxAttempts) := by
  dsimp only [ROTranscript.squeezeWith, ROTranscript.ratchet]
  refine isTotalQueryBound_bind ?_ fun p => ?_
  · rw [isTotalQueryBound_query_bind_iff]; exact ⟨Nat.zero_lt_one, fun _ => trivial⟩
  · rw [← Nat.add_zero transcriptSqueezeMaxAttempts]
    refine isTotalQueryBound_bind
      (isTotalQueryBound_romSampleFromBase modLimbs ofCanonical fallback nonZero
        transcriptExpandDomainTag p.1 0 transcriptSqueezeMaxAttempts) fun _ => trivial

lemma lintegral_detTrackedEval_bind_wBlock1024_le
    (modLimbs : Limbs4) (nMod : Nat)
    (hMod : modLimbs.toNat = nMod) (hBound : nMod < 2 ^ 255) (h254 : 2 ^ 254 < nMod)
    (firstLabels : List String) {α β : Type}
    (oa : OracleComp Sha256ROSpec α) (k : α → OracleComp Sha256ROSpec β)
    (rem_k : Nat) (hkQ : ∀ a, OracleComp.IsTotalQueryBound (k a) rem_k) (C_k : ℝ≥0∞)
    (hkC : ∀ a (pref : List Digest32) (st : ROTrackState),
      st.realized.size = pref.length → WellFormedWBlock 1024 modLimbs st →
      let : MeasurableSpace (List Digest32) := ⊤
      (∫⁻ suff : List Digest32,
          wBlock 1024 (detTrackedEval 1024 modLimbs firstLabels (pref ++ suff) (k a) st).2
        ∂𝒟[sampleList (Ans := Digest32) rem_k]) ≤ wBlock 1024 st + C_k) :
    ∀ (rem : Nat), OracleComp.IsTotalQueryBound oa rem →
    ∀ (pref : List Digest32) (st : ROTrackState),
      st.realized.size = pref.length → WellFormedWBlock 1024 modLimbs st →
      let : MeasurableSpace (List Digest32) := ⊤
      (∫⁻ suff : List Digest32,
          wBlock 1024 (detTrackedEval 1024 modLimbs firstLabels (pref ++ suff) (oa >>= k) st).2
        ∂𝒟[sampleList (Ans := Digest32) (rem + rem_k)]) ≤
        wBlock 1024 st + (rem : ℝ≥0∞) * (1 / 2 : ℝ≥0∞) ^ 1024 + C_k := by
  let : MeasurableSpace Digest32 := ⊤
  induction oa using OracleComp.inductionOn with
  | pure x =>
      intro rem _ pref st hlen hwf _
      simp only [pure_bind]
      have heqv := evalDistEq_sampleList_add (Ans := Digest32) rem_k rem
      rw [Nat.add_comm rem rem_k, heqv.evalDist_eq,
        lintegral_evalDist_bind_of_discrete _ _ Measurable.of_discrete]
      have hcongr : ∀ s1 ∈ support (sampleList (Ans := Digest32) rem_k),
          (∫⁻ y : List Digest32,
            wBlock 1024 (detTrackedEval 1024 modLimbs firstLabels (pref ++ y) (k x) st).2
            ∂𝒟[(do let s2 ← sampleList (Ans := Digest32) rem; pure (s1 ++ s2))]) =
          wBlock 1024 (detTrackedEval 1024 modLimbs firstLabels (pref ++ s1) (k x) st).2 := by
        intro s1 hs1
        have hs1_len := length_of_mem_support_sampleList rem_k s1 hs1
        rw [lintegral_evalDist_bind_of_discrete _ _ Measurable.of_discrete]
        have hc : ∀ s2 ∈ support (sampleList (Ans := Digest32) rem),
            (∫⁻ y : List Digest32,
              wBlock 1024 (detTrackedEval 1024 modLimbs firstLabels (pref ++ y) (k x) st).2
              ∂𝒟[(pure (s1 ++ s2) : ProbComp (List Digest32))]) =
            wBlock 1024 (detTrackedEval 1024 modLimbs firstLabels (pref ++ s1) (k x) st).2 := by
          intro s2 _
          rw [evalDist_pure, MeasureTheory.lintegral_dirac, ← List.append_assoc,
            detTrackedEval_append_extra 1024 modLimbs firstLabels (k x) rem_k (hkQ x)
              (pref ++ s1) s2 st (by simp [hlen, hs1_len])]
        rw [MeasureTheory.lintegral_congr_ae (evalDist.ae_of_forall_mem_support _ _
          MeasurableSet.of_discrete hc), MeasureTheory.lintegral_const,
          evalDist_apply_univ_eq_one, mul_one]
      rw [MeasureTheory.lintegral_congr_ae (evalDist.ae_of_forall_mem_support _ _
        MeasurableSet.of_discrete hcongr)]
      refine (hkC x pref st hlen hwf).trans ?_
      rw [add_assoc, add_comm ((rem : ℝ≥0∞) * _) C_k, ← add_assoc]
      exact le_add_of_nonneg_right zero_le
  | query_bind q cont ih =>
      intro rem hrem pref st hlen hwf _
      rw [isTotalQueryBound_query_bind_iff] at hrem
      have hpos : 0 < rem := hrem.1
      obtain ⟨rem', rfl⟩ : ∃ rem', rem = rem' + 1 := ⟨rem - 1, by omega⟩
      have hrem_q : ∀ v, OracleComp.IsTotalQueryBound (cont v) rem' := fun v => by
        simpa using hrem.2 v
      rw [bind_assoc]
      cases hq : st.cache.toFn q with
      | some v =>
          have hq' : st.cache q = some v := hq
          have heqv := evalDistEq_sampleList_add (Ans := Digest32) (rem' + rem_k) 1
          have hadd_eq : rem' + 1 + rem_k = (rem' + rem_k) + 1 := by omega
          have hcongr :
              (∫⁻ suff : List Digest32,
                wBlock 1024 (detTrackedEval 1024 modLimbs firstLabels (pref ++ suff)
                  (liftM (Sha256ROSpec.query q) >>= fun v => cont v >>= k) st).2
                ∂𝒟[sampleList (Ans := Digest32) (rem' + 1 + rem_k)]) =
              (∫⁻ suff : List Digest32,
                wBlock 1024 (detTrackedEval 1024 modLimbs firstLabels (pref ++ suff)
                  (cont v >>= k) st).2
                ∂𝒟[sampleList (Ans := Digest32) (rem' + rem_k)]) := by
            rw [hadd_eq, heqv.evalDist_eq,
              lintegral_evalDist_bind_of_discrete _ _ Measurable.of_discrete]
            refine MeasureTheory.lintegral_congr_ae (evalDist.ae_of_forall_mem_support _ _
              MeasurableSet.of_discrete fun s1 hs1 => ?_)
            have hs1_len := length_of_mem_support_sampleList (rem' + rem_k) s1 hs1
            dsimp only
            rw [lintegral_evalDist_bind_of_discrete _ _ Measurable.of_discrete]
            have hc : ∀ s2 ∈ support (sampleList (Ans := Digest32) 1),
                (∫⁻ s3 : List Digest32,
                  wBlock 1024 (detTrackedEval 1024 modLimbs firstLabels (pref ++ s3)
                    (liftM (Sha256ROSpec.query q) >>= fun v => cont v >>= k) st).2
                  ∂𝒟[(pure (s1 ++ s2) : ProbComp (List Digest32))]) =
                wBlock 1024 (detTrackedEval 1024 modLimbs firstLabels (pref ++ s1)
                  (cont v >>= k) st).2 := by
              intro s2 _
              rw [evalDist_pure, MeasureTheory.lintegral_dirac, detTrackedEval_query_bind, hq']
              dsimp only
              rw [← List.append_assoc,
                detTrackedEval_append_extra 1024 modLimbs firstLabels (cont v >>= k) (rem' + rem_k)
                  (isTotalQueryBound_bind (hrem_q v) hkQ) (pref ++ s1) s2 st (by simp [hlen, hs1_len])]
            rw [MeasureTheory.lintegral_congr_ae (evalDist.ae_of_forall_mem_support _ _
              MeasurableSet.of_discrete hc), MeasureTheory.lintegral_const,
              evalDist_apply_univ_eq_one, mul_one]
          rw [hcongr]
          refine (ih v rem' (hrem_q v) pref st hlen hwf).trans ?_
          have hrem_le : (rem' : ℝ≥0∞) ≤ ((rem' + 1 : Nat) : ℝ≥0∞) := by
            exact_mod_cast Nat.le_succ rem'
          gcongr
      | none =>
          have hq' : st.cache q = none := hq
          have hadd_eq : rem' + 1 + rem_k = (rem' + rem_k) + 1 := by omega
          rw [hadd_eq]
          have hsmp : (sampleList (Ans := Digest32) ((rem' + rem_k) + 1)) =
              (do let d ← $ᵗ Digest32; let suff ← sampleList (rem' + rem_k); pure (d :: suff)) := rfl
          rw [hsmp, lintegral_evalDist_bind_of_discrete _ _ Measurable.of_discrete]
          have hinner : ∀ d : Digest32,
              (∫⁻ x : List Digest32,
                wBlock 1024 (detTrackedEval 1024 modLimbs firstLabels (pref ++ x)
                  (liftM (Sha256ROSpec.query q) >>= fun v => cont v >>= k) st).2
                ∂𝒟[(do let suff ← sampleList (Ans := Digest32) (rem' + rem_k); pure (d :: suff))]) =
              ∫⁻ suff : List Digest32,
                wBlock 1024 (detTrackedEval 1024 modLimbs firstLabels ((pref ++ [d]) ++ suff)
                  (cont d >>= k) (roTrackStep 1024 modLimbs firstLabels q d st)).2
                ∂𝒟[sampleList (Ans := Digest32) (rem' + rem_k)] := by
            intro d
            rw [lintegral_evalDist_bind_of_discrete _ _ Measurable.of_discrete]
            refine MeasureTheory.lintegral_congr_ae (evalDist.ae_of_forall_mem_support _ _
              MeasurableSet.of_discrete fun suff _ => ?_)
            dsimp only
            rw [evalDist_pure, MeasureTheory.lintegral_dirac, detTrackedEval_query_bind, hq']
            dsimp only
            have hget : (pref ++ d :: suff).getD st.realized.size default = d := by
              rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by omega), hlen,
                Nat.sub_self, List.getElem?_cons_zero]
              rfl
            rw [hget, List.append_assoc, List.singleton_append]
          simp_rw [hinner]
          have hstep_ih : ∀ d : Digest32,
              (∫⁻ suff : List Digest32,
                wBlock 1024 (detTrackedEval 1024 modLimbs firstLabels ((pref ++ [d]) ++ suff)
                  (cont d >>= k) (roTrackStep 1024 modLimbs firstLabels q d st)).2
                ∂𝒟[sampleList (Ans := Digest32) (rem' + rem_k)]) ≤
                wBlock 1024 (roTrackStep 1024 modLimbs firstLabels q d st) +
                  (rem' : ℝ≥0∞) * (1 / 2 : ℝ≥0∞) ^ 1024 + C_k := fun d =>
            ih d rem' (hrem_q d) (pref ++ [d]) (roTrackStep 1024 modLimbs firstLabels q d st)
              (by rw [roTrackStep_realized, Array.size_push, List.length_append, List.length_singleton, hlen])
              (wellFormedWBlock_step 1024 modLimbs firstLabels q d st hq' hwf)
          refine (MeasureTheory.lintegral_mono hstep_ih).trans ?_
          rw [MeasureTheory.lintegral_add_right _ Measurable.of_discrete,
            MeasureTheory.lintegral_add_right _ Measurable.of_discrete,
            MeasureTheory.lintegral_const, MeasureTheory.lintegral_const,
            evalDist_apply_univ_eq_one, mul_one, mul_one]
          have hwb := wBlock_step_lintegral_le 1024 (by omega) modLimbs nMod hMod hBound h254
            firstLabels q st hwf
          have hexp_le : (match expandSeedOf q with
              | none => (0 : ℝ≥0∞)
              | some (s, ctr) =>
                  if (s, ctr.toNat / 1024) ∈ st.active ∨ (s, ctr.toNat / 1024) ∈ st.killed then 0
                  else (1 / 2 : ℝ≥0∞) ^ 1024) ≤ (1 / 2 : ℝ≥0∞) ^ 1024 := by
            cases expandSeedOf q with
            | none => exact zero_le
            | some p => by_cases hp : (p.1, p.2.toNat / 1024) ∈ st.active ∨
                (p.1, p.2.toNat / 1024) ∈ st.killed <;> simp [hp]
          have hstep_wb : (∫⁻ d : Digest32, wBlock 1024 (roTrackStep 1024 modLimbs firstLabels q d st)
              ∂𝒟[($ᵗ Digest32 : ProbComp Digest32)]) ≤ wBlock 1024 st + (1 / 2 : ℝ≥0∞) ^ 1024 :=
            hwb.trans (add_le_add le_rfl hexp_le)
          calc
            (∫⁻ d : Digest32, wBlock 1024 (roTrackStep 1024 modLimbs firstLabels q d st)
                ∂𝒟[($ᵗ Digest32 : ProbComp Digest32)]) +
                (rem' : ℝ≥0∞) * (1 / 2 : ℝ≥0∞) ^ 1024 + C_k
              ≤ (wBlock 1024 st + (1 / 2 : ℝ≥0∞) ^ 1024) +
                  (rem' : ℝ≥0∞) * (1 / 2 : ℝ≥0∞) ^ 1024 + C_k := by gcongr
            _ = wBlock 1024 st + ((rem' + 1 : Nat) : ℝ≥0∞) * (1 / 2 : ℝ≥0∞) ^ 1024 + C_k := by
                  push_cast; ring

lemma lintegral_detTrackedEval_squeezeWith_wBlock1024_le
    {F : Type} (modLimbs : Limbs4) (nMod : Nat)
    (hMod : modLimbs.toNat = nMod) (hBound : nMod < 2 ^ 255) (h254 : 2 ^ 254 < nMod)
    (ofCanonical : Limbs4 → F) (fallback : F) (nonZero : Bool) (firstLabels : List String)
    (tr : ROTranscript) (label : String) (htr : 68 < tr.buf.size)
    (pref : List Digest32) (st : ROTrackState)
    (hlen : st.realized.size = pref.length) (hwf : WellFormedWBlock 1024 modLimbs st) :
    let : MeasurableSpace (List Digest32) := ⊤
    (∫⁻ suff : List Digest32,
        wBlock 1024 (detTrackedEval 1024 modLimbs firstLabels (pref ++ suff)
          (ROTranscript.squeezeWith modLimbs ofCanonical fallback nonZero tr label) st).2
      ∂𝒟[sampleList (Ans := Digest32) (1 + transcriptSqueezeMaxAttempts)]) ≤
      wBlock 1024 st + squeezeTailBound := by
  dsimp only
  let : MeasurableSpace Digest32 := ⊤
  let : MeasurableSpace (List Digest32) := ⊤
  let q_r := tr.buf ++ encodeFramedHeaderBytes transcriptTagRatchet label
  have hq_sz : 68 < q_r.size := by
    rw [ByteArray.size_append]; omega
  have hnot_exp : isExpandQuery q_r = false := isExpandQuery_false_of_size_lt hq_sz
  have hnone : expandSeedOf q_r = none := by
    cases hexp : expandSeedOf q_r with
    | none => rfl
    | some _ => simp [isExpandQuery, hexp] at hnot_exp
  dsimp only [ROTranscript.squeezeWith, ROTranscript.ratchet]
  rw [bind_assoc]
  simp only [pure_bind]
  cases hq : st.cache q_r with
  | some seed =>
      have heqv := evalDistEq_sampleList_add (Ans := Digest32) transcriptSqueezeMaxAttempts 1
      have hadd_eq : 1 + transcriptSqueezeMaxAttempts = transcriptSqueezeMaxAttempts + 1 := by omega
      rw [hadd_eq, heqv.evalDist_eq,
        lintegral_evalDist_bind_of_discrete _ _ Measurable.of_discrete]
      have hcongr : ∀ s1 ∈ support (sampleList (Ans := Digest32) transcriptSqueezeMaxAttempts),
          (∫⁻ suff : List Digest32,
            wBlock 1024 (detTrackedEval 1024 modLimbs firstLabels (pref ++ suff)
              (liftM (Sha256ROSpec.query q_r) >>= fun seed => do
                let (v, _) ← romSampleFromBase modLimbs ofCanonical fallback nonZero
                  transcriptExpandDomainTag seed 0 transcriptSqueezeMaxAttempts
                pure (v, ROTranscript.mk (transcriptRatchetDomainTag.toUTF8 ++ seed.toByteArray))) st).2
            ∂𝒟[(do let s2 ← sampleList (Ans := Digest32) 1; pure (s1 ++ s2))]) =
          wBlock 1024 (detTrackedEval 1024 modLimbs firstLabels (pref ++ s1)
            (romSampleFromBase modLimbs ofCanonical fallback nonZero
              transcriptExpandDomainTag seed 0 transcriptSqueezeMaxAttempts) st).2 := by
        intro s1 hs1
        have hs1_len := length_of_mem_support_sampleList transcriptSqueezeMaxAttempts s1 hs1
        dsimp only
        rw [lintegral_evalDist_bind_of_discrete _ _ Measurable.of_discrete]
        have hc : ∀ s2 ∈ support (sampleList (Ans := Digest32) 1),
            (∫⁻ suff : List Digest32,
              wBlock 1024 (detTrackedEval 1024 modLimbs firstLabels (pref ++ suff)
                (liftM (Sha256ROSpec.query q_r) >>= fun seed => do
                  let (v, _) ← romSampleFromBase modLimbs ofCanonical fallback nonZero
                    transcriptExpandDomainTag seed 0 transcriptSqueezeMaxAttempts
                  pure (v, ROTranscript.mk (transcriptRatchetDomainTag.toUTF8 ++ seed.toByteArray))) st).2
              ∂𝒟[(pure (s1 ++ s2) : ProbComp (List Digest32))]) =
            wBlock 1024 (detTrackedEval 1024 modLimbs firstLabels (pref ++ s1)
              (romSampleFromBase modLimbs ofCanonical fallback nonZero
                transcriptExpandDomainTag seed 0 transcriptSqueezeMaxAttempts) st).2 := by
          intro s2 _
          rw [evalDist_pure, MeasureTheory.lintegral_dirac, detTrackedEval_query_bind, hq]
          dsimp only
          rw [detTrackedEval_bind, ← List.append_assoc,
            detTrackedEval_append_extra 1024 modLimbs firstLabels _ transcriptSqueezeMaxAttempts
              (isTotalQueryBound_romSampleFromBase modLimbs ofCanonical fallback nonZero
                transcriptExpandDomainTag seed 0 transcriptSqueezeMaxAttempts)
              (pref ++ s1) s2 st (by simp [hlen, hs1_len]),
            detTrackedEval_pure]
        rw [MeasureTheory.lintegral_congr_ae (evalDist.ae_of_forall_mem_support _ _
          MeasurableSet.of_discrete hc), MeasureTheory.lintegral_const,
          evalDist_apply_univ_eq_one, mul_one]
      rw [MeasureTheory.lintegral_congr_ae (evalDist.ae_of_forall_mem_support _ _
        MeasurableSet.of_discrete hcongr)]
      refine (lintegral_detTrackedEval_romSampleFromBase_wBlock_le modLimbs nMod hMod hBound h254
        ofCanonical fallback nonZero firstLabels seed 0 transcriptSqueezeMaxAttempts
        (by have : transcriptSqueezeMaxAttempts = 1024 := rfl; simp [this])
        pref st hlen hwf).trans ?_
      split_ifs
      · exact add_le_add le_rfl zero_le
      · exact le_rfl
  | none =>
      have hsmp : (sampleList (Ans := Digest32) (1 + transcriptSqueezeMaxAttempts)) =
          (do let d ← $ᵗ Digest32; let suff ← sampleList transcriptSqueezeMaxAttempts; pure (d :: suff)) := rfl
      rw [hsmp, lintegral_evalDist_bind_of_discrete _ _ Measurable.of_discrete]
      have hinner : ∀ d : Digest32,
          (∫⁻ x : List Digest32,
            wBlock 1024 (detTrackedEval 1024 modLimbs firstLabels (pref ++ x)
              (liftM (Sha256ROSpec.query (tr.buf ++ encodeFramedHeaderBytes transcriptTagRatchet label)) >>=
                fun seed => do
                  let p ← romSampleFromBase modLimbs ofCanonical fallback nonZero
                    transcriptExpandDomainTag seed 0 transcriptSqueezeMaxAttempts
                  pure (p.1, ROTranscript.mk (transcriptRatchetDomainTag.toUTF8 ++ seed.toByteArray))) st).2
            ∂𝒟[(do let suff ← sampleList (Ans := Digest32) transcriptSqueezeMaxAttempts; pure (d :: suff))]) =
          ∫⁻ suff : List Digest32,
            wBlock 1024 (detTrackedEval 1024 modLimbs firstLabels ((pref ++ [d]) ++ suff)
              (romSampleFromBase modLimbs ofCanonical fallback nonZero
                transcriptExpandDomainTag d 0 transcriptSqueezeMaxAttempts)
              (roTrackStep 1024 modLimbs firstLabels q_r d st)).2
            ∂𝒟[sampleList (Ans := Digest32) transcriptSqueezeMaxAttempts] := by
        intro d
        rw [lintegral_evalDist_bind_of_discrete _ _ Measurable.of_discrete]
        refine MeasureTheory.lintegral_congr_ae (evalDist.ae_of_forall_mem_support _ _
          MeasurableSet.of_discrete fun suff _ => ?_)
        dsimp only
        rw [evalDist_pure, MeasureTheory.lintegral_dirac]
        rw [show (tr.buf ++ encodeFramedHeaderBytes transcriptTagRatchet label) = q_r from rfl,
          detTrackedEval_query_bind, hq]
        dsimp only
        have hget : (pref ++ d :: suff).getD st.realized.size default = d := by
          rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by omega), hlen,
            Nat.sub_self, List.getElem?_cons_zero]
          rfl
        rw [hget, List.append_assoc, List.singleton_append, detTrackedEval_bind]
        simp only [detTrackedEval_pure]
      simp_rw [hinner]
      have hstep_ih : ∀ d : Digest32,
          (∫⁻ suff : List Digest32,
            wBlock 1024 (detTrackedEval 1024 modLimbs firstLabels ((pref ++ [d]) ++ suff)
              (romSampleFromBase modLimbs ofCanonical fallback nonZero
                transcriptExpandDomainTag d 0 transcriptSqueezeMaxAttempts)
              (roTrackStep 1024 modLimbs firstLabels q_r d st)).2
            ∂𝒟[sampleList (Ans := Digest32) transcriptSqueezeMaxAttempts]) ≤
            wBlock 1024 st + squeezeTailBound := fun d => by
        have h1 := lintegral_detTrackedEval_romSampleFromBase_wBlock_le modLimbs nMod hMod hBound h254
          ofCanonical fallback nonZero firstLabels d 0 transcriptSqueezeMaxAttempts
          (by have : transcriptSqueezeMaxAttempts = 1024 := rfl; simp [this])
          (pref ++ [d]) (roTrackStep 1024 modLimbs firstLabels q_r d st)
          (by rw [roTrackStep_realized, Array.size_push, List.length_append, List.length_singleton, hlen])
          (wellFormedWBlock_step 1024 modLimbs firstLabels q_r d st hq hwf)
        refine h1.trans ?_
        rw [wBlock_roTrackStep_of_expand_none 1024 modLimbs firstLabels q_r d st hnone]
        split_ifs
        · exact add_le_add le_rfl zero_le
        · exact le_rfl
      refine (MeasureTheory.lintegral_mono hstep_ih).trans ?_
      rw [MeasureTheory.lintegral_const, evalDist_apply_univ_eq_one, mul_one]

lemma detTrackedEval_withForkLog_squeezeWith_cached_miss (B : Nat)
    (firstLabels : List String) {F : Type} (modLimbs : Limbs4) (ofCanonical : Limbs4 → F)
    (fallback : F) (nonZero : Bool) (tr : ROTranscript) (label : String)
    (tape : List Digest32) (st : ROTrackState) (seed : Digest32)
    (hqr : st.cache (tr.buf ++ encodeFramedHeaderBytes transcriptTagRatchet label) = some seed)
    (hmiss : ∀ t < transcriptSqueezeMaxAttempts, ∃ d,
      st.cache (encodeExpandQueryBytes transcriptExpandDomainTag seed (UInt64.ofNat t)) = some d ∧
      digestAccepted modLimbs nonZero d = false) :
    let res := detTrackedEval B modLimbs firstLabels tape
      (withForkLog (ROTranscript.squeezeWith modLimbs ofCanonical fallback nonZero tr label)) st
    res.2 = st ∧
    res.1.1 = (fallback, ⟨transcriptRatchetDomainTag.toUTF8 ++ seed.toByteArray⟩) := by
  have h264 : (2 : Nat) ^ 64 = 18446744073709551616 := by norm_num
  have htr1 :
      detTrackedEval B modLimbs firstLabels tape (withForkLog (tr.ratchet label)) st =
      (((seed, ⟨transcriptRatchetDomainTag.toUTF8 ++ seed.toByteArray⟩),
        [tr.buf ++ encodeFramedHeaderBytes transcriptTagRatchet label]), st) := by
    dsimp only [ROTranscript.ratchet]
    rw [withForkLog_query_bind, detTrackedEval_query_bind, hqr]
    simp only [withForkLog_pure, pure_bind, detTrackedEval_pure]
  have hexp_loop : ∀ (k : Nat) (hk : k ≤ transcriptSqueezeMaxAttempts),
      detTrackedEval B modLimbs firstLabels tape
        (withForkLog (romSampleFromBase modLimbs ofCanonical fallback nonZero
          transcriptExpandDomainTag seed (UInt64.ofNat k) (transcriptSqueezeMaxAttempts - k))) st =
      (((fallback, UInt64.ofNat transcriptSqueezeMaxAttempts),
        List.ofFn fun i : Fin (transcriptSqueezeMaxAttempts - k) =>
          encodeExpandQueryBytes transcriptExpandDomainTag seed (UInt64.ofNat (k + i.val))), st) := by
    intro k hk
    induction hdiff : transcriptSqueezeMaxAttempts - k generalizing k with
    | zero =>
        have hkeq : k = transcriptSqueezeMaxAttempts := by omega
        subst hkeq
        simp only [romSampleFromBase, withForkLog_pure, detTrackedEval_pure, List.ofFn_zero]
    | succ d ih =>
        have hlt : k < transcriptSqueezeMaxAttempts := by omega
        dsimp only [romSampleFromBase]
        obtain ⟨dk, hcdk, hadk⟩ := hmiss k hlt
        rw [withForkLog_query_bind, detTrackedEval_query_bind, hcdk]
        have hcond : (Limbs4.lt (bytesTo255BitLimbs4 dk.toByteArray) modLimbs &&
            (!nonZero || !limbs4IsZero (bytesTo255BitLimbs4 dk.toByteArray))) = false := by
          simpa [digestAccepted] using hadk
        simp only [hcond, Bool.false_eq_true, ↓reduceIte]
        have hadd1 : UInt64.ofNat k + 1 = UInt64.ofNat (k + 1) := by
          apply UInt64.toNat_inj.mp
          have hk0 : k < 18446744073709551616 := by
            have : transcriptSqueezeMaxAttempts = 1024 := rfl; omega
          have hk1 : k + 1 < 18446744073709551616 := by
            have : transcriptSqueezeMaxAttempts = 1024 := rfl; omega
          rw [UInt64.toNat_add, UInt64.toNat_one, UInt64.toNat_ofNat', UInt64.toNat_ofNat', h264,
            Nat.mod_eq_of_lt hk0, Nat.mod_eq_of_lt hk1]
        rw [hadd1]
        have hih := ih (k + 1) (by omega) (by omega)
        rw [detTrackedEval_bind, hih, detTrackedEval_pure]
        refine congrArg (fun l => (((fallback, UInt64.ofNat transcriptSqueezeMaxAttempts), l), st)) ?_
        apply List.ext_getElem
        · simp [List.length_ofFn, Nat.add_comm]
        · intro i _ _
          cases i with
          | zero => simp
          | succ i' =>
              simp only [List.getElem_cons_succ, List.getElem_ofFn]
              exact congrArg (fun n => encodeExpandQueryBytes transcriptExpandDomainTag seed (UInt64.ofNat n)) (by omega)
  dsimp only [ROTranscript.squeezeWith]
  rw [withForkLog_bind, detTrackedEval_bind, htr1]
  dsimp only
  rw [withForkLog_bind, detTrackedEval_bind]
  dsimp only
  rw [detTrackedEval_bind]
  have hexp0 := hexp_loop 0 (Nat.zero_le _)
  simp only [Nat.sub_zero, show (UInt64.ofNat 0 : UInt64) = (0 : UInt64) from rfl] at hexp0
  rw [hexp0]
  simp only [withForkLog_pure, pure_bind, detTrackedEval_pure, List.append_nil]
  exact ⟨by simp, by simp⟩

/-! ### §3.4b RelaxedNIFS Generic Adaptive ROM Soundness -/

lemma isTotalQueryBound_withForkLog {ι α : Type} {roSpec : OracleSpec ι} :
    ∀ (oa : OracleComp roSpec α) (n : Nat),
      oa.IsTotalQueryBound n → (withForkLog oa).IsTotalQueryBound n := by
  intro oa
  induction oa using OracleComp.inductionOn with
  | pure x =>
      intro n _; rw [withForkLog_pure]; dsimp only [OracleComp.IsTotalQueryBound, OracleComp.IsQueryBound]; trivial
  | query_bind q k ih =>
      intro n hn
      rw [isTotalQueryBound_query_bind_iff] at hn
      rcases hn with ⟨hn0, hk⟩
      obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn0.ne'
      rw [withForkLog_query_bind, isTotalQueryBound_query_bind_iff]
      refine ⟨Nat.zero_lt_succ m, fun v => ?_⟩
      rw [← Nat.add_zero m]
      exact isTotalQueryBound_bind (ih v m (hk v)) fun p =>
        show (pure (p.1, q :: p.2) : OracleComp roSpec _).IsTotalQueryBound 0 from by
          dsimp only [OracleComp.IsTotalQueryBound, OracleComp.IsQueryBound]; trivial

lemma detTrackedEval_withForkLog_eq (B : Nat) (modLimbs : Limbs4) (firstLabels : List String)
    (tape : List Digest32) {α : Type} (oa : OracleComp Sha256ROSpec α) (st : ROTrackState) :
    let res := detTrackedEval B modLimbs firstLabels tape (withForkLog oa) st
    (res.1.1, res.2) = detTrackedEval B modLimbs firstLabels tape oa st := by
  induction oa using OracleComp.inductionOn generalizing st with
  | pure x => simp [withForkLog_pure, detTrackedEval_pure]
  | query_bind q k ih =>
      rw [withForkLog_query_bind, detTrackedEval_query_bind, detTrackedEval_query_bind]
      cases hq : st.cache.toFn q with
      | some v =>
          dsimp only
          rw [detTrackedEval_bind]
          have h1 := ih v st
          dsimp only at h1 ⊢
          rw [← h1]
          simp [detTrackedEval_pure]
      | none =>
          dsimp only
          rw [detTrackedEval_bind]
          have h1 := ih (tape.getD st.realized.size default)
            (roTrackStep B modLimbs firstLabels q (tape.getD st.realized.size default) st)
          dsimp only at h1 ⊢
          rw [← h1]
          simp [detTrackedEval_pure]

lemma one_le_wBlock1024_of_missed_1024 (modLimbs : Limbs4) (nonZero : Bool) (st : ROTrackState)
    (hwf : WellFormedWBlock 1024 modLimbs st) (seed : Digest32)
    (hmiss : ∀ t < 1024, ∃ d,
      st.cache.toFn (encodeExpandQueryBytes transcriptExpandDomainTag seed (UInt64.ofNat t)) = some d ∧
      digestAccepted modLimbs nonZero d = false) :
    1 ≤ wBlock 1024 st := by
  let k : Digest32 × Nat := (seed, 0)
  have h264 : UInt64.size = 18446744073709551616 := rfl
  have hmem_seen : ∀ t < 1024,
      encodeExpandQueryBytes transcriptExpandDomainTag seed (UInt64.ofNat t) ∈ st.seenExpand := by
    intro t ht
    obtain ⟨d, hd, _⟩ := hmiss t ht
    refine (hwf.seen_iff _).mpr ⟨by simp [hd], ?_⟩
    simp [isExpandQuery, expandSeedOf_encodeExpandQueryBytes]
  have hkey_pred : ∀ t < 1024,
      expandKeyPred 1024 k (encodeExpandQueryBytes transcriptExpandDomainTag seed (UInt64.ofNat t)) = true := by
    intro t ht
    have hlt : t < UInt64.size := by omega
    simp only [expandKeyPred, expandSeedOf_encodeExpandQueryBytes, beq_self_eq_true, k,
      UInt64.toNat_ofNat', Nat.mod_eq_of_lt hlt, Nat.div_eq_of_lt ht]
  have hk_active : k ∈ st.active := by
    refine (hwf.active_iff k).mpr ?_
    obtain ⟨d0, hd0, had0⟩ := hmiss 0 (by omega)
    exact ⟨encodeExpandQueryBytes transcriptExpandDomainTag seed (UInt64.ofNat 0),
      hmem_seen 0 (by omega), d0, hd0, hkey_pred 0 (by omega),
      digestAccepted_false_imp_true modLimbs nonZero d0 had0⟩
  have hk_not_killed : k ∉ st.killed := by
    intro hkill
    obtain ⟨q, hq_seen, d, hq_cache, hq_key, hq_acc⟩ := (hwf.killed_iff k).mp hkill
    dsimp only [expandKeyPred] at hq_key
    cases hexp : expandSeedOf q with
    | none => simp [hexp] at hq_key
    | some p =>
        rcases p with ⟨s, ctr⟩
        simp only [hexp, beq_iff_eq, Prod.mk.injEq, k] at hq_key
        rcases hq_key with ⟨rfl, hdiv⟩
        have hctr_lt : ctr.toNat < 1024 := by omega
        have hq_eq : q = encodeExpandQueryBytes transcriptExpandDomainTag s (UInt64.ofNat ctr.toNat) := by
          rw [UInt64.ofNat_toNat]
          exact (expandSeedOf_eq_some_iff q s ctr).mp hexp
        obtain ⟨d', hd', had'⟩ := hmiss ctr.toNat hctr_lt
        rw [hq_eq, hd'] at hq_cache
        have hd_eq : d' = d := Option.some.inj hq_cache
        subst hd_eq
        have hf := digestAccepted_false_imp_true modLimbs nonZero d' had'
        rw [hf] at hq_acc
        exact Bool.false_ne_true hq_acc
  have hk_mem : k ∈ st.active \ st.killed := Finset.mem_sdiff.mpr ⟨hk_active, hk_not_killed⟩
  let qf : Nat → ByteArray := fun t => encodeExpandQueryBytes transcriptExpandDomainTag seed (UInt64.ofNat t)
  have hsub : (Finset.range 1024).image qf ⊆ st.seenExpand.filter (fun q => expandKeyPred 1024 k q = true) := by
    intro q hq
    rcases Finset.mem_image.mp hq with ⟨t, ht, rfl⟩
    rw [Finset.mem_range] at ht
    exact Finset.mem_filter.mpr ⟨hmem_seen t ht, hkey_pred t ht⟩
  have hinj : Set.InjOn qf (Finset.range 1024) := by
    intro t1 ht1 t2 ht2 heq
    rw [Finset.mem_coe, Finset.mem_range] at ht1 ht2
    have h1 := congrArg expandSeedOf heq
    simp only [qf, expandSeedOf_encodeExpandQueryBytes, Option.some.injEq, Prod.mk.injEq] at h1
    have h2 := congrArg UInt64.toNat h1.2
    have hlt1 : t1 < UInt64.size := by omega
    have hlt2 : t2 < UInt64.size := by omega
    rw [UInt64.toNat_ofNat', UInt64.toNat_ofNat', Nat.mod_eq_of_lt hlt1, Nat.mod_eq_of_lt hlt2] at h2
    exact h2
  have hcard : 1024 ≤ st.counts k := by
    rw [hwf.counts_eq k]
    have hc := Finset.card_le_card hsub
    rw [Finset.card_image_of_injOn hinj, Finset.card_range] at hc
    exact hc
  have hpow : (1 : ℝ≥0∞) ≤ (1 / 2 : ℝ≥0∞) ^ (1024 - st.counts k) := by
    have hsub0 : 1024 - st.counts k = 0 := Nat.sub_eq_zero_of_le hcard
    rw [hsub0, pow_zero]
  dsimp only [wBlock]
  exact hpow.trans (Finset.single_le_sum (f := fun k => (1 / 2 : ℝ≥0∞) ^ (1024 - st.counts k))
    (fun _ _ => zero_le) hk_mem)

def FirstRatchetInjInv (firstLabels : List String) (st : ROTrackState) : Prop :=
  ∀ q1 q2 d, st.cache.toFn q1 = some d → st.cache.toFn q2 = some d →
    isExpandQuery q1 = false → isExpandQuery q2 = false →
    isFirstRatchetQuery firstLabels q1 = true → isFirstRatchetQuery firstLabels q2 = true → q1 = q2

lemma firstRatchetInjInv_empty (firstLabels : List String) :
    FirstRatchetInjInv firstLabels {} := by
  intro q1 _ _ h1; simp at h1

lemma firstRatchetInjInv_step (B : Nat) (modLimbs : Limbs4) (firstLabels : List String)
    (q : ByteArray) (d : Digest32) (st : ROTrackState)
    (hfo : ForbOrderInv firstLabels st) (hinv : FirstRatchetInjInv firstLabels st)
    (hforb : (roTrackStep B modLimbs firstLabels q d st).forbHit = false) :
    FirstRatchetInjInv firstLabels (roTrackStep B modLimbs firstLabels q d st) := by
  rw [roTrackStep_forbHit, Bool.or_eq_false_iff, decide_eq_false_iff_not] at hforb
  rcases hforb with ⟨_, hd_nf⟩
  intro q1 q2 d' h1 h2 he1 he2 hf1 hf2
  rw [roTrackStep_cache] at h1 h2
  change Function.update st.cache.toFn q (some d) q1 = some d' at h1
  change Function.update st.cache.toFn q (some d) q2 = some d' at h2
  by_cases hq1 : q1 = q
  · subst hq1
    simp only [Function.update_self, Option.some.injEq] at h1
    subst h1
    by_cases hq2 : q2 = q1
    · exact hq2.symm
    · rw [Function.update_of_ne hq2] at h2
      have hreach : d ∈ st.reachable := hfo.reach_mem q2 d h2 (by simp [he2]) (Or.inl hf2)
      exact False.elim (hd_nf (hfo.reach_sub hreach))
  · rw [Function.update_of_ne hq1] at h1
    by_cases hq2 : q2 = q
    · subst hq2
      simp only [Function.update_self, Option.some.injEq] at h2
      subst h2
      have hreach : d ∈ st.reachable := hfo.reach_mem q1 d h1 (by simp [he1]) (Or.inl hf1)
      exact False.elim (hd_nf (hfo.reach_sub hreach))
    · rw [Function.update_of_ne hq2] at h2
      exact hinv q1 q2 d' h1 h2 he1 he2 hf1 hf2

lemma detTrackedEval_firstRatchetInjInv (B : Nat) (modLimbs : Limbs4)
    (firstLabels : List String) (tape : List Digest32) {α : Type}
    (oa : OracleComp Sha256ROSpec α) (st : ROTrackState)
    (hwf : WellFormedWBlock B modLimbs st) (hc : CacheTapeInv tape st)
    (hfo : st.forbHit = false → ForbOrderInv firstLabels st)
    (hinv : st.forbHit = false → FirstRatchetInjInv firstLabels st) :
    (detTrackedEval B modLimbs firstLabels tape oa st).2.forbHit = false →
      FirstRatchetInjInv firstLabels (detTrackedEval B modLimbs firstLabels tape oa st).2 := by
  induction oa using OracleComp.inductionOn generalizing st with
  | pure x => simpa [detTrackedEval_pure] using hinv
  | query_bind q k ih =>
      rw [detTrackedEval_query_bind]
      cases hq : st.cache.toFn q with
      | some v => exact ih v st hwf hc hfo hinv
      | none =>
          dsimp only
          intro hfh
          let d := tape.getD st.realized.size default
          let st1 := roTrackStep B modLimbs firstLabels q d st
          have hst1_nf : st1.forbHit = false := by
            by_contra htf
            have htf' : st1.forbHit = true := by cases h : st1.forbHit <;> simp_all
            have hinv1 := (detTrackedEval_invariants B modLimbs firstLabels tape (k d) st1
              (wellFormedWBlock_step B modLimbs firstLabels q d st hq hwf)
              (cacheTapeInv_step B modLimbs firstLabels tape q st hq hc)
              (fun h => forbOrderInv_step B modLimbs firstLabels tape q st hq hc (hfo (by
                rw [roTrackStep_forbHit, Bool.or_eq_false_iff] at h; exact h.1)) h)).2.2.2 htf'
            rw [hinv1] at hfh
            exact absurd hfh (by decide)
          have hst_nf : st.forbHit = false := by
            rw [roTrackStep_forbHit, Bool.or_eq_false_iff] at hst1_nf; exact hst1_nf.1
          exact ih d st1
            (wellFormedWBlock_step B modLimbs firstLabels q d st hq hwf)
            (cacheTapeInv_step B modLimbs firstLabels tape q st hq hc)
            (fun h => forbOrderInv_step B modLimbs firstLabels tape q st hq hc (hfo hst_nf) h)
            (fun h => firstRatchetInjInv_step B modLimbs firstLabels q d st (hfo hst_nf) (hinv hst_nf) h)
            hfh

lemma lintegral_finset_sum_top {α β : Type} [MeasurableSpace α] [DiscreteMeasurableSpace α]
    (μ : MeasureTheory.Measure α) (s : Finset β) (f : β → α → ℝ≥0∞) :
    (∫⁻ x : α, (∑ i ∈ s, f i x) ∂μ) = ∑ i ∈ s, (∫⁻ x : α, f i x ∂μ) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
      simp only [Finset.sum_insert ha]
      rw [MeasureTheory.lintegral_add_left Measurable.of_discrete, ih]

lemma digest32_pair_eq_prEvent (j i k : Nat) (hik : i < k) (hk : k < j) :
    Pr{let l ← sampleList (Ans := Digest32) j}[decide (l.getD i default = l.getD k default) = true] =
      1 / (2 ^ 256 : ℝ≥0∞) := by
  induction j generalizing i k with
  | zero => omega
  | succ n ih =>
      rw [show sampleList (Ans := Digest32) (n + 1) =
        (do let d ← $ᵗ Digest32; let l ← sampleList n; pure (d :: l)) from rfl]
      cases i with
      | zero =>
          cases k with
          | zero => omega
          | succ k' =>
              have hk' : k' < n := by omega
              let : MeasurableSpace Digest32 := ⊤
              let : MeasurableSpace (List Digest32) := ⊤
              rw [prEvent_bind_eq_lintegral_of_discrete]
              have hinner : ∀ d : Digest32,
                  Pr{let x ← (do let l ← sampleList n; pure (d :: l))}[
                    decide (x.getD 0 default = x.getD (k' + 1) default) = true] =
                  ∫⁻ l : List Digest32,
                    (if l.getD k' default = d then (1 : ℝ≥0∞) else 0) ∂𝒟[sampleList n] := by
                intro d
                rw [prEvent_bind_eq_lintegral_of_discrete]
                refine MeasureTheory.lintegral_congr_ae (Filter.Eventually.of_forall fun l => ?_)
                simp only [prEvent_pure, List.getD_cons_zero, List.getD_cons_succ, decide_eq_true_eq]
                by_cases hdl : l.getD k' default = d <;> simp [eq_comm]
              simp_rw [hinner]
              rw [MeasureTheory.lintegral_fintype]
              simp only [SampleableType.evalDist_uniformSample, ProbabilityTheory.uniformOn_univ_apply_singleton,
                digest32_card, Nat.cast_pow, Nat.cast_ofNat]
              rw [← Finset.sum_mul, ← lintegral_finset_sum_top]
              have hsum_one : ∀ l : List Digest32,
                  (∑ x : Digest32, if l.getD k' default = x then (1 : ℝ≥0∞) else 0) = 1 := fun l => by
                simp only [Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
              simp_rw [hsum_one]
              rw [MeasureTheory.lintegral_const, evalDist_apply_univ_eq_one, one_mul, one_mul, one_div]
      | succ i' =>
          cases k with
          | zero => omega
          | succ k' =>
              have hik' : i' < k' := by omega
              have hk' : k' < n := by omega
              have hih := ih i' k' hik' hk'
              let : MeasurableSpace Digest32 := ⊤
              let : MeasurableSpace (List Digest32) := ⊤
              rw [prEvent_bind_eq_lintegral_of_discrete]
              have hinner : ∀ d : Digest32,
                  Pr{let x ← (do let l ← sampleList n; pure (d :: l))}[
                    decide (x.getD (i' + 1) default = x.getD (k' + 1) default) = true] =
                  1 / (2 ^ 256 : ℝ≥0∞) := by
                intro d
                rw [← hih, prEvent_bind_eq_lintegral_of_discrete, prEvent_eq_evalDist_of_discrete,
                  ← one_mul (𝒟[sampleList n] _),
                  ← MeasureTheory.lintegral_indicator_const (c := (1 : ℝ≥0∞)) MeasurableSet.of_discrete]
                refine MeasureTheory.lintegral_congr_ae (Filter.Eventually.of_forall fun l => ?_)
                simp only [prEvent_pure, List.getD_cons_succ, decide_eq_true_eq, Set.indicator, Set.mem_ofPred_eq]
              simp_rw [hinner]
              rw [MeasureTheory.lintegral_const, evalDist_apply_univ_eq_one, mul_one]

lemma lintegral_pairs_sampleList (j : Nat) :
    let : MeasurableSpace (List Digest32) := ⊤
    (∫⁻ l : List Digest32,
      (∑ i : Fin j, ∑ k : Fin j,
        if i ≠ k ∧ l.getD i.val default = l.getD k.val default then (1 : ℝ≥0∞) else 0)
      ∂𝒟[sampleList (Ans := Digest32) j]) ≤
      ((j * (j - 1) : Nat) : ℝ≥0∞) / (2 ^ 256 : ℝ≥0∞) := by
  dsimp only
  let : MeasurableSpace (List Digest32) := ⊤
  rw [lintegral_finset_sum_top]
  have hrow : ∀ i : Fin j,
      (∫⁻ l : List Digest32,
        (∑ k : Fin j, if i ≠ k ∧ l.getD i.val default = l.getD k.val default then (1 : ℝ≥0∞) else 0)
        ∂𝒟[sampleList (Ans := Digest32) j]) ≤
      ((j - 1 : Nat) : ℝ≥0∞) * (1 / (2 ^ 256 : ℝ≥0∞)) := by
    intro i
    rw [lintegral_finset_sum_top]
    have hcell : ∀ k : Fin j,
        (∫⁻ l : List Digest32,
          (if i ≠ k ∧ l.getD i.val default = l.getD k.val default then (1 : ℝ≥0∞) else 0)
          ∂𝒟[sampleList (Ans := Digest32) j]) ≤
        (if i ≠ k then (1 / (2 ^ 256 : ℝ≥0∞)) else 0) := by
      intro k
      by_cases hik : i = k
      · subst hik; simp
      · simp only [hik, ne_eq, not_false_eq_true, ↓reduceIte]
        have hlt_or : i.val < k.val ∨ k.val < i.val := lt_or_gt_of_ne (fun h => hik (Fin.ext h))
        have hpr : Pr{let l ← sampleList (Ans := Digest32) j}[decide (l.getD i.val default = l.getD k.val default) = true] =
            1 / (2 ^ 256 : ℝ≥0∞) := by
          rcases hlt_or with hlt | hlt
          · exact digest32_pair_eq_prEvent j i.val k.val hlt k.isLt
          · have h1 := digest32_pair_eq_prEvent j k.val i.val hlt i.isLt
            convert h1 using 3
            ext l; simp [eq_comm]
        rw [prEvent_eq_evalDist_of_discrete, ← one_mul (𝒟[sampleList j] _),
          ← MeasureTheory.lintegral_indicator_const (c := (1 : ℝ≥0∞))
            MeasurableSet.of_discrete] at hpr
        refine (MeasureTheory.lintegral_congr_ae (Filter.Eventually.of_forall fun l => ?_)).symm.le.trans hpr.le
        by_cases hde : l.getD i.val default = l.getD k.val default
        · simp [Set.indicator]
        · simp [Set.indicator]
    refine (Finset.sum_le_sum fun k _ => hcell k).trans ?_
    have hsum_ite : (∑ k : Fin j, if i ≠ k then (1 / (2 ^ 256 : ℝ≥0∞)) else 0) =
        ((j - 1 : Nat) : ℝ≥0∞) * (1 / (2 ^ 256 : ℝ≥0∞)) := by
      rw [← Finset.sum_filter]
      have hcard : (Finset.univ.filter fun k : Fin j => i ≠ k).card = j - 1 := by
        have hcompl : Finset.univ.filter (fun k : Fin j => i ≠ k) = Finset.univ.erase i := by
          ext k; simp [ne_comm]
        rw [hcompl, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_fin]
      rw [Finset.sum_const, hcard, nsmul_eq_mul]
    rw [hsum_ite]
  refine (Finset.sum_le_sum fun i _ => hrow i).trans_eq ?_
  rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul, ← mul_assoc, ← Nat.cast_mul,
    one_div, div_eq_mul_inv]

lemma three_mul_sum_mul_sub_one_le (Q : Nat) :
    3 * (∑ j ∈ Finset.range Q, j * (j - 1)) ≤ Q ^ 3 := by
  have heq : 3 * (∑ j ∈ Finset.range Q, j * (j - 1)) = Q * (Q - 1) * (Q - 2) := by
    induction Q with
    | zero => simp
    | succ n ih =>
        rcases n with _ | _ | k
        · simp
        · simp [Finset.sum_range_succ]
        · rw [Finset.sum_range_succ, Nat.mul_add, ih]
          have h1 : k + 1 + 1 - 1 = k + 1 := by omega
          have h2 : k + 1 + 1 - 2 = k := by omega
          have h3 : k + 1 + 1 + 1 - 1 = k + 2 := by omega
          have h4 : k + 1 + 1 + 1 - 2 = k + 1 := by omega
          rw [h1, h2, h3, h4]
          ring
  rw [heq]
  calc Q * (Q - 1) * (Q - 2) ≤ Q * Q * Q :=
        Nat.mul_le_mul (Nat.mul_le_mul le_rfl (Nat.sub_le _ _)) (Nat.sub_le _ _)
    _ = Q ^ 3 := by ring

lemma sha256BirthdayBound_ge_one_of_le (Q : Nat) (hQ : 3 * 2 ^ 127 ≤ Q) :
    (1 : ℝ≥0∞) ≤ sha256BirthdayBound (Q + 2 * (1 + transcriptSqueezeMaxAttempts)) := by
  dsimp only [sha256BirthdayBound]
  have hnum : (2 * 2 ^ 256 : Nat) ≤ (Q + 2 * (1 + transcriptSqueezeMaxAttempts) + 2) *
      (Q + 2 * (1 + transcriptSqueezeMaxAttempts) + 1) := by
    have h1 : 3 * 2 ^ 127 ≤ Q + 2 * (1 + transcriptSqueezeMaxAttempts) + 2 := by omega
    have h2 : 3 * 2 ^ 127 ≤ Q + 2 * (1 + transcriptSqueezeMaxAttempts) + 1 := by omega
    calc 2 * 2 ^ 256 = 8 * (2 ^ 127 * 2 ^ 127) := by ring
      _ ≤ 9 * (2 ^ 127 * 2 ^ 127) := by omega
      _ = (3 * 2 ^ 127) * (3 * 2 ^ 127) := by ring
      _ ≤ (Q + 2 * (1 + transcriptSqueezeMaxAttempts) + 2) *
            (Q + 2 * (1 + transcriptSqueezeMaxAttempts) + 1) := Nat.mul_le_mul h1 h2
  have hpos : (2 * 2 ^ 256 : ℝ≥0∞) ≠ 0 := by norm_num
  have htop : (2 * 2 ^ 256 : ℝ≥0∞) ≠ ⊤ := by norm_num
  rw [ENNReal.le_div_iff_mul_le (Or.inl hpos) (Or.inl htop), one_mul]
  exact_mod_cast hnum


lemma detTrackedEval_realized_has_birth (B : Nat) (modLimbs : Limbs4)
    (firstLabels : List String) (tape : List Digest32) {α : Type}
    (oa : OracleComp Sha256ROSpec α) (st : ROTrackState)
    (hc : CacheTapeInv tape st)
    (hb : ∀ k < st.realized.size, ∃ q, st.births q = some k) :
    ∀ k < (detTrackedEval B modLimbs firstLabels tape oa st).2.realized.size,
      ∃ q, (detTrackedEval B modLimbs firstLabels tape oa st).2.births q = some k := by
  induction oa using OracleComp.inductionOn generalizing st with
  | pure x =>
      simpa [detTrackedEval_pure] using hb
  | query_bind q k ih =>
      rw [detTrackedEval_query_bind]
      cases hq : st.cache.toFn q with
      | some v => exact ih v st hc hb
      | none =>
          dsimp only
          let d := tape.getD st.realized.size default
          let st1 := roTrackStep B modLimbs firstLabels q d st
          have hc1 : CacheTapeInv tape st1 := cacheTapeInv_step B modLimbs firstLabels tape q st hq hc
          have hb1 : ∀ i < st1.realized.size, ∃ q', st1.births q' = some i := by
            intro i hi
            rw [roTrackStep_realized, Array.size_push] at hi
            rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hi_lt | rfl
            · obtain ⟨q', hq'⟩ := hb i hi_lt
              have hne : q' ≠ q := by
                intro heq; subst heq
                have hnone := (hc.none_iff q').mp hq
                rw [hq'] at hnone; cases hnone
              refine ⟨q', ?_⟩
              simp only [st1, roTrackStep, Function.update_of_ne hne, hq']
            · refine ⟨q, ?_⟩
              simp only [st1, roTrackStep, Function.update_self]
          exact ih d st1 hc1 hb1

lemma scanExpand_eq_of_lt (modLimbs : Limbs4) (nonZero : Bool) (ans1 ans2 : List Digest32)
    (L : Nat) (hagree : ∀ i < L, ans1.getD i default = ans2.getD i default) :
    ∀ (rem : Nat) (slots : List Nat),
      (∀ s ∈ slots, s < L) →
      scanExpand modLimbs nonZero ans1 rem slots = scanExpand modLimbs nonZero ans2 rem slots
  | 0, _ => fun _ => by simp [scanExpand]
  | _ + 1, [] => fun _ => by simp [scanExpand]
  | rem + 1, s :: rest => fun hlt => by
      have hs : s < L := hlt s (by simp)
      have hrest : ∀ t ∈ rest, t < L := fun t ht => hlt t (by simp [ht])
      have hd : ans1.getD s default = ans2.getD s default := hagree s hs
      have ih := scanExpand_eq_of_lt modLimbs nonZero ans1 ans2 L hagree rem rest hrest
      simp only [scanExpand, hd, ih]

lemma scanSqueeze_eq_of_lt (modLimbs : Limbs4) (nonZero : Bool) (ans1 ans2 : List Digest32)
    (L : Nat) (hagree : ∀ i < L, ans1.getD i default = ans2.getD i default)
    (slots : List Nat) (hlt : ∀ s ∈ slots, s < L) :
    scanSqueeze modLimbs nonZero ans1 slots = scanSqueeze modLimbs nonZero ans2 slots := by
  rcases slots with _ | ⟨r, rest⟩
  · simp [scanSqueeze]
  · have hrest : ∀ s ∈ rest, s < L := fun s hs => hlt s (by simp [hs])
    simp only [scanSqueeze, scanExpand_eq_of_lt modLimbs nonZero ans1 ans2 L hagree
      transcriptSqueezeMaxAttempts rest hrest]


/-! ### 3.4b Generic Multi-Round ROM Rewinding (`CanonLeafSlots`, `romTreeCollect`, Disjoint `expectedCalls`, `IPABirthTree`, `SpartanStage4Tree`) (`private`) -/

lemma sha256BirthdayBound_mono {m n : Nat} (hmn : m ≤ n) :
    sha256BirthdayBound m ≤ sha256BirthdayBound n := by
  dsimp only [sha256BirthdayBound]
  gcongr

lemma lt_three_pow127_of_sha256BirthdayBound_lt_one {M : Nat}
    (hM : sha256BirthdayBound M < 1) : M < 3 * 2 ^ 127 := by
  by_contra hle
  have hge : 3 * 2 ^ 127 ≤ M := Nat.le_of_not_lt hle
  have h1 : (1 : ℝ≥0∞) ≤ sha256BirthdayBound M := by
    dsimp only [sha256BirthdayBound]
    have hnum : (2 * 2 ^ 256 : Nat) ≤ (M + 2) * (M + 1) := by
      calc 2 * 2 ^ 256 = 8 * (2 ^ 127 * 2 ^ 127) := by ring
        _ ≤ 9 * (2 ^ 127 * 2 ^ 127) := by omega
        _ = (3 * 2 ^ 127) * (3 * 2 ^ 127) := by ring
        _ ≤ (M + 2) * (M + 1) := Nat.mul_le_mul (by omega) (by omega)
    rw [ENNReal.le_div_iff_mul_le (Or.inl (by norm_num)) (Or.inl (by norm_num)), one_mul]
    exact_mod_cast hnum
  exact (not_lt_of_ge h1) hM

lemma pAcc_le_500001_div_1000000 (nMod : Nat)
    (hTight : nMod < 2 ^ 254 + 2 ^ 127) (hPos : 1 < nMod) (nonZero : Bool) :
    ((if nonZero then nMod - 1 else nMod : Nat) : ℝ≥0∞) *
      ((2 : ℝ≥0∞) / (2 ^ 256 : ℝ≥0∞)) ≤ (500001 : ℝ≥0∞) / (1000000 : ℝ≥0∞) := by
  let N := if nonZero then nMod - 1 else nMod
  have hNle : N < 2 ^ 254 + 2 ^ 127 := by
    dsimp only [N]; cases nonZero <;> simp <;> omega
  have hnum : N * 2 * 1000000 ≤ 500001 * 2 ^ 256 := by
    have hpow : 2 ^ 256 = 4 * 2 ^ 254 := by ring
    have h127 : 2 ^ 254 = 2 ^ 127 * 2 ^ 127 := by ring
    have h2127 : (2000000 : Nat) < 4 * 2 ^ 127 := by decide
    nlinarith
  change (N : ℝ≥0∞) * ((2 : ℝ≥0∞) / (2 ^ 256 : ℝ≥0∞)) ≤ (500001 : ℝ≥0∞) / (1000000 : ℝ≥0∞)
  rw [← mul_div_assoc]
  calc ((N : ℝ≥0∞) * 2) / (2 ^ 256 : ℝ≥0∞)
      = ((N : ℝ≥0∞) * 2 * 1000000) / ((2 ^ 256 : ℝ≥0∞) * 1000000) := by
          rw [ENNReal.mul_div_mul_right _ _ (by norm_num) (by norm_num)]
    _ ≤ (500001 * (2 ^ 256 : ℝ≥0∞)) / ((2 ^ 256 : ℝ≥0∞) * 1000000) := by
          refine ENNReal.div_le_div_right ?_ _
          calc (N : ℝ≥0∞) * 2 * 1000000 = ((N * 2 * 1000000 : Nat) : ℝ≥0∞) := by push_cast; ring
            _ ≤ ((500001 * 2 ^ 256 : Nat) : ℝ≥0∞) := by exact_mod_cast hnum
            _ = 500001 * (2 ^ 256 : ℝ≥0∞) := by push_cast; ring
    _ = (500001 : ℝ≥0∞) / (1000000 : ℝ≥0∞) := by
          rw [mul_comm (2 ^ 256 : ℝ≥0∞) 1000000,
            ENNReal.mul_div_mul_right _ _ (by positivity) (by finiteness)]

lemma card_filter_eq_le_one_add_ordered_pairs {j : Nat} (pref : List Digest32)
    (seed : Digest32) :
    ((Finset.univ : Finset (Fin j)).filter (fun b => pref.getD b.val default = seed)).card ≤
      1 + ∑ i : Fin j, ∑ k : Fin j,
        if i ≠ k ∧ pref.getD i.val default = pref.getD k.val default then 1 else 0 := by
  let S := (Finset.univ : Finset (Fin j)).filter (fun b => pref.getD b.val default = seed)
  change S.card ≤ _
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
      ∑ i ∈ S, ∑ k : Fin j,
        if i ≠ k ∧ pref.getD i.val default = pref.getD k.val default then 1 else 0 := by
    refine Finset.sum_le_sum fun i hi => ?_
    have hsame : ∑ k ∈ S, (if i ≠ k then 1 else 0) =
        ∑ k ∈ S, (if i ≠ k ∧ pref.getD i.val default = pref.getD k.val default then 1 else 0) := by
      refine Finset.sum_congr rfl fun k hk => ?_
      have hiS : pref.getD i.val default = seed := (Finset.mem_filter.mp hi).2
      have hkS : pref.getD k.val default = seed := (Finset.mem_filter.mp hk).2
      rw [hiS, hkS]
      by_cases hik : i = k <;> simp [hik]
    rw [hsame]
    exact Finset.sum_le_sum_of_subset (Finset.subset_univ S)
  exact hstep1.trans (Finset.sum_le_sum_of_subset (Finset.subset_univ S))

lemma sum_ordered_pairs_sampleList_le (Q : Nat) (hQ : Q < 3 * 2 ^ 127) :
    let : MeasurableSpace (List Digest32) := ⊤
    ∑ j : Fin Q,
      (∫⁻ pref : List Digest32,
        (1 : ℝ≥0∞) + ∑ i : Fin j.val, ∑ k : Fin j.val,
          if i ≠ k ∧ pref.getD i.val default = pref.getD k.val default then (1 : ℝ≥0∞) else 0
        ∂𝒟[sampleList (Ans := Digest32) j.val]) ≤ 2 * (Q : ℝ≥0∞) := by
  dsimp only
  let : MeasurableSpace (List Digest32) := ⊤
  calc ∑ j : Fin Q,
        (∫⁻ pref : List Digest32,
          (1 : ℝ≥0∞) + ∑ i : Fin j.val, ∑ k : Fin j.val,
            if i ≠ k ∧ pref.getD i.val default = pref.getD k.val default then (1 : ℝ≥0∞) else 0
          ∂𝒟[sampleList (Ans := Digest32) j.val])
      = ∑ j : Fin Q,
          ((∫⁻ _pref, (1 : ℝ≥0∞) ∂𝒟[sampleList (Ans := Digest32) j.val]) +
            ∫⁻ pref : List Digest32, ∑ i : Fin j.val, ∑ k : Fin j.val,
              if i ≠ k ∧ pref.getD i.val default = pref.getD k.val default then (1 : ℝ≥0∞) else 0
              ∂𝒟[sampleList (Ans := Digest32) j.val]) := by
          refine Finset.sum_congr rfl fun j _ => ?_
          exact MeasureTheory.lintegral_add_left measurable_const _
    _ ≤ ∑ j : Fin Q, ((1 : ℝ≥0∞) + ↑(j.val * (j.val - 1)) / (2 ^ 256 : ℝ≥0∞)) := by
          refine Finset.sum_le_sum fun j _ => add_le_add ?_ (lintegral_pairs_sampleList j.val)
          rw [MeasureTheory.lintegral_const, one_mul]
          exact evalDist_apply_univ_le_one _
    _ = (Q : ℝ≥0∞) + ((∑ j ∈ Finset.range Q, (j * (j - 1) : Nat) : ℝ≥0∞) / (2 ^ 256 : ℝ≥0∞)) := by
          rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
            nsmul_eq_mul, mul_one]
          congr 1
          simp_rw [div_eq_mul_inv]
          rw [← Finset.sum_mul, Fin.sum_univ_eq_sum_range (fun n => ((n * (n - 1) : Nat) : ℝ≥0∞)) Q]
    _ ≤ (Q : ℝ≥0∞) + (Q : ℝ≥0∞) := by
          gcongr
          have hsum3 := three_mul_sum_mul_sub_one_le Q
          have hq2 : Q * Q ≤ 9 * 2 ^ 254 := by
            have : Q ≤ 3 * 2 ^ 127 - 1 := Nat.le_pred_of_lt hQ
            nlinarith
          have hnum : (∑ j ∈ Finset.range Q, j * (j - 1)) * 3 ≤ (Q * 2 ^ 256) * 3 := by
            calc (∑ j ∈ Finset.range Q, j * (j - 1)) * 3
                = 3 * ∑ j ∈ Finset.range Q, j * (j - 1) := Nat.mul_comm _ 3
              _ ≤ Q ^ 3 := hsum3
              _ = (Q * Q) * Q := by ring
              _ ≤ (9 * 2 ^ 254) * Q := Nat.mul_le_mul_right Q hq2
              _ ≤ (3 * 2 ^ 256) * Q := Nat.mul_le_mul_right Q (by norm_num)
              _ = (Q * 2 ^ 256) * 3 := by ring
          have hnat : ∑ j ∈ Finset.range Q, j * (j - 1) ≤ Q * 2 ^ 256 :=
            Nat.le_of_mul_le_mul_right hnum (by decide)
          rw [ENNReal.div_le_iff (by norm_num) (by norm_num)]
          exact_mod_cast hnat
    _ = 2 * (Q : ℝ≥0∞) := by ring


lemma prEvent_not_eq_one_sub {α : Type} (mx : ProbComp α) (P : α → Bool) :
    Pr{let a ← mx}[(!P a) = true] = 1 - Pr{let a ← mx}[P a = true] := by
  let : MeasurableSpace α := ⊤
  let : DiscreteMeasurableSpace α := ⟨fun _ => trivial⟩
  rw [prEvent_eq_evalDist_of_discrete, prEvent_eq_evalDist_of_discrete]
  have hcomp : {a : α | (!P a) = true} = ({a : α | P a = true})ᶜ := by
    ext a; simp
  rw [hcomp, MeasureTheory.measure_compl MeasurableSet.of_discrete (MeasureTheory.measure_ne_top _ _),
    evalDist_apply_univ_eq_one]


def scanSqueezeSeq (modLimbs : Limbs4) :
    List Bool → List Digest32 → List Nat → Option (List (Nat × Nat) × List Nat)
  | [], _, slots => some ([], slots)
  | nz :: nzs, ans, slots => do
      let (b_r, b_e, tail) ← scanSqueeze modLimbs nz ans slots
      let (rest, tail') ← scanSqueezeSeq modLimbs nzs ans tail
      pure ((b_r, b_e) :: rest, tail')

lemma scanExpand_tail_subset (modLimbs : Limbs4) (nonZero : Bool) (ans : List Digest32) :
    ∀ (rem : Nat) (slots : List Nat) {e : Nat} {tail : List Nat},
      scanExpand modLimbs nonZero ans rem slots = some (e, tail) →
      e ∈ slots ∧ ∀ s ∈ tail, s ∈ slots
  | 0, _, _, _, h => by simp [scanExpand] at h
  | _ + 1, [], _, _, h => by simp [scanExpand] at h
  | rem + 1, s :: rest, e, tail, h => by
      dsimp only [scanExpand] at h
      split_ifs at h with hacc
      · rcases Option.some.inj h with ⟨rfl, rfl⟩
        exact ⟨by simp, fun x hx => by simp [hx]⟩
      · obtain ⟨he, htail⟩ := scanExpand_tail_subset modLimbs nonZero ans rem rest h
        exact ⟨by simp [he], fun x hx => by simp [htail x hx]⟩

lemma scanSqueeze_tail_subset (modLimbs : Limbs4) (nonZero : Bool) (ans : List Digest32)
    (slots : List Nat) {b_r b_e : Nat} {tail : List Nat}
    (h : scanSqueeze modLimbs nonZero ans slots = some (b_r, b_e, tail)) :
    b_r ∈ slots ∧ b_e ∈ slots ∧ ∀ s ∈ tail, s ∈ slots := by
  rcases slots with _ | ⟨r, rest⟩
  · simp [scanSqueeze] at h
  · dsimp only [scanSqueeze] at h
    cases hexp : scanExpand modLimbs nonZero ans transcriptSqueezeMaxAttempts rest with
    | none => simp [hexp] at h
    | some p =>
        rcases p with ⟨e', tail'⟩
        have h' : (r, e', tail') = (b_r, b_e, tail) :=
          Option.some.inj (by simpa [hexp] using h)
        rcases h' with ⟨rfl, rfl, rfl⟩
        obtain ⟨he, hsub⟩ := scanExpand_tail_subset modLimbs nonZero ans transcriptSqueezeMaxAttempts rest hexp
        exact ⟨by simp, by simp [he], fun s hs => by simp [hsub s hs]⟩

lemma scanSqueezeSeq_eq_of_lt (modLimbs : Limbs4) (ans1 ans2 : List Digest32)
    (L : Nat) (hagree : ∀ i < L, ans1.getD i default = ans2.getD i default) :
    ∀ (nzs : List Bool) (slots : List Nat),
      (∀ s ∈ slots, s < L) →
      scanSqueezeSeq modLimbs nzs ans1 slots = scanSqueezeSeq modLimbs nzs ans2 slots
  | [], _, _ => rfl
  | nz :: nzs, slots, hlt => by
      dsimp only [scanSqueezeSeq]
      rw [scanSqueeze_eq_of_lt modLimbs nz ans1 ans2 L hagree slots hlt]
      cases hsq : scanSqueeze modLimbs nz ans2 slots with
      | none => rfl
      | some p =>
          rcases p with ⟨b_r, b_e, tail⟩
          have hsub := (scanSqueeze_tail_subset modLimbs nz ans2 slots hsq).2.2
          have hlt_tail : ∀ s ∈ tail, s < L := fun s hs => hlt s (hsub s hs)
          change (Option.bind (some (b_r, b_e, tail)) _) = (Option.bind (some (b_r, b_e, tail)) _)
          dsimp only [Option.bind]
          rw [scanSqueezeSeq_eq_of_lt modLimbs ans1 ans2 L hagree nzs tail hlt_tail]

lemma scanSqueezeArrayLoop_eq_of_lt (modLimbs : Limbs4) (ans1 ans2 : List Digest32)
    (L : Nat) (hagree : ∀ i < L, ans1.getD i default = ans2.getD i default) :
    ∀ (m : Nat) (slots : List Nat),
      (∀ s ∈ slots, s < L) →
      scanSqueezeArrayLoop modLimbs ans1 m slots = scanSqueezeArrayLoop modLimbs ans2 m slots
  | 0, _, _ => rfl
  | m + 1, slots, hlt => by
      dsimp only [scanSqueezeArrayLoop]
      rw [scanExpand_eq_of_lt modLimbs false ans1 ans2 L hagree transcriptSqueezeMaxAttempts slots hlt]
      cases hexp : scanExpand modLimbs false ans2 transcriptSqueezeMaxAttempts slots with
      | none => rfl
      | some p =>
          rcases p with ⟨e, tail⟩
          have hsub := (scanExpand_tail_subset modLimbs false ans2 transcriptSqueezeMaxAttempts slots hexp).2
          have hlt_tail : ∀ s ∈ tail, s < L := fun s hs => hlt s (hsub s hs)
          change (Option.bind (some (e, tail)) _) = (Option.bind (some (e, tail)) _)
          dsimp only [Option.bind]
          rw [scanSqueezeArrayLoop_eq_of_lt modLimbs ans1 ans2 L hagree m tail hlt_tail]

lemma scanSqueezeArray_eq_of_lt (modLimbs : Limbs4) (ans1 ans2 : List Digest32)
    (L : Nat) (hagree : ∀ i < L, ans1.getD i default = ans2.getD i default)
    (n : Nat) (slots : List Nat) (hlt : ∀ s ∈ slots, s < L) :
    scanSqueezeArray modLimbs ans1 n slots = scanSqueezeArray modLimbs ans2 n slots := by
  rcases slots with _ | ⟨r, rest⟩
  · simp [scanSqueezeArray]
  · have hrest : ∀ s ∈ rest, s < L := fun s hs => hlt s (by simp [hs])
    simp only [scanSqueezeArray, scanSqueezeArrayLoop_eq_of_lt modLimbs ans1 ans2 L hagree n rest hrest]

lemma scanSqueezeArray_tail_subset (modLimbs : Limbs4) (ans : List Digest32) :
    ∀ (n : Nat) (slots : List Nat) {r : Nat} {es tail : List Nat},
      scanSqueezeArray modLimbs ans n slots = some (r, es, tail) →
      r ∈ slots ∧ (∀ e ∈ es, e ∈ slots) ∧ ∀ s ∈ tail, s ∈ slots := by
  intro n slots r es tail h
  have hloop : ∀ (m : Nat) (s : List Nat) {es' t' : List Nat},
      scanSqueezeArrayLoop modLimbs ans m s = some (es', t') →
      (∀ e ∈ es', e ∈ s) ∧ ∀ x ∈ t', x ∈ s := by
    intro m
    induction m with
    | zero =>
        intro s es' t' hl
        simp only [scanSqueezeArrayLoop, Option.some.injEq, Prod.mk.injEq] at hl
        rcases hl with ⟨rfl, rfl⟩
        exact ⟨fun _ h0 => (by cases h0), fun _ hx => hx⟩
    | succ m' ih =>
        intro s es' t' hl
        dsimp only [scanSqueezeArrayLoop] at hl
        cases hexp : scanExpand modLimbs false ans transcriptSqueezeMaxAttempts s with
        | none => simp [hexp] at hl
        | some p1 =>
            rcases p1 with ⟨e1, tail1⟩
            rw [hexp] at hl
            cases hrec : scanSqueezeArrayLoop modLimbs ans m' tail1 with
            | none => simp [hrec] at hl
            | some p2 =>
                rcases p2 with ⟨es2, t2⟩
                have hl' : ([e1] ++ es2, t2) = (es', t') :=
                  Option.some.inj (by simpa [hrec] using hl)
                rcases hl' with ⟨rfl, rfl⟩
                obtain ⟨he1, hsub1⟩ := scanExpand_tail_subset modLimbs false ans transcriptSqueezeMaxAttempts s hexp
                obtain ⟨hes2, ht2⟩ := ih tail1 hrec
                exact ⟨fun x hx => by
                  simp only [List.singleton_append, List.mem_cons] at hx
                  rcases hx with rfl | hx
                  · exact he1
                  · exact hsub1 x (hes2 x hx),
                  fun x hx => hsub1 x (ht2 x hx)⟩
  rcases slots with _ | ⟨r0, rest⟩
  · simp [scanSqueezeArray] at h
  · dsimp only [scanSqueezeArray] at h
    cases hl : scanSqueezeArrayLoop modLimbs ans n rest with
    | none => simp [hl] at h
    | some p =>
        rcases p with ⟨es0, t0⟩
        have h' : (r0, es0, t0) = (r, es, tail) := Option.some.inj (by simpa [hl] using h)
        rcases h' with ⟨rfl, rfl, rfl⟩
        obtain ⟨hes, ht⟩ := hloop n rest hl
        exact ⟨by simp, fun e he => by simp [hes e he], fun s hs => by simp [ht s hs]⟩

structure SqueezeSpec where
  nonZero : Bool
  tNeed : Nat

structure ParsedSlots (D : Nat) where
  brs : Fin D → Nat
  bes : Fin D → Nat
  preBrs : List Nat
  preBes : List Nat

def listStrictlyIncBool : List Nat → Bool
  | [] => true
  | [_] => true
  | a :: b :: rest => (a < b) && listStrictlyIncBool (b :: rest)

lemma listStrictlyIncBool_iff_chain : ∀ l : List Nat,
    listStrictlyIncBool l = true ↔ l.IsChain (· < ·) := by
  intro l
  induction l with
  | nil => simp [listStrictlyIncBool]
  | cons a t ih =>
      cases t with
      | nil => simp [listStrictlyIncBool]
      | cons b rest =>
          simp only [listStrictlyIncBool, Bool.and_eq_true, decide_eq_true_eq,
            List.isChain_cons_cons, ih]

def canonLeafSlots {D : Nat} (tape : List Digest32) (ps : ParsedSlots D) : Bool :=
  let allBrs := ps.preBrs ++ List.ofFn ps.brs
  let allBes := ps.preBes ++ List.ofFn ps.bes
  listStrictlyIncBool allBrs &&
  (List.finRange D).all (fun i => decide (ps.brs i < ps.bes i ∧ ps.bes i < tape.length)) &&
  decide allBes.Nodup &&
  decide (allBrs.map fun b => tape.getD b default).Nodup

def isInOrderSlots {D : Nat} (ps : ParsedSlots D) : Bool :=
  (if hD : 0 < D then ps.preBes.all (fun b => decide (b < ps.brs ⟨0, hD⟩)) else true) &&
  (List.finRange D).all (fun i =>
    if h : i.val + 1 < D then decide (ps.bes i < ps.brs ⟨i.val + 1, h⟩) else true)

def maxBes {D : Nat} (ps : ParsedSlots D) : Nat :=
  (ps.preBes ++ List.ofFn ps.bes).foldl max 0

def lastOccBrs {D : Nat} (tape : List Digest32) (ps : ParsedSlots D) : Bool :=
  (ps.preBrs ++ List.ofFn ps.brs).all fun br =>
    ((List.range (maxBes ps + 1)).drop (br + 1)).all fun b' =>
      decide (tape.getD b' default ≠ tape.getD br default)

def strictLeafSlots {D : Nat} (tape : List Digest32) (ps : ParsedSlots D) : Bool :=
  canonLeafSlots tape ps && lastOccBrs tape ps


def digestToField {F : Type} (ofCanonical : Limbs4 → F) (d : Digest32) : F :=
  ofCanonical (bytesTo255BitLimbs4 d.toByteArray)

def pickMinBe {D : Nat} (rem : List (Fin D)) (bes : Fin D → Nat) : Option (Fin D) :=
  rem.foldl (fun acc i => match acc with
    | none => some i
    | some best => if bes i < bes best then some i else some best) none

lemma pickMinBe_spec {D : Nat} (rem : List (Fin D)) (bes : Fin D → Nat)
    (hne : rem ≠ []) :
    ∃ idx, pickMinBe rem bes = some idx ∧ idx ∈ rem ∧ ∀ i ∈ rem, bes idx ≤ bes i := by
  have hfold : ∀ (init : Option (Fin D)) (xs : List (Fin D)),
      (init ≠ none ∨ xs ≠ []) →
      ∃ idx, xs.foldl (fun acc i => match acc with
        | none => some i
        | some best => if bes i < bes best then some i else some best) init = some idx ∧
        (idx ∈ xs ∨ init = some idx) ∧
        (∀ x, init = some x → bes idx ≤ bes x) ∧
        (∀ i ∈ xs, bes idx ≤ bes i) := by
    intro init xs
    induction xs generalizing init with
    | nil =>
        intro h
        cases init with
        | none => simp at h
        | some a => exact ⟨a, rfl, Or.inr rfl, fun x hx => by cases hx; exact le_rfl, fun _ hm => by cases hm⟩
    | cons x xs ih =>
        intro _
        let step := match init with
          | none => some x
          | some best => if bes x < bes best then some x else some best
        have hstep_ne : step ≠ none := by
          cases init with
          | none => simp [step]
          | some best => dsimp only [step]; split_ifs <;> simp
        obtain ⟨idx, hres, hmem, hinit_le, hxs_le⟩ := ih step (Or.inl hstep_ne)
        refine ⟨idx, hres, ?_, ?_, ?_⟩
        · rcases hmem with hmem | hstep_eq
          · exact Or.inl (List.mem_cons_of_mem x hmem)
          · cases init with
            | none =>
                have : idx = x := Option.some.inj (by simpa [step] using hstep_eq.symm)
                exact Or.inl (by simp [this])
            | some best =>
                dsimp only [step] at hstep_eq
                split_ifs at hstep_eq
                · have : idx = x := Option.some.inj hstep_eq.symm
                  exact Or.inl (by simp [this])
                · exact Or.inr hstep_eq
        · intro y hy
          dsimp only [step] at hinit_le
          rw [hy] at hinit_le
          dsimp only at hinit_le
          split_ifs at hinit_le with hlt
          · exact le_trans (hinit_le x rfl) (Nat.le_of_lt hlt)
          · exact hinit_le y rfl
        · intro i hi
          simp only [List.mem_cons] at hi
          rcases hi with rfl | hi
          · cases init with
            | none => exact hinit_le i rfl
            | some best =>
                dsimp only [step] at hinit_le
                split_ifs at hinit_le with hlt
                · exact hinit_le i rfl
                · exact le_trans (hinit_le best rfl) (Nat.not_lt.mp hlt)
          · exact hxs_le i hi
  obtain ⟨idx, hres, hmem, _, hle⟩ := hfold none rem (Or.inr hne)
  rcases hmem with hmem | hnone
  · exact ⟨idx, hres, hmem, hle⟩
  · cases hnone


lemma digestToField_ne_zero_of_accepted
    {F : Type} [FieldModel F]
    {modLimbs : Limbs4} {ofCanonical : Limbs4 → F}
    (hMod : modLimbs.toNat = FieldModel.modulus F)
    (hof : ∀ l : Limbs4, l.toNat < FieldModel.modulus F → ofCanonical l = (l.toNat : F))
    {d : Digest32} (hacc : digestAccepted modLimbs true d = true) :
    digestToField ofCanonical d ≠ 0 := by
  have hd := (digestAccepted_iff modLimbs true d).mp hacc
  have hlt : (bytesTo255BitLimbs4 d.toByteArray).toNat < FieldModel.modulus F := hMod ▸ hd.1
  have hpos : 0 < (bytesTo255BitLimbs4 d.toByteArray).toNat := hd.2 rfl
  rw [digestToField, hof _ hlt]
  have : CharP F (FieldModel.modulus F) := FieldModel.instCharP
  intro h0
  have hdvd : FieldModel.modulus F ∣ (bytesTo255BitLimbs4 d.toByteArray).toNat :=
    (CharP.cast_eq_zero_iff F (FieldModel.modulus F) _).mp h0
  exact absurd (Nat.le_of_dvd hpos hdvd) (not_le_of_gt hlt)


lemma ipaBasis_representationEval_eq
    {F Comm Jac CK StdInst RelInst G : Type}
    [FieldModel F] [TranscriptField F] [AddCommGroup G]
    [C : LawfulCommitmentCurve F Comm Jac CK StdInst RelInst G]
    [Module F G]
    (ck : CK) (uIpa : Comm) (n : Nat) (hlen : n ≤ (C.ckGens ck).size)
    (dlr : Option (Fin n) ⊕ Unit → F) :
    DiscreteLogRelation.representationEval
        (ipaBasis (F := F) (G := G) (C := C) ck uIpa n hlen) dlr =
      (∑ i : Fin n, dlr (.inl (some i)) • C.toG ((C.ckGens ck)[i.val]'(lt_of_lt_of_le i.isLt hlen))) +
        dlr (.inl none) • C.toG (C.ckH ck) + dlr (.inr ()) • C.toG uIpa := by
  rw [DiscreteLogRelation.representationEval, Fintype.sum_sum_type, Fintype.sum_option]
  simp only [ipaBasis, pedersenBasis, Fintype.sum_unique]
  change (dlr (.inl none) • C.toG (C.ckH ck) +
      ∑ i : Fin n, dlr (.inl (some i)) • C.toG ((C.ckGens ck)[i.val]'(lt_of_lt_of_le i.isLt hlen))) +
    dlr (.inr ()) • C.toG uIpa = _
  abel

lemma ipaAcceptsAtChallenges_group_eq
    {F Comm Jac CK StdInst RelInst G : Type}
    [FieldModel F] [TranscriptField F] [AddCommGroup G]
    [C : LawfulCommitmentCurve F Comm Jac CK StdInst RelInst G]
    {ck : CK} (hKey : LawfulCommitmentKey (C := C) ck)
    (instMod : Module F G) (hMod_inst : instMod = FieldModel.moduleOfOrderDvd hKey.order_dvd)
    (uIpa comm : Comm) (rPoint : Array F) (vEval : F) {k : Nat}
    (_hkPos : 1 ≤ k) (_hk62 : k ≤ 62) (hr : rPoint.size = k) (hlen : 2 ^ k ≤ (C.ckGens ck).size)
    (L R : Fin k → Comm) (rS : Comm) (w c z1 z2 : F) (us : Fin k → F)
    (hU : C.ipaOps.affineIsOnCurve uIpa = true)
    (hC : C.ipaOps.affineIsOnCurve comm = true)
    (hH : C.ipaOps.affineIsOnCurve (C.ckH ck) = true)
    (hL_on : ∀ m : Fin k, C.ipaOps.affineIsOnCurve (L m) = true)
    (hR_on : ∀ m : Fin k, C.ipaOps.affineIsOnCurve (R m) = true)
    (hrS_on : C.ipaOps.affineIsOnCurve rS = true)
    (_hus_nz : ∀ m : Fin k, us m ≠ 0)
    (hacc : ipaAcceptsAtChallenges C.ipaOps uIpa (C.ckH ck) comm (C.commitChecked ck)
      rPoint vEval (Array.ofFn L) (Array.ofFn R) w (Array.ofFn us) rS c z1 z2 = true) :
    let usArr := Array.ofFn us
    let uInvs := batchInvert usArr
    let s' := foldGenScalars z1 usArr uInvs
    let uW := (MLE.innerProd s' (EqPoly.evals rPoint) - c * vEval) * w
    (∑ i : Fin (2 ^ k), (s'.getD i.val 0) •
        C.toG ((C.ckGens ck)[i.val]'(lt_of_lt_of_le i.isLt hlen))) +
      z2 • C.toG (C.ckH ck) + uW • C.toG uIpa =
      c • C.toG comm +
      c • (∑ m : Fin k, ((us m * us m) • C.toG (L m) + ((us m)⁻¹ * (us m)⁻¹) • C.toG (R m))) +
      C.toG rS := by
  let : Module F G := instMod
  have hsmul : ∀ (r : F) (P : G), r • P = FieldModel.toNat r • P := fun r P => by
    change @HSMul.hSMul F G G (@instHSMul F G instMod.toSMul) r P = _
    rw [hMod_inst]; rfl
  set ls := Array.ofFn L
  set rs := Array.ofFn R
  set usArr := Array.ofFn us
  set uInvs := batchInvert usArr
  set s' := foldGenScalars z1 usArr uInvs
  have hls : ls.size = k := Array.size_ofFn
  have hrs : rs.size = k := Array.size_ofFn
  have hus_sz : usArr.size = k := Array.size_ofFn
  have huinv_sz : uInvs.size = k := by simp [uInvs, batchInvert_size, hus_sz]
  have hs'_sz : s'.size = 2 ^ k := by
    dsimp only [s']; rw [foldGenScalars_size, hus_sz, huinv_sz, min_self]
  dsimp only [ipaAcceptsAtChallenges] at hacc
  have hk_ne : (rPoint.size == 0 || rPoint.size > 62 || ls.size != rPoint.size || rs.size != rPoint.size ||
      usArr.size != rPoint.size || w == 0 || usArr.any (· == 0) || !C.ipaOps.affineIsOnCurve uIpa ||
      !C.ipaOps.affineIsOnCurve (C.ckH ck) || !C.ipaOps.affineIsOnCurve comm ||
      !C.ipaOps.affineIsOnCurve rS || !ls.all C.ipaOps.affineIsOnCurve ||
      !rs.all C.ipaOps.affineIsOnCurve) = false := by
    by_contra htrue
    have htr : _ = true := Bool.eq_true_of_not_eq_false htrue
    simp [htr] at hacc
  simp only [hk_ne, Bool.false_eq_true, ↓reduceIte] at hacc
  have hcc : C.commitChecked ck s' = .ok (C.commit ck s') :=
    C.commitChecked_eq_commit ck s' (hs'_sz ▸ hlen)
  change (match C.commitChecked ck s' with | .error _ => false | .ok gAcc => _) = true at hacc
  rw [hcc] at hacc
  dsimp only at hacc
  let gAcc := C.commit ck s'
  let b0 := computeFinalB rPoint usArr uInvs
  let uScaled := C.ipaOps.jacToAffine (C.ipaOps.affineScalarMul uIpa w)
  let lhsBase := C.ipaOps.jacAdd (C.ipaOps.affineScalarMul comm c) (C.ipaOps.affineScalarMul uScaled (c * vEval))
  let lhs := C.ipaOps.jacAdd (IPACore.verifyLhsLoop C.ipaOps ls rs usArr uInvs c 0 lhsBase)
    (C.ipaOps.affineToJac rS)
  let rhs := C.ipaOps.jacAdd (C.ipaOps.jacAdd gAcc (C.ipaOps.affineScalarMul uScaled (z1 * b0)))
    (C.ipaOps.affineScalarMul (C.ckH ck) z2)
  have huSc_on : C.ipaOps.affineIsOnCurve uScaled = true :=
    C.jacToAffine_onCurve _ (C.affineScalarMul_onCurve uIpa w hU)
  have huSc_G : C.toG uScaled = w • C.toG uIpa := by
    dsimp only [uScaled]
    rw [C.jacToAffine_toG _ (C.affineScalarMul_onCurve uIpa w hU), C.affineScalarMul_toG uIpa w hU,
      ← hsmul]
  have hlb_on : C.isOnJac lhsBase :=
    C.jacAdd_onCurve _ _ (C.affineScalarMul_onCurve comm c hC) (C.affineScalarMul_onCurve uScaled (c * vEval) huSc_on)
  have hlb_G : C.toGJ lhsBase = c • C.toG comm + (c * vEval * w) • C.toG uIpa := by
    dsimp only [lhsBase]
    rw [C.jacAdd_toG _ _ (C.affineScalarMul_onCurve comm c hC) (C.affineScalarMul_onCurve uScaled (c * vEval) huSc_on),
      C.affineScalarMul_toG comm c hC, C.affineScalarMul_toG uScaled (c * vEval) huSc_on,
      ← hsmul, ← hsmul, huSc_G, smul_smul]
  obtain ⟨hloop_on, hloop_G⟩ := verifyLhsLoop_spec (C := C) ls rs usArr uInvs c
    hls hrs hus_sz huinv_sz
    (fun i hi => by simpa [ls] using hL_on ⟨i, hi⟩)
    (fun i hi => by simpa [rs] using hR_on ⟨i, hi⟩)
    k 0 (Nat.sub_zero k).symm (Nat.zero_le k) lhsBase hlb_on
  have hlhs_on : C.isOnJac lhs := C.jacAdd_onCurve _ _ hloop_on (C.affineToJac_onCurve _ hrS_on)
  have hgAcc_on : C.isOnJac gAcc :=
    CommitmentModel.commit_isOnCurve hKey s' (hs'_sz ▸ hlen)
  have hrhs_on : C.isOnJac rhs :=
    C.jacAdd_onCurve _ _ (C.jacAdd_onCurve _ _ hgAcc_on (C.affineScalarMul_onCurve uScaled (z1 * b0) huSc_on))
      (C.affineScalarMul_onCurve (C.ckH ck) z2 hH)
  have hlhs_eq_rhs : C.toGJ lhs = C.toGJ rhs := (C.jacEq_iff lhs rhs hlhs_on hrhs_on).mp hacc
  have hgAcc_G : C.toGJ gAcc =
      ∑ i : Fin (2 ^ k), (s'.getD i.val 0) •
        C.toG ((C.ckGens ck)[i.val]'(lt_of_lt_of_le i.isLt hlen)) := by
    rw [CommitmentModel.commit_toGJ_fin hKey s' hs'_sz hlen]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [ArrayLemmas.array_getD_eq_getElem s' i.val 0 (hs'_sz.symm ▸ i.isLt), ← hsmul]
  have hb0_eq : b0 = MLE.innerProd (foldGenScalars 1 usArr uInvs) (EqPoly.evals rPoint) := by
    dsimp only [b0]
    exact (computeFinalB_eq_innerProd_evals (hus_sz.trans hr.symm) (huinv_sz.trans hr.symm)).symm
  have hs'_eq_map : s' = (foldGenScalars 1 usArr uInvs).map (z1 * ·) := by
    have := foldGenScalars_map_mul (1 : F) z1 usArr uInvs
    simpa [s', mul_one] using this
  have hzb_eq : z1 * b0 = MLE.innerProd s' (EqPoly.evals rPoint) := by
    rw [hb0_eq, hs'_eq_map, MLE.innerProd_map_left]
  have huinv_get : ∀ m : Fin k, uInvs[m.val]'(huinv_sz.symm ▸ m.isLt) = (us m)⁻¹ := fun m => by
    have hlt : m.val < usArr.size := hus_sz.symm ▸ m.isLt
    have hget := batchInvert_getElem usArr hlt
    simpa [uInvs, usArr, Array.getElem_ofFn] using hget
  have hsum_L :
      (∑ t : Fin k,
        ((FieldModel.toNat (c * (usArr[0 + t.val]'(by omega) * usArr[0 + t.val]'(by omega)))) •
            C.toG (ls[0 + t.val]'(by omega)) +
         (FieldModel.toNat (c * (uInvs[0 + t.val]'(by omega) * uInvs[0 + t.val]'(by omega)))) •
            C.toG (rs[0 + t.val]'(by omega)))) =
      c • ∑ m : Fin k, ((us m * us m) • C.toG (L m) + ((us m)⁻¹ * (us m)⁻¹) • C.toG (R m)) := by
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun t _ => ?_
    simp only [Nat.zero_add, ls, rs, usArr, Array.getElem_ofFn, huinv_get t,
      ← hsmul, smul_add, mul_smul]
  have hlhs_G : C.toGJ lhs =
      c • C.toG comm + (c * vEval * w) • C.toG uIpa +
      c • ∑ m : Fin k, ((us m * us m) • C.toG (L m) + ((us m)⁻¹ * (us m)⁻¹) • C.toG (R m)) +
      C.toG rS := by
    dsimp only [lhs]
    rw [C.jacAdd_toG _ _ hloop_on (C.affineToJac_onCurve _ hrS_on), C.affineToJac_toG _ hrS_on,
      hloop_G, hlb_G, hsum_L]
  have hrhs_G : C.toGJ rhs =
      (∑ i : Fin (2 ^ k), (s'.getD i.val 0) •
          C.toG ((C.ckGens ck)[i.val]'(lt_of_lt_of_le i.isLt hlen))) +
        (MLE.innerProd s' (EqPoly.evals rPoint) * w) • C.toG uIpa +
        z2 • C.toG (C.ckH ck) := by
    dsimp only [rhs]
    rw [C.jacAdd_toG _ _ (C.jacAdd_onCurve _ _ hgAcc_on (C.affineScalarMul_onCurve uScaled (z1 * b0) huSc_on))
        (C.affineScalarMul_onCurve (C.ckH ck) z2 hH),
      C.jacAdd_toG _ _ hgAcc_on (C.affineScalarMul_onCurve uScaled (z1 * b0) huSc_on),
      C.affineScalarMul_toG uScaled (z1 * b0) huSc_on,
      C.affineScalarMul_toG (C.ckH ck) z2 hH,
      ← hsmul, ← hsmul, huSc_G, smul_smul, hzb_eq, hgAcc_G]
  rw [hlhs_G, hrhs_G] at hlhs_eq_rhs
  have huW_eq : ((MLE.innerProd s' (EqPoly.evals rPoint) - c * vEval) * w) • C.toG uIpa =
      (MLE.innerProd s' (EqPoly.evals rPoint) * w) • C.toG uIpa - (c * vEval * w) • C.toG uIpa := by
    rw [sub_mul, sub_smul]
  dsimp only
  calc
    (∑ i : Fin (2 ^ k), (s'.getD i.val 0) •
        C.toG ((C.ckGens ck)[i.val]'(lt_of_lt_of_le i.isLt hlen))) +
      z2 • C.toG (C.ckH ck) +
      ((MLE.innerProd s' (EqPoly.evals rPoint) - c * vEval) * w) • C.toG uIpa
      = ((∑ i : Fin (2 ^ k), (s'.getD i.val 0) •
            C.toG ((C.ckGens ck)[i.val]'(lt_of_lt_of_le i.isLt hlen))) +
          (MLE.innerProd s' (EqPoly.evals rPoint) * w) • C.toG uIpa +
          z2 • C.toG (C.ckH ck)) - (c * vEval * w) • C.toG uIpa := by
        rw [huW_eq]; abel
    _ = (c • C.toG comm + (c * vEval * w) • C.toG uIpa +
          c • (∑ m : Fin k, ((us m * us m) • C.toG (L m) + ((us m)⁻¹ * (us m)⁻¹) • C.toG (R m))) +
          C.toG rS) - (c * vEval * w) • C.toG uIpa := by
        rw [hlhs_eq_rhs]
    _ = c • C.toG comm +
        c • (∑ m : Fin k, ((us m * us m) • C.toG (L m) + ((us m)⁻¹ * (us m)⁻¹) • C.toG (R m))) +
        C.toG rS := by abel

@[reducible] private def ipaChildSpec
    {F Comm Jac CK StdInst RelInst G : Type}
    [FieldModel F] [TranscriptField F] [AddCommGroup G]
    (C : LawfulCommitmentCurve F Comm Jac CK StdInst RelInst G)
    (instMod : Module F G) (ck : CK) (uIpa : Comm) (rPoint : Array F) (vEval : F) {k : Nat}
    (hlen : 2 ^ k ≤ (C.ckGens ck).size) (cCoeff w0 : F) (P Q : Prop) (rhs : G)
    (e : ((Fin (2 ^ k) → F) × F × F) ⊕ (Option (Fin (2 ^ k)) ⊕ Unit → F)) : Prop :=
  letI : Module F G := instMod
  match e with
  | .inr dlr =>
      dlr ≠ 0 ∧ DiscreteLogRelation.representationEval
        (ipaBasis (F := F) (G := G) (C := C) ck uIpa (2 ^ k) hlen) dlr = 0
  | .inl (a, r, uW) =>
      (∑ i : Fin (2 ^ k), a i • C.toG ((C.ckGens ck)[i.val]'(lt_of_lt_of_le i.isLt hlen))) +
        r • C.toG (C.ckH ck) + uW • C.toG uIpa = rhs ∧
      (P → uW = 0 ∧
        (∑ i : Fin (2 ^ k), a i * (EqPoly.evals rPoint).getD i.val 0) = cCoeff * vEval) ∧
      (Q →
        uW = ((∑ i : Fin (2 ^ k), a i * (EqPoly.evals rPoint).getD i.val 0) - cCoeff * vEval) * w0)


def castIPABasisDlr {F : Type} {n1 n2 : Nat} (hEq : n1 = n2)
    (dlr : Option (Fin n1) ⊕ Unit → F) : Option (Fin n2) ⊕ Unit → F
  | .inl none => dlr (.inl none)
  | .inl (some i) => dlr (.inl (some (i.cast hEq.symm)))
  | .inr u => dlr (.inr u)

lemma castIPABasisDlr_sound
    {F Comm Jac CK StdInst RelInst G : Type}
    [FieldModel F] [TranscriptField F] [AddCommGroup G]
    [C : LawfulCommitmentCurve F Comm Jac CK StdInst RelInst G]
    [Module F G]
    {ck : CK} {uIpa : Comm} {n1 n2 : Nat} (hEq : n1 = n2)
    {h1 : n1 ≤ (C.ckGens ck).size} {h2 : n2 ≤ (C.ckGens ck).size}
    {dlr : Option (Fin n1) ⊕ Unit → F}
    (hs : dlr ≠ 0 ∧ DiscreteLogRelation.representationEval
      (ipaBasis (F := F) (G := G) (C := C) ck uIpa n1 h1) dlr = 0) :
    castIPABasisDlr hEq dlr ≠ 0 ∧
    DiscreteLogRelation.representationEval
      (ipaBasis (F := F) (G := G) (C := C) ck uIpa n2 h2) (castIPABasisDlr hEq dlr) = 0 := by
  subst hEq
  refine ⟨?_, ?_⟩
  · intro h0; apply hs.1
    ext x
    rcases x with (none | i) | u
    · exact congrFun h0 (.inl none)
    · simpa [castIPABasisDlr] using congrFun h0 (.inl (some i))
    · exact congrFun h0 (.inr u)
  · have := hs.2
    simpa [DiscreteLogRelation.representationEval, Fintype.sum_sum_type, Fintype.sum_option,
      ipaBasis, pedersenBasis, castIPABasisDlr] using this


/-! ### 3.4 Generic Threshold-Tree Extraction Soundness (`romTreeCollectOC`, Milestone 1a) -/

def ReachRatchetInjInv (firstLabels : List String) (st : ROTrackState) : Prop :=
  ∀ q1 q2 d, st.cache.toFn q1 = some d → st.cache.toFn q2 = some d →
    !isExpandQuery q1 = true → !isExpandQuery q2 = true →
    (isFirstRatchetQuery firstLabels q1 = true ∨ ∃ s, ratchetSeedOf q1 = some s ∧ s ∈ st.reachable) →
    (isFirstRatchetQuery firstLabels q2 = true ∨ ∃ s, ratchetSeedOf q2 = some s ∧ s ∈ st.reachable) →
    q1 = q2

lemma reachRatchetInjInv_empty (firstLabels : List String) :
    ReachRatchetInjInv firstLabels {} := by
  intro q1 _ _ h1; simp at h1

lemma reachRatchetInjInv_step (B : Nat) (modLimbs : Limbs4) (firstLabels : List String)
    (q : ByteArray) (d : Digest32) (st : ROTrackState)
    (hfo : ForbOrderInv firstLabels st) (hinv : ReachRatchetInjInv firstLabels st)
    (hforb : (roTrackStep B modLimbs firstLabels q d st).forbHit = false) :
    ReachRatchetInjInv firstLabels (roTrackStep B modLimbs firstLabels q d st) := by
  rw [roTrackStep_forbHit, Bool.or_eq_false_iff, decide_eq_false_iff_not] at hforb
  rcases hforb with ⟨_, hd_nf⟩
  have hreach_cond : ∀ q' s',
      st.cache.toFn q' = some s' → !isExpandQuery q' = true →
      (isFirstRatchetQuery firstLabels q' = true ∨
        ∃ s, ratchetSeedOf q' = some s ∧ s ∈ (roTrackStep B modLimbs firstLabels q d st).reachable) →
      isFirstRatchetQuery firstLabels q' = true ∨ ∃ s, ratchetSeedOf q' = some s ∧ s ∈ st.reachable := by
    intro q' s' hcq' hneq' h
    rcases h with h1 | ⟨s, hrs, hsr⟩
    · exact Or.inl h1
    · rw [roTrackStep_reachable] at hsr
      split_ifs at hsr
      · rcases Finset.mem_insert.mp hsr with rfl | hsr_old
        · by_cases hf : isFirstRatchetQuery firstLabels q' = true
          · exact Or.inl hf
          · exfalso
            have hnf : !isFirstRatchetQuery firstLabels q' = true := by
              cases h : isFirstRatchetQuery firstLabels q' <;> simp_all
            exact hd_nf (hfo.ratchet_in_forb q' s' hcq' hneq' hnf s hrs)
        · exact Or.inr ⟨s, hrs, hsr_old⟩
      · exact Or.inr ⟨s, hrs, hsr⟩
  intro q1 q2 d' h1 h2 he1 he2 hf1 hf2
  rw [roTrackStep_cache] at h1 h2
  change Function.update st.cache.toFn q (some d) q1 = some d' at h1
  change Function.update st.cache.toFn q (some d) q2 = some d' at h2
  by_cases hq1 : q1 = q
  · subst hq1
    simp only [Function.update_self, Option.some.injEq] at h1
    subst h1
    by_cases hq2 : q2 = q1
    · exact hq2.symm
    · rw [Function.update_of_ne hq2] at h2
      have hf2' := hreach_cond q2 d h2 he2 hf2
      have hreach : d ∈ st.reachable := hfo.reach_mem q2 d h2 he2 hf2'
      exact False.elim (hd_nf (hfo.reach_sub hreach))
  · rw [Function.update_of_ne hq1] at h1
    by_cases hq2 : q2 = q
    · subst hq2
      simp only [Function.update_self, Option.some.injEq] at h2
      subst h2
      have hf1' := hreach_cond q1 d h1 he1 hf1
      have hreach : d ∈ st.reachable := hfo.reach_mem q1 d h1 he1 hf1'
      exact False.elim (hd_nf (hfo.reach_sub hreach))
    · rw [Function.update_of_ne hq2] at h2
      exact hinv q1 q2 d' h1 h2 he1 he2 (hreach_cond q1 d' h1 he1 hf1) (hreach_cond q2 d' h2 he2 hf2)

lemma detTrackedEval_reachRatchetInjInv (B : Nat) (modLimbs : Limbs4)
    (firstLabels : List String) (tape : List Digest32) {α : Type}
    (oa : OracleComp Sha256ROSpec α) (st : ROTrackState)
    (hwf : WellFormedWBlock B modLimbs st) (hc : CacheTapeInv tape st)
    (hfo : st.forbHit = false → ForbOrderInv firstLabels st)
    (hinv : st.forbHit = false → ReachRatchetInjInv firstLabels st) :
    (detTrackedEval B modLimbs firstLabels tape oa st).2.forbHit = false →
      ReachRatchetInjInv firstLabels (detTrackedEval B modLimbs firstLabels tape oa st).2 := by
  induction oa using OracleComp.inductionOn generalizing st with
  | pure x => simpa [detTrackedEval_pure] using hinv
  | query_bind q k ih =>
      rw [detTrackedEval_query_bind]
      cases hq : st.cache.toFn q with
      | some v => exact ih v st hwf hc hfo hinv
      | none =>
          dsimp only
          intro hfh
          let d := tape.getD st.realized.size default
          let st1 := roTrackStep B modLimbs firstLabels q d st
          have hst1_nf : st1.forbHit = false := by
            by_contra htf
            have htf' : st1.forbHit = true := by cases h : st1.forbHit <;> simp_all
            have hinv1 := (detTrackedEval_invariants B modLimbs firstLabels tape (k d) st1
              (wellFormedWBlock_step B modLimbs firstLabels q d st hq hwf)
              (cacheTapeInv_step B modLimbs firstLabels tape q st hq hc)
              (fun h => forbOrderInv_step B modLimbs firstLabels tape q st hq hc (hfo (by
                rw [roTrackStep_forbHit, Bool.or_eq_false_iff] at h; exact h.1)) h)).2.2.2 htf'
            rw [hinv1] at hfh
            exact absurd hfh (by decide)
          have hst_nf : st.forbHit = false := by
            rw [roTrackStep_forbHit, Bool.or_eq_false_iff] at hst1_nf; exact hst1_nf.1
          exact ih d st1
            (wellFormedWBlock_step B modLimbs firstLabels q d st hq hwf)
            (cacheTapeInv_step B modLimbs firstLabels tape q st hq hc)
            (fun h => forbOrderInv_step B modLimbs firstLabels tape q st hq hc (hfo hst_nf) h)
            (fun h => reachRatchetInjInv_step B modLimbs firstLabels q d st (hfo hst_nf) (hinv hst_nf) h)
            hfh

def NoLaterOccInv (firstLabels : List String) (tape : List Digest32) (st : ROTrackState) : Prop :=
  ∀ q d b, st.cache.toFn q = some d → st.births q = some b →
    !isExpandQuery q = true →
    (isFirstRatchetQuery firstLabels q = true ∨ ∃ s, ratchetSeedOf q = some s ∧ s ∈ st.reachable) →
    ∀ b', b < b' → b' < st.realized.size → tape.getD b' default ≠ d

lemma noLaterOccInv_empty (firstLabels : List String) (tape : List Digest32) :
    NoLaterOccInv firstLabels tape {} := by
  intro q _ _ h1; simp at h1

lemma noLaterOccInv_step (B : Nat) (modLimbs : Limbs4) (firstLabels : List String)
    (tape : List Digest32) (q : ByteArray) (st : ROTrackState)
    (_hq : st.cache.toFn q = none) (_hc : CacheTapeInv tape st)
    (hfo : ForbOrderInv firstLabels st) (hnlo : NoLaterOccInv firstLabels tape st)
    (hforb : (roTrackStep B modLimbs firstLabels q (tape.getD st.realized.size default) st).forbHit = false) :
    NoLaterOccInv firstLabels tape
      (roTrackStep B modLimbs firstLabels q (tape.getD st.realized.size default) st) := by
  let d := tape.getD st.realized.size default
  let st1 := roTrackStep B modLimbs firstLabels q d st
  rw [roTrackStep_forbHit, Bool.or_eq_false_iff, decide_eq_false_iff_not] at hforb
  rcases hforb with ⟨_, hd_nf⟩
  intro q' d' b hcq' hbq' hneq' hreach' b' hbb' hb'lt
  rw [roTrackStep_realized, Array.size_push] at hb'lt
  rw [roTrackStep_cache] at hcq'
  rw [roTrackStep_births] at hbq'
  change Function.update st.cache.toFn q (some d) q' = some d' at hcq'
  change Function.update st.births q (some st.realized.size) q' = some b at hbq'
  by_cases hqq : q' = q
  · subst hqq
    simp only [Function.update_self, Option.some.injEq] at hbq'
    omega
  · rw [Function.update_of_ne hqq] at hcq' hbq'
    have hreach_old : isFirstRatchetQuery firstLabels q' = true ∨
        ∃ s, ratchetSeedOf q' = some s ∧ s ∈ st.reachable := by
      rcases hreach' with h1 | ⟨s, hrs, hsr⟩
      · exact Or.inl h1
      · rw [roTrackStep_reachable] at hsr
        split_ifs at hsr
        · rcases Finset.mem_insert.mp hsr with rfl | hsr_old
          · by_cases hf : isFirstRatchetQuery firstLabels q' = true
            · exact Or.inl hf
            · exfalso
              have hnf : !isFirstRatchetQuery firstLabels q' = true := by
                cases h : isFirstRatchetQuery firstLabels q' <;> simp_all
              exact hd_nf (hfo.ratchet_in_forb q' d' hcq' hneq' hnf _ hrs)
          · exact Or.inr ⟨s, hrs, hsr_old⟩
        · exact Or.inr ⟨s, hrs, hsr⟩
    rcases Nat.lt_succ_iff_lt_or_eq.mp hb'lt with hb'old | rfl
    · exact hnlo q' d' b hcq' hbq' hneq' hreach_old b' hbb' hb'old
    · have hdr : d' ∈ st.reachable := hfo.reach_mem q' d' hcq' hneq' hreach_old
      intro heq
      exact hd_nf (heq ▸ hfo.reach_sub hdr)

lemma detTrackedEval_noLaterOccInv (B : Nat) (modLimbs : Limbs4)
    (firstLabels : List String) (tape : List Digest32) {α : Type}
    (oa : OracleComp Sha256ROSpec α) (st : ROTrackState)
    (hwf : WellFormedWBlock B modLimbs st) (hc : CacheTapeInv tape st)
    (hfo : st.forbHit = false → ForbOrderInv firstLabels st)
    (hnlo : st.forbHit = false → NoLaterOccInv firstLabels tape st) :
    (detTrackedEval B modLimbs firstLabels tape oa st).2.forbHit = false →
      NoLaterOccInv firstLabels tape (detTrackedEval B modLimbs firstLabels tape oa st).2 := by
  induction oa using OracleComp.inductionOn generalizing st with
  | pure x => simpa [detTrackedEval_pure] using hnlo
  | query_bind q k ih =>
      rw [detTrackedEval_query_bind]
      cases hq : st.cache.toFn q with
      | some v => exact ih v st hwf hc hfo hnlo
      | none =>
          dsimp only
          intro hfh
          let d := tape.getD st.realized.size default
          let st1 := roTrackStep B modLimbs firstLabels q d st
          have hst1_nf : st1.forbHit = false := by
            by_contra htf
            have htf' : st1.forbHit = true := by cases h : st1.forbHit <;> simp_all
            have hinv1 := (detTrackedEval_invariants B modLimbs firstLabels tape (k d) st1
              (wellFormedWBlock_step B modLimbs firstLabels q d st hq hwf)
              (cacheTapeInv_step B modLimbs firstLabels tape q st hq hc)
              (fun h => forbOrderInv_step B modLimbs firstLabels tape q st hq hc (hfo (by
                rw [roTrackStep_forbHit, Bool.or_eq_false_iff] at h; exact h.1)) h)).2.2.2 htf'
            rw [hinv1] at hfh
            exact absurd hfh (by decide)
          have hst_nf : st.forbHit = false := by
            rw [roTrackStep_forbHit, Bool.or_eq_false_iff] at hst1_nf; exact hst1_nf.1
          exact ih d st1
            (wellFormedWBlock_step B modLimbs firstLabels q d st hq hwf)
            (cacheTapeInv_step B modLimbs firstLabels tape q st hq hc)
            (fun h => forbOrderInv_step B modLimbs firstLabels tape q st hq hc (hfo hst_nf) h)
            (fun h => noLaterOccInv_step B modLimbs firstLabels tape q st hq hc (hfo hst_nf) (hnlo hst_nf) h)
            hfh


lemma card_filter_sq_eq_le_two {F : Type} [Field F] [Fintype F] [DecidableEq F] (r : F) :
    (Finset.univ.filter (fun x : F => x * x = r)).card ≤ 2 := by
  by_cases hne : (Finset.univ.filter (fun x : F => x * x = r)).Nonempty
  · obtain ⟨a, ha⟩ := hne
    have har : a * a = r := (Finset.mem_filter.mp ha).2
    have hsub : Finset.univ.filter (fun x : F => x * x = r) ⊆ {a, -a} := by
      intro x hx
      have hxr : x * x = r := (Finset.mem_filter.mp hx).2
      have hmul : (x - a) * (x + a) = 0 := by linear_combination hxr - har
      rcases mul_eq_zero.mp hmul with h1 | h2
      · simp [sub_eq_zero.mp h1]
      · simp [eq_neg_of_add_eq_zero_left h2]
    exact (Finset.card_le_card hsub).trans Finset.card_le_two
  · rw [Finset.not_nonempty_iff_eq_empty.mp hne]; simp

lemma card_filter_laurent_eq_zero_le_four {F : Type} [Field F] [Fintype F] [DecidableEq F]
    (a b c : F) (hnc : a ≠ 0 ∨ b ≠ 0 ∨ c ≠ 0) :
    (Finset.univ.filter (fun u : F => u ≠ 0 ∧ a * (u * u) + b * (u * u)⁻¹ + c = 0)).card ≤ 4 := by
  by_cases ha : a = 0
  · subst ha
    by_cases hb : b = 0
    · subst hb
      have hc : c ≠ 0 := by rcases hnc with h | h | h <;> simp_all
      have hemp : Finset.univ.filter (fun u : F => u ≠ 0 ∧ 0 * (u * u) + 0 * (u * u)⁻¹ + c = 0) = ∅ := by
        ext u; simp [hc]
      rw [hemp]; simp
    · have hsub : Finset.univ.filter (fun u : F => u ≠ 0 ∧ 0 * (u * u) + b * (u * u)⁻¹ + c = 0) ⊆
          Finset.univ.filter (fun u : F => u * u = -(b * c⁻¹)) := by
        intro u hu
        rcases (Finset.mem_filter.mp hu).2 with ⟨hu0, heq⟩
        have hu2 : u * u ≠ 0 := mul_ne_zero hu0 hu0
        have hbc : b + c * (u * u) = 0 := by
          have := congrArg (· * (u * u)) heq
          simp only [zero_mul, zero_add, add_mul, mul_assoc, inv_mul_cancel₀ hu2, mul_one] at this
          exact this
        have hc0 : c ≠ 0 := by
          intro hc; subst hc; simp at hbc; exact hb hbc
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
        have hcu : c * (u * u) = -b := eq_neg_of_add_eq_zero_right hbc
        calc u * u = c⁻¹ * (c * (u * u)) := by rw [← mul_assoc, inv_mul_cancel₀ hc0, one_mul]
          _ = c⁻¹ * (-b) := by rw [hcu]
          _ = -(b * c⁻¹) := by ring
      exact (Finset.card_le_card hsub).trans (le_trans (card_filter_sq_eq_le_two _) (by omega))
  · let S := Finset.univ.filter (fun u : F => u ≠ 0 ∧ a * (u * u) + b * (u * u)⁻¹ + c = 0)
    change S.card ≤ 4
    by_cases hne : S.Nonempty
    · obtain ⟨u0, hu0⟩ := hne
      rcases (Finset.mem_filter.mp hu0).2 with ⟨hu0_ne, heq0⟩
      let y0 := u0 * u0
      have hy0_ne : y0 ≠ 0 := mul_ne_zero hu0_ne hu0_ne
      have heq0' : a * y0 + b * y0⁻¹ + c = 0 := heq0
      have hq0 : a * (y0 * y0) + c * y0 + b = 0 := by
        have := congrArg (· * y0) heq0'
        simp only [zero_mul, add_mul, mul_assoc, inv_mul_cancel₀ hy0_ne, mul_one] at this
        linear_combination this
      let y1 := -(y0 + c * a⁻¹)
      have hsub : S ⊆
          Finset.univ.filter (fun u : F => u * u = y0) ∪
          Finset.univ.filter (fun u : F => u * u = y1) := by
        intro u hu
        rcases (Finset.mem_filter.mp hu).2 with ⟨hu_ne, heq⟩
        let y := u * u
        have hy_ne : y ≠ 0 := mul_ne_zero hu_ne hu_ne
        have heq' : a * y + b * y⁻¹ + c = 0 := heq
        have hq : a * (y * y) + c * y + b = 0 := by
          have := congrArg (· * y) heq'
          simp only [zero_mul, add_mul, mul_assoc, inv_mul_cancel₀ hy_ne, mul_one] at this
          linear_combination this
        have hfac : a * ((y - y0) * (y - y1)) = 0 := by
          dsimp only [y1]
          have ha_inv : a * a⁻¹ = 1 := mul_inv_cancel₀ ha
          calc a * ((y - y0) * (y - -(y0 + c * a⁻¹)))
              = (a * (y * y) + c * y + b) - (a * (y0 * y0) + c * y0 + b) +
                  (y - y0) * c * (a * a⁻¹ - 1) := by ring
            _ = 0 := by rw [hq, hq0, ha_inv]; ring
        rcases mul_eq_zero.mp hfac with ha0 | hmul
        · exact absurd ha0 ha
        · rcases mul_eq_zero.mp hmul with h1 | h2
          · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, sub_eq_zero.mp h1⟩)
          · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, sub_eq_zero.mp h2⟩)
      exact (Finset.card_le_card hsub).trans ((Finset.card_union_le _ _).trans
        (Nat.add_le_add (card_filter_sq_eq_le_two y0) (card_filter_sq_eq_le_two y1)))
    · rw [Finset.not_nonempty_iff_eq_empty.mp hne]; simp


def sampleAcceptedDigestOC {Ans Proj : Type} (nonZero : Bool) (N : Nat) :
    OracleComp (unifSpec + InternalSeededRerunSpec Ans Proj) Digest32 := do
  let c : Fin (N - 1 + 1) ← liftM (@OracleSpec.query _
    (unifSpec + InternalSeededRerunSpec Ans Proj) (Sum.inl (N - 1)))
  let b : Fin 2 ← liftM (@OracleSpec.query _
    (unifSpec + InternalSeededRerunSpec Ans Proj) (Sum.inl 1))
  pure (digestWithIdx nonZero c.val ⟨b.val, b.isLt⟩)

def sampleAcceptedDigestProb (nonZero : Bool) (N : Nat) : ProbComp Digest32 := do
  let c : Fin (N - 1 + 1) ← ($[0..(N - 1)] : ProbComp (Fin (N - 1 + 1)))
  let b : Fin 2 ← ($[0..1] : ProbComp (Fin 2))
  pure (digestWithIdx nonZero c.val ⟨b.val, b.isLt⟩)

lemma lintegral_uniformDigest32_accepted_eq_pAcc (modLimbs : Limbs4) (nMod : Nat)
    (hMod : modLimbs.toNat = nMod) (hBound : nMod < 2 ^ 255) (hPos : 1 < nMod) (nonZero : Bool)
    (f : Digest32 → ℝ≥0∞) :
    let : MeasurableSpace Digest32 := ⊤
    let N := if nonZero then nMod - 1 else nMod
    let pAcc : ℝ≥0∞ := (N : ℝ≥0∞) * ((2 : ℝ≥0∞) / (2 ^ 256 : ℝ≥0∞))
    (∫⁻ d : Digest32, (if digestAccepted modLimbs nonZero d = true then f d else 0)
        ∂𝒟[($ᵗ Digest32 : ProbComp Digest32)]) =
      pAcc * ∫⁻ d : Digest32, f d ∂𝒟[sampleAcceptedDigestProb nonZero N] := by
  dsimp only
  let : MeasurableSpace Digest32 := ⊤
  let : MeasurableSpace (Fin ((if nonZero then nMod - 1 else nMod) - 1 + 1)) := ⊤
  let N := if nonZero then nMod - 1 else nMod
  have hNpos : 0 < N := by dsimp only [N]; split_ifs <;> omega
  have hNeq : N - 1 + 1 = N := by omega
  rw [lintegral_uniformDigest32_accepted_fibers modLimbs nMod hMod hBound nonZero f]
  dsimp only [sampleAcceptedDigestProb]
  rw [lintegral_evalDist_bind_of_discrete _ _ Measurable.of_discrete,
    show ($[0..(N - 1)] : ProbComp (Fin (N - 1 + 1))) = ProbComp.uniformFin (N - 1) from rfl,
    ProbComp.lintegral_evalDist_uniformFin]
  have hcast : ((N - 1 : Nat) + 1 : ℝ≥0∞) = (N : ℝ≥0∞) := by exact_mod_cast hNeq
  rw [hcast]
  have hcancel : (N : ℝ≥0∞) * ((2 : ℝ≥0∞) / (2 ^ 256 : ℝ≥0∞)) *
      ((∑ i : Fin (N - 1 + 1), ∫⁻ y : Digest32, f y ∂𝒟[do
          let b ← ($[0..1] : ProbComp (Fin 2))
          pure (digestWithIdx nonZero i.val ⟨b.val, b.isLt⟩)]) / (N : ℝ≥0∞)) =
      ((2 : ℝ≥0∞) / (2 ^ 256 : ℝ≥0∞)) *
      (∑ i : Fin (N - 1 + 1), ∫⁻ y : Digest32, f y ∂𝒟[do
          let b ← ($[0..1] : ProbComp (Fin 2))
          pure (digestWithIdx nonZero i.val ⟨b.val, b.isLt⟩)]) := by
    let S := ∑ i : Fin (N - 1 + 1), ∫⁻ y : Digest32, f y ∂𝒟[do
      let b ← ($[0..1] : ProbComp (Fin 2))
      pure (digestWithIdx nonZero i.val ⟨b.val, b.isLt⟩)]
    change (N : ℝ≥0∞) * ((2 : ℝ≥0∞) / (2 ^ 256 : ℝ≥0∞)) * (S / (N : ℝ≥0∞)) =
      ((2 : ℝ≥0∞) / (2 ^ 256 : ℝ≥0∞)) * S
    calc (N : ℝ≥0∞) * ((2 : ℝ≥0∞) / (2 ^ 256 : ℝ≥0∞)) * (S / (N : ℝ≥0∞))
        = ((N : ℝ≥0∞) * (N : ℝ≥0∞)⁻¹) * (((2 : ℝ≥0∞) / (2 ^ 256 : ℝ≥0∞)) * S) := by
          rw [div_eq_mul_inv S (N : ℝ≥0∞)]; ring
      _ = ((2 : ℝ≥0∞) / (2 ^ 256 : ℝ≥0∞)) * S := by
          rw [ENNReal.mul_inv_cancel (Nat.cast_ne_zero.mpr hNpos.ne') (ENNReal.natCast_ne_top N), one_mul]
  change (∑ c : Fin N, ((2 : ℝ≥0∞) / (2 ^ 256 : ℝ≥0∞)) *
      ∫⁻ d : Digest32, f d ∂𝒟[sampleDigestFiber nonZero N c]) = _
  rw [hcancel, Finset.mul_sum]
  refine Finset.sum_bij (fun c _ => ⟨c.val, by omega⟩)
    (fun _ _ => Finset.mem_univ _)
    (fun c1 _ c2 _ h => Fin.ext (congrArg (Fin.val (n := N - 1 + 1)) h))
    (fun c _ => ⟨⟨c.val, by omega⟩, Finset.mem_univ _, Fin.ext rfl⟩)
    fun c _ => ?_
  congr 1


/-! #### Pre-Sampling Uniformity for Adaptive Provers on `Sha256ROSpec` -/

lemma cacheQuery_comm (cache : Sha256ROSpec.QueryCache)
    {q1 q2 : ByteArray} (hne : q1 ≠ q2) (v1 v2 : Digest32) :
    (cache.cacheQuery q1 v1).cacheQuery q2 v2 = (cache.cacheQuery q2 v2).cacheQuery q1 v1 := by
  ext x
  by_cases h1 : x = q1
  · subst h1
    rw [QueryCache.cacheQuery_of_ne _ _ hne, QueryCache.cacheQuery_self, QueryCache.cacheQuery_self]
  · by_cases h2 : x = q2
    · subst h2
      rw [QueryCache.cacheQuery_self, QueryCache.cacheQuery_of_ne _ _ (Ne.symm hne),
        QueryCache.cacheQuery_self]
    · rw [QueryCache.cacheQuery_of_ne _ _ h2, QueryCache.cacheQuery_of_ne _ _ h1,
        QueryCache.cacheQuery_of_ne _ _ h1, QueryCache.cacheQuery_of_ne _ _ h2]

def presampleCache : List ByteArray → Sha256ROSpec.QueryCache → ProbComp Sha256ROSpec.QueryCache
  | [], cache => pure cache
  | q :: qs, cache => do
      let d ← ($ᵗ Digest32 : ProbComp Digest32)
      presampleCache qs (cache.cacheQuery q d)

def fillMissingCache : List ByteArray → Sha256ROSpec.QueryCache → ProbComp Sha256ROSpec.QueryCache
  | [], cache => pure cache
  | q :: qs, cache =>
      match cache q with
      | some _ => fillMissingCache qs cache
      | none => do
          let d ← ($ᵗ Digest32 : ProbComp Digest32)
          fillMissingCache qs (cache.cacheQuery q d)

lemma randomOracle_preserves_cached {α : Type} (oa : OracleComp Sha256ROSpec α) :
    ∀ (cache : Sha256ROSpec.QueryCache) (q : ByteArray) (v : Digest32),
      cache q = some v →
      ∀ p ∈ support ((simulateQ Sha256ROSpec.randomOracle oa).run cache),
        p.2 q = some v := by
  induction oa using OracleComp.inductionOn with
  | pure x =>
      intro cache q v hq p hp
      simp only [simulateQ_pure, StateT.run_pure, support_pure, Set.mem_singleton_iff] at hp
      subst hp; exact hq
  | query_bind q' k ih =>
      intro cache q v hq p hp
      rw [simulateQ_bind, simulateQ_spec_query, StateT.run_bind, randomOracle.run_eq] at hp
      cases hq' : cache q' with
      | some v' =>
          simp only [hq', pure_bind] at hp
          exact ih v' cache q v hq p hp
      | none =>
          simp only [hq', bind_assoc, mem_support_bind_iff, pure_bind] at hp
          obtain ⟨d, _, hp'⟩ := hp
          have hne : q ≠ q' := by intro h; subst h; simp [hq] at hq'
          exact ih d (cache.cacheQuery q' d) q v (by rw [QueryCache.cacheQuery_of_ne _ _ hne]; exact hq) p hp'

lemma presampleCache_single_evalDistEq {α : Type}
    (oa : OracleComp Sha256ROSpec α) :
    ∀ (cache : Sha256ROSpec.QueryCache) (q : ByteArray),
      cache q = none →
      (show ProbComp (α × Sha256ROSpec.QueryCache) from
        ($ᵗ Digest32 : ProbComp Digest32) >>= fun d =>
          (simulateQ Sha256ROSpec.randomOracle oa).run (cache.cacheQuery q d)) =ᵈ
      (show ProbComp (α × Sha256ROSpec.QueryCache) from
        (simulateQ Sha256ROSpec.randomOracle oa).run cache >>= fun p =>
          fillMissingCache [q] p.2 >>= fun cFull => pure (p.1, cFull)) := by
  induction oa using OracleComp.inductionOn with
  | pure x =>
      intro cache q hq
      simp only [simulateQ_pure, StateT.run_pure, pure_bind, fillMissingCache, hq, bind_assoc]
      exact EvalDistEq.rfl
  | query_bind q' k ih =>
      intro cache q hq
      by_cases hqq : q' = q
      · subst hqq
        have hL : (($ᵗ Digest32 : ProbComp Digest32) >>= fun d =>
            (simulateQ Sha256ROSpec.randomOracle (liftM (Sha256ROSpec.query q') >>= k)).run
              (cache.cacheQuery q' d)) =
            (($ᵗ Digest32 : ProbComp Digest32) >>= fun d =>
              (simulateQ Sha256ROSpec.randomOracle (k d)).run (cache.cacheQuery q' d)) := by
          refine bind_congr fun d => ?_
          rw [simulateQ_bind, simulateQ_spec_query, StateT.run_bind, randomOracle.run_eq]
          simp [QueryCache.cacheQuery_self]
        have hR : ((simulateQ Sha256ROSpec.randomOracle (liftM (Sha256ROSpec.query q') >>= k)).run cache >>=
            fun p => fillMissingCache [q'] p.2 >>= fun cFull => pure (p.1, cFull)) =
            (($ᵗ Digest32 : ProbComp Digest32) >>= fun d =>
              (simulateQ Sha256ROSpec.randomOracle (k d)).run (cache.cacheQuery q' d) >>= fun p =>
                fillMissingCache [q'] p.2 >>= fun cFull => pure (p.1, cFull)) := by
          rw [simulateQ_bind, simulateQ_spec_query, StateT.run_bind, randomOracle.run_eq]
          simp [hq, bind_assoc]
        rw [hL, hR]
        refine EvalDistEq.bind_right ($ᵗ Digest32) fun d => ?_
        have hstay : (show ProbComp (α × Sha256ROSpec.QueryCache) from
            (simulateQ Sha256ROSpec.randomOracle (k d)).run (cache.cacheQuery q' d) >>=
            fun p => fillMissingCache [q'] p.2 >>= fun cFull => pure (p.1, cFull)) =ᵈ
            (simulateQ Sha256ROSpec.randomOracle (k d)).run (cache.cacheQuery q' d) := by
          let : MeasurableSpace (α × Sha256ROSpec.QueryCache) := ⊤
          let : DiscreteMeasurableSpace (α × Sha256ROSpec.QueryCache) := ⟨fun _ => trivial⟩
          refine EvalDistEq.of_evalDist_eq ?_
          have hsupp : ∀ p ∈ support ((simulateQ Sha256ROSpec.randomOracle (k d)).run (cache.cacheQuery q' d)),
              evalDist (fillMissingCache [q'] p.2 >>= fun cFull => pure (p.1, cFull)) =
                evalDist (pure p : ProbComp (α × Sha256ROSpec.QueryCache)) := by
            intro p hp
            have hpres := randomOracle_preserves_cached (k d) (cache.cacheQuery q' d) q' d
              (QueryCache.cacheQuery_self cache q' d) p hp
            simp [fillMissingCache, hpres]
          have hbind_pure : evalDist ((simulateQ Sha256ROSpec.randomOracle (k d)).run (cache.cacheQuery q' d)) =
              evalDist (((simulateQ Sha256ROSpec.randomOracle (k d)).run (cache.cacheQuery q' d)) >>=
                fun p => (pure p : ProbComp (α × Sha256ROSpec.QueryCache))) := by
            simp [bind_pure]
          rw [evalDist_bind]
          · conv_rhs => rw [hbind_pure]
            rw [evalDist_bind]
            · exact MeasureTheory.Measure.bind_congr_right
                (evalDist.ae_of_forall_mem_support _ _ MeasurableSet.of_discrete hsupp)
            · exact Measurable.of_discrete
          · exact Measurable.of_discrete
        exact hstay.symm
      · cases hq' : cache q' with
        | some v' =>
            have hL : ∀ d : Digest32,
                (simulateQ Sha256ROSpec.randomOracle (liftM (Sha256ROSpec.query q') >>= k)).run
                  (cache.cacheQuery q d) =
                (simulateQ Sha256ROSpec.randomOracle (k v')).run (cache.cacheQuery q d) := fun d => by
              rw [simulateQ_bind, simulateQ_spec_query, StateT.run_bind, randomOracle.run_eq]
              simp [QueryCache.cacheQuery_of_ne _ _ hqq, hq']
            have hR : (simulateQ Sha256ROSpec.randomOracle (liftM (Sha256ROSpec.query q') >>= k)).run cache =
                (simulateQ Sha256ROSpec.randomOracle (k v')).run cache := by
              rw [simulateQ_bind, simulateQ_spec_query, StateT.run_bind, randomOracle.run_eq]
              simp [hq']
            simp_rw [hL, hR]
            exact ih v' cache q hq
        | none =>
            have hL : (($ᵗ Digest32 : ProbComp Digest32) >>= fun d =>
                (simulateQ Sha256ROSpec.randomOracle (liftM (Sha256ROSpec.query q') >>= k)).run
                  (cache.cacheQuery q d)) =
                (($ᵗ Digest32 : ProbComp Digest32) >>= fun d =>
                  ($ᵗ Digest32 : ProbComp Digest32) >>= fun d' =>
                    (simulateQ Sha256ROSpec.randomOracle (k d')).run
                      ((cache.cacheQuery q d).cacheQuery q' d')) := by
              refine bind_congr fun d => ?_
              rw [simulateQ_bind, simulateQ_spec_query, StateT.run_bind, randomOracle.run_eq]
              simp [QueryCache.cacheQuery_of_ne _ _ hqq, hq']
            have hR : ((simulateQ Sha256ROSpec.randomOracle (liftM (Sha256ROSpec.query q') >>= k)).run cache >>=
                fun p => fillMissingCache [q] p.2 >>= fun cFull => pure (p.1, cFull)) =
                (($ᵗ Digest32 : ProbComp Digest32) >>= fun d' =>
                  (simulateQ Sha256ROSpec.randomOracle (k d')).run (cache.cacheQuery q' d') >>= fun p =>
                    fillMissingCache [q] p.2 >>= fun cFull => pure (p.1, cFull)) := by
              rw [simulateQ_bind, simulateQ_spec_query, StateT.run_bind, randomOracle.run_eq]
              simp [hq', bind_assoc]
            rw [hL, hR]
            refine (OracleComp.EvalDistEq.bind_bind_swap ($ᵗ Digest32) ($ᵗ Digest32)
              (fun d d' => (simulateQ Sha256ROSpec.randomOracle (k d')).run
                ((cache.cacheQuery q d).cacheQuery q' d'))).trans ?_
            refine EvalDistEq.bind_right ($ᵗ Digest32) fun d' => ?_
            have hcomm : (fun d : Digest32 => (simulateQ Sha256ROSpec.randomOracle (k d')).run
                ((cache.cacheQuery q d).cacheQuery q' d')) =
                (fun d : Digest32 => (simulateQ Sha256ROSpec.randomOracle (k d')).run
                ((cache.cacheQuery q' d').cacheQuery q d)) := by
              funext d; rw [cacheQuery_comm cache (Ne.symm hqq) d d']
            rw [hcomm]
            exact ih d' (cache.cacheQuery q' d') q (by rw [QueryCache.cacheQuery_of_ne _ _ (Ne.symm hqq)]; exact hq)

lemma presampleCache_evalDistEq {α : Type}
    (oa : OracleComp Sha256ROSpec α) :
    ∀ (keys : List ByteArray) (cache : Sha256ROSpec.QueryCache),
      keys.Nodup → (∀ q ∈ keys, cache q = none) →
      (show ProbComp (α × Sha256ROSpec.QueryCache) from
        presampleCache keys cache >>= fun cPre =>
          (simulateQ Sha256ROSpec.randomOracle oa).run cPre) =ᵈ
      (show ProbComp (α × Sha256ROSpec.QueryCache) from
        (simulateQ Sha256ROSpec.randomOracle oa).run cache >>= fun p =>
          fillMissingCache keys p.2 >>= fun cFull => pure (p.1, cFull)) := by
  intro keys
  induction keys with
  | nil =>
      intro cache _ _
      simp only [presampleCache, fillMissingCache, pure_bind, Prod.mk.eta, bind_pure]
      exact EvalDistEq.rfl
  | cons q qs ih =>
      intro cache hnd hnone
      rw [List.nodup_cons] at hnd
      obtain ⟨hq_not_in, hnd_qs⟩ := hnd
      have hq_none : cache q = none := hnone q (List.mem_cons_self ..)
      dsimp only [presampleCache]
      rw [bind_assoc]
      have hstep1 : (show ProbComp (α × Sha256ROSpec.QueryCache) from
          ($ᵗ Digest32 : ProbComp Digest32) >>= fun d =>
            presampleCache qs (cache.cacheQuery q d) >>= fun cPre =>
              (simulateQ Sha256ROSpec.randomOracle oa).run cPre) =ᵈ
          (show ProbComp (α × Sha256ROSpec.QueryCache) from
            ($ᵗ Digest32 : ProbComp Digest32) >>= fun d =>
              (simulateQ Sha256ROSpec.randomOracle oa).run (cache.cacheQuery q d) >>= fun p =>
                fillMissingCache qs p.2 >>= fun cFull => pure (p.1, cFull)) := by
        refine EvalDistEq.bind_right ($ᵗ Digest32) fun d => ?_
        refine ih (cache.cacheQuery q d) hnd_qs fun q' hq' => ?_
        have hne : q' ≠ q := fun h => hq_not_in (h ▸ hq')
        rw [QueryCache.cacheQuery_of_ne _ _ hne]
        exact hnone q' (List.mem_cons_of_mem q hq')
      refine hstep1.trans ?_
      have hstep2 := EvalDistEq.bind_left (presampleCache_single_evalDistEq oa cache q hq_none)
        (fun p : α × Sha256ROSpec.QueryCache =>
          fillMissingCache qs p.2 >>= fun cFull => pure (p.1, cFull))
      simp only [bind_assoc] at hstep2
      refine hstep2.trans ?_
      refine EvalDistEq.bind_right ((simulateQ Sha256ROSpec.randomOracle oa).run cache) fun ⟨x, cFinal⟩ => ?_
      dsimp only [fillMissingCache]
      cases hc : cFinal q with
      | some v => simp
      | none => simp

def firstAcceptedDigest (modLimbs : Limbs4) (nonZero : Bool) : List Digest32 → Option Digest32
  | [] => none
  | d :: ds => if digestAccepted modLimbs nonZero d then some d else firstAcceptedDigest modLimbs nonZero ds

lemma prEvent_firstAcceptedDigest_pred_le (modLimbs : Limbs4) (nMod : Nat)
    (hMod : modLimbs.toNat = nMod) (hBound : nMod < 2 ^ 255) (hPos : 1 < nMod) (nonZero : Bool)
    (P : Digest32 → Bool) (r : Nat)
    (hP : ∀ c : Fin (if nonZero then nMod - 1 else nMod),
      ∀ b1 b2 : Fin 2, P (digestWithIdx nonZero c.val b1) = P (digestWithIdx nonZero c.val b2))
    (hCard : (Finset.univ.filter (fun c : Fin (if nonZero then nMod - 1 else nMod) =>
      P (digestWithIdx nonZero c.val 0) = true)).card ≤ r) :
    let N := if nonZero then nMod - 1 else nMod
    ∀ L : Nat,
      Pr{let xs ← sampleList (Ans := Digest32) L}[
        ∃ d, firstAcceptedDigest modLimbs nonZero xs = some d ∧ P d = true] ≤
      ((r : ℝ≥0∞) / (N : ℝ≥0∞)) *
        Pr{let xs ← sampleList (Ans := Digest32) L}[
          (firstAcceptedDigest modLimbs nonZero xs).isSome] := by
  intro N L
  let : MeasurableSpace Digest32 := ⊤
  let : MeasurableSpace (List Digest32) := ⊤
  have hNpos : 0 < N := by dsimp only [N]; split_ifs <;> omega
  have hNne0 : (N : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr hNpos.ne'
  have hNtop : (N : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top N
  have h1step : Pr{let d ← ($ᵗ Digest32 : ProbComp Digest32)}[
      digestAccepted modLimbs nonZero d = true ∧ P d = true] ≤
      ((r : ℝ≥0∞) / (N : ℝ≥0∞)) *
        Pr{let d ← ($ᵗ Digest32 : ProbComp Digest32)}[digestAccepted modLimbs nonZero d = true] := by
    have hL : Pr{let d ← ($ᵗ Digest32 : ProbComp Digest32)}[
        digestAccepted modLimbs nonZero d = true ∧ P d = true] =
        ∑ c : Fin N, ((2 : ℝ≥0∞) / (2 ^ 256 : ℝ≥0∞)) *
          (if P (digestWithIdx nonZero c.val 0) = true then 1 else 0) := by
      rw [prEvent_eq_evalDist_of_discrete, ← MeasureTheory.lintegral_indicator_one MeasurableSet.of_discrete]
      have hcongr : (∫⁻ d : Digest32,
          Set.indicator {d | digestAccepted modLimbs nonZero d = true ∧ P d = true} 1 d
          ∂𝒟[($ᵗ Digest32 : ProbComp Digest32)]) =
          ∫⁻ d : Digest32, (if digestAccepted modLimbs nonZero d = true then
            (if P d = true then (1 : ℝ≥0∞) else 0) else 0)
          ∂𝒟[($ᵗ Digest32 : ProbComp Digest32)] := by
        refine MeasureTheory.lintegral_congr fun d => ?_
        by_cases h1 : digestAccepted modLimbs nonZero d = true <;>
          by_cases h2 : P d = true <;> simp [Set.indicator, h1, h2]
      rw [hcongr, lintegral_uniformDigest32_accepted_fibers modLimbs nMod hMod hBound nonZero]
      refine Finset.sum_congr rfl fun c _ => ?_
      congr 1
      dsimp only [sampleDigestFiber]
      rw [lintegral_evalDist_bind_of_discrete _ _ Measurable.of_discrete,
        show ($[0..1] : ProbComp (Fin 2)) = ProbComp.uniformFin 1 from rfl,
        ProbComp.lintegral_evalDist_uniformFin]
      simp only [evalDist_pure, MeasureTheory.lintegral_dirac, Fin.eta]
      rw [Fin.sum_univ_two, hP c 1 0, show ((1 : Nat) + 1 : ℝ≥0∞) = 2 by norm_num]
      by_cases hPc : P (digestWithIdx nonZero c.val 0) = true <;> simp [hPc]
      rw [one_add_one_eq_two]
      exact ENNReal.div_self (by norm_num) (by norm_num)
    have hR : Pr{let d ← ($ᵗ Digest32 : ProbComp Digest32)}[digestAccepted modLimbs nonZero d = true] =
        (N : ℝ≥0∞) * ((2 : ℝ≥0∞) / (2 ^ 256 : ℝ≥0∞)) := by
      rw [prEvent_eq_evalDist_of_discrete, ← MeasureTheory.lintegral_indicator_one MeasurableSet.of_discrete]
      have hcongr : (∫⁻ d : Digest32,
          Set.indicator {d | digestAccepted modLimbs nonZero d = true} 1 d
          ∂𝒟[($ᵗ Digest32 : ProbComp Digest32)]) =
          ∫⁻ d : Digest32, (if digestAccepted modLimbs nonZero d = true then (1 : ℝ≥0∞) else 0)
          ∂𝒟[($ᵗ Digest32 : ProbComp Digest32)] := by
        refine MeasureTheory.lintegral_congr fun d => ?_
        by_cases h1 : digestAccepted modLimbs nonZero d = true <;> simp [Set.indicator, h1]
      rw [hcongr, lintegral_uniformDigest32_accepted_fibers modLimbs nMod hMod hBound nonZero]
      have hfib : ∀ c : Fin N,
          (∫⁻ _ : Digest32, (1 : ℝ≥0∞) ∂𝒟[sampleDigestFiber nonZero N c]) = 1 := fun c => by
        rw [MeasureTheory.lintegral_const, MeasureTheory.measure_univ, one_mul]
      change (∑ c : Fin N, ((2 : ℝ≥0∞) / (2 ^ 256 : ℝ≥0∞)) *
        ∫⁻ _ : Digest32, (1 : ℝ≥0∞) ∂𝒟[sampleDigestFiber nonZero N c]) = _
      simp_rw [hfib, mul_one]
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    rw [hL, hR, ← Finset.mul_sum, Finset.sum_boole]
    calc ((2 : ℝ≥0∞) / (2 ^ 256 : ℝ≥0∞)) *
          ((Finset.univ.filter (fun c : Fin N => P (digestWithIdx nonZero c.val 0) = true)).card : ℝ≥0∞)
        ≤ ((2 : ℝ≥0∞) / (2 ^ 256 : ℝ≥0∞)) * (r : ℝ≥0∞) :=
          mul_le_mul_of_nonneg_left (by exact_mod_cast hCard) zero_le
      _ = ((r : ℝ≥0∞) / (N : ℝ≥0∞)) * ((N : ℝ≥0∞) * ((2 : ℝ≥0∞) / (2 ^ 256 : ℝ≥0∞))) := by
          rw [← mul_assoc, ENNReal.div_mul_cancel hNne0 hNtop, mul_comm]
  induction L with
  | zero =>
      dsimp only [sampleList]
      rw [prEvent_pure]
      simp only [firstAcceptedDigest, reduceCtorEq, false_and, exists_false, ↓reduceIte]
      exact zero_le
  | succ n ih =>
      dsimp only [sampleList]
      rw [prEvent_bind_eq_lintegral_of_discrete, prEvent_bind_eq_lintegral_of_discrete,
        ← MeasureTheory.lintegral_const_mul _ Measurable.of_discrete]
      have hsplitL : ∀ d : Digest32,
          Pr{let xs ← ((d :: ·) <$> sampleList (Ans := Digest32) n)}[
            ∃ d', firstAcceptedDigest modLimbs nonZero xs = some d' ∧ P d' = true] =
          (if digestAccepted modLimbs nonZero d = true then
            (if P d = true then (1 : ℝ≥0∞) else 0)
           else Pr{let rest ← sampleList (Ans := Digest32) n}[
            ∃ d', firstAcceptedDigest modLimbs nonZero rest = some d' ∧ P d' = true]) := by
        intro d
        rw [prEvent_map]
        by_cases hacc : digestAccepted modLimbs nonZero d = true
        · simp only [hacc, ↓reduceIte, firstAcceptedDigest, Option.some.injEq, exists_eq_left']
          by_cases hPd : P d = true
          · rw [prEvent_eq_evalDist_of_discrete]
            simp [hPd, MeasureTheory.measure_univ]
          · rw [prEvent_eq_evalDist_of_discrete]
            simp [hPd]
        · simp only [hacc, Bool.false_eq_true, ↓reduceIte, firstAcceptedDigest]
      have hsplitR : ∀ d : Digest32,
          Pr{let xs ← ((d :: ·) <$> sampleList (Ans := Digest32) n)}[
            (firstAcceptedDigest modLimbs nonZero xs).isSome] =
          (if digestAccepted modLimbs nonZero d = true then (1 : ℝ≥0∞)
           else Pr{let rest ← sampleList (Ans := Digest32) n}[
            (firstAcceptedDigest modLimbs nonZero rest).isSome]) := by
        intro d
        rw [prEvent_map]
        by_cases hacc : digestAccepted modLimbs nonZero d = true
        · rw [prEvent_eq_evalDist_of_discrete]
          simp [hacc, firstAcceptedDigest, MeasureTheory.measure_univ]
        · simp only [hacc, Bool.false_eq_true, ↓reduceIte, firstAcceptedDigest]
      have hmap_eq : ∀ d : Digest32,
          (sampleList (Ans := Digest32) n >>= fun rest => pure (d :: rest)) =
          ((d :: ·) <$> sampleList (Ans := Digest32) n) := fun d => by
        rw [map_eq_bind_pure_comp]; rfl
      have hnot_eq : Pr{let d ← ($ᵗ Digest32 : ProbComp Digest32)}[
            (!decide (digestAccepted modLimbs nonZero d = true)) = true] =
          Pr{let d ← ($ᵗ Digest32 : ProbComp Digest32)}[
            digestAccepted modLimbs nonZero d = false] :=
        prEvent_congr _ _ _ fun d => by cases digestAccepted modLimbs nonZero d <;> simp
      have hrewriteL : (∫⁻ d : Digest32,
          Pr{let xs ← (sampleList (Ans := Digest32) n >>= fun rest => pure (d :: rest))}[
            ∃ d', firstAcceptedDigest modLimbs nonZero xs = some d' ∧ P d' = true]
          ∂𝒟[($ᵗ Digest32 : ProbComp Digest32)]) =
          Pr{let d ← ($ᵗ Digest32 : ProbComp Digest32)}[
            digestAccepted modLimbs nonZero d = true ∧ P d = true] +
          Pr{let d ← ($ᵗ Digest32 : ProbComp Digest32)}[
            digestAccepted modLimbs nonZero d = false] *
          Pr{let rest ← sampleList (Ans := Digest32) n}[
            ∃ d', firstAcceptedDigest modLimbs nonZero rest = some d' ∧ P d' = true] := by
        trans (∫⁻ d : Digest32,
            (Set.indicator {d | digestAccepted modLimbs nonZero d = true ∧ P d = true} 1 d +
             Set.indicator {d | digestAccepted modLimbs nonZero d = false}
              (fun _ => Pr{let rest ← sampleList (Ans := Digest32) n}[
                ∃ d', firstAcceptedDigest modLimbs nonZero rest = some d' ∧ P d' = true]) d)
            ∂𝒟[($ᵗ Digest32 : ProbComp Digest32)])
        · refine MeasureTheory.lintegral_congr fun d => ?_
          rw [hmap_eq d, hsplitL d]
          by_cases h1 : digestAccepted modLimbs nonZero d = true <;>
            by_cases h2 : P d = true <;> simp [Set.indicator, h1, h2]
        · rw [MeasureTheory.lintegral_add_left Measurable.of_discrete,
            MeasureTheory.lintegral_indicator_one MeasurableSet.of_discrete,
            MeasureTheory.lintegral_indicator_const MeasurableSet.of_discrete,
            ← prEvent_eq_evalDist_of_discrete, ← prEvent_eq_evalDist_of_discrete, mul_comm]
      have hrewriteR : (∫⁻ d : Digest32,
          ((r : ℝ≥0∞) / (N : ℝ≥0∞)) *
            Pr{let xs ← (sampleList (Ans := Digest32) n >>= fun rest => pure (d :: rest))}[
              (firstAcceptedDigest modLimbs nonZero xs).isSome]
          ∂𝒟[($ᵗ Digest32 : ProbComp Digest32)]) =
          ((r : ℝ≥0∞) / (N : ℝ≥0∞)) *
            (Pr{let d ← ($ᵗ Digest32 : ProbComp Digest32)}[digestAccepted modLimbs nonZero d = true] +
             Pr{let d ← ($ᵗ Digest32 : ProbComp Digest32)}[digestAccepted modLimbs nonZero d = false] *
               Pr{let rest ← sampleList (Ans := Digest32) n}[
                 (firstAcceptedDigest modLimbs nonZero rest).isSome]) := by
        rw [MeasureTheory.lintegral_const_mul _ Measurable.of_discrete]
        congr 1
        trans (∫⁻ d : Digest32,
            (Set.indicator {d | digestAccepted modLimbs nonZero d = true} 1 d +
             Set.indicator {d | digestAccepted modLimbs nonZero d = false}
              (fun _ => Pr{let rest ← sampleList (Ans := Digest32) n}[
                (firstAcceptedDigest modLimbs nonZero rest).isSome]) d)
            ∂𝒟[($ᵗ Digest32 : ProbComp Digest32)])
        · refine MeasureTheory.lintegral_congr fun d => ?_
          rw [hmap_eq d, hsplitR d]
          by_cases h1 : digestAccepted modLimbs nonZero d = true <;> simp [Set.indicator, h1]
        · rw [MeasureTheory.lintegral_add_left Measurable.of_discrete,
            MeasureTheory.lintegral_indicator_one MeasurableSet.of_discrete,
            MeasureTheory.lintegral_indicator_const MeasurableSet.of_discrete,
            ← prEvent_eq_evalDist_of_discrete, ← prEvent_eq_evalDist_of_discrete, mul_comm]
      rw [hrewriteL, hrewriteR, mul_add]
      refine add_le_add h1step ?_
      rw [← mul_assoc, mul_comm ((r : ℝ≥0∞) / (N : ℝ≥0∞)), mul_assoc]
      exact mul_le_mul_of_nonneg_left ih zero_le

/-! ### Increment 2B: Pre-Sampling Index Bound, Prefix Continuation, & Unified `BlockLChain` Algebraic Extraction -/

lemma prEvent_firstAcceptedDigest_at_idx_pred_le (modLimbs : Limbs4) (nMod : Nat)
    (hMod : modLimbs.toNat = nMod) (hBound : nMod < 2 ^ 255) (hPos : 1 < nMod) (nonZero : Bool)
    (P : Digest32 → Bool) (r : Nat)
    (hP : ∀ c : Fin (if nonZero then nMod - 1 else nMod),
      ∀ b1 b2 : Fin 2, P (digestWithIdx nonZero c.val b1) = P (digestWithIdx nonZero c.val b2))
    (hCard : (Finset.univ.filter (fun c : Fin (if nonZero then nMod - 1 else nMod) =>
      P (digestWithIdx nonZero c.val 0) = true)).card ≤ r) :
    let N := if nonZero then nMod - 1 else nMod
    let pAcc : ℝ≥0∞ := (N : ℝ≥0∞) * ((2 : ℝ≥0∞) / (2 ^ 256 : ℝ≥0∞))
    ∀ (i0 L : Nat), i0 < L →
      Pr{let xs ← sampleList (Ans := Digest32) L}[
        digestAccepted modLimbs nonZero (xs.getD i0 default) = true ∧
        ∃ d, firstAcceptedDigest modLimbs nonZero xs = some d ∧ P d = true] ≤
      pAcc * ((r : ℝ≥0∞) / (N : ℝ≥0∞)) := by
  intro N pAcc i0
  let : MeasurableSpace Digest32 := ⊤
  let : MeasurableSpace (List Digest32) := ⊤
  have hNpos : 0 < N := by dsimp only [N]; split_ifs <;> omega
  have hNne0 : (N : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr hNpos.ne'
  have hNtop : (N : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top N
  have hpAcc_eq : Pr{let d ← ($ᵗ Digest32 : ProbComp Digest32)}[digestAccepted modLimbs nonZero d = true] = pAcc := by
    rw [prEvent_eq_evalDist_of_discrete, ← MeasureTheory.lintegral_indicator_one MeasurableSet.of_discrete]
    have hcongr : (∫⁻ d : Digest32,
        Set.indicator {d | digestAccepted modLimbs nonZero d = true} 1 d
        ∂𝒟[($ᵗ Digest32 : ProbComp Digest32)]) =
        ∫⁻ d : Digest32, (if digestAccepted modLimbs nonZero d = true then (1 : ℝ≥0∞) else 0)
        ∂𝒟[($ᵗ Digest32 : ProbComp Digest32)] := by
      refine MeasureTheory.lintegral_congr fun d => ?_
      by_cases h1 : digestAccepted modLimbs nonZero d = true <;> simp [Set.indicator, h1]
    rw [hcongr, lintegral_uniformDigest32_accepted_fibers modLimbs nMod hMod hBound nonZero]
    have hfib : ∀ c : Fin N,
        (∫⁻ _ : Digest32, (1 : ℝ≥0∞) ∂𝒟[sampleDigestFiber nonZero N c]) = 1 := fun c => by
      rw [MeasureTheory.lintegral_const, MeasureTheory.measure_univ, one_mul]
    change (∑ c : Fin N, ((2 : ℝ≥0∞) / (2 ^ 256 : ℝ≥0∞)) *
      ∫⁻ _ : Digest32, (1 : ℝ≥0∞) ∂𝒟[sampleDigestFiber nonZero N c]) = _
    simp_rw [hfib, mul_one]
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have h1step : Pr{let d ← ($ᵗ Digest32 : ProbComp Digest32)}[
      digestAccepted modLimbs nonZero d = true ∧ P d = true] ≤
      pAcc * ((r : ℝ≥0∞) / (N : ℝ≥0∞)) := by
    have hbase := prEvent_firstAcceptedDigest_pred_le modLimbs nMod hMod hBound hPos nonZero P r hP hCard 1
    have hL1 : Pr{let xs ← sampleList (Ans := Digest32) 1}[
        ∃ d, firstAcceptedDigest modLimbs nonZero xs = some d ∧ P d = true] =
        Pr{let d ← ($ᵗ Digest32 : ProbComp Digest32)}[
          digestAccepted modLimbs nonZero d = true ∧ P d = true] := by
      dsimp only [sampleList]
      rw [prEvent_bind_eq_lintegral_of_discrete, prEvent_eq_evalDist_of_discrete,
        ← MeasureTheory.lintegral_indicator_one MeasurableSet.of_discrete]
      refine MeasureTheory.lintegral_congr fun d => ?_
      simp only [pure_bind, prEvent_pure, firstAcceptedDigest]
      by_cases h1 : digestAccepted modLimbs nonZero d = true <;>
        by_cases h2 : P d = true <;> simp [Set.indicator, h1, h2]
    have hR1 : Pr{let xs ← sampleList (Ans := Digest32) 1}[
        (firstAcceptedDigest modLimbs nonZero xs).isSome] = pAcc := by
      rw [← hpAcc_eq]
      dsimp only [sampleList]
      rw [prEvent_bind_eq_lintegral_of_discrete, prEvent_eq_evalDist_of_discrete,
        ← MeasureTheory.lintegral_indicator_one MeasurableSet.of_discrete]
      refine MeasureTheory.lintegral_congr fun d => ?_
      simp only [pure_bind, prEvent_pure, firstAcceptedDigest]
      by_cases h1 : digestAccepted modLimbs nonZero d = true <;> simp [Set.indicator, h1]
    rw [hL1, hR1, mul_comm] at hbase
    exact hbase
  have hp_add : Pr{let d ← ($ᵗ Digest32 : ProbComp Digest32)}[digestAccepted modLimbs nonZero d = true] +
      Pr{let d ← ($ᵗ Digest32 : ProbComp Digest32)}[digestAccepted modLimbs nonZero d = false] = 1 := by
    have hnot := prEvent_not_eq_one_sub ($ᵗ Digest32 : ProbComp Digest32) (digestAccepted modLimbs nonZero)
    have heq : Pr{let d ← ($ᵗ Digest32 : ProbComp Digest32)}[digestAccepted modLimbs nonZero d = false] =
        Pr{let d ← ($ᵗ Digest32 : ProbComp Digest32)}[(!digestAccepted modLimbs nonZero d) = true] :=
      prEvent_congr _ _ _ fun d => by cases digestAccepted modLimbs nonZero d <;> simp
    rw [heq, hnot]
    exact add_tsub_cancel_of_le (prEvent_le_one _)
  induction i0 with
  | zero =>
      intro L hL
      cases L with
      | zero => omega
      | succ n =>
          dsimp only [sampleList]
          rw [prEvent_bind_eq_lintegral_of_discrete]
          have hpt : ∀ d : Digest32,
              Pr{let xs ← (sampleList (Ans := Digest32) n >>= fun rest => pure (d :: rest))}[
                digestAccepted modLimbs nonZero (xs.getD 0 default) = true ∧
                ∃ d', firstAcceptedDigest modLimbs nonZero xs = some d' ∧ P d' = true] ≤
              Set.indicator {d | digestAccepted modLimbs nonZero d = true ∧ P d = true} 1 d := by
            intro d
            have hmap : (sampleList (Ans := Digest32) n >>= fun rest => pure (d :: rest)) =
                ((d :: ·) <$> sampleList (Ans := Digest32) n) := by rw [map_eq_bind_pure_comp]; rfl
            rw [hmap, prEvent_map]
            by_cases hacc : digestAccepted modLimbs nonZero d = true
            · by_cases hPd : P d = true
              · simp only [Set.mem_ofPred_eq, hacc, hPd, and_self, Set.indicator_of_mem, Pi.one_apply]
                exact prEvent_le_one _
              · have hnot : d ∉ {d | digestAccepted modLimbs nonZero d = true ∧ P d = true} := by
                  simp [hacc, hPd]
                rw [Set.indicator_of_notMem hnot, prEvent_eq_evalDist_of_discrete]
                have hemp : {rest : List Digest32 | digestAccepted modLimbs nonZero ((d :: rest).getD 0 default) = true ∧
                    ∃ d', firstAcceptedDigest modLimbs nonZero (d :: rest) = some d' ∧ P d' = true} = ∅ := by
                  ext rest
                  change (digestAccepted modLimbs nonZero d = true ∧
                    ∃ d', firstAcceptedDigest modLimbs nonZero (d :: rest) = some d' ∧ P d' = true) ↔ False
                  simp [firstAcceptedDigest, hacc, hPd]
                rw [hemp, MeasureTheory.measure_empty]
            · have hnot : d ∉ {d | digestAccepted modLimbs nonZero d = true ∧ P d = true} := by
                simp [hacc]
              rw [Set.indicator_of_notMem hnot, prEvent_eq_evalDist_of_discrete]
              have hemp : {rest : List Digest32 | digestAccepted modLimbs nonZero ((d :: rest).getD 0 default) = true ∧
                  ∃ d', firstAcceptedDigest modLimbs nonZero (d :: rest) = some d' ∧ P d' = true} = ∅ := by
                ext rest
                change (digestAccepted modLimbs nonZero d = true ∧
                  ∃ d', firstAcceptedDigest modLimbs nonZero (d :: rest) = some d' ∧ P d' = true) ↔ False
                simp [hacc]
              rw [hemp, MeasureTheory.measure_empty]
          refine (MeasureTheory.lintegral_mono hpt).trans ?_
          rw [MeasureTheory.lintegral_indicator_one MeasurableSet.of_discrete, ← prEvent_eq_evalDist_of_discrete]
          exact h1step
  | succ j ih =>
      intro L hL
      cases L with
      | zero => omega
      | succ n =>
          have hjn : j < n := by omega
          dsimp only [sampleList]
          rw [prEvent_bind_eq_lintegral_of_discrete]
          have hpt : ∀ d : Digest32,
              Pr{let xs ← (sampleList (Ans := Digest32) n >>= fun rest => pure (d :: rest))}[
                digestAccepted modLimbs nonZero (xs.getD (j + 1) default) = true ∧
                ∃ d', firstAcceptedDigest modLimbs nonZero xs = some d' ∧ P d' = true] ≤
              Set.indicator {d | digestAccepted modLimbs nonZero d = true ∧ P d = true}
                (fun _ => Pr{let rest ← sampleList (Ans := Digest32) n}[
                  digestAccepted modLimbs nonZero (rest.getD j default) = true]) d +
              Set.indicator {d | digestAccepted modLimbs nonZero d = false}
                (fun _ => Pr{let rest ← sampleList (Ans := Digest32) n}[
                  digestAccepted modLimbs nonZero (rest.getD j default) = true ∧
                  ∃ d', firstAcceptedDigest modLimbs nonZero rest = some d' ∧ P d' = true]) d := by
            intro d
            have hmap : (sampleList (Ans := Digest32) n >>= fun rest => pure (d :: rest)) =
                ((d :: ·) <$> sampleList (Ans := Digest32) n) := by rw [map_eq_bind_pure_comp]; rfl
            rw [hmap, prEvent_map]
            by_cases hacc : digestAccepted modLimbs nonZero d = true
            · by_cases hPd : P d = true
              · simp only [Set.mem_ofPred_eq, hacc, hPd, and_self, Set.indicator_of_mem,
                  Bool.true_eq_false, not_false_eq_true, Set.indicator_of_notMem, add_zero,
                  List.getD_cons_succ, firstAcceptedDigest, ↓reduceIte, Option.some.injEq,
                  exists_eq_left', and_true]
                exact le_rfl
              · simp only [Set.mem_ofPred_eq, hacc, not_false_eq_true,
                  Set.indicator_of_notMem, Bool.true_eq_false, add_zero]
                rw [prEvent_eq_evalDist_of_discrete]
                have hemp : {rest : List Digest32 |
                    digestAccepted modLimbs nonZero ((d :: rest).getD (j + 1) default) = true ∧
                    ∃ d', firstAcceptedDigest modLimbs nonZero (d :: rest) = some d' ∧ P d' = true} = ∅ := by
                  ext rest; simp [firstAcceptedDigest, hacc, hPd]
                rw [hemp, MeasureTheory.measure_empty]
                exact zero_le
            · simp only [Set.mem_ofPred_eq, hacc, false_and, not_false_eq_true, Set.indicator_of_notMem,
                Set.indicator_of_mem, zero_add, List.getD_cons_succ, firstAcceptedDigest,
                Bool.false_eq_true, ↓reduceIte]
              exact le_rfl
          have hrest_eq_pAcc : Pr{let rest ← sampleList (Ans := Digest32) n}[
              digestAccepted modLimbs nonZero (rest.getD j default) = true] = pAcc := by
            have hsplit : n = j + 1 + (n - 1 - j) := by omega
            have hsmp := evalDistEq_sampleList_split (Ans := Digest32) j (n - 1 - j)
            rw [← hsplit] at hsmp
            rw [hsmp.prEvent_eq, prEvent_bind_eq_lintegral_of_discrete]
            have hconst : ∀ pref ∈ support (sampleList (Ans := Digest32) j),
                Pr{let xs ← (($ᵗ Digest32 : ProbComp Digest32) >>= fun a =>
                    sampleList (Ans := Digest32) (n - 1 - j) >>= fun suff =>
                      pure (pref ++ [a] ++ suff))}[
                  digestAccepted modLimbs nonZero (xs.getD j default) = true] = pAcc := by
              intro pref hpref
              have hlen := length_of_mem_support_sampleList j pref hpref
              rw [prEvent_bind_eq_lintegral_of_discrete, ← hpAcc_eq, prEvent_eq_evalDist_of_discrete,
                ← MeasureTheory.lintegral_indicator_one MeasurableSet.of_discrete]
              refine MeasureTheory.lintegral_congr fun a => ?_
              have hmap2 : (sampleList (Ans := Digest32) (n - 1 - j) >>= fun suff => pure (pref ++ [a] ++ suff)) =
                  ((fun suff => pref ++ [a] ++ suff) <$> sampleList (Ans := Digest32) (n - 1 - j)) := by
                rw [map_eq_bind_pure_comp]; rfl
              rw [hmap2, prEvent_map]
              have hget : ∀ suff : List Digest32, (pref ++ [a] ++ suff).getD j default = a := fun suff => by
                rw [List.append_assoc, List.getD_eq_getElem?_getD,
                  List.getElem?_append_right (by omega), hlen, Nat.sub_self]; simp
              simp_rw [hget]
              by_cases ha : digestAccepted modLimbs nonZero a = true
              · rw [prEvent_eq_evalDist_of_discrete]; simp [Set.indicator, ha, MeasureTheory.measure_univ]
              · rw [prEvent_eq_evalDist_of_discrete]; simp [Set.indicator, ha]
            rw [MeasureTheory.lintegral_congr_ae
              (evalDist.ae_of_forall_mem_support _ _ MeasurableSet.of_discrete hconst),
              MeasureTheory.lintegral_const, MeasureTheory.measure_univ, mul_one]
          refine (MeasureTheory.lintegral_mono hpt).trans ?_
          rw [MeasureTheory.lintegral_add_left Measurable.of_discrete,
            MeasureTheory.lintegral_indicator_const MeasurableSet.of_discrete,
            MeasureTheory.lintegral_indicator_const MeasurableSet.of_discrete,
            ← prEvent_eq_evalDist_of_discrete, ← prEvent_eq_evalDist_of_discrete,
            hrest_eq_pAcc]
          have hih := ih n hjn
          calc pAcc * Pr{let d ← ($ᵗ Digest32 : ProbComp Digest32)}[
                digestAccepted modLimbs nonZero d = true ∧ P d = true] +
              Pr{let rest ← sampleList (Ans := Digest32) n}[
                digestAccepted modLimbs nonZero (rest.getD j default) = true ∧
                ∃ d', firstAcceptedDigest modLimbs nonZero rest = some d' ∧ P d' = true] *
              Pr{let d ← ($ᵗ Digest32 : ProbComp Digest32)}[digestAccepted modLimbs nonZero d = false]
              ≤ pAcc * (pAcc * ((r : ℝ≥0∞) / (N : ℝ≥0∞))) +
                (pAcc * ((r : ℝ≥0∞) / (N : ℝ≥0∞))) *
                Pr{let d ← ($ᵗ Digest32 : ProbComp Digest32)}[digestAccepted modLimbs nonZero d = false] :=
                add_le_add (mul_le_mul_of_nonneg_left h1step zero_le)
                  (mul_le_mul_of_nonneg_right hih zero_le)
            _ = (Pr{let d ← ($ᵗ Digest32 : ProbComp Digest32)}[digestAccepted modLimbs nonZero d = true] +
                Pr{let d ← ($ᵗ Digest32 : ProbComp Digest32)}[digestAccepted modLimbs nonZero d = false]) *
                (pAcc * ((r : ℝ≥0∞) / (N : ℝ≥0∞))) := by
                rw [hpAcc_eq]; ring
            _ = pAcc * ((r : ℝ≥0∞) / (N : ℝ≥0∞)) := by rw [hp_add, one_mul]

/-- Run `oa` deterministically using `pref` for the first `pref.length` fresh queries, stopping
either when `oa` halts or immediately before the `(pref.length)`-th fresh query `q_j`. -/
def runPrefix {α : Type} (pref : List Digest32) (oa : OracleComp Sha256ROSpec α)
    (cache : Sha256ROSpec.QueryCache) (births : ByteArray → Option Nat) (realized : Array Digest32) :
    (α × Sha256ROSpec.QueryCache × (ByteArray → Option Nat) × Array Digest32) ⊕
    ((_q : ByteArray) × (Digest32 → OracleComp Sha256ROSpec α) ×
      Sha256ROSpec.QueryCache × (ByteArray → Option Nat) × Array Digest32) :=
  OracleComp.construct
    (fun x cache births realized => Sum.inl (x, cache, births, realized))
    (fun q k ih cache births realized =>
      match cache q with
      | some v => ih v cache births realized
      | none =>
          if realized.size < pref.length then
            let d := pref.getD realized.size default
            ih d (cache.cacheQuery q d) (Function.update births q (some realized.size)) (realized.push d)
          else
            Sum.inr ⟨q, k, cache, births, realized⟩)
    oa cache births realized

lemma detEval_eq_runPrefix {α : Type} (pref tail : List Digest32)
    (oa : OracleComp Sha256ROSpec α) :
    ∀ (cache : Sha256ROSpec.QueryCache) (births : ByteArray → Option Nat) (realized : Array Digest32),
      realized.size ≤ pref.length →
      match runPrefix pref oa cache births realized with
      | Sum.inl res => detEval (fun _ d => d) default (pref ++ tail) oa cache births realized = res
      | Sum.inr ⟨q, k, c', b', r'⟩ =>
          c' q = none ∧ r'.size = pref.length ∧
          detEval (fun _ d => d) default (pref ++ tail) oa cache births realized =
            detEval (fun _ d => d) default (pref ++ tail) (liftM (Sha256ROSpec.query q) >>= k) c' b' r' := by
  induction oa using OracleComp.inductionOn with
  | pure x =>
      intro cache births realized _
      rfl
  | query_bind q k ih =>
      intro cache births realized hsz
      change match (match cache q with
          | some v => runPrefix pref (k v) cache births realized
          | none =>
              if realized.size < pref.length then
                let d := pref.getD realized.size default
                runPrefix pref (k d) (cache.cacheQuery q d)
                  (Function.update births q (some realized.size)) (realized.push d)
              else Sum.inr ⟨q, k, cache, births, realized⟩) with
        | Sum.inl res => detEval (fun _ d => d) default (pref ++ tail) (liftM (Sha256ROSpec.query q) >>= k)
            cache births realized = res
        | Sum.inr ⟨q', k', c', b', r'⟩ =>
            c' q' = none ∧ r'.size = pref.length ∧
            detEval (fun _ d => d) default (pref ++ tail) (liftM (Sha256ROSpec.query q) >>= k)
              cache births realized =
              detEval (fun _ d => d) default (pref ++ tail) (liftM (Sha256ROSpec.query q') >>= k') c' b' r'
      rw [detEval_query_bind]
      cases hq : cache q with
      | some v =>
          simpa only [hq] using ih v cache births realized hsz
      | none =>
          simp only
          by_cases hlt : realized.size < pref.length
          · simp only [hlt, ↓reduceIte]
            have hget : (pref ++ tail).getD realized.size default = pref.getD realized.size default := by
              rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
                List.getElem?_append_left hlt]
            rw [hget]
            exact ih (pref.getD realized.size default)
              (cache.cacheQuery q (pref.getD realized.size default))
              (Function.update births q (some realized.size))
              (realized.push (pref.getD realized.size default)) (by simp; omega)
          · simp only [hlt, ↓reduceIte]
            refine ⟨hq, by omega, ?_⟩
            rw [detEval_query_bind, hq]

lemma runPrefix_bound {α : Type} (pref : List Digest32) (oa : OracleComp Sha256ROSpec α) :
    ∀ (rem : Nat), oa.IsTotalQueryBound rem →
      ∀ (cache : Sha256ROSpec.QueryCache) (births : ByteArray → Option Nat) (realized : Array Digest32),
        match runPrefix pref oa cache births realized with
        | Sum.inl _ => True
        | Sum.inr ⟨q, k, _, _, r'⟩ =>
            (liftM (Sha256ROSpec.query q) >>= k).IsTotalQueryBound (rem - (r'.size - realized.size)) ∧
            realized.size ≤ r'.size := by
  induction oa using OracleComp.inductionOn with
  | pure x =>
      intro rem _ cache births realized; trivial
  | query_bind q k ih =>
      intro rem hrem cache births realized
      rw [isTotalQueryBound_query_bind_iff] at hrem
      change match (match cache q with
          | some v => runPrefix pref (k v) cache births realized
          | none =>
              if realized.size < pref.length then
                let d := pref.getD realized.size default
                runPrefix pref (k d) (cache.cacheQuery q d)
                  (Function.update births q (some realized.size)) (realized.push d)
              else Sum.inr ⟨q, k, cache, births, realized⟩) with
        | Sum.inl _ => True
        | Sum.inr ⟨q', k', _, _, r'⟩ =>
            (liftM (Sha256ROSpec.query q') >>= k').IsTotalQueryBound (rem - (r'.size - realized.size)) ∧
            realized.size ≤ r'.size
      cases hq : cache q with
      | some v =>
          simp only
          have hsub := ih v (rem - 1) (hrem.2 v) cache births realized
          cases hr : runPrefix pref (k v) cache births realized with
          | inl _ => trivial
          | inr s =>
              rcases s with ⟨q', k', c', b', r'⟩
              rw [hr] at hsub
              exact ⟨hsub.1.mono (by omega), hsub.2⟩
      | none =>
          simp only
          by_cases hlt : realized.size < pref.length
          · simp only [hlt, ↓reduceIte]
            let d := pref.getD realized.size default
            have hsub := ih d (rem - 1) (hrem.2 d) (cache.cacheQuery q d)
              (Function.update births q (some realized.size)) (realized.push d)
            cases hr : runPrefix pref (k d) (cache.cacheQuery q d)
                (Function.update births q (some realized.size)) (realized.push d) with
            | inl _ => trivial
            | inr s =>
                rcases s with ⟨q', k', c', b', r'⟩
                rw [hr] at hsub
                have hsz_push : (realized.push d).size = realized.size + 1 := Array.size_push ..
                rw [hsz_push] at hsub
                exact ⟨hsub.1.mono (by omega), by omega⟩
          · simp only [hlt, ↓reduceIte, Nat.sub_self, Nat.sub_zero]
            exact ⟨isTotalQueryBound_query_bind_iff.mpr hrem, le_rfl⟩

lemma detEval_sampleList_evalDistEq_randomOracle {α : Type}
    (oa : OracleComp Sha256ROSpec α) :
    ∀ (rem : Nat), oa.IsTotalQueryBound rem →
      ∀ (pref : List Digest32) (cache : Sha256ROSpec.QueryCache)
        (births : ByteArray → Option Nat) (realized : Array Digest32),
        realized.size = pref.length →
        (show ProbComp (α × Sha256ROSpec.QueryCache) from
          (fun tail => let res := detEval (fun _ d => d) default (pref ++ tail) oa cache births realized
            (res.1, res.2.1)) <$> sampleList (Ans := Digest32) rem) =ᵈ
        (simulateQ Sha256ROSpec.randomOracle oa).run cache := by
  induction oa using OracleComp.inductionOn with
  | pure x =>
      intro rem _ pref cache births realized _
      simp only [detEval_pure, simulateQ_pure, StateT.run_pure, map_eq_bind_pure_comp, Function.comp_def]
      exact OracleComp.EvalDistEq.bind_const _ (pure (x, cache))
  | query_bind q k ih =>
      intro rem hrem pref cache births realized hsz
      rw [isTotalQueryBound_query_bind_iff] at hrem
      cases rem with
      | zero => exact absurd hrem.1 (Nat.not_lt_zero 0)
      | succ n =>
          rw [simulateQ_bind, simulateQ_spec_query, StateT.run_bind, randomOracle.run_eq]
          cases hq : cache q with
          | some v =>
              simp only [pure_bind]
              have hcongr : (fun tail : List Digest32 =>
                  let res := detEval (fun _ d => d) default (pref ++ tail)
                    (liftM (Sha256ROSpec.query q) >>= k) cache births realized
                  (res.1, res.2.1)) =
                  (fun tail : List Digest32 =>
                    let res := detEval (fun _ d => d) default (pref ++ tail) (k v) cache births realized
                    (res.1, res.2.1)) := by
                funext tail; rw [detEval_query_bind, hq]
              rw [hcongr]
              exact ih v (n + 1) ((hrem.2 v).mono (Nat.le_succ n)) pref cache births realized hsz
          | none =>
              simp only [bind_assoc, pure_bind]
              dsimp only [sampleList]
              rw [map_eq_bind_pure_comp, bind_assoc]
              refine EvalDistEq.bind_right ($ᵗ Digest32) fun d => ?_
              have hstep : (sampleList (Ans := Digest32) n >>= fun rest =>
                  let res := detEval (fun _ d => d) default (pref ++ (d :: rest)) (liftM (Sha256ROSpec.query q) >>= k) cache births realized
                  pure (res.1, res.2.1)) =
                  ((fun rest =>
                    let res := detEval (fun _ d => d) default ((pref ++ [d]) ++ rest) (k d)
                      (cache.cacheQuery q d) (Function.update births q (some realized.size))
                      (realized.push d)
                    (res.1, res.2.1)) <$> sampleList (Ans := Digest32) n) := by
                rw [map_eq_bind_pure_comp]
                refine bind_congr fun rest => ?_
                have hget : (pref ++ (d :: rest)).getD realized.size default = d := by
                  rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by omega),
                    hsz, Nat.sub_self]; simp
                have happ : pref ++ (d :: rest) = (pref ++ [d]) ++ rest := by simp
                simp only [Function.comp_def]
                rw [detEval_query_bind, hq, hget, happ]
              simp only [bind_assoc, pure_bind, Function.comp_def]
              rw [hstep]
              exact ih d n (hrem.2 d) (pref ++ [d]) (cache.cacheQuery q d)
                (Function.update births q (some realized.size)) (realized.push d) (by simp [hsz])

lemma fillMissingCache_preserves_cached :
    ∀ (keys : List ByteArray) (c0 : Sha256ROSpec.QueryCache) (c1 : Sha256ROSpec.QueryCache),
      c1 ∈ support (fillMissingCache keys c0) →
      ∀ q v, c0 q = some v → c1 q = some v
  | [], c0, c1, hmem, q, v, hq => by
      simp only [fillMissingCache, support_pure, Set.mem_singleton_iff] at hmem
      subst hmem; exact hq
  | k :: ks, c0, c1, hmem, q, v, hq => by
      dsimp only [fillMissingCache] at hmem
      cases hk : c0 k with
      | some _ =>
          simp only [hk] at hmem
          exact fillMissingCache_preserves_cached ks c0 c1 hmem q v hq
      | none =>
          simp only [hk, mem_support_bind_iff] at hmem
          obtain ⟨d, _, hmem'⟩ := hmem
          have hne : q ≠ k := by intro h; subst h; simp [hq] at hk
          exact fillMissingCache_preserves_cached ks (c0.cacheQuery k d) c1 hmem' q v
            (by rw [QueryCache.cacheQuery_of_ne _ _ hne]; exact hq)

lemma prEvent_detEval_presample_le {α : Type}
    (prog : OracleComp Sha256ROSpec α) {Q_full : Nat} (hQ : prog.IsTotalQueryBound Q_full)
    (pref : List Digest32)
    (q_j : ByteArray) (k_j : Digest32 → OracleComp Sha256ROSpec α)
    (cPre0 : Sha256ROSpec.QueryCache) (bPre0 : ByteArray → Option Nat) (rPre0 : Array Digest32)
    (hrun : runPrefix pref prog ∅ (fun _ => none) #[] = Sum.inr ⟨q_j, k_j, cPre0, bPre0, rPre0⟩)
    (keys : List ByteArray) (hnd : keys.Nodup) (hnone : ∀ q ∈ keys, cPre0 q = none)
    (E : α × Sha256ROSpec.QueryCache → Prop) (P : Sha256ROSpec.QueryCache → Prop)
    (hmono : ∀ x c1 c2, (∀ q v, c1 q = some v → c2 q = some v) → E (x, c1) → E (x, c2))
    (himp : ∀ cPre ∈ support (presampleCache keys cPre0),
      ∀ p ∈ support ((simulateQ Sha256ROSpec.randomOracle (liftM (Sha256ROSpec.query q_j) >>= k_j)).run cPre),
        E p → P cPre) :
    Pr{let tail ← sampleList (Ans := Digest32) (Q_full - pref.length)}[
      let res := detEval (fun _ d => d) default (pref ++ tail) prog ∅ (fun _ => none) #[]
      E (res.1, res.2.1)] ≤
    Pr{let cPre ← presampleCache keys cPre0}[P cPre] := by
  classical
  let : MeasurableSpace (α × Sha256ROSpec.QueryCache) := ⊤
  let : MeasurableSpace Sha256ROSpec.QueryCache := ⊤
  let : MeasurableSpace (List Digest32) := ⊤
  have hrb := runPrefix_bound pref prog Q_full hQ ∅ (fun _ => none) #[]
  rw [hrun] at hrb
  have hpre_eq := detEval_eq_runPrefix pref [] prog ∅ (fun _ => none) #[] (Nat.zero_le _)
  rw [hrun] at hpre_eq
  have hrSz : rPre0.size = pref.length := hpre_eq.2.1
  have hrem : (liftM (Sha256ROSpec.query q_j) >>= k_j).IsTotalQueryBound (Q_full - pref.length) := by
    have := hrb.1
    simp only [Array.size_empty, Nat.sub_zero, hrSz] at this
    exact this
  let oaRest := liftM (Sha256ROSpec.query q_j) >>= k_j
  have hstep1 : Pr{let tail ← sampleList (Ans := Digest32) (Q_full - pref.length)}[
      let res := detEval (fun _ d => d) default (pref ++ tail) prog ∅ (fun _ => none) #[]
      E (res.1, res.2.1)] =
      Pr{let p ← (simulateQ Sha256ROSpec.randomOracle oaRest).run cPre0}[E p] := by
    have hcongr : ∀ tail : List Digest32,
        let res := detEval (fun _ d => d) default (pref ++ tail) prog ∅ (fun _ => none) #[]
        (res.1, res.2.1) =
        let res' := detEval (fun _ d => d) default (pref ++ tail) oaRest cPre0 bPre0 rPre0
        (res'.1, res'.2.1) := fun tail => by
      have heq := detEval_eq_runPrefix pref tail prog ∅ (fun _ => none) #[] (Nat.zero_le _)
      rw [hrun] at heq
      rw [heq.2.2]
    have h1 : Pr{let tail ← sampleList (Ans := Digest32) (Q_full - pref.length)}[
        let res := detEval (fun _ d => d) default (pref ++ tail) prog ∅ (fun _ => none) #[]
        E (res.1, res.2.1)] =
        Pr{let p ← ((fun tail =>
          let res' := detEval (fun _ d => d) default (pref ++ tail) oaRest cPre0 bPre0 rPre0
          (res'.1, res'.2.1)) <$> sampleList (Ans := Digest32) (Q_full - pref.length))}[E p] := by
      rw [prEvent_map]
      exact prEvent_congr _ _ _ fun tail => by simp [hcongr tail]
    rw [h1]
    exact (detEval_sampleList_evalDistEq_randomOracle oaRest
      (Q_full - pref.length) hrem pref cPre0 bPre0 rPre0 hrSz).prEvent_eq _
  rw [hstep1]
  have hstep2 : Pr{let p ← (simulateQ Sha256ROSpec.randomOracle oaRest).run cPre0}[E p] ≤
      Pr{let p ← ((simulateQ Sha256ROSpec.randomOracle oaRest).run cPre0 >>=
        fun p => fillMissingCache keys p.2 >>= fun cFull => pure (p.1, cFull))}[E p] := by
    rw [prEvent_bind_eq_lintegral_of_discrete, prEvent_eq_evalDist_of_discrete,
      ← MeasureTheory.lintegral_indicator_one MeasurableSet.of_discrete]
    refine MeasureTheory.lintegral_mono fun p => ?_
    by_cases hEp : E p
    · simp only [Set.mem_ofPred_eq, hEp, Set.indicator_of_mem, Pi.one_apply]
      rw [prEvent_bind_eq_lintegral_of_discrete]
      have h1 : ∀ cFull ∈ support (fillMissingCache keys p.2),
          Pr{let y ← (pure (p.1, cFull) : ProbComp (α × Sha256ROSpec.QueryCache))}[E y] = 1 := by
        intro cFull hcFull
        rw [prEvent_pure]
        have hEc := hmono p.1 p.2 cFull (fillMissingCache_preserves_cached keys p.2 cFull hcFull) hEp
        simp only [hEc, ↓reduceIte]
      rw [MeasureTheory.lintegral_congr_ae
        (evalDist.ae_of_forall_mem_support _ _ MeasurableSet.of_discrete h1),
        MeasureTheory.lintegral_const, MeasureTheory.measure_univ, one_mul]
    · simp [Set.indicator, hEp]
  refine hstep2.trans ?_
  rw [← (presampleCache_evalDistEq oaRest keys cPre0 hnd hnone).prEvent_eq _,
    prEvent_bind_eq_lintegral_of_discrete, prEvent_eq_evalDist_of_discrete,
    ← MeasureTheory.lintegral_indicator_one MeasurableSet.of_discrete]
  refine MeasureTheory.lintegral_mono_ae
    (evalDist.ae_of_forall_mem_support _ _ MeasurableSet.of_discrete fun cPre hcPre => ?_)
  by_cases hPc : P cPre
  · simp only [Set.mem_ofPred_eq, hPc, Set.indicator_of_mem, Pi.one_apply]
    exact prEvent_le_one _
  · simp only [Set.mem_ofPred_eq, hPc, not_false_eq_true, Set.indicator_of_notMem, nonpos_iff_eq_zero]
    rw [prEvent_eq_evalDist_of_discrete, ← MeasureTheory.lintegral_indicator_one MeasurableSet.of_discrete]
    rw [MeasureTheory.lintegral_eq_zero_iff Measurable.of_discrete]
    refine evalDist.ae_of_forall_mem_support _ _ MeasurableSet.of_discrete fun p hp => ?_
    have hnotE : ¬ E p := fun hEp => hPc (himp cPre hcPre p hp hEp)
    simp [Set.indicator, hnotE]

/-! #### Unified `IPALeafData` & `BlockLChain` Algebraic Extraction (Shared by IPA & Spartan) -/

structure IPALeafData (F : Type) (k : Nat) where
  w : F
  us : Fin k → F
  c : F
  alpha : F
  wU : F
  eU : F
  rPoint : Array F
  z1 : F
  z2 : F

abbrev OpenTriple (F : Type) := Array F × F × F

def IPALeafData.toOpenTriple {F : Type} [FieldModel F] {k : Nat}
    (l : IPALeafData F k) : OpenTriple F :=
  let usArr := Array.ofFn l.us
  let uInvs := batchInvert usArr
  let s' := foldGenScalars l.z1 usArr uInvs
  let uW := (MLE.innerProd s' (EqPoly.evals l.rPoint) - l.c * (l.wU + l.alpha * l.eU)) * l.w
  (s', l.z2, uW)

def vecLinComb {F : Type} [FieldModel F] (n : Nat) {m : Nat}
    (coeffs : Fin m → F) (vs : Fin m → Array F) : Array F :=
  Array.ofFn fun i : Fin n => ∑ t : Fin m, coeffs t * (vs t).getD i.val 0

def openTripleLinComb {F : Type} [FieldModel F] (n : Nat) {m : Nat}
    (coeffs : Fin m → F) (ts : Fin m → OpenTriple F) : OpenTriple F :=
  (vecLinComb n coeffs (fun t => (ts t).1),
   ∑ t : Fin m, coeffs t * (ts t).2.1,
   ∑ t : Fin m, coeffs t * (ts t).2.2)

lemma vecLinComb_size {F : Type} [FieldModel F] (n : Nat) {m : Nat}
    (coeffs : Fin m → F) (vs : Fin m → Array F) :
    (vecLinComb n coeffs vs).size = n := Array.size_ofFn

lemma openTripleLinComb_innerProd {F : Type} [FieldModel F] (n : Nat) {m : Nat}
    (coeffs : Fin m → F) (vs : Fin m → Array F) (eqR : Array F)
    (hvs : ∀ t : Fin m, (vs t).size = n) (heq : eqR.size = n) :
    MLE.innerProd (vecLinComb n coeffs vs) eqR =
      ∑ t : Fin m, coeffs t * MLE.innerProd (vs t) eqR := by
  rw [MLE.innerProd_eq_sum_of_size (vecLinComb_size n coeffs vs) heq]
  have hR : ∀ t : Fin m, MLE.innerProd (vs t) eqR =
      ∑ i : Fin n, (vs t)[i.val]'(by rw [hvs t]; exact i.isLt) * eqR[i.val]'(by rw [heq]; exact i.isLt) :=
    fun t => MLE.innerProd_eq_sum_of_size (hvs t) heq
  simp_rw [hR, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hget : (vecLinComb n coeffs vs)[i.val]'(by rw [vecLinComb_size]; exact i.isLt) =
      ∑ t : Fin m, coeffs t * (vs t)[i.val]'(by rw [hvs t]; exact i.isLt) := by
    simp only [vecLinComb, Array.getElem_ofFn]
    refine Finset.sum_congr rfl fun t _ => ?_
    have hi : i.val < (vs t).size := by rw [hvs t]; exact i.isLt
    simp [Array.getD_eq_getD_getElem?, hi]
  rw [hget, Finset.sum_mul]
  refine Finset.sum_congr rfl fun t _ => by ring

lemma openTripleLinComb_group_eq
    {F Comm Jac CK StdInst RelInst G : Type}
    [FieldModel F] [TranscriptField F] [AddCommGroup G]
    [C : LawfulCommitmentCurve F Comm Jac CK StdInst RelInst G]
    [Module F G]
    (ck : CK) (uIpa : Comm) (n : Nat) (hlen : n ≤ (C.ckGens ck).size)
    {m : Nat} (coeffs : Fin m → F) (ts : Fin m → OpenTriple F) (targets : Fin m → G)
    (ht : ∀ t : Fin m,
      (∑ i : Fin n, ((ts t).1.getD i.val 0) • C.toG ((C.ckGens ck)[i.val]'(lt_of_lt_of_le i.isLt hlen))) +
        (ts t).2.1 • C.toG (C.ckH ck) + (ts t).2.2 • C.toG uIpa = targets t) :
    let res := openTripleLinComb n coeffs ts
    (∑ i : Fin n, (res.1.getD i.val 0) • C.toG ((C.ckGens ck)[i.val]'(lt_of_lt_of_le i.isLt hlen))) +
      res.2.1 • C.toG (C.ckH ck) + res.2.2 • C.toG uIpa =
      ∑ t : Fin m, coeffs t • targets t := by
  dsimp only [openTripleLinComb]
  have h1 : (∑ i : Fin n, ((vecLinComb n coeffs (fun t => (ts t).1)).getD i.val 0) •
        C.toG ((C.ckGens ck)[i.val]'(lt_of_lt_of_le i.isLt hlen))) =
      ∑ t : Fin m, coeffs t • (∑ i : Fin n, ((ts t).1.getD i.val 0) •
        C.toG ((C.ckGens ck)[i.val]'(lt_of_lt_of_le i.isLt hlen))) := by
    have hget : ∀ i : Fin n, (vecLinComb n coeffs (fun t => (ts t).1)).getD i.val 0 =
        ∑ t : Fin m, coeffs t * (ts t).1.getD i.val 0 := fun i => by
      simp [vecLinComb, Array.getD_eq_getD_getElem?, i.isLt]
    simp_rw [hget, Finset.sum_smul, Finset.smul_sum, mul_smul]
    exact Finset.sum_comm
  rw [h1, Finset.sum_smul, Finset.sum_smul, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [← ht t, smul_add, smul_add, smul_smul, smul_smul]

def mkIPADlr {F : Type} [FieldModel F] (n : Nat) (a : Array F) (r uW : F) :
    Option (Fin n) ⊕ Unit → F
  | .inl (some i) => a.getD i.val 0
  | .inl none => r
  | .inr () => uW

def isNonZeroIPADlr {F : Type} [FieldModel F] (n : Nat) (a : Array F) (r uW : F) : Bool :=
  (r != 0) || (uW != 0) || (List.finRange n).any (fun i => a.getD i.val 0 != 0)

lemma isNonZeroIPADlr_iff {F : Type} [FieldModel F] (n : Nat) (a : Array F) (r uW : F) :
    isNonZeroIPADlr n a r uW = true ↔ mkIPADlr n a r uW ≠ 0 := by
  dsimp only [isNonZeroIPADlr]
  simp only [Bool.or_eq_true, bne_iff_ne, List.any_eq_true, List.mem_finRange, true_and]
  constructor
  · rintro ((hr | huW) | ⟨i, hi⟩) h0
    · exact hr (congrFun h0 (.inl none))
    · exact huW (congrFun h0 (.inr ()))
    · exact hi (congrFun h0 (.inl (some i)))
  · intro hne
    by_contra hall
    push Not at hall
    rcases hall with ⟨⟨hr, huW⟩, ha⟩
    apply hne
    funext x
    rcases x with (none | i) | ⟨⟩
    · exact hr
    · exact ha i
    · exact huW

lemma mkIPADlr_representationEval
    {F Comm Jac CK StdInst RelInst G : Type}
    [FieldModel F] [TranscriptField F] [AddCommGroup G]
    [C : LawfulCommitmentCurve F Comm Jac CK StdInst RelInst G]
    [Module F G]
    (ck : CK) (uIpa : Comm) (n : Nat) (hlen : n ≤ (C.ckGens ck).size)
    (a : Array F) (r uW : F) :
    DiscreteLogRelation.representationEval (ipaBasis (F := F) (G := G) (C := C) ck uIpa n hlen)
        (mkIPADlr n a r uW) =
      (∑ i : Fin n, (a.getD i.val 0) • C.toG ((C.ckGens ck)[i.val]'(lt_of_lt_of_le i.isLt hlen))) +
        r • C.toG (C.ckH ck) + uW • C.toG uIpa := by
  rw [ipaBasis_representationEval_eq]
  rfl

def diffOpenTripleToDlr {F : Type} [FieldModel F] (n : Nat)
    (t0 t1 : OpenTriple F) : Option (Fin n) ⊕ Unit → F :=
  mkIPADlr n (Array.ofFn fun i : Fin n => t0.1.getD i.val 0 - t1.1.getD i.val 0)
    (t0.2.1 - t1.2.1) (t0.2.2 - t1.2.2)

lemma diffOpenTripleToDlr_sound
    {F Comm Jac CK StdInst RelInst G : Type}
    [FieldModel F] [TranscriptField F] [AddCommGroup G]
    [C : LawfulCommitmentCurve F Comm Jac CK StdInst RelInst G]
    [Module F G]
    (ck : CK) (uIpa : Comm) (n : Nat) (hlen : n ≤ (C.ckGens ck).size)
    (t0 t1 : OpenTriple F) (target : G)
    (h0 : (∑ i : Fin n, (t0.1.getD i.val 0) • C.toG ((C.ckGens ck)[i.val]'(lt_of_lt_of_le i.isLt hlen))) +
      t0.2.1 • C.toG (C.ckH ck) + t0.2.2 • C.toG uIpa = target)
    (h1 : (∑ i : Fin n, (t1.1.getD i.val 0) • C.toG ((C.ckGens ck)[i.val]'(lt_of_lt_of_le i.isLt hlen))) +
      t1.2.1 • C.toG (C.ckH ck) + t1.2.2 • C.toG uIpa = target) :
    DiscreteLogRelation.representationEval (ipaBasis (F := F) (G := G) (C := C) ck uIpa n hlen)
      (diffOpenTripleToDlr n t0 t1) = 0 := by
  dsimp only [diffOpenTripleToDlr]
  rw [mkIPADlr_representationEval]
  have hget : ∀ i : Fin n,
      (Array.ofFn fun j : Fin n => t0.1.getD j.val 0 - t1.1.getD j.val 0).getD i.val 0 =
        t0.1.getD i.val 0 - t1.1.getD i.val 0 := fun i => by
    simp [Array.getD_eq_getD_getElem?, i.isLt]
  simp_rw [hget, sub_smul, Finset.sum_sub_distrib]
  have hsub : ((∑ i : Fin n, t0.1.getD i.val 0 • C.toG ((C.ckGens ck)[i.val]'(lt_of_lt_of_le i.isLt hlen))) -
      ∑ i : Fin n, t1.1.getD i.val 0 • C.toG ((C.ckGens ck)[i.val]'(lt_of_lt_of_le i.isLt hlen))) +
      (t0.2.1 • C.toG (C.ckH ck) - t1.2.1 • C.toG (C.ckH ck)) +
      (t0.2.2 • C.toG uIpa - t1.2.2 • C.toG uIpa) =
      ((∑ i : Fin n, t0.1.getD i.val 0 • C.toG ((C.ckGens ck)[i.val]'(lt_of_lt_of_le i.isLt hlen))) +
        t0.2.1 • C.toG (C.ckH ck) + t0.2.2 • C.toG uIpa) -
      ((∑ i : Fin n, t1.1.getD i.val 0 • C.toG ((C.ckGens ck)[i.val]'(lt_of_lt_of_le i.isLt hlen))) +
        t1.2.1 • C.toG (C.ckH ck) + t1.2.2 • C.toG uIpa) := by abel
  rw [hsub, h0, h1, sub_self]

lemma diffOpenTripleToDlr_ne_zero_of_w {F : Type} [FieldModel F] (n : Nat)
    (t0 t1 : OpenTriple F) (eqR : Array F) (v w0 w1 : F)
    (hsz0 : t0.1.size = n) (hsz1 : t1.1.size = n) (heq : eqR.size = n)
    (hw0 : t0.2.2 = (MLE.innerProd t0.1 eqR - v) * w0)
    (hw1 : t1.2.2 = (MLE.innerProd t1.1 eqR - v) * w1)
    (hdiff : MLE.innerProd t0.1 eqR ≠ v) (hne : w0 ≠ w1) :
    diffOpenTripleToDlr n t0 t1 ≠ 0 := by
  intro h0
  have ha_eq : ∀ i : Fin n, t0.1.getD i.val 0 = t1.1.getD i.val 0 := fun i => by
    have hi := congrFun h0 (.inl (some i))
    dsimp only [diffOpenTripleToDlr, mkIPADlr, Pi.zero_apply] at hi
    rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem (by simp), Option.getD_some,
      Array.getElem_ofFn] at hi
    exact sub_eq_zero.mp hi
  have hip_eq : MLE.innerProd t0.1 eqR = MLE.innerProd t1.1 eqR := by
    rw [MLE.innerProd_eq_sum_of_size hsz0 heq, MLE.innerProd_eq_sum_of_size hsz1 heq]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hi := ha_eq i
    simp only [Array.getD_eq_getD_getElem?, hsz0, hsz1, i.isLt, Array.getElem?_eq_getElem,
      Option.getD_some] at hi
    rw [hi]
  have huW := congrFun h0 (.inr ())
  dsimp only [diffOpenTripleToDlr, mkIPADlr, Pi.zero_apply] at huW
  rw [hw0, hw1, ← hip_eq, ← mul_sub] at huW
  rcases mul_eq_zero.mp huW with h1 | h2
  · exact hdiff (sub_eq_zero.mp h1)
  · exact hne (sub_eq_zero.mp h2)


/-! ### Increment 2C-1: `BlockRes` Algebraic Combiners, Root Bounds & Multi-Slot Pre-Sampling -/

inductive BlockRes (F : Type) (k : Nat) where
  | dlr (coeffs : Option (Fin (2 ^ k)) ⊕ Unit → F)
  | open1 (op : OpenTriple F)
  | open2 (wOp eOp : OpenTriple F)

def openTripleEval
    {F Comm Jac CK StdInst RelInst G : Type}
    [FieldModel F] [TranscriptField F] [AddCommGroup G]
    [C : LawfulCommitmentCurve F Comm Jac CK StdInst RelInst G]
    [Module F G]
    (ck : CK) (uIpa : Comm) (n : Nat) (hlen : n ≤ (C.ckGens ck).size)
    (op : OpenTriple F) : G :=
  (∑ i : Fin n, (op.1.getD i.val 0) • C.toG ((C.ckGens ck)[i.val]'(lt_of_lt_of_le i.isLt hlen))) +
    op.2.1 • C.toG (C.ckH ck) + op.2.2 • C.toG uIpa

def ValidOpenTriple
    {F Comm Jac CK StdInst RelInst G : Type}
    [FieldModel F] [TranscriptField F] [AddCommGroup G]
    [C : LawfulCommitmentCurve F Comm Jac CK StdInst RelInst G]
    [Module F G]
    (ck : CK) (uIpa : Comm) (n : Nat) (hlen : n ≤ (C.ckGens ck).size)
    (wLocked : Bool) (target : G) (eqR : Array F) (vTarget w : F) (op : OpenTriple F) : Prop :=
  op.1.size = n ∧
  openTripleEval ck uIpa n hlen op = target ∧
  (if wLocked then op.2.2 = (MLE.innerProd op.1 eqR - vTarget) * w
   else op.2.2 = 0 ∧ MLE.innerProd op.1 eqR = vTarget)


def combineAlphaLock {F : Type} [FieldModel F] {k : Nat}
    (alpha0 alpha1 : F) (r0 r1 : BlockRes F k) : Option (BlockRes F k) :=
  match r0, r1 with
  | .dlr c, _ => some (.dlr c)
  | _, .dlr c => some (.dlr c)
  | .open1 op0, .open1 op1 =>
      let invDiff := (alpha1 - alpha0)⁻¹
      let eOp := openTripleLinComb (2 ^ k) (fun t : Fin 2 => if t.val = 0 then -invDiff else invDiff)
        (fun t : Fin 2 => if t.val = 0 then op0 else op1)
      let wOp := openTripleLinComb (2 ^ k) (fun t : Fin 2 => if t.val = 0 then 1 else -alpha0)
        (fun t : Fin 2 => if t.val = 0 then op0 else eOp)
      some (.open2 wOp eOp)
  | _, _ => none


def combineWLock {F : Type} [FieldModel F] {k : Nat}
    (nFloat : Nat) (eqR : Array F) (wU eU alpha : F)
    (r0 r1 : BlockRes F k) : Option (BlockRes F k) :=
  match r0, r1 with
  | .dlr c, _ => some (.dlr c)
  | _, .dlr c => some (.dlr c)
  | .open1 op0, .open1 op1 =>
      let vTarget := if nFloat == 2 then wU + alpha * eU else wU
      if op0.2.2 == 0 && MLE.innerProd op0.1 eqR == vTarget then
        some (.open1 op0)
      else
        some (.dlr (diffOpenTripleToDlr (2 ^ k) op0 op1))
  | .open2 wOp0 eOp0, .open2 wOp1 eOp1 =>
      if wOp0.2.2 != 0 || MLE.innerProd wOp0.1 eqR != wU then
        some (.dlr (diffOpenTripleToDlr (2 ^ k) wOp0 wOp1))
      else if eOp0.2.2 != 0 || MLE.innerProd eOp0.1 eqR != eU then
        some (.dlr (diffOpenTripleToDlr (2 ^ k) eOp0 eOp1))
      else
        some (.open2 wOp0 eOp0)
  | _, _ => none


lemma prEvent_sampleAcceptedDigestProb_fieldPred_le {F : Type} [FieldModel F] [Fintype F]
    (ofCanonical : Limbs4 → F)
    (hof : ∀ l : Limbs4, l.toNat < FieldModel.modulus F → ofCanonical l = (l.toNat : F))
    (hBound : FieldModel.modulus F < 2 ^ 255) (hPos : 1 < FieldModel.modulus F)
    (nonZero : Bool) (P : F → Prop) [DecidablePred P] (M : Nat)
    (hcard : (Finset.univ.filter fun x : F => (nonZero → x ≠ 0) ∧ P x).card ≤ M) :
    let N := if nonZero then FieldModel.modulus F - 1 else FieldModel.modulus F
    Pr{let d ← sampleAcceptedDigestProb nonZero N}[P (digestToField ofCanonical d)] ≤
      (M : ℝ≥0∞) / (N : ℝ≥0∞) := by
  intro N
  let : MeasurableSpace Digest32 := ⊤
  let : MeasurableSpace (Fin (N - 1 + 1)) := ⊤
  have hNpos : 0 < N := by dsimp only [N]; split_ifs <;> omega
  have hNeq : N - 1 + 1 = N := by omega
  dsimp only [sampleAcceptedDigestProb]
  rw [prEvent_bind_eq_lintegral_of_discrete,
    show ($[0..(N - 1)] : ProbComp (Fin (N - 1 + 1))) = ProbComp.uniformFin (N - 1) from rfl,
    ProbComp.lintegral_evalDist_uniformFin]
  have hcast : ((N - 1 : Nat) + 1 : ℝ≥0∞) = (N : ℝ≥0∞) := by exact_mod_cast hNeq
  rw [hcast]
  let valOf : Fin (N - 1 + 1) → F := fun c =>
    if nonZero then ((c.val + 1 : Nat) : F) else (c.val : F)
  have hval_eq : ∀ (c : Fin (N - 1 + 1)) (b : Fin 2),
      digestToField ofCanonical (digestWithIdx nonZero c.val ⟨b.val, b.isLt⟩) = valOf c := by
    intro c b
    have hcLt : c.val < N := by have := c.isLt; omega
    dsimp only [digestToField, valOf]
    cases nonZero with
    | false =>
        have hc : c.val < FieldModel.modulus F := by dsimp only [N] at hcLt; simpa using hcLt
        have hb := (bytesTo255BitLimbs4_digestWithIdx false hBound hc b).2.2
        have hlt : (bytesTo255BitLimbs4 (digestWithIdx false c.val b).toByteArray).toNat <
            FieldModel.modulus F := by rw [hb]; exact hc
        rw [hof _ hlt, hb]; simp
    | true =>
        have hc : c.val < FieldModel.modulus F - 1 := by dsimp only [N] at hcLt; simpa using hcLt
        have hb := (bytesTo255BitLimbs4_digestWithIdx true hBound hc b).2.2
        have hlt : (bytesTo255BitLimbs4 (digestWithIdx true c.val b).toByteArray).toNat <
            FieldModel.modulus F := by rw [hb]; simp only [↓reduceIte]; omega
        rw [hof _ hlt, hb]; simp
  have hinj : Function.Injective valOf := by
    intro c1 c2 h
    have hc1Lt : c1.val < N := by have := c1.isLt; omega
    have hc2Lt : c2.val < N := by have := c2.isLt; omega
    dsimp only [valOf] at h
    cases nonZero with
    | false =>
        simp only [Bool.false_eq_true, ↓reduceIte] at h
        have h1 : c1.val < FieldModel.modulus F := by dsimp only [N] at hc1Lt; simpa using hc1Lt
        have h2 : c2.val < FieldModel.modulus F := by dsimp only [N] at hc2Lt; simpa using hc2Lt
        exact Fin.ext (FieldModel.natCast_injective_of_lt (F := F) h1 h2 h)
    | true =>
        simp only [↓reduceIte] at h
        have h1 : c1.val < FieldModel.modulus F - 1 := by dsimp only [N] at hc1Lt; simpa using hc1Lt
        have h2 : c2.val < FieldModel.modulus F - 1 := by dsimp only [N] at hc2Lt; simpa using hc2Lt
        have heq := FieldModel.natCast_injective_of_lt (F := F) (by omega) (by omega) h
        exact Fin.ext (by omega)
  have hnz : ∀ c : Fin (N - 1 + 1), nonZero = true → valOf c ≠ 0 := by
    intro c htrue
    have hcLt : c.val < N := by have := c.isLt; omega
    dsimp only [valOf]; rw [ite_eq_left htrue]
    intro h0
    have h1 : c.val < FieldModel.modulus F - 1 := by dsimp only [N] at hcLt; simpa [htrue] using hcLt
    have := FieldModel.natCast_injective_of_lt (F := F) (by omega : c.val + 1 < FieldModel.modulus F)
      (by omega : 0 < FieldModel.modulus F) (by simpa using h0)
    omega
  have hterm : ∀ c : Fin (N - 1 + 1),
      Pr{let d ← (do let b : Fin 2 ← ($[0..1] : ProbComp (Fin 2))
                     pure (digestWithIdx nonZero c.val ⟨b.val, b.isLt⟩))}[
        P (digestToField ofCanonical d)] = if P (valOf c) then 1 else 0 := by
    intro c
    rw [prEvent_bind_eq_lintegral_of_discrete]
    have hcongr : ∀ b : Fin 2,
        Pr{let d ← (pure (digestWithIdx nonZero c.val ⟨b.val, b.isLt⟩) : ProbComp Digest32)}[
          P (digestToField ofCanonical d)] = if P (valOf c) then 1 else 0 := fun b => by
      rw [prEvent_pure, hval_eq c b]
    simp_rw [hcongr]
    rw [MeasureTheory.lintegral_const, MeasureTheory.measure_univ, mul_one]
  simp_rw [hterm]
  rw [Finset.sum_boole]
  refine ENNReal.div_le_div_right ?_ _
  have hcard_le : (Finset.univ.filter fun c : Fin (N - 1 + 1) => P (valOf c)).card ≤
      (Finset.univ.filter fun x : F => (nonZero → x ≠ 0) ∧ P x).card := by
    refine Finset.card_le_card_of_injOn valOf ?_ (fun a _ b _ h => hinj h)
    intro c hc
    have hPc := (Finset.mem_filter.mp hc).2
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨hnz c, hPc⟩⟩
  exact_mod_cast hcard_le.trans hcard

lemma prEvent_firstAcceptedDigest_pred_eq (modLimbs : Limbs4) (nMod : Nat)
    (hMod : modLimbs.toNat = nMod) (hBound : nMod < 2 ^ 255) (hPos : 1 < nMod)
    (nonZero : Bool) (P : Digest32 → Prop) [DecidablePred P] :
    ∀ L : Nat,
      let N := if nonZero then nMod - 1 else nMod
      Pr{let xs ← sampleList (Ans := Digest32) L}[
          ∃ d', firstAcceptedDigest modLimbs nonZero xs = some d' ∧ P d'] =
        Pr{let xs ← sampleList (Ans := Digest32) L}[(firstAcceptedDigest modLimbs nonZero xs).isSome] *
          Pr{let d ← sampleAcceptedDigestProb nonZero N}[P d] := by
  intro L
  let : MeasurableSpace Digest32 := ⊤
  let : MeasurableSpace (List Digest32) := ⊤
  let N := if nonZero then nMod - 1 else nMod
  let pAcc : ℝ≥0∞ := (N : ℝ≥0∞) * ((2 : ℝ≥0∞) / (2 ^ 256 : ℝ≥0∞))
  have hp_one : Pr{let d ← ($ᵗ Digest32 : ProbComp Digest32)}[digestAccepted modLimbs nonZero d = true] = pAcc := by
    rw [prEvent_eq_evalDist_of_discrete, ← MeasureTheory.lintegral_indicator_one MeasurableSet.of_discrete]
    have heq := lintegral_uniformDigest32_accepted_eq_pAcc modLimbs nMod hMod hBound hPos nonZero (fun _ => 1)
    dsimp only at heq
    rw [MeasureTheory.lintegral_const, MeasureTheory.measure_univ, mul_one, mul_one] at heq
    dsimp only [pAcc, N]
    rw [← heq]
    refine MeasureTheory.lintegral_congr fun d => ?_
    by_cases h : digestAccepted modLimbs nonZero d = true <;> simp [Set.indicator, h]
  have hp_P : Pr{let d ← ($ᵗ Digest32 : ProbComp Digest32)}[
      digestAccepted modLimbs nonZero d = true ∧ P d] =
      pAcc * Pr{let d ← sampleAcceptedDigestProb nonZero N}[P d] := by
    rw [prEvent_eq_evalDist_of_discrete, ← MeasureTheory.lintegral_indicator_one MeasurableSet.of_discrete,
      prEvent_eq_evalDist_of_discrete, ← MeasureTheory.lintegral_indicator_one MeasurableSet.of_discrete]
    have heq := lintegral_uniformDigest32_accepted_eq_pAcc modLimbs nMod hMod hBound hPos nonZero
      (Set.indicator {d : Digest32 | P d} 1)
    dsimp only at heq
    dsimp only [pAcc, N]
    rw [← heq]
    refine MeasureTheory.lintegral_congr fun d => ?_
    by_cases h1 : digestAccepted modLimbs nonZero d = true <;> by_cases h2 : P d <;> simp [Set.indicator, h1, h2]
  induction L with
  | zero =>
      rw [prEvent_eq_evalDist_of_discrete, prEvent_eq_evalDist_of_discrete]
      simp [sampleList, firstAcceptedDigest]
  | succ n ih =>
      have hrec : ∀ (Q : Digest32 → Prop),
          Pr{let xs ← sampleList (Ans := Digest32) (n + 1)}[
            ∃ d', firstAcceptedDigest modLimbs nonZero xs = some d' ∧ Q d'] =
          Pr{let d ← ($ᵗ Digest32 : ProbComp Digest32)}[digestAccepted modLimbs nonZero d = true ∧ Q d] +
          Pr{let d ← ($ᵗ Digest32 : ProbComp Digest32)}[digestAccepted modLimbs nonZero d = false] *
            Pr{let xs ← sampleList (Ans := Digest32) n}[
              ∃ d', firstAcceptedDigest modLimbs nonZero xs = some d' ∧ Q d'] := by
        intro Q
        dsimp only [sampleList]
        rw [prEvent_bind_eq_lintegral_of_discrete]
        trans (∫⁻ d : Digest32,
            (Set.indicator {d | digestAccepted modLimbs nonZero d = true ∧ Q d} 1 d +
             Set.indicator {d | digestAccepted modLimbs nonZero d = false}
               (fun _ => Pr{let xs ← sampleList (Ans := Digest32) n}[
                 ∃ d', firstAcceptedDigest modLimbs nonZero xs = some d' ∧ Q d']) d)
            ∂𝒟[($ᵗ Digest32 : ProbComp Digest32)])
        · refine MeasureTheory.lintegral_congr fun d => ?_
          have hmap : (sampleList (Ans := Digest32) n >>= fun rest => pure (d :: rest)) =
              ((d :: ·) <$> sampleList (Ans := Digest32) n) := by rw [map_eq_bind_pure_comp]; rfl
          rw [hmap, prEvent_map]
          cases hacc : digestAccepted modLimbs nonZero d with
          | true =>
              by_cases hQd : Q d
              · have h1 : Pr{let rest ← sampleList (Ans := Digest32) n}[
                    ∃ d', firstAcceptedDigest modLimbs nonZero (d :: rest) = some d' ∧ Q d'] = 1 := by
                  have : Pr{let rest ← sampleList (Ans := Digest32) n}[
                      ∃ d', firstAcceptedDigest modLimbs nonZero (d :: rest) = some d' ∧ Q d'] =
                    Pr{let rest ← sampleList (Ans := Digest32) n}[True] :=
                    prEvent_congr _ _ _ fun _ => by simp [firstAcceptedDigest, hacc, hQd]
                  rw [this, prEvent_eq_evalDist_of_discrete]; simp
                rw [h1]; simp [Set.indicator, hacc, hQd]
              · have h0 : Pr{let rest ← sampleList (Ans := Digest32) n}[
                    ∃ d', firstAcceptedDigest modLimbs nonZero (d :: rest) = some d' ∧ Q d'] = 0 := by
                  rw [prEvent_eq_evalDist_of_discrete]
                  have hemp : {rest : List Digest32 | ∃ d', firstAcceptedDigest modLimbs nonZero (d :: rest) = some d' ∧ Q d'} = ∅ := by
                    ext rest; simp [firstAcceptedDigest, hacc, hQd]
                  rw [hemp, MeasureTheory.measure_empty]
                rw [h0]; simp [Set.indicator, hacc, hQd]
          | false =>
              have hsame : Pr{let rest ← sampleList (Ans := Digest32) n}[
                  ∃ d', firstAcceptedDigest modLimbs nonZero (d :: rest) = some d' ∧ Q d'] =
                Pr{let rest ← sampleList (Ans := Digest32) n}[
                  ∃ d', firstAcceptedDigest modLimbs nonZero rest = some d' ∧ Q d'] :=
                prEvent_congr _ _ _ fun rest => by simp [firstAcceptedDigest, hacc]
              rw [hsame]; simp [Set.indicator, hacc]
        · rw [MeasureTheory.lintegral_add_left Measurable.of_discrete,
            MeasureTheory.lintegral_indicator_one MeasurableSet.of_discrete,
            MeasureTheory.lintegral_indicator_const MeasurableSet.of_discrete,
            ← prEvent_eq_evalDist_of_discrete, ← prEvent_eq_evalDist_of_discrete, mul_comm]
      have hT : ∀ m, Pr{let xs ← sampleList (Ans := Digest32) m}[
            (firstAcceptedDigest modLimbs nonZero xs).isSome] =
          Pr{let xs ← sampleList (Ans := Digest32) m}[
            ∃ d', firstAcceptedDigest modLimbs nonZero xs = some d' ∧ True] := fun m =>
        prEvent_congr _ _ _ fun xs => by cases firstAcceptedDigest modLimbs nonZero xs <;> simp
      rw [hrec P, hT (n + 1), hrec (fun _ => True), ← hT n, ih, hp_P]
      have hTrue : Pr{let d ← ($ᵗ Digest32 : ProbComp Digest32)}[
          digestAccepted modLimbs nonZero d = true ∧ True] = pAcc := by
        rw [← hp_one]; exact prEvent_congr _ _ _ fun _ => by simp
      rw [hTrue]; ring

lemma presampleCache_append (l1 l2 : List ByteArray) (cache : Sha256ROSpec.QueryCache) :
    presampleCache (l1 ++ l2) cache = (presampleCache l1 cache >>= presampleCache l2) := by
  induction l1 generalizing cache with
  | nil => simp [presampleCache]
  | cons q rest ih =>
      simp only [List.cons_append, presampleCache, bind_assoc]
      congr 1; funext d; exact ih _

def applyKeyVals (keys : List ByteArray) (vals : List Digest32)
    (cache : Sha256ROSpec.QueryCache) : Sha256ROSpec.QueryCache :=
  match keys, vals with
  | q :: qs, d :: ds => applyKeyVals qs ds (cache.cacheQuery q d)
  | _, _ => cache

lemma presampleCache_eq_sampleList (keys : List ByteArray) (cache : Sha256ROSpec.QueryCache) :
    presampleCache keys cache = (do
      let vals ← sampleList (Ans := Digest32) keys.length
      pure (applyKeyVals keys vals cache)) := by
  induction keys generalizing cache with
  | nil => simp [presampleCache, sampleList, applyKeyVals]
  | cons q qs ih =>
      simp only [List.length_cons, presampleCache, sampleList, bind_assoc]
      congr 1; funext d
      rw [ih (cache.cacheQuery q d)]
      simp only [pure_bind, applyKeyVals]

lemma applyKeyVals_lookup_of_mem_nodup (keys : List ByteArray) (vals : List Digest32)
    (cache : Sha256ROSpec.QueryCache) (hnd : keys.Nodup) (hlen : vals.length = keys.length)
    {i : Nat} (hi : i < keys.length) :
    (applyKeyVals keys vals cache) (keys[i]'hi) = some (vals[i]'(by omega)) := by
  induction keys generalizing vals cache i with
  | nil => simp at hi
  | cons q qs ih =>
      cases vals with
      | nil => simp at hlen
      | cons d ds =>
          simp only [List.nodup_cons] at hnd
          simp only [List.length_cons, Nat.add_right_cancel_iff] at hlen
          dsimp only [applyKeyVals]
          cases i with
          | zero =>
              have hnot : q ∉ qs := hnd.1
              have hpres : ∀ (ks : List ByteArray) (vs : List Digest32) (c : Sha256ROSpec.QueryCache),
                  q ∉ ks → (applyKeyVals ks vs c) q = c q := by
                intro ks vs c hq
                induction ks generalizing vs c with
                | nil => rfl
                | cons k ks' ihk =>
                    cases vs with
                    | nil => rfl
                    | cons v vs' =>
                        simp only [List.mem_cons, not_or] at hq
                        dsimp only [applyKeyVals]
                        rw [ihk vs' _ hq.2, QueryCache.cacheQuery_of_ne _ _ hq.1]
              simp only [List.getElem_cons_zero]
              rw [hpres qs ds _ hnot, QueryCache.cacheQuery_self]
          | succ j =>
              exact ih ds (cache.cacheQuery q d) hnd.2 hlen (by simpa using hi)

lemma applyKeyVals_lookup_of_not_mem (keys : List ByteArray) (vals : List Digest32)
    (cache : Sha256ROSpec.QueryCache) {q : ByteArray} (hnot : q ∉ keys) :
    (applyKeyVals keys vals cache) q = cache q := by
  induction keys generalizing vals cache with
  | nil => rfl
  | cons k ks ih =>
      cases vals with
      | nil => rfl
      | cons d ds =>
          simp only [List.mem_cons, not_or] at hnot
          dsimp only [applyKeyVals]
          rw [ih ds _ hnot.2, QueryCache.cacheQuery_of_ne _ _ hnot.1]

/-! ### Increment 2C-2a: `collectLGood` Engine, `RowBasis` Linear Algebra & Generalized `foldedTargetSet` -/

inductive CollectOut (St : Type) where
  | done (st : St)
  | badStop
  | timeout

def collectLGoodOC {Ans Proj α St : Type}
    (trial : OracleComp (unifSpec + InternalSeededRerunSpec Ans Proj) (Option α))
    (isDone : St → Bool) (isGood : St → α → Bool) (advance : St → α → St) :
    Nat → Nat → Nat → St →
    OracleComp (unifSpec + InternalSeededRerunSpec Ans Proj) (Option St)
  | 0, _, _, st => pure (some st)
  | _, 0, _, _ => pure none
  | _, _, 0, _ => pure none
  | remG + 1, remB + 1, budget + 1, st =>
      if isDone st then pure (some st)
      else do
        match ← trial with
        | none => collectLGoodOC trial isDone isGood advance (remG + 1) (remB + 1) budget st
        | some a =>
            if isGood st a then
              collectLGoodOC trial isDone isGood advance remG (remB + 1) budget (advance st a)
            else
              collectLGoodOC trial isDone isGood advance (remG + 1) remB budget st

def collectLGoodProbRaw {α St : Type}
    (trialProb : ProbComp (Option α × Nat))
    (isDone : St → Bool) (isGood : St → α → Bool) (advance : St → α → St) :
    Nat → Nat → Nat → St → ProbComp (CollectOut St × Nat)
  | 0, _, _, st => pure (.done st, 0)
  | _, 0, _, _ => pure (.badStop, 0)
  | _, _, 0, _ => pure (.timeout, 0)
  | remG + 1, remB + 1, budget + 1, st =>
      if isDone st then pure (.done st, 0)
      else do
        let z ← trialProb
        match z.1 with
        | none =>
            (fun t : CollectOut St × Nat => (t.1, z.2 + t.2)) <$>
              collectLGoodProbRaw trialProb isDone isGood advance (remG + 1) (remB + 1) budget st
        | some a =>
            if isGood st a then
              (fun t : CollectOut St × Nat => (t.1, z.2 + t.2)) <$>
                collectLGoodProbRaw trialProb isDone isGood advance remG (remB + 1) budget (advance st a)
            else
              (fun t : CollectOut St × Nat => (t.1, z.2 + t.2)) <$>
                collectLGoodProbRaw trialProb isDone isGood advance (remG + 1) remB budget st

def collectOutToOption {St : Type} : CollectOut St → Option St
  | .done st => some st
  | .badStop => none
  | .timeout => none

def collectLGoodProb {α St : Type}
    (trialProb : ProbComp (Option α × Nat))
    (isDone : St → Bool) (isGood : St → α → Bool) (advance : St → α → St)
    (remG remB budget : Nat) (st : St) : ProbComp (Option St × Nat) :=
  (fun p => (collectOutToOption p.1, p.2)) <$>
    collectLGoodProbRaw trialProb isDone isGood advance remG remB budget st

lemma simulateQ_collectLGoodOC_run {Ans Proj α St : Type}
    (impl : QueryImpl (InternalSeededRerunSpec Ans Proj) (StateT Nat ProbComp))
    (himpl : ∀ (q : List Ans) (count : Nat),
      (impl q).run count = (fun z => (z.1, count + z.2)) <$> (impl q).run 0)
    (trial : OracleComp (unifSpec + InternalSeededRerunSpec Ans Proj) (Option α))
    (isDone : St → Bool) (isGood : St → α → Bool) (advance : St → α → St) :
    ∀ (budget remG remB : Nat) (st : St),
      (simulateQ (QueryImpl.ofLift unifSpec (StateT Nat ProbComp) + impl)
          (collectLGoodOC trial isDone isGood advance remG remB budget st)).run 0 =
        collectLGoodProb
          ((simulateQ (QueryImpl.ofLift unifSpec (StateT Nat ProbComp) + impl) trial).run 0)
          isDone isGood advance remG remB budget st := by
  have himpl_sum : ∀ (q : Nat ⊕ List Ans) (count : Nat),
      ((QueryImpl.ofLift unifSpec (StateT Nat ProbComp) + impl) q).run count =
        (fun z => (z.1, count + z.2)) <$>
          ((QueryImpl.ofLift unifSpec (StateT Nat ProbComp) + impl) q).run 0 := by
    intro q count
    cases q with
    | inl n =>
        simp [QueryImpl.ofLift, liftM, Functor.map_map]
    | inr seed => exact himpl seed count
  have hshift : ∀ {β : Type} (oa : OracleComp (unifSpec + InternalSeededRerunSpec Ans Proj) β) (count : Nat),
      (simulateQ (QueryImpl.ofLift unifSpec (StateT Nat ProbComp) + impl) oa).run count =
        (fun z => (z.1, count + z.2)) <$>
          (simulateQ (QueryImpl.ofLift unifSpec (StateT Nat ProbComp) + impl) oa).run 0 := by
    intro β oa
    induction oa using OracleComp.inductionOn with
    | pure x => intro count; simp
    | query_bind q k ih =>
        intro count
        rw [simulateQ_bind, simulateQ_spec_query, StateT.run_bind, StateT.run_bind,
          himpl_sum q count, bind_map_left, map_bind]
        refine bind_congr fun z => ?_
        rw [ih z.1 (count + z.2), ih z.1 z.2, Functor.map_map]
        congr 1; funext w; simp [Nat.add_assoc]
  intro budget
  induction budget with
  | zero =>
      intro remG remB st
      cases remG with
      | zero => simp [collectLGoodOC, collectLGoodProb, collectLGoodProbRaw, collectOutToOption]
      | succ g =>
          cases remB with
          | zero => simp [collectLGoodOC, collectLGoodProb, collectLGoodProbRaw, collectOutToOption]
          | succ b => simp [collectLGoodOC, collectLGoodProb, collectLGoodProbRaw, collectOutToOption]
  | succ B ih =>
      intro remG remB st
      cases remG with
      | zero => simp [collectLGoodOC, collectLGoodProb, collectLGoodProbRaw, collectOutToOption]
      | succ g =>
          cases remB with
          | zero => simp [collectLGoodOC, collectLGoodProb, collectLGoodProbRaw, collectOutToOption]
          | succ b =>
              dsimp only [collectLGoodOC, collectLGoodProb, collectLGoodProbRaw]
              by_cases hd : isDone st = true
              · simp [hd, collectOutToOption]
              · simp only [hd, Bool.false_eq_true, ↓reduceIte, simulateQ_bind, StateT.run_bind, map_bind]
                refine bind_congr fun z => ?_
                rcases z with ⟨r, c⟩
                cases r with
                | none =>
                    rw [hshift _ c, ih (g + 1) (b + 1) st]
                    simp [collectLGoodProb, Functor.map_map]
                | some a =>
                    dsimp only
                    split_ifs with hg
                    · rw [hshift _ c, ih g (b + 1) (advance st a)]
                      simp [collectLGoodProb, Functor.map_map]
                    · rw [hshift _ c, ih (g + 1) b st]
                      simp [collectLGoodProb, Functor.map_map]

lemma expectedCalls_collectLGoodProbRaw_le {α St : Type}
    (trialProb : ProbComp (Option α × Nat))
    (isDone : St → Bool) (isGood : St → α → Bool) (advance : St → α → St) :
    ∀ (budget remG remB : Nat) (st : St),
      Pr{let z ← trialProb}[z.1.isSome] *
        Rewinding.expectedCalls (collectLGoodProbRaw trialProb isDone isGood advance remG remB budget st) ≤
      ((if remG == 0 || remB == 0 then 0 else remG + remB - 1 : Nat) : ℝ≥0∞) *
        Rewinding.expectedCalls trialProb := by
  let : MeasurableSpace (Option α × Nat) := ⊤
  let : MeasurableSpace (CollectOut St × Nat) := ⊤
  let G := Pr{let z ← trialProb}[z.1.isSome]
  let Ec := Rewinding.expectedCalls trialProb
  have hG1 : G ≤ 1 := prEvent_le_one _
  have hadd : G + (1 - G) = 1 := add_tsub_cancel_of_le hG1
  intro budget
  induction budget with
  | zero =>
      intro remG remB st
      cases remG <;> cases remB <;> simp [collectLGoodProbRaw, Rewinding.expectedCalls_pure]
  | succ B ih =>
      intro remG remB st
      cases remG with
      | zero => simp [collectLGoodProbRaw, Rewinding.expectedCalls_pure]
      | succ g =>
          cases remB with
          | zero => simp [collectLGoodProbRaw, Rewinding.expectedCalls_pure]
          | succ b =>
              dsimp only [collectLGoodProbRaw]
              by_cases hd : isDone st = true
              · simp [hd, Rewinding.expectedCalls_pure]
              · simp only [hd, Bool.false_eq_true, ↓reduceIte, Nat.add_succ, Nat.succ_sub_succ_eq_sub, Nat.sub_zero]
                rw [Rewinding.expectedCalls_bind]
                have hcall_eq : (∫⁻ z : Option α × Nat,
                    Rewinding.expectedCalls (match z.1 with
                      | none => (fun t : CollectOut St × Nat => (t.1, z.2 + t.2)) <$>
                          collectLGoodProbRaw trialProb isDone isGood advance (g + 1) (b + 1) B st
                      | some a =>
                          if isGood st a then
                            (fun t : CollectOut St × Nat => (t.1, z.2 + t.2)) <$>
                              collectLGoodProbRaw trialProb isDone isGood advance g (b + 1) B (advance st a)
                          else
                            (fun t : CollectOut St × Nat => (t.1, z.2 + t.2)) <$>
                              collectLGoodProbRaw trialProb isDone isGood advance (g + 1) b B st)
                    ∂𝒟[trialProb]) =
                    Ec + ∫⁻ z : Option α × Nat,
                      (match z.1 with
                        | none => Rewinding.expectedCalls
                            (collectLGoodProbRaw trialProb isDone isGood advance (g + 1) (b + 1) B st)
                        | some a =>
                            if isGood st a then Rewinding.expectedCalls
                              (collectLGoodProbRaw trialProb isDone isGood advance g (b + 1) B (advance st a))
                            else Rewinding.expectedCalls
                              (collectLGoodProbRaw trialProb isDone isGood advance (g + 1) b B st))
                      ∂𝒟[trialProb] := by
                  have hmap_add : ∀ (c : Nat) (m : ProbComp (CollectOut St × Nat)),
                      Rewinding.expectedCalls ((fun t : CollectOut St × Nat => (t.1, c + t.2)) <$> m) =
                        (c : ℝ≥0∞) + Rewinding.expectedCalls m := by
                    intro c m
                    rw [Rewinding.expectedCalls_eq_lintegral_counter,
                      Rewinding.expectedCalls_eq_lintegral_counter,
                      Functor.map_map, lintegral_evalDist_map_of_discrete,
                      lintegral_evalDist_map_of_discrete]
                    simp only [Nat.cast_add]
                    rw [MeasureTheory.lintegral_add_left measurable_const,
                      MeasureTheory.lintegral_const, MeasureTheory.measure_univ, mul_one]
                  have hpt : ∀ z : Option α × Nat,
                      Rewinding.expectedCalls (match z.1 with
                        | none => (fun t : CollectOut St × Nat => (t.1, z.2 + t.2)) <$>
                            collectLGoodProbRaw trialProb isDone isGood advance (g + 1) (b + 1) B st
                        | some a =>
                            if isGood st a then
                              (fun t : CollectOut St × Nat => (t.1, z.2 + t.2)) <$>
                                collectLGoodProbRaw trialProb isDone isGood advance g (b + 1) B (advance st a)
                            else
                              (fun t : CollectOut St × Nat => (t.1, z.2 + t.2)) <$>
                                collectLGoodProbRaw trialProb isDone isGood advance (g + 1) b B st) =
                      (z.2 : ℝ≥0∞) +
                        (match z.1 with
                          | none => Rewinding.expectedCalls
                              (collectLGoodProbRaw trialProb isDone isGood advance (g + 1) (b + 1) B st)
                          | some a =>
                              if isGood st a then Rewinding.expectedCalls
                                (collectLGoodProbRaw trialProb isDone isGood advance g (b + 1) B (advance st a))
                              else Rewinding.expectedCalls
                                (collectLGoodProbRaw trialProb isDone isGood advance (g + 1) b B st)) := by
                    intro z
                    rcases z with ⟨r, c⟩
                    cases r with
                    | none => exact hmap_add c _
                    | some a => dsimp only; split_ifs <;> exact hmap_add c _
                  simp_rw [hpt]
                  rw [MeasureTheory.lintegral_add_left Measurable.of_discrete]
                  congr 1
                  dsimp only [Ec]
                  rw [Rewinding.expectedCalls_eq_lintegral_counter, lintegral_evalDist_map_of_discrete]
                rw [hcall_eq, mul_add, ← MeasureTheory.lintegral_const_mul _ Measurable.of_discrete]
                have hpt_le : ∀ z : Option α × Nat,
                    G * (match z.1 with
                          | none => Rewinding.expectedCalls
                              (collectLGoodProbRaw trialProb isDone isGood advance (g + 1) (b + 1) B st)
                          | some a =>
                              if isGood st a then Rewinding.expectedCalls
                                (collectLGoodProbRaw trialProb isDone isGood advance g (b + 1) B (advance st a))
                              else Rewinding.expectedCalls
                                (collectLGoodProbRaw trialProb isDone isGood advance (g + 1) b B st)) ≤
                    Set.indicator {w : Option α × Nat | !w.1.isSome}
                      (fun _ => ((g + b + 1 : Nat) : ℝ≥0∞) * Ec) z +
                    Set.indicator {w : Option α × Nat | w.1.isSome}
                      (fun _ => ((g + b : Nat) : ℝ≥0∞) * Ec) z := by
                  intro z
                  rcases z with ⟨r, c⟩
                  cases r with
                  | none =>
                      simp only [Option.isSome_none, Bool.not_false, Set.mem_ofPred_eq,
                        Set.indicator_of_mem, Bool.false_eq_true, not_false_eq_true,
                        Set.indicator_of_notMem, add_zero]
                      have h1 := ih (g + 1) (b + 1) st
                      simpa [G, Ec, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using h1
                  | some a =>
                      simp only [Option.isSome_some, Bool.not_true, Bool.false_eq_true,
                        Set.mem_ofPred_eq, not_false_eq_true, Set.indicator_of_notMem,
                        Set.indicator_of_mem, zero_add]
                      split_ifs with hg
                      · have h1 := ih g (b + 1) (advance st a)
                        refine h1.trans (mul_le_mul_of_nonneg_right ?_ zero_le)
                        exact_mod_cast (by cases g <;> simp :
                          (if (g == 0 || b + 1 == 0) then 0 else g + (b + 1) - 1) ≤ g + b)
                      · have h1 := ih (g + 1) b st
                        refine h1.trans (mul_le_mul_of_nonneg_right ?_ zero_le)
                        exact_mod_cast (by cases b with | zero => simp | succ _ => simp; omega :
                          (if (g + 1 == 0 || b == 0) then 0 else g + 1 + b - 1) ≤ g + b)
                refine (add_le_add le_rfl (MeasureTheory.lintegral_mono hpt_le)).trans ?_
                rw [MeasureTheory.lintegral_add_left Measurable.of_discrete,
                  MeasureTheory.lintegral_indicator_const MeasurableSet.of_discrete,
                  MeasureTheory.lintegral_indicator_const MeasurableSet.of_discrete,
                  ← prEvent_eq_evalDist_of_discrete, ← prEvent_eq_evalDist_of_discrete,
                  prEvent_not_eq_one_sub]
                have hrhs : ((if ((g + 0).succ == 0 || (b + 0).succ == 0) = true then 0 else (g + 0).succ + b : Nat) : ℝ≥0∞) =
                    ((g + b + 1 : Nat) : ℝ≥0∞) := by
                  have : (if ((g + 0).succ == 0 || (b + 0).succ == 0) = true then 0 else (g + 0).succ + b) =
                      g + b + 1 := by simp; omega
                  exact_mod_cast this
                rw [hrhs]
                change G * Ec + (((g + b + 1 : Nat) : ℝ≥0∞) * Ec * (1 - G) +
                    ((g + b : Nat) : ℝ≥0∞) * Ec * G) ≤ ((g + b + 1 : Nat) : ℝ≥0∞) * Ec
                have hcast : ((g + b + 1 : Nat) : ℝ≥0∞) = ((g + b : Nat) : ℝ≥0∞) + 1 := by
                  push_cast; ring
                have hcombine : G * Ec + (((g + b + 1 : Nat) : ℝ≥0∞) * Ec * (1 - G) +
                    ((g + b : Nat) : ℝ≥0∞) * Ec * G) =
                    ((g + b + 1 : Nat) : ℝ≥0∞) * Ec * (G + (1 - G)) := by
                  rw [hcast]; ring
                rw [hcombine, hadd, mul_one]

lemma expectedCalls_collectLGoodProb_eq_raw {α St : Type}
    (trialProb : ProbComp (Option α × Nat))
    (isDone : St → Bool) (isGood : St → α → Bool) (advance : St → α → St)
    (remG remB budget : Nat) (st : St) :
    Rewinding.expectedCalls (collectLGoodProb trialProb isDone isGood advance remG remB budget st) =
      Rewinding.expectedCalls (collectLGoodProbRaw trialProb isDone isGood advance remG remB budget st) := by
  dsimp only [collectLGoodProb]
  rw [Rewinding.expectedCalls_eq_lintegral_counter, Rewinding.expectedCalls_eq_lintegral_counter,
    Functor.map_map]

lemma collectLGoodProbRaw_fst_map_counter {α St : Type}
    (trialProb : ProbComp (Option α × Nat)) (f : Nat → Nat)
    (isDone : St → Bool) (isGood : St → α → Bool) (advance : St → α → St) :
    ∀ (budget remG remB : Nat) (st : St),
      Prod.fst <$> collectLGoodProbRaw ((fun z => (z.1, f z.2)) <$> trialProb) isDone isGood advance remG remB budget st =
      Prod.fst <$> collectLGoodProbRaw trialProb isDone isGood advance remG remB budget st := by
  intro budget
  induction budget with
  | zero =>
      intro remG remB st
      cases remG <;> cases remB <;> simp [collectLGoodProbRaw]
  | succ B ih =>
      intro remG remB st
      cases remG with
      | zero => simp [collectLGoodProbRaw]
      | succ g =>
          cases remB with
          | zero => simp [collectLGoodProbRaw]
          | succ b =>
              dsimp only [collectLGoodProbRaw]
              by_cases hd : isDone st = true
              · simp [hd]
              · simp only [hd, Bool.false_eq_true, ↓reduceIte, map_bind, bind_map_left]
                refine bind_congr fun z => ?_
                rcases z with ⟨r, c⟩
                cases r with
                | none =>
                    simp only [Functor.map_map]
                    exact ih (g + 1) (b + 1) st
                | some a =>
                    dsimp only
                    split_ifs with hg
                    · simp only [Functor.map_map]; exact ih g (b + 1) (advance st a)
                    · simp only [Functor.map_map]; exact ih (g + 1) b st

lemma collectLGoodProbRaw_unit_timeout_counter {α St : Type}
    (trialProb : ProbComp (Option α × Nat))
    (isDone : St → Bool) (isGood : St → α → Bool) (advance : St → α → St) :
    ∀ (budget remG remB : Nat) (st : St) (p : CollectOut St × Nat),
      p ∈ support (collectLGoodProbRaw ((fun z => (z.1, 1)) <$> trialProb) isDone isGood advance remG remB budget st) →
      p.1 = .timeout → p.2 = budget := by
  intro budget
  induction budget with
  | zero =>
      intro remG remB st p hp hto
      cases remG with
      | zero => cases remB <;> (simp [collectLGoodProbRaw] at hp; rcases hp with ⟨rfl, rfl⟩; cases hto)
      | succ g => cases remB with
        | zero => simp [collectLGoodProbRaw] at hp; rcases hp with ⟨rfl, rfl⟩; cases hto
        | succ b => simp [collectLGoodProbRaw] at hp; rcases hp with ⟨rfl, rfl⟩; rfl
  | succ B ih =>
      intro remG remB st p hp hto
      cases remG with
      | zero => simp [collectLGoodProbRaw] at hp; rcases hp with ⟨rfl, rfl⟩; cases hto
      | succ g =>
          cases remB with
          | zero => simp [collectLGoodProbRaw] at hp; rcases hp with ⟨rfl, rfl⟩; cases hto
          | succ b =>
              dsimp only [collectLGoodProbRaw] at hp
              by_cases hd : isDone st = true
              · simp [hd] at hp; rcases hp with ⟨rfl, rfl⟩; cases hto
              · simp only [hd, Bool.false_eq_true, ↓reduceIte, bind_map_left, mem_support_bind_iff] at hp
                obtain ⟨z, _, hz⟩ := hp
                cases hz1 : z.1 with
                | none =>
                    rw [hz1] at hz
                    simp only [support_map, Set.mem_image] at hz
                    obtain ⟨t, ht, rfl⟩ := hz
                    have hteq := ih (g + 1) (b + 1) st t ht hto
                    dsimp only; omega
                | some a =>
                    rw [hz1] at hz
                    dsimp only at hz
                    split_ifs at hz with hg
                    · simp only [support_map, Set.mem_image] at hz
                      obtain ⟨t, ht, rfl⟩ := hz
                      have hteq := ih g (b + 1) (advance st a) t ht hto
                      dsimp only; omega
                    · simp only [support_map, Set.mem_image] at hz
                      obtain ⟨t, ht, rfl⟩ := hz
                      have hteq := ih (g + 1) b st t ht hto
                      dsimp only; omega

lemma prEvent_collectLGoodProbRaw_timeout_le {α St : Type}
    (trialProb : ProbComp (Option α × Nat))
    (isDone : St → Bool) (isGood : St → α → Bool) (advance : St → α → St)
    (remG remB : Nat) {budget : Nat} (hB : 0 < budget) (st : St) :
    Pr{let z ← trialProb}[z.1.isSome] *
      Pr{let p ← collectLGoodProbRaw trialProb isDone isGood advance remG remB budget st}[p.1 = .timeout] ≤
    ((if remG == 0 || remB == 0 then 0 else remG + remB - 1 : Nat) : ℝ≥0∞) / (budget : ℝ≥0∞) := by
  let : MeasurableSpace (Option α × Nat) := ⊤
  let : MeasurableSpace (CollectOut St × Nat) := ⊤
  let : MeasurableSpace (CollectOut St) := ⊤
  let trialUnit : ProbComp (Option α × Nat) := (fun z => (z.1, 1)) <$> trialProb
  have hG_eq : Pr{let z ← trialUnit}[z.1.isSome] = Pr{let z ← trialProb}[z.1.isSome] := by
    dsimp only [trialUnit]; rw [prEvent_map]
  have hE_unit : Rewinding.expectedCalls trialUnit = 1 := by
    dsimp only [trialUnit]
    rw [Rewinding.expectedCalls_eq_lintegral_counter, Functor.map_map,
      lintegral_evalDist_map_of_discrete]
    simp only [Nat.cast_one]
    rw [MeasureTheory.lintegral_const, MeasureTheory.measure_univ, mul_one]
  have hfst : Pr{let p ← collectLGoodProbRaw trialProb isDone isGood advance remG remB budget st}[p.1 = .timeout] =
      Pr{let p ← collectLGoodProbRaw trialUnit isDone isGood advance remG remB budget st}[p.1 = .timeout] := by
    have h1 := congrArg (fun m => Pr{let x ← m}[x = .timeout])
      (collectLGoodProbRaw_fst_map_counter trialProb (fun _ => 1) isDone isGood advance budget remG remB st)
    simpa [trialUnit, prEvent_map] using h1.symm
  rw [hfst]
  have hmarkov : (budget : ℝ≥0∞) *
      Pr{let p ← collectLGoodProbRaw trialUnit isDone isGood advance remG remB budget st}[p.1 = .timeout] ≤
      Rewinding.expectedCalls (collectLGoodProbRaw trialUnit isDone isGood advance remG remB budget st) := by
    rw [prEvent_eq_evalDist_of_discrete, ← MeasureTheory.lintegral_indicator_const MeasurableSet.of_discrete,
      Rewinding.expectedCalls_eq_lintegral_counter, lintegral_evalDist_map_of_discrete]
    refine MeasureTheory.lintegral_mono_ae
      (evalDist.ae_of_forall_mem_support _ _ MeasurableSet.of_discrete fun p hp => ?_)
    by_cases hto : p.1 = .timeout
    · simp only [Set.mem_ofPred_eq, hto, Set.indicator_of_mem]
      rw [collectLGoodProbRaw_unit_timeout_counter trialProb isDone isGood advance budget remG remB st p hp hto]
    · simp [Set.indicator, hto]
  have hexp := expectedCalls_collectLGoodProbRaw_le trialUnit isDone isGood advance budget remG remB st
  rw [hG_eq, hE_unit, mul_one] at hexp
  have hBne0 : (budget : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr hB.ne'
  have hBtop : (budget : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top budget
  rw [ENNReal.le_div_iff_mul_le (Or.inl hBne0) (Or.inl hBtop), mul_assoc, mul_comm _ (budget : ℝ≥0∞)]
  exact (mul_le_mul_of_nonneg_left hmarkov zero_le).trans hexp

noncomputable def binTail : Nat → Nat → ℝ≥0∞ → ℝ≥0∞
  | 0, _, _ => 0
  | _ + 1, 0, _ => 1
  | g + 1, b + 1, p => (1 - p) * binTail g (b + 1) p + p * binTail (g + 1) b p

lemma binTail_le_one (p : ℝ≥0∞) (hp : p ≤ 1) : ∀ g b : Nat, binTail g b p ≤ 1 := by
  intro g
  induction g with
  | zero => intro b; simp [binTail]
  | succ g ihg =>
      intro b
      induction b with
      | zero => simp [binTail]
      | succ b ihb =>
          rw [binTail]
          calc (1 - p) * binTail g (b + 1) p + p * binTail (g + 1) b p
              ≤ (1 - p) * 1 + p * 1 := add_le_add (mul_le_mul_of_nonneg_left (ihg (b + 1)) zero_le)
                  (mul_le_mul_of_nonneg_left ihb zero_le)
            _ = 1 - p + p := by simp
            _ = 1 := tsub_add_cancel_of_le hp

lemma binTail_mono_good (p : ℝ≥0∞) (_hp : p ≤ 1) :
    ∀ g b : Nat, binTail g b p ≤ binTail (g + 1) b p := by
  intro g
  induction g with
  | zero => intro b; simp [binTail]
  | succ g ihg =>
      intro b
      induction b with
      | zero => simp [binTail]
      | succ b ihb =>
          rw [binTail, binTail]
          exact add_le_add (mul_le_mul_of_nonneg_left (ihg (b + 1)) zero_le)
            (mul_le_mul_of_nonneg_left ihb zero_le)

lemma binTail_mono_bad (p : ℝ≥0∞) (hp : p ≤ 1) :
    ∀ g b : Nat, binTail g (b + 1) p ≤ binTail g b p := by
  intro g
  induction g with
  | zero => intro b; simp [binTail]
  | succ g ihg =>
      intro b
      induction b with
      | zero =>
          exact (binTail_le_one p hp (g + 1) 1).trans_eq (by simp [binTail])
      | succ b ihb =>
          conv_lhs => rw [binTail]
          conv_rhs => rw [binTail]
          exact add_le_add (mul_le_mul_of_nonneg_left (ihg (b + 1)) zero_le)
            (mul_le_mul_of_nonneg_left ihb zero_le)

lemma binTail_le_choose_mul_pow (p : ℝ≥0∞) :
    ∀ g b : Nat, 1 ≤ g → binTail g b p ≤ (Nat.choose (g + b - 1) b : ℝ≥0∞) * p ^ b := by
  intro g
  induction g with
  | zero => intro _ h; omega
  | succ g ihg =>
      intro b _
      induction b with
      | zero => simp [binTail]
      | succ b ihb =>
          rw [binTail]
          cases g with
          | zero =>
              simp only [binTail, mul_zero, zero_add]
              have h1 := ihb
              have hch1 : 0 + 1 + b - 1 = b := by omega
              have hch2 : 0 + 1 + (b + 1) - 1 = b + 1 := by omega
              rw [hch1, Nat.choose_self, Nat.cast_one, one_mul] at h1
              rw [hch2, Nat.choose_self, Nat.cast_one, one_mul, pow_succ']
              exact mul_le_mul_of_nonneg_left h1 zero_le
          | succ g' =>
              have h1 := ihg (b + 1) (by omega)
              have h2 := ihb
              have hsub1 : g' + 1 + (b + 1) - 1 = g' + b + 1 := by omega
              have hsub2 : g' + 1 + 1 + b - 1 = g' + b + 1 := by omega
              have hsub3 : g' + 1 + 1 + (b + 1) - 1 = g' + b + 1 + 1 := by omega
              rw [hsub1] at h1
              rw [hsub2] at h2
              rw [hsub3]
              calc (1 - p) * binTail (g' + 1) (b + 1) p + p * binTail (g' + 1 + 1) b p
                  ≤ 1 * ((Nat.choose (g' + b + 1) (b + 1) : ℝ≥0∞) * p ^ (b + 1)) +
                    p * ((Nat.choose (g' + b + 1) b : ℝ≥0∞) * p ^ b) :=
                    add_le_add (mul_le_mul' tsub_le_self h1) (mul_le_mul_of_nonneg_left h2 zero_le)
                _ = ((Nat.choose (g' + b + 1) (b + 1) : ℝ≥0∞) +
                     (Nat.choose (g' + b + 1) b : ℝ≥0∞)) * p ^ (b + 1) := by
                    rw [one_mul, pow_succ']; ring
                _ = (Nat.choose (g' + b + 1 + 1) (b + 1) : ℝ≥0∞) * p ^ (b + 1) := by
                    conv_rhs => rw [Nat.choose_succ_succ, Nat.add_comm, Nat.cast_add]

lemma prEvent_collectLGoodProbRaw_badStop_le {α St : Type}
    (trialProb : ProbComp (Option α × Nat))
    (isDone : St → Bool) (isGood : St → α → Bool) (advance : St → α → St)
    {badBound p : ℝ≥0∞} (hp1 : p ≤ 1)
    (hbad : ∀ st : St, Pr{let z ← trialProb}[∃ a, z.1 = some a ∧ isGood st a = false] ≤ badBound)
    (hGp : badBound ≤ Pr{let z ← trialProb}[z.1.isSome] * p) :
    ∀ (budget remG remB : Nat) (st : St),
      Pr{let r ← collectLGoodProbRaw trialProb isDone isGood advance remG remB budget st}[r.1 = .badStop] ≤
        binTail remG remB p := by
  let : MeasurableSpace (Option α × Nat) := ⊤
  let : MeasurableSpace (CollectOut St × Nat) := ⊤
  let G := Pr{let z ← trialProb}[z.1.isSome]
  have hG1 : G ≤ 1 := prEvent_le_one _
  have hGadd : (1 - G) + G = 1 := tsub_add_cancel_of_le hG1
  intro budget
  induction budget with
  | zero =>
      intro remG remB st
      cases remG with
      | zero => simp [collectLGoodProbRaw, binTail, prEvent]
      | succ g =>
          cases remB with
          | zero => simp [collectLGoodProbRaw, binTail, prEvent]
          | succ b => simp [collectLGoodProbRaw, prEvent]
  | succ B ih =>
      intro remG remB st
      cases remG with
      | zero => simp [collectLGoodProbRaw, binTail, prEvent]
      | succ g =>
          cases remB with
          | zero => simp [collectLGoodProbRaw, binTail, prEvent]
          | succ b =>
              dsimp only [collectLGoodProbRaw]
              by_cases hd : isDone st = true
              · simp [hd, prEvent]
              · simp only [hd, Bool.false_eq_true, ↓reduceIte]
                rw [prEvent_bind_eq_lintegral_of_discrete]
                let tg := binTail g (b + 1) p
                let tb := binTail (g + 1) b p
                let tcur := binTail (g + 1) (b + 1) p
                have hle_tb : tg ≤ tb := (binTail_mono_good p hp1 g (b + 1)).trans (binTail_mono_bad p hp1 (g + 1) b)
                have hpt : ∀ z : Option α × Nat,
                    Pr{let r ← (match z.1 with
                        | none => (fun t : CollectOut St × Nat => (t.1, z.2 + t.2)) <$>
                            collectLGoodProbRaw trialProb isDone isGood advance (g + 1) (b + 1) B st
                        | some a =>
                            if isGood st a then
                              (fun t : CollectOut St × Nat => (t.1, z.2 + t.2)) <$>
                                collectLGoodProbRaw trialProb isDone isGood advance g (b + 1) B (advance st a)
                            else
                              (fun t : CollectOut St × Nat => (t.1, z.2 + t.2)) <$>
                                collectLGoodProbRaw trialProb isDone isGood advance (g + 1) b B st)}[r.1 = CollectOut.badStop] ≤
                    Set.indicator {w : Option α × Nat | !w.1.isSome} (fun _ => tcur) z +
                    Set.indicator {w : Option α × Nat | ∃ a, w.1 = some a ∧ isGood st a = true} (fun _ => tg) z +
                    Set.indicator {w : Option α × Nat | ∃ a, w.1 = some a ∧ isGood st a = false} (fun _ => tb) z := by
                  intro z
                  rcases z with ⟨r, c⟩
                  cases r with
                  | none =>
                      simp only [Option.isSome_none, Bool.not_false, Set.mem_ofPred_eq,
                        Set.indicator_of_mem, reduceCtorEq, false_and, exists_false,
                        not_false_eq_true, Set.indicator_of_notMem, add_zero, prEvent_map]
                      exact ih (g + 1) (b + 1) st
                  | some a =>
                      by_cases hg : isGood st a = true
                      · simp only [hg, ↓reduceIte, prEvent_map, Option.isSome_some, Bool.not_true,
                          Bool.false_eq_true, Bool.true_eq_false, Set.mem_ofPred_eq, not_false_eq_true,
                          Set.indicator_of_notMem, Option.some.injEq, exists_eq_left',
                          Set.indicator_of_mem, zero_add, add_zero]
                        exact ih g (b + 1) (advance st a)
                      · simp only [hg, ↓reduceIte, prEvent_map, Option.isSome_some, Bool.not_true,
                          Bool.false_eq_true, Set.mem_ofPred_eq, not_false_eq_true, Set.indicator_of_notMem,
                          Option.some.injEq, exists_eq_left', Set.indicator_of_mem,
                          zero_add, add_zero]
                        exact ih (g + 1) b st
                refine (MeasureTheory.lintegral_mono hpt).trans ?_
                rw [MeasureTheory.lintegral_add_left Measurable.of_discrete,
                  MeasureTheory.lintegral_add_left Measurable.of_discrete,
                  MeasureTheory.lintegral_indicator_const MeasurableSet.of_discrete,
                  MeasureTheory.lintegral_indicator_const MeasurableSet.of_discrete,
                  MeasureTheory.lintegral_indicator_const MeasurableSet.of_discrete,
                  ← prEvent_eq_evalDist_of_discrete, ← prEvent_eq_evalDist_of_discrete,
                  ← prEvent_eq_evalDist_of_discrete, prEvent_not_eq_one_sub]
                let pg := Pr{let z ← trialProb}[∃ a, z.1 = some a ∧ isGood st a = true]
                let pb := Pr{let z ← trialProb}[∃ a, z.1 = some a ∧ isGood st a = false]
                have hsplit : pg + pb = G := by
                  dsimp only [pg, pb, G]
                  rw [prEvent_eq_evalDist_of_discrete, prEvent_eq_evalDist_of_discrete,
                    prEvent_eq_evalDist_of_discrete, ← MeasureTheory.measure_union]
                  · congr 1; ext z
                    rcases z with ⟨r, c⟩
                    cases r with
                    | none => simp
                    | some a => cases isGood st a <;> simp
                  · rw [Set.disjoint_left]; intro z h1 h2
                    rcases h1 with ⟨a1, h11, h12⟩; rcases h2 with ⟨a2, h21, h22⟩
                    rw [h11] at h21; cases Option.some.inj h21; simp [h12] at h22
                  · exact MeasurableSet.of_discrete
                have hpb_le : pb ≤ G * p := (hbad st).trans hGp
                have hpair : tg * pg + tb * pb ≤ G * tcur := by
                  have htb_split : tb = tg + (tb - tg) := (add_tsub_cancel_of_le hle_tb).symm
                  have hcur_eq : G * tcur = tg * G + (tb - tg) * (G * p) := by
                    have h1 : tcur = tg + (tb - tg) * p := by
                      dsimp only [tcur]
                      rw [binTail]
                      change (1 - p) * tg + p * tb = tg + (tb - tg) * p
                      conv_lhs => rw [htb_split, mul_add]
                      have h1p : (1 - p) * tg + p * tg = tg := by
                        rw [← add_mul, tsub_add_cancel_of_le hp1, one_mul]
                      calc (1 - p) * tg + (p * tg + p * (tb - tg))
                          = ((1 - p) * tg + p * tg) + p * (tb - tg) := by ring
                        _ = tg + (tb - tg) * p := by rw [h1p, mul_comm p]
                    rw [h1, mul_add]; ring
                  rw [hcur_eq]
                  calc tg * pg + tb * pb
                      = tg * pg + (tg + (tb - tg)) * pb := by rw [← htb_split]
                    _ = tg * (pg + pb) + (tb - tg) * pb := by ring
                    _ = tg * G + (tb - tg) * pb := by rw [hsplit]
                    _ ≤ tg * G + (tb - tg) * (G * p) :=
                        add_le_add le_rfl (mul_le_mul_of_nonneg_left hpb_le zero_le)
                calc tcur * (1 - G) + tg * pg + tb * pb
                    = tcur * (1 - G) + (tg * pg + tb * pb) := by ring
                  _ ≤ tcur * (1 - G) + G * tcur := add_le_add le_rfl hpair
                  _ = ((1 - G) + G) * tcur := by ring
                  _ = tcur := by rw [hGadd, one_mul]

lemma collectLGoodProb_weighted_bounds {α β St : Type}
    (μ : ProbComp (Option β)) (trialProb : ProbComp (Option α × Nat))
    (isDone : β → St → Bool) (isGood : β → St → α → Bool) (advance : β → St → α → St)
    (initSt : β → St) (remG remB : Nat) (hG_pos : 1 ≤ remG) (hB_pos : 1 ≤ remB)
    {budget : Nat} (hBud : 0 < budget)
    (pAcc badBound αFail : ℝ≥0∞) (hα0 : αFail ≠ 0) (hαt : αFail ≠ ⊤)
    (hchoose : (Nat.choose (remG + remB - 1) remB : ℝ≥0∞) ≤ αFail ^ remB)
    (hdom : Pr{let x ← μ}[x.isSome] ≤ pAcc * Pr{let z ← trialProb}[z.1.isSome])
    (hbad : ∀ (b : β) (st : St),
      Pr{let z ← trialProb}[∃ a, z.1 = some a ∧ isGood b st a = false] ≤ badBound) :
    let : MeasurableSpace (Option β) := ⊤
    (∫⁻ x : Option β,
        (match x with
          | none => 0
          | some b => Rewinding.expectedCalls
              (collectLGoodProb trialProb (isDone b) (isGood b) (advance b) remG remB budget (initSt b)))
        ∂𝒟[μ]) ≤
      pAcc * ((remG + remB - 1 : Nat) : ℝ≥0∞) * Rewinding.expectedCalls trialProb ∧
    (∫⁻ x : Option β,
        (match x with
          | none => 0
          | some b => Pr{let r ← (collectLGoodProb trialProb (isDone b) (isGood b) (advance b)
              remG remB budget (initSt b))}[r.1.isNone])
        ∂𝒟[μ]) ≤
      pAcc * (αFail * badBound + ((remG + remB - 1 : Nat) : ℝ≥0∞) / (budget : ℝ≥0∞)) := by
  let : MeasurableSpace (Option β) := ⊤
  let : MeasurableSpace (CollectOut St × Nat) := ⊤
  let G := Pr{let z ← trialProb}[z.1.isSome]
  have hdom' : Pr{let x ← μ}[x.isSome] ≤ pAcc * G := hdom
  have hnz : (remG == 0 || remB == 0) = false := by
    simp only [Bool.or_eq_false_iff, beq_eq_false_iff_ne]; omega
  have hgen : ∀ (F : β → ℝ≥0∞) (M : ℝ≥0∞),
      (∀ b : β, G * F b ≤ M) →
      (∫⁻ x : Option β, (match x with | none => 0 | some b => F b) ∂𝒟[μ]) ≤ pAcc * M := by
    intro F M hFM
    by_cases hG0 : G = 0
    · rw [hG0, mul_zero, nonpos_iff_eq_zero] at hdom'
      have hzero : (∫⁻ x : Option β, (match x with | none => 0 | some b => F b) ∂𝒟[μ]) = 0 := by
        rw [MeasureTheory.lintegral_eq_zero_iff Measurable.of_discrete]
        have hmu0 : 𝒟[μ] {x : Option β | ¬(x = none)} = 0 := by
          have hset : {x : Option β | ¬(x = none)} = {x : Option β | x.isSome = true} := by
            ext x; cases x <;> simp [Option.isSome]
          rw [hset, ← prEvent_eq_evalDist_of_discrete]; exact hdom'
        filter_upwards [MeasureTheory.ae_iff.mpr hmu0] with x hx
        change (match x with | none => 0 | some b => F b) = 0; rw [hx]
      rw [hzero]; exact zero_le
    · have hGtop : G ≠ ⊤ := (lt_of_le_of_lt (prEvent_le_one _) ENNReal.one_lt_top).ne
      have hpt : ∀ x : Option β,
          (match x with | none => 0 | some b => F b) ≤
            Set.indicator {y : Option β | y.isSome = true} (fun _ => M / G) x := by
        intro x; cases x with
        | none => simp [Set.indicator]
        | some b =>
            simp only [Option.isSome_some, Set.mem_ofPred_eq, Set.indicator_of_mem]
            rw [ENNReal.le_div_iff_mul_le (Or.inl hG0) (Or.inl hGtop), mul_comm]; exact hFM b
      calc (∫⁻ x : Option β, (match x with | none => 0 | some b => F b) ∂𝒟[μ])
          ≤ ∫⁻ x : Option β, Set.indicator {y : Option β | y.isSome = true} (fun _ => M / G) x ∂𝒟[μ] :=
            MeasureTheory.lintegral_mono hpt
        _ = (M / G) * Pr{let x ← μ}[x.isSome] := by
            rw [MeasureTheory.lintegral_indicator_const MeasurableSet.of_discrete, ← prEvent_eq_evalDist_of_discrete]
        _ ≤ (M / G) * (pAcc * G) := mul_le_mul_of_nonneg_left hdom' zero_le
        _ = pAcc * ((M / G) * G) := by ring
        _ = pAcc * M := by rw [ENNReal.div_mul_cancel hG0 hGtop]
  constructor
  · rw [mul_assoc]
    refine hgen _ _ fun b => ?_
    rw [expectedCalls_collectLGoodProb_eq_raw]
    simpa [hnz] using expectedCalls_collectLGoodProbRaw_le trialProb (isDone b) (isGood b) (advance b)
      budget remG remB (initSt b)
  · refine hgen _ _ fun b => ?_
    let rawB := collectLGoodProbRaw trialProb (isDone b) (isGood b) (advance b) remG remB budget (initSt b)
    let outB := collectLGoodProb trialProb (isDone b) (isGood b) (advance b) remG remB budget (initSt b)
    have hnone_le : Pr{let r ← outB}[r.1.isNone] ≤
        Pr{let r ← rawB}[r.1 = CollectOut.badStop] +
        Pr{let r ← rawB}[r.1 = CollectOut.timeout] := by
      dsimp only [outB, rawB, collectLGoodProb]
      rw [prEvent_map, prEvent_eq_evalDist_of_discrete, prEvent_eq_evalDist_of_discrete,
        prEvent_eq_evalDist_of_discrete, ← MeasureTheory.lintegral_indicator_one MeasurableSet.of_discrete,
        ← MeasureTheory.lintegral_indicator_one MeasurableSet.of_discrete,
        ← MeasureTheory.lintegral_indicator_one MeasurableSet.of_discrete,
        ← MeasureTheory.lintegral_add_left Measurable.of_discrete]
      refine MeasureTheory.lintegral_mono fun p => ?_
      rcases p with ⟨o, c⟩
      cases o <;> simp [collectOutToOption, Set.indicator]
    have hto : G * Pr{let r ← rawB}[r.1 = CollectOut.timeout] ≤
        ((remG + remB - 1 : Nat) : ℝ≥0∞) / (budget : ℝ≥0∞) := by
      have h := prEvent_collectLGoodProbRaw_timeout_le trialProb (isDone b) (isGood b) (advance b)
        remG remB hBud (initSt b)
      simp only [hnz, Bool.false_eq_true, ↓reduceIte] at h
      exact h
    have hbad_le : G * Pr{let r ← rawB}[r.1 = CollectOut.badStop] ≤ αFail * badBound := by
      by_cases hsmall : G ≤ αFail * badBound
      · calc G * Pr{let r ← rawB}[r.1 = CollectOut.badStop]
            ≤ G * 1 := mul_le_mul_of_nonneg_left (prEvent_le_one _) zero_le
          _ = G := mul_one G
          _ ≤ αFail * badBound := hsmall
      · push Not at hsmall
        have hGpos : G ≠ 0 := by intro h0; rw [h0] at hsmall; exact not_lt_zero hsmall
        have hGtop : G ≠ ⊤ := (lt_of_le_of_lt (prEvent_le_one _) ENNReal.one_lt_top).ne
        have hα1 : (1 : ℝ≥0∞) ≤ αFail := by
          have hch1 : (1 : ℝ≥0∞) ≤ (Nat.choose (remG + remB - 1) remB : ℝ≥0∞) := by
            have : 1 ≤ Nat.choose (remG + remB - 1) remB := Nat.choose_pos (by omega)
            exact_mod_cast this
          have hpow1 : (1 : ℝ≥0∞) ≤ αFail ^ remB := hch1.trans hchoose
          by_contra hlt; push Not at hlt
          have hpow_lt : αFail ^ remB < 1 := by
            cases remB with
            | zero => omega
            | succ n =>
                rw [pow_succ]
                exact (mul_le_mul_of_nonneg_right (pow_le_one' hlt.le n) zero_le).trans_lt (by simpa using hlt)
          exact not_lt_of_ge hpow1 hpow_lt
        let p := badBound / G
        have hp_le_inv : p ≤ αFail⁻¹ := by
          dsimp only [p]
          rw [ENNReal.div_le_iff hGpos hGtop]
          calc badBound = αFail⁻¹ * (αFail * badBound) := by
                rw [← mul_assoc, ENNReal.inv_mul_cancel hα0 hαt, one_mul]
            _ ≤ αFail⁻¹ * G := mul_le_mul_of_nonneg_left hsmall.le zero_le
        have hp1 : p ≤ 1 := hp_le_inv.trans (ENNReal.inv_le_one.mpr hα1)
        have hGp : badBound ≤ G * p := by
          dsimp only [p]; rw [mul_comm, ENNReal.div_mul_cancel hGpos hGtop]
        have h1 := prEvent_collectLGoodProbRaw_badStop_le trialProb (isDone b) (isGood b) (advance b)
          hp1 (hbad b) hGp budget remG remB (initSt b)
        have h2 := h1.trans (binTail_le_choose_mul_pow p remG remB hG_pos)
        calc G * Pr{let r ← rawB}[r.1 = CollectOut.badStop]
            ≤ G * ((Nat.choose (remG + remB - 1) remB : ℝ≥0∞) * p ^ remB) :=
              mul_le_mul_of_nonneg_left h2 zero_le
          _ ≤ G * (αFail ^ remB * p ^ remB) :=
              mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hchoose zero_le) zero_le
          _ = G * ((αFail * p) ^ remB) := by rw [mul_pow]
          _ = G * ((αFail * p) ^ (remB - 1) * (αFail * p)) := by
              have hrb : remB = (remB - 1) + 1 := by omega
              conv_lhs => rw [hrb, pow_succ]
          _ ≤ G * (1 * (αFail * p)) := by
              have hap1 : αFail * p ≤ 1 := by
                calc αFail * p ≤ αFail * αFail⁻¹ := mul_le_mul_of_nonneg_left hp_le_inv zero_le
                  _ = 1 := ENNReal.mul_inv_cancel hα0 hαt
              exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (pow_le_one' hap1 _) zero_le) zero_le
          _ = αFail * (p * G) := by ring
          _ = αFail * badBound := by dsimp only [p]; rw [ENNReal.div_mul_cancel hGpos hGtop]
    calc G * Pr{let r ← outB}[r.1.isNone]
        ≤ G * (Pr{let r ← rawB}[r.1 = CollectOut.badStop] + Pr{let r ← rawB}[r.1 = CollectOut.timeout]) :=
          mul_le_mul_of_nonneg_left hnone_le zero_le
      _ = G * Pr{let r ← rawB}[r.1 = CollectOut.badStop] + G * Pr{let r ← rawB}[r.1 = CollectOut.timeout] := mul_add _ _ _
      _ ≤ αFail * badBound + ((remG + remB - 1 : Nat) : ℝ≥0∞) / (budget : ℝ≥0∞) := add_le_add hbad_le hto

/-! #### Arbitrary-Pivot `RowBasis` Linear Algebra -/

structure RowBasis (F : Type) [Field F] (m d : Nat) where
  pivots : Fin d → Fin m
  pivots_inj : Function.Injective pivots
  rows : Fin d → (Fin m → F)
  echelon : Fin d → (Fin m → F)
  coeffs : Fin d → (Fin d → F)
  pivot_eq : ∀ (i j : Fin d), echelon i (pivots j) = if i = j then 1 else 0
  lin_comb : ∀ (i : Fin d) (col : Fin m), echelon i col = ∑ t : Fin d, coeffs i t * rows t col
  row_in_echelon : ∀ (t : Fin d) (col : Fin m),
    rows t col = ∑ i : Fin d, rows t (pivots i) * echelon i col

def RowBasis.empty {F : Type} [Field F] (m : Nat) : RowBasis F m 0 where
  pivots := fun i => Fin.elim0 i
  pivots_inj := fun i => Fin.elim0 i
  rows := fun i => Fin.elim0 i
  echelon := fun i => Fin.elim0 i
  coeffs := fun i => Fin.elim0 i
  pivot_eq := fun i => Fin.elim0 i
  lin_comb := fun i => Fin.elim0 i
  row_in_echelon := fun i => Fin.elim0 i

def RowBasis.residual {F : Type} [Field F] {m d : Nat}
    (eb : RowBasis F m d) (v : Fin m → F) (col : Fin m) : F :=
  v col - ∑ i : Fin d, v (eb.pivots i) * eb.echelon i col

lemma RowBasis.residual_at_pivot {F : Type} [Field F] {m d : Nat}
    (eb : RowBasis F m d) (v : Fin m → F) (j : Fin d) :
    eb.residual v (eb.pivots j) = 0 := by
  dsimp only [RowBasis.residual]
  have hsum : ∑ i : Fin d, v (eb.pivots i) * eb.echelon i (eb.pivots j) = v (eb.pivots j) := by
    rw [Finset.sum_eq_single j]
    · rw [eb.pivot_eq j j, ite_eq_left rfl, mul_one]
    · intro i _ hij; rw [eb.pivot_eq i j, ite_eq_right hij, mul_zero]
    · intro h; exact absurd (Finset.mem_univ j) h
  rw [hsum, sub_self]

def RowBasis.inSpan? {F : Type} [Field F] [DecidableEq F] {m d : Nat}
    (eb : RowBasis F m d) (v : Fin m → F) : Option (Fin d → F) :=
  if (List.finRange m).all (fun col => decide (eb.residual v col = 0)) then
    some (fun t => ∑ i : Fin d, v (eb.pivots i) * eb.coeffs i t)
  else none

lemma RowBasis.inSpan?_some {F : Type} [Field F] [DecidableEq F] {m d : Nat}
    (eb : RowBasis F m d) (v : Fin m → F) {γ : Fin d → F} (h : eb.inSpan? v = some γ) :
    (γ = fun t => ∑ i : Fin d, v (eb.pivots i) * eb.coeffs i t) ∧
    (∀ col : Fin m, v col = ∑ t : Fin d, γ t * eb.rows t col) := by
  dsimp only [RowBasis.inSpan?] at h
  split_ifs at h with hall
  cases h
  refine ⟨rfl, fun col => ?_⟩
  have h0 : eb.residual v col = 0 := by
    have := List.all_eq_true.mp hall col (List.mem_finRange col)
    exact of_decide_eq_true this
  have hv : v col = ∑ i : Fin d, v (eb.pivots i) * eb.echelon i col := sub_eq_zero.mp h0
  rw [hv]
  simp_rw [eb.lin_comb, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun t _ => Finset.sum_congr rfl fun i _ => by ring

lemma RowBasis.inSpan?_isSome_of_full {F : Type} [Field F] [DecidableEq F] {m : Nat}
    (eb : RowBasis F m m) (v : Fin m → F) : (eb.inSpan? v).isSome = true := by
  dsimp only [RowBasis.inSpan?]
  have hsurj : Function.Surjective eb.pivots := Finite.injective_iff_surjective.mp eb.pivots_inj
  have hall : (List.finRange m).all (fun col => decide (eb.residual v col = 0)) = true := by
    rw [List.all_eq_true]
    intro col _
    obtain ⟨j, rfl⟩ := hsurj col
    simp [eb.residual_at_pivot v j]
  simp [hall]

def RowBasis.normalAtNonPivot {F : Type} [Field F] {m d : Nat}
    (eb : RowBasis F m d) (cStar : Fin m) : Fin m → F := fun col =>
  if col = cStar then 1
  else match (List.finRange d).find? (fun i => decide (eb.pivots i = col)) with
    | some i => -(eb.echelon i cStar)
    | none => 0

lemma RowBasis.normalAtNonPivot_dot_echelon {F : Type} [Field F] {m d : Nat}
    (eb : RowBasis F m d) (cStar : Fin m) (hc : ∀ i : Fin d, eb.pivots i ≠ cStar) (i : Fin d) :
    ∑ col : Fin m, eb.normalAtNonPivot cStar col * eb.echelon i col = 0 := by
  have hterm : ∀ col : Fin m,
      eb.normalAtNonPivot cStar col * eb.echelon i col =
        (if col = cStar then eb.echelon i cStar else 0) +
        (if col = eb.pivots i then -(eb.echelon i cStar) else 0) := by
    intro col
    dsimp only [RowBasis.normalAtNonPivot]
    by_cases hcs : col = cStar
    · subst hcs
      have hne : col ≠ eb.pivots i := (hc i).symm
      rw [ite_eq_left rfl, ite_eq_left rfl, ite_eq_right hne, one_mul, add_zero]
    · rw [ite_eq_right hcs, ite_eq_right hcs, zero_add]
      cases hfind : (List.finRange d).find? (fun j => decide (eb.pivots j = col)) with
      | none =>
          have hne : col ≠ eb.pivots i := fun heq => by
            have := List.find?_eq_none.mp hfind i (List.mem_finRange i)
            simp [heq] at this
          rw [ite_eq_right hne, zero_mul]
      | some j =>
          have hfind' := List.find?_some hfind
          have hpj : eb.pivots j = col := of_decide_eq_true hfind'
          rw [← hpj, eb.pivot_eq i j]
          by_cases hij : i = j
          · subst hij; simp
          · have hne : eb.pivots j ≠ eb.pivots i := fun h => hij (eb.pivots_inj h).symm
            rw [ite_eq_right hij, mul_zero, ite_eq_right hne]
  simp_rw [hterm]
  rw [Finset.sum_add_distrib]
  simp

lemma RowBasis.normalAtNonPivot_dot_row {F : Type} [Field F] {m d : Nat}
    (eb : RowBasis F m d) (cStar : Fin m) (hc : ∀ i : Fin d, eb.pivots i ≠ cStar) (t : Fin d) :
    ∑ col : Fin m, eb.normalAtNonPivot cStar col * eb.rows t col = 0 := by
  have hrew : ∀ col : Fin m, eb.normalAtNonPivot cStar col * eb.rows t col =
      ∑ i : Fin d, eb.rows t (eb.pivots i) * (eb.normalAtNonPivot cStar col * eb.echelon i col) := by
    intro col; rw [eb.row_in_echelon t col, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => by ring
  simp_rw [hrew]
  rw [Finset.sum_comm]
  exact Finset.sum_eq_zero fun i _ => by rw [← Finset.mul_sum, eb.normalAtNonPivot_dot_echelon cStar hc i, mul_zero]

lemma RowBasis.normalAtNonPivot_dot_vec {F : Type} [Field F] {m d : Nat}
    (eb : RowBasis F m d) (cStar : Fin m) (hc : ∀ i : Fin d, eb.pivots i ≠ cStar) (v : Fin m → F) :
    ∑ col : Fin m, eb.normalAtNonPivot cStar col * v col = eb.residual v cStar := by
  have hv : ∀ col : Fin m, v col = eb.residual v col + ∑ i : Fin d, v (eb.pivots i) * eb.echelon i col :=
    fun col => by dsimp only [RowBasis.residual]; ring
  have hsplit : ∑ col : Fin m, eb.normalAtNonPivot cStar col * v col =
      (∑ col : Fin m, eb.normalAtNonPivot cStar col * eb.residual v col) +
      (∑ col : Fin m, eb.normalAtNonPivot cStar col * ∑ i : Fin d, v (eb.pivots i) * eb.echelon i col) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun col _ => by rw [← mul_add, ← hv col]
  rw [hsplit]
  have h2 : ∑ col : Fin m, eb.normalAtNonPivot cStar col * ∑ i : Fin d, v (eb.pivots i) * eb.echelon i col = 0 := by
    have hrew : ∀ col : Fin m, eb.normalAtNonPivot cStar col * ∑ i : Fin d, v (eb.pivots i) * eb.echelon i col =
        ∑ i : Fin d, v (eb.pivots i) * (eb.normalAtNonPivot cStar col * eb.echelon i col) := by
      intro col; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => by ring
    simp_rw [hrew]
    rw [Finset.sum_comm]
    exact Finset.sum_eq_zero fun i _ => by rw [← Finset.mul_sum, eb.normalAtNonPivot_dot_echelon cStar hc i, mul_zero]
  rw [h2, add_zero, Finset.sum_eq_single cStar]
  · simp [RowBasis.normalAtNonPivot]
  · intro col _ hne
    dsimp only [RowBasis.normalAtNonPivot]
    rw [ite_eq_right hne]
    cases hfind : (List.finRange d).find? (fun j => decide (eb.pivots j = col)) with
    | none => simp
    | some j =>
        have hfind' := List.find?_some hfind
        have hpj : eb.pivots j = col := of_decide_eq_true hfind'
        rw [← hpj, eb.residual_at_pivot v j, mul_zero]
  · intro h; exact absurd (Finset.mem_univ cStar) h

def RowBasis.pickPivot? {F : Type} [Field F] [DecidableEq F] {m d : Nat}
    (eb : RowBasis F m d) (v : Fin m → F) : Option (Fin m) :=
  (List.finRange m).find? (fun col => decide (eb.residual v col ≠ 0))

lemma RowBasis.pickPivot?_of_inSpan_none {F : Type} [Field F] [DecidableEq F] {m d : Nat}
    (eb : RowBasis F m d) (v : Fin m → F) (hnone : eb.inSpan? v = none) :
    ∃ cStar, eb.pickPivot? v = some cStar ∧ eb.residual v cStar ≠ 0 ∧ ∀ i : Fin d, eb.pivots i ≠ cStar := by
  dsimp only [RowBasis.inSpan?] at hnone
  split_ifs at hnone with hall
  have hex : ∃ col ∈ List.finRange m, eb.residual v col ≠ 0 := by
    by_contra h
    push Not at h
    exact hall (List.all_eq_true.mpr fun col hcol => decide_eq_true (h col hcol))
  cases hfind : eb.pickPivot? v with
  | none =>
      obtain ⟨col, hcol, hne⟩ := hex
      have hf := List.find?_eq_none.mp hfind col hcol
      simp [hne] at hf
  | some cStar =>
      have hfind' := List.find?_some hfind
      have hne : eb.residual v cStar ≠ 0 := of_decide_eq_true hfind'
      refine ⟨cStar, rfl, hne, fun i heq => hne (by rw [← heq]; exact eb.residual_at_pivot v i)⟩

def RowBasis.normalOfNotInSpan {F : Type} [Field F] [DecidableEq F] {m d : Nat}
    (eb : RowBasis F m d) (target : Fin m → F) : Fin m → F :=
  match eb.pickPivot? target with
  | some cStar => fun col => (eb.residual target cStar)⁻¹ * eb.normalAtNonPivot cStar col
  | none => fun _ => 0

lemma RowBasis.normalOfNotInSpan_spec {F : Type} [Field F] [DecidableEq F] {m d : Nat}
    (eb : RowBasis F m d) (target : Fin m → F) (hnone : eb.inSpan? target = none) :
    (∀ t : Fin d, ∑ col : Fin m, eb.normalOfNotInSpan target col * eb.rows t col = 0) ∧
    (∑ col : Fin m, eb.normalOfNotInSpan target col * target col = 1) := by
  obtain ⟨cStar, hpick, hne, hc⟩ := eb.pickPivot?_of_inSpan_none target hnone
  dsimp only [RowBasis.normalOfNotInSpan]
  rw [hpick]
  constructor
  · intro t
    have : ∑ col : Fin m, (eb.residual target cStar)⁻¹ * eb.normalAtNonPivot cStar col * eb.rows t col =
        (eb.residual target cStar)⁻¹ * ∑ col : Fin m, eb.normalAtNonPivot cStar col * eb.rows t col := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun col _ => by ring
    rw [this, eb.normalAtNonPivot_dot_row cStar hc t, mul_zero]
  · have : ∑ col : Fin m, (eb.residual target cStar)⁻¹ * eb.normalAtNonPivot cStar col * target col =
        (eb.residual target cStar)⁻¹ * ∑ col : Fin m, eb.normalAtNonPivot cStar col * target col := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun col _ => by ring
    rw [this, eb.normalAtNonPivot_dot_vec cStar hc target, inv_mul_cancel₀ hne]

def RowBasis.extendAt {F : Type} [Field F] {m d : Nat}
    (eb : RowBasis F m d) (v : Fin m → F) (cStar : Fin m)
    (hne : eb.residual v cStar ≠ 0) (hc : ∀ i : Fin d, eb.pivots i ≠ cStar) :
    RowBasis F m (d + 1) :=
  let val := eb.residual v cStar
  let rEch : Fin m → F := fun col => val⁻¹ * eb.residual v col
  let rCoeff : Fin (d + 1) → F := fun t =>
    if ht : t.val < d then
      val⁻¹ * (-(∑ k : Fin d, v (eb.pivots k) * eb.coeffs k ⟨t.val, ht⟩))
    else val⁻¹
  { pivots := fun i => if hi : i.val < d then eb.pivots ⟨i.val, hi⟩ else cStar
    pivots_inj := by
      intro i j hij
      by_cases hi : i.val < d <;> by_cases hj : j.val < d
      · simp only [hi, hj, ↓reduceDIte] at hij
        have heq := eb.pivots_inj hij
        exact Fin.ext (congrArg (Fin.val (n := d)) heq)
      · simp only [hi, hj, ↓reduceDIte] at hij
        exact absurd hij (hc ⟨i.val, hi⟩)
      · simp only [hi, hj, ↓reduceDIte] at hij
        exact absurd hij.symm (hc ⟨j.val, hj⟩)
      · exact Fin.ext (by omega)
    rows := fun i => if hi : i.val < d then eb.rows ⟨i.val, hi⟩ else v
    echelon := fun i col =>
      if hi : i.val < d then eb.echelon ⟨i.val, hi⟩ col - eb.echelon ⟨i.val, hi⟩ cStar * rEch col
      else rEch col
    coeffs := fun i t =>
      if hi : i.val < d then
        (if ht : t.val < d then eb.coeffs ⟨i.val, hi⟩ ⟨t.val, ht⟩ else 0) -
          eb.echelon ⟨i.val, hi⟩ cStar * rCoeff t
      else rCoeff t
    pivot_eq := by
      intro i j
      by_cases hi : i.val < d <;> by_cases hj : j.val < d
      · simp only [hi, hj, ↓reduceDIte]
        have hr0 : rEch (eb.pivots ⟨j.val, hj⟩) = 0 := by
          dsimp only [rEch]; rw [eb.residual_at_pivot v ⟨j.val, hj⟩, mul_zero]
        rw [hr0, mul_zero, sub_zero, eb.pivot_eq]
        by_cases heq : i = j
        · subst heq; simp
        · have hne' : (⟨i.val, hi⟩ : Fin d) ≠ ⟨j.val, hj⟩ := fun h => heq (Fin.ext (congrArg (Fin.val (n := d)) h))
          rw [ite_eq_right hne', ite_eq_right heq]
      · simp only [hi, hj, ↓reduceDIte]
        have hr1 : rEch cStar = 1 := by dsimp only [rEch, val]; exact inv_mul_cancel₀ hne
        have hne_ij : i ≠ j := fun h => hj (h ▸ hi)
        rw [hr1, mul_one, sub_self, ite_eq_right hne_ij]
      · simp only [hi, hj, ↓reduceDIte]
        have hr0 : rEch (eb.pivots ⟨j.val, hj⟩) = 0 := by
          dsimp only [rEch]; rw [eb.residual_at_pivot v ⟨j.val, hj⟩, mul_zero]
        have hne_ij : i ≠ j := fun h => hi (h.symm ▸ hj)
        rw [hr0, ite_eq_right hne_ij]
      · simp only [hi, hj, ↓reduceDIte]
        have heq_ij : i = j := Fin.ext (by omega)
        have hr1 : rEch cStar = 1 := by dsimp only [rEch, val]; exact inv_mul_cancel₀ hne
        rw [hr1, ite_eq_left heq_ij]
    lin_comb := by
      have hr_lc : ∀ col : Fin m,
          rEch col = ∑ t : Fin (d + 1), rCoeff t * (if ht : t.val < d then eb.rows ⟨t.val, ht⟩ else v) col := by
        intro col
        rw [Fin.sum_univ_castSucc]
        have hlast : rCoeff (Fin.last d) * (if ht : (Fin.last d).val < d then eb.rows ⟨(Fin.last d).val, ht⟩ else v) col =
            val⁻¹ * v col := by
          simp [rCoeff]
        rw [hlast]
        have hpre : ∑ t : Fin d, rCoeff t.castSucc *
              (if ht : t.castSucc.val < d then eb.rows ⟨t.castSucc.val, ht⟩ else v) col =
            -(val⁻¹ * ∑ k : Fin d, v (eb.pivots k) * eb.echelon k col) := by
          have hterm : ∀ t : Fin d, rCoeff t.castSucc *
                (if ht : t.castSucc.val < d then eb.rows ⟨t.castSucc.val, ht⟩ else v) col =
              -(val⁻¹ * ∑ k : Fin d, v (eb.pivots k) * (eb.coeffs k t * eb.rows t col)) := by
            intro t
            have ht : t.castSucc.val < d := t.isLt
            have hteq : (⟨t.castSucc.val, ht⟩ : Fin d) = t := Fin.ext rfl
            dsimp only [rCoeff]; rw [dite_eq_left ht, dite_eq_left ht, hteq, mul_neg, neg_mul, mul_assoc,
              Finset.sum_mul, Finset.mul_sum, Finset.mul_sum]
            congr 1
            refine Finset.sum_congr rfl fun k _ => by ring
          simp_rw [hterm, Finset.sum_neg_distrib, ← Finset.mul_sum]
          congr 2
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun k _ => by rw [eb.lin_comb k col, Finset.mul_sum]
        rw [hpre]; dsimp only [rEch, RowBasis.residual]; ring
      intro i col
      by_cases hi : i.val < d
      · simp only [hi, ↓reduceDIte]
        have hsplit : ∑ t : Fin (d + 1),
              ((if ht : t.val < d then eb.coeffs ⟨i.val, hi⟩ ⟨t.val, ht⟩ else 0) -
                eb.echelon ⟨i.val, hi⟩ cStar * rCoeff t) *
              (if ht : t.val < d then eb.rows ⟨t.val, ht⟩ else v) col =
            (∑ t : Fin (d + 1), (if ht : t.val < d then eb.coeffs ⟨i.val, hi⟩ ⟨t.val, ht⟩ else 0) *
              (if ht : t.val < d then eb.rows ⟨t.val, ht⟩ else v) col) -
            eb.echelon ⟨i.val, hi⟩ cStar *
              (∑ t : Fin (d + 1), rCoeff t * (if ht : t.val < d then eb.rows ⟨t.val, ht⟩ else v) col) := by
          rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun t _ => by ring
        rw [hsplit, ← hr_lc col]
        congr 1
        rw [Fin.sum_univ_castSucc]
        simp only [Fin.val_last, lt_self_iff_false, ↓reduceDIte, zero_mul, add_zero]
        rw [eb.lin_comb ⟨i.val, hi⟩ col]
        refine Finset.sum_congr rfl fun t _ => by simp [t.isLt]
      · simp only [hi, ↓reduceDIte]; exact hr_lc col
    row_in_echelon := by
      intro t col
      rw [Fin.sum_univ_castSucc]
      by_cases ht : t.val < d
      · simp only [ht, ↓reduceDIte, Fin.val_last, lt_self_iff_false]
        have hpre : ∑ i : Fin d, eb.rows ⟨t.val, ht⟩ (if hi : i.castSucc.val < d then eb.pivots ⟨i.castSucc.val, hi⟩ else cStar) *
              (if hi : i.castSucc.val < d then eb.echelon ⟨i.castSucc.val, hi⟩ col - eb.echelon ⟨i.castSucc.val, hi⟩ cStar * rEch col else rEch col) =
            (∑ i : Fin d, eb.rows ⟨t.val, ht⟩ (eb.pivots i) * eb.echelon i col) -
            (∑ i : Fin d, eb.rows ⟨t.val, ht⟩ (eb.pivots i) * eb.echelon i cStar) * rEch col := by
          rw [Finset.sum_mul, ← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun i _ => by simp [i.isLt]; ring
        rw [hpre, ← eb.row_in_echelon ⟨t.val, ht⟩ col, ← eb.row_in_echelon ⟨t.val, ht⟩ cStar]
        ring
      · simp only [ht, ↓reduceDIte, Fin.val_last, lt_self_iff_false]
        have hpre : ∑ i : Fin d, v (if hi : i.castSucc.val < d then eb.pivots ⟨i.castSucc.val, hi⟩ else cStar) *
              (if hi : i.castSucc.val < d then eb.echelon ⟨i.castSucc.val, hi⟩ col - eb.echelon ⟨i.castSucc.val, hi⟩ cStar * rEch col else rEch col) =
            (∑ i : Fin d, v (eb.pivots i) * eb.echelon i col) -
            (∑ i : Fin d, v (eb.pivots i) * eb.echelon i cStar) * rEch col := by
          rw [Finset.sum_mul, ← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun i _ => by simp [i.isLt]; ring
        rw [hpre]
        have hval : eb.residual v cStar * rEch col = eb.residual v col := by
          dsimp only [rEch, val]
          rw [← mul_assoc, mul_inv_cancel₀ hne, one_mul]
        dsimp only [RowBasis.residual] at hval
        linear_combination -hval }

def RowBasis.extendFunctional {F : Type} [Field F] {m d : Nat}
    (eb : RowBasis F m d) (f : Fin d → F) : Fin m → F := fun col =>
  match (List.finRange d).find? (fun i => decide (eb.pivots i = col)) with
  | some i => ∑ t : Fin d, eb.coeffs i t * f t
  | none => 0

lemma RowBasis.extendFunctional_dot_inSpan {F : Type} [Field F] [DecidableEq F] {m d : Nat}
    (eb : RowBasis F m d) (f : Fin d → F) (v : Fin m → F) {γ : Fin d → F}
    (h : eb.inSpan? v = some γ) :
    ∑ col : Fin m, eb.extendFunctional f col * v col = ∑ t : Fin d, γ t * f t := by
  have hγ := (eb.inSpan?_some v h).1
  have hsum : ∑ col : Fin m, eb.extendFunctional f col * v col =
      ∑ i : Fin d, (∑ t : Fin d, eb.coeffs i t * f t) * v (eb.pivots i) := by
    have hfilt : ∑ col : Fin m, eb.extendFunctional f col * v col =
        ∑ col ∈ Finset.univ.image eb.pivots, eb.extendFunctional f col * v col := by
      rw [← Finset.sum_subset (Finset.subset_univ _)]
      intro col _ hnot
      dsimp only [RowBasis.extendFunctional]
      cases hfind : (List.finRange d).find? (fun i => decide (eb.pivots i = col)) with
      | none => simp
      | some i =>
          have hfind' := List.find?_some hfind
          have hp := of_decide_eq_true hfind'
          exact absurd (Finset.mem_image.mpr ⟨i, Finset.mem_univ i, hp⟩) hnot
    rw [hfilt, Finset.sum_image (fun i _ j _ heq => eb.pivots_inj heq)]
    refine Finset.sum_congr rfl fun i _ => ?_
    dsimp only [RowBasis.extendFunctional]
    cases hfind : (List.finRange d).find? (fun j => decide (eb.pivots j = eb.pivots i)) with
    | none =>
        have hf := List.find?_eq_none.mp hfind i (List.mem_finRange i)
        simp at hf
    | some j =>
        have hfind' := List.find?_some hfind
        have hp : j = i := eb.pivots_inj (of_decide_eq_true hfind')
        subst hp; rfl
  rw [hsum, hγ]
  simp_rw [Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun t _ => Finset.sum_congr rfl fun i _ => by ring

/-! #### Generalized `foldedTargetSet`, `ValidBlockResSet` & `RowBasis` Algebraic Combiners -/

def foldedTargetSet {F G : Type} [FieldModel F] [AddCommGroup G] [Module F G] {k : Nat}
    (A_core : Fin k → Bool) (base : G) (L R : Fin k → G) (us : Fin k → F) : G :=
  base + ∑ m : Fin k,
    if A_core m then (us m * us m) • L m + ((us m)⁻¹ * (us m)⁻¹) • R m else 0

lemma foldedTargetSet_empty {F G : Type} [FieldModel F] [AddCommGroup G] [Module F G] {k : Nat}
    (base : G) (L R : Fin k → G) (us : Fin k → F) :
    foldedTargetSet (fun _ : Fin k => false) base L R us = base := by
  simp [foldedTargetSet]

lemma foldedTargetSet_congr {F G : Type} [FieldModel F] [AddCommGroup G] [Module F G] {k : Nat}
    (A_core : Fin k → Bool) (base : G) (L R : Fin k → G) (us1 us2 : Fin k → F)
    (heq : ∀ m : Fin k, A_core m = true → us1 m = us2 m) :
    foldedTargetSet A_core base L R us1 = foldedTargetSet A_core base L R us2 := by
  dsimp only [foldedTargetSet]; congr 1
  refine Finset.sum_congr rfl fun m _ => ?_
  by_cases hm : A_core m = true
  · simp [hm, heq m hm]
  · simp [hm]

lemma foldedTargetSet_add_subset {F G : Type} [FieldModel F] [AddCommGroup G] [Module F G] {k : Nat}
    (A_core B_core : Fin k → Bool) (hdisj : ∀ m, A_core m = true → B_core m = false)
    (base : G) (L R : Fin k → G) (us : Fin k → F) :
    foldedTargetSet (fun m => A_core m || B_core m) base L R us =
      foldedTargetSet A_core base L R us +
      ∑ m : Fin k, if B_core m then (us m * us m) • L m + ((us m)⁻¹ * (us m)⁻¹) • R m else 0 := by
  dsimp only [foldedTargetSet]
  rw [add_assoc, ← Finset.sum_add_distrib]
  congr 1
  refine Finset.sum_congr rfl fun m _ => ?_
  by_cases hA : A_core m = true
  · simp [hA, hdisj m hA]
  · simp [hA]

def ValidBlockResSet
    {F Comm Jac CK StdInst RelInst G : Type}
    [FieldModel F] [TranscriptField F] [AddCommGroup G]
    [C : LawfulCommitmentCurve F Comm Jac CK StdInst RelInst G]
    [Module F G]
    (ck : CK) (uIpa : Comm) {k : Nat} (hlen : 2 ^ k ≤ (C.ckGens ck).size)
    (nFloat : Nat) (A_core : Fin k → Bool) (αLocked wLocked : Bool)
    (commW commE : G) (L R : Fin k → G) (us : Fin k → F)
    (eqR : Array F) (wU eU alpha w : F) (res : BlockRes F k) : Prop :=
  match res with
  | .dlr coeffs =>
      coeffs ≠ 0 ∧
      DiscreteLogRelation.representationEval (ipaBasis (F := F) (G := G) (C := C) ck uIpa (2 ^ k) hlen) coeffs = 0
  | .open1 op =>
      αLocked = true ∧
      ValidOpenTriple ck uIpa (2 ^ k) hlen wLocked
        (foldedTargetSet A_core (if nFloat == 2 then commW + alpha • commE else commW) L R us)
        eqR (if nFloat == 2 then wU + alpha * eU else wU) w op
  | .open2 wOp eOp =>
      nFloat = 2 ∧ αLocked = false ∧
      ValidOpenTriple ck uIpa (2 ^ k) hlen wLocked
        (foldedTargetSet A_core commW L R us) eqR wU w wOp ∧
      ValidOpenTriple ck uIpa (2 ^ k) hlen wLocked commE eqR eU w eOp

lemma combineAlphaLockSet_sound
    {F Comm Jac CK StdInst RelInst G : Type}
    [FieldModel F] [TranscriptField F] [AddCommGroup G]
    [C : LawfulCommitmentCurve F Comm Jac CK StdInst RelInst G]
    [Module F G]
    (ck : CK) (uIpa : Comm) {k : Nat} (hlen : 2 ^ k ≤ (C.ckGens ck).size)
    (A_core : Fin k → Bool) (wLocked : Bool)
    (commW commE : G) (L R : Fin k → G) (us : Fin k → F)
    (eqR : Array F) (heq : eqR.size = 2 ^ k) (wU eU alpha0 alpha1 w : F)
    (hne : alpha0 ≠ alpha1) (r0 r1 : BlockRes F k)
    (h0 : ValidBlockResSet ck uIpa hlen 2 A_core true wLocked commW commE L R us eqR wU eU alpha0 w r0)
    (h1 : ValidBlockResSet ck uIpa hlen 2 A_core true wLocked commW commE L R us eqR wU eU alpha1 w r1) :
    ∃ res, combineAlphaLock alpha0 alpha1 r0 r1 = some res ∧
      ValidBlockResSet ck uIpa hlen 2 A_core false wLocked commW commE L R us eqR wU eU alpha0 w res := by
  have hdiff : alpha1 - alpha0 ≠ 0 := sub_ne_zero.mpr hne.symm
  cases r0 with
  | dlr c => exact ⟨.dlr c, rfl, h0⟩
  | open2 _ _ => simp [ValidBlockResSet] at h0
  | open1 op0 =>
      cases r1 with
      | dlr c => exact ⟨.dlr c, rfl, h1⟩
      | open2 _ _ => simp [ValidBlockResSet] at h1
      | open1 op1 =>
          rcases h0 with ⟨_, hsz0, hgrp0, hw0⟩
          rcases h1 with ⟨_, hsz1, hgrp1, hw1⟩
          simp only [beq_self_eq_true, ↓reduceIte] at hgrp0 hw0 hgrp1 hw1
          let invDiff := (alpha1 - alpha0)⁻¹
          let eOp := openTripleLinComb (2 ^ k) (fun t : Fin 2 => if t.val = 0 then -invDiff else invDiff)
            (fun t : Fin 2 => if t.val = 0 then op0 else op1)
          let wOp := openTripleLinComb (2 ^ k) (fun t : Fin 2 => if t.val = 0 then 1 else -alpha0)
            (fun t : Fin 2 => if t.val = 0 then op0 else eOp)
          have he_sz : eOp.1.size = 2 ^ k := vecLinComb_size ..
          have he_grp : openTripleEval ck uIpa (2 ^ k) hlen eOp = commE := by
            have hg := openTripleLinComb_group_eq ck uIpa (2 ^ k) hlen
              (fun t : Fin 2 => if t.val = 0 then -invDiff else invDiff)
              (fun t : Fin 2 => if t.val = 0 then op0 else op1)
              (fun t : Fin 2 => if t.val = 0 then foldedTargetSet A_core (commW + alpha0 • commE) L R us
                else foldedTargetSet A_core (commW + alpha1 • commE) L R us)
              (fun t => by fin_cases t; exact hgrp0; exact hgrp1)
            rw [show openTripleEval ck uIpa (2 ^ k) hlen eOp = _ from hg, Fin.sum_univ_two]
            simp only [Fin.val_zero, Fin.val_one, ↓reduceIte, one_ne_zero, foldedTargetSet, smul_add, neg_smul]
            have hinv : invDiff • (alpha1 • commE - alpha0 • commE) = commE := by
              rw [← sub_smul, smul_smul, inv_mul_cancel₀ hdiff, one_smul]
            trans (invDiff • (alpha1 • commE - alpha0 • commE))
            · rw [smul_sub]; abel
            · exact hinv
          have hw_grp : openTripleEval ck uIpa (2 ^ k) hlen wOp = foldedTargetSet A_core commW L R us := by
            have hg := openTripleLinComb_group_eq ck uIpa (2 ^ k) hlen
              (fun t : Fin 2 => if t.val = 0 then 1 else -alpha0)
              (fun t : Fin 2 => if t.val = 0 then op0 else eOp)
              (fun t : Fin 2 => if t.val = 0 then foldedTargetSet A_core (commW + alpha0 • commE) L R us else commE)
              (fun t => by fin_cases t; exact hgrp0; exact he_grp)
            rw [show openTripleEval ck uIpa (2 ^ k) hlen wOp = _ from hg, Fin.sum_univ_two]
            simp only [Fin.val_zero, Fin.val_one, ↓reduceIte, one_ne_zero, one_smul, neg_smul, foldedTargetSet]
            abel
          have he_ip : MLE.innerProd eOp.1 eqR =
              -invDiff * MLE.innerProd op0.1 eqR + invDiff * MLE.innerProd op1.1 eqR := by
            dsimp only [eOp, openTripleLinComb]
            rw [openTripleLinComb_innerProd (2 ^ k) _ _ eqR (fun t => by fin_cases t <;> assumption) heq, Fin.sum_univ_two]
            simp
          have hw_ip : MLE.innerProd wOp.1 eqR = MLE.innerProd op0.1 eqR - alpha0 * MLE.innerProd eOp.1 eqR := by
            dsimp only [wOp, openTripleLinComb]
            rw [openTripleLinComb_innerProd (2 ^ k) _ _ eqR (fun t => by fin_cases t; exact hsz0; exact he_sz) heq, Fin.sum_univ_two]
            simp [sub_eq_add_neg]
          have he_uW : eOp.2.2 = -invDiff * op0.2.2 + invDiff * op1.2.2 := by
            dsimp only [eOp, openTripleLinComb]; rw [Fin.sum_univ_two]; simp
          have hw_uW : wOp.2.2 = op0.2.2 - alpha0 * eOp.2.2 := by
            dsimp only [wOp, openTripleLinComb]; rw [Fin.sum_univ_two]; simp [sub_eq_add_neg]
          refine ⟨_, rfl, rfl, rfl, ⟨vecLinComb_size .., hw_grp, ?_⟩, ⟨he_sz, he_grp, ?_⟩⟩
          · cases wLocked with
            | false =>
                simp only [Bool.false_eq_true, ↓reduceIte] at hw0 hw1 ⊢
                have he_eval : MLE.innerProd eOp.1 eqR = eU := by
                  rw [he_ip, hw0.2, hw1.2]; dsimp only [invDiff]; field_simp [hdiff]; ring
                exact ⟨by rw [hw_uW, he_uW, hw0.1, hw1.1]; ring, by rw [hw_ip, hw0.2, he_eval]; ring⟩
            | true =>
                simp only [↓reduceIte] at hw0 hw1 ⊢
                rw [hw_uW, he_uW, hw0, hw1, hw_ip, he_ip]; dsimp only [invDiff]; field_simp [hdiff]; ring
          · cases wLocked with
            | false =>
                simp only [Bool.false_eq_true, ↓reduceIte] at hw0 hw1 ⊢
                exact ⟨by rw [he_uW, hw0.1, hw1.1]; ring, by rw [he_ip, hw0.2, hw1.2]; dsimp only [invDiff]; field_simp [hdiff]; ring⟩
            | true =>
                simp only [↓reduceIte] at hw0 hw1 ⊢
                rw [he_uW, hw0, hw1, he_ip]; dsimp only [invDiff]; field_simp [hdiff]; ring

lemma combineWLockSet_sound
    {F Comm Jac CK StdInst RelInst G : Type}
    [FieldModel F] [TranscriptField F] [AddCommGroup G]
    [C : LawfulCommitmentCurve F Comm Jac CK StdInst RelInst G]
    [Module F G]
    (ck : CK) (uIpa : Comm) {k : Nat} (hlen : 2 ^ k ≤ (C.ckGens ck).size)
    (nFloat : Nat) (A_core : Fin k → Bool) (αLocked : Bool)
    (commW commE : G) (L R : Fin k → G) (us : Fin k → F)
    (eqR : Array F) (heq : eqR.size = 2 ^ k) (wU eU alpha w0 w1 : F)
    (hne : w0 ≠ w1) (r0 r1 : BlockRes F k)
    (h0 : ValidBlockResSet ck uIpa hlen nFloat A_core αLocked true commW commE L R us eqR wU eU alpha w0 r0)
    (h1 : ValidBlockResSet ck uIpa hlen nFloat A_core αLocked true commW commE L R us eqR wU eU alpha w1 r1) :
    ∃ res, combineWLock nFloat eqR wU eU alpha r0 r1 = some res ∧
      ValidBlockResSet ck uIpa hlen nFloat A_core αLocked false commW commE L R us eqR wU eU alpha w0 res := by
  have hcheck_dlr : ∀ (target : G) (v : F) (op0 op1 : OpenTriple F),
      ValidOpenTriple ck uIpa (2 ^ k) hlen true target eqR v w0 op0 →
      ValidOpenTriple ck uIpa (2 ^ k) hlen true target eqR v w1 op1 →
      ¬(op0.2.2 = 0 ∧ MLE.innerProd op0.1 eqR = v) →
      diffOpenTripleToDlr (2 ^ k) op0 op1 ≠ 0 ∧
      DiscreteLogRelation.representationEval (ipaBasis (F := F) (G := G) (C := C) ck uIpa (2 ^ k) hlen)
        (diffOpenTripleToDlr (2 ^ k) op0 op1) = 0 := by
    intro target v op0 op1 ⟨hsz0, hgrp0, hw0⟩ ⟨hsz1, hgrp1, hw1⟩ hbad
    simp only [↓reduceIte] at hw0 hw1
    have hdiff : MLE.innerProd op0.1 eqR ≠ v := fun heq_v =>
      hbad ⟨by rw [hw0, heq_v, sub_self, zero_mul], heq_v⟩
    exact ⟨diffOpenTripleToDlr_ne_zero_of_w (2 ^ k) op0 op1 eqR v w0 w1 hsz0 hsz1 heq hw0 hw1 hdiff hne,
      diffOpenTripleToDlr_sound ck uIpa (2 ^ k) hlen op0 op1 target hgrp0 hgrp1⟩
  cases r0 with
  | dlr c => exact ⟨.dlr c, rfl, h0⟩
  | open1 op0 =>
      cases r1 with
      | dlr c => exact ⟨.dlr c, rfl, h1⟩
      | open2 _ _ => rcases h0 with ⟨hα, _⟩; rcases h1 with ⟨_, hα', _⟩; simp_all
      | open1 op1 =>
          dsimp only [combineWLock]
          rcases h0 with ⟨hα, hv0⟩; rcases h1 with ⟨_, hv1⟩
          let vTarget := if nFloat == 2 then wU + alpha * eU else wU
          by_cases hclean : (op0.2.2 == 0 && MLE.innerProd op0.1 eqR == vTarget) = true
          · rw [ite_eq_left hclean]
            simp only [Bool.and_eq_true, beq_iff_eq] at hclean
            exact ⟨.open1 op0, rfl, hα, hv0.1, hv0.2.1, by simp only [Bool.false_eq_true, ↓reduceIte]; exact hclean⟩
          · rw [ite_eq_right hclean]
            simp only [Bool.and_eq_true, beq_iff_eq] at hclean
            exact ⟨_, rfl, hcheck_dlr _ _ op0 op1 hv0 hv1 hclean⟩
  | open2 wOp0 eOp0 =>
      cases r1 with
      | dlr c => exact ⟨.dlr c, rfl, h1⟩
      | open1 _ => rcases h0 with ⟨_, hα, _⟩; rcases h1 with ⟨hα', _⟩; simp_all
      | open2 wOp1 eOp1 =>
          dsimp only [combineWLock]
          rcases h0 with ⟨hnf, hα, hwv0, hev0⟩; rcases h1 with ⟨_, _, hwv1, hev1⟩
          split_ifs with hbadW hbadE
          · have hnot : ¬(wOp0.2.2 = 0 ∧ MLE.innerProd wOp0.1 eqR = wU) := by
              simp only [Bool.or_eq_true, bne_iff_ne, ne_eq] at hbadW
              rintro ⟨h1, h2⟩; rcases hbadW with h | h <;> exact h ‹_›
            exact ⟨_, rfl, hcheck_dlr _ _ wOp0 wOp1 hwv0 hwv1 hnot⟩
          · have hnot : ¬(eOp0.2.2 = 0 ∧ MLE.innerProd eOp0.1 eqR = eU) := by
              simp only [Bool.or_eq_true, bne_iff_ne, ne_eq] at hbadE
              rintro ⟨h1, h2⟩; rcases hbadE with h | h <;> exact h ‹_›
            exact ⟨_, rfl, hcheck_dlr _ _ eOp0 eOp1 hev0 hev1 hnot⟩
          · simp only [Bool.or_eq_true, bne_iff_ne, ne_eq, not_or, not_not] at hbadW hbadE
            exact ⟨.open2 wOp0 eOp0, rfl, hnf, hα,
              ⟨hwv0.1, hwv0.2.1, by simp only [Bool.false_eq_true, ↓reduceIte]; exact hbadW⟩,
              ⟨hev0.1, hev0.2.1, by simp only [Bool.false_eq_true, ↓reduceIte]; exact hbadE⟩⟩

/-- Unified row-vector dimension & entry for a core block (eliminating candidate set `cand : List (Fin k)`)
or leaf `c` (`isLeaf = true`, with col 0 = `rS`, col 1 = `c`, col 2 = `c * alpha` if `addAlpha`, then `2 * cand.length` cols).
When `isLeaf = false`: col 0 = `1`, col 1 = `alpha` if `addAlpha`, then `2 * cand.length` cols `{u_j^2, u_j^{-2}}`
masked by `activeMask : Fin k → Bool` (`activeMask j = true` iff `j ∈ S_t ∪ {pivot}`). -/
def blockRowDim (isLeaf addAlpha : Bool) (nCand : Nat) : Nat :=
  (if isLeaf then 2 else 1) + (if addAlpha then 1 else 0) + 2 * nCand

def coreBlockRowVec {F : Type} [FieldModel F] {k : Nat}
    (addAlpha : Bool) (cand : List (Fin k))
    (hasAlpha : Bool) (alpha : F) (activeMask : Fin k → Bool) (us : Fin k → F) :
    Fin (blockRowDim false addAlpha cand.length) → F := fun col =>
  let off := 1 + (if addAlpha then 1 else 0)
  let s := cand.length
  if h0 : col.val = 0 then 1
  else if h1 : addAlpha && col.val == 1 then (if hasAlpha then alpha else 0)
  else if hlt : col.val < off + s then
    let j := cand[col.val - off]'(by
      have hge : off ≤ col.val := by cases addAlpha <;> simp [off] at h1 ⊢ <;> omega
      omega)
    if activeMask j then us j * us j else 0
  else
    let j := cand[col.val - off - s]'(by
      have hcol := col.isLt
      cases addAlpha <;> simp only [blockRowDim, off, s, ↓reduceIte, Bool.false_eq_true] at hcol hlt ⊢ <;> omega)
    if activeMask j then (us j * us j)⁻¹ else 0

def leafBlockRowVec {F : Type} [FieldModel F] {k : Nat}
    (addAlpha : Bool) (cand : List (Fin k))
    (c alpha : F) (us : Fin k → F) :
    Fin (blockRowDim true addAlpha cand.length) → F := fun col =>
  let off := 2 + (if addAlpha then 1 else 0)
  let s := cand.length
  if h0 : col.val = 0 then 1
  else if h1 : col.val = 1 then c
  else if h2 : addAlpha && col.val == 2 then c * alpha
  else if hlt : col.val < off + s then
    let j := cand[col.val - off]'(by
      have hge : off ≤ col.val := by cases addAlpha <;> simp [off] at h2 ⊢ <;> omega
      omega)
    c * (us j * us j)
  else
    let j := cand[col.val - off - s]'(by
      have hcol := col.isLt
      cases addAlpha <;> simp only [blockRowDim, off, s, ↓reduceIte, Bool.false_eq_true] at hcol hlt ⊢ <;> omega)
    c * (us j * us j)⁻¹

def unitVec {F : Type} [Field F] (m : Nat) (idx : Fin m) : Fin m → F :=
  fun col => if col = idx then 1 else 0

/-- Generic group-target and `uW` invariant for a `RowBasis` whose rows `(eb.rows t, ops t)`
each open `∑ col, eb.rows t col • colTarget col` with `uW`-equation matching `targetEval`. -/
lemma rowBasis_linComb_openTriple_spec
    {F Comm Jac CK StdInst RelInst G : Type}
    [FieldModel F] [TranscriptField F] [AddCommGroup G]
    [C : LawfulCommitmentCurve F Comm Jac CK StdInst RelInst G]
    [Module F G]
    (ck : CK) (uIpa : Comm) {k : Nat} (hlen : 2 ^ k ≤ (C.ckGens ck).size)
    {m d : Nat} (eb : RowBasis F m d)
    (ops : Fin d → OpenTriple F) (colTarget : Fin m → G) (targetEval : Fin m → F)
    (eqR : Array F) (heq : eqR.size = 2 ^ k)
    (hsz : ∀ t : Fin d, (ops t).1.size = 2 ^ k)
    (hgrp : ∀ t : Fin d, openTripleEval ck uIpa (2 ^ k) hlen (ops t) = ∑ col : Fin m, eb.rows t col • colTarget col)
    (v : Fin m → F) {γ : Fin d → F} (hspan : eb.inSpan? v = some γ) :
    let comb := openTripleLinComb (2 ^ k) γ ops
    comb.1.size = 2 ^ k ∧
    openTripleEval ck uIpa (2 ^ k) hlen comb = ∑ col : Fin m, v col • colTarget col ∧
    (∀ w0, (∀ t : Fin d, (ops t).2.2 = (MLE.innerProd (ops t).1 eqR - ∑ col, eb.rows t col * targetEval col) * w0) →
      comb.2.2 = (MLE.innerProd comb.1 eqR - ∑ col, v col * targetEval col) * w0) ∧
    ((∀ t : Fin d, (ops t).2.2 = 0 ∧ MLE.innerProd (ops t).1 eqR = ∑ col, eb.rows t col * targetEval col) →
      comb.2.2 = 0 ∧ MLE.innerProd comb.1 eqR = ∑ col, v col * targetEval col) := by
  have hv_eq := (eb.inSpan?_some v hspan).2
  intro comb
  have hcomb_sz : comb.1.size = 2 ^ k := vecLinComb_size ..
  have hcomb_grp : openTripleEval ck uIpa (2 ^ k) hlen comb = ∑ col : Fin m, v col • colTarget col := by
    have hg := openTripleLinComb_group_eq ck uIpa (2 ^ k) hlen γ ops
      (fun t => ∑ col : Fin m, eb.rows t col • colTarget col) hgrp
    rw [show openTripleEval ck uIpa (2 ^ k) hlen comb = _ from hg]
    simp_rw [Finset.smul_sum, smul_smul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun col _ => by rw [← Finset.sum_smul, hv_eq col]
  have hcomb_ip : MLE.innerProd comb.1 eqR = ∑ t : Fin d, γ t * MLE.innerProd (ops t).1 eqR :=
    openTripleLinComb_innerProd (2 ^ k) γ (fun t => (ops t).1) eqR hsz heq
  have hcomb_ev : ∑ t : Fin d, γ t * (∑ col : Fin m, eb.rows t col * targetEval col) =
      ∑ col : Fin m, v col * targetEval col := by
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun col _ => by
      rw [hv_eq col, Finset.sum_mul]
      refine Finset.sum_congr rfl fun t _ => by ring
  refine ⟨hcomb_sz, hcomb_grp, ?_, ?_⟩
  · intro w0 hw0
    dsimp only [comb, openTripleLinComb] at hcomb_ip ⊢
    simp_rw [hw0]
    rw [hcomb_ip, ← hcomb_ev, ← Finset.sum_sub_distrib, Finset.sum_mul]
    refine Finset.sum_congr rfl fun t _ => by ring
  · intro hclean
    refine ⟨?_, ?_⟩
    · dsimp only [comb, openTripleLinComb]
      exact Finset.sum_eq_zero fun t _ => by rw [(hclean t).1, mul_zero]
    · rw [hcomb_ip, ← hcomb_ev]
      exact Finset.sum_congr rfl fun t _ => by rw [(hclean t).2]

/-- Core-block target decomposition into `∑ col, coreBlockRowVec ... col • colTarget col`. -/
lemma coreBlock_target_set_linComb
    {F G : Type} [FieldModel F] [AddCommGroup G] [Module F G] {k : Nat}
    (nFloat : Nat) (A_core : Fin k → Bool) (addAlpha hasAlpha : Bool)
    (cand : List (Fin k)) (hnd : cand.Nodup)
    (activeMask : Fin k → Bool)
    (hact_sub : ∀ j : Fin k, activeMask j = true → j ∈ cand)
    (hact_disj : ∀ j : Fin k, A_core j = true → activeMask j = false)
    (commW commE : G) (L R : Fin k → G) (alpha0 alpha : F) (us : Fin k → F) :
    let m := blockRowDim false addAlpha cand.length
    let off := 1 + (if addAlpha then 1 else 0)
    let s := cand.length
    let colTarget : Fin m → G := fun col =>
      if h0 : col.val = 0 then
        foldedTargetSet A_core (if nFloat == 2 && !addAlpha then commW + alpha0 • commE else commW) L R us
      else if h1 : addAlpha && col.val == 1 then commE
      else if hlt : col.val < off + s then
        L (cand[col.val - off]'(by
          have hge : off ≤ col.val := by cases addAlpha <;> simp [off] at h1 ⊢ <;> omega
          omega))
      else
        R (cand[col.val - off - s]'(by
          have hcol := col.isLt
          cases addAlpha <;> simp only [m, blockRowDim, off, s, ↓reduceIte, Bool.false_eq_true] at hcol hlt ⊢ <;> omega))
    (addAlpha = false → nFloat = 2 → alpha = alpha0) →
    (addAlpha = true → nFloat = 2) →
    foldedTargetSet (fun j => A_core j || activeMask j)
      (if nFloat == 2 && (!addAlpha || hasAlpha) then commW + alpha • commE else commW) L R us =
      ∑ col : Fin m, coreBlockRowVec addAlpha cand hasAlpha alpha activeMask us col • colTarget col := by
  intro m off s colTarget hα_eq hα_nf
  have hsplit_m : m = off + (s + s) := by cases addAlpha <;> simp only [m, blockRowDim, off, s, ↓reduceIte, Bool.false_eq_true] <;> omega
  let em : Fin (off + (s + s)) ≃ Fin m := finCongr hsplit_m.symm
  rw [← Equiv.sum_comp em, Fin.sum_univ_add]
  have hLR : (∑ x : Fin (s + s),
        coreBlockRowVec addAlpha cand hasAlpha alpha activeMask us (em (Fin.natAdd off x)) •
          colTarget (em (Fin.natAdd off x))) =
      ∑ j : Fin k, if activeMask j then (us j * us j) • L j + ((us j)⁻¹ * (us j)⁻¹) • R j else 0 := by
    rw [Fin.sum_univ_add, ← Finset.sum_add_distrib]
    have hidx_sum : ∀ r : Fin s,
        coreBlockRowVec addAlpha cand hasAlpha alpha activeMask us (em (Fin.natAdd off (Fin.castAdd s r))) •
          colTarget (em (Fin.natAdd off (Fin.castAdd s r))) +
        coreBlockRowVec addAlpha cand hasAlpha alpha activeMask us (em (Fin.natAdd off (Fin.natAdd s r))) •
          colTarget (em (Fin.natAdd off (Fin.natAdd s r))) =
        let j := cand[r.val]'r.isLt
        if activeMask j then (us j * us j) • L j + ((us j)⁻¹ * (us j)⁻¹) • R j else 0 := by
      intro r
      have hv1 : (em (Fin.natAdd off (Fin.castAdd s r))).val = off + r.val := by simp [em]
      have hv2 : (em (Fin.natAdd off (Fin.natAdd s r))).val = off + s + r.val := by simp [em]; omega
      have h1_0 : (em (Fin.natAdd off (Fin.castAdd s r))).val ≠ 0 := by rw [hv1]; dsimp [off]; omega
      have h1_1 : ¬((addAlpha && ((em (Fin.natAdd off (Fin.castAdd s r))).val == 1)) = true) := by
        rw [hv1]; cases addAlpha <;> simp [off]; omega
      have h1_lt : (em (Fin.natAdd off (Fin.castAdd s r))).val < off + s := by rw [hv1]; omega
      have h2_0 : (em (Fin.natAdd off (Fin.natAdd s r))).val ≠ 0 := by rw [hv2]; dsimp [off]; omega
      have h2_1 : ¬((addAlpha && ((em (Fin.natAdd off (Fin.natAdd s r))).val == 1)) = true) := by
        rw [hv2]; cases addAlpha <;> simp [off]; omega
      have h2_lt : ¬((em (Fin.natAdd off (Fin.natAdd s r))).val < off + s) := by rw [hv2]; omega
      have hsub1 : (em (Fin.natAdd off (Fin.castAdd s r))).val - off = r.val := by rw [hv1]; omega
      have hsub2 : (em (Fin.natAdd off (Fin.natAdd s r))).val - off - s = r.val := by rw [hv2]; omega
      have hsub1' : (em (Fin.natAdd off (Fin.castAdd s r))).val - (1 + if addAlpha = true then 1 else 0) = r.val := hsub1
      have hsub2' : (em (Fin.natAdd off (Fin.natAdd s r))).val - (1 + if addAlpha = true then 1 else 0) - cand.length = r.val := hsub2
      dsimp only [coreBlockRowVec, colTarget]
      rw [dite_eq_right h1_0, dite_eq_right h1_1, dite_eq_left h1_lt, dite_eq_right h1_0, dite_eq_right h1_1, dite_eq_left h1_lt,
        dite_eq_right h2_0, dite_eq_right h2_1, dite_eq_right h2_lt, dite_eq_right h2_0, dite_eq_right h2_1, dite_eq_right h2_lt]
      simp only [hsub1, hsub2, hsub1', hsub2']
      cases activeMask (cand[r.val]'r.isLt) <;> simp
    simp_rw [hidx_sum]
    rw [← Finset.sum_subset (s₁ := cand.toFinset) (Finset.subset_univ _)]
    · have hbij : (∑ r : Fin s,
            let j := cand[r.val]'r.isLt
            if activeMask j then (us j * us j) • L j + ((us j)⁻¹ * (us j)⁻¹) • R j else 0) =
          ∑ j ∈ cand.toFinset, if activeMask j then (us j * us j) • L j + ((us j)⁻¹ * (us j)⁻¹) • R j else 0 := by
        refine Finset.sum_bij (fun r _ => cand[r.val]'r.isLt)
          (fun r _ => List.mem_toFinset.mpr (List.getElem_mem r.isLt))
          (fun r1 _ r2 _ heq => Fin.ext ((List.Nodup.getElem_inj_iff hnd).mp heq))
          (fun j hj => by
            obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem (List.mem_toFinset.mp hj)
            exact ⟨⟨i, hi⟩, Finset.mem_univ _, rfl⟩)
          (fun _ _ => rfl)
      exact hbij
    · intro j _ hnot
      have hfalse : activeMask j = false := Bool.eq_false_iff.mpr fun h =>
        hnot (List.mem_toFinset.mpr (hact_sub j h))
      simp [hfalse]
  rw [hLR, foldedTargetSet_add_subset A_core activeMask hact_disj]
  congr 1
  cases addAlpha with
  | false =>
      have hoff1 : off = 1 := rfl
      let e1 : Fin 1 ≃ Fin off := finCongr hoff1.symm
      rw [← Equiv.sum_comp e1, Fin.sum_univ_one]
      have hv0 : (em (Fin.castAdd (s + s) (e1 0))).val = 0 := by simp [em, e1]
      dsimp only [coreBlockRowVec, colTarget]
      rw [dite_eq_left hv0, dite_eq_left hv0, one_smul]
      by_cases hnf : nFloat = 2
      · simp [hnf, hα_eq rfl hnf]
      · simp [hnf]
  | true =>
      have hoff2 : off = 2 := rfl
      let e2 : Fin 2 ≃ Fin off := finCongr hoff2.symm
      rw [← Equiv.sum_comp e2, Fin.sum_univ_two]
      have hv0 : (em (Fin.castAdd (s + s) (e2 0))).val = 0 := by simp [em, e2]
      have hv1 : (em (Fin.castAdd (s + s) (e2 1))).val = 1 := by simp [em, e2, hoff2]
      have hv1_ne0 : (em (Fin.castAdd (s + s) (e2 1))).val ≠ 0 := by omega
      have hv1b : (true && ((em (Fin.castAdd (s + s) (e2 1))).val == 1)) = true := by simp [hv1]
      dsimp only [coreBlockRowVec, colTarget]
      rw [dite_eq_left hv0, dite_eq_left hv0, dite_eq_right hv1_ne0, dite_eq_left hv1b, dite_eq_right hv1_ne0, dite_eq_left hv1b, one_smul]
      have hnf : nFloat = 2 := hα_nf rfl
      cases hasAlpha with
      | false => simp [hnf]
      | true =>
          simp only [hnf, beq_self_eq_true, Bool.not_true, Bool.false_or, Bool.and_true,
            Bool.and_false, Bool.false_eq_true, ↓reduceIte, foldedTargetSet]
          ac_rfl

/-- Leaf-block (`pivot = c`) target decomposition into `∑ col, leafBlockRowVec ... col • colTarget col`. -/
lemma leafBlock_target_set_linComb
    {F G : Type} [FieldModel F] [AddCommGroup G] [Module F G] {k : Nat}
    (nFloat : Nat) (A_core : Fin k → Bool) (addAlpha : Bool)
    (cand : List (Fin k)) (hnd : cand.Nodup)
    (hcand_iff : ∀ j : Fin k, j ∈ cand ↔ A_core j = false)
    (commW commE rS : G) (L R : Fin k → G) (alpha0 alpha c : F) (us : Fin k → F) :
    let m := blockRowDim true addAlpha cand.length
    let off := 2 + (if addAlpha then 1 else 0)
    let s := cand.length
    let colTarget : Fin m → G := fun col =>
      if h0 : col.val = 0 then rS
      else if h1 : col.val = 1 then
        foldedTargetSet A_core (if nFloat == 2 && !addAlpha then commW + alpha0 • commE else commW) L R us
      else if h2 : addAlpha && col.val == 2 then commE
      else if hlt : col.val < off + s then
        L (cand[col.val - off]'(by
          have hge : off ≤ col.val := by cases addAlpha <;> simp [off] at h2 ⊢ <;> omega
          omega))
      else
        R (cand[col.val - off - s]'(by
          have hcol := col.isLt
          cases addAlpha <;> simp only [m, blockRowDim, off, s, ↓reduceIte, Bool.false_eq_true] at hcol hlt ⊢ <;> omega))
    (addAlpha = false → nFloat = 2 → alpha = alpha0) →
    (addAlpha = true → nFloat = 2) →
    c • (if nFloat == 2 then commW + alpha • commE else commW) +
      c • (∑ i : Fin k, ((us i * us i) • L i + ((us i)⁻¹ * (us i)⁻¹) • R i)) + rS =
      ∑ col : Fin m, leafBlockRowVec addAlpha cand c alpha us col • colTarget col := by
  intro m off s colTarget hα_eq hα_nf
  have hsplit_m : m = off + (s + s) := by cases addAlpha <;> simp only [m, blockRowDim, off, s, ↓reduceIte, Bool.false_eq_true] <;> omega
  let em : Fin (off + (s + s)) ≃ Fin m := finCongr hsplit_m.symm
  rw [← Equiv.sum_comp em, Fin.sum_univ_add]
  have hLR : (∑ x : Fin (s + s),
        leafBlockRowVec addAlpha cand c alpha us (em (Fin.natAdd off x)) •
          colTarget (em (Fin.natAdd off x))) =
      c • (∑ j : Fin k, if A_core j then 0 else (us j * us j) • L j + ((us j)⁻¹ * (us j)⁻¹) • R j) := by
    rw [Fin.sum_univ_add, ← Finset.sum_add_distrib]
    have hidx_sum : ∀ r : Fin s,
        leafBlockRowVec addAlpha cand c alpha us (em (Fin.natAdd off (Fin.castAdd s r))) •
          colTarget (em (Fin.natAdd off (Fin.castAdd s r))) +
        leafBlockRowVec addAlpha cand c alpha us (em (Fin.natAdd off (Fin.natAdd s r))) •
          colTarget (em (Fin.natAdd off (Fin.natAdd s r))) =
        let j := cand[r.val]'r.isLt
        c • ((us j * us j) • L j + ((us j)⁻¹ * (us j)⁻¹) • R j) := by
      intro r
      have hv1 : (em (Fin.natAdd off (Fin.castAdd s r))).val = off + r.val := by simp [em]
      have hv2 : (em (Fin.natAdd off (Fin.natAdd s r))).val = off + s + r.val := by simp [em]; omega
      have h1_0 : (em (Fin.natAdd off (Fin.castAdd s r))).val ≠ 0 := by rw [hv1]; dsimp [off]; omega
      have h1_1 : (em (Fin.natAdd off (Fin.castAdd s r))).val ≠ 1 := by rw [hv1]; dsimp [off]; omega
      have h1_2 : ¬((addAlpha && ((em (Fin.natAdd off (Fin.castAdd s r))).val == 2)) = true) := by
        rw [hv1]; cases addAlpha <;> simp [off]; omega
      have h1_lt : (em (Fin.natAdd off (Fin.castAdd s r))).val < off + s := by rw [hv1]; omega
      have h2_0 : (em (Fin.natAdd off (Fin.natAdd s r))).val ≠ 0 := by rw [hv2]; dsimp [off]; omega
      have h2_1 : (em (Fin.natAdd off (Fin.natAdd s r))).val ≠ 1 := by rw [hv2]; dsimp [off]; omega
      have h2_2 : ¬((addAlpha && ((em (Fin.natAdd off (Fin.natAdd s r))).val == 2)) = true) := by
        rw [hv2]; cases addAlpha <;> simp [off]; omega
      have h2_lt : ¬((em (Fin.natAdd off (Fin.natAdd s r))).val < off + s) := by rw [hv2]; omega
      have hsub1 : (em (Fin.natAdd off (Fin.castAdd s r))).val - off = r.val := by rw [hv1]; omega
      have hsub2 : (em (Fin.natAdd off (Fin.natAdd s r))).val - off - s = r.val := by rw [hv2]; omega
      have hsub1' : (em (Fin.natAdd off (Fin.castAdd s r))).val - (2 + if addAlpha = true then 1 else 0) = r.val := hsub1
      have hsub2' : (em (Fin.natAdd off (Fin.natAdd s r))).val - (2 + if addAlpha = true then 1 else 0) - cand.length = r.val := hsub2
      dsimp only [leafBlockRowVec, colTarget]
      rw [dite_eq_right h1_0, dite_eq_right h1_1, dite_eq_right h1_2, dite_eq_left h1_lt,
        dite_eq_right h1_0, dite_eq_right h1_1, dite_eq_right h1_2, dite_eq_left h1_lt,
        dite_eq_right h2_0, dite_eq_right h2_1, dite_eq_right h2_2, dite_eq_right h2_lt,
        dite_eq_right h2_0, dite_eq_right h2_1, dite_eq_right h2_2, dite_eq_right h2_lt]
      simp only [hsub1, hsub2, hsub1', hsub2', mul_inv, mul_smul, smul_add]
    simp_rw [hidx_sum]
    rw [Finset.smul_sum, ← Finset.sum_subset (s₁ := cand.toFinset) (Finset.subset_univ _)]
    · refine Finset.sum_bij (fun r _ => cand[r.val]'r.isLt)
        (fun r _ => List.mem_toFinset.mpr (List.getElem_mem r.isLt))
        (fun r1 _ r2 _ heq => Fin.ext ((List.Nodup.getElem_inj_iff hnd).mp heq))
        (fun j hj => by
          obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem (List.mem_toFinset.mp hj)
          exact ⟨⟨i, hi⟩, Finset.mem_univ _, rfl⟩)
        (fun r _ => by
          have hAf : A_core (cand[r.val]'r.isLt) = false := (hcand_iff _).mp (List.getElem_mem r.isLt)
          simp [hAf])
    · intro j _ hnot
      have hAt : A_core j = true := by
        cases hA : A_core j with
        | true => rfl
        | false => exact absurd (List.mem_toFinset.mpr ((hcand_iff j).mpr hA)) hnot
      simp [hAt]
  have hsum_split : (∑ i : Fin k, ((us i * us i) • L i + ((us i)⁻¹ * (us i)⁻¹) • R i)) =
      (∑ i : Fin k, if A_core i then (us i * us i) • L i + ((us i)⁻¹ * (us i)⁻¹) • R i else 0) +
      (∑ i : Fin k, if A_core i then 0 else (us i * us i) • L i + ((us i)⁻¹ * (us i)⁻¹) • R i) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => by cases A_core i <;> simp
  rw [hLR, hsum_split, smul_add]
  cases addAlpha with
  | false =>
      have hoff2 : off = 2 := rfl
      let e2 : Fin 2 ≃ Fin off := finCongr hoff2.symm
      rw [← Equiv.sum_comp e2, Fin.sum_univ_two]
      have hv0 : (em (Fin.castAdd (s + s) (e2 0))).val = 0 := by simp [em, e2]
      have hv1 : (em (Fin.castAdd (s + s) (e2 1))).val = 1 := by simp [em, e2, hoff2]
      have hv1_ne0 : (em (Fin.castAdd (s + s) (e2 1))).val ≠ 0 := by omega
      dsimp only [leafBlockRowVec, colTarget]
      rw [dite_eq_left hv0, dite_eq_left hv0, dite_eq_right hv1_ne0, dite_eq_left hv1, dite_eq_right hv1_ne0, dite_eq_left hv1, one_smul]
      by_cases hnf : nFloat = 2
      · simp [hnf, hα_eq rfl hnf, foldedTargetSet, smul_add]; abel
      · simp [hnf, foldedTargetSet, smul_add]; abel
  | true =>
      have hoff3 : off = 3 := rfl
      let e3 : Fin 3 ≃ Fin off := finCongr hoff3.symm
      rw [← Equiv.sum_comp e3, Fin.sum_univ_three]
      have hv0 : (em (Fin.castAdd (s + s) (e3 0))).val = 0 := by simp [em, e3]
      have hv1 : (em (Fin.castAdd (s + s) (e3 1))).val = 1 := by simp [em, e3, hoff3]
      have hv2 : (em (Fin.castAdd (s + s) (e3 2))).val = 2 := by simp [em, e3, hoff3]
      have hv1_ne0 : (em (Fin.castAdd (s + s) (e3 1))).val ≠ 0 := by omega
      have hv2_ne0 : (em (Fin.castAdd (s + s) (e3 2))).val ≠ 0 := by omega
      have hv2_ne1 : (em (Fin.castAdd (s + s) (e3 2))).val ≠ 1 := by omega
      have hv2b : (true && ((em (Fin.castAdd (s + s) (e3 2))).val == 2)) = true := by simp [hv2]
      dsimp only [leafBlockRowVec, colTarget]
      rw [dite_eq_left hv0, dite_eq_left hv0, dite_eq_right hv1_ne0, dite_eq_left hv1, dite_eq_right hv1_ne0, dite_eq_left hv1,
        dite_eq_right hv2_ne0, dite_eq_right hv2_ne1, dite_eq_left hv2b, dite_eq_right hv2_ne0, dite_eq_right hv2_ne1,
        dite_eq_left hv2b, one_smul]
      have hnf : nFloat = 2 := hα_nf rfl
      simp [hnf, foldedTargetSet, smul_add, mul_smul]; abel


end BellaNova.Nova.Protocol
