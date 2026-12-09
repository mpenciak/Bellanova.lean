module

public import BellaNovaProofs.Nova.Protocol.Internal.CompositionCore

/-!
# Internal Pre-Filled Lazy RO Engine, Squeeze Root Bounds, and Global Collision/Preimage Bounds

Shared private internal module imported by both `Internal/CompositionStage4Err.lean` and
`Internal/CompositionSpartanErr.lean`:
1. `detPrefixRun` + `nthFreshQuery`: deterministic prefix suspension of `OracleComp NovaROSpec`.
2. `lazyPrefillROImpl` + `lazyPrefillROImpl_none_eq_sampleTape` + `lazyPrefillROImpl_prefill_list`
   + `lazyPrefillROImpl_support_agrees`: exact distributional equivalence of pre-filling any
   disjoint list of unqueried oracle keys after a fixed prefix `pref`.
3. `firstAcceptedFromTape` + `sampleSeqArrayFromTape` + `lintegral_firstAccepted_le`
   + `prEvent_firstAccepted_in_finset` + `prEvent_firstAccepted_none_le`
   + `prEvent_seqArray_mle_zero` + `prEvent_seqArray_none_le`.
4. `parentDigestOfQuery`, `badDigestCollision`, `badPreimage`, `prEvent_badDigestCollision_le`,
   `prEvent_badPreimage_le`, and per-attempt `romSampleFromBase` / `romSampleArrayFromBase`
   cache-agreement lemmas.
-/

@[expose] public section

namespace BellaNova.Nova.Protocol.CompositionInternal

open BellaNova BellaNova.Nova BellaNova.Nova.Protocol OracleComp OracleSpec
open scoped ENNReal

/-! ### Section 1: Deterministic Prefix Suspension (`detPrefixRun`, `nthFreshQuery`) -/

def detPrefixRun {γ : Type} (pref : List NovaROAns) :
    OracleComp NovaROSpec γ → DetROState NovaROSpec.Domain NovaROAns NovaROSpec →
    Sum (γ × DetROState NovaROSpec.Domain NovaROAns NovaROSpec)
        (OracleComp NovaROSpec γ × DetROState NovaROSpec.Domain NovaROAns NovaROSpec)
  | .pure x, st => .inl (x, st)
  | .queryBind q k, st =>
      match st.1 q with
      | some v => detPrefixRun pref (k v) st
      | none =>
          if h : st.2.2.size < pref.length then
            let a := pref[st.2.2.size]'h
            let v := projNovaROAns q a
            let st' := (st.1.cacheQuery q v, Function.update st.2.1 q (some st.2.2.size), st.2.2.push a)
            detPrefixRun pref (k v) st'
          else
            .inr (.queryBind q k, st)

lemma detPrefixRun_pure {γ : Type} (pref : List NovaROAns) (x : γ)
    (st : DetROState NovaROSpec.Domain NovaROAns NovaROSpec) :
    detPrefixRun pref (pure x) st = .inl (x, st) := rfl

lemma detPrefixRun_queryBind {γ : Type} (pref : List NovaROAns)
    (q : NovaROSpec.Domain) (k : NovaROSpec.Range q → OracleComp NovaROSpec γ)
    (st : DetROState NovaROSpec.Domain NovaROAns NovaROSpec) :
    detPrefixRun pref (OracleComp.queryBind q k) st =
      match st.1 q with
      | some v => detPrefixRun pref (k v) st
      | none =>
          if h : st.2.2.size < pref.length then
            let a := pref[st.2.2.size]'h
            let v := projNovaROAns q a
            let st' := (st.1.cacheQuery q v, Function.update st.2.1 q (some st.2.2.size), st.2.2.push a)
            detPrefixRun pref (k v) st'
          else
            .inr (OracleComp.queryBind q k, st) := by
  conv_lhs => unfold detPrefixRun

lemma liftM_query_bind_eq_queryBind {γ : Type}
    (q : NovaROSpec.Domain) (k : NovaROSpec.Range q → OracleComp NovaROSpec γ) :
    (liftM (OracleSpec.query (spec := NovaROSpec) q) >>= k) = OracleComp.queryBind q k := rfl

lemma detPrefixRun_eq_detStepROTape {γ : Type} (pref tail : List NovaROAns)
    (oa : OracleComp NovaROSpec γ) (st : DetROState NovaROSpec.Domain NovaROAns NovaROSpec)
    (hSz : st.2.2.size ≤ pref.length) :
    match detPrefixRun pref oa st with
    | .inl res => ((simulateQ (detStepROTape projNovaROAns (pref ++ tail)) oa).run st).run = res
    | .inr (rem, stP) =>
        stP.2.2.size = pref.length ∧
        ((simulateQ (detStepROTape projNovaROAns (pref ++ tail)) oa).run st).run =
        ((simulateQ (detStepROTape projNovaROAns (pref ++ tail)) rem).run stP).run := by
  induction oa using OracleComp.inductionOn generalizing st with
  | pure x =>
      rw [detPrefixRun_pure]; rfl
  | query_bind q k ih =>
      rw [liftM_query_bind_eq_queryBind, detPrefixRun_queryBind]
      cases hC : st.1 q with
      | some v =>
          dsimp only
          have hStep : ((simulateQ (detStepROTape projNovaROAns (pref ++ tail))
              (OracleComp.queryBind q k)).run st).run =
              ((simulateQ (detStepROTape projNovaROAns (pref ++ tail)) (k v)).run st).run := by
            rw [← liftM_query_bind_eq_queryBind]
            simp [detStepROTape, hC]
          have hSub := ih v st hSz
          cases hD : detPrefixRun pref (k v) st with
          | inl res => rw [hD] at hSub; rw [hStep, hSub]
          | inr p => rw [hD] at hSub; exact ⟨hSub.1, hStep.trans hSub.2⟩
      | none =>
          dsimp only
          by_cases hLt : st.2.2.size < pref.length
          · rw [dite_eq_left hLt]
            have hGet : (pref ++ tail)[st.2.2.size]?.getD default = pref[st.2.2.size]'hLt := by
              rw [List.getElem?_append_left hLt, List.getElem?_eq_getElem hLt]; rfl
            have hStep : ((simulateQ (detStepROTape projNovaROAns (pref ++ tail))
                (OracleComp.queryBind q k)).run st).run =
                ((simulateQ (detStepROTape projNovaROAns (pref ++ tail)) (k (projNovaROAns q (pref[st.2.2.size]'hLt)))).run
                  (st.1.cacheQuery q (projNovaROAns q (pref[st.2.2.size]'hLt)),
                    Function.update st.2.1 q (some st.2.2.size), st.2.2.push (pref[st.2.2.size]'hLt))).run := by
              rw [← liftM_query_bind_eq_queryBind]
              simp [detStepROTape, hC, hGet]
            set st' : DetROState NovaROSpec.Domain NovaROAns NovaROSpec :=
              (st.1.cacheQuery q (projNovaROAns q (pref[st.2.2.size]'hLt)),
                Function.update st.2.1 q (some st.2.2.size), st.2.2.push (pref[st.2.2.size]'hLt))
            have hSub := ih (projNovaROAns q (pref[st.2.2.size]'hLt)) st' (by simp only [st', Array.size_push]; omega)
            cases hD : detPrefixRun pref _ _ with
            | inl res => rw [hD] at hSub; rw [hStep, hSub]
            | inr p => rw [hD] at hSub; exact ⟨hSub.1, hStep.trans hSub.2⟩
          · rw [dite_eq_right hLt]
            exact ⟨by omega, rfl⟩

lemma detPrefixRun_isQueryBoundP {γ : Type} (pref : List NovaROAns)
    (oa : OracleComp NovaROSpec γ) (st : DetROState NovaROSpec.Domain NovaROAns NovaROSpec)
    (R : Nat) (hQ : OracleComp.IsQueryBoundP oa (fun _ => True) R)
    (hSz : st.2.2.size ≤ pref.length) :
    match detPrefixRun pref oa st with
    | .inl _ => True
    | .inr (rem, stP) =>
        stP.2.2.size = pref.length ∧
        OracleComp.IsQueryBoundP rem (fun _ => True) (R - (pref.length - st.2.2.size)) := by
  induction oa using OracleComp.inductionOn generalizing st R with
  | pure x => rw [detPrefixRun_pure]; trivial
  | query_bind q k ih =>
      rw [isQueryBoundP_query_bind_iff_gen] at hQ
      rcases hQ with ⟨hRpos, hK⟩
      rw [liftM_query_bind_eq_queryBind, detPrefixRun_queryBind]
      cases hC : st.1 q with
      | some v =>
          dsimp only
          have hSub := ih v st (R - 1) (hK v) hSz
          cases hD : detPrefixRun pref (k v) st with
          | inl _ => trivial
          | inr p =>
              rw [hD] at hSub
              exact ⟨hSub.1, isQueryBoundP_mono_gen hSub.2 (by omega)⟩
      | none =>
          dsimp only
          by_cases hLt : st.2.2.size < pref.length
          · rw [dite_eq_left hLt]
            set st' : DetROState NovaROSpec.Domain NovaROAns NovaROSpec :=
              (st.1.cacheQuery q (projNovaROAns q (pref[st.2.2.size]'hLt)),
                Function.update st.2.1 q (some st.2.2.size), st.2.2.push (pref[st.2.2.size]'hLt))
            have hSub := ih (projNovaROAns q (pref[st.2.2.size]'hLt)) st' (R - 1) (hK _) (by simp only [st', Array.size_push]; omega)
            cases hD : detPrefixRun pref _ _ with
            | inl _ => trivial
            | inr p =>
                rw [hD] at hSub
                refine ⟨hSub.1, isQueryBoundP_mono_gen hSub.2 ?_⟩
                simp only [st', Array.size_push]; omega
          · rw [dite_eq_right hLt]
            refine ⟨by omega, ?_⟩
            have hEq : R - (pref.length - st.2.2.size) = R := by omega
            rw [hEq, ← liftM_query_bind_eq_queryBind, isQueryBoundP_query_bind_iff_gen]
            exact ⟨hRpos, hK⟩

lemma detPrefixRun_realized_eq {γ : Type} (pref : List NovaROAns)
    (oa : OracleComp NovaROSpec γ) (st : DetROState NovaROSpec.Domain NovaROAns NovaROSpec)
    (hR : st.2.2.toList = pref.take st.2.2.size) (hSz : st.2.2.size ≤ pref.length) :
    match detPrefixRun pref oa st with
    | .inl (_, stF) => stF.2.2.size ≤ pref.length ∧ stF.2.2.toList = pref.take stF.2.2.size
    | .inr (_, stP) => stP.2.2.size = pref.length ∧ stP.2.2.toList = pref := by
  induction oa using OracleComp.inductionOn generalizing st with
  | pure x =>
      rw [detPrefixRun_pure]; exact ⟨hSz, hR⟩
  | query_bind q k ih =>
      rw [liftM_query_bind_eq_queryBind, detPrefixRun_queryBind]
      cases hC : st.1 q with
      | some v => exact ih v st hR hSz
      | none =>
          by_cases hLt : st.2.2.size < pref.length
          · rw [dite_eq_left hLt]
            refine ih _ _ ?_ (by simp; omega)
            simp only [Array.toList_push, Array.size_push]
            rw [hR, ← List.take_concat_get' pref st.2.2.size hLt]
          · rw [dite_eq_right hLt]
            have hEq : st.2.2.size = pref.length := by omega
            refine ⟨hEq, ?_⟩
            rw [hR, hEq, List.take_length]

def nthFreshQuery {γ : Type} (oa : OracleComp NovaROSpec γ) (pref : List NovaROAns) :
    Option NovaROSpec.Domain :=
  match detPrefixRun pref oa (∅, fun _ => none, #[]) with
  | .inl _ => none
  | .inr (.queryBind q _, _) => some q
  | .inr (.pure _, _) => none

lemma detPrefixRun_inv {γ : Type} (pref : List NovaROAns) (oa0 oa : OracleComp NovaROSpec γ)
    (st : DetROState NovaROSpec.Domain NovaROAns NovaROSpec)
    (hSz : st.2.2.size ≤ pref.length)
    (hStep : ∀ m, st.2.2.size ≤ m → m ≤ pref.length →
      detPrefixRun (pref.take m) oa0 (∅, fun _ => none, #[]) = detPrefixRun (pref.take m) oa st)
    (hInv : ∀ q i, st.2.1 q = some i →
      i < st.2.2.size ∧ st.1 q ≠ none ∧ nthFreshQuery oa0 (pref.take i) = some q)
    (hDom : ∀ q, st.1 q ≠ none → ∃ i, st.2.1 q = some i) :
    let stP := match detPrefixRun pref oa st with | .inl (_, s) => s | .inr (_, s) => s
    stP.2.2.size ≤ pref.length ∧
    (∀ q i, stP.2.1 q = some i →
      i < stP.2.2.size ∧ stP.1 q ≠ none ∧ nthFreshQuery oa0 (pref.take i) = some q) ∧
    (∀ q, stP.1 q ≠ none → ∃ i, stP.2.1 q = some i) := by
  induction oa using OracleComp.inductionOn generalizing st with
  | pure x =>
      rw [detPrefixRun_pure]
      exact ⟨hSz, hInv, hDom⟩
  | query_bind q k ih =>
      rw [liftM_query_bind_eq_queryBind, detPrefixRun_queryBind]
      cases hC : st.1 q with
      | some v =>
          dsimp only
          refine ih v st hSz (fun m hm1 hm2 => ?_) hInv hDom
          rw [hStep m hm1 hm2, liftM_query_bind_eq_queryBind, detPrefixRun_queryBind, hC]
      | none =>
          dsimp only
          by_cases hLt : st.2.2.size < pref.length
          · rw [dite_eq_left hLt]
            have hNth : nthFreshQuery oa0 (pref.take st.2.2.size) = some q := by
              unfold nthFreshQuery
              rw [hStep st.2.2.size le_rfl hSz, liftM_query_bind_eq_queryBind, detPrefixRun_queryBind, hC]
              have hLenTk : (pref.take st.2.2.size).length = st.2.2.size := List.length_take_of_le hSz
              rw [dite_eq_right (by omega)]
            set st' : DetROState NovaROSpec.Domain NovaROAns NovaROSpec :=
              (st.1.cacheQuery q (projNovaROAns q (pref[st.2.2.size]'hLt)),
                Function.update st.2.1 q (some st.2.2.size), st.2.2.push (pref[st.2.2.size]'hLt))
            refine ih (projNovaROAns q (pref[st.2.2.size]'hLt)) st' (by simp only [st', Array.size_push]; omega)
              (fun m hm1 hm2 => ?_) ?_ ?_
            · rw [hStep m (by simp only [st', Array.size_push] at hm1; omega) hm2,
                liftM_query_bind_eq_queryBind, detPrefixRun_queryBind, hC]
              have hLenTk : (pref.take m).length = m := List.length_take_of_le hm2
              have hLtTk : st.2.2.size < (pref.take m).length := by
                simp only [st', Array.size_push] at hm1; omega
              rw [dite_eq_left hLtTk]
              have hGet : (pref.take m)[st.2.2.size]'hLtTk = pref[st.2.2.size]'hLt := List.getElem_take
              simp only [hGet, st']
            · intro q' i hq'
              by_cases hEq : q' = q
              · subst hEq
                simp only [st', Function.update_self, Option.some.injEq] at hq'
                subst hq'
                refine ⟨by simp only [st', Array.size_push]; omega, ?_, hNth⟩
                simp [st', OracleSpec.QueryCache.cacheQuery]
              · simp only [st', Function.update_of_ne hEq] at hq'
                rcases hInv q' i hq' with ⟨hi1, hi2, hi3⟩
                refine ⟨by simp only [st', Array.size_push]; omega, ?_, hi3⟩
                simp [st', OracleSpec.QueryCache.cacheQuery, Function.update_of_ne hEq, hi2]
            · intro q' hq'
              by_cases hEq : q' = q
              · subst hEq; exact ⟨st.2.2.size, by simp [st']⟩
              · simp only [st', OracleSpec.QueryCache.cacheQuery, OracleSpec.QueryCache.toFn_ofFn,
                  Function.update_of_ne hEq] at hq'
                rcases hDom q' hq' with ⟨i, hi⟩
                exact ⟨i, by simp [st', Function.update_of_ne hEq, hi]⟩
          · rw [dite_eq_right hLt]
            exact ⟨hSz, hInv, hDom⟩

lemma detPrefixRun_st_dom_nthFreshQuery {γ : Type} (pref : List NovaROAns)
    (oa : OracleComp NovaROSpec γ) :
    let stP := match detPrefixRun pref oa (∅, fun _ => none, #[]) with | .inl (_, s) => s | .inr (_, s) => s
    stP.2.2.size ≤ pref.length ∧
    (∀ q i, stP.2.1 q = some i → i < stP.2.2.size ∧ nthFreshQuery oa (pref.take i) = some q) ∧
    (∀ q, stP.1 q ≠ none → ∃ i < pref.length, stP.2.1 q = some i ∧ nthFreshQuery oa (pref.take i) = some q) := by
  have h := detPrefixRun_inv pref oa oa (∅, fun _ => none, #[]) (by simp)
    (fun _ _ _ => rfl) (fun _ _ h => by cases h) (fun _ h => by simp at h)
  refine ⟨h.1, fun q i hi => ⟨(h.2.1 q i hi).1, (h.2.1 q i hi).2.2⟩, fun q hq => ?_⟩
  rcases h.2.2 q hq with ⟨i, hi⟩
  rcases h.2.1 q i hi with ⟨hiLt, _, hNth⟩
  exact ⟨i, by omega, hi, hNth⟩

lemma detStepROTape_fresh_births_ge {γ : Type} (tape : List NovaROAns)
    (oa : OracleComp NovaROSpec γ) (st : DetROState NovaROSpec.Domain NovaROAns NovaROSpec) :
    ∀ q i,
      ((((simulateQ (detStepROTape projNovaROAns tape) oa).run st).run).2.2.1 q = some i) →
      st.2.1 q = some i ∨ st.2.2.size ≤ i := by
  induction oa using OracleComp.inductionOn generalizing st with
  | pure x =>
      intro q i hi; exact Or.inl hi
  | query_bind q0 k ih =>
      intro q i hi
      simp only [simulateQ_query_bind_apply, StateT.run_bind, Id.run_bind] at hi
      cases hC : st.1 q0 with
      | some v =>
          have hS : ((detStepROTape projNovaROAns tape q0).run st).run = (v, st) := by
            simp [detStepROTape, hC]
          rw [hS] at hi
          exact ih v st q i hi
      | none =>
          set a := tape[st.2.2.size]?.getD default
          set st' : DetROState NovaROSpec.Domain NovaROAns NovaROSpec :=
            (st.1.cacheQuery q0 (projNovaROAns q0 a),
              Function.update st.2.1 q0 (some st.2.2.size), st.2.2.push a)
          have hS : ((detStepROTape projNovaROAns tape q0).run st).run = (projNovaROAns q0 a, st') := by
            simp [detStepROTape, hC, a, st']
          rw [hS] at hi
          rcases ih (projNovaROAns q0 a) st' q i hi with h1 | h2
          · by_cases hEq : q = q0
            · subst hEq
              simp only [st', Function.update_self, Option.some.injEq] at h1
              exact Or.inr (by omega)
            · simp only [st', Function.update_of_ne hEq] at h1
              exact Or.inl h1
          · exact Or.inr (by simp only [st', Array.size_push] at h2; omega)

lemma detStepROTape_births_nthFreshQuery {γ : Type} (tape : List NovaROAns)
    (oa : OracleComp NovaROSpec γ) :
    ∀ q i, ((((simulateQ (detStepROTape projNovaROAns tape) oa).run (∅, fun _ => none, #[])).run).2.2.1 q = some i) →
      i < tape.length → nthFreshQuery oa (tape.take i) = some q := by
  intro q i hBirth hiLt
  have hEq := detPrefixRun_eq_detStepROTape tape [] oa (∅, fun _ => none, #[]) (by simp)
  have hInv := detPrefixRun_st_dom_nthFreshQuery tape oa
  simp only [List.append_nil] at hEq
  cases hD : detPrefixRun tape oa (∅, fun _ => none, #[]) with
  | inl res =>
      rw [hD] at hEq hInv
      rw [hEq] at hBirth
      exact (hInv.2.1 q i hBirth).2
  | inr p =>
      rcases p with ⟨rem, stP⟩
      rw [hD] at hEq hInv
      rw [hEq.2] at hBirth
      rcases detStepROTape_fresh_births_ge tape rem stP q i hBirth with hOld | hGe
      · exact (hInv.2.1 q i hOld).2
      · omega

/-! ### Section 2: Pre-Filled Lazy RO (`lazyPrefillROImpl`) -/

def lazyPrefillROImpl (prefill : NovaROSpec.Domain → Option NovaROAns) :
    QueryImpl NovaROSpec (StateT (DetROState NovaROSpec.Domain NovaROAns NovaROSpec) ProbComp) :=
  ⟨fun q => do
    let (cache, births, realized) ← get
    match cache q with
    | some v => pure v
    | none =>
        let a ← match prefill q with
          | some a0 => pure a0
          | none => ($ᵗ NovaROAns : ProbComp NovaROAns)
        let idx := realized.size
        let v := projNovaROAns q a
        set (cache.cacheQuery q v, Function.update births q (some idx), realized.push a)
        pure v⟩

lemma lazyPrefillROImpl_none_eq_sampleTape {γ : Type} (pref : List NovaROAns)
    (oa : OracleComp NovaROSpec γ) (st : DetROState NovaROSpec.Domain NovaROAns NovaROSpec)
    (rem : Nat) (hQ : OracleComp.IsQueryBoundP oa (fun _ => True) rem)
    (hGe : pref.length ≤ st.2.2.size) :
    (simulateQ (lazyPrefillROImpl (fun _ => none)) oa).run st =ᵈ
      (fun tail => ((simulateQ (detStepROTape projNovaROAns (pref ++ tail)) oa).run st).run) <$>
        sampleTape NovaROAns (st.2.2.size - pref.length + rem) := by
  induction oa using OracleComp.inductionOn generalizing st rem with
  | pure x =>
      simp only [simulateQ_pure, StateT.run_pure, Id.run_pure]
      rw [map_eq_bind_pure_comp]
      exact (EvalDistEq.bind_const (sampleTape NovaROAns (st.2.2.size - pref.length + rem)) (pure (x, st))).symm
  | query_bind q k ih =>
      rw [isQueryBoundP_query_bind_iff_gen] at hQ
      rcases hQ with ⟨hPos, hK⟩
      cases hC : st.1 q with
      | some v =>
          have hTapeEq : ∀ tail : List NovaROAns,
              ((simulateQ (detStepROTape projNovaROAns (pref ++ tail))
                (liftM (OracleSpec.query q) >>= k)).run st).run =
              ((simulateQ (detStepROTape projNovaROAns (pref ++ tail)) (k v)).run st).run := fun tail => by
            simp [detStepROTape, hC]
          simp_rw [hTapeEq]
          simp only [simulateQ_query_bind_apply, StateT.run_bind]
          have hL : (lazyPrefillROImpl (fun _ => none) q).run st = pure (v, st) := by
            simp [lazyPrefillROImpl, hC]
          rw [hL, pure_bind]
          have hIH := ih v st (rem - 1) (hK v) hGe
          have hSplit : st.2.2.size - pref.length + rem = (st.2.2.size - pref.length + (rem - 1)) + 1 := by omega
          rw [hSplit]
          refine hIH.trans ?_
          have hDrop : sampleTape NovaROAns ((st.2.2.size - pref.length + (rem - 1)) + 1) =ᵈ
              (do let tl ← sampleTape NovaROAns (st.2.2.size - pref.length + (rem - 1))
                  let extra ← sampleTape NovaROAns 1
                  pure (tl ++ extra)) := sampleTape_add NovaROAns _ 1
          have hMapDrop : (fun tail => ((simulateQ (detStepROTape projNovaROAns (pref ++ tail)) (k v)).run st).run) <$>
              sampleTape NovaROAns ((st.2.2.size - pref.length + (rem - 1)) + 1) =ᵈ
              (do let tl ← sampleTape NovaROAns (st.2.2.size - pref.length + (rem - 1))
                  let extra ← sampleTape NovaROAns 1
                  pure (((simulateQ (detStepROTape projNovaROAns (pref ++ (tl ++ extra))) (k v)).run st).run)) := by
            rw [map_eq_bind_pure_comp]
            refine (EvalDistEq.bind_left hDrop _).trans ?_
            simp only [bind_assoc, pure_bind]; rfl
          refine (EvalDistEq.trans ?_ hMapDrop.symm)
          have hAgree : ∀ (tl extra : List NovaROAns), tl.length = st.2.2.size - pref.length + (rem - 1) →
              ((simulateQ (detStepROTape projNovaROAns (pref ++ (tl ++ extra))) (k v)).run st).run =
              ((simulateQ (detStepROTape projNovaROAns (pref ++ tl)) (k v)).run st).run := by
            intro tl extra htlLen
            have h1 := detStepROPop_eq_detStepROTape projNovaROAns pref (k v) (rem - 1) (hK v)
              st.1 st.2.1 st.2.2 (tl ++ extra) ((tl ++ extra).drop (st.2.2.size - pref.length)) rfl
              (by simp [htlLen]; omega)
            have h2 := detStepROPop_eq_detStepROTape projNovaROAns pref (k v) (rem - 1) (hK v)
              st.1 st.2.1 st.2.2 tl (tl.drop (st.2.2.size - pref.length)) rfl
              (by simp [htlLen])
            have hPop : ∀ (t1 t2 : List NovaROAns) (oa' : OracleComp NovaROSpec γ) (r' : Nat)
                (hQ' : OracleComp.IsQueryBoundP oa' (fun _ => True) r') (s' : DetROState NovaROSpec.Domain NovaROAns NovaROSpec),
                r' ≤ t1.length →
                (((simulateQ (detStepROPop projNovaROAns pref) oa').run (s', t1 ++ t2)).run).1 =
                (((simulateQ (detStepROPop projNovaROAns pref) oa').run (s', t1)).run).1 ∧
                (((simulateQ (detStepROPop projNovaROAns pref) oa').run (s', t1 ++ t2)).run).2.1 =
                (((simulateQ (detStepROPop projNovaROAns pref) oa').run (s', t1)).run).2.1 := by
              intro t1 t2 oa'
              induction oa' using OracleComp.inductionOn generalizing t1 with
              | pure y => intro _ _ _ _; exact ⟨rfl, rfl⟩
              | query_bind q' k' ih' =>
                  intro r' hQ' s' hr'
                  rw [isQueryBoundP_query_bind_iff_gen] at hQ'
                  simp only [simulateQ_query_bind_apply, StateT.run_bind, Id.run_bind]
                  cases hC' : s'.1 q' with
                  | some v' =>
                      have e1 : (((detStepROPop projNovaROAns pref q').run (s', t1 ++ t2)).run) = (v', (s', t1 ++ t2)) := by
                        simp [detStepROPop, hC']
                      have e2 : (((detStepROPop projNovaROAns pref q').run (s', t1)).run) = (v', (s', t1)) := by
                        simp [detStepROPop, hC']
                      rw [e1, e2]; exact ih' v' t1 (r' - 1) (hQ'.2 v') s' (by omega)
                  | none =>
                      by_cases hLt' : s'.2.2.size < pref.length
                      · have e1 : (((detStepROPop projNovaROAns pref q').run (s', t1 ++ t2)).run) =
                            (projNovaROAns q' (pref[s'.2.2.size]'hLt'),
                              ((s'.1.cacheQuery q' (projNovaROAns q' (pref[s'.2.2.size]'hLt')),
                                Function.update s'.2.1 q' (some s'.2.2.size), s'.2.2.push (pref[s'.2.2.size]'hLt')), t1 ++ t2)) := by
                          simp [detStepROPop, hC', hLt']
                        have e2 : (((detStepROPop projNovaROAns pref q').run (s', t1)).run) =
                            (projNovaROAns q' (pref[s'.2.2.size]'hLt'),
                              ((s'.1.cacheQuery q' (projNovaROAns q' (pref[s'.2.2.size]'hLt')),
                                Function.update s'.2.1 q' (some s'.2.2.size), s'.2.2.push (pref[s'.2.2.size]'hLt')), t1)) := by
                          simp [detStepROPop, hC', hLt']
                        rw [e1, e2]; exact ih' _ t1 (r' - 1) (hQ'.2 _) _ (by omega)
                      · cases t1 with
                        | nil => simp at hr'; omega
                        | cons a1 rest1 =>
                            have e1 : (((detStepROPop projNovaROAns pref q').run (s', (a1 :: rest1) ++ t2)).run) =
                                (projNovaROAns q' a1,
                                  ((s'.1.cacheQuery q' (projNovaROAns q' a1),
                                    Function.update s'.2.1 q' (some s'.2.2.size), s'.2.2.push a1), rest1 ++ t2)) := by
                              simp [detStepROPop, hC', hLt']
                            have e2 : (((detStepROPop projNovaROAns pref q').run (s', a1 :: rest1)).run) =
                                (projNovaROAns q' a1,
                                  ((s'.1.cacheQuery q' (projNovaROAns q' a1),
                                    Function.update s'.2.1 q' (some s'.2.2.size), s'.2.2.push a1), rest1)) := by
                              simp [detStepROPop, hC', hLt']
                            rw [e1, e2]; exact ih' _ rest1 (r' - 1) (hQ'.2 _) _ (by simp at hr'; omega)
            rw [← h1, ← h2]
            have hDropApp : (tl ++ extra).drop (st.2.2.size - pref.length) =
                tl.drop (st.2.2.size - pref.length) ++ extra := by
              rw [List.drop_append_of_le_length (by omega)]
            rw [hDropApp]
            have hp := hPop (tl.drop (st.2.2.size - pref.length)) extra (k v) (rem - 1) (hK v) st (by simp [htlLen])
            exact Prod.ext hp.1 hp.2
          rw [map_eq_bind_pure_comp]
          refine EvalDistEq.bind_congr_of_support _ fun tl htl => ?_
          have htlLen := sampleTape_length NovaROAns _ htl
          simp_rw [hAgree tl _ htlLen]
          exact (EvalDistEq.bind_const (sampleTape NovaROAns 1) _).symm
      | none =>
          simp only [simulateQ_query_bind_apply, StateT.run_bind]
          have hL : (lazyPrefillROImpl (fun _ => none) q).run st =
              (do let a ← ($ᵗ NovaROAns : ProbComp NovaROAns)
                  pure (projNovaROAns q a,
                    (st.1.cacheQuery q (projNovaROAns q a),
                      Function.update st.2.1 q (some st.2.2.size), st.2.2.push a))) := by
            simp [lazyPrefillROImpl, hC]
          rw [hL, bind_assoc]
          set d := st.2.2.size - pref.length
          have hSplit : d + rem = d + (1 + (rem - 1)) := by omega
          have hTapeSplit : sampleTape NovaROAns (d + rem) =ᵈ
              (do let t0 ← sampleTape NovaROAns d
                  let a ← ($ᵗ NovaROAns : ProbComp NovaROAns)
                  let t1 ← sampleTape NovaROAns (rem - 1)
                  pure (t0 ++ a :: t1)) := by
            rw [hSplit]
            refine (sampleTape_add NovaROAns d (1 + (rem - 1))).trans ?_
            refine EvalDistEq.bind_right _ fun t0 => ?_
            refine (EvalDistEq.bind_left (sampleTape_add NovaROAns 1 (rem - 1)) _).trans ?_
            dsimp only [sampleTape]
            simp only [bind_assoc, pure_bind, List.cons_append, List.nil_append]
            rfl
          have hRhs : (fun tail => ((simulateQ (detStepROTape projNovaROAns (pref ++ tail))
                (liftM (OracleSpec.query q) >>= k)).run st).run) <$> sampleTape NovaROAns (d + rem) =ᵈ
              (do let a ← ($ᵗ NovaROAns : ProbComp NovaROAns)
                  let t0 ← sampleTape NovaROAns d
                  let t1 ← sampleTape NovaROAns (rem - 1)
                  pure (((simulateQ (detStepROTape projNovaROAns (pref ++ (t0 ++ a :: t1)))
                    (liftM (OracleSpec.query q) >>= k)).run st).run)) := by
            rw [map_eq_bind_pure_comp]
            refine (EvalDistEq.bind_left hTapeSplit _).trans ?_
            simp only [bind_assoc, pure_bind]
            exact OracleComp.EvalDistEq.bind_bind_swap _ _ _
          refine EvalDistEq.trans ?_ hRhs.symm
          refine EvalDistEq.bind_right _ fun a => ?_
          simp only [pure_bind]
          set st' : DetROState NovaROSpec.Domain NovaROAns NovaROSpec :=
            (st.1.cacheQuery q (projNovaROAns q a),
              Function.update st.2.1 q (some st.2.2.size), st.2.2.push a)
          have hIH := ih (projNovaROAns q a) st' (rem - 1) (hK _) (by simp [st']; omega)
          have hSz' : st'.2.2.size - pref.length + (rem - 1) = d + 1 + (rem - 1) := by
            simp [st', d]; omega
          rw [hSz'] at hIH
          have hIH' : (simulateQ (lazyPrefillROImpl (fun _ => none)) (k (projNovaROAns q a))).run st' =ᵈ
              (do let t0 ← sampleTape NovaROAns d
                  let aDummy ← ($ᵗ NovaROAns : ProbComp NovaROAns)
                  let t1 ← sampleTape NovaROAns (rem - 1)
                  pure (((simulateQ (detStepROTape projNovaROAns (pref ++ (t0 ++ aDummy :: t1)))
                    (k (projNovaROAns q a))).run st').run)) := by
            refine hIH.trans ?_
            rw [map_eq_bind_pure_comp]
            have hS2 : sampleTape NovaROAns (d + 1 + (rem - 1)) =ᵈ
                (do let t0 ← sampleTape NovaROAns d
                    let aDummy ← ($ᵗ NovaROAns : ProbComp NovaROAns)
                    let t1 ← sampleTape NovaROAns (rem - 1)
                    pure (t0 ++ aDummy :: t1)) := by
              rw [add_assoc]
              refine (sampleTape_add NovaROAns d (1 + (rem - 1))).trans ?_
              refine EvalDistEq.bind_right _ fun t0 => ?_
              refine (EvalDistEq.bind_left (sampleTape_add NovaROAns 1 (rem - 1)) _).trans ?_
              dsimp only [sampleTape]
              simp only [bind_assoc, pure_bind, List.cons_append, List.nil_append]
              rfl
            refine (EvalDistEq.bind_left hS2 _).trans ?_
            simp only [bind_assoc, pure_bind]; rfl
          refine hIH'.trans ?_
          refine EvalDistEq.bind_congr_of_support _ fun t0 ht0 => ?_
          have ht0Len : t0.length = d := sampleTape_length NovaROAns d ht0
          have hEqRun : ∀ (aDummy : NovaROAns) (t1 : List NovaROAns), t1.length = rem - 1 →
              ((simulateQ (detStepROTape projNovaROAns (pref ++ (t0 ++ aDummy :: t1)))
                (k (projNovaROAns q a))).run st').run =
              ((simulateQ (detStepROTape projNovaROAns (pref ++ (t0 ++ a :: t1)))
                (liftM (OracleSpec.query q) >>= k)).run st).run := by
            intro aDummy t1 ht1Len
            have hGetA : (pref ++ (t0 ++ a :: t1))[st.2.2.size]?.getD default = a := by
              rw [List.getElem?_append_right hGe, List.getElem?_append_right (by omega), ht0Len, Nat.sub_self]
              rfl
            have hStep : ((simulateQ (detStepROTape projNovaROAns (pref ++ (t0 ++ a :: t1)))
                (liftM (OracleSpec.query q) >>= k)).run st).run =
                ((simulateQ (detStepROTape projNovaROAns (pref ++ (t0 ++ a :: t1)))
                  (k (projNovaROAns q a))).run st').run := by
              simp [detStepROTape, hC, hGetA, st']
            rw [hStep]
            have h1 := detStepROPop_eq_detStepROTape projNovaROAns pref (k (projNovaROAns q a)) (rem - 1) (hK _)
              st'.1 st'.2.1 st'.2.2 (t0 ++ aDummy :: t1) t1
              (by
                have hSub : st'.2.2.size - pref.length = d + 1 := by
                  simp only [st', Array.size_push, d]; omega
                rw [hSub, List.drop_append, List.drop_eq_nil_of_le (by omega), List.nil_append,
                  show d + 1 - t0.length = 1 by omega]
                rfl)
              (by omega)
            have h2 := detStepROPop_eq_detStepROTape projNovaROAns pref (k (projNovaROAns q a)) (rem - 1) (hK _)
              st'.1 st'.2.1 st'.2.2 (t0 ++ a :: t1) t1
              (by
                have hSub : st'.2.2.size - pref.length = d + 1 := by
                  simp only [st', Array.size_push, d]; omega
                rw [hSub, List.drop_append, List.drop_eq_nil_of_le (by omega), List.nil_append,
                  show d + 1 - t0.length = 1 by omega]
                rfl)
              (by omega)
            rw [← h1, ← h2]
          refine EvalDistEq.trans (EvalDistEq.bind_right _ fun aDummy =>
            EvalDistEq.bind_congr_of_support _ fun t1 ht1 => by
              rw [hEqRun aDummy t1 (sampleTape_length NovaROAns _ ht1)]) ?_
          exact EvalDistEq.bind_const ($ᵗ NovaROAns : ProbComp NovaROAns) _

lemma lazyPrefillROImpl_prefill_one {γ : Type}
    (prefill : NovaROSpec.Domain → Option NovaROAns)
    (q₀ : NovaROSpec.Domain) (hqP : prefill q₀ = none)
    (oa : OracleComp NovaROSpec γ) (st : DetROState NovaROSpec.Domain NovaROAns NovaROSpec)
    (hqC : st.1 q₀ = none) :
    (do let a₀ ← ($ᵗ NovaROAns : ProbComp NovaROAns)
        (simulateQ (lazyPrefillROImpl (Function.update prefill q₀ (some a₀))) oa).run st) =ᵈ
      (simulateQ (lazyPrefillROImpl prefill) oa).run st := by
  induction oa using OracleComp.inductionOn generalizing st with
  | pure x =>
      simp only [simulateQ_pure, StateT.run_pure]
      exact EvalDistEq.bind_const ($ᵗ NovaROAns : ProbComp NovaROAns) (pure (x, st))
  | query_bind q k ih =>
      simp only [simulateQ_query_bind_apply, StateT.run_bind]
      by_cases hEq : q = q₀
      · subst hEq
        have hL : ∀ a₀ : NovaROAns,
            ((lazyPrefillROImpl (Function.update prefill q (some a₀)) q).run st) =
            pure (projNovaROAns q a₀,
              (st.1.cacheQuery q (projNovaROAns q a₀),
                Function.update st.2.1 q (some st.2.2.size), st.2.2.push a₀)) := fun a₀ => by
          simp [lazyPrefillROImpl, hqC]
        have hR : (lazyPrefillROImpl prefill q).run st =
            (do let a₀ ← ($ᵗ NovaROAns : ProbComp NovaROAns)
                pure (projNovaROAns q a₀,
                  (st.1.cacheQuery q (projNovaROAns q a₀),
                    Function.update st.2.1 q (some st.2.2.size), st.2.2.push a₀))) := by
          simp [lazyPrefillROImpl, hqC, hqP]
        rw [hR, bind_assoc]
        refine EvalDistEq.bind_right _ fun a₀ => ?_
        rw [hL a₀, pure_bind, pure_bind]
        set st' : DetROState NovaROSpec.Domain NovaROAns NovaROSpec :=
          (st.1.cacheQuery q (projNovaROAns q a₀),
            Function.update st.2.1 q (some st.2.2.size), st.2.2.push a₀)
        have hIgn : ∀ {δ : Type} (c : OracleComp NovaROSpec δ)
            (s : DetROState NovaROSpec.Domain NovaROAns NovaROSpec),
            s.1 q ≠ none →
            (simulateQ (lazyPrefillROImpl (Function.update prefill q (some a₀))) c).run s =
            (simulateQ (lazyPrefillROImpl prefill) c).run s := by
          intro δ c
          induction c using OracleComp.inductionOn with
          | pure y => intro _ _; rfl
          | query_bind q' k' ih' =>
              intro s hs
              simp only [simulateQ_query_bind_apply, StateT.run_bind]
              by_cases hq' : q' = q
              · subst hq'
                cases hCs : s.1 q' with
                | none => exact absurd hCs hs
                | some v' =>
                    have e1 : (lazyPrefillROImpl (Function.update prefill q' (some a₀)) q').run s = pure (v', s) := by
                      simp [lazyPrefillROImpl, hCs]
                    have e2 : (lazyPrefillROImpl prefill q').run s = pure (v', s) := by
                      simp [lazyPrefillROImpl, hCs]
                    rw [e1, e2, pure_bind, pure_bind]
                    exact ih' v' s hs
              · have hUpd : Function.update prefill q (some a₀) q' = prefill q' :=
                  Function.update_of_ne hq' _ _
                have eQ : (lazyPrefillROImpl (Function.update prefill q (some a₀)) q').run s =
                    (lazyPrefillROImpl prefill q').run s := by
                  simp [lazyPrefillROImpl, hUpd]
                rw [eQ]
                cases hCs : s.1 q' with
                | some v' =>
                    simp only [lazyPrefillROImpl, hCs, StateT.run_bind, StateT.run_get, StateT.run_pure, pure_bind]
                    exact ih' v' s hs
                | none =>
                    cases hP' : prefill q' with
                    | some a' =>
                        simp only [lazyPrefillROImpl, hCs, hP', StateT.run_bind, StateT.run_get, StateT.run_set,
                          StateT.run_pure, pure_bind]
                        refine ih' _ _ ?_
                        simp [OracleSpec.QueryCache.cacheQuery, Function.update_of_ne (Ne.symm hq'), hs]
                    | none =>
                        simp only [lazyPrefillROImpl, hCs, hP', StateT.run_bind, StateT.run_get, StateT.run_set,
                          StateT.run_pure, bind_assoc, pure_bind]
                        congr 1; funext a'
                        refine ih' _ _ ?_
                        simp [OracleSpec.QueryCache.cacheQuery, Function.update_of_ne (Ne.symm hq'), hs]
        rw [hIgn (k (projNovaROAns q a₀)) st' (by simp [st', OracleSpec.QueryCache.cacheQuery])]
      · cases hC : st.1 q with
        | some v =>
            have hL : ∀ a₀ : NovaROAns,
                (lazyPrefillROImpl (Function.update prefill q₀ (some a₀)) q).run st = pure (v, st) := fun a₀ => by
              simp [lazyPrefillROImpl, hC]
            have hR : (lazyPrefillROImpl prefill q).run st = pure (v, st) := by
              simp [lazyPrefillROImpl, hC]
            simp_rw [hL, hR, pure_bind]
            exact ih v st hqC
        | none =>
            have hUpd' : ∀ a₀, Function.update prefill q₀ (some a₀) q = prefill q := fun a₀ =>
              Function.update_of_ne hEq _ _
            cases hP : prefill q with
            | some a1 =>
                have hL : ∀ a₀, (lazyPrefillROImpl (Function.update prefill q₀ (some a₀)) q).run st =
                    pure (projNovaROAns q a1,
                      (st.1.cacheQuery q (projNovaROAns q a1),
                        Function.update st.2.1 q (some st.2.2.size), st.2.2.push a1)) := fun a₀ => by
                  simp [lazyPrefillROImpl, hC, hUpd' a₀, hP]
                have hR : (lazyPrefillROImpl prefill q).run st =
                    pure (projNovaROAns q a1,
                      (st.1.cacheQuery q (projNovaROAns q a1),
                        Function.update st.2.1 q (some st.2.2.size), st.2.2.push a1)) := by
                  simp [lazyPrefillROImpl, hC, hP]
                simp_rw [hL, hR, pure_bind]
                exact ih _ _ (by simp [OracleSpec.QueryCache.cacheQuery, Function.update_of_ne (Ne.symm hEq), hqC])
            | none =>
                have hL : ∀ a₀, (lazyPrefillROImpl (Function.update prefill q₀ (some a₀)) q).run st =
                    (do let a1 ← ($ᵗ NovaROAns : ProbComp NovaROAns)
                        pure (projNovaROAns q a1,
                          (st.1.cacheQuery q (projNovaROAns q a1),
                            Function.update st.2.1 q (some st.2.2.size), st.2.2.push a1))) := fun a₀ => by
                  simp [lazyPrefillROImpl, hC, hUpd' a₀, hP]
                have hR : (lazyPrefillROImpl prefill q).run st =
                    (do let a1 ← ($ᵗ NovaROAns : ProbComp NovaROAns)
                        pure (projNovaROAns q a1,
                          (st.1.cacheQuery q (projNovaROAns q a1),
                            Function.update st.2.1 q (some st.2.2.size), st.2.2.push a1))) := by
                  simp [lazyPrefillROImpl, hC, hP]
                simp_rw [hL, hR, bind_assoc, pure_bind]
                refine (OracleComp.EvalDistEq.bind_bind_swap _ _ _).trans ?_
                refine EvalDistEq.bind_right _ fun a1 => ?_
                exact ih _ _ (by simp [OracleSpec.QueryCache.cacheQuery, Function.update_of_ne (Ne.symm hEq), hqC])

def insertPrefillKeys (base : NovaROSpec.Domain → Option NovaROAns) :
    List NovaROSpec.Domain → List NovaROAns → (NovaROSpec.Domain → Option NovaROAns)
  | [], _ => base
  | _, [] => base
  | q :: qs, a :: ansList => Function.update (insertPrefillKeys base qs ansList) q (some a)

lemma insertPrefillKeys_mem {base : NovaROSpec.Domain → Option NovaROAns}
    {qs : List NovaROSpec.Domain} {ansList : List NovaROAns}
    (hNd : qs.Nodup) (hLen : ansList.length = qs.length)
    (i : Nat) (hi : i < qs.length) :
    insertPrefillKeys base qs ansList (qs[i]'hi) = some (ansList[i]'(by omega)) := by
  induction qs generalizing ansList i with
  | nil => simp at hi
  | cons q rest ih =>
      cases ansList with
      | nil => simp at hLen
      | cons a restA =>
          rcases List.nodup_cons.mp hNd with ⟨hNotMem, hNdRest⟩
          cases i with
          | zero => simp [insertPrefillKeys]
          | succ j =>
              have hNe : rest[j]'(by simpa using hi) ≠ q := fun h => hNotMem (h ▸ List.getElem_mem _)
              simp only [List.getElem_cons_succ, insertPrefillKeys, Function.update_of_ne hNe]
              exact ih hNdRest (by simpa using hLen) j (by simpa using hi)

lemma insertPrefillKeys_not_mem {base : NovaROSpec.Domain → Option NovaROAns}
    {qs : List NovaROSpec.Domain} {ansList : List NovaROAns}
    {q : NovaROSpec.Domain} (hNot : q ∉ qs) :
    insertPrefillKeys base qs ansList q = base q := by
  induction qs generalizing ansList with
  | nil => rfl
  | cons q0 rest ih =>
      cases ansList with
      | nil => rfl
      | cons a restA =>
          have hNe : q ≠ q0 := fun h => hNot (h ▸ List.mem_cons_self ..)
          have hNotR : q ∉ rest := fun h => hNot (List.mem_cons_of_mem _ h)
          simp [insertPrefillKeys, Function.update_of_ne hNe, ih hNotR]

lemma lazyPrefillROImpl_prefill_list {γ : Type}
    (prefill : NovaROSpec.Domain → Option NovaROAns)
    (qs : List NovaROSpec.Domain) (hNd : qs.Nodup)
    (hP : ∀ q ∈ qs, prefill q = none)
    (oa : OracleComp NovaROSpec γ) (st : DetROState NovaROSpec.Domain NovaROAns NovaROSpec)
    (hC : ∀ q ∈ qs, st.1 q = none) :
    (do let vals ← sampleTape NovaROAns qs.length
        (simulateQ (lazyPrefillROImpl (insertPrefillKeys prefill qs vals)) oa).run st) =ᵈ
      (simulateQ (lazyPrefillROImpl prefill) oa).run st := by
  induction qs generalizing prefill with
  | nil =>
      simp only [List.length_nil, sampleTape, pure_bind, insertPrefillKeys]; rfl
  | cons q rest ih =>
      rcases List.nodup_cons.mp hNd with ⟨hNotMem, hNdRest⟩
      have hSplit : sampleTape NovaROAns (q :: rest).length =ᵈ
          (do let a ← ($ᵗ NovaROAns : ProbComp NovaROAns)
              let restVals ← sampleTape NovaROAns rest.length
              pure (a :: restVals)) := by
        have h1 : (q :: rest).length = 1 + rest.length := by simp [Nat.add_comm]
        rw [h1]
        refine (sampleTape_add NovaROAns 1 rest.length).trans ?_
        dsimp only [sampleTape]
        simp only [bind_assoc, pure_bind, List.cons_append, List.nil_append]; rfl
      refine (EvalDistEq.bind_left hSplit _).trans ?_
      simp only [bind_assoc, pure_bind, insertPrefillKeys]
      refine (OracleComp.EvalDistEq.bind_bind_swap _ _ _).trans ?_
      refine EvalDistEq.trans (EvalDistEq.bind_right _ fun restVals =>
        lazyPrefillROImpl_prefill_one (insertPrefillKeys prefill rest restVals) q
          (by rw [insertPrefillKeys_not_mem hNotMem]; exact hP q (List.mem_cons_self ..))
          oa st (hC q (List.mem_cons_self ..))) ?_
      exact ih prefill hNdRest (fun q' hq' => hP q' (List.mem_cons_of_mem _ hq'))
        (fun q' hq' => hC q' (List.mem_cons_of_mem _ hq'))

lemma lazyPrefillROImpl_support_agrees {γ : Type}
    (prefill : NovaROSpec.Domain → Option NovaROAns)
    (oa : OracleComp NovaROSpec γ) (st : DetROState NovaROSpec.Domain NovaROAns NovaROSpec)
    (hInv : ∀ q a, prefill q = some a → st.1 q = none ∨ st.1 q = some (projNovaROAns q a))
    {res : γ × DetROState NovaROSpec.Domain NovaROAns NovaROSpec}
    (hMem : res ∈ support ((simulateQ (lazyPrefillROImpl prefill) oa).run st)) :
    (∀ q v, st.1 q = some v → res.2.1 q = some v) ∧
    (∀ q a, prefill q = some a → res.2.1 q = none ∨ res.2.1 q = some (projNovaROAns q a)) := by
  induction oa using OracleComp.inductionOn generalizing st with
  | pure x =>
      simp only [simulateQ_pure, StateT.run_pure, support_pure, Set.mem_singleton_iff] at hMem
      subst hMem
      exact ⟨fun _ _ h => h, hInv⟩
  | query_bind q k ih =>
      simp only [simulateQ_query_bind_apply, StateT.run_bind, mem_support_bind_iff] at hMem
      rcases hMem with ⟨⟨v, st1⟩, hStep, hRest⟩
      dsimp only at hRest
      cases hC : st.1 q with
      | some v0 =>
          have hS : (lazyPrefillROImpl prefill q).run st = pure (v0, st) := by
            simp [lazyPrefillROImpl, hC]
          rw [hS, support_pure, Set.mem_singleton_iff] at hStep
          injection hStep with hv hst
          rw [hv, hst] at hRest
          exact ih v0 st hInv hRest
      | none =>
          cases hP : prefill q with
          | some a0 =>
              have hS : (lazyPrefillROImpl prefill q).run st =
                  pure (projNovaROAns q a0,
                    (st.1.cacheQuery q (projNovaROAns q a0),
                      Function.update st.2.1 q (some st.2.2.size), st.2.2.push a0)) := by
                simp [lazyPrefillROImpl, hC, hP]
              rw [hS, support_pure, Set.mem_singleton_iff] at hStep
              injection hStep with hv hst
              rw [hv, hst] at hRest
              have hInv1 : ∀ q' a', prefill q' = some a' →
                  (st.1.cacheQuery q (projNovaROAns q a0)) q' = none ∨
                  (st.1.cacheQuery q (projNovaROAns q a0)) q' = some (projNovaROAns q' a') := by
                intro q' a' hq'
                by_cases hEq : q' = q
                · subst hEq; rw [hP] at hq'; injection hq' with ha; subst ha
                  exact Or.inr (by simp [OracleSpec.QueryCache.cacheQuery])
                · simp only [OracleSpec.QueryCache.cacheQuery, OracleSpec.QueryCache.toFn_ofFn,
                    Function.update_of_ne hEq]
                  exact hInv q' a' hq'
              have hRes := ih _ _ hInv1 hRest
              refine ⟨fun q' v' hq' => hRes.1 q' v' ?_, hRes.2⟩
              have hNe : q' ≠ q := fun h => by subst h; rw [hC] at hq'; cases hq'
              simp [OracleSpec.QueryCache.cacheQuery, Function.update_of_ne hNe, hq']
          | none =>
              have hS : (lazyPrefillROImpl prefill q).run st =
                  (do let a0 ← ($ᵗ NovaROAns : ProbComp NovaROAns)
                      pure (projNovaROAns q a0,
                        (st.1.cacheQuery q (projNovaROAns q a0),
                          Function.update st.2.1 q (some st.2.2.size), st.2.2.push a0))) := by
                simp [lazyPrefillROImpl, hC, hP]
              rw [hS, mem_support_bind_iff] at hStep
              rcases hStep with ⟨a0, _, hEq⟩
              rw [support_pure, Set.mem_singleton_iff] at hEq
              injection hEq with hv hst
              rw [hv, hst] at hRest
              have hInv1 : ∀ q' a', prefill q' = some a' →
                  (st.1.cacheQuery q (projNovaROAns q a0)) q' = none ∨
                  (st.1.cacheQuery q (projNovaROAns q a0)) q' = some (projNovaROAns q' a') := by
                intro q' a' hq'
                have hNe : q' ≠ q := fun h => by subst h; rw [hP] at hq'; cases hq'
                simp only [OracleSpec.QueryCache.cacheQuery, OracleSpec.QueryCache.toFn_ofFn,
                  Function.update_of_ne hNe]
                exact hInv q' a' hq'
              have hRes := ih _ _ hInv1 hRest
              refine ⟨fun q' v' hq' => hRes.1 q' v' ?_, hRes.2⟩
              have hNe : q' ≠ q := fun h => by subst h; rw [hC] at hq'; cases hq'
              simp [OracleSpec.QueryCache.cacheQuery, Function.update_of_ne hNe, hq']

/-! ### Section 3: First-Accepted Squeeze Root & Exhaustion Bounds on Uniform Tapes -/

def firstAcceptedFromTape {F : Type} (modLimbs : Limbs4) (ofCanonical : Limbs4 → F) (nonZero : Bool) :
    Nat → List NovaROAns → Option (F × List NovaROAns)
  | 0, _ => none
  | _, [] => none
  | rem + 1, a :: rest =>
      if digestAccepted modLimbs nonZero a.1 then
        some (ofCanonical (bytesTo255BitLimbs4 a.1.toByteArray), rest)
      else
        firstAcceptedFromTape modLimbs ofCanonical nonZero rem rest

def sampleSeqArrayFromTape {F : Type} (modLimbs : Limbs4) (ofCanonical : Limbs4 → F)
    (maxAtt : Nat) : Nat → List NovaROAns → Option (Array F × List NovaROAns)
  | 0, tape => some (#[], tape)
  | m + 1, tape => do
      let (xs, rest1) ← sampleSeqArrayFromTape modLimbs ofCanonical maxAtt m tape
      let (x, rest2) ← firstAcceptedFromTape modLimbs ofCanonical false maxAtt rest1
      some (xs.push x, rest2)

def sampleSeqFront {F : Type} (modLimbs : Limbs4) (ofCanonical : Limbs4 → F)
    (maxAtt : Nat) : Nat → List NovaROAns → Option (List F × List NovaROAns)
  | 0, tape => some ([], tape)
  | m + 1, tape => do
      let (x, rest1) ← firstAcceptedFromTape modLimbs ofCanonical false maxAtt tape
      let (xs, rest2) ← sampleSeqFront modLimbs ofCanonical maxAtt m rest1
      some (x :: xs, rest2)

lemma prEvent_uniform_novaROAns_fst (P : Digest32 → Prop) :
    Pr{let a ← ($ᵗ NovaROAns : ProbComp NovaROAns)}[P a.1] =
      Pr{let d ← ($ᵗ Digest32 : ProbComp Digest32)}[P d] := by
  let : MeasurableSpace NovaROAns := ⊤
  let : MeasurableSpace Digest32 := ⊤
  rw [prEvent_congr evalDistEq_uniform_novaROAns_triple]
  rw [prEvent_bind_eq_lintegral_of_discrete, prEvent_eq_evalDist_of_discrete]
  have hInd : (fun d : Digest32 =>
      Pr{let x ← (do let fp ← ($ᵗ PallasFp : ProbComp PallasFp); let fq ← ($ᵗ VestaFp : ProbComp VestaFp); pure (d, fp, fq))}[P x.1]) =
      Set.indicator {d : Digest32 | P d} (fun _ => (1 : ℝ≥0∞)) := by
    ext d
    let m : ProbComp NovaROAns := do
      let fp ← ($ᵗ PallasFp : ProbComp PallasFp)
      let fq ← ($ᵗ VestaFp : ProbComp VestaFp)
      pure (d, fp, fq)
    change Pr{let x ← m}[P x.1] = _
    by_cases hd : P d
    · rw [Set.indicator_of_mem hd, prEvent_eq_evalDist_of_discrete]
      have hU : support m ⊆ {x : NovaROAns | P x.1} := by
        intro x hx
        simp only [m, mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at hx
        rcases hx with ⟨_, _, _, _, rfl⟩; exact hd
      refine le_antisymm (by rw [← evalDist_apply_univ_eq_one (mx := m)]; exact MeasureTheory.measure_mono (Set.subset_univ _)) ?_
      have hSupp : evalDist m (support m) = 1 := by
        have hAe := evalDist.ae_of_forall_mem_support m (fun x => x ∈ support m) MeasurableSet.of_discrete (fun _ h => h)
        rw [MeasureTheory.ae_iff] at hAe
        have hCompl : evalDist m (support m)ᶜ = 0 := hAe
        have h1 : evalDist m (support m) + evalDist m (support m)ᶜ = 1 := by
          rw [← MeasureTheory.measure_union disjoint_compl_right MeasurableSet.of_discrete,
            Set.union_compl_self, evalDist_apply_univ_eq_one]
        rw [hCompl, add_zero] at h1; exact h1
      rw [← hSupp]; exact MeasureTheory.measure_mono hU
    · rw [Set.indicator_of_notMem hd, prEvent_eq_evalDist_of_discrete]
      refine MeasureTheory.measure_mono_null (t := (support m)ᶜ) ?_ ?_
      · intro x hx hMem
        simp only [m, mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at hMem
        rcases hMem with ⟨_, _, _, _, rfl⟩; exact hd hx
      · have hAe := evalDist.ae_of_forall_mem_support m (fun x => x ∈ support m) MeasurableSet.of_discrete (fun _ h => h)
        rwa [MeasureTheory.ae_iff] at hAe
  have hCon : (∫⁻ d : Digest32,
      Pr{let x ← (do let fp ← ($ᵗ PallasFp : ProbComp PallasFp); let fq ← ($ᵗ VestaFp : ProbComp VestaFp); pure (d, fp, fq))}[P x.1]
      ∂𝒟[($ᵗ Digest32 : ProbComp Digest32)]) =
      ∫⁻ d : Digest32, Set.indicator {d : Digest32 | P d} (fun _ => (1 : ℝ≥0∞)) d
      ∂𝒟[($ᵗ Digest32 : ProbComp Digest32)] := by
    refine MeasureTheory.lintegral_congr_ae (Filter.Eventually.of_forall fun d => ?_)
    exact congrFun hInd d
  rw [hCon, MeasureTheory.lintegral_indicator_const MeasurableSet.of_discrete, one_mul]

lemma prEvent_digestAccepted_hit_finset {F : Type} [FieldModel F]
    (modLimbs : Limbs4) (nMod : Nat) (hMod : modLimbs.toNat = nMod)
    (hModEq : nMod = FieldModel.modulus F) (hBound : nMod < 2 ^ 255)
    (ofCanonical : Limbs4 → F) (hof : ∀ l : Limbs4, l.toNat < nMod → ofCanonical l = (l.toNat : F))
    (nonZero : Bool) (S : Finset F) :
    Pr{let a ← ($ᵗ NovaROAns : ProbComp NovaROAns)}[
      digestAccepted modLimbs nonZero a.1 = true ∧
      ofCanonical (bytesTo255BitLimbs4 a.1.toByteArray) ∈ S] ≤
      (S.card : ℝ≥0∞) * ((2 : ℝ≥0∞) / (2 ^ 256 : ℝ≥0∞)) := by
  classical
  let : MeasurableSpace Digest32 := ⊤
  rw [prEvent_uniform_novaROAns_fst (fun d => digestAccepted modLimbs nonZero d = true ∧ ofCanonical (bytesTo255BitLimbs4 d.toByteArray) ∈ S)]
  rw [prEvent_eq_evalDist_of_discrete]
  have hL : evalDist ($ᵗ Digest32 : ProbComp Digest32)
        {d : Digest32 | digestAccepted modLimbs nonZero d = true ∧ ofCanonical (bytesTo255BitLimbs4 d.toByteArray) ∈ S} =
      ∫⁻ d : Digest32,
        (if digestAccepted modLimbs nonZero d = true then
          if ofCanonical (bytesTo255BitLimbs4 d.toByteArray) ∈ S then (1 : ℝ≥0∞) else 0
        else 0)
        ∂𝒟[($ᵗ Digest32 : ProbComp Digest32)] := by
    have hind : (fun d : Digest32 =>
          if digestAccepted modLimbs nonZero d = true then
            if ofCanonical (bytesTo255BitLimbs4 d.toByteArray) ∈ S then (1 : ℝ≥0∞) else 0
          else 0) =
        Set.indicator {d : Digest32 | digestAccepted modLimbs nonZero d = true ∧ ofCanonical (bytesTo255BitLimbs4 d.toByteArray) ∈ S}
          (fun _ => (1 : ℝ≥0∞)) := by
      ext d; by_cases h1 : digestAccepted modLimbs nonZero d = true <;>
        by_cases h2 : ofCanonical (bytesTo255BitLimbs4 d.toByteArray) ∈ S <;>
        simp [Set.indicator, h1, h2]
    rw [hind, MeasureTheory.lintegral_indicator_const MeasurableSet.of_discrete, one_mul]
  rw [hL, lintegral_uniformDigest32_accepted_fibers modLimbs nMod hMod hBound nonZero]
  let idxToF : Fin (if nonZero then nMod - 1 else nMod) → F := fun c =>
    ((if nonZero then c.val + 1 else c.val : Nat) : F)
  have hInj : Function.Injective idxToF := by
    intro c1 c2 hEq
    dsimp only [idxToF] at hEq
    have h1 : (if nonZero then c1.val + 1 else c1.val) < FieldModel.modulus F := by
      rw [← hModEq]; cases nonZero <;> simp at c1 ⊢; omega
    have h2 : (if nonZero then c2.val + 1 else c2.val) < FieldModel.modulus F := by
      rw [← hModEq]; cases nonZero <;> simp at c2 ⊢; omega
    have hN := FieldModel.natCast_injective_of_lt h1 h2 hEq
    ext; cases nonZero <;> simp at hN <;> omega
  have hFib : ∀ c : Fin (if nonZero then nMod - 1 else nMod),
      (∫⁻ d : Digest32, (if ofCanonical (bytesTo255BitLimbs4 d.toByteArray) ∈ S then (1 : ℝ≥0∞) else 0)
        ∂𝒟[sampleDigestFiber nonZero (if nonZero then nMod - 1 else nMod) c]) =
      if idxToF c ∈ S then 1 else 0 := by
    intro c
    unfold sampleDigestFiber
    rw [lintegral_evalDist_bind_of_discrete _ _ Measurable.of_discrete]
    have hPt : ∀ b : Fin 2,
        (∫⁻ d : Digest32, (if ofCanonical (bytesTo255BitLimbs4 d.toByteArray) ∈ S then (1 : ℝ≥0∞) else 0)
          ∂𝒟[(pure (digestWithIdx nonZero c.val ⟨b.val, b.isLt⟩) : ProbComp Digest32)]) =
        if idxToF c ∈ S then 1 else 0 := by
      intro b
      rw [evalDist_pure, MeasureTheory.lintegral_dirac]
      have hlt : (if nonZero then c.val + 1 else c.val) < nMod := by
        cases nonZero <;> simp at c ⊢; omega
      have hLim : (bytesTo255BitLimbs4 (digestWithIdx nonZero c.val ⟨b.val, b.isLt⟩).toByteArray).toNat =
          if nonZero then c.val + 1 else c.val :=
        (bytesTo255BitLimbs4_digestWithIdx nonZero hBound c.isLt ⟨b.val, b.isLt⟩).2.2
      rw [hof _ (by omega), hLim]
    simp_rw [hPt]
    rw [MeasureTheory.lintegral_const, evalDist_apply_univ_eq_one, mul_one]
  simp_rw [hFib]
  rw [← Finset.mul_sum, mul_comm]
  refine mul_le_mul_of_nonneg_right ?_ bot_le
  have hSum : (∑ c : Fin (if nonZero then nMod - 1 else nMod), if idxToF c ∈ S then (1 : ℝ≥0∞) else 0) =
      ((Finset.univ.filter fun c : Fin (if nonZero then nMod - 1 else nMod) => idxToF c ∈ S).card : ℝ≥0∞) := by
    simp [Finset.sum_boole]
  rw [hSum]
  have hCardLe : (Finset.univ.filter fun c : Fin (if nonZero then nMod - 1 else nMod) => idxToF c ∈ S).card ≤ S.card :=
    Finset.card_le_card_of_injOn idxToF (fun _ h => (Finset.mem_filter.mp h).2) (fun _ _ _ _ h => hInj h)
  exact_mod_cast hCardLe

lemma lintegral_firstAccepted_le {F : Type} [FieldModel F]
    (modLimbs : Limbs4) (nMod : Nat) (hMod : modLimbs.toNat = nMod)
    (hModEq : nMod = FieldModel.modulus F) (hPos : 1 < nMod) (hBound : nMod < 2 ^ 255)
    (ofCanonical : Limbs4 → F) (hof : ∀ l : Limbs4, l.toNat < nMod → ofCanonical l = (l.toNat : F))
    (nonZero : Bool) (S : Finset F) (C_bad C_good : ℝ≥0∞)
    (f : F → List NovaROAns → ℝ≥0∞) (M L : Nat) (hML : M ≤ L)
    (hf : ∀ (x : F) (k : Nat), L - M ≤ k → k ≤ L →
      let : MeasurableSpace (List NovaROAns) := ⊤
      (∫⁻ rest : List NovaROAns, f x rest ∂𝒟[sampleTape NovaROAns k]) ≤
        (if x ∈ S then C_bad else 0) + C_good) :
    let : MeasurableSpace (List NovaROAns) := ⊤
    (∫⁻ t : List NovaROAns,
      (match firstAcceptedFromTape modLimbs ofCanonical nonZero M t with
       | none => 0
       | some (x, rest) => f x rest)
      ∂𝒟[sampleTape NovaROAns L]) ≤
      ((S.card : ℝ≥0∞) / ((if nonZero then nMod - 1 else nMod : Nat) : ℝ≥0∞)) * C_bad + C_good := by
  classical
  dsimp only
  let : MeasurableSpace (List NovaROAns) := ⊤
  let : MeasurableSpace NovaROAns := ⊤
  set N : Nat := if nonZero then nMod - 1 else nMod
  have hNpos : 0 < N := by dsimp only [N]; cases nonZero <;> simp <;> omega
  have hNne0 : (N : ℝ≥0∞) ≠ 0 := by positivity
  have hNnet : (N : ℝ≥0∞) ≠ ⊤ := by finiteness
  induction M generalizing L with
  | zero =>
      simp [firstAcceptedFromTape]
  | succ m ih =>
      have hL1 : L = 1 + (L - 1) := by omega
      have hSplit : sampleTape NovaROAns L =ᵈ
          (do let a ← ($ᵗ NovaROAns : ProbComp NovaROAns)
              let rest ← sampleTape NovaROAns (L - 1)
              pure (a :: rest)) := by
        conv_lhs => rw [hL1]
        refine (sampleTape_add NovaROAns 1 (L - 1)).trans ?_
        dsimp only [sampleTape]
        simp only [bind_assoc, pure_bind, List.cons_append, List.nil_append]; rfl
      rw [hSplit.evalDist_eq, lintegral_evalDist_bind_of_discrete _ _ Measurable.of_discrete]
      have hStep : ∀ a : NovaROAns,
          (∫⁻ x : List NovaROAns,
            (match firstAcceptedFromTape modLimbs ofCanonical nonZero (m + 1) x with
             | none => 0 | some (v, rest) => f v rest)
            ∂𝒟[do let rest ← sampleTape NovaROAns (L - 1); pure (a :: rest)]) ≤
          (if digestAccepted modLimbs nonZero a.1 = true ∧
              ofCanonical (bytesTo255BitLimbs4 a.1.toByteArray) ∈ S then C_bad else 0) +
          (if digestAccepted modLimbs nonZero a.1 = true then C_good else 0) +
          (if digestAccepted modLimbs nonZero a.1 = false then
            ((S.card : ℝ≥0∞) / (N : ℝ≥0∞)) * C_bad + C_good else 0) := by
        intro a
        rw [lintegral_evalDist_bind_of_discrete _ _ Measurable.of_discrete]
        have hDirac : ∀ rest : List NovaROAns,
            (∫⁻ x : List NovaROAns,
              (match firstAcceptedFromTape modLimbs ofCanonical nonZero (m + 1) x with
               | none => 0 | some (v, r) => f v r)
              ∂𝒟[(pure (a :: rest) : ProbComp (List NovaROAns))]) =
            match firstAcceptedFromTape modLimbs ofCanonical nonZero (m + 1) (a :: rest) with
            | none => 0 | some (v, r) => f v r := fun rest => by
          rw [evalDist_pure, MeasureTheory.lintegral_dirac]
        simp_rw [hDirac]
        by_cases hAcc : digestAccepted modLimbs nonZero a.1 = true
        · simp only [firstAcceptedFromTape, hAcc, ↓reduceIte, Bool.true_eq_false, add_zero, true_and]
          exact hf (ofCanonical (bytesTo255BitLimbs4 a.1.toByteArray)) (L - 1) (by omega) (by omega)
        · have hF : digestAccepted modLimbs nonZero a.1 = false := Bool.eq_false_iff.mpr hAcc
          simp only [firstAcceptedFromTape, hF, Bool.false_eq_true, false_and, ↓reduceIte, zero_add]
          exact ih (L - 1) (by omega) (fun x k hk1 hk2 => hf x k (by omega) (by omega))
      refine (MeasureTheory.lintegral_mono hStep).trans ?_
      rw [MeasureTheory.lintegral_add_left Measurable.of_discrete,
        MeasureTheory.lintegral_add_left Measurable.of_discrete]
      have h1 : (∫⁻ a : NovaROAns,
            (if digestAccepted modLimbs nonZero a.1 = true ∧
                ofCanonical (bytesTo255BitLimbs4 a.1.toByteArray) ∈ S then C_bad else 0)
            ∂𝒟[($ᵗ NovaROAns : ProbComp NovaROAns)]) ≤
          (S.card : ℝ≥0∞) * ((2 : ℝ≥0∞) / (2 ^ 256 : ℝ≥0∞)) * C_bad := by
        have hind : (fun a : NovaROAns => if digestAccepted modLimbs nonZero a.1 = true ∧
            ofCanonical (bytesTo255BitLimbs4 a.1.toByteArray) ∈ S then C_bad else 0) =
          Set.indicator {a : NovaROAns | digestAccepted modLimbs nonZero a.1 = true ∧
            ofCanonical (bytesTo255BitLimbs4 a.1.toByteArray) ∈ S} (fun _ => C_bad) := by ext a; simp [Set.indicator]
        rw [hind, MeasureTheory.lintegral_indicator_const MeasurableSet.of_discrete,
          ← prEvent_eq_evalDist_of_discrete, mul_comm]
        exact mul_le_mul_of_nonneg_right
          (prEvent_digestAccepted_hit_finset modLimbs nMod hMod hModEq hBound ofCanonical hof nonZero S) bot_le
      have h2 : (∫⁻ a : NovaROAns,
            (if digestAccepted modLimbs nonZero a.1 = true then C_good else 0)
            ∂𝒟[($ᵗ NovaROAns : ProbComp NovaROAns)]) =
          (N : ℝ≥0∞) * ((2 : ℝ≥0∞) / (2 ^ 256 : ℝ≥0∞)) * C_good := by
        have hind : (fun a : NovaROAns => if digestAccepted modLimbs nonZero a.1 = true then C_good else 0) =
          Set.indicator {a : NovaROAns | digestAccepted modLimbs nonZero a.1 = true} (fun _ => C_good) := by
          ext a; simp [Set.indicator]
        rw [hind, MeasureTheory.lintegral_indicator_const MeasurableSet.of_discrete,
          ← prEvent_eq_evalDist_of_discrete,
          prEvent_uniform_novaROAns_fst (fun d => digestAccepted modLimbs nonZero d = true),
          SampleableType.prEvent_uniformSample, digest32_card,
          card_digestAccepted_eq modLimbs nMod hMod hBound nonZero, mul_comm]
        congr 1
        rw [Nat.cast_mul, Nat.cast_ofNat, Nat.cast_pow, Nat.cast_ofNat, mul_comm (2 : ℝ≥0∞), mul_div_assoc]
      have h3 : (∫⁻ a : NovaROAns,
            (if digestAccepted modLimbs nonZero a.1 = false then
              ((S.card : ℝ≥0∞) / (N : ℝ≥0∞)) * C_bad + C_good else 0)
            ∂𝒟[($ᵗ NovaROAns : ProbComp NovaROAns)]) =
          (1 - (N : ℝ≥0∞) * ((2 : ℝ≥0∞) / (2 ^ 256 : ℝ≥0∞))) *
            (((S.card : ℝ≥0∞) / (N : ℝ≥0∞)) * C_bad + C_good) := by
        have hind : (fun a : NovaROAns => if digestAccepted modLimbs nonZero a.1 = false then
            ((S.card : ℝ≥0∞) / (N : ℝ≥0∞)) * C_bad + C_good else 0) =
          Set.indicator {a : NovaROAns | digestAccepted modLimbs nonZero a.1 = false}
            (fun _ => ((S.card : ℝ≥0∞) / (N : ℝ≥0∞)) * C_bad + C_good) := by ext a; simp [Set.indicator]
        rw [hind, MeasureTheory.lintegral_indicator_const MeasurableSet.of_discrete,
          ← prEvent_eq_evalDist_of_discrete,
          prEvent_uniform_novaROAns_fst (fun d => digestAccepted modLimbs nonZero d = false),
          prEvent_digestAccepted_false_eq modLimbs nMod hMod hBound nonZero, mul_comm]
      rw [h2, h3]
      refine (add_le_add (add_le_add h1 le_rfl) le_rfl).trans ?_
      set p : ℝ≥0∞ := (N : ℝ≥0∞) * ((2 : ℝ≥0∞) / (2 ^ 256 : ℝ≥0∞))
      have hpLe : p ≤ 1 := by
        dsimp only [p, N]
        rw [← mul_div_assoc, ENNReal.div_le_iff (by positivity) (by finiteness), one_mul]
        have hN2 : (if nonZero then nMod - 1 else nMod) * 2 ≤ 2 ^ 256 := by
          cases nonZero <;> simp <;> omega
        exact_mod_cast hN2
      have hEq1 : (S.card : ℝ≥0∞) * ((2 : ℝ≥0∞) / (2 ^ 256 : ℝ≥0∞)) = p * ((S.card : ℝ≥0∞) / (N : ℝ≥0∞)) := by
        dsimp only [p]
        have hNS : (N : ℝ≥0∞) * ((S.card : ℝ≥0∞) / (N : ℝ≥0∞)) = (S.card : ℝ≥0∞) := by
          rw [mul_comm, ENNReal.div_mul_cancel hNne0 hNnet]
        calc (S.card : ℝ≥0∞) * ((2 : ℝ≥0∞) / (2 ^ 256 : ℝ≥0∞))
            = (N : ℝ≥0∞) * ((S.card : ℝ≥0∞) / (N : ℝ≥0∞)) * ((2 : ℝ≥0∞) / (2 ^ 256 : ℝ≥0∞)) := by rw [hNS]
          _ = (N : ℝ≥0∞) * ((2 : ℝ≥0∞) / (2 ^ 256 : ℝ≥0∞)) * ((S.card : ℝ≥0∞) / (N : ℝ≥0∞)) := by ring
      rw [hEq1, mul_assoc p]
      calc
        p * (((S.card : ℝ≥0∞) / (N : ℝ≥0∞)) * C_bad) + p * C_good +
            (1 - p) * (((S.card : ℝ≥0∞) / (N : ℝ≥0∞)) * C_bad + C_good)
          = p * (((S.card : ℝ≥0∞) / (N : ℝ≥0∞)) * C_bad + C_good) +
            (1 - p) * (((S.card : ℝ≥0∞) / (N : ℝ≥0∞)) * C_bad + C_good) := by rw [← mul_add]
        _ = (p + (1 - p)) * (((S.card : ℝ≥0∞) / (N : ℝ≥0∞)) * C_bad + C_good) := by rw [← add_mul]
        _ = ((S.card : ℝ≥0∞) / (N : ℝ≥0∞)) * C_bad + C_good := by rw [add_tsub_cancel_of_le hpLe, one_mul]
        _ ≤ _ := le_rfl

lemma prEvent_firstAccepted_in_finset {F : Type} [FieldModel F]
    (modLimbs : Limbs4) (nMod : Nat) (hMod : modLimbs.toNat = nMod)
    (hModEq : nMod = FieldModel.modulus F) (hPos : 1 < nMod) (hBound : nMod < 2 ^ 255)
    (ofCanonical : Limbs4 → F) (hof : ∀ l : Limbs4, l.toNat < nMod → ofCanonical l = (l.toNat : F))
    (nonZero : Bool) (S : Finset F) (M L : Nat) (hML : M ≤ L) :
    Pr{let t ← sampleTape NovaROAns L}[
      match firstAcceptedFromTape modLimbs ofCanonical nonZero M t with
      | none => False
      | some (x, _) => x ∈ S] ≤
      (S.card : ℝ≥0∞) / ((if nonZero then nMod - 1 else nMod : Nat) : ℝ≥0∞) := by
  classical
  let : MeasurableSpace (List NovaROAns) := ⊤
  rw [prEvent_eq_evalDist_of_discrete]
  have hInd : evalDist (sampleTape NovaROAns L)
        {t : List NovaROAns | match firstAcceptedFromTape modLimbs ofCanonical nonZero M t with
          | none => False | some (x, _) => x ∈ S} =
      ∫⁻ t : List NovaROAns,
        (match firstAcceptedFromTape modLimbs ofCanonical nonZero M t with
         | none => 0
         | some (x, _) => if x ∈ S then (1 : ℝ≥0∞) else 0)
        ∂𝒟[sampleTape NovaROAns L] := by
    have hEq : (fun t : List NovaROAns => match firstAcceptedFromTape modLimbs ofCanonical nonZero M t with
          | none => (0 : ℝ≥0∞) | some (x, _) => if x ∈ S then 1 else 0) =
        Set.indicator {t : List NovaROAns | match firstAcceptedFromTape modLimbs ofCanonical nonZero M t with
          | none => False | some (x, _) => x ∈ S} (fun _ => 1) := by
      ext t
      cases hfa : firstAcceptedFromTape modLimbs ofCanonical nonZero M t with
      | none => simp [Set.indicator, hfa]
      | some p => by_cases hx : p.1 ∈ S <;> simp [Set.indicator, hfa, hx]
    rw [hEq, MeasureTheory.lintegral_indicator_const MeasurableSet.of_discrete, one_mul]
  rw [hInd]
  have hL := lintegral_firstAccepted_le modLimbs nMod hMod hModEq hPos hBound ofCanonical hof
    nonZero S 1 0 (fun x _ => if x ∈ S then 1 else 0) M L hML (fun x k _ _ => by
      dsimp only
      rw [MeasureTheory.lintegral_const, evalDist_apply_univ_eq_one, mul_one, add_zero])
  simpa using hL

lemma prEvent_firstAccepted_none_le {F : Type}
    (modLimbs : Limbs4) (nMod : Nat) (hMod : modLimbs.toNat = nMod)
    (hLow : 2 ^ 254 + 1 ≤ nMod) (hBound : nMod < 2 ^ 255)
    (ofCanonical : Limbs4 → F) (nonZero : Bool) (M L : Nat) (hML : M ≤ L) :
    Pr{let t ← sampleTape NovaROAns L}[
      firstAcceptedFromTape modLimbs ofCanonical nonZero M t = none] ≤
      (1 / 2 : ℝ≥0∞) ^ M := by
  let : MeasurableSpace (List NovaROAns) := ⊤
  let : MeasurableSpace NovaROAns := ⊤
  induction M generalizing L with
  | zero => simp [firstAcceptedFromTape]
  | succ m ih =>
      have hL1 : L = 1 + (L - 1) := by omega
      have hSplit : sampleTape NovaROAns L =ᵈ
          (do let a ← ($ᵗ NovaROAns : ProbComp NovaROAns)
              let rest ← sampleTape NovaROAns (L - 1)
              pure (a :: rest)) := by
        conv_lhs => rw [hL1]
        refine (sampleTape_add NovaROAns 1 (L - 1)).trans ?_
        dsimp only [sampleTape]
        simp only [bind_assoc, pure_bind, List.cons_append, List.nil_append]; rfl
      rw [prEvent_congr hSplit, prEvent_bind_eq_lintegral_of_discrete]
      have hStep : ∀ a : NovaROAns,
          Pr{let x ← (do let rest ← sampleTape NovaROAns (L - 1); pure (a :: rest))}[
            firstAcceptedFromTape modLimbs ofCanonical nonZero (m + 1) x = none] ≤
          if digestAccepted modLimbs nonZero a.1 = false then (1 / 2 : ℝ≥0∞) ^ m else 0 := by
        intro a
        rw [prEvent_bind_eq_lintegral_of_discrete]
        by_cases hAcc : digestAccepted modLimbs nonZero a.1 = true
        · simp only [hAcc, Bool.true_eq_false, ↓reduceIte]
          have h0 : ∀ rest : List NovaROAns,
              Pr{let x ← (pure (a :: rest) : ProbComp (List NovaROAns))}[
                firstAcceptedFromTape modLimbs ofCanonical nonZero (m + 1) x = none] = 0 := fun rest => by
            simp [firstAcceptedFromTape, hAcc]
          simp_rw [h0]; simp
        · have hF : digestAccepted modLimbs nonZero a.1 = false := Bool.eq_false_iff.mpr hAcc
          simp only [hF, ↓reduceIte]
          have hPt : ∀ rest : List NovaROAns,
              Pr{let x ← (pure (a :: rest) : ProbComp (List NovaROAns))}[
                firstAcceptedFromTape modLimbs ofCanonical nonZero (m + 1) x = none] =
              Pr{let x ← (pure rest : ProbComp (List NovaROAns))}[
                firstAcceptedFromTape modLimbs ofCanonical nonZero m x = none] := fun rest => by
            simp [firstAcceptedFromTape, hF]
          simp_rw [hPt, ← prEvent_bind_eq_lintegral_of_discrete, bind_pure]
          exact ih (L - 1) (by omega)
      refine (MeasureTheory.lintegral_mono hStep).trans ?_
      have hind : (fun a : NovaROAns => if digestAccepted modLimbs nonZero a.1 = false then (1 / 2 : ℝ≥0∞) ^ m else 0) =
          Set.indicator {a : NovaROAns | digestAccepted modLimbs nonZero a.1 = false} (fun _ => (1 / 2 : ℝ≥0∞) ^ m) := by
        ext a; simp [Set.indicator]
      rw [hind, MeasureTheory.lintegral_indicator_const MeasurableSet.of_discrete,
        ← prEvent_eq_evalDist_of_discrete,
        prEvent_uniform_novaROAns_fst (fun d => digestAccepted modLimbs nonZero d = false),
        mul_comm, pow_succ']
      exact mul_le_mul_of_nonneg_right
        (prEvent_digestAccepted_false_le_half modLimbs nMod hMod hLow hBound nonZero) bot_le

lemma sampleSeqArrayFromTape_eq_front {F : Type} (modLimbs : Limbs4) (ofCanonical : Limbs4 → F)
    (maxAtt m : Nat) (tape : List NovaROAns) :
    sampleSeqArrayFromTape modLimbs ofCanonical maxAtt m tape =
      (sampleSeqFront modLimbs ofCanonical maxAtt m tape).map fun (xs, rest) => (xs.toArray, rest) := by
  have hFrontSnoc : ∀ (n : Nat) (l : List NovaROAns),
      sampleSeqFront modLimbs ofCanonical maxAtt (n + 1) l =
      (do let (xs, r1) ← sampleSeqFront modLimbs ofCanonical maxAtt n l
          let (x, r2) ← firstAcceptedFromTape modLimbs ofCanonical false maxAtt r1
          some (xs ++ [x], r2)) := by
    intro n
    induction n with
    | zero =>
        intro l
        simp only [sampleSeqFront, Bind.bind, Option.bind, List.nil_append]
    | succ n ihn =>
        intro l
        unfold sampleSeqFront
        cases h1 : firstAcceptedFromTape modLimbs ofCanonical false maxAtt l with
        | none => rfl
        | some p1 =>
            rcases p1 with ⟨x0, r0⟩
            dsimp only [Bind.bind, Option.bind]
            rw [ihn r0]
            cases sampleSeqFront modLimbs ofCanonical maxAtt n r0 with
            | none => rfl
            | some p2 =>
                rcases p2 with ⟨xs, r1⟩
                dsimp only [Bind.bind, Option.bind]
                cases firstAcceptedFromTape modLimbs ofCanonical false maxAtt r1 with
                | none => rfl
                | some p3 => rfl
  induction m with
  | zero => simp [sampleSeqArrayFromTape, sampleSeqFront]
  | succ k ih =>
      rw [hFrontSnoc]
      unfold sampleSeqArrayFromTape
      rw [ih]
      cases sampleSeqFront modLimbs ofCanonical maxAtt k tape with
      | none => rfl
      | some p =>
          rcases p with ⟨ls, r1⟩
          dsimp only [Option.map_some, Bind.bind, Option.bind]
          cases firstAcceptedFromTape modLimbs ofCanonical false maxAtt r1 with
          | none => rfl
          | some p2 =>
              rcases p2 with ⟨x, r2⟩
              dsimp only [Option.map_some, Bind.bind, Option.bind]
              congr 1
              exact Prod.ext (by apply Array.ext'; simp) rfl

lemma sampleSeqFront_len {F : Type} (modLimbs : Limbs4) (ofCanonical : Limbs4 → F)
    (maxAtt n : Nat) (l : List NovaROAns) (ys : List F) (rem : List NovaROAns)
    (h : sampleSeqFront modLimbs ofCanonical maxAtt n l = some (ys, rem)) :
    ys.length = n := by
  induction n generalizing l ys rem with
  | zero =>
      simp only [sampleSeqFront, Option.some.injEq, Prod.mk.injEq] at h
      rw [← h.1]; rfl
  | succ n ihn =>
      unfold sampleSeqFront at h
      cases h1 : firstAcceptedFromTape modLimbs ofCanonical false maxAtt l with
      | none => simp [h1] at h
      | some p1 =>
          rcases p1 with ⟨x1, r1⟩
          simp only [h1, Bind.bind, Option.bind] at h
          cases h2 : sampleSeqFront modLimbs ofCanonical maxAtt n r1 with
          | none => simp [h2] at h
          | some p2 =>
              rcases p2 with ⟨ys', r2'⟩
              simp only [h2] at h
              injection h with hp; injection hp with hy _
              subst hy; simp [ihn r1 ys' r2' h2]

lemma prEvent_seqArray_mle_zero {F : Type} [FieldModel F]
    (modLimbs : Limbs4) (nMod : Nat) (hMod : modLimbs.toNat = nMod)
    (hModEq : nMod = FieldModel.modulus F) (hPos : 1 < nMod) (hBound : nMod < 2 ^ 255)
    (ofCanonical : Limbs4 → F) (hof : ∀ l : Limbs4, l.toNat < nMod → ofCanonical l = (l.toNat : F))
    (maxAtt m L : Nat) (hML : m * maxAtt ≤ L) (D : Array F) (hDSz : D.size = 2 ^ m)
    (hDNz : ∃ i : Fin D.size, D[i] ≠ 0) :
    Pr{let t ← sampleTape NovaROAns L}[
      match sampleSeqArrayFromTape modLimbs ofCanonical maxAtt m t with
      | none => False
      | some (tau, _) => MLE.eval D tau = 0] ≤
      (m : ℝ≥0∞) / (nMod : ℝ≥0∞) := by
  classical
  let : MeasurableSpace (List NovaROAns) := ⊤
  have hEq : Pr{let t ← sampleTape NovaROAns L}[
      match sampleSeqArrayFromTape modLimbs ofCanonical maxAtt m t with
      | none => False | some (tau, _) => MLE.eval D tau = 0] =
      Pr{let t ← sampleTape NovaROAns L}[
        match sampleSeqFront modLimbs ofCanonical maxAtt m t with
        | none => False | some (tau, _) => MLE.eval D tau.toArray = 0] := by
    rw [prEvent_eq_evalDist_of_discrete, prEvent_eq_evalDist_of_discrete]
    congr 1; ext t; simp only [Set.mem_ofPred_eq, sampleSeqArrayFromTape_eq_front]
    cases sampleSeqFront modLimbs ofCanonical maxAtt m t <;> rfl
  rw [hEq]
  clear hEq
  induction m generalizing D L with
  | zero =>
      rcases hDNz with ⟨⟨i, hi⟩, hNz⟩
      have hD1 : D.size = 1 := by simpa using hDSz
      have hi0 : i = 0 := by omega
      subst hi0
      have hEv : MLE.eval D (#[] : Array F) = D[0]'(by omega) := by
        rw [MLE.eval_eq_dot_evals _ _ (by simp [hD1]), MLE.innerProd_eq_sum_range]
        simp [EqPoly.evals, EqPoly.evalsFrom, hD1, Array.getD]
      have hZ : Pr{let t ← sampleTape NovaROAns L}[
          match sampleSeqFront modLimbs ofCanonical maxAtt 0 t with
          | none => False | some (tau, _) => MLE.eval D tau.toArray = 0] = 0 := by
        rw [prEvent_eq_evalDist_of_discrete]
        have hEm : {t : List NovaROAns | match sampleSeqFront modLimbs ofCanonical maxAtt 0 t with
            | none => False | some (tau, _) => MLE.eval D tau.toArray = 0} = ∅ := by
          ext t
          simp only [sampleSeqFront, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
          change MLE.eval D #[] ≠ 0
          rw [hEv]; exact hNz
        rw [hEm, MeasureTheory.measure_empty]
      rw [hZ]; exact bot_le
  | succ m ih =>
      rcases hDNz with ⟨⟨i0, hi0⟩, hNz0⟩
      let half := 2 ^ m
      have h2m : D.size = 2 * half := by rw [hDSz, Nat.pow_succ']
      let j0 : Nat := if i0 < half then i0 else i0 - half
      have hj0Lt : j0 < half := by dsimp only [j0]; split_ifs <;> omega
      let a0 : F := D[j0]'(by omega)
      let b0 : F := D[j0 + half]'(by omega)
      have habNz : a0 ≠ 0 ∨ b0 ≠ 0 := by
        dsimp only [a0, b0, j0]
        split_ifs with hlt
        · exact Or.inl hNz0
        · exact Or.inr (by
            have hEqD : D[i0 - half + half]'(by omega) = D[i0]'hi0 := by congr 1; omega
            rw [hEqD]; exact hNz0)
      let badRoot : Finset F :=
        if b0 - a0 = 0 then ∅ else {(-a0) * (b0 - a0)⁻¹}
      have hCardLe : badRoot.card ≤ 1 := by
        dsimp only [badRoot]; split_ifs <;> simp
      have hBindNz : ∀ x : F, x ∉ badRoot →
          ∃ i : Fin (MLE.bindFirst D x).size, (MLE.bindFirst D x)[i] ≠ 0 := by
        intro x hxNot
        have hSzB : (MLE.bindFirst D x).size = half := by
          rw [MLE.bindFirst_size, h2m]; omega
        have hj0Div : j0 < D.size / 2 := by rw [h2m]; omega
        refine ⟨⟨j0, by omega⟩, ?_⟩
        change (MLE.bindFirst D x)[j0]'(by omega) ≠ 0
        rw [MLE.bindFirst_getElem D x hj0Div]
        have hEqHalf : D.size / 2 = half := by rw [h2m]; omega
        have hVal : (1 - x) * D[j0]'(by omega) + x * D[j0 + D.size / 2]'(by omega) =
            a0 + x * (b0 - a0) := by
          have : D[j0 + D.size / 2]'(by omega) = b0 := by simp only [b0, hEqHalf]
          rw [this]; dsimp only [a0]; ring
        rw [hVal]
        intro hZero
        by_cases hba : b0 - a0 = 0
        · rw [hba, mul_zero, add_zero] at hZero
          have hb0 : b0 = 0 := by rw [sub_eq_zero.mp hba]; exact hZero
          rcases habNz with ha | hb
          · exact ha hZero
          · exact hb hb0
        · apply hxNot
          dsimp only [badRoot]
          rw [ite_eq_right hba, Finset.mem_singleton]
          have h1 : x * (b0 - a0) = -a0 := eq_neg_of_add_eq_zero_right hZero
          calc x = x * (b0 - a0) * (b0 - a0)⁻¹ := by rw [mul_assoc, mul_inv_cancel₀ hba, mul_one]
            _ = (-a0) * (b0 - a0)⁻¹ := by rw [h1]
      rw [prEvent_eq_evalDist_of_discrete]
      have hInd : evalDist (sampleTape NovaROAns L)
            {t : List NovaROAns | match sampleSeqFront modLimbs ofCanonical maxAtt (m + 1) t with
              | none => False | some (tau, _) => MLE.eval D tau.toArray = 0} =
          ∫⁻ t : List NovaROAns,
            (match firstAcceptedFromTape modLimbs ofCanonical false maxAtt t with
             | none => 0
             | some (x, rest1) =>
                 match sampleSeqFront modLimbs ofCanonical maxAtt m rest1 with
                 | none => 0
                 | some (xs, _) => if MLE.eval D (x :: xs).toArray = 0 then (1 : ℝ≥0∞) else 0)
            ∂𝒟[sampleTape NovaROAns L] := by
        have hEqF : (fun t : List NovaROAns =>
              match firstAcceptedFromTape modLimbs ofCanonical false maxAtt t with
              | none => (0 : ℝ≥0∞)
              | some (x, rest1) =>
                  match sampleSeqFront modLimbs ofCanonical maxAtt m rest1 with
                  | none => 0
                  | some (xs, _) => if MLE.eval D (x :: xs).toArray = 0 then 1 else 0) =
            Set.indicator {t : List NovaROAns | match sampleSeqFront modLimbs ofCanonical maxAtt (m + 1) t with
              | none => False | some (tau, _) => MLE.eval D tau.toArray = 0} (fun _ => 1) := by
          ext t
          dsimp only [Set.indicator, Set.mem_ofPred_eq]
          cases h1 : firstAcceptedFromTape modLimbs ofCanonical false maxAtt t with
          | none => simp [sampleSeqFront, h1]
          | some p1 =>
              rcases p1 with ⟨x, rest1⟩
              cases h2 : sampleSeqFront modLimbs ofCanonical maxAtt m rest1 with
              | none => simp [sampleSeqFront, h1, h2]
              | some p2 =>
                  rcases p2 with ⟨xs, _⟩
                  by_cases h0 : MLE.eval D (x :: xs).toArray = 0 <;> simp [sampleSeqFront, h1, h2, h0]
        rw [hEqF, MeasureTheory.lintegral_indicator_const MeasurableSet.of_discrete, one_mul]
      rw [hInd]
      have hML' : m * maxAtt + maxAtt ≤ L := by rw [Nat.succ_mul] at hML; exact hML
      have hL := lintegral_firstAccepted_le modLimbs nMod hMod hModEq hPos hBound ofCanonical hof
        false badRoot 1 ((m : ℝ≥0∞) / (nMod : ℝ≥0∞))
        (fun x rest1 => match sampleSeqFront modLimbs ofCanonical maxAtt m rest1 with
          | none => 0 | some (xs, _) => if MLE.eval D (x :: xs).toArray = 0 then 1 else 0)
        maxAtt L (by omega) ?_
      · refine hL.trans ?_
        simp only [Bool.false_eq_true, ↓reduceIte, mul_one]
        have hC : (badRoot.card : ℝ≥0∞) / (nMod : ℝ≥0∞) ≤ (1 : ℝ≥0∞) / (nMod : ℝ≥0∞) := by
          gcongr; exact_mod_cast hCardLe
        refine (add_le_add hC le_rfl).trans ?_
        rw [← ENNReal.add_div, Nat.cast_succ, add_comm]
      · intro x k hk1 _
        dsimp only
        by_cases hxB : x ∈ badRoot
        · simp only [hxB, ↓reduceIte]
          refine le_trans ?_ (le_self_add (a := (1 : ℝ≥0∞)) (b := (m : ℝ≥0∞) / (nMod : ℝ≥0∞)))
          calc (∫⁻ rest1 : List NovaROAns, _ ∂𝒟[sampleTape NovaROAns k])
              ≤ ∫⁻ _ : List NovaROAns, (1 : ℝ≥0∞) ∂𝒟[sampleTape NovaROAns k] := by
                  refine MeasureTheory.lintegral_mono fun rest1 => ?_
                  cases sampleSeqFront modLimbs ofCanonical maxAtt m rest1 with
                  | none => exact bot_le
                  | some p => dsimp only; split_ifs <;> simp
            _ = 1 := by rw [MeasureTheory.lintegral_const, evalDist_apply_univ_eq_one, mul_one]
        · simp only [hxB, ↓reduceIte, zero_add]
          have hIH := ih (L := k) (by omega)
            (MLE.bindFirst D x) (by rw [MLE.bindFirst_size, h2m]; simp [half]) (hBindNz x hxB)
          have hEvEq : ∀ rest1 : List NovaROAns,
              (match sampleSeqFront modLimbs ofCanonical maxAtt m rest1 with
               | none => (0 : ℝ≥0∞)
               | some (xs, _) => if MLE.eval D (x :: xs).toArray = 0 then 1 else 0) =
              Set.indicator {t : List NovaROAns | match sampleSeqFront modLimbs ofCanonical maxAtt m t with
                | none => False | some (tau, _) => MLE.eval (MLE.bindFirst D x) tau.toArray = 0}
                (fun _ => (1 : ℝ≥0∞)) rest1 := by
            intro rest1
            simp only [Set.indicator, Set.mem_ofPred_eq]
            cases hS : sampleSeqFront modLimbs ofCanonical maxAtt m rest1 with
            | none => simp
            | some p =>
                rcases p with ⟨xs, r2⟩
                have hxsLen := sampleSeqFront_len modLimbs ofCanonical maxAtt m rest1 xs r2 hS
                have hBind : MLE.eval D (x :: xs).toArray = MLE.eval (MLE.bindFirst D x) xs.toArray := by
                  have hArr : (x :: xs).toArray = #[x] ++ xs.toArray := by simp
                  rw [hArr]
                  have hSz1 : D.size = 2 ^ (1 + xs.toArray.size) := by
                    rw [hDSz]; simp [hxsLen, Nat.add_comm]
                  exact (MLE.eval_bindFirst D x xs.toArray hSz1).symm
                dsimp only
                rw [hBind]
                by_cases h0 : MLE.eval (MLE.bindFirst D x) xs.toArray = 0 <;> simp [h0]
          have hLhs : (∫⁻ rest1 : List NovaROAns,
              (match sampleSeqFront modLimbs ofCanonical maxAtt m rest1 with
               | none => (0 : ℝ≥0∞)
               | some (xs, _) => if MLE.eval D (x :: xs).toArray = 0 then 1 else 0)
              ∂𝒟[sampleTape NovaROAns k]) =
              Pr{let t ← sampleTape NovaROAns k}[
                match sampleSeqFront modLimbs ofCanonical maxAtt m t with
                | none => False | some (tau, _) => MLE.eval (MLE.bindFirst D x) tau.toArray = 0] := by
            simp_rw [hEvEq]
            rw [MeasureTheory.lintegral_indicator_const MeasurableSet.of_discrete, one_mul,
              ← prEvent_eq_evalDist_of_discrete]
          rw [hLhs]; exact hIH

lemma prEvent_seqArray_none_le {F : Type} [FieldModel F]
    (modLimbs : Limbs4) (nMod : Nat) (hMod : modLimbs.toNat = nMod)
    (hModEq : nMod = FieldModel.modulus F) (hLow : 2 ^ 254 + 1 ≤ nMod) (hBound : nMod < 2 ^ 255)
    (ofCanonical : Limbs4 → F) (hof : ∀ l : Limbs4, l.toNat < nMod → ofCanonical l = (l.toNat : F))
    (maxAtt m L : Nat) (hML : m * maxAtt ≤ L) :
    Pr{let t ← sampleTape NovaROAns L}[
      sampleSeqArrayFromTape modLimbs ofCanonical maxAtt m t = none] ≤
      (m : ℝ≥0∞) * (1 / 2 : ℝ≥0∞) ^ maxAtt := by
  classical
  let : MeasurableSpace (List NovaROAns) := ⊤
  have hPos : 1 < nMod := by omega
  have hEq : Pr{let t ← sampleTape NovaROAns L}[
      sampleSeqArrayFromTape modLimbs ofCanonical maxAtt m t = none] =
      Pr{let t ← sampleTape NovaROAns L}[
        sampleSeqFront modLimbs ofCanonical maxAtt m t = none] := by
    rw [prEvent_eq_evalDist_of_discrete, prEvent_eq_evalDist_of_discrete]
    congr 1; ext t; simp only [Set.mem_ofPred_eq, sampleSeqArrayFromTape_eq_front]
    cases sampleSeqFront modLimbs ofCanonical maxAtt m t <;> simp
  rw [hEq]
  clear hEq
  induction m generalizing L with
  | zero =>
      have hZ : Pr{let t ← sampleTape NovaROAns L}[sampleSeqFront modLimbs ofCanonical maxAtt 0 t = none] = 0 := by
        rw [prEvent_eq_evalDist_of_discrete]
        have hEm : {t : List NovaROAns | sampleSeqFront modLimbs ofCanonical maxAtt 0 t = none} = ∅ := by
          ext t; simp [sampleSeqFront]
        rw [hEm, MeasureTheory.measure_empty]
      rw [hZ]; exact bot_le
  | succ m ih =>
      have hSub :
          Pr{let t ← sampleTape NovaROAns L}[sampleSeqFront modLimbs ofCanonical maxAtt (m + 1) t = none] ≤
          Pr{let t ← sampleTape NovaROAns L}[firstAcceptedFromTape modLimbs ofCanonical false maxAtt t = none] +
          ∫⁻ t : List NovaROAns,
            (match firstAcceptedFromTape modLimbs ofCanonical false maxAtt t with
             | none => 0
             | some (_, rest1) =>
                 if sampleSeqFront modLimbs ofCanonical maxAtt m rest1 = none then (1 : ℝ≥0∞) else 0)
            ∂𝒟[sampleTape NovaROAns L] := by
        rw [prEvent_eq_evalDist_of_discrete, prEvent_eq_evalDist_of_discrete]
        have hInd1 : evalDist (sampleTape NovaROAns L) {t | sampleSeqFront modLimbs ofCanonical maxAtt (m + 1) t = none} =
            ∫⁻ t, Set.indicator {t | sampleSeqFront modLimbs ofCanonical maxAtt (m + 1) t = none} (fun _ => (1 : ℝ≥0∞)) t
              ∂𝒟[sampleTape NovaROAns L] := by
          rw [MeasureTheory.lintegral_indicator_const MeasurableSet.of_discrete, one_mul]
        have hInd2 : evalDist (sampleTape NovaROAns L) {t | firstAcceptedFromTape modLimbs ofCanonical false maxAtt t = none} =
            ∫⁻ t, Set.indicator {t | firstAcceptedFromTape modLimbs ofCanonical false maxAtt t = none} (fun _ => (1 : ℝ≥0∞)) t
              ∂𝒟[sampleTape NovaROAns L] := by
          rw [MeasureTheory.lintegral_indicator_const MeasurableSet.of_discrete, one_mul]
        rw [hInd1, hInd2, ← MeasureTheory.lintegral_add_left Measurable.of_discrete]
        refine MeasureTheory.lintegral_mono fun t => ?_
        simp only [Set.indicator, Set.mem_ofPred_eq]
        rcases Option.eq_none_or_eq_some (firstAcceptedFromTape modLimbs ofCanonical false maxAtt t) with
          h1 | ⟨⟨x, rest1⟩, h1⟩
        · simp only [sampleSeqFront, h1, Bind.bind, Option.bind, ↓reduceIte, add_zero]
          exact le_rfl
        · simp only [sampleSeqFront, h1, Bind.bind, Option.bind, reduceCtorEq, ↓reduceIte, zero_add]
          rcases Option.eq_none_or_eq_some (sampleSeqFront modLimbs ofCanonical maxAtt m rest1) with
            h2 | ⟨⟨xs, r2⟩, h2⟩
          · simp only [h2, ↓reduceIte]; exact le_rfl
          · simp only [h2, reduceCtorEq, ↓reduceIte]; exact bot_le
      refine hSub.trans ?_
      have hML' : m * maxAtt + maxAtt ≤ L := by rw [Nat.succ_mul] at hML; exact hML
      have hFirst := prEvent_firstAccepted_none_le modLimbs nMod hMod hLow hBound ofCanonical false maxAtt L
        (by omega)
      have hRest := lintegral_firstAccepted_le modLimbs nMod hMod hModEq hPos hBound ofCanonical hof
        false ∅ 0 ((m : ℝ≥0∞) * (1 / 2 : ℝ≥0∞) ^ maxAtt)
        (fun _ rest1 => if sampleSeqFront modLimbs ofCanonical maxAtt m rest1 = none then 1 else 0)
        maxAtt L (by omega) (fun _ k hk1 _ => by
          dsimp only
          simp only [Finset.notMem_empty, ↓reduceIte, zero_add]
          have hInd : (fun rest1 : List NovaROAns => if sampleSeqFront modLimbs ofCanonical maxAtt m rest1 = none then (1 : ℝ≥0∞) else 0) =
              Set.indicator {rest1 | sampleSeqFront modLimbs ofCanonical maxAtt m rest1 = none} (fun _ => 1) := by
            ext r; simp [Set.indicator]
          rw [hInd, MeasureTheory.lintegral_indicator_const MeasurableSet.of_discrete, one_mul,
            ← prEvent_eq_evalDist_of_discrete]
          exact ih k (by omega))
      simp only [Finset.card_empty, Nat.cast_zero, ENNReal.zero_div, zero_mul, zero_add] at hRest
      refine (add_le_add hFirst hRest).trans ?_
      rw [Nat.cast_succ, add_mul, one_mul, add_comm]

/-! ### Section 4: `parentDigestOfQuery`, Global Collision & Preimage Bounds, and Per-Attempt Agreement -/

def parentDigestOfQuery (q : NovaROSpec.Domain) : Option Digest32 :=
  match q with
  | .inl ba =>
      let bs := ba.data.toList
      if h : 60 ≤ bs.length then
        some ⟨((bs.drop 28).take 32).toArray, by simp; omega⟩
      else
        none
  | .inr _ => none

lemma ratchetTag_utf8_len : transcriptRatchetDomainTag.toUTF8.data.toList.length = 28 := by decide

lemma expandTag_utf8_len : transcriptExpandDomainTag.toUTF8.data.toList.length = 28 := by decide

lemma digest32_toByteArray_list_len (seed : Digest32) :
    seed.toByteArray.data.toList.length = 32 := by
  simp [Digest32.toByteArray]

lemma parentDigestOfQuery_list (ba : ByteArray) (tL rL : List UInt8) (seed : Digest32)
    (hList : ba.data.toList = tL ++ (seed.toByteArray.data.toList ++ rL))
    (hTagLen : tL.length = 28) :
    parentDigestOfQuery (.inl ba) = some seed := by
  unfold parentDigestOfQuery
  dsimp only
  have hsLen : seed.toByteArray.data.toList.length = 32 := digest32_toByteArray_list_len seed
  have hLen : 60 ≤ ba.data.toList.length := by
    rw [hList, List.length_append, List.length_append]; omega
  rw [dite_eq_left hLen]
  congr 1
  apply Vector.toArray_inj.mp
  dsimp only
  rw [hList, ← hTagLen, List.drop_left]
  have hTake : (seed.toByteArray.data.toList ++ rL).take 32 = seed.toByteArray.data.toList := by
    rw [← hsLen, List.take_left]
  rw [hTake]
  exact Array.toArray_toList

lemma parentDigestOfQuery_ratchet (seed : Digest32) (rest : ByteArray) :
    parentDigestOfQuery (.inl (transcriptRatchetDomainTag.toUTF8 ++ seed.toByteArray ++ rest)) = some seed :=
  parentDigestOfQuery_list _ transcriptRatchetDomainTag.toUTF8.data.toList rest.data.toList seed
    (by simp only [ByteArray.data_append, Array.toList_append, List.append_assoc])
    ratchetTag_utf8_len

lemma parentDigestOfQuery_expand (seed : Digest32) (ctr : UInt64) :
    parentDigestOfQuery (.inl (encodeExpandQueryBytes transcriptExpandDomainTag seed ctr)) = some seed :=
  parentDigestOfQuery_list _ transcriptExpandDomainTag.toUTF8.data.toList (encodeUInt64LE ctr).data.toList seed
    (by simp only [encodeExpandQueryBytes, ByteArray.data_append, Array.toList_append, List.append_assoc])
    expandTag_utf8_len

def badDigestCollision (N_max : Nat) (ω : List NovaROAns) : Prop :=
  ∃ j : Fin N_max, ∃ i : Fin j.val,
    (ω[i.val]?.getD default).1 = (ω[j.val]?.getD default).1

def badPreimage {γ : Type} (oa : OracleComp NovaROSpec γ) (N_max : Nat) (ω : List NovaROAns) : Prop :=
  ∃ j : Fin N_max, ∃ i : Fin (j.val + 1),
    match nthFreshQuery oa (ω.take i.val) with
    | none => False
    | some q => parentDigestOfQuery q = some (ω[j.val]?.getD default).1

lemma prEvent_uniform_novaROAns_fst_eq (d0 : Digest32) :
    Pr{let a ← ($ᵗ NovaROAns : ProbComp NovaROAns)}[a.1 = d0] = (1 : ℝ≥0∞) / (2 ^ 256 : ℝ≥0∞) := by
  rw [prEvent_uniform_novaROAns_fst (fun d => d = d0),
    SampleableType.prEvent_uniformSample, digest32_card]
  have hCard : (Finset.univ.filter fun d : Digest32 => d = d0).card = 1 := by
    simp only [Finset.filter_eq', Finset.mem_univ, ↓reduceIte, Finset.card_singleton]
  rw [hCard, Nat.cast_one, Nat.cast_pow, Nat.cast_ofNat]

lemma prEvent_sampleTape_getElem_eq_lintegral {N : Nat} (j : Fin N)
    (P : List NovaROAns → NovaROAns → Prop) :
    let : MeasurableSpace (List NovaROAns) := ⊤
    Pr{let ω ← sampleTape NovaROAns N}[P (ω.take j.val) (ω[j.val]?.getD default)] =
      ∫⁻ pref : List NovaROAns,
        Pr{let a ← ($ᵗ NovaROAns : ProbComp NovaROAns)}[P pref a]
        ∂𝒟[sampleTape NovaROAns j.val] := by
  classical
  dsimp only
  let : MeasurableSpace (List NovaROAns) := ⊤
  let : MeasurableSpace NovaROAns := ⊤
  rw [prEvent_eq_evalDist_of_discrete]
  have hInd : evalDist (sampleTape NovaROAns N) {ω | P (ω.take j.val) (ω[j.val]?.getD default)} =
      ∫⁻ ω : List NovaROAns,
        (if P (ω.take j.val) (ω[j.val]?.getD default) then (1 : ℝ≥0∞) else 0)
        ∂𝒟[sampleTape NovaROAns N] := by
    have hEq : (fun ω : List NovaROAns => if P (ω.take j.val) (ω[j.val]?.getD default) then (1 : ℝ≥0∞) else 0) =
        Set.indicator {ω | P (ω.take j.val) (ω[j.val]?.getD default)} (fun _ => 1) := by ext ω; simp [Set.indicator]
    rw [hEq, MeasureTheory.lintegral_indicator_const MeasurableSet.of_discrete, one_mul]
  rw [hInd, lintegral_sampleTape_split j.val (Nat.le_of_lt j.isLt)]
  refine MeasureTheory.lintegral_congr_ae (evalDist.ae_of_forall_mem_support _ _ MeasurableSet.of_discrete fun pref hPref => ?_)
  have hPrefLen : pref.length = j.val := sampleTape_length NovaROAns j.val hPref
  have hSplit1 : sampleTape NovaROAns (N - j.val) =ᵈ (do
      let a ← ($ᵗ NovaROAns : ProbComp NovaROAns)
      let rest ← sampleTape NovaROAns (N - (j.val + 1))
      pure (a :: rest)) := by
    have h1 : N - j.val = 1 + (N - (j.val + 1)) := by omega
    rw [h1]
    refine (sampleTape_add NovaROAns 1 (N - (j.val + 1))).trans ?_
    dsimp only [sampleTape]
    simp only [bind_assoc, pure_bind, List.cons_append, List.nil_append]; rfl
  dsimp only
  rw [hSplit1.evalDist_eq, lintegral_evalDist_bind_of_discrete _ _ Measurable.of_discrete]
  have hInner : ∀ a : NovaROAns,
      (∫⁻ tl : List NovaROAns,
        (if P ((pref ++ tl).take j.val) ((pref ++ tl)[j.val]?.getD default) then (1 : ℝ≥0∞) else 0)
        ∂𝒟[do let rest ← sampleTape NovaROAns (N - (j.val + 1)); pure (a :: rest)]) =
      if P pref a then 1 else 0 := by
    intro a
    rw [lintegral_evalDist_bind_of_discrete _ _ Measurable.of_discrete]
    have hConst : ∀ rest : List NovaROAns,
        (∫⁻ tl : List NovaROAns,
          (if P ((pref ++ tl).take j.val) ((pref ++ tl)[j.val]?.getD default) then (1 : ℝ≥0∞) else 0)
          ∂𝒟[(pure (a :: rest) : ProbComp (List NovaROAns))]) = if P pref a then 1 else 0 := by
      intro rest
      rw [evalDist_pure, MeasureTheory.lintegral_dirac, List.take_left' hPrefLen,
        List.getElem?_append_right (by omega), hPrefLen, Nat.sub_self]; rfl
    simp_rw [hConst]
    rw [MeasureTheory.lintegral_const, evalDist_apply_univ_eq_one, mul_one]
  simp_rw [hInner]
  rw [prEvent_eq_evalDist_of_discrete]
  have hind : (fun a : NovaROAns => if P pref a then (1 : ℝ≥0∞) else 0) =
      Set.indicator {a : NovaROAns | P pref a} (fun _ => 1) := by ext a; simp [Set.indicator]
  rw [hind, MeasureTheory.lintegral_indicator_const MeasurableSet.of_discrete, one_mul]

lemma prEvent_badDigestCollision_le (N_max : Nat) :
    Pr{let ω ← sampleTape NovaROAns N_max}[badDigestCollision N_max ω] ≤
      ((N_max * (N_max - 1) : Nat) : ℝ≥0∞) / (2 * (2 ^ 256 : ℝ≥0∞)) := by
  classical
  let : MeasurableSpace (List NovaROAns) := ⊤
  let : MeasurableSpace NovaROAns := ⊤
  have hUnion : Pr{let ω ← sampleTape NovaROAns N_max}[badDigestCollision N_max ω] ≤
      ∑ j : Fin N_max, ∑ i : Fin j.val,
        Pr{let ω ← sampleTape NovaROAns N_max}[
          ((ω.take j.val)[i.val]?.getD default).1 = (ω[j.val]?.getD default).1] := by
    rw [prEvent_eq_evalDist_of_discrete]
    have hInd : evalDist (sampleTape NovaROAns N_max) {ω | badDigestCollision N_max ω} =
        ∫⁻ ω, Set.indicator {ω | badDigestCollision N_max ω} (fun _ => (1 : ℝ≥0∞)) ω
          ∂𝒟[sampleTape NovaROAns N_max] := by
      rw [MeasureTheory.lintegral_indicator_const MeasurableSet.of_discrete, one_mul]
    rw [hInd]
    calc (∫⁻ ω, Set.indicator {ω | badDigestCollision N_max ω} (fun _ => (1 : ℝ≥0∞)) ω ∂𝒟[sampleTape NovaROAns N_max])
        ≤ ∫⁻ ω, (∑ j : Fin N_max, ∑ i : Fin j.val,
            if ((ω.take j.val)[i.val]?.getD default).1 = (ω[j.val]?.getD default).1 then (1 : ℝ≥0∞) else 0)
            ∂𝒟[sampleTape NovaROAns N_max] := by
          refine MeasureTheory.lintegral_mono fun ω => ?_
          by_cases hB : badDigestCollision N_max ω
          · rw [Set.indicator_of_mem hB]
            rcases hB with ⟨j0, i0, hEq⟩
            refine le_trans ?_ (Finset.single_le_sum (fun _ _ => bot_le) (Finset.mem_univ j0))
            refine le_trans ?_ (Finset.single_le_sum (fun _ _ => bot_le) (Finset.mem_univ i0))
            rw [List.getElem?_take_of_lt i0.isLt, ite_eq_left hEq]
          · rw [Set.indicator_of_notMem hB]; exact bot_le
      _ = ∑ j : Fin N_max, ∑ i : Fin j.val,
            Pr{let ω ← sampleTape NovaROAns N_max}[
              ((ω.take j.val)[i.val]?.getD default).1 = (ω[j.val]?.getD default).1] := by
          rw [MeasureTheory.lintegral_finsetSum _ fun _ _ => Measurable.of_discrete]
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [MeasureTheory.lintegral_finsetSum _ fun _ _ => Measurable.of_discrete]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [prEvent_eq_evalDist_of_discrete]
          have hind : (fun ω : List NovaROAns => if ((ω.take j.val)[i.val]?.getD default).1 = (ω[j.val]?.getD default).1 then (1 : ℝ≥0∞) else 0) =
              Set.indicator {ω | ((ω.take j.val)[i.val]?.getD default).1 = (ω[j.val]?.getD default).1} (fun _ => 1) := by
            ext ω; simp [Set.indicator]
          rw [hind, MeasureTheory.lintegral_indicator_const MeasurableSet.of_discrete, one_mul]
  refine hUnion.trans ?_
  have hEach : ∀ (j : Fin N_max) (i : Fin j.val),
      Pr{let ω ← sampleTape NovaROAns N_max}[
        ((ω.take j.val)[i.val]?.getD default).1 = (ω[j.val]?.getD default).1] =
      (1 : ℝ≥0∞) / (2 ^ 256 : ℝ≥0∞) := by
    intro j i
    rw [prEvent_sampleTape_getElem_eq_lintegral j (fun pref a => (pref[i.val]?.getD default).1 = a.1)]
    have hEq1 : ∀ pref : List NovaROAns,
        Pr{let a ← ($ᵗ NovaROAns : ProbComp NovaROAns)}[(pref[i.val]?.getD default).1 = a.1] =
        (1 : ℝ≥0∞) / (2 ^ 256 : ℝ≥0∞) := by
      intro pref
      have hSymm : Pr{let a ← ($ᵗ NovaROAns : ProbComp NovaROAns)}[(pref[i.val]?.getD default).1 = a.1] =
          Pr{let a ← ($ᵗ NovaROAns : ProbComp NovaROAns)}[a.1 = (pref[i.val]?.getD default).1] := by
        rw [prEvent_eq_evalDist_of_discrete, prEvent_eq_evalDist_of_discrete]
        congr 1; ext a; exact eq_comm
      rw [hSymm, prEvent_uniform_novaROAns_fst_eq]
    simp_rw [hEq1]
    rw [MeasureTheory.lintegral_const, evalDist_apply_univ_eq_one, mul_one]
  simp_rw [hEach]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← Finset.sum_mul]
  have hSumNat : (∑ j : Fin N_max, (j.val : ℝ≥0∞)) = ((N_max * (N_max - 1) / 2 : Nat) : ℝ≥0∞) := by
    have hNat : ∑ j : Fin N_max, j.val = N_max * (N_max - 1) / 2 := by
      rw [Fin.sum_univ_eq_sum_range (fun j => j)]
      exact Finset.sum_range_id N_max
    exact_mod_cast hNat
  rw [hSumNat, mul_one_div]
  have hEven : 2 * (N_max * (N_max - 1) / 2) = N_max * (N_max - 1) := by
    cases N_max with
    | zero => simp
    | succ m =>
        simp only [Nat.add_sub_cancel]
        have := Nat.even_mul_succ_self m
        rcases this with ⟨k, hk⟩
        have hEq : (m + 1) * m = 2 * k := by linarith
        rw [hEq, Nat.mul_div_cancel_left _ (by decide)]
  refine le_of_eq ?_
  rw [ENNReal.div_eq_div_iff (by positivity) (by finiteness) (by positivity) (by finiteness)]
  have hCast : ((N_max * (N_max - 1) / 2 : Nat) : ℝ≥0∞) * (2 * (2 ^ 256 : ℝ≥0∞)) =
      ((2 * (N_max * (N_max - 1) / 2) : Nat) : ℝ≥0∞) * (2 ^ 256 : ℝ≥0∞) := by
    push_cast; ring
  rw [mul_comm (2 * (2 ^ 256 : ℝ≥0∞)), hCast, hEven, mul_comm]

lemma prEvent_badPreimage_le {γ : Type} (oa : OracleComp NovaROSpec γ) (N_max : Nat) :
    Pr{let ω ← sampleTape NovaROAns N_max}[badPreimage oa N_max ω] ≤
      ((N_max * (N_max + 1) : Nat) : ℝ≥0∞) / (2 * (2 ^ 256 : ℝ≥0∞)) := by
  classical
  let : MeasurableSpace (List NovaROAns) := ⊤
  let : MeasurableSpace NovaROAns := ⊤
  have hUnion : Pr{let ω ← sampleTape NovaROAns N_max}[badPreimage oa N_max ω] ≤
      ∑ j : Fin N_max, ∑ i : Fin (j.val + 1),
        Pr{let ω ← sampleTape NovaROAns N_max}[
          match nthFreshQuery oa ((ω.take j.val).take i.val) with
          | none => False
          | some q => parentDigestOfQuery q = some (ω[j.val]?.getD default).1] := by
    rw [prEvent_eq_evalDist_of_discrete]
    have hInd : evalDist (sampleTape NovaROAns N_max) {ω | badPreimage oa N_max ω} =
        ∫⁻ ω, Set.indicator {ω | badPreimage oa N_max ω} (fun _ => (1 : ℝ≥0∞)) ω
          ∂𝒟[sampleTape NovaROAns N_max] := by
      rw [MeasureTheory.lintegral_indicator_const MeasurableSet.of_discrete, one_mul]
    rw [hInd]
    calc (∫⁻ ω, Set.indicator {ω | badPreimage oa N_max ω} (fun _ => (1 : ℝ≥0∞)) ω ∂𝒟[sampleTape NovaROAns N_max])
        ≤ ∫⁻ ω, (∑ j : Fin N_max, ∑ i : Fin (j.val + 1),
            if (match nthFreshQuery oa ((ω.take j.val).take i.val) with
                | none => False
                | some q => parentDigestOfQuery q = some (ω[j.val]?.getD default).1)
            then (1 : ℝ≥0∞) else 0)
            ∂𝒟[sampleTape NovaROAns N_max] := by
          refine MeasureTheory.lintegral_mono fun ω => ?_
          by_cases hB : badPreimage oa N_max ω
          · rw [Set.indicator_of_mem hB]
            rcases hB with ⟨j0, i0, hEq⟩
            refine le_trans ?_ (Finset.single_le_sum (fun _ _ => bot_le) (Finset.mem_univ j0))
            refine le_trans ?_ (Finset.single_le_sum (fun _ _ => bot_le) (Finset.mem_univ i0))
            have hTk : (ω.take j0.val).take i0.val = ω.take i0.val := by
              rw [List.take_take, Nat.min_eq_left (by omega)]
            rw [hTk, ite_eq_left hEq]
          · rw [Set.indicator_of_notMem hB]; exact bot_le
      _ = ∑ j : Fin N_max, ∑ i : Fin (j.val + 1),
            Pr{let ω ← sampleTape NovaROAns N_max}[
              match nthFreshQuery oa ((ω.take j.val).take i.val) with
              | none => False
              | some q => parentDigestOfQuery q = some (ω[j.val]?.getD default).1] := by
          rw [MeasureTheory.lintegral_finsetSum _ fun _ _ => Measurable.of_discrete]
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [MeasureTheory.lintegral_finsetSum _ fun _ _ => Measurable.of_discrete]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [prEvent_eq_evalDist_of_discrete]
          have hind : (fun ω : List NovaROAns =>
              if (match nthFreshQuery oa ((ω.take j.val).take i.val) with
                  | none => False
                  | some q => parentDigestOfQuery q = some (ω[j.val]?.getD default).1)
              then (1 : ℝ≥0∞) else 0) =
              Set.indicator {ω | match nthFreshQuery oa ((ω.take j.val).take i.val) with
                | none => False | some q => parentDigestOfQuery q = some (ω[j.val]?.getD default).1}
                (fun _ => 1) := by ext ω; simp [Set.indicator]
          rw [hind, MeasureTheory.lintegral_indicator_const MeasurableSet.of_discrete, one_mul]
  refine hUnion.trans ?_
  have hEach : ∀ (j : Fin N_max) (i : Fin (j.val + 1)),
      Pr{let ω ← sampleTape NovaROAns N_max}[
        match nthFreshQuery oa ((ω.take j.val).take i.val) with
        | none => False
        | some q => parentDigestOfQuery q = some (ω[j.val]?.getD default).1] ≤
      (1 : ℝ≥0∞) / (2 ^ 256 : ℝ≥0∞) := by
    intro j i
    rw [prEvent_sampleTape_getElem_eq_lintegral j (fun pref a =>
      match nthFreshQuery oa (pref.take i.val) with
      | none => False | some q => parentDigestOfQuery q = some a.1)]
    calc (∫⁻ pref : List NovaROAns, _ ∂𝒟[sampleTape NovaROAns j.val])
        ≤ ∫⁻ _ : List NovaROAns, ((1 : ℝ≥0∞) / (2 ^ 256 : ℝ≥0∞)) ∂𝒟[sampleTape NovaROAns j.val] := by
          refine MeasureTheory.lintegral_mono fun pref => ?_
          cases hQ : nthFreshQuery oa (pref.take i.val) with
          | none =>
              have h0 : Pr{let _ ← ($ᵗ NovaROAns : ProbComp NovaROAns)}[False] = 0 := by
                rw [prEvent_eq_evalDist_of_discrete]; simp
              rw [h0]; exact bot_le
          | some q =>
              dsimp only
              cases hD : parentDigestOfQuery q with
              | none =>
                  have h0 : Pr{let a ← ($ᵗ NovaROAns : ProbComp NovaROAns)}[none = some a.1] = 0 := by
                    rw [prEvent_eq_evalDist_of_discrete]; simp
                  rw [h0]; exact bot_le
              | some d0 =>
                  have hEq : Pr{let a ← ($ᵗ NovaROAns : ProbComp NovaROAns)}[some d0 = some a.1] =
                      Pr{let a ← ($ᵗ NovaROAns : ProbComp NovaROAns)}[a.1 = d0] := by
                    rw [prEvent_eq_evalDist_of_discrete, prEvent_eq_evalDist_of_discrete]
                    congr 1; ext a; simp [eq_comm]
                  rw [hEq, prEvent_uniform_novaROAns_fst_eq]
      _ = (1 : ℝ≥0∞) / (2 ^ 256 : ℝ≥0∞) := by
          rw [MeasureTheory.lintegral_const, evalDist_apply_univ_eq_one, mul_one]
  refine (Finset.sum_le_sum fun j _ => Finset.sum_le_sum fun i _ => hEach j i).trans ?_
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← Finset.sum_mul]
  have hSumNat : (∑ j : Fin N_max, ((j.val + 1 : Nat) : ℝ≥0∞)) = ((N_max * (N_max + 1) / 2 : Nat) : ℝ≥0∞) := by
    have hNat : ∑ j : Fin N_max, (j.val + 1) = N_max * (N_max + 1) / 2 := by
      rw [Fin.sum_univ_eq_sum_range (fun j => j + 1), Finset.sum_add_distrib, Finset.sum_range_id,
        Finset.sum_const, Finset.card_range, smul_eq_mul, mul_one]
      cases N_max with
      | zero => simp
      | succ m =>
          simp only [Nat.add_sub_cancel]
          have hEven := Nat.even_mul_succ_self m
          rcases hEven with ⟨k, hk⟩
          have h1 : (m + 1) * m = 2 * k := by linarith
          have h2 : (m + 1) * (m + 2) = 2 * (k + m + 1) := by linarith
          rw [h1, h2, Nat.mul_div_cancel_left _ (by decide), Nat.mul_div_cancel_left _ (by decide)]
          omega
    exact_mod_cast hNat
  rw [hSumNat, mul_one_div]
  have hEven : 2 * (N_max * (N_max + 1) / 2) = N_max * (N_max + 1) := by
    have := Nat.even_mul_succ_self N_max
    rcases this with ⟨k, hk⟩
    have hEq : N_max * (N_max + 1) = 2 * k := by linarith
    rw [hEq, Nat.mul_div_cancel_left _ (by decide)]
  refine le_of_eq ?_
  rw [ENNReal.div_eq_div_iff (by positivity) (by finiteness) (by positivity) (by finiteness)]
  have hCast : ((N_max * (N_max + 1) / 2 : Nat) : ℝ≥0∞) * (2 * (2 ^ 256 : ℝ≥0∞)) =
      ((2 * (N_max * (N_max + 1) / 2) : Nat) : ℝ≥0∞) * (2 ^ 256 : ℝ≥0∞) := by
    push_cast; ring
  rw [mul_comm (2 * (2 ^ 256 : ℝ≥0∞)), hCast, hEven, mul_comm]

/-! ### Section 5: Preimage-Free Freshness, Ancestor Prefill Engine, and Per-Attempt Squeeze Agreement -/

lemma stPref_none_of_not_badPreimage {γ : Type} (oa : OracleComp NovaROSpec γ)
    (N_max : Nat) (ω : List NovaROAns) (hNot : ¬ badPreimage oa N_max ω)
    (b : Fin N_max) {q : NovaROSpec.Domain}
    (hPar : parentDigestOfQuery q = some (ω[b.val]?.getD default).1) :
    let stP := match detPrefixRun (ω.take (b.val + 1)) oa (∅, fun _ => none, #[]) with
      | .inl (_, s) => s | .inr (_, s) => s
    stP.1 q = none := by
  intro stP
  by_contra hNe
  have hDom := (detPrefixRun_st_dom_nthFreshQuery (ω.take (b.val + 1)) oa).2.2 q hNe
  rcases hDom with ⟨i, hiLen, _, hNth⟩
  have hiLt : i < b.val + 1 := by
    have hTkLen : (ω.take (b.val + 1)).length ≤ b.val + 1 := List.length_take_le _ _
    omega
  have hTakeEq : (ω.take (b.val + 1)).take i = ω.take i := by
    rw [List.take_take, Nat.min_eq_left (by omega)]
  rw [hTakeEq] at hNth
  apply hNot
  exact ⟨b, ⟨i, hiLt⟩, by rw [hNth]; exact hPar⟩

lemma stPref_expand_none_of_not_badPreimage {γ : Type} (oa : OracleComp NovaROSpec γ)
    (N_max : Nat) (ω : List NovaROAns) (hNot : ¬ badPreimage oa N_max ω)
    (b : Fin N_max) (ctr : UInt64) :
    let stP := match detPrefixRun (ω.take (b.val + 1)) oa (∅, fun _ => none, #[]) with
      | .inl (_, s) => s | .inr (_, s) => s
    stP.1 (Sum.inl (encodeExpandQueryBytes transcriptExpandDomainTag (ω[b.val]?.getD default).1 ctr)) = none :=
  stPref_none_of_not_badPreimage oa N_max ω hNot b (parentDigestOfQuery_expand _ ctr)

lemma stPref_ratchet_none_of_not_badPreimage {γ : Type} (oa : OracleComp NovaROSpec γ)
    (N_max : Nat) (ω : List NovaROAns) (hNot : ¬ badPreimage oa N_max ω)
    (b : Fin N_max) (rest : ByteArray) :
    let stP := match detPrefixRun (ω.take (b.val + 1)) oa (∅, fun _ => none, #[]) with
      | .inl (_, s) => s | .inr (_, s) => s
    stP.1 (Sum.inl (transcriptRatchetDomainTag.toUTF8 ++ (ω[b.val]?.getD default).1.toByteArray ++ rest)) = none :=
  stPref_none_of_not_badPreimage oa N_max ω hNot b (parentDigestOfQuery_ratchet _ rest)

lemma detStepROTape_birth_gt_of_not_badPreimage {γ : Type} (oa : OracleComp NovaROSpec γ)
    (N_max : Nat) (ω : List NovaROAns) (hLen : ω.length = N_max)
    (hNot : ¬ badPreimage oa N_max ω) (b : Fin N_max) {q : NovaROSpec.Domain}
    (hPar : parentDigestOfQuery q = some (ω[b.val]?.getD default).1)
    {s : Nat}
    (hBirth : (runDetState projNovaROAns ω oa (∅, fun _ => none, #[])).2.2.1 q = some s) :
    b.val < s := by
  by_contra hLe
  have hsLt : s < N_max := by omega
  have hNth := detStepROTape_births_nthFreshQuery ω oa q s hBirth (by omega)
  apply hNot
  exact ⟨b, ⟨s, by omega⟩, by rw [hNth]; exact hPar⟩

/-- The `n` counter-expansion queries `(ctr = 0, ..., n - 1)` for `seed`. -/
def expandKeys (seed : Digest32) (n : Nat) : List NovaROSpec.Domain :=
  (List.range n).map fun i =>
    Sum.inl (encodeExpandQueryBytes transcriptExpandDomainTag seed (UInt64.ofNat i))

lemma expandKeys_length (seed : Digest32) (n : Nat) :
    (expandKeys seed n).length = n := by
  simp [expandKeys]

lemma expandKeys_getElem (seed : Digest32) (n i : Nat) (hi : i < (expandKeys seed n).length) :
    (expandKeys seed n)[i]'hi =
      Sum.inl (encodeExpandQueryBytes transcriptExpandDomainTag seed (UInt64.ofNat i)) := by
  simp [expandKeys]

lemma mem_expandKeys_iff (seed : Digest32) (n : Nat) (q : NovaROSpec.Domain) :
    q ∈ expandKeys seed n ↔
      ∃ i < n, q = Sum.inl (encodeExpandQueryBytes transcriptExpandDomainTag seed (UInt64.ofNat i)) := by
  simp [expandKeys, eq_comm]

lemma uint64_ofNat_inj_of_lt {i j : Nat} (hi : i < UInt64.size) (hj : j < UInt64.size)
    (h : UInt64.ofNat i = UInt64.ofNat j) : i = j := by
  have hTo : (UInt64.ofNat i).toNat = (UInt64.ofNat j).toNat := congrArg UInt64.toNat h
  rw [UInt64.toNat_ofNat', UInt64.toNat_ofNat', Nat.mod_eq_of_lt hi, Nat.mod_eq_of_lt hj] at hTo
  exact hTo

lemma expandKeys_nodup (seed : Digest32) (n : Nat) (hn : n ≤ UInt64.size) :
    (expandKeys seed n).Nodup := by
  unfold expandKeys
  rw [List.nodup_map_iff_inj_on List.nodup_range]
  intro i hi j hj hEq
  rw [List.mem_range] at hi hj
  injection hEq with hBa
  have hc := (encodeExpandQueryBytes_inj hBa).2
  exact uint64_ofNat_inj_of_lt (by omega) (by omega) hc

lemma expandKeys_disjoint {s₁ s₂ : Digest32} (hNe : s₁ ≠ s₂) (n₁ n₂ : Nat) :
    ∀ q ∈ expandKeys s₁ n₁, q ∉ expandKeys s₂ n₂ := by
  intro q h1 h2
  rw [mem_expandKeys_iff] at h1 h2
  rcases h1 with ⟨i, _, rfl⟩
  rcases h2 with ⟨j, _, hEq⟩
  injection hEq with hBa
  exact hNe (encodeExpandQueryBytes_inj hBa).1

lemma parentDigestOfQuery_mem_expandKeys {seed : Digest32} {n : Nat} {q : NovaROSpec.Domain}
    (hq : q ∈ expandKeys seed n) : parentDigestOfQuery q = some seed := by
  rw [mem_expandKeys_iff] at hq
  rcases hq with ⟨i, _, rfl⟩
  exact parentDigestOfQuery_expand seed (UInt64.ofNat i)

/-- Deduplicated unqueried expand keys for all ancestor slots `a < b` of `pref`. -/
def ancestorExpandKeys (pref : List NovaROAns) (b E_len : Nat)
    (stP : DetROState NovaROSpec.Domain NovaROAns NovaROSpec) : List NovaROSpec.Domain :=
  (((List.range b).flatMap fun a =>
    expandKeys (pref[a]?.getD default).1 E_len).dedup).filter fun q => (stP.1 q).isNone

lemma ancestorExpandKeys_nodup (pref : List NovaROAns) (b E_len : Nat)
    (stP : DetROState NovaROSpec.Domain NovaROAns NovaROSpec) :
    (ancestorExpandKeys pref b E_len stP).Nodup :=
  List.Nodup.filter _ (List.nodup_dedup _)

lemma ancestorExpandKeys_stP_none (pref : List NovaROAns) (b E_len : Nat)
    (stP : DetROState NovaROSpec.Domain NovaROAns NovaROSpec)
    {q : NovaROSpec.Domain} (hq : q ∈ ancestorExpandKeys pref b E_len stP) :
    stP.1 q = none := by
  unfold ancestorExpandKeys at hq
  rw [List.mem_filter] at hq
  exact Option.isNone_iff_eq_none.mp hq.2

lemma expandKeys_disjoint_ancestorExpandKeys (pref : List NovaROAns) (b E_len M : Nat)
    (stP : DetROState NovaROSpec.Domain NovaROAns NovaROSpec)
    (hNoColl : ∀ a < b, (pref[a]?.getD default).1 ≠ (pref[b]?.getD default).1) :
    ∀ q ∈ expandKeys (pref[b]?.getD default).1 M, q ∉ ancestorExpandKeys pref b E_len stP := by
  intro q hqB hqA
  unfold ancestorExpandKeys at hqA
  rw [List.mem_filter, List.mem_dedup, List.mem_flatMap] at hqA
  rcases hqA.1 with ⟨a, ha, hqAa⟩
  rw [List.mem_range] at ha
  exact expandKeys_disjoint (hNoColl a ha).symm M E_len q hqB hqAa

lemma mem_ancestorExpandKeys_of_lt (pref : List NovaROAns) (b E_len : Nat)
    (stP : DetROState NovaROSpec.Domain NovaROAns NovaROSpec)
    {a j : Nat} (ha : a < b) (hj : j < E_len)
    (hNone : stP.1 (Sum.inl (encodeExpandQueryBytes transcriptExpandDomainTag (pref[a]?.getD default).1 (UInt64.ofNat j))) = none) :
    Sum.inl (encodeExpandQueryBytes transcriptExpandDomainTag (pref[a]?.getD default).1 (UInt64.ofNat j)) ∈
      ancestorExpandKeys pref b E_len stP := by
  unfold ancestorExpandKeys
  rw [List.mem_filter, List.mem_dedup, List.mem_flatMap]
  refine ⟨⟨a, List.mem_range.mpr ha, ?_⟩, ?_⟩
  · rw [mem_expandKeys_iff]; exact ⟨j, hj, rfl⟩
  · simp [hNone]

/-- Pure effective expand tape for `seed`: cached digest from `stP` if present, else from `prefill`. -/
def effectiveExpandTape (stP : DetROState NovaROSpec.Domain NovaROAns NovaROSpec)
    (prefill : NovaROSpec.Domain → Option NovaROAns)
    (seed : Digest32) (n : Nat) : List NovaROAns :=
  (List.range n).map fun i =>
    match stP.1 (Sum.inl (encodeExpandQueryBytes transcriptExpandDomainTag seed (UInt64.ofNat i))) with
    | some d => (d, PallasFp.zero, VestaFp.zero)
    | none => (prefill (Sum.inl (encodeExpandQueryBytes transcriptExpandDomainTag seed (UInt64.ofNat i)))).getD default

lemma effectiveExpandTape_length (stP : DetROState NovaROSpec.Domain NovaROAns NovaROSpec)
    (prefill : NovaROSpec.Domain → Option NovaROAns) (seed : Digest32) (n : Nat) :
    (effectiveExpandTape stP prefill seed n).length = n := by
  simp [effectiveExpandTape]

lemma effectiveExpandTape_getElem (stP : DetROState NovaROSpec.Domain NovaROAns NovaROSpec)
    (prefill : NovaROSpec.Domain → Option NovaROAns) (seed : Digest32) (n j : Nat) (hj : j < n) :
    (effectiveExpandTape stP prefill seed n)[j]'(by rw [effectiveExpandTape_length]; exact hj) =
      match stP.1 (Sum.inl (encodeExpandQueryBytes transcriptExpandDomainTag seed (UInt64.ofNat j))) with
      | some d => (d, PallasFp.zero, VestaFp.zero)
      | none => (prefill (Sum.inl (encodeExpandQueryBytes transcriptExpandDomainTag seed (UInt64.ofNat j)))).getD default := by
  let f : Nat → NovaROAns := fun i =>
    match stP.1 (Sum.inl (encodeExpandQueryBytes transcriptExpandDomainTag seed (UInt64.ofNat i))) with
    | some d => (d, PallasFp.zero, VestaFp.zero)
    | none => (prefill (Sum.inl (encodeExpandQueryBytes transcriptExpandDomainTag seed (UInt64.ofNat i)))).getD default
  change (List.map f (List.range n))[j]'(by simp [hj]) = f j
  rw [List.getElem_map, List.getElem_range]

lemma effectiveExpandTape_support_agree {γ : Type}
    (rem : OracleComp NovaROSpec γ)
    (stP : DetROState NovaROSpec.Domain NovaROAns NovaROSpec)
    (pA pAB : NovaROSpec.Domain → Option NovaROAns)
    (seed : Digest32) (n : Nat)
    (hInvAB : ∀ q a, pAB q = some a → stP.1 q = none ∨ stP.1 q = some (projNovaROAns q a))
    (hCov : ∀ j < n,
      let q : NovaROSpec.Domain := Sum.inl (encodeExpandQueryBytes transcriptExpandDomainTag seed (UInt64.ofNat j))
      stP.1 q ≠ none ∨ (∃ a, pA q = some a ∧ pAB q = some a))
    {res : γ × DetROState NovaROSpec.Domain NovaROAns NovaROSpec}
    (hMem : res ∈ support ((simulateQ (lazyPrefillROImpl pAB) rem).run stP)) :
    ∀ j (hj : j < n),
      let q : NovaROSpec.Domain := Sum.inl (encodeExpandQueryBytes transcriptExpandDomainTag seed (UInt64.ofNat j))
      res.2.1 q = none ∨ res.2.1 q = some ((effectiveExpandTape stP pA seed n)[j]'(by rw [effectiveExpandTape_length]; exact hj)).1 := by
  intro j hj
  dsimp only
  have hSup := lazyPrefillROImpl_support_agrees pAB rem stP hInvAB hMem
  set q : NovaROSpec.Domain := Sum.inl (encodeExpandQueryBytes transcriptExpandDomainTag seed (UInt64.ofNat j))
  rw [effectiveExpandTape_getElem stP pA seed n j hj]
  cases hC : stP.1 q with
  | some d =>
      exact Or.inr (hSup.1 q d hC)
  | none =>
      rcases hCov j hj with hNe | ⟨a, hpA, hpAB⟩
      · exact absurd hC hNe
      · simp only [hpA, Option.getD_some]
        exact hSup.2 q a hpAB

lemma prefill_B_support_agree {γ : Type}
    (rem : OracleComp NovaROSpec γ)
    (stP : DetROState NovaROSpec.Domain NovaROAns NovaROSpec)
    (pA : NovaROSpec.Domain → Option NovaROAns)
    (seedB : Digest32) (M : Nat) (hM : M ≤ UInt64.size)
    (valsB : List NovaROAns) (hLenB : valsB.length = M)
    (hCB : ∀ q ∈ expandKeys seedB M, stP.1 q = none)
    (hInvA : ∀ q a, pA q = some a → stP.1 q = none ∨ stP.1 q = some (projNovaROAns q a))
    {res : γ × DetROState NovaROSpec.Domain NovaROAns NovaROSpec}
    (hMem : res ∈ support ((simulateQ (lazyPrefillROImpl (insertPrefillKeys pA (expandKeys seedB M) valsB)) rem).run stP)) :
    ∀ j (hj : j < M),
      let q : NovaROSpec.Domain := Sum.inl (encodeExpandQueryBytes transcriptExpandDomainTag seedB (UInt64.ofNat j))
      res.2.1 q = none ∨ res.2.1 q = some (valsB[j]'(by omega)).1 := by
  have hNdB := expandKeys_nodup seedB M hM
  have hInvAB : ∀ q a, insertPrefillKeys pA (expandKeys seedB M) valsB q = some a →
      stP.1 q = none ∨ stP.1 q = some (projNovaROAns q a) := by
    intro q a hq
    by_cases hMemB : q ∈ expandKeys seedB M
    · exact Or.inl (hCB q hMemB)
    · rw [insertPrefillKeys_not_mem hMemB] at hq
      exact hInvA q a hq
  have hSup := lazyPrefillROImpl_support_agrees _ rem stP hInvAB hMem
  intro j hj
  set q : NovaROSpec.Domain := Sum.inl (encodeExpandQueryBytes transcriptExpandDomainTag seedB (UInt64.ofNat j))
  have hIdx : (expandKeys seedB M)[j]'(by rw [expandKeys_length]; exact hj) = q :=
    expandKeys_getElem seedB M j (by rw [expandKeys_length]; exact hj)
  have hPB : insertPrefillKeys pA (expandKeys seedB M) valsB q = some (valsB[j]'(by omega)) := by
    rw [← hIdx]
    exact insertPrefillKeys_mem hNdB (by rw [expandKeys_length]; exact hLenB) j (by rw [expandKeys_length]; exact hj)
  exact hSup.2 q (valsB[j]'(by omega)) hPB

/-- **Master Prefill Split (`prefill_runDetState_split`)**: after any prefix `pref` of length
`b + 1` where `detPrefixRun pref oa initSt = .inr (rem, stP)`, executing the suffix of `oa` on a
fresh `N_max - (b + 1)` tape has the EXACT same output+state distribution as pre-filling ANY
disjoint unqueried key lists `A_keys` and `B_keys` and running `lazyPrefillROImpl`. -/
theorem prefill_runDetState_split {γ : Type} (oa : OracleComp NovaROSpec γ)
    (N_max : Nat) (hQ : OracleComp.IsQueryBoundP oa (fun _ => True) N_max)
    (b : Fin N_max) (pref : List NovaROAns) (hPrefLen : pref.length = b.val + 1)
    {rem : OracleComp NovaROSpec γ} {stP : DetROState NovaROSpec.Domain NovaROAns NovaROSpec}
    (hRun : detPrefixRun pref oa (∅, fun _ => none, #[]) = .inr (rem, stP))
    (A_keys B_keys : List NovaROSpec.Domain)
    (hNdA : A_keys.Nodup) (hNdB : B_keys.Nodup)
    (hCA : ∀ q ∈ A_keys, stP.1 q = none) (hCB : ∀ q ∈ B_keys, stP.1 q = none)
    (hDisj : ∀ q ∈ B_keys, q ∉ A_keys) :
    (fun tail => runDetState projNovaROAns (pref ++ tail) oa (∅, fun _ => none, #[])) <$>
      sampleTape NovaROAns (N_max - (b.val + 1))
      =ᵈ
    (do
      let valsA ← sampleTape NovaROAns A_keys.length
      let valsB ← sampleTape NovaROAns B_keys.length
      let pAB := insertPrefillKeys (insertPrefillKeys (fun _ => none) A_keys valsA) B_keys valsB
      (simulateQ (lazyPrefillROImpl pAB) rem).run stP) := by
  have hQRem := detPrefixRun_isQueryBoundP pref oa (∅, fun _ => none, #[]) N_max hQ (by simp)
  rw [hRun] at hQRem
  rcases hQRem with ⟨hStSz, hRemBound⟩
  have hRemBound' : OracleComp.IsQueryBoundP rem (fun _ => True) (N_max - (b.val + 1)) := by
    simpa [hPrefLen] using hRemBound
  have hEqDet : ∀ tail : List NovaROAns,
      runDetState projNovaROAns (pref ++ tail) oa (∅, fun _ => none, #[]) =
      ((simulateQ (detStepROTape projNovaROAns (pref ++ tail)) rem).run stP).run := by
    intro tail
    have hEq := detPrefixRun_eq_detStepROTape pref tail oa (∅, fun _ => none, #[]) (by simp)
    rw [hRun] at hEq
    exact hEq.2
  have hMapEq : ((fun tail => runDetState projNovaROAns (pref ++ tail) oa (∅, fun _ => none, #[])) <$>
        sampleTape NovaROAns (N_max - (b.val + 1))) =
      ((fun tail => ((simulateQ (detStepROTape projNovaROAns (pref ++ tail)) rem).run stP).run) <$>
        sampleTape NovaROAns (N_max - (b.val + 1))) := by
    congr 1; funext tail; exact hEqDet tail
  rw [hMapEq]
  have hLazy0 := (lazyPrefillROImpl_none_eq_sampleTape pref rem stP (N_max - (b.val + 1))
    hRemBound' (by omega)).symm
  have hSz0 : stP.2.2.size - pref.length + (N_max - (b.val + 1)) = N_max - (b.val + 1) := by omega
  rw [hSz0] at hLazy0
  refine hLazy0.trans ?_
  refine (lazyPrefillROImpl_prefill_list (fun _ => none) A_keys hNdA (fun _ _ => rfl) rem stP hCA).symm.trans ?_
  refine EvalDistEq.bind_right _ fun valsA => ?_
  exact (lazyPrefillROImpl_prefill_list (insertPrefillKeys (fun _ => none) A_keys valsA) B_keys
    hNdB (fun q hq => by rw [insertPrefillKeys_not_mem (hDisj q hq)]) rem stP hCB).symm

/-- **One-Shot Suffix Event Bound (`prefill_split_prEvent_le`)**: reduces a suffix event `E` on
`runDetState projNovaROAns (pref ++ tail) oa (∅, fun _ => none, #[])` to a pure event
`P_B valsA valsB` on the independent pre-filled tape `valsB` (uniform over
`sampleTape NovaROAns B_keys.length`), uniformly over `valsA`. -/
theorem prefill_split_prEvent_le {γ : Type} (oa : OracleComp NovaROSpec γ)
    (N_max : Nat) (hQ : OracleComp.IsQueryBoundP oa (fun _ => True) N_max)
    (b : Fin N_max) (pref : List NovaROAns) (hPrefLen : pref.length = b.val + 1)
    {rem : OracleComp NovaROSpec γ} {stP : DetROState NovaROSpec.Domain NovaROAns NovaROSpec}
    (hRun : detPrefixRun pref oa (∅, fun _ => none, #[]) = .inr (rem, stP))
    (A_keys B_keys : List NovaROSpec.Domain)
    (hNdA : A_keys.Nodup) (hNdB : B_keys.Nodup)
    (hCA : ∀ q ∈ A_keys, stP.1 q = none) (hCB : ∀ q ∈ B_keys, stP.1 q = none)
    (hDisj : ∀ q ∈ B_keys, q ∉ A_keys)
    (E : γ × DetROState NovaROSpec.Domain NovaROAns NovaROSpec → Prop)
    (P_B : List NovaROAns → List NovaROAns → Prop) (bound : ℝ≥0∞)
    (hImpl : ∀ valsA valsB, valsA.length = A_keys.length → valsB.length = B_keys.length →
      let pAB := insertPrefillKeys (insertPrefillKeys (fun _ => none) A_keys valsA) B_keys valsB
      ∀ res ∈ support ((simulateQ (lazyPrefillROImpl pAB) rem).run stP),
        E res → P_B valsA valsB)
    (hBound : ∀ valsA, valsA.length = A_keys.length →
      Pr{let valsB ← sampleTape NovaROAns B_keys.length}[P_B valsA valsB] ≤ bound) :
    Pr{let tail ← sampleTape NovaROAns (N_max - (b.val + 1))}[
      E (runDetState projNovaROAns (pref ++ tail) oa (∅, fun _ => none, #[]))] ≤ bound := by
  classical
  let : MeasurableSpace (List NovaROAns) := ⊤
  let : MeasurableSpace (γ × DetROState NovaROSpec.Domain NovaROAns NovaROSpec) := ⊤
  have hMap : Pr{let tail ← sampleTape NovaROAns (N_max - (b.val + 1))}[
      E (runDetState projNovaROAns (pref ++ tail) oa (∅, fun _ => none, #[]))] =
      Pr{let res ← (fun tail => runDetState projNovaROAns (pref ++ tail) oa (∅, fun _ => none, #[])) <$>
        sampleTape NovaROAns (N_max - (b.val + 1))}[E res] :=
    (prEvent_map_eq _ _ _).symm
  rw [hMap, prEvent_congr (prefill_runDetState_split oa N_max hQ b pref hPrefLen hRun
    A_keys B_keys hNdA hNdB hCA hCB hDisj)]
  rw [prEvent_bind_eq_lintegral_of_discrete]
  calc (∫⁻ valsA : List NovaROAns,
        Pr{let res ← (do
            let valsB ← sampleTape NovaROAns B_keys.length
            let pAB := insertPrefillKeys (insertPrefillKeys (fun _ => none) A_keys valsA) B_keys valsB
            (simulateQ (lazyPrefillROImpl pAB) rem).run stP)}[E res]
        ∂𝒟[sampleTape NovaROAns A_keys.length])
      ≤ ∫⁻ _ : List NovaROAns, bound ∂𝒟[sampleTape NovaROAns A_keys.length] := by
        refine MeasureTheory.lintegral_mono_ae
          (evalDist.ae_of_forall_mem_support _ _ MeasurableSet.of_discrete fun valsA hValsA => ?_)
        have hLenA := sampleTape_length NovaROAns A_keys.length hValsA
        rw [prEvent_bind_eq_lintegral_of_discrete]
        calc (∫⁻ valsB : List NovaROAns,
              Pr{let res ← (simulateQ (lazyPrefillROImpl
                (insertPrefillKeys (insertPrefillKeys (fun _ => none) A_keys valsA) B_keys valsB)) rem).run stP}[E res]
              ∂𝒟[sampleTape NovaROAns B_keys.length])
            ≤ ∫⁻ valsB : List NovaROAns,
              (if P_B valsA valsB then (1 : ℝ≥0∞) else 0)
              ∂𝒟[sampleTape NovaROAns B_keys.length] := by
              refine MeasureTheory.lintegral_mono_ae
                (evalDist.ae_of_forall_mem_support _ _ MeasurableSet.of_discrete fun valsB hValsB => ?_)
              have hLenB := sampleTape_length NovaROAns B_keys.length hValsB
              let m := (simulateQ (lazyPrefillROImpl
                (insertPrefillKeys (insertPrefillKeys (fun _ => none) A_keys valsA) B_keys valsB)) rem).run stP
              change Pr{let res ← m}[E res] ≤ if P_B valsA valsB then 1 else 0
              by_cases hP : P_B valsA valsB
              · rw [ite_eq_left hP, prEvent_eq_evalDist_of_discrete, ← evalDist_apply_univ_eq_one (mx := m)]
                exact MeasureTheory.measure_mono (Set.subset_univ _)
              · rw [ite_eq_right hP, prEvent_eq_evalDist_of_discrete]
                refine le_of_eq (MeasureTheory.measure_mono_null (t := (support m)ᶜ) ?_ ?_)
                · intro res hE hSupp
                  exact hP (hImpl valsA valsB hLenA hLenB res hSupp hE)
                · have hAe := evalDist.ae_of_forall_mem_support m (fun x => x ∈ support m)
                    MeasurableSet.of_discrete (fun _ h => h)
                  rwa [MeasureTheory.ae_iff] at hAe
          _ = Pr{let valsB ← sampleTape NovaROAns B_keys.length}[P_B valsA valsB] := by
              rw [prEvent_eq_evalDist_of_discrete]
              have hEq : (fun valsB : List NovaROAns => if P_B valsA valsB then (1 : ℝ≥0∞) else 0) =
                  Set.indicator {valsB | P_B valsA valsB} (fun _ => 1) := by ext v; simp [Set.indicator]
              rw [hEq, MeasureTheory.lintegral_indicator_const MeasurableSet.of_discrete, one_mul]
          _ ≤ bound := hBound valsA hLenA
    _ = bound := by
        rw [MeasureTheory.lintegral_const, evalDist_apply_univ_eq_one, mul_one]

/-! ### Per-Attempt `romSampleFromBase` & `romSampleArrayFromBase` Cache-Agreement Lemmas -/

lemma uint64_ofNat_add (a b : Nat) :
    UInt64.ofNat (a + b) = UInt64.ofNat a + UInt64.ofNat b := by
  rw [← UInt64.toNat_inj]
  rw [UInt64.toNat_add, UInt64.toNat_ofNat', UInt64.toNat_ofNat', UInt64.toNat_ofNat', Nat.add_mod]

lemma uint64_add_one_add_ofNat (ctr : UInt64) (n : Nat) :
    (ctr + 1) + UInt64.ofNat n = ctr + UInt64.ofNat (n + 1) := by
  rw [uint64_ofNat_add]
  change (ctr + 1) + UInt64.ofNat n = ctr + (UInt64.ofNat n + 1)
  ac_rfl

lemma firstAcceptedFromTape_rest_le {F : Type} (modLimbs : Limbs4) (ofCanonical : Limbs4 → F)
    (nonZero : Bool) : ∀ (rem : Nat) (tapeB : List NovaROAns) {v : F} {rest : List NovaROAns},
    firstAcceptedFromTape modLimbs ofCanonical nonZero rem tapeB = some (v, rest) →
    rest.length < tapeB.length ∧ tapeB.length - rest.length ≤ rem ∧ rest = tapeB.drop (tapeB.length - rest.length)
  | 0, _, _, _, h => by simp [firstAcceptedFromTape] at h
  | _ + 1, [], _, _, h => by simp [firstAcceptedFromTape] at h
  | rem + 1, a :: restB, v, rest, h => by
      simp only [firstAcceptedFromTape] at h
      split_ifs at h with hAcc
      · injection h with hp; injection hp with _ hRest
        subst hRest
        refine ⟨by simp, by simp, ?_⟩
        simp
      · rcases firstAcceptedFromTape_rest_le modLimbs ofCanonical nonZero rem restB h with ⟨h1, h2, h3⟩
        refine ⟨by simp; omega, by simp; omega, ?_⟩
        have hSub : (a :: restB).length - rest.length = (restB.length - rest.length) + 1 := by simp; omega
        rw [hSub, List.drop_succ_cons]
        exact h3

lemma romSampleFromBase_eq_firstAccepted {F : Type}
    (modLimbs : Limbs4) (ofCanonical : Limbs4 → F) (fallback : F)
    (nonZero : Bool) (seed : Digest32) (tape : List NovaROAns)
    {stV : DetROState NovaROSpec.Domain NovaROAns NovaROSpec}
    {logV : Array NovaROSpec.Domain}
    (hAllSome : ∀ q ∈ logV.toList, ∃ b, stV.2.1 q = some b) :
    ∀ (rem : Nat) (ctr : UInt64) (tapeB : List NovaROAns) (hLen : rem ≤ tapeB.length),
      (∀ j (hj : j < rem),
        let q : NovaROSpec.Domain := Sum.inl (encodeExpandQueryBytes transcriptExpandDomainTag seed (ctr + UInt64.ofNat j))
        stV.1 q = none ∨ stV.1 q = some (tapeB[j]'(by omega)).1) →
      ∀ (log₀ : Array NovaROSpec.Domain) (st₀ : DetROState NovaROSpec.Domain NovaROAns NovaROSpec)
        {x : F} {nextCtr : UInt64} {log₁ : Array NovaROSpec.Domain}
        {st₁ : DetROState NovaROSpec.Domain NovaROAns NovaROSpec},
        TapeInv projNovaROAns tape st₀ →
        ((simulateQ (detLogShaImpl projNovaROAns tape)
          (romSampleFromBase modLimbs ofCanonical fallback nonZero transcriptExpandDomainTag seed ctr rem)).run log₀).run st₀ =
          (((x, nextCtr), log₁), st₁) →
        DetTraceExtends projNovaROAns tape st₁ stV log₁ logV →
        match firstAcceptedFromTape modLimbs ofCanonical nonZero rem tapeB with
        | some (v, rest) =>
            x = v ∧
            nextCtr = ctr + UInt64.ofNat (tapeB.length - rest.length) ∧
            log₀.size < log₁.size ∧
            tapeB.length - rest.length = log₁.size - log₀.size ∧
            (∀ minBirth,
              (∀ j < log₁.size - log₀.size, ∀ b,
                stV.2.1 (Sum.inl (encodeExpandQueryBytes transcriptExpandDomainTag seed (ctr + UInt64.ofNat j))) = some b →
                minBirth < b) →
              decodeSampleFromBase modLimbs ofCanonical nonZero minBirth
                (logV.toList.filterMap stV.2.1) stV.2.2.toList log₀.size rem = some (v, log₁.size))
        | none =>
            x = fallback ∧
            nextCtr = ctr + UInt64.ofNat rem ∧
            log₁.size = log₀.size + rem ∧
            (∀ minBirth,
              decodeSampleFromBase modLimbs ofCanonical nonZero minBirth
                (logV.toList.filterMap stV.2.1) stV.2.2.toList log₀.size rem = none)
  | 0, ctr, tapeB, _, _, log₀, st₀, x, nextCtr, log₁, st₁, _, hRun, _ => by
      simp only [romSampleFromBase_zero, simulateQ_pure, StateT.run_pure] at hRun
      rcases hRun with ⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl⟩
      simp [firstAcceptedFromTape, decodeSampleFromBase]
  | rem + 1, ctr, [], hLen, _, _, _, _, _, _, _, _, _, _ => by
      simp at hLen
  | rem + 1, ctr, a :: restB, hLen, hAgree, log₀, st₀, x, nextCtr, log₁, st₁, hInv0, hRun, hExt => by
      set q : NovaROSpec.Domain := Sum.inl (encodeExpandQueryBytes transcriptExpandDomainTag seed ctr)
      have hStep := detLogShaImpl_query projNovaROAns tape (encodeExpandQueryBytes transcriptExpandDomainTag seed ctr) log₀ st₀
      have hQExt := detLogShaImpl_extends projNovaROAns tape
        (liftM (OracleSpec.query (spec := Sha256ROSpec) (encodeExpandQueryBytes transcriptExpandDomainTag seed ctr))) log₀ hInv0
      cases hD : StateT.run (detStepROTape projNovaROAns tape q) st₀ with
      | mk d stMid =>
        have hMid : ((simulateQ (detLogShaImpl projNovaROAns tape)
            (liftM (OracleSpec.query (spec := Sha256ROSpec) (encodeExpandQueryBytes transcriptExpandDomainTag seed ctr)))).run log₀).run st₀ =
            (((d : Digest32), log₀.push q), stMid) := by
          rw [hD] at hStep; exact hStep
        have hInvMid : TapeInv projNovaROAns tape stMid := by
          have hQ := hQExt.1
          change DetTraceExtends projNovaROAns tape st₀
            (((simulateQ (detLogShaImpl projNovaROAns tape)
              (liftM (OracleSpec.query (spec := Sha256ROSpec) (encodeExpandQueryBytes transcriptExpandDomainTag seed ctr)))).run log₀).run st₀).2
            log₀
            (((simulateQ (detLogShaImpl projNovaROAns tape)
              (liftM (OracleSpec.query (spec := Sha256ROSpec) (encodeExpandQueryBytes transcriptExpandDomainTag seed ctr)))).run log₀).run st₀).1.2 at hQ
          rw [hMid] at hQ; exact hQ.2.1
        have hDropMid : ∀ q' ∈ (log₀.push q).toList.drop log₀.size, ∃ b < stMid.2.2.size,
            stMid.2.1 q' = some b ∧ stMid.1.toFn q' = some (projNovaROAns q' (tape[b]?.getD default)) := by
          have hQ2 := hQExt.2
          change ∀ q' ∈ (((simulateQ (detLogShaImpl projNovaROAns tape)
              (liftM (OracleSpec.query (spec := Sha256ROSpec) (encodeExpandQueryBytes transcriptExpandDomainTag seed ctr)))).run log₀).run st₀).1.2.toList.drop log₀.size,
            ∃ b < (((simulateQ (detLogShaImpl projNovaROAns tape)
              (liftM (OracleSpec.query (spec := Sha256ROSpec) (encodeExpandQueryBytes transcriptExpandDomainTag seed ctr)))).run log₀).run st₀).2.2.2.size,
            (((simulateQ (detLogShaImpl projNovaROAns tape)
              (liftM (OracleSpec.query (spec := Sha256ROSpec) (encodeExpandQueryBytes transcriptExpandDomainTag seed ctr)))).run log₀).run st₀).2.2.1 q' = some b ∧
            (((simulateQ (detLogShaImpl projNovaROAns tape)
              (liftM (OracleSpec.query (spec := Sha256ROSpec) (encodeExpandQueryBytes transcriptExpandDomainTag seed ctr)))).run log₀).run st₀).2.1.toFn q' =
              some (projNovaROAns q' (tape[b]?.getD default)) at hQ2
          rw [hMid] at hQ2; exact hQ2
        rw [romSampleFromBase_succ, detLogShaImpl_bind] at hRun
        rw [hMid] at hRun
        dsimp only at hRun
        have hExtMid : DetTraceExtends projNovaROAns tape stMid stV (log₀.push q) logV := by
          let progRem :=
            let l := bytesTo255BitLimbs4 d.toByteArray
            if Limbs4.lt l modLimbs && (!nonZero || !limbs4IsZero l) then
              pure (ofCanonical l, ctr + 1)
            else
              romSampleFromBase modLimbs ofCanonical fallback nonZero transcriptExpandDomainTag seed (ctr + 1) rem
          have hRemExt := (detLogShaImpl_extends projNovaROAns tape progRem (log₀.push q) hInvMid).1
          change DetTraceExtends projNovaROAns tape stMid
            (((simulateQ (detLogShaImpl projNovaROAns tape) progRem).run (log₀.push q)).run stMid).2
            (log₀.push q)
            (((simulateQ (detLogShaImpl projNovaROAns tape) progRem).run (log₀.push q)).run stMid).1.2 at hRemExt
          change ((simulateQ (detLogShaImpl projNovaROAns tape) progRem).run (log₀.push q)).run stMid =
            (((x, nextCtr), log₁), st₁) at hRun
          rw [hRun] at hRemExt
          exact detTraceExtends_trans hRemExt hExt
        obtain ⟨b0, hb0Lt, _, hSlot0, hbq0, hCache0, hArr0⟩ :=
          detTraceExtends_at_log_idx hExtMid ⟨#[q], by simp⟩ hDropMid rfl hAllSome
        have hdEqTape : d = (tape[b0]?.getD default).1 := by
          have hqMem : q ∈ (log₀.push q).toList.drop log₀.size := by
            rw [Array.toList_push, List.drop_left' (by simp)]; simp
          obtain ⟨b', _, hqb', hqCache1⟩ := hDropMid q hqMem
          have hqb'V := (hExtMid.2.2.2.2 q b' hqb').1
          have hbEq : b' = b0 := Option.some.inj (hqb'V.symm.trans hbq0)
          subst hbEq
          cases hC0 : st₀.1.toFn q with
          | some w =>
              rw [detStepROTape_eq_cached projNovaROAns tape q st₀ hC0] at hD
              rcases Prod.mk.inj hD with ⟨rfl, rfl⟩
              rw [hC0] at hqCache1; injection hqCache1
          | none =>
              rw [detStepROTape_eq_fresh projNovaROAns tape q st₀ hC0] at hD
              rcases Prod.mk.inj hD with ⟨hv, hst⟩
              rw [← hv]
              have hb0Eq : b' = st₀.2.2.size := by
                rw [← hst] at hqb'; simp [Function.update] at hqb'; exact hqb'.symm
              rw [← hb0Eq]; rfl
        have hAg0 := hAgree 0 (Nat.zero_lt_succ rem)
        have hCtr0 : ctr + UInt64.ofNat 0 = ctr := by
          rw [← UInt64.toNat_inj, UInt64.toNat_add, UInt64.toNat_ofNat']; simp
        rw [hCtr0] at hAg0
        have hdEqA : d = a.1 := by
          rcases hAg0 with hNone | hSome
          · rw [hCache0] at hNone; cases hNone
          · rw [hCache0] at hSome; injection hSome with hEq; rw [hdEqTape]; exact hEq
        have hAns0 : stV.2.2.toList[b0]? = some (tape[b0]?.getD default) := by simpa using hArr0
        have hAccEq : (Limbs4.lt (bytesTo255BitLimbs4 d.toByteArray) modLimbs &&
            (!nonZero || !limbs4IsZero (bytesTo255BitLimbs4 d.toByteArray))) =
            digestAccepted modLimbs nonZero a.1 := by
          rw [hdEqA]; rfl
        by_cases hAcc : digestAccepted modLimbs nonZero a.1 = true
        · simp only [firstAcceptedFromTape, hAcc, ↓reduceIte]
          have hCond : (Limbs4.lt (bytesTo255BitLimbs4 d.toByteArray) modLimbs &&
              (!nonZero || !limbs4IsZero (bytesTo255BitLimbs4 d.toByteArray))) = true := by
            rw [hAccEq, hAcc]
          simp only [hCond, ↓reduceIte, simulateQ_pure, StateT.run_pure] at hRun
          rcases hRun with ⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl⟩
          refine ⟨by rw [hdEqA], ?_, by simp, by simp, fun minBirth hMin => ?_⟩
          · have : (a :: restB).length - restB.length = 1 := by simp
            rw [this]; rfl
          · have hMin0 : minBirth < b0 := hMin 0 (by simp) b0 (by simpa [q, hCtr0] using hbq0)
            unfold decodeSampleFromBase
            rw [hSlot0, Option.bind_eq_bind, Option.bind_some, ite_eq_right (by simp [hMin0]),
              hAns0, Option.bind_eq_bind, Option.bind_some]
            dsimp only
            have hCondT : (Limbs4.lt (bytesTo255BitLimbs4 (tape[b0]?.getD default).1.toByteArray) modLimbs &&
                (!nonZero || !limbs4IsZero (bytesTo255BitLimbs4 (tape[b0]?.getD default).1.toByteArray))) = true := by
              rw [← hdEqTape]; exact hCond
            rw [ite_eq_left hCondT, ← hdEqTape, hdEqA, Array.size_push]
        · have hAccF : digestAccepted modLimbs nonZero a.1 = false := Bool.eq_false_iff.mpr hAcc
          simp only [firstAcceptedFromTape, hAccF, Bool.false_eq_true, ↓reduceIte]
          have hCond : (Limbs4.lt (bytesTo255BitLimbs4 d.toByteArray) modLimbs &&
              (!nonZero || !limbs4IsZero (bytesTo255BitLimbs4 d.toByteArray))) = false := by
            rw [hAccEq, hAccF]
          simp only [hCond, Bool.false_eq_true, ↓reduceIte] at hRun
          have hLenR : rem ≤ restB.length := by simp at hLen; omega
          have hAgreeRest : ∀ j (hj : j < rem),
              let q' : NovaROSpec.Domain := Sum.inl (encodeExpandQueryBytes transcriptExpandDomainTag seed ((ctr + 1) + UInt64.ofNat j))
              stV.1 q' = none ∨ stV.1 q' = some (restB[j]'(by omega)).1 := by
            intro j hj
            rw [uint64_add_one_add_ofNat]
            simpa using hAgree (j + 1) (by omega)
          have hIH := romSampleFromBase_eq_firstAccepted modLimbs ofCanonical fallback nonZero seed tape hAllSome
            rem (ctr + 1) restB hLenR hAgreeRest (log₀.push q) stMid hInvMid hRun hExt
          cases hFA : firstAcceptedFromTape modLimbs ofCanonical nonZero rem restB with
          | some p =>
              rcases p with ⟨v, rest⟩
              rw [hFA] at hIH
              rcases hIH with ⟨rfl, hCtr, hLogLt, hDiff, hDec⟩
              have hRestLt := (firstAcceptedFromTape_rest_le modLimbs ofCanonical nonZero rem restB hFA).1
              have hSub : (a :: restB).length - rest.length = (restB.length - rest.length) + 1 := by
                simp; omega
              refine ⟨rfl, ?_, by simp at hLogLt; omega, by simp at hDiff hLogLt; omega, fun minBirth hMin => ?_⟩
              · rw [hCtr, hSub, uint64_add_one_add_ofNat]
              · have hMin0 : minBirth < b0 := hMin 0 (by simp at hLogLt; omega) b0 (by simpa [q, hCtr0] using hbq0)
                have hMinRest : ∀ j < log₁.size - (log₀.push q).size, ∀ b,
                    stV.2.1 (Sum.inl (encodeExpandQueryBytes transcriptExpandDomainTag seed ((ctr + 1) + UInt64.ofNat j))) = some b →
                    minBirth < b := by
                  intro j hj b hb
                  rw [uint64_add_one_add_ofNat] at hb
                  exact hMin (j + 1) (by simp at hj ⊢; omega) b hb
                unfold decodeSampleFromBase
                rw [hSlot0, Option.bind_eq_bind, Option.bind_some, ite_eq_right (by simp [hMin0]),
                  hAns0, Option.bind_eq_bind, Option.bind_some]
                dsimp only
                have hCondF : (Limbs4.lt (bytesTo255BitLimbs4 (tape[b0]?.getD default).1.toByteArray) modLimbs &&
                    (!nonZero || !limbs4IsZero (bytesTo255BitLimbs4 (tape[b0]?.getD default).1.toByteArray))) = false := by
                  rw [← hdEqTape]; exact hCond
                rw [ite_eq_right (by rw [hCondF]; decide)]
                simpa [Array.size_push] using hDec minBirth hMinRest
          | none =>
              rw [hFA] at hIH
              rcases hIH with ⟨rfl, hCtr, hLogEq, hDec⟩
              refine ⟨rfl, ?_, by simp at hLogEq; omega, fun minBirth => ?_⟩
              · rw [hCtr, uint64_add_one_add_ofNat]
              · unfold decodeSampleFromBase
                rw [hSlot0, Option.bind_eq_bind, Option.bind_some]
                by_cases hMin0 : minBirth < b0
                · rw [ite_eq_right (by simp [hMin0]), hAns0, Option.bind_eq_bind, Option.bind_some]
                  dsimp only
                  have hCondF : (Limbs4.lt (bytesTo255BitLimbs4 (tape[b0]?.getD default).1.toByteArray) modLimbs &&
                      (!nonZero || !limbs4IsZero (bytesTo255BitLimbs4 (tape[b0]?.getD default).1.toByteArray))) = false := by
                    rw [← hdEqTape]; exact hCond
                  rw [ite_eq_right (by rw [hCondF]; decide)]
                  simpa [Array.size_push] using hDec minBirth
                · rw [ite_eq_left (by simp [hMin0])]

lemma sampleSeqArrayFromTape_rest_le {F : Type} (modLimbs : Limbs4) (ofCanonical : Limbs4 → F)
    (maxAtt : Nat) : ∀ (m : Nat) (tapeB : List NovaROAns) {xs : Array F} {rest : List NovaROAns},
    sampleSeqArrayFromTape modLimbs ofCanonical maxAtt m tapeB = some (xs, rest) →
    rest.length ≤ tapeB.length ∧ tapeB.length - rest.length ≤ m * maxAtt ∧
      rest = tapeB.drop (tapeB.length - rest.length)
  | 0, tapeB, xs, rest, h => by
      simp only [sampleSeqArrayFromTape, Option.some.injEq, Prod.mk.injEq] at h
      rcases h with ⟨_, rfl⟩
      simp
  | m + 1, tapeB, xs, rest, h => by
      unfold sampleSeqArrayFromTape at h
      cases h1 : sampleSeqArrayFromTape modLimbs ofCanonical maxAtt m tapeB with
      | none => simp [h1] at h
      | some p1 =>
          rcases p1 with ⟨xs1, rest1⟩
          simp only [h1, Bind.bind, Option.bind] at h
          cases h2 : firstAcceptedFromTape modLimbs ofCanonical false maxAtt rest1 with
          | none => simp [h2] at h
          | some p2 =>
              rcases p2 with ⟨x, rest2⟩
              simp only [h2, Option.some.injEq, Prod.mk.injEq] at h
              rcases h with ⟨_, rfl⟩
              rcases sampleSeqArrayFromTape_rest_le modLimbs ofCanonical maxAtt m tapeB h1 with ⟨ha1, ha2, ha3⟩
              rcases firstAcceptedFromTape_rest_le modLimbs ofCanonical false maxAtt rest1 h2 with ⟨hb1, hb2, hb3⟩
              refine ⟨by omega, ?_, ?_⟩
              · rw [Nat.succ_mul]; omega
              · calc rest2 = rest1.drop (rest1.length - rest2.length) := hb3
                  _ = (tapeB.drop (tapeB.length - rest1.length)).drop (rest1.length - rest2.length) := by
                        conv_lhs => arg 2; rw [ha3]
                  _ = tapeB.drop ((tapeB.length - rest1.length) + (rest1.length - rest2.length)) := List.drop_drop
                  _ = tapeB.drop (tapeB.length - rest2.length) := by congr 1; omega

lemma romSampleArrayFromBase_eq_sampleSeqArray {F : Type}
    (modLimbs : Limbs4) (ofCanonical : Limbs4 → F) (fallback : F)
    (seed : Digest32) (tape : List NovaROAns)
    {stV : DetROState NovaROSpec.Domain NovaROAns NovaROSpec}
    {logV : Array NovaROSpec.Domain}
    (hAllSome : ∀ q ∈ logV.toList, ∃ b, stV.2.1 q = some b) :
    ∀ (m : Nat) (initCtr : UInt64) (tapeB : List NovaROAns)
      (hLen : m * transcriptSqueezeMaxAttempts ≤ tapeB.length),
      (∀ j (hj : j < m * transcriptSqueezeMaxAttempts),
        let q : NovaROSpec.Domain := Sum.inl (encodeExpandQueryBytes transcriptExpandDomainTag seed (initCtr + UInt64.ofNat j))
        stV.1 q = none ∨ stV.1 q = some (tapeB[j]'(by omega)).1) →
      ∀ (log₀ : Array NovaROSpec.Domain) (st₀ : DetROState NovaROSpec.Domain NovaROAns NovaROSpec)
        {xs : Array F} {nextCtr : UInt64} {log₁ : Array NovaROSpec.Domain}
        {st₁ : DetROState NovaROSpec.Domain NovaROAns NovaROSpec},
        TapeInv projNovaROAns tape st₀ →
        ((simulateQ (detLogShaImpl projNovaROAns tape)
          (romSampleArrayFromBase modLimbs ofCanonical fallback transcriptExpandDomainTag seed initCtr m)).run log₀).run st₀ =
          (((xs, nextCtr), log₁), st₁) →
        DetTraceExtends projNovaROAns tape st₁ stV log₁ logV →
        match sampleSeqArrayFromTape modLimbs ofCanonical transcriptSqueezeMaxAttempts m tapeB with
        | some (vs, rest) =>
            xs = vs ∧
            nextCtr = initCtr + UInt64.ofNat (tapeB.length - rest.length) ∧
            log₀.size ≤ log₁.size ∧
            tapeB.length - rest.length = log₁.size - log₀.size ∧
            (∀ minBirth,
              (∀ j < log₁.size - log₀.size, ∀ b,
                stV.2.1 (Sum.inl (encodeExpandQueryBytes transcriptExpandDomainTag seed (initCtr + UInt64.ofNat j))) = some b →
                minBirth < b) →
              decodeSampleArrayFromBase modLimbs ofCanonical minBirth
                (logV.toList.filterMap stV.2.1) stV.2.2.toList log₀.size m = some (vs, log₁.size))
        | none =>
            ∀ minBirth,
              decodeSampleArrayFromBase modLimbs ofCanonical minBirth
                (logV.toList.filterMap stV.2.1) stV.2.2.toList log₀.size m = none
  | 0, initCtr, tapeB, _, _, log₀, st₀, xs, nextCtr, log₁, st₁, _, hRun, _ => by
      simp only [romSampleArrayFromBase_zero, simulateQ_pure, StateT.run_pure] at hRun
      rcases hRun with ⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl⟩
      simp [sampleSeqArrayFromTape, decodeSampleArrayFromBase]
  | m + 1, initCtr, tapeB, hLen, hAgree, log₀, st₀, xs, nextCtr, log₁, st₁, hInv0, hRun, hExt => by
      rw [romSampleArrayFromBase_succ, detLogShaImpl_bind] at hRun
      cases h1 : ((simulateQ (detLogShaImpl projNovaROAns tape)
          (romSampleArrayFromBase modLimbs ofCanonical fallback transcriptExpandDomainTag seed initCtr m)).run log₀).run st₀ with
      | mk r1 stMid =>
        rcases r1 with ⟨⟨xs1, ctr1⟩, logMid⟩
        rw [h1] at hRun
        dsimp only at hRun
        rw [detLogShaImpl_bind] at hRun
        cases h2 : ((simulateQ (detLogShaImpl projNovaROAns tape)
            (romSampleFromBase modLimbs ofCanonical fallback false transcriptExpandDomainTag seed ctr1
              transcriptSqueezeMaxAttempts)).run logMid).run stMid with
        | mk r2 st2 =>
          rcases r2 with ⟨⟨x2, ctr2⟩, log2⟩
          rw [h2] at hRun
          simp only [simulateQ_pure, StateT.run_pure] at hRun
          rcases hRun with ⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl⟩
          have hExt1 : DetTraceExtends projNovaROAns tape st₀ stMid log₀ logMid := by
            have h := (detLogShaImpl_extends projNovaROAns tape
              (romSampleArrayFromBase modLimbs ofCanonical fallback transcriptExpandDomainTag seed initCtr m)
              log₀ hInv0).1
            change DetTraceExtends projNovaROAns tape st₀
              (((simulateQ (detLogShaImpl projNovaROAns tape)
                (romSampleArrayFromBase modLimbs ofCanonical fallback transcriptExpandDomainTag seed initCtr m)).run log₀).run st₀).2
              log₀
              (((simulateQ (detLogShaImpl projNovaROAns tape)
                (romSampleArrayFromBase modLimbs ofCanonical fallback transcriptExpandDomainTag seed initCtr m)).run log₀).run st₀).1.2 at h
            rw [h1] at h; exact h
          have hInvMid : TapeInv projNovaROAns tape stMid := hExt1.2.1
          have hExt2 : DetTraceExtends projNovaROAns tape stMid st₁ logMid log₁ := by
            have h := (detLogShaImpl_extends projNovaROAns tape
              (romSampleFromBase modLimbs ofCanonical fallback false transcriptExpandDomainTag seed ctr1
                transcriptSqueezeMaxAttempts) logMid hInvMid).1
            change DetTraceExtends projNovaROAns tape stMid
              (((simulateQ (detLogShaImpl projNovaROAns tape)
                (romSampleFromBase modLimbs ofCanonical fallback false transcriptExpandDomainTag seed ctr1
                  transcriptSqueezeMaxAttempts)).run logMid).run stMid).2
              logMid
              (((simulateQ (detLogShaImpl projNovaROAns tape)
                (romSampleFromBase modLimbs ofCanonical fallback false transcriptExpandDomainTag seed ctr1
                  transcriptSqueezeMaxAttempts)).run logMid).run stMid).1.2 at h
            rw [h2] at h; exact h
          have hExtMidV : DetTraceExtends projNovaROAns tape stMid stV logMid logV :=
            detTraceExtends_trans hExt2 hExt
          have hMulSucc : (m + 1) * transcriptSqueezeMaxAttempts =
              m * transcriptSqueezeMaxAttempts + transcriptSqueezeMaxAttempts := Nat.succ_mul _ _
          have hLenSucc : m * transcriptSqueezeMaxAttempts + transcriptSqueezeMaxAttempts ≤ tapeB.length := by
            omega
          have hIH1 := romSampleArrayFromBase_eq_sampleSeqArray modLimbs ofCanonical fallback seed tape hAllSome
            m initCtr tapeB (by omega) (fun j hj => hAgree j (by omega)) log₀ st₀ hInv0 h1 hExtMidV
          unfold sampleSeqArrayFromTape
          cases hS1 : sampleSeqArrayFromTape modLimbs ofCanonical transcriptSqueezeMaxAttempts m tapeB with
          | none =>
              rw [hS1] at hIH1
              intro minBirth
              simp [decodeSampleArrayFromBase, hIH1 minBirth]
          | some p1 =>
              rcases p1 with ⟨vs1, rest1⟩
              rw [hS1] at hIH1
              rcases hIH1 with ⟨rfl, rfl, hLogLe1, hDiff1, hDec1⟩
              rcases sampleSeqArrayFromTape_rest_le modLimbs ofCanonical transcriptSqueezeMaxAttempts m tapeB hS1 with
                ⟨hRest1Le, hCons1Le, hRest1Drop⟩
              set cons1 := tapeB.length - rest1.length
              have hRest1Len : transcriptSqueezeMaxAttempts ≤ rest1.length := by omega
              have hAgree2 : ∀ j (hj : j < transcriptSqueezeMaxAttempts),
                  let q : NovaROSpec.Domain := Sum.inl (encodeExpandQueryBytes transcriptExpandDomainTag seed
                    ((initCtr + UInt64.ofNat cons1) + UInt64.ofNat j))
                  stV.1 q = none ∨ stV.1 q = some (rest1[j]'(by omega)).1 := by
                intro j hj
                have hAdd : (initCtr + UInt64.ofNat cons1) + UInt64.ofNat j =
                    initCtr + UInt64.ofNat (cons1 + j) := by
                  rw [uint64_ofNat_add]; ac_rfl
                have hGetRest : (rest1[j]'(by omega)) = tapeB[cons1 + j]'(by omega) := by
                  have hD := List.getElem_drop (xs := tapeB) (i := cons1) (j := j)
                    (h := by rw [List.length_drop]; omega)
                  simpa [← hRest1Drop] using hD
                dsimp only
                rw [hAdd, hGetRest]
                exact hAgree (cons1 + j) (by omega)
              have hIH2 := romSampleFromBase_eq_firstAccepted modLimbs ofCanonical fallback false seed tape hAllSome
                transcriptSqueezeMaxAttempts (initCtr + UInt64.ofNat cons1) rest1 hRest1Len hAgree2
                logMid stMid hInvMid h2 hExt
              dsimp only [Bind.bind, Option.bind]
              cases hS2 : firstAcceptedFromTape modLimbs ofCanonical false transcriptSqueezeMaxAttempts rest1 with
              | none =>
                  rw [hS2] at hIH2
                  intro minBirth
                  unfold decodeSampleArrayFromBase
                  cases hD1 : decodeSampleArrayFromBase modLimbs ofCanonical minBirth
                      (logV.toList.filterMap stV.2.1) stV.2.2.toList log₀.size m with
                  | none => rfl
                  | some p =>
                      rcases p with ⟨ys, pos1⟩
                      dsimp only [Bind.bind, Option.bind]
                      have hPos : pos1 = logMid.size :=
                        (decodeSampleArrayFromBase_spec modLimbs ofCanonical fallback minBirth
                          transcriptExpandDomainTag seed tape hAllSome m initCtr log₀ st₀ hInv0 h1 hExtMidV hD1).2.1
                      rw [hPos, hIH2.2.2.2 minBirth]
              | some p2 =>
                  rcases p2 with ⟨v2, rest2⟩
                  rw [hS2] at hIH2
                  rcases hIH2 with ⟨rfl, rfl, hLogLt2, hDiff2, hDec2⟩
                  have hRest2Lt := (firstAcceptedFromTape_rest_le modLimbs ofCanonical false
                    transcriptSqueezeMaxAttempts rest1 hS2).1
                  have hAddCtr : (initCtr + UInt64.ofNat cons1) + UInt64.ofNat (rest1.length - rest2.length) =
                      initCtr + UInt64.ofNat (tapeB.length - rest2.length) := by
                    have hSum : cons1 + (rest1.length - rest2.length) = tapeB.length - rest2.length := by omega
                    rw [← hSum, uint64_ofNat_add]; ac_rfl
                  have hDiffTot : tapeB.length - rest2.length = log₁.size - log₀.size := by omega
                  refine ⟨rfl, hAddCtr, by omega, hDiffTot, fun minBirth hMin => ?_⟩
                  have hD1 := hDec1 minBirth (fun j hj b hb => hMin j (by omega) b hb)
                  have hD2 := hDec2 minBirth (fun j hj b hb => by
                    have hAdd : (initCtr + UInt64.ofNat cons1) + UInt64.ofNat j =
                        initCtr + UInt64.ofNat (cons1 + j) := by
                      rw [uint64_ofNat_add]; ac_rfl
                    rw [hAdd] at hb
                    exact hMin (cons1 + j) (by omega) b hb)
                  unfold decodeSampleArrayFromBase
                  simp [hD1, hD2]

end BellaNova.Nova.Protocol.CompositionInternal
