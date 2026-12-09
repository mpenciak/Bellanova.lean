module

public import BellaNovaProofs.Nova.Protocol.Internal.CompositionSpartanErr

/-!
# Internal Compression-Boundary Spartan Stages 1–3 Error (`spartanStage4ExtractRun_{primary,secondary}_fail_le`)

Private internal module supporting `BellaNovaProofs.Nova.Protocol.Composition` (Theorem 3.4A):
- Section A: `SlotUniqueBeforeVal` for all Stages 1–3 + `alpha` ratchet slots and the preimage
  bound (`BadPreimagePrefix` + `BadAtSlot`).
- Section B: Generic prefill ratchet root and MLE-zero bounds (`prEvent_ratchet_root_bound_le`,
  `prEvent_ratchet_mle_zero_le`) and Stages 1–3 prefix-agreement chain lemmas.
- Section C: Padding-safe Stages 1–3 algebraic soundness disjunct (`spartan_stages123_algebraic_disjunct`).
- Section D: `spartanStage4ExtractRun_{primary,secondary}_fail_le` and birthday-bound assembly.
-/

@[expose] public section

namespace BellaNova.Nova.Protocol.CompositionInternal

open BellaNova BellaNova.Nova BellaNova.Nova.Protocol OracleComp OracleSpec
open scoped ENNReal

namespace SpartanStagesAux

/-! ### Section A: `SlotUniqueBeforeVal` and Preimage Bounds for Stages 1–3 + `alpha` -/

/-- Stronger uniqueness property than `SlotUniqueAfterProver`: for `Q_prover ≤ j₁ < j₂`,
`slotOf` cannot hit `j₁` on `ω.take j₁ ++ [a₁] ++ tail₁` AND ALSO hit `j₂` on
`ω.take j₂ ++ [a₂] ++ tail₂` (even when `a₁ ≠ ω[j₁]`). -/
def SlotUniqueBeforeVal {arity : Nat} {UserH : Type}
    (pp : PublicParams arity UserH)
    (detProver : OracleComp NovaROSpec (Nat × Vector VestaFp arity × CompressedSNARK arity))
    (slotOf : BoundaryRunView arity → Nat) : Prop :=
  ∀ (ω : List NovaROAns) (j₁ j₂ : Nat) (a₁ a₂ : NovaROAns)
    (tail₁ tail₂ : List NovaROAns) (v₁ v₂ : BoundaryRunView arity),
    (runDetState projNovaROAns ω detProver (∅, fun _ => none, #[])).2.2.2.size ≤ j₁ →
    j₁ < j₂ → j₂ < ω.length →
    runView pp detProver (ω.take j₁ ++ [a₁] ++ tail₁) = some v₁ → slotOf v₁ = j₁ →
    runView pp detProver (ω.take j₂ ++ [a₂] ++ tail₂) = some v₂ → slotOf v₂ ≠ j₂

lemma SlotUniqueBeforeVal.toUniqueAfterProver {arity : Nat} {UserH : Type}
    {pp : PublicParams arity UserH}
    {detProver : OracleComp NovaROSpec (Nat × Vector VestaFp arity × CompressedSNARK arity)}
    {slotOf : BoundaryRunView arity → Nat}
    (h : SlotUniqueBeforeVal pp detProver slotOf) :
    SlotUniqueAfterProver pp detProver slotOf := by
  intro ω j₁ j₂ tail₁ tail₂ v₁ v₂ hqp hj₁₂ hj₂Len hRun₁ hs₁ hRun₂ hs₂
  have ht1 : ω.take (j₁ + 1) = ω.take j₁ ++ [ω[j₁]'(by omega)] := List.take_succ_eq_append_getElem (by omega)
  have ht2 : ω.take (j₂ + 1) = ω.take j₂ ++ [ω[j₂]'(by omega)] := List.take_succ_eq_append_getElem hj₂Len
  rw [ht1] at hRun₁
  rw [ht2] at hRun₂
  exact h ω j₁ j₂ (ω[j₁]'(by omega)) (ω[j₂]'hj₂Len) tail₁ tail₂ v₁ v₂ hqp hj₁₂ hj₂Len
    hRun₁ hs₁ hRun₂ hs₂

/-- Variant of `detLogImpl_first_fresh_agree` requiring tape agreement only on indices `< j₁`
(not at `j₁` itself): still agrees on all log entries and birth slots up to and including `m`,
and every birth slot strictly before `m` is `< j₁`. -/
lemma detLogImpl_first_fresh_agree_before {γ : Type}
    (t₁ t₂ : List NovaROAns) (j₁ : Nat)
    (hAgree : ∀ i < j₁, t₂[i]?.getD default = t₁[i]?.getD default)
    (oa : OracleComp NovaROSpec γ) :
    ∀ (log₀ : Array NovaROSpec.Domain) (st₀ : DetROState NovaROSpec.Domain NovaROAns NovaROSpec),
      TapeInv projNovaROAns t₁ st₀ →
      st₀.2.2.size ≤ j₁ →
      ∀ m, log₀.size ≤ m →
        ∀ (hHi : m < (((simulateQ (detLogImpl projNovaROAns t₁) oa).run log₀).run st₀).1.2.size),
        (((simulateQ (detLogImpl projNovaROAns t₁) oa).run log₀).run st₀).2.2.1
          ((((simulateQ (detLogImpl projNovaROAns t₁) oa).run log₀).run st₀).1.2[m]'hHi) = some j₁ →
        (∀ i (hi : i < m), log₀.size ≤ i →
          (((simulateQ (detLogImpl projNovaROAns t₁) oa).run log₀).run st₀).2.2.1
            ((((simulateQ (detLogImpl projNovaROAns t₁) oa).run log₀).run st₀).1.2[i]'(lt_trans hi hHi)) ≠ some j₁) →
        ∃ (hHi2 : m < (((simulateQ (detLogImpl projNovaROAns t₂) oa).run log₀).run st₀).1.2.size),
        ∀ i (hi : i ≤ m), log₀.size ≤ i →
          (((simulateQ (detLogImpl projNovaROAns t₂) oa).run log₀).run st₀).1.2[i]'(lt_of_le_of_lt hi hHi2) =
            (((simulateQ (detLogImpl projNovaROAns t₁) oa).run log₀).run st₀).1.2[i]'(lt_of_le_of_lt hi hHi) ∧
          (((simulateQ (detLogImpl projNovaROAns t₂) oa).run log₀).run st₀).2.2.1
            ((((simulateQ (detLogImpl projNovaROAns t₂) oa).run log₀).run st₀).1.2[i]'(lt_of_le_of_lt hi hHi2)) =
            (((simulateQ (detLogImpl projNovaROAns t₁) oa).run log₀).run st₀).2.2.1
              ((((simulateQ (detLogImpl projNovaROAns t₁) oa).run log₀).run st₀).1.2[i]'(lt_of_le_of_lt hi hHi)) ∧
          (i < m → ∃ b < j₁,
            (((simulateQ (detLogImpl projNovaROAns t₁) oa).run log₀).run st₀).2.2.1
              ((((simulateQ (detLogImpl projNovaROAns t₁) oa).run log₀).run st₀).1.2[i]'(lt_of_le_of_lt hi hHi)) = some b) := by
  induction oa using OracleComp.inductionOn with
  | pure _ =>
      intro log₀ _ _ _ m hLo hHi _ _
      change m < log₀.size at hHi
      omega
  | query_bind q k ih =>
      intro log₀ st₀ hInv0 hSzLe m hLo hHi hAtM hNoPrev
      have hStep1 := detLogImpl_query_bind projNovaROAns t₁ q k log₀ st₀
      have hStep2 := detLogImpl_query_bind projNovaROAns t₂ q k log₀ st₀
      rcases st₀ with ⟨cache, births, realized⟩
      have hInv0_2 : TapeInv projNovaROAns t₂ (cache, births, realized) := by
        refine ⟨hInv0.1, fun q' b hb => ?_, fun i hi => ?_, hInv0.2.2.2⟩
        · have h1 := hInv0.2.1 q' b hb
          have hblt : b < j₁ := lt_of_lt_of_le h1.1 hSzLe
          rw [← hAgree b hblt] at h1; exact h1
        · have h1 := hInv0.2.2.1 i hi
          have hilt : i < j₁ := lt_of_lt_of_le hi hSzLe
          rw [← hAgree i hilt] at h1; exact h1
      have hPushAt : ∀ (log' newQs : Array NovaROSpec.Domain) (hEq : log' = log₀.push q ++ newQs),
          log'[log₀.size]'(by rw [hEq, Array.size_append, Array.size_push]; omega) = q := by
        intro log' newQs hEq; subst hEq
        rw [Array.getElem_append_left (by rw [Array.size_push]; omega), Array.getElem_push_eq]
      cases hC : cache.toFn q with
      | some v =>
          have hS1 : StateT.run (detStepROTape projNovaROAns t₁ q) (cache, births, realized) =
              (v, (cache, births, realized)) := by simp [detStepROTape, hC]; rfl
          have hS2 : StateT.run (detStepROTape projNovaROAns t₂ q) (cache, births, realized) =
              (v, (cache, births, realized)) := by simp [detStepROTape, hC]; rfl
          rw [hS1] at hStep1; rw [hS2] at hStep2
          dsimp only at hStep1 hStep2
          have hHi' : m < (((simulateQ (detLogImpl projNovaROAns t₁) (k v)).run (log₀.push q)).run (cache, births, realized)).1.2.size := by
            simpa only [hStep1] using hHi
          have hAtM' : (((simulateQ (detLogImpl projNovaROAns t₁) (k v)).run (log₀.push q)).run (cache, births, realized)).2.2.1
              ((((simulateQ (detLogImpl projNovaROAns t₁) (k v)).run (log₀.push q)).run (cache, births, realized)).1.2[m]'hHi') = some j₁ := by
            simpa only [hStep1] using hAtM
          have hNoPrev' : ∀ i (hi : i < m), log₀.size ≤ i →
              (((simulateQ (detLogImpl projNovaROAns t₁) (k v)).run (log₀.push q)).run (cache, births, realized)).2.2.1
                ((((simulateQ (detLogImpl projNovaROAns t₁) (k v)).run (log₀.push q)).run (cache, births, realized)).1.2[i]'(lt_trans hi hHi')) ≠ some j₁ := by
            intro i hi hge; simpa only [hStep1] using hNoPrev i hi hge
          have hInvR := detLogImpl_state_inv projNovaROAns t₁ (k v) (log₀.push q) hInv0
          have hInvR2 := detLogImpl_state_inv projNovaROAns t₂ (k v) (log₀.push q) hInv0_2
          obtain ⟨bQ, hbQ, hbQLt⟩ : ∃ bQ, births q = some bQ ∧ bQ < realized.size := by
            have hIsSome : (births q).isSome = true := (hInv0.1 q).mpr (by simp [hC])
            obtain ⟨bQ, hbQ⟩ := Option.isSome_iff_exists.mp hIsSome
            exact ⟨bQ, hbQ, (hInv0.2.1 q bQ hbQ).1⟩
          have hB1 : (((simulateQ (detLogImpl projNovaROAns t₁) (k v)).run (log₀.push q)).run (cache, births, realized)).2.2.1 q = some bQ :=
            (hInvR.2.2.2 q bQ hbQ).1
          have hB2 : (((simulateQ (detLogImpl projNovaROAns t₂) (k v)).run (log₀.push q)).run (cache, births, realized)).2.2.1 q = some bQ :=
            (hInvR2.2.2.2 q bQ hbQ).1
          have hEqL1Ex : ∃ newQs, (((simulateQ (detLogImpl projNovaROAns t₁) (k v)).run (log₀.push q)).run (cache, births, realized)).1.2 =
              log₀.push q ++ newQs := hInvR.2.1
          have hEqL2Ex : ∃ newQs, (((simulateQ (detLogImpl projNovaROAns t₂) (k v)).run (log₀.push q)).run (cache, births, realized)).1.2 =
              log₀.push q ++ newQs := hInvR2.2.1
          have hmNe : m ≠ log₀.size := by
            intro hEq; subst hEq
            rcases hEqL1Ex with ⟨newQs, hEqL⟩
            have hqM := hPushAt _ newQs hEqL
            rw [hqM, hB1] at hAtM'
            have := Option.some.inj hAtM'
            dsimp only at hSzLe
            omega
          have hmGt : (log₀.push q).size ≤ m := by rw [Array.size_push]; omega
          obtain ⟨hHi2', hRec⟩ := ih v (log₀.push q) (cache, births, realized) hInv0 hSzLe m hmGt hHi' hAtM'
            (fun i hi hge => hNoPrev' i hi (by rw [Array.size_push] at hge; omega))
          refine ⟨by simpa only [hStep2] using hHi2', fun i hi hge => ?_⟩
          simp only [hStep1, hStep2]
          rcases Nat.eq_or_lt_of_le hge with rfl | hgt
          · rcases hEqL1Ex with ⟨newQs1, hEqL1⟩
            rcases hEqL2Ex with ⟨newQs2, hEqL2⟩
            have h1 := hPushAt _ newQs1 hEqL1
            have h2 := hPushAt _ newQs2 hEqL2
            rw [h1, h2, hB1, hB2]
            dsimp only at hSzLe
            exact ⟨rfl, rfl, fun _ => ⟨bQ, by omega, rfl⟩⟩
          · exact hRec i hi (by rw [Array.size_push]; omega)
      | none =>
          set a1 := t₁[realized.size]?.getD default
          set a2 := t₂[realized.size]?.getD default
          set st1 : DetROState NovaROSpec.Domain NovaROAns NovaROSpec :=
            (cache.cacheQuery q (projNovaROAns q a1), Function.update births q (some realized.size), realized.push a1)
          set st2 : DetROState NovaROSpec.Domain NovaROAns NovaROSpec :=
            (cache.cacheQuery q (projNovaROAns q a2), Function.update births q (some realized.size), realized.push a2)
          have hS1 : StateT.run (detStepROTape projNovaROAns t₁ q) (cache, births, realized) =
              (projNovaROAns q a1, st1) := by simp [detStepROTape, hC, st1, a1]; rfl
          have hS2 : StateT.run (detStepROTape projNovaROAns t₂ q) (cache, births, realized) =
              (projNovaROAns q a2, st2) := by simp [detStepROTape, hC, st2, a2]; rfl
          rw [hS1] at hStep1; rw [hS2] at hStep2
          dsimp only at hStep1 hStep2
          have hHi' : m < (((simulateQ (detLogImpl projNovaROAns t₁) (k (projNovaROAns q a1))).run (log₀.push q)).run st1).1.2.size := by
            simpa only [hStep1] using hHi
          have hAtM' : (((simulateQ (detLogImpl projNovaROAns t₁) (k (projNovaROAns q a1))).run (log₀.push q)).run st1).2.2.1
              ((((simulateQ (detLogImpl projNovaROAns t₁) (k (projNovaROAns q a1))).run (log₀.push q)).run st1).1.2[m]'hHi') = some j₁ := by
            simpa only [hStep1] using hAtM
          have hNoPrev' : ∀ i (hi : i < m), log₀.size ≤ i →
              (((simulateQ (detLogImpl projNovaROAns t₁) (k (projNovaROAns q a1))).run (log₀.push q)).run st1).2.2.1
                ((((simulateQ (detLogImpl projNovaROAns t₁) (k (projNovaROAns q a1))).run (log₀.push q)).run st1).1.2[i]'(lt_trans hi hHi')) ≠ some j₁ := by
            intro i hi hge; simpa only [hStep1] using hNoPrev i hi hge
          have hInv1 : TapeInv projNovaROAns t₁ st1 := tapeInv_step projNovaROAns t₁ hInv0 q hC
          have hInv2 : TapeInv projNovaROAns t₂ st2 := tapeInv_step projNovaROAns t₂ hInv0_2 q hC
          have hInvR := detLogImpl_state_inv projNovaROAns t₁ (k (projNovaROAns q a1)) (log₀.push q) hInv1
          have hInvR2 := detLogImpl_state_inv projNovaROAns t₂ (k (projNovaROAns q a2)) (log₀.push q) hInv2
          have hB1 : (((simulateQ (detLogImpl projNovaROAns t₁) (k (projNovaROAns q a1))).run (log₀.push q)).run st1).2.2.1 q =
              some realized.size := (hInvR.2.2.2 q realized.size (by simp [st1])).1
          have hB2 : (((simulateQ (detLogImpl projNovaROAns t₂) (k (projNovaROAns q a2))).run (log₀.push q)).run st2).2.2.1 q =
              some realized.size := (hInvR2.2.2.2 q realized.size (by simp [st2])).1
          have hEqL1Ex : ∃ newQs, (((simulateQ (detLogImpl projNovaROAns t₁) (k (projNovaROAns q a1))).run (log₀.push q)).run st1).1.2 =
              log₀.push q ++ newQs := hInvR.2.1
          have hEqL2Ex : ∃ newQs, (((simulateQ (detLogImpl projNovaROAns t₂) (k (projNovaROAns q a2))).run (log₀.push q)).run st2).1.2 =
              log₀.push q ++ newQs := hInvR2.2.1
          rcases Nat.eq_or_lt_of_le hLo with rfl | hgt
          · rcases hEqL1Ex with ⟨newQs1, hEqL1⟩
            rcases hEqL2Ex with ⟨newQs2, hEqL2⟩
            have hLen2' : log₀.size < (((simulateQ (detLogImpl projNovaROAns t₂) (k (projNovaROAns q a2))).run (log₀.push q)).run st2).1.2.size := by
              rw [hEqL2, Array.size_append, Array.size_push]; omega
            refine ⟨by simpa only [hStep2] using hLen2', fun i hi hge => ?_⟩
            simp only [hStep1, hStep2]
            have hiEq : i = log₀.size := by omega
            subst hiEq
            have h1 := hPushAt _ newQs1 hEqL1
            have h2 := hPushAt _ newQs2 hEqL2
            rw [h1, h2, hB1, hB2]
            exact ⟨rfl, rfl, fun hlt => absurd hlt (lt_irrefl _)⟩
          · have hRealLt : realized.size < j₁ := by
              rcases Nat.lt_or_eq_of_le hSzLe with hlt | heq
              · exact hlt
              · exfalso
                rcases hEqL1Ex with ⟨newQs1, hEqL1⟩
                have h1 := hPushAt _ newQs1 hEqL1
                have hNo0 := hNoPrev' log₀.size hgt le_rfl
                rw [h1, hB1, heq] at hNo0
                exact hNo0 rfl
            have haEq : a2 = a1 := hAgree realized.size hRealLt
            have hstEq : st2 = st1 := by simp [st1, st2, haEq]
            have hSt1Sz : st1.2.2.size ≤ j₁ := by dsimp only [st1]; rw [Array.size_push]; omega
            have hmGe : (log₀.push q).size ≤ m := by rw [Array.size_push]; omega
            obtain ⟨hHi2', hRec⟩ := ih (projNovaROAns q a1) (log₀.push q) st1 hInv1 hSt1Sz m hmGe hHi' hAtM'
              (fun i hi hge => hNoPrev' i hi (by rw [Array.size_push] at hge; omega))
            rw [haEq, hstEq] at hStep2
            refine ⟨by simpa only [hStep2] using hHi2', fun i hi hge => ?_⟩
            simp only [hStep1, hStep2]
            rcases Nat.eq_or_lt_of_le hge with rfl | higt
            · rcases hEqL1Ex with ⟨newQs1, hEqL1⟩
              rcases hEqL2Ex with ⟨newQs2, hEqL2⟩
              rw [haEq, hstEq] at hEqL2 hB2
              have h1 := hPushAt _ newQs1 hEqL1
              have h2 := hPushAt _ newQs2 hEqL2
              rw [h1, h2, hB1, hB2]
              exact ⟨rfl, rfl, fun _ => ⟨realized.size, hRealLt, rfl⟩⟩
            · exact hRec i hi (by rw [Array.size_push]; omega)

lemma uniqueBeforeVal_prefix_agree {arity : Nat} {UserH : Type}
    {pp : PublicParams arity UserH}
    {detProver : OracleComp NovaROSpec (Nat × Vector VestaFp arity × CompressedSNARK arity)}
    {ω tail₁ tail₂ : List NovaROAns} {j₁ j₂ : Nat} {a₁ a₂ : NovaROAns} {v₁ v₂ : BoundaryRunView arity}
    (hqpLe : (runDetState projNovaROAns ω detProver (∅, fun _ => none, #[])).2.2.2.size ≤ j₁)
    (hj₁₂ : j₁ < j₂) (hj₂Len : j₂ < ω.length)
    (hRun₁ : runView pp detProver (ω.take j₁ ++ [a₁] ++ tail₁) = some v₁)
    (hRun₂ : runView pp detProver (ω.take j₂ ++ [a₂] ++ tail₂) = some v₂) :
    ∃ (slots₁ slots₂ : List Nat) (ans₁ ans₂ : List NovaROAns),
      decodeBoundary pp.shapePrimary pp.shapeSecondary slots₁ ans₁ = some v₁.2.1 ∧
      decodeBoundary pp.shapePrimary pp.shapeSecondary slots₂ ans₂ = some v₂.2.1 ∧
      (∀ (p₀ : Nat), slots₁[p₀]? = some j₁ →
        j₁ ∈ v₁.2.1.rn1Slot :: spartanRatchetChain v₁.2.1.sp1 ++ v₁.2.1.rn2Slot :: spartanRatchetChain v₁.2.1.sp2 →
        1 ≤ p₀ ∧ 1 ≤ j₁ ∧
        slots₂[p₀]? = some j₁ ∧
        (∀ (i : Nat), i < p₀ → slots₂[i]? = slots₁[i]? ∧ ∃ b < j₁, slots₁[i]? = some b) ∧
        (∀ (b : Nat), b < j₁ → ans₂[b]? = ans₁[b]?)) := by
  set t₁ := ω.take j₁ ++ [a₁] ++ tail₁
  set t₂ := ω.take j₂ ++ [a₂] ++ tail₂
  have hAgree12 : ∀ i < j₁, t₂[i]?.getD default = t₁[i]?.getD default := by
    intro i hi
    have hL1 : i < (ω.take j₁).length := by rw [List.length_take_of_le (by omega)]; exact hi
    have hL2 : i < (ω.take j₂).length := by rw [List.length_take_of_le (by omega)]; omega
    simp only [t₁, t₂, List.append_assoc, List.getElem?_append_left hL1, List.getElem?_append_left hL2,
      List.getElem?_take_of_lt hi, List.getElem?_take_of_lt (show i < j₂ by omega)]
  have hAgreeW1 : ∀ i < j₁, ω[i]?.getD default = t₁[i]?.getD default := by
    intro i hi
    have hL1 : i < (ω.take j₁).length := by rw [List.length_take_of_le (by omega)]; exact hi
    simp only [t₁, List.append_assoc, List.getElem?_append_left hL1, List.getElem?_take_of_lt hi]
  have hUnpack : ∀ (t : List NovaROAns) (v : BoundaryRunView arity),
      runView pp detProver t = some v →
      ∃ ns z0 p stP stV logV ds,
        PureBoundaryTrace pp detProver t ns z0 p stP stV logV v.2.1 ds ∧
        decodeBoundary pp.shapePrimary pp.shapeSecondary (logV.toList.filterMap stV.2.1) stV.2.2.toList = some v.2.1 := by
    intro t v hRun
    dsimp only [runView] at hRun
    obtain ⟨ns, z0, p, stP, stV, logV, ds, htr, _, _, _⟩ :=
      decodeView_pureViewValid_tape pp detProver t rfl rfl hRun
    have hEval : evalDetPure projNovaROAns (detCompressedSNARKROMGame pp detProver) t =
        (some ((ns, z0, p), (ns, z0, eraseCompressedSNARK p), logV.toList.filterMap stV.2.1), stV.2.2.toList) := by
      dsimp only [evalDetPure, detCompressedSNARKROMGame]
      have hPrv := htr.prover_run; dsimp only [runDetState] at hPrv
      rw [simulateQ_bind, StateT.run_bind, Id.run_bind, hPrv]; dsimp only
      rw [simulateQ_bind, StateT.run_bind, Id.run_bind]
      have hVer := simulateQ_withVerifierForkQueriesDet projNovaROAns t (romVerifyCompressedSNARKFull pp p ns z0) stP
      rw [htr.verifier_run] at hVer; dsimp only at hVer; rw [hVer]; rfl
    rw [hEval] at hRun
    dsimp only [decodeView, Option.map] at hRun
    cases hD : decodeBoundary pp.shapePrimary pp.shapeSecondary (logV.toList.filterMap stV.2.1) stV.2.2.toList with
    | none => simp only [hD, bind, Option.bind] at hRun; cases hRun
    | some d =>
        simp only [hD, bind, Option.bind] at hRun
        cases hDS : decodeBoundarySamples pp.shapePrimary pp.shapeSecondary (logV.toList.filterMap stV.2.1) stV.2.2.toList with
        | none => simp only [hDS] at hRun; cases hRun
        | some ds' =>
            simp only [hDS] at hRun
            split_ifs at hRun
            · injection hRun with hv; subst hv
              exact ⟨ns, z0, p, stP, stV, logV, ds, htr, hD⟩
  obtain ⟨ns1, z01, p1, stP1, stV1, logV1, ds1, htr1, hDec1⟩ := hUnpack t₁ v₁ hRun₁
  obtain ⟨ns2, z02, p2, stP2, stV2, logV2, ds2, htr2, hDec2⟩ := hUnpack t₂ v₂ hRun₂
  have hPrvW1 : runDetState projNovaROAns ω detProver (∅, fun _ => none, #[]) = ((ns1, z01, p1), stP1) := by
    rw [runDetState_eq_of_agree_on_final projNovaROAns ω t₁ j₁ hAgreeW1 detProver _ hqpLe, htr1.prover_run]
  have hPrv12 : ((ns1, z01, p1), stP1) = ((ns2, z02, p2), stP2) := by
    rw [← htr1.prover_run, ← htr2.prover_run]
    exact runDetState_eq_of_agree_on_final projNovaROAns t₁ t₂ j₁
      (fun i hi => (hAgree12 i hi).symm) detProver _ (by rw [htr1.prover_run, ← hPrvW1]; exact hqpLe)
  injection hPrv12 with hTripEq hStPEq
  injection hTripEq with hNsEq hRestEq
  injection hRestEq with hZ0Eq hPEq
  subst hNsEq; subst hZ0Eq; subst hPEq; subst hStPEq
  have hSzP : stP1.2.2.size ≤ j₁ := by rw [hPrvW1] at hqpLe; exact hqpLe
  have hFmAt : ∀ (log : Array NovaROSpec.Domain) (st : DetROState NovaROSpec.Domain NovaROAns NovaROSpec),
      (∀ q ∈ log.toList, ∃ b, st.2.1 q = some b) →
      (log.toList.filterMap st.2.1).length = log.size ∧
      ∀ (i : Nat) (hi : i < log.size), (log.toList.filterMap st.2.1)[i]? = st.2.1 (log[i]'hi) := by
    intro log st hAll
    have hGen : ∀ (L : List NovaROSpec.Domain), (∀ q ∈ L, ∃ b, st.2.1 q = some b) →
        (L.filterMap st.2.1).length = L.length ∧
        ∀ (i : Nat) (hi : i < L.length), (L.filterMap st.2.1)[i]? = st.2.1 (L[i]'hi) := by
      intro L
      induction L with
      | nil => intro _; exact ⟨rfl, fun _ h => absurd h (Nat.not_lt_zero _)⟩
      | cons x xs ih =>
          intro hA
          obtain ⟨bx, hbx⟩ := hA x List.mem_cons_self
          obtain ⟨hLen, hAt⟩ := ih fun q hq => hA q (List.mem_cons_of_mem _ hq)
          refine ⟨by simp [hbx, hLen], fun i hi => ?_⟩
          cases i with
          | zero => simp [hbx]
          | succ k => simpa [List.filterMap_cons, hbx] using hAt k (by simpa using hi)
    have hL := hGen log.toList hAll
    exact ⟨by simpa using hL.1, fun i hi => by
      have h1 := hL.2 i (by simpa using hi)
      simpa [Array.getElem_toList] using h1⟩
  obtain ⟨hFmLen1, hFmAt1⟩ := hFmAt logV1 stV1 htr1.allSome
  obtain ⟨_, hFmAt2⟩ := hFmAt logV2 stV2 htr2.allSome
  refine ⟨logV1.toList.filterMap stV1.2.1, logV2.toList.filterMap stV2.2.1, stV1.2.2.toList, stV2.2.2.toList,
    hDec1, hDec2, fun p₀ hp₀At hInRat => ?_⟩
  have hp₀Lt1 : p₀ < logV1.size := by
    by_contra hGe
    have := List.getElem?_eq_none (by omega : (logV1.toList.filterMap stV1.2.1).length ≤ p₀)
    rw [this] at hp₀At; cases hp₀At
  have hAtV1 : stV1.2.1 (logV1[p₀]'hp₀Lt1) = some j₁ := by rwa [hFmAt1 p₀ hp₀Lt1] at hp₀At
  have hNoPrev : ∀ i (hi : i < p₀), (0 : Nat) ≤ i → stV1.2.1 (logV1[i]'(lt_trans hi hp₀Lt1)) ≠ some j₁ := by
    intro i hi _ hEq
    have := pureBoundaryTrace_ratchet_unique_in_log htr1 hDec1 j₁ hInRat i p₀ (lt_trans hi hp₀Lt1) hp₀Lt1 hEq hAtV1
    omega
  have hF := detLogImpl_first_fresh_agree_before t₁ t₂ j₁ hAgree12
    (romVerifyCompressedSNARKFull pp p1 ns1 z01) #[] stP1 htr1.tapeInvP hSzP p₀ (Nat.zero_le _)
    (by simpa [htr1.verifier_run] using hp₀Lt1)
    (by simpa [htr1.verifier_run] using hAtV1)
    (by simpa [htr1.verifier_run] using hNoPrev)
  rcases hF with ⟨hp₀Lt2', hAllI⟩
  have hp₀Lt2 : p₀ < logV2.size := by simpa [htr2.verifier_run] using hp₀Lt2'
  have hp₀Pos : 1 ≤ p₀ := by
    by_contra h0
    have hp0 : p₀ = 0 := by omega
    subst hp0
    have hAt0 := htr1.nifs_slot_at0
    rw [hp₀At] at hAt0
    have hEqN : v₁.2.1.nifsSlot = j₁ := Option.some.inj hAt0.symm
    have hStV1Eq : stV1 = (runDetState projNovaROAns t₁ (detCompressedSNARKROMGame pp detProver)
        (∅, fun _ => none, #[])).2 := (pureBoundaryTrace_runDetState htr1).symm
    have hNotIn : ¬ (v₁.2.1.nifsSlot ∈ v₁.2.1.rn1Slot :: spartanRatchetChain v₁.2.1.sp1 ++
        v₁.2.1.rn2Slot :: spartanRatchetChain v₁.2.1.sp2) := by
      intro hMem
      have hRat : ∀ b ∈ v₁.2.1.rn1Slot :: spartanRatchetChain v₁.2.1.sp1 ++
          v₁.2.1.rn2Slot :: spartanRatchetChain v₁.2.1.sp2, ∃ bs, stV1.2.1 (Sum.inl bs) = some b := by
        intro b hb
        have hSp : ∀ {Aff Jac Sc CK Inst : Type} [PrimeField Sc]
            {ops : SpartanOps Aff Jac Sc CK Inst} {trOps : ROTranscriptOps Sc Aff}
            {dU ckH cC shape ck tr U pr l0 lE} {sp : DecodedSpartan Sc},
            PureSpartanRunSpec ops trOps dU ckH cC shape ck tr U pr stV1 logV1 l0 lE sp →
            ∀ b' ∈ spartanRatchetChain sp, ∃ bs, stV1.2.1 (Sum.inl bs) = some b' := by
          intro Aff Jac Sc CK Inst _ ops trOps dU ckH cC shape ck tr U pr l0 lE sp hs b' hb'
          simp only [spartanRatchetChain, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hb'
          rcases hb' with (((((((rfl | hRX) | rfl) | hRY) | rfl) | hRU) | (rfl | rfl)) | hU) | rfl
          · exact ⟨_, hs.q_tau⟩
          · obtain ⟨idx, hidx, rfl⟩ := List.mem_iff_getElem.mp hRX
            exact ⟨_, (hs.q_rX idx (hs.rXSlots_len ▸ hidx)).1⟩
          · exact ⟨_, hs.q_rIn⟩
          · obtain ⟨idx, hidx, rfl⟩ := List.mem_iff_getElem.mp hRY
            exact ⟨_, (hs.q_rY idx (hs.rYSlots_len ▸ hidx)).1⟩
          · exact ⟨_, hs.q_beta⟩
          · obtain ⟨idx, hidx, rfl⟩ := List.mem_iff_getElem.mp hRU
            exact ⟨_, (hs.q_rU idx (hs.rUSlots_len ▸ hidx)).1⟩
          · exact ⟨_, hs.q_alpha⟩
          · obtain ⟨uIpa, hu⟩ := Option.isSome_iff_exists.mp hs.deriveU_eq
            exact ⟨_, hs.q_w uIpa hu⟩
          · obtain ⟨idx, hidx, rfl⟩ := List.mem_iff_getElem.mp hU
            exact ⟨_, (hs.q_u idx (hs.uSlots_len ▸ hidx)).1⟩
          · exact ⟨_, hs.q_c⟩
        rcases List.mem_append.mp hb with h1 | h2
        · rcases List.mem_cons.mp h1 with rfl | h1'
          · exact ⟨_, htr1.rn1_spec.q_rn⟩
          · exact hSp htr1.sp1_spec b h1'
        · rcases List.mem_cons.mp h2 with rfl | h2'
          · exact ⟨_, htr1.rn2_spec.q_rn⟩
          · exact hSp htr1.sp2_spec b h2'
      obtain ⟨bs, hbs⟩ := hRat _ hMem
      have hqN := htr1.q_nifs
      rw [hStV1Eq] at hbs hqN
      have := tapeInv_birth_inj_of_detGame pp detProver t₁ hbs hqN
      cases this
    exact hNotIn (hEqN.symm ▸ hInRat)
  have hj₁Pos : 1 ≤ j₁ := by
    obtain ⟨b0, hb0Lt, _⟩ := (hAllI 0 (by omega) (Nat.zero_le _)).2.2 (by omega)
    omega
  have hAtV2 : stV2.2.1 (logV2[p₀]'hp₀Lt2) = some j₁ := by
    have hBp := (hAllI p₀ le_rfl (Nat.zero_le _)).2.1
    have hBp' : stV2.2.1 (logV2[p₀]'hp₀Lt2) = stV1.2.1 (logV1[p₀]'hp₀Lt1) := by
      simpa [htr1.verifier_run, htr2.verifier_run] using hBp
    exact hBp'.trans hAtV1
  have hj₁Lt1 : j₁ < stV1.2.2.size := (htr1.tapeInvV.2.1 _ j₁ hAtV1).1
  have hj₁Lt2 : j₁ < stV2.2.2.size := (htr2.tapeInvV.2.1 _ j₁ hAtV2).1
  refine ⟨hp₀Pos, hj₁Pos, by rw [hFmAt2 p₀ hp₀Lt2, hAtV2], fun i hi => ?_, fun b hb => ?_⟩
  · have hi1 : i < logV1.size := lt_trans hi hp₀Lt1
    have hi2 : i < logV2.size := lt_trans hi hp₀Lt2
    obtain ⟨_, hBi, hBlt⟩ := hAllI i (le_of_lt hi) (Nat.zero_le _)
    obtain ⟨b, hbLt, hAtB⟩ := hBlt hi
    have hBi' : stV2.2.1 (logV2[i]'hi2) = stV1.2.1 (logV1[i]'hi1) := by
      simpa [htr1.verifier_run, htr2.verifier_run] using hBi
    have hAtB' : stV1.2.1 (logV1[i]'hi1) = some b := by simpa [htr1.verifier_run] using hAtB
    rw [hFmAt1 i hi1, hFmAt2 i hi2]
    exact ⟨hBi', b, hbLt, hAtB'⟩
  · have h1 := htr1.tapeInvV.2.2.1 b (by omega)
    have h2 := htr2.tapeInvV.2.2.1 b (by omega)
    have hb1 : stV1.2.2.toList[b]? = some (t₁[b]?.getD default) := by simpa using h1
    have hb2 : stV2.2.2.toList[b]? = some (t₂[b]?.getD default) := by simpa using h2
    rw [hb1, hb2, hAgree12 b hb]

lemma decodeSpartanSlots_stages123_pos_bounds {F : Type}
    (modLimbs : Limbs4) (ofCanonical : Limbs4 → F) (zeroF oneF : F)
    (shape : R1CSShape F) (slots : List Nat) (ans : List NovaROAns) (pos : Nat)
    {sp : DecodedSpartan F}
    (hDec : decodeSpartanSlots modLimbs ofCanonical zeroF oneF shape slots ans pos = some sp) :
    sp.rXSlots.length = shape.numRoundsX ∧
    sp.rYSlots.length = shape.numRoundsY ∧
    sp.rUSlots.length = shape.numRoundsK ∧
    ∃ pRX0 pRIn pRY0 pBeta pRU0 pAlpha,
      pos < pRX0 ∧ pRX0 ≤ pRIn ∧ pRIn < pRY0 ∧ pRY0 ≤ pBeta ∧ pBeta < pRU0 ∧ pRU0 ≤ pAlpha ∧ pAlpha < sp.nextPos ∧
      slots[pos]? = some sp.tauSlot ∧
      slots[pRIn]? = some sp.rInSlot ∧
      slots[pBeta]? = some sp.betaSlot ∧
      slots[pAlpha]? = some sp.alphaSlot ∧
      (∀ idx < shape.numRoundsX, ∃ pIdx, pRX0 ≤ pIdx ∧ pIdx < pRIn ∧
        slots[pIdx]? = some (sp.rXSlots.getD idx 0) ∧
        decodeSqueezeList modLimbs ofCanonical zeroF false slots ans pRX0 idx =
          some (sp.rXSlots.take idx, sp.rX.extract 0 idx, pIdx)) ∧
      (∀ idx < shape.numRoundsY, ∃ pIdx, pRY0 ≤ pIdx ∧ pIdx < pBeta ∧
        slots[pIdx]? = some (sp.rYSlots.getD idx 0) ∧
        decodeSqueezeList modLimbs ofCanonical zeroF false slots ans pRY0 idx =
          some (sp.rYSlots.take idx, sp.rY.extract 0 idx, pIdx)) ∧
      (∀ idx < shape.numRoundsK, ∃ pIdx, pRU0 ≤ pIdx ∧ pIdx < pAlpha ∧
        slots[pIdx]? = some (sp.rUSlots.getD idx 0) ∧
        decodeSqueezeList modLimbs ofCanonical zeroF false slots ans pRU0 idx =
          some (sp.rUSlots.take idx, sp.rU.extract 0 idx, pIdx)) ∧
      (∀ slots₂ ans₂ p₀ j₁ sp₂,
        1 ≤ p₀ → 1 ≤ j₁ →
        slots₂[p₀]? = slots[p₀]? →
        (∀ i < p₀, slots₂[i]? = slots[i]? ∧ ∃ b < j₁, slots[i]? = some b) →
        (∀ b < j₁, ans₂[b]? = ans[b]?) →
        decodeSpartanSlots modLimbs ofCanonical zeroF oneF shape slots₂ ans₂ pos = some sp₂ →
        (p₀ = pos → sp₂.tauSlot = sp.tauSlot) ∧
        (∀ idx < shape.numRoundsX, slots[p₀]? = some (sp.rXSlots.getD idx 0) →
          decodeSqueezeList modLimbs ofCanonical zeroF false slots ans pRX0 idx =
            some (sp.rXSlots.take idx, sp.rX.extract 0 idx, p₀) →
          pRX0 ≤ p₀ → sp₂.rXSlots.getD idx 0 = sp.rXSlots.getD idx 0) ∧
        (p₀ = pRIn → sp₂.rInSlot = sp.rInSlot) ∧
        (∀ idx < shape.numRoundsY, slots[p₀]? = some (sp.rYSlots.getD idx 0) →
          decodeSqueezeList modLimbs ofCanonical zeroF false slots ans pRY0 idx =
            some (sp.rYSlots.take idx, sp.rY.extract 0 idx, p₀) →
          pRY0 ≤ p₀ → sp₂.rYSlots.getD idx 0 = sp.rYSlots.getD idx 0) ∧
        (p₀ = pBeta → sp₂.betaSlot = sp.betaSlot) ∧
        (∀ idx < shape.numRoundsK, slots[p₀]? = some (sp.rUSlots.getD idx 0) →
          decodeSqueezeList modLimbs ofCanonical zeroF false slots ans pRU0 idx =
            some (sp.rUSlots.take idx, sp.rU.extract 0 idx, p₀) →
          pRU0 ≤ p₀ → sp₂.rUSlots.getD idx 0 = sp.rUSlots.getD idx 0) ∧
        (p₀ = pAlpha → sp₂.alphaSlot = sp.alphaSlot)) := by
  dsimp only [decodeSpartanSlots] at hDec
  cases h1 : decodeSqueezeArray modLimbs ofCanonical zeroF slots ans pos shape.numRoundsX with
  | none => simp [h1] at hDec
  | some r1 =>
    rcases r1 with ⟨tauSlot, tau, pos1⟩; simp only [h1, Option.bind_eq_bind, Option.bind_some] at hDec
    cases h2 : decodeSqueezeList modLimbs ofCanonical zeroF false slots ans pos1 shape.numRoundsX with
    | none => simp [h2] at hDec
    | some r2 =>
      rcases r2 with ⟨rXSlots, rX, pos2⟩; simp only [h2, Option.bind_some] at hDec
      cases h3 : decodeSqueeze modLimbs ofCanonical zeroF false slots ans pos2 with
      | none => simp [h3] at hDec
      | some r3 =>
        rcases r3 with ⟨rInSlot, rIn, pos3⟩; simp only [h3, Option.bind_some] at hDec
        cases h4 : decodeSqueezeList modLimbs ofCanonical zeroF false slots ans pos3 shape.numRoundsY with
        | none => simp [h4] at hDec
        | some r4 =>
          rcases r4 with ⟨rYSlots, rY, pos4⟩; simp only [h4, Option.bind_some] at hDec
          cases h5 : decodeSqueeze modLimbs ofCanonical zeroF false slots ans pos4 with
          | none => simp [h5] at hDec
          | some r5 =>
            rcases r5 with ⟨betaSlot, beta, pos5⟩; simp only [h5, Option.bind_some] at hDec
            cases h6 : decodeSqueezeList modLimbs ofCanonical zeroF false slots ans pos5 shape.numRoundsK with
            | none => simp [h6] at hDec
            | some r6 =>
              rcases r6 with ⟨rUSlots, rU, pos6⟩; simp only [h6, Option.bind_some] at hDec
              cases h7 : decodeSqueeze modLimbs ofCanonical zeroF false slots ans pos6 with
              | none => simp [h7] at hDec
              | some r7 =>
                rcases r7 with ⟨alphaSlot, alpha, pos7⟩; simp only [h7, Option.bind_some] at hDec
                cases h8 : decodeSqueeze modLimbs ofCanonical oneF true slots ans pos7 with
                | none => simp [h8] at hDec
                | some r8 =>
                  rcases r8 with ⟨wSlot, w, pos8⟩; simp only [h8, Option.bind_some] at hDec
                  cases h9 : decodeSqueezeList modLimbs ofCanonical oneF true slots ans pos8 shape.numRoundsK with
                  | none => simp [h9] at hDec
                  | some r9 =>
                    rcases r9 with ⟨uSlots, us, pos9⟩; simp only [h9, Option.bind_some] at hDec
                    cases h10 : decodeSqueeze modLimbs ofCanonical zeroF false slots ans pos9 with
                    | none => simp [h10] at hDec
                    | some r10 =>
                      rcases r10 with ⟨cSlot, c, pos10⟩
                      simp only [h10, Option.bind_some, Option.some.injEq] at hDec
                      subst hDec
                      have ⟨hTauAt, hp0⟩ := decodeSqueezeArray_slot_at _ _ _ _ _ h1
                      have hp1 := decodeSqueezeList_pos_le _ _ _ _ _ _ _ _ h2
                      have hp2 := decodeSqueeze_pos_lt _ _ _ _ _ _ h3
                      have hRInAt := decodeSqueeze_slot_at _ _ _ _ _ _ h3
                      have hp3 := decodeSqueezeList_pos_le _ _ _ _ _ _ _ _ h4
                      have hp4 := decodeSqueeze_pos_lt _ _ _ _ _ _ h5
                      have hBetaAt := decodeSqueeze_slot_at _ _ _ _ _ _ h5
                      have hp5 := decodeSqueezeList_pos_le _ _ _ _ _ _ _ _ h6
                      have hp6 := decodeSqueeze_pos_lt _ _ _ _ _ _ h7
                      have hAlphaAt := decodeSqueeze_slot_at _ _ _ _ _ _ h7
                      have hp7 := decodeSqueeze_pos_lt _ _ _ _ _ _ h8
                      have hp8 := decodeSqueezeList_pos_le _ _ _ _ _ _ _ _ h9
                      have hp9 := decodeSqueeze_pos_lt _ _ _ _ _ _ h10
                      refine ⟨(decodeSqueezeList_len _ _ _ _ _ _ _ _ h2).1,
                        (decodeSqueezeList_len _ _ _ _ _ _ _ _ h4).1,
                        (decodeSqueezeList_len _ _ _ _ _ _ _ _ h6).1,
                        pos1, pos2, pos3, pos4, pos5, pos6,
                        hp0, hp1, hp2, hp3, hp4, hp5, by dsimp only; omega,
                        hTauAt, hRInAt, hBetaAt, hAlphaAt,
                        decodeSqueezeList_prefix_pos _ _ _ _ _ _ _ _ h2,
                        decodeSqueezeList_prefix_pos _ _ _ _ _ _ _ _ h4,
                        decodeSqueezeList_prefix_pos _ _ _ _ _ _ _ _ h6, ?_⟩
                      intro slots₂ ans₂ p₀ j₁ sp₂ hp₀Pos hj₁Pos hSlAt hSlLt hAnsLt hDec2
                      have hSlM : ∀ i ≤ p₀ - 1, slots₂[i]? = slots[i]? ∧ ∃ b ≤ j₁ - 1, slots[i]? = some b := by
                        intro i hi
                        obtain ⟨heq, b, hbLt, hsb⟩ := hSlLt i (by omega)
                        exact ⟨heq, b, by omega, hsb⟩
                      have hAnsM : ∀ b ≤ j₁ - 1, ans₂[b]? = ans[b]? := fun b hb => hAnsLt b (by omega)
                      have hListIdx : ∀ {m pStart pEnd₁ pEnd₂ : Nat} {bs₁ bs₂ : List Nat} {xs₁ xs₂ : Array F},
                          decodeSqueezeList modLimbs ofCanonical zeroF false slots ans pStart m = some (bs₁, xs₁, pEnd₁) →
                          decodeSqueezeList modLimbs ofCanonical zeroF false slots₂ ans₂ pStart m = some (bs₂, xs₂, pEnd₂) →
                          ∀ idx < m, slots[p₀]? = some (bs₁.getD idx 0) →
                            decodeSqueezeList modLimbs ofCanonical zeroF false slots ans pStart idx =
                              some (bs₁.take idx, xs₁.extract 0 idx, p₀) →
                            bs₂.getD idx 0 = bs₁.getD idx 0 := by
                        intro m pStart pEnd₁ pEnd₂ bs₁ bs₂ xs₁ xs₂ hd1 hd2 idx hidx hAtP hPref1
                        have hPref2 := decodeSqueezeList_prefix_eq modLimbs ofCanonical zeroF false
                          slots slots₂ ans ans₂ (p₀ - 1) (j₁ - 1) hSlM hAnsM idx pStart hPref1 (by omega)
                        obtain ⟨p2, _, _, hAt2, hPref2'⟩ :=
                          decodeSqueezeList_prefix_pos modLimbs ofCanonical zeroF false slots₂ ans₂ m pStart hd2 idx hidx
                        rw [hPref2] at hPref2'
                        injection hPref2' with hEq2
                        have hpEq : p₀ = p2 := congrArg (fun t => t.2.2) hEq2
                        rw [← hpEq, hSlAt, hAtP] at hAt2
                        exact (Option.some.inj hAt2).symm
                      dsimp only [decodeSpartanSlots] at hDec2
                      cases k1 : decodeSqueezeArray modLimbs ofCanonical zeroF slots₂ ans₂ pos shape.numRoundsX with
                      | none => simp only [k1, Option.bind_eq_bind, Option.bind_none] at hDec2; cases hDec2
                      | some q1 =>
                        rcases q1 with ⟨tauSlot2, tau2, qpos1⟩; simp only [k1, Option.bind_eq_bind, Option.bind_some] at hDec2
                        cases k2 : decodeSqueezeList modLimbs ofCanonical zeroF false slots₂ ans₂ qpos1 shape.numRoundsX with
                        | none => simp only [k2, Option.bind_none] at hDec2; cases hDec2
                        | some q2 =>
                          rcases q2 with ⟨rXSlots2, rX2, qpos2⟩; simp only [k2, Option.bind_some] at hDec2
                          cases k3 : decodeSqueeze modLimbs ofCanonical zeroF false slots₂ ans₂ qpos2 with
                          | none => simp only [k3, Option.bind_none] at hDec2; cases hDec2
                          | some q3 =>
                            rcases q3 with ⟨rInSlot2, rIn2, qpos3⟩; simp only [k3, Option.bind_some] at hDec2
                            cases k4 : decodeSqueezeList modLimbs ofCanonical zeroF false slots₂ ans₂ qpos3 shape.numRoundsY with
                            | none => simp only [k4, Option.bind_none] at hDec2; cases hDec2
                            | some q4 =>
                              rcases q4 with ⟨rYSlots2, rY2, qpos4⟩; simp only [k4, Option.bind_some] at hDec2
                              cases k5 : decodeSqueeze modLimbs ofCanonical zeroF false slots₂ ans₂ qpos4 with
                              | none => simp only [k5, Option.bind_none] at hDec2; cases hDec2
                              | some q5 =>
                                rcases q5 with ⟨betaSlot2, beta2, qpos5⟩; simp only [k5, Option.bind_some] at hDec2
                                cases k6 : decodeSqueezeList modLimbs ofCanonical zeroF false slots₂ ans₂ qpos5 shape.numRoundsK with
                                | none => simp only [k6, Option.bind_none] at hDec2; cases hDec2
                                | some q6 =>
                                  rcases q6 with ⟨rUSlots2, rU2, qpos6⟩; simp only [k6, Option.bind_some] at hDec2
                                  cases k7 : decodeSqueeze modLimbs ofCanonical zeroF false slots₂ ans₂ qpos6 with
                                  | none => simp only [k7, Option.bind_none] at hDec2; cases hDec2
                                  | some q7 =>
                                    rcases q7 with ⟨alphaSlot2, alpha2, qpos7⟩; simp only [k7, Option.bind_some] at hDec2
                                    cases k8 : decodeSqueeze modLimbs ofCanonical oneF true slots₂ ans₂ qpos7 with
                                    | none => simp only [k8, Option.bind_none] at hDec2; cases hDec2
                                    | some q8 =>
                                      rcases q8 with ⟨wSlot2, w2, qpos8⟩; simp only [k8, Option.bind_some] at hDec2
                                      cases k9 : decodeSqueezeList modLimbs ofCanonical oneF true slots₂ ans₂ qpos8 shape.numRoundsK with
                                      | none => simp only [k9, Option.bind_none] at hDec2; cases hDec2
                                      | some q9 =>
                                        rcases q9 with ⟨uSlots2, us2, qpos9⟩; simp only [k9, Option.bind_some] at hDec2
                                        cases k10 : decodeSqueeze modLimbs ofCanonical zeroF false slots₂ ans₂ qpos9 with
                                        | none => simp only [k10, Option.bind_none] at hDec2; cases hDec2
                                        | some q10 =>
                                          rcases q10 with ⟨cSlot2, c2, qpos10⟩
                                          simp only [k10, Option.bind_some, Option.some.injEq] at hDec2
                                          subst hDec2
                                          have hUp1 : pos1 ≤ p₀ → qpos1 = pos1 := fun h => by
                                            have e1 := decodeSqueezeArray_prefix_eq _ _ _ _ _ _ _ (p₀ - 1) (j₁ - 1) hSlM hAnsM h1 (by omega)
                                            rw [e1] at k1; injection k1 with h; exact congrArg (fun t => t.2.2) h.symm
                                          have hUp2 : pos2 ≤ p₀ → qpos2 = pos2 := fun h => by
                                            have hq1 := hUp1 (by omega); rw [hq1] at k2
                                            have e2 := decodeSqueezeList_prefix_eq _ _ _ _ _ _ _ _ (p₀ - 1) (j₁ - 1) hSlM hAnsM _ _ h2 (by omega)
                                            rw [e2] at k2; injection k2 with h; exact congrArg (fun t => t.2.2) h.symm
                                          have hUp3 : pos3 ≤ p₀ → qpos3 = pos3 := fun h => by
                                            have hq2 := hUp2 (by omega); rw [hq2] at k3
                                            have e3 := decodeSqueeze_prefix_eq _ _ _ _ _ _ _ _ (p₀ - 1) (j₁ - 1) hSlM hAnsM h3 (by omega)
                                            rw [e3] at k3; injection k3 with h; exact congrArg (fun t => t.2.2) h.symm
                                          have hUp4 : pos4 ≤ p₀ → qpos4 = pos4 := fun h => by
                                            have hq3 := hUp3 (by omega); rw [hq3] at k4
                                            have e4 := decodeSqueezeList_prefix_eq _ _ _ _ _ _ _ _ (p₀ - 1) (j₁ - 1) hSlM hAnsM _ _ h4 (by omega)
                                            rw [e4] at k4; injection k4 with h; exact congrArg (fun t => t.2.2) h.symm
                                          have hUp5 : pos5 ≤ p₀ → qpos5 = pos5 := fun h => by
                                            have hq4 := hUp4 (by omega); rw [hq4] at k5
                                            have e5 := decodeSqueeze_prefix_eq _ _ _ _ _ _ _ _ (p₀ - 1) (j₁ - 1) hSlM hAnsM h5 (by omega)
                                            rw [e5] at k5; injection k5 with h; exact congrArg (fun t => t.2.2) h.symm
                                          have hUp6 : pos6 ≤ p₀ → qpos6 = pos6 := fun h => by
                                            have hq5 := hUp5 (by omega); rw [hq5] at k6
                                            have e6 := decodeSqueezeList_prefix_eq _ _ _ _ _ _ _ _ (p₀ - 1) (j₁ - 1) hSlM hAnsM _ _ h6 (by omega)
                                            rw [e6] at k6; injection k6 with h; exact congrArg (fun t => t.2.2) h.symm
                                          refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
                                          · intro hEq; subst hEq
                                            have hA2 := (decodeSqueezeArray_slot_at _ _ _ _ _ k1).1
                                            rw [hSlAt, hTauAt] at hA2; exact (Option.some.inj hA2).symm
                                          · intro idx hidx hAtP hPref1 hGe
                                            have hq1 := hUp1 hGe; rw [hq1] at k2
                                            exact hListIdx h2 k2 idx hidx hAtP hPref1
                                          · intro hEq; subst hEq
                                            have hq2 := hUp2 le_rfl; rw [hq2] at k3
                                            have hA2 := decodeSqueeze_slot_at _ _ _ _ _ _ k3
                                            rw [hSlAt, hRInAt] at hA2; exact (Option.some.inj hA2).symm
                                          · intro idx hidx hAtP hPref1 hGe
                                            have hq3 := hUp3 hGe; rw [hq3] at k4
                                            exact hListIdx h4 k4 idx hidx hAtP hPref1
                                          · intro hEq; subst hEq
                                            have hq4 := hUp4 le_rfl; rw [hq4] at k5
                                            have hA2 := decodeSqueeze_slot_at _ _ _ _ _ _ k5
                                            rw [hSlAt, hBetaAt] at hA2; exact (Option.some.inj hA2).symm
                                          · intro idx hidx hAtP hPref1 hGe
                                            have hq5 := hUp5 hGe; rw [hq5] at k6
                                            exact hListIdx h6 k6 idx hidx hAtP hPref1
                                          · intro hEq; subst hEq
                                            have hq6 := hUp6 le_rfl; rw [hq6] at k7
                                            have hA2 := decodeSqueeze_slot_at _ _ _ _ _ _ k7
                                            rw [hSlAt, hAlphaAt] at hA2; exact (Option.some.inj hA2).symm

/-- `SlotUniqueBeforeVal` bundle for all 7 Stages 1–3 + `alpha` ratchet slot families of a Spartan branch. -/
structure SpartanStagesUniqueBeforeVal {arity : Nat} {UserH : Type}
    (pp : PublicParams arity UserH)
    (detProver : OracleComp NovaROSpec (Nat × Vector VestaFp arity × CompressedSNARK arity))
    {F : Type} (shape : R1CSShape F) (getSp : DecodedBoundary → DecodedSpartan F) : Prop where
  tau : SlotUniqueBeforeVal pp detProver (fun v => (getSp v.2.1).tauSlot)
  rX : ∀ idx < shape.numRoundsX, SlotUniqueBeforeVal pp detProver (fun v => (getSp v.2.1).rXSlots.getD idx 0)
  rIn : SlotUniqueBeforeVal pp detProver (fun v => (getSp v.2.1).rInSlot)
  rY : ∀ idx < shape.numRoundsY, SlotUniqueBeforeVal pp detProver (fun v => (getSp v.2.1).rYSlots.getD idx 0)
  beta : SlotUniqueBeforeVal pp detProver (fun v => (getSp v.2.1).betaSlot)
  rU : ∀ idx < shape.numRoundsK, SlotUniqueBeforeVal pp detProver (fun v => (getSp v.2.1).rUSlots.getD idx 0)
  alpha : SlotUniqueBeforeVal pp detProver (fun v => (getSp v.2.1).alphaSlot)

lemma stages123_slots_uniqueBeforeVal {arity : Nat} {UserH : Type}
    (pp : PublicParams arity UserH)
    (detProver : OracleComp NovaROSpec (Nat × Vector VestaFp arity × CompressedSNARK arity)) :
    SpartanStagesUniqueBeforeVal pp detProver pp.shapePrimary (·.sp1) ∧
    SpartanStagesUniqueBeforeVal pp detProver pp.shapeSecondary (·.sp2) := by
  have hMemList : ∀ (l : List Nat) (idx : Nat), idx < l.length → l.getD idx 0 ∈ l := by
    intro l idx hidx
    have hEq : l.getD idx 0 = l[idx]'hidx := by simp [List.getD, hidx]
    rw [hEq]; exact List.getElem_mem hidx
  have hCommon : ∀ {ω tail₁ tail₂ : List NovaROAns} {j₁ j₂ : Nat} {a₁ a₂ : NovaROAns} {v₁ v₂ : BoundaryRunView arity}
      (hqp : (runDetState projNovaROAns ω detProver (∅, fun _ => none, #[])).2.2.2.size ≤ j₁)
      (hj₁₂ : j₁ < j₂) (hj₂Len : j₂ < ω.length)
      (hRun₁ : runView pp detProver (ω.take j₁ ++ [a₁] ++ tail₁) = some v₁)
      (hRun₂ : runView pp detProver (ω.take j₂ ++ [a₂] ++ tail₂) = some v₂),
      (v₁.2.1.sp1.tauSlot = j₁ → v₂.2.1.sp1.tauSlot = j₁) ∧
      (∀ idx < pp.shapePrimary.numRoundsX, v₁.2.1.sp1.rXSlots.getD idx 0 = j₁ → v₂.2.1.sp1.rXSlots.getD idx 0 = j₁) ∧
      (v₁.2.1.sp1.rInSlot = j₁ → v₂.2.1.sp1.rInSlot = j₁) ∧
      (∀ idx < pp.shapePrimary.numRoundsY, v₁.2.1.sp1.rYSlots.getD idx 0 = j₁ → v₂.2.1.sp1.rYSlots.getD idx 0 = j₁) ∧
      (v₁.2.1.sp1.betaSlot = j₁ → v₂.2.1.sp1.betaSlot = j₁) ∧
      (∀ idx < pp.shapePrimary.numRoundsK, v₁.2.1.sp1.rUSlots.getD idx 0 = j₁ → v₂.2.1.sp1.rUSlots.getD idx 0 = j₁) ∧
      (v₁.2.1.sp1.alphaSlot = j₁ → v₂.2.1.sp1.alphaSlot = j₁) ∧
      (v₁.2.1.sp2.tauSlot = j₁ → v₂.2.1.sp2.tauSlot = j₁) ∧
      (∀ idx < pp.shapeSecondary.numRoundsX, v₁.2.1.sp2.rXSlots.getD idx 0 = j₁ → v₂.2.1.sp2.rXSlots.getD idx 0 = j₁) ∧
      (v₁.2.1.sp2.rInSlot = j₁ → v₂.2.1.sp2.rInSlot = j₁) ∧
      (∀ idx < pp.shapeSecondary.numRoundsY, v₁.2.1.sp2.rYSlots.getD idx 0 = j₁ → v₂.2.1.sp2.rYSlots.getD idx 0 = j₁) ∧
      (v₁.2.1.sp2.betaSlot = j₁ → v₂.2.1.sp2.betaSlot = j₁) ∧
      (∀ idx < pp.shapeSecondary.numRoundsK, v₁.2.1.sp2.rUSlots.getD idx 0 = j₁ → v₂.2.1.sp2.rUSlots.getD idx 0 = j₁) ∧
      (v₁.2.1.sp2.alphaSlot = j₁ → v₂.2.1.sp2.alphaSlot = j₁) := by
    intro ω tail₁ tail₂ j₁ j₂ a₁ a₂ v₁ v₂ hqp hj₁₂ hj₂Len hRun₁ hRun₂
    obtain ⟨slots₁, slots₂, ans₁, ans₂, hDec₁, hDec₂, hRat⟩ :=
      uniqueBeforeVal_prefix_agree hqp hj₁₂ hj₂Len hRun₁ hRun₂
    obtain ⟨pos2_1, pos4_1, a1, a2, a3, a4⟩ := decodeBoundary_unpack hDec₁
    obtain ⟨pos2_2, pos4_2, b1, b2, b3, b4⟩ := decodeBoundary_unpack hDec₂
    have hPos2Eq : ∀ p₀, 1 ≤ p₀ → 1 ≤ j₁ → pos2_1 ≤ p₀ →
        (∀ i < p₀, slots₂[i]? = slots₁[i]? ∧ ∃ b < j₁, slots₁[i]? = some b) →
        (∀ b < j₁, ans₂[b]? = ans₁[b]?) → pos2_2 = pos2_1 := by
      intro p₀ hp₀Pos hj₁Pos hm hSlLt hAnsLt
      have hSlM : ∀ i ≤ p₀ - 1, slots₂[i]? = slots₁[i]? ∧ ∃ b ≤ j₁ - 1, slots₁[i]? = some b := fun i hi => by
        obtain ⟨heq, b, hbLt, hsb⟩ := hSlLt i (by omega); exact ⟨heq, b, by omega, hsb⟩
      have e1 := decodeSqueeze_prefix_eq _ _ _ _ _ _ _ _ (p₀ - 1) (j₁ - 1) hSlM (fun b hb => hAnsLt b (by omega)) a1 (by omega)
      rw [e1] at b1; injection b1 with h; exact congrArg (fun x => x.2.2) h.symm
    have hPos4Eq : ∀ p₀, 1 ≤ p₀ → 1 ≤ j₁ → pos4_1 ≤ p₀ →
        (∀ i < p₀, slots₂[i]? = slots₁[i]? ∧ ∃ b < j₁, slots₁[i]? = some b) →
        (∀ b < j₁, ans₂[b]? = ans₁[b]?) → pos4_2 = pos4_1 := by
      intro p₀ hp₀Pos hj₁Pos hm hSlLt hAnsLt
      have hSlM : ∀ i ≤ p₀ - 1, slots₂[i]? = slots₁[i]? ∧ ∃ b ≤ j₁ - 1, slots₁[i]? = some b := fun i hi => by
        obtain ⟨heq, b, hbLt, hsb⟩ := hSlLt i (by omega); exact ⟨heq, b, by omega, hsb⟩
      have hAnsM : ∀ b ≤ j₁ - 1, ans₂[b]? = ans₁[b]? := fun b hb => hAnsLt b (by omega)
      have hPos2Lt : pos2_1 < v₁.2.1.sp1.nextPos :=
        (decodeSpartanSlots_pos_bounds _ _ _ _ _ _ _ _ a2).1
      have hSp1Lt : v₁.2.1.sp1.nextPos < pos4_1 := decodeSqueeze_pos_lt _ _ _ _ _ _ a3
      have hp2 := hPos2Eq p₀ hp₀Pos hj₁Pos (by omega) hSlLt hAnsLt
      rw [hp2] at b2
      have e2 := decodeSpartanSlots_prefix_eq _ _ _ _ _ _ _ _ _ (p₀ - 1) (j₁ - 1) pos2_1 hSlM hAnsM a2 (by omega)
      rw [e2] at b2; injection b2 with hSp1Eq
      rw [hSp1Eq.symm] at b3
      have e3 := decodeSqueeze_prefix_eq _ _ _ _ _ _ _ _ (p₀ - 1) (j₁ - 1) hSlM hAnsM a3 (by omega)
      rw [e3] at b3; injection b3 with h; exact congrArg (fun x => x.2.2) h.symm
    obtain ⟨hRX1Len, hRY1Len, hRU1Len, pRX1, pRIn1, pRY1, pBeta1, pRU1, pAlpha1,
      h10, h11, h12, h13, h14, h15, _, hTauAt1, hRInAt1, hBetaAt1, hAlphaAt1, hRXP1, hRYP1, hRUP1, hSp1Eq⟩ :=
      decodeSpartanSlots_stages123_pos_bounds _ _ _ _ _ _ _ _ a2
    obtain ⟨hRX2Len, hRY2Len, hRU2Len, pRX2, pRIn2, pRY2, pBeta2, pRU2, pAlpha2,
      h20, h21, h22, h23, h24, h25, _, hTauAt2, hRInAt2, hBetaAt2, hAlphaAt2, hRXP2, hRYP2, hRUP2, hSp2Eq⟩ :=
      decodeSpartanSlots_stages123_pos_bounds _ _ _ _ _ _ _ _ a4
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro hEq; subst hEq
      obtain ⟨hp₀Pos, hj₁Pos, hSlAt, hSlLt, hAnsLt⟩ := hRat pos2_1 hTauAt1 (by simp [spartanRatchetChain])
      rw [hPos2Eq pos2_1 hp₀Pos hj₁Pos le_rfl hSlLt hAnsLt] at b2
      exact (hSp1Eq slots₂ ans₂ pos2_1 _ v₂.2.1.sp1 hp₀Pos hj₁Pos (hSlAt.trans hTauAt1.symm) hSlLt hAnsLt b2).1 rfl
    · intro idx hidx hEq
      obtain ⟨pIdx, hpGe, _, hpAt, hpPref⟩ := hRXP1 idx hidx
      have hMem : v₁.2.1.sp1.rXSlots.getD idx 0 ∈ spartanRatchetChain v₁.2.1.sp1 := by
        have hm := hMemList v₁.2.1.sp1.rXSlots idx (by omega)
        simp only [spartanRatchetChain, List.mem_append, List.mem_cons]; tauto
      subst hEq
      obtain ⟨hp₀Pos, hj₁Pos, hSlAt, hSlLt, hAnsLt⟩ := hRat pIdx hpAt
        (List.mem_cons_of_mem _ (List.mem_append_left _ hMem))
      rw [hPos2Eq pIdx hp₀Pos hj₁Pos (by omega) hSlLt hAnsLt] at b2
      exact (hSp1Eq slots₂ ans₂ pIdx _ v₂.2.1.sp1 hp₀Pos hj₁Pos (hSlAt.trans hpAt.symm) hSlLt hAnsLt b2).2.1 idx hidx hpAt hpPref hpGe
    · intro hEq; subst hEq
      obtain ⟨hp₀Pos, hj₁Pos, hSlAt, hSlLt, hAnsLt⟩ := hRat pRIn1 hRInAt1 (by simp [spartanRatchetChain])
      rw [hPos2Eq pRIn1 hp₀Pos hj₁Pos (by omega) hSlLt hAnsLt] at b2
      exact (hSp1Eq slots₂ ans₂ pRIn1 _ v₂.2.1.sp1 hp₀Pos hj₁Pos (hSlAt.trans hRInAt1.symm) hSlLt hAnsLt b2).2.2.1 rfl
    · intro idx hidx hEq
      obtain ⟨pIdx, hpGe, _, hpAt, hpPref⟩ := hRYP1 idx hidx
      have hMem : v₁.2.1.sp1.rYSlots.getD idx 0 ∈ spartanRatchetChain v₁.2.1.sp1 := by
        have hm := hMemList v₁.2.1.sp1.rYSlots idx (by omega)
        simp only [spartanRatchetChain, List.mem_append, List.mem_cons]; tauto
      subst hEq
      obtain ⟨hp₀Pos, hj₁Pos, hSlAt, hSlLt, hAnsLt⟩ := hRat pIdx hpAt
        (List.mem_cons_of_mem _ (List.mem_append_left _ hMem))
      rw [hPos2Eq pIdx hp₀Pos hj₁Pos (by omega) hSlLt hAnsLt] at b2
      exact (hSp1Eq slots₂ ans₂ pIdx _ v₂.2.1.sp1 hp₀Pos hj₁Pos (hSlAt.trans hpAt.symm) hSlLt hAnsLt b2).2.2.2.1 idx hidx hpAt hpPref hpGe
    · intro hEq; subst hEq
      obtain ⟨hp₀Pos, hj₁Pos, hSlAt, hSlLt, hAnsLt⟩ := hRat pBeta1 hBetaAt1 (by simp [spartanRatchetChain])
      rw [hPos2Eq pBeta1 hp₀Pos hj₁Pos (by omega) hSlLt hAnsLt] at b2
      exact (hSp1Eq slots₂ ans₂ pBeta1 _ v₂.2.1.sp1 hp₀Pos hj₁Pos (hSlAt.trans hBetaAt1.symm) hSlLt hAnsLt b2).2.2.2.2.1 rfl
    · intro idx hidx hEq
      obtain ⟨pIdx, hpGe, _, hpAt, hpPref⟩ := hRUP1 idx hidx
      have hMem : v₁.2.1.sp1.rUSlots.getD idx 0 ∈ spartanRatchetChain v₁.2.1.sp1 := by
        have hm := hMemList v₁.2.1.sp1.rUSlots idx (by omega)
        simp only [spartanRatchetChain, List.mem_append, List.mem_cons]; tauto
      subst hEq
      obtain ⟨hp₀Pos, hj₁Pos, hSlAt, hSlLt, hAnsLt⟩ := hRat pIdx hpAt
        (List.mem_cons_of_mem _ (List.mem_append_left _ hMem))
      rw [hPos2Eq pIdx hp₀Pos hj₁Pos (by omega) hSlLt hAnsLt] at b2
      exact (hSp1Eq slots₂ ans₂ pIdx _ v₂.2.1.sp1 hp₀Pos hj₁Pos (hSlAt.trans hpAt.symm) hSlLt hAnsLt b2).2.2.2.2.2.1 idx hidx hpAt hpPref hpGe
    · intro hEq; subst hEq
      obtain ⟨hp₀Pos, hj₁Pos, hSlAt, hSlLt, hAnsLt⟩ := hRat pAlpha1 hAlphaAt1 (by simp [spartanRatchetChain])
      rw [hPos2Eq pAlpha1 hp₀Pos hj₁Pos (by omega) hSlLt hAnsLt] at b2
      exact (hSp1Eq slots₂ ans₂ pAlpha1 _ v₂.2.1.sp1 hp₀Pos hj₁Pos (hSlAt.trans hAlphaAt1.symm) hSlLt hAnsLt b2).2.2.2.2.2.2 rfl
    -- `sp2`:
    · intro hEq; subst hEq
      obtain ⟨hp₀Pos, hj₁Pos, hSlAt, hSlLt, hAnsLt⟩ := hRat pos4_1 hTauAt2
        (List.mem_cons_of_mem _ (List.mem_append_right _ (List.mem_cons_of_mem _ (by simp [spartanRatchetChain]))))
      rw [hPos4Eq pos4_1 hp₀Pos hj₁Pos le_rfl hSlLt hAnsLt] at b4
      exact (hSp2Eq slots₂ ans₂ pos4_1 _ v₂.2.1.sp2 hp₀Pos hj₁Pos (hSlAt.trans hTauAt2.symm) hSlLt hAnsLt b4).1 rfl
    · intro idx hidx hEq
      obtain ⟨pIdx, hpGe, _, hpAt, hpPref⟩ := hRXP2 idx hidx
      have hMem : v₁.2.1.sp2.rXSlots.getD idx 0 ∈ spartanRatchetChain v₁.2.1.sp2 := by
        have hm := hMemList v₁.2.1.sp2.rXSlots idx (by omega)
        simp only [spartanRatchetChain, List.mem_append, List.mem_cons]; tauto
      subst hEq
      obtain ⟨hp₀Pos, hj₁Pos, hSlAt, hSlLt, hAnsLt⟩ := hRat pIdx hpAt
        (List.mem_cons_of_mem _ (List.mem_append_right _ (List.mem_cons_of_mem _ hMem)))
      rw [hPos4Eq pIdx hp₀Pos hj₁Pos (by omega) hSlLt hAnsLt] at b4
      exact (hSp2Eq slots₂ ans₂ pIdx _ v₂.2.1.sp2 hp₀Pos hj₁Pos (hSlAt.trans hpAt.symm) hSlLt hAnsLt b4).2.1 idx hidx hpAt hpPref hpGe
    · intro hEq; subst hEq
      obtain ⟨hp₀Pos, hj₁Pos, hSlAt, hSlLt, hAnsLt⟩ := hRat pRIn2 hRInAt2
        (List.mem_cons_of_mem _ (List.mem_append_right _ (List.mem_cons_of_mem _ (by simp [spartanRatchetChain]))))
      rw [hPos4Eq pRIn2 hp₀Pos hj₁Pos (by omega) hSlLt hAnsLt] at b4
      exact (hSp2Eq slots₂ ans₂ pRIn2 _ v₂.2.1.sp2 hp₀Pos hj₁Pos (hSlAt.trans hRInAt2.symm) hSlLt hAnsLt b4).2.2.1 rfl
    · intro idx hidx hEq
      obtain ⟨pIdx, hpGe, _, hpAt, hpPref⟩ := hRYP2 idx hidx
      have hMem : v₁.2.1.sp2.rYSlots.getD idx 0 ∈ spartanRatchetChain v₁.2.1.sp2 := by
        have hm := hMemList v₁.2.1.sp2.rYSlots idx (by omega)
        simp only [spartanRatchetChain, List.mem_append, List.mem_cons]; tauto
      subst hEq
      obtain ⟨hp₀Pos, hj₁Pos, hSlAt, hSlLt, hAnsLt⟩ := hRat pIdx hpAt
        (List.mem_cons_of_mem _ (List.mem_append_right _ (List.mem_cons_of_mem _ hMem)))
      rw [hPos4Eq pIdx hp₀Pos hj₁Pos (by omega) hSlLt hAnsLt] at b4
      exact (hSp2Eq slots₂ ans₂ pIdx _ v₂.2.1.sp2 hp₀Pos hj₁Pos (hSlAt.trans hpAt.symm) hSlLt hAnsLt b4).2.2.2.1 idx hidx hpAt hpPref hpGe
    · intro hEq; subst hEq
      obtain ⟨hp₀Pos, hj₁Pos, hSlAt, hSlLt, hAnsLt⟩ := hRat pBeta2 hBetaAt2
        (List.mem_cons_of_mem _ (List.mem_append_right _ (List.mem_cons_of_mem _ (by simp [spartanRatchetChain]))))
      rw [hPos4Eq pBeta2 hp₀Pos hj₁Pos (by omega) hSlLt hAnsLt] at b4
      exact (hSp2Eq slots₂ ans₂ pBeta2 _ v₂.2.1.sp2 hp₀Pos hj₁Pos (hSlAt.trans hBetaAt2.symm) hSlLt hAnsLt b4).2.2.2.2.1 rfl
    · intro idx hidx hEq
      obtain ⟨pIdx, hpGe, _, hpAt, hpPref⟩ := hRUP2 idx hidx
      have hMem : v₁.2.1.sp2.rUSlots.getD idx 0 ∈ spartanRatchetChain v₁.2.1.sp2 := by
        have hm := hMemList v₁.2.1.sp2.rUSlots idx (by omega)
        simp only [spartanRatchetChain, List.mem_append, List.mem_cons]; tauto
      subst hEq
      obtain ⟨hp₀Pos, hj₁Pos, hSlAt, hSlLt, hAnsLt⟩ := hRat pIdx hpAt
        (List.mem_cons_of_mem _ (List.mem_append_right _ (List.mem_cons_of_mem _ hMem)))
      rw [hPos4Eq pIdx hp₀Pos hj₁Pos (by omega) hSlLt hAnsLt] at b4
      exact (hSp2Eq slots₂ ans₂ pIdx _ v₂.2.1.sp2 hp₀Pos hj₁Pos (hSlAt.trans hpAt.symm) hSlLt hAnsLt b4).2.2.2.2.2.1 idx hidx hpAt hpPref hpGe
    · intro hEq; subst hEq
      obtain ⟨hp₀Pos, hj₁Pos, hSlAt, hSlLt, hAnsLt⟩ := hRat pAlpha2 hAlphaAt2
        (List.mem_cons_of_mem _ (List.mem_append_right _ (List.mem_cons_of_mem _ (by simp [spartanRatchetChain]))))
      rw [hPos4Eq pAlpha2 hp₀Pos hj₁Pos (by omega) hSlLt hAnsLt] at b4
      exact (hSp2Eq slots₂ ans₂ pAlpha2 _ v₂.2.1.sp2 hp₀Pos hj₁Pos (hSlAt.trans hAlphaAt2.symm) hSlLt hAnsLt b4).2.2.2.2.2.2 rfl
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩⟩
  · intro ω j₁ j₂ a₁ a₂ t₁ t₂ v₁ v₂ hqp hj₁₂ hj₂Len h1 hs1 h2 hs2
    dsimp only at hs1 hs2; have := (hCommon hqp hj₁₂ hj₂Len h1 h2).1 hs1; omega
  · intro idx hidx ω j₁ j₂ a₁ a₂ t₁ t₂ v₁ v₂ hqp hj₁₂ hj₂Len h1 hs1 h2 hs2
    dsimp only at hs1 hs2; have := (hCommon hqp hj₁₂ hj₂Len h1 h2).2.1 idx hidx hs1; omega
  · intro ω j₁ j₂ a₁ a₂ t₁ t₂ v₁ v₂ hqp hj₁₂ hj₂Len h1 hs1 h2 hs2
    dsimp only at hs1 hs2; have := (hCommon hqp hj₁₂ hj₂Len h1 h2).2.2.1 hs1; omega
  · intro idx hidx ω j₁ j₂ a₁ a₂ t₁ t₂ v₁ v₂ hqp hj₁₂ hj₂Len h1 hs1 h2 hs2
    dsimp only at hs1 hs2; have := (hCommon hqp hj₁₂ hj₂Len h1 h2).2.2.2.1 idx hidx hs1; omega
  · intro ω j₁ j₂ a₁ a₂ t₁ t₂ v₁ v₂ hqp hj₁₂ hj₂Len h1 hs1 h2 hs2
    dsimp only at hs1 hs2; have := (hCommon hqp hj₁₂ hj₂Len h1 h2).2.2.2.2.1 hs1; omega
  · intro idx hidx ω j₁ j₂ a₁ a₂ t₁ t₂ v₁ v₂ hqp hj₁₂ hj₂Len h1 hs1 h2 hs2
    dsimp only at hs1 hs2; have := (hCommon hqp hj₁₂ hj₂Len h1 h2).2.2.2.2.2.1 idx hidx hs1; omega
  · intro ω j₁ j₂ a₁ a₂ t₁ t₂ v₁ v₂ hqp hj₁₂ hj₂Len h1 hs1 h2 hs2
    dsimp only at hs1 hs2; have := (hCommon hqp hj₁₂ hj₂Len h1 h2).2.2.2.2.2.2.1 hs1; omega
  · intro ω j₁ j₂ a₁ a₂ t₁ t₂ v₁ v₂ hqp hj₁₂ hj₂Len h1 hs1 h2 hs2
    dsimp only at hs1 hs2; have := (hCommon hqp hj₁₂ hj₂Len h1 h2).2.2.2.2.2.2.2.1 hs1; omega
  · intro idx hidx ω j₁ j₂ a₁ a₂ t₁ t₂ v₁ v₂ hqp hj₁₂ hj₂Len h1 hs1 h2 hs2
    dsimp only at hs1 hs2; have := (hCommon hqp hj₁₂ hj₂Len h1 h2).2.2.2.2.2.2.2.2.1 idx hidx hs1; omega
  · intro ω j₁ j₂ a₁ a₂ t₁ t₂ v₁ v₂ hqp hj₁₂ hj₂Len h1 hs1 h2 hs2
    dsimp only at hs1 hs2; have := (hCommon hqp hj₁₂ hj₂Len h1 h2).2.2.2.2.2.2.2.2.2.1 hs1; omega
  · intro idx hidx ω j₁ j₂ a₁ a₂ t₁ t₂ v₁ v₂ hqp hj₁₂ hj₂Len h1 hs1 h2 hs2
    dsimp only at hs1 hs2; have := (hCommon hqp hj₁₂ hj₂Len h1 h2).2.2.2.2.2.2.2.2.2.2.1 idx hidx hs1; omega
  · intro ω j₁ j₂ a₁ a₂ t₁ t₂ v₁ v₂ hqp hj₁₂ hj₂Len h1 hs1 h2 hs2
    dsimp only at hs1 hs2; have := (hCommon hqp hj₁₂ hj₂Len h1 h2).2.2.2.2.2.2.2.2.2.2.2.1 hs1; omega
  · intro idx hidx ω j₁ j₂ a₁ a₂ t₁ t₂ v₁ v₂ hqp hj₁₂ hj₂Len h1 hs1 h2 hs2
    dsimp only at hs1 hs2; have := (hCommon hqp hj₁₂ hj₂Len h1 h2).2.2.2.2.2.2.2.2.2.2.2.2.1 idx hidx hs1; omega
  · intro ω j₁ j₂ a₁ a₂ t₁ t₂ v₁ v₂ hqp hj₁₂ hj₂Len h1 hs1 h2 hs2
    dsimp only at hs1 hs2; have := (hCommon hqp hj₁₂ hj₂Len h1 h2).2.2.2.2.2.2.2.2.2.2.2.2.2 hs1; omega

/-- A single-slot preimage hit at slot `j`: one of the first `j + 1` fresh queries (indices `0..j`,
all determined by `pref.take j` BEFORE `pref[j]` is revealed) has parent digest equal to `pref[j].1`. -/
def BadAtSlot {γ : Type} (oa : OracleComp NovaROSpec γ) (j : Nat) (pref : List NovaROAns) : Prop :=
  ∃ i : Fin (j + 1),
    match nthFreshQuery oa ((pref.take j).take i.val) with
    | none => False
    | some q => parentDigestOfQuery q = some (pref[j]?.getD default).1

/-- Preimage hit occurring inside the prover-query prefix (`j < Q`). -/
def BadPreimagePrefix {γ : Type} (oa : OracleComp NovaROSpec γ) (Q : Nat) (ω : List NovaROAns) : Prop :=
  ∃ j : Fin Q, BadAtSlot oa j.val ω

lemma stP_expand_none_of_not_badAtSlot {γ : Type} (oa : OracleComp NovaROSpec γ)
    (j : Nat) (pref : List NovaROAns) (hLen : pref.length = j + 1)
    (hNot : ¬ BadAtSlot oa j pref)
    {rem : OracleComp NovaROSpec γ} {stP : DetROState NovaROSpec.Domain NovaROAns NovaROSpec}
    (hRun : detPrefixRun pref oa (∅, fun _ => none, #[]) = .inr (rem, stP))
    (n : Nat) :
    ∀ q ∈ expandKeys (pref[j]?.getD default).1 n, stP.1 q = none := by
  intro q hq
  rcases List.mem_map.mp hq with ⟨idx, _, rfl⟩
  by_contra hNe
  have hDom := (detPrefixRun_st_dom_nthFreshQuery pref oa).2.2
  rw [hRun] at hDom; dsimp only at hDom
  obtain ⟨k, hkLt, _, hkEq⟩ := hDom _ hNe
  have hkLe : k < j + 1 := by omega
  apply hNot
  refine ⟨⟨k, hkLe⟩, ?_⟩
  have hTk : (pref.take j).take k = pref.take k := by rw [List.take_take, Nat.min_eq_left (by omega)]
  rw [hTk, hkEq]
  exact parentDigestOfQuery_expand _ _

lemma badAtSlot_take_iff {γ : Type} (oa : OracleComp NovaROSpec γ) (j : Nat) (ω : List NovaROAns) :
    BadAtSlot oa j (ω.take (j + 1)) ↔ BadAtSlot oa j ω := by
  unfold BadAtSlot
  have hTk : (ω.take (j + 1)).take j = ω.take j := by rw [List.take_take, Nat.min_eq_left (Nat.le_succ j)]
  have hAt : (ω.take (j + 1))[j]? = ω[j]? := List.getElem?_take_of_lt (Nat.lt_succ_self j)
  rw [hTk, hAt]

private lemma prEvent_eq_lintegral_ite_aux {α : Type} (c : ProbComp α) (P : α → Prop) :
    letI : MeasurableSpace α := ⊤
    letI : DecidablePred P := fun _ => Classical.propDecidable _
    Pr{let x ← c}[P x] = ∫⁻ x : α, (if P x then (1 : ℝ≥0∞) else 0) ∂𝒟[c] := by
  classical
  let : MeasurableSpace α := ⊤
  rw [prEvent_eq_evalDist_of_discrete, ← one_mul (𝒟[c] _),
    ← MeasureTheory.lintegral_indicator_const MeasurableSet.of_discrete]
  refine MeasureTheory.lintegral_congr fun x => ?_
  by_cases hx : P x <;> simp [Set.indicator, hx]

private lemma prEvent_congr_pred_aux {α : Type} (c : ProbComp α) {P Q : α → Prop}
    (h : ∀ x, P x ↔ Q x) :
    Pr{let x ← c}[P x] = Pr{let x ← c}[Q x] := by
  classical
  let : MeasurableSpace α := ⊤
  rw [prEvent_eq_evalDist_of_discrete, prEvent_eq_evalDist_of_discrete]
  congr 1; ext x; exact h x

private lemma prEvent_mono_imp_aux {α : Type} (c : ProbComp α) (P Q : α → Prop)
    (h : ∀ x, P x → Q x) :
    Pr{let x ← c}[P x] ≤ Pr{let x ← c}[Q x] := by
  classical
  let : MeasurableSpace α := ⊤
  rw [prEvent_eq_lintegral_ite_aux, prEvent_eq_lintegral_ite_aux]
  refine MeasureTheory.lintegral_mono fun x => ?_
  split_ifs with hp hq
  · exact le_rfl
  · exact absurd (h x hp) hq
  · exact bot_le
  · exact le_rfl

private lemma prEvent_exists_fin_le_aux {α : Type} {n : Nat}
    (c : ProbComp α) (P : Fin n → α → Prop) :
    Pr{let x ← c}[∃ i : Fin n, P i x] ≤ ∑ i : Fin n, Pr{let x ← c}[P i x] := by
  classical
  let : MeasurableSpace α := ⊤
  have hLin : ∀ (s : Finset (Fin n)),
      (∑ i ∈ s, Pr{let x ← c}[P i x]) =
      ∫⁻ x : α, (∑ i ∈ s, if P i x then (1 : ℝ≥0∞) else 0) ∂𝒟[c] := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp
    | @insert a s ha ih =>
        simp only [Finset.sum_insert ha, ih]
        rw [prEvent_eq_lintegral_ite_aux, ← MeasureTheory.lintegral_add_left Measurable.of_discrete]
  rw [prEvent_eq_lintegral_ite_aux, hLin]
  refine MeasureTheory.lintegral_mono fun x => ?_
  split_ifs with hx
  · rcases hx with ⟨i, hi⟩
    refine le_trans ?_ (Finset.single_le_sum (fun _ _ => bot_le) (Finset.mem_univ i))
    simp [hi]
  · exact bot_le

lemma prEvent_badAtSlot_fixed_prefix {γ : Type} (oa : OracleComp NovaROSpec γ)
    (j : Nat) (pref₀ : List NovaROAns) (hLen : pref₀.length = j) :
    Pr{let a ← ($ᵗ NovaROAns : ProbComp NovaROAns)}[BadAtSlot oa j (pref₀ ++ [a])] ≤
      ((j + 1 : Nat) : ℝ≥0∞) / (2 ^ 256 : ℝ≥0∞) := by
  have hImpl : ∀ a : NovaROAns, BadAtSlot oa j (pref₀ ++ [a]) →
      ∃ i : Fin (j + 1),
        match nthFreshQuery oa (pref₀.take i.val) with
        | none => False
        | some q => parentDigestOfQuery q = some a.1 := by
    intro a ⟨i, hi⟩
    have hT : (pref₀ ++ [a]).take j = pref₀ := List.take_left' hLen
    have hA : (pref₀ ++ [a])[j]? = some a := by rw [List.getElem?_append_right hLen.le, hLen]; simp
    rw [hT, hA] at hi; exact ⟨i, hi⟩
  refine le_trans (prEvent_mono_imp_aux _ _ _ hImpl) ?_
  calc Pr{let a ← ($ᵗ NovaROAns : ProbComp NovaROAns)}[∃ i : Fin (j + 1),
          match nthFreshQuery oa (pref₀.take i.val) with
          | none => False
          | some q => parentDigestOfQuery q = some a.1]
      ≤ ∑ i : Fin (j + 1), Pr{let a ← ($ᵗ NovaROAns : ProbComp NovaROAns)}[
          match nthFreshQuery oa (pref₀.take i.val) with
          | none => False
          | some q => parentDigestOfQuery q = some a.1] :=
        prEvent_exists_fin_le_aux _ _
    _ ≤ ∑ _i : Fin (j + 1), (1 : ℝ≥0∞) / (2 ^ 256 : ℝ≥0∞) := by
        refine Finset.sum_le_sum fun i _ => ?_
        cases hQ : nthFreshQuery oa (pref₀.take i.val) with
        | none =>
            have h0 : Pr{let a ← ($ᵗ NovaROAns : ProbComp NovaROAns)}[False] = 0 := by
              let : MeasurableSpace NovaROAns := ⊤
              rw [prEvent_eq_evalDist_of_discrete]; simp
            exact h0 ▸ bot_le
        | some q =>
            dsimp only
            cases hP : parentDigestOfQuery q with
            | none =>
                have h0 : Pr{let a ← ($ᵗ NovaROAns : ProbComp NovaROAns)}[none = some a.1] = 0 := by
                  let : MeasurableSpace NovaROAns := ⊤
                  rw [prEvent_eq_evalDist_of_discrete]; simp
                rw [h0]; exact bot_le
            | some d =>
                have hEq : Pr{let a ← ($ᵗ NovaROAns : ProbComp NovaROAns)}[some d = some a.1] =
                    Pr{let a ← ($ᵗ NovaROAns : ProbComp NovaROAns)}[a.1 = d] :=
                  prEvent_congr_pred_aux _ fun a => by simp [eq_comm]
                rw [hEq, prEvent_uniform_novaROAns_fst_eq d]
    _ = ((j + 1 : Nat) : ℝ≥0∞) / (2 ^ 256 : ℝ≥0∞) := by
        simp [Finset.sum_const, nsmul_eq_mul, div_eq_mul_inv]

lemma prEvent_badPreimagePrefix_le {γ : Type} (oa : OracleComp NovaROSpec γ)
    (Q N_max : Nat) (hQN : Q ≤ N_max) :
    Pr{let ω ← sampleTape NovaROAns N_max}[BadPreimagePrefix oa Q ω] ≤
      ((Q * (Q + 1) : Nat) : ℝ≥0∞) / (2 * (2 ^ 256 : ℝ≥0∞)) := by
  let : MeasurableSpace (List NovaROAns) := ⊤
  have hTake := sampleTape_take_eq NovaROAns (k := Q) (n := N_max) hQN
  have hEq : Pr{let ω ← sampleTape NovaROAns N_max}[BadPreimagePrefix oa Q ω] =
      Pr{let pref ← sampleTape NovaROAns Q}[badPreimage oa Q pref] := by
    rw [← prEvent_congr hTake, prEvent_map_eq]
    refine prEvent_congr_pred_aux _ fun ω => ?_
    unfold BadPreimagePrefix BadAtSlot badPreimage
    constructor
    · rintro ⟨j, i, hi⟩
      refine ⟨j, i, ?_⟩
      have h1 : (ω.take Q).take i.val = (ω.take j.val).take i.val := by
        rw [List.take_take, List.take_take, Nat.min_eq_left (by omega), Nat.min_eq_left (by omega)]
      have h2 : (ω.take Q)[j.val]? = ω[j.val]? := List.getElem?_take_of_lt j.isLt
      rw [h1, h2]; exact hi
    · rintro ⟨j, i, hi⟩
      refine ⟨j, i, ?_⟩
      have h1 : (ω.take j.val).take i.val = (ω.take Q).take i.val := by
        rw [List.take_take, List.take_take, Nat.min_eq_left (by omega), Nat.min_eq_left (by omega)]
      have h2 : (ω.take Q)[j.val]? = ω[j.val]? := List.getElem?_take_of_lt j.isLt
      rw [h1, ← h2]; exact hi
  rw [hEq]
  exact prEvent_badPreimage_le oa Q

lemma prEvent_badAtSlot_afterProver_le {arity Q N_max : Nat} {UserH : Type}
    {pp : PublicParams arity UserH}
    {detProver : OracleComp NovaROSpec (Nat × Vector VestaFp arity × CompressedSNARK arity)}
    (hQ : OracleComp.IsQueryBoundP detProver (fun _ => True) Q)
    {slotOf : BoundaryRunView arity → Nat}
    (hUniq : SlotUniqueBeforeVal pp detProver slotOf) :
    Pr{let ω ← sampleTape NovaROAns N_max}[
      ∃ v, runView pp detProver ω = some v ∧ Q ≤ slotOf v ∧ slotOf v < N_max ∧
        BadAtSlot (detCompressedSNARKROMGame pp detProver) (slotOf v) ω] ≤
      (N_max : ℝ≥0∞) / (2 ^ 256 : ℝ≥0∞) := by
  classical
  let oa := detCompressedSNARKROMGame pp detProver
  let : MeasurableSpace (List NovaROAns) := ⊤
  let H : Fin N_max → List NovaROAns → Prop := fun j pref₀ =>
    Q ≤ j.val ∧ ∃ a tail v, runView pp detProver (pref₀ ++ [a] ++ tail) = some v ∧ slotOf v = j.val
  have hPrSplit :
      Pr{let ω ← sampleTape NovaROAns N_max}[
        ∃ v, runView pp detProver ω = some v ∧ Q ≤ slotOf v ∧ slotOf v < N_max ∧ BadAtSlot oa (slotOf v) ω] ≤
      ∑ j : Fin N_max, Pr{let ω ← sampleTape NovaROAns N_max}[
        H j (ω.take j.val) ∧ BadAtSlot oa j.val (ω.take (j.val + 1))] := by
    refine le_trans ?_ (prEvent_exists_fin_le_aux (sampleTape NovaROAns N_max)
      (fun j ω => H j (ω.take j.val) ∧ BadAtSlot oa j.val (ω.take (j.val + 1))))
    rw [prEvent_eq_lintegral_ite_aux, prEvent_eq_lintegral_ite_aux]
    refine MeasureTheory.lintegral_mono_ae
      (evalDist.ae_of_forall_mem_support _ _ MeasurableSet.of_discrete fun ω hω => ?_)
    have hLen : ω.length = N_max := sampleTape_length NovaROAns N_max hω
    split_ifs with h1 h2
    · exact le_rfl
    · exfalso; apply h2
      rcases h1 with ⟨v, hRun, hGeQ, hLtN, hBad⟩
      refine ⟨⟨slotOf v, hLtN⟩, ⟨hGeQ, ω[slotOf v]'(by omega), ω.drop (slotOf v + 1), v, ?_, rfl⟩,
        (badAtSlot_take_iff oa (slotOf v) ω).mpr hBad⟩
      have hEq : ω.take (slotOf v) ++ [ω[slotOf v]'(by omega)] ++ ω.drop (slotOf v + 1) = ω := by
        rw [← List.take_succ_eq_append_getElem (by omega), List.take_append_drop]
      rwa [hEq]
    · exact bot_le
    · exact le_rfl
  have hEach : ∀ j : Fin N_max,
      Pr{let ω ← sampleTape NovaROAns N_max}[
        H j (ω.take j.val) ∧ BadAtSlot oa j.val (ω.take (j.val + 1))] ≤
      Pr{let ω ← sampleTape NovaROAns N_max}[H j (ω.take j.val)] *
        ((N_max : ℝ≥0∞) / (2 ^ 256 : ℝ≥0∞)) := by
    intro j
    have hTake := sampleTape_take_eq NovaROAns (k := j.val + 1) (n := N_max) (Nat.succ_le_of_lt j.isLt)
    have hLHS : Pr{let ω ← sampleTape NovaROAns N_max}[
          H j (ω.take j.val) ∧ BadAtSlot oa j.val (ω.take (j.val + 1))] =
        Pr{let pref ← sampleTape NovaROAns (j.val + 1)}[H j (pref.take j.val) ∧ BadAtSlot oa j.val pref] := by
      rw [← prEvent_congr hTake, prEvent_map_eq]
      refine prEvent_congr_pred_aux _ fun ω => ?_
      rw [List.take_take, Nat.min_eq_left (Nat.le_succ j.val)]
    have hRHS : Pr{let ω ← sampleTape NovaROAns N_max}[H j (ω.take j.val)] =
        Pr{let pref₀ ← sampleTape NovaROAns j.val}[H j pref₀] := by
      have hT0 := sampleTape_take_eq NovaROAns (k := j.val) (n := N_max) (le_of_lt j.isLt)
      rw [← prEvent_congr hT0, prEvent_map_eq]
    rw [hLHS, hRHS]
    rw [prEvent_congr (sampleTape_add_one_right NovaROAns j.val), prEvent_bind_eq_lintegral_of_discrete]
    calc (∫⁻ pref₀ : List NovaROAns,
            Pr{let x ← (do let a ← ($ᵗ NovaROAns : ProbComp NovaROAns); pure (pref₀ ++ [a]))}[
              H j (x.take j.val) ∧ BadAtSlot oa j.val x]
            ∂𝒟[sampleTape NovaROAns j.val])
        ≤ ∫⁻ pref₀ : List NovaROAns,
            (if H j pref₀ then ((N_max : ℝ≥0∞) / (2 ^ 256 : ℝ≥0∞)) else 0)
            ∂𝒟[sampleTape NovaROAns j.val] := by
          refine MeasureTheory.lintegral_mono_ae
            (evalDist.ae_of_forall_mem_support _ _ MeasurableSet.of_discrete fun pref₀ hP0 => ?_)
          have hLen0 : pref₀.length = j.val := sampleTape_length NovaROAns j.val hP0
          rw [← map_eq_pure_bind, prEvent_map_eq]
          have hPred : ∀ a, (H j ((pref₀ ++ [a]).take j.val) ∧ BadAtSlot oa j.val (pref₀ ++ [a])) ↔
              (H j pref₀ ∧ BadAtSlot oa j.val (pref₀ ++ [a])) := fun a => by rw [List.take_left' hLen0]
          rw [prEvent_congr_pred_aux _ hPred]
          split_ifs with hH
          · refine le_trans (prEvent_mono_imp_aux _ _ _ fun a ha => ha.2) ?_
            refine le_trans (prEvent_badAtSlot_fixed_prefix oa j.val pref₀ hLen0) ?_
            gcongr; exact_mod_cast (Nat.succ_le_of_lt j.isLt)
          · have h0 : Pr{let a ← ($ᵗ NovaROAns : ProbComp NovaROAns)}[
                H j pref₀ ∧ BadAtSlot oa j.val (pref₀ ++ [a])] = 0 := by
              let : MeasurableSpace NovaROAns := ⊤
              rw [prEvent_eq_evalDist_of_discrete]; simp [hH]
            rw [h0]
      _ = Pr{let pref₀ ← sampleTape NovaROAns j.val}[H j pref₀] * ((N_max : ℝ≥0∞) / (2 ^ 256 : ℝ≥0∞)) := by
          have hind : (fun pref₀ : List NovaROAns => if H j pref₀ then ((N_max : ℝ≥0∞) / (2 ^ 256 : ℝ≥0∞)) else 0) =
              Set.indicator {pref₀ : List NovaROAns | H j pref₀} (fun _ => ((N_max : ℝ≥0∞) / (2 ^ 256 : ℝ≥0∞))) := by
            ext x; simp [Set.indicator]
          rw [hind, MeasureTheory.lintegral_indicator_const MeasurableSet.of_discrete,
            ← prEvent_eq_evalDist_of_discrete, mul_comm]
  have hDisjSum :
      (∑ j : Fin N_max, Pr{let ω ← sampleTape NovaROAns N_max}[H j (ω.take j.val)]) ≤ 1 := by
    have hLin : ∀ (s : Finset (Fin N_max)),
        (∑ j ∈ s, Pr{let ω ← sampleTape NovaROAns N_max}[H j (ω.take j.val)]) =
        ∫⁻ ω : List NovaROAns, (∑ j ∈ s, if H j (ω.take j.val) then (1 : ℝ≥0∞) else 0)
          ∂𝒟[sampleTape NovaROAns N_max] := by
      intro s
      induction s using Finset.induction_on with
      | empty => simp
      | @insert a s ha ih =>
          simp only [Finset.sum_insert ha, ih]
          rw [prEvent_eq_lintegral_ite_aux, ← MeasureTheory.lintegral_add_left Measurable.of_discrete]
          refine MeasureTheory.lintegral_congr fun ω => ?_
          by_cases hax : H a (ω.take a.val) <;> simp [hax]
    rw [hLin]
    calc (∫⁻ ω : List NovaROAns, (∑ j : Fin N_max, if H j (ω.take j.val) then (1 : ℝ≥0∞) else 0)
            ∂𝒟[sampleTape NovaROAns N_max])
        ≤ ∫⁻ _ : List NovaROAns, (1 : ℝ≥0∞) ∂𝒟[sampleTape NovaROAns N_max] := by
          refine MeasureTheory.lintegral_mono_ae
            (evalDist.ae_of_forall_mem_support _ _ MeasurableSet.of_discrete fun ω hω => ?_)
          have hLen : ω.length = N_max := sampleTape_length NovaROAns N_max hω
          have hQLe : (runDetState projNovaROAns ω detProver (∅, fun _ => none, #[])).2.2.2.size ≤ Q := by
            simpa using runDetState_size_le_of_isQueryBoundP projNovaROAns ω detProver Q hQ (∅, fun _ => none, #[])
          set S := Finset.univ.filter (fun j : Fin N_max => H j (ω.take j.val))
          have hEqS : (∑ j : Fin N_max, if H j (ω.take j.val) then (1 : ℝ≥0∞) else 0) = (S.card : ℝ≥0∞) := by
            rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul, mul_one]
          rw [hEqS]
          have hCard : S.card ≤ 1 := by
            refine Finset.card_le_one.mpr fun j1 hj1 j2 hj2 => ?_
            by_contra hNe
            rcases (Finset.mem_filter.mp hj1).2 with ⟨hGe1, a1, t1, v1, hr1, hs1⟩
            rcases (Finset.mem_filter.mp hj2).2 with ⟨hGe2, a2, t2, v2, hr2, hs2⟩
            rcases Nat.lt_or_gt_of_ne (Fin.val_ne_of_ne hNe) with hlt | hgt
            · exact hUniq ω j1.val j2.val a1 a2 t1 t2 v1 v2 (le_trans hQLe hGe1) hlt (hLen ▸ j2.isLt) hr1 hs1 hr2 hs2
            · exact hUniq ω j2.val j1.val a2 a1 t2 t1 v2 v1 (le_trans hQLe hGe2) hgt (hLen ▸ j1.isLt) hr2 hs2 hr1 hs1
          exact_mod_cast hCard
      _ = 1 := by rw [MeasureTheory.lintegral_const, evalDist_apply_univ_eq_one, mul_one]
  calc Pr{let ω ← sampleTape NovaROAns N_max}[
          ∃ v, runView pp detProver ω = some v ∧ Q ≤ slotOf v ∧ slotOf v < N_max ∧ BadAtSlot oa (slotOf v) ω]
      ≤ ∑ j : Fin N_max, Pr{let ω ← sampleTape NovaROAns N_max}[
          H j (ω.take j.val) ∧ BadAtSlot oa j.val (ω.take (j.val + 1))] := hPrSplit
    _ ≤ ∑ j : Fin N_max, Pr{let ω ← sampleTape NovaROAns N_max}[H j (ω.take j.val)] *
          ((N_max : ℝ≥0∞) / (2 ^ 256 : ℝ≥0∞)) := Finset.sum_le_sum fun j _ => hEach j
    _ = (∑ j : Fin N_max, Pr{let ω ← sampleTape NovaROAns N_max}[H j (ω.take j.val)]) *
          ((N_max : ℝ≥0∞) / (2 ^ 256 : ℝ≥0∞)) := (Finset.sum_mul ..).symm
    _ ≤ 1 * ((N_max : ℝ≥0∞) / (2 ^ 256 : ℝ≥0∞)) := by gcongr
    _ = (N_max : ℝ≥0∞) / (2 ^ 256 : ℝ≥0∞) := one_mul _

/-! ### Section B: Prefill Ratchet Root / MLE-Zero Bounds and Stages 1–3 Prefix Chain -/

private lemma detLogShaImpl_freePure_err {α β : Type} (tape : List NovaROAns) (e : α) (v : β)
    (log₀ log₁ : Array NovaROSpec.Domain)
    (st₀ st₁ : DetROState NovaROSpec.Domain NovaROAns NovaROSpec)
    (h : ((simulateQ (detLogShaImpl projNovaROAns tape)
      (PFunctor.FreeM.pure (Except.error e : Except α β))).run log₀).run st₀ =
      ((Except.ok v, log₁), st₁)) : False := by
  have h' : ((simulateQ (detLogShaImpl projNovaROAns tape)
      (pure (Except.error e : Except α β))).run log₀).run st₀ = ((Except.ok v, log₁), st₁) := h
  simp only [simulateQ_pure, StateT.run_pure] at h'
  change ((Except.error e, log₀), st₀) = ((Except.ok v, log₁), st₁) at h'
  cases h'

private lemma detTraceExtends_of_detLogShaImpl_eq {β : Type} (tape : List NovaROAns)
    {comp : OracleComp Sha256ROSpec β} {log₀ log₁ : Array NovaROSpec.Domain}
    {st₀ st₁ : DetROState NovaROSpec.Domain NovaROAns NovaROSpec} {v : β}
    (hInv : TapeInv projNovaROAns tape st₀)
    (hRun : ((simulateQ (detLogShaImpl projNovaROAns tape) comp).run log₀).run st₀ = ((v, log₁), st₁)) :
    DetTraceExtends projNovaROAns tape st₀ st₁ log₀ log₁ := by
  have h := (detLogShaImpl_extends projNovaROAns tape comp log₀ hInv).1
  change DetTraceExtends projNovaROAns tape st₀
    (((simulateQ (detLogShaImpl projNovaROAns tape) comp).run log₀).run st₀).2 log₀
    (((simulateQ (detLogShaImpl projNovaROAns tape) comp).run log₀).run st₀).1.2 at h
  rw [hRun] at h; exact h

private lemma detTraceExtends_of_detLogImpl_eq {β : Type} (tape : List NovaROAns)
    {comp : OracleComp NovaROSpec β} {log₀ log₁ : Array NovaROSpec.Domain}
    {st₀ st₁ : DetROState NovaROSpec.Domain NovaROAns NovaROSpec} {v : β}
    (hInv : TapeInv projNovaROAns tape st₀)
    (hRun : ((simulateQ (detLogImpl projNovaROAns tape) comp).run log₀).run st₀ = ((v, log₁), st₁)) :
    DetTraceExtends projNovaROAns tape st₀ st₁ log₀ log₁ := by
  have h := (detLogImpl_extends projNovaROAns tape comp log₀ hInv).1
  change DetTraceExtends projNovaROAns tape st₀
    (((simulateQ (detLogImpl projNovaROAns tape) comp).run log₀).run st₀).2 log₀
    (((simulateQ (detLogImpl projNovaROAns tape) comp).run log₀).run st₀).1.2 at h
  rw [hRun] at h; exact h

lemma mem_support_sampleTape_of_length (n : Nat) :
    ∀ (xs : List NovaROAns), xs.length = n → xs ∈ support (sampleTape NovaROAns n)
  | [], h => by
      cases n with
      | zero => simp [sampleTape]
      | succ m => simp at h
  | a :: rest, h => by
      cases n with
      | zero => simp at h
      | succ m =>
          simp only [sampleTape, support_bind, Set.mem_iUnion, support_pure, Set.mem_singleton_iff]
          exact ⟨a, mem_support_uniformSample NovaROAns, rest, mem_support_sampleTape_of_length m rest (by simpa using h), rfl⟩

lemma exists_tail_of_mem_support_prefill {γ : Type} (oa : OracleComp NovaROSpec γ)
    (N_max : Nat) (hQ : OracleComp.IsQueryBoundP oa (fun _ => True) N_max)
    (b : Fin N_max) (pref : List NovaROAns) (hPrefLen : pref.length = b.val + 1)
    {rem : OracleComp NovaROSpec γ} {stP : DetROState NovaROSpec.Domain NovaROAns NovaROSpec}
    (hRun : detPrefixRun pref oa (∅, fun _ => none, #[]) = .inr (rem, stP))
    (A_keys B_keys : List NovaROSpec.Domain)
    (hNdA : A_keys.Nodup) (hNdB : B_keys.Nodup)
    (hCA : ∀ q ∈ A_keys, stP.1 q = none) (hCB : ∀ q ∈ B_keys, stP.1 q = none)
    (hDisj : ∀ q ∈ B_keys, q ∉ A_keys)
    (valsA valsB : List NovaROAns) (hLenA : valsA.length = A_keys.length) (hLenB : valsB.length = B_keys.length)
    {res : γ × DetROState NovaROSpec.Domain NovaROAns NovaROSpec}
    (hMem : res ∈ support ((simulateQ (lazyPrefillROImpl
      (insertPrefillKeys (insertPrefillKeys (fun _ => none) A_keys valsA) B_keys valsB)) rem).run stP)) :
    ∃ tail : List NovaROAns, tail.length = N_max - (b.val + 1) ∧
      runDetState projNovaROAns (pref ++ tail) oa (∅, fun _ => none, #[]) = res := by
  have hDist := prefill_runDetState_split oa N_max hQ b pref hPrefLen hRun
    A_keys B_keys hNdA hNdB hCA hCB hDisj
  have hSupEq : support ((fun tail => runDetState projNovaROAns (pref ++ tail) oa (∅, fun _ => none, #[])) <$>
      sampleTape NovaROAns (N_max - (b.val + 1))) =
      support (do
        let valsA' ← sampleTape NovaROAns A_keys.length
        let valsB' ← sampleTape NovaROAns B_keys.length
        let pAB' := insertPrefillKeys (insertPrefillKeys (fun _ => none) A_keys valsA') B_keys valsB'
        (simulateQ (lazyPrefillROImpl pAB') rem).run stP) := by
    let : MeasurableSpace (γ × DetROState NovaROSpec.Domain NovaROAns NovaROSpec) := ⊤
    ext x
    rw [mem_support_iff_evalDist_singleton_pos, mem_support_iff_evalDist_singleton_pos, hDist.evalDist_eq]
  have hInRHS : res ∈ support (do
      let valsA' ← sampleTape NovaROAns A_keys.length
      let valsB' ← sampleTape NovaROAns B_keys.length
      let pAB' := insertPrefillKeys (insertPrefillKeys (fun _ => none) A_keys valsA') B_keys valsB'
      (simulateQ (lazyPrefillROImpl pAB') rem).run stP) := by
    simp only [support_bind, Set.mem_iUnion]
    exact ⟨valsA, mem_support_sampleTape_of_length _ _ hLenA,
      valsB, mem_support_sampleTape_of_length _ _ hLenB, hMem⟩
  rw [← hSupEq, support_map] at hInRHS
  rcases hInRHS with ⟨tail, hTailMem, hTailEq⟩
  exact ⟨tail, sampleTape_length NovaROAns _ hTailMem, hTailEq⟩

lemma decodeSqueeze_eq_firstAccepted {F : Type}
    (modLimbs : Limbs4) (ofCanonical : Limbs4 → F) (fallback : F) (nonZero : Bool)
    (tape : List NovaROAns) (tr : ROTranscript) (label : String)
    (log₀ : Array NovaROSpec.Domain) {st₀ st₁ stV : DetROState NovaROSpec.Domain NovaROAns NovaROSpec}
    {log₁ logV : Array NovaROSpec.Domain} {x xDec : F} {tr' : ROTranscript} {rb pos' : Nat}
    (hInv : TapeInv projNovaROAns tape st₀)
    (hAllSome : ∀ q ∈ logV.toList, ∃ b, stV.2.1 q = some b)
    (hRun : ((simulateQ (detLogShaImpl projNovaROAns tape)
      (ROTranscript.squeezeWith modLimbs ofCanonical fallback nonZero tr label)).run log₀).run st₀ =
      (((x, tr'), log₁), st₁))
    (hExt : DetTraceExtends projNovaROAns tape st₁ stV log₁ logV)
    (hDec : decodeSqueeze modLimbs ofCanonical fallback nonZero
      (logV.toList.filterMap stV.2.1) stV.2.2.toList log₀.size = some (rb, xDec, pos')) :
    x = xDec ∧ pos' = log₁.size ∧ rb < stV.2.2.size ∧
    ∀ (tapeB : List NovaROAns) (hLenB : transcriptSqueezeMaxAttempts ≤ tapeB.length),
      (∀ j (hj : j < transcriptSqueezeMaxAttempts),
        let q : NovaROSpec.Domain := Sum.inl (encodeExpandQueryBytes transcriptExpandDomainTag
          (stV.2.2.toList[rb]?.getD default).1 (UInt64.ofNat j))
        stV.1 q = none ∨ stV.1 q = some (tapeB[j]'(by omega)).1) →
      ∃ rest, firstAcceptedFromTape modLimbs ofCanonical nonZero transcriptSqueezeMaxAttempts tapeB = some (xDec, rest) := by
  dsimp only [ROTranscript.squeezeWith] at hRun
  rw [detLogShaImpl_bind] at hRun
  cases hR : ((simulateQ (detLogShaImpl projNovaROAns tape) (tr.ratchet label)).run log₀).run st₀ with
  | mk r1 stR =>
    rcases r1 with ⟨⟨seed, trR⟩, logR⟩
    rw [hR] at hRun; dsimp only at hRun
    rw [detLogShaImpl_bind] at hRun
    cases hS : ((simulateQ (detLogShaImpl projNovaROAns tape)
        (romSampleFromBase modLimbs ofCanonical fallback nonZero transcriptExpandDomainTag seed 0
          transcriptSqueezeMaxAttempts)).run logR).run stR with
    | mk r2 stS =>
      rcases r2 with ⟨⟨xS, ctrS⟩, logS⟩
      rw [hS] at hRun
      simp only [simulateQ_pure, StateT.run_pure] at hRun
      rcases hRun with ⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl⟩
      have hRatExt := detTraceExtends_of_detLogShaImpl_eq tape hInv hR
      have hInvR := hRatExt.2.1
      have hSampExt := detTraceExtends_of_detLogShaImpl_eq tape hInvR hS
      have hExtRV := detTraceExtends_trans hSampExt hExt
      obtain ⟨hLogR, rb0, hrb0Lt, _, hSlotR, _, _, hSeedEq, _⟩ :=
        detLogShaImpl_ratchet tape tr label log₀ hInv hAllSome hR hExtRV
      dsimp only [decodeSqueeze] at hDec
      rw [hSlotR, Option.bind_eq_bind, Option.bind_some] at hDec
      cases hDS : decodeSampleFromBase modLimbs ofCanonical nonZero rb0
          (logV.toList.filterMap stV.2.1) stV.2.2.toList (log₀.size + 1) transcriptSqueezeMaxAttempts with
      | none => simp only [hDS] at hDec; cases hDec
      | some pDS =>
          rcases pDS with ⟨valDS, posDS⟩
          simp only [hDS] at hDec
          rcases hDec with ⟨rfl, rfl, rfl⟩
          have hLogRSz : log₀.size + 1 = logR.size := by rw [hLogR, Array.size_push]
          rw [hLogRSz] at hDS
          have hSpec := decodeSampleFromBase_spec modLimbs ofCanonical fallback nonZero rb
            transcriptExpandDomainTag seed tape hAllSome transcriptSqueezeMaxAttempts 0 logR stR
            hInvR hS hExt hDS
          refine ⟨hSpec.1.symm, hSpec.2.1, hrb0Lt, fun tapeB hLenB hAg => ?_⟩
          have hAg' : ∀ j (hj : j < transcriptSqueezeMaxAttempts),
              let q : NovaROSpec.Domain := Sum.inl (encodeExpandQueryBytes transcriptExpandDomainTag
                seed (0 + UInt64.ofNat j))
              stV.1 q = none ∨ stV.1 q = some (tapeB[j]'(by omega)).1 := by
            intro j hj; dsimp only
            rw [UInt64.zero_add, hSeedEq]; exact hAg j hj
          have hFA := romSampleFromBase_eq_firstAccepted modLimbs ofCanonical fallback nonZero seed tape
            hAllSome transcriptSqueezeMaxAttempts 0 tapeB hLenB hAg' logR stR hInvR hS hExt
          cases hEq : firstAcceptedFromTape modLimbs ofCanonical nonZero transcriptSqueezeMaxAttempts tapeB with
          | none =>
              rw [hEq] at hFA
              have hNone := hFA.2.2.2 rb
              rw [hDS] at hNone; cases hNone
          | some p =>
              rcases p with ⟨v, rest⟩
              rw [hEq] at hFA
              exact ⟨rest, by dsimp only; rw [hSpec.1, hFA.1]⟩

lemma decodeSqueezeArray_eq_sampleSeqArray {F : Type}
    (modLimbs : Limbs4) (ofCanonical : Limbs4 → F) (fallback : F) (n : Nat)
    (tape : List NovaROAns) (tr : ROTranscript) (label : String)
    (log₀ : Array NovaROSpec.Domain) {st₀ st₁ stV : DetROState NovaROSpec.Domain NovaROAns NovaROSpec}
    {log₁ logV : Array NovaROSpec.Domain} {xs xsDec : Array F} {tr' : ROTranscript} {rb pos' : Nat}
    (hInv : TapeInv projNovaROAns tape st₀)
    (hAllSome : ∀ q ∈ logV.toList, ∃ b, stV.2.1 q = some b)
    (hRun : ((simulateQ (detLogShaImpl projNovaROAns tape)
      (ROTranscript.squeezeArrayWith modLimbs ofCanonical fallback tr label n)).run log₀).run st₀ =
      (((xs, tr'), log₁), st₁))
    (hExt : DetTraceExtends projNovaROAns tape st₁ stV log₁ logV)
    (hDec : decodeSqueezeArray modLimbs ofCanonical fallback
      (logV.toList.filterMap stV.2.1) stV.2.2.toList log₀.size n = some (rb, xsDec, pos')) :
    xs = xsDec ∧ pos' = log₁.size ∧ rb < stV.2.2.size ∧
    ∀ (tapeB : List NovaROAns) (hLenB : n * transcriptSqueezeMaxAttempts ≤ tapeB.length),
      (∀ j (hj : j < n * transcriptSqueezeMaxAttempts),
        let q : NovaROSpec.Domain := Sum.inl (encodeExpandQueryBytes transcriptExpandDomainTag
          (stV.2.2.toList[rb]?.getD default).1 (UInt64.ofNat j))
        stV.1 q = none ∨ stV.1 q = some (tapeB[j]'(by omega)).1) →
      ∃ rest, sampleSeqArrayFromTape modLimbs ofCanonical transcriptSqueezeMaxAttempts n tapeB = some (xsDec, rest) := by
  dsimp only [ROTranscript.squeezeArrayWith] at hRun
  rw [detLogShaImpl_bind] at hRun
  cases hR : ((simulateQ (detLogShaImpl projNovaROAns tape) (tr.ratchet label)).run log₀).run st₀ with
  | mk r1 stR =>
    rcases r1 with ⟨⟨seed, trR⟩, logR⟩
    rw [hR] at hRun; dsimp only at hRun
    rw [detLogShaImpl_bind] at hRun
    cases hS : ((simulateQ (detLogShaImpl projNovaROAns tape)
        (romSampleArrayFromBase modLimbs ofCanonical fallback transcriptExpandDomainTag seed 0 n)).run logR).run stR with
    | mk r2 stS =>
      rcases r2 with ⟨⟨xsS, ctrS⟩, logS⟩
      rw [hS] at hRun
      simp only [simulateQ_pure, StateT.run_pure] at hRun
      rcases hRun with ⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl⟩
      have hRatExt := detTraceExtends_of_detLogShaImpl_eq tape hInv hR
      have hInvR := hRatExt.2.1
      have hSampExt := detTraceExtends_of_detLogShaImpl_eq tape hInvR hS
      have hExtRV := detTraceExtends_trans hSampExt hExt
      obtain ⟨hLogR, rb0, hrb0Lt, _, hSlotR, _, _, hSeedEq, _⟩ :=
        detLogShaImpl_ratchet tape tr label log₀ hInv hAllSome hR hExtRV
      dsimp only [decodeSqueezeArray] at hDec
      rw [hSlotR, Option.bind_eq_bind, Option.bind_some] at hDec
      cases hDS : decodeSampleArrayFromBase modLimbs ofCanonical rb0
          (logV.toList.filterMap stV.2.1) stV.2.2.toList (log₀.size + 1) n with
      | none => simp only [hDS] at hDec; cases hDec
      | some pDS =>
          rcases pDS with ⟨valDS, posDS⟩
          simp only [hDS] at hDec
          rcases hDec with ⟨rfl, rfl, rfl⟩
          have hLogRSz : log₀.size + 1 = logR.size := by rw [hLogR, Array.size_push]
          rw [hLogRSz] at hDS
          have hSpec := decodeSampleArrayFromBase_spec modLimbs ofCanonical fallback rb
            transcriptExpandDomainTag seed tape hAllSome n 0 logR stR hInvR hS hExt hDS
          refine ⟨hSpec.1.symm, hSpec.2.1, hrb0Lt, fun tapeB hLenB hAg => ?_⟩
          have hAg' : ∀ j (hj : j < n * transcriptSqueezeMaxAttempts),
              let q : NovaROSpec.Domain := Sum.inl (encodeExpandQueryBytes transcriptExpandDomainTag
                seed (0 + UInt64.ofNat j))
              stV.1 q = none ∨ stV.1 q = some (tapeB[j]'(by omega)).1 := by
            intro j hj; dsimp only
            rw [UInt64.zero_add, hSeedEq]; exact hAg j hj
          have hFA := romSampleArrayFromBase_eq_sampleSeqArray modLimbs ofCanonical fallback seed tape
            hAllSome n 0 tapeB hLenB hAg' logR stR hInvR hS hExt
          cases hEq : sampleSeqArrayFromTape modLimbs ofCanonical transcriptSqueezeMaxAttempts n tapeB with
          | none =>
              rw [hEq] at hFA
              have hNone := hFA rb
              rw [hDS] at hNone; cases hNone
          | some p =>
              rcases p with ⟨vs, rest⟩
              rw [hEq] at hFA
              exact ⟨rest, by dsimp only; rw [hSpec.1, hFA.1]⟩

lemma decodeSqueezeList_sumcheck_eq_firstAccepted {F Affine P : Type}
    (modLimbs : Limbs4) (ofCanonical : Limbs4 → F) (zeroF : F)
    (trOps : ROTranscriptOps F Affine)
    (hSqEq : trOps.squeeze = ROTranscript.squeezeWith modLimbs ofCanonical zeroF false)
    (encodePoly : P → Array F) (evalPoly : P → F → F → F) (label : String)
    (tape : List NovaROAns) {stV : DetROState NovaROSpec.Domain NovaROAns NovaROSpec}
    {logV : Array NovaROSpec.Domain}
    (hAllSome : ∀ q ∈ logV.toList, ∃ b, stV.2.1 q = some b)
    (polys : Array P) :
    ∀ (m j : Nat) (_hm : polys.size - j = m) (claim : F) (rs : Array F) (tr : ROTranscript)
      (log₀ : Array NovaROSpec.Domain) (st₀ : DetROState NovaROSpec.Domain NovaROAns NovaROSpec)
      {rsEnd : Array F} {claimEnd : F} {trEnd : ROTranscript}
      {logEnd : Array NovaROSpec.Domain} {stEnd : DetROState NovaROSpec.Domain NovaROAns NovaROSpec}
      {bs : List Nat} {xs : Array F} {pos' : Nat},
      TapeInv projNovaROAns tape st₀ →
      ((simulateQ (detLogShaImpl projNovaROAns tape)
        (romVerifySumcheckRounds trOps encodePoly evalPoly label polys j claim rs tr)).run log₀).run st₀ =
        (((rsEnd, claimEnd, trEnd), logEnd), stEnd) →
      DetTraceExtends projNovaROAns tape stEnd stV logEnd logV →
      decodeSqueezeList modLimbs ofCanonical zeroF false
        (logV.toList.filterMap stV.2.1) stV.2.2.toList log₀.size m = some (bs, xs, pos') →
      pos' = logEnd.size ∧ rsEnd = rs ++ xs ∧ bs.length = m ∧ xs.size = m ∧
      ∀ idx (_hidx : idx < m) (tapeB : List NovaROAns)
        (hLenB : transcriptSqueezeMaxAttempts ≤ tapeB.length),
        (∀ k (hk : k < transcriptSqueezeMaxAttempts),
          let q : NovaROSpec.Domain := Sum.inl (encodeExpandQueryBytes transcriptExpandDomainTag
            (stV.2.2.toList[bs.getD idx 0]?.getD default).1 (UInt64.ofNat k))
          stV.1 q = none ∨ stV.1 q = some (tapeB[k]'(by omega)).1) →
        ∃ rest, firstAcceptedFromTape modLimbs ofCanonical false transcriptSqueezeMaxAttempts tapeB =
          some (xs.getD idx (ofCanonical default), rest)
  | 0, j, hm, claim, rs, tr, log₀, st₀, rsEnd, claimEnd, trEnd, logEnd, stEnd, bs, xs, pos', _, hRun, _, hDec => by
      unfold romVerifySumcheckRounds at hRun
      rw [dite_eq_right (by omega)] at hRun
      simp only [simulateQ_pure, StateT.run_pure] at hRun
      rcases hRun with ⟨⟨⟨rfl, rfl, rfl⟩, rfl⟩, rfl⟩
      simp only [decodeSqueezeList, Option.some.injEq, Prod.mk.injEq] at hDec
      rcases hDec with ⟨rfl, rfl, rfl⟩
      exact ⟨rfl, by simp, rfl, rfl, fun _ h => absurd h (Nat.not_lt_zero _)⟩
  | m + 1, j, hm, claim, rs, tr, log₀, st₀, rsEnd, claimEnd, trEnd, logEnd, stEnd, bs, xs, pos',
      hInv0, hRun, hExt, hDec => by
      have hj : j < polys.size := by omega
      unfold romVerifySumcheckRounds at hRun
      rw [dite_eq_left hj, detLogShaImpl_bind] at hRun
      set tr1 := trOps.absorbScalarArray tr (Sumcheck.roundLabel label j) (encodePoly polys[j])
      cases hStep : ((simulateQ (detLogShaImpl projNovaROAns tape)
          (trOps.squeeze tr1 (Sumcheck.roundLabel label j))).run log₀).run st₀ with
      | mk r1 st1 =>
        rcases r1 with ⟨⟨rj, tr2⟩, log1⟩
        rw [hStep] at hRun; dsimp only at hRun
        have hE1 := detTraceExtends_of_detLogShaImpl_eq tape hInv0 hStep
        have hInv1 := hE1.2.1
        have hE2 := detTraceExtends_of_detLogShaImpl_eq tape hInv1 hRun
        have hExt1V := detTraceExtends_trans hE2 hExt
        obtain ⟨rb, x0, pos1, bsR, xsR, hDec1, hDecR, rfl, rfl⟩ :=
          (decodeSqueezeList_cons modLimbs ofCanonical zeroF false _ _ m log₀.size _ _ _).mp hDec
        rw [hSqEq] at hStep
        obtain ⟨hx0Eq, hPos1Eq, _, hFA0⟩ := decodeSqueeze_eq_firstAccepted modLimbs ofCanonical zeroF false
          tape tr1 (Sumcheck.roundLabel label j) log₀ hInv0 hAllSome hStep hExt1V hDec1
        subst hPos1Eq
        obtain ⟨hPosEnd, hrsEnd, hbsRLen, hxsRSz, hFAR⟩ :=
          decodeSqueezeList_sumcheck_eq_firstAccepted modLimbs ofCanonical zeroF trOps hSqEq encodePoly evalPoly label
            tape hAllSome polys m (j + 1) (by omega) (evalPoly polys[j] claim rj) (rs.push rj) tr2
            log1 st1 hInv1 hRun hExt hDecR
        refine ⟨hPosEnd, by rw [hrsEnd, hx0Eq, Array.push_eq_append, Array.append_assoc],
          by simp [hbsRLen], by simp [hxsRSz]; omega, fun idx hidx tapeB hLenB hAg => ?_⟩
        cases idx with
        | zero =>
            have hFA := hFA0 tapeB hLenB (by simpa [List.getD, List.getElem?_cons_zero] using hAg)
            simpa [Array.getD] using hFA
        | succ k =>
            have hkLt : k < m := by omega
            have hFA := hFAR k hkLt tapeB hLenB (by simpa [List.getD, List.getElem?_cons_succ] using hAg)
            have hGet : (#[x0] ++ xsR).getD (k + 1) (ofCanonical default) = xsR.getD k (ofCanonical default) := by
              have h1 : k + 1 < (#[x0] ++ xsR).size := by simp [hxsRSz]; omega
              have h2 : k < xsR.size := by omega
              simp only [Array.getD, h1, h2, ↓reduceDIte]
              change (#[x0] ++ xsR)[k + 1] = xsR[k]
              rw [Array.getElem_append_right (by simp)]
              simp
            simpa [hGet] using hFA

lemma decodeSqueezeList_ipa_pos_eq {Affine Scalar : Type} [PrimeField Scalar]
    (modLimbs : Limbs4) (ofCanonical : Limbs4 → Scalar) (oneF : Scalar)
    (trOps : ROTranscriptOps Scalar Affine)
    (hSqNzEq : trOps.squeezeNonZero = ROTranscript.squeezeWith modLimbs ofCanonical oneF true)
    (side : String) (tape : List NovaROAns)
    {stV : DetROState NovaROSpec.Domain NovaROAns NovaROSpec} {logV : Array NovaROSpec.Domain}
    (hAllSome : ∀ q ∈ logV.toList, ∃ b, stV.2.1 q = some b)
    (L R : Array Affine) :
    ∀ (m j : Nat) (_hm : j + m = L.size)
      (tr : ROTranscript) (us : Array Scalar)
      (log₀ : Array NovaROSpec.Domain)
      (st₀ : DetROState NovaROSpec.Domain NovaROAns NovaROSpec)
      {usEnd : Array Scalar} {trEnd : ROTranscript}
      {logEnd : Array NovaROSpec.Domain}
      {stEnd : DetROState NovaROSpec.Domain NovaROAns NovaROSpec}
      {bs : List Nat} {xs : Array Scalar} {pos' : Nat},
      TapeInv projNovaROAns tape st₀ →
      ((simulateQ (detLogShaImpl projNovaROAns tape)
        (romReplayIPARounds trOps side L R j tr us)).run log₀).run st₀ =
        ((Except.ok (usEnd, trEnd), logEnd), stEnd) →
      DetTraceExtends projNovaROAns tape stEnd stV logEnd logV →
      decodeSqueezeList modLimbs ofCanonical oneF true
        (logV.toList.filterMap stV.2.1) stV.2.2.toList log₀.size m = some (bs, xs, pos') →
      pos' = logEnd.size
  | 0, j, hm, tr, us, log₀, st₀, usEnd, trEnd, logEnd, stEnd, bs, xs, pos',
      _, hRun, _, hDec => by
      have hj : ¬ j < L.size := by omega
      unfold romReplayIPARounds at hRun
      rw [dite_eq_right hj] at hRun
      simp only [simulateQ_pure, StateT.run_pure] at hRun
      rcases hRun with ⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl⟩
      simp only [decodeSqueezeList, Option.some.injEq, Prod.mk.injEq] at hDec
      exact hDec.2.2.symm
  | m + 1, j, hm, tr, us, log₀, st₀, usEnd, trEnd, logEnd, stEnd, bs, xs, pos',
      hInv0, hRun, hExt, hDec => by
      have hj : j < L.size := by omega
      unfold romReplayIPARounds at hRun
      rw [dite_eq_left hj] at hRun
      by_cases hrj : j < R.size
      · rw [dite_eq_left hrj, detLogShaImpl_bind] at hRun
        cases hStep : ((simulateQ (detLogShaImpl projNovaROAns tape)
            (trOps.squeezeNonZero _ "ipa_round")).run log₀).run st₀ with
        | mk r1 st1 =>
          rcases r1 with ⟨⟨uj, tr2⟩, log1⟩
          rw [hStep] at hRun; dsimp only at hRun
          by_cases huz : (uj == 0) = true
          · rw [ite_eq_left huz] at hRun
            exact (detLogShaImpl_freePure_err _ _ _ _ _ _ _ hRun).elim
          · rw [ite_eq_right huz] at hRun
            have hE1 := detTraceExtends_of_detLogShaImpl_eq tape hInv0 hStep
            have hInv1 := hE1.2.1
            have hE2 := detTraceExtends_of_detLogShaImpl_eq tape hInv1 hRun
            have hExt1V := detTraceExtends_trans hE2 hExt
            obtain ⟨rb, x0, pos1, bsR, xsR, hDec1, hDecR, rfl, rfl⟩ :=
              (decodeSqueezeList_cons modLimbs ofCanonical oneF true _ _ m log₀.size _ _ _).mp hDec
            rw [hSqNzEq] at hStep
            obtain ⟨_, hPos1Eq, _, _⟩ := decodeSqueeze_eq_firstAccepted modLimbs ofCanonical oneF true
              tape _ "ipa_round" log₀ hInv0 hAllSome hStep hExt1V hDec1
            subst hPos1Eq
            exact decodeSqueezeList_ipa_pos_eq modLimbs ofCanonical oneF trOps hSqNzEq side tape hAllSome
              L R m (j + 1) (by omega) tr2 (us.push uj) log1 st1 hInv1 hRun hExt hDecR
      · rw [dite_eq_right hrj] at hRun
        exact (detLogShaImpl_freePure_err _ _ _ _ _ _ _ hRun).elim

/-- Bundle of `firstAcceptedFromTape` / `sampleSeqArrayFromTape` challenge witnesses for
Stages 1–3 + `alpha` of a single verified Spartan proof. -/
def SpartanChallengesAgree {F : Type}
    (modLimbs : Limbs4) (ofCanonical : Limbs4 → F) (shape : R1CSShape F)
    (stV : DetROState NovaROSpec.Domain NovaROAns NovaROSpec) (sp : DecodedSpartan F) : Prop :=
  (∀ (tapeB : List NovaROAns) (hLenB : shape.numRoundsX * transcriptSqueezeMaxAttempts ≤ tapeB.length),
    (∀ j (hj : j < shape.numRoundsX * transcriptSqueezeMaxAttempts),
      let q : NovaROSpec.Domain := Sum.inl (encodeExpandQueryBytes transcriptExpandDomainTag
        (stV.2.2.toList[sp.tauSlot]?.getD default).1 (UInt64.ofNat j))
      stV.1 q = none ∨ stV.1 q = some (tapeB[j]'(by omega)).1) →
    ∃ rest, sampleSeqArrayFromTape modLimbs ofCanonical transcriptSqueezeMaxAttempts shape.numRoundsX tapeB =
      some (sp.tau, rest)) ∧
  (∀ idx (hidx : idx < shape.numRoundsX) (tapeB : List NovaROAns)
    (hLenB : transcriptSqueezeMaxAttempts ≤ tapeB.length),
    (∀ k (hk : k < transcriptSqueezeMaxAttempts),
      let q : NovaROSpec.Domain := Sum.inl (encodeExpandQueryBytes transcriptExpandDomainTag
        (stV.2.2.toList[sp.rXSlots.getD idx 0]?.getD default).1 (UInt64.ofNat k))
      stV.1 q = none ∨ stV.1 q = some (tapeB[k]'(by omega)).1) →
    ∃ rest, firstAcceptedFromTape modLimbs ofCanonical false transcriptSqueezeMaxAttempts tapeB =
      some (sp.rX.getD idx (ofCanonical default), rest)) ∧
  (∀ (tapeB : List NovaROAns) (hLenB : transcriptSqueezeMaxAttempts ≤ tapeB.length),
    (∀ k (hk : k < transcriptSqueezeMaxAttempts),
      let q : NovaROSpec.Domain := Sum.inl (encodeExpandQueryBytes transcriptExpandDomainTag
        (stV.2.2.toList[sp.rInSlot]?.getD default).1 (UInt64.ofNat k))
      stV.1 q = none ∨ stV.1 q = some (tapeB[k]'(by omega)).1) →
    ∃ rest, firstAcceptedFromTape modLimbs ofCanonical false transcriptSqueezeMaxAttempts tapeB =
      some (sp.rIn, rest)) ∧
  (∀ idx (hidx : idx < shape.numRoundsY) (tapeB : List NovaROAns)
    (hLenB : transcriptSqueezeMaxAttempts ≤ tapeB.length),
    (∀ k (hk : k < transcriptSqueezeMaxAttempts),
      let q : NovaROSpec.Domain := Sum.inl (encodeExpandQueryBytes transcriptExpandDomainTag
        (stV.2.2.toList[sp.rYSlots.getD idx 0]?.getD default).1 (UInt64.ofNat k))
      stV.1 q = none ∨ stV.1 q = some (tapeB[k]'(by omega)).1) →
    ∃ rest, firstAcceptedFromTape modLimbs ofCanonical false transcriptSqueezeMaxAttempts tapeB =
      some (sp.rY.getD idx (ofCanonical default), rest)) ∧
  (∀ (tapeB : List NovaROAns) (hLenB : transcriptSqueezeMaxAttempts ≤ tapeB.length),
    (∀ k (hk : k < transcriptSqueezeMaxAttempts),
      let q : NovaROSpec.Domain := Sum.inl (encodeExpandQueryBytes transcriptExpandDomainTag
        (stV.2.2.toList[sp.betaSlot]?.getD default).1 (UInt64.ofNat k))
      stV.1 q = none ∨ stV.1 q = some (tapeB[k]'(by omega)).1) →
    ∃ rest, firstAcceptedFromTape modLimbs ofCanonical false transcriptSqueezeMaxAttempts tapeB =
      some (sp.beta, rest)) ∧
  (∀ idx (hidx : idx < shape.numRoundsK) (tapeB : List NovaROAns)
    (hLenB : transcriptSqueezeMaxAttempts ≤ tapeB.length),
    (∀ k (hk : k < transcriptSqueezeMaxAttempts),
      let q : NovaROSpec.Domain := Sum.inl (encodeExpandQueryBytes transcriptExpandDomainTag
        (stV.2.2.toList[sp.rUSlots.getD idx 0]?.getD default).1 (UInt64.ofNat k))
      stV.1 q = none ∨ stV.1 q = some (tapeB[k]'(by omega)).1) →
    ∃ rest, firstAcceptedFromTape modLimbs ofCanonical false transcriptSqueezeMaxAttempts tapeB =
      some (sp.rU.getD idx (ofCanonical default), rest)) ∧
  (∀ (tapeB : List NovaROAns) (hLenB : transcriptSqueezeMaxAttempts ≤ tapeB.length),
    (∀ k (hk : k < transcriptSqueezeMaxAttempts),
      let q : NovaROSpec.Domain := Sum.inl (encodeExpandQueryBytes transcriptExpandDomainTag
        (stV.2.2.toList[sp.alphaSlot]?.getD default).1 (UInt64.ofNat k))
      stV.1 q = none ∨ stV.1 q = some (tapeB[k]'(by omega)).1) →
    ∃ rest, firstAcceptedFromTape modLimbs ofCanonical false transcriptSqueezeMaxAttempts tapeB =
      some (sp.alpha, rest))

lemma romVerifySpartan_challenges_eq_of_tape_agree {Affine Jacobian Scalar CK Inst : Type} [PrimeField Scalar]
    (modLimbs : Limbs4) (ofCanonical : Limbs4 → Scalar) (zeroF oneF : Scalar)
    (ops : SpartanOps Affine Jacobian Scalar CK Inst) (trOps : ROTranscriptOps Scalar Affine)
    (hSqEq : trOps.squeeze = ROTranscript.squeezeWith modLimbs ofCanonical zeroF false)
    (hSqNzEq : trOps.squeezeNonZero = ROTranscript.squeezeWith modLimbs ofCanonical oneF true)
    (hSqArrEq : trOps.squeezeArray = ROTranscript.squeezeArrayWith modLimbs ofCanonical zeroF)
    (side : String) (deriveU? : Option Affine) (ckH : CK → Affine)
    (commitChecked : CK → Array Scalar → Except String Jacobian)
    (shape : R1CSShape Scalar) (ck : CK) (tr : ROTranscript) (U : Inst)
    (proof : RelaxedR1CSSNARK Affine Scalar) (tape : List NovaROAns)
    {st₀ stEnd stV : DetROState NovaROSpec.Domain NovaROAns NovaROSpec}
    {log₀ logEnd logV : Array NovaROSpec.Domain} {trEnd : ROTranscript} {sp : DecodedSpartan Scalar}
    (hInv0 : TapeInv projNovaROAns tape st₀)
    (hAllSome : ∀ q ∈ logV.toList, ∃ b, stV.2.1 q = some b)
    (hRun : ((simulateQ (detLogShaImpl projNovaROAns tape)
      (romVerifySpartan ops trOps side deriveU? ckH commitChecked shape ck tr U proof)).run log₀).run st₀ =
      ((Except.ok trEnd, logEnd), stEnd))
    (hExt : DetTraceExtends projNovaROAns tape stEnd stV logEnd logV)
    (hDec : decodeSpartanSlots modLimbs ofCanonical zeroF oneF shape
      (logV.toList.filterMap stV.2.1) stV.2.2.toList log₀.size = some sp) :
    sp.nextPos = logEnd.size ∧ SpartanChallengesAgree modLimbs ofCanonical shape stV sp := by
  unfold romVerifySpartan at hRun; dsimp only at hRun
  cases hChk : SpartanCore.checkVerifyInputs ops side shape ck U with
  | error _ => rw [hChk] at hRun; exact (detLogShaImpl_freePure_err _ _ _ _ _ _ _ hRun).elim
  | ok u0 =>
    cases u0; rw [hChk] at hRun; dsimp only at hRun
    split_ifs at hRun with hSz
    · exact (detLogShaImpl_freePure_err _ _ _ _ _ _ _ hRun).elim
    · have hOutSz : proof.outerProof.polys.size = shape.numRoundsX := by
        simp only [Bool.or_eq_true, bne_iff_ne, not_or, not_not] at hSz; exact hSz.1.1
      have hInSz : proof.innerProof.polys.size = shape.numRoundsY := by
        simp only [Bool.or_eq_true, bne_iff_ne, not_or, not_not] at hSz; exact hSz.1.2
      have hBatSz : proof.batchProof.polys.size = shape.numRoundsK := by
        simp only [Bool.or_eq_true, bne_iff_ne, not_or, not_not] at hSz; exact hSz.2
      rw [detLogShaImpl_bind] at hRun
      cases h1 : ((simulateQ (detLogShaImpl projNovaROAns tape)
          (trOps.squeezeArray _ "outer_tau" shape.numRoundsX)).run log₀).run st₀ with
      | mk p1 st1 =>
        rcases p1 with ⟨⟨tau, tr1⟩, log1⟩; rw [h1] at hRun; dsimp only at hRun
        rw [detLogShaImpl_bind] at hRun
        cases h2 : ((simulateQ (detLogShaImpl projNovaROAns tape)
            (romVerifySumcheckRounds trOps (fun p : UniPolyDeg3 Scalar => #[p.c0, p.c2, p.c3])
              UniPolyDeg3.eval "outer" proof.outerProof.polys 0 0
              (Array.emptyWithCapacity shape.numRoundsX) tr1)).run log1).run st1 with
        | mk p2 st2 =>
          rcases p2 with ⟨⟨rX, eOuter, tr2⟩, log2⟩; rw [h2] at hRun; dsimp only at hRun
          split_ifs at hRun
          · exact (detLogShaImpl_freePure_err _ _ _ _ _ _ _ hRun).elim
          · rw [detLogShaImpl_bind] at hRun
            cases h3 : ((simulateQ (detLogShaImpl projNovaROAns tape)
                (trOps.squeeze _ "inner_r")).run log2).run st2 with
            | mk p3 st3 =>
              rcases p3 with ⟨⟨rIn, tr3⟩, log3⟩; rw [h3] at hRun; dsimp only at hRun
              rw [detLogShaImpl_bind] at hRun
              cases h4 : ((simulateQ (detLogShaImpl projNovaROAns tape)
                  (romVerifySumcheckRounds trOps (fun p : UniPolyDeg2 Scalar => #[p.c0, p.c2])
                    UniPolyDeg2.eval "inner" proof.innerProof.polys 0
                    (proof.vA + rIn * proof.vB + rIn * rIn * proof.vC)
                    (Array.emptyWithCapacity shape.numRoundsY) tr3)).run log3).run st3 with
              | mk p4 st4 =>
                rcases p4 with ⟨⟨rY, eInner, tr4⟩, log4⟩; rw [h4] at hRun; dsimp only at hRun
                by_cases hry : 0 < rY.size
                · rw [dite_eq_left hry] at hRun
                  split_ifs at hRun
                  · exact (detLogShaImpl_freePure_err _ _ _ _ _ _ _ hRun).elim
                  · rw [detLogShaImpl_bind] at hRun
                    cases h5 : ((simulateQ (detLogShaImpl projNovaROAns tape)
                        (trOps.squeeze _ "batch_beta")).run log4).run st4 with
                    | mk p5 st5 =>
                      rcases p5 with ⟨⟨beta, tr5⟩, log5⟩; rw [h5] at hRun; dsimp only at hRun
                      rw [detLogShaImpl_bind] at hRun
                      cases h6 : ((simulateQ (detLogShaImpl projNovaROAns tape)
                          (romVerifySumcheckRounds trOps (fun p : UniPolyDeg2 Scalar => #[p.c0, p.c2])
                            UniPolyDeg2.eval "batch" proof.batchProof.polys 0
                            (proof.vW + beta * proof.vE)
                            (Array.emptyWithCapacity shape.numRoundsK) tr5)).run log5).run st5 with
                      | mk p6 st6 =>
                        rcases p6 with ⟨⟨rU, eBatch, tr6⟩, log6⟩; rw [h6] at hRun; dsimp only at hRun
                        split_ifs at hRun
                        · exact (detLogShaImpl_freePure_err _ _ _ _ _ _ _ hRun).elim
                        · rw [detLogShaImpl_bind] at hRun
                          cases h7 : ((simulateQ (detLogShaImpl projNovaROAns tape)
                              (trOps.squeeze _ "ipa_alpha")).run log6).run st6 with
                          | mk p7 st7 =>
                            rcases p7 with ⟨⟨alpha, tr7⟩, log7⟩; rw [h7] at hRun; dsimp only at hRun
                            unfold romVerifyIPA at hRun; dsimp only at hRun
                            cases deriveU? with
                            | none => exact (detLogShaImpl_freePure_err _ _ _ _ _ _ _ hRun).elim
                            | some uIpa =>
                              dsimp only at hRun
                              split_ifs at hRun with hIpaBad
                              · exact (detLogShaImpl_freePure_err _ _ _ _ _ _ _ hRun).elim
                              · have hLsz : proof.ipaProof.L.size = rU.size := by
                                  simp only [Bool.or_eq_true, bne_iff_ne, not_or, not_not] at hIpaBad
                                  exact hIpaBad.1.1.1.1.1.1.1.2
                                rw [detLogShaImpl_bind] at hRun
                                cases h8 : ((simulateQ (detLogShaImpl projNovaROAns tape)
                                    (trOps.squeezeNonZero _ "ipa_u_scale")).run log7).run st7 with
                                | mk p8 st8 =>
                                  rcases p8 with ⟨⟨w, tr8⟩, log8⟩; rw [h8] at hRun; dsimp only at hRun
                                  by_cases hwz : (w == 0) = true
                                  · rw [ite_eq_left hwz] at hRun
                                    exact (detLogShaImpl_freePure_err _ _ _ _ _ _ _ hRun).elim
                                  · rw [ite_eq_right hwz] at hRun
                                    rw [detLogShaImpl_bind] at hRun
                                    cases h9 : ((simulateQ (detLogShaImpl projNovaROAns tape)
                                        (romReplayIPARounds trOps side proof.ipaProof.L proof.ipaProof.R 0
                                          tr8 (Array.emptyWithCapacity rU.size))).run log8).run st8 with
                                    | mk p9 st9 =>
                                      rcases p9 with ⟨roundsRes, log9⟩; rw [h9] at hRun; dsimp only at hRun
                                      cases roundsRes with
                                      | error _ => exact (detLogShaImpl_freePure_err _ _ _ _ _ _ _ hRun).elim
                                      | ok p9ok =>
                                        rcases p9ok with ⟨us, tr9⟩; dsimp only at hRun
                                        rw [detLogShaImpl_bind] at hRun
                                        cases h10 : ((simulateQ (detLogShaImpl projNovaROAns tape)
                                            (trOps.squeeze _ "ipa_schnorr")).run log9).run st9 with
                                        | mk p10 st10 =>
                                          rcases p10 with ⟨⟨c, tr10⟩, log10⟩; rw [h10] at hRun; dsimp only at hRun
                                          cases hCom : commitChecked ck (foldGenScalars proof.ipaProof.z1 us (batchInvert us)) with
                                          | error _ => rw [hCom] at hRun; exact (detLogShaImpl_freePure_err _ _ _ _ _ _ _ hRun).elim
                                          | ok gAcc =>
                                            rw [hCom] at hRun; dsimp only at hRun
                                            split_ifs at hRun
                                            · exact (detLogShaImpl_freePure_err _ _ _ _ _ _ _ hRun).elim
                                            · simp only [simulateQ_pure, StateT.run_pure] at hRun
                                              rcases hRun with ⟨⟨rfl, rfl⟩, rfl⟩
                                              have hE1 := detTraceExtends_of_detLogShaImpl_eq tape hInv0 h1
                                              have hInv1 := hE1.2.1
                                              have hE2 := detTraceExtends_of_detLogShaImpl_eq tape hInv1 h2
                                              have hInv2 := hE2.2.1
                                              have hE3 := detTraceExtends_of_detLogShaImpl_eq tape hInv2 h3
                                              have hInv3 := hE3.2.1
                                              have hE4 := detTraceExtends_of_detLogShaImpl_eq tape hInv3 h4
                                              have hInv4 := hE4.2.1
                                              have hE5 := detTraceExtends_of_detLogShaImpl_eq tape hInv4 h5
                                              have hInv5 := hE5.2.1
                                              have hE6 := detTraceExtends_of_detLogShaImpl_eq tape hInv5 h6
                                              have hInv6 := hE6.2.1
                                              have hE7 := detTraceExtends_of_detLogShaImpl_eq tape hInv6 h7
                                              have hInv7 := hE7.2.1
                                              have hE8 := detTraceExtends_of_detLogShaImpl_eq tape hInv7 h8
                                              have hInv8 := hE8.2.1
                                              have hE9 := detTraceExtends_of_detLogShaImpl_eq tape hInv8 h9
                                              have hInv9 := hE9.2.1
                                              have hE10 := detTraceExtends_of_detLogShaImpl_eq tape hInv9 h10
                                              have hExt9V := detTraceExtends_trans hE10 hExt
                                              have hExt8V := detTraceExtends_trans hE9 hExt9V
                                              have hExt7V := detTraceExtends_trans hE8 hExt8V
                                              have hExt6V := detTraceExtends_trans hE7 hExt7V
                                              have hExt5V := detTraceExtends_trans hE6 hExt6V
                                              have hExt4V := detTraceExtends_trans hE5 hExt5V
                                              have hExt3V := detTraceExtends_trans hE4 hExt4V
                                              have hExt2V := detTraceExtends_trans hE3 hExt3V
                                              have hExt1V := detTraceExtends_trans hE2 hExt2V
                                              -- Unpack `decodeSpartanSlots`:
                                              dsimp only [decodeSpartanSlots] at hDec
                                              cases d1 : decodeSqueezeArray modLimbs ofCanonical zeroF (logV.toList.filterMap stV.2.1) stV.2.2.toList log₀.size shape.numRoundsX with
                                              | none => simp only [d1, Option.bind_eq_bind, Option.bind_none] at hDec; cases hDec
                                              | some q1 =>
                                                rcases q1 with ⟨tauSlot, tauDec, pos1⟩; simp only [d1, Option.bind_eq_bind, Option.bind_some] at hDec
                                                cases d2 : decodeSqueezeList modLimbs ofCanonical zeroF false (logV.toList.filterMap stV.2.1) stV.2.2.toList pos1 shape.numRoundsX with
                                                | none => simp only [d2, Option.bind_none] at hDec; cases hDec
                                                | some q2 =>
                                                  rcases q2 with ⟨rXSlots, rXDec, pos2⟩; simp only [d2, Option.bind_some] at hDec
                                                  cases d3 : decodeSqueeze modLimbs ofCanonical zeroF false (logV.toList.filterMap stV.2.1) stV.2.2.toList pos2 with
                                                  | none => simp only [d3, Option.bind_none] at hDec; cases hDec
                                                  | some q3 =>
                                                    rcases q3 with ⟨rInSlot, rInDec, pos3⟩; simp only [d3, Option.bind_some] at hDec
                                                    cases d4 : decodeSqueezeList modLimbs ofCanonical zeroF false (logV.toList.filterMap stV.2.1) stV.2.2.toList pos3 shape.numRoundsY with
                                                    | none => simp only [d4, Option.bind_none] at hDec; cases hDec
                                                    | some q4 =>
                                                      rcases q4 with ⟨rYSlots, rYDec, pos4⟩; simp only [d4, Option.bind_some] at hDec
                                                      cases d5 : decodeSqueeze modLimbs ofCanonical zeroF false (logV.toList.filterMap stV.2.1) stV.2.2.toList pos4 with
                                                      | none => simp only [d5, Option.bind_none] at hDec; cases hDec
                                                      | some q5 =>
                                                        rcases q5 with ⟨betaSlot, betaDec, pos5⟩; simp only [d5, Option.bind_some] at hDec
                                                        cases d6 : decodeSqueezeList modLimbs ofCanonical zeroF false (logV.toList.filterMap stV.2.1) stV.2.2.toList pos5 shape.numRoundsK with
                                                        | none => simp only [d6, Option.bind_none] at hDec; cases hDec
                                                        | some q6 =>
                                                          rcases q6 with ⟨rUSlots, rUDec, pos6⟩; simp only [d6, Option.bind_some] at hDec
                                                          cases d7 : decodeSqueeze modLimbs ofCanonical zeroF false (logV.toList.filterMap stV.2.1) stV.2.2.toList pos6 with
                                                          | none => simp only [d7, Option.bind_none] at hDec; cases hDec
                                                          | some q7 =>
                                                            rcases q7 with ⟨alphaSlot, alphaDec, pos7⟩; simp only [d7, Option.bind_some] at hDec
                                                            cases d8 : decodeSqueeze modLimbs ofCanonical oneF true (logV.toList.filterMap stV.2.1) stV.2.2.toList pos7 with
                                                            | none => simp only [d8, Option.bind_none] at hDec; cases hDec
                                                            | some q8 =>
                                                              rcases q8 with ⟨wSlot, wDec, pos8⟩; simp only [d8, Option.bind_some] at hDec
                                                              cases d9 : decodeSqueezeList modLimbs ofCanonical oneF true (logV.toList.filterMap stV.2.1) stV.2.2.toList pos8 shape.numRoundsK with
                                                              | none => simp only [d9, Option.bind_none] at hDec; cases hDec
                                                              | some q9 =>
                                                                rcases q9 with ⟨uSlots, uDec, pos9⟩; simp only [d9, Option.bind_some] at hDec
                                                                cases d10 : decodeSqueeze modLimbs ofCanonical zeroF false (logV.toList.filterMap stV.2.1) stV.2.2.toList pos9 with
                                                                | none => simp only [d10, Option.bind_none] at hDec; cases hDec
                                                                | some q10 =>
                                                                  rcases q10 with ⟨cSlot, cDec, pos10⟩
                                                                  simp only [d10, Option.bind_some, Option.some.injEq] at hDec
                                                                  subst hDec
                                                                  rw [hSqArrEq] at h1
                                                                  obtain ⟨_, hP1, _, hFATau⟩ := decodeSqueezeArray_eq_sampleSeqArray
                                                                    modLimbs ofCanonical zeroF shape.numRoundsX tape _ "outer_tau" log₀ hInv0 hAllSome h1 hExt1V d1
                                                                  subst hP1
                                                                  obtain ⟨hP2, _, _, hrXSz, hFARX⟩ := decodeSqueezeList_sumcheck_eq_firstAccepted
                                                                    modLimbs ofCanonical zeroF trOps hSqEq
                                                                    (fun p : UniPolyDeg3 Scalar => #[p.c0, p.c2, p.c3]) UniPolyDeg3.eval "outer"
                                                                    tape hAllSome proof.outerProof.polys shape.numRoundsX 0 (by omega) 0
                                                                    (Array.emptyWithCapacity shape.numRoundsX) tr1 log1 st1 hInv1 h2 hExt2V d2
                                                                  subst hP2
                                                                  rw [hSqEq] at h3
                                                                  obtain ⟨_, hP3, _, hFARIn⟩ := decodeSqueeze_eq_firstAccepted
                                                                    modLimbs ofCanonical zeroF false tape _ "inner_r" log2 hInv2 hAllSome h3 hExt3V d3
                                                                  subst hP3
                                                                  obtain ⟨hP4, _, _, hrYSz, hFARY⟩ := decodeSqueezeList_sumcheck_eq_firstAccepted
                                                                    modLimbs ofCanonical zeroF trOps hSqEq
                                                                    (fun p : UniPolyDeg2 Scalar => #[p.c0, p.c2]) UniPolyDeg2.eval "inner"
                                                                    tape hAllSome proof.innerProof.polys shape.numRoundsY 0 (by omega)
                                                                    (proof.vA + rIn * proof.vB + rIn * rIn * proof.vC)
                                                                    (Array.emptyWithCapacity shape.numRoundsY) tr3 log3 st3 hInv3 h4 hExt4V d4
                                                                  subst hP4
                                                                  rw [hSqEq] at h5
                                                                  obtain ⟨_, hP5, _, hFABeta⟩ := decodeSqueeze_eq_firstAccepted
                                                                    modLimbs ofCanonical zeroF false tape _ "batch_beta" log4 hInv4 hAllSome h5 hExt5V d5
                                                                  subst hP5
                                                                  obtain ⟨hP6, hrUEq, _, hrUSz, hFARU⟩ := decodeSqueezeList_sumcheck_eq_firstAccepted
                                                                    modLimbs ofCanonical zeroF trOps hSqEq
                                                                    (fun p : UniPolyDeg2 Scalar => #[p.c0, p.c2]) UniPolyDeg2.eval "batch"
                                                                    tape hAllSome proof.batchProof.polys shape.numRoundsK 0 (by omega)
                                                                    (proof.vW + beta * proof.vE)
                                                                    (Array.emptyWithCapacity shape.numRoundsK) tr5 log5 st5 hInv5 h6 hExt6V d6
                                                                  subst hP6
                                                                  rw [hSqEq] at h7
                                                                  obtain ⟨_, hP7, _, hFAAlpha⟩ := decodeSqueeze_eq_firstAccepted
                                                                    modLimbs ofCanonical zeroF false tape _ "ipa_alpha" log6 hInv6 hAllSome h7 hExt7V d7
                                                                  subst hP7
                                                                  rw [hSqNzEq] at h8
                                                                  obtain ⟨_, hP8, _, _⟩ := decodeSqueeze_eq_firstAccepted
                                                                    modLimbs ofCanonical oneF true tape _ "ipa_u_scale" log7 hInv7 hAllSome h8 hExt8V d8
                                                                  subst hP8
                                                                  have hrUSizeK : rU.size = shape.numRoundsK := by
                                                                    rw [hrUEq]; simp [hrUSz]
                                                                  have hP9 := decodeSqueezeList_ipa_pos_eq modLimbs ofCanonical oneF trOps hSqNzEq
                                                                    side tape hAllSome proof.ipaProof.L proof.ipaProof.R shape.numRoundsK 0
                                                                    (by omega) tr8 (Array.emptyWithCapacity rU.size) log8 st8 hInv8 h9 hExt9V d9
                                                                  subst hP9
                                                                  rw [hSqEq] at h10
                                                                  obtain ⟨_, hP10, _, _⟩ := decodeSqueeze_eq_firstAccepted
                                                                    modLimbs ofCanonical zeroF false tape _ "ipa_schnorr" log9 hInv9 hAllSome h10 hExt d10
                                                                  exact ⟨hP10, hFATau, hFARX, hFARIn, hFARY, hFABeta, hFARU, hFAAlpha⟩
                · rw [dite_eq_right hry] at hRun
                  exact (detLogShaImpl_freePure_err _ _ _ _ _ _ _ hRun).elim

lemma pureBoundaryTrace_spartan_challenges_agree {arity : Nat} {UserH : Type}
    {pp : PublicParams arity UserH}
    {detProver : OracleComp NovaROSpec (Nat × Vector VestaFp arity × CompressedSNARK arity)}
    {tape : List NovaROAns} {numSteps : Nat} {z0 : Vector VestaFp arity}
    {p : CompressedSNARK arity}
    {stP stV : DetROState NovaROSpec.Domain NovaROAns NovaROSpec}
    {logV : Array NovaROSpec.Domain} {d : DecodedBoundary} {ds : DecodedBoundarySamples}
    (htr : PureBoundaryTrace pp detProver tape numSteps z0 p stP stV logV d ds)
    (hDec : decodeBoundary pp.shapePrimary pp.shapeSecondary
      (logV.toList.filterMap stV.2.1) stV.2.2.toList = some d) :
    SpartanChallengesAgree Pasta.qLimbs vestaOfCanonicalLimbs4 pp.shapePrimary stV d.sp1 ∧
    SpartanChallengesAgree Pasta.pLimbs pallasOfCanonicalLimbs4 pp.shapeSecondary stV d.sp2 := by
  obtain ⟨pos2, pos4, dRN1, dSp1, dRN2, dSp2⟩ := decodeBoundary_unpack hDec
  have hV := htr.verifier_run
  unfold romVerifyCompressedSNARKFull at hV
  rw [htr.hdr_ok] at hV; dsimp only at hV
  have hBad2 : (!p.nifsU2.commT.isOnCurve || p.rU2.x.size != 2 || p.l_u2.x.size != 2) = false := by
    simp [htr.nifsCommT_onCurve, htr.rU2_x_sz, htr.l_u2_x_sz]
  rw [hBad2] at hV; simp only [Bool.false_eq_true, ↓reduceIte] at hV
  rw [detLogImpl_bind] at hV
  cases hN : ((simulateQ (detLogImpl projNovaROAns tape) _).run #[]).run stP with
  | mk pN stN =>
    rcases pN with ⟨rFull2, logN⟩; rw [hN] at hV; dsimp only at hV
    rw [detLogImpl_liftM_sha, detLogShaImpl_bind] at hV
    cases hR1 : ((simulateQ (detLogShaImpl projNovaROAns tape) _).run logN).run stN with
    | mk pR1 stR1 =>
      rcases pR1 with ⟨rn1, logR1⟩; rw [hR1] at hV; dsimp only at hV
      cases rn1 with
      | error _ => simp only [simulateQ_pure, StateT.run_pure] at hV; change ((false, _), _) = ((true, _), _) at hV; cases hV
      | ok q1 =>
        rcases q1 with ⟨u1Star, trP1⟩; dsimp only at hV
        rw [detLogShaImpl_bind] at hV
        cases hS1 : ((simulateQ (detLogShaImpl projNovaROAns tape)
          (romVerifySpartan Pallas.RelaxedR1CSSNARK.ops vestaROTranscriptOps "Pallas"
            Pallas.IPA.deriveU? (·.h) BellaNova.Pallas.commitChecked
            pp.shapePrimary pp.ckPrimary trP1 u1Star p.snarkPrimary)).run logR1).run stR1 with
        | mk pS1 stS1 =>
          rcases pS1 with ⟨sp1Res, logS1⟩; rw [hS1] at hV; dsimp only at hV
          cases sp1Res with
          | error _ => simp only [simulateQ_pure, StateT.run_pure] at hV; change ((false, _), _) = ((true, _), _) at hV; cases hV
          | ok trP2 =>
            dsimp only at hV
            rw [detLogShaImpl_bind] at hV
            cases hR2 : ((simulateQ (detLogShaImpl projNovaROAns tape) _).run logS1).run stS1 with
            | mk pR2 stR2 =>
              rcases pR2 with ⟨rn2, logR2⟩; rw [hR2] at hV; dsimp only at hV
              cases rn2 with
              | error _ => simp only [simulateQ_pure, StateT.run_pure] at hV; change ((false, _), _) = ((true, _), _) at hV; cases hV
              | ok q2 =>
                rcases q2 with ⟨u2Star, trS1⟩; dsimp only at hV
                rw [detLogShaImpl_bind] at hV
                cases hS2 : ((simulateQ (detLogShaImpl projNovaROAns tape)
                  (romVerifySpartan Vesta.RelaxedR1CSSNARK.ops pallasROTranscriptOps "Vesta"
                    Vesta.IPA.deriveU? (·.h) BellaNova.Vesta.commitChecked
                    pp.shapeSecondary pp.ckSecondary trS1 u2Star p.snarkSecondary)).run logR2).run stR2 with
                | mk pS2 stS2 =>
                  rcases pS2 with ⟨sp2Res, logS2⟩; rw [hS2] at hV; dsimp only at hV
                  cases sp2Res with
                  | error _ => simp only [Except.isOk, Except.toBool, simulateQ_pure, StateT.run_pure] at hV; change ((false, _), _) = ((true, _), _) at hV; cases hV
                  | ok trS2 =>
                    simp only [simulateQ_pure, StateT.run_pure] at hV
                    rcases hV with ⟨⟨_, rfl⟩, rfl⟩
                    have hEN := (detTraceExtends_of_detLogImpl_eq tape htr.tapeInvP hN)
                    have hInvN := hEN.2.1
                    have hER1 := detTraceExtends_of_detLogShaImpl_eq tape hInvN hR1
                    have hInvR1 := hER1.2.1
                    have hES1 := detTraceExtends_of_detLogShaImpl_eq tape hInvR1 hS1
                    have hInvS1 := hES1.2.1
                    have hER2 := detTraceExtends_of_detLogShaImpl_eq tape hInvS1 hR2
                    have hInvR2 := hER2.2.1
                    have hES2 := detTraceExtends_of_detLogShaImpl_eq tape hInvR2 hS2
                    have hExtR2V := hES2
                    have hExtS1V := detTraceExtends_trans hER2 hExtR2V
                    have hExtR1V := detTraceExtends_trans hES1 hExtS1V
                    -- Determine `logN.size = 1`, `logR1.size = pos2`, `logS1.size = d.sp1.nextPos`, `logR2.size = pos4`:
                    have hLogN1 : logN.size = 1 := by
                      set qNifs : NovaROSpec.Domain :=
                        Sum.inr (Sum.inr (Vesta.toCycleNIFSInput pp.digest.primary p.rU2 p.l_u2 p.nifsU2.commT))
                      have hLiftQ : (liftM (liftM (@OracleSpec.query _ VestaNIFSROSpec
                            (Vesta.toCycleNIFSInput pp.digest.primary p.rU2 p.l_u2 p.nifsU2.commT)) :
                            OracleComp (PallasNIFSROSpec + VestaNIFSROSpec) VestaFp) :
                            OracleComp NovaROSpec VestaFp) = liftM (OracleSpec.query qNifs) := by
                        simp [liftM, monadLift, MonadLiftT.monadLift, MonadLift.monadLift,
                          OracleComp.liftComp, OracleSpec.query, simulateQ]; rfl
                      rw [hLiftQ, detLogImpl_query] at hN
                      cases hSt : StateT.run (detStepROTape projNovaROAns tape qNifs) stP with
                      | mk v1 st1 =>
                        rw [hSt] at hN
                        have hEq := (Prod.mk.inj (Prod.mk.inj hN).1).2
                        rw [← hEq]; rfl
                    have hPos2 : pos2 = logR1.size := by
                      unfold romVerifyRelaxedNIFS at hR1; dsimp only at hR1
                      split_ifs at hR1
                      · exact (detLogShaImpl_freePure_err _ _ _ _ _ _ _ hR1).elim
                      · rw [detLogShaImpl_bind] at hR1
                        cases hSq : ((simulateQ (detLogShaImpl projNovaROAns tape)
                            (vestaROTranscriptOps.squeezeNonZero _ "rnifs_rho")).run logN).run stN with
                        | mk pSq stSq =>
                          rcases pSq with ⟨⟨rho1, trRN1⟩, logSq⟩; rw [hSq] at hR1; dsimp only at hR1
                          by_cases hrz : (rho1 == 0) = true
                          · rw [ite_eq_left hrz] at hR1; exact (detLogShaImpl_freePure_err _ _ _ _ _ _ _ hR1).elim
                          · simp only [hrz] at hR1
                            rcases hR1 with ⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl⟩
                            rw [← hLogN1] at dRN1
                            exact (decodeSqueeze_eq_firstAccepted Pasta.qLimbs vestaOfCanonicalLimbs4 VestaFp.one true
                              tape _ "rnifs_rho" logN hInvN htr.allSome hSq hExtR1V dRN1).2.1
                    rw [hPos2] at dSp1
                    have hS1Spec := romVerifySpartan_challenges_eq_of_tape_agree Pasta.qLimbs vestaOfCanonicalLimbs4
                      VestaFp.zero VestaFp.one Pallas.RelaxedR1CSSNARK.ops vestaROTranscriptOps rfl rfl rfl
                      "Pallas" Pallas.IPA.deriveU? (·.h) BellaNova.Pallas.commitChecked
                      pp.shapePrimary pp.ckPrimary trP1 u1Star p.snarkPrimary tape hInvR1 htr.allSome hS1 hExtS1V dSp1
                    have hSp1Pos : d.sp1.nextPos = logS1.size := hS1Spec.1
                    have hPos4 : pos4 = logR2.size := by
                      unfold romVerifyRelaxedNIFS at hR2; dsimp only at hR2
                      split_ifs at hR2
                      · exact (detLogShaImpl_freePure_err _ _ _ _ _ _ _ hR2).elim
                      · rw [detLogShaImpl_bind] at hR2
                        cases hSq : ((simulateQ (detLogShaImpl projNovaROAns tape)
                            (pallasROTranscriptOps.squeezeNonZero _ "rnifs_rho")).run logS1).run stS1 with
                        | mk pSq stSq =>
                          rcases pSq with ⟨⟨rho2, trRN2⟩, logSq⟩; rw [hSq] at hR2; dsimp only at hR2
                          by_cases hrz : (rho2 == 0) = true
                          · rw [ite_eq_left hrz] at hR2; exact (detLogShaImpl_freePure_err _ _ _ _ _ _ _ hR2).elim
                          · simp only [hrz] at hR2
                            rcases hR2 with ⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl⟩
                            rw [hSp1Pos] at dRN2
                            exact (decodeSqueeze_eq_firstAccepted Pasta.pLimbs pallasOfCanonicalLimbs4 PallasFp.one true
                              tape _ "rnifs_rho" logS1 hInvS1 htr.allSome hSq hExtR2V dRN2).2.1
                    rw [hPos4] at dSp2
                    have hS2Spec := romVerifySpartan_challenges_eq_of_tape_agree Pasta.pLimbs pallasOfCanonicalLimbs4
                      PallasFp.zero PallasFp.one Vesta.RelaxedR1CSSNARK.ops pallasROTranscriptOps rfl rfl rfl
                      "Vesta" Vesta.IPA.deriveU? (·.h) BellaNova.Vesta.commitChecked
                      pp.shapeSecondary pp.ckSecondary trS1 u2Star p.snarkSecondary tape hInvR2 htr.allSome hS2
                      (detTraceExtends_refl projNovaROAns tape htr.tapeInvV logV) dSp2
                    exact ⟨hS1Spec.2, hS2Spec.2⟩

/-! ### Section B.2: Per-Slot Digest Collision, Prefill Root/MLE Bounds, and Backward Prefix Chains -/

/-- Digest collision at the single slot `j`: some strictly earlier slot `i < j` has the same SHA-256 digest. -/
def BadDigestAtSlot (j : Nat) (pref : List NovaROAns) : Prop :=
  ∃ i < j, (pref[i]?.getD default).1 = (pref[j]?.getD default).1

/-- Digest collision strictly within the prover's first `Q` oracle slots. -/
def BadDigestPrefix (Q : Nat) (ω : List NovaROAns) : Prop :=
  ∃ i j, i < j ∧ j < Q ∧ (ω[i]?.getD default).1 = (ω[j]?.getD default).1

lemma badDigestAtSlot_take_iff (j : Nat) (ω : List NovaROAns) :
    BadDigestAtSlot j (ω.take (j + 1)) ↔ BadDigestAtSlot j ω := by
  constructor <;> rintro ⟨i, hi, heq⟩ <;> refine ⟨i, hi, ?_⟩
  · simpa [List.getElem?_take_of_lt (by omega : i < j + 1),
      List.getElem?_take_of_lt (Nat.lt_succ_self j)] using heq
  · simpa [List.getElem?_take_of_lt (by omega : i < j + 1),
      List.getElem?_take_of_lt (Nat.lt_succ_self j)] using heq

lemma badDigestAtSlot_imp_badDigestPrefix {j Q : Nat} {ω : List NovaROAns}
    (hjQ : j < Q) (hBad : BadDigestAtSlot j ω) : BadDigestPrefix Q ω := by
  rcases hBad with ⟨i, hij, heq⟩
  exact ⟨i, j, hij, hjQ, heq⟩

lemma prEvent_badDigestAtSlot_fixed_prefix (j : Nat)
    (pref₀ : List NovaROAns) (hLen : pref₀.length = j) :
    Pr{let a ← ($ᵗ NovaROAns : ProbComp NovaROAns)}[BadDigestAtSlot j (pref₀ ++ [a])] ≤
      (j : ℝ≥0∞) / (2 ^ 256 : ℝ≥0∞) := by
  have hImp : ∀ a : NovaROAns, BadDigestAtSlot j (pref₀ ++ [a]) →
      ∃ i : Fin j, a.1 = (pref₀[i.val]?.getD default).1 := by
    intro a ⟨i, hi, heq⟩
    have h1 : (pref₀ ++ [a])[i]? = pref₀[i]? := by
      rw [List.getElem?_append_left (by omega)]
    have h2 : (pref₀ ++ [a])[j]? = some a := by
      rw [List.getElem?_append_right (by omega)]
      simp [hLen]
    rw [h1, h2] at heq
    exact ⟨⟨i, hi⟩, heq.symm⟩
  calc Pr{let a ← ($ᵗ NovaROAns : ProbComp NovaROAns)}[BadDigestAtSlot j (pref₀ ++ [a])]
      ≤ Pr{let a ← ($ᵗ NovaROAns : ProbComp NovaROAns)}[
          ∃ i : Fin j, a.1 = (pref₀[i.val]?.getD default).1] :=
        prEvent_mono_imp_aux _ _ _ hImp
    _ ≤ ∑ i : Fin j, Pr{let a ← ($ᵗ NovaROAns : ProbComp NovaROAns)}[
          a.1 = (pref₀[i.val]?.getD default).1] :=
        prEvent_exists_fin_le_aux _ _
    _ = ∑ _i : Fin j, (1 : ℝ≥0∞) / (2 ^ 256 : ℝ≥0∞) := by
        refine Finset.sum_congr rfl fun i _ => ?_
        exact prEvent_uniform_novaROAns_fst_eq _
    _ = (j : ℝ≥0∞) / (2 ^ 256 : ℝ≥0∞) := by
        simp [Finset.sum_const, nsmul_eq_mul, div_eq_mul_inv]

lemma prEvent_badDigestPrefix_le (Q N_max : Nat) (hQN : Q ≤ N_max) :
    Pr{let ω ← sampleTape NovaROAns N_max}[BadDigestPrefix Q ω] ≤
      ((Q * (Q - 1) : Nat) : ℝ≥0∞) / (2 * (2 ^ 256 : ℝ≥0∞)) := by
  have hTake := sampleTape_take_eq NovaROAns hQN
  have hEq : Pr{let ω ← sampleTape NovaROAns N_max}[BadDigestPrefix Q ω] =
      Pr{let pref ← sampleTape NovaROAns Q}[badDigestCollision Q pref] := by
    rw [← prEvent_congr hTake, prEvent_map_eq]
    refine prEvent_congr_pred_aux _ fun ω => ?_
    constructor
    · rintro ⟨i, j, hij, hjQ, heq⟩
      exact ⟨⟨j, hjQ⟩, ⟨i, hij⟩, by
        simpa [List.getElem?_take_of_lt (by omega : i < Q), List.getElem?_take_of_lt hjQ] using heq⟩
    · rintro ⟨j, i, heq⟩
      exact ⟨i.val, j.val, i.isLt, j.isLt, by
        simpa [List.getElem?_take_of_lt (by omega : i.val < Q), List.getElem?_take_of_lt j.isLt] using heq⟩
  rw [hEq]
  exact prEvent_badDigestCollision_le Q

lemma prEvent_badDigestAtSlot_afterProver_le {arity : Nat} {UserH : Type}
    (pp : PublicParams arity UserH)
    (detProver : OracleComp NovaROSpec (Nat × Vector VestaFp arity × CompressedSNARK arity))
    {Q N_max : Nat}
    (hQ : OracleComp.IsQueryBoundP detProver (fun _ => True) Q)
    (slotOf : BoundaryRunView arity → Nat)
    (hUniq : SlotUniqueBeforeVal pp detProver slotOf) :
    Pr{let ω ← sampleTape NovaROAns N_max}[
      ∃ v, runView pp detProver ω = some v ∧ Q ≤ slotOf v ∧ slotOf v < N_max ∧
        BadDigestAtSlot (slotOf v) ω] ≤
      (N_max : ℝ≥0∞) / (2 ^ 256 : ℝ≥0∞) := by
  classical
  let : MeasurableSpace (List NovaROAns) := ⊤
  let H : Fin N_max → List NovaROAns → Prop := fun j pref₀ =>
    Q ≤ j.val ∧ ∃ a tail v, runView pp detProver (pref₀ ++ [a] ++ tail) = some v ∧ slotOf v = j.val
  have hPrSplit :
      Pr{let ω ← sampleTape NovaROAns N_max}[
        ∃ v, runView pp detProver ω = some v ∧ Q ≤ slotOf v ∧ slotOf v < N_max ∧
          BadDigestAtSlot (slotOf v) ω] ≤
      ∑ j : Fin N_max, Pr{let ω ← sampleTape NovaROAns N_max}[
        H j (ω.take j.val) ∧ BadDigestAtSlot j.val (ω.take (j.val + 1))] := by
    refine le_trans ?_ (prEvent_exists_fin_le_aux (sampleTape NovaROAns N_max)
      (fun j ω => H j (ω.take j.val) ∧ BadDigestAtSlot j.val (ω.take (j.val + 1))))
    rw [prEvent_eq_lintegral_ite_aux, prEvent_eq_lintegral_ite_aux]
    refine MeasureTheory.lintegral_mono_ae
      (evalDist.ae_of_forall_mem_support _ _ MeasurableSet.of_discrete fun ω hω => ?_)
    have hLen : ω.length = N_max := sampleTape_length NovaROAns N_max hω
    split_ifs with h1 h2
    · exact le_rfl
    · exfalso; apply h2
      rcases h1 with ⟨v, hRun, hGeQ, hLtN, hBad⟩
      refine ⟨⟨slotOf v, hLtN⟩, ⟨hGeQ, ω[slotOf v]'(by omega), ω.drop (slotOf v + 1), v, ?_, rfl⟩,
        (badDigestAtSlot_take_iff (slotOf v) ω).mpr hBad⟩
      have hEq : ω.take (slotOf v) ++ [ω[slotOf v]'(by omega)] ++ ω.drop (slotOf v + 1) = ω := by
        rw [← List.take_succ_eq_append_getElem (by omega), List.take_append_drop]
      rwa [hEq]
    · exact bot_le
    · exact le_rfl
  have hEach : ∀ j : Fin N_max,
      Pr{let ω ← sampleTape NovaROAns N_max}[
        H j (ω.take j.val) ∧ BadDigestAtSlot j.val (ω.take (j.val + 1))] ≤
      Pr{let ω ← sampleTape NovaROAns N_max}[H j (ω.take j.val)] *
        ((N_max : ℝ≥0∞) / (2 ^ 256 : ℝ≥0∞)) := by
    intro j
    have hTake := sampleTape_take_eq NovaROAns (k := j.val + 1) (n := N_max) (Nat.succ_le_of_lt j.isLt)
    have hLHS : Pr{let ω ← sampleTape NovaROAns N_max}[
          H j (ω.take j.val) ∧ BadDigestAtSlot j.val (ω.take (j.val + 1))] =
        Pr{let pref ← sampleTape NovaROAns (j.val + 1)}[H j (pref.take j.val) ∧ BadDigestAtSlot j.val pref] := by
      rw [← prEvent_congr hTake, prEvent_map_eq]
      refine prEvent_congr_pred_aux _ fun ω => ?_
      rw [List.take_take, Nat.min_eq_left (Nat.le_succ j.val)]
    have hRHS : Pr{let ω ← sampleTape NovaROAns N_max}[H j (ω.take j.val)] =
        Pr{let pref₀ ← sampleTape NovaROAns j.val}[H j pref₀] := by
      have hT0 := sampleTape_take_eq NovaROAns (k := j.val) (n := N_max) (le_of_lt j.isLt)
      rw [← prEvent_congr hT0, prEvent_map_eq]
    rw [hLHS, hRHS]
    rw [prEvent_congr (sampleTape_add_one_right NovaROAns j.val), prEvent_bind_eq_lintegral_of_discrete]
    calc (∫⁻ pref₀ : List NovaROAns,
            Pr{let x ← (do let a ← ($ᵗ NovaROAns : ProbComp NovaROAns); pure (pref₀ ++ [a]))}[
              H j (x.take j.val) ∧ BadDigestAtSlot j.val x]
            ∂𝒟[sampleTape NovaROAns j.val])
        ≤ ∫⁻ pref₀ : List NovaROAns,
            (if H j pref₀ then ((N_max : ℝ≥0∞) / (2 ^ 256 : ℝ≥0∞)) else 0)
            ∂𝒟[sampleTape NovaROAns j.val] := by
          refine MeasureTheory.lintegral_mono_ae
            (evalDist.ae_of_forall_mem_support _ _ MeasurableSet.of_discrete fun pref₀ hP0 => ?_)
          have hLen0 : pref₀.length = j.val := sampleTape_length NovaROAns j.val hP0
          rw [← map_eq_pure_bind, prEvent_map_eq]
          have hPred : ∀ a, (H j ((pref₀ ++ [a]).take j.val) ∧ BadDigestAtSlot j.val (pref₀ ++ [a])) ↔
              (H j pref₀ ∧ BadDigestAtSlot j.val (pref₀ ++ [a])) := fun a => by rw [List.take_left' hLen0]
          rw [prEvent_congr_pred_aux _ hPred]
          split_ifs with hH
          · refine le_trans (prEvent_mono_imp_aux _ _ _ fun a ha => ha.2) ?_
            refine le_trans (prEvent_badDigestAtSlot_fixed_prefix j.val pref₀ hLen0) ?_
            gcongr; exact_mod_cast le_of_lt j.isLt
          · have h0 : Pr{let a ← ($ᵗ NovaROAns : ProbComp NovaROAns)}[
                H j pref₀ ∧ BadDigestAtSlot j.val (pref₀ ++ [a])] = 0 := by
              let : MeasurableSpace NovaROAns := ⊤
              rw [prEvent_eq_evalDist_of_discrete]; simp [hH]
            rw [h0]
      _ = Pr{let pref₀ ← sampleTape NovaROAns j.val}[H j pref₀] * ((N_max : ℝ≥0∞) / (2 ^ 256 : ℝ≥0∞)) := by
          have hind : (fun pref₀ : List NovaROAns => if H j pref₀ then ((N_max : ℝ≥0∞) / (2 ^ 256 : ℝ≥0∞)) else 0) =
              Set.indicator {pref₀ : List NovaROAns | H j pref₀} (fun _ => ((N_max : ℝ≥0∞) / (2 ^ 256 : ℝ≥0∞))) := by
            ext x; simp [Set.indicator]
          rw [hind, MeasureTheory.lintegral_indicator_const MeasurableSet.of_discrete,
            ← prEvent_eq_evalDist_of_discrete, mul_comm]
  have hDisjSum :
      (∑ j : Fin N_max, Pr{let ω ← sampleTape NovaROAns N_max}[H j (ω.take j.val)]) ≤ 1 := by
    have hLin : ∀ (s : Finset (Fin N_max)),
        (∑ j ∈ s, Pr{let ω ← sampleTape NovaROAns N_max}[H j (ω.take j.val)]) =
        ∫⁻ ω : List NovaROAns, (∑ j ∈ s, if H j (ω.take j.val) then (1 : ℝ≥0∞) else 0)
          ∂𝒟[sampleTape NovaROAns N_max] := by
      intro s
      induction s using Finset.induction_on with
      | empty => simp
      | @insert a s ha ih =>
          simp only [Finset.sum_insert ha, ih]
          rw [prEvent_eq_lintegral_ite_aux, ← MeasureTheory.lintegral_add_left Measurable.of_discrete]
          refine MeasureTheory.lintegral_congr fun ω => ?_
          by_cases hax : H a (ω.take a.val) <;> simp [hax]
    rw [hLin]
    calc (∫⁻ ω : List NovaROAns, (∑ j : Fin N_max, if H j (ω.take j.val) then (1 : ℝ≥0∞) else 0)
            ∂𝒟[sampleTape NovaROAns N_max])
        ≤ ∫⁻ _ : List NovaROAns, (1 : ℝ≥0∞) ∂𝒟[sampleTape NovaROAns N_max] := by
          refine MeasureTheory.lintegral_mono_ae
            (evalDist.ae_of_forall_mem_support _ _ MeasurableSet.of_discrete fun ω hω => ?_)
          have hLen : ω.length = N_max := sampleTape_length NovaROAns N_max hω
          have hQLe : (runDetState projNovaROAns ω detProver (∅, fun _ => none, #[])).2.2.2.size ≤ Q := by
            simpa using runDetState_size_le_of_isQueryBoundP projNovaROAns ω detProver Q hQ (∅, fun _ => none, #[])
          set S := Finset.univ.filter (fun j : Fin N_max => H j (ω.take j.val))
          have hEqS : (∑ j : Fin N_max, if H j (ω.take j.val) then (1 : ℝ≥0∞) else 0) = (S.card : ℝ≥0∞) := by
            rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul, mul_one]
          rw [hEqS]
          have hCard : S.card ≤ 1 := by
            refine Finset.card_le_one.mpr fun j1 hj1 j2 hj2 => ?_
            by_contra hNe
            rcases (Finset.mem_filter.mp hj1).2 with ⟨hGe1, a1, t1, v1, hr1, hs1⟩
            rcases (Finset.mem_filter.mp hj2).2 with ⟨hGe2, a2, t2, v2, hr2, hs2⟩
            rcases Nat.lt_or_gt_of_ne (Fin.val_ne_of_ne hNe) with hlt | hgt
            · exact hUniq ω j1.val j2.val a1 a2 t1 t2 v1 v2 (le_trans hQLe hGe1) hlt (hLen ▸ j2.isLt) hr1 hs1 hr2 hs2
            · exact hUniq ω j2.val j1.val a2 a1 t2 t1 v2 v1 (le_trans hQLe hGe2) hgt (hLen ▸ j1.isLt) hr2 hs2 hr1 hs1
          exact_mod_cast hCard
      _ = 1 := by rw [MeasureTheory.lintegral_const, evalDist_apply_univ_eq_one, mul_one]
  calc Pr{let ω ← sampleTape NovaROAns N_max}[
          ∃ v, runView pp detProver ω = some v ∧ Q ≤ slotOf v ∧ slotOf v < N_max ∧ BadDigestAtSlot (slotOf v) ω]
      ≤ ∑ j : Fin N_max, Pr{let ω ← sampleTape NovaROAns N_max}[
          H j (ω.take j.val) ∧ BadDigestAtSlot j.val (ω.take (j.val + 1))] := hPrSplit
    _ ≤ ∑ j : Fin N_max, Pr{let ω ← sampleTape NovaROAns N_max}[H j (ω.take j.val)] *
          ((N_max : ℝ≥0∞) / (2 ^ 256 : ℝ≥0∞)) := Finset.sum_le_sum fun j _ => hEach j
    _ = (∑ j : Fin N_max, Pr{let ω ← sampleTape NovaROAns N_max}[H j (ω.take j.val)]) *
          ((N_max : ℝ≥0∞) / (2 ^ 256 : ℝ≥0∞)) := (Finset.sum_mul ..).symm
    _ ≤ 1 * ((N_max : ℝ≥0∞) / (2 ^ 256 : ℝ≥0∞)) := by gcongr
    _ = (N_max : ℝ≥0∞) / (2 ^ 256 : ℝ≥0∞) := one_mul _

/-- Pure decoder from the final `runDetState` state of `detCompressedSNARKROMGame` to `Option (BoundaryRunView arity)`. -/
noncomputable def decodeViewOfState {arity : Nat} {UserH : Type} (pp : PublicParams arity UserH)
    (res : Option ((Nat × Vector VestaFp arity × CompressedSNARK arity) × BoundaryProj arity × List NovaROSpec.Domain) ×
      DetROState NovaROSpec.Domain NovaROAns NovaROSpec) : Option (BoundaryRunView arity) :=
  decodeView pp.shapePrimary pp.shapeSecondary
    (res.1.map fun (_, proj, forkQs) => (proj, forkQs.filterMap res.2.2.1))
    res.2.2.2.toList

lemma runView_eq_decodeViewOfState {arity : Nat} {UserH : Type}
    (pp : PublicParams arity UserH)
    (detProver : OracleComp NovaROSpec (Nat × Vector VestaFp arity × CompressedSNARK arity))
    (tape : List NovaROAns) :
    runView pp detProver tape =
      decodeViewOfState pp (runDetState projNovaROAns tape (detCompressedSNARKROMGame pp detProver) (∅, fun _ => none, #[])) := by
  dsimp only [runView, decodeViewOfState, evalDetPure, runDetState]
  cases h : ((simulateQ (detStepROTape projNovaROAns tape) (detCompressedSNARKROMGame pp detProver)).run (∅, fun _ => none, #[])).run with
  | mk out st =>
    rcases st with ⟨c, b, r⟩
    cases out <;> rfl

/-- Under a prefill split at slot `b`, EVERY ancestor ratchet slot `a < b` has its first `E_len` expand
queries agreeing with the pure `effectiveExpandTape stP pA (pref[a].1) E_len` (which depends ONLY on `pref, stP, valsA, a`). -/
lemma prefill_ancestor_agree {γ : Type}
    (rem : OracleComp NovaROSpec γ)
    (stP : DetROState NovaROSpec.Domain NovaROAns NovaROSpec)
    (pref : List NovaROAns) (b E_len M : Nat)
    (hNoColl : ¬ BadDigestAtSlot b pref)
    (hCB : ∀ q ∈ expandKeys (pref[b]?.getD default).1 M, stP.1 q = none)
    (valsA valsB : List NovaROAns)
    (hLenA : valsA.length = (ancestorExpandKeys pref b E_len stP).length)
    (_hLenB : valsB.length = M)
    {res : γ × DetROState NovaROSpec.Domain NovaROAns NovaROSpec}
    (hMem : res ∈ support ((simulateQ (lazyPrefillROImpl
      (insertPrefillKeys (insertPrefillKeys (fun _ => none) (ancestorExpandKeys pref b E_len stP) valsA)
        (expandKeys (pref[b]?.getD default).1 M) valsB)) rem).run stP))
    {a : Nat} (ha : a < b) :
    let A_keys := ancestorExpandKeys pref b E_len stP
    let pA := insertPrefillKeys (fun _ => none) A_keys valsA
    ∀ j (hj : j < E_len),
      let q : NovaROSpec.Domain := Sum.inl (encodeExpandQueryBytes transcriptExpandDomainTag
        (pref[a]?.getD default).1 (UInt64.ofNat j))
      res.2.1 q = none ∨
        res.2.1 q = some ((effectiveExpandTape stP pA (pref[a]?.getD default).1 E_len)[j]'(by
          rw [effectiveExpandTape_length]; exact hj)).1 := by
  let A_keys := ancestorExpandKeys pref b E_len stP
  let B_keys := expandKeys (pref[b]?.getD default).1 M
  let pA := insertPrefillKeys (fun _ => none) A_keys valsA
  let pAB := insertPrefillKeys pA B_keys valsB
  have hNoColl' : ∀ i < b, (pref[i]?.getD default).1 ≠ (pref[b]?.getD default).1 := fun i hi heq =>
    hNoColl ⟨i, hi, heq⟩
  have hDisj : ∀ q ∈ B_keys, q ∉ A_keys :=
    expandKeys_disjoint_ancestorExpandKeys pref b E_len M stP hNoColl'
  have hNdA : A_keys.Nodup := ancestorExpandKeys_nodup pref b E_len stP
  have hCA : ∀ q ∈ A_keys, stP.1 q = none := fun q hq => ancestorExpandKeys_stP_none pref b E_len stP hq
  have hInvAB : ∀ q x, pAB q = some x → stP.1 q = none ∨ stP.1 q = some (projNovaROAns q x) := by
    intro q x hq
    by_cases hB : q ∈ B_keys
    · exact Or.inl (hCB q hB)
    · dsimp only [pAB] at hq
      rw [insertPrefillKeys_not_mem hB] at hq
      by_cases hA : q ∈ A_keys
      · exact Or.inl (hCA q hA)
      · dsimp only [pA] at hq
        rw [insertPrefillKeys_not_mem hA] at hq; cases hq
  have hLenA' : valsA.length = A_keys.length := hLenA
  have hCov : ∀ j < E_len,
      let q : NovaROSpec.Domain := Sum.inl (encodeExpandQueryBytes transcriptExpandDomainTag
        (pref[a]?.getD default).1 (UInt64.ofNat j))
      stP.1 q ≠ none ∨ (∃ v, pA q = some v ∧ pAB q = some v) := by
    intro j hj; dsimp only
    by_cases hSt : stP.1 (Sum.inl (encodeExpandQueryBytes transcriptExpandDomainTag
        (pref[a]?.getD default).1 (UInt64.ofNat j))) = none
    · right
      have hInA : Sum.inl (encodeExpandQueryBytes transcriptExpandDomainTag
          (pref[a]?.getD default).1 (UInt64.ofNat j)) ∈ A_keys :=
        mem_ancestorExpandKeys_of_lt pref b E_len stP ha hj hSt
      rcases List.mem_iff_getElem.mp hInA with ⟨idx, hidx, hEq⟩
      have hNotB : Sum.inl (encodeExpandQueryBytes transcriptExpandDomainTag
          (pref[a]?.getD default).1 (UInt64.ofNat j)) ∉ B_keys := fun hB => hDisj _ hB hInA
      refine ⟨valsA[idx]'(by omega), ?_, ?_⟩
      · rw [← hEq]; exact insertPrefillKeys_mem hNdA hLenA' idx hidx
      · dsimp only [pAB]; rw [insertPrefillKeys_not_mem hNotB, ← hEq]; exact insertPrefillKeys_mem hNdA hLenA' idx hidx
    · exact Or.inl hSt
  exact effectiveExpandTape_support_agree rem stP pA pAB (pref[a]?.getD default).1 E_len hInvAB hCov hMem

/-- Under a prefill split at slot `b`, the expand queries of `pref[b].1` agree with `valsB`. -/
lemma prefill_current_agree {γ : Type}
    (rem : OracleComp NovaROSpec γ)
    (stP : DetROState NovaROSpec.Domain NovaROAns NovaROSpec)
    (pref : List NovaROAns) (b E_len M : Nat) (hM : M ≤ UInt64.size)
    (hCB : ∀ q ∈ expandKeys (pref[b]?.getD default).1 M, stP.1 q = none)
    (valsA valsB : List NovaROAns)
    (hLenB : valsB.length = M)
    {res : γ × DetROState NovaROSpec.Domain NovaROAns NovaROSpec}
    (hMem : res ∈ support ((simulateQ (lazyPrefillROImpl
      (insertPrefillKeys (insertPrefillKeys (fun _ => none) (ancestorExpandKeys pref b E_len stP) valsA)
        (expandKeys (pref[b]?.getD default).1 M) valsB)) rem).run stP)) :
    ∀ j (hj : j < M),
      let q : NovaROSpec.Domain := Sum.inl (encodeExpandQueryBytes transcriptExpandDomainTag
        (pref[b]?.getD default).1 (UInt64.ofNat j))
      res.2.1 q = none ∨ res.2.1 q = some (valsB[j]'(by omega)).1 := by
  let A_keys := ancestorExpandKeys pref b E_len stP
  let pA := insertPrefillKeys (fun _ => none) A_keys valsA
  have hInvA : ∀ q x, pA q = some x → stP.1 q = none ∨ stP.1 q = some (projNovaROAns q x) := by
    intro q x hq
    by_cases hA : q ∈ A_keys
    · exact Or.inl (ancestorExpandKeys_stP_none pref b E_len stP hA)
    · dsimp only [pA] at hq
      rw [insertPrefillKeys_not_mem hA] at hq; cases hq
  exact prefill_B_support_agree rem stP pA (pref[b]?.getD default).1 M hM valsB hLenB hCB hInvA hMem

private lemma decodeView_ans_eq {arity : Nat}
    (shapePrim : R1CSShape VestaFp) (shapeSec : R1CSShape PallasFp)
    (view? : Option (BoundaryProj arity × List Nat)) (ans : List NovaROAns)
    {v : BoundaryRunView arity} (h : decodeView shapePrim shapeSec view? ans = some v) :
    v.2.2.2 = ans := by
  dsimp only [decodeView] at h
  cases view? with
  | none => simp at h
  | some p =>
    rcases p with ⟨proj, slots⟩
    cases hd : decodeBoundary shapePrim shapeSec slots ans with
    | none => simp [hd] at h
    | some d =>
      simp only [hd, Option.bind_eq_bind, Option.bind_some] at h
      cases hds : decodeBoundarySamples shapePrim shapeSec slots ans with
      | none => simp [hds] at h
      | some ds =>
        simp only [hds, Option.bind_some] at h
        split_ifs at h
        · injection h with hv; rw [← hv]

private lemma prEvent_or_le_aux {α : Type} (c : ProbComp α) (P Q : α → Prop) :
    Pr{let x ← c}[P x ∨ Q x] ≤ Pr{let x ← c}[P x] + Pr{let x ← c}[Q x] := by
  classical
  let : MeasurableSpace α := ⊤
  rw [prEvent_eq_evalDist_of_discrete, prEvent_eq_evalDist_of_discrete, prEvent_eq_evalDist_of_discrete]
  exact MeasureTheory.measure_union_le {x | P x} {x | Q x}

/-- Generic prefill root-set bound for any single-squeeze ratchet slot (`rX[idx]`, `rIn`, `rY[idx]`,
`beta`, `rU[idx]`, `alpha`) satisfying `SlotUniqueBeforeVal`. -/
lemma prEvent_ratchet_root_bound_le {arity : Nat} {UserH F : Type} [FieldModel F]
    (pp : PublicParams arity UserH)
    (detProver : OracleComp NovaROSpec (Nat × Vector VestaFp arity × CompressedSNARK arity))
    {Q N_max : Nat}
    (hQ : OracleComp.IsQueryBoundP detProver (fun _ => True) Q)
    (hQG : OracleComp.IsQueryBoundP (detCompressedSNARKROMGame pp detProver) (fun _ => True) N_max)
    (modLimbs : Limbs4) (nMod : Nat) (hMod : modLimbs.toNat = nMod)
    (hModEq : nMod = FieldModel.modulus F) (hPos : 1 < nMod) (hBound : nMod < 2 ^ 255)
    (ofCanonical : Limbs4 → F) (hof : ∀ l : Limbs4, l.toNat < nMod → ofCanonical l = (l.toNat : F))
    (slotOf : BoundaryRunView arity → Nat)
    (hUniqBV : SlotUniqueBeforeVal pp detProver slotOf)
    (hStrictLt : ∀ ω v, runView pp detProver ω = some v → slotOf v + 1 < v.2.2.2.length)
    (deg : Nat) (Ev : BoundaryRunView arity → Prop)
    (hRoot : ∀ (b : Fin N_max) (pref : List NovaROAns), pref.length = b.val + 1 →
      ∀ {rem stP}, detPrefixRun pref (detCompressedSNARKROMGame pp detProver) (∅, fun _ => none, #[]) = .inr (rem, stP) →
      ¬ BadAtSlot (detCompressedSNARKROMGame pp detProver) b.val pref →
      ¬ BadDigestAtSlot b.val pref →
      ∀ valsA, valsA.length = (ancestorExpandKeys pref b.val (62 * transcriptSqueezeMaxAttempts) stP).length →
        ∃ S : Finset F, S.card ≤ deg ∧
          ∀ valsB, valsB.length = transcriptSqueezeMaxAttempts →
            let A_keys := ancestorExpandKeys pref b.val (62 * transcriptSqueezeMaxAttempts) stP
            let B_keys := expandKeys (pref[b.val]?.getD default).1 transcriptSqueezeMaxAttempts
            let pAB := insertPrefillKeys (insertPrefillKeys (fun _ => none) A_keys valsA) B_keys valsB
            ∀ res ∈ support ((simulateQ (lazyPrefillROImpl pAB) rem).run stP),
              ∀ tail, tail.length = N_max - (b.val + 1) →
                runDetState projNovaROAns (pref ++ tail) (detCompressedSNARKROMGame pp detProver) (∅, fun _ => none, #[]) = res →
                ∀ v, runView pp detProver (pref ++ tail) = some v → slotOf v = b.val → Ev v →
                  match firstAcceptedFromTape modLimbs ofCanonical false transcriptSqueezeMaxAttempts valsB with
                  | none => False
                  | some (x, _) => x ∈ S) :
    Pr{let ω ← sampleTape NovaROAns N_max}[
      ¬ BadPreimagePrefix (detCompressedSNARKROMGame pp detProver) Q ω ∧
      ¬ BadDigestPrefix Q ω ∧
      ∃ v, runView pp detProver ω = some v ∧ slotOf v < N_max ∧ Ev v] ≤
      (Q + 1 : ℝ≥0∞) * ((deg : ℝ≥0∞) / (nMod : ℝ≥0∞)) +
      ((N_max : ℝ≥0∞) / (2 ^ 256 : ℝ≥0∞)) +
      ((N_max : ℝ≥0∞) / (2 ^ 256 : ℝ≥0∞)) := by
  classical
  let : MeasurableSpace (List NovaROAns) := ⊤
  let oa := detCompressedSNARKROMGame pp detProver
  -- Split off `BadAtSlot` and `BadDigestAtSlot` at `Q ≤ slotOf v`:
  have hSplit3 :
      Pr{let ω ← sampleTape NovaROAns N_max}[
        ¬ BadPreimagePrefix oa Q ω ∧ ¬ BadDigestPrefix Q ω ∧
        ∃ v, runView pp detProver ω = some v ∧ slotOf v < N_max ∧ Ev v] ≤
      Pr{let ω ← sampleTape NovaROAns N_max}[
        ∃ v, runView pp detProver ω = some v ∧ slotOf v < N_max ∧
          ¬ BadAtSlot oa (slotOf v) ω ∧ ¬ BadDigestAtSlot (slotOf v) ω ∧ Ev v] +
      Pr{let ω ← sampleTape NovaROAns N_max}[
        ∃ v, runView pp detProver ω = some v ∧ Q ≤ slotOf v ∧ slotOf v < N_max ∧
          BadAtSlot oa (slotOf v) ω] +
      Pr{let ω ← sampleTape NovaROAns N_max}[
        ∃ v, runView pp detProver ω = some v ∧ Q ≤ slotOf v ∧ slotOf v < N_max ∧
          BadDigestAtSlot (slotOf v) ω] := by
    have hSub : ∀ ω,
        (¬ BadPreimagePrefix oa Q ω ∧ ¬ BadDigestPrefix Q ω ∧
          ∃ v, runView pp detProver ω = some v ∧ slotOf v < N_max ∧ Ev v) →
        ((∃ v, runView pp detProver ω = some v ∧ slotOf v < N_max ∧
            ¬ BadAtSlot oa (slotOf v) ω ∧ ¬ BadDigestAtSlot (slotOf v) ω ∧ Ev v) ∨
         (∃ v, runView pp detProver ω = some v ∧ Q ≤ slotOf v ∧ slotOf v < N_max ∧
            BadAtSlot oa (slotOf v) ω)) ∨
        (∃ v, runView pp detProver ω = some v ∧ Q ≤ slotOf v ∧ slotOf v < N_max ∧
            BadDigestAtSlot (slotOf v) ω) := by
      rintro ω ⟨hNoPre, hNoDig, v, hv, hLt, hEv⟩
      by_cases hBA : BadAtSlot oa (slotOf v) ω
      · left; right
        have hGe : Q ≤ slotOf v := by
          by_contra hlt; push Not at hlt
          exact hNoPre ⟨⟨slotOf v, hlt⟩, hBA⟩
        exact ⟨v, hv, hGe, hLt, hBA⟩
      · by_cases hBD : BadDigestAtSlot (slotOf v) ω
        · right
          have hGe : Q ≤ slotOf v := by
            by_contra hlt; push Not at hlt
            exact hNoDig (badDigestAtSlot_imp_badDigestPrefix hlt hBD)
          exact ⟨v, hv, hGe, hLt, hBD⟩
        · left; left; exact ⟨v, hv, hLt, hBA, hBD, hEv⟩
    exact le_trans (prEvent_mono_imp_aux _ _ _ hSub)
      (le_trans (prEvent_or_le_aux _ _ _) (add_le_add (prEvent_or_le_aux _ _ _) le_rfl))
  -- Bound the main clean term via `sum_prefix_le_of_uniqueAfterProver` + `prefill_split_prEvent_le`:
  let W : Fin N_max → List NovaROAns → ℝ≥0∞ := fun b pref =>
    if ¬ BadAtSlot oa b.val pref ∧ ¬ BadDigestAtSlot b.val pref then
      Pr{let tail ← sampleTape NovaROAns (N_max - (b.val + 1))}[
        ∃ v, runView pp detProver (pref ++ tail) = some v ∧ slotOf v = b.val ∧ Ev v]
    else 0
  have hMain :
      Pr{let ω ← sampleTape NovaROAns N_max}[
        ∃ v, runView pp detProver ω = some v ∧ slotOf v < N_max ∧
          ¬ BadAtSlot oa (slotOf v) ω ∧ ¬ BadDigestAtSlot (slotOf v) ω ∧ Ev v] ≤
      (Q + 1 : ℝ≥0∞) * ((deg : ℝ≥0∞) / (nMod : ℝ≥0∞)) := by
    have hSum :
        Pr{let ω ← sampleTape NovaROAns N_max}[
          ∃ v, runView pp detProver ω = some v ∧ slotOf v < N_max ∧
            ¬ BadAtSlot oa (slotOf v) ω ∧ ¬ BadDigestAtSlot (slotOf v) ω ∧ Ev v] ≤
        ∑ b : Fin N_max, ∫⁻ pref : List NovaROAns, W b pref ∂𝒟[sampleTape NovaROAns (b.val + 1)] := by
      have hFin :
          Pr{let ω ← sampleTape NovaROAns N_max}[
            ∃ v, runView pp detProver ω = some v ∧ slotOf v < N_max ∧
              ¬ BadAtSlot oa (slotOf v) ω ∧ ¬ BadDigestAtSlot (slotOf v) ω ∧ Ev v] ≤
          ∑ b : Fin N_max, Pr{let ω ← sampleTape NovaROAns N_max}[
            ¬ BadAtSlot oa b.val (ω.take (b.val + 1)) ∧ ¬ BadDigestAtSlot b.val (ω.take (b.val + 1)) ∧
            ∃ v, runView pp detProver ω = some v ∧ slotOf v = b.val ∧ Ev v] := by
        refine le_trans (prEvent_mono_imp_aux _ _ _ fun ω h => ?_) (prEvent_exists_fin_le_aux _ _)
        rcases h with ⟨v, hv, hLt, hBA, hBD, hEv⟩
        exact ⟨⟨slotOf v, hLt⟩,
          mt (badAtSlot_take_iff oa (slotOf v) ω).mp hBA,
          mt (badDigestAtSlot_take_iff (slotOf v) ω).mp hBD, v, hv, rfl, hEv⟩
      refine le_trans hFin (Finset.sum_le_sum fun b _ => ?_)
      have hSplitTape := sampleTape_add NovaROAns (b.val + 1) (N_max - (b.val + 1))
      have hN : b.val + 1 + (N_max - (b.val + 1)) = N_max := by omega
      rw [hN] at hSplitTape
      rw [prEvent_congr hSplitTape, prEvent_bind_eq_lintegral_of_discrete]
      refine MeasureTheory.lintegral_mono_ae
        (evalDist.ae_of_forall_mem_support _ _ MeasurableSet.of_discrete fun pref hPref => ?_)
      have hPrefLen : pref.length = b.val + 1 := sampleTape_length NovaROAns _ hPref
      rw [prEvent_bind_eq_lintegral_of_discrete]
      have hTake : ∀ tail : List NovaROAns, (pref ++ tail).take (b.val + 1) = pref := fun tail =>
        List.take_left' hPrefLen
      dsimp only [W]
      by_cases hClean : ¬ BadAtSlot oa b.val pref ∧ ¬ BadDigestAtSlot b.val pref
      · rw [ite_eq_left hClean, prEvent_eq_lintegral_ite_aux]
        refine MeasureTheory.lintegral_mono fun tail => ?_
        rw [prEvent_pure, hTake tail]
        by_cases hEvT : ∃ v, runView pp detProver (pref ++ tail) = some v ∧ slotOf v = b.val ∧ Ev v
        · rw [ite_eq_left ⟨hClean.1, hClean.2, hEvT⟩, ite_eq_left hEvT]
        · rw [ite_eq_right (fun h => hEvT h.2.2), ite_eq_right hEvT]
      · rw [ite_eq_right hClean]
        refine le_of_eq (MeasureTheory.lintegral_eq_zero_iff Measurable.of_discrete |>.mpr ?_)
        filter_upwards with tail
        rw [prEvent_pure, hTake tail]
        have hNot : ¬ (¬ BadAtSlot oa b.val pref ∧ ¬ BadDigestAtSlot b.val pref ∧
            ∃ v, runView pp detProver (pref ++ tail) = some v ∧ slotOf v = b.val ∧ Ev v) :=
          fun h => hClean ⟨h.1, h.2.1⟩
        rw [ite_eq_right hNot]; rfl
    refine le_trans hSum (sum_prefix_le_of_uniqueAfterProver hQ hUniqBV.toUniqueAfterProver W
      ((deg : ℝ≥0∞) / (nMod : ℝ≥0∞)) ?_ ?_)
    · intro b pref hPrefLen hEx
      dsimp only [W]
      split_ifs with hClean
      · rcases hClean with ⟨hNoBA, hNoBD⟩
        cases hPR : detPrefixRun pref oa (∅, fun _ => none, #[]) with
        | inl outSt =>
            -- Impossible because `slotOf v + 1 < v.2.2.2.length` while `outSt.2.2.2.size ≤ pref.length = b.val + 1`!
            exfalso
            rcases hEx with ⟨tail, v, hRunV, hSlotV⟩
            have hEqRun := detPrefixRun_eq_detStepROTape pref tail oa (∅, fun _ => none, #[]) (by simp)
            rw [hPR] at hEqRun
            have hSz := detPrefixRun_realized_eq pref oa (∅, fun _ => none, #[]) (by simp) (by simp)
            rw [hPR] at hSz
            have hView := runView_eq_decodeViewOfState pp detProver (pref ++ tail)
            rw [hRunV] at hView
            have hDetEq : runDetState projNovaROAns (pref ++ tail) oa (∅, fun _ => none, #[]) = outSt := hEqRun
            rw [hDetEq] at hView
            have hVLen : v.2.2.2.length = outSt.2.2.2.size := by
              rw [decodeView_ans_eq _ _ _ _ hView.symm]; simp
            have hSL := hStrictLt (pref ++ tail) v hRunV
            omega
        | inr remSt =>
            rcases remSt with ⟨rem, stP⟩
            let A_keys := ancestorExpandKeys pref b.val (62 * transcriptSqueezeMaxAttempts) stP
            let B_keys := expandKeys (pref[b.val]?.getD default).1 transcriptSqueezeMaxAttempts
            have hNdA : A_keys.Nodup := ancestorExpandKeys_nodup pref b.val _ stP
            have hNdB : B_keys.Nodup := expandKeys_nodup _ _ (by decide)
            have hCA : ∀ q ∈ A_keys, stP.1 q = none := fun q hq => ancestorExpandKeys_stP_none pref b.val _ stP hq
            have hCB : ∀ q ∈ B_keys, stP.1 q = none :=
              stP_expand_none_of_not_badAtSlot oa b.val pref hPrefLen hNoBA hPR _
            have hNoColl' : ∀ i < b.val, (pref[i]?.getD default).1 ≠ (pref[b.val]?.getD default).1 :=
              fun i hi heq => hNoBD ⟨i, hi, heq⟩
            have hDisj : ∀ q ∈ B_keys, q ∉ A_keys :=
              expandKeys_disjoint_ancestorExpandKeys pref b.val _ _ stP hNoColl'
            let E_res : Option ((Nat × Vector VestaFp arity × CompressedSNARK arity) ×
                BoundaryProj arity × List NovaROSpec.Domain) ×
                DetROState NovaROSpec.Domain NovaROAns NovaROSpec → Prop := fun res =>
              ∃ v, decodeViewOfState pp res = some v ∧ slotOf v = b.val ∧ Ev v
            have hEqE : Pr{let tail ← sampleTape NovaROAns (N_max - (b.val + 1))}[
                  ∃ v, runView pp detProver (pref ++ tail) = some v ∧ slotOf v = b.val ∧ Ev v] =
                Pr{let tail ← sampleTape NovaROAns (N_max - (b.val + 1))}[
                  E_res (runDetState projNovaROAns (pref ++ tail) oa (∅, fun _ => none, #[]))] := by
              refine prEvent_congr_pred_aux _ fun tail => ?_
              dsimp only [E_res]; rw [runView_eq_decodeViewOfState]
            rw [hEqE]
            have hChoose : ∀ valsA : List NovaROAns, ∃ S : Finset F,
                (valsA.length = A_keys.length → S.card ≤ deg ∧
                  ∀ valsB, valsB.length = transcriptSqueezeMaxAttempts →
                    let pAB := insertPrefillKeys (insertPrefillKeys (fun _ => none) A_keys valsA) B_keys valsB
                    ∀ res ∈ support ((simulateQ (lazyPrefillROImpl pAB) rem).run stP),
                      E_res res →
                      match firstAcceptedFromTape modLimbs ofCanonical false transcriptSqueezeMaxAttempts valsB with
                      | none => False
                      | some (x, _) => x ∈ S) := by
              intro valsA
              by_cases hLA : valsA.length = A_keys.length
              · obtain ⟨S, hSc, hS⟩ := hRoot b pref hPrefLen hPR hNoBA hNoBD valsA hLA
                refine ⟨S, fun _ => ⟨hSc, fun valsB hLB res hMem hER => ?_⟩⟩
                obtain ⟨tail, hTailLen, hTailEq⟩ := exists_tail_of_mem_support_prefill oa N_max hQG b pref hPrefLen hPR
                  A_keys B_keys hNdA hNdB hCA hCB hDisj valsA valsB hLA (by rw [expandKeys_length]; exact hLB) hMem
                rcases hER with ⟨v, hDecV, hSlotV, hEvV⟩
                have hRV : runView pp detProver (pref ++ tail) = some v := by
                  rw [runView_eq_decodeViewOfState, hTailEq]; exact hDecV
                exact hS valsB hLB res hMem tail hTailLen hTailEq v hRV hSlotV hEvV
              · exact ⟨∅, fun h => absurd h hLA⟩
            choose SOf hSOf using hChoose
            let P_B : List NovaROAns → List NovaROAns → Prop := fun valsA valsB =>
              match firstAcceptedFromTape modLimbs ofCanonical false transcriptSqueezeMaxAttempts valsB with
              | none => False
              | some (x, _) => x ∈ SOf valsA
            refine prefill_split_prEvent_le oa N_max hQG b pref hPrefLen hPR A_keys B_keys
              hNdA hNdB hCA hCB hDisj E_res P_B ((deg : ℝ≥0∞) / (nMod : ℝ≥0∞)) ?_ ?_
            · intro valsA valsB hLA hLB; dsimp only; intro res hMem hER
              rw [expandKeys_length] at hLB
              exact (hSOf valsA hLA).2 valsB hLB res hMem hER
            · intro valsA hLA
              have hLenEq : B_keys.length = transcriptSqueezeMaxAttempts := expandKeys_length _ _
              rw [hLenEq]
              have hLe := prEvent_firstAccepted_in_finset modLimbs nMod hMod hModEq hPos hBound
                ofCanonical hof false (SOf valsA) transcriptSqueezeMaxAttempts transcriptSqueezeMaxAttempts le_rfl
              simp only [Bool.false_eq_true, ↓reduceIte] at hLe
              refine le_trans hLe ?_
              gcongr
              exact_mod_cast (hSOf valsA hLA).1
      · exact bot_le
    · intro b pref _ hNoEx
      dsimp only [W]
      split_ifs with hClean
      · have hFalse : ∀ tail : List NovaROAns,
            ¬ (∃ v, runView pp detProver (pref ++ tail) = some v ∧ slotOf v = b.val ∧ Ev v) := by
          intro tail ⟨v, hv, hs, _⟩
          exact hNoEx ⟨tail, v, hv, hs⟩
        rw [prEvent_eq_evalDist_of_discrete]
        have hEmp : {tail : List NovaROAns | ∃ v, runView pp detProver (pref ++ tail) = some v ∧ slotOf v = b.val ∧ Ev v} = ∅ := by
          ext tail; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]; exact hFalse tail
        rw [hEmp]; simp
      · rfl
  exact le_trans hSplit3
    (add_le_add
      (add_le_add hMain (prEvent_badAtSlot_afterProver_le hQ hUniqBV))
      (prEvent_badDigestAtSlot_afterProver_le pp detProver hQ slotOf hUniqBV))

/-- Twin of `prEvent_ratchet_root_bound_le` for `tauSlot` (array squeeze `sampleSeqArrayFromTape`
hitting `MLE.eval D tau = 0` for a nonzero vector `D` of size `2^m`). -/
lemma prEvent_ratchet_mle_zero_le {arity : Nat} {UserH F : Type} [FieldModel F]
    (pp : PublicParams arity UserH)
    (detProver : OracleComp NovaROSpec (Nat × Vector VestaFp arity × CompressedSNARK arity))
    {Q N_max : Nat}
    (hQ : OracleComp.IsQueryBoundP detProver (fun _ => True) Q)
    (hQG : OracleComp.IsQueryBoundP (detCompressedSNARKROMGame pp detProver) (fun _ => True) N_max)
    (modLimbs : Limbs4) (nMod : Nat) (hMod : modLimbs.toNat = nMod)
    (hModEq : nMod = FieldModel.modulus F) (hPos : 1 < nMod) (hBound : nMod < 2 ^ 255)
    (ofCanonical : Limbs4 → F) (hof : ∀ l : Limbs4, l.toNat < nMod → ofCanonical l = (l.toNat : F))
    (m : Nat) (hm : m ≤ 62)
    (slotOf : BoundaryRunView arity → Nat)
    (hUniqBV : SlotUniqueBeforeVal pp detProver slotOf)
    (hStrictLt : ∀ ω v, runView pp detProver ω = some v → slotOf v + 1 < v.2.2.2.length)
    (Ev : BoundaryRunView arity → Prop)
    (hMLE : ∀ (b : Fin N_max) (pref : List NovaROAns), pref.length = b.val + 1 →
      ∀ {rem stP}, detPrefixRun pref (detCompressedSNARKROMGame pp detProver) (∅, fun _ => none, #[]) = .inr (rem, stP) →
      ¬ BadAtSlot (detCompressedSNARKROMGame pp detProver) b.val pref →
      ¬ BadDigestAtSlot b.val pref →
      ∀ valsA, valsA.length = (ancestorExpandKeys pref b.val (62 * transcriptSqueezeMaxAttempts) stP).length →
        ∃ D : Array F, D.size = 2 ^ m ∧ (∃ i : Fin D.size, D[i] ≠ 0) ∧
          ∀ valsB, valsB.length = m * transcriptSqueezeMaxAttempts →
            let A_keys := ancestorExpandKeys pref b.val (62 * transcriptSqueezeMaxAttempts) stP
            let B_keys := expandKeys (pref[b.val]?.getD default).1 (m * transcriptSqueezeMaxAttempts)
            let pAB := insertPrefillKeys (insertPrefillKeys (fun _ => none) A_keys valsA) B_keys valsB
            ∀ res ∈ support ((simulateQ (lazyPrefillROImpl pAB) rem).run stP),
              ∀ tail, tail.length = N_max - (b.val + 1) →
                runDetState projNovaROAns (pref ++ tail) (detCompressedSNARKROMGame pp detProver) (∅, fun _ => none, #[]) = res →
                ∀ v, runView pp detProver (pref ++ tail) = some v → slotOf v = b.val → Ev v →
                  match sampleSeqArrayFromTape modLimbs ofCanonical transcriptSqueezeMaxAttempts m valsB with
                  | none => False
                  | some (tau, _) => MLE.eval D tau = 0) :
    Pr{let ω ← sampleTape NovaROAns N_max}[
      ¬ BadPreimagePrefix (detCompressedSNARKROMGame pp detProver) Q ω ∧
      ¬ BadDigestPrefix Q ω ∧
      ∃ v, runView pp detProver ω = some v ∧ slotOf v < N_max ∧ Ev v] ≤
      (Q + 1 : ℝ≥0∞) * ((m : ℝ≥0∞) / (nMod : ℝ≥0∞)) +
      ((N_max : ℝ≥0∞) / (2 ^ 256 : ℝ≥0∞)) +
      ((N_max : ℝ≥0∞) / (2 ^ 256 : ℝ≥0∞)) := by
  classical
  let : MeasurableSpace (List NovaROAns) := ⊤
  let oa := detCompressedSNARKROMGame pp detProver
  have hSplit3 :
      Pr{let ω ← sampleTape NovaROAns N_max}[
        ¬ BadPreimagePrefix oa Q ω ∧ ¬ BadDigestPrefix Q ω ∧
        ∃ v, runView pp detProver ω = some v ∧ slotOf v < N_max ∧ Ev v] ≤
      Pr{let ω ← sampleTape NovaROAns N_max}[
        ∃ v, runView pp detProver ω = some v ∧ slotOf v < N_max ∧
          ¬ BadAtSlot oa (slotOf v) ω ∧ ¬ BadDigestAtSlot (slotOf v) ω ∧ Ev v] +
      Pr{let ω ← sampleTape NovaROAns N_max}[
        ∃ v, runView pp detProver ω = some v ∧ Q ≤ slotOf v ∧ slotOf v < N_max ∧
          BadAtSlot oa (slotOf v) ω] +
      Pr{let ω ← sampleTape NovaROAns N_max}[
        ∃ v, runView pp detProver ω = some v ∧ Q ≤ slotOf v ∧ slotOf v < N_max ∧
          BadDigestAtSlot (slotOf v) ω] := by
    have hSub : ∀ ω,
        (¬ BadPreimagePrefix oa Q ω ∧ ¬ BadDigestPrefix Q ω ∧
          ∃ v, runView pp detProver ω = some v ∧ slotOf v < N_max ∧ Ev v) →
        ((∃ v, runView pp detProver ω = some v ∧ slotOf v < N_max ∧
            ¬ BadAtSlot oa (slotOf v) ω ∧ ¬ BadDigestAtSlot (slotOf v) ω ∧ Ev v) ∨
         (∃ v, runView pp detProver ω = some v ∧ Q ≤ slotOf v ∧ slotOf v < N_max ∧
            BadAtSlot oa (slotOf v) ω)) ∨
        (∃ v, runView pp detProver ω = some v ∧ Q ≤ slotOf v ∧ slotOf v < N_max ∧
            BadDigestAtSlot (slotOf v) ω) := by
      rintro ω ⟨hNoPre, hNoDig, v, hv, hLt, hEv⟩
      by_cases hBA : BadAtSlot oa (slotOf v) ω
      · left; right
        have hGe : Q ≤ slotOf v := by
          by_contra hlt; push Not at hlt
          exact hNoPre ⟨⟨slotOf v, hlt⟩, hBA⟩
        exact ⟨v, hv, hGe, hLt, hBA⟩
      · by_cases hBD : BadDigestAtSlot (slotOf v) ω
        · right
          have hGe : Q ≤ slotOf v := by
            by_contra hlt; push Not at hlt
            exact hNoDig (badDigestAtSlot_imp_badDigestPrefix hlt hBD)
          exact ⟨v, hv, hGe, hLt, hBD⟩
        · left; left; exact ⟨v, hv, hLt, hBA, hBD, hEv⟩
    exact le_trans (prEvent_mono_imp_aux _ _ _ hSub)
      (le_trans (prEvent_or_le_aux _ _ _) (add_le_add (prEvent_or_le_aux _ _ _) le_rfl))
  let W : Fin N_max → List NovaROAns → ℝ≥0∞ := fun b pref =>
    if ¬ BadAtSlot oa b.val pref ∧ ¬ BadDigestAtSlot b.val pref then
      Pr{let tail ← sampleTape NovaROAns (N_max - (b.val + 1))}[
        ∃ v, runView pp detProver (pref ++ tail) = some v ∧ slotOf v = b.val ∧ Ev v]
    else 0
  have hMain :
      Pr{let ω ← sampleTape NovaROAns N_max}[
        ∃ v, runView pp detProver ω = some v ∧ slotOf v < N_max ∧
          ¬ BadAtSlot oa (slotOf v) ω ∧ ¬ BadDigestAtSlot (slotOf v) ω ∧ Ev v] ≤
      (Q + 1 : ℝ≥0∞) * ((m : ℝ≥0∞) / (nMod : ℝ≥0∞)) := by
    have hSum :
        Pr{let ω ← sampleTape NovaROAns N_max}[
          ∃ v, runView pp detProver ω = some v ∧ slotOf v < N_max ∧
            ¬ BadAtSlot oa (slotOf v) ω ∧ ¬ BadDigestAtSlot (slotOf v) ω ∧ Ev v] ≤
        ∑ b : Fin N_max, ∫⁻ pref : List NovaROAns, W b pref ∂𝒟[sampleTape NovaROAns (b.val + 1)] := by
      have hFin :
          Pr{let ω ← sampleTape NovaROAns N_max}[
            ∃ v, runView pp detProver ω = some v ∧ slotOf v < N_max ∧
              ¬ BadAtSlot oa (slotOf v) ω ∧ ¬ BadDigestAtSlot (slotOf v) ω ∧ Ev v] ≤
          ∑ b : Fin N_max, Pr{let ω ← sampleTape NovaROAns N_max}[
            ¬ BadAtSlot oa b.val (ω.take (b.val + 1)) ∧ ¬ BadDigestAtSlot b.val (ω.take (b.val + 1)) ∧
            ∃ v, runView pp detProver ω = some v ∧ slotOf v = b.val ∧ Ev v] := by
        refine le_trans (prEvent_mono_imp_aux _ _ _ fun ω h => ?_) (prEvent_exists_fin_le_aux _ _)
        rcases h with ⟨v, hv, hLt, hBA, hBD, hEv⟩
        exact ⟨⟨slotOf v, hLt⟩,
          mt (badAtSlot_take_iff oa (slotOf v) ω).mp hBA,
          mt (badDigestAtSlot_take_iff (slotOf v) ω).mp hBD, v, hv, rfl, hEv⟩
      refine le_trans hFin (Finset.sum_le_sum fun b _ => ?_)
      have hSplitTape := sampleTape_add NovaROAns (b.val + 1) (N_max - (b.val + 1))
      have hN : b.val + 1 + (N_max - (b.val + 1)) = N_max := by omega
      rw [hN] at hSplitTape
      rw [prEvent_congr hSplitTape, prEvent_bind_eq_lintegral_of_discrete]
      refine MeasureTheory.lintegral_mono_ae
        (evalDist.ae_of_forall_mem_support _ _ MeasurableSet.of_discrete fun pref hPref => ?_)
      have hPrefLen : pref.length = b.val + 1 := sampleTape_length NovaROAns _ hPref
      rw [prEvent_bind_eq_lintegral_of_discrete]
      have hTake : ∀ tail : List NovaROAns, (pref ++ tail).take (b.val + 1) = pref := fun tail =>
        List.take_left' hPrefLen
      dsimp only [W]
      by_cases hClean : ¬ BadAtSlot oa b.val pref ∧ ¬ BadDigestAtSlot b.val pref
      · rw [ite_eq_left hClean, prEvent_eq_lintegral_ite_aux]
        refine MeasureTheory.lintegral_mono fun tail => ?_
        rw [prEvent_pure, hTake tail]
        by_cases hEvT : ∃ v, runView pp detProver (pref ++ tail) = some v ∧ slotOf v = b.val ∧ Ev v
        · rw [ite_eq_left ⟨hClean.1, hClean.2, hEvT⟩, ite_eq_left hEvT]
        · rw [ite_eq_right (fun h => hEvT h.2.2), ite_eq_right hEvT]
      · rw [ite_eq_right hClean]
        refine le_of_eq (MeasureTheory.lintegral_eq_zero_iff Measurable.of_discrete |>.mpr ?_)
        filter_upwards with tail
        rw [prEvent_pure, hTake tail]
        have hNot : ¬ (¬ BadAtSlot oa b.val pref ∧ ¬ BadDigestAtSlot b.val pref ∧
            ∃ v, runView pp detProver (pref ++ tail) = some v ∧ slotOf v = b.val ∧ Ev v) :=
          fun h => hClean ⟨h.1, h.2.1⟩
        rw [ite_eq_right hNot]; rfl
    refine le_trans hSum (sum_prefix_le_of_uniqueAfterProver hQ hUniqBV.toUniqueAfterProver W
      ((m : ℝ≥0∞) / (nMod : ℝ≥0∞)) ?_ ?_)
    · intro b pref hPrefLen hEx
      dsimp only [W]
      split_ifs with hClean
      · rcases hClean with ⟨hNoBA, hNoBD⟩
        cases hPR : detPrefixRun pref oa (∅, fun _ => none, #[]) with
        | inl outSt =>
            exfalso
            rcases hEx with ⟨tail, v, hRunV, hSlotV⟩
            have hEqRun := detPrefixRun_eq_detStepROTape pref tail oa (∅, fun _ => none, #[]) (by simp)
            rw [hPR] at hEqRun
            have hSz := detPrefixRun_realized_eq pref oa (∅, fun _ => none, #[]) (by simp) (by simp)
            rw [hPR] at hSz
            have hView := runView_eq_decodeViewOfState pp detProver (pref ++ tail)
            rw [hRunV] at hView
            have hDetEq : runDetState projNovaROAns (pref ++ tail) oa (∅, fun _ => none, #[]) = outSt := hEqRun
            rw [hDetEq] at hView
            have hVLen : v.2.2.2.length = outSt.2.2.2.size := by
              rw [decodeView_ans_eq _ _ _ _ hView.symm]; simp
            have hSL := hStrictLt (pref ++ tail) v hRunV
            omega
        | inr remSt =>
            rcases remSt with ⟨rem, stP⟩
            let A_keys := ancestorExpandKeys pref b.val (62 * transcriptSqueezeMaxAttempts) stP
            let B_keys := expandKeys (pref[b.val]?.getD default).1 (m * transcriptSqueezeMaxAttempts)
            have hMLe : m * transcriptSqueezeMaxAttempts ≤ UInt64.size := by
              have hMA : transcriptSqueezeMaxAttempts = 1024 := rfl
              have hU : UInt64.size = 2 ^ 64 := rfl
              rw [hMA, hU]; omega
            have hNdA : A_keys.Nodup := ancestorExpandKeys_nodup pref b.val _ stP
            have hNdB : B_keys.Nodup := expandKeys_nodup _ _ hMLe
            have hCA : ∀ q ∈ A_keys, stP.1 q = none := fun q hq => ancestorExpandKeys_stP_none pref b.val _ stP hq
            have hCB : ∀ q ∈ B_keys, stP.1 q = none :=
              stP_expand_none_of_not_badAtSlot oa b.val pref hPrefLen hNoBA hPR _
            have hNoColl' : ∀ i < b.val, (pref[i]?.getD default).1 ≠ (pref[b.val]?.getD default).1 :=
              fun i hi heq => hNoBD ⟨i, hi, heq⟩
            have hDisj : ∀ q ∈ B_keys, q ∉ A_keys :=
              expandKeys_disjoint_ancestorExpandKeys pref b.val _ _ stP hNoColl'
            let E_res : Option ((Nat × Vector VestaFp arity × CompressedSNARK arity) ×
                BoundaryProj arity × List NovaROSpec.Domain) ×
                DetROState NovaROSpec.Domain NovaROAns NovaROSpec → Prop := fun res =>
              ∃ v, decodeViewOfState pp res = some v ∧ slotOf v = b.val ∧ Ev v
            have hEqE : Pr{let tail ← sampleTape NovaROAns (N_max - (b.val + 1))}[
                  ∃ v, runView pp detProver (pref ++ tail) = some v ∧ slotOf v = b.val ∧ Ev v] =
                Pr{let tail ← sampleTape NovaROAns (N_max - (b.val + 1))}[
                  E_res (runDetState projNovaROAns (pref ++ tail) oa (∅, fun _ => none, #[]))] := by
              refine prEvent_congr_pred_aux _ fun tail => ?_
              dsimp only [E_res]; rw [runView_eq_decodeViewOfState]
            rw [hEqE]
            have hChoose : ∀ valsA : List NovaROAns, ∃ D : Array F,
                (valsA.length = A_keys.length → D.size = 2 ^ m ∧ (∃ i : Fin D.size, D[i] ≠ 0) ∧
                  ∀ valsB, valsB.length = m * transcriptSqueezeMaxAttempts →
                    let pAB := insertPrefillKeys (insertPrefillKeys (fun _ => none) A_keys valsA) B_keys valsB
                    ∀ res ∈ support ((simulateQ (lazyPrefillROImpl pAB) rem).run stP),
                      E_res res →
                      match sampleSeqArrayFromTape modLimbs ofCanonical transcriptSqueezeMaxAttempts m valsB with
                      | none => False
                      | some (tau, _) => MLE.eval D tau = 0) := by
              intro valsA
              by_cases hLA : valsA.length = A_keys.length
              · obtain ⟨D, hDSz, hDNz, hD⟩ := hMLE b pref hPrefLen hPR hNoBA hNoBD valsA hLA
                refine ⟨D, fun _ => ⟨hDSz, hDNz, fun valsB hLB res hMem hER => ?_⟩⟩
                obtain ⟨tail, hTailLen, hTailEq⟩ := exists_tail_of_mem_support_prefill oa N_max hQG b pref hPrefLen hPR
                  A_keys B_keys hNdA hNdB hCA hCB hDisj valsA valsB hLA (by rw [expandKeys_length]; exact hLB) hMem
                rcases hER with ⟨v, hDecV, hSlotV, hEvV⟩
                have hRV : runView pp detProver (pref ++ tail) = some v := by
                  rw [runView_eq_decodeViewOfState, hTailEq]; exact hDecV
                exact hD valsB hLB res hMem tail hTailLen hTailEq v hRV hSlotV hEvV
              · exact ⟨#[], fun h => absurd h hLA⟩
            choose DOf hDOf using hChoose
            let P_B : List NovaROAns → List NovaROAns → Prop := fun valsA valsB =>
              match sampleSeqArrayFromTape modLimbs ofCanonical transcriptSqueezeMaxAttempts m valsB with
              | none => False
              | some (tau, _) => MLE.eval (DOf valsA) tau = 0
            refine prefill_split_prEvent_le oa N_max hQG b pref hPrefLen hPR A_keys B_keys
              hNdA hNdB hCA hCB hDisj E_res P_B ((m : ℝ≥0∞) / (nMod : ℝ≥0∞)) ?_ ?_
            · intro valsA valsB hLA hLB; dsimp only; intro res hMem hER
              rw [expandKeys_length] at hLB
              exact (hDOf valsA hLA).2.2 valsB hLB res hMem hER
            · intro valsA hLA
              have hLenEq : B_keys.length = m * transcriptSqueezeMaxAttempts := expandKeys_length _ _
              rw [hLenEq]
              exact prEvent_seqArray_mle_zero modLimbs nMod hMod hModEq hPos hBound
                ofCanonical hof transcriptSqueezeMaxAttempts m (m * transcriptSqueezeMaxAttempts) le_rfl
                (DOf valsA) (hDOf valsA hLA).1 (hDOf valsA hLA).2.1
      · exact bot_le
    · intro b pref _ hNoEx
      dsimp only [W]
      split_ifs with hClean
      · have hFalse : ∀ tail : List NovaROAns,
            ¬ (∃ v, runView pp detProver (pref ++ tail) = some v ∧ slotOf v = b.val ∧ Ev v) := by
          intro tail ⟨v, hv, hs, _⟩
          exact hNoEx ⟨tail, v, hv, hs⟩
        rw [prEvent_eq_evalDist_of_discrete]
        have hEmp : {tail : List NovaROAns | ∃ v, runView pp detProver (pref ++ tail) = some v ∧ slotOf v = b.val ∧ Ev v} = ∅ := by
          ext tail; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]; exact hFalse tail
        rw [hEmp]; simp
      · rfl
  exact le_trans hSplit3
    (add_le_add
      (add_le_add hMain (prEvent_badAtSlot_afterProver_le hQ hUniqBV))
      (prEvent_badDigestAtSlot_afterProver_le pp detProver hQ slotOf hUniqBV))

/-! #### Modular Stages 1–3 Backward Prefix Chains -/

lemma spartanSumcheckChain_back_prefix {Scalar Affine : Type} {trOps : ROTranscriptOps Scalar Affine}
    {br : ROTrItemBridge Scalar Affine trOps}
    (hArrInj : ∀ l xs₁ xs₂, br.mkScalarArray l xs₁ = br.mkScalarArray l xs₂ → xs₁ = xs₂)
    {arity : Nat} {UserH : Type} {pp : PublicParams arity UserH}
    {detProver : OracleComp NovaROSpec (Nat × Vector VestaFp arity × CompressedSNARK arity)}
    {tape₀ tape₁ : List NovaROAns} {numSteps₀ numSteps₁ : Nat}
    {z0₀ z0₁ : Vector VestaFp arity} {p₀ p₁ : CompressedSNARK arity}
    {stP₀ stP₁ stV₀ stV₁ : DetROState NovaROSpec.Domain NovaROAns NovaROSpec}
    {logV₀ logV₁ : Array NovaROSpec.Domain}
    {d₀ d₁ : DecodedBoundary} {ds₀ ds₁ : DecodedBoundarySamples}
    (htr₀ : PureBoundaryTrace pp detProver tape₀ numSteps₀ z0₀ p₀ stP₀ stV₀ logV₀ d₀ ds₀)
    (htr₁ : PureBoundaryTrace pp detProver tape₁ numSteps₁ z0₁ p₁ stP₁ stV₁ logV₁ d₁ ds₁)
    {s : Nat} (hAgree : ∀ i < s, tape₁[i]?.getD default = tape₀[i]?.getD default)
    (rounds idx : Nat) (hidx : idx < rounds) (lbl : String) (hl : lbl.toUTF8.size < 32) (hRounds : rounds < 200)
    (base₀ base₁ : Nat) (hb₀Lt : base₀ < stV₀.2.2.size) (hb₁Lt : base₁ < stV₁.2.2.size)
    (slots₀ slots₁ : List Nat) (hLen₀ : slots₀.length = rounds) (hLen₁ : slots₁.length = rounds)
    (hPw₀ : (base₀ :: slots₀).Pairwise (· < ·)) (hPw₁ : (base₁ :: slots₁).Pairwise (· < ·))
    (payload₀ payload₁ : Nat → Array Scalar)
    (hPaySz : ∀ j < rounds, (payload₀ j).size < UInt64.size ∧ (payload₁ j).size < UInt64.size)
    (hQ₀ : ∀ j (hj : j < rounds),
      let prev := if _h0 : j = 0 then base₀ else slots₀[j - 1]'(by rw [hLen₀]; omega)
      let seed := (stV₀.2.2.toList[prev]?.getD default).1
      stV₀.2.1 (Sum.inl (spScSeg br seed (Sumcheck.roundLabel lbl j) (payload₀ j)).encodeBytes) =
          some (slots₀[j]'(by rw [hLen₀]; exact hj)) ∧
        slots₀[j]'(by rw [hLen₀]; exact hj) < stV₀.2.2.size)
    (hQ₁ : ∀ j (hj : j < rounds),
      let prev := if _h0 : j = 0 then base₁ else slots₁[j - 1]'(by rw [hLen₁]; omega)
      let seed := (stV₁.2.2.toList[prev]?.getD default).1
      stV₁.2.1 (Sum.inl (spScSeg br seed (Sumcheck.roundLabel lbl j) (payload₁ j)).encodeBytes) =
          some (slots₁[j]'(by rw [hLen₁]; exact hj)) ∧
        slots₁[j]'(by rw [hLen₁]; exact hj) < stV₁.2.2.size)
    (hSlotEq : slots₀[idx]'(by rw [hLen₀]; exact hidx) = slots₁[idx]'(by rw [hLen₁]; exact hidx))
    (hSlotLe : slots₁[idx]'(by rw [hLen₁]; exact hidx) ≤ s) :
    (∀ j (hj : j ≤ idx), slots₀[j]'(by rw [hLen₀]; omega) = slots₁[j]'(by rw [hLen₁]; omega) ∧
      payload₀ j = payload₁ j) ∧
    base₀ = base₁ ∧ base₁ ≤ s := by
  have hL0 : (slots₀.take (idx + 1)).length = idx + 1 := by simp [List.length_take, hLen₀]; omega
  have hL1 : (slots₁.take (idx + 1)).length = idx + 1 := by simp [List.length_take, hLen₁]; omega
  have hPwT0 : (base₀ :: slots₀.take (idx + 1)).Pairwise (· < ·) :=
    hPw₀.sublist (List.Sublist.cons_cons base₀ (List.take_sublist _ _))
  have hPwT1 : (base₁ :: slots₁.take (idx + 1)).Pairwise (· < ·) :=
    hPw₁.sublist (List.Sublist.cons_cons base₁ (List.take_sublist _ _))
  have hLast0 : (slots₀.take (idx + 1)).getLast? = some (slots₀[idx]'(by rw [hLen₀]; exact hidx)) := by
    rw [List.getLast?_eq_getElem?, hL0]; simp [List.getElem?_take_of_lt (Nat.lt_succ_self idx), List.getElem?_eq_getElem (by rw [hLen₀]; exact hidx)]
  have hLast1 : (slots₁.take (idx + 1)).getLast? = some (slots₁[idx]'(by rw [hLen₁]; exact hidx)) := by
    rw [List.getLast?_eq_getElem?, hL1]; simp [List.getElem?_take_of_lt (Nat.lt_succ_self idx), List.getElem?_eq_getElem (by rw [hLen₁]; exact hidx)]
  obtain ⟨hTkEq, hPayEq, hBaseEq, hBaseLe⟩ := spartanSumcheckChain_back hArrInj htr₀ htr₁ hAgree
    (idx + 1) lbl hl (by omega) base₀ base₁ hb₀Lt hb₁Lt
    (slots₀.take (idx + 1)) (slots₁.take (idx + 1)) hL0 hL1 hPwT0 hPwT1
    payload₀ payload₁ (fun j hj => hPaySz j (by omega))
    (fun j hj => by
      have h := hQ₀ j (by omega)
      dsimp only at h ⊢
      by_cases hj0 : j = 0
      · simp only [hj0, ↓reduceDIte] at h ⊢; simpa [List.getElem_take] using h
      · simp only [hj0, ↓reduceDIte] at h ⊢; simpa [List.getElem_take] using h)
    (fun j hj => by
      have h := hQ₁ j (by omega)
      dsimp only at h ⊢
      by_cases hj0 : j = 0
      · simp only [hj0, ↓reduceDIte] at h ⊢; simpa [List.getElem_take] using h
      · simp only [hj0, ↓reduceDIte] at h ⊢; simpa [List.getElem_take] using h)
    (by rw [hLast0, hLast1]; exact hSlotEq)
    (by rw [hLast1]; exact hSlotLe)
  refine ⟨fun j hj => ⟨?_, hPayEq j (by omega)⟩, hBaseEq, hBaseLe⟩
  have hGet := congrArg (fun l : List Nat => l[j]?) hTkEq
  rw [List.getElem?_take_of_lt (by omega : j < idx + 1), List.getElem?_take_of_lt (by omega : j < idx + 1),
    List.getElem?_eq_getElem (by rw [hLen₀]; omega),
    List.getElem?_eq_getElem (by rw [hLen₁]; omega)] at hGet
  exact Option.some.inj hGet

private lemma uniPolyDeg3_eq_of_arr {F : Type} (p q : UniPolyDeg3 F)
    (h : #[p.c0, p.c2, p.c3] = #[q.c0, q.c2, q.c3]) : p = q := by
  cases p; cases q
  have hL := congrArg Array.toList h
  simp only [List.cons.injEq, and_true] at hL
  rcases hL with ⟨rfl, rfl, rfl⟩; rfl

private lemma uniPolyDeg2_eq_of_arr {F : Type} (p q : UniPolyDeg2 F)
    (h : #[p.c0, p.c2] = #[q.c0, q.c2]) : p = q := by
  cases p; cases q
  have hL := congrArg Array.toList h
  simp only [List.cons.injEq, and_true] at hL
  rcases hL with ⟨rfl, rfl⟩; rfl

lemma spartan_back_stages123_all {Affine Jacobian Scalar CK Inst : Type} [PrimeField Scalar]
    {ops : SpartanOps Affine Jacobian Scalar CK Inst} {trOps : ROTranscriptOps Scalar Affine}
    {br : ROTrItemBridge Scalar Affine trOps}
    (hCurve : ∀ p, ops.ipaOps.affineIsOnCurve p = true → br.isOnCurve p = true)
    (hPtInj : ∀ l p₁ p₂, br.mkPoint l p₁ = br.mkPoint l p₂ → p₁ = p₂)
    (hArrInj : ∀ l xs₁ xs₂, br.mkScalarArray l xs₁ = br.mkScalarArray l xs₂ → xs₁ = xs₂)
    (hScInj : ∀ l x₁ x₂, br.mkScalar l x₁ = br.mkScalar l x₂ → x₁ = x₂)
    {arity : Nat} {UserH : Type} {pp : PublicParams arity UserH}
    {detProver : OracleComp NovaROSpec (Nat × Vector VestaFp arity × CompressedSNARK arity)}
    {tape₀ tape₁ : List NovaROAns} {numSteps₀ numSteps₁ : Nat}
    {z0₀ z0₁ : Vector VestaFp arity} {p₀ p₁ : CompressedSNARK arity}
    {stP₀ stP₁ stV₀ stV₁ : DetROState NovaROSpec.Domain NovaROAns NovaROSpec}
    {logV₀ logV₁ : Array NovaROSpec.Domain}
    {d₀ d₁ : DecodedBoundary} {ds₀ ds₁ : DecodedBoundarySamples}
    (htr₀ : PureBoundaryTrace pp detProver tape₀ numSteps₀ z0₀ p₀ stP₀ stV₀ logV₀ d₀ ds₀)
    (htr₁ : PureBoundaryTrace pp detProver tape₁ numSteps₁ z0₁ p₁ stP₁ stV₁ logV₁ d₁ ds₁)
    {deriveU? : Option Affine} {ckH : CK → Affine}
    {commitChecked : CK → Array Scalar → Except String Jacobian}
    {shape : R1CSShape Scalar} {ck : CK} {rnSlot₀ rnSlot₁ : Nat}
    (hrn₀ : rnSlot₀ < stV₀.2.2.size) (hrn₁ : rnSlot₁ < stV₁.2.2.size)
    {U₀ U₁ : Inst} {proof₀ proof₁ : RelaxedR1CSSNARK Affine Scalar}
    {log₀₀ log₀₁ logEnd₀ logEnd₁ : Array NovaROSpec.Domain}
    {sp₀ sp₁ : DecodedSpartan Scalar}
    (hrn₀LtTau : rnSlot₀ < sp₀.tauSlot) (hrn₁LtTau : rnSlot₁ < sp₁.tauSlot)
    (hSp₀ : PureSpartanRunSpec ops trOps deriveU? ckH commitChecked shape ck
      { buf := transcriptRatchetDomainTag.toUTF8 ++ (stV₀.2.2.toList[rnSlot₀]?.getD default).1.toByteArray }
      U₀ proof₀ stV₀ logV₀ log₀₀ logEnd₀ sp₀)
    (hSp₁ : PureSpartanRunSpec ops trOps deriveU? ckH commitChecked shape ck
      { buf := transcriptRatchetDomainTag.toUTF8 ++ (stV₁.2.2.toList[rnSlot₁]?.getD default).1.toByteArray }
      U₁ proof₁ stV₁ logV₁ log₀₁ logEnd₁ sp₁)
    (hPw₀ : (spartanRatchetChain sp₀).Pairwise (· < ·))
    (hPw₁ : (spartanRatchetChain sp₁).Pairwise (· < ·))
    {s : Nat} (hAgree : ∀ i < s, tape₁[i]?.getD default = tape₀[i]?.getD default) :
    let sameU := ops.instCommW U₀ = ops.instCommW U₁ ∧ ops.instCommE U₀ = ops.instCommE U₁ ∧
      ops.instU U₀ = ops.instU U₁ ∧ ops.instX U₀ = ops.instX U₁
    -- 1. rX[idx] prefix:
    (∀ idx (hidx : idx < shape.numRoundsX),
      sp₀.rXSlots[idx]'(by rw [hSp₀.rXSlots_len]; exact hidx) = sp₁.rXSlots[idx]'(by rw [hSp₁.rXSlots_len]; exact hidx) →
      sp₁.rXSlots[idx]'(by rw [hSp₁.rXSlots_len]; exact hidx) ≤ s →
      sameU ∧ sp₀.tauSlot = sp₁.tauSlot ∧
      ∀ j (hj : j ≤ idx),
        sp₀.rXSlots[j]'(by rw [hSp₀.rXSlots_len]; omega) = sp₁.rXSlots[j]'(by rw [hSp₁.rXSlots_len]; omega) ∧
        proof₀.outerProof.polys[j]'(by rw [hSp₀.outerPolys_sz]; omega) =
          proof₁.outerProof.polys[j]'(by rw [hSp₁.outerPolys_sz]; omega)) ∧
    -- 2. rIn:
    (sp₀.rInSlot = sp₁.rInSlot → sp₁.rInSlot ≤ s →
      sameU ∧ sp₀.tauSlot = sp₁.tauSlot ∧ sp₀.rXSlots = sp₁.rXSlots ∧
      proof₀.outerProof = proof₁.outerProof ∧
      proof₀.vA = proof₁.vA ∧ proof₀.vB = proof₁.vB ∧ proof₀.vC = proof₁.vC ∧ proof₀.vE = proof₁.vE) ∧
    -- 3. rY[idx] prefix:
    (∀ idx (hidx : idx < shape.numRoundsY),
      sp₀.rYSlots[idx]'(by rw [hSp₀.rYSlots_len]; exact hidx) = sp₁.rYSlots[idx]'(by rw [hSp₁.rYSlots_len]; exact hidx) →
      sp₁.rYSlots[idx]'(by rw [hSp₁.rYSlots_len]; exact hidx) ≤ s →
      sameU ∧ sp₀.tauSlot = sp₁.tauSlot ∧ sp₀.rXSlots = sp₁.rXSlots ∧ sp₀.rInSlot = sp₁.rInSlot ∧
      proof₀.vA = proof₁.vA ∧ proof₀.vB = proof₁.vB ∧ proof₀.vC = proof₁.vC ∧ proof₀.vE = proof₁.vE ∧
      ∀ j (hj : j ≤ idx),
        sp₀.rYSlots[j]'(by rw [hSp₀.rYSlots_len]; omega) = sp₁.rYSlots[j]'(by rw [hSp₁.rYSlots_len]; omega) ∧
        proof₀.innerProof.polys[j]'(by rw [hSp₀.innerPolys_sz]; omega) =
          proof₁.innerProof.polys[j]'(by rw [hSp₁.innerPolys_sz]; omega)) ∧
    -- 4. beta:
    (sp₀.betaSlot = sp₁.betaSlot → sp₁.betaSlot ≤ s →
      sameU ∧ sp₀.tauSlot = sp₁.tauSlot ∧ sp₀.rXSlots = sp₁.rXSlots ∧ sp₀.rInSlot = sp₁.rInSlot ∧
      sp₀.rYSlots = sp₁.rYSlots ∧ proof₀.innerProof = proof₁.innerProof ∧
      proof₀.vA = proof₁.vA ∧ proof₀.vB = proof₁.vB ∧ proof₀.vC = proof₁.vC ∧
      proof₀.vE = proof₁.vE ∧ proof₀.vW = proof₁.vW) ∧
    -- 5. rU[idx] prefix:
    (∀ idx (hidx : idx < shape.numRoundsK),
      sp₀.rUSlots[idx]'(by rw [hSp₀.rUSlots_len]; exact hidx) = sp₁.rUSlots[idx]'(by rw [hSp₁.rUSlots_len]; exact hidx) →
      sp₁.rUSlots[idx]'(by rw [hSp₁.rUSlots_len]; exact hidx) ≤ s →
      sameU ∧ sp₀.tauSlot = sp₁.tauSlot ∧ sp₀.rXSlots = sp₁.rXSlots ∧ sp₀.rInSlot = sp₁.rInSlot ∧
      sp₀.rYSlots = sp₁.rYSlots ∧ sp₀.betaSlot = sp₁.betaSlot ∧
      proof₀.vE = proof₁.vE ∧ proof₀.vW = proof₁.vW ∧
      ∀ j (hj : j ≤ idx),
        sp₀.rUSlots[j]'(by rw [hSp₀.rUSlots_len]; omega) = sp₁.rUSlots[j]'(by rw [hSp₁.rUSlots_len]; omega) ∧
        proof₀.batchProof.polys[j]'(by rw [hSp₀.batchPolys_sz]; omega) =
          proof₁.batchProof.polys[j]'(by rw [hSp₁.batchPolys_sz]; omega)) ∧
    -- 6. alpha (includes rUSlots = rUSlots!):
    (sp₀.alphaSlot = sp₁.alphaSlot → sp₁.alphaSlot ≤ s →
      sameU ∧ sp₀.tauSlot = sp₁.tauSlot ∧ sp₀.rXSlots = sp₁.rXSlots ∧ sp₀.rInSlot = sp₁.rInSlot ∧
      sp₀.rYSlots = sp₁.rYSlots ∧ sp₀.betaSlot = sp₁.betaSlot ∧ sp₀.rUSlots = sp₁.rUSlots ∧
      proof₀.wU = proof₁.wU ∧ proof₀.eU = proof₁.eU) := by
  have hPrefix := pureBoundaryTrace_agree_prefix htr₀ htr₁ s hAgree
  have hShapes := r1csShape_rounds_lt_200 shape hSp₀.shapeWf
  have hS123₀ := spartanPairwise_stages123 hPw₀
  have hS123₁ := spartanPairwise_stages123 hPw₁
  have hTau := (pureSpartan_chain_stages123 hCurve hPtInj hArrInj hScInj htr₀ htr₁
    hrn₀ hrn₁ hrn₀LtTau hrn₁LtTau hSp₀ hSp₁ hPw₀ hPw₁ hAgree).2
  -- Helper queries for outer / inner / batch sumchecks:
  have hQRX₀ : ∀ j (hj : j < shape.numRoundsX),
      let prev := if h0 : j = 0 then sp₀.tauSlot else sp₀.rXSlots[j - 1]'(by rw [hSp₀.rXSlots_len]; omega)
      let seed := (stV₀.2.2.toList[prev]?.getD default).1
      stV₀.2.1 (Sum.inl (spScSeg br seed (Sumcheck.roundLabel "outer" j)
          #[(proof₀.outerProof.polys[j]'(by rw [hSp₀.outerPolys_sz]; exact hj)).c0,
            (proof₀.outerProof.polys[j]'(by rw [hSp₀.outerPolys_sz]; exact hj)).c2,
            (proof₀.outerProof.polys[j]'(by rw [hSp₀.outerPolys_sz]; exact hj)).c3]).encodeBytes) =
          some (sp₀.rXSlots[j]'(by rw [hSp₀.rXSlots_len]; exact hj)) ∧
        sp₀.rXSlots[j]'(by rw [hSp₀.rXSlots_len]; exact hj) < stV₀.2.2.size := by
    intro j hj; have hQ := hSp₀.q_rX j hj; dsimp only at hQ ⊢; rw [br.hScalarArray] at hQ
    cases j with
    | zero =>
      have hEnc := transcriptSegment_encode_ratcheted (stV₀.2.2.toList[sp₀.tauSlot]?.getD default).1
        [br.mkScalarArray (Sumcheck.roundLabel "outer" 0)
          #[(proof₀.outerProof.polys[0]'(by rw [hSp₀.outerPolys_sz]; exact hj)).c0,
            (proof₀.outerProof.polys[0]'(by rw [hSp₀.outerPolys_sz]; exact hj)).c2,
            (proof₀.outerProof.polys[0]'(by rw [hSp₀.outerPolys_sz]; exact hj)).c3]] (Sumcheck.roundLabel "outer" 0)
      dsimp only [spScSeg]; simp only [↓reduceDIte, hEnc]; simpa using hQ
    | succ m =>
      have hEnc := transcriptSegment_encode_ratcheted
        (stV₀.2.2.toList[sp₀.rXSlots[m]'(by rw [hSp₀.rXSlots_len]; omega)]?.getD default).1
        [br.mkScalarArray (Sumcheck.roundLabel "outer" (m + 1))
          #[(proof₀.outerProof.polys[m + 1]'(by rw [hSp₀.outerPolys_sz]; exact hj)).c0,
            (proof₀.outerProof.polys[m + 1]'(by rw [hSp₀.outerPolys_sz]; exact hj)).c2,
            (proof₀.outerProof.polys[m + 1]'(by rw [hSp₀.outerPolys_sz]; exact hj)).c3]] (Sumcheck.roundLabel "outer" (m + 1))
      dsimp only [spScSeg]; simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceDIte, Nat.add_sub_cancel, hEnc]; simpa using hQ
  have hQRX₁ : ∀ j (hj : j < shape.numRoundsX),
      let prev := if h0 : j = 0 then sp₁.tauSlot else sp₁.rXSlots[j - 1]'(by rw [hSp₁.rXSlots_len]; omega)
      let seed := (stV₁.2.2.toList[prev]?.getD default).1
      stV₁.2.1 (Sum.inl (spScSeg br seed (Sumcheck.roundLabel "outer" j)
          #[(proof₁.outerProof.polys[j]'(by rw [hSp₁.outerPolys_sz]; exact hj)).c0,
            (proof₁.outerProof.polys[j]'(by rw [hSp₁.outerPolys_sz]; exact hj)).c2,
            (proof₁.outerProof.polys[j]'(by rw [hSp₁.outerPolys_sz]; exact hj)).c3]).encodeBytes) =
          some (sp₁.rXSlots[j]'(by rw [hSp₁.rXSlots_len]; exact hj)) ∧
        sp₁.rXSlots[j]'(by rw [hSp₁.rXSlots_len]; exact hj) < stV₁.2.2.size := by
    intro j hj; have hQ := hSp₁.q_rX j hj; dsimp only at hQ ⊢; rw [br.hScalarArray] at hQ
    cases j with
    | zero =>
      have hEnc := transcriptSegment_encode_ratcheted (stV₁.2.2.toList[sp₁.tauSlot]?.getD default).1
        [br.mkScalarArray (Sumcheck.roundLabel "outer" 0)
          #[(proof₁.outerProof.polys[0]'(by rw [hSp₁.outerPolys_sz]; exact hj)).c0,
            (proof₁.outerProof.polys[0]'(by rw [hSp₁.outerPolys_sz]; exact hj)).c2,
            (proof₁.outerProof.polys[0]'(by rw [hSp₁.outerPolys_sz]; exact hj)).c3]] (Sumcheck.roundLabel "outer" 0)
      dsimp only [spScSeg]; simp only [↓reduceDIte, hEnc]; simpa using hQ
    | succ m =>
      have hEnc := transcriptSegment_encode_ratcheted
        (stV₁.2.2.toList[sp₁.rXSlots[m]'(by rw [hSp₁.rXSlots_len]; omega)]?.getD default).1
        [br.mkScalarArray (Sumcheck.roundLabel "outer" (m + 1))
          #[(proof₁.outerProof.polys[m + 1]'(by rw [hSp₁.outerPolys_sz]; exact hj)).c0,
            (proof₁.outerProof.polys[m + 1]'(by rw [hSp₁.outerPolys_sz]; exact hj)).c2,
            (proof₁.outerProof.polys[m + 1]'(by rw [hSp₁.outerPolys_sz]; exact hj)).c3]] (Sumcheck.roundLabel "outer" (m + 1))
      dsimp only [spScSeg]; simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceDIte, Nat.add_sub_cancel, hEnc]; simpa using hQ
  have hQRY₀ : ∀ j (hj : j < shape.numRoundsY),
      let prev := if h0 : j = 0 then sp₀.rInSlot else sp₀.rYSlots[j - 1]'(by rw [hSp₀.rYSlots_len]; omega)
      let seed := (stV₀.2.2.toList[prev]?.getD default).1
      stV₀.2.1 (Sum.inl (spScSeg br seed (Sumcheck.roundLabel "inner" j)
          #[(proof₀.innerProof.polys[j]'(by rw [hSp₀.innerPolys_sz]; exact hj)).c0,
            (proof₀.innerProof.polys[j]'(by rw [hSp₀.innerPolys_sz]; exact hj)).c2]).encodeBytes) =
          some (sp₀.rYSlots[j]'(by rw [hSp₀.rYSlots_len]; exact hj)) ∧
        sp₀.rYSlots[j]'(by rw [hSp₀.rYSlots_len]; exact hj) < stV₀.2.2.size := by
    intro j hj; have hQ := hSp₀.q_rY j hj; dsimp only at hQ ⊢; rw [br.hScalarArray] at hQ
    cases j with
    | zero =>
      have hEnc := transcriptSegment_encode_ratcheted (stV₀.2.2.toList[sp₀.rInSlot]?.getD default).1
        [br.mkScalarArray (Sumcheck.roundLabel "inner" 0)
          #[(proof₀.innerProof.polys[0]'(by rw [hSp₀.innerPolys_sz]; exact hj)).c0,
            (proof₀.innerProof.polys[0]'(by rw [hSp₀.innerPolys_sz]; exact hj)).c2]] (Sumcheck.roundLabel "inner" 0)
      dsimp only [spScSeg]; simp only [↓reduceDIte, hEnc]; simpa using hQ
    | succ m =>
      have hEnc := transcriptSegment_encode_ratcheted
        (stV₀.2.2.toList[sp₀.rYSlots[m]'(by rw [hSp₀.rYSlots_len]; omega)]?.getD default).1
        [br.mkScalarArray (Sumcheck.roundLabel "inner" (m + 1))
          #[(proof₀.innerProof.polys[m + 1]'(by rw [hSp₀.innerPolys_sz]; exact hj)).c0,
            (proof₀.innerProof.polys[m + 1]'(by rw [hSp₀.innerPolys_sz]; exact hj)).c2]] (Sumcheck.roundLabel "inner" (m + 1))
      dsimp only [spScSeg]; simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceDIte, Nat.add_sub_cancel, hEnc]; simpa using hQ
  have hQRY₁ : ∀ j (hj : j < shape.numRoundsY),
      let prev := if h0 : j = 0 then sp₁.rInSlot else sp₁.rYSlots[j - 1]'(by rw [hSp₁.rYSlots_len]; omega)
      let seed := (stV₁.2.2.toList[prev]?.getD default).1
      stV₁.2.1 (Sum.inl (spScSeg br seed (Sumcheck.roundLabel "inner" j)
          #[(proof₁.innerProof.polys[j]'(by rw [hSp₁.innerPolys_sz]; exact hj)).c0,
            (proof₁.innerProof.polys[j]'(by rw [hSp₁.innerPolys_sz]; exact hj)).c2]).encodeBytes) =
          some (sp₁.rYSlots[j]'(by rw [hSp₁.rYSlots_len]; exact hj)) ∧
        sp₁.rYSlots[j]'(by rw [hSp₁.rYSlots_len]; exact hj) < stV₁.2.2.size := by
    intro j hj; have hQ := hSp₁.q_rY j hj; dsimp only at hQ ⊢; rw [br.hScalarArray] at hQ
    cases j with
    | zero =>
      have hEnc := transcriptSegment_encode_ratcheted (stV₁.2.2.toList[sp₁.rInSlot]?.getD default).1
        [br.mkScalarArray (Sumcheck.roundLabel "inner" 0)
          #[(proof₁.innerProof.polys[0]'(by rw [hSp₁.innerPolys_sz]; exact hj)).c0,
            (proof₁.innerProof.polys[0]'(by rw [hSp₁.innerPolys_sz]; exact hj)).c2]] (Sumcheck.roundLabel "inner" 0)
      dsimp only [spScSeg]; simp only [↓reduceDIte, hEnc]; simpa using hQ
    | succ m =>
      have hEnc := transcriptSegment_encode_ratcheted
        (stV₁.2.2.toList[sp₁.rYSlots[m]'(by rw [hSp₁.rYSlots_len]; omega)]?.getD default).1
        [br.mkScalarArray (Sumcheck.roundLabel "inner" (m + 1))
          #[(proof₁.innerProof.polys[m + 1]'(by rw [hSp₁.innerPolys_sz]; exact hj)).c0,
            (proof₁.innerProof.polys[m + 1]'(by rw [hSp₁.innerPolys_sz]; exact hj)).c2]] (Sumcheck.roundLabel "inner" (m + 1))
      dsimp only [spScSeg]; simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceDIte, Nat.add_sub_cancel, hEnc]; simpa using hQ
  have hQRU₀ : ∀ j (hj : j < shape.numRoundsK),
      let prev := if h0 : j = 0 then sp₀.betaSlot else sp₀.rUSlots[j - 1]'(by rw [hSp₀.rUSlots_len]; omega)
      let seed := (stV₀.2.2.toList[prev]?.getD default).1
      stV₀.2.1 (Sum.inl (spScSeg br seed (Sumcheck.roundLabel "batch" j)
          #[(proof₀.batchProof.polys[j]'(by rw [hSp₀.batchPolys_sz]; exact hj)).c0,
            (proof₀.batchProof.polys[j]'(by rw [hSp₀.batchPolys_sz]; exact hj)).c2]).encodeBytes) =
          some (sp₀.rUSlots[j]'(by rw [hSp₀.rUSlots_len]; exact hj)) ∧
        sp₀.rUSlots[j]'(by rw [hSp₀.rUSlots_len]; exact hj) < stV₀.2.2.size := by
    intro j hj; have hQ := hSp₀.q_rU j hj; dsimp only at hQ ⊢; rw [br.hScalarArray] at hQ
    cases j with
    | zero =>
      have hEnc := transcriptSegment_encode_ratcheted (stV₀.2.2.toList[sp₀.betaSlot]?.getD default).1
        [br.mkScalarArray (Sumcheck.roundLabel "batch" 0)
          #[(proof₀.batchProof.polys[0]'(by rw [hSp₀.batchPolys_sz]; exact hj)).c0,
            (proof₀.batchProof.polys[0]'(by rw [hSp₀.batchPolys_sz]; exact hj)).c2]] (Sumcheck.roundLabel "batch" 0)
      dsimp only [spScSeg]; simp only [↓reduceDIte, hEnc]; simpa using hQ
    | succ m =>
      have hEnc := transcriptSegment_encode_ratcheted
        (stV₀.2.2.toList[sp₀.rUSlots[m]'(by rw [hSp₀.rUSlots_len]; omega)]?.getD default).1
        [br.mkScalarArray (Sumcheck.roundLabel "batch" (m + 1))
          #[(proof₀.batchProof.polys[m + 1]'(by rw [hSp₀.batchPolys_sz]; exact hj)).c0,
            (proof₀.batchProof.polys[m + 1]'(by rw [hSp₀.batchPolys_sz]; exact hj)).c2]] (Sumcheck.roundLabel "batch" (m + 1))
      dsimp only [spScSeg]; simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceDIte, Nat.add_sub_cancel, hEnc]; simpa using hQ
  have hQRU₁ : ∀ j (hj : j < shape.numRoundsK),
      let prev := if h0 : j = 0 then sp₁.betaSlot else sp₁.rUSlots[j - 1]'(by rw [hSp₁.rUSlots_len]; omega)
      let seed := (stV₁.2.2.toList[prev]?.getD default).1
      stV₁.2.1 (Sum.inl (spScSeg br seed (Sumcheck.roundLabel "batch" j)
          #[(proof₁.batchProof.polys[j]'(by rw [hSp₁.batchPolys_sz]; exact hj)).c0,
            (proof₁.batchProof.polys[j]'(by rw [hSp₁.batchPolys_sz]; exact hj)).c2]).encodeBytes) =
          some (sp₁.rUSlots[j]'(by rw [hSp₁.rUSlots_len]; exact hj)) ∧
        sp₁.rUSlots[j]'(by rw [hSp₁.rUSlots_len]; exact hj) < stV₁.2.2.size := by
    intro j hj; have hQ := hSp₁.q_rU j hj; dsimp only at hQ ⊢; rw [br.hScalarArray] at hQ
    cases j with
    | zero =>
      have hEnc := transcriptSegment_encode_ratcheted (stV₁.2.2.toList[sp₁.betaSlot]?.getD default).1
        [br.mkScalarArray (Sumcheck.roundLabel "batch" 0)
          #[(proof₁.batchProof.polys[0]'(by rw [hSp₁.batchPolys_sz]; exact hj)).c0,
            (proof₁.batchProof.polys[0]'(by rw [hSp₁.batchPolys_sz]; exact hj)).c2]] (Sumcheck.roundLabel "batch" 0)
      dsimp only [spScSeg]; simp only [↓reduceDIte, hEnc]; simpa using hQ
    | succ m =>
      have hEnc := transcriptSegment_encode_ratcheted
        (stV₁.2.2.toList[sp₁.rUSlots[m]'(by rw [hSp₁.rUSlots_len]; omega)]?.getD default).1
        [br.mkScalarArray (Sumcheck.roundLabel "batch" (m + 1))
          #[(proof₁.batchProof.polys[m + 1]'(by rw [hSp₁.batchPolys_sz]; exact hj)).c0,
            (proof₁.batchProof.polys[m + 1]'(by rw [hSp₁.batchPolys_sz]; exact hj)).c2]] (Sumcheck.roundLabel "batch" (m + 1))
      dsimp only [spScSeg]; simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceDIte, Nat.add_sub_cancel, hEnc]; simpa using hQ
  -- 1. rX[idx] prefix:
  have h1 : ∀ idx (hidx : idx < shape.numRoundsX),
      sp₀.rXSlots[idx]'(by rw [hSp₀.rXSlots_len]; exact hidx) = sp₁.rXSlots[idx]'(by rw [hSp₁.rXSlots_len]; exact hidx) →
      sp₁.rXSlots[idx]'(by rw [hSp₁.rXSlots_len]; exact hidx) ≤ s →
      (ops.instCommW U₀ = ops.instCommW U₁ ∧ ops.instCommE U₀ = ops.instCommE U₁ ∧
        ops.instU U₀ = ops.instU U₁ ∧ ops.instX U₀ = ops.instX U₁) ∧
      sp₀.tauSlot = sp₁.tauSlot ∧
      ∀ j (hj : j ≤ idx),
        sp₀.rXSlots[j]'(by rw [hSp₀.rXSlots_len]; omega) = sp₁.rXSlots[j]'(by rw [hSp₁.rXSlots_len]; omega) ∧
        proof₀.outerProof.polys[j]'(by rw [hSp₀.outerPolys_sz]; omega) =
          proof₁.outerProof.polys[j]'(by rw [hSp₁.outerPolys_sz]; omega) := by
    intro idx hidx hEq hLe
    obtain ⟨hPre, hTauEq, hTauLe⟩ := spartanSumcheckChain_back_prefix hArrInj htr₀ htr₁ hAgree
      shape.numRoundsX idx hidx "outer" (by decide) hShapes.1
      sp₀.tauSlot sp₁.tauSlot hSp₀.tauSlot_lt hSp₁.tauSlot_lt
      sp₀.rXSlots sp₁.rXSlots hSp₀.rXSlots_len hSp₁.rXSlots_len hS123₀.1 hS123₁.1
      (fun j => if h : j < shape.numRoundsX then
        #[(proof₀.outerProof.polys[j]'(by rw [hSp₀.outerPolys_sz]; exact h)).c0,
          (proof₀.outerProof.polys[j]'(by rw [hSp₀.outerPolys_sz]; exact h)).c2,
          (proof₀.outerProof.polys[j]'(by rw [hSp₀.outerPolys_sz]; exact h)).c3] else #[])
      (fun j => if h : j < shape.numRoundsX then
        #[(proof₁.outerProof.polys[j]'(by rw [hSp₁.outerPolys_sz]; exact h)).c0,
          (proof₁.outerProof.polys[j]'(by rw [hSp₁.outerPolys_sz]; exact h)).c2,
          (proof₁.outerProof.polys[j]'(by rw [hSp₁.outerPolys_sz]; exact h)).c3] else #[])
      (fun j hj => by simp only [hj, ↓reduceDIte]; exact ⟨by simp; decide, by simp; decide⟩)
      (fun j hj => by simp only [hj, ↓reduceDIte]; exact hQRX₀ j hj)
      (fun j hj => by simp only [hj, ↓reduceDIte]; exact hQRX₁ j hj)
      hEq hLe
    obtain ⟨hCW, hCE, hU, hX, _, _⟩ := hTau hTauEq hTauLe
    refine ⟨⟨hCW, hCE, hU, hX⟩, hTauEq, fun j hj => ⟨(hPre j hj).1, ?_⟩⟩
    have hjX : j < shape.numRoundsX := by omega
    have hP := (hPre j hj).2; simp only [hjX, ↓reduceDIte] at hP
    exact uniPolyDeg3_eq_of_arr _ _ hP
  -- 2. rIn:
  have h2 : sp₀.rInSlot = sp₁.rInSlot → sp₁.rInSlot ≤ s →
      (ops.instCommW U₀ = ops.instCommW U₁ ∧ ops.instCommE U₀ = ops.instCommE U₁ ∧
        ops.instU U₀ = ops.instU U₁ ∧ ops.instX U₀ = ops.instX U₁) ∧
      sp₀.tauSlot = sp₁.tauSlot ∧ sp₀.rXSlots = sp₁.rXSlots ∧
      proof₀.outerProof = proof₁.outerProof ∧
      proof₀.vA = proof₁.vA ∧ proof₀.vB = proof₁.vB ∧ proof₀.vC = proof₁.vC ∧ proof₀.vE = proof₁.vE := by
    intro hEq hLe
    have hQ0 := (spRInSeg_wf_and_q br hSp₀).2
    have hQ1 := (spRInSeg_wf_and_q br hSp₁).2
    rw [hEq] at hQ0
    have hDom := hPrefix.2.2 _ _ sp₁.rInSlot hLe hQ0 hQ1
    injection hDom with hBytes
    have hSeg := encodeBytes_eq_of_wellFormed_segment (spRInSeg_wf_and_q br hSp₀).1
      (spRInSeg_wf_and_q br hSp₁).1 hBytes
    have hHdr := congrArg TranscriptSegment.header hSeg
    have hIts := congrArg TranscriptSegment.items hSeg
    dsimp only [spRInSeg] at hHdr hIts
    injection hHdr with hSeed
    simp only [List.cons.injEq] at hIts
    have hArr := hArrInj _ _ _ hIts.1
    have hvA : proof₀.vA = proof₁.vA := by simpa [Array.getD] using congrArg (fun a : Array Scalar => a.getD 0 0) hArr
    have hvB : proof₀.vB = proof₁.vB := by simpa [Array.getD] using congrArg (fun a : Array Scalar => a.getD 1 0) hArr
    have hvC : proof₀.vC = proof₁.vC := by simpa [Array.getD] using congrArg (fun a : Array Scalar => a.getD 2 0) hArr
    have hvE : proof₀.vE = proof₁.vE := by simpa [Array.getD] using congrArg (fun a : Array Scalar => a.getD 3 0) hArr
    have hPrevLt : (match sp₀.rXSlots.getLast? with | none => sp₀.tauSlot | some b => b) < s := by
      cases hL : sp₀.rXSlots.getLast? <;> dsimp only
      · have := hS123₀.2.1 sp₀.tauSlot (by simp); omega
      · rename_i b; have := hS123₀.2.1 b (by simp [List.mem_of_getLast? hL]); omega
    have hPrev0Sz : (match sp₀.rXSlots.getLast? with | none => sp₀.tauSlot | some b => b) < stV₀.2.2.size := by
      cases hL : sp₀.rXSlots.getLast? <;> dsimp only
      · exact hSp₀.tauSlot_lt
      · rename_i b; rcases List.mem_iff_getElem.mp (List.mem_of_getLast? hL) with ⟨i, hi, rfl⟩
        exact (hSp₀.q_rX i (by rw [← hSp₀.rXSlots_len]; exact hi)).2
    have hPrev1Sz : (match sp₁.rXSlots.getLast? with | none => sp₁.tauSlot | some b => b) < stV₁.2.2.size := by
      cases hL : sp₁.rXSlots.getLast? <;> dsimp only
      · exact hSp₁.tauSlot_lt
      · rename_i b; rcases List.mem_iff_getElem.mp (List.mem_of_getLast? hL) with ⟨i, hi, rfl⟩
        exact (hSp₁.q_rX i (by rw [← hSp₁.rXSlots_len]; exact hi)).2
    have hEndEq := (pureBoundary_ratchet_slot_eq htr₀ htr₁ hAgree hPrevLt hPrev0Sz hPrev1Sz hSeed).symm
    have hEndLe : (match sp₁.rXSlots.getLast? with | none => sp₁.tauSlot | some b => b) ≤ s := by
      cases hL : sp₁.rXSlots.getLast? <;> dsimp only
      · have := hS123₁.2.1 sp₁.tauSlot (by simp); omega
      · rename_i b; have := hS123₁.2.1 b (by simp [List.mem_of_getLast? hL]); omega
    obtain ⟨hRXEq, hRXPays, hTauEq, hTauLe⟩ := spartanSumcheckChain_back hArrInj htr₀ htr₁ hAgree
      shape.numRoundsX "outer" (by decide) hShapes.1
      sp₀.tauSlot sp₁.tauSlot hSp₀.tauSlot_lt hSp₁.tauSlot_lt
      sp₀.rXSlots sp₁.rXSlots hSp₀.rXSlots_len hSp₁.rXSlots_len hS123₀.1 hS123₁.1
      (fun j => if h : j < shape.numRoundsX then
        #[(proof₀.outerProof.polys[j]'(by rw [hSp₀.outerPolys_sz]; exact h)).c0,
          (proof₀.outerProof.polys[j]'(by rw [hSp₀.outerPolys_sz]; exact h)).c2,
          (proof₀.outerProof.polys[j]'(by rw [hSp₀.outerPolys_sz]; exact h)).c3] else #[])
      (fun j => if h : j < shape.numRoundsX then
        #[(proof₁.outerProof.polys[j]'(by rw [hSp₁.outerPolys_sz]; exact h)).c0,
          (proof₁.outerProof.polys[j]'(by rw [hSp₁.outerPolys_sz]; exact h)).c2,
          (proof₁.outerProof.polys[j]'(by rw [hSp₁.outerPolys_sz]; exact h)).c3] else #[])
      (fun j hj => by simp only [hj, ↓reduceDIte]; exact ⟨by simp; decide, by simp; decide⟩)
      (fun j hj => by simp only [hj, ↓reduceDIte]; exact hQRX₀ j hj)
      (fun j hj => by simp only [hj, ↓reduceDIte]; exact hQRX₁ j hj)
      hEndEq hEndLe
    have hOuterEq : proof₀.outerProof = proof₁.outerProof := by
      have hPolys : proof₀.outerProof.polys = proof₁.outerProof.polys := by
        refine Array.ext (hSp₀.outerPolys_sz.trans hSp₁.outerPolys_sz.symm) fun j hj _ => ?_
        have hjX : j < shape.numRoundsX := by rw [← hSp₀.outerPolys_sz]; exact hj
        have hP := hRXPays j hjX; simp only [hjX, ↓reduceDIte] at hP
        exact uniPolyDeg3_eq_of_arr _ _ hP
      cases hb0 : proof₀.outerProof; cases hb1 : proof₁.outerProof
      simp only [hb0, hb1] at hPolys; exact congrArg _ hPolys
    obtain ⟨hCW, hCE, hU, hX, _, _⟩ := hTau hTauEq hTauLe
    exact ⟨⟨hCW, hCE, hU, hX⟩, hTauEq, hRXEq, hOuterEq, hvA, hvB, hvC, hvE⟩
  -- 3. rY[idx] prefix:
  have h3 : ∀ idx (hidx : idx < shape.numRoundsY),
      sp₀.rYSlots[idx]'(by rw [hSp₀.rYSlots_len]; exact hidx) = sp₁.rYSlots[idx]'(by rw [hSp₁.rYSlots_len]; exact hidx) →
      sp₁.rYSlots[idx]'(by rw [hSp₁.rYSlots_len]; exact hidx) ≤ s →
      (ops.instCommW U₀ = ops.instCommW U₁ ∧ ops.instCommE U₀ = ops.instCommE U₁ ∧
        ops.instU U₀ = ops.instU U₁ ∧ ops.instX U₀ = ops.instX U₁) ∧
      sp₀.tauSlot = sp₁.tauSlot ∧ sp₀.rXSlots = sp₁.rXSlots ∧ sp₀.rInSlot = sp₁.rInSlot ∧
      proof₀.vA = proof₁.vA ∧ proof₀.vB = proof₁.vB ∧ proof₀.vC = proof₁.vC ∧ proof₀.vE = proof₁.vE ∧
      ∀ j (hj : j ≤ idx),
        sp₀.rYSlots[j]'(by rw [hSp₀.rYSlots_len]; omega) = sp₁.rYSlots[j]'(by rw [hSp₁.rYSlots_len]; omega) ∧
        proof₀.innerProof.polys[j]'(by rw [hSp₀.innerPolys_sz]; omega) =
          proof₁.innerProof.polys[j]'(by rw [hSp₁.innerPolys_sz]; omega) := by
    intro idx hidx hEq hLe
    obtain ⟨hPre, hrInEq, hrInLe⟩ := spartanSumcheckChain_back_prefix hArrInj htr₀ htr₁ hAgree
      shape.numRoundsY idx hidx "inner" (by decide) hShapes.2.1
      sp₀.rInSlot sp₁.rInSlot hSp₀.rInSlot_lt hSp₁.rInSlot_lt
      sp₀.rYSlots sp₁.rYSlots hSp₀.rYSlots_len hSp₁.rYSlots_len hS123₀.2.2.1 hS123₁.2.2.1
      (fun j => if h : j < shape.numRoundsY then
        #[(proof₀.innerProof.polys[j]'(by rw [hSp₀.innerPolys_sz]; exact h)).c0,
          (proof₀.innerProof.polys[j]'(by rw [hSp₀.innerPolys_sz]; exact h)).c2] else #[])
      (fun j => if h : j < shape.numRoundsY then
        #[(proof₁.innerProof.polys[j]'(by rw [hSp₁.innerPolys_sz]; exact h)).c0,
          (proof₁.innerProof.polys[j]'(by rw [hSp₁.innerPolys_sz]; exact h)).c2] else #[])
      (fun j hj => by simp only [hj, ↓reduceDIte]; exact ⟨by simp; decide, by simp; decide⟩)
      (fun j hj => by simp only [hj, ↓reduceDIte]; exact hQRY₀ j hj)
      (fun j hj => by simp only [hj, ↓reduceDIte]; exact hQRY₁ j hj)
      hEq hLe
    obtain ⟨hU, hTauEq, hRXEq, _, hvA, hvB, hvC, hvE⟩ := h2 hrInEq hrInLe
    refine ⟨hU, hTauEq, hRXEq, hrInEq, hvA, hvB, hvC, hvE, fun j hj => ⟨(hPre j hj).1, ?_⟩⟩
    have hjY : j < shape.numRoundsY := by omega
    have hP := (hPre j hj).2; simp only [hjY, ↓reduceDIte] at hP
    exact uniPolyDeg2_eq_of_arr _ _ hP
  -- 4. beta:
  have h4 : sp₀.betaSlot = sp₁.betaSlot → sp₁.betaSlot ≤ s →
      (ops.instCommW U₀ = ops.instCommW U₁ ∧ ops.instCommE U₀ = ops.instCommE U₁ ∧
        ops.instU U₀ = ops.instU U₁ ∧ ops.instX U₀ = ops.instX U₁) ∧
      sp₀.tauSlot = sp₁.tauSlot ∧ sp₀.rXSlots = sp₁.rXSlots ∧ sp₀.rInSlot = sp₁.rInSlot ∧
      sp₀.rYSlots = sp₁.rYSlots ∧ proof₀.innerProof = proof₁.innerProof ∧
      proof₀.vA = proof₁.vA ∧ proof₀.vB = proof₁.vB ∧ proof₀.vC = proof₁.vC ∧
      proof₀.vE = proof₁.vE ∧ proof₀.vW = proof₁.vW := by
    intro hEq hLe
    have hQ0 := (spBetaSeg_wf_and_q br hSp₀).2
    have hQ1 := (spBetaSeg_wf_and_q br hSp₁).2
    rw [hEq] at hQ0
    have hDom := hPrefix.2.2 _ _ sp₁.betaSlot hLe hQ0 hQ1
    injection hDom with hBytes
    have hSeg := encodeBytes_eq_of_wellFormed_segment (spBetaSeg_wf_and_q br hSp₀).1
      (spBetaSeg_wf_and_q br hSp₁).1 hBytes
    have hHdr := congrArg TranscriptSegment.header hSeg
    have hIts := congrArg TranscriptSegment.items hSeg
    dsimp only [spBetaSeg] at hHdr hIts
    injection hHdr with hSeed
    simp only [List.cons.injEq] at hIts
    have hvW : proof₀.vW = proof₁.vW := hScInj _ _ _ hIts.1
    have hPrevLt : (match sp₀.rYSlots.getLast? with | none => sp₀.rInSlot | some b => b) < s := by
      cases hL : sp₀.rYSlots.getLast? <;> dsimp only
      · have := hS123₀.2.2.2.1 sp₀.rInSlot (by simp); omega
      · rename_i b; have := hS123₀.2.2.2.1 b (by simp [List.mem_of_getLast? hL]); omega
    have hPrev0Sz : (match sp₀.rYSlots.getLast? with | none => sp₀.rInSlot | some b => b) < stV₀.2.2.size := by
      cases hL : sp₀.rYSlots.getLast? <;> dsimp only
      · exact hSp₀.rInSlot_lt
      · rename_i b; rcases List.mem_iff_getElem.mp (List.mem_of_getLast? hL) with ⟨i, hi, rfl⟩
        exact (hSp₀.q_rY i (by rw [← hSp₀.rYSlots_len]; exact hi)).2
    have hPrev1Sz : (match sp₁.rYSlots.getLast? with | none => sp₁.rInSlot | some b => b) < stV₁.2.2.size := by
      cases hL : sp₁.rYSlots.getLast? <;> dsimp only
      · exact hSp₁.rInSlot_lt
      · rename_i b; rcases List.mem_iff_getElem.mp (List.mem_of_getLast? hL) with ⟨i, hi, rfl⟩
        exact (hSp₁.q_rY i (by rw [← hSp₁.rYSlots_len]; exact hi)).2
    have hEndEq := (pureBoundary_ratchet_slot_eq htr₀ htr₁ hAgree hPrevLt hPrev0Sz hPrev1Sz hSeed).symm
    have hEndLe : (match sp₁.rYSlots.getLast? with | none => sp₁.rInSlot | some b => b) ≤ s := by
      cases hL : sp₁.rYSlots.getLast? <;> dsimp only
      · have := hS123₁.2.2.2.1 sp₁.rInSlot (by simp); omega
      · rename_i b; have := hS123₁.2.2.2.1 b (by simp [List.mem_of_getLast? hL]); omega
    obtain ⟨hRYEq, hRYPays, hrInEq, hrInLe⟩ := spartanSumcheckChain_back hArrInj htr₀ htr₁ hAgree
      shape.numRoundsY "inner" (by decide) hShapes.2.1
      sp₀.rInSlot sp₁.rInSlot hSp₀.rInSlot_lt hSp₁.rInSlot_lt
      sp₀.rYSlots sp₁.rYSlots hSp₀.rYSlots_len hSp₁.rYSlots_len hS123₀.2.2.1 hS123₁.2.2.1
      (fun j => if h : j < shape.numRoundsY then
        #[(proof₀.innerProof.polys[j]'(by rw [hSp₀.innerPolys_sz]; exact h)).c0,
          (proof₀.innerProof.polys[j]'(by rw [hSp₀.innerPolys_sz]; exact h)).c2] else #[])
      (fun j => if h : j < shape.numRoundsY then
        #[(proof₁.innerProof.polys[j]'(by rw [hSp₁.innerPolys_sz]; exact h)).c0,
          (proof₁.innerProof.polys[j]'(by rw [hSp₁.innerPolys_sz]; exact h)).c2] else #[])
      (fun j hj => by simp only [hj, ↓reduceDIte]; exact ⟨by simp; decide, by simp; decide⟩)
      (fun j hj => by simp only [hj, ↓reduceDIte]; exact hQRY₀ j hj)
      (fun j hj => by simp only [hj, ↓reduceDIte]; exact hQRY₁ j hj)
      hEndEq hEndLe
    have hInnerEq : proof₀.innerProof = proof₁.innerProof := by
      have hPolys : proof₀.innerProof.polys = proof₁.innerProof.polys := by
        refine Array.ext (hSp₀.innerPolys_sz.trans hSp₁.innerPolys_sz.symm) fun j hj _ => ?_
        have hjY : j < shape.numRoundsY := by rw [← hSp₀.innerPolys_sz]; exact hj
        have hP := hRYPays j hjY; simp only [hjY, ↓reduceDIte] at hP
        exact uniPolyDeg2_eq_of_arr _ _ hP
      cases hb0 : proof₀.innerProof; cases hb1 : proof₁.innerProof
      simp only [hb0, hb1] at hPolys; exact congrArg _ hPolys
    obtain ⟨hU, hTauEq, hRXEq, _, hvA, hvB, hvC, hvE⟩ := h2 hrInEq hrInLe
    exact ⟨hU, hTauEq, hRXEq, hrInEq, hRYEq, hInnerEq, hvA, hvB, hvC, hvE, hvW⟩
  -- 5. rU[idx] prefix:
  have h5 : ∀ idx (hidx : idx < shape.numRoundsK),
      sp₀.rUSlots[idx]'(by rw [hSp₀.rUSlots_len]; exact hidx) = sp₁.rUSlots[idx]'(by rw [hSp₁.rUSlots_len]; exact hidx) →
      sp₁.rUSlots[idx]'(by rw [hSp₁.rUSlots_len]; exact hidx) ≤ s →
      (ops.instCommW U₀ = ops.instCommW U₁ ∧ ops.instCommE U₀ = ops.instCommE U₁ ∧
        ops.instU U₀ = ops.instU U₁ ∧ ops.instX U₀ = ops.instX U₁) ∧
      sp₀.tauSlot = sp₁.tauSlot ∧ sp₀.rXSlots = sp₁.rXSlots ∧ sp₀.rInSlot = sp₁.rInSlot ∧
      sp₀.rYSlots = sp₁.rYSlots ∧ sp₀.betaSlot = sp₁.betaSlot ∧
      proof₀.vE = proof₁.vE ∧ proof₀.vW = proof₁.vW ∧
      ∀ j (hj : j ≤ idx),
        sp₀.rUSlots[j]'(by rw [hSp₀.rUSlots_len]; omega) = sp₁.rUSlots[j]'(by rw [hSp₁.rUSlots_len]; omega) ∧
        proof₀.batchProof.polys[j]'(by rw [hSp₀.batchPolys_sz]; omega) =
          proof₁.batchProof.polys[j]'(by rw [hSp₁.batchPolys_sz]; omega) := by
    intro idx hidx hEq hLe
    obtain ⟨hPre, hBetaEq, hBetaLe⟩ := spartanSumcheckChain_back_prefix hArrInj htr₀ htr₁ hAgree
      shape.numRoundsK idx hidx "batch" (by decide) (by have := hSp₀.k_le; omega)
      sp₀.betaSlot sp₁.betaSlot hSp₀.betaSlot_lt hSp₁.betaSlot_lt
      sp₀.rUSlots sp₁.rUSlots hSp₀.rUSlots_len hSp₁.rUSlots_len hS123₀.2.2.2.2.1 hS123₁.2.2.2.2.1
      (fun j => if h : j < shape.numRoundsK then
        #[(proof₀.batchProof.polys[j]'(by rw [hSp₀.batchPolys_sz]; exact h)).c0,
          (proof₀.batchProof.polys[j]'(by rw [hSp₀.batchPolys_sz]; exact h)).c2] else #[])
      (fun j => if h : j < shape.numRoundsK then
        #[(proof₁.batchProof.polys[j]'(by rw [hSp₁.batchPolys_sz]; exact h)).c0,
          (proof₁.batchProof.polys[j]'(by rw [hSp₁.batchPolys_sz]; exact h)).c2] else #[])
      (fun j hj => by simp only [hj, ↓reduceDIte]; exact ⟨by simp; decide, by simp; decide⟩)
      (fun j hj => by simp only [hj, ↓reduceDIte]; exact hQRU₀ j hj)
      (fun j hj => by simp only [hj, ↓reduceDIte]; exact hQRU₁ j hj)
      hEq hLe
    obtain ⟨hU, hTauEq, hRXEq, hrInEq, hRYEq, _, _, _, _, hvE, hvW⟩ := h4 hBetaEq hBetaLe
    refine ⟨hU, hTauEq, hRXEq, hrInEq, hRYEq, hBetaEq, hvE, hvW, fun j hj => ⟨(hPre j hj).1, ?_⟩⟩
    have hjK : j < shape.numRoundsK := by omega
    have hP := (hPre j hj).2; simp only [hjK, ↓reduceDIte] at hP
    exact uniPolyDeg2_eq_of_arr _ _ hP
  -- 6. alpha:
  have h6 : sp₀.alphaSlot = sp₁.alphaSlot → sp₁.alphaSlot ≤ s →
      (ops.instCommW U₀ = ops.instCommW U₁ ∧ ops.instCommE U₀ = ops.instCommE U₁ ∧
        ops.instU U₀ = ops.instU U₁ ∧ ops.instX U₀ = ops.instX U₁) ∧
      sp₀.tauSlot = sp₁.tauSlot ∧ sp₀.rXSlots = sp₁.rXSlots ∧ sp₀.rInSlot = sp₁.rInSlot ∧
      sp₀.rYSlots = sp₁.rYSlots ∧ sp₀.betaSlot = sp₁.betaSlot ∧ sp₀.rUSlots = sp₁.rUSlots ∧
      proof₀.wU = proof₁.wU ∧ proof₀.eU = proof₁.eU := by
    intro hAEq hALe
    have hQA0 := (spAlphaSeg_wf_and_q br hSp₀).2
    have hQA1 := (spAlphaSeg_wf_and_q br hSp₁).2
    rw [hAEq] at hQA0
    have hDomA := hPrefix.2.2 _ _ sp₁.alphaSlot hALe hQA0 hQA1
    injection hDomA with hBytesA
    obtain ⟨hSeedA, hwU, heU⟩ := pureSpartan_alpha_eq hArrInj hSp₀ hSp₁ hBytesA
    have hPrevALt : (match sp₀.rUSlots.getLast? with | none => sp₀.betaSlot | some b => b) < s := by
      cases hL : sp₀.rUSlots.getLast? <;> dsimp only
      · have := hS123₀.2.2.2.2.2 sp₀.betaSlot (by simp); omega
      · rename_i b; have := hS123₀.2.2.2.2.2 b (by simp [List.mem_of_getLast? hL]); omega
    have hPrevA0Sz : (match sp₀.rUSlots.getLast? with | none => sp₀.betaSlot | some b => b) < stV₀.2.2.size := by
      cases hL : sp₀.rUSlots.getLast? <;> dsimp only
      · exact hSp₀.betaSlot_lt
      · rename_i b; rcases List.mem_iff_getElem.mp (List.mem_of_getLast? hL) with ⟨i, hi, rfl⟩
        exact (hSp₀.q_rU i (by rw [← hSp₀.rUSlots_len]; exact hi)).2
    have hPrevA1Sz : (match sp₁.rUSlots.getLast? with | none => sp₁.betaSlot | some b => b) < stV₁.2.2.size := by
      cases hL : sp₁.rUSlots.getLast? <;> dsimp only
      · exact hSp₁.betaSlot_lt
      · rename_i b; rcases List.mem_iff_getElem.mp (List.mem_of_getLast? hL) with ⟨i, hi, rfl⟩
        exact (hSp₁.q_rU i (by rw [← hSp₁.rUSlots_len]; exact hi)).2
    have hEndRUEq := (pureBoundary_ratchet_slot_eq htr₀ htr₁ hAgree hPrevALt hPrevA0Sz hPrevA1Sz hSeedA).symm
    have hEndRULe : (match sp₁.rUSlots.getLast? with | none => sp₁.betaSlot | some b => b) ≤ s := by
      cases hL : sp₁.rUSlots.getLast? <;> dsimp only
      · have := hS123₁.2.2.2.2.2 sp₁.betaSlot (by simp); omega
      · rename_i b; have := hS123₁.2.2.2.2.2 b (by simp [List.mem_of_getLast? hL]); omega
    obtain ⟨hRUEq, _, hBetaEq, hBetaLe⟩ := spartanSumcheckChain_back hArrInj htr₀ htr₁ hAgree
      shape.numRoundsK "batch" (by decide) (by have := hSp₀.k_le; omega)
      sp₀.betaSlot sp₁.betaSlot hSp₀.betaSlot_lt hSp₁.betaSlot_lt
      sp₀.rUSlots sp₁.rUSlots hSp₀.rUSlots_len hSp₁.rUSlots_len hS123₀.2.2.2.2.1 hS123₁.2.2.2.2.1
      (fun j => if h : j < shape.numRoundsK then
        #[(proof₀.batchProof.polys[j]'(by rw [hSp₀.batchPolys_sz]; exact h)).c0,
          (proof₀.batchProof.polys[j]'(by rw [hSp₀.batchPolys_sz]; exact h)).c2] else #[])
      (fun j => if h : j < shape.numRoundsK then
        #[(proof₁.batchProof.polys[j]'(by rw [hSp₁.batchPolys_sz]; exact h)).c0,
          (proof₁.batchProof.polys[j]'(by rw [hSp₁.batchPolys_sz]; exact h)).c2] else #[])
      (fun j hj => by simp only [hj, ↓reduceDIte]; exact ⟨by simp; decide, by simp; decide⟩)
      (fun j hj => by simp only [hj, ↓reduceDIte]; exact hQRU₀ j hj)
      (fun j hj => by simp only [hj, ↓reduceDIte]; exact hQRU₁ j hj)
      hEndRUEq hEndRULe
    obtain ⟨hU, hTauEq, hRXEq, hrInEq, hRYEq, _, _, _, _, _, _⟩ := h4 hBetaEq hBetaLe
    exact ⟨hU, hTauEq, hRXEq, hrInEq, hRYEq, hBetaEq, hRUEq, hwU, heU⟩
  exact ⟨h1, h2, h3, h4, h5, h6⟩

/-! ### Section C: Stages 1–3 Algebraic Disjunct (Padding-Safe) -/

private lemma eqPoly_evals_prepend_replicate_zero_aux {F : Type} [FieldModel F] (m : Nat) (r : Array F) :
    EqPoly.evals (Array.replicate m (0 : F) ++ r) =
      EqPoly.evals r ++ Array.replicate ((2 ^ m - 1) * 2 ^ r.size) (0 : F) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [show Array.replicate (m + 1) (0 : F) = #[(0 : F)] ++ Array.replicate m (0 : F) by
        apply Array.ext (by simp; omega); intro i _ _; cases i <;> simp [Array.getElem_append_right],
      Array.append_assoc, EqPoly.evals_cons, ih]
    simp only [sub_zero, one_mul, zero_mul]
    rw [show (EqPoly.evals r ++ Array.replicate ((2 ^ m - 1) * 2 ^ r.size) (0 : F)).map (fun x : F => x) =
          EqPoly.evals r ++ Array.replicate ((2 ^ m - 1) * 2 ^ r.size) (0 : F) by apply Array.ext (by simp); intro i _ _; simp,
        show (EqPoly.evals r ++ Array.replicate ((2 ^ m - 1) * 2 ^ r.size) (0 : F)).map (fun _ : F => (0 : F)) =
          Array.replicate (2 ^ r.size + (2 ^ m - 1) * 2 ^ r.size) (0 : F) by
          apply Array.ext (by simp [EqPoly.evals_size]); intro i _ _; rw [Array.getElem_map, Array.getElem_replicate],
        Array.append_assoc,
        show ∀ a b, Array.replicate a (0 : F) ++ Array.replicate b (0 : F) = Array.replicate (a + b) (0 : F) from fun a b => by
          apply Array.ext (by simp); intro i _ _; by_cases hi : i < a
          · rw [Array.getElem_append_left (by simp [hi])]; simp
          · rw [Array.getElem_append_right (by simp; omega)]; simp]
    congr 2; have hm : 0 < 2 ^ m := Nat.two_pow_pos m
    rw [show (2 ^ m - 1) * 2 ^ r.size + (2 ^ r.size + (2 ^ m - 1) * 2 ^ r.size) =
      ((2 ^ m - 1) + 1 + (2 ^ m - 1)) * 2 ^ r.size by ring, Nat.pow_succ']; congr 1; omega

/-- Exact evaluation of `MLE.innerProd v (EqPoly.evals (MLE.liftPointMSB k r))` on any padded
vector `v` of length `2^k`: equals `MLE.eval (v.extract 0 (2^r.size)) r` without needing zero-padding. -/
lemma innerProd_eqPoly_liftPointMSB {F : Type} [FieldModel F]
    (v r : Array F) (k : Nat) (hv : v.size = 2 ^ k) (hrk : r.size ≤ k) :
    MLE.innerProd v (EqPoly.evals (MLE.liftPointMSB k r)) = MLE.eval (v.extract 0 (2 ^ r.size)) r := by
  have hPowLe : 2 ^ r.size ≤ 2 ^ k := Nat.pow_le_pow_right (by decide) hrk
  have hSubSz : (v.extract 0 (2 ^ r.size)).size = 2 ^ r.size := by simp [hv]; omega
  rw [MLE.eval_eq_dot_evals _ _ (le_of_eq hSubSz)]
  unfold MLE.liftPointMSB
  split_ifs with hlt
  · rw [eqPoly_evals_prepend_replicate_zero_aux]
    rw [MLE.innerProd_eq_sum_range, MLE.innerProd_eq_sum_range]
    have hSzR : (EqPoly.evals r ++ Array.replicate ((2 ^ (k - r.size) - 1) * 2 ^ r.size) (0 : F)).size = 2 ^ k := by
      simp only [Array.size_append, EqPoly.evals_size, Array.size_replicate]
      have h1 : 1 ≤ 2 ^ (k - r.size) := Nat.one_le_two_pow
      have hEq : 2 ^ r.size + (2 ^ (k - r.size) - 1) * 2 ^ r.size = 2 ^ (k - r.size) * 2 ^ r.size := by
        cases h2 : 2 ^ (k - r.size) with
        | zero => omega
        | succ t => simp [Nat.succ_mul]; omega
      rw [hEq, ← Nat.pow_add, Nat.sub_add_cancel hrk]
    rw [hv, hSzR, min_self, hSubSz, EqPoly.evals_size, min_self]
    rw [← Finset.sum_subset (Finset.range_mono hPowLe)]
    · refine Finset.sum_congr rfl fun i hi => ?_
      rw [Finset.mem_range] at hi
      have hik : i < 2 ^ k := lt_of_lt_of_le hi hPowLe
      have hV : v.getD i 0 = (v.extract 0 (2 ^ r.size)).getD i 0 := by
        simp [Array.getD, hv, hik, hSubSz, hi]
      have hE : (EqPoly.evals r ++ Array.replicate ((2 ^ (k - r.size) - 1) * 2 ^ r.size) (0 : F)).getD i 0 =
          (EqPoly.evals r).getD i 0 := by
        have hltA : i < (EqPoly.evals r ++ Array.replicate ((2 ^ (k - r.size) - 1) * 2 ^ r.size) (0 : F)).size := by
          rw [hSzR]; exact hik
        have hltB : i < (EqPoly.evals r).size := by rw [EqPoly.evals_size]; exact hi
        simp only [Array.getD, hltA, hltB, ↓reduceDIte]
        change (EqPoly.evals r ++ _)[i] = (EqPoly.evals r)[i]
        rw [Array.getElem_append_left hltB]
      rw [hV, hE]
    · intro i hi hnot
      rw [Finset.mem_range] at hi hnot
      have hltA : i < (EqPoly.evals r ++ Array.replicate ((2 ^ (k - r.size) - 1) * 2 ^ r.size) (0 : F)).size := by
        rw [hSzR]; exact hi
      have hgeB : (EqPoly.evals r).size ≤ i := by rw [EqPoly.evals_size]; omega
      have hE : (EqPoly.evals r ++ Array.replicate ((2 ^ (k - r.size) - 1) * 2 ^ r.size) (0 : F)).getD i 0 = 0 := by
        simp only [Array.getD, hltA, ↓reduceDIte]
        change (EqPoly.evals r ++ Array.replicate _ (0 : F))[i] = 0
        rw [Array.getElem_append_right hgeB, Array.getElem_replicate]
      rw [hE, mul_zero]
  · have hEq : r.size = k := by omega
    have hExt : v.extract 0 (2 ^ r.size) = v := by
      apply Array.ext
      · simp [hv, hEq]
      · intro i hi1 hi2; simp
    rw [hExt]

/-- Evaluating a sparse R1CS row on `MLE.assembleSplitZ shape W_padH u X` depends only on the
first `shape.numAux` entries of `W_padH` (ignoring the padding entries `[numAux, paddedVarsHalf)`). -/
lemma spartanRowEval_assembleSplitZ_padH {F : Type} [FieldModel F]
    (shape : R1CSShape F) (row : Row F) (W_star : Array F) (u : F) (X : Array F)
    (hWStar : shape.paddedVarsHalf ≤ W_star.size) (hX : X.size = shape.numPub)
    (hbounds : ∀ p ∈ row.toList, p.1 < shape.numVars) :
    spartanRowEval shape.numAux shape.paddedVarsHalf row
        (MLE.assembleSplitZ shape (W_star.extract 0 shape.paddedVarsHalf) u X) =
      row.eval (R1CSShape.assembleRelaxed (W_star.extract 0 shape.numAux) u X) := by
  have hNumAuxLe : shape.numAux ≤ shape.paddedVarsHalf := shape.paddedVarsHalf_eq_pow2.2.1
  have hW0Sz : (W_star.extract 0 shape.numAux).size = shape.numAux := by simp; omega
  rw [← spartanRowEval_assembleSplitZ shape row (W_star.extract 0 shape.numAux) u X hW0Sz hX hbounds]
  unfold spartanRowEval
  suffices ∀ l : List (Nat × F), (∀ p ∈ l, p.1 < shape.numVars) →
      rowListEval (l.map fun (j, c) => (R1CSShape.spartanCol shape.numAux shape.paddedVarsHalf j, c))
        (MLE.assembleSplitZ shape (W_star.extract 0 shape.paddedVarsHalf) u X) =
      rowListEval (l.map fun (j, c) => (R1CSShape.spartanCol shape.numAux shape.paddedVarsHalf j, c))
        (MLE.assembleSplitZ shape (W_star.extract 0 shape.numAux) u X) from this row.toList hbounds
  intro l
  induction l with
  | nil => intro _; rfl
  | cons p tl ih =>
      intro hl
      have hp : p.1 < shape.numAux + 1 + shape.numPub := hl p (List.mem_cons_self ..)
      simp only [List.map_cons, rowListEval_cons, ih fun q hq => hl q (List.mem_cons_of_mem _ hq)]
      congr 1; congr 1
      unfold MLE.assembleSplitZ R1CSShape.spartanCol
      have hPad1Sz : (MLE.padPow2Zero (W_star.extract 0 shape.paddedVarsHalf) shape.paddedVarsHalf).size =
          shape.paddedVarsHalf := by rw [MLE.padPow2Zero_size]; simp [hWStar]
      have hPad0Sz : (MLE.padPow2Zero (W_star.extract 0 shape.numAux) shape.paddedVarsHalf).size =
          shape.paddedVarsHalf := by rw [MLE.padPow2Zero_size]; simp; omega
      have hUXSz : (MLE.padPow2Zero (#[u] ++ X) shape.paddedVarsHalf).size = shape.paddedVarsHalf := by
        rw [MLE.padPow2Zero_size]; have := shape.paddedVarsHalf_eq_pow2.2.2.1; simp [hX]; omega
      split_ifs with hlt
      · have h1 : p.1 < (MLE.padPow2Zero (W_star.extract 0 shape.paddedVarsHalf) shape.paddedVarsHalf ++
            MLE.padPow2Zero (#[u] ++ X) shape.paddedVarsHalf).size := by simp [hPad1Sz]; omega
        have h2 : p.1 < (MLE.padPow2Zero (W_star.extract 0 shape.numAux) shape.paddedVarsHalf ++
            MLE.padPow2Zero (#[u] ++ X) shape.paddedVarsHalf).size := by simp [hPad0Sz]; omega
        simp only [Array.getD, h1, h2, ↓reduceDIte]
        change (MLE.padPow2Zero (W_star.extract 0 shape.paddedVarsHalf) shape.paddedVarsHalf ++ _)[p.1] =
          (MLE.padPow2Zero (W_star.extract 0 shape.numAux) shape.paddedVarsHalf ++ _)[p.1]
        rw [Array.getElem_append_left (by rw [hPad1Sz]; omega), Array.getElem_append_left (by rw [hPad0Sz]; omega)]
        have hGetPad : ∀ (v : Array F) (hv : p.1 < v.size) (ht : v.size ≤ shape.paddedVarsHalf),
            (MLE.padPow2Zero v shape.paddedVarsHalf)[p.1]'(by rw [MLE.padPow2Zero_size]; omega) = v[p.1]'hv := by
          intro v hv ht
          unfold MLE.padPow2Zero
          split_ifs
          · rw [Array.getElem_append_left hv]
          · rfl
        rw [hGetPad _ (by simp; omega) (by simp), hGetPad _ (by simp; omega) (by simp; omega)]
        simp
      · have hIdx : shape.paddedVarsHalf + (p.1 - shape.numAux) < 2 * shape.paddedVarsHalf := by
          have := shape.paddedVarsHalf_eq_pow2.2.2.1; omega
        have h1 : shape.paddedVarsHalf + (p.1 - shape.numAux) <
            (MLE.padPow2Zero (W_star.extract 0 shape.paddedVarsHalf) shape.paddedVarsHalf ++
             MLE.padPow2Zero (#[u] ++ X) shape.paddedVarsHalf).size := by simp [hPad1Sz, hUXSz]; omega
        have h2 : shape.paddedVarsHalf + (p.1 - shape.numAux) <
            (MLE.padPow2Zero (W_star.extract 0 shape.numAux) shape.paddedVarsHalf ++
             MLE.padPow2Zero (#[u] ++ X) shape.paddedVarsHalf).size := by simp [hPad0Sz, hUXSz]; omega
        simp only [Array.getD, h1, h2, ↓reduceDIte]
        change (_ ++ MLE.padPow2Zero (#[u] ++ X) shape.paddedVarsHalf)[shape.paddedVarsHalf + (p.1 - shape.numAux)] =
          (_ ++ MLE.padPow2Zero (#[u] ++ X) shape.paddedVarsHalf)[shape.paddedVarsHalf + (p.1 - shape.numAux)]
        rw [Array.getElem_append_right (by rw [hPad1Sz]; omega), Array.getElem_append_right (by rw [hPad0Sz]; omega)]
        simp [hPad1Sz, hPad0Sz]

/-- Padded matrix-vector product of sparse rows `M` with `z0 = assembleRelaxed W_0 u X`, length `shape.paddedCons`. -/
def paddedMatEval {F : Type} [FieldModel F] (shape : R1CSShape F) (M : Array (Row F)) (z0 : Array F) : Array F :=
  Array.ofFn (n := shape.paddedCons) fun i =>
    if i.val < shape.numCons then (M.getD i.val #[]).eval z0 else 0

/-- Padded relaxed-R1CS residual vector `D[i] = Az[i] * Bz[i] - u * Cz[i] - E[i]` of length `shape.paddedCons`. -/
def spartanResidualVec {F : Type} [FieldModel F]
    (shape : R1CSShape F) (W_star E_star : Array F) (u : F) (X : Array F) : Array F :=
  let z0 := R1CSShape.assembleRelaxed (W_star.extract 0 shape.numAux) u X
  let az := paddedMatEval shape shape.r1cs.a z0
  let bz := paddedMatEval shape shape.r1cs.b z0
  let cz := paddedMatEval shape shape.r1cs.c z0
  Array.ofFn (n := shape.paddedCons) fun i =>
    az.getD i.val 0 * bz.getD i.val 0 - u * cz.getD i.val 0 - (E_star.extract 0 shape.paddedCons).getD i.val 0

lemma paddedMatEval_size {F : Type} [FieldModel F] (shape : R1CSShape F) (M : Array (Row F)) (z0 : Array F) :
    (paddedMatEval shape M z0).size = 2 ^ shape.numRoundsX := by
  simp [paddedMatEval, shape.paddedCons_eq_pow2.1]

lemma spartanResidualVec_size {F : Type} [FieldModel F]
    (shape : R1CSShape F) (W_star E_star : Array F) (u : F) (X : Array F) :
    (spartanResidualVec shape W_star E_star u X).size = 2 ^ shape.numRoundsX := by
  simp [spartanResidualVec, shape.paddedCons_eq_pow2.1]

lemma not_satRelaxedConstraints_exists_D_ne_zero {F : Type} [FieldModel F]
    (shape : R1CSShape F) (hwf : shape.isWellFormed = true)
    (W_star E_star : Array F) (u : F) (X : Array F)
    (hWSz : W_star.size = 2 ^ shape.numRoundsK) (hESz : E_star.size = 2 ^ shape.numRoundsK)
    (hXSz : X.size = shape.numPub)
    (hNotSat : ¬ shape.SatRelaxedConstraints (W_star.extract 0 shape.numAux) (E_star.extract 0 shape.numCons) u X) :
    let D := spartanResidualVec shape W_star E_star u X
    ∃ i : Fin D.size, D[i] ≠ 0 := by
  have hKey := shape.ipaKeySize_eq_pow2
  have hConsLe : shape.numCons ≤ shape.paddedCons := shape.paddedCons_eq_pow2.2.1
  have hAuxLe : shape.numAux ≤ shape.paddedVarsHalf := shape.paddedVarsHalf_eq_pow2.2.1
  have hW0Sz : (W_star.extract 0 shape.numAux).size = shape.numAux := by simp [hWSz]; omega
  have hE0Sz : (E_star.extract 0 shape.numCons).size = shape.numCons := by simp [hESz]; omega
  obtain ⟨_, _, _, _, hab, hac, _⟩ := (R1CSShape.isWellFormed_eq_true_iff shape).mp hwf
  have haSz : shape.r1cs.a.size = shape.numCons := rfl
  have hbSz : shape.r1cs.b.size = shape.numCons := hab.symm
  have hcSz : shape.r1cs.c.size = shape.numCons := hac.symm
  have hEx : ∃ i : Fin shape.numCons,
      (shape.r1cs.a[i.val]'(by omega)).eval (R1CSShape.assembleRelaxed (W_star.extract 0 shape.numAux) u X) *
      (shape.r1cs.b[i.val]'(by omega)).eval (R1CSShape.assembleRelaxed (W_star.extract 0 shape.numAux) u X) ≠
      u * (shape.r1cs.c[i.val]'(by omega)).eval (R1CSShape.assembleRelaxed (W_star.extract 0 shape.numAux) u X) +
        (E_star.extract 0 shape.numCons)[i.val]'(by omega) := by
    by_contra hAll
    push Not at hAll
    apply hNotSat
    refine ⟨hwf, hW0Sz, hE0Sz, hXSz, fun i hi => ?_⟩
    unfold R1CSShape.RowSatRelaxed
    simpa [Array.getD, haSz, hbSz, hcSz, hi, hE0Sz] using hAll ⟨i, hi⟩
  rcases hEx with ⟨i, hiNe⟩
  refine ⟨⟨i.val, by simp [spartanResidualVec]; omega⟩, ?_⟩
  simp only [spartanResidualVec, paddedMatEval, Array.getD, Array.size_ofFn,
    haSz, hbSz, hcSz]
  have hEeq : (E_star.extract 0 shape.paddedCons).getD i.val 0 = (E_star.extract 0 shape.numCons)[i.val]'(by omega) := by
    have hSzE : (E_star.extract 0 shape.paddedCons).size = shape.paddedCons := by simp [hESz]; omega
    simp only [Array.getD, hSzE, show i.val < shape.paddedCons by omega, ↓reduceDIte]
    change (E_star.extract 0 shape.paddedCons)[i.val] = (E_star.extract 0 shape.numCons)[i.val]
    simp
  simp only [Array.getD, show i.val < (E_star.extract 0 shape.paddedCons).size by simp [hESz]; omega, ↓reduceDIte] at hEeq ⊢
  intro hZ
  apply hiNe
  have hiE : i.val < E_star.size := by omega
  have hZ' : (shape.r1cs.a[i.val]'(by omega)).eval (R1CSShape.assembleRelaxed (W_star.extract 0 shape.numAux) u X) *
      (shape.r1cs.b[i.val]'(by omega)).eval (R1CSShape.assembleRelaxed (W_star.extract 0 shape.numAux) u X) -
      u * (shape.r1cs.c[i.val]'(by omega)).eval (R1CSShape.assembleRelaxed (W_star.extract 0 shape.numAux) u X) -
      (E_star.extract 0 shape.numCons)[i.val]'(by omega) = 0 := by
    simpa [hEeq, hiE] using hZ
  exact sub_eq_zero.mp (by rw [sub_sub] at hZ'; exact hZ')

lemma outerSumOf_eq_mle_eval_D {F : Type} [FieldModel F]
    (shape : R1CSShape F) (W_star E_star : Array F) (u : F) (X tau : Array F)
    (htau : tau.size = shape.numRoundsX) :
    let z0 := R1CSShape.assembleRelaxed (W_star.extract 0 shape.numAux) u X
    outerSumOf (EqPoly.evals tau)
      (paddedMatEval shape shape.r1cs.a z0)
      (paddedMatEval shape shape.r1cs.b z0)
      (paddedMatEval shape shape.r1cs.c z0)
      (E_star.extract 0 shape.paddedCons) u (2 ^ shape.numRoundsX) =
      MLE.eval (spartanResidualVec shape W_star E_star u X) tau := by
  have hSzD : (spartanResidualVec shape W_star E_star u X).size = 2 ^ tau.size := by
    rw [htau]; exact spartanResidualVec_size shape W_star E_star u X
  rw [MLE.eval_eq_dot_evals _ _ (le_of_eq hSzD), MLE.innerProd_eq_sum_range,
    hSzD, EqPoly.evals_size, min_self, htau]
  unfold outerSumOf
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [Finset.mem_range] at hi
  have hiC : i < shape.paddedCons := by rw [shape.paddedCons_eq_pow2.1]; exact hi
  have hDget : (spartanResidualVec shape W_star E_star u X).getD i 0 =
      (paddedMatEval shape shape.r1cs.a (R1CSShape.assembleRelaxed (W_star.extract 0 shape.numAux) u X)).getD i 0 *
      (paddedMatEval shape shape.r1cs.b (R1CSShape.assembleRelaxed (W_star.extract 0 shape.numAux) u X)).getD i 0 -
      u * (paddedMatEval shape shape.r1cs.c (R1CSShape.assembleRelaxed (W_star.extract 0 shape.numAux) u X)).getD i 0 -
      (E_star.extract 0 shape.paddedCons).getD i 0 := by
    simp [spartanResidualVec, Array.getD, hiC]
  rw [hDget, mul_comm]

lemma innerProd_buildBoundMatrixRowComb_splitZ_padH {F : Type} [FieldModel F]
    (shape : R1CSShape F) (hwf : shape.isWellFormed = true)
    (W_star : Array F) (u : F) (X rX : Array F) (rIn : F)
    (hWSz : W_star.size = 2 ^ shape.numRoundsK) (hXSz : X.size = shape.numPub)
    (hrX : rX.size = shape.numRoundsX) :
    let z0 := R1CSShape.assembleRelaxed (W_star.extract 0 shape.numAux) u X
    MLE.innerProd (MLE.buildBoundMatrixRowComb shape (EqPoly.evals rX) rIn)
      (MLE.assembleSplitZ shape (W_star.extract 0 shape.paddedVarsHalf) u X) =
      MLE.eval (paddedMatEval shape shape.r1cs.a z0) rX +
      rIn * MLE.eval (paddedMatEval shape shape.r1cs.b z0) rX +
      rIn * rIn * MLE.eval (paddedMatEval shape shape.r1cs.c z0) rX := by
  have hKey := shape.ipaKeySize_eq_pow2
  have hConsLe : shape.numCons ≤ shape.paddedCons := shape.paddedCons_eq_pow2.2.1
  have hConsEq : shape.paddedCons = 2 ^ shape.numRoundsX := shape.paddedCons_eq_pow2.1
  have hWPadSz : (W_star.extract 0 shape.paddedVarsHalf).size = shape.paddedVarsHalf := by simp [hWSz]; omega
  have hZSz : (MLE.assembleSplitZ shape (W_star.extract 0 shape.paddedVarsHalf) u X).size =
      2 * shape.paddedVarsHalf := by
    unfold MLE.assembleSplitZ
    simp only [Array.size_append, MLE.padPow2Zero_size, hWPadSz]
    have := shape.paddedVarsHalf_eq_pow2.2.2.1; simp [hXSz]; omega
  have hEqCons : shape.numCons ≤ (EqPoly.evals rX).size := by
    rw [EqPoly.evals_size, hrX]; omega
  obtain ⟨_, _, _, _, hab, hac, hBndA, hBndB, hBndC⟩ := (R1CSShape.isWellFormed_eq_true_iff shape).mp hwf
  have haSz : shape.r1cs.a.size = shape.numCons := rfl
  have hbSz : shape.r1cs.b.size = shape.numCons := hab.symm
  have hcSz : shape.r1cs.c.size = shape.numCons := hac.symm
  rw [MLE.innerProd_buildBoundMatrixRowComb shape (EqPoly.evals rX) rIn _ hwf hEqCons hZSz]
  have hEvalM : ∀ (M : Array (Row F)),
      (∀ i (hi : i < shape.numCons), ∀ p ∈ (M.getD i #[]).toList, p.1 < shape.numVars) →
      (∑ i : Fin shape.numCons, (EqPoly.evals rX)[i.val]'(lt_of_lt_of_le i.isLt hEqCons) *
        spartanRowEval shape.numAux shape.paddedVarsHalf (M.getD i.val #[])
          (MLE.assembleSplitZ shape (W_star.extract 0 shape.paddedVarsHalf) u X)) =
      MLE.eval (paddedMatEval shape M (R1CSShape.assembleRelaxed (W_star.extract 0 shape.numAux) u X)) rX := by
    intro M hBM
    have hMinEq : min (2 ^ shape.numRoundsX) (EqPoly.evals rX).size = shape.paddedCons := by
      rw [EqPoly.evals_size, hrX, min_self, ← hConsEq]
    rw [MLE.eval_eq_dot_evals _ _ (by rw [paddedMatEval_size, hrX]), MLE.innerProd_eq_sum_range,
      paddedMatEval_size, hMinEq]
    symm
    rw [← Finset.sum_subset (Finset.range_mono hConsLe)]
    · rw [← Fin.sum_univ_eq_sum_range]
      refine Finset.sum_congr rfl fun i _ => ?_
      have hRow := spartanRowEval_assembleSplitZ_padH shape (M.getD i.val #[]) W_star u X
        (by rw [hWSz]; omega) hXSz (hBM i.val i.isLt)
      rw [hRow, mul_comm]
      congr 1
      · simp [Array.getD, EqPoly.evals_size, hrX, show i.val < 2 ^ shape.numRoundsX by omega]
      · simp [paddedMatEval, Array.getD, show i.val < shape.paddedCons by omega, i.isLt]
    · intro i hi hnot
      rw [Finset.mem_range] at hi hnot
      have h0 : (paddedMatEval shape M (R1CSShape.assembleRelaxed (W_star.extract 0 shape.numAux) u X)).getD i 0 = 0 := by
        simp [paddedMatEval, Array.getD, hi, hnot]
      rw [h0, zero_mul]
  have hBA : ∀ i (hi : i < shape.numCons), ∀ p ∈ (shape.r1cs.a.getD i #[]).toList, p.1 < shape.numVars := by
    intro i hi
    have hMem : shape.r1cs.a.getD i #[] ∈ shape.r1cs.a.toList := by
      have : shape.r1cs.a.getD i #[] = shape.r1cs.a[i]'(by omega) := by simp [Array.getD, haSz, hi]
      rw [this]; exact Array.getElem_mem_toList (by omega)
    exact hBndA _ hMem
  have hBB : ∀ i (hi : i < shape.numCons), ∀ p ∈ (shape.r1cs.b.getD i #[]).toList, p.1 < shape.numVars := by
    intro i hi
    have hMem : shape.r1cs.b.getD i #[] ∈ shape.r1cs.b.toList := by
      have : shape.r1cs.b.getD i #[] = shape.r1cs.b[i]'(by omega) := by simp [Array.getD, hbSz, hi]
      rw [this]; exact Array.getElem_mem_toList (by omega)
    exact hBndB _ hMem
  have hBC : ∀ i (hi : i < shape.numCons), ∀ p ∈ (shape.r1cs.c.getD i #[]).toList, p.1 < shape.numVars := by
    intro i hi
    have hMem : shape.r1cs.c.getD i #[] ∈ shape.r1cs.c.toList := by
      have : shape.r1cs.c.getD i #[] = shape.r1cs.c[i]'(by omega) := by simp [Array.getD, hcSz, hi]
      rw [this]; exact Array.getElem_mem_toList (by omega)
    exact hBndC _ hMem
  rw [hEvalM shape.r1cs.a hBA, hEvalM shape.r1cs.b hBB, hEvalM shape.r1cs.c hBC, sq]

/-- Iterative sumcheck verifier claim after `j` rounds (depends only on `polys[0..j-1]` and `rs[0..j-1]`). -/
def sumcheckClaimAt {F P : Type} [Zero F] (evalPoly : P → F → F → F)
    (polys : Array P) (rs : Array F) (init : F) : Nat → F
  | 0 => init
  | j + 1 =>
      if h : j < polys.size then
        evalPoly polys[j] (sumcheckClaimAt evalPoly polys rs init j) (rs.getD j 0)
      else
        sumcheckClaimAt evalPoly polys rs init j

lemma sumcheckClaimAt_congr_lt {F P : Type} [Zero F] (evalPoly : P → F → F → F)
    (polys₀ polys₁ : Array P) (rs₀ rs₁ : Array F) (init₀ init₁ : F) (hInit : init₀ = init₁) :
    ∀ j, (∀ i < j, i < polys₀.size ∧ i < polys₁.size ∧
        ∀ (h0 : i < polys₀.size) (h1 : i < polys₁.size), polys₀[i]'h0 = polys₁[i]'h1) →
      (∀ i < j, rs₀.getD i 0 = rs₁.getD i 0) →
      sumcheckClaimAt evalPoly polys₀ rs₀ init₀ j = sumcheckClaimAt evalPoly polys₁ rs₁ init₁ j
  | 0, _, _ => hInit
  | j + 1, hp, hr => by
      have hPrev := sumcheckClaimAt_congr_lt evalPoly polys₀ polys₁ rs₀ rs₁ init₀ init₁ hInit j
        (fun i hi => hp i (Nat.lt_succ_of_lt hi)) (fun i hi => hr i (Nat.lt_succ_of_lt hi))
      obtain ⟨h0, h1, hEqP⟩ := hp j (Nat.lt_succ_self j)
      simp only [sumcheckClaimAt, h0, h1, ↓reduceDIte]
      rw [hEqP h0 h1, hPrev, hr j (Nat.lt_succ_self j)]

lemma foldBindFirst_congr_lt {F : Type} [FieldModel F] (v rs₀ rs₁ : Array F) :
    ∀ j, (∀ i < j, i < rs₀.size ∧ i < rs₁.size ∧
        ∀ (h0 : i < rs₀.size) (h1 : i < rs₁.size), rs₀[i]'h0 = rs₁[i]'h1) →
      Sumcheck.foldBindFirst v rs₀ j = Sumcheck.foldBindFirst v rs₁ j
  | 0, _ => rfl
  | j + 1, hr => by
      have hPrev := foldBindFirst_congr_lt v rs₀ rs₁ j (fun i hi => hr i (Nat.lt_succ_of_lt hi))
      obtain ⟨h0, h1, hEqR⟩ := hr j (Nat.lt_succ_self j)
      simp only [Sumcheck.foldBindFirst, h0, h1, ↓reduceDIte]
      rw [hPrev, hEqR h0 h1]

lemma sumcheckClaimFold_eq_claimAt {F P : Type} [Zero F] (evalPoly : P → F → F → F)
    (polys : Array P) (rs : Array F) (init : F) :
    ∀ (m j : Nat) (_hm : j + m = rs.size) (_hP : rs.size ≤ polys.size),
      sumcheckClaimFold evalPoly polys j (rs.toList.drop j) (sumcheckClaimAt evalPoly polys rs init j) =
        sumcheckClaimAt evalPoly polys rs init (j + m)
  | 0, j, hm, _ => by
      have hDrop : rs.toList.drop j = [] := List.drop_eq_nil_of_le (by simp; omega)
      rw [hDrop, Nat.add_zero]; rfl
  | m + 1, j, hm, hP => by
      have hj : j < rs.size := by omega
      have hjP : j < polys.size := by omega
      have hDrop : rs.toList.drop j = rs[j] :: rs.toList.drop (j + 1) := by
        rw [List.drop_eq_getElem_cons (by simp; exact hj)]; rfl
      rw [hDrop]
      dsimp only [sumcheckClaimFold]
      rw [dite_eq_left hjP]
      have hNext : evalPoly polys[j] (sumcheckClaimAt evalPoly polys rs init j) rs[j] =
          sumcheckClaimAt evalPoly polys rs init (j + 1) := by
        simp only [sumcheckClaimAt, hjP, ↓reduceDIte, Array.getD, hj]; rfl
      rw [hNext, show j + (m + 1) = (j + 1) + m by omega]
      exact sumcheckClaimFold_eq_claimAt evalPoly polys rs init m (j + 1) (by omega) hP

lemma sumcheck_mismatch_step_pure {F P : Type} [FieldModel F]
    (evalPoly : P → F → F → F) (toPoly : P → F → Polynomial F)
    (hSum : ∀ p c, (toPoly p c).eval 0 + (toPoly p c).eval 1 = c)
    (hEval : ∀ p c x, (toPoly p c).eval x = evalPoly p c x)
    (numRounds : Nat) (init : F) (polys : Array P) (rs : Array F)
    (hpSz : polys.size = numRounds) (hrs : rs.size = numRounds)
    (trueClaim : Nat → F) (truePoly : Nat → Polynomial F)
    (htSum : ∀ j, j < numRounds → (truePoly j).eval 0 + (truePoly j).eval 1 = trueClaim j)
    (htNext : ∀ j (hj : j < numRounds), (truePoly j).eval (rs[j]'(by omega)) = trueClaim (j + 1))
    (hne0 : init ≠ trueClaim 0)
    (heqEnd : sumcheckClaimFold evalPoly polys 0 rs.toList init = trueClaim numRounds) :
    ∃ j : Nat, ∃ hj : j < numRounds,
      let claim_j := sumcheckClaimAt evalPoly polys rs init j
      let proverPoly := toPoly (polys[j]'(by omega)) claim_j
      proverPoly ≠ truePoly j ∧
      proverPoly.eval (rs[j]'(by omega)) = (truePoly j).eval (rs[j]'(by omega)) := by
  have hEndAt : sumcheckClaimAt evalPoly polys rs init numRounds = trueClaim numRounds := by
    have hEq := sumcheckClaimFold_eq_claimAt evalPoly polys rs init numRounds 0 (by omega) (by omega)
    simpa [sumcheckClaimAt] using hEq.symm.trans heqEnd
  have hExists : ∀ (n : Nat) (f g : Nat → F), f 0 ≠ g 0 → f n = g n →
      ∃ j < n, f j ≠ g j ∧ f (j + 1) = g (j + 1) := by
    intro n f g h0 hn
    induction n with
    | zero => exact absurd hn h0
    | succ m ih =>
        by_cases hm : f m = g m
        · obtain ⟨j, hj, h1, h2⟩ := ih hm; exact ⟨j, Nat.lt_succ_of_lt hj, h1, h2⟩
        · exact ⟨m, Nat.lt_succ_self m, hm, hn⟩
  obtain ⟨j, hj, hne_j, heq_j1⟩ := hExists numRounds
    (sumcheckClaimAt evalPoly polys rs init) trueClaim (by simpa [sumcheckClaimAt] using hne0) hEndAt
  refine ⟨j, hj, ?_, ?_⟩
  · intro hpoly
    apply hne_j
    have hs := congrArg (fun p : Polynomial F => p.eval 0 + p.eval 1) hpoly
    rwa [hSum, htSum j hj] at hs
  · rw [hEval]
    have hStep : sumcheckClaimAt evalPoly polys rs init (j + 1) =
        evalPoly (polys[j]'(by omega)) (sumcheckClaimAt evalPoly polys rs init j) (rs[j]'(by omega)) := by
      simp only [sumcheckClaimAt, show j < polys.size by omega, ↓reduceDIte, Array.getD, show j < rs.size by omega]; rfl
    rw [← hStep, heq_j1, htNext j hj]

lemma poly_roots_finset_card_le {F : Type} [FieldModel F]
    (p : Polynomial F) (d : Nat) (_hp : p ≠ 0) (hdeg : p.natDegree ≤ d) :
    p.roots.toFinset.card ≤ d :=
  le_trans (Multiset.toFinset_card_le _) (le_trans (Polynomial.card_roots' p) hdeg)

lemma mem_roots_toFinset_of_eval_eq {F : Type} [FieldModel F]
    {p q : Polynomial F} {x : F} (hne : p ≠ q) (hev : p.eval x = q.eval x) :
    x ∈ (p - q).roots.toFinset := by
  rw [Multiset.mem_toFinset, Polynomial.mem_roots (sub_ne_zero.mpr hne), Polynomial.IsRoot.def,
    Polynomial.eval_sub, hev, sub_self]

lemma poly_sub_natDegree_le {F : Type} [FieldModel F]
    {p q : Polynomial F} {d : Nat} (hp : p.natDegree ≤ d) (hq : q.natDegree ≤ d) :
    (p - q).natDegree ≤ d :=
  le_trans (Polynomial.natDegree_sub_le p q) (max_le hp hq)

lemma deg1_root_finset {F : Type} [FieldModel F] (a b : F) (hne : a ≠ 0 ∨ b ≠ 0) :
    let p : Polynomial F := Polynomial.C a + Polynomial.C b * Polynomial.X
    p.roots.toFinset.card ≤ 1 ∧ ∀ x, a + x * b = 0 → x ∈ p.roots.toFinset := by
  let p : Polynomial F := Polynomial.C a + Polynomial.C b * Polynomial.X
  have hpNe : p ≠ 0 := by
    intro h0
    rcases hne with ha | hb
    · have := congrArg (fun q : Polynomial F => q.coeff 0) h0
      simp [p] at this; exact ha this
    · have := congrArg (fun q : Polynomial F => q.coeff 1) h0
      simp [p] at this; exact hb this
  have hdeg : p.natDegree ≤ 1 := by
    refine le_trans (Polynomial.natDegree_add_le _ _) (max_le (by simp) ?_)
    exact le_trans (Polynomial.natDegree_C_mul_le _ _) (by simp)
  refine ⟨poly_roots_finset_card_le p 1 hpNe hdeg, fun x hx => ?_⟩
  rw [Multiset.mem_toFinset, Polynomial.mem_roots hpNe, Polynomial.IsRoot.def]
  simp only [p, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
  rw [mul_comm]; exact hx

lemma deg2_root_finset {F : Type} [FieldModel F] (a b c : F) (hne : a ≠ 0 ∨ b ≠ 0 ∨ c ≠ 0) :
    let p : Polynomial F := Polynomial.C a + Polynomial.C b * Polynomial.X + Polynomial.C c * Polynomial.X ^ 2
    p.roots.toFinset.card ≤ 2 ∧ ∀ x, a + x * b + x * x * c = 0 → x ∈ p.roots.toFinset := by
  let p : Polynomial F := Polynomial.C a + Polynomial.C b * Polynomial.X + Polynomial.C c * Polynomial.X ^ 2
  have hpNe : p ≠ 0 := by
    intro h0
    rcases hne with ha | hb | hc
    · have := congrArg (fun q : Polynomial F => q.coeff 0) h0
      simp [p] at this; exact ha this
    · have := congrArg (fun q : Polynomial F => q.coeff 1) h0
      simp [p] at this; exact hb this
    · have := congrArg (fun q : Polynomial F => q.coeff 2) h0
      simp [p] at this; exact hc this
  have hdeg : p.natDegree ≤ 2 := by
    refine le_trans (Polynomial.natDegree_add_le _ _) (max_le ?_ ?_)
    · refine le_trans (Polynomial.natDegree_add_le _ _) (max_le (by simp) ?_)
      exact le_trans (Polynomial.natDegree_C_mul_le _ _) (by simp)
    · exact le_trans (Polynomial.natDegree_C_mul_le _ _) (by simp)
  refine ⟨poly_roots_finset_card_le p 2 hpNe hdeg, fun x hx => ?_⟩
  rw [Multiset.mem_toFinset, Polynomial.mem_roots hpNe, Polynomial.IsRoot.def]
  simp only [p, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_C, Polynomial.eval_X]
  calc a + b * x + c * x ^ 2 = a + x * b + x * x * c := by ring
    _ = 0 := hx

/-- **Stages 1–3 + `alpha` Pure Algebraic Disjunct** (padding-safe for `W_star.size = 2^k, E_star.size = 2^k`):
if `W_star, E_star` fail `SatRelaxedConstraints` on the unpadded prefix `(numAux, numCons)` yet a
verified Spartan proof satisfies `outer_eq`, `inner_eq`, `batch_eq` and `Stage4AlphaPost`'s equation
`MLE.innerProd W_star (EqPoly.evals rU) + alpha * MLE.innerProd E_star (EqPoly.evals rU) = wU + alpha * eU`,
then at least one of the 7 challenge points (`tau`, some `rX[j]`, `rIn`, some `rY[j]`, `beta`, some `rU[j]`,
or `alpha`) hits an explicit low-degree root / zero-locus determined strictly by earlier transcript messages
and earlier challenges. -/
lemma spartan_stages123_algebraic_disjunct {Affine F : Type} [FieldModel F]
    (shape : R1CSShape F) (hwf : shape.isWellFormed = true)
    (u : F) (X W_star E_star : Array F)
    (hXSz : X.size = shape.numPub)
    (hWSz : W_star.size = 2 ^ shape.numRoundsK) (hESz : E_star.size = 2 ^ shape.numRoundsK)
    (_hNotSat : ¬ shape.SatRelaxedConstraints (W_star.extract 0 shape.numAux) (E_star.extract 0 shape.numCons) u X)
    (proof : RelaxedR1CSSNARK Affine F) (sp : DecodedSpartan F)
    (hOutSz : proof.outerProof.polys.size = shape.numRoundsX)
    (hInSz : proof.innerProof.polys.size = shape.numRoundsY)
    (hBatSz : proof.batchProof.polys.size = shape.numRoundsK)
    (hTauSz : sp.tau.size = shape.numRoundsX)
    (hRXSz : sp.rX.size = shape.numRoundsX)
    (hRYSz : sp.rY.size = shape.numRoundsY)
    (hRUSz : sp.rU.size = shape.numRoundsK)
    (hRYPos : 0 < sp.rY.size)
    (hOuterEq : sumcheckClaimFold UniPolyDeg3.eval proof.outerProof.polys 0 sp.rX.toList 0 =
      EqPoly.eval sp.tau sp.rX * (proof.vA * proof.vB - u * proof.vC - proof.vE))
    (hInnerEq : match MLE.evalSparseABC shape sp.rX sp.rY with
      | (eA, eB, eC) =>
        sumcheckClaimFold UniPolyDeg2.eval proof.innerProof.polys 0 sp.rY.toList
          (proof.vA + sp.rIn * proof.vB + sp.rIn * sp.rIn * proof.vC) =
        (eA + sp.rIn * eB + sp.rIn * sp.rIn * eC) *
          (((1 : F) - sp.rY[0]'hRYPos) * proof.vW +
            sp.rY[0]'hRYPos * MLE.evalUX u X (sp.rY.extract 1)))
    (hBatchEq : sumcheckClaimFold UniPolyDeg2.eval proof.batchProof.polys 0 sp.rU.toList
      (proof.vW + sp.beta * proof.vE) =
        proof.wU * EqPoly.eval (MLE.liftPointMSB shape.numRoundsK (sp.rY.extract 1)) sp.rU +
          sp.beta * proof.eU * EqPoly.eval (MLE.liftPointMSB shape.numRoundsK sp.rX) sp.rU)
    (hAlphaEq : MLE.innerProd W_star (EqPoly.evals sp.rU) + sp.alpha * MLE.innerProd E_star (EqPoly.evals sp.rU) =
      proof.wU + sp.alpha * proof.eU) :
    let z0 := R1CSShape.assembleRelaxed (W_star.extract 0 shape.numAux) u X
    let az := paddedMatEval shape shape.r1cs.a z0
    let bz := paddedMatEval shape shape.r1cs.b z0
    let cz := paddedMatEval shape shape.r1cs.c z0
    let ePadM := E_star.extract 0 shape.paddedCons
    let wPadH := W_star.extract 0 shape.paddedVarsHalf
    let zFull := MLE.assembleSplitZ shape wPadH u X
    let rowComb := MLE.buildBoundMatrixRowComb shape (EqPoly.evals sp.rX) sp.rIn
    let bW := EqPoly.evals (MLE.liftPointMSB shape.numRoundsK (sp.rY.extract 1))
    let bE := EqPoly.evals (MLE.liftPointMSB shape.numRoundsK sp.rX)
    -- 1. tau hits zero of nonzero D_vec
    (MLE.eval (spartanResidualVec shape W_star E_star u X) sp.tau = 0) ∨
    -- 2. outer sumcheck mismatch at some round j < numRoundsX
    (∃ j : Fin shape.numRoundsX,
      let claim_j := sumcheckClaimAt UniPolyDeg3.eval proof.outerProof.polys sp.rX 0 j.val
      let pP := (proof.outerProof.polys[j.val]'(by omega)).toPolynomial claim_j
      let tP := outerRoundPoly
        (Sumcheck.foldBindFirst (EqPoly.evals sp.tau) sp.rX j.val)
        (Sumcheck.foldBindFirst az sp.rX j.val)
        (Sumcheck.foldBindFirst bz sp.rX j.val)
        (Sumcheck.foldBindFirst cz sp.rX j.val)
        (Sumcheck.foldBindFirst ePadM sp.rX j.val) u (2 ^ (shape.numRoundsX - 1 - j.val))
      pP ≠ tP ∧ pP.eval (sp.rX.getD j.val 0) = tP.eval (sp.rX.getD j.val 0) ∧
        pP.natDegree ≤ 3 ∧ tP.natDegree ≤ 3) ∨
    -- 3. inner_r linear combination collision (degree ≤ 2)
    ((proof.vA ≠ MLE.eval az sp.rX ∨ proof.vB ≠ MLE.eval bz sp.rX ∨ proof.vC ≠ MLE.eval cz sp.rX) ∧
      (proof.vA - MLE.eval az sp.rX) + sp.rIn * (proof.vB - MLE.eval bz sp.rX) +
        sp.rIn * sp.rIn * (proof.vC - MLE.eval cz sp.rX) = 0) ∨
    -- 4. inner sumcheck mismatch at some round j < numRoundsY
    (∃ j : Fin shape.numRoundsY,
      let claim_j := sumcheckClaimAt UniPolyDeg2.eval proof.innerProof.polys sp.rY
        (proof.vA + sp.rIn * proof.vB + sp.rIn * sp.rIn * proof.vC) j.val
      let pP := (proof.innerProof.polys[j.val]'(by omega)).toPolynomial claim_j
      let tP := productRoundPoly
        (Sumcheck.foldBindFirst rowComb sp.rY j.val)
        (Sumcheck.foldBindFirst zFull sp.rY j.val) (2 ^ (shape.numRoundsY - 1 - j.val))
      pP ≠ tP ∧ pP.eval (sp.rY.getD j.val 0) = tP.eval (sp.rY.getD j.val 0) ∧
        pP.natDegree ≤ 2 ∧ tP.natDegree ≤ 2) ∨
    -- 5. batch_beta linear combination collision (degree ≤ 1)
    ((proof.vW ≠ MLE.eval wPadH (sp.rY.extract 1) ∨ proof.vE ≠ MLE.eval ePadM sp.rX) ∧
      (proof.vW - MLE.eval wPadH (sp.rY.extract 1)) + sp.beta * (proof.vE - MLE.eval ePadM sp.rX) = 0) ∨
    -- 6. batch sumcheck mismatch at some round j < numRoundsK
    (∃ j : Fin shape.numRoundsK,
      let claim_j := sumcheckClaimAt UniPolyDeg2.eval proof.batchProof.polys sp.rU
        (proof.vW + sp.beta * proof.vE) j.val
      let pP := (proof.batchProof.polys[j.val]'(by omega)).toPolynomial claim_j
      let tP := batchRoundPoly
        (Sumcheck.foldBindFirst W_star sp.rU j.val)
        (Sumcheck.foldBindFirst E_star sp.rU j.val)
        (Sumcheck.foldBindFirst bW sp.rU j.val)
        (Sumcheck.foldBindFirst bE sp.rU j.val) sp.beta (2 ^ (shape.numRoundsK - 1 - j.val))
      pP ≠ tP ∧ pP.eval (sp.rU.getD j.val 0) = tP.eval (sp.rU.getD j.val 0) ∧
        pP.natDegree ≤ 2 ∧ tP.natDegree ≤ 2) ∨
    -- 7. alpha linear combination collision (degree ≤ 1)
    ((proof.wU ≠ MLE.eval W_star sp.rU ∨ proof.eU ≠ MLE.eval E_star sp.rU) ∧
      (proof.wU - MLE.eval W_star sp.rU) + sp.alpha * (proof.eU - MLE.eval E_star sp.rU) = 0) := by
  dsimp only
  set z0 := R1CSShape.assembleRelaxed (W_star.extract 0 shape.numAux) u X
  set az := paddedMatEval shape shape.r1cs.a z0
  set bz := paddedMatEval shape shape.r1cs.b z0
  set cz := paddedMatEval shape shape.r1cs.c z0
  set ePadM := E_star.extract 0 shape.paddedCons
  set wPadH := W_star.extract 0 shape.paddedVarsHalf
  set zFull := MLE.assembleSplitZ shape wPadH u X
  set rowComb := MLE.buildBoundMatrixRowComb shape (EqPoly.evals sp.rX) sp.rIn
  set bW := EqPoly.evals (MLE.liftPointMSB shape.numRoundsK (sp.rY.extract 1))
  set bE := EqPoly.evals (MLE.liftPointMSB shape.numRoundsK sp.rX)
  have hKey := shape.ipaKeySize_eq_pow2
  have hConsEq := shape.paddedCons_eq_pow2.1
  have hVarsEq := shape.paddedVarsHalf_eq_pow2.1
  have hTwoVarsEq := shape.two_paddedVarsHalf_eq_pow2
  have hEqTauSz : (EqPoly.evals sp.tau).size = 2 ^ shape.numRoundsX := by rw [EqPoly.evals_size, hTauSz]
  have hAzSz : az.size = 2 ^ shape.numRoundsX := paddedMatEval_size shape shape.r1cs.a z0
  have hBzSz : bz.size = 2 ^ shape.numRoundsX := paddedMatEval_size shape shape.r1cs.b z0
  have hCzSz : cz.size = 2 ^ shape.numRoundsX := paddedMatEval_size shape shape.r1cs.c z0
  have hESzM : ePadM.size = 2 ^ shape.numRoundsX := by simp [ePadM, hESz, hConsEq]; omega
  have hWSzH : wPadH.size = shape.paddedVarsHalf := by simp [wPadH, hWSz]; omega
  have hRowSz : rowComb.size = 2 ^ shape.numRoundsY := by rw [MLE.buildBoundMatrixRowComb_size, hTwoVarsEq]
  have hZFullSz : zFull.size = 2 ^ shape.numRoundsY := by
    unfold zFull MLE.assembleSplitZ
    simp only [Array.size_append, MLE.padPow2Zero_size, hWSzH]
    have := shape.paddedVarsHalf_eq_pow2.2.2.1
    rw [← hTwoVarsEq]; simp [hXSz]; omega
  have hrY1Sz : (sp.rY.extract 1).size = shape.numRoundsW := by
    simp [hRYSz, R1CSShape.numRoundsY]
  have hLiftWSz : (MLE.liftPointMSB shape.numRoundsK (sp.rY.extract 1)).size = shape.numRoundsK := by
    unfold MLE.liftPointMSB; split_ifs <;> simp [hrY1Sz] <;> omega
  have hLiftESz : (MLE.liftPointMSB shape.numRoundsK sp.rX).size = shape.numRoundsK := by
    unfold MLE.liftPointMSB; split_ifs <;> simp [hRXSz] <;> omega
  have hbWSz : bW.size = 2 ^ shape.numRoundsK := by rw [EqPoly.evals_size, hLiftWSz]
  have hbESz : bE.size = 2 ^ shape.numRoundsK := by rw [EqPoly.evals_size, hLiftESz]
  -- Helper for the common Stage-3 + Stage-4 branch (`proof.vW ≠ hW ∨ proof.vE ≠ hE`):
  have hStage34 : (proof.vW ≠ MLE.eval wPadH (sp.rY.extract 1) ∨ proof.vE ≠ MLE.eval ePadM sp.rX) →
      ((proof.vW ≠ MLE.eval wPadH (sp.rY.extract 1) ∨ proof.vE ≠ MLE.eval ePadM sp.rX) ∧
        (proof.vW - MLE.eval wPadH (sp.rY.extract 1)) + sp.beta * (proof.vE - MLE.eval ePadM sp.rX) = 0) ∨
      (∃ j : Fin shape.numRoundsK,
        let claim_j := sumcheckClaimAt UniPolyDeg2.eval proof.batchProof.polys sp.rU
          (proof.vW + sp.beta * proof.vE) j.val
        let pP := (proof.batchProof.polys[j.val]'(by omega)).toPolynomial claim_j
        let tP := batchRoundPoly
          (Sumcheck.foldBindFirst W_star sp.rU j.val)
          (Sumcheck.foldBindFirst E_star sp.rU j.val)
          (Sumcheck.foldBindFirst bW sp.rU j.val)
          (Sumcheck.foldBindFirst bE sp.rU j.val) sp.beta (2 ^ (shape.numRoundsK - 1 - j.val))
        pP ≠ tP ∧ pP.eval (sp.rU.getD j.val 0) = tP.eval (sp.rU.getD j.val 0) ∧
          pP.natDegree ≤ 2 ∧ tP.natDegree ≤ 2) ∨
      ((proof.wU ≠ MLE.eval W_star sp.rU ∨ proof.eU ≠ MLE.eval E_star sp.rU) ∧
        (proof.wU - MLE.eval W_star sp.rU) + sp.alpha * (proof.eU - MLE.eval E_star sp.rU) = 0) := by
    intro hNeWE
    by_cases hBetaHit : (proof.vW - MLE.eval wPadH (sp.rY.extract 1)) + sp.beta * (proof.vE - MLE.eval ePadM sp.rX) = 0
    · exact Or.inl ⟨hNeWE, hBetaHit⟩
    · right
      by_cases hWU : proof.wU = MLE.eval W_star sp.rU ∧ proof.eU = MLE.eval E_star sp.rU
      · left
        -- Batch sumcheck mismatch!
        have hWInner : MLE.innerProd W_star bW = MLE.eval wPadH (sp.rY.extract 1) := by
          have h := innerProd_eqPoly_liftPointMSB W_star (sp.rY.extract 1) shape.numRoundsK hWSz (by omega)
          rwa [hrY1Sz, ← hVarsEq] at h
        have hEInner : MLE.innerProd E_star bE = MLE.eval ePadM sp.rX := by
          have h := innerProd_eqPoly_liftPointMSB E_star sp.rX shape.numRoundsK hESz (by omega)
          rwa [hRXSz, ← hConsEq] at h
        have hNe0 : proof.vW + sp.beta * proof.vE ≠
            batchSumOf (Sumcheck.foldBindFirst W_star sp.rU 0) (Sumcheck.foldBindFirst E_star sp.rU 0)
              (Sumcheck.foldBindFirst bW sp.rU 0) (Sumcheck.foldBindFirst bE sp.rU 0) sp.beta (2 ^ (shape.numRoundsK - 0)) := by
          dsimp only [Sumcheck.foldBindFirst]
          rw [Nat.sub_zero, batchSumOf_eq_innerProd W_star E_star bW bE sp.beta _ hWSz hESz hbWSz hbESz,
            hWInner, hEInner]
          intro hEq; apply hBetaHit; linear_combination hEq
        have hEndEq : sumcheckClaimFold UniPolyDeg2.eval proof.batchProof.polys 0 sp.rU.toList
              (proof.vW + sp.beta * proof.vE) =
            batchSumOf (Sumcheck.foldBindFirst W_star sp.rU shape.numRoundsK)
              (Sumcheck.foldBindFirst E_star sp.rU shape.numRoundsK)
              (Sumcheck.foldBindFirst bW sp.rU shape.numRoundsK)
              (Sumcheck.foldBindFirst bE sp.rU shape.numRoundsK) sp.beta (2 ^ (shape.numRoundsK - shape.numRoundsK)) := by
          rw [hBatchEq, hWU.1, hWU.2]
          dsimp only [batchSumOf]
          rw [Nat.sub_self, pow_zero, Finset.range_one, Finset.sum_singleton,
            Sumcheck.foldBindFirst_end_eval W_star sp.rU hWSz hRUSz,
            Sumcheck.foldBindFirst_end_eval bW sp.rU hbWSz hRUSz,
            Sumcheck.foldBindFirst_end_eval E_star sp.rU hESz hRUSz,
            Sumcheck.foldBindFirst_end_eval bE sp.rU hbESz hRUSz,
            MLE.eval_eqPoly_evals _ _ (by rw [hLiftWSz, hRUSz]),
            MLE.eval_eqPoly_evals _ _ (by rw [hLiftESz, hRUSz])]
          ring
        have hSzDbl : ∀ (v : Array F) (hv : v.size = 2 ^ shape.numRoundsK) (j : Nat) (hj : j < shape.numRoundsK),
            (Sumcheck.foldBindFirst v sp.rU j).size = 2 * 2 ^ (shape.numRoundsK - 1 - j) := fun v hv j hj => by
          rw [Sumcheck.foldBindFirst_size v sp.rU hv (by omega) (by omega),
            show shape.numRoundsK - j = (shape.numRoundsK - 1 - j) + 1 by omega, Nat.pow_succ']
        obtain ⟨j, hj, hneP, hevP⟩ := sumcheck_mismatch_step_pure UniPolyDeg2.eval UniPolyDeg2.toPolynomial
          UniPolyDeg2.toPolynomial_eval_zero_add_one UniPolyDeg2.toPolynomial_eval
          shape.numRoundsK (proof.vW + sp.beta * proof.vE) proof.batchProof.polys sp.rU hBatSz hRUSz
          (fun j => batchSumOf (Sumcheck.foldBindFirst W_star sp.rU j) (Sumcheck.foldBindFirst E_star sp.rU j)
            (Sumcheck.foldBindFirst bW sp.rU j) (Sumcheck.foldBindFirst bE sp.rU j) sp.beta (2 ^ (shape.numRoundsK - j)))
          (fun j => batchRoundPoly (Sumcheck.foldBindFirst W_star sp.rU j) (Sumcheck.foldBindFirst E_star sp.rU j)
            (Sumcheck.foldBindFirst bW sp.rU j) (Sumcheck.foldBindFirst bE sp.rU j) sp.beta (2 ^ (shape.numRoundsK - 1 - j)))
          (fun j hj => by
            rw [batchRoundPoly_eval_zero_add_one,
              show 2 * 2 ^ (shape.numRoundsK - 1 - j) = 2 ^ (shape.numRoundsK - j) by
                rw [show shape.numRoundsK - j = (shape.numRoundsK - 1 - j) + 1 by omega, Nat.pow_succ']])
          (fun j hj => by
            rw [batchRoundPoly_eval _ _ _ _ _ _ (hSzDbl W_star hWSz j hj) (hSzDbl E_star hESz j hj)
              (hSzDbl bW hbWSz j hj) (hSzDbl bE hbESz j hj)]
            simp only [Sumcheck.foldBindFirst, show j < sp.rU.size by omega, ↓reduceDIte,
              show shape.numRoundsK - 1 - j = shape.numRoundsK - (j + 1) by omega])
          hNe0 hEndEq
        refine ⟨⟨j, hj⟩, hneP, ?_, UniPolyDeg2.toPolynomial_natDegree_le _ _, batchRoundPoly_natDegree_le ..⟩
        simpa [Array.getD, show j < sp.rU.size by omega] using hevP
      · right
        have hNeWU : proof.wU ≠ MLE.eval W_star sp.rU ∨ proof.eU ≠ MLE.eval E_star sp.rU := by
          by_contra hBoth; push Not at hBoth; exact hWU hBoth
        have hEvW : MLE.innerProd W_star (EqPoly.evals sp.rU) = MLE.eval W_star sp.rU :=
          (MLE.eval_eq_dot_evals W_star sp.rU (by rw [hWSz, hRUSz])).symm
        have hEvE : MLE.innerProd E_star (EqPoly.evals sp.rU) = MLE.eval E_star sp.rU :=
          (MLE.eval_eq_dot_evals E_star sp.rU (by rw [hESz, hRUSz])).symm
        rw [hEvW, hEvE] at hAlphaEq
        exact ⟨hNeWU, by linear_combination -hAlphaEq⟩
  -- Top of the 7-way ladder:
  by_cases hTauZero : MLE.eval (spartanResidualVec shape W_star E_star u X) sp.tau = 0
  · exact Or.inl hTauZero
  · right
    by_cases hOuterEvals : proof.vA = MLE.eval az sp.rX ∧ proof.vB = MLE.eval bz sp.rX ∧
        proof.vC = MLE.eval cz sp.rX ∧ proof.vE = MLE.eval ePadM sp.rX
    · left
      -- Outer sumcheck mismatch!
      have hNe0 : (0 : F) ≠ outerSumOf (Sumcheck.foldBindFirst (EqPoly.evals sp.tau) sp.rX 0)
          (Sumcheck.foldBindFirst az sp.rX 0) (Sumcheck.foldBindFirst bz sp.rX 0)
          (Sumcheck.foldBindFirst cz sp.rX 0) (Sumcheck.foldBindFirst ePadM sp.rX 0) u (2 ^ (shape.numRoundsX - 0)) := by
        dsimp only [Sumcheck.foldBindFirst]
        rw [Nat.sub_zero, outerSumOf_eq_mle_eval_D shape W_star E_star u X sp.tau hTauSz]
        exact Ne.symm hTauZero
      have hEndEq : sumcheckClaimFold UniPolyDeg3.eval proof.outerProof.polys 0 sp.rX.toList 0 =
          outerSumOf (Sumcheck.foldBindFirst (EqPoly.evals sp.tau) sp.rX shape.numRoundsX)
            (Sumcheck.foldBindFirst az sp.rX shape.numRoundsX) (Sumcheck.foldBindFirst bz sp.rX shape.numRoundsX)
            (Sumcheck.foldBindFirst cz sp.rX shape.numRoundsX) (Sumcheck.foldBindFirst ePadM sp.rX shape.numRoundsX)
            u (2 ^ (shape.numRoundsX - shape.numRoundsX)) := by
        rw [hOuterEq, hOuterEvals.1, hOuterEvals.2.1, hOuterEvals.2.2.1, hOuterEvals.2.2.2]
        dsimp only [outerSumOf]
        rw [Nat.sub_self, pow_zero, Finset.range_one, Finset.sum_singleton,
          Sumcheck.foldBindFirst_end_eval (EqPoly.evals sp.tau) sp.rX hEqTauSz hRXSz,
          Sumcheck.foldBindFirst_end_eval az sp.rX hAzSz hRXSz,
          Sumcheck.foldBindFirst_end_eval bz sp.rX hBzSz hRXSz,
          Sumcheck.foldBindFirst_end_eval cz sp.rX hCzSz hRXSz,
          Sumcheck.foldBindFirst_end_eval ePadM sp.rX hESzM hRXSz,
          MLE.eval_eqPoly_evals sp.tau sp.rX (by omega)]
      have hSzDbl : ∀ (v : Array F) (hv : v.size = 2 ^ shape.numRoundsX) (j : Nat) (hj : j < shape.numRoundsX),
          (Sumcheck.foldBindFirst v sp.rX j).size = 2 * 2 ^ (shape.numRoundsX - 1 - j) := fun v hv j hj => by
        rw [Sumcheck.foldBindFirst_size v sp.rX hv (by omega) (by omega),
          show shape.numRoundsX - j = (shape.numRoundsX - 1 - j) + 1 by omega, Nat.pow_succ']
      obtain ⟨j, hj, hneP, hevP⟩ := sumcheck_mismatch_step_pure UniPolyDeg3.eval UniPolyDeg3.toPolynomial
        UniPolyDeg3.toPolynomial_eval_zero_add_one UniPolyDeg3.toPolynomial_eval
        shape.numRoundsX 0 proof.outerProof.polys sp.rX hOutSz hRXSz
        (fun j => outerSumOf (Sumcheck.foldBindFirst (EqPoly.evals sp.tau) sp.rX j)
          (Sumcheck.foldBindFirst az sp.rX j) (Sumcheck.foldBindFirst bz sp.rX j)
          (Sumcheck.foldBindFirst cz sp.rX j) (Sumcheck.foldBindFirst ePadM sp.rX j) u (2 ^ (shape.numRoundsX - j)))
        (fun j => outerRoundPoly (Sumcheck.foldBindFirst (EqPoly.evals sp.tau) sp.rX j)
          (Sumcheck.foldBindFirst az sp.rX j) (Sumcheck.foldBindFirst bz sp.rX j)
          (Sumcheck.foldBindFirst cz sp.rX j) (Sumcheck.foldBindFirst ePadM sp.rX j) u (2 ^ (shape.numRoundsX - 1 - j)))
        (fun j hj => by
          rw [outerRoundPoly_eval_zero_add_one,
            show 2 * 2 ^ (shape.numRoundsX - 1 - j) = 2 ^ (shape.numRoundsX - j) by
              rw [show shape.numRoundsX - j = (shape.numRoundsX - 1 - j) + 1 by omega, Nat.pow_succ']])
        (fun j hj => by
          rw [outerRoundPoly_eval _ _ _ _ _ _ _ (hSzDbl _ hEqTauSz j hj) (hSzDbl az hAzSz j hj)
            (hSzDbl bz hBzSz j hj) (hSzDbl cz hCzSz j hj) (hSzDbl ePadM hESzM j hj)]
          simp only [Sumcheck.foldBindFirst, show j < sp.rX.size by omega, ↓reduceDIte,
            show shape.numRoundsX - 1 - j = shape.numRoundsX - (j + 1) by omega])
        hNe0 hEndEq
      refine ⟨⟨j, hj⟩, hneP, ?_, UniPolyDeg3.toPolynomial_natDegree_le _ _, outerRoundPoly_natDegree_le ..⟩
      simpa [Array.getD, show j < sp.rX.size by omega] using hevP
    · right
      by_cases hABC : proof.vA ≠ MLE.eval az sp.rX ∨ proof.vB ≠ MLE.eval bz sp.rX ∨ proof.vC ≠ MLE.eval cz sp.rX
      · by_cases hrInHit : (proof.vA - MLE.eval az sp.rX) + sp.rIn * (proof.vB - MLE.eval bz sp.rX) +
            sp.rIn * sp.rIn * (proof.vC - MLE.eval cz sp.rX) = 0
        · exact Or.inl ⟨hABC, hrInHit⟩
        · right
          by_cases hvW : proof.vW = MLE.eval wPadH (sp.rY.extract 1)
          · left
            -- Inner sumcheck mismatch!
            have hNe0 : proof.vA + sp.rIn * proof.vB + sp.rIn * sp.rIn * proof.vC ≠
                MLE.innerProd (Sumcheck.foldBindFirst rowComb sp.rY 0) (Sumcheck.foldBindFirst zFull sp.rY 0) := by
              dsimp only [Sumcheck.foldBindFirst]
              rw [innerProd_buildBoundMatrixRowComb_splitZ_padH shape hwf W_star u X sp.rX sp.rIn hWSz hXSz hRXSz]
              intro hEq; apply hrInHit; linear_combination hEq
            have hEndEq : sumcheckClaimFold UniPolyDeg2.eval proof.innerProof.polys 0 sp.rY.toList
                  (proof.vA + sp.rIn * proof.vB + sp.rIn * sp.rIn * proof.vC) =
                MLE.innerProd (Sumcheck.foldBindFirst rowComb sp.rY shape.numRoundsY)
                  (Sumcheck.foldBindFirst zFull sp.rY shape.numRoundsY) := by
              have hSparse := MLE.eval_sparseABC_mul_splitZ shape wPadH u X sp.rX sp.rY sp.rIn hwf
                (le_of_eq hWSzH) (by rw [hXSz]; exact shape.paddedVarsHalf_eq_pow2.2.2.1) hRXSz hRYSz
              dsimp only at hSparse
              cases hABC_eq : MLE.evalSparseABC shape sp.rX sp.rY with
              | mk eA rest =>
                rcases rest with ⟨eB, eC⟩
                rw [hABC_eq] at hInnerEq hSparse
                dsimp only at hInnerEq hSparse
                rw [hInnerEq, hvW]
                have hSparse' : (eA + sp.rIn * eB + sp.rIn * sp.rIn * eC) *
                    (((1 : F) - sp.rY[0]'hRYPos) * MLE.eval wPadH (sp.rY.extract 1) +
                      sp.rY[0]'hRYPos * MLE.evalUX u X (sp.rY.extract 1)) =
                    MLE.eval rowComb sp.rY * MLE.eval zFull sp.rY := by
                  simpa [sq, Array.extract] using hSparse
                rw [hSparse', MLE.innerProd_eq_sum_range,
                  Sumcheck.foldBindFirst_size rowComb sp.rY hRowSz le_rfl (by omega),
                  Sumcheck.foldBindFirst_size zFull sp.rY hZFullSz le_rfl (by omega),
                  Nat.sub_self, pow_zero, min_self, Finset.range_one, Finset.sum_singleton,
                  Sumcheck.foldBindFirst_end_eval rowComb sp.rY hRowSz hRYSz,
                  Sumcheck.foldBindFirst_end_eval zFull sp.rY hZFullSz hRYSz]
            have hSzDbl : ∀ (v : Array F) (hv : v.size = 2 ^ shape.numRoundsY) (j : Nat) (hj : j < shape.numRoundsY),
                (Sumcheck.foldBindFirst v sp.rY j).size = 2 * 2 ^ (shape.numRoundsY - 1 - j) := fun v hv j hj => by
              rw [Sumcheck.foldBindFirst_size v sp.rY hv (by omega) (by omega),
                show shape.numRoundsY - j = (shape.numRoundsY - 1 - j) + 1 by omega, Nat.pow_succ']
            obtain ⟨j, hj, hneP, hevP⟩ := sumcheck_mismatch_step_pure UniPolyDeg2.eval UniPolyDeg2.toPolynomial
              UniPolyDeg2.toPolynomial_eval_zero_add_one UniPolyDeg2.toPolynomial_eval
              shape.numRoundsY (proof.vA + sp.rIn * proof.vB + sp.rIn * sp.rIn * proof.vC)
              proof.innerProof.polys sp.rY hInSz hRYSz
              (fun j => MLE.innerProd (Sumcheck.foldBindFirst rowComb sp.rY j) (Sumcheck.foldBindFirst zFull sp.rY j))
              (fun j => productRoundPoly (Sumcheck.foldBindFirst rowComb sp.rY j)
                (Sumcheck.foldBindFirst zFull sp.rY j) (2 ^ (shape.numRoundsY - 1 - j)))
              (fun j hj => productRoundPoly_eval_zero_add_one _ _ _
                (hSzDbl rowComb hRowSz j hj) (hSzDbl zFull hZFullSz j hj))
              (fun j hj => by
                rw [productRoundPoly_eval _ _ _ (hSzDbl rowComb hRowSz j hj) (hSzDbl zFull hZFullSz j hj)]
                simp only [Sumcheck.foldBindFirst, show j < sp.rY.size by omega, ↓reduceDIte])
              hNe0 hEndEq
            refine ⟨⟨j, hj⟩, hneP, ?_, UniPolyDeg2.toPolynomial_natDegree_le _ _, productRoundPoly_natDegree_le ..⟩
            simpa [Array.getD, show j < sp.rY.size by omega] using hevP
          · exact Or.inr (hStage34 (Or.inl hvW))
      · have hvE : proof.vE ≠ MLE.eval ePadM sp.rX := by
          intro hE; apply hOuterEvals
          push Not at hABC
          exact ⟨hABC.1, hABC.2.1, hABC.2.2, hE⟩
        exact Or.inr (Or.inr (hStage34 (Or.inr hvE)))

/-! ### Section D: `spartanStage4ExtractRun_{primary,secondary}_fail_le` and Full Birthday Assembly -/

/-- Unpacks `runView pp detProver t = some v` into a full `PureBoundaryTrace` plus `decodeBoundary`,
`boundaryClean`, projection, answer list, and `runDetState` state equality. -/
lemma runView_unpack_trace {arity : Nat} {UserH : Type}
    (pp : PublicParams arity UserH)
    (detProver : OracleComp NovaROSpec (Nat × Vector VestaFp arity × CompressedSNARK arity))
    {t : List NovaROAns} {v : BoundaryRunView arity}
    (hRun : runView pp detProver t = some v) :
    ∃ ns z0 p stP stV logV ds,
      PureBoundaryTrace pp detProver t ns z0 p stP stV logV v.2.1 ds ∧
      decodeBoundary pp.shapePrimary pp.shapeSecondary (logV.toList.filterMap stV.2.1) stV.2.2.toList = some v.2.1 ∧
      boundaryClean v.2.1 stV.2.2.toList = true ∧
      v.1 = (ns, z0, eraseCompressedSNARK p) ∧
      v.2.2.2 = stV.2.2.toList ∧
      (runDetState projNovaROAns t (detCompressedSNARKROMGame pp detProver) (∅, fun _ => none, #[])).2 = stV := by
  dsimp only [runView] at hRun
  obtain ⟨ns, z0, p, stP, stV, logV, ds, htr, _, _, _⟩ :=
    decodeView_pureViewValid_tape pp detProver t rfl rfl hRun
  have hDetSt : runDetState projNovaROAns t (detCompressedSNARKROMGame pp detProver) (∅, fun _ => none, #[]) =
      (some ((ns, z0, p), (ns, z0, eraseCompressedSNARK p), logV.toList), stV) := by
    dsimp only [runDetState, detCompressedSNARKROMGame]
    have hPrv := htr.prover_run; dsimp only [runDetState] at hPrv
    rw [simulateQ_bind, StateT.run_bind, Id.run_bind, hPrv]; dsimp only
    rw [simulateQ_bind, StateT.run_bind, Id.run_bind]
    have hVer := simulateQ_withVerifierForkQueriesDet projNovaROAns t (romVerifyCompressedSNARKFull pp p ns z0) stP
    rw [htr.verifier_run] at hVer; dsimp only at hVer; rw [hVer]; rfl
  have hEval : evalDetPure projNovaROAns (detCompressedSNARKROMGame pp detProver) t =
      (some ((ns, z0, p), (ns, z0, eraseCompressedSNARK p), logV.toList.filterMap stV.2.1), stV.2.2.toList) := by
    dsimp only [evalDetPure]
    have hDetSt' : ((simulateQ (detStepROTape projNovaROAns t) (detCompressedSNARKROMGame pp detProver)).run
        (∅, fun _ => none, #[])).run = (some ((ns, z0, p), (ns, z0, eraseCompressedSNARK p), logV.toList), stV) := hDetSt
    rw [hDetSt']; rfl
  rw [hEval] at hRun
  dsimp only [decodeView, Option.map] at hRun
  cases hD : decodeBoundary pp.shapePrimary pp.shapeSecondary (logV.toList.filterMap stV.2.1) stV.2.2.toList with
  | none => simp only [hD, bind, Option.bind] at hRun; cases hRun
  | some d =>
      simp only [hD, bind, Option.bind] at hRun
      cases hDS : decodeBoundarySamples pp.shapePrimary pp.shapeSecondary (logV.toList.filterMap stV.2.1) stV.2.2.toList with
      | none => simp only [hDS] at hRun; cases hRun
      | some ds' =>
          simp only [hDS] at hRun
          split_ifs at hRun with hCl
          · injection hRun with hv; subst hv
            exact ⟨ns, z0, p, stP, stV, logV, ds, htr, hD, hCl, rfl, rfl, congrArg Prod.snd hDetSt⟩

/-- Pairwise strict monotonicity of `spartanRatchetChain` implies `s + 1 < stV.2.2.size` for every
Stages 1–3 + `alpha` slot `s`, because `s < sp.cSlot < stV.2.2.size`. -/
lemma spartan_stages123_strict_lt {F : Type} {shape : R1CSShape F} {sp : DecodedSpartan F}
    {stV : DetROState NovaROSpec.Domain NovaROAns NovaROSpec}
    (hPw : (spartanRatchetChain sp).Pairwise (· < ·))
    (hRXLen : sp.rXSlots.length = shape.numRoundsX)
    (hRYLen : sp.rYSlots.length = shape.numRoundsY)
    (hRULen : sp.rUSlots.length = shape.numRoundsK)
    (hCLt : sp.cSlot < stV.2.2.size) :
    sp.tauSlot + 1 < stV.2.2.size ∧
    (∀ j (_hj : j < shape.numRoundsX), sp.rXSlots.getD j 0 + 1 < stV.2.2.size) ∧
    sp.rInSlot + 1 < stV.2.2.size ∧
    (∀ j (_hj : j < shape.numRoundsY), sp.rYSlots.getD j 0 + 1 < stV.2.2.size) ∧
    sp.betaSlot + 1 < stV.2.2.size ∧
    (∀ j (_hj : j < shape.numRoundsK), sp.rUSlots.getD j 0 + 1 < stV.2.2.size) ∧
    sp.alphaSlot + 1 < stV.2.2.size := by
  have hLtC : ∀ s, s ∈ ([sp.tauSlot] ++ sp.rXSlots ++ [sp.rInSlot] ++ sp.rYSlots ++
      [sp.betaSlot] ++ sp.rUSlots ++ [sp.alphaSlot]) → s < sp.cSlot := by
    intro s hs
    have hApp : spartanRatchetChain sp =
        ([sp.tauSlot] ++ sp.rXSlots ++ [sp.rInSlot] ++ sp.rYSlots ++ [sp.betaSlot] ++ sp.rUSlots ++ [sp.alphaSlot]) ++
        ([sp.wSlot] ++ sp.uSlots ++ [sp.cSlot]) := by
      simp [spartanRatchetChain, List.append_assoc]
    rw [hApp] at hPw
    exact (List.pairwise_append.mp hPw).2.2 s hs sp.cSlot (by simp)
  refine ⟨by have := hLtC sp.tauSlot (by simp); omega,
    fun j hj => ?_, by have := hLtC sp.rInSlot (by simp); omega,
    fun j hj => ?_, by have := hLtC sp.betaSlot (by simp); omega,
    fun j hj => ?_, by have := hLtC sp.alphaSlot (by simp); omega⟩
  · have hGet : sp.rXSlots.getD j 0 = sp.rXSlots[j]'(by omega) := by
      simp [List.getD, List.getElem?_eq_getElem (by omega : j < sp.rXSlots.length)]
    rw [hGet]; have := hLtC (sp.rXSlots[j]'(by omega)) (by simp [List.getElem_mem]); omega
  · have hGet : sp.rYSlots.getD j 0 = sp.rYSlots[j]'(by omega) := by
      simp [List.getD, List.getElem?_eq_getElem (by omega : j < sp.rYSlots.length)]
    rw [hGet]; have := hLtC (sp.rYSlots[j]'(by omega)) (by simp [List.getElem_mem]); omega
  · have hGet : sp.rUSlots.getD j 0 = sp.rUSlots[j]'(by omega) := by
      simp [List.getD, List.getElem?_eq_getElem (by omega : j < sp.rUSlots.length)]
    rw [hGet]; have := hLtC (sp.rUSlots[j]'(by omega)) (by simp [List.getElem_mem]); omega

private lemma tapeInv_getElem?_eq_pref {stV : DetROState NovaROSpec.Domain NovaROAns NovaROSpec}
    {pref tail : List NovaROAns} {i : Nat}
    (hInv : TapeInv projNovaROAns (pref ++ tail) stV) (hiSt : i < stV.2.2.size) (hiPref : i < pref.length) :
    stV.2.2.toList[i]?.getD default = pref[i]?.getD default := by
  have h := hInv.2.2.1 i hiSt
  rw [← Array.getElem?_toList] at h
  rw [h, Option.getD_some, List.getElem?_append_left hiPref]

/-- Under a prefill split at slot `b`, any two runs `res₀, res₁` in support with the same ancestor
ratchet slot `a < b` produce the SAME single-squeeze challenge at `a`. -/
lemma ancestor_single_eq_of_prefill {F : Type}
    (modLimbs : Limbs4) (ofCanonical : Limbs4 → F)
    {stV₀ stV₁ : DetROState NovaROSpec.Domain NovaROAns NovaROSpec}
    {pref tail₀ tail₁ : List NovaROAns} {b a E_len : Nat}
    (hPrefLen : pref.length = b + 1) (ha : a < b) (hE : transcriptSqueezeMaxAttempts ≤ E_len)
    (hInv0 : TapeInv projNovaROAns (pref ++ tail₀) stV₀)
    (hInv1 : TapeInv projNovaROAns (pref ++ tail₁) stV₁)
    (ha0 : a < stV₀.2.2.size) (ha1 : a < stV₁.2.2.size)
    (tapeA : List NovaROAns) (hLenA : tapeA.length = E_len)
    (hAg0 : ∀ j (hj : j < E_len),
      let q : NovaROSpec.Domain := Sum.inl (encodeExpandQueryBytes transcriptExpandDomainTag
        (pref[a]?.getD default).1 (UInt64.ofNat j))
      stV₀.1 q = none ∨ stV₀.1 q = some (tapeA[j]'(by omega)).1)
    (hAg1 : ∀ j (hj : j < E_len),
      let q : NovaROSpec.Domain := Sum.inl (encodeExpandQueryBytes transcriptExpandDomainTag
        (pref[a]?.getD default).1 (UInt64.ofNat j))
      stV₁.1 q = none ∨ stV₁.1 q = some (tapeA[j]'(by omega)).1)
    {x₀ x₁ : F}
    (hCh0 : ∀ (tapeB : List NovaROAns) (hLenB : transcriptSqueezeMaxAttempts ≤ tapeB.length),
      (∀ k (hk : k < transcriptSqueezeMaxAttempts),
        let q : NovaROSpec.Domain := Sum.inl (encodeExpandQueryBytes transcriptExpandDomainTag
          (stV₀.2.2.toList[a]?.getD default).1 (UInt64.ofNat k))
        stV₀.1 q = none ∨ stV₀.1 q = some (tapeB[k]'(by omega)).1) →
      ∃ rest, firstAcceptedFromTape modLimbs ofCanonical false transcriptSqueezeMaxAttempts tapeB = some (x₀, rest))
    (hCh1 : ∀ (tapeB : List NovaROAns) (hLenB : transcriptSqueezeMaxAttempts ≤ tapeB.length),
      (∀ k (hk : k < transcriptSqueezeMaxAttempts),
        let q : NovaROSpec.Domain := Sum.inl (encodeExpandQueryBytes transcriptExpandDomainTag
          (stV₁.2.2.toList[a]?.getD default).1 (UInt64.ofNat k))
        stV₁.1 q = none ∨ stV₁.1 q = some (tapeB[k]'(by omega)).1) →
      ∃ rest, firstAcceptedFromTape modLimbs ofCanonical false transcriptSqueezeMaxAttempts tapeB = some (x₁, rest)) :
    x₀ = x₁ := by
  have hSeed0 : (stV₀.2.2.toList[a]?.getD default).1 = (pref[a]?.getD default).1 :=
    congrArg Prod.fst (tapeInv_getElem?_eq_pref hInv0 ha0 (by omega))
  have hSeed1 : (stV₁.2.2.toList[a]?.getD default).1 = (pref[a]?.getD default).1 :=
    congrArg Prod.fst (tapeInv_getElem?_eq_pref hInv1 ha1 (by omega))
  obtain ⟨r0, h0⟩ := hCh0 tapeA (by omega) fun k hk => by
    dsimp only; rw [hSeed0]; exact hAg0 k (lt_of_lt_of_le hk hE)
  obtain ⟨r1, h1⟩ := hCh1 tapeA (by omega) fun k hk => by
    dsimp only; rw [hSeed1]; exact hAg1 k (lt_of_lt_of_le hk hE)
  exact congrArg Prod.fst (Option.some.inj (h0.symm.trans h1))

private lemma prefill_ancestor_agree_st {γ : Type}
    {rem : OracleComp NovaROSpec γ}
    {stP stV : DetROState NovaROSpec.Domain NovaROAns NovaROSpec}
    {pref : List NovaROAns} {b E_len M : Nat}
    (hNoColl : ¬ BadDigestAtSlot b pref)
    (hCB : ∀ q ∈ expandKeys (pref[b]?.getD default).1 M, stP.1 q = none)
    {valsA valsB : List NovaROAns}
    (hLenA : valsA.length = (ancestorExpandKeys pref b E_len stP).length)
    (hLenB : valsB.length = M)
    {res : γ × DetROState NovaROSpec.Domain NovaROAns NovaROSpec}
    (hMem : res ∈ support ((simulateQ (lazyPrefillROImpl
      (insertPrefillKeys (insertPrefillKeys (fun _ => none) (ancestorExpandKeys pref b E_len stP) valsA)
        (expandKeys (pref[b]?.getD default).1 M) valsB)) rem).run stP))
    (hSt : res.2 = stV)
    {a : Nat} (ha : a < b) :
    let A_keys := ancestorExpandKeys pref b E_len stP
    let pA := insertPrefillKeys (fun _ => none) A_keys valsA
    ∀ j (hj : j < E_len),
      let q : NovaROSpec.Domain := Sum.inl (encodeExpandQueryBytes transcriptExpandDomainTag
        (pref[a]?.getD default).1 (UInt64.ofNat j))
      stV.1 q = none ∨
        stV.1 q = some ((effectiveExpandTape stP pA (pref[a]?.getD default).1 E_len)[j]'(by
          rw [effectiveExpandTape_length]; exact hj)).1 := by
  subst hSt
  exact prefill_ancestor_agree rem stP pref b E_len M hNoColl hCB valsA valsB hLenA hLenB hMem ha

/-- Under a prefill split at slot `b`, any two runs `res₀, res₁` in support with the same ancestor
`tauSlot = a < b` produce the SAME `tau` array (provided `n * 1024 ≤ E_len`). -/
lemma ancestor_tau_eq_of_prefill {F : Type}
    (modLimbs : Limbs4) (ofCanonical : Limbs4 → F) (n : Nat)
    {stV₀ stV₁ : DetROState NovaROSpec.Domain NovaROAns NovaROSpec}
    {pref tail₀ tail₁ : List NovaROAns} {b a E_len : Nat}
    (hPrefLen : pref.length = b + 1) (ha : a < b) (hE : n * transcriptSqueezeMaxAttempts ≤ E_len)
    (hInv0 : TapeInv projNovaROAns (pref ++ tail₀) stV₀)
    (hInv1 : TapeInv projNovaROAns (pref ++ tail₁) stV₁)
    (ha0 : a < stV₀.2.2.size) (ha1 : a < stV₁.2.2.size)
    (tapeA : List NovaROAns) (hLenA : tapeA.length = E_len)
    (hAg0 : ∀ j (hj : j < E_len),
      let q : NovaROSpec.Domain := Sum.inl (encodeExpandQueryBytes transcriptExpandDomainTag
        (pref[a]?.getD default).1 (UInt64.ofNat j))
      stV₀.1 q = none ∨ stV₀.1 q = some (tapeA[j]'(by omega)).1)
    (hAg1 : ∀ j (hj : j < E_len),
      let q : NovaROSpec.Domain := Sum.inl (encodeExpandQueryBytes transcriptExpandDomainTag
        (pref[a]?.getD default).1 (UInt64.ofNat j))
      stV₁.1 q = none ∨ stV₁.1 q = some (tapeA[j]'(by omega)).1)
    {tau₀ tau₁ : Array F}
    (hCh0 : ∀ (tapeB : List NovaROAns) (hLenB : n * transcriptSqueezeMaxAttempts ≤ tapeB.length),
      (∀ k (hk : k < n * transcriptSqueezeMaxAttempts),
        let q : NovaROSpec.Domain := Sum.inl (encodeExpandQueryBytes transcriptExpandDomainTag
          (stV₀.2.2.toList[a]?.getD default).1 (UInt64.ofNat k))
        stV₀.1 q = none ∨ stV₀.1 q = some (tapeB[k]'(by omega)).1) →
      ∃ rest, sampleSeqArrayFromTape modLimbs ofCanonical transcriptSqueezeMaxAttempts n tapeB = some (tau₀, rest))
    (hCh1 : ∀ (tapeB : List NovaROAns) (hLenB : n * transcriptSqueezeMaxAttempts ≤ tapeB.length),
      (∀ k (hk : k < n * transcriptSqueezeMaxAttempts),
        let q : NovaROSpec.Domain := Sum.inl (encodeExpandQueryBytes transcriptExpandDomainTag
          (stV₁.2.2.toList[a]?.getD default).1 (UInt64.ofNat k))
        stV₁.1 q = none ∨ stV₁.1 q = some (tapeB[k]'(by omega)).1) →
      ∃ rest, sampleSeqArrayFromTape modLimbs ofCanonical transcriptSqueezeMaxAttempts n tapeB = some (tau₁, rest)) :
    tau₀ = tau₁ := by
  have hSeed0 : (stV₀.2.2.toList[a]?.getD default).1 = (pref[a]?.getD default).1 :=
    congrArg Prod.fst (tapeInv_getElem?_eq_pref hInv0 ha0 (by omega))
  have hSeed1 : (stV₁.2.2.toList[a]?.getD default).1 = (pref[a]?.getD default).1 :=
    congrArg Prod.fst (tapeInv_getElem?_eq_pref hInv1 ha1 (by omega))
  obtain ⟨r0, h0⟩ := hCh0 tapeA (by omega) fun k hk => by
    dsimp only; rw [hSeed0]; exact hAg0 k (lt_of_lt_of_le hk hE)
  obtain ⟨r1, h1⟩ := hCh1 tapeA (by omega) fun k hk => by
    dsimp only; rw [hSeed1]; exact hAg1 k (lt_of_lt_of_le hk hE)
  exact congrArg Prod.fst (Option.some.inj (h0.symm.trans h1))

/-- Pure `ValidTauWitness` predicate attached to a fixed `(b_tau, pref_tau)` prefix:
`W_star` has padded length `2^k` and fails `SatRelaxedConstraints` on ANY run hitting `tauSlot = b_tau`
with prefix `pref_tau`. -/
def ValidTauWitness {arity : Nat} {UserH : Type} (ctx : SpartanBranchCtx arity UserH)
    (b_tau : Nat) (pref_tau : List NovaROAns) (W_star : RelaxedR1CSWitness ctx.F) : Prop :=
  letI := ctx.instFM
  W_star.W.size = 2 ^ ctx.shape.numRoundsK ∧
  W_star.E.size = 2 ^ ctx.shape.numRoundsK ∧
  ∀ tail v, runView ctx.pp ctx.detProver (pref_tau ++ tail) = some v →
    (ctx.getSp v.2.1).tauSlot = b_tau →
    ¬ ctx.shape.SatRelaxedConstraints
        (W_star.W.extract 0 ctx.shape.numAux) (W_star.E.extract 0 ctx.shape.numCons)
        (ctx.getUX v.1 v.2.1).1 (ctx.getUX v.1 v.2.1).2

/-- Helper bundle connecting a `SpartanBranchCtx` to its erased scalar SNARK projection,
`SpartanChallengesAgree`, and `SpartanStagesUniqueBeforeVal`. -/
structure StagesBranchExtra {arity : Nat} {UserH : Type} (ctx : SpartanBranchCtx arity UserH) where
  getErased : BoundaryProj arity → RelaxedR1CSSNARK Unit ctx.F
  erased_eq : ∀ ns z0 p, getErased (ns, z0, eraseCompressedSNARK p) = eraseSpartanSNARK (ctx.spProofOf p)
  hChAg : ∀ {t ns z0 p stP stV logV d ds},
    PureBoundaryTrace ctx.pp ctx.detProver t ns z0 p stP stV logV d ds →
    decodeBoundary ctx.pp.shapePrimary ctx.pp.shapeSecondary (logV.toList.filterMap stV.2.1) stV.2.2.toList = some d →
    SpartanChallengesAgree ctx.modLimbs ctx.ofCanonical ctx.shape stV (ctx.getSp d)
  hUniqS : SpartanStagesUniqueBeforeVal ctx.pp ctx.detProver ctx.shape ctx.getSp

/-- The 7 pure per-view algebraic events (parameterized by the deterministic `yStar`). -/
def Stages123EvTau {arity : Nat} {UserH : Type} (ctx : SpartanBranchCtx arity UserH)
    (yStar : Nat → List NovaROAns → Option (RelaxedR1CSWitness ctx.F)) (v : BoundaryRunView arity) : Prop :=
  letI := ctx.instFM
  let sp := ctx.getSp v.2.1
  let (u, x) := ctx.getUX v.1 v.2.1
  ∃ W_star, yStar sp.tauSlot (v.2.2.2.take (sp.tauSlot + 1)) = some W_star ∧
    MLE.eval (spartanResidualVec ctx.shape W_star.W W_star.E u x) sp.tau = 0

def Stages123EvRX {arity : Nat} {UserH : Type} (ctx : SpartanBranchCtx arity UserH)
    (ex : StagesBranchExtra ctx) (yStar : Nat → List NovaROAns → Option (RelaxedR1CSWitness ctx.F))
    (idx : Fin ctx.shape.numRoundsX) (v : BoundaryRunView arity) : Prop :=
  letI := ctx.instFM
  let sp := ctx.getSp v.2.1
  let (u, x) := ctx.getUX v.1 v.2.1
  let pr := ex.getErased v.1
  ∃ W_star, yStar sp.tauSlot (v.2.2.2.take (sp.tauSlot + 1)) = some W_star ∧
    ∃ hPol : idx.val < pr.outerProof.polys.size,
      let z0 := R1CSShape.assembleRelaxed (W_star.W.extract 0 ctx.shape.numAux) u x
      let az := paddedMatEval ctx.shape ctx.shape.r1cs.a z0
      let bz := paddedMatEval ctx.shape ctx.shape.r1cs.b z0
      let cz := paddedMatEval ctx.shape ctx.shape.r1cs.c z0
      let ePadM := W_star.E.extract 0 ctx.shape.paddedCons
      let claim_j := sumcheckClaimAt UniPolyDeg3.eval pr.outerProof.polys sp.rX 0 idx.val
      let pP := (pr.outerProof.polys[idx.val]'hPol).toPolynomial claim_j
      let tP := outerRoundPoly
        (Sumcheck.foldBindFirst (EqPoly.evals sp.tau) sp.rX idx.val)
        (Sumcheck.foldBindFirst az sp.rX idx.val)
        (Sumcheck.foldBindFirst bz sp.rX idx.val)
        (Sumcheck.foldBindFirst cz sp.rX idx.val)
        (Sumcheck.foldBindFirst ePadM sp.rX idx.val) u (2 ^ (ctx.shape.numRoundsX - 1 - idx.val))
      pP ≠ tP ∧ pP.eval (sp.rX.getD idx.val 0) = tP.eval (sp.rX.getD idx.val 0) ∧
        pP.natDegree ≤ 3 ∧ tP.natDegree ≤ 3

def Stages123EvRIn {arity : Nat} {UserH : Type} (ctx : SpartanBranchCtx arity UserH)
    (ex : StagesBranchExtra ctx) (yStar : Nat → List NovaROAns → Option (RelaxedR1CSWitness ctx.F))
    (v : BoundaryRunView arity) : Prop :=
  letI := ctx.instFM
  let sp := ctx.getSp v.2.1
  let (u, x) := ctx.getUX v.1 v.2.1
  let pr := ex.getErased v.1
  ∃ W_star, yStar sp.tauSlot (v.2.2.2.take (sp.tauSlot + 1)) = some W_star ∧
    let z0 := R1CSShape.assembleRelaxed (W_star.W.extract 0 ctx.shape.numAux) u x
    let hA := MLE.eval (paddedMatEval ctx.shape ctx.shape.r1cs.a z0) sp.rX
    let hB := MLE.eval (paddedMatEval ctx.shape ctx.shape.r1cs.b z0) sp.rX
    let hC := MLE.eval (paddedMatEval ctx.shape ctx.shape.r1cs.c z0) sp.rX
    (pr.vA ≠ hA ∨ pr.vB ≠ hB ∨ pr.vC ≠ hC) ∧
    (pr.vA - hA) + sp.rIn * (pr.vB - hB) + sp.rIn * sp.rIn * (pr.vC - hC) = 0

def Stages123EvRY {arity : Nat} {UserH : Type} (ctx : SpartanBranchCtx arity UserH)
    (ex : StagesBranchExtra ctx) (yStar : Nat → List NovaROAns → Option (RelaxedR1CSWitness ctx.F))
    (idx : Fin ctx.shape.numRoundsY) (v : BoundaryRunView arity) : Prop :=
  letI := ctx.instFM
  let sp := ctx.getSp v.2.1
  let (u, x) := ctx.getUX v.1 v.2.1
  let pr := ex.getErased v.1
  ∃ W_star, yStar sp.tauSlot (v.2.2.2.take (sp.tauSlot + 1)) = some W_star ∧
    ∃ hPol : idx.val < pr.innerProof.polys.size,
      let wPadH := W_star.W.extract 0 ctx.shape.paddedVarsHalf
      let zFull := MLE.assembleSplitZ ctx.shape wPadH u x
      let rowComb := MLE.buildBoundMatrixRowComb ctx.shape (EqPoly.evals sp.rX) sp.rIn
      let claim_j := sumcheckClaimAt UniPolyDeg2.eval pr.innerProof.polys sp.rY
        (pr.vA + sp.rIn * pr.vB + sp.rIn * sp.rIn * pr.vC) idx.val
      let pP := (pr.innerProof.polys[idx.val]'hPol).toPolynomial claim_j
      let tP := productRoundPoly
        (Sumcheck.foldBindFirst rowComb sp.rY idx.val)
        (Sumcheck.foldBindFirst zFull sp.rY idx.val) (2 ^ (ctx.shape.numRoundsY - 1 - idx.val))
      pP ≠ tP ∧ pP.eval (sp.rY.getD idx.val 0) = tP.eval (sp.rY.getD idx.val 0) ∧
        pP.natDegree ≤ 2 ∧ tP.natDegree ≤ 2

def Stages123EvBeta {arity : Nat} {UserH : Type} (ctx : SpartanBranchCtx arity UserH)
    (ex : StagesBranchExtra ctx) (yStar : Nat → List NovaROAns → Option (RelaxedR1CSWitness ctx.F))
    (v : BoundaryRunView arity) : Prop :=
  letI := ctx.instFM
  let sp := ctx.getSp v.2.1
  let pr := ex.getErased v.1
  ∃ W_star, yStar sp.tauSlot (v.2.2.2.take (sp.tauSlot + 1)) = some W_star ∧
    let hW := MLE.eval (W_star.W.extract 0 ctx.shape.paddedVarsHalf) (sp.rY.extract 1)
    let hE := MLE.eval (W_star.E.extract 0 ctx.shape.paddedCons) sp.rX
    (pr.vW ≠ hW ∨ pr.vE ≠ hE) ∧
    (pr.vW - hW) + sp.beta * (pr.vE - hE) = 0

def Stages123EvRU {arity : Nat} {UserH : Type} (ctx : SpartanBranchCtx arity UserH)
    (ex : StagesBranchExtra ctx) (yStar : Nat → List NovaROAns → Option (RelaxedR1CSWitness ctx.F))
    (idx : Fin ctx.shape.numRoundsK) (v : BoundaryRunView arity) : Prop :=
  letI := ctx.instFM
  let sp := ctx.getSp v.2.1
  let pr := ex.getErased v.1
  ∃ W_star, yStar sp.tauSlot (v.2.2.2.take (sp.tauSlot + 1)) = some W_star ∧
    ∃ hPol : idx.val < pr.batchProof.polys.size,
      let bW := EqPoly.evals (MLE.liftPointMSB ctx.shape.numRoundsK (sp.rY.extract 1))
      let bE := EqPoly.evals (MLE.liftPointMSB ctx.shape.numRoundsK sp.rX)
      let claim_j := sumcheckClaimAt UniPolyDeg2.eval pr.batchProof.polys sp.rU
        (pr.vW + sp.beta * pr.vE) idx.val
      let pP := (pr.batchProof.polys[idx.val]'hPol).toPolynomial claim_j
      let tP := batchRoundPoly
        (Sumcheck.foldBindFirst W_star.W sp.rU idx.val)
        (Sumcheck.foldBindFirst W_star.E sp.rU idx.val)
        (Sumcheck.foldBindFirst bW sp.rU idx.val)
        (Sumcheck.foldBindFirst bE sp.rU idx.val) sp.beta (2 ^ (ctx.shape.numRoundsK - 1 - idx.val))
      pP ≠ tP ∧ pP.eval (sp.rU.getD idx.val 0) = tP.eval (sp.rU.getD idx.val 0) ∧
        pP.natDegree ≤ 2 ∧ tP.natDegree ≤ 2

def Stages123EvAlpha {arity : Nat} {UserH : Type} (ctx : SpartanBranchCtx arity UserH)
    (ex : StagesBranchExtra ctx) (yStar : Nat → List NovaROAns → Option (RelaxedR1CSWitness ctx.F))
    (v : BoundaryRunView arity) : Prop :=
  letI := ctx.instFM
  let sp := ctx.getSp v.2.1
  let pr := ex.getErased v.1
  ∃ W_star, yStar sp.tauSlot (v.2.2.2.take (sp.tauSlot + 1)) = some W_star ∧
    let hWU := MLE.eval W_star.W sp.rU
    let hEU := MLE.eval W_star.E sp.rU
    (pr.wU ≠ hWU ∨ pr.eU ≠ hEU) ∧
    (pr.wU - hWU) + sp.alpha * (pr.eU - hEU) = 0

/-- Helper: `(pref ++ tail).take (slot + 1) = pref.take (slot + 1)` when `slot < pref.length`,
and `v.2.2.2.take (slot + 1) = (pref ++ tail).take (slot + 1)` when `slot < stV.2.2.size`. -/
private lemma view_ans_take_eq_pref_take {stV : DetROState NovaROSpec.Domain NovaROAns NovaROSpec}
    {pref tail : List NovaROAns} {s : Nat}
    (hInv : TapeInv projNovaROAns (pref ++ tail) stV)
    (hsSt : s < stV.2.2.size) (hsPref : s < pref.length) :
    stV.2.2.toList.take (s + 1) = pref.take (s + 1) := by
  apply List.ext_getElem
  · simp; omega
  · intro i hi1 hi2
    have hiS : i < s + 1 := by simp at hi1; omega
    have h1 : stV.2.2.toList[i]?.getD default = pref[i]?.getD default :=
      tapeInv_getElem?_eq_pref hInv (by omega) (by omega)
    have h2 : stV.2.2.toList[i]? = some (stV.2.2.toList.take (s + 1))[i] := by
      rw [List.getElem_take, List.getElem?_eq_getElem (by simp; omega)]
    have h3 : pref[i]? = some (pref.take (s + 1))[i] := by
      rw [List.getElem_take, List.getElem?_eq_getElem (by omega)]
    rw [h2, h3] at h1; exact h1

/-- Helper: `sp.rXSlots.getD j 0 = sp.rXSlots[j]` when `j < sp.rXSlots.length`. -/
private lemma list_getD_eq_getElem_aux {l : List Nat} {j : Nat} (hj : j < l.length) :
    l.getD j 0 = l[j]'hj := by
  simp [List.getD, List.getElem?_eq_getElem hj]

/-- Helper: `arr.getD j 0 = arr[j]` when `j < arr.size`. -/
private lemma array_getD_eq_getElem_aux {F : Type} [Zero F] {a : Array F} {j : Nat} (hj : j < a.size) :
    a.getD j 0 = a[j]'hj := by
  simp [Array.getD, hj]

/-- Helper: `ctx.ops.instU U = (ctx.getUX v.1 v.2.1).1` and `ctx.ops.instX U = (ctx.getUX v.1 v.2.1).2`. -/
private lemma ctx_ops_ux_eq {arity : Nat} {UserH : Type} (ctx : SpartanBranchCtx arity UserH)
    {ns : Nat} {z0 : Vector VestaFp arity} {p : CompressedSNARK arity}
    {v : BoundaryRunView arity} (hProj : v.1 = (ns, z0, eraseCompressedSNARK p)) :
    letI := ctx.instFM
    ctx.ops.instU (ctx.spUOf v.2.1 p) = (ctx.getUX v.1 v.2.1).1 ∧
    ctx.ops.instX (ctx.spUOf v.2.1 p) = (ctx.getUX v.1 v.2.1).2 := by
  let _ := ctx.instFM; let _ := ctx.instTF; let _ := ctx.instACG; let _ := ctx.instLCC
  rw [hProj, ctx.ux_eq, ctx.hOpsEq, ctx.instLCC.spartanOps_instU, ctx.instLCC.spartanOps_instX]
  exact ⟨rfl, rfl⟩

/-- Bound for Disjunct 1 (`tau`): `≤ (Q + 1) * sX / nMod + 2 * N_max / 2^256`. -/
private lemma stages123_bound_tau {arity : Nat} {UserH : Type} (ctx : SpartanBranchCtx arity UserH)
    (ex : StagesBranchExtra ctx) {Q N_max : Nat}
    (hQ : OracleComp.IsQueryBoundP ctx.detProver (fun _ => True) Q)
    (hQG : OracleComp.IsQueryBoundP (detCompressedSNARKROMGame ctx.pp ctx.detProver) (fun _ => True) N_max)
    (hKLe : ctx.shape.numRoundsK ≤ 62)
    (yStar : Nat → List NovaROAns → Option (RelaxedR1CSWitness ctx.F))
    (hyValid : ∀ b pref W, yStar b pref = some W → ValidTauWitness ctx b pref W) :
    Pr{let ω ← sampleTape NovaROAns N_max}[
      ¬ BadPreimagePrefix (detCompressedSNARKROMGame ctx.pp ctx.detProver) Q ω ∧
      ¬ BadDigestPrefix Q ω ∧
      ∃ v, runView ctx.pp ctx.detProver ω = some v ∧ (ctx.getSp v.2.1).tauSlot < N_max ∧
        Stages123EvTau ctx yStar v] ≤
      (Q + 1 : ℝ≥0∞) * ((ctx.shape.numRoundsX : ℝ≥0∞) / (ctx.nMod : ℝ≥0∞)) +
      ((N_max : ℝ≥0∞) / (2 ^ 256 : ℝ≥0∞)) + ((N_max : ℝ≥0∞) / (2 ^ 256 : ℝ≥0∞)) := by
  let _ := ctx.instFM; let _ := ctx.instTF; let _ := ctx.instACG; let _ := ctx.instLCC
  have hsXLe : ctx.shape.numRoundsX ≤ 62 := le_trans ctx.shape.ipaKeySize_eq_pow2.2.2.2.2.1 hKLe
  refine prEvent_ratchet_mle_zero_le ctx.pp ctx.detProver hQ hQG ctx.modLimbs ctx.nMod
    ctx.hLimbs ctx.hModEq ctx.hPos ctx.hBound ctx.ofCanonical ctx.hof ctx.shape.numRoundsX hsXLe
    (fun v => (ctx.getSp v.2.1).tauSlot) ex.hUniqS.tau ?_ (Stages123EvTau ctx yStar) ?_
  · intro ω v hRun
    obtain ⟨ns, z0, p, stP, stV, logV, ds, htr, _, hCl, _, hAns, _⟩ := runView_unpack_trace ctx.pp ctx.detProver hRun
    have hSp := ctx.sp_spec htr
    rw [hAns, Array.length_toList]
    exact (spartan_stages123_strict_lt (ctx.sp_pw hCl) hSp.rXSlots_len hSp.rYSlots_len hSp.rUSlots_len hSp.cSlot_lt).1
  · intro b pref hPrefLen rem stP hPR hNoBA hNoBD valsA hLenA
    let A_keys := ancestorExpandKeys pref b.val (62 * transcriptSqueezeMaxAttempts) stP
    let B_keys := expandKeys (pref[b.val]?.getD default).1 (ctx.shape.numRoundsX * transcriptSqueezeMaxAttempts)
    by_cases hEx : ∃ valsB, valsB.length = ctx.shape.numRoundsX * transcriptSqueezeMaxAttempts ∧
        ∃ res ∈ support ((simulateQ (lazyPrefillROImpl
          (insertPrefillKeys (insertPrefillKeys (fun _ => none) A_keys valsA) B_keys valsB)) rem).run stP),
        ∃ tail, tail.length = N_max - (b.val + 1) ∧
          runDetState projNovaROAns (pref ++ tail) (detCompressedSNARKROMGame ctx.pp ctx.detProver) (∅, fun _ => none, #[]) = res ∧
          ∃ v, runView ctx.pp ctx.detProver (pref ++ tail) = some v ∧ (ctx.getSp v.2.1).tauSlot = b.val ∧
            Stages123EvTau ctx yStar v
    · rcases hEx with ⟨valsB₀, hLB₀, res₀, hMem₀, tail₀, hTL₀, hEq₀, v₀, hRV₀, hSlot₀, W₀, hY₀, _⟩
      obtain ⟨ns₀, z0₀, p₀, stP₀, stV₀, logV₀, ds₀, htr₀, hDec₀, hCl₀, hProj₀, hAns₀, hSt₀⟩ :=
        runView_unpack_trace ctx.pp ctx.detProver hRV₀
      have hSp₀ := ctx.sp_spec htr₀
      have hUX₀ := ctx_ops_ux_eq ctx hProj₀
      have hTk₀ : v₀.2.2.2.take ((ctx.getSp v₀.2.1).tauSlot + 1) = pref := by
        rw [hAns₀, view_ans_take_eq_pref_take htr₀.tapeInvV hSp₀.tauSlot_lt (by omega), hSlot₀, List.take_of_length_le (by omega)]
      rw [hTk₀, hSlot₀] at hY₀
      obtain ⟨hW0Sz, hE0Sz, hNotSatAll⟩ := hyValid b.val pref W₀ hY₀
      have hNotSat₀ := hNotSatAll tail₀ v₀ hRV₀ hSlot₀
      have hX0Sz : (ctx.getUX v₀.1 v₀.2.1).2.size = ctx.shape.numPub := by rw [← hUX₀.2]; exact hSp₀.x_sz
      refine ⟨spartanResidualVec ctx.shape W₀.W W₀.E (ctx.getUX v₀.1 v₀.2.1).1 (ctx.getUX v₀.1 v₀.2.1).2,
        spartanResidualVec_size ..,
        not_satRelaxedConstraints_exists_D_ne_zero ctx.shape ctx.hwf W₀.W W₀.E _ _ hW0Sz hE0Sz hX0Sz hNotSat₀,
        fun valsB hLB res hMem tail hTL hEq v hRV hSlot hEv => ?_⟩
      rcases hEv with ⟨W, hY, hEvalZ⟩
      obtain ⟨ns, z0, p, stP', stV, logV, ds, htr, hDec, hCl, hProj, hAns, hSt⟩ :=
        runView_unpack_trace ctx.pp ctx.detProver hRV
      have hSp := ctx.sp_spec htr
      have hUX := ctx_ops_ux_eq ctx hProj
      have hTk : v.2.2.2.take ((ctx.getSp v.2.1).tauSlot + 1) = pref := by
        rw [hAns, view_ans_take_eq_pref_take htr.tapeInvV hSp.tauSlot_lt (by omega), hSlot, List.take_of_length_le (by omega)]
      rw [hTk, hSlot, hY₀] at hY; injection hY with hWEq; subst hWEq
      have hAgPref : ∀ i < b.val + 1, (pref ++ tail)[i]?.getD default = (pref ++ tail₀)[i]?.getD default := fun i hi => by
        rw [List.getElem?_append_left (by omega), List.getElem?_append_left (by omega)]
      have hTauBack := (pureSpartan_chain_stages123 ctx.hCurve ctx.hPtInj ctx.hArrInj ctx.hScInj htr₀ htr
        (ctx.rnSlot_lt_tau htr₀).2 (ctx.rnSlot_lt_tau htr).2 (ctx.rnSlot_lt_tau htr₀).1 (ctx.rnSlot_lt_tau htr).1
        hSp₀ hSp (ctx.sp_pw hCl₀) (ctx.sp_pw hCl) hAgPref).2 (by omega) (by omega)
      have huEq : (ctx.getUX v.1 v.2.1).1 = (ctx.getUX v₀.1 v₀.2.1).1 := by
        rw [← hUX.1, ← hUX₀.1, hTauBack.2.2.1]
      have hxEq : (ctx.getUX v.1 v.2.1).2 = (ctx.getUX v₀.1 v₀.2.1).2 := by
        rw [← hUX.2, ← hUX₀.2, hTauBack.2.2.2.1]
      rw [huEq, hxEq] at hEvalZ
      have hMLe : ctx.shape.numRoundsX * transcriptSqueezeMaxAttempts ≤ UInt64.size := by
        have hMA : transcriptSqueezeMaxAttempts = 1024 := rfl
        have hU : UInt64.size = 2 ^ 64 := rfl; rw [hMA, hU]; omega
      have hCB : ∀ q ∈ B_keys, stP.1 q = none :=
        stP_expand_none_of_not_badAtSlot _ b.val pref hPrefLen hNoBA hPR _
      have hCurAg := prefill_current_agree rem stP pref b.val (62 * transcriptSqueezeMaxAttempts)
        (ctx.shape.numRoundsX * transcriptSqueezeMaxAttempts) hMLe hCB valsA valsB hLB hMem
      have hStEq : res.2 = stV := by rw [← hEq]; exact hSt
      have hSeedEq : (stV.2.2.toList[(ctx.getSp v.2.1).tauSlot]?.getD default).1 = (pref[b.val]?.getD default).1 := by
        have hLt := hSp.tauSlot_lt
        rw [hSlot] at hLt ⊢; exact congrArg Prod.fst (tapeInv_getElem?_eq_pref htr.tapeInvV hLt (by omega))
      obtain ⟨rest, hFA⟩ := (ex.hChAg htr hDec).1 valsB (le_of_eq hLB.symm) fun j hj => by
        dsimp only; rw [hSeedEq, ← hStEq]; exact hCurAg j hj
      rw [hFA]; exact hEvalZ
    · -- Vacuous case: return nonzero `e_0` vector of length `2^sX`
      refine ⟨Array.ofFn (n := 2 ^ ctx.shape.numRoundsX) fun i => if i.val = 0 then (1 : ctx.F) else 0,
        by simp, ⟨⟨0, by simp⟩, by simp⟩,
        fun valsB hLB res hMem tail hTL hEq v hRV hSlot hEv =>
          (hEx ⟨valsB, hLB, res, hMem, tail, hTL, hEq, v, hRV, hSlot, hEv⟩).elim⟩

/-- Bound for Disjunct 2 (`rX[idx]`): `≤ (Q + 1) * 3 / nMod + 2 * N_max / 2^256`. -/
private lemma stages123_bound_rX {arity : Nat} {UserH : Type} (ctx : SpartanBranchCtx arity UserH)
    (ex : StagesBranchExtra ctx) {Q N_max : Nat}
    (hQ : OracleComp.IsQueryBoundP ctx.detProver (fun _ => True) Q)
    (hQG : OracleComp.IsQueryBoundP (detCompressedSNARKROMGame ctx.pp ctx.detProver) (fun _ => True) N_max)
    (hKLe : ctx.shape.numRoundsK ≤ 62)
    (yStar : Nat → List NovaROAns → Option (RelaxedR1CSWitness ctx.F))
    (idx : Fin ctx.shape.numRoundsX) :
    Pr{let ω ← sampleTape NovaROAns N_max}[
      ¬ BadPreimagePrefix (detCompressedSNARKROMGame ctx.pp ctx.detProver) Q ω ∧
      ¬ BadDigestPrefix Q ω ∧
      ∃ v, runView ctx.pp ctx.detProver ω = some v ∧ (ctx.getSp v.2.1).rXSlots.getD idx.val 0 < N_max ∧
        Stages123EvRX ctx ex yStar idx v] ≤
      (Q + 1 : ℝ≥0∞) * ((3 : ℝ≥0∞) / (ctx.nMod : ℝ≥0∞)) +
      ((N_max : ℝ≥0∞) / (2 ^ 256 : ℝ≥0∞)) + ((N_max : ℝ≥0∞) / (2 ^ 256 : ℝ≥0∞)) := by
  let _ := ctx.instFM; let _ := ctx.instTF; let _ := ctx.instACG; let _ := ctx.instLCC
  have hsXLe : ctx.shape.numRoundsX ≤ 62 := le_trans ctx.shape.ipaKeySize_eq_pow2.2.2.2.2.1 hKLe
  refine le_trans (prEvent_ratchet_root_bound_le ctx.pp ctx.detProver hQ hQG ctx.modLimbs ctx.nMod
    ctx.hLimbs ctx.hModEq ctx.hPos ctx.hBound ctx.ofCanonical ctx.hof
    (fun v => (ctx.getSp v.2.1).rXSlots.getD idx.val 0) (ex.hUniqS.rX idx.val idx.isLt) ?_ 3
    (Stages123EvRX ctx ex yStar idx) ?_) (by simp)
  · intro ω v hRun
    obtain ⟨ns, z0, p, stP, stV, logV, ds, htr, _, hCl, _, hAns, _⟩ := runView_unpack_trace ctx.pp ctx.detProver hRun
    have hSp := ctx.sp_spec htr
    rw [hAns, Array.length_toList]
    exact (spartan_stages123_strict_lt (ctx.sp_pw hCl) hSp.rXSlots_len hSp.rYSlots_len hSp.rUSlots_len hSp.cSlot_lt).2.1 idx.val idx.isLt
  · intro b pref hPrefLen rem stP hPR hNoBA hNoBD valsA hLenA
    let A_keys := ancestorExpandKeys pref b.val (62 * transcriptSqueezeMaxAttempts) stP
    let B_keys := expandKeys (pref[b.val]?.getD default).1 transcriptSqueezeMaxAttempts
    let pA := insertPrefillKeys (fun _ => none) A_keys valsA
    by_cases hEx : ∃ valsB, valsB.length = transcriptSqueezeMaxAttempts ∧
        ∃ res ∈ support ((simulateQ (lazyPrefillROImpl (insertPrefillKeys pA B_keys valsB)) rem).run stP),
        ∃ tail, tail.length = N_max - (b.val + 1) ∧
          runDetState projNovaROAns (pref ++ tail) (detCompressedSNARKROMGame ctx.pp ctx.detProver) (∅, fun _ => none, #[]) = res ∧
          ∃ v, runView ctx.pp ctx.detProver (pref ++ tail) = some v ∧ (ctx.getSp v.2.1).rXSlots.getD idx.val 0 = b.val ∧
            Stages123EvRX ctx ex yStar idx v
    · rcases hEx with ⟨valsB₀, hLB₀, res₀, hMem₀, tail₀, hTL₀, hEq₀, v₀, hRV₀, hSlot₀, W₀, hY₀, hPol₀, hNe₀, _, hDP₀, hDT₀⟩
      obtain ⟨ns₀, z0₀, p₀, stP₀, stV₀, logV₀, ds₀, htr₀, hDec₀, hCl₀, hProj₀, hAns₀, hSt₀⟩ :=
        runView_unpack_trace ctx.pp ctx.detProver hRV₀
      have hSp₀ := ctx.sp_spec htr₀
      have hUX₀ := ctx_ops_ux_eq ctx hProj₀
      have hEr₀ : ex.getErased v₀.1 = eraseSpartanSNARK (ctx.spProofOf p₀) := by rw [hProj₀, ex.erased_eq]
      let z0_0 := R1CSShape.assembleRelaxed (W₀.W.extract 0 ctx.shape.numAux) (ctx.getUX v₀.1 v₀.2.1).1 (ctx.getUX v₀.1 v₀.2.1).2
      let pP₀ := ((ex.getErased v₀.1).outerProof.polys[idx.val]'hPol₀).toPolynomial
        (sumcheckClaimAt UniPolyDeg3.eval (ex.getErased v₀.1).outerProof.polys (ctx.getSp v₀.2.1).rX 0 idx.val)
      let tP₀ := outerRoundPoly
        (Sumcheck.foldBindFirst (EqPoly.evals (ctx.getSp v₀.2.1).tau) (ctx.getSp v₀.2.1).rX idx.val)
        (Sumcheck.foldBindFirst (paddedMatEval ctx.shape ctx.shape.r1cs.a z0_0) (ctx.getSp v₀.2.1).rX idx.val)
        (Sumcheck.foldBindFirst (paddedMatEval ctx.shape ctx.shape.r1cs.b z0_0) (ctx.getSp v₀.2.1).rX idx.val)
        (Sumcheck.foldBindFirst (paddedMatEval ctx.shape ctx.shape.r1cs.c z0_0) (ctx.getSp v₀.2.1).rX idx.val)
        (Sumcheck.foldBindFirst (W₀.E.extract 0 ctx.shape.paddedCons) (ctx.getSp v₀.2.1).rX idx.val)
        (ctx.getUX v₀.1 v₀.2.1).1 (2 ^ (ctx.shape.numRoundsX - 1 - idx.val))
      refine ⟨(pP₀ - tP₀).roots.toFinset,
        poly_roots_finset_card_le (pP₀ - tP₀) 3 (sub_ne_zero.mpr hNe₀) (poly_sub_natDegree_le hDP₀ hDT₀),
        fun valsB hLB res hMem tail hTL hEq v hRV hSlot hEv => ?_⟩
      rcases hEv with ⟨W, hY, hPol, hNe, hEvEq, _, _⟩
      obtain ⟨ns, z0, p, stP', stV, logV, ds, htr, hDec, hCl, hProj, hAns, hSt⟩ :=
        runView_unpack_trace ctx.pp ctx.detProver hRV
      have hSp := ctx.sp_spec htr
      have hUX := ctx_ops_ux_eq ctx hProj
      have hEr : ex.getErased v.1 = eraseSpartanSNARK (ctx.spProofOf p) := by rw [hProj, ex.erased_eq]
      have hCB : ∀ q ∈ B_keys, stP.1 q = none :=
        stP_expand_none_of_not_badAtSlot _ b.val pref hPrefLen hNoBA hPR _
      have hAgPref : ∀ i < b.val + 1, (pref ++ tail)[i]?.getD default = (pref ++ tail₀)[i]?.getD default := fun i hi => by
        rw [List.getElem?_append_left (by omega), List.getElem?_append_left (by omega)]
      have hSlot0E : (ctx.getSp v₀.2.1).rXSlots[idx.val]'(by rw [hSp₀.rXSlots_len]; exact idx.isLt) = b.val := by
        rw [← list_getD_eq_getElem_aux]; exact hSlot₀
      have hSlotE : (ctx.getSp v.2.1).rXSlots[idx.val]'(by rw [hSp.rXSlots_len]; exact idx.isLt) = b.val := by
        rw [← list_getD_eq_getElem_aux]; exact hSlot
      obtain ⟨hSameU, hTauSlotEq, hRXPre⟩ := (spartan_back_stages123_all ctx.hCurve ctx.hPtInj ctx.hArrInj ctx.hScInj
        htr₀ htr (ctx.rnSlot_lt_tau htr₀).2 (ctx.rnSlot_lt_tau htr).2 (ctx.rnSlot_lt_tau htr₀).1 (ctx.rnSlot_lt_tau htr).1
        hSp₀ hSp (ctx.sp_pw hCl₀) (ctx.sp_pw hCl) hAgPref).1 idx.val idx.isLt (hSlot0E.trans hSlotE.symm) (by omega)
      have hS123₀ := spartanPairwise_stages123 (ctx.sp_pw hCl₀)
      have hTauLtB : (ctx.getSp v₀.2.1).tauSlot < b.val := by
        have hP := List.pairwise_cons.mp hS123₀.1
        have hLt := hP.1 _ (List.getElem_mem (by rw [hSp₀.rXSlots_len]; exact idx.isLt))
        omega
      -- `W = W₀`, `u = u₀`, `X = X₀`:
      have huEq : (ctx.getUX v.1 v.2.1).1 = (ctx.getUX v₀.1 v₀.2.1).1 := by
        rw [← hUX.1, ← hUX₀.1, hSameU.2.2.1]
      have hxEq : (ctx.getUX v.1 v.2.1).2 = (ctx.getUX v₀.1 v₀.2.1).2 := by
        rw [← hUX.2, ← hUX₀.2, hSameU.2.2.2]
      have hWEq : W = W₀ := by
        have hTk0 := view_ans_take_eq_pref_take htr₀.tapeInvV hSp₀.tauSlot_lt (by omega)
        have hTk1 := view_ans_take_eq_pref_take htr.tapeInvV hSp.tauSlot_lt (by omega)
        rw [hAns₀, hTk0] at hY₀
        rw [hAns, hTk1, ← hTauSlotEq, hY₀] at hY
        exact (Option.some.inj hY).symm
      -- `tau = tau₀` and `rX[i] = rX₀[i]` for `i < idx`:
      have hSt0Eq : res₀.2 = stV₀ := by rw [← hEq₀]; exact hSt₀
      have hSt1Eq : res.2 = stV := by rw [← hEq]; exact hSt
      have hTauEq : (ctx.getSp v₀.2.1).tau = (ctx.getSp v.2.1).tau := by
        refine ancestor_tau_eq_of_prefill ctx.modLimbs ctx.ofCanonical ctx.shape.numRoundsX
          hPrefLen hTauLtB (Nat.mul_le_mul_right _ hsXLe)
          htr₀.tapeInvV htr.tapeInvV hSp₀.tauSlot_lt (hTauSlotEq ▸ hSp.tauSlot_lt)
          (effectiveExpandTape stP pA (pref[(ctx.getSp v₀.2.1).tauSlot]?.getD default).1 (62 * transcriptSqueezeMaxAttempts))
          (effectiveExpandTape_length ..)
          (prefill_ancestor_agree_st hNoBD hCB hLenA hLB₀ hMem₀ hSt0Eq hTauLtB)
          (prefill_ancestor_agree_st hNoBD hCB hLenA hLB hMem hSt1Eq hTauLtB)
          (ex.hChAg htr₀ hDec₀).1 (hTauSlotEq ▸ (ex.hChAg htr hDec).1)
      have hRXEqLt : ∀ i (hi : i < idx.val),
          (ctx.getSp v₀.2.1).rX.getD i 0 = (ctx.getSp v.2.1).rX.getD i 0 := by
        intro i hi
        have hiX : i < ctx.shape.numRoundsX := lt_trans hi idx.isLt
        have hSLt : (ctx.getSp v₀.2.1).rXSlots[i]'(by rw [hSp₀.rXSlots_len]; exact hiX) < b.val := by
          have hP := (List.pairwise_iff_getElem.mp (List.pairwise_cons.mp hS123₀.1).2) i idx.val
            (by rw [hSp₀.rXSlots_len]; exact hiX) (by rw [hSp₀.rXSlots_len]; exact idx.isLt) hi
          omega
        have hSEq : (ctx.getSp v₀.2.1).rXSlots[i]'(by rw [hSp₀.rXSlots_len]; exact hiX) =
            (ctx.getSp v.2.1).rXSlots[i]'(by rw [hSp.rXSlots_len]; exact hiX) := (hRXPre i (le_of_lt hi)).1
        have hSz0 : (ctx.getSp v₀.2.1).rXSlots[i]'(by rw [hSp₀.rXSlots_len]; exact hiX) < stV₀.2.2.size :=
          (hSp₀.q_rX i hiX).2
        have hSz1 : (ctx.getSp v.2.1).rXSlots[i]'(by rw [hSp.rXSlots_len]; exact hiX) < stV.2.2.size :=
          (hSp.q_rX i hiX).2
        have h0Ch := (ex.hChAg htr₀ hDec₀).2.1 i hiX
        have h1Ch := (ex.hChAg htr hDec).2.1 i hiX
        rw [list_getD_eq_getElem_aux (by rw [hSp₀.rXSlots_len]; exact hiX)] at h0Ch
        rw [list_getD_eq_getElem_aux (by rw [hSp.rXSlots_len]; exact hiX), ← hSEq] at h1Ch
        have hEq := ancestor_single_eq_of_prefill ctx.modLimbs ctx.ofCanonical hPrefLen hSLt
          (Nat.le_mul_of_pos_left _ (by omega))
          htr₀.tapeInvV htr.tapeInvV hSz0 (hSEq ▸ hSz1)
          (effectiveExpandTape stP pA (pref[(ctx.getSp v₀.2.1).rXSlots[i]'(by rw [hSp₀.rXSlots_len]; exact hiX)]?.getD default).1 (62 * transcriptSqueezeMaxAttempts))
          (effectiveExpandTape_length ..)
          (prefill_ancestor_agree_st hNoBD hCB hLenA hLB₀ hMem₀ hSt0Eq hSLt)
          (prefill_ancestor_agree_st hNoBD hCB hLenA hLB hMem hSt1Eq hSLt)
          h0Ch h1Ch
        simpa [Array.getD, hSp₀.rX_sz, hSp.rX_sz, hiX] using hEq
      -- Therefore `pP = pP₀` and `tP = tP₀`!
      have hClaimEq : sumcheckClaimAt UniPolyDeg3.eval (ex.getErased v.1).outerProof.polys (ctx.getSp v.2.1).rX 0 idx.val =
          sumcheckClaimAt UniPolyDeg3.eval (ex.getErased v₀.1).outerProof.polys (ctx.getSp v₀.2.1).rX 0 idx.val := by
        refine sumcheckClaimAt_congr_lt UniPolyDeg3.eval _ _ _ _ 0 0 rfl idx.val (fun i hi => ?_)
          (fun i hi => (hRXEqLt i hi).symm)
        have hiX : i < ctx.shape.numRoundsX := lt_trans hi idx.isLt
        refine ⟨by rw [hEr, eraseSpartanSNARK]; exact hSp.outerPolys_sz ▸ hiX,
          by rw [hEr₀, eraseSpartanSNARK]; exact hSp₀.outerPolys_sz ▸ hiX, fun _ _ => ?_⟩
        simp only [hEr, hEr₀, eraseSpartanSNARK]
        exact ((hRXPre i (le_of_lt hi)).2).symm
      have hPolyIdxEq : (ex.getErased v.1).outerProof.polys[idx.val]'hPol =
          (ex.getErased v₀.1).outerProof.polys[idx.val]'hPol₀ := by
        simp only [hEr, hEr₀, eraseSpartanSNARK]
        exact ((hRXPre idx.val le_rfl).2).symm
      have hFoldCon : ∀ (vec : Array ctx.F),
          Sumcheck.foldBindFirst vec (ctx.getSp v.2.1).rX idx.val =
          Sumcheck.foldBindFirst vec (ctx.getSp v₀.2.1).rX idx.val := fun vec => by
        refine foldBindFirst_congr_lt vec _ _ idx.val fun i hi => ?_
        have hiX : i < ctx.shape.numRoundsX := lt_trans hi idx.isLt
        refine ⟨hSp.rX_sz ▸ hiX, hSp₀.rX_sz ▸ hiX, fun h1 h0 => ?_⟩
        have hG := (hRXEqLt i hi).symm
        rwa [array_getD_eq_getElem_aux h1, array_getD_eq_getElem_aux h0] at hG
      have hPPEq : ((ex.getErased v.1).outerProof.polys[idx.val]'hPol).toPolynomial
            (sumcheckClaimAt UniPolyDeg3.eval (ex.getErased v.1).outerProof.polys (ctx.getSp v.2.1).rX 0 idx.val) = pP₀ := by
        dsimp only [pP₀]; rw [hPolyIdxEq, hClaimEq]
      have hTPEq : outerRoundPoly
            (Sumcheck.foldBindFirst (EqPoly.evals (ctx.getSp v.2.1).tau) (ctx.getSp v.2.1).rX idx.val)
            (Sumcheck.foldBindFirst (paddedMatEval ctx.shape ctx.shape.r1cs.a
              (R1CSShape.assembleRelaxed (W.W.extract 0 ctx.shape.numAux) (ctx.getUX v.1 v.2.1).1 (ctx.getUX v.1 v.2.1).2))
              (ctx.getSp v.2.1).rX idx.val)
            (Sumcheck.foldBindFirst (paddedMatEval ctx.shape ctx.shape.r1cs.b
              (R1CSShape.assembleRelaxed (W.W.extract 0 ctx.shape.numAux) (ctx.getUX v.1 v.2.1).1 (ctx.getUX v.1 v.2.1).2))
              (ctx.getSp v.2.1).rX idx.val)
            (Sumcheck.foldBindFirst (paddedMatEval ctx.shape ctx.shape.r1cs.c
              (R1CSShape.assembleRelaxed (W.W.extract 0 ctx.shape.numAux) (ctx.getUX v.1 v.2.1).1 (ctx.getUX v.1 v.2.1).2))
              (ctx.getSp v.2.1).rX idx.val)
            (Sumcheck.foldBindFirst (W.E.extract 0 ctx.shape.paddedCons) (ctx.getSp v.2.1).rX idx.val)
            (ctx.getUX v.1 v.2.1).1 (2 ^ (ctx.shape.numRoundsX - 1 - idx.val)) = tP₀ := by
        dsimp only [tP₀, z0_0]; rw [← hTauEq, hWEq, huEq, hxEq, hFoldCon, hFoldCon, hFoldCon, hFoldCon, hFoldCon]
      rw [hPPEq, hTPEq] at hEvEq
      have hInS : (ctx.getSp v.2.1).rX.getD idx.val 0 ∈ (pP₀ - tP₀).roots.toFinset :=
        mem_roots_toFinset_of_eval_eq hNe₀ hEvEq
      have hCurAg := prefill_current_agree rem stP pref b.val (62 * transcriptSqueezeMaxAttempts)
        transcriptSqueezeMaxAttempts (by decide) hCB valsA valsB hLB hMem
      have hSeedEq : (stV.2.2.toList[(ctx.getSp v.2.1).rXSlots.getD idx.val 0]?.getD default).1 = (pref[b.val]?.getD default).1 := by
        have hLt := (hSp.q_rX idx.val idx.isLt).2
        rw [← list_getD_eq_getElem_aux (by rw [hSp.rXSlots_len]; exact idx.isLt)] at hLt
        rw [hSlot] at hLt ⊢; exact congrArg Prod.fst (tapeInv_getElem?_eq_pref htr.tapeInvV hLt (by omega))
      obtain ⟨rest, hFA⟩ := (ex.hChAg htr hDec).2.1 idx.val idx.isLt valsB (le_of_eq hLB.symm) fun k hk => by
        dsimp only; rw [hSeedEq, ← hSt1Eq]; exact hCurAg k hk
      rw [hFA]
      have hGetEq : (ctx.getSp v.2.1).rX.getD idx.val (ctx.ofCanonical default) = (ctx.getSp v.2.1).rX.getD idx.val 0 := by
        simp [Array.getD, hSp.rX_sz, idx.isLt]
      rwa [hGetEq]
    · exact ⟨∅, by simp, fun valsB hLB res hMem tail hTL hEq v hRV hSlot hEv =>
        (hEx ⟨valsB, hLB, res, hMem, tail, hTL, hEq, v, hRV, hSlot, hEv⟩).elim⟩

/-- Bound for Disjunct 3 (`rIn`): `≤ (Q + 1) * 2 / nMod + 2 * N_max / 2^256`. -/
private lemma stages123_bound_rIn {arity : Nat} {UserH : Type} (ctx : SpartanBranchCtx arity UserH)
    (ex : StagesBranchExtra ctx) {Q N_max : Nat}
    (hQ : OracleComp.IsQueryBoundP ctx.detProver (fun _ => True) Q)
    (hQG : OracleComp.IsQueryBoundP (detCompressedSNARKROMGame ctx.pp ctx.detProver) (fun _ => True) N_max)
    (yStar : Nat → List NovaROAns → Option (RelaxedR1CSWitness ctx.F)) :
    Pr{let ω ← sampleTape NovaROAns N_max}[
      ¬ BadPreimagePrefix (detCompressedSNARKROMGame ctx.pp ctx.detProver) Q ω ∧
      ¬ BadDigestPrefix Q ω ∧
      ∃ v, runView ctx.pp ctx.detProver ω = some v ∧ (ctx.getSp v.2.1).rInSlot < N_max ∧
        Stages123EvRIn ctx ex yStar v] ≤
      (Q + 1 : ℝ≥0∞) * ((2 : ℝ≥0∞) / (ctx.nMod : ℝ≥0∞)) +
      ((N_max : ℝ≥0∞) / (2 ^ 256 : ℝ≥0∞)) + ((N_max : ℝ≥0∞) / (2 ^ 256 : ℝ≥0∞)) := by
  let _ := ctx.instFM; let _ := ctx.instTF; let _ := ctx.instACG; let _ := ctx.instLCC
  refine le_trans (prEvent_ratchet_root_bound_le ctx.pp ctx.detProver hQ hQG ctx.modLimbs ctx.nMod
    ctx.hLimbs ctx.hModEq ctx.hPos ctx.hBound ctx.ofCanonical ctx.hof
    (fun v => (ctx.getSp v.2.1).rInSlot) ex.hUniqS.rIn ?_ 2 (Stages123EvRIn ctx ex yStar) ?_) (by simp)
  · intro ω v hRun
    obtain ⟨ns, z0, p, stP, stV, logV, ds, htr, _, hCl, _, hAns, _⟩ := runView_unpack_trace ctx.pp ctx.detProver hRun
    have hSp := ctx.sp_spec htr
    rw [hAns, Array.length_toList]
    exact (spartan_stages123_strict_lt (ctx.sp_pw hCl) hSp.rXSlots_len hSp.rYSlots_len hSp.rUSlots_len hSp.cSlot_lt).2.2.1
  · intro b pref hPrefLen rem stP hPR hNoBA hNoBD valsA hLenA
    let A_keys := ancestorExpandKeys pref b.val (62 * transcriptSqueezeMaxAttempts) stP
    let B_keys := expandKeys (pref[b.val]?.getD default).1 transcriptSqueezeMaxAttempts
    let pA := insertPrefillKeys (fun _ => none) A_keys valsA
    by_cases hEx : ∃ valsB, valsB.length = transcriptSqueezeMaxAttempts ∧
        ∃ res ∈ support ((simulateQ (lazyPrefillROImpl (insertPrefillKeys pA B_keys valsB)) rem).run stP),
        ∃ tail, tail.length = N_max - (b.val + 1) ∧
          runDetState projNovaROAns (pref ++ tail) (detCompressedSNARKROMGame ctx.pp ctx.detProver) (∅, fun _ => none, #[]) = res ∧
          ∃ v, runView ctx.pp ctx.detProver (pref ++ tail) = some v ∧ (ctx.getSp v.2.1).rInSlot = b.val ∧
            Stages123EvRIn ctx ex yStar v
    · rcases hEx with ⟨valsB₀, hLB₀, res₀, hMem₀, tail₀, hTL₀, hEq₀, v₀, hRV₀, hSlot₀, W₀, hY₀, hNe₀, _⟩
      obtain ⟨ns₀, z0₀, p₀, stP₀, stV₀, logV₀, ds₀, htr₀, hDec₀, hCl₀, hProj₀, hAns₀, hSt₀⟩ :=
        runView_unpack_trace ctx.pp ctx.detProver hRV₀
      have hSp₀ := ctx.sp_spec htr₀
      have hUX₀ := ctx_ops_ux_eq ctx hProj₀
      have hEr₀ : ex.getErased v₀.1 = eraseSpartanSNARK (ctx.spProofOf p₀) := by rw [hProj₀, ex.erased_eq]
      let z0_0 := R1CSShape.assembleRelaxed (W₀.W.extract 0 ctx.shape.numAux) (ctx.getUX v₀.1 v₀.2.1).1 (ctx.getUX v₀.1 v₀.2.1).2
      let a0 := (ex.getErased v₀.1).vA - MLE.eval (paddedMatEval ctx.shape ctx.shape.r1cs.a z0_0) (ctx.getSp v₀.2.1).rX
      let b0 := (ex.getErased v₀.1).vB - MLE.eval (paddedMatEval ctx.shape ctx.shape.r1cs.b z0_0) (ctx.getSp v₀.2.1).rX
      let c0 := (ex.getErased v₀.1).vC - MLE.eval (paddedMatEval ctx.shape ctx.shape.r1cs.c z0_0) (ctx.getSp v₀.2.1).rX
      have hNeSub : a0 ≠ 0 ∨ b0 ≠ 0 ∨ c0 ≠ 0 := by
        rcases hNe₀ with h | h | h
        · exact Or.inl (sub_ne_zero.mpr h)
        · exact Or.inr (Or.inl (sub_ne_zero.mpr h))
        · exact Or.inr (Or.inr (sub_ne_zero.mpr h))
      obtain ⟨hCard, hMemR⟩ := deg2_root_finset a0 b0 c0 hNeSub
      refine ⟨_, hCard, fun valsB hLB res hMem tail hTL hEq v hRV hSlot hEv => ?_⟩
      rcases hEv with ⟨W, hY, _, hHit⟩
      obtain ⟨ns, z0, p, stP', stV, logV, ds, htr, hDec, hCl, hProj, hAns, hSt⟩ :=
        runView_unpack_trace ctx.pp ctx.detProver hRV
      have hSp := ctx.sp_spec htr
      have hUX := ctx_ops_ux_eq ctx hProj
      have hEr : ex.getErased v.1 = eraseSpartanSNARK (ctx.spProofOf p) := by rw [hProj, ex.erased_eq]
      have hCB : ∀ q ∈ B_keys, stP.1 q = none :=
        stP_expand_none_of_not_badAtSlot _ b.val pref hPrefLen hNoBA hPR _
      have hAgPref : ∀ i < b.val + 1, (pref ++ tail)[i]?.getD default = (pref ++ tail₀)[i]?.getD default := fun i hi => by
        rw [List.getElem?_append_left (by omega), List.getElem?_append_left (by omega)]
      obtain ⟨hSameU, hTauSlotEq, hRXSlotsEq, _, hvA, hvB, hvC, _⟩ :=
        (spartan_back_stages123_all ctx.hCurve ctx.hPtInj ctx.hArrInj ctx.hScInj
          htr₀ htr (ctx.rnSlot_lt_tau htr₀).2 (ctx.rnSlot_lt_tau htr).2 (ctx.rnSlot_lt_tau htr₀).1 (ctx.rnSlot_lt_tau htr).1
          hSp₀ hSp (ctx.sp_pw hCl₀) (ctx.sp_pw hCl) hAgPref).2.1 (by omega) (by omega)
      have hS123₀ := spartanPairwise_stages123 (ctx.sp_pw hCl₀)
      have hTauLtB : (ctx.getSp v₀.2.1).tauSlot < b.val := by
        have := hS123₀.2.1 (ctx.getSp v₀.2.1).tauSlot (by simp); omega
      have huEq : (ctx.getUX v.1 v.2.1).1 = (ctx.getUX v₀.1 v₀.2.1).1 := by rw [← hUX.1, ← hUX₀.1, hSameU.2.2.1]
      have hxEq : (ctx.getUX v.1 v.2.1).2 = (ctx.getUX v₀.1 v₀.2.1).2 := by rw [← hUX.2, ← hUX₀.2, hSameU.2.2.2]
      have hWEq : W = W₀ := by
        have hTk0 := view_ans_take_eq_pref_take htr₀.tapeInvV hSp₀.tauSlot_lt (by omega)
        have hTk1 := view_ans_take_eq_pref_take htr.tapeInvV hSp.tauSlot_lt (by omega)
        rw [hAns₀, hTk0] at hY₀; rw [hAns, hTk1, ← hTauSlotEq, hY₀] at hY
        exact (Option.some.inj hY).symm
      have hSt0Eq : res₀.2 = stV₀ := by rw [← hEq₀]; exact hSt₀
      have hSt1Eq : res.2 = stV := by rw [← hEq]; exact hSt
      have hRXEq : (ctx.getSp v.2.1).rX = (ctx.getSp v₀.2.1).rX := by
        refine Array.ext (hSp.rX_sz.trans hSp₀.rX_sz.symm) fun i hi1 hi0 => ?_
        have hiX : i < ctx.shape.numRoundsX := hSp.rX_sz ▸ hi1
        have hSLt : (ctx.getSp v₀.2.1).rXSlots[i]'(by rw [hSp₀.rXSlots_len]; exact hiX) < b.val := by
          have := hS123₀.2.1 _ (List.mem_cons_of_mem _ (List.getElem_mem (by rw [hSp₀.rXSlots_len]; exact hiX))); omega
        have hSz0 : (ctx.getSp v₀.2.1).rXSlots[i]'(by rw [hSp₀.rXSlots_len]; exact hiX) < stV₀.2.2.size := (hSp₀.q_rX i hiX).2
        have hSz1 : (ctx.getSp v.2.1).rXSlots[i]'(by rw [hSp.rXSlots_len]; exact hiX) < stV.2.2.size := (hSp.q_rX i hiX).2
        have h0Ch := (ex.hChAg htr₀ hDec₀).2.1 i hiX
        have h1Ch := (ex.hChAg htr hDec).2.1 i hiX
        rw [list_getD_eq_getElem_aux (by rw [hSp₀.rXSlots_len]; exact hiX)] at h0Ch
        rw [list_getD_eq_getElem_aux (by rw [hSp.rXSlots_len]; exact hiX)] at h1Ch
        have hSEq : (ctx.getSp v₀.2.1).rXSlots[i]'(by rw [hSp₀.rXSlots_len]; exact hiX) =
            (ctx.getSp v.2.1).rXSlots[i]'(by rw [hSp.rXSlots_len]; exact hiX) := by congr 1
        rw [← hSEq] at h1Ch
        have hEq := ancestor_single_eq_of_prefill ctx.modLimbs ctx.ofCanonical hPrefLen hSLt
          (Nat.le_mul_of_pos_left _ (by omega))
          htr₀.tapeInvV htr.tapeInvV hSz0 (hSEq ▸ hSz1)
          (effectiveExpandTape stP pA (pref[(ctx.getSp v₀.2.1).rXSlots[i]'(by rw [hSp₀.rXSlots_len]; exact hiX)]?.getD default).1 (62 * transcriptSqueezeMaxAttempts))
          (effectiveExpandTape_length ..)
          (prefill_ancestor_agree_st hNoBD hCB hLenA hLB₀ hMem₀ hSt0Eq hSLt)
          (prefill_ancestor_agree_st hNoBD hCB hLenA hLB hMem hSt1Eq hSLt)
          h0Ch h1Ch
        simp only [Array.getD, hi0, hi1, ↓reduceDIte] at hEq
        exact hEq.symm
      have hvAE : (ex.getErased v.1).vA = (ex.getErased v₀.1).vA := by simp [hEr, hEr₀, eraseSpartanSNARK, hvA]
      have hvBE : (ex.getErased v.1).vB = (ex.getErased v₀.1).vB := by simp [hEr, hEr₀, eraseSpartanSNARK, hvB]
      have hvCE : (ex.getErased v.1).vC = (ex.getErased v₀.1).vC := by simp [hEr, hEr₀, eraseSpartanSNARK, hvC]
      rw [hvAE, hvBE, hvCE, hWEq, huEq, hxEq, hRXEq] at hHit
      have hInS := hMemR (ctx.getSp v.2.1).rIn hHit
      have hCurAg := prefill_current_agree rem stP pref b.val (62 * transcriptSqueezeMaxAttempts)
        transcriptSqueezeMaxAttempts (by decide) hCB valsA valsB hLB hMem
      have hSeedEq : (stV.2.2.toList[(ctx.getSp v.2.1).rInSlot]?.getD default).1 = (pref[b.val]?.getD default).1 := by
        have hLt := hSp.rInSlot_lt
        rw [hSlot] at hLt ⊢; exact congrArg Prod.fst (tapeInv_getElem?_eq_pref htr.tapeInvV hLt (by omega))
      obtain ⟨rest, hFA⟩ := (ex.hChAg htr hDec).2.2.1 valsB (le_of_eq hLB.symm) fun k hk => by
        dsimp only; rw [hSeedEq, ← hSt1Eq]; exact hCurAg k hk
      rw [hFA]; exact hInS
    · exact ⟨∅, by simp, fun valsB hLB res hMem tail hTL hEq v hRV hSlot hEv =>
        (hEx ⟨valsB, hLB, res, hMem, tail, hTL, hEq, v, hRV, hSlot, hEv⟩).elim⟩

/-- Bound for Disjunct 4 (`rY[idx]`): `≤ (Q + 1) * 2 / nMod + 2 * N_max / 2^256`. -/
private lemma stages123_bound_rY {arity : Nat} {UserH : Type} (ctx : SpartanBranchCtx arity UserH)
    (ex : StagesBranchExtra ctx) {Q N_max : Nat}
    (hQ : OracleComp.IsQueryBoundP ctx.detProver (fun _ => True) Q)
    (hQG : OracleComp.IsQueryBoundP (detCompressedSNARKROMGame ctx.pp ctx.detProver) (fun _ => True) N_max)
    (yStar : Nat → List NovaROAns → Option (RelaxedR1CSWitness ctx.F))
    (idx : Fin ctx.shape.numRoundsY) :
    Pr{let ω ← sampleTape NovaROAns N_max}[
      ¬ BadPreimagePrefix (detCompressedSNARKROMGame ctx.pp ctx.detProver) Q ω ∧
      ¬ BadDigestPrefix Q ω ∧
      ∃ v, runView ctx.pp ctx.detProver ω = some v ∧ (ctx.getSp v.2.1).rYSlots.getD idx.val 0 < N_max ∧
        Stages123EvRY ctx ex yStar idx v] ≤
      (Q + 1 : ℝ≥0∞) * ((2 : ℝ≥0∞) / (ctx.nMod : ℝ≥0∞)) +
      ((N_max : ℝ≥0∞) / (2 ^ 256 : ℝ≥0∞)) + ((N_max : ℝ≥0∞) / (2 ^ 256 : ℝ≥0∞)) := by
  let _ := ctx.instFM; let _ := ctx.instTF; let _ := ctx.instACG; let _ := ctx.instLCC
  refine le_trans (prEvent_ratchet_root_bound_le ctx.pp ctx.detProver hQ hQG ctx.modLimbs ctx.nMod
    ctx.hLimbs ctx.hModEq ctx.hPos ctx.hBound ctx.ofCanonical ctx.hof
    (fun v => (ctx.getSp v.2.1).rYSlots.getD idx.val 0) (ex.hUniqS.rY idx.val idx.isLt) ?_ 2
    (Stages123EvRY ctx ex yStar idx) ?_) (by simp)
  · intro ω v hRun
    obtain ⟨ns, z0, p, stP, stV, logV, ds, htr, _, hCl, _, hAns, _⟩ := runView_unpack_trace ctx.pp ctx.detProver hRun
    have hSp := ctx.sp_spec htr
    rw [hAns, Array.length_toList]
    exact (spartan_stages123_strict_lt (ctx.sp_pw hCl) hSp.rXSlots_len hSp.rYSlots_len hSp.rUSlots_len hSp.cSlot_lt).2.2.2.1 idx.val idx.isLt
  · intro b pref hPrefLen rem stP hPR hNoBA hNoBD valsA hLenA
    let A_keys := ancestorExpandKeys pref b.val (62 * transcriptSqueezeMaxAttempts) stP
    let B_keys := expandKeys (pref[b.val]?.getD default).1 transcriptSqueezeMaxAttempts
    let pA := insertPrefillKeys (fun _ => none) A_keys valsA
    by_cases hEx : ∃ valsB, valsB.length = transcriptSqueezeMaxAttempts ∧
        ∃ res ∈ support ((simulateQ (lazyPrefillROImpl (insertPrefillKeys pA B_keys valsB)) rem).run stP),
        ∃ tail, tail.length = N_max - (b.val + 1) ∧
          runDetState projNovaROAns (pref ++ tail) (detCompressedSNARKROMGame ctx.pp ctx.detProver) (∅, fun _ => none, #[]) = res ∧
          ∃ v, runView ctx.pp ctx.detProver (pref ++ tail) = some v ∧ (ctx.getSp v.2.1).rYSlots.getD idx.val 0 = b.val ∧
            Stages123EvRY ctx ex yStar idx v
    · rcases hEx with ⟨valsB₀, hLB₀, res₀, hMem₀, tail₀, hTL₀, hEq₀, v₀, hRV₀, hSlot₀, W₀, hY₀, hPol₀, hNe₀, _, hDP₀, hDT₀⟩
      obtain ⟨ns₀, z0₀, p₀, stP₀, stV₀, logV₀, ds₀, htr₀, hDec₀, hCl₀, hProj₀, hAns₀, hSt₀⟩ :=
        runView_unpack_trace ctx.pp ctx.detProver hRV₀
      have hSp₀ := ctx.sp_spec htr₀
      have hUX₀ := ctx_ops_ux_eq ctx hProj₀
      have hEr₀ : ex.getErased v₀.1 = eraseSpartanSNARK (ctx.spProofOf p₀) := by rw [hProj₀, ex.erased_eq]
      let pP₀ := ((ex.getErased v₀.1).innerProof.polys[idx.val]'hPol₀).toPolynomial
        (sumcheckClaimAt UniPolyDeg2.eval (ex.getErased v₀.1).innerProof.polys (ctx.getSp v₀.2.1).rY
          ((ex.getErased v₀.1).vA + (ctx.getSp v₀.2.1).rIn * (ex.getErased v₀.1).vB +
            (ctx.getSp v₀.2.1).rIn * (ctx.getSp v₀.2.1).rIn * (ex.getErased v₀.1).vC) idx.val)
      let tP₀ := productRoundPoly
        (Sumcheck.foldBindFirst (MLE.buildBoundMatrixRowComb ctx.shape (EqPoly.evals (ctx.getSp v₀.2.1).rX) (ctx.getSp v₀.2.1).rIn)
          (ctx.getSp v₀.2.1).rY idx.val)
        (Sumcheck.foldBindFirst (MLE.assembleSplitZ ctx.shape (W₀.W.extract 0 ctx.shape.paddedVarsHalf)
          (ctx.getUX v₀.1 v₀.2.1).1 (ctx.getUX v₀.1 v₀.2.1).2) (ctx.getSp v₀.2.1).rY idx.val)
        (2 ^ (ctx.shape.numRoundsY - 1 - idx.val))
      refine ⟨(pP₀ - tP₀).roots.toFinset,
        poly_roots_finset_card_le (pP₀ - tP₀) 2 (sub_ne_zero.mpr hNe₀) (poly_sub_natDegree_le hDP₀ hDT₀),
        fun valsB hLB res hMem tail hTL hEq v hRV hSlot hEv => ?_⟩
      rcases hEv with ⟨W, hY, hPol, _, hEvEq, _, _⟩
      obtain ⟨ns, z0, p, stP', stV, logV, ds, htr, hDec, hCl, hProj, hAns, hSt⟩ :=
        runView_unpack_trace ctx.pp ctx.detProver hRV
      have hSp := ctx.sp_spec htr
      have hUX := ctx_ops_ux_eq ctx hProj
      have hEr : ex.getErased v.1 = eraseSpartanSNARK (ctx.spProofOf p) := by rw [hProj, ex.erased_eq]
      have hCB : ∀ q ∈ B_keys, stP.1 q = none :=
        stP_expand_none_of_not_badAtSlot _ b.val pref hPrefLen hNoBA hPR _
      have hAgPref : ∀ i < b.val + 1, (pref ++ tail)[i]?.getD default = (pref ++ tail₀)[i]?.getD default := fun i hi => by
        rw [List.getElem?_append_left (by omega), List.getElem?_append_left (by omega)]
      have hSlot0E : (ctx.getSp v₀.2.1).rYSlots[idx.val]'(by rw [hSp₀.rYSlots_len]; exact idx.isLt) = b.val := by
        rw [← list_getD_eq_getElem_aux]; exact hSlot₀
      have hSlotE : (ctx.getSp v.2.1).rYSlots[idx.val]'(by rw [hSp.rYSlots_len]; exact idx.isLt) = b.val := by
        rw [← list_getD_eq_getElem_aux]; exact hSlot
      obtain ⟨hSameU, hTauSlotEq, hRXSlotsEq, hrInSlotEq, hvA, hvB, hvC, _, hRYPre⟩ :=
        (spartan_back_stages123_all ctx.hCurve ctx.hPtInj ctx.hArrInj ctx.hScInj
          htr₀ htr (ctx.rnSlot_lt_tau htr₀).2 (ctx.rnSlot_lt_tau htr).2 (ctx.rnSlot_lt_tau htr₀).1 (ctx.rnSlot_lt_tau htr).1
          hSp₀ hSp (ctx.sp_pw hCl₀) (ctx.sp_pw hCl) hAgPref).2.2.1 idx.val idx.isLt (hSlot0E.trans hSlotE.symm) (by omega)
      have hS123₀ := spartanPairwise_stages123 (ctx.sp_pw hCl₀)
      have hrInLtB : (ctx.getSp v₀.2.1).rInSlot < b.val := by
        have hP := List.pairwise_cons.mp hS123₀.2.2.1
        have := hP.1 _ (List.getElem_mem (by rw [hSp₀.rYSlots_len]; exact idx.isLt)); omega
      have hTauLtB : (ctx.getSp v₀.2.1).tauSlot < b.val := by
        have := hS123₀.2.1 (ctx.getSp v₀.2.1).tauSlot (by simp); omega
      have huEq : (ctx.getUX v.1 v.2.1).1 = (ctx.getUX v₀.1 v₀.2.1).1 := by rw [← hUX.1, ← hUX₀.1, hSameU.2.2.1]
      have hxEq : (ctx.getUX v.1 v.2.1).2 = (ctx.getUX v₀.1 v₀.2.1).2 := by rw [← hUX.2, ← hUX₀.2, hSameU.2.2.2]
      have hWEq : W = W₀ := by
        have hTk0 := view_ans_take_eq_pref_take htr₀.tapeInvV hSp₀.tauSlot_lt (by omega)
        have hTk1 := view_ans_take_eq_pref_take htr.tapeInvV hSp.tauSlot_lt (by omega)
        rw [hAns₀, hTk0] at hY₀; rw [hAns, hTk1, ← hTauSlotEq, hY₀] at hY
        exact (Option.some.inj hY).symm
      have hSt0Eq : res₀.2 = stV₀ := by rw [← hEq₀]; exact hSt₀
      have hSt1Eq : res.2 = stV := by rw [← hEq]; exact hSt
      have hrInEq : (ctx.getSp v.2.1).rIn = (ctx.getSp v₀.2.1).rIn := by
        exact (ancestor_single_eq_of_prefill ctx.modLimbs ctx.ofCanonical hPrefLen hrInLtB
          (Nat.le_mul_of_pos_left _ (by omega))
          htr₀.tapeInvV htr.tapeInvV hSp₀.rInSlot_lt (hrInSlotEq ▸ hSp.rInSlot_lt)
          (effectiveExpandTape stP pA (pref[(ctx.getSp v₀.2.1).rInSlot]?.getD default).1 (62 * transcriptSqueezeMaxAttempts))
          (effectiveExpandTape_length ..)
          (prefill_ancestor_agree_st hNoBD hCB hLenA hLB₀ hMem₀ hSt0Eq hrInLtB)
          (prefill_ancestor_agree_st hNoBD hCB hLenA hLB hMem hSt1Eq hrInLtB)
          (ex.hChAg htr₀ hDec₀).2.2.1 (hrInSlotEq ▸ (ex.hChAg htr hDec).2.2.1)).symm
      have hRXEq : (ctx.getSp v.2.1).rX = (ctx.getSp v₀.2.1).rX := by
        refine Array.ext (hSp.rX_sz.trans hSp₀.rX_sz.symm) fun i hi1 hi0 => ?_
        have hiX : i < ctx.shape.numRoundsX := hSp.rX_sz ▸ hi1
        have hSLt : (ctx.getSp v₀.2.1).rXSlots[i]'(by rw [hSp₀.rXSlots_len]; exact hiX) < b.val := by
          have := hS123₀.2.1 _ (List.mem_cons_of_mem _ (List.getElem_mem (by rw [hSp₀.rXSlots_len]; exact hiX))); omega
        have hSz0 := (hSp₀.q_rX i hiX).2
        have hSz1 := (hSp.q_rX i hiX).2
        have h0Ch := (ex.hChAg htr₀ hDec₀).2.1 i hiX
        have h1Ch := (ex.hChAg htr hDec).2.1 i hiX
        rw [list_getD_eq_getElem_aux (by rw [hSp₀.rXSlots_len]; exact hiX)] at h0Ch
        rw [list_getD_eq_getElem_aux (by rw [hSp.rXSlots_len]; exact hiX)] at h1Ch
        have hSEq : (ctx.getSp v₀.2.1).rXSlots[i]'(by rw [hSp₀.rXSlots_len]; exact hiX) =
            (ctx.getSp v.2.1).rXSlots[i]'(by rw [hSp.rXSlots_len]; exact hiX) := by congr 1
        rw [← hSEq] at h1Ch
        have hEq := ancestor_single_eq_of_prefill ctx.modLimbs ctx.ofCanonical hPrefLen hSLt
          (Nat.le_mul_of_pos_left _ (by omega))
          htr₀.tapeInvV htr.tapeInvV hSz0 (hSEq ▸ hSz1)
          (effectiveExpandTape stP pA (pref[(ctx.getSp v₀.2.1).rXSlots[i]'(by rw [hSp₀.rXSlots_len]; exact hiX)]?.getD default).1 (62 * transcriptSqueezeMaxAttempts))
          (effectiveExpandTape_length ..)
          (prefill_ancestor_agree_st hNoBD hCB hLenA hLB₀ hMem₀ hSt0Eq hSLt)
          (prefill_ancestor_agree_st hNoBD hCB hLenA hLB hMem hSt1Eq hSLt)
          h0Ch h1Ch
        simp only [Array.getD, hi0, hi1, ↓reduceDIte] at hEq
        exact hEq.symm
      have hRYEqLt : ∀ i (hi : i < idx.val),
          (ctx.getSp v₀.2.1).rY.getD i 0 = (ctx.getSp v.2.1).rY.getD i 0 := by
        intro i hi
        have hiY : i < ctx.shape.numRoundsY := lt_trans hi idx.isLt
        have hSLt : (ctx.getSp v₀.2.1).rYSlots[i]'(by rw [hSp₀.rYSlots_len]; exact hiY) < b.val := by
          have hP := (List.pairwise_iff_getElem.mp (List.pairwise_cons.mp hS123₀.2.2.1).2) i idx.val
            (by rw [hSp₀.rYSlots_len]; exact hiY) (by rw [hSp₀.rYSlots_len]; exact idx.isLt) hi
          omega
        have hSEq := (hRYPre i (le_of_lt hi)).1
        have hSz0 := (hSp₀.q_rY i hiY).2
        have hSz1 := (hSp.q_rY i hiY).2
        have h0Ch := (ex.hChAg htr₀ hDec₀).2.2.2.1 i hiY
        have h1Ch := (ex.hChAg htr hDec).2.2.2.1 i hiY
        rw [list_getD_eq_getElem_aux (by rw [hSp₀.rYSlots_len]; exact hiY)] at h0Ch
        rw [list_getD_eq_getElem_aux (by rw [hSp.rYSlots_len]; exact hiY), ← hSEq] at h1Ch
        have hEq := ancestor_single_eq_of_prefill ctx.modLimbs ctx.ofCanonical hPrefLen hSLt
          (Nat.le_mul_of_pos_left _ (by omega))
          htr₀.tapeInvV htr.tapeInvV hSz0 (hSEq ▸ hSz1)
          (effectiveExpandTape stP pA (pref[(ctx.getSp v₀.2.1).rYSlots[i]'(by rw [hSp₀.rYSlots_len]; exact hiY)]?.getD default).1 (62 * transcriptSqueezeMaxAttempts))
          (effectiveExpandTape_length ..)
          (prefill_ancestor_agree_st hNoBD hCB hLenA hLB₀ hMem₀ hSt0Eq hSLt)
          (prefill_ancestor_agree_st hNoBD hCB hLenA hLB hMem hSt1Eq hSLt)
          h0Ch h1Ch
        simpa [Array.getD, hSp₀.rY_sz, hSp.rY_sz, hiY] using hEq
      have hInitEq : (ex.getErased v.1).vA + (ctx.getSp v.2.1).rIn * (ex.getErased v.1).vB +
          (ctx.getSp v.2.1).rIn * (ctx.getSp v.2.1).rIn * (ex.getErased v.1).vC =
          (ex.getErased v₀.1).vA + (ctx.getSp v₀.2.1).rIn * (ex.getErased v₀.1).vB +
          (ctx.getSp v₀.2.1).rIn * (ctx.getSp v₀.2.1).rIn * (ex.getErased v₀.1).vC := by
        simp [hEr, hEr₀, eraseSpartanSNARK, hvA, hvB, hvC, hrInEq]
      have hClaimEq : sumcheckClaimAt UniPolyDeg2.eval (ex.getErased v.1).innerProof.polys (ctx.getSp v.2.1).rY
            ((ex.getErased v.1).vA + (ctx.getSp v.2.1).rIn * (ex.getErased v.1).vB +
              (ctx.getSp v.2.1).rIn * (ctx.getSp v.2.1).rIn * (ex.getErased v.1).vC) idx.val =
          sumcheckClaimAt UniPolyDeg2.eval (ex.getErased v₀.1).innerProof.polys (ctx.getSp v₀.2.1).rY
            ((ex.getErased v₀.1).vA + (ctx.getSp v₀.2.1).rIn * (ex.getErased v₀.1).vB +
              (ctx.getSp v₀.2.1).rIn * (ctx.getSp v₀.2.1).rIn * (ex.getErased v₀.1).vC) idx.val := by
        refine sumcheckClaimAt_congr_lt UniPolyDeg2.eval _ _ _ _ _ _ hInitEq idx.val (fun i hi => ?_)
          (fun i hi => (hRYEqLt i hi).symm)
        have hiY : i < ctx.shape.numRoundsY := lt_trans hi idx.isLt
        refine ⟨by rw [hEr, eraseSpartanSNARK]; exact hSp.innerPolys_sz ▸ hiY,
          by rw [hEr₀, eraseSpartanSNARK]; exact hSp₀.innerPolys_sz ▸ hiY, fun _ _ => ?_⟩
        simp only [hEr, hEr₀, eraseSpartanSNARK]; exact ((hRYPre i (le_of_lt hi)).2).symm
      have hPolyIdxEq : (ex.getErased v.1).innerProof.polys[idx.val]'hPol =
          (ex.getErased v₀.1).innerProof.polys[idx.val]'hPol₀ := by
        simp only [hEr, hEr₀, eraseSpartanSNARK]; exact ((hRYPre idx.val le_rfl).2).symm
      have hFoldCon : ∀ (vec : Array ctx.F),
          Sumcheck.foldBindFirst vec (ctx.getSp v.2.1).rY idx.val =
          Sumcheck.foldBindFirst vec (ctx.getSp v₀.2.1).rY idx.val := fun vec => by
        refine foldBindFirst_congr_lt vec _ _ idx.val fun i hi => ?_
        have hiY : i < ctx.shape.numRoundsY := lt_trans hi idx.isLt
        refine ⟨hSp.rY_sz ▸ hiY, hSp₀.rY_sz ▸ hiY, fun h1 h0 => ?_⟩
        have hG := (hRYEqLt i hi).symm
        rwa [array_getD_eq_getElem_aux h1, array_getD_eq_getElem_aux h0] at hG
      have hPPEq : ((ex.getErased v.1).innerProof.polys[idx.val]'hPol).toPolynomial
            (sumcheckClaimAt UniPolyDeg2.eval (ex.getErased v.1).innerProof.polys (ctx.getSp v.2.1).rY
              ((ex.getErased v.1).vA + (ctx.getSp v.2.1).rIn * (ex.getErased v.1).vB +
                (ctx.getSp v.2.1).rIn * (ctx.getSp v.2.1).rIn * (ex.getErased v.1).vC) idx.val) = pP₀ := by
        dsimp only [pP₀]; rw [hPolyIdxEq, hClaimEq]
      have hTPEq : productRoundPoly
            (Sumcheck.foldBindFirst (MLE.buildBoundMatrixRowComb ctx.shape (EqPoly.evals (ctx.getSp v.2.1).rX) (ctx.getSp v.2.1).rIn)
              (ctx.getSp v.2.1).rY idx.val)
            (Sumcheck.foldBindFirst (MLE.assembleSplitZ ctx.shape (W.W.extract 0 ctx.shape.paddedVarsHalf)
              (ctx.getUX v.1 v.2.1).1 (ctx.getUX v.1 v.2.1).2) (ctx.getSp v.2.1).rY idx.val)
            (2 ^ (ctx.shape.numRoundsY - 1 - idx.val)) = tP₀ := by
        dsimp only [tP₀]; rw [hRXEq, hrInEq, hWEq, huEq, hxEq, hFoldCon, hFoldCon]
      rw [hPPEq, hTPEq] at hEvEq
      have hInS := mem_roots_toFinset_of_eval_eq hNe₀ hEvEq
      have hCurAg := prefill_current_agree rem stP pref b.val (62 * transcriptSqueezeMaxAttempts)
        transcriptSqueezeMaxAttempts (by decide) hCB valsA valsB hLB hMem
      have hSeedEq : (stV.2.2.toList[(ctx.getSp v.2.1).rYSlots.getD idx.val 0]?.getD default).1 = (pref[b.val]?.getD default).1 := by
        have hLt := (hSp.q_rY idx.val idx.isLt).2
        rw [← list_getD_eq_getElem_aux (by rw [hSp.rYSlots_len]; exact idx.isLt)] at hLt
        rw [hSlot] at hLt ⊢; exact congrArg Prod.fst (tapeInv_getElem?_eq_pref htr.tapeInvV hLt (by omega))
      obtain ⟨rest, hFA⟩ := (ex.hChAg htr hDec).2.2.2.1 idx.val idx.isLt valsB (le_of_eq hLB.symm) fun k hk => by
        dsimp only; rw [hSeedEq, ← hSt1Eq]; exact hCurAg k hk
      rw [hFA]
      have hGetEq : (ctx.getSp v.2.1).rY.getD idx.val (ctx.ofCanonical default) = (ctx.getSp v.2.1).rY.getD idx.val 0 := by
        simp [Array.getD, hSp.rY_sz, idx.isLt]
      rwa [hGetEq]
    · exact ⟨∅, by simp, fun valsB hLB res hMem tail hTL hEq v hRV hSlot hEv =>
        (hEx ⟨valsB, hLB, res, hMem, tail, hTL, hEq, v, hRV, hSlot, hEv⟩).elim⟩

/-- Bound for Disjunct 5 (`beta`): `≤ (Q + 1) * 1 / nMod + 2 * N_max / 2^256`. -/
private lemma stages123_bound_beta {arity : Nat} {UserH : Type} (ctx : SpartanBranchCtx arity UserH)
    (ex : StagesBranchExtra ctx) {Q N_max : Nat}
    (hQ : OracleComp.IsQueryBoundP ctx.detProver (fun _ => True) Q)
    (hQG : OracleComp.IsQueryBoundP (detCompressedSNARKROMGame ctx.pp ctx.detProver) (fun _ => True) N_max)
    (yStar : Nat → List NovaROAns → Option (RelaxedR1CSWitness ctx.F)) :
    Pr{let ω ← sampleTape NovaROAns N_max}[
      ¬ BadPreimagePrefix (detCompressedSNARKROMGame ctx.pp ctx.detProver) Q ω ∧
      ¬ BadDigestPrefix Q ω ∧
      ∃ v, runView ctx.pp ctx.detProver ω = some v ∧ (ctx.getSp v.2.1).betaSlot < N_max ∧
        Stages123EvBeta ctx ex yStar v] ≤
      (Q + 1 : ℝ≥0∞) * ((1 : ℝ≥0∞) / (ctx.nMod : ℝ≥0∞)) +
      ((N_max : ℝ≥0∞) / (2 ^ 256 : ℝ≥0∞)) + ((N_max : ℝ≥0∞) / (2 ^ 256 : ℝ≥0∞)) := by
  let _ := ctx.instFM; let _ := ctx.instTF; let _ := ctx.instACG; let _ := ctx.instLCC
  refine le_trans (prEvent_ratchet_root_bound_le ctx.pp ctx.detProver hQ hQG ctx.modLimbs ctx.nMod
    ctx.hLimbs ctx.hModEq ctx.hPos ctx.hBound ctx.ofCanonical ctx.hof
    (fun v => (ctx.getSp v.2.1).betaSlot) ex.hUniqS.beta ?_ 1 (Stages123EvBeta ctx ex yStar) ?_) (by simp)
  · intro ω v hRun
    obtain ⟨ns, z0, p, stP, stV, logV, ds, htr, _, hCl, _, hAns, _⟩ := runView_unpack_trace ctx.pp ctx.detProver hRun
    have hSp := ctx.sp_spec htr
    rw [hAns, Array.length_toList]
    exact (spartan_stages123_strict_lt (ctx.sp_pw hCl) hSp.rXSlots_len hSp.rYSlots_len hSp.rUSlots_len hSp.cSlot_lt).2.2.2.2.1
  · intro b pref hPrefLen rem stP hPR hNoBA hNoBD valsA hLenA
    let A_keys := ancestorExpandKeys pref b.val (62 * transcriptSqueezeMaxAttempts) stP
    let B_keys := expandKeys (pref[b.val]?.getD default).1 transcriptSqueezeMaxAttempts
    let pA := insertPrefillKeys (fun _ => none) A_keys valsA
    by_cases hEx : ∃ valsB, valsB.length = transcriptSqueezeMaxAttempts ∧
        ∃ res ∈ support ((simulateQ (lazyPrefillROImpl (insertPrefillKeys pA B_keys valsB)) rem).run stP),
        ∃ tail, tail.length = N_max - (b.val + 1) ∧
          runDetState projNovaROAns (pref ++ tail) (detCompressedSNARKROMGame ctx.pp ctx.detProver) (∅, fun _ => none, #[]) = res ∧
          ∃ v, runView ctx.pp ctx.detProver (pref ++ tail) = some v ∧ (ctx.getSp v.2.1).betaSlot = b.val ∧
            Stages123EvBeta ctx ex yStar v
    · rcases hEx with ⟨valsB₀, hLB₀, res₀, hMem₀, tail₀, hTL₀, hEq₀, v₀, hRV₀, hSlot₀, W₀, hY₀, hNe₀, _⟩
      obtain ⟨ns₀, z0₀, p₀, stP₀, stV₀, logV₀, ds₀, htr₀, hDec₀, hCl₀, hProj₀, hAns₀, hSt₀⟩ :=
        runView_unpack_trace ctx.pp ctx.detProver hRV₀
      have hSp₀ := ctx.sp_spec htr₀
      have hEr₀ : ex.getErased v₀.1 = eraseSpartanSNARK (ctx.spProofOf p₀) := by rw [hProj₀, ex.erased_eq]
      let a0 := (ex.getErased v₀.1).vW - MLE.eval (W₀.W.extract 0 ctx.shape.paddedVarsHalf) ((ctx.getSp v₀.2.1).rY.extract 1)
      let b0 := (ex.getErased v₀.1).vE - MLE.eval (W₀.E.extract 0 ctx.shape.paddedCons) (ctx.getSp v₀.2.1).rX
      have hNeSub : a0 ≠ 0 ∨ b0 ≠ 0 := by
        rcases hNe₀ with h | h
        · exact Or.inl (sub_ne_zero.mpr h)
        · exact Or.inr (sub_ne_zero.mpr h)
      obtain ⟨hCard, hMemR⟩ := deg1_root_finset a0 b0 hNeSub
      refine ⟨_, hCard, fun valsB hLB res hMem tail hTL hEq v hRV hSlot hEv => ?_⟩
      rcases hEv with ⟨W, hY, _, hHit⟩
      obtain ⟨ns, z0, p, stP', stV, logV, ds, htr, hDec, hCl, hProj, hAns, hSt⟩ :=
        runView_unpack_trace ctx.pp ctx.detProver hRV
      have hSp := ctx.sp_spec htr
      have hEr : ex.getErased v.1 = eraseSpartanSNARK (ctx.spProofOf p) := by rw [hProj, ex.erased_eq]
      have hCB : ∀ q ∈ B_keys, stP.1 q = none :=
        stP_expand_none_of_not_badAtSlot _ b.val pref hPrefLen hNoBA hPR _
      have hAgPref : ∀ i < b.val + 1, (pref ++ tail)[i]?.getD default = (pref ++ tail₀)[i]?.getD default := fun i hi => by
        rw [List.getElem?_append_left (by omega), List.getElem?_append_left (by omega)]
      obtain ⟨_, hTauSlotEq, hRXSlotsEq, _, hRYSlotsEq, _, _, _, _, hvE, hvW⟩ :=
        (spartan_back_stages123_all ctx.hCurve ctx.hPtInj ctx.hArrInj ctx.hScInj
          htr₀ htr (ctx.rnSlot_lt_tau htr₀).2 (ctx.rnSlot_lt_tau htr).2 (ctx.rnSlot_lt_tau htr₀).1 (ctx.rnSlot_lt_tau htr).1
          hSp₀ hSp (ctx.sp_pw hCl₀) (ctx.sp_pw hCl) hAgPref).2.2.2.1 (by omega) (by omega)
      have hS123₀ := spartanPairwise_stages123 (ctx.sp_pw hCl₀)
      have hrInLtB : (ctx.getSp v₀.2.1).rInSlot < b.val := by
        have := hS123₀.2.2.2.1 (ctx.getSp v₀.2.1).rInSlot (by simp); omega
      have hTauLtB : (ctx.getSp v₀.2.1).tauSlot < b.val := by
        have := hS123₀.2.1 (ctx.getSp v₀.2.1).tauSlot (by simp); omega
      have hWEq : W = W₀ := by
        have hTk0 := view_ans_take_eq_pref_take htr₀.tapeInvV hSp₀.tauSlot_lt (by omega)
        have hTk1 := view_ans_take_eq_pref_take htr.tapeInvV hSp.tauSlot_lt (by omega)
        rw [hAns₀, hTk0] at hY₀; rw [hAns, hTk1, ← hTauSlotEq, hY₀] at hY
        exact (Option.some.inj hY).symm
      have hSt0Eq : res₀.2 = stV₀ := by rw [← hEq₀]; exact hSt₀
      have hSt1Eq : res.2 = stV := by rw [← hEq]; exact hSt
      have hRXEq : (ctx.getSp v.2.1).rX = (ctx.getSp v₀.2.1).rX := by
        refine Array.ext (hSp.rX_sz.trans hSp₀.rX_sz.symm) fun i hi1 hi0 => ?_
        have hiX : i < ctx.shape.numRoundsX := hSp.rX_sz ▸ hi1
        have hSLt : (ctx.getSp v₀.2.1).rXSlots[i]'(by rw [hSp₀.rXSlots_len]; exact hiX) < b.val := by
          have := hS123₀.2.1 _ (List.mem_cons_of_mem _ (List.getElem_mem (by rw [hSp₀.rXSlots_len]; exact hiX))); omega
        have hSz0 := (hSp₀.q_rX i hiX).2; have hSz1 := (hSp.q_rX i hiX).2
        have h0Ch := (ex.hChAg htr₀ hDec₀).2.1 i hiX; have h1Ch := (ex.hChAg htr hDec).2.1 i hiX
        rw [list_getD_eq_getElem_aux (by rw [hSp₀.rXSlots_len]; exact hiX)] at h0Ch
        rw [list_getD_eq_getElem_aux (by rw [hSp.rXSlots_len]; exact hiX)] at h1Ch
        have hSEq : (ctx.getSp v₀.2.1).rXSlots[i]'(by rw [hSp₀.rXSlots_len]; exact hiX) =
            (ctx.getSp v.2.1).rXSlots[i]'(by rw [hSp.rXSlots_len]; exact hiX) := by congr 1
        rw [← hSEq] at h1Ch
        have hEq := ancestor_single_eq_of_prefill ctx.modLimbs ctx.ofCanonical hPrefLen hSLt
          (Nat.le_mul_of_pos_left _ (by omega))
          htr₀.tapeInvV htr.tapeInvV hSz0 (hSEq ▸ hSz1)
          (effectiveExpandTape stP pA (pref[(ctx.getSp v₀.2.1).rXSlots[i]'(by rw [hSp₀.rXSlots_len]; exact hiX)]?.getD default).1 (62 * transcriptSqueezeMaxAttempts))
          (effectiveExpandTape_length ..)
          (prefill_ancestor_agree_st hNoBD hCB hLenA hLB₀ hMem₀ hSt0Eq hSLt)
          (prefill_ancestor_agree_st hNoBD hCB hLenA hLB hMem hSt1Eq hSLt)
          h0Ch h1Ch
        simp only [Array.getD, hi0, hi1, ↓reduceDIte] at hEq; exact hEq.symm
      have hRYEq : (ctx.getSp v.2.1).rY = (ctx.getSp v₀.2.1).rY := by
        refine Array.ext (hSp.rY_sz.trans hSp₀.rY_sz.symm) fun i hi1 hi0 => ?_
        have hiY : i < ctx.shape.numRoundsY := hSp.rY_sz ▸ hi1
        have hSLt : (ctx.getSp v₀.2.1).rYSlots[i]'(by rw [hSp₀.rYSlots_len]; exact hiY) < b.val := by
          have := hS123₀.2.2.2.1 _ (List.mem_cons_of_mem _ (List.getElem_mem (by rw [hSp₀.rYSlots_len]; exact hiY))); omega
        have hSz0 := (hSp₀.q_rY i hiY).2; have hSz1 := (hSp.q_rY i hiY).2
        have h0Ch := (ex.hChAg htr₀ hDec₀).2.2.2.1 i hiY; have h1Ch := (ex.hChAg htr hDec).2.2.2.1 i hiY
        rw [list_getD_eq_getElem_aux (by rw [hSp₀.rYSlots_len]; exact hiY)] at h0Ch
        rw [list_getD_eq_getElem_aux (by rw [hSp.rYSlots_len]; exact hiY)] at h1Ch
        have hSEq : (ctx.getSp v₀.2.1).rYSlots[i]'(by rw [hSp₀.rYSlots_len]; exact hiY) =
            (ctx.getSp v.2.1).rYSlots[i]'(by rw [hSp.rYSlots_len]; exact hiY) := by congr 1
        rw [← hSEq] at h1Ch
        have hEq := ancestor_single_eq_of_prefill ctx.modLimbs ctx.ofCanonical hPrefLen hSLt
          (Nat.le_mul_of_pos_left _ (by omega))
          htr₀.tapeInvV htr.tapeInvV hSz0 (hSEq ▸ hSz1)
          (effectiveExpandTape stP pA (pref[(ctx.getSp v₀.2.1).rYSlots[i]'(by rw [hSp₀.rYSlots_len]; exact hiY)]?.getD default).1 (62 * transcriptSqueezeMaxAttempts))
          (effectiveExpandTape_length ..)
          (prefill_ancestor_agree_st hNoBD hCB hLenA hLB₀ hMem₀ hSt0Eq hSLt)
          (prefill_ancestor_agree_st hNoBD hCB hLenA hLB hMem hSt1Eq hSLt)
          h0Ch h1Ch
        simp only [Array.getD, hi0, hi1, ↓reduceDIte] at hEq; exact hEq.symm
      have hvWE : (ex.getErased v.1).vW = (ex.getErased v₀.1).vW := by simp [hEr, hEr₀, eraseSpartanSNARK, hvW]
      have hvEE : (ex.getErased v.1).vE = (ex.getErased v₀.1).vE := by simp [hEr, hEr₀, eraseSpartanSNARK, hvE]
      rw [hvWE, hvEE, hWEq, hRXEq, hRYEq] at hHit
      have hInS := hMemR (ctx.getSp v.2.1).beta hHit
      have hCurAg := prefill_current_agree rem stP pref b.val (62 * transcriptSqueezeMaxAttempts)
        transcriptSqueezeMaxAttempts (by decide) hCB valsA valsB hLB hMem
      have hSeedEq : (stV.2.2.toList[(ctx.getSp v.2.1).betaSlot]?.getD default).1 = (pref[b.val]?.getD default).1 := by
        have hLt := hSp.betaSlot_lt
        rw [hSlot] at hLt ⊢; exact congrArg Prod.fst (tapeInv_getElem?_eq_pref htr.tapeInvV hLt (by omega))
      obtain ⟨rest, hFA⟩ := (ex.hChAg htr hDec).2.2.2.2.1 valsB (le_of_eq hLB.symm) fun k hk => by
        dsimp only; rw [hSeedEq, ← hSt1Eq]; exact hCurAg k hk
      rw [hFA]; exact hInS
    · exact ⟨∅, by simp, fun valsB hLB res hMem tail hTL hEq v hRV hSlot hEv =>
        (hEx ⟨valsB, hLB, res, hMem, tail, hTL, hEq, v, hRV, hSlot, hEv⟩).elim⟩

/-- Bound for Disjunct 6 (`rU[idx]`): `≤ (Q + 1) * 2 / nMod + 2 * N_max / 2^256`. -/
private lemma stages123_bound_rU {arity : Nat} {UserH : Type} (ctx : SpartanBranchCtx arity UserH)
    (ex : StagesBranchExtra ctx) {Q N_max : Nat}
    (hQ : OracleComp.IsQueryBoundP ctx.detProver (fun _ => True) Q)
    (hQG : OracleComp.IsQueryBoundP (detCompressedSNARKROMGame ctx.pp ctx.detProver) (fun _ => True) N_max)
    (yStar : Nat → List NovaROAns → Option (RelaxedR1CSWitness ctx.F))
    (idx : Fin ctx.shape.numRoundsK) :
    Pr{let ω ← sampleTape NovaROAns N_max}[
      ¬ BadPreimagePrefix (detCompressedSNARKROMGame ctx.pp ctx.detProver) Q ω ∧
      ¬ BadDigestPrefix Q ω ∧
      ∃ v, runView ctx.pp ctx.detProver ω = some v ∧ (ctx.getSp v.2.1).rUSlots.getD idx.val 0 < N_max ∧
        Stages123EvRU ctx ex yStar idx v] ≤
      (Q + 1 : ℝ≥0∞) * ((2 : ℝ≥0∞) / (ctx.nMod : ℝ≥0∞)) +
      ((N_max : ℝ≥0∞) / (2 ^ 256 : ℝ≥0∞)) + ((N_max : ℝ≥0∞) / (2 ^ 256 : ℝ≥0∞)) := by
  let _ := ctx.instFM; let _ := ctx.instTF; let _ := ctx.instACG; let _ := ctx.instLCC
  refine le_trans (prEvent_ratchet_root_bound_le ctx.pp ctx.detProver hQ hQG ctx.modLimbs ctx.nMod
    ctx.hLimbs ctx.hModEq ctx.hPos ctx.hBound ctx.ofCanonical ctx.hof
    (fun v => (ctx.getSp v.2.1).rUSlots.getD idx.val 0) (ex.hUniqS.rU idx.val idx.isLt) ?_ 2
    (Stages123EvRU ctx ex yStar idx) ?_) (by simp)
  · intro ω v hRun
    obtain ⟨ns, z0, p, stP, stV, logV, ds, htr, _, hCl, _, hAns, _⟩ := runView_unpack_trace ctx.pp ctx.detProver hRun
    have hSp := ctx.sp_spec htr
    rw [hAns, Array.length_toList]
    exact (spartan_stages123_strict_lt (ctx.sp_pw hCl) hSp.rXSlots_len hSp.rYSlots_len hSp.rUSlots_len hSp.cSlot_lt).2.2.2.2.2.1 idx.val idx.isLt
  · intro b pref hPrefLen rem stP hPR hNoBA hNoBD valsA hLenA
    let A_keys := ancestorExpandKeys pref b.val (62 * transcriptSqueezeMaxAttempts) stP
    let B_keys := expandKeys (pref[b.val]?.getD default).1 transcriptSqueezeMaxAttempts
    let pA := insertPrefillKeys (fun _ => none) A_keys valsA
    by_cases hEx : ∃ valsB, valsB.length = transcriptSqueezeMaxAttempts ∧
        ∃ res ∈ support ((simulateQ (lazyPrefillROImpl (insertPrefillKeys pA B_keys valsB)) rem).run stP),
        ∃ tail, tail.length = N_max - (b.val + 1) ∧
          runDetState projNovaROAns (pref ++ tail) (detCompressedSNARKROMGame ctx.pp ctx.detProver) (∅, fun _ => none, #[]) = res ∧
          ∃ v, runView ctx.pp ctx.detProver (pref ++ tail) = some v ∧ (ctx.getSp v.2.1).rUSlots.getD idx.val 0 = b.val ∧
            Stages123EvRU ctx ex yStar idx v
    · rcases hEx with ⟨valsB₀, hLB₀, res₀, hMem₀, tail₀, hTL₀, hEq₀, v₀, hRV₀, hSlot₀, W₀, hY₀, hPol₀, hNe₀, _, hDP₀, hDT₀⟩
      obtain ⟨ns₀, z0₀, p₀, stP₀, stV₀, logV₀, ds₀, htr₀, hDec₀, hCl₀, hProj₀, hAns₀, hSt₀⟩ :=
        runView_unpack_trace ctx.pp ctx.detProver hRV₀
      have hSp₀ := ctx.sp_spec htr₀
      have hEr₀ : ex.getErased v₀.1 = eraseSpartanSNARK (ctx.spProofOf p₀) := by rw [hProj₀, ex.erased_eq]
      let bW₀ := EqPoly.evals (MLE.liftPointMSB ctx.shape.numRoundsK ((ctx.getSp v₀.2.1).rY.extract 1))
      let bE₀ := EqPoly.evals (MLE.liftPointMSB ctx.shape.numRoundsK (ctx.getSp v₀.2.1).rX)
      let pP₀ := ((ex.getErased v₀.1).batchProof.polys[idx.val]'hPol₀).toPolynomial
        (sumcheckClaimAt UniPolyDeg2.eval (ex.getErased v₀.1).batchProof.polys (ctx.getSp v₀.2.1).rU
          ((ex.getErased v₀.1).vW + (ctx.getSp v₀.2.1).beta * (ex.getErased v₀.1).vE) idx.val)
      let tP₀ := batchRoundPoly
        (Sumcheck.foldBindFirst W₀.W (ctx.getSp v₀.2.1).rU idx.val)
        (Sumcheck.foldBindFirst W₀.E (ctx.getSp v₀.2.1).rU idx.val)
        (Sumcheck.foldBindFirst bW₀ (ctx.getSp v₀.2.1).rU idx.val)
        (Sumcheck.foldBindFirst bE₀ (ctx.getSp v₀.2.1).rU idx.val) (ctx.getSp v₀.2.1).beta
        (2 ^ (ctx.shape.numRoundsK - 1 - idx.val))
      refine ⟨(pP₀ - tP₀).roots.toFinset,
        poly_roots_finset_card_le (pP₀ - tP₀) 2 (sub_ne_zero.mpr hNe₀) (poly_sub_natDegree_le hDP₀ hDT₀),
        fun valsB hLB res hMem tail hTL hEq v hRV hSlot hEv => ?_⟩
      rcases hEv with ⟨W, hY, hPol, _, hEvEq, _, _⟩
      obtain ⟨ns, z0, p, stP', stV, logV, ds, htr, hDec, hCl, hProj, hAns, hSt⟩ :=
        runView_unpack_trace ctx.pp ctx.detProver hRV
      have hSp := ctx.sp_spec htr
      have hEr : ex.getErased v.1 = eraseSpartanSNARK (ctx.spProofOf p) := by rw [hProj, ex.erased_eq]
      have hCB : ∀ q ∈ B_keys, stP.1 q = none :=
        stP_expand_none_of_not_badAtSlot _ b.val pref hPrefLen hNoBA hPR _
      have hAgPref : ∀ i < b.val + 1, (pref ++ tail)[i]?.getD default = (pref ++ tail₀)[i]?.getD default := fun i hi => by
        rw [List.getElem?_append_left (by omega), List.getElem?_append_left (by omega)]
      have hSlot0E : (ctx.getSp v₀.2.1).rUSlots[idx.val]'(by rw [hSp₀.rUSlots_len]; exact idx.isLt) = b.val := by
        rw [← list_getD_eq_getElem_aux]; exact hSlot₀
      have hSlotE : (ctx.getSp v.2.1).rUSlots[idx.val]'(by rw [hSp.rUSlots_len]; exact idx.isLt) = b.val := by
        rw [← list_getD_eq_getElem_aux]; exact hSlot
      obtain ⟨_, hTauSlotEq, hRXSlotsEq, _, hRYSlotsEq, hBetaSlotEq, hvE, hvW, hRUPre⟩ :=
        (spartan_back_stages123_all ctx.hCurve ctx.hPtInj ctx.hArrInj ctx.hScInj
          htr₀ htr (ctx.rnSlot_lt_tau htr₀).2 (ctx.rnSlot_lt_tau htr).2 (ctx.rnSlot_lt_tau htr₀).1 (ctx.rnSlot_lt_tau htr).1
          hSp₀ hSp (ctx.sp_pw hCl₀) (ctx.sp_pw hCl) hAgPref).2.2.2.2.1 idx.val idx.isLt (hSlot0E.trans hSlotE.symm) (by omega)
      have hS123₀ := spartanPairwise_stages123 (ctx.sp_pw hCl₀)
      have hBetaLtB : (ctx.getSp v₀.2.1).betaSlot < b.val := by
        have hP := List.pairwise_cons.mp hS123₀.2.2.2.2.1
        have := hP.1 _ (List.getElem_mem (by rw [hSp₀.rUSlots_len]; exact idx.isLt)); omega
      have hrInLtB : (ctx.getSp v₀.2.1).rInSlot < b.val := by
        have := hS123₀.2.2.2.1 (ctx.getSp v₀.2.1).rInSlot (by simp); omega
      have hTauLtB : (ctx.getSp v₀.2.1).tauSlot < b.val := by
        have := hS123₀.2.1 (ctx.getSp v₀.2.1).tauSlot (by simp); omega
      have hWEq : W = W₀ := by
        have hTk0 := view_ans_take_eq_pref_take htr₀.tapeInvV hSp₀.tauSlot_lt (by omega)
        have hTk1 := view_ans_take_eq_pref_take htr.tapeInvV hSp.tauSlot_lt (by omega)
        rw [hAns₀, hTk0] at hY₀; rw [hAns, hTk1, ← hTauSlotEq, hY₀] at hY
        exact (Option.some.inj hY).symm
      have hSt0Eq : res₀.2 = stV₀ := by rw [← hEq₀]; exact hSt₀
      have hSt1Eq : res.2 = stV := by rw [← hEq]; exact hSt
      have hBetaEq : (ctx.getSp v.2.1).beta = (ctx.getSp v₀.2.1).beta := by
        exact (ancestor_single_eq_of_prefill ctx.modLimbs ctx.ofCanonical hPrefLen hBetaLtB
          (Nat.le_mul_of_pos_left _ (by omega))
          htr₀.tapeInvV htr.tapeInvV hSp₀.betaSlot_lt (hBetaSlotEq ▸ hSp.betaSlot_lt)
          (effectiveExpandTape stP pA (pref[(ctx.getSp v₀.2.1).betaSlot]?.getD default).1 (62 * transcriptSqueezeMaxAttempts))
          (effectiveExpandTape_length ..)
          (prefill_ancestor_agree_st hNoBD hCB hLenA hLB₀ hMem₀ hSt0Eq hBetaLtB)
          (prefill_ancestor_agree_st hNoBD hCB hLenA hLB hMem hSt1Eq hBetaLtB)
          (ex.hChAg htr₀ hDec₀).2.2.2.2.1 (hBetaSlotEq ▸ (ex.hChAg htr hDec).2.2.2.2.1)).symm
      have hRXEq : (ctx.getSp v.2.1).rX = (ctx.getSp v₀.2.1).rX := by
        refine Array.ext (hSp.rX_sz.trans hSp₀.rX_sz.symm) fun i hi1 hi0 => ?_
        have hiX : i < ctx.shape.numRoundsX := hSp.rX_sz ▸ hi1
        have hSLt : (ctx.getSp v₀.2.1).rXSlots[i]'(by rw [hSp₀.rXSlots_len]; exact hiX) < b.val := by
          have := hS123₀.2.1 _ (List.mem_cons_of_mem _ (List.getElem_mem (by rw [hSp₀.rXSlots_len]; exact hiX))); omega
        have hSz0 := (hSp₀.q_rX i hiX).2; have hSz1 := (hSp.q_rX i hiX).2
        have h0Ch := (ex.hChAg htr₀ hDec₀).2.1 i hiX; have h1Ch := (ex.hChAg htr hDec).2.1 i hiX
        rw [list_getD_eq_getElem_aux (by rw [hSp₀.rXSlots_len]; exact hiX)] at h0Ch
        rw [list_getD_eq_getElem_aux (by rw [hSp.rXSlots_len]; exact hiX)] at h1Ch
        have hSEq : (ctx.getSp v₀.2.1).rXSlots[i]'(by rw [hSp₀.rXSlots_len]; exact hiX) =
            (ctx.getSp v.2.1).rXSlots[i]'(by rw [hSp.rXSlots_len]; exact hiX) := by congr 1
        rw [← hSEq] at h1Ch
        have hEq := ancestor_single_eq_of_prefill ctx.modLimbs ctx.ofCanonical hPrefLen hSLt
          (Nat.le_mul_of_pos_left _ (by omega))
          htr₀.tapeInvV htr.tapeInvV hSz0 (hSEq ▸ hSz1)
          (effectiveExpandTape stP pA (pref[(ctx.getSp v₀.2.1).rXSlots[i]'(by rw [hSp₀.rXSlots_len]; exact hiX)]?.getD default).1 (62 * transcriptSqueezeMaxAttempts))
          (effectiveExpandTape_length ..)
          (prefill_ancestor_agree_st hNoBD hCB hLenA hLB₀ hMem₀ hSt0Eq hSLt)
          (prefill_ancestor_agree_st hNoBD hCB hLenA hLB hMem hSt1Eq hSLt)
          h0Ch h1Ch
        simp only [Array.getD, hi0, hi1, ↓reduceDIte] at hEq; exact hEq.symm
      have hRYEq : (ctx.getSp v.2.1).rY = (ctx.getSp v₀.2.1).rY := by
        refine Array.ext (hSp.rY_sz.trans hSp₀.rY_sz.symm) fun i hi1 hi0 => ?_
        have hiY : i < ctx.shape.numRoundsY := hSp.rY_sz ▸ hi1
        have hSLt : (ctx.getSp v₀.2.1).rYSlots[i]'(by rw [hSp₀.rYSlots_len]; exact hiY) < b.val := by
          have := hS123₀.2.2.2.1 _ (List.mem_cons_of_mem _ (List.getElem_mem (by rw [hSp₀.rYSlots_len]; exact hiY))); omega
        have hSz0 := (hSp₀.q_rY i hiY).2; have hSz1 := (hSp.q_rY i hiY).2
        have h0Ch := (ex.hChAg htr₀ hDec₀).2.2.2.1 i hiY; have h1Ch := (ex.hChAg htr hDec).2.2.2.1 i hiY
        rw [list_getD_eq_getElem_aux (by rw [hSp₀.rYSlots_len]; exact hiY)] at h0Ch
        rw [list_getD_eq_getElem_aux (by rw [hSp.rYSlots_len]; exact hiY)] at h1Ch
        have hSEq : (ctx.getSp v₀.2.1).rYSlots[i]'(by rw [hSp₀.rYSlots_len]; exact hiY) =
            (ctx.getSp v.2.1).rYSlots[i]'(by rw [hSp.rYSlots_len]; exact hiY) := by congr 1
        rw [← hSEq] at h1Ch
        have hEq := ancestor_single_eq_of_prefill ctx.modLimbs ctx.ofCanonical hPrefLen hSLt
          (Nat.le_mul_of_pos_left _ (by omega))
          htr₀.tapeInvV htr.tapeInvV hSz0 (hSEq ▸ hSz1)
          (effectiveExpandTape stP pA (pref[(ctx.getSp v₀.2.1).rYSlots[i]'(by rw [hSp₀.rYSlots_len]; exact hiY)]?.getD default).1 (62 * transcriptSqueezeMaxAttempts))
          (effectiveExpandTape_length ..)
          (prefill_ancestor_agree_st hNoBD hCB hLenA hLB₀ hMem₀ hSt0Eq hSLt)
          (prefill_ancestor_agree_st hNoBD hCB hLenA hLB hMem hSt1Eq hSLt)
          h0Ch h1Ch
        simp only [Array.getD, hi0, hi1, ↓reduceDIte] at hEq; exact hEq.symm
      have hRUEqLt : ∀ i (hi : i < idx.val),
          (ctx.getSp v₀.2.1).rU.getD i 0 = (ctx.getSp v.2.1).rU.getD i 0 := by
        intro i hi
        have hiK : i < ctx.shape.numRoundsK := lt_trans hi idx.isLt
        have hSLt : (ctx.getSp v₀.2.1).rUSlots[i]'(by rw [hSp₀.rUSlots_len]; exact hiK) < b.val := by
          have hP := (List.pairwise_iff_getElem.mp (List.pairwise_cons.mp hS123₀.2.2.2.2.1).2) i idx.val
            (by rw [hSp₀.rUSlots_len]; exact hiK) (by rw [hSp₀.rUSlots_len]; exact idx.isLt) hi
          omega
        have hSEq := (hRUPre i (le_of_lt hi)).1
        have hSz0 := (hSp₀.q_rU i hiK).2; have hSz1 := (hSp.q_rU i hiK).2
        have h0Ch := (ex.hChAg htr₀ hDec₀).2.2.2.2.2.1 i hiK
        have h1Ch := (ex.hChAg htr hDec).2.2.2.2.2.1 i hiK
        rw [list_getD_eq_getElem_aux (by rw [hSp₀.rUSlots_len]; exact hiK)] at h0Ch
        rw [list_getD_eq_getElem_aux (by rw [hSp.rUSlots_len]; exact hiK), ← hSEq] at h1Ch
        have hEq := ancestor_single_eq_of_prefill ctx.modLimbs ctx.ofCanonical hPrefLen hSLt
          (Nat.le_mul_of_pos_left _ (by omega))
          htr₀.tapeInvV htr.tapeInvV hSz0 (hSEq ▸ hSz1)
          (effectiveExpandTape stP pA (pref[(ctx.getSp v₀.2.1).rUSlots[i]'(by rw [hSp₀.rUSlots_len]; exact hiK)]?.getD default).1 (62 * transcriptSqueezeMaxAttempts))
          (effectiveExpandTape_length ..)
          (prefill_ancestor_agree_st hNoBD hCB hLenA hLB₀ hMem₀ hSt0Eq hSLt)
          (prefill_ancestor_agree_st hNoBD hCB hLenA hLB hMem hSt1Eq hSLt)
          h0Ch h1Ch
        simpa [Array.getD, hSp₀.rU_sz, hSp.rU_sz, hiK] using hEq
      have hInitEq : (ex.getErased v.1).vW + (ctx.getSp v.2.1).beta * (ex.getErased v.1).vE =
          (ex.getErased v₀.1).vW + (ctx.getSp v₀.2.1).beta * (ex.getErased v₀.1).vE := by
        simp [hEr, hEr₀, eraseSpartanSNARK, hvW, hvE, hBetaEq]
      have hClaimEq : sumcheckClaimAt UniPolyDeg2.eval (ex.getErased v.1).batchProof.polys (ctx.getSp v.2.1).rU
            ((ex.getErased v.1).vW + (ctx.getSp v.2.1).beta * (ex.getErased v.1).vE) idx.val =
          sumcheckClaimAt UniPolyDeg2.eval (ex.getErased v₀.1).batchProof.polys (ctx.getSp v₀.2.1).rU
            ((ex.getErased v₀.1).vW + (ctx.getSp v₀.2.1).beta * (ex.getErased v₀.1).vE) idx.val := by
        refine sumcheckClaimAt_congr_lt UniPolyDeg2.eval _ _ _ _ _ _ hInitEq idx.val (fun i hi => ?_)
          (fun i hi => (hRUEqLt i hi).symm)
        have hiK : i < ctx.shape.numRoundsK := lt_trans hi idx.isLt
        refine ⟨by rw [hEr, eraseSpartanSNARK]; exact hSp.batchPolys_sz ▸ hiK,
          by rw [hEr₀, eraseSpartanSNARK]; exact hSp₀.batchPolys_sz ▸ hiK, fun _ _ => ?_⟩
        simp only [hEr, hEr₀, eraseSpartanSNARK]; exact ((hRUPre i (le_of_lt hi)).2).symm
      have hPolyIdxEq : (ex.getErased v.1).batchProof.polys[idx.val]'hPol =
          (ex.getErased v₀.1).batchProof.polys[idx.val]'hPol₀ := by
        simp only [hEr, hEr₀, eraseSpartanSNARK]; exact ((hRUPre idx.val le_rfl).2).symm
      have hFoldCon : ∀ (vec : Array ctx.F),
          Sumcheck.foldBindFirst vec (ctx.getSp v.2.1).rU idx.val =
          Sumcheck.foldBindFirst vec (ctx.getSp v₀.2.1).rU idx.val := fun vec => by
        refine foldBindFirst_congr_lt vec _ _ idx.val fun i hi => ?_
        have hiK : i < ctx.shape.numRoundsK := lt_trans hi idx.isLt
        refine ⟨hSp.rU_sz ▸ hiK, hSp₀.rU_sz ▸ hiK, fun h1 h0 => ?_⟩
        have hG := (hRUEqLt i hi).symm
        rwa [array_getD_eq_getElem_aux h1, array_getD_eq_getElem_aux h0] at hG
      have hPPEq : ((ex.getErased v.1).batchProof.polys[idx.val]'hPol).toPolynomial
            (sumcheckClaimAt UniPolyDeg2.eval (ex.getErased v.1).batchProof.polys (ctx.getSp v.2.1).rU
              ((ex.getErased v.1).vW + (ctx.getSp v.2.1).beta * (ex.getErased v.1).vE) idx.val) = pP₀ := by
        dsimp only [pP₀]; rw [hPolyIdxEq, hClaimEq]
      have hTPEq : batchRoundPoly
            (Sumcheck.foldBindFirst W.W (ctx.getSp v.2.1).rU idx.val)
            (Sumcheck.foldBindFirst W.E (ctx.getSp v.2.1).rU idx.val)
            (Sumcheck.foldBindFirst (EqPoly.evals (MLE.liftPointMSB ctx.shape.numRoundsK ((ctx.getSp v.2.1).rY.extract 1)))
              (ctx.getSp v.2.1).rU idx.val)
            (Sumcheck.foldBindFirst (EqPoly.evals (MLE.liftPointMSB ctx.shape.numRoundsK (ctx.getSp v.2.1).rX))
              (ctx.getSp v.2.1).rU idx.val) (ctx.getSp v.2.1).beta (2 ^ (ctx.shape.numRoundsK - 1 - idx.val)) = tP₀ := by
        dsimp only [tP₀, bW₀, bE₀]; rw [hWEq, hRYEq, hRXEq, hBetaEq, hFoldCon, hFoldCon, hFoldCon, hFoldCon]
      rw [hPPEq, hTPEq] at hEvEq
      have hInS := mem_roots_toFinset_of_eval_eq hNe₀ hEvEq
      have hCurAg := prefill_current_agree rem stP pref b.val (62 * transcriptSqueezeMaxAttempts)
        transcriptSqueezeMaxAttempts (by decide) hCB valsA valsB hLB hMem
      have hSeedEq : (stV.2.2.toList[(ctx.getSp v.2.1).rUSlots.getD idx.val 0]?.getD default).1 = (pref[b.val]?.getD default).1 := by
        have hLt := (hSp.q_rU idx.val idx.isLt).2
        rw [← list_getD_eq_getElem_aux (by rw [hSp.rUSlots_len]; exact idx.isLt)] at hLt
        rw [hSlot] at hLt ⊢; exact congrArg Prod.fst (tapeInv_getElem?_eq_pref htr.tapeInvV hLt (by omega))
      obtain ⟨rest, hFA⟩ := (ex.hChAg htr hDec).2.2.2.2.2.1 idx.val idx.isLt valsB (le_of_eq hLB.symm) fun k hk => by
        dsimp only; rw [hSeedEq, ← hSt1Eq]; exact hCurAg k hk
      rw [hFA]
      have hGetEq : (ctx.getSp v.2.1).rU.getD idx.val (ctx.ofCanonical default) = (ctx.getSp v.2.1).rU.getD idx.val 0 := by
        simp [Array.getD, hSp.rU_sz, idx.isLt]
      rwa [hGetEq]
    · exact ⟨∅, by simp, fun valsB hLB res hMem tail hTL hEq v hRV hSlot hEv =>
        (hEx ⟨valsB, hLB, res, hMem, tail, hTL, hEq, v, hRV, hSlot, hEv⟩).elim⟩

/-- Bound for Disjunct 7 (`alpha`): `≤ (Q + 1) * 1 / nMod + 2 * N_max / 2^256`. -/
private lemma stages123_bound_alpha {arity : Nat} {UserH : Type} (ctx : SpartanBranchCtx arity UserH)
    (ex : StagesBranchExtra ctx) {Q N_max : Nat}
    (hQ : OracleComp.IsQueryBoundP ctx.detProver (fun _ => True) Q)
    (hQG : OracleComp.IsQueryBoundP (detCompressedSNARKROMGame ctx.pp ctx.detProver) (fun _ => True) N_max)
    (yStar : Nat → List NovaROAns → Option (RelaxedR1CSWitness ctx.F)) :
    Pr{let ω ← sampleTape NovaROAns N_max}[
      ¬ BadPreimagePrefix (detCompressedSNARKROMGame ctx.pp ctx.detProver) Q ω ∧
      ¬ BadDigestPrefix Q ω ∧
      ∃ v, runView ctx.pp ctx.detProver ω = some v ∧ (ctx.getSp v.2.1).alphaSlot < N_max ∧
        Stages123EvAlpha ctx ex yStar v] ≤
      (Q + 1 : ℝ≥0∞) * ((1 : ℝ≥0∞) / (ctx.nMod : ℝ≥0∞)) +
      ((N_max : ℝ≥0∞) / (2 ^ 256 : ℝ≥0∞)) + ((N_max : ℝ≥0∞) / (2 ^ 256 : ℝ≥0∞)) := by
  let _ := ctx.instFM; let _ := ctx.instTF; let _ := ctx.instACG; let _ := ctx.instLCC
  refine le_trans (prEvent_ratchet_root_bound_le ctx.pp ctx.detProver hQ hQG ctx.modLimbs ctx.nMod
    ctx.hLimbs ctx.hModEq ctx.hPos ctx.hBound ctx.ofCanonical ctx.hof
    (fun v => (ctx.getSp v.2.1).alphaSlot) ex.hUniqS.alpha ?_ 1 (Stages123EvAlpha ctx ex yStar) ?_) (by simp)
  · intro ω v hRun
    obtain ⟨ns, z0, p, stP, stV, logV, ds, htr, _, hCl, _, hAns, _⟩ := runView_unpack_trace ctx.pp ctx.detProver hRun
    have hSp := ctx.sp_spec htr
    rw [hAns, Array.length_toList]
    exact (spartan_stages123_strict_lt (ctx.sp_pw hCl) hSp.rXSlots_len hSp.rYSlots_len hSp.rUSlots_len hSp.cSlot_lt).2.2.2.2.2.2
  · intro b pref hPrefLen rem stP hPR hNoBA hNoBD valsA hLenA
    let A_keys := ancestorExpandKeys pref b.val (62 * transcriptSqueezeMaxAttempts) stP
    let B_keys := expandKeys (pref[b.val]?.getD default).1 transcriptSqueezeMaxAttempts
    let pA := insertPrefillKeys (fun _ => none) A_keys valsA
    by_cases hEx : ∃ valsB, valsB.length = transcriptSqueezeMaxAttempts ∧
        ∃ res ∈ support ((simulateQ (lazyPrefillROImpl (insertPrefillKeys pA B_keys valsB)) rem).run stP),
        ∃ tail, tail.length = N_max - (b.val + 1) ∧
          runDetState projNovaROAns (pref ++ tail) (detCompressedSNARKROMGame ctx.pp ctx.detProver) (∅, fun _ => none, #[]) = res ∧
          ∃ v, runView ctx.pp ctx.detProver (pref ++ tail) = some v ∧ (ctx.getSp v.2.1).alphaSlot = b.val ∧
            Stages123EvAlpha ctx ex yStar v
    · rcases hEx with ⟨valsB₀, hLB₀, res₀, hMem₀, tail₀, hTL₀, hEq₀, v₀, hRV₀, hSlot₀, W₀, hY₀, hNe₀, _⟩
      obtain ⟨ns₀, z0₀, p₀, stP₀, stV₀, logV₀, ds₀, htr₀, hDec₀, hCl₀, hProj₀, hAns₀, hSt₀⟩ :=
        runView_unpack_trace ctx.pp ctx.detProver hRV₀
      have hSp₀ := ctx.sp_spec htr₀
      have hEr₀ : ex.getErased v₀.1 = eraseSpartanSNARK (ctx.spProofOf p₀) := by rw [hProj₀, ex.erased_eq]
      let a0 := (ex.getErased v₀.1).wU - MLE.eval W₀.W (ctx.getSp v₀.2.1).rU
      let b0 := (ex.getErased v₀.1).eU - MLE.eval W₀.E (ctx.getSp v₀.2.1).rU
      have hNeSub : a0 ≠ 0 ∨ b0 ≠ 0 := by
        rcases hNe₀ with h | h
        · exact Or.inl (sub_ne_zero.mpr h)
        · exact Or.inr (sub_ne_zero.mpr h)
      obtain ⟨hCard, hMemR⟩ := deg1_root_finset a0 b0 hNeSub
      refine ⟨_, hCard, fun valsB hLB res hMem tail hTL hEq v hRV hSlot hEv => ?_⟩
      rcases hEv with ⟨W, hY, _, hHit⟩
      obtain ⟨ns, z0, p, stP', stV, logV, ds, htr, hDec, hCl, hProj, hAns, hSt⟩ :=
        runView_unpack_trace ctx.pp ctx.detProver hRV
      have hSp := ctx.sp_spec htr
      have hEr : ex.getErased v.1 = eraseSpartanSNARK (ctx.spProofOf p) := by rw [hProj, ex.erased_eq]
      have hCB : ∀ q ∈ B_keys, stP.1 q = none :=
        stP_expand_none_of_not_badAtSlot _ b.val pref hPrefLen hNoBA hPR _
      have hAgPref : ∀ i < b.val + 1, (pref ++ tail)[i]?.getD default = (pref ++ tail₀)[i]?.getD default := fun i hi => by
        rw [List.getElem?_append_left (by omega), List.getElem?_append_left (by omega)]
      obtain ⟨_, hTauSlotEq, _, _, _, _, hRUSlotsEq, hwU, heU⟩ :=
        (spartan_back_stages123_all ctx.hCurve ctx.hPtInj ctx.hArrInj ctx.hScInj
          htr₀ htr (ctx.rnSlot_lt_tau htr₀).2 (ctx.rnSlot_lt_tau htr).2 (ctx.rnSlot_lt_tau htr₀).1 (ctx.rnSlot_lt_tau htr).1
          hSp₀ hSp (ctx.sp_pw hCl₀) (ctx.sp_pw hCl) hAgPref).2.2.2.2.2 (by omega) (by omega)
      have hS123₀ := spartanPairwise_stages123 (ctx.sp_pw hCl₀)
      have hBetaLtB : (ctx.getSp v₀.2.1).betaSlot < b.val := by
        have := hS123₀.2.2.2.2.2 (ctx.getSp v₀.2.1).betaSlot (by simp); omega
      have hrInLtB : (ctx.getSp v₀.2.1).rInSlot < b.val := by
        have := hS123₀.2.2.2.1 (ctx.getSp v₀.2.1).rInSlot (by simp); omega
      have hTauLtB : (ctx.getSp v₀.2.1).tauSlot < b.val := by
        have := hS123₀.2.1 (ctx.getSp v₀.2.1).tauSlot (by simp); omega
      have hWEq : W = W₀ := by
        have hTk0 := view_ans_take_eq_pref_take htr₀.tapeInvV hSp₀.tauSlot_lt (by omega)
        have hTk1 := view_ans_take_eq_pref_take htr.tapeInvV hSp.tauSlot_lt (by omega)
        rw [hAns₀, hTk0] at hY₀; rw [hAns, hTk1, ← hTauSlotEq, hY₀] at hY
        exact (Option.some.inj hY).symm
      have hSt0Eq : res₀.2 = stV₀ := by rw [← hEq₀]; exact hSt₀
      have hSt1Eq : res.2 = stV := by rw [← hEq]; exact hSt
      have hRUEq : (ctx.getSp v.2.1).rU = (ctx.getSp v₀.2.1).rU := by
        refine Array.ext (hSp.rU_sz.trans hSp₀.rU_sz.symm) fun i hi1 hi0 => ?_
        have hiK : i < ctx.shape.numRoundsK := hSp.rU_sz ▸ hi1
        have hSLt : (ctx.getSp v₀.2.1).rUSlots[i]'(by rw [hSp₀.rUSlots_len]; exact hiK) < b.val := by
          have := hS123₀.2.2.2.2.2 _ (List.mem_cons_of_mem _ (List.getElem_mem (by rw [hSp₀.rUSlots_len]; exact hiK))); omega
        have hSz0 := (hSp₀.q_rU i hiK).2; have hSz1 := (hSp.q_rU i hiK).2
        have h0Ch := (ex.hChAg htr₀ hDec₀).2.2.2.2.2.1 i hiK; have h1Ch := (ex.hChAg htr hDec).2.2.2.2.2.1 i hiK
        rw [list_getD_eq_getElem_aux (by rw [hSp₀.rUSlots_len]; exact hiK)] at h0Ch
        rw [list_getD_eq_getElem_aux (by rw [hSp.rUSlots_len]; exact hiK)] at h1Ch
        have hSEq : (ctx.getSp v₀.2.1).rUSlots[i]'(by rw [hSp₀.rUSlots_len]; exact hiK) =
            (ctx.getSp v.2.1).rUSlots[i]'(by rw [hSp.rUSlots_len]; exact hiK) := by congr 1
        rw [← hSEq] at h1Ch
        have hEq := ancestor_single_eq_of_prefill ctx.modLimbs ctx.ofCanonical hPrefLen hSLt
          (Nat.le_mul_of_pos_left _ (by omega))
          htr₀.tapeInvV htr.tapeInvV hSz0 (hSEq ▸ hSz1)
          (effectiveExpandTape stP pA (pref[(ctx.getSp v₀.2.1).rUSlots[i]'(by rw [hSp₀.rUSlots_len]; exact hiK)]?.getD default).1 (62 * transcriptSqueezeMaxAttempts))
          (effectiveExpandTape_length ..)
          (prefill_ancestor_agree_st hNoBD hCB hLenA hLB₀ hMem₀ hSt0Eq hSLt)
          (prefill_ancestor_agree_st hNoBD hCB hLenA hLB hMem hSt1Eq hSLt)
          h0Ch h1Ch
        simp only [Array.getD, hi0, hi1, ↓reduceDIte] at hEq; exact hEq.symm
      have hwUE : (ex.getErased v.1).wU = (ex.getErased v₀.1).wU := by simp [hEr, hEr₀, eraseSpartanSNARK, hwU]
      have heUE : (ex.getErased v.1).eU = (ex.getErased v₀.1).eU := by simp [hEr, hEr₀, eraseSpartanSNARK, heU]
      rw [hwUE, heUE, hWEq, hRUEq] at hHit
      have hInS := hMemR (ctx.getSp v.2.1).alpha hHit
      have hCurAg := prefill_current_agree rem stP pref b.val (62 * transcriptSqueezeMaxAttempts)
        transcriptSqueezeMaxAttempts (by decide) hCB valsA valsB hLB hMem
      have hSeedEq : (stV.2.2.toList[(ctx.getSp v.2.1).alphaSlot]?.getD default).1 = (pref[b.val]?.getD default).1 := by
        have hLt := hSp.alphaSlot_lt
        rw [hSlot] at hLt ⊢; exact congrArg Prod.fst (tapeInv_getElem?_eq_pref htr.tapeInvV hLt (by omega))
      obtain ⟨rest, hFA⟩ := (ex.hChAg htr hDec).2.2.2.2.2.2 valsB (le_of_eq hLB.symm) fun k hk => by
        dsimp only; rw [hSeedEq, ← hSt1Eq]; exact hCurAg k hk
      rw [hFA]; exact hInS
    · exact ⟨∅, by simp, fun valsB hLB res hMem tail hTL hEq v hRV hSlot hEv =>
        (hEx ⟨valsB, hLB, res, hMem, tail, hTL, hEq, v, hRV, hSlot, hEv⟩).elim⟩

/-! ### Section D Part 2: `spartanStage4ExtractRun_{primary,secondary}_fail_le` & Birthday Assembly -/

private lemma prEvent_mono_support {α : Type} (c : ProbComp α) (P Q : α → Prop)
    (h : ∀ x ∈ support c, P x → Q x) :
    Pr{let x ← c}[P x] ≤ Pr{let x ← c}[Q x] := by
  classical
  let : MeasurableSpace α := ⊤
  rw [prEvent_eq_evalDist_of_discrete, prEvent_eq_evalDist_of_discrete]
  rw [← MeasureTheory.lintegral_indicator_one MeasurableSet.of_discrete,
      ← MeasureTheory.lintegral_indicator_one MeasurableSet.of_discrete]
  refine MeasureTheory.lintegral_mono_ae
    (evalDist.ae_of_forall_mem_support _ _ MeasurableSet.of_discrete fun x hx => ?_)
  by_cases hP : P x
  · simp [Set.indicator, hP, h x hx hP]
  · simp [Set.indicator, hP]

private lemma prEvent_exists_fin_le {α : Type} (c : ProbComp α) {n : Nat} (P : Fin n → α → Prop) :
    Pr{let x ← c}[∃ i : Fin n, P i x] ≤ ∑ i : Fin n, Pr{let x ← c}[P i x] := by
  classical
  let : MeasurableSpace α := ⊤
  simp_rw [prEvent_eq_evalDist_of_discrete]
  have hEq : {x | ∃ i : Fin n, P i x} = ⋃ i ∈ (Finset.univ : Finset (Fin n)), {x | P i x} := by
    ext x; simp
  rw [hEq]
  exact MeasureTheory.measure_biUnion_finset_le Finset.univ (fun i => {x | P i x})

private lemma prEvent_evalPureRew_bind {arity : Nat} {UserH α β : Type}
    (pp : PublicParams arity UserH)
    (detProver : OracleComp NovaROSpec (Nat × Vector VestaFp arity × CompressedSNARK arity))
    (N_max : Nat) (a : BoundaryRewindM arity α) (f : α → BoundaryRewindM arity β) (P : β → Prop) :
    let : MeasurableSpace (α × Nat) := ⊤
    Pr{let x ← evalPureRew pp detProver N_max (a >>= f)}[P x.1] =
      ∫⁻ p : α × Nat, Pr{let q ← evalPureRew pp detProver N_max (f p.1)}[P q.1]
        ∂𝒟[evalPureRew pp detProver N_max a] := by
  dsimp only
  let : MeasurableSpace (α × Nat) := ⊤
  rw [evalPureRew_bind, prEvent_bind_eq_lintegral_of_discrete]
  refine MeasureTheory.lintegral_congr_ae (Filter.Eventually.of_forall fun p => ?_)
  dsimp only
  rw [prEvent_map_eq]

private lemma lintegral_indicator_le_prEvent {α : Type} (c : ProbComp α)
    (f : α → ℝ≥0∞) (P : α → Prop)
    (hLe : ∀ x ∈ support c, f x ≤ 1)
    (hZero : ∀ x ∈ support c, ¬ P x → f x = 0) :
    let : MeasurableSpace α := ⊤
    (∫⁻ x : α, f x ∂𝒟[c]) ≤ Pr{let x ← c}[P x] := by
  classical
  dsimp only
  let : MeasurableSpace α := ⊤
  rw [prEvent_eq_evalDist_of_discrete, ← MeasureTheory.lintegral_indicator_one MeasurableSet.of_discrete]
  refine MeasureTheory.lintegral_mono_ae
    (evalDist.ae_of_forall_mem_support _ _ MeasurableSet.of_discrete fun x hx => ?_)
  by_cases hP : P x
  · simp [Set.indicator, hP, hLe x hx]
  · simp [Set.indicator, hP, hZero x hx hP]

private lemma two_div_256_eq (N_max : Nat) :
    ((N_max : ℝ≥0∞) / (2 ^ 256 : ℝ≥0∞)) + ((N_max : ℝ≥0∞) / (2 ^ 256 : ℝ≥0∞)) =
      ((4 * N_max : Nat) : ℝ≥0∞) / (2 * (2 ^ 256 : ℝ≥0∞)) := by
  have h2 : (2 : ℝ≥0∞) ≠ 0 := by norm_num
  have h2t : (2 : ℝ≥0∞) ≠ ⊤ := by norm_num
  rw [← ENNReal.add_div, ← two_mul, show ((4 * N_max : Nat) : ℝ≥0∞) = 2 * (2 * (N_max : ℝ≥0∞)) by push_cast; ring,
    ENNReal.mul_div_mul_left _ _ h2 h2t]

/-- Union bound over all 7 pure Stages 1–3 + `alpha` algebraic events. -/
private lemma stages123_all_events_le {arity : Nat} {UserH : Type} (ctx : SpartanBranchCtx arity UserH)
    (ex : StagesBranchExtra ctx) {Q N_max : Nat}
    (hQ : OracleComp.IsQueryBoundP ctx.detProver (fun _ => True) Q)
    (hQG : OracleComp.IsQueryBoundP (detCompressedSNARKROMGame ctx.pp ctx.detProver) (fun _ => True) N_max)
    (hKLe : ctx.shape.numRoundsK ≤ 62)
    (yStar : Nat → List NovaROAns → Option (RelaxedR1CSWitness ctx.F))
    (hyValid : ∀ b pref W, yStar b pref = some W → ValidTauWitness ctx b pref W) :
    Pr{let ω ← sampleTape NovaROAns N_max}[
      ¬ BadPreimagePrefix (detCompressedSNARKROMGame ctx.pp ctx.detProver) Q ω ∧
      ¬ BadDigestPrefix Q ω ∧
      ∃ v, runView ctx.pp ctx.detProver ω = some v ∧
        (Stages123EvTau ctx yStar v ∨
         (∃ idx : Fin ctx.shape.numRoundsX, Stages123EvRX ctx ex yStar idx v) ∨
         Stages123EvRIn ctx ex yStar v ∨
         (∃ idx : Fin ctx.shape.numRoundsY, Stages123EvRY ctx ex yStar idx v) ∨
         Stages123EvBeta ctx ex yStar v ∨
         (∃ idx : Fin ctx.shape.numRoundsK, Stages123EvRU ctx ex yStar idx v) ∨
         Stages123EvAlpha ctx ex yStar v)] ≤
      (Q + 1 : ℝ≥0∞) * spartanIOPInteractiveError ctx.nMod ctx.shape +
      (((ctx.shape.numRoundsX + ctx.shape.numRoundsY + ctx.shape.numRoundsK + 4) * 4 * N_max : Nat) : ℝ≥0∞) /
        (2 * (2 ^ 256 : ℝ≥0∞)) := by
  let _ := ctx.instFM; let _ := ctx.instTF; let _ := ctx.instACG; let _ := ctx.instLCC
  let oa := detCompressedSNARKROMGame ctx.pp ctx.detProver
  let G : List NovaROAns → Prop := fun ω => ¬ BadPreimagePrefix oa Q ω ∧ ¬ BadDigestPrefix Q ω
  have h1 := stages123_bound_tau ctx ex hQ hQG hKLe yStar hyValid
  have h2 := fun idx => stages123_bound_rX ctx ex hQ hQG hKLe yStar idx
  have h3 := stages123_bound_rIn ctx ex hQ hQG yStar
  have h4 := fun idx => stages123_bound_rY ctx ex hQ hQG yStar idx
  have h5 := stages123_bound_beta ctx ex hQ hQG yStar
  have h6 := fun idx => stages123_bound_rU ctx ex hQ hQG yStar idx
  have h7 := stages123_bound_alpha ctx ex hQ hQG yStar
  have hSplit :
      Pr{let ω ← sampleTape NovaROAns N_max}[
        G ω ∧ ∃ v, runView ctx.pp ctx.detProver ω = some v ∧
          (Stages123EvTau ctx yStar v ∨
           (∃ idx : Fin ctx.shape.numRoundsX, Stages123EvRX ctx ex yStar idx v) ∨
           Stages123EvRIn ctx ex yStar v ∨
           (∃ idx : Fin ctx.shape.numRoundsY, Stages123EvRY ctx ex yStar idx v) ∨
           Stages123EvBeta ctx ex yStar v ∨
           (∃ idx : Fin ctx.shape.numRoundsK, Stages123EvRU ctx ex yStar idx v) ∨
           Stages123EvAlpha ctx ex yStar v)] ≤
      Pr{let ω ← sampleTape NovaROAns N_max}[G ω ∧ ∃ v, runView ctx.pp ctx.detProver ω = some v ∧ (ctx.getSp v.2.1).tauSlot < N_max ∧ Stages123EvTau ctx yStar v] +
      (∑ idx : Fin ctx.shape.numRoundsX, Pr{let ω ← sampleTape NovaROAns N_max}[G ω ∧ ∃ v, runView ctx.pp ctx.detProver ω = some v ∧ (ctx.getSp v.2.1).rXSlots.getD idx.val 0 < N_max ∧ Stages123EvRX ctx ex yStar idx v]) +
      Pr{let ω ← sampleTape NovaROAns N_max}[G ω ∧ ∃ v, runView ctx.pp ctx.detProver ω = some v ∧ (ctx.getSp v.2.1).rInSlot < N_max ∧ Stages123EvRIn ctx ex yStar v] +
      (∑ idx : Fin ctx.shape.numRoundsY, Pr{let ω ← sampleTape NovaROAns N_max}[G ω ∧ ∃ v, runView ctx.pp ctx.detProver ω = some v ∧ (ctx.getSp v.2.1).rYSlots.getD idx.val 0 < N_max ∧ Stages123EvRY ctx ex yStar idx v]) +
      Pr{let ω ← sampleTape NovaROAns N_max}[G ω ∧ ∃ v, runView ctx.pp ctx.detProver ω = some v ∧ (ctx.getSp v.2.1).betaSlot < N_max ∧ Stages123EvBeta ctx ex yStar v] +
      (∑ idx : Fin ctx.shape.numRoundsK, Pr{let ω ← sampleTape NovaROAns N_max}[G ω ∧ ∃ v, runView ctx.pp ctx.detProver ω = some v ∧ (ctx.getSp v.2.1).rUSlots.getD idx.val 0 < N_max ∧ Stages123EvRU ctx ex yStar idx v]) +
      Pr{let ω ← sampleTape NovaROAns N_max}[G ω ∧ ∃ v, runView ctx.pp ctx.detProver ω = some v ∧ (ctx.getSp v.2.1).alphaSlot < N_max ∧ Stages123EvAlpha ctx ex yStar v] := by
    have hImp : ∀ ω ∈ support (sampleTape NovaROAns N_max),
        (G ω ∧ ∃ v, runView ctx.pp ctx.detProver ω = some v ∧
          (Stages123EvTau ctx yStar v ∨
           (∃ idx : Fin ctx.shape.numRoundsX, Stages123EvRX ctx ex yStar idx v) ∨
           Stages123EvRIn ctx ex yStar v ∨
           (∃ idx : Fin ctx.shape.numRoundsY, Stages123EvRY ctx ex yStar idx v) ∨
           Stages123EvBeta ctx ex yStar v ∨
           (∃ idx : Fin ctx.shape.numRoundsK, Stages123EvRU ctx ex yStar idx v) ∨
           Stages123EvAlpha ctx ex yStar v)) →
        ((((((G ω ∧ ∃ v, runView ctx.pp ctx.detProver ω = some v ∧ (ctx.getSp v.2.1).tauSlot < N_max ∧ Stages123EvTau ctx yStar v) ∨
           (∃ idx : Fin ctx.shape.numRoundsX, G ω ∧ ∃ v, runView ctx.pp ctx.detProver ω = some v ∧ (ctx.getSp v.2.1).rXSlots.getD idx.val 0 < N_max ∧ Stages123EvRX ctx ex yStar idx v)) ∨
           (G ω ∧ ∃ v, runView ctx.pp ctx.detProver ω = some v ∧ (ctx.getSp v.2.1).rInSlot < N_max ∧ Stages123EvRIn ctx ex yStar v)) ∨
           (∃ idx : Fin ctx.shape.numRoundsY, G ω ∧ ∃ v, runView ctx.pp ctx.detProver ω = some v ∧ (ctx.getSp v.2.1).rYSlots.getD idx.val 0 < N_max ∧ Stages123EvRY ctx ex yStar idx v)) ∨
           (G ω ∧ ∃ v, runView ctx.pp ctx.detProver ω = some v ∧ (ctx.getSp v.2.1).betaSlot < N_max ∧ Stages123EvBeta ctx ex yStar v)) ∨
           (∃ idx : Fin ctx.shape.numRoundsK, G ω ∧ ∃ v, runView ctx.pp ctx.detProver ω = some v ∧ (ctx.getSp v.2.1).rUSlots.getD idx.val 0 < N_max ∧ Stages123EvRU ctx ex yStar idx v)) ∨
           (G ω ∧ ∃ v, runView ctx.pp ctx.detProver ω = some v ∧ (ctx.getSp v.2.1).alphaSlot < N_max ∧ Stages123EvAlpha ctx ex yStar v) := by
      rintro ω hω ⟨hG, v, hRV, hDisj⟩
      have hLenV : v.2.2.2.length ≤ N_max :=
        (runView_ans_take_eq ctx.pp ctx.detProver hQG (sampleTape_length _ _ hω) hRV).1
      obtain ⟨_, _, _, _, stV, _, _, htr, _, _, _, hAns, _⟩ := runView_unpack_trace ctx.pp ctx.detProver hRV
      have hSp := ctx.sp_spec htr
      have hSzLe : stV.2.2.size ≤ N_max := by rw [← Array.length_toList, ← hAns]; exact hLenV
      rcases hDisj with hE | ⟨idx, hE⟩ | hE | ⟨idx, hE⟩ | hE | ⟨idx, hE⟩ | hE
      · left; left; left; left; left; left
        exact ⟨hG, v, hRV, lt_of_lt_of_le hSp.tauSlot_lt hSzLe, hE⟩
      · left; left; left; left; left; right
        have hLt := (hSp.q_rX idx.val idx.isLt).2
        rw [← list_getD_eq_getElem_aux (by rw [hSp.rXSlots_len]; exact idx.isLt)] at hLt
        exact ⟨idx, hG, v, hRV, lt_of_lt_of_le hLt hSzLe, hE⟩
      · left; left; left; left; right
        exact ⟨hG, v, hRV, lt_of_lt_of_le hSp.rInSlot_lt hSzLe, hE⟩
      · left; left; left; right
        have hLt := (hSp.q_rY idx.val idx.isLt).2
        rw [← list_getD_eq_getElem_aux (by rw [hSp.rYSlots_len]; exact idx.isLt)] at hLt
        exact ⟨idx, hG, v, hRV, lt_of_lt_of_le hLt hSzLe, hE⟩
      · left; left; right
        exact ⟨hG, v, hRV, lt_of_lt_of_le hSp.betaSlot_lt hSzLe, hE⟩
      · left; right
        have hLt := (hSp.q_rU idx.val idx.isLt).2
        rw [← list_getD_eq_getElem_aux (by rw [hSp.rUSlots_len]; exact idx.isLt)] at hLt
        exact ⟨idx, hG, v, hRV, lt_of_lt_of_le hLt hSzLe, hE⟩
      · right
        exact ⟨hG, v, hRV, lt_of_lt_of_le hSp.alphaSlot_lt hSzLe, hE⟩
    refine le_trans (prEvent_mono_support _ _ _ hImp) ?_
    refine le_trans (prEvent_or_le_aux _ _ _) (add_le_add ?_ le_rfl)
    refine le_trans (prEvent_or_le_aux _ _ _) (add_le_add ?_ (prEvent_exists_fin_le _ _))
    refine le_trans (prEvent_or_le_aux _ _ _) (add_le_add ?_ le_rfl)
    refine le_trans (prEvent_or_le_aux _ _ _) (add_le_add ?_ (prEvent_exists_fin_le _ _))
    refine le_trans (prEvent_or_le_aux _ _ _) (add_le_add ?_ le_rfl)
    exact le_trans (prEvent_or_le_aux _ _ _) (add_le_add le_rfl (prEvent_exists_fin_le _ _))
  have hSumLe :
      Pr{let ω ← sampleTape NovaROAns N_max}[G ω ∧ ∃ v, runView ctx.pp ctx.detProver ω = some v ∧ (ctx.getSp v.2.1).tauSlot < N_max ∧ Stages123EvTau ctx yStar v] +
      (∑ idx : Fin ctx.shape.numRoundsX, Pr{let ω ← sampleTape NovaROAns N_max}[G ω ∧ ∃ v, runView ctx.pp ctx.detProver ω = some v ∧ (ctx.getSp v.2.1).rXSlots.getD idx.val 0 < N_max ∧ Stages123EvRX ctx ex yStar idx v]) +
      Pr{let ω ← sampleTape NovaROAns N_max}[G ω ∧ ∃ v, runView ctx.pp ctx.detProver ω = some v ∧ (ctx.getSp v.2.1).rInSlot < N_max ∧ Stages123EvRIn ctx ex yStar v] +
      (∑ idx : Fin ctx.shape.numRoundsY, Pr{let ω ← sampleTape NovaROAns N_max}[G ω ∧ ∃ v, runView ctx.pp ctx.detProver ω = some v ∧ (ctx.getSp v.2.1).rYSlots.getD idx.val 0 < N_max ∧ Stages123EvRY ctx ex yStar idx v]) +
      Pr{let ω ← sampleTape NovaROAns N_max}[G ω ∧ ∃ v, runView ctx.pp ctx.detProver ω = some v ∧ (ctx.getSp v.2.1).betaSlot < N_max ∧ Stages123EvBeta ctx ex yStar v] +
      (∑ idx : Fin ctx.shape.numRoundsK, Pr{let ω ← sampleTape NovaROAns N_max}[G ω ∧ ∃ v, runView ctx.pp ctx.detProver ω = some v ∧ (ctx.getSp v.2.1).rUSlots.getD idx.val 0 < N_max ∧ Stages123EvRU ctx ex yStar idx v]) +
      Pr{let ω ← sampleTape NovaROAns N_max}[G ω ∧ ∃ v, runView ctx.pp ctx.detProver ω = some v ∧ (ctx.getSp v.2.1).alphaSlot < N_max ∧ Stages123EvAlpha ctx ex yStar v] ≤
      ((Q + 1 : ℝ≥0∞) * ((ctx.shape.numRoundsX : ℝ≥0∞) / (ctx.nMod : ℝ≥0∞)) + ((4 * N_max : Nat) : ℝ≥0∞) / (2 * (2 ^ 256 : ℝ≥0∞))) +
      (ctx.shape.numRoundsX : ℝ≥0∞) * ((Q + 1 : ℝ≥0∞) * ((3 : ℝ≥0∞) / (ctx.nMod : ℝ≥0∞)) + ((4 * N_max : Nat) : ℝ≥0∞) / (2 * (2 ^ 256 : ℝ≥0∞))) +
      ((Q + 1 : ℝ≥0∞) * ((2 : ℝ≥0∞) / (ctx.nMod : ℝ≥0∞)) + ((4 * N_max : Nat) : ℝ≥0∞) / (2 * (2 ^ 256 : ℝ≥0∞))) +
      (ctx.shape.numRoundsY : ℝ≥0∞) * ((Q + 1 : ℝ≥0∞) * ((2 : ℝ≥0∞) / (ctx.nMod : ℝ≥0∞)) + ((4 * N_max : Nat) : ℝ≥0∞) / (2 * (2 ^ 256 : ℝ≥0∞))) +
      ((Q + 1 : ℝ≥0∞) * ((1 : ℝ≥0∞) / (ctx.nMod : ℝ≥0∞)) + ((4 * N_max : Nat) : ℝ≥0∞) / (2 * (2 ^ 256 : ℝ≥0∞))) +
      (ctx.shape.numRoundsK : ℝ≥0∞) * ((Q + 1 : ℝ≥0∞) * ((2 : ℝ≥0∞) / (ctx.nMod : ℝ≥0∞)) + ((4 * N_max : Nat) : ℝ≥0∞) / (2 * (2 ^ 256 : ℝ≥0∞))) +
      ((Q + 1 : ℝ≥0∞) * ((1 : ℝ≥0∞) / (ctx.nMod : ℝ≥0∞)) + ((4 * N_max : Nat) : ℝ≥0∞) / (2 * (2 ^ 256 : ℝ≥0∞))) := by
    have hr := two_div_256_eq N_max
    have h1' := h1; rw [add_assoc, hr] at h1'
    have h2' : (∑ idx : Fin ctx.shape.numRoundsX,
        Pr{let ω ← sampleTape NovaROAns N_max}[¬ BadPreimagePrefix oa Q ω ∧ ¬ BadDigestPrefix Q ω ∧
          ∃ v, runView ctx.pp ctx.detProver ω = some v ∧ (ctx.getSp v.2.1).rXSlots.getD idx.val 0 < N_max ∧
            Stages123EvRX ctx ex yStar idx v]) ≤
        (ctx.shape.numRoundsX : ℝ≥0∞) * ((Q + 1 : ℝ≥0∞) * ((3 : ℝ≥0∞) / (ctx.nMod : ℝ≥0∞)) + ((4 * N_max : Nat) : ℝ≥0∞) / (2 * (2 ^ 256 : ℝ≥0∞))) := by
      calc (∑ idx : Fin ctx.shape.numRoundsX, _)
          ≤ ∑ _idx : Fin ctx.shape.numRoundsX, ((Q + 1 : ℝ≥0∞) * ((3 : ℝ≥0∞) / (ctx.nMod : ℝ≥0∞)) + ((4 * N_max : Nat) : ℝ≥0∞) / (2 * (2 ^ 256 : ℝ≥0∞))) :=
            Finset.sum_le_sum fun idx _ => by have hi := h2 idx; rwa [add_assoc, hr] at hi
        _ = _ := by simp [Finset.sum_const, nsmul_eq_mul]; ring
    have h3' := h3; rw [add_assoc, hr] at h3'
    have h4' : (∑ idx : Fin ctx.shape.numRoundsY,
        Pr{let ω ← sampleTape NovaROAns N_max}[¬ BadPreimagePrefix oa Q ω ∧ ¬ BadDigestPrefix Q ω ∧
          ∃ v, runView ctx.pp ctx.detProver ω = some v ∧ (ctx.getSp v.2.1).rYSlots.getD idx.val 0 < N_max ∧
            Stages123EvRY ctx ex yStar idx v]) ≤
        (ctx.shape.numRoundsY : ℝ≥0∞) * ((Q + 1 : ℝ≥0∞) * ((2 : ℝ≥0∞) / (ctx.nMod : ℝ≥0∞)) + ((4 * N_max : Nat) : ℝ≥0∞) / (2 * (2 ^ 256 : ℝ≥0∞))) := by
      calc (∑ idx : Fin ctx.shape.numRoundsY, _)
          ≤ ∑ _idx : Fin ctx.shape.numRoundsY, ((Q + 1 : ℝ≥0∞) * ((2 : ℝ≥0∞) / (ctx.nMod : ℝ≥0∞)) + ((4 * N_max : Nat) : ℝ≥0∞) / (2 * (2 ^ 256 : ℝ≥0∞))) :=
            Finset.sum_le_sum fun idx _ => by have hi := h4 idx; rwa [add_assoc, hr] at hi
        _ = _ := by simp [Finset.sum_const, nsmul_eq_mul]; ring
    have h5' := h5; rw [add_assoc, hr] at h5'
    have h6' : (∑ idx : Fin ctx.shape.numRoundsK,
        Pr{let ω ← sampleTape NovaROAns N_max}[¬ BadPreimagePrefix oa Q ω ∧ ¬ BadDigestPrefix Q ω ∧
          ∃ v, runView ctx.pp ctx.detProver ω = some v ∧ (ctx.getSp v.2.1).rUSlots.getD idx.val 0 < N_max ∧
            Stages123EvRU ctx ex yStar idx v]) ≤
        (ctx.shape.numRoundsK : ℝ≥0∞) * ((Q + 1 : ℝ≥0∞) * ((2 : ℝ≥0∞) / (ctx.nMod : ℝ≥0∞)) + ((4 * N_max : Nat) : ℝ≥0∞) / (2 * (2 ^ 256 : ℝ≥0∞))) := by
      calc (∑ idx : Fin ctx.shape.numRoundsK, _)
          ≤ ∑ _idx : Fin ctx.shape.numRoundsK, ((Q + 1 : ℝ≥0∞) * ((2 : ℝ≥0∞) / (ctx.nMod : ℝ≥0∞)) + ((4 * N_max : Nat) : ℝ≥0∞) / (2 * (2 ^ 256 : ℝ≥0∞))) :=
            Finset.sum_le_sum fun idx _ => by have hi := h6 idx; rwa [add_assoc, hr] at hi
        _ = _ := by simp [Finset.sum_const, nsmul_eq_mul]; ring
    have h7' := h7; rw [add_assoc, hr] at h7'
    have hAllSum := add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add h1' h2') h3') h4') h5') h6') h7'
    simpa only [G, and_assoc] using hAllSum
  have hAll1 := le_trans hSplit hSumLe
  simp only [G, and_assoc] at hAll1
  refine le_trans hAll1 ?_
  unfold spartanIOPInteractiveError
  set sX := ctx.shape.numRoundsX; set sY := ctx.shape.numRoundsY; set k := ctx.shape.numRoundsK
  have hEq :
      ((Q + 1 : ℝ≥0∞) * ((sX : ℝ≥0∞) / (ctx.nMod : ℝ≥0∞)) + ((4 * N_max : Nat) : ℝ≥0∞) / (2 * (2 ^ 256 : ℝ≥0∞))) +
      (sX : ℝ≥0∞) * ((Q + 1 : ℝ≥0∞) * ((3 : ℝ≥0∞) / (ctx.nMod : ℝ≥0∞)) + ((4 * N_max : Nat) : ℝ≥0∞) / (2 * (2 ^ 256 : ℝ≥0∞))) +
      ((Q + 1 : ℝ≥0∞) * ((2 : ℝ≥0∞) / (ctx.nMod : ℝ≥0∞)) + ((4 * N_max : Nat) : ℝ≥0∞) / (2 * (2 ^ 256 : ℝ≥0∞))) +
      (sY : ℝ≥0∞) * ((Q + 1 : ℝ≥0∞) * ((2 : ℝ≥0∞) / (ctx.nMod : ℝ≥0∞)) + ((4 * N_max : Nat) : ℝ≥0∞) / (2 * (2 ^ 256 : ℝ≥0∞))) +
      ((Q + 1 : ℝ≥0∞) * ((1 : ℝ≥0∞) / (ctx.nMod : ℝ≥0∞)) + ((4 * N_max : Nat) : ℝ≥0∞) / (2 * (2 ^ 256 : ℝ≥0∞))) +
      (k : ℝ≥0∞) * ((Q + 1 : ℝ≥0∞) * ((2 : ℝ≥0∞) / (ctx.nMod : ℝ≥0∞)) + ((4 * N_max : Nat) : ℝ≥0∞) / (2 * (2 ^ 256 : ℝ≥0∞))) +
      ((Q + 1 : ℝ≥0∞) * ((1 : ℝ≥0∞) / (ctx.nMod : ℝ≥0∞)) + ((4 * N_max : Nat) : ℝ≥0∞) / (2 * (2 ^ 256 : ℝ≥0∞))) =
      (Q + 1 : ℝ≥0∞) * (((4 * sX + 2 * sY + 2 * k + 4 : Nat) : ℝ≥0∞) / (ctx.nMod : ℝ≥0∞)) +
      (((sX + sY + k + 4) * 4 * N_max : Nat) : ℝ≥0∞) / (2 * (2 ^ 256 : ℝ≥0∞)) := by
    have hDiv : ∀ a b : ℝ≥0∞, a * (b / (ctx.nMod : ℝ≥0∞)) = (a * b) / (ctx.nMod : ℝ≥0∞) :=
      fun a b => (mul_div_assoc a b _).symm
    have hDiv2 : ∀ a b : ℝ≥0∞, a * (b / (2 * (2 ^ 256 : ℝ≥0∞))) = (a * b) / (2 * (2 ^ 256 : ℝ≥0∞)) :=
      fun a b => (mul_div_assoc a b _).symm
    calc _ = (Q + 1 : ℝ≥0∞) *
            ((sX : ℝ≥0∞) / (ctx.nMod : ℝ≥0∞) + (sX : ℝ≥0∞) * ((3 : ℝ≥0∞) / (ctx.nMod : ℝ≥0∞)) +
             (2 : ℝ≥0∞) / (ctx.nMod : ℝ≥0∞) + (sY : ℝ≥0∞) * ((2 : ℝ≥0∞) / (ctx.nMod : ℝ≥0∞)) +
             (1 : ℝ≥0∞) / (ctx.nMod : ℝ≥0∞) + (k : ℝ≥0∞) * ((2 : ℝ≥0∞) / (ctx.nMod : ℝ≥0∞)) +
             (1 : ℝ≥0∞) / (ctx.nMod : ℝ≥0∞)) +
            (((sX : ℝ≥0∞) + (sY : ℝ≥0∞) + (k : ℝ≥0∞) + 4) * (((4 * N_max : Nat) : ℝ≥0∞) / (2 * (2 ^ 256 : ℝ≥0∞)))) := by
            ring
      _ = (Q + 1 : ℝ≥0∞) * (((4 * sX + 2 * sY + 2 * k + 4 : Nat) : ℝ≥0∞) / (ctx.nMod : ℝ≥0∞)) +
            (((sX + sY + k + 4) * 4 * N_max : Nat) : ℝ≥0∞) / (2 * (2 ^ 256 : ℝ≥0∞)) := by
            congr 1
            · congr 1
              simp only [hDiv, ← ENNReal.add_div]
              congr 1; push_cast; ring
            · rw [hDiv2]; congr 1; push_cast; ring
  rw [hEq]
  gcongr
  omega

/-- Boolean bad predicate for `spartanStage4DoubleCheck`: returns `true` iff `ext2 = .inl W2`
agrees with `W1` on all coordinates and blindings (causing `spartanStage4DoubleCheck` to return `none`). -/
private def spartanDoubleCheckBad {F : Type} [FieldModel F] (shape : R1CSShape F)
    (W1 : RelaxedR1CSWitness F)
    (ext2 : RelaxedR1CSWitness F ⊕ (Option (Fin shape.ipaKeySize) ⊕ Unit → F)) : Bool :=
  match ext2 with
  | .inr _ => false
  | .inl W2 =>
      let n := shape.ipaKeySize
      !((List.finRange n).any (fun i => W1.W.getD i.val 0 != W2.W.getD i.val 0) || W1.rW != W2.rW) &&
      !((List.finRange n).any (fun i => W1.E.getD i.val 0 != W2.E.getD i.val 0) || W1.rE != W2.rE)

private lemma spartanDoubleCheckBad_eq_vecs {F : Type} [FieldModel F] (shape : R1CSShape F)
    {W1 W2 : RelaxedR1CSWitness F}
    (hBad : spartanDoubleCheckBad shape W1 (.inl W2) = true)
    (hW1 : W1.W.size = 2 ^ shape.numRoundsK) (hE1 : W1.E.size = 2 ^ shape.numRoundsK)
    (hW2 : W2.W.size = 2 ^ shape.numRoundsK) (hE2 : W2.E.size = 2 ^ shape.numRoundsK) :
    W2.W = W1.W ∧ W2.E = W1.E := by
  simp only [spartanDoubleCheckBad, Bool.and_eq_true, Bool.not_eq_true', Bool.or_eq_false_iff,
    List.any_eq_false, bne_iff_ne, not_not] at hBad
  have hSz : shape.ipaKeySize = 2 ^ shape.numRoundsK := shape.ipaKeySize_eq_pow2.1
  refine ⟨Array.ext (hW2.trans hW1.symm) fun i hi2 hi1 => ?_,
          Array.ext (hE2.trans hE1.symm) fun i hi2 hi1 => ?_⟩
  · have hEq : W1.W.getD i 0 = W2.W.getD i 0 := by
      have h1 := hBad.1.1 ⟨i, by omega⟩ (List.mem_finRange _)
      simpa using h1
    simpa [Array.getD, hi1, hi2] using hEq.symm
  · have hEq : W1.E.getD i 0 = W2.E.getD i 0 := by
      have h1 := hBad.2.1 ⟨i, by omega⟩ (List.mem_finRange _)
      simpa using h1
    simpa [Array.getD, hi1, hi2] using hEq.symm

private lemma validTauWitness_of_stage4 {arity : Nat} {UserH : Type}
    (ctx : SpartanBranchCtx arity UserH) {N_max : Nat}
    (hQG : OracleComp.IsQueryBoundP (detCompressedSNARKROMGame ctx.pp ctx.detProver) (fun _ => True) N_max)
    {ω : List NovaROAns} (hω : ω.length = N_max)
    {v0 : BoundaryRunView arity} (hRV0 : runView ctx.pp ctx.detProver ω = some v0)
    {ns0 : Nat} {z00 : Vector VestaFp arity} {p0 : CompressedSNARK arity}
    {stP0 stV0 : DetROState NovaROSpec.Domain NovaROAns NovaROSpec}
    {logV0 : Array NovaROSpec.Domain} {ds0 : DecodedBoundarySamples}
    (htr0 : PureBoundaryTrace ctx.pp ctx.detProver ω ns0 z00 p0 stP0 stV0 logV0 v0.2.1 ds0)
    (hProj0 : v0.1 = (ns0, z00, eraseCompressedSNARK p0))
    (hAns0 : v0.2.2.2 = stV0.2.2.toList)
    {out1 : Stage4Out ctx.F (2 ^ ctx.shape.numRoundsK)}
    (hPost : Stage4AlphaPost ctx v0 p0 out1)
    {w1 : RelaxedR1CSWitness ctx.F}
    (hExt : letI := ctx.instFM; spartanStage4OutToSum ctx.shape out1 = some (.inl w1))
    (hUnsat : letI := ctx.instFM
      isSatRelaxedConstraints ctx.shape
        (w1.W.extract 0 ctx.shape.numAux) (w1.E.extract 0 ctx.shape.numCons)
        (ctx.getUX v0.1 v0.2.1).1 (ctx.getUX v0.1 v0.2.1).2 = false) :
    ValidTauWitness ctx (ctx.getSp v0.2.1).tauSlot (v0.2.2.2.take ((ctx.getSp v0.2.1).tauSlot + 1)) w1 := by
  let _ := ctx.instFM; let _ := ctx.instTF; let _ := ctx.instACG; let _ := ctx.instLCC
  have hS1 := spartanStage4OutToSum_sound ctx hPost hExt
  have hSp0 := ctx.sp_spec htr0
  have hTauLt : (ctx.getSp v0.2.1).tauSlot < v0.2.2.2.length := by
    rw [hAns0, Array.length_toList]; exact hSp0.tauSlot_lt
  have hTakeEq := (runView_ans_take_eq ctx.pp ctx.detProver hQG hω hRV0).2
    ((ctx.getSp v0.2.1).tauSlot + 1) (Nat.succ_le_of_lt hTauLt)
  have hPrefLen : (v0.2.2.2.take ((ctx.getSp v0.2.1).tauSlot + 1)).length = (ctx.getSp v0.2.1).tauSlot + 1 := by
    rw [List.length_take]; omega
  refine ⟨hS1.1.trans ctx.shape.ipaKeySize_eq_pow2.1, hS1.2.1.trans ctx.shape.ipaKeySize_eq_pow2.1, ?_⟩
  intro tail v hRV hTEq
  obtain ⟨ns, z0, p, stP, stV, logV, ds, htr, _, hCl, hProj, _, _⟩ := runView_unpack_trace ctx.pp ctx.detProver hRV
  have hSp := ctx.sp_spec htr
  have hAg : ∀ i < (ctx.getSp v0.2.1).tauSlot + 1,
      (v0.2.2.2.take ((ctx.getSp v0.2.1).tauSlot + 1) ++ tail)[i]?.getD default = ω[i]?.getD default := by
    intro i hi
    rw [List.getElem?_append_left (by omega), hTakeEq, List.getElem?_take_of_lt hi]
  have hCh := (pureSpartan_chain_stages123 ctx.hCurve ctx.hPtInj ctx.hArrInj ctx.hScInj
    htr0 htr (ctx.rnSlot_lt_tau htr0).2 (ctx.rnSlot_lt_tau htr).2 (ctx.rnSlot_lt_tau htr0).1 (ctx.rnSlot_lt_tau htr).1
    hSp0 hSp (ctx.sp_pw htr0.clean) (ctx.sp_pw hCl) hAg).2 hTEq.symm (by omega)
  have hUX0 := ctx_ops_ux_eq ctx hProj0
  have hUX := ctx_ops_ux_eq ctx hProj
  have huEq : (ctx.getUX v.1 v.2.1).1 = (ctx.getUX v0.1 v0.2.1).1 := by
    rw [← hUX.1, ← hUX0.1, hCh.2.2.1]
  have hxEq : (ctx.getUX v.1 v.2.1).2 = (ctx.getUX v0.1 v0.2.1).2 := by
    rw [← hUX.2, ← hUX0.2, hCh.2.2.2.1]
  rw [huEq, hxEq]
  intro hSat
  have hTrue := (isSatRelaxedConstraints_eq_true_iff ..).mpr hSat
  rw [hUnsat] at hTrue; cases hTrue

/-- Generic unguarded `spartanStage4ExtractRun` failure bound: reduces `spartanStage4ExtractRun`
failure to `stage4SolveAlpha` failure plus `(Q + 1)/B`, `(Q + 1) * spartanIOPInteractiveError`,
and the per-branch Stages 1–3 preimage/digest birthday terms. -/
private lemma spartanStage4ExtractRun_fail_le {arity : Nat} {UserH : Type}
    (ctx : SpartanBranchCtx arity UserH) (ex : StagesBranchExtra ctx)
    {Q N_max : Nat} (hQN : Q ≤ N_max)
    (hQ : OracleComp.IsQueryBoundP ctx.detProver (fun _ => True) Q)
    (hQG : OracleComp.IsQueryBoundP (detCompressedSNARKROMGame ctx.pp ctx.detProver) (fun _ => True) N_max)
    (hKLe : ctx.shape.numRoundsK ≤ 62) (B : Nat) (hB : 0 < B) :
    letI := ctx.instFM
    let : MeasurableSpace (List NovaROAns) := ⊤
    (∫⁻ ω : List NovaROAns,
      (match runView ctx.pp ctx.detProver ω with
       | none => 0
       | some v0 =>
           Pr{let x ← (evalPureRew ctx.pp ctx.detProver N_max
             (spartanStage4ExtractRun ctx.pp.shapePrimary ctx.pp.shapeSecondary ctx.shape
               ctx.getSp ctx.getZ12 ctx.getUX ctx.getWUEU B v0))}[x.1 = none])
      ∂𝒟[sampleTape NovaROAns N_max]) ≤
    (∫⁻ ω : List NovaROAns,
      (match runView ctx.pp ctx.detProver ω with
       | none => 0
       | some v0 =>
           Pr{let x ← (evalPureRew ctx.pp ctx.detProver N_max
             (stage4SolveAlpha ctx.pp.shapePrimary ctx.pp.shapeSecondary ctx.shape.numRoundsK
               ctx.getSp ctx.getZ12 ctx.getWUEU B v0))}[x.1 = none])
      ∂𝒟[sampleTape NovaROAns N_max]) +
    (Q + 1 : ℝ≥0∞) / (B : ℝ≥0∞) +
    (Q + 1 : ℝ≥0∞) * spartanIOPInteractiveError ctx.nMod ctx.shape +
    ((Q * (Q + 1) : Nat) : ℝ≥0∞) / (2 * (2 ^ 256 : ℝ≥0∞)) +
    ((Q * (Q - 1) : Nat) : ℝ≥0∞) / (2 * (2 ^ 256 : ℝ≥0∞)) +
    (((ctx.shape.numRoundsX + ctx.shape.numRoundsY + ctx.shape.numRoundsK + 4) * 4 * N_max : Nat) : ℝ≥0∞) /
      (2 * (2 ^ 256 : ℝ≥0∞)) := by
  let _ := ctx.instFM; let _ := ctx.instTF; let _ := ctx.instACG; let _ := ctx.instLCC
  dsimp only
  let : MeasurableSpace (List NovaROAns) := ⊤
  let : MeasurableSpace (Option (RelaxedR1CSWitness ctx.F)) := ⊤
  let : MeasurableSpace (Option (Stage4Out ctx.F (2 ^ ctx.shape.numRoundsK)) × Nat) := ⊤
  let : MeasurableSpace (Option (RelaxedR1CSWitness ctx.F ⊕ (Option (Fin ctx.shape.ipaKeySize) ⊕ Unit → ctx.F)) × Nat) := ⊤
  let k := ctx.shape.numRoundsK
  let slotOf : BoundaryRunView arity → Nat := fun v => (ctx.getSp v.2.1).tauSlot
  let okTau : Nat → BoundaryRunView arity → Bool := fun b v => (ctx.getSp v.2.1).tauSlot == b
  let solveA : BoundaryRunView arity → BoundaryRewindM arity (Option (Stage4Out ctx.F (2 ^ k))) :=
    stage4SolveAlpha ctx.pp.shapePrimary ctx.pp.shapeSecondary k ctx.getSp ctx.getZ12 ctx.getWUEU B
  let cont : BoundaryRunView arity → BoundaryRewindM arity
      (Option (RelaxedR1CSWitness ctx.F ⊕ (Option (Fin ctx.shape.ipaKeySize) ⊕ Unit → ctx.F))) :=
    fun v' => do
      match ← solveA v' with
      | none => pure none
      | some out2 => pure (spartanStage4OutToSum ctx.shape out2)
  let outerDist : BoundaryRunView arity → ProbComp (Option (RelaxedR1CSWitness ctx.F)) := fun v => do
    let x ← evalPureRew ctx.pp ctx.detProver N_max (cont v)
    match x.1 with
    | some (.inl w1) =>
        if isSatRelaxedConstraints ctx.shape (w1.W.extract 0 ctx.shape.numAux)
            (w1.E.extract 0 ctx.shape.numCons) (ctx.getUX v.1 v.2.1).1 (ctx.getUX v.1 v.2.1).2 then
          pure none
        else pure (some w1)
    | _ => pure none
  have hOkEq : ∀ b v, okTau b v = true → slotOf v = b := fun b v h => beq_iff_eq.mp h
  -- Pointwise 3-term split on `ω ∈ support (sampleTape NovaROAns N_max)`:
  have hPt : ∀ ω ∈ support (sampleTape NovaROAns N_max),
      (match runView ctx.pp ctx.detProver ω with
       | none => (0 : ℝ≥0∞)
       | some v0 =>
           Pr{let x ← (evalPureRew ctx.pp ctx.detProver N_max
             (spartanStage4ExtractRun ctx.pp.shapePrimary ctx.pp.shapeSecondary ctx.shape
               ctx.getSp ctx.getZ12 ctx.getUX ctx.getWUEU B v0))}[x.1 = none]) ≤
      (match runView ctx.pp ctx.detProver ω with
       | none => (0 : ℝ≥0∞)
       | some v0 => Pr{let x ← evalPureRew ctx.pp ctx.detProver N_max (solveA v0)}[x.1 = none]) +
      (match runView ctx.pp ctx.detProver ω with
       | none => (0 : ℝ≥0∞)
       | some v0 =>
           if okTau (slotOf v0) v0 = true ∧ slotOf v0 < v0.2.2.2.length then
             Pr{let x ← evalPureRew ctx.pp ctx.detProver N_max (cont v0)}[x.1.isSome] *
               Pr{let x ← (evalPureRew ctx.pp ctx.detProver N_max
                 (VCVio.Algorithms.FirstSuccess.run
                   (stage4RerunAt ctx.pp.shapePrimary ctx.pp.shapeSecondary
                     (v0.2.2.2.take (slotOf v0 + 1)) (okTau (slotOf v0)) cont) B))}[¬ x.1.isSome]
           else 0) +
      (match runView ctx.pp ctx.detProver ω with
       | none => (0 : ℝ≥0∞)
       | some v0 =>
           if okTau (slotOf v0) v0 = true ∧ slotOf v0 < v0.2.2.2.length then
             ∫⁻ y : Option (RelaxedR1CSWitness ctx.F),
               (match y with
                | none => (0 : ℝ≥0∞)
                | some yv =>
                    letI : Decidable (ValidTauWitness ctx (slotOf v0) (v0.2.2.2.take (slotOf v0 + 1)) yv) :=
                      Classical.propDecidable _
                    if ValidTauWitness ctx (slotOf v0) (v0.2.2.2.take (slotOf v0 + 1)) yv then
                      Pr{let x ← (evalPureRew ctx.pp ctx.detProver N_max
                        (VCVio.Algorithms.FirstSuccess.run
                          (stage4RerunAt ctx.pp.shapePrimary ctx.pp.shapeSecondary
                            (v0.2.2.2.take (slotOf v0 + 1)) (okTau (slotOf v0)) cont) B))}[
                        (match x.1 with | some a => spartanDoubleCheckBad ctx.shape yv a | none => false) = true]
                    else 0)
               ∂𝒟[outerDist v0]
           else 0) := by
    intro ω hω
    have hωLen : ω.length = N_max := sampleTape_length _ _ hω
    cases hRV : runView ctx.pp ctx.detProver ω with
    | none => simp
    | some v0 =>
      dsimp only
      obtain ⟨ns0, z00, p0, stP0, stV0, logV0, ds0, htr0, _, _, hProj0, hAns0, _⟩ :=
        runView_unpack_trace ctx.pp ctx.detProver hRV
      have hSp0 := ctx.sp_spec htr0
      have hTauLt : slotOf v0 < v0.2.2.2.length := by
        dsimp only [slotOf]; rw [hAns0, Array.length_toList]; exact hSp0.tauSlot_lt
      have hCond : okTau (slotOf v0) v0 = true ∧ slotOf v0 < v0.2.2.2.length :=
        ⟨beq_self_eq_true _, hTauLt⟩
      rw [ite_eq_left hCond, ite_eq_left hCond]
      let attempt2 := stage4RerunAt ctx.pp.shapePrimary ctx.pp.shapeSecondary
        (v0.2.2.2.take (slotOf v0 + 1)) (okTau (slotOf v0)) cont
      let cExh : ℝ≥0∞ :=
        Pr{let x ← evalPureRew ctx.pp ctx.detProver N_max (VCVio.Algorithms.FirstSuccess.run attempt2 B)}[¬ x.1.isSome]
      let gBad : Option (RelaxedR1CSWitness ctx.F) → ℝ≥0∞ := fun y =>
        match y with
        | none => 0
        | some yv =>
            letI : Decidable (ValidTauWitness ctx (slotOf v0) (v0.2.2.2.take (slotOf v0 + 1)) yv) :=
              Classical.propDecidable _
            if ValidTauWitness ctx (slotOf v0) (v0.2.2.2.take (slotOf v0 + 1)) yv then
              Pr{let x ← evalPureRew ctx.pp ctx.detProver N_max (VCVio.Algorithms.FirstSuccess.run attempt2 B)}[
                (match x.1 with | some a => spartanDoubleCheckBad ctx.shape yv a | none => false) = true]
            else 0
      -- Unfold `spartanStage4ExtractRun` on LHS as a bind over `solveA v0`:
      have hLhsEq :
          Pr{let x ← (evalPureRew ctx.pp ctx.detProver N_max
            (spartanStage4ExtractRun ctx.pp.shapePrimary ctx.pp.shapeSecondary ctx.shape
              ctx.getSp ctx.getZ12 ctx.getUX ctx.getWUEU B v0))}[x.1 = none] =
          ∫⁻ p : Option (Stage4Out ctx.F (2 ^ k)) × Nat,
            Pr{let q ← (evalPureRew ctx.pp ctx.detProver N_max
              (match p.1 with
               | none => pure none
               | some out1 =>
                   match spartanStage4OutToSum ctx.shape out1 with
                   | none => pure none
                   | some ext1 =>
                       spartanStage4DoubleCheck ctx.shape (ctx.getUX v0.1 v0.2.1).1 (ctx.getUX v0.1 v0.2.1).2 B ext1 attempt2))}[q.1 = none]
            ∂𝒟[evalPureRew ctx.pp ctx.detProver N_max (solveA v0)] := by
        have hUnf : spartanStage4ExtractRun ctx.pp.shapePrimary ctx.pp.shapeSecondary ctx.shape
              ctx.getSp ctx.getZ12 ctx.getUX ctx.getWUEU B v0 =
            (solveA v0) >>= fun o1 =>
              match o1 with
              | none => pure none
              | some out1 =>
                  match spartanStage4OutToSum ctx.shape out1 with
                  | none => pure none
                  | some ext1 =>
                      spartanStage4DoubleCheck ctx.shape (ctx.getUX v0.1 v0.2.1).1 (ctx.getUX v0.1 v0.2.1).2 B ext1 attempt2 := by
          unfold spartanStage4ExtractRun
          dsimp only [slotOf, k, solveA, attempt2, okTau, cont] at hTauLt ⊢
          rw [ite_eq_right (by simp [hTauLt])]
          congr 1; funext o1
          cases o1 with
          | none => rfl
          | some out1 =>
              dsimp only
              cases spartanStage4OutToSum ctx.shape out1 with
              | none => rfl
              | some ext1 =>
                  dsimp only
                  congr 1; congr 1; funext v'; congr 1; funext o2; cases o2 <;> rfl
        rw [hUnf]
        exact prEvent_evalPureRew_bind ctx.pp ctx.detProver N_max (solveA v0) _ (fun r => r = none)
      -- Express each of the 3 RHS terms as a `lintegral` over `evalPureRew ... (solveA v0)`:
      have hT1Eq :
          Pr{let x ← evalPureRew ctx.pp ctx.detProver N_max (solveA v0)}[x.1 = none] =
          ∫⁻ p : Option (Stage4Out ctx.F (2 ^ k)) × Nat, (if p.1 = none then (1 : ℝ≥0∞) else 0)
            ∂𝒟[evalPureRew ctx.pp ctx.detProver N_max (solveA v0)] := by
        rw [prEvent_eq_evalDist_of_discrete, ← MeasureTheory.lintegral_indicator_one MeasurableSet.of_discrete]
        refine MeasureTheory.lintegral_congr_ae (Filter.Eventually.of_forall fun p => ?_)
        by_cases hp : p.1 = none <;> simp [Set.indicator, hp]
      have hT2Eq :
          Pr{let x ← evalPureRew ctx.pp ctx.detProver N_max (cont v0)}[x.1.isSome] * cExh =
          ∫⁻ p : Option (Stage4Out ctx.F (2 ^ k)) × Nat,
            (match p.1 with
             | none => 0
             | some out1 => if (spartanStage4OutToSum ctx.shape out1).isSome then cExh else 0)
            ∂𝒟[evalPureRew ctx.pp ctx.detProver N_max (solveA v0)] := by
        have hContIsSome : Pr{let x ← evalPureRew ctx.pp ctx.detProver N_max (cont v0)}[x.1.isSome] =
            ∫⁻ p : Option (Stage4Out ctx.F (2 ^ k)) × Nat,
              (match p.1 with
               | none => (0 : ℝ≥0∞)
               | some out1 => if (spartanStage4OutToSum ctx.shape out1).isSome then 1 else 0)
              ∂𝒟[evalPureRew ctx.pp ctx.detProver N_max (solveA v0)] := by
          have hContEq : cont v0 = (solveA v0) >>= fun o1 =>
              match o1 with | none => pure none | some out1 => pure (spartanStage4OutToSum ctx.shape out1) := rfl
          rw [hContEq, prEvent_evalPureRew_bind ctx.pp ctx.detProver N_max (solveA v0) _
            (fun r : Option (RelaxedR1CSWitness ctx.F ⊕ (Option (Fin ctx.shape.ipaKeySize) ⊕ Unit → ctx.F)) => r.isSome = true)]
          refine MeasureTheory.lintegral_congr_ae (Filter.Eventually.of_forall fun p => ?_)
          rcases p with ⟨p1, pn⟩
          cases p1 with
          | none => simp [evalPureRew_pure]
          | some out1 =>
              dsimp only
              rw [evalPureRew_pure]
              by_cases hS : (spartanStage4OutToSum ctx.shape out1).isSome = true <;> simp [hS]
        rw [hContIsSome, ← MeasureTheory.lintegral_mul_const _ Measurable.of_discrete]
        refine MeasureTheory.lintegral_congr_ae (Filter.Eventually.of_forall fun p => ?_)
        rcases p with ⟨p1, pn⟩
        cases p1 with
        | none => simp
        | some out1 => dsimp only; split_ifs <;> simp
      have hT3Eq :
          (∫⁻ y : Option (RelaxedR1CSWitness ctx.F), gBad y ∂𝒟[outerDist v0]) =
          ∫⁻ p : Option (Stage4Out ctx.F (2 ^ k)) × Nat,
            (match p.1 with
             | none => 0
             | some out1 =>
                 match spartanStage4OutToSum ctx.shape out1 with
                 | some (.inl w1) =>
                     if isSatRelaxedConstraints ctx.shape (w1.W.extract 0 ctx.shape.numAux)
                         (w1.E.extract 0 ctx.shape.numCons) (ctx.getUX v0.1 v0.2.1).1 (ctx.getUX v0.1 v0.2.1).2 then
                       0
                     else gBad (some w1)
                 | _ => 0)
            ∂𝒟[evalPureRew ctx.pp ctx.detProver N_max (solveA v0)] := by
        dsimp only [outerDist, cont]
        rw [lintegral_evalDist_bind_of_discrete _ _ Measurable.of_discrete, evalPureRew_bind,
          lintegral_evalDist_bind_of_discrete _ _ Measurable.of_discrete]
        refine MeasureTheory.lintegral_congr_ae (Filter.Eventually.of_forall fun p => ?_)
        rcases p with ⟨p1, pn⟩
        cases p1 with
        | none =>
            dsimp only
            rw [evalPureRew_pure, map_pure, evalDist_pure, MeasureTheory.lintegral_dirac' _ Measurable.of_discrete]
            simp [evalDist_pure, gBad]
        | some out1 =>
            dsimp only
            rw [evalPureRew_pure, map_pure, evalDist_pure, MeasureTheory.lintegral_dirac' _ Measurable.of_discrete]
            cases spartanStage4OutToSum ctx.shape out1 with
            | none => simp [evalDist_pure, gBad]
            | some ext1 =>
                cases ext1 with
                | inr _ => simp [evalDist_pure, gBad]
                | inl w1 =>
                    dsimp only
                    split_ifs <;> simp [evalDist_pure, gBad]
      rw [hLhsEq, hT1Eq, hT2Eq, hT3Eq]
      rw [← MeasureTheory.lintegral_add_left Measurable.of_discrete,
          ← MeasureTheory.lintegral_add_left Measurable.of_discrete]
      have hSafeA := stage4SolveAlpha_compSafe ctx N_max B htr0 hAns0 hProj0
      refine MeasureTheory.lintegral_mono_ae
        (evalDist.ae_of_forall_mem_support _ _ MeasurableSet.of_discrete fun p hp => ?_)
      rcases p with ⟨p1, pn⟩
      cases p1 with
      | none =>
          simp [evalPureRew_pure]
      | some out1 =>
          have hPost : Stage4AlphaPost ctx v0 p0 out1 := hSafeA 0 (some out1) pn hp out1 rfl
          cases hExt1 : spartanStage4OutToSum ctx.shape out1 with
          | none =>
              exfalso
              cases out1 with
              | dlr _ => simp [spartanStage4OutToSum] at hExt1
              | splitWE _ _ _ _ => simp [spartanStage4OutToSum] at hExt1
              | single _ _ => exact hPost
          | some ext1 =>
              dsimp only; rw [hExt1]; dsimp only
              simp only [Option.isSome_some, ↓reduceIte]
              cases ext1 with
              | inr d =>
                  dsimp only [spartanStage4DoubleCheck]
                  rw [evalPureRew_pure]
                  simp
              | inl w1 =>
                  dsimp only [spartanStage4DoubleCheck]
                  by_cases hSat : isSatRelaxedConstraints ctx.shape
                      (w1.W.extract 0 ctx.shape.numAux) (w1.E.extract 0 ctx.shape.numCons)
                      (ctx.getUX v0.1 v0.2.1).1 (ctx.getUX v0.1 v0.2.1).2 = true
                  · rw [ite_eq_left hSat, ite_eq_left hSat, evalPureRew_pure]; simp
                  · rw [ite_eq_right hSat, ite_eq_right hSat]
                    have hUnsat : isSatRelaxedConstraints ctx.shape
                        (w1.W.extract 0 ctx.shape.numAux) (w1.E.extract 0 ctx.shape.numCons)
                        (ctx.getUX v0.1 v0.2.1).1 (ctx.getUX v0.1 v0.2.1).2 = false :=
                      Bool.eq_false_iff.mpr hSat
                    have hValW : ValidTauWitness ctx (slotOf v0) (v0.2.2.2.take (slotOf v0 + 1)) w1 :=
                      validTauWitness_of_stage4 ctx hQG hωLen hRV htr0 hProj0 hAns0 hPost hExt1 hUnsat
                    have hgVal : gBad (some w1) =
                        Pr{let x ← evalPureRew ctx.pp ctx.detProver N_max (VCVio.Algorithms.FirstSuccess.run attempt2 B)}[
                          (match x.1 with | some a => spartanDoubleCheckBad ctx.shape w1 a | none => false) = true] := by
                      dsimp only [gBad]; rw [ite_eq_left hValW]
                    rw [hgVal]; simp only [reduceCtorEq, ↓reduceIte, zero_add]
                    rw [prEvent_evalPureRew_bind ctx.pp ctx.detProver N_max (VCVio.Algorithms.FirstSuccess.run attempt2 B) _ (fun r => r = none)]
                    calc _ ≤ ∫⁻ z : Option (RelaxedR1CSWitness ctx.F ⊕ (Option (Fin ctx.shape.ipaKeySize) ⊕ Unit → ctx.F)) × Nat,
                            ((if ¬ z.1.isSome then (1 : ℝ≥0∞) else 0) +
                             (if (match z.1 with | some a => spartanDoubleCheckBad ctx.shape w1 a | none => false) = true then 1 else 0))
                            ∂𝒟[evalPureRew ctx.pp ctx.detProver N_max (VCVio.Algorithms.FirstSuccess.run attempt2 B)] := by
                          refine MeasureTheory.lintegral_mono fun z => ?_
                          rcases z with ⟨z1, zn⟩
                          cases z1 with
                          | none => simp [evalPureRew_pure]
                          | some a =>
                              cases a with
                              | inr _ => simp [evalPureRew_pure]
                              | inl W2 =>
                                  dsimp only
                                  by_cases hDW : (((List.finRange ctx.shape.ipaKeySize).any (fun i => w1.W.getD i.val 0 != W2.W.getD i.val 0) || w1.rW != W2.rW) = true)
                                  · rw [ite_eq_left hDW, evalPureRew_pure]; simp
                                  · rw [ite_eq_right hDW]
                                    by_cases hDE : (((List.finRange ctx.shape.ipaKeySize).any (fun i => w1.E.getD i.val 0 != W2.E.getD i.val 0) || w1.rE != W2.rE) = true)
                                    · rw [ite_eq_left hDE, evalPureRew_pure]; simp
                                    · rw [ite_eq_right hDE, evalPureRew_pure]
                                      have hB : spartanDoubleCheckBad ctx.shape w1 (.inl W2) = true := by
                                        dsimp only [spartanDoubleCheckBad]
                                        rw [Bool.eq_false_iff.mpr hDW, Bool.eq_false_iff.mpr hDE]; rfl
                                      simp [hB]
                      _ ≤ _ := by
                          rw [MeasureTheory.lintegral_add_left Measurable.of_discrete]
                          refine add_le_add ?_ ?_
                          · dsimp only [cExh]
                            rw [prEvent_eq_evalDist_of_discrete, ← MeasureTheory.lintegral_indicator_one MeasurableSet.of_discrete]
                            refine le_of_eq (MeasureTheory.lintegral_congr_ae (Filter.Eventually.of_forall fun z => ?_))
                            cases z.1 <;> simp [Set.indicator]
                          · rw [prEvent_eq_evalDist_of_discrete, ← MeasureTheory.lintegral_indicator_one MeasurableSet.of_discrete]
                            refine le_of_eq (MeasureTheory.lintegral_congr_ae (Filter.Eventually.of_forall fun z => ?_))
                            by_cases h : (match z.1 with | some a => spartanDoubleCheckBad ctx.shape w1 a | none => false) = true <;>
                              simp [Set.indicator, h]
  -- Integrate `hPt` over `ω ← sampleTape NovaROAns N_max`:
  have hInt :
      (∫⁻ ω : List NovaROAns,
        (match runView ctx.pp ctx.detProver ω with
         | none => 0
         | some v0 =>
             Pr{let x ← (evalPureRew ctx.pp ctx.detProver N_max
               (spartanStage4ExtractRun ctx.pp.shapePrimary ctx.pp.shapeSecondary ctx.shape
                 ctx.getSp ctx.getZ12 ctx.getUX ctx.getWUEU B v0))}[x.1 = none])
        ∂𝒟[sampleTape NovaROAns N_max]) ≤
      (∫⁻ ω : List NovaROAns,
        (match runView ctx.pp ctx.detProver ω with
         | none => 0
         | some v0 => Pr{let x ← evalPureRew ctx.pp ctx.detProver N_max (solveA v0)}[x.1 = none])
        ∂𝒟[sampleTape NovaROAns N_max]) +
      (∫⁻ ω : List NovaROAns,
        (match runView ctx.pp ctx.detProver ω with
         | none => 0
         | some v0 =>
             if okTau (slotOf v0) v0 = true ∧ slotOf v0 < v0.2.2.2.length then
               Pr{let x ← evalPureRew ctx.pp ctx.detProver N_max (cont v0)}[x.1.isSome] *
                 Pr{let x ← (evalPureRew ctx.pp ctx.detProver N_max
                   (VCVio.Algorithms.FirstSuccess.run
                     (stage4RerunAt ctx.pp.shapePrimary ctx.pp.shapeSecondary
                       (v0.2.2.2.take (slotOf v0 + 1)) (okTau (slotOf v0)) cont) B))}[¬ x.1.isSome]
             else 0)
        ∂𝒟[sampleTape NovaROAns N_max]) +
      (∫⁻ ω : List NovaROAns,
        (match runView ctx.pp ctx.detProver ω with
         | none => 0
         | some v0 =>
             if okTau (slotOf v0) v0 = true ∧ slotOf v0 < v0.2.2.2.length then
               ∫⁻ y : Option (RelaxedR1CSWitness ctx.F),
                 (match y with
                  | none => 0
                  | some yv =>
                      letI : Decidable (ValidTauWitness ctx (slotOf v0) (v0.2.2.2.take (slotOf v0 + 1)) yv) :=
                        Classical.propDecidable _
                      if ValidTauWitness ctx (slotOf v0) (v0.2.2.2.take (slotOf v0 + 1)) yv then
                        Pr{let x ← (evalPureRew ctx.pp ctx.detProver N_max
                          (VCVio.Algorithms.FirstSuccess.run
                            (stage4RerunAt ctx.pp.shapePrimary ctx.pp.shapeSecondary
                              (v0.2.2.2.take (slotOf v0 + 1)) (okTau (slotOf v0)) cont) B))}[
                          (match x.1 with | some a => spartanDoubleCheckBad ctx.shape yv a | none => false) = true]
                      else 0)
                 ∂𝒟[outerDist v0]
             else 0)
        ∂𝒟[sampleTape NovaROAns N_max]) := by
    refine le_trans (MeasureTheory.lintegral_mono_ae
      (evalDist.ae_of_forall_mem_support _ _ MeasurableSet.of_discrete hPt)) ?_
    rw [MeasureTheory.lintegral_add_left Measurable.of_discrete,
        MeasureTheory.lintegral_add_left Measurable.of_discrete]
  -- Bound Term 2 via `ack_firstSuccess_exhaust_le`:
  have hExhLe := ack_firstSuccess_exhaust_le hQ hQG ex.hUniqS.tau.toUniqueAfterProver
    okTau hOkEq cont B hB
  dsimp only at hExhLe
  -- Bound Term 3 via `ack_firstSuccess_sup_le` + `spartan_stages123_algebraic_disjunct`:
  have hOuterLe : ∀ v0, okTau (slotOf v0) v0 = true →
      Pr{let y ← outerDist v0}[y.isSome] ≤
      Pr{let x ← evalPureRew ctx.pp ctx.detProver N_max (cont v0)}[x.1.isSome] := by
    intro v0 _
    dsimp only [outerDist]
    rw [prEvent_bind_eq_lintegral_of_discrete, prEvent_eq_evalDist_of_discrete,
        ← MeasureTheory.lintegral_indicator_one MeasurableSet.of_discrete]
    refine MeasureTheory.lintegral_mono fun x => ?_
    rcases x with ⟨x1, xn⟩
    cases x1 with
    | none => simp [Set.indicator]
    | some a =>
        cases a with
        | inr _ => simp [Set.indicator]
        | inl w1 =>
            dsimp only
            split_ifs <;> simp [Set.indicator]
  obtain ⟨yStar, hyValid, hSupLe⟩ := ack_firstSuccess_sup_le hQG slotOf okTau hOkEq cont
    outerDist hOuterLe (ValidTauWitness ctx) (spartanDoubleCheckBad ctx.shape) B
  -- Bound the RHS of `ack_firstSuccess_sup_le` by `BadPreimagePrefix ∨ BadDigestPrefix ∨ 7 disjuncts`:
  let oa := detCompressedSNARKROMGame ctx.pp ctx.detProver
  let EvAll : List NovaROAns → Prop := fun ω =>
    ¬ BadPreimagePrefix oa Q ω ∧ ¬ BadDigestPrefix Q ω ∧
    ∃ v, runView ctx.pp ctx.detProver ω = some v ∧
      (Stages123EvTau ctx yStar v ∨
       (∃ idx : Fin ctx.shape.numRoundsX, Stages123EvRX ctx ex yStar idx v) ∨
       Stages123EvRIn ctx ex yStar v ∨
       (∃ idx : Fin ctx.shape.numRoundsY, Stages123EvRY ctx ex yStar idx v) ∨
       Stages123EvBeta ctx ex yStar v ∨
       (∃ idx : Fin ctx.shape.numRoundsK, Stages123EvRU ctx ex yStar idx v) ∨
       Stages123EvAlpha ctx ex yStar v)
  have hTerm3Le :
      (∫⁻ ω : List NovaROAns,
        (match runView ctx.pp ctx.detProver ω with
         | none => 0
         | some v0 =>
             if okTau (slotOf v0) v0 = true ∧ slotOf v0 < N_max then
               match yStar (slotOf v0) (ω.take (slotOf v0 + 1)) with
               | none => 0
               | some yv =>
                   Pr{let x ← evalPureRew ctx.pp ctx.detProver N_max (cont v0)}[
                     (match x.1 with | some a => spartanDoubleCheckBad ctx.shape yv a | none => false) = true]
             else 0)
        ∂𝒟[sampleTape NovaROAns N_max]) ≤
      Pr{let ω ← sampleTape NovaROAns N_max}[EvAll ω] +
      Pr{let ω ← sampleTape NovaROAns N_max}[BadPreimagePrefix oa Q ω] +
      Pr{let ω ← sampleTape NovaROAns N_max}[BadDigestPrefix Q ω] := by
    refine le_trans (lintegral_indicator_le_prEvent (sampleTape NovaROAns N_max) _
      (fun ω => (EvAll ω ∨ BadPreimagePrefix oa Q ω) ∨ BadDigestPrefix Q ω) ?_ ?_) ?_
    · intro ω _
      cases runView ctx.pp ctx.detProver ω with
      | none => exact bot_le
      | some v0 =>
          dsimp only
          split_ifs
          · cases yStar (slotOf v0) (ω.take (slotOf v0 + 1)) with
            | none => exact bot_le
            | some yv => exact prEvent_le_one _
          · exact bot_le
    · intro ω hω hNot
      have hNoEv : ¬ EvAll ω := fun h => hNot (Or.inl (Or.inl h))
      have hNoPre : ¬ BadPreimagePrefix oa Q ω := fun h => hNot (Or.inl (Or.inr h))
      have hNoDig : ¬ BadDigestPrefix Q ω := fun h => hNot (Or.inr h)
      cases hRV : runView ctx.pp ctx.detProver ω with
      | none => rfl
      | some v0 =>
          dsimp only
          split_ifs with hCond
          · cases hY : yStar (slotOf v0) (ω.take (slotOf v0 + 1)) with
            | none => rfl
            | some W_star =>
                by_contra hPos
                have hGt : 0 < Pr{let x ← evalPureRew ctx.pp ctx.detProver N_max (cont v0)}[
                    (match x.1 with | some a => spartanDoubleCheckBad ctx.shape W_star a | none => false) = true] :=
                  pos_iff_ne_zero.mpr hPos
                -- Extract a witness `x ∈ support (evalPureRew ... (cont v0))` hitting `spartanDoubleCheckBad`:
                have hExSup : ∃ x ∈ support (evalPureRew ctx.pp ctx.detProver N_max (cont v0)),
                    (match x.1 with | some a => spartanDoubleCheckBad ctx.shape W_star a | none => false) = true := by
                  by_contra hNone
                  push Not at hNone
                  have hZero : Pr{let x ← evalPureRew ctx.pp ctx.detProver N_max (cont v0)}[
                      (match x.1 with | some a => spartanDoubleCheckBad ctx.shape W_star a | none => false) = true] = 0 := by
                    rw [prEvent_eq_evalDist_of_discrete, ← MeasureTheory.lintegral_indicator_one MeasurableSet.of_discrete]
                    refine (MeasureTheory.lintegral_eq_zero_iff Measurable.of_discrete).mpr ?_
                    refine evalDist.ae_of_forall_mem_support _ _ MeasurableSet.of_discrete fun x hx => ?_
                    simp [Set.indicator, hNone x hx]
                  exact hPos hZero
                rcases hExSup with ⟨x, hxMem, hxBad⟩
                cases hx1 : x.1 with
                | none => rw [hx1] at hxBad; simp at hxBad
                | some ext2 =>
                    cases ext2 with
                    | inr _ => rw [hx1] at hxBad; simp [spartanDoubleCheckBad] at hxBad
                    | inl W2 =>
                        rw [hx1] at hxBad
                        -- Unpack `cont v0` support witness to get `out2` from `solveA v0`:
                        dsimp only [cont] at hxMem
                        rw [evalPureRew_bind, mem_support_bind_iff] at hxMem
                        rcases hxMem with ⟨p, hpMem, hqMem⟩
                        cases hp1 : p.1 with
                        | none =>
                            rw [hp1, evalPureRew_pure, map_pure, support_pure, Set.mem_singleton_iff] at hqMem
                            rw [hqMem] at hx1; cases hx1
                        | some out2 =>
                            rw [hp1, evalPureRew_pure, map_pure, support_pure, Set.mem_singleton_iff] at hqMem
                            have hExt2 : spartanStage4OutToSum ctx.shape out2 = some (.inl W2) := by
                              have := congrArg Prod.fst hqMem
                              dsimp only at this; rw [← this, hx1]
                            obtain ⟨ns0, z00, p0, stP0, stV0, logV0, ds0, htr0, _, _, hProj0, hAns0, _⟩ :=
                              runView_unpack_trace ctx.pp ctx.detProver hRV
                            have hSp0 := ctx.sp_spec htr0
                            have hSafeA := stage4SolveAlpha_compSafe ctx N_max B htr0 hAns0 hProj0
                            have hPost2 : Stage4AlphaPost ctx v0 p0 out2 := hSafeA 0 (some out2) p.2 (hp1 ▸ hpMem) out2 rfl
                            -- Extract `W2.W, W2.E` sizes and the `alpha` linear relation from `Stage4AlphaPost`:
                            have hOut2Split : ∃ rW rE, out2 = .splitWE W2.W rW W2.E rE := by
                              cases out2 with
                              | dlr d =>
                                  exfalso
                                  have hS2 := spartanStage4OutToSum_sound ctx hPost2 hExt2
                                  dsimp only [spartanStage4OutToSum] at hExt2
                                  have hCast := cast_ipaBasis_dlr ctx.hKey ctx.uIpa ctx.shape.ipaKeySize_eq_pow2.1.symm
                                    (by rw [← ctx.shape.ipaKeySize_eq_pow2.1]; exact ctx.hck) ctx.hck d hPost2.1 hPost2.2
                                  rw [hCast.1] at hExt2; cases hExt2
                              | single _ _ => exact False.elim hPost2
                              | splitWE w rW e rE =>
                                  dsimp only [spartanStage4OutToSum] at hExt2
                                  injection hExt2 with hInj; injection hInj with hW2Eq
                                  subst hW2Eq; exact ⟨rW, rE, rfl⟩
                            rcases hOut2Split with ⟨rW, rE, hOut2Eq⟩
                            rw [hOut2Eq] at hPost2
                            rcases hPost2 with ⟨hW2Sz, hE2Sz, _, _, hAlpha2⟩
                            -- Use `hyValid` on `ω = ω.take (b + 1) ++ ω.drop (b + 1)`:
                            have hValStar := hyValid (slotOf v0) (ω.take (slotOf v0 + 1)) W_star hY
                            rcases hValStar with ⟨hWStarSz, hEStarSz, hUnsatStar⟩
                            have hUnsat0 := hUnsatStar (ω.drop (slotOf v0 + 1)) v0
                              (by rwa [List.take_append_drop]) rfl
                            -- `W2.W = W_star.W ∧ W2.E = W_star.E`:
                            obtain ⟨hWEq, hEEq⟩ := spartanDoubleCheckBad_eq_vecs ctx.shape hxBad
                              hWStarSz hEStarSz hW2Sz hE2Sz
                            rw [hWEq, hEEq] at hAlpha2
                            -- `yStar (tauSlot v0) (v0.2.2.2.take (tauSlot v0 + 1)) = some W_star`:
                            have hTauLt : slotOf v0 < v0.2.2.2.length := by
                              dsimp only [slotOf]; rw [hAns0, Array.length_toList]; exact hSp0.tauSlot_lt
                            have hTakeEq := (runView_ans_take_eq ctx.pp ctx.detProver hQG
                              (sampleTape_length _ _ hω) hRV).2 (slotOf v0 + 1) (Nat.succ_le_of_lt hTauLt)
                            have hY0 : yStar (ctx.getSp v0.2.1).tauSlot (v0.2.2.2.take ((ctx.getSp v0.2.1).tauSlot + 1)) =
                                some W_star := by
                              rw [hTakeEq]; exact hY
                            have hUX0 := ctx_ops_ux_eq ctx hProj0
                            have hEr0 : ex.getErased v0.1 = eraseSpartanSNARK (ctx.spProofOf p0) := by
                              rw [hProj0, ex.erased_eq]
                            -- Fire `spartan_stages123_algebraic_disjunct`!
                            have hDisj := spartan_stages123_algebraic_disjunct ctx.shape ctx.hwf
                              (ctx.getUX v0.1 v0.2.1).1 (ctx.getUX v0.1 v0.2.1).2
                              W_star.W W_star.E (by rw [← hUX0.2]; exact hSp0.x_sz)
                              hWStarSz hEStarSz hUnsat0
                              (ctx.spProofOf p0) (ctx.getSp v0.2.1)
                              hSp0.outerPolys_sz hSp0.innerPolys_sz hSp0.batchPolys_sz
                              hSp0.tau_sz hSp0.rX_sz hSp0.rY_sz hSp0.rU_sz hSp0.rY_pos
                              (by rw [← hUX0.1]; exact hSp0.outer_eq)
                              (by rw [← hUX0.1, ← hUX0.2]; exact hSp0.inner_eq)
                              hSp0.batch_eq hAlpha2
                            apply hNoEv
                            refine ⟨hNoPre, hNoDig, v0, hRV, ?_⟩
                            rcases hDisj with h1 | ⟨j, h2⟩ | h3 | ⟨j, h4⟩ | h5 | ⟨j, h6⟩ | h7
                            · exact Or.inl ⟨W_star, hY0, h1⟩
                            · right; left
                              refine ⟨j, W_star, hY0, by rw [hEr0, eraseSpartanSNARK, hSp0.outerPolys_sz]; exact j.isLt, ?_⟩
                              simpa only [hEr0, eraseSpartanSNARK] using h2
                            · right; right; left
                              exact ⟨W_star, hY0, by simpa only [hEr0, eraseSpartanSNARK] using h3.1,
                                by simpa only [hEr0, eraseSpartanSNARK] using h3.2⟩
                            · right; right; right; left
                              refine ⟨j, W_star, hY0, by rw [hEr0, eraseSpartanSNARK, hSp0.innerPolys_sz]; exact j.isLt, ?_⟩
                              simpa only [hEr0, eraseSpartanSNARK] using h4
                            · right; right; right; right; left
                              exact ⟨W_star, hY0, by simpa only [hEr0, eraseSpartanSNARK] using h5.1,
                                by simpa only [hEr0, eraseSpartanSNARK] using h5.2⟩
                            · right; right; right; right; right; left
                              refine ⟨j, W_star, hY0, by rw [hEr0, eraseSpartanSNARK, hSp0.batchPolys_sz]; exact j.isLt, ?_⟩
                              simpa only [hEr0, eraseSpartanSNARK] using h6
                            · right; right; right; right; right; right
                              exact ⟨W_star, hY0, by simpa only [hEr0, eraseSpartanSNARK] using h7.1,
                                by simpa only [hEr0, eraseSpartanSNARK] using h7.2⟩
          · rfl
    · exact le_trans (prEvent_or_le_aux _ _ _) (add_le_add (prEvent_or_le_aux _ _ _) le_rfl)
  -- Combine everything:
  have hAll := stages123_all_events_le ctx ex hQ hQG hKLe yStar hyValid
  have hPre := prEvent_badPreimagePrefix_le oa Q N_max hQN
  have hDig := prEvent_badDigestPrefix_le Q N_max hQN
  have hT3Total :
      (∫⁻ ω : List NovaROAns,
        (match runView ctx.pp ctx.detProver ω with
         | none => 0
         | some v0 =>
             if okTau (slotOf v0) v0 = true ∧ slotOf v0 < v0.2.2.2.length then
               ∫⁻ y : Option (RelaxedR1CSWitness ctx.F),
                 (match y with
                  | none => 0
                  | some yv =>
                      letI : Decidable (ValidTauWitness ctx (slotOf v0) (v0.2.2.2.take (slotOf v0 + 1)) yv) :=
                        Classical.propDecidable _
                      if ValidTauWitness ctx (slotOf v0) (v0.2.2.2.take (slotOf v0 + 1)) yv then
                        Pr{let x ← (evalPureRew ctx.pp ctx.detProver N_max
                          (VCVio.Algorithms.FirstSuccess.run
                            (stage4RerunAt ctx.pp.shapePrimary ctx.pp.shapeSecondary
                              (v0.2.2.2.take (slotOf v0 + 1)) (okTau (slotOf v0)) cont) B))}[
                          (match x.1 with | some a => spartanDoubleCheckBad ctx.shape yv a | none => false) = true]
                      else 0)
                 ∂𝒟[outerDist v0]
             else 0)
        ∂𝒟[sampleTape NovaROAns N_max]) ≤
      (Q + 1 : ℝ≥0∞) * spartanIOPInteractiveError ctx.nMod ctx.shape +
      ((Q * (Q + 1) : Nat) : ℝ≥0∞) / (2 * (2 ^ 256 : ℝ≥0∞)) +
      ((Q * (Q - 1) : Nat) : ℝ≥0∞) / (2 * (2 ^ 256 : ℝ≥0∞)) +
      (((ctx.shape.numRoundsX + ctx.shape.numRoundsY + ctx.shape.numRoundsK + 4) * 4 * N_max : Nat) : ℝ≥0∞) /
        (2 * (2 ^ 256 : ℝ≥0∞)) := by
    refine le_trans (le_of_eq (MeasureTheory.lintegral_congr fun ω => ?_))
      (le_trans hSupLe (le_trans (le_of_eq (MeasureTheory.lintegral_congr fun ω => ?_))
        (le_trans hTerm3Le (le_trans (add_le_add (add_le_add hAll hPre) hDig) (le_of_eq (by ring))))))
    · cases runView ctx.pp ctx.detProver ω with
      | none => rfl
      | some v0 =>
          dsimp only
          split_ifs
          · refine MeasureTheory.lintegral_congr fun y => ?_
            cases y with
            | none => rfl
            | some yv =>
                dsimp only
                split_ifs
                · congr 2; funext x; cases x.1 <;> rfl
                · rfl
          · rfl
    · cases runView ctx.pp ctx.detProver ω with
      | none => rfl
      | some v0 =>
          dsimp only
          split_ifs
          · cases yStar (slotOf v0) (ω.take (slotOf v0 + 1)) with
            | none => rfl
            | some yv =>
                dsimp only
                congr 2; funext x; cases x.1 <;> rfl
          · rfl
  calc _ ≤ _ := hInt
    _ ≤ (∫⁻ ω : List NovaROAns,
          (match runView ctx.pp ctx.detProver ω with
           | none => 0
           | some v0 => Pr{let x ← evalPureRew ctx.pp ctx.detProver N_max (solveA v0)}[x.1 = none])
          ∂𝒟[sampleTape NovaROAns N_max]) +
        (Q + 1 : ℝ≥0∞) / (B : ℝ≥0∞) +
        ((Q + 1 : ℝ≥0∞) * spartanIOPInteractiveError ctx.nMod ctx.shape +
          ((Q * (Q + 1) : Nat) : ℝ≥0∞) / (2 * (2 ^ 256 : ℝ≥0∞)) +
          ((Q * (Q - 1) : Nat) : ℝ≥0∞) / (2 * (2 ^ 256 : ℝ≥0∞)) +
          (((ctx.shape.numRoundsX + ctx.shape.numRoundsY + ctx.shape.numRoundsK + 4) * 4 * N_max : Nat) : ℝ≥0∞) /
            (2 * (2 ^ 256 : ℝ≥0∞))) :=
        add_le_add (add_le_add le_rfl hExhLe) hT3Total
    _ = _ := by ring

private noncomputable def pallasBranchExtra {arity : Nat} {UserH : Type}
    (pp : PublicParams arity UserH)
    (detProver : OracleComp NovaROSpec (Nat × Vector VestaFp arity × CompressedSNARK arity))
    (hGen : ValidNovaCompressionGenerators pp)
    {uPallas : BellaNova.Pallas.Affine} (hUP : Pallas.IPA.deriveU? = some uPallas) :
    StagesBranchExtra (pallasBranchCtx pp detProver hGen hUP) where
  getErased := fun bp => bp.2.2.snarkPrimary
  erased_eq := fun _ _ _ => rfl
  hChAg := fun htr hDec => (pureBoundaryTrace_spartan_challenges_agree htr hDec).1
  hUniqS := (stages123_slots_uniqueBeforeVal pp detProver).1

private noncomputable def vestaBranchExtra {arity : Nat} {UserH : Type}
    (pp : PublicParams arity UserH)
    (detProver : OracleComp NovaROSpec (Nat × Vector VestaFp arity × CompressedSNARK arity))
    (hGen : ValidNovaCompressionGenerators pp)
    {uVesta : BellaNova.Vesta.Affine} (hUV : Vesta.IPA.deriveU? = some uVesta) :
    StagesBranchExtra (vestaBranchCtx pp detProver hGen hUV) where
  getErased := fun bp => bp.2.2.snarkSecondary
  erased_eq := fun _ _ _ => rfl
  hChAg := fun htr hDec => (pureBoundaryTrace_spartan_challenges_agree htr hDec).2
  hUniqS := (stages123_slots_uniqueBeforeVal pp detProver).2

end SpartanStagesAux

/-- **Primary (Pallas/VestaFp) Stages 1–3 failure bound** for `spartanStage4ExtractRun`. -/
lemma spartanStage4ExtractRun_primary_fail_le {arity Q : Nat} {UserH : Type}
    (pp : PublicParams arity UserH)
    (detProver : OracleComp NovaROSpec (Nat × Vector VestaFp arity × CompressedSNARK arity))
    (hGen : ValidNovaCompressionGenerators pp)
    {uPallas : BellaNova.Pallas.Affine} (hUP : Pallas.IPA.deriveU? = some uPallas)
    (hQ : OracleComp.IsQueryBoundP detProver (fun _ => True) Q)
    (hkP : pp.shapePrimary.numRoundsK ≤ 62) (B : Nat) (hB : 0 < B) :
    let N_max := Q + boundaryVerQueryBound pp
    let : MeasurableSpace (List NovaROAns) := ⊤
    (∫⁻ ω : List NovaROAns,
      (match runView pp detProver ω with
       | none => 0
       | some v0 =>
           Pr{let x ← (evalPureRew pp detProver N_max
             (spartanStage4ExtractRun pp.shapePrimary pp.shapeSecondary pp.shapePrimary
               (fun d => d.sp1)
               (fun p => (p.2.2.snarkPrimary.ipaProof.z1, p.2.2.snarkPrimary.ipaProof.z2))
               primStarUX
               (fun p => (p.2.2.snarkPrimary.wU, p.2.2.snarkPrimary.eU)) B v0))}[x.1 = none])
      ∂𝒟[sampleTape NovaROAns N_max]) ≤
    (∫⁻ ω : List NovaROAns,
      (match runView pp detProver ω with
       | none => 0
       | some v0 =>
           Pr{let x ← (evalPureRew pp detProver N_max
             (stage4SolveAlpha pp.shapePrimary pp.shapeSecondary pp.shapePrimary.numRoundsK
               (fun d => d.sp1)
               (fun p => (p.2.2.snarkPrimary.ipaProof.z1, p.2.2.snarkPrimary.ipaProof.z2))
               (fun p => (p.2.2.snarkPrimary.wU, p.2.2.snarkPrimary.eU)) B v0))}[x.1 = none])
      ∂𝒟[sampleTape NovaROAns N_max]) +
    (Q + 1 : ℝ≥0∞) / (B : ℝ≥0∞) +
    (Q + 1 : ℝ≥0∞) * spartanIOPInteractiveError Pasta.q pp.shapePrimary +
    ((Q * (Q + 1) : Nat) : ℝ≥0∞) / (2 * (2 ^ 256 : ℝ≥0∞)) +
    ((Q * (Q - 1) : Nat) : ℝ≥0∞) / (2 * (2 ^ 256 : ℝ≥0∞)) +
    (((pp.shapePrimary.numRoundsX + pp.shapePrimary.numRoundsY + pp.shapePrimary.numRoundsK + 4) *
      4 * N_max : Nat) : ℝ≥0∞) / (2 * (2 ^ 256 : ℝ≥0∞)) :=
  SpartanStagesAux.spartanStage4ExtractRun_fail_le
    (pallasBranchCtx pp detProver hGen hUP)
    (SpartanStagesAux.pallasBranchExtra pp detProver hGen hUP)
    (Nat.le_add_right Q _) hQ (detCompressedSNARKROMGame_isQueryBoundP pp detProver hQ) hkP B hB

/-- **Secondary (Vesta/PallasFp) Stages 1–3 failure bound** for `spartanStage4ExtractRun`. -/
lemma spartanStage4ExtractRun_secondary_fail_le {arity Q : Nat} {UserH : Type}
    (pp : PublicParams arity UserH)
    (detProver : OracleComp NovaROSpec (Nat × Vector VestaFp arity × CompressedSNARK arity))
    (hGen : ValidNovaCompressionGenerators pp)
    {uVesta : BellaNova.Vesta.Affine} (hUV : Vesta.IPA.deriveU? = some uVesta)
    (hQ : OracleComp.IsQueryBoundP detProver (fun _ => True) Q)
    (hkS : pp.shapeSecondary.numRoundsK ≤ 62) (B : Nat) (hB : 0 < B) :
    let N_max := Q + boundaryVerQueryBound pp
    let : MeasurableSpace (List NovaROAns) := ⊤
    (∫⁻ ω : List NovaROAns,
      (match runView pp detProver ω with
       | none => 0
       | some v0 =>
           Pr{let x ← (evalPureRew pp detProver N_max
             (spartanStage4ExtractRun pp.shapePrimary pp.shapeSecondary pp.shapeSecondary
               (fun d => d.sp2)
               (fun p => (p.2.2.snarkSecondary.ipaProof.z1, p.2.2.snarkSecondary.ipaProof.z2))
               secStarUX
               (fun p => (p.2.2.snarkSecondary.wU, p.2.2.snarkSecondary.eU)) B v0))}[x.1 = none])
      ∂𝒟[sampleTape NovaROAns N_max]) ≤
    (∫⁻ ω : List NovaROAns,
      (match runView pp detProver ω with
       | none => 0
       | some v0 =>
           Pr{let x ← (evalPureRew pp detProver N_max
             (stage4SolveAlpha pp.shapePrimary pp.shapeSecondary pp.shapeSecondary.numRoundsK
               (fun d => d.sp2)
               (fun p => (p.2.2.snarkSecondary.ipaProof.z1, p.2.2.snarkSecondary.ipaProof.z2))
               (fun p => (p.2.2.snarkSecondary.wU, p.2.2.snarkSecondary.eU)) B v0))}[x.1 = none])
      ∂𝒟[sampleTape NovaROAns N_max]) +
    (Q + 1 : ℝ≥0∞) / (B : ℝ≥0∞) +
    (Q + 1 : ℝ≥0∞) * spartanIOPInteractiveError Pasta.p pp.shapeSecondary +
    ((Q * (Q + 1) : Nat) : ℝ≥0∞) / (2 * (2 ^ 256 : ℝ≥0∞)) +
    ((Q * (Q - 1) : Nat) : ℝ≥0∞) / (2 * (2 ^ 256 : ℝ≥0∞)) +
    (((pp.shapeSecondary.numRoundsX + pp.shapeSecondary.numRoundsY + pp.shapeSecondary.numRoundsK + 4) *
      4 * N_max : Nat) : ℝ≥0∞) / (2 * (2 ^ 256 : ℝ≥0∞)) :=
  SpartanStagesAux.spartanStage4ExtractRun_fail_le
    (vestaBranchCtx pp detProver hGen hUV)
    (SpartanStagesAux.vestaBranchExtra pp detProver hGen hUV)
    (Nat.le_add_right Q _) hQ (detCompressedSNARKROMGame_isQueryBoundP pp detProver hQ) hkS B hB

private lemma ennreal_div_le_of_mul_le_aux {a b c d : Nat} (hb : 0 < b) (hd : 0 < d) (h : a * d ≤ c * b) :
    (a : ℝ≥0∞) / (b : ℝ≥0∞) ≤ (c : ℝ≥0∞) / (d : ℝ≥0∞) := by
  rw [ENNReal.div_le_iff (Nat.cast_ne_zero.mpr (Nat.ne_of_gt hb)) (ENNReal.natCast_ne_top b),
      div_eq_mul_inv, mul_right_comm, ← div_eq_mul_inv,
      ENNReal.le_div_iff_mul_le (Or.inl (Nat.cast_ne_zero.mpr (Nat.ne_of_gt hd)))
        (Or.inl (ENNReal.natCast_ne_top d))]
  exact_mod_cast h

private lemma spartanRSq_le_of_k_le_aux {Scalar : Type} (shape : R1CSShape Scalar)
    (hk : shape.numRoundsK ≤ 62) : spartanRSq shape ≤ 316 := by
  have hx : shape.numRoundsX ≤ shape.numRoundsK := shape.ipaKeySize_eq_pow2.2.2.2.2.1
  have hy : shape.numRoundsY ≤ shape.numRoundsK + 1 := by
    have := shape.ipaKeySize_eq_pow2.2.2.2.2.2
    unfold R1CSShape.numRoundsY R1CSShape.numRoundsK at *
    omega
  unfold spartanRSq; omega

/-- Extended per-branch budget inequality allowing up to `(2 * k + 20) / stage4Budget Q`. -/
lemma branch_err_le_budget_ext (cardF : Nat) (hModLo : 2 ^ 254 < cardF) (hModHi : cardF < 2 ^ 255)
    {Scalar : Type} (shape : R1CSShape Scalar) (Q : Nat) (hk : shape.numRoundsK ≤ 62) :
    let B := stage4Budget Q
    let k := shape.numRoundsK
    ((12 * k + 8 : Nat) : ℝ≥0∞) / ((cardF - 1 : Nat) : ℝ≥0∞) +
      (3 : ℝ≥0∞) / (cardF : ℝ≥0∞) +
      spartanIOPInteractiveError cardF shape +
      ((2 * k + 20 : Nat) : ℝ≥0∞) / (B : ℝ≥0∞) +
      (1 : ℝ≥0∞) / (cardF : ℝ≥0∞) ≤
    rnifsInteractiveError cardF + 3 * spartanInteractiveError cardF shape := by
  dsimp only
  unfold rnifsInteractiveError spartanInteractiveError ipaInteractiveError spartanIOPInteractiveError
  have hF0 : 0 < cardF := by omega
  have hFm1 : 0 < cardF - 1 := by omega
  have h3over : (3 : ℝ≥0∞) / ((cardF - 1 : Nat) : ℝ≥0∞) ≤ (4 : ℝ≥0∞) / (cardF : ℝ≥0∞) := by
    have h3 : (3 : ℝ≥0∞) = ((3 : Nat) : ℝ≥0∞) := by norm_cast
    have h4 : (4 : ℝ≥0∞) = ((4 : Nat) : ℝ≥0∞) := by norm_cast
    rw [h3, h4]
    refine ennreal_div_le_of_mul_le_aux hFm1 hF0 ?_
    have : 4 ≤ 2 ^ 254 := by decide
    omega
  have hBover : ((2 * shape.numRoundsK + 20 : Nat) : ℝ≥0∞) / (stage4Budget Q : ℝ≥0∞) ≤
      (1 : ℝ≥0∞) / (cardF : ℝ≥0∞) := by
    have hBpos : 0 < stage4Budget Q := by unfold stage4Budget; positivity
    have h1 : (1 : ℝ≥0∞) = ((1 : Nat) : ℝ≥0∞) := by norm_cast
    rw [h1]
    refine ennreal_div_le_of_mul_le_aux hBpos hF0 ?_
    unfold stage4Budget
    have h1' : (2 * shape.numRoundsK + 20) * cardF ≤ 144 * 2 ^ 255 := by
      have : 2 * shape.numRoundsK + 20 ≤ 144 := by omega
      exact Nat.mul_le_mul this (Nat.le_of_lt hModHi)
    have h2' : 144 * 2 ^ 255 ≤ 1 * ((Q + 1) * 2 ^ 270) := by
      have hQ1 : 1 ≤ Q + 1 := Nat.succ_le_succ (Nat.zero_le Q)
      have hPow : 144 * 2 ^ 255 ≤ 2 ^ 270 := by
        calc 144 * 2 ^ 255 ≤ 2 ^ 8 * 2 ^ 255 := Nat.mul_le_mul_right _ (by decide)
          _ = 2 ^ 263 := by rw [← pow_add]
          _ ≤ 2 ^ 270 := pow_le_pow_right₀ (by decide : (1 : Nat) ≤ 2) (by omega)
      calc 144 * 2 ^ 255 ≤ 2 ^ 270 := hPow
        _ = 1 * (1 * 2 ^ 270) := by simp only [one_mul]
        _ ≤ 1 * ((Q + 1) * 2 ^ 270) := Nat.mul_le_mul_left 1 (Nat.mul_le_mul_right _ hQ1)
    exact le_trans h1' h2'
  have hSplit1 : ((12 * shape.numRoundsK + 8 : Nat) : ℝ≥0∞) / ((cardF - 1 : Nat) : ℝ≥0∞) =
      ((12 * shape.numRoundsK + 5 : Nat) : ℝ≥0∞) / ((cardF - 1 : Nat) : ℝ≥0∞) +
      (3 : ℝ≥0∞) / ((cardF - 1 : Nat) : ℝ≥0∞) := by
    rw [← ENNReal.add_div]; congr 1; norm_cast
  have hRhs1 : (2 : ℝ≥0∞) / ((cardF - 1 : Nat) : ℝ≥0∞) +
      3 * (((4 * shape.numRoundsK + 1 : Nat) : ℝ≥0∞) / ((cardF - 1 : Nat) : ℝ≥0∞)) =
      ((12 * shape.numRoundsK + 5 : Nat) : ℝ≥0∞) / ((cardF - 1 : Nat) : ℝ≥0∞) := by
    rw [← mul_div_assoc, ← ENNReal.add_div]; congr 1; push_cast; ring
  have hRhs2 :
      (4 : ℝ≥0∞) / (cardF : ℝ≥0∞) +
      (3 : ℝ≥0∞) / (cardF : ℝ≥0∞) +
      ((4 * shape.numRoundsX + 2 * shape.numRoundsY + 2 * shape.numRoundsK + 5 : Nat) : ℝ≥0∞) / (cardF : ℝ≥0∞) +
      (1 : ℝ≥0∞) / (cardF : ℝ≥0∞) +
      (1 : ℝ≥0∞) / (cardF : ℝ≥0∞) ≤
      3 * (((4 * shape.numRoundsX + 2 * shape.numRoundsY + 2 * shape.numRoundsK + 5 : Nat) : ℝ≥0∞) / (cardF : ℝ≥0∞)) +
      3 * ((1 : ℝ≥0∞) / (cardF : ℝ≥0∞)) := by
    rw [← mul_div_assoc, ← mul_div_assoc]
    simp only [← ENNReal.add_div]
    refine ENNReal.div_le_div_right ?_ _
    push_cast
    have hNat : 4 + 3 + (4 * shape.numRoundsX + 2 * shape.numRoundsY + 2 * shape.numRoundsK + 5) + 1 + 1 ≤
        3 * (4 * shape.numRoundsX + 2 * shape.numRoundsY + 2 * shape.numRoundsK + 5) + 3 * 1 := by omega
    exact_mod_cast hNat
  have hExpand : 3 * (((4 * shape.numRoundsX + 2 * shape.numRoundsY + 2 * shape.numRoundsK + 5 : Nat) : ℝ≥0∞) / (cardF : ℝ≥0∞) +
      (((4 * shape.numRoundsK + 1 : Nat) : ℝ≥0∞) / ((cardF - 1 : Nat) : ℝ≥0∞) + 1 / (cardF : ℝ≥0∞))) =
      3 * (((4 * shape.numRoundsK + 1 : Nat) : ℝ≥0∞) / ((cardF - 1 : Nat) : ℝ≥0∞)) +
      (3 * (((4 * shape.numRoundsX + 2 * shape.numRoundsY + 2 * shape.numRoundsK + 5 : Nat) : ℝ≥0∞) / (cardF : ℝ≥0∞)) +
       3 * ((1 : ℝ≥0∞) / (cardF : ℝ≥0∞))) := by ring
  rw [hExpand, ← add_assoc, hRhs1]
  calc
    ((12 * shape.numRoundsK + 8 : Nat) : ℝ≥0∞) / ((cardF - 1 : Nat) : ℝ≥0∞) +
        (3 : ℝ≥0∞) / (cardF : ℝ≥0∞) +
        ((4 * shape.numRoundsX + 2 * shape.numRoundsY + 2 * shape.numRoundsK + 5 : Nat) : ℝ≥0∞) / (cardF : ℝ≥0∞) +
        ((2 * shape.numRoundsK + 20 : Nat) : ℝ≥0∞) / (stage4Budget Q : ℝ≥0∞) +
        (1 : ℝ≥0∞) / (cardF : ℝ≥0∞)
      = ((12 * shape.numRoundsK + 5 : Nat) : ℝ≥0∞) / ((cardF - 1 : Nat) : ℝ≥0∞) +
        ((3 : ℝ≥0∞) / ((cardF - 1 : Nat) : ℝ≥0∞) + (3 : ℝ≥0∞) / (cardF : ℝ≥0∞) +
         ((4 * shape.numRoundsX + 2 * shape.numRoundsY + 2 * shape.numRoundsK + 5 : Nat) : ℝ≥0∞) / (cardF : ℝ≥0∞) +
         ((2 * shape.numRoundsK + 20 : Nat) : ℝ≥0∞) / (stage4Budget Q : ℝ≥0∞) +
         (1 : ℝ≥0∞) / (cardF : ℝ≥0∞)) := by rw [hSplit1]; ring
    _ ≤ ((12 * shape.numRoundsK + 5 : Nat) : ℝ≥0∞) / ((cardF - 1 : Nat) : ℝ≥0∞) +
        ((4 : ℝ≥0∞) / (cardF : ℝ≥0∞) + (3 : ℝ≥0∞) / (cardF : ℝ≥0∞) +
         ((4 * shape.numRoundsX + 2 * shape.numRoundsY + 2 * shape.numRoundsK + 5 : Nat) : ℝ≥0∞) / (cardF : ℝ≥0∞) +
         (1 : ℝ≥0∞) / (cardF : ℝ≥0∞) + (1 : ℝ≥0∞) / (cardF : ℝ≥0∞)) := by gcongr
    _ ≤ _ := by gcongr

/-- **Full Theorem 3.4A arithmetic assembly**: absorbs `initial_decodeView_none_le`, global
`badDigestCollision` + `badPreimage`, both branches' Stages 1–3 preimage/digest birthday terms,
both branches' `fork3 + stage4SolveAlpha + spartanStage4ExtractRun` interactive + exhaustion bounds,
and `nifsROMError Pasta.q Q` into `compressedSNARKTheorem4ROMError pp Q`. -/
lemma compressedSNARKTheorem4ROMError_assembly_full {arity Q : Nat} {UserH : Type}
    (pp : PublicParams arity UserH)
    (hkP : pp.shapePrimary.numRoundsK ≤ 62) (hkS : pp.shapeSecondary.numRoundsK ≤ 62) :
    let B := stage4Budget Q
    let N_max := Q + boundaryVerQueryBound pp
    let k1 := pp.shapePrimary.numRoundsK
    let k2 := pp.shapeSecondary.numRoundsK
    let R1 := pp.shapePrimary.numRoundsX + pp.shapePrimary.numRoundsY + k1 + 4
    let R2 := pp.shapeSecondary.numRoundsX + pp.shapeSecondary.numRoundsY + k2 + 4
    (N_max : ℝ≥0∞) * 125 * squeezeTailBound +
    (((N_max * (N_max - 1) : Nat) : ℝ≥0∞) / (2 * (2 ^ 256 : ℝ≥0∞)) +
     ((N_max * (N_max + 1) : Nat) : ℝ≥0∞) / (2 * (2 ^ 256 : ℝ≥0∞))) +
    (((Q * (Q + 1) : Nat) : ℝ≥0∞) / (2 * (2 ^ 256 : ℝ≥0∞)) +
     ((Q * (Q - 1) : Nat) : ℝ≥0∞) / (2 * (2 ^ 256 : ℝ≥0∞)) +
     ((R1 * 4 * N_max : Nat) : ℝ≥0∞) / (2 * (2 ^ 256 : ℝ≥0∞))) +
    (((Q * (Q + 1) : Nat) : ℝ≥0∞) / (2 * (2 ^ 256 : ℝ≥0∞)) +
     ((Q * (Q - 1) : Nat) : ℝ≥0∞) / (2 * (2 ^ 256 : ℝ≥0∞)) +
     ((R2 * 4 * N_max : Nat) : ℝ≥0∞) / (2 * (2 ^ 256 : ℝ≥0∞))) +
    ((Q + 1 : ℝ≥0∞) *
      (((12 * k1 + 8 : Nat) : ℝ≥0∞) / ((Pasta.q - 1 : Nat) : ℝ≥0∞) +
        (3 : ℝ≥0∞) / (Pasta.q : ℝ≥0∞) +
        spartanIOPInteractiveError Pasta.q pp.shapePrimary +
        ((2 * k1 + 20 : Nat) : ℝ≥0∞) / (B : ℝ≥0∞))) +
    ((Q + 1 : ℝ≥0∞) *
      (((12 * k2 + 8 : Nat) : ℝ≥0∞) / ((Pasta.p - 1 : Nat) : ℝ≥0∞) +
        (3 : ℝ≥0∞) / (Pasta.p : ℝ≥0∞) +
        spartanIOPInteractiveError Pasta.p pp.shapeSecondary +
        ((2 * k2 + 20 : Nat) : ℝ≥0∞) / (B : ℝ≥0∞))) +
    nifsROMError Pasta.q Q ≤
    compressedSNARKTheorem4ROMError pp Q := by
  dsimp only
  set N_max := Q + boundaryVerQueryBound pp
  set R1 := pp.shapePrimary.numRoundsX + pp.shapePrimary.numRoundsY + pp.shapePrimary.numRoundsK + 4
  set R2 := pp.shapeSecondary.numRoundsX + pp.shapeSecondary.numRoundsY + pp.shapeSecondary.numRoundsK + 4
  have hRSq1 : spartanRSq pp.shapePrimary ≤ 316 := spartanRSq_le_of_k_le_aux pp.shapePrimary hkP
  have hRSq2 : spartanRSq pp.shapeSecondary ≤ 316 := spartanRSq_le_of_k_le_aux pp.shapeSecondary hkS
  have hSqLe : (N_max : ℝ≥0∞) * 125 * squeezeTailBound ≤ (Q + 1 : ℝ≥0∞) * ((1 : ℝ≥0∞) / (Pasta.q : ℝ≥0∞)) := by
    have hNle : N_max ≤ (Q + 1) * 700000 := by
      dsimp only [N_max, boundaryVerQueryBound, transcriptSqueezeMaxAttempts]; omega
    have hSqVal : squeezeTailBound = (1 : ℝ≥0∞) / (2 ^ 1024 : ℝ≥0∞) := by
      unfold squeezeTailBound transcriptSqueezeMaxAttempts
      rw [one_div, ← ENNReal.inv_pow, ← one_div]
    rw [hSqVal]
    have hMul : (N_max : ℝ≥0∞) * 125 ≤ ((Q + 1 : Nat) : ℝ≥0∞) * (87500000 : Nat) := by
      have : N_max * 125 ≤ (Q + 1) * 87500000 := by omega
      exact_mod_cast this
    have hRat : ((87500000 : Nat) : ℝ≥0∞) / (2 ^ 1024 : ℝ≥0∞) ≤ (1 : ℝ≥0∞) / (Pasta.q : ℝ≥0∞) := by
      have hPow : (2 ^ 1024 : ℝ≥0∞) = ((2 ^ 1024 : Nat) : ℝ≥0∞) := by rw [Nat.cast_pow, Nat.cast_ofNat]
      have h1 : (1 : ℝ≥0∞) = ((1 : Nat) : ℝ≥0∞) := by norm_cast
      rw [hPow, h1]
      refine ennreal_div_le_of_mul_le_aux (pow_pos (by decide : (0 : Nat) < 2) 1024) (by decide) ?_
      have hqLt : Pasta.q < 2 ^ 255 := by decide
      have h87 : 87500000 * 2 ^ 255 ≤ 2 ^ 1024 := by
        calc 87500000 * 2 ^ 255 ≤ 2 ^ 27 * 2 ^ 255 := Nat.mul_le_mul_right _ (by decide)
          _ = 2 ^ 282 := by rw [← pow_add]
          _ ≤ 2 ^ 1024 := pow_le_pow_right₀ (by decide : (1 : Nat) ≤ 2) (by omega)
      calc 87500000 * Pasta.q ≤ 87500000 * 2 ^ 255 := Nat.mul_le_mul_left _ (Nat.le_of_lt hqLt)
        _ ≤ 1 * 2 ^ 1024 := by rw [one_mul]; exact h87
    calc (N_max : ℝ≥0∞) * 125 * ((1 : ℝ≥0∞) / (2 ^ 1024 : ℝ≥0∞))
        ≤ (((Q + 1 : Nat) : ℝ≥0∞) * (87500000 : Nat)) * ((1 : ℝ≥0∞) / (2 ^ 1024 : ℝ≥0∞)) := by gcongr
      _ = (Q + 1 : ℝ≥0∞) * (((87500000 : Nat) : ℝ≥0∞) / (2 ^ 1024 : ℝ≥0∞)) := by
            push_cast; rw [mul_assoc, mul_one_div]
      _ ≤ (Q + 1 : ℝ≥0∞) * ((1 : ℝ≥0∞) / (Pasta.q : ℝ≥0∞)) := by gcongr
  have hBday :
      (((N_max * (N_max - 1) : Nat) : ℝ≥0∞) / (2 * (2 ^ 256 : ℝ≥0∞)) +
       ((N_max * (N_max + 1) : Nat) : ℝ≥0∞) / (2 * (2 ^ 256 : ℝ≥0∞))) +
      (((Q * (Q + 1) : Nat) : ℝ≥0∞) / (2 * (2 ^ 256 : ℝ≥0∞)) +
       ((Q * (Q - 1) : Nat) : ℝ≥0∞) / (2 * (2 ^ 256 : ℝ≥0∞)) +
       ((R1 * 4 * N_max : Nat) : ℝ≥0∞) / (2 * (2 ^ 256 : ℝ≥0∞))) +
      (((Q * (Q + 1) : Nat) : ℝ≥0∞) / (2 * (2 ^ 256 : ℝ≥0∞)) +
       ((Q * (Q - 1) : Nat) : ℝ≥0∞) / (2 * (2 ^ 256 : ℝ≥0∞)) +
       ((R2 * 4 * N_max : Nat) : ℝ≥0∞) / (2 * (2 ^ 256 : ℝ≥0∞))) ≤
      4 * sha256BirthdayBound (Q + 2 * (1 + transcriptSqueezeMaxAttempts)) +
      3 * sha256BirthdayBound (Q + (spartanRSq pp.shapePrimary + 1) * (1 + transcriptSqueezeMaxAttempts)) +
      9 * sha256BirthdayBound (Q + (spartanRSq pp.shapeSecondary + 1) * (1 + transcriptSqueezeMaxAttempts)) := by
    unfold sha256BirthdayBound
    simp only [← mul_div_assoc, ← ENNReal.add_div]
    refine ENNReal.div_le_div_right ?_ _
    set P := (spartanRSq pp.shapePrimary + 1) * (1 + transcriptSqueezeMaxAttempts)
    set S := (spartanRSq pp.shapeSecondary + 1) * (1 + transcriptSqueezeMaxAttempts)
    have hP_ge : 1025 * R1 ≤ P := by
      dsimp only [P, R1, spartanRSq, transcriptSqueezeMaxAttempts]; omega
    have hS_ge : 1025 * R2 ≤ S := by
      dsimp only [S, R2, spartanRSq, transcriptSqueezeMaxAttempts]; omega
    have hN_eq : N_max = Q + P + S + 3 := by
      dsimp only [N_max, boundaryVerQueryBound, P, S]
      have : (spartanRSq pp.shapePrimary + spartanRSq pp.shapeSecondary + 2) * (1 + transcriptSqueezeMaxAttempts) =
          (spartanRSq pp.shapePrimary + 1) * (1 + transcriptSqueezeMaxAttempts) +
          (spartanRSq pp.shapeSecondary + 1) * (1 + transcriptSqueezeMaxAttempts) := by ring
      omega
    have hT2050 : 2 * (1 + transcriptSqueezeMaxAttempts) = 2050 := rfl
    have hNatIneq :
        N_max * (N_max - 1) + N_max * (N_max + 1) +
        (Q * (Q + 1) + Q * (Q - 1) + R1 * 4 * N_max) +
        (Q * (Q + 1) + Q * (Q - 1) + R2 * 4 * N_max) ≤
        4 * ((Q + 2050 + 2) * (Q + 2050 + 1)) +
        3 * ((Q + P + 2) * (Q + P + 1)) +
        9 * ((Q + S + 2) * (Q + S + 1)) := by
      have hNsq : N_max * (N_max - 1) + N_max * (N_max + 1) ≤ 2 * N_max * N_max := by
        cases N_max with
        | zero => simp
        | succ m => simp only [Nat.add_sub_cancel]; nlinarith
      have hQsq : Q * (Q + 1) + Q * (Q - 1) ≤ 2 * Q * Q := by
        cases Q with
        | zero => simp
        | succ m => simp only [Nat.add_sub_cancel]; nlinarith
      have hRN : (R1 + R2) * 4 * N_max * 20 ≤ (P + S) * N_max := by
        have h1 : 1025 * (R1 + R2) ≤ P + S := by omega
        have h2 : 80 * (R1 + R2) ≤ P + S := by omega
        calc (R1 + R2) * 4 * N_max * 20 = (80 * (R1 + R2)) * N_max := by ring
          _ ≤ (P + S) * N_max := Nat.mul_le_mul_right N_max h2
      have hMain :
          2 * N_max * N_max + 4 * Q * Q + (R1 + R2) * 4 * N_max ≤
          4 * ((Q + 2050 + 2) * (Q + 2050 + 1)) +
          3 * ((Q + P + 2) * (Q + P + 1)) +
          9 * ((Q + S + 2) * (Q + S + 1)) := by
        have hP_pos : 1025 ≤ P := by dsimp only [P, transcriptSqueezeMaxAttempts]; omega
        zify at hN_eq hRN hP_pos ⊢
        have h20 :
            20 * (2 * (N_max : Int) * N_max + 4 * Q * Q + (R1 + R2) * 4 * N_max) ≤
            20 * (4 * ((Q + 2050 + 2) * (Q + 2050 + 1)) +
                  3 * ((Q + P + 2) * (Q + P + 1)) +
                  9 * ((Q + S + 2) * (Q + S + 1))) := by
          nlinarith [sq_nonneg (4 * (P : Int) - 10 * S), sq_nonneg ((P : Int) - S),
            sq_nonneg ((P : Int) - 100), sq_nonneg ((Q : Int))]
        omega
      nlinarith
    rw [hT2050]
    exact_mod_cast hNatIneq
  have hPrim := branch_err_le_budget_ext Pasta.q (by decide) (by decide) pp.shapePrimary Q hkP
  have hSec := branch_err_le_budget_ext Pasta.p (by decide) (by decide) pp.shapeSecondary Q hkS
  have hSec' :
      (Q + 1 : ℝ≥0∞) *
        (((12 * pp.shapeSecondary.numRoundsK + 8 : Nat) : ℝ≥0∞) / ((Pasta.p - 1 : Nat) : ℝ≥0∞) +
          (3 : ℝ≥0∞) / (Pasta.p : ℝ≥0∞) +
          spartanIOPInteractiveError Pasta.p pp.shapeSecondary +
          ((2 * pp.shapeSecondary.numRoundsK + 20 : Nat) : ℝ≥0∞) / (stage4Budget Q : ℝ≥0∞)) ≤
      (Q + 1 : ℝ≥0∞) * rnifsInteractiveError Pasta.p +
      3 * ((Q + 1 : ℝ≥0∞) * spartanInteractiveError Pasta.p pp.shapeSecondary) :=
    le_trans (mul_le_mul_of_nonneg_left le_self_add bot_le)
      (by
        calc (Q + 1 : ℝ≥0∞) * _ ≤ (Q + 1 : ℝ≥0∞) * (rnifsInteractiveError Pasta.p + 3 * spartanInteractiveError Pasta.p pp.shapeSecondary) :=
              mul_le_mul_of_nonneg_left hSec bot_le
          _ = _ := by ring)
  have hPrim' :
      (Q + 1 : ℝ≥0∞) *
        (((12 * pp.shapePrimary.numRoundsK + 8 : Nat) : ℝ≥0∞) / ((Pasta.q - 1 : Nat) : ℝ≥0∞) +
          (3 : ℝ≥0∞) / (Pasta.q : ℝ≥0∞) +
          spartanIOPInteractiveError Pasta.q pp.shapePrimary +
          ((2 * pp.shapePrimary.numRoundsK + 20 : Nat) : ℝ≥0∞) / (stage4Budget Q : ℝ≥0∞)) +
      (Q + 1 : ℝ≥0∞) * ((1 : ℝ≥0∞) / (Pasta.q : ℝ≥0∞)) ≤
      (Q + 1 : ℝ≥0∞) * rnifsInteractiveError Pasta.q +
      3 * ((Q + 1 : ℝ≥0∞) * spartanInteractiveError Pasta.q pp.shapePrimary) := by
    calc _ = (Q + 1 : ℝ≥0∞) *
          (((12 * pp.shapePrimary.numRoundsK + 8 : Nat) : ℝ≥0∞) / ((Pasta.q - 1 : Nat) : ℝ≥0∞) +
            (3 : ℝ≥0∞) / (Pasta.q : ℝ≥0∞) +
            spartanIOPInteractiveError Pasta.q pp.shapePrimary +
            ((2 * pp.shapePrimary.numRoundsK + 20 : Nat) : ℝ≥0∞) / (stage4Budget Q : ℝ≥0∞) +
            (1 : ℝ≥0∞) / (Pasta.q : ℝ≥0∞)) := by ring
      _ ≤ (Q + 1 : ℝ≥0∞) * (rnifsInteractiveError Pasta.q + 3 * spartanInteractiveError Pasta.q pp.shapePrimary) :=
            mul_le_mul_of_nonneg_left hPrim bot_le
      _ = _ := by ring
  unfold compressedSNARKTheorem4ROMError rnifsROMError spartanROMError
  change _ ≤ nifsROMError Pasta.q Q +
    ((Q + 1 : ℝ≥0∞) * rnifsInteractiveError Pasta.q + (Q + 2 : ℝ≥0∞) * squeezeTailBound +
      sha256BirthdayBound (Q + 2 * (1 + transcriptSqueezeMaxAttempts))) +
    3 * ((Q + 1 : ℝ≥0∞) * spartanInteractiveError Pasta.q pp.shapePrimary +
      (Q + spartanRSq pp.shapePrimary + 1 : ℝ≥0∞) * squeezeTailBound +
      sha256BirthdayBound (Q + (spartanRSq pp.shapePrimary + 1) * (1 + transcriptSqueezeMaxAttempts))) +
    3 * (((Q + 1 : ℝ≥0∞) * rnifsInteractiveError Pasta.p + (Q + 2 : ℝ≥0∞) * squeezeTailBound +
      sha256BirthdayBound (Q + 2 * (1 + transcriptSqueezeMaxAttempts))) +
      3 * ((Q + 1 : ℝ≥0∞) * spartanInteractiveError Pasta.p pp.shapeSecondary +
        (Q + spartanRSq pp.shapeSecondary + 1 : ℝ≥0∞) * squeezeTailBound +
        sha256BirthdayBound (Q + (spartanRSq pp.shapeSecondary + 1) * (1 + transcriptSqueezeMaxAttempts))))
  have hDrop :
      nifsROMError Pasta.q Q +
      ((Q + 1 : ℝ≥0∞) * rnifsInteractiveError Pasta.q +
        3 * ((Q + 1 : ℝ≥0∞) * spartanInteractiveError Pasta.q pp.shapePrimary)) +
      ((Q + 1 : ℝ≥0∞) * rnifsInteractiveError Pasta.p +
        3 * ((Q + 1 : ℝ≥0∞) * spartanInteractiveError Pasta.p pp.shapeSecondary)) +
      (4 * sha256BirthdayBound (Q + 2 * (1 + transcriptSqueezeMaxAttempts)) +
        3 * sha256BirthdayBound (Q + (spartanRSq pp.shapePrimary + 1) * (1 + transcriptSqueezeMaxAttempts)) +
        9 * sha256BirthdayBound (Q + (spartanRSq pp.shapeSecondary + 1) * (1 + transcriptSqueezeMaxAttempts))) ≤
      nifsROMError Pasta.q Q +
      ((Q + 1 : ℝ≥0∞) * rnifsInteractiveError Pasta.q + (Q + 2 : ℝ≥0∞) * squeezeTailBound +
        sha256BirthdayBound (Q + 2 * (1 + transcriptSqueezeMaxAttempts))) +
      3 * ((Q + 1 : ℝ≥0∞) * spartanInteractiveError Pasta.q pp.shapePrimary +
        (Q + spartanRSq pp.shapePrimary + 1 : ℝ≥0∞) * squeezeTailBound +
        sha256BirthdayBound (Q + (spartanRSq pp.shapePrimary + 1) * (1 + transcriptSqueezeMaxAttempts))) +
      3 * (((Q + 1 : ℝ≥0∞) * rnifsInteractiveError Pasta.p + (Q + 2 : ℝ≥0∞) * squeezeTailBound +
        sha256BirthdayBound (Q + 2 * (1 + transcriptSqueezeMaxAttempts))) +
        3 * ((Q + 1 : ℝ≥0∞) * spartanInteractiveError Pasta.p pp.shapeSecondary +
          (Q + spartanRSq pp.shapeSecondary + 1 : ℝ≥0∞) * squeezeTailBound +
          sha256BirthdayBound (Q + (spartanRSq pp.shapeSecondary + 1) * (1 + transcriptSqueezeMaxAttempts)))) := by
    have h3 : (1 : ℝ≥0∞) ≤ 3 := by norm_num
    have hS3 : (Q + 1 : ℝ≥0∞) * rnifsInteractiveError Pasta.p +
        3 * ((Q + 1 : ℝ≥0∞) * spartanInteractiveError Pasta.p pp.shapeSecondary) ≤
        3 * ((Q + 1 : ℝ≥0∞) * rnifsInteractiveError Pasta.p +
          3 * ((Q + 1 : ℝ≥0∞) * spartanInteractiveError Pasta.p pp.shapeSecondary)) := by
      calc _ = 1 * ((Q + 1 : ℝ≥0∞) * rnifsInteractiveError Pasta.p +
          3 * ((Q + 1 : ℝ≥0∞) * spartanInteractiveError Pasta.p pp.shapeSecondary)) := (one_mul _).symm
        _ ≤ _ := mul_le_mul_of_nonneg_right h3 bot_le
    calc _ ≤ nifsROMError Pasta.q Q +
            ((Q + 1 : ℝ≥0∞) * rnifsInteractiveError Pasta.q +
              3 * ((Q + 1 : ℝ≥0∞) * spartanInteractiveError Pasta.q pp.shapePrimary)) +
            3 * ((Q + 1 : ℝ≥0∞) * rnifsInteractiveError Pasta.p +
              3 * ((Q + 1 : ℝ≥0∞) * spartanInteractiveError Pasta.p pp.shapeSecondary)) +
            (4 * sha256BirthdayBound (Q + 2 * (1 + transcriptSqueezeMaxAttempts)) +
              3 * sha256BirthdayBound (Q + (spartanRSq pp.shapePrimary + 1) * (1 + transcriptSqueezeMaxAttempts)) +
              9 * sha256BirthdayBound (Q + (spartanRSq pp.shapeSecondary + 1) * (1 + transcriptSqueezeMaxAttempts))) := by
              gcongr
      _ = nifsROMError Pasta.q Q +
            ((Q + 1 : ℝ≥0∞) * rnifsInteractiveError Pasta.q + 0 +
              sha256BirthdayBound (Q + 2 * (1 + transcriptSqueezeMaxAttempts))) +
            3 * ((Q + 1 : ℝ≥0∞) * spartanInteractiveError Pasta.q pp.shapePrimary + 0 +
              sha256BirthdayBound (Q + (spartanRSq pp.shapePrimary + 1) * (1 + transcriptSqueezeMaxAttempts))) +
            3 * (((Q + 1 : ℝ≥0∞) * rnifsInteractiveError Pasta.p + 0 +
              sha256BirthdayBound (Q + 2 * (1 + transcriptSqueezeMaxAttempts))) +
              3 * ((Q + 1 : ℝ≥0∞) * spartanInteractiveError Pasta.p pp.shapeSecondary + 0 +
                sha256BirthdayBound (Q + (spartanRSq pp.shapeSecondary + 1) * (1 + transcriptSqueezeMaxAttempts)))) := by
              ring
      _ ≤ _ := by gcongr <;> exact bot_le
  refine le_trans ?_ hDrop
  calc
    (N_max : ℝ≥0∞) * 125 * squeezeTailBound +
      (((N_max * (N_max - 1) : Nat) : ℝ≥0∞) / (2 * (2 ^ 256 : ℝ≥0∞)) +
       ((N_max * (N_max + 1) : Nat) : ℝ≥0∞) / (2 * (2 ^ 256 : ℝ≥0∞))) +
      (((Q * (Q + 1) : Nat) : ℝ≥0∞) / (2 * (2 ^ 256 : ℝ≥0∞)) +
       ((Q * (Q - 1) : Nat) : ℝ≥0∞) / (2 * (2 ^ 256 : ℝ≥0∞)) +
       ((R1 * 4 * N_max : Nat) : ℝ≥0∞) / (2 * (2 ^ 256 : ℝ≥0∞))) +
      (((Q * (Q + 1) : Nat) : ℝ≥0∞) / (2 * (2 ^ 256 : ℝ≥0∞)) +
       ((Q * (Q - 1) : Nat) : ℝ≥0∞) / (2 * (2 ^ 256 : ℝ≥0∞)) +
       ((R2 * 4 * N_max : Nat) : ℝ≥0∞) / (2 * (2 ^ 256 : ℝ≥0∞))) +
      (Q + 1 : ℝ≥0∞) *
        (((12 * pp.shapePrimary.numRoundsK + 8 : Nat) : ℝ≥0∞) / ((Pasta.q - 1 : Nat) : ℝ≥0∞) +
          (3 : ℝ≥0∞) / (Pasta.q : ℝ≥0∞) +
          spartanIOPInteractiveError Pasta.q pp.shapePrimary +
          ((2 * pp.shapePrimary.numRoundsK + 20 : Nat) : ℝ≥0∞) / (stage4Budget Q : ℝ≥0∞)) +
      (Q + 1 : ℝ≥0∞) *
        (((12 * pp.shapeSecondary.numRoundsK + 8 : Nat) : ℝ≥0∞) / ((Pasta.p - 1 : Nat) : ℝ≥0∞) +
          (3 : ℝ≥0∞) / (Pasta.p : ℝ≥0∞) +
          spartanIOPInteractiveError Pasta.p pp.shapeSecondary +
          ((2 * pp.shapeSecondary.numRoundsK + 20 : Nat) : ℝ≥0∞) / (stage4Budget Q : ℝ≥0∞)) +
      nifsROMError Pasta.q Q
      = nifsROMError Pasta.q Q +
        ((Q + 1 : ℝ≥0∞) *
          (((12 * pp.shapePrimary.numRoundsK + 8 : Nat) : ℝ≥0∞) / ((Pasta.q - 1 : Nat) : ℝ≥0∞) +
            (3 : ℝ≥0∞) / (Pasta.q : ℝ≥0∞) +
            spartanIOPInteractiveError Pasta.q pp.shapePrimary +
            ((2 * pp.shapePrimary.numRoundsK + 20 : Nat) : ℝ≥0∞) / (stage4Budget Q : ℝ≥0∞)) +
          (N_max : ℝ≥0∞) * 125 * squeezeTailBound) +
        (Q + 1 : ℝ≥0∞) *
          (((12 * pp.shapeSecondary.numRoundsK + 8 : Nat) : ℝ≥0∞) / ((Pasta.p - 1 : Nat) : ℝ≥0∞) +
            (3 : ℝ≥0∞) / (Pasta.p : ℝ≥0∞) +
            spartanIOPInteractiveError Pasta.p pp.shapeSecondary +
            ((2 * pp.shapeSecondary.numRoundsK + 20 : Nat) : ℝ≥0∞) / (stage4Budget Q : ℝ≥0∞)) +
        ((((N_max * (N_max - 1) : Nat) : ℝ≥0∞) / (2 * (2 ^ 256 : ℝ≥0∞)) +
          ((N_max * (N_max + 1) : Nat) : ℝ≥0∞) / (2 * (2 ^ 256 : ℝ≥0∞))) +
         (((Q * (Q + 1) : Nat) : ℝ≥0∞) / (2 * (2 ^ 256 : ℝ≥0∞)) +
          ((Q * (Q - 1) : Nat) : ℝ≥0∞) / (2 * (2 ^ 256 : ℝ≥0∞)) +
          ((R1 * 4 * N_max : Nat) : ℝ≥0∞) / (2 * (2 ^ 256 : ℝ≥0∞))) +
         (((Q * (Q + 1) : Nat) : ℝ≥0∞) / (2 * (2 ^ 256 : ℝ≥0∞)) +
          ((Q * (Q - 1) : Nat) : ℝ≥0∞) / (2 * (2 ^ 256 : ℝ≥0∞)) +
          ((R2 * 4 * N_max : Nat) : ℝ≥0∞) / (2 * (2 ^ 256 : ℝ≥0∞)))) := by ring
    _ ≤ nifsROMError Pasta.q Q +
        ((Q + 1 : ℝ≥0∞) *
          (((12 * pp.shapePrimary.numRoundsK + 8 : Nat) : ℝ≥0∞) / ((Pasta.q - 1 : Nat) : ℝ≥0∞) +
            (3 : ℝ≥0∞) / (Pasta.q : ℝ≥0∞) +
            spartanIOPInteractiveError Pasta.q pp.shapePrimary +
            ((2 * pp.shapePrimary.numRoundsK + 20 : Nat) : ℝ≥0∞) / (stage4Budget Q : ℝ≥0∞)) +
          (Q + 1 : ℝ≥0∞) * ((1 : ℝ≥0∞) / (Pasta.q : ℝ≥0∞))) +
        ((Q + 1 : ℝ≥0∞) * rnifsInteractiveError Pasta.p +
          3 * ((Q + 1 : ℝ≥0∞) * spartanInteractiveError Pasta.p pp.shapeSecondary)) +
        (4 * sha256BirthdayBound (Q + 2 * (1 + transcriptSqueezeMaxAttempts)) +
          3 * sha256BirthdayBound (Q + (spartanRSq pp.shapePrimary + 1) * (1 + transcriptSqueezeMaxAttempts)) +
          9 * sha256BirthdayBound (Q + (spartanRSq pp.shapeSecondary + 1) * (1 + transcriptSqueezeMaxAttempts))) := by
          gcongr
    _ ≤ _ := by gcongr

end BellaNova.Nova.Protocol.CompositionInternal
