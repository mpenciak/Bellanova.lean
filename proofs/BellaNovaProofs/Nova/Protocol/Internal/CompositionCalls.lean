module

public import BellaNovaProofs.Nova.Protocol.Internal.CompositionCore

@[expose] public section

namespace BellaNova.Nova.Protocol.CompositionInternal
open BellaNova BellaNova.Nova BellaNova.Nova.Protocol OracleComp OracleSpec
open scoped ENNReal

/-! Helper lemmas live in `CallsAux` to keep the shared `CompositionInternal` namespace clean. -/
namespace CallsAux

/-! ### Generic expected-call combinators for `evalPureRew` -/

section CallsGeneric

variable {arity : Nat} {UserH : Type} (pp : PublicParams arity UserH)
  (detProver : OracleComp NovaROSpec (Nat × Vector VestaFp arity × CompressedSNARK arity))
  (N_max : Nat)

lemma ecP_pure {α : Type} (x : α) :
    Rewinding.expectedCalls (evalPureRew pp detProver N_max (pure x : BoundaryRewindM arity α)) = 0 := by
  rw [evalPureRew_pure, Rewinding.expectedCalls_pure]; simp

lemma ecP_bind_le_pr {α β : Type} (a : BoundaryRewindM arity α) (f : α → BoundaryRewindM arity β)
    (P : α → Prop) (C : ℝ≥0∞)
    (hf : ∀ x, Rewinding.expectedCalls (evalPureRew pp detProver N_max (f x)) ≤
      (open Classical in if P x then C else 0)) :
    Rewinding.expectedCalls (evalPureRew pp detProver N_max (a >>= f)) ≤
      Rewinding.expectedCalls (evalPureRew pp detProver N_max a) +
        Pr{let x ← evalPureRew pp detProver N_max a}[P x.1] * C := by
  classical
  have h := expectedCalls_evalPureRew_bind pp detProver N_max a f
  dsimp only at h
  let : MeasurableSpace (α × Nat) := ⊤
  rw [h]
  gcongr
  rw [prEvent_eq_evalDist_of_discrete]
  calc (∫⁻ p : α × Nat, Rewinding.expectedCalls (evalPureRew pp detProver N_max (f p.1))
        ∂𝒟[evalPureRew pp detProver N_max a])
      ≤ ∫⁻ p : α × Nat, Set.indicator {p : α × Nat | P p.1} (fun _ => C) p
          ∂𝒟[evalPureRew pp detProver N_max a] := by
        refine MeasureTheory.lintegral_mono fun p => ?_
        refine (hf p.1).trans ?_
        by_cases hp : P p.1 <;> simp [Set.indicator, hp]
    _ = _ := by
        rw [MeasureTheory.lintegral_indicator_const MeasurableSet.of_discrete, mul_comm]

lemma ecP_bind_le {α β : Type} (a : BoundaryRewindM arity α) (f : α → BoundaryRewindM arity β)
    (C : ℝ≥0∞) (hf : ∀ x, Rewinding.expectedCalls (evalPureRew pp detProver N_max (f x)) ≤ C) :
    Rewinding.expectedCalls (evalPureRew pp detProver N_max (a >>= f)) ≤
      Rewinding.expectedCalls (evalPureRew pp detProver N_max a) + C := by
  refine (ecP_bind_le_pr pp detProver N_max a f (fun _ => True) C (fun x => by simpa using hf x)).trans ?_
  gcongr
  exact mul_le_of_le_one_left' (prEvent_le_one _)


lemma ecP_bind_pure {α β : Type} (a : BoundaryRewindM arity α) (g : α → β) :
    Rewinding.expectedCalls (evalPureRew pp detProver N_max (a >>= fun x => pure (g x))) =
      Rewinding.expectedCalls (evalPureRew pp detProver N_max a) := by
  refine le_antisymm ((ecP_bind_le pp detProver N_max a _ 0 fun x => by rw [ecP_pure]).trans (by simp)) ?_
  have h := expectedCalls_evalPureRew_bind pp detProver N_max a (fun x => pure (g x))
  dsimp only at h
  rw [h]; exact le_self_add

lemma evalPureRew_bind_pure {α β : Type} (a : BoundaryRewindM arity α) (g : α → β) :
    evalPureRew pp detProver N_max (a >>= fun x => pure (g x)) =
      (fun p : α × Nat => (g p.1, p.2)) <$> evalPureRew pp detProver N_max a := by
  rw [evalPureRew_bind, map_eq_bind_pure_comp]
  congr 1

lemma prP_bind_pure {α β : Type} (a : BoundaryRewindM arity α) (g : α → β) (P : β → Prop) :
    Pr{let x ← evalPureRew pp detProver N_max (a >>= fun x => pure (g x))}[P x.1] =
      Pr{let x ← evalPureRew pp detProver N_max a}[P (g x.1)] := by
  rw [evalPureRew_bind_pure, prEvent_map_eq]

lemma prP_pure {α : Type} (x : α) (P : α → Prop) [Decidable (P x)] :
    Pr{let y ← evalPureRew pp detProver N_max (pure x : BoundaryRewindM arity α)}[P y.1] =
      if P x then 1 else 0 := by
  rw [evalPureRew_pure]; simp


lemma prP_bind_ge {γ δ : Type} (a : BoundaryRewindM arity γ) (f : γ → BoundaryRewindM arity (Option δ))
    (P : γ → Prop)
    (hf : ∀ x, P x → Pr{let y ← evalPureRew pp detProver N_max (f x)}[y.1.isSome] = 1) :
    Pr{let x ← evalPureRew pp detProver N_max a}[P x.1] ≤
      Pr{let y ← evalPureRew pp detProver N_max (a >>= f)}[y.1.isSome] := by
  classical
  let : MeasurableSpace (γ × Nat) := ⊤
  rw [evalPureRew_bind, prEvent_bind_eq_lintegral_of_discrete, prEvent_eq_evalDist_of_discrete]
  rw [← MeasureTheory.lintegral_indicator_one MeasurableSet.of_discrete]
  refine MeasureTheory.lintegral_mono fun p => ?_
  rw [prEvent_map_eq]
  by_cases hp : P p.1
  · rw [Set.indicator_of_mem (show p ∈ {p : γ × Nat | P p.1} from hp), Pi.one_apply]
    exact (hf p.1 hp).ge
  · simp [Set.indicator, hp]

/-- Integral of a view functional over the reference tape. -/
noncomputable def viewInt (F : BoundaryRunView arity → ℝ≥0∞) : ℝ≥0∞ :=
  let : MeasurableSpace (List NovaROAns) := ⊤
  ∫⁻ ω : List NovaROAns,
    (match runView pp detProver ω with
     | none => 0
     | some v0 => F v0)
    ∂𝒟[sampleTape NovaROAns N_max]

lemma viewInt_mono {F G : BoundaryRunView arity → ℝ≥0∞} (h : ∀ v, F v ≤ G v) :
    viewInt pp detProver N_max F ≤ viewInt pp detProver N_max G := by
  unfold viewInt
  refine MeasureTheory.lintegral_mono fun ω => ?_
  cases runView pp detProver ω with
  | none => exact le_rfl
  | some v => exact h v

lemma viewInt_add (F G : BoundaryRunView arity → ℝ≥0∞) :
    viewInt pp detProver N_max (fun v => F v + G v) =
      viewInt pp detProver N_max F + viewInt pp detProver N_max G := by
  unfold viewInt
  dsimp only
  let : MeasurableSpace (List NovaROAns) := ⊤
  rw [← MeasureTheory.lintegral_add_left Measurable.of_discrete]
  refine MeasureTheory.lintegral_congr fun ω => ?_
  cases runView pp detProver ω with
  | none => simp
  | some v => rfl

lemma viewInt_const_mul (m : ℝ≥0∞) (F : BoundaryRunView arity → ℝ≥0∞) :
    viewInt pp detProver N_max (fun v => m * F v) = m * viewInt pp detProver N_max F := by
  unfold viewInt
  dsimp only
  let : MeasurableSpace (List NovaROAns) := ⊤
  rw [← MeasureTheory.lintegral_const_mul _ Measurable.of_discrete]
  refine MeasureTheory.lintegral_congr fun ω => ?_
  cases runView pp detProver ω with
  | none => simp
  | some v => rfl

lemma viewInt_const_le (c : ℝ≥0∞) :
    viewInt pp detProver N_max (fun _ => c) ≤ c := by
  unfold viewInt
  dsimp only
  let : MeasurableSpace (List NovaROAns) := ⊤
  calc (∫⁻ ω : List NovaROAns, (match runView pp detProver ω with | none => 0 | some _ => c)
        ∂𝒟[sampleTape NovaROAns N_max])
      ≤ ∫⁻ _ω : List NovaROAns, c ∂𝒟[sampleTape NovaROAns N_max] := by
        refine MeasureTheory.lintegral_mono fun ω => ?_
        cases runView pp detProver ω with
        | none => exact bot_le
        | some _ => exact le_rfl
    _ = c := by rw [MeasureTheory.lintegral_const, evalDist_apply_univ_eq_one, mul_one]

/-- Integrated expected calls of a rewinding stage. -/
noncomputable abbrev ecInt {α : Type} (c : BoundaryRunView arity → BoundaryRewindM arity α) : ℝ≥0∞ :=
  viewInt pp detProver N_max fun v0 => Rewinding.expectedCalls (evalPureRew pp detProver N_max (c v0))

/-- The weighted `FirstSuccess` cost term controlled by `ack_firstSuccess_cost_le`. -/
noncomputable def ackW {α : Type} (slotOf : BoundaryRunView arity → Nat)
    (ok : Nat → BoundaryRunView arity → Bool)
    (cont : BoundaryRunView arity → BoundaryRewindM arity (Option α)) (B : Nat)
    (v0 : BoundaryRunView arity) : ℝ≥0∞ :=
  if ok (slotOf v0) v0 = true ∧ slotOf v0 < v0.2.2.2.length then
    Pr{let x ← evalPureRew pp detProver N_max (cont v0)}[x.1.isSome] *
      Rewinding.expectedCalls (evalPureRew pp detProver N_max
        (VCVio.Algorithms.FirstSuccess.run
          (stage4RerunAt pp.shapePrimary pp.shapeSecondary
            (v0.2.2.2.take (slotOf v0 + 1)) (ok (slotOf v0)) cont) B))
  else 0

lemma viewInt_ackW_le {α : Type} {Q : Nat}
    (hQ : OracleComp.IsQueryBoundP detProver (fun _ => True) Q)
    (hQG : OracleComp.IsQueryBoundP (detCompressedSNARKROMGame pp detProver) (fun _ => True) N_max)
    {slotOf : BoundaryRunView arity → Nat}
    (hUniq : SlotUniqueAfterProver pp detProver slotOf)
    (ok : Nat → BoundaryRunView arity → Bool)
    (hOk : ∀ b v, ok b v = true → slotOf v = b)
    (cont : BoundaryRunView arity → BoundaryRewindM arity (Option α)) (B : Nat) :
    viewInt pp detProver N_max (ackW pp detProver N_max slotOf ok cont B) ≤
      (Q + 1 : ℝ≥0∞) + ecInt pp detProver N_max cont := by
  have h := ack_firstSuccess_cost_le hQ hQG hUniq ok hOk cont B
  exact h

/-- One ACK rewinding level: a stage that runs `inner` and then at most `m` `FirstSuccess`
loops (reached only on success of the continuation) costs at most
`E(inner) + m * ((Q + 1) + E(inner))`. -/
lemma ecInt_ack_step {α β γ : Type} {Q : Nat}
    (hQ : OracleComp.IsQueryBoundP detProver (fun _ => True) Q)
    (hQG : OracleComp.IsQueryBoundP (detCompressedSNARKROMGame pp detProver) (fun _ => True) N_max)
    {slotOf : BoundaryRunView arity → Nat}
    (hUniq : SlotUniqueAfterProver pp detProver slotOf)
    (ok : Nat → BoundaryRunView arity → Bool)
    (hOk : ∀ b v, ok b v = true → slotOf v = b)
    (cont : BoundaryRunView arity → BoundaryRewindM arity (Option α)) (B : Nat)
    (c : BoundaryRunView arity → BoundaryRewindM arity β)
    (inner : BoundaryRunView arity → BoundaryRewindM arity γ) (m : ℝ≥0∞)
    (hpt : ∀ v0, Rewinding.expectedCalls (evalPureRew pp detProver N_max (c v0)) ≤
      Rewinding.expectedCalls (evalPureRew pp detProver N_max (inner v0)) +
        m * ackW pp detProver N_max slotOf ok cont B v0)
    (hcont : ∀ v, Rewinding.expectedCalls (evalPureRew pp detProver N_max (cont v)) ≤
      Rewinding.expectedCalls (evalPureRew pp detProver N_max (inner v))) :
    ecInt pp detProver N_max c ≤
      ecInt pp detProver N_max inner + m * ((Q + 1 : ℝ≥0∞) + ecInt pp detProver N_max inner) := by
  refine (viewInt_mono pp detProver N_max hpt).trans ?_
  rw [viewInt_add, viewInt_const_mul]
  gcongr
  exact (viewInt_ackW_le pp detProver N_max hQ hQG hUniq ok hOk cont B).trans
    (by gcongr; exact viewInt_mono pp detProver N_max hcont)

end CallsGeneric


/-! ### Pointwise stage cost bounds -/

section StageBounds

variable {arity : Nat} {UserH : Type} (pp : PublicParams arity UserH)
  (detProver : OracleComp NovaROSpec (Nat × Vector VestaFp arity × CompressedSNARK arity))
  (N_max : Nat)

lemma ecP_stage4SolveC_le {F : Type} [FieldModel F] (k : Nat)
    (getSp : DecodedBoundary → DecodedSpartan F)
    (getZ12 : BoundaryProj arity → F × F) (getWUEU : BoundaryProj arity → F × F)
    (B : Nat) (v0 : BoundaryRunView arity) :
    Rewinding.expectedCalls (evalPureRew pp detProver N_max
      (stage4SolveC pp.shapePrimary pp.shapeSecondary k getSp getZ12 getWUEU B v0)) ≤
      Rewinding.expectedCalls (evalPureRew pp detProver N_max
        (pure (stage4SolveBase k getSp getZ12 getWUEU v0) : BoundaryRewindM arity _)) +
      1 * ackW pp detProver N_max (fun v => (getSp v.2.1).cSlot) (fun b v => (getSp v.2.1).cSlot == b)
        (fun v' => pure (stage4SolveBase k getSp getZ12 getWUEU v')) B v0 := by
  rw [ecP_pure, zero_add, one_mul]
  unfold stage4SolveC
  dsimp only
  split_ifs with hG
  · rw [ecP_pure]; exact bot_le
  · cases hb : stage4SolveBase k getSp getZ12 getWUEU v0 with
    | none => rw [ecP_pure]; exact bot_le
    | some o0 =>
        dsimp only
        refine (ecP_bind_le pp detProver N_max _ _ 0 fun x => ?_).trans ?_
        · rcases x with _ | o1
          · rw [ecP_pure]
          · dsimp only; split_ifs <;> rw [ecP_pure]
        · unfold ackW
          dsimp only
          rw [ite_eq_left ⟨by simp, by simpa using hG⟩, hb, evalPureRew_pure]
          simp



/-- Generic pointwise ACK bound: `inner` followed by a continuation whose cost is at most `m`
`FirstSuccess` loops on `cont`, reached only on an event no likelier than `cont` succeeding. -/
lemma ecP_le_of_ackW {α β γ : Type} (inner : BoundaryRewindM arity γ) (f : γ → BoundaryRewindM arity β)
    (slotOf : BoundaryRunView arity → Nat) (ok : Nat → BoundaryRunView arity → Bool)
    (cont : BoundaryRunView arity → BoundaryRewindM arity (Option α)) (B : Nat)
    (v0 : BoundaryRunView arity) (m : ℝ≥0∞) (P : γ → Prop)
    (hcond : ok (slotOf v0) v0 = true ∧ slotOf v0 < v0.2.2.2.length)
    (hPr : Pr{let x ← evalPureRew pp detProver N_max inner}[P x.1] ≤
      Pr{let x ← evalPureRew pp detProver N_max (cont v0)}[x.1.isSome])
    (hf : ∀ x, Rewinding.expectedCalls (evalPureRew pp detProver N_max (f x)) ≤
      (open Classical in if P x then m * Rewinding.expectedCalls (evalPureRew pp detProver N_max
        (VCVio.Algorithms.FirstSuccess.run
          (stage4RerunAt pp.shapePrimary pp.shapeSecondary
            (v0.2.2.2.take (slotOf v0 + 1)) (ok (slotOf v0)) cont) B)) else 0)) :
    Rewinding.expectedCalls (evalPureRew pp detProver N_max (inner >>= f)) ≤
      Rewinding.expectedCalls (evalPureRew pp detProver N_max inner) +
        m * ackW pp detProver N_max slotOf ok cont B v0 := by
  refine (ecP_bind_le_pr pp detProver N_max inner f P _ hf).trans ?_
  unfold ackW
  rw [ite_eq_left hcond]
  gcongr _ + ?_
  rw [mul_left_comm]
  gcongr

lemma ecP_stage4SolveU_succ_le {F : Type} [FieldModel F] (k : Nat)
    (getSp : DecodedBoundary → DecodedSpartan F)
    (getZ12 : BoundaryProj arity → F × F) (getWUEU : BoundaryProj arity → F × F)
    (B rem : Nat) (v0 : BoundaryRunView arity) :
    Rewinding.expectedCalls (evalPureRew pp detProver N_max
      (stage4SolveU pp.shapePrimary pp.shapeSecondary k getSp getZ12 getWUEU B (rem + 1) v0)) ≤
      Rewinding.expectedCalls (evalPureRew pp detProver N_max
        (stage4SolveU pp.shapePrimary pp.shapeSecondary k getSp getZ12 getWUEU B rem v0)) +
      2 * ackW pp detProver N_max (fun v => (getSp v.2.1).uSlots.getD (k - 1 - rem) 0)
        (fun b v => decide (k - 1 - rem < (getSp v.2.1).uSlots.length) &&
          (getSp v.2.1).uSlots.getD (k - 1 - rem) 0 == b)
        (stage4SolveU pp.shapePrimary pp.shapeSecondary k getSp getZ12 getWUEU B rem) B v0 := by
  rw [stage4SolveU]
  dsimp only
  split_ifs with hG
  · rw [ecP_pure]; exact bot_le
  · simp only [Bool.not_eq_true', Bool.and_eq_false_iff, decide_eq_false_iff_not, not_lt] at hG
    refine ecP_le_of_ackW pp detProver N_max _ _ _ _ _ B v0 2 (fun x => x.isSome = true)
      ⟨by simp; omega, by omega⟩ le_rfl fun x => ?_
    rcases x with _ | o0
    · rw [ecP_pure]; exact bot_le
    · simp only [Option.isSome_some, ↓reduceIte]
      refine (ecP_bind_le pp detProver N_max _ _ _ fun y => ?_).trans (le_of_eq (two_mul _).symm)
      rcases y with _ | o1
      · rw [ecP_pure]; exact bot_le
      · dsimp only
        split_ifs
        · rw [ecP_pure]; exact bot_le
        · refine (ecP_bind_le pp detProver N_max _ _ 0 fun z => ?_).trans (add_zero _).le
          rcases z with _ | o2
          · rw [ecP_pure]
          · dsimp only; split_ifs <;> rw [ecP_pure]

lemma ecP_stage4SolveU_succ_eq_zero {F : Type} [FieldModel F] (k : Nat)
    (getSp : DecodedBoundary → DecodedSpartan F)
    (getZ12 : BoundaryProj arity → F × F) (getWUEU : BoundaryProj arity → F × F)
    (B rem : Nat) (hrem : k ≤ rem) (v0 : BoundaryRunView arity) :
    Rewinding.expectedCalls (evalPureRew pp detProver N_max
      (stage4SolveU pp.shapePrimary pp.shapeSecondary k getSp getZ12 getWUEU B (rem + 1) v0)) = 0 := by
  rw [stage4SolveU]
  dsimp only
  rw [ite_eq_left (by simp; omega), ecP_pure]

lemma ecP_stage4SolveW_le {F : Type} [FieldModel F] (k : Nat)
    (getSp : DecodedBoundary → DecodedSpartan F)
    (getZ12 : BoundaryProj arity → F × F) (getWUEU : BoundaryProj arity → F × F)
    (B : Nat) (v0 : BoundaryRunView arity) :
    Rewinding.expectedCalls (evalPureRew pp detProver N_max
      (stage4SolveW pp.shapePrimary pp.shapeSecondary k getSp getZ12 getWUEU B v0)) ≤
      Rewinding.expectedCalls (evalPureRew pp detProver N_max
        (stage4SolveU pp.shapePrimary pp.shapeSecondary k getSp getZ12 getWUEU B k v0)) +
      1 * ackW pp detProver N_max (fun v => (getSp v.2.1).wSlot) (fun b v => (getSp v.2.1).wSlot == b)
        (stage4SolveU pp.shapePrimary pp.shapeSecondary k getSp getZ12 getWUEU B k) B v0 := by
  unfold stage4SolveW
  dsimp only
  split_ifs with hG
  · rw [ecP_pure]; exact bot_le
  · simp at hG
    refine ecP_le_of_ackW pp detProver N_max _ _ _ _ _ B v0 1 (fun x => x.isSome = true)
      ⟨by simp, hG.1⟩ le_rfl fun x => ?_
    rcases x with _ | o0
    · rw [ecP_pure]; exact bot_le
    · simp only [Option.isSome_some, ↓reduceIte, one_mul]
      split_ifs
      · rw [ecP_pure]; exact bot_le
      · refine (ecP_bind_le pp detProver N_max _ _ 0 fun z => ?_).trans (add_zero _).le
        rcases z with _ | o1
        · rw [ecP_pure]
        · dsimp only; split_ifs <;> rw [ecP_pure]

lemma ecP_stage4SolveAlpha_le {F : Type} [FieldModel F] (k : Nat)
    (getSp : DecodedBoundary → DecodedSpartan F)
    (getZ12 : BoundaryProj arity → F × F) (getWUEU : BoundaryProj arity → F × F)
    (B : Nat) (v0 : BoundaryRunView arity) :
    Rewinding.expectedCalls (evalPureRew pp detProver N_max
      (stage4SolveAlpha pp.shapePrimary pp.shapeSecondary k getSp getZ12 getWUEU B v0)) ≤
      Rewinding.expectedCalls (evalPureRew pp detProver N_max
        (stage4SolveW pp.shapePrimary pp.shapeSecondary k getSp getZ12 getWUEU B v0)) +
      1 * ackW pp detProver N_max (fun v => (getSp v.2.1).alphaSlot)
        (fun b v => (getSp v.2.1).alphaSlot == b)
        (fun v' => do
          match ← stage4SolveW pp.shapePrimary pp.shapeSecondary k getSp getZ12 getWUEU B v' with
          | none => pure none
          | some out1 => pure (some ((getSp v'.2.1).alpha, out1))) B v0 := by
  unfold stage4SolveAlpha
  dsimp only
  split_ifs with hG
  · rw [ecP_pure]; exact bot_le
  · simp at hG
    refine ecP_le_of_ackW pp detProver N_max _ _ _ _ _ B v0 1 (fun x => x.isSome = true)
      ⟨by simp, hG⟩ ?_ fun x => ?_
    · refine prP_bind_ge pp detProver N_max _ _ (fun x => Option.isSome x = true) fun x hx => ?_
      rcases x with _ | o
      · simp at hx
      · simp [evalPureRew_pure]
    · rcases x with _ | o0
      · rw [ecP_pure]; exact bot_le
      · simp only [Option.isSome_some, ↓reduceIte, one_mul]
        rcases o0 with d | ⟨a0, r0⟩ | ⟨w, rw, e, re⟩
        · rw [ecP_pure]; exact bot_le
        · refine (ecP_bind_le pp detProver N_max _ _ 0 fun z => ?_).trans (add_zero _).le
          split <;> (try split_ifs) <;> rw [ecP_pure]
        · rw [ecP_pure]; exact bot_le

lemma ecP_spartanStage4DoubleCheck_le {F : Type} [FieldModel F] (shape : R1CSShape F) (u : F)
    (x : Array F) (B : Nat)
    (ext1 : RelaxedR1CSWitness F ⊕ (Option (Fin shape.ipaKeySize) ⊕ Unit → F))
    (attempt2 : BoundaryRewindM arity
      (Option (RelaxedR1CSWitness F ⊕ (Option (Fin shape.ipaKeySize) ⊕ Unit → F)))) :
    Rewinding.expectedCalls (evalPureRew pp detProver N_max
      (spartanStage4DoubleCheck shape u x B ext1 attempt2)) ≤
      Rewinding.expectedCalls (evalPureRew pp detProver N_max
        (VCVio.Algorithms.FirstSuccess.run attempt2 B)) := by
  unfold spartanStage4DoubleCheck
  rcases ext1 with W1 | coeffs
  · dsimp only
    split_ifs
    · rw [ecP_pure]; exact bot_le
    · refine (ecP_bind_le pp detProver N_max _ _ 0 fun z => ?_).trans (add_zero _).le
      split <;> (try split_ifs) <;> rw [ecP_pure]
  · dsimp only; rw [ecP_pure]; exact bot_le

lemma ecP_spartanStage4ExtractRun_le {F : Type} [FieldModel F] (shape : R1CSShape F)
    (getSp : DecodedBoundary → DecodedSpartan F)
    (getZ12 : BoundaryProj arity → F × F)
    (getUX : BoundaryProj arity → DecodedBoundary → F × Array F)
    (getWUEU : BoundaryProj arity → F × F)
    (B : Nat) (v0 : BoundaryRunView arity) :
    Rewinding.expectedCalls (evalPureRew pp detProver N_max
      (spartanStage4ExtractRun pp.shapePrimary pp.shapeSecondary shape getSp getZ12 getUX getWUEU B v0)) ≤
      Rewinding.expectedCalls (evalPureRew pp detProver N_max
        (stage4SolveAlpha pp.shapePrimary pp.shapeSecondary shape.numRoundsK getSp getZ12 getWUEU B v0)) +
      1 * ackW pp detProver N_max (fun v => (getSp v.2.1).tauSlot)
        (fun b v => (getSp v.2.1).tauSlot == b)
        (fun v' => do
          match ← stage4SolveAlpha pp.shapePrimary pp.shapeSecondary shape.numRoundsK getSp getZ12
              getWUEU B v' with
          | none => pure none
          | some out2 => pure (spartanStage4OutToSum shape out2)) B v0 := by
  unfold spartanStage4ExtractRun
  dsimp only
  split_ifs with hG
  · rw [ecP_pure]; exact bot_le
  · simp at hG
    refine ecP_le_of_ackW pp detProver N_max _ _ _ _ _ B v0 1
      (fun x => Option.isSome (Option.bind x (spartanStage4OutToSum shape)) = true)
      ⟨by simp, hG⟩ ?_ fun x => ?_
    · refine prP_bind_ge pp detProver N_max _ _
        (fun x => Option.isSome (Option.bind x (spartanStage4OutToSum shape)) = true) fun x hx => ?_
      rcases x with _ | o
      · simp at hx
      · simp only [Option.bind_some] at hx
        simp [evalPureRew_pure, hx]
    · rcases x with _ | out1
      · rw [ecP_pure]; exact bot_le
      · dsimp only
        cases hs : spartanStage4OutToSum shape out1 with
        | none => simp only [Option.bind_some, hs]; rw [ecP_pure]; simp
        | some ext1 =>
            simp only [Option.bind_some, hs, Option.isSome_some, ↓reduceIte, one_mul]
            refine (ecP_spartanStage4DoubleCheck_le pp detProver N_max shape _ _ B ext1 _).trans
              (le_of_eq ?_)
            congr 4
            funext v'
            congr 1
            funext y
            cases y <;> rfl

lemma ecP_fork3Sha256Ack_le {F W DLR : Type} [BEq F]
    (getSlot : DecodedBoundary → Nat) (getChal : DecodedBoundary → F)
    (inner : BoundaryRunView arity → BoundaryRewindM arity (Option (W ⊕ DLR)))
    (B : Nat) (v0 : BoundaryRunView arity) :
    Rewinding.expectedCalls (evalPureRew pp detProver N_max
      (fork3Sha256Ack pp.shapePrimary pp.shapeSecondary getSlot getChal inner B v0)) ≤
      Rewinding.expectedCalls (evalPureRew pp detProver N_max (inner v0)) +
      2 * ackW pp detProver N_max (fun v => getSlot v.2.1) (fun b v => getSlot v.2.1 == b)
        (fun v' => do
          match ← inner v' with
          | none => pure none
          | some out => pure (some (v', out))) B v0 := by
  unfold fork3Sha256Ack
  dsimp only
  split_ifs with hG
  · rw [ecP_pure]; exact bot_le
  · simp at hG
    refine ecP_le_of_ackW pp detProver N_max _ _ _ _ _ B v0 2 (fun x => Option.isSome x = true)
      ⟨by simp, hG⟩ ?_ fun x => ?_
    · refine prP_bind_ge pp detProver N_max _ _ (fun x => Option.isSome x = true) fun x hx => ?_
      rcases x with _ | o
      · simp at hx
      · simp [evalPureRew_pure]
    · rcases x with _ | o0
      · rw [ecP_pure]; exact bot_le
      · simp only [Option.isSome_some, ↓reduceIte]
        rcases o0 with w0 | dlr
        · dsimp only
          refine (ecP_bind_le pp detProver N_max _ _ _ fun y => ?_).trans (le_of_eq (two_mul _).symm)
          rcases y with _ | ⟨v1, w1 | dlr1⟩
          · rw [ecP_pure]; exact bot_le
          · dsimp only
            split_ifs
            · rw [ecP_pure]; exact bot_le
            · refine (ecP_bind_le pp detProver N_max _ _ 0 fun z => ?_).trans (add_zero _).le
              split <;> (try split_ifs) <;> rw [ecP_pure]
          · rw [ecP_pure]; exact bot_le
        · dsimp only; rw [ecP_pure]; exact bot_le

lemma ecP_extractPallasWitness_le (B : Nat) (v0 : BoundaryRunView arity) :
    Rewinding.expectedCalls (evalPureRew pp detProver N_max
      (extractPallasWitness pp.shapePrimary pp.shapeSecondary B v0)) ≤
      Rewinding.expectedCalls (evalPureRew pp detProver N_max
        (fork3Sha256Ack pp.shapePrimary pp.shapeSecondary (fun d => d.rn1Slot) (fun d => d.rho1)
          (spartanStage4ExtractRun pp.shapePrimary pp.shapeSecondary pp.shapePrimary
            (fun d => d.sp1)
            (fun p => (p.2.2.snarkPrimary.ipaProof.z1, p.2.2.snarkPrimary.ipaProof.z2))
            primStarUX
            (fun p => (p.2.2.snarkPrimary.wU, p.2.2.snarkPrimary.eU)) B) B v0)) := by
  unfold extractPallasWitness
  refine (ecP_bind_le pp detProver N_max _ _ 0 fun z => ?_).trans (add_zero _).le
  rcases z with _ | (⟨⟨r0, w0⟩, ⟨r1, w1⟩, ⟨r2, w2⟩⟩ | dlr) <;> dsimp only <;> (try split) <;>
    rw [ecP_pure]

lemma ecP_extractRN2_le (B : Nat) (v0 : BoundaryRunView arity) :
    Rewinding.expectedCalls (evalPureRew pp detProver N_max
      (extractRN2 pp.shapePrimary pp.shapeSecondary B v0)) ≤
      Rewinding.expectedCalls (evalPureRew pp detProver N_max
        (fork3Sha256Ack pp.shapePrimary pp.shapeSecondary (fun d => d.rn2Slot) (fun d => d.rho2)
          (spartanStage4ExtractRun pp.shapePrimary pp.shapeSecondary pp.shapeSecondary
            (fun d => d.sp2)
            (fun p => (p.2.2.snarkSecondary.ipaProof.z1, p.2.2.snarkSecondary.ipaProof.z2))
            secStarUX
            (fun p => (p.2.2.snarkSecondary.wU, p.2.2.snarkSecondary.eU)) B) B v0)) := by
  unfold extractRN2
  refine (ecP_bind_le pp detProver N_max _ _ 0 fun z => ?_).trans (add_zero _).le
  rcases z with _ | (⟨⟨r0, w0⟩, ⟨r1, w1⟩, ⟨r2, w2⟩⟩ | dlr) <;> dsimp only <;> (try split) <;>
    rw [ecP_pure]

end StageBounds

/-! ### Integrated stage bounds -/

lemma ack_arith {a b q m : ℝ≥0∞} (h : a ≤ b + m * (q + b)) : a + q ≤ (1 + m) * (b + q) :=
  calc a + q ≤ b + m * (q + b) + q := by gcongr
    _ = (1 + m) * (b + q) := by ring

/-! ### `extractVestaWitness`: one-round weighted collection -/

/-- The NIFS-bin of a sampled oracle answer. -/
def nifsBin (a : NovaROAns) : Fin (2 ^ nifsChallBits) :=
  ⟨a.2.2.toNat % 2 ^ nifsChallBits, Nat.mod_lt _ (Nat.two_pow_pos nifsChallBits)⟩

/-- The child computation of `extractVestaWitness`, in `stage4RerunAt` form. -/
def vestaChild {arity : Nat} (shapePrim : R1CSShape VestaFp) (shapeSec : R1CSShape PallasFp)
    (B : Nat) (pref : List NovaROAns) (b : Nat) (c : Fin (2 ^ nifsChallBits)) :
    BoundaryRewindM arity (Option (BoundaryRunView arity ×
      (RelaxedR1CSWitness PallasFp ⊕ (Option (Fin shapeSec.ipaKeySize) ⊕ Unit → PallasFp)))) :=
  OracleComp.liftComp (sampleVestaNIFSAns c)
      (unifSpec + SeededRerunSpec NovaROAns (BoundaryProj arity)) >>= fun a' =>
    stage4RerunAt shapePrim shapeSec (pref ++ [a']) (fun v' => v'.2.1.nifsSlot == b)
      (fun v' => extractRN2 shapePrim shapeSec B v' >>= fun o => pure (o.map fun out => (v', out)))

lemma lintegral_sampleTape_split_cons {N_max : Nat} (j : Nat) (hj : j < N_max)
    (f : List NovaROAns → ℝ≥0∞) :
    let : MeasurableSpace (List NovaROAns) := ⊤
    let : MeasurableSpace NovaROAns := ⊤
    (∫⁻ ω : List NovaROAns, f ω ∂𝒟[sampleTape NovaROAns N_max]) =
      ∫⁻ pref : List NovaROAns, (∫⁻ a : NovaROAns, (∫⁻ tail : List NovaROAns, f (pref ++ a :: tail)
        ∂𝒟[sampleTape NovaROAns (N_max - (j + 1))]) ∂𝒟[($ᵗ NovaROAns : ProbComp NovaROAns)])
        ∂𝒟[sampleTape NovaROAns j] := by
  dsimp only
  let : MeasurableSpace (List NovaROAns) := ⊤
  let : MeasurableSpace NovaROAns := ⊤
  rw [lintegral_sampleTape_split j hj.le]
  refine MeasureTheory.lintegral_congr fun pref => ?_
  have hn : N_max - j = (N_max - (j + 1)) + 1 := by omega
  rw [hn]
  dsimp only [sampleTape]
  rw [lintegral_evalDist_bind_of_discrete _ _ Measurable.of_discrete]
  refine MeasureTheory.lintegral_congr fun a => ?_
  rw [lintegral_evalDist_bind_of_discrete _ _ Measurable.of_discrete]
  refine MeasureTheory.lintegral_congr fun tail => ?_
  simp [evalDist_pure]

lemma nifsBin_of_mem_support {c : Fin (2 ^ nifsChallBits)} {a : NovaROAns}
    (ha : a ∈ support (sampleVestaNIFSAns c)) : nifsBin a = c := by
  simp only [sampleVestaNIFSAns, mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at ha
  obtain ⟨k, -, d, -, fp, -, rfl⟩ := ha
  have hN : 0 < 2 ^ nifsChallBits := Nat.two_pow_pos _
  have hk_lt : k.val < truncFiberSize Pasta.q (2 ^ nifsChallBits) c := by
    have h1 := k.isLt
    have h2 : 0 < truncFiberSize Pasta.q (2 ^ nifsChallBits) c := by simp [truncFiberSize]
    omega
  have hk_le : k.val ≤ (Pasta.q - 1 - c.val) / 2 ^ nifsChallBits := by
    simp only [truncFiberSize] at hk_lt; omega
  have hmul : k.val * 2 ^ nifsChallBits ≤ Pasta.q - 1 - c.val := (Nat.le_div_iff_mul_le hN).mp hk_le
  have hcq : c.val < Pasta.q := lt_trans c.isLt (by decide)
  have hlt : c.val + k.val * 2 ^ nifsChallBits < Pasta.q := by omega
  ext
  simp only [nifsBin]
  rw [show VestaFp.toNat ((c.val + k.val * 2 ^ nifsChallBits : Nat) : VestaFp) =
      c.val + k.val * 2 ^ nifsChallBits from FieldModel.toNat_natCast_of_lt (F := VestaFp) hlt]
  rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt c.isLt]

/-- Fiber weight of a NIFS bin under the uniform oracle answer. -/
noncomputable def nifsW (c : Fin (2 ^ nifsChallBits)) : ℝ≥0∞ :=
  (truncFiberSize Pasta.q (2 ^ nifsChallBits) c : ℝ≥0∞) / (Pasta.q : ℝ≥0∞)

lemma ennreal_natDiv_le_natDiv {a b c d : Nat} (hb : 0 < b) (hd : 0 < d) (h : a * d ≤ c * b) :
    (a : ℝ≥0∞) / b ≤ (c : ℝ≥0∞) / d := by
  have hb0 : (b : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr hb.ne'
  have hd0 : (d : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr hd.ne'
  calc (a : ℝ≥0∞) / b = (a * d) / (b * d) :=
        (ENNReal.mul_div_mul_right _ _ hd0 (ENNReal.natCast_ne_top d)).symm
    _ ≤ (c * b) / (b * d) := ENNReal.div_le_div_right (by exact_mod_cast h) _
    _ = (c * b) / (d * b) := by rw [mul_comm (b : ℝ≥0∞)]
    _ = c / d := ENNReal.mul_div_mul_right _ _ hb0 (ENNReal.natCast_ne_top b)

lemma nifsChall_mul_le_q : 101 * 2 ^ nifsChallBits ≤ Pasta.q := by decide

lemma nifsW_le_mul (c : Fin (2 ^ nifsChallBits)) :
    nifsW c ≤ ((101 : ℝ≥0∞) / 100) / ((2 ^ nifsChallBits : Nat) : ℝ≥0∞) := by
  have hN : 0 < 2 ^ nifsChallBits := Nat.two_pow_pos _
  have hq : 2 ^ nifsChallBits < Pasta.q := by decide
  have hR : ((101 : ℝ≥0∞) / 100) / ((2 ^ nifsChallBits : Nat) : ℝ≥0∞) =
      ((101 : Nat) : ℝ≥0∞) / ((100 * 2 ^ nifsChallBits : Nat) : ℝ≥0∞) := by
    rw [div_eq_mul_inv, div_eq_mul_inv, div_eq_mul_inv, mul_assoc, Nat.cast_mul,
      ENNReal.mul_inv (Or.inl (by norm_num)) (Or.inl (by norm_num))]
    norm_num
  rw [hR, nifsW]
  refine ennreal_natDiv_le_natDiv (by decide) (by positivity) ?_
  have hb := (truncFiberSize_bounds hq hN c).2.2
  have h1 : truncFiberSize Pasta.q (2 ^ nifsChallBits) c * 2 ^ nifsChallBits ≤
      Pasta.q + 2 ^ nifsChallBits := by
    have h2 := Nat.mul_le_mul_right (2 ^ nifsChallBits) hb
    have h3 := Nat.div_mul_le_self Pasta.q (2 ^ nifsChallBits)
    rw [Nat.add_mul, Nat.one_mul] at h2
    omega
  have h4 := nifsChall_mul_le_q
  rw [show truncFiberSize Pasta.q (2 ^ nifsChallBits) c * (100 * 2 ^ nifsChallBits) =
    100 * (truncFiberSize Pasta.q (2 ^ nifsChallBits) c * 2 ^ nifsChallBits) by ring]
  omega

lemma inv_le_mul_nifsW (c : Fin (2 ^ nifsChallBits)) :
    1 / ((2 ^ nifsChallBits : Nat) : ℝ≥0∞) ≤ ((101 : ℝ≥0∞) / 100) * nifsW c := by
  have hN : 0 < 2 ^ nifsChallBits := Nat.two_pow_pos _
  have hq : 2 ^ nifsChallBits < Pasta.q := by decide
  have hR : ((101 : ℝ≥0∞) / 100) * nifsW c =
      ((101 * truncFiberSize Pasta.q (2 ^ nifsChallBits) c : Nat) : ℝ≥0∞) /
        ((100 * Pasta.q : Nat) : ℝ≥0∞) := by
    rw [nifsW, Nat.cast_mul, Nat.cast_mul, ENNReal.mul_div_mul_comm (Or.inl (by norm_num))
      (Or.inl (by norm_num))]
    norm_num
  rw [hR, show (1 : ℝ≥0∞) = ((1 : Nat) : ℝ≥0∞) by norm_num]
  refine ennreal_natDiv_le_natDiv hN (by decide) ?_
  have hb := (truncFiberSize_bounds hq hN c).2.1
  have h1 : Pasta.q ≤ truncFiberSize Pasta.q (2 ^ nifsChallBits) c * 2 ^ nifsChallBits +
      2 ^ nifsChallBits := by
    have h2 := Nat.mul_le_mul_right (2 ^ nifsChallBits) hb
    have h3 := Nat.div_add_mod Pasta.q (2 ^ nifsChallBits)
    have h5 := Nat.mod_lt Pasta.q hN
    rw [Nat.mul_comm (2 ^ nifsChallBits)] at h3
    omega
  have h4 := nifsChall_mul_le_q
  rw [show 101 * truncFiberSize Pasta.q (2 ^ nifsChallBits) c * 2 ^ nifsChallBits =
    101 * (truncFiberSize Pasta.q (2 ^ nifsChallBits) c * 2 ^ nifsChallBits) by ring]
  omega

section VestaPointwise

variable {arity : Nat} {UserH : Type} (pp : PublicParams arity UserH)
  (detProver : OracleComp NovaROSpec (Nat × Vector VestaFp arity × CompressedSNARK arity))
  (N_max : Nat)

/-- Success integrand of a `vestaChild` rerun with answer `a` at the NIFS slot. -/
noncomputable def vIP (B : Nat) (pref : List NovaROAns) (j : Nat) (a : NovaROAns) : ℝ≥0∞ :=
  let : MeasurableSpace (List NovaROAns) := ⊤
  ∫⁻ tail : List NovaROAns,
    (match runView pp detProver (pref ++ a :: tail) with
     | none => 0
     | some v' => if (v'.2.1.nifsSlot == j) = true then
         Pr{let x ← evalPureRew pp detProver N_max (extractRN2 pp.shapePrimary pp.shapeSecondary B v')}[x.1.isSome] else 0)
    ∂𝒟[sampleTape NovaROAns (N_max - (j + 1))]

/-- Cost integrand of a `vestaChild` rerun with answer `a` at the NIFS slot. -/
noncomputable def vIE (B : Nat) (pref : List NovaROAns) (j : Nat) (a : NovaROAns) : ℝ≥0∞ :=
  let : MeasurableSpace (List NovaROAns) := ⊤
  ∫⁻ tail : List NovaROAns,
    (match runView pp detProver (pref ++ a :: tail) with
     | none => 0
     | some v' => if (v'.2.1.nifsSlot == j) = true then
         Rewinding.expectedCalls (evalPureRew pp detProver N_max
           (extractRN2 pp.shapePrimary pp.shapeSecondary B v'))
         else 0)
    ∂𝒟[sampleTape NovaROAns (N_max - (j + 1))]

lemma vestaChild_pr
    (hQG : OracleComp.IsQueryBoundP (detCompressedSNARKROMGame pp detProver) (fun _ => True) N_max)
    (B : Nat) (pref : List NovaROAns) (j : Nat) (c : Fin (2 ^ nifsChallBits))
    (hlen : pref.length = j) (hj : j < N_max) :
    let : MeasurableSpace NovaROAns := ⊤
    Pr{let x ← evalPureRew pp detProver N_max (vestaChild (arity := arity) pp.shapePrimary pp.shapeSecondary B pref j c)}[x.1.isSome] =
      ∫⁻ a : NovaROAns, vIP pp detProver N_max B pref j a ∂𝒟[sampleVestaNIFSAns c] := by
  dsimp only
  let : MeasurableSpace NovaROAns := ⊤
  let : MeasurableSpace (List NovaROAns) := ⊤
  unfold vestaChild
  rw [evalPureRew_bind, evalPureRew_liftComp, bind_map_left, prEvent_bind_eq_lintegral_of_discrete]
  refine MeasureTheory.lintegral_congr fun a => ?_
  rw [prEvent_map_eq]
  have hTr := evalPureRew_stage4RerunAt pp detProver hQG (pref := pref ++ [a]) (s := j + 1)
    (by simp [hlen]) (by omega) (fun v' => v'.2.1.nifsSlot == j)
    (fun v' => extractRN2 pp.shapePrimary pp.shapeSecondary B v' >>= fun o =>
      pure (o.map fun out => (v', out)))
  rw [prEvent_congr hTr, prEvent_bind_eq_lintegral_of_discrete]
  unfold vIP
  refine MeasureTheory.lintegral_congr fun tail => ?_
  rw [List.append_assoc, List.singleton_append]
  cases runView pp detProver (pref ++ a :: tail) with
  | none => simp
  | some v' =>
      dsimp only
      split_ifs
      · rw [prEvent_map_eq]
        exact (prP_bind_pure pp detProver N_max _ (fun o => Option.map (fun out => (v', out)) o)
          (fun o => Option.isSome o = true)).trans (by simp)
      · simp

lemma vestaChild_ec
    (hQG : OracleComp.IsQueryBoundP (detCompressedSNARKROMGame pp detProver) (fun _ => True) N_max)
    (B : Nat) (pref : List NovaROAns) (j : Nat) (c : Fin (2 ^ nifsChallBits))
    (hlen : pref.length = j) (hj : j < N_max) :
    let : MeasurableSpace NovaROAns := ⊤
    Rewinding.expectedCalls (evalPureRew pp detProver N_max
      (vestaChild pp.shapePrimary pp.shapeSecondary B pref j c : BoundaryRewindM arity _)) =
      ∫⁻ a : NovaROAns, (1 + vIE pp detProver N_max B pref j a) ∂𝒟[sampleVestaNIFSAns c] := by
  dsimp only
  let : MeasurableSpace NovaROAns := ⊤
  let : MeasurableSpace (List NovaROAns) := ⊤
  unfold vestaChild
  rw [evalPureRew_bind, evalPureRew_liftComp, bind_map_left, Rewinding.expectedCalls_bind]
  refine MeasureTheory.lintegral_congr fun a => ?_
  have hz : (fun q : Option (BoundaryRunView arity ×
      (RelaxedR1CSWitness PallasFp ⊕ (Option (Fin pp.shapeSecondary.ipaKeySize) ⊕ Unit → PallasFp))) × Nat =>
        (q.1, (a, 0).2 + q.2)) = fun q => (q.1, q.2 + 0) := by
    funext q; simp
  dsimp only at hz ⊢
  rw [hz, expectedCalls_map_add_const, Nat.cast_zero, add_zero]
  have hTr := evalPureRew_stage4RerunAt pp detProver hQG (pref := pref ++ [a]) (s := j + 1)
    (by simp [hlen]) (by omega) (fun v' => v'.2.1.nifsSlot == j)
    (fun v' => extractRN2 pp.shapePrimary pp.shapeSecondary B v' >>= fun o =>
      pure (o.map fun out => (v', out)))
  rw [expectedCalls_congr hTr, Rewinding.expectedCalls_bind]
  unfold vIE
  dsimp only
  have h1 : (1 : ℝ≥0∞) = ∫⁻ _tail : List NovaROAns, 1 ∂𝒟[sampleTape NovaROAns (N_max - (j + 1))] := by
    rw [MeasureTheory.lintegral_const, evalDist_apply_univ_eq_one, mul_one]
  conv_rhs => lhs; rw [h1]
  rw [← MeasureTheory.lintegral_add_left measurable_const]
  refine MeasureTheory.lintegral_congr fun tail => ?_
  rw [List.append_assoc, List.singleton_append]
  cases runView pp detProver (pref ++ a :: tail) with
  | none => simp
  | some v' =>
      dsimp only
      split_ifs
      · rw [expectedCalls_map_add_const, ecP_bind_pure, Nat.cast_one, add_comm]
      · simp

/-- Expected cost of the `extractVestaWitness` collection step for a given reference view. -/
noncomputable def vestaG (B : Nat) (v0 : BoundaryRunView arity) : ℝ≥0∞ :=
  if v0.2.1.nifsSlot < v0.2.2.2.length then
    Pr{let x ← evalPureRew pp detProver N_max (extractRN2 pp.shapePrimary pp.shapeSecondary B v0)}[x.1.isSome] *
    Rewinding.expectedCalls (evalPureRew pp detProver N_max
      (Rewinding.collectChildren
        (fun m => liftM (@OracleSpec.query _
          (unifSpec + SeededRerunSpec NovaROAns (BoundaryProj arity)) (Sum.inl m)))
        (vestaChild pp.shapePrimary pp.shapeSecondary B (v0.2.2.2.take v0.2.1.nifsSlot)
          v0.2.1.nifsSlot)
        2 ((List.finRange (2 ^ nifsChallBits)).erase (nifsBin (v0.2.2.2.getD v0.2.1.nifsSlot default)))))
  else 0

/-- Expected cost of collecting two extra NIFS children around bin `c0`. -/
noncomputable def collV (B : Nat) (pref : List NovaROAns) (j : Nat) (c0 : Fin (2 ^ nifsChallBits)) :
    ℝ≥0∞ :=
  Rewinding.expectedCalls (evalPureRew pp detProver N_max
    (Rewinding.collectChildren
      (fun m => liftM (@OracleSpec.query _
        (unifSpec + SeededRerunSpec NovaROAns (BoundaryProj arity)) (Sum.inl m)))
      (vestaChild pp.shapePrimary pp.shapeSecondary B pref j) 2
      ((List.finRange (2 ^ nifsChallBits)).erase c0)))

/-- Indicator that some continuation of `pref` hits the NIFS slot `j`. -/
noncomputable def nifsHit (pref : List NovaROAns) (j : Nat) : ℝ≥0∞ :=
  open Classical in
  if ∃ tail v, runView pp detProver (pref ++ tail) = some v ∧ v.2.1.nifsSlot = j then 1 else 0

lemma vesta_perPref_le
    (hQG : OracleComp.IsQueryBoundP (detCompressedSNARKROMGame pp detProver) (fun _ => True) N_max)
    (B : Nat) (pref : List NovaROAns) (j : Nat) (hlen : pref.length = j) (hj : j < N_max) :
    let : MeasurableSpace NovaROAns := ⊤
    (∫⁻ a : NovaROAns, vIP pp detProver N_max B pref j a * collV pp detProver N_max B pref j (nifsBin a)
      ∂𝒟[($ᵗ NovaROAns : ProbComp NovaROAns)]) ≤
      2 * ((101 : ℝ≥0∞) / 100) * ((101 : ℝ≥0∞) / 100) *
        (nifsHit pp detProver pref j +
          ∫⁻ a : NovaROAns, vIE pp detProver N_max B pref j a ∂𝒟[($ᵗ NovaROAns : ProbComp NovaROAns)]) := by
  classical
  dsimp only
  let : MeasurableSpace NovaROAns := ⊤
  let : MeasurableSpace (List NovaROAns) := ⊤
  by_cases hit : ∃ tail v, runView pp detProver (pref ++ tail) = some v ∧ v.2.1.nifsSlot = j
  · have hW : nifsHit pp detProver pref j = 1 := by unfold nifsHit; rw [ite_eq_left hit]
    rw [hW]
    have hNpos : 0 < 2 ^ nifsChallBits := Nat.two_pow_pos _
    let child : Fin (2 ^ nifsChallBits) → ProbComp (Option (BoundaryRunView arity ×
        (RelaxedR1CSWitness PallasFp ⊕ (Option (Fin pp.shapeSecondary.ipaKeySize) ⊕ Unit → PallasFp))) ×
          Nat) := fun c =>
      evalPureRew pp detProver N_max (vestaChild (arity := arity) pp.shapePrimary pp.shapeSecondary B pref j c)
    have hPoolLen : ∀ c : Fin (2 ^ nifsChallBits),
        ((List.finRange (2 ^ nifsChallBits)).erase c).length = 2 ^ nifsChallBits - 1 := fun c => by
      rw [List.length_erase_of_mem (List.mem_finRange c), List.length_finRange]
    have hcoll : ∀ c : Fin (2 ^ nifsChallBits), collV pp detProver N_max B pref j c =
        Rewinding.expectedCalls ((Rewinding.collectChildren (fun m => StateT.lift $[0..m])
          (Rewinding.chargedChild child) 2 ((List.finRange (2 ^ nifsChallBits)).erase c)).run 0) := by
      intro c
      unfold collV
      rw [evalPureRew_collectChildren pp detProver N_max _ (2 ^ nifsChallBits - 1) 2 _ (hPoolLen c)]
    have hAB : (∫⁻ a : NovaROAns, vIP pp detProver N_max B pref j a *
          collV pp detProver N_max B pref j (nifsBin a) ∂𝒟[($ᵗ NovaROAns : ProbComp NovaROAns)]) =
        ∑ c : Fin (2 ^ nifsChallBits), nifsW c * Pr{let z ← child c}[z.1.isSome = true] *
          Rewinding.expectedCalls ((Rewinding.collectChildren (fun m => StateT.lift $[0..m])
            (Rewinding.chargedChild child) 2 ((List.finRange (2 ^ nifsChallBits)).erase c)).run 0) := by
      have h := lintegral_sampleVestaNIFSAns_fibers (fun a => vIP pp detProver N_max B pref j a *
        collV pp detProver N_max B pref j (nifsBin a))
      dsimp only at h
      rw [h]
      refine Finset.sum_congr rfl fun c _ => ?_
      have hae : (∫⁻ a : NovaROAns, vIP pp detProver N_max B pref j a *
            collV pp detProver N_max B pref j (nifsBin a) ∂𝒟[sampleVestaNIFSAns c]) =
          ∫⁻ a : NovaROAns, vIP pp detProver N_max B pref j a *
            collV pp detProver N_max B pref j c ∂𝒟[sampleVestaNIFSAns c] :=
        MeasureTheory.lintegral_congr_ae
          ((evalDist.ae_of_forall_mem_support (sampleVestaNIFSAns c) (fun a => nifsBin a = c)
            MeasurableSet.of_discrete fun a ha => nifsBin_of_mem_support ha).mono fun a ha => by
              dsimp only at ha ⊢; rw [ha])
      rw [hae, MeasureTheory.lintegral_mul_const _ Measurable.of_discrete,
        ← vestaChild_pr pp detProver N_max hQG B pref j c hlen hj, hcoll c, nifsW, mul_assoc]
    let E : ℝ≥0∞ := ((101 : ℝ≥0∞) / 100) *
      ∑ c : Fin (2 ^ nifsChallBits), nifsW c * Rewinding.expectedCalls (child c)
    have h101 : ((101 : ℝ≥0∞) / 100) ≠ ⊤ := ENNReal.div_ne_top (by norm_num) (by norm_num)
    have hWt : ∀ c, nifsW c ≠ ⊤ := fun c =>
      ENNReal.div_ne_top (ENNReal.natCast_ne_top _) (Nat.cast_ne_zero.mpr (by decide))
    have hE_lt : E ≠ ⊤ := ENNReal.mul_ne_top h101 (ENNReal.sum_ne_top.mpr fun c _ =>
      ENNReal.mul_ne_top (hWt c) (expectedCalls_evalPureRew_ne_top pp detProver N_max _))
    have hE_eq : (∑ c, Rewinding.expectedCalls (child c)) / ((2 ^ nifsChallBits : Nat) : ℝ≥0∞) ≤ E := by
      rw [div_eq_mul_one_div, Finset.sum_mul]
      dsimp only [E]
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun c _ => ?_
      calc Rewinding.expectedCalls (child c) * (1 / ((2 ^ nifsChallBits : Nat) : ℝ≥0∞))
          ≤ Rewinding.expectedCalls (child c) * (((101 : ℝ≥0∞) / 100) * nifsW c) := by
            gcongr; exact inv_le_mul_nifsW c
        _ = _ := by ring
    have hOR := oneRound_weighted_collect_bounds_pos 2 (2 ^ nifsChallBits) hNpos nifsW
      (((101 : ℝ≥0∞) / 100) / ((2 ^ nifsChallBits : Nat) : ℝ≥0∞)) ((101 : ℝ≥0∞) / 100)
      nifsW_le_mul nifsW_le_mul child E hE_lt hE_eq
    dsimp only at hOR
    have hEeq : E = ((101 : ℝ≥0∞) / 100) *
        (1 + ∫⁻ a : NovaROAns, vIE pp detProver N_max B pref j a ∂𝒟[($ᵗ NovaROAns : ProbComp NovaROAns)]) := by
      dsimp only [E]
      refine congrArg (((101 : ℝ≥0∞) / 100) * ·) ?_
      have h := lintegral_sampleVestaNIFSAns_fibers (fun a => 1 + vIE pp detProver N_max B pref j a)
      dsimp only at h
      rw [MeasureTheory.lintegral_add_left measurable_const, MeasureTheory.lintegral_const,
        evalDist_apply_univ_eq_one, mul_one] at h
      rw [h]
      refine Finset.sum_congr rfl fun c _ => ?_
      rw [vestaChild_ec pp detProver N_max hQG B pref j c hlen hj, nifsW]
    rw [hAB]
    refine hOR.1.trans (le_of_eq ?_)
    rw [hEeq]
    push_cast
    ring
  · have hZ : ∀ a, vIP pp detProver N_max B pref j a = 0 := by
      intro a
      unfold vIP
      dsimp only
      refine (MeasureTheory.lintegral_eq_zero_iff Measurable.of_discrete).mpr
        (Filter.Eventually.of_forall fun tail => ?_)
      dsimp only
      cases hR : runView pp detProver (pref ++ a :: tail) with
      | none => rfl
      | some v' =>
          dsimp only
          split_ifs with hs
          · exact absurd ⟨a :: tail, v', hR, by simpa using hs⟩ hit
          · rfl
    simp only [hZ, zero_mul, MeasureTheory.lintegral_zero]
    exact bot_le

/-- Per-slot contribution of the `extractVestaWitness` collection cost on a full tape. -/
noncomputable def vestaH (B j : Nat) (ω : List NovaROAns) : ℝ≥0∞ :=
  match runView pp detProver ω with
  | none => 0
  | some v0 => if (v0.2.1.nifsSlot == j) = true then
      Pr{let x ← evalPureRew pp detProver N_max (extractRN2 pp.shapePrimary pp.shapeSecondary B v0)}[x.1.isSome] *
        collV pp detProver N_max B (ω.take j) j (nifsBin (ω.getD j default))
      else 0

/-- Per-slot contribution of the reference `extractRN2` cost on a full tape. -/
noncomputable def vestaI (B j : Nat) (ω : List NovaROAns) : ℝ≥0∞ :=
  match runView pp detProver ω with
  | none => 0
  | some v' => if (v'.2.1.nifsSlot == j) = true then
      Rewinding.expectedCalls (evalPureRew pp detProver N_max
        (extractRN2 pp.shapePrimary pp.shapeSecondary B v'))
      else 0

lemma viewInt_vestaG_le {Q : Nat}
    (hQ : OracleComp.IsQueryBoundP detProver (fun _ => True) Q)
    (hQG : OracleComp.IsQueryBoundP (detCompressedSNARKROMGame pp detProver) (fun _ => True) N_max)
    (B : Nat) :
    viewInt pp detProver N_max (vestaG pp detProver N_max B) ≤
      2 * ((101 : ℝ≥0∞) / 100) * ((101 : ℝ≥0∞) / 100) *
        ((Q + 1 : ℝ≥0∞) + ecInt pp detProver N_max (extractRN2 pp.shapePrimary pp.shapeSecondary B)) := by
  classical
  let : MeasurableSpace NovaROAns := ⊤
  let : MeasurableSpace (List NovaROAns) := ⊤
  set K : ℝ≥0∞ := 2 * ((101 : ℝ≥0∞) / 100) * ((101 : ℝ≥0∞) / 100) with hK
  have hPt : ∀ ω ∈ support (sampleTape NovaROAns N_max),
      (match runView pp detProver ω with
       | none => 0
       | some v0 => vestaG pp detProver N_max B v0) ≤
      ∑ j : Fin N_max, vestaH pp detProver N_max B j.val ω := by
    intro ω hω
    have hLen : ω.length = N_max := sampleTape_length NovaROAns N_max hω
    unfold vestaH
    cases hRun : runView pp detProver ω with
    | none => simp
    | some v0 =>
        dsimp only
        unfold vestaG
        split_ifs with hlt
        · have hTake := runView_ans_take_eq pp detProver hQG hLen hRun
          have hj0 : v0.2.1.nifsSlot < N_max := lt_of_lt_of_le hlt hTake.1
          refine le_trans ?_ (Finset.single_le_sum (f := fun j : Fin N_max =>
            if (v0.2.1.nifsSlot == j.val) = true then
              Pr{let x ← evalPureRew pp detProver N_max (extractRN2 pp.shapePrimary pp.shapeSecondary B v0)}[x.1.isSome] *
                collV pp detProver N_max B (ω.take j.val) j.val (nifsBin (ω.getD j.val default))
            else 0) (fun _ _ => bot_le) (Finset.mem_univ ⟨v0.2.1.nifsSlot, hj0⟩))
          dsimp only
          rw [ite_eq_left (by simp)]
          have hT1 := hTake.2 v0.2.1.nifsSlot hlt.le
          have hT2 := hTake.2 (v0.2.1.nifsSlot + 1) (Nat.succ_le_of_lt hlt)
          have hGet : v0.2.2.2.getD v0.2.1.nifsSlot default = ω.getD v0.2.1.nifsSlot default := by
            rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
              ← List.getElem?_take_of_lt (Nat.lt_succ_self v0.2.1.nifsSlot), hT2,
              List.getElem?_take_of_lt (Nat.lt_succ_self v0.2.1.nifsSlot)]
          unfold collV
          rw [hT1, hGet]
        · exact bot_le
  have hPerJ : ∀ j : Fin N_max,
      (∫⁻ ω : List NovaROAns, vestaH pp detProver N_max B j.val ω ∂𝒟[sampleTape NovaROAns N_max]) ≤
        ∫⁻ pref : List NovaROAns, K * (nifsHit pp detProver pref j.val +
          ∫⁻ a : NovaROAns, vIE pp detProver N_max B pref j.val a ∂𝒟[($ᵗ NovaROAns : ProbComp NovaROAns)])
          ∂𝒟[sampleTape NovaROAns j.val] := by
    intro j
    have hS := lintegral_sampleTape_split_cons j.val j.isLt (vestaH pp detProver N_max B j.val)
    dsimp only at hS
    rw [hS]
    refine MeasureTheory.lintegral_mono_ae
      (evalDist.ae_of_forall_mem_support _ _ MeasurableSet.of_discrete fun pref hpref => ?_)
    have hlen : pref.length = j.val := sampleTape_length NovaROAns j.val hpref
    refine le_trans (le_of_eq ?_) (vesta_perPref_le pp detProver N_max hQG B pref j.val hlen j.isLt)
    refine MeasureTheory.lintegral_congr fun a => ?_
    unfold vIP
    dsimp only
    rw [← MeasureTheory.lintegral_mul_const _ Measurable.of_discrete]
    refine MeasureTheory.lintegral_congr fun tail => ?_
    unfold vestaH
    have hTk : (pref ++ a :: tail).take j.val = pref := List.take_left' hlen
    have hGd : (pref ++ a :: tail).getD j.val default = a := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by omega), hlen, Nat.sub_self]
      rfl
    rw [hTk, hGd]
    cases runView pp detProver (pref ++ a :: tail) with
    | none => simp
    | some v0 => dsimp only; split_ifs <;> simp
  have hHit : (∑ j : Fin N_max, ∫⁻ pref : List NovaROAns, nifsHit pp detProver pref j.val
      ∂𝒟[sampleTape NovaROAns j.val]) ≤ (Q + 1 : ℝ≥0∞) := by
    have h := sum_prefix_before_nifsSlot_le (pp := pp) (detProver := detProver) hQ
      (fun (j : Fin N_max) pref => nifsHit pp detProver pref j.val) 1
      (fun j pref _ h => by unfold nifsHit; rw [ite_eq_left h])
      (fun j pref _ h => by unfold nifsHit; rw [ite_eq_right h])
    dsimp only at h
    simpa using h
  have hIE : (∑ j : Fin N_max, ∫⁻ pref : List NovaROAns,
      (∫⁻ a : NovaROAns, vIE pp detProver N_max B pref j.val a ∂𝒟[($ᵗ NovaROAns : ProbComp NovaROAns)])
        ∂𝒟[sampleTape NovaROAns j.val]) ≤
      ecInt pp detProver N_max (extractRN2 pp.shapePrimary pp.shapeSecondary B) := by
    have hEq : ∀ j : Fin N_max, (∫⁻ pref : List NovaROAns,
        (∫⁻ a : NovaROAns, vIE pp detProver N_max B pref j.val a ∂𝒟[($ᵗ NovaROAns : ProbComp NovaROAns)])
          ∂𝒟[sampleTape NovaROAns j.val]) =
        ∫⁻ ω : List NovaROAns, vestaI pp detProver N_max B j.val ω ∂𝒟[sampleTape NovaROAns N_max] := by
      intro j
      have hS := lintegral_sampleTape_split_cons j.val j.isLt (vestaI pp detProver N_max B j.val)
      dsimp only at hS
      rw [hS]
      refine MeasureTheory.lintegral_congr fun pref => MeasureTheory.lintegral_congr fun a => ?_
      unfold vIE vestaI
      dsimp only
    simp_rw [hEq]
    rw [← MeasureTheory.lintegral_finsetSum _ fun _ _ => Measurable.of_discrete]
    unfold ecInt viewInt
    dsimp only
    refine MeasureTheory.lintegral_mono fun ω => ?_
    unfold vestaI
    cases runView pp detProver ω with
    | none => simp
    | some v' =>
        dsimp only
        by_cases hjLt : v'.2.1.nifsSlot < N_max
        · rw [Finset.sum_eq_single (⟨v'.2.1.nifsSlot, hjLt⟩ : Fin N_max)]
          · simp
          · intro j _ hjNe
            rw [ite_eq_right]
            intro h
            exact hjNe (Fin.ext (beq_iff_eq.mp h).symm)
          · intro h; exact absurd (Finset.mem_univ _) h
        · rw [Finset.sum_eq_zero]
          · exact bot_le
          · intro j _
            rw [ite_eq_right]
            intro h
            have := (beq_iff_eq.mp h); omega
  unfold viewInt
  dsimp only
  calc (∫⁻ ω : List NovaROAns,
        (match runView pp detProver ω with
         | none => 0
         | some v0 => vestaG pp detProver N_max B v0) ∂𝒟[sampleTape NovaROAns N_max])
      ≤ ∫⁻ ω : List NovaROAns, ∑ j : Fin N_max, vestaH pp detProver N_max B j.val ω
          ∂𝒟[sampleTape NovaROAns N_max] :=
        MeasureTheory.lintegral_mono_ae
          (evalDist.ae_of_forall_mem_support _ _ MeasurableSet.of_discrete hPt)
    _ = ∑ j : Fin N_max, ∫⁻ ω : List NovaROAns, vestaH pp detProver N_max B j.val ω
          ∂𝒟[sampleTape NovaROAns N_max] :=
        MeasureTheory.lintegral_finsetSum _ fun _ _ => Measurable.of_discrete
    _ ≤ ∑ j : Fin N_max, ∫⁻ pref : List NovaROAns, K * (nifsHit pp detProver pref j.val +
          ∫⁻ a : NovaROAns, vIE pp detProver N_max B pref j.val a ∂𝒟[($ᵗ NovaROAns : ProbComp NovaROAns)])
          ∂𝒟[sampleTape NovaROAns j.val] := Finset.sum_le_sum fun j _ => hPerJ j
    _ = K * ((∑ j : Fin N_max, ∫⁻ pref : List NovaROAns, nifsHit pp detProver pref j.val
          ∂𝒟[sampleTape NovaROAns j.val]) +
        (∑ j : Fin N_max, ∫⁻ pref : List NovaROAns,
          (∫⁻ a : NovaROAns, vIE pp detProver N_max B pref j.val a ∂𝒟[($ᵗ NovaROAns : ProbComp NovaROAns)])
            ∂𝒟[sampleTape NovaROAns j.val])) := by
        simp_rw [MeasureTheory.lintegral_const_mul _ Measurable.of_discrete,
          MeasureTheory.lintegral_add_left Measurable.of_discrete]
        rw [← Finset.mul_sum, Finset.sum_add_distrib]
    _ ≤ _ := by gcongr

lemma ecP_extractVestaWitness_le (B : Nat) (v0 : BoundaryRunView arity) :
    Rewinding.expectedCalls (evalPureRew pp detProver N_max
      (extractVestaWitness pp.shapePrimary pp.shapeSecondary B v0)) ≤
      Rewinding.expectedCalls (evalPureRew pp detProver N_max
        (extractRN2 pp.shapePrimary pp.shapeSecondary B v0)) + vestaG pp detProver N_max B v0 := by
  unfold extractVestaWitness
  dsimp only
  split_ifs with hG
  · rw [ecP_pure]; exact bot_le
  · simp at hG
    unfold vestaG
    rw [ite_eq_left hG]
    refine ecP_bind_le_pr pp detProver N_max _ _ (fun x => Option.isSome x = true) _ fun x => ?_
    rcases x with _ | (wOut0 | dlr)
    · rw [ecP_pure]; exact bot_le
    · simp only [Option.isSome_some, ↓reduceIte]
      refine (ecP_bind_le pp detProver N_max _ _ 0 fun z => ?_).trans ?_
      · repeat' split
        all_goals rw [ecP_pure]
      · rw [add_zero]
        refine le_of_eq ?_
        congr 3
        funext c
        unfold vestaChild stage4RerunAt
        congr 1; funext a'
        congr 1; funext p
        rcases p with ⟨view?, ans'⟩
        dsimp only
        cases decodeView pp.shapePrimary pp.shapeSecondary view? ans' with
        | none => rfl
        | some v' =>
            dsimp only
            split_ifs
            · congr 1; funext o; cases o <;> rfl
            · rfl
    · simp only [Option.isSome_some, ↓reduceIte]
      rw [ecP_pure]; exact bot_le

end VestaPointwise

section Integrated

variable {arity : Nat} {UserH : Type} (pp : PublicParams arity UserH)
  (detProver : OracleComp NovaROSpec (Nat × Vector VestaFp arity × CompressedSNARK arity))
  (N_max : Nat) {Q : Nat}
  (hQ : OracleComp.IsQueryBoundP detProver (fun _ => True) Q)
  (hQG : OracleComp.IsQueryBoundP (detCompressedSNARKROMGame pp detProver) (fun _ => True) N_max)
include hQ hQG

lemma ecInt_stage4SolveU_le {F : Type} [FieldModel F] (k : Nat)
    (getSp : DecodedBoundary → DecodedSpartan F)
    (getZ12 : BoundaryProj arity → F × F) (getWUEU : BoundaryProj arity → F × F) (B : Nat)
    (hU : ∀ idx < k, SlotUniqueAfterProver pp detProver (fun v => (getSp v.2.1).uSlots.getD idx 0))
    (hC : SlotUniqueAfterProver pp detProver (fun v => (getSp v.2.1).cSlot)) (rem : Nat) :
    ecInt pp detProver N_max (stage4SolveU pp.shapePrimary pp.shapeSecondary k getSp getZ12 getWUEU B rem) +
      (Q + 1 : ℝ≥0∞) ≤ 2 * 3 ^ rem * (Q + 1 : ℝ≥0∞) := by
  induction rem with
  | zero =>
      have h := ecInt_ack_step pp detProver N_max hQ hQG hC (fun b v => (getSp v.2.1).cSlot == b)
        (fun b v h => by simpa using h) (fun v' => pure (stage4SolveBase k getSp getZ12 getWUEU v')) B
        (stage4SolveU pp.shapePrimary pp.shapeSecondary k getSp getZ12 getWUEU B 0)
        (fun v' => pure (stage4SolveBase k getSp getZ12 getWUEU v')) 1
        (fun v0 => ecP_stage4SolveC_le pp detProver N_max k getSp getZ12 getWUEU B v0) (fun _ => le_rfl)
      have h0 : ecInt pp detProver N_max
          (fun v' => (pure (stage4SolveBase k getSp getZ12 getWUEU v') : BoundaryRewindM arity _)) = 0 := by
        refine le_antisymm ?_ bot_le
        refine (viewInt_mono pp detProver N_max fun v => (ecP_pure pp detProver N_max _).le).trans ?_
        exact viewInt_const_le pp detProver N_max 0
      rw [h0] at h
      calc _ ≤ (0 + 1 * ((Q + 1 : ℝ≥0∞) + 0)) + (Q + 1 : ℝ≥0∞) := by gcongr
        _ = _ := by ring
  | succ rem ih =>
      by_cases hrem : rem < k
      · have h := ecInt_ack_step pp detProver N_max hQ hQG (hU (k - 1 - rem) (by omega))
          (fun b v => decide (k - 1 - rem < (getSp v.2.1).uSlots.length) &&
            (getSp v.2.1).uSlots.getD (k - 1 - rem) 0 == b)
          (fun b v h => by simp at h; exact h.2)
          (stage4SolveU pp.shapePrimary pp.shapeSecondary k getSp getZ12 getWUEU B rem) B
          (stage4SolveU pp.shapePrimary pp.shapeSecondary k getSp getZ12 getWUEU B (rem + 1))
          (stage4SolveU pp.shapePrimary pp.shapeSecondary k getSp getZ12 getWUEU B rem) 2
          (fun v0 => ecP_stage4SolveU_succ_le pp detProver N_max k getSp getZ12 getWUEU B rem v0)
          (fun _ => le_rfl)
        calc _ ≤ (1 + 2) * (ecInt pp detProver N_max
              (stage4SolveU pp.shapePrimary pp.shapeSecondary k getSp getZ12 getWUEU B rem) +
                (Q + 1 : ℝ≥0∞)) := ack_arith h
          _ ≤ (1 + 2) * (2 * 3 ^ rem * (Q + 1 : ℝ≥0∞)) := by gcongr
          _ = _ := by ring
      · have h0 : ecInt pp detProver N_max
            (stage4SolveU pp.shapePrimary pp.shapeSecondary k getSp getZ12 getWUEU B (rem + 1)) = 0 := by
          refine le_antisymm ?_ bot_le
          refine (viewInt_mono pp detProver N_max fun v =>
            (ecP_stage4SolveU_succ_eq_zero pp detProver N_max k getSp getZ12 getWUEU B rem
              (by omega) v).le).trans ?_
          exact viewInt_const_le pp detProver N_max 0
        rw [h0, zero_add]
        calc (Q + 1 : ℝ≥0∞) = 1 * 1 * (Q + 1 : ℝ≥0∞) := by ring
          _ ≤ 2 * 3 ^ (rem + 1) * (Q + 1 : ℝ≥0∞) := by
            gcongr
            · norm_num
            · exact one_le_pow₀ (by norm_num)

lemma ecInt_stage4SolveW_le {F : Type} [FieldModel F] (k : Nat)
    (getSp : DecodedBoundary → DecodedSpartan F)
    (getZ12 : BoundaryProj arity → F × F) (getWUEU : BoundaryProj arity → F × F) (B : Nat)
    (hU : ∀ idx < k, SlotUniqueAfterProver pp detProver (fun v => (getSp v.2.1).uSlots.getD idx 0))
    (hC : SlotUniqueAfterProver pp detProver (fun v => (getSp v.2.1).cSlot))
    (hW : SlotUniqueAfterProver pp detProver (fun v => (getSp v.2.1).wSlot)) :
    ecInt pp detProver N_max (stage4SolveW pp.shapePrimary pp.shapeSecondary k getSp getZ12 getWUEU B) +
      (Q + 1 : ℝ≥0∞) ≤ 4 * 3 ^ k * (Q + 1 : ℝ≥0∞) := by
  have h := ecInt_ack_step pp detProver N_max hQ hQG hW (fun b v => (getSp v.2.1).wSlot == b)
    (fun b v h => by simpa using h)
    (stage4SolveU pp.shapePrimary pp.shapeSecondary k getSp getZ12 getWUEU B k) B
    (stage4SolveW pp.shapePrimary pp.shapeSecondary k getSp getZ12 getWUEU B)
    (stage4SolveU pp.shapePrimary pp.shapeSecondary k getSp getZ12 getWUEU B k) 1
    (fun v0 => ecP_stage4SolveW_le pp detProver N_max k getSp getZ12 getWUEU B v0) (fun _ => le_rfl)
  calc _ ≤ (1 + 1) * (ecInt pp detProver N_max
        (stage4SolveU pp.shapePrimary pp.shapeSecondary k getSp getZ12 getWUEU B k) +
          (Q + 1 : ℝ≥0∞)) := ack_arith h
    _ ≤ (1 + 1) * (2 * 3 ^ k * (Q + 1 : ℝ≥0∞)) := by
        gcongr; exact ecInt_stage4SolveU_le pp detProver N_max hQ hQG k getSp getZ12 getWUEU B hU hC k
    _ = _ := by ring

lemma ecInt_stage4SolveAlpha_le {F : Type} [FieldModel F] (k : Nat)
    (getSp : DecodedBoundary → DecodedSpartan F)
    (getZ12 : BoundaryProj arity → F × F) (getWUEU : BoundaryProj arity → F × F) (B : Nat)
    (hU : ∀ idx < k, SlotUniqueAfterProver pp detProver (fun v => (getSp v.2.1).uSlots.getD idx 0))
    (hC : SlotUniqueAfterProver pp detProver (fun v => (getSp v.2.1).cSlot))
    (hW : SlotUniqueAfterProver pp detProver (fun v => (getSp v.2.1).wSlot))
    (hA : SlotUniqueAfterProver pp detProver (fun v => (getSp v.2.1).alphaSlot)) :
    ecInt pp detProver N_max (stage4SolveAlpha pp.shapePrimary pp.shapeSecondary k getSp getZ12 getWUEU B) +
      (Q + 1 : ℝ≥0∞) ≤ 8 * 3 ^ k * (Q + 1 : ℝ≥0∞) := by
  have h := ecInt_ack_step pp detProver N_max hQ hQG hA (fun b v => (getSp v.2.1).alphaSlot == b)
    (fun b v h => by simpa using h) _ B
    (stage4SolveAlpha pp.shapePrimary pp.shapeSecondary k getSp getZ12 getWUEU B)
    (stage4SolveW pp.shapePrimary pp.shapeSecondary k getSp getZ12 getWUEU B) 1
    (fun v0 => ecP_stage4SolveAlpha_le pp detProver N_max k getSp getZ12 getWUEU B v0)
    (fun v => (ecP_bind_le pp detProver N_max _ _ 0 fun z => by
      rcases z with _ | o <;> rw [ecP_pure]).trans (add_zero _).le)
  calc _ ≤ (1 + 1) * (ecInt pp detProver N_max
        (stage4SolveW pp.shapePrimary pp.shapeSecondary k getSp getZ12 getWUEU B) +
          (Q + 1 : ℝ≥0∞)) := ack_arith h
    _ ≤ (1 + 1) * (4 * 3 ^ k * (Q + 1 : ℝ≥0∞)) := by
        gcongr; exact ecInt_stage4SolveW_le pp detProver N_max hQ hQG k getSp getZ12 getWUEU B hU hC hW
    _ = _ := by ring

lemma ecInt_spartanStage4ExtractRun_le {F : Type} [FieldModel F] (shape : R1CSShape F)
    (getSp : DecodedBoundary → DecodedSpartan F)
    (getZ12 : BoundaryProj arity → F × F)
    (getUX : BoundaryProj arity → DecodedBoundary → F × Array F)
    (getWUEU : BoundaryProj arity → F × F) (B : Nat)
    (hU : ∀ idx < shape.numRoundsK,
      SlotUniqueAfterProver pp detProver (fun v => (getSp v.2.1).uSlots.getD idx 0))
    (hC : SlotUniqueAfterProver pp detProver (fun v => (getSp v.2.1).cSlot))
    (hW : SlotUniqueAfterProver pp detProver (fun v => (getSp v.2.1).wSlot))
    (hA : SlotUniqueAfterProver pp detProver (fun v => (getSp v.2.1).alphaSlot))
    (hT : SlotUniqueAfterProver pp detProver (fun v => (getSp v.2.1).tauSlot)) :
    ecInt pp detProver N_max
      (spartanStage4ExtractRun pp.shapePrimary pp.shapeSecondary shape getSp getZ12 getUX getWUEU B) +
      (Q + 1 : ℝ≥0∞) ≤ 16 * 3 ^ shape.numRoundsK * (Q + 1 : ℝ≥0∞) := by
  have h := ecInt_ack_step pp detProver N_max hQ hQG hT (fun b v => (getSp v.2.1).tauSlot == b)
    (fun b v h => by simpa using h) _ B
    (spartanStage4ExtractRun pp.shapePrimary pp.shapeSecondary shape getSp getZ12 getUX getWUEU B)
    (stage4SolveAlpha pp.shapePrimary pp.shapeSecondary shape.numRoundsK getSp getZ12 getWUEU B) 1
    (fun v0 => ecP_spartanStage4ExtractRun_le pp detProver N_max shape getSp getZ12 getUX getWUEU B v0)
    (fun v => (ecP_bind_le pp detProver N_max _ _ 0 fun z => by
      rcases z with _ | o <;> rw [ecP_pure]).trans (add_zero _).le)
  calc _ ≤ (1 + 1) * (ecInt pp detProver N_max
        (stage4SolveAlpha pp.shapePrimary pp.shapeSecondary shape.numRoundsK getSp getZ12 getWUEU B) +
          (Q + 1 : ℝ≥0∞)) := ack_arith h
    _ ≤ (1 + 1) * (8 * 3 ^ shape.numRoundsK * (Q + 1 : ℝ≥0∞)) := by
        gcongr
        exact ecInt_stage4SolveAlpha_le pp detProver N_max hQ hQG _ getSp getZ12 getWUEU B hU hC hW hA
    _ = _ := by ring

lemma ecInt_fork3Sha256Ack_le {F W DLR : Type} [BEq F]
    (getSlot : DecodedBoundary → Nat) (getChal : DecodedBoundary → F)
    (inner : BoundaryRunView arity → BoundaryRewindM arity (Option (W ⊕ DLR))) (B : Nat)
    (hS : SlotUniqueAfterProver pp detProver (fun v => getSlot v.2.1)) :
    ecInt pp detProver N_max (fork3Sha256Ack pp.shapePrimary pp.shapeSecondary getSlot getChal inner B) +
      (Q + 1 : ℝ≥0∞) ≤ 3 * (ecInt pp detProver N_max inner + (Q + 1 : ℝ≥0∞)) := by
  have h := ecInt_ack_step pp detProver N_max hQ hQG hS (fun b v => getSlot v.2.1 == b)
    (fun b v h => by simpa using h) _ B
    (fork3Sha256Ack pp.shapePrimary pp.shapeSecondary getSlot getChal inner B) inner 2
    (fun v0 => ecP_fork3Sha256Ack_le pp detProver N_max getSlot getChal inner B v0)
    (fun v => (ecP_bind_le pp detProver N_max _ _ 0 fun z => by
      rcases z with _ | o <;> rw [ecP_pure]).trans (add_zero _).le)
  calc _ ≤ (1 + 2) * (ecInt pp detProver N_max inner + (Q + 1 : ℝ≥0∞)) := ack_arith h
    _ = _ := by ring

lemma ecInt_extractPallasWitness_le (B : Nat) :
    ecInt pp detProver N_max (extractPallasWitness pp.shapePrimary pp.shapeSecondary B) +
      (Q + 1 : ℝ≥0∞) ≤ 48 * 3 ^ pp.shapePrimary.numRoundsK * (Q + 1 : ℝ≥0∞) := by
  obtain ⟨hR1, -, hT, hA, hW, hU, hC, -⟩ := all_ratchet_slots_uniqueAfterProver pp detProver
  calc _ ≤ ecInt pp detProver N_max
        (fork3Sha256Ack pp.shapePrimary pp.shapeSecondary (fun d => d.rn1Slot) (fun d => d.rho1)
          (spartanStage4ExtractRun pp.shapePrimary pp.shapeSecondary pp.shapePrimary
            (fun d => d.sp1)
            (fun p => (p.2.2.snarkPrimary.ipaProof.z1, p.2.2.snarkPrimary.ipaProof.z2))
            primStarUX
            (fun p => (p.2.2.snarkPrimary.wU, p.2.2.snarkPrimary.eU)) B) B) + (Q + 1 : ℝ≥0∞) := by
        gcongr
        exact viewInt_mono pp detProver N_max fun v0 =>
          ecP_extractPallasWitness_le pp detProver N_max B v0
    _ ≤ 3 * (ecInt pp detProver N_max
          (spartanStage4ExtractRun pp.shapePrimary pp.shapeSecondary pp.shapePrimary
            (fun d => d.sp1)
            (fun p => (p.2.2.snarkPrimary.ipaProof.z1, p.2.2.snarkPrimary.ipaProof.z2))
            primStarUX
            (fun p => (p.2.2.snarkPrimary.wU, p.2.2.snarkPrimary.eU)) B) + (Q + 1 : ℝ≥0∞)) :=
        ecInt_fork3Sha256Ack_le pp detProver N_max hQ hQG _ _ _ B hR1
    _ ≤ 3 * (16 * 3 ^ pp.shapePrimary.numRoundsK * (Q + 1 : ℝ≥0∞)) := by
        gcongr
        exact ecInt_spartanStage4ExtractRun_le pp detProver N_max hQ hQG _ _ _ _ _ B hU hC hW hA hT
    _ = _ := by ring

lemma ecInt_extractRN2_le (B : Nat) :
    ecInt pp detProver N_max (extractRN2 pp.shapePrimary pp.shapeSecondary B) +
      (Q + 1 : ℝ≥0∞) ≤ 48 * 3 ^ pp.shapeSecondary.numRoundsK * (Q + 1 : ℝ≥0∞) := by
  obtain ⟨-, hR2, -, -, -, -, -, hT, hA, hW, hU, hC⟩ := all_ratchet_slots_uniqueAfterProver pp detProver
  calc _ ≤ ecInt pp detProver N_max
        (fork3Sha256Ack pp.shapePrimary pp.shapeSecondary (fun d => d.rn2Slot) (fun d => d.rho2)
          (spartanStage4ExtractRun pp.shapePrimary pp.shapeSecondary pp.shapeSecondary
            (fun d => d.sp2)
            (fun p => (p.2.2.snarkSecondary.ipaProof.z1, p.2.2.snarkSecondary.ipaProof.z2))
            secStarUX
            (fun p => (p.2.2.snarkSecondary.wU, p.2.2.snarkSecondary.eU)) B) B) + (Q + 1 : ℝ≥0∞) := by
        gcongr
        exact viewInt_mono pp detProver N_max fun v0 =>
          ecP_extractRN2_le pp detProver N_max B v0
    _ ≤ 3 * (ecInt pp detProver N_max
          (spartanStage4ExtractRun pp.shapePrimary pp.shapeSecondary pp.shapeSecondary
            (fun d => d.sp2)
            (fun p => (p.2.2.snarkSecondary.ipaProof.z1, p.2.2.snarkSecondary.ipaProof.z2))
            secStarUX
            (fun p => (p.2.2.snarkSecondary.wU, p.2.2.snarkSecondary.eU)) B) + (Q + 1 : ℝ≥0∞)) :=
        ecInt_fork3Sha256Ack_le pp detProver N_max hQ hQG _ _ _ B hR2
    _ ≤ 3 * (16 * 3 ^ pp.shapeSecondary.numRoundsK * (Q + 1 : ℝ≥0∞)) := by
        gcongr
        exact ecInt_spartanStage4ExtractRun_le pp detProver N_max hQ hQG _ _ _ _ _ B hU hC hW hA hT
    _ = _ := by ring

lemma ecInt_extractVestaWitness_le (B : Nat) :
    ecInt pp detProver N_max (extractVestaWitness pp.shapePrimary pp.shapeSecondary B) +
      (Q + 1 : ℝ≥0∞) ≤
      (305 / 100 : ℝ≥0∞) * (ecInt pp detProver N_max (extractRN2 pp.shapePrimary pp.shapeSecondary B) +
        (Q + 1 : ℝ≥0∞)) := by
  have h1 : ecInt pp detProver N_max (extractVestaWitness pp.shapePrimary pp.shapeSecondary B) ≤
      ecInt pp detProver N_max (extractRN2 pp.shapePrimary pp.shapeSecondary B) +
        2 * ((101 : ℝ≥0∞) / 100) * ((101 : ℝ≥0∞) / 100) *
          ((Q + 1 : ℝ≥0∞) + ecInt pp detProver N_max (extractRN2 pp.shapePrimary pp.shapeSecondary B)) := by
    refine (viewInt_mono pp detProver N_max fun v0 =>
      ecP_extractVestaWitness_le pp detProver N_max B v0).trans ?_
    rw [viewInt_add]
    gcongr
    exact viewInt_vestaG_le pp detProver N_max hQ hQG B
  have hK : (1 : ℝ≥0∞) + 2 * ((101 : ℝ≥0∞) / 100) * ((101 : ℝ≥0∞) / 100) ≤ 305 / 100 := by
    rw [← ENNReal.toReal_le_toReal (by finiteness) (by finiteness)]
    rw [ENNReal.toReal_add (by finiteness) (by finiteness)]
    simp [ENNReal.toReal_mul, ENNReal.toReal_div]
    norm_num
  exact (ack_arith h1).trans (by gcongr)

end Integrated

/-! ### Top-level reduction -/

section TopLevel

variable {arity : Nat} {UserH : Type} (pp : PublicParams arity UserH)

lemma expectedCalls_bind_pure_succ_le {β γ : Type} (mx : ProbComp (β × Nat)) (g : β → γ) :
    Rewinding.expectedCalls (mx >>= fun z => pure (g z.1, 1 + z.2)) ≤
      Rewinding.expectedCalls mx + 1 := by
  have h := Rewinding.expectedCalls_bind_le_add mx (fun z => pure (g z.1, 1 + z.2)) 1
    (fun z _ y hy => by simp at hy; subst hy; dsimp only; omega)
  simpa using h

lemma ec_runPure_le_viewInt {Out : Type}
    (detProver : OracleComp NovaROSpec (Nat × Vector VestaFp arity × CompressedSNARK arity))
    (N_max : Nat)
    (rewinder : GroupBlindROMRewinder NovaROAns (BoundaryProj arity) Out)
    (G : BoundaryRunView arity → ℝ≥0∞)
    (hrew : ∀ proj0 slots0 ans0,
      Rewinding.expectedCalls (evalPureRew pp detProver N_max (rewinder (proj0, slots0, ans0))) ≤
        match decodeView pp.shapePrimary pp.shapeSecondary (some (proj0, slots0)) ans0 with
        | none => 0
        | some v0 => G v0) :
    Rewinding.expectedCalls
      (runPureROMExtractionExperiment projNovaROAns (detCompressedSNARKROMGame pp detProver) N_max
        rewinder) ≤
      1 + viewInt pp detProver N_max G := by
  let : MeasurableSpace (List NovaROAns) := ⊤
  unfold runPureROMExtractionExperiment viewInt
  dsimp only
  rw [Rewinding.expectedCalls_bind]
  calc _ ≤ ∫⁻ tape0 : List NovaROAns,
        (1 + match runView pp detProver tape0 with
          | none => 0
          | some v0 => G v0)
        ∂𝒟[sampleTape NovaROAns N_max] := by
        refine MeasureTheory.lintegral_mono fun tape0 => ?_
        have hrv : runView pp detProver tape0 =
            decodeView pp.shapePrimary pp.shapeSecondary
              ((evalDetPure projNovaROAns (detCompressedSNARKROMGame pp detProver) tape0).1.map
                fun x => (x.2.1, x.2.2))
              (evalDetPure projNovaROAns (detCompressedSNARKROMGame pp detProver) tape0).2 := rfl
        rw [hrv]
        rcases evalDetPure projNovaROAns (detCompressedSNARKROMGame pp detProver) tape0 with
          ⟨initOpt, ans0⟩
        dsimp only
        rcases initOpt with _ | ⟨full0, proj0, slots0⟩
        · simp [decodeView]
        · dsimp only
          refine (expectedCalls_bind_pure_succ_le _ _).trans ?_
          rw [add_comm]
          gcongr
          exact hrew proj0 slots0 ans0
    _ = _ := by
        rw [MeasureTheory.lintegral_add_left measurable_const, MeasureTheory.lintegral_const,
          evalDist_apply_univ_eq_one, mul_one]

lemma expectedCalls_runROM_le_of_det {Out : Type} {Q : Nat}
    (prover : OracleComp (unifSpec + NovaROSpec) (Nat × Vector VestaFp arity × CompressedSNARK arity))
    (hQ : IsROQueryBound prover Q)
    (rewinder : GroupBlindROMRewinder NovaROAns (BoundaryProj arity) Out) (C : ℝ≥0∞)
    (h : ∀ detProver : OracleComp NovaROSpec (Nat × Vector VestaFp arity × CompressedSNARK arity),
      OracleComp.IsQueryBoundP detProver (fun _ => True) Q →
      Rewinding.expectedCalls
        (runPureROMExtractionExperiment projNovaROAns (detCompressedSNARKROMGame pp detProver)
          (Q + boundaryVerQueryBound pp) rewinder) ≤ C) :
    Rewinding.expectedCalls
      (runROMExtractionExperiment projNovaROAns (compressedSNARKROMGame pp prover) rewinder) ≤ C := by
  obtain ⟨S, hS⟩ := exists_allUnifCovered prover (fun _ => 0)
  have hSG := allUnifCovered_compressedSNARKROMGame pp prover hS
  rw [expectedCalls_congr (runROMExtractionExperiment_eq_det projNovaROAns _ hSG rewinder)]
  refine expectedCalls_bind_le _ _ C fun ccFull _ => ?_
  rw [freezeProgCoins_compressedSNARKROMGame]
  have hQd := freezeProgCoins_isQueryBound ccFull prover (fun _ => 0) Q hQ
  have hQG := detCompressedSNARKROMGame_isQueryBoundP pp _ hQd
  rw [expectedCalls_congr (runDetROMExtractionExperiment_eq_pure projNovaROAns _ _ hQG rewinder)]
  exact h _ hQd

lemma final_arith (q P V R : ℝ≥0∞) (kP kS : Nat) (hq : 1 ≤ q)
    (hP : P + q ≤ 48 * 3 ^ kP * q) (hR : R + q ≤ 48 * 3 ^ kS * q)
    (hV : V + q ≤ (305 / 100 : ℝ≥0∞) * (R + q)) :
    1 + (P + V) ≤ 162 * q * ((5 : ℝ≥0∞) ^ kP + (5 : ℝ≥0∞) ^ kS) := by
  have h35 : ∀ k : Nat, (3 : ℝ≥0∞) ^ k ≤ 5 ^ k := fun k => pow_le_pow_left₀ (by norm_num) (by norm_num) k
  have hc : (305 / 100 : ℝ≥0∞) * 48 ≤ 162 := by
    rw [div_eq_mul_inv, mul_right_comm, ← div_eq_mul_inv,
      ENNReal.div_le_iff (by norm_num) (by norm_num)]
    norm_num
  calc 1 + (P + V) ≤ q + (P + V) := by gcongr
    _ ≤ (P + q) + (V + q) := by
        calc q + (P + V) = (P + q) + V := by ring
          _ ≤ (P + q) + (V + q) := by gcongr; exact le_self_add
    _ ≤ 48 * 3 ^ kP * q + (305 / 100 : ℝ≥0∞) * (48 * 3 ^ kS * q) := by
        gcongr
        exact hV.trans (by gcongr (305 / 100 : ℝ≥0∞) * ?_)
    _ ≤ 162 * 5 ^ kP * q + 162 * 5 ^ kS * q := by
        refine add_le_add ?_ ?_
        · gcongr ?_ * ?_ * q
          · norm_num
          · exact h35 kP
        · calc (305 / 100 : ℝ≥0∞) * (48 * 3 ^ kS * q) = ((305 / 100 : ℝ≥0∞) * 48) * 3 ^ kS * q := by ring
            _ ≤ 162 * 5 ^ kS * q := by
              gcongr ?_ * ?_ * q
              exact h35 kS
    _ = _ := by ring

end TopLevel

end CallsAux

open CallsAux

/-- **Expected-call bound for `compressionBoundaryRewinder`**: on the acceptance game of any
`Q`-RO-query prover, the compression-boundary rewinder makes at most
`162 * (Q + 1) * (5 ^ kP + 5 ^ kS)` expected game executions. -/
theorem compressionBoundaryRewinder_expectedCalls_le {arity Q : Nat} {UserH : Type}
    (pp : PublicParams arity UserH)
    (prover : OracleComp (unifSpec + NovaROSpec)
      (Nat × Vector VestaFp arity × CompressedSNARK arity))
    (hQ : IsROQueryBound prover Q) :
    Rewinding.expectedCalls (runROMExtractionExperiment projNovaROAns
      (compressedSNARKROMGame pp prover)
      (compressionBoundaryRewinder arity Q pp.shapePrimary pp.shapeSecondary)) ≤
      162 * (Q + 1 : ℝ≥0∞) *
        ((5 : ℝ≥0∞) ^ pp.shapePrimary.numRoundsK + (5 : ℝ≥0∞) ^ pp.shapeSecondary.numRoundsK) := by
  refine expectedCalls_runROM_le_of_det pp prover hQ _ _ fun detProver hQd => ?_
  have hQG := detCompressedSNARKROMGame_isQueryBoundP pp detProver hQd
  have hq : (1 : ℝ≥0∞) ≤ (Q + 1 : ℝ≥0∞) := le_add_self
  by_cases hG : (2 ^ 127 ≤ Q || pp.shapePrimary.numRoundsK == 0 || 62 < pp.shapePrimary.numRoundsK ||
      pp.shapeSecondary.numRoundsK == 0 || 62 < pp.shapeSecondary.numRoundsK) = true
  · refine (ec_runPure_le_viewInt pp detProver _ _ (fun _ => 0) fun proj0 slots0 ans0 => ?_).trans ?_
    · unfold compressionBoundaryRewinder
      dsimp only
      rw [ite_eq_left hG, ecP_pure]; exact bot_le
    · refine (add_le_add le_rfl (viewInt_const_le pp detProver _ 0)).trans ?_
      rw [add_zero]
      calc (1 : ℝ≥0∞) = 1 * 1 * (1 + 0) := by ring
        _ ≤ 162 * (Q + 1 : ℝ≥0∞) *
            ((5 : ℝ≥0∞) ^ pp.shapePrimary.numRoundsK + (5 : ℝ≥0∞) ^ pp.shapeSecondary.numRoundsK) := by
          gcongr
          · norm_num
          · exact one_le_pow₀ (by norm_num)
          · exact bot_le
  · refine (ec_runPure_le_viewInt pp detProver _ _
      (fun v0 => Rewinding.expectedCalls (evalPureRew pp detProver (Q + boundaryVerQueryBound pp)
          (extractPallasWitness pp.shapePrimary pp.shapeSecondary (stage4Budget Q) v0)) +
        Rewinding.expectedCalls (evalPureRew pp detProver (Q + boundaryVerQueryBound pp)
          (extractVestaWitness pp.shapePrimary pp.shapeSecondary (stage4Budget Q) v0)))
      fun proj0 slots0 ans0 => ?_).trans ?_
    · unfold compressionBoundaryRewinder
      dsimp only
      rw [ite_eq_right hG]
      split
      · rw [ecP_pure]; exact bot_le
      · rename_i v0 hv0
        simp only [hv0]
        refine (ecP_bind_le _ _ _ _ _ _ fun z => ?_)
        rcases z with _ | (rW1 | dlr)
        · rw [ecP_pure]; exact bot_le
        · dsimp only
          refine (ecP_bind_le _ _ _ _ _ 0 fun z => ?_).trans (add_zero _).le
          rcases z with _ | (⟨rW2, l_w2⟩ | dlr2) <;> rw [ecP_pure]
        · rw [ecP_pure]; exact bot_le
    · rw [viewInt_add]
      exact final_arith _ _ _ _ _ _ hq
        (ecInt_extractPallasWitness_le pp detProver _ hQd hQG (stage4Budget Q))
        (ecInt_extractRN2_le pp detProver _ hQd hQG (stage4Budget Q))
        (ecInt_extractVestaWitness_le pp detProver _ hQd hQG (stage4Budget Q))

end BellaNova.Nova.Protocol.CompositionInternal
