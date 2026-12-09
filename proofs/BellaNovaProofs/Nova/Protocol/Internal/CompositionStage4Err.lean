module

public import BellaNovaProofs.Nova.Protocol.Internal.CompositionPrefill

@[expose] public section

namespace BellaNova.Nova.Protocol.CompositionInternal
open BellaNova BellaNova.Nova BellaNova.Nova.Protocol OracleComp OracleSpec
open scoped ENNReal

namespace Stage4Aux

/-! ### Generic probability helpers -/

lemma s4_prEvent_eq_lintegral_ite {α : Type} [MeasurableSpace α] [DiscreteMeasurableSpace α]
    (mx : ProbComp α) (P : α → Prop) [DecidablePred P] :
    Pr{let x ← mx}[P x] = ∫⁻ x : α, (if P x then 1 else 0) ∂𝒟[mx] := by
  have h : Pr{let x ← mx}[P x] = Pr{let x ← (mx >>= fun x => (pure x : ProbComp α))}[P x] := by
    rw [bind_pure]
  rw [h, prEvent_bind_eq_lintegral_of_discrete]
  refine MeasureTheory.lintegral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
  by_cases hx : P x <;> simp [hx]

lemma s4_prEvent_bind_le_of {α β : Type} [MeasurableSpace α] [DiscreteMeasurableSpace α]
    (mx : ProbComp α) (f : α → ProbComp β) (P : β → Prop) (Q : α → Prop) [DecidablePred Q]
    (h : ∀ x, ¬ Q x → Pr{let y ← f x}[P y] = 0) :
    Pr{let y ← mx >>= f}[P y] ≤ Pr{let x ← mx}[Q x] := by
  rw [prEvent_bind_eq_lintegral_of_discrete, s4_prEvent_eq_lintegral_ite mx Q]
  refine MeasureTheory.lintegral_mono fun x => ?_
  by_cases hq : Q x
  · simp only [hq, ite_true]; exact prEvent_le_one _
  · simp [hq, h x hq]

/-- Event on the first component of a pure-rewinding bind. -/
lemma s4_prEvent_evalPureRew_bind {arity : Nat} {UserH α β : Type} [MeasurableSpace (α × ℕ)]
    [DiscreteMeasurableSpace (α × ℕ)] (pp : PublicParams arity UserH)
    (detProver : OracleComp NovaROSpec (Nat × Vector VestaFp arity × CompressedSNARK arity))
    (N_max : Nat) (m : BoundaryRewindM arity α) (k : α → BoundaryRewindM arity β) (P : β → Prop) :
    Pr{let x ← evalPureRew pp detProver N_max (m >>= k)}[P x.1] =
      ∫⁻ p : α × ℕ, Pr{let x ← evalPureRew pp detProver N_max (k p.1)}[P x.1]
        ∂𝒟[evalPureRew pp detProver N_max m] := by
  rw [evalPureRew_bind, prEvent_bind_eq_lintegral_of_discrete]
  refine MeasureTheory.lintegral_congr_ae (Filter.Eventually.of_forall fun p => ?_)
  dsimp only
  rw [prEvent_map_eq]

lemma s4_prEvent_congr_pred {α : Type} (mx : ProbComp α) {P Q : α → Prop}
    (h : ∀ x, P x ↔ Q x) : Pr{let x ← mx}[P x] = Pr{let x ← mx}[Q x] := by
  let _ : MeasurableSpace α := ⊤
  rw [prEvent_eq_evalDist_of_discrete, prEvent_eq_evalDist_of_discrete]
  congr 1; ext x; exact h x

/-! ### `extractVestaWitness` failure bound -/

section ExtractVesta

variable {arity : Nat}

/-- The child oracle computation of `extractVestaWitness` for a fixed prefix `pref` and slot `b_e0`. -/
def evwChildOC (shapePrim : R1CSShape VestaFp) (shapeSec : R1CSShape PallasFp) (B : Nat)
    (pref : List NovaROAns) (b_e0 : Nat) (c : Fin (2 ^ nifsChallBits)) :
    BoundaryRewindM arity (Option (BoundaryRunView arity ×
      (RelaxedR1CSWitness PallasFp ⊕ (Option (Fin shapeSec.ipaKeySize) ⊕ Unit → PallasFp)))) := do
  let a' ← OracleComp.liftComp (sampleVestaNIFSAns c)
    (unifSpec + SeededRerunSpec NovaROAns (BoundaryProj arity))
  let (view?, ans') ← liftM (@OracleSpec.query _
    (unifSpec + SeededRerunSpec NovaROAns (BoundaryProj arity)) (Sum.inr (pref ++ [a'])))
  match decodeView shapePrim shapeSec view? ans' with
  | none => pure none
  | some v' =>
      if v'.2.1.nifsSlot == b_e0 then
        match ← extractRN2 shapePrim shapeSec B v' with
        | none => pure none
        | some out => pure (some (v', out))
      else
        pure none

/-- The `2^128`-bin index of a `Vesta.NIFS` oracle answer. -/
def evwBin (a : NovaROAns) : Fin (2 ^ nifsChallBits) :=
  ⟨a.2.2.toNat % 2 ^ nifsChallBits, Nat.mod_lt _ (Nat.two_pow_pos nifsChallBits)⟩

/-- The pure-rewinding distribution of the two-child collection of `extractVestaWitness`. -/
def evwColl {UserH : Type} (pp : PublicParams arity UserH)
    (detProver : OracleComp NovaROSpec (Nat × Vector VestaFp arity × CompressedSNARK arity))
    (N_max : Nat) (shapePrim : R1CSShape VestaFp) (shapeSec : R1CSShape PallasFp) (B : Nat)
    (pref : List NovaROAns) (b_e0 : Nat) (c0 : Fin (2 ^ nifsChallBits)) :
    ProbComp (List (BoundaryRunView arity ×
      (RelaxedR1CSWitness PallasFp ⊕ (Option (Fin shapeSec.ipaKeySize) ⊕ Unit → PallasFp))) × Nat) :=
  (Rewinding.collectChildren (fun m => StateT.lift $[0..m])
    (Rewinding.chargedChild (fun c => evalPureRew pp detProver N_max
      (evwChildOC shapePrim shapeSec B pref b_e0 c))) 2
    ((List.finRange (2 ^ nifsChallBits)).erase c0)).run 0

lemma evw_fail_pointwise {UserH : Type} (pp : PublicParams arity UserH)
    (detProver : OracleComp NovaROSpec (Nat × Vector VestaFp arity × CompressedSNARK arity))
    (N_max : Nat) (shapePrim : R1CSShape VestaFp) (shapeSec : R1CSShape PallasFp) (B : Nat)
    (v0 : BoundaryRunView arity) (hb : v0.2.1.nifsSlot < v0.2.2.2.length) :
    Pr{let x ← evalPureRew pp detProver N_max (extractVestaWitness shapePrim shapeSec B v0)}[x.1 = none] ≤
      Pr{let x ← evalPureRew pp detProver N_max (extractRN2 shapePrim shapeSec B v0)}[x.1 = none] +
      Pr{let x ← evalPureRew pp detProver N_max (extractRN2 shapePrim shapeSec B v0)}[x.1.isSome] *
        (1 - Pr{let xs ← (evwColl pp detProver N_max shapePrim shapeSec B
          (v0.2.2.2.take v0.2.1.nifsSlot) v0.2.1.nifsSlot
          (evwBin (v0.2.2.2.getD v0.2.1.nifsSlot default)))}[xs.1.length = 2]) := by
  classical
  let _ : MeasurableSpace (Option (RelaxedR1CSWitness PallasFp ⊕
    (Option (Fin shapeSec.ipaKeySize) ⊕ Unit → PallasFp)) × ℕ) := ⊤
  let _ : MeasurableSpace (List (BoundaryRunView arity × (RelaxedR1CSWitness PallasFp ⊕
    (Option (Fin shapeSec.ipaKeySize) ⊕ Unit → PallasFp))) × ℕ) := ⊤
  have hg : (!decide (v0.2.1.nifsSlot < v0.2.2.2.length)) = false := by simp [hb]
  unfold extractVestaWitness
  simp only [hg, Bool.false_eq_true, ↓reduceIte]
  rw [evalPureRew_bind, prEvent_bind_eq_lintegral_of_discrete,
    s4_prEvent_eq_lintegral_ite (evalPureRew pp detProver N_max (extractRN2 shapePrim shapeSec B v0))
      (fun x => x.1 = none),
    s4_prEvent_eq_lintegral_ite (evalPureRew pp detProver N_max (extractRN2 shapePrim shapeSec B v0))
      (fun x => x.1.isSome = true),
    ← MeasureTheory.lintegral_mul_const _ Measurable.of_discrete,
    ← MeasureTheory.lintegral_add_left Measurable.of_discrete]
  refine MeasureTheory.lintegral_mono fun p => ?_
  rcases p with ⟨x, n⟩
  rcases x with _ | (wOut0 | dlr)
  · simp [evalPureRew_pure]
  · dsimp only
    rw [prEvent_map_eq]
    simp only [Option.isSome_some, ite_true, reduceCtorEq, ite_false, zero_add, one_mul]
    rw [evalPureRew_bind]
    rw [evalPureRew_collectChildren pp detProver N_max _ (2 ^ nifsChallBits - 1) 2 _ (by
      rw [List.length_erase_of_mem (List.mem_finRange _), List.length_finRange])]
    rw [← prEvent_not_eq_one_sub]
    refine s4_prEvent_bind_le_of (evwColl pp detProver N_max shapePrim shapeSec B
      (v0.2.2.2.take v0.2.1.nifsSlot) v0.2.1.nifsSlot
      (evwBin (v0.2.2.2.getD v0.2.1.nifsSlot default))) _ _ (fun xs => ¬ xs.1.length = 2) ?_
    rintro ⟨xs, m⟩ hxs
    simp only [not_not] at hxs
    rw [prEvent_map_eq]
    match xs, hxs with
    | [(n1, a1), (n2, a2)], _ =>
      rcases a1 with w1 | d1 <;> rcases a2 with w2 | d2
      · dsimp only
        cases nifsScalarExtract3 shapeSec.ipaKeySize shapeSec.ipaKeySize v0.2.1.r2 n1.2.1.r2 n2.2.1.r2
          wOut0 w1 w2 <;> simp [evalPureRew_pure]
      all_goals simp [evalPureRew_pure]
  · simp [evalPureRew_pure]

end ExtractVesta

section ExtractVesta2

variable {arity : Nat}

/-- Continuation of an `extractVestaWitness` child rerun. -/
def evwCont (shapePrim : R1CSShape VestaFp) (shapeSec : R1CSShape PallasFp) (B : Nat)
    (v' : BoundaryRunView arity) :
    BoundaryRewindM arity (Option (BoundaryRunView arity ×
      (RelaxedR1CSWitness PallasFp ⊕ (Option (Fin shapeSec.ipaKeySize) ⊕ Unit → PallasFp)))) := do
  match ← extractRN2 shapePrim shapeSec B v' with
  | none => pure none
  | some out => pure (some (v', out))

/-- Pure-rewinding distribution of one `extractVestaWitness` child. -/
def evwChild {UserH : Type} (pp : PublicParams arity UserH)
    (detProver : OracleComp NovaROSpec (Nat × Vector VestaFp arity × CompressedSNARK arity))
    (N_max : Nat) (shapePrim : R1CSShape VestaFp) (shapeSec : R1CSShape PallasFp) (B : Nat)
    (pref : List NovaROAns) (b_e0 : Nat) (c : Fin (2 ^ nifsChallBits)) :
    ProbComp (Option (BoundaryRunView arity ×
      (RelaxedR1CSWitness PallasFp ⊕ (Option (Fin shapeSec.ipaKeySize) ⊕ Unit → PallasFp))) × Nat) :=
  evalPureRew pp detProver N_max (evwChildOC shapePrim shapeSec B pref b_e0 c)

lemma evw_prEvent_rn2_bind_isSome {UserH : Type} (pp : PublicParams arity UserH)
    (detProver : OracleComp NovaROSpec (Nat × Vector VestaFp arity × CompressedSNARK arity))
    (N_max : Nat) (shapePrim : R1CSShape VestaFp) (shapeSec : R1CSShape PallasFp) (B : Nat)
    (v' : BoundaryRunView arity) :
    Pr{let x ← evalPureRew pp detProver N_max (evwCont shapePrim shapeSec B v')}[x.1.isSome] =
      Pr{let x ← evalPureRew pp detProver N_max (extractRN2 shapePrim shapeSec B v')}[x.1.isSome] := by
  classical
  let _ : MeasurableSpace (Option (RelaxedR1CSWitness PallasFp ⊕
    (Option (Fin shapeSec.ipaKeySize) ⊕ Unit → PallasFp)) × ℕ) := ⊤
  unfold evwCont
  rw [evalPureRew_bind, prEvent_bind_eq_lintegral_of_discrete,
    s4_prEvent_eq_lintegral_ite (evalPureRew pp detProver N_max (extractRN2 shapePrim shapeSec B v'))
      (fun x => x.1.isSome = true)]
  refine MeasureTheory.lintegral_congr_ae (Filter.Eventually.of_forall fun p => ?_)
  rcases p with ⟨_ | out, n⟩ <;> simp [evalPureRew_pure]

lemma evwChildOC_eq (shapePrim : R1CSShape VestaFp) (shapeSec : R1CSShape PallasFp) (B : Nat)
    (pref : List NovaROAns) (j : Nat) (c : Fin (2 ^ nifsChallBits)) :
    (evwChildOC (arity := arity) shapePrim shapeSec B pref j c) =
      (OracleComp.liftComp (sampleVestaNIFSAns c)
        (unifSpec + SeededRerunSpec NovaROAns (BoundaryProj arity)) >>= fun a' =>
        stage4RerunAt shapePrim shapeSec (pref ++ [a']) (fun v' => v'.2.1.nifsSlot == j)
          (evwCont shapePrim shapeSec B)) := by
  unfold evwChildOC stage4RerunAt evwCont
  rfl

lemma evw_child_isSome {UserH : Type} (pp : PublicParams arity UserH)
    (detProver : OracleComp NovaROSpec (Nat × Vector VestaFp arity × CompressedSNARK arity))
    {N_max : Nat}
    (hQG : OracleComp.IsQueryBoundP (detCompressedSNARKROMGame pp detProver) (fun _ => True) N_max)
    (B : Nat) {pref : List NovaROAns} {j : Nat} (hpref : pref.length = j) (hj : j < N_max)
    (c : Fin (2 ^ nifsChallBits)) :
    let : MeasurableSpace NovaROAns := ⊤
    let : MeasurableSpace (List NovaROAns) := ⊤
    Pr{let z ← evwChild pp detProver N_max pp.shapePrimary pp.shapeSecondary B pref j c}[z.1.isSome] =
      ∫⁻ a : NovaROAns, ∫⁻ tail : List NovaROAns,
        (match runView pp detProver (pref ++ [a] ++ tail) with
         | none => 0
         | some v' => if v'.2.1.nifsSlot = j then
             Pr{let x ← (evalPureRew pp detProver N_max
               (extractRN2 pp.shapePrimary pp.shapeSecondary B v'))}[x.1.isSome]
           else 0)
        ∂𝒟[sampleTape NovaROAns (N_max - (j + 1))] ∂𝒟[sampleVestaNIFSAns c] := by
  classical
  dsimp only
  let _ : MeasurableSpace NovaROAns := ⊤
  let _ : MeasurableSpace (List NovaROAns) := ⊤
  let _ : MeasurableSpace (Option (BoundaryRunView arity × (RelaxedR1CSWitness PallasFp ⊕
    (Option (Fin pp.shapeSecondary.ipaKeySize) ⊕ Unit → PallasFp))) × ℕ) := ⊤
  let _ : MeasurableSpace (NovaROAns × ℕ) := ⊤
  unfold evwChild
  rw [evwChildOC_eq]
  rw [evalPureRew_bind, evalPureRew_liftComp, prEvent_bind_eq_lintegral_of_discrete,
    lintegral_evalDist_map_of_discrete]
  refine MeasureTheory.lintegral_congr_ae (Filter.Eventually.of_forall fun a => ?_)
  dsimp only
  rw [prEvent_map_eq]
  have hEq := evalPureRew_stage4RerunAt pp detProver hQG (pref := pref ++ [a]) (s := j + 1)
    (by simp [hpref]) (by omega) (fun v' => v'.2.1.nifsSlot == j)
    (evwCont pp.shapePrimary pp.shapeSecondary B)
  refine (prEvent_congr hEq (fun x => x.1.isSome = true)).trans ?_
  rw [prEvent_bind_eq_lintegral_of_discrete]
  refine MeasureTheory.lintegral_congr_ae (Filter.Eventually.of_forall fun tail => ?_)
  dsimp only
  cases runView pp detProver (pref ++ [a] ++ tail) with
  | none => simp
  | some v' =>
      dsimp only
      by_cases hs : v'.2.1.nifsSlot = j
      · simp only [hs, beq_self_eq_true, ite_true]
        rw [prEvent_map_eq]
        exact evw_prEvent_rn2_bind_isSome pp detProver N_max _ _ B v'
      · simp [hs]

/-- Weight of the `c`-th `2^128`-bin of a uniform `Vesta.NIFS` answer. -/
noncomputable def evwWt (c : Fin (2 ^ nifsChallBits)) : ℝ≥0∞ :=
  (truncFiberSize Pasta.q (2 ^ nifsChallBits) c : ℝ≥0∞) / (Pasta.q : ℝ≥0∞)

/-- Per-prefix collection-failure mass at a `nifsSlot` position `j`. -/
noncomputable def evwW {UserH : Type} (pp : PublicParams arity UserH)
    (detProver : OracleComp NovaROSpec (Nat × Vector VestaFp arity × CompressedSNARK arity))
    (N_max B j : Nat) (pref : List NovaROAns) : ℝ≥0∞ :=
  ∑ c : Fin (2 ^ nifsChallBits), evwWt c *
    Pr{let z ← evwChild pp detProver N_max pp.shapePrimary pp.shapeSecondary B pref j c}[z.1.isSome] *
    (1 - Pr{let xs ← evwColl pp detProver N_max pp.shapePrimary pp.shapeSecondary B pref j c}[xs.1.length = 2])

/-- Per-tape collection-failure mass, localized at `nifsSlot = j`. -/
noncomputable def evwF {UserH : Type} (pp : PublicParams arity UserH)
    (detProver : OracleComp NovaROSpec (Nat × Vector VestaFp arity × CompressedSNARK arity))
    (N_max B j : Nat) (ω : List NovaROAns) : ℝ≥0∞ :=
  match runView pp detProver ω with
  | none => 0
  | some v0 =>
      if v0.2.1.nifsSlot = j then
        Pr{let x ← evalPureRew pp detProver N_max (extractRN2 pp.shapePrimary pp.shapeSecondary B v0)}[x.1.isSome] *
          (1 - Pr{let xs ← (evwColl pp detProver N_max pp.shapePrimary pp.shapeSecondary B
            (ω.take j) j (evwBin (ω.getD j default)))}[xs.1.length = 2])
      else 0

lemma evw_inner_eq {UserH : Type} (pp : PublicParams arity UserH)
    (detProver : OracleComp NovaROSpec (Nat × Vector VestaFp arity × CompressedSNARK arity))
    {N_max : Nat}
    (hQG : OracleComp.IsQueryBoundP (detCompressedSNARKROMGame pp detProver) (fun _ => True) N_max)
    (B : Nat) {j : Nat} (hj : j < N_max) {pref : List NovaROAns} (hpref : pref.length = j) :
    let : MeasurableSpace (List NovaROAns) := ⊤
    (∫⁻ rest : List NovaROAns, evwF pp detProver N_max B j (pref ++ rest)
      ∂𝒟[sampleTape NovaROAns (N_max - j)]) = evwW pp detProver N_max B j pref := by
  classical
  dsimp only
  let _ : MeasurableSpace (List NovaROAns) := ⊤
  let _ : MeasurableSpace NovaROAns := ⊤
  have hSucc : N_max - j = (N_max - (j + 1)) + 1 := by omega
  rw [hSucc]
  simp only [sampleTape]
  rw [lintegral_evalDist_bind_of_discrete _ _ Measurable.of_discrete]
  set P2 : Fin (2 ^ nifsChallBits) → ℝ≥0∞ := fun c =>
    Pr{let xs ← evwColl pp detProver N_max pp.shapePrimary pp.shapeSecondary B pref j c}[xs.1.length = 2]
    with hP2
  set G : NovaROAns → ℝ≥0∞ := fun a => ∫⁻ tail : List NovaROAns,
    (match runView pp detProver (pref ++ [a] ++ tail) with
     | none => 0
     | some v' => if v'.2.1.nifsSlot = j then
         Pr{let x ← (evalPureRew pp detProver N_max
           (extractRN2 pp.shapePrimary pp.shapeSecondary B v'))}[x.1.isSome]
       else 0)
    ∂𝒟[sampleTape NovaROAns (N_max - (j + 1))] with hG
  have hStep1 : ∀ a : NovaROAns,
      (∫⁻ y : List NovaROAns, evwF pp detProver N_max B j (pref ++ y) ∂𝒟[do
        let rest ← sampleTape NovaROAns (N_max - (j + 1))
        pure (a :: rest)]) = (1 - P2 (evwBin a)) * G a := by
    intro a
    rw [bind_pure_comp, lintegral_evalDist_map_of_discrete]
    have hT : ∀ tail : List NovaROAns, (pref ++ a :: tail).take j = pref := fun tail => by
      rw [← hpref]; exact List.take_left' rfl
    have hD : ∀ tail : List NovaROAns, (pref ++ a :: tail).getD j default = a := fun tail => by
      rw [← hpref]; simp
    rw [hG, mul_comm, ← MeasureTheory.lintegral_mul_const _ Measurable.of_discrete]
    refine MeasureTheory.lintegral_congr_ae (Filter.Eventually.of_forall fun tail => ?_)
    dsimp only [evwF]
    rw [hT, hD, List.append_assoc, List.singleton_append]
    cases runView pp detProver (pref ++ a :: tail) with
    | none => simp
    | some v' =>
        dsimp only
        split_ifs <;> first | rfl | simp
  simp_rw [hStep1]
  have hFib := lintegral_sampleVestaNIFSAns_fibers (fun a => (1 - P2 (evwBin a)) * G a)
  dsimp only at hFib
  rw [hFib]
  unfold evwW
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [show ∀ x y z : ℝ≥0∞, x * y * z = x * (z * y) from fun x y z => by ring, evwWt]
  congr 1
  have hBin : ∀ a ∈ support (sampleVestaNIFSAns c), evwBin a = c := fun a ha =>
    Fin.ext (sampleVestaNIFSAns_mod_eq c ha)
  calc (∫⁻ a : NovaROAns, (1 - P2 (evwBin a)) * G a ∂𝒟[sampleVestaNIFSAns c])
      = ∫⁻ a : NovaROAns, (1 - P2 c) * G a ∂𝒟[sampleVestaNIFSAns c] :=
        MeasureTheory.lintegral_congr_ae
          (evalDist.ae_of_forall_mem_support _ _ MeasurableSet.of_discrete fun a ha => by
            simp only [hBin a ha])
    _ = (1 - P2 c) * ∫⁻ a : NovaROAns, G a ∂𝒟[sampleVestaNIFSAns c] :=
        MeasureTheory.lintegral_const_mul _ Measurable.of_discrete
    _ = _ := by
        rw [evw_child_isSome pp detProver hQG B hpref hj c]

lemma runView_nifsSlot_lt {UserH : Type} (pp : PublicParams arity UserH)
    (detProver : OracleComp NovaROSpec (Nat × Vector VestaFp arity × CompressedSNARK arity))
    {ω : List NovaROAns} {v : BoundaryRunView arity} (hRun : runView pp detProver ω = some v) :
    v.2.1.nifsSlot < v.2.2.2.length := by
  dsimp only [runView] at hRun
  obtain ⟨_, _, _, _, stV, _, _, htr, _, hans, _⟩ :=
    decodeView_pureViewValid_tape pp detProver ω rfl rfl hRun
  rw [hans, Array.length_toList]
  exact htr.nifsSlot_lt

lemma evwW_le {UserH : Type} (pp : PublicParams arity UserH)
    (detProver : OracleComp NovaROSpec (Nat × Vector VestaFp arity × CompressedSNARK arity))
    (N_max B j : Nat) (pref : List NovaROAns) :
    evwW pp detProver N_max B j pref ≤
      2 * (1 / ((2 ^ nifsChallBits : ℕ) : ℝ≥0∞) + 1 / (Pasta.q : ℝ≥0∞)) := by
  have hNq : 2 ^ nifsChallBits < Pasta.q := by decide
  have hN0 : 0 < 2 ^ nifsChallBits := Nat.two_pow_pos _
  set wMax : ℝ≥0∞ := 1 / ((2 ^ nifsChallBits : ℕ) : ℝ≥0∞) + 1 / (Pasta.q : ℝ≥0∞) with hwMax
  have hNne0 : ((2 ^ nifsChallBits : ℕ) : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr hN0.ne'
  have hNneT : ((2 ^ nifsChallBits : ℕ) : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top _
  have hwLe : ∀ c : Fin (2 ^ nifsChallBits), evwWt c ≤ wMax := fun c =>
    (truncFiberSize_bounds hNq hN0 c).1
  have hwMul : ∀ c : Fin (2 ^ nifsChallBits),
      evwWt c ≤ (((2 ^ nifsChallBits : ℕ) : ℝ≥0∞) * wMax) / ((2 ^ nifsChallBits : ℕ) : ℝ≥0∞) := by
    intro c
    rw [mul_comm, ENNReal.mul_div_cancel_right hNne0 hNneT]
    exact hwLe c
  set child := evwChild pp detProver N_max pp.shapePrimary pp.shapeSecondary B pref j
  have hE : (∑ c, Rewinding.expectedCalls (child c)) / ((2 ^ nifsChallBits : ℕ) : ℝ≥0∞) ≠ ⊤ :=
    ENNReal.div_ne_top (ENNReal.sum_ne_top.mpr fun c _ =>
      expectedCalls_evalPureRew_ne_top pp detProver N_max _) hNne0
  have h := (oneRound_weighted_collect_bounds_pos 2 (2 ^ nifsChallBits) hN0 evwWt wMax
    (((2 ^ nifsChallBits : ℕ) : ℝ≥0∞) * wMax) hwLe hwMul child _ hE le_rfl).2
  exact_mod_cast h

lemma evw_tail_le {Q : Nat} {UserH : Type} (pp : PublicParams arity UserH)
    (detProver : OracleComp NovaROSpec (Nat × Vector VestaFp arity × CompressedSNARK arity))
    (hQ : OracleComp.IsQueryBoundP detProver (fun _ => True) Q) (B : Nat) :
    let : MeasurableSpace (List NovaROAns) := ⊤
    (∫⁻ ω : List NovaROAns,
      (match runView pp detProver ω with
       | none => 0
       | some v0 =>
          Pr{let x ← (evalPureRew pp detProver (Q + boundaryVerQueryBound pp)
            (extractRN2 pp.shapePrimary pp.shapeSecondary B v0))}[x.1.isSome] *
          (1 - Pr{let xs ← (evwColl pp detProver (Q + boundaryVerQueryBound pp)
            pp.shapePrimary pp.shapeSecondary B
            (v0.2.2.2.take v0.2.1.nifsSlot) v0.2.1.nifsSlot
            (evwBin (v0.2.2.2.getD v0.2.1.nifsSlot default)))}[xs.1.length = 2]))
      ∂𝒟[sampleTape NovaROAns (Q + boundaryVerQueryBound pp)]) ≤ nifsROMError Pasta.q Q := by
  classical
  dsimp only
  let _ : MeasurableSpace (List NovaROAns) := ⊤
  set N_max := Q + boundaryVerQueryBound pp with hN
  have hQG := detCompressedSNARKROMGame_isQueryBoundP pp detProver hQ
  rw [← hN] at hQG
  have hPt : ∀ ω ∈ support (sampleTape NovaROAns N_max),
      (match runView pp detProver ω with
       | none => 0
       | some v0 =>
          Pr{let x ← (evalPureRew pp detProver N_max
            (extractRN2 pp.shapePrimary pp.shapeSecondary B v0))}[x.1.isSome] *
          (1 - Pr{let xs ← (evwColl pp detProver N_max
            pp.shapePrimary pp.shapeSecondary B
            (v0.2.2.2.take v0.2.1.nifsSlot) v0.2.1.nifsSlot
            (evwBin (v0.2.2.2.getD v0.2.1.nifsSlot default)))}[xs.1.length = 2])) ≤
      ∑ j : Fin N_max, evwF pp detProver N_max B j.val ω := by
    intro ω hω
    have hLen : ω.length = N_max := sampleTape_length NovaROAns N_max hω
    cases hRun : runView pp detProver ω with
    | none => exact bot_le
    | some v0 =>
        dsimp only
        have hns := runView_nifsSlot_lt pp detProver hRun
        have hTake := runView_ans_take_eq pp detProver hQG hLen hRun
        let j0 : Fin N_max := ⟨v0.2.1.nifsSlot, lt_of_lt_of_le hns hTake.1⟩
        refine le_trans (le_of_eq ?_) (Finset.single_le_sum (fun _ _ => bot_le) (Finset.mem_univ j0))
        have hT := hTake.2 v0.2.1.nifsSlot hns.le
        have hT1 := hTake.2 (v0.2.1.nifsSlot + 1) (Nat.succ_le_of_lt hns)
        have hD : v0.2.2.2.getD v0.2.1.nifsSlot default = ω.getD v0.2.1.nifsSlot default := by
          have h1 : (v0.2.2.2.take (v0.2.1.nifsSlot + 1))[v0.2.1.nifsSlot]? =
              (ω.take (v0.2.1.nifsSlot + 1))[v0.2.1.nifsSlot]? := by rw [hT1]
          rw [List.getElem?_take_of_lt (Nat.lt_succ_self _),
            List.getElem?_take_of_lt (Nat.lt_succ_self _)] at h1
          simp only [List.getD_eq_getElem?_getD, h1]
        dsimp only [evwF, j0]
        rw [hRun]
        dsimp only
        simp only [↓reduceIte]
        rw [hT, hD]
  have hZero : ∀ (j : Fin N_max) (pref : List NovaROAns), pref.length = j.val →
      ¬ (∃ tail v, runView pp detProver (pref ++ tail) = some v ∧ v.2.1.nifsSlot = j.val) →
      evwW pp detProver N_max B j.val pref = 0 := by
    intro j pref hpref hNo
    let _ : MeasurableSpace NovaROAns := ⊤
    unfold evwW
    refine Finset.sum_eq_zero fun c _ => ?_
    have hc := evw_child_isSome pp detProver hQG B hpref j.isLt c
    dsimp only at hc
    rw [hc]
    have h0 : (∫⁻ a : NovaROAns, ∫⁻ tail : List NovaROAns,
        (match runView pp detProver (pref ++ [a] ++ tail) with
         | none => 0
         | some v' => if v'.2.1.nifsSlot = j.val then
             Pr{let x ← (evalPureRew pp detProver N_max
               (extractRN2 pp.shapePrimary pp.shapeSecondary B v'))}[x.1.isSome]
           else 0)
        ∂𝒟[sampleTape NovaROAns (N_max - (j.val + 1))] ∂𝒟[sampleVestaNIFSAns c]) = 0 := by
      refine (MeasureTheory.lintegral_eq_zero_iff Measurable.of_discrete).mpr
        (Filter.Eventually.of_forall fun a => ?_)
      refine (MeasureTheory.lintegral_eq_zero_iff Measurable.of_discrete).mpr
        (Filter.Eventually.of_forall fun tail => ?_)
      dsimp only
      cases hR : runView pp detProver (pref ++ [a] ++ tail) with
      | none => rfl
      | some v' =>
          dsimp only
          split_ifs with hs
          · exact absurd ⟨[a] ++ tail, v', by rw [← List.append_assoc]; exact hR, hs⟩ hNo
          · rfl
    rw [h0, mul_zero, zero_mul]
  have hSum := sum_prefix_before_nifsSlot_le hQ (fun j pref => evwW pp detProver N_max B j.val pref)
    (2 * (1 / ((2 ^ nifsChallBits : ℕ) : ℝ≥0∞) + 1 / (Pasta.q : ℝ≥0∞)))
    (fun j pref _ _ => evwW_le pp detProver N_max B j.val pref) hZero
  dsimp only at hSum
  calc _ ≤ ∫⁻ ω : List NovaROAns, ∑ j : Fin N_max, evwF pp detProver N_max B j.val ω
          ∂𝒟[sampleTape NovaROAns N_max] :=
        MeasureTheory.lintegral_mono_ae
          (evalDist.ae_of_forall_mem_support _ _ MeasurableSet.of_discrete hPt)
    _ = ∑ j : Fin N_max, ∫⁻ pref : List NovaROAns, evwW pp detProver N_max B j.val pref
          ∂𝒟[sampleTape NovaROAns j.val] := by
        rw [MeasureTheory.lintegral_finsetSum _ fun _ _ => Measurable.of_discrete]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [lintegral_sampleTape_split j.val (le_of_lt j.isLt)]
        exact MeasureTheory.lintegral_congr_ae
          (evalDist.ae_of_forall_mem_support _ _ MeasurableSet.of_discrete fun pref hpref =>
            evw_inner_eq pp detProver hQG B j.isLt (sampleTape_length NovaROAns j.val hpref))
    _ ≤ (Q + 1 : ℝ≥0∞) * (2 * (1 / ((2 ^ nifsChallBits : ℕ) : ℝ≥0∞) + 1 / (Pasta.q : ℝ≥0∞))) := hSum
    _ = nifsROMError Pasta.q Q := by
        simp only [nifsROMError, nifsInteractiveError, mul_add, mul_one_div, Nat.cast_pow,
          Nat.cast_ofNat]

end ExtractVesta2

/-! ### `fork3Sha256Ack` decomposition -/

section Fork3

variable {arity : Nat}

/-- The rerun continuation of `fork3Sha256Ack`. -/
def f3Cont {W DLR : Type} (inner : BoundaryRunView arity → BoundaryRewindM arity (Option (W ⊕ DLR)))
    (v' : BoundaryRunView arity) : BoundaryRewindM arity (Option (BoundaryRunView arity × (W ⊕ DLR))) := do
  match ← inner v' with
  | none => pure none
  | some out => pure (some (v', out))

/-- Third stage of `fork3Sha256Ack` (after the second rerun). -/
def f3Stage3 {F W DLR : Type} [BEq F] (getChal : DecodedBoundary → F)
    (v0 : BoundaryRunView arity) (w0 : W) (v1 : BoundaryRunView arity) (w1 : W)
    (r2 : Option (BoundaryRunView arity × (W ⊕ DLR))) :
    BoundaryRewindM arity (Option
      (((BoundaryRunView arity × W) × (BoundaryRunView arity × W) × (BoundaryRunView arity × W)) ⊕ DLR)) :=
  match r2 with
  | none => pure none
  | some (_, .inr dlr) => pure (some (.inr dlr))
  | some (v2, .inl w2) =>
      if getChal v2.2.1 == getChal v0.2.1 || getChal v2.2.1 == getChal v1.2.1 then pure none
      else pure (some (.inl ((v0, w0), (v1, w1), (v2, w2))))

/-- The first-success rerun loop of `fork3Sha256Ack`. -/
def f3FS {W DLR : Type} (shapePrim : R1CSShape VestaFp) (shapeSec : R1CSShape PallasFp)
    (getSlot : DecodedBoundary → Nat)
    (inner : BoundaryRunView arity → BoundaryRewindM arity (Option (W ⊕ DLR)))
    (B : Nat) (v0 : BoundaryRunView arity) :
    BoundaryRewindM arity (Option (BoundaryRunView arity × (W ⊕ DLR))) :=
  VCVio.Algorithms.FirstSuccess.run
    (stage4RerunAt shapePrim shapeSec (v0.2.2.2.take (getSlot v0.2.1 + 1))
      (fun v' => getSlot v'.2.1 == getSlot v0.2.1) (f3Cont inner)) B

/-- Second stage of `fork3Sha256Ack` (after the first rerun). -/
def f3Stage2 {F W DLR : Type} [BEq F]
    (shapePrim : R1CSShape VestaFp) (shapeSec : R1CSShape PallasFp)
    (getSlot : DecodedBoundary → Nat) (getChal : DecodedBoundary → F)
    (inner : BoundaryRunView arity → BoundaryRewindM arity (Option (W ⊕ DLR)))
    (B : Nat) (v0 : BoundaryRunView arity) (w0 : W)
    (r1 : Option (BoundaryRunView arity × (W ⊕ DLR))) :
    BoundaryRewindM arity (Option
      (((BoundaryRunView arity × W) × (BoundaryRunView arity × W) × (BoundaryRunView arity × W)) ⊕ DLR)) :=
  match r1 with
  | none => pure none
  | some (_, .inr dlr) => pure (some (.inr dlr))
  | some (v1, .inl w1) =>
      if getChal v1.2.1 == getChal v0.2.1 then pure none
      else f3FS shapePrim shapeSec getSlot inner B v0 >>= f3Stage3 getChal v0 w0 v1 w1

/-- First-rerun bad event of `fork3Sha256Ack`: the new challenge collides with `y`. -/
def f3Bad1 {F W DLR : Type} [BEq F] (getChal : DecodedBoundary → F) (y : F)
    (a : BoundaryRunView arity × (W ⊕ DLR)) : Bool :=
  match a.2 with
  | .inl _ => getChal a.1.2.1 == y
  | .inr _ => false

/-- Second-rerun bad event of `fork3Sha256Ack`: the new challenge collides with `y.1` or `y.2`. -/
def f3Bad2 {F W DLR : Type} [BEq F] (getChal : DecodedBoundary → F) (y : F × F)
    (a : BoundaryRunView arity × (W ⊕ DLR)) : Bool :=
  match a.2 with
  | .inl _ => getChal a.1.2.1 == y.1 || getChal a.1.2.1 == y.2
  | .inr _ => false

lemma f3_stage3_le {UserH F W DLR : Type} [BEq F] (pp : PublicParams arity UserH)
    (detProver : OracleComp NovaROSpec (Nat × Vector VestaFp arity × CompressedSNARK arity))
    (N_max : Nat) (getChal : DecodedBoundary → F)
    (v0 : BoundaryRunView arity) (w0 : W) (v1 : BoundaryRunView arity) (w1 : W)
    (FS : BoundaryRewindM arity (Option (BoundaryRunView arity × (W ⊕ DLR)))) :
    Pr{let x ← evalPureRew pp detProver N_max (FS >>= f3Stage3 getChal v0 w0 v1 w1)}[x.1 = none] ≤
      Pr{let x ← evalPureRew pp detProver N_max FS}[x.1 = none] +
      Pr{let x ← evalPureRew pp detProver N_max FS}[(match x.1 with
        | some a => f3Bad2 getChal (getChal v0.2.1, getChal v1.2.1) a
        | none => false) = true] := by
  classical
  let _ : MeasurableSpace (Option (BoundaryRunView arity × (W ⊕ DLR)) × ℕ) := ⊤
  rw [s4_prEvent_evalPureRew_bind pp detProver N_max FS _ (fun r => r = none),
    s4_prEvent_eq_lintegral_ite (evalPureRew pp detProver N_max FS)
      (fun x => x.1 = none),
    s4_prEvent_eq_lintegral_ite (evalPureRew pp detProver N_max FS) (fun x => (match x.1 with
        | some a => f3Bad2 getChal (getChal v0.2.1, getChal v1.2.1) a
        | none => false) = true),
    ← MeasureTheory.lintegral_add_left Measurable.of_discrete]
  refine MeasureTheory.lintegral_mono fun p => ?_
  rcases p with ⟨_ | ⟨v2, w2 | d2⟩, n⟩
  · simp [f3Stage3, evalPureRew_pure]
  · by_cases hc : (getChal v2.2.1 == getChal v0.2.1 || getChal v2.2.1 == getChal v1.2.1) = true
    · simp [f3Stage3, f3Bad2, evalPureRew_pure, hc]
    · simp [f3Stage3, f3Bad2, evalPureRew_pure, hc]
  · simp [f3Stage3, evalPureRew_pure]

lemma f3_stage2_le {UserH F W DLR : Type} [BEq F] (pp : PublicParams arity UserH)
    (detProver : OracleComp NovaROSpec (Nat × Vector VestaFp arity × CompressedSNARK arity))
    (N_max : Nat) (getSlot : DecodedBoundary → Nat) (getChal : DecodedBoundary → F)
    (inner : BoundaryRunView arity → BoundaryRewindM arity (Option (W ⊕ DLR)))
    (B : Nat) (v0 : BoundaryRunView arity) (w0 : W) :
    let FSd := evalPureRew pp detProver N_max (f3FS pp.shapePrimary pp.shapeSecondary getSlot inner B v0)
    let : MeasurableSpace (Option (BoundaryRunView arity × (W ⊕ DLR)) × ℕ) := ⊤
    Pr{let x ← evalPureRew pp detProver N_max (f3FS pp.shapePrimary pp.shapeSecondary getSlot inner B v0 >>=
        f3Stage2 pp.shapePrimary pp.shapeSecondary getSlot getChal inner B v0 w0)}[x.1 = none] ≤
      Pr{let x ← FSd}[x.1 = none] +
      Pr{let x ← FSd}[(match x.1 with
        | some a => f3Bad1 getChal (getChal v0.2.1) a
        | none => false) = true] +
      Pr{let x ← FSd}[x.1 = none] +
      ∫⁻ r : Option (BoundaryRunView arity × (W ⊕ DLR)) × ℕ,
        (match r.1 with
         | some (v1, .inl _) =>
            if getChal v1.2.1 == getChal v0.2.1 then 0
            else Pr{let x ← FSd}[(match x.1 with
              | some a => f3Bad2 getChal (getChal v0.2.1, getChal v1.2.1) a
              | none => false) = true]
         | _ => 0) ∂𝒟[FSd] := by
  classical
  intro FSd
  dsimp only
  let _ : MeasurableSpace (Option (BoundaryRunView arity × (W ⊕ DLR)) × ℕ) := ⊤
  set K := Pr{let x ← FSd}[x.1 = none] with hK
  let K' : Option (BoundaryRunView arity × (W ⊕ DLR)) × ℕ → ℝ≥0∞ := fun r =>
    match r.1 with
    | some (v1, .inl _) => if getChal v1.2.1 == getChal v0.2.1 then 0 else K
    | _ => 0
  have hK' : (∫⁻ r, K' r ∂𝒟[FSd]) ≤ K := by
    calc (∫⁻ r, K' r ∂𝒟[FSd]) ≤ ∫⁻ _r, K ∂𝒟[FSd] := by
          refine MeasureTheory.lintegral_mono fun r => ?_
          dsimp only [K']
          rcases r with ⟨_ | ⟨v1, w1 | d1⟩, n⟩
          · exact bot_le
          · dsimp only; split_ifs <;> simp
          · exact bot_le
      _ = K := by rw [MeasureTheory.lintegral_const, evalDist_apply_univ_eq_one, mul_one]
  refine le_trans ?_ (add_le_add (add_le_add le_rfl hK') le_rfl)
  rw [hK, s4_prEvent_evalPureRew_bind pp detProver N_max _ _ (fun r => r = none),
    s4_prEvent_eq_lintegral_ite FSd (fun x => x.1 = none),
    s4_prEvent_eq_lintegral_ite FSd (fun x => (match x.1 with
        | some a => f3Bad1 getChal (getChal v0.2.1) a
        | none => false) = true),
    ← MeasureTheory.lintegral_add_left Measurable.of_discrete,
    ← MeasureTheory.lintegral_add_left Measurable.of_discrete,
    ← MeasureTheory.lintegral_add_left Measurable.of_discrete]
  refine MeasureTheory.lintegral_mono fun r => ?_
  rcases r with ⟨_ | ⟨v1, w1 | d1⟩, n⟩
  · simp [f3Stage2, evalPureRew_pure]
  · by_cases hc : (getChal v1.2.1 == getChal v0.2.1) = true
    · simp [f3Stage2, f3Bad1, evalPureRew_pure, hc, K']
    · have h3 := f3_stage3_le pp detProver N_max getChal v0 w0 v1 w1
        (f3FS pp.shapePrimary pp.shapeSecondary getSlot inner B v0)
      simp only [f3Stage2, hc, Bool.false_eq_true, ↓reduceIte, f3Bad1, K']
      simpa using h3
  · simp [f3Stage2, evalPureRew_pure]

/-- Outer distribution of the first `fork3Sha256Ack` hit: the reference challenge, if the first
`inner` call returned a witness. -/
def f3Outer1 {UserH F W DLR : Type} (pp : PublicParams arity UserH)
    (detProver : OracleComp NovaROSpec (Nat × Vector VestaFp arity × CompressedSNARK arity))
    (N_max : Nat) (getChal : DecodedBoundary → F)
    (inner : BoundaryRunView arity → BoundaryRewindM arity (Option (W ⊕ DLR)))
    (v0 : BoundaryRunView arity) : ProbComp (Option F) :=
  (fun x => match x.1 with
    | some (.inl _) => some (getChal v0.2.1)
    | _ => none) <$> evalPureRew pp detProver N_max (inner v0)

/-- Outer distribution of the second `fork3Sha256Ack` hit: the pair of distinct challenges after a
successful first rerun. -/
def f3Outer2 {UserH F W DLR : Type} [BEq F] (pp : PublicParams arity UserH)
    (detProver : OracleComp NovaROSpec (Nat × Vector VestaFp arity × CompressedSNARK arity))
    (N_max : Nat) (getSlot : DecodedBoundary → Nat) (getChal : DecodedBoundary → F)
    (inner : BoundaryRunView arity → BoundaryRewindM arity (Option (W ⊕ DLR)))
    (B : Nat) (v0 : BoundaryRunView arity) : ProbComp (Option (F × F)) :=
  evalPureRew pp detProver N_max (inner v0) >>= fun x =>
    match x.1 with
    | some (.inl _) =>
        (fun r => match r.1 with
          | some (v1, .inl _) =>
              if getChal v1.2.1 == getChal v0.2.1 then none else some (getChal v0.2.1, getChal v1.2.1)
          | _ => none) <$>
          evalPureRew pp detProver N_max (f3FS pp.shapePrimary pp.shapeSecondary getSlot inner B v0)
    | _ => pure none

lemma f3Cont_isSome {UserH W DLR : Type} (pp : PublicParams arity UserH)
    (detProver : OracleComp NovaROSpec (Nat × Vector VestaFp arity × CompressedSNARK arity))
    (N_max : Nat) (inner : BoundaryRunView arity → BoundaryRewindM arity (Option (W ⊕ DLR)))
    (v : BoundaryRunView arity) :
    Pr{let x ← evalPureRew pp detProver N_max (f3Cont inner v)}[x.1.isSome] =
      Pr{let x ← evalPureRew pp detProver N_max (inner v)}[x.1.isSome] := by
  classical
  let _ : MeasurableSpace (Option (W ⊕ DLR) × ℕ) := ⊤
  have hDef : f3Cont inner v = (inner v >>= fun o => match o with
      | none => pure none | some out => pure (some (v, out))) := rfl
  rw [hDef, evalPureRew_bind, prEvent_bind_eq_lintegral_of_discrete,
    s4_prEvent_eq_lintegral_ite (evalPureRew pp detProver N_max (inner v)) (fun x => x.1.isSome = true)]
  refine MeasureTheory.lintegral_congr_ae (Filter.Eventually.of_forall fun p => ?_)
  rcases p with ⟨_ | out, n⟩ <;> simp [evalPureRew_pure]

lemma fork3_eq {F W DLR : Type} [BEq F]
    (shapePrim : R1CSShape VestaFp) (shapeSec : R1CSShape PallasFp)
    (getSlot : DecodedBoundary → Nat) (getChal : DecodedBoundary → F)
    (inner : BoundaryRunView arity → BoundaryRewindM arity (Option (W ⊕ DLR)))
    (B : Nat) (v0 : BoundaryRunView arity) (hLt : getSlot v0.2.1 < v0.2.2.2.length) :
    fork3Sha256Ack shapePrim shapeSec getSlot getChal inner B v0 =
      (inner v0 >>= fun x => match x with
        | none => pure none
        | some (.inr dlr) => pure (some (.inr dlr))
        | some (.inl w0) =>
            f3FS shapePrim shapeSec getSlot inner B v0 >>=
              f3Stage2 shapePrim shapeSec getSlot getChal inner B v0 w0) := by
  have hg : (!decide (getSlot v0.2.1 < v0.2.2.2.length)) = false := by simp [hLt]
  unfold fork3Sha256Ack
  simp only [hg, Bool.false_eq_true, ↓reduceIte]
  rfl

lemma f3_pointwise {UserH F W DLR : Type} [BEq F] (pp : PublicParams arity UserH)
    (detProver : OracleComp NovaROSpec (Nat × Vector VestaFp arity × CompressedSNARK arity))
    (N_max : Nat) (getSlot : DecodedBoundary → Nat) (getChal : DecodedBoundary → F)
    (inner : BoundaryRunView arity → BoundaryRewindM arity (Option (W ⊕ DLR)))
    (B : Nat) (v0 : BoundaryRunView arity) (hLt : getSlot v0.2.1 < v0.2.2.2.length) :
    let FSd := evalPureRew pp detProver N_max (f3FS pp.shapePrimary pp.shapeSecondary getSlot inner B v0)
    let : MeasurableSpace (Option F) := ⊤
    let : MeasurableSpace (Option (F × F)) := ⊤
    Pr{let x ← evalPureRew pp detProver N_max
        (fork3Sha256Ack pp.shapePrimary pp.shapeSecondary getSlot getChal inner B v0)}[x.1 = none] ≤
      Pr{let x ← evalPureRew pp detProver N_max (inner v0)}[x.1 = none] +
      Pr{let x ← evalPureRew pp detProver N_max (f3Cont inner v0)}[x.1.isSome] *
        Pr{let x ← FSd}[x.1 = none] +
      Pr{let x ← evalPureRew pp detProver N_max (f3Cont inner v0)}[x.1.isSome] *
        Pr{let x ← FSd}[x.1 = none] +
      (∫⁻ y : Option F, (match y with
        | none => 0
        | some yv => Pr{let x ← FSd}[(match x.1 with
            | some a => f3Bad1 getChal yv a
            | none => false) = true])
        ∂𝒟[f3Outer1 pp detProver N_max getChal inner v0]) +
      (∫⁻ y : Option (F × F), (match y with
        | none => 0
        | some yv => Pr{let x ← FSd}[(match x.1 with
            | some a => f3Bad2 getChal yv a
            | none => false) = true])
        ∂𝒟[f3Outer2 pp detProver N_max getSlot getChal inner B v0]) := by
  classical
  dsimp only
  let _ : MeasurableSpace (Option F) := ⊤
  let _ : MeasurableSpace (Option (F × F)) := ⊤
  let _ : MeasurableSpace (Option (W ⊕ DLR) × ℕ) := ⊤
  let _ : MeasurableSpace (Option (BoundaryRunView arity × (W ⊕ DLR)) × ℕ) := ⊤
  set FSd := evalPureRew pp detProver N_max (f3FS pp.shapePrimary pp.shapeSecondary getSlot inner B v0)
  rw [fork3_eq _ _ _ _ _ _ _ hLt, s4_prEvent_evalPureRew_bind pp detProver N_max _ _ (fun r => r = none),
    f3Cont_isSome,
    s4_prEvent_eq_lintegral_ite (evalPureRew pp detProver N_max (inner v0)) (fun x => x.1 = none),
    s4_prEvent_eq_lintegral_ite (evalPureRew pp detProver N_max (inner v0)) (fun x => x.1.isSome = true),
    ← MeasureTheory.lintegral_mul_const _ Measurable.of_discrete]
  unfold f3Outer1 f3Outer2
  rw [lintegral_evalDist_map_of_discrete, lintegral_evalDist_bind_of_discrete _ _ Measurable.of_discrete,
    ← MeasureTheory.lintegral_add_left Measurable.of_discrete,
    ← MeasureTheory.lintegral_add_left Measurable.of_discrete,
    ← MeasureTheory.lintegral_add_left Measurable.of_discrete,
    ← MeasureTheory.lintegral_add_left Measurable.of_discrete]
  refine MeasureTheory.lintegral_mono fun x => ?_
  rcases x with ⟨_ | (w0 | d0), n⟩
  · simp [evalPureRew_pure]
  · have h2 := f3_stage2_le pp detProver N_max getSlot getChal inner B v0 w0
    dsimp only at h2
    simp only [Option.isSome_some, ite_true, one_mul, reduceCtorEq, ite_false, zero_add]
    rw [lintegral_evalDist_map_of_discrete]
    refine le_trans h2 ?_
    dsimp only [FSd]
    refine add_le_add (le_of_eq (by ring)) (le_of_eq ?_)
    refine MeasureTheory.lintegral_congr_ae (Filter.Eventually.of_forall fun r => ?_)
    rcases r with ⟨_ | ⟨v1, w1 | d1⟩, m⟩
    · rfl
    · dsimp only; split_ifs <;> rfl
    · rfl
  · simp [evalPureRew_pure]

lemma f3Outer1_isSome_le {UserH F W DLR : Type} (pp : PublicParams arity UserH)
    (detProver : OracleComp NovaROSpec (Nat × Vector VestaFp arity × CompressedSNARK arity))
    (N_max : Nat) (getChal : DecodedBoundary → F)
    (inner : BoundaryRunView arity → BoundaryRewindM arity (Option (W ⊕ DLR)))
    (v0 : BoundaryRunView arity) :
    Pr{let y ← f3Outer1 pp detProver N_max getChal inner v0}[y.isSome] ≤
      Pr{let x ← evalPureRew pp detProver N_max (f3Cont inner v0)}[x.1.isSome] := by
  classical
  let _ : MeasurableSpace (Option (W ⊕ DLR) × ℕ) := ⊤
  rw [f3Cont_isSome, f3Outer1, prEvent_map_eq,
    s4_prEvent_eq_lintegral_ite (evalPureRew pp detProver N_max (inner v0)),
    s4_prEvent_eq_lintegral_ite (evalPureRew pp detProver N_max (inner v0))]
  refine MeasureTheory.lintegral_mono fun p => ?_
  rcases p with ⟨_ | (w | d), n⟩ <;> simp

lemma f3Outer2_isSome_le {UserH F W DLR : Type} [BEq F] (pp : PublicParams arity UserH)
    (detProver : OracleComp NovaROSpec (Nat × Vector VestaFp arity × CompressedSNARK arity))
    (N_max : Nat) (getSlot : DecodedBoundary → Nat) (getChal : DecodedBoundary → F)
    (inner : BoundaryRunView arity → BoundaryRewindM arity (Option (W ⊕ DLR)))
    (B : Nat) (v0 : BoundaryRunView arity) :
    Pr{let y ← f3Outer2 pp detProver N_max getSlot getChal inner B v0}[y.isSome] ≤
      Pr{let x ← evalPureRew pp detProver N_max (f3Cont inner v0)}[x.1.isSome] := by
  classical
  let _ : MeasurableSpace (Option (W ⊕ DLR) × ℕ) := ⊤
  rw [f3Cont_isSome, f3Outer2, prEvent_bind_eq_lintegral_of_discrete,
    s4_prEvent_eq_lintegral_ite (evalPureRew pp detProver N_max (inner v0))]
  refine MeasureTheory.lintegral_mono fun p => ?_
  rcases p with ⟨_ | (w | d), n⟩
  · simp
  · simp only [Option.isSome_some, ite_true]; exact prEvent_le_one _
  · simp

lemma fork3_fail_le_of_hits {Q N_max : Nat} {UserH F W DLR : Type} [BEq F]
    (pp : PublicParams arity UserH)
    (detProver : OracleComp NovaROSpec (Nat × Vector VestaFp arity × CompressedSNARK arity))
    (hQ : OracleComp.IsQueryBoundP detProver (fun _ => True) Q)
    (hQG : OracleComp.IsQueryBoundP (detCompressedSNARKROMGame pp detProver) (fun _ => True) N_max)
    (getSlot : DecodedBoundary → Nat) (getChal : DecodedBoundary → F)
    (hUniq : SlotUniqueAfterProver pp detProver (fun v => getSlot v.2.1))
    (hSlotLt : ∀ ω v, runView pp detProver ω = some v → getSlot v.2.1 < v.2.2.2.length)
    (inner : BoundaryRunView arity → BoundaryRewindM arity (Option (W ⊕ DLR)))
    (B : Nat) (hB : 0 < B)
    (guard : List NovaROAns → Prop) [DecidablePred guard]
    (goodPref : Nat → List NovaROAns → Prop)
    (hGood : ∀ ω v0, ω.length = N_max → guard ω → runView pp detProver ω = some v0 →
      goodPref (getSlot v0.2.1) (v0.2.2.2.take (getSlot v0.2.1 + 1)))
    (C1 C2 : ℝ≥0∞)
    (hHit1 : ∀ (j : Fin N_max) (pref : List NovaROAns) (y : F),
      pref.length = j.val + 1 → goodPref j.val pref →
      Pr{let x ← (evalPureRew pp detProver N_max
        (stage4RerunAt pp.shapePrimary pp.shapeSecondary pref
          (fun v' => getSlot v'.2.1 == j.val) (f3Cont inner)))}[
        (match x.1 with | some a => f3Bad1 getChal y a | none => false) = true] ≤ C1)
    (hHit2 : ∀ (j : Fin N_max) (pref : List NovaROAns) (y : F × F),
      pref.length = j.val + 1 → goodPref j.val pref →
      Pr{let x ← (evalPureRew pp detProver N_max
        (stage4RerunAt pp.shapePrimary pp.shapeSecondary pref
          (fun v' => getSlot v'.2.1 == j.val) (f3Cont inner)))}[
        (match x.1 with | some a => f3Bad2 getChal y a | none => false) = true] ≤ C2) :
    let : MeasurableSpace (List NovaROAns) := ⊤
    (∫⁻ ω : List NovaROAns,
      (if guard ω then
         match runView pp detProver ω with
         | none => 0
         | some v0 =>
             Pr{let x ← (evalPureRew pp detProver N_max
               (fork3Sha256Ack pp.shapePrimary pp.shapeSecondary getSlot getChal inner B v0))}[x.1 = none]
       else 0)
      ∂𝒟[sampleTape NovaROAns N_max]) ≤
    (∫⁻ ω : List NovaROAns,
      (match runView pp detProver ω with
       | none => 0
       | some v0 =>
           Pr{let x ← (evalPureRew pp detProver N_max (inner v0))}[x.1 = none])
      ∂𝒟[sampleTape NovaROAns N_max]) +
    (Q + 1 : ℝ≥0∞) * (C1 + C2 + 2 / (B : ℝ≥0∞)) := by
  dsimp only
  let _ : MeasurableSpace (List NovaROAns) := ⊤
  let _ : MeasurableSpace (Option F) := ⊤
  let _ : MeasurableSpace (Option (F × F)) := ⊤
  have hOk : ∀ b (v : BoundaryRunView arity), (getSlot v.2.1 == b) = true → getSlot v.2.1 = b :=
    fun _ _ h => beq_iff_eq.mp h
  have hExh := ack_firstSuccess_exhaust_le hQ hQG hUniq (fun b v => getSlot v.2.1 == b) hOk (f3Cont inner) B hB
  dsimp only at hExh
  have hH1 := ack_firstSuccess_hit_le hQ hQG hUniq (fun b v => getSlot v.2.1 == b) hOk (f3Cont inner)
    (f3Outer1 pp detProver N_max getChal inner)
    (fun v0 _ => f3Outer1_isSome_le pp detProver N_max getChal inner v0)
    (fun b pref _ => goodPref b pref) (f3Bad1 getChal) B C1
    (fun j pref y hL hG => by
      refine le_trans (le_of_eq (s4_prEvent_congr_pred _ fun x => ?_)) (hHit1 j pref y hL hG)
      cases x.1 <;> rfl)
  dsimp only at hH1
  have hH2 := ack_firstSuccess_hit_le hQ hQG hUniq (fun b v => getSlot v.2.1 == b) hOk (f3Cont inner)
    (f3Outer2 pp detProver N_max getSlot getChal inner B)
    (fun v0 _ => f3Outer2_isSome_le pp detProver N_max getSlot getChal inner B v0)
    (fun b pref _ => goodPref b pref) (f3Bad2 getChal) B C2
    (fun j pref y hL hG => by
      refine le_trans (le_of_eq (s4_prEvent_congr_pred _ fun x => ?_)) (hHit2 j pref y hL hG)
      cases x.1 <;> rfl)
  dsimp only at hH2
  have hNoneEq : ∀ (mx : ProbComp (Option (BoundaryRunView arity × (W ⊕ DLR)) × ℕ)),
      Pr{let x ← mx}[x.1 = none] = Pr{let x ← mx}[¬ x.1.isSome = true] := fun mx =>
    s4_prEvent_congr_pred mx fun x => by cases x.1 <;> simp
  have hPt : ∀ ω ∈ support (sampleTape NovaROAns N_max),
      (if guard ω then
         match runView pp detProver ω with
         | none => 0
         | some v0 =>
             Pr{let x ← (evalPureRew pp detProver N_max
               (fork3Sha256Ack pp.shapePrimary pp.shapeSecondary getSlot getChal inner B v0))}[x.1 = none]
       else 0) ≤
      (match runView pp detProver ω with
       | none => 0
       | some v0 => Pr{let x ← (evalPureRew pp detProver N_max (inner v0))}[x.1 = none]) +
      (match runView pp detProver ω with
       | none => 0
       | some v0 =>
           if (getSlot v0.2.1 == getSlot v0.2.1) = true ∧ getSlot v0.2.1 < v0.2.2.2.length then
             Pr{let x ← evalPureRew pp detProver N_max (f3Cont inner v0)}[x.1.isSome] *
               Pr{let x ← (evalPureRew pp detProver N_max
                 (VCVio.Algorithms.FirstSuccess.run
                   (stage4RerunAt pp.shapePrimary pp.shapeSecondary
                     (v0.2.2.2.take (getSlot v0.2.1 + 1)) (fun v' => getSlot v'.2.1 == getSlot v0.2.1) (f3Cont inner)) B))}[¬ x.1.isSome]
           else 0) +
      (match runView pp detProver ω with
       | none => 0
       | some v0 =>
           if (getSlot v0.2.1 == getSlot v0.2.1) = true ∧ getSlot v0.2.1 < v0.2.2.2.length then
             Pr{let x ← evalPureRew pp detProver N_max (f3Cont inner v0)}[x.1.isSome] *
               Pr{let x ← (evalPureRew pp detProver N_max
                 (VCVio.Algorithms.FirstSuccess.run
                   (stage4RerunAt pp.shapePrimary pp.shapeSecondary
                     (v0.2.2.2.take (getSlot v0.2.1 + 1)) (fun v' => getSlot v'.2.1 == getSlot v0.2.1) (f3Cont inner)) B))}[¬ x.1.isSome]
           else 0) +
      (match runView pp detProver ω with
       | none => 0
       | some v0 =>
           if (getSlot v0.2.1 == getSlot v0.2.1) = true ∧ getSlot v0.2.1 < v0.2.2.2.length then
             ∫⁻ y : Option F,
               (match y with
                | none => 0
                | some yv =>
                    letI : Decidable (goodPref (getSlot v0.2.1) (v0.2.2.2.take (getSlot v0.2.1 + 1))) :=
                      Classical.propDecidable _
                    if goodPref (getSlot v0.2.1) (v0.2.2.2.take (getSlot v0.2.1 + 1)) then
                      Pr{let x ← (evalPureRew pp detProver N_max
                        (VCVio.Algorithms.FirstSuccess.run
                          (stage4RerunAt pp.shapePrimary pp.shapeSecondary
                            (v0.2.2.2.take (getSlot v0.2.1 + 1)) (fun v' => getSlot v'.2.1 == getSlot v0.2.1) (f3Cont inner)) B))}[
                        Option.elim x.1 false (f3Bad1 getChal yv) = true]
                    else 0)
               ∂𝒟[f3Outer1 pp detProver N_max getChal inner v0]
           else 0) +
      (match runView pp detProver ω with
       | none => 0
       | some v0 =>
           if (getSlot v0.2.1 == getSlot v0.2.1) = true ∧ getSlot v0.2.1 < v0.2.2.2.length then
             ∫⁻ y : Option (F × F),
               (match y with
                | none => 0
                | some yv =>
                    letI : Decidable (goodPref (getSlot v0.2.1) (v0.2.2.2.take (getSlot v0.2.1 + 1))) :=
                      Classical.propDecidable _
                    if goodPref (getSlot v0.2.1) (v0.2.2.2.take (getSlot v0.2.1 + 1)) then
                      Pr{let x ← (evalPureRew pp detProver N_max
                        (VCVio.Algorithms.FirstSuccess.run
                          (stage4RerunAt pp.shapePrimary pp.shapeSecondary
                            (v0.2.2.2.take (getSlot v0.2.1 + 1)) (fun v' => getSlot v'.2.1 == getSlot v0.2.1) (f3Cont inner)) B))}[
                        Option.elim x.1 false (f3Bad2 getChal yv) = true]
                    else 0)
               ∂𝒟[f3Outer2 pp detProver N_max getSlot getChal inner B v0]
           else 0) := by
    intro ω hω
    have hLen := sampleTape_length NovaROAns N_max hω
    by_cases hg : guard ω
    · simp only [hg, ite_true]
      cases hRun : runView pp detProver ω with
      | none => simp
      | some v0 =>
          have hLt := hSlotLt ω v0 hRun
          have hG0 := hGood ω v0 hLen hg hRun
          have hp := f3_pointwise pp detProver N_max getSlot getChal inner B v0 hLt
          dsimp only at hp ⊢
          simp only [beq_self_eq_true, hLt, and_self, ite_true]
          refine le_trans hp (le_of_eq ?_)
          simp only [f3FS, hNoneEq]
          congr 1
          · congr 1
            refine MeasureTheory.lintegral_congr_ae (Filter.Eventually.of_forall fun y => ?_)
            cases y with
            | none => rfl
            | some yv =>
                simp only [hG0, ite_true]
                exact s4_prEvent_congr_pred _ fun x => by cases x.1 <;> rfl
          · refine MeasureTheory.lintegral_congr_ae (Filter.Eventually.of_forall fun y => ?_)
            cases y with
            | none => rfl
            | some yv =>
                simp only [hG0, ite_true]
                exact s4_prEvent_congr_pred _ fun x => by cases x.1 <;> rfl
    · simp only [hg, ite_false]; exact bot_le
  have hH1' : (∫⁻ ω : List NovaROAns,
      (match runView pp detProver ω with
       | none => 0
       | some v0 =>
           if (getSlot v0.2.1 == getSlot v0.2.1) = true ∧ getSlot v0.2.1 < v0.2.2.2.length then
             ∫⁻ y : Option F,
               (match y with
                | none => 0
                | some yv =>
                    letI : Decidable (goodPref (getSlot v0.2.1) (v0.2.2.2.take (getSlot v0.2.1 + 1))) :=
                      Classical.propDecidable _
                    if goodPref (getSlot v0.2.1) (v0.2.2.2.take (getSlot v0.2.1 + 1)) then
                      Pr{let x ← (evalPureRew pp detProver N_max
                        (VCVio.Algorithms.FirstSuccess.run
                          (stage4RerunAt pp.shapePrimary pp.shapeSecondary
                            (v0.2.2.2.take (getSlot v0.2.1 + 1)) (fun v' => getSlot v'.2.1 == getSlot v0.2.1) (f3Cont inner)) B))}[
                        Option.elim x.1 false (f3Bad1 getChal yv) = true]
                    else 0)
               ∂𝒟[f3Outer1 pp detProver N_max getChal inner v0]
           else 0)
      ∂𝒟[sampleTape NovaROAns N_max]) ≤ (Q + 1 : ℝ≥0∞) * C1 := by
    refine le_trans (le_of_eq (MeasureTheory.lintegral_congr_ae (Filter.Eventually.of_forall fun ω => ?_))) hH1
    dsimp only
    cases runView pp detProver ω with
    | none => rfl
    | some v0 =>
        dsimp only
        by_cases hc : (getSlot v0.2.1 == getSlot v0.2.1) = true ∧ getSlot v0.2.1 < v0.2.2.2.length
        · simp only [hc]
          refine MeasureTheory.lintegral_congr_ae (Filter.Eventually.of_forall fun y => ?_)
          dsimp only
          cases y with
          | none => rfl
          | some yv =>
              dsimp only
              by_cases hg : goodPref (getSlot v0.2.1) (v0.2.2.2.take (getSlot v0.2.1 + 1))
              · simp only [hg, ite_true]
                exact s4_prEvent_congr_pred _ fun x => by cases x.1 <;> rfl
              · simp only [hg, ite_false]
        · simp only [hc, ite_false]
  have hH2' : (∫⁻ ω : List NovaROAns,
      (match runView pp detProver ω with
       | none => 0
       | some v0 =>
           if (getSlot v0.2.1 == getSlot v0.2.1) = true ∧ getSlot v0.2.1 < v0.2.2.2.length then
             ∫⁻ y : Option (F × F),
               (match y with
                | none => 0
                | some yv =>
                    letI : Decidable (goodPref (getSlot v0.2.1) (v0.2.2.2.take (getSlot v0.2.1 + 1))) :=
                      Classical.propDecidable _
                    if goodPref (getSlot v0.2.1) (v0.2.2.2.take (getSlot v0.2.1 + 1)) then
                      Pr{let x ← (evalPureRew pp detProver N_max
                        (VCVio.Algorithms.FirstSuccess.run
                          (stage4RerunAt pp.shapePrimary pp.shapeSecondary
                            (v0.2.2.2.take (getSlot v0.2.1 + 1)) (fun v' => getSlot v'.2.1 == getSlot v0.2.1) (f3Cont inner)) B))}[
                        Option.elim x.1 false (f3Bad2 getChal yv) = true]
                    else 0)
               ∂𝒟[f3Outer2 pp detProver N_max getSlot getChal inner B v0]
           else 0)
      ∂𝒟[sampleTape NovaROAns N_max]) ≤ (Q + 1 : ℝ≥0∞) * C2 := by
    refine le_trans (le_of_eq (MeasureTheory.lintegral_congr_ae (Filter.Eventually.of_forall fun ω => ?_))) hH2
    dsimp only
    cases runView pp detProver ω with
    | none => rfl
    | some v0 =>
        dsimp only
        by_cases hc : (getSlot v0.2.1 == getSlot v0.2.1) = true ∧ getSlot v0.2.1 < v0.2.2.2.length
        · simp only [hc]
          refine MeasureTheory.lintegral_congr_ae (Filter.Eventually.of_forall fun y => ?_)
          dsimp only
          cases y with
          | none => rfl
          | some yv =>
              dsimp only
              by_cases hg : goodPref (getSlot v0.2.1) (v0.2.2.2.take (getSlot v0.2.1 + 1))
              · simp only [hg, ite_true]
                exact s4_prEvent_congr_pred _ fun x => by cases x.1 <;> rfl
              · simp only [hg, ite_false]
        · simp only [hc, ite_false]
  refine le_trans (MeasureTheory.lintegral_mono_ae
    (evalDist.ae_of_forall_mem_support _ _ MeasurableSet.of_discrete hPt)) ?_
  rw [MeasureTheory.lintegral_add_left Measurable.of_discrete,
    MeasureTheory.lintegral_add_left Measurable.of_discrete,
    MeasureTheory.lintegral_add_left Measurable.of_discrete,
    MeasureTheory.lintegral_add_left Measurable.of_discrete]
  refine le_trans (add_le_add (add_le_add (add_le_add (add_le_add le_rfl hExh) hExh) hH1') hH2') (le_of_eq ?_)
  rw [mul_add, mul_add, ← mul_div_assoc]
  have h2 : (Q + 1 : ℝ≥0∞) * 2 / (B : ℝ≥0∞) =
      (Q + 1 : ℝ≥0∞) / (B : ℝ≥0∞) + (Q + 1 : ℝ≥0∞) / (B : ℝ≥0∞) := by
    rw [mul_two, ENNReal.add_div]
  rw [h2]; ring

end Fork3

/-! ### Prefill Bridge: `lazyPrefillROImpl` → `PureBoundaryTrace` → `firstAcceptedFromTape` -/

section PrefillBridge

/-- `TapeInv` is preserved when extending the tape strictly beyond `st.2.2.size`. -/
lemma tapeInv_of_prefix {t₁ t₂ : List NovaROAns}
    {st : DetROState NovaROSpec.Domain NovaROAns NovaROSpec}
    (hInv : TapeInv projNovaROAns t₁ st)
    (hAgree : ∀ i < st.2.2.size, t₂[i]?.getD default = t₁[i]?.getD default) :
    TapeInv projNovaROAns t₂ st := by
  rcases hInv with ⟨h1, h2, h3, h4⟩
  refine ⟨h1, fun q b hb => ?_, fun i hi => ?_, h4⟩
  · rcases h2 q b hb with ⟨hlt, hArr, hC⟩
    rw [hAgree b hlt]
    exact ⟨hlt, hArr, hC⟩
  · rw [hAgree i hi]
    exact h3 i hi

/-- Every outcome in the support of `lazyPrefillROImpl` equals running `detStepROTape` on its
own realized answer tape, and extends the starting realized tape as a list prefix. -/
lemma lazyPrefillROImpl_support_eq_detStepROTape {γ : Type}
    (prefill : NovaROSpec.Domain → Option NovaROAns)
    (oa : OracleComp NovaROSpec γ) (st : DetROState NovaROSpec.Domain NovaROAns NovaROSpec)
    {res : γ × DetROState NovaROSpec.Domain NovaROAns NovaROSpec}
    (hMem : res ∈ support ((simulateQ (lazyPrefillROImpl prefill) oa).run st)) :
    st.2.2.toList <+: res.2.2.2.toList ∧
    res = ((simulateQ (detStepROTape projNovaROAns res.2.2.2.toList) oa).run st).run := by
  induction oa using OracleComp.inductionOn generalizing st with
  | pure x =>
      simp only [simulateQ_pure, StateT.run_pure, support_pure, Set.mem_singleton_iff] at hMem
      subst hMem
      exact ⟨List.prefix_refl _, rfl⟩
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
          obtain ⟨hPref, hRun⟩ := ih v0 st hRest
          refine ⟨hPref, ?_⟩
          rw [simulateQ_query_bind_apply, StateT.run_bind, Id.run_bind]
          have hDet := detStepROTape_eq_cached projNovaROAns res.2.2.2.toList q st hC
          change res = Id.run (StateT.run (simulateQ (detStepROTape projNovaROAns res.2.2.2.toList)
            (k (StateT.run (detStepROTape projNovaROAns res.2.2.2.toList q) st).1))
            (StateT.run (detStepROTape projNovaROAns res.2.2.2.toList q) st).2)
          rw [hDet]
          exact hRun
      | none =>
          have hFresh : ∀ a0 : NovaROAns,
              v = projNovaROAns q a0 →
              st1 = (st.1.cacheQuery q (projNovaROAns q a0),
                Function.update st.2.1 q (some st.2.2.size), st.2.2.push a0) →
              st.2.2.toList <+: res.2.2.2.toList ∧
              res = ((simulateQ (detStepROTape projNovaROAns res.2.2.2.toList)
                (liftM (OracleSpec.query q) >>= k)).run st).run := by
            intro a0 hv hst1
            subst hv; subst hst1
            have hList1 : (st.2.2.push a0).toList = st.2.2.toList ++ [a0] := Array.toList_push ..
            obtain ⟨hPref1, hRun1⟩ := ih (projNovaROAns q a0) _ hRest
            rw [hList1] at hPref1
            rcases hPref1 with ⟨tail, hTail⟩
            refine ⟨⟨a0 :: tail, by simpa [List.append_assoc] using hTail⟩, ?_⟩
            have hAtSz : res.2.2.2.toList[st.2.2.size]?.getD default = a0 := by
              rw [← hTail, List.append_assoc]
              have hL : st.2.2.toList.length = st.2.2.size := Array.length_toList
              rw [← hL, List.getElem?_append_right le_rfl, Nat.sub_self]; rfl
            rw [simulateQ_query_bind_apply, StateT.run_bind, Id.run_bind]
            have hDet := detStepROTape_eq_fresh projNovaROAns res.2.2.2.toList q st hC
            change res = Id.run (StateT.run (simulateQ (detStepROTape projNovaROAns res.2.2.2.toList)
              (k (StateT.run (detStepROTape projNovaROAns res.2.2.2.toList q) st).1))
              (StateT.run (detStepROTape projNovaROAns res.2.2.2.toList q) st).2)
            rw [hDet, hAtSz]
            exact hRun1
          cases hP : prefill q with
          | some a0 =>
              have hS : (lazyPrefillROImpl prefill q).run st =
                  pure (projNovaROAns q a0,
                    (st.1.cacheQuery q (projNovaROAns q a0),
                      Function.update st.2.1 q (some st.2.2.size), st.2.2.push a0)) := by
                simp [lazyPrefillROImpl, hC, hP]
              rw [hS, support_pure, Set.mem_singleton_iff] at hStep
              injection hStep with hv hst1
              exact hFresh a0 hv hst1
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
              injection hEq with hv hst1
              exact hFresh a0 hv hst1

/-- Combining `detPrefixRun` with `lazyPrefillROImpl_support_eq_detStepROTape`: any support outcome
of the pre-filled continuation equals `runDetState` on its own realized tape `res.2.2.2.toList`,
which starts with `pref`. -/
lemma lazyPrefill_support_eq_runDetState {γ : Type}
    (pref : List NovaROAns) (oa : OracleComp NovaROSpec γ)
    {rem : OracleComp NovaROSpec γ} {stP : DetROState NovaROSpec.Domain NovaROAns NovaROSpec}
    (hRun : detPrefixRun pref oa (∅, fun _ => none, #[]) = .inr (rem, stP))
    (prefill : NovaROSpec.Domain → Option NovaROAns)
    {res : γ × DetROState NovaROSpec.Domain NovaROAns NovaROSpec}
    (hMem : res ∈ support ((simulateQ (lazyPrefillROImpl prefill) rem).run stP)) :
    pref <+: res.2.2.2.toList ∧
    res = runDetState projNovaROAns res.2.2.2.toList oa (∅, fun _ => none, #[]) := by
  have hReal : stP.2.2.toList = pref := by
    have h := detPrefixRun_realized_eq pref oa (∅, fun _ => none, #[]) (by simp) (by simp)
    rw [hRun] at h; exact h.2
  obtain ⟨hPref, hEqRem⟩ := lazyPrefillROImpl_support_eq_detStepROTape prefill rem stP hMem
  rw [hReal] at hPref
  rcases hPref with ⟨tail, hTail⟩
  refine ⟨⟨tail, hTail⟩, ?_⟩
  have hFull := detPrefixRun_eq_detStepROTape pref tail oa (∅, fun _ => none, #[]) (by simp)
  rw [hRun] at hFull
  change res = ((simulateQ (detStepROTape projNovaROAns res.2.2.2.toList) oa).run (∅, fun _ => none, #[])).run
  rw [← hTail] at hEqRem ⊢
  exact hEqRem.trans hFull.2.symm

/-- Prefix-truncated agreement of `romSampleFromBase` with `firstAcceptedFromTape`: if the first
`M ≤ rem` expand queries agree with `tapeB`, and (when `M < rem`) query `M` already had birth
`≤ minBirth`, then `decodeSampleFromBase` succeeding forces `firstAcceptedFromTape ... M tapeB`
to succeed with the exact decoded value `val`. -/
lemma romSampleFromBase_eq_firstAccepted_prefix {F : Type}
    (modLimbs : Limbs4) (ofCanonical : Limbs4 → F) (fallback : F)
    (nonZero : Bool) (minBirth : Nat) (seed : Digest32) (tape : List NovaROAns)
    {stV : DetROState NovaROSpec.Domain NovaROAns NovaROSpec}
    {logV : Array NovaROSpec.Domain}
    (hInvV : TapeInv projNovaROAns tape stV)
    (hAllSome : ∀ q ∈ logV.toList, ∃ b, stV.2.1 q = some b) :
    ∀ (M rem : Nat) (_hM : M ≤ rem) (ctr : UInt64) (tapeB : List NovaROAns) (hLen : M ≤ tapeB.length),
      (∀ j (hj : j < M),
        let q : NovaROSpec.Domain := Sum.inl (encodeExpandQueryBytes transcriptExpandDomainTag
          seed (ctr + UInt64.ofNat j))
        stV.1 q = none ∨ stV.1 q = some (tapeB[j]'(by omega)).1) →
      (M < rem → ∃ s ≤ minBirth,
        stV.2.1 (Sum.inl (encodeExpandQueryBytes transcriptExpandDomainTag seed (ctr + UInt64.ofNat M))) = some s) →
      ∀ (log₀ : Array NovaROSpec.Domain) (st₀ : DetROState NovaROSpec.Domain NovaROAns NovaROSpec)
        {x : F} {nextCtr : UInt64} {log₁ : Array NovaROSpec.Domain}
        {st₁ : DetROState NovaROSpec.Domain NovaROAns NovaROSpec}
        {val : F} {pos' : Nat},
        TapeInv projNovaROAns tape st₀ →
        ((simulateQ (detLogShaImpl projNovaROAns tape)
          (romSampleFromBase modLimbs ofCanonical fallback nonZero transcriptExpandDomainTag seed ctr rem)).run log₀).run st₀ =
          (((x, nextCtr), log₁), st₁) →
        DetTraceExtends projNovaROAns tape st₁ stV log₁ logV →
        decodeSampleFromBase modLimbs ofCanonical nonZero minBirth
          (logV.toList.filterMap stV.2.1) stV.2.2.toList log₀.size rem = some (val, pos') →
        ∃ rest, firstAcceptedFromTape modLimbs ofCanonical nonZero M tapeB = some (val, rest)
  | 0, 0, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hDec => by
      simp [decodeSampleFromBase] at hDec
  | 0, rem + 1, _, ctr, _, _, _, hStop, log₀, st₀, _, _, _, _, _, pos', hInv0, hRun, hExt, hDec => by
      rcases hStop (Nat.zero_lt_succ rem) with ⟨s, hsLe, hsEq⟩
      have hSpec := decodeSampleFromBase_spec modLimbs ofCanonical fallback nonZero minBirth
        transcriptExpandDomainTag seed tape hAllSome (rem + 1) ctr log₀ st₀ hInv0 hRun hExt hDec
      have hPos : 0 < pos' - log₀.size := by have := hSpec.2.2.1; omega
      rcases hSpec.2.2.2 0 hPos with ⟨b', _, _, hbQ, hbGt⟩
      rw [hbQ] at hsEq
      injection hsEq with hEq
      omega
  | M + 1, 0, hM, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _ => by omega
  | M + 1, rem + 1, hM, ctr, [], hLen, _, _, _, _, _, _, _, _, _, _, _, _, _, _ => by simp at hLen
  | M + 1, rem + 1, hM, ctr, a :: restB, hLen, hAgree, hStop,
      log₀, st₀, x, nextCtr, log₁, st₁, val, pos', hInv0, hRun, hExt, hDec => by
      set q : NovaROSpec.Domain := Sum.inl (encodeExpandQueryBytes transcriptExpandDomainTag seed ctr)
      rw [romSampleFromBase_succ, detLogShaImpl_bind] at hRun
      have hQExt := detLogShaImpl_extends projNovaROAns tape
        (liftM (OracleSpec.query (spec := Sha256ROSpec) (encodeExpandQueryBytes transcriptExpandDomainTag seed ctr)))
        log₀ hInv0
      have hStep := detLogShaImpl_query projNovaROAns tape (encodeExpandQueryBytes transcriptExpandDomainTag seed ctr) log₀ st₀
      cases hD : StateT.run (detStepROTape projNovaROAns tape q) st₀ with
      | mk d stMid =>
        have hMid : ((simulateQ (detLogShaImpl projNovaROAns tape)
            (liftM (OracleSpec.query (spec := Sha256ROSpec) (encodeExpandQueryBytes transcriptExpandDomainTag seed ctr)))).run log₀).run st₀ =
            (((d : Digest32), log₀.push q), stMid) := by
          rw [hD] at hStep; exact hStep
        rw [hMid] at hRun hQExt; dsimp only at hRun
        have hInvMid : TapeInv projNovaROAns tape stMid := hQExt.1.2.1
        have hSpec := decodeSampleFromBase_spec modLimbs ofCanonical fallback nonZero minBirth
          transcriptExpandDomainTag seed tape hAllSome (rem + 1) ctr log₀ st₀ hInv0
          (by rw [romSampleFromBase_succ, detLogShaImpl_bind, hMid]; exact hRun) hExt hDec
        rcases hSpec.2.2.2 0 (by have := hSpec.2.2.1; omega) with ⟨b0, hb0Lt, hb0Slot, hb0Q, hb0Gt⟩
        have hCtr0 : ctr + UInt64.ofNat 0 = ctr := by simp
        rw [hCtr0] at hb0Q
        have hStV_q := hInvV.2.1 q b0 hb0Q
        have hAns0 : stV.2.2.toList[b0]? = some (tape[b0]?.getD default) := by simpa using hStV_q.2.1
        have hAgr0 := hAgree 0 (Nat.zero_lt_succ M)
        dsimp only at hAgr0
        rw [hCtr0] at hAgr0
        have hDigEq : (tape[b0]?.getD default).1 = a.1 := by
          rcases hAgr0 with hNone | hSome
          · rw [hStV_q.2.2] at hNone; cases hNone
          · rw [hStV_q.2.2] at hSome; injection hSome
        dsimp only [decodeSampleFromBase] at hDec
        rw [Nat.add_zero] at hb0Slot
        rw [hb0Slot] at hDec
        simp only [Option.bind_eq_bind, Option.bind_some, hb0Gt, decide_true, Bool.not_true,
          Bool.false_eq_true, ↓reduceIte, hAns0] at hDec
        dsimp only [firstAcceptedFromTape, digestAccepted]
        rw [← hDigEq]
        by_cases hAcc : (Limbs4.lt (bytesTo255BitLimbs4 (tape[b0]?.getD default).1.toByteArray) modLimbs &&
            (!nonZero || !limbs4IsZero (bytesTo255BitLimbs4 (tape[b0]?.getD default).1.toByteArray))) = true
        · simp only [hAcc, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hDec ⊢
          exact ⟨restB, hDec.1, rfl⟩
        · have hAccF : (Limbs4.lt (bytesTo255BitLimbs4 (tape[b0]?.getD default).1.toByteArray) modLimbs &&
              (!nonZero || !limbs4IsZero (bytesTo255BitLimbs4 (tape[b0]?.getD default).1.toByteArray))) = false :=
            Bool.eq_false_iff.mpr hAcc
          simp only [hAccF, Bool.false_eq_true, ↓reduceIte] at hDec ⊢
          have hdEq : d = (tape[b0]?.getD default).1 := by
            have hMidV : stMid.2.1 q = some b0 → stMid.1 q = some d → d = (tape[b0]?.getD default).1 := by
              intro hbMid hqMid
              have h1 := hInvMid.2.1 q b0 hbMid
              rw [hqMid] at h1; injection h1.2.2
            have hExtMidV : DetTraceExtends projNovaROAns tape stMid stV (log₀.push q) logV := by
              have hER := detLogShaImpl_extends projNovaROAns tape
                (if Limbs4.lt (bytesTo255BitLimbs4 d.toByteArray) modLimbs &&
                    (!nonZero || !limbs4IsZero (bytesTo255BitLimbs4 d.toByteArray)) then
                  pure (ofCanonical (bytesTo255BitLimbs4 d.toByteArray), ctr + 1)
                else romSampleFromBase modLimbs ofCanonical fallback nonZero transcriptExpandDomainTag seed (ctr + 1) rem)
                (log₀.push q) hInvMid
              rw [hRun] at hER
              exact detTraceExtends_trans hER.1 hExt
            cases hC0 : st₀.1 q with
            | some d0 =>
                rw [detStepROTape_eq_cached projNovaROAns tape q st₀ hC0] at hD
                rcases Prod.mk.inj hD with ⟨rfl, rfl⟩
                have hB0 : (st₀.2.1 q).isSome = true := (hInv0.1 q).mpr (by simp [hC0])
                obtain ⟨b', hb'⟩ := Option.isSome_iff_exists.mp hB0
                have hb'V := (hExtMidV.2.2.2.2 q b' hb').1
                rw [hb0Q] at hb'V; injection hb'V with hbEq; subst hbEq
                exact hMidV hb' hC0
            | none =>
                rw [detStepROTape_eq_fresh projNovaROAns tape q st₀ hC0] at hD
                rcases Prod.mk.inj hD with ⟨rfl, rfl⟩
                have hb' : (Function.update st₀.2.1 q (some st₀.2.2.size)) q = some st₀.2.2.size := by simp
                have hb'V := (hExtMidV.2.2.2.2 q st₀.2.2.size hb').1
                rw [hb0Q] at hb'V; injection hb'V with hbEq; subst hbEq
                exact hMidV hb' (by simp [OracleSpec.QueryCache.cacheQuery])
          rw [hdEq, hAccF] at hRun
          simp only [Bool.false_eq_true, ↓reduceIte] at hRun
          have hAgree' : ∀ j (hj : j < M),
              let q' : NovaROSpec.Domain := Sum.inl (encodeExpandQueryBytes transcriptExpandDomainTag
                seed ((ctr + 1) + UInt64.ofNat j))
              stV.1 q' = none ∨ stV.1 q' = some (restB[j]'(by simp at hLen; omega)).1 := by
            intro j hj
            dsimp only
            rw [uint64_add_one_add_ofNat]
            simpa using hAgree (j + 1) (Nat.succ_lt_succ hj)
          have hStop' : M < rem → ∃ s ≤ minBirth,
              stV.2.1 (Sum.inl (encodeExpandQueryBytes transcriptExpandDomainTag seed
                ((ctr + 1) + UInt64.ofNat M))) = some s := by
            intro hLt
            rw [uint64_add_one_add_ofNat]
            exact hStop (Nat.succ_lt_succ hLt)
          have hDec' : decodeSampleFromBase modLimbs ofCanonical nonZero minBirth
              (logV.toList.filterMap stV.2.1) stV.2.2.toList (log₀.push q).size rem = some (val, pos') := by
            simpa [Array.size_push] using hDec
          exact romSampleFromBase_eq_firstAccepted_prefix modLimbs ofCanonical fallback nonZero minBirth seed tape
            hInvV hAllSome M rem (by omega) (ctr + 1) restB (by simp at hLen; omega) hAgree' hStop'
            (log₀.push q) stMid hInvMid hRun hExt hDec'

/-- Prefix-truncated agreement of `tapeB` with `stV.1` on the first `M ≤ transcriptSqueezeMaxAttempts`
expand queries of ratchet slot `b`, with query `M` (when `M < transcriptSqueezeMaxAttempts`)
having birth `≤ b`. -/
def TapeAgreesOnSlotPrefix (stV : DetROState NovaROSpec.Domain NovaROAns NovaROSpec)
    (b M : Nat) (tapeB : List NovaROAns) : Prop :=
  M ≤ transcriptSqueezeMaxAttempts ∧
  (∃ hLen : M ≤ tapeB.length,
    ∀ j (hj : j < M),
      let q : NovaROSpec.Domain := Sum.inl (encodeExpandQueryBytes transcriptExpandDomainTag
        (stV.2.2.toList[b]?.getD default).1 (UInt64.ofNat j))
      stV.1 q = none ∨ stV.1 q = some (tapeB[j]'(by omega)).1) ∧
  (M < transcriptSqueezeMaxAttempts →
    ∃ s ≤ b, stV.2.1 (Sum.inl (encodeExpandQueryBytes transcriptExpandDomainTag
      (stV.2.2.toList[b]?.getD default).1 (UInt64.ofNat M))) = some s)

/-- A decoded challenge `val` at ratchet slot `b` matches `firstAcceptedFromTape ... M tapeB` for
every prefix-truncated agreeing tape `(M, tapeB)`. -/
def SqueezeMatchesTape {F : Type} (modLimbs : Limbs4) (ofCanonical : Limbs4 → F) (nonZero : Bool)
    (stV : DetROState NovaROSpec.Domain NovaROAns NovaROSpec) (b : Nat) (val : F) : Prop :=
  ∀ M tapeB, TapeAgreesOnSlotPrefix stV b M tapeB →
    ∃ rest, firstAcceptedFromTape modLimbs ofCanonical nonZero M tapeB = some (val, rest)

/-- All Stage-4 challenges (`alpha, w, us[j], c`) of a `DecodedSpartan` match `firstAcceptedFromTape`. -/
structure SpartanStage4MatchesTape {F : Type} [Zero F] (modLimbs : Limbs4) (ofCanonical : Limbs4 → F)
    (shape : R1CSShape F) (stV : DetROState NovaROSpec.Domain NovaROAns NovaROSpec)
    (sp : DecodedSpartan F) : Prop where
  alpha : SqueezeMatchesTape modLimbs ofCanonical false stV sp.alphaSlot sp.alpha
  w : SqueezeMatchesTape modLimbs ofCanonical true stV sp.wSlot sp.w
  us : ∀ idx, idx < shape.numRoundsK →
    SqueezeMatchesTape modLimbs ofCanonical true stV (sp.uSlots.getD idx 0) (sp.us.getD idx 0)
  c : SqueezeMatchesTape modLimbs ofCanonical false stV sp.cSlot sp.c

lemma detLogShaImpl_squeezeWith_matches {F : Type}
    (modLimbs : Limbs4) (ofCanonical : Limbs4 → F) (fallback : F) (nonZero : Bool)
    (tape : List NovaROAns) (tr : ROTranscript) (label : String)
    (log₀ : Array NovaROSpec.Domain) {st₀ st₁ stV : DetROState NovaROSpec.Domain NovaROAns NovaROSpec}
    {log₁ logV : Array NovaROSpec.Domain} {x : F} {tr' : ROTranscript}
    (hInv : TapeInv projNovaROAns tape st₀)
    (hAllSome : ∀ q ∈ logV.toList, ∃ b, stV.2.1 q = some b)
    (hRun : ((simulateQ (detLogShaImpl projNovaROAns tape)
      (ROTranscript.squeezeWith modLimbs ofCanonical fallback nonZero tr label)).run log₀).run st₀ =
      (((x, tr'), log₁), st₁))
    (hExt : DetTraceExtends projNovaROAns tape st₁ stV log₁ logV)
    {b : Nat} {val : F} {pos' : Nat}
    (hDec : decodeSqueeze modLimbs ofCanonical fallback nonZero
      (logV.toList.filterMap stV.2.1) stV.2.2.toList log₀.size = some (b, val, pos')) :
    SqueezeMatchesTape modLimbs ofCanonical nonZero stV b val := by
  intro M tapeB ⟨hM, ⟨hLen, hAgree⟩, hStop⟩
  dsimp only [ROTranscript.squeezeWith] at hRun
  rw [detLogShaImpl_bind] at hRun
  cases hR : ((simulateQ (detLogShaImpl projNovaROAns tape) (tr.ratchet label)).run log₀).run st₀ with
  | mk r1 stR =>
    rcases r1 with ⟨⟨seed, trR⟩, logR⟩
    have hRatExt := detLogShaImpl_extends projNovaROAns tape (tr.ratchet label) log₀ hInv
    rw [hR] at hRatExt hRun
    dsimp only at hRun
    rw [detLogShaImpl_bind] at hRun
    cases hS : ((simulateQ (detLogShaImpl projNovaROAns tape)
        (romSampleFromBase modLimbs ofCanonical fallback nonZero
          transcriptExpandDomainTag seed 0 transcriptSqueezeMaxAttempts)).run logR).run stR with
    | mk r2 stS =>
      rcases r2 with ⟨⟨x2, nextCtr⟩, logS⟩
      rw [hS] at hRun
      simp only [simulateQ_pure, StateT.run_pure] at hRun
      rcases Prod.mk.inj hRun with ⟨hRun1, rfl⟩
      rcases Prod.mk.inj hRun1 with ⟨hRun2, rfl⟩
      rcases Prod.mk.inj hRun2 with ⟨rfl, rfl⟩
      have hSampExt := detLogShaImpl_extends projNovaROAns tape
        (romSampleFromBase modLimbs ofCanonical fallback nonZero
          transcriptExpandDomainTag seed 0 transcriptSqueezeMaxAttempts) logR hRatExt.1.2.1
      rw [hS] at hSampExt
      have hExtRV := detTraceExtends_trans hSampExt.1 hExt
      have hRat := detLogShaImpl_ratchet tape tr label log₀ hInv hAllSome hR hExtRV
      rcases hRat with ⟨hLogR, bR, _, _, hSlotR, _, _, hSeedR, _⟩
      dsimp only [decodeSqueeze] at hDec
      rw [hSlotR] at hDec
      simp only [Option.bind_eq_bind, Option.bind_some] at hDec
      cases hDS : decodeSampleFromBase modLimbs ofCanonical nonZero bR
          (logV.toList.filterMap stV.2.1) stV.2.2.toList (log₀.size + 1) transcriptSqueezeMaxAttempts with
      | none => simp [hDS] at hDec
      | some p =>
          rcases p with ⟨val', pos''⟩
          simp only [hDS, Option.bind_some, Option.some.injEq, Prod.mk.injEq] at hDec
          rcases hDec with ⟨rfl, rfl, rfl⟩
          have hLogRSz : logR.size = log₀.size + 1 := by rw [hLogR, Array.size_push]
          exact romSampleFromBase_eq_firstAccepted_prefix modLimbs ofCanonical fallback nonZero bR
            seed tape hExt.2.1 hAllSome M transcriptSqueezeMaxAttempts hM 0 tapeB hLen
            (fun j hj => by rw [hSeedR, UInt64.zero_add]; exact hAgree j hj)
            (fun hLt => by rw [hSeedR, UInt64.zero_add]; exact hStop hLt)
            logR stR hRatExt.1.2.1 hS hExt (by rwa [hLogRSz])

lemma detLogShaImpl_rnifs_matches
    {Scalar Affine Jacobian CK Inst : Type} [PrimeField Scalar]
    (modLimbs : Limbs4) (ofCanonical : Limbs4 → Scalar) (oneF : Scalar)
    (side : String) (ops : RelaxedNIFSOps Scalar Affine Jacobian CK Inst)
    (trOps : ROTranscriptOps Scalar Affine)
    (hSqNzEq : trOps.squeezeNonZero = ROTranscript.squeezeWith modLimbs ofCanonical oneF true)
    (tr : ROTranscript) (U1 : Inst) (pf : RelaxedNIFSProof Inst Affine) (tape : List NovaROAns)
    {st₀ stEnd stV : DetROState NovaROSpec.Domain NovaROAns NovaROSpec}
    {log₀ logEnd logV : Array NovaROSpec.Domain} {uStar : Inst} {trEnd : ROTranscript}
    {rnSlot pos' : ℕ} {rho : Scalar}
    (hInv : TapeInv projNovaROAns tape st₀)
    (hAllSome : ∀ q ∈ logV.toList, ∃ b, stV.2.1 q = some b)
    (hRun : StateT.run ((simulateQ (detLogShaImpl projNovaROAns tape)
      (romVerifyRelaxedNIFS side ops trOps tr U1 pf)).run log₀) st₀ =
      ((Except.ok (uStar, trEnd), logEnd), stEnd))
    (hExt : DetTraceExtends projNovaROAns tape stEnd stV logEnd logV)
    (hDec : decodeSqueeze modLimbs ofCanonical oneF true (List.filterMap stV.2.1 logV.toList)
      stV.2.2.toList log₀.size = some (rnSlot, rho, pos')) :
    SqueezeMatchesTape modLimbs ofCanonical true stV rnSlot rho := by
  dsimp only [romVerifyRelaxedNIFS] at hRun
  split_ifs at hRun
  · rw [detLogShaImpl_pure_inv] at hRun; cases hRun
  · rw [detLogShaImpl_bind] at hRun
    rcases r1 : StateT.run ((simulateQ (detLogShaImpl projNovaROAns tape)
        (trOps.squeezeNonZero _ "rnifs_rho")).run log₀) st₀ with ⟨⟨⟨rho', tr'⟩, log1⟩, st1⟩
    rw [r1] at hRun; dsimp only at hRun
    split_ifs at hRun
    · rw [detLogShaImpl_pure_inv] at hRun; cases hRun
    · rw [detLogShaImpl_pure_inv] at hRun
      injection hRun with h1 hSt
      injection h1 with _ hLog
      subst hSt; subst hLog
      rw [hSqNzEq] at r1
      exact detLogShaImpl_squeezeWith_matches modLimbs ofCanonical oneF true tape _ "rnifs_rho"
        log₀ hInv hAllSome r1 hExt hDec

lemma detLogShaImpl_ipaRounds_matches {Affine Scalar : Type} [PrimeField Scalar]
    (modLimbs : Limbs4) (ofCanonical : Limbs4 → Scalar) (oneF : Scalar)
    (trOps : ROTranscriptOps Scalar Affine)
    (hSqNzEq : trOps.squeezeNonZero = ROTranscript.squeezeWith modLimbs ofCanonical oneF true)
    (side : String) (ls rs : Array Affine) (tape : List NovaROAns)
    {stV : DetROState NovaROSpec.Domain NovaROAns NovaROSpec} {logV : Array NovaROSpec.Domain}
    (hAllSome : ∀ q ∈ logV.toList, ∃ b, stV.2.1 q = some b) :
    ∀ (m j : Nat) (_hRem : ls.size = j + m) (_hRs : rs.size = ls.size)
      (tr : ROTranscript) (usAcc : Array Scalar) (log₀ : Array NovaROSpec.Domain)
      (st₀ : DetROState NovaROSpec.Domain NovaROAns NovaROSpec)
      {usEnd : Array Scalar} {trEnd : ROTranscript} {logEnd : Array NovaROSpec.Domain}
      {stEnd : DetROState NovaROSpec.Domain NovaROAns NovaROSpec}
      {uSlots : List Nat} {us : Array Scalar} {posEnd : Nat},
      TapeInv projNovaROAns tape st₀ →
      ((simulateQ (detLogShaImpl projNovaROAns tape)
        (romReplayIPARounds trOps side ls rs j tr usAcc)).run log₀).run st₀ =
        (((Except.ok (usEnd, trEnd)), logEnd), stEnd) →
      DetTraceExtends projNovaROAns tape stEnd stV logEnd logV →
      decodeSqueezeList modLimbs ofCanonical oneF true (logV.toList.filterMap stV.2.1)
        stV.2.2.toList log₀.size m = some (uSlots, us, posEnd) →
      posEnd = logEnd.size ∧
      (∀ idx, idx < m →
        SqueezeMatchesTape modLimbs ofCanonical true stV (uSlots.getD idx 0) (us.getD idx 0))
  | 0, j, hRem, _, tr, usAcc, log₀, st₀, usEnd, trEnd, logEnd, stEnd, uSlots, us, posEnd, _, hRun, _, hDec => by
      unfold romReplayIPARounds at hRun
      have hNot : ¬ j < ls.size := by omega
      simp only [hNot, ↓reduceDIte, detLogShaImpl_pure_inv] at hRun
      rcases Prod.mk.inj hRun with ⟨hRun1, rfl⟩
      rcases Prod.mk.inj hRun1 with ⟨_, rfl⟩
      simp only [decodeSqueezeList, Option.some.injEq, Prod.mk.injEq] at hDec
      rcases hDec with ⟨rfl, rfl, rfl⟩
      exact ⟨rfl, fun _ hi => absurd hi (Nat.not_lt_zero _)⟩
  | m + 1, j, hRem, hRs, tr, usAcc, log₀, st₀, usEnd, trEnd, logEnd, stEnd, uSlots, us, posEnd,
      hInv0, hRun, hExt, hDec => by
      unfold romReplayIPARounds at hRun
      have hj : j < ls.size := by omega
      have hrj : j < rs.size := by omega
      simp only [hj, hrj, ↓reduceDIte] at hRun
      rw [detLogShaImpl_bind] at hRun
      have hExt1 := detLogShaImpl_extends projNovaROAns tape
        (trOps.squeezeNonZero (trOps.absorbPoint (trOps.absorbPoint tr "ipa_L" ls[j]) "ipa_R" rs[j]) "ipa_round")
        log₀ hInv0
      rcases hSq : ((simulateQ (detLogShaImpl projNovaROAns tape)
          (trOps.squeezeNonZero (trOps.absorbPoint (trOps.absorbPoint tr "ipa_L" ls[j]) "ipa_R" rs[j]) "ipa_round")).run
          log₀).run st₀ with ⟨⟨⟨uj, tr3⟩, log1⟩, st1⟩
      rw [hSq] at hRun hExt1; dsimp only at hRun
      by_cases hZero : (uj == 0) = true
      · simp only [hZero, ↓reduceIte, detLogShaImpl_pure_inv] at hRun; cases hRun
      · simp only [hZero, Bool.false_eq_true, ↓reduceIte] at hRun
        have hExtRest := detLogShaImpl_extends projNovaROAns tape
          (romReplayIPARounds trOps side ls rs (j + 1) tr3 (usAcc.push uj)) log1 hExt1.1.2.1
        rw [hRun] at hExtRest
        have hExt1V := detTraceExtends_trans hExtRest.1 hExt
        rw [decodeSqueezeList_cons] at hDec
        rcases hDec with ⟨b0, x0, pos1, bs1, xs1, hD0, hD1, rfl, rfl⟩
        rw [hSqNzEq] at hSq
        have hSpec0 := decodeSqueeze_spec modLimbs ofCanonical oneF true tape _ "ipa_round"
          log₀ hInv0 hAllSome hSq hExt1V hD0
        have hM0 := detLogShaImpl_squeezeWith_matches modLimbs ofCanonical oneF true tape _ "ipa_round"
          log₀ hInv0 hAllSome hSq hExt1V hD0
        have hPos1 : pos1 = log1.size := hSpec0.2.1
        subst hPos1
        obtain ⟨hPosEnd, hMRest⟩ := detLogShaImpl_ipaRounds_matches modLimbs ofCanonical oneF trOps hSqNzEq
          side ls rs tape hAllSome m (j + 1) (by omega) hRs tr3 (usAcc.push uj) log1 st1
          hExt1.1.2.1 hRun hExt hD1
        refine ⟨hPosEnd, fun idx hi => ?_⟩
        cases idx with
        | zero =>
            have hA : (#[x0] ++ xs1).getD 0 0 = x0 := by simp [Array.getD]
            have hL : (b0 :: bs1).getD 0 0 = b0 := rfl
            rw [hA, hL]; exact hM0
        | succ idx' =>
            have hi' : idx' < m := Nat.lt_of_succ_lt_succ hi
            have hLenX : xs1.size = m := (decodeSqueezeList_len _ _ _ _ _ _ _ _ hD1).2
            have hA : (#[x0] ++ xs1).getD (idx' + 1) 0 = xs1.getD idx' 0 := by
              simp only [Array.getD, Array.size_append, List.size_toArray, List.length_singleton]
              split_ifs <;> try omega
              change (#[x0] ++ xs1)[idx' + 1]'(by simp; omega) = xs1[idx']'(by omega)
              rw [Array.getElem_append_right (by simp)]; simp
            have hL : (b0 :: bs1).getD (idx' + 1) 0 = bs1.getD idx' 0 := by
              simp [List.getD]
            rw [hA, hL]; exact hMRest idx' hi'

lemma detLogShaImpl_ipa_matches {Affine Jacobian Scalar : Type} [PrimeField Scalar]
    (modLimbs : Limbs4) (ofCanonical : Limbs4 → Scalar) (zeroF oneF : Scalar)
    (ops : IPACurveOps Affine Jacobian Scalar) (trOps : ROTranscriptOps Scalar Affine)
    (hSqEq : trOps.squeeze = ROTranscript.squeezeWith modLimbs ofCanonical zeroF false)
    (hSqNzEq : trOps.squeezeNonZero = ROTranscript.squeezeWith modLimbs ofCanonical oneF true)
    (side : String) (deriveU? : Option Affine) (gensCount : Nat) (ckH : Affine)
    (commitChecked : Array Scalar → Except String Jacobian) (tr : ROTranscript)
    (C : Affine) (rPoint : Array Scalar) (vEval : Scalar) (proof : IPAProof Affine Scalar)
    (tape : List NovaROAns)
    {st₀ stEnd stV : DetROState NovaROSpec.Domain NovaROAns NovaROSpec}
    {log₀ logEnd logV : Array NovaROSpec.Domain} {trEnd : ROTranscript}
    (hInv : TapeInv projNovaROAns tape st₀)
    (hAllSome : ∀ q ∈ logV.toList, ∃ b, stV.2.1 q = some b)
    (hRun : StateT.run ((simulateQ (detLogShaImpl projNovaROAns tape)
      (romVerifyIPA ops trOps side deriveU? gensCount ckH commitChecked tr C rPoint vEval proof)).run log₀) st₀ =
      ((Except.ok trEnd, logEnd), stEnd))
    (hExt : DetTraceExtends projNovaROAns tape stEnd stV logEnd logV)
    {wSlot cSlot pos1 pos2 pos3 : Nat} {w c : Scalar} {uSlots : List Nat} {us : Array Scalar}
    (hDecW : decodeSqueeze modLimbs ofCanonical oneF true (List.filterMap stV.2.1 logV.toList)
      stV.2.2.toList log₀.size = some (wSlot, w, pos1))
    (hDecU : decodeSqueezeList modLimbs ofCanonical oneF true (List.filterMap stV.2.1 logV.toList)
      stV.2.2.toList pos1 rPoint.size = some (uSlots, us, pos2))
    (hDecC : decodeSqueeze modLimbs ofCanonical zeroF false (List.filterMap stV.2.1 logV.toList)
      stV.2.2.toList pos2 = some (cSlot, c, pos3)) :
    SqueezeMatchesTape modLimbs ofCanonical true stV wSlot w ∧
    (∀ idx, idx < rPoint.size →
      SqueezeMatchesTape modLimbs ofCanonical true stV (uSlots.getD idx 0) (us.getD idx 0)) ∧
    SqueezeMatchesTape modLimbs ofCanonical false stV cSlot c := by
  dsimp only [romVerifyIPA] at hRun
  cases hDer : deriveU? with
  | none => rw [hDer] at hRun; dsimp only at hRun; rw [detLogShaImpl_pure_inv] at hRun; cases hRun
  | some U =>
    rw [hDer] at hRun; dsimp only at hRun
    split_ifs at hRun with hBad
    · rw [detLogShaImpl_pure_inv] at hRun; cases hRun
    · have hLsz : proof.L.size = rPoint.size := by
        by_contra h; have : (proof.L.size != rPoint.size) = true := by simp [h]
        simp [this] at hBad
      have hRsz : proof.R.size = rPoint.size := by
        by_contra h; have : (proof.R.size != rPoint.size) = true := by simp [h]
        simp [this] at hBad
      set tr4 := trOps.absorbScalar (trOps.absorbScalarArray
        (trOps.absorbPoint (trOps.absorbPoint tr "ipa_U" U) "ipa_C" C) "ipa_r" rPoint) "ipa_v" vEval
      rw [detLogShaImpl_bind] at hRun
      have hEW := detLogShaImpl_extends projNovaROAns tape (trOps.squeezeNonZero tr4 "ipa_u_scale") log₀ hInv
      rcases hW : ((simulateQ (detLogShaImpl projNovaROAns tape)
          (trOps.squeezeNonZero tr4 "ipa_u_scale")).run log₀).run st₀ with ⟨⟨⟨w', tr5⟩, log1⟩, st1⟩
      rw [hW] at hRun hEW; dsimp only at hRun
      split_ifs at hRun
      · rw [detLogShaImpl_pure_inv] at hRun; cases hRun
      · rw [detLogShaImpl_bind] at hRun
        have hEU := detLogShaImpl_extends projNovaROAns tape
          (romReplayIPARounds trOps side proof.L proof.R 0 tr5 (Array.emptyWithCapacity rPoint.size)) log1 hEW.1.2.1
        rcases hU : ((simulateQ (detLogShaImpl projNovaROAns tape)
            (romReplayIPARounds trOps side proof.L proof.R 0 tr5 (Array.emptyWithCapacity rPoint.size))).run
            log1).run st1 with ⟨⟨resU, log2⟩, st2⟩
        rw [hU] at hRun hEU; dsimp only at hRun
        cases resU with
        | error _ => rw [detLogShaImpl_pure_inv] at hRun; cases hRun
        | ok pU =>
          rcases pU with ⟨us', tr6⟩
          rw [detLogShaImpl_bind] at hRun
          have hEC := detLogShaImpl_extends projNovaROAns tape
            (trOps.squeeze (trOps.absorbPoint tr6 "ipa_schnorr" proof.rSchnorr) "ipa_schnorr") log2 hEU.1.2.1
          rcases hC : ((simulateQ (detLogShaImpl projNovaROAns tape)
              (trOps.squeeze (trOps.absorbPoint tr6 "ipa_schnorr" proof.rSchnorr) "ipa_schnorr")).run
              log2).run st2 with ⟨⟨⟨c', tr8⟩, log3⟩, st3⟩
          rw [hC] at hRun hEC; dsimp only at hRun
          cases hCC : commitChecked (foldGenScalars proof.z1 us' (batchInvert us')) with
          | error _ => rw [hCC] at hRun; dsimp only at hRun; rw [detLogShaImpl_pure_inv] at hRun; cases hRun
          | ok gAcc =>
            rw [hCC] at hRun; dsimp only at hRun
            split_ifs at hRun
            · rw [detLogShaImpl_pure_inv] at hRun; cases hRun
            · rw [detLogShaImpl_pure_inv] at hRun
              injection hRun with h1 hSt; injection h1 with _ hLog
              subst hSt; subst hLog
              have hExt2V := detTraceExtends_trans hEC.1 hExt
              have hExt1V := detTraceExtends_trans hEU.1 hExt2V
              rw [hSqNzEq] at hW
              rw [hSqEq] at hC
              have hSpecW := decodeSqueeze_spec modLimbs ofCanonical oneF true tape _ "ipa_u_scale"
                log₀ hInv hAllSome hW hExt1V hDecW
              have hMW := detLogShaImpl_squeezeWith_matches modLimbs ofCanonical oneF true tape _ "ipa_u_scale"
                log₀ hInv hAllSome hW hExt1V hDecW
              have hP1 : pos1 = log1.size := hSpecW.2.1
              subst hP1
              obtain ⟨hP2, hMU⟩ := detLogShaImpl_ipaRounds_matches modLimbs ofCanonical oneF trOps hSqNzEq
                side proof.L proof.R tape hAllSome rPoint.size 0 (by omega) (by omega)
                tr5 _ log1 st1 hEW.1.2.1 hU hExt2V hDecU
              subst hP2
              have hMC := detLogShaImpl_squeezeWith_matches modLimbs ofCanonical zeroF false tape _ "ipa_schnorr"
                log2 hEU.1.2.1 hAllSome hC hExt hDecC
              exact ⟨hMW, hMU, hMC⟩

lemma detLogShaImpl_spartan_stage4_matches {Affine Jacobian Scalar CK Inst : Type} [PrimeField Scalar]
    (modLimbs : Limbs4) (ofCanonical : Limbs4 → Scalar) (zeroF oneF : Scalar)
    (ops : SpartanOps Affine Jacobian Scalar CK Inst) (trOps : ROTranscriptOps Scalar Affine)
    (hSqEq : trOps.squeeze = ROTranscript.squeezeWith modLimbs ofCanonical zeroF false)
    (hSqNzEq : trOps.squeezeNonZero = ROTranscript.squeezeWith modLimbs ofCanonical oneF true)
    (hSqArrEq : trOps.squeezeArray = ROTranscript.squeezeArrayWith modLimbs ofCanonical zeroF)
    (side : String) (deriveU? : Option Affine) (ckH : CK → Affine)
    (commitChecked : CK → Array Scalar → Except String Jacobian)
    (shape : R1CSShape Scalar) (ck : CK) (tr : ROTranscript)
    (U : Inst) (proof : RelaxedR1CSSNARK Affine Scalar) (tape : List NovaROAns)
    {st₀ stEnd stV : DetROState NovaROSpec.Domain NovaROAns NovaROSpec}
    {log₀ logEnd logV : Array NovaROSpec.Domain} {trEnd : ROTranscript}
    {sp : DecodedSpartan Scalar}
    (hInv : TapeInv projNovaROAns tape st₀)
    (hAllSome : ∀ q ∈ logV.toList, ∃ b, stV.2.1 q = some b)
    (hRun : StateT.run ((simulateQ (detLogShaImpl projNovaROAns tape)
      (romVerifySpartan ops trOps side deriveU? ckH commitChecked shape ck tr U proof)).run log₀) st₀ =
      ((Except.ok trEnd, logEnd), stEnd))
    (hExt : DetTraceExtends projNovaROAns tape stEnd stV logEnd logV)
    (hDec : decodeSpartanSlots modLimbs ofCanonical zeroF oneF shape (logV.toList.filterMap stV.2.1)
      stV.2.2.toList log₀.size = some sp) :
    SpartanStage4MatchesTape modLimbs ofCanonical shape stV sp := by
  dsimp only [decodeSpartanSlots] at hDec
  cases hDTau : decodeSqueezeArray modLimbs ofCanonical zeroF (logV.toList.filterMap stV.2.1) stV.2.2.toList log₀.size shape.numRoundsX with
  | none => simp [hDTau] at hDec
  | some pTau =>
    rcases pTau with ⟨tauSlot, tau, pos1⟩; simp only [hDTau, Option.bind_eq_bind, Option.bind_some] at hDec
    cases hDRX : decodeSqueezeList modLimbs ofCanonical zeroF false (logV.toList.filterMap stV.2.1) stV.2.2.toList pos1 shape.numRoundsX with
    | none => simp [hDRX] at hDec
    | some pRX =>
      rcases pRX with ⟨rXSlots, rX, pos2⟩; simp only [hDRX, Option.bind_some] at hDec
      cases hDRIn : decodeSqueeze modLimbs ofCanonical zeroF false (logV.toList.filterMap stV.2.1) stV.2.2.toList pos2 with
      | none => simp [hDRIn] at hDec
      | some pRIn =>
        rcases pRIn with ⟨rInSlot, rIn, pos3⟩; simp only [hDRIn, Option.bind_some] at hDec
        cases hDRY : decodeSqueezeList modLimbs ofCanonical zeroF false (logV.toList.filterMap stV.2.1) stV.2.2.toList pos3 shape.numRoundsY with
        | none => simp [hDRY] at hDec
        | some pRY =>
          rcases pRY with ⟨rYSlots, rY, pos4⟩; simp only [hDRY, Option.bind_some] at hDec
          cases hDBeta : decodeSqueeze modLimbs ofCanonical zeroF false (logV.toList.filterMap stV.2.1) stV.2.2.toList pos4 with
          | none => simp [hDBeta] at hDec
          | some pBeta =>
            rcases pBeta with ⟨betaSlot, beta, pos5⟩; simp only [hDBeta, Option.bind_some] at hDec
            cases hDRU : decodeSqueezeList modLimbs ofCanonical zeroF false (logV.toList.filterMap stV.2.1) stV.2.2.toList pos5 shape.numRoundsK with
            | none => simp [hDRU] at hDec
            | some pRU =>
              rcases pRU with ⟨rUSlots, rU, pos6⟩; simp only [hDRU, Option.bind_some] at hDec
              cases hDAlpha : decodeSqueeze modLimbs ofCanonical zeroF false (logV.toList.filterMap stV.2.1) stV.2.2.toList pos6 with
              | none => simp [hDAlpha] at hDec
              | some pAlpha =>
                rcases pAlpha with ⟨alphaSlot, alpha, pos7⟩; simp only [hDAlpha, Option.bind_some] at hDec
                cases hDW : decodeSqueeze modLimbs ofCanonical oneF true (logV.toList.filterMap stV.2.1) stV.2.2.toList pos7 with
                | none => simp [hDW] at hDec
                | some pW =>
                  rcases pW with ⟨wSlot, w, pos8⟩; simp only [hDW, Option.bind_some] at hDec
                  cases hDU : decodeSqueezeList modLimbs ofCanonical oneF true (logV.toList.filterMap stV.2.1) stV.2.2.toList pos8 shape.numRoundsK with
                  | none => simp [hDU] at hDec
                  | some pU =>
                    rcases pU with ⟨uSlots, us, pos9⟩; simp only [hDU, Option.bind_some] at hDec
                    cases hDC : decodeSqueeze modLimbs ofCanonical zeroF false (logV.toList.filterMap stV.2.1) stV.2.2.toList pos9 with
                    | none => simp [hDC] at hDec
                    | some pC =>
                      rcases pC with ⟨cSlot, c, pos10⟩
                      simp only [hDC, Option.bind_some, Option.some.injEq] at hDec
                      subst hDec
                      dsimp only [romVerifySpartan] at hRun
                      cases hChk : SpartanCore.checkVerifyInputs ops side shape ck U with
                      | error _ => rw [hChk] at hRun; dsimp only at hRun; rw [detLogShaImpl_pure_inv] at hRun; cases hRun
                      | ok _ =>
                        rw [hChk] at hRun; dsimp only at hRun
                        split_ifs at hRun with hBad
                        · rw [detLogShaImpl_pure_inv] at hRun; cases hRun
                        · have hOSz : proof.outerProof.polys.size = shape.numRoundsX := by
                            by_contra h; have : (proof.outerProof.polys.size != shape.numRoundsX) = true := by simp [h]
                            simp [this] at hBad
                          have hISz : proof.innerProof.polys.size = shape.numRoundsY := by
                            by_contra h; have : (proof.innerProof.polys.size != shape.numRoundsY) = true := by simp [h]
                            simp [this] at hBad
                          have hBSz : proof.batchProof.polys.size = shape.numRoundsK := by
                            by_contra h; have : (proof.batchProof.polys.size != shape.numRoundsK) = true := by simp [h]
                            simp [this] at hBad
                          set tr0 := trOps.absorbScalarArray (trOps.absorbScalar
                            (trOps.absorbPoint (trOps.absorbPoint
                              (ROTranscript.absorbU64 (ROTranscript.absorbU64
                                (ROTranscript.absorbU64 tr "spartan_numCons" shape.numCons.toUInt64)
                                "spartan_numAux" shape.numAux.toUInt64)
                                "spartan_numPub" shape.numPub.toUInt64)
                              "spartan_U_commW" (ops.instCommW U))
                              "spartan_U_commE" (ops.instCommE U))
                              "spartan_U_u" (ops.instU U)) "spartan_U_x" (ops.instX U)
                          rw [detLogShaImpl_bind] at hRun
                          have hETau := detLogShaImpl_extends projNovaROAns tape (trOps.squeezeArray tr0 "outer_tau" shape.numRoundsX) log₀ hInv
                          rcases hTau : ((simulateQ (detLogShaImpl projNovaROAns tape)
                              (trOps.squeezeArray tr0 "outer_tau" shape.numRoundsX)).run log₀).run st₀ with ⟨⟨⟨tau', tr1⟩, log1⟩, st1⟩
                          rw [hTau] at hRun hETau; dsimp only at hRun
                          rw [detLogShaImpl_bind] at hRun
                          have hERX := detLogShaImpl_extends projNovaROAns tape
                            (romVerifySumcheckRounds trOps (fun p => #[p.c0, p.c2, p.c3]) UniPolyDeg3.eval "outer"
                              proof.outerProof.polys 0 0 (Array.emptyWithCapacity shape.numRoundsX) tr1) log1 hETau.1.2.1
                          rcases hRX : ((simulateQ (detLogShaImpl projNovaROAns tape)
                              (romVerifySumcheckRounds trOps (fun p => #[p.c0, p.c2, p.c3]) UniPolyDeg3.eval "outer"
                                proof.outerProof.polys 0 0 (Array.emptyWithCapacity shape.numRoundsX) tr1)).run log1).run st1 with
                            ⟨⟨⟨rX', eOuter, tr2⟩, log2⟩, st2⟩
                          rw [hRX] at hRun hERX; dsimp only at hRun
                          split_ifs at hRun
                          · rw [detLogShaImpl_pure_inv] at hRun; cases hRun
                          · rw [detLogShaImpl_bind] at hRun
                            have hERIn := detLogShaImpl_extends projNovaROAns tape
                              (trOps.squeeze (trOps.absorbScalarArray tr2 "outer_evals" #[proof.vA, proof.vB, proof.vC, proof.vE]) "inner_r")
                              log2 hERX.1.2.1
                            rcases hRIn : ((simulateQ (detLogShaImpl projNovaROAns tape)
                                (trOps.squeeze (trOps.absorbScalarArray tr2 "outer_evals" #[proof.vA, proof.vB, proof.vC, proof.vE]) "inner_r")).run log2).run st2 with
                              ⟨⟨⟨rIn', tr3⟩, log3⟩, st3⟩
                            rw [hRIn] at hRun hERIn; dsimp only at hRun
                            rw [detLogShaImpl_bind] at hRun
                            have hERY := detLogShaImpl_extends projNovaROAns tape
                              (romVerifySumcheckRounds trOps (fun p => #[p.c0, p.c2]) UniPolyDeg2.eval "inner"
                                proof.innerProof.polys 0 (proof.vA + rIn' * proof.vB + rIn' * rIn' * proof.vC)
                                (Array.emptyWithCapacity shape.numRoundsY) tr3) log3 hERIn.1.2.1
                            rcases hRY : ((simulateQ (detLogShaImpl projNovaROAns tape)
                                (romVerifySumcheckRounds trOps (fun p => #[p.c0, p.c2]) UniPolyDeg2.eval "inner"
                                  proof.innerProof.polys 0 (proof.vA + rIn' * proof.vB + rIn' * rIn' * proof.vC)
                                  (Array.emptyWithCapacity shape.numRoundsY) tr3)).run log3).run st3 with
                              ⟨⟨⟨rY', eInner, tr4⟩, log4⟩, st4⟩
                            rw [hRY] at hRun hERY; dsimp only at hRun
                            split_ifs at hRun with hry hInFail
                            · rw [detLogShaImpl_pure_inv] at hRun; cases hRun
                            · rw [detLogShaImpl_bind] at hRun
                              have hEBeta := detLogShaImpl_extends projNovaROAns tape
                                (trOps.squeeze (trOps.absorbScalar tr4 "inner_vW" proof.vW) "batch_beta") log4 hERY.1.2.1
                              rcases hBeta : ((simulateQ (detLogShaImpl projNovaROAns tape)
                                  (trOps.squeeze (trOps.absorbScalar tr4 "inner_vW" proof.vW) "batch_beta")).run log4).run st4 with
                                ⟨⟨⟨beta', tr5⟩, log5⟩, st5⟩
                              rw [hBeta] at hRun hEBeta; dsimp only at hRun
                              rw [detLogShaImpl_bind] at hRun
                              have hERU := detLogShaImpl_extends projNovaROAns tape
                                (romVerifySumcheckRounds trOps (fun p => #[p.c0, p.c2]) UniPolyDeg2.eval "batch"
                                  proof.batchProof.polys 0 (proof.vW + beta' * proof.vE)
                                  (Array.emptyWithCapacity shape.numRoundsK) tr5) log5 hEBeta.1.2.1
                              rcases hRU : ((simulateQ (detLogShaImpl projNovaROAns tape)
                                  (romVerifySumcheckRounds trOps (fun p => #[p.c0, p.c2]) UniPolyDeg2.eval "batch"
                                    proof.batchProof.polys 0 (proof.vW + beta' * proof.vE)
                                    (Array.emptyWithCapacity shape.numRoundsK) tr5)).run log5).run st5 with
                                ⟨⟨⟨rU', eBatch, tr6⟩, log6⟩, st6⟩
                              rw [hRU] at hRun hERU; dsimp only at hRun
                              split_ifs at hRun
                              · rw [detLogShaImpl_pure_inv] at hRun; cases hRun
                              · rw [detLogShaImpl_bind] at hRun
                                have hEAlpha := detLogShaImpl_extends projNovaROAns tape
                                  (trOps.squeeze (trOps.absorbScalarArray tr6 "batch_evals" #[proof.wU, proof.eU]) "ipa_alpha")
                                  log6 hERU.1.2.1
                                rcases hAlpha : ((simulateQ (detLogShaImpl projNovaROAns tape)
                                    (trOps.squeeze (trOps.absorbScalarArray tr6 "batch_evals" #[proof.wU, proof.eU]) "ipa_alpha")).run
                                    log6).run st6 with ⟨⟨⟨alpha', tr7⟩, log7⟩, st7⟩
                                rw [hAlpha] at hRun hEAlpha; dsimp only at hRun
                                have hEIPA := detLogShaImpl_extends projNovaROAns tape
                                  (romVerifyIPA ops.ipaOps trOps side deriveU? (ops.ckGensSize ck) (ckH ck)
                                    (commitChecked ck) tr7
                                    (SpartanCore.combineCommitments ops.ipaOps (ops.instCommW U) (ops.instCommE U) alpha')
                                    rU' (proof.wU + alpha' * proof.eU) proof.ipaProof) log7 hEAlpha.1.2.1
                                rw [hRun] at hEIPA
                                have hExt7V := detTraceExtends_trans hEIPA.1 hExt
                                have hExt6V := detTraceExtends_trans hEAlpha.1 hExt7V
                                have hExt5V := detTraceExtends_trans hERU.1 hExt6V
                                have hExt4V := detTraceExtends_trans hEBeta.1 hExt5V
                                have hExt3V := detTraceExtends_trans hERY.1 hExt4V
                                have hExt2V := detTraceExtends_trans hERIn.1 hExt3V
                                have hExt1V := detTraceExtends_trans hERX.1 hExt2V
                                rw [hSqArrEq] at hTau
                                have hp1 := (decodeSqueezeArray_spec modLimbs ofCanonical zeroF tape tr0 "outer_tau"
                                  shape.numRoundsX log₀ hInv hAllSome hTau hExt1V hDTau).2.1
                                subst hp1
                                have hp2 := (decodeSqueezeList_sumcheck_spec modLimbs ofCanonical zeroF trOps hSqEq
                                  (fun p => #[p.c0, p.c2, p.c3]) UniPolyDeg3.eval "outer" proof.outerProof.polys
                                  tape hAllSome shape.numRoundsX 0 (by omega) 0 (Array.emptyWithCapacity shape.numRoundsX)
                                  tr1 log1 st1 hETau.1.2.1 hRX hExt2V hDRX).1
                                subst hp2
                                rw [hSqEq] at hRIn
                                have hp3 := (decodeSqueeze_spec modLimbs ofCanonical zeroF false tape _ "inner_r"
                                  log2 hERX.1.2.1 hAllSome hRIn hExt3V hDRIn).2.1
                                subst hp3
                                have hp4 := (decodeSqueezeList_sumcheck_spec modLimbs ofCanonical zeroF trOps hSqEq
                                  (fun p => #[p.c0, p.c2]) UniPolyDeg2.eval "inner" proof.innerProof.polys
                                  tape hAllSome shape.numRoundsY 0 (by omega)
                                  (proof.vA + rIn' * proof.vB + rIn' * rIn' * proof.vC)
                                  (Array.emptyWithCapacity shape.numRoundsY) tr3 log3 st3 hERIn.1.2.1 hRY hExt4V hDRY).1
                                subst hp4
                                rw [hSqEq] at hBeta
                                have hp5 := (decodeSqueeze_spec modLimbs ofCanonical zeroF false tape _ "batch_beta"
                                  log4 hERY.1.2.1 hAllSome hBeta hExt5V hDBeta).2.1
                                subst hp5
                                have hRUSpec := decodeSqueezeList_sumcheck_spec modLimbs ofCanonical zeroF trOps hSqEq
                                  (fun p => #[p.c0, p.c2]) UniPolyDeg2.eval "batch" proof.batchProof.polys
                                  tape hAllSome shape.numRoundsK 0 (by omega) (proof.vW + beta' * proof.vE)
                                  (Array.emptyWithCapacity shape.numRoundsK) tr5 log5 st5 hEBeta.1.2.1 hRU hExt6V hDRU
                                have hp6 := hRUSpec.1
                                have hrUSz : rU'.size = shape.numRoundsK := by
                                  simp [hRUSpec.2.2.2.1, hRUSpec.2.2.1]
                                subst hp6
                                rw [hSqEq] at hAlpha
                                have hp7 := (decodeSqueeze_spec modLimbs ofCanonical zeroF false tape _ "ipa_alpha"
                                  log6 hERU.1.2.1 hAllSome hAlpha hExt7V hDAlpha).2.1
                                have hMAlpha := detLogShaImpl_squeezeWith_matches modLimbs ofCanonical zeroF false tape _ "ipa_alpha"
                                  log6 hERU.1.2.1 hAllSome hAlpha hExt7V hDAlpha
                                subst hp7
                                obtain ⟨hMW, hMU, hMC⟩ := detLogShaImpl_ipa_matches modLimbs ofCanonical zeroF oneF
                                  ops.ipaOps trOps hSqEq hSqNzEq side deriveU? (ops.ckGensSize ck) (ckH ck)
                                  (commitChecked ck) tr7 _ rU' (proof.wU + alpha' * proof.eU) proof.ipaProof
                                  tape hEAlpha.1.2.1 hAllSome hRun hExt hDW (by rwa [hrUSz]) hDC
                                exact ⟨hMAlpha, hMW, fun idx hi => hMU idx (by omega), hMC⟩
                            · rw [detLogShaImpl_pure_inv] at hRun; cases hRun

lemma pureBoundaryTrace_squeezes_matches {arity : Nat} {UserH : Type}
    {pp : PublicParams arity UserH}
    {detProver : OracleComp NovaROSpec (Nat × Vector VestaFp arity × CompressedSNARK arity)}
    {tape : List NovaROAns} {ns : Nat} {z0 : Vector VestaFp arity} {p : CompressedSNARK arity}
    {stP stV : DetROState NovaROSpec.Domain NovaROAns NovaROSpec}
    {logV : Array NovaROSpec.Domain} {d : DecodedBoundary} {ds : DecodedBoundarySamples}
    (htr : PureBoundaryTrace pp detProver tape ns z0 p stP stV logV d ds)
    (hDec : decodeBoundary pp.shapePrimary pp.shapeSecondary
      (logV.toList.filterMap stV.2.1) stV.2.2.toList = some d) :
    SqueezeMatchesTape Pasta.qLimbs vestaOfCanonicalLimbs4 true stV d.rn1Slot d.rho1 ∧
    SqueezeMatchesTape Pasta.pLimbs pallasOfCanonicalLimbs4 true stV d.rn2Slot d.rho2 ∧
    SpartanStage4MatchesTape Pasta.qLimbs vestaOfCanonicalLimbs4 pp.shapePrimary stV d.sp1 ∧
    SpartanStage4MatchesTape Pasta.pLimbs pallasOfCanonicalLimbs4 pp.shapeSecondary stV d.sp2 := by
  have hVer := htr.verifier_run
  dsimp only [romVerifyCompressedSNARKFull] at hVer
  rw [htr.hdr_ok] at hVer; dsimp only at hVer
  have hG : (!p.nifsU2.commT.isOnCurve || p.rU2.x.size != 2 || p.l_u2.x.size != 2) = false := by
    simp [htr.nifsCommT_onCurve, htr.rU2_x_sz, htr.l_u2_x_sz]
  simp only [hG, Bool.false_eq_true, ↓reduceIte] at hVer
  set qNifs : NovaROSpec.Domain := Sum.inr (Sum.inr (Vesta.toCycleNIFSInput pp.digest.primary p.rU2 p.l_u2 p.nifsU2.commT))
  have hLiftN : (liftM (VestaNIFSROSpec.query (Vesta.toCycleNIFSInput pp.digest.primary p.rU2 p.l_u2 p.nifsU2.commT) :
      OracleComp (PallasNIFSROSpec + VestaNIFSROSpec) VestaFp) : OracleComp NovaROSpec VestaFp) =
      liftM (OracleSpec.query (spec := NovaROSpec) qNifs) := rfl
  rw [hLiftN, detLogImpl_query_bind] at hVer
  rcases hStepN : StateT.run (detStepROTape projNovaROAns tape qNifs) stP with ⟨rFull2, st1⟩
  rw [hStepN] at hVer; dsimp only at hVer
  rw [detLogImpl_liftM_sha] at hVer
  have hInv1 : TapeInv projNovaROAns tape st1 := by
    cases hC : stP.1.toFn qNifs with
    | some _ =>
        rw [detStepROTape_eq_cached projNovaROAns tape qNifs stP hC] at hStepN
        rcases Prod.mk.inj hStepN with ⟨_, rfl⟩; exact htr.tapeInvP
    | none =>
        rw [detStepROTape_eq_fresh projNovaROAns tape qNifs stP hC] at hStepN
        rcases Prod.mk.inj hStepN with ⟨_, rfl⟩
        exact tapeInv_step projNovaROAns tape htr.tapeInvP qNifs hC
  dsimp only [decodeBoundary] at hDec
  cases hSl0 : (logV.toList.filterMap stV.2.1)[0]? with
  | none => simp [hSl0] at hDec
  | some nifsSlot' =>
    simp only [hSl0, Option.bind_eq_bind, Option.bind_some] at hDec
    cases hAn0 : stV.2.2.toList[nifsSlot']? with
    | none => simp [hAn0] at hDec
    | some ans0 =>
      simp only [hAn0, Option.bind_some] at hDec
      cases hRn1Dec : decodeSqueeze Pasta.qLimbs vestaOfCanonicalLimbs4 VestaFp.one true
          (logV.toList.filterMap stV.2.1) stV.2.2.toList 1 with
      | none => simp only [hRn1Dec, Option.bind_none] at hDec; cases hDec
      | some pRn1 =>
        rcases pRn1 with ⟨rn1Slot', rho1', pos1⟩; simp only [hRn1Dec, Option.bind_some] at hDec
        cases hSp1Dec : decodeSpartanSlots Pasta.qLimbs vestaOfCanonicalLimbs4 VestaFp.zero VestaFp.one
            pp.shapePrimary (logV.toList.filterMap stV.2.1) stV.2.2.toList pos1 with
        | none => simp only [hSp1Dec, Option.bind_none] at hDec; cases hDec
        | some sp1' =>
          simp only [hSp1Dec, Option.bind_some] at hDec
          cases hRn2Dec : decodeSqueeze Pasta.pLimbs pallasOfCanonicalLimbs4 PallasFp.one true
              (logV.toList.filterMap stV.2.1) stV.2.2.toList sp1'.nextPos with
          | none => simp only [hRn2Dec, Option.bind_none] at hDec; cases hDec
          | some pRn2 =>
            rcases pRn2 with ⟨rn2Slot', rho2', pos2⟩; simp only [hRn2Dec, Option.bind_some] at hDec
            cases hSp2Dec : decodeSpartanSlots Pasta.pLimbs pallasOfCanonicalLimbs4 PallasFp.zero PallasFp.one
                pp.shapeSecondary (logV.toList.filterMap stV.2.1) stV.2.2.toList pos2 with
            | none => simp only [hSp2Dec, Option.bind_none] at hDec; cases hDec
            | some sp2' =>
              simp only [hSp2Dec, Option.bind_some] at hDec
              split_ifs at hDec
              · injection hDec with hdEq; subst hdEq
                change ((simulateQ (detLogShaImpl projNovaROAns tape) _).run #[qNifs]).run st1 = ((true, logV), stV) at hVer
                set trBase := romInitCompressedTranscript pp.digest ns z0 p.zi p.rU1 p.rU2 p.l_u2 p.nifsU2 p.ri1 p.ri2
                set trPrim := trBase.absorbU64 "curve_branch" 0
                set trSec := trBase.absorbU64 "curve_branch" 1
                set rU2' := p.rU2.fold p.l_u2 p.nifsU2.commT (PallasFp.ofNat (rFull2.toNat % 2 ^ nifsChallBits))
                rw [detLogShaImpl_bind] at hVer
                have hER1 := detLogShaImpl_extends projNovaROAns tape
                  (romVerifyRelaxedNIFS "Pallas" Pallas.relaxedNIFSOps vestaROTranscriptOps trPrim p.rU1 p.zkFoldPrimary)
                  #[qNifs] hInv1
                rcases hR1 : ((simulateQ (detLogShaImpl projNovaROAns tape)
                    (romVerifyRelaxedNIFS "Pallas" Pallas.relaxedNIFSOps vestaROTranscriptOps trPrim p.rU1 p.zkFoldPrimary)).run
                    #[qNifs]).run st1 with ⟨⟨resR1, log1⟩, st2⟩
                rw [hR1] at hVer hER1; dsimp only at hVer
                cases resR1 with
                | error _ => rw [detLogShaImpl_pure_inv] at hVer; cases hVer
                | ok p1 =>
                  rcases p1 with ⟨u1Star, trP1⟩
                  rw [detLogShaImpl_bind] at hVer
                  have hES1 := detLogShaImpl_extends projNovaROAns tape
                    (romVerifySpartan Pallas.RelaxedR1CSSNARK.ops vestaROTranscriptOps "Pallas"
                      Pallas.IPA.deriveU? (·.h) BellaNova.Pallas.commitChecked
                      pp.shapePrimary pp.ckPrimary trP1 u1Star p.snarkPrimary) log1 hER1.1.2.1
                  rcases hS1 : ((simulateQ (detLogShaImpl projNovaROAns tape)
                      (romVerifySpartan Pallas.RelaxedR1CSSNARK.ops vestaROTranscriptOps "Pallas"
                        Pallas.IPA.deriveU? (·.h) BellaNova.Pallas.commitChecked
                        pp.shapePrimary pp.ckPrimary trP1 u1Star p.snarkPrimary)).run log1).run st2 with
                    ⟨⟨resS1, log2⟩, st3⟩
                  rw [hS1] at hVer hES1; dsimp only at hVer
                  cases resS1 with
                  | error _ => rw [detLogShaImpl_pure_inv] at hVer; cases hVer
                  | ok _ =>
                    rw [detLogShaImpl_bind] at hVer
                    have hER2 := detLogShaImpl_extends projNovaROAns tape
                      (romVerifyRelaxedNIFS "Vesta" Vesta.relaxedNIFSOps pallasROTranscriptOps trSec rU2' p.zkFoldSecondary)
                      log2 hES1.1.2.1
                    rcases hR2 : ((simulateQ (detLogShaImpl projNovaROAns tape)
                        (romVerifyRelaxedNIFS "Vesta" Vesta.relaxedNIFSOps pallasROTranscriptOps trSec rU2' p.zkFoldSecondary)).run
                        log2).run st3 with ⟨⟨resR2, log3⟩, st4⟩
                    rw [hR2] at hVer hER2; dsimp only at hVer
                    cases resR2 with
                    | error _ => rw [detLogShaImpl_pure_inv] at hVer; cases hVer
                    | ok p2 =>
                      rcases p2 with ⟨u2Star, trS1⟩
                      rw [detLogShaImpl_bind] at hVer
                      have hES2 := detLogShaImpl_extends projNovaROAns tape
                        (romVerifySpartan Vesta.RelaxedR1CSSNARK.ops pallasROTranscriptOps "Vesta"
                          Vesta.IPA.deriveU? (·.h) BellaNova.Vesta.commitChecked
                          pp.shapeSecondary pp.ckSecondary trS1 u2Star p.snarkSecondary) log3 hER2.1.2.1
                      rcases hS2 : ((simulateQ (detLogShaImpl projNovaROAns tape)
                          (romVerifySpartan Vesta.RelaxedR1CSSNARK.ops pallasROTranscriptOps "Vesta"
                            Vesta.IPA.deriveU? (·.h) BellaNova.Vesta.commitChecked
                            pp.shapeSecondary pp.ckSecondary trS1 u2Star p.snarkSecondary)).run log3).run st4 with
                        ⟨⟨resS2, log4⟩, st5⟩
                      rw [hS2] at hVer hES2; dsimp only at hVer
                      cases resS2 with
                      | error _ => rw [detLogShaImpl_pure_inv] at hVer; cases hVer
                      | ok _ =>
                        rw [detLogShaImpl_pure_inv] at hVer
                        injection hVer with h1 hSt; injection h1 with _ hLog
                        subst hSt; subst hLog
                        have hExt3V := hES2.1
                        have hExt2V := detTraceExtends_trans hER2.1 hExt3V
                        have hExt1V := detTraceExtends_trans hES1.1 hExt2V
                        have hP1 := (romVerifyRelaxedNIFS_detLog_spec Pasta.qLimbs vestaOfCanonicalLimbs4 VestaFp.one
                          "Pallas" Pallas.relaxedNIFSOps vestaROTranscriptOps rfl trPrim p.rU1 p.zkFoldPrimary
                          tape hInv1 htr.allSome hR1 hExt1V hRn1Dec).2.1
                        have hMR1 := detLogShaImpl_rnifs_matches Pasta.qLimbs vestaOfCanonicalLimbs4 VestaFp.one
                          "Pallas" Pallas.relaxedNIFSOps vestaROTranscriptOps rfl trPrim p.rU1 p.zkFoldPrimary
                          tape hInv1 htr.allSome hR1 hExt1V hRn1Dec
                        subst hP1
                        have hP2 := (decodeSpartanSlots_spec Pasta.qLimbs vestaOfCanonicalLimbs4 VestaFp.zero VestaFp.one
                          Pallas.RelaxedR1CSSNARK.ops vestaROTranscriptOps rfl rfl rfl "Pallas"
                          Pallas.IPA.deriveU? (·.h) BellaNova.Pallas.commitChecked
                          pp.shapePrimary pp.ckPrimary trP1 u1Star p.snarkPrimary tape hER1.1.2.1 htr.allSome
                          hS1 hExt2V hSp1Dec).1.nextPos_eq
                        have hMS1 := detLogShaImpl_spartan_stage4_matches Pasta.qLimbs vestaOfCanonicalLimbs4
                          VestaFp.zero VestaFp.one Pallas.RelaxedR1CSSNARK.ops vestaROTranscriptOps rfl rfl rfl
                          "Pallas" Pallas.IPA.deriveU? (·.h) BellaNova.Pallas.commitChecked
                          pp.shapePrimary pp.ckPrimary trP1 u1Star p.snarkPrimary tape hER1.1.2.1 htr.allSome
                          hS1 hExt2V hSp1Dec
                        rw [hP2] at hRn2Dec
                        have hP3 := (romVerifyRelaxedNIFS_detLog_spec Pasta.pLimbs pallasOfCanonicalLimbs4 PallasFp.one
                          "Vesta" Vesta.relaxedNIFSOps pallasROTranscriptOps rfl trSec rU2' p.zkFoldSecondary
                          tape hES1.1.2.1 htr.allSome hR2 hExt3V hRn2Dec).2.1
                        have hMR2 := detLogShaImpl_rnifs_matches Pasta.pLimbs pallasOfCanonicalLimbs4 PallasFp.one
                          "Vesta" Vesta.relaxedNIFSOps pallasROTranscriptOps rfl trSec rU2' p.zkFoldSecondary
                          tape hES1.1.2.1 htr.allSome hR2 hExt3V hRn2Dec
                        subst hP3
                        have hMS2 := detLogShaImpl_spartan_stage4_matches Pasta.pLimbs pallasOfCanonicalLimbs4
                          PallasFp.zero PallasFp.one Vesta.RelaxedR1CSSNARK.ops pallasROTranscriptOps rfl rfl rfl
                          "Vesta" Vesta.IPA.deriveU? (·.h) BellaNova.Vesta.commitChecked
                          pp.shapeSecondary pp.ckSecondary trS1 u2Star p.snarkSecondary tape hER2.1.2.1 htr.allSome
                          hS2 (detTraceExtends_refl projNovaROAns tape hES2.1.2.1 log4) hSp2Dec
                        exact ⟨hMR1, hMR2, hMS1, hMS2⟩

/-- Extract `decodeBoundary` equality directly from a `runView = some v` witness. -/
lemma runView_decodeBoundary {arity : Nat} {UserH : Type}
    (pp : PublicParams arity UserH)
    (detProver : OracleComp NovaROSpec (Nat × Vector VestaFp arity × CompressedSNARK arity))
    {tape : List NovaROAns} {v : BoundaryRunView arity}
    (hRun : runView pp detProver tape = some v) :
    ∃ (ns : Nat) (z0 : Vector VestaFp arity) (p : CompressedSNARK arity)
      (stP stV : DetROState NovaROSpec.Domain NovaROAns NovaROSpec)
      (logV : Array NovaROSpec.Domain) (ds : DecodedBoundarySamples),
      PureBoundaryTrace pp detProver tape ns z0 p stP stV logV v.2.1 ds ∧
      decodeBoundary pp.shapePrimary pp.shapeSecondary
        (logV.toList.filterMap stV.2.1) stV.2.2.toList = some v.2.1 ∧
      v.2.2.1 = ds ∧ v.2.2.2 = stV.2.2.toList ∧
      v.1 = (ns, z0, eraseCompressedSNARK p) := by
  dsimp only [runView] at hRun
  obtain ⟨ns, z0, p, stP, stV, logV, ds, htr, hds, hans, hproj⟩ :=
    decodeView_pureViewValid_tape pp detProver tape rfl rfl hRun
  have hDec : decodeBoundary pp.shapePrimary pp.shapeSecondary
      (logV.toList.filterMap stV.2.1) stV.2.2.toList = some v.2.1 := by
    have hSt1 := pureBoundaryTrace_runDetState_fst htr
    have hSt2 := pureBoundaryTrace_runDetState htr
    have hEval : evalDetPure projNovaROAns (detCompressedSNARKROMGame pp detProver) tape =
        (some ((ns, z0, p), (ns, z0, eraseCompressedSNARK p), logV.toList.filterMap stV.2.1),
          stV.2.2.toList) := by
      dsimp only [evalDetPure]
      have hSt' : ((simulateQ (detStepROTape projNovaROAns tape)
          (detCompressedSNARKROMGame pp detProver)).run (∅, fun _ => none, #[])).run =
          (some ((ns, z0, p), (ns, z0, eraseCompressedSNARK p), logV.toList), stV) :=
        Prod.ext hSt1 hSt2
      rw [hSt']; rfl
    rw [hEval] at hRun
    dsimp only [decodeView] at hRun
    simp only [Option.map_some, Option.bind_eq_bind, Option.bind_some] at hRun
    cases hB : decodeBoundary pp.shapePrimary pp.shapeSecondary
        (logV.toList.filterMap stV.2.1) stV.2.2.toList with
    | none => rw [hB] at hRun; cases hRun
    | some d' =>
        rw [hB] at hRun; dsimp only [Option.bind] at hRun
        cases hS : decodeBoundarySamples pp.shapePrimary pp.shapeSecondary
            (logV.toList.filterMap stV.2.1) stV.2.2.toList with
        | none => rw [hS] at hRun; cases hRun
        | some ds' =>
            rw [hS] at hRun; dsimp only [Option.bind] at hRun
            split_ifs at hRun
            · injection hRun with hv; subst hv; rfl
  exact ⟨ns, z0, p, stP, stV, logV, ds, htr, hDec, hds, hans, hproj⟩

/-- Number of leading unqueried expand counters `< transcriptSqueezeMaxAttempts` for `seed` in `stP`. -/
def freeExpandCount (stP : DetROState NovaROSpec.Domain NovaROAns NovaROSpec)
    (seed : Digest32) : Nat :=
  if h : ∃ i < transcriptSqueezeMaxAttempts,
      (stP.1 (Sum.inl (encodeExpandQueryBytes transcriptExpandDomainTag seed (UInt64.ofNat i)))).isSome = true
  then Nat.find (p := fun i =>
      (stP.1 (Sum.inl (encodeExpandQueryBytes transcriptExpandDomainTag seed (UInt64.ofNat i)))).isSome = true)
    (by rcases h with ⟨i, _, hi⟩; exact ⟨i, hi⟩)
  else transcriptSqueezeMaxAttempts

lemma freeExpandCount_spec (stP : DetROState NovaROSpec.Domain NovaROAns NovaROSpec) (seed : Digest32) :
    freeExpandCount stP seed ≤ transcriptSqueezeMaxAttempts ∧
    (∀ j < freeExpandCount stP seed,
      stP.1 (Sum.inl (encodeExpandQueryBytes transcriptExpandDomainTag seed (UInt64.ofNat j))) = none) ∧
    (freeExpandCount stP seed < transcriptSqueezeMaxAttempts →
      stP.1 (Sum.inl (encodeExpandQueryBytes transcriptExpandDomainTag seed
        (UInt64.ofNat (freeExpandCount stP seed)))) ≠ none) := by
  unfold freeExpandCount
  split_ifs with h
  · set hEx : ∃ i, (stP.1 (Sum.inl (encodeExpandQueryBytes transcriptExpandDomainTag seed (UInt64.ofNat i)))).isSome = true :=
      by rcases h with ⟨i, _, hi⟩; exact ⟨i, hi⟩
    refine ⟨?_, ?_, ?_⟩
    · rcases h with ⟨i, hiLt, hi⟩
      exact le_trans (Nat.find_min' hEx hi) hiLt.le
    · intro j hj
      have hNot := Nat.find_min hEx hj
      cases hC : stP.1 (Sum.inl (encodeExpandQueryBytes transcriptExpandDomainTag seed (UInt64.ofNat j))) with
      | none => rfl
      | some _ => simp [hC] at hNot
    · intro _
      have hSp := Nat.find_spec hEx
      intro hNone
      rw [dite_eq_left_of_eq_true (eq_true h)] at hNone
      rw [hNone] at hSp; cases hSp
  · refine ⟨le_rfl, ?_, fun hLt => absurd hLt (Nat.lt_irrefl _)⟩
    intro j hj
    cases hC : stP.1 (Sum.inl (encodeExpandQueryBytes transcriptExpandDomainTag seed (UInt64.ofNat j))) with
    | none => rfl
    | some _ => exact absurd ⟨j, hj, by simp [hC]⟩ h

/-- Any query cached in `stP.1` from `detPrefixRun pref oa` keeps its birth `s < pref.length` in
any full execution `res ∈ support ((simulateQ (lazyPrefillROImpl p) rem).run stP)`. -/
lemma lazyPrefill_cached_birth_lt {γ : Type}
    (pref : List NovaROAns) (oa : OracleComp NovaROSpec γ)
    {rem : OracleComp NovaROSpec γ} {stP : DetROState NovaROSpec.Domain NovaROAns NovaROSpec}
    (hPR : detPrefixRun pref oa (∅, fun _ => none, #[]) = .inr (rem, stP))
    (prefill : NovaROSpec.Domain → Option NovaROAns)
    {res : γ × DetROState NovaROSpec.Domain NovaROAns NovaROSpec}
    (hMem : res ∈ support ((simulateQ (lazyPrefillROImpl prefill) rem).run stP))
    {q : NovaROSpec.Domain} (hCached : stP.1 q ≠ none) :
    ∃ s < pref.length, res.2.2.1 q = some s := by
  have hDom := (detPrefixRun_st_dom_nthFreshQuery pref oa).2.2
  rw [hPR] at hDom
  rcases hDom q hCached with ⟨s, hsLt, hsBirth, _⟩
  have hMono : ∀ (p : NovaROSpec.Domain → Option NovaROAns) (ob : OracleComp NovaROSpec γ)
      (st : DetROState NovaROSpec.Domain NovaROAns NovaROSpec)
      (r : γ × DetROState NovaROSpec.Domain NovaROAns NovaROSpec),
      r ∈ support ((simulateQ (lazyPrefillROImpl p) ob).run st) →
      st.2.1 q = some s → st.1 q ≠ none → r.2.2.1 q = some s := by
    intro p ob
    induction ob using OracleComp.inductionOn with
    | pure x =>
        intro st r hr hs _
        simp only [simulateQ_pure, StateT.run_pure, support_pure, Set.mem_singleton_iff] at hr
        subst hr; exact hs
    | query_bind q' k ih =>
        intro st r hr hs hne
        simp only [simulateQ_query_bind_apply, StateT.run_bind, mem_support_bind_iff] at hr
        rcases hr with ⟨⟨v, st1⟩, hStep, hRest⟩
        dsimp only at hRest
        cases hC : st.1 q' with
        | some v0 =>
            have hS : (lazyPrefillROImpl p q').run st = pure (v0, st) := by simp [lazyPrefillROImpl, hC]
            rw [hS, support_pure, Set.mem_singleton_iff] at hStep
            injection hStep with hv hst; rw [hv, hst] at hRest
            exact ih v0 st r hRest hs hne
        | none =>
            have hNe : q ≠ q' := fun h => by subst h; exact hne hC
            have hUp : ∀ a0 : NovaROAns,
                st1 = (st.1.cacheQuery q' (projNovaROAns q' a0),
                  Function.update st.2.1 q' (some st.2.2.size), st.2.2.push a0) →
                r.2.2.1 q = some s := by
              intro a0 hst1; subst hst1
              refine ih v _ r hRest ?_ ?_
              · simp [Function.update_of_ne hNe, hs]
              · simp [OracleSpec.QueryCache.cacheQuery, Function.update_of_ne hNe, hne]
            cases hP : p q' with
            | some a0 =>
                have hS : (lazyPrefillROImpl p q').run st = pure (projNovaROAns q' a0,
                    (st.1.cacheQuery q' (projNovaROAns q' a0),
                      Function.update st.2.1 q' (some st.2.2.size), st.2.2.push a0)) := by
                  simp [lazyPrefillROImpl, hC, hP]
                rw [hS, support_pure, Set.mem_singleton_iff] at hStep
                injection hStep with _ hst1
                exact hUp a0 hst1
            | none =>
                have hS : (lazyPrefillROImpl p q').run st =
                    (do
                      let a0 ← ($ᵗ NovaROAns : ProbComp NovaROAns)
                      pure (projNovaROAns q' a0, (st.1.cacheQuery q' (projNovaROAns q' a0),
                        Function.update st.2.1 q' (some st.2.2.size), st.2.2.push a0))) := by
                  simp [lazyPrefillROImpl, hC, hP]
                rw [hS, mem_support_bind_iff] at hStep
                rcases hStep with ⟨a0, _, hEq⟩
                rw [support_pure, Set.mem_singleton_iff] at hEq
                injection hEq with _ hst1
                exact hUp a0 hst1
  exact ⟨s, hsLt, hMono prefill rem stP res hMem hsBirth hCached⟩

/-- **Unconditional Single-Challenge Prefill Hit Bound** (no `badPreimage` or `badDigestCollision`
guard required!): for ANY prefix `pref` of length `j + 1`, the probability over fresh suffix `tail`
that `runView (pref ++ tail)` accepts at slot `j` with its challenge landing in `S` is at most
`|S| / (if nonZero then nMod - 1 else nMod)`. -/
lemma prefill_single_hit_le {arity N_max : Nat} {UserH F : Type} [FieldModel F]
    (pp : PublicParams arity UserH)
    (detProver : OracleComp NovaROSpec (Nat × Vector VestaFp arity × CompressedSNARK arity))
    (hQG : OracleComp.IsQueryBoundP (detCompressedSNARKROMGame pp detProver) (fun _ => True) N_max)
    (modLimbs : Limbs4) (nMod : Nat) (hMod : modLimbs.toNat = nMod)
    (hModEq : nMod = FieldModel.modulus F) (hPos : 1 < nMod) (hBound : nMod < 2 ^ 255)
    (ofCanonical : Limbs4 → F) (hof : ∀ l : Limbs4, l.toNat < nMod → ofCanonical l = (l.toNat : F))
    (nonZero : Bool) (getSlot : DecodedBoundary → Nat) (getChal : DecodedBoundary → F)
    (hMatches : ∀ {tape ns z0 p stP stV logV d ds},
      PureBoundaryTrace pp detProver tape ns z0 p stP stV logV d ds →
      decodeBoundary pp.shapePrimary pp.shapeSecondary
        (logV.toList.filterMap stV.2.1) stV.2.2.toList = some d →
      getSlot d + 1 < stV.2.2.size ∧
      SqueezeMatchesTape modLimbs ofCanonical nonZero stV (getSlot d) (getChal d))
    (j : Fin N_max) (pref : List NovaROAns) (hPrefLen : pref.length = j.val + 1)
    (S : Finset F) :
    Pr{let tail ← sampleTape NovaROAns (N_max - (j.val + 1))}[
      match runView pp detProver (pref ++ tail) with
      | none => False
      | some v' => getSlot v'.2.1 = j.val ∧ getChal v'.2.1 ∈ S] ≤
      (S.card : ℝ≥0∞) / ((if nonZero then nMod - 1 else nMod : Nat) : ℝ≥0∞) := by
  set oa := detCompressedSNARKROMGame pp detProver
  cases hPR : detPrefixRun pref oa (∅, fun _ => none, #[]) with
  | inl pF =>
      rcases pF with ⟨outF, stF⟩
      have hSzLe : stF.2.2.size ≤ j.val + 1 := by
        have h := detPrefixRun_realized_eq pref oa (∅, fun _ => none, #[]) (by simp) (by simp)
        rw [hPR] at h; omega
      have hFalse : ∀ tail : List NovaROAns,
          ¬ (match runView pp detProver (pref ++ tail) with
             | none => False
             | some v' => getSlot v'.2.1 = j.val ∧ getChal v'.2.1 ∈ S) := by
        intro tail hEv
        cases hRV : runView pp detProver (pref ++ tail) with
        | none => rw [hRV] at hEv; exact hEv
        | some v' =>
            rw [hRV] at hEv
            obtain ⟨_, _, _, _, stV, _, _, htr, hDec, _, _, _⟩ :=
              runView_decodeBoundary pp detProver hRV
            have hFull := detPrefixRun_eq_detStepROTape pref tail oa (∅, fun _ => none, #[]) (by simp)
            rw [hPR] at hFull
            have hStV : stV = stF := by
              have h1 := pureBoundaryTrace_runDetState htr
              have h2 : (runDetState projNovaROAns (pref ++ tail) oa (∅, fun _ => none, #[])).2 = stV := by
                rw [h1]
              have h3 : (runDetState projNovaROAns (pref ++ tail) oa (∅, fun _ => none, #[])).2 = stF := by
                change ((simulateQ (detStepROTape projNovaROAns (pref ++ tail)) oa).run
                  (∅, fun _ => none, #[])).run.2 = stF
                rw [hFull]
              exact h2.symm.trans h3
            have hLt := (hMatches htr hDec).1
            rw [hEv.1, hStV] at hLt
            omega
      have h0 : Pr{let tail ← sampleTape NovaROAns (N_max - (j.val + 1))}[
          match runView pp detProver (pref ++ tail) with
          | none => False
          | some v' => getSlot v'.2.1 = j.val ∧ getChal v'.2.1 ∈ S] = 0 := by
        let _ : MeasurableSpace (List NovaROAns) := ⊤
        rw [prEvent_eq_evalDist_of_discrete]
        have hEmp : {tail : List NovaROAns | match runView pp detProver (pref ++ tail) with
            | none => False
            | some v' => getSlot v'.2.1 = j.val ∧ getChal v'.2.1 ∈ S} = ∅ := by
          ext tail; simp [hFalse tail]
        rw [hEmp, MeasureTheory.measure_empty]
      rw [h0]; exact bot_le
  | inr pR =>
      rcases pR with ⟨rem, stP⟩
      set seedB := (pref[j.val]?.getD default).1
      obtain ⟨M, hMLe, hMFree, hMStop⟩ : ∃ M, M ≤ transcriptSqueezeMaxAttempts ∧
          (∀ k < M, stP.1 (Sum.inl (encodeExpandQueryBytes transcriptExpandDomainTag seedB (UInt64.ofNat k))) = none) ∧
          (M < transcriptSqueezeMaxAttempts →
            stP.1 (Sum.inl (encodeExpandQueryBytes transcriptExpandDomainTag seedB (UInt64.ofNat M))) ≠ none) :=
        ⟨freeExpandCount stP seedB, freeExpandCount_spec stP seedB⟩
      set B_keys := expandKeys seedB M
      have hCB : ∀ q ∈ B_keys, stP.1 q = none := by
        intro q hq
        rw [mem_expandKeys_iff] at hq
        rcases hq with ⟨i, hi, rfl⟩
        exact hMFree i hi
      let E : (Option ((Nat × Vector VestaFp arity × CompressedSNARK arity) ×
          BoundaryProj arity × List NovaROSpec.Domain) ×
          DetROState NovaROSpec.Domain NovaROAns NovaROSpec) → Prop := fun res =>
        let view? := (res.1.map fun (full, proj, forkQs) =>
          (full, proj, forkQs.filterMap res.2.2.1)).map fun x => (x.2.1, x.2.2)
        match decodeView pp.shapePrimary pp.shapeSecondary view? res.2.2.2.toList with
        | none => False
        | some v' => getSlot v'.2.1 = j.val ∧ getChal v'.2.1 ∈ S
      let P_B : List NovaROAns → List NovaROAns → Prop := fun _ valsB =>
        match firstAcceptedFromTape modLimbs ofCanonical nonZero M valsB with
        | none => False
        | some (x, _) => x ∈ S
      have hEqEv : Pr{let tail ← sampleTape NovaROAns (N_max - (j.val + 1))}[
          match runView pp detProver (pref ++ tail) with
          | none => False
          | some v' => getSlot v'.2.1 = j.val ∧ getChal v'.2.1 ∈ S] =
          Pr{let tail ← sampleTape NovaROAns (N_max - (j.val + 1))}[
            E (runDetState projNovaROAns (pref ++ tail) oa (∅, fun _ => none, #[]))] := by
        refine s4_prEvent_congr_pred _ fun tail => ?_
        rfl
      have hMLtU64 : M ≤ UInt64.size := le_trans hMLe (by norm_num [transcriptSqueezeMaxAttempts, UInt64.size])
      rw [hEqEv]
      refine prefill_split_prEvent_le oa N_max hQG j pref hPrefLen hPR [] B_keys
        List.nodup_nil (expandKeys_nodup seedB M hMLtU64)
        (by intro _ h; cases h) hCB (by intro _ _ h; cases h) E P_B _ ?_ ?_
      · intro valsA valsB _ hLenB
        dsimp only
        intro res hSupp hE
        obtain ⟨⟨tailR, hTailR⟩, hRunRes⟩ := lazyPrefill_support_eq_runDetState pref oa hPR _ hSupp
        have hRV_eq : runView pp detProver res.2.2.2.toList =
            decodeView pp.shapePrimary pp.shapeSecondary
              ((res.1.map fun (full, proj, forkQs) =>
                (full, proj, forkQs.filterMap res.2.2.1)).map fun x => (x.2.1, x.2.2))
              res.2.2.2.toList := by
          dsimp only [runView, evalDetPure]
          have hSt' : ((simulateQ (detStepROTape projNovaROAns res.2.2.2.toList) oa).run
              (∅, fun _ => none, #[])).run = res := hRunRes.symm
          rw [hSt']
        dsimp only [E] at hE
        rw [← hRV_eq] at hE
        cases hRV : runView pp detProver res.2.2.2.toList with
        | none => rw [hRV] at hE; exact False.elim hE
        | some v' =>
            rw [hRV] at hE
            obtain ⟨_, _, _, _, stV, _, _, htr, hDec, _, _, _⟩ :=
              runView_decodeBoundary pp detProver hRV
            have hStV : stV = res.2 := by
              have h1 := pureBoundaryTrace_runDetState htr
              have h2 : (runDetState projNovaROAns res.2.2.2.toList oa (∅, fun _ => none, #[])).2 = stV := by
                rw [h1]
              exact h2.symm.trans (congrArg Prod.snd hRunRes.symm)
            have hSeedEq : (stV.2.2.toList[j.val]?.getD default).1 = seedB := by
              rw [hStV, ← hTailR, List.getElem?_append_left (by omega)]
            have hLenB' : valsB.length = M := by simpa [B_keys, expandKeys_length] using hLenB
            have hAgr : TapeAgreesOnSlotPrefix stV j.val M valsB := by
              refine ⟨hMLe, ⟨by omega, fun k hk => ?_⟩, fun hLt => ?_⟩
              · dsimp only
                rw [hSeedEq, hStV]
                exact prefill_B_support_agree rem stP (insertPrefillKeys (fun _ => none) [] valsA)
                  seedB M hMLtU64 valsB hLenB' hCB
                  (by intro q a h; simp [insertPrefillKeys] at h) hSupp k hk
              · rw [hSeedEq, hStV]
                obtain ⟨s, hsLt, hsEq⟩ := lazyPrefill_cached_birth_lt pref oa hPR _ hSupp (hMStop hLt)
                exact ⟨s, by omega, hsEq⟩
            have hMt := (hMatches htr hDec).2
            rw [hE.1] at hMt
            obtain ⟨rest, hFA⟩ := hMt M valsB hAgr
            dsimp only [P_B]
            rw [hFA]
            exact hE.2
      · intro _ _
        exact prEvent_firstAccepted_in_finset modLimbs nMod hMod hModEq hPos hBound ofCanonical hof
          nonZero S M B_keys.length (by simp [B_keys, expandKeys_length])

lemma stage4RerunAt_chal_hit_le {arity N_max : Nat} {UserH F α : Type} [FieldModel F]
    (pp : PublicParams arity UserH)
    (detProver : OracleComp NovaROSpec (Nat × Vector VestaFp arity × CompressedSNARK arity))
    (hQG : OracleComp.IsQueryBoundP (detCompressedSNARKROMGame pp detProver) (fun _ => True) N_max)
    (modLimbs : Limbs4) (nMod : Nat) (hMod : modLimbs.toNat = nMod)
    (hModEq : nMod = FieldModel.modulus F) (hPos : 1 < nMod) (hBound : nMod < 2 ^ 255)
    (ofCanonical : Limbs4 → F) (hof : ∀ l : Limbs4, l.toNat < nMod → ofCanonical l = (l.toNat : F))
    (nonZero : Bool) (getSlot : DecodedBoundary → Nat) (getChal : DecodedBoundary → F)
    (hMatches : ∀ {tape ns z0 p stP stV logV d ds},
      PureBoundaryTrace pp detProver tape ns z0 p stP stV logV d ds →
      decodeBoundary pp.shapePrimary pp.shapeSecondary
        (logV.toList.filterMap stV.2.1) stV.2.2.toList = some d →
      getSlot d + 1 < stV.2.2.size ∧
      SqueezeMatchesTape modLimbs ofCanonical nonZero stV (getSlot d) (getChal d))
    (cont : BoundaryRunView arity → BoundaryRewindM arity (Option α))
    (bad : α → Bool) (S : Finset F)
    (hImp : ∀ v' a, (∀ x ∈ support (evalPureRew pp detProver N_max (cont v')),
      x.1 = some a → bad a = true → getChal v'.2.1 ∈ S))
    (j : Fin N_max) (pref : List NovaROAns) (hPrefLen : pref.length = j.val + 1) :
    Pr{let x ← (evalPureRew pp detProver N_max
      (stage4RerunAt pp.shapePrimary pp.shapeSecondary pref
        (fun v' => getSlot v'.2.1 == j.val) cont))}[
      (match x.1 with | some a => bad a | none => false) = true] ≤
      (S.card : ℝ≥0∞) / ((if nonZero then nMod - 1 else nMod : Nat) : ℝ≥0∞) := by
  classical
  let _ : MeasurableSpace (List NovaROAns) := ⊤
  have hEq := evalPureRew_stage4RerunAt pp detProver hQG hPrefLen (Nat.succ_le_of_lt j.isLt)
    (fun v' => getSlot v'.2.1 == j.val) cont
  refine le_trans (le_of_eq (prEvent_congr hEq _)) ?_
  refine le_trans ?_ (prefill_single_hit_le pp detProver hQG modLimbs nMod hMod hModEq hPos hBound
    ofCanonical hof nonZero getSlot getChal hMatches j pref hPrefLen S)
  rw [prEvent_bind_eq_lintegral_of_discrete, s4_prEvent_eq_lintegral_ite]
  refine MeasureTheory.lintegral_mono fun tail => ?_
  dsimp only
  cases runView pp detProver (pref ++ tail) with
  | none => simp
  | some v' =>
      dsimp only
      by_cases hs : getSlot v'.2.1 = j.val
      · simp only [hs, beq_self_eq_true, ite_true]
        rw [prEvent_map_eq]
        by_cases hMem : getChal v'.2.1 ∈ S
        · simp only [hMem, and_self, ite_true]; exact prEvent_le_one _
        · simp only [hMem, and_false, ite_false]
          let _ : MeasurableSpace (Option α × ℕ) := ⊤
          rw [prEvent_eq_evalDist_of_discrete]
          refine le_of_eq (MeasureTheory.measure_mono_null (t := (support (evalPureRew pp detProver N_max (cont v')))ᶜ) ?_ ?_)
          · intro x hx hSupp
            change (match x.1 with | some a => bad a | none => false) = true at hx
            cases hx1 : x.1 with
            | none => rw [hx1] at hx; cases hx
            | some a =>
                rw [hx1] at hx
                exact hMem (hImp v' a x hSupp hx1 hx)
          · have hAe := evalDist.ae_of_forall_mem_support (evalPureRew pp detProver N_max (cont v'))
              (fun x => x ∈ support _) MeasurableSet.of_discrete (fun _ h => h)
            rwa [MeasureTheory.ae_iff] at hAe
      · simp [beq_false_of_ne hs, hs]

lemma f3Cont_support_fst {arity N_max : Nat} {UserH W DLR : Type}
    (pp : PublicParams arity UserH)
    (detProver : OracleComp NovaROSpec (Nat × Vector VestaFp arity × CompressedSNARK arity))
    (inner : BoundaryRunView arity → BoundaryRewindM arity (Option (W ⊕ DLR)))
    (v' : BoundaryRunView arity) (a : BoundaryRunView arity × (W ⊕ DLR))
    (x : Option (BoundaryRunView arity × (W ⊕ DLR)) × ℕ)
    (hSupp : x ∈ support (evalPureRew pp detProver N_max (f3Cont inner v')))
    (hx : x.1 = some a) : a.1 = v' := by
  have hDef : f3Cont inner v' = (inner v' >>= fun o => match o with
      | none => pure none | some out => pure (some (v', out))) := rfl
  rw [hDef, evalPureRew_bind, mem_support_bind_iff] at hSupp
  rcases hSupp with ⟨⟨o, n⟩, _, hMem⟩
  cases o with
  | none =>
      simp only [evalPureRew_pure, map_pure, support_pure, Set.mem_singleton_iff] at hMem
      rw [hMem] at hx; cases hx
  | some out =>
      simp only [evalPureRew_pure, map_pure, support_pure, Set.mem_singleton_iff] at hMem
      rw [hMem] at hx
      injection hx with ha
      rw [← ha]

lemma fork3_fail_le_prefill {arity Q : Nat} {UserH F W DLR : Type} [FieldModel F]
    (pp : PublicParams arity UserH)
    (detProver : OracleComp NovaROSpec (Nat × Vector VestaFp arity × CompressedSNARK arity))
    (hQ : OracleComp.IsQueryBoundP detProver (fun _ => True) Q)
    (modLimbs : Limbs4) (nMod : Nat) (hMod : modLimbs.toNat = nMod)
    (hModEq : nMod = FieldModel.modulus F) (hPos : 1 < nMod) (hBound : nMod < 2 ^ 255)
    (ofCanonical : Limbs4 → F) (hof : ∀ l : Limbs4, l.toNat < nMod → ofCanonical l = (l.toNat : F))
    (getSlot : DecodedBoundary → Nat) (getChal : DecodedBoundary → F)
    (hUniq : SlotUniqueAfterProver pp detProver (fun v => getSlot v.2.1))
    (hMatches : ∀ {tape ns z0 p stP stV logV d ds},
      PureBoundaryTrace pp detProver tape ns z0 p stP stV logV d ds →
      decodeBoundary pp.shapePrimary pp.shapeSecondary
        (logV.toList.filterMap stV.2.1) stV.2.2.toList = some d →
      getSlot d + 1 < stV.2.2.size ∧
      SqueezeMatchesTape modLimbs ofCanonical true stV (getSlot d) (getChal d))
    (inner : BoundaryRunView arity → BoundaryRewindM arity (Option (W ⊕ DLR)))
    (B : Nat) (hB : 0 < B) :
    let N_max := Q + boundaryVerQueryBound pp
    let : MeasurableSpace (List NovaROAns) := ⊤
    (∫⁻ ω : List NovaROAns,
      (match runView pp detProver ω with
       | none => 0
       | some v0 =>
           Pr{let x ← (evalPureRew pp detProver N_max
             (fork3Sha256Ack pp.shapePrimary pp.shapeSecondary getSlot getChal inner B v0))}[x.1 = none])
      ∂𝒟[sampleTape NovaROAns N_max]) ≤
    (∫⁻ ω : List NovaROAns,
      (match runView pp detProver ω with
       | none => 0
       | some v0 =>
           Pr{let x ← (evalPureRew pp detProver N_max (inner v0))}[x.1 = none])
      ∂𝒟[sampleTape NovaROAns N_max]) +
    (Q + 1 : ℝ≥0∞) * (3 / ((nMod - 1 : Nat) : ℝ≥0∞) + 2 / (B : ℝ≥0∞)) := by
  dsimp only
  let _ : MeasurableSpace (List NovaROAns) := ⊤
  set N_max := Q + boundaryVerQueryBound pp
  have hQG : OracleComp.IsQueryBoundP (detCompressedSNARKROMGame pp detProver) (fun _ => True) N_max :=
    detCompressedSNARKROMGame_isQueryBoundP pp detProver hQ
  have hSlotLt : ∀ ω v, runView pp detProver ω = some v → getSlot v.2.1 < v.2.2.2.length := by
    intro ω v hRV
    obtain ⟨_, _, _, _, stV, _, _, htr, hDec, _, hans, _⟩ := runView_decodeBoundary pp detProver hRV
    have h1 := (hMatches htr hDec).1
    rw [hans, Array.length_toList]; omega
  have h12 : (1 : ℝ≥0∞) / ((nMod - 1 : Nat) : ℝ≥0∞) + 2 / ((nMod - 1 : Nat) : ℝ≥0∞) =
      3 / ((nMod - 1 : Nat) : ℝ≥0∞) := by
    rw [← ENNReal.add_div]; norm_num
  rw [← h12]
  have hMain := fork3_fail_le_of_hits pp detProver hQ hQG getSlot getChal hUniq hSlotLt inner B hB
    (fun _ => True) (fun _ _ => True) (fun _ _ _ _ _ => trivial)
    (1 / ((nMod - 1 : Nat) : ℝ≥0∞)) (2 / ((nMod - 1 : Nat) : ℝ≥0∞)) ?_ ?_
  · dsimp only at hMain
    simpa using hMain
  · intro j pref y hPrefLen _
    have h := stage4RerunAt_chal_hit_le pp detProver hQG modLimbs nMod hMod hModEq hPos hBound
      ofCanonical hof true getSlot getChal hMatches (f3Cont inner) (f3Bad1 getChal y) {y}
      (fun v' a x hSupp hx hBad => by
        have hFst := f3Cont_support_fst pp detProver inner v' a x hSupp hx
        unfold f3Bad1 at hBad
        cases h2 : a.2 with
        | inr _ => simp [h2] at hBad
        | inl _ =>
            simp only [h2, beq_iff_eq] at hBad
            rw [hFst] at hBad
            exact Finset.mem_singleton.mpr hBad)
      j pref hPrefLen
    refine le_trans (le_trans (le_of_eq (s4_prEvent_congr_pred _ fun x => by cases x.1 <;> rfl)) h) ?_
    simp only [Finset.card_singleton, Nat.cast_one, ite_true, le_refl]
  · intro j pref y hPrefLen _
    have h := stage4RerunAt_chal_hit_le pp detProver hQG modLimbs nMod hMod hModEq hPos hBound
      ofCanonical hof true getSlot getChal hMatches (f3Cont inner) (f3Bad2 getChal y) {y.1, y.2}
      (fun v' a x hSupp hx hBad => by
        have hFst := f3Cont_support_fst pp detProver inner v' a x hSupp hx
        unfold f3Bad2 at hBad
        cases h2 : a.2 with
        | inr _ => simp [h2] at hBad
        | inl _ =>
            simp only [h2, Bool.or_eq_true, beq_iff_eq] at hBad
            rw [hFst] at hBad
            simpa using hBad)
      j pref hPrefLen
    refine le_trans (le_trans (le_of_eq (s4_prEvent_congr_pred _ fun x => by cases x.1 <;> rfl)) h) ?_
    simp only [ite_true]
    gcongr
    exact_mod_cast (Finset.card_le_two (a := y.1) (b := y.2))

end PrefillBridge

/-! ### Stage-4 Algebra, Root Counting, Role Uniqueness & `≥ qp` Prefix Agreement -/

section Stage4Algebra

/-- Root-counting bound for a non-zero linear equation `a * x + c = 0` over a field. -/
lemma roots_linear_finset {F : Type} [FieldModel F] (a c : F) (ha : a ≠ 0) :
    ∃ S : Finset F, S.card ≤ 1 ∧ ∀ x : F, a * x + c = 0 → x ∈ S := by
  classical
  refine ⟨{-(c * a⁻¹)}, by simp, fun x hx => ?_⟩
  rw [Finset.mem_singleton]
  have h1 : a * x = -c := eq_neg_of_add_eq_zero_left hx
  calc x = a⁻¹ * (a * x) := by rw [inv_mul_cancel_left₀ ha]
    _ = a⁻¹ * (-c) := by rw [h1]
    _ = -(c * a⁻¹) := by ring

/-- Root-counting bound for `a * x⁻¹ + c = 0` (`x ≠ 0`, `a ≠ 0`). -/
lemma roots_cInv_finset {F : Type} [FieldModel F] (a c : F) (ha : a ≠ 0) :
    ∃ S : Finset F, S.card ≤ 1 ∧ ∀ x : F, x ≠ 0 → a * x⁻¹ + c = 0 → x ∈ S := by
  classical
  by_cases hc : c = 0
  · refine ⟨∅, by simp, fun x hx hEq => ?_⟩
    subst hc
    rw [add_zero] at hEq
    exact absurd hEq (mul_ne_zero ha (inv_ne_zero hx))
  · refine ⟨{-(a * c⁻¹)}, by simp, fun x hx hEq => ?_⟩
    rw [Finset.mem_singleton]
    have hMul : c * x + a = 0 := by
      have h0 : (a * x⁻¹ + c) * x = 0 := by rw [hEq, zero_mul]
      rw [add_mul, mul_assoc, inv_mul_cancel₀ hx, mul_one, add_comm] at h0
      exact h0
    have h1 : c * x = -a := eq_neg_of_add_eq_zero_left hMul
    calc x = c⁻¹ * (c * x) := by rw [inv_mul_cancel_left₀ hc]
      _ = c⁻¹ * (-a) := by rw [h1]
      _ = -(a * c⁻¹) := by ring

/-- Root-counting bound for `a * u^2 + b * u⁻² + c = 0` (`u ≠ 0`, `(a, b) ≠ (0, 0)`): at most 4 roots. -/
lemma roots_u2_uInv2_finset {F : Type} [FieldModel F] (a b c : F) (hNe : a ≠ 0 ∨ b ≠ 0) :
    ∃ S : Finset F, S.card ≤ 4 ∧ ∀ u : F, u ≠ 0 → a * (u * u) + b * (u⁻¹ * u⁻¹) + c = 0 → u ∈ S := by
  classical
  let P : Polynomial F := Polynomial.C a * Polynomial.X ^ 4 + Polynomial.C c * Polynomial.X ^ 2 + Polynomial.C b
  have hPne : P ≠ 0 := by
    intro h0
    rcases hNe with ha | hb
    · have hc4 : P.coeff 4 = a := by
        simp [P, Polynomial.coeff_X_pow]
      rw [h0, Polynomial.coeff_zero] at hc4
      exact ha hc4.symm
    · have hc0 : P.coeff 0 = b := by
        simp [P, Polynomial.coeff_X_pow]
      rw [h0, Polynomial.coeff_zero] at hc0
      exact hb hc0.symm
  have hDeg : P.natDegree ≤ 4 := by
    have h1 : (Polynomial.C a * Polynomial.X ^ 4).natDegree ≤ 4 :=
      le_trans Polynomial.natDegree_mul_le (by simp)
    have h2 : (Polynomial.C c * Polynomial.X ^ 2).natDegree ≤ 2 :=
      le_trans Polynomial.natDegree_mul_le (by simp)
    have h3 : (Polynomial.C b).natDegree ≤ 0 := by simp
    exact le_trans (Polynomial.natDegree_add_le _ _) (max_le
      (le_trans (Polynomial.natDegree_add_le _ _) (max_le h1 (by omega))) (by omega))
  refine ⟨P.roots.toFinset, le_trans (Multiset.toFinset_card_le _)
    (le_trans (Polynomial.card_roots' P) hDeg), fun u hu hEq => ?_⟩
  rw [Multiset.mem_toFinset, Polynomial.mem_roots hPne, Polynomial.IsRoot.def]
  have hEval : Polynomial.eval u P = a * u ^ 4 + c * u ^ 2 + b := by
    simp [P]
  rw [hEval]
  have hMul : (a * (u * u) + b * (u⁻¹ * u⁻¹) + c) * (u * u) = 0 := by rw [hEq, zero_mul]
  have hu2 : (u⁻¹ * u⁻¹) * (u * u) = 1 := by
    calc (u⁻¹ * u⁻¹) * (u * u) = (u⁻¹ * u) * (u⁻¹ * u) := by ring
      _ = 1 * 1 := by rw [inv_mul_cancel₀ hu]
      _ = 1 := mul_one 1
  have hExpand : (a * (u * u) + b * (u⁻¹ * u⁻¹) + c) * (u * u) = a * u ^ 4 + c * u ^ 2 + b := by
    calc (a * (u * u) + b * (u⁻¹ * u⁻¹) + c) * (u * u)
        = a * (u * u * (u * u)) + b * ((u⁻¹ * u⁻¹) * (u * u)) + c * (u * u) := by ring
      _ = a * u ^ 4 + b * 1 + c * u ^ 2 := by rw [hu2]; ring
      _ = a * u ^ 4 + c * u ^ 2 + b := by ring
  rw [← hExpand]; exact hMul

/-- Affine functional on `Stage4LinOut F (2^k) k` depending on `(uL, uR, cInv)` and a constant. -/
structure LinFunc (F : Type) (k : Nat) where
  const : F
  uL : Fin k → F
  uR : Fin k → F
  cInv : F

/-- Zero `LinFunc` with only constant term `c0`. -/
def LinFunc.ofConst {F : Type} [Zero F] {k : Nat} (c0 : F) : LinFunc F k where
  const := c0
  uL := fun _ => 0
  uR := fun _ => 0
  cInv := 0

/-- Update index `r` of a `LinFunc`. -/
def LinFunc.setU {F : Type} {k : Nat} (L : LinFunc F k) (r : Fin k) (α β : F) : LinFunc F k where
  const := L.const
  uL := Function.update L.uL r α
  uR := Function.update L.uR r β
  cInv := L.cInv

/-- Update the `cInv` coefficient of a `LinFunc`. -/
def LinFunc.setC {F : Type} {k : Nat} (L : LinFunc F k) (γ : F) : LinFunc F k where
  const := L.const
  uL := L.uL
  uR := L.uR
  cInv := γ

/-- Linear combination `P_y - w * P_s` of two `LinFunc`s. -/
def LinFunc.subMul {F : Type} [FieldModel F] {k : Nat}
    (Py : LinFunc F k) (w : F) (Ps : LinFunc F k) : LinFunc F k where
  const := Py.const - w * Ps.const
  uL := fun i => Py.uL i - w * Ps.uL i
  uR := fun i => Py.uR i - w * Ps.uR i
  cInv := Py.cInv - w * Ps.cInv

/-- Truncate a `LinFunc` to indices `≤ r` (zeroing `> r` and `cInv`). -/
def LinFunc.truncLe {F : Type} [Zero F] {k : Nat} (r : Nat) (L : LinFunc F k) : LinFunc F k where
  const := L.const
  uL := fun i => if i.val ≤ r then L.uL i else 0
  uR := fun i => if i.val ≤ r then L.uR i else 0
  cInv := 0

/-- Evaluate a `LinFunc` on a `Stage4LinOut`. -/
def evalLinFunc {F : Type} [FieldModel F] {k : Nat} (L : LinFunc F k)
    (o : Stage4LinOut F (2 ^ k) k) : F :=
  L.const + (∑ i : Fin k, (L.uL i * o.uL.getD i.val 0 + L.uR i * o.uR.getD i.val 0)) + L.cInv * o.cInv

/-- Evaluate a `LinFunc` directly on the base challenges `(sp.us, sp.c)`. -/
def evalLinFuncBase {F : Type} [FieldModel F] {k : Nat} (L : LinFunc F k)
    (sp : DecodedSpartan F) : F :=
  L.const + (∑ i : Fin k, let u := sp.us.getD i.val 0; L.uL i * (u * u) + L.uR i * (u⁻¹ * u⁻¹)) +
    L.cInv * sp.c⁻¹

/-- Inner-product residual `s(o) = ⟨o.a, eq(rU)⟩ - vComb`. -/
def sVal {F : Type} [FieldModel F] {k : Nat} (rU : Array F) (vComb : F)
    (o : Stage4LinOut F (2 ^ k) k) : F :=
  MLE.innerProd o.a (EqPoly.evals rU) - vComb

lemma evalLinFunc_linComb2 {F : Type} [FieldModel F] {k : Nat} (L : LinFunc F k)
    (l0 l1 : F) (hSum : l0 + l1 = 1) (o0 o1 : Stage4LinOut F (2 ^ k) k) :
    evalLinFunc L (stage4LinComb2Out (2 ^ k) k l0 o0 l1 o1) =
      l0 * evalLinFunc L o0 + l1 * evalLinFunc L o1 := by
  unfold evalLinFunc stage4LinComb2Out stage4LinComb2
  dsimp only
  have hGet : ∀ (a0 a1 : Array F) (i : Fin k),
      (Array.ofFn (n := k) fun j : Fin k => l0 * a0.getD j.val 0 + l1 * a1.getD j.val 0).getD i.val 0 =
      l0 * a0.getD i.val 0 + l1 * a1.getD i.val 0 := fun a0 a1 i => by
    simp [Array.getD, i.isLt]
  simp_rw [hGet]
  have hS : (∑ i : Fin k,
      (L.uL i * (l0 * o0.uL.getD i.val 0 + l1 * o1.uL.getD i.val 0) +
       L.uR i * (l0 * o0.uR.getD i.val 0 + l1 * o1.uR.getD i.val 0))) =
      l0 * (∑ i : Fin k, (L.uL i * o0.uL.getD i.val 0 + L.uR i * o0.uR.getD i.val 0)) +
      l1 * (∑ i : Fin k, (L.uL i * o1.uL.getD i.val 0 + L.uR i * o1.uR.getD i.val 0)) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => by ring
  rw [hS]
  calc L.const + _ + L.cInv * (l0 * o0.cInv + l1 * o1.cInv)
      = (l0 + l1) * L.const + _ + L.cInv * (l0 * o0.cInv + l1 * o1.cInv) := by rw [hSum, one_mul]
    _ = _ := by ring

lemma evalLinFunc_linComb3 {F : Type} [FieldModel F] {k : Nat} (L : LinFunc F k)
    (m0 m1 m2 : F) (hSum : m0 + m1 + m2 = 1) (o0 o1 o2 : Stage4LinOut F (2 ^ k) k) :
    evalLinFunc L (stage4LinComb3Out (2 ^ k) k m0 o0 m1 o1 m2 o2) =
      m0 * evalLinFunc L o0 + m1 * evalLinFunc L o1 + m2 * evalLinFunc L o2 := by
  unfold evalLinFunc stage4LinComb3Out stage4LinComb3
  dsimp only
  have hGet : ∀ (a0 a1 a2 : Array F) (i : Fin k),
      (Array.ofFn (n := k) fun j : Fin k =>
        m0 * a0.getD j.val 0 + m1 * a1.getD j.val 0 + m2 * a2.getD j.val 0).getD i.val 0 =
      m0 * a0.getD i.val 0 + m1 * a1.getD i.val 0 + m2 * a2.getD i.val 0 := fun a0 a1 a2 i => by
    simp [Array.getD, i.isLt]
  simp_rw [hGet]
  have hS : (∑ i : Fin k,
      (L.uL i * (m0 * o0.uL.getD i.val 0 + m1 * o1.uL.getD i.val 0 + m2 * o2.uL.getD i.val 0) +
       L.uR i * (m0 * o0.uR.getD i.val 0 + m1 * o1.uR.getD i.val 0 + m2 * o2.uR.getD i.val 0))) =
      m0 * (∑ i : Fin k, (L.uL i * o0.uL.getD i.val 0 + L.uR i * o0.uR.getD i.val 0)) +
      m1 * (∑ i : Fin k, (L.uL i * o1.uL.getD i.val 0 + L.uR i * o1.uR.getD i.val 0)) +
      m2 * (∑ i : Fin k, (L.uL i * o2.uL.getD i.val 0 + L.uR i * o2.uR.getD i.val 0)) := by
    rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => by ring
  rw [hS]
  calc L.const + _ + L.cInv * (m0 * o0.cInv + m1 * o1.cInv + m2 * o2.cInv)
      = (m0 + m1 + m2) * L.const + _ + L.cInv * (m0 * o0.cInv + m1 * o1.cInv + m2 * o2.cInv) := by
        rw [hSum, one_mul]
    _ = _ := by ring

lemma innerProd_linComb2 {F : Type} [FieldModel F] (n : Nat)
    (l0 l1 : F) (a0 a1 b : Array F) (hb : b.size = n) (h0 : a0.size = n) (h1 : a1.size = n) :
    MLE.innerProd (stage4LinComb2 n l0 a0 l1 a1) b =
      l0 * MLE.innerProd a0 b + l1 * MLE.innerProd a1 b := by
  have hEq : stage4LinComb2 n l0 a0 l1 a1 = stage4LinComb3 n l0 a0 l1 a1 0 a1 := by
    unfold stage4LinComb2 stage4LinComb3
    congr 1; funext i; ring
  rw [hEq, innerProd_linComb3 l0 l1 0 h0 h1 h1 hb]
  ring

lemma sVal_linComb2 {F : Type} [FieldModel F] {k : Nat} (rU : Array F) (hrU : rU.size = k)
    (vComb l0 l1 : F) (hSum : l0 + l1 = 1) (o0 o1 : Stage4LinOut F (2 ^ k) k)
    (h0 : o0.a.size = 2 ^ k) (h1 : o1.a.size = 2 ^ k) :
    sVal rU vComb (stage4LinComb2Out (2 ^ k) k l0 o0 l1 o1) =
      l0 * sVal rU vComb o0 + l1 * sVal rU vComb o1 := by
  unfold sVal stage4LinComb2Out
  dsimp only
  have hEqSz : (EqPoly.evals rU).size = 2 ^ k := by rw [EqPoly.evals_size, hrU]
  rw [innerProd_linComb2 (2 ^ k) l0 l1 o0.a o1.a (EqPoly.evals rU) hEqSz h0 h1]
  calc l0 * MLE.innerProd o0.a (EqPoly.evals rU) + l1 * MLE.innerProd o1.a (EqPoly.evals rU) - vComb
      = l0 * MLE.innerProd o0.a (EqPoly.evals rU) + l1 * MLE.innerProd o1.a (EqPoly.evals rU) -
          (l0 + l1) * vComb := by rw [hSum, one_mul]
    _ = _ := by ring

lemma sVal_linComb3 {F : Type} [FieldModel F] {k : Nat} (rU : Array F) (hrU : rU.size = k)
    (vComb m0 m1 m2 : F) (hSum : m0 + m1 + m2 = 1) (o0 o1 o2 : Stage4LinOut F (2 ^ k) k)
    (h0 : o0.a.size = 2 ^ k) (h1 : o1.a.size = 2 ^ k) (h2 : o2.a.size = 2 ^ k) :
    sVal rU vComb (stage4LinComb3Out (2 ^ k) k m0 o0 m1 o1 m2 o2) =
      m0 * sVal rU vComb o0 + m1 * sVal rU vComb o1 + m2 * sVal rU vComb o2 := by
  unfold sVal stage4LinComb3Out
  dsimp only
  have hEqSz : (EqPoly.evals rU).size = 2 ^ k := by rw [EqPoly.evals_size, hrU]
  rw [innerProd_linComb3 m0 m1 m2 h0 h1 h2 hEqSz]
  calc m0 * MLE.innerProd o0.a (EqPoly.evals rU) + m1 * MLE.innerProd o1.a (EqPoly.evals rU) +
          m2 * MLE.innerProd o2.a (EqPoly.evals rU) - vComb
      = m0 * MLE.innerProd o0.a (EqPoly.evals rU) + m1 * MLE.innerProd o1.a (EqPoly.evals rU) +
          m2 * MLE.innerProd o2.a (EqPoly.evals rU) - (m0 + m1 + m2) * vComb := by rw [hSum, one_mul]
    _ = _ := by ring

lemma evalLinFunc_setC {F : Type} [FieldModel F] {k : Nat} (L : LinFunc F k) (γ : F)
    (hC0 : L.cInv = 0) (o : Stage4LinOut F (2 ^ k) k) :
    evalLinFunc (L.setC γ) o = evalLinFunc L o + γ * o.cInv := by
  unfold evalLinFunc LinFunc.setC
  rw [hC0, zero_mul, add_zero]

lemma evalLinFunc_setU {F : Type} [FieldModel F] {k : Nat} (L : LinFunc F k) (r : Fin k) (α β : F)
    (hL0 : L.uL r = 0) (hR0 : L.uR r = 0) (o : Stage4LinOut F (2 ^ k) k) :
    evalLinFunc (L.setU r α β) o =
      evalLinFunc L o + α * o.uL.getD r.val 0 + β * o.uR.getD r.val 0 := by
  unfold evalLinFunc LinFunc.setU
  have hSum : (∑ i : Fin k,
      (Function.update L.uL r α i * o.uL.getD i.val 0 +
       Function.update L.uR r β i * o.uR.getD i.val 0)) =
      (∑ i : Fin k, (L.uL i * o.uL.getD i.val 0 + L.uR i * o.uR.getD i.val 0)) +
      (α * o.uL.getD r.val 0 + β * o.uR.getD r.val 0) := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ r),
      ← Finset.add_sum_erase _ (fun i : Fin k => L.uL i * o.uL.getD i.val 0 + L.uR i * o.uR.getD i.val 0)
        (Finset.mem_univ r)]
    simp only [Function.update_self, hL0, hR0, zero_mul, add_zero, zero_add]
    have hRest : (∑ i ∈ Finset.univ.erase r,
        (Function.update L.uL r α i * o.uL.getD i.val 0 +
         Function.update L.uR r β i * o.uR.getD i.val 0)) =
        ∑ i ∈ Finset.univ.erase r, (L.uL i * o.uL.getD i.val 0 + L.uR i * o.uR.getD i.val 0) := by
      refine Finset.sum_congr rfl fun i hi => ?_
      have hne : i ≠ r := (Finset.mem_erase.mp hi).1
      simp [Function.update_of_ne hne]
    rw [hRest]; ring
  rw [hSum]; ring

/-- Algebraic elimination step for `stage4SolveC`: given `l0 * v0 + l1 * v1 = 0` where
`l0 = o1.cInv / (o1.cInv - o0.cInv)`, `l1 = -o0.cInv / (o1.cInv - o0.cInv)` and `o0.cInv ≠ 0`,
we obtain `v1 + (-v0 * o0.cInv⁻¹) * o1.cInv = 0`. -/
lemma solveC_elim_alg {F : Type} [FieldModel F] (c0 c1 v0 v1 : F)
    (hc0 : c0 ≠ 0) (hNe : c0 ≠ c1)
    (hZero : (c1 * (c1 - c0)⁻¹) * v0 + (-(c0 * (c1 - c0)⁻¹)) * v1 = 0) :
    v1 + (-(v0 * c0⁻¹)) * c1 = 0 := by
  have hd : c1 - c0 ≠ 0 := sub_ne_zero.mpr hNe.symm
  have h1 : c1 * v0 - c0 * v1 = 0 := by
    have hMul : ((c1 * (c1 - c0)⁻¹) * v0 + (-(c0 * (c1 - c0)⁻¹)) * v1) * (c1 - c0) = 0 := by
      rw [hZero, zero_mul]
    have hEq : ((c1 * (c1 - c0)⁻¹) * v0 + (-(c0 * (c1 - c0)⁻¹)) * v1) * (c1 - c0) =
        c1 * v0 - c0 * v1 := by
      calc _ = c1 * v0 * ((c1 - c0)⁻¹ * (c1 - c0)) - c0 * v1 * ((c1 - c0)⁻¹ * (c1 - c0)) := by ring
        _ = c1 * v0 * 1 - c0 * v1 * 1 := by rw [inv_mul_cancel₀ hd]
        _ = c1 * v0 - c0 * v1 := by ring
    rwa [hEq] at hMul
  have h2 : (-c0⁻¹) * (c1 * v0 - c0 * v1) = 0 := by rw [h1, mul_zero]
  have h3 : (-c0⁻¹) * (c1 * v0 - c0 * v1) = v1 + (-(v0 * c0⁻¹)) * c1 := by
    calc _ = (c0⁻¹ * c0) * v1 + (-(v0 * c0⁻¹)) * c1 := by ring
      _ = 1 * v1 + (-(v0 * c0⁻¹)) * c1 := by rw [inv_mul_cancel₀ hc0]
      _ = v1 + (-(v0 * c0⁻¹)) * c1 := by ring
  rwa [h3] at h2

/-- Algebraic elimination step for `stage4SolveU`: given `m0 * v0 + m1 * v1 + m2 * v2 = 0` where
`m0 = det12 / det, m1 = det20 / det, m2 = det01 / det` (`det01 ≠ 0, det ≠ 0`), we obtain
`v2 + α * x2 + β * y2 = 0` with `α = (y0 * v1 - y1 * v0) * det01⁻¹`, `β = (x1 * v0 - x0 * v1) * det01⁻¹`. -/
lemma solveU_elim_alg {F : Type} [FieldModel F] (x0 y0 x1 y1 x2 y2 v0 v1 v2 : F)
    (hDet01 : x0 * y1 - x1 * y0 ≠ 0)
    (hDet : (x1 * y2 - x2 * y1) + (x2 * y0 - x0 * y2) + (x0 * y1 - x1 * y0) ≠ 0)
    (hZero :
      ((x1 * y2 - x2 * y1) * ((x1 * y2 - x2 * y1) + (x2 * y0 - x0 * y2) + (x0 * y1 - x1 * y0))⁻¹) * v0 +
      ((x2 * y0 - x0 * y2) * ((x1 * y2 - x2 * y1) + (x2 * y0 - x0 * y2) + (x0 * y1 - x1 * y0))⁻¹) * v1 +
      ((x0 * y1 - x1 * y0) * ((x1 * y2 - x2 * y1) + (x2 * y0 - x0 * y2) + (x0 * y1 - x1 * y0))⁻¹) * v2 = 0) :
    v2 + ((y0 * v1 - y1 * v0) * (x0 * y1 - x1 * y0)⁻¹) * x2 +
         ((x1 * v0 - x0 * v1) * (x0 * y1 - x1 * y0)⁻¹) * y2 = 0 := by
  set d01 := x0 * y1 - x1 * y0
  set d12 := x1 * y2 - x2 * y1
  set d20 := x2 * y0 - x0 * y2
  set d := d12 + d20 + d01
  have h1 : d12 * v0 + d20 * v1 + d01 * v2 = 0 := by
    have hMul : ((d12 * d⁻¹) * v0 + (d20 * d⁻¹) * v1 + (d01 * d⁻¹) * v2) * d = 0 := by
      rw [hZero, zero_mul]
    have hEq : ((d12 * d⁻¹) * v0 + (d20 * d⁻¹) * v1 + (d01 * d⁻¹) * v2) * d =
        d12 * v0 + d20 * v1 + d01 * v2 := by
      calc _ = (d12 * v0 + d20 * v1 + d01 * v2) * (d⁻¹ * d) := by ring
        _ = (d12 * v0 + d20 * v1 + d01 * v2) * 1 := by rw [inv_mul_cancel₀ hDet]
        _ = _ := mul_one _
    rwa [hEq] at hMul
  have h2 : d01⁻¹ * (d12 * v0 + d20 * v1 + d01 * v2) = 0 := by rw [h1, mul_zero]
  have h3 : d01⁻¹ * (d12 * v0 + d20 * v1 + d01 * v2) =
      v2 + ((y0 * v1 - y1 * v0) * d01⁻¹) * x2 + ((x1 * v0 - x0 * v1) * d01⁻¹) * y2 := by
    calc _ = (d01⁻¹ * d01) * v2 + ((y0 * v1 - y1 * v0) * d01⁻¹) * x2 +
               ((x1 * v0 - x0 * v1) * d01⁻¹) * y2 := by dsimp only [d12, d20]; ring
      _ = 1 * v2 + ((y0 * v1 - y1 * v0) * d01⁻¹) * x2 +
               ((x1 * v0 - x0 * v1) * d01⁻¹) * y2 := by rw [inv_mul_cancel₀ hDet01]
      _ = v2 + ((y0 * v1 - y1 * v0) * d01⁻¹) * x2 +
               ((x1 * v0 - x0 * v1) * d01⁻¹) * y2 := by rw [one_mul]
  rwa [h3] at h2

end Stage4Algebra

section Stage4Branch

/-- Index of the Stage-4 IPA challenges in transcript order: `w < u 0 < ... < u (k-1) < c`. -/
inductive Stage4Idx (k : Nat) where
  | w
  | u (i : Fin k)
  | c
  deriving DecidableEq

def Stage4Idx.rank {k : Nat} : Stage4Idx k → Nat
  | .w => 0
  | .u i => i.val + 1
  | .c => k + 1

lemma Stage4Idx.rank_inj {k : Nat} {r₁ r₂ : Stage4Idx k} (h : r₁.rank = r₂.rank) : r₁ = r₂ := by
  cases r₁ with
  | w =>
      cases r₂ with
      | w => rfl
      | u i => simp [Stage4Idx.rank] at h
      | c => simp [Stage4Idx.rank] at h
  | u i =>
      cases r₂ with
      | w => simp [Stage4Idx.rank] at h
      | u j => simp [Stage4Idx.rank] at h; exact congrArg Stage4Idx.u (Fin.ext h)
      | c => simp [Stage4Idx.rank] at h; omega
  | c =>
      cases r₂ with
      | w => simp [Stage4Idx.rank] at h
      | u j => simp [Stage4Idx.rank] at h; omega
      | c => rfl

def stage4Slot {F : Type} {k : Nat} (sp : DecodedSpartan F) : Stage4Idx k → Nat
  | .w => sp.wSlot
  | .u i => sp.uSlots.getD i.val 0
  | .c => sp.cSlot

def stage4Chal {F : Type} [Zero F] {k : Nat} (sp : DecodedSpartan F) : Stage4Idx k → F
  | .w => sp.w
  | .u i => sp.us.getD i.val 0
  | .c => sp.c

def stage4NonZero {k : Nat} : Stage4Idx k → Bool
  | .w => true
  | .u _ => true
  | .c => false

/-- Pure prefix predicate: `detProver` finishes using at most `b` fresh queries on `pref`. -/
def proverFinishedBy {arity : Nat}
    (detProver : OracleComp NovaROSpec (Nat × Vector VestaFp arity × CompressedSNARK arity))
    (pref : List NovaROAns) (b : Nat) : Prop :=
  (runDetState projNovaROAns pref detProver (∅, fun _ => none, #[])).2.2.2.size ≤ b

lemma proverFinishedBy_iff_of_agree {arity : Nat}
    (detProver : OracleComp NovaROSpec (Nat × Vector VestaFp arity × CompressedSNARK arity))
    {t₁ t₂ : List NovaROAns} {b : Nat}
    (hAgree : ∀ i < b + 1, t₂[i]?.getD default = t₁[i]?.getD default) :
    proverFinishedBy detProver t₁ b ↔ proverFinishedBy detProver t₂ b := by
  unfold proverFinishedBy
  constructor
  · intro h
    have hEq := runDetState_eq_of_agree_on_final projNovaROAns t₁ t₂ (b + 1)
      (fun i hi => (hAgree i hi).symm) detProver (∅, fun _ => none, #[]) (Nat.le_succ_of_le h)
    rw [← hEq]; exact h
  · intro h
    have hEq := runDetState_eq_of_agree_on_final projNovaROAns t₂ t₁ (b + 1)
      hAgree detProver (∅, fun _ => none, #[]) (Nat.le_succ_of_le h)
    rw [← hEq]; exact h

lemma proverFinishedBy_take_iff {arity : Nat}
    (detProver : OracleComp NovaROSpec (Nat × Vector VestaFp arity × CompressedSNARK arity))
    {ω : List NovaROAns} {b : Nat} :
    proverFinishedBy detProver (ω.take (b + 1)) b ↔ proverFinishedBy detProver ω b :=
  proverFinishedBy_iff_of_agree detProver fun i hi => by
    rw [List.getElem?_take_of_lt hi]

lemma proverFinishedBy_append_iff {arity : Nat}
    (detProver : OracleComp NovaROSpec (Nat × Vector VestaFp arity × CompressedSNARK arity))
    {pref tail : List NovaROAns} {b : Nat} (hLen : pref.length = b + 1) :
    proverFinishedBy detProver pref b ↔ proverFinishedBy detProver (pref ++ tail) b :=
  proverFinishedBy_iff_of_agree detProver fun i hi => by
    rw [List.getElem?_append_left (by omega)]

lemma decodeSqueezeList_prefix_extract {F : Type}
    (modLimbs : Limbs4) (ofCanonical : Limbs4 → F) (fb : F) (nonZero : Bool)
    (slots : List Nat) (ans : List NovaROAns) :
    ∀ (m pos : Nat) {bs : List Nat} {xs : Array F} {pos' : Nat},
      decodeSqueezeList modLimbs ofCanonical fb nonZero slots ans pos m = some (bs, xs, pos') →
      ∀ idx ≤ m, ∃ pIdx ≤ pos',
        decodeSqueezeList modLimbs ofCanonical fb nonZero slots ans pos idx =
          some (bs.take idx, xs.extract 0 idx, pIdx)
  | 0, pos, bs, xs, pos', hDec, idx, hIdx => by
      have h0 : idx = 0 := by omega
      subst h0
      simp only [decodeSqueezeList, Option.some.injEq, Prod.mk.injEq] at hDec
      rcases hDec with ⟨rfl, rfl, rfl⟩
      exact ⟨pos, le_rfl, by simp [decodeSqueezeList]⟩
  | m + 1, pos, bs, xs, pos', hDec, idx, hIdx => by
      rcases Nat.lt_or_eq_of_le hIdx with hLt | rfl
      · simp only [decodeSqueezeList, bind, Option.bind] at hDec
        cases h1 : decodeSqueezeList modLimbs ofCanonical fb nonZero slots ans pos m with
        | none => simp [h1] at hDec
        | some r1 =>
            simp only [h1] at hDec
            cases h2 : decodeSqueeze modLimbs ofCanonical fb nonZero slots ans r1.2.2 with
            | none => simp [h2] at hDec
            | some r2 =>
                simp only [h2, Option.some.injEq, Prod.mk.injEq] at hDec
                rcases hDec with ⟨rfl, rfl, rfl⟩
                have hLen := decodeSqueezeList_len _ _ _ _ _ _ m pos h1
                have hPosLt := decodeSqueeze_pos_lt _ _ _ _ _ _ h2
                obtain ⟨pIdx, hpLe, hpDec⟩ :=
                  decodeSqueezeList_prefix_extract modLimbs ofCanonical fb nonZero slots ans m pos h1 idx (by omega)
                refine ⟨pIdx, le_trans hpLe (le_of_lt hPosLt), ?_⟩
                rw [hpDec]
                refine congrArg some (Prod.ext (List.take_append_of_le_length (by omega)).symm (Prod.ext ?_ rfl))
                apply Array.ext
                · simp [Array.size_extract]; omega
                · intro i hi1 hi2
                  simp only [Array.getElem_extract, Nat.zero_add]
                  have hiLt : i < r1.2.1.size := by
                    simp only [Array.size_extract, Nat.sub_zero] at hi1
                    exact lt_of_lt_of_le hi1 (Nat.min_le_right _ _)
                  rw [Array.getElem_push_lt hiLt]
      · have hLen := decodeSqueezeList_len _ _ _ _ _ _ (m + 1) pos hDec
        refine ⟨pos', le_rfl, ?_⟩
        rw [hDec]
        refine congrArg some (Prod.ext (List.take_of_length_le (le_of_eq hLen.1)).symm (Prod.ext ?_ rfl))
        apply Array.ext
        · simp [hLen.2]
        · intro i _ _; simp [Array.getElem_extract]

lemma decodeSpartanSlots_prefix_w_us_eq {F : Type} [Zero F]
    (modLimbs : Limbs4) (ofCanonical : Limbs4 → F) (zeroF oneF : F)
    (shape : R1CSShape F) (slots₁ slots₂ : List Nat) (ans₁ ans₂ : List NovaROAns) (m₀ j₁ pos : Nat)
    (hSl : ∀ i ≤ m₀, slots₂[i]? = slots₁[i]? ∧ ∃ b ≤ j₁, slots₁[i]? = some b)
    (hAns : ∀ b ≤ j₁, ans₂[b]? = ans₁[b]?)
    {sp₁ sp₂ : DecodedSpartan F}
    (hDec₁ : decodeSpartanSlots modLimbs ofCanonical zeroF oneF shape slots₁ ans₁ pos = some sp₁)
    (hDec₂ : decodeSpartanSlots modLimbs ofCanonical zeroF oneF shape slots₂ ans₂ pos = some sp₂)
    (idx : Nat) (hIdx : idx ≤ shape.numRoundsK)
    {pU0 pIdx : Nat}
    (hpIdxLe : pIdx ≤ m₀)
    (hSub : decodeSqueezeList modLimbs ofCanonical oneF true slots₁ ans₁ pU0 idx =
      some (sp₁.uSlots.take idx, sp₁.us.extract 0 idx, pIdx))
    (hpU0Eq : ∃ pos1 pos2 pos3 pos4 pos5 pos6 pos7,
      decodeSqueezeArray modLimbs ofCanonical zeroF slots₁ ans₁ pos shape.numRoundsX = some (sp₁.tauSlot, sp₁.tau, pos1) ∧
      decodeSqueezeList modLimbs ofCanonical zeroF false slots₁ ans₁ pos1 shape.numRoundsX = some (sp₁.rXSlots, sp₁.rX, pos2) ∧
      decodeSqueeze modLimbs ofCanonical zeroF false slots₁ ans₁ pos2 = some (sp₁.rInSlot, sp₁.rIn, pos3) ∧
      decodeSqueezeList modLimbs ofCanonical zeroF false slots₁ ans₁ pos3 shape.numRoundsY = some (sp₁.rYSlots, sp₁.rY, pos4) ∧
      decodeSqueeze modLimbs ofCanonical zeroF false slots₁ ans₁ pos4 = some (sp₁.betaSlot, sp₁.beta, pos5) ∧
      decodeSqueezeList modLimbs ofCanonical zeroF false slots₁ ans₁ pos5 shape.numRoundsK = some (sp₁.rUSlots, sp₁.rU, pos6) ∧
      decodeSqueeze modLimbs ofCanonical zeroF false slots₁ ans₁ pos6 = some (sp₁.alphaSlot, sp₁.alpha, pos7) ∧
      decodeSqueeze modLimbs ofCanonical oneF true slots₁ ans₁ pos7 = some (sp₁.wSlot, sp₁.w, pU0)) :
    sp₂.w = sp₁.w ∧ sp₂.rU = sp₁.rU ∧ sp₂.alpha = sp₁.alpha ∧
    ∀ i < idx, sp₂.us.getD i 0 = sp₁.us.getD i 0 := by
  rcases hpU0Eq with ⟨pos1, pos2, pos3, pos4, pos5, pos6, pos7, h1, h2, h3, h4, h5, h6, h7, h8⟩
  have hpU0Le : pU0 ≤ pIdx := decodeSqueezeList_pos_le _ _ _ _ _ _ _ _ hSub
  have hp7 : pos7 < pU0 := decodeSqueeze_pos_lt _ _ _ _ _ _ h8
  have hp6 : pos6 < pos7 := decodeSqueeze_pos_lt _ _ _ _ _ _ h7
  have hp5 : pos5 ≤ pos6 := decodeSqueezeList_pos_le _ _ _ _ _ _ _ _ h6
  have hp4 : pos4 < pos5 := decodeSqueeze_pos_lt _ _ _ _ _ _ h5
  have hp3 : pos3 ≤ pos4 := decodeSqueezeList_pos_le _ _ _ _ _ _ _ _ h4
  have hp2 : pos2 < pos3 := decodeSqueeze_pos_lt _ _ _ _ _ _ h3
  have hp1 : pos1 ≤ pos2 := decodeSqueezeList_pos_le _ _ _ _ _ _ _ _ h2
  have k1 := decodeSqueezeArray_prefix_eq _ _ _ _ _ _ _ m₀ j₁ hSl hAns h1 (by omega)
  have k2 := decodeSqueezeList_prefix_eq _ _ _ _ _ _ _ _ m₀ j₁ hSl hAns _ _ h2 (by omega)
  have k3 := decodeSqueeze_prefix_eq _ _ _ _ _ _ _ _ m₀ j₁ hSl hAns h3 (by omega)
  have k4 := decodeSqueezeList_prefix_eq _ _ _ _ _ _ _ _ m₀ j₁ hSl hAns _ _ h4 (by omega)
  have k5 := decodeSqueeze_prefix_eq _ _ _ _ _ _ _ _ m₀ j₁ hSl hAns h5 (by omega)
  have k6 := decodeSqueezeList_prefix_eq _ _ _ _ _ _ _ _ m₀ j₁ hSl hAns _ _ h6 (by omega)
  have k7 := decodeSqueeze_prefix_eq _ _ _ _ _ _ _ _ m₀ j₁ hSl hAns h7 (by omega)
  have k8 := decodeSqueeze_prefix_eq _ _ _ _ _ _ _ _ m₀ j₁ hSl hAns h8 (by omega)
  have kSub := decodeSqueezeList_prefix_eq _ _ _ _ _ _ _ _ m₀ j₁ hSl hAns _ _ hSub (by omega)
  dsimp only [decodeSpartanSlots] at hDec₂
  rw [k1] at hDec₂; simp only [Option.bind_eq_bind, Option.bind_some] at hDec₂
  rw [k2] at hDec₂; simp only [Option.bind_some] at hDec₂
  rw [k3] at hDec₂; simp only [Option.bind_some] at hDec₂
  rw [k4] at hDec₂; simp only [Option.bind_some] at hDec₂
  rw [k5] at hDec₂; simp only [Option.bind_some] at hDec₂
  rw [k6] at hDec₂; simp only [Option.bind_some] at hDec₂
  rw [k7] at hDec₂; simp only [Option.bind_some] at hDec₂
  rw [k8] at hDec₂; simp only [Option.bind_some] at hDec₂
  cases h9 : decodeSqueezeList modLimbs ofCanonical oneF true slots₂ ans₂ pU0 shape.numRoundsK with
  | none => simp [h9] at hDec₂
  | some r9 =>
      rcases r9 with ⟨uSlots2, us2, pos9_2⟩
      simp only [h9, Option.bind_some] at hDec₂
      cases h10 : decodeSqueeze modLimbs ofCanonical zeroF false slots₂ ans₂ pos9_2 with
      | none => simp [h10] at hDec₂
      | some r10 =>
          rcases r10 with ⟨cSlot2, c2, pos10_2⟩
          simp only [h10, Option.bind_some, Option.some.injEq] at hDec₂
          subst hDec₂
          have hLen1 : sp₁.us.size = shape.numRoundsK := by
            dsimp only [decodeSpartanSlots] at hDec₁
            rw [h1] at hDec₁; simp only [Option.bind_eq_bind, Option.bind_some] at hDec₁
            rw [h2] at hDec₁; simp only [Option.bind_some] at hDec₁
            rw [h3] at hDec₁; simp only [Option.bind_some] at hDec₁
            rw [h4] at hDec₁; simp only [Option.bind_some] at hDec₁
            rw [h5] at hDec₁; simp only [Option.bind_some] at hDec₁
            rw [h6] at hDec₁; simp only [Option.bind_some] at hDec₁
            rw [h7] at hDec₁; simp only [Option.bind_some] at hDec₁
            rw [h8] at hDec₁; simp only [Option.bind_some] at hDec₁
            cases h9_1 : decodeSqueezeList modLimbs ofCanonical oneF true slots₁ ans₁ pU0 shape.numRoundsK with
            | none => simp [h9_1] at hDec₁
            | some r9_1 =>
                rcases r9_1 with ⟨u1, us1, p9_1⟩
                simp only [h9_1, Option.bind_some] at hDec₁
                cases h10_1 : decodeSqueeze modLimbs ofCanonical zeroF false slots₁ ans₁ p9_1 with
                | none => simp [h10_1] at hDec₁
                | some r10_1 =>
                    simp only [h10_1, Option.bind_some, Option.some.injEq] at hDec₁
                    rw [← hDec₁]; exact (decodeSqueezeList_len _ _ _ _ _ _ _ _ h9_1).2
          have hLen2 : us2.size = shape.numRoundsK := (decodeSqueezeList_len _ _ _ _ _ _ _ _ h9).2
          obtain ⟨pIdx2, _, hSub2⟩ := decodeSqueezeList_prefix_extract _ _ _ _ _ _ _ _ h9 idx hIdx
          rw [kSub] at hSub2
          injection hSub2 with hPair
          have hExtEq : us2.extract 0 idx = sp₁.us.extract 0 idx := (congrArg (fun t => t.2.1) hPair).symm
          refine ⟨rfl, rfl, rfl, fun i hi => ?_⟩
          have hi1 : i < sp₁.us.size := by omega
          have hi2 : i < us2.size := by omega
          have hiE1 : i < (sp₁.us.extract 0 idx).size := by simp [Array.size_extract]; omega
          have hiE2 : i < (us2.extract 0 idx).size := by simp [Array.size_extract]; omega
          have hElem : us2[i]'hi2 = sp₁.us[i]'hi1 := by
            have := congrArg (fun a : Array F => a[i]?) hExtEq
            simpa [Array.getElem?_eq_getElem hiE1, Array.getElem?_eq_getElem hiE2, Array.getElem_extract] using this
          simp [Array.getD, hi1, hi2, hElem]

lemma decodeSpartanSlots_unpack_stages {F : Type}
    (modLimbs : Limbs4) (ofCanonical : Limbs4 → F) (zeroF oneF : F)
    (shape : R1CSShape F) (slots : List Nat) (ans : List NovaROAns) (pos : Nat)
    {sp : DecodedSpartan F}
    (hDec : decodeSpartanSlots modLimbs ofCanonical zeroF oneF shape slots ans pos = some sp) :
    ∃ pos1 pos2 pos3 pos4 pos5 pos6 pos7 pU0 pC,
      decodeSqueezeArray modLimbs ofCanonical zeroF slots ans pos shape.numRoundsX = some (sp.tauSlot, sp.tau, pos1) ∧
      decodeSqueezeList modLimbs ofCanonical zeroF false slots ans pos1 shape.numRoundsX = some (sp.rXSlots, sp.rX, pos2) ∧
      decodeSqueeze modLimbs ofCanonical zeroF false slots ans pos2 = some (sp.rInSlot, sp.rIn, pos3) ∧
      decodeSqueezeList modLimbs ofCanonical zeroF false slots ans pos3 shape.numRoundsY = some (sp.rYSlots, sp.rY, pos4) ∧
      decodeSqueeze modLimbs ofCanonical zeroF false slots ans pos4 = some (sp.betaSlot, sp.beta, pos5) ∧
      decodeSqueezeList modLimbs ofCanonical zeroF false slots ans pos5 shape.numRoundsK = some (sp.rUSlots, sp.rU, pos6) ∧
      decodeSqueeze modLimbs ofCanonical zeroF false slots ans pos6 = some (sp.alphaSlot, sp.alpha, pos7) ∧
      decodeSqueeze modLimbs ofCanonical oneF true slots ans pos7 = some (sp.wSlot, sp.w, pU0) ∧
      decodeSqueezeList modLimbs ofCanonical oneF true slots ans pU0 shape.numRoundsK = some (sp.uSlots, sp.us, pC) ∧
      slots[pC]? = some sp.cSlot ∧
      (∀ idx < shape.numRoundsK, ∃ pIdx, pU0 ≤ pIdx ∧ pIdx < pC ∧
        slots[pIdx]? = some (sp.uSlots.getD idx 0) ∧
        decodeSqueezeList modLimbs ofCanonical oneF true slots ans pU0 idx =
          some (sp.uSlots.take idx, sp.us.extract 0 idx, pIdx)) := by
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
                  rcases r8 with ⟨wSlot, w, pU0⟩; simp only [h8, Option.bind_some] at hDec
                  cases h9 : decodeSqueezeList modLimbs ofCanonical oneF true slots ans pU0 shape.numRoundsK with
                  | none => simp [h9] at hDec
                  | some r9 =>
                    rcases r9 with ⟨uSlots, us, pC⟩; simp only [h9, Option.bind_some] at hDec
                    cases h10 : decodeSqueeze modLimbs ofCanonical zeroF false slots ans pC with
                    | none => simp [h10] at hDec
                    | some r10 =>
                      rcases r10 with ⟨cSlot, c, pos10⟩
                      simp only [h10, Option.bind_some, Option.some.injEq] at hDec
                      subst hDec
                      have hCAt := decodeSqueeze_slot_at _ _ _ _ _ _ h10
                      have hIdxSub : ∀ (m : Nat) {bs : List Nat} {xs : Array F} {pe : Nat},
                          decodeSqueezeList modLimbs ofCanonical oneF true slots ans pU0 m = some (bs, xs, pe) →
                          ∀ idx < m, ∃ pIdx, pU0 ≤ pIdx ∧ pIdx < pe ∧
                            slots[pIdx]? = some (bs.getD idx 0) ∧
                            decodeSqueezeList modLimbs ofCanonical oneF true slots ans pU0 idx =
                              some (bs.take idx, xs.extract 0 idx, pIdx) := by
                        intro m
                        induction m with
                        | zero => intro _ _ _ _ idx hlt; omega
                        | succ m ih =>
                            intro bs xs pe hm idx hlt
                            simp only [decodeSqueezeList, bind, Option.bind] at hm
                            cases ha : decodeSqueezeList modLimbs ofCanonical oneF true slots ans pU0 m with
                            | none => simp [ha] at hm
                            | some ra =>
                                simp only [ha] at hm
                                cases hb : decodeSqueeze modLimbs ofCanonical oneF true slots ans ra.2.2 with
                                | none => simp [hb] at hm
                                | some rb =>
                                    simp only [hb, Option.some.injEq, Prod.mk.injEq] at hm
                                    rcases hm with ⟨rfl, rfl, rfl⟩
                                    have hLen := decodeSqueezeList_len _ _ _ _ _ _ m pU0 ha
                                    have hPosLt := decodeSqueeze_pos_lt _ _ _ _ _ _ hb
                                    have hPosLe := decodeSqueezeList_pos_le _ _ _ _ _ _ m pU0 ha
                                    rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hlt) with hLtM | rfl
                                    · obtain ⟨pIdx, h1p, h2p, h3p, h4p⟩ := ih ha idx hLtM
                                      refine ⟨pIdx, h1p, lt_trans h2p hPosLt, ?_, ?_⟩
                                      · have hgd : (ra.1 ++ [rb.1]).getD idx 0 = ra.1.getD idx 0 := by
                                          simp [List.getD, List.getElem?_append_left (hLen.1 ▸ hLtM)]
                                        rw [hgd]; exact h3p
                                      · rw [h4p]
                                        refine congrArg some (Prod.ext (List.take_append_of_le_length (by omega)).symm (Prod.ext ?_ rfl))
                                        apply Array.ext
                                        · simp [Array.size_extract]; omega
                                        · intro i hi1 hi2
                                          simp only [Array.getElem_extract, Nat.zero_add]
                                          have hiL : i < ra.2.1.size := by
                                            simp only [Array.size_extract, Nat.sub_zero] at hi1
                                            exact lt_of_lt_of_le hi1 (Nat.min_le_right _ _)
                                          rw [Array.getElem_push_lt hiL]
                                    · refine ⟨ra.2.2, hPosLe, hPosLt, ?_, ?_⟩
                                      · have hgd : (ra.1 ++ [rb.1]).getD idx 0 = rb.1 := by
                                          have hLen1 : ra.1.length = idx := hLen.1
                                          rw [List.getD, List.getElem?_append_right (le_of_eq hLen1), hLen1, Nat.sub_self]
                                          rfl
                                        rw [hgd]; exact decodeSqueeze_slot_at _ _ _ _ _ _ hb
                                      · rw [ha]
                                        refine congrArg some (Prod.ext ?_ (Prod.ext ?_ rfl))
                                        · rw [List.take_append_of_le_length (by omega), List.take_of_length_le (by omega)]
                                        · apply Array.ext
                                          · simp [hLen.2]
                                          · intro i hi1 _
                                            simp only [Array.getElem_extract, Nat.zero_add]
                                            rw [Array.getElem_push_lt hi1]
                      refine ⟨pos1, pos2, pos3, pos4, pos5, pos6, pos7, pU0, pC,
                        rfl, h2, h3, h4, h5, h6, h7, h8, h9, hCAt, hIdxSub _ h9⟩

/-- **Role uniqueness**: on two accepting runs whose tapes agree up to `b`, the Stage-4 challenge
role (`w`, `u i`, or `c`) placed at slot `b` is unique! -/
lemma spartan_role_unique_gen {Affine Jacobian Scalar CK Inst : Type} [PrimeField Scalar]
    {ops : SpartanOps Affine Jacobian Scalar CK Inst} {trOps : ROTranscriptOps Scalar Affine}
    (br : ROTrItemBridge Scalar Affine trOps)
    (hCurve : ∀ p, ops.ipaOps.affineIsOnCurve p = true → br.isOnCurve p = true)
    {arity : Nat} {UserH : Type} {pp : PublicParams arity UserH}
    {detProver : OracleComp NovaROSpec (Nat × Vector VestaFp arity × CompressedSNARK arity)}
    {tape₁ tape₂ : List NovaROAns} {ns₁ ns₂ : Nat} {z0₁ z0₂ : Vector VestaFp arity}
    {p₁ p₂ : CompressedSNARK arity}
    {stP₁ stP₂ stV₁ stV₂ : DetROState NovaROSpec.Domain NovaROAns NovaROSpec}
    {logV₁ logV₂ : Array NovaROSpec.Domain} {d₁ d₂ : DecodedBoundary} {ds₁ ds₂ : DecodedBoundarySamples}
    (htr₁ : PureBoundaryTrace pp detProver tape₁ ns₁ z0₁ p₁ stP₁ stV₁ logV₁ d₁ ds₁)
    (htr₂ : PureBoundaryTrace pp detProver tape₂ ns₂ z0₂ p₂ stP₂ stV₂ logV₂ d₂ ds₂)
    {deriveU? : Option Affine} {ckH : CK → Affine}
    {commitChecked : CK → Array Scalar → Except String Jacobian}
    {shape : R1CSShape Scalar} {ck : CK} {tr₁ tr₂ : ROTranscript} {U₁ U₂ : Inst}
    {proof₁ proof₂ : RelaxedR1CSSNARK Affine Scalar}
    {log₀₁ log₀₂ logEnd₁ logEnd₂ : Array NovaROSpec.Domain}
    {sp₁ sp₂ : DecodedSpartan Scalar}
    (hSp₁ : PureSpartanRunSpec ops trOps deriveU? ckH commitChecked shape ck tr₁ U₁ proof₁ stV₁ logV₁ log₀₁ logEnd₁ sp₁)
    (hSp₂ : PureSpartanRunSpec ops trOps deriveU? ckH commitChecked shape ck tr₂ U₂ proof₂ stV₂ logV₂ log₀₂ logEnd₂ sp₂)
    (hPw₁ : (spartanRatchetChain sp₁).Pairwise (· < ·))
    (hPw₂ : (spartanRatchetChain sp₂).Pairwise (· < ·))
    {b : Nat} (hAgree : ∀ i < b, tape₂[i]?.getD default = tape₁[i]?.getD default)
    {r₁ r₂ : Stage4Idx shape.numRoundsK}
    (h1 : stage4Slot sp₁ r₁ = b) (h2 : stage4Slot sp₂ r₂ = b) :
    r₁ = r₂ := by
  have hPref := pureBoundaryTrace_agree_prefix htr₁ htr₂ b hAgree
  have hc₁ := spartanChain_lt_of_pairwise hPw₁
  have hc₂ := spartanChain_lt_of_pairwise hPw₂
  obtain ⟨uIpa, huIpa⟩ := Option.isSome_iff_exists.mp hSp₁.deriveU_eq
  have hSegOf : ∀ (r : Stage4Idx shape.numRoundsK) (sp : DecodedSpartan Scalar)
      (proof : RelaxedR1CSSNARK Affine Scalar) (U : Inst) (tr : ROTranscript)
      (stV : DetROState NovaROSpec.Domain NovaROAns NovaROSpec) (logV log₀ logEnd : Array NovaROSpec.Domain),
      PureSpartanRunSpec ops trOps deriveU? ckH commitChecked shape ck tr U proof stV logV log₀ logEnd sp →
      ∃ seg : TranscriptSegment, seg.WellFormed ∧
        stV.2.1 (Sum.inl seg.encodeBytes) = some (stage4Slot sp r) ∧
        seg.ratchetLabel = (match r with | .w => "ipa_u_scale" | .u _ => "ipa_round" | .c => "ipa_schnorr") := by
    intro r sp proof U tr stV logV log₀ logEnd hSp
    cases r with
    | w =>
        have hW := spWSeg_wf_and_q br hCurve hSp huIpa
        exact ⟨_, hW.1, hW.2, rfl⟩
    | u i =>
        have hU := spUSeg_wf_and_q br hCurve hSp i.val i.isLt
        have hGd : sp.uSlots.getD i.val 0 = sp.uSlots[i.val]'(by rw [hSp.uSlots_len]; exact i.isLt) := by
          simp [List.getD, hSp.uSlots_len, i.isLt]
        exact ⟨_, hU.1, by rw [stage4Slot, hGd]; exact hU.2, rfl⟩
    | c =>
        have hC := spCSeg_wf_and_q br hCurve hSp
        exact ⟨_, hC.1, hC.2, rfl⟩
  have hKindEq : ∀ {b' : Nat}, b' ≤ b → ∀ (x₁ x₂ : Stage4Idx shape.numRoundsK),
      stage4Slot sp₁ x₁ = b' → stage4Slot sp₂ x₂ = b' →
      (match x₁ with | .w => "ipa_u_scale" | .u _ => "ipa_round" | .c => "ipa_schnorr") =
      (match x₂ with | .w => "ipa_u_scale" | .u _ => "ipa_round" | .c => "ipa_schnorr") := by
    intro b' hb' x₁ x₂ hx₁ hx₂
    obtain ⟨seg₁, hwf₁, hq₁, hl₁⟩ := hSegOf x₁ sp₁ proof₁ U₁ tr₁ stV₁ logV₁ log₀₁ logEnd₁ hSp₁
    obtain ⟨seg₂, hwf₂, hq₂, hl₂⟩ := hSegOf x₂ sp₂ proof₂ U₂ tr₂ stV₂ logV₂ log₀₂ logEnd₂ hSp₂
    rw [hx₁] at hq₁; rw [hx₂] at hq₂
    have hDom := hPref.2.2 _ _ b' hb' hq₁ hq₂
    injection hDom with hBytes
    have hSegEq := encodeBytes_eq_of_wellFormed_segment hwf₁ hwf₂ hBytes
    rw [← hl₁, ← hl₂, hSegEq]
  have hUInj : ∀ (m₁ m₂ : Nat) (hm₁ : m₁ < shape.numRoundsK) (hm₂ : m₂ < shape.numRoundsK)
      (b' : Nat), b' ≤ b →
      sp₁.uSlots[m₁]'(by rw [hSp₁.uSlots_len]; exact hm₁) = b' →
      sp₂.uSlots[m₂]'(by rw [hSp₂.uSlots_len]; exact hm₂) = b' → m₁ = m₂ := by
    intro m₁
    induction m₁ with
    | zero =>
        intro m₂ hm₁ hm₂ b' hb' he1 he2
        have hU1 := spUSeg_wf_and_q br hCurve hSp₁ 0 hm₁
        have hU2 := spUSeg_wf_and_q br hCurve hSp₂ m₂ hm₂
        rw [he1] at hU1; rw [he2] at hU2
        have hDom := hPref.2.2 _ _ b' hb' hU1.2 hU2.2
        injection hDom with hBytes
        have hSegEq := encodeBytes_eq_of_wellFormed_segment hU1.1 hU2.1 hBytes
        have hHdr := congrArg TranscriptSegment.header hSegEq
        dsimp only [spUSeg] at hHdr
        injection hHdr with hSeed
        cases m₂ with
        | zero => rfl
        | succ n₂ =>
            simp only [↓reduceDIte, Nat.add_eq_zero_iff, one_ne_zero, and_false, Nat.add_sub_cancel] at hSeed
            have hwLt : sp₁.wSlot < b' := he1 ▸ (hc₁.2.2.1 0 (by rw [hSp₁.uSlots_len]; exact hm₁)).1
            have huLt : sp₂.uSlots[n₂]'(by rw [hSp₂.uSlots_len]; omega) < b' :=
              he2 ▸ hc₂.2.2.2 n₂ (n₂ + 1) (Nat.lt_succ_self n₂) (by rw [hSp₂.uSlots_len]; exact hm₂)
            have hArrEq : stV₂.2.2[sp₂.uSlots[n₂]'(by rw [hSp₂.uSlots_len]; omega)]? =
                stV₁.2.2[sp₂.uSlots[n₂]'(by rw [hSp₂.uSlots_len]; omega)]? :=
              hPref.2.1 _ (by omega)
            have hListEq : (stV₂.2.2.toList[sp₂.uSlots[n₂]'(by rw [hSp₂.uSlots_len]; omega)]?.getD default).1 =
                (stV₁.2.2.toList[sp₂.uSlots[n₂]'(by rw [hSp₂.uSlots_len]; omega)]?.getD default).1 := by
              simpa [Array.getElem?_toList] using congrArg (fun o => (o.getD default).1) hArrEq
            rw [hListEq] at hSeed
            have hIdxLtV1 : sp₂.uSlots[n₂]'(by rw [hSp₂.uSlots_len]; omega) < stV₁.2.2.size := by
              have hC := hc₁.2.2.1 0 (by rw [hSp₁.uSlots_len]; exact hm₁)
              have := hSp₁.cSlot_lt
              omega
            have hEqSlot := pureBoundary_nodup_digest_eq htr₁.nodup_digests hSp₁.wSlot_lt hIdxLtV1 hSeed
            have hGd : sp₂.uSlots.getD n₂ 0 = sp₂.uSlots[n₂]'(by rw [hSp₂.uSlots_len]; omega) := by
              simp [List.getD, hSp₂.uSlots_len, show n₂ < shape.numRoundsK by omega]
            have hLbl := hKindEq (b' := sp₁.wSlot) (by omega) .w (.u ⟨n₂, by omega⟩) rfl
              (by rw [stage4Slot, hGd, ← hEqSlot])
            simp at hLbl
    | succ n₁ ih =>
        intro m₂ hm₁ hm₂ b' hb' he1 he2
        have hU1 := spUSeg_wf_and_q br hCurve hSp₁ (n₁ + 1) hm₁
        have hU2 := spUSeg_wf_and_q br hCurve hSp₂ m₂ hm₂
        rw [he1] at hU1; rw [he2] at hU2
        have hDom := hPref.2.2 _ _ b' hb' hU1.2 hU2.2
        injection hDom with hBytes
        have hSegEq := encodeBytes_eq_of_wellFormed_segment hU1.1 hU2.1 hBytes
        have hHdr := congrArg TranscriptSegment.header hSegEq
        dsimp only [spUSeg] at hHdr
        injection hHdr with hSeed
        cases m₂ with
        | zero =>
            simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceDIte, Nat.add_sub_cancel] at hSeed
            have huLt : sp₁.uSlots[n₁]'(by rw [hSp₁.uSlots_len]; omega) < b' :=
              he1 ▸ hc₁.2.2.2 n₁ (n₁ + 1) (Nat.lt_succ_self n₁) (by rw [hSp₁.uSlots_len]; exact hm₁)
            have hwLt : sp₂.wSlot < b' := he2 ▸ (hc₂.2.2.1 0 (by rw [hSp₂.uSlots_len]; exact hm₂)).1
            have hArrEq : stV₂.2.2[sp₂.wSlot]? = stV₁.2.2[sp₂.wSlot]? := hPref.2.1 _ (by omega)
            have hListEq : (stV₂.2.2.toList[sp₂.wSlot]?.getD default).1 =
                (stV₁.2.2.toList[sp₂.wSlot]?.getD default).1 := by
              simpa [Array.getElem?_toList] using congrArg (fun o => (o.getD default).1) hArrEq
            rw [hListEq] at hSeed
            have hU1LtV : sp₁.uSlots[n₁]'(by rw [hSp₁.uSlots_len]; omega) < stV₁.2.2.size := by
              have := (hc₁.2.2.1 n₁ (by rw [hSp₁.uSlots_len]; omega)).2
              have := hSp₁.cSlot_lt; omega
            have hW2LtV : sp₂.wSlot < stV₁.2.2.size := by
              have := (hc₁.2.2.1 (n₁ + 1) (by rw [hSp₁.uSlots_len]; exact hm₁)).2
              have := hSp₁.cSlot_lt; omega
            have hEqSlot := pureBoundary_nodup_digest_eq htr₁.nodup_digests hU1LtV hW2LtV hSeed
            have hGd : sp₁.uSlots.getD n₁ 0 = sp₁.uSlots[n₁]'(by rw [hSp₁.uSlots_len]; omega) := by
              simp [List.getD, hSp₁.uSlots_len, show n₁ < shape.numRoundsK by omega]
            have hLbl := hKindEq (b' := sp₂.wSlot) (by omega) (.u ⟨n₁, by omega⟩) .w
              (by rw [stage4Slot, hGd, hEqSlot]) rfl
            simp at hLbl
        | succ n₂ =>
            simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceDIte, Nat.add_sub_cancel] at hSeed
            have hu1Lt : sp₁.uSlots[n₁]'(by rw [hSp₁.uSlots_len]; omega) < b' :=
              he1 ▸ hc₁.2.2.2 n₁ (n₁ + 1) (Nat.lt_succ_self n₁) (by rw [hSp₁.uSlots_len]; exact hm₁)
            have hu2Lt : sp₂.uSlots[n₂]'(by rw [hSp₂.uSlots_len]; omega) < b' :=
              he2 ▸ hc₂.2.2.2 n₂ (n₂ + 1) (Nat.lt_succ_self n₂) (by rw [hSp₂.uSlots_len]; exact hm₂)
            have hArrEq : stV₂.2.2[sp₂.uSlots[n₂]'(by rw [hSp₂.uSlots_len]; omega)]? =
                stV₁.2.2[sp₂.uSlots[n₂]'(by rw [hSp₂.uSlots_len]; omega)]? :=
              hPref.2.1 _ (by omega)
            have hListEq : (stV₂.2.2.toList[sp₂.uSlots[n₂]'(by rw [hSp₂.uSlots_len]; omega)]?.getD default).1 =
                (stV₁.2.2.toList[sp₂.uSlots[n₂]'(by rw [hSp₂.uSlots_len]; omega)]?.getD default).1 := by
              simpa [Array.getElem?_toList] using congrArg (fun o => (o.getD default).1) hArrEq
            rw [hListEq] at hSeed
            have hU1LtV : sp₁.uSlots[n₁]'(by rw [hSp₁.uSlots_len]; omega) < stV₁.2.2.size := by
              have := (hc₁.2.2.1 n₁ (by rw [hSp₁.uSlots_len]; omega)).2
              have := hSp₁.cSlot_lt; omega
            have hU2LtV : sp₂.uSlots[n₂]'(by rw [hSp₂.uSlots_len]; omega) < stV₁.2.2.size := by
              have := (hc₁.2.2.1 (n₁ + 1) (by rw [hSp₁.uSlots_len]; exact hm₁)).2
              have := hSp₁.cSlot_lt; omega
            have hEqSlot := pureBoundary_nodup_digest_eq htr₁.nodup_digests hU1LtV hU2LtV hSeed
            have hIH := ih n₂ (by omega) (by omega) (sp₂.uSlots[n₂]'(by rw [hSp₂.uSlots_len]; omega))
              (by omega) hEqSlot rfl
            omega
  have hL := hKindEq le_rfl r₁ r₂ h1 h2
  cases r₁ with
  | w =>
      cases r₂ with
      | w => rfl
      | u _ => simp at hL
      | c => simp at hL
  | u i₁ =>
      cases r₂ with
      | w => simp at hL
      | u i₂ =>
          have hg1 : sp₁.uSlots[i₁.val]'(by rw [hSp₁.uSlots_len]; exact i₁.isLt) = b := by
            simpa [stage4Slot, List.getD, hSp₁.uSlots_len, i₁.isLt] using h1
          have hg2 : sp₂.uSlots[i₂.val]'(by rw [hSp₂.uSlots_len]; exact i₂.isLt) = b := by
            simpa [stage4Slot, List.getD, hSp₂.uSlots_len, i₂.isLt] using h2
          exact congrArg Stage4Idx.u (Fin.ext (hUInj i₁.val i₂.val i₁.isLt i₂.isLt b le_rfl hg1 hg2))
      | c => simp at hL
  | c =>
      cases r₂ with
      | w => simp at hL
      | u _ => simp at hL
      | c => rfl

/-- Unified branch configuration for Stage-4 failure analysis (Primary / Secondary). -/
structure BranchCfg {arity Q : Nat} {UserH : Type} (F : Type) [FieldModel F]
    (pp : PublicParams arity UserH)
    (detProver : OracleComp NovaROSpec (Nat × Vector VestaFp arity × CompressedSNARK arity))
    (hQ : OracleComp.IsQueryBoundP detProver (fun _ => True) Q) where
  shape : R1CSShape F
  hkPos : 1 ≤ shape.numRoundsK
  hkLe : shape.numRoundsK ≤ 62
  modLimbs : Limbs4
  nMod : Nat
  hMod : modLimbs.toNat = nMod
  hModEq : nMod = FieldModel.modulus F
  hPos : 1 < nMod
  hBound : nMod < 2 ^ 255
  ofCanonical : Limbs4 → F
  hof : ∀ l : Limbs4, l.toNat < nMod → ofCanonical l = (l.toNat : F)
  getSp : DecodedBoundary → DecodedSpartan F
  getZ12 : BoundaryProj arity → F × F
  getWUEU : BoundaryProj arity → F × F
  uniq_alpha : SlotUniqueAfterProver pp detProver (fun v => (getSp v.2.1).alphaSlot)
  uniq_w : SlotUniqueAfterProver pp detProver (fun v => (getSp v.2.1).wSlot)
  uniq_u : ∀ idx < shape.numRoundsK,
    SlotUniqueAfterProver pp detProver (fun v => (getSp v.2.1).uSlots.getD idx 0)
  uniq_c : SlotUniqueAfterProver pp detProver (fun v => (getSp v.2.1).cSlot)
  trace_props : ∀ {tape ns z0 p stP stV logV d ds},
    PureBoundaryTrace pp detProver tape ns z0 p stP stV logV d ds →
    decodeBoundary pp.shapePrimary pp.shapeSecondary
      (logV.toList.filterMap stV.2.1) stV.2.2.toList = some d →
    let sp := getSp d
    sp.uSlots.length = shape.numRoundsK ∧ sp.us.size = shape.numRoundsK ∧ sp.rU.size = shape.numRoundsK ∧
    sp.w ≠ 0 ∧ (∀ i, i < shape.numRoundsK → sp.us.getD i 0 ≠ 0) ∧
    (spartanRatchetChain sp).Pairwise (· < ·) ∧
    sp.alphaSlot + 1 < stV.2.2.size ∧ sp.wSlot + 1 < stV.2.2.size ∧
    (∀ i, i < shape.numRoundsK → sp.uSlots.getD i 0 + 1 < stV.2.2.size) ∧
    sp.cSlot + 1 < stV.2.2.size ∧
    SpartanStage4MatchesTape modLimbs ofCanonical shape stV sp
  role_unique : ∀ {t₁ t₂ : List NovaROAns} {v₁ v₂ : BoundaryRunView arity} {b : Nat}
      {r₁ r₂ : Stage4Idx shape.numRoundsK},
    (∀ i < b, t₂[i]?.getD default = t₁[i]?.getD default) →
    runView pp detProver t₁ = some v₁ →
    runView pp detProver t₂ = some v₂ →
    stage4Slot (getSp v₁.2.1) r₁ = b →
    stage4Slot (getSp v₂.2.1) r₂ = b →
    r₁ = r₂
  chain_agree : ∀ {t₁ t₂ : List NovaROAns} {v₁ v₂ : BoundaryRunView arity} {b : Nat}
      {r : Stage4Idx shape.numRoundsK},
    (∀ i < b + 1, t₂[i]?.getD default = t₁[i]?.getD default) →
    runView pp detProver t₁ = some v₁ →
    runView pp detProver t₂ = some v₂ →
    stage4Slot (getSp v₁.2.1) r = b →
    stage4Slot (getSp v₂.2.1) r = b →
    (∀ r' : Stage4Idx shape.numRoundsK, r'.rank < r.rank →
      stage4Slot (getSp v₁.2.1) r' = stage4Slot (getSp v₂.2.1) r') ∧
    (getSp v₁.2.1).rU = (getSp v₂.2.1).rU ∧
    (getWUEU v₁.1).1 + (getSp v₁.2.1).alpha * (getWUEU v₁.1).2 =
      (getWUEU v₂.1).1 + (getSp v₂.2.1).alpha * (getWUEU v₂.1).2
  ge_qp_earlier_agree : ∀ {t₁ t₂ : List NovaROAns} {v₁ v₂ : BoundaryRunView arity} {b : Nat}
      {r : Stage4Idx shape.numRoundsK},
    t₁.length = Q + boundaryVerQueryBound pp →
    t₂.length = Q + boundaryVerQueryBound pp →
    (∀ i < b + 1, t₂[i]?.getD default = t₁[i]?.getD default) →
    proverFinishedBy detProver (t₁.take (b + 1)) b →
    runView pp detProver t₁ = some v₁ →
    runView pp detProver t₂ = some v₂ →
    r ≠ .w →
    stage4Slot (getSp v₁.2.1) r = b →
    (getSp v₂.2.1).w = (getSp v₁.2.1).w ∧
    (getSp v₂.2.1).rU = (getSp v₁.2.1).rU ∧
    (getSp v₂.2.1).alpha = (getSp v₁.2.1).alpha ∧
    v₂.1 = v₁.1 ∧
    ∀ i : Fin shape.numRoundsK, (Stage4Idx.u i).rank < r.rank →
      (getSp v₂.2.1).us.getD i.val 0 = (getSp v₁.2.1).us.getD i.val 0

lemma stage4Slot_strict_mono {arity Q : Nat} {UserH F : Type} [FieldModel F]
    {pp : PublicParams arity UserH}
    {detProver : OracleComp NovaROSpec (Nat × Vector VestaFp arity × CompressedSNARK arity)}
    {hQ : OracleComp.IsQueryBoundP detProver (fun _ => True) Q}
    (cfg : BranchCfg F pp detProver hQ)
    {t : List NovaROAns} {v : BoundaryRunView arity}
    (hRun : runView pp detProver t = some v)
    {r₁ r₂ : Stage4Idx cfg.shape.numRoundsK} (hLt : r₁.rank < r₂.rank) :
    stage4Slot (cfg.getSp v.2.1) r₁ < stage4Slot (cfg.getSp v.2.1) r₂ := by
  obtain ⟨_, _, _, _, _, _, _, htr, hDec, _, _, _⟩ := runView_decodeBoundary pp detProver hRun
  have hTp := cfg.trace_props htr hDec
  have hULen : (cfg.getSp v.2.1).uSlots.length = cfg.shape.numRoundsK := hTp.1
  have hc := spartanChain_lt_of_pairwise hTp.2.2.2.2.2.1
  cases r₁ with
  | w =>
      cases r₂ with
      | w => simp [Stage4Idx.rank] at hLt
      | u i =>
          have hGd : (cfg.getSp v.2.1).uSlots.getD i.val 0 = (cfg.getSp v.2.1).uSlots[i.val]'(by omega) := by
            simp [List.getD, hULen, i.isLt]
          rw [stage4Slot, stage4Slot, hGd]
          exact (hc.2.2.1 i.val (by omega)).1
      | c => exact hc.2.1
  | u i =>
      cases r₂ with
      | w => simp [Stage4Idx.rank] at hLt
      | u j =>
          have hgi : (cfg.getSp v.2.1).uSlots.getD i.val 0 = (cfg.getSp v.2.1).uSlots[i.val]'(by omega) := by
            simp [List.getD, hULen, i.isLt]
          have hgj : (cfg.getSp v.2.1).uSlots.getD j.val 0 = (cfg.getSp v.2.1).uSlots[j.val]'(by omega) := by
            simp [List.getD, hULen, j.isLt]
          simp only [Stage4Idx.rank] at hLt
          rw [stage4Slot, stage4Slot, hgi, hgj]
          exact hc.2.2.2 i.val j.val (by omega) (by omega)
      | c =>
          have hgi : (cfg.getSp v.2.1).uSlots.getD i.val 0 = (cfg.getSp v.2.1).uSlots[i.val]'(by omega) := by
            simp [List.getD, hULen, i.isLt]
          rw [stage4Slot, stage4Slot, hgi]
          exact (hc.2.2.1 i.val (by omega)).2
  | c =>
      cases r₂ with
      | w => simp [Stage4Idx.rank] at hLt
      | u j => simp [Stage4Idx.rank] at hLt; omega
      | c => simp [Stage4Idx.rank] at hLt

lemma stage4Slot_lt_ans_len {arity Q : Nat} {UserH F : Type} [FieldModel F]
    {pp : PublicParams arity UserH}
    {detProver : OracleComp NovaROSpec (Nat × Vector VestaFp arity × CompressedSNARK arity)}
    {hQ : OracleComp.IsQueryBoundP detProver (fun _ => True) Q}
    (cfg : BranchCfg F pp detProver hQ)
    {t : List NovaROAns} {v : BoundaryRunView arity}
    (hRun : runView pp detProver t = some v)
    (r : Stage4Idx cfg.shape.numRoundsK) :
    stage4Slot (cfg.getSp v.2.1) r + 1 < v.2.2.2.length := by
  obtain ⟨_, _, _, _, stV, _, _, htr, hDec, _, hAns, _⟩ := runView_decodeBoundary pp detProver hRun
  have hTp := cfg.trace_props htr hDec
  rw [hAns, Array.length_toList]
  cases r with
  | w => exact hTp.2.2.2.2.2.2.2.1
  | u i => exact hTp.2.2.2.2.2.2.2.2.1 i.val i.isLt
  | c => exact hTp.2.2.2.2.2.2.2.2.2.1

lemma stage4_view_sizes_nonZero {arity Q : Nat} {UserH F : Type} [FieldModel F]
    {pp : PublicParams arity UserH}
    {detProver : OracleComp NovaROSpec (Nat × Vector VestaFp arity × CompressedSNARK arity)}
    {hQ : OracleComp.IsQueryBoundP detProver (fun _ => True) Q}
    (cfg : BranchCfg F pp detProver hQ)
    {t : List NovaROAns} {v : BoundaryRunView arity}
    (hRun : runView pp detProver t = some v) :
    let sp := cfg.getSp v.2.1
    sp.uSlots.length = cfg.shape.numRoundsK ∧ sp.us.size = cfg.shape.numRoundsK ∧
    sp.rU.size = cfg.shape.numRoundsK ∧ sp.w ≠ 0 ∧
    (∀ i, i < cfg.shape.numRoundsK → sp.us.getD i 0 ≠ 0) ∧
    sp.alphaSlot + 1 < v.2.2.2.length := by
  obtain ⟨_, _, _, _, stV, _, _, htr, hDec, _, hAns, _⟩ := runView_decodeBoundary pp detProver hRun
  have hTp := cfg.trace_props htr hDec
  exact ⟨hTp.1, hTp.2.1, hTp.2.2.1, hTp.2.2.2.1, hTp.2.2.2.2.1,
    by rw [hAns, Array.length_toList]; exact hTp.2.2.2.2.2.2.1⟩

/-- Helper to derive `ge_qp_earlier_agree` cleanly for either primary or secondary branch. -/
lemma ge_qp_agree_bridge {arity Q : Nat} {UserH : Type}
    (pp : PublicParams arity UserH)
    (detProver : OracleComp NovaROSpec (Nat × Vector VestaFp arity × CompressedSNARK arity))
    (hQ : OracleComp.IsQueryBoundP detProver (fun _ => True) Q)
    {t₁ t₂ : List NovaROAns} {v₁ v₂ : BoundaryRunView arity} {b : Nat}
    (hLen₁ : t₁.length = Q + boundaryVerQueryBound pp)
    (hLen₂ : t₂.length = Q + boundaryVerQueryBound pp)
    (hAgree : ∀ i < b + 1, t₂[i]?.getD default = t₁[i]?.getD default)
    (hqp : proverFinishedBy detProver (t₁.take (b + 1)) b)
    (hRun₁ : runView pp detProver t₁ = some v₁)
    (hRun₂ : runView pp detProver t₂ = some v₂)
    (hbLt : b + 1 < v₁.2.2.2.length) :
    v₂.1 = v₁.1 ∧
    ∃ slots₁ slots₂ ans₁ ans₂ pos2_1 pos4_1 pos2_2 pos4_2,
      decodeSqueeze Pasta.qLimbs vestaOfCanonicalLimbs4 VestaFp.one true slots₁ ans₁ 1 = some (v₁.2.1.rn1Slot, v₁.2.1.rho1, pos2_1) ∧
      decodeSpartanSlots Pasta.qLimbs vestaOfCanonicalLimbs4 VestaFp.zero VestaFp.one pp.shapePrimary slots₁ ans₁ pos2_1 = some v₁.2.1.sp1 ∧
      decodeSqueeze Pasta.pLimbs pallasOfCanonicalLimbs4 PallasFp.one true slots₁ ans₁ v₁.2.1.sp1.nextPos = some (v₁.2.1.rn2Slot, v₁.2.1.rho2, pos4_1) ∧
      decodeSpartanSlots Pasta.pLimbs pallasOfCanonicalLimbs4 PallasFp.zero PallasFp.one pp.shapeSecondary slots₁ ans₁ pos4_1 = some v₁.2.1.sp2 ∧
      decodeSqueeze Pasta.qLimbs vestaOfCanonicalLimbs4 VestaFp.one true slots₂ ans₂ 1 = some (v₂.2.1.rn1Slot, v₂.2.1.rho1, pos2_2) ∧
      decodeSpartanSlots Pasta.qLimbs vestaOfCanonicalLimbs4 VestaFp.zero VestaFp.one pp.shapePrimary slots₂ ans₂ pos2_2 = some v₂.2.1.sp1 ∧
      decodeSqueeze Pasta.pLimbs pallasOfCanonicalLimbs4 PallasFp.one true slots₂ ans₂ v₂.2.1.sp1.nextPos = some (v₂.2.1.rn2Slot, v₂.2.1.rho2, pos4_2) ∧
      decodeSpartanSlots Pasta.pLimbs pallasOfCanonicalLimbs4 PallasFp.zero PallasFp.one pp.shapeSecondary slots₂ ans₂ pos4_2 = some v₂.2.1.sp2 ∧
      (∀ (p₀ : Nat), slots₁[p₀]? = some b →
        b ∈ v₁.2.1.rn1Slot :: spartanRatchetChain v₁.2.1.sp1 ++ v₁.2.1.rn2Slot :: spartanRatchetChain v₁.2.1.sp2 →
        (∀ (i : Nat), i ≤ p₀ → slots₂[i]? = slots₁[i]? ∧ ∃ b' ≤ b, slots₁[i]? = some b') ∧
        (∀ (b' : Nat), b' ≤ b → ans₂[b']? = ans₁[b']?)) := by
  have hQG := detCompressedSNARKROMGame_isQueryBoundP pp detProver hQ
  have hTake1 := runView_ans_take_eq pp detProver hQG hLen₁ hRun₁
  have hbLtN : b + 1 < Q + boundaryVerQueryBound pp := lt_of_lt_of_le hbLt hTake1.1
  have hqp1 : proverFinishedBy detProver t₁ b := (proverFinishedBy_take_iff detProver).mp hqp
  have hqp2 : proverFinishedBy detProver t₂ b := (proverFinishedBy_iff_of_agree detProver hAgree).mp hqp1
  have hV1Eq : v₂.1 = v₁.1 := by
    obtain ⟨ns1, z01, p1, stP1, _, _, _, htr1, _, _, _, hv1⟩ := runView_decodeBoundary pp detProver hRun₁
    obtain ⟨ns2, z02, p2, stP2, _, _, _, htr2, _, _, _, hv2⟩ := runView_decodeBoundary pp detProver hRun₂
    have hEq := runDetState_eq_of_agree_on_final projNovaROAns t₁ t₂ (b + 1)
      (fun i hi => (hAgree i hi).symm) detProver (∅, fun _ => none, #[]) (Nat.le_succ_of_le hqp1)
    rw [htr1.prover_run, htr2.prover_run] at hEq
    injection hEq with hTrip _
    injection hTrip with hNs hRest
    injection hRest with hZ0 hP
    rw [hv1, hv2, hNs, hZ0, hP]
  have hTkEq : t₂.take (b + 1) = t₁.take (b + 1) := by
    apply List.ext_getElem
    · rw [List.length_take_of_le (by omega), List.length_take_of_le (by omega)]
    · intro i hi1 hi2
      have hi : i < b + 1 := by rw [List.length_take_of_le (by omega)] at hi1; exact hi1
      have hA := hAgree i hi
      simp only [List.getElem?_eq_getElem (by omega : i < t₂.length),
        List.getElem?_eq_getElem (by omega : i < t₁.length), Option.getD_some] at hA
      simpa [List.getElem_take] using hA
  have hRun1' : runView pp detProver (t₂.take (b + 1) ++ t₁.drop (b + 1)) = some v₁ := by
    rw [hTkEq, List.take_append_drop]; exact hRun₁
  have hRun2' : runView pp detProver (t₂.take ((b + 1) + 1) ++ t₂.drop ((b + 1) + 1)) = some v₂ := by
    rw [List.take_append_drop]; exact hRun₂
  obtain ⟨slots₁, slots₂, ans₁, ans₂, hDec₁, hDec₂, _, hRat⟩ :=
    uniqueAfterProver_prefix_agree hqp2 (Nat.lt_succ_self b) (by omega) hRun1' hRun2'
  obtain ⟨pos2_1, pos4_1, a1, a2, a3, a4⟩ := decodeBoundary_unpack hDec₁
  obtain ⟨pos2_2, pos4_2, b1, b2, b3, b4⟩ := decodeBoundary_unpack hDec₂
  exact ⟨hV1Eq, slots₁, slots₂, ans₁, ans₂, pos2_1, pos4_1, pos2_2, pos4_2,
    a1, a2, a3, a4, b1, b2, b3, b4, hRat⟩

/-- Primary (`VestaFp`, `pp.shapePrimary`, `sp1`) Stage-4 branch configuration. -/
noncomputable def primaryBranchCfg {arity Q : Nat} {UserH : Type}
    (pp : PublicParams arity UserH)
    (detProver : OracleComp NovaROSpec (Nat × Vector VestaFp arity × CompressedSNARK arity))
    (hQ : OracleComp.IsQueryBoundP detProver (fun _ => True) Q)
    (hkPos : 1 ≤ pp.shapePrimary.numRoundsK) (hkLe : pp.shapePrimary.numRoundsK ≤ 62) :
    BranchCfg VestaFp pp detProver hQ where
  shape := pp.shapePrimary
  hkPos := hkPos
  hkLe := hkLe
  modLimbs := Pasta.qLimbs
  nMod := Pasta.q
  hMod := by decide
  hModEq := rfl
  hPos := pasta_q_gt_one
  hBound := by decide
  ofCanonical := vestaOfCanonicalLimbs4
  hof := fun _ hl => vestaOfCanonicalLimbs4_eq hl
  getSp := fun d => d.sp1
  getZ12 := fun p => (p.2.2.snarkPrimary.ipaProof.z1, p.2.2.snarkPrimary.ipaProof.z2)
  getWUEU := fun p => (p.2.2.snarkPrimary.wU, p.2.2.snarkPrimary.eU)
  uniq_alpha := (all_ratchet_slots_uniqueAfterProver pp detProver).2.2.2.1
  uniq_w := (all_ratchet_slots_uniqueAfterProver pp detProver).2.2.2.2.1
  uniq_u := (all_ratchet_slots_uniqueAfterProver pp detProver).2.2.2.2.2.1
  uniq_c := (all_ratchet_slots_uniqueAfterProver pp detProver).2.2.2.2.2.2.1
  trace_props := by
    intro tape ns z0 p stP stV logV d ds htr hDec
    have hSp := htr.sp1_spec
    have hSm := htr.sp1_samples
    have hCl := htr.clean
    simp only [boundaryClean, Bool.and_eq_true] at hCl
    rcases hCl with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h1, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩
    have hPw := (List.pairwise_cons.mp ((listStrictChain_iff_pairwise _).mp h1)).2
    refine ⟨hSp.uSlots_len, hSp.us_sz, hSp.rU_sz, hSp.w_ne, fun i hi => ?_, hPw,
      by rcases hSm.alpha_sample.1 with ⟨hA1, hA2, _⟩; omega,
      by rcases hSm.w_sample.1 with ⟨hW1, hW2, _⟩; omega,
      fun i hi => by
        have hU := (hSm.u_samples i hi).1
        rcases hU with ⟨hU1, hU2, _⟩
        have hGd : d.sp1.uSlots.getD i 0 = d.sp1.uSlots[i]'(by rw [hSp.uSlots_len]; exact hi) := by
          simp [List.getD, hSp.uSlots_len, hi]
        rw [hGd]; omega,
      by rcases hSm.c_sample.1 with ⟨hC1, hC2, _⟩; omega,
      (pureBoundaryTrace_squeezes_matches htr hDec).2.2.1⟩
    have hGd : d.sp1.us.getD i 0 = d.sp1.us[i]'(by rw [hSp.us_sz]; exact hi) := by
      simp [Array.getD, hSp.us_sz, hi]
    rw [hGd]; exact hSp.us_ne i (by rw [hSp.us_sz]; exact hi)
  role_unique := by
    intro t₁ t₂ v₁ v₂ b r₁ r₂ hAgree hRun₁ hRun₂ h1 h2
    obtain ⟨_, _, _, _, _, _, _, htr₁, _, _, _, _⟩ := runView_decodeBoundary pp detProver hRun₁
    obtain ⟨_, _, _, _, _, _, _, htr₂, _, _, _, _⟩ := runView_decodeBoundary pp detProver hRun₂
    have hPwOf : ∀ {t ns z0 p stP stV logV d ds},
        PureBoundaryTrace pp detProver t ns z0 p stP stV logV d ds →
        (spartanRatchetChain d.sp1).Pairwise (· < ·) := by
      intro _ _ _ _ _ _ _ d _ htr
      have hCl := htr.clean; simp only [boundaryClean, Bool.and_eq_true] at hCl
      rcases hCl with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h1, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩
      exact (List.pairwise_cons.mp ((listStrictChain_iff_pairwise _).mp h1)).2
    exact spartan_role_unique_gen vestaROTrBridge (fun _ hp => hp) htr₁ htr₂
      htr₁.sp1_spec htr₂.sp1_spec (hPwOf htr₁) (hPwOf htr₂) hAgree h1 h2
  chain_agree := by
    intro t₁ t₂ v₁ v₂ b r hAgree hRun₁ hRun₂ h1 h2
    obtain ⟨_, _, p₁, _, _, _, _, htr₁, _, _, _, hv1⟩ := runView_decodeBoundary pp detProver hRun₁
    obtain ⟨_, _, p₂, _, _, _, _, htr₂, _, _, _, hv2⟩ := runView_decodeBoundary pp detProver hRun₂
    have hPwOf : ∀ {t ns z0 p stP stV logV d ds},
        PureBoundaryTrace pp detProver t ns z0 p stP stV logV d ds →
        (spartanRatchetChain d.sp1).Pairwise (· < ·) := by
      intro _ _ _ _ _ _ _ d _ htr
      have hCl := htr.clean; simp only [boundaryClean, Bool.and_eq_true] at hCl
      rcases hCl with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h1, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩
      exact (List.pairwise_cons.mp ((listStrictChain_iff_pairwise _).mp h1)).2
    have hPw₁ := hPwOf htr₁; have hPw₂ := hPwOf htr₂
    have hc₁ := spartanChain_lt_of_pairwise hPw₁
    have hCh := pureSpartan_chain_stage4 (br := vestaROTrBridge) (fun _ hp => hp)
      vestaROTrBridge_mkPoint_inj vestaROTrBridge_mkScalarArray_inj vestaROTrBridge_mkScalar_inj
      htr₁ htr₂ htr₁.sp1_spec htr₂.sp1_spec hPw₁ hPw₂ hAgree
    obtain ⟨uIpa, huIpa⟩ := Option.isSome_iff_exists.mp htr₁.sp1_spec.deriveU_eq
    have hWUEU1 : (v₁.1.2.2.snarkPrimary.wU, v₁.1.2.2.snarkPrimary.eU) = (p₁.snarkPrimary.wU, p₁.snarkPrimary.eU) := by
      rw [hv1]; rfl
    have hWUEU2 : (v₂.1.2.2.snarkPrimary.wU, v₂.1.2.2.snarkPrimary.eU) = (p₂.snarkPrimary.wU, p₂.snarkPrimary.eU) := by
      rw [hv2]; rfl
    have hWInfo : v₁.2.1.sp1.wSlot = v₂.2.1.sp1.wSlot → v₂.2.1.sp1.wSlot ≤ b + 1 →
        v₁.2.1.sp1.rU = v₂.2.1.sp1.rU ∧
        v₁.1.2.2.snarkPrimary.wU + v₁.2.1.sp1.alpha * v₁.1.2.2.snarkPrimary.eU =
          v₂.1.2.2.snarkPrimary.wU + v₂.2.1.sp1.alpha * v₂.1.2.2.snarkPrimary.eU := by
      intro hwEq hwLe
      have hw := hCh.2.2.1 hwEq hwLe huIpa
      rw [show v₁.1.2.2.snarkPrimary.wU = p₁.snarkPrimary.wU from congrArg Prod.fst hWUEU1,
        show v₁.1.2.2.snarkPrimary.eU = p₁.snarkPrimary.eU from congrArg Prod.snd hWUEU1,
        show v₂.1.2.2.snarkPrimary.wU = p₂.snarkPrimary.wU from congrArg Prod.fst hWUEU2,
        show v₂.1.2.2.snarkPrimary.eU = p₂.snarkPrimary.eU from congrArg Prod.snd hWUEU2]
      exact ⟨hw.2.1, hw.2.2.1⟩
    cases r with
    | w =>
        have hwEq : v₁.2.1.sp1.wSlot = v₂.2.1.sp1.wSlot := by simpa [stage4Slot] using h1.trans h2.symm
        have hw := hWInfo hwEq (by simpa [stage4Slot] using Nat.le_succ b |> le_trans (le_of_eq h2))
        refine ⟨fun r' hr' => by cases r' <;> simp [Stage4Idx.rank] at hr', hw.1, hw.2⟩
    | u idx =>
        have hg1 : v₁.2.1.sp1.uSlots[idx.val]'(by rw [htr₁.sp1_spec.uSlots_len]; exact idx.isLt) = b := by
          simpa [stage4Slot, List.getD, htr₁.sp1_spec.uSlots_len, idx.isLt] using h1
        have hg2 : v₂.2.1.sp1.uSlots[idx.val]'(by rw [htr₂.sp1_spec.uSlots_len]; exact idx.isLt) = b := by
          simpa [stage4Slot, List.getD, htr₂.sp1_spec.uSlots_len, idx.isLt] using h2
        have hU := hCh.2.1 idx.val idx.isLt (hg1.trans hg2.symm) (by omega)
        have hwLt : v₁.2.1.sp1.wSlot < b := hg1 ▸ (hc₁.2.2.1 idx.val (by rw [htr₁.sp1_spec.uSlots_len]; exact idx.isLt)).1
        have hw := hWInfo hU.2 (by omega)
        refine ⟨fun r' hr' => ?_, hw.1, hw.2⟩
        cases r' with
        | w => exact hU.2
        | u j =>
            simp only [Stage4Idx.rank] at hr'
            have hEqJ := (hU.1 j.val (by omega)).1
            simpa [stage4Slot, List.getD, htr₁.sp1_spec.uSlots_len, htr₂.sp1_spec.uSlots_len, j.isLt] using hEqJ
        | c => simp [Stage4Idx.rank] at hr'; omega
    | c =>
        have hcEq : v₁.2.1.sp1.cSlot = v₂.2.1.sp1.cSlot := by simpa [stage4Slot] using h1.trans h2.symm
        have hC := hCh.1 hcEq (by simpa [stage4Slot] using Nat.le_succ b |> le_trans (le_of_eq h2))
        have hwLt : v₁.2.1.sp1.wSlot < b := (by simpa [stage4Slot] using h1 : v₁.2.1.sp1.cSlot = b) ▸ hc₁.2.1
        have hw := hWInfo hC.2.2.2 (by omega)
        refine ⟨fun r' hr' => ?_, hw.1, hw.2⟩
        cases r' with
        | w => exact hC.2.2.2
        | u j => simp [stage4Slot, hC.2.1]
        | c => simp [Stage4Idx.rank] at hr'
  ge_qp_earlier_agree := by
    intro t₁ t₂ v₁ v₂ b r hLen₁ hLen₂ hAgree hqp hRun₁ hRun₂ hrNeW h1
    obtain ⟨_, _, _, _, stV₁, _, _, htr₁, hDec₁, _, hAns₁, _⟩ := runView_decodeBoundary pp detProver hRun₁
    have hSm := htr₁.sp1_samples
    have hSp₁ := htr₁.sp1_spec
    have hbLt : b + 1 < v₁.2.2.2.length := by
      rw [hAns₁, Array.length_toList]
      cases r with
      | w => exact absurd rfl hrNeW
      | u idx =>
          rcases (hSm.u_samples idx.val idx.isLt).1 with ⟨hU1, hU2, _⟩
          have hGd : v₁.2.1.sp1.uSlots.getD idx.val 0 = v₁.2.1.sp1.uSlots[idx.val]'(by rw [hSp₁.uSlots_len]; exact idx.isLt) := by
            simp [List.getD, hSp₁.uSlots_len, idx.isLt]
          dsimp only [stage4Slot] at h1; rw [hGd] at h1; omega
      | c =>
          rcases hSm.c_sample.1 with ⟨hC1, hC2, _⟩
          dsimp only [stage4Slot] at h1; omega
    obtain ⟨hV1Eq, slots₁, slots₂, ans₁, ans₂, pos2_1, _, pos2_2, _,
      a1, a2, _, _, b1, b2, _, _, hRat⟩ :=
      ge_qp_agree_bridge pp detProver hQ hLen₁ hLen₂ hAgree hqp hRun₁ hRun₂ hbLt
    obtain ⟨pos1, pos2, pos3, pos4, pos5, pos6, pos7, pU0, pC,
      s1, s2, s3, s4, s5, s6, s7, s8, s9, hCAt, hUIdx⟩ :=
      decodeSpartanSlots_unpack_stages _ _ _ _ _ _ _ _ a2
    have hPos2Lt : pos2_1 < pU0 := by
      have h1' : pos2_1 < pos1 := by
        dsimp only [decodeSqueezeArray] at s1
        cases hs0 : slots₁[pos2_1]? with
        | none => simp [hs0] at s1
        | some b0 =>
            simp only [hs0, Option.bind_eq_bind, Option.bind_some] at s1
            cases ha0 : decodeSampleArrayFromBase Pasta.qLimbs vestaOfCanonicalLimbs4 b0 slots₁ ans₁ (pos2_1 + 1) pp.shapePrimary.numRoundsX with
            | none => simp [ha0] at s1
            | some ra0 =>
                simp only [ha0, Option.bind_some, Option.some.injEq, Prod.mk.injEq] at s1
                have := decodeSampleArrayFromBase_pos_le _ _ _ _ _ _ _ ha0
                omega
      have h2' := decodeSqueezeList_pos_le _ _ _ _ _ _ _ _ s2
      have h3' := decodeSqueeze_pos_lt _ _ _ _ _ _ s3
      have h4' := decodeSqueezeList_pos_le _ _ _ _ _ _ _ _ s4
      have h5' := decodeSqueeze_pos_lt _ _ _ _ _ _ s5
      have h6' := decodeSqueezeList_pos_le _ _ _ _ _ _ _ _ s6
      have h7' := decodeSqueeze_pos_lt _ _ _ _ _ _ s7
      have h8' := decodeSqueeze_pos_lt _ _ _ _ _ _ s8
      omega
    have hPos2Eq : ∀ m₀, pos2_1 ≤ m₀ →
        (∀ i ≤ m₀, slots₂[i]? = slots₁[i]? ∧ ∃ b' ≤ b, slots₁[i]? = some b') →
        (∀ b' ≤ b, ans₂[b']? = ans₁[b']?) → pos2_2 = pos2_1 := by
      intro m₀ hm hSl hAns
      have e1 := decodeSqueeze_prefix_eq _ _ _ _ _ _ _ _ m₀ b hSl hAns a1 (by omega)
      rw [e1] at b1; injection b1 with h; exact congrArg (fun x => x.2.2) h.symm
    cases r with
    | w => exact absurd rfl hrNeW
    | u idx =>
        obtain ⟨pIdx, hpU0Le, _, hpAt, hpSub⟩ := hUIdx idx.val idx.isLt
        dsimp only [stage4Slot] at h1; rw [h1] at hpAt
        have hMemU : b ∈ spartanRatchetChain v₁.2.1.sp1 := by
          have hGd : v₁.2.1.sp1.uSlots.getD idx.val 0 =
              v₁.2.1.sp1.uSlots[idx.val]'(by rw [hSp₁.uSlots_len]; exact idx.isLt) := by
            simp [List.getD, hSp₁.uSlots_len, idx.isLt]
          rw [← h1, hGd]; simp [spartanRatchetChain, List.getElem_mem (by rw [hSp₁.uSlots_len]; exact idx.isLt)]
        have ⟨hSl, hAns⟩ := hRat pIdx hpAt (List.mem_cons_of_mem _ (List.mem_append_left _ hMemU))
        have hp2 := hPos2Eq pIdx (by omega) hSl hAns; rw [hp2] at b2
        have hWUs := decodeSpartanSlots_prefix_w_us_eq _ _ _ _ _ _ _ _ _ pIdx b pos2_1 hSl hAns a2 b2
          idx.val (le_of_lt idx.isLt) le_rfl hpSub ⟨pos1, pos2, pos3, pos4, pos5, pos6, pos7, s1, s2, s3, s4, s5, s6, s7, s8⟩
        refine ⟨hWUs.1, hWUs.2.1, hWUs.2.2.1, hV1Eq, fun i hi => ?_⟩
        simp only [Stage4Idx.rank] at hi
        exact hWUs.2.2.2 i.val (by omega)
    | c =>
        dsimp only [stage4Slot] at h1; rw [h1] at hCAt
        have ⟨hSl, hAns⟩ := hRat pC hCAt (by rw [← h1]; simp [spartanRatchetChain])
        have hpU0Le : pU0 ≤ pC := decodeSqueezeList_pos_le _ _ _ _ _ _ _ _ s9
        have hp2 := hPos2Eq pC (by omega) hSl hAns; rw [hp2] at b2
        have hSubAll : decodeSqueezeList Pasta.qLimbs vestaOfCanonicalLimbs4 VestaFp.one true slots₁ ans₁ pU0
            pp.shapePrimary.numRoundsK =
            some (v₁.2.1.sp1.uSlots.take pp.shapePrimary.numRoundsK,
                  v₁.2.1.sp1.us.extract 0 pp.shapePrimary.numRoundsK, pC) := by
          rw [s9]
          refine congrArg some (Prod.ext (List.take_of_length_le (by rw [hSp₁.uSlots_len])).symm (Prod.ext ?_ rfl))
          apply Array.ext
          · simp [hSp₁.us_sz]
          · intro i _ _; simp [Array.getElem_extract]
        have hWUs := decodeSpartanSlots_prefix_w_us_eq _ _ _ _ _ _ _ _ _ pC b pos2_1 hSl hAns a2 b2
          pp.shapePrimary.numRoundsK le_rfl le_rfl hSubAll
          ⟨pos1, pos2, pos3, pos4, pos5, pos6, pos7, s1, s2, s3, s4, s5, s6, s7, s8⟩
        exact ⟨hWUs.1, hWUs.2.1, hWUs.2.2.1, hV1Eq, fun i _ => hWUs.2.2.2 i.val i.isLt⟩

/-- Secondary (`PallasFp`, `pp.shapeSecondary`, `sp2`) Stage-4 branch configuration. -/
noncomputable def secondaryBranchCfg {arity Q : Nat} {UserH : Type}
    (pp : PublicParams arity UserH)
    (detProver : OracleComp NovaROSpec (Nat × Vector VestaFp arity × CompressedSNARK arity))
    (hQ : OracleComp.IsQueryBoundP detProver (fun _ => True) Q)
    (hkPos : 1 ≤ pp.shapeSecondary.numRoundsK) (hkLe : pp.shapeSecondary.numRoundsK ≤ 62) :
    BranchCfg PallasFp pp detProver hQ where
  shape := pp.shapeSecondary
  hkPos := hkPos
  hkLe := hkLe
  modLimbs := Pasta.pLimbs
  nMod := Pasta.p
  hMod := by decide
  hModEq := rfl
  hPos := pasta_p_gt_one
  hBound := by decide
  ofCanonical := pallasOfCanonicalLimbs4
  hof := fun _ hl => pallasOfCanonicalLimbs4_eq hl
  getSp := fun d => d.sp2
  getZ12 := fun p => (p.2.2.snarkSecondary.ipaProof.z1, p.2.2.snarkSecondary.ipaProof.z2)
  getWUEU := fun p => (p.2.2.snarkSecondary.wU, p.2.2.snarkSecondary.eU)
  uniq_alpha := (all_ratchet_slots_uniqueAfterProver pp detProver).2.2.2.2.2.2.2.2.1
  uniq_w := (all_ratchet_slots_uniqueAfterProver pp detProver).2.2.2.2.2.2.2.2.2.1
  uniq_u := (all_ratchet_slots_uniqueAfterProver pp detProver).2.2.2.2.2.2.2.2.2.2.1
  uniq_c := (all_ratchet_slots_uniqueAfterProver pp detProver).2.2.2.2.2.2.2.2.2.2.2
  trace_props := by
    intro tape ns z0 p stP stV logV d ds htr hDec
    have hSp := htr.sp2_spec
    have hSm := htr.sp2_samples
    have hCl := htr.clean
    simp only [boundaryClean, Bool.and_eq_true] at hCl
    rcases hCl with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨_, h2⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩
    have hPw := (List.pairwise_cons.mp ((listStrictChain_iff_pairwise _).mp h2)).2
    refine ⟨hSp.uSlots_len, hSp.us_sz, hSp.rU_sz, hSp.w_ne, fun i hi => ?_, hPw,
      by rcases hSm.alpha_sample.1 with ⟨hA1, hA2, _⟩; omega,
      by rcases hSm.w_sample.1 with ⟨hW1, hW2, _⟩; omega,
      fun i hi => by
        have hU := (hSm.u_samples i hi).1
        rcases hU with ⟨hU1, hU2, _⟩
        have hGd : d.sp2.uSlots.getD i 0 = d.sp2.uSlots[i]'(by rw [hSp.uSlots_len]; exact hi) := by
          simp [List.getD, hSp.uSlots_len, hi]
        rw [hGd]; omega,
      by rcases hSm.c_sample.1 with ⟨hC1, hC2, _⟩; omega,
      (pureBoundaryTrace_squeezes_matches htr hDec).2.2.2⟩
    have hGd : d.sp2.us.getD i 0 = d.sp2.us[i]'(by rw [hSp.us_sz]; exact hi) := by
      simp [Array.getD, hSp.us_sz, hi]
    rw [hGd]; exact hSp.us_ne i (by rw [hSp.us_sz]; exact hi)
  role_unique := by
    intro t₁ t₂ v₁ v₂ b r₁ r₂ hAgree hRun₁ hRun₂ h1 h2
    obtain ⟨_, _, _, _, _, _, _, htr₁, _, _, _, _⟩ := runView_decodeBoundary pp detProver hRun₁
    obtain ⟨_, _, _, _, _, _, _, htr₂, _, _, _, _⟩ := runView_decodeBoundary pp detProver hRun₂
    have hPwOf : ∀ {t ns z0 p stP stV logV d ds},
        PureBoundaryTrace pp detProver t ns z0 p stP stV logV d ds →
        (spartanRatchetChain d.sp2).Pairwise (· < ·) := by
      intro _ _ _ _ _ _ _ d _ htr
      have hCl := htr.clean; simp only [boundaryClean, Bool.and_eq_true] at hCl
      rcases hCl with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨_, h2⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩
      exact (List.pairwise_cons.mp ((listStrictChain_iff_pairwise _).mp h2)).2
    exact spartan_role_unique_gen pallasROTrBridge (fun _ hp => hp) htr₁ htr₂
      htr₁.sp2_spec htr₂.sp2_spec (hPwOf htr₁) (hPwOf htr₂) hAgree h1 h2
  chain_agree := by
    intro t₁ t₂ v₁ v₂ b r hAgree hRun₁ hRun₂ h1 h2
    obtain ⟨_, _, p₁, _, _, _, _, htr₁, _, _, _, hv1⟩ := runView_decodeBoundary pp detProver hRun₁
    obtain ⟨_, _, p₂, _, _, _, _, htr₂, _, _, _, hv2⟩ := runView_decodeBoundary pp detProver hRun₂
    have hPwOf : ∀ {t ns z0 p stP stV logV d ds},
        PureBoundaryTrace pp detProver t ns z0 p stP stV logV d ds →
        (spartanRatchetChain d.sp2).Pairwise (· < ·) := by
      intro _ _ _ _ _ _ _ d _ htr
      have hCl := htr.clean; simp only [boundaryClean, Bool.and_eq_true] at hCl
      rcases hCl with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨_, h2⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩
      exact (List.pairwise_cons.mp ((listStrictChain_iff_pairwise _).mp h2)).2
    have hPw₁ := hPwOf htr₁; have hPw₂ := hPwOf htr₂
    have hc₁ := spartanChain_lt_of_pairwise hPw₁
    have hCh := pureSpartan_chain_stage4 (br := pallasROTrBridge) (fun _ hp => hp)
      pallasROTrBridge_mkPoint_inj pallasROTrBridge_mkScalarArray_inj pallasROTrBridge_mkScalar_inj
      htr₁ htr₂ htr₁.sp2_spec htr₂.sp2_spec hPw₁ hPw₂ hAgree
    obtain ⟨uIpa, huIpa⟩ := Option.isSome_iff_exists.mp htr₁.sp2_spec.deriveU_eq
    have hWUEU1 : (v₁.1.2.2.snarkSecondary.wU, v₁.1.2.2.snarkSecondary.eU) = (p₁.snarkSecondary.wU, p₁.snarkSecondary.eU) := by
      rw [hv1]; rfl
    have hWUEU2 : (v₂.1.2.2.snarkSecondary.wU, v₂.1.2.2.snarkSecondary.eU) = (p₂.snarkSecondary.wU, p₂.snarkSecondary.eU) := by
      rw [hv2]; rfl
    have hWInfo : v₁.2.1.sp2.wSlot = v₂.2.1.sp2.wSlot → v₂.2.1.sp2.wSlot ≤ b + 1 →
        v₁.2.1.sp2.rU = v₂.2.1.sp2.rU ∧
        v₁.1.2.2.snarkSecondary.wU + v₁.2.1.sp2.alpha * v₁.1.2.2.snarkSecondary.eU =
          v₂.1.2.2.snarkSecondary.wU + v₂.2.1.sp2.alpha * v₂.1.2.2.snarkSecondary.eU := by
      intro hwEq hwLe
      have hw := hCh.2.2.1 hwEq hwLe huIpa
      rw [show v₁.1.2.2.snarkSecondary.wU = p₁.snarkSecondary.wU from congrArg Prod.fst hWUEU1,
        show v₁.1.2.2.snarkSecondary.eU = p₁.snarkSecondary.eU from congrArg Prod.snd hWUEU1,
        show v₂.1.2.2.snarkSecondary.wU = p₂.snarkSecondary.wU from congrArg Prod.fst hWUEU2,
        show v₂.1.2.2.snarkSecondary.eU = p₂.snarkSecondary.eU from congrArg Prod.snd hWUEU2]
      exact ⟨hw.2.1, hw.2.2.1⟩
    cases r with
    | w =>
        have hwEq : v₁.2.1.sp2.wSlot = v₂.2.1.sp2.wSlot := by simpa [stage4Slot] using h1.trans h2.symm
        have hw := hWInfo hwEq (by simpa [stage4Slot] using Nat.le_succ b |> le_trans (le_of_eq h2))
        refine ⟨fun r' hr' => by cases r' <;> simp [Stage4Idx.rank] at hr', hw.1, hw.2⟩
    | u idx =>
        have hg1 : v₁.2.1.sp2.uSlots[idx.val]'(by rw [htr₁.sp2_spec.uSlots_len]; exact idx.isLt) = b := by
          simpa [stage4Slot, List.getD, htr₁.sp2_spec.uSlots_len, idx.isLt] using h1
        have hg2 : v₂.2.1.sp2.uSlots[idx.val]'(by rw [htr₂.sp2_spec.uSlots_len]; exact idx.isLt) = b := by
          simpa [stage4Slot, List.getD, htr₂.sp2_spec.uSlots_len, idx.isLt] using h2
        have hU := hCh.2.1 idx.val idx.isLt (hg1.trans hg2.symm) (by omega)
        have hwLt : v₁.2.1.sp2.wSlot < b := hg1 ▸ (hc₁.2.2.1 idx.val (by rw [htr₁.sp2_spec.uSlots_len]; exact idx.isLt)).1
        have hw := hWInfo hU.2 (by omega)
        refine ⟨fun r' hr' => ?_, hw.1, hw.2⟩
        cases r' with
        | w => exact hU.2
        | u j =>
            simp only [Stage4Idx.rank] at hr'
            have hEqJ := (hU.1 j.val (by omega)).1
            simpa [stage4Slot, List.getD, htr₁.sp2_spec.uSlots_len, htr₂.sp2_spec.uSlots_len, j.isLt] using hEqJ
        | c => simp [Stage4Idx.rank] at hr'; omega
    | c =>
        have hcEq : v₁.2.1.sp2.cSlot = v₂.2.1.sp2.cSlot := by simpa [stage4Slot] using h1.trans h2.symm
        have hC := hCh.1 hcEq (by simpa [stage4Slot] using Nat.le_succ b |> le_trans (le_of_eq h2))
        have hwLt : v₁.2.1.sp2.wSlot < b := (by simpa [stage4Slot] using h1 : v₁.2.1.sp2.cSlot = b) ▸ hc₁.2.1
        have hw := hWInfo hC.2.2.2 (by omega)
        refine ⟨fun r' hr' => ?_, hw.1, hw.2⟩
        cases r' with
        | w => exact hC.2.2.2
        | u j => simp [stage4Slot, hC.2.1]
        | c => simp [Stage4Idx.rank] at hr'
  ge_qp_earlier_agree := by
    intro t₁ t₂ v₁ v₂ b r hLen₁ hLen₂ hAgree hqp hRun₁ hRun₂ hrNeW h1
    obtain ⟨_, _, _, _, stV₁, _, _, htr₁, hDec₁, _, hAns₁, _⟩ := runView_decodeBoundary pp detProver hRun₁
    have hSm := htr₁.sp2_samples
    have hSp₂ := htr₁.sp2_spec
    have hbLt : b + 1 < v₁.2.2.2.length := by
      rw [hAns₁, Array.length_toList]
      cases r with
      | w => exact absurd rfl hrNeW
      | u idx =>
          rcases (hSm.u_samples idx.val idx.isLt).1 with ⟨hU1, hU2, _⟩
          have hGd : v₁.2.1.sp2.uSlots.getD idx.val 0 = v₁.2.1.sp2.uSlots[idx.val]'(by rw [hSp₂.uSlots_len]; exact idx.isLt) := by
            simp [List.getD, hSp₂.uSlots_len, idx.isLt]
          dsimp only [stage4Slot] at h1; rw [hGd] at h1; omega
      | c =>
          rcases hSm.c_sample.1 with ⟨hC1, hC2, _⟩
          dsimp only [stage4Slot] at h1; omega
    obtain ⟨hV1Eq, slots₁, slots₂, ans₁, ans₂, pos2_1, pos4_1, pos2_2, pos4_2,
      a1, a2, a3, a4, b1, b2, b3, b4, hRat⟩ :=
      ge_qp_agree_bridge pp detProver hQ hLen₁ hLen₂ hAgree hqp hRun₁ hRun₂ hbLt
    have hPos2Lt1 : pos2_1 < v₁.2.1.sp1.nextPos := (decodeSpartanSlots_pos_bounds _ _ _ _ _ _ _ _ a2).1
    have hSp1Lt4 : v₁.2.1.sp1.nextPos < pos4_1 := decodeSqueeze_pos_lt _ _ _ _ _ _ a3
    obtain ⟨pos1, pos2, pos3, pos4, pos5, pos6, pos7, pU0, pC,
      s1, s2, s3, s4, s5, s6, s7, s8, s9, hCAt, hUIdx⟩ :=
      decodeSpartanSlots_unpack_stages _ _ _ _ _ _ _ _ a4
    have hPos4Lt : pos4_1 < pU0 := by
      have h1' : pos4_1 < pos1 := by
        dsimp only [decodeSqueezeArray] at s1
        cases hs0 : slots₁[pos4_1]? with
        | none => simp [hs0] at s1
        | some b0 =>
            simp only [hs0, Option.bind_eq_bind, Option.bind_some] at s1
            cases ha0 : decodeSampleArrayFromBase Pasta.pLimbs pallasOfCanonicalLimbs4 b0 slots₁ ans₁ (pos4_1 + 1) pp.shapeSecondary.numRoundsX with
            | none => simp [ha0] at s1
            | some ra0 =>
                simp only [ha0, Option.bind_some, Option.some.injEq, Prod.mk.injEq] at s1
                have := decodeSampleArrayFromBase_pos_le _ _ _ _ _ _ _ ha0
                omega
      have h2' := decodeSqueezeList_pos_le _ _ _ _ _ _ _ _ s2
      have h3' := decodeSqueeze_pos_lt _ _ _ _ _ _ s3
      have h4' := decodeSqueezeList_pos_le _ _ _ _ _ _ _ _ s4
      have h5' := decodeSqueeze_pos_lt _ _ _ _ _ _ s5
      have h6' := decodeSqueezeList_pos_le _ _ _ _ _ _ _ _ s6
      have h7' := decodeSqueeze_pos_lt _ _ _ _ _ _ s7
      have h8' := decodeSqueeze_pos_lt _ _ _ _ _ _ s8
      omega
    have hPos4Eq : ∀ m₀, pos4_1 ≤ m₀ →
        (∀ i ≤ m₀, slots₂[i]? = slots₁[i]? ∧ ∃ b' ≤ b, slots₁[i]? = some b') →
        (∀ b' ≤ b, ans₂[b']? = ans₁[b']?) → pos4_2 = pos4_1 := by
      intro m₀ hm hSl hAns
      have e1 := decodeSqueeze_prefix_eq _ _ _ _ _ _ _ _ m₀ b hSl hAns a1 (by omega)
      rw [e1] at b1
      have hp2 : pos2_2 = pos2_1 := by injection b1 with h; exact congrArg (fun x => x.2.2) h.symm
      rw [hp2] at b2
      have e2 := decodeSpartanSlots_prefix_eq _ _ _ _ _ _ _ _ _ m₀ b pos2_1 hSl hAns a2 (by omega)
      rw [e2] at b2
      have hsp1 : v₂.2.1.sp1 = v₁.2.1.sp1 := Option.some.inj b2.symm
      rw [hsp1] at b3
      have e3 := decodeSqueeze_prefix_eq _ _ _ _ _ _ _ _ m₀ b hSl hAns a3 (by omega)
      rw [e3] at b3; injection b3 with h; exact congrArg (fun x => x.2.2) h.symm
    cases r with
    | w => exact absurd rfl hrNeW
    | u idx =>
        obtain ⟨pIdx, hpU0Le, _, hpAt, hpSub⟩ := hUIdx idx.val idx.isLt
        dsimp only [stage4Slot] at h1; rw [h1] at hpAt
        have hMemU : b ∈ spartanRatchetChain v₁.2.1.sp2 := by
          have hGd : v₁.2.1.sp2.uSlots.getD idx.val 0 =
              v₁.2.1.sp2.uSlots[idx.val]'(by rw [hSp₂.uSlots_len]; exact idx.isLt) := by
            simp [List.getD, hSp₂.uSlots_len, idx.isLt]
          rw [← h1, hGd]; simp [spartanRatchetChain, List.getElem_mem (by rw [hSp₂.uSlots_len]; exact idx.isLt)]
        have ⟨hSl, hAns⟩ := hRat pIdx hpAt (List.mem_cons_of_mem _ (List.mem_append_right _ (List.mem_cons_of_mem _ hMemU)))
        have hp4 := hPos4Eq pIdx (by omega) hSl hAns; rw [hp4] at b4
        have hWUs := decodeSpartanSlots_prefix_w_us_eq _ _ _ _ _ _ _ _ _ pIdx b pos4_1 hSl hAns a4 b4
          idx.val (le_of_lt idx.isLt) le_rfl hpSub ⟨pos1, pos2, pos3, pos4, pos5, pos6, pos7, s1, s2, s3, s4, s5, s6, s7, s8⟩
        refine ⟨hWUs.1, hWUs.2.1, hWUs.2.2.1, hV1Eq, fun i hi => ?_⟩
        simp only [Stage4Idx.rank] at hi
        exact hWUs.2.2.2 i.val (by omega)
    | c =>
        dsimp only [stage4Slot] at h1; rw [h1] at hCAt
        have ⟨hSl, hAns⟩ := hRat pC hCAt (by rw [← h1]; simp [spartanRatchetChain])
        have hpU0Le : pU0 ≤ pC := decodeSqueezeList_pos_le _ _ _ _ _ _ _ _ s9
        have hp4 := hPos4Eq pC (by omega) hSl hAns; rw [hp4] at b4
        have hSubAll : decodeSqueezeList Pasta.pLimbs pallasOfCanonicalLimbs4 PallasFp.one true slots₁ ans₁ pU0
            pp.shapeSecondary.numRoundsK =
            some (v₁.2.1.sp2.uSlots.take pp.shapeSecondary.numRoundsK,
                  v₁.2.1.sp2.us.extract 0 pp.shapeSecondary.numRoundsK, pC) := by
          rw [s9]
          refine congrArg some (Prod.ext (List.take_of_length_le (by rw [hSp₂.uSlots_len])).symm (Prod.ext ?_ rfl))
          apply Array.ext
          · simp [hSp₂.us_sz]
          · intro i _ _; simp [Array.getElem_extract]
        have hWUs := decodeSpartanSlots_prefix_w_us_eq _ _ _ _ _ _ _ _ _ pC b pos4_1 hSl hAns a4 b4
          pp.shapeSecondary.numRoundsK le_rfl le_rfl hSubAll
          ⟨pos1, pos2, pos3, pos4, pos5, pos6, pos7, s1, s2, s3, s4, s5, s6, s7, s8⟩
        exact ⟨hWUs.1, hWUs.2.1, hWUs.2.2.1, hV1Eq, fun i _ => hWUs.2.2.2 i.val i.isLt⟩

end Stage4Branch

section Stage4Support

lemma evalDist_singleton_ne_zero_of_mem_support {α : Type} (mx : ProbComp α) (x : α)
    (hx : x ∈ support mx) :
    let : MeasurableSpace α := ⊤
    evalDist mx {x} ≠ 0 := by
  dsimp only
  let : MeasurableSpace α := ⊤
  induction mx using OracleComp.inductionOn with
  | pure y =>
      simp only [support_pure, Set.mem_singleton_iff] at hx
      subst hx
      rw [evalDist_pure, MeasureTheory.Measure.dirac_apply' _ MeasurableSet.of_discrete]
      simp
  | query_bind q k ih =>
      rw [mem_support_bind_iff] at hx
      rcases hx with ⟨u, _, hku⟩
      have hPos : evalDist (k u) {x} ≠ 0 := ih u hku
      have hBind : evalDist (liftM (OracleSpec.query q) >>= k) {x} =
          ∫⁻ v : Fin (q + 1), evalDist (k v) {x} ∂𝒟[$[0..q]] := by
        rw [← prEvent_eq_evalDist_of_discrete, prEvent_bind_eq_lintegral_of_discrete]
        refine MeasureTheory.lintegral_congr_ae (Filter.Eventually.of_forall fun v => ?_)
        dsimp only
        rw [prEvent_eq_evalDist_of_discrete]
      rw [hBind, ProbComp.lintegral_evalDist_uniformFin]
      intro hZero
      have hSumZero : ∑ v : Fin (q + 1), evalDist (k v) {x} = 0 := by
        have hEq := congrArg (· * ((q : ℝ≥0∞) + 1)) hZero
        rw [zero_mul, ENNReal.div_mul_cancel (by positivity) (by finiteness)] at hEq
        exact hEq
      exact hPos ((Finset.sum_eq_zero_iff.mp hSumZero) u (Finset.mem_univ u))

lemma mem_support_of_distEq {α : Type} {mx my : ProbComp α} (h : mx =ᵈ my) {x : α}
    (hx : x ∈ support mx) : x ∈ support my := by
  let : MeasurableSpace α := ⊤
  have hNe : evalDist my {x} ≠ 0 := by
    rw [← h.evalDist_eq]
    exact evalDist_singleton_ne_zero_of_mem_support mx x hx
  by_contra hNot
  have hAe := evalDist.ae_of_forall_mem_support my (fun y => y ∈ support my) MeasurableSet.of_discrete (fun _ hy => hy)
  rw [MeasureTheory.ae_iff] at hAe
  have hSub : ({x} : Set α) ⊆ {y | ¬ y ∈ support my} := Set.singleton_subset_iff.mpr hNot
  exact hNe (MeasureTheory.measure_mono_null hSub hAe)

lemma mem_support_attemptRun_some {α : Type} {T : ProbComp (Option α × Nat)}
    {B : Nat} {x : Option α × Nat} {a : α}
    (hMem : x ∈ support (attemptRun T B)) (hSome : x.1 = some a) :
    ∃ n, (some a, n) ∈ support T := by
  induction B generalizing x with
  | zero =>
      simp only [attemptRun, support_pure, Set.mem_singleton_iff] at hMem
      rw [hMem] at hSome; cases hSome
  | succ B ih =>
      simp only [attemptRun, mem_support_bind_iff] at hMem
      rcases hMem with ⟨⟨r?, c⟩, hT, hRest⟩
      cases r? with
      | some v =>
          simp only [support_pure, Set.mem_singleton_iff] at hRest
          rw [hRest] at hSome; injection hSome with hv; subst hv
          exact ⟨c, hT⟩
      | none =>
          simp only [mem_support_bind_iff] at hRest
          rcases hRest with ⟨⟨r2?, c2⟩, hRec, hP⟩
          simp only [support_pure, Set.mem_singleton_iff] at hP
          rw [hP] at hSome
          exact ih hRec hSome

lemma mem_support_evalPureRew_stage4RerunAt_len {arity N_max : Nat} {UserH α : Type}
    (pp : PublicParams arity UserH)
    (detProver : OracleComp NovaROSpec (Nat × Vector VestaFp arity × CompressedSNARK arity))
    (hQG : OracleComp.IsQueryBoundP (detCompressedSNARKROMGame pp detProver) (fun _ => True) N_max)
    {pref : List NovaROAns} {s : Nat} (hsLen : pref.length = s) (hsLe : s ≤ N_max)
    (ok : BoundaryRunView arity → Bool)
    (cont : BoundaryRunView arity → BoundaryRewindM arity (Option α))
    {x : Option α × Nat} {a : α}
    (hMem : x ∈ support (evalPureRew pp detProver N_max
      (stage4RerunAt pp.shapePrimary pp.shapeSecondary pref ok cont)))
    (hSome : x.1 = some a) :
    ∃ tail v', tail.length = N_max - s ∧
      runView pp detProver (pref ++ tail) = some v' ∧ ok v' = true ∧
      ∃ n, (some a, n) ∈ support (evalPureRew pp detProver N_max (cont v')) := by
  have hEq := evalPureRew_stage4RerunAt pp detProver hQG hsLen hsLe ok cont
  have hM := mem_support_of_distEq hEq hMem
  rw [mem_support_bind_iff] at hM
  rcases hM with ⟨tail, hTail, hRest⟩
  have hTLen : tail.length = N_max - s := sampleTape_length NovaROAns (N_max - s) hTail
  cases hRV : runView pp detProver (pref ++ tail) with
  | none =>
      rw [hRV, support_pure, Set.mem_singleton_iff] at hRest
      rw [hRest] at hSome; cases hSome
  | some v' =>
      rw [hRV] at hRest
      cases hOk : ok v' with
      | false =>
          simp only [hOk, Bool.false_eq_true, ↓reduceIte, support_pure, Set.mem_singleton_iff] at hRest
          rw [hRest] at hSome; cases hSome
      | true =>
          simp only [hOk, ↓reduceIte, support_map, Set.mem_image] at hRest
          rcases hRest with ⟨y, hy, hyEq⟩
          have hy1 : y.1 = some a := by rw [← hyEq] at hSome; exact hSome
          exact ⟨tail, v', hTLen, hRV, hOk, y.2, by rwa [← hy1]⟩

lemma stage4SolveBase_props {arity : Nat} {F : Type} [FieldModel F]
    (k : Nat) (getSp : DecodedBoundary → DecodedSpartan F)
    (getZ12 : BoundaryProj arity → F × F) (getWUEU : BoundaryProj arity → F × F)
    (v : BoundaryRunView arity) {o : Stage4LinOut F (2 ^ k) k}
    (hBase : stage4SolveBase k getSp getZ12 getWUEU v = some o) :
    let sp := getSp v.2.1
    sp.c ≠ 0 ∧ sp.us.size = k ∧ sp.rU.size = k ∧
    o.a.size = 2 ^ k ∧ o.uL.size = k ∧ o.uR.size = k ∧
    o.cInv = sp.c⁻¹ ∧
    (∀ i < k, o.uL.getD i 0 = sp.us.getD i 0 * sp.us.getD i 0 ∧
              o.uR.getD i 0 = (sp.us.getD i 0)⁻¹ * (sp.us.getD i 0)⁻¹) ∧
    o.y = sp.w * sVal sp.rU ((getWUEU v.1).1 + sp.alpha * (getWUEU v.1).2) o := by
  unfold stage4SolveBase at hBase
  dsimp only at hBase ⊢
  split_ifs at hBase with hCond
  injection hBase with ho; subst ho
  simp only [Bool.or_eq_true, beq_iff_eq, bne_iff_ne, not_or, not_not] at hCond
  rcases hCond with ⟨⟨hcNe, husSz⟩, hrUSz⟩
  refine ⟨hcNe, husSz, hrUSz, by simp, by simp, by simp, rfl, fun i hi => ?_, ?_⟩
  · simp [Array.getD, hi]
  · unfold sVal; dsimp only; ring

lemma stage4SolveU_support_sizes {arity N_max : Nat} {UserH F : Type} [FieldModel F]
    (pp : PublicParams arity UserH)
    (detProver : OracleComp NovaROSpec (Nat × Vector VestaFp arity × CompressedSNARK arity))
    (k : Nat) (getSp : DecodedBoundary → DecodedSpartan F)
    (getZ12 : BoundaryProj arity → F × F) (getWUEU : BoundaryProj arity → F × F) (B : Nat) :
    ∀ (rem : Nat) (v0 : BoundaryRunView arity) {x : Option (Stage4LinOut F (2 ^ k) k) × Nat}
      {o : Stage4LinOut F (2 ^ k) k},
      x ∈ support (evalPureRew pp detProver N_max
        (stage4SolveU pp.shapePrimary pp.shapeSecondary k getSp getZ12 getWUEU B rem v0)) →
      x.1 = some o →
      o.a.size = 2 ^ k ∧ o.uL.size = k ∧ o.uR.size = k
  | 0, v0, x, o, hMem, hSome => by
      dsimp only [stage4SolveU, stage4SolveC] at hMem
      split_ifs at hMem
      · simp only [evalPureRew_pure, support_pure, Set.mem_singleton_iff] at hMem
        rw [hMem] at hSome; cases hSome
      · cases hBase : stage4SolveBase k getSp getZ12 getWUEU v0 with
        | none =>
            simp only [hBase, evalPureRew_pure, support_pure, Set.mem_singleton_iff] at hMem
            rw [hMem] at hSome; cases hSome
        | some o0 =>
            simp only [hBase] at hMem
            rw [evalPureRew_bind, mem_support_bind_iff] at hMem
            rcases hMem with ⟨⟨o1?, c1⟩, _, hRest⟩
            rw [support_map, Set.mem_image] at hRest
            rcases hRest with ⟨y, hy, hyEq⟩
            have hy1 : y.1 = some o := by rw [← hyEq] at hSome; exact hSome
            cases o1? with
            | none =>
                simp only [evalPureRew_pure, support_pure, Set.mem_singleton_iff] at hy
                rw [hy] at hy1; cases hy1
            | some o1 =>
                dsimp only at hy
                split_ifs at hy
                · simp only [evalPureRew_pure, support_pure, Set.mem_singleton_iff] at hy
                  rw [hy] at hy1; cases hy1
                · simp only [evalPureRew_pure, support_pure, Set.mem_singleton_iff] at hy
                  rw [hy] at hy1; injection hy1 with ho; subst ho
                  simp [stage4LinComb2Out, stage4LinComb2]
  | rem + 1, v0, x, o, hMem, hSome => by
      dsimp only [stage4SolveU] at hMem
      split_ifs at hMem
      · simp only [evalPureRew_pure, support_pure, Set.mem_singleton_iff] at hMem
        rw [hMem] at hSome; cases hSome
      · rw [evalPureRew_bind, mem_support_bind_iff] at hMem
        rcases hMem with ⟨⟨o0?, _⟩, _, hRest0⟩
        rw [support_map, Set.mem_image] at hRest0
        rcases hRest0 with ⟨y0, hy0, hy0Eq⟩
        have hy01 : y0.1 = some o := by rw [← hy0Eq] at hSome; exact hSome
        cases o0? with
        | none =>
            simp only [evalPureRew_pure, support_pure, Set.mem_singleton_iff] at hy0
            rw [hy0] at hy01; cases hy01
        | some o0 =>
            rw [evalPureRew_bind, mem_support_bind_iff] at hy0
            rcases hy0 with ⟨⟨o1?, _⟩, _, hRest1⟩
            rw [support_map, Set.mem_image] at hRest1
            rcases hRest1 with ⟨y1, hy1, hy1Eq⟩
            have hy11 : y1.1 = some o := by rw [← hy1Eq] at hy01; exact hy01
            cases o1? with
            | none =>
                simp only [evalPureRew_pure, support_pure, Set.mem_singleton_iff] at hy1
                rw [hy1] at hy11; cases hy11
            | some o1 =>
                dsimp only at hy1
                split_ifs at hy1
                · simp only [evalPureRew_pure, support_pure, Set.mem_singleton_iff] at hy1
                  rw [hy1] at hy11; cases hy11
                · rw [evalPureRew_bind, mem_support_bind_iff] at hy1
                  rcases hy1 with ⟨⟨o2?, _⟩, _, hRest2⟩
                  rw [support_map, Set.mem_image] at hRest2
                  rcases hRest2 with ⟨y2, hy2, hy2Eq⟩
                  have hy21 : y2.1 = some o := by rw [← hy2Eq] at hy11; exact hy11
                  cases o2? with
                  | none =>
                      simp only [evalPureRew_pure, support_pure, Set.mem_singleton_iff] at hy2
                      rw [hy2] at hy21; cases hy21
                  | some o2 =>
                      dsimp only at hy2
                      split_ifs at hy2
                      · simp only [evalPureRew_pure, support_pure, Set.mem_singleton_iff] at hy2
                        rw [hy2] at hy21; cases hy21
                      · simp only [evalPureRew_pure, support_pure, Set.mem_singleton_iff] at hy2
                        rw [hy2] at hy21; injection hy21 with ho; subst ho
                        simp [stage4LinComb3Out, stage4LinComb3]

/-- **Support invariant when `qp ≤ b_cut`**: whenever the prover finishes at or before the entry
slot of `stage4SolveU ... rem v0`, every output `o` in its support fixes `o.uL[i] = u_i^2`,
`o.uR[i] = u_i⁻²` for all `i < k - rem`, AND satisfies `o.y = w * sVal rU vComb o`. -/
lemma stage4SolveU_support_ge_qp {arity Q : Nat} {UserH F : Type} [FieldModel F]
    {pp : PublicParams arity UserH}
    {detProver : OracleComp NovaROSpec (Nat × Vector VestaFp arity × CompressedSNARK arity)}
    {hQ : OracleComp.IsQueryBoundP detProver (fun _ => True) Q}
    (cfg : BranchCfg F pp detProver hQ) (B : Nat) :
    ∀ (rem : Nat), rem ≤ cfg.shape.numRoundsK →
    ∀ {t0 : List NovaROAns} {v0 : BoundaryRunView arity} {b_cut : Nat}
      {x : Option (Stage4LinOut F (2 ^ cfg.shape.numRoundsK) cfg.shape.numRoundsK) × Nat}
      {o : Stage4LinOut F (2 ^ cfg.shape.numRoundsK) cfg.shape.numRoundsK},
      t0.length = Q + boundaryVerQueryBound pp →
      runView pp detProver t0 = some v0 →
      proverFinishedBy detProver (t0.take (b_cut + 1)) b_cut →
      b_cut ≤ (if rem = 0 then (cfg.getSp v0.2.1).cSlot
               else (cfg.getSp v0.2.1).uSlots.getD (cfg.shape.numRoundsK - rem) 0) →
      x ∈ support (evalPureRew pp detProver (Q + boundaryVerQueryBound pp)
        (stage4SolveU pp.shapePrimary pp.shapeSecondary cfg.shape.numRoundsK
          cfg.getSp cfg.getZ12 cfg.getWUEU B rem v0)) →
      x.1 = some o →
      let sp0 := cfg.getSp v0.2.1
      (∀ i < cfg.shape.numRoundsK - rem,
        o.uL.getD i 0 = sp0.us.getD i 0 * sp0.us.getD i 0 ∧
        o.uR.getD i 0 = (sp0.us.getD i 0)⁻¹ * (sp0.us.getD i 0)⁻¹) ∧
      o.y = sp0.w * sVal sp0.rU ((cfg.getWUEU v0.1).1 + sp0.alpha * (cfg.getWUEU v0.1).2) o := by
  set k := cfg.shape.numRoundsK
  set N_max := Q + boundaryVerQueryBound pp
  have hQG := detCompressedSNARKROMGame_isQueryBoundP pp detProver hQ
  intro rem
  induction rem with
  | zero =>
      intro _ t0 v0 b_cut x o hLen0 hRun0 hqp0 hCut hMem hSome
      simp only [↓reduceIte] at hCut
      have hSz0 := stage4_view_sizes_nonZero cfg hRun0
      have hTake0 := runView_ans_take_eq pp detProver hQG hLen0 hRun0
      have hCLt := stage4Slot_lt_ans_len cfg hRun0 .c
      dsimp only [stage4Slot] at hCLt
      dsimp only [stage4SolveU, stage4SolveC] at hMem
      split_ifs at hMem with hBad
      · simp only [evalPureRew_pure, support_pure, Set.mem_singleton_iff] at hMem
        rw [hMem] at hSome; cases hSome
      · cases hBase0 : stage4SolveBase k cfg.getSp cfg.getZ12 cfg.getWUEU v0 with
        | none =>
            simp only [hBase0, evalPureRew_pure, support_pure, Set.mem_singleton_iff] at hMem
            rw [hMem] at hSome; cases hSome
        | some o0 =>
            simp only [hBase0] at hMem
            rw [evalPureRew_bind, mem_support_bind_iff] at hMem
            rcases hMem with ⟨⟨o1?, c1⟩, hFS, hRest⟩
            rw [support_map, Set.mem_image] at hRest
            rcases hRest with ⟨y, hy, hyEq⟩
            have hy1 : y.1 = some o := by rw [← hyEq] at hSome; exact hSome
            cases o1? with
            | none =>
                simp only [evalPureRew_pure, support_pure, Set.mem_singleton_iff] at hy
                rw [hy] at hy1; cases hy1
            | some o1 =>
                dsimp only at hy
                split_ifs at hy with hEqC
                · simp only [evalPureRew_pure, support_pure, Set.mem_singleton_iff] at hy
                  rw [hy] at hy1; cases hy1
                · simp only [evalPureRew_pure, support_pure, Set.mem_singleton_iff] at hy
                  rw [hy] at hy1; injection hy1 with ho; subst ho
                  have hNeC : o1.cInv - o0.cInv ≠ 0 := sub_ne_zero.mpr (Ne.symm (by simpa using hEqC))
                  have hSumL : o1.cInv * (o1.cInv - o0.cInv)⁻¹ + -(o0.cInv * (o1.cInv - o0.cInv)⁻¹) = 1 := by
                    calc _ = (o1.cInv - o0.cInv) * (o1.cInv - o0.cInv)⁻¹ := by ring
                      _ = 1 := mul_inv_cancel₀ hNeC
                  have hP0 := stage4SolveBase_props k cfg.getSp cfg.getZ12 cfg.getWUEU v0 hBase0
                  rw [evalPureRew_firstSuccess] at hFS
                  obtain ⟨n1, hT1⟩ := mem_support_attemptRun_some hFS rfl
                  have hPrefEq : v0.2.2.2.take ((cfg.getSp v0.2.1).cSlot + 1) =
                      t0.take ((cfg.getSp v0.2.1).cSlot + 1) :=
                    hTake0.2 ((cfg.getSp v0.2.1).cSlot + 1) (by omega)
                  rw [hPrefEq] at hT1
                  have hPrefLen : (t0.take ((cfg.getSp v0.2.1).cSlot + 1)).length = (cfg.getSp v0.2.1).cSlot + 1 :=
                    List.length_take_of_le (by omega)
                  obtain ⟨tail1, v1, hTLen1, hRun1, hOk1, n1', hCont1⟩ :=
                    mem_support_evalPureRew_stage4RerunAt_len pp detProver hQG hPrefLen (by omega) _ _ hT1 rfl
                  simp only [evalPureRew_pure, support_pure, Set.mem_singleton_iff] at hCont1
                  have hBase1 : stage4SolveBase k cfg.getSp cfg.getZ12 cfg.getWUEU v1 = some o1 := by
                    have := congrArg Prod.fst hCont1; exact this.symm
                  have hP1 := stage4SolveBase_props k cfg.getSp cfg.getZ12 cfg.getWUEU v1 hBase1
                  have hLen1 : (t0.take ((cfg.getSp v0.2.1).cSlot + 1) ++ tail1).length = N_max := by
                    rw [List.length_append, hPrefLen, hTLen1]; omega
                  have hAgr1 : ∀ i < (cfg.getSp v0.2.1).cSlot + 1,
                      (t0.take ((cfg.getSp v0.2.1).cSlot + 1) ++ tail1)[i]?.getD default = t0[i]?.getD default := by
                    intro i hi
                    rw [List.getElem?_append_left (by omega), List.getElem?_take_of_lt hi]
                  have hqpC : proverFinishedBy detProver (t0.take ((cfg.getSp v0.2.1).cSlot + 1)) (cfg.getSp v0.2.1).cSlot := by
                    have h1 := (proverFinishedBy_take_iff detProver).mp hqp0
                    have h2 : proverFinishedBy detProver t0 (cfg.getSp v0.2.1).cSlot := le_trans h1 hCut
                    exact (proverFinishedBy_take_iff detProver).mpr h2
                  have hEqEar := cfg.ge_qp_earlier_agree (r := .c) hLen0 hLen1 hAgr1 hqpC hRun0 hRun1
                    (by intro h; cases h) rfl
                  refine ⟨fun i hi => ?_, ?_⟩
                  · have hiK : i < k := by omega
                    have h0i := hP0.2.2.2.2.2.2.2.1 i hiK
                    have h1i := hP1.2.2.2.2.2.2.2.1 i hiK
                    have huEq : (cfg.getSp v1.2.1).us.getD i 0 = (cfg.getSp v0.2.1).us.getD i 0 :=
                      hEqEar.2.2.2.2 ⟨i, hiK⟩ (by simp [Stage4Idx.rank]; omega)
                    rw [huEq] at h1i
                    constructor
                    · simp only [stage4LinComb2Out, stage4LinComb2]
                      rw [show (Array.ofFn (n := k) fun idx : Fin k =>
                          o1.cInv * (o1.cInv - o0.cInv)⁻¹ * o0.uL.getD idx.val 0 +
                          -(o0.cInv * (o1.cInv - o0.cInv)⁻¹) * o1.uL.getD idx.val 0).getD i 0 =
                          o1.cInv * (o1.cInv - o0.cInv)⁻¹ * o0.uL.getD i 0 +
                          -(o0.cInv * (o1.cInv - o0.cInv)⁻¹) * o1.uL.getD i 0 by simp [Array.getD, hiK]]
                      rw [h0i.1, h1i.1]
                      calc _ = (o1.cInv * (o1.cInv - o0.cInv)⁻¹ + -(o0.cInv * (o1.cInv - o0.cInv)⁻¹)) *
                              ((cfg.getSp v0.2.1).us.getD i 0 * (cfg.getSp v0.2.1).us.getD i 0) := by ring
                        _ = _ := by rw [hSumL, one_mul]
                    · simp only [stage4LinComb2Out, stage4LinComb2]
                      rw [show (Array.ofFn (n := k) fun idx : Fin k =>
                          o1.cInv * (o1.cInv - o0.cInv)⁻¹ * o0.uR.getD idx.val 0 +
                          -(o0.cInv * (o1.cInv - o0.cInv)⁻¹) * o1.uR.getD idx.val 0).getD i 0 =
                          o1.cInv * (o1.cInv - o0.cInv)⁻¹ * o0.uR.getD i 0 +
                          -(o0.cInv * (o1.cInv - o0.cInv)⁻¹) * o1.uR.getD i 0 by simp [Array.getD, hiK]]
                      rw [h0i.2, h1i.2]
                      calc _ = (o1.cInv * (o1.cInv - o0.cInv)⁻¹ + -(o0.cInv * (o1.cInv - o0.cInv)⁻¹)) *
                              (((cfg.getSp v0.2.1).us.getD i 0)⁻¹ * ((cfg.getSp v0.2.1).us.getD i 0)⁻¹) := by ring
                        _ = _ := by rw [hSumL, one_mul]
                  · have hY0 := hP0.2.2.2.2.2.2.2.2
                    have hY1 := hP1.2.2.2.2.2.2.2.2
                    rw [hEqEar.1, hEqEar.2.1, hEqEar.2.2.1, hEqEar.2.2.2.1] at hY1
                    rw [sVal_linComb2 (cfg.getSp v0.2.1).rU hSz0.2.2.1 _ _ _ hSumL o0 o1 hP0.2.2.2.1 hP1.2.2.2.1]
                    simp only [stage4LinComb2Out]
                    rw [hY0, hY1]; ring
  | succ m ih =>
      intro hmLe t0 v0 b_cut x o hLen0 hRun0 hqp0 hCut hMem hSome
      simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte] at hCut
      have hJ : k - (m + 1) = k - 1 - m := by omega
      have hJlt : k - 1 - m < k := by omega
      set j := k - 1 - m
      rw [hJ] at hCut
      have hSz0 := stage4_view_sizes_nonZero cfg hRun0
      have hTake0 := runView_ans_take_eq pp detProver hQG hLen0 hRun0
      have hJLt := stage4Slot_lt_ans_len cfg hRun0 (.u ⟨j, hJlt⟩)
      dsimp only [stage4Slot] at hJLt
      have hNextGt : (cfg.getSp v0.2.1).uSlots.getD j 0 <
          (if m = 0 then (cfg.getSp v0.2.1).cSlot else (cfg.getSp v0.2.1).uSlots.getD (k - m) 0) := by
        cases m with
        | zero =>
            simp only [↓reduceIte]
            exact stage4Slot_strict_mono cfg hRun0 (r₁ := .u ⟨j, hJlt⟩) (r₂ := .c)
              (by simp [Stage4Idx.rank]; omega)
        | succ m' =>
            simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte]
            exact stage4Slot_strict_mono cfg hRun0 (r₁ := .u ⟨j, hJlt⟩) (r₂ := .u ⟨k - (m' + 1), by omega⟩)
              (by simp [Stage4Idx.rank, j]; omega)
      dsimp only [stage4SolveU] at hMem
      split_ifs at hMem with hBad
      · simp only [evalPureRew_pure, support_pure, Set.mem_singleton_iff] at hMem
        rw [hMem] at hSome; cases hSome
      · rw [evalPureRew_bind, mem_support_bind_iff] at hMem
        rcases hMem with ⟨⟨o0?, _⟩, hO0, hRest0⟩
        rw [support_map, Set.mem_image] at hRest0
        rcases hRest0 with ⟨y0, hy0, hy0Eq⟩
        have hy01 : y0.1 = some o := by rw [← hy0Eq] at hSome; exact hSome
        cases o0? with
        | none =>
            simp only [evalPureRew_pure, support_pure, Set.mem_singleton_iff] at hy0
            rw [hy0] at hy01; cases hy01
        | some o0 =>
            rw [evalPureRew_bind, mem_support_bind_iff] at hy0
            rcases hy0 with ⟨⟨o1?, _⟩, hFS1, hRest1⟩
            rw [support_map, Set.mem_image] at hRest1
            rcases hRest1 with ⟨y1, hy1, hy1Eq⟩
            have hy11 : y1.1 = some o := by rw [← hy1Eq] at hy01; exact hy01
            cases o1? with
            | none =>
                simp only [evalPureRew_pure, support_pure, Set.mem_singleton_iff] at hy1
                rw [hy1] at hy11; cases hy11
            | some o1 =>
                dsimp only at hy1
                split_ifs at hy1 with hDet01
                · simp only [evalPureRew_pure, support_pure, Set.mem_singleton_iff] at hy1
                  rw [hy1] at hy11; cases hy11
                · rw [evalPureRew_bind, mem_support_bind_iff] at hy1
                  rcases hy1 with ⟨⟨o2?, _⟩, hFS2, hRest2⟩
                  rw [support_map, Set.mem_image] at hRest2
                  rcases hRest2 with ⟨y2, hy2, hy2Eq⟩
                  have hy21 : y2.1 = some o := by rw [← hy2Eq] at hy11; exact hy11
                  cases o2? with
                  | none =>
                      simp only [evalPureRew_pure, support_pure, Set.mem_singleton_iff] at hy2
                      rw [hy2] at hy21; cases hy21
                  | some o2 =>
                      dsimp only at hy2
                      split_ifs at hy2 with hDet
                      · simp only [evalPureRew_pure, support_pure, Set.mem_singleton_iff] at hy2
                        rw [hy2] at hy21; cases hy21
                      · simp only [evalPureRew_pure, support_pure, Set.mem_singleton_iff] at hy2
                        rw [hy2] at hy21; injection hy21 with ho; subst ho
                        set x0 := o0.uL.getD j 0; set y0f := o0.uR.getD j 0
                        set x1 := o1.uL.getD j 0; set y1f := o1.uR.getD j 0
                        set x2 := o2.uL.getD j 0; set y2f := o2.uR.getD j 0
                        set d01 := x0 * y1f - x1 * y0f
                        set d12 := x1 * y2f - x2 * y1f
                        set d20 := x2 * y0f - x0 * y2f
                        set det := d12 + d20 + d01
                        have hDetNe : det ≠ 0 := by simpa [det, d12, d20, d01, x0, y0f, x1, y1f, x2, y2f] using hDet
                        have hSumM : d12 * det⁻¹ + d20 * det⁻¹ + d01 * det⁻¹ = 1 := by
                          calc _ = det * det⁻¹ := by dsimp only [det]; ring
                            _ = 1 := mul_inv_cancel₀ hDetNe
                        have hP0 := ih (by omega) hLen0 hRun0 hqp0 (le_trans hCut (le_of_lt hNextGt)) hO0 rfl
                        have hS0 := stage4SolveU_support_sizes pp detProver k cfg.getSp cfg.getZ12 cfg.getWUEU B m v0 hO0 rfl
                        have hFromFS : ∀ {o' : Stage4LinOut F (2 ^ k) k} {c' : Nat},
                            (some o', c') ∈ support (evalPureRew pp detProver N_max
                              (VCVio.Algorithms.FirstSuccess.run
                                (stage4RerunAt pp.shapePrimary pp.shapeSecondary
                                  (v0.2.2.2.take ((cfg.getSp v0.2.1).uSlots.getD j 0 + 1))
                                  (fun v' => decide (j < (cfg.getSp v'.2.1).uSlots.length) &&
                                    ((cfg.getSp v'.2.1).uSlots.getD j 0 == (cfg.getSp v0.2.1).uSlots.getD j 0))
                                  (stage4SolveU pp.shapePrimary pp.shapeSecondary k cfg.getSp cfg.getZ12 cfg.getWUEU B m)) B)) →
                            o'.a.size = 2 ^ k ∧
                            (∀ i < j, o'.uL.getD i 0 = (cfg.getSp v0.2.1).us.getD i 0 * (cfg.getSp v0.2.1).us.getD i 0 ∧
                                      o'.uR.getD i 0 = ((cfg.getSp v0.2.1).us.getD i 0)⁻¹ * ((cfg.getSp v0.2.1).us.getD i 0)⁻¹) ∧
                            o'.y = (cfg.getSp v0.2.1).w *
                              sVal (cfg.getSp v0.2.1).rU ((cfg.getWUEU v0.1).1 + (cfg.getSp v0.2.1).alpha * (cfg.getWUEU v0.1).2) o' := by
                          intro o' c' hFS
                          rw [evalPureRew_firstSuccess] at hFS
                          obtain ⟨n', hT'⟩ := mem_support_attemptRun_some hFS rfl
                          have hPrefEq : v0.2.2.2.take ((cfg.getSp v0.2.1).uSlots.getD j 0 + 1) =
                              t0.take ((cfg.getSp v0.2.1).uSlots.getD j 0 + 1) :=
                            hTake0.2 ((cfg.getSp v0.2.1).uSlots.getD j 0 + 1) (by omega)
                          rw [hPrefEq] at hT'
                          have hPrefLen : (t0.take ((cfg.getSp v0.2.1).uSlots.getD j 0 + 1)).length =
                              (cfg.getSp v0.2.1).uSlots.getD j 0 + 1 :=
                            List.length_take_of_le (by omega)
                          obtain ⟨tail', v', hTLen', hRun', hOk', n'', hCont'⟩ :=
                            mem_support_evalPureRew_stage4RerunAt_len pp detProver hQG hPrefLen (by omega) _ _ hT' rfl
                          have hSlotEq : (cfg.getSp v'.2.1).uSlots.getD j 0 = (cfg.getSp v0.2.1).uSlots.getD j 0 :=
                            (by simpa [Bool.and_eq_true] using hOk' : _ ∧ _).2
                          have hLen' : (t0.take ((cfg.getSp v0.2.1).uSlots.getD j 0 + 1) ++ tail').length = N_max := by
                            rw [List.length_append, hPrefLen, hTLen']; omega
                          have hAgr' : ∀ i < (cfg.getSp v0.2.1).uSlots.getD j 0 + 1,
                              (t0.take ((cfg.getSp v0.2.1).uSlots.getD j 0 + 1) ++ tail')[i]?.getD default = t0[i]?.getD default := by
                            intro i hi
                            rw [List.getElem?_append_left (by omega), List.getElem?_take_of_lt hi]
                          have hqpJ : proverFinishedBy detProver (t0.take ((cfg.getSp v0.2.1).uSlots.getD j 0 + 1))
                              ((cfg.getSp v0.2.1).uSlots.getD j 0) := by
                            have h1 := (proverFinishedBy_take_iff detProver).mp hqp0
                            have h2 : proverFinishedBy detProver t0 ((cfg.getSp v0.2.1).uSlots.getD j 0) := le_trans h1 hCut
                            exact (proverFinishedBy_take_iff detProver).mpr h2
                          have hqpJ' : proverFinishedBy detProver
                              ((t0.take ((cfg.getSp v0.2.1).uSlots.getD j 0 + 1) ++ tail').take ((cfg.getSp v0.2.1).uSlots.getD j 0 + 1))
                              ((cfg.getSp v0.2.1).uSlots.getD j 0) := by
                            rwa [List.take_left' hPrefLen]
                          have hNextGt' : (cfg.getSp v'.2.1).uSlots.getD j 0 <
                              (if m = 0 then (cfg.getSp v'.2.1).cSlot else (cfg.getSp v'.2.1).uSlots.getD (k - m) 0) := by
                            cases m with
                            | zero =>
                                simp only [↓reduceIte]
                                exact stage4Slot_strict_mono cfg hRun' (r₁ := .u ⟨j, hJlt⟩) (r₂ := .c)
                                  (by simp [Stage4Idx.rank]; omega)
                            | succ m' =>
                                simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte]
                                exact stage4Slot_strict_mono cfg hRun' (r₁ := .u ⟨j, hJlt⟩) (r₂ := .u ⟨k - (m' + 1), by omega⟩)
                                  (by simp [Stage4Idx.rank, j]; omega)
                          have hP' := ih (by omega) hLen' hRun' hqpJ' (by rw [← hSlotEq]; exact le_of_lt hNextGt') hCont' rfl
                          have hS' := stage4SolveU_support_sizes pp detProver k cfg.getSp cfg.getZ12 cfg.getWUEU B m v' hCont' rfl
                          have hEqEar := cfg.ge_qp_earlier_agree (r := .u ⟨j, hJlt⟩) hLen0 hLen' hAgr' hqpJ hRun0 hRun'
                            (by intro h; cases h) rfl
                          refine ⟨hS'.1, fun i hi => ?_, ?_⟩
                          · have hiM : i < k - m := by omega
                            have h1i := hP'.1 i hiM
                            have huEq : (cfg.getSp v'.2.1).us.getD i 0 = (cfg.getSp v0.2.1).us.getD i 0 :=
                              hEqEar.2.2.2.2 ⟨i, by omega⟩ (by simp [Stage4Idx.rank]; omega)
                            rwa [huEq] at h1i
                          · have hY' := hP'.2
                            rwa [hEqEar.1, hEqEar.2.1, hEqEar.2.2.1, hEqEar.2.2.2.1] at hY'
                        have hP1 := hFromFS hFS1
                        have hP2 := hFromFS hFS2
                        refine ⟨fun i hi => ?_, ?_⟩
                        · have hiJ : i < j := by omega
                          have hiK : i < k := by omega
                          have h0i := hP0.1 i (by omega)
                          have h1i := hP1.2.1 i hiJ
                          have h2i := hP2.2.1 i hiJ
                          have hGet3 : ∀ (a0 a1 a2 : Array F),
                              (stage4LinComb3 k (d12 * det⁻¹) a0 (d20 * det⁻¹) a1 (d01 * det⁻¹) a2).getD i 0 =
                              d12 * det⁻¹ * a0.getD i 0 + d20 * det⁻¹ * a1.getD i 0 + d01 * det⁻¹ * a2.getD i 0 := fun a0 a1 a2 => by
                            simp [stage4LinComb3, Array.getD, hiK]
                          constructor
                          · dsimp only [stage4LinComb3Out]
                            rw [hGet3 o0.uL o1.uL o2.uL, h0i.1, h1i.1, h2i.1]
                            calc _ = (d12 * det⁻¹ + d20 * det⁻¹ + d01 * det⁻¹) *
                                    ((cfg.getSp v0.2.1).us.getD i 0 * (cfg.getSp v0.2.1).us.getD i 0) := by
                                    dsimp only [det, d12, d20, d01, x0, y0f, x1, y1f, x2, y2f]; ring
                              _ = _ := by rw [hSumM, one_mul]
                          · dsimp only [stage4LinComb3Out]
                            rw [hGet3 o0.uR o1.uR o2.uR, h0i.2, h1i.2, h2i.2]
                            calc _ = (d12 * det⁻¹ + d20 * det⁻¹ + d01 * det⁻¹) *
                                    (((cfg.getSp v0.2.1).us.getD i 0)⁻¹ * ((cfg.getSp v0.2.1).us.getD i 0)⁻¹) := by
                                    dsimp only [det, d12, d20, d01, x0, y0f, x1, y1f, x2, y2f]; ring
                              _ = _ := by rw [hSumM, one_mul]
                        · rw [sVal_linComb3 (cfg.getSp v0.2.1).rU hSz0.2.2.1 _ _ _ _ hSumM o0 o1 o2 hS0.1 hP1.1 hP2.1]
                          simp only [stage4LinComb3Out]
                          rw [hP0.2, hP1.2.2, hP2.2.2]
                          dsimp only [det, d12, d20, d01, x0, y0f, x1, y1f, x2, y2f]; ring

lemma evalLinFunc_eq_base_of_ge_qp {arity Q : Nat} {UserH F : Type} [FieldModel F]
    {pp : PublicParams arity UserH}
    {detProver : OracleComp NovaROSpec (Nat × Vector VestaFp arity × CompressedSNARK arity)}
    {hQ : OracleComp.IsQueryBoundP detProver (fun _ => True) Q}
    (cfg : BranchCfg F pp detProver hQ) (B : Nat)
    {rem : Nat} (hRem : rem ≤ cfg.shape.numRoundsK)
    {t0 : List NovaROAns} {v0 : BoundaryRunView arity} {b_cut : Nat}
    {x : Option (Stage4LinOut F (2 ^ cfg.shape.numRoundsK) cfg.shape.numRoundsK) × Nat}
    {o : Stage4LinOut F (2 ^ cfg.shape.numRoundsK) cfg.shape.numRoundsK}
    (hLen0 : t0.length = Q + boundaryVerQueryBound pp)
    (hRun0 : runView pp detProver t0 = some v0)
    (hqp0 : proverFinishedBy detProver (t0.take (b_cut + 1)) b_cut)
    (hCut : b_cut ≤ (if rem = 0 then (cfg.getSp v0.2.1).cSlot
             else (cfg.getSp v0.2.1).uSlots.getD (cfg.shape.numRoundsK - rem) 0))
    (hMem : x ∈ support (evalPureRew pp detProver (Q + boundaryVerQueryBound pp)
      (stage4SolveU pp.shapePrimary pp.shapeSecondary cfg.shape.numRoundsK
        cfg.getSp cfg.getZ12 cfg.getWUEU B rem v0)))
    (hSome : x.1 = some o)
    (L : LinFunc F cfg.shape.numRoundsK)
    (hZeroAbove : ∀ i : Fin cfg.shape.numRoundsK, cfg.shape.numRoundsK - rem ≤ i.val → L.uL i = 0 ∧ L.uR i = 0)
    (hZeroC : L.cInv = 0) :
    evalLinFunc L o = evalLinFuncBase L (cfg.getSp v0.2.1) := by
  have hSup := stage4SolveU_support_ge_qp cfg B rem hRem hLen0 hRun0 hqp0 hCut hMem hSome
  unfold evalLinFunc evalLinFuncBase
  rw [hZeroC, zero_mul, zero_mul]
  congr 1; congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases hi : i.val < cfg.shape.numRoundsK - rem
  · have hEq := hSup.1 i.val hi
    rw [hEq.1, hEq.2]
  · have hZ := hZeroAbove i (Nat.le_of_not_lt hi)
    rw [hZ.1, hZ.2]; ring

lemma evalPair_implies_base_of_ge_qp {arity Q : Nat} {UserH F : Type} [FieldModel F]
    {pp : PublicParams arity UserH}
    {detProver : OracleComp NovaROSpec (Nat × Vector VestaFp arity × CompressedSNARK arity)}
    {hQ : OracleComp.IsQueryBoundP detProver (fun _ => True) Q}
    (cfg : BranchCfg F pp detProver hQ) (B : Nat)
    {rem : Nat} (hRem : rem ≤ cfg.shape.numRoundsK)
    {t0 : List NovaROAns} {v0 : BoundaryRunView arity} {b_cut : Nat}
    {x : Option (Stage4LinOut F (2 ^ cfg.shape.numRoundsK) cfg.shape.numRoundsK) × Nat}
    {o : Stage4LinOut F (2 ^ cfg.shape.numRoundsK) cfg.shape.numRoundsK}
    (hLen0 : t0.length = Q + boundaryVerQueryBound pp)
    (hRun0 : runView pp detProver t0 = some v0)
    (hqp0 : proverFinishedBy detProver (t0.take (b_cut + 1)) b_cut)
    (hCut : b_cut ≤ (if rem = 0 then (cfg.getSp v0.2.1).cSlot
             else (cfg.getSp v0.2.1).uSlots.getD (cfg.shape.numRoundsK - rem) 0))
    (hMem : x ∈ support (evalPureRew pp detProver (Q + boundaryVerQueryBound pp)
      (stage4SolveU pp.shapePrimary pp.shapeSecondary cfg.shape.numRoundsK
        cfg.getSp cfg.getZ12 cfg.getWUEU B rem v0)))
    (hSome : x.1 = some o)
    (Py Ps : LinFunc F cfg.shape.numRoundsK)
    (hZPy : ∀ i : Fin cfg.shape.numRoundsK, cfg.shape.numRoundsK - rem ≤ i.val → Py.uL i = 0 ∧ Py.uR i = 0)
    (hZPyC : Py.cInv = 0)
    (hZPs : ∀ i : Fin cfg.shape.numRoundsK, cfg.shape.numRoundsK - rem ≤ i.val → Ps.uL i = 0 ∧ Ps.uR i = 0)
    (hZPsC : Ps.cInv = 0)
    (hEqY : o.y + evalLinFunc Py o = 0)
    (hEqS : sVal (cfg.getSp v0.2.1).rU ((cfg.getWUEU v0.1).1 + (cfg.getSp v0.2.1).alpha * (cfg.getWUEU v0.1).2) o +
            evalLinFunc Ps o = 0) :
    evalLinFuncBase (Py.subMul (cfg.getSp v0.2.1).w Ps) (cfg.getSp v0.2.1) = 0 := by
  have hSup := stage4SolveU_support_ge_qp cfg B rem hRem hLen0 hRun0 hqp0 hCut hMem hSome
  have hPy := evalLinFunc_eq_base_of_ge_qp cfg B hRem hLen0 hRun0 hqp0 hCut hMem hSome Py hZPy hZPyC
  have hPs := evalLinFunc_eq_base_of_ge_qp cfg B hRem hLen0 hRun0 hqp0 hCut hMem hSome Ps hZPs hZPsC
  have hSub : evalLinFuncBase (Py.subMul (cfg.getSp v0.2.1).w Ps) (cfg.getSp v0.2.1) =
      evalLinFuncBase Py (cfg.getSp v0.2.1) - (cfg.getSp v0.2.1).w * evalLinFuncBase Ps (cfg.getSp v0.2.1) := by
    unfold evalLinFuncBase LinFunc.subMul
    have hSum : (∑ i : Fin cfg.shape.numRoundsK,
        ((Py.uL i - (cfg.getSp v0.2.1).w * Ps.uL i) * ((cfg.getSp v0.2.1).us.getD i.val 0 * (cfg.getSp v0.2.1).us.getD i.val 0) +
         (Py.uR i - (cfg.getSp v0.2.1).w * Ps.uR i) * (((cfg.getSp v0.2.1).us.getD i.val 0)⁻¹ * ((cfg.getSp v0.2.1).us.getD i.val 0)⁻¹))) =
        (∑ i : Fin cfg.shape.numRoundsK,
          (Py.uL i * ((cfg.getSp v0.2.1).us.getD i.val 0 * (cfg.getSp v0.2.1).us.getD i.val 0) +
           Py.uR i * (((cfg.getSp v0.2.1).us.getD i.val 0)⁻¹ * ((cfg.getSp v0.2.1).us.getD i.val 0)⁻¹))) -
        (cfg.getSp v0.2.1).w * (∑ i : Fin cfg.shape.numRoundsK,
          (Ps.uL i * ((cfg.getSp v0.2.1).us.getD i.val 0 * (cfg.getSp v0.2.1).us.getD i.val 0) +
           Ps.uR i * (((cfg.getSp v0.2.1).us.getD i.val 0)⁻¹ * ((cfg.getSp v0.2.1).us.getD i.val 0)⁻¹))) := by
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ => by ring
    rw [hSum]; ring
  rw [hSub, ← hPy, ← hPs]
  have hY := hSup.2
  rw [hY] at hEqY
  calc evalLinFunc Py o - (cfg.getSp v0.2.1).w * evalLinFunc Ps o
      = ((cfg.getSp v0.2.1).w * sVal (cfg.getSp v0.2.1).rU
            ((cfg.getWUEU v0.1).1 + (cfg.getSp v0.2.1).alpha * (cfg.getWUEU v0.1).2) o + evalLinFunc Py o) -
        (cfg.getSp v0.2.1).w * (sVal (cfg.getSp v0.2.1).rU
            ((cfg.getWUEU v0.1).1 + (cfg.getSp v0.2.1).alpha * (cfg.getWUEU v0.1).2) o + evalLinFunc Ps o) := by ring
    _ = 0 - (cfg.getSp v0.2.1).w * 0 := by rw [hEqY, hEqS]
    _ = 0 := by ring

/-- `stage4SolveW` never outputs `.splitWE`. -/
lemma stage4SolveW_support_ne_splitWE {arity N_max : Nat} {UserH F : Type} [FieldModel F]
    (pp : PublicParams arity UserH)
    (detProver : OracleComp NovaROSpec (Nat × Vector VestaFp arity × CompressedSNARK arity))
    (k : Nat) (getSp : DecodedBoundary → DecodedSpartan F)
    (getZ12 : BoundaryProj arity → F × F) (getWUEU : BoundaryProj arity → F × F)
    (B : Nat) (v0 : BoundaryRunView arity)
    {x : Option (Stage4Out F (2 ^ k)) × Nat}
    (hMem : x ∈ support (evalPureRew pp detProver N_max
      (stage4SolveW pp.shapePrimary pp.shapeSecondary k getSp getZ12 getWUEU B v0))) :
    ∀ wV rW eV rE, x.1 ≠ some (.splitWE wV rW eV rE) := by
  intro wV rW eV rE hEq
  dsimp only [stage4SolveW] at hMem
  split_ifs at hMem
  · simp only [evalPureRew_pure, support_pure, Set.mem_singleton_iff] at hMem
    rw [hMem] at hEq; cases hEq
  · rw [evalPureRew_bind, mem_support_bind_iff] at hMem
    rcases hMem with ⟨⟨o0?, _⟩, _, hRest0⟩
    rw [support_map, Set.mem_image] at hRest0
    rcases hRest0 with ⟨y0, hy0, hy0Eq⟩
    have hy01 : y0.1 = some (.splitWE wV rW eV rE) := by rw [← hy0Eq] at hEq; exact hEq
    cases o0? with
    | none =>
        simp only [evalPureRew_pure, support_pure, Set.mem_singleton_iff] at hy0
        rw [hy0] at hy01; cases hy01
    | some o0 =>
        dsimp only at hy0
        split_ifs at hy0
        · simp only [evalPureRew_pure, support_pure, Set.mem_singleton_iff] at hy0
          rw [hy0] at hy01; cases hy01
        · rw [evalPureRew_bind, mem_support_bind_iff] at hy0
          rcases hy0 with ⟨⟨o1?, _⟩, _, hRest1⟩
          rw [support_map, Set.mem_image] at hRest1
          rcases hRest1 with ⟨y1, hy1, hy1Eq⟩
          have hy11 : y1.1 = some (.splitWE wV rW eV rE) := by rw [← hy1Eq] at hy01; exact hy01
          cases o1? with
          | none =>
              simp only [evalPureRew_pure, support_pure, Set.mem_singleton_iff] at hy1
              rw [hy1] at hy11; cases hy11
          | some o1 =>
              dsimp only at hy1
              split_ifs at hy1 <;>
              · simp only [evalPureRew_pure, support_pure, Set.mem_singleton_iff] at hy1
                rw [hy1] at hy11; cases hy11

end Stage4Support

section Stage4MultiPrefill

/-- Smallest expand counter `< transcriptSqueezeMaxAttempts` for `seed` whose query is already
cached in `stP` at birth `≤ a`, or `transcriptSqueezeMaxAttempts` if none. -/
def freeExpandCountAt (stP : DetROState NovaROSpec.Domain NovaROAns NovaROSpec)
    (a : Nat) (seed : Digest32) : Nat :=
  if h : ∃ i < transcriptSqueezeMaxAttempts,
      let q : NovaROSpec.Domain := Sum.inl (encodeExpandQueryBytes transcriptExpandDomainTag seed (UInt64.ofNat i))
      (stP.1 q).isSome = true ∧ (match stP.2.1 q with | some s => decide (s ≤ a) | none => false) = true
  then Nat.find h else transcriptSqueezeMaxAttempts

lemma freeExpandCountAt_spec (stP : DetROState NovaROSpec.Domain NovaROAns NovaROSpec)
    (a : Nat) (seed : Digest32) :
    freeExpandCountAt stP a seed ≤ transcriptSqueezeMaxAttempts ∧
    (freeExpandCountAt stP a seed < transcriptSqueezeMaxAttempts →
      let q : NovaROSpec.Domain :=
        Sum.inl (encodeExpandQueryBytes transcriptExpandDomainTag seed (UInt64.ofNat (freeExpandCountAt stP a seed)))
      stP.1 q ≠ none ∧ ∃ s ≤ a, stP.2.1 q = some s) := by
  unfold freeExpandCountAt
  split_ifs with h
  · have hSpec := Nat.find_spec h
    refine ⟨le_of_lt hSpec.1, fun _ => ?_⟩
    dsimp only at hSpec ⊢
    refine ⟨Option.isSome_iff_ne_none.mp hSpec.2.1, ?_⟩
    cases hB : stP.2.1 (Sum.inl (encodeExpandQueryBytes transcriptExpandDomainTag seed (UInt64.ofNat (Nat.find h)))) with
    | none => simp [hB] at hSpec
    | some s =>
        simp only [hB, decide_eq_true_eq] at hSpec
        exact ⟨s, hSpec.2.2, rfl⟩
  · exact ⟨le_rfl, fun hLt => absurd hLt (Nat.lt_irrefl _)⟩

/-- Birth preservation through `lazyPrefillROImpl`: any query cached in `st.1` with birth `s` keeps
birth `s` throughout every execution in the support. -/
lemma lazyPrefill_birth_preserved {γ : Type}
    (p : NovaROSpec.Domain → Option NovaROAns) (ob : OracleComp NovaROSpec γ)
    {st : DetROState NovaROSpec.Domain NovaROAns NovaROSpec}
    {r : γ × DetROState NovaROSpec.Domain NovaROAns NovaROSpec}
    (hr : r ∈ support ((simulateQ (lazyPrefillROImpl p) ob).run st))
    {q : NovaROSpec.Domain} {s : Nat} (hs : st.2.1 q = some s) (hne : st.1 q ≠ none) :
    r.2.2.1 q = some s := by
  induction ob using OracleComp.inductionOn generalizing st with
  | pure x =>
      simp only [simulateQ_pure, StateT.run_pure, support_pure, Set.mem_singleton_iff] at hr
      subst hr; exact hs
  | query_bind q' k ih =>
      simp only [simulateQ_query_bind_apply, StateT.run_bind, mem_support_bind_iff] at hr
      rcases hr with ⟨⟨v, st1⟩, hStep, hRest⟩
      dsimp only at hRest
      cases hC : st.1 q' with
      | some v0 =>
          have hS : (lazyPrefillROImpl p q').run st = pure (v0, st) := by simp [lazyPrefillROImpl, hC]
          rw [hS, support_pure, Set.mem_singleton_iff] at hStep
          injection hStep with hv hst; rw [hv, hst] at hRest
          exact ih v0 hRest hs hne
      | none =>
          have hNe : q ≠ q' := fun h => by subst h; exact hne hC
          have hUp : ∀ a0 : NovaROAns,
              st1 = (st.1.cacheQuery q' (projNovaROAns q' a0),
                Function.update st.2.1 q' (some st.2.2.size), st.2.2.push a0) →
              r.2.2.1 q = some s := by
            intro a0 hst1; subst hst1
            refine ih v hRest ?_ ?_
            · simp [Function.update_of_ne hNe, hs]
            · simp [OracleSpec.QueryCache.cacheQuery, Function.update_of_ne hNe, hne]
          cases hP : p q' with
          | some a0 =>
              have hS : (lazyPrefillROImpl p q').run st = pure (projNovaROAns q' a0,
                  (st.1.cacheQuery q' (projNovaROAns q' a0),
                    Function.update st.2.1 q' (some st.2.2.size), st.2.2.push a0)) := by
                simp [lazyPrefillROImpl, hC, hP]
              rw [hS, support_pure, Set.mem_singleton_iff] at hStep
              injection hStep with _ hst1
              exact hUp a0 hst1
          | none =>
              have hS : (lazyPrefillROImpl p q').run st =
                  (do
                    let a0 ← ($ᵗ NovaROAns : ProbComp NovaROAns)
                    pure (projNovaROAns q' a0, (st.1.cacheQuery q' (projNovaROAns q' a0),
                      Function.update st.2.1 q' (some st.2.2.size), st.2.2.push a0))) := by
                simp [lazyPrefillROImpl, hC, hP]
              rw [hS, mem_support_bind_iff] at hStep
              rcases hStep with ⟨a0, _, hEq⟩
              rw [support_pure, Set.mem_singleton_iff] at hEq
              injection hEq with _ hst1
              exact hUp a0 hst1

/-- **Master Multi-Variable Stage-4 Prefill Hit Bound** (completely unconditional, zero
`badPreimage` / `badDigestCollision` guards): for fixed `(j, pref)` and role `r_star`, if `getS`
depends only on the earlier challenges `(w, us[< r_star])` and always has cardinality `≤ d`, then
the probability over `tail` of hitting `r_star` at slot `j` with `stage4Chal ∈ getS` is at most
`d / (if r_star = .c then nMod else nMod - 1)`. -/
lemma prefill_stage4_slot_hit_le {arity Q : Nat} {UserH F : Type} [FieldModel F]
    {pp : PublicParams arity UserH}
    {detProver : OracleComp NovaROSpec (Nat × Vector VestaFp arity × CompressedSNARK arity)}
    {hQ : OracleComp.IsQueryBoundP detProver (fun _ => True) Q}
    (cfg : BranchCfg F pp detProver hQ)
    (j : Fin (Q + boundaryVerQueryBound pp)) (pref : List NovaROAns) (hPrefLen : pref.length = j.val + 1)
    (r_star : Stage4Idx cfg.shape.numRoundsK) (d : Nat)
    (getS : F → (Fin cfg.shape.numRoundsK → F) → Finset F)
    (hCard : ∀ w us, (getS w us).card ≤ d)
    (hIndep : ∀ w₁ w₂ us₁ us₂,
      (r_star ≠ .w → w₁ = w₂) →
      (∀ i : Fin cfg.shape.numRoundsK, (Stage4Idx.u i).rank < r_star.rank → us₁ i = us₂ i) →
      getS w₁ us₁ = getS w₂ us₂) :
    let N_max := Q + boundaryVerQueryBound pp
    Pr{let tail ← sampleTape NovaROAns (N_max - (j.val + 1))}[
      match runView pp detProver (pref ++ tail) with
      | none => False
      | some v' =>
          let sp' := cfg.getSp v'.2.1
          stage4Slot sp' r_star = j.val ∧
          stage4Chal sp' r_star ∈ getS sp'.w (fun i => sp'.us.getD i.val 0)] ≤
      (d : ℝ≥0∞) / ((if r_star = .c then cfg.nMod else cfg.nMod - 1 : Nat) : ℝ≥0∞) := by
  dsimp only
  let N_max := Q + boundaryVerQueryBound pp
  let k := cfg.shape.numRoundsK
  set oa := detCompressedSNARKROMGame pp detProver
  have hQG := detCompressedSNARKROMGame_isQueryBoundP pp detProver hQ
  by_cases hWit : ∃ tail_w v_w, runView pp detProver (pref ++ tail_w) = some v_w ∧
      stage4Slot (cfg.getSp v_w.2.1) r_star = j.val
  · rcases hWit with ⟨tail_w, v_w, hRV_w, hSlot_w⟩
    obtain ⟨_, _, _, _, stV_w, _, _, htr_w, hDec_w, _, hAns_w, _⟩ := runView_decodeBoundary pp detProver hRV_w
    have hTp_w := cfg.trace_props htr_w hDec_w
    have hSlotLt_w : j.val + 1 < stV_w.2.2.size := by
      have hL := stage4Slot_lt_ans_len cfg hRV_w r_star
      rw [hSlot_w, hAns_w, Array.length_toList] at hL; exact hL
    have hNoColl : ∀ a < j.val, (pref[a]?.getD default).1 ≠ (pref[j.val]?.getD default).1 := by
      intro a ha hEq
      have hStA : (stV_w.2.2.toList[a]?.getD default).1 = (pref[a]?.getD default).1 := by
        have h1 := htr_w.tapeInvV.2.2.1 a (by omega)
        have h2 : (pref ++ tail_w)[a]?.getD default = pref[a]?.getD default := by
          rw [List.getElem?_append_left (by omega)]
        rw [← h2]; simpa [Array.getElem?_toList] using congrArg (fun o => (o.getD default).1) h1
      have hStJ : (stV_w.2.2.toList[j.val]?.getD default).1 = (pref[j.val]?.getD default).1 := by
        have h1 := htr_w.tapeInvV.2.2.1 j.val (by omega)
        have h2 : (pref ++ tail_w)[j.val]?.getD default = pref[j.val]?.getD default := by
          rw [List.getElem?_append_left (by omega)]
        rw [← h2]; simpa [Array.getElem?_toList] using congrArg (fun o => (o.getD default).1) h1
      have hEq' : (stV_w.2.2.toList[a]?.getD default).1 = (stV_w.2.2.toList[j.val]?.getD default).1 := by
        rw [hStA, hStJ, hEq]
      have hAJ := pureBoundary_nodup_digest_eq htr_w.nodup_digests (by omega) (by omega) hEq'
      omega
    cases hPR : detPrefixRun pref oa (∅, fun _ => none, #[]) with
    | inl pF =>
        rcases pF with ⟨outF, stF⟩
        have hSzLe : stF.2.2.size ≤ j.val + 1 := by
          have h := detPrefixRun_realized_eq pref oa (∅, fun _ => none, #[]) (by simp) (by simp)
          rw [hPR] at h; omega
        have hFull := detPrefixRun_eq_detStepROTape pref tail_w oa (∅, fun _ => none, #[]) (by simp)
        rw [hPR] at hFull
        have hStV : stV_w = stF := by
          have h1 := pureBoundaryTrace_runDetState htr_w
          have h2 : (runDetState projNovaROAns (pref ++ tail_w) oa (∅, fun _ => none, #[])).2 = stV_w := h1
          have h3 : (runDetState projNovaROAns (pref ++ tail_w) oa (∅, fun _ => none, #[])).2 = stF := by
            change ((simulateQ (detStepROTape projNovaROAns (pref ++ tail_w)) oa).run
              (∅, fun _ => none, #[])).run.2 = stF
            rw [hFull]
          exact h2.symm.trans h3
        rw [hStV] at hSlotLt_w; omega
    | inr pR =>
        rcases pR with ⟨rem, stP⟩
        set seedB := (pref[j.val]?.getD default).1
        obtain ⟨M, hMLe, hMFree, hMStop⟩ : ∃ M, M ≤ transcriptSqueezeMaxAttempts ∧
            (∀ i < M, stP.1 (Sum.inl (encodeExpandQueryBytes transcriptExpandDomainTag seedB (UInt64.ofNat i))) = none) ∧
            (M < transcriptSqueezeMaxAttempts →
              stP.1 (Sum.inl (encodeExpandQueryBytes transcriptExpandDomainTag seedB (UInt64.ofNat M))) ≠ none) :=
          ⟨freeExpandCount stP seedB, freeExpandCount_spec stP seedB⟩
        set A_keys := ancestorExpandKeys pref j.val transcriptSqueezeMaxAttempts stP
        set B_keys := expandKeys seedB M
        have hMLtU64 : M ≤ UInt64.size := le_trans hMLe (by norm_num [transcriptSqueezeMaxAttempts, UInt64.size])
        have hCB : ∀ q ∈ B_keys, stP.1 q = none := by
          intro q hq; rw [mem_expandKeys_iff] at hq; rcases hq with ⟨i, hi, rfl⟩; exact hMFree i hi
        have hDisj : ∀ q ∈ B_keys, q ∉ A_keys :=
          expandKeys_disjoint_ancestorExpandKeys pref j.val transcriptSqueezeMaxAttempts M stP hNoColl
        set sp_w := cfg.getSp v_w.2.1
        set slotW := sp_w.wSlot
        set slotU : Fin k → Nat := fun i => sp_w.uSlots.getD i.val 0
        have hSlotWLt : r_star ≠ .w → slotW < j.val := by
          intro hNe
          have hRank : (Stage4Idx.w : Stage4Idx k).rank < r_star.rank := by
            cases r_star with
            | w => exact absurd rfl hNe
            | u i => simp [Stage4Idx.rank]
            | c => simp [Stage4Idx.rank]
          have hSt := stage4Slot_strict_mono cfg hRV_w hRank
          rw [hSlot_w] at hSt; exact hSt
        have hSlotULt : ∀ i : Fin k, (Stage4Idx.u i).rank < r_star.rank → slotU i < j.val := by
          intro i hi
          have hSt := stage4Slot_strict_mono cfg hRV_w hi
          rw [hSlot_w] at hSt; exact hSt
        let extractAnc : (NovaROSpec.Domain → Option NovaROAns) → Nat → F := fun pA a =>
          let seedA := (pref[a]?.getD default).1
          let Ma := freeExpandCountAt stP a seedA
          ((firstAcceptedFromTape cfg.modLimbs cfg.ofCanonical true Ma
            (effectiveExpandTape stP pA seedA Ma)).map Prod.fst).getD 0
        let E : (Option ((Nat × Vector VestaFp arity × CompressedSNARK arity) ×
            BoundaryProj arity × List NovaROSpec.Domain) ×
            DetROState NovaROSpec.Domain NovaROAns NovaROSpec) → Prop := fun res =>
          let view? := (res.1.map fun (full, proj, forkQs) =>
            (full, proj, forkQs.filterMap res.2.2.1)).map fun x => (x.2.1, x.2.2)
          match decodeView pp.shapePrimary pp.shapeSecondary view? res.2.2.2.toList with
          | none => False
          | some v' =>
              let sp' := cfg.getSp v'.2.1
              stage4Slot sp' r_star = j.val ∧
              stage4Chal sp' r_star ∈ getS sp'.w (fun i => sp'.us.getD i.val 0)
        let P_B : List NovaROAns → List NovaROAns → Prop := fun valsA valsB =>
          let pA := insertPrefillKeys (fun _ => none) A_keys valsA
          match firstAcceptedFromTape cfg.modLimbs cfg.ofCanonical (stage4NonZero r_star) M valsB with
          | none => False
          | some (x, _) => x ∈ getS (extractAnc pA slotW) (fun i => extractAnc pA (slotU i))
        have hEqEv : Pr{let tail ← sampleTape NovaROAns (N_max - (j.val + 1))}[
            match runView pp detProver (pref ++ tail) with
            | none => False
            | some v' =>
                let sp' := cfg.getSp v'.2.1
                stage4Slot sp' r_star = j.val ∧
                stage4Chal sp' r_star ∈ getS sp'.w (fun i => sp'.us.getD i.val 0)] =
            Pr{let tail ← sampleTape NovaROAns (N_max - (j.val + 1))}[
              E (runDetState projNovaROAns (pref ++ tail) oa (∅, fun _ => none, #[]))] :=
          s4_prEvent_congr_pred _ fun _ => Iff.rfl
        rw [hEqEv]
        refine prefill_split_prEvent_le oa N_max hQG j pref hPrefLen hPR A_keys B_keys
          (ancestorExpandKeys_nodup pref j.val transcriptSqueezeMaxAttempts stP)
          (expandKeys_nodup seedB M hMLtU64)
          (fun _ hq => ancestorExpandKeys_stP_none pref j.val transcriptSqueezeMaxAttempts stP hq)
          hCB hDisj E P_B _ ?_ ?_
        · intro valsA valsB hLenA hLenB
          dsimp only
          intro res hSupp hE
          set pA := insertPrefillKeys (fun _ => none) A_keys valsA
          set pAB := insertPrefillKeys pA B_keys valsB
          obtain ⟨⟨tailR, hTailR⟩, hRunRes⟩ := lazyPrefill_support_eq_runDetState pref oa hPR pAB hSupp
          have hRV_eq : runView pp detProver res.2.2.2.toList =
              decodeView pp.shapePrimary pp.shapeSecondary
                ((res.1.map fun (full, proj, forkQs) =>
                  (full, proj, forkQs.filterMap res.2.2.1)).map fun x => (x.2.1, x.2.2))
                res.2.2.2.toList := by
            dsimp only [runView, evalDetPure]
            have hSt' : ((simulateQ (detStepROTape projNovaROAns res.2.2.2.toList) oa).run
                (∅, fun _ => none, #[])).run = res := hRunRes.symm
            rw [hSt']
          dsimp only [E] at hE
          rw [← hRV_eq] at hE
          cases hRV : runView pp detProver res.2.2.2.toList with
          | none => rw [hRV] at hE; exact False.elim hE
          | some v' =>
              rw [hRV] at hE
              obtain ⟨_, _, _, _, stV, _, _, htr, hDec, _, _, _⟩ := runView_decodeBoundary pp detProver hRV
              have hStV : stV = res.2 := by
                have h1 := pureBoundaryTrace_runDetState htr
                exact h1.symm.trans (congrArg Prod.snd hRunRes.symm)
              have hAgreeW : ∀ i < j.val + 1, res.2.2.2.toList[i]?.getD default = (pref ++ tail_w)[i]?.getD default := by
                intro i hi
                rw [← hTailR, List.getElem?_append_left (by omega), List.getElem?_append_left (by omega)]
              have hChain := cfg.chain_agree hAgreeW hRV_w hRV hSlot_w hE.1
              have hInvA : ∀ q a, pA q = some a → stP.1 q = none ∨ stP.1 q = some (projNovaROAns q a) := by
                intro q a hqa
                by_cases hMemA : q ∈ A_keys
                · exact Or.inl (ancestorExpandKeys_stP_none pref j.val transcriptSqueezeMaxAttempts stP hMemA)
                · dsimp only [pA] at hqa; rw [insertPrefillKeys_not_mem hMemA] at hqa; cases hqa
              have hInvAB : ∀ q a, pAB q = some a → stP.1 q = none ∨ stP.1 q = some (projNovaROAns q a) := by
                intro q a hqa
                by_cases hMemB : q ∈ B_keys
                · exact Or.inl (hCB q hMemB)
                · dsimp only [pAB] at hqa; rw [insertPrefillKeys_not_mem hMemB] at hqa; exact hInvA q a hqa
              have hAncVal : ∀ (a : Nat) (val : F), a < j.val →
                  SqueezeMatchesTape cfg.modLimbs cfg.ofCanonical true stV a val →
                  val = extractAnc pA a := by
                intro a val ha hMtA
                set seedA := (pref[a]?.getD default).1
                obtain ⟨Ma, hMaEq, hMaLe, hMaStop⟩ : ∃ Ma, Ma = freeExpandCountAt stP a seedA ∧
                    Ma ≤ transcriptSqueezeMaxAttempts ∧
                    (Ma < transcriptSqueezeMaxAttempts →
                      let q : NovaROSpec.Domain := Sum.inl (encodeExpandQueryBytes transcriptExpandDomainTag seedA (UInt64.ofNat Ma))
                      stP.1 q ≠ none ∧ ∃ s ≤ a, stP.2.1 q = some s) :=
                  ⟨freeExpandCountAt stP a seedA, rfl, freeExpandCountAt_spec stP a seedA⟩
                have hSeedA : (stV.2.2.toList[a]?.getD default).1 = seedA := by
                  rw [hStV, ← hTailR, List.getElem?_append_left (by omega)]
                have hAgrA : TapeAgreesOnSlotPrefix stV a Ma (effectiveExpandTape stP pA seedA Ma) := by
                  refine ⟨hMaLe, ⟨by rw [effectiveExpandTape_length], fun t ht => ?_⟩, fun hLt => ?_⟩
                  · dsimp only
                    rw [hSeedA, hStV]
                    refine effectiveExpandTape_support_agree rem stP pA pAB seedA Ma hInvAB (fun idx hidx => ?_) hSupp t ht
                    dsimp only
                    set qIdx : NovaROSpec.Domain := Sum.inl (encodeExpandQueryBytes transcriptExpandDomainTag seedA (UInt64.ofNat idx))
                    by_cases hNone : stP.1 qIdx = none
                    · right
                      have hMemA : qIdx ∈ A_keys := mem_ancestorExpandKeys_of_lt pref j.val transcriptSqueezeMaxAttempts stP
                        ha (lt_of_lt_of_le hidx hMaLe) hNone
                      obtain ⟨pos, hposLt, hposEq⟩ := List.mem_iff_getElem.mp hMemA
                      have hAVal : pA qIdx = some (valsA[pos]'(by omega)) := by
                        have := insertPrefillKeys_mem (base := fun _ => none) (qs := A_keys) (ansList := valsA)
                          (ancestorExpandKeys_nodup pref j.val transcriptSqueezeMaxAttempts stP) hLenA pos hposLt
                        simpa [pA, hposEq] using this
                      have hNotB : qIdx ∉ B_keys := fun hB => hDisj qIdx hB hMemA
                      exact ⟨valsA[pos]'(by omega), hAVal, by dsimp only [pAB]; rw [insertPrefillKeys_not_mem hNotB]; exact hAVal⟩
                    · exact Or.inl hNone
                  · rw [hSeedA, hStV]
                    obtain ⟨hNe, s, hsLe, hsEq⟩ := hMaStop hLt
                    exact ⟨s, hsLe, lazyPrefill_birth_preserved pAB rem hSupp hsEq hNe⟩
                obtain ⟨rest, hFA⟩ := hMtA Ma (effectiveExpandTape stP pA seedA Ma) hAgrA
                dsimp only [extractAnc]
                rw [← hMaEq, hFA]; rfl
              have hMatches := (cfg.trace_props htr hDec).2.2.2.2.2.2.2.2.2.2
              have hWEq : r_star ≠ .w → (cfg.getSp v'.2.1).w = extractAnc pA slotW := by
                intro hNe
                have hRank : (Stage4Idx.w : Stage4Idx k).rank < r_star.rank := by
                  cases r_star with
                  | w => exact absurd rfl hNe
                  | u _ => simp [Stage4Idx.rank]
                  | c => simp [Stage4Idx.rank]
                have hSlW : (cfg.getSp v'.2.1).wSlot = slotW := (hChain.1 .w hRank).symm
                exact hAncVal slotW (cfg.getSp v'.2.1).w (hSlotWLt hNe) (hSlW ▸ hMatches.w)
              have hUsEq : ∀ i : Fin k, (Stage4Idx.u i).rank < r_star.rank →
                  (cfg.getSp v'.2.1).us.getD i.val 0 = extractAnc pA (slotU i) := by
                intro i hi
                have hSlU : (cfg.getSp v'.2.1).uSlots.getD i.val 0 = slotU i := (hChain.1 (.u i) hi).symm
                exact hAncVal (slotU i) ((cfg.getSp v'.2.1).us.getD i.val 0) (hSlotULt i hi)
                  (hSlU ▸ hMatches.us i.val i.isLt)
              have hSEq := hIndep (cfg.getSp v'.2.1).w (extractAnc pA slotW)
                (fun i => (cfg.getSp v'.2.1).us.getD i.val 0) (fun i => extractAnc pA (slotU i)) hWEq hUsEq
              have hSeedEq : (stV.2.2.toList[j.val]?.getD default).1 = seedB := by
                rw [hStV, ← hTailR, List.getElem?_append_left (by omega)]
              have hLenB' : valsB.length = M := by simpa [B_keys, expandKeys_length] using hLenB
              have hAgrB : TapeAgreesOnSlotPrefix stV j.val M valsB := by
                refine ⟨hMLe, ⟨by omega, fun t ht => ?_⟩, fun hLt => ?_⟩
                · dsimp only
                  rw [hSeedEq, hStV]
                  exact prefill_B_support_agree rem stP pA seedB M hMLtU64 valsB hLenB' hCB hInvA hSupp t ht
                · rw [hSeedEq, hStV]
                  obtain ⟨s, hsLt, hsEq⟩ := lazyPrefill_cached_birth_lt pref oa hPR pAB hSupp (hMStop hLt)
                  exact ⟨s, by omega, hsEq⟩
              have hMtB : SqueezeMatchesTape cfg.modLimbs cfg.ofCanonical (stage4NonZero r_star) stV j.val
                  (stage4Chal (cfg.getSp v'.2.1) r_star) := by
                cases r_star with
                | w =>
                    have hw : (cfg.getSp v'.2.1).wSlot = j.val := hE.1
                    simpa [stage4NonZero, stage4Chal, hw] using hMatches.w
                | u idx =>
                    have hu : (cfg.getSp v'.2.1).uSlots.getD idx.val 0 = j.val := hE.1
                    rw [stage4NonZero, stage4Chal, ← hu]
                    exact hMatches.us idx.val idx.isLt
                | c =>
                    have hc : (cfg.getSp v'.2.1).cSlot = j.val := hE.1
                    simpa [stage4NonZero, stage4Chal, hc] using hMatches.c
              obtain ⟨restB, hFAB⟩ := hMtB M valsB hAgrB
              dsimp only [P_B]
              rw [hFAB]
              exact hSEq ▸ hE.2
        · intro valsA _
          set pA := insertPrefillKeys (fun _ => none) A_keys valsA
          set S := getS (extractAnc pA slotW) (fun i => extractAnc pA (slotU i))
          have hDenEq : (if stage4NonZero r_star then cfg.nMod - 1 else cfg.nMod) =
              (if r_star = .c then cfg.nMod else cfg.nMod - 1) := by
            cases r_star <;> simp [stage4NonZero]
          calc Pr{let valsB ← sampleTape NovaROAns B_keys.length}[P_B valsA valsB]
              ≤ (S.card : ℝ≥0∞) / ((if stage4NonZero r_star then cfg.nMod - 1 else cfg.nMod : Nat) : ℝ≥0∞) :=
                  prEvent_firstAccepted_in_finset cfg.modLimbs cfg.nMod cfg.hMod cfg.hModEq cfg.hPos cfg.hBound
                    cfg.ofCanonical cfg.hof (stage4NonZero r_star) S M B_keys.length (by simp [B_keys, expandKeys_length])
            _ ≤ (d : ℝ≥0∞) / ((if r_star = .c then cfg.nMod else cfg.nMod - 1 : Nat) : ℝ≥0∞) := by
                  rw [hDenEq]; gcongr; exact_mod_cast hCard _ _
  · have hZero : Pr{let tail ← sampleTape NovaROAns (N_max - (j.val + 1))}[
        match runView pp detProver (pref ++ tail) with
        | none => False
        | some v' =>
            let sp' := cfg.getSp v'.2.1
            stage4Slot sp' r_star = j.val ∧
            stage4Chal sp' r_star ∈ getS sp'.w (fun i => sp'.us.getD i.val 0)] = 0 := by
      let _ : MeasurableSpace (List NovaROAns) := ⊤
      rw [prEvent_eq_evalDist_of_discrete]
      have hEmp : {tail : List NovaROAns |
          match runView pp detProver (pref ++ tail) with
          | none => False
          | some v' =>
              let sp' := cfg.getSp v'.2.1
              stage4Slot sp' r_star = j.val ∧
              stage4Chal sp' r_star ∈ getS sp'.w (fun i => sp'.us.getD i.val 0)} = ∅ := by
        ext tail; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
        cases hRV : runView pp detProver (pref ++ tail) with
        | none => exact id
        | some v' => intro hEv; exact hWit ⟨tail, v', hRV, hEv.1⟩
      rw [hEmp, MeasureTheory.measure_empty]
    rw [hZero]; exact bot_le

/-- Sum over prefix slots `j : Fin N_max` when `W j pref` vanishes on every `j ≥ qp(pref)` except
possibly when the anchor slot (`SlotUniqueAfterProver`) can land at `j`. Gives `(Q + 1) * C`. -/
lemma sum_prefix_anchor_or_lt_qp_le {arity Q N_max : Nat} {UserH : Type}
    {pp : PublicParams arity UserH}
    {detProver : OracleComp NovaROSpec (Nat × Vector VestaFp arity × CompressedSNARK arity)}
    (hQ : OracleComp.IsQueryBoundP detProver (fun _ => True) Q)
    {anchorSlot : BoundaryRunView arity → Nat}
    (hUniq : SlotUniqueAfterProver pp detProver anchorSlot)
    (W : Fin N_max → List NovaROAns → ℝ≥0∞) (C : ℝ≥0∞)
    (hBound : ∀ (j : Fin N_max) (pref : List NovaROAns), pref.length = j.val + 1 → W j pref ≤ C)
    (hZero : ∀ (j : Fin N_max) (pref : List NovaROAns), pref.length = j.val + 1 →
      proverFinishedBy detProver pref j.val →
      ¬ (∃ tail v, runView pp detProver (pref ++ tail) = some v ∧ anchorSlot v = j.val) →
      W j pref = 0) :
    let : MeasurableSpace (List NovaROAns) := ⊤
    ∑ j : Fin N_max, ∫⁻ pref : List NovaROAns, W j pref ∂𝒟[sampleTape NovaROAns (j.val + 1)] ≤
      (Q + 1 : ℝ≥0∞) * C := by
  dsimp only
  let : MeasurableSpace (List NovaROAns) := ⊤
  have hTerm : ∀ j : Fin N_max,
      (∫⁻ pref : List NovaROAns, W j pref ∂𝒟[sampleTape NovaROAns (j.val + 1)]) =
      ∫⁻ ω : List NovaROAns, W j (ω.take (j.val + 1)) ∂𝒟[sampleTape NovaROAns N_max] := by
    intro j
    have hTake := sampleTape_take_eq NovaROAns (k := j.val + 1) (n := N_max) (Nat.succ_le_of_lt j.isLt)
    rw [← hTake.evalDist_eq, lintegral_evalDist_map_of_discrete]
  simp_rw [hTerm]
  rw [← MeasureTheory.lintegral_finsetSum _ fun _ _ => Measurable.of_discrete]
  have hPt : ∀ ω ∈ support (sampleTape NovaROAns N_max),
      (∑ j : Fin N_max, W j (ω.take (j.val + 1))) ≤ (Q + 1 : ℝ≥0∞) * C := by
    intro ω hω
    have hLen : ω.length = N_max := sampleTape_length NovaROAns N_max hω
    set qp := (runDetState projNovaROAns ω detProver (∅, fun _ => none, #[])).2.2.2.size
    have hqpLe : qp ≤ Q := by
      simpa [qp] using runDetState_size_le_of_isQueryBoundP projNovaROAns ω detProver Q hQ (∅, fun _ => none, #[])
    let : DecidablePred (fun j : Fin N_max =>
      j.val < qp ∨ ∃ tail v, runView pp detProver (ω.take (j.val + 1) ++ tail) = some v ∧ anchorSlot v = j.val) :=
      fun _ => Classical.propDecidable _
    set S := Finset.univ.filter (fun j : Fin N_max =>
      j.val < qp ∨ ∃ tail v, runView pp detProver (ω.take (j.val + 1) ++ tail) = some v ∧ anchorSlot v = j.val)
    have hEqSum : ∑ j : Fin N_max, W j (ω.take (j.val + 1)) = ∑ j ∈ S, W j (ω.take (j.val + 1)) := by
      symm; refine Finset.sum_subset (Finset.filter_subset _ _) fun j _ hNot => ?_
      have hL : (ω.take (j.val + 1)).length = j.val + 1 := List.length_take_of_le (by omega)
      have hN : ¬ (j.val < qp ∨ ∃ tail v, runView pp detProver (ω.take (j.val + 1) ++ tail) = some v ∧ anchorSlot v = j.val) := by
        simpa [S] using hNot
      rw [not_or] at hN
      have hFin : proverFinishedBy detProver (ω.take (j.val + 1)) j.val :=
        (proverFinishedBy_take_iff detProver).mpr (Nat.le_of_not_lt hN.1)
      exact hZero j _ hL hFin hN.2
    have hCardLe : S.card ≤ Q + 1 := by
      set Slt := S.filter (fun j : Fin N_max => j.val < qp)
      set Sge := S.filter (fun j : Fin N_max => ¬ j.val < qp)
      have hSp : S.card = Slt.card + Sge.card :=
        (Finset.card_filter_add_card_filter_not (s := S) (p := fun j : Fin N_max => j.val < qp)).symm
      have hLtC : Slt.card ≤ qp := by
        have hInj : Slt.card ≤ (Finset.range qp).card :=
          Finset.card_le_card_of_injOn (fun j : Fin N_max => j.val)
            (fun j hj => Finset.mem_range.mpr (Finset.mem_filter.mp hj).2)
            (fun _ _ _ _ hab => Fin.ext hab)
        simpa [Finset.card_range] using hInj
      have hGeC : Sge.card ≤ 1 := by
        refine Finset.card_le_one.mpr fun a ha b hb => ?_
        rcases Finset.mem_filter.mp ha with ⟨haS, haGe⟩
        rcases Finset.mem_filter.mp hb with ⟨hbS, hbGe⟩
        have haWit : ∃ tail v, runView pp detProver (ω.take (a.val + 1) ++ tail) = some v ∧ anchorSlot v = a.val :=
          ((Finset.mem_filter.mp haS).2).resolve_left haGe
        have hbWit : ∃ tail v, runView pp detProver (ω.take (b.val + 1) ++ tail) = some v ∧ anchorSlot v = b.val :=
          ((Finset.mem_filter.mp hbS).2).resolve_left hbGe
        rcases haWit with ⟨t1, v1, hr1, hs1⟩
        rcases hbWit with ⟨t2, v2, hr2, hs2⟩
        by_contra hNe
        rcases Nat.lt_or_gt_of_ne (Fin.val_ne_of_ne hNe) with hLt | hGt
        · exact hUniq ω a.val b.val t1 t2 v1 v2 (Nat.le_of_not_lt haGe) hLt (hLen ▸ b.isLt) hr1 hs1 hr2 hs2
        · exact hUniq ω b.val a.val t2 t1 v2 v1 (Nat.le_of_not_lt hbGe) hGt (hLen ▸ a.isLt) hr2 hs2 hr1 hs1
      omega
    rw [hEqSum]
    calc ∑ j ∈ S, W j (ω.take (j.val + 1))
        ≤ ∑ _j ∈ S, C := Finset.sum_le_sum fun j _ => hBound j _ (List.length_take_of_le (by omega))
      _ = (S.card : ℝ≥0∞) * C := by simp [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ((Q + 1 : Nat) : ℝ≥0∞) * C := by gcongr
      _ = (Q + 1 : ℝ≥0∞) * C := by push_cast; rfl
  calc (∫⁻ ω : List NovaROAns, ∑ j : Fin N_max, W j (ω.take (j.val + 1)) ∂𝒟[sampleTape NovaROAns N_max])
      ≤ ∫⁻ _ω : List NovaROAns, (Q + 1 : ℝ≥0∞) * C ∂𝒟[sampleTape NovaROAns N_max] :=
          MeasureTheory.lintegral_mono_ae
            (evalDist.ae_of_forall_mem_support _ _ MeasurableSet.of_discrete hPt)
    _ = (Q + 1 : ℝ≥0∞) * C := by
          rw [MeasureTheory.lintegral_const, evalDist_apply_univ_eq_one, mul_one]

/-- Root set of `evalLinFuncBase L sp = 0` in variable `r_star` (with earlier `us` fixed). -/
noncomputable def linFunc_rootSet {F : Type} [FieldModel F] {k : Nat}
    (L : LinFunc F k) (r_star : Stage4Idx k) (us : Fin k → F) : Finset F :=
  match r_star with
  | .w => ∅
  | .u idx =>
      if h : L.uL idx ≠ 0 ∨ L.uR idx ≠ 0 then
        let c0 := L.const + ∑ i ∈ Finset.univ.filter (fun i : Fin k => i.val < idx.val),
          (L.uL i * (us i * us i) + L.uR i * ((us i)⁻¹ * (us i)⁻¹))
        (roots_u2_uInv2_finset (L.uL idx) (L.uR idx) c0 h).choose
      else ∅
  | .c =>
      if h : L.cInv ≠ 0 then
        let c0 := L.const + ∑ i : Fin k, (L.uL i * (us i * us i) + L.uR i * ((us i)⁻¹ * (us i)⁻¹))
        (roots_cInv_finset L.cInv c0 h).choose
      else ∅

lemma linFunc_rootSet_card_le {F : Type} [FieldModel F] {k : Nat}
    (L : LinFunc F k) (r_star : Stage4Idx k) (us : Fin k → F) :
    (linFunc_rootSet L r_star us).card ≤ 4 := by
  cases r_star with
  | w => simp [linFunc_rootSet]
  | u idx =>
      dsimp only [linFunc_rootSet]
      split_ifs with h
      · exact (roots_u2_uInv2_finset (L.uL idx) (L.uR idx) _ h).choose_spec.1
      · simp
  | c =>
      dsimp only [linFunc_rootSet]
      split_ifs with h
      · exact le_trans (roots_cInv_finset L.cInv _ h).choose_spec.1 (by omega)
      · simp

lemma linFunc_rootSet_indep {F : Type} [FieldModel F] {k : Nat}
    (L : LinFunc F k) (r_star : Stage4Idx k) (us₁ us₂ : Fin k → F)
    (hEq : ∀ i : Fin k, (Stage4Idx.u i).rank < r_star.rank → us₁ i = us₂ i) :
    linFunc_rootSet L r_star us₁ = linFunc_rootSet L r_star us₂ := by
  cases r_star with
  | w => rfl
  | u idx =>
      dsimp only [linFunc_rootSet]
      split_ifs with h
      · have hSum : (∑ i ∈ Finset.univ.filter (fun i : Fin k => i.val < idx.val),
            (L.uL i * (us₁ i * us₁ i) + L.uR i * ((us₁ i)⁻¹ * (us₁ i)⁻¹))) =
            ∑ i ∈ Finset.univ.filter (fun i : Fin k => i.val < idx.val),
              (L.uL i * (us₂ i * us₂ i) + L.uR i * ((us₂ i)⁻¹ * (us₂ i)⁻¹)) := by
          refine Finset.sum_congr rfl fun i hi => ?_
          have hLt : i.val < idx.val := (Finset.mem_filter.mp hi).2
          rw [hEq i (by simp [Stage4Idx.rank]; omega)]
        simp only [hSum]
      · rfl
  | c =>
      dsimp only [linFunc_rootSet]
      split_ifs with h
      · have hSum : (∑ i : Fin k, (L.uL i * (us₁ i * us₁ i) + L.uR i * ((us₁ i)⁻¹ * (us₁ i)⁻¹))) =
            ∑ i : Fin k, (L.uL i * (us₂ i * us₂ i) + L.uR i * ((us₂ i)⁻¹ * (us₂ i)⁻¹)) := by
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [hEq i (by simp [Stage4Idx.rank])]
        simp only [hSum]
      · rfl

lemma linFunc_rootSet_mem {F : Type} [FieldModel F] {k : Nat}
    (L : LinFunc F k) (r_star : Stage4Idx k) (sp : DecodedSpartan F)
    (hZeroAbove : match r_star with
      | .w => False
      | .u idx => (L.uL idx ≠ 0 ∨ L.uR idx ≠ 0) ∧ L.cInv = 0 ∧
                  (∀ i : Fin k, idx.val < i.val → L.uL i = 0 ∧ L.uR i = 0) ∧
                  sp.us.getD idx.val 0 ≠ 0
      | .c => L.cInv ≠ 0 ∧ sp.c ≠ 0)
    (hEval : evalLinFuncBase L sp = 0) :
    stage4Chal sp r_star ∈ linFunc_rootSet L r_star (fun i => sp.us.getD i.val 0) := by
  cases r_star with
  | w => exact False.elim hZeroAbove
  | u idx =>
      rcases hZeroAbove with ⟨hNe, hC0, hAb, huNe⟩
      dsimp only [linFunc_rootSet, stage4Chal]
      simp only [hNe, ↓reduceDIte]
      have hSpec := (roots_u2_uInv2_finset (L.uL idx) (L.uR idx)
        (L.const + ∑ i ∈ Finset.univ.filter (fun i : Fin k => i.val < idx.val),
          (L.uL i * (sp.us.getD i.val 0 * sp.us.getD i.val 0) +
           L.uR i * ((sp.us.getD i.val 0)⁻¹ * (sp.us.getD i.val 0)⁻¹))) hNe).choose_spec.2
      refine hSpec (sp.us.getD idx.val 0) huNe ?_
      unfold evalLinFuncBase at hEval
      rw [hC0, zero_mul, add_zero] at hEval
      have hSumSplit : (∑ i : Fin k,
          (L.uL i * (sp.us.getD i.val 0 * sp.us.getD i.val 0) +
           L.uR i * ((sp.us.getD i.val 0)⁻¹ * (sp.us.getD i.val 0)⁻¹))) =
          (L.uL idx * (sp.us.getD idx.val 0 * sp.us.getD idx.val 0) +
           L.uR idx * ((sp.us.getD idx.val 0)⁻¹ * (sp.us.getD idx.val 0)⁻¹)) +
          ∑ i ∈ Finset.univ.filter (fun i : Fin k => i.val < idx.val),
            (L.uL i * (sp.us.getD i.val 0 * sp.us.getD i.val 0) +
             L.uR i * ((sp.us.getD i.val 0)⁻¹ * (sp.us.getD i.val 0)⁻¹)) := by
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ idx)]
        congr 1
        symm
        refine Finset.sum_subset ?_ fun i hi hNot => ?_
        · intro i hi
          have hLt : i.val < idx.val := (Finset.mem_filter.mp hi).2
          exact Finset.mem_erase.mpr ⟨fun h => by subst h; exact Nat.lt_irrefl _ hLt, Finset.mem_univ i⟩
        · have hNeI : i ≠ idx := (Finset.mem_erase.mp hi).1
          have hNotLt : ¬ i.val < idx.val := by simpa using hNot
          have hGt : idx.val < i.val := by
            have := Fin.val_ne_of_ne hNeI; omega
          have hZ := hAb i hGt
          rw [hZ.1, hZ.2]; ring
      rw [hSumSplit] at hEval
      calc L.uL idx * (sp.us.getD idx.val 0 * sp.us.getD idx.val 0) +
           L.uR idx * ((sp.us.getD idx.val 0)⁻¹ * (sp.us.getD idx.val 0)⁻¹) +
           (L.const + ∑ i ∈ Finset.univ.filter (fun i : Fin k => i.val < idx.val),
             (L.uL i * (sp.us.getD i.val 0 * sp.us.getD i.val 0) +
              L.uR i * ((sp.us.getD i.val 0)⁻¹ * (sp.us.getD i.val 0)⁻¹)))
          = L.const + ((L.uL idx * (sp.us.getD idx.val 0 * sp.us.getD idx.val 0) +
              L.uR idx * ((sp.us.getD idx.val 0)⁻¹ * (sp.us.getD idx.val 0)⁻¹)) +
              ∑ i ∈ Finset.univ.filter (fun i : Fin k => i.val < idx.val),
                (L.uL i * (sp.us.getD i.val 0 * sp.us.getD i.val 0) +
                 L.uR i * ((sp.us.getD i.val 0)⁻¹ * (sp.us.getD i.val 0)⁻¹))) := by ring
        _ = 0 := hEval
  | c =>
      rcases hZeroAbove with ⟨hNe, hcNe⟩
      dsimp only [linFunc_rootSet, stage4Chal]
      split_ifs
      have hSpec := (roots_cInv_finset L.cInv
        (L.const + ∑ i : Fin k, (L.uL i * (sp.us.getD i.val 0 * sp.us.getD i.val 0) +
          L.uR i * ((sp.us.getD i.val 0)⁻¹ * (sp.us.getD i.val 0)⁻¹))) hNe).choose_spec.2
      refine hSpec sp.c hcNe ?_
      unfold evalLinFuncBase at hEval
      calc L.cInv * sp.c⁻¹ + (L.const + ∑ i : Fin k,
              (L.uL i * (sp.us.getD i.val 0 * sp.us.getD i.val 0) +
               L.uR i * ((sp.us.getD i.val 0)⁻¹ * (sp.us.getD i.val 0)⁻¹)))
          = L.const + ∑ i : Fin k,
              (L.uL i * (sp.us.getD i.val 0 * sp.us.getD i.val 0) +
               L.uR i * ((sp.us.getD i.val 0)⁻¹ * (sp.us.getD i.val 0)⁻¹)) + L.cInv * sp.c⁻¹ := by ring
        _ = 0 := hEval

/-- Root set of `evalLinFuncBase (Py.subMul w Ps) sp = 0` in variable `r_star` (handling `.w`, `.u`, `.c`). -/
noncomputable def pairFunc_rootSet {F : Type} [FieldModel F] {k : Nat}
    (Py Ps : LinFunc F k) (r_star : Stage4Idx k) (w : F) (us : Fin k → F) : Finset F :=
  match r_star with
  | .w =>
      if h : (-Ps.const) ≠ 0 then (roots_linear_finset (-Ps.const) Py.const h).choose else ∅
  | .u idx => linFunc_rootSet (Py.subMul w Ps) (.u idx) us
  | .c => linFunc_rootSet (Py.subMul w Ps) .c us

lemma pairFunc_rootSet_card_le {F : Type} [FieldModel F] {k : Nat}
    (Py Ps : LinFunc F k) (r_star : Stage4Idx k) (w : F) (us : Fin k → F) :
    (pairFunc_rootSet Py Ps r_star w us).card ≤ 4 := by
  cases r_star with
  | w =>
      dsimp only [pairFunc_rootSet]
      split_ifs with h
      · exact le_trans (roots_linear_finset (-Ps.const) Py.const h).choose_spec.1 (by omega)
      · simp
  | u idx => exact linFunc_rootSet_card_le _ _ _
  | c => exact linFunc_rootSet_card_le _ _ _

lemma pairFunc_rootSet_indep {F : Type} [FieldModel F] {k : Nat}
    (Py Ps : LinFunc F k) (r_star : Stage4Idx k) (w₁ w₂ : F) (us₁ us₂ : Fin k → F)
    (hw : r_star ≠ .w → w₁ = w₂)
    (hus : ∀ i : Fin k, (Stage4Idx.u i).rank < r_star.rank → us₁ i = us₂ i) :
    pairFunc_rootSet Py Ps r_star w₁ us₁ = pairFunc_rootSet Py Ps r_star w₂ us₂ := by
  cases r_star with
  | w => rfl
  | u idx =>
      dsimp only [pairFunc_rootSet]
      rw [hw (by intro h; cases h)]
      exact linFunc_rootSet_indep _ (.u idx) us₁ us₂ hus
  | c =>
      dsimp only [pairFunc_rootSet]
      rw [hw (by intro h; cases h)]
      exact linFunc_rootSet_indep _ .c us₁ us₂ hus

lemma pairFunc_rootSet_mem {F : Type} [FieldModel F] {k : Nat}
    (Py Ps : LinFunc F k) (r_star : Stage4Idx k) (sp : DecodedSpartan F)
    (hCond : match r_star with
      | .w => (Py.const ≠ 0 ∨ Ps.const ≠ 0) ∧
              (∀ i : Fin k, (Py.subMul sp.w Ps).uL i = 0 ∧ (Py.subMul sp.w Ps).uR i = 0) ∧
              (Py.subMul sp.w Ps).cInv = 0
      | .u idx => ((Py.subMul sp.w Ps).uL idx ≠ 0 ∨ (Py.subMul sp.w Ps).uR idx ≠ 0) ∧
                  Py.cInv = 0 ∧ Ps.cInv = 0 ∧
                  (∀ i : Fin k, idx.val < i.val → Py.uL i = 0 ∧ Py.uR i = 0 ∧ Ps.uL i = 0 ∧ Ps.uR i = 0) ∧
                  sp.us.getD idx.val 0 ≠ 0
      | .c => (Py.subMul sp.w Ps).cInv ≠ 0 ∧ sp.c ≠ 0)
    (hEval : evalLinFuncBase (Py.subMul sp.w Ps) sp = 0) :
    stage4Chal sp r_star ∈ pairFunc_rootSet Py Ps r_star sp.w (fun i => sp.us.getD i.val 0) := by
  cases r_star with
  | w =>
      rcases hCond with ⟨hNeC, hZU, hZC⟩
      unfold evalLinFuncBase at hEval
      have hSum0 : (∑ i : Fin k,
          ((Py.subMul sp.w Ps).uL i * (sp.us.getD i.val 0 * sp.us.getD i.val 0) +
           (Py.subMul sp.w Ps).uR i * ((sp.us.getD i.val 0)⁻¹ * (sp.us.getD i.val 0)⁻¹))) = 0 := by
        refine Finset.sum_eq_zero fun i _ => ?_
        rw [(hZU i).1, (hZU i).2]; ring
      rw [hSum0, hZC, zero_mul, add_zero, add_zero] at hEval
      dsimp only [LinFunc.subMul] at hEval
      have hPsNe : (-Ps.const) ≠ 0 := by
        intro h0
        have hPs0 : Ps.const = 0 := neg_eq_zero.mp h0
        rw [hPs0, mul_zero, sub_zero] at hEval
        rcases hNeC with hPy | hPs
        · exact hPy hEval
        · exact hPs hPs0
      dsimp only [pairFunc_rootSet, stage4Chal]
      split_ifs
      refine (roots_linear_finset (-Ps.const) Py.const hPsNe).choose_spec.2 sp.w ?_
      calc (-Ps.const) * sp.w + Py.const = Py.const - sp.w * Ps.const := by ring
        _ = 0 := hEval
  | u idx =>
      rcases hCond with ⟨hNe, hCy, hCs, hAb, huNe⟩
      refine linFunc_rootSet_mem (Py.subMul sp.w Ps) (.u idx) sp ⟨hNe, ?_, ?_, huNe⟩ hEval
      · dsimp only [LinFunc.subMul]; rw [hCy, hCs]; ring
      · intro i hi; have h := hAb i hi; dsimp only [LinFunc.subMul]
        rw [h.1, h.2.1, h.2.2.1, h.2.2.2]; exact ⟨by ring, by ring⟩
  | c =>
      exact linFunc_rootSet_mem (Py.subMul sp.w Ps) .c sp hCond hEval

/-- **Base-level integral bound for `stage4SolveU` linear functionals**: summing across all roles
`r ∈ {.u j₀, ..., .u (k-1), .c}` where every role `r ≠ .u j₀` requires `stage4Slot r < qp`. -/
lemma stage4_linfunc_base_le {arity Q : Nat} {UserH F : Type} [FieldModel F]
    {pp : PublicParams arity UserH}
    {detProver : OracleComp NovaROSpec (Nat × Vector VestaFp arity × CompressedSNARK arity)}
    {hQ : OracleComp.IsQueryBoundP detProver (fun _ => True) Q}
    (cfg : BranchCfg F pp detProver hQ)
    (j₀ : Fin cfg.shape.numRoundsK)
    (Y : Stage4Idx cfg.shape.numRoundsK → Nat → List NovaROAns → Option (LinFunc F cfg.shape.numRoundsK))
    (hYZero : ∀ (idx : Fin cfg.shape.numRoundsK) (b : Nat) (pref : List NovaROAns) (L : LinFunc F cfg.shape.numRoundsK),
      Y (.u idx) b pref = some L →
      L.cInv = 0 ∧ ∀ i : Fin cfg.shape.numRoundsK, idx.val < i.val → L.uL i = 0 ∧ L.uR i = 0) :
    let N_max := Q + boundaryVerQueryBound pp
    let : MeasurableSpace (List NovaROAns) := ⊤
    (∫⁻ ω : List NovaROAns,
      (match runView pp detProver ω with
       | none => 0
       | some v0 =>
           let sp0 := cfg.getSp v0.2.1
           letI : Decidable (∃ (r : Stage4Idx cfg.shape.numRoundsK) (L : LinFunc F cfg.shape.numRoundsK),
             r ≠ .w ∧
             (r = .u j₀ ∨ ¬ proverFinishedBy detProver (ω.take (stage4Slot sp0 r + 1)) (stage4Slot sp0 r)) ∧
             Y r (stage4Slot sp0 r) (ω.take (stage4Slot sp0 r + 1)) = some L ∧
             (match r with
              | .w => False
              | .u idx => L.uL idx ≠ 0 ∨ L.uR idx ≠ 0
              | .c => L.cInv ≠ 0 ∧ sp0.c ≠ 0) ∧
             evalLinFuncBase L sp0 = 0) := Classical.propDecidable _
           if ∃ (r : Stage4Idx cfg.shape.numRoundsK) (L : LinFunc F cfg.shape.numRoundsK),
               r ≠ .w ∧
               (r = .u j₀ ∨ ¬ proverFinishedBy detProver (ω.take (stage4Slot sp0 r + 1)) (stage4Slot sp0 r)) ∧
               Y r (stage4Slot sp0 r) (ω.take (stage4Slot sp0 r + 1)) = some L ∧
               (match r with
                | .w => False
                | .u idx => L.uL idx ≠ 0 ∨ L.uR idx ≠ 0
                | .c => L.cInv ≠ 0 ∧ sp0.c ≠ 0) ∧
               evalLinFuncBase L sp0 = 0
           then (1 : ℝ≥0∞) else 0)
      ∂𝒟[sampleTape NovaROAns N_max]) ≤
      (Q + 1 : ℝ≥0∞) * ((4 : ℝ≥0∞) / ((cfg.nMod - 1 : Nat) : ℝ≥0∞)) := by
  classical
  dsimp only
  let N_max := Q + boundaryVerQueryBound pp
  let k := cfg.shape.numRoundsK
  have hQG := detCompressedSNARKROMGame_isQueryBoundP pp detProver hQ
  let : MeasurableSpace (List NovaROAns) := ⊤
  let evAt : Fin N_max → List NovaROAns → Prop := fun j ω =>
    match runView pp detProver ω with
    | none => False
    | some v0 =>
        let sp0 := cfg.getSp v0.2.1
        ∃ (r : Stage4Idx k) (L : LinFunc F k),
          stage4Slot sp0 r = j.val ∧ r ≠ .w ∧
          (r = .u j₀ ∨ ¬ proverFinishedBy detProver (ω.take (j.val + 1)) j.val) ∧
          Y r j.val (ω.take (j.val + 1)) = some L ∧
          (match r with
           | .w => False
           | .u idx => L.uL idx ≠ 0 ∨ L.uR idx ≠ 0
           | .c => L.cInv ≠ 0 ∧ sp0.c ≠ 0) ∧
          evalLinFuncBase L sp0 = 0
  let W : Fin N_max → List NovaROAns → ℝ≥0∞ := fun j pref =>
    ∫⁻ tail : List NovaROAns, (if evAt j (pref ++ tail) then (1 : ℝ≥0∞) else 0)
      ∂𝒟[sampleTape NovaROAns (N_max - (j.val + 1))]
  have hPt : ∀ ω ∈ support (sampleTape NovaROAns N_max),
      (match runView pp detProver ω with
       | none => (0 : ℝ≥0∞)
       | some v0 =>
           let sp0 := cfg.getSp v0.2.1
           if ∃ (r : Stage4Idx k) (L : LinFunc F k),
               r ≠ .w ∧
               (r = .u j₀ ∨ ¬ proverFinishedBy detProver (ω.take (stage4Slot sp0 r + 1)) (stage4Slot sp0 r)) ∧
               Y r (stage4Slot sp0 r) (ω.take (stage4Slot sp0 r + 1)) = some L ∧
               (match r with
                | .w => False
                | .u idx => L.uL idx ≠ 0 ∨ L.uR idx ≠ 0
                | .c => L.cInv ≠ 0 ∧ sp0.c ≠ 0) ∧
               evalLinFuncBase L sp0 = 0
           then (1 : ℝ≥0∞) else 0) ≤
      ∑ j : Fin N_max, (if evAt j ω then (1 : ℝ≥0∞) else 0) := by
    intro ω hω
    have hLen : ω.length = N_max := sampleTape_length NovaROAns N_max hω
    cases hRV : runView pp detProver ω with
    | none => simp
    | some v0 =>
        dsimp only
        split_ifs with hEx
        · rcases hEx with ⟨r, L, hrNe, hCond, hY, hNz, hEv⟩
          have hTake := runView_ans_take_eq pp detProver hQG hLen hRV
          have hLtAns := stage4Slot_lt_ans_len cfg hRV r
          let j0 : Fin N_max := ⟨stage4Slot (cfg.getSp v0.2.1) r, by omega⟩
          refine le_trans ?_ (Finset.single_le_sum (fun _ _ => bot_le) (Finset.mem_univ j0))
          have hAt : evAt j0 ω := by
            dsimp only [evAt]; rw [hRV]; exact ⟨r, L, rfl, hrNe, hCond, hY, hNz, hEv⟩
          simp [hAt]
        · exact bot_le
  refine le_trans (MeasureTheory.lintegral_mono_ae
    (g := fun ω => ∑ j : Fin N_max, (if evAt j ω then (1 : ℝ≥0∞) else 0))
    (evalDist.ae_of_forall_mem_support _ _ MeasurableSet.of_discrete ?_)) ?_
  · intro ω hω
    refine le_trans (le_of_eq ?_) (hPt ω hω)
    cases runView pp detProver ω with
    | none => rfl
    | some v0 =>
        dsimp only
        exact ite_congr (propext ⟨fun ⟨r, h⟩ => ⟨r, by cases r <;> exact h⟩,
          fun ⟨r, h⟩ => ⟨r, by cases r <;> exact h⟩⟩) (fun _ => rfl) (fun _ => rfl)
  calc (∫⁻ ω : List NovaROAns, ∑ j : Fin N_max, (if evAt j ω then (1 : ℝ≥0∞) else 0)
          ∂𝒟[sampleTape NovaROAns N_max])
      = ∑ j : Fin N_max, ∫⁻ pref : List NovaROAns, W j pref ∂𝒟[sampleTape NovaROAns (j.val + 1)] := by
          rw [MeasureTheory.lintegral_finsetSum _ fun _ _ => Measurable.of_discrete]
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [lintegral_sampleTape_split (j.val + 1) (Nat.succ_le_of_lt j.isLt)]
    _ ≤ (Q + 1 : ℝ≥0∞) * ((4 : ℝ≥0∞) / ((cfg.nMod - 1 : Nat) : ℝ≥0∞)) := by
          refine sum_prefix_anchor_or_lt_qp_le hQ (cfg.uniq_u j₀.val j₀.isLt) W _ ?_ ?_
          · intro j pref hPrefLen
            dsimp only [W]
            by_cases hWit : ∃ (tail_w : List NovaROAns) (v_w : BoundaryRunView arity) (r_w : Stage4Idx k),
                runView pp detProver (pref ++ tail_w) = some v_w ∧
                stage4Slot (cfg.getSp v_w.2.1) r_w = j.val ∧ r_w ≠ .w
            · rcases hWit with ⟨tail_w, v_w, r_star, hRV_w, hSl_w, hrNeW⟩
              cases hY : Y r_star j.val pref with
              | none =>
                  have hZero : ∀ tail, ¬ evAt j (pref ++ tail) := by
                    intro tail hEv
                    dsimp only [evAt] at hEv
                    cases hRV : runView pp detProver (pref ++ tail) with
                    | none => rw [hRV] at hEv; exact hEv
                    | some v' =>
                        rw [hRV] at hEv
                        rcases hEv with ⟨r', L', hSl', _, _, hY', _, _⟩
                        have hAgr : ∀ i < j.val, (pref ++ tail)[i]?.getD default = (pref ++ tail_w)[i]?.getD default := fun i hi => by
                          rw [List.getElem?_append_left (by omega), List.getElem?_append_left (by omega)]
                        have hREq := cfg.role_unique hAgr hRV_w hRV hSl_w hSl'
                        subst hREq
                        rw [List.take_left' hPrefLen, hY] at hY'; cases hY'
                  have hZ : (∫⁻ tail, (if evAt j (pref ++ tail) then (1 : ℝ≥0∞) else 0)
                      ∂𝒟[sampleTape NovaROAns (N_max - (j.val + 1))]) = 0 := by
                    refine (MeasureTheory.lintegral_eq_zero_iff Measurable.of_discrete).mpr
                      (Filter.Eventually.of_forall fun tail => by simp [hZero tail])
                  rw [hZ]; exact bot_le
              | some L =>
                  have hLePr : (∫⁻ tail, (if evAt j (pref ++ tail) then (1 : ℝ≥0∞) else 0)
                      ∂𝒟[sampleTape NovaROAns (N_max - (j.val + 1))]) ≤
                      Pr{let tail ← sampleTape NovaROAns (N_max - (j.val + 1))}[
                        match runView pp detProver (pref ++ tail) with
                        | none => False
                        | some v' =>
                            let sp' := cfg.getSp v'.2.1
                            stage4Slot sp' r_star = j.val ∧
                            stage4Chal sp' r_star ∈ linFunc_rootSet L r_star (fun i => sp'.us.getD i.val 0)] := by
                    rw [s4_prEvent_eq_lintegral_ite]
                    refine MeasureTheory.lintegral_mono fun tail => ?_
                    split_ifs with hEv hT
                    · exact le_rfl
                    · exfalso; apply hT
                      dsimp only [evAt] at hEv
                      cases hRV : runView pp detProver (pref ++ tail) with
                      | none => rw [hRV] at hEv; exact hEv
                      | some v' =>
                          rw [hRV] at hEv; dsimp only
                          rcases hEv with ⟨r', L', hSl', _, _, hY', hNz', hEval'⟩
                          have hAgr : ∀ i < j.val, (pref ++ tail)[i]?.getD default = (pref ++ tail_w)[i]?.getD default := fun i hi => by
                            rw [List.getElem?_append_left (by omega), List.getElem?_append_left (by omega)]
                          have hREq := cfg.role_unique hAgr hRV_w hRV hSl_w hSl'
                          subst hREq
                          rw [List.take_left' hPrefLen, hY] at hY'
                          injection hY' with hLEq; subst hLEq
                          refine ⟨hSl', linFunc_rootSet_mem L r_star (cfg.getSp v'.2.1) ?_ hEval'⟩
                          cases r_star with
                          | w => exact absurd rfl hrNeW
                          | u idx =>
                              have hZ := hYZero idx j.val pref L hY
                              have huNe := (stage4_view_sizes_nonZero cfg hRV).2.2.2.2.1 idx.val idx.isLt
                              exact ⟨hNz', hZ.1, hZ.2, huNe⟩
                          | c => exact hNz'
                    · exact bot_le
                    · exact le_rfl
                  refine hLePr.trans ?_
                  refine (prefill_stage4_slot_hit_le cfg j pref hPrefLen r_star 4
                    (fun _ us => linFunc_rootSet L r_star us)
                    (fun _ us => linFunc_rootSet_card_le L r_star us)
                    (fun _ _ us₁ us₂ _ hus => linFunc_rootSet_indep L r_star us₁ us₂ hus)).trans ?_
                  split_ifs
                  · exact ENNReal.div_le_div_left (by exact_mod_cast Nat.sub_le cfg.nMod 1) 4
                  · exact le_rfl
            · have hZero : ∀ tail, ¬ evAt j (pref ++ tail) := by
                intro tail hEv
                dsimp only [evAt] at hEv
                cases hRV : runView pp detProver (pref ++ tail) with
                | none => rw [hRV] at hEv; exact hEv
                | some v' =>
                    rw [hRV] at hEv
                    rcases hEv with ⟨r', _, hSl', hrNe, _, _, _, _⟩
                    exact hWit ⟨tail, v', r', hRV, hSl', hrNe⟩
              have hZ : (∫⁻ tail, (if evAt j (pref ++ tail) then (1 : ℝ≥0∞) else 0)
                  ∂𝒟[sampleTape NovaROAns (N_max - (j.val + 1))]) = 0 := by
                refine (MeasureTheory.lintegral_eq_zero_iff Measurable.of_discrete).mpr
                  (Filter.Eventually.of_forall fun tail => by simp [hZero tail])
              rw [hZ]; exact bot_le
          · intro j pref hPrefLen hFin hNoAnc
            dsimp only [W]
            refine (MeasureTheory.lintegral_eq_zero_iff Measurable.of_discrete).mpr
              (Filter.Eventually.of_forall fun tail => ?_)
            have hNot : ¬ evAt j (pref ++ tail) := by
              intro hEv
              dsimp only [evAt] at hEv
              cases hRV : runView pp detProver (pref ++ tail) with
              | none => rw [hRV] at hEv; exact hEv
              | some v' =>
                  rw [hRV] at hEv
                  rcases hEv with ⟨r', _, hSl', _, hCond, _, _, _⟩
                  rw [List.take_left' hPrefLen] at hCond
                  rcases hCond with rfl | hNotFin
                  · exact hNoAnc ⟨tail, v', hRV, hSl'⟩
                  · exact hNotFin hFin
            simp [hNot]

/-- **Base-level integral bound for `stage4SolveW` pair functionals**: summing across all roles
`r ∈ {.w, .u 0, ..., .u (k-1), .c}` where every role `r ≠ .w` requires `stage4Slot r < qp`. -/
lemma stage4_pairfunc_base_le {arity Q : Nat} {UserH F : Type} [FieldModel F]
    {pp : PublicParams arity UserH}
    {detProver : OracleComp NovaROSpec (Nat × Vector VestaFp arity × CompressedSNARK arity)}
    {hQ : OracleComp.IsQueryBoundP detProver (fun _ => True) Q}
    (cfg : BranchCfg F pp detProver hQ)
    (Y : Stage4Idx cfg.shape.numRoundsK → Nat → List NovaROAns →
      Option (LinFunc F cfg.shape.numRoundsK × LinFunc F cfg.shape.numRoundsK))
    (hYW : ∀ b pref Py Ps, Y .w b pref = some (Py, Ps) → Py.const ≠ 0 ∨ Ps.const ≠ 0)
    (hYU : ∀ (idx : Fin cfg.shape.numRoundsK) b pref Py Ps, Y (.u idx) b pref = some (Py, Ps) →
      Py.cInv = 0 ∧ Ps.cInv = 0 ∧
      ∀ i : Fin cfg.shape.numRoundsK, idx.val < i.val →
        Py.uL i = 0 ∧ Py.uR i = 0 ∧ Ps.uL i = 0 ∧ Ps.uR i = 0) :
    let N_max := Q + boundaryVerQueryBound pp
    let : MeasurableSpace (List NovaROAns) := ⊤
    (∫⁻ ω : List NovaROAns,
      (match runView pp detProver ω with
       | none => 0
       | some v0 =>
           let sp0 := cfg.getSp v0.2.1
           letI : Decidable (∃ (r : Stage4Idx cfg.shape.numRoundsK) (Py Ps : LinFunc F cfg.shape.numRoundsK),
             (r = .w ∨ ¬ proverFinishedBy detProver (ω.take (stage4Slot sp0 r + 1)) (stage4Slot sp0 r)) ∧
             Y r (stage4Slot sp0 r) (ω.take (stage4Slot sp0 r + 1)) = some (Py, Ps) ∧
             (let Lc := Py.subMul sp0.w Ps
              match r with
              | .w => (∀ i : Fin cfg.shape.numRoundsK, Lc.uL i = 0 ∧ Lc.uR i = 0) ∧ Lc.cInv = 0
              | .u idx => Lc.uL idx ≠ 0 ∨ Lc.uR idx ≠ 0
              | .c => Lc.cInv ≠ 0 ∧ sp0.c ≠ 0) ∧
             evalLinFuncBase (Py.subMul sp0.w Ps) sp0 = 0) := Classical.propDecidable _
           if ∃ (r : Stage4Idx cfg.shape.numRoundsK) (Py Ps : LinFunc F cfg.shape.numRoundsK),
               (r = .w ∨ ¬ proverFinishedBy detProver (ω.take (stage4Slot sp0 r + 1)) (stage4Slot sp0 r)) ∧
               Y r (stage4Slot sp0 r) (ω.take (stage4Slot sp0 r + 1)) = some (Py, Ps) ∧
               (let Lc := Py.subMul sp0.w Ps
                match r with
                | .w => (∀ i : Fin cfg.shape.numRoundsK, Lc.uL i = 0 ∧ Lc.uR i = 0) ∧ Lc.cInv = 0
                | .u idx => Lc.uL idx ≠ 0 ∨ Lc.uR idx ≠ 0
                | .c => Lc.cInv ≠ 0 ∧ sp0.c ≠ 0) ∧
               evalLinFuncBase (Py.subMul sp0.w Ps) sp0 = 0
           then (1 : ℝ≥0∞) else 0)
      ∂𝒟[sampleTape NovaROAns N_max]) ≤
      (Q + 1 : ℝ≥0∞) * ((4 : ℝ≥0∞) / ((cfg.nMod - 1 : Nat) : ℝ≥0∞)) := by
  classical
  dsimp only
  let N_max := Q + boundaryVerQueryBound pp
  let k := cfg.shape.numRoundsK
  have hQG := detCompressedSNARKROMGame_isQueryBoundP pp detProver hQ
  let : MeasurableSpace (List NovaROAns) := ⊤
  let evAt : Fin N_max → List NovaROAns → Prop := fun j ω =>
    match runView pp detProver ω with
    | none => False
    | some v0 =>
        let sp0 := cfg.getSp v0.2.1
        ∃ (r : Stage4Idx k) (Py Ps : LinFunc F k),
          stage4Slot sp0 r = j.val ∧
          (r = .w ∨ ¬ proverFinishedBy detProver (ω.take (j.val + 1)) j.val) ∧
          Y r j.val (ω.take (j.val + 1)) = some (Py, Ps) ∧
          (let Lc := Py.subMul sp0.w Ps
           match r with
           | .w => (∀ i : Fin k, Lc.uL i = 0 ∧ Lc.uR i = 0) ∧ Lc.cInv = 0
           | .u idx => Lc.uL idx ≠ 0 ∨ Lc.uR idx ≠ 0
           | .c => Lc.cInv ≠ 0 ∧ sp0.c ≠ 0) ∧
          evalLinFuncBase (Py.subMul sp0.w Ps) sp0 = 0
  let W : Fin N_max → List NovaROAns → ℝ≥0∞ := fun j pref =>
    ∫⁻ tail : List NovaROAns, (if evAt j (pref ++ tail) then (1 : ℝ≥0∞) else 0)
      ∂𝒟[sampleTape NovaROAns (N_max - (j.val + 1))]
  have hPt : ∀ ω ∈ support (sampleTape NovaROAns N_max),
      (match runView pp detProver ω with
       | none => (0 : ℝ≥0∞)
       | some v0 =>
           let sp0 := cfg.getSp v0.2.1
           if ∃ (r : Stage4Idx k) (Py Ps : LinFunc F k),
               (r = .w ∨ ¬ proverFinishedBy detProver (ω.take (stage4Slot sp0 r + 1)) (stage4Slot sp0 r)) ∧
               Y r (stage4Slot sp0 r) (ω.take (stage4Slot sp0 r + 1)) = some (Py, Ps) ∧
               (let Lc := Py.subMul sp0.w Ps
                match r with
                | .w => (∀ i : Fin k, Lc.uL i = 0 ∧ Lc.uR i = 0) ∧ Lc.cInv = 0
                | .u idx => Lc.uL idx ≠ 0 ∨ Lc.uR idx ≠ 0
                | .c => Lc.cInv ≠ 0 ∧ sp0.c ≠ 0) ∧
               evalLinFuncBase (Py.subMul sp0.w Ps) sp0 = 0
           then (1 : ℝ≥0∞) else 0) ≤
      ∑ j : Fin N_max, (if evAt j ω then (1 : ℝ≥0∞) else 0) := by
    intro ω hω
    have hLen : ω.length = N_max := sampleTape_length NovaROAns N_max hω
    cases hRV : runView pp detProver ω with
    | none => simp
    | some v0 =>
        dsimp only
        split_ifs with hEx
        · rcases hEx with ⟨r, Py, Ps, hCond, hY, hNz, hEv⟩
          have hTake := runView_ans_take_eq pp detProver hQG hLen hRV
          have hLtAns := stage4Slot_lt_ans_len cfg hRV r
          let j0 : Fin N_max := ⟨stage4Slot (cfg.getSp v0.2.1) r, by omega⟩
          refine le_trans ?_ (Finset.single_le_sum (fun _ _ => bot_le) (Finset.mem_univ j0))
          have hAt : evAt j0 ω := by
            dsimp only [evAt]; rw [hRV]; exact ⟨r, Py, Ps, rfl, hCond, hY, hNz, hEv⟩
          simp [hAt]
        · exact bot_le
  refine le_trans (MeasureTheory.lintegral_mono_ae
    (g := fun ω => ∑ j : Fin N_max, (if evAt j ω then (1 : ℝ≥0∞) else 0))
    (evalDist.ae_of_forall_mem_support _ _ MeasurableSet.of_discrete ?_)) ?_
  · intro ω hω
    refine le_trans (le_of_eq ?_) (hPt ω hω)
    cases runView pp detProver ω with
    | none => rfl
    | some v0 =>
        dsimp only
        exact ite_congr (propext ⟨fun ⟨r, h⟩ => ⟨r, by cases r <;> exact h⟩,
          fun ⟨r, h⟩ => ⟨r, by cases r <;> exact h⟩⟩) (fun _ => rfl) (fun _ => rfl)
  calc (∫⁻ ω : List NovaROAns, ∑ j : Fin N_max, (if evAt j ω then (1 : ℝ≥0∞) else 0)
          ∂𝒟[sampleTape NovaROAns N_max])
      = ∑ j : Fin N_max, ∫⁻ pref : List NovaROAns, W j pref ∂𝒟[sampleTape NovaROAns (j.val + 1)] := by
          rw [MeasureTheory.lintegral_finsetSum _ fun _ _ => Measurable.of_discrete]
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [lintegral_sampleTape_split (j.val + 1) (Nat.succ_le_of_lt j.isLt)]
    _ ≤ (Q + 1 : ℝ≥0∞) * ((4 : ℝ≥0∞) / ((cfg.nMod - 1 : Nat) : ℝ≥0∞)) := by
          refine sum_prefix_anchor_or_lt_qp_le hQ cfg.uniq_w W _ ?_ ?_
          · intro j pref hPrefLen
            dsimp only [W]
            by_cases hWit : ∃ (tail_w : List NovaROAns) (v_w : BoundaryRunView arity) (r_w : Stage4Idx k),
                runView pp detProver (pref ++ tail_w) = some v_w ∧
                stage4Slot (cfg.getSp v_w.2.1) r_w = j.val
            · rcases hWit with ⟨tail_w, v_w, r_star, hRV_w, hSl_w⟩
              cases hY : Y r_star j.val pref with
              | none =>
                  have hZero : ∀ tail, ¬ evAt j (pref ++ tail) := by
                    intro tail hEv
                    dsimp only [evAt] at hEv
                    cases hRV : runView pp detProver (pref ++ tail) with
                    | none => rw [hRV] at hEv; exact hEv
                    | some v' =>
                        rw [hRV] at hEv
                        rcases hEv with ⟨r', _, _, hSl', _, hY', _, _⟩
                        have hAgr : ∀ i < j.val, (pref ++ tail)[i]?.getD default = (pref ++ tail_w)[i]?.getD default := fun i hi => by
                          rw [List.getElem?_append_left (by omega), List.getElem?_append_left (by omega)]
                        have hREq := cfg.role_unique hAgr hRV_w hRV hSl_w hSl'
                        subst hREq
                        rw [List.take_left' hPrefLen, hY] at hY'; cases hY'
                  have hZ : (∫⁻ tail, (if evAt j (pref ++ tail) then (1 : ℝ≥0∞) else 0)
                      ∂𝒟[sampleTape NovaROAns (N_max - (j.val + 1))]) = 0 := by
                    refine (MeasureTheory.lintegral_eq_zero_iff Measurable.of_discrete).mpr
                      (Filter.Eventually.of_forall fun tail => by simp [hZero tail])
                  rw [hZ]; exact bot_le
              | some pair =>
                  rcases pair with ⟨Py, Ps⟩
                  have hLePr : (∫⁻ tail, (if evAt j (pref ++ tail) then (1 : ℝ≥0∞) else 0)
                      ∂𝒟[sampleTape NovaROAns (N_max - (j.val + 1))]) ≤
                      Pr{let tail ← sampleTape NovaROAns (N_max - (j.val + 1))}[
                        match runView pp detProver (pref ++ tail) with
                        | none => False
                        | some v' =>
                            let sp' := cfg.getSp v'.2.1
                            stage4Slot sp' r_star = j.val ∧
                            stage4Chal sp' r_star ∈ pairFunc_rootSet Py Ps r_star sp'.w (fun i => sp'.us.getD i.val 0)] := by
                    rw [s4_prEvent_eq_lintegral_ite]
                    refine MeasureTheory.lintegral_mono fun tail => ?_
                    split_ifs with hEv hT
                    · exact le_rfl
                    · exfalso; apply hT
                      dsimp only [evAt] at hEv
                      cases hRV : runView pp detProver (pref ++ tail) with
                      | none => rw [hRV] at hEv; exact hEv
                      | some v' =>
                          rw [hRV] at hEv; dsimp only
                          rcases hEv with ⟨r', Py', Ps', hSl', _, hY', hNz', hEval'⟩
                          have hAgr : ∀ i < j.val, (pref ++ tail)[i]?.getD default = (pref ++ tail_w)[i]?.getD default := fun i hi => by
                            rw [List.getElem?_append_left (by omega), List.getElem?_append_left (by omega)]
                          have hREq := cfg.role_unique hAgr hRV_w hRV hSl_w hSl'
                          subst hREq
                          rw [List.take_left' hPrefLen, hY] at hY'
                          injection hY' with hPEq
                          injection hPEq with hPyEq hPsEq; subst hPyEq; subst hPsEq
                          refine ⟨hSl', pairFunc_rootSet_mem Py Ps r_star (cfg.getSp v'.2.1) ?_ hEval'⟩
                          cases r_star with
                          | w => exact ⟨hYW j.val pref Py Ps hY, hNz'.1, hNz'.2⟩
                          | u idx =>
                              have hZ := hYU idx j.val pref Py Ps hY
                              have huNe := (stage4_view_sizes_nonZero cfg hRV).2.2.2.2.1 idx.val idx.isLt
                              exact ⟨hNz', hZ.1, hZ.2.1, hZ.2.2, huNe⟩
                          | c => exact hNz'
                    · exact bot_le
                    · exact le_rfl
                  refine hLePr.trans ?_
                  refine (prefill_stage4_slot_hit_le cfg j pref hPrefLen r_star 4
                    (pairFunc_rootSet Py Ps r_star)
                    (pairFunc_rootSet_card_le Py Ps r_star)
                    (pairFunc_rootSet_indep Py Ps r_star)).trans ?_
                  split_ifs
                  · exact ENNReal.div_le_div_left (by exact_mod_cast Nat.sub_le cfg.nMod 1) 4
                  · exact le_rfl
            · have hZero : ∀ tail, ¬ evAt j (pref ++ tail) := by
                intro tail hEv
                dsimp only [evAt] at hEv
                cases hRV : runView pp detProver (pref ++ tail) with
                | none => rw [hRV] at hEv; exact hEv
                | some v' =>
                    rw [hRV] at hEv
                    rcases hEv with ⟨r', _, _, hSl', _, _, _, _⟩
                    exact hWit ⟨tail, v', r', hRV, hSl'⟩
              have hZ : (∫⁻ tail, (if evAt j (pref ++ tail) then (1 : ℝ≥0∞) else 0)
                  ∂𝒟[sampleTape NovaROAns (N_max - (j.val + 1))]) = 0 := by
                refine (MeasureTheory.lintegral_eq_zero_iff Measurable.of_discrete).mpr
                  (Filter.Eventually.of_forall fun tail => by simp [hZero tail])
              rw [hZ]; exact bot_le
          · intro j pref hPrefLen hFin hNoAnc
            dsimp only [W]
            refine (MeasureTheory.lintegral_eq_zero_iff Measurable.of_discrete).mpr
              (Filter.Eventually.of_forall fun tail => ?_)
            have hNot : ¬ evAt j (pref ++ tail) := by
              intro hEv
              dsimp only [evAt] at hEv
              cases hRV : runView pp detProver (pref ++ tail) with
              | none => rw [hRV] at hEv; exact hEv
              | some v' =>
                  rw [hRV] at hEv
                  rcases hEv with ⟨r', _, _, hSl', hCond, _, _, _⟩
                  rw [List.take_left' hPrefLen] at hCond
                  rcases hCond with rfl | hNotFin
                  · exact hNoAnc ⟨tail, v', hRV, hSl'⟩
                  · exact hNotFin hFin
            simp [hNot]

end Stage4MultiPrefill

section Stage4Descent

lemma prEvent_bind_option_isSome_le {α β : Type} (mx : ProbComp (Option α × Nat))
    (f : Option α × Nat → ProbComp (Option β))
    (hNone : ∀ n, f (none, n) = pure none) :
    Pr{let y ← (mx >>= f)}[y.isSome] ≤ Pr{let x ← mx}[x.1.isSome] := by
  let _ : MeasurableSpace (Option α × Nat) := ⊤
  rw [prEvent_bind_eq_lintegral_of_discrete, s4_prEvent_eq_lintegral_ite]
  refine MeasureTheory.lintegral_mono fun x => ?_
  cases hx : x.1 with
  | none =>
      have hEq : x = (none, x.2) := Prod.ext hx rfl
      rw [hEq, hNone x.2]
      simp
  | some a =>
      simp only [Option.isSome_some, ite_true]
      exact prEvent_le_one _

lemma linFunc_setU_eq_self {F : Type} [Zero F] {k : Nat} (L : LinFunc F k) (r : Fin k) (α β : F)
    (hL0 : L.uL r = 0) (hR0 : L.uR r = 0) (hα : α = 0) (hβ : β = 0) :
    L.setU r α β = L := by
  subst hα; subst hβ
  cases L
  dsimp only at hL0 hR0
  simp only [LinFunc.setU, LinFunc.mk.injEq, true_and, and_true]
  constructor
  · funext i; by_cases hi : i = r <;> simp [Function.update, hi, hL0]
  · funext i; by_cases hi : i = r <;> simp [Function.update, hi, hR0]

lemma linFunc_setC_eq_self {F : Type} [Zero F] {k : Nat} (L : LinFunc F k) (γ : F)
    (hC0 : L.cInv = 0) (hγ : γ = 0) :
    L.setC γ = L := by
  subst hγ; cases L; dsimp only at hC0; simp [LinFunc.setC, hC0]

lemma subMul_setU_eq_of_zero {F : Type} [FieldModel F] {k : Nat}
    (Py Ps : LinFunc F k) (w : F) (r : Fin k) (αy βy αs βs : F)
    (hPyL : Py.uL r = 0) (hPyR : Py.uR r = 0) (hPsL : Ps.uL r = 0) (hPsR : Ps.uR r = 0)
    (hZL : (Py.setU r αy βy).uL r - w * (Ps.setU r αs βs).uL r = 0)
    (hZR : (Py.setU r αy βy).uR r - w * (Ps.setU r αs βs).uR r = 0) :
    (Py.setU r αy βy).subMul w (Ps.setU r αs βs) = Py.subMul w Ps := by
  simp only [LinFunc.setU, Function.update_self] at hZL hZR
  unfold LinFunc.subMul LinFunc.setU
  congr 1
  · funext i
    by_cases hi : i = r
    · subst hi; simp [Function.update_self, hZL, hPyL, hPsL]
    · simp [Function.update_of_ne hi]
  · funext i
    by_cases hi : i = r
    · subst hi; simp [Function.update_self, hZR, hPyR, hPsR]
    · simp [Function.update_of_ne hi]

lemma subMul_setC_eq_of_zero {F : Type} [FieldModel F] {k : Nat}
    (Py Ps : LinFunc F k) (w γy γs : F)
    (hPyC : Py.cInv = 0) (hPsC : Ps.cInv = 0)
    (hZC : γy - w * γs = 0) :
    (Py.setC γy).subMul w (Ps.setC γs) = Py.subMul w Ps := by
  unfold LinFunc.subMul LinFunc.setC
  simp [hZC, hPyC, hPsC]

lemma evalLinFunc_stage4SolveBase {arity : Nat} {F : Type} [FieldModel F]
    (k : Nat) (getSp : DecodedBoundary → DecodedSpartan F)
    (getZ12 : BoundaryProj arity → F × F) (getWUEU : BoundaryProj arity → F × F)
    (v : BoundaryRunView arity) {o : Stage4LinOut F (2 ^ k) k}
    (hBase : stage4SolveBase k getSp getZ12 getWUEU v = some o) (L : LinFunc F k) :
    evalLinFunc L o = evalLinFuncBase L (getSp v.2.1) := by
  have hP := stage4SolveBase_props k getSp getZ12 getWUEU v hBase
  unfold evalLinFunc evalLinFuncBase
  rw [hP.2.2.2.2.2.2.1]
  congr 1; congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  have hi := hP.2.2.2.2.2.2.2.1 i.val i.isLt
  rw [hi.1, hi.2]

lemma evalLinFuncBase_subMul {F : Type} [FieldModel F] {k : Nat}
    (Py Ps : LinFunc F k) (w : F) (sp : DecodedSpartan F) :
    evalLinFuncBase (Py.subMul w Ps) sp =
      evalLinFuncBase Py sp - w * evalLinFuncBase Ps sp := by
  unfold evalLinFuncBase LinFunc.subMul
  have hSum : (∑ i : Fin k,
      ((Py.uL i - w * Ps.uL i) * (sp.us.getD i.val 0 * sp.us.getD i.val 0) +
       (Py.uR i - w * Ps.uR i) * ((sp.us.getD i.val 0)⁻¹ * (sp.us.getD i.val 0)⁻¹))) =
      (∑ i : Fin k,
        (Py.uL i * (sp.us.getD i.val 0 * sp.us.getD i.val 0) +
         Py.uR i * ((sp.us.getD i.val 0)⁻¹ * (sp.us.getD i.val 0)⁻¹))) -
      w * (∑ i : Fin k,
        (Ps.uL i * (sp.us.getD i.val 0 * sp.us.getD i.val 0) +
         Ps.uR i * ((sp.us.getD i.val 0)⁻¹ * (sp.us.getD i.val 0)⁻¹))) := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => by ring
  rw [hSum]; ring

/-- Tower of prefix-local `LinFunc` families built during the `stage4SolveU` descent from `j₀`. -/
structure LinTower {arity Q : Nat} {UserH F : Type} [FieldModel F]
    {pp : PublicParams arity UserH}
    {detProver : OracleComp NovaROSpec (Nat × Vector VestaFp arity × CompressedSNARK arity)}
    {hQ : OracleComp.IsQueryBoundP detProver (fun _ => True) Q}
    (cfg : BranchCfg F pp detProver hQ) (j₀ : Fin cfg.shape.numRoundsK) (cur : Nat) where
  Y : Stage4Idx cfg.shape.numRoundsK → Nat → List NovaROAns → Option (LinFunc F cfg.shape.numRoundsK)
  hZeroU : ∀ (idx : Fin cfg.shape.numRoundsK) b pref L,
    Y (.u idx) b pref = some L →
    L.cInv = 0 ∧ ∀ i : Fin cfg.shape.numRoundsK, idx.val < i.val → L.uL i = 0 ∧ L.uR i = 0
  hNzJ0 : ∀ (r : Stage4Idx cfg.shape.numRoundsK) b pref L,
    Y r b pref = some L → L.uL j₀ ≠ 0 ∨ L.uR j₀ ≠ 0
  hLinkU : ∀ (idx : Fin cfg.shape.numRoundsK), j₀.val < idx.val → idx.val < cur →
    ∀ b pref L, Y (.u idx) b pref = some L →
      ¬ proverFinishedBy detProver pref b ∧
      ∀ tail v, runView pp detProver (pref ++ tail) = some v →
        stage4Slot (cfg.getSp v.2.1) (.u idx) = b →
        let r_prev : Stage4Idx cfg.shape.numRoundsK := .u ⟨idx.val - 1, by omega⟩
        let b_prev := stage4Slot (cfg.getSp v.2.1) r_prev
        ∃ L_prev α β, Y r_prev b_prev (pref.take (b_prev + 1)) = some L_prev ∧
          L = L_prev.setU idx α β
  hLinkC : cur = cfg.shape.numRoundsK + 1 →
    ∀ b pref L, Y .c b pref = some L →
      ¬ proverFinishedBy detProver pref b ∧
      ∀ tail v, runView pp detProver (pref ++ tail) = some v →
        stage4Slot (cfg.getSp v.2.1) (.c : Stage4Idx cfg.shape.numRoundsK) = b →
        let r_prev : Stage4Idx cfg.shape.numRoundsK := .u ⟨cfg.shape.numRoundsK - 1, by have := cfg.hkPos; omega⟩
        let b_prev := stage4Slot (cfg.getSp v.2.1) r_prev
        ∃ L_prev γ, Y r_prev b_prev (pref.take (b_prev + 1)) = some L_prev ∧ L = L_prev.setC γ
  hNoneAbove : ∀ (r : Stage4Idx cfg.shape.numRoundsK),
    (match r with | .w => True | .u idx => cur ≤ idx.val | .c => cur ≤ cfg.shape.numRoundsK) →
    ∀ b pref, Y r b pref = none

/-- Base-level hit predicate for a `LinFunc` family `Y` (matching `stage4_linfunc_base_le`). -/
def linBasePred {arity Q : Nat} {UserH F : Type} [FieldModel F]
    {pp : PublicParams arity UserH}
    {detProver : OracleComp NovaROSpec (Nat × Vector VestaFp arity × CompressedSNARK arity)}
    {hQ : OracleComp.IsQueryBoundP detProver (fun _ => True) Q}
    (cfg : BranchCfg F pp detProver hQ) (j₀ : Fin cfg.shape.numRoundsK)
    (Y : Stage4Idx cfg.shape.numRoundsK → Nat → List NovaROAns → Option (LinFunc F cfg.shape.numRoundsK))
    (ω : List NovaROAns) (v0 : BoundaryRunView arity) : Prop :=
  let sp0 := cfg.getSp v0.2.1
  ∃ (r : Stage4Idx cfg.shape.numRoundsK) (L : LinFunc F cfg.shape.numRoundsK),
    r ≠ .w ∧
    (r = .u j₀ ∨ ¬ proverFinishedBy detProver (ω.take (stage4Slot sp0 r + 1)) (stage4Slot sp0 r)) ∧
    Y r (stage4Slot sp0 r) (ω.take (stage4Slot sp0 r + 1)) = some L ∧
    (match r with
     | .w => False
     | .u idx => L.uL idx ≠ 0 ∨ L.uR idx ≠ 0
     | .c => L.cInv ≠ 0 ∧ sp0.c ≠ 0) ∧
    evalLinFuncBase L sp0 = 0

lemma linTower_downward_u {arity Q : Nat} {UserH F : Type} [FieldModel F]
    {pp : PublicParams arity UserH}
    {detProver : OracleComp NovaROSpec (Nat × Vector VestaFp arity × CompressedSNARK arity)}
    {hQ : OracleComp.IsQueryBoundP detProver (fun _ => True) Q}
    {cfg : BranchCfg F pp detProver hQ} {j₀ : Fin cfg.shape.numRoundsK} {cur : Nat}
    (T : LinTower cfg j₀ cur)
    {ω : List NovaROAns} {v0 : BoundaryRunView arity}
    (hRun : runView pp detProver ω = some v0) :
    ∀ (idx : Fin cfg.shape.numRoundsK), j₀.val ≤ idx.val → idx.val < cur →
      ∀ (L : LinFunc F cfg.shape.numRoundsK),
        T.Y (.u idx) (stage4Slot (cfg.getSp v0.2.1) (.u idx))
          (ω.take (stage4Slot (cfg.getSp v0.2.1) (.u idx) + 1)) = some L →
        evalLinFuncBase L (cfg.getSp v0.2.1) = 0 →
        linBasePred cfg j₀ T.Y ω v0 := by
  intro idx
  obtain ⟨m, hm⟩ := idx
  induction m with
  | zero =>
      intro hjLe hCur L hY hEv
      simp only at hjLe
      have hjEq : j₀ = ⟨0, hm⟩ := Fin.ext (by simp only; omega)
      subst hjEq
      have hNz := T.hNzJ0 (.u ⟨0, hm⟩) _ _ L hY
      exact ⟨.u ⟨0, hm⟩, L, (fun h => by cases h), Or.inl rfl, hY, hNz, hEv⟩
  | succ m ih =>
      intro hjLe hCur L hY hEv
      simp only at hjLe hCur
      by_cases hNz : L.uL ⟨m + 1, hm⟩ ≠ 0 ∨ L.uR ⟨m + 1, hm⟩ ≠ 0
      · by_cases hEqJ : j₀.val = m + 1
        · have hjEq : j₀ = ⟨m + 1, hm⟩ := Fin.ext hEqJ
          exact ⟨.u ⟨m + 1, hm⟩, L, (fun h => by cases h), Or.inl (congrArg Stage4Idx.u hjEq.symm), hY, hNz, hEv⟩
        · have hLk := T.hLinkU ⟨m + 1, hm⟩ (by simp only; omega) hCur _ _ L hY
          exact ⟨.u ⟨m + 1, hm⟩, L, (fun h => by cases h), Or.inr hLk.1, hY, hNz, hEv⟩
      · have hEq0 : L.uL ⟨m + 1, hm⟩ = 0 ∧ L.uR ⟨m + 1, hm⟩ = 0 := by
          rw [not_or, not_ne_iff, not_ne_iff] at hNz; exact hNz
        have hLtJ : j₀.val < (⟨m + 1, hm⟩ : Fin cfg.shape.numRoundsK).val := by
          by_contra hGe
          have hjEq : j₀ = ⟨m + 1, hm⟩ := Fin.ext (by simp only at hGe ⊢; omega)
          have hNz0 := T.hNzJ0 (.u ⟨m + 1, hm⟩) _ _ L hY
          rw [hjEq] at hNz0
          exact (not_or.mpr ⟨not_not.mpr hEq0.1, not_not.mpr hEq0.2⟩) hNz0
        have hLk := T.hLinkU ⟨m + 1, hm⟩ hLtJ hCur _ _ L hY
        have hRun' : runView pp detProver
            (ω.take (stage4Slot (cfg.getSp v0.2.1) (.u ⟨m + 1, hm⟩) + 1) ++
             ω.drop (stage4Slot (cfg.getSp v0.2.1) (.u ⟨m + 1, hm⟩) + 1)) = some v0 := by
          rw [List.take_append_drop]; exact hRun
        obtain ⟨L_prev, α, β, hYp, hSet⟩ := hLk.2 _ v0 hRun' rfl
        have hSlLt := stage4Slot_strict_mono cfg hRun
          (r₁ := (.u ⟨m, by omega⟩ : Stage4Idx cfg.shape.numRoundsK)) (r₂ := .u ⟨m + 1, hm⟩) (by simp [Stage4Idx.rank])
        have hTk : (ω.take (stage4Slot (cfg.getSp v0.2.1) (.u ⟨m + 1, hm⟩) + 1)).take
            (stage4Slot (cfg.getSp v0.2.1) (.u ⟨m, by omega⟩ : Stage4Idx cfg.shape.numRoundsK) + 1) =
            ω.take (stage4Slot (cfg.getSp v0.2.1) (.u ⟨m, by omega⟩ : Stage4Idx cfg.shape.numRoundsK) + 1) := by
          rw [List.take_take, Nat.min_eq_left (by omega)]
        simp only [Nat.add_sub_cancel] at hYp
        rw [hTk] at hYp
        have hZp := (T.hZeroU ⟨m, by omega⟩ _ _ L_prev hYp).2 ⟨m + 1, hm⟩ (by simp)
        have hα : α = 0 := by
          have := congrArg (fun f : LinFunc F cfg.shape.numRoundsK => f.uL ⟨m + 1, hm⟩) hSet
          simpa [LinFunc.setU, hEq0.1] using this.symm
        have hβ : β = 0 := by
          have := congrArg (fun f : LinFunc F cfg.shape.numRoundsK => f.uR ⟨m + 1, hm⟩) hSet
          simpa [LinFunc.setU, hEq0.2] using this.symm
        have hLEq : L = L_prev := by rw [hSet]; exact linFunc_setU_eq_self L_prev ⟨m + 1, hm⟩ α β hZp.1 hZp.2 hα hβ
        rw [hLEq] at hEv
        exact ih (by omega) (by simp only at hLtJ ⊢; omega) (by simp only; omega) L_prev hYp hEv

lemma linTower_downward_c {arity Q : Nat} {UserH F : Type} [FieldModel F]
    {pp : PublicParams arity UserH}
    {detProver : OracleComp NovaROSpec (Nat × Vector VestaFp arity × CompressedSNARK arity)}
    {hQ : OracleComp.IsQueryBoundP detProver (fun _ => True) Q}
    {cfg : BranchCfg F pp detProver hQ} {j₀ : Fin cfg.shape.numRoundsK}
    (T : LinTower cfg j₀ (cfg.shape.numRoundsK + 1))
    {ω : List NovaROAns} {v0 : BoundaryRunView arity}
    (hRun : runView pp detProver ω = some v0)
    (L : LinFunc F cfg.shape.numRoundsK)
    (hY : T.Y .c (stage4Slot (cfg.getSp v0.2.1) (.c : Stage4Idx cfg.shape.numRoundsK))
      (ω.take (stage4Slot (cfg.getSp v0.2.1) (.c : Stage4Idx cfg.shape.numRoundsK) + 1)) = some L)
    (hcNe : (cfg.getSp v0.2.1).c ≠ 0)
    (hEv : evalLinFuncBase L (cfg.getSp v0.2.1) = 0) :
    linBasePred cfg j₀ T.Y ω v0 := by
  by_cases hC : L.cInv ≠ 0
  · have hLk := T.hLinkC rfl _ _ L hY
    exact ⟨.c, L, (fun h => by cases h), Or.inr hLk.1, hY, ⟨hC, hcNe⟩, hEv⟩
  · have hC0 : L.cInv = 0 := not_ne_iff.mp hC
    have hLk := T.hLinkC rfl _ _ L hY
    have hRun' : runView pp detProver
        (ω.take (stage4Slot (cfg.getSp v0.2.1) (.c : Stage4Idx cfg.shape.numRoundsK) + 1) ++
         ω.drop (stage4Slot (cfg.getSp v0.2.1) (.c : Stage4Idx cfg.shape.numRoundsK) + 1)) = some v0 := by
      rw [List.take_append_drop]; exact hRun
    obtain ⟨L_prev, γ, hYp, hSet⟩ := hLk.2 _ v0 hRun' rfl
    have hkPos := cfg.hkPos
    have hSlLt := stage4Slot_strict_mono cfg hRun
      (r₁ := (.u ⟨cfg.shape.numRoundsK - 1, by omega⟩ : Stage4Idx cfg.shape.numRoundsK))
      (r₂ := .c) (by simp [Stage4Idx.rank]; omega)
    have hTk : (ω.take (stage4Slot (cfg.getSp v0.2.1) (.c : Stage4Idx cfg.shape.numRoundsK) + 1)).take
        (stage4Slot (cfg.getSp v0.2.1) (.u ⟨cfg.shape.numRoundsK - 1, by omega⟩ : Stage4Idx cfg.shape.numRoundsK) + 1) =
        ω.take (stage4Slot (cfg.getSp v0.2.1) (.u ⟨cfg.shape.numRoundsK - 1, by omega⟩ : Stage4Idx cfg.shape.numRoundsK) + 1) := by
      rw [List.take_take, Nat.min_eq_left (by omega)]
    rw [hTk] at hYp
    have hZp := (T.hZeroU ⟨cfg.shape.numRoundsK - 1, by omega⟩ _ _ L_prev hYp).1
    have hγ : γ = 0 := by
      have := congrArg LinFunc.cInv hSet
      simpa [LinFunc.setC, hC0] using this.symm
    have hLEq : L = L_prev := by rw [hSet]; exact linFunc_setC_eq_self L_prev γ hZp hγ
    rw [hLEq] at hEv
    exact linTower_downward_u T hRun ⟨cfg.shape.numRoundsK - 1, by omega⟩ (by have := j₀.isLt; simp only; omega) (by simp only; omega) L_prev hYp hEv

/-- Active term of the `stage4SolveU` telescoping descent at level `cur` (`j₀.val + 1 ≤ cur ≤ k`). -/
noncomputable def linActiveTerm {arity Q : Nat} {UserH F : Type} [FieldModel F]
    {pp : PublicParams arity UserH}
    {detProver : OracleComp NovaROSpec (Nat × Vector VestaFp arity × CompressedSNARK arity)}
    {hQ : OracleComp.IsQueryBoundP detProver (fun _ => True) Q}
    (cfg : BranchCfg F pp detProver hQ) (B : Nat) (j₀ : Fin cfg.shape.numRoundsK)
    (cur : Nat) (hJ : j₀.val + 1 ≤ cur) (hCur : cur ≤ cfg.shape.numRoundsK)
    (Y : Stage4Idx cfg.shape.numRoundsK → Nat → List NovaROAns → Option (LinFunc F cfg.shape.numRoundsK))
    (ω : List NovaROAns) : ℝ≥0∞ :=
  let N_max := Q + boundaryVerQueryBound pp
  let k := cfg.shape.numRoundsK
  let r_prev : Stage4Idx k := .u ⟨cur - 1, by omega⟩
  match runView pp detProver ω with
  | none => 0
  | some v0 =>
      let sp0 := cfg.getSp v0.2.1
      let b_prev := stage4Slot sp0 r_prev
      letI : Decidable (cur = j₀.val + 1 ∨ ¬ proverFinishedBy detProver (ω.take (b_prev + 1)) b_prev) :=
        Classical.propDecidable _
      if cur = j₀.val + 1 ∨ ¬ proverFinishedBy detProver (ω.take (b_prev + 1)) b_prev then
        match Y r_prev b_prev (ω.take (b_prev + 1)) with
        | none => 0
        | some L =>
            Pr{let x ← (evalPureRew pp detProver N_max
              (stage4SolveU pp.shapePrimary pp.shapeSecondary k cfg.getSp cfg.getZ12 cfg.getWUEU B (k - cur) v0))}[
              (match x.1 with | some o => evalLinFunc L o == 0 | none => false) = true]
      else 0

/-- Exited term of the `stage4SolveU` telescoping descent at level `cur`. -/
noncomputable def linExitedTerm {arity Q : Nat} {UserH F : Type} [FieldModel F]
    {pp : PublicParams arity UserH}
    {detProver : OracleComp NovaROSpec (Nat × Vector VestaFp arity × CompressedSNARK arity)}
    {hQ : OracleComp.IsQueryBoundP detProver (fun _ => True) Q}
    (cfg : BranchCfg F pp detProver hQ) (j₀ : Fin cfg.shape.numRoundsK)
    (cur : Nat) (hJ : j₀.val + 1 ≤ cur) (hCur : cur ≤ cfg.shape.numRoundsK + 1)
    (Y : Stage4Idx cfg.shape.numRoundsK → Nat → List NovaROAns → Option (LinFunc F cfg.shape.numRoundsK))
    (ω : List NovaROAns) : ℝ≥0∞ :=
  let k := cfg.shape.numRoundsK
  if cur = j₀.val + 1 then 0
  else
    match runView pp detProver ω with
    | none => 0
    | some v0 =>
        let r_cut : Stage4Idx k := if h : cur = k + 1 then .c else .u ⟨cur - 1, by omega⟩
        let b_cut := stage4Slot (cfg.getSp v0.2.1) r_cut
        letI : Decidable (proverFinishedBy detProver (ω.take (b_cut + 1)) b_cut ∧ linBasePred cfg j₀ Y ω v0) :=
          Classical.propDecidable _
        if proverFinishedBy detProver (ω.take (b_cut + 1)) b_cut ∧ linBasePred cfg j₀ Y ω v0 then 1 else 0

/-- One telescoping descent step `cur → cur + 1` for `cur < k` (eliminating `u_cur` via `ack_firstSuccess_sup_le`). -/
lemma linTower_step_u {arity Q : Nat} {UserH F : Type} [FieldModel F]
    {pp : PublicParams arity UserH}
    {detProver : OracleComp NovaROSpec (Nat × Vector VestaFp arity × CompressedSNARK arity)}
    {hQ : OracleComp.IsQueryBoundP detProver (fun _ => True) Q}
    (cfg : BranchCfg F pp detProver hQ) (B : Nat) (j₀ : Fin cfg.shape.numRoundsK)
    (cur : Nat) (hJ : j₀.val + 1 ≤ cur) (hCur : cur < cfg.shape.numRoundsK)
    (T : LinTower cfg j₀ cur) :
    let N_max := Q + boundaryVerQueryBound pp
    let : MeasurableSpace (List NovaROAns) := ⊤
    ∃ T' : LinTower cfg j₀ (cur + 1),
      (∫⁻ ω : List NovaROAns, linExitedTerm cfg j₀ cur hJ (by omega) T.Y ω ∂𝒟[sampleTape NovaROAns N_max]) +
      (∫⁻ ω : List NovaROAns, linActiveTerm cfg B j₀ cur hJ (le_of_lt hCur) T.Y ω ∂𝒟[sampleTape NovaROAns N_max]) ≤
      (∫⁻ ω : List NovaROAns, linExitedTerm cfg j₀ (cur + 1) (by omega) (by omega) T'.Y ω ∂𝒟[sampleTape NovaROAns N_max]) +
      (∫⁻ ω : List NovaROAns, linActiveTerm cfg B j₀ (cur + 1) (by omega) (Nat.succ_le_of_lt hCur) T'.Y ω ∂𝒟[sampleTape NovaROAns N_max]) := by
  classical
  dsimp only
  let N_max := Q + boundaryVerQueryBound pp
  let k := cfg.shape.numRoundsK
  have hQG := detCompressedSNARKROMGame_isQueryBoundP pp detProver hQ
  let : MeasurableSpace (List NovaROAns) := ⊤
  let : MeasurableSpace (Option (LinFunc F k)) := ⊤
  let r_cur : Fin k := ⟨cur, hCur⟩
  let r_prev : Fin k := ⟨cur - 1, by omega⟩
  let rem : Nat := k - 1 - cur
  have hRemEq : k - cur = rem + 1 := by omega
  have hJIdx : k - 1 - rem = cur := by omega
  let slotOf : BoundaryRunView arity → Nat := fun v => (cfg.getSp v.2.1).uSlots.getD cur 0
  let ok : Nat → BoundaryRunView arity → Bool := fun b v =>
    decide (cur < (cfg.getSp v.2.1).uSlots.length) && ((cfg.getSp v.2.1).uSlots.getD cur 0 == b)
  let cont : BoundaryRunView arity → BoundaryRewindM arity (Option (Stage4LinOut F (2 ^ k) k)) :=
    stage4SolveU pp.shapePrimary pp.shapeSecondary k cfg.getSp cfg.getZ12 cfg.getWUEU B rem
  let outerDist : BoundaryRunView arity → ProbComp (Option (LinFunc F k)) := fun v0 =>
    let sp0 := cfg.getSp v0.2.1
    let b_prev := sp0.uSlots.getD (cur - 1) 0
    let b_next := sp0.uSlots.getD cur 0
    if ¬ proverFinishedBy detProver (v0.2.2.2.take (b_next + 1)) b_next ∧ b_prev < b_next ∧ b_next < v0.2.2.2.length then
      match T.Y (.u r_prev) b_prev (v0.2.2.2.take (b_prev + 1)) with
      | none => pure none
      | some L =>
          evalPureRew pp detProver N_max (cont v0) >>= fun x0 =>
            match x0.1 with
            | none => pure none
            | some o0 =>
                evalPureRew pp detProver N_max
                  (VCVio.Algorithms.FirstSuccess.run
                    (stage4RerunAt pp.shapePrimary pp.shapeSecondary (v0.2.2.2.take (b_next + 1))
                      (ok b_next) cont) B) >>= fun x1 =>
                  match x1.1 with
                  | none => pure none
                  | some o1 =>
                      let x0v := o0.uL.getD cur 0; let y0v := o0.uR.getD cur 0
                      let x1v := o1.uL.getD cur 0; let y1v := o1.uR.getD cur 0
                      let d01 := x0v * y1v - x1v * y0v
                      if d01 == 0 then pure none
                      else
                        let v0v := evalLinFunc L o0; let v1v := evalLinFunc L o1
                        let α := (y0v * v1v - y1v * v0v) * d01⁻¹
                        let β := (x1v * v0v - x0v * v1v) * d01⁻¹
                        pure (some (L.setU r_cur α β))
    else pure none
  let valid : Nat → List NovaROAns → LinFunc F k → Prop := fun b pref L' =>
    ¬ proverFinishedBy detProver pref b ∧
    (L'.cInv = 0 ∧ ∀ i : Fin k, cur < i.val → L'.uL i = 0 ∧ L'.uR i = 0) ∧
    (L'.uL j₀ ≠ 0 ∨ L'.uR j₀ ≠ 0) ∧
    ∀ tail v, runView pp detProver (pref ++ tail) = some v →
      stage4Slot (cfg.getSp v.2.1) (.u r_cur) = b →
      let b_prev := stage4Slot (cfg.getSp v.2.1) (.u r_prev)
      ∃ L_prev α β, T.Y (.u r_prev) b_prev (pref.take (b_prev + 1)) = some L_prev ∧ L' = L_prev.setU r_cur α β
  let bad : LinFunc F k → Stage4LinOut F (2 ^ k) k → Bool := fun L o => evalLinFunc L o == 0
  have hOuterLe : ∀ v0, ok (slotOf v0) v0 = true →
      Pr{let y ← outerDist v0}[y.isSome] ≤ Pr{let x ← evalPureRew pp detProver N_max (cont v0)}[x.1.isSome] := by
    intro v0 _
    dsimp only [outerDist]
    split_ifs
    · cases T.Y (.u r_prev) ((cfg.getSp v0.2.1).uSlots.getD (cur - 1) 0)
        (v0.2.2.2.take ((cfg.getSp v0.2.1).uSlots.getD (cur - 1) 0 + 1)) with
      | none => simp
      | some L => exact prEvent_bind_option_isSome_le _ _ (fun _ => rfl)
    · simp
  obtain ⟨yStar, hyValid, hSup⟩ := ack_firstSuccess_sup_le hQG slotOf ok
    (fun b v h => (by simpa [ok, slotOf, Bool.and_eq_true] using h : _ ∧ _).2)
    cont outerDist hOuterLe valid bad B
  let Y' : Stage4Idx k → Nat → List NovaROAns → Option (LinFunc F k) :=
    Function.update T.Y (.u r_cur) yStar
  have hY'Ne : ∀ r : Stage4Idx k, r ≠ .u r_cur → Y' r = T.Y r := fun r hr => Function.update_of_ne hr _ _
  have hY'At : Y' (.u r_cur) = yStar := Function.update_self (.u r_cur) yStar T.Y
  have hBaseMono : ∀ ω v0, linBasePred cfg j₀ T.Y ω v0 → linBasePred cfg j₀ Y' ω v0 := by
    intro ω v0 ⟨r, L, hrNe, hC, hY, hNz, hEv⟩
    have hNeCur : r ≠ .u r_cur := by
      intro hEq; subst hEq
      rw [T.hNoneAbove (.u r_cur) le_rfl] at hY; cases hY
    exact ⟨r, L, hrNe, hC, by rw [hY'Ne r hNeCur]; exact hY, hNz, hEv⟩
  let hT' : LinTower cfg j₀ (cur + 1) := {
    Y := Y'
    hZeroU := fun idx b pref L hY => by
      by_cases hEq : idx = r_cur
      · subst hEq; rw [hY'At] at hY; exact (hyValid b pref L hY).2.1
      · rw [hY'Ne (.u idx) (fun h => hEq (Stage4Idx.u.inj h))] at hY
        exact T.hZeroU idx b pref L hY
    hNzJ0 := fun r b pref L hY => by
      by_cases hEq : r = .u r_cur
      · subst hEq; rw [hY'At] at hY; exact (hyValid b pref L hY).2.2.1
      · rw [hY'Ne r hEq] at hY; exact T.hNzJ0 r b pref L hY
    hLinkU := fun idx hjLt hIdxLt b pref L hY => by
      by_cases hEq : idx = r_cur
      · subst hEq; rw [hY'At] at hY
        have hv := hyValid b pref L hY
        refine ⟨hv.1, fun tail v hRV hSl => ?_⟩
        obtain ⟨L_prev, α, β, hYp, hSet⟩ := hv.2.2.2 tail v hRV hSl
        have hNeR : (Stage4Idx.u r_prev : Stage4Idx k) ≠ .u r_cur := by
          intro h; have := congrArg Fin.val (Stage4Idx.u.inj h); dsimp only [r_prev, r_cur] at this; omega
        exact ⟨L_prev, α, β, by rw [hY'Ne (.u r_prev) hNeR]; exact hYp, hSet⟩
      · have hLtCur : idx.val < cur := by
          have := Fin.val_ne_of_ne hEq; dsimp only [r_cur] at this; omega
        rw [hY'Ne (.u idx) (fun h => hEq (Stage4Idx.u.inj h))] at hY
        have hLk := T.hLinkU idx hjLt hLtCur b pref L hY
        refine ⟨hLk.1, fun tail v hRV hSl => ?_⟩
        obtain ⟨L_prev, α, β, hYp, hSet⟩ := hLk.2 tail v hRV hSl
        have hNeR : (Stage4Idx.u ⟨idx.val - 1, by omega⟩ : Stage4Idx k) ≠ .u r_cur := by
          intro h; have := congrArg Fin.val (Stage4Idx.u.inj h); dsimp only [r_cur] at this; omega
        exact ⟨L_prev, α, β, by rw [hY'Ne _ hNeR]; exact hYp, hSet⟩
    hLinkC := fun hEq => by omega
    hNoneAbove := fun r hr b pref => by
      have hNeCur : r ≠ .u r_cur := by
        intro hEq; subst hEq; dsimp only [r_cur] at hr; omega
      rw [hY'Ne r hNeCur]
      refine T.hNoneAbove r ?_ b pref
      cases r with
      | w => trivial
      | u idx => dsimp only at hr ⊢; omega
      | c => dsimp only at hr ⊢; omega
  }
  refine ⟨hT', ?_⟩
  -- Split `linActiveTerm` into `qp ≤ b_next` (exiting into `linExitedTerm`) vs `b_next < qp` (handled by `hSup`):
  let activeLt : List NovaROAns → ℝ≥0∞ := fun ω =>
    match runView pp detProver ω with
    | none => 0
    | some v0 =>
        if ok (slotOf v0) v0 = true ∧ slotOf v0 < v0.2.2.2.length then
          ∫⁻ y : Option (LinFunc F k),
            (match y with
             | none => 0
             | some yv =>
                 letI : Decidable (valid (slotOf v0) (v0.2.2.2.take (slotOf v0 + 1)) yv) :=
                   Classical.propDecidable _
                 if valid (slotOf v0) (v0.2.2.2.take (slotOf v0 + 1)) yv then
                   Pr{let x ← (evalPureRew pp detProver N_max
                     (VCVio.Algorithms.FirstSuccess.run
                       (stage4RerunAt pp.shapePrimary pp.shapeSecondary
                         (v0.2.2.2.take (slotOf v0 + 1)) (ok (slotOf v0)) cont) B))}[
                     (match x.1 with | some a => bad yv a | none => false) = true]
                 else 0)
            ∂𝒟[outerDist v0]
        else 0
  have hPtMain : ∀ ω ∈ support (sampleTape NovaROAns N_max),
      linExitedTerm cfg j₀ cur hJ (by omega) T.Y ω +
      linActiveTerm cfg B j₀ cur hJ (le_of_lt hCur) T.Y ω ≤
      linExitedTerm cfg j₀ (cur + 1) (by omega) (by omega) Y' ω + activeLt ω := by
    intro ω hω
    have hLen : ω.length = N_max := sampleTape_length NovaROAns N_max hω
    cases hRV : runView pp detProver ω with
    | none => simp [linExitedTerm, linActiveTerm, activeLt, hRV]
    | some v0 =>
        have hSz := stage4_view_sizes_nonZero cfg hRV
        have hTake := runView_ans_take_eq pp detProver hQG hLen hRV
        have hPrevLtNext := stage4Slot_strict_mono cfg hRV (r₁ := .u r_prev) (r₂ := .u r_cur)
          (by simp [Stage4Idx.rank, r_prev, r_cur]; omega)
        have hNextLtAns := stage4Slot_lt_ans_len cfg hRV (.u r_cur)
        dsimp only [stage4Slot] at hPrevLtNext hNextLtAns
        have hNextLt : slotOf v0 < v0.2.2.2.length := Nat.lt_of_succ_lt hNextLtAns
        have hPrevLt : (cfg.getSp v0.2.1).uSlots.getD (cur - 1) 0 < slotOf v0 := hPrevLtNext
        have hTkNext : v0.2.2.2.take (slotOf v0 + 1) = ω.take (slotOf v0 + 1) :=
          hTake.2 (slotOf v0 + 1) (by omega)
        have hTkPrev : v0.2.2.2.take ((cfg.getSp v0.2.1).uSlots.getD (cur - 1) 0 + 1) =
            ω.take ((cfg.getSp v0.2.1).uSlots.getD (cur - 1) 0 + 1) :=
          hTake.2 _ (by omega)
        by_cases hFinNext : proverFinishedBy detProver (ω.take (slotOf v0 + 1)) (slotOf v0)
        · -- Case 1: `qp ≤ b_next`: both `linExitedTerm` and `linActiveTerm` enter `linExitedTerm` at `cur + 1`!
          have hExLe : linExitedTerm cfg j₀ cur hJ (by omega) T.Y ω +
              linActiveTerm cfg B j₀ cur hJ (le_of_lt hCur) T.Y ω ≤
              linExitedTerm cfg j₀ (cur + 1) (by omega) (by omega) Y' ω := by
            by_cases hOldCut : cur ≠ j₀.val + 1 ∧
                proverFinishedBy detProver (ω.take ((cfg.getSp v0.2.1).uSlots.getD (cur - 1) 0 + 1))
                  ((cfg.getSp v0.2.1).uSlots.getD (cur - 1) 0)
            · -- Already exited before `cur`: `linActiveTerm = 0`, `linExitedTerm` carries forward!
              have hAct0 : linActiveTerm cfg B j₀ cur hJ (le_of_lt hCur) T.Y ω = 0 := by
                dsimp only [linActiveTerm]; rw [hRV]; dsimp only [stage4Slot, r_prev]
                simp only [hOldCut.1, hOldCut.2, not_true_eq_false, or_self, ↓reduceIte]
              rw [hAct0, add_zero]
              dsimp only [linExitedTerm]
              simp only [hOldCut.1, show ¬ cur + 1 = j₀.val + 1 by omega, ↓reduceIte, hRV,
                show ¬ cur = cfg.shape.numRoundsK + 1 by omega,
                show ¬ cur + 1 = cfg.shape.numRoundsK + 1 by omega, ↓reduceDIte, Nat.add_sub_cancel]
              split_ifs with h1 h2
              · exact le_rfl
              · exact absurd ⟨hFinNext, hBaseMono ω v0 h1.2⟩ h2
              · exact bot_le
              · exact le_rfl
            · -- Not yet exited before `cur`: `linExitedTerm = 0`, `linActiveTerm` exits via `evalLinFunc_eq_base_of_ge_qp`!
              have hEx0 : linExitedTerm cfg j₀ cur hJ (by omega) T.Y ω = 0 := by
                dsimp only [linExitedTerm]
                by_cases hC1 : cur = j₀.val + 1
                · simp only [hC1, ↓reduceIte]
                · simp only [hC1, ↓reduceIte, hRV, show ¬ cur = cfg.shape.numRoundsK + 1 by omega, ↓reduceDIte]
                  have hNotFinPrev : ¬ proverFinishedBy detProver
                      (ω.take ((cfg.getSp v0.2.1).uSlots.getD (cur - 1) 0 + 1))
                      ((cfg.getSp v0.2.1).uSlots.getD (cur - 1) 0) :=
                    fun h => hOldCut ⟨hC1, h⟩
                  split_ifs with h
                  · exact absurd h.1 hNotFinPrev
                  · rfl
              rw [hEx0, zero_add]
              dsimp only [linActiveTerm, linExitedTerm]
              simp only [show ¬ cur + 1 = j₀.val + 1 by omega, ↓reduceIte, hRV,
                show ¬ cur + 1 = cfg.shape.numRoundsK + 1 by omega, ↓reduceDIte, Nat.add_sub_cancel]
              split_ifs with hCond hEx1
              · cases hY : T.Y (.u r_prev) (stage4Slot (cfg.getSp v0.2.1) (.u r_prev))
                    (ω.take (stage4Slot (cfg.getSp v0.2.1) (.u r_prev) + 1)) with
                | none => exact bot_le
                | some L => exact prEvent_le_one _
              · cases hY : T.Y (.u r_prev) (stage4Slot (cfg.getSp v0.2.1) (.u r_prev))
                    (ω.take (stage4Slot (cfg.getSp v0.2.1) (.u r_prev) + 1)) with
                | none => exact le_rfl
                | some L =>
                    dsimp only
                    -- Show `Pr[...] = 0` because any output in support gives `evalLinFuncBase L sp0 = 0`, contradicting `hEx1`!
                    let _ : MeasurableSpace (Option (Stage4LinOut F (2 ^ k) k) × Nat) := ⊤
                    rw [prEvent_eq_evalDist_of_discrete]
                    refine le_of_eq (MeasureTheory.measure_mono_null
                      (t := (support (evalPureRew pp detProver N_max
                        (stage4SolveU pp.shapePrimary pp.shapeSecondary k cfg.getSp cfg.getZ12 cfg.getWUEU B (k - cur) v0)))ᶜ)
                      ?_ ?_)
                    · intro x hx hSupp
                      rw [Set.mem_ofPred_eq] at hx
                      cases hx1 : x.1 with
                      | none => rw [hx1] at hx; cases hx
                      | some o =>
                          rw [hx1] at hx
                          have hEv0 : evalLinFunc L o = 0 := by simpa using hx
                          have hZ := T.hZeroU r_prev _ _ L hY
                          have hBase0 := evalLinFunc_eq_base_of_ge_qp cfg B (rem := k - cur) (by omega)
                            hLen hRV hFinNext (by
                              dsimp only [slotOf]
                              simp only [show ¬ k - cur = 0 by omega, ↓reduceIte,
                                show cfg.shape.numRoundsK - (k - cur) = cur by omega]
                              exact le_rfl)
                            hSupp hx1 L (fun i hi => hZ.2 i (by dsimp only [r_prev]; omega)) hZ.1
                          rw [hEv0] at hBase0
                          exact hEx1 ⟨hFinNext, hBaseMono ω v0
                            (linTower_downward_u T hRV r_prev (by dsimp only [r_prev]; omega) (by dsimp only [r_prev]; omega) L hY hBase0.symm)⟩
                    · have hAe := evalDist.ae_of_forall_mem_support
                        (evalPureRew pp detProver N_max
                          (stage4SolveU pp.shapePrimary pp.shapeSecondary k cfg.getSp cfg.getZ12 cfg.getWUEU B (k - cur) v0))
                        (fun x => x ∈ support _) MeasurableSet.of_discrete (fun _ h => h)
                      rwa [MeasureTheory.ae_iff] at hAe
              · exact bot_le
              · exact le_rfl
          exact le_trans hExLe le_self_add
        · -- Case 2: `b_next < qp`: `linExitedTerm` is 0 on both sides, and `linActiveTerm ≤ activeLt`!
          have hNotFinPrev : ¬ proverFinishedBy detProver
              (ω.take ((cfg.getSp v0.2.1).uSlots.getD (cur - 1) 0 + 1))
              ((cfg.getSp v0.2.1).uSlots.getD (cur - 1) 0) := by
            intro h
            have h1 := (proverFinishedBy_take_iff detProver).mp h
            exact hFinNext ((proverFinishedBy_take_iff detProver).mpr (le_trans h1 (le_of_lt hPrevLt)))
          have hEx0 : linExitedTerm cfg j₀ cur hJ (by omega) T.Y ω = 0 := by
            dsimp only [linExitedTerm]
            by_cases hC1 : cur = j₀.val + 1
            · simp only [hC1, ↓reduceIte]
            · simp only [hC1, ↓reduceIte, hRV, show ¬ cur = cfg.shape.numRoundsK + 1 by omega, ↓reduceDIte]
              split_ifs with h
              · exact absurd h.1 hNotFinPrev
              · rfl
          rw [hEx0, zero_add]
          refine le_trans ?_ le_add_self
          dsimp only [linActiveTerm, activeLt]
          rw [hRV]; dsimp only [stage4Slot, r_prev]
          have hOk0 : ok (slotOf v0) v0 = true := by simp [ok, slotOf, hSz.1, hCur]
          simp only [hNotFinPrev, not_false_eq_true, or_true, hOk0, hNextLt, and_self, ↓reduceIte]
          cases hY : T.Y (.u r_prev) ((cfg.getSp v0.2.1).uSlots.getD (cur - 1) 0)
              (ω.take ((cfg.getSp v0.2.1).uSlots.getD (cur - 1) 0 + 1)) with
          | none => exact bot_le
          | some L =>
              dsimp only
              let _ : MeasurableSpace (Option (Stage4LinOut F (2 ^ k) k) × Nat) := ⊤
              have hGuard : ¬ proverFinishedBy detProver (v0.2.2.2.take (slotOf v0 + 1)) (slotOf v0) ∧
                  (cfg.getSp v0.2.1).uSlots.getD (cur - 1) 0 < slotOf v0 ∧ slotOf v0 < v0.2.2.2.length :=
                ⟨by rw [hTkNext]; exact hFinNext, hPrevLt, hNextLt⟩
              have hOuterEq : outerDist v0 =
                  (evalPureRew pp detProver N_max (cont v0) >>= fun x0 =>
                    match x0.1 with
                    | none => pure none
                    | some o0 =>
                        evalPureRew pp detProver N_max
                          (VCVio.Algorithms.FirstSuccess.run
                            (stage4RerunAt pp.shapePrimary pp.shapeSecondary (v0.2.2.2.take (slotOf v0 + 1))
                              (ok (slotOf v0)) cont) B) >>= fun x1 =>
                          match x1.1 with
                          | none => pure none
                          | some o1 =>
                              let x0v := o0.uL.getD cur 0; let y0v := o0.uR.getD cur 0
                              let x1v := o1.uL.getD cur 0; let y1v := o1.uR.getD cur 0
                              let d01 := x0v * y1v - x1v * y0v
                              if d01 == 0 then pure none
                              else
                                let v0v := evalLinFunc L o0; let v1v := evalLinFunc L o1
                                let α := (y0v * v1v - y1v * v0v) * d01⁻¹
                                let β := (x1v * v0v - x0v * v1v) * d01⁻¹
                                pure (some (L.setU r_cur α β))) := by
                dsimp only [outerDist, slotOf]
                rw [ite_eq_left_of_eq_true _ _ (eq_true hGuard), hTkPrev, hY]
              rw [hOuterEq, lintegral_evalDist_bind_of_discrete _ _ Measurable.of_discrete]
              -- Unfold `stage4SolveU ... (rem + 1) v0` on LHS:
              have hUnf : stage4SolveU pp.shapePrimary pp.shapeSecondary k cfg.getSp cfg.getZ12 cfg.getWUEU B (k - cur) v0 =
                  (do
                    match ← cont v0 with
                    | none => pure none
                    | some o0 =>
                        let trial := stage4RerunAt pp.shapePrimary pp.shapeSecondary
                          (v0.2.2.2.take (slotOf v0 + 1)) (ok (slotOf v0)) cont
                        match ← VCVio.Algorithms.FirstSuccess.run trial B with
                        | none => pure none
                        | some o1 =>
                            let x0 := o0.uL.getD cur 0; let y0 := o0.uR.getD cur 0
                            let x1 := o1.uL.getD cur 0; let y1 := o1.uR.getD cur 0
                            let det01 := x0 * y1 - x1 * y0
                            if det01 == 0 then pure none
                            else
                              match ← VCVio.Algorithms.FirstSuccess.run trial B with
                              | none => pure none
                              | some o2 =>
                                  let x2 := o2.uL.getD cur 0; let y2 := o2.uR.getD cur 0
                                  let det12 := x1 * y2 - x2 * y1
                                  let det20 := x2 * y0 - x0 * y2
                                  let det := det12 + det20 + det01
                                  if det == 0 then pure none
                                  else
                                    let invDet := det⁻¹
                                    let m0 := det12 * invDet
                                    let m1 := det20 * invDet
                                    let m2 := det01 * invDet
                                    pure (some (stage4LinComb3Out (2 ^ k) k m0 o0 m1 o1 m2 o2))) := by
                rw [hRemEq]; dsimp only [stage4SolveU]
                have hCond : (!(rem < k && (k - 1 - rem) < (cfg.getSp v0.2.1).uSlots.length &&
                    (cfg.getSp v0.2.1).uSlots.getD (k - 1 - rem) 0 < v0.2.2.2.length)) = false := by
                  simp only [Bool.not_eq_false', Bool.and_eq_true, decide_eq_true_eq]
                  refine ⟨⟨by omega, by rw [hJIdx, hSz.1]; exact hCur⟩, by rw [hJIdx]; exact hNextLt⟩
                rw [hCond]
                simp only [Bool.false_eq_true, ↓reduceIte, hJIdx]
                rfl
              rw [hUnf, evalPureRew_bind, prEvent_bind_eq_lintegral_of_discrete]
              refine MeasureTheory.lintegral_mono fun x0 => ?_
              cases hx0 : x0.1 with
              | none =>
                  dsimp only
                  rw [evalPureRew_pure, prEvent_map_eq]
                  simp
              | some o0 =>
                  dsimp only
                  rw [prEvent_map_eq, evalPureRew_bind, prEvent_bind_eq_lintegral_of_discrete,
                    lintegral_evalDist_bind_of_discrete _ _ Measurable.of_discrete]
                  refine MeasureTheory.lintegral_mono fun x1 => ?_
                  cases hx1 : x1.1 with
                  | none =>
                      dsimp only
                      rw [evalPureRew_pure, prEvent_map_eq]
                      simp
                  | some o1 =>
                      dsimp only
                      set x0v := o0.uL.getD cur 0; set y0v := o0.uR.getD cur 0
                      set x1v := o1.uL.getD cur 0; set y1v := o1.uR.getD cur 0
                      set d01 := x0v * y1v - x1v * y0v
                      by_cases hd01 : d01 == 0
                      · simp only [hd01, ↓reduceIte, prEvent_map_eq, evalPureRew_pure, evalDist_pure]
                        simp
                      · simp only [hd01, Bool.false_eq_true, ↓reduceIte, evalDist_pure,
                          MeasureTheory.lintegral_dirac' _ Measurable.of_discrete]
                        set v0v := evalLinFunc L o0; set v1v := evalLinFunc L o1
                        set α := (y0v * v1v - y1v * v0v) * d01⁻¹
                        set β := (x1v * v0v - x0v * v1v) * d01⁻¹
                        have hValL' : valid (slotOf v0) (v0.2.2.2.take (slotOf v0 + 1)) (L.setU r_cur α β) := by
                          have hZL := T.hZeroU r_prev _ _ L hY
                          have hNz0 := T.hNzJ0 (.u r_prev) _ _ L hY
                          refine ⟨hGuard.1, ⟨hZL.1, fun i hi => ?_⟩, ?_, fun tail v hRV' hSl' => ?_⟩
                          · have hNe : i ≠ r_cur := fun h => by subst h; exact Nat.lt_irrefl _ hi
                            simpa [LinFunc.setU, Function.update_of_ne hNe] using hZL.2 i (by dsimp only [r_prev]; omega)
                          · have hNe : j₀ ≠ r_cur := fun h => by subst h; dsimp only [r_cur] at hJ; omega
                            simpa [LinFunc.setU, Function.update_of_ne hNe] using hNz0
                          · have hAgr : ∀ i < slotOf v0 + 1, (v0.2.2.2.take (slotOf v0 + 1) ++ tail)[i]?.getD default = ω[i]?.getD default := by
                              intro i hi
                              rw [hTkNext, List.getElem?_append_left (by rw [List.length_take_of_le (by omega)]; omega),
                                List.getElem?_take_of_lt hi]
                            have hCh := cfg.chain_agree (r := .u r_cur) hAgr hRV hRV' rfl hSl'
                            have hPrevEq : stage4Slot (cfg.getSp v.2.1) (.u r_prev) =
                                stage4Slot (cfg.getSp v0.2.1) (.u r_prev) :=
                              (hCh.1 (.u r_prev) (by simp [Stage4Idx.rank, r_prev, r_cur]; omega)).symm
                            have hTkP : (v0.2.2.2.take (slotOf v0 + 1)).take
                                (stage4Slot (cfg.getSp v.2.1) (.u r_prev) + 1) =
                                ω.take (stage4Slot (cfg.getSp v0.2.1) (.u r_prev) + 1) := by
                              rw [hPrevEq, hTkNext, List.take_take, Nat.min_eq_left (by dsimp only [stage4Slot, r_prev]; omega)]
                            exact ⟨L, α, β, by rw [hTkP, hPrevEq]; exact hY, rfl⟩
                        rw [ite_eq_left_of_eq_true _ _ (eq_true hValL'), prEvent_map_eq, evalPureRew_bind,
                          prEvent_bind_eq_lintegral_of_discrete, s4_prEvent_eq_lintegral_ite]
                        refine MeasureTheory.lintegral_mono fun x2 => ?_
                        cases hx2 : x2.1 with
                        | none =>
                            dsimp only
                            rw [prEvent_map_eq, evalPureRew_pure]
                            simp
                        | some o2 =>
                            dsimp only
                            set x2v := o2.uL.getD cur 0; set y2v := o2.uR.getD cur 0
                            set d12 := x1v * y2v - x2v * y1v
                            set d20 := x2v * y0v - x0v * y2v
                            set det := d12 + d20 + d01
                            by_cases hDet : det == 0
                            · simp only [hDet, ↓reduceIte, prEvent_map_eq, evalPureRew_pure]
                              simp
                            · simp only [hDet, Bool.false_eq_true, ↓reduceIte, prEvent_map_eq, evalPureRew_pure]
                              rw [prEvent_pure]
                              dsimp only [bad]
                              split_ifs with hZeroOut hZero2
                              · exact le_rfl
                              · exfalso; apply hZero2
                                have hZOut : evalLinFunc L (stage4LinComb3Out (2 ^ k) k (d12 * det⁻¹) o0 (d20 * det⁻¹) o1 (d01 * det⁻¹) o2) = 0 := by
                                  simpa using hZeroOut
                                have hDetNe : det ≠ 0 := by simpa using hDet
                                have hD01Ne : d01 ≠ 0 := by simpa using hd01
                                have hSumM : d12 * det⁻¹ + d20 * det⁻¹ + d01 * det⁻¹ = 1 := by
                                  calc _ = det * det⁻¹ := by dsimp only [det]; ring
                                    _ = 1 := mul_inv_cancel₀ hDetNe
                                rw [evalLinFunc_linComb3 L _ _ _ hSumM o0 o1 o2] at hZOut
                                have hElim := solveU_elim_alg x0v y0v x1v y1v x2v y2v v0v v1v (evalLinFunc L o2)
                                  hD01Ne hDetNe hZOut
                                have hZCur := (T.hZeroU r_prev _ _ L hY).2 r_cur (by dsimp only [r_prev, r_cur]; omega)
                                have hSetEq := evalLinFunc_setU L r_cur α β hZCur.1 hZCur.2 o2
                                simp only [beq_iff_eq]
                                rw [hSetEq]
                                exact hElim
                              · exact bot_le
                              · exact le_rfl
  -- Integrate `hPtMain`, apply `hSup`, and match RHS to `linActiveTerm (cur + 1)`:
  have hStepInt :
      (∫⁻ ω : List NovaROAns, linExitedTerm cfg j₀ cur hJ (by omega) T.Y ω ∂𝒟[sampleTape NovaROAns N_max]) +
      (∫⁻ ω : List NovaROAns, linActiveTerm cfg B j₀ cur hJ (le_of_lt hCur) T.Y ω ∂𝒟[sampleTape NovaROAns N_max]) ≤
      (∫⁻ ω : List NovaROAns, linExitedTerm cfg j₀ (cur + 1) (by omega) (by omega) Y' ω ∂𝒟[sampleTape NovaROAns N_max]) +
      (∫⁻ ω : List NovaROAns, activeLt ω ∂𝒟[sampleTape NovaROAns N_max]) := by
    rw [← MeasureTheory.lintegral_add_left Measurable.of_discrete,
      ← MeasureTheory.lintegral_add_left Measurable.of_discrete]
    exact MeasureTheory.lintegral_mono_ae
      (evalDist.ae_of_forall_mem_support _ _ MeasurableSet.of_discrete hPtMain)
  dsimp only [hT']
  refine hStepInt.trans (add_le_add le_rfl ?_)
  refine le_trans (le_trans (MeasureTheory.lintegral_mono fun ω => ?_) hSup) ?_
  · dsimp only [activeLt]; cases runView pp detProver ω with
    | none => rfl
    | some v0 =>
        dsimp only; split_ifs
        · refine MeasureTheory.lintegral_mono fun y => ?_
          cases y with
          | none => exact le_rfl
          | some yv =>
              dsimp only; split_ifs
              · exact le_of_eq (s4_prEvent_congr_pred _ fun x => by cases x.1 <;> rfl)
              · exact le_rfl
        · exact le_rfl
  refine MeasureTheory.lintegral_mono_ae
    (evalDist.ae_of_forall_mem_support _ _ MeasurableSet.of_discrete fun ω hω => ?_)
  cases hRV : runView pp detProver ω with
  | none => simp [linActiveTerm, hRV]
  | some v0 =>
      dsimp only [linActiveTerm]
      rw [hRV]; simp only [stage4Slot, Nat.add_sub_cancel]
      split_ifs with h1 h2
      · rw [hY'At]
        cases hYs : yStar (slotOf v0) (ω.take (slotOf v0 + 1)) with
        | none => exact le_rfl
        | some L' =>
            dsimp only
            have hEqRem : cfg.shape.numRoundsK - (cur + 1) = rem := by omega
            rw [hEqRem]
            exact le_of_eq (s4_prEvent_congr_pred _ fun x => by cases x.1 <;> rfl)
      · cases hYs : yStar (slotOf v0) (ω.take (slotOf v0 + 1)) with
        | none => exact le_rfl
        | some L' =>
            exfalso
            have hNotFin := (hyValid _ _ L' hYs).1
            exact h2 (Or.inr hNotFin)
      · exact bot_le
      · exact le_rfl

/-- Final telescoping step `cur = k → k + 1` (eliminating `c` in `stage4SolveC` via `ack_firstSuccess_sup_le`). -/
lemma linTower_step_c {arity Q : Nat} {UserH F : Type} [FieldModel F]
    {pp : PublicParams arity UserH}
    {detProver : OracleComp NovaROSpec (Nat × Vector VestaFp arity × CompressedSNARK arity)}
    {hQ : OracleComp.IsQueryBoundP detProver (fun _ => True) Q}
    (cfg : BranchCfg F pp detProver hQ) (B : Nat) (j₀ : Fin cfg.shape.numRoundsK)
    (T : LinTower cfg j₀ cfg.shape.numRoundsK) :
    let N_max := Q + boundaryVerQueryBound pp
    let : MeasurableSpace (List NovaROAns) := ⊤
    ∃ T' : LinTower cfg j₀ (cfg.shape.numRoundsK + 1),
      (∫⁻ ω : List NovaROAns, linExitedTerm cfg j₀ cfg.shape.numRoundsK (by have := j₀.isLt; omega) (by omega) T.Y ω
        ∂𝒟[sampleTape NovaROAns N_max]) +
      (∫⁻ ω : List NovaROAns, linActiveTerm cfg B j₀ cfg.shape.numRoundsK (by have := j₀.isLt; omega) le_rfl T.Y ω
        ∂𝒟[sampleTape NovaROAns N_max]) ≤
      (∫⁻ ω : List NovaROAns,
        (match runView pp detProver ω with
         | none => 0
         | some v0 =>
             letI : Decidable (linBasePred cfg j₀ T'.Y ω v0) := Classical.propDecidable _
             if linBasePred cfg j₀ T'.Y ω v0 then (1 : ℝ≥0∞) else 0)
        ∂𝒟[sampleTape NovaROAns N_max]) := by
  classical
  dsimp only
  let N_max := Q + boundaryVerQueryBound pp
  let k := cfg.shape.numRoundsK
  have hkPos := cfg.hkPos
  have hQG := detCompressedSNARKROMGame_isQueryBoundP pp detProver hQ
  let : MeasurableSpace (List NovaROAns) := ⊤
  let : MeasurableSpace (Option (LinFunc F k)) := ⊤
  let r_prev : Fin k := ⟨k - 1, by omega⟩
  let slotOf : BoundaryRunView arity → Nat := fun v => (cfg.getSp v.2.1).cSlot
  let ok : Nat → BoundaryRunView arity → Bool := fun b v => (cfg.getSp v.2.1).cSlot == b
  let cont : BoundaryRunView arity → BoundaryRewindM arity (Option (Stage4LinOut F (2 ^ k) k)) :=
    fun v' => pure (stage4SolveBase k cfg.getSp cfg.getZ12 cfg.getWUEU v')
  let outerDist : BoundaryRunView arity → ProbComp (Option (LinFunc F k)) := fun v0 =>
    let sp0 := cfg.getSp v0.2.1
    let b_prev := sp0.uSlots.getD (k - 1) 0
    let b_c := sp0.cSlot
    if ¬ proverFinishedBy detProver (v0.2.2.2.take (b_c + 1)) b_c ∧ b_prev < b_c ∧ b_c < v0.2.2.2.length then
      match T.Y (.u r_prev) b_prev (v0.2.2.2.take (b_prev + 1)), stage4SolveBase k cfg.getSp cfg.getZ12 cfg.getWUEU v0 with
      | some L, some o0 => pure (some (L.setC (-(evalLinFunc L o0 * o0.cInv⁻¹))))
      | _, _ => pure none
    else pure none
  let valid : Nat → List NovaROAns → LinFunc F k → Prop := fun b pref L' =>
    ¬ proverFinishedBy detProver pref b ∧
    (L'.uL j₀ ≠ 0 ∨ L'.uR j₀ ≠ 0) ∧
    ∀ tail v, runView pp detProver (pref ++ tail) = some v →
      stage4Slot (cfg.getSp v.2.1) (.c : Stage4Idx k) = b →
      let b_prev := stage4Slot (cfg.getSp v.2.1) (.u r_prev)
      ∃ L_prev γ, T.Y (.u r_prev) b_prev (pref.take (b_prev + 1)) = some L_prev ∧ L' = L_prev.setC γ
  let bad : LinFunc F k → Stage4LinOut F (2 ^ k) k → Bool := fun L o => evalLinFunc L o == 0
  have hOuterLe : ∀ v0, ok (slotOf v0) v0 = true →
      Pr{let y ← outerDist v0}[y.isSome] ≤ Pr{let x ← evalPureRew pp detProver N_max (cont v0)}[x.1.isSome] := by
    intro v0 _
    dsimp only [outerDist, cont]
    rw [evalPureRew_pure]
    split_ifs
    · cases T.Y (.u r_prev) ((cfg.getSp v0.2.1).uSlots.getD (k - 1) 0)
        (v0.2.2.2.take ((cfg.getSp v0.2.1).uSlots.getD (k - 1) 0 + 1)) with
      | none => simp
      | some L =>
          cases stage4SolveBase k cfg.getSp cfg.getZ12 cfg.getWUEU v0 with
          | none => simp
          | some o0 => simp
    · simp
  obtain ⟨yStar, hyValid, hSup⟩ := ack_firstSuccess_sup_le hQG slotOf ok
    (fun b v h => by simpa [ok] using h) cont outerDist hOuterLe valid bad B
  let Y' : Stage4Idx k → Nat → List NovaROAns → Option (LinFunc F k) :=
    Function.update T.Y .c yStar
  have hY'Ne : ∀ r : Stage4Idx k, r ≠ .c → Y' r = T.Y r := fun r hr => Function.update_of_ne hr _ _
  have hY'At : Y' .c = yStar := Function.update_self .c yStar T.Y
  have hBaseMono : ∀ ω v0, linBasePred cfg j₀ T.Y ω v0 → linBasePred cfg j₀ Y' ω v0 := by
    intro ω v0 ⟨r, L, hrNe, hC, hY, hNz, hEv⟩
    have hNeC : r ≠ .c := by
      intro hEq; subst hEq
      rw [T.hNoneAbove .c le_rfl] at hY; cases hY
    exact ⟨r, L, hrNe, hC, by rw [hY'Ne r hNeC]; exact hY, hNz, hEv⟩
  let hT' : LinTower cfg j₀ (k + 1) := {
    Y := Y'
    hZeroU := fun idx b pref L hY => by
      rw [hY'Ne (.u idx) (by intro h; cases h)] at hY
      exact T.hZeroU idx b pref L hY
    hNzJ0 := fun r b pref L hY => by
      by_cases hEq : r = .c
      · subst hEq; rw [hY'At] at hY; exact (hyValid b pref L hY).2.1
      · rw [hY'Ne r hEq] at hY; exact T.hNzJ0 r b pref L hY
    hLinkU := fun idx hjLt hIdxLt b pref L hY => by
      rw [hY'Ne (.u idx) (by intro h; cases h)] at hY
      have hLk := T.hLinkU idx hjLt (by omega) b pref L hY
      refine ⟨hLk.1, fun tail v hRV hSl => ?_⟩
      obtain ⟨L_prev, α, β, hYp, hSet⟩ := hLk.2 tail v hRV hSl
      exact ⟨L_prev, α, β, by rw [hY'Ne _ (by intro h; cases h)]; exact hYp, hSet⟩
    hLinkC := fun _ b pref L hY => by
      rw [hY'At] at hY
      have hv := hyValid b pref L hY
      refine ⟨hv.1, fun tail v hRV hSl => ?_⟩
      obtain ⟨L_prev, γ, hYp, hSet⟩ := hv.2.2 tail v hRV hSl
      exact ⟨L_prev, γ, by rw [hY'Ne _ (by intro h; cases h)]; exact hYp, hSet⟩
    hNoneAbove := fun r hr b pref => by
      cases r with
      | w => rw [hY'Ne .w (by intro h; cases h)]; exact T.hNoneAbove .w trivial b pref
      | u idx => omega
      | c => omega
  }
  refine ⟨hT', ?_⟩
  let activeLt : List NovaROAns → ℝ≥0∞ := fun ω =>
    match runView pp detProver ω with
    | none => 0
    | some v0 =>
        if ok (slotOf v0) v0 = true ∧ slotOf v0 < v0.2.2.2.length then
          ∫⁻ y : Option (LinFunc F k),
            (match y with
             | none => 0
             | some yv =>
                 letI : Decidable (valid (slotOf v0) (v0.2.2.2.take (slotOf v0 + 1)) yv) :=
                   Classical.propDecidable _
                 if valid (slotOf v0) (v0.2.2.2.take (slotOf v0 + 1)) yv then
                   Pr{let x ← (evalPureRew pp detProver N_max
                     (VCVio.Algorithms.FirstSuccess.run
                       (stage4RerunAt pp.shapePrimary pp.shapeSecondary
                         (v0.2.2.2.take (slotOf v0 + 1)) (ok (slotOf v0)) cont) B))}[
                     (match x.1 with | some a => bad yv a | none => false) = true]
                 else 0)
            ∂𝒟[outerDist v0]
        else 0
  have hPtMain : ∀ ω ∈ support (sampleTape NovaROAns N_max),
      linExitedTerm cfg j₀ k (by have := j₀.isLt; omega) (by omega) T.Y ω +
      linActiveTerm cfg B j₀ k (by have := j₀.isLt; omega) le_rfl T.Y ω ≤
      linExitedTerm cfg j₀ (k + 1) (by have := j₀.isLt; omega) le_rfl Y' ω + activeLt ω := by
    intro ω hω
    have hLen : ω.length = N_max := sampleTape_length NovaROAns N_max hω
    cases hRV : runView pp detProver ω with
    | none => simp [linExitedTerm, linActiveTerm, activeLt, hRV]
    | some v0 =>
        have hTake := runView_ans_take_eq pp detProver hQG hLen hRV
        have hPrevLtC := stage4Slot_strict_mono cfg hRV (r₁ := .u r_prev) (r₂ := .c)
          (by simp [Stage4Idx.rank, r_prev]; omega)
        have hCLtAns := stage4Slot_lt_ans_len cfg hRV .c
        dsimp only [stage4Slot] at hPrevLtC hCLtAns
        have hCLt : slotOf v0 < v0.2.2.2.length := Nat.lt_of_succ_lt hCLtAns
        have hPrevLt : (cfg.getSp v0.2.1).uSlots.getD (k - 1) 0 < slotOf v0 := hPrevLtC
        have hTkC : v0.2.2.2.take (slotOf v0 + 1) = ω.take (slotOf v0 + 1) :=
          hTake.2 (slotOf v0 + 1) (by omega)
        have hTkPrev : v0.2.2.2.take ((cfg.getSp v0.2.1).uSlots.getD (k - 1) 0 + 1) =
            ω.take ((cfg.getSp v0.2.1).uSlots.getD (k - 1) 0 + 1) :=
          hTake.2 _ (by omega)
        by_cases hFinC : proverFinishedBy detProver (ω.take (slotOf v0 + 1)) (slotOf v0)
        · have hExLe : linExitedTerm cfg j₀ k (by have := j₀.isLt; omega) (by omega) T.Y ω +
              linActiveTerm cfg B j₀ k (by have := j₀.isLt; omega) le_rfl T.Y ω ≤
              linExitedTerm cfg j₀ (k + 1) (by have := j₀.isLt; omega) le_rfl Y' ω := by
            by_cases hOldCut : k ≠ j₀.val + 1 ∧
                proverFinishedBy detProver (ω.take ((cfg.getSp v0.2.1).uSlots.getD (k - 1) 0 + 1))
                  ((cfg.getSp v0.2.1).uSlots.getD (k - 1) 0)
            · have hAct0 : linActiveTerm cfg B j₀ k (by have := j₀.isLt; omega) le_rfl T.Y ω = 0 := by
                dsimp only [linActiveTerm]; rw [hRV]; dsimp only [stage4Slot, r_prev]
                simp only [hOldCut.1, hOldCut.2, not_true_eq_false, or_self, ↓reduceIte]
              rw [hAct0, add_zero]
              dsimp only [linExitedTerm]
              have hk1Ne : k + 1 ≠ j₀.val + 1 := by have := j₀.isLt; omega
              have hk1Eq : k + 1 = cfg.shape.numRoundsK + 1 := rfl
              rw [ite_eq_right_of_eq_false _ _ (eq_false hOldCut.1),
                ite_eq_right_of_eq_false _ _ (eq_false hk1Ne), hRV]
              dsimp only
              simp only [show ¬ k = cfg.shape.numRoundsK + 1 by omega, hk1Eq, ↓reduceDIte]
              split_ifs with h1 h2
              · exact le_rfl
              · exact absurd ⟨hFinC, hBaseMono ω v0 h1.2⟩ h2
              · exact bot_le
              · exact le_rfl
            · have hEx0 : linExitedTerm cfg j₀ k (by have := j₀.isLt; omega) (by omega) T.Y ω = 0 := by
                dsimp only [linExitedTerm]
                by_cases hC1 : k = j₀.val + 1
                · simp only [hC1, ↓reduceIte]
                · simp only [hC1, ↓reduceIte, hRV, show ¬ k = cfg.shape.numRoundsK + 1 by omega, ↓reduceDIte]
                  have hNotFinPrev : ¬ proverFinishedBy detProver
                      (ω.take ((cfg.getSp v0.2.1).uSlots.getD (k - 1) 0 + 1))
                      ((cfg.getSp v0.2.1).uSlots.getD (k - 1) 0) :=
                    fun h => hOldCut ⟨hC1, h⟩
                  split_ifs with h
                  · exact absurd h.1 hNotFinPrev
                  · rfl
              rw [hEx0, zero_add]
              dsimp only [linActiveTerm, linExitedTerm]
              have hk1Ne : k + 1 ≠ j₀.val + 1 := by have := j₀.isLt; omega
              have hk1Eq : k + 1 = cfg.shape.numRoundsK + 1 := rfl
              rw [ite_eq_right_of_eq_false _ _ (eq_false hk1Ne), hRV]
              dsimp only
              simp only [hk1Eq, ↓reduceDIte]
              split_ifs with hCond hEx1
              · cases T.Y (.u r_prev) (stage4Slot (cfg.getSp v0.2.1) (.u r_prev))
                    (ω.take (stage4Slot (cfg.getSp v0.2.1) (.u r_prev) + 1)) with
                | none => exact bot_le
                | some L => exact prEvent_le_one _
              · cases hY : T.Y (.u r_prev) (stage4Slot (cfg.getSp v0.2.1) (.u r_prev))
                    (ω.take (stage4Slot (cfg.getSp v0.2.1) (.u r_prev) + 1)) with
                | none => exact le_rfl
                | some L =>
                    dsimp only
                    let _ : MeasurableSpace (Option (Stage4LinOut F (2 ^ k) k) × Nat) := ⊤
                    rw [prEvent_eq_evalDist_of_discrete]
                    refine le_of_eq (MeasureTheory.measure_mono_null
                      (t := (support (evalPureRew pp detProver N_max
                        (stage4SolveU pp.shapePrimary pp.shapeSecondary k cfg.getSp cfg.getZ12 cfg.getWUEU B (k - k) v0)))ᶜ)
                      ?_ ?_)
                    · intro x hx hSupp
                      rw [Set.mem_ofPred_eq] at hx
                      cases hx1 : x.1 with
                      | none => rw [hx1] at hx; cases hx
                      | some o =>
                          rw [hx1] at hx
                          have hEv0 : evalLinFunc L o = 0 := by simpa using hx
                          have hZ := T.hZeroU r_prev _ _ L hY
                          have hBase0 := evalLinFunc_eq_base_of_ge_qp cfg B (rem := 0) (Nat.zero_le _)
                            hLen hRV hFinC (by simp [slotOf])
                            (by simpa [Nat.sub_self] using hSupp) hx1 L
                            (fun i hi => by omega) hZ.1
                          rw [hEv0] at hBase0
                          exact hEx1 ⟨hFinC, hBaseMono ω v0
                            (linTower_downward_u T hRV r_prev (by dsimp only [r_prev]; have := j₀.isLt; omega)
                              (by dsimp only [r_prev]; omega) L hY hBase0.symm)⟩
                    · have hAe := evalDist.ae_of_forall_mem_support
                        (evalPureRew pp detProver N_max
                          (stage4SolveU pp.shapePrimary pp.shapeSecondary k cfg.getSp cfg.getZ12 cfg.getWUEU B (k - k) v0))
                        (fun x => x ∈ support _) MeasurableSet.of_discrete (fun _ h => h)
                      rwa [MeasureTheory.ae_iff] at hAe
              · exact bot_le
              · exact le_rfl
          exact le_trans hExLe le_self_add
        · have hNotFinPrev : ¬ proverFinishedBy detProver
              (ω.take ((cfg.getSp v0.2.1).uSlots.getD (k - 1) 0 + 1))
              ((cfg.getSp v0.2.1).uSlots.getD (k - 1) 0) := by
            intro h
            have h1 := (proverFinishedBy_take_iff detProver).mp h
            exact hFinC ((proverFinishedBy_take_iff detProver).mpr (le_trans h1 (le_of_lt hPrevLt)))
          have hEx0 : linExitedTerm cfg j₀ k (by have := j₀.isLt; omega) (by omega) T.Y ω = 0 := by
            dsimp only [linExitedTerm]
            by_cases hC1 : k = j₀.val + 1
            · simp only [hC1, ↓reduceIte]
            · simp only [hC1, ↓reduceIte, hRV, show ¬ k = cfg.shape.numRoundsK + 1 by omega, ↓reduceDIte]
              split_ifs with h
              · exact absurd h.1 hNotFinPrev
              · rfl
          rw [hEx0, zero_add]
          refine le_trans ?_ le_add_self
          dsimp only [linActiveTerm, activeLt]
          rw [hRV]; dsimp only [stage4Slot, r_prev]
          have hOk0 : ok (slotOf v0) v0 = true := by simp [ok, slotOf]
          simp only [hNotFinPrev, not_false_eq_true, or_true, hOk0, hCLt, and_self, ↓reduceIte]
          cases hY : T.Y (.u r_prev) ((cfg.getSp v0.2.1).uSlots.getD (k - 1) 0)
              (ω.take ((cfg.getSp v0.2.1).uSlots.getD (k - 1) 0 + 1)) with
          | none => exact bot_le
          | some L =>
              dsimp only
              let _ : MeasurableSpace (Option (Stage4LinOut F (2 ^ k) k) × Nat) := ⊤
              have hGuard : ¬ proverFinishedBy detProver (v0.2.2.2.take (slotOf v0 + 1)) (slotOf v0) ∧
                  (cfg.getSp v0.2.1).uSlots.getD (k - 1) 0 < slotOf v0 ∧ slotOf v0 < v0.2.2.2.length :=
                ⟨by rw [hTkC]; exact hFinC, hPrevLt, hCLt⟩
              rw [Nat.sub_self]; dsimp only [stage4SolveU, stage4SolveC]
              have hCondC : (!(slotOf v0 < v0.2.2.2.length)) = false := by
                simp only [Bool.not_eq_false', decide_eq_true_eq]; exact hCLt
              simp only [slotOf] at hCondC ⊢
              simp only [hCondC, Bool.false_eq_true, ↓reduceIte]
              cases hBase0 : stage4SolveBase k cfg.getSp cfg.getZ12 cfg.getWUEU v0 with
              | none =>
                  rw [evalPureRew_pure]; simp
              | some o0 =>
                  have hOuterEq : outerDist v0 = pure (some (L.setC (-(evalLinFunc L o0 * o0.cInv⁻¹)))) := by
                    dsimp only [outerDist, slotOf]
                    rw [ite_eq_left_of_eq_true _ _ (eq_true hGuard), hTkPrev, hY, hBase0]
                  rw [hOuterEq, evalDist_pure, MeasureTheory.lintegral_dirac' _ Measurable.of_discrete]
                  dsimp only
                  set γ := -(evalLinFunc L o0 * o0.cInv⁻¹)
                  have hValL' : valid (slotOf v0) (v0.2.2.2.take (slotOf v0 + 1)) (L.setC γ) := by
                    have hNz0 := T.hNzJ0 (.u r_prev) _ _ L hY
                    refine ⟨hGuard.1, hNz0, fun tail v hRV' hSl' => ?_⟩
                    have hAgr : ∀ i < slotOf v0 + 1, (v0.2.2.2.take (slotOf v0 + 1) ++ tail)[i]?.getD default = ω[i]?.getD default := by
                      intro i hi
                      rw [hTkC, List.getElem?_append_left (by rw [List.length_take_of_le (by omega)]; omega),
                        List.getElem?_take_of_lt hi]
                    have hCh := cfg.chain_agree (r := .c) hAgr hRV hRV' rfl hSl'
                    have hPrevEq : stage4Slot (cfg.getSp v.2.1) (.u r_prev) =
                        stage4Slot (cfg.getSp v0.2.1) (.u r_prev) :=
                      (hCh.1 (.u r_prev) (by simp [Stage4Idx.rank, r_prev]; omega)).symm
                    have hTkP : (v0.2.2.2.take (slotOf v0 + 1)).take
                        (stage4Slot (cfg.getSp v.2.1) (.u r_prev) + 1) =
                        ω.take (stage4Slot (cfg.getSp v0.2.1) (.u r_prev) + 1) := by
                      rw [hPrevEq, hTkC, List.take_take, Nat.min_eq_left (by dsimp only [stage4Slot, r_prev]; omega)]
                    exact ⟨L, γ, by rw [hTkP, hPrevEq]; exact hY, rfl⟩
                  rw [ite_eq_left_of_eq_true _ _ (eq_true hValL'), evalPureRew_bind, prEvent_bind_eq_lintegral_of_discrete,
                    s4_prEvent_eq_lintegral_ite]
                  refine MeasureTheory.lintegral_mono fun x1 => ?_
                  cases hx1 : x1.1 with
                  | none =>
                      dsimp only; rw [prEvent_map_eq, evalPureRew_pure]; simp
                  | some o1 =>
                      dsimp only
                      by_cases hEqC : o0.cInv == o1.cInv
                      · simp only [hEqC, ↓reduceIte, prEvent_map_eq, evalPureRew_pure]; simp
                      · simp only [hEqC, Bool.false_eq_true, ↓reduceIte, prEvent_map_eq, evalPureRew_pure]
                        rw [prEvent_pure]; dsimp only [bad]
                        split_ifs with hZOut hZ1
                        · exact le_rfl
                        · exfalso; apply hZ1
                          have hEvOut : evalLinFunc L (stage4LinComb2Out (2 ^ k) k
                              (o1.cInv * (o1.cInv - o0.cInv)⁻¹) o0 (-(o0.cInv * (o1.cInv - o0.cInv)⁻¹)) o1) = 0 := by
                            simpa using hZOut
                          have hNeC : o0.cInv ≠ o1.cInv := by simpa using hEqC
                          have hDNe : o1.cInv - o0.cInv ≠ 0 := sub_ne_zero.mpr hNeC.symm
                          have hSumL : o1.cInv * (o1.cInv - o0.cInv)⁻¹ + -(o0.cInv * (o1.cInv - o0.cInv)⁻¹) = 1 := by
                            calc _ = (o1.cInv - o0.cInv) * (o1.cInv - o0.cInv)⁻¹ := by ring
                              _ = 1 := mul_inv_cancel₀ hDNe
                          rw [evalLinFunc_linComb2 L _ _ hSumL o0 o1] at hEvOut
                          have hP0 := stage4SolveBase_props k cfg.getSp cfg.getZ12 cfg.getWUEU v0 hBase0
                          have hc0Ne : o0.cInv ≠ 0 := by rw [hP0.2.2.2.2.2.2.1]; exact inv_ne_zero hP0.1
                          have hElim := solveC_elim_alg o0.cInv o1.cInv (evalLinFunc L o0) (evalLinFunc L o1)
                            hc0Ne hNeC hEvOut
                          have hLC0 := (T.hZeroU r_prev _ _ L hY).1
                          simp only [beq_iff_eq]
                          rw [evalLinFunc_setC L γ hLC0 o1]
                          exact hElim
                        · exact bot_le
                        · exact le_rfl
  have hStepInt :
      (∫⁻ ω : List NovaROAns, linExitedTerm cfg j₀ k (by have := j₀.isLt; omega) (by omega) T.Y ω ∂𝒟[sampleTape NovaROAns N_max]) +
      (∫⁻ ω : List NovaROAns, linActiveTerm cfg B j₀ k (by have := j₀.isLt; omega) le_rfl T.Y ω ∂𝒟[sampleTape NovaROAns N_max]) ≤
      (∫⁻ ω : List NovaROAns, linExitedTerm cfg j₀ (k + 1) (by have := j₀.isLt; omega) le_rfl Y' ω ∂𝒟[sampleTape NovaROAns N_max]) +
      (∫⁻ ω : List NovaROAns, activeLt ω ∂𝒟[sampleTape NovaROAns N_max]) := by
    rw [← MeasureTheory.lintegral_add_left Measurable.of_discrete,
      ← MeasureTheory.lintegral_add_left Measurable.of_discrete]
    exact MeasureTheory.lintegral_mono_ae
      (evalDist.ae_of_forall_mem_support _ _ MeasurableSet.of_discrete hPtMain)
  dsimp only [hT']
  have hSup' : (∫⁻ ω : List NovaROAns, activeLt ω ∂𝒟[sampleTape NovaROAns N_max]) ≤ _ :=
    le_trans (MeasureTheory.lintegral_mono fun ω => by
      dsimp only [activeLt]; cases runView pp detProver ω with
      | none => rfl
      | some v0 =>
          dsimp only; split_ifs
          · refine MeasureTheory.lintegral_mono fun y => ?_
            cases y with
            | none => exact le_rfl
            | some yv =>
                dsimp only; split_ifs
                · exact le_of_eq (s4_prEvent_congr_pred _ fun x => by cases x.1 <;> rfl)
                · exact le_rfl
          · exact le_rfl) hSup
  refine hStepInt.trans ((add_le_add le_rfl hSup').trans ?_)
  rw [← MeasureTheory.lintegral_add_left Measurable.of_discrete]
  refine MeasureTheory.lintegral_mono_ae
    (evalDist.ae_of_forall_mem_support _ _ MeasurableSet.of_discrete fun ω hω => ?_)
  cases hRV : runView pp detProver ω with
  | none => simp [linExitedTerm, hRV]
  | some v0 =>
      dsimp only [linExitedTerm]
      have hk1Ne : k + 1 ≠ j₀.val + 1 := by have := j₀.isLt; omega
      have hk1Eq : k + 1 = cfg.shape.numRoundsK + 1 := rfl
      rw [ite_eq_right_of_eq_false _ _ (eq_false hk1Ne), hRV]; dsimp only
      simp only [hk1Eq, ↓reduceDIte]
      by_cases hFinC : proverFinishedBy detProver (ω.take (slotOf v0 + 1)) (slotOf v0)
      · refine le_trans (add_le_add le_rfl (show _ ≤ (0 : ℝ≥0∞) from ?_)) ?_
        · split_ifs
          · cases hYs : yStar (slotOf v0) (ω.take (slotOf v0 + 1)) with
            | none => exact le_rfl
            | some L' => exact absurd hFinC (hyValid _ _ L' hYs).1
          · exact le_rfl
        · rw [add_zero]
          split_ifs with h1 h2
          · exact le_rfl
          · exact absurd h1.2 h2
          · exact bot_le
          · exact le_rfl
      · -- `cSlot < qp`: first term is 0, second term implies `linBasePred cfg j₀ Y' ω v0`!
        have hFst0 : (if proverFinishedBy detProver
            (ω.take (stage4Slot (cfg.getSp v0.2.1) (.c : Stage4Idx k) + 1))
            (stage4Slot (cfg.getSp v0.2.1) (.c : Stage4Idx k)) ∧ linBasePred cfg j₀ Y' ω v0 then (1 : ℝ≥0∞) else 0) = 0 := by
          split_ifs with h
          · exact absurd h.1 hFinC
          · rfl
        rw [hFst0, zero_add]
        split_ifs with hOkN hBP
        · cases yStar (slotOf v0) (ω.take (slotOf v0 + 1)) with
          | none => exact bot_le
          | some L' => exact prEvent_le_one _
        · cases hYs : yStar (slotOf v0) (ω.take (slotOf v0 + 1)) with
          | none => exact le_rfl
          | some L' =>
              dsimp only [cont]; rw [evalPureRew_pure, prEvent_pure]
              cases hBase : stage4SolveBase k cfg.getSp cfg.getZ12 cfg.getWUEU v0 with
              | none => simp
              | some o =>
                  dsimp only [bad]
                  split_ifs with hEv
                  · exfalso; apply hBP
                    have hEv0 : evalLinFunc L' o = 0 := by simpa using hEv
                    have hBaseEv : evalLinFuncBase L' (cfg.getSp v0.2.1) = 0 := by
                      rw [← evalLinFunc_stage4SolveBase k cfg.getSp cfg.getZ12 cfg.getWUEU v0 hBase L']; exact hEv0
                    have hcNe := (stage4SolveBase_props k cfg.getSp cfg.getZ12 cfg.getWUEU v0 hBase).1
                    exact linTower_downward_c hT' hRV L' (by dsimp only [hT']; rw [hY'At]; exact hYs) hcNe hBaseEv
                  · exact le_rfl
        · exact bot_le
        · exact le_rfl

/-- **Master `stage4SolveU` linear-functional failure bound**: for ANY prefix-local starting
functional `L_init` at `j₀` (nonzero at `j₀`, zero above `j₀` and at `c`), the probability that
`stage4SolveU ... (k - 1 - j₀) v0` outputs `o` with `evalLinFunc L o = 0` is at most
`(Q + 1) * (4 / (nMod - 1))`. -/
lemma stage4SolveU_linfunc_le {arity Q : Nat} {UserH F : Type} [FieldModel F]
    {pp : PublicParams arity UserH}
    {detProver : OracleComp NovaROSpec (Nat × Vector VestaFp arity × CompressedSNARK arity)}
    {hQ : OracleComp.IsQueryBoundP detProver (fun _ => True) Q}
    (cfg : BranchCfg F pp detProver hQ) (B : Nat)
    (j₀ : Fin cfg.shape.numRoundsK)
    (L_init : Nat → List NovaROAns → Option (LinFunc F cfg.shape.numRoundsK))
    (hInit : ∀ b pref L, L_init b pref = some L →
      (L.uL j₀ ≠ 0 ∨ L.uR j₀ ≠ 0) ∧
      L.cInv = 0 ∧ ∀ i : Fin cfg.shape.numRoundsK, j₀.val < i.val → L.uL i = 0 ∧ L.uR i = 0) :
    let N_max := Q + boundaryVerQueryBound pp
    let k := cfg.shape.numRoundsK
    let : MeasurableSpace (List NovaROAns) := ⊤
    (∫⁻ ω : List NovaROAns,
      (match runView pp detProver ω with
       | none => 0
       | some v0 =>
           let sp0 := cfg.getSp v0.2.1
           let b0 := sp0.uSlots.getD j₀.val 0
           if j₀.val < sp0.uSlots.length ∧ b0 < N_max then
             match L_init b0 (ω.take (b0 + 1)) with
             | none => 0
             | some L =>
                 Pr{let x ← (evalPureRew pp detProver N_max
                   (stage4SolveU pp.shapePrimary pp.shapeSecondary k cfg.getSp cfg.getZ12 cfg.getWUEU B
                     (k - 1 - j₀.val) v0))}[
                   (match x.1 with | some o => evalLinFunc L o == 0 | none => false) = true]
           else 0)
      ∂𝒟[sampleTape NovaROAns N_max]) ≤
      (Q + 1 : ℝ≥0∞) * ((4 : ℝ≥0∞) / ((cfg.nMod - 1 : Nat) : ℝ≥0∞)) := by
  classical
  dsimp only
  let N_max := Q + boundaryVerQueryBound pp
  let k := cfg.shape.numRoundsK
  let : MeasurableSpace (List NovaROAns) := ⊤
  let T0 : LinTower cfg j₀ (j₀.val + 1) := {
    Y := fun r b pref => if r = .u j₀ then L_init b pref else none
    hZeroU := fun idx b pref L hY => by
      split_ifs at hY with hEq
      cases Stage4Idx.u.inj hEq; exact (hInit b pref L hY).2
    hNzJ0 := fun r b pref L hY => by
      split_ifs at hY with hEq
      exact (hInit b pref L hY).1
    hLinkU := fun idx hjLt hCur => by omega
    hLinkC := fun hEq => by have := j₀.isLt; omega
    hNoneAbove := fun r hr b pref => by
      split_ifs with hEq
      · subst hEq; dsimp only at hr; omega
      · rfl
  }
  have hStart :
      (∫⁻ ω : List NovaROAns,
        (match runView pp detProver ω with
         | none => 0
         | some v0 =>
             let sp0 := cfg.getSp v0.2.1
             let b0 := sp0.uSlots.getD j₀.val 0
             if j₀.val < sp0.uSlots.length ∧ b0 < N_max then
               match L_init b0 (ω.take (b0 + 1)) with
               | none => 0
               | some L =>
                   Pr{let x ← (evalPureRew pp detProver N_max
                     (stage4SolveU pp.shapePrimary pp.shapeSecondary k cfg.getSp cfg.getZ12 cfg.getWUEU B
                       (k - 1 - j₀.val) v0))}[
                     (match x.1 with | some o => evalLinFunc L o == 0 | none => false) = true]
             else 0)
        ∂𝒟[sampleTape NovaROAns N_max]) ≤
      (∫⁻ ω : List NovaROAns, linExitedTerm cfg j₀ (j₀.val + 1) le_rfl (by have := j₀.isLt; omega) T0.Y ω
        ∂𝒟[sampleTape NovaROAns N_max]) +
      (∫⁻ ω : List NovaROAns, linActiveTerm cfg B j₀ (j₀.val + 1) le_rfl j₀.isLt T0.Y ω
        ∂𝒟[sampleTape NovaROAns N_max]) := by
    refine le_trans ?_ le_add_self
    refine MeasureTheory.lintegral_mono fun ω => ?_
    cases hRV : runView pp detProver ω with
    | none => simp [linActiveTerm, hRV]
    | some v0 =>
        dsimp only [linActiveTerm, T0, stage4Slot]
        rw [hRV]
        have hEqFin : (⟨j₀.val + 1 - 1, by have := j₀.isLt; omega⟩ : Fin k) = j₀ := Fin.ext (by simp)
        simp only [true_or, hEqFin, ↓reduceIte]
        have hRemEq : k - (j₀.val + 1) = k - 1 - j₀.val := by omega
        rw [hRemEq]
        split_ifs
        · exact le_rfl
        · exact bot_le
  -- Induct `d` from `0` to `k - (j₀.val + 1)` to reach `cur = k`:
  have hReach : ∀ (d : Nat) (hd : j₀.val + 1 + d ≤ k),
      ∃ Td : LinTower cfg j₀ (j₀.val + 1 + d),
        (∫⁻ ω : List NovaROAns, linExitedTerm cfg j₀ (j₀.val + 1) le_rfl (by have := j₀.isLt; omega) T0.Y ω
          ∂𝒟[sampleTape NovaROAns N_max]) +
        (∫⁻ ω : List NovaROAns, linActiveTerm cfg B j₀ (j₀.val + 1) le_rfl j₀.isLt T0.Y ω
          ∂𝒟[sampleTape NovaROAns N_max]) ≤
        (∫⁻ ω : List NovaROAns, linExitedTerm cfg j₀ (j₀.val + 1 + d) (by omega) (by omega) Td.Y ω
          ∂𝒟[sampleTape NovaROAns N_max]) +
        (∫⁻ ω : List NovaROAns, linActiveTerm cfg B j₀ (j₀.val + 1 + d) (by omega) hd Td.Y ω
          ∂𝒟[sampleTape NovaROAns N_max]) := by
    intro d
    induction d with
    | zero => intro _; exact ⟨T0, le_rfl⟩
    | succ d ih =>
        intro hLe
        obtain ⟨Td, hTd⟩ := ih (by omega)
        obtain ⟨Td', hStep⟩ := linTower_step_u cfg B j₀ (j₀.val + 1 + d) (by omega) (by omega) Td
        exact ⟨Td', hTd.trans hStep⟩
  have hCast : ∀ (m : Nat) (h1 : j₀.val + 1 ≤ m) (h2 : m ≤ k) (hm : m = k),
      (∃ Tm : LinTower cfg j₀ m,
        (∫⁻ ω : List NovaROAns, linExitedTerm cfg j₀ (j₀.val + 1) le_rfl (by have := j₀.isLt; omega) T0.Y ω
          ∂𝒟[sampleTape NovaROAns N_max]) +
        (∫⁻ ω : List NovaROAns, linActiveTerm cfg B j₀ (j₀.val + 1) le_rfl j₀.isLt T0.Y ω
          ∂𝒟[sampleTape NovaROAns N_max]) ≤
        (∫⁻ ω : List NovaROAns, linExitedTerm cfg j₀ m h1 (by omega) Tm.Y ω
          ∂𝒟[sampleTape NovaROAns N_max]) +
        (∫⁻ ω : List NovaROAns, linActiveTerm cfg B j₀ m h1 h2 Tm.Y ω
          ∂𝒟[sampleTape NovaROAns N_max])) →
      ∃ Tk : LinTower cfg j₀ k,
        (∫⁻ ω : List NovaROAns, linExitedTerm cfg j₀ (j₀.val + 1) le_rfl (by have := j₀.isLt; omega) T0.Y ω
          ∂𝒟[sampleTape NovaROAns N_max]) +
        (∫⁻ ω : List NovaROAns, linActiveTerm cfg B j₀ (j₀.val + 1) le_rfl j₀.isLt T0.Y ω
          ∂𝒟[sampleTape NovaROAns N_max]) ≤
        (∫⁻ ω : List NovaROAns, linExitedTerm cfg j₀ k (by have := j₀.isLt; omega) (by omega) Tk.Y ω
          ∂𝒟[sampleTape NovaROAns N_max]) +
        (∫⁻ ω : List NovaROAns, linActiveTerm cfg B j₀ k (by have := j₀.isLt; omega) le_rfl Tk.Y ω
          ∂𝒟[sampleTape NovaROAns N_max]) := by
    intro m h1 h2 hm h; subst hm; exact h
  obtain ⟨hTk', hTkLe⟩ := hCast _ (by omega) (by have := j₀.isLt; omega) (by have := j₀.isLt; omega)
    (hReach (k - (j₀.val + 1)) (by have := j₀.isLt; omega))
  obtain ⟨Tfin, hFin⟩ := linTower_step_c cfg B j₀ hTk'
  refine (hStart.trans (hTkLe.trans hFin)).trans ?_
  have hBase := stage4_linfunc_base_le cfg j₀ Tfin.Y Tfin.hZeroU
  dsimp only at hBase
  refine le_trans (MeasureTheory.lintegral_mono fun ω => ?_) hBase
  cases runView pp detProver ω with
  | none => rfl
  | some v0 =>
      dsimp only [linBasePred]
      exact le_of_eq (ite_congr (propext ⟨fun ⟨r, h⟩ => ⟨r, by cases r <;> exact h⟩,
        fun ⟨r, h⟩ => ⟨r, by cases r <;> exact h⟩⟩) (fun _ => rfl) (fun _ => rfl))

/-! ### Pair-functional telescoping descent for `stage4SolveW` -/

/-- Tower of prefix-local `(Py, Ps)` pair families built during `stage4SolveW` descent from `.w`. -/
structure PairTower {arity Q : Nat} {UserH F : Type} [FieldModel F]
    {pp : PublicParams arity UserH}
    {detProver : OracleComp NovaROSpec (Nat × Vector VestaFp arity × CompressedSNARK arity)}
    {hQ : OracleComp.IsQueryBoundP detProver (fun _ => True) Q}
    (cfg : BranchCfg F pp detProver hQ) (cur : Nat) where
  Y : Stage4Idx cfg.shape.numRoundsK → Nat → List NovaROAns →
    Option (LinFunc F cfg.shape.numRoundsK × LinFunc F cfg.shape.numRoundsK)
  hZeroW : ∀ b pref Py Ps, Y .w b pref = some (Py, Ps) →
    (Py.const ≠ 0 ∨ Ps.const ≠ 0) ∧
    Py.cInv = 0 ∧ Ps.cInv = 0 ∧
    ∀ i : Fin cfg.shape.numRoundsK, Py.uL i = 0 ∧ Py.uR i = 0 ∧ Ps.uL i = 0 ∧ Ps.uR i = 0
  hZeroU : ∀ (idx : Fin cfg.shape.numRoundsK) b pref Py Ps, Y (.u idx) b pref = some (Py, Ps) →
    Py.cInv = 0 ∧ Ps.cInv = 0 ∧
    ∀ i : Fin cfg.shape.numRoundsK, idx.val < i.val →
      Py.uL i = 0 ∧ Py.uR i = 0 ∧ Ps.uL i = 0 ∧ Ps.uR i = 0
  hLinkU : ∀ (idx : Fin cfg.shape.numRoundsK), idx.val < cur →
    ∀ b pref Py Ps, Y (.u idx) b pref = some (Py, Ps) →
      ¬ proverFinishedBy detProver pref b ∧
      ∀ tail v, runView pp detProver (pref ++ tail) = some v →
        stage4Slot (cfg.getSp v.2.1) (.u idx) = b →
        let r_prev : Stage4Idx cfg.shape.numRoundsK :=
          if _ : idx.val = 0 then .w else .u ⟨idx.val - 1, by omega⟩
        let b_prev := stage4Slot (cfg.getSp v.2.1) r_prev
        ∃ Py_p Ps_p αy βy αs βs, Y r_prev b_prev (pref.take (b_prev + 1)) = some (Py_p, Ps_p) ∧
          Py = Py_p.setU idx αy βy ∧ Ps = Ps_p.setU idx αs βs
  hLinkC : cur = cfg.shape.numRoundsK + 1 →
    ∀ b pref Py Ps, Y .c b pref = some (Py, Ps) →
      ¬ proverFinishedBy detProver pref b ∧
      ∀ tail v, runView pp detProver (pref ++ tail) = some v →
        stage4Slot (cfg.getSp v.2.1) (.c : Stage4Idx cfg.shape.numRoundsK) = b →
        let r_prev : Stage4Idx cfg.shape.numRoundsK := .u ⟨cfg.shape.numRoundsK - 1, by have := cfg.hkPos; omega⟩
        let b_prev := stage4Slot (cfg.getSp v.2.1) r_prev
        ∃ Py_p Ps_p γy γs, Y r_prev b_prev (pref.take (b_prev + 1)) = some (Py_p, Ps_p) ∧
          Py = Py_p.setC γy ∧ Ps = Ps_p.setC γs
  hNoneAbove : ∀ (r : Stage4Idx cfg.shape.numRoundsK),
    (match r with | .w => False | .u idx => cur ≤ idx.val | .c => cur ≤ cfg.shape.numRoundsK) →
    ∀ b pref, Y r b pref = none

/-- Base-level hit predicate for a `(Py, Ps)` family `Y` (matching `stage4_pairfunc_base_le`). -/
def pairBasePred {arity Q : Nat} {UserH F : Type} [FieldModel F]
    {pp : PublicParams arity UserH}
    {detProver : OracleComp NovaROSpec (Nat × Vector VestaFp arity × CompressedSNARK arity)}
    {hQ : OracleComp.IsQueryBoundP detProver (fun _ => True) Q}
    (cfg : BranchCfg F pp detProver hQ)
    (Y : Stage4Idx cfg.shape.numRoundsK → Nat → List NovaROAns →
      Option (LinFunc F cfg.shape.numRoundsK × LinFunc F cfg.shape.numRoundsK))
    (ω : List NovaROAns) (v0 : BoundaryRunView arity) : Prop :=
  let sp0 := cfg.getSp v0.2.1
  ∃ (r : Stage4Idx cfg.shape.numRoundsK) (Py Ps : LinFunc F cfg.shape.numRoundsK),
    (r = .w ∨ ¬ proverFinishedBy detProver (ω.take (stage4Slot sp0 r + 1)) (stage4Slot sp0 r)) ∧
    Y r (stage4Slot sp0 r) (ω.take (stage4Slot sp0 r + 1)) = some (Py, Ps) ∧
    (let Lc := Py.subMul sp0.w Ps
     match r with
     | .w => (∀ i : Fin cfg.shape.numRoundsK, Lc.uL i = 0 ∧ Lc.uR i = 0) ∧ Lc.cInv = 0
     | .u idx => Lc.uL idx ≠ 0 ∨ Lc.uR idx ≠ 0
     | .c => Lc.cInv ≠ 0 ∧ sp0.c ≠ 0) ∧
    evalLinFuncBase (Py.subMul sp0.w Ps) sp0 = 0

lemma pairTower_downward_w {arity Q : Nat} {UserH F : Type} [FieldModel F]
    {pp : PublicParams arity UserH}
    {detProver : OracleComp NovaROSpec (Nat × Vector VestaFp arity × CompressedSNARK arity)}
    {hQ : OracleComp.IsQueryBoundP detProver (fun _ => True) Q}
    {cfg : BranchCfg F pp detProver hQ} {cur : Nat}
    (T : PairTower cfg cur) {ω : List NovaROAns} {v0 : BoundaryRunView arity}
    (Py Ps : LinFunc F cfg.shape.numRoundsK)
    (hY : T.Y .w (stage4Slot (cfg.getSp v0.2.1) (.w : Stage4Idx cfg.shape.numRoundsK))
      (ω.take (stage4Slot (cfg.getSp v0.2.1) (.w : Stage4Idx cfg.shape.numRoundsK) + 1)) = some (Py, Ps))
    (hEv : evalLinFuncBase (Py.subMul (cfg.getSp v0.2.1).w Ps) (cfg.getSp v0.2.1) = 0) :
    pairBasePred cfg T.Y ω v0 := by
  have hZW := T.hZeroW _ _ Py Ps hY
  refine ⟨.w, Py, Ps, Or.inl rfl, hY, ⟨fun i => ?_, ?_⟩, hEv⟩
  · have hi := hZW.2.2.2 i
    dsimp only [LinFunc.subMul]; rw [hi.1, hi.2.1, hi.2.2.1, hi.2.2.2]; exact ⟨by ring, by ring⟩
  · dsimp only [LinFunc.subMul]; rw [hZW.2.1, hZW.2.2.1]; ring

lemma pairTower_downward_u {arity Q : Nat} {UserH F : Type} [FieldModel F]
    {pp : PublicParams arity UserH}
    {detProver : OracleComp NovaROSpec (Nat × Vector VestaFp arity × CompressedSNARK arity)}
    {hQ : OracleComp.IsQueryBoundP detProver (fun _ => True) Q}
    {cfg : BranchCfg F pp detProver hQ} {cur : Nat}
    (T : PairTower cfg cur)
    {ω : List NovaROAns} {v0 : BoundaryRunView arity}
    (hRun : runView pp detProver ω = some v0) :
    ∀ (idx : Fin cfg.shape.numRoundsK), idx.val < cur →
      ∀ (Py Ps : LinFunc F cfg.shape.numRoundsK),
        T.Y (.u idx) (stage4Slot (cfg.getSp v0.2.1) (.u idx))
          (ω.take (stage4Slot (cfg.getSp v0.2.1) (.u idx) + 1)) = some (Py, Ps) →
        evalLinFuncBase (Py.subMul (cfg.getSp v0.2.1).w Ps) (cfg.getSp v0.2.1) = 0 →
        pairBasePred cfg T.Y ω v0 := by
  intro idx
  obtain ⟨m, hm⟩ := idx
  induction m with
  | zero =>
      intro hCur Py Ps hY hEv
      by_cases hNz : (Py.subMul (cfg.getSp v0.2.1).w Ps).uL ⟨0, hm⟩ ≠ 0 ∨
          (Py.subMul (cfg.getSp v0.2.1).w Ps).uR ⟨0, hm⟩ ≠ 0
      · have hLk := T.hLinkU ⟨0, hm⟩ hCur _ _ Py Ps hY
        exact ⟨.u ⟨0, hm⟩, Py, Ps, Or.inr hLk.1, hY, hNz, hEv⟩
      · rw [not_or, not_ne_iff, not_ne_iff] at hNz
        have hLk := T.hLinkU ⟨0, hm⟩ hCur _ _ Py Ps hY
        have hRun' : runView pp detProver
            (ω.take (stage4Slot (cfg.getSp v0.2.1) (.u ⟨0, hm⟩) + 1) ++
             ω.drop (stage4Slot (cfg.getSp v0.2.1) (.u ⟨0, hm⟩) + 1)) = some v0 := by
          rw [List.take_append_drop]; exact hRun
        obtain ⟨Py_p, Ps_p, αy, βy, αs, βs, hYp, hPy, hPs⟩ := hLk.2 _ v0 hRun' rfl
        simp only [↓reduceDIte] at hYp
        have hSlLt := stage4Slot_strict_mono cfg hRun (r₁ := .w) (r₂ := .u ⟨0, hm⟩) (by simp [Stage4Idx.rank])
        have hTk : (ω.take (stage4Slot (cfg.getSp v0.2.1) (.u ⟨0, hm⟩) + 1)).take
            (stage4Slot (cfg.getSp v0.2.1) (.w : Stage4Idx cfg.shape.numRoundsK) + 1) =
            ω.take (stage4Slot (cfg.getSp v0.2.1) (.w : Stage4Idx cfg.shape.numRoundsK) + 1) := by
          rw [List.take_take, Nat.min_eq_left (by omega)]
        rw [hTk] at hYp
        have hZ0 := (T.hZeroW _ _ Py_p Ps_p hYp).2.2.2 ⟨0, hm⟩
        have hSubEq := subMul_setU_eq_of_zero Py_p Ps_p (cfg.getSp v0.2.1).w ⟨0, hm⟩ αy βy αs βs
          hZ0.1 hZ0.2.1 hZ0.2.2.1 hZ0.2.2.2 (by simpa [← hPy, ← hPs, LinFunc.subMul] using hNz.1)
          (by simpa [← hPy, ← hPs, LinFunc.subMul] using hNz.2)
        rw [hPy, hPs, hSubEq] at hEv
        exact pairTower_downward_w T Py_p Ps_p hYp hEv
  | succ m ih =>
      intro hCur Py Ps hY hEv
      by_cases hNz : (Py.subMul (cfg.getSp v0.2.1).w Ps).uL ⟨m + 1, hm⟩ ≠ 0 ∨
          (Py.subMul (cfg.getSp v0.2.1).w Ps).uR ⟨m + 1, hm⟩ ≠ 0
      · have hLk := T.hLinkU ⟨m + 1, hm⟩ hCur _ _ Py Ps hY
        exact ⟨.u ⟨m + 1, hm⟩, Py, Ps, Or.inr hLk.1, hY, hNz, hEv⟩
      · rw [not_or, not_ne_iff, not_ne_iff] at hNz
        have hLk := T.hLinkU ⟨m + 1, hm⟩ hCur _ _ Py Ps hY
        have hRun' : runView pp detProver
            (ω.take (stage4Slot (cfg.getSp v0.2.1) (.u ⟨m + 1, hm⟩) + 1) ++
             ω.drop (stage4Slot (cfg.getSp v0.2.1) (.u ⟨m + 1, hm⟩) + 1)) = some v0 := by
          rw [List.take_append_drop]; exact hRun
        obtain ⟨Py_p, Ps_p, αy, βy, αs, βs, hYp, hPy, hPs⟩ := hLk.2 _ v0 hRun' rfl
        simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceDIte, Nat.add_sub_cancel] at hYp
        have hSlLt := stage4Slot_strict_mono cfg hRun
          (r₁ := (.u ⟨m, by omega⟩ : Stage4Idx cfg.shape.numRoundsK)) (r₂ := .u ⟨m + 1, hm⟩) (by simp [Stage4Idx.rank])
        have hTk : (ω.take (stage4Slot (cfg.getSp v0.2.1) (.u ⟨m + 1, hm⟩) + 1)).take
            (stage4Slot (cfg.getSp v0.2.1) (.u ⟨m, by omega⟩ : Stage4Idx cfg.shape.numRoundsK) + 1) =
            ω.take (stage4Slot (cfg.getSp v0.2.1) (.u ⟨m, by omega⟩ : Stage4Idx cfg.shape.numRoundsK) + 1) := by
          rw [List.take_take, Nat.min_eq_left (by omega)]
        rw [hTk] at hYp
        have hZp := (T.hZeroU ⟨m, by omega⟩ _ _ Py_p Ps_p hYp).2.2 ⟨m + 1, hm⟩ (by simp)
        have hSubEq := subMul_setU_eq_of_zero Py_p Ps_p (cfg.getSp v0.2.1).w ⟨m + 1, hm⟩ αy βy αs βs
          hZp.1 hZp.2.1 hZp.2.2.1 hZp.2.2.2 (by simpa [← hPy, ← hPs, LinFunc.subMul] using hNz.1)
          (by simpa [← hPy, ← hPs, LinFunc.subMul] using hNz.2)
        rw [hPy, hPs, hSubEq] at hEv
        exact ih (by omega) (by simp only at hCur ⊢; omega) Py_p Ps_p hYp hEv

lemma pairTower_downward_c {arity Q : Nat} {UserH F : Type} [FieldModel F]
    {pp : PublicParams arity UserH}
    {detProver : OracleComp NovaROSpec (Nat × Vector VestaFp arity × CompressedSNARK arity)}
    {hQ : OracleComp.IsQueryBoundP detProver (fun _ => True) Q}
    {cfg : BranchCfg F pp detProver hQ}
    (T : PairTower cfg (cfg.shape.numRoundsK + 1))
    {ω : List NovaROAns} {v0 : BoundaryRunView arity}
    (hRun : runView pp detProver ω = some v0)
    (Py Ps : LinFunc F cfg.shape.numRoundsK)
    (hY : T.Y .c (stage4Slot (cfg.getSp v0.2.1) (.c : Stage4Idx cfg.shape.numRoundsK))
      (ω.take (stage4Slot (cfg.getSp v0.2.1) (.c : Stage4Idx cfg.shape.numRoundsK) + 1)) = some (Py, Ps))
    (hcNe : (cfg.getSp v0.2.1).c ≠ 0)
    (hEv : evalLinFuncBase (Py.subMul (cfg.getSp v0.2.1).w Ps) (cfg.getSp v0.2.1) = 0) :
    pairBasePred cfg T.Y ω v0 := by
  by_cases hC : (Py.subMul (cfg.getSp v0.2.1).w Ps).cInv ≠ 0
  · have hLk := T.hLinkC rfl _ _ Py Ps hY
    exact ⟨.c, Py, Ps, Or.inr hLk.1, hY, ⟨hC, hcNe⟩, hEv⟩
  · have hC0 : (Py.subMul (cfg.getSp v0.2.1).w Ps).cInv = 0 := not_ne_iff.mp hC
    have hLk := T.hLinkC rfl _ _ Py Ps hY
    have hRun' : runView pp detProver
        (ω.take (stage4Slot (cfg.getSp v0.2.1) (.c : Stage4Idx cfg.shape.numRoundsK) + 1) ++
         ω.drop (stage4Slot (cfg.getSp v0.2.1) (.c : Stage4Idx cfg.shape.numRoundsK) + 1)) = some v0 := by
      rw [List.take_append_drop]; exact hRun
    obtain ⟨Py_p, Ps_p, γy, γs, hYp, hPy, hPs⟩ := hLk.2 _ v0 hRun' rfl
    have hkPos := cfg.hkPos
    have hSlLt := stage4Slot_strict_mono cfg hRun
      (r₁ := (.u ⟨cfg.shape.numRoundsK - 1, by omega⟩ : Stage4Idx cfg.shape.numRoundsK))
      (r₂ := .c) (by simp [Stage4Idx.rank]; omega)
    have hTk : (ω.take (stage4Slot (cfg.getSp v0.2.1) (.c : Stage4Idx cfg.shape.numRoundsK) + 1)).take
        (stage4Slot (cfg.getSp v0.2.1) (.u ⟨cfg.shape.numRoundsK - 1, by omega⟩ : Stage4Idx cfg.shape.numRoundsK) + 1) =
        ω.take (stage4Slot (cfg.getSp v0.2.1) (.u ⟨cfg.shape.numRoundsK - 1, by omega⟩ : Stage4Idx cfg.shape.numRoundsK) + 1) := by
      rw [List.take_take, Nat.min_eq_left (by omega)]
    rw [hTk] at hYp
    have hZp := T.hZeroU ⟨cfg.shape.numRoundsK - 1, by omega⟩ _ _ Py_p Ps_p hYp
    have hSubEq := subMul_setC_eq_of_zero Py_p Ps_p (cfg.getSp v0.2.1).w γy γs hZp.1 hZp.2.1
      (by simpa [hPy, hPs, LinFunc.subMul, LinFunc.setC] using hC0)
    rw [hPy, hPs, hSubEq] at hEv
    exact pairTower_downward_u T hRun ⟨cfg.shape.numRoundsK - 1, by omega⟩ (by simp only; omega) Py_p Ps_p hYp hEv

/-- Active term of the `stage4SolveW` pair-functional descent at level `cur` (`0 ≤ cur ≤ k`). -/
noncomputable def pairActiveTerm {arity Q : Nat} {UserH F : Type} [FieldModel F]
    {pp : PublicParams arity UserH}
    {detProver : OracleComp NovaROSpec (Nat × Vector VestaFp arity × CompressedSNARK arity)}
    {hQ : OracleComp.IsQueryBoundP detProver (fun _ => True) Q}
    (cfg : BranchCfg F pp detProver hQ) (B : Nat)
    (cur : Nat) (hCur : cur ≤ cfg.shape.numRoundsK)
    (Y : Stage4Idx cfg.shape.numRoundsK → Nat → List NovaROAns →
      Option (LinFunc F cfg.shape.numRoundsK × LinFunc F cfg.shape.numRoundsK))
    (ω : List NovaROAns) : ℝ≥0∞ :=
  let N_max := Q + boundaryVerQueryBound pp
  let k := cfg.shape.numRoundsK
  let r_prev : Stage4Idx k := if h0 : cur = 0 then .w else .u ⟨cur - 1, by omega⟩
  match runView pp detProver ω with
  | none => 0
  | some v0 =>
      let sp0 := cfg.getSp v0.2.1
      let b_prev := stage4Slot sp0 r_prev
      let vComb0 := (cfg.getWUEU v0.1).1 + sp0.alpha * (cfg.getWUEU v0.1).2
      letI : Decidable (cur = 0 ∨ ¬ proverFinishedBy detProver (ω.take (b_prev + 1)) b_prev) :=
        Classical.propDecidable _
      if cur = 0 ∨ ¬ proverFinishedBy detProver (ω.take (b_prev + 1)) b_prev then
        match Y r_prev b_prev (ω.take (b_prev + 1)) with
        | none => 0
        | some (Py, Ps) =>
            Pr{let x ← (evalPureRew pp detProver N_max
              (stage4SolveU pp.shapePrimary pp.shapeSecondary k cfg.getSp cfg.getZ12 cfg.getWUEU B (k - cur) v0))}[
              (match x.1 with
               | some o => (o.y + evalLinFunc Py o == 0) && (sVal sp0.rU vComb0 o + evalLinFunc Ps o == 0)
               | none => false) = true]
      else 0

/-- Exited term of the `stage4SolveW` pair-functional descent at level `cur` (`0 ≤ cur ≤ k + 1`). -/
noncomputable def pairExitedTerm {arity Q : Nat} {UserH F : Type} [FieldModel F]
    {pp : PublicParams arity UserH}
    {detProver : OracleComp NovaROSpec (Nat × Vector VestaFp arity × CompressedSNARK arity)}
    {hQ : OracleComp.IsQueryBoundP detProver (fun _ => True) Q}
    (cfg : BranchCfg F pp detProver hQ)
    (cur : Nat) (hCur : cur ≤ cfg.shape.numRoundsK + 1)
    (Y : Stage4Idx cfg.shape.numRoundsK → Nat → List NovaROAns →
      Option (LinFunc F cfg.shape.numRoundsK × LinFunc F cfg.shape.numRoundsK))
    (ω : List NovaROAns) : ℝ≥0∞ :=
  let k := cfg.shape.numRoundsK
  if h0 : cur = 0 then 0
  else
    match runView pp detProver ω with
    | none => 0
    | some v0 =>
        let r_cut : Stage4Idx k := if h : cur = k + 1 then .c else .u ⟨cur - 1, by omega⟩
        let b_cut := stage4Slot (cfg.getSp v0.2.1) r_cut
        letI : Decidable (proverFinishedBy detProver (ω.take (b_cut + 1)) b_cut ∧ pairBasePred cfg Y ω v0) :=
          Classical.propDecidable _
        if proverFinishedBy detProver (ω.take (b_cut + 1)) b_cut ∧ pairBasePred cfg Y ω v0 then 1 else 0

/-- One telescoping descent step `cur → cur + 1` for `cur < k` in `stage4SolveW`. -/
lemma pairTower_step_u {arity Q : Nat} {UserH F : Type} [FieldModel F]
    {pp : PublicParams arity UserH}
    {detProver : OracleComp NovaROSpec (Nat × Vector VestaFp arity × CompressedSNARK arity)}
    {hQ : OracleComp.IsQueryBoundP detProver (fun _ => True) Q}
    (cfg : BranchCfg F pp detProver hQ) (B : Nat)
    (cur : Nat) (hCur : cur < cfg.shape.numRoundsK)
    (T : PairTower cfg cur) :
    let N_max := Q + boundaryVerQueryBound pp
    let : MeasurableSpace (List NovaROAns) := ⊤
    ∃ T' : PairTower cfg (cur + 1),
      (∫⁻ ω : List NovaROAns, pairExitedTerm cfg cur (by omega) T.Y ω ∂𝒟[sampleTape NovaROAns N_max]) +
      (∫⁻ ω : List NovaROAns, pairActiveTerm cfg B cur (le_of_lt hCur) T.Y ω ∂𝒟[sampleTape NovaROAns N_max]) ≤
      (∫⁻ ω : List NovaROAns, pairExitedTerm cfg (cur + 1) (by omega) T'.Y ω ∂𝒟[sampleTape NovaROAns N_max]) +
      (∫⁻ ω : List NovaROAns, pairActiveTerm cfg B (cur + 1) (Nat.succ_le_of_lt hCur) T'.Y ω ∂𝒟[sampleTape NovaROAns N_max]) := by
  classical
  dsimp only
  let N_max := Q + boundaryVerQueryBound pp
  let k := cfg.shape.numRoundsK
  have hQG := detCompressedSNARKROMGame_isQueryBoundP pp detProver hQ
  let : MeasurableSpace (List NovaROAns) := ⊤
  let γ := (LinFunc F k × LinFunc F k) × (Array F × F)
  let : MeasurableSpace (Option γ) := ⊤
  let r_cur : Fin k := ⟨cur, hCur⟩
  let r_prev : Stage4Idx k := if h0 : cur = 0 then .w else .u ⟨cur - 1, by omega⟩
  let rem : Nat := k - 1 - cur
  have hRemEq : k - cur = rem + 1 := by omega
  have hJIdx : k - 1 - rem = cur := by omega
  let slotOf : BoundaryRunView arity → Nat := fun v => (cfg.getSp v.2.1).uSlots.getD cur 0
  let ok : Nat → BoundaryRunView arity → Bool := fun b v =>
    decide (cur < (cfg.getSp v.2.1).uSlots.length) && ((cfg.getSp v.2.1).uSlots.getD cur 0 == b)
  let cont : BoundaryRunView arity → BoundaryRewindM arity (Option (Stage4LinOut F (2 ^ k) k)) :=
    stage4SolveU pp.shapePrimary pp.shapeSecondary k cfg.getSp cfg.getZ12 cfg.getWUEU B rem
  let outerDist : BoundaryRunView arity → ProbComp (Option γ) := fun v0 =>
    let sp0 := cfg.getSp v0.2.1
    let b_prev := stage4Slot sp0 r_prev
    let b_next := sp0.uSlots.getD cur 0
    let vComb0 := (cfg.getWUEU v0.1).1 + sp0.alpha * (cfg.getWUEU v0.1).2
    if ¬ proverFinishedBy detProver (v0.2.2.2.take (b_next + 1)) b_next ∧ b_prev < b_next ∧ b_next < v0.2.2.2.length then
      match T.Y r_prev b_prev (v0.2.2.2.take (b_prev + 1)) with
      | none => pure none
      | some (Py, Ps) =>
          evalPureRew pp detProver N_max (cont v0) >>= fun x0 =>
            match x0.1 with
            | none => pure none
            | some o0 =>
                evalPureRew pp detProver N_max
                  (VCVio.Algorithms.FirstSuccess.run
                    (stage4RerunAt pp.shapePrimary pp.shapeSecondary (v0.2.2.2.take (b_next + 1))
                      (ok b_next) cont) B) >>= fun x1 =>
                  match x1.1 with
                  | none => pure none
                  | some o1 =>
                      let x0v := o0.uL.getD cur 0; let y0v := o0.uR.getD cur 0
                      let x1v := o1.uL.getD cur 0; let y1v := o1.uR.getD cur 0
                      let d01 := x0v * y1v - x1v * y0v
                      if d01 == 0 then pure none
                      else
                        let vy0 := o0.y + evalLinFunc Py o0; let vy1 := o1.y + evalLinFunc Py o1
                        let vs0 := sVal sp0.rU vComb0 o0 + evalLinFunc Ps o0
                        let vs1 := sVal sp0.rU vComb0 o1 + evalLinFunc Ps o1
                        let αy := (y0v * vy1 - y1v * vy0) * d01⁻¹
                        let βy := (x1v * vy0 - x0v * vy1) * d01⁻¹
                        let αs := (y0v * vs1 - y1v * vs0) * d01⁻¹
                        let βs := (x1v * vs0 - x0v * vs1) * d01⁻¹
                        pure (some ((Py.setU r_cur αy βy, Ps.setU r_cur αs βs), (sp0.rU, vComb0)))
    else pure none
  let valid : Nat → List NovaROAns → γ → Prop := fun b pref g =>
    let Py' := g.1.1; let Ps' := g.1.2; let rU' := g.2.1; let vComb' := g.2.2
    ¬ proverFinishedBy detProver pref b ∧
    (Py'.cInv = 0 ∧ Ps'.cInv = 0 ∧
      ∀ i : Fin k, cur < i.val → Py'.uL i = 0 ∧ Py'.uR i = 0 ∧ Ps'.uL i = 0 ∧ Ps'.uR i = 0) ∧
    ∀ tail v, runView pp detProver (pref ++ tail) = some v →
      stage4Slot (cfg.getSp v.2.1) (.u r_cur) = b →
      rU' = (cfg.getSp v.2.1).rU ∧
      vComb' = (cfg.getWUEU v.1).1 + (cfg.getSp v.2.1).alpha * (cfg.getWUEU v.1).2 ∧
      let b_prev := stage4Slot (cfg.getSp v.2.1) r_prev
      ∃ Py_p Ps_p αy βy αs βs, T.Y r_prev b_prev (pref.take (b_prev + 1)) = some (Py_p, Ps_p) ∧
        Py' = Py_p.setU r_cur αy βy ∧ Ps' = Ps_p.setU r_cur αs βs
  let bad : γ → Stage4LinOut F (2 ^ k) k → Bool := fun g o =>
    (o.y + evalLinFunc g.1.1 o == 0) && (sVal g.2.1 g.2.2 o + evalLinFunc g.1.2 o == 0)
  have hOuterLe : ∀ v0, ok (slotOf v0) v0 = true →
      Pr{let y ← outerDist v0}[y.isSome] ≤ Pr{let x ← evalPureRew pp detProver N_max (cont v0)}[x.1.isSome] := by
    intro v0 _
    dsimp only [outerDist]
    split_ifs
    · cases T.Y r_prev (stage4Slot (cfg.getSp v0.2.1) r_prev)
        (v0.2.2.2.take (stage4Slot (cfg.getSp v0.2.1) r_prev + 1)) with
      | none => simp
      | some p => exact prEvent_bind_option_isSome_le _ _ (fun _ => rfl)
    · simp
  obtain ⟨yStar, hyValid, hSup⟩ := ack_firstSuccess_sup_le hQG slotOf ok
    (fun b v h => (by simpa [ok, slotOf, Bool.and_eq_true] using h : _ ∧ _).2)
    cont outerDist hOuterLe valid bad B
  let Y' : Stage4Idx k → Nat → List NovaROAns → Option (LinFunc F k × LinFunc F k) :=
    Function.update T.Y (.u r_cur) (fun b pref => (yStar b pref).map Prod.fst)
  have hY'Ne : ∀ r : Stage4Idx k, r ≠ .u r_cur → Y' r = T.Y r := fun r hr => Function.update_of_ne hr _ _
  have hY'At : Y' (.u r_cur) = fun b pref => (yStar b pref).map Prod.fst := Function.update_self (.u r_cur) _ T.Y
  have hBaseMono : ∀ ω v0, pairBasePred cfg T.Y ω v0 → pairBasePred cfg Y' ω v0 := by
    intro ω v0 ⟨r, Py, Ps, hC, hY, hNz, hEv⟩
    have hNeCur : r ≠ .u r_cur := by
      intro hEq; subst hEq
      rw [T.hNoneAbove (.u r_cur) le_rfl] at hY; cases hY
    exact ⟨r, Py, Ps, hC, by rw [hY'Ne r hNeCur]; exact hY, hNz, hEv⟩
  let hT' : PairTower cfg (cur + 1) := {
    Y := Y'
    hZeroW := fun b pref Py Ps hY => by
      rw [hY'Ne .w (by intro h; cases h)] at hY
      exact T.hZeroW b pref Py Ps hY
    hZeroU := fun idx b pref Py Ps hY => by
      by_cases hEq : idx = r_cur
      · subst hEq; rw [hY'At] at hY; dsimp only at hY
        cases hYs : yStar b pref with
        | none => rw [hYs] at hY; cases hY
        | some g =>
            rw [hYs, Option.map_some, Option.some.injEq] at hY
            have hv := (hyValid b pref g hYs).2.1
            rcases g with ⟨⟨Py', Ps'⟩, _⟩
            injection hY with h1 h2; subst h1; subst h2; exact hv
      · rw [hY'Ne (.u idx) (fun h => hEq (Stage4Idx.u.inj h))] at hY
        exact T.hZeroU idx b pref Py Ps hY
    hLinkU := fun idx hIdxLt b pref Py Ps hY => by
      by_cases hEq : idx = r_cur
      · subst hEq; rw [hY'At] at hY; dsimp only at hY
        cases hYs : yStar b pref with
        | none => rw [hYs] at hY; cases hY
        | some g =>
            rw [hYs, Option.map_some, Option.some.injEq] at hY
            have hv := hyValid b pref g hYs
            rcases g with ⟨⟨Py', Ps'⟩, _⟩
            injection hY with h1 h2; subst h1; subst h2
            refine ⟨hv.1, fun tail v hRV hSl => ?_⟩
            obtain ⟨_, _, Py_p, Ps_p, αy, βy, αs, βs, hYp, hPy, hPs⟩ := hv.2.2 tail v hRV hSl
            have hNeR : r_prev ≠ .u r_cur := by
              dsimp only [r_prev, r_cur]
              split_ifs with h0
              · intro h; cases h
              · intro h; have := congrArg Fin.val (Stage4Idx.u.inj h); dsimp only at this; omega
            exact ⟨Py_p, Ps_p, αy, βy, αs, βs, by rw [hY'Ne r_prev hNeR]; exact hYp, hPy, hPs⟩
      · have hLtCur : idx.val < cur := by
          have := Fin.val_ne_of_ne hEq; dsimp only [r_cur] at this; omega
        rw [hY'Ne (.u idx) (fun h => hEq (Stage4Idx.u.inj h))] at hY
        have hLk := T.hLinkU idx hLtCur b pref Py Ps hY
        refine ⟨hLk.1, fun tail v hRV hSl => ?_⟩
        obtain ⟨Py_p, Ps_p, αy, βy, αs, βs, hYp, hPy, hPs⟩ := hLk.2 tail v hRV hSl
        have hNeR : (if _ : idx.val = 0 then (Stage4Idx.w : Stage4Idx k) else .u ⟨idx.val - 1, by omega⟩) ≠ .u r_cur := by
          split_ifs
          · intro h; cases h
          · intro h; have := congrArg Fin.val (Stage4Idx.u.inj h); dsimp only [r_cur] at this; omega
        exact ⟨Py_p, Ps_p, αy, βy, αs, βs, by rw [hY'Ne _ hNeR]; exact hYp, hPy, hPs⟩
    hLinkC := fun hEq => by omega
    hNoneAbove := fun r hr b pref => by
      have hNeCur : r ≠ .u r_cur := by
        intro hEq; subst hEq; dsimp only [r_cur] at hr; omega
      rw [hY'Ne r hNeCur]
      refine T.hNoneAbove r ?_ b pref
      cases r with
      | w => exact False.elim hr
      | u idx => dsimp only at hr ⊢; omega
      | c => dsimp only at hr ⊢; omega
  }
  refine ⟨hT', ?_⟩
  let activeLt : List NovaROAns → ℝ≥0∞ := fun ω =>
    match runView pp detProver ω with
    | none => 0
    | some v0 =>
        if ok (slotOf v0) v0 = true ∧ slotOf v0 < v0.2.2.2.length then
          ∫⁻ y : Option γ,
            (match y with
             | none => 0
             | some yv =>
                 letI : Decidable (valid (slotOf v0) (v0.2.2.2.take (slotOf v0 + 1)) yv) :=
                   Classical.propDecidable _
                 if valid (slotOf v0) (v0.2.2.2.take (slotOf v0 + 1)) yv then
                   Pr{let x ← (evalPureRew pp detProver N_max
                     (VCVio.Algorithms.FirstSuccess.run
                       (stage4RerunAt pp.shapePrimary pp.shapeSecondary
                         (v0.2.2.2.take (slotOf v0 + 1)) (ok (slotOf v0)) cont) B))}[
                     (match x.1 with | some a => bad yv a | none => false) = true]
                 else 0)
            ∂𝒟[outerDist v0]
        else 0
  have hPrevRank : r_prev.rank < (Stage4Idx.u r_cur).rank := by
    dsimp only [r_prev, r_cur]
    split_ifs with h0
    · simp [Stage4Idx.rank]
    · simp [Stage4Idx.rank]; omega
  have hPtMain : ∀ ω ∈ support (sampleTape NovaROAns N_max),
      pairExitedTerm cfg cur (by omega) T.Y ω +
      pairActiveTerm cfg B cur (le_of_lt hCur) T.Y ω ≤
      pairExitedTerm cfg (cur + 1) (by omega) Y' ω + activeLt ω := by
    intro ω hω
    have hLen : ω.length = N_max := sampleTape_length NovaROAns N_max hω
    cases hRV : runView pp detProver ω with
    | none => simp [pairExitedTerm, pairActiveTerm, activeLt, hRV]
    | some v0 =>
        have hSz := stage4_view_sizes_nonZero cfg hRV
        have hTake := runView_ans_take_eq pp detProver hQG hLen hRV
        have hPrevLtNext := stage4Slot_strict_mono cfg hRV hPrevRank
        have hNextLtAns := stage4Slot_lt_ans_len cfg hRV (.u r_cur)
        have hNextLt : slotOf v0 < v0.2.2.2.length := Nat.lt_of_succ_lt hNextLtAns
        have hPrevLt : stage4Slot (cfg.getSp v0.2.1) r_prev < slotOf v0 := hPrevLtNext
        have hTkNext : v0.2.2.2.take (slotOf v0 + 1) = ω.take (slotOf v0 + 1) :=
          hTake.2 (slotOf v0 + 1) (by omega)
        have hTkPrev : v0.2.2.2.take (stage4Slot (cfg.getSp v0.2.1) r_prev + 1) =
            ω.take (stage4Slot (cfg.getSp v0.2.1) r_prev + 1) :=
          hTake.2 _ (by omega)
        by_cases hFinNext : proverFinishedBy detProver (ω.take (slotOf v0 + 1)) (slotOf v0)
        · have hExLe : pairExitedTerm cfg cur (by omega) T.Y ω +
              pairActiveTerm cfg B cur (le_of_lt hCur) T.Y ω ≤
              pairExitedTerm cfg (cur + 1) (by omega) Y' ω := by
            by_cases hOldCut : cur ≠ 0 ∧
                proverFinishedBy detProver (ω.take (stage4Slot (cfg.getSp v0.2.1) r_prev + 1))
                  (stage4Slot (cfg.getSp v0.2.1) r_prev)
            · have hAct0 : pairActiveTerm cfg B cur (le_of_lt hCur) T.Y ω = 0 := by
                dsimp only [pairActiveTerm]; rw [hRV]; dsimp only
                rw [ite_eq_right_of_eq_false _ _ (eq_false (not_or.mpr ⟨hOldCut.1, not_not.mpr hOldCut.2⟩))]
              rw [hAct0, add_zero]
              dsimp only [pairExitedTerm]
              simp only [hOldCut.1, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceDIte, hRV,
                show ¬ cur = cfg.shape.numRoundsK + 1 by omega,
                show ¬ cur + 1 = cfg.shape.numRoundsK + 1 by omega, Nat.add_sub_cancel]
              split_ifs with h1 h2
              · exact le_rfl
              · exact absurd ⟨hFinNext, hBaseMono ω v0 h1.2⟩ h2
              · exact bot_le
              · exact le_rfl
            · have hEx0 : pairExitedTerm cfg cur (by omega) T.Y ω = 0 := by
                dsimp only [pairExitedTerm]
                by_cases hC0 : cur = 0
                · simp only [hC0, ↓reduceDIte]
                · simp only [hC0, ↓reduceDIte, hRV, show ¬ cur = cfg.shape.numRoundsK + 1 by omega]
                  have hNotFinPrev : ¬ proverFinishedBy detProver
                      (ω.take (stage4Slot (cfg.getSp v0.2.1) r_prev + 1))
                      (stage4Slot (cfg.getSp v0.2.1) r_prev) :=
                    fun h => hOldCut ⟨hC0, h⟩
                  have hRPrevEq : r_prev = .u ⟨cur - 1, by omega⟩ := by dsimp only [r_prev]; simp only [hC0, ↓reduceDIte]
                  rw [hRPrevEq] at hNotFinPrev
                  split_ifs with h
                  · exact absurd h.1 hNotFinPrev
                  · rfl
              rw [hEx0, zero_add]
              dsimp only [pairActiveTerm, pairExitedTerm]
              simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceDIte, hRV,
                show ¬ cur + 1 = cfg.shape.numRoundsK + 1 by omega, Nat.add_sub_cancel]
              by_cases hCond : cur = 0 ∨ ¬ proverFinishedBy detProver
                  (ω.take (stage4Slot (cfg.getSp v0.2.1) r_prev + 1)) (stage4Slot (cfg.getSp v0.2.1) r_prev)
              · rw [ite_eq_left_of_eq_true _ _ (eq_true hCond)]
                by_cases hEx1 : proverFinishedBy detProver
                    (ω.take (stage4Slot (cfg.getSp v0.2.1) (.u ⟨cur, hCur⟩) + 1))
                    (stage4Slot (cfg.getSp v0.2.1) (.u ⟨cur, hCur⟩)) ∧ pairBasePred cfg Y' ω v0
                · rw [ite_eq_left_of_eq_true _ _ (eq_true hEx1)]
                  cases T.Y r_prev (stage4Slot (cfg.getSp v0.2.1) r_prev)
                      (ω.take (stage4Slot (cfg.getSp v0.2.1) r_prev + 1)) with
                  | none => exact bot_le
                  | some p => exact prEvent_le_one _
                · rw [ite_eq_right_of_eq_false _ _ (eq_false hEx1)]
                  cases hY : T.Y r_prev (stage4Slot (cfg.getSp v0.2.1) r_prev)
                      (ω.take (stage4Slot (cfg.getSp v0.2.1) r_prev + 1)) with
                  | none => exact le_rfl
                  | some p =>
                      dsimp only
                      rcases p with ⟨Py, Ps⟩
                      let _ : MeasurableSpace (Option (Stage4LinOut F (2 ^ k) k) × Nat) := ⊤
                      rw [prEvent_eq_evalDist_of_discrete]
                      refine le_of_eq (MeasureTheory.measure_mono_null
                        (t := (support (evalPureRew pp detProver N_max
                          (stage4SolveU pp.shapePrimary pp.shapeSecondary k cfg.getSp cfg.getZ12 cfg.getWUEU B (k - cur) v0)))ᶜ)
                        ?_ ?_)
                      · intro x hx hSupp
                        rw [Set.mem_ofPred_eq] at hx
                        cases hx1 : x.1 with
                        | none => rw [hx1] at hx; cases hx
                        | some o =>
                            rw [hx1] at hx
                            simp only [Bool.and_eq_true, beq_iff_eq] at hx
                            have hZPair : Py.cInv = 0 ∧ Ps.cInv = 0 ∧
                                (∀ i : Fin k, k - (k - cur) ≤ i.val → Py.uL i = 0 ∧ Py.uR i = 0 ∧ Ps.uL i = 0 ∧ Ps.uR i = 0) := by
                              dsimp only [r_prev] at hY
                              split_ifs at hY with h0
                              · have hZ := T.hZeroW _ _ Py Ps hY
                                exact ⟨hZ.2.1, hZ.2.2.1, fun i _ => hZ.2.2.2 i⟩
                              · have hZ := T.hZeroU ⟨cur - 1, by omega⟩ _ _ Py Ps hY
                                exact ⟨hZ.1, hZ.2.1, fun i hi => hZ.2.2 i (by simp only; omega)⟩
                            have hBase0 := evalPair_implies_base_of_ge_qp cfg B (rem := k - cur) (by omega)
                              hLen hRV hFinNext (by
                                dsimp only [slotOf]
                                simp only [show ¬ k - cur = 0 by omega, ↓reduceIte,
                                  show cfg.shape.numRoundsK - (k - cur) = cur by omega]
                                exact le_rfl)
                              hSupp hx1 Py Ps
                              (fun i hi => ⟨(hZPair.2.2 i hi).1, (hZPair.2.2 i hi).2.1⟩) hZPair.1
                              (fun i hi => ⟨(hZPair.2.2 i hi).2.2.1, (hZPair.2.2 i hi).2.2.2⟩) hZPair.2.1
                              hx.1 hx.2
                            have hBP : pairBasePred cfg T.Y ω v0 := by
                              dsimp only [r_prev] at hY
                              split_ifs at hY with h0
                              · exact pairTower_downward_w T Py Ps hY hBase0
                              · exact pairTower_downward_u T hRV ⟨cur - 1, by omega⟩ (by simp only; omega) Py Ps hY hBase0
                            exact hEx1 ⟨hFinNext, hBaseMono ω v0 hBP⟩
                      · have hAe := evalDist.ae_of_forall_mem_support
                          (evalPureRew pp detProver N_max
                            (stage4SolveU pp.shapePrimary pp.shapeSecondary k cfg.getSp cfg.getZ12 cfg.getWUEU B (k - cur) v0))
                          (fun x => x ∈ support _) MeasurableSet.of_discrete (fun _ h => h)
                        rwa [MeasureTheory.ae_iff] at hAe
              · rw [ite_eq_right_of_eq_false _ _ (eq_false hCond)]; exact bot_le
          exact le_trans hExLe le_self_add
        · have hNotFinPrev : ¬ proverFinishedBy detProver
              (ω.take (stage4Slot (cfg.getSp v0.2.1) r_prev + 1))
              (stage4Slot (cfg.getSp v0.2.1) r_prev) := by
            intro h
            have h1 := (proverFinishedBy_take_iff detProver).mp h
            exact hFinNext ((proverFinishedBy_take_iff detProver).mpr (le_trans h1 (le_of_lt hPrevLt)))
          have hEx0 : pairExitedTerm cfg cur (by omega) T.Y ω = 0 := by
            dsimp only [pairExitedTerm]
            by_cases hC0 : cur = 0
            · simp only [hC0, ↓reduceDIte]
            · simp only [hC0, ↓reduceDIte, hRV, show ¬ cur = cfg.shape.numRoundsK + 1 by omega]
              have hRPrevEq : r_prev = .u ⟨cur - 1, by omega⟩ := by dsimp only [r_prev]; simp only [hC0, ↓reduceDIte]
              rw [hRPrevEq] at hNotFinPrev
              split_ifs with h
              · exact absurd h.1 hNotFinPrev
              · rfl
          rw [hEx0, zero_add]
          refine le_trans ?_ le_add_self
          dsimp only [pairActiveTerm, activeLt]
          rw [hRV]; dsimp only
          have hOk0 : ok (slotOf v0) v0 = true := by simp [ok, slotOf, hSz.1, hCur]
          rw [ite_eq_left_of_eq_true _ _ (eq_true (Or.inr hNotFinPrev)),
            ite_eq_left_of_eq_true _ _ (eq_true ⟨hOk0, hNextLt⟩)]
          cases hY : T.Y r_prev (stage4Slot (cfg.getSp v0.2.1) r_prev)
              (ω.take (stage4Slot (cfg.getSp v0.2.1) r_prev + 1)) with
          | none => exact bot_le
          | some p =>
              dsimp only
              let _ : MeasurableSpace (Option (Stage4LinOut F (2 ^ k) k) × Nat) := ⊤
              rcases p with ⟨Py, Ps⟩
              set vComb0 := (cfg.getWUEU v0.1).1 + (cfg.getSp v0.2.1).alpha * (cfg.getWUEU v0.1).2
              have hGuard : ¬ proverFinishedBy detProver (v0.2.2.2.take (slotOf v0 + 1)) (slotOf v0) ∧
                  stage4Slot (cfg.getSp v0.2.1) r_prev < slotOf v0 ∧ slotOf v0 < v0.2.2.2.length :=
                ⟨by rw [hTkNext]; exact hFinNext, hPrevLt, hNextLt⟩
              have hOuterEq : outerDist v0 =
                  (evalPureRew pp detProver N_max (cont v0) >>= fun x0 =>
                    match x0.1 with
                    | none => pure none
                    | some o0 =>
                        evalPureRew pp detProver N_max
                          (VCVio.Algorithms.FirstSuccess.run
                            (stage4RerunAt pp.shapePrimary pp.shapeSecondary (v0.2.2.2.take (slotOf v0 + 1))
                              (ok (slotOf v0)) cont) B) >>= fun x1 =>
                          match x1.1 with
                          | none => pure none
                          | some o1 =>
                              let x0v := o0.uL.getD cur 0; let y0v := o0.uR.getD cur 0
                              let x1v := o1.uL.getD cur 0; let y1v := o1.uR.getD cur 0
                              let d01 := x0v * y1v - x1v * y0v
                              if d01 == 0 then pure none
                              else
                                let vy0 := o0.y + evalLinFunc Py o0; let vy1 := o1.y + evalLinFunc Py o1
                                let vs0 := sVal (cfg.getSp v0.2.1).rU vComb0 o0 + evalLinFunc Ps o0
                                let vs1 := sVal (cfg.getSp v0.2.1).rU vComb0 o1 + evalLinFunc Ps o1
                                let αy := (y0v * vy1 - y1v * vy0) * d01⁻¹
                                let βy := (x1v * vy0 - x0v * vy1) * d01⁻¹
                                let αs := (y0v * vs1 - y1v * vs0) * d01⁻¹
                                let βs := (x1v * vs0 - x0v * vs1) * d01⁻¹
                                pure (some ((Py.setU r_cur αy βy, Ps.setU r_cur αs βs), ((cfg.getSp v0.2.1).rU, vComb0)))) := by
                dsimp only [outerDist, slotOf, vComb0]
                rw [ite_eq_left_of_eq_true _ _ (eq_true hGuard), hTkPrev, hY]
              rw [hOuterEq, lintegral_evalDist_bind_of_discrete _ _ Measurable.of_discrete]
              have hUnf : stage4SolveU pp.shapePrimary pp.shapeSecondary k cfg.getSp cfg.getZ12 cfg.getWUEU B (k - cur) v0 =
                  (do
                    match ← cont v0 with
                    | none => pure none
                    | some o0 =>
                        let trial := stage4RerunAt pp.shapePrimary pp.shapeSecondary
                          (v0.2.2.2.take (slotOf v0 + 1)) (ok (slotOf v0)) cont
                        match ← VCVio.Algorithms.FirstSuccess.run trial B with
                        | none => pure none
                        | some o1 =>
                            let x0 := o0.uL.getD cur 0; let y0 := o0.uR.getD cur 0
                            let x1 := o1.uL.getD cur 0; let y1 := o1.uR.getD cur 0
                            let det01 := x0 * y1 - x1 * y0
                            if det01 == 0 then pure none
                            else
                              match ← VCVio.Algorithms.FirstSuccess.run trial B with
                              | none => pure none
                              | some o2 =>
                                  let x2 := o2.uL.getD cur 0; let y2 := o2.uR.getD cur 0
                                  let det12 := x1 * y2 - x2 * y1
                                  let det20 := x2 * y0 - x0 * y2
                                  let det := det12 + det20 + det01
                                  if det == 0 then pure none
                                  else
                                    let invDet := det⁻¹
                                    let m0 := det12 * invDet
                                    let m1 := det20 * invDet
                                    let m2 := det01 * invDet
                                    pure (some (stage4LinComb3Out (2 ^ k) k m0 o0 m1 o1 m2 o2))) := by
                rw [hRemEq]; dsimp only [stage4SolveU]
                have hCond : (!(rem < k && (k - 1 - rem) < (cfg.getSp v0.2.1).uSlots.length &&
                    (cfg.getSp v0.2.1).uSlots.getD (k - 1 - rem) 0 < v0.2.2.2.length)) = false := by
                  simp only [Bool.not_eq_false', Bool.and_eq_true, decide_eq_true_eq]
                  refine ⟨⟨by omega, by rw [hJIdx, hSz.1]; exact hCur⟩, by rw [hJIdx]; exact hNextLt⟩
                rw [hCond]
                simp only [Bool.false_eq_true, ↓reduceIte, hJIdx]
                rfl
              rw [hUnf, evalPureRew_bind, prEvent_bind_eq_lintegral_of_discrete]
              refine MeasureTheory.lintegral_mono_ae
                (evalDist.ae_of_forall_mem_support _ _ MeasurableSet.of_discrete fun x0 hx0Sup => ?_)
              cases hx0 : x0.1 with
              | none =>
                  dsimp only; rw [evalPureRew_pure, prEvent_map_eq]; simp
              | some o0 =>
                  dsimp only
                  have hSzO0 := stage4SolveU_support_sizes pp detProver k cfg.getSp cfg.getZ12 cfg.getWUEU B rem v0 hx0Sup hx0
                  rw [prEvent_map_eq, evalPureRew_bind, prEvent_bind_eq_lintegral_of_discrete,
                    lintegral_evalDist_bind_of_discrete _ _ Measurable.of_discrete]
                  refine MeasureTheory.lintegral_mono_ae
                    (evalDist.ae_of_forall_mem_support _ _ MeasurableSet.of_discrete fun x1 hx1Sup => ?_)
                  cases hx1 : x1.1 with
                  | none =>
                      dsimp only; rw [evalPureRew_pure, prEvent_map_eq]; simp
                  | some o1 =>
                      dsimp only
                      have hSzO1 : o1.a.size = 2 ^ k := by
                        rw [evalPureRew_firstSuccess] at hx1Sup
                        obtain ⟨n1, hT1⟩ := mem_support_attemptRun_some hx1Sup hx1
                        rw [hTkNext] at hT1
                        have hPLen : (ω.take (slotOf v0 + 1)).length = slotOf v0 + 1 := List.length_take_of_le (by omega)
                        obtain ⟨_, v1, _, _, _, _, hC1⟩ :=
                          mem_support_evalPureRew_stage4RerunAt_len pp detProver hQG hPLen (by omega) _ _ hT1 rfl
                        exact (stage4SolveU_support_sizes pp detProver k cfg.getSp cfg.getZ12 cfg.getWUEU B rem v1 hC1 rfl).1
                      set x0v := o0.uL.getD cur 0; set y0v := o0.uR.getD cur 0
                      set x1v := o1.uL.getD cur 0; set y1v := o1.uR.getD cur 0
                      set d01 := x0v * y1v - x1v * y0v
                      by_cases hd01 : d01 == 0
                      · simp only [hd01, ↓reduceIte, prEvent_map_eq, evalPureRew_pure, evalDist_pure]; simp
                      · simp only [hd01, Bool.false_eq_true, ↓reduceIte, evalDist_pure,
                          MeasureTheory.lintegral_dirac' _ Measurable.of_discrete]
                        set vy0 := o0.y + evalLinFunc Py o0; set vy1 := o1.y + evalLinFunc Py o1
                        set vs0 := sVal (cfg.getSp v0.2.1).rU vComb0 o0 + evalLinFunc Ps o0
                        set vs1 := sVal (cfg.getSp v0.2.1).rU vComb0 o1 + evalLinFunc Ps o1
                        set αy := (y0v * vy1 - y1v * vy0) * d01⁻¹
                        set βy := (x1v * vy0 - x0v * vy1) * d01⁻¹
                        set αs := (y0v * vs1 - y1v * vs0) * d01⁻¹
                        set βs := (x1v * vs0 - x0v * vs1) * d01⁻¹
                        have hZPrev : Py.cInv = 0 ∧ Ps.cInv = 0 ∧
                            ∀ i : Fin k, cur ≤ i.val → Py.uL i = 0 ∧ Py.uR i = 0 ∧ Ps.uL i = 0 ∧ Ps.uR i = 0 := by
                          dsimp only [r_prev] at hY
                          split_ifs at hY with h0
                          · have hZ := T.hZeroW _ _ Py Ps hY
                            exact ⟨hZ.2.1, hZ.2.2.1, fun i _ => hZ.2.2.2 i⟩
                          · have hZ := T.hZeroU ⟨cur - 1, by omega⟩ _ _ Py Ps hY
                            exact ⟨hZ.1, hZ.2.1, fun i hi => hZ.2.2 i (by simp only; omega)⟩
                        have hValG : valid (slotOf v0) (v0.2.2.2.take (slotOf v0 + 1))
                            ((Py.setU r_cur αy βy, Ps.setU r_cur αs βs), ((cfg.getSp v0.2.1).rU, vComb0)) := by
                          refine ⟨hGuard.1, ⟨hZPrev.1, hZPrev.2.1, fun i hi => ?_⟩, fun tail v hRV' hSl' => ?_⟩
                          · have hNe : i ≠ r_cur := fun h => by subst h; exact Nat.lt_irrefl _ hi
                            simpa [LinFunc.setU, Function.update_of_ne hNe] using hZPrev.2.2 i (le_of_lt hi)
                          · have hAgr : ∀ i < slotOf v0 + 1, (v0.2.2.2.take (slotOf v0 + 1) ++ tail)[i]?.getD default = ω[i]?.getD default := by
                              intro i hi
                              rw [hTkNext, List.getElem?_append_left (by rw [List.length_take_of_le (by omega)]; omega),
                                List.getElem?_take_of_lt hi]
                            have hCh := cfg.chain_agree (r := .u r_cur) hAgr hRV hRV' rfl hSl'
                            have hPrevEq : stage4Slot (cfg.getSp v.2.1) r_prev = stage4Slot (cfg.getSp v0.2.1) r_prev :=
                              (hCh.1 r_prev hPrevRank).symm
                            have hTkP : (v0.2.2.2.take (slotOf v0 + 1)).take (stage4Slot (cfg.getSp v.2.1) r_prev + 1) =
                                ω.take (stage4Slot (cfg.getSp v0.2.1) r_prev + 1) := by
                              rw [hPrevEq, hTkNext, List.take_take, Nat.min_eq_left (by omega)]
                            exact ⟨hCh.2.1, hCh.2.2, Py, Ps, αy, βy, αs, βs, by rw [hTkP, hPrevEq]; exact hY, rfl, rfl⟩
                        rw [ite_eq_left_of_eq_true _ _ (eq_true hValG), prEvent_map_eq, evalPureRew_bind,
                          prEvent_bind_eq_lintegral_of_discrete, s4_prEvent_eq_lintegral_ite]
                        refine MeasureTheory.lintegral_mono_ae
                          (evalDist.ae_of_forall_mem_support _ _ MeasurableSet.of_discrete fun x2 hx2Sup => ?_)
                        cases hx2 : x2.1 with
                        | none =>
                            dsimp only; rw [prEvent_map_eq, evalPureRew_pure]; simp
                        | some o2 =>
                            dsimp only
                            have hSzO2 : o2.a.size = 2 ^ k := by
                              rw [evalPureRew_firstSuccess] at hx2Sup
                              obtain ⟨n2, hT2⟩ := mem_support_attemptRun_some hx2Sup hx2
                              rw [hTkNext] at hT2
                              have hPLen : (ω.take (slotOf v0 + 1)).length = slotOf v0 + 1 := List.length_take_of_le (by omega)
                              obtain ⟨_, v2, _, _, _, _, hC2⟩ :=
                                mem_support_evalPureRew_stage4RerunAt_len pp detProver hQG hPLen (by omega) _ _ hT2 rfl
                              exact (stage4SolveU_support_sizes pp detProver k cfg.getSp cfg.getZ12 cfg.getWUEU B rem v2 hC2 rfl).1
                            set x2v := o2.uL.getD cur 0; set y2v := o2.uR.getD cur 0
                            set d12 := x1v * y2v - x2v * y1v
                            set d20 := x2v * y0v - x0v * y2v
                            set det := d12 + d20 + d01
                            by_cases hDet : det == 0
                            · simp only [hDet, ↓reduceIte, prEvent_map_eq, evalPureRew_pure]; simp
                            · simp only [hDet, Bool.false_eq_true, ↓reduceIte, prEvent_map_eq, evalPureRew_pure]
                              rw [prEvent_pure]; dsimp only [bad]
                              split_ifs with hZOut hZ2
                              · exact le_rfl
                              · exfalso; apply hZ2
                                simp only [Bool.and_eq_true, beq_iff_eq] at hZOut ⊢
                                have hDetNe : det ≠ 0 := by simpa using hDet
                                have hD01Ne : d01 ≠ 0 := by simpa using hd01
                                have hSumM : d12 * det⁻¹ + d20 * det⁻¹ + d01 * det⁻¹ = 1 := by
                                  calc _ = det * det⁻¹ := by dsimp only [det]; ring
                                    _ = 1 := mul_inv_cancel₀ hDetNe
                                have hZCur := hZPrev.2.2 r_cur le_rfl
                                constructor
                                · have hYOut : (d12 * det⁻¹) * vy0 + (d20 * det⁻¹) * vy1 +
                                      (d01 * det⁻¹) * (o2.y + evalLinFunc Py o2) = 0 := by
                                    have h1 := hZOut.1
                                    rw [evalLinFunc_linComb3 Py _ _ _ hSumM o0 o1 o2] at h1
                                    dsimp only [stage4LinComb3Out] at h1
                                    calc _ = (d12 * det⁻¹ * o0.y + d20 * det⁻¹ * o1.y + d01 * det⁻¹ * o2.y) +
                                            (d12 * det⁻¹ * evalLinFunc Py o0 + d20 * det⁻¹ * evalLinFunc Py o1 +
                                             d01 * det⁻¹ * evalLinFunc Py o2) := by dsimp only [vy0, vy1]; ring
                                      _ = 0 := h1
                                  have hElim := solveU_elim_alg x0v y0v x1v y1v x2v y2v vy0 vy1 (o2.y + evalLinFunc Py o2)
                                    hD01Ne hDetNe hYOut
                                  rw [evalLinFunc_setU Py r_cur αy βy hZCur.1 hZCur.2.1 o2]
                                  calc o2.y + (evalLinFunc Py o2 + αy * o2.uL.getD cur 0 + βy * o2.uR.getD cur 0)
                                      = (o2.y + evalLinFunc Py o2) + αy * x2v + βy * y2v := by ring
                                    _ = 0 := hElim
                                · have hSOut : (d12 * det⁻¹) * vs0 + (d20 * det⁻¹) * vs1 +
                                      (d01 * det⁻¹) * (sVal (cfg.getSp v0.2.1).rU vComb0 o2 + evalLinFunc Ps o2) = 0 := by
                                    have h2 := hZOut.2
                                    rw [evalLinFunc_linComb3 Ps _ _ _ hSumM o0 o1 o2,
                                      sVal_linComb3 (cfg.getSp v0.2.1).rU hSz.2.2.1 vComb0 _ _ _ hSumM o0 o1 o2 hSzO0.1 hSzO1 hSzO2] at h2
                                    calc _ = (d12 * det⁻¹ * sVal (cfg.getSp v0.2.1).rU vComb0 o0 +
                                              d20 * det⁻¹ * sVal (cfg.getSp v0.2.1).rU vComb0 o1 +
                                              d01 * det⁻¹ * sVal (cfg.getSp v0.2.1).rU vComb0 o2) +
                                             (d12 * det⁻¹ * evalLinFunc Ps o0 + d20 * det⁻¹ * evalLinFunc Ps o1 +
                                              d01 * det⁻¹ * evalLinFunc Ps o2) := by dsimp only [vs0, vs1]; ring
                                      _ = 0 := h2
                                  have hElim := solveU_elim_alg x0v y0v x1v y1v x2v y2v vs0 vs1
                                    (sVal (cfg.getSp v0.2.1).rU vComb0 o2 + evalLinFunc Ps o2) hD01Ne hDetNe hSOut
                                  rw [evalLinFunc_setU Ps r_cur αs βs hZCur.2.2.1 hZCur.2.2.2 o2]
                                  calc sVal (cfg.getSp v0.2.1).rU vComb0 o2 +
                                          (evalLinFunc Ps o2 + αs * o2.uL.getD cur 0 + βs * o2.uR.getD cur 0)
                                      = (sVal (cfg.getSp v0.2.1).rU vComb0 o2 + evalLinFunc Ps o2) + αs * x2v + βs * y2v := by ring
                                    _ = 0 := hElim
                              · exact bot_le
                              · exact le_rfl
  have hStepInt :
      (∫⁻ ω : List NovaROAns, pairExitedTerm cfg cur (by omega) T.Y ω ∂𝒟[sampleTape NovaROAns N_max]) +
      (∫⁻ ω : List NovaROAns, pairActiveTerm cfg B cur (le_of_lt hCur) T.Y ω ∂𝒟[sampleTape NovaROAns N_max]) ≤
      (∫⁻ ω : List NovaROAns, pairExitedTerm cfg (cur + 1) (by omega) Y' ω ∂𝒟[sampleTape NovaROAns N_max]) +
      (∫⁻ ω : List NovaROAns, activeLt ω ∂𝒟[sampleTape NovaROAns N_max]) := by
    rw [← MeasureTheory.lintegral_add_left Measurable.of_discrete,
      ← MeasureTheory.lintegral_add_left Measurable.of_discrete]
    exact MeasureTheory.lintegral_mono_ae
      (evalDist.ae_of_forall_mem_support _ _ MeasurableSet.of_discrete hPtMain)
  dsimp only [hT']
  refine hStepInt.trans (add_le_add le_rfl ?_)
  refine le_trans (le_trans (MeasureTheory.lintegral_mono fun ω => ?_) hSup) ?_
  · dsimp only [activeLt]; cases runView pp detProver ω with
    | none => rfl
    | some v0 =>
        dsimp only; split_ifs
        · refine MeasureTheory.lintegral_mono fun y => ?_
          cases y with
          | none => exact le_rfl
          | some yv =>
              dsimp only; split_ifs
              · exact le_of_eq (s4_prEvent_congr_pred _ fun x => by cases x.1 <;> rfl)
              · exact le_rfl
        · exact le_rfl
  refine MeasureTheory.lintegral_mono_ae
    (evalDist.ae_of_forall_mem_support _ _ MeasurableSet.of_discrete fun ω hω => ?_)
  cases hRV : runView pp detProver ω with
  | none => simp [pairActiveTerm, hRV]
  | some v0 =>
      dsimp only [pairActiveTerm]
      rw [hRV]; simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceDIte, Nat.add_sub_cancel, stage4Slot]
      split_ifs with h1 h2
      · rw [hY'At]; dsimp only
        cases hYs : yStar (slotOf v0) (ω.take (slotOf v0 + 1)) with
        | none => exact le_rfl
        | some g =>
            simp only [Option.map_some]
            have hv := hyValid _ _ g hYs
            have hRun' : runView pp detProver (ω.take (slotOf v0 + 1) ++ ω.drop (slotOf v0 + 1)) = some v0 := by
              rw [List.take_append_drop]; exact hRV
            obtain ⟨hrU, hvC, _⟩ := hv.2.2 _ v0 hRun' rfl
            have hEqRem : cfg.shape.numRoundsK - (cur + 1) = rem := by omega
            dsimp only [bad]
            rw [hEqRem, hrU, hvC]
            exact le_of_eq (s4_prEvent_congr_pred _ fun x => by cases x.1 <;> rfl)
      · cases hYs : yStar (slotOf v0) (ω.take (slotOf v0 + 1)) with
        | none => exact le_rfl
        | some g =>
            exfalso
            exact h2 (Or.inr (hyValid _ _ g hYs).1)
      · exact bot_le
      · exact le_rfl

/-- Final telescoping step `cur = k → k + 1` in `stage4SolveW` (eliminating `c` in `stage4SolveC`). -/
lemma pairTower_step_c {arity Q : Nat} {UserH F : Type} [FieldModel F]
    {pp : PublicParams arity UserH}
    {detProver : OracleComp NovaROSpec (Nat × Vector VestaFp arity × CompressedSNARK arity)}
    {hQ : OracleComp.IsQueryBoundP detProver (fun _ => True) Q}
    (cfg : BranchCfg F pp detProver hQ) (B : Nat)
    (T : PairTower cfg cfg.shape.numRoundsK) :
    let N_max := Q + boundaryVerQueryBound pp
    let : MeasurableSpace (List NovaROAns) := ⊤
    ∃ T' : PairTower cfg (cfg.shape.numRoundsK + 1),
      (∫⁻ ω : List NovaROAns, pairExitedTerm cfg cfg.shape.numRoundsK (by omega) T.Y ω ∂𝒟[sampleTape NovaROAns N_max]) +
      (∫⁻ ω : List NovaROAns, pairActiveTerm cfg B cfg.shape.numRoundsK le_rfl T.Y ω ∂𝒟[sampleTape NovaROAns N_max]) ≤
      (∫⁻ ω : List NovaROAns,
        (match runView pp detProver ω with
         | none => 0
         | some v0 =>
             letI : Decidable (pairBasePred cfg T'.Y ω v0) := Classical.propDecidable _
             if pairBasePred cfg T'.Y ω v0 then (1 : ℝ≥0∞) else 0)
        ∂𝒟[sampleTape NovaROAns N_max]) := by
  classical
  dsimp only
  let N_max := Q + boundaryVerQueryBound pp
  let k := cfg.shape.numRoundsK
  have hkPos := cfg.hkPos
  have hQG := detCompressedSNARKROMGame_isQueryBoundP pp detProver hQ
  let : MeasurableSpace (List NovaROAns) := ⊤
  let γ := (LinFunc F k × LinFunc F k) × (Array F × F)
  let : MeasurableSpace (Option γ) := ⊤
  let r_prev : Fin k := ⟨k - 1, by omega⟩
  let slotOf : BoundaryRunView arity → Nat := fun v => (cfg.getSp v.2.1).cSlot
  let ok : Nat → BoundaryRunView arity → Bool := fun b v => (cfg.getSp v.2.1).cSlot == b
  let cont : BoundaryRunView arity → BoundaryRewindM arity (Option (Stage4LinOut F (2 ^ k) k)) :=
    fun v' => pure (stage4SolveBase k cfg.getSp cfg.getZ12 cfg.getWUEU v')
  let outerDist : BoundaryRunView arity → ProbComp (Option γ) := fun v0 =>
    let sp0 := cfg.getSp v0.2.1
    let b_prev := sp0.uSlots.getD (k - 1) 0
    let b_c := sp0.cSlot
    let vComb0 := (cfg.getWUEU v0.1).1 + sp0.alpha * (cfg.getWUEU v0.1).2
    if ¬ proverFinishedBy detProver (v0.2.2.2.take (b_c + 1)) b_c ∧ b_prev < b_c ∧ b_c < v0.2.2.2.length then
      match T.Y (.u r_prev) b_prev (v0.2.2.2.take (b_prev + 1)), stage4SolveBase k cfg.getSp cfg.getZ12 cfg.getWUEU v0 with
      | some (Py, Ps), some o0 =>
          let γy := -((o0.y + evalLinFunc Py o0) * o0.cInv⁻¹)
          let γs := -((sVal sp0.rU vComb0 o0 + evalLinFunc Ps o0) * o0.cInv⁻¹)
          pure (some ((Py.setC γy, Ps.setC γs), (sp0.rU, vComb0)))
      | _, _ => pure none
    else pure none
  let valid : Nat → List NovaROAns → γ → Prop := fun b pref g =>
    let Py' := g.1.1; let Ps' := g.1.2; let rU' := g.2.1; let vComb' := g.2.2
    ¬ proverFinishedBy detProver pref b ∧
    ∀ tail v, runView pp detProver (pref ++ tail) = some v →
      stage4Slot (cfg.getSp v.2.1) (.c : Stage4Idx k) = b →
      rU' = (cfg.getSp v.2.1).rU ∧
      vComb' = (cfg.getWUEU v.1).1 + (cfg.getSp v.2.1).alpha * (cfg.getWUEU v.1).2 ∧
      let b_prev := stage4Slot (cfg.getSp v.2.1) (.u r_prev)
      ∃ Py_p Ps_p γy γs, T.Y (.u r_prev) b_prev (pref.take (b_prev + 1)) = some (Py_p, Ps_p) ∧
        Py' = Py_p.setC γy ∧ Ps' = Ps_p.setC γs
  let bad : γ → Stage4LinOut F (2 ^ k) k → Bool := fun g o =>
    (o.y + evalLinFunc g.1.1 o == 0) && (sVal g.2.1 g.2.2 o + evalLinFunc g.1.2 o == 0)
  have hOuterLe : ∀ v0, ok (slotOf v0) v0 = true →
      Pr{let y ← outerDist v0}[y.isSome] ≤ Pr{let x ← evalPureRew pp detProver N_max (cont v0)}[x.1.isSome] := by
    intro v0 _
    dsimp only [outerDist, cont]
    rw [evalPureRew_pure]
    split_ifs
    · cases T.Y (.u r_prev) ((cfg.getSp v0.2.1).uSlots.getD (k - 1) 0)
        (v0.2.2.2.take ((cfg.getSp v0.2.1).uSlots.getD (k - 1) 0 + 1)) with
      | none => simp
      | some p =>
          cases stage4SolveBase k cfg.getSp cfg.getZ12 cfg.getWUEU v0 with
          | none => simp
          | some o0 => simp
    · simp
  obtain ⟨yStar, hyValid, hSup⟩ := ack_firstSuccess_sup_le hQG slotOf ok
    (fun b v h => by simpa [ok] using h) cont outerDist hOuterLe valid bad B
  let Y' : Stage4Idx k → Nat → List NovaROAns → Option (LinFunc F k × LinFunc F k) :=
    Function.update T.Y .c (fun b pref => (yStar b pref).map Prod.fst)
  have hY'Ne : ∀ r : Stage4Idx k, r ≠ .c → Y' r = T.Y r := fun r hr => Function.update_of_ne hr _ _
  have hY'At : Y' .c = fun b pref => (yStar b pref).map Prod.fst := Function.update_self .c _ T.Y
  have hBaseMono : ∀ ω v0, pairBasePred cfg T.Y ω v0 → pairBasePred cfg Y' ω v0 := by
    intro ω v0 ⟨r, Py, Ps, hC, hY, hNz, hEv⟩
    have hNeC : r ≠ .c := by
      intro hEq; subst hEq
      rw [T.hNoneAbove .c le_rfl] at hY; cases hY
    exact ⟨r, Py, Ps, hC, by rw [hY'Ne r hNeC]; exact hY, hNz, hEv⟩
  let hT' : PairTower cfg (k + 1) := {
    Y := Y'
    hZeroW := fun b pref Py Ps hY => by
      rw [hY'Ne .w (by intro h; cases h)] at hY; exact T.hZeroW b pref Py Ps hY
    hZeroU := fun idx b pref Py Ps hY => by
      rw [hY'Ne (.u idx) (by intro h; cases h)] at hY; exact T.hZeroU idx b pref Py Ps hY
    hLinkU := fun idx hIdxLt b pref Py Ps hY => by
      rw [hY'Ne (.u idx) (by intro h; cases h)] at hY
      have hLk := T.hLinkU idx (by omega) b pref Py Ps hY
      refine ⟨hLk.1, fun tail v hRV hSl => ?_⟩
      obtain ⟨Py_p, Ps_p, αy, βy, αs, βs, hYp, hPy, hPs⟩ := hLk.2 tail v hRV hSl
      have hNeC : (if _ : idx.val = 0 then (Stage4Idx.w : Stage4Idx k) else .u ⟨idx.val - 1, by omega⟩) ≠ .c := by
        split_ifs <;> (intro h; cases h)
      exact ⟨Py_p, Ps_p, αy, βy, αs, βs, by rw [hY'Ne _ hNeC]; exact hYp, hPy, hPs⟩
    hLinkC := fun _ b pref Py Ps hY => by
      rw [hY'At] at hY; dsimp only at hY
      cases hYs : yStar b pref with
      | none => rw [hYs] at hY; cases hY
      | some g =>
          rw [hYs, Option.map_some, Option.some.injEq] at hY
          have hv := hyValid b pref g hYs
          rcases g with ⟨⟨Py', Ps'⟩, _⟩
          injection hY with h1 h2; subst h1; subst h2
          refine ⟨hv.1, fun tail v hRV hSl => ?_⟩
          obtain ⟨_, _, Py_p, Ps_p, γy, γs, hYp, hPy, hPs⟩ := hv.2 tail v hRV hSl
          exact ⟨Py_p, Ps_p, γy, γs, by rw [hY'Ne _ (by intro h; cases h)]; exact hYp, hPy, hPs⟩
    hNoneAbove := fun r hr => by
      cases r with
      | w => exact False.elim hr
      | u idx => dsimp only at hr; omega
      | c => dsimp only at hr; omega
  }
  refine ⟨hT', ?_⟩
  let activeLt : List NovaROAns → ℝ≥0∞ := fun ω =>
    match runView pp detProver ω with
    | none => 0
    | some v0 =>
        if ok (slotOf v0) v0 = true ∧ slotOf v0 < v0.2.2.2.length then
          ∫⁻ y : Option γ,
            (match y with
             | none => 0
             | some yv =>
                 letI : Decidable (valid (slotOf v0) (v0.2.2.2.take (slotOf v0 + 1)) yv) :=
                   Classical.propDecidable _
                 if valid (slotOf v0) (v0.2.2.2.take (slotOf v0 + 1)) yv then
                   Pr{let x ← (evalPureRew pp detProver N_max
                     (VCVio.Algorithms.FirstSuccess.run
                       (stage4RerunAt pp.shapePrimary pp.shapeSecondary
                         (v0.2.2.2.take (slotOf v0 + 1)) (ok (slotOf v0)) cont) B))}[
                     (match x.1 with | some a => bad yv a | none => false) = true]
                 else 0)
            ∂𝒟[outerDist v0]
        else 0
  have hPtMain : ∀ ω ∈ support (sampleTape NovaROAns N_max),
      pairExitedTerm cfg k (by omega) T.Y ω +
      pairActiveTerm cfg B k le_rfl T.Y ω ≤
      pairExitedTerm cfg (k + 1) le_rfl Y' ω + activeLt ω := by
    intro ω hω
    have hLen : ω.length = N_max := sampleTape_length NovaROAns N_max hω
    cases hRV : runView pp detProver ω with
    | none => simp [pairExitedTerm, pairActiveTerm, activeLt, hRV]
    | some v0 =>
        have hSz := stage4_view_sizes_nonZero cfg hRV
        have hTake := runView_ans_take_eq pp detProver hQG hLen hRV
        have hPrevLtC := stage4Slot_strict_mono cfg hRV (r₁ := .u r_prev) (r₂ := .c)
          (by simp [Stage4Idx.rank, r_prev]; omega)
        have hCLtAns := stage4Slot_lt_ans_len cfg hRV .c
        dsimp only [stage4Slot] at hPrevLtC hCLtAns
        have hCLt : slotOf v0 < v0.2.2.2.length := Nat.lt_of_succ_lt hCLtAns
        have hPrevLt : (cfg.getSp v0.2.1).uSlots.getD (k - 1) 0 < slotOf v0 := hPrevLtC
        have hTkC : v0.2.2.2.take (slotOf v0 + 1) = ω.take (slotOf v0 + 1) :=
          hTake.2 (slotOf v0 + 1) (by omega)
        have hTkPrev : v0.2.2.2.take ((cfg.getSp v0.2.1).uSlots.getD (k - 1) 0 + 1) =
            ω.take ((cfg.getSp v0.2.1).uSlots.getD (k - 1) 0 + 1) :=
          hTake.2 _ (by omega)
        by_cases hFinC : proverFinishedBy detProver (ω.take (slotOf v0 + 1)) (slotOf v0)
        · have hExLe : pairExitedTerm cfg k (by omega) T.Y ω +
              pairActiveTerm cfg B k le_rfl T.Y ω ≤
              pairExitedTerm cfg (k + 1) le_rfl Y' ω := by
            by_cases hOldCut : proverFinishedBy detProver
                (ω.take ((cfg.getSp v0.2.1).uSlots.getD (k - 1) 0 + 1))
                ((cfg.getSp v0.2.1).uSlots.getD (k - 1) 0)
            · have hAct0 : pairActiveTerm cfg B k le_rfl T.Y ω = 0 := by
                dsimp only [pairActiveTerm]; rw [hRV]; dsimp only
                simp only [show ¬ k = 0 by omega, ↓reduceDIte, stage4Slot, hOldCut, not_true_eq_false, or_self, ↓reduceIte]
              rw [hAct0, add_zero]
              dsimp only [pairExitedTerm]
              simp only [show ¬ k = 0 by omega, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceDIte, hRV,
                show ¬ k = cfg.shape.numRoundsK + 1 by omega,
                show k + 1 = cfg.shape.numRoundsK + 1 from rfl]
              split_ifs with h1 h2
              · exact le_rfl
              · exact absurd ⟨hFinC, hBaseMono ω v0 h1.2⟩ h2
              · exact bot_le
              · exact le_rfl
            · have hEx0 : pairExitedTerm cfg k (by omega) T.Y ω = 0 := by
                dsimp only [pairExitedTerm]
                simp only [show ¬ k = 0 by omega, ↓reduceDIte, hRV, show ¬ k = cfg.shape.numRoundsK + 1 by omega]
                split_ifs with h
                · exact absurd h.1 hOldCut
                · rfl
              rw [hEx0, zero_add]
              dsimp only [pairActiveTerm, pairExitedTerm]
              simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, show ¬ k = 0 by omega,
                show k + 1 = cfg.shape.numRoundsK + 1 from rfl, ↓reduceDIte, hRV, stage4Slot]
              split_ifs with hCond hEx1
              · cases T.Y (.u r_prev) ((cfg.getSp v0.2.1).uSlots.getD (k - 1) 0)
                    (ω.take ((cfg.getSp v0.2.1).uSlots.getD (k - 1) 0 + 1)) with
                | none => exact bot_le
                | some p => exact prEvent_le_one _
              · cases hY : T.Y (.u r_prev) ((cfg.getSp v0.2.1).uSlots.getD (k - 1) 0)
                    (ω.take ((cfg.getSp v0.2.1).uSlots.getD (k - 1) 0 + 1)) with
                | none => exact le_rfl
                | some p =>
                    dsimp only
                    rcases p with ⟨Py, Ps⟩
                    let _ : MeasurableSpace (Option (Stage4LinOut F (2 ^ k) k) × Nat) := ⊤
                    rw [prEvent_eq_evalDist_of_discrete]
                    refine le_of_eq (MeasureTheory.measure_mono_null
                      (t := (support (evalPureRew pp detProver N_max
                        (stage4SolveU pp.shapePrimary pp.shapeSecondary k cfg.getSp cfg.getZ12 cfg.getWUEU B (k - k) v0)))ᶜ)
                      ?_ ?_)
                    · intro x hx hSupp
                      rw [Set.mem_ofPred_eq] at hx
                      cases hx1 : x.1 with
                      | none => rw [hx1] at hx; cases hx
                      | some o =>
                          rw [hx1] at hx
                          simp only [Bool.and_eq_true, beq_iff_eq] at hx
                          have hZ := T.hZeroU r_prev _ _ Py Ps hY
                          have hBase0 := evalPair_implies_base_of_ge_qp cfg B (rem := 0) (Nat.zero_le _)
                            hLen hRV hFinC (by simp [slotOf])
                            (by simpa [Nat.sub_self] using hSupp) hx1 Py Ps
                            (fun i hi => by omega) hZ.1 (fun i hi => by omega) hZ.2.1 hx.1 hx.2
                          exact hEx1 ⟨hFinC, hBaseMono ω v0 (pairTower_downward_u T hRV r_prev (by dsimp only [r_prev]; omega) Py Ps hY hBase0)⟩
                    · have hAe := evalDist.ae_of_forall_mem_support
                        (evalPureRew pp detProver N_max
                          (stage4SolveU pp.shapePrimary pp.shapeSecondary k cfg.getSp cfg.getZ12 cfg.getWUEU B (k - k) v0))
                        (fun x => x ∈ support _) MeasurableSet.of_discrete (fun _ h => h)
                      rwa [MeasureTheory.ae_iff] at hAe
              · exact bot_le
              · exact le_rfl
          exact le_trans hExLe le_self_add
        · have hNotFinPrev : ¬ proverFinishedBy detProver
              (ω.take ((cfg.getSp v0.2.1).uSlots.getD (k - 1) 0 + 1))
              ((cfg.getSp v0.2.1).uSlots.getD (k - 1) 0) := by
            intro h
            have h1 := (proverFinishedBy_take_iff detProver).mp h
            exact hFinC ((proverFinishedBy_take_iff detProver).mpr (le_trans h1 (le_of_lt hPrevLt)))
          have hEx0 : pairExitedTerm cfg k (by omega) T.Y ω = 0 := by
            dsimp only [pairExitedTerm]
            simp only [show ¬ k = 0 by omega, ↓reduceDIte, hRV, show ¬ k = cfg.shape.numRoundsK + 1 by omega]
            split_ifs with h
            · exact absurd h.1 hNotFinPrev
            · rfl
          rw [hEx0, zero_add]
          refine le_trans ?_ le_add_self
          dsimp only [pairActiveTerm, activeLt]
          rw [hRV]; dsimp only
          simp only [show ¬ k = 0 by omega, ↓reduceDIte, stage4Slot]
          have hOk0 : ok (slotOf v0) v0 = true := by simp [ok, slotOf]
          simp only [hNotFinPrev, not_false_eq_true, or_true, hOk0, hCLt, and_self, ↓reduceIte]
          cases hY : T.Y (.u r_prev) ((cfg.getSp v0.2.1).uSlots.getD (k - 1) 0)
              (ω.take ((cfg.getSp v0.2.1).uSlots.getD (k - 1) 0 + 1)) with
          | none => exact bot_le
          | some p =>
              dsimp only
              let _ : MeasurableSpace (Option (Stage4LinOut F (2 ^ k) k) × Nat) := ⊤
              rcases p with ⟨Py, Ps⟩
              set vComb0 := (cfg.getWUEU v0.1).1 + (cfg.getSp v0.2.1).alpha * (cfg.getWUEU v0.1).2
              have hGuard : ¬ proverFinishedBy detProver (v0.2.2.2.take (slotOf v0 + 1)) (slotOf v0) ∧
                  (cfg.getSp v0.2.1).uSlots.getD (k - 1) 0 < slotOf v0 ∧ slotOf v0 < v0.2.2.2.length :=
                ⟨by rw [hTkC]; exact hFinC, hPrevLt, hCLt⟩
              rw [Nat.sub_self]; dsimp only [stage4SolveU, stage4SolveC]
              have hCondC : (!(slotOf v0 < v0.2.2.2.length)) = false := by
                simp only [Bool.not_eq_false', decide_eq_true_eq]; exact hCLt
              simp only [slotOf] at hCondC ⊢
              simp only [hCondC, Bool.false_eq_true, ↓reduceIte]
              cases hBase0 : stage4SolveBase k cfg.getSp cfg.getZ12 cfg.getWUEU v0 with
              | none => rw [evalPureRew_pure]; simp
              | some o0 =>
                  have hP0 := stage4SolveBase_props k cfg.getSp cfg.getZ12 cfg.getWUEU v0 hBase0
                  set γy := -((o0.y + evalLinFunc Py o0) * o0.cInv⁻¹)
                  set γs := -((sVal (cfg.getSp v0.2.1).rU vComb0 o0 + evalLinFunc Ps o0) * o0.cInv⁻¹)
                  have hOuterEq : outerDist v0 = pure (some ((Py.setC γy, Ps.setC γs), ((cfg.getSp v0.2.1).rU, vComb0))) := by
                    dsimp only [outerDist, slotOf, vComb0, γy, γs]
                    rw [ite_eq_left_of_eq_true _ _ (eq_true hGuard), hTkPrev, hY, hBase0]
                  rw [hOuterEq, evalDist_pure, MeasureTheory.lintegral_dirac' _ Measurable.of_discrete]
                  dsimp only
                  have hValG : valid (slotOf v0) (v0.2.2.2.take (slotOf v0 + 1))
                      ((Py.setC γy, Ps.setC γs), ((cfg.getSp v0.2.1).rU, vComb0)) := by
                    refine ⟨hGuard.1, fun tail v hRV' hSl' => ?_⟩
                    have hAgr : ∀ i < slotOf v0 + 1, (v0.2.2.2.take (slotOf v0 + 1) ++ tail)[i]?.getD default = ω[i]?.getD default := by
                      intro i hi
                      rw [hTkC, List.getElem?_append_left (by rw [List.length_take_of_le (by omega)]; omega),
                        List.getElem?_take_of_lt hi]
                    have hCh := cfg.chain_agree (r := .c) hAgr hRV hRV' rfl hSl'
                    have hPrevEq : stage4Slot (cfg.getSp v.2.1) (.u r_prev) =
                        stage4Slot (cfg.getSp v0.2.1) (.u r_prev) :=
                      (hCh.1 (.u r_prev) (by simp [Stage4Idx.rank, r_prev]; omega)).symm
                    have hTkP : (v0.2.2.2.take (slotOf v0 + 1)).take (stage4Slot (cfg.getSp v.2.1) (.u r_prev) + 1) =
                        ω.take (stage4Slot (cfg.getSp v0.2.1) (.u r_prev) + 1) := by
                      rw [hPrevEq, hTkC, List.take_take, Nat.min_eq_left (by dsimp only [stage4Slot, r_prev]; omega)]
                    exact ⟨hCh.2.1, hCh.2.2, Py, Ps, γy, γs, by rw [hTkP, hPrevEq]; exact hY, rfl, rfl⟩
                  rw [ite_eq_left_of_eq_true _ _ (eq_true hValG), evalPureRew_bind, prEvent_bind_eq_lintegral_of_discrete,
                    s4_prEvent_eq_lintegral_ite]
                  refine MeasureTheory.lintegral_mono_ae
                    (evalDist.ae_of_forall_mem_support _ _ MeasurableSet.of_discrete fun x1 hx1Sup => ?_)
                  cases hx1 : x1.1 with
                  | none => dsimp only; rw [prEvent_map_eq, evalPureRew_pure]; simp
                  | some o1 =>
                      dsimp only
                      have hSzO1 : o1.a.size = 2 ^ k := by
                        rw [evalPureRew_firstSuccess] at hx1Sup
                        obtain ⟨n1, hT1⟩ := mem_support_attemptRun_some hx1Sup hx1
                        rw [hTkC] at hT1
                        have hPLen : (ω.take (slotOf v0 + 1)).length = slotOf v0 + 1 := List.length_take_of_le (by omega)
                        obtain ⟨_, v1, _, _, _, _, hC1⟩ :=
                          mem_support_evalPureRew_stage4RerunAt_len pp detProver hQG hPLen (by omega) _ _ hT1 rfl
                        simp only [evalPureRew_pure, support_pure, Set.mem_singleton_iff] at hC1
                        have hB1 : stage4SolveBase k cfg.getSp cfg.getZ12 cfg.getWUEU v1 = some o1 :=
                          (congrArg Prod.fst hC1).symm
                        exact (stage4SolveBase_props k cfg.getSp cfg.getZ12 cfg.getWUEU v1 hB1).2.2.2.1
                      by_cases hEqC : o0.cInv == o1.cInv
                      · simp only [hEqC, ↓reduceIte, prEvent_map_eq, evalPureRew_pure]; simp
                      · simp only [hEqC, Bool.false_eq_true, ↓reduceIte, prEvent_map_eq, evalPureRew_pure]
                        rw [prEvent_pure]; dsimp only [bad]
                        split_ifs with hZOut hZ1
                        · exact le_rfl
                        · exfalso; apply hZ1
                          simp only [Bool.and_eq_true, beq_iff_eq] at hZOut ⊢
                          have hNeC : o0.cInv ≠ o1.cInv := by simpa using hEqC
                          have hDNe : o1.cInv - o0.cInv ≠ 0 := sub_ne_zero.mpr hNeC.symm
                          have hSumL : o1.cInv * (o1.cInv - o0.cInv)⁻¹ + -(o0.cInv * (o1.cInv - o0.cInv)⁻¹) = 1 := by
                            calc _ = (o1.cInv - o0.cInv) * (o1.cInv - o0.cInv)⁻¹ := by ring
                              _ = 1 := mul_inv_cancel₀ hDNe
                          have hc0Ne : o0.cInv ≠ 0 := by rw [hP0.2.2.2.2.2.2.1]; exact inv_ne_zero hP0.1
                          have hZ := T.hZeroU r_prev _ _ Py Ps hY
                          constructor
                          · have hYOut : (o1.cInv * (o1.cInv - o0.cInv)⁻¹) * (o0.y + evalLinFunc Py o0) +
                                (-(o0.cInv * (o1.cInv - o0.cInv)⁻¹)) * (o1.y + evalLinFunc Py o1) = 0 := by
                              have h1 := hZOut.1
                              rw [evalLinFunc_linComb2 Py _ _ hSumL o0 o1] at h1
                              dsimp only [stage4LinComb2Out] at h1
                              calc _ = (o1.cInv * (o1.cInv - o0.cInv)⁻¹ * o0.y + -(o0.cInv * (o1.cInv - o0.cInv)⁻¹) * o1.y) +
                                      (o1.cInv * (o1.cInv - o0.cInv)⁻¹ * evalLinFunc Py o0 +
                                       -(o0.cInv * (o1.cInv - o0.cInv)⁻¹) * evalLinFunc Py o1) := by ring
                                _ = 0 := h1
                            have hElim := solveC_elim_alg o0.cInv o1.cInv (o0.y + evalLinFunc Py o0)
                              (o1.y + evalLinFunc Py o1) hc0Ne hNeC hYOut
                            rw [evalLinFunc_setC Py γy hZ.1 o1]
                            calc o1.y + (evalLinFunc Py o1 + γy * o1.cInv) = (o1.y + evalLinFunc Py o1) + γy * o1.cInv := by ring
                              _ = 0 := hElim
                          · have hSOut : (o1.cInv * (o1.cInv - o0.cInv)⁻¹) * (sVal (cfg.getSp v0.2.1).rU vComb0 o0 + evalLinFunc Ps o0) +
                                (-(o0.cInv * (o1.cInv - o0.cInv)⁻¹)) * (sVal (cfg.getSp v0.2.1).rU vComb0 o1 + evalLinFunc Ps o1) = 0 := by
                              have h2 := hZOut.2
                              rw [evalLinFunc_linComb2 Ps _ _ hSumL o0 o1,
                                sVal_linComb2 (cfg.getSp v0.2.1).rU hSz.2.2.1 vComb0 _ _ hSumL o0 o1 hP0.2.2.2.1 hSzO1] at h2
                              calc _ = (o1.cInv * (o1.cInv - o0.cInv)⁻¹ * sVal (cfg.getSp v0.2.1).rU vComb0 o0 +
                                        -(o0.cInv * (o1.cInv - o0.cInv)⁻¹) * sVal (cfg.getSp v0.2.1).rU vComb0 o1) +
                                       (o1.cInv * (o1.cInv - o0.cInv)⁻¹ * evalLinFunc Ps o0 +
                                        -(o0.cInv * (o1.cInv - o0.cInv)⁻¹) * evalLinFunc Ps o1) := by ring
                                _ = 0 := h2
                            have hElim := solveC_elim_alg o0.cInv o1.cInv
                              (sVal (cfg.getSp v0.2.1).rU vComb0 o0 + evalLinFunc Ps o0)
                              (sVal (cfg.getSp v0.2.1).rU vComb0 o1 + evalLinFunc Ps o1) hc0Ne hNeC hSOut
                            rw [evalLinFunc_setC Ps γs hZ.2.1 o1]
                            calc sVal (cfg.getSp v0.2.1).rU vComb0 o1 + (evalLinFunc Ps o1 + γs * o1.cInv)
                                = (sVal (cfg.getSp v0.2.1).rU vComb0 o1 + evalLinFunc Ps o1) + γs * o1.cInv := by ring
                              _ = 0 := hElim
                        · exact bot_le
                        · exact le_rfl
  have hStepInt :
      (∫⁻ ω : List NovaROAns, pairExitedTerm cfg k (by omega) T.Y ω ∂𝒟[sampleTape NovaROAns N_max]) +
      (∫⁻ ω : List NovaROAns, pairActiveTerm cfg B k le_rfl T.Y ω ∂𝒟[sampleTape NovaROAns N_max]) ≤
      (∫⁻ ω : List NovaROAns, pairExitedTerm cfg (k + 1) le_rfl Y' ω ∂𝒟[sampleTape NovaROAns N_max]) +
      (∫⁻ ω : List NovaROAns, activeLt ω ∂𝒟[sampleTape NovaROAns N_max]) := by
    rw [← MeasureTheory.lintegral_add_left Measurable.of_discrete,
      ← MeasureTheory.lintegral_add_left Measurable.of_discrete]
    exact MeasureTheory.lintegral_mono_ae
      (evalDist.ae_of_forall_mem_support _ _ MeasurableSet.of_discrete hPtMain)
  dsimp only [hT']
  have hSup' : (∫⁻ ω : List NovaROAns, activeLt ω ∂𝒟[sampleTape NovaROAns N_max]) ≤ _ :=
    le_trans (MeasureTheory.lintegral_mono fun ω => by
      dsimp only [activeLt]; cases runView pp detProver ω with
      | none => rfl
      | some v0 =>
          dsimp only; split_ifs
          · refine MeasureTheory.lintegral_mono fun y => ?_
            cases y with
            | none => exact le_rfl
            | some yv =>
                dsimp only; split_ifs
                · exact le_of_eq (s4_prEvent_congr_pred _ fun x => by cases x.1 <;> rfl)
                · exact le_rfl
          · exact le_rfl) hSup
  refine hStepInt.trans ((add_le_add le_rfl hSup').trans ?_)
  rw [← MeasureTheory.lintegral_add_left Measurable.of_discrete]
  refine MeasureTheory.lintegral_mono_ae
    (evalDist.ae_of_forall_mem_support _ _ MeasurableSet.of_discrete fun ω hω => ?_)
  cases hRV : runView pp detProver ω with
  | none => simp [pairExitedTerm, hRV]
  | some v0 =>
      dsimp only [pairExitedTerm]
      have hk1Eq : k + 1 = cfg.shape.numRoundsK + 1 := rfl
      simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, hk1Eq, ↓reduceDIte, hRV]
      by_cases hFinC : proverFinishedBy detProver (ω.take (slotOf v0 + 1)) (slotOf v0)
      · refine le_trans (add_le_add le_rfl (show _ ≤ (0 : ℝ≥0∞) from ?_)) ?_
        · split_ifs
          · cases hYs : yStar (slotOf v0) (ω.take (slotOf v0 + 1)) with
            | none => exact le_rfl
            | some g => exact absurd hFinC (hyValid _ _ g hYs).1
          · exact le_rfl
        · rw [add_zero]
          split_ifs with h1 h2
          · exact le_rfl
          · exact absurd h1.2 h2
          · exact bot_le
          · exact le_rfl
      · have hFst0 : (if proverFinishedBy detProver
            (ω.take (stage4Slot (cfg.getSp v0.2.1) (.c : Stage4Idx k) + 1))
            (stage4Slot (cfg.getSp v0.2.1) (.c : Stage4Idx k)) ∧ pairBasePred cfg Y' ω v0 then (1 : ℝ≥0∞) else 0) = 0 := by
          split_ifs with h
          · exact absurd h.1 hFinC
          · rfl
        rw [hFst0, zero_add]
        split_ifs with hOkN hBP
        · cases yStar (slotOf v0) (ω.take (slotOf v0 + 1)) with
          | none => exact bot_le
          | some g => exact prEvent_le_one _
        · cases hYs : yStar (slotOf v0) (ω.take (slotOf v0 + 1)) with
          | none => exact le_rfl
          | some g =>
              dsimp only [cont]; rw [evalPureRew_pure, prEvent_pure]
              cases hBase : stage4SolveBase k cfg.getSp cfg.getZ12 cfg.getWUEU v0 with
              | none => simp
              | some o =>
                  dsimp only [bad]
                  split_ifs with hEv
                  · exfalso; apply hBP
                    simp only [Bool.and_eq_true, beq_iff_eq] at hEv
                    have hRun' : runView pp detProver (ω.take (slotOf v0 + 1) ++ ω.drop (slotOf v0 + 1)) = some v0 := by
                      rw [List.take_append_drop]; exact hRV
                    obtain ⟨hrU, hvC, _⟩ := (hyValid _ _ g hYs).2 _ v0 hRun' rfl
                    have hP0 := stage4SolveBase_props k cfg.getSp cfg.getZ12 cfg.getWUEU v0 hBase
                    have hEy := evalLinFunc_stage4SolveBase k cfg.getSp cfg.getZ12 cfg.getWUEU v0 hBase g.1.1
                    have hEs := evalLinFunc_stage4SolveBase k cfg.getSp cfg.getZ12 cfg.getWUEU v0 hBase g.1.2
                    have hBase0 : evalLinFuncBase (g.1.1.subMul (cfg.getSp v0.2.1).w g.1.2) (cfg.getSp v0.2.1) = 0 := by
                      rw [evalLinFuncBase_subMul, ← hEy, ← hEs]
                      have h1 := hEv.1; have h2 := hEv.2
                      rw [hrU, hvC] at h2
                      rw [hP0.2.2.2.2.2.2.2.2] at h1
                      calc evalLinFunc g.1.1 o - (cfg.getSp v0.2.1).w * evalLinFunc g.1.2 o
                          = ((cfg.getSp v0.2.1).w * sVal (cfg.getSp v0.2.1).rU
                                ((cfg.getWUEU v0.1).1 + (cfg.getSp v0.2.1).alpha * (cfg.getWUEU v0.1).2) o +
                              evalLinFunc g.1.1 o) -
                            (cfg.getSp v0.2.1).w * (sVal (cfg.getSp v0.2.1).rU
                                ((cfg.getWUEU v0.1).1 + (cfg.getSp v0.2.1).alpha * (cfg.getWUEU v0.1).2) o +
                              evalLinFunc g.1.2 o) := by ring
                        _ = 0 - (cfg.getSp v0.2.1).w * 0 := by rw [h1, h2]
                        _ = 0 := by ring
                    exact pairTower_downward_c hT' hRV g.1.1 g.1.2
                      (by dsimp only [hT']; rw [hY'At]; dsimp only [stage4Slot]; dsimp only [slotOf] at hYs; rw [hYs]; rfl)
                      hP0.1 hBase0
                  · exact le_rfl
        · exact bot_le
        · exact le_rfl

/-- **Master `stage4SolveW` pair-functional failure bound**: for ANY prefix-local starting
constant pair `Y_w` at `wSlot` (with `(Py.const, Ps.const) ≠ (0, 0)`), the probability that
`stage4SolveU ... k v0` outputs `o` with `o.y + Py.const = 0 ∧ sVal rU vComb o + Ps.const = 0`
is at most `(Q + 1) * (4 / (nMod - 1))`. -/
lemma stage4SolveW_pairfunc_le {arity Q : Nat} {UserH F : Type} [FieldModel F]
    {pp : PublicParams arity UserH}
    {detProver : OracleComp NovaROSpec (Nat × Vector VestaFp arity × CompressedSNARK arity)}
    {hQ : OracleComp.IsQueryBoundP detProver (fun _ => True) Q}
    (cfg : BranchCfg F pp detProver hQ) (B : Nat)
    (Y_w : Nat → List NovaROAns → Option (F × F))
    (hYw : ∀ b pref y0 s0, Y_w b pref = some (y0, s0) → y0 ≠ 0 ∨ s0 ≠ 0) :
    let N_max := Q + boundaryVerQueryBound pp
    let k := cfg.shape.numRoundsK
    let : MeasurableSpace (List NovaROAns) := ⊤
    (∫⁻ ω : List NovaROAns,
      (match runView pp detProver ω with
       | none => 0
       | some v0 =>
           let sp0 := cfg.getSp v0.2.1
           let bw := sp0.wSlot
           let vComb0 := (cfg.getWUEU v0.1).1 + sp0.alpha * (cfg.getWUEU v0.1).2
           if bw < N_max then
             match Y_w bw (ω.take (bw + 1)) with
             | none => 0
             | some (y0, s0) =>
                 Pr{let x ← (evalPureRew pp detProver N_max
                   (stage4SolveU pp.shapePrimary pp.shapeSecondary k cfg.getSp cfg.getZ12 cfg.getWUEU B k v0))}[
                   (match x.1 with
                    | some o => (o.y == y0) && (sVal sp0.rU vComb0 o == s0)
                    | none => false) = true]
           else 0)
      ∂𝒟[sampleTape NovaROAns N_max]) ≤
      (Q + 1 : ℝ≥0∞) * ((4 : ℝ≥0∞) / ((cfg.nMod - 1 : Nat) : ℝ≥0∞)) := by
  classical
  dsimp only
  let N_max := Q + boundaryVerQueryBound pp
  let k := cfg.shape.numRoundsK
  let : MeasurableSpace (List NovaROAns) := ⊤
  let T0 : PairTower cfg 0 := {
    Y := fun r b pref => if r = .w then (Y_w b pref).map (fun p => (LinFunc.ofConst (-p.1), LinFunc.ofConst (-p.2))) else none
    hZeroW := fun b pref Py Ps hY => by
      simp only [↓reduceIte] at hY
      cases hW : Y_w b pref with
      | none => rw [hW] at hY; cases hY
      | some p =>
          rw [hW, Option.map_some, Option.some.injEq] at hY
          injection hY with hPy hPs; subst hPy; subst hPs
          have hNe := hYw b pref p.1 p.2 hW
          refine ⟨?_, rfl, rfl, fun _ => ⟨rfl, rfl, rfl, rfl⟩⟩
          simp only [LinFunc.ofConst, neg_ne_zero]
          exact hNe
    hZeroU := fun idx b pref Py Ps hY => by simp at hY
    hLinkU := fun idx hLt => by omega
    hLinkC := fun hEq => by omega
    hNoneAbove := fun r hr b pref => by
      cases r with
      | w => exact False.elim hr
      | u idx => simp
      | c => simp
  }
  have hStart :
      (∫⁻ ω : List NovaROAns,
        (match runView pp detProver ω with
         | none => 0
         | some v0 =>
             let sp0 := cfg.getSp v0.2.1
             let bw := sp0.wSlot
             let vComb0 := (cfg.getWUEU v0.1).1 + sp0.alpha * (cfg.getWUEU v0.1).2
             if bw < N_max then
               match Y_w bw (ω.take (bw + 1)) with
               | none => 0
               | some (y0, s0) =>
                   Pr{let x ← (evalPureRew pp detProver N_max
                     (stage4SolveU pp.shapePrimary pp.shapeSecondary k cfg.getSp cfg.getZ12 cfg.getWUEU B k v0))}[
                     (match x.1 with
                      | some o => (o.y == y0) && (sVal sp0.rU vComb0 o == s0)
                      | none => false) = true]
             else 0)
        ∂𝒟[sampleTape NovaROAns N_max]) ≤
      (∫⁻ ω : List NovaROAns, pairExitedTerm cfg 0 (by omega) T0.Y ω ∂𝒟[sampleTape NovaROAns N_max]) +
      (∫⁻ ω : List NovaROAns, pairActiveTerm cfg B 0 (Nat.zero_le _) T0.Y ω ∂𝒟[sampleTape NovaROAns N_max]) := by
    refine le_trans ?_ le_add_self
    refine MeasureTheory.lintegral_mono fun ω => ?_
    cases hRV : runView pp detProver ω with
    | none => simp [pairActiveTerm, hRV]
    | some v0 =>
        dsimp only [pairActiveTerm, T0, stage4Slot]
        rw [hRV]
        simp only [↓reduceDIte, ↓reduceIte, true_or, Nat.sub_zero]
        split_ifs
        · cases hW : Y_w (cfg.getSp v0.2.1).wSlot (ω.take ((cfg.getSp v0.2.1).wSlot + 1)) with
          | none => simp
          | some p =>
              refine le_of_eq (s4_prEvent_congr_pred _ fun x => ?_)
              cases x.1 with
              | none => rfl
              | some o =>
                  simp only [Bool.and_eq_true, beq_iff_eq]
                  have hEvalC : ∀ (c : F), evalLinFunc (LinFunc.ofConst (k := k) c) o = c := fun c => by
                    unfold evalLinFunc LinFunc.ofConst
                    simp
                  rw [hEvalC (-p.1), hEvalC (-p.2)]
                  constructor
                  · intro ⟨h1, h2⟩; exact ⟨by rw [h1]; ring, by rw [h2]; ring⟩
                  · intro ⟨h1, h2⟩
                    exact ⟨eq_of_sub_eq_zero (by simpa [sub_eq_add_neg] using h1),
                      eq_of_sub_eq_zero (by simpa [sub_eq_add_neg] using h2)⟩
        · exact bot_le
  have hReach : ∀ (d : Nat) (hd : d ≤ k),
      ∃ Td : PairTower cfg d,
        (∫⁻ ω : List NovaROAns, pairExitedTerm cfg 0 (by omega) T0.Y ω ∂𝒟[sampleTape NovaROAns N_max]) +
        (∫⁻ ω : List NovaROAns, pairActiveTerm cfg B 0 (Nat.zero_le _) T0.Y ω ∂𝒟[sampleTape NovaROAns N_max]) ≤
        (∫⁻ ω : List NovaROAns, pairExitedTerm cfg d (by omega) Td.Y ω ∂𝒟[sampleTape NovaROAns N_max]) +
        (∫⁻ ω : List NovaROAns, pairActiveTerm cfg B d hd Td.Y ω ∂𝒟[sampleTape NovaROAns N_max]) := by
    intro d
    induction d with
    | zero => intro _; exact ⟨T0, le_rfl⟩
    | succ d ih =>
        intro hLe
        obtain ⟨Td, hTd⟩ := ih (by omega)
        obtain ⟨Td', hStep⟩ := pairTower_step_u cfg B d (by omega) Td
        exact ⟨Td', hTd.trans hStep⟩
  obtain ⟨Tk, hTk⟩ := hReach k le_rfl
  obtain ⟨Tfin, hFin⟩ := pairTower_step_c cfg B Tk
  refine (hStart.trans (hTk.trans hFin)).trans ?_
  have hBase := stage4_pairfunc_base_le cfg Tfin.Y (fun b pref Py Ps hY => (Tfin.hZeroW b pref Py Ps hY).1) Tfin.hZeroU
  dsimp only at hBase
  refine le_trans (MeasureTheory.lintegral_mono fun ω => ?_) hBase
  cases runView pp detProver ω with
  | none => rfl
  | some v0 =>
      dsimp only [pairBasePred]
      exact le_of_eq (ite_congr (propext ⟨fun ⟨r, h⟩ => ⟨r, by cases r <;> exact h⟩,
        fun ⟨r, h⟩ => ⟨r, by cases r <;> exact h⟩⟩) (fun _ => rfl) (fun _ => rfl))

end Stage4Descent

/-! ### Stage-4 Failure Probability Bounds (`C`, `U`, `W`, `Alpha`) -/

section Stage4Fail

lemma evalPureRew_option_bind_none_eq {arity N_max : Nat} {UserH α β : Type}
    (pp : PublicParams arity UserH)
    (detProver : OracleComp NovaROSpec (Nat × Vector VestaFp arity × CompressedSNARK arity))
    (m1 : BoundaryRewindM arity (Option α))
    (f : Option α → BoundaryRewindM arity (Option β))
    (hfNone : f none = pure none) :
    let : MeasurableSpace (Option α × Nat) := ⊤
    Pr{let x ← evalPureRew pp detProver N_max (m1 >>= f)}[x.1 = none] =
    Pr{let x ← evalPureRew pp detProver N_max m1}[x.1 = none] +
    ∫⁻ x : Option α × Nat,
      (match x.1 with
       | none => 0
       | some a => Pr{let y ← evalPureRew pp detProver N_max (f (some a))}[y.1 = none])
      ∂𝒟[evalPureRew pp detProver N_max m1] := by
  dsimp only
  let _ : MeasurableSpace (Option α × Nat) := ⊤
  rw [evalPureRew_bind, prEvent_bind_eq_lintegral_of_discrete, s4_prEvent_eq_lintegral_ite,
    ← MeasureTheory.lintegral_add_left Measurable.of_discrete]
  refine MeasureTheory.lintegral_congr fun x => ?_
  cases hx : x.1 with
  | none =>
      simp only [hfNone, ite_true, add_zero, evalPureRew_pure, prEvent_map_eq, prEvent_pure]
  | some a =>
      simp only [reduceCtorEq, ite_false, zero_add, prEvent_map_eq]

lemma lintegral_evalDist_le_const {α : Type} (mx : ProbComp α) (f : α → ℝ≥0∞) (C : ℝ≥0∞)
    (hLe : ∀ x, f x ≤ C) :
    let : MeasurableSpace α := ⊤
    ∫⁻ x : α, f x ∂𝒟[mx] ≤ C := by
  dsimp only
  let _ : MeasurableSpace α := ⊤
  have hOne : (∫⁻ _ : α, (1 : ℝ≥0∞) ∂𝒟[mx]) ≤ 1 := by
    have hEq : (∫⁻ _ : α, (1 : ℝ≥0∞) ∂𝒟[mx]) = Pr{let _ ← mx}[True] := by
      rw [s4_prEvent_eq_lintegral_ite]; simp
    rw [hEq]; exact prEvent_le_one _
  calc ∫⁻ x : α, f x ∂𝒟[mx]
      ≤ ∫⁻ _ : α, C * 1 ∂𝒟[mx] := MeasureTheory.lintegral_mono fun x => by simpa using hLe x
    _ = C * ∫⁻ _ : α, (1 : ℝ≥0∞) ∂𝒟[mx] := MeasureTheory.lintegral_const_mul C Measurable.of_discrete
    _ ≤ C * 1 := mul_le_mul_of_nonneg_left hOne zero_le
    _ = C := mul_one C

lemma lintegral_option_isSome_const {α : Type} (mx : ProbComp (Option α × Nat)) (C : ℝ≥0∞) :
    let : MeasurableSpace (Option α × Nat) := ⊤
    (∫⁻ x : Option α × Nat, (match x.1 with | none => 0 | some _ => C) ∂𝒟[mx]) =
      Pr{let x ← mx}[x.1.isSome] * C := by
  dsimp only
  let _ : MeasurableSpace (Option α × Nat) := ⊤
  rw [s4_prEvent_eq_lintegral_ite, ← MeasureTheory.lintegral_mul_const C Measurable.of_discrete]
  refine MeasureTheory.lintegral_congr fun x => ?_
  cases x.1 <;> simp

lemma prEvent_option_eq_none_eq_not_isSome {α : Type} (mx : ProbComp (Option α × Nat)) :
    Pr{let x ← mx}[x.1 = none] = Pr{let x ← mx}[¬ x.1.isSome] :=
  s4_prEvent_congr_pred mx fun x => by cases x.1 <;> simp

lemma evalLinFunc_ofConst_setU {F : Type} [FieldModel F] {k : Nat}
    (c α β : F) (j₀ : Fin k) (o : Stage4LinOut F (2 ^ k) k) :
    evalLinFunc ((LinFunc.ofConst (k := k) c).setU j₀ α β) o =
      c + α * o.uL.getD j₀.val 0 + β * o.uR.getD j₀.val 0 := by
  rw [evalLinFunc_setU (LinFunc.ofConst (k := k) c) j₀ α β
    (by simp [LinFunc.ofConst]) (by simp [LinFunc.ofConst]) o]
  unfold evalLinFunc LinFunc.ofConst
  simp only [zero_mul, add_zero, Finset.sum_const_zero]

/-- Canonical integrand for `ack_firstSuccess_{sup,hit}_le` (avoids `match` / `N_max` definitional drift). -/
noncomputable def ackOuterTerm {arity : Nat} {UserH α γ : Type}
    (pp : PublicParams arity UserH)
    (detProver : OracleComp NovaROSpec (Nat × Vector VestaFp arity × CompressedSNARK arity))
    (N_max : Nat)
    (slotOf : BoundaryRunView arity → Nat) (ok : Nat → BoundaryRunView arity → Bool)
    (cont : BoundaryRunView arity → BoundaryRewindM arity (Option α))
    (outerDist : BoundaryRunView arity → ProbComp (Option γ))
    (valid : Nat → List NovaROAns → γ → Prop)
    (bad : γ → α → Bool) (B : Nat) (ω : List NovaROAns) : ℝ≥0∞ :=
  let : MeasurableSpace (Option γ) := ⊤
  match runView pp detProver ω with
  | none => 0
  | some v0 =>
      if ok (slotOf v0) v0 = true ∧ slotOf v0 < v0.2.2.2.length then
        ∫⁻ y : Option γ,
          (match y with
           | none => 0
           | some yv =>
               letI : Decidable (valid (slotOf v0) (v0.2.2.2.take (slotOf v0 + 1)) yv) :=
                 Classical.propDecidable _
               if valid (slotOf v0) (v0.2.2.2.take (slotOf v0 + 1)) yv then
                 Pr{let x ← (evalPureRew pp detProver N_max
                   (VCVio.Algorithms.FirstSuccess.run
                     (stage4RerunAt pp.shapePrimary pp.shapeSecondary
                       (v0.2.2.2.take (slotOf v0 + 1)) (ok (slotOf v0)) cont) B))}[
                   (match x.1 with | some a => bad yv a | none => false) = true]
               else 0)
          ∂𝒟[outerDist v0]
      else 0

lemma ack_firstSuccess_sup_le_term {arity : Nat} {UserH α γ : Type}
    {pp : PublicParams arity UserH}
    {detProver : OracleComp NovaROSpec (Nat × Vector VestaFp arity × CompressedSNARK arity)}
    {N_max : Nat}
    (hQG : OracleComp.IsQueryBoundP (detCompressedSNARKROMGame pp detProver) (fun _ => True) N_max)
    (slotOf : BoundaryRunView arity → Nat) (ok : Nat → BoundaryRunView arity → Bool)
    (hOk : ∀ b v, ok b v = true → slotOf v = b)
    (cont : BoundaryRunView arity → BoundaryRewindM arity (Option α))
    (outerDist : BoundaryRunView arity → ProbComp (Option γ))
    (hOuterLe : ∀ v0, ok (slotOf v0) v0 = true →
      Pr{let y ← outerDist v0}[y.isSome] ≤ Pr{let x ← evalPureRew pp detProver N_max (cont v0)}[x.1.isSome])
    (valid : Nat → List NovaROAns → γ → Prop)
    (bad : γ → α → Bool) (B : Nat) :
    let : MeasurableSpace (List NovaROAns) := ⊤
    ∃ yStar : Nat → List NovaROAns → Option γ,
      (∀ b pref y, yStar b pref = some y → valid b pref y) ∧
      (∫⁻ ω : List NovaROAns, ackOuterTerm pp detProver N_max slotOf ok cont outerDist valid bad B ω
        ∂𝒟[sampleTape NovaROAns N_max]) ≤
      ∫⁻ ω : List NovaROAns,
        (match runView pp detProver ω with
         | none => 0
         | some v0 =>
             if ok (slotOf v0) v0 = true ∧ slotOf v0 < N_max then
               match yStar (slotOf v0) (ω.take (slotOf v0 + 1)) with
               | none => 0
               | some yv =>
                   Pr{let x ← evalPureRew pp detProver N_max (cont v0)}[
                     (match x.1 with | some a => bad yv a | none => false) = true]
             else 0)
        ∂𝒟[sampleTape NovaROAns N_max] := by
  dsimp only
  let : MeasurableSpace (List NovaROAns) := ⊤
  obtain ⟨yStar, hyValid, hSup⟩ := ack_firstSuccess_sup_le hQG slotOf ok hOk cont outerDist hOuterLe valid bad B
  refine ⟨yStar, hyValid, le_trans (le_trans (MeasureTheory.lintegral_mono fun ω => ?_) hSup) (MeasureTheory.lintegral_mono fun ω => ?_)⟩
  · dsimp only [ackOuterTerm]
    cases runView pp detProver ω with
    | none => rfl
    | some v0 =>
        dsimp only; split_ifs
        · refine MeasureTheory.lintegral_mono fun y => ?_
          cases y with
          | none => rfl
          | some yv =>
              dsimp only; split_ifs
              · exact le_of_eq (s4_prEvent_congr_pred _ fun x => by cases x.1 <;> rfl)
              · rfl
        · rfl
  · cases runView pp detProver ω with
    | none => rfl
    | some v0 =>
        dsimp only; split_ifs
        · cases yStar (slotOf v0) (ω.take (slotOf v0 + 1)) with
          | none => rfl
          | some yv => exact le_of_eq (s4_prEvent_congr_pred _ fun x => by cases x.1 <;> rfl)
        · rfl

lemma ack_firstSuccess_hit_le_term {arity : Nat} {UserH α γ : Type}
    {pp : PublicParams arity UserH}
    {detProver : OracleComp NovaROSpec (Nat × Vector VestaFp arity × CompressedSNARK arity)}
    {Q N_max : Nat}
    (hQ : OracleComp.IsQueryBoundP detProver (fun _ => True) Q)
    (hQG : OracleComp.IsQueryBoundP (detCompressedSNARKROMGame pp detProver) (fun _ => True) N_max)
    {slotOf : BoundaryRunView arity → Nat}
    (hUniq : SlotUniqueAfterProver pp detProver slotOf)
    (ok : Nat → BoundaryRunView arity → Bool)
    (hOk : ∀ b v, ok b v = true → slotOf v = b)
    (cont : BoundaryRunView arity → BoundaryRewindM arity (Option α))
    (outerDist : BoundaryRunView arity → ProbComp (Option γ))
    (hOuterLe : ∀ v0, ok (slotOf v0) v0 = true →
      Pr{let y ← outerDist v0}[y.isSome] ≤ Pr{let x ← evalPureRew pp detProver N_max (cont v0)}[x.1.isSome])
    (valid : Nat → List NovaROAns → γ → Prop)
    (bad : γ → α → Bool) (B : Nat) (C : ℝ≥0∞)
    (hHitLe : ∀ (j : Fin N_max) (pref : List NovaROAns) (y : γ),
      pref.length = j.val + 1 → valid j.val pref y →
      Pr{let x ← (evalPureRew pp detProver N_max
          (stage4RerunAt pp.shapePrimary pp.shapeSecondary pref (ok j.val) cont))}[
        (match x.1 with | some a => bad y a | none => false) = true] ≤ C) :
    let : MeasurableSpace (List NovaROAns) := ⊤
    (∫⁻ ω : List NovaROAns, ackOuterTerm pp detProver N_max slotOf ok cont outerDist valid bad B ω
      ∂𝒟[sampleTape NovaROAns N_max]) ≤ (Q + 1 : ℝ≥0∞) * C := by
  dsimp only
  let : MeasurableSpace (List NovaROAns) := ⊤
  have hHit := ack_firstSuccess_hit_le hQ hQG hUniq ok hOk cont outerDist hOuterLe valid bad B C
    (fun j pref y hLen hVal =>
      le_trans (le_of_eq (s4_prEvent_congr_pred _ fun x => by cases x.1 <;> rfl)) (hHitLe j pref y hLen hVal))
  refine le_trans (MeasureTheory.lintegral_mono fun ω => ?_) hHit
  dsimp only [ackOuterTerm]
  cases runView pp detProver ω with
  | none => rfl
  | some v0 =>
      dsimp only; split_ifs
      · refine MeasureTheory.lintegral_mono fun y => ?_
        cases y with
        | none => rfl
        | some yv =>
            dsimp only; split_ifs
            · exact le_of_eq (s4_prEvent_congr_pred _ fun x => by cases x.1 <;> rfl)
            · rfl
      · rfl

/-- Failure probability bound for `stage4SolveC`. -/
lemma stage4SolveC_fail_le {arity Q : Nat} {UserH F : Type} [FieldModel F]
    {pp : PublicParams arity UserH}
    {detProver : OracleComp NovaROSpec (Nat × Vector VestaFp arity × CompressedSNARK arity)}
    {hQ : OracleComp.IsQueryBoundP detProver (fun _ => True) Q}
    (cfg : BranchCfg F pp detProver hQ) (B : Nat) (hB : 0 < B) :
    let N_max := Q + boundaryVerQueryBound pp
    let k := cfg.shape.numRoundsK
    let : MeasurableSpace (List NovaROAns) := ⊤
    (∫⁻ ω : List NovaROAns,
      (match runView pp detProver ω with
       | none => 0
       | some v0 =>
           Pr{let x ← (evalPureRew pp detProver N_max
             (stage4SolveC pp.shapePrimary pp.shapeSecondary k cfg.getSp cfg.getZ12 cfg.getWUEU B v0))}[x.1 = none])
      ∂𝒟[sampleTape NovaROAns N_max]) ≤
    (Q + 1 : ℝ≥0∞) * ((2 : ℝ≥0∞) / (cfg.nMod : ℝ≥0∞) + (1 : ℝ≥0∞) / (B : ℝ≥0∞)) := by
  dsimp only
  let N_max := Q + boundaryVerQueryBound pp
  let k := cfg.shape.numRoundsK
  have hQG := detCompressedSNARKROMGame_isQueryBoundP pp detProver hQ
  let : MeasurableSpace (List NovaROAns) := ⊤
  let : MeasurableSpace (Option F) := ⊤
  let slotOf : BoundaryRunView arity → Nat := fun v => (cfg.getSp v.2.1).cSlot
  let ok : Nat → BoundaryRunView arity → Bool := fun b v => (cfg.getSp v.2.1).cSlot == b
  let cont : BoundaryRunView arity → BoundaryRewindM arity (Option (Stage4LinOut F (2 ^ k) k)) :=
    fun v' => pure (stage4SolveBase k cfg.getSp cfg.getZ12 cfg.getWUEU v')
  let outerDist : BoundaryRunView arity → ProbComp (Option F) := fun v0 =>
    match stage4SolveBase k cfg.getSp cfg.getZ12 cfg.getWUEU v0 with
    | none => pure none
    | some o0 => pure (some o0.cInv)
  let valid : Nat → List NovaROAns → F → Prop := fun _ _ _ => True
  let bad : F → Stage4LinOut F (2 ^ k) k → Bool := fun c0 o1 => c0 == o1.cInv
  have hOuterLe : ∀ v0, ok (slotOf v0) v0 = true →
      Pr{let y ← outerDist v0}[y.isSome] ≤ Pr{let x ← evalPureRew pp detProver N_max (cont v0)}[x.1.isSome] := by
    intro v0 _
    dsimp only [outerDist, cont]
    rw [evalPureRew_pure]
    cases stage4SolveBase k cfg.getSp cfg.getZ12 cfg.getWUEU v0 <;> simp
  have hMatchesC : ∀ {tape ns z0 p stP stV logV d ds},
      PureBoundaryTrace pp detProver tape ns z0 p stP stV logV d ds →
      decodeBoundary pp.shapePrimary pp.shapeSecondary
        (logV.toList.filterMap stV.2.1) stV.2.2.toList = some d →
      (cfg.getSp d).cSlot + 1 < stV.2.2.size ∧
      SqueezeMatchesTape cfg.modLimbs cfg.ofCanonical false stV (cfg.getSp d).cSlot (cfg.getSp d).c := by
    intro tape ns z0 p stP stV logV d ds htr hDec
    have hTp := cfg.trace_props htr hDec
    exact ⟨hTp.2.2.2.2.2.2.2.2.2.1, hTp.2.2.2.2.2.2.2.2.2.2.c⟩
  -- Term 1: `sp0.c = 0`:
  have hC0Le : (∫⁻ ω : List NovaROAns,
      (match runView pp detProver ω with
       | none => 0
       | some v0 => if (cfg.getSp v0.2.1).c == 0 then (1 : ℝ≥0∞) else 0)
      ∂𝒟[sampleTape NovaROAns N_max]) ≤
      (Q + 1 : ℝ≥0∞) * ((1 : ℝ≥0∞) / (cfg.nMod : ℝ≥0∞)) := by
    classical
    let evAt : Fin N_max → List NovaROAns → Prop := fun j ω =>
      match runView pp detProver ω with
      | none => False
      | some v0 => (cfg.getSp v0.2.1).cSlot = j.val ∧ (cfg.getSp v0.2.1).c ∈ ({0} : Finset F)
    let W : Fin N_max → List NovaROAns → ℝ≥0∞ := fun j pref =>
      ∫⁻ tail : List NovaROAns, (if evAt j (pref ++ tail) then (1 : ℝ≥0∞) else 0)
        ∂𝒟[sampleTape NovaROAns (N_max - (j.val + 1))]
    have hPt : ∀ ω ∈ support (sampleTape NovaROAns N_max),
        (match runView pp detProver ω with
         | none => 0
         | some v0 => if (cfg.getSp v0.2.1).c == 0 then (1 : ℝ≥0∞) else 0) ≤
        ∑ j : Fin N_max, (if evAt j ω then (1 : ℝ≥0∞) else 0) := by
      intro ω hω
      have hLen : ω.length = N_max := sampleTape_length NovaROAns N_max hω
      cases hRV : runView pp detProver ω with
      | none => exact bot_le
      | some v0 =>
          dsimp only
          have hTake := runView_ans_take_eq pp detProver hQG hLen hRV
          have hCLt := stage4Slot_lt_ans_len cfg hRV .c
          dsimp only [stage4Slot] at hCLt
          split_ifs with hZ
          · have hjLt : (cfg.getSp v0.2.1).cSlot < N_max := by omega
            let j0 : Fin N_max := ⟨(cfg.getSp v0.2.1).cSlot, hjLt⟩
            refine le_trans ?_ (Finset.single_le_sum (f := fun j : Fin N_max => if evAt j ω then (1 : ℝ≥0∞) else 0)
              (fun _ _ => bot_le) (Finset.mem_univ j0))
            have hAt : evAt j0 ω := by
              dsimp only [evAt, j0]; rw [hRV]
              exact ⟨rfl, Finset.mem_singleton.mpr (by simpa using hZ)⟩
            simp [hAt]
          · exact bot_le
    refine le_trans (MeasureTheory.lintegral_mono_ae
      (evalDist.ae_of_forall_mem_support _ _ MeasurableSet.of_discrete hPt)) ?_
    calc (∫⁻ ω : List NovaROAns, ∑ j : Fin N_max, (if evAt j ω then (1 : ℝ≥0∞) else 0)
            ∂𝒟[sampleTape NovaROAns N_max])
        = ∑ j : Fin N_max, ∫⁻ pref : List NovaROAns, W j pref ∂𝒟[sampleTape NovaROAns (j.val + 1)] := by
            rw [MeasureTheory.lintegral_finsetSum _ fun _ _ => Measurable.of_discrete]
            refine Finset.sum_congr rfl fun j _ => ?_
            rw [lintegral_sampleTape_split (j.val + 1) (Nat.succ_le_of_lt j.isLt)]
      _ ≤ (Q + 1 : ℝ≥0∞) * ((1 : ℝ≥0∞) / (cfg.nMod : ℝ≥0∞)) := by
            refine sum_prefix_le_of_uniqueAfterProver hQ cfg.uniq_c W _ ?_ ?_
            · intro j pref hPrefLen _
              dsimp only [W]
              rw [← s4_prEvent_eq_lintegral_ite]
              have hHit := prefill_single_hit_le pp detProver hQG cfg.modLimbs cfg.nMod
                cfg.hMod cfg.hModEq cfg.hPos cfg.hBound cfg.ofCanonical cfg.hof false
                (fun d => (cfg.getSp d).cSlot) (fun d => (cfg.getSp d).c) hMatchesC j pref hPrefLen {0}
              simpa only [Finset.card_singleton, Nat.cast_one, Bool.false_eq_true, ite_false] using hHit
            · intro j pref _ hNoWit
              dsimp only [W]
              have hAll0 : ∀ tail : List NovaROAns, (if evAt j (pref ++ tail) then (1 : ℝ≥0∞) else 0) = 0 := by
                intro tail
                split_ifs with hEv
                · exfalso
                  dsimp only [evAt] at hEv
                  cases hRV : runView pp detProver (pref ++ tail) with
                  | none => rw [hRV] at hEv; exact hEv
                  | some v' => rw [hRV] at hEv; exact hNoWit ⟨tail, v', hRV, hEv.1⟩
                · rfl
              simp [hAll0]
  -- Term 2: `FirstSuccess` exhaustion at `cSlot`:
  have hExh := ack_firstSuccess_exhaust_le hQ hQG cfg.uniq_c ok
    (fun b v h => by simpa [ok] using h) cont B hB
  dsimp only at hExh
  -- Term 3: `o0.cInv == o1.cInv` collision at `cSlot`:
  have hColl := ack_firstSuccess_hit_le_term hQ hQG cfg.uniq_c ok
    (fun b v h => by simpa [ok] using h) cont outerDist hOuterLe valid bad B
    ((1 : ℝ≥0∞) / (cfg.nMod : ℝ≥0∞)) (by
      intro j pref c0 hPrefLen _
      have h := stage4RerunAt_chal_hit_le pp detProver hQG cfg.modLimbs cfg.nMod
        cfg.hMod cfg.hModEq cfg.hPos cfg.hBound cfg.ofCanonical cfg.hof false
        (fun d => (cfg.getSp d).cSlot) (fun d => (cfg.getSp d).c) hMatchesC cont (bad c0) {c0⁻¹}
        (fun v' o1 x hSupp hx hBad => by
          dsimp only [cont] at hSupp
          rw [evalPureRew_pure, support_pure, Set.mem_singleton_iff] at hSupp
          have hBase : stage4SolveBase k cfg.getSp cfg.getZ12 cfg.getWUEU v' = some o1 := by
            rw [← hx, hSupp]
          have hP1 := stage4SolveBase_props k cfg.getSp cfg.getZ12 cfg.getWUEU v' hBase
          have hEqC : c0 = o1.cInv := by simpa [bad] using hBad
          rw [Finset.mem_singleton, hEqC, hP1.2.2.2.2.2.2.1, inv_inv])
        j pref hPrefLen
      refine le_trans (le_trans (le_of_eq (s4_prEvent_congr_pred _ fun x => by cases x.1 <;> rfl)) h) ?_
      simp only [Finset.card_singleton, Nat.cast_one, Bool.false_eq_true, ite_false, le_refl])
  dsimp only at hColl
  -- Combine pointwise:
  have hPt : ∀ ω ∈ support (sampleTape NovaROAns N_max),
      (match runView pp detProver ω with
       | none => 0
       | some v0 =>
           Pr{let x ← (evalPureRew pp detProver N_max
             (stage4SolveC pp.shapePrimary pp.shapeSecondary k cfg.getSp cfg.getZ12 cfg.getWUEU B v0))}[x.1 = none]) ≤
      (match runView pp detProver ω with
       | none => 0
       | some v0 => if (cfg.getSp v0.2.1).c == 0 then (1 : ℝ≥0∞) else 0) +
      ((match runView pp detProver ω with
       | none => 0
       | some v0 =>
           if ok (slotOf v0) v0 = true ∧ slotOf v0 < v0.2.2.2.length then
             Pr{let x ← evalPureRew pp detProver N_max (cont v0)}[x.1.isSome] *
               Pr{let x ← (evalPureRew pp detProver N_max
                 (VCVio.Algorithms.FirstSuccess.run
                   (stage4RerunAt pp.shapePrimary pp.shapeSecondary
                     (v0.2.2.2.take (slotOf v0 + 1)) (ok (slotOf v0)) cont) B))}[¬ x.1.isSome]
           else 0) +
       ackOuterTerm pp detProver N_max slotOf ok cont outerDist valid bad B ω) := by
    intro ω _
    cases hRV : runView pp detProver ω with
    | none => simp [ackOuterTerm, hRV]
    | some v0 =>
        dsimp only [ackOuterTerm]
        rw [hRV]
        dsimp only
        have hSz := stage4_view_sizes_nonZero cfg hRV
        have hCLt := Nat.lt_of_succ_lt (stage4Slot_lt_ans_len cfg hRV .c)
        dsimp only [stage4Slot] at hCLt
        have hOk0 : ok (slotOf v0) v0 = true := by simp [ok, slotOf]
        have hGuard : ok (slotOf v0) v0 = true ∧ slotOf v0 < v0.2.2.2.length := ⟨hOk0, hCLt⟩
        dsimp only [stage4SolveC]
        have hCondC : (!((cfg.getSp v0.2.1).cSlot < v0.2.2.2.length)) = false := by
          simp only [Bool.not_eq_false', decide_eq_true_eq]; exact hCLt
        simp only [hCondC, Bool.false_eq_true, ↓reduceIte]
        rw [ite_eq_left_of_eq_true _ _ (eq_true hGuard), ite_eq_left_of_eq_true _ _ (eq_true hGuard)]
        cases hBase : stage4SolveBase k cfg.getSp cfg.getZ12 cfg.getWUEU v0 with
        | none =>
            have hcZ : (cfg.getSp v0.2.1).c == 0 := by
              dsimp only [stage4SolveBase] at hBase
              split_ifs at hBase with hIf
              dsimp only [k] at hIf
              simp only [Bool.or_eq_true, bne_iff_ne, ne_eq, hSz.2.1, hSz.2.2.1, not_true_eq_false, or_false] at hIf
              exact hIf
            simp only [hcZ, ↓reduceIte, evalPureRew_pure, prEvent_pure]
            exact le_self_add
        | some o0 =>
            have hCont1 : Pr{let x ← evalPureRew pp detProver N_max (cont v0)}[x.1.isSome] = 1 := by
              dsimp only [cont]; rw [evalPureRew_pure, hBase, prEvent_pure]; simp
            have hOutEq : outerDist v0 = pure (some o0.cInv) := by dsimp only [outerDist]; rw [hBase]
            rw [hCont1, one_mul, hOutEq, evalDist_pure, MeasureTheory.lintegral_dirac' _ Measurable.of_discrete]
            dsimp only [valid]
            simp only [↓reduceIte]
            refine le_trans ?_ le_add_self
            let _ : MeasurableSpace (Option (Stage4LinOut F (2 ^ k) k) × Nat) := ⊤
            rw [evalPureRew_option_bind_none_eq] <;> try rfl
            refine add_le_add (le_of_eq (prEvent_option_eq_none_eq_not_isSome _)) ?_
            rw [s4_prEvent_eq_lintegral_ite]
            refine MeasureTheory.lintegral_mono fun x1 => ?_
            cases hx1 : x1.1 with
            | none => simp
            | some o1 =>
                dsimp only [bad]
                split_ifs with hEqC
                · simp [evalPureRew_pure]
                · simp [evalPureRew_pure]
  refine le_trans (MeasureTheory.lintegral_mono_ae
    (evalDist.ae_of_forall_mem_support _ _ MeasurableSet.of_discrete hPt)) ?_
  rw [MeasureTheory.lintegral_add_left Measurable.of_discrete,
    MeasureTheory.lintegral_add_left Measurable.of_discrete]
  refine le_trans (add_le_add hC0Le (add_le_add hExh hColl)) ?_
  have hArith :
      (Q + 1 : ℝ≥0∞) * ((1 : ℝ≥0∞) / (cfg.nMod : ℝ≥0∞)) +
        ((Q + 1 : ℝ≥0∞) / (B : ℝ≥0∞) + (Q + 1 : ℝ≥0∞) * ((1 : ℝ≥0∞) / (cfg.nMod : ℝ≥0∞))) =
      (Q + 1 : ℝ≥0∞) * ((2 : ℝ≥0∞) / (cfg.nMod : ℝ≥0∞) + (1 : ℝ≥0∞) / (B : ℝ≥0∞)) := by
    have h11 : (1 : ℝ≥0∞) / (cfg.nMod : ℝ≥0∞) + (1 : ℝ≥0∞) / (cfg.nMod : ℝ≥0∞) =
        (2 : ℝ≥0∞) / (cfg.nMod : ℝ≥0∞) := by
      rw [← ENNReal.add_div]; norm_num
    rw [← mul_one_div (Q + 1 : ℝ≥0∞) (B : ℝ≥0∞), ← mul_add, ← mul_add, ← h11]
    ring
  exact le_of_eq hArith

/-- Failure probability bound for `stage4SolveU ... rem` (`rem ≤ k`). -/
lemma stage4SolveU_fail_le {arity Q : Nat} {UserH F : Type} [FieldModel F]
    {pp : PublicParams arity UserH}
    {detProver : OracleComp NovaROSpec (Nat × Vector VestaFp arity × CompressedSNARK arity)}
    {hQ : OracleComp.IsQueryBoundP detProver (fun _ => True) Q}
    (cfg : BranchCfg F pp detProver hQ) (B : Nat) (hB : 0 < B) :
    ∀ (rem : Nat), rem ≤ cfg.shape.numRoundsK →
    let N_max := Q + boundaryVerQueryBound pp
    let k := cfg.shape.numRoundsK
    let : MeasurableSpace (List NovaROAns) := ⊤
    (∫⁻ ω : List NovaROAns,
      (match runView pp detProver ω with
       | none => 0
       | some v0 =>
           Pr{let x ← (evalPureRew pp detProver N_max
             (stage4SolveU pp.shapePrimary pp.shapeSecondary k cfg.getSp cfg.getZ12 cfg.getWUEU B rem v0))}[x.1 = none])
      ∂𝒟[sampleTape NovaROAns N_max]) ≤
    (Q + 1 : ℝ≥0∞) *
      (((12 * rem : Nat) : ℝ≥0∞) / ((cfg.nMod - 1 : Nat) : ℝ≥0∞) +
        (2 : ℝ≥0∞) / (cfg.nMod : ℝ≥0∞) +
        ((2 * rem + 1 : Nat) : ℝ≥0∞) / (B : ℝ≥0∞)) := by
  intro rem
  induction rem with
  | zero =>
      intro _
      dsimp only [stage4SolveU]
      simpa using stage4SolveC_fail_le cfg B hB
  | succ rem ih =>
      intro hRemLe
      dsimp only
      let N_max := Q + boundaryVerQueryBound pp
      let k := cfg.shape.numRoundsK
      have hQG := detCompressedSNARKROMGame_isQueryBoundP pp detProver hQ
      let : MeasurableSpace (List NovaROAns) := ⊤
      let : MeasurableSpace (Option (LinFunc F k)) := ⊤
      let : MeasurableSpace (Option (Stage4LinOut F (2 ^ k) k) × Nat) := ⊤
      let j : Nat := k - 1 - rem
      let j₀ : Fin k := ⟨j, by omega⟩
      have hRemBack : k - 1 - j₀.val = rem := by dsimp only [j₀, j]; omega
      let slotOf : BoundaryRunView arity → Nat := fun v => (cfg.getSp v.2.1).uSlots.getD j 0
      let ok : Nat → BoundaryRunView arity → Bool := fun b v =>
        j < (cfg.getSp v.2.1).uSlots.length && (cfg.getSp v.2.1).uSlots.getD j 0 == b
      let cont : BoundaryRunView arity → BoundaryRewindM arity (Option (Stage4LinOut F (2 ^ k) k)) :=
        stage4SolveU pp.shapePrimary pp.shapeSecondary k cfg.getSp cfg.getZ12 cfg.getWUEU B rem
      have hOk : ∀ b v, ok b v = true → slotOf v = b := fun b v h =>
        (by simpa [ok, slotOf, Bool.and_eq_true] using h : _ ∧ _).2
      -- Term 1: IH on `cont`:
      have hIH := ih (by omega)
      dsimp only at hIH
      -- Term 2 & Term 5: `FirstSuccess` exhaustion at `uSlots[j]`:
      have hExh := ack_firstSuccess_exhaust_le hQ hQG (cfg.uniq_u j (by omega)) ok hOk cont B hB
      dsimp only at hExh
      -- Term 3: `o0.uL.getD j 0 = 0`:
      let L_x0 : LinFunc F k := (LinFunc.ofConst (k := k) 0).setU j₀ 1 0
      have hT3 := stage4SolveU_linfunc_le cfg B j₀ (fun _ _ => some L_x0) (fun _ _ L h => by
        injection h with hEq; subst hEq
        refine ⟨Or.inl (by simp [L_x0, LinFunc.setU]), by simp [L_x0, LinFunc.setU, LinFunc.ofConst], fun i hi => ?_⟩
        have hNe : i ≠ j₀ := fun hE => by subst hE; exact Nat.lt_irrefl _ hi
        simp [L_x0, LinFunc.setU, LinFunc.ofConst, Function.update_of_ne hNe])
      dsimp only at hT3
      -- Term 4: `x0 ≠ 0 ∧ det01 = 0` via `ack_firstSuccess_sup_le` + `stage4SolveU_linfunc_le`:
      let validU : Nat → List NovaROAns → LinFunc F k → Prop := fun _ _ L =>
        (L.uL j₀ ≠ 0 ∨ L.uR j₀ ≠ 0) ∧ L.cInv = 0 ∧
        ∀ i : Fin k, j₀.val < i.val → L.uL i = 0 ∧ L.uR i = 0
      let badU : LinFunc F k → Stage4LinOut F (2 ^ k) k → Bool := fun L o => evalLinFunc L o == 0
      let outer1 : BoundaryRunView arity → ProbComp (Option (LinFunc F k)) := fun v0 =>
        evalPureRew pp detProver N_max (cont v0) >>= fun x0 =>
          match x0.1 with
          | none => pure none
          | some o0 =>
              let x0v := o0.uL.getD j 0; let y0v := o0.uR.getD j 0
              if x0v == 0 then pure none
              else pure (some ((LinFunc.ofConst (k := k) 0).setU j₀ (-y0v) x0v))
      have hOuter1Le : ∀ v0, ok (slotOf v0) v0 = true →
          Pr{let y ← outer1 v0}[y.isSome] ≤ Pr{let x ← evalPureRew pp detProver N_max (cont v0)}[x.1.isSome] := by
        intro v0 _
        exact prEvent_bind_option_isSome_le _ _ (fun _ => rfl)
      obtain ⟨yStar1, hyValid1, hSup1⟩ := ack_firstSuccess_sup_le_term hQG slotOf ok hOk cont outer1 hOuter1Le validU badU B
      have hT4 : (∫⁻ ω : List NovaROAns, ackOuterTerm pp detProver N_max slotOf ok cont outer1 validU badU B ω
          ∂𝒟[sampleTape NovaROAns N_max]) ≤
          (Q + 1 : ℝ≥0∞) * ((4 : ℝ≥0∞) / ((cfg.nMod - 1 : Nat) : ℝ≥0∞)) := by
        refine hSup1.trans (le_trans (MeasureTheory.lintegral_mono fun ω => ?_)
          (stage4SolveU_linfunc_le cfg B j₀ yStar1 hyValid1))
        cases runView pp detProver ω with
        | none => rfl
        | some v0 =>
            dsimp only
            split_ifs with h1 h2
            · cases yStar1 (slotOf v0) (ω.take (slotOf v0 + 1)) with
              | none => exact le_rfl
              | some _ =>
                  rw [hRemBack]
                  exact le_of_eq (s4_prEvent_congr_pred _ fun x => by cases x.1 <;> rfl)
            · exfalso
              have h1' : j < (cfg.getSp v0.2.1).uSlots.length ∧ slotOf v0 < N_max :=
                ⟨(by simpa [ok, Bool.and_eq_true] using h1.1 : _ ∧ _).1, h1.2⟩
              exact h2 h1'
            · exact bot_le
            · exact le_rfl
      -- Term 6: `det01 ≠ 0 ∧ det = 0` via `ack_firstSuccess_sup_le_term` + `stage4SolveU_linfunc_le`:
      let outer2 : BoundaryRunView arity → ProbComp (Option (LinFunc F k)) := fun v0 =>
        evalPureRew pp detProver N_max (cont v0) >>= fun x0 =>
          match x0.1 with
          | none => pure none
          | some o0 =>
              evalPureRew pp detProver N_max
                (VCVio.Algorithms.FirstSuccess.run
                  (stage4RerunAt pp.shapePrimary pp.shapeSecondary
                    (v0.2.2.2.take (slotOf v0 + 1)) (ok (slotOf v0)) cont) B) >>= fun x1 =>
                match x1.1 with
                | none => pure none
                | some o1 =>
                    let x0v := o0.uL.getD j 0; let y0v := o0.uR.getD j 0
                    let x1v := o1.uL.getD j 0; let y1v := o1.uR.getD j 0
                    let det01 := x0v * y1v - x1v * y0v
                    if det01 == 0 then pure none
                    else pure (some ((LinFunc.ofConst (k := k) det01).setU j₀ (y0v - y1v) (x1v - x0v)))
      have hOuter2Le : ∀ v0, ok (slotOf v0) v0 = true →
          Pr{let y ← outer2 v0}[y.isSome] ≤ Pr{let x ← evalPureRew pp detProver N_max (cont v0)}[x.1.isSome] := by
        intro v0 _
        exact prEvent_bind_option_isSome_le _ _ (fun _ => rfl)
      obtain ⟨yStar2, hyValid2, hSup2⟩ := ack_firstSuccess_sup_le_term hQG slotOf ok hOk cont outer2 hOuter2Le validU badU B
      have hT6 : (∫⁻ ω : List NovaROAns, ackOuterTerm pp detProver N_max slotOf ok cont outer2 validU badU B ω
          ∂𝒟[sampleTape NovaROAns N_max]) ≤
          (Q + 1 : ℝ≥0∞) * ((4 : ℝ≥0∞) / ((cfg.nMod - 1 : Nat) : ℝ≥0∞)) := by
        refine hSup2.trans (le_trans (MeasureTheory.lintegral_mono fun ω => ?_)
          (stage4SolveU_linfunc_le cfg B j₀ yStar2 hyValid2))
        cases runView pp detProver ω with
        | none => rfl
        | some v0 =>
            dsimp only
            split_ifs with h1 h2
            · cases yStar2 (slotOf v0) (ω.take (slotOf v0 + 1)) with
              | none => exact le_rfl
              | some _ =>
                  rw [hRemBack]
                  exact le_of_eq (s4_prEvent_congr_pred _ fun x => by cases x.1 <;> rfl)
            · exfalso
              have h1' : j < (cfg.getSp v0.2.1).uSlots.length ∧ slotOf v0 < N_max :=
                ⟨(by simpa [ok, Bool.and_eq_true] using h1.1 : _ ∧ _).1, h1.2⟩
              exact h2 h1'
            · exact bot_le
            · exact le_rfl
      -- Pointwise decomposition of `stage4SolveU (rem + 1) v0`:
      have hPt : ∀ ω ∈ support (sampleTape NovaROAns N_max),
          (match runView pp detProver ω with
           | none => 0
           | some v0 =>
               Pr{let x ← (evalPureRew pp detProver N_max
                 (stage4SolveU pp.shapePrimary pp.shapeSecondary k cfg.getSp cfg.getZ12 cfg.getWUEU B (rem + 1) v0))}[x.1 = none]) ≤
          (match runView pp detProver ω with
           | none => 0
           | some v0 => Pr{let x ← evalPureRew pp detProver N_max (cont v0)}[x.1 = none]) +
          ((match runView pp detProver ω with
            | none => 0
            | some v0 =>
                if ok (slotOf v0) v0 = true ∧ slotOf v0 < v0.2.2.2.length then
                  Pr{let x ← evalPureRew pp detProver N_max (cont v0)}[x.1.isSome] *
                    Pr{let x ← (evalPureRew pp detProver N_max
                      (VCVio.Algorithms.FirstSuccess.run
                        (stage4RerunAt pp.shapePrimary pp.shapeSecondary
                          (v0.2.2.2.take (slotOf v0 + 1)) (ok (slotOf v0)) cont) B))}[¬ x.1.isSome]
                else 0) +
           ((match runView pp detProver ω with
             | none => 0
             | some v0 =>
                 if j₀.val < (cfg.getSp v0.2.1).uSlots.length ∧ (cfg.getSp v0.2.1).uSlots.getD j₀.val 0 < N_max then
                   Pr{let x ← (evalPureRew pp detProver N_max
                     (stage4SolveU pp.shapePrimary pp.shapeSecondary k cfg.getSp cfg.getZ12 cfg.getWUEU B (k - 1 - j₀.val) v0))}[
                     (match x.1 with | some o => evalLinFunc L_x0 o == 0 | none => false) = true]
                 else 0) +
            (ackOuterTerm pp detProver N_max slotOf ok cont outer1 validU badU B ω +
             ((match runView pp detProver ω with
               | none => 0
               | some v0 =>
                   if ok (slotOf v0) v0 = true ∧ slotOf v0 < v0.2.2.2.length then
                     Pr{let x ← evalPureRew pp detProver N_max (cont v0)}[x.1.isSome] *
                       Pr{let x ← (evalPureRew pp detProver N_max
                         (VCVio.Algorithms.FirstSuccess.run
                           (stage4RerunAt pp.shapePrimary pp.shapeSecondary
                             (v0.2.2.2.take (slotOf v0 + 1)) (ok (slotOf v0)) cont) B))}[¬ x.1.isSome]
                   else 0) +
              ackOuterTerm pp detProver N_max slotOf ok cont outer2 validU badU B ω)))) := by
        intro ω hω
        have hLen : ω.length = N_max := sampleTape_length NovaROAns N_max hω
        cases hRV : runView pp detProver ω with
        | none => simp [ackOuterTerm, hRV]
        | some v0 =>
            dsimp only [ackOuterTerm]
            rw [hRV]
            dsimp only
            have hSz := stage4_view_sizes_nonZero cfg hRV
            have hTake := runView_ans_take_eq pp detProver hQG hLen hRV
            have hULt := Nat.lt_of_succ_lt (stage4Slot_lt_ans_len cfg hRV (.u j₀))
            dsimp only [stage4Slot, j₀] at hULt
            have hOk0 : ok (slotOf v0) v0 = true := by simp [ok, slotOf, hSz.1, j]; omega
            have hGuard : ok (slotOf v0) v0 = true ∧ slotOf v0 < v0.2.2.2.length := ⟨hOk0, hULt⟩
            have hGuard3 : j₀.val < (cfg.getSp v0.2.1).uSlots.length ∧ (cfg.getSp v0.2.1).uSlots.getD j₀.val 0 < N_max :=
              ⟨by rw [hSz.1]; exact j₀.isLt, lt_of_lt_of_le hULt hTake.1⟩
            dsimp only [stage4SolveU]
            have hCondU : (!(rem < k && (k - 1 - rem) < (cfg.getSp v0.2.1).uSlots.length &&
                (cfg.getSp v0.2.1).uSlots.getD (k - 1 - rem) 0 < v0.2.2.2.length)) = false := by
              simp only [Bool.not_eq_false', Bool.and_eq_true, decide_eq_true_eq]
              exact ⟨⟨by omega, by rw [hSz.1]; omega⟩, hULt⟩
            simp only [hCondU, Bool.false_eq_true, ↓reduceIte]
            rw [ite_eq_left_of_eq_true _ _ (eq_true hGuard), ite_eq_left_of_eq_true _ _ (eq_true hGuard),
              ite_eq_left_of_eq_true _ _ (eq_true hGuard), ite_eq_left_of_eq_true _ _ (eq_true hGuard3)]
            rw [evalPureRew_option_bind_none_eq] <;> try rfl
            refine add_le_add le_rfl ?_
            -- Now bound the `∫⁻ x0` over `cont v0`:
            rw [hRemBack]
            have hT3Int : Pr{let x ← (evalPureRew pp detProver N_max (cont v0))}[
                (match x.1 with | some o => evalLinFunc L_x0 o == 0 | none => false) = true] =
                ∫⁻ x : Option (Stage4LinOut F (2 ^ k) k) × Nat,
                  (if (match x.1 with | some o => evalLinFunc L_x0 o == 0 | none => false) = true then (1 : ℝ≥0∞) else 0)
                  ∂𝒟[evalPureRew pp detProver N_max (cont v0)] :=
              s4_prEvent_eq_lintegral_ite _ _
            have hExhInt : Pr{let x ← evalPureRew pp detProver N_max (cont v0)}[x.1.isSome] *
                Pr{let x ← (evalPureRew pp detProver N_max
                  (VCVio.Algorithms.FirstSuccess.run
                    (stage4RerunAt pp.shapePrimary pp.shapeSecondary
                      (v0.2.2.2.take (slotOf v0 + 1)) (ok (slotOf v0)) cont) B))}[¬ x.1.isSome] =
                ∫⁻ x : Option (Stage4LinOut F (2 ^ k) k) × Nat,
                  (match x.1 with
                   | none => 0
                   | some _ => Pr{let x ← (evalPureRew pp detProver N_max
                       (VCVio.Algorithms.FirstSuccess.run
                         (stage4RerunAt pp.shapePrimary pp.shapeSecondary
                           (v0.2.2.2.take (slotOf v0 + 1)) (ok (slotOf v0)) cont) B))}[¬ x.1.isSome])
                  ∂𝒟[evalPureRew pp detProver N_max (cont v0)] := by
              rw [← lintegral_option_isSome_const]
              exact MeasureTheory.lintegral_congr fun x => by cases x.1 <;> rfl
            dsimp only [cont] at hT3Int hExhInt ⊢
            rw [hExhInt, hT3Int,
              lintegral_evalDist_bind_of_discrete _ _ Measurable.of_discrete,
              lintegral_evalDist_bind_of_discrete _ _ Measurable.of_discrete]
            rw [← MeasureTheory.lintegral_add_left Measurable.of_discrete,
              ← MeasureTheory.lintegral_add_left Measurable.of_discrete,
              ← MeasureTheory.lintegral_add_left Measurable.of_discrete,
              ← MeasureTheory.lintegral_add_left Measurable.of_discrete]
            refine MeasureTheory.lintegral_mono fun x0 => ?_
            cases x0.1 with
            | none => simp
            | some o0 =>
                dsimp only
                set x0v := o0.uL.getD j 0
                set y0v := o0.uR.getD j 0
                by_cases hx0Z : x0v = 0
                · -- `x0v = 0`: covered completely by Term 3 (`evalLinFunc L_x0 o0 = 0`, which equals `1`)!
                  have hEv3 : (evalLinFunc L_x0 o0 == 0) = true := by
                    simp only [beq_iff_eq, L_x0, evalLinFunc_ofConst_setU, j₀]
                    simpa [x0v] using hx0Z
                  have hT3One : (if (evalLinFunc L_x0 o0 == 0) = true then (1 : ℝ≥0∞) else 0) = 1 := by
                    simp [hEv3]
                  calc Pr{let y ← evalPureRew pp detProver N_max _}[y.1 = none]
                      ≤ 1 := prEvent_le_one _
                    _ = (if (evalLinFunc L_x0 o0 == 0) = true then (1 : ℝ≥0∞) else 0) := hT3One.symm
                    _ ≤ _ := le_trans le_self_add le_add_self
                · -- `x0v ≠ 0`: split on `o1`, then `o2`!
                  have hx0B : (x0v == 0) = false := beq_false_of_ne hx0Z
                  rw [evalPureRew_option_bind_none_eq] <;> try rfl
                  rw [prEvent_option_eq_none_eq_not_isSome]
                  refine add_le_add le_rfl ?_
                  refine le_trans ?_ le_add_self
                  -- Term 4 (`outer1`) + Term 5 (`exhaust2`) + Term 6 (`outer2`):
                  have hVal1 : validU (slotOf v0) (v0.2.2.2.take (slotOf v0 + 1))
                      ((LinFunc.ofConst (k := k) 0).setU j₀ (-y0v) x0v) := by
                    refine ⟨Or.inr (by simp [LinFunc.setU, hx0Z]), by simp [LinFunc.setU, LinFunc.ofConst], fun i hi => ?_⟩
                    have hNe : i ≠ j₀ := fun hE => by subst hE; exact Nat.lt_irrefl _ hi
                    simp [LinFunc.setU, LinFunc.ofConst, Function.update_of_ne hNe]
                  simp only [hx0B, Bool.false_eq_true, ↓reduceIte, evalDist_pure,
                    MeasureTheory.lintegral_dirac' _ Measurable.of_discrete]
                  rw [ite_eq_left_of_eq_true _ _ (eq_true hVal1),
                    s4_prEvent_eq_lintegral_ite,
                    lintegral_evalDist_bind_of_discrete _ _ Measurable.of_discrete]
                  let tr1 := evalPureRew pp detProver N_max
                    (VCVio.Algorithms.FirstSuccess.run
                      (stage4RerunAt pp.shapePrimary pp.shapeSecondary
                        (v0.2.2.2.take (slotOf v0 + 1)) (ok (slotOf v0))
                        (stage4SolveU pp.shapePrimary pp.shapeSecondary k cfg.getSp cfg.getZ12 cfg.getWUEU B rem)) B)
                  have hExh2Bound :
                      (∫⁻ x1 : Option (Stage4LinOut F (2 ^ k) k) × Nat,
                        (match x1.1 with
                         | none => 0
                         | some o1 =>
                             if (x0v * o1.uR.getD j 0 - o1.uL.getD j 0 * y0v == 0) = true then 0
                             else Pr{let x ← tr1}[¬ x.1.isSome]) ∂𝒟[tr1]) ≤
                      Pr{let x ← tr1}[¬ x.1.isSome] :=
                    lintegral_evalDist_le_const tr1 _ _ fun x1 => by
                      cases x1.1 with
                      | none => exact bot_le
                      | some _ => dsimp only; split_ifs <;> [exact bot_le; exact le_rfl]
                  refine le_trans ?_ (add_le_add le_rfl (add_le_add hExh2Bound le_rfl))
                  dsimp only [tr1]
                  rw [← MeasureTheory.lintegral_add_left Measurable.of_discrete,
                    ← MeasureTheory.lintegral_add_left Measurable.of_discrete]
                  refine MeasureTheory.lintegral_mono fun x1 => ?_
                  cases x1.1 with
                  | none => simp
                  | some o1 =>
                      dsimp only
                      set x1v := o1.uL.getD j 0
                      set y1v := o1.uR.getD j 0
                      set d01 := x0v * y1v - x1v * y0v
                      by_cases hd01 : d01 = 0
                      · have hd01B : (d01 == 0) = true := beq_iff_eq.mpr hd01
                        have hBad1 : badU ((LinFunc.ofConst (k := k) 0).setU j₀ (-y0v) x0v) o1 = true := by
                          simp only [badU, beq_iff_eq, evalLinFunc_ofConst_setU, j₀]
                          calc 0 + -y0v * o1.uL.getD j 0 + x0v * o1.uR.getD j 0 = d01 := by dsimp only [d01, x1v, y1v]; ring
                            _ = 0 := hd01
                        simp only [hd01B, ↓reduceIte, hBad1, evalPureRew_pure, prEvent_pure]
                        exact le_self_add
                      · have hd01B : (d01 == 0) = false := beq_false_of_ne hd01
                        simp only [hd01B, Bool.false_eq_true, ↓reduceIte, evalDist_pure,
                          MeasureTheory.lintegral_dirac' _ Measurable.of_discrete]
                        refine le_trans ?_ le_add_self
                        rw [evalPureRew_option_bind_none_eq] <;> try rfl
                        rw [prEvent_option_eq_none_eq_not_isSome]
                        refine add_le_add le_rfl ?_
                        have hVal2 : validU (slotOf v0) (v0.2.2.2.take (slotOf v0 + 1))
                            ((LinFunc.ofConst (k := k) d01).setU j₀ (y0v - y1v) (x1v - x0v)) := by
                          refine ⟨?_, by simp [LinFunc.setU, LinFunc.ofConst], fun i hi => ?_⟩
                          · simp only [LinFunc.setU, Function.update_self]
                            by_contra hBoth
                            rw [not_or, not_ne_iff, not_ne_iff] at hBoth
                            have hyEq : y0v = y1v := sub_eq_zero.mp hBoth.1
                            have hxEq : x1v = x0v := sub_eq_zero.mp hBoth.2
                            apply hd01; dsimp only [d01]; rw [hyEq, hxEq]; ring
                          · have hNe : i ≠ j₀ := fun hE => by subst hE; exact Nat.lt_irrefl _ hi
                            simp [LinFunc.setU, LinFunc.ofConst, Function.update_of_ne hNe]
                        rw [ite_eq_left_of_eq_true _ _ (eq_true hVal2), s4_prEvent_eq_lintegral_ite]
                        refine MeasureTheory.lintegral_mono fun x2 => ?_
                        cases x2.1 with
                        | none => simp
                        | some o2 =>
                            dsimp only [badU]
                            split_ifs with hDet hBad2
                            · simp [evalPureRew_pure]
                            · exfalso; apply hBad2
                              simp only [beq_iff_eq] at hDet ⊢
                              rw [evalLinFunc_ofConst_setU]
                              dsimp only [j₀]
                              calc d01 + (y0v - y1v) * o2.uL.getD j 0 + (x1v - x0v) * o2.uR.getD j 0
                                  = (x1v * o2.uR.getD j 0 - o2.uL.getD j 0 * y1v) +
                                    (o2.uL.getD j 0 * y0v - x0v * o2.uR.getD j 0) + d01 := by ring
                                _ = 0 := hDet
                            · simp [evalPureRew_pure]
                            · simp [evalPureRew_pure]
      refine le_trans (MeasureTheory.lintegral_mono_ae
        (evalDist.ae_of_forall_mem_support _ _ MeasurableSet.of_discrete hPt)) ?_
      rw [MeasureTheory.lintegral_add_left Measurable.of_discrete,
        MeasureTheory.lintegral_add_left Measurable.of_discrete,
        MeasureTheory.lintegral_add_left Measurable.of_discrete,
        MeasureTheory.lintegral_add_left Measurable.of_discrete,
        MeasureTheory.lintegral_add_left Measurable.of_discrete]
      refine le_trans (add_le_add hIH (add_le_add hExh (add_le_add hT3 (add_le_add hT4 (add_le_add hExh hT6))))) ?_
      have hArith :
          (Q + 1 : ℝ≥0∞) *
              (((12 * rem : Nat) : ℝ≥0∞) / ((cfg.nMod - 1 : Nat) : ℝ≥0∞) +
                (2 : ℝ≥0∞) / (cfg.nMod : ℝ≥0∞) +
                ((2 * rem + 1 : Nat) : ℝ≥0∞) / (B : ℝ≥0∞)) +
            ((Q + 1 : ℝ≥0∞) / (B : ℝ≥0∞) +
              ((Q + 1 : ℝ≥0∞) * ((4 : ℝ≥0∞) / ((cfg.nMod - 1 : Nat) : ℝ≥0∞)) +
                ((Q + 1 : ℝ≥0∞) * ((4 : ℝ≥0∞) / ((cfg.nMod - 1 : Nat) : ℝ≥0∞)) +
                  ((Q + 1 : ℝ≥0∞) / (B : ℝ≥0∞) +
                    (Q + 1 : ℝ≥0∞) * ((4 : ℝ≥0∞) / ((cfg.nMod - 1 : Nat) : ℝ≥0∞)))))) =
          (Q + 1 : ℝ≥0∞) *
            (((12 * (rem + 1) : Nat) : ℝ≥0∞) / ((cfg.nMod - 1 : Nat) : ℝ≥0∞) +
              (2 : ℝ≥0∞) / (cfg.nMod : ℝ≥0∞) +
              ((2 * (rem + 1) + 1 : Nat) : ℝ≥0∞) / (B : ℝ≥0∞)) := by
        have h12 : ((12 * rem : Nat) : ℝ≥0∞) / ((cfg.nMod - 1 : Nat) : ℝ≥0∞) +
            (4 : ℝ≥0∞) / ((cfg.nMod - 1 : Nat) : ℝ≥0∞) +
            (4 : ℝ≥0∞) / ((cfg.nMod - 1 : Nat) : ℝ≥0∞) +
            (4 : ℝ≥0∞) / ((cfg.nMod - 1 : Nat) : ℝ≥0∞) =
            ((12 * (rem + 1) : Nat) : ℝ≥0∞) / ((cfg.nMod - 1 : Nat) : ℝ≥0∞) := by
          rw [← ENNReal.add_div, ← ENNReal.add_div, ← ENNReal.add_div]
          congr 1
          have hNat : 12 * rem + 4 + 4 + 4 = 12 * (rem + 1) := by omega
          rw [← hNat]; push_cast; rfl
        have hB2 : ((2 * rem + 1 : Nat) : ℝ≥0∞) / (B : ℝ≥0∞) +
            (1 : ℝ≥0∞) / (B : ℝ≥0∞) + (1 : ℝ≥0∞) / (B : ℝ≥0∞) =
            ((2 * (rem + 1) + 1 : Nat) : ℝ≥0∞) / (B : ℝ≥0∞) := by
          rw [← ENNReal.add_div, ← ENNReal.add_div]
          congr 1
          have hNat : (2 * rem + 1) + 1 + 1 = 2 * (rem + 1) + 1 := by omega
          rw [← hNat]; push_cast; rfl
        rw [← mul_one_div (Q + 1 : ℝ≥0∞) (B : ℝ≥0∞)]
        rw [← h12, ← hB2]
        ring
      exact le_of_eq hArith

/-- Failure probability bound for `stage4SolveW`. -/
lemma stage4SolveW_fail_le {arity Q : Nat} {UserH F : Type} [FieldModel F]
    {pp : PublicParams arity UserH}
    {detProver : OracleComp NovaROSpec (Nat × Vector VestaFp arity × CompressedSNARK arity)}
    {hQ : OracleComp.IsQueryBoundP detProver (fun _ => True) Q}
    (cfg : BranchCfg F pp detProver hQ) (B : Nat) (hB : 0 < B) :
    let N_max := Q + boundaryVerQueryBound pp
    let k := cfg.shape.numRoundsK
    let : MeasurableSpace (List NovaROAns) := ⊤
    (∫⁻ ω : List NovaROAns,
      (match runView pp detProver ω with
       | none => 0
       | some v0 =>
           Pr{let x ← (evalPureRew pp detProver N_max
             (stage4SolveW pp.shapePrimary pp.shapeSecondary k cfg.getSp cfg.getZ12 cfg.getWUEU B v0))}[x.1 = none])
      ∂𝒟[sampleTape NovaROAns N_max]) ≤
    (Q + 1 : ℝ≥0∞) *
      (((12 * k + 4 : Nat) : ℝ≥0∞) / ((cfg.nMod - 1 : Nat) : ℝ≥0∞) +
        (2 : ℝ≥0∞) / (cfg.nMod : ℝ≥0∞) +
        ((2 * k + 2 : Nat) : ℝ≥0∞) / (B : ℝ≥0∞)) := by
  dsimp only
  let N_max := Q + boundaryVerQueryBound pp
  let k := cfg.shape.numRoundsK
  have hQG := detCompressedSNARKROMGame_isQueryBoundP pp detProver hQ
  let : MeasurableSpace (List NovaROAns) := ⊤
  let γ := (F × F) × (Array F × F)
  let : MeasurableSpace (Option γ) := ⊤
  let : MeasurableSpace (Option (Stage4LinOut F (2 ^ k) k) × Nat) := ⊤
  let slotOf : BoundaryRunView arity → Nat := fun v => (cfg.getSp v.2.1).wSlot
  let ok : Nat → BoundaryRunView arity → Bool := fun b v => (cfg.getSp v.2.1).wSlot == b
  let cont : BoundaryRunView arity → BoundaryRewindM arity (Option (Stage4LinOut F (2 ^ k) k)) :=
    stage4SolveU pp.shapePrimary pp.shapeSecondary k cfg.getSp cfg.getZ12 cfg.getWUEU B k
  -- Term 1: `stage4SolveU ... k` fails:
  have hU := stage4SolveU_fail_le cfg B hB k le_rfl
  dsimp only at hU
  -- Term 2: `FirstSuccess` exhaustion at `wSlot`:
  have hExh := ack_firstSuccess_exhaust_le hQ hQG cfg.uniq_w ok
    (fun b v h => by simpa [ok] using h) cont B hB
  dsimp only at hExh
  -- Term 3: identical `(a, r, y)` when `(y0, s0) ≠ (0, 0)` via `ack_firstSuccess_sup_le` + `stage4SolveW_pairfunc_le`:
  let outerW : BoundaryRunView arity → ProbComp (Option γ) := fun v0 =>
    evalPureRew pp detProver N_max (cont v0) >>= fun x0 =>
      match x0.1 with
      | none => pure none
      | some o0 =>
          let sp0 := cfg.getSp v0.2.1
          let vComb0 := (cfg.getWUEU v0.1).1 + sp0.alpha * (cfg.getWUEU v0.1).2
          if o0.y == 0 && MLE.innerProd o0.a (EqPoly.evals sp0.rU) == vComb0 then pure none
          else pure (some ((o0.y, sVal sp0.rU vComb0 o0), (sp0.rU, vComb0)))
  have hOuterWLe : ∀ v0, ok (slotOf v0) v0 = true →
      Pr{let y ← outerW v0}[y.isSome] ≤ Pr{let x ← evalPureRew pp detProver N_max (cont v0)}[x.1.isSome] := by
    intro v0 _
    exact prEvent_bind_option_isSome_le _ _ (fun _ => rfl)
  let validW : Nat → List NovaROAns → γ → Prop := fun b pref g =>
    (g.1.1 ≠ 0 ∨ g.1.2 ≠ 0) ∧
    ∀ tail v, runView pp detProver (pref ++ tail) = some v →
      (cfg.getSp v.2.1).wSlot = b →
      g.2.1 = (cfg.getSp v.2.1).rU ∧
      g.2.2 = (cfg.getWUEU v.1).1 + (cfg.getSp v.2.1).alpha * (cfg.getWUEU v.1).2
  let badW : γ → Stage4LinOut F (2 ^ k) k → Bool := fun g o1 =>
    (o1.y == g.1.1) && (sVal g.2.1 g.2.2 o1 == g.1.2)
  obtain ⟨yStar, hyValid, hSup⟩ := ack_firstSuccess_sup_le_term hQG slotOf ok
    (fun b v h => by simpa [ok] using h) cont outerW hOuterWLe validW badW B
  have hT3 : (∫⁻ ω : List NovaROAns, ackOuterTerm pp detProver N_max slotOf ok cont outerW validW badW B ω
      ∂𝒟[sampleTape NovaROAns N_max]) ≤
      (Q + 1 : ℝ≥0∞) * ((4 : ℝ≥0∞) / ((cfg.nMod - 1 : Nat) : ℝ≥0∞)) := by
    let Y_w : Nat → List NovaROAns → Option (F × F) := fun b pref => (yStar b pref).map Prod.fst
    have hYw : ∀ b pref y0 s0, Y_w b pref = some (y0, s0) → y0 ≠ 0 ∨ s0 ≠ 0 := by
      intro b pref y0 s0 hEq
      dsimp only [Y_w] at hEq
      cases hYs : yStar b pref with
      | none => rw [hYs] at hEq; cases hEq
      | some g =>
          rw [hYs, Option.map_some, Option.some.injEq] at hEq
          have hv := (hyValid b pref g hYs).1
          rw [hEq] at hv; exact hv
    refine hSup.trans (le_trans (MeasureTheory.lintegral_mono fun ω => ?_)
      (stage4SolveW_pairfunc_le cfg B Y_w hYw))
    cases hRV : runView pp detProver ω with
    | none => rfl
    | some v0 =>
        dsimp only
        split_ifs with h1 h2
        · dsimp only [Y_w]
          cases hYs : yStar (slotOf v0) (ω.take (slotOf v0 + 1)) with
          | none => exact le_rfl
          | some g =>
              simp only [Option.map_some]
              have hRun' : runView pp detProver (ω.take (slotOf v0 + 1) ++ ω.drop (slotOf v0 + 1)) = some v0 := by
                rw [List.take_append_drop]; exact hRV
              obtain ⟨hrU, hvC⟩ := (hyValid _ _ g hYs).2 _ v0 hRun' rfl
              exact le_of_eq (s4_prEvent_congr_pred _ fun x => by
                cases x.1 with
                | none => rfl
                | some o => dsimp only [badW]; rw [hrU, hvC])
        · exact absurd h1.2 h2
        · exact bot_le
        · exact le_rfl
  -- Pointwise decomposition of `stage4SolveW`:
  have hPt : ∀ ω ∈ support (sampleTape NovaROAns N_max),
      (match runView pp detProver ω with
       | none => 0
       | some v0 =>
           Pr{let x ← (evalPureRew pp detProver N_max
             (stage4SolveW pp.shapePrimary pp.shapeSecondary k cfg.getSp cfg.getZ12 cfg.getWUEU B v0))}[x.1 = none]) ≤
      (match runView pp detProver ω with
       | none => 0
       | some v0 => Pr{let x ← evalPureRew pp detProver N_max (cont v0)}[x.1 = none]) +
      ((match runView pp detProver ω with
        | none => 0
        | some v0 =>
            if ok (slotOf v0) v0 = true ∧ slotOf v0 < v0.2.2.2.length then
              Pr{let x ← evalPureRew pp detProver N_max (cont v0)}[x.1.isSome] *
                Pr{let x ← (evalPureRew pp detProver N_max
                  (VCVio.Algorithms.FirstSuccess.run
                    (stage4RerunAt pp.shapePrimary pp.shapeSecondary
                      (v0.2.2.2.take (slotOf v0 + 1)) (ok (slotOf v0)) cont) B))}[¬ x.1.isSome]
            else 0) +
       ackOuterTerm pp detProver N_max slotOf ok cont outerW validW badW B ω) := by
    intro ω hω
    have hLen : ω.length = N_max := sampleTape_length NovaROAns N_max hω
    cases hRV : runView pp detProver ω with
    | none => simp [ackOuterTerm, hRV]
    | some v0 =>
        dsimp only [ackOuterTerm]
        rw [hRV]
        dsimp only
        have hSz := stage4_view_sizes_nonZero cfg hRV
        have hTake := runView_ans_take_eq pp detProver hQG hLen hRV
        have hWLt := Nat.lt_of_succ_lt (stage4Slot_lt_ans_len cfg hRV .w)
        dsimp only [stage4Slot] at hWLt
        have hTkW : v0.2.2.2.take (slotOf v0 + 1) = ω.take (slotOf v0 + 1) :=
          hTake.2 (slotOf v0 + 1) (by dsimp only [slotOf]; omega)
        have hOk0 : ok (slotOf v0) v0 = true := by simp [ok, slotOf]
        have hGuard : ok (slotOf v0) v0 = true ∧ slotOf v0 < v0.2.2.2.length := ⟨hOk0, hWLt⟩
        dsimp only [stage4SolveW]
        have hCondW : (!((cfg.getSp v0.2.1).wSlot < v0.2.2.2.length &&
            ((cfg.getSp v0.2.1).rU.size == k))) = false := by
          simp only [Bool.not_eq_false', Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq]
          exact ⟨hWLt, hSz.2.2.1⟩
        simp only [hCondW, Bool.false_eq_true, ↓reduceIte]
        rw [ite_eq_left_of_eq_true _ _ (eq_true hGuard), ite_eq_left_of_eq_true _ _ (eq_true hGuard)]
        rw [evalPureRew_option_bind_none_eq] <;> try rfl
        refine add_le_add le_rfl ?_
        rw [← lintegral_option_isSome_const (evalPureRew pp detProver N_max (cont v0)),
          lintegral_evalDist_bind_of_discrete _ _ Measurable.of_discrete,
          ← MeasureTheory.lintegral_add_left Measurable.of_discrete]
        refine MeasureTheory.lintegral_mono_ae
          (evalDist.ae_of_forall_mem_support _ _ MeasurableSet.of_discrete fun x0 hx0Sup => ?_)
        cases hx0 : x0.1 with
        | none => simp
        | some o0 =>
            dsimp only
            set vComb0 := (cfg.getWUEU v0.1).1 + (cfg.getSp v0.2.1).alpha * (cfg.getWUEU v0.1).2
            by_cases hTriv : o0.y == 0 && MLE.innerProd o0.a (EqPoly.evals (cfg.getSp v0.2.1).rU) == vComb0
            · simp only [hTriv, ↓reduceIte, evalPureRew_pure, prEvent_pure]
              exact bot_le
            · simp only [hTriv, Bool.false_eq_true, ↓reduceIte, evalDist_pure,
                MeasureTheory.lintegral_dirac' _ Measurable.of_discrete]
              have hSzO0 := stage4SolveU_support_sizes pp detProver k cfg.getSp cfg.getZ12 cfg.getWUEU B k v0 hx0Sup hx0
              have hNzPair : o0.y ≠ 0 ∨ sVal (cfg.getSp v0.2.1).rU vComb0 o0 ≠ 0 := by
                by_contra hBoth
                rw [not_or, not_ne_iff, not_ne_iff] at hBoth
                apply hTriv
                simp only [Bool.and_eq_true, beq_iff_eq]
                exact ⟨hBoth.1, sub_eq_zero.mp hBoth.2⟩
              have hValW : validW (slotOf v0) (v0.2.2.2.take (slotOf v0 + 1))
                  ((o0.y, sVal (cfg.getSp v0.2.1).rU vComb0 o0), ((cfg.getSp v0.2.1).rU, vComb0)) := by
                refine ⟨hNzPair, fun tail v hRV' hSl' => ?_⟩
                have hAgr : ∀ i < slotOf v0 + 1, (v0.2.2.2.take (slotOf v0 + 1) ++ tail)[i]?.getD default = ω[i]?.getD default := by
                  intro i hi
                  rw [hTkW, List.getElem?_append_left (by rw [List.length_take_of_le (by omega)]; omega),
                    List.getElem?_take_of_lt hi]
                have hCh := cfg.chain_agree (r := .w) hAgr hRV hRV' rfl hSl'
                exact ⟨hCh.2.1, hCh.2.2⟩
              rw [ite_eq_left_of_eq_true _ _ (eq_true hValW)]
              rw [evalPureRew_option_bind_none_eq] <;> try rfl
              rw [prEvent_option_eq_none_eq_not_isSome]
              refine add_le_add le_rfl ?_
              rw [s4_prEvent_eq_lintegral_ite]
              refine MeasureTheory.lintegral_mono_ae
                (evalDist.ae_of_forall_mem_support _ _ MeasurableSet.of_discrete fun x1 hx1Sup => ?_)
              cases hx1 : x1.1 with
              | none => simp
              | some o1 =>
                  dsimp only [badW]
                  by_cases hDiff : ((List.finRange (2 ^ k)).any (fun i => o0.a.getD i.val 0 != o1.a.getD i.val 0) ||
                      o0.r != o1.r || o0.y != o1.y) = true
                  · simp only [hDiff, ↓reduceIte, evalPureRew_pure, prEvent_pure]; exact bot_le
                  · have hSame : o1.y = o0.y ∧ sVal (cfg.getSp v0.2.1).rU vComb0 o1 = sVal (cfg.getSp v0.2.1).rU vComb0 o0 := by
                      simp only [Bool.or_eq_true, bne_iff_ne, ne_eq, not_or, not_not, List.any_eq_true,
                        List.mem_finRange, true_and, not_exists] at hDiff
                      have hSzO1 : o1.a.size = 2 ^ k := by
                        rw [evalPureRew_firstSuccess] at hx1Sup
                        obtain ⟨_, hT1⟩ := mem_support_attemptRun_some hx1Sup hx1
                        rw [hTkW] at hT1
                        have hPLen : (ω.take (slotOf v0 + 1)).length = slotOf v0 + 1 := List.length_take_of_le (by omega)
                        obtain ⟨_, v1, _, _, _, _, hC1⟩ :=
                          mem_support_evalPureRew_stage4RerunAt_len pp detProver hQG hPLen (by omega) _ _ hT1 rfl
                        exact (stage4SolveU_support_sizes pp detProver k cfg.getSp cfg.getZ12 cfg.getWUEU B k v1 hC1 rfl).1
                      have hAEq : o1.a = o0.a := by
                        apply Array.ext
                        · rw [hSzO1, hSzO0.1]
                        · intro i hi1 hi0
                          have hAt := hDiff.1.1 ⟨i, by omega⟩
                          simpa [Array.getD, hi1, hi0] using hAt.symm
                      exact ⟨hDiff.2.symm, by dsimp only [sVal]; rw [hAEq]⟩
                    simp [hSame.1, hSame.2]
  refine le_trans (MeasureTheory.lintegral_mono_ae
    (evalDist.ae_of_forall_mem_support _ _ MeasurableSet.of_discrete hPt)) ?_
  rw [MeasureTheory.lintegral_add_left Measurable.of_discrete,
    MeasureTheory.lintegral_add_left Measurable.of_discrete]
  refine le_trans (add_le_add hU (add_le_add hExh hT3)) ?_
  have hArith :
      (Q + 1 : ℝ≥0∞) *
          (((12 * k : Nat) : ℝ≥0∞) / ((cfg.nMod - 1 : Nat) : ℝ≥0∞) +
            (2 : ℝ≥0∞) / (cfg.nMod : ℝ≥0∞) +
            ((2 * k + 1 : Nat) : ℝ≥0∞) / (B : ℝ≥0∞)) +
        ((Q + 1 : ℝ≥0∞) / (B : ℝ≥0∞) +
          (Q + 1 : ℝ≥0∞) * ((4 : ℝ≥0∞) / ((cfg.nMod - 1 : Nat) : ℝ≥0∞))) =
      (Q + 1 : ℝ≥0∞) *
        (((12 * k + 4 : Nat) : ℝ≥0∞) / ((cfg.nMod - 1 : Nat) : ℝ≥0∞) +
          (2 : ℝ≥0∞) / (cfg.nMod : ℝ≥0∞) +
          ((2 * k + 2 : Nat) : ℝ≥0∞) / (B : ℝ≥0∞)) := by
    have h124 : ((12 * k : Nat) : ℝ≥0∞) / ((cfg.nMod - 1 : Nat) : ℝ≥0∞) +
        (4 : ℝ≥0∞) / ((cfg.nMod - 1 : Nat) : ℝ≥0∞) =
        ((12 * k + 4 : Nat) : ℝ≥0∞) / ((cfg.nMod - 1 : Nat) : ℝ≥0∞) := by
      rw [← ENNReal.add_div]; congr 1; push_cast; rfl
    have hB1 : ((2 * k + 1 : Nat) : ℝ≥0∞) / (B : ℝ≥0∞) + (1 : ℝ≥0∞) / (B : ℝ≥0∞) =
        ((2 * k + 2 : Nat) : ℝ≥0∞) / (B : ℝ≥0∞) := by
      rw [← ENNReal.add_div]; congr 1
      have hNat : (2 * k + 1) + 1 = 2 * k + 2 := by omega
      rw [← hNat]; push_cast; rfl
    rw [← mul_one_div (Q + 1 : ℝ≥0∞) (B : ℝ≥0∞), ← h124, ← hB1]
    ring
  exact le_of_eq hArith

/-- Failure probability bound for `stage4SolveAlpha`. -/
lemma stage4SolveAlpha_fail_le {arity Q : Nat} {UserH F : Type} [FieldModel F]
    {pp : PublicParams arity UserH}
    {detProver : OracleComp NovaROSpec (Nat × Vector VestaFp arity × CompressedSNARK arity)}
    {hQ : OracleComp.IsQueryBoundP detProver (fun _ => True) Q}
    (cfg : BranchCfg F pp detProver hQ) (B : Nat) (hB : 0 < B) :
    let N_max := Q + boundaryVerQueryBound pp
    let k := cfg.shape.numRoundsK
    let : MeasurableSpace (List NovaROAns) := ⊤
    (∫⁻ ω : List NovaROAns,
      (match runView pp detProver ω with
       | none => 0
       | some v0 =>
           Pr{let x ← (evalPureRew pp detProver N_max
             (stage4SolveAlpha pp.shapePrimary pp.shapeSecondary k cfg.getSp cfg.getZ12 cfg.getWUEU B v0))}[x.1 = none])
      ∂𝒟[sampleTape NovaROAns N_max]) ≤
    (Q + 1 : ℝ≥0∞) *
      (((12 * k + 4 : Nat) : ℝ≥0∞) / ((cfg.nMod - 1 : Nat) : ℝ≥0∞) +
        (3 : ℝ≥0∞) / (cfg.nMod : ℝ≥0∞) +
        ((2 * k + 3 : Nat) : ℝ≥0∞) / (B : ℝ≥0∞)) := by
  dsimp only
  let N_max := Q + boundaryVerQueryBound pp
  let k := cfg.shape.numRoundsK
  have hQG := detCompressedSNARKROMGame_isQueryBoundP pp detProver hQ
  let : MeasurableSpace (List NovaROAns) := ⊤
  let : MeasurableSpace (Option F) := ⊤
  let : MeasurableSpace (Option (Stage4Out F (2 ^ k)) × Nat) := ⊤
  let : MeasurableSpace (Option (F × Stage4Out F (2 ^ k)) × Nat) := ⊤
  let slotOf : BoundaryRunView arity → Nat := fun v => (cfg.getSp v.2.1).alphaSlot
  let ok : Nat → BoundaryRunView arity → Bool := fun b v => (cfg.getSp v.2.1).alphaSlot == b
  let solveW : BoundaryRunView arity → BoundaryRewindM arity (Option (Stage4Out F (2 ^ k))) :=
    stage4SolveW pp.shapePrimary pp.shapeSecondary k cfg.getSp cfg.getZ12 cfg.getWUEU B
  let cont : BoundaryRunView arity → BoundaryRewindM arity (Option (F × Stage4Out F (2 ^ k))) := fun v' => do
    match ← solveW v' with
    | none => pure none
    | some out1 => pure (some ((cfg.getSp v'.2.1).alpha, out1))
  have hContIsSome : ∀ v',
      Pr{let x ← evalPureRew pp detProver N_max (cont v')}[x.1.isSome] =
      Pr{let x ← evalPureRew pp detProver N_max (solveW v')}[x.1.isSome] := by
    intro v'
    dsimp only [cont]
    rw [evalPureRew_bind, prEvent_bind_eq_lintegral_of_discrete, s4_prEvent_eq_lintegral_ite]
    refine MeasureTheory.lintegral_congr fun x => ?_
    cases x.1 <;> simp [evalPureRew_pure]
  have hContSupport : ∀ v' x, x ∈ support (evalPureRew pp detProver N_max (cont v')) →
      ∀ a out1, x.1 = some (a, out1) →
        a = (cfg.getSp v'.2.1).alpha ∧ ∀ wV rW eV rE, out1 ≠ .splitWE wV rW eV rE := by
    intro v' x hSupp a out1 hx
    dsimp only [cont] at hSupp
    rw [evalPureRew_bind, mem_support_bind_iff] at hSupp
    rcases hSupp with ⟨y, hySup, hRest⟩
    rw [support_map, Set.mem_image] at hRest
    rcases hRest with ⟨z, hzSup, hzEq⟩
    have hz1 : z.1 = some (a, out1) := by rw [← hzEq] at hx; exact hx
    cases hy1 : y.1 with
    | none =>
        rw [hy1] at hzSup
        simp only [evalPureRew_pure, support_pure, Set.mem_singleton_iff] at hzSup
        rw [hzSup] at hz1; cases hz1
    | some out0 =>
        rw [hy1] at hzSup
        simp only [evalPureRew_pure, support_pure, Set.mem_singleton_iff] at hzSup
        rw [hzSup] at hz1
        injection hz1 with hPair
        injection hPair with ha hout
        subst hout
        exact ⟨ha.symm, fun wV rW eV rE hSp =>
          stage4SolveW_support_ne_splitWE pp detProver k cfg.getSp cfg.getZ12 cfg.getWUEU B v' hySup wV rW eV rE
            (by rw [hy1, hSp])⟩
  have hMatchesA : ∀ {tape ns z0 p stP stV logV d ds},
      PureBoundaryTrace pp detProver tape ns z0 p stP stV logV d ds →
      decodeBoundary pp.shapePrimary pp.shapeSecondary
        (logV.toList.filterMap stV.2.1) stV.2.2.toList = some d →
      (cfg.getSp d).alphaSlot + 1 < stV.2.2.size ∧
      SqueezeMatchesTape cfg.modLimbs cfg.ofCanonical false stV (cfg.getSp d).alphaSlot (cfg.getSp d).alpha := by
    intro tape ns z0 p stP stV logV d ds htr hDec
    have hTp := cfg.trace_props htr hDec
    exact ⟨hTp.2.2.2.2.2.2.1, hTp.2.2.2.2.2.2.2.2.2.2.alpha⟩
  -- Term 1: `stage4SolveW` fails:
  have hW := stage4SolveW_fail_le cfg B hB
  dsimp only at hW
  -- Term 2: `FirstSuccess` exhaustion at `alphaSlot`:
  have hExh := ack_firstSuccess_exhaust_le hQ hQG cfg.uniq_alpha ok
    (fun b v h => by simpa [ok] using h) cont B hB
  dsimp only at hExh
  -- Term 3: `sp0.alpha == alpha1` collision at `alphaSlot`:
  let outerA : BoundaryRunView arity → ProbComp (Option F) := fun v0 =>
    evalPureRew pp detProver N_max (solveW v0) >>= fun x0 =>
      match x0.1 with
      | some (.single _ _) => pure (some (cfg.getSp v0.2.1).alpha)
      | _ => pure none
  have hOuterALe : ∀ v0, ok (slotOf v0) v0 = true →
      Pr{let y ← outerA v0}[y.isSome] ≤ Pr{let x ← evalPureRew pp detProver N_max (cont v0)}[x.1.isSome] := by
    intro v0 _
    rw [hContIsSome v0]
    exact prEvent_bind_option_isSome_le _ _ (fun _ => rfl)
  let validA : Nat → List NovaROAns → F → Prop := fun _ _ _ => True
  let badA : F → F × Stage4Out F (2 ^ k) → Bool := fun a0 p => a0 == p.1
  have hColl := ack_firstSuccess_hit_le_term hQ hQG cfg.uniq_alpha ok
    (fun b v h => by simpa [ok] using h) cont outerA hOuterALe validA badA B
    ((1 : ℝ≥0∞) / (cfg.nMod : ℝ≥0∞)) (by
      intro j pref a0 hPrefLen _
      have h := stage4RerunAt_chal_hit_le pp detProver hQG cfg.modLimbs cfg.nMod
        cfg.hMod cfg.hModEq cfg.hPos cfg.hBound cfg.ofCanonical cfg.hof false
        (fun d => (cfg.getSp d).alphaSlot) (fun d => (cfg.getSp d).alpha) hMatchesA cont (badA a0) {a0}
        (fun v' p x hSupp hx hBad => by
          rcases p with ⟨alpha1, out1⟩
          have hA1 := (hContSupport v' x hSupp alpha1 out1 hx).1
          have hEqA : a0 = alpha1 := by simpa [badA] using hBad
          rw [Finset.mem_singleton, ← hA1, hEqA])
        j pref hPrefLen
      refine le_trans (le_trans (le_of_eq (s4_prEvent_congr_pred _ fun x => by cases x.1 <;> rfl)) h) ?_
      simp only [Finset.card_singleton, Nat.cast_one, Bool.false_eq_true, ite_false, le_refl])
  dsimp only at hColl
  -- Pointwise decomposition of `stage4SolveAlpha`:
  have hPt : ∀ ω ∈ support (sampleTape NovaROAns N_max),
      (match runView pp detProver ω with
       | none => 0
       | some v0 =>
           Pr{let x ← (evalPureRew pp detProver N_max
             (stage4SolveAlpha pp.shapePrimary pp.shapeSecondary k cfg.getSp cfg.getZ12 cfg.getWUEU B v0))}[x.1 = none]) ≤
      (match runView pp detProver ω with
       | none => 0
       | some v0 => Pr{let x ← evalPureRew pp detProver N_max (solveW v0)}[x.1 = none]) +
      ((match runView pp detProver ω with
        | none => 0
        | some v0 =>
            if ok (slotOf v0) v0 = true ∧ slotOf v0 < v0.2.2.2.length then
              Pr{let x ← evalPureRew pp detProver N_max (cont v0)}[x.1.isSome] *
                Pr{let x ← (evalPureRew pp detProver N_max
                  (VCVio.Algorithms.FirstSuccess.run
                    (stage4RerunAt pp.shapePrimary pp.shapeSecondary
                      (v0.2.2.2.take (slotOf v0 + 1)) (ok (slotOf v0)) cont) B))}[¬ x.1.isSome]
            else 0) +
       ackOuterTerm pp detProver N_max slotOf ok cont outerA validA badA B ω) := by
    intro ω hω
    have hLen : ω.length = N_max := sampleTape_length NovaROAns N_max hω
    cases hRV : runView pp detProver ω with
    | none => simp [ackOuterTerm, hRV]
    | some v0 =>
        dsimp only [ackOuterTerm]
        rw [hRV]
        dsimp only
        have hSz := stage4_view_sizes_nonZero cfg hRV
        have hTake := runView_ans_take_eq pp detProver hQG hLen hRV
        have hALt : (cfg.getSp v0.2.1).alphaSlot < v0.2.2.2.length := Nat.lt_of_succ_lt hSz.2.2.2.2.2
        have hTkA : v0.2.2.2.take (slotOf v0 + 1) = ω.take (slotOf v0 + 1) :=
          hTake.2 (slotOf v0 + 1) (by dsimp only [slotOf]; omega)
        have hOk0 : ok (slotOf v0) v0 = true := by simp [ok, slotOf]
        have hGuard : ok (slotOf v0) v0 = true ∧ slotOf v0 < v0.2.2.2.length := ⟨hOk0, hALt⟩
        dsimp only [stage4SolveAlpha]
        have hCondA : (!((cfg.getSp v0.2.1).alphaSlot < v0.2.2.2.length)) = false := by
          simp only [Bool.not_eq_false', decide_eq_true_eq]; exact hALt
        simp only [hCondA, Bool.false_eq_true, ↓reduceIte]
        rw [ite_eq_left_of_eq_true _ _ (eq_true hGuard), ite_eq_left_of_eq_true _ _ (eq_true hGuard), hContIsSome v0]
        rw [evalPureRew_option_bind_none_eq] <;> try rfl
        refine add_le_add le_rfl ?_
        rw [← lintegral_option_isSome_const (evalPureRew pp detProver N_max (solveW v0)),
          lintegral_evalDist_bind_of_discrete _ _ Measurable.of_discrete,
          ← MeasureTheory.lintegral_add_left Measurable.of_discrete]
        refine MeasureTheory.lintegral_mono_ae
          (evalDist.ae_of_forall_mem_support _ _ MeasurableSet.of_discrete fun x0 hx0Sup => ?_)
        cases hx0 : x0.1 with
        | none => simp
        | some out0 =>
            cases out0 with
            | dlr d =>
                simp only [evalPureRew_pure, prEvent_pure, reduceCtorEq, ite_false]
                exact bot_le
            | splitWE wV rW eV rE =>
                exact absurd hx0 (stage4SolveW_support_ne_splitWE pp detProver k cfg.getSp cfg.getZ12 cfg.getWUEU B v0 hx0Sup wV rW eV rE)
            | single a0 r0 =>
                dsimp only [validA]
                simp only [evalDist_pure, MeasureTheory.lintegral_dirac' _ Measurable.of_discrete, ↓reduceIte]
                rw [evalPureRew_option_bind_none_eq] <;> try rfl
                rw [prEvent_option_eq_none_eq_not_isSome]
                refine add_le_add le_rfl ?_
                rw [s4_prEvent_eq_lintegral_ite]
                refine MeasureTheory.lintegral_mono_ae
                  (evalDist.ae_of_forall_mem_support _ _ MeasurableSet.of_discrete fun x1 hx1Sup => ?_)
                cases hx1 : x1.1 with
                | none => simp
                | some p1 =>
                    rcases p1 with ⟨alpha1, out1⟩
                    cases out1 with
                    | dlr d =>
                        simp only [evalPureRew_pure, prEvent_pure, reduceCtorEq, ite_false]
                        exact bot_le
                    | splitWE wV rW eV rE =>
                        exfalso
                        rw [evalPureRew_firstSuccess] at hx1Sup
                        obtain ⟨_, hT1⟩ := mem_support_attemptRun_some hx1Sup hx1
                        rw [hTkA] at hT1
                        have hPLen : (ω.take (slotOf v0 + 1)).length = slotOf v0 + 1 := List.length_take_of_le (by omega)
                        obtain ⟨_, v1, _, _, _, _, hC1⟩ :=
                          mem_support_evalPureRew_stage4RerunAt_len pp detProver hQG hPLen (by omega) _ _ hT1 rfl
                        exact (hContSupport v1 _ hC1 alpha1 (.splitWE wV rW eV rE) rfl).2 wV rW eV rE rfl
                    | single a1 r1 =>
                        dsimp only [badA]
                        split_ifs with hEqA
                        · simp [evalPureRew_pure]
                        · simp [evalPureRew_pure]
  refine le_trans (MeasureTheory.lintegral_mono_ae
    (evalDist.ae_of_forall_mem_support _ _ MeasurableSet.of_discrete hPt)) ?_
  rw [MeasureTheory.lintegral_add_left Measurable.of_discrete,
    MeasureTheory.lintegral_add_left Measurable.of_discrete]
  refine le_trans (add_le_add hW (add_le_add hExh hColl)) ?_
  have hArith :
      (Q + 1 : ℝ≥0∞) *
          (((12 * k + 4 : Nat) : ℝ≥0∞) / ((cfg.nMod - 1 : Nat) : ℝ≥0∞) +
            (2 : ℝ≥0∞) / (cfg.nMod : ℝ≥0∞) +
            ((2 * k + 2 : Nat) : ℝ≥0∞) / (B : ℝ≥0∞)) +
        ((Q + 1 : ℝ≥0∞) / (B : ℝ≥0∞) +
          (Q + 1 : ℝ≥0∞) * ((1 : ℝ≥0∞) / (cfg.nMod : ℝ≥0∞))) =
      (Q + 1 : ℝ≥0∞) *
        (((12 * k + 4 : Nat) : ℝ≥0∞) / ((cfg.nMod - 1 : Nat) : ℝ≥0∞) +
          (3 : ℝ≥0∞) / (cfg.nMod : ℝ≥0∞) +
          ((2 * k + 3 : Nat) : ℝ≥0∞) / (B : ℝ≥0∞)) := by
    have h21 : (2 : ℝ≥0∞) / (cfg.nMod : ℝ≥0∞) + (1 : ℝ≥0∞) / (cfg.nMod : ℝ≥0∞) =
        (3 : ℝ≥0∞) / (cfg.nMod : ℝ≥0∞) := by
      rw [← ENNReal.add_div]; norm_num
    have hB1 : ((2 * k + 2 : Nat) : ℝ≥0∞) / (B : ℝ≥0∞) + (1 : ℝ≥0∞) / (B : ℝ≥0∞) =
        ((2 * k + 3 : Nat) : ℝ≥0∞) / (B : ℝ≥0∞) := by
      rw [← ENNReal.add_div]; congr 1
      have hNat : (2 * k + 2) + 1 = 2 * k + 3 := by omega
      rw [← hNat]; push_cast; rfl
    rw [← mul_one_div (Q + 1 : ℝ≥0∞) (B : ℝ≥0∞), ← h21, ← hB1]
    ring
  exact le_of_eq hArith

end Stage4Fail

end Stage4Aux

open Stage4Aux

section MainExtractVesta

variable {arity : Nat}

/-- **`extractVestaWitness` failure bound**: beyond the failure of its own `extractRN2` call on the
reference view, `extractVestaWitness` fails only when the two-child `Vesta.NIFS` collection fails,
which costs at most `nifsROMError Pasta.q Q` in total. -/
theorem extractVestaWitness_fail_le {Q : Nat} {UserH : Type} (pp : PublicParams arity UserH)
    (detProver : OracleComp NovaROSpec (Nat × Vector VestaFp arity × CompressedSNARK arity))
    (hQ : OracleComp.IsQueryBoundP detProver (fun _ => True) Q) (B : Nat) :
    let : MeasurableSpace (List NovaROAns) := ⊤
    (∫⁻ ω : List NovaROAns,
      (match runView pp detProver ω with
       | none => 0
       | some v0 =>
          Pr{let x ← (evalPureRew pp detProver (Q + boundaryVerQueryBound pp)
            (extractVestaWitness pp.shapePrimary pp.shapeSecondary B v0))}[x.1 = none])
      ∂𝒟[sampleTape NovaROAns (Q + boundaryVerQueryBound pp)]) ≤
    (∫⁻ ω : List NovaROAns,
      (match runView pp detProver ω with
       | none => 0
       | some v0 =>
          Pr{let x ← (evalPureRew pp detProver (Q + boundaryVerQueryBound pp)
            (extractRN2 pp.shapePrimary pp.shapeSecondary B v0))}[x.1 = none])
      ∂𝒟[sampleTape NovaROAns (Q + boundaryVerQueryBound pp)]) + nifsROMError Pasta.q Q := by
  dsimp only
  let _ : MeasurableSpace (List NovaROAns) := ⊤
  have hTail := evw_tail_le pp detProver hQ B
  dsimp only at hTail
  have hPt : ∀ ω : List NovaROAns,
      (match runView pp detProver ω with
       | none => 0
       | some v0 =>
          Pr{let x ← (evalPureRew pp detProver (Q + boundaryVerQueryBound pp)
            (extractVestaWitness pp.shapePrimary pp.shapeSecondary B v0))}[x.1 = none]) ≤
      (match runView pp detProver ω with
       | none => 0
       | some v0 =>
          Pr{let x ← (evalPureRew pp detProver (Q + boundaryVerQueryBound pp)
            (extractRN2 pp.shapePrimary pp.shapeSecondary B v0))}[x.1 = none]) +
      (match runView pp detProver ω with
       | none => 0
       | some v0 =>
          Pr{let x ← (evalPureRew pp detProver (Q + boundaryVerQueryBound pp)
            (extractRN2 pp.shapePrimary pp.shapeSecondary B v0))}[x.1.isSome] *
          (1 - Pr{let xs ← (evwColl pp detProver (Q + boundaryVerQueryBound pp)
            pp.shapePrimary pp.shapeSecondary B
            (v0.2.2.2.take v0.2.1.nifsSlot) v0.2.1.nifsSlot
            (evwBin (v0.2.2.2.getD v0.2.1.nifsSlot default)))}[xs.1.length = 2])) := by
    intro ω
    cases hRun : runView pp detProver ω with
    | none => simp
    | some v0 =>
        exact evw_fail_pointwise pp detProver _ _ _ B v0 (runView_nifsSlot_lt pp detProver hRun)
  refine le_trans (MeasureTheory.lintegral_mono hPt) ?_
  rw [MeasureTheory.lintegral_add_left Measurable.of_discrete]
  exact add_le_add le_rfl hTail

end MainExtractVesta

section MainFork3

/-- **`fork3Sha256Ack` failure bound on the primary (`rn1Slot`, `rho1 ∈ VestaFpˣ`) branch**. -/
theorem fork3Sha256Ack_rn1_fail_le {arity Q : Nat} {UserH W DLR : Type}
    (pp : PublicParams arity UserH)
    (detProver : OracleComp NovaROSpec (Nat × Vector VestaFp arity × CompressedSNARK arity))
    (hQ : OracleComp.IsQueryBoundP detProver (fun _ => True) Q)
    (inner : BoundaryRunView arity → BoundaryRewindM arity (Option (W ⊕ DLR)))
    (B : Nat) (hB : 0 < B) :
    let N_max := Q + boundaryVerQueryBound pp
    let : MeasurableSpace (List NovaROAns) := ⊤
    (∫⁻ ω : List NovaROAns,
      (match runView pp detProver ω with
       | none => 0
       | some v0 =>
           Pr{let x ← (evalPureRew pp detProver N_max
             (fork3Sha256Ack pp.shapePrimary pp.shapeSecondary (fun d => d.rn1Slot) (fun d => d.rho1)
               inner B v0))}[x.1 = none])
      ∂𝒟[sampleTape NovaROAns N_max]) ≤
    (∫⁻ ω : List NovaROAns,
      (match runView pp detProver ω with
       | none => 0
       | some v0 =>
           Pr{let x ← (evalPureRew pp detProver N_max (inner v0))}[x.1 = none])
      ∂𝒟[sampleTape NovaROAns N_max]) +
    (Q + 1 : ℝ≥0∞) * (3 / ((Pasta.q - 1 : Nat) : ℝ≥0∞) + 2 / (B : ℝ≥0∞)) :=
  fork3_fail_le_prefill pp detProver hQ Pasta.qLimbs Pasta.q (by decide) rfl pasta_q_gt_one
    (by decide) vestaOfCanonicalLimbs4 (fun _ hl => vestaOfCanonicalLimbs4_eq hl)
    (fun d => d.rn1Slot) (fun d => d.rho1)
    (all_ratchet_slots_uniqueAfterProver pp detProver).1
    (fun htr hDec => ⟨by rcases htr.rn1_sample.1 with ⟨h1, h2, _⟩; omega,
      (pureBoundaryTrace_squeezes_matches htr hDec).1⟩)
    inner B hB

/-- **`fork3Sha256Ack` failure bound on the secondary (`rn2Slot`, `rho2 ∈ PallasFpˣ`) branch**. -/
theorem fork3Sha256Ack_rn2_fail_le {arity Q : Nat} {UserH W DLR : Type}
    (pp : PublicParams arity UserH)
    (detProver : OracleComp NovaROSpec (Nat × Vector VestaFp arity × CompressedSNARK arity))
    (hQ : OracleComp.IsQueryBoundP detProver (fun _ => True) Q)
    (inner : BoundaryRunView arity → BoundaryRewindM arity (Option (W ⊕ DLR)))
    (B : Nat) (hB : 0 < B) :
    let N_max := Q + boundaryVerQueryBound pp
    let : MeasurableSpace (List NovaROAns) := ⊤
    (∫⁻ ω : List NovaROAns,
      (match runView pp detProver ω with
       | none => 0
       | some v0 =>
           Pr{let x ← (evalPureRew pp detProver N_max
             (fork3Sha256Ack pp.shapePrimary pp.shapeSecondary (fun d => d.rn2Slot) (fun d => d.rho2)
               inner B v0))}[x.1 = none])
      ∂𝒟[sampleTape NovaROAns N_max]) ≤
    (∫⁻ ω : List NovaROAns,
      (match runView pp detProver ω with
       | none => 0
       | some v0 =>
           Pr{let x ← (evalPureRew pp detProver N_max (inner v0))}[x.1 = none])
      ∂𝒟[sampleTape NovaROAns N_max]) +
    (Q + 1 : ℝ≥0∞) * (3 / ((Pasta.p - 1 : Nat) : ℝ≥0∞) + 2 / (B : ℝ≥0∞)) :=
  fork3_fail_le_prefill pp detProver hQ Pasta.pLimbs Pasta.p (by decide) rfl pasta_p_gt_one
    (by decide) pallasOfCanonicalLimbs4 (fun _ hl => pallasOfCanonicalLimbs4_eq hl)
    (fun d => d.rn2Slot) (fun d => d.rho2)
    (all_ratchet_slots_uniqueAfterProver pp detProver).2.1
    (fun htr hDec => ⟨by rcases htr.rn2_sample.1 with ⟨h1, h2, _⟩; omega,
      (pureBoundaryTrace_squeezes_matches htr hDec).2.1⟩)
    inner B hB

end MainFork3

section MainStage4

/-- **Stage-4 `stage4SolveAlpha` failure bound on the primary (`pp.shapePrimary`, `VestaFp`) branch**. -/
theorem stage4SolveAlpha_primary_fail_le {arity Q : Nat} {UserH : Type}
    (pp : PublicParams arity UserH)
    (detProver : OracleComp NovaROSpec (Nat × Vector VestaFp arity × CompressedSNARK arity))
    (hQ : OracleComp.IsQueryBoundP detProver (fun _ => True) Q)
    (hkPos : 1 ≤ pp.shapePrimary.numRoundsK) (hkLe : pp.shapePrimary.numRoundsK ≤ 62)
    (B : Nat) (hB : 0 < B) :
    let N_max := Q + boundaryVerQueryBound pp
    let : MeasurableSpace (List NovaROAns) := ⊤
    (∫⁻ ω : List NovaROAns,
      (match runView pp detProver ω with
       | none => 0
       | some v0 =>
           Pr{let x ← (evalPureRew pp detProver N_max
             (stage4SolveAlpha pp.shapePrimary pp.shapeSecondary pp.shapePrimary.numRoundsK
               (fun d => d.sp1)
               (fun p => (p.2.2.snarkPrimary.ipaProof.z1, p.2.2.snarkPrimary.ipaProof.z2))
               (fun p => (p.2.2.snarkPrimary.wU, p.2.2.snarkPrimary.eU)) B v0))}[x.1 = none])
      ∂𝒟[sampleTape NovaROAns N_max]) ≤
    (Q + 1 : ℝ≥0∞) *
      (((12 * pp.shapePrimary.numRoundsK + 4 : Nat) : ℝ≥0∞) / ((Pasta.q - 1 : Nat) : ℝ≥0∞) +
        (3 : ℝ≥0∞) / (Pasta.q : ℝ≥0∞) +
        ((2 * pp.shapePrimary.numRoundsK + 3 : Nat) : ℝ≥0∞) / (B : ℝ≥0∞)) :=
  stage4SolveAlpha_fail_le (primaryBranchCfg pp detProver hQ hkPos hkLe) B hB

/-- **Stage-4 `stage4SolveAlpha` failure bound on the secondary (`pp.shapeSecondary`, `PallasFp`) branch**. -/
theorem stage4SolveAlpha_secondary_fail_le {arity Q : Nat} {UserH : Type}
    (pp : PublicParams arity UserH)
    (detProver : OracleComp NovaROSpec (Nat × Vector VestaFp arity × CompressedSNARK arity))
    (hQ : OracleComp.IsQueryBoundP detProver (fun _ => True) Q)
    (hkPos : 1 ≤ pp.shapeSecondary.numRoundsK) (hkLe : pp.shapeSecondary.numRoundsK ≤ 62)
    (B : Nat) (hB : 0 < B) :
    let N_max := Q + boundaryVerQueryBound pp
    let : MeasurableSpace (List NovaROAns) := ⊤
    (∫⁻ ω : List NovaROAns,
      (match runView pp detProver ω with
       | none => 0
       | some v0 =>
           Pr{let x ← (evalPureRew pp detProver N_max
             (stage4SolveAlpha pp.shapePrimary pp.shapeSecondary pp.shapeSecondary.numRoundsK
               (fun d => d.sp2)
               (fun p => (p.2.2.snarkSecondary.ipaProof.z1, p.2.2.snarkSecondary.ipaProof.z2))
               (fun p => (p.2.2.snarkSecondary.wU, p.2.2.snarkSecondary.eU)) B v0))}[x.1 = none])
      ∂𝒟[sampleTape NovaROAns N_max]) ≤
    (Q + 1 : ℝ≥0∞) *
      (((12 * pp.shapeSecondary.numRoundsK + 4 : Nat) : ℝ≥0∞) / ((Pasta.p - 1 : Nat) : ℝ≥0∞) +
        (3 : ℝ≥0∞) / (Pasta.p : ℝ≥0∞) +
        ((2 * pp.shapeSecondary.numRoundsK + 3 : Nat) : ℝ≥0∞) / (B : ℝ≥0∞)) :=
  stage4SolveAlpha_fail_le (secondaryBranchCfg pp detProver hQ hkPos hkLe) B hB

end MainStage4

end BellaNova.Nova.Protocol.CompositionInternal
