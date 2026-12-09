module

public import BellaNovaProofs.Nova.Protocol.Internal.CompositionCalls
public import BellaNovaProofs.Nova.Protocol.Internal.CompositionSpartanStages
public import BellaNovaProofs.Nova.Protocol.Internal.CompositionStage4Err

/-!
# Internal Compression-Boundary Extraction Error Assembly (`Theorem 3.4A`)

Private internal module supporting `BellaNovaProofs.Nova.Protocol.Composition`:
combines `initial_decodeView_none_le`, `prEvent_badDigestCollision_le`, `prEvent_badPreimage_le`,
`extractVestaWitness_fail_le`, `fork3Sha256Ack_{rn1,rn2}_fail_le`,
`spartanStage4ExtractRun_{primary,secondary}_fail_le`, `stage4SolveAlpha_{primary,secondary}_fail_le`,
and `compressedSNARKTheorem4ROMError_assembly_full` to prove
`compressionBoundaryRewinder_extraction_fails_le`.
-/

@[expose] public section

namespace BellaNova.Nova.Protocol.CompositionInternal

open BellaNova BellaNova.Nova BellaNova.Nova.Protocol OracleComp OracleSpec
open scoped ENNReal

namespace FinalAux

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

private lemma prEvent_or_le_final {α : Type} (c : ProbComp α) (P Q : α → Prop) :
    Pr{let x ← c}[P x ∨ Q x] ≤ Pr{let x ← c}[P x] + Pr{let x ← c}[Q x] := by
  classical
  let : MeasurableSpace α := ⊤
  rw [prEvent_eq_evalDist_of_discrete, prEvent_eq_evalDist_of_discrete, prEvent_eq_evalDist_of_discrete]
  exact MeasureTheory.measure_union_le {x | P x} {x | Q x}

private lemma prEvent_mono_imp_final {α : Type} (c : ProbComp α) (P Q : α → Prop)
    (h : ∀ x, P x → Q x) :
    Pr{let x ← c}[P x] ≤ Pr{let x ← c}[Q x] := by
  classical
  let : MeasurableSpace α := ⊤
  rw [prEvent_eq_evalDist_of_discrete, prEvent_eq_evalDist_of_discrete]
  exact MeasureTheory.measure_mono fun x hx => h x hx

private lemma prEvent_boundaryExperiment_le_of_det {arity Q kPrim kSec : Nat} {UserH : Type}
    (pp : PublicParams arity UserH)
    (prover : OracleComp (unifSpec + NovaROSpec) (Nat × Vector VestaFp arity × CompressedSNARK arity))
    (hQ : IsROQueryBound prover Q)
    (rewinder : GroupBlindROMRewinder NovaROAns (BoundaryProj arity) (CompressionBoundaryOutcome kPrim kSec))
    (P : BoundaryRun arity kPrim kSec → Prop) (C : ℝ≥0∞)
    (h : ∀ detProver : OracleComp NovaROSpec (Nat × Vector VestaFp arity × CompressedSNARK arity),
      OracleComp.IsQueryBoundP detProver (fun _ => True) Q →
      Pr{let r ← (runPureROMExtractionExperiment projNovaROAns (detCompressedSNARKROMGame pp detProver)
        (Q + boundaryVerQueryBound pp) rewinder)}[P r.1] ≤ C) :
    Pr{let r ← boundaryExperiment pp prover rewinder}[P r] ≤ C := by
  obtain ⟨S, hS⟩ := exists_allUnifCovered prover (fun _ => 0)
  have hSG := allUnifCovered_compressedSNARKROMGame pp prover hS
  unfold boundaryExperiment
  rw [prEvent_map_eq, prEvent_congr (runROMExtractionExperiment_eq_det projNovaROAns _ hSG rewinder)]
  let : MeasurableSpace IndexedUnifSpec.QueryCache := ⊤
  rw [prEvent_bind_eq_lintegral_of_discrete]
  calc (∫⁻ ccFull : IndexedUnifSpec.QueryCache,
          Pr{let r ← (runDetROMExtractionExperiment projNovaROAns
            (freezeProgCoins ccFull (compressedSNARKROMGame pp prover) (fun _ => 0)) rewinder)}[P r.1]
          ∂𝒟[fillCoinCache ∅ S.toList])
      ≤ ∫⁻ _ccFull : IndexedUnifSpec.QueryCache, C ∂𝒟[fillCoinCache ∅ S.toList] := by
          refine MeasureTheory.lintegral_mono fun ccFull => ?_
          rw [freezeProgCoins_compressedSNARKROMGame]
          have hQd := freezeProgCoins_isQueryBound ccFull prover (fun _ => 0) Q hQ
          have hQG := detCompressedSNARKROMGame_isQueryBoundP pp _ hQd
          rw [prEvent_congr (runDetROMExtractionExperiment_eq_pure projNovaROAns _ _ hQG rewinder)]
          exact h _ hQd
    _ = C := by
          rw [MeasureTheory.lintegral_const, evalDist_apply_univ_eq_one, mul_one]

private lemma extractPallasWitness_none_eq {arity : Nat} {UserH : Type}
    (pp : PublicParams arity UserH)
    (detProver : OracleComp NovaROSpec (Nat × Vector VestaFp arity × CompressedSNARK arity))
    (N_max B : Nat) (v0 : BoundaryRunView arity) :
    Pr{let x ← (evalPureRew pp detProver N_max
      (extractPallasWitness pp.shapePrimary pp.shapeSecondary B v0))}[x.1 = none] =
    Pr{let x ← (evalPureRew pp detProver N_max
      (fork3Sha256Ack pp.shapePrimary pp.shapeSecondary (fun d => d.rn1Slot) (fun d => d.rho1)
        (spartanStage4ExtractRun pp.shapePrimary pp.shapeSecondary pp.shapePrimary
          (fun d => d.sp1)
          (fun p => (p.2.2.snarkPrimary.ipaProof.z1, p.2.2.snarkPrimary.ipaProof.z2))
          primStarUX
          (fun p => (p.2.2.snarkPrimary.wU, p.2.2.snarkPrimary.eU)) B) B v0))}[x.1 = none] := by
  let : MeasurableSpace (Option (((BoundaryRunView arity × RelaxedR1CSWitness VestaFp) ×
      (BoundaryRunView arity × RelaxedR1CSWitness VestaFp) ×
      (BoundaryRunView arity × RelaxedR1CSWitness VestaFp)) ⊕
      (Option (Fin pp.shapePrimary.ipaKeySize) ⊕ Unit → VestaFp)) × Nat) := ⊤
  unfold extractPallasWitness
  dsimp only
  rw [prEvent_evalPureRew_bind (P := (· = none))]
  rw [prEvent_eq_evalDist_of_discrete, ← MeasureTheory.lintegral_indicator_one MeasurableSet.of_discrete]
  refine MeasureTheory.lintegral_congr_ae (Filter.Eventually.of_forall fun p => ?_)
  rcases p with ⟨p1, _⟩
  cases p1 with
  | none => simp [evalPureRew_pure, Set.indicator]
  | some s =>
      cases s with
      | inr _ => simp [evalPureRew_pure, Set.indicator]
      | inl t =>
          rcases t with ⟨⟨r0, w0⟩, ⟨r1, w1⟩, ⟨r2, w2⟩⟩
          dsimp only
          cases rnifsScalarExtract3 pp.shapePrimary.ipaKeySize pp.shapePrimary.ipaKeySize
              r0.2.1.rho1 r1.2.1.rho1 r2.2.1.rho1 w0 w1 w2 with
          | inl rw => rcases rw with ⟨_, _⟩; simp [evalPureRew_pure, Set.indicator]
          | inr _ => simp [evalPureRew_pure, Set.indicator]

private lemma extractRN2_none_eq {arity : Nat} {UserH : Type}
    (pp : PublicParams arity UserH)
    (detProver : OracleComp NovaROSpec (Nat × Vector VestaFp arity × CompressedSNARK arity))
    (N_max B : Nat) (v0 : BoundaryRunView arity) :
    Pr{let x ← (evalPureRew pp detProver N_max
      (extractRN2 pp.shapePrimary pp.shapeSecondary B v0))}[x.1 = none] =
    Pr{let x ← (evalPureRew pp detProver N_max
      (fork3Sha256Ack pp.shapePrimary pp.shapeSecondary (fun d => d.rn2Slot) (fun d => d.rho2)
        (spartanStage4ExtractRun pp.shapePrimary pp.shapeSecondary pp.shapeSecondary
          (fun d => d.sp2)
          (fun p => (p.2.2.snarkSecondary.ipaProof.z1, p.2.2.snarkSecondary.ipaProof.z2))
          secStarUX
          (fun p => (p.2.2.snarkSecondary.wU, p.2.2.snarkSecondary.eU)) B) B v0))}[x.1 = none] := by
  let : MeasurableSpace (Option (((BoundaryRunView arity × RelaxedR1CSWitness PallasFp) ×
      (BoundaryRunView arity × RelaxedR1CSWitness PallasFp) ×
      (BoundaryRunView arity × RelaxedR1CSWitness PallasFp)) ⊕
      (Option (Fin pp.shapeSecondary.ipaKeySize) ⊕ Unit → PallasFp)) × Nat) := ⊤
  unfold extractRN2
  dsimp only
  rw [prEvent_evalPureRew_bind (P := (· = none))]
  rw [prEvent_eq_evalDist_of_discrete, ← MeasureTheory.lintegral_indicator_one MeasurableSet.of_discrete]
  refine MeasureTheory.lintegral_congr_ae (Filter.Eventually.of_forall fun p => ?_)
  rcases p with ⟨p1, _⟩
  cases p1 with
  | none => simp [evalPureRew_pure, Set.indicator]
  | some s =>
      cases s with
      | inr _ => simp [evalPureRew_pure, Set.indicator]
      | inl t =>
          rcases t with ⟨⟨s0, w0⟩, ⟨s1, w1⟩, ⟨s2, w2⟩⟩
          dsimp only
          cases rnifsScalarExtract3 pp.shapeSecondary.ipaKeySize pp.shapeSecondary.ipaKeySize
              s0.2.1.rho2 s1.2.1.rho2 s2.2.1.rho2 w0 w1 w2 with
          | inl rw => rcases rw with ⟨_, _⟩; simp [evalPureRew_pure, Set.indicator]
          | inr _ => simp [evalPureRew_pure, Set.indicator]

private lemma rewinder_body_none_le {arity Q : Nat} {UserH : Type}
    (pp : PublicParams arity UserH)
    (detProver : OracleComp NovaROSpec (Nat × Vector VestaFp arity × CompressedSNARK arity))
    (N_max : Nat)
    (proj0 : BoundaryProj arity) (slots0 : List Nat) (ans0 : List NovaROAns)
    (v0 : BoundaryRunView arity)
    (hGuardFalse : (2 ^ 127 ≤ Q || pp.shapePrimary.numRoundsK == 0 || 62 < pp.shapePrimary.numRoundsK ||
        pp.shapeSecondary.numRoundsK == 0 || 62 < pp.shapeSecondary.numRoundsK) = false)
    (hDec : decodeView pp.shapePrimary pp.shapeSecondary (some (proj0, slots0)) ans0 = some v0) :
    Pr{let p ← (evalPureRew pp detProver N_max
        (compressionBoundaryRewinder arity Q pp.shapePrimary pp.shapeSecondary (proj0, slots0, ans0)))}[p.1 = none] ≤
    Pr{let x ← evalPureRew pp detProver N_max (extractPallasWitness pp.shapePrimary pp.shapeSecondary (stage4Budget Q) v0)}[x.1 = none] +
    Pr{let y ← evalPureRew pp detProver N_max (extractVestaWitness pp.shapePrimary pp.shapeSecondary (stage4Budget Q) v0)}[y.1 = none] := by
  let : MeasurableSpace (Option (RelaxedR1CSWitness VestaFp ⊕ (Option (Fin pp.shapePrimary.ipaKeySize) ⊕ Unit → VestaFp)) × Nat) := ⊤
  let : MeasurableSpace (Option ((RelaxedR1CSWitness PallasFp × R1CSWitness PallasFp) ⊕ (Option (Fin pp.shapeSecondary.ipaKeySize) ⊕ Unit → PallasFp)) × Nat) := ⊤
  unfold compressionBoundaryRewinder
  dsimp only
  rw [ite_eq_right (by simp only [hGuardFalse, Bool.false_eq_true, not_false_eq_true]), hDec]
  dsimp only
  rw [prEvent_evalPureRew_bind (P := (· = none))]
  have h1 :
      Pr{let x ← evalPureRew pp detProver N_max (extractPallasWitness pp.shapePrimary pp.shapeSecondary (stage4Budget Q) v0)}[x.1 = none] =
      ∫⁻ p : Option (RelaxedR1CSWitness VestaFp ⊕ (Option (Fin pp.shapePrimary.ipaKeySize) ⊕ Unit → VestaFp)) × Nat,
        (if p.1 = none then (1 : ℝ≥0∞) else 0)
        ∂𝒟[evalPureRew pp detProver N_max (extractPallasWitness pp.shapePrimary pp.shapeSecondary (stage4Budget Q) v0)] := by
    rw [prEvent_eq_evalDist_of_discrete, ← MeasureTheory.lintegral_indicator_one MeasurableSet.of_discrete]
    refine MeasureTheory.lintegral_congr_ae (Filter.Eventually.of_forall fun p => ?_)
    by_cases h : p.1 = none <;> simp [Set.indicator, h]
  have h2 :
      Pr{let y ← evalPureRew pp detProver N_max (extractVestaWitness pp.shapePrimary pp.shapeSecondary (stage4Budget Q) v0)}[y.1 = none] =
      ∫⁻ _p : Option (RelaxedR1CSWitness VestaFp ⊕ (Option (Fin pp.shapePrimary.ipaKeySize) ⊕ Unit → VestaFp)) × Nat,
        Pr{let y ← evalPureRew pp detProver N_max (extractVestaWitness pp.shapePrimary pp.shapeSecondary (stage4Budget Q) v0)}[y.1 = none]
        ∂𝒟[evalPureRew pp detProver N_max (extractPallasWitness pp.shapePrimary pp.shapeSecondary (stage4Budget Q) v0)] := by
    rw [MeasureTheory.lintegral_const, evalDist_apply_univ_eq_one, mul_one]
  rw [h1, h2, ← MeasureTheory.lintegral_add_left Measurable.of_discrete]
  refine MeasureTheory.lintegral_mono fun p => ?_
  rcases p with ⟨p1, _⟩
  cases p1 with
  | none =>
      simp only [evalPureRew_pure, prEvent_pure, ↓reduceIte]
      exact le_self_add
  | some s =>
      cases s with
      | inr _ => simp [evalPureRew_pure]
      | inl _ =>
          dsimp only
          simp only [reduceCtorEq, ↓reduceIte, zero_add]
          rw [prEvent_evalPureRew_bind (P := (· = none))]
          rw [prEvent_eq_evalDist_of_discrete, ← MeasureTheory.lintegral_indicator_one MeasurableSet.of_discrete]
          refine MeasureTheory.lintegral_mono fun q => ?_
          rcases q with ⟨q1, _⟩
          cases q1 with
          | none => simp [evalPureRew_pure, Set.indicator]
          | some t =>
              cases t with
              | inr _ => simp [evalPureRew_pure, Set.indicator]
              | inl pair => rcases pair with ⟨_, _⟩; simp [evalPureRew_pure, Set.indicator]

end FinalAux

/-- **Theorem 3.4A (`extraction_fails_le` for `compressionBoundaryRewinder`)**: for every valid
compression `pp` and any `Q`-RO-query prover, the probability that the reference run accepts and
`compressionBoundaryRewinder` fails to extract valid boundary witnesses or a non-zero IPA DLR is
at most `compressedSNARKTheorem4ROMError pp Q`. -/
theorem compressionBoundaryRewinder_extraction_fails_le {arity Q : Nat} {UserH : Type}
    {pp : PublicParams arity UserH}
    (hGen : ValidNovaCompressionGenerators pp)
    {uPallas : BellaNova.Pallas.Affine} (hUP : Pallas.IPA.deriveU? = some uPallas)
    {uVesta : BellaNova.Vesta.Affine} (hUV : Vesta.IPA.deriveU? = some uVesta)
    (prover : OracleComp (unifSpec + NovaROSpec)
      (Nat × Vector VestaFp arity × CompressedSNARK arity))
    (hQ : IsROQueryBound prover Q) :
    Pr{let r ← (boundaryExperiment pp prover
        (compressionBoundaryRewinder arity Q pp.shapePrimary pp.shapeSecondary))}[
        r.1.isSome ∧ ¬ boundaryRunExtracted hGen uPallas uVesta r] ≤
      compressedSNARKTheorem4ROMError pp Q := by
  refine FinalAux.prEvent_boundaryExperiment_le_of_det pp prover hQ _ _ _ fun detProver hQd => ?_
  let N_max := Q + boundaryVerQueryBound pp
  let B := stage4Budget Q
  have hB : 0 < B := by unfold B stage4Budget; positivity
  by_cases hQGe : 2 ^ 127 ≤ Q
  · exact le_trans (prEvent_le_one _) (compressedSNARKTheorem4ROMError_ge_one_of_ge pp hQGe)
  by_cases hBadK : pp.shapePrimary.numRoundsK = 0 ∨ 62 < pp.shapePrimary.numRoundsK ∨
      pp.shapeSecondary.numRoundsK = 0 ∨ 62 < pp.shapeSecondary.numRoundsK
  · have hNone : ∀ ω : List NovaROAns,
        (evalDetPure projNovaROAns (detCompressedSNARKROMGame pp detProver) ω).1 = none := by
      intro ω
      refine detCompressedSNARKROMGame_none_of_bad_k pp detProver ?_ ω
      rcases hBadK with h | h | h | h
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))
    unfold runPureROMExtractionExperiment
    let : MeasurableSpace (List NovaROAns) := ⊤
    rw [prEvent_bind_eq_lintegral_of_discrete]
    rw [MeasureTheory.lintegral_congr (g := fun _ => (0 : ℝ≥0∞)) fun ω => by
      classical
      dsimp only
      rw [hNone ω]; dsimp only; rw [prEvent_pure]; simp]
    rw [MeasureTheory.lintegral_zero]
    exact bot_le
  push Not at hQGe hBadK
  rcases hBadK with ⟨hk1Ne, hk1Le, hk2Ne, hk2Le⟩
  have hk1Pos : 1 ≤ pp.shapePrimary.numRoundsK := Nat.pos_of_ne_zero hk1Ne
  have hk2Pos : 1 ≤ pp.shapeSecondary.numRoundsK := Nat.pos_of_ne_zero hk2Ne
  have hGuardFalse : (2 ^ 127 ≤ Q || pp.shapePrimary.numRoundsK == 0 || 62 < pp.shapePrimary.numRoundsK ||
      pp.shapeSecondary.numRoundsK == 0 || 62 < pp.shapeSecondary.numRoundsK) = false := by
    simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not, beq_eq_false_iff_ne]
    omega
  -- Unfold `runPureROMExtractionExperiment` into a `lintegral` over `ω ← sampleTape NovaROAns N_max`:
  let : MeasurableSpace (List NovaROAns) := ⊤
  let oa := detCompressedSNARKROMGame pp detProver
  have hExpSplit :
      Pr{let r ← (runPureROMExtractionExperiment projNovaROAns oa N_max
        (compressionBoundaryRewinder arity Q pp.shapePrimary pp.shapeSecondary))}[
        r.1.1.isSome ∧ ¬ boundaryRunExtracted hGen uPallas uVesta r.1] ≤
      Pr{let ω ← sampleTape NovaROAns N_max}[(evalDetPure projNovaROAns oa ω).1.isSome ∧ runView pp detProver ω = none] +
      (∫⁻ ω : List NovaROAns,
        (match runView pp detProver ω with
         | none => 0
         | some v0 => Pr{let x ← evalPureRew pp detProver N_max (extractPallasWitness pp.shapePrimary pp.shapeSecondary B v0)}[x.1 = none])
        ∂𝒟[sampleTape NovaROAns N_max]) +
      (∫⁻ ω : List NovaROAns,
        (match runView pp detProver ω with
         | none => 0
         | some v0 => Pr{let y ← evalPureRew pp detProver N_max (extractVestaWitness pp.shapePrimary pp.shapeSecondary B v0)}[y.1 = none])
        ∂𝒟[sampleTape NovaROAns N_max]) := by
    unfold runPureROMExtractionExperiment
    rw [prEvent_bind_eq_lintegral_of_discrete]
    rw [prEvent_eq_evalDist_of_discrete, ← MeasureTheory.lintegral_indicator_one MeasurableSet.of_discrete,
        ← MeasureTheory.lintegral_add_left Measurable.of_discrete,
        ← MeasureTheory.lintegral_add_left Measurable.of_discrete]
    refine MeasureTheory.lintegral_mono fun ω => ?_
    dsimp only
    cases hEv : (evalDetPure projNovaROAns oa ω).1 with
    | none => simp
    | some triple =>
        rcases triple with ⟨⟨ns0, z00, p0⟩, proj0, slots0⟩
        dsimp only
        have hEvalFull : evalDetPure projNovaROAns oa ω =
            (some ((ns0, z00, p0), proj0, slots0), (evalDetPure projNovaROAns oa ω).2) :=
          Prod.ext hEv rfl
        have hRVEq : runView pp detProver ω =
            decodeView pp.shapePrimary pp.shapeSecondary (some (proj0, slots0)) (evalDetPure projNovaROAns oa ω).2 := by
          unfold runView
          rw [show evalDetPure projNovaROAns (detCompressedSNARKROMGame pp detProver) ω = _ from hEvalFull]
          rfl
        have hSafe := compressionBoundaryRewinder_compSafe (Q := Q) detProver hGen hUP hUV N_max hEvalFull
        -- First reduce `¬ boundaryRunExtracted` to `out? = none` via `compressionBoundaryRewinder_compSafe`:
        have hLeNone :
            Pr{let r ← (do
                let (out?, extraCalls) ← (simulateQ (rewLiftCoinsDet + rewRunHandlerPure projNovaROAns oa N_max)
                  (compressionBoundaryRewinder arity Q pp.shapePrimary pp.shapeSecondary
                    (proj0, slots0, (evalDetPure projNovaROAns oa ω).2))).run 0
                pure ((some (ns0, z00, p0), out?), 1 + extraCalls))}[
              r.1.1.isSome ∧ ¬ boundaryRunExtracted hGen uPallas uVesta r.1] ≤
            Pr{let p ← (evalPureRew pp detProver N_max
              (compressionBoundaryRewinder arity Q pp.shapePrimary pp.shapeSecondary
                (proj0, slots0, (evalDetPure projNovaROAns oa ω).2)))}[p.1 = none] := by
          let : MeasurableSpace (Option (CompressionBoundaryOutcome pp.shapePrimary.ipaKeySize pp.shapeSecondary.ipaKeySize) × Nat) := ⊤
          rw [prEvent_bind_eq_lintegral_of_discrete, prEvent_eq_evalDist_of_discrete,
              ← MeasureTheory.lintegral_indicator_one MeasurableSet.of_discrete]
          refine MeasureTheory.lintegral_mono_ae
            (evalDist.ae_of_forall_mem_support _ _ MeasurableSet.of_discrete fun p hp => ?_)
          rcases p with ⟨p1, pn⟩
          cases p1 with
          | none => simp [Set.indicator]
          | some out =>
              have hExt : boundaryRunExtracted hGen uPallas uVesta (some (ns0, z00, p0), some out) :=
                hSafe 0 (some out) pn hp out rfl
              simp [Set.indicator, hExt]
        refine le_trans hLeNone ?_
        cases hDec : decodeView pp.shapePrimary pp.shapeSecondary (some (proj0, slots0)) (evalDetPure projNovaROAns oa ω).2 with
        | none =>
            have hMem : ω ∈ {ω | (evalDetPure projNovaROAns oa ω).1.isSome ∧ runView pp detProver ω = none} := by
              simp [hEv, hRVEq, hDec]
            rw [Set.indicator_of_mem hMem, hRVEq, hDec]
            simp only [add_zero]
            exact prEvent_le_one _
        | some v0 =>
            rw [hRVEq, hDec]
            have hNotMem : ω ∉ {ω | (evalDetPure projNovaROAns oa ω).1.isSome ∧ runView pp detProver ω = none} := by
              simp [hRVEq, hDec]
            rw [Set.indicator_of_notMem hNotMem, zero_add]
            exact FinalAux.rewinder_body_none_le pp detProver N_max proj0 slots0
              (evalDetPure projNovaROAns oa ω).2 v0 hGuardFalse hDec
  -- Bound Term 1 (`runView = none`):
  have hTerm1 :
      Pr{let ω ← sampleTape NovaROAns N_max}[(evalDetPure projNovaROAns oa ω).1.isSome ∧ runView pp detProver ω = none] ≤
      (N_max : ℝ≥0∞) * 125 * squeezeTailBound +
      (((N_max * (N_max - 1) : Nat) : ℝ≥0∞) / (2 * (2 ^ 256 : ℝ≥0∞)) +
       ((N_max * (N_max + 1) : Nat) : ℝ≥0∞) / (2 * (2 ^ 256 : ℝ≥0∞))) := by
    have hSub : ∀ ω, ((evalDetPure projNovaROAns oa ω).1.isSome ∧ runView pp detProver ω = none) →
        (¬ badDigestCollision N_max ω ∧ ¬ badPreimage oa N_max ω ∧
          (evalDetPure projNovaROAns oa ω).1.isSome ∧ runView pp detProver ω = none) ∨
        (badDigestCollision N_max ω ∨ badPreimage oa N_max ω) := by
      intro ω h
      by_cases hD : badDigestCollision N_max ω
      · exact Or.inr (Or.inl hD)
      · by_cases hP : badPreimage oa N_max ω
        · exact Or.inr (Or.inr hP)
        · exact Or.inl ⟨hD, hP, h.1, h.2⟩
    refine le_trans (FinalAux.prEvent_mono_imp_final _ _ _ hSub) ?_
    refine le_trans (FinalAux.prEvent_or_le_final _ _ _) ?_
    refine add_le_add (initial_decodeView_none_le pp detProver hQd hk1Le hk2Le) ?_
    refine le_trans (FinalAux.prEvent_or_le_final _ _ _) ?_
    exact add_le_add (prEvent_badDigestCollision_le N_max) (prEvent_badPreimage_le oa N_max)
  -- Bound Term 2 (Primary Pallas branch):
  have hTerm2 :
      (∫⁻ ω : List NovaROAns,
        (match runView pp detProver ω with
         | none => 0
         | some v0 => Pr{let x ← evalPureRew pp detProver N_max (extractPallasWitness pp.shapePrimary pp.shapeSecondary B v0)}[x.1 = none])
        ∂𝒟[sampleTape NovaROAns N_max]) ≤
      (Q + 1 : ℝ≥0∞) *
        (((12 * pp.shapePrimary.numRoundsK + 8 : Nat) : ℝ≥0∞) / ((Pasta.q - 1 : Nat) : ℝ≥0∞) +
          (3 : ℝ≥0∞) / (Pasta.q : ℝ≥0∞) +
          spartanIOPInteractiveError Pasta.q pp.shapePrimary +
          ((2 * pp.shapePrimary.numRoundsK + 20 : Nat) : ℝ≥0∞) / (B : ℝ≥0∞)) +
      (((Q * (Q + 1) : Nat) : ℝ≥0∞) / (2 * (2 ^ 256 : ℝ≥0∞)) +
       ((Q * (Q - 1) : Nat) : ℝ≥0∞) / (2 * (2 ^ 256 : ℝ≥0∞)) +
       (((pp.shapePrimary.numRoundsX + pp.shapePrimary.numRoundsY + pp.shapePrimary.numRoundsK + 4) *
         4 * N_max : Nat) : ℝ≥0∞) / (2 * (2 ^ 256 : ℝ≥0∞))) := by
    have hEqP :
        (∫⁻ ω : List NovaROAns,
          (match runView pp detProver ω with
           | none => 0
           | some v0 => Pr{let x ← evalPureRew pp detProver N_max (extractPallasWitness pp.shapePrimary pp.shapeSecondary B v0)}[x.1 = none])
          ∂𝒟[sampleTape NovaROAns N_max]) =
        (∫⁻ ω : List NovaROAns,
          (match runView pp detProver ω with
           | none => 0
           | some v0 => Pr{let x ← (evalPureRew pp detProver N_max
               (fork3Sha256Ack pp.shapePrimary pp.shapeSecondary (fun d => d.rn1Slot) (fun d => d.rho1)
                 (spartanStage4ExtractRun pp.shapePrimary pp.shapeSecondary pp.shapePrimary
                   (fun d => d.sp1)
                   (fun p => (p.2.2.snarkPrimary.ipaProof.z1, p.2.2.snarkPrimary.ipaProof.z2))
                   primStarUX
                   (fun p => (p.2.2.snarkPrimary.wU, p.2.2.snarkPrimary.eU)) B) B v0))}[x.1 = none])
          ∂𝒟[sampleTape NovaROAns N_max]) := by
      refine MeasureTheory.lintegral_congr fun ω => ?_
      cases runView pp detProver ω with
      | none => rfl
      | some v0 => exact FinalAux.extractPallasWitness_none_eq pp detProver N_max B v0
    rw [hEqP]
    have hF1 := fork3Sha256Ack_rn1_fail_le pp detProver hQd
      (spartanStage4ExtractRun pp.shapePrimary pp.shapeSecondary pp.shapePrimary
        (fun d => d.sp1)
        (fun p => (p.2.2.snarkPrimary.ipaProof.z1, p.2.2.snarkPrimary.ipaProof.z2))
        primStarUX
        (fun p => (p.2.2.snarkPrimary.wU, p.2.2.snarkPrimary.eU)) B) B hB
    have hS1 := spartanStage4ExtractRun_primary_fail_le pp detProver hGen hUP hQd hk1Le B hB
    have hA1 := stage4SolveAlpha_primary_fail_le pp detProver hQd hk1Pos hk1Le B hB
    dsimp only at hF1 hS1 hA1
    set k1 := pp.shapePrimary.numRoundsK
    have hChain1 :
        (∫⁻ ω : List NovaROAns,
          (match runView pp detProver ω with
           | none => 0
           | some v0 => Pr{let x ← (evalPureRew pp detProver N_max
               (fork3Sha256Ack pp.shapePrimary pp.shapeSecondary (fun d => d.rn1Slot) (fun d => d.rho1)
                 (spartanStage4ExtractRun pp.shapePrimary pp.shapeSecondary pp.shapePrimary
                   (fun d => d.sp1)
                   (fun p => (p.2.2.snarkPrimary.ipaProof.z1, p.2.2.snarkPrimary.ipaProof.z2))
                   primStarUX
                   (fun p => (p.2.2.snarkPrimary.wU, p.2.2.snarkPrimary.eU)) B) B v0))}[x.1 = none])
          ∂𝒟[sampleTape NovaROAns N_max]) ≤
        (Q + 1 : ℝ≥0∞) * (((12 * k1 + 4 : Nat) : ℝ≥0∞) / ((Pasta.q - 1 : Nat) : ℝ≥0∞) +
          (3 : ℝ≥0∞) / (Pasta.q : ℝ≥0∞) + ((2 * k1 + 3 : Nat) : ℝ≥0∞) / (B : ℝ≥0∞)) +
        (Q + 1 : ℝ≥0∞) / (B : ℝ≥0∞) +
        (Q + 1 : ℝ≥0∞) * spartanIOPInteractiveError Pasta.q pp.shapePrimary +
        ((Q * (Q + 1) : Nat) : ℝ≥0∞) / (2 * (2 ^ 256 : ℝ≥0∞)) +
        ((Q * (Q - 1) : Nat) : ℝ≥0∞) / (2 * (2 ^ 256 : ℝ≥0∞)) +
        (((pp.shapePrimary.numRoundsX + pp.shapePrimary.numRoundsY + k1 + 4) * 4 * N_max : Nat) : ℝ≥0∞) / (2 * (2 ^ 256 : ℝ≥0∞)) +
        (Q + 1 : ℝ≥0∞) * (3 / ((Pasta.q - 1 : Nat) : ℝ≥0∞) + 2 / (B : ℝ≥0∞)) := by
      calc _ ≤ _ + (Q + 1 : ℝ≥0∞) * (3 / ((Pasta.q - 1 : Nat) : ℝ≥0∞) + 2 / (B : ℝ≥0∞)) := hF1
        _ ≤ _ := by
          gcongr
          calc _ ≤ _ := hS1
            _ ≤ _ := by gcongr; exact hA1
    refine le_trans hChain1 ?_
    have hSum :
        (Q + 1 : ℝ≥0∞) * (((12 * k1 + 4 : Nat) : ℝ≥0∞) / ((Pasta.q - 1 : Nat) : ℝ≥0∞) +
          (3 : ℝ≥0∞) / (Pasta.q : ℝ≥0∞) + ((2 * k1 + 3 : Nat) : ℝ≥0∞) / (B : ℝ≥0∞)) +
        (Q + 1 : ℝ≥0∞) / (B : ℝ≥0∞) +
        (Q + 1 : ℝ≥0∞) * spartanIOPInteractiveError Pasta.q pp.shapePrimary +
        ((Q * (Q + 1) : Nat) : ℝ≥0∞) / (2 * (2 ^ 256 : ℝ≥0∞)) +
        ((Q * (Q - 1) : Nat) : ℝ≥0∞) / (2 * (2 ^ 256 : ℝ≥0∞)) +
        (((pp.shapePrimary.numRoundsX + pp.shapePrimary.numRoundsY + k1 + 4) * 4 * N_max : Nat) : ℝ≥0∞) / (2 * (2 ^ 256 : ℝ≥0∞)) +
        (Q + 1 : ℝ≥0∞) * (3 / ((Pasta.q - 1 : Nat) : ℝ≥0∞) + 2 / (B : ℝ≥0∞)) =
        (Q + 1 : ℝ≥0∞) *
          ((((12 * k1 + 4 : Nat) : ℝ≥0∞) / ((Pasta.q - 1 : Nat) : ℝ≥0∞) + 3 / ((Pasta.q - 1 : Nat) : ℝ≥0∞)) +
           (3 : ℝ≥0∞) / (Pasta.q : ℝ≥0∞) +
           spartanIOPInteractiveError Pasta.q pp.shapePrimary +
           (((2 * k1 + 3 : Nat) : ℝ≥0∞) / (B : ℝ≥0∞) + 1 / (B : ℝ≥0∞) + 2 / (B : ℝ≥0∞))) +
        (((Q * (Q + 1) : Nat) : ℝ≥0∞) / (2 * (2 ^ 256 : ℝ≥0∞)) +
         ((Q * (Q - 1) : Nat) : ℝ≥0∞) / (2 * (2 ^ 256 : ℝ≥0∞)) +
         (((pp.shapePrimary.numRoundsX + pp.shapePrimary.numRoundsY + k1 + 4) * 4 * N_max : Nat) : ℝ≥0∞) / (2 * (2 ^ 256 : ℝ≥0∞))) := by
      have h1B : (Q + 1 : ℝ≥0∞) / (B : ℝ≥0∞) = (Q + 1 : ℝ≥0∞) * (1 / (B : ℝ≥0∞)) := by rw [mul_one_div]
      rw [h1B]; ring
    rw [hSum]
    gcongr
    · rw [← ENNReal.add_div]; gcongr
      have : ((12 * k1 + 4 : Nat) : ℝ≥0∞) + 3 = ((12 * k1 + 7 : Nat) : ℝ≥0∞) := by push_cast; ring
      rw [this]; exact_mod_cast (by omega : 12 * k1 + 7 ≤ 12 * k1 + 8)
    · rw [← ENNReal.add_div, ← ENNReal.add_div]; gcongr
      have : ((2 * k1 + 3 : Nat) : ℝ≥0∞) + 1 + 2 = ((2 * k1 + 6 : Nat) : ℝ≥0∞) := by push_cast; ring
      rw [this]; exact_mod_cast (by omega : 2 * k1 + 6 ≤ 2 * k1 + 20)
  -- Bound Term 3 (Secondary Vesta + NIFS branch):
  have hTerm3 :
      (∫⁻ ω : List NovaROAns,
        (match runView pp detProver ω with
         | none => 0
         | some v0 => Pr{let y ← evalPureRew pp detProver N_max (extractVestaWitness pp.shapePrimary pp.shapeSecondary B v0)}[y.1 = none])
        ∂𝒟[sampleTape NovaROAns N_max]) ≤
      (Q + 1 : ℝ≥0∞) *
        (((12 * pp.shapeSecondary.numRoundsK + 8 : Nat) : ℝ≥0∞) / ((Pasta.p - 1 : Nat) : ℝ≥0∞) +
          (3 : ℝ≥0∞) / (Pasta.p : ℝ≥0∞) +
          spartanIOPInteractiveError Pasta.p pp.shapeSecondary +
          ((2 * pp.shapeSecondary.numRoundsK + 20 : Nat) : ℝ≥0∞) / (B : ℝ≥0∞)) +
      (((Q * (Q + 1) : Nat) : ℝ≥0∞) / (2 * (2 ^ 256 : ℝ≥0∞)) +
       ((Q * (Q - 1) : Nat) : ℝ≥0∞) / (2 * (2 ^ 256 : ℝ≥0∞)) +
       (((pp.shapeSecondary.numRoundsX + pp.shapeSecondary.numRoundsY + pp.shapeSecondary.numRoundsK + 4) *
         4 * N_max : Nat) : ℝ≥0∞) / (2 * (2 ^ 256 : ℝ≥0∞))) +
      nifsROMError Pasta.q Q := by
    have hV := extractVestaWitness_fail_le pp detProver hQd B
    dsimp only at hV
    have hF2 := fork3Sha256Ack_rn2_fail_le pp detProver hQd
      (spartanStage4ExtractRun pp.shapePrimary pp.shapeSecondary pp.shapeSecondary
        (fun d => d.sp2)
        (fun p => (p.2.2.snarkSecondary.ipaProof.z1, p.2.2.snarkSecondary.ipaProof.z2))
        secStarUX
        (fun p => (p.2.2.snarkSecondary.wU, p.2.2.snarkSecondary.eU)) B) B hB
    have hS2 := spartanStage4ExtractRun_secondary_fail_le pp detProver hGen hUV hQd hk2Le B hB
    have hA2 := stage4SolveAlpha_secondary_fail_le pp detProver hQd hk2Pos hk2Le B hB
    dsimp only at hF2 hS2 hA2
    refine le_trans hV (add_le_add ?_ le_rfl)
    set k2 := pp.shapeSecondary.numRoundsK
    have hChain2 :
        (∫⁻ ω : List NovaROAns,
          (match runView pp detProver ω with
           | none => 0
           | some v0 => Pr{let x ← (evalPureRew pp detProver (Q + boundaryVerQueryBound pp)
               (fork3Sha256Ack pp.shapePrimary pp.shapeSecondary (fun d => d.rn2Slot) (fun d => d.rho2)
                 (spartanStage4ExtractRun pp.shapePrimary pp.shapeSecondary pp.shapeSecondary
                   (fun d => d.sp2)
                   (fun p => (p.2.2.snarkSecondary.ipaProof.z1, p.2.2.snarkSecondary.ipaProof.z2))
                   secStarUX
                   (fun p => (p.2.2.snarkSecondary.wU, p.2.2.snarkSecondary.eU)) B) B v0))}[x.1 = none])
          ∂𝒟[sampleTape NovaROAns (Q + boundaryVerQueryBound pp)]) ≤
        (Q + 1 : ℝ≥0∞) * (((12 * k2 + 4 : Nat) : ℝ≥0∞) / ((Pasta.p - 1 : Nat) : ℝ≥0∞) +
          (3 : ℝ≥0∞) / (Pasta.p : ℝ≥0∞) + ((2 * k2 + 3 : Nat) : ℝ≥0∞) / (B : ℝ≥0∞)) +
        (Q + 1 : ℝ≥0∞) / (B : ℝ≥0∞) +
        (Q + 1 : ℝ≥0∞) * spartanIOPInteractiveError Pasta.p pp.shapeSecondary +
        ((Q * (Q + 1) : Nat) : ℝ≥0∞) / (2 * (2 ^ 256 : ℝ≥0∞)) +
        ((Q * (Q - 1) : Nat) : ℝ≥0∞) / (2 * (2 ^ 256 : ℝ≥0∞)) +
        (((pp.shapeSecondary.numRoundsX + pp.shapeSecondary.numRoundsY + k2 + 4) * 4 * N_max : Nat) : ℝ≥0∞) / (2 * (2 ^ 256 : ℝ≥0∞)) +
        (Q + 1 : ℝ≥0∞) * (3 / ((Pasta.p - 1 : Nat) : ℝ≥0∞) + 2 / (B : ℝ≥0∞)) := by
      calc _ ≤ _ + (Q + 1 : ℝ≥0∞) * (3 / ((Pasta.p - 1 : Nat) : ℝ≥0∞) + 2 / (B : ℝ≥0∞)) := hF2
        _ ≤ _ := by
          gcongr
          calc _ ≤ _ := hS2
            _ ≤ _ := by gcongr; exact hA2
    refine le_trans (le_of_eq (MeasureTheory.lintegral_congr fun ω => ?_)) (le_trans hChain2 ?_)
    · cases runView pp detProver ω with
      | none => rfl
      | some v0 => exact FinalAux.extractRN2_none_eq pp detProver (Q + boundaryVerQueryBound pp) B v0
    have hSum :
        (Q + 1 : ℝ≥0∞) * (((12 * k2 + 4 : Nat) : ℝ≥0∞) / ((Pasta.p - 1 : Nat) : ℝ≥0∞) +
          (3 : ℝ≥0∞) / (Pasta.p : ℝ≥0∞) + ((2 * k2 + 3 : Nat) : ℝ≥0∞) / (B : ℝ≥0∞)) +
        (Q + 1 : ℝ≥0∞) / (B : ℝ≥0∞) +
        (Q + 1 : ℝ≥0∞) * spartanIOPInteractiveError Pasta.p pp.shapeSecondary +
        ((Q * (Q + 1) : Nat) : ℝ≥0∞) / (2 * (2 ^ 256 : ℝ≥0∞)) +
        ((Q * (Q - 1) : Nat) : ℝ≥0∞) / (2 * (2 ^ 256 : ℝ≥0∞)) +
        (((pp.shapeSecondary.numRoundsX + pp.shapeSecondary.numRoundsY + k2 + 4) * 4 * N_max : Nat) : ℝ≥0∞) / (2 * (2 ^ 256 : ℝ≥0∞)) +
        (Q + 1 : ℝ≥0∞) * (3 / ((Pasta.p - 1 : Nat) : ℝ≥0∞) + 2 / (B : ℝ≥0∞)) =
        (Q + 1 : ℝ≥0∞) *
          ((((12 * k2 + 4 : Nat) : ℝ≥0∞) / ((Pasta.p - 1 : Nat) : ℝ≥0∞) + 3 / ((Pasta.p - 1 : Nat) : ℝ≥0∞)) +
           (3 : ℝ≥0∞) / (Pasta.p : ℝ≥0∞) +
           spartanIOPInteractiveError Pasta.p pp.shapeSecondary +
           (((2 * k2 + 3 : Nat) : ℝ≥0∞) / (B : ℝ≥0∞) + 1 / (B : ℝ≥0∞) + 2 / (B : ℝ≥0∞))) +
        (((Q * (Q + 1) : Nat) : ℝ≥0∞) / (2 * (2 ^ 256 : ℝ≥0∞)) +
         ((Q * (Q - 1) : Nat) : ℝ≥0∞) / (2 * (2 ^ 256 : ℝ≥0∞)) +
         (((pp.shapeSecondary.numRoundsX + pp.shapeSecondary.numRoundsY + k2 + 4) * 4 * N_max : Nat) : ℝ≥0∞) / (2 * (2 ^ 256 : ℝ≥0∞))) := by
      have h1B : (Q + 1 : ℝ≥0∞) / (B : ℝ≥0∞) = (Q + 1 : ℝ≥0∞) * (1 / (B : ℝ≥0∞)) := by rw [mul_one_div]
      rw [h1B]; ring
    rw [hSum]
    gcongr
    · rw [← ENNReal.add_div]; gcongr
      have : ((12 * k2 + 4 : Nat) : ℝ≥0∞) + 3 = ((12 * k2 + 7 : Nat) : ℝ≥0∞) := by push_cast; ring
      rw [this]; exact_mod_cast (by omega : 12 * k2 + 7 ≤ 12 * k2 + 8)
    · rw [← ENNReal.add_div, ← ENNReal.add_div]; gcongr
      have : ((2 * k2 + 3 : Nat) : ℝ≥0∞) + 1 + 2 = ((2 * k2 + 6 : Nat) : ℝ≥0∞) := by push_cast; ring
      rw [this]; exact_mod_cast (by omega : 2 * k2 + 6 ≤ 2 * k2 + 20)
  -- Final assembly via `compressedSNARKTheorem4ROMError_assembly_full`:
  have hAsm := compressedSNARKTheorem4ROMError_assembly_full (Q := Q) pp hk1Le hk2Le
  dsimp only at hAsm
  refine le_trans hExpSplit (le_trans (add_le_add (add_le_add hTerm1 hTerm2) hTerm3) ?_)
  dsimp only [N_max, B]
  refine le_trans (le_of_eq (by ring)) hAsm

end BellaNova.Nova.Protocol.CompositionInternal
