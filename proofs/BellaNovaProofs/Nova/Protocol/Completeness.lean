module

public import BellaNovaProofs.Nova.Protocol.Defs
public import BellaNovaProofs.Nova.Protocol.TranscriptROM
import all BellaNova.Nova.IVC

/-!
# Distributional Completeness of `RecursiveSNARK` and `CompressedSNARK` (`I3`)

Specification and proofs for honest-chain, incremental-step, and accepted-predecessor
distributional completeness of `RecursiveSNARK` and `CompressedSNARK`, the `proveIO` non-zero
blinder guard bound, and full ROM execution completeness.
-/

@[expose] public section

namespace BellaNova.Nova.Protocol

open BellaNova BellaNova.Nova OracleComp OracleSpec
open scoped ENNReal

universe u

/-! ### Top-Level Theorems — Pillar 1: Distributional Completeness, Succinctness & Wire Codec (`I`) -/

private theorem prEvent_prop_eq_one_iff (mp : ProbComp Prop) :
    prEvent mp = 1 ↔ ∀ p ∈ support mp, p := by
  simpa using prEvent_eq_one_iff mp id

private theorem randomRelaxedSeed_uniform_validFor {F : Type} [PrimeField F] [SampleableType F]
    {sh : R1CSShape F} {rnd : RandomRelaxedSeed F}
    (hrnd : rnd ∈ support (RandomRelaxedSeed.uniform F sh.numAux sh.numPub)) :
    RandomRelaxedSeed.ValidFor rnd sh := by
  simp only [RandomRelaxedSeed.uniform, mem_support_bind_iff, support_pure,
    Set.mem_singleton_iff] at hrnd
  rcases hrnd with ⟨W, _, u, _, x, _, rW, _, rE, _, rT, _, rfl⟩
  exact Or.inr ⟨by simp, by simp⟩

private theorem compressRandomness_uniform_validFor
    {shapePrim : R1CSShape VestaFp} {shapeSec : R1CSShape PallasFp}
    {rand : CompressRandomness}
    (hrand : rand ∈ support (CompressRandomness.uniform shapePrim shapeSec)) :
    CompressRandomness.ValidFor rand shapePrim shapeSec := by
  simp only [CompressRandomness.uniform, mem_support_bind_iff, support_pure,
    Set.mem_singleton_iff] at hrand
  rcases hrand with ⟨rTnifs, _, randPrim, hPrim, randSec, hSec, ipaPrim, _, ipaSec, _, rfl⟩
  exact ⟨randomRelaxedSeed_uniform_validFor hPrim, randomRelaxedSeed_uniform_validFor hSec⟩

/-- **Distributional Completeness of `RecursiveSNARK` under uniform `BlindingSchedule`s**:
for any `LawfulStepCircuit step stepSpec`, `CompiledPublicParams step pp`, `ValidNovaGenerators pp`,
and valid `(extraSteps + 1)`-step `ExactHonestStep` trajectory `traj`, sampling independent uniform
`BlindingSchedule.uniform`s and running `RecursiveSNARK.proveSteps` produces a `RecursiveSNARK`
accepted by both `RecursiveSNARK.verify` and `RecursiveSNARK.verifyChecked` with probability `1`. -/
theorem recursiveSNARK_distributional_complete {C : Type u} {arity : Nat} {UserH : Type}
    [StepCircuit VestaFp C arity UserH] {step : C}
    {stepSpec : Spec VestaFp UserH (Vec arity) (Vec arity)}
    {pp : PublicParams arity UserH}
    (hComp : CompiledPublicParams step pp) (hStep : LawfulStepCircuit step stepSpec)
    (hGen : ValidNovaGenerators pp)
    (traj : Nat → Vector VestaFp arity) (advs : Nat → UserH) (extraSteps : Nat)
    (hPre : ∀ j ≤ extraSteps, stepSpec.pre (traj j))
    (hExact : ∀ j ≤ extraSteps, ExactHonestStep step (advs j) (traj j) (traj (j + 1)))
    (hNoWrap : (extraSteps + 1) * 2 ^ nifsChallBits < min Pasta.p Pasta.q) :
    Pr{let ok ← do
         let blinds ← BlindingSchedule.uniformVec (extraSteps + 1)
         let res := RecursiveSNARK.proveSteps pp (traj 0) advs
           (fun j => blinds.toArray.getD j {}) extraSteps
         pure (match res with
           | .ok snark =>
               decide (RecursiveSNARK.verify pp snark (extraSteps + 1) (traj 0) =
                         .ok (traj (extraSteps + 1)) ∧
                       RecursiveSNARK.verifyChecked pp snark (extraSteps + 1) (traj 0) =
                         .ok (traj (extraSteps + 1)))
           | .error _ => false)}[ok = true] = 1 := by
  simp only [prEvent_norm, prEvent_eq_one_iff]
  intro blinds _
  obtain ⟨snark, hok, _, _, hVer, hVerChk⟩ :=
    RecursiveSNARK.proveSteps_complete_exact_of_generators hComp hStep
      hGen.gensPrimary hGen.hPrimary hGen.usizePrimary hGen.orderPrimary
      hGen.gensSecondary hGen.hSecondary hGen.usizeSecondary hGen.orderSecondary
      traj advs (fun j => blinds.toArray.getD j {}) extraSteps hPre hExact hNoWrap
  rw [hok]
  simp [hVer, hVerChk]

/-- **Incremental Step-Extension Distributional Completeness (`S5`, `step_complete_of_verify_exact`)**:
given **any** `recSnark` accepted by `RecursiveSNARK.verify pp recSnark numSteps z0 = .ok zi`
(even one produced by an arbitrary external prover, without assuming `IVCInvariant`) whose
relaxation scalars have 1-step no-wrap slack, extending by one valid `ExactHonestStep` under
`BlindingSchedule.uniform` succeeds and passes `verify` / `verifyChecked` at `numSteps + 1` with
probability `1`. -/
theorem recursiveSNARK_step_distributional_complete {C : Type u} {arity : Nat} {UserH : Type}
    [StepCircuit VestaFp C arity UserH] {step : C}
    {stepSpec : Spec VestaFp UserH (Vec arity) (Vec arity)}
    {pp : PublicParams arity UserH}
    (hComp : CompiledPublicParams step pp) (hStep : LawfulStepCircuit step stepSpec)
    (hGen : ValidNovaGenerators pp)
    {numSteps : Nat} {z0 zi zNext : Vector VestaFp arity} {recSnark : RecursiveSNARK arity}
    (hVer : RecursiveSNARK.verify pp recSnark numSteps z0 = .ok zi)
    (hNoWrap1 : recSnark.rU1.u.toNat + 2 ^ nifsChallBits < min Pasta.p Pasta.q)
    (hNoWrap2 : recSnark.rU2.u.toNat + 2 ^ nifsChallBits < min Pasta.p Pasta.q)
    (hNoWrapNext : (numSteps + 1) * 2 ^ nifsChallBits < min Pasta.p Pasta.q)
    (adv : UserH) (hPre : stepSpec.pre zi) (hExact : ExactHonestStep step adv zi zNext) :
    Pr{let ok ← do
         let blind ← BlindingSchedule.uniform
         pure (match RecursiveSNARK.step pp recSnark adv blind with
           | .ok snark' =>
               decide (RecursiveSNARK.verify pp snark' (numSteps + 1) z0 = .ok zNext ∧
                       RecursiveSNARK.verifyChecked pp snark' (numSteps + 1) z0 = .ok zNext)
           | .error _ => false)}[ok = true] = 1 := by
  simp only [prEvent_norm, prEvent_eq_one_iff]
  intro blind _
  obtain ⟨snark', hok, _, hV, hVC⟩ :=
    RecursiveSNARK.step_complete_of_verify_exact_of_generators hComp hStep hGen
      hVer hNoWrap1 hNoWrap2 hNoWrapNext adv hPre hExact blind
  simp [hok, hV, hVC]

/-- **Distributional Completeness of `CompressedSNARK` from Any Verified `RecursiveSNARK` (`S5`)**:
given **any** `recSnark` accepted by `RecursiveSNARK.verify pp recSnark numSteps z0 = .ok zi` with
1-step Secondary `u` no-wrap slack `recSnark.rU2.u.toNat + 2^128 < min(p, q)`, compressing under
`CompressRandomness.uniform` produces a `CompressedSNARK` accepted by `verify` and `verifyChecked`
with output `.ok zi` with probability `1`. -/
theorem compressedSNARK_of_verify_distributional_complete {arity : Nat} {UserH : Type}
    {pp : PublicParams arity UserH}
    (hGen : ValidNovaCompressionGenerators pp)
    {numSteps : Nat} {z0 zi : Vector VestaFp arity} {recSnark : RecursiveSNARK arity}
    (hVer : RecursiveSNARK.verify pp recSnark numSteps z0 = .ok zi)
    (hNoWrap2 : recSnark.rU2.u.toNat + 2 ^ nifsChallBits < min Pasta.p Pasta.q) :
    Pr{let ok ← do
         let rand ← CompressRandomness.uniform pp.shapePrimary pp.shapeSecondary
         pure (match CompressedSNARK.prove pp recSnark rand with
           | .ok proof =>
               decide (CompressedSNARK.verify pp proof numSteps z0 = .ok zi ∧
                       CompressedSNARK.verifyChecked pp proof numSteps z0 = .ok zi)
           | .error _ => false)}[ok = true] = 1 := by
  obtain ⟨hvp, rfl⟩ := (RecursiveSNARK.verify_eq_ok_iff pp recSnark numSteps z0 zi).mp hVer
  simp only [prEvent_norm, prEvent_eq_one_iff]
  intro rand hrand
  obtain ⟨proof, hPrf, _, hV, hVC⟩ :=
    CompressedSNARK.prove_complete_of_verify_generators hGen hVer hNoWrap2 rand
      (compressRandomness_uniform_validFor hrand)
  rw [hPrf, ← hvp.step_eq, ← hvp.z0_eq]
  simp [hV, hVC]

/-- **End-to-End Trajectory Distributional Completeness of `CompressedSNARK`**:
honest `RecursiveSNARK.proveSteps` + `CompressedSNARK.prove` accepts under `CompressedSNARK.verify`
and `CompressedSNARK.verifyChecked` with output `.ok (traj (extraSteps + 1))` with probability `1`. -/
theorem compressedSNARK_distributional_complete {C : Type u} {arity : Nat} {UserH : Type}
    [StepCircuit VestaFp C arity UserH] {step : C}
    {stepSpec : Spec VestaFp UserH (Vec arity) (Vec arity)}
    {pp : PublicParams arity UserH}
    (hComp : CompiledPublicParams step pp) (hStep : LawfulStepCircuit step stepSpec)
    (hGen : ValidNovaCompressionGenerators pp)
    (traj : Nat → Vector VestaFp arity) (advs : Nat → UserH) (extraSteps : Nat)
    (hPre : ∀ j ≤ extraSteps, stepSpec.pre (traj j))
    (hExact : ∀ j ≤ extraSteps, ExactHonestStep step (advs j) (traj j) (traj (j + 1)))
    (hNoWrap : (extraSteps + 1) * 2 ^ nifsChallBits < min Pasta.p Pasta.q) :
    Pr{let ok ← do
         let blinds ← BlindingSchedule.uniformVec (extraSteps + 1)
         let rand ← CompressRandomness.uniform pp.shapePrimary pp.shapeSecondary
         let res : Except String Bool := do
           let recSnark ← RecursiveSNARK.proveSteps pp (traj 0) advs
             (fun j => blinds.toArray.getD j {}) extraSteps
           let proof ← CompressedSNARK.prove pp recSnark rand
           pure (decide (CompressedSNARK.verify pp proof (extraSteps + 1) (traj 0) =
                           .ok (traj (extraSteps + 1)) ∧
                         CompressedSNARK.verifyChecked pp proof (extraSteps + 1) (traj 0) =
                           .ok (traj (extraSteps + 1))))
         pure (res.toOption.getD false)}[ok = true] = 1 := by
  rw [prEvent_prop_eq_one_iff]
  intro ok hok
  simp only [mem_support_bind_iff, map_pure, support_pure, Set.mem_singleton_iff] at hok
  rcases hok with ⟨blinds, _, rand, hrand, rfl⟩
  obtain ⟨recSnark, proof, hRecOk, hCompOk, _, _, hVerOk, hVerChkOk⟩ :=
    CompressedSNARK.proveSteps_complete_of_generators hComp hStep hGen.isValidForCompression
      hGen.gensPrimary hGen.hPrimary hGen.usizePrimary hGen.orderPrimary
      hGen.gensSecondary hGen.hSecondary hGen.usizeSecondary hGen.orderSecondary
      hGen.uPallas hGen.uVesta traj advs (fun j => blinds.toArray.getD j {})
      extraSteps hPre hExact hNoWrap rand (compressRandomness_uniform_validFor hrand)
  rw [hRecOk]
  simp [hCompOk, hVerOk, hVerChkOk, Except.toOption]

private theorem except_bind_eq_ok_iff {ε α β : Type} (x : Except ε α) (f : α → Except ε β)
    (b : β) : (x >>= f) = .ok b ↔ ∃ a, x = .ok a ∧ f a = .ok b := by
  cases x <;> simp [bind, Except.bind]

private theorem ite_error_eq_ok {c : Prop} [Decidable c] {ε α : Type} {e : ε}
    {k : Except ε α} {a : α} :
    (if c then Except.error e else k) = .ok a → ¬ c ∧ k = .ok a := by
  by_cases hc : c <;> simp [hc]

private theorem proveStep_blinding_fields {arity : Nat} {UserH : Type}
    (pp : PublicParams arity UserH) (prev : Option (RecursiveSNARK arity))
    (z0 : Vector VestaFp arity) (userAdvice : UserH) (blinding : BlindingSchedule)
    {zNext? : Option (Vector VestaFp arity)} {snark : RecursiveSNARK arity}
    (hok : RecursiveSNARK.proveStep pp prev z0 userAdvice blinding zNext? = .ok snark) :
    snark.ri1 = blinding.rNext1 ∧ snark.ri2 = blinding.rNext2 ∧
      snark.l_w2.rW = blinding.rW2 := by
  cases prev with
  | none =>
    simp only [RecursiveSNARK.proveStep, throw, throwThe, MonadExceptOf.throw] at hok
    repeat (first
      | exact (by cases hok; exact ⟨rfl, rfl, rfl⟩)
      | (have h1 := ite_error_eq_ok hok; rcases h1 with ⟨_, hok⟩)
      | (rw [except_bind_eq_ok_iff] at hok; rcases hok with ⟨_, _, hok⟩))
  | some s =>
    simp only [RecursiveSNARK.proveStep, throw, throwThe, MonadExceptOf.throw] at hok
    repeat (first
      | exact (by cases hok; exact ⟨rfl, rfl, rfl⟩)
      | (have h1 := ite_error_eq_ok hok; rcases h1 with ⟨_, hok⟩)
      | (rw [except_bind_eq_ok_iff] at hok; rcases hok with ⟨_, _, hok⟩))

private theorem proveSteps_blinding_fields {arity : Nat} {UserH : Type}
    (pp : PublicParams arity UserH) (z0 : Vector VestaFp arity)
    (advs : Nat → UserH) (blinds : Nat → BlindingSchedule) :
    ∀ (extraSteps : Nat) {snark : RecursiveSNARK arity},
    RecursiveSNARK.proveSteps pp z0 advs blinds extraSteps = .ok snark →
    snark.ri1 = (blinds extraSteps).rNext1 ∧
    snark.ri2 = (blinds extraSteps).rNext2 ∧
    snark.l_w2.rW = (blinds extraSteps).rW2
  | 0, _, hok => by
    rw [RecursiveSNARK.proveSteps, RecursiveSNARK.init] at hok
    exact proveStep_blinding_fields pp none z0 (advs 0) (blinds 0) hok
  | m + 1, _, hok => by
    rw [RecursiveSNARK.proveSteps, except_bind_eq_ok_iff] at hok
    rcases hok with ⟨prev, _, hstep⟩
    rw [RecursiveSNARK.step] at hstep
    exact proveStep_blinding_fields pp (some prev) prev.z0 (advs (m + 1)) (blinds (m + 1)) hstep

private theorem vector_push_toArray_getD {α : Type} {n : Nat} (v : Vector α n) (b d : α) :
    (v.push b).toArray.getD n d = b := by
  rcases v with ⟨arr, hsz⟩
  subst hsz
  simp [Array.getD]

private theorem probComp_prEvent_true {α : Type} (mx : ProbComp α) :
    Pr{let _ ← mx}[True] = 1 := by
  rw [prEvent_eq_one_iff]; intro _ _; trivial

private theorem prEvent_bind_unused {α β : Type} (mx : ProbComp α) (my : ProbComp β)
    (p : α → Prop) :
    Pr{let x ← mx; let _ ← my}[p x] = Pr{let x ← mx}[p x] := by
  let : MeasurableSpace α := ⊤
  rw [prEvent_bind_of_discrete]
  conv_rhs => rw [← bind_pure mx, prEvent_bind_eq_lintegral_of_discrete mx pure p]
  congr 1; funext x
  by_cases hx : p x <;>
    simp [prEvent_const_of_lossless, prEvent_const_of_not, hx]

private theorem prEvent_blinding_uniform_rNext1_zero :
    Pr{let b ← BlindingSchedule.uniform}[b.rNext1 = 0] = 1 / (Pasta.q : ℝ≥0∞) := by
  unfold BlindingSchedule.uniform
  simp only [prEvent_norm, OracleComp.prEvent_bind_const]
  rw [prEvent_bind_unused ($ᵗ VestaFp) ($ᵗ PallasFp) (fun r => r = 0)]
  rw [SampleableType.prEvent_uniformSample_eq_singleton, card_vestaFp, one_div]

private theorem prEvent_blinding_uniform_rNext2_zero :
    Pr{let b ← BlindingSchedule.uniform}[b.rNext2 = 0] = 1 / (Pasta.p : ℝ≥0∞) := by
  unfold BlindingSchedule.uniform
  simp only [prEvent_norm, OracleComp.prEvent_bind_const]
  rw [SampleableType.prEvent_uniformSample_eq_singleton, card_pallasFp, one_div]

private theorem prEvent_blinding_uniform_rW2_zero :
    Pr{let b ← BlindingSchedule.uniform}[b.rW2 = 0] = 1 / (Pasta.p : ℝ≥0∞) := by
  let : MeasurableSpace PallasFp := ⊤
  unfold BlindingSchedule.uniform
  simp only [prEvent_norm, OracleComp.prEvent_bind_const]
  rw [prEvent_bind_of_discrete]
  simp only [OracleComp.prEvent_bind_const]
  have h : (fun x : PallasFp => Pr{let _ ← $ᵗ PallasFp}[x = 0]) =
      fun x => Pr{let r ← (pure x : ProbComp PallasFp)}[r = 0] := by
    funext x
    by_cases hx : x = 0
    · rw [prEvent_const_of_lossless ($ᵗ PallasFp) (probComp_prEvent_true _) hx]
      exact ((prEvent_eq_one_iff (pure x) (fun r => r = 0)).mpr (by simpa using hx)).symm
    · rw [prEvent_const_of_not ($ᵗ PallasFp) hx]
      exact ((prEvent_eq_zero_iff (pure x) (fun r => r = 0)).mpr (by simpa using hx)).symm
  rw [h, ← prEvent_bind_eq_lintegral_of_discrete ($ᵗ PallasFp) pure (fun r => r = 0)]
  simp only [bind_pure]
  rw [SampleableType.prEvent_uniformSample_eq_singleton, card_pallasFp, one_div]

private theorem proveIO_guard_complement_le {C : Type u} {arity : Nat} {UserH : Type}
    [StepCircuit VestaFp C arity UserH] {step : C}
    {stepSpec : Spec VestaFp UserH (Vec arity) (Vec arity)}
    {pp : PublicParams arity UserH}
    (hComp : CompiledPublicParams step pp) (hStep : LawfulStepCircuit step stepSpec)
    (hGen : ValidNovaCompressionGenerators pp)
    (traj : Nat → Vector VestaFp arity) (advs : Nat → UserH) (extraSteps : Nat)
    (hPre : ∀ j ≤ extraSteps, stepSpec.pre (traj j))
    (hExact : ∀ j ≤ extraSteps, ExactHonestStep step (advs j) (traj j) (traj (j + 1)))
    (hNoWrap : (extraSteps + 1) * 2 ^ nifsChallBits < min Pasta.p Pasta.q)
    (blindsGen : ProbComp (Vector BlindingSchedule (extraSteps + 1))) :
    let rw1ZeroProb : ℝ≥0∞ :=
      Pr{let z ← do
           let blinds ← blindsGen
           pure (match RecursiveSNARK.proveSteps pp (traj 0) advs
                   (fun j => blinds.toArray.getD j {}) extraSteps with
             | .ok recSnark => recSnark.rW1.rW == 0
             | .error _ => false)}[z = true]
    let runGuard : ProbComp Bool := do
      let blinds ← blindsGen
      let rand ← CompressRandomness.uniform pp.shapePrimary pp.shapeSecondary
      let res : Except String Bool := do
        let recSnark ← RecursiveSNARK.proveSteps pp (traj 0) advs
          (fun j => blinds.toArray.getD j {}) extraSteps
        if recSnark.ri1 == 0 || recSnark.ri2 == 0 ||
            recSnark.rW1.rW == 0 || recSnark.l_w2.rW == 0 then
          throw "unblinded"
        let proof ← CompressedSNARK.prove pp recSnark rand
        let out ← CompressedSNARK.verifyChecked pp proof (extraSteps + 1) (traj 0)
        pure (decide (out = traj (extraSteps + 1)))
      pure (res.toOption.getD false)
    Pr{let ok ← runGuard}[¬ (ok = true)] ≤
      Pr{let blinds ← blindsGen}[
        (blinds.toArray.getD extraSteps {}).rNext1 = 0 ∨
        (blinds.toArray.getD extraSteps {}).rNext2 = 0 ∨
        (blinds.toArray.getD extraSteps {}).rW2 = 0] + rw1ZeroProb := by
  intro rw1ZeroProb runGuard
  let badFields : Vector BlindingSchedule (extraSteps + 1) → Prop := fun blinds =>
    (blinds.toArray.getD extraSteps {}).rNext1 = 0 ∨
    (blinds.toArray.getD extraSteps {}).rNext2 = 0 ∨
    (blinds.toArray.getD extraSteps {}).rW2 = 0
  let rw1ZeroPred : Vector BlindingSchedule (extraSteps + 1) → Prop := fun blinds =>
    (match RecursiveSNARK.proveSteps pp (traj 0) advs
        (fun j => blinds.toArray.getD j {}) extraSteps with
      | .ok recSnark => recSnark.rW1.rW == 0
      | .error _ => false) = true
  have h1 : Pr{let ok ← runGuard}[¬ (ok = true)] ≤
      Pr{let blinds ← blindsGen}[badFields blinds ∨ rw1ZeroPred blinds] := by
    let : MeasurableSpace (Vector BlindingSchedule (extraSteps + 1)) := ⊤
    dsimp only [runGuard]
    simp only [prEvent_norm]
    rw [prEvent_bind_of_discrete]
    conv_rhs =>
      rw [← bind_pure blindsGen,
        prEvent_bind_eq_lintegral_of_discrete blindsGen pure (fun b => badFields b ∨ rw1ZeroPred b)]
    refine MeasureTheory.lintegral_mono fun blinds => ?_
    by_cases hbad : badFields blinds ∨ rw1ZeroPred blinds
    · refine (prEvent_le_one _).trans (le_of_eq ?_)
      simp [hbad, prEvent_norm]
    · refine le_trans (le_of_eq ?_) zero_le
      rw [prEvent_eq_zero_iff]
      intro rand hrand hne
      apply hbad
      obtain ⟨recSnark, proof, hRecOk, hCompOk, _, _, _, hVerChkOk⟩ :=
        CompressedSNARK.proveSteps_complete_of_generators hComp hStep hGen.isValidForCompression
          hGen.gensPrimary hGen.hPrimary hGen.usizePrimary hGen.orderPrimary
          hGen.gensSecondary hGen.hSecondary hGen.usizeSecondary hGen.orderSecondary
          hGen.uPallas hGen.uVesta traj advs (fun j => blinds.toArray.getD j {})
          extraSteps hPre hExact hNoWrap rand (compressRandomness_uniform_validFor hrand)
      have hFields := proveSteps_blinding_fields pp (traj 0) advs
        (fun j => blinds.toArray.getD j {}) extraSteps hRecOk
      by_contra hnb
      simp only [not_or, badFields, rw1ZeroPred, hRecOk, beq_iff_eq] at hnb
      have hguard : (recSnark.ri1 == 0 || recSnark.ri2 == 0 ||
          recSnark.rW1.rW == 0 || recSnark.l_w2.rW == 0) = false := by
        simp only [hFields.1, hFields.2.1, hFields.2.2, Bool.or_eq_false_iff,
          beq_eq_false_iff_ne, ne_eq, hnb, not_false_eq_true, and_self]
      apply hne
      rw [hRecOk]
      simp [Bind.bind, Except.bind, hguard, hCompOk, hVerChkOk, Except.toOption]
  have h2 : Pr{let blinds ← blindsGen}[badFields blinds ∨ rw1ZeroPred blinds] ≤
      Pr{let blinds ← blindsGen}[badFields blinds] + rw1ZeroProb := by
    refine (prEvent_or_le blindsGen badFields rw1ZeroPred).trans_eq ?_
    simp only [rw1ZeroProb, prEvent_norm, rw1ZeroPred]
  exact h1.trans h2

private theorem one_sub_le_of_add_not_eq_one {α : Type} (mx : ProbComp α) (p : α → Prop)
    {ε : ℝ≥0∞} (hle : Pr{let x ← mx}[¬ p x] ≤ ε) :
    1 - ε ≤ Pr{let x ← mx}[p x] := by
  refine tsub_le_iff_right.mpr ?_
  have hsum : Pr{let x ← mx}[p x] + Pr{let x ← mx}[¬ p x] = 1 := by
    rw [prEvent_add_prEvent_not_eq_prEvent_true, probComp_prEvent_true]
  calc
    (1 : ℝ≥0∞) = Pr{let x ← mx}[p x] + Pr{let x ← mx}[¬ p x] := hsum.symm
    _ ≤ Pr{let x ← mx}[p x] + ε := add_le_add le_rfl hle

/-- **`CompressedSNARK.proveIO` non-zero blinding guard (`AUD-41`) acceptance bound (`Finding 13`)**:
`proveIO` checks `ri1 ≠ 0 ∧ ri2 ≠ 0 ∧ rW1.rW ≠ 0 ∧ l_w2.rW ≠ 0`. While `(ri1, ri2, l_w2.rW)` are
fresh final-step blinding scalars (`Pr[any = 0] ≤ 1 / Pasta.q + 2 / Pasta.p` under `uniformVec`,
and `0` under `uniformNonZeroVec`), `recSnark.rW1.rW` is the NIFS-folded linear combination
`rW1_prev + r_N * b_last.rW1` whose challenge `r_N` depends on `commW1_N` via deterministic
Poseidon. Subtracting the explicit `rW1.rW = 0` event gives an exact unconditional bound across
all step counts `extraSteps`. -/
theorem compressedSNARK_proveIO_guard_distributional_complete
    {C : Type u} {arity : Nat} {UserH : Type}
    [StepCircuit VestaFp C arity UserH] {step : C}
    {stepSpec : Spec VestaFp UserH (Vec arity) (Vec arity)}
    {pp : PublicParams arity UserH}
    (hComp : CompiledPublicParams step pp) (hStep : LawfulStepCircuit step stepSpec)
    (hGen : ValidNovaCompressionGenerators pp)
    (traj : Nat → Vector VestaFp arity) (advs : Nat → UserH) (extraSteps : Nat)
    (hPre : ∀ j ≤ extraSteps, stepSpec.pre (traj j))
    (hExact : ∀ j ≤ extraSteps, ExactHonestStep step (advs j) (traj j) (traj (j + 1)))
    (hNoWrap : (extraSteps + 1) * 2 ^ nifsChallBits < min Pasta.p Pasta.q) :
    let rw1ZeroProb (blindsGen : ProbComp (Vector BlindingSchedule (extraSteps + 1))) : ℝ≥0∞ :=
      Pr{let z ← do
           let blinds ← blindsGen
           pure (match RecursiveSNARK.proveSteps pp (traj 0) advs
                   (fun j => blinds.toArray.getD j {}) extraSteps with
             | .ok recSnark => recSnark.rW1.rW == 0
             | .error _ => false)}[z = true]
    let runGuard (blindsGen : ProbComp (Vector BlindingSchedule (extraSteps + 1))) : ProbComp Bool := do
      let blinds ← blindsGen
      let rand ← CompressRandomness.uniform pp.shapePrimary pp.shapeSecondary
      let res : Except String Bool := do
        let recSnark ← RecursiveSNARK.proveSteps pp (traj 0) advs
          (fun j => blinds.toArray.getD j {}) extraSteps
        if recSnark.ri1 == 0 || recSnark.ri2 == 0 ||
            recSnark.rW1.rW == 0 || recSnark.l_w2.rW == 0 then
          throw "unblinded"
        let proof ← CompressedSNARK.prove pp recSnark rand
        let out ← CompressedSNARK.verifyChecked pp proof (extraSteps + 1) (traj 0)
        pure (decide (out = traj (extraSteps + 1)))
      pure (res.toOption.getD false)
    (1 - (1 / (Pasta.q : ℝ≥0∞) + 2 / (Pasta.p : ℝ≥0∞) +
        rw1ZeroProb (BlindingSchedule.uniformVec (extraSteps + 1))) ≤
      Pr{let ok ← runGuard (BlindingSchedule.uniformVec (extraSteps + 1))}[ok = true]) ∧
    (1 - rw1ZeroProb (BlindingSchedule.uniformNonZeroVec (extraSteps + 1)) ≤
      Pr{let ok ← runGuard (BlindingSchedule.uniformNonZeroVec (extraSteps + 1))}[ok = true]) := by
  intro rw1ZeroProb runGuard
  refine ⟨one_sub_le_of_add_not_eq_one _ _ ?_, one_sub_le_of_add_not_eq_one _ _ ?_⟩
  · refine (proveIO_guard_complement_le hComp hStep hGen traj advs extraSteps
      hPre hExact hNoWrap _).trans (add_le_add ?_ le_rfl)
    have hLast : ∀ (p : BlindingSchedule → Prop),
        Pr{let blinds ← BlindingSchedule.uniformVec (extraSteps + 1)}[
          p (blinds.toArray.getD extraSteps {})] =
          Pr{let b ← BlindingSchedule.uniform}[p b] := by
      intro p
      simp only [BlindingSchedule.uniformVec, prEvent_norm, vector_push_toArray_getD,
        OracleComp.prEvent_bind_const]
    calc
      Pr{let blinds ← BlindingSchedule.uniformVec (extraSteps + 1)}[
          (blinds.toArray.getD extraSteps {}).rNext1 = 0 ∨
          (blinds.toArray.getD extraSteps {}).rNext2 = 0 ∨
          (blinds.toArray.getD extraSteps {}).rW2 = 0]
          ≤ Pr{let blinds ← BlindingSchedule.uniformVec (extraSteps + 1)}[
              (blinds.toArray.getD extraSteps {}).rNext1 = 0] +
            (Pr{let blinds ← BlindingSchedule.uniformVec (extraSteps + 1)}[
              (blinds.toArray.getD extraSteps {}).rNext2 = 0] +
             Pr{let blinds ← BlindingSchedule.uniformVec (extraSteps + 1)}[
              (blinds.toArray.getD extraSteps {}).rW2 = 0]) := by
            refine (prEvent_or_le _ _ _).trans (add_le_add le_rfl (prEvent_or_le _ _ _))
      _ = 1 / (Pasta.q : ℝ≥0∞) + 2 / (Pasta.p : ℝ≥0∞) := by
            rw [hLast (fun b => b.rNext1 = 0), hLast (fun b => b.rNext2 = 0),
              hLast (fun b => b.rW2 = 0),
              prEvent_blinding_uniform_rNext1_zero,
              prEvent_blinding_uniform_rNext2_zero,
              prEvent_blinding_uniform_rW2_zero,
              ← ENNReal.add_div, one_add_one_eq_two]
  · refine (proveIO_guard_complement_le hComp hStep hGen traj advs extraSteps
      hPre hExact hNoWrap _).trans ?_
    have hNZ : Pr{let blinds ← BlindingSchedule.uniformNonZeroVec (extraSteps + 1)}[
        (blinds.toArray.getD extraSteps {}).rNext1 = 0 ∨
        (blinds.toArray.getD extraSteps {}).rNext2 = 0 ∨
        (blinds.toArray.getD extraSteps {}).rW2 = 0] = 0 := by
      rw [prEvent_eq_zero_iff]
      intro blinds hblinds
      simp only [BlindingSchedule.uniformNonZeroVec, BlindingSchedule.uniformNonZero,
        mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at hblinds
      rcases hblinds with
        ⟨prefixVec, _, b, ⟨_, _, _, _, rW2, _, _, _, rN1, _, rN2, _, rfl⟩, rfl⟩
      simp only [vector_push_toArray_getD, Units.ne_zero, not_false_eq_true, or_self]
    rw [hNZ, zero_add]

/-! ### Full-ROM Completeness Helpers (`evalWithAnswerFn`) -/

private theorem evalWithAnswerFn_liftM_sha256 {α : Type}
    (f : QueryImpl NovaROSpec Id) (oa : OracleComp Sha256ROSpec α) :
    evalWithAnswerFn f (liftM oa : OracleComp NovaROSpec α) =
      evalWithAnswerFn (⟨fun q => f (.inl q)⟩ : QueryImpl Sha256ROSpec Id) oa := by
  change simulateQ f (liftComp oa NovaROSpec) = simulateQ (⟨fun q => f (.inl q)⟩ : QueryImpl Sha256ROSpec Id) oa
  rw [liftComp_def]
  apply QueryImpl.simulateQ_simulateQ_eq_of_apply
  intro q
  change simulateQ f (liftM (NovaROSpec.query (.inl q))) = f (.inl q)
  rw [show simulateQ f (liftM (NovaROSpec.query (.inl q))) =
      evalWithAnswerFn f (liftM (NovaROSpec.query (.inl q))) from rfl,
    evalWithAnswerFn_liftM_query]

private theorem evalWithAnswerFn_liftM_nifs {α : Type}
    (f : QueryImpl NovaROSpec Id)
    (oa : OracleComp (PallasNIFSROSpec + VestaNIFSROSpec) α) :
    evalWithAnswerFn f (liftM oa : OracleComp NovaROSpec α) =
      evalWithAnswerFn (⟨fun q => f (.inr q)⟩ :
        QueryImpl (PallasNIFSROSpec + VestaNIFSROSpec) Id) oa := by
  change simulateQ f (liftComp oa NovaROSpec) = _
  rw [liftComp_def]
  apply QueryImpl.simulateQ_simulateQ_eq_of_apply
  intro q
  change evalWithAnswerFn f (liftM (NovaROSpec.query (.inr q))) = f (.inr q)
  exact evalWithAnswerFn_liftM_query f (.inr q)

private theorem evalWithAnswerFn_vestaNIFS_query
    (f : QueryImpl NovaROSpec Id) (inp : CycleNovaNIFSInput 2 4 VestaFp) :
    evalWithAnswerFn f
      (liftM (VestaNIFSROSpec.query inp :
        OracleComp (PallasNIFSROSpec + VestaNIFSROSpec) VestaFp) :
        OracleComp NovaROSpec VestaFp) =
      f (.inr (.inr inp)) := by
  rw [evalWithAnswerFn_liftM_nifs]
  let fNifs : QueryImpl (PallasNIFSROSpec + VestaNIFSROSpec) Id := ⟨fun q => f (.inr q)⟩
  let q0 : OracleComp VestaNIFSROSpec VestaFp := VestaNIFSROSpec.query inp
  change simulateQ fNifs (liftComp q0 (PallasNIFSROSpec + VestaNIFSROSpec)) = f (.inr (.inr inp))
  rw [liftComp_def]
  change evalWithAnswerFn fNifs (liftM ((PallasNIFSROSpec + VestaNIFSROSpec).query (.inr inp))) = _
  rw [evalWithAnswerFn_liftM_query]

private theorem evalWithAnswerFn_romSampleFromBase_nonZero {F : Type} [Zero F]
    (fSha : QueryImpl Sha256ROSpec Id)
    (modLimbs : Limbs4) (ofCanonical : Limbs4 → F) (fallback : F) (hfb : fallback ≠ 0)
    (hof : ∀ l, Limbs4.lt l modLimbs = true → limbs4IsZero l = false → ofCanonical l ≠ 0)
    (domainTag : String) (seed : Digest32) (ctr : UInt64) (rem : Nat) :
    (evalWithAnswerFn fSha
      (romSampleFromBase modLimbs ofCanonical fallback true domainTag seed ctr rem)).1 ≠ 0 := by
  induction rem generalizing ctr with
  | zero => exact hfb
  | succ rem ih =>
    unfold romSampleFromBase
    rw [evalWithAnswerFn_bind, evalWithAnswerFn_liftM_query]
    dsimp only
    split_ifs with h
    · simp only [Bool.and_eq_true, Bool.not_true, Bool.false_or, Bool.not_eq_true'] at h
      rw [evalWithAnswerFn_pure]
      exact hof _ h.1 h.2
    · exact ih (ctr + 1)

private theorem evalWithAnswerFn_romSampleArrayFromBase_size {F : Type}
    (fSha : QueryImpl Sha256ROSpec Id)
    (modLimbs : Limbs4) (ofCanonical : Limbs4 → F) (fallback : F)
    (domainTag : String) (seed : Digest32) (initCtr : UInt64) (n : Nat) :
    (evalWithAnswerFn fSha
      (romSampleArrayFromBase modLimbs ofCanonical fallback domainTag seed initCtr n)).1.size = n := by
  induction n with
  | zero => simp [romSampleArrayFromBase, evalWithAnswerFn_pure]
  | succ m ih =>
    unfold romSampleArrayFromBase
    rw [evalWithAnswerFn_bind, evalWithAnswerFn_bind, evalWithAnswerFn_pure]
    simpa [Array.size_push] using ih

private theorem montCanonical_ne_zero {p : Nat} [Fact (Nat.Prime p)]
    (modL r2L : Limbs4) (negInv : UInt64)
    (hp2 : 2 < p) (hmod : modL.toNat = p) (hmodLt : modL.toNat < 2 ^ 255)
    (hr2Lt : r2L.toNat < p) (hr2 : r2L.toNat = 2 ^ 256 * 2 ^ 256 % p)
    (hneg : negInv.toNat * modL.l0.toNat % 2 ^ 64 = 2 ^ 64 - 1)
    {l : Limbs4} (hlt : Limbs4.lt l modL = true) (hnz : limbs4IsZero l = false) :
    ((Limbs4.montMul modL negInv l r2L).toNat : ZMod p) * (2 ^ 256 : ZMod p)⁻¹ ≠ 0 := by
  have hltp : l.toNat < p := hmod ▸ (Limbs4.lt_iff l modL).mp hlt
  have hlne : l ≠ Limbs4.zero := fun h => by
    have : limbs4IsZero l = true := by rw [h]; decide
    rw [this] at hnz; cases hnz
  have hmul := Limbs4.montMul_toZMod hmodLt (hmod ▸ hr2Lt) hneg (a := l)
  rw [hmod] at hmul
  have hR : (2 ^ 256 : ZMod p) ≠ 0 := pow_ne_zero _ fun h2 => by
    have := Nat.le_of_dvd (by decide) ((ZMod.natCast_eq_zero_iff 2 p).mp (by simpa using h2))
    omega
  have hr2z : (r2L.toNat : ZMod p) = (2 ^ 256 : ZMod p) * (2 ^ 256 : ZMod p) := by
    rw [hr2, ZMod.natCast_mod, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
  have heq : ((Limbs4.montMul modL negInv l r2L).toNat : ZMod p) * (2 ^ 256 : ZMod p)⁻¹ =
      (l.toNat : ZMod p) := by
    have h1 := congrArg (· * ((2 ^ 256 : ZMod p)⁻¹ * (2 ^ 256 : ZMod p)⁻¹)) hmul
    rw [hr2z] at h1
    have hL : ((Limbs4.montMul modL negInv l r2L).toNat : ZMod p) * (2 ^ 256 : ZMod p) *
        ((2 ^ 256 : ZMod p)⁻¹ * (2 ^ 256 : ZMod p)⁻¹) =
        ((Limbs4.montMul modL negInv l r2L).toNat : ZMod p) * (2 ^ 256 : ZMod p)⁻¹ := by
      rw [mul_assoc, ← mul_assoc (2 ^ 256 : ZMod p), mul_inv_cancel₀ hR, one_mul]
    have hR' : (l.toNat : ZMod p) * ((2 ^ 256 : ZMod p) * (2 ^ 256 : ZMod p)) *
        ((2 ^ 256 : ZMod p)⁻¹ * (2 ^ 256 : ZMod p)⁻¹) = (l.toNat : ZMod p) := by
      calc _ = (l.toNat : ZMod p) * (((2 ^ 256 : ZMod p) * (2 ^ 256 : ZMod p)⁻¹) *
                ((2 ^ 256 : ZMod p) * (2 ^ 256 : ZMod p)⁻¹)) := by ring
           _ = (l.toNat : ZMod p) := by rw [mul_inv_cancel₀ hR, one_mul, mul_one]
    rwa [hL, hR'] at h1
  rw [heq]; intro hz
  exact hlne (Limbs4.toNat_injective (by
    simpa [Limbs4.toNat_zero] using
      Nat.eq_zero_of_dvd_of_lt ((ZMod.natCast_eq_zero_iff l.toNat p).mp hz) hltp))

private theorem evalWithAnswerFn_squeezeNonZero_vesta
    (fSha : QueryImpl Sha256ROSpec Id) (tr : ROTranscript) (label : String) :
    (evalWithAnswerFn fSha (vestaROTranscriptOps.squeezeNonZero tr label)).1 ≠ 0 := by
  unfold vestaROTranscriptOps ROTranscript.squeezeWith
  rw [evalWithAnswerFn_bind, evalWithAnswerFn_bind, evalWithAnswerFn_pure]
  refine evalWithAnswerFn_romSampleFromBase_nonZero fSha Pasta.qLimbs vestaOfCanonicalLimbs4
    VestaFp.one (by decide) (fun l hlt hnz h0 => ?_) _ _ 0 transcriptSqueezeMaxAttempts
  have hz : (vestaOfCanonicalLimbs4 l).toZMod = 0 := by rw [h0]; exact VestaFp.toZMod_zero
  rw [VestaFp.toZMod_eq] at hz
  exact montCanonical_ne_zero Pasta.qLimbs Pasta.qR2Mod Pasta.qNegInv
    Pasta.two_lt_q_fact.out Pasta.qLimbs_toNat Pasta.qLimbs_lt
    Pasta.qR2Mod_lt Pasta.qR2Mod_toNat (by decide) hlt hnz hz

private theorem evalWithAnswerFn_squeezeNonZero_pallas
    (fSha : QueryImpl Sha256ROSpec Id) (tr : ROTranscript) (label : String) :
    (evalWithAnswerFn fSha (pallasROTranscriptOps.squeezeNonZero tr label)).1 ≠ 0 := by
  unfold pallasROTranscriptOps ROTranscript.squeezeWith
  rw [evalWithAnswerFn_bind, evalWithAnswerFn_bind, evalWithAnswerFn_pure]
  refine evalWithAnswerFn_romSampleFromBase_nonZero fSha Pasta.pLimbs pallasOfCanonicalLimbs4
    PallasFp.one (by decide) (fun l hlt hnz h0 => ?_) _ _ 0 transcriptSqueezeMaxAttempts
  have hz : (pallasOfCanonicalLimbs4 l).toZMod = 0 := by rw [h0]; exact PallasFp.toZMod_zero
  rw [PallasFp.toZMod_eq] at hz
  exact montCanonical_ne_zero Pasta.pLimbs Pasta.pR2Mod Pasta.pNegInv
    Pasta.two_lt_p_fact.out Pasta.pLimbs_toNat Pasta.pLimbs_lt
    Pasta.pR2Mod_lt Pasta.pR2Mod_toNat (by decide) hlt hnz hz

private theorem evalWithAnswerFn_squeezeArray_vesta
    (fSha : QueryImpl Sha256ROSpec Id) (tr : ROTranscript) (label : String) (n : Nat) :
    (evalWithAnswerFn fSha (vestaROTranscriptOps.squeezeArray tr label n)).1.size = n := by
  unfold vestaROTranscriptOps ROTranscript.squeezeArrayWith
  rw [evalWithAnswerFn_bind, evalWithAnswerFn_bind, evalWithAnswerFn_pure]
  exact evalWithAnswerFn_romSampleArrayFromBase_size fSha _ _ _ _ _ 0 n

private theorem evalWithAnswerFn_squeezeArray_pallas
    (fSha : QueryImpl Sha256ROSpec Id) (tr : ROTranscript) (label : String) (n : Nat) :
    (evalWithAnswerFn fSha (pallasROTranscriptOps.squeezeArray tr label n)).1.size = n := by
  unfold pallasROTranscriptOps ROTranscript.squeezeArrayWith
  rw [evalWithAnswerFn_bind, evalWithAnswerFn_bind, evalWithAnswerFn_pure]
  exact evalWithAnswerFn_romSampleArrayFromBase_size fSha _ _ _ _ _ 0 n

private theorem evalWithAnswerFn_sampleCompressRandomness_validFor
    (fSha : QueryImpl Sha256ROSpec Id) (rng : ROSeededRNG)
    (shapePrim : R1CSShape VestaFp) (shapeSec : R1CSShape PallasFp) :
    CompressRandomness.ValidFor
      (evalWithAnswerFn fSha (rng.sampleCompressRandomness shapePrim shapeSec)).1
      shapePrim shapeSec := by
  unfold ROSeededRNG.sampleCompressRandomness ROSeededRNG.nextVestaArray ROSeededRNG.nextPallasArray
  simp only [evalWithAnswerFn_bind, evalWithAnswerFn_pure]
  exact ⟨Or.inr ⟨evalWithAnswerFn_romSampleArrayFromBase_size ..,
      evalWithAnswerFn_romSampleArrayFromBase_size ..⟩,
    Or.inr ⟨evalWithAnswerFn_romSampleArrayFromBase_size ..,
      evalWithAnswerFn_romSampleArrayFromBase_size ..⟩⟩

private theorem romRelaxedNIFS_complete
    {F Comm Jac CK StdInst RelInst G : Type}
    [FieldModel F] [TranscriptField F] [AddCommGroup G]
    [C : LawfulCommitmentCurve F Comm Jac CK StdInst RelInst G]
    {ck : CK} (hPed : LawfulCommitmentKey (C := C) ck)
    (trOps : ROTranscriptOps F Comm) (fSha : QueryImpl Sha256ROSpec Id)
    (hSqNZ : ∀ tr label, (evalWithAnswerFn fSha (trOps.squeezeNonZero tr label)).1 ≠ 0)
    (shape : R1CSShape F) (tr : ROTranscript)
    (hCT_eq : ∀ u1 u2 z1 z2,
      C.rnifsOps.computeCrossTermFast shape u1 u2 z1 z2 =
        computeCrossTermGeneral shape u1 u2 z1 z2)
    (hFoldInst : ∀ (U1 U2 : RelInst) (commT : Comm) (rho : F),
      C.ipaOps.affineIsOnCurve (C.rnifsOps.instCommW U1) = true →
      C.ipaOps.affineIsOnCurve (C.rnifsOps.instCommE U1) = true →
      C.ipaOps.affineIsOnCurve (C.rnifsOps.instCommW U2) = true →
      C.ipaOps.affineIsOnCurve (C.rnifsOps.instCommE U2) = true →
      C.ipaOps.affineIsOnCurve commT = true →
      let UStar := RelaxedNIFSCore.foldInstance C.rnifsOps U1 U2 commT rho
      C.ipaOps.affineIsOnCurve (C.rnifsOps.instCommW UStar) = true ∧
      C.ipaOps.affineIsOnCurve (C.rnifsOps.instCommE UStar) = true ∧
      C.rnifsOps.instU UStar = C.rnifsOps.instU U1 + rho * C.rnifsOps.instU U2 ∧
      C.rnifsOps.instX UStar = vecAddScaled (C.rnifsOps.instX U1) (C.rnifsOps.instX U2) rho ∧
      C.toG (C.rnifsOps.instCommW UStar) =
        C.toG (C.rnifsOps.instCommW U1) + (FieldModel.toNat rho) • C.toG (C.rnifsOps.instCommW U2) ∧
      C.toG (C.rnifsOps.instCommE UStar) =
        C.toG (C.rnifsOps.instCommE U1) + (FieldModel.toNat rho) • C.toG commT +
          (FieldModel.toNat (rho * rho)) • C.toG (C.rnifsOps.instCommE U2))
    (hFoldWit : ∀ (W1 W2 : RelaxedR1CSWitness F) (T : Array F) (rT rho : F),
      RelaxedNIFSCore.foldWitness W1 W2 T rT rho =
        { W := vecAddScaled W1.W W2.W rho
          E := vecAddScaled (vecAddScaled W1.E T rho) W2.E (rho * rho)
          rW := W1.rW + rho * W2.rW
          rE := W1.rE + rho * rT + (rho * rho) * W2.rE })
    {U1 U2 : RelInst} {W1 W2 : RelaxedR1CSWitness F}
    (h1 : C.isSatRelaxed shape ck U1 W1 = true)
    (h2 : C.isSatRelaxed shape ck U2 W2 = true) (rT : F) :
    ∃ (proof : RelaxedNIFSProof RelInst Comm) (UStar : RelInst)
      (WStar : RelaxedR1CSWitness F) (tr' : ROTranscript),
      evalWithAnswerFn fSha (romProveRelaxedNIFS C.rnifsOps trOps shape ck tr U1 W1 U2 W2 rT) =
        .ok (proof, UStar, WStar, tr') ∧
      evalWithAnswerFn fSha (romVerifyRelaxedNIFS C.side C.rnifsOps trOps tr U1 proof) =
        .ok (UStar, tr') ∧
      C.isSatRelaxed shape ck UStar WStar = true := by
  obtain ⟨hck, _, _, hW1, hE1, hsatC1, hcW1, hcE1⟩ :=
    (CommitmentModel.isSatRelaxed_iff_satRelaxedAt hPed shape U1 W1).mp h1
  obtain ⟨_, _, _, hW2, hE2, hsatC2, hcW2, hcE2⟩ :=
    (CommitmentModel.isSatRelaxed_iff_satRelaxedAt hPed shape U2 W2).mp h2
  rw [extract_zero_of_size_eq W1.W hW1, extract_zero_of_size_eq W1.E hE1] at hsatC1
  rw [extract_zero_of_size_eq W2.W hW2, extract_zero_of_size_eq W2.E hE2] at hsatC2
  have ⟨hwf, _, _, hX1, _⟩ := hsatC1
  have ⟨_, _, _, hX2, _⟩ := hsatC2
  have hmin : shape.minGenerators ≤ (C.ckGens ck).size := by
    simpa [R1CSShape.minGenerators] using hck
  have hAuxLe : shape.numAux ≤ (C.ckGens ck).size := le_trans (Nat.le_max_left _ _) hmin
  have hConsLe : shape.numCons ≤ (C.ckGens ck).size := le_trans (Nat.le_max_right _ _) hmin
  let z1 := R1CSShape.assembleRelaxed W1.W (C.rnifsOps.instU U1) (C.rnifsOps.instX U1)
  let z2 := R1CSShape.assembleRelaxed W2.W (C.rnifsOps.instU U2) (C.rnifsOps.instX U2)
  let T := computeCrossTermGeneral shape
    (C.rnifsOps.instU U1) (C.rnifsOps.instU U2) z1 z2
  let commT := C.commitBlindedAffine ck T rT
  have hTsz : T.size = shape.numCons := computeCrossTermGeneral_size ..
  let tr9 := trOps.absorbPoint (trOps.absorbScalarArray (trOps.absorbScalar
    (trOps.absorbPoint (trOps.absorbPoint
      (trOps.absorbScalarArray (trOps.absorbScalar
        (trOps.absorbPoint (trOps.absorbPoint tr "rnifs_U1_commW" (C.rnifsOps.instCommW U1))
          "rnifs_U1_commE" (C.rnifsOps.instCommE U1)) "rnifs_U1_u" (C.rnifsOps.instU U1))
        "rnifs_U1_x" (C.rnifsOps.instX U1)) "rnifs_U2_commW" (C.rnifsOps.instCommW U2))
      "rnifs_U2_commE" (C.rnifsOps.instCommE U2)) "rnifs_U2_u" (C.rnifsOps.instU U2))
    "rnifs_U2_x" (C.rnifsOps.instX U2)) "rnifs_commT" commT
  let sq := evalWithAnswerFn fSha (trOps.squeezeNonZero tr9 "rnifs_rho")
  let rho := sq.1
  let tr' := sq.2
  have hrho : rho ≠ 0 := hSqNZ tr9 "rnifs_rho"
  let uStar := RelaxedNIFSCore.foldInstance C.rnifsOps U1 U2 commT rho
  let wStar := RelaxedNIFSCore.foldWitness W1 W2 T rT rho
  have honW1 := hcW1 ▸ hPed.commitBlindedAffine_isOnCurve W1.W W1.rW (hW1 ▸ hAuxLe)
  have honE1 := hcE1 ▸ hPed.commitBlindedAffine_isOnCurve W1.E W1.rE (hE1 ▸ hConsLe)
  have honW2 := hcW2 ▸ hPed.commitBlindedAffine_isOnCurve W2.W W2.rW (hW2 ▸ hAuxLe)
  have honE2 := hcE2 ▸ hPed.commitBlindedAffine_isOnCurve W2.E W2.rE (hE2 ▸ hConsLe)
  have honT := hPed.commitBlindedAffine_isOnCurve T rT (hTsz ▸ hConsLe)
  refine ⟨⟨U2, commT⟩, uStar, wStar, tr', ?_, ?_, ?_⟩
  · unfold romProveRelaxedNIFS
    have hgt : decide (shape.minGenerators > (C.ckGens ck).size) = false :=
      decide_eq_false (Nat.not_lt.mpr hmin)
    have hguard : (!shape.isWellFormed || shape.minGenerators > C.rnifsOps.ckGensSize ck ||
        W1.W.size != shape.numAux || W1.E.size != shape.numCons ||
        W2.W.size != shape.numAux || W2.E.size != shape.numCons ||
        (C.rnifsOps.instX U1).size != shape.numPub ||
        (C.rnifsOps.instX U2).size != shape.numPub) = false := by
      rw [← C.ckGens_size ck]
      simp only [hwf, Bool.not_true, hgt, hW1, hE1, hW2, hE2, hX1, hX2, bne_self_eq_false, Bool.or_false]
    simp only [hguard, Bool.false_eq_true, ↓reduceIte]
    by_cases hzero : ((C.rnifsOps.instU U1 == 0 && (C.rnifsOps.instX U1).all (· == 0) &&
        W1.W.all (· == 0)) ||
        (C.rnifsOps.instU U2 == 0 && (C.rnifsOps.instX U2).all (· == 0) &&
        W2.W.all (· == 0))) = true
    · have hTzero : T = Array.replicate shape.numCons 0 := by
        have hzero' := hzero
        simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at hzero'
        have allZero : ∀ (W : Array F) (u : F) (X : Array F),
            W.all (· == 0) = true → u = 0 → X.all (· == 0) = true →
            ∀ j (hj : j < (R1CSShape.assembleRelaxed W u X).size),
              (R1CSShape.assembleRelaxed W u X)[j] = 0 := by
          intro W u X hW0 hu0 hX0 j hj
          have hWz := (array_all_beq_zero_iff W).mp hW0
          have hXz := (array_all_beq_zero_iff X).mp hX0
          unfold R1CSShape.assembleRelaxed at hj ⊢
          rw [Array.getElem_append]
          split
          · rw [Array.getElem_push]; split <;> [exact hWz j ‹_›; exact hu0]
          · exact hXz _ (by simp only [Array.size_append] at hj; omega)
        rcases hzero' with ⟨⟨hu0, hx0⟩, hw0⟩ | ⟨⟨hu0, hx0⟩, hw0⟩
        · dsimp only [T]; rw [hu0]
          exact computeCrossTermGeneral_zero_left shape _
            (allZero _ _ _ (by simpa [hW1] using hw0) hu0 (by simpa [hX1] using hx0)) z2
        · dsimp only [T]; rw [hu0]
          exact computeCrossTermGeneral_zero_right shape _ z1
            (allZero _ _ _ (by simpa [hW2] using hw0) hu0 (by simpa [hX2] using hx0))
      have hcommT_eq : (if (rT == 0) = true then C.rnifsOps.affineInf
          else C.rnifsOps.jacToAffine (C.rnifsOps.affineScalarMul (C.rnifsOps.ckH ck) rT)) =
          commT := by
        dsimp only [commT]
        rw [hTzero, C.rnifsOps_affineInf, C.rnifsOps_jacToAffine, C.rnifsOps_affineScalarMul,
          C.rnifsOps_ckH]
        exact CommitmentModel.commitBlindedAffine_all_zero_ite hPed
          (v := Array.replicate shape.numCons 0) rT (by simpa using hConsLe)
          (by rw [array_all_beq_zero_iff]; simp)
      simp only [hzero, ↓reduceIte]
      rw [hcommT_eq, ← hTzero, evalWithAnswerFn_bind, evalWithAnswerFn_pure]
    · have hcT : C.rnifsOps.commitBlindedAffineChecked ck T rT = .ok commT :=
        (C.commitBlindedAffineChecked_iff ck T rT commT).mpr ⟨hTsz ▸ hConsLe, rfl⟩
      have hdo : (do
          let z1' := R1CSShape.assembleRelaxed W1.W (C.rnifsOps.instU U1) (C.rnifsOps.instX U1)
          let z2' := R1CSShape.assembleRelaxed W2.W (C.rnifsOps.instU U2) (C.rnifsOps.instX U2)
          let T' := C.rnifsOps.computeCrossTermFast shape (C.rnifsOps.instU U1) (C.rnifsOps.instU U2) z1' z2'
          let commT' ← C.rnifsOps.commitBlindedAffineChecked ck T' rT
          pure (T', commT')) = Except.ok (T, commT) := by
        show Except.bind (C.rnifsOps.commitBlindedAffineChecked ck
            (C.rnifsOps.computeCrossTermFast shape (C.rnifsOps.instU U1) (C.rnifsOps.instU U2) z1 z2) rT)
            (fun commT' => pure (_, commT')) = Except.ok (T, commT)
        rw [hCT_eq, hcT]; rfl
      simp only [hzero, Bool.false_eq_true, ↓reduceIte]
      rw [hdo]
      rw [evalWithAnswerFn_bind, evalWithAnswerFn_pure]
  · unfold romVerifyRelaxedNIFS
    have honT' : C.ipaOps.affineIsOnCurve commT = true := honT
    rw [C.rnifsOps_affineIsOnCurve]
    simp only [honW1, honE1, honW2, honE2, honT', Bool.not_true, hX1, hX2, bne_self_eq_false,
      Bool.or_self, Bool.false_eq_true, ↓reduceIte]
    rw [evalWithAnswerFn_bind, beq_false_of_ne hrho]
    simp only [Bool.false_eq_true, ↓reduceIte, evalWithAnswerFn_pure]
    rfl
  · have hfs := hFoldInst U1 U2 commT rho honW1 honE1 honW2 honE2 honT
    have hfw := hFoldWit W1 W2 T rT rho
    have hWStarSz : wStar.W.size = shape.numAux := by
      dsimp only [wStar]; rw [hfw]; simp [vecAddScaled_size, hW1, hW2]
    have hEStarSz : wStar.E.size = shape.numCons := by
      dsimp only [wStar]; rw [hfw]; simp [vecAddScaled_size, hE1, hTsz, hE2]
    have hE1Tsz : (vecAddScaled W1.E T rho).size = W2.E.size := by
      rw [vecAddScaled_size, hE1, hTsz, max_self, hE2]
    have hcW : C.rnifsOps.instCommW uStar = C.commitBlindedAffine ck wStar.W wStar.rW := by
      refine C.toG_injective hfs.1 (hPed.commitBlindedAffine_isOnCurve _ _
        (by rw [hWStarSz]; exact hAuxLe)) ?_
      dsimp only [wStar]; rw [hfw, hfs.2.2.2.2.1, hcW1, hcW2,
        CommitmentModel.commitBlindedAffine_vecAddScaled_toG hPed W1.rW W2.rW rho
          (hW1.trans hW2.symm) (hW1 ▸ hAuxLe)]
    have hcE : C.rnifsOps.instCommE uStar = C.commitBlindedAffine ck wStar.E wStar.rE := by
      refine C.toG_injective hfs.2.1 (hPed.commitBlindedAffine_isOnCurve _ _
        (by rw [hEStarSz]; exact hConsLe)) ?_
      dsimp only [wStar]; rw [hfw, hfs.2.2.2.2.2, hcE1, hcE2,
        CommitmentModel.commitBlindedAffine_vecAddScaled_toG hPed (W1.rE + rho * rT) W2.rE
          (rho * rho) hE1Tsz (hE1Tsz ▸ hE2 ▸ hConsLe),
        CommitmentModel.commitBlindedAffine_vecAddScaled_toG hPed W1.rE rT rho
          (hE1.trans hTsz.symm) (hE1 ▸ hConsLe)]
    rw [CommitmentModel.isSatRelaxed_iff_satRelaxedAt hPed]
    refine ⟨hck, le_refl _, le_refl _, hWStarSz, hEStarSz, ?_, hcW, hcE⟩
    rw [extract_zero_of_size_eq wStar.W hWStarSz, extract_zero_of_size_eq wStar.E hEStarSz,
      hfs.2.2.1, hfs.2.2.2.1]
    dsimp only [wStar]; rw [hfw]
    exact satRelaxedConstraints_fold_relaxed shape hsatC1 hsatC2 rho

private theorem romSumcheckRounds_complete {F Affine P S : Type} [PrimeField F]
    (trOps : ROTranscriptOps F Affine) (fSha : QueryImpl Sha256ROSpec Id)
    (roundPoly : S → Nat → P) (encodePoly : P → Array F)
    (evalPoly : P → F → F → F) (bindState : S → F → S)
    (validState : S → Nat → Prop) (stateClaim : S → F) (stateEvalAt : S → Array F → F)
    (invPred : S → S → Array F → Prop)
    (hBind : ∀ st k rj, validState st (k + 1) → validState (bindState st rj) k)
    (hStep : ∀ st k rj, validState st (k + 1) →
      evalPoly (roundPoly st (2 ^ k)) (stateClaim st) rj = stateClaim (bindState st rj))
    (hEvalBase : ∀ st, validState st 0 → stateEvalAt st #[] = stateClaim st)
    (hEvalStep : ∀ st k rj rTail, validState st (k + 1) → rTail.size = k →
      stateEvalAt (bindState st rj) rTail = stateEvalAt st (#[rj] ++ rTail))
    (hInvBase : ∀ st, validState st 0 → invPred st st #[])
    (hInvStep : ∀ st stEnd k rj rTail, validState st (k + 1) → rTail.size = k →
      invPred (bindState st rj) stEnd rTail → invPred st stEnd (#[rj] ++ rTail))
    (label : String) (numRounds j : Nat) (hj : j ≤ numRounds)
    (tr : ROTranscript) (state : S) (polysAcc : Array P) (rsAcc : Array F)
    (hValid : validState state (numRounds - j)) (hpSz : polysAcc.size = j) (hrSz : rsAcc.size = j) :
    let proveRes := evalWithAnswerFn fSha
      (romProveSumcheckRounds trOps roundPoly encodePoly bindState label numRounds j tr state
        polysAcc rsAcc)
    let polysOut := proveRes.1
    let rsOut := proveRes.2.1
    let stateFinal := proveRes.2.2.1
    let trOut := proveRes.2.2.2
    polysOut.size = numRounds ∧ rsOut.size = numRounds ∧ validState stateFinal 0 ∧
    invPred state stateFinal (rsOut.extract j rsOut.size) ∧
    (∀ k, (hk : k < j) → ∀ (h1 : k < polysOut.size) (h2 : k < rsOut.size),
      polysOut[k]'h1 = polysAcc[k]'(by rw [hpSz]; exact hk) ∧
        rsOut[k]'h2 = rsAcc[k]'(by rw [hrSz]; exact hk)) ∧
    evalWithAnswerFn fSha
      (romVerifySumcheckRounds trOps encodePoly evalPoly label polysOut j
        (stateClaim state) rsAcc tr) =
      (rsOut, stateEvalAt state (rsOut.extract j rsOut.size), trOut) := by
  generalize hn : numRounds - j = n
  induction n generalizing j tr state polysAcc rsAcc with
  | zero =>
    have heq : j = numRounds := by omega
    subst heq
    have hext : rsAcc.extract j rsAcc.size = #[] :=
      Array.eq_empty_of_size_eq_zero (by simp [hrSz])
    have hv0 : validState state 0 := by simpa using hValid
    have hpv : evalWithAnswerFn fSha (romProveSumcheckRounds trOps roundPoly encodePoly bindState
        label j j tr state polysAcc rsAcc) = (polysAcc, rsAcc, state, tr) := by
      rw [romProveSumcheckRounds]
      simp only [Nat.lt_irrefl, ↓reduceDIte, evalWithAnswerFn_pure]
    dsimp only
    rw [hpv]
    refine ⟨hpSz, hrSz, hv0, hext ▸ hInvBase state hv0, fun _ _ _ _ => ⟨rfl, rfl⟩, ?_⟩
    rw [romVerifySumcheckRounds]
    simp only [hpSz, Nat.lt_irrefl, ↓reduceDIte, evalWithAnswerFn_pure]
    rw [hext, hEvalBase state hv0]
  | succ m ih =>
    have hj_lt : j < numRounds := by omega
    have hkm : numRounds - 1 - j = m := by omega
    have hvalid_succ : validState state (m + 1) := by rwa [← hn]
    let p := roundPoly state (2 ^ (numRounds - 1 - j))
    let rLabel := Sumcheck.roundLabel label j
    let tr1 := trOps.absorbScalarArray tr rLabel (encodePoly p)
    let sq := evalWithAnswerFn fSha (trOps.squeeze tr1 rLabel)
    let rj := sq.1
    let tr2 := sq.2
    let state' := bindState state rj
    have hstep_prove : evalWithAnswerFn fSha (romProveSumcheckRounds trOps roundPoly encodePoly
        bindState label numRounds j tr state polysAcc rsAcc) =
        evalWithAnswerFn fSha (romProveSumcheckRounds trOps roundPoly encodePoly bindState
          label numRounds (j + 1) tr2 state' (polysAcc.push p) (rsAcc.push rj)) := by
      rw [romProveSumcheckRounds]
      simp only [hj_lt, ↓reduceDIte, evalWithAnswerFn_bind]
      rfl
    obtain ⟨hpOut, hrOut, hvf, hinv', hpref, hver⟩ :=
      ih (j + 1) (by omega) tr2 state' (polysAcc.push p) (rsAcc.push rj)
        (by rw [show numRounds - (j + 1) = m by omega]; exact hBind state m rj hvalid_succ)
        (by simp [hpSz]) (by simp [hrSz]) (by omega)
    dsimp only
    rw [hstep_prove]
    set proveRec := evalWithAnswerFn fSha (romProveSumcheckRounds trOps roundPoly encodePoly
      bindState label numRounds (j + 1) tr2 state' (polysAcc.push p) (rsAcc.push rj))
    have hpj : proveRec.1[j]'(by omega) = p := by
      rw [(hpref j (by omega) (by omega) (by omega)).1]
      simp only [hpSz.symm, Array.getElem_push_eq]
    have hrj : proveRec.2.1[j]'(by omega) = rj := by
      rw [(hpref j (by omega) (by omega) (by omega)).2]
      simp only [hrSz.symm, Array.getElem_push_eq]
    have hext_eq : proveRec.2.1.extract j proveRec.2.1.size =
        #[rj] ++ proveRec.2.1.extract (j + 1) proveRec.2.1.size := by
      have hlt : j < proveRec.2.1.size := by omega
      have hsz1 : (#[rj] : Array F).size = 1 := rfl
      refine Array.ext (by simp; omega) fun i hi1 hi2 => ?_
      rw [Array.getElem_extract]
      rcases i with _ | i'
      · simp [hrj]
      · simp only [Array.getElem_append_right (by omega : (#[rj] : Array F).size ≤ i' + 1),
          hsz1, Nat.add_sub_cancel, Array.getElem_extract]
        congr 1; omega
    have htail_sz : (proveRec.2.1.extract (j + 1) proveRec.2.1.size).size = m := by
      simp [hrOut]; omega
    refine ⟨hpOut, hrOut, hvf,
      hext_eq ▸ hInvStep state proveRec.2.2.1 m rj _ hvalid_succ htail_sz hinv',
      fun k hk h1 h2 => by
        have hpk := hpref k (by omega) h1 h2
        rwa [Array.getElem_push_lt (by rw [hpSz]; exact hk),
          Array.getElem_push_lt (by rw [hrSz]; exact hk)] at hpk, ?_⟩
    rw [romVerifySumcheckRounds]
    simp only [show j < proveRec.1.size by omega, ↓reduceDIte, hpj, evalWithAnswerFn_bind]
    have hclaim : evalPoly p (stateClaim state) rj = stateClaim state' := by
      dsimp only [p, state']; rw [hkm]; exact hStep state m rj hvalid_succ
    change evalWithAnswerFn fSha (romVerifySumcheckRounds trOps encodePoly evalPoly label
        proveRec.1 (j + 1) (evalPoly p (stateClaim state) rj) (rsAcc.push rj) tr2) = _
    rw [hclaim, hver, hext_eq, ← hEvalStep state m rj _ hvalid_succ htail_sz]

private theorem eval_bindFirst_pow2_rom {F : Type} [FieldModel F]
    {v rTail : Array F} {k : Nat} (hv : v.size = 2 ^ (k + 1)) (r : F) (ht : rTail.size = k) :
    MLE.eval (MLE.bindFirst v r) rTail = MLE.eval v (#[r] ++ rTail) :=
  MLE.eval_bindFirst v r rTail (by rw [hv, ht, Nat.add_comm 1 k])

private theorem mle_eval_of_size_one_rom {F : Type} [FieldModel F]
    (v : Array F) (hv : v.size = 1) : MLE.eval v #[] = v[0]'(by omega) := by
  simp [MLE.eval, hv, Array.isEmpty]

private theorem deg2_fromEvals_step_rom {F : Type} [FieldModel F] [TranscriptField F]
    [LawfulTranscriptField F] {y0 y1 y2 claim rj : F} {g : Polynomial F}
    (hdeg : g.natDegree ≤ 2) (hsum : g.eval 0 + g.eval 1 = claim)
    (hev : y0 = g.eval 0 ∧ y1 = g.eval 1 ∧ y2 = g.eval 2) :
    (UniPolyDeg2.fromEvals y0 y1 y2).eval claim rj = g.eval rj := by
  have hfrom := UniPolyDeg2.toPolynomial_fromEvals_eq g hdeg
  rw [hsum, ← hev.1, ← hev.2.1, ← hev.2.2] at hfrom
  rw [← UniPolyDeg2.toPolynomial_eval, hfrom]

private theorem deg3_fromEvals_step_rom {F : Type} [FieldModel F] [TranscriptField F]
    [LawfulTranscriptField F] {y0 y1 y2 y3 claim rj : F} {g : Polynomial F}
    (hdeg : g.natDegree ≤ 3) (hsum : g.eval 0 + g.eval 1 = claim)
    (hev : y0 = g.eval 0 ∧ y1 = g.eval 1 ∧ y2 = g.eval 2 ∧ y3 = g.eval 3) :
    (UniPolyDeg3.fromEvals y0 y1 y2 y3).eval claim rj = g.eval rj := by
  have hfrom := UniPolyDeg3.toPolynomial_fromEvals_eq g hdeg
  rw [hsum, ← hev.1, ← hev.2.1, ← hev.2.2.1, ← hev.2.2.2] at hfrom
  rw [← UniPolyDeg3.toPolynomial_eval, hfrom]

private theorem ico_succ_rom {i n : Nat} (h : i < n) :
    Finset.Ico i n = insert i (Finset.Ico (i + 1) n) := by
  ext x; simp only [Finset.mem_Ico, Finset.mem_insert]; omega

private theorem productRoundEvals_eq_poly_rom {F : Type} [FieldModel F]
    (a b : Array F) (half : Nat) (ha : 2 * half ≤ a.size) (hb : 2 * half ≤ b.size) :
    let p := Sumcheck.productRoundEvals a b half 0 0 0 0
    let g := productRoundPoly a b half
    p.1 = g.eval 0 ∧ p.2.1 = g.eval 1 ∧ p.2.2 = g.eval 2 := by
  have hev : ∀ (i : Nat) (y0 y1 y2 : F),
      Sumcheck.productRoundEvals a b half i y0 y1 y2 =
        (y0 + ∑ k ∈ Finset.Ico i half, a.getD k 0 * b.getD k 0,
         y1 + ∑ k ∈ Finset.Ico i half, a.getD (k + half) 0 * b.getD (k + half) 0,
         y2 + ∑ k ∈ Finset.Ico i half,
           (2 * a.getD (k + half) 0 - a.getD k 0) * (2 * b.getD (k + half) 0 - b.getD k 0)) := by
    intro i y0 y1 y2
    generalize hn : half - i = n
    induction n generalizing i y0 y1 y2 with
    | zero =>
      rw [Sumcheck.productRoundEvals]
      simp [show ¬ i < half by omega, Finset.Ico_eq_empty_of_le (show half ≤ i by omega)]
    | succ m ih =>
      have hi : i < half := by omega
      rw [Sumcheck.productRoundEvals]
      simp only [hi, show i + half < a.size by omega, show i + half < b.size by omega,
        ↓reduceDIte, and_self]
      rw [ih (i + 1) _ _ _ (by omega), ico_succ_rom hi, Finset.sum_insert (by simp),
        Finset.sum_insert (by simp), Finset.sum_insert (by simp),
        ArrayLemmas.array_getD_eq_getElem a _ _ (by omega),
        ArrayLemmas.array_getD_eq_getElem a _ _ (by omega),
        ArrayLemmas.array_getD_eq_getElem b _ _ (by omega),
        ArrayLemmas.array_getD_eq_getElem b _ _ (by omega)]
      ext <;> dsimp only <;> ring
  rw [hev 0 0 0 0]
  dsimp only [productRoundPoly]
  rw [Nat.Ico_zero_eq_range, Polynomial.eval_finsetSum, Polynomial.eval_finsetSum,
    Polynomial.eval_finsetSum]
  simp only [zero_add, Polynomial.eval_mul, linearPoly_eval]
  exact ⟨Finset.sum_congr rfl fun _ _ => by ring, Finset.sum_congr rfl fun _ _ => by ring,
    Finset.sum_congr rfl fun _ _ => by ring⟩

private theorem batchRoundEvals_eq_poly_rom {F : Type} [FieldModel F]
    (w e bW bE : Array F) (beta : F) (half : Nat)
    (hw : 2 * half ≤ w.size) (he : 2 * half ≤ e.size)
    (hbW : 2 * half ≤ bW.size) (hbE : 2 * half ≤ bE.size) :
    let p := Sumcheck.batchRoundEvals w e bW bE beta half 0 0 0 0
    let g := batchRoundPoly w e bW bE beta half
    p.1 = g.eval 0 ∧ p.2.1 = g.eval 1 ∧ p.2.2 = g.eval 2 := by
  have hev : ∀ (i : Nat) (y0 y1 y2 : F),
      Sumcheck.batchRoundEvals w e bW bE beta half i y0 y1 y2 =
        (y0 + ∑ k ∈ Finset.Ico i half, (w.getD k 0 * bW.getD k 0 + beta * (e.getD k 0 * bE.getD k 0)),
         y1 + ∑ k ∈ Finset.Ico i half,
           (w.getD (k + half) 0 * bW.getD (k + half) 0 + beta * (e.getD (k + half) 0 * bE.getD (k + half) 0)),
         y2 + ∑ k ∈ Finset.Ico i half,
           ((2 * w.getD (k + half) 0 - w.getD k 0) * (2 * bW.getD (k + half) 0 - bW.getD k 0) +
            beta * ((2 * e.getD (k + half) 0 - e.getD k 0) * (2 * bE.getD (k + half) 0 - bE.getD k 0)))) := by
    intro i y0 y1 y2
    generalize hn : half - i = n
    induction n generalizing i y0 y1 y2 with
    | zero =>
      rw [Sumcheck.batchRoundEvals]
      simp [show ¬ i < half by omega, Finset.Ico_eq_empty_of_le (show half ≤ i by omega)]
    | succ m ih =>
      have hi : i < half := by omega
      rw [Sumcheck.batchRoundEvals]
      simp only [hi, show i + half < w.size by omega, show i + half < e.size by omega,
        show i + half < bW.size by omega, show i + half < bE.size by omega, ↓reduceDIte, and_self]
      rw [ih (i + 1) _ _ _ (by omega), ico_succ_rom hi, Finset.sum_insert (by simp),
        Finset.sum_insert (by simp), Finset.sum_insert (by simp),
        ArrayLemmas.array_getD_eq_getElem w _ _ (by omega),
        ArrayLemmas.array_getD_eq_getElem w _ _ (by omega),
        ArrayLemmas.array_getD_eq_getElem e _ _ (by omega),
        ArrayLemmas.array_getD_eq_getElem e _ _ (by omega),
        ArrayLemmas.array_getD_eq_getElem bW _ _ (by omega),
        ArrayLemmas.array_getD_eq_getElem bW _ _ (by omega),
        ArrayLemmas.array_getD_eq_getElem bE _ _ (by omega),
        ArrayLemmas.array_getD_eq_getElem bE _ _ (by omega)]
      ext <;> dsimp only <;> ring
  rw [hev 0 0 0 0]
  dsimp only [batchRoundPoly]
  rw [Nat.Ico_zero_eq_range, Polynomial.eval_finsetSum, Polynomial.eval_finsetSum,
    Polynomial.eval_finsetSum]
  simp only [zero_add, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
    linearPoly_eval]
  exact ⟨Finset.sum_congr rfl fun _ _ => by ring, Finset.sum_congr rfl fun _ _ => by ring,
    Finset.sum_congr rfl fun _ _ => by ring⟩

private theorem outerRoundEvals_eq_poly_rom {F : Type} [FieldModel F]
    (eqTau az bz cz e : Array F) (u : F) (half : Nat)
    (hq : 2 * half ≤ eqTau.size) (ha : 2 * half ≤ az.size) (hb : 2 * half ≤ bz.size)
    (hc : 2 * half ≤ cz.size) (he : 2 * half ≤ e.size) :
    let p := Sumcheck.outerRoundEvals eqTau az bz cz e u half 0 0 0 0 0
    let g := outerRoundPoly eqTau az bz cz e u half
    p.1 = g.eval 0 ∧ p.2.1 = g.eval 1 ∧ p.2.2.1 = g.eval 2 ∧ p.2.2.2 = g.eval 3 := by
  have hev : ∀ (i : Nat) (y0 y1 y2 y3 : F),
      Sumcheck.outerRoundEvals eqTau az bz cz e u half i y0 y1 y2 y3 =
        (y0 + ∑ k ∈ Finset.Ico i half, eqTau.getD k 0 * (az.getD k 0 * bz.getD k 0 - u * cz.getD k 0 - e.getD k 0),
         y1 + ∑ k ∈ Finset.Ico i half, eqTau.getD (k + half) 0 * (az.getD (k + half) 0 * bz.getD (k + half) 0 - u * cz.getD (k + half) 0 - e.getD (k + half) 0),
         y2 + ∑ k ∈ Finset.Ico i half, (2 * eqTau.getD (k + half) 0 - eqTau.getD k 0) *
           ((2 * az.getD (k + half) 0 - az.getD k 0) * (2 * bz.getD (k + half) 0 - bz.getD k 0) -
            u * (2 * cz.getD (k + half) 0 - cz.getD k 0) - (2 * e.getD (k + half) 0 - e.getD k 0)),
         y3 + ∑ k ∈ Finset.Ico i half, (3 * eqTau.getD (k + half) 0 - 2 * eqTau.getD k 0) *
           ((3 * az.getD (k + half) 0 - 2 * az.getD k 0) * (3 * bz.getD (k + half) 0 - 2 * bz.getD k 0) -
            u * (3 * cz.getD (k + half) 0 - 2 * cz.getD k 0) - (3 * e.getD (k + half) 0 - 2 * e.getD k 0))) := by
    intro i y0 y1 y2 y3
    generalize hn : half - i = n
    induction n generalizing i y0 y1 y2 y3 with
    | zero =>
      rw [Sumcheck.outerRoundEvals]
      simp [show ¬ i < half by omega, Finset.Ico_eq_empty_of_le (show half ≤ i by omega)]
    | succ m ih =>
      have hi : i < half := by omega
      rw [Sumcheck.outerRoundEvals]
      simp only [hi, show i + half < eqTau.size by omega, show i + half < az.size by omega,
        show i + half < bz.size by omega, show i + half < cz.size by omega,
        show i + half < e.size by omega, ↓reduceDIte, and_self]
      rw [ih (i + 1) _ _ _ _ (by omega), ico_succ_rom hi, Finset.sum_insert (by simp),
        Finset.sum_insert (by simp), Finset.sum_insert (by simp), Finset.sum_insert (by simp),
        ArrayLemmas.array_getD_eq_getElem eqTau _ _ (by omega),
        ArrayLemmas.array_getD_eq_getElem eqTau _ _ (by omega),
        ArrayLemmas.array_getD_eq_getElem az _ _ (by omega),
        ArrayLemmas.array_getD_eq_getElem az _ _ (by omega),
        ArrayLemmas.array_getD_eq_getElem bz _ _ (by omega),
        ArrayLemmas.array_getD_eq_getElem bz _ _ (by omega),
        ArrayLemmas.array_getD_eq_getElem cz _ _ (by omega),
        ArrayLemmas.array_getD_eq_getElem cz _ _ (by omega),
        ArrayLemmas.array_getD_eq_getElem e _ _ (by omega),
        ArrayLemmas.array_getD_eq_getElem e _ _ (by omega)]
      ext <;> dsimp only <;> ring
  rw [hev 0 0 0 0 0]
  dsimp only [outerRoundPoly]
  rw [Nat.Ico_zero_eq_range, Polynomial.eval_finsetSum, Polynomial.eval_finsetSum,
    Polynomial.eval_finsetSum, Polynomial.eval_finsetSum]
  simp only [zero_add, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_C,
    linearPoly_eval]
  exact ⟨Finset.sum_congr rfl fun _ _ => by ring, Finset.sum_congr rfl fun _ _ => by ring,
    Finset.sum_congr rfl fun _ _ => by ring, Finset.sum_congr rfl fun _ _ => by ring⟩

private theorem sum_fin_two_mul_rom {M : Type} [AddCommMonoid M] (half : Nat)
    (f : (i : Nat) → i < 2 * half → M) :
    (∑ i : Fin (2 * half), f i.val i.isLt) =
      (∑ i : Fin half, f i.val (by omega)) + (∑ i : Fin half, f (half + i.val) (by omega)) := by
  have h2 : 2 * half = half + half := by omega
  have heq : (∑ i : Fin (2 * half), f i.val i.isLt) =
      ∑ i : Fin (half + half), f i.val (by omega) :=
    Fintype.sum_equiv (finCongr h2) _ _ fun _ => rfl
  rw [heq, Fin.sum_univ_add]; rfl

private theorem extract_append_two_mul_rom {α : Type} (a : Array α) {half : Nat}
    (ha : a.size = 2 * half) :
    a.extract 0 half ++ a.extract half (2 * half) = a := by
  refine Array.ext (by simp [ha]) fun i hi1 hi2 => ?_
  have hsz1 : (a.extract 0 half).size = half := by simp [ha]; omega
  by_cases hlt : i < half
  · rw [Array.getElem_append_left (by omega), Array.getElem_extract]; simp
  · rw [Array.getElem_append_right (by omega), Array.getElem_extract]; congr 1; omega

private theorem romIPARounds_complete
    {F Comm Jac CK StdInst RelInst G : Type}
    [FieldModel F] [TranscriptField F] [AddCommGroup G]
    [C : LawfulCommitmentCurve F Comm Jac CK StdInst RelInst G]
    (hord : ∀ P : G, FieldModel.modulus F • P = 0)
    (trOps : ROTranscriptOps F Comm) (fSha : QueryImpl Sha256ROSpec Id)
    (hSqNZ : ∀ tr label, (evalWithAnswerFn fSha (trOps.squeezeNonZero tr label)).1 ≠ 0)
    (side : String) (uScaled ckH : Comm) (rand : IPARandomness F) (k : Nat)
    (huScaled : C.ipaOps.affineIsOnCurve uScaled = true)
    (hckH : C.ipaOps.affineIsOnCurve ckH = true) :
    ∀ (n j : Nat) (_hn : n = k - j) (_hj : j ≤ k) (_hUS : (2 ^ n) * 64 < USize.size)
      (tr : ROTranscript) (aCur bCur : Array F) (gCur : Array Comm) (rACur : F)
      (lsAcc rsAcc : Array Comm) (usAcc : Array F)
      (ha : aCur.size = 2 ^ n) (_hb : bCur.size = 2 ^ n) (hg : gCur.size = 2 ^ n)
      (_hls : lsAcc.size = j) (_hrs : rsAcc.size = j) (_hus : usAcc.size = j)
      (_hg_on : ∀ i (hi : i < gCur.size), C.ipaOps.affineIsOnCurve gCur[i] = true),
      ∃ (lsTail rsTail : Array Comm) (usTail : Array F)
        (aFinal bFinal : Array F) (gFinal : Array Comm) (rAFinal : F) (trOut : ROTranscript),
        evalWithAnswerFn fSha
          (romProveIPARounds C.ipaOps trOps uScaled ckH rand k j tr aCur bCur gCur rACur lsAcc rsAcc) =
          Except.ok (lsAcc ++ lsTail, rsAcc ++ rsTail, aFinal, bFinal, gFinal, rAFinal, trOut) ∧
        evalWithAnswerFn fSha
          (romReplayIPARounds trOps side (lsAcc ++ lsTail) (rsAcc ++ rsTail) j tr usAcc) =
          Except.ok (usAcc ++ usTail, trOut) ∧
        lsTail.size = n ∧ rsTail.size = n ∧ usTail.size = n ∧
        aFinal.size = 1 ∧ bFinal.size = 1 ∧ gFinal.size = 1 ∧
        (∀ t (_ht : t < n) (hl : t < lsTail.size) (hr : t < rsTail.size) (hu : t < usTail.size),
          C.ipaOps.affineIsOnCurve lsTail[t] = true ∧
          C.ipaOps.affineIsOnCurve rsTail[t] = true ∧ usTail[t] ≠ 0) ∧
        (∀ (hg0 : 0 < gFinal.size), C.ipaOps.affineIsOnCurve gFinal[0] = true) ∧
        (∀ (ha0 : 0 < aFinal.size) (hb0 : 0 < bFinal.size) (hg0 : 0 < gFinal.size)
           (hlT : lsTail.size = n) (hrT : rsTail.size = n) (huT : usTail.size = n),
          (FieldModel.toNat aFinal[0]) • C.toG gFinal[0] +
            (FieldModel.toNat (aFinal[0] * bFinal[0])) • C.toG uScaled +
            (FieldModel.toNat rAFinal) • C.toG ckH =
            (∑ i : Fin (2 ^ n),
              (FieldModel.toNat (aCur[i.val]'(ha.symm ▸ i.isLt))) •
                C.toG (gCur[i.val]'(hg.symm ▸ i.isLt)) +
              (FieldModel.toNat (MLE.innerProd aCur bCur)) • C.toG uScaled +
              (FieldModel.toNat rACur) • C.toG ckH) +
            ∑ t : Fin n,
              ((FieldModel.toNat (usTail[t.val]'(huT.symm ▸ t.isLt) *
                  usTail[t.val]'(huT.symm ▸ t.isLt))) •
                  C.toG (lsTail[t.val]'(hlT.symm ▸ t.isLt)) +
               (FieldModel.toNat ((usTail[t.val]'(huT.symm ▸ t.isLt))⁻¹ *
                  (usTail[t.val]'(huT.symm ▸ t.isLt))⁻¹)) •
                  C.toG (rsTail[t.val]'(hrT.symm ▸ t.isLt)))) ∧
        (∀ (z1 : F) (huT : usTail.size = n) (hg0 : 0 < gFinal.size),
          (FieldModel.toNat z1) • C.toG gFinal[0] =
            ∑ i : Fin (2 ^ n),
              (FieldModel.toNat ((foldGenScalars z1 usTail (usTail.map (·⁻¹)))[i.val]'(by
                rw [foldGenScalars_size, Array.size_map, min_self, huT]; exact i.isLt))) •
                C.toG (gCur[i.val]'(hg.symm ▸ i.isLt))) ∧
        (∀ (hb0 : 0 < bFinal.size),
          bFinal[0] = MLE.innerProd (foldGenScalars (1 : F) usTail (usTail.map (·⁻¹))) bCur) := by
  intro n
  induction n with
  | zero =>
    intro j hn hj _ tr aCur bCur gCur rACur lsAcc rsAcc usAcc ha hb hg hls _ _ hg_on
    simp only [Nat.pow_zero] at ha hb hg
    refine ⟨#[], #[], #[], aCur, bCur, gCur, rACur, tr, ?_, ?_,
      rfl, rfl, rfl, ha, hb, hg, fun _ h => absurd h (Nat.not_lt_zero _),
      fun _ => hg_on 0 (by omega), ?_, ?_, ?_⟩
    · rw [romProveIPARounds]
      simp only [show ¬ j < k by omega, ↓reduceDIte, evalWithAnswerFn_pure, Array.append_empty]
    · rw [romReplayIPARounds]
      simp only [Array.append_empty, show ¬ j < lsAcc.size by omega, ↓reduceDIte,
        evalWithAnswerFn_pure]
    · intro _ _ _ _ _ _
      rw [MLE.innerProd_eq_sum_of_size ha hb]; simp
    · intro z1 _ _
      have hfold : foldGenScalars z1 #[] (#[].map (·⁻¹)) = #[z1] := by
        unfold foldGenScalars foldGenScalarsLoop; simp
      simp only [Nat.pow_zero, Fin.sum_univ_succ, Fin.sum_univ_zero, Fin.val_zero, Fin.isValue,
        add_zero, hfold]
      rfl
    · intro _
      rw [show foldGenScalars (1 : F) #[] (#[].map (·⁻¹)) = #[1] by
          unfold foldGenScalars foldGenScalarsLoop; simp,
        MLE.innerProd_eq_sum_of_size (n := 1) rfl hb]
      simp
  | succ n' ih =>
    intro j hn hj hUS tr aCur bCur gCur rACur lsAcc rsAcc usAcc ha hb hg hls hrs hus hg_on
    have hj_lt : j < k := by omega
    let half := 2 ^ n'
    have hpow : 2 ^ (n' + 1) = 2 * half := Nat.pow_succ'
    have ha2 : aCur.size = 2 * half := ha.trans hpow
    have hb2 : bCur.size = 2 * half := hb.trans hpow
    have hg2 : gCur.size = 2 * half := hg.trans hpow
    have hhalf_pos : 0 < half := Nat.pow_pos (by omega)
    have hhalf_le : half * 64 < USize.size :=
      lt_of_le_of_lt (Nat.mul_le_mul_right 64 (Nat.pow_le_pow_right (by omega) (Nat.le_succ n')))
        hUS
    let aL := aCur.extract 0 half; let aR := aCur.extract half (2 * half)
    let bL := bCur.extract 0 half; let bR := bCur.extract half (2 * half)
    let gL := gCur.extract 0 half; let gR := gCur.extract half (2 * half)
    let ljJ := C.ipaOps.jacAdd (C.ipaOps.jacAdd (C.ipaOps.msm gR aL)
      (C.ipaOps.affineScalarMul uScaled (MLE.innerProd aL bR)))
      (C.ipaOps.affineScalarMul ckH (rand.rL.getD j 0))
    let rjJ := C.ipaOps.jacAdd (C.ipaOps.jacAdd (C.ipaOps.msm gL aR)
      (C.ipaOps.affineScalarMul uScaled (MLE.innerProd aR bL)))
      (C.ipaOps.affineScalarMul ckH (rand.rR.getD j 0))
    let lrAff := C.ipaOps.batchToAffine #[ljJ, rjJ]
    let lj := lrAff.getD 0 C.ipaOps.affineInf; let rj := lrAff.getD 1 C.ipaOps.affineInf
    let tr2 := trOps.absorbPoint (trOps.absorbPoint tr "ipa_L" lj) "ipa_R" rj
    let sqPair := evalWithAnswerFn fSha (trOps.squeezeNonZero tr2 "ipa_round")
    let uj := sqPair.1; let tr3 := sqPair.2; let uInvj := uj⁻¹
    have huj : uj ≠ 0 := hSqNZ tr2 "ipa_round"
    let aNext := IPACore.foldScalarHalves aL aR uj uInvj
    let bNext := IPACore.foldScalarHalves bL bR uInvj uj
    let gNext := IPACore.foldGenHalves C.ipaOps gL gR uInvj uj
    let rANext := rACur + (uj * uj) * rand.rL.getD j 0 + (uInvj * uInvj) * rand.rR.getD j 0
    obtain ⟨hlj_on, hrj_on, haN, hbN, hgN, hgN_on, hgN_G, hstep_alg⟩ :=
      proveRoundsLoop_round_step (C := C) hord uScaled ckH rand j aCur bCur gCur rACur uj
        ha2 hb2 hg2 hhalf_le huScaled hckH hg_on huj
    obtain ⟨lsRest, rsRest, usRest, aFinal, bFinal, gFinal, rAFinal, trOut,
      hprove_rec, hrep_rec, hlsR, hrsR, husR, haF, hbF, hgF, htail_rec, hgF_on,
      halg_rec, hgen_rec, hb_rec⟩ :=
      ih (j + 1) (by omega) (by omega) hhalf_le tr3 aNext bNext gNext rANext
        (lsAcc.push lj) (rsAcc.push rj) (usAcc.push uj) haN hbN hgN
        (by simp [hls]) (by simp [hrs]) (by simp [hus]) hgN_on
    let lsTail := #[lj] ++ lsRest; let rsTail := #[rj] ++ rsRest; let usTail := #[uj] ++ usRest
    have hfold_split : ∀ z1 : F,
        foldGenScalars z1 usTail (usTail.map (·⁻¹)) =
          (foldGenScalars z1 usRest (usRest.map (·⁻¹))).map (uInvj * ·) ++
          (foldGenScalars z1 usRest (usRest.map (·⁻¹))).map (uj * ·) := fun z1 => by
      have hmi : usTail.map (·⁻¹) = #[uInvj] ++ usRest.map (·⁻¹) := by
        simp [usTail, Array.map_append, uInvj]
      rw [hmi]
      change foldGenScalars z1 (#[uj] ++ usRest) (#[uInvj] ++ usRest.map (·⁻¹)) = _
      rw [foldGenScalars_cons, mul_comm z1 uInvj, mul_comm z1 uj,
        foldGenScalars_map_mul, foldGenScalars_map_mul]
    refine ⟨lsTail, rsTail, usTail, aFinal, bFinal, gFinal, rAFinal, trOut, ?_, ?_,
      by simp [lsTail, hlsR]; omega, by simp [rsTail, hrsR]; omega,
      by simp [usTail, husR]; omega, haF, hbF, hgF, ?_, hgF_on, ?_, ?_, ?_⟩
    · rw [romProveIPARounds]
      have hdiv : aCur.size / 2 = half := by rw [ha2]; omega
      have hchk : (half == 0 || aCur.size != 2 * half || bCur.size != 2 * half ||
          gCur.size != 2 * half) = false := by
        simp only [Bool.or_eq_false_iff, beq_eq_false_iff_ne, bne_eq_false_iff_eq]
        exact ⟨⟨⟨by omega, ha2⟩, hb2⟩, hg2⟩
      simp only [hj_lt, ↓reduceDIte, hdiv, hchk, Bool.false_eq_true, ↓reduceIte,
        evalWithAnswerFn_bind]
      change evalWithAnswerFn fSha (if (uj == 0) = true then pure (Except.error _) else _) = _
      rw [beq_false_of_ne huj]; simp only [Bool.false_eq_true, ↓reduceIte]
      change evalWithAnswerFn fSha (romProveIPARounds C.ipaOps trOps uScaled ckH rand k (j + 1)
        tr3 aNext bNext gNext rANext (lsAcc.push lj) (rsAcc.push rj)) = _
      rw [hprove_rec, Array.push_eq_append, Array.push_eq_append, Array.append_assoc,
        Array.append_assoc]
    · rw [romReplayIPARounds]
      have hlt_l : j < (lsAcc ++ lsTail).size := by simp [hls, lsTail, hlsR]; omega
      have hlt_r : j < (rsAcc ++ rsTail).size := by simp [hrs, rsTail, hrsR]; omega
      have hlj_idx : (lsAcc ++ lsTail)[j]'hlt_l = lj := by
        rw [Array.getElem_append_right (by omega)]; simp [hls, lsTail]
      have hrj_idx : (rsAcc ++ rsTail)[j]'hlt_r = rj := by
        rw [Array.getElem_append_right (by omega)]; simp [hrs, rsTail]
      simp only [hlt_l, hlt_r, ↓reduceDIte, hlj_idx, hrj_idx, evalWithAnswerFn_bind]
      change evalWithAnswerFn fSha (if (uj == 0) = true then pure (Except.error _) else _) = _
      rw [beq_false_of_ne huj]; simp only [Bool.false_eq_true, ↓reduceIte]
      simpa only [Array.push_eq_append, Array.append_assoc] using hrep_rec
    · intro t ht hl hr hu
      rcases t with _ | t'
      · exact ⟨by simp only [lsTail, Array.getElem_append_left (by simp : 0 < #[lj].size),
            List.getElem_toArray, List.getElem_cons_zero]; exact hlj_on,
          by simp only [rsTail, Array.getElem_append_left (by simp : 0 < #[rj].size),
            List.getElem_toArray, List.getElem_cons_zero]; exact hrj_on,
          by simp only [usTail, Array.getElem_append_left (by simp : 0 < #[uj].size),
            List.getElem_toArray, List.getElem_cons_zero]; exact huj⟩
      · have hrt := htail_rec t' (by omega) (by simp [lsTail] at hl; omega)
          (by simp [rsTail] at hr; omega) (by simp [usTail] at hu; omega)
        exact ⟨by simpa [lsTail, Array.getElem_append_right] using hrt.1,
          by simpa [rsTail, Array.getElem_append_right] using hrt.2.1,
          by simpa [usTail, Array.getElem_append_right] using hrt.2.2⟩
    · intro _ _ _ hlT hrT huT
      rw [halg_rec (by omega) (by omega) (by omega) hlsR hrsR husR, hstep_alg, Fin.sum_univ_succ]
      have hsum_tail :
          (∑ t : Fin n',
            ((FieldModel.toNat (usRest[t.val]'(husR.symm ▸ t.isLt) *
                usRest[t.val]'(husR.symm ▸ t.isLt))) •
                C.toG (lsRest[t.val]'(hlsR.symm ▸ t.isLt)) +
             (FieldModel.toNat ((usRest[t.val]'(husR.symm ▸ t.isLt))⁻¹ *
                (usRest[t.val]'(husR.symm ▸ t.isLt))⁻¹)) •
                C.toG (rsRest[t.val]'(hrsR.symm ▸ t.isLt)))) =
          ∑ t : Fin n',
            ((FieldModel.toNat (usTail[t.succ.val]'(huT.symm ▸ t.succ.isLt) *
                usTail[t.succ.val]'(huT.symm ▸ t.succ.isLt))) •
                C.toG (lsTail[t.succ.val]'(hlT.symm ▸ t.succ.isLt)) +
             (FieldModel.toNat ((usTail[t.succ.val]'(huT.symm ▸ t.succ.isLt))⁻¹ *
                (usTail[t.succ.val]'(huT.symm ▸ t.succ.isLt))⁻¹)) •
                C.toG (rsTail[t.succ.val]'(hrT.symm ▸ t.succ.isLt))) :=
        Finset.sum_congr rfl fun t _ => by
          simp [usTail, lsTail, rsTail, Array.getElem_append_right]
      have h0_u : usTail[(0 : Fin (n' + 1)).val]'(huT.symm ▸ (0 : Fin (n' + 1)).isLt) = uj := by
        simp [usTail]
      have h0_l : lsTail[(0 : Fin (n' + 1)).val]'(hlT.symm ▸ (0 : Fin (n' + 1)).isLt) = lj := by
        simp [lsTail]
      have h0_r : rsTail[(0 : Fin (n' + 1)).val]'(hrT.symm ▸ (0 : Fin (n' + 1)).isLt) = rj := by
        simp [rsTail]
      have hinit_eq : (∑ i : Fin (2 * half),
            (FieldModel.toNat (aCur[i.val]'(ha2.symm ▸ i.isLt))) •
              C.toG (gCur[i.val]'(hg2.symm ▸ i.isLt))) =
          ∑ i : Fin (2 ^ (n' + 1)),
            (FieldModel.toNat (aCur[i.val]'(ha.symm ▸ i.isLt))) •
              C.toG (gCur[i.val]'(hg.symm ▸ i.isLt)) :=
        Fintype.sum_equiv (finCongr hpow.symm) _ _ fun _ => rfl
      rw [← hsum_tail, h0_u, h0_l, h0_r, hinit_eq]
      abel
    · intro z1 huT _
      have hleft_sz : ((foldGenScalars z1 usRest (usRest.map (·⁻¹))).map (uInvj * ·)).size =
          half := by
        simp [foldGenScalars_size, husR, half]
      have hsum_congr :
          (∑ i : Fin (2 ^ (n' + 1)),
            (FieldModel.toNat ((foldGenScalars z1 usTail (usTail.map (·⁻¹)))[i.val]'(by
              rw [foldGenScalars_size, Array.size_map, min_self, huT]; exact i.isLt))) •
              C.toG (gCur[i.val]'(hg.symm ▸ i.isLt))) =
          ∑ i : Fin (2 * half),
            (FieldModel.toNat ((foldGenScalars z1 usTail (usTail.map (·⁻¹)))[i.val]'(by
              rw [foldGenScalars_size, Array.size_map, min_self, huT]; omega))) •
              C.toG (gCur[i.val]'(hg2.symm ▸ i.isLt)) :=
        Fintype.sum_equiv (finCongr hpow) _ _ fun _ => rfl
      rw [hgen_rec z1 husR (by omega), hsum_congr,
        sum_fin_two_mul_rom half (fun i hi =>
          (FieldModel.toNat ((foldGenScalars z1 usTail (usTail.map (·⁻¹)))[i]'(by
            rw [foldGenScalars_size, Array.size_map, min_self, huT]; omega))) •
            C.toG (gCur[i]'(hg2.symm ▸ hi))),
        ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [hgN_G i.val i.isLt, smul_add]
      have hL_s : (foldGenScalars z1 usTail (usTail.map (·⁻¹)))[i.val]'(by
            rw [foldGenScalars_size, Array.size_map, min_self, huT]; omega) =
          (foldGenScalars z1 usRest (usRest.map (·⁻¹)))[i.val]'(by
            rw [foldGenScalars_size, Array.size_map, min_self, husR]; exact i.isLt) * uInvj := by
        simp only [hfold_split z1]; rw [Array.getElem_append_left (by omega)]
        simp [mul_comm uInvj]
      have hR_s : (foldGenScalars z1 usTail (usTail.map (·⁻¹)))[half + i.val]'(by
            rw [foldGenScalars_size, Array.size_map, min_self, huT]; omega) =
          (foldGenScalars z1 usRest (usRest.map (·⁻¹)))[i.val]'(by
            rw [foldGenScalars_size, Array.size_map, min_self, husR]; exact i.isLt) * uj := by
        simp only [hfold_split z1]; rw [Array.getElem_append_right (by omega)]
        simp [hleft_sz, mul_comm uj]
      have hgL_i : gL[i.val]'(by simp [gL, hg2]; omega) = gCur[i.val]'(hg2.symm ▸ (by omega)) := by
        simp [gL]
      have hgR_i : gR[i.val]'(by simp [gR, hg2]; omega) =
          gCur[half + i.val]'(hg2.symm ▸ (by omega)) := by
        simp [gR]
      rw [hL_s, hR_s, hgL_i, hgR_i, toNat_mul_smul (hord _), toNat_mul_smul (hord _)]
    · intro _
      have hbL_sz : bL.size = half := by simp [bL, hb2]; omega
      have hbR_sz : bR.size = half := by simp [bR, hb2]; omega
      have hs1_sz : (foldGenScalars (1 : F) usRest (usRest.map (·⁻¹))).size = half := by
        simp [foldGenScalars_size, husR, half]
      rw [hb_rec (by omega), hfold_split 1]
      conv_rhs => rw [(extract_append_two_mul_rom bCur hb2).symm]
      rw [MLE.innerProd_append (by simp [hs1_sz, hb2]; omega), MLE.innerProd_map_left,
        MLE.innerProd_map_left, MLE.innerProd_eq_sum_of_size hs1_sz hbN,
        MLE.innerProd_eq_sum_of_size hs1_sz hbL_sz, MLE.innerProd_eq_sum_of_size hs1_sz hbR_sz,
        Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [IPACore.foldScalarHalves_getElem bL bR uInvj uj (hbN.symm ▸ i.isLt)]; ring

private theorem romIPA_complete
    {F Comm Jac CK StdInst RelInst G : Type}
    [FieldModel F] [TranscriptField F] [AddCommGroup G]
    [C : LawfulCommitmentCurve F Comm Jac CK StdInst RelInst G]
    {ck : CK} (hPed : LawfulCommitmentKey (C := C) ck)
    (trOps : ROTranscriptOps F Comm) (fSha : QueryImpl Sha256ROSpec Id)
    (hSqNZ : ∀ tr label, (evalWithAnswerFn fSha (trOps.squeezeNonZero tr label)).1 ≠ 0)
    (U : Comm) (hU : C.deriveU? = some U)
    (tr : ROTranscript) (comm : Comm) (rPoint : Array F) (vEval : F)
    (a : Array F) (rA : F) (rand : IPARandomness F)
    (hk_pos : 1 ≤ rPoint.size) (hk_le : rPoint.size ≤ 62)
    (ha_sz : a.size = 2 ^ rPoint.size) (hgens_le : 2 ^ rPoint.size ≤ (C.ckGens ck).size)
    (hUS : (2 ^ rPoint.size) * 64 < USize.size)
    (hC_on : C.ipaOps.affineIsOnCurve comm = true)
    (hv_eq : vEval = MLE.innerProd a (EqPoly.evals rPoint))
    (hC_open : C.toG comm =
      ∑ i : Fin (2 ^ rPoint.size),
        (FieldModel.toNat (a[i.val]'(ha_sz.symm ▸ i.isLt))) •
          C.toG ((C.ckGens ck)[i.val]'(by omega)) +
      (FieldModel.toNat rA) • C.toG (C.ckH ck)) :
    ∃ (proof : IPAProof Comm F) (trOut : ROTranscript),
      evalWithAnswerFn fSha
        (romProveIPA C.ipaOps trOps C.deriveU? (C.ckGens ck) (C.ckH ck)
          tr comm rPoint vEval a rA rand) =
        .ok (proof, trOut) ∧
      evalWithAnswerFn fSha
        (romVerifyIPA C.ipaOps trOps C.side C.deriveU? (C.ckGens ck).size (C.ckH ck)
          (C.commitChecked ck) tr comm rPoint vEval proof) =
        .ok trOut := by
  let k := rPoint.size
  let gens := C.ckGens ck
  let ckH := C.ckH ck
  have hU_on : C.ipaOps.affineIsOnCurve U = true := C.deriveU_onCurve U hU
  have hckH : C.ipaOps.affineIsOnCurve ckH = true := hPed.h_onCurve
  have hgens_on : ∀ (i : Nat) (hi : i < 2 ^ k),
      C.ipaOps.affineIsOnCurve (gens[i]'(lt_of_lt_of_le (show i < 2 ^ rPoint.size from hi) hgens_le)) = true :=
    fun i hi => hPed.gens_onCurve i (lt_of_lt_of_le (show i < 2 ^ rPoint.size from hi) hgens_le)
  let tr4 := trOps.absorbScalar (trOps.absorbScalarArray
    (trOps.absorbPoint (trOps.absorbPoint tr "ipa_U" U) "ipa_C" comm) "ipa_r" rPoint) "ipa_v" vEval
  let sqW := evalWithAnswerFn fSha (trOps.squeezeNonZero tr4 "ipa_u_scale")
  let w := sqW.1; let tr5 := sqW.2
  have hw_nz : w ≠ 0 := hSqNZ tr4 "ipa_u_scale"
  let uScaled := C.ipaOps.jacToAffine (C.ipaOps.affineScalarMul U w)
  have huScaled_on : C.ipaOps.affineIsOnCurve uScaled = true :=
    C.jacToAffine_onCurve _ (C.affineScalarMul_onCurve U w hU_on)
  have huScaled_G : C.toG uScaled = (FieldModel.toNat w) • C.toG U := by
    dsimp only [uScaled]
    rw [C.jacToAffine_toG _ (C.affineScalarMul_onCurve U w hU_on),
      C.affineScalarMul_toG U w hU_on]
  let b := EqPoly.evals rPoint; let g := gens.extract 0 (2 ^ k)
  have hb_sz : b.size = 2 ^ k := EqPoly.evals_size rPoint
  have hg_sz : g.size = 2 ^ k := by dsimp only [g, gens, k]; simp; omega
  have hg_on : ∀ i (hi : i < g.size), C.ipaOps.affineIsOnCurve g[i] = true := fun i hi => by
    simp only [g, Array.getElem_extract, Nat.zero_add]
    exact hgens_on i (by rw [hg_sz] at hi; exact hi)
  have hcap : Array.emptyWithCapacity k = (#[] : Array Comm) := Array.toList_inj.mp rfl
  obtain ⟨ls, rs, us, aFinal, bFinal, gFinal, rAFinal, tr6,
    hprove_loop, hrep_loop, hls_sz, hrs_sz, hus_sz, haF_sz, hbF_sz, hgF_sz,
    htail_props, hgF_on, halg_loop, hgen_loop, hb_loop⟩ :=
    romIPARounds_complete (C := C) hPed.order_dvd trOps fSha hSqNZ C.side uScaled ckH rand k
      huScaled_on hckH k 0 (Nat.sub_zero k).symm (Nat.zero_le k) hUS tr5 a b g rA #[] #[] #[]
      ha_sz hb_sz hg_sz rfl rfl rfl hg_on
  simp only [Array.empty_append] at hprove_loop hrep_loop
  let a0 := aFinal[0]'(by omega); let b0 := bFinal[0]'(by omega); let g0 := gFinal[0]'(by omega)
  have hg0_on : C.ipaOps.affineIsOnCurve g0 = true := hgF_on (by omega)
  let g0PlusB0U := C.ipaOps.jacToAffine
    (C.ipaOps.jacAdd (C.ipaOps.affineToJac g0) (C.ipaOps.affineScalarMul uScaled b0))
  have hg0PlusB0U_j := C.jacAdd_onCurve _ _
    (C.affineToJac_onCurve g0 hg0_on) (C.affineScalarMul_onCurve uScaled b0 huScaled_on)
  have hg0PlusB0U_on : C.ipaOps.affineIsOnCurve g0PlusB0U = true :=
    C.jacToAffine_onCurve _ hg0PlusB0U_j
  have hg0PlusB0U_G : C.toG g0PlusB0U = C.toG g0 + (FieldModel.toNat b0) • C.toG uScaled := by
    dsimp only [g0PlusB0U]
    rw [C.jacToAffine_toG _ hg0PlusB0U_j, C.jacAdd_toG _ _ (C.affineToJac_onCurve g0 hg0_on)
      (C.affineScalarMul_onCurve uScaled b0 huScaled_on), C.affineToJac_toG g0 hg0_on,
      C.affineScalarMul_toG uScaled b0 huScaled_on]
  let rSchnorr := C.ipaOps.jacToAffine (C.ipaOps.jacAdd
    (C.ipaOps.affineScalarMul g0PlusB0U rand.schnorrD) (C.ipaOps.affineScalarMul ckH rand.schnorrS))
  have hrS_j := C.jacAdd_onCurve _ _
    (C.affineScalarMul_onCurve g0PlusB0U rand.schnorrD hg0PlusB0U_on)
    (C.affineScalarMul_onCurve ckH rand.schnorrS hckH)
  have hrSchnorr_on : C.ipaOps.affineIsOnCurve rSchnorr = true := C.jacToAffine_onCurve _ hrS_j
  have hrSchnorr_G : C.toG rSchnorr =
      (FieldModel.toNat rand.schnorrD) • C.toG g0 +
      (FieldModel.toNat (rand.schnorrD * b0)) • C.toG uScaled +
      (FieldModel.toNat rand.schnorrS) • C.toG ckH := by
    dsimp only [rSchnorr]
    rw [C.jacToAffine_toG _ hrS_j, C.jacAdd_toG _ _
        (C.affineScalarMul_onCurve g0PlusB0U rand.schnorrD hg0PlusB0U_on)
        (C.affineScalarMul_onCurve ckH rand.schnorrS hckH),
      C.affineScalarMul_toG _ _ hg0PlusB0U_on, C.affineScalarMul_toG _ _ hckH, hg0PlusB0U_G,
      smul_add, toNat_mul_smul (hPed.order_dvd _)]
  let tr7 := trOps.absorbPoint tr6 "ipa_schnorr" rSchnorr
  let sqC := evalWithAnswerFn fSha (trOps.squeeze tr7 "ipa_schnorr")
  let c := sqC.1; let tr8 := sqC.2
  let proof : IPAProof Comm F :=
    { L := ls, R := rs, rSchnorr := rSchnorr,
      z1 := c * a0 + rand.schnorrD, z2 := c * rAFinal + rand.schnorrS }
  have huInvs_eq : batchInvert us = us.map (·⁻¹) := by
    refine Array.ext (by simp [batchInvert_size]) fun i hi1 _ => ?_
    simp [batchInvert_getElem us (by rw [batchInvert_size] at hi1; exact hi1)]
  have hb0_final : b0 = computeFinalB rPoint us (batchInvert us) := by
    dsimp only [b0]; rw [hb_loop (by omega), huInvs_eq]
    exact computeFinalB_eq_innerProd_evals hus_sz (by rw [Array.size_map, hus_sz])
  have hk_nz : (rPoint.size == 0) = false := beq_false_of_ne (by omega)
  have hk_le62 : decide (rPoint.size > 62) = false := decide_eq_false (by omega)
  have h2k_le : decide (2 ^ rPoint.size > gens.size) = false :=
    decide_eq_false (Nat.not_lt.mpr (by dsimp only [gens]; exact hgens_le))
  have hsqW_eq : evalWithAnswerFn fSha (trOps.squeezeNonZero tr4 "ipa_u_scale") = (w, tr5) := rfl
  have hprove_ok : evalWithAnswerFn fSha
      (romProveIPA C.ipaOps trOps C.deriveU? gens ckH tr comm rPoint vEval a rA rand) =
      .ok (proof, tr8) := by
    unfold romProveIPA
    simp only [hU, hk_nz, hk_le62, h2k_le, show (a.size != 2 ^ rPoint.size) = false by simp [ha_sz],
      show (!C.ipaOps.affineIsOnCurve ckH) = false by simp [hckH],
      Bool.or_false, Bool.false_eq_true, ↓reduceIte]
    rw [evalWithAnswerFn_bind, hsqW_eq]
    dsimp only
    rw [beq_false_of_ne hw_nz]; simp only [Bool.false_eq_true, ↓reduceIte]
    rw [evalWithAnswerFn_bind]
    have hrds_eq : romProveIPARounds C.ipaOps trOps uScaled ckH rand rPoint.size 0 tr5 a
        (EqPoly.evals rPoint) (gens.extract 0 (2 ^ rPoint.size)) rA
        (Array.emptyWithCapacity rPoint.size) (Array.emptyWithCapacity rPoint.size) =
        romProveIPARounds C.ipaOps trOps uScaled ckH rand k 0 tr5 a b g rA #[] #[] := by
      rw [hcap]
    rw [hrds_eq, hprove_loop]
    simp only [haF_sz, hbF_sz, hgF_sz, Nat.zero_lt_one, ↓reduceDIte, evalWithAnswerFn_bind,
      evalWithAnswerFn_pure]
    rfl
  refine ⟨proof, tr8, hprove_ok, ?_⟩
  -- Verification side
  have hL_sz : proof.L.size = k := hls_sz
  have hR_sz : proof.R.size = k := hrs_sz
  have hL_on : ∀ i (_hi : i < k) (hLi : i < proof.L.size), C.ipaOps.affineIsOnCurve proof.L[i] = true :=
    fun i hi hLi => (htail_props i hi hLi (hR_sz.symm ▸ hi) (hus_sz.symm ▸ hi)).1
  have hR_on : ∀ i (_hi : i < k) (hRi : i < proof.R.size), C.ipaOps.affineIsOnCurve proof.R[i] = true :=
    fun i hi hRi => (htail_props i hi (hL_sz.symm ▸ hi) hRi (hus_sz.symm ▸ hi)).2.1
  have hL_all : proof.L.all C.ipaOps.affineIsOnCurve = true :=
    Array.all_eq_true.mpr fun i hi => hL_on i (hL_sz ▸ hi) hi
  have hR_all : proof.R.all C.ipaOps.affineIsOnCurve = true :=
    Array.all_eq_true.mpr fun i hi => hR_on i (hR_sz ▸ hi) hi
  let uInvs := batchInvert us
  have huInvs_sz : uInvs.size = k := by dsimp only [uInvs]; rw [batchInvert_size, hus_sz]
  let s' := foldGenScalars proof.z1 us uInvs
  have hs'_sz : s'.size = 2 ^ k := by
    dsimp only [s']; rw [foldGenScalars_size, huInvs_sz, hus_sz, min_self]
  have hgAcc_ok : C.commitChecked ck s' = .ok (C.commit ck s') :=
    C.commitChecked_eq_commit ck s' (by rw [hs'_sz]; exact hgens_le)
  have hgAcc_on : C.isOnJac (C.commit ck s') :=
    CommitmentModel.commit_isOnCurve hPed s' (by rw [hs'_sz]; exact hgens_le)
  have hgAcc_G : C.toGJ (C.commit ck s') = (FieldModel.toNat proof.z1) • C.toG g0 := by
    rw [CommitmentModel.commit_toGJ_fin hPed s' hs'_sz hgens_le,
      hgen_loop proof.z1 hus_sz (by omega)]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hs'_get : s'[i.val]'(hs'_sz.symm ▸ i.isLt) =
        (foldGenScalars proof.z1 us (us.map (·⁻¹)))[i.val]'(by
          rw [foldGenScalars_size, Array.size_map, hus_sz, min_self]; exact i.isLt) := by
      simp only [← ArrayLemmas.array_getD_eq_getElem s' i.val 0 (by rw [hs'_sz]; exact i.isLt),
        ← ArrayLemmas.array_getD_eq_getElem (foldGenScalars proof.z1 us (us.map (·⁻¹))) i.val 0
          (by rw [foldGenScalars_size, Array.size_map, hus_sz, min_self]; exact i.isLt)]
      dsimp only [s', uInvs]; rw [huInvs_eq]
    have hg_get : (C.ckGens ck)[i.val]'(lt_of_lt_of_le i.isLt hgens_le) =
        g[i.val]'(hg_sz.symm ▸ i.isLt) := by
      simp only [g, Array.getElem_extract, Nat.zero_add]; rfl
    change FieldModel.toNat (s'[i.val]'(hs'_sz.symm ▸ i.isLt)) •
        C.toG ((C.ckGens ck)[i.val]'(lt_of_lt_of_le i.isLt hgens_le)) = _
    rw [hs'_get, hg_get]
  let lhsBase := C.ipaOps.jacAdd (C.ipaOps.affineScalarMul comm c)
    (C.ipaOps.affineScalarMul uScaled (c * vEval))
  have hlhsBase_on : C.isOnJac lhsBase :=
    C.jacAdd_onCurve _ _ (C.affineScalarMul_onCurve comm c hC_on)
      (C.affineScalarMul_onCurve uScaled (c * vEval) huScaled_on)
  have hlhsBase_G : C.toGJ lhsBase =
      (FieldModel.toNat c) • (C.toG comm + (FieldModel.toNat vEval) • C.toG uScaled) := by
    dsimp only [lhsBase]
    rw [C.jacAdd_toG _ _ (C.affineScalarMul_onCurve comm c hC_on)
        (C.affineScalarMul_onCurve uScaled (c * vEval) huScaled_on),
      C.affineScalarMul_toG comm c hC_on, C.affineScalarMul_toG uScaled (c * vEval) huScaled_on,
      toNat_mul_smul (hPed.order_dvd _), smul_add]
  obtain ⟨hloop_on, hloop_G⟩ := verifyLhsLoop_spec (C := C) proof.L proof.R us uInvs c
    hls_sz hrs_sz hus_sz huInvs_sz (fun i hi => hL_on i hi (hls_sz.symm ▸ hi))
    (fun i hi => hR_on i hi (hrs_sz.symm ▸ hi)) k 0 (Nat.sub_zero _).symm (Nat.zero_le _) lhsBase
    hlhsBase_on
  let lhs := C.ipaOps.jacAdd (IPACore.verifyLhsLoop C.ipaOps proof.L proof.R us uInvs c 0 lhsBase)
    (C.ipaOps.affineToJac rSchnorr)
  let rhs := C.ipaOps.jacAdd (C.ipaOps.jacAdd (C.commit ck s')
    (C.ipaOps.affineScalarMul uScaled (proof.z1 * b0))) (C.ipaOps.affineScalarMul ckH proof.z2)
  have hlhs_on : C.isOnJac lhs := C.jacAdd_onCurve _ _ hloop_on (C.affineToJac_onCurve _ hrSchnorr_on)
  have hrhs_on : C.isOnJac rhs := C.jacAdd_onCurve _ _
    (C.jacAdd_onCurve _ _ hgAcc_on (C.affineScalarMul_onCurve uScaled (proof.z1 * b0) huScaled_on))
    (C.affineScalarMul_onCurve ckH proof.z2 hckH)
  have halg_G : C.toGJ lhs = C.toGJ rhs := by
    have hL_eq : C.toGJ lhs =
        (FieldModel.toNat c) • (C.toG comm + (FieldModel.toNat vEval) • C.toG uScaled) +
        (∑ t : Fin k,
          ((FieldModel.toNat (c * (us[t.val]'(hus_sz.symm ▸ t.isLt) *
              us[t.val]'(hus_sz.symm ▸ t.isLt)))) • C.toG (ls[t.val]'(hls_sz.symm ▸ t.isLt)) +
           (FieldModel.toNat (c * (uInvs[t.val]'(huInvs_sz.symm ▸ t.isLt) *
              uInvs[t.val]'(huInvs_sz.symm ▸ t.isLt)))) • C.toG (rs[t.val]'(hrs_sz.symm ▸ t.isLt)))) +
        C.toG rSchnorr := by
      dsimp only [lhs]
      rw [C.jacAdd_toG _ _ hloop_on (C.affineToJac_onCurve _ hrSchnorr_on),
        C.affineToJac_toG _ hrSchnorr_on, hloop_G, hlhsBase_G]
      simp only [Nat.zero_add]; rfl
    have hR_eq : C.toGJ rhs =
        (FieldModel.toNat proof.z1) • C.toG g0 +
        (FieldModel.toNat (proof.z1 * b0)) • C.toG uScaled +
        (FieldModel.toNat proof.z2) • C.toG ckH := by
      dsimp only [rhs]
      rw [C.jacAdd_toG _ _ (C.jacAdd_onCurve _ _ hgAcc_on
          (C.affineScalarMul_onCurve uScaled (proof.z1 * b0) huScaled_on))
          (C.affineScalarMul_onCurve ckH proof.z2 hckH),
        C.jacAdd_toG _ _ hgAcc_on (C.affineScalarMul_onCurve uScaled (proof.z1 * b0) huScaled_on),
        C.affineScalarMul_toG uScaled (proof.z1 * b0) huScaled_on,
        C.affineScalarMul_toG ckH proof.z2 hckH, hgAcc_G]
    have hcomm_G : (∑ i : Fin (2 ^ k),
          (FieldModel.toNat (a[i.val]'(ha_sz.symm ▸ i.isLt))) •
            C.toG (g[i.val]'(hg_sz.symm ▸ i.isLt))) +
        (FieldModel.toNat (MLE.innerProd a b)) • C.toG uScaled +
        (FieldModel.toNat rA) • C.toG ckH =
        C.toG comm + (FieldModel.toNat vEval) • C.toG uScaled := by
      rw [hC_open, ← hv_eq]
      have hsum_g : (∑ i : Fin (2 ^ k),
            (FieldModel.toNat (a[i.val]'(ha_sz.symm ▸ i.isLt))) •
              C.toG (g[i.val]'(hg_sz.symm ▸ i.isLt))) =
          ∑ i : Fin (2 ^ k),
            (FieldModel.toNat (a[i.val]'(ha_sz.symm ▸ i.isLt))) •
              C.toG (gens[i.val]'(lt_of_lt_of_le i.isLt hgens_le)) :=
        Finset.sum_congr rfl fun i _ => by
          simp only [g, Array.getElem_extract, Nat.zero_add]
      rw [hsum_g]; abel
    have hloop_c := congrArg ((FieldModel.toNat c) • ·)
      (halg_loop (by omega) (by omega) (by omega) hls_sz hrs_sz hus_sz)
    rw [hcomm_G] at hloop_c
    simp only [smul_add, Finset.smul_sum] at hloop_c
    have hsum_c : (∑ t : Fin k,
          ((FieldModel.toNat c) • (FieldModel.toNat (us[t.val]'(hus_sz.symm ▸ t.isLt) *
              us[t.val]'(hus_sz.symm ▸ t.isLt))) • C.toG (ls[t.val]'(hls_sz.symm ▸ t.isLt)) +
           (FieldModel.toNat c) • (FieldModel.toNat ((us[t.val]'(hus_sz.symm ▸ t.isLt))⁻¹ *
              (us[t.val]'(hus_sz.symm ▸ t.isLt))⁻¹)) • C.toG (rs[t.val]'(hrs_sz.symm ▸ t.isLt)))) =
        ∑ t : Fin k,
          ((FieldModel.toNat (c * (us[t.val]'(hus_sz.symm ▸ t.isLt) *
              us[t.val]'(hus_sz.symm ▸ t.isLt)))) • C.toG (ls[t.val]'(hls_sz.symm ▸ t.isLt)) +
           (FieldModel.toNat (c * (uInvs[t.val]'(huInvs_sz.symm ▸ t.isLt) *
              uInvs[t.val]'(huInvs_sz.symm ▸ t.isLt)))) • C.toG (rs[t.val]'(hrs_sz.symm ▸ t.isLt))) := by
      refine Finset.sum_congr rfl fun t _ => ?_
      have huinv_t : uInvs[t.val]'(huInvs_sz.symm ▸ t.isLt) =
          (us[t.val]'(hus_sz.symm ▸ t.isLt))⁻¹ := by
        simp only [uInvs]
        exact batchInvert_getElem us (by rw [hus_sz]; exact t.isLt)
      simp only [huinv_t, toNat_mul_smul (hPed.order_dvd _)]
    have hschnorr_lhs : (FieldModel.toNat c) • (FieldModel.toNat a0) • C.toG g0 +
          (FieldModel.toNat c) • (FieldModel.toNat (a0 * b0)) • C.toG uScaled +
          (FieldModel.toNat c) • (FieldModel.toNat rAFinal) • C.toG ckH + C.toG rSchnorr =
        C.toGJ rhs := by
      rw [hR_eq, hrSchnorr_G]
      simp only [proof, add_mul, toNat_mul_smul (hPed.order_dvd _),
        toNat_add_smul (hPed.order_dvd _), mul_assoc]
      abel
    rw [hL_eq, ← hschnorr_lhs, smul_add, hloop_c, ← hsum_c]
  have hjac_eq : C.ipaOps.jacEq lhs rhs = true :=
    (C.jacEq_iff lhs rhs hlhs_on hrhs_on).mpr halg_G
  have h2k_le_ck : decide (2 ^ rPoint.size > (C.ckGens ck).size) = false :=
    decide_eq_false (Nat.not_lt.mpr hgens_le)
  unfold romVerifyIPA
  dsimp only [proof, ckH] at hL_all hR_all hckH ⊢
  simp only [hU, hk_nz, hk_le62, h2k_le_ck,
    hU_on, hckH, hC_on, hrSchnorr_on, hL_all, hR_all, Bool.not_true, Bool.or_false]
  simp only [hls_sz, hrs_sz, show k = rPoint.size from rfl, bne_self_eq_false,
    Bool.or_false, Bool.false_eq_true, ↓reduceIte]
  rw [evalWithAnswerFn_bind, hsqW_eq]
  dsimp only
  rw [beq_false_of_ne hw_nz]; simp only [Bool.false_eq_true, ↓reduceIte, evalWithAnswerFn_bind]
  have hrep_eq : romReplayIPARounds trOps C.side proof.L proof.R 0 tr5
      (Array.emptyWithCapacity rPoint.size) =
      romReplayIPARounds trOps C.side ls rs 0 tr5 #[] := by
    rw [show (Array.emptyWithCapacity rPoint.size : Array F) = #[] from Array.toList_inj.mp rfl]
  rw [hrep_eq, hrep_loop]
  simp only [evalWithAnswerFn_bind]
  have hsqC_eq : evalWithAnswerFn fSha (trOps.squeeze (trOps.absorbPoint tr6 "ipa_schnorr" proof.rSchnorr) "ipa_schnorr") =
      (c, tr8) := rfl
  rw [hsqC_eq]
  dsimp only
  erw [hgAcc_ok]
  dsimp only
  have hjac' : (!C.ipaOps.jacEq lhs rhs) = false := by simp [hjac_eq]
  rw [show computeFinalB rPoint us (batchInvert us) = b0 from hb0_final.symm]
  change evalWithAnswerFn fSha (if (!C.ipaOps.jacEq lhs rhs) = true then _ else pure (Except.ok tr8)) = _
  simp only [hjac', Bool.false_eq_true, ↓reduceIte, evalWithAnswerFn_pure]

private theorem romProveProductDeg2_complete {F Affine : Type}
    [FieldModel F] [TranscriptField F] [LawfulTranscriptField F]
    (trOps : ROTranscriptOps F Affine) (fSha : QueryImpl Sha256ROSpec Id)
    (label : String) (numRounds : Nat) (tr : ROTranscript) (a b : Array F)
    (ha : a.size = 2 ^ numRounds) (hb : b.size = 2 ^ numRounds) :
    let roundFn := fun (st : Array F × Array F) (half : Nat) =>
      let (y0, y1, y2) := Sumcheck.productRoundEvals st.1 st.2 half 0 0 0 0
      UniPolyDeg2.fromEvals y0 y1 y2
    let bindFn := fun (st : Array F × Array F) (rj : F) =>
      (MLE.bindFirst st.1 rj, MLE.bindFirst st.2 rj)
    let res := evalWithAnswerFn fSha
      (romProveSumcheckRounds trOps roundFn (fun p => #[p.c0, p.c2]) bindFn label numRounds 0 tr
        (a, b) #[] #[])
    res.1.size = numRounds ∧ res.2.1.size = numRounds ∧
    evalWithAnswerFn fSha
      (romVerifySumcheckRounds trOps (fun p => #[p.c0, p.c2]) UniPolyDeg2.eval label
        res.1 0 (MLE.innerProd a b) #[] tr) =
      (res.2.1, MLE.eval a res.2.1 * MLE.eval b res.2.1, res.2.2.2) := by
  have h := romSumcheckRounds_complete trOps fSha
    (fun (st : Array F × Array F) half =>
      let (y0, y1, y2) := Sumcheck.productRoundEvals st.1 st.2 half 0 0 0 0
      UniPolyDeg2.fromEvals y0 y1 y2)
    (fun p => #[p.c0, p.c2]) UniPolyDeg2.eval
    (fun (st : Array F × Array F) rj => (MLE.bindFirst st.1 rj, MLE.bindFirst st.2 rj))
    (fun st k => st.1.size = 2 ^ k ∧ st.2.size = 2 ^ k)
    (fun st => MLE.innerProd st.1 st.2)
    (fun st r => MLE.eval st.1 r * MLE.eval st.2 r)
    (fun _ _ _ => True)
    (fun st k rj hst => ⟨by rw [MLE.bindFirst_size, hst.1]; simp [Nat.pow_succ],
      by rw [MLE.bindFirst_size, hst.2]; simp [Nat.pow_succ]⟩)
    (fun st k rj hst => by
      have ha2 : st.1.size = 2 * 2 ^ k := by rw [hst.1, Nat.pow_succ, Nat.mul_comm]
      have hb2 : st.2.size = 2 * 2 ^ k := by rw [hst.2, Nat.pow_succ, Nat.mul_comm]
      have hev := productRoundEvals_eq_poly_rom st.1 st.2 (2 ^ k) (by omega) (by omega)
      have hstep := deg2_fromEvals_step_rom (rj := rj)
        (productRoundPoly_natDegree_le st.1 st.2 (2 ^ k))
        (productRoundPoly_eval_zero_add_one st.1 st.2 (2 ^ k) ha2 hb2)
        ⟨hev.1, hev.2.1, hev.2.2⟩
      dsimp only at hstep ⊢
      rw [hstep, productRoundPoly_eval st.1 st.2 (2 ^ k) ha2 hb2 rj])
    (fun st hst => by
      rw [mle_eval_of_size_one_rom _ hst.1, mle_eval_of_size_one_rom _ hst.2,
        MLE.innerProd_eq_sum_of_size hst.1 hst.2]
      simp)
    (fun st k rj rTail hst hrt => by
      rw [eval_bindFirst_pow2_rom hst.1 rj hrt, eval_bindFirst_pow2_rom hst.2 rj hrt])
    (fun _ _ => trivial) (fun _ _ _ _ _ _ _ _ => trivial)
    label numRounds 0 (Nat.zero_le _) tr (a, b) #[] #[] (by simpa using And.intro ha hb) rfl rfl
  rcases h with ⟨hp, hr, _, _, _, hv⟩
  refine ⟨hp, hr, ?_⟩
  simpa only [show ∀ (xs : Array F), xs.extract 0 xs.size = xs from fun xs => by simp] using hv

private theorem romProveBatchDeg2_complete {F Affine : Type}
    [FieldModel F] [TranscriptField F] [LawfulTranscriptField F]
    (trOps : ROTranscriptOps F Affine) (fSha : QueryImpl Sha256ROSpec Id)
    (label : String) (numRounds : Nat) (tr : ROTranscript) (w e bW bE : Array F) (beta : F)
    (hw : w.size = 2 ^ numRounds) (he : e.size = 2 ^ numRounds)
    (hbW : bW.size = 2 ^ numRounds) (hbE : bE.size = 2 ^ numRounds) :
    let roundFn := fun (st : Array F × Array F × Array F × Array F) (half : Nat) =>
      let (y0, y1, y2) := Sumcheck.batchRoundEvals st.1 st.2.1 st.2.2.1 st.2.2.2 beta half 0 0 0 0
      UniPolyDeg2.fromEvals y0 y1 y2
    let bindFn := fun (st : Array F × Array F × Array F × Array F) (rj : F) =>
      (MLE.bindFirst st.1 rj, MLE.bindFirst st.2.1 rj,
       MLE.bindFirst st.2.2.1 rj, MLE.bindFirst st.2.2.2 rj)
    let res := evalWithAnswerFn fSha
      (romProveSumcheckRounds trOps roundFn (fun p => #[p.c0, p.c2]) bindFn label numRounds 0 tr
        (w, e, bW, bE) #[] #[])
    let stF := res.2.2.1
    res.1.size = numRounds ∧ res.2.1.size = numRounds ∧
    stF.1.getD 0 0 = MLE.eval w res.2.1 ∧
    stF.2.1.getD 0 0 = MLE.eval e res.2.1 ∧
    evalWithAnswerFn fSha
      (romVerifySumcheckRounds trOps (fun p => #[p.c0, p.c2]) UniPolyDeg2.eval label
        res.1 0 (MLE.innerProd w bW + beta * MLE.innerProd e bE) #[] tr) =
      (res.2.1,
       stF.1.getD 0 0 * MLE.eval bW res.2.1 + beta * stF.2.1.getD 0 0 * MLE.eval bE res.2.1,
       res.2.2.2) := by
  let S := Array F × Array F × Array F × Array F
  have h := romSumcheckRounds_complete trOps fSha
    (fun (st : S) half =>
      let (y0, y1, y2) := Sumcheck.batchRoundEvals st.1 st.2.1 st.2.2.1 st.2.2.2 beta half 0 0 0 0
      UniPolyDeg2.fromEvals y0 y1 y2)
    (fun p => #[p.c0, p.c2]) UniPolyDeg2.eval
    (fun (st : S) rj => (MLE.bindFirst st.1 rj, MLE.bindFirst st.2.1 rj,
      MLE.bindFirst st.2.2.1 rj, MLE.bindFirst st.2.2.2 rj))
    (fun (st : S) k => st.1.size = 2 ^ k ∧ st.2.1.size = 2 ^ k ∧
      st.2.2.1.size = 2 ^ k ∧ st.2.2.2.size = 2 ^ k)
    (fun (st : S) => MLE.innerProd st.1 st.2.2.1 + beta * MLE.innerProd st.2.1 st.2.2.2)
    (fun (st : S) r => MLE.eval st.1 r * MLE.eval st.2.2.1 r +
      beta * MLE.eval st.2.1 r * MLE.eval st.2.2.2 r)
    (fun st0 stEnd rs => stEnd.1.getD 0 0 = MLE.eval st0.1 rs ∧
      stEnd.2.1.getD 0 0 = MLE.eval st0.2.1 rs)
    (fun st k rj hst => ⟨by rw [MLE.bindFirst_size, hst.1]; simp [Nat.pow_succ],
      by rw [MLE.bindFirst_size, hst.2.1]; simp [Nat.pow_succ],
      by rw [MLE.bindFirst_size, hst.2.2.1]; simp [Nat.pow_succ],
      by rw [MLE.bindFirst_size, hst.2.2.2]; simp [Nat.pow_succ]⟩)
    (fun st k rj hst => by
      have hw2 : st.1.size = 2 * 2 ^ k := by rw [hst.1, Nat.pow_succ, Nat.mul_comm]
      have he2 : st.2.1.size = 2 * 2 ^ k := by rw [hst.2.1, Nat.pow_succ, Nat.mul_comm]
      have hbw2 : st.2.2.1.size = 2 * 2 ^ k := by rw [hst.2.2.1, Nat.pow_succ, Nat.mul_comm]
      have hbe2 : st.2.2.2.size = 2 * 2 ^ k := by rw [hst.2.2.2, Nat.pow_succ, Nat.mul_comm]
      have hev := batchRoundEvals_eq_poly_rom st.1 st.2.1 st.2.2.1 st.2.2.2 beta (2 ^ k)
        (by omega) (by omega) (by omega) (by omega)
      have hsum : (batchRoundPoly st.1 st.2.1 st.2.2.1 st.2.2.2 beta (2 ^ k)).eval 0 +
          (batchRoundPoly st.1 st.2.1 st.2.2.1 st.2.2.2 beta (2 ^ k)).eval 1 =
          MLE.innerProd st.1 st.2.2.1 + beta * MLE.innerProd st.2.1 st.2.2.2 := by
        rw [batchRoundPoly_eval_zero_add_one st.1 st.2.1 st.2.2.1 st.2.2.2 beta (2 ^ k)]
        exact batchSumOf_eq_innerProd st.1 st.2.1 st.2.2.1 st.2.2.2 beta (2 * 2 ^ k)
          hw2 he2 hbw2 hbe2
      have hstep := deg2_fromEvals_step_rom (rj := rj)
        (batchRoundPoly_natDegree_le st.1 st.2.1 st.2.2.1 st.2.2.2 beta (2 ^ k))
        hsum ⟨hev.1, hev.2.1, hev.2.2⟩
      dsimp only at hstep ⊢
      rw [hstep, batchRoundPoly_eval st.1 st.2.1 st.2.2.1 st.2.2.2 beta (2 ^ k)
        hw2 he2 hbw2 hbe2 rj]
      exact batchSumOf_eq_innerProd _ _ _ _ beta (2 ^ k)
        (by rw [MLE.bindFirst_size, hw2]; omega) (by rw [MLE.bindFirst_size, he2]; omega)
        (by rw [MLE.bindFirst_size, hbw2]; omega) (by rw [MLE.bindFirst_size, hbe2]; omega))
    (fun st hst => by
      rw [mle_eval_of_size_one_rom _ hst.1, mle_eval_of_size_one_rom _ hst.2.1,
        mle_eval_of_size_one_rom _ hst.2.2.1, mle_eval_of_size_one_rom _ hst.2.2.2,
        MLE.innerProd_eq_sum_of_size hst.1 hst.2.2.1,
        MLE.innerProd_eq_sum_of_size hst.2.1 hst.2.2.2]
      simp; ring)
    (fun st k rj rTail hst hrt => by
      rw [eval_bindFirst_pow2_rom hst.1 rj hrt, eval_bindFirst_pow2_rom hst.2.1 rj hrt,
        eval_bindFirst_pow2_rom hst.2.2.1 rj hrt, eval_bindFirst_pow2_rom hst.2.2.2 rj hrt])
    (fun st hst => ⟨by rw [ArrayLemmas.array_getD_eq_getElem _ 0 0 (by omega),
        mle_eval_of_size_one_rom _ hst.1],
      by rw [ArrayLemmas.array_getD_eq_getElem _ 0 0 (by omega),
        mle_eval_of_size_one_rom _ hst.2.1]⟩)
    (fun st stEnd k rj rTail hst hrt hind =>
      ⟨by rw [← eval_bindFirst_pow2_rom hst.1 rj hrt]; exact hind.1,
       by rw [← eval_bindFirst_pow2_rom hst.2.1 rj hrt]; exact hind.2⟩)
    label numRounds 0 (Nat.zero_le _) tr (w, e, bW, bE) #[] #[]
    (by simpa using ⟨hw, he, hbW, hbE⟩) rfl rfl
  rcases h with ⟨hp, hr, _, hinv, _, hv⟩
  dsimp only at hinv hv
  simp only [show ∀ (xs : Array F), xs.extract 0 xs.size = xs from fun xs => by simp] at hinv hv
  refine ⟨hp, hr, hinv.1, hinv.2, ?_⟩
  rw [hv, hinv.1, hinv.2]

private theorem romProveOuterDeg3_complete {F Affine : Type}
    [FieldModel F] [TranscriptField F] [LawfulTranscriptField F]
    (trOps : ROTranscriptOps F Affine) (fSha : QueryImpl Sha256ROSpec Id)
    (label : String) (numRounds : Nat) (tr : ROTranscript)
    (eqTau az bz cz e : Array F) (u : F)
    (hq : eqTau.size = 2 ^ numRounds) (ha : az.size = 2 ^ numRounds)
    (hb : bz.size = 2 ^ numRounds) (hc : cz.size = 2 ^ numRounds) (he : e.size = 2 ^ numRounds)
    (hclaim0 : ∑ i : Fin (2 ^ numRounds),
      eqTau[i.val]'(hq.symm ▸ i.isLt) *
        (az[i.val]'(ha.symm ▸ i.isLt) * bz[i.val]'(hb.symm ▸ i.isLt) -
          u * cz[i.val]'(hc.symm ▸ i.isLt) - e[i.val]'(he.symm ▸ i.isLt)) = 0) :
    let roundFn := fun (st : Array F × Array F × Array F × Array F × Array F) (half : Nat) =>
      let (cq, ca, cb, cc, ce) := st
      let (y0, y1, y2, y3) := Sumcheck.outerRoundEvals cq ca cb cc ce u half 0 0 0 0 0
      UniPolyDeg3.fromEvals y0 y1 y2 y3
    let bindFn := fun (st : Array F × Array F × Array F × Array F × Array F) (rj : F) =>
      let (cq, ca, cb, cc, ce) := st
      (MLE.bindFirst cq rj, MLE.bindFirst ca rj, MLE.bindFirst cb rj,
       MLE.bindFirst cc rj, MLE.bindFirst ce rj)
    let res := evalWithAnswerFn fSha
      (romProveSumcheckRounds trOps roundFn (fun p => #[p.c0, p.c2, p.c3]) bindFn label numRounds 0
        tr (eqTau, az, bz, cz, e) #[] #[])
    let stF := res.2.2.1
    res.1.size = numRounds ∧ res.2.1.size = numRounds ∧
    stF.2.1.getD 0 0 = MLE.eval az res.2.1 ∧
    stF.2.2.1.getD 0 0 = MLE.eval bz res.2.1 ∧
    stF.2.2.2.1.getD 0 0 = MLE.eval cz res.2.1 ∧
    stF.2.2.2.2.getD 0 0 = MLE.eval e res.2.1 ∧
    evalWithAnswerFn fSha
      (romVerifySumcheckRounds trOps (fun p => #[p.c0, p.c2, p.c3]) UniPolyDeg3.eval label
        res.1 0 0 #[] tr) =
      (res.2.1,
       MLE.eval eqTau res.2.1 * (stF.2.1.getD 0 0 * stF.2.2.1.getD 0 0 -
         u * stF.2.2.2.1.getD 0 0 - stF.2.2.2.2.getD 0 0),
       res.2.2.2) := by
  let S := Array F × Array F × Array F × Array F × Array F
  let claimFn : S → F := fun st =>
    ∑ i ∈ Finset.range st.1.size, st.1.getD i 0 *
      (st.2.1.getD i 0 * st.2.2.1.getD i 0 - u * st.2.2.2.1.getD i 0 - st.2.2.2.2.getD i 0)
  have h := romSumcheckRounds_complete trOps fSha
    (fun (st : S) half =>
      let (y0, y1, y2, y3) := Sumcheck.outerRoundEvals st.1 st.2.1 st.2.2.1 st.2.2.2.1 st.2.2.2.2 u half 0 0 0 0 0
      UniPolyDeg3.fromEvals y0 y1 y2 y3)
    (fun p => #[p.c0, p.c2, p.c3]) UniPolyDeg3.eval
    (fun (st : S) rj => (MLE.bindFirst st.1 rj, MLE.bindFirst st.2.1 rj,
      MLE.bindFirst st.2.2.1 rj, MLE.bindFirst st.2.2.2.1 rj, MLE.bindFirst st.2.2.2.2 rj))
    (fun (st : S) k => st.1.size = 2 ^ k ∧ st.2.1.size = 2 ^ k ∧
      st.2.2.1.size = 2 ^ k ∧ st.2.2.2.1.size = 2 ^ k ∧ st.2.2.2.2.size = 2 ^ k)
    claimFn
    (fun (st : S) r => MLE.eval st.1 r * (MLE.eval st.2.1 r * MLE.eval st.2.2.1 r -
      u * MLE.eval st.2.2.2.1 r - MLE.eval st.2.2.2.2 r))
    (fun st0 stEnd rs =>
      stEnd.2.1.getD 0 0 = MLE.eval st0.2.1 rs ∧
      stEnd.2.2.1.getD 0 0 = MLE.eval st0.2.2.1 rs ∧
      stEnd.2.2.2.1.getD 0 0 = MLE.eval st0.2.2.2.1 rs ∧
      stEnd.2.2.2.2.getD 0 0 = MLE.eval st0.2.2.2.2 rs)
    (fun st k rj hst => ⟨by rw [MLE.bindFirst_size, hst.1]; simp [Nat.pow_succ],
      by rw [MLE.bindFirst_size, hst.2.1]; simp [Nat.pow_succ],
      by rw [MLE.bindFirst_size, hst.2.2.1]; simp [Nat.pow_succ],
      by rw [MLE.bindFirst_size, hst.2.2.2.1]; simp [Nat.pow_succ],
      by rw [MLE.bindFirst_size, hst.2.2.2.2]; simp [Nat.pow_succ]⟩)
    (fun st k rj hst => by
      have hq2 : st.1.size = 2 * 2 ^ k := by rw [hst.1, Nat.pow_succ, Nat.mul_comm]
      have ha2 : st.2.1.size = 2 * 2 ^ k := by rw [hst.2.1, Nat.pow_succ, Nat.mul_comm]
      have hb2 : st.2.2.1.size = 2 * 2 ^ k := by rw [hst.2.2.1, Nat.pow_succ, Nat.mul_comm]
      have hc2 : st.2.2.2.1.size = 2 * 2 ^ k := by rw [hst.2.2.2.1, Nat.pow_succ, Nat.mul_comm]
      have he2 : st.2.2.2.2.size = 2 * 2 ^ k := by rw [hst.2.2.2.2, Nat.pow_succ, Nat.mul_comm]
      have hev := outerRoundEvals_eq_poly_rom st.1 st.2.1 st.2.2.1 st.2.2.2.1 st.2.2.2.2 u (2 ^ k)
        (by omega) (by omega) (by omega) (by omega) (by omega)
      have hsum : (outerRoundPoly st.1 st.2.1 st.2.2.1 st.2.2.2.1 st.2.2.2.2 u (2 ^ k)).eval 0 +
          (outerRoundPoly st.1 st.2.1 st.2.2.1 st.2.2.2.1 st.2.2.2.2 u (2 ^ k)).eval 1 =
          claimFn st := by
        rw [outerRoundPoly_eval_zero_add_one st.1 st.2.1 st.2.2.1 st.2.2.2.1 st.2.2.2.2 u (2 ^ k)]
        unfold outerSumOf; dsimp only [claimFn]; rw [hq2]
      have hstep := deg3_fromEvals_step_rom (rj := rj)
        (outerRoundPoly_natDegree_le st.1 st.2.1 st.2.2.1 st.2.2.2.1 st.2.2.2.2 u (2 ^ k))
        hsum ⟨hev.1, hev.2.1, hev.2.2.1, hev.2.2.2⟩
      dsimp only at hstep ⊢
      rw [hstep, outerRoundPoly_eval st.1 st.2.1 st.2.2.1 st.2.2.2.1 st.2.2.2.2 u (2 ^ k)
        hq2 ha2 hb2 hc2 he2 rj]
      dsimp only [claimFn]
      unfold outerSumOf
      rw [MLE.bindFirst_size, hq2, show (2 * 2 ^ k) / 2 = 2 ^ k by omega])
    (fun st hst => by
      dsimp only [claimFn]
      simp only [hst.1, Nat.pow_zero, Finset.sum_range_one]
      rw [mle_eval_of_size_one_rom _ hst.1, mle_eval_of_size_one_rom _ hst.2.1,
        mle_eval_of_size_one_rom _ hst.2.2.1, mle_eval_of_size_one_rom _ hst.2.2.2.1,
        mle_eval_of_size_one_rom _ hst.2.2.2.2]
      simp [hst.1, hst.2.1, hst.2.2.1, hst.2.2.2.1, hst.2.2.2.2])
    (fun st k rj rTail hst hrt => by
      rw [eval_bindFirst_pow2_rom hst.1 rj hrt, eval_bindFirst_pow2_rom hst.2.1 rj hrt,
        eval_bindFirst_pow2_rom hst.2.2.1 rj hrt, eval_bindFirst_pow2_rom hst.2.2.2.1 rj hrt,
        eval_bindFirst_pow2_rom hst.2.2.2.2 rj hrt])
    (fun st hst => ⟨by rw [ArrayLemmas.array_getD_eq_getElem _ 0 0 (by omega),
        mle_eval_of_size_one_rom _ hst.2.1],
      by rw [ArrayLemmas.array_getD_eq_getElem _ 0 0 (by omega),
        mle_eval_of_size_one_rom _ hst.2.2.1],
      by rw [ArrayLemmas.array_getD_eq_getElem _ 0 0 (by omega),
        mle_eval_of_size_one_rom _ hst.2.2.2.1],
      by rw [ArrayLemmas.array_getD_eq_getElem _ 0 0 (by omega),
        mle_eval_of_size_one_rom _ hst.2.2.2.2]⟩)
    (fun st stEnd k rj rTail hst hrt hind =>
      ⟨by rw [← eval_bindFirst_pow2_rom hst.2.1 rj hrt]; exact hind.1,
       by rw [← eval_bindFirst_pow2_rom hst.2.2.1 rj hrt]; exact hind.2.1,
       by rw [← eval_bindFirst_pow2_rom hst.2.2.2.1 rj hrt]; exact hind.2.2.1,
       by rw [← eval_bindFirst_pow2_rom hst.2.2.2.2 rj hrt]; exact hind.2.2.2⟩)
    label numRounds 0 (Nat.zero_le _) tr (eqTau, az, bz, cz, e) #[] #[]
    (by simpa using ⟨hq, ha, hb, hc, he⟩) rfl rfl
  rcases h with ⟨hp, hr, _, hinv, _, hv⟩
  have hcl : claimFn (eqTau, az, bz, cz, e) = 0 := by
    dsimp only [claimFn]
    rw [hq, ← Fin.sum_univ_eq_sum_range]
    convert hclaim0 using 2 with i
    simp [hq, ha, hb, hc, he]
  dsimp only at hinv hv
  simp only [show ∀ (xs : Array F), xs.extract 0 xs.size = xs from fun xs => by simp] at hinv hv
  rw [hcl] at hv
  refine ⟨hp, hr, hinv.1, hinv.2.1, hinv.2.2.1, hinv.2.2.2, ?_⟩
  rw [hv, hinv.1, hinv.2.1, hinv.2.2.1, hinv.2.2.2]

private theorem romSpartan_complete
    {F Comm Jac CK StdInst RelInst G : Type}
    [FieldModel F] [TranscriptField F] [LawfulTranscriptField F] [AddCommGroup G]
    [C : LawfulCommitmentCurve F Comm Jac CK StdInst RelInst G]
    {ck : CK} (hPed : LawfulCommitmentKey (C := C) ck)
    (trOps : ROTranscriptOps F Comm) (fSha : QueryImpl Sha256ROSpec Id)
    (hSqNZ : ∀ tr label, (evalWithAnswerFn fSha (trOps.squeezeNonZero tr label)).1 ≠ 0)
    (hSqArr : ∀ tr label n, (evalWithAnswerFn fSha (trOps.squeezeArray tr label n)).1.size = n)
    (deriveU : Comm) (hU : C.deriveU? = some deriveU)
    (shape : R1CSShape F) (U : RelInst) (W : RelaxedR1CSWitness F) (ipaRand : IPARandomness F)
    (hSat : C.isSatRelaxed shape ck U W = true)
    (hMinKey : shape.ipaKeySize ≤ (C.ckGens ck).size)
    (hNumKPos : 1 ≤ shape.numRoundsK) (hNumKLe : shape.numRoundsK ≤ 62)
    (hUS : (2 ^ shape.numRoundsK) * 64 < USize.size)
    (tr : ROTranscript) :
    ∃ (proof : RelaxedR1CSSNARK Comm F) (trOut : ROTranscript),
      evalWithAnswerFn fSha (romProveSpartan C.spartanOps trOps C.side C.deriveU?
        C.ckGens C.ckH shape ck tr U W ipaRand) = .ok (proof, trOut) ∧
      evalWithAnswerFn fSha (romVerifySpartan C.spartanOps trOps C.side C.deriveU?
        C.ckH C.commitChecked shape ck tr U proof) = .ok trOut := by
  obtain ⟨hck, hAuxK, hConsK, hW_sz, hE_sz, hsatC, hcW, hcE⟩ :=
    (CommitmentModel.isSatRelaxed_iff_satRelaxedAt hPed shape U W).mp hSat
  rw [extract_zero_of_size_eq W.W hW_sz, extract_zero_of_size_eq W.E hE_sz] at hsatC
  have ⟨hwf, _, _, hX_sz, _⟩ := hsatC
  have hcons := shape.paddedCons_eq_pow2
  have hvars := shape.paddedVarsHalf_eq_pow2
  have hkPow := shape.ipaKeySize_eq_pow2
  have honW : C.ipaOps.affineIsOnCurve (C.rnifsOps.instCommW U) = true := by
    rw [hcW]; exact hPed.commitBlindedAffine_isOnCurve W.W W.rW (by omega)
  have honE : C.ipaOps.affineIsOnCurve (C.rnifsOps.instCommE U) = true := by
    rw [hcE]; exact hPed.commitBlindedAffine_isOnCurve W.E W.rE (by omega)
  have hproveIn : SpartanCore.checkProveInputs C.spartanOps C.side shape ck U W = .ok () :=
    SpartanCore.checkProveInputs_ok C.spartanOps C.side shape ck U W hwf
      (by rw [C.spartanOps_instX]; exact hX_sz)
      (by rw [C.spartanOps_ckGensSize, ← C.ckGens_size ck]; exact hMinKey)
      hW_sz hE_sz
  have hverIn : SpartanCore.checkVerifyInputs C.spartanOps C.side shape ck U = .ok () :=
    SpartanCore.checkVerifyInputs_ok C.spartanOps C.side shape ck U hwf
      (by rw [C.spartanOps_instX]; exact hX_sz)
      (by rw [C.spartanOps_ckGensSize, ← C.ckGens_size ck]; exact hMinKey)
      (by rw [C.spartanOps_ipaOps, C.spartanOps_instCommW]; exact honW)
      (by rw [C.spartanOps_ipaOps, C.spartanOps_instCommE]; exact honE)
  let u := C.spartanOps.instU U
  let x := C.spartanOps.instX U
  let sX := shape.numRoundsX; let sY := shape.numRoundsY; let k := shape.numRoundsK
  have hu_eq : u = C.rnifsOps.instU U := by dsimp only [u]; rw [C.spartanOps_instU]
  have hx_eq : x = C.rnifsOps.instX U := by dsimp only [x]; rw [C.spartanOps_instX]
  rw [← hu_eq, ← hx_eq] at hsatC
  rw [← hx_eq] at hX_sz
  let tr0 := trOps.absorbScalarArray (trOps.absorbScalar
    (trOps.absorbPoint (trOps.absorbPoint
      (ROTranscript.absorbU64 (ROTranscript.absorbU64
        (ROTranscript.absorbU64 tr "spartan_numCons" shape.numCons.toUInt64)
        "spartan_numAux" shape.numAux.toUInt64)
        "spartan_numPub" shape.numPub.toUInt64)
      "spartan_U_commW" (C.spartanOps.instCommW U))
      "spartan_U_commE" (C.spartanOps.instCommE U))
      "spartan_U_u" u) "spartan_U_x" x
  let sqTau := evalWithAnswerFn fSha (trOps.squeezeArray tr0 "outer_tau" sX)
  let tau := sqTau.1; let tr1 := sqTau.2
  have htau_sz : tau.size = sX := hSqArr tr0 "outer_tau" sX
  let abc := shape.mulVecABC (R1CSShape.assembleRelaxed W.W u x)
  let eqTau := EqPoly.evals tau
  let az := MLE.padPow2Zero abc.1 shape.paddedCons
  let bz := MLE.padPow2Zero abc.2.1 shape.paddedCons
  let cz := MLE.padPow2Zero abc.2.2 shape.paddedCons
  let ePadM := MLE.padPow2Zero W.E shape.paddedCons
  have hq_sz : eqTau.size = 2 ^ sX := by rw [EqPoly.evals_size, htau_sz]
  have ha_sz : az.size = 2 ^ sX := by
    dsimp only [az, abc, R1CSShape.mulVecABC]
    rw [MLE.padPow2Zero_size, R1CSShape.mulVec_size, ← hcons.1]
    exact max_eq_right hcons.2.1
  have hb_sz : bz.size = 2 ^ sX := by
    have hab := (R1CSShape.isWellFormed_eq_true_iff shape).mp hwf |>.2.2.2.2.1
    dsimp only [bz, abc, R1CSShape.mulVecABC]
    rw [MLE.padPow2Zero_size, R1CSShape.mulVec_size, ← hab, ← hcons.1]
    exact max_eq_right hcons.2.1
  have hc_sz : cz.size = 2 ^ sX := by
    have hac := (R1CSShape.isWellFormed_eq_true_iff shape).mp hwf |>.2.2.2.2.2.1
    dsimp only [cz, abc, R1CSShape.mulVecABC]
    rw [MLE.padPow2Zero_size, R1CSShape.mulVec_size, ← hac, ← hcons.1]
    exact max_eq_right hcons.2.1
  have he_sz : ePadM.size = 2 ^ sX := by
    rw [MLE.padPow2Zero_size, hE_sz, ← hcons.1, max_eq_right hcons.2.1]
  have houter0 : ∑ i : Fin (2 ^ sX), eqTau[i.val]'(hq_sz.symm ▸ i.isLt) *
      (az[i.val]'(ha_sz.symm ▸ i.isLt) * bz[i.val]'(hb_sz.symm ▸ i.isLt) -
        u * cz[i.val]'(hc_sz.symm ▸ i.isLt) - ePadM[i.val]'(he_sz.symm ▸ i.isLt)) = 0 :=
    spartan_outerSum_eq_zero shape W u x tau hsatC htau_sz
  let outerRound : (Array F × Array F × Array F × Array F × Array F) → Nat → UniPolyDeg3 F :=
    fun st half =>
      let (cq, ca, cb, cc, ce) := st
      let (y0, y1, y2, y3) := Sumcheck.outerRoundEvals cq ca cb cc ce u half 0 0 0 0 0
      UniPolyDeg3.fromEvals y0 y1 y2 y3
  let outerBind : (Array F × Array F × Array F × Array F × Array F) → F →
      (Array F × Array F × Array F × Array F × Array F) :=
    fun st rj =>
      let (cq, ca, cb, cc, ce) := st
      (MLE.bindFirst cq rj, MLE.bindFirst ca rj, MLE.bindFirst cb rj,
       MLE.bindFirst cc rj, MLE.bindFirst ce rj)
  let outerRes := evalWithAnswerFn fSha (romProveSumcheckRounds trOps outerRound
    (fun p => #[p.c0, p.c2, p.c3]) outerBind "outer" sX 0 tr1
    (eqTau, az, bz, cz, ePadM) #[] #[])
  let outerPolys := outerRes.1; let rX := outerRes.2.1
  let aF := outerRes.2.2.1.2.1; let bF := outerRes.2.2.1.2.2.1
  let cF := outerRes.2.2.1.2.2.2.1; let eF := outerRes.2.2.1.2.2.2.2
  let tr2 := outerRes.2.2.2
  have hOut_props := romProveOuterDeg3_complete trOps fSha "outer" sX tr1 eqTau az bz cz ePadM u
    hq_sz ha_sz hb_sz hc_sz he_sz houter0
  have houterP_sz : outerPolys.size = sX := hOut_props.1
  have hrX_sz : rX.size = sX := hOut_props.2.1
  let vA := aF.getD 0 0; let vB := bF.getD 0 0; let vC := cF.getD 0 0; let vE := eF.getD 0 0
  have hvA_eq : vA = MLE.eval az rX := hOut_props.2.2.1
  have hvB_eq : vB = MLE.eval bz rX := hOut_props.2.2.2.1
  have hvC_eq : vC = MLE.eval cz rX := hOut_props.2.2.2.2.1
  have hvE_eq : vE = MLE.eval ePadM rX := hOut_props.2.2.2.2.2.1
  have hOuterVer : evalWithAnswerFn fSha (romVerifySumcheckRounds trOps (fun p => #[p.c0, p.c2, p.c3])
      UniPolyDeg3.eval "outer" outerPolys 0 0 #[] tr1) =
      (rX, EqPoly.eval tau rX * (vA * vB - u * vC - vE), tr2) := by
    have hv := hOut_props.2.2.2.2.2.2
    dsimp only at hv
    rw [MLE.eval_eqPoly_evals tau rX (by rw [htau_sz, hrX_sz])] at hv
    exact hv
  let tr2' := trOps.absorbScalarArray tr2 "outer_evals" #[vA, vB, vC, vE]
  let sqIn := evalWithAnswerFn fSha (trOps.squeeze tr2' "inner_r")
  let rIn := sqIn.1; let tr3 := sqIn.2
  let mRx := MLE.buildBoundMatrixRowComb shape (EqPoly.evals rX) rIn
  let zPad := MLE.assembleSplitZ shape W.W u x
  have hmRx_sz : mRx.size = 2 ^ sY := by
    rw [MLE.buildBoundMatrixRowComb_size, shape.two_paddedVarsHalf_eq_pow2]
  have hzPad_sz : zPad.size = 2 ^ sY := by
    dsimp only [zPad, sY]; unfold MLE.assembleSplitZ
    simp only [Array.size_append, MLE.padPow2Zero_size, hW_sz, hX_sz, List.size_toArray,
      List.length_cons, List.length_nil, zero_add]
    have hvars2 := shape.two_paddedVarsHalf_eq_pow2
    have hWle := hvars.2.1
    have hXle := hvars.2.2.1
    omega
  let innerRound : (Array F × Array F) → Nat → UniPolyDeg2 F := fun st half =>
    let (y0, y1, y2) := Sumcheck.productRoundEvals st.1 st.2 half 0 0 0 0
    UniPolyDeg2.fromEvals y0 y1 y2
  let innerBind : (Array F × Array F) → F → (Array F × Array F) :=
    fun st rj => (MLE.bindFirst st.1 rj, MLE.bindFirst st.2 rj)
  let innerRes := evalWithAnswerFn fSha (romProveSumcheckRounds trOps innerRound
    (fun p => #[p.c0, p.c2]) innerBind "inner" sY 0 tr3 (mRx, zPad) #[] #[])
  let innerPolys := innerRes.1; let rY := innerRes.2.1; let tr4 := innerRes.2.2.2
  have hInn_props := romProveProductDeg2_complete trOps fSha "inner" sY tr3 mRx zPad hmRx_sz hzPad_sz
  have hinnerP_sz : innerPolys.size = sY := hInn_props.1
  have hrY_sz : rY.size = sY := hInn_props.2.1
  have hsIn0_eq : MLE.innerProd mRx zPad = vA + rIn * vB + rIn * rIn * vC := by
    rw [hvA_eq, hvB_eq, hvC_eq]
    exact spartan_innerProd_eq shape W u x rX rIn hsatC hrX_sz
  have hry_pos : 0 < rY.size := by rw [hrY_sz]; exact shape.numRoundsY_pos
  let rY0 := rY[0]'hry_pos
  let r'Y := rY.extract 1 rY.size
  let vW := MLE.eval (MLE.padPow2Zero W.W shape.paddedVarsHalf) r'Y
  have hr'Y_sz : r'Y.size = shape.numRoundsW := by
    dsimp only [r'Y]; rw [Array.size_extract, hrY_sz]; dsimp only [sY]; unfold R1CSShape.numRoundsY; omega
  have hInnerVer : evalWithAnswerFn fSha (romVerifySumcheckRounds trOps (fun p => #[p.c0, p.c2])
      UniPolyDeg2.eval "inner" innerPolys 0 (vA + rIn * vB + rIn * rIn * vC) #[] tr3) =
      (rY,
       ((MLE.evalSparseABC shape rX rY).1 + rIn * (MLE.evalSparseABC shape rX rY).2.1 +
         rIn * rIn * (MLE.evalSparseABC shape rX rY).2.2) *
         ((1 - rY0) * vW + rY0 * MLE.evalUX u x r'Y),
       tr4) := by
    have hv := hInn_props.2.2
    rw [hsIn0_eq, spartan_innerFinal_eq shape W u x rX rY rIn hsatC hrX_sz hrY_sz] at hv
    exact hv
  let tr4' := trOps.absorbScalar tr4 "inner_vW" vW
  let sqBeta := evalWithAnswerFn fSha (trOps.squeeze tr4' "batch_beta")
  let beta := sqBeta.1; let tr5 := sqBeta.2
  let wPadK := MLE.padPow2Zero W.W shape.ipaKeySize
  let ePadK := MLE.padPow2Zero W.E shape.ipaKeySize
  have hwPadK_sz : wPadK.size = 2 ^ k := by
    rw [MLE.padPow2Zero_size, ← hkPow.1, max_eq_right (le_trans (by omega) hkPow.2.2.1)]
  have hePadK_sz : ePadK.size = 2 ^ k := by
    rw [MLE.padPow2Zero_size, ← hkPow.1, max_eq_right (le_trans (by omega) hkPow.2.1)]
  let bW := EqPoly.evals (MLE.liftPointMSB k r'Y)
  let bE := EqPoly.evals (MLE.liftPointMSB k rX)
  have hbW_sz : bW.size = 2 ^ k := by
    rw [EqPoly.evals_size, MLE.liftPointMSB_size k r'Y (hr'Y_sz ▸ hkPow.2.2.2.2.2.1)]
  have hbE_sz : bE.size = 2 ^ k := by
    rw [EqPoly.evals_size, MLE.liftPointMSB_size k rX (hrX_sz ▸ hkPow.2.2.2.2.1)]
  let batchRound : (Array F × Array F × Array F × Array F) → Nat → UniPolyDeg2 F := fun st half =>
    let (cw, ce, cbW, cbE) := st
    let (y0, y1, y2) := Sumcheck.batchRoundEvals cw ce cbW cbE beta half 0 0 0 0
    UniPolyDeg2.fromEvals y0 y1 y2
  let batchBind : (Array F × Array F × Array F × Array F) → F →
      (Array F × Array F × Array F × Array F) := fun st rj =>
    let (cw, ce, cbW, cbE) := st
    (MLE.bindFirst cw rj, MLE.bindFirst ce rj, MLE.bindFirst cbW rj, MLE.bindFirst cbE rj)
  let batchRes := evalWithAnswerFn fSha (romProveSumcheckRounds trOps batchRound
    (fun p => #[p.c0, p.c2]) batchBind "batch" k 0 tr5 (wPadK, ePadK, bW, bE) #[] #[])
  let batchPolys := batchRes.1; let rU := batchRes.2.1
  let wF := batchRes.2.2.1.1; let eF' := batchRes.2.2.1.2.1; let tr6 := batchRes.2.2.2
  have hBat_props := romProveBatchDeg2_complete trOps fSha "batch" k tr5 wPadK ePadK bW bE beta
    hwPadK_sz hePadK_sz hbW_sz hbE_sz
  have hbatchP_sz : batchPolys.size = k := hBat_props.1
  have hrU_sz : rU.size = k := hBat_props.2.1
  let wU := wF.getD 0 0; let eU := eF'.getD 0 0
  have hwU_eq : wU = MLE.eval wPadK rU := hBat_props.2.2.1
  have heU_eq : eU = MLE.eval ePadK rU := hBat_props.2.2.2.1
  have hBat_claim0 : MLE.innerProd wPadK bW + beta * MLE.innerProd ePadK bE = vW + beta * vE := by
    rw [hvE_eq]; exact spartan_batchInnerProd_eq shape W u x rX r'Y beta hsatC hrX_sz hr'Y_sz
  have hBatchVer : evalWithAnswerFn fSha (romVerifySumcheckRounds trOps (fun p => #[p.c0, p.c2])
      UniPolyDeg2.eval "batch" batchPolys 0 (vW + beta * vE) #[] tr5) =
      (rU, wU * EqPoly.eval (MLE.liftPointMSB k r'Y) rU +
        beta * eU * EqPoly.eval (MLE.liftPointMSB k rX) rU, tr6) := by
    have hv := hBat_props.2.2.2.2
    rw [hBat_claim0, MLE.eval_eqPoly_evals _ rU (by rw [MLE.liftPointMSB_size k r'Y (hr'Y_sz ▸ hkPow.2.2.2.2.2.1), hrU_sz]),
      MLE.eval_eqPoly_evals _ rU (by rw [MLE.liftPointMSB_size k rX (hrX_sz ▸ hkPow.2.2.2.2.1), hrU_sz])] at hv
    exact hv
  let tr6' := trOps.absorbScalarArray tr6 "batch_evals" #[wU, eU]
  let sqAlpha := evalWithAnswerFn fSha (trOps.squeeze tr6' "ipa_alpha")
  let alpha := sqAlpha.1; let tr7 := sqAlpha.2
  let cComb := SpartanCore.combineCommitments C.ipaOps (C.spartanOps.instCommW U)
    (C.spartanOps.instCommE U) alpha
  let aVec := vecAddScaled wPadK ePadK alpha
  have haVec_sz : aVec.size = 2 ^ k := by
    rw [vecAddScaled_size, hwPadK_sz, hePadK_sz, max_self]
  have hcomb := CommitmentModel.combineCommitments_spec (C := C)
    (C.spartanOps.instCommW U) (C.spartanOps.instCommE U) alpha
    (by rw [C.spartanOps_instCommW]; exact honW) (by rw [C.spartanOps_instCommE]; exact honE)
  have hcW_pad : C.spartanOps.instCommW U = C.commitBlindedAffine ck wPadK W.rW := by
    rw [C.spartanOps_instCommW, hcW]
    dsimp only [wPadK]; unfold MLE.padPow2Zero
    split
    · exact (CommitmentModel.commitBlindedAffine_append_replicate_zero hPed W.W
        (shape.ipaKeySize - W.W.size) W.rW
        (by rw [hW_sz, Nat.add_sub_cancel' (by omega)]; exact hMinKey)).symm
    · rfl
  have hcE_pad : C.spartanOps.instCommE U = C.commitBlindedAffine ck ePadK W.rE := by
    rw [C.spartanOps_instCommE, hcE]
    dsimp only [ePadK]; unfold MLE.padPow2Zero
    split
    · exact (CommitmentModel.commitBlindedAffine_append_replicate_zero hPed W.E
        (shape.ipaKeySize - W.E.size) W.rE
        (by rw [hE_sz, Nat.add_sub_cancel' (by omega)]; exact hMinKey)).symm
    · rfl
  have haVec_sz' : aVec.size = 2 ^ rU.size := by rw [haVec_sz, hrU_sz]
  have hcComb_open : C.toG cComb =
      (∑ i : Fin (2 ^ rU.size),
        (FieldModel.toNat (aVec[i.val]'(haVec_sz'.symm ▸ i.isLt))) •
          C.toG ((C.ckGens ck)[i.val]'(lt_of_lt_of_le i.isLt (by rw [hrU_sz]; dsimp only [k]; rw [← hkPow.1]; exact hMinKey)))) +
      (FieldModel.toNat (W.rW + alpha * W.rE)) • C.toG (C.ckH ck) := by
    dsimp only [cComb, aVec]
    rw [hcomb.2, hcW_pad, hcE_pad,
      ← CommitmentModel.commitBlindedAffine_vecAddScaled_toG hPed W.rW W.rE alpha
        (hwPadK_sz.trans hePadK_sz.symm) (by rw [hwPadK_sz, ← hkPow.1]; exact hMinKey)]
    exact CommitmentModel.commitBlindedAffine_toG_fin hPed (vecAddScaled wPadK ePadK alpha)
      haVec_sz' (W.rW + alpha * W.rE) (by rw [hrU_sz]; dsimp only [k]; rw [← hkPow.1]; exact hMinKey)
  have hvEval_eq : wU + alpha * eU = MLE.innerProd aVec (EqPoly.evals rU) := by
    dsimp only [aVec]
    rw [← MLE.eval_eq_dot_evals _ _ (by rw [haVec_sz, hrU_sz]),
      MLE.eval_vecAddScaled wPadK ePadK rU alpha (hwPadK_sz.trans hePadK_sz.symm)
        (by rw [hwPadK_sz, hrU_sz]),
      hwU_eq, heU_eq]
  obtain ⟨ipaPrf, tr8, hipaPrv, hipaVer⟩ := romIPA_complete hPed trOps fSha hSqNZ deriveU hU tr7
    cComb rU (wU + alpha * eU) aVec (W.rW + alpha * W.rE) ipaRand
    (hrU_sz ▸ hNumKPos) (hrU_sz ▸ hNumKLe) (hrU_sz ▸ haVec_sz)
    (by rw [hrU_sz]; dsimp only [k]; rw [← hkPow.1]; exact hMinKey)
    (by rw [hrU_sz]; exact hUS) hcomb.1 hvEval_eq hcComb_open
  let proof : RelaxedR1CSSNARK Comm F :=
    ⟨⟨outerPolys⟩, vA, vB, vC, vE, ⟨innerPolys⟩, vW, ⟨batchPolys⟩, wU, eU, ipaPrf⟩
  have hsqTau : evalWithAnswerFn fSha (trOps.squeezeArray tr0 "outer_tau" sX) = (tau, tr1) := rfl
  have hsqIn : evalWithAnswerFn fSha (trOps.squeeze tr2' "inner_r") = (rIn, tr3) := rfl
  have hsqB : evalWithAnswerFn fSha (trOps.squeeze tr4' "batch_beta") = (beta, tr5) := rfl
  have hsqA : evalWithAnswerFn fSha (trOps.squeeze tr6' "ipa_alpha") = (alpha, tr7) := rfl
  refine ⟨proof, tr8, ?_, ?_⟩
  · unfold romProveSpartan
    rw [hproveIn]
    dsimp only
    rw [evalWithAnswerFn_bind, hsqTau]; dsimp only
    rw [evalWithAnswerFn_bind]
    have houtEq : evalWithAnswerFn fSha (romProveSumcheckRounds trOps outerRound (fun p => #[p.c0, p.c2, p.c3])
        outerBind "outer" sX 0 tr1 (EqPoly.evals tau, MLE.padPow2Zero abc.1 shape.paddedCons,
          MLE.padPow2Zero abc.2.1 shape.paddedCons, MLE.padPow2Zero abc.2.2 shape.paddedCons,
          MLE.padPow2Zero W.E shape.paddedCons)
        (Array.emptyWithCapacity sX) (Array.emptyWithCapacity sX)) = outerRes := by
      have hc1 : Array.emptyWithCapacity sX = (#[] : Array (UniPolyDeg3 F)) := Array.toList_inj.mp rfl
      have hc2 : Array.emptyWithCapacity sX = (#[] : Array F) := Array.toList_inj.mp rfl
      rw [hc1, hc2]
    rw [houtEq]
    rw [evalWithAnswerFn_bind, hsqIn]; dsimp only
    rw [evalWithAnswerFn_bind]
    have hinnEq : evalWithAnswerFn fSha (romProveSumcheckRounds trOps innerRound (fun p => #[p.c0, p.c2])
        innerBind "inner" sY 0 tr3 (mRx, zPad) (Array.emptyWithCapacity sY) (Array.emptyWithCapacity sY)) =
        innerRes := by
      have hc1 : Array.emptyWithCapacity sY = (#[] : Array (UniPolyDeg2 F)) := Array.toList_inj.mp rfl
      have hc2 : Array.emptyWithCapacity sY = (#[] : Array F) := Array.toList_inj.mp rfl
      rw [hc1, hc2]
    rw [hinnEq]
    rw [evalWithAnswerFn_bind, hsqB]; dsimp only
    rw [evalWithAnswerFn_bind]
    have hbatEq : evalWithAnswerFn fSha (romProveSumcheckRounds trOps batchRound (fun p => #[p.c0, p.c2])
        batchBind "batch" k 0 tr5 (wPadK, ePadK, bW, bE) (Array.emptyWithCapacity k) (Array.emptyWithCapacity k)) =
        batchRes := by
      have hc1 : Array.emptyWithCapacity k = (#[] : Array (UniPolyDeg2 F)) := Array.toList_inj.mp rfl
      have hc2 : Array.emptyWithCapacity k = (#[] : Array F) := Array.toList_inj.mp rfl
      rw [hc1, hc2]
    rw [hbatEq]
    rw [evalWithAnswerFn_bind, hsqA]; dsimp only
    rw [evalWithAnswerFn_bind, C.spartanOps_ipaOps]
    erw [hipaPrv]
    simp only [evalWithAnswerFn_pure]; rfl
  · unfold romVerifySpartan
    rw [hverIn]
    dsimp only
    have hP1 : proof.outerProof.polys = outerPolys := rfl
    have hP2 : proof.innerProof.polys = innerPolys := rfl
    have hP3 : proof.batchProof.polys = batchPolys := rfl
    have hv1 : proof.vA = vA := rfl; have hv2 : proof.vB = vB := rfl
    have hv3 : proof.vC = vC := rfl; have hv4 : proof.vE = vE := rfl
    have hvW' : proof.vW = vW := rfl
    have hwU' : proof.wU = wU := rfl; have heU' : proof.eU = eU := rfl
    have hIpa' : proof.ipaProof = ipaPrf := rfl
    rw [hP1, hP2, hP3, hv1, hv2, hv3, hv4, hvW', hwU', heU', hIpa']
    simp only [show outerPolys.size = shape.numRoundsX from houterP_sz,
      show innerPolys.size = shape.numRoundsY from hinnerP_sz,
      show batchPolys.size = shape.numRoundsK from hbatchP_sz,
      bne_self_eq_false, Bool.or_false, Bool.false_eq_true, ↓reduceIte]
    have hsqTau1 : (evalWithAnswerFn fSha (trOps.squeezeArray tr0 "outer_tau" shape.numRoundsX)).1 = tau := rfl
    have hsqTau2 : (evalWithAnswerFn fSha (trOps.squeezeArray tr0 "outer_tau" shape.numRoundsX)).2 = tr1 := rfl
    have hsqIn1 : (evalWithAnswerFn fSha (trOps.squeeze tr2' "inner_r")).1 = rIn := rfl
    have hsqIn2 : (evalWithAnswerFn fSha (trOps.squeeze tr2' "inner_r")).2 = tr3 := rfl
    have hsqB1 : (evalWithAnswerFn fSha (trOps.squeeze tr4' "batch_beta")).1 = beta := rfl
    have hsqB2 : (evalWithAnswerFn fSha (trOps.squeeze tr4' "batch_beta")).2 = tr5 := rfl
    have hsqA1 : (evalWithAnswerFn fSha (trOps.squeeze tr6' "ipa_alpha")).1 = alpha := rfl
    have hsqA2 : (evalWithAnswerFn fSha (trOps.squeeze tr6' "ipa_alpha")).2 = tr7 := rfl
    rw [evalWithAnswerFn_bind, hsqTau1, hsqTau2]
    rw [evalWithAnswerFn_bind, show (Array.emptyWithCapacity shape.numRoundsX : Array F) = #[] from
        Array.toList_inj.mp rfl,
      show evalWithAnswerFn fSha (romVerifySumcheckRounds trOps (fun p => #[p.c0, p.c2, p.c3])
          UniPolyDeg3.eval "outer" outerPolys 0 0 #[] tr1) =
        (rX, EqPoly.eval tau rX * (vA * vB - u * vC - vE), tr2) from hOuterVer]
    dsimp only
    rw [bne_self_eq_false]; simp only [Bool.false_eq_true, ↓reduceIte]
    rw [evalWithAnswerFn_bind, hsqIn1, hsqIn2]
    rw [evalWithAnswerFn_bind, show (Array.emptyWithCapacity shape.numRoundsY : Array F) = #[] from
        Array.toList_inj.mp rfl,
      show evalWithAnswerFn fSha (romVerifySumcheckRounds trOps (fun p => #[p.c0, p.c2])
          UniPolyDeg2.eval "inner" innerPolys 0 (vA + rIn * vB + rIn * rIn * vC) #[] tr3) = _ from
        hInnerVer]
    dsimp only
    dsimp only [rY0, u, x, r'Y]
    simp only [hry_pos, ↓reduceDIte, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
    rw [evalWithAnswerFn_bind, hsqB1, hsqB2]
    rw [evalWithAnswerFn_bind, show (Array.emptyWithCapacity shape.numRoundsK : Array F) = #[] from
        Array.toList_inj.mp rfl,
      show evalWithAnswerFn fSha (romVerifySumcheckRounds trOps (fun p => #[p.c0, p.c2])
          UniPolyDeg2.eval "batch" batchPolys 0 (vW + beta * vE) #[] tr5) = _ from hBatchVer]
    dsimp only
    rw [bne_self_eq_false]; simp only [Bool.false_eq_true, ↓reduceIte]
    rw [evalWithAnswerFn_bind, hsqA1, hsqA2]
    rw [C.spartanOps_ipaOps, C.spartanOps_ckGensSize, ← C.ckGens_size ck]
    exact hipaVer

private theorem romProveCompressedSNARKFull_eq_ok {arity : Nat} {UserH : Type}
    {pp : PublicParams arity UserH} {recSnark : RecursiveSNARK arity} {rand : CompressRandomness}
    {f : QueryImpl NovaROSpec Id}
    {T : Array PallasFp} {commT : Vesta.Affine}
    {rU2' : Vesta.RelaxedR1CSInstance} {rW2' : RelaxedR1CSWitness PallasFp}
    {uRand1 : Pallas.RelaxedR1CSInstance} {wRand1 : RelaxedR1CSWitness VestaFp}
    {uRand2 : Vesta.RelaxedR1CSInstance} {wRand2 : RelaxedR1CSWitness PallasFp}
    {zkFoldPrimary : RelaxedNIFSProof Pallas.RelaxedR1CSInstance Pallas.Affine}
    {u1Star : Pallas.RelaxedR1CSInstance} {w1Star : RelaxedR1CSWitness VestaFp} {trP1 : ROTranscript}
    {snarkPrimary : RelaxedR1CSSNARK Pallas.Affine VestaFp} {trP2 : ROTranscript}
    {zkFoldSecondary : RelaxedNIFSProof Vesta.RelaxedR1CSInstance Vesta.Affine}
    {u2Star : Vesta.RelaxedR1CSInstance} {w2Star : RelaxedR1CSWitness PallasFp} {trS1 : ROTranscript}
    {snarkSecondary : RelaxedR1CSSNARK Vesta.Affine PallasFp} {trS2 : ROTranscript}
    (hValidC : pp.isValidForCompression = true)
    (hValHdr : CompressedSNARK.validateIVCHeader pp.digest recSnark.i recSnark.z0 recSnark.zi
      recSnark.rU1 recSnark.rU2 recSnark.l_u2 recSnark.ri1 recSnark.ri2 = .ok ())
    (hSecPre : (!pp.shapeSecondary.isWellFormed ||
        decide (pp.shapeSecondary.minGenerators > pp.ckSecondary.gens.size) ||
        recSnark.rW2.W.size != pp.shapeSecondary.numAux ||
        recSnark.rW2.E.size != pp.shapeSecondary.numCons ||
        recSnark.l_w2.W.size != pp.shapeSecondary.numAux ||
        recSnark.rU2.x.size != pp.shapeSecondary.numPub ||
        recSnark.l_u2.x.size != pp.shapeSecondary.numPub ||
        recSnark.rU2.x.size != 2 || recSnark.l_u2.x.size != 2) = false)
    (hcT : Vesta.commitTChecked pp.shapeSecondary pp.ckSecondary
      recSnark.rU2 recSnark.rW2 recSnark.l_u2 recSnark.l_w2 rand.rTnifsU2 = .ok (T, commT))
    (hrU2' : rU2' = recSnark.rU2.fold recSnark.l_u2 commT
      (PallasFp.ofNat ((f (.inr (.inr (Vesta.toCycleNIFSInput pp.digest.primary recSnark.rU2 recSnark.l_u2 commT)))).toNat % 2 ^ nifsChallBits)))
    (hrW2' : rW2' = recSnark.rW2.fold recSnark.l_w2 T rand.rTnifsU2
      (PallasFp.ofNat ((f (.inr (.inr (Vesta.toCycleNIFSInput pp.digest.primary recSnark.rU2 recSnark.l_u2 commT)))).toNat % 2 ^ nifsChallBits)))
    (hfU2 : recSnark.rU2.foldChecked recSnark.l_u2 commT
      (PallasFp.ofNat ((f (.inr (.inr (Vesta.toCycleNIFSInput pp.digest.primary recSnark.rU2 recSnark.l_u2 commT)))).toNat % 2 ^ nifsChallBits)) = .ok rU2')
    (hfW2 : recSnark.rW2.foldChecked recSnark.l_w2 T rand.rTnifsU2
      (PallasFp.ofNat ((f (.inr (.inr (Vesta.toCycleNIFSInput pp.digest.primary recSnark.rU2 recSnark.l_u2 commT)))).toNat % 2 ^ nifsChallBits)) = .ok rW2')
    (hSamp1 : Pallas.sampleRandomSatisfyingRelaxed pp.shapePrimary pp.ckPrimary rand.randPrim = .ok (uRand1, wRand1))
    (hSamp2 : Vesta.sampleRandomSatisfyingRelaxed pp.shapeSecondary pp.ckSecondary rand.randSec = .ok (uRand2, wRand2))
    (hrn1Prv : evalWithAnswerFn ⟨fun q => f (.inl q)⟩ (romProveRelaxedNIFS Pallas.relaxedNIFSOps vestaROTranscriptOps
      pp.shapePrimary pp.ckPrimary
      ((romInitCompressedTranscript pp.digest recSnark.i recSnark.z0 recSnark.zi
        recSnark.rU1 recSnark.rU2 recSnark.l_u2 ⟨commT⟩ recSnark.ri1 recSnark.ri2).absorbU64 "curve_branch" 0)
      recSnark.rU1 recSnark.rW1 uRand1 wRand1 rand.randPrim.rT) = .ok (zkFoldPrimary, u1Star, w1Star, trP1))
    (hsp1Prv : evalWithAnswerFn ⟨fun q => f (.inl q)⟩ (romProveSpartan Pallas.RelaxedR1CSSNARK.ops vestaROTranscriptOps
      "Pallas" Pallas.IPA.deriveU? (·.gens) (·.h) pp.shapePrimary pp.ckPrimary trP1 u1Star w1Star rand.ipaPrim) =
      .ok (snarkPrimary, trP2))
    (hrn2Prv : evalWithAnswerFn ⟨fun q => f (.inl q)⟩ (romProveRelaxedNIFS Vesta.relaxedNIFSOps pallasROTranscriptOps
      pp.shapeSecondary pp.ckSecondary
      ((romInitCompressedTranscript pp.digest recSnark.i recSnark.z0 recSnark.zi
        recSnark.rU1 recSnark.rU2 recSnark.l_u2 ⟨commT⟩ recSnark.ri1 recSnark.ri2).absorbU64 "curve_branch" 1)
      rU2' rW2' uRand2 wRand2 rand.randSec.rT) = .ok (zkFoldSecondary, u2Star, w2Star, trS1))
    (hsp2Prv : evalWithAnswerFn ⟨fun q => f (.inl q)⟩ (romProveSpartan Vesta.RelaxedR1CSSNARK.ops pallasROTranscriptOps
      "Vesta" Vesta.IPA.deriveU? (·.gens) (·.h) pp.shapeSecondary pp.ckSecondary trS1 u2Star w2Star rand.ipaSec) =
      .ok (snarkSecondary, trS2)) :
    evalWithAnswerFn f (romProveCompressedSNARKFull pp recSnark rand) = .ok {
      rU1 := recSnark.rU1, rU2 := recSnark.rU2, l_u2 := recSnark.l_u2,
      nifsU2 := ⟨commT⟩, zkFoldPrimary := zkFoldPrimary, zkFoldSecondary := zkFoldSecondary,
      snarkPrimary := snarkPrimary, snarkSecondary := snarkSecondary,
      zi := recSnark.zi, ri1 := recSnark.ri1, ri2 := recSnark.ri2 } := by
  subst hrU2' hrW2'
  unfold romProveCompressedSNARKFull
  simp only [hValidC, Bool.not_true, Bool.false_eq_true, ↓reduceIte, hValHdr, hSecPre, hcT]
  rw [evalWithAnswerFn_bind, evalWithAnswerFn_vestaNIFS_query]
  rw [hfU2, hfW2]
  dsimp only
  rw [evalWithAnswerFn_liftM_sha256, hSamp1]; dsimp only
  rw [evalWithAnswerFn_bind, hrn1Prv]; dsimp only
  rw [evalWithAnswerFn_bind, hsp1Prv]; dsimp only
  rw [hSamp2]; dsimp only
  rw [evalWithAnswerFn_bind, hrn2Prv]; dsimp only
  rw [evalWithAnswerFn_bind, hsp2Prv]; dsimp only
  rw [evalWithAnswerFn_pure]

private theorem romVerifyCompressedSNARKFullOut_eq_some {arity : Nat} {UserH : Type}
    {pp : PublicParams arity UserH} {proof : CompressedSNARK arity}
    {numSteps : Nat} {z0 : Vector VestaFp arity}
    {f : QueryImpl NovaROSpec Id}
    {u1Star : Pallas.RelaxedR1CSInstance} {trP1 trP2 : ROTranscript}
    {u2Star : Vesta.RelaxedR1CSInstance} {trS1 trS2 : ROTranscript}
    (hValHdr : CompressedSNARK.validateIVCHeader pp.digest numSteps z0 proof.zi
      proof.rU1 proof.rU2 proof.l_u2 proof.ri1 proof.ri2 = .ok ())
    (hSecChk : (!proof.nifsU2.commT.isOnCurve || proof.rU2.x.size != 2 || proof.l_u2.x.size != 2) = false)
    (hrn1Ver : evalWithAnswerFn ⟨fun q => f (.inl q)⟩ (romVerifyRelaxedNIFS "Pallas" Pallas.relaxedNIFSOps
      vestaROTranscriptOps
      ((romInitCompressedTranscript pp.digest numSteps z0 proof.zi
        proof.rU1 proof.rU2 proof.l_u2 proof.nifsU2 proof.ri1 proof.ri2).absorbU64 "curve_branch" 0)
      proof.rU1 proof.zkFoldPrimary) = .ok (u1Star, trP1))
    (hsp1Ver : evalWithAnswerFn ⟨fun q => f (.inl q)⟩ (romVerifySpartan Pallas.RelaxedR1CSSNARK.ops
      vestaROTranscriptOps "Pallas" Pallas.IPA.deriveU? (·.h) BellaNova.Pallas.commitChecked
      pp.shapePrimary pp.ckPrimary trP1 u1Star proof.snarkPrimary) = .ok trP2)
    (hrn2Ver : evalWithAnswerFn ⟨fun q => f (.inl q)⟩ (romVerifyRelaxedNIFS "Vesta" Vesta.relaxedNIFSOps
      pallasROTranscriptOps
      ((romInitCompressedTranscript pp.digest numSteps z0 proof.zi
        proof.rU1 proof.rU2 proof.l_u2 proof.nifsU2 proof.ri1 proof.ri2).absorbU64 "curve_branch" 1)
      (proof.rU2.fold proof.l_u2 proof.nifsU2.commT
        (PallasFp.ofNat ((f (.inr (.inr (Vesta.toCycleNIFSInput pp.digest.primary proof.rU2 proof.l_u2 proof.nifsU2.commT)))).toNat % 2 ^ nifsChallBits)))
      proof.zkFoldSecondary) = .ok (u2Star, trS1))
    (hsp2Ver : evalWithAnswerFn ⟨fun q => f (.inl q)⟩ (romVerifySpartan Vesta.RelaxedR1CSSNARK.ops
      pallasROTranscriptOps "Vesta" Vesta.IPA.deriveU? (·.h) BellaNova.Vesta.commitChecked
      pp.shapeSecondary pp.ckSecondary trS1 u2Star proof.snarkSecondary) = .ok trS2) :
    evalWithAnswerFn f (romVerifyCompressedSNARKFullOut pp proof numSteps z0) = some proof.zi := by
  unfold romVerifyCompressedSNARKFullOut
  rw [evalWithAnswerFn_bind]
  have hver : evalWithAnswerFn f (romVerifyCompressedSNARKFull pp proof numSteps z0) = true := by
    unfold romVerifyCompressedSNARKFull
    simp only [hValHdr, hSecChk, Bool.false_eq_true, ↓reduceIte]
    rw [evalWithAnswerFn_bind, evalWithAnswerFn_vestaNIFS_query]
    rw [evalWithAnswerFn_liftM_sha256]
    rw [evalWithAnswerFn_bind, hrn1Ver]; dsimp only
    rw [evalWithAnswerFn_bind, hsp1Ver]; dsimp only
    rw [evalWithAnswerFn_bind, hrn2Ver]; dsimp only
    rw [evalWithAnswerFn_bind, hsp2Ver, evalWithAnswerFn_pure]
    rfl
  rw [hver, evalWithAnswerFn_pure]
  rfl

private theorem romCompressedSNARKFull_complete {C : Type u} {arity : Nat} {UserH : Type}
    [StepCircuit VestaFp C arity UserH] {step : C}
    {stepSpec : Spec VestaFp UserH (Vec arity) (Vec arity)}
    {pp : PublicParams arity UserH}
    (_hComp : CompiledPublicParams step pp) (_hStep : LawfulStepCircuit step stepSpec)
    (hGen : ValidNovaCompressionGenerators pp)
    {traj : Nat → Vector VestaFp arity} {extraSteps : Nat}
    {recSnark : RecursiveSNARK arity}
    (hzi : recSnark.zi = traj (extraSteps + 1))
    (hInv : IVCInvariant stepSpec pp (traj 0) (extraSteps + 1) recSnark)
    {rand : CompressRandomness}
    (hRand : CompressRandomness.ValidFor rand pp.shapePrimary pp.shapeSecondary)
    (f : QueryImpl NovaROSpec Id) :
    ∃ proof : CompressedSNARK arity,
      evalWithAnswerFn f (romProveCompressedSNARKFull pp recSnark rand) = .ok proof ∧
      evalWithAnswerFn f (romVerifyCompressedSNARKFullOut pp proof (extraSteps + 1) (traj 0)) =
        some (traj (extraSteps + 1)) := by
  have hCompV := (PublicParams.isValidForCompression_iff pp).mp hGen.isValidForCompression
  have hv := (PublicParams.isValid_iff pp).mp hCompV.isValid
  have hPed1 := Pallas.mkPedersenHomomorphic pp.ckPrimary hv.ckPrimary_packed
    hGen.gensPrimary hGen.hPrimary hGen.usizePrimary hGen.orderPrimary
  have hPed2 := Vesta.mkPedersenHomomorphic pp.ckSecondary hv.ckSecondary_packed
    hGen.gensSecondary hGen.hSecondary hGen.usizeSecondary hGen.orderSecondary
  let fSha : QueryImpl Sha256ROSpec Id := ⟨fun q => f (.inl q)⟩
  have hValHdr : CompressedSNARK.validateIVCHeader pp.digest recSnark.i recSnark.z0 recSnark.zi
      recSnark.rU1 recSnark.rU2 recSnark.l_u2 recSnark.ri1 recSnark.ri2 = .ok () :=
    hInv.to_validateIVCHeader_ok
  have hCommitT : ∃ T commT,
      Vesta.commitTChecked pp.shapeSecondary pp.ckSecondary
        recSnark.rU2 recSnark.rW2 recSnark.l_u2 recSnark.l_w2 rand.rTnifsU2 = .ok (T, commT) ∧
      commT.isOnCurve = true ∧
      (∀ r2 : PallasFp,
        recSnark.rU2.foldChecked recSnark.l_u2 commT r2 = .ok (recSnark.rU2.fold recSnark.l_u2 commT r2) ∧
        recSnark.rW2.foldChecked recSnark.l_w2 T rand.rTnifsU2 r2 =
          .ok (recSnark.rW2.fold recSnark.l_w2 T rand.rTnifsU2 r2) ∧
        Vesta.isSatRelaxed pp.shapeSecondary pp.ckSecondary
          (recSnark.rU2.fold recSnark.l_u2 commT r2)
          (recSnark.rW2.fold recSnark.l_w2 T rand.rTnifsU2 r2) = true) := by
    let p := Vesta.commitT pp.shapeSecondary pp.ckSecondary
      recSnark.rU2 recSnark.rW2 recSnark.l_u2 recSnark.l_w2 rand.rTnifsU2
    have hspec := Vesta.commitT_eq_spec hPed2 pp.shapeSecondary recSnark.rU2 recSnark.rW2
      recSnark.l_u2 recSnark.l_w2 rand.rTnifsU2
      (le_trans (le_trans pp.shapeSecondary.paddedCons_eq_pow2.2.1 pp.shapeSecondary.ipaKeySize_eq_pow2.2.1)
        hCompV.ckSecondary_ipa)
    have hfold0 := Vesta.isSatRelaxed_fold hPed2 pp.shapeSecondary hInv.sat_rU2 hInv.sat_l_u2
      rand.rTnifsU2 0
    have hTsz : p.1.size = pp.shapeSecondary.numCons := by
      rw [hspec.1, computeCrossTerm_size]
    have hcommT_on : p.2.isOnCurve = true := by
      rw [hspec.2]
      exact hPed2.commitBlindedAffine_isOnCurve _ _ (by
        rw [hTsz]
        exact le_trans (le_trans pp.shapeSecondary.paddedCons_eq_pow2.2.1
          pp.shapeSecondary.ipaKeySize_eq_pow2.2.1) hCompV.ckSecondary_ipa)
    refine ⟨p.1, p.2, hfold0.1, hcommT_on, fun r2 => ?_⟩
    have hfr := Vesta.isSatRelaxed_fold hPed2 pp.shapeSecondary hInv.sat_rU2 hInv.sat_l_u2
      rand.rTnifsU2 r2
    exact ⟨hfr.2.1, hfr.2.2.1, hfr.2.2.2⟩
  rcases hCommitT with ⟨T, commT, hcT, hcommT_on, hFold2⟩
  obtain ⟨_, _, _, hW2_sz, hE2_sz, hsat2C, _, _⟩ :=
    (CommitmentModel.isSatRelaxed_iff_satRelaxedAt hPed2 pp.shapeSecondary recSnark.rU2 recSnark.rW2).mp
      hInv.sat_rU2
  have hX2_sz := hsat2C.2.2.2.1
  obtain ⟨_, hsatL2C, _⟩ :=
    (Vesta.instLawfulCommitmentCurveVesta.isSat_iff_constraints pp.shapeSecondary pp.ckSecondary
      recSnark.l_u2 recSnark.l_w2).mp hInv.sat_l_u2
  have hlW2_sz := hsatL2C.2.1
  have hlX2_sz := hsatL2C.2.2.1
  have hwfSec : pp.shapeSecondary.isWellFormed = true := hsat2C.1
  have hHdrProp := (CompressedSNARK.validateIVCHeader_eq_ok_iff _ _ _ _ _ _ _ _ _).mp hValHdr
  have hrU2x2 : recSnark.rU2.x.size = 2 := hHdrProp.rU2_x_size
  have hlU2x2 : recSnark.l_u2.x.size = 2 := hHdrProp.l_u2_x_size
  have hPub2 : pp.shapeSecondary.numPub = 2 := by
    rw [← hrU2x2]; exact hX2_sz.symm
  have hX2_sz' : recSnark.rU2.x.size = pp.shapeSecondary.numPub := hX2_sz
  have hlX2_sz' : recSnark.l_u2.x.size = pp.shapeSecondary.numPub := hlX2_sz
  have hSecPre : (!pp.shapeSecondary.isWellFormed ||
      pp.shapeSecondary.minGenerators > pp.ckSecondary.gens.size ||
      recSnark.rW2.W.size != pp.shapeSecondary.numAux ||
      recSnark.rW2.E.size != pp.shapeSecondary.numCons ||
      recSnark.l_w2.W.size != pp.shapeSecondary.numAux ||
      recSnark.rU2.x.size != pp.shapeSecondary.numPub ||
      recSnark.l_u2.x.size != pp.shapeSecondary.numPub ||
      recSnark.rU2.x.size != 2 || recSnark.l_u2.x.size != 2) = false := by
    have hmin2 : pp.shapeSecondary.minGenerators ≤ pp.ckSecondary.gens.size := by
      have h1 := pp.shapeSecondary.paddedCons_eq_pow2.2.1
      have h2 := pp.shapeSecondary.ipaKeySize_eq_pow2.2.1
      have h3 := pp.shapeSecondary.paddedVarsHalf_eq_pow2.2.1
      have h4 := pp.shapeSecondary.ipaKeySize_eq_pow2.2.2.1
      have h5 := hCompV.ckSecondary_ipa
      unfold R1CSShape.minGenerators; omega
    have hgt2 : decide (pp.shapeSecondary.minGenerators > pp.ckSecondary.gens.size) = false :=
      decide_eq_false (Nat.not_lt.mpr hmin2)
    simp [hwfSec, hgt2, hW2_sz, hE2_sz, hlW2_sz, hX2_sz', hlX2_sz', hPub2]
  let inp2 := Vesta.toCycleNIFSInput pp.digest.primary recSnark.rU2 recSnark.l_u2 commT
  let rFull2 := f (.inr (.inr inp2))
  let r2 := PallasFp.ofNat (rFull2.toNat % 2 ^ nifsChallBits)
  let rU2' := recSnark.rU2.fold recSnark.l_u2 commT r2
  let rW2' := recSnark.rW2.fold recSnark.l_w2 T rand.rTnifsU2 r2
  obtain ⟨hfU2, hfW2, hsatU2'⟩ := hFold2 r2
  let nifsU2 : Vesta.NIFSProof := ⟨commT⟩
  let trBase := romInitCompressedTranscript pp.digest recSnark.i recSnark.z0 recSnark.zi
    recSnark.rU1 recSnark.rU2 recSnark.l_u2 nifsU2 recSnark.ri1 recSnark.ri2
  let trPrim := trBase.absorbU64 "curve_branch" 0
  let trSec := trBase.absorbU64 "curve_branch" 1
  have hwfPrim : pp.shapePrimary.isWellFormed = true :=
    ((CommitmentModel.isSatRelaxed_iff_satRelaxedAt hPed1 pp.shapePrimary recSnark.rU1 recSnark.rW1).mp
      hInv.sat_rU1).2.2.2.2.2.1.1
  have hmin1 : pp.shapePrimary.minGenerators ≤ pp.ckPrimary.gens.size := by
    have h1 := pp.shapePrimary.paddedCons_eq_pow2.2.1
    have h2 := pp.shapePrimary.ipaKeySize_eq_pow2.2.1
    have h3 := pp.shapePrimary.paddedVarsHalf_eq_pow2.2.1
    have h4 := pp.shapePrimary.ipaKeySize_eq_pow2.2.2.1
    have h5 := hCompV.ckPrimary_ipa
    unfold R1CSShape.minGenerators; omega
  have hmin2 : pp.shapeSecondary.minGenerators ≤ pp.ckSecondary.gens.size := by
    have h1 := pp.shapeSecondary.paddedCons_eq_pow2.2.1
    have h2 := pp.shapeSecondary.ipaKeySize_eq_pow2.2.1
    have h3 := pp.shapeSecondary.paddedVarsHalf_eq_pow2.2.1
    have h4 := pp.shapeSecondary.ipaKeySize_eq_pow2.2.2.1
    have h5 := hCompV.ckSecondary_ipa
    unfold R1CSShape.minGenerators; omega
  obtain ⟨uRand1, wRand1, hSamp1, hSatRand1⟩ :=
    Pallas.sampleRandomSatisfyingRelaxed_of_validFor hPed1 pp.shapePrimary hwfPrim hmin1
      rand.randPrim hRand.1
  obtain ⟨uRand2, wRand2, hSamp2, hSatRand2⟩ :=
    Vesta.sampleRandomSatisfyingRelaxed_of_validFor hPed2 pp.shapeSecondary hwfSec hmin2
      rand.randSec hRand.2
  obtain ⟨zkFoldPrimary, u1Star, w1Star, trP1, hrn1Prv, hrn1Ver, hsat1Star⟩ :=
    romRelaxedNIFS_complete (C := Pallas.instLawfulCommitmentCurvePallas) hPed1
      vestaROTranscriptOps fSha (evalWithAnswerFn_squeezeNonZero_vesta fSha)
      pp.shapePrimary trPrim (Pallas.computeCrossTermGeneralFast_eq pp.shapePrimary)
      Pallas.RelaxedNIFS.foldInstance_spec Pallas.RelaxedNIFS.foldWitness_eq
      hInv.sat_rU1 hSatRand1 rand.randPrim.rT
  obtain ⟨zkFoldSecondary, u2Star, w2Star, trS1, hrn2Prv, hrn2Ver, hsat2Star⟩ :=
    romRelaxedNIFS_complete (C := Vesta.instLawfulCommitmentCurveVesta) hPed2
      pallasROTranscriptOps fSha (evalWithAnswerFn_squeezeNonZero_pallas fSha)
      pp.shapeSecondary trSec (Vesta.computeCrossTermGeneralFast_eq pp.shapeSecondary)
      Vesta.RelaxedNIFS.foldInstance_spec Vesta.RelaxedNIFS.foldWitness_eq
      hsatU2' hSatRand2 rand.randSec.rT
  obtain ⟨uPallas, huPallas⟩ := Option.isSome_iff_exists.mp hGen.uPallas
  obtain ⟨uVesta, huVesta⟩ := Option.isSome_iff_exists.mp hGen.uVesta
  have hUS1 : (2 ^ pp.shapePrimary.numRoundsK) * 64 < USize.size := by
    rw [← pp.shapePrimary.ipaKeySize_eq_pow2.1]
    exact lt_of_le_of_lt (Nat.mul_le_mul_right 64 hCompV.ckPrimary_ipa) hGen.usizePrimary
  have hUS2 : (2 ^ pp.shapeSecondary.numRoundsK) * 64 < USize.size := by
    rw [← pp.shapeSecondary.ipaKeySize_eq_pow2.1]
    exact lt_of_le_of_lt (Nat.mul_le_mul_right 64 hCompV.ckSecondary_ipa) hGen.usizeSecondary
  obtain ⟨snarkPrimary, trP2, hsp1Prv, hsp1Ver⟩ :=
    romSpartan_complete (C := Pallas.instLawfulCommitmentCurvePallas) hPed1
      vestaROTranscriptOps fSha (evalWithAnswerFn_squeezeNonZero_vesta fSha)
      (evalWithAnswerFn_squeezeArray_vesta fSha) uPallas huPallas pp.shapePrimary
      u1Star w1Star rand.ipaPrim hsat1Star hCompV.ckPrimary_ipa
      pp.shapePrimary.ipaKeySize_eq_pow2.2.2.2.2.2.2
      (le_trans (R1CSShape.numRoundsK_le_of_mul_64_lt_USize pp.shapePrimary
        hCompV.ckPrimary_ipa hGen.usizePrimary) (by decide))
      hUS1 trP1
  obtain ⟨snarkSecondary, trS2, hsp2Prv, hsp2Ver⟩ :=
    romSpartan_complete (C := Vesta.instLawfulCommitmentCurveVesta) hPed2
      pallasROTranscriptOps fSha (evalWithAnswerFn_squeezeNonZero_pallas fSha)
      (evalWithAnswerFn_squeezeArray_pallas fSha) uVesta huVesta pp.shapeSecondary
      u2Star w2Star rand.ipaSec hsat2Star hCompV.ckSecondary_ipa
      pp.shapeSecondary.ipaKeySize_eq_pow2.2.2.2.2.2.2
      (le_trans (R1CSShape.numRoundsK_le_of_mul_64_lt_USize pp.shapeSecondary
        hCompV.ckSecondary_ipa hGen.usizeSecondary) (by decide))
      hUS2 trS1
  let proof : CompressedSNARK arity := {
    rU1 := recSnark.rU1, rU2 := recSnark.rU2, l_u2 := recSnark.l_u2, nifsU2 := nifsU2,
    zkFoldPrimary := zkFoldPrimary, zkFoldSecondary := zkFoldSecondary,
    snarkPrimary := snarkPrimary, snarkSecondary := snarkSecondary,
    zi := recSnark.zi, ri1 := recSnark.ri1, ri2 := recSnark.ri2 }
  have hrn1Prv' : evalWithAnswerFn ⟨fun q => f (.inl q)⟩ (romProveRelaxedNIFS Pallas.relaxedNIFSOps
      vestaROTranscriptOps pp.shapePrimary pp.ckPrimary trPrim recSnark.rU1 recSnark.rW1
      uRand1 wRand1 rand.randPrim.rT) = .ok (zkFoldPrimary, u1Star, w1Star, trP1) := hrn1Prv
  have hsp1Prv' : evalWithAnswerFn ⟨fun q => f (.inl q)⟩ (romProveSpartan Pallas.RelaxedR1CSSNARK.ops
      vestaROTranscriptOps "Pallas" Pallas.IPA.deriveU? (·.gens) (·.h) pp.shapePrimary pp.ckPrimary
      trP1 u1Star w1Star rand.ipaPrim) = .ok (snarkPrimary, trP2) := hsp1Prv
  have hrn2Prv' : evalWithAnswerFn ⟨fun q => f (.inl q)⟩ (romProveRelaxedNIFS Vesta.relaxedNIFSOps
      pallasROTranscriptOps pp.shapeSecondary pp.ckSecondary trSec rU2' rW2'
      uRand2 wRand2 rand.randSec.rT) = .ok (zkFoldSecondary, u2Star, w2Star, trS1) := hrn2Prv
  have hsp2Prv' : evalWithAnswerFn ⟨fun q => f (.inl q)⟩ (romProveSpartan Vesta.RelaxedR1CSSNARK.ops
      pallasROTranscriptOps "Vesta" Vesta.IPA.deriveU? (·.gens) (·.h) pp.shapeSecondary pp.ckSecondary
      trS1 u2Star w2Star rand.ipaSec) = .ok (snarkSecondary, trS2) := hsp2Prv
  have htrPrim_eq : (romInitCompressedTranscript pp.digest (extraSteps + 1) (traj 0) proof.zi
      proof.rU1 proof.rU2 proof.l_u2 proof.nifsU2 proof.ri1 proof.ri2).absorbU64 "curve_branch" 0 =
      trPrim := by simp [proof, hInv.step_eq, hInv.z0_eq, trPrim, trBase]
  have htrSec_eq : (romInitCompressedTranscript pp.digest (extraSteps + 1) (traj 0) proof.zi
      proof.rU1 proof.rU2 proof.l_u2 proof.nifsU2 proof.ri1 proof.ri2).absorbU64 "curve_branch" 1 =
      trSec := by simp [proof, hInv.step_eq, hInv.z0_eq, trSec, trBase]
  have hrn1Ver' : evalWithAnswerFn ⟨fun q => f (.inl q)⟩ (romVerifyRelaxedNIFS "Pallas"
      Pallas.relaxedNIFSOps vestaROTranscriptOps trPrim proof.rU1 proof.zkFoldPrimary) =
      .ok (u1Star, trP1) := hrn1Ver
  have hsp1Ver' : evalWithAnswerFn ⟨fun q => f (.inl q)⟩ (romVerifySpartan Pallas.RelaxedR1CSSNARK.ops
      vestaROTranscriptOps "Pallas" Pallas.IPA.deriveU? (·.h) BellaNova.Pallas.commitChecked
      pp.shapePrimary pp.ckPrimary trP1 u1Star proof.snarkPrimary) = .ok trP2 := hsp1Ver
  have hrn2Ver' : evalWithAnswerFn ⟨fun q => f (.inl q)⟩ (romVerifyRelaxedNIFS "Vesta"
      Vesta.relaxedNIFSOps pallasROTranscriptOps trSec
      (proof.rU2.fold proof.l_u2 proof.nifsU2.commT r2) proof.zkFoldSecondary) =
      .ok (u2Star, trS1) := hrn2Ver
  have hsp2Ver' : evalWithAnswerFn ⟨fun q => f (.inl q)⟩ (romVerifySpartan Vesta.RelaxedR1CSSNARK.ops
      pallasROTranscriptOps "Vesta" Vesta.IPA.deriveU? (·.h) BellaNova.Vesta.commitChecked
      pp.shapeSecondary pp.ckSecondary trS1 u2Star proof.snarkSecondary) = .ok trS2 := hsp2Ver
  refine ⟨proof, ?_, ?_⟩
  · exact romProveCompressedSNARKFull_eq_ok hGen.isValidForCompression hValHdr hSecPre hcT
      rfl rfl hfU2 hfW2 hSamp1 hSamp2 hrn1Prv' hsp1Prv' hrn2Prv' hsp2Prv'
  · have hValHdr' : CompressedSNARK.validateIVCHeader pp.digest (extraSteps + 1) (traj 0) proof.zi
        proof.rU1 proof.rU2 proof.l_u2 proof.ri1 proof.ri2 = .ok () := by
      simpa [proof, hInv.step_eq, hInv.z0_eq] using hValHdr
    have hSecChk : (!proof.nifsU2.commT.isOnCurve || proof.rU2.x.size != 2 || proof.l_u2.x.size != 2) =
        false := by
      simp [proof, nifsU2, hcommT_on, hrU2x2, hlU2x2]
    have hVerOut := romVerifyCompressedSNARKFullOut_eq_some hValHdr' hSecChk
      (by simpa [htrPrim_eq] using hrn1Ver') hsp1Ver'
      (by simpa [htrSec_eq] using hrn2Ver') hsp2Ver'
    simpa [proof, hzi] using hVerOut

/-! ### Part 2 Helpers: Cache-Disjointness, Query Bounds, & Ideal-RNG Reduction -/

private theorem byteArray_data_toList_append (a b : ByteArray) :
    (a ++ b).data.toList = a.data.toList ++ b.data.toList := by
  simp

private theorem encodeUInt64LE_injective : Function.Injective encodeUInt64LE := by
  intro x y h
  have hd := congrArg (fun b : ByteArray => b.data.toList) h
  simp only [encodeUInt64LE, List.cons.injEq, and_true] at hd
  have hbyte : ∀ k : Nat, UInt8.ofNat ((x.toNat >>> (8 * k)) &&& 0xff) =
      UInt8.ofNat ((y.toNat >>> (8 * k)) &&& 0xff) →
      (x.toNat / 2 ^ (8 * k)) % 256 = (y.toNat / 2 ^ (8 * k)) % 256 := by
    intro k hk
    have hm := congrArg UInt8.toNat hk
    simp only [Nat.shiftRight_eq_div_pow,
      show (0xff : Nat) = 2 ^ 8 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod] at hm
    simpa [Nat.mod_mod] using hm
  have h0 := hbyte 0 hd.1
  have h1 := hbyte 1 hd.2.1
  have h2 := hbyte 2 hd.2.2.1
  have h3 := hbyte 3 hd.2.2.2.1
  have h4 := hbyte 4 hd.2.2.2.2.1
  have h5 := hbyte 5 hd.2.2.2.2.2.1
  have h6 := hbyte 6 hd.2.2.2.2.2.2.1
  have h7 := hbyte 7 hd.2.2.2.2.2.2.2
  have hdecomp : ∀ n : Nat, n < 2 ^ 64 →
      n = n % 256 + 256 * ((n / 2 ^ 8) % 256 + 256 * ((n / 2 ^ 16) % 256 +
        256 * ((n / 2 ^ 24) % 256 + 256 * ((n / 2 ^ 32) % 256 +
        256 * ((n / 2 ^ 40) % 256 + 256 * ((n / 2 ^ 48) % 256 +
        256 * ((n / 2 ^ 56) % 256))))))) := by
    intro n hn
    have d0 := (Nat.mod_add_div n 256).symm
    have d1 := (Nat.mod_add_div (n / 2 ^ 8) 256).symm
    have d2 := (Nat.mod_add_div (n / 2 ^ 16) 256).symm
    have d3 := (Nat.mod_add_div (n / 2 ^ 24) 256).symm
    have d4 := (Nat.mod_add_div (n / 2 ^ 32) 256).symm
    have d5 := (Nat.mod_add_div (n / 2 ^ 40) 256).symm
    have d6 := (Nat.mod_add_div (n / 2 ^ 48) 256).symm
    have d7 := (Nat.mod_add_div (n / 2 ^ 56) 256).symm
    have e1 : n / 256 = n / 2 ^ 8 := rfl
    have e2 : (n / 2 ^ 8) / 256 = n / 2 ^ 16 := Nat.div_div_eq_div_mul n (2 ^ 8) 256
    have e3 : (n / 2 ^ 16) / 256 = n / 2 ^ 24 := Nat.div_div_eq_div_mul n (2 ^ 16) 256
    have e4 : (n / 2 ^ 24) / 256 = n / 2 ^ 32 := Nat.div_div_eq_div_mul n (2 ^ 24) 256
    have e5 : (n / 2 ^ 32) / 256 = n / 2 ^ 40 := Nat.div_div_eq_div_mul n (2 ^ 32) 256
    have e6 : (n / 2 ^ 40) / 256 = n / 2 ^ 48 := Nat.div_div_eq_div_mul n (2 ^ 40) 256
    have e7 : (n / 2 ^ 48) / 256 = n / 2 ^ 56 := Nat.div_div_eq_div_mul n (2 ^ 48) 256
    have e8 : (n / 2 ^ 56) / 256 = 0 := by rw [Nat.div_div_eq_div_mul]; exact Nat.div_eq_of_lt hn
    omega
  simp only [Nat.mul_zero, pow_zero, Nat.div_one] at h0
  have hnat : x.toNat = y.toNat := by
    rw [hdecomp x.toNat x.toBitVec.isLt, hdecomp y.toNat y.toBitVec.isLt,
      h0, h1, h2, h3, h4, h5, h6, h7]
  cases x; cases y; congr; exact BitVec.eq_of_toNat_eq hnat

private theorem encodeExpandQueryBytes_injective_ctr (tag : String) (seed : Digest32) :
    Function.Injective (encodeExpandQueryBytes tag seed) := by
  intro c₁ c₂ h
  have hd := congrArg (fun b : ByteArray => b.data.toList) h
  simp only [encodeExpandQueryBytes, byteArray_data_toList_append, List.append_cancel_left_eq] at hd
  exact encodeUInt64LE_injective (congrArg ByteArray.mk (Array.toList_inj.mp hd))

private theorem discreteETVDist_congr {α : Type} {mx mx' my my' : ProbComp α}
    (hx : mx =ᵈ mx') (hy : my =ᵈ my') :
    discreteETVDist mx my = discreteETVDist mx' my' := by
  unfold discreteETVDist measureETVDist
  let : MeasurableSpace α := ⊤
  rw [hx.evalDist_eq, hy.evalDist_eq]

private theorem discreteETVDist_eq_zero_of_evalDistEq {α : Type} {mx my : ProbComp α}
    (h : mx =ᵈ my) : discreteETVDist mx my = 0 := by
  unfold discreteETVDist
  let : MeasurableSpace α := ⊤
  rw [measureETVDist_eq_zero_iff]
  exact h.evalDist_eq

private theorem discreteETVDist_triangle {α : Type} (mx my mz : ProbComp α) :
    discreteETVDist mx mz ≤ discreteETVDist mx my + discreteETVDist my mz := by
  unfold discreteETVDist
  let : MeasurableSpace α := ⊤
  exact measureETVDist_triangle mx my mz

private theorem discreteETVDist_bind_le {α β : Type} (mx my : ProbComp α)
    (f : α → ProbComp β) :
    discreteETVDist (mx >>= f) (my >>= f) ≤ discreteETVDist mx my := by
  unfold discreteETVDist
  let : MeasurableSpace α := ⊤
  let : MeasurableSpace β := ⊤
  exact measureETVDist_bind_le mx my f (fun _ _ => trivial)

private theorem discreteETVDist_map_le {α β : Type} (mx my : ProbComp α) (f : α → β) :
    discreteETVDist (f <$> mx) (f <$> my) ≤ discreteETVDist mx my := by
  simpa only [map_eq_bind_pure_comp] using discreteETVDist_bind_le mx my (pure ∘ f)

private theorem discreteETVDist_bind_bind_le_of_support {α β : Type}
    (mx : ProbComp α) (f g : α → ProbComp β) (ε : ℝ≥0∞)
    (hbound : ∀ a ∈ support mx, discreteETVDist (f a) (g a) ≤ ε) :
    discreteETVDist (mx >>= f) (mx >>= g) ≤ ε := by
  unfold discreteETVDist
  let : MeasurableSpace α := ⊤
  let : MeasurableSpace β := ⊤
  have : DiscreteMeasurableSpace α := ⟨fun _ => trivial⟩
  have hle := measureETVDist_bind_bind_le_lintegral mx f g (fun _ _ => trivial) (fun _ _ => trivial)
    (fun _ => ε) ((OracleComp.evalDist_ae_mem_support mx).mono fun a ha => hbound a ha)
  refine hle.trans ?_
  rw [MeasureTheory.lintegral_const]
  exact mul_le_of_le_one_right' (EvalDistSemantics.apply_univ_le_one mx)

private theorem evalDistEq_bind_right_of_mem_support {α β : Type}
    (mx : ProbComp α) {f g : α → ProbComp β}
    (h : ∀ a ∈ support mx, f a =ᵈ g a) :
    (mx >>= f) =ᵈ (mx >>= g) := by
  rw [← WeaklyLawfulMonadAttach.attach_bind_val (x := mx) (f := f),
    ← WeaklyLawfulMonadAttach.attach_bind_val (x := mx) (f := g)]
  exact EvalDistEq.bind_right _ fun a => h a.1 a.2

private theorem allQueriesSatisfy_bind_of_mem_support {ι : Type} {spec : OracleSpec.{0, 0} ι}
    {α β : Type} {oa : OracleComp spec α} {ob : α → OracleComp spec β} {P : spec.Domain → Prop}
    (h₁ : AllQueriesSatisfy oa P) (h₂ : ∀ a ∈ support oa, AllQueriesSatisfy (ob a) P) :
    AllQueriesSatisfy (oa >>= ob) P := by
  induction oa using OracleComp.inductionOn with
  | pure x =>
    simpa [pure_bind] using h₂ x (by simp)
  | query_bind q k ih =>
    rw [allQueriesSatisfy_query_bind_iff] at h₁
    rw [bind_assoc, allQueriesSatisfy_query_bind_iff]
    refine ⟨h₁.1, fun u => ih u (h₁.2 u) fun a ha => h₂ a ?_⟩
    exact (mem_support_bind_iff _ _ _).2 ⟨u, mem_support_query q u, ha⟩

private theorem allQueriesSatisfy_liftM_inl {ι₁ ι₂ : Type}
    {s₁ : OracleSpec.{0, 0} ι₁} {s₂ : OracleSpec.{0, 0} ι₂}
    {α : Type} (oa : OracleComp s₁ α) {P : (s₁ + s₂).Domain → Prop}
    (h : AllQueriesSatisfy oa (fun q => P (.inl q))) :
    AllQueriesSatisfy (liftM oa : OracleComp (s₁ + s₂) α) P := by
  rw [← OracleComp.liftComp_eq_liftM, OracleComp.liftComp_def]
  exact AllQueriesSatisfy.simulateQ h fun t ht => (allQueriesSatisfy_query_iff (.inl t) P).2 ht

private theorem allQueriesSatisfy_liftM_inr {ι₁ ι₂ : Type}
    {s₁ : OracleSpec.{0, 0} ι₁} {s₂ : OracleSpec.{0, 0} ι₂}
    {α : Type} (oa : OracleComp s₂ α) {P : (s₁ + s₂).Domain → Prop}
    (h : AllQueriesSatisfy oa (fun q => P (.inr q))) :
    AllQueriesSatisfy (liftM oa : OracleComp (s₁ + s₂) α) P := by
  rw [← OracleComp.liftComp_eq_liftM, OracleComp.liftComp_def]
  exact AllQueriesSatisfy.simulateQ h fun t ht => (allQueriesSatisfy_query_iff (.inr t) P).2 ht

private theorem evalDistEq_simulateQ_randomOracle_run'_of_agree {ι : Type} [DecidableEq ι]
    {spec : OracleSpec.{0, 0} ι} [∀ t : spec.Domain, SampleableType (spec.Range t)]
    {Q : spec.Domain → Prop} {β : Type} (m : OracleComp spec β)
    (hm : AllQueriesSatisfy m Q) :
    ∀ (c₁ c₂ : spec.QueryCache), (∀ t, Q t → c₁ t = c₂ t) →
      (simulateQ spec.randomOracle m).run' c₁ =ᵈ
        (simulateQ spec.randomOracle m).run' c₂ := by
  induction m using OracleComp.inductionOn with
  | pure x =>
    intro c₁ c₂ _; rfl
  | query_bind t k ih =>
    intro c₁ c₂ hagree
    rw [allQueriesSatisfy_query_bind_iff] at hm
    simp only [simulateQ_bind, simulateQ_spec_query, StateT.run'_bind']
    rw [_root_.randomOracle.run_eq, _root_.randomOracle.run_eq]
    have ht := hagree t hm.1
    rw [ht]
    cases hc : c₂ t with
    | some u =>
      simp only [pure_bind]
      exact ih u (hm.2 u) c₁ c₂ hagree
    | none =>
      simp only [bind_assoc, pure_bind]
      refine EvalDistEq.bind_right ($ᵗ spec.Range t) fun u => ?_
      refine ih u (hm.2 u) (c₁.cacheQuery t u) (c₂.cacheQuery t u) fun t' ht' => ?_
      by_cases hteq : t' = t
      · subst hteq; simp [OracleSpec.QueryCache.cacheQuery]
      · simp [OracleSpec.QueryCache.cacheQuery, hteq, hagree t' ht']

private theorem cache_eq_of_not_mem_support_run_simulateQ_randomOracle {ι : Type} [DecidableEq ι]
    {spec : OracleSpec.{0, 0} ι} [∀ t : spec.Domain, SampleableType (spec.Range t)]
    {P : spec.Domain → Prop} {α : Type} (oa : OracleComp spec α)
    (hoa : AllQueriesSatisfy oa P) (c₀ : spec.QueryCache)
    {z : α × spec.QueryCache} (hz : z ∈ support ((simulateQ spec.randomOracle oa).run c₀)) :
    ∀ t, ¬ P t → z.2 t = c₀ t := by
  intro t htP
  induction oa using OracleComp.inductionOn generalizing c₀ with
  | pure x =>
    simp only [simulateQ_pure, StateT.run_pure, support_pure, Set.mem_singleton_iff] at hz
    rcases hz with ⟨_, rfl⟩; rfl
  | query_bind q k ih =>
    rw [allQueriesSatisfy_query_bind_iff] at hoa
    simp only [simulateQ_bind, simulateQ_spec_query, StateT.run_bind, mem_support_bind_iff] at hz
    rcases hz with ⟨⟨u, c₁⟩, h₁, h₂⟩
    have hc₁ : c₁ t = c₀ t := by
      rw [_root_.randomOracle.run_eq] at h₁
      cases hq : c₀ q with
      | some v =>
        simp only [hq, support_pure, Set.mem_singleton_iff, Prod.mk.injEq] at h₁
        rw [h₁.2]
      | none =>
        simp only [hq, mem_support_bind_iff, support_pure, Set.mem_singleton_iff,
          Prod.mk.injEq] at h₁
        rcases h₁ with ⟨w, _, _, rfl⟩
        have hne : t ≠ q := fun heq => htP (heq ▸ hoa.1)
        simp [OracleSpec.QueryCache.cacheQuery, hne]
    exact (ih u (hoa.2 u) c₁ h₂).trans hc₁

private theorem evalDistEq_simulateQ_randomOracle_run'_bind_of_disjoint {ι : Type} [DecidableEq ι]
    {spec : OracleSpec.{0, 0} ι} [∀ t : spec.Domain, SampleableType (spec.Range t)]
    {P Q : spec.Domain → Prop} {α β : Type}
    (oa : OracleComp spec α) (ob : α → OracleComp spec β)
    (hoa : AllQueriesSatisfy oa P) (hob : ∀ a, AllQueriesSatisfy (ob a) Q)
    (hdisj : ∀ t, P t → ¬ Q t) :
    (simulateQ spec.randomOracle (oa >>= ob)).run' ∅ =ᵈ
      ((simulateQ spec.randomOracle oa).run' ∅ >>= fun a =>
        (simulateQ spec.randomOracle (ob a)).run' ∅) := by
  rw [simulateQ_bind, StateT.run'_bind']
  change ((simulateQ spec.randomOracle oa).run ∅ >>= fun p =>
      (simulateQ spec.randomOracle (ob p.1)).run' p.2) =ᵈ
    ((Prod.fst <$> (simulateQ spec.randomOracle oa).run ∅) >>= fun a =>
      (simulateQ spec.randomOracle (ob a)).run' ∅)
  rw [bind_map_left]
  refine evalDistEq_bind_right_of_mem_support ((simulateQ spec.randomOracle oa).run ∅) ?_
  rintro ⟨a, c₁⟩ hz
  refine evalDistEq_simulateQ_randomOracle_run'_of_agree (ob a) (hob a) c₁ ∅ fun t htQ => ?_
  exact cache_eq_of_not_mem_support_run_simulateQ_randomOracle oa hoa ∅ hz t fun htP =>
    hdisj t htP htQ

private theorem evalDistEq_simulateQ_novaRandomOracle_liftSha256 {α : Type}
    (oa : OracleComp Sha256ROSpec α) :
    ∀ (cN : NovaROSpec.QueryCache) (cS : Sha256ROSpec.QueryCache),
      (∀ q, cN (.inl q) = cS q) →
      (simulateQ NovaROSpec.randomOracle (liftM oa : OracleComp NovaROSpec α)).run' cN =ᵈ
        (simulateQ Sha256ROSpec.randomOracle oa).run' cS := by
  induction oa using OracleComp.inductionOn with
  | pure x =>
    intro cN cS _; simp [liftM_pure]
  | query_bind q k ih =>
    intro cN cS hagree
    rw [liftM_bind]
    have hqLift : (liftM (liftM (Sha256ROSpec.query q) : OracleComp Sha256ROSpec Digest32) :
        OracleComp NovaROSpec Digest32) = liftM (NovaROSpec.query (.inl q)) := by
      rw [← OracleComp.liftComp_eq_liftM, OracleComp.liftComp_liftM_query]; rfl
    rw [hqLift]
    simp only [simulateQ_bind, simulateQ_spec_query, StateT.run'_bind']
    rw [_root_.randomOracle.run_eq, _root_.randomOracle.run_eq, hagree q]
    cases hc : cS q with
    | some u =>
      simp only [pure_bind]
      exact ih u cN cS hagree
    | none =>
      simp only [bind_assoc, pure_bind]
      refine EvalDistEq.bind_right ($ᵗ Digest32) fun u => ?_
      refine ih u (cN.cacheQuery (.inl q) u) (cS.cacheQuery q u) fun q' => ?_
      by_cases hqe : q' = q
      · subst hqe; simp [OracleSpec.QueryCache.cacheQuery]
      · simp [OracleSpec.QueryCache.cacheQuery, hqe, hagree q']

private def TranscriptBufHead (b : ByteArray) : Prop :=
  #[transcriptTagInit].toList <+: b.data.toList ∨
  transcriptRatchetDomainTag.toUTF8.data.toList <+: b.data.toList

private def ProverShaQuery (b : ByteArray) : Prop :=
  TranscriptBufHead b ∨ transcriptExpandDomainTag.toUTF8.data.toList <+: b.data.toList

private def isProverNovaQuery (q : NovaROSpec.Domain) : Prop :=
  match q with
  | .inl b => ProverShaQuery b
  | .inr (.inr _) => True
  | .inr (.inl _) => False

private def isRngShaQuery (seed : Digest32) (b : ByteArray) : Prop :=
  ∃ c : UInt64, b = encodeExpandQueryBytes seededRngExpandDomainTag seed c

private def rngShaGe (seed : Digest32) (lo : Nat) (b : ByteArray) : Prop :=
  ∃ c : UInt64, b = encodeExpandQueryBytes seededRngExpandDomainTag seed c ∧ lo ≤ c.toNat

private theorem isPrefix_take_eq {α : Type} {a b c : List α} (ha : a <+: c) (hb : b <+: c)
    (k : Nat) (hka : k ≤ a.length) (hkb : k ≤ b.length) :
    a.take k = b.take k := by
  rcases ha with ⟨ta, hta⟩
  rcases hb with ⟨tb, htb⟩
  have h := congrArg (List.take k) (hta.trans htb.symm)
  rwa [List.take_append_of_le_length hka, List.take_append_of_le_length hkb] at h

private theorem isRngShaQuery_not_prover {seed : Digest32} {b : ByteArray}
    (hr : isRngShaQuery seed b) : ¬ ProverShaQuery b := by
  rcases hr with ⟨c, rfl⟩
  have hhead : seededRngExpandDomainTag.toUTF8.data.toList <+:
      (encodeExpandQueryBytes seededRngExpandDomainTag seed c).data.toList := by
    simp [encodeExpandQueryBytes]
  rintro ((hinit | hrat) | hexp)
  · have h1 := isPrefix_take_eq hinit hhead 1 (by simp) (by decide)
    have hneq : #[transcriptTagInit].toList.take 1 ≠
        seededRngExpandDomainTag.toUTF8.data.toList.take 1 := by decide
    exact hneq h1
  · have h1 := isPrefix_take_eq hrat hhead 28 (by decide) (by decide)
    have hneq : transcriptRatchetDomainTag.toUTF8.data.toList.take 28 ≠
        seededRngExpandDomainTag.toUTF8.data.toList.take 28 := by decide
    exact hneq h1
  · have h1 := isPrefix_take_eq hexp hhead 28 (by decide) (by decide)
    have hneq : transcriptExpandDomainTag.toUTF8.data.toList.take 28 ≠
        seededRngExpandDomainTag.toUTF8.data.toList.take 28 := by decide
    exact hneq h1

private theorem transcriptBufHead_append {b extra : ByteArray} (h : TranscriptBufHead b) :
    TranscriptBufHead (b ++ extra) := by
  rw [TranscriptBufHead, byteArray_data_toList_append]
  rcases h with h | h
  · exact Or.inl (h.trans (List.prefix_append _ _))
  · exact Or.inr (h.trans (List.prefix_append _ _))

private theorem transcriptBufHead_init (ds : String) :
    TranscriptBufHead (ROTranscript.init ds).buf := by
  refine Or.inl ?_
  simp only [ROTranscript.init, encodeFramedHeaderBytes, byteArray_data_toList_append,
    List.append_assoc]
  exact List.prefix_append #[transcriptTagInit].toList _

private theorem transcriptBufHead_absorbItem (tr : ROTranscript) (item : TranscriptItem)
    (h : TranscriptBufHead tr.buf) : TranscriptBufHead (tr.absorbItem item).buf :=
  transcriptBufHead_append h

private theorem romSampleFromBase_prefix_queries {F : Type}
    (modLimbs : Limbs4) (ofCanonical : Limbs4 → F) (fallback : F)
    (nonZero : Bool) (domainTag : String) (seed : Digest32) (ctr : UInt64) (rem : Nat) :
    AllQueriesSatisfy (romSampleFromBase modLimbs ofCanonical fallback nonZero domainTag seed ctr rem)
      (fun q => domainTag.toUTF8.data.toList <+: q.data.toList) := by
  induction rem generalizing ctr with
  | zero => exact allQueriesSatisfy_pure _ _
  | succ rem ih =>
    unfold romSampleFromBase
    rw [allQueriesSatisfy_query_bind_iff]
    refine ⟨?_, fun d => ?_⟩
    · simp [encodeExpandQueryBytes]
    · dsimp only
      split
      · exact allQueriesSatisfy_pure _ _
      · exact ih (ctr + 1)

private theorem ratchet_queries (tr : ROTranscript) (label : String)
    (h : TranscriptBufHead tr.buf) :
    AllQueriesSatisfy (tr.ratchet label) ProverShaQuery ∧
    ∀ r ∈ support (tr.ratchet label), TranscriptBufHead r.2.buf := by
  unfold ROTranscript.ratchet
  refine ⟨?_, ?_⟩
  · rw [allQueriesSatisfy_query_bind_iff]
    exact ⟨Or.inl (transcriptBufHead_append h), fun _ => allQueriesSatisfy_pure _ _⟩
  · intro r hr
    rw [mem_support_bind_iff] at hr
    rcases hr with ⟨seed, _, hpure⟩
    simp only [support_pure, Set.mem_singleton_iff] at hpure
    subst hpure
    exact Or.inr (by simp)

private theorem squeezeWith_queries {F : Type} (modLimbs : Limbs4) (ofCanonical : Limbs4 → F)
    (fallback : F) (nonZero : Bool) (tr : ROTranscript) (label : String)
    (h : TranscriptBufHead tr.buf) :
    AllQueriesSatisfy (ROTranscript.squeezeWith modLimbs ofCanonical fallback nonZero tr label)
      ProverShaQuery ∧
    ∀ r ∈ support (ROTranscript.squeezeWith modLimbs ofCanonical fallback nonZero tr label),
      TranscriptBufHead r.2.buf := by
  unfold ROTranscript.squeezeWith
  obtain ⟨hrQ, hrOut⟩ := ratchet_queries tr label h
  refine ⟨allQueriesSatisfy_bind hrQ fun p => allQueriesSatisfy_bind
    ((romSampleFromBase_prefix_queries modLimbs ofCanonical fallback nonZero
      transcriptExpandDomainTag p.1 0 transcriptSqueezeMaxAttempts).mono fun _ hq => Or.inr hq)
    (fun _ => allQueriesSatisfy_pure _ _), ?_⟩
  intro r hr
  simp only [mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at hr
  rcases hr with ⟨p, hp, _, _, rfl⟩
  exact hrOut p hp

private theorem squeezeArrayWith_queries {F : Type} (modLimbs : Limbs4) (ofCanonical : Limbs4 → F)
    (fallback : F) (tr : ROTranscript) (label : String) (n : Nat)
    (h : TranscriptBufHead tr.buf) :
    AllQueriesSatisfy (ROTranscript.squeezeArrayWith modLimbs ofCanonical fallback tr label n)
      ProverShaQuery ∧
    ∀ r ∈ support (ROTranscript.squeezeArrayWith modLimbs ofCanonical fallback tr label n),
      TranscriptBufHead r.2.buf := by
  unfold ROTranscript.squeezeArrayWith
  obtain ⟨hrQ, hrOut⟩ := ratchet_queries tr label h
  have hArr : ∀ (seed : Digest32) (ctr : UInt64) (m : Nat),
      AllQueriesSatisfy (romSampleArrayFromBase modLimbs ofCanonical fallback
        transcriptExpandDomainTag seed ctr m) ProverShaQuery := by
    intro seed ctr m
    induction m generalizing ctr with
    | zero => exact allQueriesSatisfy_pure _ _
    | succ m ih =>
      unfold romSampleArrayFromBase
      exact allQueriesSatisfy_bind (ih ctr) fun p => allQueriesSatisfy_bind
        ((romSampleFromBase_prefix_queries modLimbs ofCanonical fallback false
          transcriptExpandDomainTag seed p.2 transcriptSqueezeMaxAttempts).mono fun _ hq => Or.inr hq)
        (fun _ => allQueriesSatisfy_pure _ _)
  refine ⟨allQueriesSatisfy_bind hrQ fun p => allQueriesSatisfy_bind (hArr p.1 0 n)
    (fun _ => allQueriesSatisfy_pure _ _), ?_⟩
  intro r hr
  simp only [mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at hr
  rcases hr with ⟨p, hp, _, _, rfl⟩
  exact hrOut p hp

private structure LawfulProverTrOps {F Affine : Type} (trOps : ROTranscriptOps F Affine) : Prop where
  absorbScalar : ∀ tr l x, TranscriptBufHead tr.buf →
    TranscriptBufHead (trOps.absorbScalar tr l x).buf
  absorbScalarArray : ∀ tr l xs, TranscriptBufHead tr.buf →
    TranscriptBufHead (trOps.absorbScalarArray tr l xs).buf
  absorbPoint : ∀ tr l p, TranscriptBufHead tr.buf →
    TranscriptBufHead (trOps.absorbPoint tr l p).buf
  squeeze : ∀ tr l, TranscriptBufHead tr.buf →
    AllQueriesSatisfy (trOps.squeeze tr l) ProverShaQuery ∧
    ∀ r ∈ support (trOps.squeeze tr l), TranscriptBufHead r.2.buf
  squeezeNonZero : ∀ tr l, TranscriptBufHead tr.buf →
    AllQueriesSatisfy (trOps.squeezeNonZero tr l) ProverShaQuery ∧
    ∀ r ∈ support (trOps.squeezeNonZero tr l), TranscriptBufHead r.2.buf
  squeezeArray : ∀ tr l n, TranscriptBufHead tr.buf →
    AllQueriesSatisfy (trOps.squeezeArray tr l n) ProverShaQuery ∧
    ∀ r ∈ support (trOps.squeezeArray tr l n), TranscriptBufHead r.2.buf

private theorem vestaROTranscriptOps_lawful : LawfulProverTrOps vestaROTranscriptOps where
  absorbScalar _ _ _ := transcriptBufHead_append
  absorbScalarArray _ _ _ := transcriptBufHead_append
  absorbPoint _ _ _ := transcriptBufHead_append
  squeeze _ _ h := squeezeWith_queries _ _ _ _ _ _ h
  squeezeNonZero _ _ h := squeezeWith_queries _ _ _ _ _ _ h
  squeezeArray _ _ _ h := squeezeArrayWith_queries _ _ _ _ _ _ h

private theorem pallasROTranscriptOps_lawful : LawfulProverTrOps pallasROTranscriptOps where
  absorbScalar _ _ _ := transcriptBufHead_append
  absorbScalarArray _ _ _ := transcriptBufHead_append
  absorbPoint _ _ _ := transcriptBufHead_append
  squeeze _ _ h := squeezeWith_queries _ _ _ _ _ _ h
  squeezeNonZero _ _ h := squeezeWith_queries _ _ _ _ _ _ h
  squeezeArray _ _ _ h := squeezeArrayWith_queries _ _ _ _ _ _ h

private theorem romProveSumcheckRounds_queries {F Affine P S : Type} [PrimeField F]
    {trOps : ROTranscriptOps F Affine} (hOps : LawfulProverTrOps trOps)
    (roundPoly : S → Nat → P) (encodePoly : P → Array F) (bindState : S → F → S)
    (label : String) (numRounds j : Nat) (tr : ROTranscript) (state : S)
    (polys : Array P) (rs : Array F) (h : TranscriptBufHead tr.buf) :
    AllQueriesSatisfy (romProveSumcheckRounds trOps roundPoly encodePoly bindState
      label numRounds j tr state polys rs) ProverShaQuery ∧
    ∀ r ∈ support (romProveSumcheckRounds trOps roundPoly encodePoly bindState
      label numRounds j tr state polys rs), TranscriptBufHead r.2.2.2.buf := by
  if hj : j < numRounds then
    rw [romProveSumcheckRounds]
    simp only [hj, ↓reduceDIte]
    have h1 := hOps.absorbScalarArray tr (Sumcheck.roundLabel label j)
      (encodePoly (roundPoly state (2 ^ (numRounds - 1 - j)))) h
    obtain ⟨hq, hout⟩ := hOps.squeeze _ (Sumcheck.roundLabel label j) h1
    refine ⟨allQueriesSatisfy_bind_of_mem_support hq fun p hp => ?_, fun r hr => ?_⟩
    · exact (romProveSumcheckRounds_queries hOps roundPoly encodePoly bindState label numRounds
        (j + 1) p.2 (bindState state p.1) _ _ (hout p hp)).1
    · simp only [mem_support_bind_iff] at hr
      rcases hr with ⟨p, hp, hr2⟩
      exact (romProveSumcheckRounds_queries hOps roundPoly encodePoly bindState label numRounds
        (j + 1) p.2 (bindState state p.1) _ _ (hout p hp)).2 r hr2
  else
    rw [romProveSumcheckRounds]
    simp only [hj, ↓reduceDIte]
    refine ⟨allQueriesSatisfy_pure _ _, fun r hr => ?_⟩
    simp only [support_pure, Set.mem_singleton_iff] at hr
    simpa [hr] using h
termination_by numRounds - j

private theorem romProveIPARounds_queries {Affine Jacobian Scalar : Type} [PrimeField Scalar]
    (ops : IPACurveOps Affine Jacobian Scalar) {trOps : ROTranscriptOps Scalar Affine}
    (hOps : LawfulProverTrOps trOps) (uScaled ckH : Affine) (rand : IPARandomness Scalar)
    (k j : Nat) (tr : ROTranscript) (aCur bCur : Array Scalar) (gCur : Array Affine)
    (rACur : Scalar) (ls rs : Array Affine) (h : TranscriptBufHead tr.buf) :
    AllQueriesSatisfy (romProveIPARounds ops trOps uScaled ckH rand k j tr aCur bCur gCur rACur ls rs)
      ProverShaQuery ∧
    ∀ res ∈ support (romProveIPARounds ops trOps uScaled ckH rand k j tr aCur bCur gCur rACur ls rs),
      ∀ val, res = .ok val → TranscriptBufHead val.2.2.2.2.2.2.buf := by
  if hj : j < k then
    rw [romProveIPARounds]
    simp only [hj, ↓reduceDIte]
    split_ifs with hbad
    · refine ⟨allQueriesSatisfy_pure _ _, fun res hres val hval => ?_⟩
      simp only [support_pure, Set.mem_singleton_iff] at hres
      cases hres.symm.trans hval
    · have htr1 : ∀ p, TranscriptBufHead (trOps.absorbPoint tr "ipa_L" p).buf :=
        fun p => hOps.absorbPoint tr "ipa_L" p h
      have htr2 : ∀ p₁ p₂,
          TranscriptBufHead (trOps.absorbPoint (trOps.absorbPoint tr "ipa_L" p₁) "ipa_R" p₂).buf :=
        fun p₁ p₂ => hOps.absorbPoint _ "ipa_R" p₂ (htr1 p₁)
      refine ⟨?_, ?_⟩
      · refine allQueriesSatisfy_bind_of_mem_support
          (hOps.squeezeNonZero _ "ipa_round" (htr2 _ _)).1 fun p hp => ?_
        have hout := (hOps.squeezeNonZero _ "ipa_round" (htr2 _ _)).2 p hp
        by_cases huj : p.1 == 0
        · simp only [huj, ↓reduceIte, allQueriesSatisfy_pure]
        · simp only [huj, Bool.false_eq_true, ↓reduceIte]
          exact (romProveIPARounds_queries ops hOps uScaled ckH rand k (j + 1)
            p.2 _ _ _ _ _ _ hout).1
      · intro res hres val hval
        rw [mem_support_bind_iff] at hres
        rcases hres with ⟨p, hp, hres2⟩
        have hout := (hOps.squeezeNonZero _ "ipa_round" (htr2 _ _)).2 p hp
        by_cases huj : p.1 == 0
        · simp only [huj, ↓reduceIte, support_pure, Set.mem_singleton_iff] at hres2
          cases hres2.symm.trans hval
        · simp only [huj, Bool.false_eq_true, ↓reduceIte] at hres2
          exact (romProveIPARounds_queries ops hOps uScaled ckH rand k (j + 1)
            p.2 _ _ _ _ _ _ hout).2 res hres2 val hval
  else
    rw [romProveIPARounds]
    simp only [hj, ↓reduceDIte]
    refine ⟨allQueriesSatisfy_pure _ _, fun res hres val hval => ?_⟩
    simp only [support_pure, Set.mem_singleton_iff] at hres
    have hveq : (ls, rs, aCur, bCur, gCur, rACur, tr) = val := Except.ok.inj (hres.symm.trans hval)
    cases hveq
    exact h
termination_by k - j

private theorem romProveIPA_queries {Affine Jacobian Scalar : Type} [PrimeField Scalar]
    (ops : IPACurveOps Affine Jacobian Scalar) {trOps : ROTranscriptOps Scalar Affine}
    (hOps : LawfulProverTrOps trOps) (deriveU? : Option Affine) (gens : Array Affine)
    (ckH : Affine) (tr : ROTranscript) (C : Affine) (rPoint : Array Scalar) (vEval : Scalar)
    (a : Array Scalar) (rA : Scalar) (rand : IPARandomness Scalar) (h : TranscriptBufHead tr.buf) :
    AllQueriesSatisfy (romProveIPA ops trOps deriveU? gens ckH tr C rPoint vEval a rA rand)
      ProverShaQuery ∧
    ∀ res ∈ support (romProveIPA ops trOps deriveU? gens ckH tr C rPoint vEval a rA rand),
      ∀ val, res = .ok val → TranscriptBufHead val.2.buf := by
  unfold romProveIPA
  rcases deriveU? with _ | U
  · refine ⟨allQueriesSatisfy_pure _ _, fun res hres val hval => ?_⟩
    simp only [support_pure, Set.mem_singleton_iff] at hres
    cases hres.symm.trans hval
  · dsimp only
    split_ifs with hbad
    · refine ⟨allQueriesSatisfy_pure _ _, fun res hres val hval => ?_⟩
      simp only [support_pure, Set.mem_singleton_iff] at hres
      cases hres.symm.trans hval
    · have htr1 := hOps.absorbPoint tr "ipa_U" U h
      have htr2 := hOps.absorbPoint _ "ipa_C" C htr1
      have htr3 := hOps.absorbScalarArray _ "ipa_r" rPoint htr2
      have htr4 := hOps.absorbScalar _ "ipa_v" vEval htr3
      obtain ⟨hqW, houtW⟩ := hOps.squeezeNonZero _ "ipa_u_scale" htr4
      refine ⟨allQueriesSatisfy_bind_of_mem_support hqW fun p hp => ?_, fun res hres val hval => ?_⟩
      · by_cases hw : p.1 == 0
        · simp only [hw, ↓reduceIte, allQueriesSatisfy_pure]
        · simp only [hw, Bool.false_eq_true, ↓reduceIte]
          obtain ⟨hqRds, houtRds⟩ := romProveIPARounds_queries ops hOps
            (ops.jacToAffine (ops.affineScalarMul U p.1)) ckH rand rPoint.size 0 p.2 a
            (EqPoly.evals rPoint) (gens.extract 0 (2 ^ rPoint.size)) rA
            (Array.emptyWithCapacity rPoint.size) (Array.emptyWithCapacity rPoint.size) (houtW p hp)
          refine allQueriesSatisfy_bind_of_mem_support hqRds fun rds hrds => ?_
          rcases rds with ⟨e⟩ | ⟨ls, rs, aF, bF, gF, rAF, tr6⟩
          · exact allQueriesSatisfy_pure _ _
          · have htr6 : TranscriptBufHead tr6.buf := houtRds _ hrds _ rfl
            have htr7 : ∀ q, TranscriptBufHead (trOps.absorbPoint tr6 "ipa_schnorr" q).buf :=
              fun q => hOps.absorbPoint tr6 "ipa_schnorr" q htr6
            dsimp only
            split_ifs
            · exact allQueriesSatisfy_bind (hOps.squeeze _ "ipa_schnorr" (htr7 _)).1 fun _ =>
                allQueriesSatisfy_pure _ _
            · exact allQueriesSatisfy_pure _ _
            · exact allQueriesSatisfy_pure _ _
            · exact allQueriesSatisfy_pure _ _
      · simp only [mem_support_bind_iff] at hres
        rcases hres with ⟨p, hp, hres2⟩
        by_cases hw : p.1 == 0
        · simp only [hw, ↓reduceIte, support_pure, Set.mem_singleton_iff] at hres2
          cases hres2.symm.trans hval
        · simp only [hw, Bool.false_eq_true, ↓reduceIte, mem_support_bind_iff] at hres2
          rcases hres2 with ⟨rds, hrds, hres3⟩
          rcases rds with ⟨e⟩ | ⟨ls, rs, aF, bF, gF, rAF, tr6⟩
          · simp only [support_pure, Set.mem_singleton_iff] at hres3
            cases hres3.symm.trans hval
          · obtain ⟨_, houtRds⟩ := romProveIPARounds_queries ops hOps
              (ops.jacToAffine (ops.affineScalarMul U p.1)) ckH rand rPoint.size 0 p.2 a
              (EqPoly.evals rPoint) (gens.extract 0 (2 ^ rPoint.size)) rA
              (Array.emptyWithCapacity rPoint.size) (Array.emptyWithCapacity rPoint.size) (houtW p hp)
            have htr6 : TranscriptBufHead tr6.buf := houtRds _ hrds _ rfl
            have htr7 : ∀ q, TranscriptBufHead (trOps.absorbPoint tr6 "ipa_schnorr" q).buf :=
              fun q => hOps.absorbPoint tr6 "ipa_schnorr" q htr6
            dsimp only at hres3
            split_ifs at hres3
            · rw [mem_support_bind_iff] at hres3
              rcases hres3 with ⟨c, hc, hpure⟩
              simp only [support_pure, Set.mem_singleton_iff] at hpure
              have hveq : val.2 = c.2 := congrArg Prod.snd (Except.ok.inj (hpure.symm.trans hval)).symm
              rw [hveq]
              exact (hOps.squeeze _ "ipa_schnorr" (htr7 _)).2 c hc
            all_goals
              (simp only [support_pure, Set.mem_singleton_iff] at hres3
               cases hres3.symm.trans hval)

private theorem romProveSpartan_queries {Affine Jacobian Scalar CK Inst : Type}
    [PrimeField Scalar] [TranscriptField Scalar]
    (ops : SpartanOps Affine Jacobian Scalar CK Inst) {trOps : ROTranscriptOps Scalar Affine}
    (hOps : LawfulProverTrOps trOps) (side : String) (deriveU? : Option Affine)
    (ckGens : CK → Array Affine) (ckH : CK → Affine) (shape : R1CSShape Scalar) (ck : CK)
    (tr : ROTranscript) (U : Inst) (W : RelaxedR1CSWitness Scalar) (ipaRand : IPARandomness Scalar)
    (h : TranscriptBufHead tr.buf) :
    AllQueriesSatisfy (romProveSpartan ops trOps side deriveU? ckGens ckH shape ck tr U W ipaRand)
      ProverShaQuery := by
  unfold romProveSpartan
  cases SpartanCore.checkProveInputs ops side shape ck U W
  · exact allQueriesSatisfy_pure _ _
  · dsimp only
    have htr0 : TranscriptBufHead (trOps.absorbScalarArray (trOps.absorbScalar
        (trOps.absorbPoint (trOps.absorbPoint
          (ROTranscript.absorbU64 (ROTranscript.absorbU64
            (ROTranscript.absorbU64 tr "spartan_numCons" shape.numCons.toUInt64)
            "spartan_numAux" shape.numAux.toUInt64)
            "spartan_numPub" shape.numPub.toUInt64)
          "spartan_U_commW" (ops.instCommW U))
          "spartan_U_commE" (ops.instCommE U))
        "spartan_U_u" (ops.instU U))
        "spartan_U_x" (ops.instX U)).buf :=
      hOps.absorbScalarArray _ _ _ (hOps.absorbScalar _ _ _ (hOps.absorbPoint _ _ _
        (hOps.absorbPoint _ _ _ (transcriptBufHead_append (transcriptBufHead_append
          (transcriptBufHead_append h))))))
    obtain ⟨hqTau, houtTau⟩ := hOps.squeezeArray _ "outer_tau" shape.numRoundsX htr0
    refine allQueriesSatisfy_bind_of_mem_support hqTau fun pTau hpTau => ?_
    have htr1 : TranscriptBufHead pTau.2.buf := houtTau pTau hpTau
    obtain ⟨hqOut, houtOut⟩ := romProveSumcheckRounds_queries hOps _ _ _ "outer" shape.numRoundsX 0
      pTau.2 _ #[] #[] htr1
    refine allQueriesSatisfy_bind_of_mem_support hqOut fun pOut hpOut => ?_
    have htr2 : TranscriptBufHead pOut.2.2.2.buf := houtOut pOut hpOut
    have htr2' : ∀ xs, TranscriptBufHead (trOps.absorbScalarArray pOut.2.2.2 "outer_evals" xs).buf :=
      fun xs => hOps.absorbScalarArray pOut.2.2.2 "outer_evals" xs htr2
    refine allQueriesSatisfy_bind_of_mem_support (hOps.squeeze _ "inner_r" (htr2' _)).1 fun pRIn hpRIn => ?_
    have htr3 : TranscriptBufHead pRIn.2.buf := (hOps.squeeze _ "inner_r" (htr2' _)).2 pRIn hpRIn
    obtain ⟨hqIn, houtIn⟩ := romProveSumcheckRounds_queries hOps _ _ _ "inner" shape.numRoundsY 0
      pRIn.2 _ #[] #[] htr3
    refine allQueriesSatisfy_bind_of_mem_support hqIn fun pIn hpIn => ?_
    have htr4 : TranscriptBufHead pIn.2.2.2.buf := houtIn pIn hpIn
    have htr4' : ∀ v, TranscriptBufHead (trOps.absorbScalar pIn.2.2.2 "inner_vW" v).buf :=
      fun v => hOps.absorbScalar pIn.2.2.2 "inner_vW" v htr4
    refine allQueriesSatisfy_bind_of_mem_support (hOps.squeeze _ "batch_beta" (htr4' _)).1 fun pBeta hpBeta => ?_
    have htr5 : TranscriptBufHead pBeta.2.buf := (hOps.squeeze _ "batch_beta" (htr4' _)).2 pBeta hpBeta
    obtain ⟨hqBat, houtBat⟩ := romProveSumcheckRounds_queries hOps _ _ _ "batch" shape.numRoundsK 0
      pBeta.2 _ #[] #[] htr5
    refine allQueriesSatisfy_bind_of_mem_support hqBat fun pBat hpBat => ?_
    have htr6 : TranscriptBufHead pBat.2.2.2.buf := houtBat pBat hpBat
    have htr6' : ∀ xs, TranscriptBufHead (trOps.absorbScalarArray pBat.2.2.2 "batch_evals" xs).buf :=
      fun xs => hOps.absorbScalarArray pBat.2.2.2 "batch_evals" xs htr6
    refine allQueriesSatisfy_bind_of_mem_support (hOps.squeeze _ "ipa_alpha" (htr6' _)).1 fun pAlpha hpAlpha => ?_
    have htr7 : TranscriptBufHead pAlpha.2.buf := (hOps.squeeze _ "ipa_alpha" (htr6' _)).2 pAlpha hpAlpha
    obtain ⟨hqIPA, _⟩ := romProveIPA_queries ops.ipaOps hOps deriveU? (ckGens ck) (ckH ck)
      pAlpha.2 _ _ _ _ _ ipaRand htr7
    exact allQueriesSatisfy_bind hqIPA fun res => by cases res <;> exact allQueriesSatisfy_pure _ _

private theorem romProveRelaxedNIFS_queries {Scalar Affine Jacobian CK Inst : Type}
    [PrimeField Scalar] (ops : RelaxedNIFSOps Scalar Affine Jacobian CK Inst)
    {trOps : ROTranscriptOps Scalar Affine} (hOps : LawfulProverTrOps trOps)
    (shape : R1CSShape Scalar) (ck : CK) (tr : ROTranscript)
    (U1 : Inst) (W1 : RelaxedR1CSWitness Scalar) (U2 : Inst) (W2 : RelaxedR1CSWitness Scalar)
    (rT : Scalar) (h : TranscriptBufHead tr.buf) :
    AllQueriesSatisfy (romProveRelaxedNIFS ops trOps shape ck tr U1 W1 U2 W2 rT) ProverShaQuery ∧
    ∀ res ∈ support (romProveRelaxedNIFS ops trOps shape ck tr U1 W1 U2 W2 rT),
      ∀ val, res = .ok val → TranscriptBufHead val.2.2.2.buf := by
  unfold romProveRelaxedNIFS
  split
  · refine ⟨allQueriesSatisfy_pure _ _, fun res hres val hval => ?_⟩
    simp only [support_pure, Set.mem_singleton_iff] at hres
    cases hres.symm.trans hval
  · dsimp only
    cases htc : (if (ops.instU U1 == 0 && (ops.instX U1).all (· == 0) && W1.W.all (· == 0)) ||
        (ops.instU U2 == 0 && (ops.instX U2).all (· == 0) && W2.W.all (· == 0)) then
        Except.ok (Array.replicate shape.numCons 0,
          if rT == 0 then ops.affineInf else ops.jacToAffine (ops.affineScalarMul (ops.ckH ck) rT))
      else do
        let z1 := R1CSShape.assembleRelaxed W1.W (ops.instU U1) (ops.instX U1)
        let z2 := R1CSShape.assembleRelaxed W2.W (ops.instU U2) (ops.instX U2)
        let T := ops.computeCrossTermFast shape (ops.instU U1) (ops.instU U2) z1 z2
        let commT ← ops.commitBlindedAffineChecked ck T rT
        pure (T, commT))
    · refine ⟨allQueriesSatisfy_pure _ _, fun res hres val hval => ?_⟩
      simp only [support_pure, Set.mem_singleton_iff] at hres
      cases hres.symm.trans hval
    · dsimp only
      have htr9 : ∀ commT, TranscriptBufHead (trOps.absorbPoint (trOps.absorbScalarArray (trOps.absorbScalar
          (trOps.absorbPoint (trOps.absorbPoint (trOps.absorbScalarArray (trOps.absorbScalar
            (trOps.absorbPoint (trOps.absorbPoint tr "rnifs_U1_commW" (ops.instCommW U1))
              "rnifs_U1_commE" (ops.instCommE U1)) "rnifs_U1_u" (ops.instU U1))
            "rnifs_U1_x" (ops.instX U1)) "rnifs_U2_commW" (ops.instCommW U2))
          "rnifs_U2_commE" (ops.instCommE U2)) "rnifs_U2_u" (ops.instU U2))
          "rnifs_U2_x" (ops.instX U2)) "rnifs_commT" commT).buf := fun commT =>
        hOps.absorbPoint _ "rnifs_commT" commT (hOps.absorbScalarArray _ "rnifs_U2_x" _
          (hOps.absorbScalar _ "rnifs_U2_u" _ (hOps.absorbPoint _ "rnifs_U2_commE" _
            (hOps.absorbPoint _ "rnifs_U2_commW" _ (hOps.absorbScalarArray _ "rnifs_U1_x" _
              (hOps.absorbScalar _ "rnifs_U1_u" _ (hOps.absorbPoint _ "rnifs_U1_commE" _
                (hOps.absorbPoint tr "rnifs_U1_commW" _ h))))))))
      obtain ⟨hqRho, houtRho⟩ := hOps.squeezeNonZero _ "rnifs_rho" (htr9 _)
      refine ⟨allQueriesSatisfy_bind hqRho fun _ => allQueriesSatisfy_pure _ _,
        fun res hres val hval => ?_⟩
      simp only [mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at hres
      rcases hres with ⟨p, hp, heq⟩
      have hveq : val.2.2.2 = p.2 :=
        congrArg (fun x => x.2.2.2) (Except.ok.inj (heq.symm.trans hval)).symm
      rw [hveq]
      exact houtRho p hp

private theorem romProveCompressedSNARKFull_queries {arity : Nat} {UserH : Type}
    (pp : PublicParams arity UserH) (recSnark : RecursiveSNARK arity) (rand : CompressRandomness) :
    AllQueriesSatisfy (romProveCompressedSNARKFull pp recSnark rand) isProverNovaQuery := by
  unfold romProveCompressedSNARKFull
  split
  · exact allQueriesSatisfy_pure _ _
  · cases CompressedSNARK.validateIVCHeader pp.digest recSnark.i recSnark.z0 recSnark.zi
        recSnark.rU1 recSnark.rU2 recSnark.l_u2 recSnark.ri1 recSnark.ri2
    · exact allQueriesSatisfy_pure _ _
    · dsimp only
      split
      · exact allQueriesSatisfy_pure _ _
      · cases Vesta.commitTChecked pp.shapeSecondary pp.ckSecondary
            recSnark.rU2 recSnark.rW2 recSnark.l_u2 recSnark.l_w2 rand.rTnifsU2 with
        | error _ => exact allQueriesSatisfy_pure _ _
        | ok T =>
          dsimp only
          refine allQueriesSatisfy_bind ?_ fun rFull2 => ?_
          · refine allQueriesSatisfy_liftM_inr (liftM (VestaNIFSROSpec.query _) :
              OracleComp (PallasNIFSROSpec + VestaNIFSROSpec) VestaFp) ?_
            exact allQueriesSatisfy_liftM_inr (liftM (VestaNIFSROSpec.query _) :
              OracleComp VestaNIFSROSpec VestaFp) (allQueriesSatisfy_of_forall (fun _ => trivial) _)
          · cases recSnark.rU2.foldChecked recSnark.l_u2 T.2 _ with
            | error _ => exact allQueriesSatisfy_pure _ _
            | ok _ =>
              dsimp only
              cases recSnark.rW2.foldChecked recSnark.l_w2 T.1 rand.rTnifsU2 _ with
              | error _ => exact allQueriesSatisfy_pure _ _
              | ok _ =>
                dsimp only
                refine allQueriesSatisfy_liftM_inl _ ?_
                have hBase : TranscriptBufHead (romInitCompressedTranscript pp.digest recSnark.i
                    recSnark.z0 recSnark.zi recSnark.rU1 recSnark.rU2 recSnark.l_u2 { commT := T.2 }
                    recSnark.ri1 recSnark.ri2).buf := by
                  dsimp only [romInitCompressedTranscript, ROTranscript.absorbVesta,
                    ROTranscript.absorbPallas, ROTranscript.absorbVestaArray,
                    ROTranscript.absorbPallasPoint, ROTranscript.absorbVestaPoint,
                    ROTranscript.absorbPallasArray]
                  repeat' refine transcriptBufHead_append ?_
                  exact Or.inl (List.prefix_refl _)
                let trBase := romInitCompressedTranscript pp.digest recSnark.i
                  recSnark.z0 recSnark.zi recSnark.rU1 recSnark.rU2 recSnark.l_u2 { commT := T.2 }
                  recSnark.ri1 recSnark.ri2
                have hPrimHead : TranscriptBufHead (trBase.absorbU64 "curve_branch" 0).buf := by
                  unfold ROTranscript.absorbU64
                  exact transcriptBufHead_absorbItem _ _ hBase
                have hSecHead : TranscriptBufHead (trBase.absorbU64 "curve_branch" 1).buf := by
                  unfold ROTranscript.absorbU64
                  exact transcriptBufHead_absorbItem _ _ hBase
                cases Pallas.sampleRandomSatisfyingRelaxed pp.shapePrimary pp.ckPrimary rand.randPrim
                · exact allQueriesSatisfy_pure _ _
                · dsimp only
                  obtain ⟨hqRn1, houtRn1⟩ := romProveRelaxedNIFS_queries Pallas.relaxedNIFSOps
                    vestaROTranscriptOps_lawful pp.shapePrimary pp.ckPrimary _ recSnark.rU1 recSnark.rW1
                    _ _ rand.randPrim.rT hPrimHead
                  refine allQueriesSatisfy_bind_of_mem_support hqRn1 fun res1 hres1 => ?_
                  rcases res1 with ⟨e⟩ | ⟨zk1, u1S, w1S, trP1⟩
                  · exact allQueriesSatisfy_pure _ _
                  · have htrP1 : TranscriptBufHead trP1.buf := houtRn1 _ hres1 _ rfl
                    have hqSp1 := romProveSpartan_queries Pallas.RelaxedR1CSSNARK.ops
                      vestaROTranscriptOps_lawful "Pallas" Pallas.IPA.deriveU? (·.gens) (·.h)
                      pp.shapePrimary pp.ckPrimary trP1 u1S w1S rand.ipaPrim htrP1
                    refine allQueriesSatisfy_bind hqSp1 fun resSp1 => ?_
                    rcases resSp1 with ⟨e⟩ | ⟨sp1, trP2⟩
                    · exact allQueriesSatisfy_pure _ _
                    · cases Vesta.sampleRandomSatisfyingRelaxed pp.shapeSecondary pp.ckSecondary rand.randSec
                      · exact allQueriesSatisfy_pure _ _
                      · dsimp only
                        obtain ⟨hqRn2, houtRn2⟩ := romProveRelaxedNIFS_queries Vesta.relaxedNIFSOps
                          pallasROTranscriptOps_lawful pp.shapeSecondary pp.ckSecondary _ _ _
                          _ _ rand.randSec.rT hSecHead
                        refine allQueriesSatisfy_bind_of_mem_support hqRn2 fun res2 hres2 => ?_
                        rcases res2 with ⟨e⟩ | ⟨zk2, u2S, w2S, trS1⟩
                        · exact allQueriesSatisfy_pure _ _
                        · have htrS1 : TranscriptBufHead trS1.buf := houtRn2 _ hres2 _ rfl
                          have hqSp2 := romProveSpartan_queries Vesta.RelaxedR1CSSNARK.ops
                            pallasROTranscriptOps_lawful "Vesta" Vesta.IPA.deriveU? (·.gens) (·.h)
                            pp.shapeSecondary pp.ckSecondary trS1 u2S w2S rand.ipaSec htrS1
                          refine allQueriesSatisfy_bind hqSp2 fun resSp2 => ?_
                          cases resSp2 <;> exact allQueriesSatisfy_pure _ _

private theorem romSampleFromBase_rng_invariants {F : Type}
    (modLimbs : Limbs4) (ofCanonical : Limbs4 → F) (fallback : F)
    (nonZero : Bool) (seed : Digest32) (ctr : UInt64) (rem : Nat)
    (hbound : ctr.toNat + rem < UInt64.size) :
    AllQueriesSatisfy (romSampleFromBase modLimbs ofCanonical fallback nonZero
      seededRngExpandDomainTag seed ctr rem) (rngShaGe seed ctr.toNat) ∧
    (∀ p ∈ support (romSampleFromBase modLimbs ofCanonical fallback nonZero
        seededRngExpandDomainTag seed ctr rem),
      ctr.toNat ≤ p.2.toNat ∧ p.2.toNat ≤ ctr.toNat + rem) ∧
    (∀ c : Sha256ROSpec.QueryCache,
      (∀ t, rngShaGe seed ctr.toNat t → c t = none) →
      ∀ z ∈ support ((simulateQ Sha256ROSpec.randomOracle
          (romSampleFromBase modLimbs ofCanonical fallback nonZero
            seededRngExpandDomainTag seed ctr rem)).run c),
        ctr.toNat ≤ z.1.2.toNat ∧ z.1.2.toNat ≤ ctr.toNat + rem ∧
        ∀ t, rngShaGe seed z.1.2.toNat t → z.2 t = none) := by
  induction rem generalizing ctr with
  | zero =>
    refine ⟨allQueriesSatisfy_pure _ _, fun p hp => ?_, fun c hc z hz => ?_⟩
    · simp only [romSampleFromBase, support_pure, Set.mem_singleton_iff] at hp
      subst hp; exact ⟨le_rfl, le_rfl⟩
    · simp only [romSampleFromBase, simulateQ_pure, StateT.run_pure, support_pure,
        Set.mem_singleton_iff] at hz
      subst hz; exact ⟨le_rfl, le_rfl, hc⟩
  | succ rem ih =>
    have hnext : (ctr + 1).toNat = ctr.toNat + 1 := by
      rw [UInt64.toNat_add, UInt64.toNat_one]
      exact Nat.mod_eq_of_lt (lt_of_le_of_lt (by omega) hbound)
    obtain ⟨ihQ, ihSupp, ihCache⟩ := ih (ctr + 1) (by rw [hnext]; omega)
    have hq_ge : ∀ t, rngShaGe seed (ctr + 1).toNat t → rngShaGe seed ctr.toNat t := by
      rintro _ ⟨c', rfl, hc'⟩; exact ⟨c', rfl, by omega⟩
    refine ⟨?_, ?_, ?_⟩
    · unfold romSampleFromBase
      rw [allQueriesSatisfy_query_bind_iff]
      refine ⟨⟨ctr, rfl, le_rfl⟩, fun d => ?_⟩
      dsimp only
      split
      · exact allQueriesSatisfy_pure _ _
      · exact ihQ.mono hq_ge
    · intro p hp
      unfold romSampleFromBase at hp
      rw [mem_support_bind_iff] at hp
      rcases hp with ⟨d, _, hd⟩
      dsimp only at hd
      split at hd
      · simp only [support_pure, Set.mem_singleton_iff] at hd
        subst hd; dsimp only; omega
      · obtain ⟨h1, h2⟩ := ihSupp p hd
        omega
    · intro c hc z hz
      unfold romSampleFromBase at hz
      simp only [simulateQ_bind, simulateQ_spec_query, StateT.run_bind, mem_support_bind_iff] at hz
      rcases hz with ⟨⟨d, c₁⟩, h₁, h₂⟩
      rw [_root_.randomOracle.run_eq, hc _ ⟨ctr, rfl, le_rfl⟩] at h₁
      simp only [mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at h₁
      rcases h₁ with ⟨w, _, heq⟩
      cases heq
      have hc₁ : ∀ t, rngShaGe seed (ctr + 1).toNat t → c.cacheQuery _ d t = none := by
        rintro _ ⟨c', rfl, hc'⟩
        have hne : encodeExpandQueryBytes seededRngExpandDomainTag seed c' ≠
            encodeExpandQueryBytes seededRngExpandDomainTag seed ctr := by
          intro heq
          have hceq := encodeExpandQueryBytes_injective_ctr seededRngExpandDomainTag seed heq
          subst hceq; omega
        rw [OracleSpec.QueryCache.cacheQuery_of_ne c d hne]
        exact hc _ ⟨c', rfl, by omega⟩
      dsimp only at h₂
      split at h₂
      · simp only [simulateQ_pure, StateT.run_pure, support_pure, Set.mem_singleton_iff] at h₂
        cases h₂
        dsimp only
        exact ⟨by omega, by omega, hc₁⟩
      · obtain ⟨ha, hb, hcc⟩ := ihCache (c.cacheQuery _ d) hc₁ z h₂
        exact ⟨by omega, by omega, hcc⟩

private theorem romSampleArrayFromBase_rng_invariants {F : Type}
    (modLimbs : Limbs4) (ofCanonical : Limbs4 → F) (fallback : F)
    (seed : Digest32) (ctr : UInt64) (n : Nat)
    (hbound : ctr.toNat + n * transcriptSqueezeMaxAttempts < UInt64.size) :
    AllQueriesSatisfy (romSampleArrayFromBase modLimbs ofCanonical fallback
      seededRngExpandDomainTag seed ctr n) (rngShaGe seed ctr.toNat) ∧
    (∀ p ∈ support (romSampleArrayFromBase modLimbs ofCanonical fallback
        seededRngExpandDomainTag seed ctr n),
      ctr.toNat ≤ p.2.toNat ∧ p.2.toNat ≤ ctr.toNat + n * transcriptSqueezeMaxAttempts) ∧
    (∀ c : Sha256ROSpec.QueryCache,
      (∀ t, rngShaGe seed ctr.toNat t → c t = none) →
      ∀ z ∈ support ((simulateQ Sha256ROSpec.randomOracle
          (romSampleArrayFromBase modLimbs ofCanonical fallback
            seededRngExpandDomainTag seed ctr n)).run c),
        ctr.toNat ≤ z.1.2.toNat ∧
        z.1.2.toNat ≤ ctr.toNat + n * transcriptSqueezeMaxAttempts ∧
        ∀ t, rngShaGe seed z.1.2.toNat t → z.2 t = none) := by
  induction n with
  | zero =>
    refine ⟨allQueriesSatisfy_pure _ _, fun p hp => ?_, fun c hc z hz => ?_⟩
    · simp only [romSampleArrayFromBase, support_pure, Set.mem_singleton_iff] at hp
      subst hp; exact ⟨le_rfl, le_rfl⟩
    · simp only [romSampleArrayFromBase, simulateQ_pure, StateT.run_pure, support_pure,
        Set.mem_singleton_iff] at hz
      subst hz; exact ⟨le_rfl, le_rfl, hc⟩
  | succ n ih =>
    rw [Nat.succ_mul] at hbound
    obtain ⟨ihQ, ihSupp, ihCache⟩ := ih (lt_of_le_of_lt (by omega) hbound)
    have hstep := fun (ctr' : UInt64) (hctr' : ctr'.toNat ≤ ctr.toNat + n * transcriptSqueezeMaxAttempts) =>
      romSampleFromBase_rng_invariants modLimbs ofCanonical fallback false seed ctr'
        transcriptSqueezeMaxAttempts (by omega)
    refine ⟨?_, ?_, ?_⟩
    · unfold romSampleArrayFromBase
      refine allQueriesSatisfy_bind_of_mem_support ihQ fun p hp => ?_
      obtain ⟨h1, h2⟩ := ihSupp p hp
      refine allQueriesSatisfy_bind ?_ (fun _ => allQueriesSatisfy_pure _ _)
      exact (hstep p.2 h2).1.mono fun _ ⟨c', hceq, hc'⟩ => ⟨c', hceq, by omega⟩
    · intro p hp
      unfold romSampleArrayFromBase at hp
      simp only [mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at hp
      rcases hp with ⟨p₁, hp₁, p₂, hp₂, rfl⟩
      obtain ⟨ha1, hb1⟩ := ihSupp p₁ hp₁
      obtain ⟨ha2, hb2⟩ := (hstep p₁.2 hb1).2.1 p₂ hp₂
      dsimp only
      rw [Nat.succ_mul]
      omega
    · intro c hc z hz
      unfold romSampleArrayFromBase at hz
      simp only [simulateQ_bind, StateT.run_bind, mem_support_bind_iff] at hz
      rcases hz with ⟨⟨⟨xs, ctr₁⟩, c₁⟩, h₁, h₂⟩
      obtain ⟨ha1, hb1, hc₁⟩ := ihCache c hc ((xs, ctr₁), c₁) h₁
      dsimp only at ha1 hb1 hc₁
      simp only [simulateQ_pure, StateT.run_pure, support_pure, Set.mem_singleton_iff] at h₂
      rcases h₂ with ⟨⟨⟨x, ctr₂⟩, c₂⟩, h₂₁, h₂₂⟩
      cases h₂₂
      obtain ⟨ha2, hb2, hc₂⟩ := (hstep ctr₁ hb1).2.2 c₁ hc₁ ((x, ctr₂), c₂) h₂₁
      dsimp only at ha2 hb2 hc₂ ⊢
      rw [Nat.succ_mul]
      exact ⟨by omega, by omega, hc₂⟩

private theorem rng_step_compose {α β : Type} {seed : Digest32} {lo d₁ d₂ : Nat}
    {oa : OracleComp Sha256ROSpec (α × ROSeededRNG)}
    {ob : α × ROSeededRNG → OracleComp Sha256ROSpec (β × ROSeededRNG)}
    (haQ : AllQueriesSatisfy oa (rngShaGe seed lo))
    (haSupp : ∀ p ∈ support oa, p.2.seed = seed ∧ lo ≤ p.2.counter.toNat ∧ p.2.counter.toNat ≤ lo + d₁)
    (haCache : ∀ c : Sha256ROSpec.QueryCache, (∀ t, rngShaGe seed lo t → c t = none) →
      ∀ z ∈ support ((simulateQ Sha256ROSpec.randomOracle oa).run c),
        z.1.2.seed = seed ∧ lo ≤ z.1.2.counter.toNat ∧ z.1.2.counter.toNat ≤ lo + d₁ ∧
        ∀ t, rngShaGe seed z.1.2.counter.toNat t → z.2 t = none)
    (hb : ∀ (rng' : ROSeededRNG), rng'.seed = seed → lo ≤ rng'.counter.toNat → rng'.counter.toNat ≤ lo + d₁ →
      ∀ a,
        AllQueriesSatisfy (ob (a, rng')) (rngShaGe seed rng'.counter.toNat) ∧
        (∀ p ∈ support (ob (a, rng')), p.2.seed = seed ∧
          rng'.counter.toNat ≤ p.2.counter.toNat ∧ p.2.counter.toNat ≤ rng'.counter.toNat + d₂) ∧
        (∀ c : Sha256ROSpec.QueryCache, (∀ t, rngShaGe seed rng'.counter.toNat t → c t = none) →
          ∀ z ∈ support ((simulateQ Sha256ROSpec.randomOracle (ob (a, rng'))).run c),
            z.1.2.seed = seed ∧ rng'.counter.toNat ≤ z.1.2.counter.toNat ∧
            z.1.2.counter.toNat ≤ rng'.counter.toNat + d₂ ∧
            ∀ t, rngShaGe seed z.1.2.counter.toNat t → z.2 t = none)) :
    AllQueriesSatisfy (oa >>= ob) (rngShaGe seed lo) ∧
    (∀ p ∈ support (oa >>= ob), p.2.seed = seed ∧ lo ≤ p.2.counter.toNat ∧ p.2.counter.toNat ≤ lo + (d₁ + d₂)) ∧
    (∀ c : Sha256ROSpec.QueryCache, (∀ t, rngShaGe seed lo t → c t = none) →
      ∀ z ∈ support ((simulateQ Sha256ROSpec.randomOracle (oa >>= ob)).run c),
        z.1.2.seed = seed ∧ lo ≤ z.1.2.counter.toNat ∧ z.1.2.counter.toNat ≤ lo + (d₁ + d₂) ∧
        ∀ t, rngShaGe seed z.1.2.counter.toNat t → z.2 t = none) := by
  refine ⟨?_, ?_, ?_⟩
  · refine allQueriesSatisfy_bind_of_mem_support haQ fun p hp => ?_
    obtain ⟨hs, hlo, hhi⟩ := haSupp p hp
    exact ((hb p.2 hs hlo hhi p.1).1).mono fun _ ⟨c, hceq, hc⟩ => ⟨c, hceq, by omega⟩
  · intro p hp
    rw [mem_support_bind_iff] at hp
    rcases hp with ⟨⟨a, rng'⟩, ha, hp'⟩
    obtain ⟨hs, hlo, hhi⟩ := haSupp (a, rng') ha
    dsimp only at hs hlo hhi
    obtain ⟨hs2, hlo2, hhi2⟩ := (hb rng' hs hlo hhi a).2.1 p hp'
    exact ⟨hs2, by omega, by omega⟩
  · intro c hc z hz
    simp only [simulateQ_bind, StateT.run_bind, mem_support_bind_iff] at hz
    rcases hz with ⟨⟨⟨a, rng'⟩, c₁⟩, h₁, h₂⟩
    obtain ⟨hs1, hlo1, hhi1, hc₁⟩ := haCache c hc ((a, rng'), c₁) h₁
    dsimp only at hs1 hlo1 hhi1 hc₁
    obtain ⟨hs2, hlo2, hhi2, hc₂⟩ := (hb rng' hs1 hlo1 hhi1 a).2.2 c₁ hc₁ z h₂
    exact ⟨hs2, by omega, by omega, hc₂⟩

private theorem nextVesta_rng_invariants (rng : ROSeededRNG)
    (hbound : rng.counter.toNat + transcriptSqueezeMaxAttempts < UInt64.size) :
    AllQueriesSatisfy rng.nextVesta (rngShaGe rng.seed rng.counter.toNat) ∧
    (∀ p ∈ support rng.nextVesta, p.2.seed = rng.seed ∧
      rng.counter.toNat ≤ p.2.counter.toNat ∧ p.2.counter.toNat ≤ rng.counter.toNat + transcriptSqueezeMaxAttempts) ∧
    (∀ c : Sha256ROSpec.QueryCache, (∀ t, rngShaGe rng.seed rng.counter.toNat t → c t = none) →
      ∀ z ∈ support ((simulateQ Sha256ROSpec.randomOracle rng.nextVesta).run c),
        z.1.2.seed = rng.seed ∧ rng.counter.toNat ≤ z.1.2.counter.toNat ∧
        z.1.2.counter.toNat ≤ rng.counter.toNat + transcriptSqueezeMaxAttempts ∧
        ∀ t, rngShaGe rng.seed z.1.2.counter.toNat t → z.2 t = none) := by
  obtain ⟨hQ, hSupp, hCache⟩ := romSampleFromBase_rng_invariants Pasta.qLimbs
    vestaOfCanonicalLimbs4 VestaFp.zero false rng.seed rng.counter transcriptSqueezeMaxAttempts hbound
  refine ⟨allQueriesSatisfy_bind hQ fun _ => allQueriesSatisfy_pure _ _, fun p hp => ?_, fun c hc z hz => ?_⟩
  · simp only [ROSeededRNG.nextVesta, mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at hp
    rcases hp with ⟨x, hx, rfl⟩
    exact ⟨rfl, hSupp x hx⟩
  · simp only [ROSeededRNG.nextVesta, simulateQ_bind, StateT.run_bind, mem_support_bind_iff,
      simulateQ_pure, StateT.run_pure, support_pure, Set.mem_singleton_iff] at hz
    rcases hz with ⟨⟨x, c₁⟩, hx, heq⟩
    cases heq
    exact ⟨rfl, hCache c hc (x, c₁) hx⟩

private theorem nextPallas_rng_invariants (rng : ROSeededRNG)
    (hbound : rng.counter.toNat + transcriptSqueezeMaxAttempts < UInt64.size) :
    AllQueriesSatisfy rng.nextPallas (rngShaGe rng.seed rng.counter.toNat) ∧
    (∀ p ∈ support rng.nextPallas, p.2.seed = rng.seed ∧
      rng.counter.toNat ≤ p.2.counter.toNat ∧ p.2.counter.toNat ≤ rng.counter.toNat + transcriptSqueezeMaxAttempts) ∧
    (∀ c : Sha256ROSpec.QueryCache, (∀ t, rngShaGe rng.seed rng.counter.toNat t → c t = none) →
      ∀ z ∈ support ((simulateQ Sha256ROSpec.randomOracle rng.nextPallas).run c),
        z.1.2.seed = rng.seed ∧ rng.counter.toNat ≤ z.1.2.counter.toNat ∧
        z.1.2.counter.toNat ≤ rng.counter.toNat + transcriptSqueezeMaxAttempts ∧
        ∀ t, rngShaGe rng.seed z.1.2.counter.toNat t → z.2 t = none) := by
  obtain ⟨hQ, hSupp, hCache⟩ := romSampleFromBase_rng_invariants Pasta.pLimbs
    pallasOfCanonicalLimbs4 PallasFp.zero false rng.seed rng.counter transcriptSqueezeMaxAttempts hbound
  refine ⟨allQueriesSatisfy_bind hQ fun _ => allQueriesSatisfy_pure _ _, fun p hp => ?_, fun c hc z hz => ?_⟩
  · simp only [ROSeededRNG.nextPallas, mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at hp
    rcases hp with ⟨x, hx, rfl⟩
    exact ⟨rfl, hSupp x hx⟩
  · simp only [ROSeededRNG.nextPallas, simulateQ_bind, StateT.run_bind, mem_support_bind_iff,
      simulateQ_pure, StateT.run_pure, support_pure, Set.mem_singleton_iff] at hz
    rcases hz with ⟨⟨x, c₁⟩, hx, heq⟩
    cases heq
    exact ⟨rfl, hCache c hc (x, c₁) hx⟩

private theorem nextVestaArray_rng_invariants (rng : ROSeededRNG) (n : Nat)
    (hbound : rng.counter.toNat + n * transcriptSqueezeMaxAttempts < UInt64.size) :
    AllQueriesSatisfy (rng.nextVestaArray n) (rngShaGe rng.seed rng.counter.toNat) ∧
    (∀ p ∈ support (rng.nextVestaArray n), p.2.seed = rng.seed ∧
      rng.counter.toNat ≤ p.2.counter.toNat ∧
      p.2.counter.toNat ≤ rng.counter.toNat + n * transcriptSqueezeMaxAttempts) ∧
    (∀ c : Sha256ROSpec.QueryCache, (∀ t, rngShaGe rng.seed rng.counter.toNat t → c t = none) →
      ∀ z ∈ support ((simulateQ Sha256ROSpec.randomOracle (rng.nextVestaArray n)).run c),
        z.1.2.seed = rng.seed ∧ rng.counter.toNat ≤ z.1.2.counter.toNat ∧
        z.1.2.counter.toNat ≤ rng.counter.toNat + n * transcriptSqueezeMaxAttempts ∧
        ∀ t, rngShaGe rng.seed z.1.2.counter.toNat t → z.2 t = none) := by
  obtain ⟨hQ, hSupp, hCache⟩ := romSampleArrayFromBase_rng_invariants Pasta.qLimbs
    vestaOfCanonicalLimbs4 VestaFp.zero rng.seed rng.counter n hbound
  refine ⟨allQueriesSatisfy_bind hQ fun _ => allQueriesSatisfy_pure _ _, fun p hp => ?_, fun c hc z hz => ?_⟩
  · simp only [ROSeededRNG.nextVestaArray, mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at hp
    rcases hp with ⟨x, hx, rfl⟩
    exact ⟨rfl, hSupp x hx⟩
  · simp only [ROSeededRNG.nextVestaArray, simulateQ_bind, StateT.run_bind, mem_support_bind_iff,
      simulateQ_pure, StateT.run_pure, support_pure, Set.mem_singleton_iff] at hz
    rcases hz with ⟨⟨x, c₁⟩, hx, heq⟩
    cases heq
    exact ⟨rfl, hCache c hc (x, c₁) hx⟩

private theorem nextPallasArray_rng_invariants (rng : ROSeededRNG) (n : Nat)
    (hbound : rng.counter.toNat + n * transcriptSqueezeMaxAttempts < UInt64.size) :
    AllQueriesSatisfy (rng.nextPallasArray n) (rngShaGe rng.seed rng.counter.toNat) ∧
    (∀ p ∈ support (rng.nextPallasArray n), p.2.seed = rng.seed ∧
      rng.counter.toNat ≤ p.2.counter.toNat ∧
      p.2.counter.toNat ≤ rng.counter.toNat + n * transcriptSqueezeMaxAttempts) ∧
    (∀ c : Sha256ROSpec.QueryCache, (∀ t, rngShaGe rng.seed rng.counter.toNat t → c t = none) →
      ∀ z ∈ support ((simulateQ Sha256ROSpec.randomOracle (rng.nextPallasArray n)).run c),
        z.1.2.seed = rng.seed ∧ rng.counter.toNat ≤ z.1.2.counter.toNat ∧
        z.1.2.counter.toNat ≤ rng.counter.toNat + n * transcriptSqueezeMaxAttempts ∧
        ∀ t, rngShaGe rng.seed z.1.2.counter.toNat t → z.2 t = none) := by
  obtain ⟨hQ, hSupp, hCache⟩ := romSampleArrayFromBase_rng_invariants Pasta.pLimbs
    pallasOfCanonicalLimbs4 PallasFp.zero rng.seed rng.counter n hbound
  refine ⟨allQueriesSatisfy_bind hQ fun _ => allQueriesSatisfy_pure _ _, fun p hp => ?_, fun c hc z hz => ?_⟩
  · simp only [ROSeededRNG.nextPallasArray, mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at hp
    rcases hp with ⟨x, hx, rfl⟩
    exact ⟨rfl, hSupp x hx⟩
  · simp only [ROSeededRNG.nextPallasArray, simulateQ_bind, StateT.run_bind, mem_support_bind_iff,
      simulateQ_pure, StateT.run_pure, support_pure, Set.mem_singleton_iff] at hz
    rcases hz with ⟨⟨x, c₁⟩, hx, heq⟩
    cases heq
    exact ⟨rfl, hCache c hc (x, c₁) hx⟩

private theorem rng_bind_invariants {α β : Type} {seed : Digest32} {lo d₁ d₂ : Nat}
    {oa : OracleComp Sha256ROSpec (α × ROSeededRNG)}
    (ha :
      AllQueriesSatisfy oa (rngShaGe seed lo) ∧
      (∀ p ∈ support oa, p.2.seed = seed ∧ lo ≤ p.2.counter.toNat ∧ p.2.counter.toNat ≤ lo + d₁) ∧
      (∀ c : Sha256ROSpec.QueryCache, (∀ t, rngShaGe seed lo t → c t = none) →
        ∀ z ∈ support ((simulateQ Sha256ROSpec.randomOracle oa).run c),
          z.1.2.seed = seed ∧ lo ≤ z.1.2.counter.toNat ∧ z.1.2.counter.toNat ≤ lo + d₁ ∧
          ∀ t, rngShaGe seed z.1.2.counter.toNat t → z.2 t = none))
    {ob : α × ROSeededRNG → OracleComp Sha256ROSpec (β × ROSeededRNG)}
    (hb : ∀ (p : α × ROSeededRNG), p.2.seed = seed → lo ≤ p.2.counter.toNat → p.2.counter.toNat ≤ lo + d₁ →
      AllQueriesSatisfy (ob p) (rngShaGe seed p.2.counter.toNat) ∧
      (∀ q ∈ support (ob p), q.2.seed = seed ∧
        p.2.counter.toNat ≤ q.2.counter.toNat ∧ q.2.counter.toNat ≤ p.2.counter.toNat + d₂) ∧
      (∀ c : Sha256ROSpec.QueryCache, (∀ t, rngShaGe seed p.2.counter.toNat t → c t = none) →
        ∀ z ∈ support ((simulateQ Sha256ROSpec.randomOracle (ob p)).run c),
          z.1.2.seed = seed ∧ p.2.counter.toNat ≤ z.1.2.counter.toNat ∧
          z.1.2.counter.toNat ≤ p.2.counter.toNat + d₂ ∧
          ∀ t, rngShaGe seed z.1.2.counter.toNat t → z.2 t = none)) :
    AllQueriesSatisfy (oa >>= ob) (rngShaGe seed lo) ∧
    (∀ p ∈ support (oa >>= ob), p.2.seed = seed ∧ lo ≤ p.2.counter.toNat ∧ p.2.counter.toNat ≤ lo + (d₁ + d₂)) ∧
    (∀ c : Sha256ROSpec.QueryCache, (∀ t, rngShaGe seed lo t → c t = none) →
      ∀ z ∈ support ((simulateQ Sha256ROSpec.randomOracle (oa >>= ob)).run c),
        z.1.2.seed = seed ∧ lo ≤ z.1.2.counter.toNat ∧ z.1.2.counter.toNat ≤ lo + (d₁ + d₂) ∧
        ∀ t, rngShaGe seed z.1.2.counter.toNat t → z.2 t = none) :=
  rng_step_compose ha.1 ha.2.1 ha.2.2 fun rng' hs hlo hhi a => hb (a, rng') hs hlo hhi

private theorem rng_pure_pair_invariants {α β : Type} {seed : Digest32} {lo d₁ : Nat}
    {oa : OracleComp Sha256ROSpec (α × ROSeededRNG)}
    (ha :
      AllQueriesSatisfy oa (rngShaGe seed lo) ∧
      (∀ p ∈ support oa, p.2.seed = seed ∧ lo ≤ p.2.counter.toNat ∧ p.2.counter.toNat ≤ lo + d₁) ∧
      (∀ c : Sha256ROSpec.QueryCache, (∀ t, rngShaGe seed lo t → c t = none) →
        ∀ z ∈ support ((simulateQ Sha256ROSpec.randomOracle oa).run c),
          z.1.2.seed = seed ∧ lo ≤ z.1.2.counter.toNat ∧ z.1.2.counter.toNat ≤ lo + d₁ ∧
          ∀ t, rngShaGe seed z.1.2.counter.toNat t → z.2 t = none))
    (f : α → β) :
    AllQueriesSatisfy (oa >>= fun p => pure (f p.1, p.2)) (rngShaGe seed lo) ∧
    (∀ p ∈ support (oa >>= fun p => pure (f p.1, p.2)),
      p.2.seed = seed ∧ lo ≤ p.2.counter.toNat ∧ p.2.counter.toNat ≤ lo + d₁) ∧
    (∀ c : Sha256ROSpec.QueryCache, (∀ t, rngShaGe seed lo t → c t = none) →
      ∀ z ∈ support ((simulateQ Sha256ROSpec.randomOracle (oa >>= fun p => pure (f p.1, p.2))).run c),
        z.1.2.seed = seed ∧ lo ≤ z.1.2.counter.toNat ∧ z.1.2.counter.toNat ≤ lo + d₁ ∧
        ∀ t, rngShaGe seed z.1.2.counter.toNat t → z.2 t = none) := by
  refine ⟨allQueriesSatisfy_bind ha.1 fun _ => allQueriesSatisfy_pure _ _, fun p hp => ?_,
    fun c hc z hz => ?_⟩
  · simp only [mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at hp
    rcases hp with ⟨q, hq, rfl⟩
    exact ha.2.1 q hq
  · simp only [simulateQ_bind, StateT.run_bind, mem_support_bind_iff, simulateQ_pure,
      StateT.run_pure, support_pure, Set.mem_singleton_iff] at hz
    rcases hz with ⟨⟨q, c₁⟩, hq, heq⟩
    cases heq
    exact ha.2.2 c hc (q, c₁) hq

private theorem sampleBlindingSchedule_rng_invariants (rng : ROSeededRNG)
    (hbound : rng.counter.toNat + 6 * transcriptSqueezeMaxAttempts < UInt64.size) :
    AllQueriesSatisfy rng.sampleBlindingSchedule (rngShaGe rng.seed rng.counter.toNat) ∧
    (∀ p ∈ support rng.sampleBlindingSchedule, p.2.seed = rng.seed ∧
      rng.counter.toNat ≤ p.2.counter.toNat ∧
      p.2.counter.toNat ≤ rng.counter.toNat + 6 * transcriptSqueezeMaxAttempts) ∧
    (∀ c : Sha256ROSpec.QueryCache, (∀ t, rngShaGe rng.seed rng.counter.toNat t → c t = none) →
      ∀ z ∈ support ((simulateQ Sha256ROSpec.randomOracle rng.sampleBlindingSchedule).run c),
        z.1.2.seed = rng.seed ∧ rng.counter.toNat ≤ z.1.2.counter.toNat ∧
        z.1.2.counter.toNat ≤ rng.counter.toNat + 6 * transcriptSqueezeMaxAttempts ∧
        ∀ t, rngShaGe rng.seed z.1.2.counter.toNat t → z.2 t = none) := by
  simp only [transcriptSqueezeMaxAttempts] at hbound
  unfold ROSeededRNG.sampleBlindingSchedule
  have s1 := nextVesta_rng_invariants rng (by simp only [transcriptSqueezeMaxAttempts]; omega)
  refine rng_bind_invariants (d₁ := transcriptSqueezeMaxAttempts)
    (d₂ := 5 * transcriptSqueezeMaxAttempts) s1 ?_
  rintro ⟨rW1, rng1⟩ hs1 hlo1 hhi1
  have s2 := nextVesta_rng_invariants rng1 (by simp only [transcriptSqueezeMaxAttempts] at *; omega)
  rw [hs1] at s2
  refine rng_bind_invariants (d₁ := transcriptSqueezeMaxAttempts)
    (d₂ := 4 * transcriptSqueezeMaxAttempts) s2 ?_
  rintro ⟨rT1, rng2⟩ hs2 hlo2 hhi2
  have s3 := nextPallas_rng_invariants rng2 (by simp only [transcriptSqueezeMaxAttempts] at *; omega)
  rw [hs2] at s3
  refine rng_bind_invariants (d₁ := transcriptSqueezeMaxAttempts)
    (d₂ := 3 * transcriptSqueezeMaxAttempts) s3 ?_
  rintro ⟨rW2, rng3⟩ hs3 hlo3 hhi3
  have s4 := nextPallas_rng_invariants rng3 (by simp only [transcriptSqueezeMaxAttempts] at *; omega)
  rw [hs3] at s4
  refine rng_bind_invariants (d₁ := transcriptSqueezeMaxAttempts)
    (d₂ := 2 * transcriptSqueezeMaxAttempts) s4 ?_
  rintro ⟨rT2, rng4⟩ hs4 hlo4 hhi4
  have s5 := nextVesta_rng_invariants rng4 (by simp only [transcriptSqueezeMaxAttempts] at *; omega)
  rw [hs4] at s5
  refine rng_bind_invariants (d₁ := transcriptSqueezeMaxAttempts)
    (d₂ := transcriptSqueezeMaxAttempts) s5 ?_
  rintro ⟨rNext1, rng5⟩ hs5 hlo5 hhi5
  have s6 := nextPallas_rng_invariants rng5 (by simp only [transcriptSqueezeMaxAttempts] at *; omega)
  rw [hs5] at s6
  exact rng_pure_pair_invariants s6
    (fun rNext2 => ({ rW1, rT1, rW2, rT2, rNext1, rNext2 } : BlindingSchedule))

private theorem sampleROBlindingVec_succ (m : Nat) (rng : ROSeededRNG) :
    sampleROBlindingVec (m + 1) rng =
      sampleROBlindingVec m rng >>= fun p =>
        p.2.sampleBlindingSchedule >>= fun q => pure (p.1.push q.1, q.2) := rfl

private theorem sampleROBlindingVec_rng_invariants (n : Nat) (rng : ROSeededRNG)
    (hbound : rng.counter.toNat + 6 * n * transcriptSqueezeMaxAttempts < UInt64.size) :
    AllQueriesSatisfy (sampleROBlindingVec n rng) (rngShaGe rng.seed rng.counter.toNat) ∧
    (∀ p ∈ support (sampleROBlindingVec n rng), p.2.seed = rng.seed ∧
      rng.counter.toNat ≤ p.2.counter.toNat ∧
      p.2.counter.toNat ≤ rng.counter.toNat + 6 * n * transcriptSqueezeMaxAttempts) ∧
    (∀ c : Sha256ROSpec.QueryCache, (∀ t, rngShaGe rng.seed rng.counter.toNat t → c t = none) →
      ∀ z ∈ support ((simulateQ Sha256ROSpec.randomOracle (sampleROBlindingVec n rng)).run c),
        z.1.2.seed = rng.seed ∧ rng.counter.toNat ≤ z.1.2.counter.toNat ∧
        z.1.2.counter.toNat ≤ rng.counter.toNat + 6 * n * transcriptSqueezeMaxAttempts ∧
        ∀ t, rngShaGe rng.seed z.1.2.counter.toNat t → z.2 t = none) := by
  induction n with
  | zero =>
    refine ⟨allQueriesSatisfy_pure _ _, fun p hp => ?_, fun c hc z hz => ?_⟩
    · simp only [sampleROBlindingVec, support_pure, Set.mem_singleton_iff] at hp
      subst hp; exact ⟨rfl, le_rfl, le_rfl⟩
    · simp only [sampleROBlindingVec, simulateQ_pure, StateT.run_pure, support_pure,
        Set.mem_singleton_iff] at hz
      subst hz; exact ⟨rfl, le_rfl, le_rfl, hc⟩
  | succ m ih =>
    have h6m : ∀ k, 6 * k * transcriptSqueezeMaxAttempts = 6144 * k := by
      intro k; simp only [transcriptSqueezeMaxAttempts]; ring
    have hbound' : rng.counter.toNat + 6144 * (m + 1) < UInt64.size := by
      rwa [← h6m]
    have hstep := ih ((by rw [h6m]; omega :
      rng.counter.toNat + 6 * m * transcriptSqueezeMaxAttempts ≤
        rng.counter.toNat + 6144 * (m + 1)).trans_lt hbound')
    have hcomp := rng_bind_invariants (d₁ := 6 * m * transcriptSqueezeMaxAttempts)
      (d₂ := 6 * transcriptSqueezeMaxAttempts) hstep
      (ob := fun p => p.2.sampleBlindingSchedule >>= fun q => pure (p.1.push q.1, q.2))
      fun p hs hlo hhi => by
        rw [h6m] at hhi
        have hb := sampleBlindingSchedule_rng_invariants p.2
          ((by simp only [transcriptSqueezeMaxAttempts]; omega :
            p.2.counter.toNat + 6 * transcriptSqueezeMaxAttempts ≤
              rng.counter.toNat + 6144 * (m + 1)).trans_lt hbound')
        rw [hs] at hb
        exact rng_pure_pair_invariants hb (fun b => p.1.push b)
    have heqMul : 6 * m * transcriptSqueezeMaxAttempts + 6 * transcriptSqueezeMaxAttempts =
        6 * (m + 1) * transcriptSqueezeMaxAttempts := by ring
    rw [heqMul] at hcomp
    rw [sampleROBlindingVec_succ]
    exact hcomp

private theorem rng_bind_rngShaGe {α β : Type} {seed : Digest32} {lo d₁ : Nat}
    (oa : OracleComp Sha256ROSpec (α × ROSeededRNG))
    (haQ : AllQueriesSatisfy oa (rngShaGe seed lo))
    (haSupp : ∀ p ∈ support oa, p.2.seed = seed ∧ lo ≤ p.2.counter.toNat ∧ p.2.counter.toNat ≤ lo + d₁)
    (ob : α × ROSeededRNG → OracleComp Sha256ROSpec β)
    (hob : ∀ p : α × ROSeededRNG, p.2.seed = seed → lo ≤ p.2.counter.toNat →
      p.2.counter.toNat ≤ lo + d₁ →
      AllQueriesSatisfy (ob p) (rngShaGe seed p.2.counter.toNat)) :
    AllQueriesSatisfy (oa >>= ob) (rngShaGe seed lo) := by
  refine allQueriesSatisfy_bind_of_mem_support haQ fun p hp => ?_
  obtain ⟨hs, hlo, hhi⟩ := haSupp p hp
  exact (hob p hs hlo hhi).mono fun _ ⟨c, hceq, hc⟩ => ⟨c, hceq, by omega⟩

private theorem sampleCompressRandomness_rng_queries (rng : ROSeededRNG)
    (shapePrim : R1CSShape VestaFp) (shapeSec : R1CSShape PallasFp)
    (hbound : rng.counter.toNat + compressRandomnessScalarCount shapePrim shapeSec *
      transcriptSqueezeMaxAttempts < UInt64.size) :
    AllQueriesSatisfy (rng.sampleCompressRandomness shapePrim shapeSec)
      (rngShaGe rng.seed rng.counter.toNat) := by
  unfold compressRandomnessScalarCount transcriptSqueezeMaxAttempts at hbound
  unfold ROSeededRNG.sampleCompressRandomness
  have s0 := nextPallas_rng_invariants rng (by simp only [transcriptSqueezeMaxAttempts]; omega)
  refine rng_bind_rngShaGe _ s0.1 s0.2.1 _ ?_
  rintro ⟨rTnifsU2, r0⟩ hs0 hlo0 hhi0
  have s1 := nextVestaArray_rng_invariants r0 shapePrim.numAux (by
    simp only [transcriptSqueezeMaxAttempts] at *; omega)
  rw [hs0] at s1
  refine rng_bind_rngShaGe _ s1.1 s1.2.1 _ ?_
  rintro ⟨wP, r1⟩ hs1 hlo1 hhi1
  have s2 := nextVesta_rng_invariants r1 (by
    simp only [transcriptSqueezeMaxAttempts] at *; omega)
  rw [hs1] at s2
  refine rng_bind_rngShaGe _ s2.1 s2.2.1 _ ?_
  rintro ⟨uP, r2⟩ hs2 hlo2 hhi2
  have s3 := nextVestaArray_rng_invariants r2 shapePrim.numPub (by
    simp only [transcriptSqueezeMaxAttempts] at *; omega)
  rw [hs2] at s3
  refine rng_bind_rngShaGe _ s3.1 s3.2.1 _ ?_
  rintro ⟨xP, r3⟩ hs3 hlo3 hhi3
  have s4 := nextVesta_rng_invariants r3 (by
    simp only [transcriptSqueezeMaxAttempts] at *; omega)
  rw [hs3] at s4
  refine rng_bind_rngShaGe _ s4.1 s4.2.1 _ ?_
  rintro ⟨rWP, r4⟩ hs4 hlo4 hhi4
  have s5 := nextVesta_rng_invariants r4 (by
    simp only [transcriptSqueezeMaxAttempts] at *; omega)
  rw [hs4] at s5
  refine rng_bind_rngShaGe _ s5.1 s5.2.1 _ ?_
  rintro ⟨rEP, r5⟩ hs5 hlo5 hhi5
  have s6 := nextVesta_rng_invariants r5 (by
    simp only [transcriptSqueezeMaxAttempts] at *; omega)
  rw [hs5] at s6
  refine rng_bind_rngShaGe _ s6.1 s6.2.1 _ ?_
  rintro ⟨rTP, r6⟩ hs6 hlo6 hhi6
  have s7 := nextPallasArray_rng_invariants r6 shapeSec.numAux (by
    simp only [transcriptSqueezeMaxAttempts] at *; omega)
  rw [hs6] at s7
  refine rng_bind_rngShaGe _ s7.1 s7.2.1 _ ?_
  rintro ⟨wS, r7⟩ hs7 hlo7 hhi7
  have s8 := nextPallas_rng_invariants r7 (by
    simp only [transcriptSqueezeMaxAttempts] at *; omega)
  rw [hs7] at s8
  refine rng_bind_rngShaGe _ s8.1 s8.2.1 _ ?_
  rintro ⟨uS, r8⟩ hs8 hlo8 hhi8
  have s9 := nextPallasArray_rng_invariants r8 shapeSec.numPub (by
    simp only [transcriptSqueezeMaxAttempts] at *; omega)
  rw [hs8] at s9
  refine rng_bind_rngShaGe _ s9.1 s9.2.1 _ ?_
  rintro ⟨xS, r9⟩ hs9 hlo9 hhi9
  have s10 := nextPallas_rng_invariants r9 (by
    simp only [transcriptSqueezeMaxAttempts] at *; omega)
  rw [hs9] at s10
  refine rng_bind_rngShaGe _ s10.1 s10.2.1 _ ?_
  rintro ⟨rWS, r10⟩ hs10 hlo10 hhi10
  have s11 := nextPallas_rng_invariants r10 (by
    simp only [transcriptSqueezeMaxAttempts] at *; omega)
  rw [hs10] at s11
  refine rng_bind_rngShaGe _ s11.1 s11.2.1 _ ?_
  rintro ⟨rES, r11⟩ hs11 hlo11 hhi11
  have s12 := nextPallas_rng_invariants r11 (by
    simp only [transcriptSqueezeMaxAttempts] at *; omega)
  rw [hs11] at s12
  refine rng_bind_rngShaGe _ s12.1 s12.2.1 _ ?_
  rintro ⟨rTS, r12⟩ hs12 hlo12 hhi12
  have s13 := nextVestaArray_rng_invariants r12 shapePrim.numRoundsK (by
    simp only [transcriptSqueezeMaxAttempts] at *; omega)
  rw [hs12] at s13
  refine rng_bind_rngShaGe _ s13.1 s13.2.1 _ ?_
  rintro ⟨rLP, r13⟩ hs13 hlo13 hhi13
  have s14 := nextVestaArray_rng_invariants r13 shapePrim.numRoundsK (by
    simp only [transcriptSqueezeMaxAttempts] at *; omega)
  rw [hs13] at s14
  refine rng_bind_rngShaGe _ s14.1 s14.2.1 _ ?_
  rintro ⟨rRP, r14⟩ hs14 hlo14 hhi14
  have s15 := nextVesta_rng_invariants r14 (by
    simp only [transcriptSqueezeMaxAttempts] at *; omega)
  rw [hs14] at s15
  refine rng_bind_rngShaGe _ s15.1 s15.2.1 _ ?_
  rintro ⟨dP, r15⟩ hs15 hlo15 hhi15
  have s16 := nextVesta_rng_invariants r15 (by
    simp only [transcriptSqueezeMaxAttempts] at *; omega)
  rw [hs15] at s16
  refine rng_bind_rngShaGe _ s16.1 s16.2.1 _ ?_
  rintro ⟨sP, r16⟩ hs16 hlo16 hhi16
  have s17 := nextPallasArray_rng_invariants r16 shapeSec.numRoundsK (by
    simp only [transcriptSqueezeMaxAttempts] at *; omega)
  rw [hs16] at s17
  refine rng_bind_rngShaGe _ s17.1 s17.2.1 _ ?_
  rintro ⟨rLS, r17⟩ hs17 hlo17 hhi17
  have s18 := nextPallasArray_rng_invariants r17 shapeSec.numRoundsK (by
    simp only [transcriptSqueezeMaxAttempts] at *; omega)
  rw [hs17] at s18
  refine rng_bind_rngShaGe _ s18.1 s18.2.1 _ ?_
  rintro ⟨rRS, r18⟩ hs18 hlo18 hhi18
  have s19 := nextPallas_rng_invariants r18 (by
    simp only [transcriptSqueezeMaxAttempts] at *; omega)
  rw [hs18] at s19
  refine rng_bind_rngShaGe _ s19.1 s19.2.1 _ ?_
  rintro ⟨dS, r19⟩ hs19 hlo19 hhi19
  have s20 := nextPallas_rng_invariants r19 (by
    simp only [transcriptSqueezeMaxAttempts] at *; omega)
  rw [hs19] at s20
  refine rng_bind_rngShaGe _ s20.1 s20.2.1 _ ?_
  rintro ⟨sS, r20⟩ _ _ _
  exact allQueriesSatisfy_pure _ _

private theorem evalDistEq_shaRO_bind_of_fresh {α β : Type} {seed : Digest32} {lo d₁ : Nat}
    (oa : OracleComp Sha256ROSpec (α × ROSeededRNG))
    (ob : α × ROSeededRNG → OracleComp Sha256ROSpec β)
    (haCache : ∀ c : Sha256ROSpec.QueryCache, (∀ t, rngShaGe seed lo t → c t = none) →
      ∀ z ∈ support ((simulateQ Sha256ROSpec.randomOracle oa).run c),
        z.1.2.seed = seed ∧ lo ≤ z.1.2.counter.toNat ∧ z.1.2.counter.toNat ≤ lo + d₁ ∧
        ∀ t, rngShaGe seed z.1.2.counter.toNat t → z.2 t = none)
    (hb : ∀ (a : α) (rng' : ROSeededRNG), rng'.seed = seed → lo ≤ rng'.counter.toNat →
      rng'.counter.toNat ≤ lo + d₁ →
      AllQueriesSatisfy (ob (a, rng')) (rngShaGe seed rng'.counter.toNat)) :
    (simulateQ Sha256ROSpec.randomOracle (oa >>= ob)).run' ∅ =ᵈ
      ((simulateQ Sha256ROSpec.randomOracle oa).run' ∅ >>= fun p =>
        (simulateQ Sha256ROSpec.randomOracle (ob p)).run' ∅) := by
  rw [simulateQ_bind, StateT.run'_bind']
  change ((simulateQ Sha256ROSpec.randomOracle oa).run ∅ >>= fun p =>
      (simulateQ Sha256ROSpec.randomOracle (ob p.1)).run' p.2) =ᵈ
    ((Prod.fst <$> (simulateQ Sha256ROSpec.randomOracle oa).run ∅) >>= fun p =>
      (simulateQ Sha256ROSpec.randomOracle (ob p)).run' ∅)
  rw [bind_map_left]
  refine evalDistEq_bind_right_of_mem_support ((simulateQ Sha256ROSpec.randomOracle oa).run ∅) ?_
  rintro ⟨⟨a, rng'⟩, c₁⟩ hz
  obtain ⟨hs, hlo, hhi, hc₁⟩ := haCache ∅ (fun _ _ => rfl) ((a, rng'), c₁) hz
  exact evalDistEq_simulateQ_randomOracle_run'_of_agree (ob (a, rng')) (hb a rng' hs hlo hhi)
    c₁ ∅ fun t ht => hc₁ t ht

private theorem sampleROBlindingVec_tv_bound (seed : Digest32) (n : Nat) (initCtr : UInt64)
    (hbound : initCtr.toNat + 6 * n * transcriptSqueezeMaxAttempts < UInt64.size) :
    discreteETVDist
      (Prod.fst <$> (simulateQ Sha256ROSpec.randomOracle
        (sampleROBlindingVec n ⟨seed, initCtr⟩)).run' ∅)
      (BlindingSchedule.uniformVec n) ≤
      ((6 * n : Nat) : ℝ≥0∞) * squeezeTailBound := by
  induction n with
  | zero =>
    have h0 : discreteETVDist
        (Prod.fst <$> (simulateQ Sha256ROSpec.randomOracle
          (sampleROBlindingVec 0 ⟨seed, initCtr⟩)).run' ∅)
        (BlindingSchedule.uniformVec 0) = 0 :=
      discreteETVDist_eq_zero_of_evalDistEq (by
        simp [sampleROBlindingVec, BlindingSchedule.uniformVec])
    rw [h0]
    exact bot_le
  | succ m ih =>
    simp only [transcriptSqueezeMaxAttempts] at hbound
    have hmul : 6 * (m + 1) * 1024 = 6 * m * 1024 + 6144 := by ring
    have hbound' : initCtr.toNat + (6 * m * 1024 + 6144) < UInt64.size := by
      rwa [← hmul]
    have hleM : initCtr.toNat + 6 * m * transcriptSqueezeMaxAttempts < UInt64.size := by
      have hsub : 6 * m * transcriptSqueezeMaxAttempts ≤ 6 * m * 1024 + 6144 := by
        simp only [transcriptSqueezeMaxAttempts]; exact Nat.le_add_right _ 6144
      exact Nat.lt_of_le_of_lt (Nat.add_le_add_left hsub initCtr.toNat) hbound'
    have hm := ih hleM
    have hInvM := sampleROBlindingVec_rng_invariants m ⟨seed, initCtr⟩ hleM
    have hEqSep :
        (Prod.fst <$> (simulateQ Sha256ROSpec.randomOracle
          (sampleROBlindingVec (m + 1) ⟨seed, initCtr⟩)).run' ∅) =ᵈ
        ((simulateQ Sha256ROSpec.randomOracle
            (sampleROBlindingVec m ⟨seed, initCtr⟩)).run' ∅ >>= fun (prefixVec, rng') =>
          (Prod.fst <$> (simulateQ Sha256ROSpec.randomOracle
              rng'.sampleBlindingSchedule).run' ∅) >>= fun b => pure (prefixVec.push b)) := by
      rw [sampleROBlindingVec_succ]
      refine (EvalDistEq.map_congr Prod.fst
        (evalDistEq_shaRO_bind_of_fresh (sampleROBlindingVec m ⟨seed, initCtr⟩)
          (fun p => p.2.sampleBlindingSchedule >>= fun q => pure (p.1.push q.1, q.2))
          hInvM.2.2 fun prefixVec rng' hs hlo hhi => ?_)).trans ?_
      · have h6m : 6 * m * transcriptSqueezeMaxAttempts = 6 * m * 1024 := by
          simp only [transcriptSqueezeMaxAttempts]
        have hb := sampleBlindingSchedule_rng_invariants rng'
          ((by simp only [transcriptSqueezeMaxAttempts] at hhi ⊢; omega :
            rng'.counter.toNat + 6 * transcriptSqueezeMaxAttempts ≤
              initCtr.toNat + (6 * m * 1024 + 6144)).trans_lt hbound')
        rw [hs] at hb
        exact allQueriesSatisfy_bind hb.1 fun _ => allQueriesSatisfy_pure _ _
      · rw [map_bind]
        refine EvalDistEq.bind_right _ fun ⟨prefixVec, rng'⟩ => ?_
        rw [simulateQ_bind]
        simp only [simulateQ_pure]
        rw [StateT.run'_bind']
        simp only [StateT.run', map_eq_bind_pure_comp, Function.comp_def,
          bind_assoc, pure_bind]
        rfl
    have hEqMid :
        (Prod.fst <$> (simulateQ Sha256ROSpec.randomOracle
            (sampleROBlindingVec m ⟨seed, initCtr⟩)).run' ∅) >>=
          (fun prefixVec => BlindingSchedule.uniform >>= fun b => pure (prefixVec.push b)) =ᵈ
        ((simulateQ Sha256ROSpec.randomOracle
            (sampleROBlindingVec m ⟨seed, initCtr⟩)).run' ∅ >>= fun (prefixVec, _) =>
          BlindingSchedule.uniform >>= fun b => pure (prefixVec.push b)) := by
      rw [map_eq_bind_pure_comp, bind_assoc]
      refine EvalDistEq.bind_right _ fun _ => ?_
      simp [pure_bind]
    have hStep1 :
        discreteETVDist
          (Prod.fst <$> (simulateQ Sha256ROSpec.randomOracle
            (sampleROBlindingVec (m + 1) ⟨seed, initCtr⟩)).run' ∅)
          ((simulateQ Sha256ROSpec.randomOracle
              (sampleROBlindingVec m ⟨seed, initCtr⟩)).run' ∅ >>= fun (prefixVec, _) =>
            BlindingSchedule.uniform >>= fun b => pure (prefixVec.push b)) ≤
          6 * squeezeTailBound := by
      rw [discreteETVDist_congr hEqSep EvalDistEq.rfl]
      refine discreteETVDist_bind_bind_le_of_support _ _ _ (6 * squeezeTailBound) ?_
      rintro ⟨prefixVec, rng'⟩ hmem
      rw [StateT.run', support_map, Set.mem_image] at hmem
      rcases hmem with ⟨z, hz, hzeq⟩
      have hpr : z.1.2 = rng' := congrArg Prod.snd hzeq
      obtain ⟨hs, hlo, hhi, _⟩ := hInvM.2.2 ∅ (fun _ _ => rfl) z hz
      have hs' : rng'.seed = seed := hpr ▸ hs
      have hlo' : initCtr.toNat ≤ rng'.counter.toNat := hpr ▸ hlo
      have hhi' : rng'.counter.toNat ≤ initCtr.toNat + 6 * m * transcriptSqueezeMaxAttempts :=
        hpr ▸ hhi
      simp only [transcriptSqueezeMaxAttempts] at hhi'
      have hRef := (seededRNG_blindingSchedule_refinement ByteArray.empty (by decide)).2
        seed rng'.counter
        ((by simp only [transcriptSqueezeMaxAttempts]; omega :
          rng'.counter.toNat + 6 * transcriptSqueezeMaxAttempts ≤
            initCtr.toNat + (6 * m * 1024 + 6144)).trans_lt hbound')
      have hRngEq : rng' = ⟨seed, rng'.counter⟩ := by
        cases rng'; simp only [ROSeededRNG.mk.injEq, and_true] at hs' ⊢; exact hs'
      refine (discreteETVDist_bind_le _ _ (fun b => pure (prefixVec.push b))).trans ?_
      rw [hRngEq]
      exact hRef.2
    have hStep2 :
        discreteETVDist
          ((simulateQ Sha256ROSpec.randomOracle
              (sampleROBlindingVec m ⟨seed, initCtr⟩)).run' ∅ >>= fun (prefixVec, _) =>
            BlindingSchedule.uniform >>= fun b => pure (prefixVec.push b))
          (BlindingSchedule.uniformVec (m + 1)) ≤
          ((6 * m : Nat) : ℝ≥0∞) * squeezeTailBound := by
      rw [discreteETVDist_congr hEqMid.symm EvalDistEq.rfl]
      exact (discreteETVDist_bind_le _ _ _).trans hm
    exact (discreteETVDist_triangle _ _ _).trans ((add_le_add hStep1 hStep2).trans_eq (by
      push_cast; ring))

private theorem prefixRng_tv_bound (seed : Digest32) (n : Nat)
    (shapePrim : R1CSShape VestaFp) (shapeSec : R1CSShape PallasFp)
    (hbound : (6 * n + compressRandomnessScalarCount shapePrim shapeSec) *
      transcriptSqueezeMaxAttempts < UInt64.size) :
    discreteETVDist
      ((simulateQ Sha256ROSpec.randomOracle do
        let (blinds, rng') ← sampleROBlindingVec n ⟨seed, 0⟩
        let (rand, _) ← rng'.sampleCompressRandomness shapePrim shapeSec
        pure (blinds, rand)).run' ∅)
      (do
        let blinds ← BlindingSchedule.uniformVec n
        let rand ← CompressRandomness.uniform shapePrim shapeSec
        pure (blinds, rand)) ≤
      ((6 * n + compressRandomnessScalarCount shapePrim shapeSec : Nat) : ℝ≥0∞) *
        squeezeTailBound := by
  have h6n : 6 * n * transcriptSqueezeMaxAttempts = 6144 * n := by
    simp only [transcriptSqueezeMaxAttempts]; ring
  have hbound' : 6144 * n + compressRandomnessScalarCount shapePrim shapeSec * 1024 < UInt64.size := by
    simp only [transcriptSqueezeMaxAttempts] at hbound
    have hmul : (6 * n + compressRandomnessScalarCount shapePrim shapeSec) * 1024 =
        6144 * n + compressRandomnessScalarCount shapePrim shapeSec * 1024 := by ring
    omega
  have hInvN := sampleROBlindingVec_rng_invariants n ⟨seed, 0⟩
    ((by dsimp only; simp only [UInt64.toNat_zero, h6n]; omega :
      (⟨seed, 0⟩ : ROSeededRNG).counter.toNat + 6 * n * transcriptSqueezeMaxAttempts ≤
        6144 * n + compressRandomnessScalarCount shapePrim shapeSec * 1024).trans_lt hbound')
  have hSep :
      ((simulateQ Sha256ROSpec.randomOracle do
          let (blinds, rng') ← sampleROBlindingVec n ⟨seed, 0⟩
          let (rand, _) ← rng'.sampleCompressRandomness shapePrim shapeSec
          pure (blinds, rand)).run' ∅) =ᵈ
      ((simulateQ Sha256ROSpec.randomOracle (sampleROBlindingVec n ⟨seed, 0⟩)).run' ∅ >>=
        fun (blinds, rng') =>
          (Prod.fst <$> (simulateQ Sha256ROSpec.randomOracle
            (rng'.sampleCompressRandomness shapePrim shapeSec)).run' ∅) >>=
            fun rand => pure (blinds, rand)) := by
    refine (evalDistEq_shaRO_bind_of_fresh (sampleROBlindingVec n ⟨seed, 0⟩)
      (fun p => do let (rand, _) ← p.2.sampleCompressRandomness shapePrim shapeSec; pure (p.1, rand))
      hInvN.2.2 fun blinds rng' hs hlo hhi => ?_).trans ?_
    · dsimp only at hhi; simp only [UInt64.toNat_zero, h6n, Nat.zero_add] at hhi
      have hc := sampleCompressRandomness_rng_queries rng' shapePrim shapeSec
        ((by simp only [transcriptSqueezeMaxAttempts]; omega :
          rng'.counter.toNat + compressRandomnessScalarCount shapePrim shapeSec *
            transcriptSqueezeMaxAttempts ≤
            6144 * n + compressRandomnessScalarCount shapePrim shapeSec * 1024).trans_lt hbound')
      rw [hs] at hc
      exact allQueriesSatisfy_bind hc fun _ => allQueriesSatisfy_pure _ _
    · refine EvalDistEq.bind_right _ fun ⟨blinds, rng'⟩ => ?_
      rw [simulateQ_bind]
      simp only [simulateQ_pure]
      rw [StateT.run'_bind']
      simp only [StateT.run', map_eq_bind_pure_comp, Function.comp_def,
        bind_assoc, pure_bind]
      rfl
  have hEqMid :
      ((Prod.fst <$> (simulateQ Sha256ROSpec.randomOracle
          (sampleROBlindingVec n ⟨seed, 0⟩)).run' ∅) >>= fun blinds =>
        CompressRandomness.uniform shapePrim shapeSec >>= fun rand => pure (blinds, rand)) =ᵈ
      ((simulateQ Sha256ROSpec.randomOracle (sampleROBlindingVec n ⟨seed, 0⟩)).run' ∅ >>=
        fun (blinds, _) =>
          CompressRandomness.uniform shapePrim shapeSec >>= fun rand => pure (blinds, rand)) := by
    rw [map_eq_bind_pure_comp, bind_assoc]
    refine EvalDistEq.bind_right _ fun _ => ?_
    simp [pure_bind]
  have hStep1 :
      discreteETVDist
        ((simulateQ Sha256ROSpec.randomOracle do
          let (blinds, rng') ← sampleROBlindingVec n ⟨seed, 0⟩
          let (rand, _) ← rng'.sampleCompressRandomness shapePrim shapeSec
          pure (blinds, rand)).run' ∅)
        ((simulateQ Sha256ROSpec.randomOracle (sampleROBlindingVec n ⟨seed, 0⟩)).run' ∅ >>=
          fun (blinds, _) =>
            CompressRandomness.uniform shapePrim shapeSec >>= fun rand => pure (blinds, rand)) ≤
        (compressRandomnessScalarCount shapePrim shapeSec : ℝ≥0∞) * squeezeTailBound := by
    rw [discreteETVDist_congr hSep EvalDistEq.rfl]
    refine discreteETVDist_bind_bind_le_of_support _ _ _ _ ?_
    rintro ⟨blinds, rng'⟩ hmem
    rw [StateT.run', support_map, Set.mem_image] at hmem
    rcases hmem with ⟨z, hz, hzeq⟩
    have hpr : z.1.2 = rng' := congrArg Prod.snd hzeq
    obtain ⟨hs, hlo, hhi, _⟩ := hInvN.2.2 ∅ (fun _ _ => rfl) z hz
    have hs' : rng'.seed = seed := hpr ▸ hs
    have hhi' : rng'.counter.toNat ≤ 6144 * n := by
      have hh : rng'.counter.toNat ≤ 0 + 6 * n * transcriptSqueezeMaxAttempts := hpr ▸ hhi
      rwa [Nat.zero_add, h6n] at hh
    have hRef := (seededRNG_compressRandomness_refinement ByteArray.empty shapePrim shapeSec
      (by decide)).2 seed rng'.counter (by simp only [transcriptSqueezeMaxAttempts]; omega)
    have hRngEq : rng' = ⟨seed, rng'.counter⟩ := by
      cases rng'; simp only [ROSeededRNG.mk.injEq, and_true] at hs' ⊢; exact hs'
    refine (discreteETVDist_bind_le _ _ (fun rand => pure (blinds, rand))).trans ?_
    rw [hRngEq]
    exact hRef.2
  have hStep2 :
      discreteETVDist
        ((simulateQ Sha256ROSpec.randomOracle (sampleROBlindingVec n ⟨seed, 0⟩)).run' ∅ >>=
          fun (blinds, _) =>
            CompressRandomness.uniform shapePrim shapeSec >>= fun rand => pure (blinds, rand))
        (do
          let blinds ← BlindingSchedule.uniformVec n
          let rand ← CompressRandomness.uniform shapePrim shapeSec
          pure (blinds, rand)) ≤
        ((6 * n : Nat) : ℝ≥0∞) * squeezeTailBound := by
    rw [discreteETVDist_congr hEqMid.symm EvalDistEq.rfl]
    exact (discreteETVDist_bind_le _ _ _).trans
      (sampleROBlindingVec_tv_bound seed n 0
        ((by simp only [UInt64.toNat_zero, h6n]; omega :
          (0 : UInt64).toNat + 6 * n * transcriptSqueezeMaxAttempts ≤
            6144 * n + compressRandomnessScalarCount shapePrim shapeSec * 1024).trans_lt hbound'))
  exact (discreteETVDist_triangle _ _ _).trans ((add_le_add hStep1 hStep2).trans_eq (by
    push_cast; ring))

/-- **Full-ROM Distributional Completeness & Ideal-RNG TV Bound (`D28`, `Finding 12`)**:
stated in the unified `NovaROSpec` model (`romProveCompressedSNARKFull` /
`romVerifyCompressedSNARKFullOut`, the same idealized protocol proved zero-knowledge in
`ROMZK`/`Composition` and knowledge-sound in Theorems 3.4A/3.4B):
1. Under a fresh 32-byte OS seed for `ROSeededRNG` and a shared lazy random-oracle transcript
   (`NovaROSpec.randomOracle`), `romProveCompressedSNARKFull` followed by
   `romVerifyCompressedSNARKFullOut` returns **`some (traj (extraSteps + 1))` with probability exact
   `1`** (even on the `< 2⁻¹⁰²⁴` fallback event, since `squeezeNonZero` falls back to `1 ≠ 0` and
   deterministic verifier replay reads identical cached digests and `VestaNIFSROSpec` challenge);
2. Whenever the total scalar draw budget fits in `UInt64`, replacing `ROSeededRNG` across all
   `extraSteps + 1` steps AND `CompressRandomness` by ideal `BlindingSchedule.uniformVec` and
   `CompressRandomness.uniform` incurs TV distance at most
   `(6 * (extraSteps + 1) + compressRandomnessScalarCount) * 2⁻¹⁰²⁴`. -/
theorem compressedSNARK_rom_distributional_complete {C : Type u} {arity : Nat} {UserH : Type}
    [StepCircuit VestaFp C arity UserH] {step : C}
    {stepSpec : Spec VestaFp UserH (Vec arity) (Vec arity)}
    {pp : PublicParams arity UserH}
    (hComp : CompiledPublicParams step pp) (hStep : LawfulStepCircuit step stepSpec)
    (hGen : ValidNovaCompressionGenerators pp)
    (traj : Nat → Vector VestaFp arity) (advs : Nat → UserH) (extraSteps : Nat)
    (hPre : ∀ j ≤ extraSteps, stepSpec.pre (traj j))
    (hExact : ∀ j ≤ extraSteps, ExactHonestStep step (advs j) (traj j) (traj (j + 1)))
    (hNoWrap : (extraSteps + 1) * 2 ^ nifsChallBits < min Pasta.p Pasta.q) :
    (Pr{let out? ← do
          let rngSeed ← $ᵗ Digest32
          (simulateQ NovaROSpec.randomOracle do
            let (blinds, rng') ← liftM (sampleROBlindingVec (extraSteps + 1) ⟨rngSeed, 0⟩)
            let (rand, _) ← liftM (rng'.sampleCompressRandomness pp.shapePrimary pp.shapeSecondary)
            let .ok recSnark := RecursiveSNARK.proveSteps pp (traj 0) advs
              (fun j => blinds.toArray.getD j {}) extraSteps | return none
            let prfRes ← romProveCompressedSNARKFull pp recSnark rand
            let .ok proof := prfRes | return none
            romVerifyCompressedSNARKFullOut pp proof (extraSteps + 1) (traj 0)).run' ∅}[
        out? = some (traj (extraSteps + 1))] = 1) ∧
    ((6 * (extraSteps + 1) + compressRandomnessScalarCount pp.shapePrimary pp.shapeSecondary) *
        transcriptSqueezeMaxAttempts < UInt64.size →
      let roRngGame : ProbComp (Option (CompressedSNARK arity)) := do
        let rngSeed ← $ᵗ Digest32
        (simulateQ NovaROSpec.randomOracle do
          let (blinds, rng') ← liftM (sampleROBlindingVec (extraSteps + 1) ⟨rngSeed, 0⟩)
          let (rand, _) ← liftM (rng'.sampleCompressRandomness pp.shapePrimary pp.shapeSecondary)
          let .ok recSnark := RecursiveSNARK.proveSteps pp (traj 0) advs
            (fun j => blinds.toArray.getD j {}) extraSteps | return none
          Except.toOption <$> romProveCompressedSNARKFull pp recSnark rand).run' ∅
      let idealRngGame : ProbComp (Option (CompressedSNARK arity)) := do
        let blinds ← BlindingSchedule.uniformVec (extraSteps + 1)
        let rand ← CompressRandomness.uniform pp.shapePrimary pp.shapeSecondary
        match RecursiveSNARK.proveSteps pp (traj 0) advs
                (fun j => blinds.toArray.getD j {}) extraSteps with
        | .error _ => pure none
        | .ok recSnark =>
            (simulateQ NovaROSpec.randomOracle
              (Except.toOption <$> romProveCompressedSNARKFull pp recSnark rand)).run' ∅
      discreteETVDist roRngGame idealRngGame ≤
        ((6 * (extraSteps + 1) +
          compressRandomnessScalarCount pp.shapePrimary pp.shapeSecondary : Nat) : ℝ≥0∞) *
          squeezeTailBound) := by
  refine ⟨?_, ?_⟩
  · have hSeed : ∀ rngSeed : Digest32,
        Pr{let out? ← (simulateQ NovaROSpec.randomOracle do
            let (blinds, rng') ← liftM (sampleROBlindingVec (extraSteps + 1) ⟨rngSeed, 0⟩)
            let (rand, _) ← liftM (rng'.sampleCompressRandomness pp.shapePrimary pp.shapeSecondary)
            let .ok recSnark := RecursiveSNARK.proveSteps pp (traj 0) advs
              (fun j => blinds.toArray.getD j {}) extraSteps | return none
            let prfRes ← romProveCompressedSNARKFull pp recSnark rand
            let .ok proof := prfRes | return none
            romVerifyCompressedSNARKFullOut pp proof (extraSteps + 1) (traj 0)).run' ∅}[
          out? = some (traj (extraSteps + 1))] = 1 := by
      intro rngSeed
      let prog : OracleComp NovaROSpec (Option (Vector VestaFp arity)) := do
        let (blinds, rng') ← liftM (sampleROBlindingVec (extraSteps + 1) ⟨rngSeed, 0⟩)
        let (rand, _) ← liftM (rng'.sampleCompressRandomness pp.shapePrimary pp.shapeSecondary)
        let .ok recSnark := RecursiveSNARK.proveSteps pp (traj 0) advs
          (fun j => blinds.toArray.getD j {}) extraSteps | return none
        let prfRes ← romProveCompressedSNARKFull pp recSnark rand
        let .ok proof := prfRes | return none
        romVerifyCompressedSNARKFullOut pp proof (extraSteps + 1) (traj 0)
      change Pr{let out? ← Prod.fst <$> (simulateQ NovaROSpec.randomOracle prog).run ∅}[
        out? = some (traj (extraSteps + 1))] = 1
      rw [prEvent_map, OracleComp.prEvent_eq_one_simulateQ_randomOracle_run_iff prog ∅
        (fun a => a = some (traj (extraSteps + 1)))]
      intro f _
      let fSha : QueryImpl Sha256ROSpec Id := ⟨fun q => f (.inl q)⟩
      let bPair := evalWithAnswerFn fSha (sampleROBlindingVec (extraSteps + 1) ⟨rngSeed, 0⟩)
      let blinds := bPair.1; let rng' := bPair.2
      let rPair := evalWithAnswerFn fSha (rng'.sampleCompressRandomness pp.shapePrimary pp.shapeSecondary)
      let rand := rPair.1
      have hRand : CompressRandomness.ValidFor rand pp.shapePrimary pp.shapeSecondary :=
        evalWithAnswerFn_sampleCompressRandomness_validFor fSha rng' pp.shapePrimary pp.shapeSecondary
      obtain ⟨recSnark, hRecOk, hzi, hInv, _, _⟩ := RecursiveSNARK.proveSteps_complete_exact_of_generators
        hComp hStep hGen.gensPrimary hGen.hPrimary hGen.usizePrimary hGen.orderPrimary
        hGen.gensSecondary hGen.hSecondary hGen.usizeSecondary hGen.orderSecondary
        traj advs (fun j => blinds.toArray.getD j {}) extraSteps hPre hExact hNoWrap
      obtain ⟨proof, hPrfOk, hVerOutOk⟩ :=
        romCompressedSNARKFull_complete hComp hStep hGen hzi hInv hRand f
      dsimp only [prog]
      have hbPairEq : evalWithAnswerFn fSha (sampleROBlindingVec (extraSteps + 1) ⟨rngSeed, 0⟩) =
          (blinds, rng') := rfl
      have hrPairEq : evalWithAnswerFn fSha (rng'.sampleCompressRandomness pp.shapePrimary pp.shapeSecondary) =
          (rand, rPair.2) := rfl
      rw [evalWithAnswerFn_bind, evalWithAnswerFn_liftM_sha256, hbPairEq]; dsimp only
      rw [evalWithAnswerFn_bind, evalWithAnswerFn_liftM_sha256, hrPairEq]; dsimp only
      rw [hRecOk]
      dsimp only
      rw [evalWithAnswerFn_bind, hPrfOk]
      dsimp only
      exact hVerOutOk
    let : MeasurableSpace Digest32 := ⊤
    rw [prEvent_bind_of_discrete]
    exact (MeasureTheory.lintegral_congr fun x => hSeed x).trans
      (by rw [MeasureTheory.lintegral_one, MeasureTheory.measure_univ])
  · intro hBudget roRngGame idealRngGame
    simp only [transcriptSqueezeMaxAttempts] at hBudget
    let prefixSha (rngSeed : Digest32) :
        OracleComp Sha256ROSpec (Vector BlindingSchedule (extraSteps + 1) × CompressRandomness) := do
      let (blinds, rng') ← sampleROBlindingVec (extraSteps + 1) ⟨rngSeed, 0⟩
      let (rand, _) ← rng'.sampleCompressRandomness pp.shapePrimary pp.shapeSecondary
      pure (blinds, rand)
    let suffixNova :
        Vector BlindingSchedule (extraSteps + 1) × CompressRandomness →
        OracleComp NovaROSpec (Option (CompressedSNARK arity))
      | (blinds, rand) =>
          match RecursiveSNARK.proveSteps pp (traj 0) advs
              (fun j => blinds.toArray.getD j {}) extraSteps with
          | .error _ => pure none
          | .ok recSnark => Except.toOption <$> romProveCompressedSNARKFull pp recSnark rand
    let cont :
        Vector BlindingSchedule (extraSteps + 1) × CompressRandomness →
        ProbComp (Option (CompressedSNARK arity)) := fun p =>
      match RecursiveSNARK.proveSteps pp (traj 0) advs
          (fun j => p.1.toArray.getD j {}) extraSteps with
      | .error _ => pure none
      | .ok recSnark =>
          (simulateQ NovaROSpec.randomOracle
            (Except.toOption <$> romProveCompressedSNARKFull pp recSnark p.2)).run' ∅
    have hContEq : ∀ p, (simulateQ NovaROSpec.randomOracle (suffixNova p)).run' ∅ = cont p := by
      rintro ⟨blinds, rand⟩
      dsimp only [suffixNova, cont]
      cases RecursiveSNARK.proveSteps pp (traj 0) advs (fun j => blinds.toArray.getD j {}) extraSteps
      · simp
      · rfl
    have h6e : 6 * (extraSteps + 1) * transcriptSqueezeMaxAttempts = 6144 * (extraSteps + 1) := by
      simp only [transcriptSqueezeMaxAttempts]; ring
    have hBudget' : 6144 * (extraSteps + 1) +
        compressRandomnessScalarCount pp.shapePrimary pp.shapeSecondary * 1024 < UInt64.size := by
      have hmul : (6 * (extraSteps + 1) +
          compressRandomnessScalarCount pp.shapePrimary pp.shapeSecondary) * 1024 =
          6144 * (extraSteps + 1) +
          compressRandomnessScalarCount pp.shapePrimary pp.shapeSecondary * 1024 := by ring
      omega
    have hSep : ∀ rngSeed : Digest32,
        (simulateQ NovaROSpec.randomOracle (liftM (prefixSha rngSeed) >>= suffixNova)).run' ∅ =ᵈ
        ((simulateQ Sha256ROSpec.randomOracle (prefixSha rngSeed)).run' ∅ >>= cont) := by
      intro rngSeed
      have hInvV := sampleROBlindingVec_rng_invariants (extraSteps + 1) ⟨rngSeed, 0⟩
        ((by dsimp only; simp only [UInt64.toNat_zero, h6e]; omega :
          (⟨rngSeed, 0⟩ : ROSeededRNG).counter.toNat + 6 * (extraSteps + 1) * transcriptSqueezeMaxAttempts ≤
            6144 * (extraSteps + 1) +
            compressRandomnessScalarCount pp.shapePrimary pp.shapeSecondary * 1024).trans_lt hBudget')
      have hPrefixShaQ : AllQueriesSatisfy (prefixSha rngSeed) (isRngShaQuery rngSeed) := by
        dsimp only [prefixSha]
        refine allQueriesSatisfy_bind_of_mem_support
          (hInvV.1.mono fun _ ⟨c, hceq, _⟩ => ⟨c, hceq⟩) ?_
        rintro ⟨blinds, rng'⟩ hmem
        obtain ⟨hs, hlo, hhi⟩ := hInvV.2.1 (blinds, rng') hmem
        dsimp only at hhi; simp only [UInt64.toNat_zero, h6e, Nat.zero_add] at hhi
        have hc := sampleCompressRandomness_rng_queries rng' pp.shapePrimary pp.shapeSecondary
          ((by simp only [transcriptSqueezeMaxAttempts]; omega :
            rng'.counter.toNat + compressRandomnessScalarCount pp.shapePrimary pp.shapeSecondary *
              transcriptSqueezeMaxAttempts ≤
              6144 * (extraSteps + 1) +
              compressRandomnessScalarCount pp.shapePrimary pp.shapeSecondary * 1024).trans_lt hBudget')
        rw [hs] at hc
        exact allQueriesSatisfy_bind (hc.mono fun _ ⟨c, hceq, _⟩ => ⟨c, hceq⟩)
          fun _ => allQueriesSatisfy_pure _ _
      have hPrefixNovaQ : AllQueriesSatisfy
          (liftM (prefixSha rngSeed) : OracleComp NovaROSpec _)
          (fun q => ∃ b, q = .inl b ∧ isRngShaQuery rngSeed b) :=
        allQueriesSatisfy_liftM_inl (prefixSha rngSeed)
          (hPrefixShaQ.mono fun q hq => ⟨q, rfl, hq⟩)
      have hSuffixQ : ∀ p, AllQueriesSatisfy (suffixNova p) isProverNovaQuery := by
        rintro ⟨blinds, rand⟩
        dsimp only [suffixNova]
        cases RecursiveSNARK.proveSteps pp (traj 0) advs (fun j => blinds.toArray.getD j {}) extraSteps
        · exact allQueriesSatisfy_pure _ _
        · rw [allQueriesSatisfy_map_iff]
          exact romProveCompressedSNARKFull_queries pp _ rand
      have hDisj : ∀ q : NovaROSpec.Domain,
          (∃ b, q = .inl b ∧ isRngShaQuery rngSeed b) → ¬ isProverNovaQuery q := by
        rintro q ⟨b, rfl, hb⟩ hprov
        exact isRngShaQuery_not_prover hb hprov
      refine (evalDistEq_simulateQ_randomOracle_run'_bind_of_disjoint
        (liftM (prefixSha rngSeed)) suffixNova hPrefixNovaQ hSuffixQ hDisj).trans ?_
      refine EvalDistEq.bind_congr (evalDistEq_simulateQ_novaRandomOracle_liftSha256
        (prefixSha rngSeed) ∅ ∅ fun _ => rfl) fun p => ?_
      rw [hContEq p]
    have hRoEq : roRngGame =ᵈ
        ((do let rngSeed ← $ᵗ Digest32
             (simulateQ Sha256ROSpec.randomOracle (prefixSha rngSeed)).run' ∅) >>= cont) := by
      dsimp only [roRngGame]
      rw [bind_assoc]
      refine EvalDistEq.bind_right ($ᵗ Digest32) fun rngSeed => ?_
      suffices hProgEq :
          (do
            let (blinds, rng') ← liftM (sampleROBlindingVec (extraSteps + 1) ⟨rngSeed, 0⟩)
            let (rand, _) ← liftM (rng'.sampleCompressRandomness pp.shapePrimary pp.shapeSecondary)
            let .ok recSnark := RecursiveSNARK.proveSteps pp (traj 0) advs
              (fun j => blinds.toArray.getD j {}) extraSteps | return none
            Except.toOption <$> romProveCompressedSNARKFull pp recSnark rand) =
          (liftM (prefixSha rngSeed) >>= suffixNova) by
        exact congrArg (fun p => (simulateQ NovaROSpec.randomOracle p).run' ∅) hProgEq ▸ hSep rngSeed
      dsimp only [prefixSha, suffixNova]
      simp only [liftM_bind, bind_assoc, liftM_pure, pure_bind]
      refine bind_congr fun bPair => bind_congr fun rPair => ?_
      cases RecursiveSNARK.proveSteps pp (traj 0) advs (fun j => bPair.1.toArray.getD j {}) extraSteps <;> rfl
    let idealPair : ProbComp (Vector BlindingSchedule (extraSteps + 1) × CompressRandomness) := do
      let blinds ← BlindingSchedule.uniformVec (extraSteps + 1)
      let rand ← CompressRandomness.uniform pp.shapePrimary pp.shapeSecondary
      pure (blinds, rand)
    have hIdealEq : idealRngGame = (idealPair >>= cont) := by
      dsimp only [idealRngGame, idealPair, cont]
      simp only [bind_assoc, pure_bind]
    have hSeedTV :
        discreteETVDist
          (do let rngSeed ← $ᵗ Digest32
              (simulateQ Sha256ROSpec.randomOracle (prefixSha rngSeed)).run' ∅)
          idealPair ≤
        ((6 * (extraSteps + 1) +
          compressRandomnessScalarCount pp.shapePrimary pp.shapeSecondary : Nat) : ℝ≥0∞) *
          squeezeTailBound := by
      have hConst : ($ᵗ Digest32 >>= fun _ : Digest32 => idealPair) =ᵈ idealPair :=
        OracleComp.EvalDistEq.bind_const ($ᵗ Digest32) idealPair
      rw [discreteETVDist_congr EvalDistEq.rfl hConst.symm]
      refine discreteETVDist_bind_bind_le_of_support ($ᵗ Digest32) _ _ _ fun rngSeed _ => ?_
      exact prefixRng_tv_bound rngSeed (extraSteps + 1) pp.shapePrimary pp.shapeSecondary (by
        simp only [transcriptSqueezeMaxAttempts]; exact hBudget)
    rw [discreteETVDist_congr hRoEq (by rw [hIdealEq])]
    exact (discreteETVDist_bind_le _ _ cont).trans hSeedTV

end BellaNova.Nova.Protocol

end
