module

public import BellaNovaProofs.Nova.Protocol.Defs
public import BellaNovaProofs.Nova.Protocol.TranscriptROM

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
  sorry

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
  sorry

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
  sorry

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
  sorry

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
  sorry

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
  sorry

end BellaNova.Nova.Protocol

end
