module

public import BellaNovaProofs.Nova.Protocol.Internal.CompositionPrefill

/-!
# Internal Compression-Boundary Spartan Stages 1–3 Error, Initial Decode Error, and Assembly

Private internal module supporting `BellaNovaProofs.Nova.Protocol.Composition` (Theorem 3.4A):
1. Guard lemmas (`2^127 ≤ Q` and bad `numRoundsK`) and final `compressedSNARKTheorem4ROMError` assembly.
2. `initial_decodeView_none_le`: initial `runView = none` bound under `¬ badDigestCollision ∧ ¬ badPreimage`.
3. `SlotUniqueAfterProver` for Stages 1–3 ratchets, Stages 1–3 algebraic soundness disjunct, and
   `spartanStage4ExtractRun_{primary,secondary}_fail_le`.
-/

@[expose] public section

namespace BellaNova.Nova.Protocol.CompositionInternal

open BellaNova BellaNova.Nova BellaNova.Nova.Protocol OracleComp OracleSpec
open scoped ENNReal

/-! ### Section 1: Guard Lemmas and `compressedSNARKTheorem4ROMError` Arithmetic Assembly -/

lemma compressedSNARKTheorem4ROMError_ge_one_of_ge {arity Q : Nat} {UserH : Type}
    (pp : PublicParams arity UserH) (hQ : 2 ^ 127 ≤ Q) :
    (1 : ℝ≥0∞) ≤ compressedSNARKTheorem4ROMError pp Q := by
  unfold compressedSNARKTheorem4ROMError
  refine le_trans ?_ (le_self_add)
  refine le_trans ?_ (le_self_add)
  refine le_trans ?_ (le_self_add)
  unfold nifsROMError nifsInteractiveError
  have h1 : (2 ^ 127 : ℝ≥0∞) ≤ (Q + 1 : ℝ≥0∞) := by
    have : (2 ^ 127 : Nat) ≤ Q + 1 := by omega
    exact_mod_cast this
  have h2 : (2 : ℝ≥0∞) / (2 ^ nifsChallBits : ℝ≥0∞) ≤
      (2 : ℝ≥0∞) / (2 ^ nifsChallBits : ℝ≥0∞) + 2 / (Pasta.q : ℝ≥0∞) := le_self_add
  have hProd : (1 : ℝ≥0∞) = (2 ^ 127 : ℝ≥0∞) * ((2 : ℝ≥0∞) / (2 ^ nifsChallBits : ℝ≥0∞)) := by
    have hPow : (2 ^ nifsChallBits : ℝ≥0∞) = (2 ^ 127 : ℝ≥0∞) * 2 := by
      dsimp only [nifsChallBits]; ring
    rw [hPow, mul_div_assoc', mul_comm (2 ^ 127 : ℝ≥0∞) 2,
      ENNReal.div_self (by positivity) (by finiteness)]
  calc (1 : ℝ≥0∞)
      = (2 ^ 127 : ℝ≥0∞) * ((2 : ℝ≥0∞) / (2 ^ nifsChallBits : ℝ≥0∞)) := hProd
    _ ≤ (Q + 1 : ℝ≥0∞) * ((2 : ℝ≥0∞) / (2 ^ nifsChallBits : ℝ≥0∞) + 2 / (Pasta.q : ℝ≥0∞)) :=
          mul_le_mul' h1 h2

lemma romVerifyIPA_isOk_false_of_bad_k {Affine Jacobian Scalar : Type} [PrimeField Scalar]
    (ops : IPACurveOps Affine Jacobian Scalar) (trOps : ROTranscriptOps Scalar Affine)
    (side : String) (deriveU? : Option Affine) (gensCount : Nat) (ckH : Affine)
    (commitChecked : Array Scalar → Except String Jacobian)
    (tr : ROTranscript) (C : Affine) (rPoint : Array Scalar) (vEval : Scalar)
    (proof : IPAProof Affine Scalar)
    (hBad : rPoint.size = 0 ∨ 62 < rPoint.size)
    (tape : List NovaROAns) (log₀ : Array NovaROSpec.Domain)
    (st₀ : DetROState NovaROSpec.Domain NovaROAns NovaROSpec) :
    (((simulateQ (detLogShaImpl projNovaROAns tape)
      (romVerifyIPA ops trOps side deriveU? gensCount ckH commitChecked tr C rPoint vEval proof)).run log₀).run st₀).1.1.isOk = false := by
  unfold romVerifyIPA
  dsimp only
  cases deriveU? with
  | none => rfl
  | some U =>
      have hCond : (rPoint.size == 0 || rPoint.size > 62 || 2 ^ rPoint.size > gensCount ||
          proof.L.size != rPoint.size || proof.R.size != rPoint.size ||
          !ops.affineIsOnCurve U || !ops.affineIsOnCurve ckH || !ops.affineIsOnCurve C ||
          !ops.affineIsOnCurve proof.rSchnorr || !proof.L.all ops.affineIsOnCurve ||
          !proof.R.all ops.affineIsOnCurve) = true := by
        rcases hBad with h0 | h62
        · simp [h0]
        · have hGt : decide (rPoint.size > 62) = true := decide_eq_true h62
          simp [hGt]
      simp only [hCond, ↓reduceIte]
      rfl

lemma romVerifySumcheckRounds_detLog_size {F Affine P : Type} [PrimeField F]
    (trOps : ROTranscriptOps F Affine)
    (encodePoly : P → Array F) (evalPoly : P → F → F → F)
    (label : String) (polys : Array P) (j : Nat) (claim : F)
    (rs : Array F) (tr : ROTranscript)
    (tape : List NovaROAns) (log₀ : Array NovaROSpec.Domain)
    (st₀ : DetROState NovaROSpec.Domain NovaROAns NovaROSpec) :
    ((((simulateQ (detLogShaImpl projNovaROAns tape)
      (romVerifySumcheckRounds trOps encodePoly evalPoly label polys j claim rs tr)).run log₀).run st₀).1.1).1.size =
    rs.size + (polys.size - j) := by
  generalize hm : polys.size - j = m
  induction m generalizing j claim rs tr log₀ st₀ with
  | zero =>
      unfold romVerifySumcheckRounds
      rw [dite_eq_right (by omega)]
      rfl
  | succ m ih =>
      have hj : j < polys.size := by omega
      unfold romVerifySumcheckRounds
      rw [dite_eq_left hj]
      simp only [simulateQ_bind, StateT.run_bind]
      generalize hStep : ((simulateQ (detLogShaImpl projNovaROAns tape)
        (trOps.squeeze (trOps.absorbScalarArray tr (Sumcheck.roundLabel label j) (encodePoly polys[j]))
          (Sumcheck.roundLabel label j))).run log₀).run st₀ = res
      rcases res with ⟨⟨⟨rj, tr'⟩, log1⟩, st1⟩
      change (((simulateQ (detLogShaImpl projNovaROAns tape)
        (romVerifySumcheckRounds trOps encodePoly evalPoly label polys (j + 1)
          (evalPoly polys[j] claim rj) (rs.push rj) tr')).run log1).run st1).1.1.1.size = _
      have hRec := ih (j + 1) (evalPoly polys[j] claim rj) (rs.push rj) tr' log1 st1 (by omega)
      rw [hRec, Array.size_push]
      omega

lemma romVerifySpartan_isOk_false_of_bad_k {Affine Jacobian Scalar CK Inst : Type} [PrimeField Scalar]
    (ops : SpartanOps Affine Jacobian Scalar CK Inst) (trOps : ROTranscriptOps Scalar Affine)
    (side : String) (deriveU? : Option Affine) (ckH : CK → Affine)
    (commitChecked : CK → Array Scalar → Except String Jacobian)
    (shape : R1CSShape Scalar) (ck : CK) (tr : ROTranscript)
    (U : Inst) (proof : RelaxedR1CSSNARK Affine Scalar)
    (hBad : shape.numRoundsK = 0 ∨ 62 < shape.numRoundsK ∨ shape.isWellFormed = false)
    (tape : List NovaROAns) (log₀ : Array NovaROSpec.Domain)
    (st₀ : DetROState NovaROSpec.Domain NovaROAns NovaROSpec) :
    (((simulateQ (detLogShaImpl projNovaROAns tape)
      (romVerifySpartan ops trOps side deriveU? ckH commitChecked shape ck tr U proof)).run log₀).run st₀).1.1.isOk = false := by
  unfold romVerifySpartan
  dsimp only
  cases hChk : SpartanCore.checkVerifyInputs ops side shape ck U with
  | error e => rfl
  | ok u0 =>
      cases u0
      dsimp only
      have hWf : shape.isWellFormed = true :=
        ((SpartanCore.checkVerifyInputs_eq_ok_iff ops side shape ck U).mp hChk).1
      have hBadK : shape.numRoundsK = 0 ∨ 62 < shape.numRoundsK := by
        rcases hBad with h | h | h
        · exact Or.inl h
        · exact Or.inr h
        · rw [hWf] at h; cases h
      split_ifs with hSz
      · rfl
      · have hBatSz : proof.batchProof.polys.size = shape.numRoundsK := by
          simp only [Bool.or_eq_true, bne_iff_ne, not_or, not_not] at hSz
          exact hSz.2
        rw [detLogShaImpl_bind]
        cases ((simulateQ (detLogShaImpl projNovaROAns tape) _).run log₀).run st₀ with
        | mk p1 st1 =>
          rcases p1 with ⟨⟨tau, tr1⟩, log1⟩; dsimp only
          rw [detLogShaImpl_bind]
          cases ((simulateQ (detLogShaImpl projNovaROAns tape) _).run log1).run st1 with
          | mk p2 st2 =>
            rcases p2 with ⟨⟨rX, eOuter, tr2⟩, log2⟩; dsimp only
            split_ifs
            · rfl
            · rw [detLogShaImpl_bind]
              cases ((simulateQ (detLogShaImpl projNovaROAns tape) _).run log2).run st2 with
              | mk p3 st3 =>
                rcases p3 with ⟨⟨rIn, tr3⟩, log3⟩; dsimp only
                rw [detLogShaImpl_bind]
                cases ((simulateQ (detLogShaImpl projNovaROAns tape) _).run log3).run st3 with
                | mk p4 st4 =>
                  rcases p4 with ⟨⟨rY, eInner, tr4⟩, log4⟩; dsimp only
                  by_cases hry : 0 < rY.size
                  · rw [dite_eq_left hry]
                    split_ifs
                    · rfl
                    · rw [detLogShaImpl_bind]
                      cases ((simulateQ (detLogShaImpl projNovaROAns tape) _).run log4).run st4 with
                      | mk p5 st5 =>
                        rcases p5 with ⟨⟨beta, tr5⟩, log5⟩; dsimp only
                        have hBatResSz := romVerifySumcheckRounds_detLog_size trOps
                          (fun p : UniPolyDeg2 Scalar => #[p.c0, p.c2]) UniPolyDeg2.eval "batch"
                          proof.batchProof.polys 0 (proof.vW + beta * proof.vE)
                          (Array.emptyWithCapacity shape.numRoundsK) tr5 tape log5 st5
                        rw [detLogShaImpl_bind]
                        cases hB : ((simulateQ (detLogShaImpl projNovaROAns tape)
                          (romVerifySumcheckRounds trOps (fun p : UniPolyDeg2 Scalar => #[p.c0, p.c2])
                            UniPolyDeg2.eval "batch" proof.batchProof.polys 0 (proof.vW + beta * proof.vE)
                            (Array.emptyWithCapacity shape.numRoundsK) tr5)).run log5).run st5 with
                        | mk p6 st6 =>
                          rcases p6 with ⟨⟨rU, eBatch, tr6⟩, log6⟩; dsimp only
                          rw [hB] at hBatResSz
                          have hrUSz : rU.size = shape.numRoundsK := by
                            simpa [hBatSz] using hBatResSz
                          split_ifs
                          · rfl
                          · rw [detLogShaImpl_bind]
                            cases ((simulateQ (detLogShaImpl projNovaROAns tape) _).run log6).run st6 with
                            | mk p7 st7 =>
                              rcases p7 with ⟨⟨alpha, tr7⟩, log7⟩; dsimp only
                              exact romVerifyIPA_isOk_false_of_bad_k ops.ipaOps trOps side deriveU?
                                (ops.ckGensSize ck) (ckH ck) (commitChecked ck) tr7 _ rU _ proof.ipaProof
                                (by rw [hrUSz]; exact hBadK) tape log7 st7
                  · rw [dite_eq_right hry]; rfl

lemma detCompressedSNARKROMGame_none_of_bad_k {arity : Nat} {UserH : Type}
    (pp : PublicParams arity UserH)
    (detProver : OracleComp NovaROSpec (Nat × Vector VestaFp arity × CompressedSNARK arity))
    (hBad : pp.shapePrimary.numRoundsK = 0 ∨ 62 < pp.shapePrimary.numRoundsK ∨
      pp.shapePrimary.isWellFormed = false ∨
      pp.shapeSecondary.numRoundsK = 0 ∨ 62 < pp.shapeSecondary.numRoundsK ∨
      pp.shapeSecondary.isWellFormed = false)
    (tape : List NovaROAns) :
    (evalDetPure projNovaROAns (detCompressedSNARKROMGame pp detProver) tape).1 = none := by
  by_contra hNe
  cases hEv : (evalDetPure projNovaROAns (detCompressedSNARKROMGame pp detProver) tape).1 with
  | none => exact hNe hEv
  | some triple =>
      rcases triple with ⟨⟨ns, z0, p⟩, proj, slots⟩
      have hEval : evalDetPure projNovaROAns (detCompressedSNARKROMGame pp detProver) tape =
          (some ((ns, z0, p), proj, slots),
            (evalDetPure projNovaROAns (detCompressedSNARKROMGame pp detProver) tape).2) := by
        exact Prod.ext hEv rfl
      have hDec := evalDetPure_some_decompose pp detProver tape hEval
      dsimp only at hDec
      rcases hP : runDetState projNovaROAns tape detProver (∅, fun _ => none, #[]) with ⟨⟨ns', z0', p'⟩, stP⟩
      rw [hP] at hDec; dsimp only at hDec
      rcases hV : ((simulateQ (detLogImpl projNovaROAns tape)
          (romVerifyCompressedSNARKFull pp p' ns' z0')).run #[]).run stP with ⟨⟨ok, logV⟩, stV⟩
      rw [hV] at hDec; dsimp only at hDec
      have hOk : ok = true := hDec.2.2.1
      unfold romVerifyCompressedSNARKFull at hV
      cases hHdr : CompressedSNARK.validateIVCHeader pp.digest ns' z0' p'.zi p'.rU1 p'.rU2 p'.l_u2 p'.ri1 p'.ri2 with
      | error _ => rw [hHdr] at hV; simp [detLogImpl] at hV; rcases hV with ⟨⟨rfl, _⟩, _⟩; cases hOk
      | ok u0 =>
          cases u0; rw [hHdr] at hV; dsimp only at hV
          split_ifs at hV with hG
          · simp [detLogImpl] at hV; rcases hV with ⟨⟨rfl, _⟩, _⟩; cases hOk
          · rw [detLogImpl_bind] at hV
            cases hN : ((simulateQ (detLogImpl projNovaROAns tape) _).run #[]).run stP with
            | mk pN stN =>
              rcases pN with ⟨rFull2, logN⟩; rw [hN] at hV; dsimp only at hV
              rw [detLogImpl_liftM_sha] at hV
              rw [detLogShaImpl_bind] at hV
              cases hR1 : ((simulateQ (detLogShaImpl projNovaROAns tape) _).run logN).run stN with
              | mk pR1 stR1 =>
                rcases pR1 with ⟨rn1, logR1⟩; rw [hR1] at hV; dsimp only at hV
                cases rn1 with
                | error _ => simp only [simulateQ_pure, StateT.run_pure] at hV; rcases hV with ⟨⟨rfl, _⟩, _⟩; cases hOk
                | ok q1 =>
                  rcases q1 with ⟨u1Star, trP1⟩; dsimp only at hV
                  rw [detLogShaImpl_bind] at hV
                  cases hS1 : ((simulateQ (detLogShaImpl projNovaROAns tape)
                    (romVerifySpartan Pallas.RelaxedR1CSSNARK.ops vestaROTranscriptOps "Pallas"
                      Pallas.IPA.deriveU? (·.h) BellaNova.Pallas.commitChecked
                      pp.shapePrimary pp.ckPrimary trP1 u1Star p'.snarkPrimary)).run logR1).run stR1 with
                  | mk pS1 stS1 =>
                    rcases pS1 with ⟨sp1, logS1⟩; rw [hS1] at hV; dsimp only at hV
                    cases sp1 with
                    | error _ => simp only [simulateQ_pure, StateT.run_pure] at hV; rcases hV with ⟨⟨rfl, _⟩, _⟩; cases hOk
                    | ok _ =>
                      rcases hBad with hBadP | hBadP | hBadP | hBadS
                      · have hf := romVerifySpartan_isOk_false_of_bad_k Pallas.RelaxedR1CSSNARK.ops
                          vestaROTranscriptOps "Pallas" Pallas.IPA.deriveU? (·.h) BellaNova.Pallas.commitChecked
                          pp.shapePrimary pp.ckPrimary trP1 u1Star p'.snarkPrimary (Or.inl hBadP) tape logR1 stR1
                        rw [hS1] at hf; simp [Except.isOk, Except.toBool] at hf
                      · have hf := romVerifySpartan_isOk_false_of_bad_k Pallas.RelaxedR1CSSNARK.ops
                          vestaROTranscriptOps "Pallas" Pallas.IPA.deriveU? (·.h) BellaNova.Pallas.commitChecked
                          pp.shapePrimary pp.ckPrimary trP1 u1Star p'.snarkPrimary (Or.inr (Or.inl hBadP)) tape logR1 stR1
                        rw [hS1] at hf; simp [Except.isOk, Except.toBool] at hf
                      · have hf := romVerifySpartan_isOk_false_of_bad_k Pallas.RelaxedR1CSSNARK.ops
                          vestaROTranscriptOps "Pallas" Pallas.IPA.deriveU? (·.h) BellaNova.Pallas.commitChecked
                          pp.shapePrimary pp.ckPrimary trP1 u1Star p'.snarkPrimary (Or.inr (Or.inr hBadP)) tape logR1 stR1
                        rw [hS1] at hf; simp [Except.isOk, Except.toBool] at hf
                      · rw [detLogShaImpl_bind] at hV
                        cases hR2 : ((simulateQ (detLogShaImpl projNovaROAns tape) _).run logS1).run stS1 with
                        | mk pR2 stR2 =>
                          rcases pR2 with ⟨rn2, logR2⟩; rw [hR2] at hV; dsimp only at hV
                          cases rn2 with
                          | error _ => simp only [simulateQ_pure, StateT.run_pure] at hV; rcases hV with ⟨⟨rfl, _⟩, _⟩; cases hOk
                          | ok q2 =>
                            rcases q2 with ⟨u2Star, trS1⟩; dsimp only at hV
                            rw [detLogShaImpl_bind] at hV
                            cases hS2 : ((simulateQ (detLogShaImpl projNovaROAns tape)
                              (romVerifySpartan Vesta.RelaxedR1CSSNARK.ops pallasROTranscriptOps "Vesta"
                                Vesta.IPA.deriveU? (·.h) BellaNova.Vesta.commitChecked
                                pp.shapeSecondary pp.ckSecondary trS1 u2Star p'.snarkSecondary)).run logR2).run stR2 with
                            | mk pS2 stS2 =>
                              rcases pS2 with ⟨sp2, logS2⟩; rw [hS2] at hV; dsimp only at hV
                              cases sp2 with
                              | error _ => simp only [simulateQ_pure, StateT.run_pure] at hV; rcases hV with ⟨⟨rfl, _⟩, _⟩; cases hOk
                              | ok _ =>
                                have hf := romVerifySpartan_isOk_false_of_bad_k Vesta.RelaxedR1CSSNARK.ops
                                  pallasROTranscriptOps "Vesta" Vesta.IPA.deriveU? (·.h) BellaNova.Vesta.commitChecked
                                  pp.shapeSecondary pp.ckSecondary trS1 u2Star p'.snarkSecondary
                                  hBadS tape logR2 stR2
                                rw [hS2] at hf; simp [Except.isOk, Except.toBool] at hf

private lemma ennreal_div_le_of_mul_le {a b c d : Nat} (hb : 0 < b) (hd : 0 < d)
    (h : a * d ≤ c * b) :
    (a : ℝ≥0∞) / (b : ℝ≥0∞) ≤ (c : ℝ≥0∞) / (d : ℝ≥0∞) := by
  have hb0 : (b : ℝ≥0∞) ≠ 0 := by positivity
  have hbt : (b : ℝ≥0∞) ≠ ⊤ := by finiteness
  have hd0 : (d : ℝ≥0∞) ≠ 0 := by positivity
  have hdt : (d : ℝ≥0∞) ≠ ⊤ := by finiteness
  rw [ENNReal.div_le_iff hb0 hbt, mul_comm, ← mul_div_assoc, ENNReal.le_div_iff_mul_le (Or.inl hd0) (Or.inl hdt),
    mul_comm (b : ℝ≥0∞)]
  exact_mod_cast h

private lemma spartanRSq_le_of_k_le {Scalar : Type} (shape : R1CSShape Scalar)
    (hk : shape.numRoundsK ≤ 62) : spartanRSq shape ≤ 316 := by
  have h1 := shape.ipaKeySize_eq_pow2.2.2.2.2.1
  have h2 := shape.ipaKeySize_eq_pow2.2.2.2.2.2.1
  have hY : shape.numRoundsY = shape.numRoundsW + 1 := rfl
  unfold spartanRSq
  omega

private lemma branch_err_le_budget (cardF : Nat) (hModLow : 2 ^ 254 ≤ cardF) (hModHi : cardF < 2 ^ 255)
    {Scalar : Type} (shape : R1CSShape Scalar) (Q : Nat) (hk : shape.numRoundsK ≤ 62) :
    let B := stage4Budget Q
    let k := shape.numRoundsK
    (Q + 1 : ℝ≥0∞) *
      (((12 * k + 8 : Nat) : ℝ≥0∞) / ((cardF - 1 : Nat) : ℝ≥0∞) +
        (3 : ℝ≥0∞) / (cardF : ℝ≥0∞) +
        spartanIOPInteractiveError cardF shape +
        ((2 * k + 6 : Nat) : ℝ≥0∞) / (B : ℝ≥0∞)) +
    (Q + 1 : ℝ≥0∞) * ((1 : ℝ≥0∞) / (cardF : ℝ≥0∞)) ≤
    (Q + 1 : ℝ≥0∞) * rnifsInteractiveError cardF +
    3 * ((Q + 1 : ℝ≥0∞) * spartanInteractiveError cardF shape) := by
  dsimp only
  rw [← mul_assoc 3 (Q + 1 : ℝ≥0∞), mul_comm 3 (Q + 1 : ℝ≥0∞), mul_assoc, ← mul_add, ← mul_add]
  refine mul_le_mul_of_nonneg_left ?_ bot_le
  unfold rnifsInteractiveError spartanInteractiveError ipaInteractiveError spartanIOPInteractiveError
  have hF0 : 0 < cardF := by omega
  have hFm1 : 0 < cardF - 1 := by omega
  have h3over : (3 : ℝ≥0∞) / ((cardF - 1 : Nat) : ℝ≥0∞) ≤ (4 : ℝ≥0∞) / (cardF : ℝ≥0∞) := by
    have h3 : (3 : ℝ≥0∞) = ((3 : Nat) : ℝ≥0∞) := by norm_cast
    have h4 : (4 : ℝ≥0∞) = ((4 : Nat) : ℝ≥0∞) := by norm_cast
    rw [h3, h4]
    refine ennreal_div_le_of_mul_le hFm1 hF0 ?_
    have h4le : 4 ≤ cardF := by
      have : 4 ≤ 2 ^ 254 := by decide
      omega
    omega
  have hBover : ((2 * shape.numRoundsK + 6 : Nat) : ℝ≥0∞) / (stage4Budget Q : ℝ≥0∞) ≤
      (1 : ℝ≥0∞) / (cardF : ℝ≥0∞) := by
    have hBpos : 0 < stage4Budget Q := by unfold stage4Budget; positivity
    have h1 : (1 : ℝ≥0∞) = ((1 : Nat) : ℝ≥0∞) := by norm_cast
    rw [h1]
    refine ennreal_div_le_of_mul_le hBpos hF0 ?_
    unfold stage4Budget
    have h1' : (2 * shape.numRoundsK + 6) * cardF ≤ 130 * 2 ^ 255 := by
      have : 2 * shape.numRoundsK + 6 ≤ 130 := by omega
      exact Nat.mul_le_mul this (Nat.le_of_lt hModHi)
    have h2' : 130 * 2 ^ 255 ≤ 1 * ((Q + 1) * 2 ^ 270) := by
      have hQ1 : 1 ≤ Q + 1 := Nat.succ_le_succ (Nat.zero_le Q)
      have hPow : 130 * 2 ^ 255 ≤ 2 ^ 270 := by
        calc 130 * 2 ^ 255 ≤ 2 ^ 8 * 2 ^ 255 := Nat.mul_le_mul_right _ (by decide)
          _ = 2 ^ 263 := by rw [← pow_add]
          _ ≤ 2 ^ 270 := pow_le_pow_right₀ (by decide : (1 : Nat) ≤ 2) (by omega)
      calc 130 * 2 ^ 255 ≤ 2 ^ 270 := hPow
        _ = 1 * (1 * 2 ^ 270) := by simp only [one_mul]
        _ ≤ 1 * ((Q + 1) * 2 ^ 270) := Nat.mul_le_mul_left 1 (Nat.mul_le_mul_right _ hQ1)
    exact le_trans h1' h2'
  have hSplit1 : ((12 * shape.numRoundsK + 8 : Nat) : ℝ≥0∞) / ((cardF - 1 : Nat) : ℝ≥0∞) =
      ((12 * shape.numRoundsK + 5 : Nat) : ℝ≥0∞) / ((cardF - 1 : Nat) : ℝ≥0∞) +
      (3 : ℝ≥0∞) / ((cardF - 1 : Nat) : ℝ≥0∞) := by
    rw [← ENNReal.add_div]; congr 1; norm_cast
  have hRhs1 : (2 : ℝ≥0∞) / ((cardF - 1 : Nat) : ℝ≥0∞) +
      3 * ((((4 * shape.numRoundsK + 1 : Nat) : ℝ≥0∞) / ((cardF - 1 : Nat) : ℝ≥0∞))) =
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
        ((2 * shape.numRoundsK + 6 : Nat) : ℝ≥0∞) / (stage4Budget Q : ℝ≥0∞) +
        (1 : ℝ≥0∞) / (cardF : ℝ≥0∞)
      = ((12 * shape.numRoundsK + 5 : Nat) : ℝ≥0∞) / ((cardF - 1 : Nat) : ℝ≥0∞) +
        ((3 : ℝ≥0∞) / ((cardF - 1 : Nat) : ℝ≥0∞) + (3 : ℝ≥0∞) / (cardF : ℝ≥0∞) +
         ((4 * shape.numRoundsX + 2 * shape.numRoundsY + 2 * shape.numRoundsK + 5 : Nat) : ℝ≥0∞) / (cardF : ℝ≥0∞) +
         ((2 * shape.numRoundsK + 6 : Nat) : ℝ≥0∞) / (stage4Budget Q : ℝ≥0∞) +
         (1 : ℝ≥0∞) / (cardF : ℝ≥0∞)) := by rw [hSplit1]; ring
    _ ≤ ((12 * shape.numRoundsK + 5 : Nat) : ℝ≥0∞) / ((cardF - 1 : Nat) : ℝ≥0∞) +
        ((4 : ℝ≥0∞) / (cardF : ℝ≥0∞) + (3 : ℝ≥0∞) / (cardF : ℝ≥0∞) +
         ((4 * shape.numRoundsX + 2 * shape.numRoundsY + 2 * shape.numRoundsK + 5 : Nat) : ℝ≥0∞) / (cardF : ℝ≥0∞) +
         (1 : ℝ≥0∞) / (cardF : ℝ≥0∞) + (1 : ℝ≥0∞) / (cardF : ℝ≥0∞)) := by
          gcongr
    _ ≤ _ := by gcongr

lemma compressedSNARKTheorem4ROMError_assembly {arity Q : Nat} {UserH : Type}
    (pp : PublicParams arity UserH)
    (hkP : pp.shapePrimary.numRoundsK ≤ 62) (hkS : pp.shapeSecondary.numRoundsK ≤ 62) :
    let B := stage4Budget Q
    let N_max := Q + boundaryVerQueryBound pp
    let k1 := pp.shapePrimary.numRoundsK
    let k2 := pp.shapeSecondary.numRoundsK
    (N_max : ℝ≥0∞) * 125 * squeezeTailBound +
    (((N_max * (N_max - 1) : Nat) : ℝ≥0∞) / (2 * (2 ^ 256 : ℝ≥0∞)) +
     ((N_max * (N_max + 1) : Nat) : ℝ≥0∞) / (2 * (2 ^ 256 : ℝ≥0∞))) +
    ((Q + 1 : ℝ≥0∞) *
      (((12 * k1 + 8 : Nat) : ℝ≥0∞) / ((Pasta.q - 1 : Nat) : ℝ≥0∞) +
        (3 : ℝ≥0∞) / (Pasta.q : ℝ≥0∞) +
        spartanIOPInteractiveError Pasta.q pp.shapePrimary +
        ((2 * k1 + 6 : Nat) : ℝ≥0∞) / (B : ℝ≥0∞))) +
    ((Q + 1 : ℝ≥0∞) *
      (((12 * k2 + 8 : Nat) : ℝ≥0∞) / ((Pasta.p - 1 : Nat) : ℝ≥0∞) +
        (3 : ℝ≥0∞) / (Pasta.p : ℝ≥0∞) +
        spartanIOPInteractiveError Pasta.p pp.shapeSecondary +
        ((2 * k2 + 6 : Nat) : ℝ≥0∞) / (B : ℝ≥0∞))) +
    nifsROMError Pasta.q Q ≤
    compressedSNARKTheorem4ROMError pp Q := by
  dsimp only
  set N_max := Q + boundaryVerQueryBound pp
  have hRSq1 : spartanRSq pp.shapePrimary ≤ 316 := spartanRSq_le_of_k_le pp.shapePrimary hkP
  have hRSq2 : spartanRSq pp.shapeSecondary ≤ 316 := spartanRSq_le_of_k_le pp.shapeSecondary hkS
  have hSqLe : (N_max : ℝ≥0∞) * 125 * squeezeTailBound ≤ (Q + 1 : ℝ≥0∞) * ((1 : ℝ≥0∞) / (Pasta.q : ℝ≥0∞)) := by
    have hNle : N_max ≤ (Q + 1) * 700000 := by
      dsimp only [N_max, boundaryVerQueryBound, transcriptSqueezeMaxAttempts]
      omega
    have hSqVal : squeezeTailBound = (1 : ℝ≥0∞) / (2 ^ 1024 : ℝ≥0∞) := by
      unfold squeezeTailBound transcriptSqueezeMaxAttempts
      rw [one_div, ← ENNReal.inv_pow, ← one_div]
    rw [hSqVal]
    have hMul : (N_max : ℝ≥0∞) * 125 ≤ ((Q + 1 : Nat) : ℝ≥0∞) * (87500000 : Nat) := by
      have : N_max * 125 ≤ (Q + 1) * 87500000 := by omega
      exact_mod_cast this
    have hRat : ((87500000 : Nat) : ℝ≥0∞) / (2 ^ 1024 : ℝ≥0∞) ≤ (1 : ℝ≥0∞) / (Pasta.q : ℝ≥0∞) := by
      have hPow : (2 ^ 1024 : ℝ≥0∞) = ((2 ^ 1024 : Nat) : ℝ≥0∞) := by
        rw [Nat.cast_pow, Nat.cast_ofNat]
      have h1 : (1 : ℝ≥0∞) = ((1 : Nat) : ℝ≥0∞) := by norm_cast
      rw [hPow, h1]
      refine ennreal_div_le_of_mul_le (pow_pos (by decide : (0 : Nat) < 2) 1024) (by decide) ?_
      have hqLt : Pasta.q < 2 ^ 255 := by decide
      have h87 : 87500000 * 2 ^ 255 ≤ 2 ^ 1024 := by
        calc 87500000 * 2 ^ 255 ≤ 2 ^ 27 * 2 ^ 255 := Nat.mul_le_mul_right _ (by decide)
          _ = 2 ^ 282 := by rw [← pow_add]
          _ ≤ 2 ^ 1024 := pow_le_pow_right₀ (by decide : (1 : Nat) ≤ 2) (by omega)
      calc 87500000 * Pasta.q ≤ 87500000 * 2 ^ 255 := Nat.mul_le_mul_left _ (Nat.le_of_lt hqLt)
        _ ≤ 1 * 2 ^ 1024 := by rw [one_mul]; exact h87
    calc
      (N_max : ℝ≥0∞) * 125 * ((1 : ℝ≥0∞) / (2 ^ 1024 : ℝ≥0∞))
        ≤ (((Q + 1 : Nat) : ℝ≥0∞) * (87500000 : Nat)) * ((1 : ℝ≥0∞) / (2 ^ 1024 : ℝ≥0∞)) := by gcongr
      _ = (Q + 1 : ℝ≥0∞) * (((87500000 : Nat) : ℝ≥0∞) / (2 ^ 1024 : ℝ≥0∞)) := by
            push_cast; rw [mul_assoc, mul_one_div]
      _ ≤ (Q + 1 : ℝ≥0∞) * ((1 : ℝ≥0∞) / (Pasta.q : ℝ≥0∞)) := by gcongr
  have hBday :
      ((N_max * (N_max - 1) : Nat) : ℝ≥0∞) / (2 * (2 ^ 256 : ℝ≥0∞)) +
      ((N_max * (N_max + 1) : Nat) : ℝ≥0∞) / (2 * (2 ^ 256 : ℝ≥0∞)) ≤
      3 * sha256BirthdayBound (Q + (spartanRSq pp.shapePrimary + 1) * (1 + transcriptSqueezeMaxAttempts)) +
      9 * sha256BirthdayBound (Q + (spartanRSq pp.shapeSecondary + 1) * (1 + transcriptSqueezeMaxAttempts)) := by
    unfold sha256BirthdayBound
    rw [← ENNReal.add_div, ← mul_div_assoc, ← mul_div_assoc, ← ENNReal.add_div]
    refine ENNReal.div_le_div_right ?_ _
    set A := Q + (spartanRSq pp.shapePrimary + 1) * (1 + transcriptSqueezeMaxAttempts)
    set B := Q + (spartanRSq pp.shapeSecondary + 1) * (1 + transcriptSqueezeMaxAttempts)
    have hN_le_AB : N_max ≤ A + B + 3 := by
      dsimp only [N_max, boundaryVerQueryBound, A, B]
      have : (spartanRSq pp.shapePrimary + spartanRSq pp.shapeSecondary + 2) * (1 + transcriptSqueezeMaxAttempts) =
          (spartanRSq pp.shapePrimary + 1) * (1 + transcriptSqueezeMaxAttempts) +
          (spartanRSq pp.shapeSecondary + 1) * (1 + transcriptSqueezeMaxAttempts) := by ring
      omega
    have hNatIneq : N_max * (N_max - 1) + N_max * (N_max + 1) ≤
        3 * ((A + 2) * (A + 1)) + 9 * ((B + 2) * (B + 1)) := by
      have h1 : N_max * (N_max - 1) + N_max * (N_max + 1) ≤ 2 * N_max * N_max := by
        cases N_max with
        | zero => simp
        | succ m => simp only [Nat.add_sub_cancel]; nlinarith
      have h2 : 2 * N_max * N_max ≤ 2 * (A + B + 3) * (A + B + 3) := by nlinarith
      have h3 : 2 * (A + B + 3) * (A + B + 3) ≤ 3 * ((A + 2) * (A + 1)) + 9 * ((B + 2) * (B + 1)) := by
        zify; nlinarith [sq_nonneg (2 * (A : Int) - 4 * (B : Int) - 3)]
      omega
    exact_mod_cast hNatIneq
  have hPrim := branch_err_le_budget Pasta.q (by decide) (by decide) pp.shapePrimary Q hkP
  have hSec := branch_err_le_budget Pasta.p (by decide) (by decide) pp.shapeSecondary Q hkS
  have hSec' :
      (Q + 1 : ℝ≥0∞) *
        (((12 * pp.shapeSecondary.numRoundsK + 8 : Nat) : ℝ≥0∞) / ((Pasta.p - 1 : Nat) : ℝ≥0∞) +
          (3 : ℝ≥0∞) / (Pasta.p : ℝ≥0∞) +
          spartanIOPInteractiveError Pasta.p pp.shapeSecondary +
          ((2 * pp.shapeSecondary.numRoundsK + 6 : Nat) : ℝ≥0∞) / (stage4Budget Q : ℝ≥0∞)) ≤
      (Q + 1 : ℝ≥0∞) * rnifsInteractiveError Pasta.p +
      3 * ((Q + 1 : ℝ≥0∞) * spartanInteractiveError Pasta.p pp.shapeSecondary) :=
    le_trans le_self_add hSec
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
      (3 * sha256BirthdayBound (Q + (spartanRSq pp.shapePrimary + 1) * (1 + transcriptSqueezeMaxAttempts)) +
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
            (3 * sha256BirthdayBound (Q + (spartanRSq pp.shapePrimary + 1) * (1 + transcriptSqueezeMaxAttempts)) +
              9 * sha256BirthdayBound (Q + (spartanRSq pp.shapeSecondary + 1) * (1 + transcriptSqueezeMaxAttempts))) := by
              gcongr
      _ = nifsROMError Pasta.q Q +
            ((Q + 1 : ℝ≥0∞) * rnifsInteractiveError Pasta.q + 0 + 0) +
            3 * ((Q + 1 : ℝ≥0∞) * spartanInteractiveError Pasta.q pp.shapePrimary + 0 +
              sha256BirthdayBound (Q + (spartanRSq pp.shapePrimary + 1) * (1 + transcriptSqueezeMaxAttempts))) +
            3 * (((Q + 1 : ℝ≥0∞) * rnifsInteractiveError Pasta.p + 0 + 0) +
              3 * ((Q + 1 : ℝ≥0∞) * spartanInteractiveError Pasta.p pp.shapeSecondary + 0 +
                sha256BirthdayBound (Q + (spartanRSq pp.shapeSecondary + 1) * (1 + transcriptSqueezeMaxAttempts)))) := by
              ring
      _ ≤ _ := by gcongr <;> exact bot_le
  refine le_trans ?_ hDrop
  calc
    (N_max : ℝ≥0∞) * 125 * squeezeTailBound +
      (((N_max * (N_max - 1) : Nat) : ℝ≥0∞) / (2 * (2 ^ 256 : ℝ≥0∞)) +
       ((N_max * (N_max + 1) : Nat) : ℝ≥0∞) / (2 * (2 ^ 256 : ℝ≥0∞))) +
      (Q + 1 : ℝ≥0∞) *
        (((12 * pp.shapePrimary.numRoundsK + 8 : Nat) : ℝ≥0∞) / ((Pasta.q - 1 : Nat) : ℝ≥0∞) +
          (3 : ℝ≥0∞) / (Pasta.q : ℝ≥0∞) +
          spartanIOPInteractiveError Pasta.q pp.shapePrimary +
          ((2 * pp.shapePrimary.numRoundsK + 6 : Nat) : ℝ≥0∞) / (stage4Budget Q : ℝ≥0∞)) +
      (Q + 1 : ℝ≥0∞) *
        (((12 * pp.shapeSecondary.numRoundsK + 8 : Nat) : ℝ≥0∞) / ((Pasta.p - 1 : Nat) : ℝ≥0∞) +
          (3 : ℝ≥0∞) / (Pasta.p : ℝ≥0∞) +
          spartanIOPInteractiveError Pasta.p pp.shapeSecondary +
          ((2 * pp.shapeSecondary.numRoundsK + 6 : Nat) : ℝ≥0∞) / (stage4Budget Q : ℝ≥0∞)) +
      nifsROMError Pasta.q Q
      = nifsROMError Pasta.q Q +
        ((Q + 1 : ℝ≥0∞) *
          (((12 * pp.shapePrimary.numRoundsK + 8 : Nat) : ℝ≥0∞) / ((Pasta.q - 1 : Nat) : ℝ≥0∞) +
            (3 : ℝ≥0∞) / (Pasta.q : ℝ≥0∞) +
            spartanIOPInteractiveError Pasta.q pp.shapePrimary +
            ((2 * pp.shapePrimary.numRoundsK + 6 : Nat) : ℝ≥0∞) / (stage4Budget Q : ℝ≥0∞)) +
          (N_max : ℝ≥0∞) * 125 * squeezeTailBound) +
        (Q + 1 : ℝ≥0∞) *
          (((12 * pp.shapeSecondary.numRoundsK + 8 : Nat) : ℝ≥0∞) / ((Pasta.p - 1 : Nat) : ℝ≥0∞) +
            (3 : ℝ≥0∞) / (Pasta.p : ℝ≥0∞) +
            spartanIOPInteractiveError Pasta.p pp.shapeSecondary +
            ((2 * pp.shapeSecondary.numRoundsK + 6 : Nat) : ℝ≥0∞) / (stage4Budget Q : ℝ≥0∞)) +
        (((N_max * (N_max - 1) : Nat) : ℝ≥0∞) / (2 * (2 ^ 256 : ℝ≥0∞)) +
         ((N_max * (N_max + 1) : Nat) : ℝ≥0∞) / (2 * (2 ^ 256 : ℝ≥0∞))) := by ring
    _ ≤ nifsROMError Pasta.q Q +
        ((Q + 1 : ℝ≥0∞) *
          (((12 * pp.shapePrimary.numRoundsK + 8 : Nat) : ℝ≥0∞) / ((Pasta.q - 1 : Nat) : ℝ≥0∞) +
            (3 : ℝ≥0∞) / (Pasta.q : ℝ≥0∞) +
            spartanIOPInteractiveError Pasta.q pp.shapePrimary +
            ((2 * pp.shapePrimary.numRoundsK + 6 : Nat) : ℝ≥0∞) / (stage4Budget Q : ℝ≥0∞)) +
          (Q + 1 : ℝ≥0∞) * ((1 : ℝ≥0∞) / (Pasta.q : ℝ≥0∞))) +
        ((Q + 1 : ℝ≥0∞) * rnifsInteractiveError Pasta.p +
          3 * ((Q + 1 : ℝ≥0∞) * spartanInteractiveError Pasta.p pp.shapeSecondary)) +
        (3 * sha256BirthdayBound (Q + (spartanRSq pp.shapePrimary + 1) * (1 + transcriptSqueezeMaxAttempts)) +
          9 * sha256BirthdayBound (Q + (spartanRSq pp.shapeSecondary + 1) * (1 + transcriptSqueezeMaxAttempts))) := by
          gcongr
    _ ≤ _ := by gcongr

/-! ### Section 2: Initial `runView = none` Bound (`initial_decodeView_none_le`) -/

namespace SpartanErrAux

lemma digestAccepted_p_true_imp_q_true (d : Digest32)
    (h : digestAccepted Pasta.pLimbs true d = true) :
    digestAccepted Pasta.qLimbs true d = true := by
  have hp : Pasta.pLimbs.toNat = Pasta.p := by decide
  have hq : Pasta.qLimbs.toNat = Pasta.q := by decide
  have hlt : Pasta.p < Pasta.q := by decide
  rw [digestAccepted_iff, hp] at h
  rw [digestAccepted_iff, hq]
  exact ⟨by omega, h.2⟩

lemma digestAccepted_p_true_imp_q_false (d : Digest32)
    (h : digestAccepted Pasta.pLimbs true d = true) :
    digestAccepted Pasta.qLimbs false d = true := by
  have hp : Pasta.pLimbs.toNat = Pasta.p := by decide
  have hq : Pasta.qLimbs.toNat = Pasta.q := by decide
  have hlt : Pasta.p < Pasta.q := by decide
  rw [digestAccepted_iff, hp] at h
  rw [digestAccepted_iff, hq]
  exact ⟨by omega, fun hf => by cases hf⟩

lemma digestAccepted_p_true_imp_p_false (d : Digest32)
    (h : digestAccepted Pasta.pLimbs true d = true) :
    digestAccepted Pasta.pLimbs false d = true := by
  rw [digestAccepted_iff] at h ⊢
  exact ⟨h.1, fun hf => by cases hf⟩

lemma firstAcceptedFromTape_none_mono {F₁ F₂ : Type}
    (mod1 mod2 : Limbs4) (of1 : Limbs4 → F₁) (of2 : Limbs4 → F₂)
    (nz1 nz2 : Bool)
    (hMono : ∀ d, digestAccepted mod1 nz1 d = true → digestAccepted mod2 nz2 d = true) :
    ∀ (rem : Nat) (t : List NovaROAns),
      firstAcceptedFromTape mod2 of2 nz2 rem t = none →
      firstAcceptedFromTape mod1 of1 nz1 rem t = none
  | 0, _, _ => rfl
  | _ + 1, [], _ => rfl
  | rem + 1, a :: rest, h => by
      simp only [firstAcceptedFromTape] at h ⊢
      by_cases h1 : digestAccepted mod1 nz1 a.1 = true
      · have h2 := hMono a.1 h1
        simp [h2] at h
      · have h2 : ¬ digestAccepted mod2 nz2 a.1 = true := by
          intro hc; simp [hc] at h
        simp only [h1]
        simp only [h2] at h
        exact firstAcceptedFromTape_none_mono mod1 mod2 of1 of2 nz1 nz2 hMono rem rest h

/-- A ratchet seed `seed` is squeeze-exhausted in state `stV` if EVERY 62*1024-element tape
agreeing with `stV.1` on `expandKeys seed (62 * 1024)` exhausts at least one of the three
possible squeeze templates (single `Pasta.p` nonzero, `sX1`-element `Pasta.q` array, or
`sX2`-element `Pasta.p` array). -/
def ExhaustedAt (sX1 sX2 : Nat)
    (stV : DetROState NovaROSpec.Domain NovaROAns NovaROSpec) (seed : Digest32) : Prop :=
  ∀ (t : List NovaROAns) (htLen : t.length = 62 * transcriptSqueezeMaxAttempts),
    (∀ j (hj : j < 62 * transcriptSqueezeMaxAttempts),
      let q : NovaROSpec.Domain := Sum.inl (encodeExpandQueryBytes transcriptExpandDomainTag seed (UInt64.ofNat j))
      stV.1 q = none ∨ stV.1 q = some (t[j]'(by omega)).1) →
    firstAcceptedFromTape Pasta.pLimbs pallasOfCanonicalLimbs4 true transcriptSqueezeMaxAttempts t = none ∨
    sampleSeqArrayFromTape Pasta.qLimbs vestaOfCanonicalLimbs4 transcriptSqueezeMaxAttempts sX1 t = none ∨
    sampleSeqArrayFromTape Pasta.pLimbs pallasOfCanonicalLimbs4 transcriptSqueezeMaxAttempts sX2 t = none

lemma not_exhaustedAt_of_all_none (sX1 sX2 : Nat) (h1 : sX1 ≤ 62) (h2 : sX2 ≤ 62)
    (stV : DetROState NovaROSpec.Domain NovaROAns NovaROSpec) (seed : Digest32)
    (hNone : ∀ j < 62 * transcriptSqueezeMaxAttempts,
      stV.1 (Sum.inl (encodeExpandQueryBytes transcriptExpandDomainTag seed (UInt64.ofNat j))) = none) :
    ¬ ExhaustedAt sX1 sX2 stV seed := by
  intro hEx
  have hpMod : Pasta.pLimbs.toNat = Pasta.p := by decide
  have hpBound : Pasta.p < 2 ^ 255 := by decide
  have h0lt : 0 < if true then Pasta.p - 1 else Pasta.p := by decide
  let dGood : Digest32 := digestWithIdx true 0 ⟨0, by decide⟩
  have hAccP : digestAccepted Pasta.pLimbs true dGood = true :=
    digestAccepted_digestWithIdx hpMod hpBound true h0lt ⟨0, by decide⟩
  have hAccQ : digestAccepted Pasta.qLimbs false dGood = true :=
    digestAccepted_p_true_imp_q_false dGood hAccP
  have hAccPF : digestAccepted Pasta.pLimbs false dGood = true :=
    digestAccepted_p_true_imp_p_false dGood hAccP
  let aGood : NovaROAns := (dGood, PallasFp.zero, VestaFp.zero)
  let tGood : List NovaROAns := List.replicate (62 * transcriptSqueezeMaxAttempts) aGood
  have hGoodSeq : ∀ {F : Type} (modL : Limbs4) (ofC : Limbs4 → F),
      digestAccepted modL false dGood = true →
      ∀ (m k : Nat), m ≤ k →
        ∃ xs, sampleSeqArrayFromTape modL ofC transcriptSqueezeMaxAttempts m (List.replicate k aGood) =
          some (xs, List.replicate (k - m) aGood) := by
    intro F modL ofC hAcc m
    induction m with
    | zero =>
        intro k _; exact ⟨#[], by simp [sampleSeqArrayFromTape]⟩
    | succ m ih =>
        intro k hk
        rcases ih k (by omega) with ⟨xs, hxs⟩
        have hkPos : k - m = (k - m - 1) + 1 := by omega
        refine ⟨xs.push (ofC (bytesTo255BitLimbs4 dGood.toByteArray)), ?_⟩
        unfold sampleSeqArrayFromTape
        rw [hxs]
        dsimp only [Bind.bind, Option.bind]
        rw [hkPos, List.replicate_succ]
        have hFA : firstAcceptedFromTape modL ofC false transcriptSqueezeMaxAttempts
            (aGood :: List.replicate (k - m - 1) aGood) =
            some (ofC (bytesTo255BitLimbs4 dGood.toByteArray), List.replicate (k - m - 1) aGood) := by
          dsimp only [transcriptSqueezeMaxAttempts]
          unfold firstAcceptedFromTape
          rw [ite_eq_left hAcc]
        rw [hFA]
        have hSub : k - m - 1 = k - (m + 1) := by omega
        rw [hSub]
  have hDisj := hEx tGood (by simp [tGood]) (fun j hj => Or.inl (hNone j hj))
  rcases hDisj with hP | hQ | hPF
  · have hPos : 62 * transcriptSqueezeMaxAttempts = (62 * transcriptSqueezeMaxAttempts - 1) + 1 := by
      decide
    have hFA : firstAcceptedFromTape Pasta.pLimbs pallasOfCanonicalLimbs4 true transcriptSqueezeMaxAttempts tGood =
        some (pallasOfCanonicalLimbs4 (bytesTo255BitLimbs4 dGood.toByteArray),
          List.replicate (62 * transcriptSqueezeMaxAttempts - 1) aGood) := by
      dsimp only [tGood]
      rw [hPos, List.replicate_succ]
      dsimp only [transcriptSqueezeMaxAttempts]
      unfold firstAcceptedFromTape
      rw [ite_eq_left hAccP]
    rw [hFA] at hP; cases hP
  · rcases hGoodSeq Pasta.qLimbs vestaOfCanonicalLimbs4 hAccQ sX1 (62 * transcriptSqueezeMaxAttempts)
      (by dsimp only [transcriptSqueezeMaxAttempts]; omega) with ⟨xs, hxs⟩
    rw [show tGood = List.replicate (62 * transcriptSqueezeMaxAttempts) aGood from rfl, hxs] at hQ
    cases hQ
  · rcases hGoodSeq Pasta.pLimbs pallasOfCanonicalLimbs4 hAccPF sX2 (62 * transcriptSqueezeMaxAttempts)
      (by dsimp only [transcriptSqueezeMaxAttempts]; omega) with ⟨xs, hxs⟩
    rw [show tGood = List.replicate (62 * transcriptSqueezeMaxAttempts) aGood from rfl, hxs] at hPF
    cases hPF

lemma squeezeWith_decode_or_exhaust {F γ : Type}
    (modLimbs : Limbs4) (ofCanonical : Limbs4 → F) (fallback : F) (nonZero : Bool)
    (hMono : ∀ d, digestAccepted Pasta.pLimbs true d = true → digestAccepted modLimbs nonZero d = true)
    (sX1 sX2 : Nat)
    (oa : OracleComp NovaROSpec γ) (N_max : Nat) (tape : List NovaROAns)
    (hLen : tape.length = N_max) (hNotPre : ¬ badPreimage oa N_max tape)
    (tr : ROTranscript) (label : String)
    (log₀ : Array NovaROSpec.Domain) {st₀ st₁ stV : DetROState NovaROSpec.Domain NovaROAns NovaROSpec}
    {log₁ logV : Array NovaROSpec.Domain} {x : F} {tr' : ROTranscript}
    (hStV : stV = (runDetState projNovaROAns tape oa (∅, fun _ => none, #[])).2)
    (hStVSz : stV.2.2.size ≤ N_max)
    (hInv : TapeInv projNovaROAns tape st₀)
    (hAllSome : ∀ q ∈ logV.toList, ∃ b, stV.2.1 q = some b)
    (hRun : ((simulateQ (detLogShaImpl projNovaROAns tape)
      (ROTranscript.squeezeWith modLimbs ofCanonical fallback nonZero tr label)).run log₀).run st₀ =
      (((x, tr'), log₁), st₁))
    (hExt : DetTraceExtends projNovaROAns tape st₁ stV log₁ logV) :
    (∃ b < stV.2.2.size, ExhaustedAt sX1 sX2 stV (stV.2.2.toList[b]?.getD default).1) ∨
    (∃ rb < stV.2.2.size,
      decodeSqueeze modLimbs ofCanonical fallback nonZero
        (logV.toList.filterMap stV.2.1) stV.2.2.toList log₀.size = some (rb, x, log₁.size) ∧
      stV.2.1 (Sum.inl (tr.buf ++ encodeFramedHeaderBytes transcriptTagRatchet label)) = some rb ∧
      tr' = ⟨transcriptRatchetDomainTag.toUTF8 ++ (stV.2.2.toList[rb]?.getD default).1.toByteArray⟩) := by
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
      have hRatExt : DetTraceExtends projNovaROAns tape st₀ stR log₀ logR := by
        have h := (detLogShaImpl_extends projNovaROAns tape (tr.ratchet label) log₀ hInv).1
        change DetTraceExtends projNovaROAns tape st₀
          (((simulateQ (detLogShaImpl projNovaROAns tape) (tr.ratchet label)).run log₀).run st₀).2
          log₀
          (((simulateQ (detLogShaImpl projNovaROAns tape) (tr.ratchet label)).run log₀).run st₀).1.2 at h
        rw [hR] at h; exact h
      have hInvR : TapeInv projNovaROAns tape stR := hRatExt.2.1
      have hSampExt : DetTraceExtends projNovaROAns tape stR st₁ logR log₁ := by
        have h := (detLogShaImpl_extends projNovaROAns tape
          (romSampleFromBase modLimbs ofCanonical fallback nonZero transcriptExpandDomainTag seed 0
            transcriptSqueezeMaxAttempts) logR hInvR).1
        change DetTraceExtends projNovaROAns tape stR
          (((simulateQ (detLogShaImpl projNovaROAns tape)
            (romSampleFromBase modLimbs ofCanonical fallback nonZero transcriptExpandDomainTag seed 0
              transcriptSqueezeMaxAttempts)).run logR).run stR).2
          logR
          (((simulateQ (detLogShaImpl projNovaROAns tape)
            (romSampleFromBase modLimbs ofCanonical fallback nonZero transcriptExpandDomainTag seed 0
              transcriptSqueezeMaxAttempts)).run logR).run stR).1.2 at h
        rw [hS] at h; exact h
      have hExtRV : DetTraceExtends projNovaROAns tape stR stV logR logV :=
        detTraceExtends_trans hSampExt hExt
      obtain ⟨hLogR, rb, hrbLt, _, hSlotR, hqR, hArrR, hSeedEq, hTrR⟩ :=
        detLogShaImpl_ratchet tape tr label log₀ hInv hAllSome hR hExtRV
      have hAnsRb : (stV.2.2.toList[rb]?.getD default).1 = (tape[rb]?.getD default).1 := by
        have hA : stV.2.2.toList[rb]? = some (tape[rb]?.getD default) := by simpa using hArrR
        rw [hA]; rfl
      have hSeedTape : seed = (tape[rb]?.getD default).1 := by
        rw [hSeedEq, hAnsRb]
      by_cases hDec : (decodeSampleFromBase modLimbs ofCanonical nonZero rb
          (logV.toList.filterMap stV.2.1) stV.2.2.toList logR.size transcriptSqueezeMaxAttempts).isSome
      · right
        rcases Option.isSome_iff_exists.mp hDec with ⟨⟨val, pos'⟩, hDecEq⟩
        have hSpec := decodeSampleFromBase_spec modLimbs ofCanonical fallback nonZero rb
          transcriptExpandDomainTag seed tape hAllSome transcriptSqueezeMaxAttempts 0 logR stR
          hInvR hS hExt hDecEq
        refine ⟨rb, hrbLt, ?_, hqR, ?_⟩
        · unfold decodeSqueeze
          rw [hSlotR, Option.bind_eq_bind, Option.bind_some, show log₀.size + 1 = logR.size by rw [hLogR, Array.size_push],
            hDecEq, hSpec.1, hSpec.2.1]; rfl
        · rw [hTrR, hSeedEq]
      · left
        have hDecNone : decodeSampleFromBase modLimbs ofCanonical nonZero rb
            (logV.toList.filterMap stV.2.1) stV.2.2.toList logR.size transcriptSqueezeMaxAttempts = none :=
          Option.not_isSome_iff_eq_none.mp hDec
        refine ⟨rb, hrbLt, ?_⟩
        intro t htLen htAg
        have hMA : transcriptSqueezeMaxAttempts = 1024 := rfl
        have hSzEq : stV.2.2.toList.length = stV.2.2.size := Array.length_toList
        have hAg1 : ∀ j (hj : j < transcriptSqueezeMaxAttempts),
            let q : NovaROSpec.Domain := Sum.inl (encodeExpandQueryBytes transcriptExpandDomainTag seed (0 + UInt64.ofNat j))
            stV.1 q = none ∨ stV.1 q = some (t[j]'(by omega)).1 := by
          intro j hj
          have h0 : (0 : UInt64) + UInt64.ofNat j = UInt64.ofNat j := UInt64.zero_add _
          dsimp only
          rw [h0, hSeedEq]
          exact htAg j (by omega)
        have hEq := romSampleFromBase_eq_firstAccepted modLimbs ofCanonical fallback nonZero seed tape hAllSome
          transcriptSqueezeMaxAttempts 0 t (by omega) hAg1
          logR stR hInvR hS hExt
        cases hFA : firstAcceptedFromTape modLimbs ofCanonical nonZero transcriptSqueezeMaxAttempts t with
        | some p =>
            rw [hFA] at hEq
            have hMin : ∀ j < log₁.size - logR.size, ∀ b,
                stV.2.1 (Sum.inl (encodeExpandQueryBytes transcriptExpandDomainTag seed (0 + UInt64.ofNat j))) = some b →
                rb < b := by
              intro j _ b hb
              rw [hStV] at hb
              exact detStepROTape_birth_gt_of_not_badPreimage oa N_max tape hLen hNotPre
                ⟨rb, by omega⟩ (by rw [← hSeedTape]; exact parentDigestOfQuery_expand seed _) hb
            have hSome := hEq.2.2.2.2 rb hMin
            rw [hDecNone] at hSome; cases hSome
        | none =>
            exact Or.inl (firstAcceptedFromTape_none_mono Pasta.pLimbs modLimbs
              pallasOfCanonicalLimbs4 ofCanonical true nonZero hMono transcriptSqueezeMaxAttempts t hFA)

lemma squeezeArrayWith_decode_or_exhaust {F γ : Type}
    (modLimbs : Limbs4) (ofCanonical : Limbs4 → F) (fallback : F)
    (sX1 sX2 n : Nat) (hn : n ≤ 62)
    (hBranch : (modLimbs = Pasta.qLimbs ∧ n = sX1) ∨ (modLimbs = Pasta.pLimbs ∧ n = sX2))
    (oa : OracleComp NovaROSpec γ) (N_max : Nat) (tape : List NovaROAns)
    (hLen : tape.length = N_max) (hNotPre : ¬ badPreimage oa N_max tape)
    (tr : ROTranscript) (label : String)
    (log₀ : Array NovaROSpec.Domain) {st₀ st₁ stV : DetROState NovaROSpec.Domain NovaROAns NovaROSpec}
    {log₁ logV : Array NovaROSpec.Domain} {xs : Array F} {tr' : ROTranscript}
    (hStV : stV = (runDetState projNovaROAns tape oa (∅, fun _ => none, #[])).2)
    (hStVSz : stV.2.2.size ≤ N_max)
    (hInv : TapeInv projNovaROAns tape st₀)
    (hAllSome : ∀ q ∈ logV.toList, ∃ b, stV.2.1 q = some b)
    (hRun : ((simulateQ (detLogShaImpl projNovaROAns tape)
      (ROTranscript.squeezeArrayWith modLimbs ofCanonical fallback tr label n)).run log₀).run st₀ =
      (((xs, tr'), log₁), st₁))
    (hExt : DetTraceExtends projNovaROAns tape st₁ stV log₁ logV) :
    (∃ b < stV.2.2.size, ExhaustedAt sX1 sX2 stV (stV.2.2.toList[b]?.getD default).1) ∨
    (∃ rb < stV.2.2.size,
      decodeSqueezeArray modLimbs ofCanonical fallback
        (logV.toList.filterMap stV.2.1) stV.2.2.toList log₀.size n = some (rb, xs, log₁.size) ∧
      stV.2.1 (Sum.inl (tr.buf ++ encodeFramedHeaderBytes transcriptTagRatchet label)) = some rb ∧
      tr' = ⟨transcriptRatchetDomainTag.toUTF8 ++ (stV.2.2.toList[rb]?.getD default).1.toByteArray⟩) := by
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
      have hRatExt : DetTraceExtends projNovaROAns tape st₀ stR log₀ logR := by
        have h := (detLogShaImpl_extends projNovaROAns tape (tr.ratchet label) log₀ hInv).1
        change DetTraceExtends projNovaROAns tape st₀
          (((simulateQ (detLogShaImpl projNovaROAns tape) (tr.ratchet label)).run log₀).run st₀).2
          log₀
          (((simulateQ (detLogShaImpl projNovaROAns tape) (tr.ratchet label)).run log₀).run st₀).1.2 at h
        rw [hR] at h; exact h
      have hInvR : TapeInv projNovaROAns tape stR := hRatExt.2.1
      have hSampExt : DetTraceExtends projNovaROAns tape stR st₁ logR log₁ := by
        have h := (detLogShaImpl_extends projNovaROAns tape
          (romSampleArrayFromBase modLimbs ofCanonical fallback transcriptExpandDomainTag seed 0 n) logR hInvR).1
        change DetTraceExtends projNovaROAns tape stR
          (((simulateQ (detLogShaImpl projNovaROAns tape)
            (romSampleArrayFromBase modLimbs ofCanonical fallback transcriptExpandDomainTag seed 0 n)).run logR).run stR).2
          logR
          (((simulateQ (detLogShaImpl projNovaROAns tape)
            (romSampleArrayFromBase modLimbs ofCanonical fallback transcriptExpandDomainTag seed 0 n)).run logR).run stR).1.2 at h
        rw [hS] at h; exact h
      have hExtRV : DetTraceExtends projNovaROAns tape stR stV logR logV :=
        detTraceExtends_trans hSampExt hExt
      obtain ⟨hLogR, rb, hrbLt, _, hSlotR, hqR, hArrR, hSeedEq, hTrR⟩ :=
        detLogShaImpl_ratchet tape tr label log₀ hInv hAllSome hR hExtRV
      have hAnsRb : (stV.2.2.toList[rb]?.getD default).1 = (tape[rb]?.getD default).1 := by
        have hA : stV.2.2.toList[rb]? = some (tape[rb]?.getD default) := by simpa using hArrR
        rw [hA]; rfl
      have hSeedTape : seed = (tape[rb]?.getD default).1 := by rw [hSeedEq, hAnsRb]
      by_cases hDec : (decodeSampleArrayFromBase modLimbs ofCanonical rb
          (logV.toList.filterMap stV.2.1) stV.2.2.toList logR.size n).isSome
      · right
        rcases Option.isSome_iff_exists.mp hDec with ⟨⟨vals, pos'⟩, hDecEq⟩
        have hSpec := decodeSampleArrayFromBase_spec modLimbs ofCanonical fallback rb
          transcriptExpandDomainTag seed tape hAllSome n 0 logR stR hInvR hS hExt hDecEq
        refine ⟨rb, hrbLt, ?_, hqR, ?_⟩
        · unfold decodeSqueezeArray
          rw [hSlotR, Option.bind_eq_bind, Option.bind_some, show log₀.size + 1 = logR.size by rw [hLogR, Array.size_push],
            hDecEq, hSpec.1, hSpec.2.1]; rfl
        · rw [hTrR, hSeedEq]
      · left
        have hDecNone : decodeSampleArrayFromBase modLimbs ofCanonical rb
            (logV.toList.filterMap stV.2.1) stV.2.2.toList logR.size n = none :=
          Option.not_isSome_iff_eq_none.mp hDec
        refine ⟨rb, hrbLt, ?_⟩
        intro t htLen htAg
        have hMulLe : n * transcriptSqueezeMaxAttempts ≤ 62 * transcriptSqueezeMaxAttempts :=
          Nat.mul_le_mul_right _ hn
        have hAg1 : ∀ j (hj : j < n * transcriptSqueezeMaxAttempts),
            let q : NovaROSpec.Domain := Sum.inl (encodeExpandQueryBytes transcriptExpandDomainTag seed (0 + UInt64.ofNat j))
            stV.1 q = none ∨ stV.1 q = some (t[j]'(by omega)).1 := by
          intro j hj
          have h0 : (0 : UInt64) + UInt64.ofNat j = UInt64.ofNat j := UInt64.zero_add _
          dsimp only
          rw [h0, hSeedEq]
          exact htAg j (by omega)
        have hEq := romSampleArrayFromBase_eq_sampleSeqArray modLimbs ofCanonical fallback seed tape hAllSome
          n 0 t (by omega) hAg1 logR stR hInvR hS hExt
        have hSeqNone : sampleSeqArrayFromTape modLimbs ofCanonical transcriptSqueezeMaxAttempts n t = none := by
          cases hFA : sampleSeqArrayFromTape modLimbs ofCanonical transcriptSqueezeMaxAttempts n t with
          | none => rfl
          | some p =>
              rw [hFA] at hEq
              have hMin : ∀ j < log₁.size - logR.size, ∀ b,
                  stV.2.1 (Sum.inl (encodeExpandQueryBytes transcriptExpandDomainTag seed (0 + UInt64.ofNat j))) = some b →
                  rb < b := by
                intro j _ b hb
                have hSzEq : stV.2.2.toList.length = stV.2.2.size := Array.length_toList
                rw [hStV] at hb
                exact detStepROTape_birth_gt_of_not_badPreimage oa N_max tape hLen hNotPre
                  ⟨rb, by omega⟩ (by rw [← hSeedTape]; exact parentDigestOfQuery_expand seed _) hb
              have hSome := hEq.2.2.2.2 rb hMin
              rw [hDecNone] at hSome; cases hSome
        have hSeqNoneAny : ∀ {G : Type} (ofG : Limbs4 → G),
            sampleSeqArrayFromTape modLimbs ofG transcriptSqueezeMaxAttempts n t = none := by
          intro G ofG
          have hMap : ∀ (m : Nat) (l : List NovaROAns),
              (sampleSeqArrayFromTape modLimbs ofG transcriptSqueezeMaxAttempts m l).isNone =
              (sampleSeqArrayFromTape modLimbs ofCanonical transcriptSqueezeMaxAttempts m l).isNone ∧
              ∀ xs1 r1 xs2 r2,
                sampleSeqArrayFromTape modLimbs ofG transcriptSqueezeMaxAttempts m l = some (xs1, r1) →
                sampleSeqArrayFromTape modLimbs ofCanonical transcriptSqueezeMaxAttempts m l = some (xs2, r2) →
                r1 = r2 := by
            have hFAis : ∀ (rem : Nat) (l : List NovaROAns),
                (firstAcceptedFromTape modLimbs ofG false rem l).isNone =
                (firstAcceptedFromTape modLimbs ofCanonical false rem l).isNone ∧
                ∀ x1 r1 x2 r2,
                  firstAcceptedFromTape modLimbs ofG false rem l = some (x1, r1) →
                  firstAcceptedFromTape modLimbs ofCanonical false rem l = some (x2, r2) →
                  r1 = r2 := by
              intro rem
              induction rem with
              | zero => intro l; exact ⟨rfl, fun _ _ _ _ h _ => by cases h⟩
              | succ r ihr =>
                  intro l
                  cases l with
                  | nil => exact ⟨rfl, fun _ _ _ _ h _ => by cases h⟩
                  | cons a rest =>
                      simp only [firstAcceptedFromTape]
                      by_cases hA : digestAccepted modLimbs false a.1 = true
                      · simp only [hA, ↓reduceIte]
                        refine ⟨rfl, fun _ _ _ _ h1 h2 => ?_⟩
                        injection h1 with p1; injection p1 with _ r1
                        injection h2 with p2; injection p2 with _ r2
                        exact r1.symm.trans r2
                      · simp only [hA]
                        exact ihr rest
            intro m
            induction m with
            | zero =>
                intro l
                refine ⟨rfl, fun _ _ _ _ h1 h2 => ?_⟩
                simp only [sampleSeqArrayFromTape, Option.some.injEq, Prod.mk.injEq] at h1 h2
                exact h1.2.symm.trans h2.2
            | succ m ihm =>
                intro l
                have ih := ihm l
                unfold sampleSeqArrayFromTape
                cases hG1 : sampleSeqArrayFromTape modLimbs ofG transcriptSqueezeMaxAttempts m l with
                | none =>
                    have hC1 : sampleSeqArrayFromTape modLimbs ofCanonical transcriptSqueezeMaxAttempts m l = none := by
                      have := ih.1; rw [hG1] at this; exact Option.isNone_iff_eq_none.mp this.symm
                    simp [hC1]
                | some pG =>
                    rcases pG with ⟨xsG, rG⟩
                    cases hC1 : sampleSeqArrayFromTape modLimbs ofCanonical transcriptSqueezeMaxAttempts m l with
                    | none =>
                        have := ih.1; rw [hG1, hC1] at this; simp at this
                    | some pC =>
                        rcases pC with ⟨xsC, rC⟩
                        have hrEq : rG = rC := ih.2 xsG rG xsC rC hG1 hC1
                        subst hrEq
                        have hF := hFAis transcriptSqueezeMaxAttempts rG
                        dsimp only [Bind.bind, Option.bind]
                        cases hFG : firstAcceptedFromTape modLimbs ofG false transcriptSqueezeMaxAttempts rG with
                        | none =>
                            have hFC : firstAcceptedFromTape modLimbs ofCanonical false transcriptSqueezeMaxAttempts rG = none := by
                              have := hF.1; rw [hFG] at this; exact Option.isNone_iff_eq_none.mp this.symm
                            simp [hFC]
                        | some qG =>
                            rcases qG with ⟨xG, r2G⟩
                            cases hFC : firstAcceptedFromTape modLimbs ofCanonical false transcriptSqueezeMaxAttempts rG with
                            | none =>
                                have := hF.1; rw [hFG, hFC] at this; simp at this
                            | some qC =>
                                rcases qC with ⟨xC, r2C⟩
                                refine ⟨rfl, fun _ _ _ _ e1 e2 => ?_⟩
                                injection e1 with p1; injection p1 with _ e1'
                                injection e2 with p2; injection p2 with _ e2'
                                rw [← e1', ← e2']
                                exact hF.2 xG r2G xC r2C hFG hFC
          have h1 := (hMap n t).1
          rw [hSeqNone] at h1
          exact Option.isNone_iff_eq_none.mp h1
        rcases hBranch with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact Or.inr (Or.inl (hSeqNoneAny vestaOfCanonicalLimbs4))
        · exact Or.inr (Or.inr (hSeqNoneAny pallasOfCanonicalLimbs4))

/-- Transcript buffer invariant: `tr.buf` begins with `transcriptRatchetDomainTag ++ seed(prev)`. -/
def TrHasRatchetParent (stV : DetROState NovaROSpec.Domain NovaROAns NovaROSpec)
    (prev : Nat) (tr : ROTranscript) : Prop :=
  prev < stV.2.2.size ∧
  ∃ rest : ByteArray,
    tr.buf = transcriptRatchetDomainTag.toUTF8 ++ (stV.2.2.toList[prev]?.getD default).1.toByteArray ++ rest

lemma trHasRatchetParent_self (stV : DetROState NovaROSpec.Domain NovaROAns NovaROSpec)
    (b : Nat) (hb : b < stV.2.2.size) :
    TrHasRatchetParent stV b ⟨transcriptRatchetDomainTag.toUTF8 ++ (stV.2.2.toList[b]?.getD default).1.toByteArray⟩ :=
  ⟨hb, ByteArray.empty, by simp⟩

lemma trHasRatchetParent_append (stV : DetROState NovaROSpec.Domain NovaROAns NovaROSpec)
    (prev : Nat) (tr : ROTranscript) (extra : ByteArray)
    (h : TrHasRatchetParent stV prev tr) :
    TrHasRatchetParent stV prev ⟨tr.buf ++ extra⟩ := by
  rcases h with ⟨hLt, rest, hBuf⟩
  exact ⟨hLt, rest ++ extra, by rw [hBuf, ByteArray.append_assoc]⟩

lemma trOps_absorb_preserves_parent {Scalar Affine : Type} (trOps : ROTranscriptOps Scalar Affine)
    (hAbsS : ∀ tr l x, ∃ ext, (trOps.absorbScalar tr l x).buf = tr.buf ++ ext)
    (hAbsSA : ∀ tr l xs, ∃ ext, (trOps.absorbScalarArray tr l xs).buf = tr.buf ++ ext)
    (hAbsP : ∀ tr l p, ∃ ext, (trOps.absorbPoint tr l p).buf = tr.buf ++ ext)
    (stV : DetROState NovaROSpec.Domain NovaROAns NovaROSpec) (prev : Nat) :
    (∀ tr l x, TrHasRatchetParent stV prev tr → TrHasRatchetParent stV prev (trOps.absorbScalar tr l x)) ∧
    (∀ tr l xs, TrHasRatchetParent stV prev tr → TrHasRatchetParent stV prev (trOps.absorbScalarArray tr l xs)) ∧
    (∀ tr l p, TrHasRatchetParent stV prev tr → TrHasRatchetParent stV prev (trOps.absorbPoint tr l p)) := by
  refine ⟨fun tr l x h => ?_, fun tr l xs h => ?_, fun tr l p h => ?_⟩
  · rcases hAbsS tr l x with ⟨ext, he⟩
    have := trHasRatchetParent_append stV prev tr ext h
    rwa [← he] at this
  · rcases hAbsSA tr l xs with ⟨ext, he⟩
    have := trHasRatchetParent_append stV prev tr ext h
    rwa [← he] at this
  · rcases hAbsP tr l p with ⟨ext, he⟩
    have := trHasRatchetParent_append stV prev tr ext h
    rwa [← he] at this

lemma birth_gt_of_trHasRatchetParent {γ : Type}
    (oa : OracleComp NovaROSpec γ) (N_max : Nat) (tape : List NovaROAns)
    (hLen : tape.length = N_max) (hNotPre : ¬ badPreimage oa N_max tape)
    {stV : DetROState NovaROSpec.Domain NovaROAns NovaROSpec}
    (hStV : stV = (runDetState projNovaROAns tape oa (∅, fun _ => none, #[])).2)
    (hStVSz : stV.2.2.size ≤ N_max)
    (hInvV : TapeInv projNovaROAns tape stV)
    {prev rb : Nat} {tr : ROTranscript} {label : String}
    (hPar : TrHasRatchetParent stV prev tr)
    (hq : stV.2.1 (Sum.inl (tr.buf ++ encodeFramedHeaderBytes transcriptTagRatchet label)) = some rb) :
    prev < rb := by
  rcases hPar with ⟨hPrevLt, rest, hBuf⟩
  rw [hBuf, ByteArray.append_assoc] at hq
  have hInvEq : (stV.2.2.toList[prev]?.getD default).1 = (tape[prev]?.getD default).1 := by
    have h1 := hInvV.2.2.1 prev hPrevLt
    have h2 : stV.2.2.toList[prev]? = some (tape[prev]?.getD default) := by simpa using h1
    rw [h2]; rfl
  rw [hInvEq] at hq
  rw [hStV] at hq
  exact detStepROTape_birth_gt_of_not_badPreimage oa N_max tape hLen hNotPre
    ⟨prev, by omega⟩ (parentDigestOfQuery_ratchet _ _) hq

lemma listStrictChain_append {l₁ l₂ : List Nat} {a b : Nat}
    (h1 : listStrictChain (l₁ ++ [a]) = true) (hab : a < b)
    (h2 : listStrictChain (b :: l₂) = true) :
    listStrictChain ((l₁ ++ [a]) ++ (b :: l₂)) = true := by
  induction l₁ with
  | nil =>
      simp only [List.nil_append, List.cons_append, listStrictChain, Bool.and_eq_true, decide_eq_true_eq]
      exact ⟨hab, h2⟩
  | cons x rest ih =>
      cases rest with
      | nil =>
          simp only [List.cons_append, List.nil_append, listStrictChain, Bool.and_eq_true, decide_eq_true_eq] at h1 ⊢
          exact ⟨h1.1, hab, h2⟩
      | cons y rest' =>
          simp only [List.cons_append, listStrictChain, Bool.and_eq_true, decide_eq_true_eq] at h1 ⊢
          exact ⟨h1.1, ih h1.2⟩

lemma listStrictChain_cons_of_lt {a : Nat} {l : List Nat}
    (hl : listStrictChain l = true)
    (hHead : ∀ b, l.head? = some b → a < b) :
    listStrictChain (a :: l) = true := by
  cases l with
  | nil => rfl
  | cons b rest =>
      simp only [listStrictChain, Bool.and_eq_true, decide_eq_true_eq]
      exact ⟨hHead b rfl, hl⟩

lemma romVerifySumcheckRounds_decode_or_exhaust {F Affine P γ : Type}
    (modLimbs : Limbs4) (ofCanonical : Limbs4 → F) (zeroF : F)
    (hMono : ∀ d, digestAccepted Pasta.pLimbs true d = true → digestAccepted modLimbs false d = true)
    (trOps : ROTranscriptOps F Affine)
    (hSqEq : trOps.squeeze = ROTranscript.squeezeWith modLimbs ofCanonical zeroF false)
    (hAbsSA : ∀ tr l xs, ∃ ext, (trOps.absorbScalarArray tr l xs).buf = tr.buf ++ ext)
    (encodePoly : P → Array F) (evalPoly : P → F → F → F) (label : String)
    (sX1 sX2 : Nat)
    (oa : OracleComp NovaROSpec γ) (N_max : Nat) (tape : List NovaROAns)
    (hLen : tape.length = N_max) (hNotPre : ¬ badPreimage oa N_max tape)
    {stV : DetROState NovaROSpec.Domain NovaROAns NovaROSpec} {logV : Array NovaROSpec.Domain}
    (hStV : stV = (runDetState projNovaROAns tape oa (∅, fun _ => none, #[])).2)
    (hStVSz : stV.2.2.size ≤ N_max) (hInvV : TapeInv projNovaROAns tape stV)
    (hAllSome : ∀ q ∈ logV.toList, ∃ b, stV.2.1 q = some b)
    (polys : Array P) :
    ∀ (m j : Nat) (_hm : polys.size - j = m) (claim : F) (rs : Array F) (tr : ROTranscript)
      (prevSlot : Nat) (_hPar : TrHasRatchetParent stV prevSlot tr)
      (log₀ : Array NovaROSpec.Domain) (st₀ : DetROState NovaROSpec.Domain NovaROAns NovaROSpec)
      {rsEnd : Array F} {claimEnd : F} {trEnd : ROTranscript}
      {logEnd : Array NovaROSpec.Domain} {stEnd : DetROState NovaROSpec.Domain NovaROAns NovaROSpec},
      TapeInv projNovaROAns tape st₀ →
      ((simulateQ (detLogShaImpl projNovaROAns tape)
        (romVerifySumcheckRounds trOps encodePoly evalPoly label polys j claim rs tr)).run log₀).run st₀ =
        (((rsEnd, claimEnd, trEnd), logEnd), stEnd) →
      DetTraceExtends projNovaROAns tape stEnd stV logEnd logV →
      (∃ b < stV.2.2.size, ExhaustedAt sX1 sX2 stV (stV.2.2.toList[b]?.getD default).1) ∨
      (∃ bs xs lastSlot,
        decodeSqueezeList modLimbs ofCanonical zeroF false
          (logV.toList.filterMap stV.2.1) stV.2.2.toList log₀.size m = some (bs, xs, logEnd.size) ∧
        bs.length = m ∧ xs.size = m ∧ rsEnd = rs ++ xs ∧
        listStrictChain (prevSlot :: bs) = true ∧
        lastSlot = (bs.getLast?.getD prevSlot) ∧
        TrHasRatchetParent stV lastSlot trEnd)
  | 0, j, hm, claim, rs, tr, prevSlot, hPar, log₀, st₀, rsEnd, claimEnd, trEnd, logEnd, stEnd, _, hRun, _ => by
      unfold romVerifySumcheckRounds at hRun
      rw [dite_eq_right (by omega)] at hRun
      simp only [simulateQ_pure, StateT.run_pure] at hRun
      rcases hRun with ⟨⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl⟩, rfl⟩
      right
      exact ⟨[], #[], prevSlot, rfl, rfl, rfl, by simp, rfl, rfl, hPar⟩
  | m + 1, j, hm, claim, rs, tr, prevSlot, hPar, log₀, st₀, rsEnd, claimEnd, trEnd, logEnd, stEnd, hInv0, hRun, hExt => by
      have hj : j < polys.size := by omega
      unfold romVerifySumcheckRounds at hRun
      rw [dite_eq_left hj, detLogShaImpl_bind] at hRun
      set tr1 := trOps.absorbScalarArray tr (Sumcheck.roundLabel label j) (encodePoly polys[j])
      cases hStep : ((simulateQ (detLogShaImpl projNovaROAns tape)
          (trOps.squeeze tr1 (Sumcheck.roundLabel label j))).run log₀).run st₀ with
      | mk r1 st1 =>
        rcases r1 with ⟨⟨rj, tr2⟩, log1⟩
        rw [hStep] at hRun; dsimp only at hRun
        have hStepExt : DetTraceExtends projNovaROAns tape st₀ st1 log₀ log1 := by
          have h := (detLogShaImpl_extends projNovaROAns tape (trOps.squeeze tr1 (Sumcheck.roundLabel label j)) log₀ hInv0).1
          change DetTraceExtends projNovaROAns tape st₀
            (((simulateQ (detLogShaImpl projNovaROAns tape) (trOps.squeeze tr1 (Sumcheck.roundLabel label j))).run log₀).run st₀).2
            log₀
            (((simulateQ (detLogShaImpl projNovaROAns tape) (trOps.squeeze tr1 (Sumcheck.roundLabel label j))).run log₀).run st₀).1.2 at h
          rw [hStep] at h; exact h
        have hInv1 : TapeInv projNovaROAns tape st1 := hStepExt.2.1
        have hRemExt : DetTraceExtends projNovaROAns tape st1 stEnd log1 logEnd := by
          have h := (detLogShaImpl_extends projNovaROAns tape
            (romVerifySumcheckRounds trOps encodePoly evalPoly label polys (j + 1)
              (evalPoly polys[j] claim rj) (rs.push rj) tr2) log1 hInv1).1
          change DetTraceExtends projNovaROAns tape st1
            (((simulateQ (detLogShaImpl projNovaROAns tape)
              (romVerifySumcheckRounds trOps encodePoly evalPoly label polys (j + 1)
                (evalPoly polys[j] claim rj) (rs.push rj) tr2)).run log1).run st1).2
            log1
            (((simulateQ (detLogShaImpl projNovaROAns tape)
              (romVerifySumcheckRounds trOps encodePoly evalPoly label polys (j + 1)
                (evalPoly polys[j] claim rj) (rs.push rj) tr2)).run log1).run st1).1.2 at h
          rw [hRun] at h; exact h
        have hExt1V : DetTraceExtends projNovaROAns tape st1 stV log1 logV :=
          detTraceExtends_trans hRemExt hExt
        rw [hSqEq] at hStep
        rcases squeezeWith_decode_or_exhaust modLimbs ofCanonical zeroF false hMono sX1 sX2
            oa N_max tape hLen hNotPre tr1 (Sumcheck.roundLabel label j) log₀ hStV hStVSz
            hInv0 hAllSome hStep hExt1V with hEx | ⟨rb, hrbLt, hDec1, hq1, hTr2⟩
        · exact Or.inl hEx
        · have hPar1 : TrHasRatchetParent stV prevSlot tr1 := by
            rcases hAbsSA tr (Sumcheck.roundLabel label j) (encodePoly polys[j]) with ⟨ext, he⟩
            have := trHasRatchetParent_append stV prevSlot tr ext hPar
            rwa [← he] at this
          have hPrevLtRb : prevSlot < rb :=
            birth_gt_of_trHasRatchetParent oa N_max tape hLen hNotPre hStV hStVSz hInvV hPar1 hq1
          have hPar2 : TrHasRatchetParent stV rb tr2 := hTr2 ▸ trHasRatchetParent_self stV rb hrbLt
          rcases romVerifySumcheckRounds_decode_or_exhaust modLimbs ofCanonical zeroF hMono trOps hSqEq hAbsSA
              encodePoly evalPoly label sX1 sX2 oa N_max tape hLen hNotPre hStV hStVSz hInvV hAllSome polys
              m (j + 1) (by omega) (evalPoly polys[j] claim rj) (rs.push rj) tr2 rb hPar2 log1 st1
              hInv1 hRun hExt with hEx | ⟨bsR, xsR, lastSlot, hDecR, hbsLen, hxsSz, hrsEnd, hChainR, hLast, hParEnd⟩
          · exact Or.inl hEx
          · right
            refine ⟨rb :: bsR, #[rj] ++ xsR, lastSlot, ?_, by simp [hbsLen], by simp [hxsSz]; omega, ?_, ?_, ?_, hParEnd⟩
            · exact (decodeSqueezeList_cons modLimbs ofCanonical zeroF false _ _ m log₀.size _ _ _).mpr
                ⟨rb, rj, log1.size, bsR, xsR, hDec1, hDecR, rfl, rfl⟩
            · rw [hrsEnd, Array.push_eq_append, Array.append_assoc]
            · exact listStrictChain_cons_of_lt hChainR (fun b hb => by cases hb; exact hPrevLtRb)
            · rw [hLast]; cases bsR with
              | nil => rfl
              | cons b bs' => rw [List.getLast?_eq_some_getLast (List.cons_ne_nil b bs')]; rfl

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
    DetTraceExtends projNovaROAns tape st₀ st₁ log₀ log₁ ∧
    ∀ q' ∈ log₁.toList.drop log₀.size,
      ∃ b < st₁.2.2.size, st₁.2.1 q' = some b ∧
        st₁.1.toFn q' = some (projNovaROAns q' (tape[b]?.getD default)) := by
  have h := detLogImpl_extends projNovaROAns tape comp log₀ hInv
  change DetTraceExtends projNovaROAns tape st₀
      (((simulateQ (detLogImpl projNovaROAns tape) comp).run log₀).run st₀).2 log₀
      (((simulateQ (detLogImpl projNovaROAns tape) comp).run log₀).run st₀).1.2 ∧
    ∀ q' ∈ (((simulateQ (detLogImpl projNovaROAns tape) comp).run log₀).run st₀).1.2.toList.drop log₀.size,
      ∃ b < (((simulateQ (detLogImpl projNovaROAns tape) comp).run log₀).run st₀).2.2.2.size,
        (((simulateQ (detLogImpl projNovaROAns tape) comp).run log₀).run st₀).2.2.1 q' = some b ∧
        (((simulateQ (detLogImpl projNovaROAns tape) comp).run log₀).run st₀).2.1.toFn q' =
          some (projNovaROAns q' (tape[b]?.getD default)) at h
  rw [hRun] at h; exact h

lemma romReplayIPARounds_decode_or_exhaust {Affine F γ : Type} [PrimeField F]
    (modLimbs : Limbs4) (ofCanonical : Limbs4 → F) (oneF : F)
    (hMono : ∀ d, digestAccepted Pasta.pLimbs true d = true → digestAccepted modLimbs true d = true)
    (trOps : ROTranscriptOps F Affine)
    (hSqNzEq : trOps.squeezeNonZero = ROTranscript.squeezeWith modLimbs ofCanonical oneF true)
    (hAbsP : ∀ tr l p, ∃ ext, (trOps.absorbPoint tr l p).buf = tr.buf ++ ext)
    (side : String) (sX1 sX2 : Nat)
    (oa : OracleComp NovaROSpec γ) (N_max : Nat) (tape : List NovaROAns)
    (hLen : tape.length = N_max) (hNotPre : ¬ badPreimage oa N_max tape)
    {stV : DetROState NovaROSpec.Domain NovaROAns NovaROSpec} {logV : Array NovaROSpec.Domain}
    (hStV : stV = (runDetState projNovaROAns tape oa (∅, fun _ => none, #[])).2)
    (hStVSz : stV.2.2.size ≤ N_max) (hInvV : TapeInv projNovaROAns tape stV)
    (hAllSome : ∀ q ∈ logV.toList, ∃ b, stV.2.1 q = some b)
    (ls rs : Array Affine) :
    ∀ (m j : Nat) (_hm : ls.size - j = m) (tr : ROTranscript) (us : Array F)
      (prevSlot : Nat) (_hPar : TrHasRatchetParent stV prevSlot tr)
      (log₀ : Array NovaROSpec.Domain) (st₀ : DetROState NovaROSpec.Domain NovaROAns NovaROSpec)
      {usEnd : Array F} {trEnd : ROTranscript}
      {logEnd : Array NovaROSpec.Domain} {stEnd : DetROState NovaROSpec.Domain NovaROAns NovaROSpec},
      TapeInv projNovaROAns tape st₀ →
      ((simulateQ (detLogShaImpl projNovaROAns tape)
        (romReplayIPARounds trOps side ls rs j tr us)).run log₀).run st₀ =
        ((Except.ok (usEnd, trEnd), logEnd), stEnd) →
      DetTraceExtends projNovaROAns tape stEnd stV logEnd logV →
      (∃ b < stV.2.2.size, ExhaustedAt sX1 sX2 stV (stV.2.2.toList[b]?.getD default).1) ∨
      (∃ bs xs lastSlot,
        decodeSqueezeList modLimbs ofCanonical oneF true
          (logV.toList.filterMap stV.2.1) stV.2.2.toList log₀.size m = some (bs, xs, logEnd.size) ∧
        bs.length = m ∧ xs.size = m ∧ usEnd = us ++ xs ∧
        (xs.all (· != 0) = true) ∧
        listStrictChain (prevSlot :: bs) = true ∧
        lastSlot = (bs.getLast?.getD prevSlot) ∧
        TrHasRatchetParent stV lastSlot trEnd)
  | 0, j, hm, tr, us, prevSlot, hPar, log₀, st₀, usEnd, trEnd, logEnd, stEnd, _, hRun, _ => by
      unfold romReplayIPARounds at hRun
      rw [dite_eq_right (by omega)] at hRun
      simp only [simulateQ_pure, StateT.run_pure] at hRun
      rcases hRun with ⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl⟩
      right
      exact ⟨[], #[], prevSlot, rfl, rfl, rfl, by simp, by simp, rfl, rfl, hPar⟩
  | m + 1, j, hm, tr, us, prevSlot, hPar, log₀, st₀, usEnd, trEnd, logEnd, stEnd, hInv0, hRun, hExt => by
      have hj : j < ls.size := by omega
      unfold romReplayIPARounds at hRun
      rw [dite_eq_left hj] at hRun
      by_cases hrj : j < rs.size
      · rw [dite_eq_left hrj, detLogShaImpl_bind] at hRun
        set tr1 := trOps.absorbPoint tr "ipa_L" ls[j]
        set tr2 := trOps.absorbPoint tr1 "ipa_R" rs[j]
        cases hStep : ((simulateQ (detLogShaImpl projNovaROAns tape)
            (trOps.squeezeNonZero tr2 "ipa_round")).run log₀).run st₀ with
        | mk r1 st1 =>
          rcases r1 with ⟨⟨uj, tr3⟩, log1⟩
          rw [hStep] at hRun; dsimp only at hRun
          by_cases huz : (uj == 0) = true
          · rw [ite_eq_left huz] at hRun
            exact (detLogShaImpl_freePure_err _ _ _ _ _ _ _ hRun).elim
          · rw [ite_eq_right huz] at hRun
            have hStepExt : DetTraceExtends projNovaROAns tape st₀ st1 log₀ log1 := by
              have h := (detLogShaImpl_extends projNovaROAns tape (trOps.squeezeNonZero tr2 "ipa_round") log₀ hInv0).1
              change DetTraceExtends projNovaROAns tape st₀
                (((simulateQ (detLogShaImpl projNovaROAns tape) (trOps.squeezeNonZero tr2 "ipa_round")).run log₀).run st₀).2
                log₀
                (((simulateQ (detLogShaImpl projNovaROAns tape) (trOps.squeezeNonZero tr2 "ipa_round")).run log₀).run st₀).1.2 at h
              rw [hStep] at h; exact h
            have hInv1 : TapeInv projNovaROAns tape st1 := hStepExt.2.1
            have hRemExt : DetTraceExtends projNovaROAns tape st1 stEnd log1 logEnd := by
              have h := (detLogShaImpl_extends projNovaROAns tape
                (romReplayIPARounds trOps side ls rs (j + 1) tr3 (us.push uj)) log1 hInv1).1
              change DetTraceExtends projNovaROAns tape st1
                (((simulateQ (detLogShaImpl projNovaROAns tape)
                  (romReplayIPARounds trOps side ls rs (j + 1) tr3 (us.push uj))).run log1).run st1).2
                log1
                (((simulateQ (detLogShaImpl projNovaROAns tape)
                  (romReplayIPARounds trOps side ls rs (j + 1) tr3 (us.push uj))).run log1).run st1).1.2 at h
              rw [hRun] at h; exact h
            have hExt1V : DetTraceExtends projNovaROAns tape st1 stV log1 logV :=
              detTraceExtends_trans hRemExt hExt
            rw [hSqNzEq] at hStep
            rcases squeezeWith_decode_or_exhaust modLimbs ofCanonical oneF true hMono sX1 sX2
                oa N_max tape hLen hNotPre tr2 "ipa_round" log₀ hStV hStVSz
                hInv0 hAllSome hStep hExt1V with hEx | ⟨rb, hrbLt, hDec1, hq1, hTr3⟩
            · exact Or.inl hEx
            · have hPar1 : TrHasRatchetParent stV prevSlot tr1 := by
                rcases hAbsP tr "ipa_L" ls[j] with ⟨ext, he⟩
                have := trHasRatchetParent_append stV prevSlot tr ext hPar; rwa [← he] at this
              have hPar2 : TrHasRatchetParent stV prevSlot tr2 := by
                rcases hAbsP tr1 "ipa_R" rs[j] with ⟨ext, he⟩
                have := trHasRatchetParent_append stV prevSlot tr1 ext hPar1; rwa [← he] at this
              have hPrevLtRb : prevSlot < rb :=
                birth_gt_of_trHasRatchetParent oa N_max tape hLen hNotPre hStV hStVSz hInvV hPar2 hq1
              have hPar3 : TrHasRatchetParent stV rb tr3 := hTr3 ▸ trHasRatchetParent_self stV rb hrbLt
              rcases romReplayIPARounds_decode_or_exhaust modLimbs ofCanonical oneF hMono trOps hSqNzEq hAbsP side
                  sX1 sX2 oa N_max tape hLen hNotPre hStV hStVSz hInvV hAllSome ls rs
                  m (j + 1) (by omega) tr3 (us.push uj) rb hPar3 log1 st1 hInv1 hRun hExt with
                  hEx | ⟨bsR, xsR, lastSlot, hDecR, hbsLen, hxsSz, husEnd, hAllNz, hChainR, hLast, hParEnd⟩
              · exact Or.inl hEx
              · right
                have hujNz : (uj != 0) = true := by
                  simp only [bne_iff_ne, ne_eq]
                  intro h0; apply huz; simp [h0]
                refine ⟨rb :: bsR, #[uj] ++ xsR, lastSlot, ?_, by simp [hbsLen], by simp [hxsSz]; omega, ?_, ?_, ?_, ?_, hParEnd⟩
                · exact (decodeSqueezeList_cons modLimbs ofCanonical oneF true _ _ m log₀.size _ _ _).mpr
                    ⟨rb, uj, log1.size, bsR, xsR, hDec1, hDecR, rfl, rfl⟩
                · rw [husEnd, Array.push_eq_append, Array.append_assoc]
                · rw [Array.all_append]; simp [hujNz, hAllNz]
                · exact listStrictChain_cons_of_lt hChainR (fun b hb => by cases hb; exact hPrevLtRb)
                · rw [hLast]; cases bsR with
                  | nil => rfl
                  | cons b bs' => rw [List.getLast?_eq_some_getLast (List.cons_ne_nil b bs')]; rfl
      · rw [dite_eq_right hrj] at hRun
        exact (detLogShaImpl_freePure_err _ _ _ _ _ _ _ hRun).elim

lemma romVerifySpartan_decode_or_exhaust {Affine Jacobian Scalar CK Inst γ : Type} [PrimeField Scalar]
    (modLimbs : Limbs4) (ofCanonical : Limbs4 → Scalar) (zeroF oneF : Scalar)
    (hMonoF : ∀ d, digestAccepted Pasta.pLimbs true d = true → digestAccepted modLimbs false d = true)
    (hMonoT : ∀ d, digestAccepted Pasta.pLimbs true d = true → digestAccepted modLimbs true d = true)
    (ops : SpartanOps Affine Jacobian Scalar CK Inst) (trOps : ROTranscriptOps Scalar Affine)
    (hSqEq : trOps.squeeze = ROTranscript.squeezeWith modLimbs ofCanonical zeroF false)
    (hSqNzEq : trOps.squeezeNonZero = ROTranscript.squeezeWith modLimbs ofCanonical oneF true)
    (hSqArrEq : trOps.squeezeArray = ROTranscript.squeezeArrayWith modLimbs ofCanonical zeroF)
    (hAbsS : ∀ tr l x, ∃ ext, (trOps.absorbScalar tr l x).buf = tr.buf ++ ext)
    (hAbsSA : ∀ tr l xs, ∃ ext, (trOps.absorbScalarArray tr l xs).buf = tr.buf ++ ext)
    (hAbsP : ∀ tr l p, ∃ ext, (trOps.absorbPoint tr l p).buf = tr.buf ++ ext)
    (side : String) (deriveU? : Option Affine) (ckH : CK → Affine)
    (commitChecked : CK → Array Scalar → Except String Jacobian)
    (shape : R1CSShape Scalar) (ck : CK) (U : Inst) (proof : RelaxedR1CSSNARK Affine Scalar)
    (sX1 sX2 : Nat) (hsXLe : shape.numRoundsX ≤ 62)
    (hBranch : (modLimbs = Pasta.qLimbs ∧ shape.numRoundsX = sX1) ∨ (modLimbs = Pasta.pLimbs ∧ shape.numRoundsX = sX2))
    (oa : OracleComp NovaROSpec γ) (N_max : Nat) (tape : List NovaROAns)
    (hLen : tape.length = N_max) (hNotPre : ¬ badPreimage oa N_max tape)
    {st₀ stEnd stV : DetROState NovaROSpec.Domain NovaROAns NovaROSpec}
    {log₀ logEnd logV : Array NovaROSpec.Domain} {tr trEnd : ROTranscript} {prevSlot : Nat}
    (hStV : stV = (runDetState projNovaROAns tape oa (∅, fun _ => none, #[])).2)
    (hStVSz : stV.2.2.size ≤ N_max) (hInvV : TapeInv projNovaROAns tape stV)
    (hAllSome : ∀ q ∈ logV.toList, ∃ b, stV.2.1 q = some b)
    (hPar0 : TrHasRatchetParent stV prevSlot tr)
    (hInv0 : TapeInv projNovaROAns tape st₀)
    (hRun : ((simulateQ (detLogShaImpl projNovaROAns tape)
      (romVerifySpartan ops trOps side deriveU? ckH commitChecked shape ck tr U proof)).run log₀).run st₀ =
      ((Except.ok trEnd, logEnd), stEnd))
    (hExt : DetTraceExtends projNovaROAns tape stEnd stV logEnd logV) :
    (∃ b < stV.2.2.size, ExhaustedAt sX1 sX2 stV (stV.2.2.toList[b]?.getD default).1) ∨
    (∃ sp : DecodedSpartan Scalar,
      decodeSpartanSlots modLimbs ofCanonical zeroF oneF shape
        (logV.toList.filterMap stV.2.1) stV.2.2.toList log₀.size = some sp ∧
      sp.nextPos = logEnd.size ∧
      listStrictChain (prevSlot :: spartanRatchetChain sp) = true ∧
      (sp.w != 0) = true ∧ sp.us.all (· != 0) = true ∧
      sp.us.size = sp.uSlots.length ∧ sp.rU.size = sp.rUSlots.length) := by
  have hAbs := trOps_absorb_preserves_parent trOps hAbsS hAbsSA hAbsP stV
  unfold romVerifySpartan at hRun
  dsimp only at hRun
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
      -- Step 1: tau
      rw [detLogShaImpl_bind] at hRun
      cases h1 : ((simulateQ (detLogShaImpl projNovaROAns tape)
          (trOps.squeezeArray _ "outer_tau" shape.numRoundsX)).run log₀).run st₀ with
      | mk p1 st1 =>
        rcases p1 with ⟨⟨tau, tr1⟩, log1⟩
        rw [h1] at hRun; dsimp only at hRun
        -- Step 2: outer sumcheck (rX)
        rw [detLogShaImpl_bind] at hRun
        cases h2 : ((simulateQ (detLogShaImpl projNovaROAns tape)
            (romVerifySumcheckRounds trOps (fun p : UniPolyDeg3 Scalar => #[p.c0, p.c2, p.c3])
              UniPolyDeg3.eval "outer" proof.outerProof.polys 0 0
              (Array.emptyWithCapacity shape.numRoundsX) tr1)).run log1).run st1 with
        | mk p2 st2 =>
          rcases p2 with ⟨⟨rX, eOuter, tr2⟩, log2⟩
          rw [h2] at hRun; dsimp only at hRun
          split_ifs at hRun
          · exact (detLogShaImpl_freePure_err _ _ _ _ _ _ _ hRun).elim
          · -- Step 3: rIn
            rw [detLogShaImpl_bind] at hRun
            cases h3 : ((simulateQ (detLogShaImpl projNovaROAns tape)
                (trOps.squeeze _ "inner_r")).run log2).run st2 with
            | mk p3 st3 =>
              rcases p3 with ⟨⟨rIn, tr3⟩, log3⟩
              rw [h3] at hRun; dsimp only at hRun
              -- Step 4: inner sumcheck (rY)
              rw [detLogShaImpl_bind] at hRun
              cases h4 : ((simulateQ (detLogShaImpl projNovaROAns tape)
                  (romVerifySumcheckRounds trOps (fun p : UniPolyDeg2 Scalar => #[p.c0, p.c2])
                    UniPolyDeg2.eval "inner" proof.innerProof.polys 0
                    (proof.vA + rIn * proof.vB + rIn * rIn * proof.vC)
                    (Array.emptyWithCapacity shape.numRoundsY) tr3)).run log3).run st3 with
              | mk p4 st4 =>
                rcases p4 with ⟨⟨rY, eInner, tr4⟩, log4⟩
                rw [h4] at hRun; dsimp only at hRun
                by_cases hry : 0 < rY.size
                · rw [dite_eq_left hry] at hRun
                  split_ifs at hRun
                  · exact (detLogShaImpl_freePure_err _ _ _ _ _ _ _ hRun).elim
                  · -- Step 5: beta
                    rw [detLogShaImpl_bind] at hRun
                    cases h5 : ((simulateQ (detLogShaImpl projNovaROAns tape)
                        (trOps.squeeze _ "batch_beta")).run log4).run st4 with
                    | mk p5 st5 =>
                      rcases p5 with ⟨⟨beta, tr5⟩, log5⟩
                      rw [h5] at hRun; dsimp only at hRun
                      -- Step 6: batch sumcheck (rU)
                      rw [detLogShaImpl_bind] at hRun
                      cases h6 : ((simulateQ (detLogShaImpl projNovaROAns tape)
                          (romVerifySumcheckRounds trOps (fun p : UniPolyDeg2 Scalar => #[p.c0, p.c2])
                            UniPolyDeg2.eval "batch" proof.batchProof.polys 0
                            (proof.vW + beta * proof.vE)
                            (Array.emptyWithCapacity shape.numRoundsK) tr5)).run log5).run st5 with
                      | mk p6 st6 =>
                        rcases p6 with ⟨⟨rU, eBatch, tr6⟩, log6⟩
                        rw [h6] at hRun; dsimp only at hRun
                        split_ifs at hRun
                        · exact (detLogShaImpl_freePure_err _ _ _ _ _ _ _ hRun).elim
                        · -- Step 7: alpha
                          rw [detLogShaImpl_bind] at hRun
                          cases h7 : ((simulateQ (detLogShaImpl projNovaROAns tape)
                              (trOps.squeeze _ "ipa_alpha")).run log6).run st6 with
                          | mk p7 st7 =>
                            rcases p7 with ⟨⟨alpha, tr7⟩, log7⟩
                            rw [h7] at hRun; dsimp only at hRun
                            -- Step 8: romVerifyIPA (w, us, c)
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
                                  rcases p8 with ⟨⟨w, tr8⟩, log8⟩
                                  rw [h8] at hRun; dsimp only at hRun
                                  by_cases hwz : (w == 0) = true
                                  · rw [ite_eq_left hwz] at hRun
                                    exact (detLogShaImpl_freePure_err _ _ _ _ _ _ _ hRun).elim
                                  · rw [ite_eq_right hwz] at hRun
                                    rw [detLogShaImpl_bind] at hRun
                                    cases h9 : ((simulateQ (detLogShaImpl projNovaROAns tape)
                                        (romReplayIPARounds trOps side proof.ipaProof.L proof.ipaProof.R 0
                                          tr8 (Array.emptyWithCapacity rU.size))).run log8).run st8 with
                                    | mk p9 st9 =>
                                      rcases p9 with ⟨roundsRes, log9⟩
                                      rw [h9] at hRun; dsimp only at hRun
                                      cases roundsRes with
                                      | error _ => exact (detLogShaImpl_freePure_err _ _ _ _ _ _ _ hRun).elim
                                      | ok p9ok =>
                                        rcases p9ok with ⟨us, tr9⟩
                                        dsimp only at hRun
                                        rw [detLogShaImpl_bind] at hRun
                                        cases h10 : ((simulateQ (detLogShaImpl projNovaROAns tape)
                                            (trOps.squeeze _ "ipa_schnorr")).run log9).run st9 with
                                        | mk p10 st10 =>
                                          rcases p10 with ⟨⟨c, tr10⟩, log10⟩
                                          rw [h10] at hRun; dsimp only at hRun
                                          cases hCom : commitChecked ck (foldGenScalars proof.ipaProof.z1 us (batchInvert us)) with
                                          | error _ => rw [hCom] at hRun; exact (detLogShaImpl_freePure_err _ _ _ _ _ _ _ hRun).elim
                                          | ok gAcc =>
                                            rw [hCom] at hRun; dsimp only at hRun
                                            split_ifs at hRun
                                            · exact (detLogShaImpl_freePure_err _ _ _ _ _ _ _ hRun).elim
                                            · simp only [simulateQ_pure, StateT.run_pure] at hRun
                                              rcases hRun with ⟨⟨rfl, rfl⟩, rfl⟩
                                              -- Chain `DetTraceExtends` backwards from `st10 = stEnd` to `st₀`:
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
                                              -- Now decode steps 1..10 in sequence:
                                              rw [hSqArrEq] at h1
                                              rcases squeezeArrayWith_decode_or_exhaust modLimbs ofCanonical zeroF sX1 sX2
                                                  shape.numRoundsX hsXLe hBranch oa N_max tape hLen hNotPre _ "outer_tau"
                                                  log₀ hStV hStVSz hInv0 hAllSome h1 hExt1V with hEx | ⟨tauSlot, hTauLt, hDecTau, hqTau, hTr1⟩
                                              · exact Or.inl hEx
                                              · have hPar0a : TrHasRatchetParent stV prevSlot
                                                    (trOps.absorbScalarArray (trOps.absorbScalar (trOps.absorbPoint (trOps.absorbPoint
                                                      (((tr.absorbU64 "spartan_numCons" shape.numCons.toUInt64).absorbU64
                                                        "spartan_numAux" shape.numAux.toUInt64).absorbU64
                                                        "spartan_numPub" shape.numPub.toUInt64)
                                                      "spartan_U_commW" (ops.instCommW U)) "spartan_U_commE" (ops.instCommE U))
                                                      "spartan_U_u" (ops.instU U)) "spartan_U_x" (ops.instX U)) := by
                                                  refine (hAbs prevSlot).2.1 _ _ _ ((hAbs prevSlot).1 _ _ _
                                                    ((hAbs prevSlot).2.2 _ _ _ ((hAbs prevSlot).2.2 _ _ _ ?_)))
                                                  exact trHasRatchetParent_append stV prevSlot _ _
                                                    (trHasRatchetParent_append stV prevSlot _ _
                                                      (trHasRatchetParent_append stV prevSlot tr _ hPar0))
                                                have hPrevLtTau : prevSlot < tauSlot :=
                                                  birth_gt_of_trHasRatchetParent oa N_max tape hLen hNotPre hStV hStVSz hInvV hPar0a hqTau
                                                have hPar1 : TrHasRatchetParent stV tauSlot tr1 := hTr1 ▸ trHasRatchetParent_self stV tauSlot hTauLt
                                                rcases romVerifySumcheckRounds_decode_or_exhaust modLimbs ofCanonical zeroF hMonoF trOps hSqEq hAbsSA
                                                    (fun p : UniPolyDeg3 Scalar => #[p.c0, p.c2, p.c3]) UniPolyDeg3.eval "outer" sX1 sX2
                                                    oa N_max tape hLen hNotPre hStV hStVSz hInvV hAllSome proof.outerProof.polys
                                                    shape.numRoundsX 0 (by omega) 0 (Array.emptyWithCapacity shape.numRoundsX) tr1
                                                    tauSlot hPar1 log1 st1 hInv1 h2 hExt2V with
                                                    hEx | ⟨rXSlots, rX', lastRX, hDecRX, hrXSLen, hrXSz, hrXEq, hChainRX, hLastRX, hPar2⟩
                                                · exact Or.inl hEx
                                                · rw [hSqEq] at h3
                                                  rcases squeezeWith_decode_or_exhaust modLimbs ofCanonical zeroF false hMonoF sX1 sX2
                                                      oa N_max tape hLen hNotPre _ "inner_r" log2 hStV hStVSz hInv2 hAllSome h3 hExt3V with
                                                      hEx | ⟨rInSlot, hrInLt, hDecRIn, hqRIn, hTr3⟩
                                                  · exact Or.inl hEx
                                                  · have hPar2a := (hAbs lastRX).2.1 tr2 "outer_evals" #[proof.vA, proof.vB, proof.vC, proof.vE] hPar2
                                                    have hRXLtRIn : lastRX < rInSlot :=
                                                      birth_gt_of_trHasRatchetParent oa N_max tape hLen hNotPre hStV hStVSz hInvV hPar2a hqRIn
                                                    have hPar3 : TrHasRatchetParent stV rInSlot tr3 := hTr3 ▸ trHasRatchetParent_self stV rInSlot hrInLt
                                                    rcases romVerifySumcheckRounds_decode_or_exhaust modLimbs ofCanonical zeroF hMonoF trOps hSqEq hAbsSA
                                                        (fun p : UniPolyDeg2 Scalar => #[p.c0, p.c2]) UniPolyDeg2.eval "inner" sX1 sX2
                                                        oa N_max tape hLen hNotPre hStV hStVSz hInvV hAllSome proof.innerProof.polys
                                                        shape.numRoundsY 0 (by omega) (proof.vA + rIn * proof.vB + rIn * rIn * proof.vC)
                                                        (Array.emptyWithCapacity shape.numRoundsY) tr3
                                                        rInSlot hPar3 log3 st3 hInv3 h4 hExt4V with
                                                        hEx | ⟨rYSlots, rY', lastRY, hDecRY, hrYSLen, hrYSz, hrYEq, hChainRY, hLastRY, hPar4⟩
                                                    · exact Or.inl hEx
                                                    · rw [hSqEq] at h5
                                                      rcases squeezeWith_decode_or_exhaust modLimbs ofCanonical zeroF false hMonoF sX1 sX2
                                                          oa N_max tape hLen hNotPre _ "batch_beta" log4 hStV hStVSz hInv4 hAllSome h5 hExt5V with
                                                          hEx | ⟨betaSlot, hBetaLt, hDecBeta, hqBeta, hTr5⟩
                                                      · exact Or.inl hEx
                                                      · have hPar4a := (hAbs lastRY).1 tr4 "inner_vW" proof.vW hPar4
                                                        have hRYLtBeta : lastRY < betaSlot :=
                                                          birth_gt_of_trHasRatchetParent oa N_max tape hLen hNotPre hStV hStVSz hInvV hPar4a hqBeta
                                                        have hPar5 : TrHasRatchetParent stV betaSlot tr5 := hTr5 ▸ trHasRatchetParent_self stV betaSlot hBetaLt
                                                        rcases romVerifySumcheckRounds_decode_or_exhaust modLimbs ofCanonical zeroF hMonoF trOps hSqEq hAbsSA
                                                            (fun p : UniPolyDeg2 Scalar => #[p.c0, p.c2]) UniPolyDeg2.eval "batch" sX1 sX2
                                                            oa N_max tape hLen hNotPre hStV hStVSz hInvV hAllSome proof.batchProof.polys
                                                            shape.numRoundsK 0 (by omega) (proof.vW + beta * proof.vE)
                                                            (Array.emptyWithCapacity shape.numRoundsK) tr5
                                                            betaSlot hPar5 log5 st5 hInv5 h6 hExt6V with
                                                            hEx | ⟨rUSlots, rU', lastRU, hDecRU, hrUSLen, hrUSz, hrUEq, hChainRU, hLastRU, hPar6⟩
                                                        · exact Or.inl hEx
                                                        · rw [hSqEq] at h7
                                                          rcases squeezeWith_decode_or_exhaust modLimbs ofCanonical zeroF false hMonoF sX1 sX2
                                                              oa N_max tape hLen hNotPre _ "ipa_alpha" log6 hStV hStVSz hInv6 hAllSome h7 hExt7V with
                                                              hEx | ⟨alphaSlot, hAlphaLt, hDecAlpha, hqAlpha, hTr7⟩
                                                          · exact Or.inl hEx
                                                          · have hPar6a := (hAbs lastRU).2.1 tr6 "batch_evals" #[proof.wU, proof.eU] hPar6
                                                            have hRULtAlpha : lastRU < alphaSlot :=
                                                              birth_gt_of_trHasRatchetParent oa N_max tape hLen hNotPre hStV hStVSz hInvV hPar6a hqAlpha
                                                            have hPar7 : TrHasRatchetParent stV alphaSlot tr7 := hTr7 ▸ trHasRatchetParent_self stV alphaSlot hAlphaLt
                                                            rw [hSqNzEq] at h8
                                                            rcases squeezeWith_decode_or_exhaust modLimbs ofCanonical oneF true hMonoT sX1 sX2
                                                                oa N_max tape hLen hNotPre _ "ipa_u_scale" log7 hStV hStVSz hInv7 hAllSome h8 hExt8V with
                                                                hEx | ⟨wSlot, hwLt, hDecW, hqW, hTr8⟩
                                                            · exact Or.inl hEx
                                                            · have hAlphaLtW : alphaSlot < wSlot :=
                                                                birth_gt_of_trHasRatchetParent oa N_max tape hLen hNotPre hStV hStVSz hInvV
                                                                  ((hAbs alphaSlot).1 _ _ _ ((hAbs alphaSlot).2.1 _ _ _
                                                                    ((hAbs alphaSlot).2.2 _ _ _ ((hAbs alphaSlot).2.2 _ _ _ hPar7)))) hqW
                                                              have hPar8 : TrHasRatchetParent stV wSlot tr8 := hTr8 ▸ trHasRatchetParent_self stV wSlot hwLt
                                                              have hrUSizeK : rU.size = shape.numRoundsK := by
                                                                rw [hrUEq]; simp [hrUSz]
                                                              rcases romReplayIPARounds_decode_or_exhaust modLimbs ofCanonical oneF hMonoT trOps hSqNzEq hAbsP side
                                                                  sX1 sX2 oa N_max tape hLen hNotPre hStV hStVSz hInvV hAllSome proof.ipaProof.L proof.ipaProof.R
                                                                  shape.numRoundsK 0 (by omega) tr8 (Array.emptyWithCapacity rU.size)
                                                                  wSlot hPar8 log8 st8 hInv8 h9 hExt9V with
                                                                  hEx | ⟨uSlots, us', lastU, hDecU, huSLen, husSz, husEq, husAllNz, hChainU, hLastU, hPar9⟩
                                                              · exact Or.inl hEx
                                                              · rw [hSqEq] at h10
                                                                rcases squeezeWith_decode_or_exhaust modLimbs ofCanonical zeroF false hMonoF sX1 sX2
                                                                    oa N_max tape hLen hNotPre _ "ipa_schnorr" log9 hStV hStVSz hInv9 hAllSome h10 hExt with
                                                                    hEx | ⟨cSlot, hcLt, hDecC, hqC, _⟩
                                                                · exact Or.inl hEx
                                                                · have hPar9a := (hAbs lastU).2.2 tr9 "ipa_schnorr" proof.ipaProof.rSchnorr hPar9
                                                                  have hULtC : lastU < cSlot :=
                                                                    birth_gt_of_trHasRatchetParent oa N_max tape hLen hNotPre hStV hStVSz hInvV hPar9a hqC
                                                                  right
                                                                  let sp : DecodedSpartan Scalar := {
                                                                    tauSlot := tauSlot, tau := tau,
                                                                    rXSlots := rXSlots, rX := rX',
                                                                    rInSlot := rInSlot, rIn := rIn,
                                                                    rYSlots := rYSlots, rY := rY',
                                                                    betaSlot := betaSlot, beta := beta,
                                                                    rUSlots := rUSlots, rU := rU',
                                                                    alphaSlot := alphaSlot, alpha := alpha,
                                                                    wSlot := wSlot, w := w,
                                                                    uSlots := uSlots, us := us',
                                                                    cSlot := cSlot, c := c,
                                                                    nextPos := logEnd.size
                                                                  }
                                                                  have hwNz : (w != 0) = true := by
                                                                    simp only [bne_iff_ne, ne_eq]
                                                                    intro h0; apply hwz; simp [h0]
                                                                  have hChainSp : listStrictChain (prevSlot :: spartanRatchetChain sp) = true := by
                                                                    have hJoin : ∀ {a : Nat} {l₁ l₂ : List Nat},
                                                                        listStrictChain (a :: l₁) = true →
                                                                        ∀ {b : Nat}, (l₁.getLast?.getD a) < b →
                                                                        listStrictChain (b :: l₂) = true →
                                                                        listStrictChain ((a :: l₁) ++ (b :: l₂)) = true := by
                                                                      intro a l₁ l₂ h1 b hab h2
                                                                      cases hL : l₁.reverse with
                                                                      | nil =>
                                                                          have hl1 : l₁ = [] := List.reverse_eq_nil_iff.mp hL
                                                                          subst hl1
                                                                          simp only [List.getLast?_nil, Option.getD_none] at hab
                                                                          exact listStrictChain_append (l₁ := []) (a := a) (b := b) rfl hab h2
                                                                      | cons last revRest =>
                                                                          have hl1 : l₁ = revRest.reverse ++ [last] := by
                                                                            have := congrArg List.reverse hL; simpa using this
                                                                          have hLastEq : l₁.getLast?.getD a = last := by rw [hl1]; simp
                                                                          rw [hLastEq] at hab
                                                                          have hSplit : a :: l₁ = (a :: revRest.reverse) ++ [last] := by rw [hl1]; simp
                                                                          rw [hSplit] at h1 ⊢
                                                                          exact listStrictChain_append h1 hab h2
                                                                    have hc5 : listStrictChain ((wSlot :: uSlots) ++ [cSlot]) = true :=
                                                                      hJoin hChainU (hLastU ▸ hULtC) rfl
                                                                    have hc4 : listStrictChain (alphaSlot :: (wSlot :: uSlots) ++ [cSlot]) = true :=
                                                                      listStrictChain_cons_of_lt hc5 (fun b hb => by cases hb; exact hAlphaLtW)
                                                                    have hc3 : listStrictChain ((betaSlot :: rUSlots) ++ (alphaSlot :: (wSlot :: uSlots) ++ [cSlot])) = true :=
                                                                      hJoin hChainRU (hLastRU ▸ hRULtAlpha) hc4
                                                                    have hc2 : listStrictChain ((rInSlot :: rYSlots) ++ ((betaSlot :: rUSlots) ++ (alphaSlot :: (wSlot :: uSlots) ++ [cSlot]))) = true :=
                                                                      hJoin hChainRY (hLastRY ▸ hRYLtBeta) hc3
                                                                    have hc1 : listStrictChain ((tauSlot :: rXSlots) ++ ((rInSlot :: rYSlots) ++ ((betaSlot :: rUSlots) ++ (alphaSlot :: (wSlot :: uSlots) ++ [cSlot])))) = true :=
                                                                      hJoin hChainRX (hLastRX ▸ hRXLtRIn) hc2
                                                                    have hc0 : listStrictChain (prevSlot :: ((tauSlot :: rXSlots) ++ ((rInSlot :: rYSlots) ++ ((betaSlot :: rUSlots) ++ (alphaSlot :: (wSlot :: uSlots) ++ [cSlot]))))) = true :=
                                                                      listStrictChain_cons_of_lt hc1 (fun b hb => by cases hb; exact hPrevLtTau)
                                                                    simpa [sp, spartanRatchetChain, List.append_assoc] using hc0
                                                                  refine ⟨sp, ?_, rfl, hChainSp, hwNz, husAllNz, by simp [sp, husSz, huSLen], by simp [sp, hrUSz, hrUSLen]⟩
                                                                  simp [sp, decodeSpartanSlots, hDecTau, hDecRX, hDecRIn, hDecRY,
                                                                    hDecBeta, hDecRU, hDecAlpha, hDecW, hDecU, hDecC]
                · rw [dite_eq_right hry] at hRun
                  exact (detLogShaImpl_freePure_err _ _ _ _ _ _ _ hRun).elim

lemma absorb_preserves_buf_vesta :
    (∀ tr l x, ∃ ext, (vestaROTranscriptOps.absorbScalar tr l x).buf = tr.buf ++ ext) ∧
    (∀ tr l xs, ∃ ext, (vestaROTranscriptOps.absorbScalarArray tr l xs).buf = tr.buf ++ ext) ∧
    (∀ tr l p, ∃ ext, (vestaROTranscriptOps.absorbPoint tr l p).buf = tr.buf ++ ext) := by
  refine ⟨fun tr l x => ⟨_, rfl⟩, fun tr l xs => ⟨_, rfl⟩, fun tr l p => ⟨_, rfl⟩⟩

lemma absorb_preserves_buf_pallas :
    (∀ tr l x, ∃ ext, (pallasROTranscriptOps.absorbScalar tr l x).buf = tr.buf ++ ext) ∧
    (∀ tr l xs, ∃ ext, (pallasROTranscriptOps.absorbScalarArray tr l xs).buf = tr.buf ++ ext) ∧
    (∀ tr l p, ∃ ext, (pallasROTranscriptOps.absorbPoint tr l p).buf = tr.buf ++ ext) := by
  refine ⟨fun tr l x => ⟨_, rfl⟩, fun tr l xs => ⟨_, rfl⟩, fun tr l p => ⟨_, rfl⟩⟩

lemma detCompressedSNARKROMGame_decode_or_exhaust {arity Q : Nat} {UserH : Type}
    (pp : PublicParams arity UserH)
    (detProver : OracleComp NovaROSpec (Nat × Vector VestaFp arity × CompressedSNARK arity))
    (hQ : OracleComp.IsQueryBoundP detProver (fun _ => True) Q)
    (hkP : pp.shapePrimary.numRoundsK ≤ 62) (hkS : pp.shapeSecondary.numRoundsK ≤ 62)
    (ω : List NovaROAns) (hLen : ω.length = Q + boundaryVerQueryBound pp)
    (hNoColl : ¬ badDigestCollision (Q + boundaryVerQueryBound pp) ω)
    (hNoPre : ¬ badPreimage (detCompressedSNARKROMGame pp detProver) (Q + boundaryVerQueryBound pp) ω)
    (hAcc : (evalDetPure projNovaROAns (detCompressedSNARKROMGame pp detProver) ω).1.isSome)
    (hNone : runView pp detProver ω = none) :
    ∃ b : Fin (Q + boundaryVerQueryBound pp),
      ExhaustedAt pp.shapePrimary.numRoundsX pp.shapeSecondary.numRoundsX
        (runDetState projNovaROAns ω (detCompressedSNARKROMGame pp detProver) (∅, fun _ => none, #[])).2
        (ω[b.val]?.getD default).1 := by
  set N_max := Q + boundaryVerQueryBound pp
  have hQG := detCompressedSNARKROMGame_isQueryBoundP pp detProver hQ
  rcases Option.isSome_iff_exists.mp hAcc with ⟨⟨⟨ns, z0, p⟩, proj, slots⟩, hEv1⟩
  have hEval : evalDetPure projNovaROAns (detCompressedSNARKROMGame pp detProver) ω =
      (some ((ns, z0, p), proj, slots),
        (evalDetPure projNovaROAns (detCompressedSNARKROMGame pp detProver) ω).2) :=
    Prod.ext hEv1 rfl
  have hDec := evalDetPure_some_decompose pp detProver ω hEval
  dsimp only at hDec
  rcases hP : runDetState projNovaROAns ω detProver (∅, fun _ => none, #[]) with ⟨⟨ns', z0', p'⟩, stP⟩
  rw [hP] at hDec; dsimp only at hDec
  rcases hV : ((simulateQ (detLogImpl projNovaROAns ω)
      (romVerifyCompressedSNARKFull pp p' ns' z0')).run #[]).run stP with ⟨⟨ok, logV⟩, stV⟩
  rw [hV] at hDec; dsimp only at hDec
  rcases hDec with ⟨hTupleEq, rfl, hOk, hSlots, hAns, hInvP, hInvV, _⟩
  rcases Prod.mk.inj hTupleEq.symm with ⟨rfl, hTupleEq2⟩
  rcases Prod.mk.inj hTupleEq2 with ⟨rfl, rfl⟩
  have hStVGame : stV = (runDetState projNovaROAns ω (detCompressedSNARKROMGame pp detProver)
      (∅, fun _ => none, #[])).2 := by
    have hGame : runDetState projNovaROAns ω (detCompressedSNARKROMGame pp detProver) (∅, fun _ => none, #[]) =
        (if ok = true then some ((ns', z0', p'), (ns', z0', eraseCompressedSNARK p'), logV.toList) else none, stV) := by
      unfold detCompressedSNARKROMGame runDetState
      rw [simulateQ_bind, StateT.run_bind, Id.run_bind]
      change (((simulateQ (detStepROTape projNovaROAns ω) detProver).run (∅, fun _ => none, #[])).run) =
        ((ns', z0', p'), stP) at hP
      rw [hP]; dsimp only
      have hLogStep := simulateQ_withVerifierForkQueriesDet projNovaROAns ω
        (romVerifyCompressedSNARKFull pp p' ns' z0') stP
      rw [hV] at hLogStep; dsimp only at hLogStep
      rw [simulateQ_bind, StateT.run_bind, Id.run_bind, hLogStep]
      simp [simulateQ_pure, StateT.run_pure, Id.run_pure]
    rw [hGame]
  have hStVSz : stV.2.2.size ≤ N_max := by
    have h1 := evalDetPure_ans_length_le projNovaROAns _ hQG ω
    rw [hEval] at h1; dsimp only at h1; rw [hAns, Array.length_toList] at h1; exact h1
  have hVExt : DetTraceExtends projNovaROAns ω stP stV #[] logV ∧
      ∀ q ∈ logV.toList, ∃ b < stV.2.2.size, stV.2.1 q = some b ∧
        stV.1.toFn q = some (projNovaROAns q (ω[b]?.getD default)) := by
    have h := detLogImpl_extends projNovaROAns ω (romVerifyCompressedSNARKFull pp p' ns' z0') #[] hInvP
    change DetTraceExtends projNovaROAns ω stP
        (((simulateQ (detLogImpl projNovaROAns ω) (romVerifyCompressedSNARKFull pp p' ns' z0')).run #[]).run stP).2
        #[]
        (((simulateQ (detLogImpl projNovaROAns ω) (romVerifyCompressedSNARKFull pp p' ns' z0')).run #[]).run stP).1.2 ∧
      ∀ q ∈ ((((simulateQ (detLogImpl projNovaROAns ω) (romVerifyCompressedSNARKFull pp p' ns' z0')).run #[]).run stP).1.2.toList.drop 0),
        ∃ b < (((simulateQ (detLogImpl projNovaROAns ω) (romVerifyCompressedSNARKFull pp p' ns' z0')).run #[]).run stP).2.2.2.size,
        (((simulateQ (detLogImpl projNovaROAns ω) (romVerifyCompressedSNARKFull pp p' ns' z0')).run #[]).run stP).2.2.1 q = some b ∧
        (((simulateQ (detLogImpl projNovaROAns ω) (romVerifyCompressedSNARKFull pp p' ns' z0')).run #[]).run stP).2.1.toFn q =
          some (projNovaROAns q (ω[b]?.getD default)) at h
    rw [hV] at h; simpa using h
  have hAllSome : ∀ q ∈ logV.toList, ∃ b, stV.2.1 q = some b := fun q hq =>
    let ⟨b, _, hb, _⟩ := hVExt.2 q hq; ⟨b, hb⟩
  have hExToFin : (∃ b < stV.2.2.size, ExhaustedAt pp.shapePrimary.numRoundsX pp.shapeSecondary.numRoundsX
      stV (stV.2.2.toList[b]?.getD default).1) →
      ∃ b : Fin N_max, ExhaustedAt pp.shapePrimary.numRoundsX pp.shapeSecondary.numRoundsX
        (runDetState projNovaROAns ω (detCompressedSNARKROMGame pp detProver) (∅, fun _ => none, #[])).2
        (ω[b.val]?.getD default).1 := by
    rintro ⟨b, hbLt, hEx⟩
    refine ⟨⟨b, by omega⟩, ?_⟩
    have hInvEq : (stV.2.2.toList[b]?.getD default).1 = (ω[b]?.getD default).1 := by
      have h1 : stV.2.2.toList[b]? = some (ω[b]?.getD default) := by simpa using hInvV.2.2.1 b hbLt
      rw [h1]; rfl
    rwa [← hStVGame, ← hInvEq]
  -- Unpack `romVerifyCompressedSNARKFull`:
  unfold romVerifyCompressedSNARKFull at hV
  cases hHdr : CompressedSNARK.validateIVCHeader pp.digest ns' z0' p'.zi p'.rU1 p'.rU2 p'.l_u2 p'.ri1 p'.ri2 with
  | error _ => rw [hHdr] at hV; simp [detLogImpl] at hV; rcases hV with ⟨⟨rfl, _⟩, _⟩; cases hOk
  | ok u0 =>
    cases u0; rw [hHdr] at hV; dsimp only at hV
    split_ifs at hV with hG
    · simp [detLogImpl] at hV; rcases hV with ⟨⟨rfl, _⟩, _⟩; cases hOk
    · rw [detLogImpl_bind] at hV
      cases hN : ((simulateQ (detLogImpl projNovaROAns ω) _).run #[]).run stP with
      | mk pN stN =>
        rcases pN with ⟨rFull2, logN⟩; rw [hN] at hV; dsimp only at hV
        rw [detLogImpl_liftM_sha] at hV
        rw [detLogShaImpl_bind] at hV
        cases hR1 : ((simulateQ (detLogShaImpl projNovaROAns ω) _).run logN).run stN with
        | mk pR1 stR1 =>
          rcases pR1 with ⟨rn1, logR1⟩; rw [hR1] at hV; dsimp only at hV
          cases rn1 with
          | error _ => simp at hV; rcases hV with ⟨⟨rfl, _⟩, _⟩; cases hOk
          | ok q1 =>
            rcases q1 with ⟨u1Star, trP1⟩; dsimp only at hV
            rw [detLogShaImpl_bind] at hV
            cases hS1 : ((simulateQ (detLogShaImpl projNovaROAns ω)
              (romVerifySpartan Pallas.RelaxedR1CSSNARK.ops vestaROTranscriptOps "Pallas"
                Pallas.IPA.deriveU? (·.h) BellaNova.Pallas.commitChecked
                pp.shapePrimary pp.ckPrimary trP1 u1Star p'.snarkPrimary)).run logR1).run stR1 with
            | mk pS1 stS1 =>
              rcases pS1 with ⟨sp1Res, logS1⟩; rw [hS1] at hV; dsimp only at hV
              cases sp1Res with
              | error _ => simp at hV; rcases hV with ⟨⟨rfl, _⟩, _⟩; cases hOk
              | ok trP2 =>
                dsimp only at hV
                rw [detLogShaImpl_bind] at hV
                cases hR2 : ((simulateQ (detLogShaImpl projNovaROAns ω) _).run logS1).run stS1 with
                | mk pR2 stR2 =>
                  rcases pR2 with ⟨rn2, logR2⟩; rw [hR2] at hV; dsimp only at hV
                  cases rn2 with
                  | error _ => simp at hV; rcases hV with ⟨⟨rfl, _⟩, _⟩; cases hOk
                  | ok q2 =>
                    rcases q2 with ⟨u2Star, trS1⟩; dsimp only at hV
                    rw [detLogShaImpl_bind] at hV
                    cases hS2 : ((simulateQ (detLogShaImpl projNovaROAns ω)
                      (romVerifySpartan Vesta.RelaxedR1CSSNARK.ops pallasROTranscriptOps "Vesta"
                        Vesta.IPA.deriveU? (·.h) BellaNova.Vesta.commitChecked
                        pp.shapeSecondary pp.ckSecondary trS1 u2Star p'.snarkSecondary)).run logR2).run stR2 with
                    | mk pS2 stS2 =>
                      rcases pS2 with ⟨sp2Res, logS2⟩; rw [hS2] at hV; dsimp only at hV
                      cases sp2Res with
                      | error _ => simp at hV; rcases hV with ⟨⟨rfl, _⟩, _⟩; cases hOk
                      | ok trS2 =>
                        simp only [simulateQ_pure, StateT.run_pure] at hV
                        rcases hV with ⟨⟨_, rfl⟩, rfl⟩
                        -- Build `DetTraceExtends` chain:
                        have hENPair := detTraceExtends_of_detLogImpl_eq ω hInvP hN
                        have hEN : DetTraceExtends projNovaROAns ω stP stN #[] logN := hENPair.1
                        have hInvN := hEN.2.1
                        have hER1 := detTraceExtends_of_detLogShaImpl_eq ω hInvN hR1
                        have hInvR1 := hER1.2.1
                        have hES1 := detTraceExtends_of_detLogShaImpl_eq ω hInvR1 hS1
                        have hInvS1 := hES1.2.1
                        have hER2 := detTraceExtends_of_detLogShaImpl_eq ω hInvS1 hR2
                        have hInvR2 := hER2.2.1
                        have hES2 := detTraceExtends_of_detLogShaImpl_eq ω hInvR2 hS2
                        have hExtR2V := hES2
                        have hExtS1V := detTraceExtends_trans hER2 hExtR2V
                        have hExtR1V := detTraceExtends_trans hES1 hExtS1V
                        have hExtNV := detTraceExtends_trans hER1 hExtR1V
                        -- 0. NIFS slot at index 0
                        have hLogNSz : logN.size = 1 ∧ ∃ nifsSlot < stV.2.2.size,
                            (logV.toList.filterMap stV.2.1)[0]? = some nifsSlot := by
                          have hDropN := hENPair.2
                          set qNifs : NovaROSpec.Domain :=
                            Sum.inr (Sum.inr (Vesta.toCycleNIFSInput pp.digest.primary p'.rU2 p'.l_u2 p'.nifsU2.commT))
                          have hLiftQ : (liftM (liftM (@OracleSpec.query _ VestaNIFSROSpec
                                (Vesta.toCycleNIFSInput pp.digest.primary p'.rU2 p'.l_u2 p'.nifsU2.commT)) :
                                OracleComp (PallasNIFSROSpec + VestaNIFSROSpec) VestaFp) :
                                OracleComp NovaROSpec VestaFp) = liftM (OracleSpec.query qNifs) := by
                            simp [liftM, monadLift, MonadLiftT.monadLift, MonadLift.monadLift,
                              OracleComp.liftComp, OracleSpec.query, simulateQ]
                            rfl
                          have hLogNEq : logN = #[qNifs] := by
                            rw [hLiftQ, detLogImpl_query] at hN
                            cases hStep : StateT.run (detStepROTape projNovaROAns ω qNifs) stP with
                            | mk v1 st1 =>
                              rw [hStep] at hN
                              exact (Prod.mk.inj (Prod.mk.inj hN).1).2.symm
                          obtain ⟨b0, hb0Lt, _, hSlot0, _, _, _⟩ :=
                            detTraceExtends_at_log_idx hExtNV ⟨#[qNifs], by simp [hLogNEq]⟩
                              hDropN (by rw [hLogNEq]; rfl) hAllSome
                          exact ⟨by simp [hLogNEq], b0, hb0Lt, hSlot0⟩
                        rcases hLogNSz with ⟨hLogN1, nifsSlot, hNifsLt, hSlot0⟩
                        -- 1. RN1 (`romVerifyRelaxedNIFS`)
                        unfold romVerifyRelaxedNIFS at hR1; dsimp only at hR1
                        split_ifs at hR1
                        · exact (detLogShaImpl_freePure_err _ _ _ _ _ _ _ hR1).elim
                        · rw [detLogShaImpl_bind] at hR1
                          cases hSq1 : ((simulateQ (detLogShaImpl projNovaROAns ω)
                              (vestaROTranscriptOps.squeezeNonZero _ "rnifs_rho")).run logN).run stN with
                          | mk pSq1 stSq1 =>
                            rcases pSq1 with ⟨⟨rho1, trRN1⟩, logSq1⟩
                            rw [hSq1] at hR1; dsimp only at hR1
                            by_cases hrho1z : (rho1 == 0) = true
                            · rw [ite_eq_left hrho1z] at hR1
                              exact (detLogShaImpl_freePure_err _ _ _ _ _ _ _ hR1).elim
                            · simp only [hrho1z] at hR1
                              rcases hR1 with ⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl⟩
                              rcases squeezeWith_decode_or_exhaust Pasta.qLimbs vestaOfCanonicalLimbs4 VestaFp.one true
                                  digestAccepted_p_true_imp_q_true pp.shapePrimary.numRoundsX pp.shapeSecondary.numRoundsX
                                  (detCompressedSNARKROMGame pp detProver) N_max ω hLen hNoPre _ "rnifs_rho"
                                  logN hStVGame hStVSz hInvN hAllSome hSq1 hExtR1V with
                                  hEx | ⟨rn1Slot, hrn1Lt, hDecRN1, _, hTrP1⟩
                              · exact hExToFin hEx
                              · -- 2. Primary Spartan
                                have hsX1Le : pp.shapePrimary.numRoundsX ≤ 62 :=
                                  le_trans pp.shapePrimary.ipaKeySize_eq_pow2.2.2.2.2.1 hkP
                                have hParP1 : TrHasRatchetParent stV rn1Slot trP1 :=
                                  hTrP1 ▸ trHasRatchetParent_self stV rn1Slot hrn1Lt
                                rcases romVerifySpartan_decode_or_exhaust Pasta.qLimbs vestaOfCanonicalLimbs4 VestaFp.zero VestaFp.one
                                    digestAccepted_p_true_imp_q_false digestAccepted_p_true_imp_q_true
                                    Pallas.RelaxedR1CSSNARK.ops vestaROTranscriptOps rfl rfl rfl
                                    absorb_preserves_buf_vesta.1 absorb_preserves_buf_vesta.2.1 absorb_preserves_buf_vesta.2.2
                                    "Pallas" Pallas.IPA.deriveU? (·.h) BellaNova.Pallas.commitChecked
                                    pp.shapePrimary pp.ckPrimary _ p'.snarkPrimary
                                    pp.shapePrimary.numRoundsX pp.shapeSecondary.numRoundsX hsX1Le (Or.inl ⟨rfl, rfl⟩)
                                    (detCompressedSNARKROMGame pp detProver) N_max ω hLen hNoPre
                                    hStVGame hStVSz hInvV hAllSome hParP1 hInvR1 hS1 hExtS1V with
                                    hEx | ⟨sp1, hDecSp1, hSp1Next, hChain1, hw1Nz, hus1Nz, hus1Len, hrU1Len⟩
                                · exact hExToFin hEx
                                · -- 3. RN2 (`romVerifyRelaxedNIFS`)
                                  unfold romVerifyRelaxedNIFS at hR2; dsimp only at hR2
                                  split_ifs at hR2
                                  · exact (detLogShaImpl_freePure_err _ _ _ _ _ _ _ hR2).elim
                                  · rw [detLogShaImpl_bind] at hR2
                                    cases hSq2 : ((simulateQ (detLogShaImpl projNovaROAns ω)
                                        (pallasROTranscriptOps.squeezeNonZero _ "rnifs_rho")).run logS1).run stS1 with
                                    | mk pSq2 stSq2 =>
                                      rcases pSq2 with ⟨⟨rho2, trRN2⟩, logSq2⟩
                                      rw [hSq2] at hR2; dsimp only at hR2
                                      by_cases hrho2z : (rho2 == 0) = true
                                      · rw [ite_eq_left hrho2z] at hR2
                                        exact (detLogShaImpl_freePure_err _ _ _ _ _ _ _ hR2).elim
                                      · simp only [hrho2z] at hR2
                                        rcases hR2 with ⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl⟩
                                        rcases squeezeWith_decode_or_exhaust Pasta.pLimbs pallasOfCanonicalLimbs4 PallasFp.one true
                                            (fun _ h => h) pp.shapePrimary.numRoundsX pp.shapeSecondary.numRoundsX
                                            (detCompressedSNARKROMGame pp detProver) N_max ω hLen hNoPre _ "rnifs_rho"
                                            logS1 hStVGame hStVSz hInvS1 hAllSome hSq2 hExtR2V with
                                            hEx | ⟨rn2Slot, hrn2Lt, hDecRN2, _, hTrS1⟩
                                        · exact hExToFin hEx
                                        · -- 4. Secondary Spartan
                                          have hsX2Le : pp.shapeSecondary.numRoundsX ≤ 62 :=
                                            le_trans pp.shapeSecondary.ipaKeySize_eq_pow2.2.2.2.2.1 hkS
                                          have hParS1 : TrHasRatchetParent stV rn2Slot trS1 :=
                                            hTrS1 ▸ trHasRatchetParent_self stV rn2Slot hrn2Lt
                                          rcases romVerifySpartan_decode_or_exhaust Pasta.pLimbs pallasOfCanonicalLimbs4 PallasFp.zero PallasFp.one
                                              digestAccepted_p_true_imp_p_false (fun _ h => h)
                                              Vesta.RelaxedR1CSSNARK.ops pallasROTranscriptOps rfl rfl rfl
                                              absorb_preserves_buf_pallas.1 absorb_preserves_buf_pallas.2.1 absorb_preserves_buf_pallas.2.2
                                              "Vesta" Vesta.IPA.deriveU? (·.h) BellaNova.Vesta.commitChecked
                                              pp.shapeSecondary pp.ckSecondary _ p'.snarkSecondary
                                              pp.shapePrimary.numRoundsX pp.shapeSecondary.numRoundsX hsX2Le (Or.inr ⟨rfl, rfl⟩)
                                              (detCompressedSNARKROMGame pp detProver) N_max ω hLen hNoPre
                                              hStVGame hStVSz hInvV hAllSome hParS1 hInvR2 hS2 (detTraceExtends_refl projNovaROAns ω hInvV logV) with
                                              hEx | ⟨sp2, hDecSp2, hSp2Next, hChain2, hw2Nz, hus2Nz, hus2Len, hrU2Len⟩
                                          · exact hExToFin hEx
                                          · -- Contradict `runView pp detProver ω = none`!
                                            exfalso
                                            have hSlotsLen : (logV.toList.filterMap stV.2.1).length = logV.size := by
                                              rw [← Array.length_toList]
                                              have hLenEq : ∀ (l : List NovaROSpec.Domain),
                                                  (∀ q ∈ l, ∃ b, stV.2.1 q = some b) → (l.filterMap stV.2.1).length = l.length := by
                                                intro l
                                                induction l with
                                                | nil => intro _; rfl
                                                | cons x xs ih =>
                                                    intro hall
                                                    rcases hall x (List.mem_cons_self ..) with ⟨b, hb⟩
                                                    simp [hb, ih (fun q hq => hall q (List.mem_cons_of_mem _ hq))]
                                              exact hLenEq logV.toList hAllSome
                                            have hNifsAns : (stV.2.2.toList[nifsSlot]?).isSome := by
                                              rw [List.getElem?_eq_getElem (by simpa using hNifsLt)]; rfl
                                            rcases Option.isSome_iff_exists.mp hNifsAns with ⟨⟨dN, fpN, rFull2N⟩, hNifsAnsEq⟩
                                            have hDecB : decodeBoundary pp.shapePrimary pp.shapeSecondary slots
                                                (evalDetPure projNovaROAns (detCompressedSNARKROMGame pp detProver) ω).2 =
                                                some (DecodedBoundary.mk nifsSlot
                                                  (PallasFp.ofNat (rFull2N.toNat % 2 ^ nifsChallBits))
                                                  rn1Slot rho1 sp1 rn2Slot rho2 sp2) := by
                                              rw [hSlots, hAns]
                                              unfold decodeBoundary
                                              simp only [hSlot0, hNifsAnsEq, show (1 : Nat) = logN.size from hLogN1.symm,
                                                hDecRN1, hDecSp1, hSp1Next, hDecRN2, hDecSp2, hSp2Next, hSlotsLen,
                                                Bind.bind, Option.bind, beq_self_eq_true, ↓reduceIte]
                                            rcases decodeBoundarySamples_of_decodeBoundary pp.shapePrimary pp.shapeSecondary
                                              slots _ hDecB with ⟨ds, hDecS⟩
                                            have hNodup : (stV.2.2.toList.map Prod.fst).Nodup := by
                                              rw [List.nodup_iff_injective_getElem]
                                              intro i1 i2 hEq
                                              dsimp only at hEq
                                              by_contra hNe
                                              have hi1Lt : i1.val < stV.2.2.size := by simpa using i1.isLt
                                              have hi2Lt : i2.val < stV.2.2.size := by simpa using i2.isLt
                                              have hg1 : (stV.2.2.toList.map Prod.fst)[i1.val]'(i1.isLt) = (ω[i1.val]?.getD default).1 := by
                                                rw [List.getElem_map]
                                                have h1 := hInvV.2.2.1 i1.val hi1Lt
                                                have h2 : stV.2.2.toList[i1.val]? = some (ω[i1.val]?.getD default) := by simpa using h1
                                                rw [List.getElem?_eq_getElem (by simpa using hi1Lt)] at h2
                                                injection h2 with h2'; rw [h2']
                                              have hg2 : (stV.2.2.toList.map Prod.fst)[i2.val]'(i2.isLt) = (ω[i2.val]?.getD default).1 := by
                                                rw [List.getElem_map]
                                                have h1 := hInvV.2.2.1 i2.val hi2Lt
                                                have h2 : stV.2.2.toList[i2.val]? = some (ω[i2.val]?.getD default) := by simpa using h1
                                                rw [List.getElem?_eq_getElem (by simpa using hi2Lt)] at h2
                                                injection h2 with h2'; rw [h2']
                                              rw [hg1, hg2] at hEq
                                              apply hNoColl
                                              rcases Nat.lt_or_gt_of_ne (Fin.val_ne_of_ne hNe) with hlt | hgt
                                              · exact ⟨⟨i2.val, by omega⟩, ⟨i1.val, hlt⟩, hEq⟩
                                              · exact ⟨⟨i1.val, by omega⟩, ⟨i2.val, hgt⟩, hEq.symm⟩
                                            have hrho1Nz : (rho1 != 0) = true := by
                                              simp only [bne_iff_ne, ne_eq]; intro h0; apply hrho1z; simp [h0]
                                            have hrho2Nz : (rho2 != 0) = true := by
                                              simp only [bne_iff_ne, ne_eq]; intro h0; apply hrho2z; simp [h0]
                                            have hClean : boundaryClean
                                                { nifsSlot := nifsSlot, r2 := PallasFp.ofNat (rFull2N.toNat % 2 ^ nifsChallBits),
                                                  rn1Slot := rn1Slot, rho1 := rho1, sp1 := sp1,
                                                  rn2Slot := rn2Slot, rho2 := rho2, sp2 := sp2 }
                                                (evalDetPure projNovaROAns (detCompressedSNARKROMGame pp detProver) ω).2 = true := by
                                              rw [hAns]
                                              simp only [boundaryClean, allUniqueDigests, hChain1, hChain2, hNodup,
                                                decide_true, hrho1Nz, hrho2Nz, hw1Nz, hus1Nz, hw2Nz, hus2Nz]
                                              simp [hus1Len, hrU1Len, hus2Len, hrU2Len]
                                            dsimp only [runView] at hNone
                                            rw [hEval] at hNone
                                            simp only [Option.map_some, decodeView, Bind.bind, Option.bind,
                                              hDecB, hDecS, hClean, ↓reduceIte] at hNone
                                            cases hNone

end SpartanErrAux

open SpartanErrAux

theorem initial_decodeView_none_le {arity Q : Nat} {UserH : Type}
    (pp : PublicParams arity UserH)
    (detProver : OracleComp NovaROSpec (Nat × Vector VestaFp arity × CompressedSNARK arity))
    (hQ : OracleComp.IsQueryBoundP detProver (fun _ => True) Q)
    (hkP : pp.shapePrimary.numRoundsK ≤ 62) (hkS : pp.shapeSecondary.numRoundsK ≤ 62) :
    let N_max := Q + boundaryVerQueryBound pp
    Pr{let ω ← sampleTape NovaROAns N_max}[
      ¬ badDigestCollision N_max ω ∧
      ¬ badPreimage (detCompressedSNARKROMGame pp detProver) N_max ω ∧
      (evalDetPure projNovaROAns (detCompressedSNARKROMGame pp detProver) ω).1.isSome ∧
      runView pp detProver ω = none] ≤
      (N_max : ℝ≥0∞) * 125 * squeezeTailBound := by
  classical
  dsimp only
  set N_max := Q + boundaryVerQueryBound pp
  set oa := detCompressedSNARKROMGame pp detProver
  let : MeasurableSpace (List NovaROAns) := ⊤
  have hQG := detCompressedSNARKROMGame_isQueryBoundP pp detProver hQ
  have hsX1Le : pp.shapePrimary.numRoundsX ≤ 62 :=
    le_trans pp.shapePrimary.ipaKeySize_eq_pow2.2.2.2.2.1 hkP
  have hsX2Le : pp.shapeSecondary.numRoundsX ≤ 62 :=
    le_trans pp.shapeSecondary.ipaKeySize_eq_pow2.2.2.2.2.1 hkS
  have hUnion :
      Pr{let ω ← sampleTape NovaROAns N_max}[
        ¬ badDigestCollision N_max ω ∧ ¬ badPreimage oa N_max ω ∧
        (evalDetPure projNovaROAns oa ω).1.isSome ∧ runView pp detProver ω = none] ≤
      ∑ b : Fin N_max,
        Pr{let ω ← sampleTape NovaROAns N_max}[
          ¬ badPreimage oa N_max ω ∧
          ExhaustedAt pp.shapePrimary.numRoundsX pp.shapeSecondary.numRoundsX
            (runDetState projNovaROAns ω oa (∅, fun _ => none, #[])).2
            (ω[b.val]?.getD default).1] := by
    rw [prEvent_eq_evalDist_of_discrete]
    have hInd : evalDist (sampleTape NovaROAns N_max)
          {ω | ¬ badDigestCollision N_max ω ∧ ¬ badPreimage oa N_max ω ∧
            (evalDetPure projNovaROAns oa ω).1.isSome ∧ runView pp detProver ω = none} =
        ∫⁻ ω, Set.indicator {ω | ¬ badDigestCollision N_max ω ∧ ¬ badPreimage oa N_max ω ∧
            (evalDetPure projNovaROAns oa ω).1.isSome ∧ runView pp detProver ω = none}
          (fun _ => (1 : ℝ≥0∞)) ω ∂𝒟[sampleTape NovaROAns N_max] := by
      rw [MeasureTheory.lintegral_indicator_const MeasurableSet.of_discrete, one_mul]
    rw [hInd]
    calc (∫⁻ ω, _ ∂𝒟[sampleTape NovaROAns N_max])
        ≤ ∫⁻ ω, (∑ b : Fin N_max,
            if (¬ badPreimage oa N_max ω ∧
                ExhaustedAt pp.shapePrimary.numRoundsX pp.shapeSecondary.numRoundsX
                  (runDetState projNovaROAns ω oa (∅, fun _ => none, #[])).2
                  (ω[b.val]?.getD default).1)
            then (1 : ℝ≥0∞) else 0)
            ∂𝒟[sampleTape NovaROAns N_max] := by
          refine MeasureTheory.lintegral_mono_ae
            (evalDist.ae_of_forall_mem_support _ _ MeasurableSet.of_discrete fun ω hω => ?_)
          have hLen := sampleTape_length NovaROAns N_max hω
          by_cases hE : ¬ badDigestCollision N_max ω ∧ ¬ badPreimage oa N_max ω ∧
              (evalDetPure projNovaROAns oa ω).1.isSome ∧ runView pp detProver ω = none
          · rw [Set.indicator_of_mem hE]
            rcases detCompressedSNARKROMGame_decode_or_exhaust pp detProver hQ hkP hkS ω hLen
              hE.1 hE.2.1 hE.2.2.1 hE.2.2.2 with ⟨b0, hEx0⟩
            refine le_trans ?_ (Finset.single_le_sum (fun _ _ => bot_le) (Finset.mem_univ b0))
            rw [ite_eq_left ⟨hE.2.1, hEx0⟩]
          · rw [Set.indicator_of_notMem hE]; exact bot_le
      _ = ∑ b : Fin N_max,
            Pr{let ω ← sampleTape NovaROAns N_max}[
              ¬ badPreimage oa N_max ω ∧
              ExhaustedAt pp.shapePrimary.numRoundsX pp.shapeSecondary.numRoundsX
                (runDetState projNovaROAns ω oa (∅, fun _ => none, #[])).2
                (ω[b.val]?.getD default).1] := by
          rw [MeasureTheory.lintegral_finsetSum _ fun _ _ => Measurable.of_discrete]
          refine Finset.sum_congr rfl fun b _ => ?_
          rw [prEvent_eq_evalDist_of_discrete]
          have hind : (fun ω : List NovaROAns =>
              if (¬ badPreimage oa N_max ω ∧
                  ExhaustedAt pp.shapePrimary.numRoundsX pp.shapeSecondary.numRoundsX
                    (runDetState projNovaROAns ω oa (∅, fun _ => none, #[])).2
                    (ω[b.val]?.getD default).1)
              then (1 : ℝ≥0∞) else 0) =
              Set.indicator {ω | ¬ badPreimage oa N_max ω ∧
                ExhaustedAt pp.shapePrimary.numRoundsX pp.shapeSecondary.numRoundsX
                  (runDetState projNovaROAns ω oa (∅, fun _ => none, #[])).2
                  (ω[b.val]?.getD default).1} (fun _ => 1) := by ext ω; simp [Set.indicator]
          rw [hind, MeasureTheory.lintegral_indicator_const MeasurableSet.of_discrete, one_mul]
  refine hUnion.trans ?_
  have hEach : ∀ b : Fin N_max,
      Pr{let ω ← sampleTape NovaROAns N_max}[
        ¬ badPreimage oa N_max ω ∧
        ExhaustedAt pp.shapePrimary.numRoundsX pp.shapeSecondary.numRoundsX
          (runDetState projNovaROAns ω oa (∅, fun _ => none, #[])).2
          (ω[b.val]?.getD default).1] ≤
      (125 : ℝ≥0∞) * squeezeTailBound := by
    intro b
    rw [prEvent_eq_evalDist_of_discrete]
    have hInd : evalDist (sampleTape NovaROAns N_max)
          {ω | ¬ badPreimage oa N_max ω ∧
            ExhaustedAt pp.shapePrimary.numRoundsX pp.shapeSecondary.numRoundsX
              (runDetState projNovaROAns ω oa (∅, fun _ => none, #[])).2
              (ω[b.val]?.getD default).1} =
        ∫⁻ ω, (if (¬ badPreimage oa N_max ω ∧
            ExhaustedAt pp.shapePrimary.numRoundsX pp.shapeSecondary.numRoundsX
              (runDetState projNovaROAns ω oa (∅, fun _ => none, #[])).2
              (ω[b.val]?.getD default).1) then (1 : ℝ≥0∞) else 0)
          ∂𝒟[sampleTape NovaROAns N_max] := by
      have hEq : (fun ω : List NovaROAns => if (¬ badPreimage oa N_max ω ∧
            ExhaustedAt pp.shapePrimary.numRoundsX pp.shapeSecondary.numRoundsX
              (runDetState projNovaROAns ω oa (∅, fun _ => none, #[])).2
              (ω[b.val]?.getD default).1) then (1 : ℝ≥0∞) else 0) =
          Set.indicator {ω | ¬ badPreimage oa N_max ω ∧
            ExhaustedAt pp.shapePrimary.numRoundsX pp.shapeSecondary.numRoundsX
              (runDetState projNovaROAns ω oa (∅, fun _ => none, #[])).2
              (ω[b.val]?.getD default).1} (fun _ => 1) := by ext ω; simp [Set.indicator]
      rw [hEq, MeasureTheory.lintegral_indicator_const MeasurableSet.of_discrete, one_mul]
    rw [hInd, lintegral_sampleTape_split (b.val + 1) (Nat.succ_le_of_lt b.isLt)]
    calc (∫⁻ pref : List NovaROAns, _ ∂𝒟[sampleTape NovaROAns (b.val + 1)])
        ≤ ∫⁻ _ : List NovaROAns, ((125 : ℝ≥0∞) * squeezeTailBound) ∂𝒟[sampleTape NovaROAns (b.val + 1)] := by
          refine MeasureTheory.lintegral_mono_ae
            (evalDist.ae_of_forall_mem_support _ _ MeasurableSet.of_discrete fun pref hPref => ?_)
          have hPrefLen : pref.length = b.val + 1 := sampleTape_length NovaROAns (b.val + 1) hPref
          set seedB := (pref[b.val]?.getD default).1
          have hSeedApp : ∀ tail : List NovaROAns, ((pref ++ tail)[b.val]?.getD default).1 = seedB := fun tail => by
            rw [List.getElem?_append_left (by omega)]
          have hTakeApp : ∀ tail : List NovaROAns, (pref ++ tail).take (b.val + 1) = pref := fun tail =>
            List.take_left' hPrefLen
          set B_keys := expandKeys seedB (62 * transcriptSqueezeMaxAttempts)
          have hBLen : B_keys.length = 62 * transcriptSqueezeMaxAttempts := expandKeys_length _ _
          have hBNd : B_keys.Nodup := expandKeys_nodup _ _ (by dsimp only [transcriptSqueezeMaxAttempts]; decide)
          cases hD : detPrefixRun pref oa (∅, fun _ => none, #[]) with
          | inl resF =>
              -- Already finished in `≤ b + 1` queries: if `¬ badPreimage`, `resF.2.1` is `none` on all `B_keys`,
              -- contradicting `ExhaustedAt`!
              have h0 : ∀ tail : List NovaROAns,
                  (if (¬ badPreimage oa N_max (pref ++ tail) ∧
                      ExhaustedAt pp.shapePrimary.numRoundsX pp.shapeSecondary.numRoundsX
                        (runDetState projNovaROAns (pref ++ tail) oa (∅, fun _ => none, #[])).2
                        ((pref ++ tail)[b.val]?.getD default).1)
                  then (1 : ℝ≥0∞) else 0) = 0 := fun tail => by
                rw [ite_eq_right]
                rintro ⟨hNoPreT, hExT⟩
                have hEqDet := detPrefixRun_eq_detStepROTape pref tail oa (∅, fun _ => none, #[]) (by simp)
                rw [hD] at hEqDet
                change runDetState projNovaROAns (pref ++ tail) oa (∅, fun _ => none, #[]) = resF at hEqDet
                rw [hEqDet, hSeedApp] at hExT
                refine not_exhaustedAt_of_all_none pp.shapePrimary.numRoundsX pp.shapeSecondary.numRoundsX
                  hsX1Le hsX2Le resF.2 seedB (fun j _ => ?_) hExT
                have hNone := stPref_expand_none_of_not_badPreimage oa N_max (pref ++ tail) hNoPreT b (UInt64.ofNat j)
                rw [hTakeApp, hD, hSeedApp] at hNone
                exact hNone
              simp_rw [h0]; simp
          | inr pair =>
              rcases pair with ⟨rem, stP⟩
              by_cases hCB : ∀ q ∈ B_keys, stP.1 q = none
              · -- Apply `prefill_split_prEvent_le` with `A_keys = []` and `B_keys`:
                have hLhs : (∫⁻ tail : List NovaROAns,
                    (if (¬ badPreimage oa N_max (pref ++ tail) ∧
                        ExhaustedAt pp.shapePrimary.numRoundsX pp.shapeSecondary.numRoundsX
                          (runDetState projNovaROAns (pref ++ tail) oa (∅, fun _ => none, #[])).2
                          ((pref ++ tail)[b.val]?.getD default).1)
                    then (1 : ℝ≥0∞) else 0)
                    ∂𝒟[sampleTape NovaROAns (N_max - (b.val + 1))]) ≤
                    Pr{let tail ← sampleTape NovaROAns (N_max - (b.val + 1))}[
                      ExhaustedAt pp.shapePrimary.numRoundsX pp.shapeSecondary.numRoundsX
                        (runDetState projNovaROAns (pref ++ tail) oa (∅, fun _ => none, #[])).2 seedB] := by
                  rw [prEvent_eq_evalDist_of_discrete]
                  have hind : evalDist (sampleTape NovaROAns (N_max - (b.val + 1)))
                        {tail | ExhaustedAt pp.shapePrimary.numRoundsX pp.shapeSecondary.numRoundsX
                          (runDetState projNovaROAns (pref ++ tail) oa (∅, fun _ => none, #[])).2 seedB} =
                      ∫⁻ tail, Set.indicator {tail | ExhaustedAt pp.shapePrimary.numRoundsX pp.shapeSecondary.numRoundsX
                        (runDetState projNovaROAns (pref ++ tail) oa (∅, fun _ => none, #[])).2 seedB}
                        (fun _ => (1 : ℝ≥0∞)) tail ∂𝒟[sampleTape NovaROAns (N_max - (b.val + 1))] := by
                    rw [MeasureTheory.lintegral_indicator_const MeasurableSet.of_discrete, one_mul]
                  rw [hind]
                  refine MeasureTheory.lintegral_mono fun tail => ?_
                  rw [hSeedApp]
                  by_cases h1 : ¬ badPreimage oa N_max (pref ++ tail) ∧
                      ExhaustedAt pp.shapePrimary.numRoundsX pp.shapeSecondary.numRoundsX
                        (runDetState projNovaROAns (pref ++ tail) oa (∅, fun _ => none, #[])).2 seedB
                  · rw [ite_eq_left h1, Set.indicator_of_mem h1.2]
                  · rw [ite_eq_right h1]; exact bot_le
                refine hLhs.trans ?_
                refine prefill_split_prEvent_le oa N_max hQG b pref hPrefLen hD
                  [] B_keys List.nodup_nil hBNd (fun _ h => by cases h) hCB (fun _ _ => List.not_mem_nil)
                  (fun res => ExhaustedAt pp.shapePrimary.numRoundsX pp.shapeSecondary.numRoundsX res.2 seedB)
                  (fun _ valsB =>
                    firstAcceptedFromTape Pasta.pLimbs pallasOfCanonicalLimbs4 true transcriptSqueezeMaxAttempts valsB = none ∨
                    sampleSeqArrayFromTape Pasta.qLimbs vestaOfCanonicalLimbs4 transcriptSqueezeMaxAttempts pp.shapePrimary.numRoundsX valsB = none ∨
                    sampleSeqArrayFromTape Pasta.pLimbs pallasOfCanonicalLimbs4 transcriptSqueezeMaxAttempts pp.shapeSecondary.numRoundsX valsB = none)
                  ((125 : ℝ≥0∞) * squeezeTailBound) ?_ ?_
                · intro valsA valsB _ hLenB pAB res hMem hEx
                  have hLenB' : valsB.length = 62 * transcriptSqueezeMaxAttempts := by rw [hLenB, hBLen]
                  have hAg := prefill_B_support_agree rem stP (insertPrefillKeys (fun _ => none) [] valsA)
                    seedB (62 * transcriptSqueezeMaxAttempts) (by dsimp only [transcriptSqueezeMaxAttempts]; decide)
                    valsB hLenB' hCB (fun _ _ h => by cases h) hMem
                  exact hEx valsB hLenB' hAg
                · intro _ _
                  have hSub3 :
                      Pr{let valsB ← sampleTape NovaROAns B_keys.length}[
                        firstAcceptedFromTape Pasta.pLimbs pallasOfCanonicalLimbs4 true transcriptSqueezeMaxAttempts valsB = none ∨
                        sampleSeqArrayFromTape Pasta.qLimbs vestaOfCanonicalLimbs4 transcriptSqueezeMaxAttempts pp.shapePrimary.numRoundsX valsB = none ∨
                        sampleSeqArrayFromTape Pasta.pLimbs pallasOfCanonicalLimbs4 transcriptSqueezeMaxAttempts pp.shapeSecondary.numRoundsX valsB = none] ≤
                      Pr{let valsB ← sampleTape NovaROAns B_keys.length}[
                        firstAcceptedFromTape Pasta.pLimbs pallasOfCanonicalLimbs4 true transcriptSqueezeMaxAttempts valsB = none] +
                      Pr{let valsB ← sampleTape NovaROAns B_keys.length}[
                        sampleSeqArrayFromTape Pasta.qLimbs vestaOfCanonicalLimbs4 transcriptSqueezeMaxAttempts pp.shapePrimary.numRoundsX valsB = none] +
                      Pr{let valsB ← sampleTape NovaROAns B_keys.length}[
                        sampleSeqArrayFromTape Pasta.pLimbs pallasOfCanonicalLimbs4 transcriptSqueezeMaxAttempts pp.shapeSecondary.numRoundsX valsB = none] := by
                    have h1 := prEvent_or_le (sampleTape NovaROAns B_keys.length)
                      (fun valsB => firstAcceptedFromTape Pasta.pLimbs pallasOfCanonicalLimbs4 true transcriptSqueezeMaxAttempts valsB = none)
                      (fun valsB =>
                        sampleSeqArrayFromTape Pasta.qLimbs vestaOfCanonicalLimbs4 transcriptSqueezeMaxAttempts pp.shapePrimary.numRoundsX valsB = none ∨
                        sampleSeqArrayFromTape Pasta.pLimbs pallasOfCanonicalLimbs4 transcriptSqueezeMaxAttempts pp.shapeSecondary.numRoundsX valsB = none)
                    have h2 := prEvent_or_le (sampleTape NovaROAns B_keys.length)
                      (fun valsB => sampleSeqArrayFromTape Pasta.qLimbs vestaOfCanonicalLimbs4 transcriptSqueezeMaxAttempts pp.shapePrimary.numRoundsX valsB = none)
                      (fun valsB => sampleSeqArrayFromTape Pasta.pLimbs pallasOfCanonicalLimbs4 transcriptSqueezeMaxAttempts pp.shapeSecondary.numRoundsX valsB = none)
                    calc _ ≤ _ := h1
                      _ ≤ _ := by rw [add_assoc]; exact add_le_add le_rfl h2
                  refine hSub3.trans ?_
                  have hB1 := prEvent_firstAccepted_none_le Pasta.pLimbs Pasta.p (by decide) (by decide) (by decide)
                    pallasOfCanonicalLimbs4 true transcriptSqueezeMaxAttempts B_keys.length
                    (by rw [hBLen]; dsimp only [transcriptSqueezeMaxAttempts]; omega)
                  have hB2 := prEvent_seqArray_none_le Pasta.qLimbs Pasta.q (by decide) (by decide) (by decide) (by decide)
                    vestaOfCanonicalLimbs4 (fun l hl => vestaOfCanonicalLimbs4_eq hl)
                    transcriptSqueezeMaxAttempts pp.shapePrimary.numRoundsX B_keys.length
                    (by rw [hBLen]; exact Nat.mul_le_mul_right _ hsX1Le)
                  have hB3 := prEvent_seqArray_none_le Pasta.pLimbs Pasta.p (by decide) (by decide) (by decide) (by decide)
                    pallasOfCanonicalLimbs4 (fun l hl => pallasOfCanonicalLimbs4_eq hl)
                    transcriptSqueezeMaxAttempts pp.shapeSecondary.numRoundsX B_keys.length
                    (by rw [hBLen]; exact Nat.mul_le_mul_right _ hsX2Le)
                  have hSqEq : (1 / 2 : ℝ≥0∞) ^ transcriptSqueezeMaxAttempts = squeezeTailBound := rfl
                  rw [hSqEq] at hB1 hB2 hB3
                  calc _ ≤ squeezeTailBound +
                        (pp.shapePrimary.numRoundsX : ℝ≥0∞) * squeezeTailBound +
                        (pp.shapeSecondary.numRoundsX : ℝ≥0∞) * squeezeTailBound := by gcongr
                    _ ≤ squeezeTailBound + (62 : ℝ≥0∞) * squeezeTailBound + (62 : ℝ≥0∞) * squeezeTailBound := by
                        gcongr <;> exact_mod_cast (by assumption)
                    _ = (125 : ℝ≥0∞) * squeezeTailBound := by ring
              · -- Some `q ∈ B_keys` already cached in `stP.1`, so `badPreimage` holds for ALL `tail`:
                push Not at hCB
                rcases hCB with ⟨q0, hq0Mem, hq0Ne⟩
                have hPar0 : parentDigestOfQuery q0 = some seedB := parentDigestOfQuery_mem_expandKeys hq0Mem
                have h0 : ∀ tail : List NovaROAns,
                    (if (¬ badPreimage oa N_max (pref ++ tail) ∧
                        ExhaustedAt pp.shapePrimary.numRoundsX pp.shapeSecondary.numRoundsX
                          (runDetState projNovaROAns (pref ++ tail) oa (∅, fun _ => none, #[])).2
                          ((pref ++ tail)[b.val]?.getD default).1)
                    then (1 : ℝ≥0∞) else 0) = 0 := fun tail => by
                  rw [ite_eq_right]
                  rintro ⟨hNoPreT, _⟩
                  have hNone := stPref_none_of_not_badPreimage oa N_max (pref ++ tail) hNoPreT b
                    (by rw [hSeedApp]; exact hPar0)
                  rw [hTakeApp, hD] at hNone
                  exact hq0Ne hNone
                simp_rw [h0]; simp
      _ = (125 : ℝ≥0∞) * squeezeTailBound := by
          rw [MeasureTheory.lintegral_const, evalDist_apply_univ_eq_one, mul_one]
  refine (Finset.sum_le_sum fun b _ => hEach b).trans ?_
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_assoc]
  exact le_rfl

end BellaNova.Nova.Protocol.CompositionInternal
