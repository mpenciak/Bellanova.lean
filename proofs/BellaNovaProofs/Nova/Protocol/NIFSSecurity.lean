module

public import BellaNovaProofs.Nova.Protocol.Defs
public import BellaNovaProofs.Nova.Protocol.PedersenSecurity

/-!
# `NIFS` & `RelaxedNIFS` Interactive Knowledge Soundness and `PerfectHVZK` (`I2b`)

Wave `I2b` specification and proofs: group-free 3-challenge scalar extractors
(`nifsScalarExtract3`, `rnifsScalarExtract3`), deterministic 3-special soundness, probabilistic
interactive knowledge soundness via `Rewinding.fixedTape`, and `PerfectHVZK` (commitment hiding
and `otpMaskMap_bijective` witness masking).
-/

@[expose] public section

namespace BellaNova.Nova.Protocol

open BellaNova BellaNova.Nova OracleComp OracleSpec
open scoped ENNReal


/-! ### 3.2 Quantitative Knowledge-Error Bounds & Group-Free Scalar Extractors (`I2b`–`I2d`) -/

/-- Interactive 3-special soundness error `2 / 2^128` (`= 2⁻¹²⁷`) for single-step `NIFS`. -/
noncomputable def nifsInteractiveError : ℝ≥0∞ :=
  2 / (2 ^ nifsChallBits : ℝ≥0∞)

/-- Interactive 3-special soundness error `2 / (|F| - 1)` for `RelaxedNIFS` (`ρ ∈ Fˣ`). -/
noncomputable def rnifsInteractiveError (cardF : Nat) : ℝ≥0∞ :=
  2 / ((cardF - 1 : Nat) : ℝ≥0∞)

/-- **Group-free computable 3-challenge `NIFS` scalar extractor (`I2b`, `D18`)**:
given witness/error lengths `(wLen, eLen)` and 3 folded witnesses `(W'_0, W'_1, W'_2)` at distinct
challenges `(r_0, r_1, r_2)` in `F` (taking **zero** curve points as input!), computes either
extracted `(W_1, W_2)` witnesses (`RelaxedR1CSWitness F × R1CSWitness F`) or a non-zero relation
coefficient vector on `Option (Fin (max wLen eLen)) → F` when the 3rd opening disagrees with the
2-challenge linear interpolation. -/
def nifsScalarExtract3 {F : Type} [FieldModel F] (wLen eLen : Nat)
    (r0 r1 r2 : F) (wOut0 wOut1 wOut2 : RelaxedR1CSWitness F) :
    (RelaxedR1CSWitness F × R1CSWitness F) ⊕ (Option (Fin (max wLen eLen)) → F) :=
  let (w1Vec, w2Vec) := extractVec2 wLen r0 r1 wOut0.W wOut1.W
  let (rW1, rW2) := vdm2Coeff r0 r1 wOut0.rW wOut1.rW
  let (e1Vec, tVec) := extractVec2 eLen r0 r1 wOut0.E wOut1.E
  let (rE1, rT) := vdm2Coeff r0 r1 wOut0.rE wOut1.rE
  let expW2 := vecAddScaled w1Vec w2Vec r2
  let expRW2 := rW1 + r2 * rW2
  let expE2 := vecAddScaled e1Vec tVec r2
  let expRE2 := rE1 + r2 * rT
  let n := max wLen eLen
  let diffW := pedersenOpeningDiff n wOut2.W expW2 wOut2.rW expRW2
  let diffE := pedersenOpeningDiff n wOut2.E expE2 wOut2.rE expRE2
  if (List.finRange n).any (fun i => wOut2.W.getD i.val 0 != expW2.getD i.val 0) ||
      wOut2.rW != expRW2 then
    .inr diffW
  else if (List.finRange n).any (fun i => wOut2.E.getD i.val 0 != expE2.getD i.val 0) ||
      wOut2.rE != expRE2 then
    .inr diffE
  else
    .inl ({ W := w1Vec, E := e1Vec, rW := rW1, rE := rE1 }, { W := w2Vec, rW := rW2 })

/-- **Group-free computable 3-challenge `RelaxedNIFS` scalar extractor (`I2b`, `D18`)**:
given `(wLen, eLen)` and 3 folded witnesses `(W*_0, W*_1, W*_2)` at distinct `ρ_0, ρ_1, ρ_2 ∈ F`,
computes either `(W_1, W_2)` (`RelaxedR1CSWitness F × RelaxedR1CSWitness F`) via 2-point linear
(`W`) and 3-point Vandermonde (`E`) interpolation, or non-zero Pedersen collision coefficients on
`Option (Fin (max wLen eLen)) → F`. -/
def rnifsScalarExtract3 {F : Type} [FieldModel F] (wLen eLen : Nat)
    (ρ0 ρ1 ρ2 : F) (wStar0 wStar1 wStar2 : RelaxedR1CSWitness F) :
    (RelaxedR1CSWitness F × RelaxedR1CSWitness F) ⊕ (Option (Fin (max wLen eLen)) → F) :=
  let (w1Vec, w2Vec) := extractVec2 wLen ρ0 ρ1 wStar0.W wStar1.W
  let (rW1, rW2) := vdm2Coeff ρ0 ρ1 wStar0.rW wStar1.rW
  let (e1Vec, _, e2Vec) := extractVec3 eLen ρ0 ρ1 ρ2 wStar0.E wStar1.E wStar2.E
  let (rE1, _, rE2) := vdm3Coeff ρ0 ρ1 ρ2 wStar0.rE wStar1.rE wStar2.rE
  let expW2 := vecAddScaled w1Vec w2Vec ρ2
  let expRW2 := rW1 + ρ2 * rW2
  let n := max wLen eLen
  if (List.finRange n).any (fun i => wStar2.W.getD i.val 0 != expW2.getD i.val 0) ||
      wStar2.rW != expRW2 then
    .inr (pedersenOpeningDiff n wStar2.W expW2 wStar2.rW expRW2)
  else
    .inl ({ W := w1Vec, E := e1Vec, rW := rW1, rE := rE1 },
          { W := w2Vec, E := e2Vec, rW := rW2, rE := rE2 })

/-! ### Top-Level Theorems — Interactive Sub-Protocol Soundness (`I2b`–`I2d`) -/

/-- **Interactive 3-Special Soundness of Single-Step `NIFS` (`I2b`, `D18`)**:
over any `[LawfulCommitmentCurve]`, from 3 accepting folded witnesses `(wOut0, wOut1, wOut2)` at
pairwise-distinct challenges `(r0, r1, r2)`, the group-free computable `nifsScalarExtract3` outputs
either valid `(SatRelaxedAt wLen eLen, SatAt wLen)` witnesses for `(U1, u2)` or a non-trivial
`DiscreteLogRelation` on `pedersenBasis ck (max wLen eLen)`. -/
theorem nifs_three_special_soundness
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
    (hcT : C.ipaOps.affineIsOnCurve commT = true)
    (hxEq : (C.rnifsOps.instX U1).size = (C.stdX u2).size)
    {r0 r1 r2 : F} (h01 : r0 ≠ r1) (h02 : r0 ≠ r2) (h12 : r1 ≠ r2)
    {wOut0 wOut1 wOut2 : RelaxedR1CSWitness F}
    (hsat0 : CommitmentModel.SatRelaxedAt (C := C) wLen eLen shape ck (C.relFold U1 u2 commT r0) wOut0)
    (hsat1 : CommitmentModel.SatRelaxedAt (C := C) wLen eLen shape ck (C.relFold U1 u2 commT r1) wOut1)
    (hsat2 : CommitmentModel.SatRelaxedAt (C := C) wLen eLen shape ck (C.relFold U1 u2 commT r2) wOut2) :
    letI : Module F G := FieldModel.moduleOfOrderDvd hKey.order_dvd
    match nifsScalarExtract3 wLen eLen r0 r1 r2 wOut0 wOut1 wOut2 with
    | .inl (W1, W2) =>
        CommitmentModel.SatRelaxedAt (C := C) wLen eLen shape ck U1 W1 ∧
        CommitmentModel.SatAt (C := C) wLen shape ck u2 W2
    | .inr coeffs =>
        coeffs ≠ 0 ∧
        DiscreteLogRelation.representationEval (pedersenBasis (F := F) (G := G) (C := C) ck (max wLen eLen) hlen) coeffs = 0 := by
  sorry

/-- **Interactive 3-Special Soundness of `RelaxedNIFS` (`I2b`, `D18`)**:
from 3 accepting folded witnesses `(wStar0, wStar1, wStar2)` at pairwise-distinct challenges
`(ρ0, ρ1, ρ2)`, `rnifsScalarExtract3` outputs either valid `(SatRelaxedAt, SatRelaxedAt)` openings
for `(U1, U2)` or a non-trivial `DiscreteLogRelation` on `pedersenBasis ck (max wLen eLen)`. -/
theorem relaxedNIFS_three_special_soundness
    {F Comm Jac CK StdInst RelInst G : Type}
    [FieldModel F] [TranscriptField F] [AddCommGroup G]
    [C : LawfulCommitmentCurve F Comm Jac CK StdInst RelInst G]
    {ck : CK} (hKey : LawfulCommitmentKey (C := C) ck)
    (shape : R1CSShape F) {wLen eLen : Nat}
    (hlen : max wLen eLen ≤ (C.ckGens ck).size)
    (U1 U2 : RelInst) (commT : Comm)
    (hU1W : C.ipaOps.affineIsOnCurve (C.rnifsOps.instCommW U1) = true)
    (hU1E : C.ipaOps.affineIsOnCurve (C.rnifsOps.instCommE U1) = true)
    (hU2W : C.ipaOps.affineIsOnCurve (C.rnifsOps.instCommW U2) = true)
    (hU2E : C.ipaOps.affineIsOnCurve (C.rnifsOps.instCommE U2) = true)
    (hcT : C.ipaOps.affineIsOnCurve commT = true)
    (hxEq : (C.rnifsOps.instX U1).size = (C.rnifsOps.instX U2).size)
    {ρ0 ρ1 ρ2 : F} (h01 : ρ0 ≠ ρ1) (h02 : ρ0 ≠ ρ2) (h12 : ρ1 ≠ ρ2)
    {wStar0 wStar1 wStar2 : RelaxedR1CSWitness F}
    (hsat0 : CommitmentModel.SatRelaxedAt (C := C) wLen eLen shape ck
      (RelaxedNIFSCore.foldInstance C.rnifsOps U1 U2 commT ρ0) wStar0)
    (hsat1 : CommitmentModel.SatRelaxedAt (C := C) wLen eLen shape ck
      (RelaxedNIFSCore.foldInstance C.rnifsOps U1 U2 commT ρ1) wStar1)
    (hsat2 : CommitmentModel.SatRelaxedAt (C := C) wLen eLen shape ck
      (RelaxedNIFSCore.foldInstance C.rnifsOps U1 U2 commT ρ2) wStar2) :
    letI : Module F G := FieldModel.moduleOfOrderDvd hKey.order_dvd
    match rnifsScalarExtract3 wLen eLen ρ0 ρ1 ρ2 wStar0 wStar1 wStar2 with
    | .inl (W1, W2) =>
        CommitmentModel.SatRelaxedAt (C := C) wLen eLen shape ck U1 W1 ∧
        CommitmentModel.SatRelaxedAt (C := C) wLen eLen shape ck U2 W2
    | .inr coeffs =>
        coeffs ≠ 0 ∧
        DiscreteLogRelation.representationEval (pedersenBasis (F := F) (G := G) (C := C) ck (max wLen eLen) hlen) coeffs = 0 := by
  sorry

/-! ### 3.2b Probabilistic Interactive Knowledge Soundness via `VCVio` `Rewinding.fixedTape` (`G4`, `Finding 7`) -/

/-- **Probabilistic Interactive Knowledge Soundness of Single-Step `NIFS` (`G4`, `I2b`)**:
for any randomized 2-round interactive `NIFS` prover `(prvCommit, prvResp)` run under frozen
private coins `Rewinding.fixedTape`, `VCVio`'s explicit `Rewinding.recover` +
`Rewinding.thresholdFinder` (`expectedCalls ≤ 3`) extracts from group-erased `(Bool × witness)`
responses either valid `(SatRelaxedAt, SatAt)` openings of `(U1, u2)` or a non-trivial
`DiscreteLogRelation` on `pedersenBasis ck (max wLen eLen)`. -/
theorem nifs_interactive_knowledge_soundness
    {F Comm Jac CK StdInst RelInst G State : Type}
    [FieldModel F] [TranscriptField F] [AddCommGroup G]
    [C : LawfulCommitmentCurve F Comm Jac CK StdInst RelInst G]
    {ck : CK} (hKey : LawfulCommitmentKey (C := C) ck)
    (shape : R1CSShape F) {wLen eLen : Nat}
    (hlen : max wLen eLen ≤ (C.ckGens ck).size)
    (hModChall : 2 ^ nifsChallBits ≤ FieldModel.modulus F)
    (U1 : RelInst) (u2 : StdInst)
    (hU1W : C.ipaOps.affineIsOnCurve (C.rnifsOps.instCommW U1) = true)
    (hU1E : C.ipaOps.affineIsOnCurve (C.rnifsOps.instCommE U1) = true)
    (hu2W : C.ipaOps.affineIsOnCurve (C.stdCommW u2) = true)
    (hxEq : (C.rnifsOps.instX U1).size = (C.stdX u2).size)
    (prvCommit : ProbComp (Comm × State))
    (prvResp : State → Fin (2 ^ nifsChallBits) → ProbComp (RelaxedR1CSWitness F)) :
    letI : Module F G := FieldModel.moduleOfOrderDvd hKey.order_dvd
    let Chal : Fin 1 → Type := fun _ => Fin (2 ^ nifsChallBits)
    let kVec : Fin 1 → Nat := fun _ => 3
    let run : ((i : Fin 1) → Chal i) → ProbComp (Bool × RelaxedR1CSWitness F) := fun ch => do
      let (commT, st) ← prvCommit
      let wOut ← prvResp st (ch 0)
      let r : F := ((ch 0).val : F)
      let ok := C.ipaOps.affineIsOnCurve commT &&
        (Classical.propDecidable
          (CommitmentModel.SatRelaxedAt (C := C) wLen eLen shape ck (C.relFold U1 u2 commT r) wOut)).decide
      pure (ok, wOut)
    let extFun : Rewinding.VecTree Chal kVec → (((i : Fin 1) → Fin (kVec i)) → Bool × RelaxedR1CSWitness F) →
        ProbComp ((RelaxedR1CSWitness F × R1CSWitness F) ⊕ (Option (Fin (max wLen eLen)) → F)) :=
      fun tree resp =>
        let rAt (b : Fin 3) : F := ((tree.leaf (fun _ => b) 0).val : F)
        let wAt (b : Fin 3) := (resp (fun _ => b)).2
        pure (nifsScalarExtract3 wLen eLen (rAt 0) (rAt 1) (rAt 2) (wAt 0) (wAt 1) (wAt 2))
    let attempt := Rewinding.fixedTape.attempt run
      (Rewinding.recover (fun _ p => p.1) (Rewinding.thresholdFinder Chal kVec) Rewinding.VecTree.leaf extFun)
    Rewinding.expectedCalls attempt ≤ 3 ∧
    Pr{let ok ← do
         let r ← $ᵗ (Fin (2 ^ nifsChallBits))
         Prod.fst <$> run (fun _ => r)}[ok = true] ≤
      nifsInteractiveError +
      Pr{let z ← attempt}[∃ out, z.1 = some out ∧
        match out with
        | .inl (W1, W2) =>
            CommitmentModel.SatRelaxedAt (C := C) wLen eLen shape ck U1 W1 ∧
            CommitmentModel.SatAt (C := C) wLen shape ck u2 W2
        | .inr coeffs =>
            coeffs ≠ 0 ∧
            DiscreteLogRelation.representationEval
              (pedersenBasis (F := F) (G := G) (C := C) ck (max wLen eLen) hlen) coeffs = 0] := by
  sorry

/-- **Probabilistic Interactive Knowledge Soundness of `RelaxedNIFS` (`G4`, `I2b`)**:
for any randomized 2-round interactive `RelaxedNIFS` prover `(prvCommit, prvResp)` outputting
`(U2, commT)` in Round 1 and `wStar` on challenge `ρ ∈ Fˣ` in Round 2, `Rewinding.fixedTape` +
`Rewinding.thresholdFinder` (`expectedCalls ≤ 3`) extracts valid `(SatRelaxedAt, SatRelaxedAt)`
openings `(W1, W2)` for **both** `U1` and the prover's Round-1 `U2` (or a non-trivial
`DiscreteLogRelation` on `pedersenBasis ck (max wLen eLen)`). -/
theorem relaxedNIFS_interactive_knowledge_soundness
    {F Comm Jac CK StdInst RelInst G State : Type}
    [FieldModel F] [TranscriptField F] [AddCommGroup G]
    [C : LawfulCommitmentCurve F Comm Jac CK StdInst RelInst G]
    {ck : CK} (hKey : LawfulCommitmentKey (C := C) ck)
    (shape : R1CSShape F) {wLen eLen : Nat}
    (hlen : max wLen eLen ≤ (C.ckGens ck).size)
    (hCard : 4 ≤ FieldModel.modulus F)
    (U1 : RelInst)
    (hU1W : C.ipaOps.affineIsOnCurve (C.rnifsOps.instCommW U1) = true)
    (hU1E : C.ipaOps.affineIsOnCurve (C.rnifsOps.instCommE U1) = true)
    (prvCommit : ProbComp (RelInst × Comm × State))
    (prvResp : State → Fˣ → ProbComp (RelaxedR1CSWitness F)) :
    letI : Module F G := FieldModel.moduleOfOrderDvd hKey.order_dvd
    letI : FinEnum Fˣ := FieldModel.unitsFinEnum F
    letI : DecidableEq Fˣ := (FieldModel.unitsFinEnum F).decEq
    let Chal : Fin 1 → Type := fun _ => Fˣ
    let kVec : Fin 1 → Nat := fun _ => 3
    let runFull : ((i : Fin 1) → Chal i) → ProbComp (RelInst × Bool × RelaxedR1CSWitness F) := fun ch => do
      let (U2, commT, st) ← prvCommit
      let wStar ← prvResp st (ch 0)
      let okCurve := C.ipaOps.affineIsOnCurve (C.rnifsOps.instCommW U2) &&
        C.ipaOps.affineIsOnCurve (C.rnifsOps.instCommE U2) &&
        C.ipaOps.affineIsOnCurve commT &&
        ((C.rnifsOps.instX U1).size == (C.rnifsOps.instX U2).size)
      let uStar := RelaxedNIFSCore.foldInstance C.rnifsOps U1 U2 commT (ch 0).val
      let ok := okCurve &&
        (Classical.propDecidable (CommitmentModel.SatRelaxedAt (C := C) wLen eLen shape ck uStar wStar)).decide
      pure (U2, ok, wStar)
    let runBlind : ((i : Fin 1) → Chal i) → ProbComp (Bool × RelaxedR1CSWitness F) :=
      fun ch => Prod.snd <$> runFull ch
    let extFun : Rewinding.VecTree Chal kVec → (((i : Fin 1) → Fin (kVec i)) → Bool × RelaxedR1CSWitness F) →
        ProbComp ((RelaxedR1CSWitness F × RelaxedR1CSWitness F) ⊕ (Option (Fin (max wLen eLen)) → F)) :=
      fun tree resp =>
        let rAt (b : Fin 3) : F := (tree.leaf (fun _ => b) 0).val
        let wAt (b : Fin 3) := (resp (fun _ => b)).2
        pure (rnifsScalarExtract3 wLen eLen (rAt 0) (rAt 1) (rAt 2) (wAt 0) (wAt 1) (wAt 2))
    Rewinding.expectedCalls (Rewinding.fixedTape.attempt runBlind
      (Rewinding.recover (fun _ p => p.1) (Rewinding.thresholdFinder Chal kVec) Rewinding.VecTree.leaf extFun)) ≤ 3 ∧
    Pr{let ok ← do
         let rho ← $ᵗ Fˣ
         (fun x => x.2.1) <$> runFull (fun _ => rho)}[ok = true] ≤
      rnifsInteractiveError (FieldModel.modulus F) +
      Pr{let ok ← do
           let F_tbl ← Rewinding.fixedTape.eagerTable runFull
           let (out?, _) ← Rewinding.runFinder (Rewinding.thresholdFinder Chal kVec)
             (fun ch => (F_tbl ch).2.1)
           pure (match out? with
             | none => false
             | some tree =>
                 let U2_ref := (F_tbl (tree.leaf (fun _ => 0))).1
                 let rAt (b : Fin 3) : F := (tree.leaf (fun _ => b) 0).val
                 let wAt (b : Fin 3) := (F_tbl (tree.leaf (fun _ => b))).2.2
                 match rnifsScalarExtract3 wLen eLen (rAt 0) (rAt 1) (rAt 2) (wAt 0) (wAt 1) (wAt 2) with
                 | .inl (W1, W2) =>
                     (Classical.propDecidable
                       (CommitmentModel.SatRelaxedAt (C := C) wLen eLen shape ck U1 W1 ∧
                        CommitmentModel.SatRelaxedAt (C := C) wLen eLen shape ck U2_ref W2)).decide
                 | .inr coeffs =>
                     (Classical.propDecidable (coeffs ≠ 0 ∧
                       DiscreteLogRelation.representationEval
                         (pedersenBasis (F := F) (G := G) (C := C) ck (max wLen eLen) hlen) coeffs = 0)).decide)}[
        ok = true] := by
  sorry

/-! ### 4.2 Layer A — Compression-Layer `PerfectHVZK` & 2-Stage Adaptive Programmable-ROM Simulator $\mathcal{S}_{\text{Comp}}$ (`D19` Layer A) -/

/-- **Interactive `PerfectHVZK` of Single-Step Blinded `NIFS` Commitments (`S3`, `I2b`, `D19`)**:
over any `[LawfulCommitmentCurve]` where `(· • ck.h : F → G)` is bijective, fresh Pedersen blinders
`(rW, rT) ← $ᵗ (F × F)` hide both the incoming step witness `wVec` and the cross-term vector `tVec`
with `0` statistical loss (`=ᵈ` to witness-free empty-vector commitments `(commit #[] rWSim, commit #[] rTSim)`).

The statement is about the joint distribution of the two prover messages. The verifier's view of the
interactive fold is those two commitments together with its own uniform challenge, which is
independent of them, so this is the content of honest-verifier zero knowledge for the fold; the
folded witness is never sent and is outside the statement. -/
theorem nifs_interactive_perfectHVZK
    {F Comm Jac CK StdInst RelInst G : Type}
    [FieldModel F] [TranscriptField F] [AddCommGroup G]
    [C : LawfulCommitmentCurve F Comm Jac CK StdInst RelInst G]
    [SampleableType F]
    {ck : CK} (hKey : LawfulCommitmentKey (C := C) ck)
    (hBij : letI : Module F G := FieldModel.moduleOfOrderDvd hKey.order_dvd
            Function.Bijective (fun r : F => r • C.toG (C.ckH ck)))
    (wVec tVec : Array F)
    (hw : wVec.size ≤ (C.ckGens ck).size) (ht : tVec.size ≤ (C.ckGens ck).size) :
    (do
      let rW ← $ᵗ F
      let rT ← $ᵗ F
      pure (C.commitBlindedAffine ck wVec rW, C.commitBlindedAffine ck tVec rT)) =ᵈ
    (do
      let rWSim ← $ᵗ F
      let rTSim ← $ᵗ F
      pure (C.commitBlindedAffine ck #[] rWSim, C.commitBlindedAffine ck #[] rTSim)) := by
  sorry

/-- **Interactive `RelaxedNIFS` OTP Masking Perfect Hiding (`otpMaskMap_bijective`, `I2b`, `D19`, `Finding 8`)**:
over any `[LawfulCommitmentCurve]` + `[LawfulRNIFSCurve]` where `(· • ck.h : F → G)` is bijective,
for any `ρ ≠ 0` and any satisfying `(U1, W1)` (`SatRelaxedAt shape.numAux shape.numCons shape ck U1 W1`),
sampling `rnd ← RandomRelaxedSeed.uniform F shape.numAux shape.numPub` and folding `(U1, W1)`
produces a joint distribution over `(U_rand, commT, W*.W, U*.u, U*.x)` **identically distributed
(`=ᵈ`, `0` loss)** to sampling `(wStar, uStar, xStar)` uniformly, solving uniquely for `(u_rand, x_rand)`,
and sampling three independent uniform curve commitments `(commW_rand, commE_rand, commT)` —
completely independent of the secret witness `W1`! -/
theorem relaxedNIFS_otp_perfectHVZK
    {F Comm Jac CK StdInst RelInst G : Type}
    [FieldModel F] [TranscriptField F] [AddCommGroup G]
    [C : LawfulCommitmentCurve F Comm Jac CK StdInst RelInst G]
    [LawfulRNIFSCurve F Comm Jac CK StdInst RelInst G]
    [SampleableType F]
    {ck : CK} (hKey : LawfulCommitmentKey (C := C) ck)
    (hBij : letI : Module F G := FieldModel.moduleOfOrderDvd hKey.order_dvd
            Function.Bijective (fun r : F => r • C.toG (C.ckH ck)))
    (shape : R1CSShape F) (hwf : shape.isWellFormed = true)
    (hck : shape.minGenerators ≤ (C.ckGens ck).size)
    (U1 : RelInst) (W1 : RelaxedR1CSWitness F)
    (hsat1 : CommitmentModel.SatRelaxedAt (C := C) shape.numAux shape.numCons shape ck U1 W1)
    (hx1 : (C.rnifsOps.instX U1).size = shape.numPub)
    (ρ : F) (hρ : ρ ≠ 0) :
    (do
      let rnd ← RandomRelaxedSeed.uniform F shape.numAux shape.numPub
      let zRand := R1CSShape.assembleRelaxed rnd.W rnd.u rnd.x
      let eRand := C.rnifsOps.computeRandE shape rnd.u zRand
      let uRand := C.rnifsOps.mkInst
        (C.commitBlindedAffine ck rnd.W rnd.rW)
        (C.commitBlindedAffine ck eRand rnd.rE) rnd.u rnd.x
      let z1 := R1CSShape.assembleRelaxed W1.W (C.rnifsOps.instU U1) (C.rnifsOps.instX U1)
      let tVec := C.rnifsOps.computeCrossTermFast shape (C.rnifsOps.instU U1) rnd.u z1 zRand
      let commT := C.commitBlindedAffine ck tVec rnd.rT
      let wStar := vecAddScaled W1.W rnd.W ρ
      let uStar := C.rnifsOps.instU U1 + ρ * rnd.u
      let xStar := vecAddScaled (C.rnifsOps.instX U1) rnd.x ρ
      pure (uRand, commT, wStar, uStar, xStar)) =ᵈ
    (do
      let wStarV ← SampleableType.vector F shape.numAux
      let uStar ← $ᵗ F
      let xStarV ← SampleableType.vector F shape.numPub
      let rWSim ← $ᵗ F
      let rESim ← $ᵗ F
      let rTSim ← $ᵗ F
      let ρInv := ρ⁻¹
      let uRandS := ρInv * (uStar - C.rnifsOps.instU U1)
      let xRandS := Array.ofFn (n := shape.numPub) fun i =>
        ρInv * (xStarV[i.val] - (C.rnifsOps.instX U1).getD i.val 0)
      let uRand := C.rnifsOps.mkInst
        (C.commitBlindedAffine ck #[] rWSim)
        (C.commitBlindedAffine ck #[] rESim) uRandS xRandS
      let commT := C.commitBlindedAffine ck #[] rTSim
      pure (uRand, commT, wStarV.toArray, uStar, xStarV.toArray)) := by
  sorry

end BellaNova.Nova.Protocol

end
