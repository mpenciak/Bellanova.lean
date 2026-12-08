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

/-! ### Private Algebraic & Pedersen Helpers -/

private theorem array_eq_of_finRange_any_beq_false {F : Type} [BEq F] [LawfulBEq F] [Zero F]
    {n m : Nat} (hm : m ≤ n) {a b : Array F} (ha : a.size = m) (hb : b.size = m)
    (h : (List.finRange n).any (fun i => a.getD i.val 0 != b.getD i.val 0) = false) :
    a = b := by
  refine Array.ext (ha.trans hb.symm) fun i hi1 hi2 => ?_
  have hin : i < n := lt_of_lt_of_le (ha ▸ hi1) hm
  have hne : (a.getD i 0 != b.getD i 0) = false := by
    by_contra htrue
    have hbool : (a.getD i 0 != b.getD i 0) = true := Bool.eq_true_of_not_eq_false htrue
    have hany : (List.finRange n).any (fun j : Fin n => a.getD j.val 0 != b.getD j.val 0) = true :=
      List.any_eq_true.mpr ⟨⟨i, hin⟩, List.mem_finRange _, hbool⟩
    rw [h] at hany
    cases hany
  have heq : a.getD i 0 = b.getD i 0 := eq_of_beq (by simpa [bne] using hne)
  simpa [Array.getD, hi1, hi2] using heq

private theorem commitBlindedAffine_toG_eq_representationEval
    {F Comm Jac CK StdInst RelInst G : Type}
    [FieldModel F] [TranscriptField F] [AddCommGroup G]
    [C : LawfulCommitmentCurve F Comm Jac CK StdInst RelInst G]
    {ck : CK} (hKey : LawfulCommitmentKey (C := C) ck)
    {n : Nat} (hlen : n ≤ (C.ckGens ck).size)
    (v : Array F) (hv : v.size ≤ n) (r : F) :
    letI : Module F G := FieldModel.moduleOfOrderDvd hKey.order_dvd
    C.toG (C.commitBlindedAffine ck v r) =
      DiscreteLogRelation.representationEval
        (pedersenBasis (F := F) (G := G) (C := C) ck n hlen)
        (fun o => match o with | none => r | some i => v.getD i.val 0) := by
  let _ : Module F G := FieldModel.moduleOfOrderDvd hKey.order_dvd
  rw [hKey.commitBlindedAffine_toG v r (le_trans hv hlen)]
  unfold DiscreteLogRelation.representationEval
  rw [Fintype.sum_option, add_comm]
  congr 1
  have hsub : Finset.range v.size ⊆ Finset.range n := Finset.range_mono hv
  have hpad :
      ∑ i ∈ Finset.range v.size,
        (FieldModel.toNat (v.getD i 0)) • C.toG ((C.ckGens ck).getD i C.ipaOps.affineInf) =
      ∑ i ∈ Finset.range n,
        (FieldModel.toNat (v.getD i 0)) • C.toG ((C.ckGens ck).getD i C.ipaOps.affineInf) := by
    rw [← Finset.sum_subset hsub]
    intro i _ hiv
    have hge : v.size ≤ i := by simpa [Finset.mem_range] using hiv
    rw [ArrayLemmas.array_getD_eq_default v i 0 hge]
    change (FieldModel.toNat (0 : F)) • _ = 0
    rw [FieldModel.toNat_zero, zero_smul]
  rw [hpad, ← Fin.sum_univ_eq_sum_range]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hig : i.val < (C.ckGens ck).size := lt_of_lt_of_le i.isLt hlen
  dsimp only [pedersenBasis]
  rw [ArrayLemmas.array_getD_eq_getElem _ _ _ hig]
  rfl

private theorem pedersenOpeningDiff_valid
    {F Comm Jac CK StdInst RelInst G : Type}
    [FieldModel F] [TranscriptField F] [AddCommGroup G]
    [C : LawfulCommitmentCurve F Comm Jac CK StdInst RelInst G]
    {ck : CK} (hKey : LawfulCommitmentKey (C := C) ck)
    {n : Nat} (hlen : n ≤ (C.ckGens ck).size)
    {v1 v2 : Array F} (hv1 : v1.size ≤ n) (hv2 : v2.size ≤ n) {r1 r2 : F}
    (hne : ((List.finRange n).any (fun i => v1.getD i.val 0 != v2.getD i.val 0) || (r1 != r2)) = true)
    (heq : C.toG (C.commitBlindedAffine ck v1 r1) = C.toG (C.commitBlindedAffine ck v2 r2)) :
    letI : Module F G := FieldModel.moduleOfOrderDvd hKey.order_dvd
    pedersenOpeningDiff n v1 v2 r1 r2 ≠ 0 ∧
    DiscreteLogRelation.representationEval
      (pedersenBasis (F := F) (G := G) (C := C) ck n hlen)
      (pedersenOpeningDiff n v1 v2 r1 r2) = 0 := by
  let _ : Module F G := FieldModel.moduleOfOrderDvd hKey.order_dvd
  constructor
  · intro hz
    simp only [Bool.or_eq_true, List.any_eq_true, List.mem_finRange, bne_iff_ne,
      ne_eq, true_and] at hne
    rcases hne with ⟨i, hi⟩ | hr
    · exact hi (sub_eq_zero.mp (congrFun hz (some i)))
    · exact hr (sub_eq_zero.mp (congrFun hz none))
  · have hdiff : pedersenOpeningDiff n v1 v2 r1 r2 =
        (fun o => match o with | none => r1 | some i => v1.getD i.val 0) -
        (fun o => match o with | none => r2 | some i => v2.getD i.val 0) := by
      funext o; cases o <;> rfl
    rw [hdiff, DiscreteLogRelation.representationEval_sub,
      ← commitBlindedAffine_toG_eq_representationEval hKey hlen v1 hv1 r1,
      ← commitBlindedAffine_toG_eq_representationEval hKey hlen v2 hv2 r2,
      heq, sub_self]

private theorem jacAddScaled_spec
    {F Comm Jac CK StdInst RelInst G : Type}
    [FieldModel F] [TranscriptField F] [AddCommGroup G]
    [C : LawfulCommitmentCurve F Comm Jac CK StdInst RelInst G]
    (j : Jac) (P : Comm) (s : F)
    (hj : C.isOnJac j) (hP : C.ipaOps.affineIsOnCurve P = true) :
    let j' := if (s == 0) = true then j else C.ipaOps.jacAdd j (C.ipaOps.affineScalarMul P s)
    C.isOnJac j' ∧ C.toGJ j' = C.toGJ j + (FieldModel.toNat s) • C.toG P := by
  dsimp only
  split_ifs with hs
  · have hs0 : s = 0 := by simpa [beq_iff_eq] using hs
    rw [hs0, FieldModel.toNat_zero, zero_smul, add_zero]
    exact ⟨hj, rfl⟩
  · exact ⟨C.jacAdd_onCurve _ _ hj (C.affineScalarMul_onCurve P s hP),
      by rw [C.jacAdd_toG _ _ hj (C.affineScalarMul_onCurve P s hP), C.affineScalarMul_toG P s hP]⟩

private theorem rnifs_foldInstance_spec
    {F Comm Jac CK StdInst RelInst G : Type}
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
  have ⟨hjW1, hjW2⟩ := jacAddScaled_spec (C := C) (C.ipaOps.affineToJac (C.rnifsOps.instCommW U1))
    (C.rnifsOps.instCommW U2) rho (C.affineToJac_onCurve _ hW1) hW2
  have ⟨hjEb1, hjEb2⟩ := jacAddScaled_spec (C := C) (C.ipaOps.affineToJac (C.rnifsOps.instCommE U1))
    commT rho (C.affineToJac_onCurve _ hE1) hT
  have ⟨hjE1, hjE2⟩ := jacAddScaled_spec (C := C) _ (C.rnifsOps.instCommE U2) (rho * rho) hjEb1 hE2
  rw [C.affineToJac_toG _ hW1] at hjW2
  rw [C.affineToJac_toG _ hE1] at hjEb2
  rw [hjEb2] at hjE2
  rw [ArrayLemmas.array_getD_eq_getElem _ 0 _ (by simp [C.batchToAffine_size]),
    C.batchToAffine_getElem _ 0 (by simp),
    ArrayLemmas.array_getD_eq_getElem _ 1 _ (by simp [C.batchToAffine_size]),
    C.batchToAffine_getElem _ 1 (by simp)]
  exact ⟨C.jacToAffine_onCurve _ hjW1, C.jacToAffine_onCurve _ hjE1, rfl, rfl,
    (C.jacToAffine_toG _ hjW1).trans hjW2, (C.jacToAffine_toG _ hjE1).trans hjE2⟩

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
  let _ : Module F G := FieldModel.moduleOfOrderDvd hKey.order_dvd
  have ⟨_, haux, hcons, hW0sz, hE0sz, hsatC0, hcW0, hcE0⟩ := hsat0
  have ⟨_, _, _, hW1sz, hE1sz, _, hcW1, hcE1⟩ := hsat1
  have ⟨_, _, _, hW2sz, hE2sz, _, hcW2, hcE2⟩ := hsat2
  have hwLe : wLen ≤ (C.ckGens ck).size := le_trans (le_max_left _ _) hlen
  have heLe : eLen ≤ (C.ckGens ck).size := le_trans (le_max_right _ _) hlen
  have hrf0 := CommitmentModel.relFold_spec (C := C) U1 u2 commT r0 hU1W hU1E hu2W hcT
  have hrf1 := CommitmentModel.relFold_spec (C := C) U1 u2 commT r1 hU1W hU1E hu2W hcT
  have hrf2 := CommitmentModel.relFold_spec (C := C) U1 u2 commT r2 hU1W hU1E hu2W hcT
  let gen : Nat → G := fun i => C.toG ((C.ckGens ck).getD i C.ipaOps.affineInf)
  let H : G := C.toG (C.ckH ck)
  let w1Vec := (extractVec2 wLen r0 r1 wOut0.W wOut1.W).1
  let w2Vec := (extractVec2 wLen r0 r1 wOut0.W wOut1.W).2
  let rW1 := (vdm2Coeff r0 r1 wOut0.rW wOut1.rW).1
  let rW2 := (vdm2Coeff r0 r1 wOut0.rW wOut1.rW).2
  let e1Vec := (extractVec2 eLen r0 r1 wOut0.E wOut1.E).1
  let tVec := (extractVec2 eLen r0 r1 wOut0.E wOut1.E).2
  let rE1 := (vdm2Coeff r0 r1 wOut0.rE wOut1.rE).1
  let rT := (vdm2Coeff r0 r1 wOut0.rE wOut1.rE).2
  let expW2 := vecAddScaled w1Vec w2Vec r2
  let expRW2 := rW1 + r2 * rW2
  let expE2 := vecAddScaled e1Vec tVec r2
  let expRE2 := rE1 + r2 * rT
  have hw1sz : w1Vec.size = wLen := extractVec2_fst_size ..
  have hw2sz : w2Vec.size = wLen := extractVec2_snd_size ..
  have he1sz : e1Vec.size = eLen := extractVec2_fst_size ..
  have htsz : tVec.size = eLen := extractVec2_snd_size ..
  have hexpWsz : expW2.size = wLen := by simp [expW2, vecAddScaled_size, hw1sz, hw2sz]
  have hexpEsz : expE2.size = eLen := by simp [expE2, vecAddScaled_size, he1sz, htsz]
  have ⟨hGW1, hGW2⟩ := pedersen_extract_two_challenges_rnifs hKey.order_dvd gen H
    (C.toG (C.rnifsOps.instCommW U1)) (C.toG (C.stdCommW u2)) h01
    (s0 := wOut0.rW) (s1 := wOut1.rW) hW0sz hW1sz
    (by rw [← hrf0.2.2.1, hcW0, hKey.commitBlindedAffine_toG _ _ (hW0sz ▸ hwLe), hW0sz])
    (by rw [← hrf1.2.2.1, hcW1, hKey.commitBlindedAffine_toG _ _ (hW1sz ▸ hwLe), hW1sz])
  have ⟨hGE1, hGT⟩ := pedersen_extract_two_challenges_rnifs hKey.order_dvd gen H
    (C.toG (C.rnifsOps.instCommE U1)) (C.toG commT) h01
    (s0 := wOut0.rE) (s1 := wOut1.rE) hE0sz hE1sz
    (by rw [← hrf0.2.2.2.1, hcE0, hKey.commitBlindedAffine_toG _ _ (hE0sz ▸ heLe), hE0sz])
    (by rw [← hrf1.2.2.2.1, hcE1, hKey.commitBlindedAffine_toG _ _ (hE1sz ▸ heLe), hE1sz])
  have hCommW2_eq : C.toG (C.commitBlindedAffine ck wOut2.W wOut2.rW) =
      C.toG (C.commitBlindedAffine ck expW2 expRW2) := by
    rw [← hcW2, hrf2.2.2.1,
      CommitmentModel.commitBlindedAffine_vecAddScaled_toG hKey rW1 rW2 r2
        (hw1sz.trans hw2sz.symm) (hw1sz ▸ hwLe),
      hKey.commitBlindedAffine_toG w1Vec rW1 (hw1sz ▸ hwLe),
      hKey.commitBlindedAffine_toG w2Vec rW2 (hw2sz ▸ hwLe),
      hw1sz, hw2sz, ← hGW1, ← hGW2]
  have hCommE2_eq : C.toG (C.commitBlindedAffine ck wOut2.E wOut2.rE) =
      C.toG (C.commitBlindedAffine ck expE2 expRE2) := by
    rw [← hcE2, hrf2.2.2.2.1,
      CommitmentModel.commitBlindedAffine_vecAddScaled_toG hKey rE1 rT r2
        (he1sz.trans htsz.symm) (he1sz ▸ heLe),
      hKey.commitBlindedAffine_toG e1Vec rE1 (he1sz ▸ heLe),
      hKey.commitBlindedAffine_toG tVec rT (htsz ▸ heLe),
      he1sz, htsz, ← hGE1, ← hGT]
  dsimp only [nifsScalarExtract3]
  split_ifs with hW hE
  · exact pedersenOpeningDiff_valid hKey hlen (by omega)
      (by simp [vecAddScaled_size, extractVec2_fst_size, extractVec2_snd_size]) hW hCommW2_eq
  · exact pedersenOpeningDiff_valid hKey hlen (by omega)
      (by simp [vecAddScaled_size, extractVec2_fst_size, extractVec2_snd_size]) hE hCommE2_eq
  · simp only [Bool.not_eq_true, Bool.or_eq_false_iff, bne_eq_false_iff_eq] at hW hE
    have hW2_eq : wOut2.W = expW2 :=
      array_eq_of_finRange_any_beq_false (le_max_left wLen eLen) hW2sz hexpWsz hW.1
    have hE2_eq : wOut2.E = expE2 :=
      array_eq_of_finRange_any_beq_false (le_max_right wLen eLen) hE2sz hexpEsz hE.1
    let W1 : RelaxedR1CSWitness F := { W := w1Vec, E := e1Vec, rW := rW1, rE := rE1 }
    let W2 : R1CSWitness F := { W := w2Vec, rW := rW2 }
    have hWfold : ∀ r : F,
        (W1.fold W2 tVec rT r).W = vecAddScaled W1.W W2.W r ∧
        (W1.fold W2 tVec rT r).E = vecAddScaled W1.E tVec r ∧
        (W1.fold W2 tVec rT r).rW = W1.rW + r * W2.rW ∧
        (W1.fold W2 tVec rT r).rE = W1.rE + r * rT := fun r => by
      unfold RelaxedR1CSWitness.fold; split <;> exact ⟨rfl, rfl, rfl, rfl⟩
    have hfold0 : W1.fold W2 tVec rT r0 = wOut0 := by
      have ⟨hwf, hef, hrwf, href⟩ := hWfold r0
      cases wOut0
      rw [RelaxedR1CSWitness.mk.injEq]
      exact ⟨hwf.trans (extractVec2_eval0 h01 hW0sz), hef.trans (extractVec2_eval0 h01 hE0sz),
        hrwf.trans (vdm2Coeff_eval0 h01 _ _), href.trans (vdm2Coeff_eval0 h01 _ _)⟩
    have hfold1 : W1.fold W2 tVec rT r1 = wOut1 := by
      have ⟨hwf, hef, hrwf, href⟩ := hWfold r1
      cases wOut1
      rw [RelaxedR1CSWitness.mk.injEq]
      exact ⟨hwf.trans (extractVec2_eval1 h01 hW1sz), hef.trans (extractVec2_eval1 h01 hE1sz),
        hrwf.trans (vdm2Coeff_eval1 h01 _ _), href.trans (vdm2Coeff_eval1 h01 _ _)⟩
    have hfold2 : W1.fold W2 tVec rT r2 = wOut2 := by
      have ⟨hwf, hef, hrwf, href⟩ := hWfold r2
      cases wOut2
      rw [RelaxedR1CSWitness.mk.injEq]
      exact ⟨hwf.trans hW2_eq.symm, hef.trans hE2_eq.symm, hrwf.trans hW.2.symm, href.trans hE.2.symm⟩
    have hXsz : (C.rnifsOps.instX (C.relFold U1 u2 commT r0)).size = shape.numPub :=
      hsatC0.2.2.2.1
    rw [hrf0.2.2.2.2.2, vecAddScaled_size, ← hxEq, max_self] at hXsz
    have hExt := CommitmentModel.extract_std_of_three_challenges_folded hKey shape wLen eLen
      (W1 := W1) (W2 := W2) (T := tVec) (rT := rT)
      hU1W hU1E hu2W hcT hw1sz hw2sz he1sz htsz hXsz (hxEq.symm.trans hXsz) h01 h02 h12
      (hfold0.symm ▸ hsat0) (hfold1.symm ▸ hsat1) (hfold2.symm ▸ hsat2)
    exact ⟨hExt.1, hExt.2.1⟩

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
  let _ : Module F G := FieldModel.moduleOfOrderDvd hKey.order_dvd
  obtain ⟨_, haux, hcons, hW0sz, hE0sz, hsatC0, hcW0, hcE0⟩ := hsat0
  obtain ⟨_, _, _, hW1sz, hE1sz, hsatC1, hcW1, hcE1⟩ := hsat1
  obtain ⟨_, _, _, hW2sz, hE2sz, hsatC2, hcW2, hcE2⟩ := hsat2
  have hwLe : wLen ≤ (C.ckGens ck).size := le_trans (le_max_left _ _) hlen
  have heLe : eLen ≤ (C.ckGens ck).size := le_trans (le_max_right _ _) hlen
  have hf0 := rnifs_foldInstance_spec (C := C) U1 U2 commT ρ0 hU1W hU1E hU2W hU2E hcT
  have hf1 := rnifs_foldInstance_spec (C := C) U1 U2 commT ρ1 hU1W hU1E hU2W hU2E hcT
  have hf2 := rnifs_foldInstance_spec (C := C) U1 U2 commT ρ2 hU1W hU1E hU2W hU2E hcT
  let gen : Nat → G := fun i => C.toG ((C.ckGens ck).getD i C.ipaOps.affineInf)
  let H : G := C.toG (C.ckH ck)
  let w1Vec := (extractVec2 wLen ρ0 ρ1 wStar0.W wStar1.W).1
  let w2Vec := (extractVec2 wLen ρ0 ρ1 wStar0.W wStar1.W).2
  let rW1 := (vdm2Coeff ρ0 ρ1 wStar0.rW wStar1.rW).1
  let rW2 := (vdm2Coeff ρ0 ρ1 wStar0.rW wStar1.rW).2
  let e1Vec := (extractVec3 eLen ρ0 ρ1 ρ2 wStar0.E wStar1.E wStar2.E).1
  let tVec := (extractVec3 eLen ρ0 ρ1 ρ2 wStar0.E wStar1.E wStar2.E).2.1
  let e2Vec := (extractVec3 eLen ρ0 ρ1 ρ2 wStar0.E wStar1.E wStar2.E).2.2
  let rE1 := (vdm3Coeff ρ0 ρ1 ρ2 wStar0.rE wStar1.rE wStar2.rE).1
  let rE2 := (vdm3Coeff ρ0 ρ1 ρ2 wStar0.rE wStar1.rE wStar2.rE).2.2
  let expW2 := vecAddScaled w1Vec w2Vec ρ2
  let expRW2 := rW1 + ρ2 * rW2
  have hw1sz : w1Vec.size = wLen := extractVec2_fst_size ..
  have hw2sz : w2Vec.size = wLen := extractVec2_snd_size ..
  have hexpWsz : expW2.size = wLen := by simp [expW2, vecAddScaled_size, hw1sz, hw2sz]
  have ⟨hGW1, hGW2⟩ := pedersen_extract_two_challenges_rnifs hKey.order_dvd gen H
    (C.toG (C.rnifsOps.instCommW U1)) (C.toG (C.rnifsOps.instCommW U2)) h01
    (s0 := wStar0.rW) (s1 := wStar1.rW) hW0sz hW1sz
    (by rw [← hf0.2.2.2.2.1, hcW0, hKey.commitBlindedAffine_toG _ _ (hW0sz ▸ hwLe), hW0sz])
    (by rw [← hf1.2.2.2.2.1, hcW1, hKey.commitBlindedAffine_toG _ _ (hW1sz ▸ hwLe), hW1sz])
  have hCommW2_eq : C.toG (C.commitBlindedAffine ck wStar2.W wStar2.rW) =
      C.toG (C.commitBlindedAffine ck expW2 expRW2) := by
    rw [← hcW2, hf2.2.2.2.2.1,
      CommitmentModel.commitBlindedAffine_vecAddScaled_toG hKey rW1 rW2 ρ2
        (hw1sz.trans hw2sz.symm) (hw1sz ▸ hwLe),
      hKey.commitBlindedAffine_toG w1Vec rW1 (hw1sz ▸ hwLe),
      hKey.commitBlindedAffine_toG w2Vec rW2 (hw2sz ▸ hwLe),
      hw1sz, hw2sz, ← hGW1, ← hGW2]
  dsimp only [rnifsScalarExtract3]
  split_ifs with hW
  · exact pedersenOpeningDiff_valid hKey hlen (by omega)
      (by simp [vecAddScaled_size, extractVec2_fst_size, extractVec2_snd_size]) hW hCommW2_eq
  · simp only [Bool.not_eq_true, Bool.or_eq_false_iff, bne_eq_false_iff_eq] at hW
    have hW2_eq : wStar2.W = expW2 :=
      array_eq_of_finRange_any_beq_false (le_max_left wLen eLen) hW2sz hexpWsz hW.1
    have he1sz : e1Vec.size = eLen := extractVec3_fst_size ..
    have htsz : tVec.size = eLen := extractVec3_snd_size ..
    have he2sz : e2Vec.size = eLen := extractVec3_thd_size ..
    have ⟨hGE1, _, hGE2⟩ := pedersen_extract_three_challenges_rnifs hKey.order_dvd gen H
      (C.toG (C.rnifsOps.instCommE U1)) (C.toG commT) (C.toG (C.rnifsOps.instCommE U2))
      h01 h02 h12 (s0 := wStar0.rE) (s1 := wStar1.rE) (s2 := wStar2.rE) hE0sz hE1sz hE2sz
      (by rw [← hf0.2.2.2.2.2, hcE0, hKey.commitBlindedAffine_toG _ _ (hE0sz ▸ heLe), hE0sz])
      (by rw [← hf1.2.2.2.2.2, hcE1, hKey.commitBlindedAffine_toG _ _ (hE1sz ▸ heLe), hE1sz])
      (by rw [← hf2.2.2.2.2.2, hcE2, hKey.commitBlindedAffine_toG _ _ (hE2sz ▸ heLe), hE2sz])
    have mkComm : ∀ {P : Comm} {v : Array F} {r : F} {len : Nat},
        C.ipaOps.affineIsOnCurve P = true → v.size = len → len ≤ (C.ckGens ck).size →
        C.toG P = (∑ i ∈ Finset.range len, (FieldModel.toNat (v.getD i 0)) • gen i) + (FieldModel.toNat r) • H →
        P = C.commitBlindedAffine ck v r := fun {P v r len} hP hv hle hG =>
      C.toG_injective hP (hKey.commitBlindedAffine_isOnCurve v r (hv ▸ hle))
        (by rw [hKey.commitBlindedAffine_toG v r (hv ▸ hle), hv]; exact hG)
    have hEev : ∀ (r : F) (Estar : Array F),
        vecAddScaled (vecAddScaled e1Vec tVec r) e2Vec (r * r) = Estar →
        Estar.extract 0 shape.numCons =
          vecAddScaled (vecAddScaled (e1Vec.extract 0 shape.numCons) (tVec.extract 0 shape.numCons) r)
            (e2Vec.extract 0 shape.numCons) (r * r) := fun r _ hev => by
      have hsz1 : (vecAddScaled e1Vec tVec r).size = eLen := by simp [vecAddScaled_size, he1sz, htsz]
      rw [← hev, vecAddScaled_extract_zero _ _ _ (hsz1 ▸ hcons) (he2sz ▸ hcons),
        vecAddScaled_extract_zero e1Vec tVec r (he1sz ▸ hcons) (htsz ▸ hcons)]
    rw [hf0.2.2.1, hf0.2.2.2.1, ← extractVec2_eval0 h01 hW0sz,
      vecAddScaled_extract_zero w1Vec w2Vec ρ0 (hw1sz ▸ haux) (hw2sz ▸ haux),
      hEev ρ0 wStar0.E (extractVec3_eval0 h01 h02 h12 hE0sz)] at hsatC0
    rw [hf1.2.2.1, hf1.2.2.2.1, ← extractVec2_eval1 h01 hW1sz,
      vecAddScaled_extract_zero w1Vec w2Vec ρ1 (hw1sz ▸ haux) (hw2sz ▸ haux),
      hEev ρ1 wStar1.E (extractVec3_eval1 h01 h02 h12 hE1sz)] at hsatC1
    rw [hf2.2.2.1, hf2.2.2.2.1, hW2_eq,
      vecAddScaled_extract_zero w1Vec w2Vec ρ2 (hw1sz ▸ haux) (hw2sz ▸ haux),
      hEev ρ2 wStar2.E (extractVec3_eval2 h01 h02 h12 hE2sz)] at hsatC2
    have hX1 : (C.rnifsOps.instX U1).size = shape.numPub := by
      have := hsatC0.2.2.2.1
      rwa [vecAddScaled_size, ← hxEq, max_self] at this
    have hX2 : (C.rnifsOps.instX U2).size = shape.numPub := hxEq.symm.trans hX1
    obtain ⟨hC1, hC2, _⟩ := satRelaxedConstraints_extract_three_challenges shape h01 h02 h12
      (by simp [hw1sz, haux]) (by simp [hw2sz, haux])
      (by simp [he1sz, hcons]) (by simp [he2sz, hcons]) (by simp [htsz, hcons])
      hX1 hX2 hsatC0 hsatC1 hsatC2
    exact ⟨⟨hlen, haux, hcons, hw1sz, he1sz, hC1,
        mkComm hU1W hw1sz hwLe hGW1, mkComm hU1E he1sz heLe hGE1⟩,
      ⟨hlen, haux, hcons, hw2sz, he2sz, hC2,
        mkComm hU2W hw2sz hwLe hGW2, mkComm hU2E he2sz heLe hGE2⟩⟩

/-! ### 3.2b Probabilistic Interactive Knowledge Soundness via `VCVio` `Rewinding.fixedTape` (`G4`, `Finding 7`) -/

private theorem eagerTable_pre_const {ι σ Q S A : Type} {spec : OracleSpec ι}
    {init : ProbComp σ} {impl : QueryImpl spec (StateT σ ProbComp)}
    (P : Rewinding.ResetPolicy init impl) [Finite Q] [Nonempty Q]
    (pre : OracleComp spec S) (post : S → Q → OracleComp spec A)
    {F_tbl : Q → A} (hF : F_tbl ∈ support (P.eagerTable fun q => pre >>= fun s => post s q)) :
    ∃ s ∈ support pre, ∀ q, F_tbl q ∈ support (post s q) := by
  obtain ⟨w, hw⟩ := P.eagerTable_settled (fun q => pre >>= fun s => post s q) hF
  obtain ⟨z, hz⟩ := OracleComp.support_nonempty ((simulateQ P.answer pre).run (w, P.begin))
  let q₀ : Q := Classical.arbitrary Q
  obtain ⟨y, hy⟩ := OracleComp.support_nonempty ((simulateQ P.answer (post z.1 q₀)).run z.2)
  have hyRun : (y.1, y.2.1) ∈ support ((P.runWorld (fun q => pre >>= fun s => post s q) q₀).run w) := by
    simp only [Rewinding.ResetPolicy.runWorld, StateT.run_mk, simulateQ_bind, StateT.run_bind,
      support_map, support_bind, Set.mem_image, Set.mem_iUnion]
    exact ⟨y, ⟨z, hz, hy⟩, rfl⟩
  rw [hw q₀, support_pure, Set.mem_singleton_iff, Prod.mk.injEq] at hyRun
  have hle : z.2.1 ≤ w := hyRun.2 ▸ P.grows_run (post z.1 q₀) z.2.1 z.2.2 y hy
  have hpre : (simulateQ P.answer pre).run (w, P.begin) = pure (z.1, (w, z.2.2)) :=
    P.frozen_run pre w w P.begin z hz hle
  refine ⟨z.1, mem_support_of_mem_support_simulateQ_run P.answer pre (w, P.begin) hz, fun q => ?_⟩
  obtain ⟨u, hu⟩ := OracleComp.support_nonempty ((simulateQ P.answer (post z.1 q)).run (w, z.2.2))
  have huRun : (u.1, u.2.1) ∈ support ((P.runWorld (fun q => pre >>= fun s => post s q) q).run w) := by
    simp only [Rewinding.ResetPolicy.runWorld, StateT.run_mk, simulateQ_bind, StateT.run_bind,
      hpre, pure_bind, support_map, Set.mem_image]
    exact ⟨u, hu, rfl⟩
  rw [hw q, support_pure, Set.mem_singleton_iff, Prod.mk.injEq] at huRun
  rw [← huRun.1]
  exact mem_support_of_mem_support_simulateQ_run P.answer (post z.1 q) (w, z.2.2) hu

private theorem prEvent_avg_fin1_eq_uniform {C0 : Type} [Fintype C0] [SampleableType C0]
    (g : (Fin 1 → C0) → ProbComp Bool) :
    (∑ c : Fin 1 → C0, Pr{let b ← g c}[b = true]) / (Fintype.card (Fin 1 → C0) : ℝ≥0∞) =
      Pr{let r ← $ᵗ C0; let b ← g (fun _ => r)}[b = true] := by
  let e : C0 ≃ (Fin 1 → C0) :=
    { toFun := fun r _ => r
      invFun := fun f => f 0
      left_inv := fun _ => rfl
      right_inv := fun f => funext fun i => by fin_cases i; rfl }
  have hcard : Fintype.card (Fin 1 → C0) = Fintype.card C0 := Fintype.card_congr e.symm
  have hsum : (∑ c : Fin 1 → C0, Pr{let b ← g c}[b = true]) =
      ∑ r : C0, Pr{let b ← g (fun _ => r)}[b = true] :=
    (Fintype.sum_equiv e (fun r => Pr{let b ← g (fun _ => r)}[b = true])
      (fun c => Pr{let b ← g c}[b = true]) fun _ => rfl).symm
  rw [hcard, hsum, ← SampleableType.natCast_card_mul_prEvent_uniformSample_bind]
  simp only [prEvent_norm]
  have hne : (Fintype.card C0 : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  rw [div_eq_mul_inv, mul_comm (Fintype.card C0 : ℝ≥0∞) _, mul_assoc,
    ENNReal.mul_inv_cancel hne (ENNReal.natCast_ne_top _), mul_one]

private theorem simulateQ_coins_unit_run' {α : Type} (oa : ProbComp α) :
    (simulateQ (Rewinding.coins (S := Unit)) oa).run' () = oa := by
  simp [Rewinding.coins, QueryImpl.ofLift_eq_id', StateT.run'_eq]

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
  let _ : Module F G := FieldModel.moduleOfOrderDvd hKey.order_dvd
  intro Chal kVec run extFun attempt
  have hkBound : ∀ i : Fin 1, 1 ≤ kVec i ∧ kVec i ≤ Fintype.card (Chal i) := fun i => by
    have h3 : 3 ≤ 2 ^ nifsChallBits := by change 3 ≤ 2 ^ 128; norm_num
    have hcard : Fintype.card (Chal 0) = 2 ^ nifsChallBits := Fintype.card_fin _
    rw [Fin.eq_zero i, hcard]
    exact ⟨by decide, h3⟩
  have hFinder := Rewinding.isTreeFinder_thresholdFinder Chal kVec hkBound
  let valid : (RelaxedR1CSWitness F × R1CSWitness F) ⊕ (Option (Fin (max wLen eLen)) → F) → Prop :=
    fun out => match out with
      | .inl (W1, W2) =>
          CommitmentModel.SatRelaxedAt (C := C) wLen eLen shape ck U1 W1 ∧
          CommitmentModel.SatAt (C := C) wLen shape ck u2 W2
      | .inr coeffs =>
          coeffs ≠ 0 ∧
          DiscreteLogRelation.representationEval
            (pedersenBasis (F := F) (G := G) (C := C) ck (max wLen eLen) hlen) coeffs = 0
  have hext : ∀ F_tbl ∈ support (Rewinding.fixedTape.eagerTable run),
      ∀ t : Rewinding.VecTree Chal kVec,
        t.IsStructured (fun _ ch => Function.Injective ch) →
        (∀ p, (F_tbl (t.leaf p)).1 = true) →
        ∀ out ∈ support (extFun t fun p => F_tbl (t.leaf p)), valid out := by
    intro F_tbl hF t ht hacc out hout
    simp only [extFun, support_pure, Set.mem_singleton_iff] at hout
    subst hout
    obtain ⟨⟨commT, st⟩, _, hFmem⟩ :=
      eagerTable_pre_const Rewinding.fixedTape prvCommit
        (fun s (ch : (i : Fin 1) → Chal i) => do
          let wOut ← prvResp s.2 (ch 0)
          let r : F := ((ch 0).val : F)
          let ok := C.ipaOps.affineIsOnCurve s.1 &&
            (Classical.propDecidable
              (CommitmentModel.SatRelaxedAt (C := C) wLen eLen shape ck (C.relFold U1 u2 s.1 r) wOut)).decide
          pure (ok, wOut))
        hF
    have hLeafSat : ∀ b : Fin 3,
        C.ipaOps.affineIsOnCurve commT = true ∧
        CommitmentModel.SatRelaxedAt (C := C) wLen eLen shape ck
          (C.relFold U1 u2 commT ((t.leaf (fun _ => b) 0).val : F))
          (F_tbl (t.leaf (fun _ => b))).2 := by
      intro b
      have hm := hFmem (t.leaf (fun _ => b))
      simp only [mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at hm
      obtain ⟨wOut, _, hwEq⟩ := hm
      have hok := hacc (fun _ => b)
      rw [hwEq] at hok
      dsimp only at hok
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hok
      rw [hwEq]
      exact hok
    have hinj : Function.Injective (fun b : Fin 3 => t.leaf (fun _ => b) 0) := by
      have hnode := ht (fun _ => 0) 0
      have hupd : ∀ b : Fin 3, Function.update (fun _ : Fin 1 => (0 : Fin 3)) 0 b = fun _ => b :=
        fun b => funext fun i => by fin_cases i; rfl
      intro b1 b2 heq
      apply hnode
      simpa only [Rewinding.VecTree.siblings, hupd] using heq
    have hneF : ∀ {b1 b2 : Fin 3}, b1 ≠ b2 →
        ((t.leaf (fun _ => b1) 0).val : F) ≠ ((t.leaf (fun _ => b2) 0).val : F) := by
      intro b1 b2 hne heq
      have hval := FieldModel.natCast_injective_of_lt
        (lt_of_lt_of_le (t.leaf (fun _ => b1) 0).isLt hModChall)
        (lt_of_lt_of_le (t.leaf (fun _ => b2) 0).isLt hModChall) heq
      exact hne (hinj (Fin.ext hval))
    exact nifs_three_special_soundness hKey shape hlen U1 u2 commT hU1W hU1E hu2W
      (hLeafSat 0).1 hxEq
      (hneF (by decide)) (hneF (by decide)) (hneF (by decide))
      (hLeafSat 0).2 (hLeafSat 1).2 (hLeafSat 2).2
  obtain ⟨hsuc, hcost⟩ := Rewinding.fixedTape.recover_tree_bounds_honest run (fun _ p => p.1)
    hFinder extFun valid hext
  have hcost3 : Rewinding.expectedCalls attempt ≤ 3 :=
    hcost.trans (by simp [kVec])
  refine ⟨hcost3, ?_⟩
  have hlhs :
      Pr{let ok ← do
           let r ← $ᵗ (Fin (2 ^ nifsChallBits))
           Prod.fst <$> run (fun _ => r)}[ok = true] =
        (∑ c : (i : Fin 1) → Chal i,
          Pr{let a ← do (simulateQ (Rewinding.coins (S := Unit)) (run c)).run' (← pure ())}[
            a.1 = true]) / Fintype.card ((i : Fin 1) → Chal i) := by
    have hsum := prEvent_avg_fin1_eq_uniform (fun ch => Prod.fst <$> run ch)
    simp only [simulateQ_coins_unit_run', prEvent_norm] at hsum ⊢
    exact hsum.symm
  rw [hlhs]
  have hκ : Rewinding.thresholdError Chal kVec ≤ nifsInteractiveError := by
    refine (Rewinding.thresholdError_le_sum Chal kVec).trans_eq ?_
    simp [Chal, kVec, nifsInteractiveError]
  refine hsuc.trans (add_le_add hκ (mul_le_of_le_one_left zero_le tsub_le_self))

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
  let _ : Module F G := FieldModel.moduleOfOrderDvd hKey.order_dvd
  let _ : FinEnum Fˣ := FieldModel.unitsFinEnum F
  let _ : DecidableEq Fˣ := (FieldModel.unitsFinEnum F).decEq
  intro Chal kVec runFull runBlind extFun
  have hcardF : Fintype.card Fˣ = FieldModel.modulus F - 1 := by
    rw [← FinEnum.card_eq_fintypeCard]; rfl
  have hkBound : ∀ i : Fin 1, 1 ≤ kVec i ∧ kVec i ≤ Fintype.card (Chal i) := fun _ => by
    simp only [Chal, kVec, hcardF]; omega
  have hFinder := Rewinding.isTreeFinder_thresholdFinder Chal kVec hkBound
  refine ⟨?_, ?_⟩
  · have hbounds := Rewinding.fixedTape.recover_tree_bounds_honest runBlind (fun _ p => p.1)
      hFinder extFun (fun _ => True) (fun _ _ _ _ _ _ _ => trivial)
    exact hbounds.2.trans (by simp [kVec])
  · have hmarg : ∀ ch : (i : Fin 1) → Chal i,
        ((fun f => f ch) <$> ((fun F_tbl c => (F_tbl c).2.1) <$>
          Rewinding.fixedTape.eagerTable runFull)) =ᵈ
          ((fun x => x.2.1) <$> runFull ch) := by
      intro ch
      have hm := Rewinding.fixedTape.eagerTable_marginal runFull ch
      simp only [simulateQ_coins_unit_run', pure_bind] at hm
      simpa only [Functor.map_map, Function.comp_def] using hm.map (fun x => x.2.1)
    have havg : Rewinding.averageAcceptRate
        ((fun F_tbl c => (F_tbl c).2.1) <$> Rewinding.fixedTape.eagerTable runFull) =
        Pr{let ok ← do
             let rho ← $ᵗ Fˣ
             (fun x => x.2.1) <$> runFull (fun _ => rho)}[ok = true] := by
      rw [Rewinding.averageAcceptRate_eq_of_marginals hmarg]
      simpa [prEvent_norm] using prEvent_avg_fin1_eq_uniform (fun ch => (fun x => x.2.1) <$> runFull ch)
    have hsuc := hFinder.toIsFinder.average_success
      ((fun F_tbl c => (F_tbl c).2.1) <$> Rewinding.fixedTape.eagerTable runFull)
    rw [havg] at hsuc
    simp only [prEvent_norm, bind_map_left] at hsuc
    have hκ : Rewinding.thresholdError Chal kVec ≤ rnifsInteractiveError (FieldModel.modulus F) := by
      refine (Rewinding.thresholdError_le_sum Chal kVec).trans_eq ?_
      simp [Chal, kVec, hcardF, rnifsInteractiveError]
    have hprob :
        Pr{let z ← (Rewinding.fixedTape.eagerTable runFull >>= fun F_tbl =>
             Rewinding.runFinder (Rewinding.thresholdFinder Chal kVec) (fun ch => (F_tbl ch).2.1))}[
            z.1.isSome = true] ≤
          Pr{let ok ← (Rewinding.fixedTape.eagerTable runFull >>= fun F_tbl => do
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
                             (pedersenBasis (F := F) (G := G) (C := C) ck (max wLen eLen) hlen) coeffs = 0)).decide))}[
            ok = true] := by
      refine prEvent_bind_mono_of_forall_le_of_support
        (Rewinding.fixedTape.eagerTable runFull) _ _ _ _ fun F_tbl hF => ?_
      obtain ⟨⟨U2, commT, st⟩, _, hFmem⟩ :=
        eagerTable_pre_const Rewinding.fixedTape prvCommit
          (fun s (ch : (i : Fin 1) → Chal i) => do
            let wStar ← prvResp s.2.2 (ch 0)
            let okCurve := C.ipaOps.affineIsOnCurve (C.rnifsOps.instCommW s.1) &&
              C.ipaOps.affineIsOnCurve (C.rnifsOps.instCommE s.1) &&
              C.ipaOps.affineIsOnCurve s.2.1 &&
              ((C.rnifsOps.instX U1).size == (C.rnifsOps.instX s.1).size)
            let uStar := RelaxedNIFSCore.foldInstance C.rnifsOps U1 s.1 s.2.1 (ch 0).val
            let ok := okCurve &&
              (Classical.propDecidable
                (CommitmentModel.SatRelaxedAt (C := C) wLen eLen shape ck uStar wStar)).decide
            pure (s.1, ok, wStar))
          hF
      refine prEvent_le_prEvent_bind_of_support _ _ _ _ fun z hz hsome => ?_
      obtain ⟨tree, htree⟩ := Option.isSome_iff_exists.mp hsome
      have hSound := Rewinding.thresholdFinder_sound Chal kVec (fun ch => (F_tbl ch).2.1) z hz tree htree
      have hLeafSat : ∀ b : Fin 3,
          (F_tbl (tree.leaf (fun _ => b))).1 = U2 ∧
          C.ipaOps.affineIsOnCurve (C.rnifsOps.instCommW U2) = true ∧
          C.ipaOps.affineIsOnCurve (C.rnifsOps.instCommE U2) = true ∧
          C.ipaOps.affineIsOnCurve commT = true ∧
          (C.rnifsOps.instX U1).size = (C.rnifsOps.instX U2).size ∧
          CommitmentModel.SatRelaxedAt (C := C) wLen eLen shape ck
            (RelaxedNIFSCore.foldInstance C.rnifsOps U1 U2 commT (tree.leaf (fun _ => b) 0).val)
            (F_tbl (tree.leaf (fun _ => b))).2.2 := by
        intro b
        have hm := hFmem (tree.leaf (fun _ => b))
        simp only [mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at hm
        obtain ⟨wStar, _, hwEq⟩ := hm
        have hok := hSound.2 (fun _ => b)
        rw [hwEq] at hok
        dsimp only at hok
        simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hok
        rw [hwEq]
        exact ⟨rfl, hok.1.1.1.1, hok.1.1.1.2, hok.1.1.2, hok.1.2, hok.2⟩
      have hinj : Function.Injective (fun b : Fin 3 => tree.leaf (fun _ => b) 0) := by
        have hnode := hSound.1 (fun _ => 0) 0
        have hupd : ∀ b : Fin 3, Function.update (fun _ : Fin 1 => (0 : Fin 3)) 0 b = fun _ => b :=
          fun b => funext fun i => by fin_cases i; rfl
        intro b1 b2 heq
        apply hnode
        simpa only [Rewinding.VecTree.siblings, hupd] using heq
      have hneF : ∀ {b1 b2 : Fin 3}, b1 ≠ b2 →
          (tree.leaf (fun _ => b1) 0).val ≠ (tree.leaf (fun _ => b2) 0).val := by
        intro b1 b2 hne heq
        exact hne (hinj (Units.ext heq))
      have hU2ref : (F_tbl (tree.leaf (fun _ => 0))).1 = U2 := (hLeafSat 0).1
      have hExt := relaxedNIFS_three_special_soundness hKey shape hlen U1 U2 commT
        hU1W hU1E (hLeafSat 0).2.1 (hLeafSat 0).2.2.1 (hLeafSat 0).2.2.2.1
        (hLeafSat 0).2.2.2.2.1
        (hneF (by decide)) (hneF (by decide)) (hneF (by decide))
        (hLeafSat 0).2.2.2.2.2 (hLeafSat 1).2.2.2.2.2 (hLeafSat 2).2.2.2.2.2
      have hres : (match z.1 with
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
                      (pedersenBasis (F := F) (G := G) (C := C) ck (max wLen eLen) hlen) coeffs = 0)).decide) = true := by
        rw [htree]
        dsimp only
        rw [hU2ref]
        cases hmatch : rnifsScalarExtract3 wLen eLen
            (tree.leaf (fun _ => 0) 0).val (tree.leaf (fun _ => 1) 0).val
            (tree.leaf (fun _ => 2) 0).val
            (F_tbl (tree.leaf (fun _ => 0))).2.2 (F_tbl (tree.leaf (fun _ => 1))).2.2
            (F_tbl (tree.leaf (fun _ => 2))).2.2 with
        | inl p =>
          rw [hmatch] at hExt
          simp [hExt]
        | inr coeffs =>
          rw [hmatch] at hExt
          simp [hExt]
      rw [prEvent_pure]
      simp [hres]
    simp only [prEvent_norm] at hsuc hprob ⊢
    exact hsuc.trans (add_le_add hκ ((mul_le_of_le_one_left zero_le tsub_le_self).trans hprob))

/-! ### 4.2 Layer A — Compression-Layer `PerfectHVZK` & 2-Stage Adaptive Programmable-ROM Simulator $\mathcal{S}_{\text{Comp}}$ (`D19` Layer A) -/

private theorem commitBlindedAffine_hiding
    {F Comm Jac CK StdInst RelInst G : Type}
    [FieldModel F] [TranscriptField F] [AddCommGroup G]
    [C : LawfulCommitmentCurve F Comm Jac CK StdInst RelInst G]
    [SampleableType F]
    {ck : CK} (hKey : LawfulCommitmentKey (C := C) ck)
    (hBij : letI : Module F G := FieldModel.moduleOfOrderDvd hKey.order_dvd
            Function.Bijective (fun r : F => r • C.toG (C.ckH ck)))
    (v : Array F) (hv : v.size ≤ (C.ckGens ck).size) :
    (fun r => C.commitBlindedAffine ck v r) <$> ($ᵗ F) =ᵈ
      (fun r => C.commitBlindedAffine ck #[] r) <$> ($ᵗ F) := by
  let _ : Module F G := FieldModel.moduleOfOrderDvd hKey.order_dvd
  obtain ⟨d, hd⟩ := hBij.surjective
    (∑ i ∈ Finset.range v.size, (FieldModel.toNat (v.getD i 0)) •
      C.toG ((C.ckGens ck).getD i C.ipaOps.affineInf))
  have hshift : Function.Bijective (fun r : F => r + d) :=
    ⟨fun _ _ h => add_right_cancel h, fun r => ⟨r - d, sub_add_cancel r d⟩⟩
  have hcomm : ∀ r : F,
      C.commitBlindedAffine ck v r = C.commitBlindedAffine ck #[] (r + d) := by
    intro r
    apply C.toG_injective
      (hKey.commitBlindedAffine_isOnCurve v r hv)
      (hKey.commitBlindedAffine_isOnCurve #[] (r + d) (Nat.zero_le _))
    rw [hKey.commitBlindedAffine_toG v r hv, hKey.commitBlindedAffine_toG #[] (r + d) (Nat.zero_le _)]
    simp only [Array.size_empty, Finset.range_zero, Finset.sum_empty, zero_add]
    change _ + r • C.toG (C.ckH ck) = (r + d) • C.toG (C.ckH ck)
    rw [← hd, add_smul, add_comm]
  calc (fun r => C.commitBlindedAffine ck v r) <$> ($ᵗ F)
      = (fun r => C.commitBlindedAffine ck #[] (r + d)) <$> ($ᵗ F) := by
        simp_rw [hcomm]
    _ = (fun r => C.commitBlindedAffine ck #[] r) <$> ((fun r => r + d) <$> ($ᵗ F)) := by
        rw [Functor.map_map]
    _ =ᵈ (fun r => C.commitBlindedAffine ck #[] r) <$> ($ᵗ F) :=
        (SampleableType.map_uniformSample_evalDistEq_of_bijective hshift).map _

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
  have h1 :
      (do
        let rW ← $ᵗ F
        let rT ← $ᵗ F
        pure (C.commitBlindedAffine ck wVec rW, C.commitBlindedAffine ck tVec rT)) =
      (do
        let cW ← (fun rW => C.commitBlindedAffine ck wVec rW) <$> ($ᵗ F)
        let cT ← (fun rT => C.commitBlindedAffine ck tVec rT) <$> ($ᵗ F)
        pure (cW, cT)) := by
    simp only [map_eq_bind_pure_comp, Function.comp_def, bind_assoc, pure_bind]
  have h2 :
      (do
        let cW ← (fun rW => C.commitBlindedAffine ck #[] rW) <$> ($ᵗ F)
        let cT ← (fun rT => C.commitBlindedAffine ck #[] rT) <$> ($ᵗ F)
        pure (cW, cT)) =
      (do
        let rWSim ← $ᵗ F
        let rTSim ← $ᵗ F
        pure (C.commitBlindedAffine ck #[] rWSim, C.commitBlindedAffine ck #[] rTSim)) := by
    simp only [map_eq_bind_pure_comp, Function.comp_def, bind_assoc, pure_bind]
  rw [h1, ← h2]
  exact (commitBlindedAffine_hiding hKey hBij wVec hw).bind fun _ =>
    (commitBlindedAffine_hiding hKey hBij tVec ht).bind fun _ => EvalDistEq.rfl

private theorem rnifs_mask3_bijective {F : Type} [FieldModel F]
    {nAux nPub : Nat}
    (W1 : Array F) (u1 : F) (x1 : Array F)
    (hW1 : W1.size = nAux) (hX1 : x1.size = nPub) {ρ : F} (hρ : ρ ≠ 0) :
    Function.Bijective
      (fun (s : Vector F nAux × F × Vector F nPub) =>
        let (W2, u2, x2) := s
        (Vector.mk (vecAddScaled W1 W2.toArray ρ)
            (by rw [vecAddScaled_size, hW1, W2.size_toArray, max_self]),
         u1 + ρ * u2,
         Vector.mk (vecAddScaled x1 x2.toArray ρ)
            (by rw [vecAddScaled_size, hX1, x2.size_toArray, max_self]))) := by
  let fInv : Vector F nAux × F × Vector F nPub → Vector F nAux × F × Vector F nPub :=
    fun (wStarV, uStar, xStarV) =>
      (Vector.ofFn fun i : Fin nAux =>
        ρ⁻¹ * (wStarV[i.val] - W1[i.val]'(Nat.lt_of_lt_of_eq i.isLt hW1.symm)),
       ρ⁻¹ * (uStar - u1),
       Vector.ofFn fun i : Fin nPub =>
        ρ⁻¹ * (xStarV[i.val] - x1[i.val]'(Nat.lt_of_lt_of_eq i.isLt hX1.symm)))
  refine Function.bijective_iff_has_inverse.mpr ⟨fInv, ?_, ?_⟩
  · rintro ⟨W2, u2, x2⟩
    simp only [fInv, Prod.mk.injEq]
    refine ⟨?_, by field_simp [hρ]; ring, ?_⟩
    · ext i hi
      simp only [Vector.getElem_ofFn, Vector.getElem_mk, vecAddScaled_getElem]
      rw [ArrayLemmas.array_getD_eq_getElem W1 i 0 (hW1 ▸ hi),
        ArrayLemmas.array_getD_eq_getElem W2.toArray i 0 (by simp [hi])]
      change ρ⁻¹ * (W1[i] + ρ * W2[i] - W1[i]) = W2[i]
      field_simp [hρ]; ring
    · ext i hi
      simp only [Vector.getElem_ofFn, Vector.getElem_mk, vecAddScaled_getElem]
      rw [ArrayLemmas.array_getD_eq_getElem x1 i 0 (hX1 ▸ hi),
        ArrayLemmas.array_getD_eq_getElem x2.toArray i 0 (by simp [hi])]
      change ρ⁻¹ * (x1[i] + ρ * x2[i] - x1[i]) = x2[i]
      field_simp [hρ]; ring
  · rintro ⟨wStarV, uStar, xStarV⟩
    simp only [fInv, Prod.mk.injEq]
    refine ⟨?_, by field_simp [hρ]; ring, ?_⟩
    · ext i hi
      simp only [Vector.getElem_mk, vecAddScaled_getElem, Vector.toArray_ofFn]
      rw [ArrayLemmas.array_getD_eq_getElem W1 i 0 (hW1 ▸ hi),
        ArrayLemmas.array_getD_eq_getElem _ i 0 (by simp [hi]), Array.getElem_ofFn]
      field_simp [hρ]; ring
    · ext i hi
      simp only [Vector.getElem_mk, vecAddScaled_getElem, Vector.toArray_ofFn]
      rw [ArrayLemmas.array_getD_eq_getElem x1 i 0 (hX1 ▸ hi),
        ArrayLemmas.array_getD_eq_getElem _ i 0 (by simp [hi]), Array.getElem_ofFn]
      field_simp [hρ]; ring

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
  let _ := hwf
  have hAuxCk : shape.numAux ≤ (C.ckGens ck).size :=
    le_trans (le_max_left _ _) hck
  have hConsCk : shape.numCons ≤ (C.ckGens ck).size :=
    le_trans (le_max_right _ _) hck
  have hW1sz : W1.W.size = shape.numAux := hsat1.2.2.2.1
  have hlhs_unfold :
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
        pure (uRand, commT, wStar, uStar, xStar)) =
      (do
        let W ← $ᵗ (Vector F shape.numAux)
        let u ← $ᵗ F
        let x ← $ᵗ (Vector F shape.numPub)
        let zRand := R1CSShape.assembleRelaxed W.toArray u x.toArray
        let eRand := C.rnifsOps.computeRandE shape u zRand
        let z1 := R1CSShape.assembleRelaxed W1.W (C.rnifsOps.instU U1) (C.rnifsOps.instX U1)
        let tVec := C.rnifsOps.computeCrossTermFast shape (C.rnifsOps.instU U1) u z1 zRand
        let cW ← (fun rW => C.commitBlindedAffine ck W.toArray rW) <$> ($ᵗ F)
        let cE ← (fun rE => C.commitBlindedAffine ck eRand rE) <$> ($ᵗ F)
        let cT ← (fun rT => C.commitBlindedAffine ck tVec rT) <$> ($ᵗ F)
        pure (C.rnifsOps.mkInst cW cE u x.toArray, cT,
          vecAddScaled W1.W W.toArray ρ, C.rnifsOps.instU U1 + ρ * u,
          vecAddScaled (C.rnifsOps.instX U1) x.toArray ρ)) := by
    simp only [RandomRelaxedSeed.uniform, bind_assoc, pure_bind,
      map_eq_bind_pure_comp, Function.comp_def]
    rfl
  let contSim : F → Array F → Array F → F → Array F →
      ProbComp (RelInst × Comm × Array F × F × Array F) :=
    fun u x wStar uStar xStar => do
      let cW ← (fun rW => C.commitBlindedAffine ck #[] rW) <$> ($ᵗ F)
      let cE ← (fun rE => C.commitBlindedAffine ck #[] rE) <$> ($ᵗ F)
      let cT ← (fun rT => C.commitBlindedAffine ck #[] rT) <$> ($ᵗ F)
      pure (C.rnifsOps.mkInst cW cE u x, cT, wStar, uStar, xStar)
  have hstep1 :
      (do
        let W ← $ᵗ (Vector F shape.numAux)
        let u ← $ᵗ F
        let x ← $ᵗ (Vector F shape.numPub)
        let zRand := R1CSShape.assembleRelaxed W.toArray u x.toArray
        let eRand := C.rnifsOps.computeRandE shape u zRand
        let z1 := R1CSShape.assembleRelaxed W1.W (C.rnifsOps.instU U1) (C.rnifsOps.instX U1)
        let tVec := C.rnifsOps.computeCrossTermFast shape (C.rnifsOps.instU U1) u z1 zRand
        let cW ← (fun rW => C.commitBlindedAffine ck W.toArray rW) <$> ($ᵗ F)
        let cE ← (fun rE => C.commitBlindedAffine ck eRand rE) <$> ($ᵗ F)
        let cT ← (fun rT => C.commitBlindedAffine ck tVec rT) <$> ($ᵗ F)
        pure (C.rnifsOps.mkInst cW cE u x.toArray, cT,
          vecAddScaled W1.W W.toArray ρ, C.rnifsOps.instU U1 + ρ * u,
          vecAddScaled (C.rnifsOps.instX U1) x.toArray ρ)) =ᵈ
      (do
        let W ← $ᵗ (Vector F shape.numAux)
        let u ← $ᵗ F
        let x ← $ᵗ (Vector F shape.numPub)
        contSim u x.toArray (vecAddScaled W1.W W.toArray ρ) (C.rnifsOps.instU U1 + ρ * u)
          (vecAddScaled (C.rnifsOps.instX U1) x.toArray ρ)) := by
    refine EvalDistEq.bind_right _ fun W =>
      EvalDistEq.bind_right _ fun u =>
      EvalDistEq.bind_right _ fun x => ?_
    have hWsz : W.toArray.size ≤ (C.ckGens ck).size := by simp [hAuxCk]
    have hEsz : (C.rnifsOps.computeRandE shape u
        (R1CSShape.assembleRelaxed W.toArray u x.toArray)).size ≤ (C.ckGens ck).size := by
      rw [LawfulRNIFSCurve.computeRandE_eq, Array.size_ofFn]
      exact hConsCk
    have hTsz : (C.rnifsOps.computeCrossTermFast shape (C.rnifsOps.instU U1) u
        (R1CSShape.assembleRelaxed W1.W (C.rnifsOps.instU U1) (C.rnifsOps.instX U1))
        (R1CSShape.assembleRelaxed W.toArray u x.toArray)).size ≤ (C.ckGens ck).size := by
      rw [LawfulRNIFSCurve.computeCrossTermFast_eq, computeCrossTermGeneral_size]
      exact hConsCk
    exact (commitBlindedAffine_hiding hKey hBij W.toArray hWsz).bind fun _ =>
      (commitBlindedAffine_hiding hKey hBij _ hEsz).bind fun _ =>
      (commitBlindedAffine_hiding hKey hBij _ hTsz).bind fun _ => EvalDistEq.rfl
  let φ : Vector F shape.numAux × F × Vector F shape.numPub →
      Vector F shape.numAux × F × Vector F shape.numPub :=
    fun (W, u, x) =>
      (Vector.mk (vecAddScaled W1.W W.toArray ρ)
          (by rw [vecAddScaled_size, hW1sz, W.size_toArray, max_self]),
       C.rnifsOps.instU U1 + ρ * u,
       Vector.mk (vecAddScaled (C.rnifsOps.instX U1) x.toArray ρ)
          (by rw [vecAddScaled_size, hx1, x.size_toArray, max_self]))
  have hφ : Function.Bijective φ :=
    rnifs_mask3_bijective W1.W (C.rnifsOps.instU U1) (C.rnifsOps.instX U1) hW1sz hx1 hρ
  have hprod :
      (do
        let W ← $ᵗ (Vector F shape.numAux)
        let u ← $ᵗ F
        let x ← $ᵗ (Vector F shape.numPub)
        contSim u x.toArray (vecAddScaled W1.W W.toArray ρ) (C.rnifsOps.instU U1 + ρ * u)
          (vecAddScaled (C.rnifsOps.instX U1) x.toArray ρ)) =
      (do
        let s ← $ᵗ (Vector F shape.numAux × F × Vector F shape.numPub)
        let (wStarV, uStar, xStarV) := φ s
        let uRandS := ρ⁻¹ * (uStar - C.rnifsOps.instU U1)
        let xRandS := Array.ofFn (n := shape.numPub) fun i =>
          ρ⁻¹ * (xStarV[i.val] - (C.rnifsOps.instX U1).getD i.val 0)
        contSim uRandS xRandS wStarV.toArray uStar xStarV.toArray) := by
    simp only [SampleableType.uniformSample_prod_eq_bind, bind_assoc, pure_bind]
    refine bind_congr fun W => bind_congr fun u => bind_congr fun x => ?_
    have huEq : ρ⁻¹ * (C.rnifsOps.instU U1 + ρ * u - C.rnifsOps.instU U1) = u := by
      field_simp [hρ]; ring
    have hxEq : (Array.ofFn (n := shape.numPub) fun i =>
        ρ⁻¹ * ((vecAddScaled (C.rnifsOps.instX U1) x.toArray ρ)[i.val]'(by
          rw [vecAddScaled_size, hx1, x.size_toArray, max_self]; exact i.isLt) -
          (C.rnifsOps.instX U1).getD i.val 0)) = x.toArray := by
      refine Array.ext (by simp) fun i hi1 hi2 => ?_
      have hin : i < shape.numPub := by simpa using hi1
      simp only [Array.getElem_ofFn, vecAddScaled_getElem,
        ArrayLemmas.array_getD_eq_getElem x.toArray i 0 (by simp [hin])]
      field_simp [hρ]; ring
    dsimp only [φ]
    simp only [Vector.getElem_mk]
    rw [huEq, hxEq]
  have hstep2 :
      (do
        let s ← $ᵗ (Vector F shape.numAux × F × Vector F shape.numPub)
        let (wStarV, uStar, xStarV) := φ s
        let uRandS := ρ⁻¹ * (uStar - C.rnifsOps.instU U1)
        let xRandS := Array.ofFn (n := shape.numPub) fun i =>
          ρ⁻¹ * (xStarV[i.val] - (C.rnifsOps.instX U1).getD i.val 0)
        contSim uRandS xRandS wStarV.toArray uStar xStarV.toArray) =ᵈ
      (do
        let (wStarV, uStar, xStarV) ← $ᵗ (Vector F shape.numAux × F × Vector F shape.numPub)
        let uRandS := ρ⁻¹ * (uStar - C.rnifsOps.instU U1)
        let xRandS := Array.ofFn (n := shape.numPub) fun i =>
          ρ⁻¹ * (xStarV[i.val] - (C.rnifsOps.instX U1).getD i.val 0)
        contSim uRandS xRandS wStarV.toArray uStar xStarV.toArray) := by
    simpa only [bind_map_left] using
      (SampleableType.map_uniformSample_evalDistEq_of_bijective hφ).bind_left
        (fun (wStarV, uStar, xStarV) =>
          let uRandS := ρ⁻¹ * (uStar - C.rnifsOps.instU U1)
          let xRandS := Array.ofFn (n := shape.numPub) fun i =>
            ρ⁻¹ * (xStarV[i.val] - (C.rnifsOps.instX U1).getD i.val 0)
          contSim uRandS xRandS wStarV.toArray uStar xStarV.toArray)
  have hrhs_unfold :
      (do
        let (wStarV, uStar, xStarV) ← $ᵗ (Vector F shape.numAux × F × Vector F shape.numPub)
        let uRandS := ρ⁻¹ * (uStar - C.rnifsOps.instU U1)
        let xRandS := Array.ofFn (n := shape.numPub) fun i =>
          ρ⁻¹ * (xStarV[i.val] - (C.rnifsOps.instX U1).getD i.val 0)
        contSim uRandS xRandS wStarV.toArray uStar xStarV.toArray) =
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
    simp only [SampleableType.uniformSample_prod_eq_bind, contSim, bind_assoc, pure_bind,
      map_eq_bind_pure_comp, Function.comp_def]
    rfl
  rw [hlhs_unfold, ← hrhs_unfold]
  exact hstep1.trans (hprod ▸ hstep2)

end BellaNova.Nova.Protocol

end
