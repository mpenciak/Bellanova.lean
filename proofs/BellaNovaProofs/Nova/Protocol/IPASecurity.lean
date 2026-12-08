module

public import BellaNovaProofs.Nova.Protocol.Defs
public import BellaNovaProofs.Nova.Protocol.PedersenSecurity

/-!
# Blinded Schnorr ZK-IPA `(2, 5^k, 2)` Extraction & `PerfectHVZK` (`I2c`)

Wave `I2c` specification and proofs: `(2, 5^k, 2)` challenge-tree scalar extractor
(`ipaScalarTreeExtract`), deterministic threshold-tree soundness, `romVerifyIPA` acceptance
characterization, probabilistic interactive knowledge soundness via `Rewinding.thresholdFinder`,
and interactive `PerfectHVZK` (`simIPAInteractive`).
-/

@[expose] public section

namespace BellaNova.Nova.Protocol

open BellaNova BellaNova.Nova OracleComp OracleSpec
open scoped ENNReal


/-- Interactive `(2, 5^k, 2)` threshold tree error `(4k + 1) / (|F| - 1) + 1 / |F|` for `IPACore`. -/
noncomputable def ipaInteractiveError (cardF k : Nat) : ℝ≥0∞ :=
  ((4 * k + 1 : Nat) : ℝ≥0∞) / ((cardF - 1 : Nat) : ℝ≥0∞) + 1 / (cardF : ℝ≥0∞)

/-- Round challenge types `(w ∈ Fˣ, u_0..u_{k-1} ∈ Fˣ, c ∈ F)` of `IPACore` (`k + 2` rounds). -/
def IPAChallengeFamily (F : Type) [FieldModel F] (k : Nat) : Fin (k + 2) → Type :=
  fun i =>
    if i.val == 0 then Fˣ
    else if i.val < k + 1 then Fˣ
    else F

/-- Branching thresholds `(2, 5, ..., 5, 2)` of the `(2, 5^k, 2)` `IPACore` extraction tree. -/
def ipaThresholds (k : Nat) : Fin (k + 2) → Nat :=
  fun i =>
    if i.val == 0 then 2
    else if i.val < k + 1 then 5
    else 2

/-- Select 3 indices in `Fin 5` whose challenges `u` have pairwise-distinct squares `u^2`. -/
def pickThreeDistinctSquares {F : Type} [FieldModel F] (us : Fin 5 → F) :
    Fin 5 × Fin 5 × Fin 5 :=
  let pairs :=
    [(0, 1, 2), (0, 1, 3), (0, 1, 4), (0, 2, 3), (0, 2, 4),
     (0, 3, 4), (1, 2, 3), (1, 2, 4), (1, 3, 4), (2, 3, 4)]
  match pairs.find? fun (a, b, c) =>
      let xa := us a * us a; let xb := us b * us b; let xc := us c * us c
      xa != xb && xa != xc && xb != xc with
  | some p => p
  | none => (0, 1, 2)

/-- Recursive inner halving scalar extractor over rounds `1 .. k + 1` of an IPA `VecTree`
(taking **only** `(c, z1, z2)` and `u_j` scalars, **zero** curve points!). -/
def ipaHalvingScalarExtract {F : Type} [FieldModel F] :
    (rem : Nat) →
    (chal : (Fin (rem + 1) → Nat) → Fin (rem + 1) → F) →
    (resp : (Fin (rem + 1) → Nat) → F × F) →
    Array F × F
  | 0, chal, resp =>
      let p0 : Fin 1 → Nat := fun _ => 0
      let p1 : Fin 1 → Nat := fun _ => 1
      let c0 := chal p0 0; let c1 := chal p1 0
      let (z10, z20) := resp p0; let (z11, z21) := resp p1
      let invDc := (c1 - c0)⁻¹
      (#[(z11 - z10) * invDc], (z21 - z20) * invDc)
  | rem' + 1, chal, resp =>
      let uAt : Fin 5 → F := fun b =>
        chal (fun idx => if idx.val == 0 then b.val else 0) 0
      let (b0, b1, b2) := pickThreeDistinctSquares uAt
      let child (b : Fin 5) : Array F × F :=
        ipaHalvingScalarExtract rem'
          (fun tail r => chal (Fin.cons b.val tail) r.succ)
          (fun tail => resp (Fin.cons b.val tail))
      let (a0, r0) := child b0; let (a1, r1) := child b1; let (a2, r2) := child b2
      let u0 := uAt b0; let u1 := uAt b1; let u2 := uAt b2
      let x0 := u0 * u0; let x1 := u1 * u1; let x2 := u2 * u2
      let (m0, m1, m2) := vdm3Beta x0 x1 x2
      let half := 2 ^ rem'
      let aL := Array.ofFn (n := half) fun i =>
        m0 * u0 * a0.getD i.val 0 + m1 * u1 * a1.getD i.val 0 + m2 * u2 * a2.getD i.val 0
      let aR := Array.ofFn (n := half) fun i =>
        m0 * (u0 * x0) * a0.getD i.val 0 + m1 * (u1 * x1) * a1.getD i.val 0 +
          m2 * (u2 * x2) * a2.getD i.val 0
      let rP := m0 * x0 * r0 + m1 * x1 * r1 + m2 * x2 * r2
      (aL ++ aR, rP)

/-- **Group-free computable `(2, 5^k, 2)` `IPACore` scalar tree extractor (`I2c`, `D18`, `D20`)**:
from `rPoint`, `vEval`, and a `(2, 5^k, 2)` tree of challenges & `(z1, z2)` responses (taking
**zero** curve points as input!), computes either a valid opening `(a, rA)` with
`⟨a, EqPoly.evals rPoint⟩ = vEval` or non-zero `DiscreteLogRelation` coefficients on
`Option (Fin (2 ^ k)) ⊕ Unit → F` (`(G[0..2^k), H, U_ipa)`). -/
def ipaScalarTreeExtract {F : Type} [FieldModel F] (k : Nat)
    (rPoint : Array F) (vEval : F)
    (chalVal : ((i : Fin (k + 2)) → Fin (ipaThresholds k i)) → Fin (k + 2) → F)
    (leafResp : ((i : Fin (k + 2)) → Fin (ipaThresholds k i)) → F × F) :
    (Array F × F) ⊕ (Option (Fin (2 ^ k)) ⊕ Unit → F) :=
  let clampIdx (i : Fin (k + 1)) (n : Nat) : Fin (ipaThresholds k i.succ) :=
    ⟨min n (ipaThresholds k i.succ - 1), by
      dsimp only [ipaThresholds]
      split_ifs <;> omega⟩
  let branch (m : Fin 2) : Array F × F :=
    ipaHalvingScalarExtract k
      (fun p r => chalVal (Fin.cons ⟨m.val, by dsimp [ipaThresholds]; omega⟩
        (fun i => clampIdx i (p i))) r.succ)
      (fun p => leafResp (Fin.cons ⟨m.val, by dsimp [ipaThresholds]; omega⟩
        (fun i => clampIdx i (p i))))
  let pRoot (m : Fin 2) : (i : Fin (k + 2)) → Fin (ipaThresholds k i) :=
    fun i => if hi : i.val = 0 then ⟨m.val, by dsimp [ipaThresholds]; simp [hi]; omega⟩
             else ⟨0, by dsimp [ipaThresholds]; split_ifs <;> omega⟩
  let w0 := chalVal (pRoot 0) 0
  let w1 := chalVal (pRoot 1) 0
  let (a0, r0) := branch 0
  let (a1, r1) := branch 1
  let b := EqPoly.evals rPoint
  let y0 := w0 * (MLE.innerProd a0 b - vEval)
  let y1 := w1 * (MLE.innerProd a1 b - vEval)
  let bigK := 2 ^ k
  if (List.finRange bigK).all (fun i => a0.getD i.val 0 == a1.getD i.val 0) &&
      r0 == r1 && MLE.innerProd a0 b == vEval then
    .inl (a0, r0)
  else
    .inr fun
      | .inl none => r0 - r1
      | .inl (some i) => a0.getD i.val 0 - a1.getD i.val 0
      | .inr () => y0 - y1

/-- Pure algebraic IPA verification predicate on explicit challenges `(w, us, c)` (matching
`IPACore.verifyWith` after Fiat–Shamir transcript replay). -/
def ipaAcceptsAtChallenges {Affine Jacobian Scalar : Type} [PrimeField Scalar]
    (ops : IPACurveOps Affine Jacobian Scalar) (U ckH C : Affine)
    (commitChecked : Array Scalar → Except String Jacobian)
    (rPoint : Array Scalar) (vEval : Scalar)
    (L R : Array Affine) (w : Scalar) (us : Array Scalar)
    (rSchnorr : Affine) (c z1 z2 : Scalar) : Bool :=
  let k := rPoint.size
  if k == 0 || k > 62 || L.size != k || R.size != k || us.size != k || w == 0 ||
      us.any (· == 0) || !ops.affineIsOnCurve U || !ops.affineIsOnCurve ckH ||
      !ops.affineIsOnCurve C || !ops.affineIsOnCurve rSchnorr ||
      !L.all ops.affineIsOnCurve || !R.all ops.affineIsOnCurve then
    false
  else
    let uInvs := batchInvert us
    let b0 := computeFinalB rPoint us uInvs
    let s' := foldGenScalars z1 us uInvs
    match commitChecked s' with
    | .error _ => false
    | .ok gAcc =>
        let uScaled := ops.jacToAffine (ops.affineScalarMul U w)
        let lhsBase := ops.jacAdd (ops.affineScalarMul C c) (ops.affineScalarMul uScaled (c * vEval))
        let lhs := ops.jacAdd (IPACore.verifyLhsLoop ops L R us uInvs c 0 lhsBase)
          (ops.affineToJac rSchnorr)
        let rhs := ops.jacAdd (ops.jacAdd gAcc (ops.affineScalarMul uScaled (z1 * b0)))
          (ops.affineScalarMul ckH z2)
        ops.jacEq lhs rhs

private theorem extract_cons' {α : Type} (a : Array α) {j k : Nat} (h : j < k) (hk : k ≤ a.size) :
    a.extract j k = #[a[j]'(by omega)] ++ a.extract (j + 1) k := by
  refine Array.ext (by simp; omega) fun i hi1 _ => ?_
  rw [Array.getElem_extract]; cases i with
  | zero => simp
  | succ i => rw [Array.getElem_append_right (by simp), Array.getElem_extract]; simp; congr 1; omega

private theorem batchInvert_eq_map_inv' {F : Type} [FieldModel F] (xs : Array F) :
    batchInvert xs = xs.map (·⁻¹) :=
  Array.ext (by simp [batchInvert_size]) fun i hi1 _ => by
    rw [Array.getElem_map]; exact batchInvert_getElem xs (by simpa [batchInvert_size] using hi1)

private theorem toNat_neg_one_smul {F G : Type} [FieldModel F] [AddCommGroup G]
    {P : G} (hord : FieldModel.modulus F • P = 0) :
    (FieldModel.toNat (-1 : F)) • P = -P := by
  have h : (FieldModel.toNat (-1 : F)) • P + (FieldModel.toNat (1 : F)) • P = 0 := by
    rw [← toNat_add_smul hord, neg_add_cancel, FieldModel.toNat_zero, zero_smul]
  rw [FieldModel.toNat_one, one_nsmul] at h
  exact eq_neg_of_add_eq_zero_left h

private theorem sum_fin_two_mul_ipa {M : Type} [AddCommMonoid M] (half : Nat)
    (f : (i : Nat) → i < 2 * half → M) :
    (∑ i : Fin (2 * half), f i.val i.isLt) =
      (∑ i : Fin half, f i.val (by omega)) + (∑ i : Fin half, f (half + i.val) (by omega)) := by
  have h2 : 2 * half = half + half := by omega
  have heq : (∑ i : Fin (2 * half), f i.val i.isLt) =
      ∑ i : Fin (half + half), f i.val (by omega) :=
    Fintype.sum_equiv (finCongr h2) _ _ fun _ => rfl
  rw [heq, Fin.sum_univ_add]; rfl

private theorem extract_append_two_mul_ipa {α : Type} (a : Array α) {half : Nat} (ha : a.size = 2 * half) :
    a.extract 0 half ++ a.extract half (2 * half) = a := by
  refine Array.ext (by simp [ha]) fun i hi1 hi2 => ?_
  have hsz1 : (a.extract 0 half).size = half := by simp [ha]; omega
  by_cases hlt : i < half
  · rw [Array.getElem_append_left (by omega), Array.getElem_extract]; simp
  · rw [Array.getElem_append_right (by omega), Array.getElem_extract]; congr 1; omega

private theorem pickThreeDistinctSquares_spec {F : Type} [FieldModel F]
    {us : Fin 5 → F} (hinj : Function.Injective us) :
    let (a, b, c) := pickThreeDistinctSquares us
    us a * us a ≠ us b * us b ∧ us a * us a ≠ us c * us c ∧ us b * us b ≠ us c * us c := by
  let sq : Fin 5 → F := fun i => us i * us i
  have hle2 : ∀ a : Fin 5, ∃ b : Fin 5, ∀ i : Fin 5, sq i = sq a → i = a ∨ i = b := by
    intro a
    by_cases h : ∃ b : Fin 5, b ≠ a ∧ sq b = sq a
    · obtain ⟨b, hne, hsqb⟩ := h
      refine ⟨b, fun i hi => ?_⟩
      have hi' : us i = us a ∨ us i = -us a := mul_self_eq_mul_self_iff.mp hi
      have hb' : us b = us a ∨ us b = -us a := mul_self_eq_mul_self_iff.mp hsqb
      rcases hb' with hb' | hb'
      · exact absurd (hinj hb') hne
      · rcases hi' with hi' | hi'
        · exact Or.inl (hinj hi')
        · exact Or.inr (hinj (hi'.trans hb'.symm))
    · push Not at h
      exact ⟨a, fun i hi => Or.inl (by_contra fun hne => h i hne hi)⟩
  obtain ⟨a2, ha2⟩ := hle2 0
  have hb_ex : ∃ b : Fin 5, sq b ≠ sq 0 := by
    by_contra h
    push Not at h
    have hall : ∀ i : Fin 5, i = 0 ∨ i = a2 := fun i => ha2 i (h i)
    obtain ⟨j, hj0, hja2⟩ : ∃ j : Fin 5, j ≠ 0 ∧ j ≠ a2 := by
      fin_cases a2 <;> [exact ⟨1, by decide, by decide⟩; exact ⟨2, by decide, by decide⟩;
        exact ⟨1, by decide, by decide⟩; exact ⟨1, by decide, by decide⟩; exact ⟨1, by decide, by decide⟩]
    exact (hall j).elim hj0 hja2
  obtain ⟨b, hsqb⟩ := hb_ex
  obtain ⟨b2, hb2⟩ := hle2 b
  have hc_ex : ∃ c : Fin 5, sq c ≠ sq 0 ∧ sq c ≠ sq b := by
    by_contra h
    push Not at h
    have hall : ∀ i : Fin 5, i = 0 ∨ i = a2 ∨ i = b ∨ i = b2 := fun i => by
      by_cases hi0 : sq i = sq 0
      · rcases ha2 i hi0 with rfl | rfl <;> tauto
      · rcases hb2 i (h i hi0) with rfl | rfl <;> tauto
    have : ∃ j : Fin 5, j ≠ 0 ∧ j ≠ a2 ∧ j ≠ b ∧ j ≠ b2 := by
      fin_cases a2 <;> fin_cases b <;> fin_cases b2 <;> decide
    obtain ⟨j, h1, h2, h3, h4⟩ := this
    rcases hall j with rfl | rfl | rfl | rfl <;> contradiction
  obtain ⟨c, hsqc0, hsqcb⟩ := hc_ex
  have hb0 : b ≠ 0 := fun h => hsqb (congrArg sq h)
  have hc0 : c ≠ 0 := fun h => hsqc0 (congrArg sq h)
  have hcb : c ≠ b := fun h => hsqcb (congrArg sq h)
  let pairs : List (Fin 5 × Fin 5 × Fin 5) :=
    [(0, 1, 2), (0, 1, 3), (0, 1, 4), (0, 2, 3), (0, 2, 4),
     (0, 3, 4), (1, 2, 3), (1, 2, 4), (1, 3, 4), (2, 3, 4)]
  have hlt_mem : ∀ x y z : Fin 5, x < y → y < z → (x, y, z) ∈ pairs := fun x y z hxy hyz => by
    fin_cases x <;> fin_cases y <;> fin_cases z <;> simp_all [pairs]
  let pred : Fin 5 × Fin 5 × Fin 5 → Bool := fun (p, q, r) =>
    let xp := us p * us p; let xq := us q * us q; let xr := us r * us r
    xp != xq && xp != xr && xq != xr
  have hex_good : ∃ t ∈ pairs, pred t = true := by
    by_cases hbc : b < c
    · refine ⟨(0, b, c), hlt_mem 0 b c (Fin.pos_of_ne_zero hb0) hbc, ?_⟩
      simp [pred, sq, hsqb.symm, hsqc0.symm, hsqcb.symm]
    · have hcb_lt : c < b := lt_of_le_of_ne (not_lt.mp hbc) hcb
      refine ⟨(0, c, b), hlt_mem 0 c b (Fin.pos_of_ne_zero hc0) hcb_lt, ?_⟩
      simp [pred, sq, hsqc0.symm, hsqb.symm, hsqcb]
  dsimp only [pickThreeDistinctSquares]
  cases hfind : pairs.find? pred with
  | none =>
    obtain ⟨t, ht_mem, ht_pred⟩ := hex_good
    exact absurd (List.find?_eq_none.mp hfind t ht_mem) (by simp [ht_pred])
  | some p =>
    have hp := List.find?_some hfind
    rcases p with ⟨i0, i1, i2⟩
    simp only [pred, Bool.and_eq_true, bne_iff_ne] at hp
    exact ⟨hp.1.1, hp.1.2, hp.2⟩

private theorem vdm3Beta_eq {F : Type} [FieldModel F]
    {x0 x1 x2 : F} (h01 : x0 ≠ x1) (h02 : x0 ≠ x2) (h12 : x1 ≠ x2) :
    let (m0, m1, m2) := vdm3Beta x0 x1 x2
    m0 + m1 + m2 = 0 ∧ m0 * x0 + m1 * x1 + m2 * x2 = 1 ∧
    m0 * (x0 * x0) + m1 * (x1 * x1) + m2 * (x2 * x2) = 0 := by
  have hd0 : (x0 - x1) * (x0 - x2) ≠ 0 := mul_ne_zero (sub_ne_zero.mpr h01) (sub_ne_zero.mpr h02)
  have hd1 : (x1 - x0) * (x1 - x2) ≠ 0 := mul_ne_zero (sub_ne_zero.mpr h01.symm) (sub_ne_zero.mpr h12)
  have hd2 : (x2 - x0) * (x2 - x1) ≠ 0 := mul_ne_zero (sub_ne_zero.mpr h02.symm) (sub_ne_zero.mpr h12.symm)
  dsimp only [vdm3Beta]
  refine ⟨?_, ?_, ?_⟩ <;> field_simp [hd0, hd1, hd2] <;> ring

private def ipaFoldG {F G : Type} [FieldModel F] [AddCommGroup G] [Module F G]
    (zeroG : G) (g0 : Array G) : (j : Nat) → (Fin j → Fˣ) → Array G
  | 0, _ => g0
  | j + 1, uPref =>
      let prev := ipaFoldG zeroG g0 j (fun t => uPref t.castSucc)
      let half := prev.size / 2
      let u := (uPref ⟨j, Nat.lt_succ_self j⟩).val
      Array.ofFn fun i : Fin half =>
        u⁻¹ • prev.getD i.val zeroG + u • prev.getD (half + i.val) zeroG

private theorem ipaFoldG_size {F G : Type} [FieldModel F] [AddCommGroup G] [Module F G]
    (zeroG : G) (g0 : Array G) (k : Nat) (hg0 : g0.size = 2 ^ k) :
    ∀ (j : Nat) (_hj : j ≤ k) (uPref : Fin j → Fˣ),
      (ipaFoldG zeroG g0 j uPref).size = 2 ^ (k - j) := by
  intro j
  induction j with
  | zero => intro _ _; simpa [ipaFoldG] using hg0
  | succ j' ih =>
    intro hj uPref
    simp only [ipaFoldG, Array.size_ofFn]
    rw [ih (by omega)]
    have hpow : 2 ^ (k - j') = 2 * 2 ^ (k - (j' + 1)) := by
      rw [← Nat.pow_succ']; congr 1; omega
    omega

private theorem ipaFoldG_getElem_succ {F G : Type} [FieldModel F] [AddCommGroup G] [Module F G]
    (zeroG : G) (g0 : Array G) (k j : Nat) (hg0 : g0.size = 2 ^ k) (hj : j + 1 ≤ k)
    (uPref : Fin (j + 1) → Fˣ) (i : Nat) (hi : i < 2 ^ (k - (j + 1))) :
    let prev := ipaFoldG zeroG g0 j (fun t => uPref t.castSucc)
    let half := 2 ^ (k - (j + 1))
    let u := (uPref ⟨j, Nat.lt_succ_self j⟩).val
    (ipaFoldG zeroG g0 (j + 1) uPref)[i]'((ipaFoldG_size zeroG g0 k hg0 (j + 1) hj uPref).symm ▸ hi) =
      u⁻¹ • prev[i]'(by rw [ipaFoldG_size zeroG g0 k hg0 j (by omega)]; exact lt_of_lt_of_le hi (Nat.pow_le_pow_right (by omega) (by omega))) +
      u • prev[half + i]'(by
        rw [ipaFoldG_size zeroG g0 k hg0 j (by omega)]
        rw [show k - j = (k - (j + 1)) + 1 by omega, Nat.pow_succ']
        omega) := by
  intro prev half u
  have hprev_sz : prev.size = 2 * half := by
    dsimp [prev]; rw [ipaFoldG_size zeroG g0 k hg0 j (by omega), show k - j = (k - (j + 1)) + 1 by omega, Nat.pow_succ']
  have hdiv : prev.size / 2 = half := by rw [hprev_sz]; omega
  have hget :
      (ipaFoldG zeroG g0 (j + 1) uPref)[i]'((ipaFoldG_size zeroG g0 k hg0 (j + 1) hj uPref).symm ▸ hi) =
      (Array.ofFn fun i : Fin (prev.size / 2) =>
        u⁻¹ • prev.getD i.val zeroG + u • prev.getD (prev.size / 2 + i.val) zeroG)[i]'(by
          rw [Array.size_ofFn, hdiv]; exact hi) := rfl
  rw [hget, Array.getElem_ofFn]
  simp only [hdiv]
  rw [ArrayLemmas.array_getD_eq_getElem _ i _ (by omega),
    ArrayLemmas.array_getD_eq_getElem _ (half + i) _ (by omega)]

private def ipaFoldB {F : Type} [FieldModel F]
    (b0 : Array F) : (j : Nat) → (Fin j → Fˣ) → Array F
  | 0, _ => b0
  | j + 1, uPref =>
      let prev := ipaFoldB b0 j (fun t => uPref t.castSucc)
      let half := prev.size / 2
      let u := (uPref ⟨j, Nat.lt_succ_self j⟩).val
      IPACore.foldScalarHalves (prev.extract 0 half) (prev.extract half (2 * half)) u⁻¹ u

private theorem ipaFoldB_size {F : Type} [FieldModel F]
    (b0 : Array F) (k : Nat) (hb0 : b0.size = 2 ^ k) :
    ∀ (j : Nat) (_hj : j ≤ k) (uPref : Fin j → Fˣ),
      (ipaFoldB b0 j uPref).size = 2 ^ (k - j) := by
  intro j
  induction j with
  | zero => intro _ _; simpa [ipaFoldB] using hb0
  | succ j' ih =>
    intro hj uPref
    have hprev := ih (by omega) (fun t => uPref t.castSucc)
    have hpow : 2 ^ (k - j') = 2 * 2 ^ (k - (j' + 1)) := by
      rw [← Nat.pow_succ']; congr 1; omega
    dsimp only [ipaFoldB]
    rw [IPACore.foldScalarHalves_size, Array.size_extract, Array.size_extract, hprev, hpow]
    omega

private theorem ipaFoldB_getElem_succ {F : Type} [FieldModel F]
    (b0 : Array F) (k j : Nat) (hb0 : b0.size = 2 ^ k) (hj : j + 1 ≤ k)
    (uPref : Fin (j + 1) → Fˣ) (i : Nat) (hi : i < 2 ^ (k - (j + 1))) :
    let prev := ipaFoldB b0 j (fun t => uPref t.castSucc)
    let half := 2 ^ (k - (j + 1))
    let u := (uPref ⟨j, Nat.lt_succ_self j⟩).val
    (ipaFoldB b0 (j + 1) uPref)[i]'((ipaFoldB_size b0 k hb0 (j + 1) hj uPref).symm ▸ hi) =
      u⁻¹ * prev[i]'(by rw [ipaFoldB_size b0 k hb0 j (by omega)]; exact lt_of_lt_of_le hi (Nat.pow_le_pow_right (by omega) (by omega))) +
      u * prev[half + i]'(by
        rw [ipaFoldB_size b0 k hb0 j (by omega)]
        rw [show k - j = (k - (j + 1)) + 1 by omega, Nat.pow_succ']
        omega) := by
  intro prev half u
  have hprev_sz : prev.size = 2 * half := by
    dsimp [prev]; rw [ipaFoldB_size b0 k hb0 j (by omega), show k - j = (k - (j + 1)) + 1 by omega, Nat.pow_succ']
  have hdiv : prev.size / 2 = half := by rw [hprev_sz]; omega
  have ha_sz : (prev.extract 0 (prev.size / 2)).size = half := by
    rw [hdiv, Array.size_extract, hprev_sz]; omega
  have hb_sz : (prev.extract (prev.size / 2) (2 * (prev.size / 2))).size = half := by
    rw [hdiv, Array.size_extract, hprev_sz]; omega
  have hget :
      (ipaFoldB b0 (j + 1) uPref)[i]'((ipaFoldB_size b0 k hb0 (j + 1) hj uPref).symm ▸ hi) =
      (IPACore.foldScalarHalves (prev.extract 0 (prev.size / 2))
        (prev.extract (prev.size / 2) (2 * (prev.size / 2))) u⁻¹ u)[i]'(by
          rw [IPACore.foldScalarHalves_size, ha_sz, hb_sz, min_self]; exact hi) := rfl
  rw [hget, IPACore.foldScalarHalves_getElem _ _ _ _ (by rw [IPACore.foldScalarHalves_size, ha_sz, hb_sz, min_self]; exact hi)]
  simp only [hdiv, Array.getElem_extract, Nat.zero_add]

private theorem ipaFold_extract_final {F G : Type} [FieldModel F] [AddCommGroup G] [Module F G]
    (zeroG : G) (g0 : Array G) (b0 : Array F) (k : Nat) (hg0 : g0.size = 2 ^ k) (hb0 : b0.size = 2 ^ k)
    (uVec : Fin k → Fˣ) :
    ∀ (rem j : Nat) (_hjk : j + rem = k) (z1 : F),
      (∑ i : Fin (2 ^ rem),
        (foldGenScalars z1
          ((Array.ofFn fun t : Fin k => (uVec t).val).extract j k)
          ((Array.ofFn fun t : Fin k => (uVec t).val⁻¹).extract j k))[i.val]'(by
            rw [foldGenScalars_size, Array.size_extract, Array.size_extract, Array.size_ofFn, Array.size_ofFn, min_self]
            rw [show min k k - j = rem by omega]; exact i.isLt) •
          (ipaFoldG zeroG g0 j (fun t => uVec ⟨t.val, by omega⟩))[i.val]'(by
            rw [ipaFoldG_size zeroG g0 k hg0 j (by omega), show k - j = rem by omega]; exact i.isLt)) =
        z1 • (ipaFoldG zeroG g0 k uVec)[0]'(by rw [ipaFoldG_size zeroG g0 k hg0 k (le_refl k), Nat.sub_self, Nat.pow_zero]; omega) ∧
      MLE.innerProd
        (foldGenScalars (1 : F)
          ((Array.ofFn fun t : Fin k => (uVec t).val).extract j k)
          ((Array.ofFn fun t : Fin k => (uVec t).val⁻¹).extract j k))
        (ipaFoldB b0 j (fun t => uVec ⟨t.val, by omega⟩)) =
        (ipaFoldB b0 k uVec)[0]'(by rw [ipaFoldB_size b0 k hb0 k (le_refl k), Nat.sub_self, Nat.pow_zero]; omega) := by
  intro rem
  induction rem with
  | zero =>
    intro j hjk z1
    have hj : j = k := by omega
    subst j
    have hex1 : (Array.ofFn fun t : Fin k => (uVec t).val).extract k k = #[] :=
      Array.size_eq_zero_iff.mp (by simp)
    have hex2 : (Array.ofFn fun t : Fin k => (uVec t).val⁻¹).extract k k = #[] :=
      Array.size_eq_zero_iff.mp (by simp)
    have hf : ∀ z : F, foldGenScalars z ((Array.ofFn fun t : Fin k => (uVec t).val).extract k k)
        ((Array.ofFn fun t : Fin k => (uVec t).val⁻¹).extract k k) = #[z] := fun z => by
      rw [hex1, hex2]; unfold foldGenScalars foldGenScalarsLoop; simp
    have hb_sz : (ipaFoldB b0 k uVec).size = 1 := by
      rw [ipaFoldB_size b0 k hb0 k (le_refl k), Nat.sub_self, Nat.pow_zero]
    constructor
    · simp only [Nat.pow_zero, Fin.sum_univ_succ, Fin.sum_univ_zero, Fin.val_zero, add_zero, hf z1]
      rfl
    · rw [hf 1, MLE.innerProd_eq_sum_of_size (n := 1) rfl hb_sz]; simp
  | succ rem' ih =>
    intro j hjk z1
    have hj : j < k := by omega
    let us : Array F := Array.ofFn fun t : Fin k => (uVec t).val
    let uInvs : Array F := Array.ofFn fun t : Fin k => (uVec t).val⁻¹
    have hus_sz : us.size = k := Array.size_ofFn
    have hui_sz : uInvs.size = k := Array.size_ofFn
    let uj := (uVec ⟨j, hj⟩).val
    let uInvj := uj⁻¹
    have hexU : us.extract j k = #[uj] ++ us.extract (j + 1) k := by
      simpa [us, uj] using extract_cons' us hj (hus_sz ▸ le_refl k)
    have hexI : uInvs.extract j k = #[uInvj] ++ uInvs.extract (j + 1) k := by
      simpa [uInvs, uInvj, uj] using extract_cons' uInvs hj (hui_sz ▸ le_refl k)
    have hfold_split : ∀ z : F,
        foldGenScalars z (us.extract j k) (uInvs.extract j k) =
          (foldGenScalars z (us.extract (j + 1) k) (uInvs.extract (j + 1) k)).map (uInvj * ·) ++
          (foldGenScalars z (us.extract (j + 1) k) (uInvs.extract (j + 1) k)).map (uj * ·) := fun z => by
      rw [hexU, hexI, foldGenScalars_cons, mul_comm z uInvj, mul_comm z uj,
        foldGenScalars_map_mul, foldGenScalars_map_mul]
    let half := 2 ^ rem'
    have hpow : 2 ^ (rem' + 1) = 2 * half := Nat.pow_succ'
    have hrest_sz : (foldGenScalars z1 (us.extract (j + 1) k) (uInvs.extract (j + 1) k)).size = half := by
      rw [foldGenScalars_size, Array.size_extract, Array.size_extract, hus_sz, hui_sz, min_self]
      rw [show min k k - (j + 1) = rem' by omega]
    have hrest1_sz : (foldGenScalars (1 : F) (us.extract (j + 1) k) (uInvs.extract (j + 1) k)).size = half := by
      rw [foldGenScalars_size, Array.size_extract, Array.size_extract, hus_sz, hui_sz, min_self]
      rw [show min k k - (j + 1) = rem' by omega]
    have hleft_sz : ((foldGenScalars z1 (us.extract (j + 1) k) (uInvs.extract (j + 1) k)).map (uInvj * ·)).size = half := by
      simp [hrest_sz]
    obtain ⟨ihG, ihB⟩ := ih (j + 1) (by omega) z1
    let gPrev := ipaFoldG zeroG g0 j (fun t => uVec ⟨t.val, by omega⟩)
    let gNext := ipaFoldG zeroG g0 (j + 1) (fun t => uVec ⟨t.val, by omega⟩)
    have hgPrev_sz : gPrev.size = 2 * half := by
      dsimp [gPrev]; rw [ipaFoldG_size zeroG g0 k hg0 j (by omega), show k - j = rem' + 1 by omega, hpow]
    have hgNext_sz : gNext.size = half := by
      dsimp [gNext]; rw [ipaFoldG_size zeroG g0 k hg0 (j + 1) (by omega), show k - (j + 1) = rem' by omega]
    constructor
    · rw [← ihG]
      have hcongr :
          (∑ i : Fin (2 ^ (rem' + 1)),
            (foldGenScalars z1 (us.extract j k) (uInvs.extract j k))[i.val]'(by
              rw [foldGenScalars_size, Array.size_extract, Array.size_extract, hus_sz, hui_sz, min_self]
              rw [show min k k - j = rem' + 1 by omega]; exact i.isLt) •
              gPrev[i.val]'(by rw [hgPrev_sz, ← hpow]; exact i.isLt)) =
          ∑ i : Fin (2 * half),
            (foldGenScalars z1 (us.extract j k) (uInvs.extract j k))[i.val]'(by
              rw [foldGenScalars_size, Array.size_extract, Array.size_extract, hus_sz, hui_sz, min_self]
              rw [show min k k - j = rem' + 1 by omega]; omega) •
              gPrev[i.val]'(hgPrev_sz.symm ▸ i.isLt) :=
        Fintype.sum_equiv (finCongr hpow) _ _ fun _ => rfl
      rw [hcongr, sum_fin_two_mul_ipa half (fun i hi =>
        (foldGenScalars z1 (us.extract j k) (uInvs.extract j k))[i]'(by
          rw [foldGenScalars_size, Array.size_extract, Array.size_extract, hus_sz, hui_sz, min_self]
          rw [show min k k - j = rem' + 1 by omega]; omega) •
          gPrev[i]'(hgPrev_sz.symm ▸ hi)), ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      have hgN : gNext[i.val]'(hgNext_sz.symm ▸ i.isLt) =
          uInvj • gPrev[i.val]'(by rw [hgPrev_sz]; omega) +
          uj • gPrev[half + i.val]'(by rw [hgPrev_sz]; omega) := by
        have h := ipaFoldG_getElem_succ zeroG g0 k j hg0 (by omega) (fun t => uVec ⟨t.val, by omega⟩) i.val
          (by rw [show k - (j + 1) = rem' by omega]; exact i.isLt)
        simpa only [Fin.val_castSucc, show k - (j + 1) = rem' by omega] using h
      have hL : (foldGenScalars z1 (us.extract j k) (uInvs.extract j k))[i.val]'(by
            rw [foldGenScalars_size, Array.size_extract, Array.size_extract, hus_sz, hui_sz, min_self]
            rw [show min k k - j = rem' + 1 by omega]; omega) =
          (foldGenScalars z1 (us.extract (j + 1) k) (uInvs.extract (j + 1) k))[i.val]'(by rw [hrest_sz]; exact i.isLt) * uInvj := by
        simp only [hfold_split z1]; rw [Array.getElem_append_left (by omega)]; simp [mul_comm uInvj]
      have hR : (foldGenScalars z1 (us.extract j k) (uInvs.extract j k))[half + i.val]'(by
            rw [foldGenScalars_size, Array.size_extract, Array.size_extract, hus_sz, hui_sz, min_self]
            rw [show min k k - j = rem' + 1 by omega]; omega) =
          (foldGenScalars z1 (us.extract (j + 1) k) (uInvs.extract (j + 1) k))[i.val]'(by rw [hrest_sz]; exact i.isLt) * uj := by
        simp only [hfold_split z1]; rw [Array.getElem_append_right (by omega)]; simp [hleft_sz, mul_comm uj]
      rw [hgN, smul_add, hL, hR, mul_smul, mul_smul]
    · let bPrev := ipaFoldB b0 j (fun t => uVec ⟨t.val, by omega⟩)
      let bNext := ipaFoldB b0 (j + 1) (fun t => uVec ⟨t.val, by omega⟩)
      have hbPrev_sz : bPrev.size = 2 * half := by
        dsimp [bPrev]; rw [ipaFoldB_size b0 k hb0 j (by omega), show k - j = rem' + 1 by omega, hpow]
      have hbNext_sz : bNext.size = half := by
        dsimp [bNext]; rw [ipaFoldB_size b0 k hb0 (j + 1) (by omega), show k - (j + 1) = rem' by omega]
      have hbL_sz : (bPrev.extract 0 half).size = half := by simp [hbPrev_sz]; omega
      have hbR_sz : (bPrev.extract half (2 * half)).size = half := by simp [hbPrev_sz]; omega
      rw [← ihB, hfold_split 1]
      conv_lhs => rhs; rw [(extract_append_two_mul_ipa (ipaFoldB b0 j (fun t => uVec ⟨t.val, by omega⟩)) hbPrev_sz).symm]
      rw [MLE.innerProd_append (by rw [Array.size_map, hrest1_sz, hbL_sz]), MLE.innerProd_map_left, MLE.innerProd_map_left,
        MLE.innerProd_eq_sum_of_size hrest1_sz hbNext_sz,
        MLE.innerProd_eq_sum_of_size hrest1_sz hbL_sz,
        MLE.innerProd_eq_sum_of_size hrest1_sz hbR_sz,
        Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      have hi_lt : i.val < 2 ^ (k - (j + 1)) := by rw [show k - (j + 1) = rem' by omega]; exact i.isLt
      have hbN : bNext[i.val]'(hbNext_sz.symm ▸ i.isLt) =
          uInvj * bPrev[i.val]'(by rw [hbPrev_sz]; omega) +
          uj * bPrev[half + i.val]'(by rw [hbPrev_sz]; omega) := by
        simpa [bNext, bPrev, half, uj, uInvj, show k - (j + 1) = rem' by omega] using
          ipaFoldB_getElem_succ b0 k j hb0 (by omega) (fun t => uVec ⟨t.val, by omega⟩) i.val hi_lt
      simp only [hbN, Array.getElem_extract, Nat.zero_add]; ring

private theorem ipaAcceptsAtChallenges_toG
    {F Comm Jac CK StdInst RelInst G : Type}
    [FieldModel F] [TranscriptField F] [AddCommGroup G]
    [C : LawfulCommitmentCurve F Comm Jac CK StdInst RelInst G]
    {ck : CK} (hKey : LawfulCommitmentKey (C := C) ck)
    (uIpa comm : Comm) (huIpa : C.ipaOps.affineIsOnCurve uIpa = true)
    (rPoint : Array F) (k : Nat) (hk : rPoint.size = k) (hlen : 2 ^ k ≤ (C.ckGens ck).size)
    (vEval : F) (ls rs : Array Comm) (w : Fˣ) (uVec : Fin k → Fˣ) (rS : Comm) (c z1 z2 : F)
    (hacc : ipaAcceptsAtChallenges C.ipaOps uIpa (C.ckH ck) comm (C.commitChecked ck)
      rPoint vEval ls rs w.val (Array.ofFn fun j => (uVec j).val) rS c z1 z2 = true) :
    letI : Module F G := FieldModel.moduleOfOrderDvd hKey.order_dvd
    let g0Init : Array G := Array.ofFn fun i : Fin (2 ^ k) => C.toG ((C.ckGens ck)[i.val]'(lt_of_lt_of_le i.isLt hlen))
    C.ipaOps.affineIsOnCurve comm = true ∧ ls.size = k ∧ rs.size = k ∧
    c • (C.toG comm + (vEval * w.val) • C.toG uIpa +
      ∑ t : Fin k, (((uVec t).val * (uVec t).val) • C.toG (ls.getD t.val C.ipaOps.affineInf) +
        ((uVec t).val⁻¹ * (uVec t).val⁻¹) • C.toG (rs.getD t.val C.ipaOps.affineInf))) + C.toG rS =
      z1 • (ipaFoldG 0 g0Init k uVec)[0]'(by rw [ipaFoldG_size 0 g0Init k (by simp [g0Init]) k (le_refl k), Nat.sub_self, Nat.pow_zero]; omega) +
      (z1 * (ipaFoldB (EqPoly.evals rPoint) k uVec)[0]'(by rw [ipaFoldB_size _ k (by simp [EqPoly.evals_size, hk]) k (le_refl k), Nat.sub_self, Nat.pow_zero]; omega) * w.val) • C.toG uIpa +
      z2 • C.toG (C.ckH ck) := by
  let _ : Module F G := FieldModel.moduleOfOrderDvd hKey.order_dvd
  set us := Array.ofFn fun j : Fin k => (uVec j).val
  dsimp only [ipaAcceptsAtChallenges] at hacc
  rw [hk] at hacc
  have hbadF : (k == 0 || k > 62 || ls.size != k || rs.size != k || us.size != k || w.val == 0 ||
      us.any (· == 0) || !C.ipaOps.affineIsOnCurve uIpa || !C.ipaOps.affineIsOnCurve (C.ckH ck) ||
      !C.ipaOps.affineIsOnCurve comm || !C.ipaOps.affineIsOnCurve rS ||
      !ls.all C.ipaOps.affineIsOnCurve || !rs.all C.ipaOps.affineIsOnCurve) = false := by
    by_contra hbad
    have htrue : (k == 0 || k > 62 || ls.size != k || rs.size != k || us.size != k || w.val == 0 ||
        us.any (· == 0) || !C.ipaOps.affineIsOnCurve uIpa || !C.ipaOps.affineIsOnCurve (C.ckH ck) ||
        !C.ipaOps.affineIsOnCurve comm || !C.ipaOps.affineIsOnCurve rS ||
        !ls.all C.ipaOps.affineIsOnCurve || !rs.all C.ipaOps.affineIsOnCurve) = true :=
      Bool.eq_true_of_not_eq_false hbad
    change (if (k == 0 || k > 62 || ls.size != k || rs.size != k || us.size != k || w.val == 0 ||
        us.any (· == 0) || !C.ipaOps.affineIsOnCurve uIpa || !C.ipaOps.affineIsOnCurve (C.ckH ck) ||
        !C.ipaOps.affineIsOnCurve comm || !C.ipaOps.affineIsOnCurve rS ||
        !ls.all C.ipaOps.affineIsOnCurve || !rs.all C.ipaOps.affineIsOnCurve) = true then false else _) = true at hacc
    rw [htrue] at hacc
    simp at hacc
  have hbadF' := hbadF
  simp only [Bool.or_eq_false_iff, Bool.not_eq_false', bne_eq_false_iff_eq, beq_eq_false_iff_ne] at hbadF'
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hk0, hk62'⟩, hls_sz⟩, hrs_sz⟩, _⟩, _⟩, _⟩, _⟩, _⟩, hcomm_on⟩, hrS_on⟩, hL_all⟩, hR_all⟩ := hbadF'
  let _ := hk0; let _ := hk62'
  have hL_on : ∀ i (hi : i < ls.size), C.ipaOps.affineIsOnCurve ls[i] = true := by
    rw [Array.all_eq_true] at hL_all; exact fun i hi => hL_all i hi
  have hR_on : ∀ i (hi : i < rs.size), C.ipaOps.affineIsOnCurve rs[i] = true := by
    rw [Array.all_eq_true] at hR_all; exact fun i hi => hR_all i hi
  rw [hbadF] at hacc
  simp only [Bool.false_eq_true, ↓reduceIte] at hacc
  set uInvs := batchInvert us
  have huInvs_eq : uInvs = Array.ofFn fun j : Fin k => (uVec j).val⁻¹ := by
    dsimp only [uInvs]; rw [batchInvert_eq_map_inv']
    refine Array.ext (by simp [us]) fun j hj1 _ => ?_
    simp [us]
  have hs'_sz : (foldGenScalars z1 us uInvs).size = 2 ^ k := by
    rw [foldGenScalars_size, huInvs_eq, Array.size_ofFn, Array.size_ofFn, min_self]
  have hcc : C.commitChecked ck (foldGenScalars z1 us uInvs) =
      .ok (C.commit ck (foldGenScalars z1 us uInvs)) :=
    C.commitChecked_eq_commit ck _ (hs'_sz ▸ hlen)
  rw [hcc] at hacc
  dsimp only at hacc
  set uScaled := C.ipaOps.jacToAffine (C.ipaOps.affineScalarMul uIpa w.val)
  have huScaled_on : C.ipaOps.affineIsOnCurve uScaled = true :=
    C.jacToAffine_onCurve _ (C.affineScalarMul_onCurve uIpa w.val huIpa)
  have huScaled_G : C.toG uScaled = w.val • C.toG uIpa := by
    dsimp only [uScaled]
    rw [C.jacToAffine_toG _ (C.affineScalarMul_onCurve uIpa w.val huIpa),
      C.affineScalarMul_toG uIpa w.val huIpa]
    rfl
  set lhsBase := C.ipaOps.jacAdd (C.ipaOps.affineScalarMul comm c) (C.ipaOps.affineScalarMul uScaled (c * vEval))
  have hlhsBase_on : C.isOnJac lhsBase :=
    C.jacAdd_onCurve _ _ (C.affineScalarMul_onCurve comm c hcomm_on)
      (C.affineScalarMul_onCurve uScaled (c * vEval) huScaled_on)
  have hL_on' : ∀ i (hi : i < k), C.ipaOps.affineIsOnCurve (ls[i]'(hls_sz ▸ hi)) = true :=
    fun i hi => hL_on i (hls_sz ▸ hi)
  have hR_on' : ∀ i (hi : i < k), C.ipaOps.affineIsOnCurve (rs[i]'(hrs_sz ▸ hi)) = true :=
    fun i hi => hR_on i (hrs_sz ▸ hi)
  have hu_sz : us.size = k := Array.size_ofFn
  have hui_sz : uInvs.size = k := by simp [huInvs_eq]
  obtain ⟨hlhsNoR_on, hlhsNoR_G⟩ := verifyLhsLoop_spec (C := C) ls rs us uInvs c
    hls_sz hrs_sz hu_sz hui_sz hL_on' hR_on' k 0 (Nat.sub_zero k).symm (Nat.zero_le k) lhsBase hlhsBase_on
  set lhsNoR := IPACore.verifyLhsLoop C.ipaOps ls rs us uInvs c 0 lhsBase
  have hlhs_on : C.isOnJac (C.ipaOps.jacAdd lhsNoR (C.ipaOps.affineToJac rS)) :=
    C.jacAdd_onCurve _ _ hlhsNoR_on (C.affineToJac_onCurve rS hrS_on)
  have hgAcc_on : C.isOnJac (C.commit ck (foldGenScalars z1 us uInvs)) :=
    CommitmentModel.commit_isOnCurve hKey _ (hs'_sz ▸ hlen)
  set b0 := computeFinalB rPoint us uInvs
  have hrhs_on : C.isOnJac (C.ipaOps.jacAdd
      (C.ipaOps.jacAdd (C.commit ck (foldGenScalars z1 us uInvs)) (C.ipaOps.affineScalarMul uScaled (z1 * b0)))
      (C.ipaOps.affineScalarMul (C.ckH ck) z2)) :=
    C.jacAdd_onCurve _ _ (C.jacAdd_onCurve _ _ hgAcc_on
      (C.affineScalarMul_onCurve uScaled (z1 * b0) huScaled_on))
      (C.affineScalarMul_onCurve (C.ckH ck) z2 hKey.h_onCurve)
  have heqG := (C.jacEq_iff _ _ hlhs_on hrhs_on).mp hacc
  rw [C.jacAdd_toG _ _ hlhsNoR_on (C.affineToJac_onCurve rS hrS_on), C.affineToJac_toG rS hrS_on,
    hlhsNoR_G,
    C.jacAdd_toG _ _ (C.affineScalarMul_onCurve comm c hcomm_on)
      (C.affineScalarMul_onCurve uScaled (c * vEval) huScaled_on),
    C.affineScalarMul_toG comm c hcomm_on, C.affineScalarMul_toG uScaled (c * vEval) huScaled_on,
    C.jacAdd_toG _ _ (C.jacAdd_onCurve _ _ hgAcc_on
      (C.affineScalarMul_onCurve uScaled (z1 * b0) huScaled_on))
      (C.affineScalarMul_onCurve (C.ckH ck) z2 hKey.h_onCurve),
    C.jacAdd_toG _ _ hgAcc_on (C.affineScalarMul_onCurve uScaled (z1 * b0) huScaled_on),
    CommitmentModel.commit_toGJ_fin hKey _ hs'_sz hlen,
    C.affineScalarMul_toG uScaled (z1 * b0) huScaled_on,
    C.affineScalarMul_toG (C.ckH ck) z2 hKey.h_onCurve] at heqG
  change c • C.toG comm + (c * vEval) • C.toG uScaled +
      ∑ t : Fin k, ((c * (us[0 + t.val]'(by omega) * us[0 + t.val]'(by omega))) • C.toG (ls[0 + t.val]'(by omega)) +
        (c * (uInvs[0 + t.val]'(by omega) * uInvs[0 + t.val]'(by omega))) • C.toG (rs[0 + t.val]'(by omega))) +
      C.toG rS =
      (∑ i : Fin (2 ^ k), (foldGenScalars z1 us uInvs)[i.val]'(hs'_sz.symm ▸ i.isLt) •
        C.toG ((C.ckGens ck)[i.val]'(lt_of_lt_of_le i.isLt hlen))) +
      (z1 * b0) • C.toG uScaled + z2 • C.toG (C.ckH ck) at heqG
  have hLHS :
      c • C.toG comm + (c * vEval) • C.toG uScaled +
        ∑ t : Fin k, ((c * (us[0 + t.val]'(by omega) * us[0 + t.val]'(by omega))) • C.toG (ls[0 + t.val]'(by omega)) +
          (c * (uInvs[0 + t.val]'(by omega) * uInvs[0 + t.val]'(by omega))) • C.toG (rs[0 + t.val]'(by omega))) =
      c • (C.toG comm + (vEval * w.val) • C.toG uIpa +
        ∑ t : Fin k, (((uVec t).val * (uVec t).val) • C.toG (ls.getD t.val C.ipaOps.affineInf) +
          ((uVec t).val⁻¹ * (uVec t).val⁻¹) • C.toG (rs.getD t.val C.ipaOps.affineInf))) := by
      rw [huScaled_G, smul_add, smul_add, Finset.smul_sum,
        show (c * vEval) • (w.val • C.toG uIpa) = c • ((vEval * w.val) • C.toG uIpa) by
          rw [← mul_smul, ← mul_smul, mul_assoc]]
      congr 1
      refine Finset.sum_congr rfl fun t _ => ?_
      simp only [Nat.zero_add, us, huInvs_eq, Array.getElem_ofFn,
        ArrayLemmas.array_getD_eq_getElem ls t.val _ (hls_sz ▸ t.isLt),
        ArrayLemmas.array_getD_eq_getElem rs t.val _ (hrs_sz ▸ t.isLt),
        smul_add, mul_smul]
  let g0Init : Array G := Array.ofFn fun i : Fin (2 ^ k) => C.toG ((C.ckGens ck)[i.val]'(lt_of_lt_of_le i.isLt hlen))
  have hfold := ipaFold_extract_final (0 : G) g0Init (EqPoly.evals rPoint) k (by simp [g0Init])
    (by simp [EqPoly.evals_size, hk]) uVec k 0 (Nat.zero_add k) z1
  have hexU0 : us.extract 0 k = us := extract_zero_of_size_eq us hu_sz
  have hexI0 : (Array.ofFn fun j : Fin k => (uVec j).val⁻¹).extract 0 k = uInvs := by
    rw [← huInvs_eq]; exact extract_zero_of_size_eq _ (by simp [huInvs_eq])
  have hb0_eq : b0 = (ipaFoldB (EqPoly.evals rPoint) k uVec)[0]'(by
      rw [ipaFoldB_size _ k (by simp [EqPoly.evals_size, hk]) k (le_refl k), Nat.sub_self, Nat.pow_zero]; omega) := by
    rw [← hfold.2, hexU0, hexI0]
    exact (computeFinalB_eq_innerProd_evals (hu_sz.trans hk.symm) (hui_sz.trans hk.symm)).symm
  have hg_eq : (∑ i : Fin (2 ^ k), (foldGenScalars z1 us uInvs)[i.val]'(hs'_sz.symm ▸ i.isLt) •
        C.toG ((C.ckGens ck)[i.val]'(lt_of_lt_of_le i.isLt hlen))) =
      z1 • (ipaFoldG (0 : G) g0Init k uVec)[0]'(by
        rw [ipaFoldG_size 0 g0Init k (by simp [g0Init]) k (le_refl k), Nat.sub_self, Nat.pow_zero]; omega) := by
    rw [← hfold.1]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp [ipaFoldG, g0Init, us, hexU0, hexI0, huInvs_eq]
  refine ⟨hcomm_on, hls_sz, hrs_sz, ?_⟩
  rw [← hLHS, heqG, hg_eq, hb0_eq, huScaled_G, ← mul_smul]

private def ipaJoinTail {F : Type} [FieldModel F] (k j rem : Nat) (hjk : j + rem = k)
    (m : Fin 2) (uIdx : Fin j → Fin 5) (tail : Fin (rem + 1) → Nat) :
    (i : Fin (k + 2)) → Fin (ipaThresholds k i) :=
  fun i =>
    have hi := i.isLt
    if h0 : i.val = 0 then ⟨m.val, by dsimp [ipaThresholds]; simp [h0]; omega⟩
    else if hj : i.val ≤ j then
      have hu := (uIdx ⟨i.val - 1, by omega⟩).isLt
      ⟨(uIdx ⟨i.val - 1, by omega⟩).val, by dsimp [ipaThresholds]; simp only [beq_iff_eq]; split_ifs <;> omega⟩
    else
      let n := tail ⟨i.val - 1 - j, by omega⟩
      ⟨min n (ipaThresholds k i - 1), by dsimp [ipaThresholds]; simp only [beq_iff_eq]; split_ifs <;> omega⟩

private theorem ipaJoinTail_zero {F : Type} [FieldModel F] (k : Nat) (m : Fin 2)
    (tail : Fin (k + 1) → Nat) :
    let clampIdx : (i : Fin (k + 1)) → Nat → Fin (ipaThresholds k i.succ) := fun i n =>
      ⟨min n (ipaThresholds k i.succ - 1), by dsimp only [ipaThresholds]; split_ifs <;> omega⟩
    ipaJoinTail (F := F) k 0 k (Nat.zero_add k) m Fin.elim0 tail =
      Fin.cons ⟨m.val, by dsimp [ipaThresholds]; omega⟩ (fun i => clampIdx i (tail i)) := by
  intro clampIdx
  funext i
  cases i using Fin.cases with
  | zero => simp [ipaJoinTail]
  | succ i' =>
    have h0 : i'.succ.val ≠ 0 := by simp
    have hj : ¬ i'.succ.val ≤ 0 := by simp
    dsimp only [ipaJoinTail]
    simp [clampIdx]

private theorem ipaJoinTail_snoc {F : Type} [FieldModel F] (k j rem' : Nat)
    (hjk : j + (rem' + 1) = k) (m : Fin 2) (uIdx : Fin j → Fin 5) (b : Fin 5)
    (tail' : Fin (rem' + 1) → Nat) :
    ipaJoinTail (F := F) k (j + 1) rem' (by omega) m (Fin.snoc uIdx b) tail' =
      ipaJoinTail (F := F) k j (rem' + 1) hjk m uIdx (Fin.cons b.val tail') := by
  funext i
  have hi := i.isLt
  by_cases h0 : i.val = 0
  · simp [ipaJoinTail, h0]
  · by_cases hle : i.val ≤ j
    · have hle' : i.val ≤ j + 1 := by omega
      simp only [ipaJoinTail, h0, ↓reduceDIte, hle', hle]
      apply Fin.ext; dsimp only
      have hsn : (⟨i.val - 1, by omega⟩ : Fin (j + 1)) = (⟨i.val - 1, by omega⟩ : Fin j).castSucc := rfl
      rw [hsn, Fin.snoc_castSucc]
    · by_cases heq : i.val = j + 1
      · have hle' : i.val ≤ j + 1 := by omega
        have hth : ipaThresholds k i = 5 := by
          dsimp [ipaThresholds]; simp [h0, show i.val < k + 1 by omega]
        simp only [ipaJoinTail, h0, ↓reduceDIte, hle', hle]
        apply Fin.ext
        have hsnoc : Fin.snoc (α := fun _ => Fin 5) uIdx b (⟨i.val - 1, by have : i.val ≤ j + 1 := hle'; omega⟩ : Fin (j + 1)) = b := by
          have hlast : (⟨i.val - 1, by have : i.val ≤ j + 1 := hle'; omega⟩ : Fin (j + 1)) = Fin.last j := Fin.ext (by dsimp; omega)
          rw [hlast]; exact Fin.snoc_last (α := fun _ => Fin 5) b uIdx
        have hcons : Fin.cons (α := fun _ => Nat) b.val tail' ⟨i.val - 1 - j, by have := i.isLt; have := hjk; omega⟩ = b.val := by
          have hzero : (⟨i.val - 1 - j, by have := i.isLt; have := hjk; omega⟩ : Fin ((rem' + 1) + 1)) = 0 :=
            Fin.ext (by dsimp; omega)
          rw [hzero]; exact Fin.cons_zero (α := fun _ => Nat) b.val tail'
        dsimp only
        rw [hsnoc, hcons, hth]
        have hb := b.isLt; omega
      · have hle' : ¬ i.val ≤ j + 1 := by omega
        simp only [ipaJoinTail, h0, ↓reduceDIte, hle', hle]
        apply Fin.ext
        dsimp only
        have hidx : (⟨i.val - 1 - j, by have := i.isLt; have := hjk; omega⟩ : Fin ((rem' + 1) + 1)) =
            Fin.succ ⟨i.val - 1 - (j + 1), by have := i.isLt; have := hjk; omega⟩ := by
          ext; dsimp; omega
        rw [hidx, Fin.cons_succ]

private theorem ipaHalving_hb_alg {F : Type} [Field F] (m u a bL bR w : F) (hu : u ≠ 0) :
    m * (u * u) * (a * (u⁻¹ * bL + u * bR) * w) =
    (m * u * a * bL + m * (u * (u * u)) * a * bR) * w := by
  have hlin : u * u * u⁻¹ = u := mul_inv_cancel_right₀ hu u
  calc m * (u * u) * (a * (u⁻¹ * bL + u * bR) * w)
      = (m * (u * u * u⁻¹) * a * bL + m * (u * (u * u)) * a * bR) * w := by ring
    _ = (m * u * a * bL + m * (u * (u * u)) * a * bR) * w := by rw [hlin]

private theorem ipaHalvingExtract_base_step
    {F G : Type} [Field F] [AddCommGroup G] [Module F G]
    {P_lhs R gK U H : G} {bK wVal c0 c1 z10 z20 z11 z21 : F}
    (hc01 : c0 ≠ c1)
    (heq0 : c0 • P_lhs + R = z10 • gK + (z10 * bK * wVal) • U + z20 • H)
    (heq1 : c1 • P_lhs + R = z11 • gK + (z11 * bK * wVal) • U + z21 • H) :
    P_lhs = ((z11 - z10) * (c1 - c0)⁻¹) • gK +
      (((z11 - z10) * (c1 - c0)⁻¹) * bK * wVal) • U +
      ((z21 - z20) * (c1 - c0)⁻¹) • H := by
  have hsub := congrArg₂ (· - ·) heq1 heq0
  have hL : (c1 • P_lhs + R) - (c0 • P_lhs + R) = (c1 - c0) • P_lhs := by
    rw [add_sub_add_right_eq_sub, sub_smul]
  have hR : (z11 • gK + (z11 * bK * wVal) • U + z21 • H) -
      (z10 • gK + (z10 * bK * wVal) • U + z20 • H) =
      (z11 - z10) • gK + ((z11 - z10) * bK * wVal) • U + (z21 - z20) • H := by
    rw [sub_smul, sub_smul, show (z11 - z10) * bK * wVal = z11 * bK * wVal - z10 * bK * wVal by ring, sub_smul]
    abel
  rw [hL, hR] at hsub
  have hinv : (c1 - c0)⁻¹ * (c1 - c0) = 1 := inv_mul_cancel₀ (sub_ne_zero.mpr hc01.symm)
  have hscaled := congrArg ((c1 - c0)⁻¹ • ·) hsub
  rw [← mul_smul, hinv, one_smul, smul_add, smul_add, ← mul_smul, ← mul_smul, ← mul_smul] at hscaled
  rw [hscaled,
    show (c1 - c0)⁻¹ * (z11 - z10) = (z11 - z10) * (c1 - c0)⁻¹ by ring,
    show (c1 - c0)⁻¹ * ((z11 - z10) * bK * wVal) = ((z11 - z10) * (c1 - c0)⁻¹) * bK * wVal by ring,
    show (c1 - c0)⁻¹ * (z21 - z20) = (z21 - z20) * (c1 - c0)⁻¹ by ring]

private theorem ipaHalvingExtract_combine_3
    {F G : Type} [FieldModel F] [AddCommGroup G] [Module F G]
    {half rem' : Nat} (hpow : 2 ^ (rem' + 1) = 2 * half)
    {Pj Lj Rj U H : G} {wVal : F}
    {gCur : Array G} {bCur : Array F}
    (hgCur_sz : gCur.size = 2 * half) (hbCur_sz : bCur.size = 2 * half)
    {m0 m1 m2 u0 u1 u2 x0 x1 x2 r0 r1 r2 : F}
    {a0 a1 a2 : Array F}
    (ha0_sz : a0.size = half) (ha1_sz : a1.size = half) (ha2_sz : a2.size = half)
    (hx0 : x0 = u0 * u0) (hx1 : x1 = u1 * u1) (hx2 : x2 = u2 * u2)
    (hu0 : u0 ≠ 0) (hu1 : u1 ≠ 0) (hu2 : u2 ≠ 0)
    (hm_sum0 : m0 + m1 + m2 = 0)
    (hm_sum1 : m0 * x0 + m1 * x1 + m2 * x2 = 1)
    (hm_sum2 : m0 * (x0 * x0) + m1 * (x1 * x1) + m2 * (x2 * x2) = 0)
    (hs0 : (m0 * (u0 * u0)) • (Pj + ((u0 * u0) • Lj + (u0⁻¹ * u0⁻¹) • Rj)) =
      (∑ i : Fin half, ((m0 * u0 * a0.getD i.val 0) • gCur[i.val]'(by rw [hgCur_sz]; omega) +
        (m0 * (u0 * (u0 * u0)) * a0.getD i.val 0) • gCur[half + i.val]'(by rw [hgCur_sz]; omega))) +
      ((∑ i : Fin half, ((m0 * u0 * a0.getD i.val 0) * bCur[i.val]'(by rw [hbCur_sz]; omega) +
        (m0 * (u0 * (u0 * u0)) * a0.getD i.val 0) * bCur[half + i.val]'(by rw [hbCur_sz]; omega))) * wVal) • U +
      (m0 * (u0 * u0) * r0) • H)
    (hs1 : (m1 * (u1 * u1)) • (Pj + ((u1 * u1) • Lj + (u1⁻¹ * u1⁻¹) • Rj)) =
      (∑ i : Fin half, ((m1 * u1 * a1.getD i.val 0) • gCur[i.val]'(by rw [hgCur_sz]; omega) +
        (m1 * (u1 * (u1 * u1)) * a1.getD i.val 0) • gCur[half + i.val]'(by rw [hgCur_sz]; omega))) +
      ((∑ i : Fin half, ((m1 * u1 * a1.getD i.val 0) * bCur[i.val]'(by rw [hbCur_sz]; omega) +
        (m1 * (u1 * (u1 * u1)) * a1.getD i.val 0) * bCur[half + i.val]'(by rw [hbCur_sz]; omega))) * wVal) • U +
      (m1 * (u1 * u1) * r1) • H)
    (hs2 : (m2 * (u2 * u2)) • (Pj + ((u2 * u2) • Lj + (u2⁻¹ * u2⁻¹) • Rj)) =
      (∑ i : Fin half, ((m2 * u2 * a2.getD i.val 0) • gCur[i.val]'(by rw [hgCur_sz]; omega) +
        (m2 * (u2 * (u2 * u2)) * a2.getD i.val 0) • gCur[half + i.val]'(by rw [hgCur_sz]; omega))) +
      ((∑ i : Fin half, ((m2 * u2 * a2.getD i.val 0) * bCur[i.val]'(by rw [hbCur_sz]; omega) +
        (m2 * (u2 * (u2 * u2)) * a2.getD i.val 0) * bCur[half + i.val]'(by rw [hbCur_sz]; omega))) * wVal) • U +
      (m2 * (u2 * u2) * r2) • H) :
    let aL := Array.ofFn (n := half) fun i => m0 * u0 * a0.getD i.val 0 + m1 * u1 * a1.getD i.val 0 + m2 * u2 * a2.getD i.val 0
    let aR := Array.ofFn (n := half) fun i => m0 * (u0 * x0) * a0.getD i.val 0 + m1 * (u1 * x1) * a1.getD i.val 0 + m2 * (u2 * x2) * a2.getD i.val 0
    let rP := m0 * x0 * r0 + m1 * x1 * r1 + m2 * x2 * r2
    (aL ++ aR).size = 2 ^ (rem' + 1) ∧
    Pj = (∑ i : Fin (2 ^ (rem' + 1)), (aL ++ aR).getD i.val 0 • gCur[i.val]'(by rw [hgCur_sz, ← hpow]; exact i.isLt)) +
      (MLE.innerProd (aL ++ aR) bCur * wVal) • U + rP • H := by
  intro aL aR rP
  have hL_scale : ∀ (m_b u_b : F) (hu_nz : u_b ≠ 0),
      (m_b * (u_b * u_b)) • (Pj + ((u_b * u_b) • Lj + (u_b⁻¹ * u_b⁻¹) • Rj)) =
        (m_b * (u_b * u_b)) • Pj + (m_b * ((u_b * u_b) * (u_b * u_b))) • Lj + m_b • Rj := by
    intro m_b u_b hu_nz
    rw [smul_add _ Pj, smul_add _ ((u_b * u_b) • Lj), ← mul_smul, ← mul_smul,
      show (m_b * (u_b * u_b)) * (u_b⁻¹ * u_b⁻¹) = m_b by field_simp [hu_nz], mul_assoc m_b]
    abel
  have htotal := congrArg₂ (· + ·) (congrArg₂ (· + ·) hs0 hs1) hs2
  have htotL :
      (m0 * (u0 * u0)) • (Pj + ((u0 * u0) • Lj + (u0⁻¹ * u0⁻¹) • Rj)) +
      (m1 * (u1 * u1)) • (Pj + ((u1 * u1) • Lj + (u1⁻¹ * u1⁻¹) • Rj)) +
      (m2 * (u2 * u2)) • (Pj + ((u2 * u2) • Lj + (u2⁻¹ * u2⁻¹) • Rj)) = Pj := by
    rw [hL_scale m0 u0 hu0, hL_scale m1 u1 hu1, hL_scale m2 u2 hu2, ← hx0, ← hx1, ← hx2]
    have hagg : ((m0 * x0) • Pj + (m0 * (x0 * x0)) • Lj + m0 • Rj) +
        ((m1 * x1) • Pj + (m1 * (x1 * x1)) • Lj + m1 • Rj) +
        ((m2 * x2) • Pj + (m2 * (x2 * x2)) • Lj + m2 • Rj) =
        (m0 * x0 + m1 * x1 + m2 * x2) • Pj +
        (m0 * (x0 * x0) + m1 * (x1 * x1) + m2 * (x2 * x2)) • Lj +
        (m0 + m1 + m2) • Rj := by
      simp only [add_smul]; abel
    rw [hagg, hm_sum0, hm_sum1, hm_sum2, one_smul, zero_smul, zero_smul, add_zero, add_zero]
  rw [htotL, ← hx0, ← hx1, ← hx2] at htotal
  have haLR_sz : (aL ++ aR).size = 2 ^ (rem' + 1) := by
    simp [aL, aR, hpow]; omega
  have hg_all :
      (∑ i : Fin (2 ^ (rem' + 1)), (aL ++ aR).getD i.val 0 •
        gCur[i.val]'(by rw [hgCur_sz, ← hpow]; exact i.isLt)) =
      (∑ i : Fin half, ((m0 * u0 * a0.getD i.val 0) • gCur[i.val]'(by rw [hgCur_sz]; omega) +
        (m0 * (u0 * x0) * a0.getD i.val 0) • gCur[half + i.val]'(by rw [hgCur_sz]; omega))) +
      (∑ i : Fin half, ((m1 * u1 * a1.getD i.val 0) • gCur[i.val]'(by rw [hgCur_sz]; omega) +
        (m1 * (u1 * x1) * a1.getD i.val 0) • gCur[half + i.val]'(by rw [hgCur_sz]; omega))) +
      (∑ i : Fin half, ((m2 * u2 * a2.getD i.val 0) • gCur[i.val]'(by rw [hgCur_sz]; omega) +
        (m2 * (u2 * x2) * a2.getD i.val 0) • gCur[half + i.val]'(by rw [hgCur_sz]; omega))) := by
    have hcongr :
        (∑ i : Fin (2 ^ (rem' + 1)), (aL ++ aR).getD i.val 0 •
          gCur[i.val]'(by rw [hgCur_sz, ← hpow]; exact i.isLt)) =
        ∑ i : Fin (2 * half), (aL ++ aR).getD i.val 0 •
          gCur[i.val]'(hgCur_sz.symm ▸ i.isLt) :=
      Fintype.sum_equiv (finCongr hpow) _ _ fun _ => rfl
    rw [hcongr, sum_fin_two_mul_ipa half (fun i hi => (aL ++ aR).getD i 0 • gCur[i]'(hgCur_sz.symm ▸ hi)),
      ← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    have haL_i : (aL ++ aR).getD i.val 0 =
        m0 * u0 * a0.getD i.val 0 + m1 * u1 * a1.getD i.val 0 + m2 * u2 * a2.getD i.val 0 := by
      rw [ArrayLemmas.array_getD_eq_getElem (aL ++ aR) i.val 0 (by simp [aL, aR]; omega),
        Array.getElem_append_left (by simp [aL])]; simp [aL]
    have haR_i : (aL ++ aR).getD (half + i.val) 0 =
        m0 * (u0 * x0) * a0.getD i.val 0 + m1 * (u1 * x1) * a1.getD i.val 0 + m2 * (u2 * x2) * a2.getD i.val 0 := by
      rw [ArrayLemmas.array_getD_eq_getElem (aL ++ aR) (half + i.val) 0 (by simp [aL, aR]),
        Array.getElem_append_right (by simp [aL])]; simp [aL, aR]
    rw [haL_i, haR_i]
    simp only [add_smul]; abel
  have hb_all :
      (MLE.innerProd (aL ++ aR) bCur * wVal) • U =
      ((∑ i : Fin half, ((m0 * u0 * a0.getD i.val 0) * bCur[i.val]'(by rw [hbCur_sz]; omega) +
          (m0 * (u0 * x0) * a0.getD i.val 0) * bCur[half + i.val]'(by rw [hbCur_sz]; omega))) * wVal) • U +
      ((∑ i : Fin half, ((m1 * u1 * a1.getD i.val 0) * bCur[i.val]'(by rw [hbCur_sz]; omega) +
          (m1 * (u1 * x1) * a1.getD i.val 0) * bCur[half + i.val]'(by rw [hbCur_sz]; omega))) * wVal) • U +
      ((∑ i : Fin half, ((m2 * u2 * a2.getD i.val 0) * bCur[i.val]'(by rw [hbCur_sz]; omega) +
          (m2 * (u2 * x2) * a2.getD i.val 0) * bCur[half + i.val]'(by rw [hbCur_sz]; omega))) * wVal) • U := by
    have haL_sz : aL.size = half := by simp [aL]
    have haR_sz : aR.size = half := by simp [aR]
    have hbL_sz : (bCur.extract 0 half).size = half := by simp [hbCur_sz]; omega
    have hbR_sz : (bCur.extract half (2 * half)).size = half := by simp [hbCur_sz]; omega
    rw [← add_smul, ← add_smul, ← add_mul, ← add_mul]
    congr 2
    conv_lhs => rhs; rw [(extract_append_two_mul_ipa bCur hbCur_sz).symm]
    rw [MLE.innerProd_append (by simp [haL_sz, hbL_sz]),
      MLE.innerProd_eq_sum_of_size haL_sz hbL_sz, MLE.innerProd_eq_sum_of_size haR_sz hbR_sz,
      ← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [aL, aR, Array.getElem_ofFn, Array.getElem_extract, Nat.zero_add]; ring
  have hr_all : rP • H = (m0 * x0 * r0) • H + (m1 * x1 * r1) • H + (m2 * x2 * r2) • H := by
    simp only [rP, add_smul]
  refine ⟨haLR_sz, ?_⟩
  rw [htotal, hg_all, hb_all, hr_all]
  abel

private theorem ipaHalvingScalarExtract_sound
    {F Comm Jac CK StdInst RelInst G : Type}
    [FieldModel F] [TranscriptField F] [AddCommGroup G]
    [C : LawfulCommitmentCurve F Comm Jac CK StdInst RelInst G]
    {ck : CK} (hKey : LawfulCommitmentKey (C := C) ck)
    (uIpa comm : Comm) (huIpa : C.ipaOps.affineIsOnCurve uIpa = true)
    (rPoint : Array F) (k : Nat) (hk : rPoint.size = k) (hlen : 2 ^ k ≤ (C.ckGens ck).size)
    (vEval : F)
    (proverLR : Fˣ → (j : Fin k) → (Fin j.val → Fˣ) → Comm × Comm)
    (proverSchnorr : Fˣ → (Fin k → Fˣ) → Comm)
    (proverResp : Fˣ → (Fin k → Fˣ) → F → F × F)
    (tree : Rewinding.VecTree (IPAChallengeFamily F k) (ipaThresholds k))
    (hStruct : tree.IsStructured (fun _ ch => Function.Injective ch))
    (hAcc : ∀ path : (i : Fin (k + 2)) → Fin (ipaThresholds k i),
      let ch := tree.leaf path
      let w : Fˣ := cast (by simp [IPAChallengeFamily]) (ch ⟨0, by omega⟩)
      let uVec : Fin k → Fˣ := fun j =>
        cast (by dsimp [IPAChallengeFamily]; simp [Nat.succ_lt_succ j.isLt])
          (ch ⟨j.val + 1, by omega⟩)
      let c : F := cast (by dsimp [IPAChallengeFamily]; simp) (ch ⟨k + 1, by omega⟩)
      let ls := Array.ofFn fun j : Fin k => (proverLR w j (fun i => uVec ⟨i.val, lt_trans i.isLt j.isLt⟩)).1
      let rs := Array.ofFn fun j : Fin k => (proverLR w j (fun i => uVec ⟨i.val, lt_trans i.isLt j.isLt⟩)).2
      let rS := proverSchnorr w uVec
      let (z1, z2) := proverResp w uVec c
      ipaAcceptsAtChallenges C.ipaOps uIpa (C.ckH ck) comm (C.commitChecked ck) rPoint vEval
        ls rs w.val (Array.ofFn fun j => (uVec j).val) rS c z1 z2 = true) :
    letI : Module F G := FieldModel.moduleOfOrderDvd hKey.order_dvd
    let toF : (i : Fin (k + 2)) → IPAChallengeFamily F k i → F := fun i x =>
      if h0 : i.val == 0 then (cast (by simp [IPAChallengeFamily, h0]) x : Fˣ).val
      else if hk1 : i.val < k + 1 then (cast (by simp [IPAChallengeFamily, h0, hk1]) x : Fˣ).val
      else cast (by simp [IPAChallengeFamily, h0, hk1]) x
    let leafResp := fun path =>
      let ch := tree.leaf path
      let w : Fˣ := cast (by simp [IPAChallengeFamily]) (ch ⟨0, by omega⟩)
      let uVec : Fin k → Fˣ := fun j =>
        cast (by dsimp [IPAChallengeFamily]; simp [Nat.succ_lt_succ j.isLt])
          (ch ⟨j.val + 1, by omega⟩)
      let c : F := cast (by dsimp [IPAChallengeFamily]; simp) (ch ⟨k + 1, by omega⟩)
      proverResp w uVec c
    let g0Init : Array G := Array.ofFn fun i : Fin (2 ^ k) => C.toG ((C.ckGens ck)[i.val]'(lt_of_lt_of_le i.isLt hlen))
    ∀ (rem j : Nat) (hjk : j + rem = k) (m : Fin 2) (uIdx : Fin j → Fin 5),
      let path := ipaJoinTail (F := F) k j rem hjk m uIdx
      let ch0 := tree.leaf (path (fun _ => 0))
      let w : Fˣ := cast (by simp [IPAChallengeFamily]) (ch0 ⟨0, by omega⟩)
      let uPref : Fin j → Fˣ := fun t =>
        cast (by dsimp [IPAChallengeFamily]; simp [Nat.succ_lt_succ (show t.val < k by omega)])
          (ch0 ⟨t.val + 1, by omega⟩)
      let (aOut, rOut) := ipaHalvingScalarExtract rem
        (fun tail r => toF ⟨j + 1 + r.val, by omega⟩ (tree.leaf (path tail) ⟨j + 1 + r.val, by omega⟩))
        (fun tail => leafResp (path tail))
      aOut.size = 2 ^ rem ∧
      C.toG comm + (vEval * w.val) • C.toG uIpa +
        ∑ t : Fin j, (((uPref t).val * (uPref t).val) •
            C.toG (proverLR w ⟨t.val, by omega⟩ (fun s => uPref ⟨s.val, lt_trans s.isLt t.isLt⟩)).1 +
          ((uPref t).val⁻¹ * (uPref t).val⁻¹) •
            C.toG (proverLR w ⟨t.val, by omega⟩ (fun s => uPref ⟨s.val, lt_trans s.isLt t.isLt⟩)).2) =
        (∑ i : Fin (2 ^ rem), aOut.getD i.val 0 •
          (ipaFoldG 0 g0Init j uPref)[i.val]'(by rw [ipaFoldG_size 0 g0Init k (by simp [g0Init]) j (by omega), show k - j = rem by omega]; exact i.isLt)) +
        (MLE.innerProd aOut (ipaFoldB (EqPoly.evals rPoint) j uPref) * w.val) • C.toG uIpa +
        rOut • C.toG (C.ckH ck) := by
  let _ : Module F G := FieldModel.moduleOfOrderDvd hKey.order_dvd
  intro toF leafResp g0Init rem
  induction rem with
  | zero =>
    intro j hjk m uIdx
    have hj : j = k := by omega
    subst j
    let path := ipaJoinTail (F := F) k k 0 hjk m uIdx
    let p0 := path (fun _ => 0)
    let p1 := path (fun _ => 1)
    have hcausal01 : ∀ s : Fin (k + 2), s ≤ ⟨k, by omega⟩ → p0 s = p1 s := fun s hs => by
      have hs0 : s.val ≤ k := hs
      simp only [p0, p1, path, ipaJoinTail]
      by_cases h0 : s.val = 0
      · simp [h0]
      · simp [h0, hs0]
    have hp1_upd : p1 = Function.update p0 ⟨k + 1, by omega⟩ ⟨1, by dsimp [ipaThresholds]; simp⟩ := by
      funext s
      by_cases heq : s = ⟨k + 1, by omega⟩
      · have hsu : s = ⟨k + 1, by omega⟩ := heq
        have h0 : ¬ k + 1 = 0 := by omega
        have hk1 : ¬ k + 1 ≤ k := by omega
        rw [hsu, Function.update_self]
        dsimp only [p1, path, ipaJoinTail]
        simp [hk1, ipaThresholds]
      · have hs : s ≤ ⟨k, by omega⟩ := by
          change s.val ≤ k
          have : s.val ≠ k + 1 := fun h => heq (Fin.ext h)
          omega
        rw [Function.update_of_ne heq, ← hcausal01 s hs]
    have hw_eq : cast (by simp [IPAChallengeFamily]) (tree.leaf p1 ⟨0, by omega⟩) =
        (cast (by simp [IPAChallengeFamily]) (tree.leaf p0 ⟨0, by omega⟩) : Fˣ) := by
      congr 1; exact (tree.causal p0 p1 ⟨0, by omega⟩ (fun s hs => hcausal01 s (le_trans hs (by change 0 ≤ k; omega)))).symm
    have hu_eq : (fun j : Fin k => (cast (by dsimp [IPAChallengeFamily]; simp [Nat.succ_lt_succ j.isLt])
          (tree.leaf p1 ⟨j.val + 1, by omega⟩) : Fˣ)) =
        fun j : Fin k => cast (by dsimp [IPAChallengeFamily]; simp [Nat.succ_lt_succ j.isLt])
          (tree.leaf p0 ⟨j.val + 1, by omega⟩) := by
      funext t; congr 1
      exact (tree.causal p0 p1 ⟨t.val + 1, by omega⟩ (fun s hs => hcausal01 s (le_trans hs (by change t.val + 1 ≤ k; omega)))).symm
    let w : Fˣ := cast (by simp [IPAChallengeFamily]) (tree.leaf p0 ⟨0, by omega⟩)
    let uVec : Fin k → Fˣ := fun t =>
      cast (by dsimp [IPAChallengeFamily]; simp [Nat.succ_lt_succ t.isLt]) (tree.leaf p0 ⟨t.val + 1, by omega⟩)
    let ls := Array.ofFn fun t : Fin k => (proverLR w t (fun i => uVec ⟨i.val, lt_trans i.isLt t.isLt⟩)).1
    let rs := Array.ofFn fun t : Fin k => (proverLR w t (fun i => uVec ⟨i.val, lt_trans i.isLt t.isLt⟩)).2
    let rS := proverSchnorr w uVec
    let c0 : F := cast (by dsimp [IPAChallengeFamily]; simp) (tree.leaf p0 ⟨k + 1, by omega⟩)
    let c1 : F := cast (by dsimp [IPAChallengeFamily]; simp) (tree.leaf p1 ⟨k + 1, by omega⟩)
    rcases hpr0 : proverResp w uVec c0 with ⟨z10, z20⟩
    rcases hpr1 : proverResp w uVec c1 with ⟨z11, z21⟩
    have hc01 : c0 ≠ c1 := by
      intro hc
      have hleaf : tree.leaf p0 ⟨k + 1, by omega⟩ = tree.leaf p1 ⟨k + 1, by omega⟩ := by
        simpa [c0, c1] using hc
      have hupd0 : p0 = Function.update p0 ⟨k + 1, by omega⟩ (p0 ⟨k + 1, by omega⟩) :=
        (Function.update_eq_self ⟨k + 1, by omega⟩ p0).symm
      have hsib : tree.siblings p0 ⟨k + 1, by omega⟩ (p0 ⟨k + 1, by omega⟩) =
          tree.siblings p0 ⟨k + 1, by omega⟩ ⟨1, by dsimp [ipaThresholds]; simp⟩ := by
        dsimp [Rewinding.VecTree.siblings]
        rw [← hupd0, ← hp1_upd]; exact hleaf
      have hinj := hStruct p0 ⟨k + 1, by omega⟩ hsib
      have h0v : (p0 ⟨k + 1, by omega⟩).val = 0 := by
        have h0' : ¬ k + 1 = 0 := by omega
        have hk1' : ¬ k + 1 ≤ k := by omega
        simp [p0, path, ipaJoinTail, hk1']
      have h1v := congrArg Fin.val hinj
      dsimp only at h1v
      omega
    have hacc0 := hAcc p0
    dsimp only at hacc0
    rw [hpr0] at hacc0
    dsimp only at hacc0
    have hG0 := ipaAcceptsAtChallenges_toG hKey uIpa comm huIpa rPoint k hk hlen vEval ls rs w uVec rS c0 z10 z20 hacc0
    let w1 : Fˣ := cast (by simp [IPAChallengeFamily]) (tree.leaf p1 ⟨0, by omega⟩)
    let uVec1 : Fin k → Fˣ := fun t =>
      cast (by dsimp [IPAChallengeFamily]; simp [Nat.succ_lt_succ t.isLt]) (tree.leaf p1 ⟨t.val + 1, by omega⟩)
    let ls1 := Array.ofFn fun t : Fin k => (proverLR w1 t (fun i => uVec1 ⟨i.val, lt_trans i.isLt t.isLt⟩)).1
    let rs1 := Array.ofFn fun t : Fin k => (proverLR w1 t (fun i => uVec1 ⟨i.val, lt_trans i.isLt t.isLt⟩)).2
    let rS1 := proverSchnorr w1 uVec1
    have hw1_eq : w1 = w := hw_eq
    have hu1_eq : uVec1 = uVec := hu_eq
    have hpr1' : proverResp w1 uVec1 c1 = (z11, z21) := by rw [hw1_eq, hu1_eq]; exact hpr1
    have hacc1 := hAcc p1
    dsimp only at hacc1
    rw [hpr1'] at hacc1
    dsimp only at hacc1
    have hG1 := ipaAcceptsAtChallenges_toG hKey uIpa comm huIpa rPoint k hk hlen vEval ls1 rs1 w1 uVec1 rS1 c1 z11 z21 hacc1
    have hls1_eq : ls1 = ls := by simp [ls1, ls, hw1_eq, hu1_eq]
    have hrs1_eq : rs1 = rs := by simp [rs1, rs, hw1_eq, hu1_eq]
    have hrS1_eq : rS1 = rS := by simp [rS1, rS, hw1_eq, hu1_eq]
    have hG1_eq := hG1.2.2.2
    rw [hw1_eq, hu1_eq, hls1_eq, hrs1_eq, hrS1_eq] at hG1_eq
    have hbase := ipaHalvingExtract_base_step hc01 hG0.2.2.2 hG1_eq
    have hc0_eq : toF ⟨k + 1 + (0 : Fin 1).val, by omega⟩ (tree.leaf (ipaJoinTail (F := F) k k 0 hjk m uIdx fun _ => 0) ⟨k + 1 + (0 : Fin 1).val, by omega⟩) = c0 := by
      dsimp only [toF, c0, p0, path]; simp
    have hc1_eq : toF ⟨k + 1 + (0 : Fin 1).val, by omega⟩ (tree.leaf (ipaJoinTail (F := F) k k 0 hjk m uIdx fun _ => 1) ⟨k + 1 + (0 : Fin 1).val, by omega⟩) = c1 := by
      dsimp only [toF, c1, p1, path]; simp
    have hlr_get : ∀ t : Fin k,
        ls.getD t.val C.ipaOps.affineInf = (proverLR w ⟨t.val, by omega⟩ (fun s => uVec ⟨s.val, lt_trans s.isLt t.isLt⟩)).1 ∧
        rs.getD t.val C.ipaOps.affineInf = (proverLR w ⟨t.val, by omega⟩ (fun s => uVec ⟨s.val, lt_trans s.isLt t.isLt⟩)).2 := fun t => by
      rw [ArrayLemmas.array_getD_eq_getElem ls t.val _ (by simp [ls]),
        ArrayLemmas.array_getD_eq_getElem rs t.val _ (by simp [rs])]
      simp [ls, rs]
    have hresp0 : leafResp (ipaJoinTail (F := F) k k 0 hjk m uIdx fun _ => 0) = (z10, z20) := hpr0
    have hresp1 : leafResp (ipaJoinTail (F := F) k k 0 hjk m uIdx fun _ => 1) = (z11, z21) := hpr1'
    dsimp only [ipaHalvingScalarExtract]
    rw [show (fun _ : Fin 1 => (0 : Nat)) = fun _ => 0 from rfl, hresp0, hresp1, hc0_eq, hc1_eq]
    dsimp only
    refine ⟨rfl, ?_⟩
    have hb_sz : (ipaFoldB (EqPoly.evals rPoint) k uVec).size = 1 := by
      rw [ipaFoldB_size _ k (by simp [EqPoly.evals_size, hk]) k (le_refl k), Nat.sub_self, Nat.pow_zero]
    have h1_sz : (#[(z11 - z10) * (c1 - c0)⁻¹]).size = 1 := Array.size_singleton
    simp only [Nat.pow_zero, Fin.sum_univ_succ, Fin.sum_univ_zero, Fin.val_zero, add_zero]
    rw [MLE.innerProd_eq_sum_of_size h1_sz hb_sz]
    simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, Fin.val_zero, add_zero]
    rw [ArrayLemmas.array_getD_eq_getElem _ 0 0 (by simp)]
    simp only [Array.getElem_singleton]
    rw [show (∑ t : Fin k, (((uVec t).val * (uVec t).val) • C.toG (proverLR w ⟨t.val, by omega⟩ (fun s => uVec ⟨s.val, lt_trans s.isLt t.isLt⟩)).1 +
        ((uVec t).val⁻¹ * (uVec t).val⁻¹) • C.toG (proverLR w ⟨t.val, by omega⟩ (fun s => uVec ⟨s.val, lt_trans s.isLt t.isLt⟩)).2)) =
      ∑ t : Fin k, (((uVec t).val * (uVec t).val) • C.toG (ls.getD t.val C.ipaOps.affineInf) +
        ((uVec t).val⁻¹ * (uVec t).val⁻¹) • C.toG (rs.getD t.val C.ipaOps.affineInf)) from
      Finset.sum_congr rfl fun t _ => by rw [(hlr_get t).1, (hlr_get t).2]]
    change C.toG comm + (vEval * w.val) • C.toG uIpa +
        ∑ t : Fin k, (((uVec t).val * (uVec t).val) • C.toG (ls.getD t.val C.ipaOps.affineInf) +
          ((uVec t).val⁻¹ * (uVec t).val⁻¹) • C.toG (rs.getD t.val C.ipaOps.affineInf)) =
      ((z11 - z10) * (c1 - c0)⁻¹) • (ipaFoldG (0 : G) g0Init k uVec)[0]'(by rw [ipaFoldG_size 0 g0Init k (by simp [g0Init]) k (le_refl k), Nat.sub_self, Nat.pow_zero]; omega) +
      (((z11 - z10) * (c1 - c0)⁻¹) * (ipaFoldB (EqPoly.evals rPoint) k uVec)[0]'(by rw [ipaFoldB_size _ k (by simp [EqPoly.evals_size, hk]) k (le_refl k), Nat.sub_self, Nat.pow_zero]; omega) * w.val) • C.toG uIpa +
      ((z21 - z20) * (c1 - c0)⁻¹) • C.toG (C.ckH ck)
    exact hbase
  | succ rem' ih =>
    intro j hjk m uIdx
    let path := ipaJoinTail (F := F) k j (rem' + 1) hjk m uIdx
    let ch0 := tree.leaf (path (fun _ => 0))
    let w : Fˣ := cast (by simp [IPAChallengeFamily]) (ch0 ⟨0, by omega⟩)
    let uPref : Fin j → Fˣ := fun t =>
      cast (by dsimp [IPAChallengeFamily]; simp [Nat.succ_lt_succ (show t.val < k by omega)])
        (ch0 ⟨t.val + 1, by omega⟩)
    let uAt : Fin 5 → F := fun b =>
      toF ⟨j + 1, by omega⟩ (tree.leaf (path (fun idx => if idx.val == 0 then b.val else 0)) ⟨j + 1, by omega⟩)
    have hjk' : j + 1 < k + 1 := by omega
    have huAt_sib : ∀ b : Fin 5,
        uAt b = (cast (by dsimp [IPAChallengeFamily]; simp [Nat.succ_lt_succ (show j < k by omega)])
          (tree.siblings (path (fun _ => 0)) ⟨j + 1, by omega⟩ ⟨b.val, by dsimp [ipaThresholds]; simp [show j + 1 < k + 1 by omega]⟩) : Fˣ).val := fun b => by
      have hcausal : ∀ s : Fin (k + 2), s ≤ ⟨j + 1, by omega⟩ →
          path (fun idx => if idx.val == 0 then b.val else 0) s =
          Function.update (path (fun _ => 0)) ⟨j + 1, by omega⟩ ⟨b.val, by dsimp [ipaThresholds]; simp [show j + 1 < k + 1 by omega]⟩ s := by
        intro s hs
        by_cases heq : s = ⟨j + 1, by omega⟩
        · have hsu : s = ⟨j + 1, by omega⟩ := heq
          have h0 : ¬ j + 1 = 0 := by omega
          have hle : ¬ j + 1 ≤ j := by omega
          have hth : ipaThresholds k ⟨j + 1, by omega⟩ = 5 := by
            dsimp [ipaThresholds]; simp [show j + 1 < k + 1 by omega]
          rw [hsu, Function.update_self]
          simp only [path, ipaJoinTail, h0, ↓reduceDIte, hle]
          apply Fin.ext
          dsimp only
          simp only [show (j + 1 - 1 - j == 0) = true from beq_iff_eq.mpr (by omega), ↓reduceIte, hth]
          have hb := b.isLt; omega
        · have hs' : s.val ≤ j := by
            have : s.val ≠ j + 1 := fun h => heq (Fin.ext h)
            have : s.val ≤ j + 1 := hs
            omega
          rw [Function.update_of_ne heq]
          simp only [path, ipaJoinTail]
          by_cases h0 : s.val = 0 <;> simp [h0, hs']
      have hl := tree.causal _ _ ⟨j + 1, by omega⟩ hcausal
      dsimp only [uAt, Rewinding.VecTree.siblings, toF]
      have hne0 : ((⟨j + 1, by omega⟩ : Fin (k + 2)).val == 0) = false := by simp
      have hlt : (⟨j + 1, by omega⟩ : Fin (k + 2)).val < k + 1 := by simp; omega
      simp only [hne0, Bool.false_eq_true, ↓reduceDIte, hlt, hl]
    have huAt_inj : Function.Injective uAt := fun b1 b2 hb => by
      rw [huAt_sib b1, huAt_sib b2] at hb
      have h1 := Units.ext hb
      have h2 : tree.siblings (path (fun _ => 0)) ⟨j + 1, by omega⟩
          ⟨b1.val, by dsimp [ipaThresholds]; simp [show j + 1 < k + 1 by omega]⟩ =
        tree.siblings (path (fun _ => 0)) ⟨j + 1, by omega⟩
          ⟨b2.val, by dsimp [ipaThresholds]; simp [show j + 1 < k + 1 by omega]⟩ := by
        simpa using h1
      have h3 := hStruct (path (fun _ => 0)) ⟨j + 1, by omega⟩ h2
      exact Fin.ext (by simpa using congrArg Fin.val h3)
    obtain ⟨hb01_sq, hb02_sq, hb12_sq⟩ := pickThreeDistinctSquares_spec huAt_inj
    let b0 := (pickThreeDistinctSquares uAt).1
    let b1 := (pickThreeDistinctSquares uAt).2.1
    let b2 := (pickThreeDistinctSquares uAt).2.2
    let u0 := uAt b0; let u1 := uAt b1; let u2 := uAt b2
    let x0 := u0 * u0; let x1 := u1 * u1; let x2 := u2 * u2
    obtain ⟨hm_sum0, hm_sum1, hm_sum2⟩ := vdm3Beta_eq hb01_sq hb02_sq hb12_sq
    let m0 := (vdm3Beta x0 x1 x2).1; let m1 := (vdm3Beta x0 x1 x2).2.1; let m2 := (vdm3Beta x0 x1 x2).2.2
    let half := 2 ^ rem'
    have hpow : 2 ^ (rem' + 1) = 2 * half := Nat.pow_succ'
    let gCur := ipaFoldG (0 : G) g0Init j uPref
    let bCur := ipaFoldB (EqPoly.evals rPoint) j uPref
    have hgCur_sz : gCur.size = 2 * half := by
      dsimp [gCur]; rw [ipaFoldG_size 0 g0Init k (by simp [g0Init]) j (by omega), show k - j = rem' + 1 by omega, hpow]
    have hbCur_sz : bCur.size = 2 * half := by
      dsimp [bCur]; rw [ipaFoldB_size _ k (by simp [EqPoly.evals_size, hk]) j (by omega), show k - j = rem' + 1 by omega, hpow]
    let childFn : Fin 5 → Array F × F := fun b =>
      ipaHalvingScalarExtract rem'
        (fun tail r => toF ⟨j + 1 + r.succ.val, by omega⟩ (tree.leaf (path (Fin.cons b.val tail)) ⟨j + 1 + r.succ.val, by omega⟩))
        (fun tail => leafResp (path (Fin.cons b.val tail)))
    have hbranch : ∀ b : Fin 5,
        let a_b := (childFn b).1
        let r_b := (childFn b).2
        let u_b : Fˣ := cast (by dsimp [IPAChallengeFamily]; simp [Nat.succ_lt_succ (show j < k by omega)])
          (tree.leaf (ipaJoinTail (F := F) k (j + 1) rem' (by omega) m (Fin.snoc uIdx b) (fun _ => 0)) ⟨j + 1, by omega⟩)
        let uPref_b : Fin (j + 1) → Fˣ := Fin.snoc uPref u_b
        a_b.size = half ∧ u_b.val = uAt b ∧
        C.toG comm + (vEval * w.val) • C.toG uIpa +
          (∑ t : Fin j, (((uPref t).val * (uPref t).val) •
              C.toG (proverLR w ⟨t.val, by omega⟩ (fun s => uPref ⟨s.val, lt_trans s.isLt t.isLt⟩)).1 +
            ((uPref t).val⁻¹ * (uPref t).val⁻¹) •
              C.toG (proverLR w ⟨t.val, by omega⟩ (fun s => uPref ⟨s.val, lt_trans s.isLt t.isLt⟩)).2)) +
          ((uAt b * uAt b) • C.toG (proverLR w ⟨j, by omega⟩ uPref).1 +
            ((uAt b)⁻¹ * (uAt b)⁻¹) • C.toG (proverLR w ⟨j, by omega⟩ uPref).2) =
          (∑ i : Fin half, a_b.getD i.val 0 •
            (ipaFoldG (0 : G) g0Init (j + 1) uPref_b)[i.val]'(by rw [ipaFoldG_size 0 g0Init k (by simp [g0Init]) (j + 1) (by omega), show k - (j + 1) = rem' by omega]; exact i.isLt)) +
          (MLE.innerProd a_b (ipaFoldB (EqPoly.evals rPoint) (j + 1) uPref_b) * w.val) • C.toG uIpa +
          r_b • C.toG (C.ckH ck) := by
      intro b
      have hsnoc_path : ∀ tail, ipaJoinTail (F := F) k (j + 1) rem' (by omega) m (Fin.snoc uIdx b) tail = path (Fin.cons b.val tail) :=
        fun tail => ipaJoinTail_snoc k j rem' hjk m uIdx b tail
      have h_toF_eq : ∀ {i1 i2 : Fin (k + 2)} {p1 p2}, i1 = i2 → p1 = p2 →
          toF i1 (tree.leaf p1 i1) = toF i2 (tree.leaf p2 i2) := by
        rintro _ _ _ _ rfl rfl; rfl
      have hchild_eq : childFn b =
          ipaHalvingScalarExtract rem'
            (fun tail r => toF ⟨(j + 1) + 1 + r.val, by omega⟩
              (tree.leaf (ipaJoinTail (F := F) k (j + 1) rem' (by omega) m (Fin.snoc uIdx b) tail) ⟨(j + 1) + 1 + r.val, by omega⟩))
            (fun tail => leafResp (ipaJoinTail (F := F) k (j + 1) rem' (by omega) m (Fin.snoc uIdx b) tail)) := by
        dsimp only [childFn]
        congr 1 <;> funext tail
        · funext r
          exact h_toF_eq (Fin.ext (by dsimp; omega)) (hsnoc_path tail).symm
        · rw [hsnoc_path tail]
      have hih := ih (j + 1) (by omega) m (Fin.snoc uIdx b)
      dsimp only at hih
      rw [← hchild_eq] at hih
      rcases hih with ⟨ha_sz, heq_b⟩
      let p_b0 := ipaJoinTail (F := F) k (j + 1) rem' (by omega) m (Fin.snoc uIdx b) (fun _ => 0)
      have hcausal_j : ∀ s : Fin (k + 2), s ≤ ⟨j, by omega⟩ → p_b0 s = path (fun _ => 0) s := fun s hs => by
        have hs' : s.val ≤ j := hs
        by_cases h0 : s.val = 0
        · simp [p_b0, path, ipaJoinTail, h0]
        · simp only [p_b0, path, ipaJoinTail, h0, ↓reduceDIte, show s.val ≤ j + 1 by omega, hs']
          congr 1
          have hsn : (⟨s.val - 1, by omega⟩ : Fin (j + 1)) = (⟨s.val - 1, by omega⟩ : Fin j).castSucc := rfl
          rw [hsn]
          exact congrArg Fin.val (Fin.snoc_castSucc (α := fun _ => Fin 5) b uIdx ⟨s.val - 1, by omega⟩)
      have hw_b : (cast (by simp [IPAChallengeFamily]) (tree.leaf p_b0 ⟨0, by omega⟩) : Fˣ) = w := by
        congr 1; exact tree.causal p_b0 (path (fun _ => 0)) ⟨0, by omega⟩ fun s hs => hcausal_j s (le_trans hs (by change 0 ≤ j; omega))
      let u_b : Fˣ := cast (by dsimp [IPAChallengeFamily]; simp [Nat.succ_lt_succ (show j < k by omega)])
        (tree.leaf p_b0 ⟨j + 1, by omega⟩)
      have hu_b_val : u_b.val = uAt b := by
        have hcausal_b : ∀ s : Fin (k + 2), s ≤ ⟨j + 1, by omega⟩ →
            p_b0 s = path (fun idx => if idx.val == 0 then b.val else 0) s := fun s hs => by
          dsimp only [p_b0]
          rw [hsnoc_path (fun _ => 0)]
          by_cases h0 : s.val = 0
          · simp [path, ipaJoinTail, h0]
          · by_cases hle : s.val ≤ j
            · simp [path, ipaJoinTail, h0, hle]
            · have heq : s.val = j + 1 := by change s.val ≤ j + 1 at hs; omega
              simp only [path, ipaJoinTail, h0, ↓reduceDIte, hle]
              apply Fin.ext
              dsimp only
              have hcons0 : Fin.cons (n := rem' + 1) (α := fun _ => Nat) b.val (fun _ : Fin (rem' + 1) => 0)
                  ⟨s.val - 1 - j, by have := hjk; omega⟩ = b.val := by
                have h0s : (⟨s.val - 1 - j, by have := hjk; omega⟩ : Fin ((rem' + 1) + 1)) = 0 :=
                  Fin.ext (by dsimp; omega)
                rw [h0s]; exact Fin.cons_zero (α := fun _ => Nat) b.val (fun _ : Fin (rem' + 1) => 0)
              rw [hcons0]
              simp only [show (s.val - 1 - j == 0) = true from beq_iff_eq.mpr (by omega), ↓reduceIte]
        have hl := tree.causal p_b0 _ ⟨j + 1, by omega⟩ hcausal_b
        dsimp only [u_b, uAt, toF]
        have hne0 : ((⟨j + 1, by omega⟩ : Fin (k + 2)).val == 0) = false := by simp
        have hlt : (⟨j + 1, by omega⟩ : Fin (k + 2)).val < k + 1 := by simp; omega
        simp only [hne0, Bool.false_eq_true, ↓reduceDIte, hlt, hl]
      have huPref_b_eq : (fun t : Fin (j + 1) =>
          (cast (by dsimp [IPAChallengeFamily]; simp [Nat.succ_lt_succ (show t.val < k by omega)])
            (tree.leaf p_b0 ⟨t.val + 1, by omega⟩) : Fˣ)) = Fin.snoc (α := fun _ => Fˣ) uPref u_b := by
        funext t
        cases t using Fin.lastCases with
        | cast t' =>
          rw [Fin.snoc_castSucc]; congr 1
          exact tree.causal p_b0 (path (fun _ => 0)) ⟨t'.val + 1, by omega⟩ fun s hs =>
            hcausal_j s (le_trans hs (by change t'.val + 1 ≤ j; omega))
        | last => rw [Fin.snoc_last]; rfl
      have hw_b' : (cast (by simp [IPAChallengeFamily]) (tree.leaf (ipaJoinTail (F := F) k (j + 1) rem' (by omega) m (Fin.snoc uIdx b) fun _ => 0) ⟨0, by omega⟩) : Fˣ) = w := hw_b
      have hu_pt : ∀ t : Fin (j + 1),
          (cast (by dsimp [IPAChallengeFamily]; simp [Nat.succ_lt_succ (show t.val < k by omega)])
            (tree.leaf (ipaJoinTail (F := F) k (j + 1) rem' (by omega) m (Fin.snoc uIdx b) fun _ => 0) ⟨t.val + 1, by omega⟩) : Fˣ) =
          Fin.snoc (α := fun _ => Fˣ) uPref u_b t :=
        fun t => congrFun huPref_b_eq t
      have hu_fun : (fun t : Fin (j + 1) =>
          (cast (by dsimp [IPAChallengeFamily]; simp [Nat.succ_lt_succ (show t.val < k by omega)])
            (tree.leaf (ipaJoinTail (F := F) k (j + 1) rem' (by omega) m (Fin.snoc uIdx b) fun _ => 0) ⟨t.val + 1, by omega⟩) : Fˣ)) =
          Fin.snoc (α := fun _ => Fˣ) uPref u_b :=
        funext hu_pt
      rw [hw_b', hu_fun] at heq_b
      have ht_eq : ∀ {j1 j2 : Fin k} {g1 : Fin j1.val → Fˣ} {g2 : Fin j2.val → Fˣ},
          j1 = j2 → (∀ s (h1 : s < j1.val) (h2 : s < j2.val), g1 ⟨s, h1⟩ = g2 ⟨s, h2⟩) →
          proverLR w j1 g1 = proverLR w j2 g2 := by
        rintro j1 _ g1 g2 rfl hg
        congr 1; funext s; exact hg s.val s.isLt s.isLt
      have hL_eq :
          C.toG comm + (vEval * w.val) • C.toG uIpa +
            (∑ t : Fin j, (((uPref t).val * (uPref t).val) •
                C.toG (proverLR w ⟨t.val, by omega⟩ (fun s => uPref ⟨s.val, lt_trans s.isLt t.isLt⟩)).1 +
              ((uPref t).val⁻¹ * (uPref t).val⁻¹) •
                C.toG (proverLR w ⟨t.val, by omega⟩ (fun s => uPref ⟨s.val, lt_trans s.isLt t.isLt⟩)).2)) +
            ((uAt b * uAt b) • C.toG (proverLR w ⟨j, by omega⟩ uPref).1 +
              ((uAt b)⁻¹ * (uAt b)⁻¹) • C.toG (proverLR w ⟨j, by omega⟩ uPref).2) =
          C.toG comm + (vEval * w.val) • C.toG uIpa +
            ∑ t : Fin (j + 1),
              (((cast (by dsimp [IPAChallengeFamily]; simp [Nat.succ_lt_succ (show t.val < k by omega)])
                  (tree.leaf (ipaJoinTail (F := F) k (j + 1) rem' (by omega) m (Fin.snoc uIdx b) fun _ => 0) ⟨t.val + 1, by omega⟩) : Fˣ).val *
                (cast (by dsimp [IPAChallengeFamily]; simp [Nat.succ_lt_succ (show t.val < k by omega)])
                  (tree.leaf (ipaJoinTail (F := F) k (j + 1) rem' (by omega) m (Fin.snoc uIdx b) fun _ => 0) ⟨t.val + 1, by omega⟩) : Fˣ).val) •
                C.toG (proverLR w ⟨t.val, by omega⟩
                  (fun s => cast (by dsimp [IPAChallengeFamily]; simp [Nat.succ_lt_succ (show s.val < k by omega)])
                    (tree.leaf (ipaJoinTail (F := F) k (j + 1) rem' (by omega) m (Fin.snoc uIdx b) fun _ => 0) ⟨s.val + 1, by omega⟩))).1 +
              ((cast (by dsimp [IPAChallengeFamily]; simp [Nat.succ_lt_succ (show t.val < k by omega)])
                  (tree.leaf (ipaJoinTail (F := F) k (j + 1) rem' (by omega) m (Fin.snoc uIdx b) fun _ => 0) ⟨t.val + 1, by omega⟩) : Fˣ).val⁻¹ *
                (cast (by dsimp [IPAChallengeFamily]; simp [Nat.succ_lt_succ (show t.val < k by omega)])
                  (tree.leaf (ipaJoinTail (F := F) k (j + 1) rem' (by omega) m (Fin.snoc uIdx b) fun _ => 0) ⟨t.val + 1, by omega⟩) : Fˣ).val⁻¹) •
                C.toG (proverLR w ⟨t.val, by omega⟩
                  (fun s => cast (by dsimp [IPAChallengeFamily]; simp [Nat.succ_lt_succ (show s.val < k by omega)])
                    (tree.leaf (ipaJoinTail (F := F) k (j + 1) rem' (by omega) m (Fin.snoc uIdx b) fun _ => 0) ⟨s.val + 1, by omega⟩))).2) := by
        rw [add_assoc _ (∑ t : Fin j, _), Fin.sum_univ_castSucc]
        congr 1; congr 1
        · refine Finset.sum_congr rfl fun t _ => ?_
          have huv : (cast (by dsimp [IPAChallengeFamily]; simp [show t.val < k by have := t.isLt; omega])
              (tree.leaf (ipaJoinTail (F := F) k (j + 1) rem' (by omega) m (Fin.snoc uIdx b) fun _ => 0) ⟨t.castSucc.val + 1, by omega⟩) : Fˣ) = uPref t := by
            rw [hu_pt t.castSucc, Fin.snoc_castSucc]
          have hpr : proverLR w ⟨t.val, by omega⟩ (fun s => uPref ⟨s.val, lt_trans s.isLt t.isLt⟩) =
              proverLR w ⟨t.castSucc.val, by omega⟩ (fun s => cast (by dsimp [IPAChallengeFamily]; simp [Nat.succ_lt_succ (show s.val < k by omega)])
                (tree.leaf (ipaJoinTail (F := F) k (j + 1) rem' (by omega) m (Fin.snoc uIdx b) fun _ => 0) ⟨s.val + 1, by omega⟩)) :=
            ht_eq (Fin.ext (by simp)) fun s hs1 hs2 => by
              rw [hu_pt ⟨s, lt_trans (by simpa using hs2) t.castSucc.isLt⟩]
              exact (Fin.snoc_castSucc (α := fun _ => Fˣ) u_b uPref ⟨s, Nat.lt_trans hs1 t.isLt⟩).symm
          rw [huv, hpr]
        · have huv : (cast (by dsimp [IPAChallengeFamily]; simp [show j < k by omega])
              (tree.leaf (ipaJoinTail (F := F) k (j + 1) rem' (by omega) m (Fin.snoc uIdx b) fun _ => 0) ⟨(Fin.last j).val + 1, by omega⟩) : Fˣ) = u_b := by
            rw [hu_pt (Fin.last j), Fin.snoc_last]
          have hpr : proverLR w ⟨j, by omega⟩ uPref =
              proverLR w ⟨(Fin.last j).val, by omega⟩ (fun s => cast (by dsimp [IPAChallengeFamily]; simp [Nat.succ_lt_succ (show s.val < k by omega)])
                (tree.leaf (ipaJoinTail (F := F) k (j + 1) rem' (by omega) m (Fin.snoc uIdx b) fun _ => 0) ⟨s.val + 1, by omega⟩)) :=
            ht_eq (Fin.ext (by simp)) fun s hs1 hs2 => by
              rw [hu_pt ⟨s, lt_trans (by simpa using hs2) (Fin.last j).isLt⟩]
              exact (Fin.snoc_castSucc (α := fun _ => Fˣ) u_b uPref ⟨s, hs1⟩).symm
          rw [huv, hu_b_val, hpr]
      have heq_b' := hL_eq.trans heq_b
      dsimp only [u_b, p_b0] at heq_b' hu_b_val
      exact ⟨ha_sz, hu_b_val, heq_b'⟩
    obtain ⟨ha0_sz, hu0_val, heq0⟩ := hbranch b0
    obtain ⟨ha1_sz, hu1_val, heq1⟩ := hbranch b1
    obtain ⟨ha2_sz, hu2_val, heq2⟩ := hbranch b2
    let a0 := (childFn b0).1; let a1 := (childFn b1).1; let a2 := (childFn b2).1
    let r0 := (childFn b0).2; let r1 := (childFn b1).2; let r2 := (childFn b2).2
    let aL := Array.ofFn (n := half) fun i => m0 * u0 * a0.getD i.val 0 + m1 * u1 * a1.getD i.val 0 + m2 * u2 * a2.getD i.val 0
    let aR := Array.ofFn (n := half) fun i => m0 * (u0 * x0) * a0.getD i.val 0 + m1 * (u1 * x1) * a1.getD i.val 0 + m2 * (u2 * x2) * a2.getD i.val 0
    let rP := m0 * x0 * r0 + m1 * x1 * r1 + m2 * x2 * r2
    have hcombine : ∀ (b : Fin 5) (a_b : Array F) (r_b : F) (m_b : F) (ha_sz : a_b.size = half)
        (u_b : Fˣ) (hu_b : u_b.val = uAt b),
        (m_b * (uAt b * uAt b)) •
          ((∑ i : Fin half, a_b.getD i.val 0 •
              (ipaFoldG (0 : G) g0Init (j + 1) (Fin.snoc uPref u_b))[i.val]'(by rw [ipaFoldG_size 0 g0Init k (by simp [g0Init]) (j + 1) (by omega), show k - (j + 1) = rem' by omega]; exact i.isLt)) +
            (MLE.innerProd a_b (ipaFoldB (EqPoly.evals rPoint) (j + 1) (Fin.snoc uPref u_b)) * w.val) • C.toG uIpa +
            r_b • C.toG (C.ckH ck)) =
        (∑ i : Fin half,
          ((m_b * uAt b * a_b.getD i.val 0) • gCur[i.val]'(by rw [hgCur_sz]; omega) +
           (m_b * (uAt b * (uAt b * uAt b)) * a_b.getD i.val 0) • gCur[half + i.val]'(by rw [hgCur_sz]; omega))) +
        ((∑ i : Fin half, ((m_b * uAt b * a_b.getD i.val 0) * bCur[i.val]'(by rw [hbCur_sz]; omega) +
            (m_b * (uAt b * (uAt b * uAt b)) * a_b.getD i.val 0) * bCur[half + i.val]'(by rw [hbCur_sz]; omega))) * w.val) • C.toG uIpa +
        (m_b * (uAt b * uAt b) * r_b) • C.toG (C.ckH ck) := by
      intro b a_b r_b m_b ha_sz u_b hu_b
      have hu_nz : uAt b ≠ 0 := by rw [← hu_b]; exact u_b.ne_zero
      have hxb_eq : uAt b * uAt b * (uAt b)⁻¹ = uAt b := mul_inv_cancel_right₀ hu_nz (uAt b)
      have hg_sum :
          (m_b * (uAt b * uAt b)) •
            (∑ i : Fin half, a_b.getD i.val 0 •
              (ipaFoldG (0 : G) g0Init (j + 1) (Fin.snoc uPref u_b))[i.val]'(by rw [ipaFoldG_size 0 g0Init k (by simp [g0Init]) (j + 1) (by omega), show k - (j + 1) = rem' by omega]; exact i.isLt)) =
          ∑ i : Fin half,
            ((m_b * uAt b * a_b.getD i.val 0) • gCur[i.val]'(by rw [hgCur_sz]; omega) +
             (m_b * (uAt b * (uAt b * uAt b)) * a_b.getD i.val 0) • gCur[half + i.val]'(by rw [hgCur_sz]; omega)) := by
        rw [Finset.smul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        have hg_i := ipaFoldG_getElem_succ (0 : G) g0Init k j (by simp [g0Init]) (by omega) (Fin.snoc uPref u_b) i.val
          (by rw [show k - (j + 1) = rem' by omega]; exact i.isLt)
        have hsn_c : (fun t : Fin j => (Fin.snoc (α := fun _ => Fˣ) uPref u_b) t.castSucc) = uPref :=
          funext fun t => Fin.snoc_castSucc (α := fun _ => Fˣ) u_b uPref t
        have hsn_l : (Fin.snoc (α := fun _ => Fˣ) uPref u_b ⟨j, Nat.lt_succ_self j⟩) = u_b := by
          have hl : (⟨j, Nat.lt_succ_self j⟩ : Fin (j + 1)) = Fin.last j := rfl
          rw [hl]; exact Fin.snoc_last (α := fun _ => Fˣ) u_b uPref
        simp only [hsn_c, hsn_l, hu_b, show k - (j + 1) = rem' by omega] at hg_i
        rw [hg_i, ArrayLemmas.array_getD_eq_getElem a_b i.val 0 (ha_sz.symm ▸ i.isLt),
          smul_add, smul_add, ← mul_smul, ← mul_smul, ← mul_smul, ← mul_smul,
          show m_b * (uAt b * uAt b) * a_b[i.val]'(ha_sz.symm ▸ i.isLt) * (uAt b)⁻¹ =
            m_b * uAt b * a_b[i.val]'(ha_sz.symm ▸ i.isLt) by
            calc m_b * (uAt b * uAt b) * a_b[i.val] * (uAt b)⁻¹
                = m_b * (uAt b * uAt b * (uAt b)⁻¹) * a_b[i.val] := by ring
              _ = m_b * uAt b * a_b[i.val] := by rw [hxb_eq],
          show m_b * (uAt b * uAt b) * a_b[i.val]'(ha_sz.symm ▸ i.isLt) * uAt b =
            m_b * (uAt b * (uAt b * uAt b)) * a_b[i.val]'(ha_sz.symm ▸ i.isLt) by ring]
      have hb_sz' : (ipaFoldB (EqPoly.evals rPoint) (j + 1) (Fin.snoc uPref u_b)).size = half := by
        rw [ipaFoldB_size _ k (by simp [EqPoly.evals_size, hk]) (j + 1) (by omega), show k - (j + 1) = rem' by omega]
      have hb_sum :
          (m_b * (uAt b * uAt b)) • ((MLE.innerProd a_b (ipaFoldB (EqPoly.evals rPoint) (j + 1) (Fin.snoc uPref u_b)) * w.val) • C.toG uIpa) =
          ((∑ i : Fin half, ((m_b * uAt b * a_b.getD i.val 0) * bCur[i.val]'(by rw [hbCur_sz]; omega) +
              (m_b * (uAt b * (uAt b * uAt b)) * a_b.getD i.val 0) * bCur[half + i.val]'(by rw [hbCur_sz]; omega))) * w.val) • C.toG uIpa := by
        rw [← mul_smul, MLE.innerProd_eq_sum_of_size ha_sz hb_sz']
        congr 1
        simp only [Finset.sum_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        have hb_i := ipaFoldB_getElem_succ (EqPoly.evals rPoint) k j (by simp [EqPoly.evals_size, hk]) (by omega) (Fin.snoc uPref u_b) i.val
          (by rw [show k - (j + 1) = rem' by omega]; exact i.isLt)
        have hsn_c : (fun t : Fin j => (Fin.snoc (α := fun _ => Fˣ) uPref u_b) t.castSucc) = uPref :=
          funext fun t => Fin.snoc_castSucc (α := fun _ => Fˣ) u_b uPref t
        have hsn_l : (Fin.snoc (α := fun _ => Fˣ) uPref u_b ⟨j, Nat.lt_succ_self j⟩) = u_b := by
          have hl : (⟨j, Nat.lt_succ_self j⟩ : Fin (j + 1)) = Fin.last j := rfl
          rw [hl]; exact Fin.snoc_last (α := fun _ => Fˣ) u_b uPref
        simp only [hsn_c, hsn_l, hu_b, show k - (j + 1) = rem' by omega] at hb_i
        rw [hb_i, ArrayLemmas.array_getD_eq_getElem a_b i.val 0 (ha_sz.symm ▸ i.isLt)]
        exact ipaHalving_hb_alg m_b (uAt b) _ _ _ w.val hu_nz
      rw [smul_add, smul_add, hg_sum, hb_sum, ← mul_smul]
    let Pj := C.toG comm + (vEval * w.val) • C.toG uIpa +
      ∑ t : Fin j, (((uPref t).val * (uPref t).val) •
          C.toG (proverLR w ⟨t.val, by omega⟩ (fun s => uPref ⟨s.val, lt_trans s.isLt t.isLt⟩)).1 +
        ((uPref t).val⁻¹ * (uPref t).val⁻¹) •
          C.toG (proverLR w ⟨t.val, by omega⟩ (fun s => uPref ⟨s.val, lt_trans s.isLt t.isLt⟩)).2)
    let Lj := C.toG (proverLR w ⟨j, by omega⟩ uPref).1
    let Rj := C.toG (proverLR w ⟨j, by omega⟩ uPref).2
    have hs0 := (congrArg ((m0 * (u0 * u0)) • ·) heq0).trans (hcombine b0 a0 r0 m0 ha0_sz _ hu0_val)
    have hs1 := (congrArg ((m1 * (u1 * u1)) • ·) heq1).trans (hcombine b1 a1 r1 m1 ha1_sz _ hu1_val)
    have hs2 := (congrArg ((m2 * (u2 * u2)) • ·) heq2).trans (hcombine b2 a2 r2 m2 ha2_sz _ hu2_val)
    have hb_nz : ∀ b : Fin 5, uAt b ≠ 0 := fun b => by
      rw [huAt_sib b]; exact Units.ne_zero _
    have hcomb := ipaHalvingExtract_combine_3 hpow hgCur_sz hbCur_sz ha0_sz ha1_sz ha2_sz
      rfl rfl rfl (hb_nz b0) (hb_nz b1) (hb_nz b2) hm_sum0 hm_sum1 hm_sum2 hs0 hs1 hs2
    dsimp only [ipaHalvingScalarExtract]
    exact hcomb

/-- **Interactive `(2, 5^k, 2)` Threshold Tree Extraction Soundness for `IPACore` (`I2c`, `D18`)**:
for any causal interactive prover strategy `(proverLR, proverSchnorr, proverResp)` against
`ipaAcceptsAtChallenges` and any structured `(2, 5^k, 2)` `Rewinding.VecTree` produced by
`Rewinding.thresholdFinder` (which succeeds with probability `≥ acceptRate - ipaInteractiveError`
and expected calls `≤ 4 * 5 ^ k`), `ipaScalarTreeExtract` outputs either a valid multilinear
Pedersen opening `(a, rA)` of `comm` at `rPoint` to `vEval` or a non-trivial `DiscreteLogRelation`
on `ipaBasis ck uIpa (2 ^ k)`. -/
theorem ipa_threshold_tree_soundness
    {F Comm Jac CK StdInst RelInst G : Type}
    [FieldModel F] [TranscriptField F] [AddCommGroup G]
    [C : LawfulCommitmentCurve F Comm Jac CK StdInst RelInst G]
    {ck : CK} (hKey : LawfulCommitmentKey (C := C) ck)
    (uIpa comm : Comm) (huIpa : C.ipaOps.affineIsOnCurve uIpa = true)
    (rPoint : Array F) (k : Nat) (hk : rPoint.size = k) (hkPos : 1 ≤ k) (hk62 : k ≤ 62)
    (hlen : 2 ^ k ≤ (C.ckGens ck).size) (hUS : 2 ^ k * 64 < USize.size)
    (hCard : 5 ≤ FieldModel.modulus F - 1) (vEval : F)
    (proverLR : Fˣ → (j : Fin k) → (Fin j.val → Fˣ) → Comm × Comm)
    (proverSchnorr : Fˣ → (Fin k → Fˣ) → Comm)
    (proverResp : Fˣ → (Fin k → Fˣ) → F → F × F)
    (tree : Rewinding.VecTree (IPAChallengeFamily F k) (ipaThresholds k))
    (hStruct : tree.IsStructured (fun _ ch => Function.Injective ch))
    (hAcc : ∀ path : (i : Fin (k + 2)) → Fin (ipaThresholds k i),
      let ch := tree.leaf path
      let w : Fˣ := cast (by simp [IPAChallengeFamily]) (ch ⟨0, by omega⟩)
      let uVec : Fin k → Fˣ := fun j =>
        cast (by dsimp [IPAChallengeFamily]; simp [Nat.succ_lt_succ j.isLt])
          (ch ⟨j.val + 1, by omega⟩)
      let c : F := cast (by dsimp [IPAChallengeFamily]; simp) (ch ⟨k + 1, by omega⟩)
      let ls := Array.ofFn fun j : Fin k => (proverLR w j (fun i => uVec ⟨i.val, lt_trans i.isLt j.isLt⟩)).1
      let rs := Array.ofFn fun j : Fin k => (proverLR w j (fun i => uVec ⟨i.val, lt_trans i.isLt j.isLt⟩)).2
      let rS := proverSchnorr w uVec
      let (z1, z2) := proverResp w uVec c
      ipaAcceptsAtChallenges C.ipaOps uIpa (C.ckH ck) comm (C.commitChecked ck) rPoint vEval
        ls rs w.val (Array.ofFn fun j => (uVec j).val) rS c z1 z2 = true) :
    letI : Module F G := FieldModel.moduleOfOrderDvd hKey.order_dvd
    let toF : (i : Fin (k + 2)) → IPAChallengeFamily F k i → F := fun i x =>
      if h0 : i.val == 0 then (cast (by simp [IPAChallengeFamily, h0]) x : Fˣ).val
      else if hk1 : i.val < k + 1 then (cast (by simp [IPAChallengeFamily, h0, hk1]) x : Fˣ).val
      else cast (by simp [IPAChallengeFamily, h0, hk1]) x
    let leafResp := fun path =>
      let ch := tree.leaf path
      let w : Fˣ := cast (by simp [IPAChallengeFamily]) (ch ⟨0, by omega⟩)
      let uVec : Fin k → Fˣ := fun j =>
        cast (by dsimp [IPAChallengeFamily]; simp [Nat.succ_lt_succ j.isLt])
          (ch ⟨j.val + 1, by omega⟩)
      let c : F := cast (by dsimp [IPAChallengeFamily]; simp) (ch ⟨k + 1, by omega⟩)
      proverResp w uVec c
    match ipaScalarTreeExtract k rPoint vEval (fun p i => toF i (tree.leaf p i)) leafResp with
    | .inl (a, rA) =>
        a.size = 2 ^ k ∧
        comm = C.commitBlindedAffine ck a rA ∧
        vEval = MLE.innerProd a (EqPoly.evals rPoint)
    | .inr coeffs =>
        coeffs ≠ 0 ∧
        DiscreteLogRelation.representationEval (ipaBasis (F := F) (G := G) (C := C) ck uIpa (2 ^ k) hlen) coeffs = 0 := by
  intro toF leafResp
  let _ := hkPos; let _ := hk62; let _ := hUS; let _ := hCard
  let _ : Module F G := FieldModel.moduleOfOrderDvd hKey.order_dvd
  let pRoot : Fin 2 → (i : Fin (k + 2)) → Fin (ipaThresholds k i) := fun m i =>
    if hi : i.val = 0 then ⟨m.val, by dsimp [ipaThresholds]; simp [hi]; omega⟩
    else ⟨0, by dsimp [ipaThresholds]; split_ifs <;> omega⟩
  have hjoin0 : ∀ (m : Fin 2), ipaJoinTail (F := F) k 0 k (Nat.zero_add k) m Fin.elim0 (fun _ => 0) = pRoot m :=
    fun m => by
      funext i; by_cases h0 : i.val = 0
      · dsimp only [ipaJoinTail, pRoot]; simp [h0]
      · have hpos : ¬ i.val ≤ 0 := by omega
        dsimp only [ipaJoinTail, pRoot]; simp [h0, hpos]
  have hbranch : ∀ m : Fin 2,
      let clampIdx : (i : Fin (k + 1)) → Nat → Fin (ipaThresholds k i.succ) := fun i n =>
        ⟨min n (ipaThresholds k i.succ - 1), by dsimp only [ipaThresholds]; split_ifs <;> omega⟩
      let br := ipaHalvingScalarExtract k
        (fun p r => toF r.succ (tree.leaf (Fin.cons ⟨m.val, by dsimp [ipaThresholds]; omega⟩ (fun i => clampIdx i (p i))) r.succ))
        (fun p => leafResp (Fin.cons ⟨m.val, by dsimp [ipaThresholds]; omega⟩ (fun i => clampIdx i (p i))))
      let w : Fˣ := cast (by simp [IPAChallengeFamily]) (tree.leaf (pRoot m) 0)
      br.1.size = 2 ^ k ∧
      C.toG comm =
        (∑ i : Fin (2 ^ k), br.1.getD i.val 0 • C.toG ((C.ckGens ck)[i.val]'(lt_of_lt_of_le i.isLt hlen))) +
        br.2 • C.toG (C.ckH ck) +
        (w.val * (MLE.innerProd br.1 (EqPoly.evals rPoint) - vEval)) • C.toG uIpa := by
    intro m clampIdx br w
    have hsound := ipaHalvingScalarExtract_sound hKey uIpa comm huIpa rPoint k hk hlen vEval
      proverLR proverSchnorr proverResp tree hStruct hAcc k 0 (Nat.zero_add k) m Fin.elim0
    have hjoin_eq : ∀ tail, ipaJoinTail (F := F) k 0 k (Nat.zero_add k) m Fin.elim0 tail =
        Fin.cons ⟨m.val, by dsimp [ipaThresholds]; omega⟩ (fun i => clampIdx i (tail i)) :=
      fun tail => ipaJoinTail_zero k m tail
    have h_toF_eq : ∀ {i1 i2 : Fin (k + 2)} {p1 p2}, i1 = i2 → p1 = p2 →
        toF i1 (tree.leaf p1 i1) = toF i2 (tree.leaf p2 i2) := by
      rintro _ _ _ _ rfl rfl; rfl
    have hbr_eq : br = ipaHalvingScalarExtract k
        (fun tail r => toF ⟨0 + 1 + r.val, by omega⟩ (tree.leaf (ipaJoinTail (F := F) k 0 k (Nat.zero_add k) m Fin.elim0 tail) ⟨0 + 1 + r.val, by omega⟩))
        (fun tail => leafResp (ipaJoinTail (F := F) k 0 k (Nat.zero_add k) m Fin.elim0 tail)) := by
      dsimp only [br]
      congr 1 <;> funext tail
      · funext r
        exact h_toF_eq (Fin.ext (by dsimp; omega)) (hjoin_eq tail).symm
      · rw [hjoin_eq tail]
    dsimp only at hsound
    rw [← hbr_eq, hjoin0 m] at hsound
    rcases hsound with ⟨ha_sz, heq⟩
    simp only [Fin.sum_univ_zero, add_zero, ipaFoldG, ipaFoldB, Array.getElem_ofFn] at heq
    refine ⟨ha_sz, ?_⟩
    have hsub := eq_sub_of_add_eq heq
    rw [hsub]
    have hudist : ∀ (S H U : G) (a : Array F) (wVal : F),
        S + (MLE.innerProd a (EqPoly.evals rPoint) * wVal) • U + H - (vEval * wVal) • U =
        S + H + (wVal * (MLE.innerProd a (EqPoly.evals rPoint) - vEval)) • U := fun S H U a wVal => by
      have hu : (MLE.innerProd a (EqPoly.evals rPoint) * wVal) • U - (vEval * wVal) • U =
          (wVal * (MLE.innerProd a (EqPoly.evals rPoint) - vEval)) • U := by
        rw [← sub_smul]; congr 1; ring
      rw [← hu]; abel
    exact hudist _ _ _ _ _
  obtain ⟨ha0_sz, hcomm0⟩ := hbranch 0
  obtain ⟨ha1_sz, hcomm1⟩ := hbranch 1
  let ch00 := tree.leaf (pRoot 0)
  let w00 : Fˣ := cast (by simp [IPAChallengeFamily]) (ch00 ⟨0, by omega⟩)
  let u00 : Fin k → Fˣ := fun j =>
    cast (by dsimp [IPAChallengeFamily]; simp [Nat.succ_lt_succ j.isLt]) (ch00 ⟨j.val + 1, by omega⟩)
  let c00 : F := cast (by dsimp [IPAChallengeFamily]; simp) (ch00 ⟨k + 1, by omega⟩)
  have hacc00 := hAcc (pRoot 0)
  dsimp only at hacc00
  rcases hpr00 : proverResp w00 u00 c00 with ⟨z100, z200⟩
  rw [hpr00] at hacc00
  dsimp only at hacc00
  have hcomm_on : C.ipaOps.affineIsOnCurve comm = true :=
    (ipaAcceptsAtChallenges_toG hKey uIpa comm huIpa rPoint k hk hlen vEval _ _ w00 u00 _ c00 z100 z200 hacc00).1
  let w0 : Fˣ := cast (by simp [IPAChallengeFamily]) (tree.leaf (pRoot 0) 0)
  let w1 : Fˣ := cast (by simp [IPAChallengeFamily]) (tree.leaf (pRoot 1) 0)
  have hw0_toF : toF 0 (tree.leaf (pRoot 0) 0) = w0.val := by rfl
  have hw1_toF : toF 0 (tree.leaf (pRoot 1) 0) = w1.val := by rfl
  have hw01 : w0.val ≠ w1.val := by
    intro hw
    have hw' := Units.ext hw
    have hcast_inj : ∀ {α β : Type} (h : α = β) {x y : α}, cast h x = cast h y → x = y := by
      intro α β h x y hxy; subst h; exact hxy
    have hleaf : tree.leaf (pRoot 0) 0 = tree.leaf (pRoot 1) 0 := hcast_inj _ hw'
    have hp1 : pRoot 1 = Function.update (pRoot 0) 0 ⟨1, by dsimp [ipaThresholds]; simp⟩ := by
      funext i; by_cases h0 : i.val = 0
      · have hi' : i = 0 := Fin.ext h0; rw [hi']; simp [pRoot]
      · have hne : i ≠ 0 := fun h => h0 (congrArg Fin.val h)
        rw [Function.update_of_ne hne]; dsimp only [pRoot]; simp [h0]
    have hp0 : pRoot 0 = Function.update (pRoot 0) 0 (pRoot 0 0) :=
      (Function.update_eq_self (0 : Fin (k + 2)) (pRoot 0)).symm
    have hsib : tree.siblings (pRoot 0) 0 (pRoot 0 0) =
        tree.siblings (pRoot 0) 0 ⟨1, by dsimp [ipaThresholds]; simp⟩ := by
      dsimp only [Rewinding.VecTree.siblings]; rw [← hp0, ← hp1]; exact hleaf
    have hinj := hStruct (pRoot 0) 0 hsib
    have hv := congrArg Fin.val hinj
    dsimp only [pRoot] at hv
    simp at hv
  dsimp only [ipaScalarTreeExtract]
  let clampIdx : (i : Fin (k + 1)) → Nat → Fin (ipaThresholds k i.succ) := fun i n =>
    ⟨min n (ipaThresholds k i.succ - 1), by dsimp only [ipaThresholds]; split_ifs <;> omega⟩
  let a0 := (ipaHalvingScalarExtract k
    (fun p r => toF r.succ (tree.leaf (Fin.cons ⟨(0 : Fin 2).val, by dsimp [ipaThresholds]; omega⟩ (fun i => clampIdx i (p i))) r.succ))
    (fun p => leafResp (Fin.cons ⟨(0 : Fin 2).val, by dsimp [ipaThresholds]; omega⟩ (fun i => clampIdx i (p i))))).1
  let r0 := (ipaHalvingScalarExtract k
    (fun p r => toF r.succ (tree.leaf (Fin.cons ⟨(0 : Fin 2).val, by dsimp [ipaThresholds]; omega⟩ (fun i => clampIdx i (p i))) r.succ))
    (fun p => leafResp (Fin.cons ⟨(0 : Fin 2).val, by dsimp [ipaThresholds]; omega⟩ (fun i => clampIdx i (p i))))).2
  split_ifs with hcond
  · simp only [Bool.and_eq_true, List.all_eq_true, beq_iff_eq] at hcond
    rcases hcond with ⟨⟨_, _⟩, heval0⟩
    rw [heval0, sub_self, mul_zero, zero_smul, add_zero] at hcomm0
    have hcommit_G : C.toG (C.commitBlindedAffine ck a0 r0) =
        (∑ i : Fin (2 ^ k), a0.getD i.val 0 • C.toG ((C.ckGens ck)[i.val]'(lt_of_lt_of_le i.isLt hlen))) + r0 • C.toG (C.ckH ck) := by
      rw [CommitmentModel.commitBlindedAffine_toG_fin hKey a0 ha0_sz r0 hlen]
      congr 1
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [ArrayLemmas.array_getD_eq_getElem a0 i.val 0 (ha0_sz.symm ▸ i.isLt)]
      rfl
    have hcommit_on := hKey.commitBlindedAffine_isOnCurve a0 r0 (ha0_sz ▸ hlen)
    exact ⟨ha0_sz, C.toG_injective hcomm_on hcommit_on (hcomm0.trans hcommit_G.symm), heval0.symm⟩
  · have hsub := congrArg₂ (· - ·) hcomm0 hcomm1
    rw [sub_self] at hsub
    let a1 := (ipaHalvingScalarExtract k
      (fun p r => toF r.succ (tree.leaf (Fin.cons ⟨(1 : Fin 2).val, by dsimp [ipaThresholds]; omega⟩ (fun i => clampIdx i (p i))) r.succ))
      (fun p => leafResp (Fin.cons ⟨(1 : Fin 2).val, by dsimp [ipaThresholds]; omega⟩ (fun i => clampIdx i (p i))))).1
    let r1 := (ipaHalvingScalarExtract k
      (fun p r => toF r.succ (tree.leaf (Fin.cons ⟨(1 : Fin 2).val, by dsimp [ipaThresholds]; omega⟩ (fun i => clampIdx i (p i))) r.succ))
      (fun p => leafResp (Fin.cons ⟨(1 : Fin 2).val, by dsimp [ipaThresholds]; omega⟩ (fun i => clampIdx i (p i))))).2
    let coeffs : Option (Fin (2 ^ k)) ⊕ Unit → F := fun
      | .inl none => r0 - r1
      | .inl (some i) => a0.getD i.val 0 - a1.getD i.val 0
      | .inr () => toF 0 (tree.leaf (pRoot 0) 0) * (MLE.innerProd a0 (EqPoly.evals rPoint) - vEval) -
          toF 0 (tree.leaf (pRoot 1) 0) * (MLE.innerProd a1 (EqPoly.evals rPoint) - vEval)
    change coeffs ≠ 0 ∧ DiscreteLogRelation.representationEval
        (ipaBasis (F := F) (G := G) (C := C) ck uIpa (2 ^ k) hlen) coeffs = 0
    have hrep : DiscreteLogRelation.representationEval
        (ipaBasis (F := F) (G := G) (C := C) ck uIpa (2 ^ k) hlen) coeffs = 0 := by
      rw [DiscreteLogRelation.representationEval, Fintype.sum_sum_type, Fintype.sum_option]
      simp only [Fintype.sum_unique, coeffs, ipaBasis, pedersenBasis, hw0_toF, hw1_toF]
      have hcomm01 :
          (r0 - r1) • C.toG (C.ckH ck) +
            ∑ i : Fin (2 ^ k), (a0.getD i.val 0 - a1.getD i.val 0) •
              C.toG ((C.ckGens ck)[i.val]'(lt_of_lt_of_le i.isLt hlen)) +
            (w0.val * (MLE.innerProd a0 (EqPoly.evals rPoint) - vEval) -
              w1.val * (MLE.innerProd a1 (EqPoly.evals rPoint) - vEval)) • C.toG uIpa =
          (∑ i : Fin (2 ^ k), a0.getD i.val 0 • C.toG ((C.ckGens ck)[i.val]'(lt_of_lt_of_le i.isLt hlen)) +
            r0 • C.toG (C.ckH ck) +
            (w0.val * (MLE.innerProd a0 (EqPoly.evals rPoint) - vEval)) • C.toG uIpa) -
          (∑ i : Fin (2 ^ k), a1.getD i.val 0 • C.toG ((C.ckGens ck)[i.val]'(lt_of_lt_of_le i.isLt hlen)) +
            r1 • C.toG (C.ckH ck) +
            (w1.val * (MLE.innerProd a1 (EqPoly.evals rPoint) - vEval)) • C.toG uIpa) := by
        simp only [sub_smul, Finset.sum_sub_distrib]; abel
      exact hcomm01.trans hsub.symm
    refine ⟨?_, hrep⟩
    intro hzero
    have hzero_coeff : ∀ x, coeffs x = 0 := fun x => congrFun hzero x
    have hall : ∀ i : Fin (2 ^ k), a0.getD i.val 0 = a1.getD i.val 0 :=
      fun i => sub_eq_zero.mp (hzero_coeff (.inl (some i)))
    have hr : r0 = r1 := sub_eq_zero.mp (hzero_coeff (.inl none))
    have ha_arr : a0 = a1 := Array.ext (ha0_sz.trans ha1_sz.symm) fun i hi1 hi2 => by
      have hi := hall ⟨i, ha0_sz ▸ hi1⟩
      rwa [ArrayLemmas.array_getD_eq_getElem a0 i 0 hi1,
        ArrayLemmas.array_getD_eq_getElem a1 i 0 hi2] at hi
    have hy : w0.val * (MLE.innerProd a0 (EqPoly.evals rPoint) - vEval) =
        w1.val * (MLE.innerProd a1 (EqPoly.evals rPoint) - vEval) :=
      sub_eq_zero.mp (by simpa [coeffs, hw0_toF, hw1_toF] using hzero_coeff (.inr ()))
    rw [← ha_arr] at hy
    have heval_eq : MLE.innerProd a0 (EqPoly.evals rPoint) = vEval := by
      have hmul : (w0.val - w1.val) * (MLE.innerProd a0 (EqPoly.evals rPoint) - vEval) = 0 := by
        linear_combination hy
      rcases mul_eq_zero.mp hmul with h | h
      · exact absurd (sub_eq_zero.mp h) hw01
      · exact sub_eq_zero.mp h
    apply hcond
    simp only [Bool.and_eq_true, List.all_eq_true, List.mem_finRange, beq_iff_eq, true_implies]
    exact ⟨⟨hall, hr⟩, heval_eq⟩

/-- **Anchoring Lemma for `ipaAcceptsAtChallenges` (`S6`)**:
a run of `romVerifyIPA` from oracle cache `qc` ends in `res` with `res.1` accepting **iff** it
decomposes into the three Fiat–Shamir challenge derivations of the verifier, chained through the
intermediate caches `qc → qc1 → qc2 → res.2` (`ipa_u_scale` squeeze giving `w`, halving-round replay
giving `us`, `ipa_schnorr` squeeze giving `c`), followed by the pure algebraic check
`ipaAcceptsAtChallenges` **at exactly those derived challenges** `(w, us, c)`.

The challenges are tied to the run on purpose: an unconstrained `∃ w us c` would be satisfied by a
proof valid for challenges the oracle never produced, making the right-to-left direction false. -/
private theorem romReplayIPARounds_ok_spec {Affine Scalar : Type} [PrimeField Scalar]
    (trOps : ROTranscriptOps Scalar Affine) (side : String)
    (ls rs : Array Affine) (hls : ls.size = rs.size)
    (j : Nat) (hj : j ≤ ls.size) (tr : ROTranscript) (usAcc : Array Scalar)
    (husAcc : usAcc.any (· == 0) = false) (qc : Sha256ROSpec.QueryCache)
    (us : Array Scalar) (trOut : ROTranscript) (qcOut : Sha256ROSpec.QueryCache)
    (hmem : ((Except.ok (us, trOut) : Except String (Array Scalar × ROTranscript)), qcOut) ∈
      support ((simulateQ Sha256ROSpec.randomOracle
        (romReplayIPARounds trOps side ls rs j tr usAcc)).run qc)) :
    us.size = usAcc.size + (ls.size - j) ∧ us.any (· == 0) = false := by
  generalize hn : ls.size - j = n
  induction n generalizing j tr usAcc qc with
  | zero =>
    have hge : ¬ j < ls.size := by omega
    rw [romReplayIPARounds] at hmem
    simp only [hge, ↓reduceDIte, simulateQ_pure, StateT.run_pure, support_pure,
      Set.mem_singleton_iff, Prod.mk.injEq, Except.ok.injEq] at hmem
    rcases hmem with ⟨⟨rfl, _⟩, _⟩
    exact ⟨by omega, husAcc⟩
  | succ n ih =>
    have hjlt : j < ls.size := by omega
    have hrj : j < rs.size := by omega
    rw [romReplayIPARounds] at hmem
    simp only [hjlt, hrj, ↓reduceDIte, simulateQ_bind, StateT.run_bind,
      mem_support_bind_iff] at hmem
    obtain ⟨⟨⟨uj, tr3⟩, qc'⟩, _, hmem2⟩ := hmem
    by_cases huj : (uj == 0) = true
    · simp only [huj, ↓reduceIte, simulateQ_pure, StateT.run_pure, support_pure,
        Set.mem_singleton_iff, Prod.mk.injEq, reduceCtorEq, false_and] at hmem2
    · simp only [huj, Bool.false_eq_true, ↓reduceIte] at hmem2
      have hpush : (usAcc.push uj).any (· == 0) = false := by
        refine Bool.eq_false_iff.mpr fun h => ?_
        obtain ⟨i, hi, hzero⟩ := Array.any_eq_true.mp h
        by_cases hlt : i < usAcc.size
        · rw [Array.getElem_push_lt hlt] at hzero
          have hfalse : usAcc.any (· == 0) = true := Array.any_eq_true.mpr ⟨i, hlt, hzero⟩
          simp [husAcc] at hfalse
        · have heq : i = usAcc.size := by simp at hi; omega
          subst heq
          rw [Array.getElem_push_eq] at hzero
          exact huj hzero
      obtain ⟨hsz, hany⟩ := ih (j + 1) (by omega) tr3 (usAcc.push uj) hpush qc' hmem2 (by omega)
      refine ⟨?_, hany⟩
      simp only [Array.size_push] at hsz; omega

theorem romVerifyIPA_ok_iff_ipaAcceptsAtChallenges
    {Affine Jacobian Scalar : Type} [PrimeField Scalar]
    (ops : IPACurveOps Affine Jacobian Scalar) (trOps : ROTranscriptOps Scalar Affine)
    (side : String) (deriveU? : Option Affine) (gensCount : Nat) (ckH : Affine)
    (commitChecked : Array Scalar → Except String Jacobian)
    (tr : ROTranscript) (C : Affine) (rPoint : Array Scalar) (vEval : Scalar)
    (proof : IPAProof Affine Scalar)
    (qc : Sha256ROSpec.QueryCache)
    (res : Except String ROTranscript × Sha256ROSpec.QueryCache) :
    (res ∈ support ((simulateQ Sha256ROSpec.randomOracle
        (romVerifyIPA ops trOps side deriveU? gensCount ckH commitChecked tr C rPoint vEval proof)).run qc) ∧
      res.1.isOk = true) ↔
      ∃ (U : Affine) (w : Scalar) (us : Array Scalar) (c : Scalar)
        (tr5 tr6 tr8 : ROTranscript) (qc1 qc2 : Sha256ROSpec.QueryCache),
        deriveU? = some U ∧ 2 ^ rPoint.size ≤ gensCount ∧
        ((w, tr5), qc1) ∈ support ((simulateQ Sha256ROSpec.randomOracle
          (trOps.squeezeNonZero (trOps.absorbScalar (trOps.absorbScalarArray
            (trOps.absorbPoint (trOps.absorbPoint tr "ipa_U" U) "ipa_C" C) "ipa_r" rPoint)
            "ipa_v" vEval) "ipa_u_scale")).run qc) ∧
        ((Except.ok (us, tr6) : Except String (Array Scalar × ROTranscript)), qc2) ∈
          support ((simulateQ Sha256ROSpec.randomOracle
            (romReplayIPARounds trOps side proof.L proof.R 0 tr5
              (Array.emptyWithCapacity rPoint.size))).run qc1) ∧
        ((c, tr8), res.2) ∈ support ((simulateQ Sha256ROSpec.randomOracle
          (trOps.squeeze (trOps.absorbPoint tr6 "ipa_schnorr" proof.rSchnorr) "ipa_schnorr")).run qc2) ∧
        res.1 = .ok tr8 ∧
        ipaAcceptsAtChallenges ops U ckH C commitChecked rPoint vEval
          proof.L proof.R w us proof.rSchnorr c proof.z1 proof.z2 = true := by
  cases hU : deriveU? with
  | none =>
    simp [romVerifyIPA, Except.isOk, Except.toBool]
    rintro rfl; simp
  | some U =>
    by_cases hcond : (rPoint.size == 0 || rPoint.size > 62 || 2 ^ rPoint.size > gensCount ||
        proof.L.size != rPoint.size || proof.R.size != rPoint.size ||
        !ops.affineIsOnCurve U || !ops.affineIsOnCurve ckH || !ops.affineIsOnCurve C ||
        !ops.affineIsOnCurve proof.rSchnorr || !proof.L.all ops.affineIsOnCurve ||
        !proof.R.all ops.affineIsOnCurve) = true
    · constructor
      · rintro ⟨hmem, hok⟩
        simp only [romVerifyIPA, hcond, ↓reduceIte, simulateQ_pure, StateT.run_pure,
          support_pure, Set.mem_singleton_iff] at hmem
        rw [hmem] at hok; simp [Except.isOk, Except.toBool] at hok
      · rintro ⟨U', w, us, c, tr5, tr6, tr8, qc1, qc2, hU', hgens, _, _, _, _, hacc⟩
        obtain rfl := Option.some.inj hU'
        unfold ipaAcceptsAtChallenges at hacc
        simp only [Bool.or_eq_true] at hcond
        rcases hcond with (((((((((h1 | h2) | h3) | h4) | h5) | h6) | h7) | h8) | h9) | h10) | h11 <;>
          simp_all [Nat.not_lt.mpr hgens]
    · have hcondF : (rPoint.size == 0 || rPoint.size > 62 || 2 ^ rPoint.size > gensCount ||
          proof.L.size != rPoint.size || proof.R.size != rPoint.size ||
          !ops.affineIsOnCurve U || !ops.affineIsOnCurve ckH || !ops.affineIsOnCurve C ||
          !ops.affineIsOnCurve proof.rSchnorr || !proof.L.all ops.affineIsOnCurve ||
          !proof.R.all ops.affineIsOnCurve) = false := Bool.eq_false_iff.mpr hcond
      have hguard : rPoint.size ≠ 0 ∧ rPoint.size ≤ 62 ∧ 2 ^ rPoint.size ≤ gensCount ∧
          proof.L.size = rPoint.size ∧ proof.R.size = rPoint.size ∧
          ops.affineIsOnCurve U = true ∧ ops.affineIsOnCurve ckH = true ∧
          ops.affineIsOnCurve C = true ∧ ops.affineIsOnCurve proof.rSchnorr = true ∧
          proof.L.all ops.affineIsOnCurve = true ∧ proof.R.all ops.affineIsOnCurve = true := by
        simp only [Bool.or_eq_false_iff, Bool.not_eq_false', beq_eq_false_iff_ne,
          bne_eq_false_iff_eq, decide_eq_false_iff_not, not_lt] at hcondF
        rcases hcondF with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩, h9⟩, h10⟩, h11⟩
        exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11⟩
      rcases hguard with ⟨hk0, hk62, hgens, hL, hR, hUon, hckH, hCon, hrS, hLon, hRon⟩
      have hcap0 : (Array.emptyWithCapacity rPoint.size : Array Scalar).any (· == 0) = false := by
        refine Bool.eq_false_iff.mpr fun h => ?_
        obtain ⟨i, hi, _⟩ := Array.any_eq_true.mp h; simp at hi
      constructor
      · rintro ⟨hmem, hok⟩
        simp only [romVerifyIPA, hcondF, Bool.false_eq_true, ↓reduceIte,
          simulateQ_bind, StateT.run_bind, mem_support_bind_iff] at hmem
        obtain ⟨⟨⟨w, tr5⟩, qc1⟩, hw_mem, hmem1⟩ := hmem
        by_cases hw0 : (w == 0) = true
        · simp only [hw0, ↓reduceIte, simulateQ_pure, StateT.run_pure, support_pure,
            Set.mem_singleton_iff] at hmem1
          rw [hmem1] at hok; simp [Except.isOk, Except.toBool] at hok
        · have hw0F : (w == 0) = false := Bool.eq_false_iff.mpr hw0
          simp only [hw0F, Bool.false_eq_true, ↓reduceIte, simulateQ_bind, StateT.run_bind,
            mem_support_bind_iff] at hmem1
          obtain ⟨⟨roundsRes, qc2⟩, hrep_mem, hmem2⟩ := hmem1
          cases roundsRes with
          | error e =>
            simp only [simulateQ_pure, StateT.run_pure, support_pure, Set.mem_singleton_iff] at hmem2
            rw [hmem2] at hok; simp [Except.isOk, Except.toBool] at hok
          | ok p =>
            rcases p with ⟨us, tr6⟩
            simp only [simulateQ_bind, StateT.run_bind, mem_support_bind_iff] at hmem2
            obtain ⟨⟨⟨c, tr8⟩, qc3⟩, hc_mem, hmem3⟩ := hmem2
            have ⟨hus_sz, hus_nz⟩ := romReplayIPARounds_ok_spec trOps side proof.L proof.R
              (hL.trans hR.symm) 0 (Nat.zero_le _) tr5 (Array.emptyWithCapacity rPoint.size)
              hcap0 qc1 us tr6 qc2 hrep_mem
            simp only [show (Array.emptyWithCapacity rPoint.size : Array Scalar).size = 0 from rfl,
              hL, Nat.sub_zero, Nat.zero_add] at hus_sz
            cases hcc : commitChecked (foldGenScalars proof.z1 us (batchInvert us)) with
            | error e =>
              simp only [hcc, simulateQ_pure, StateT.run_pure, support_pure, Set.mem_singleton_iff] at hmem3
              rw [hmem3] at hok; simp [Except.isOk, Except.toBool] at hok
            | ok gAcc =>
              simp only [hcc] at hmem3
              split at hmem3
              · simp only [simulateQ_pure, StateT.run_pure, support_pure, Set.mem_singleton_iff] at hmem3
                rw [hmem3] at hok; simp [Except.isOk, Except.toBool] at hok
              · next hj =>
                simp only [simulateQ_pure, StateT.run_pure, support_pure, Set.mem_singleton_iff] at hmem3
                rcases res with ⟨r1, r2⟩; simp only [Prod.mk.injEq] at hmem3
                rcases hmem3 with ⟨rfl, rfl⟩
                refine ⟨U, w, us, c, tr5, tr6, tr8, qc1, qc2, rfl, hgens, hw_mem, hrep_mem, hc_mem, rfl, ?_⟩
                unfold ipaAcceptsAtChallenges
                have hif : (rPoint.size == 0 || rPoint.size > 62 || proof.L.size != rPoint.size ||
                    proof.R.size != rPoint.size || us.size != rPoint.size || w == 0 ||
                    us.any (· == 0) || !ops.affineIsOnCurve U || !ops.affineIsOnCurve ckH ||
                    !ops.affineIsOnCurve C || !ops.affineIsOnCurve proof.rSchnorr ||
                    !proof.L.all ops.affineIsOnCurve || !proof.R.all ops.affineIsOnCurve) = false := by
                  simp [hk0, Nat.not_lt.mpr hk62, hL, hR, hus_sz, hw0F, hUon, hckH, hCon, hrS]
                  exact ⟨⟨by simpa [hus_sz] using hus_nz, by simpa [hL] using hLon⟩,
                    by simpa [hR] using hRon⟩
                simp only [hif, Bool.false_eq_true, ↓reduceIte, hcc]
                simpa using hj
      · rintro ⟨U', w, us, c, tr5, tr6, tr8, qc1, qc2, hU', _, hw_mem, hrep_mem, hc_mem, hres1, hacc⟩
        obtain rfl := Option.some.inj hU'
        unfold ipaAcceptsAtChallenges at hacc
        have hif : (rPoint.size == 0 || rPoint.size > 62 || proof.L.size != rPoint.size ||
            proof.R.size != rPoint.size || us.size != rPoint.size || w == 0 ||
            us.any (· == 0) || !ops.affineIsOnCurve U || !ops.affineIsOnCurve ckH ||
            !ops.affineIsOnCurve C || !ops.affineIsOnCurve proof.rSchnorr ||
            !proof.L.all ops.affineIsOnCurve || !proof.R.all ops.affineIsOnCurve) = false := by
          by_contra h
          have ht : _ = true := Bool.eq_true_of_not_eq_false h
          simp [ht] at hacc
        simp only [hif, Bool.false_eq_true, ↓reduceIte] at hacc
        have hw0F : (w == 0) = false := by
          simp only [Bool.or_eq_false_iff] at hif; exact hif.1.1.1.1.1.1.1.2
        cases hcc : commitChecked (foldGenScalars proof.z1 us (batchInvert us)) with
        | error e => simp [hcc] at hacc
        | ok gAcc =>
          simp only [hcc] at hacc
          refine ⟨?_, by simp [hres1, Except.isOk, Except.toBool]⟩
          simp only [romVerifyIPA, hcondF, Bool.false_eq_true, ↓reduceIte,
            simulateQ_bind, StateT.run_bind, mem_support_bind_iff]
          refine ⟨((w, tr5), qc1), hw_mem, ?_⟩
          simp only [hw0F, Bool.false_eq_true, ↓reduceIte, simulateQ_bind, StateT.run_bind,
            mem_support_bind_iff]
          refine ⟨(.ok (us, tr6), qc2), hrep_mem, ?_⟩
          simp only [simulateQ_bind, StateT.run_bind, mem_support_bind_iff]
          refine ⟨((c, tr8), res.2), hc_mem, ?_⟩
          simp only [hcc, hacc, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
            simulateQ_pure, StateT.run_pure, support_pure, Set.mem_singleton_iff]
          exact Prod.ext hres1 rfl

/-- Computable `FinEnum` instance for `IPAChallengeFamily F k i` via `FieldModel.finEnum` / `unitsFinEnum`. -/
@[instance_reducible] def finEnumIPAChallenge (F : Type) [FieldModel F] (k : Nat)
    (i : Fin (k + 2)) : FinEnum (IPAChallengeFamily F k i) :=
  if h0 : i.val == 0 then
    cast (by simp [IPAChallengeFamily, h0]) (FieldModel.unitsFinEnum F)
  else if hk1 : i.val < k + 1 then
    cast (by simp [IPAChallengeFamily, h0, hk1]) (FieldModel.unitsFinEnum F)
  else
    cast (by simp [IPAChallengeFamily, h0, hk1]) (FieldModel.finEnum F)

/-- Computable `DecidableEq` instance for `IPAChallengeFamily F k i`. -/
@[instance_reducible] def decEqIPAChallenge (F : Type) [FieldModel F] (k : Nat)
    (i : Fin (k + 2)) : DecidableEq (IPAChallengeFamily F k i) :=
  (finEnumIPAChallenge F k i).decEq

/-- `Nonempty` witness for `IPAChallengeFamily F k i`. -/
theorem nonemptyIPAChallenge (F : Type) [FieldModel F] (k : Nat)
    (i : Fin (k + 2)) : Nonempty (IPAChallengeFamily F k i) :=
  if h0 : i.val == 0 then
    cast (by simp [IPAChallengeFamily, h0]) (⟨1⟩ : Nonempty Fˣ)
  else if hk1 : i.val < k + 1 then
    cast (by simp [IPAChallengeFamily, h0, hk1]) (⟨1⟩ : Nonempty Fˣ)
  else
    cast (by simp [IPAChallengeFamily, h0, hk1]) (⟨0⟩ : Nonempty F)

/-- Computable `SampleableType` instance for `IPAChallengeFamily F k i`. -/
@[instance_reducible] def sampleableIPAChallenge (F : Type) [FieldModel F] (k : Nat)
    (i : Fin (k + 2)) : SampleableType (IPAChallengeFamily F k i) :=
  @FinEnum.SampleableType _ (finEnumIPAChallenge F k i) (nonemptyIPAChallenge F k i)

private theorem run'_simulateQ_coins_unit {α : Type} (oa : ProbComp α) :
    (simulateQ (Rewinding.coins (S := Unit)) oa).run' () = oa := by
  have hrun : ∀ s : Unit,
      (simulateQ (Rewinding.coins (S := Unit)) oa).run s = (fun x => (x, s)) <$> oa := by
    intro s
    induction oa using OracleComp.inductionOn generalizing s with
    | pure x => simp
    | query_bind t k ih =>
      simp only [simulateQ_bind, simulateQ_query, StateT.run_bind, Rewinding.coins,
        QueryImpl.liftTarget_apply, QueryImpl.ofLift_apply, OracleQuery.input_query,
        OracleQuery.cont_query, id_map]
      have hlift : (liftM (liftM (OracleSpec.query t) : ProbComp (unifSpec.Range t)) :
          StateT Unit ProbComp (unifSpec.Range t)).run s =
          (fun x => (x, s)) <$> (liftM (OracleSpec.query t) : ProbComp (unifSpec.Range t)) := by
        rw [StateT.run_monadLift]; rfl
      rw [hlift, map_eq_bind_pure_comp, bind_assoc]
      simp only [pure_bind, Function.comp_def]
      rw [show (liftM (OracleSpec.query t) : ProbComp (unifSpec.Range t)) >>= k =
          liftM (OracleSpec.query t) >>= k from rfl]
      rw [map_eq_bind_pure_comp, bind_assoc]
      refine bind_congr fun u => ?_
      rw [show (simulateQ (QueryImpl.liftTarget (StateT Unit ProbComp) (QueryImpl.ofLift unifSpec ProbComp)) (k u)).run s =
          (simulateQ (Rewinding.coins (S := Unit)) (k u)).run s from rfl, ih u]
      simp [map_eq_bind_pure_comp]
  change (fun x => x.1) <$> (simulateQ (Rewinding.coins (S := Unit)) oa).run () = oa
  rw [hrun (), Functor.map_map]
  simp

/-- **Probabilistic Interactive Knowledge Soundness of `IPACore` (`G4`, `I2c`)**:
for any randomized `(k + 2)`-round interactive `IPACore` prover run under `Rewinding.fixedTape`,
`Rewinding.recover` + `Rewinding.thresholdFinder` (`expectedCalls ≤ 4 * 5 ^ k`) +
`ipaScalarTreeExtract` extracts either a valid multilinear Pedersen opening `(a, rA)` of `comm`
at `rPoint` to `vEval` or a non-trivial `DiscreteLogRelation` on `ipaBasis ck uIpa (2 ^ k)`. -/
theorem ipa_interactive_knowledge_soundness
    {F Comm Jac CK StdInst RelInst G : Type}
    [FieldModel F] [TranscriptField F] [AddCommGroup G]
    [C : LawfulCommitmentCurve F Comm Jac CK StdInst RelInst G]
    {ck : CK} (hKey : LawfulCommitmentKey (C := C) ck)
    (uIpa comm : Comm) (huIpa : C.ipaOps.affineIsOnCurve uIpa = true)
    (rPoint : Array F) (k : Nat) (hk : rPoint.size = k) (hkPos : 1 ≤ k) (hk62 : k ≤ 62)
    (hlen : 2 ^ k ≤ (C.ckGens ck).size) (hUS : 2 ^ k * 64 < USize.size)
    (hCard : 5 ≤ FieldModel.modulus F - 1) (vEval : F)
    (prover : ProbComp
      ((Fˣ → (j : Fin k) → (Fin j.val → Fˣ) → Comm × Comm) ×
       (Fˣ → (Fin k → Fˣ) → Comm) ×
       (Fˣ → (Fin k → Fˣ) → F → F × F))) :
    letI : Module F G := FieldModel.moduleOfOrderDvd hKey.order_dvd
    letI : ∀ i, FinEnum (IPAChallengeFamily F k i) := finEnumIPAChallenge F k
    letI : ∀ i, Nonempty (IPAChallengeFamily F k i) := nonemptyIPAChallenge F k
    letI : ∀ i, SampleableType (IPAChallengeFamily F k i) := sampleableIPAChallenge F k
    letI : ∀ i, DecidableEq (IPAChallengeFamily F k i) := decEqIPAChallenge F k
    letI : SampleableType ((i : Fin (k + 2)) → IPAChallengeFamily F k i) :=
      SampleableType.piOfFintype (IPAChallengeFamily F k)
    let toF : (i : Fin (k + 2)) → IPAChallengeFamily F k i → F := fun i x =>
      if h0 : i.val == 0 then (cast (by simp [IPAChallengeFamily, h0]) x : Fˣ).val
      else if hk1 : i.val < k + 1 then (cast (by simp [IPAChallengeFamily, h0, hk1]) x : Fˣ).val
      else cast (by simp [IPAChallengeFamily, h0, hk1]) x
    let run : ((i : Fin (k + 2)) → IPAChallengeFamily F k i) → ProbComp (Bool × (F × F)) := fun ch => do
      let (prvLR, prvS, prvResp) ← prover
      let w : Fˣ := cast (by simp [IPAChallengeFamily]) (ch ⟨0, by omega⟩)
      let uVec : Fin k → Fˣ := fun j =>
        cast (by dsimp [IPAChallengeFamily]; simp [Nat.succ_lt_succ j.isLt]) (ch ⟨j.val + 1, by omega⟩)
      let c : F := cast (by dsimp [IPAChallengeFamily]; simp) (ch ⟨k + 1, by omega⟩)
      let ls := Array.ofFn fun j : Fin k => (prvLR w j (fun i => uVec ⟨i.val, lt_trans i.isLt j.isLt⟩)).1
      let rs := Array.ofFn fun j : Fin k => (prvLR w j (fun i => uVec ⟨i.val, lt_trans i.isLt j.isLt⟩)).2
      let rS := prvS w uVec
      let (z1, z2) := prvResp w uVec c
      let ok := ipaAcceptsAtChallenges C.ipaOps uIpa (C.ckH ck) comm (C.commitChecked ck)
        rPoint vEval ls rs w.val (Array.ofFn fun j => (uVec j).val) rS c z1 z2
      pure (ok, (z1, z2))
    let extFun : Rewinding.VecTree (IPAChallengeFamily F k) (ipaThresholds k) →
        (((i : Fin (k + 2)) → Fin (ipaThresholds k i)) → Bool × (F × F)) →
        ProbComp ((Array F × F) ⊕ (Option (Fin (2 ^ k)) ⊕ Unit → F)) :=
      fun tree resp =>
        pure (ipaScalarTreeExtract k rPoint vEval
          (fun p i => toF i (tree.leaf p i)) (fun p => (resp p).2))
    let attempt := Rewinding.fixedTape.attempt run
      (Rewinding.recover (fun _ p => p.1)
        (Rewinding.thresholdFinder (IPAChallengeFamily F k) (ipaThresholds k))
        Rewinding.VecTree.leaf extFun)
    Rewinding.expectedCalls attempt ≤ 4 * (5 : ℝ≥0∞) ^ k ∧
    Pr{let ok ← do
         let ch ← $ᵗ ((i : Fin (k + 2)) → IPAChallengeFamily F k i)
         Prod.fst <$> run ch}[ok = true] ≤
      ipaInteractiveError (FieldModel.modulus F) k +
      Pr{let z ← attempt}[∃ out, z.1 = some out ∧
        match out with
        | .inl (a, rA) =>
            a.size = 2 ^ k ∧
            comm = C.commitBlindedAffine ck a rA ∧
            vEval = MLE.innerProd a (EqPoly.evals rPoint)
        | .inr coeffs =>
            coeffs ≠ 0 ∧
            DiscreteLogRelation.representationEval
              (ipaBasis (F := F) (G := G) (C := C) ck uIpa (2 ^ k) hlen) coeffs = 0] := by
  let _ : Module F G := FieldModel.moduleOfOrderDvd hKey.order_dvd
  let _ : FinEnum F := FieldModel.finEnum F
  let _ : FinEnum Fˣ := FieldModel.unitsFinEnum F
  let _ : ∀ i, FinEnum (IPAChallengeFamily F k i) := finEnumIPAChallenge F k
  let _ : ∀ i, Nonempty (IPAChallengeFamily F k i) := nonemptyIPAChallenge F k
  let _ : ∀ i, SampleableType (IPAChallengeFamily F k i) := sampleableIPAChallenge F k
  let _ : ∀ i, DecidableEq (IPAChallengeFamily F k i) := decEqIPAChallenge F k
  let _ : SampleableType ((i : Fin (k + 2)) → IPAChallengeFamily F k i) :=
    SampleableType.piOfFintype (IPAChallengeFamily F k)
  let _ : DecidableEq ((r : Fin (k + 2)) → IPAChallengeFamily F k r) := Fintype.decidablePiFintype
  have hcardF : Fintype.card F = FieldModel.modulus F := by
    rw [← Fintype.card_of_bijective (FieldModel.equivFin F).bijective, Fintype.card_fin]
  have hcardU : Fintype.card Fˣ = FieldModel.modulus F - 1 := by
    classical
    exact (Fintype.card_congr (Equiv.refl Fˣ)).trans ((Fintype.card_units (α := F)).trans (by rw [hcardF]))
  have hcard_fam : ∀ i : Fin (k + 2),
      Fintype.card (IPAChallengeFamily F k i) =
        if i.val == 0 then FieldModel.modulus F - 1
        else if i.val < k + 1 then FieldModel.modulus F - 1
        else FieldModel.modulus F := fun i => by
    by_cases h0 : i.val = 0
    · have h0b : (i.val == 0) = true := beq_iff_eq.mpr h0
      simp only [h0b, ↓reduceIte]
      have heq : IPAChallengeFamily F k i = Fˣ := by simp [IPAChallengeFamily, h0b]
      rw [Fintype.card_congr (Equiv.cast heq), hcardU]
    · have h0b : (i.val == 0) = false := beq_false_of_ne h0
      simp only [h0b, Bool.false_eq_true, ↓reduceIte]
      by_cases hk1 : i.val < k + 1
      · simp only [hk1, ↓reduceIte]
        have heq : IPAChallengeFamily F k i = Fˣ := by simp [IPAChallengeFamily, h0b, hk1]
        rw [Fintype.card_congr (Equiv.cast heq), hcardU]
      · simp only [hk1, ↓reduceIte]
        have heq : IPAChallengeFamily F k i = F := by simp [IPAChallengeFamily, h0b, hk1]
        rw [Fintype.card_congr (Equiv.cast heq), hcardF]
  have hk_bounds : ∀ i : Fin (k + 2),
      1 ≤ ipaThresholds k i ∧ ipaThresholds k i ≤ Fintype.card (IPAChallengeFamily F k i) := fun i => by
    rw [hcard_fam i]
    dsimp only [ipaThresholds]
    by_cases h0 : i.val = 0
    · have h0b : (i.val == 0) = true := beq_iff_eq.mpr h0
      simp only [h0b, ↓reduceIte]; omega
    · have h0b : (i.val == 0) = false := beq_false_of_ne h0
      simp only [h0b, Bool.false_eq_true, ↓reduceIte]
      split_ifs <;> omega
  have hT_eq : (∏ i : Fin (k + 2), (ipaThresholds k i : ℝ≥0∞)) = 4 * (5 : ℝ≥0∞) ^ k := by
    rw [Fin.prod_univ_succ, Fin.prod_univ_castSucc]
    have ht0 : ipaThresholds k 0 = 2 := by simp [ipaThresholds]
    have htlast : ipaThresholds k (Fin.last k).succ = 2 := by
      have hk_ne : ¬ k + 1 = 0 := by omega
      have hnb : ((Fin.last k).succ.val == 0) = false := by simp
      have hnl : ¬ (Fin.last k).succ.val < k + 1 := by simp
      simp [ipaThresholds]
    have htmid : ∀ j : Fin k, (ipaThresholds k j.castSucc.succ : ℝ≥0∞) = 5 := fun j => by
      have hj := j.isLt
      have hnb : (j.castSucc.succ.val == 0) = false := by simp
      have hlt : j.castSucc.succ.val < k + 1 := by simp
      simp [ipaThresholds]
    rw [ht0, htlast]
    simp only [htmid, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    norm_cast; ring
  have herr_le : Rewinding.thresholdError (IPAChallengeFamily F k) (ipaThresholds k) ≤
      ipaInteractiveError (FieldModel.modulus F) k := by
    refine (Rewinding.thresholdError_le_sum (IPAChallengeFamily F k) (ipaThresholds k)).trans ?_
    rw [Fin.sum_univ_succ, Fin.sum_univ_castSucc]
    have h0_term : ((ipaThresholds k 0 - 1 : Nat) : ℝ≥0∞) / Fintype.card (IPAChallengeFamily F k 0) =
        1 / ((FieldModel.modulus F - 1 : Nat) : ℝ≥0∞) := by
      rw [hcard_fam 0]; simp [ipaThresholds]
    have hlast_term : ((ipaThresholds k (Fin.last k).succ - 1 : Nat) : ℝ≥0∞) /
        Fintype.card (IPAChallengeFamily F k (Fin.last k).succ) =
        1 / (FieldModel.modulus F : ℝ≥0∞) := by
      rw [hcard_fam _]
      simp [ipaThresholds]
    have hmid_term : ∀ j : Fin k,
        ((ipaThresholds k j.castSucc.succ - 1 : Nat) : ℝ≥0∞) /
          Fintype.card (IPAChallengeFamily F k j.castSucc.succ) =
        (4 : ℝ≥0∞) / ((FieldModel.modulus F - 1 : Nat) : ℝ≥0∞) := fun j => by
      have hj := j.isLt
      rw [hcard_fam _]
      simp [ipaThresholds]
    rw [h0_term, hlast_term]
    simp only [hmid_term, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    rw [show (1 : ℝ≥0∞) / ((FieldModel.modulus F - 1 : Nat) : ℝ≥0∞) +
        ((k : ℝ≥0∞) * ((4 : ℝ≥0∞) / ((FieldModel.modulus F - 1 : Nat) : ℝ≥0∞)) +
          1 / (FieldModel.modulus F : ℝ≥0∞)) =
        (1 / ((FieldModel.modulus F - 1 : Nat) : ℝ≥0∞) +
          (4 * (k : ℝ≥0∞)) / ((FieldModel.modulus F - 1 : Nat) : ℝ≥0∞)) +
          1 / (FieldModel.modulus F : ℝ≥0∞) by
        rw [← add_assoc, mul_div_assoc', mul_comm (k : ℝ≥0∞) 4]]
    rw [← ENNReal.add_div, add_comm 1 (4 * (k : ℝ≥0∞))]
    dsimp only [ipaInteractiveError]
    rw [show ((4 * k + 1 : Nat) : ℝ≥0∞) = 4 * (k : ℝ≥0∞) + 1 by push_cast; ring]
  let valid : (Array F × F) ⊕ (Option (Fin (2 ^ k)) ⊕ Unit → F) → Prop := fun out =>
    match out with
    | .inl (a, rA) =>
        a.size = 2 ^ k ∧
        comm = C.commitBlindedAffine ck a rA ∧
        vEval = MLE.innerProd a (EqPoly.evals rPoint)
    | .inr coeffs =>
        coeffs ≠ 0 ∧
        DiscreteLogRelation.representationEval
          (ipaBasis (F := F) (G := G) (C := C) ck uIpa (2 ^ k) hlen) coeffs = 0
  let run : ((i : Fin (k + 2)) → IPAChallengeFamily F k i) → ProbComp (Bool × (F × F)) := fun ch => do
    let (prvLR, prvS, prvResp) ← prover
    let w : Fˣ := cast (by simp [IPAChallengeFamily]) (ch ⟨0, by omega⟩)
    let uVec : Fin k → Fˣ := fun j =>
      cast (by dsimp [IPAChallengeFamily]; simp [Nat.succ_lt_succ j.isLt]) (ch ⟨j.val + 1, by omega⟩)
    let c : F := cast (by dsimp [IPAChallengeFamily]; simp) (ch ⟨k + 1, by omega⟩)
    let ls := Array.ofFn fun j : Fin k => (prvLR w j (fun i => uVec ⟨i.val, lt_trans i.isLt j.isLt⟩)).1
    let rs := Array.ofFn fun j : Fin k => (prvLR w j (fun i => uVec ⟨i.val, lt_trans i.isLt j.isLt⟩)).2
    let rS := prvS w uVec
    let (z1, z2) := prvResp w uVec c
    let ok := ipaAcceptsAtChallenges C.ipaOps uIpa (C.ckH ck) comm (C.commitChecked ck)
      rPoint vEval ls rs w.val (Array.ofFn fun j => (uVec j).val) rS c z1 z2
    pure (ok, (z1, z2))
  let toF : (i : Fin (k + 2)) → IPAChallengeFamily F k i → F := fun i x =>
    if h0 : i.val == 0 then (cast (by simp [IPAChallengeFamily, h0]) x : Fˣ).val
    else if hk1 : i.val < k + 1 then (cast (by simp [IPAChallengeFamily, h0, hk1]) x : Fˣ).val
    else cast (by simp [IPAChallengeFamily, h0, hk1]) x
  let extFun : Rewinding.VecTree (IPAChallengeFamily F k) (ipaThresholds k) →
      (((i : Fin (k + 2)) → Fin (ipaThresholds k i)) → Bool × (F × F)) →
      ProbComp ((Array F × F) ⊕ (Option (Fin (2 ^ k)) ⊕ Unit → F)) :=
    fun tree resp =>
      pure (ipaScalarTreeExtract k rPoint vEval
        (fun p i => toF i (tree.leaf p i)) (fun p => (resp p).2))
  have hext : ∀ F_tbl ∈ support (Rewinding.fixedTape.eagerTable run),
      ∀ t : Rewinding.VecTree (IPAChallengeFamily F k) (ipaThresholds k),
      t.IsStructured (fun _ ch => Function.Injective ch) →
      (∀ p, (F_tbl (t.leaf p)).1 = true) →
      ∀ out ∈ support (extFun t fun p => F_tbl (t.leaf p)), valid out := by
    intro F_tbl hF t ht hAcc out hout
    dsimp only [extFun] at hout
    rw [support_pure, Set.mem_singleton_iff] at hout
    subst hout
    obtain ⟨wTape, hw⟩ := Rewinding.ResetPolicy.eagerTable_settled Rewinding.fixedTape run hF
    obtain ⟨⟨⟨proverLR, proverSchnorr, proverResp⟩, stEnd⟩, hs_mem⟩ :=
      support_nonempty ((simulateQ Rewinding.fixedTape.answer prover).run (wTape, Rewinding.fixedTape.begin))
    have hF_eq : ∀ q : (i : Fin (k + 2)) → IPAChallengeFamily F k i,
        let w : Fˣ := cast (by simp [IPAChallengeFamily]) (q ⟨0, by omega⟩)
        let uVec : Fin k → Fˣ := fun j =>
          cast (by dsimp [IPAChallengeFamily]; simp [Nat.succ_lt_succ j.isLt]) (q ⟨j.val + 1, by omega⟩)
        let c : F := cast (by dsimp [IPAChallengeFamily]; simp) (q ⟨k + 1, by omega⟩)
        let ls := Array.ofFn fun j : Fin k => (proverLR w j (fun i => uVec ⟨i.val, lt_trans i.isLt j.isLt⟩)).1
        let rs := Array.ofFn fun j : Fin k => (proverLR w j (fun i => uVec ⟨i.val, lt_trans i.isLt j.isLt⟩)).2
        let rS := proverSchnorr w uVec
        let zz := proverResp w uVec c
        let ok := ipaAcceptsAtChallenges C.ipaOps uIpa (C.ckH ck) comm (C.commitChecked ck)
          rPoint vEval ls rs w.val (Array.ofFn fun j => (uVec j).val) rS c zz.1 zz.2
        F_tbl q = (ok, zz) := fun q => by
      dsimp only
      set w : Fˣ := cast (by simp [IPAChallengeFamily]) (q ⟨0, by omega⟩)
      set uVec : Fin k → Fˣ := fun j =>
        cast (by dsimp [IPAChallengeFamily]; simp [Nat.succ_lt_succ j.isLt]) (q ⟨j.val + 1, by omega⟩)
      set c : F := cast (by dsimp [IPAChallengeFamily]; simp) (q ⟨k + 1, by omega⟩)
      set ls := Array.ofFn fun j : Fin k => (proverLR w j (fun i => uVec ⟨i.val, lt_trans i.isLt j.isLt⟩)).1
      set rs := Array.ofFn fun j : Fin k => (proverLR w j (fun i => uVec ⟨i.val, lt_trans i.isLt j.isLt⟩)).2
      set rS := proverSchnorr w uVec
      set zz := proverResp w uVec c
      set ok := ipaAcceptsAtChallenges C.ipaOps uIpa (C.ckH ck) comm (C.commitChecked ck)
        rPoint vEval ls rs w.val (Array.ofFn fun j => (uVec j).val) rS c zz.1 zz.2
      have hmem : ((ok, (zz.1, zz.2)), stEnd.1) ∈ support ((Rewinding.fixedTape.runWorld run q).run wTape) := by
        simp only [Rewinding.ResetPolicy.runWorld, StateT.run_mk, run, simulateQ_bind,
          StateT.run_bind, support_map, support_bind, Set.mem_image, Set.mem_iUnion]
        refine ⟨⟨(ok, (zz.1, zz.2)), stEnd⟩, ⟨((proverLR, proverSchnorr, proverResp), stEnd), hs_mem, ?_⟩, rfl⟩
        simp only [simulateQ_pure, StateT.run_pure, support_pure, Set.mem_singleton_iff]
        rfl
      rw [hw q, support_pure, Set.mem_singleton_iff, Prod.mk.injEq] at hmem
      exact hmem.1.symm
    have hAcc_tree : ∀ path : (i : Fin (k + 2)) → Fin (ipaThresholds k i),
        let ch := t.leaf path
        let w : Fˣ := cast (by simp [IPAChallengeFamily]) (ch ⟨0, by omega⟩)
        let uVec : Fin k → Fˣ := fun j =>
          cast (by dsimp [IPAChallengeFamily]; simp [Nat.succ_lt_succ j.isLt]) (ch ⟨j.val + 1, by omega⟩)
        let c : F := cast (by dsimp [IPAChallengeFamily]; simp) (ch ⟨k + 1, by omega⟩)
        let ls := Array.ofFn fun j : Fin k => (proverLR w j (fun i => uVec ⟨i.val, lt_trans i.isLt j.isLt⟩)).1
        let rs := Array.ofFn fun j : Fin k => (proverLR w j (fun i => uVec ⟨i.val, lt_trans i.isLt j.isLt⟩)).2
        let rS := proverSchnorr w uVec
        let (z1, z2) := proverResp w uVec c
        ipaAcceptsAtChallenges C.ipaOps uIpa (C.ckH ck) comm (C.commitChecked ck) rPoint vEval
          ls rs w.val (Array.ofFn fun j => (uVec j).val) rS c z1 z2 = true := fun path => by
      have hp := hAcc path
      rw [hF_eq (t.leaf path)] at hp
      exact hp
    have hresp_eq : (fun p => (F_tbl (t.leaf p)).2) = fun p =>
        let ch := t.leaf p
        let w : Fˣ := cast (by simp [IPAChallengeFamily]) (ch ⟨0, by omega⟩)
        let uVec : Fin k → Fˣ := fun j =>
          cast (by dsimp [IPAChallengeFamily]; simp [Nat.succ_lt_succ j.isLt]) (ch ⟨j.val + 1, by omega⟩)
        let c : F := cast (by dsimp [IPAChallengeFamily]; simp) (ch ⟨k + 1, by omega⟩)
        proverResp w uVec c := funext fun p => by
      rw [hF_eq (t.leaf p)]
    have hsound := ipa_threshold_tree_soundness hKey uIpa comm huIpa rPoint k hk hkPos hk62
      hlen hUS hCard vEval proverLR proverSchnorr proverResp t ht hAcc_tree
    dsimp only at hsound
    rw [hresp_eq]
    exact hsound
  obtain ⟨hprob, hcalls⟩ := Rewinding.ResetPolicy.recover_tree_bounds_honest
    Rewinding.fixedTape run (fun _ p => p.1)
    (Rewinding.isTreeFinder_thresholdFinder (IPAChallengeFamily F k) (ipaThresholds k) hk_bounds)
    extFun valid hext
  refine ⟨hcalls.trans hT_eq.le, ?_⟩
  have hL_inst (i₁ i₂ : SampleableType ((i : Fin (k + 2)) → IPAChallengeFamily F k i)) :
      Pr{let ok ← do let ch ← @uniformSample _ i₁; Prod.fst <$> run ch}[ok = true] =
      Pr{let ok ← do let ch ← @uniformSample _ i₂; Prod.fst <$> run ch}[ok = true] := by
    let _ : MeasurableSpace ((i : Fin (k + 2)) → IPAChallengeFamily F k i) := ⊤
    let _ : MeasurableSingletonClass ((i : Fin (k + 2)) → IPAChallengeFamily F k i) :=
      ⟨fun _ => MeasurableSet.of_discrete⟩
    have hirrel : (@uniformSample _ i₁ : ProbComp _) =ᵈ @uniformSample _ i₂ :=
      EvalDistEq.of_evalDist_eq (SampleableType.evalDist_uniformSample_inst_irrel i₁ i₂)
    simpa only [prEvent_norm] using
      (hirrel.bind_left (fun ch => Prod.fst <$> run ch)).prEvent_eq (fun ok => ok = true)
  have hL_eq :
      Pr{let ok ← do
           let ch ← $ᵗ ((i : Fin (k + 2)) → IPAChallengeFamily F k i)
           Prod.fst <$> run ch}[ok = true] =
      (∑ c, Pr{let a ← (do (simulateQ (Rewinding.coins (S := Unit)) (run c)).run' (← pure ())) }[a.1 = true]) /
        Fintype.card ((r : Fin (k + 2)) → IPAChallengeFamily F k r) := by
    have hmul := SampleableType.natCast_card_mul_prEvent_uniformSample_bind
      (fun ch => Prod.fst <$> run ch) (fun ok => ok = true)
    have hsum : (∑ x, Pr{let y ← Prod.fst <$> run x}[y = true]) =
        ∑ c, Pr{let a ← (do (simulateQ (Rewinding.coins (S := Unit)) (run c)).run' (← pure ())) }[a.1 = true] := by
      refine Finset.sum_congr rfl fun c _ => ?_
      rw [prEvent_map]
      simp only [run'_simulateQ_coins_unit]
    have hne0 : (Fintype.card ((i : Fin (k + 2)) → IPAChallengeFamily F k i) : ℝ≥0∞) ≠ 0 :=
      Nat.cast_ne_zero.mpr Fintype.card_ne_zero
    have hnet : (Fintype.card ((i : Fin (k + 2)) → IPAChallengeFamily F k i) : ℝ≥0∞) ≠ ⊤ :=
      ENNReal.natCast_ne_top _
    rw [hsum] at hmul
    simp only [prEvent_norm] at hmul ⊢
    rw [← hmul, div_eq_mul_inv, mul_comm _ _⁻¹, ← mul_assoc, ENNReal.inv_mul_cancel hne0 hnet, one_mul]
  rw [hL_inst _ _, hL_eq]
  refine hprob.trans (add_le_add herr_le (mul_le_of_le_one_left zero_le tsub_le_self))

/-- **Explicit Witness-Free Interactive `IPACore` Simulator (`I2c`, `D19` Layer A)**:
takes **only** public inputs `(ops, ckH, uIpa, comm, commitChecked, rPoint, vEval)` and verifier
challenges `(w, us, c)` — **zero** opening witness `(a, rA)`! Samples uniform curve elements
`L_j = [rL_j] • ckH`, `R_j = [rR_j] • ckH` (`j < k`) and final Schnorr responses `(z1, z2)`, then
solves uniquely in the curve group for `rSchnorr = rhs(z1, z2) - lhsWithoutRSchnorr`. -/
def simIPAInteractive {Affine Jacobian Scalar : Type} [PrimeField Scalar] [SampleableType Scalar]
    (ops : IPACurveOps Affine Jacobian Scalar) (ckH uIpa comm : Affine)
    (commitChecked : Array Scalar → Except String Jacobian)
    (rPoint : Array Scalar) (vEval : Scalar)
    (w : Scalar) (us : Array Scalar) (c : Scalar) :
    ProbComp (IPAProof Affine Scalar) := do
  let k := rPoint.size
  let rL ← SampleableType.vector Scalar k
  let rR ← SampleableType.vector Scalar k
  let z1 ← $ᵗ Scalar
  let z2 ← $ᵗ Scalar
  let ls := Array.ofFn fun j : Fin k => ops.jacToAffine (ops.affineScalarMul ckH rL[j.val])
  let rs := Array.ofFn fun j : Fin k => ops.jacToAffine (ops.affineScalarMul ckH rR[j.val])
  let uInvs := batchInvert us
  let b0 := computeFinalB rPoint us uInvs
  let s' := foldGenScalars z1 us uInvs
  let gAcc := match commitChecked s' with
    | .ok g => g
    | .error _ => ops.affineToJac ops.affineInf
  let uScaled := ops.jacToAffine (ops.affineScalarMul uIpa w)
  let lhsBase := ops.jacAdd (ops.affineScalarMul comm c) (ops.affineScalarMul uScaled (c * vEval))
  let lhsNoR := IPACore.verifyLhsLoop ops ls rs us uInvs c 0 lhsBase
  let rhs := ops.jacAdd (ops.jacAdd gAcc (ops.affineScalarMul uScaled (z1 * b0)))
    (ops.affineScalarMul ckH z2)
  let negLhsNoR := ops.affineScalarMul (ops.jacToAffine lhsNoR) (-1)
  let rSchnorr := ops.jacToAffine (ops.jacAdd rhs negLhsNoR)
  pure ⟨ls, rs, rSchnorr, z1, z2⟩

/-- Pure interactive `IPACore` prover at fixed challenges `(w, us, c)` over explicit randomness
`rand : IPARandomness Scalar` (matching `IPACore.proveWith` round-by-round). -/
def realIPAInteractiveLoop {Affine Jacobian Scalar : Type} [PrimeField Scalar]
    (ops : IPACurveOps Affine Jacobian Scalar) (uScaled ckH : Affine)
    (rand : IPARandomness Scalar) (us : Array Scalar) (k j : Nat)
    (aCur bCur : Array Scalar) (gCur : Array Affine) (rACur : Scalar)
    (ls rs : Array Affine) :
    Array Affine × Array Affine × Array Scalar × Array Scalar × Array Affine × Scalar :=
  if _hj : j < k then
    let half := aCur.size / 2
    let aL := aCur.extract 0 half; let aR := aCur.extract half (2 * half)
    let bL := bCur.extract 0 half; let bR := bCur.extract half (2 * half)
    let gL := gCur.extract 0 half; let gR := gCur.extract half (2 * half)
    let cL := MLE.innerProd aL bR; let cR := MLE.innerProd aR bL
    let rLj := rand.rL.getD j 0; let rRj := rand.rR.getD j 0
    let ljJ := ops.jacAdd (ops.jacAdd (ops.msm gR aL) (ops.affineScalarMul uScaled cL))
      (ops.affineScalarMul ckH rLj)
    let rjJ := ops.jacAdd (ops.jacAdd (ops.msm gL aR) (ops.affineScalarMul uScaled cR))
      (ops.affineScalarMul ckH rRj)
    let lrAff := ops.batchToAffine #[ljJ, rjJ]
    let lj := lrAff.getD 0 ops.affineInf; let rj := lrAff.getD 1 ops.affineInf
    let uj := us.getD j 1; let uInvj := uj⁻¹
    realIPAInteractiveLoop ops uScaled ckH rand us k (j + 1)
      (IPACore.foldScalarHalves aL aR uj uInvj)
      (IPACore.foldScalarHalves bL bR uInvj uj)
      (IPACore.foldGenHalves ops gL gR uInvj uj)
      (rACur + (uj * uj) * rLj + (uInvj * uInvj) * rRj)
      (ls.push lj) (rs.push rj)
  else
    (ls, rs, aCur, bCur, gCur, rACur)
termination_by k - j

/-- Pure interactive `IPACore` prover transcript at fixed challenges `(w, us, c)`.

This is a proof-side mirror of the runtime IPA prover written against explicit challenges. Its
agreement with the runtime prover (run on a transcript whose squeezes are those challenges) is not
stated in this module, so the interactive zero-knowledge statements are statements about this
mirror. The ROM statements (`compressedSNARK_layerA_rom_zk`, `compressedSNARK_endToEnd_rom_zk`) are
about `romProveCompressedSNARK` and do not depend on the mirror being faithful. -/
def realIPAInteractive {Affine Jacobian Scalar : Type} [PrimeField Scalar]
    (ops : IPACurveOps Affine Jacobian Scalar) (uIpa : Affine)
    (gens : Array Affine) (ckH comm : Affine)
    (rPoint : Array Scalar) (a : Array Scalar) (rA : Scalar)
    (w : Scalar) (us : Array Scalar) (c : Scalar)
    (rand : IPARandomness Scalar) : IPAProof Affine Scalar :=
  let _ := comm
  let k := rPoint.size; let bigK := 2 ^ k
  let uScaled := ops.jacToAffine (ops.affineScalarMul uIpa w)
  let (ls, rs, aFinal, bFinal, gFinal, rAFinal) :=
    realIPAInteractiveLoop ops uScaled ckH rand us k 0 a (EqPoly.evals rPoint)
      (gens.extract 0 bigK) rA (Array.emptyWithCapacity k) (Array.emptyWithCapacity k)
  let g0 := gFinal.getD 0 ops.affineInf
  let b0 := bFinal.getD 0 0
  let a0 := aFinal.getD 0 0
  let g0PlusB0U := ops.jacToAffine (ops.jacAdd (ops.affineToJac g0) (ops.affineScalarMul uScaled b0))
  let rSchnorr := ops.jacToAffine
    (ops.jacAdd (ops.affineScalarMul g0PlusB0U rand.schnorrD)
      (ops.affineScalarMul ckH rand.schnorrS))
  ⟨ls, rs, rSchnorr, c * a0 + rand.schnorrD, c * rAFinal + rand.schnorrS⟩

private theorem realIPAInteractiveLoop_indep
    {Affine Jacobian Scalar : Type} [PrimeField Scalar]
    (ops : IPACurveOps Affine Jacobian Scalar) (uScaled ckH : Affine)
    (rand₁ rand₂ : IPARandomness Scalar) (us : Array Scalar) (k : Nat)
    (hL : rand₁.rL = rand₂.rL) (hR : rand₁.rR = rand₂.rR) :
    ∀ (n j : Nat) (_hn : n = k - j)
      (aCur bCur : Array Scalar) (gCur : Array Affine) (rACur : Scalar) (lsAcc rsAcc : Array Affine),
      realIPAInteractiveLoop ops uScaled ckH rand₁ us k j aCur bCur gCur rACur lsAcc rsAcc =
      realIPAInteractiveLoop ops uScaled ckH rand₂ us k j aCur bCur gCur rACur lsAcc rsAcc := by
  intro n; induction n with
  | zero =>
    intro j hn aCur bCur gCur rACur lsAcc rsAcc
    conv_lhs => unfold realIPAInteractiveLoop
    conv_rhs => unfold realIPAInteractiveLoop
    simp [show ¬ j < k by omega]
  | succ n' ih =>
    intro j hn aCur bCur gCur rACur lsAcc rsAcc
    have hj : j < k := by omega
    conv_lhs => unfold realIPAInteractiveLoop
    conv_rhs => unfold realIPAInteractiveLoop
    simp only [hj, ↓reduceDIte, hL, hR]
    exact ih (j + 1) (by omega) _ _ _ _ _ _

private theorem realIPAInteractiveLoop_spec
    {F Comm Jac CK StdInst RelInst G : Type}
    [FieldModel F] [TranscriptField F] [AddCommGroup G]
    [C : LawfulCommitmentCurve F Comm Jac CK StdInst RelInst G]
    (hord : ∀ P : G, FieldModel.modulus F • P = 0)
    (uScaled ckH : Comm) (rand : IPARandomness F) (us : Array F) (k : Nat)
    (hus : us.size = k) (husNz : ∀ t (ht : t < k), us[t] ≠ 0)
    (huScaled : C.ipaOps.affineIsOnCurve uScaled = true)
    (hckH : C.ipaOps.affineIsOnCurve ckH = true) :
    ∀ (n j : Nat) (_hn : n = k - j) (_hj : j ≤ k) (_hUS : (2 ^ n) * 64 < USize.size)
      (aCur bCur : Array F) (gCur : Array Comm) (rACur rACurZ : F)
      (lsAcc rsAcc lsAccZ rsAccZ : Array Comm)
      (ha : aCur.size = 2 ^ n) (_hb : bCur.size = 2 ^ n) (hg : gCur.size = 2 ^ n)
      (_hg_on : ∀ i (hi : i < gCur.size), C.ipaOps.affineIsOnCurve gCur[i] = true),
      ∃ (lsTail rsTail lsTailZ rsTailZ : Array Comm) (aFinal bFinal : Array F)
        (gFinal : Array Comm) (rAFinal rAFinalZ : F),
        realIPAInteractiveLoop C.ipaOps uScaled ckH rand us k j aCur bCur gCur rACur lsAcc rsAcc =
          (lsAcc ++ lsTail, rsAcc ++ rsTail, aFinal, bFinal, gFinal, rAFinal) ∧
        realIPAInteractiveLoop C.ipaOps uScaled ckH IPARandomness.zero us k j aCur bCur gCur rACurZ lsAccZ rsAccZ =
          (lsAccZ ++ lsTailZ, rsAccZ ++ rsTailZ, aFinal, bFinal, gFinal, rAFinalZ) ∧
        lsTail.size = n ∧ rsTail.size = n ∧ lsTailZ.size = n ∧ rsTailZ.size = n ∧
        aFinal.size = 1 ∧ bFinal.size = 1 ∧ gFinal.size = 1 ∧
        C.ipaOps.affineIsOnCurve (gFinal.getD 0 C.ipaOps.affineInf) = true ∧
        (∀ t (_ht : t < n),
          C.ipaOps.affineIsOnCurve (lsTail.getD t C.ipaOps.affineInf) = true ∧
          C.ipaOps.affineIsOnCurve (rsTail.getD t C.ipaOps.affineInf) = true ∧
          C.ipaOps.affineIsOnCurve (lsTailZ.getD t C.ipaOps.affineInf) = true ∧
          C.ipaOps.affineIsOnCurve (rsTailZ.getD t C.ipaOps.affineInf) = true ∧
          C.toG (lsTail.getD t C.ipaOps.affineInf) =
            C.toG (lsTailZ.getD t C.ipaOps.affineInf) + (FieldModel.toNat (rand.rL.getD (j + t) 0)) • C.toG ckH ∧
          C.toG (rsTail.getD t C.ipaOps.affineInf) =
            C.toG (rsTailZ.getD t C.ipaOps.affineInf) + (FieldModel.toNat (rand.rR.getD (j + t) 0)) • C.toG ckH) ∧
        ((FieldModel.toNat (aFinal.getD 0 0)) • C.toG (gFinal.getD 0 C.ipaOps.affineInf) +
          (FieldModel.toNat (aFinal.getD 0 0 * bFinal.getD 0 0)) • C.toG uScaled +
          (FieldModel.toNat rAFinal) • C.toG ckH =
          (∑ i : Fin (2 ^ n),
            (FieldModel.toNat (aCur[i.val]'(ha.symm ▸ i.isLt))) • C.toG (gCur[i.val]'(hg.symm ▸ i.isLt)) +
            (FieldModel.toNat (MLE.innerProd aCur bCur)) • C.toG uScaled + (FieldModel.toNat rACur) • C.toG ckH) +
          ∑ t : Fin n,
            ((FieldModel.toNat (us[j + t.val]'(by omega) * us[j + t.val]'(by omega))) •
                C.toG (lsTail.getD t.val C.ipaOps.affineInf) +
             (FieldModel.toNat ((us[j + t.val]'(by omega))⁻¹ * (us[j + t.val]'(by omega))⁻¹)) •
                C.toG (rsTail.getD t.val C.ipaOps.affineInf))) ∧
        (∀ z1 : F,
          (FieldModel.toNat z1) • C.toG (gFinal.getD 0 C.ipaOps.affineInf) =
            ∑ i : Fin (2 ^ n),
              (FieldModel.toNat ((foldGenScalars z1 (us.extract j k) ((us.map (·⁻¹)).extract j k))[i.val]'(by
                rw [foldGenScalars_size, Array.size_extract, Array.size_extract, Array.size_map, hus, min_self]
                rw [show min k k - j = n by omega]; exact i.isLt))) •
                C.toG (gCur[i.val]'(hg.symm ▸ i.isLt))) ∧
        (bFinal.getD 0 0 =
          MLE.innerProd (foldGenScalars (1 : F) (us.extract j k) ((us.map (·⁻¹)).extract j k)) bCur) := by
  intro n; induction n with
  | zero =>
    intro j hn hj _ aCur bCur gCur rACur rACurZ lsAcc rsAcc lsAccZ rsAccZ ha hb hg hg_on
    simp only [Nat.pow_zero] at ha hb hg
    have hge : ¬ j < k := by omega
    have hres : realIPAInteractiveLoop C.ipaOps uScaled ckH rand us k j aCur bCur gCur rACur lsAcc rsAcc =
        (lsAcc ++ #[], rsAcc ++ #[], aCur, bCur, gCur, rACur) := by
      conv_lhs => unfold realIPAInteractiveLoop
      simp [hge]
    have hresZ : realIPAInteractiveLoop C.ipaOps uScaled ckH IPARandomness.zero us k j aCur bCur gCur rACurZ lsAccZ rsAccZ =
        (lsAccZ ++ #[], rsAccZ ++ #[], aCur, bCur, gCur, rACurZ) := by
      conv_lhs => unfold realIPAInteractiveLoop
      simp [hge]
    have hjk : j = k := by omega
    have hex1 : us.extract j k = #[] := Array.size_eq_zero_iff.mp (by simp [hjk])
    have hex2 : (us.map (·⁻¹)).extract j k = #[] := Array.size_eq_zero_iff.mp (by simp [hjk])
    have ha0 : aCur.getD 0 0 = aCur[0]'(by omega) := ArrayLemmas.array_getD_eq_getElem _ 0 _ (by omega)
    have hb0 : bCur.getD 0 0 = bCur[0]'(by omega) := ArrayLemmas.array_getD_eq_getElem _ 0 _ (by omega)
    have hg0 : gCur.getD 0 C.ipaOps.affineInf = gCur[0]'(by omega) := ArrayLemmas.array_getD_eq_getElem _ 0 _ (by omega)
    refine ⟨#[], #[], #[], #[], aCur, bCur, gCur, rACur, rACurZ,
      hres, hresZ, rfl, rfl, rfl, rfl, ha, hb, hg, by rw [hg0]; exact hg_on 0 (by omega),
      fun _ ht => absurd ht (Nat.not_lt_zero _), ?_, ?_, ?_⟩
    · rw [ha0, hb0, hg0, MLE.innerProd_eq_sum_of_size ha hb]; simp
    · intro z1
      have hfold : foldGenScalars z1 (us.extract j k) ((us.map (·⁻¹)).extract j k) = #[z1] := by
        rw [hex1, hex2]; unfold foldGenScalars foldGenScalarsLoop; simp
      rw [hg0]
      simp only [Nat.pow_zero, Fin.sum_univ_succ, Fin.sum_univ_zero, Fin.val_zero, add_zero, hfold]; rfl
    · have hfold : foldGenScalars (1 : F) (us.extract j k) ((us.map (·⁻¹)).extract j k) = #[1] := by
        rw [hex1, hex2]; unfold foldGenScalars foldGenScalarsLoop; simp
      rw [hb0, hfold, MLE.innerProd_eq_sum_of_size (n := 1) rfl hb]; simp
  | succ n' ih =>
    intro j hn hj hUS aCur bCur gCur rACur rACurZ lsAcc rsAcc lsAccZ rsAccZ ha hb hg hg_on
    have hjlt : j < k := by omega
    let half := 2 ^ n'
    have hpow : 2 ^ (n' + 1) = 2 * half := Nat.pow_succ'
    have ha2 : aCur.size = 2 * half := ha.trans hpow
    have hb2 : bCur.size = 2 * half := hb.trans hpow
    have hg2 : gCur.size = 2 * half := hg.trans hpow
    have hhalf_le : half * 64 < USize.size :=
      lt_of_le_of_lt (Nat.mul_le_mul_right 64 (Nat.pow_le_pow_right (by omega) (Nat.le_succ n'))) hUS
    have huj_eq : us.getD j 1 = us[j]'(hus ▸ hjlt) := ArrayLemmas.array_getD_eq_getElem us j 1 (hus ▸ hjlt)
    have huj : us[j]'(hus ▸ hjlt) ≠ 0 := husNz j hjlt
    set uj := us[j]'(hus ▸ hjlt)
    set uInvj := uj⁻¹
    let aL := aCur.extract 0 half; let aR := aCur.extract half (2 * half)
    let bL := bCur.extract 0 half; let bR := bCur.extract half (2 * half)
    let gL := gCur.extract 0 half; let gR := gCur.extract half (2 * half)
    let cL := MLE.innerProd aL bR; let cR := MLE.innerProd aR bL
    let ljJ := C.ipaOps.jacAdd (C.ipaOps.jacAdd (C.ipaOps.msm gR aL) (C.ipaOps.affineScalarMul uScaled cL))
      (C.ipaOps.affineScalarMul ckH (rand.rL.getD j 0))
    let rjJ := C.ipaOps.jacAdd (C.ipaOps.jacAdd (C.ipaOps.msm gL aR) (C.ipaOps.affineScalarMul uScaled cR))
      (C.ipaOps.affineScalarMul ckH (rand.rR.getD j 0))
    let lrAff := C.ipaOps.batchToAffine #[ljJ, rjJ]
    let lj := lrAff.getD 0 C.ipaOps.affineInf; let rj := lrAff.getD 1 C.ipaOps.affineInf
    let ljJZ := C.ipaOps.jacAdd (C.ipaOps.jacAdd (C.ipaOps.msm gR aL) (C.ipaOps.affineScalarMul uScaled cL))
      (C.ipaOps.affineScalarMul ckH (IPARandomness.zero.rL.getD j 0))
    let rjJZ := C.ipaOps.jacAdd (C.ipaOps.jacAdd (C.ipaOps.msm gL aR) (C.ipaOps.affineScalarMul uScaled cR))
      (C.ipaOps.affineScalarMul ckH (IPARandomness.zero.rR.getD j 0))
    let lrAffZ := C.ipaOps.batchToAffine #[ljJZ, rjJZ]
    let ljZ := lrAffZ.getD 0 C.ipaOps.affineInf; let rjZ := lrAffZ.getD 1 C.ipaOps.affineInf
    let aNext := IPACore.foldScalarHalves aL aR uj uInvj
    let bNext := IPACore.foldScalarHalves bL bR uInvj uj
    let gNext := IPACore.foldGenHalves C.ipaOps gL gR uInvj uj
    let rANext := rACur + (uj * uj) * rand.rL.getD j 0 + (uInvj * uInvj) * rand.rR.getD j 0
    let rANextZ := rACurZ + (uj * uj) * IPARandomness.zero.rL.getD j 0 +
      (uInvj * uInvj) * IPARandomness.zero.rR.getD j 0
    obtain ⟨hlj_on, hrj_on, haN, hbN, hgN, hgN_on, hgN_G, hstep_alg⟩ :=
      proveRoundsLoop_round_step (C := C) hord uScaled ckH rand j aCur bCur gCur rACur uj
        ha2 hb2 hg2 hhalf_le huScaled hckH hg_on huj
    obtain ⟨hljZ_on, hrjZ_on, _, _, _, _, _, _⟩ :=
      proveRoundsLoop_round_step (C := C) hord uScaled ckH IPARandomness.zero j aCur bCur gCur rACurZ uj
        ha2 hb2 hg2 hhalf_le huScaled hckH hg_on huj
    have haL : aL.size = half := by simp [aL, ha2]; omega
    have haR : aR.size = half := by simp [aR, ha2]; omega
    have hgL : gL.size = half := by simp [gL, hg2]; omega
    have hgR : gR.size = half := by simp [gR, hg2]; omega
    have hgL_on : ∀ i (hi : i < gL.size), C.ipaOps.affineIsOnCurve gL[i] = true := fun i hi => by
      simp only [gL, Array.getElem_extract, Nat.zero_add]; exact hg_on i (by rw [hg2]; omega)
    have hgR_on : ∀ i (hi : i < gR.size), C.ipaOps.affineIsOnCurve gR[i] = true := fun i hi => by
      simp only [gR, Array.getElem_extract]; exact hg_on (half + i) (by rw [hg2]; omega)
    have hL_diff : C.toG lj = C.toG ljZ + (FieldModel.toNat (rand.rL.getD j 0)) • C.toG ckH := by
      have hm := C.msm_onCurve gR aL (by omega) hgR_on
      have hc := C.affineScalarMul_onCurve uScaled cL huScaled
      have hr := C.affineScalarMul_onCurve ckH (rand.rL.getD j 0) hckH
      have hrZ := C.affineScalarMul_onCurve ckH (IPARandomness.zero.rL.getD j 0) hckH
      have hlr_sz : lrAff.size = 2 := by dsimp [lrAff]; rw [C.batchToAffine_size]; simp
      have hlrZ_sz : lrAffZ.size = 2 := by dsimp [lrAffZ]; rw [C.batchToAffine_size]; simp
      have hlj_eq : lj = C.ipaOps.jacToAffine ljJ := by
        dsimp only [lj]
        rw [ArrayLemmas.array_getD_eq_getElem lrAff 0 _ (by omega)]
        simpa [lrAff] using C.batchToAffine_getElem #[ljJ, rjJ] 0 (by simp)
      have hljZ_eq : ljZ = C.ipaOps.jacToAffine ljJZ := by
        dsimp only [ljZ]
        rw [ArrayLemmas.array_getD_eq_getElem lrAffZ 0 _ (by omega)]
        simpa [lrAffZ] using C.batchToAffine_getElem #[ljJZ, rjJZ] 0 (by simp)
      have hz0 : IPARandomness.zero.rL.getD j (0 : F) = 0 := by simp [IPARandomness.zero]
      rw [hlj_eq, hljZ_eq,
        C.jacToAffine_toG ljJ (C.jacAdd_onCurve _ _ (C.jacAdd_onCurve _ _ hm hc) hr),
        C.jacToAffine_toG ljJZ (C.jacAdd_onCurve _ _ (C.jacAdd_onCurve _ _ hm hc) hrZ)]
      dsimp only [ljJ, ljJZ]
      rw [C.jacAdd_toG _ _ (C.jacAdd_onCurve _ _ hm hc) hr,
        C.jacAdd_toG _ _ (C.jacAdd_onCurve _ _ hm hc) hrZ,
        C.affineScalarMul_toG ckH (rand.rL.getD j 0) hckH,
        C.affineScalarMul_toG ckH (IPARandomness.zero.rL.getD j 0) hckH,
        hz0, FieldModel.toNat_zero, zero_smul, add_zero]
    have hR_diff : C.toG rj = C.toG rjZ + (FieldModel.toNat (rand.rR.getD j 0)) • C.toG ckH := by
      have hm := C.msm_onCurve gL aR (by omega) hgL_on
      have hc := C.affineScalarMul_onCurve uScaled cR huScaled
      have hr := C.affineScalarMul_onCurve ckH (rand.rR.getD j 0) hckH
      have hrZ := C.affineScalarMul_onCurve ckH (IPARandomness.zero.rR.getD j 0) hckH
      have hlr_sz : lrAff.size = 2 := by dsimp [lrAff]; rw [C.batchToAffine_size]; simp
      have hlrZ_sz : lrAffZ.size = 2 := by dsimp [lrAffZ]; rw [C.batchToAffine_size]; simp
      have hrj_eq : rj = C.ipaOps.jacToAffine rjJ := by
        dsimp only [rj]
        rw [ArrayLemmas.array_getD_eq_getElem lrAff 1 _ (by omega)]
        simpa [lrAff] using C.batchToAffine_getElem #[ljJ, rjJ] 1 (by simp)
      have hrjZ_eq : rjZ = C.ipaOps.jacToAffine rjJZ := by
        dsimp only [rjZ]
        rw [ArrayLemmas.array_getD_eq_getElem lrAffZ 1 _ (by omega)]
        simpa [lrAffZ] using C.batchToAffine_getElem #[ljJZ, rjJZ] 1 (by simp)
      have hz0 : IPARandomness.zero.rR.getD j (0 : F) = 0 := by simp [IPARandomness.zero]
      rw [hrj_eq, hrjZ_eq,
        C.jacToAffine_toG rjJ (C.jacAdd_onCurve _ _ (C.jacAdd_onCurve _ _ hm hc) hr),
        C.jacToAffine_toG rjJZ (C.jacAdd_onCurve _ _ (C.jacAdd_onCurve _ _ hm hc) hrZ)]
      dsimp only [rjJ, rjJZ]
      rw [C.jacAdd_toG _ _ (C.jacAdd_onCurve _ _ hm hc) hr,
        C.jacAdd_toG _ _ (C.jacAdd_onCurve _ _ hm hc) hrZ,
        C.affineScalarMul_toG ckH (rand.rR.getD j 0) hckH,
        C.affineScalarMul_toG ckH (IPARandomness.zero.rR.getD j 0) hckH,
        hz0, FieldModel.toNat_zero, zero_smul, add_zero]
    obtain ⟨lsTail', rsTail', lsTailZ', rsTailZ', aFinal, bFinal, gFinal, rAFinal, rAFinalZ,
        hloop, hloopZ, hsz1, hsz2, hsz1Z, hsz2Z, haF, hbF, hgF, hgF_on, htail, halg, hgen, hb_rec⟩ :=
      ih (j + 1) (by omega) (by omega) hhalf_le aNext bNext gNext rANext rANextZ
        (lsAcc.push lj) (rsAcc.push rj) (lsAccZ.push ljZ) (rsAccZ.push rjZ)
        haN hbN hgN hgN_on
    have hstep_eq' : realIPAInteractiveLoop C.ipaOps uScaled ckH rand us k j aCur bCur gCur rACur lsAcc rsAcc =
        (lsAcc ++ (#[lj] ++ lsTail'), rsAcc ++ (#[rj] ++ rsTail'), aFinal, bFinal, gFinal, rAFinal) := by
      conv_lhs => unfold realIPAInteractiveLoop
      simp only [hjlt, ↓reduceDIte, huj_eq]
      rw [show aCur.size / 2 = half by rw [ha2]; omega]
      erw [hloop]
      rw [Array.push_eq_append, Array.push_eq_append, Array.append_assoc, Array.append_assoc]
    have hstepZ_eq' : realIPAInteractiveLoop C.ipaOps uScaled ckH IPARandomness.zero us k j aCur bCur gCur rACurZ lsAccZ rsAccZ =
        (lsAccZ ++ (#[ljZ] ++ lsTailZ'), rsAccZ ++ (#[rjZ] ++ rsTailZ'), aFinal, bFinal, gFinal, rAFinalZ) := by
      conv_lhs => unfold realIPAInteractiveLoop
      simp only [hjlt, ↓reduceDIte, huj_eq]
      rw [show aCur.size / 2 = half by rw [ha2]; omega]
      erw [hloopZ]
      rw [Array.push_eq_append, Array.push_eq_append, Array.append_assoc, Array.append_assoc]
    refine ⟨#[lj] ++ lsTail', #[rj] ++ rsTail', #[ljZ] ++ lsTailZ', #[rjZ] ++ rsTailZ',
      aFinal, bFinal, gFinal, rAFinal, rAFinalZ, hstep_eq', hstepZ_eq',
      by simp [hsz1]; omega, by simp [hsz2]; omega, by simp [hsz1Z]; omega, by simp [hsz2Z]; omega,
      haF, hbF, hgF, hgF_on, ?_, ?_, ?_, ?_⟩
    · intro t ht
      cases t with
      | zero =>
        have h01 : (#[lj] ++ lsTail').getD 0 C.ipaOps.affineInf = lj := by
          rw [ArrayLemmas.array_getD_eq_getElem _ 0 _ (by simp [hsz1]), Array.getElem_append_left (by simp)]; rfl
        have h02 : (#[rj] ++ rsTail').getD 0 C.ipaOps.affineInf = rj := by
          rw [ArrayLemmas.array_getD_eq_getElem _ 0 _ (by simp [hsz2]), Array.getElem_append_left (by simp)]; rfl
        have h03 : (#[ljZ] ++ lsTailZ').getD 0 C.ipaOps.affineInf = ljZ := by
          rw [ArrayLemmas.array_getD_eq_getElem _ 0 _ (by simp [hsz1Z]), Array.getElem_append_left (by simp)]; rfl
        have h04 : (#[rjZ] ++ rsTailZ').getD 0 C.ipaOps.affineInf = rjZ := by
          rw [ArrayLemmas.array_getD_eq_getElem _ 0 _ (by simp [hsz2Z]), Array.getElem_append_left (by simp)]; rfl
        simp only [Nat.add_zero, h01, h02, h03, h04]
        exact ⟨hlj_on, hrj_on, hljZ_on, hrjZ_on, hL_diff, hR_diff⟩
      | succ t' =>
        have hht' := htail t' (by omega)
        have h1 : (#[lj] ++ lsTail').getD (t' + 1) C.ipaOps.affineInf = lsTail'.getD t' C.ipaOps.affineInf := by
          rw [ArrayLemmas.array_getD_eq_getElem _ (t' + 1) _ (by simp [hsz1]; omega),
            ArrayLemmas.array_getD_eq_getElem lsTail' t' _ (by omega),
            Array.getElem_append_right (by simp)]
          simp
        have h2 : (#[rj] ++ rsTail').getD (t' + 1) C.ipaOps.affineInf = rsTail'.getD t' C.ipaOps.affineInf := by
          rw [ArrayLemmas.array_getD_eq_getElem _ (t' + 1) _ (by simp [hsz2]; omega),
            ArrayLemmas.array_getD_eq_getElem rsTail' t' _ (by omega),
            Array.getElem_append_right (by simp)]
          simp
        have h3 : (#[ljZ] ++ lsTailZ').getD (t' + 1) C.ipaOps.affineInf = lsTailZ'.getD t' C.ipaOps.affineInf := by
          rw [ArrayLemmas.array_getD_eq_getElem _ (t' + 1) _ (by simp [hsz1Z]; omega),
            ArrayLemmas.array_getD_eq_getElem lsTailZ' t' _ (by omega),
            Array.getElem_append_right (by simp)]
          simp
        have h4 : (#[rjZ] ++ rsTailZ').getD (t' + 1) C.ipaOps.affineInf = rsTailZ'.getD t' C.ipaOps.affineInf := by
          rw [ArrayLemmas.array_getD_eq_getElem _ (t' + 1) _ (by simp [hsz2Z]; omega),
            ArrayLemmas.array_getD_eq_getElem rsTailZ' t' _ (by omega),
            Array.getElem_append_right (by simp)]
          simp
        rw [h1, h2, h3, h4, show j + (t' + 1) = j + 1 + t' by omega]
        exact hht'
    · rw [halg, hstep_alg, Fin.sum_univ_succ]
      have hinit_eq : (∑ i : Fin (2 * half), (FieldModel.toNat (aCur[i.val]'(ha2.symm ▸ i.isLt))) • C.toG (gCur[i.val]'(hg2.symm ▸ i.isLt))) =
          ∑ i : Fin (2 ^ (n' + 1)), (FieldModel.toNat (aCur[i.val]'(ha.symm ▸ i.isLt))) • C.toG (gCur[i.val]'(hg.symm ▸ i.isLt)) :=
        Fintype.sum_equiv (finCongr hpow.symm) _ _ fun _ => rfl
      have h0L : (#[lj] ++ lsTail').getD 0 C.ipaOps.affineInf = lj := by
        rw [ArrayLemmas.array_getD_eq_getElem _ 0 _ (by simp [hsz1]), Array.getElem_append_left (by simp)]; rfl
      have h0R : (#[rj] ++ rsTail').getD 0 C.ipaOps.affineInf = rj := by
        rw [ArrayLemmas.array_getD_eq_getElem _ 0 _ (by simp [hsz2]), Array.getElem_append_left (by simp)]; rfl
      have hsucc_sum :
          (∑ t : Fin n',
            ((FieldModel.toNat (us[j + 1 + t.val]'(by omega) * us[j + 1 + t.val]'(by omega))) •
                C.toG (lsTail'.getD t.val C.ipaOps.affineInf) +
             (FieldModel.toNat ((us[j + 1 + t.val]'(by omega))⁻¹ * (us[j + 1 + t.val]'(by omega))⁻¹)) •
                C.toG (rsTail'.getD t.val C.ipaOps.affineInf))) =
          ∑ t : Fin n',
            ((FieldModel.toNat (us[j + t.succ.val]'(by omega) * us[j + t.succ.val]'(by omega))) •
                C.toG ((#[lj] ++ lsTail').getD t.succ.val C.ipaOps.affineInf) +
             (FieldModel.toNat ((us[j + t.succ.val]'(by omega))⁻¹ * (us[j + t.succ.val]'(by omega))⁻¹)) •
                C.toG ((#[rj] ++ rsTail').getD t.succ.val C.ipaOps.affineInf)) :=
        Finset.sum_congr rfl fun t _ => by
          have h1L : (#[lj] ++ lsTail').getD t.succ.val C.ipaOps.affineInf = lsTail'.getD t.val C.ipaOps.affineInf := by
            rw [ArrayLemmas.array_getD_eq_getElem _ t.succ.val _ (by simp [hsz1]; omega),
              ArrayLemmas.array_getD_eq_getElem lsTail' t.val _ (by omega),
              Array.getElem_append_right (by simp)]
            simp
          have h1R : (#[rj] ++ rsTail').getD t.succ.val C.ipaOps.affineInf = rsTail'.getD t.val C.ipaOps.affineInf := by
            rw [ArrayLemmas.array_getD_eq_getElem _ t.succ.val _ (by simp [hsz2]; omega),
              ArrayLemmas.array_getD_eq_getElem rsTail' t.val _ (by omega),
              Array.getElem_append_right (by simp)]
            simp
          have hidx : j + 1 + t.val = j + t.succ.val := by rw [Fin.val_succ]; omega
          simp only [h1L, h1R, hidx]
      simp only [Fin.val_zero, Nat.add_zero]
      rw [← hsucc_sum, h0L, h0R, hinit_eq]
      abel
    · intro z1
      have hexU : us.extract j k = #[uj] ++ us.extract (j + 1) k := extract_cons' us hjlt (hus ▸ le_refl k)
      have hexI : (us.map (·⁻¹)).extract j k = #[uInvj] ++ (us.map (·⁻¹)).extract (j + 1) k := by
        simpa [uj, uInvj] using extract_cons' (us.map (·⁻¹)) hjlt (by simp [hus])
      have hfold_split :
          foldGenScalars z1 (us.extract j k) ((us.map (·⁻¹)).extract j k) =
            (foldGenScalars z1 (us.extract (j + 1) k) ((us.map (·⁻¹)).extract (j + 1) k)).map (uInvj * ·) ++
            (foldGenScalars z1 (us.extract (j + 1) k) ((us.map (·⁻¹)).extract (j + 1) k)).map (uj * ·) := by
        rw [hexU, hexI, foldGenScalars_cons, mul_comm z1 uInvj, mul_comm z1 uj,
          foldGenScalars_map_mul, foldGenScalars_map_mul]
      have hrest_sz : (foldGenScalars z1 (us.extract (j + 1) k) ((us.map (·⁻¹)).extract (j + 1) k)).size = half := by
        rw [foldGenScalars_size, Array.size_extract, Array.size_extract, Array.size_map, hus, min_self]
        rw [show min k k - (j + 1) = n' by omega]
      have hleft_sz : ((foldGenScalars z1 (us.extract (j + 1) k) ((us.map (·⁻¹)).extract (j + 1) k)).map (uInvj * ·)).size = half := by
        simp [hrest_sz]
      have hsum_congr :
          (∑ i : Fin (2 ^ (n' + 1)),
            (FieldModel.toNat ((foldGenScalars z1 (us.extract j k) ((us.map (·⁻¹)).extract j k))[i.val]'(by
              rw [foldGenScalars_size, Array.size_extract, Array.size_extract, Array.size_map, hus, min_self]
              rw [show min k k - j = n' + 1 by omega]; exact i.isLt))) • C.toG (gCur[i.val]'(hg.symm ▸ i.isLt))) =
          ∑ i : Fin (2 * half),
            (FieldModel.toNat ((foldGenScalars z1 (us.extract j k) ((us.map (·⁻¹)).extract j k))[i.val]'(by
              rw [foldGenScalars_size, Array.size_extract, Array.size_extract, Array.size_map, hus, min_self]
              rw [show min k k - j = n' + 1 by omega]; omega))) • C.toG (gCur[i.val]'(hg2.symm ▸ i.isLt)) :=
        Fintype.sum_equiv (finCongr hpow) _ _ fun _ => rfl
      rw [hgen z1, hsum_congr,
        sum_fin_two_mul_ipa half (fun i hi => (FieldModel.toNat ((foldGenScalars z1 (us.extract j k) ((us.map (·⁻¹)).extract j k))[i]'(by
          rw [foldGenScalars_size, Array.size_extract, Array.size_extract, Array.size_map, hus, min_self]
          rw [show min k k - j = n' + 1 by omega]; omega))) • C.toG (gCur[i]'(hg2.symm ▸ hi))),
        ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [hgN_G i.val i.isLt, smul_add]
      have hL_s : (foldGenScalars z1 (us.extract j k) ((us.map (·⁻¹)).extract j k))[i.val]'(by
            rw [foldGenScalars_size, Array.size_extract, Array.size_extract, Array.size_map, hus, min_self]
            rw [show min k k - j = n' + 1 by omega]; omega) =
          (foldGenScalars z1 (us.extract (j + 1) k) ((us.map (·⁻¹)).extract (j + 1) k))[i.val]'(by
            rw [hrest_sz]; exact i.isLt) * uInvj := by
        simp only [hfold_split]; rw [Array.getElem_append_left (by omega)]; simp [mul_comm uInvj]
      have hR_s : (foldGenScalars z1 (us.extract j k) ((us.map (·⁻¹)).extract j k))[half + i.val]'(by
            rw [foldGenScalars_size, Array.size_extract, Array.size_extract, Array.size_map, hus, min_self]
            rw [show min k k - j = n' + 1 by omega]; omega) =
          (foldGenScalars z1 (us.extract (j + 1) k) ((us.map (·⁻¹)).extract (j + 1) k))[i.val]'(by
            rw [hrest_sz]; exact i.isLt) * uj := by
        simp only [hfold_split]; rw [Array.getElem_append_right (by omega)]; simp [hleft_sz, mul_comm uj]
      have hgL_i : gL[i.val]'(by simp [gL, hg2]; omega) = gCur[i.val]'(hg2.symm ▸ (by omega)) := by simp [gL]
      have hgR_i : gR[i.val]'(by simp [gR, hg2]; omega) = gCur[half + i.val]'(hg2.symm ▸ (by omega)) := by simp [gR]
      rw [hL_s, hR_s, hgL_i, hgR_i, toNat_mul_smul (hord _), toNat_mul_smul (hord _)]
    · have hexU : us.extract j k = #[uj] ++ us.extract (j + 1) k := extract_cons' us hjlt (hus ▸ le_refl k)
      have hexI : (us.map (·⁻¹)).extract j k = #[uInvj] ++ (us.map (·⁻¹)).extract (j + 1) k := by
        simpa [uj, uInvj] using extract_cons' (us.map (·⁻¹)) hjlt (by simp [hus])
      have hfold_split :
          foldGenScalars (1 : F) (us.extract j k) ((us.map (·⁻¹)).extract j k) =
            (foldGenScalars (1 : F) (us.extract (j + 1) k) ((us.map (·⁻¹)).extract (j + 1) k)).map (uInvj * ·) ++
            (foldGenScalars (1 : F) (us.extract (j + 1) k) ((us.map (·⁻¹)).extract (j + 1) k)).map (uj * ·) := by
        rw [hexU, hexI, foldGenScalars_cons, one_mul, one_mul,
          show foldGenScalars uInvj (us.extract (j + 1) k) ((us.map (·⁻¹)).extract (j + 1) k) =
            (foldGenScalars (1 : F) (us.extract (j + 1) k) ((us.map (·⁻¹)).extract (j + 1) k)).map (uInvj * ·) by
            conv_lhs => rw [← mul_one uInvj, foldGenScalars_map_mul],
          show foldGenScalars uj (us.extract (j + 1) k) ((us.map (·⁻¹)).extract (j + 1) k) =
            (foldGenScalars (1 : F) (us.extract (j + 1) k) ((us.map (·⁻¹)).extract (j + 1) k)).map (uj * ·) by
            conv_lhs => rw [← mul_one uj, foldGenScalars_map_mul]]
      have hbL_sz : bL.size = half := by simp [bL, hb2]; omega
      have hbR_sz : bR.size = half := by simp [bR, hb2]; omega
      have hs1_sz : (foldGenScalars (1 : F) (us.extract (j + 1) k) ((us.map (·⁻¹)).extract (j + 1) k)).size = half := by
        rw [foldGenScalars_size, Array.size_extract, Array.size_extract, Array.size_map, hus, min_self]
        rw [show min k k - (j + 1) = n' by omega]
      rw [hb_rec, hfold_split]
      conv_rhs => rw [(extract_append_two_mul_ipa bCur hb2).symm]
      rw [MLE.innerProd_append (by simp [hs1_sz, hb2]; omega), MLE.innerProd_map_left, MLE.innerProd_map_left,
        MLE.innerProd_eq_sum_of_size hs1_sz hbN, MLE.innerProd_eq_sum_of_size hs1_sz hbL_sz,
        MLE.innerProd_eq_sum_of_size hs1_sz hbR_sz, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [IPACore.foldScalarHalves_getElem bL bR uInvj uj (hbN.symm ▸ i.isLt)]; ring

private def simIPADet {Affine Jacobian Scalar : Type} [PrimeField Scalar]
    (ops : IPACurveOps Affine Jacobian Scalar) (ckH uIpa comm : Affine)
    (commitChecked : Array Scalar → Except String Jacobian)
    (rPoint : Array Scalar) (vEval w : Scalar) (us : Array Scalar) (c : Scalar)
    (rL rR : Vector Scalar rPoint.size) (z1 z2 : Scalar) : IPAProof Affine Scalar :=
  let k := rPoint.size
  let ls := Array.ofFn fun j : Fin k => ops.jacToAffine (ops.affineScalarMul ckH rL[j.val])
  let rs := Array.ofFn fun j : Fin k => ops.jacToAffine (ops.affineScalarMul ckH rR[j.val])
  let uInvs := batchInvert us
  let b0 := computeFinalB rPoint us uInvs
  let s' := foldGenScalars z1 us uInvs
  let gAcc := match commitChecked s' with
    | .ok g => g
    | .error _ => ops.affineToJac ops.affineInf
  let uScaled := ops.jacToAffine (ops.affineScalarMul uIpa w)
  let lhsBase := ops.jacAdd (ops.affineScalarMul comm c) (ops.affineScalarMul uScaled (c * vEval))
  let lhsNoR := IPACore.verifyLhsLoop ops ls rs us uInvs c 0 lhsBase
  let rhs := ops.jacAdd (ops.jacAdd gAcc (ops.affineScalarMul uScaled (z1 * b0)))
    (ops.affineScalarMul ckH z2)
  let negLhsNoR := ops.affineScalarMul (ops.jacToAffine lhsNoR) (-1)
  let rSchnorr := ops.jacToAffine (ops.jacAdd rhs negLhsNoR)
  ⟨ls, rs, rSchnorr, z1, z2⟩

private theorem ipa_real_eq_simDet
    {F Comm Jac CK StdInst RelInst G : Type}
    [FieldModel F] [TranscriptField F] [AddCommGroup G]
    [C : LawfulCommitmentCurve F Comm Jac CK StdInst RelInst G]
    {ck : CK} (hKey : LawfulCommitmentKey (C := C) ck)
    (uIpa comm : Comm) (huIpa : C.ipaOps.affineIsOnCurve uIpa = true)
    (rPoint : Array F) (hlen : 2 ^ rPoint.size ≤ (C.ckGens ck).size) (hUS : 2 ^ rPoint.size * 64 < USize.size)
    (a : Array F) (rA vEval : F) (ha : a.size = 2 ^ rPoint.size)
    (hcomm : comm = C.commitBlindedAffine ck a rA)
    (heval : vEval = MLE.innerProd a (EqPoly.evals rPoint))
    (w : F) (us : Array F) (hus : us.size = rPoint.size) (husNz : ∀ j (hj : j < rPoint.size), us[j] ≠ 0)
    (c : F)
    (lsZ0 rsZ0 : Array Comm) (hlsZ0 : lsZ0.size = rPoint.size) (hrsZ0 : rsZ0.size = rPoint.size)
    (aZ0 bZ0 : Array F) (gZ0 : Array Comm) (rAZ0 : F)
    (hresZ0 : realIPAInteractiveLoop C.ipaOps (C.ipaOps.jacToAffine (C.ipaOps.affineScalarMul uIpa w))
      (C.ckH ck) IPARandomness.zero us rPoint.size 0 a (EqPoly.evals rPoint)
      ((C.ckGens ck).extract 0 (2 ^ rPoint.size)) rA #[] #[] = (lsZ0, rsZ0, aZ0, bZ0, gZ0, rAZ0))
    (shiftL shiftR : Fin rPoint.size → F)
    (hshiftL : ∀ j : Fin rPoint.size,
      (FieldModel.toNat (shiftL j)) • C.toG (C.ckH ck) = C.toG (lsZ0[j.val]'(hlsZ0.symm ▸ j.isLt)))
    (hshiftR : ∀ j : Fin rPoint.size,
      (FieldModel.toNat (shiftR j)) • C.toG (C.ckH ck) = C.toG (rsZ0[j.val]'(hrsZ0.symm ▸ j.isLt)))
    (rL rR : Vector F rPoint.size) (d s : F) :
    let uScaled := C.ipaOps.jacToAffine (C.ipaOps.affineScalarMul uIpa w)
    let rAFn := (realIPAInteractiveLoop C.ipaOps uScaled (C.ckH ck)
      { rL := rL.toArray, rR := rR.toArray, schnorrD := 0, schnorrS := 0 }
      us rPoint.size 0 a (EqPoly.evals rPoint) ((C.ckGens ck).extract 0 (2 ^ rPoint.size)) rA #[] #[]).2.2.2.2.2
    realIPAInteractive C.ipaOps uIpa (C.ckGens ck) (C.ckH ck) comm rPoint a rA w us c
      { rL := rL.toArray, rR := rR.toArray, schnorrD := d, schnorrS := s } =
    simIPADet C.ipaOps (C.ckH ck) uIpa comm (C.commitChecked ck) rPoint vEval w us c
      (Vector.ofFn fun j => shiftL j + rL[j.val])
      (Vector.ofFn fun j => shiftR j + rR[j.val])
      (c * aZ0.getD 0 0 + d) (c * rAFn + s) := by
  let _ : Module F G := FieldModel.moduleOfOrderDvd hKey.order_dvd
  let uScaled := C.ipaOps.jacToAffine (C.ipaOps.affineScalarMul uIpa w)
  have huScaled_on : C.ipaOps.affineIsOnCurve uScaled = true :=
    C.jacToAffine_onCurve _ (C.affineScalarMul_onCurve uIpa w huIpa)
  have hC_on : C.ipaOps.affineIsOnCurve comm = true := by
    rw [hcomm]; exact hKey.commitBlindedAffine_isOnCurve a rA (ha ▸ hlen)
  have hC_open : C.toG comm =
      (∑ i : Fin (2 ^ rPoint.size), (FieldModel.toNat (a[i.val]'(ha.symm ▸ i.isLt))) •
        C.toG ((C.ckGens ck)[i.val]'(lt_of_lt_of_le i.isLt hlen))) +
      (FieldModel.toNat rA) • C.toG (C.ckH ck) := by
    rw [hcomm]; exact CommitmentModel.commitBlindedAffine_toG_fin hKey a ha rA hlen
  let bInit := EqPoly.evals rPoint
  let gInit := (C.ckGens ck).extract 0 (2 ^ rPoint.size)
  have hb_sz : bInit.size = 2 ^ rPoint.size := by simp [bInit, EqPoly.evals_size]
  have hg_sz : gInit.size = 2 ^ rPoint.size := by simp [gInit, hlen]
  have hg_on : ∀ i (hi : i < gInit.size), C.ipaOps.affineIsOnCurve gInit[i] = true := fun i hi => by
    simp only [gInit, Array.getElem_extract, Nat.zero_add]; exact hKey.gens_onCurve i (by rw [hg_sz] at hi; omega)
  let rand : IPARandomness F := { rL := rL.toArray, rR := rR.toArray, schnorrD := d, schnorrS := s }
  have hspec := realIPAInteractiveLoop_spec (C := C) hKey.order_dvd uScaled (C.ckH ck)
    rand us rPoint.size hus husNz huScaled_on hKey.h_onCurve rPoint.size 0 (Nat.sub_zero _).symm (Nat.zero_le _)
    hUS a bInit gInit rA rA #[] #[] #[] #[] ha hb_sz hg_sz hg_on
  rcases hspec with ⟨lsT, rsT, lsTZ, rsTZ, aFinal, bFinal, gFinal, rAFinal, rAFinalZ,
    hloop_eq, hloopZ_eq, hls_sz, hrs_sz, _, _, _, _, _, hg0_on,
    htail, halg, hgen, hb_rec⟩
  simp only [Array.empty_append] at hloop_eq hloopZ_eq
  have hcmp := hloopZ_eq.symm.trans hresZ0
  simp only [Prod.mk.injEq] at hcmp
  rcases hcmp with ⟨hlsZ_eq, hrsZ_eq, haZ_eq, hbZ_eq, hgZ_eq, _⟩
  subst hlsZ_eq; subst hrsZ_eq; subst haZ_eq; subst hbZ_eq; subst hgZ_eq
  have hcap : (Array.emptyWithCapacity rPoint.size : Array Comm) = #[] := Array.toList_inj.mp rfl
  let rAFn := (realIPAInteractiveLoop C.ipaOps uScaled (C.ckH ck)
    { rL := rL.toArray, rR := rR.toArray, schnorrD := 0, schnorrS := 0 }
    us rPoint.size 0 a bInit gInit rA #[] #[]).2.2.2.2.2
  have hloop_indep : rAFinal = rAFn := by
    have hi := realIPAInteractiveLoop_indep C.ipaOps uScaled (C.ckH ck) rand
      { rL := rL.toArray, rR := rR.toArray, schnorrD := 0, schnorrS := 0 } us rPoint.size rfl rfl rPoint.size 0 rfl
      a bInit gInit rA #[] #[]
    have h1 : (realIPAInteractiveLoop C.ipaOps uScaled (C.ckH ck) rand us rPoint.size 0 a bInit gInit rA #[] #[]).2.2.2.2.2 = rAFinal := by
      rw [hloop_eq]
    exact h1.symm.trans (congrArg (fun x => x.2.2.2.2.2) hi)
  have hls_eq : lsT = Array.ofFn fun j : Fin rPoint.size =>
      C.ipaOps.jacToAffine (C.ipaOps.affineScalarMul (C.ckH ck) (shiftL j + rL[j.val])) := by
    refine Array.ext (by simp [hls_sz]) fun j hj1 _ => ?_
    have hj : j < rPoint.size := hls_sz ▸ hj1
    have ht := htail j hj
    simp only [Nat.zero_add] at ht
    have hget : rand.rL.getD j 0 = rL[j] := by
      rw [ArrayLemmas.array_getD_eq_getElem _ j 0 (by simp [rand, hj])]; rfl
    have hlsT_j : lsT.getD j C.ipaOps.affineInf = lsT[j]'(hls_sz ▸ hj) :=
      ArrayLemmas.array_getD_eq_getElem _ j _ (by omega)
    have hlsTZ_j : lsTZ.getD j C.ipaOps.affineInf = lsTZ[j]'(hlsZ0.symm ▸ hj) :=
      ArrayLemmas.array_getD_eq_getElem _ j _ (by omega)
    rw [hlsT_j, hlsTZ_j] at ht
    have hsc := C.affineScalarMul_onCurve (C.ckH ck) (shiftL ⟨j, hj⟩ + rL[j]) hKey.h_onCurve
    rw [Array.getElem_ofFn]
    apply C.toG_injective ht.1 (C.jacToAffine_onCurve _ hsc)
    rw [ht.2.2.2.2.1, hget, ← hshiftL ⟨j, hj⟩, ← toNat_add_smul (hKey.order_dvd _),
      C.jacToAffine_toG _ hsc, C.affineScalarMul_toG _ _ hKey.h_onCurve]
  have hrs_eq : rsT = Array.ofFn fun j : Fin rPoint.size =>
      C.ipaOps.jacToAffine (C.ipaOps.affineScalarMul (C.ckH ck) (shiftR j + rR[j.val])) := by
    refine Array.ext (by simp [hrs_sz]) fun j hj1 _ => ?_
    have hj : j < rPoint.size := hrs_sz ▸ hj1
    have ht := htail j hj
    simp only [Nat.zero_add] at ht
    have hget : rand.rR.getD j 0 = rR[j] := by
      rw [ArrayLemmas.array_getD_eq_getElem _ j 0 (by simp [rand, hj])]; rfl
    have hrsT_j : rsT.getD j C.ipaOps.affineInf = rsT[j]'(hrs_sz ▸ hj) :=
      ArrayLemmas.array_getD_eq_getElem _ j _ (by omega)
    have hrsTZ_j : rsTZ.getD j C.ipaOps.affineInf = rsTZ[j]'(hrsZ0.symm ▸ hj) :=
      ArrayLemmas.array_getD_eq_getElem _ j _ (by omega)
    rw [hrsT_j, hrsTZ_j] at ht
    have hsc := C.affineScalarMul_onCurve (C.ckH ck) (shiftR ⟨j, hj⟩ + rR[j]) hKey.h_onCurve
    rw [Array.getElem_ofFn]
    apply C.toG_injective ht.2.1 (C.jacToAffine_onCurve _ hsc)
    rw [ht.2.2.2.2.2, hget, ← hshiftR ⟨j, hj⟩, ← toNat_add_smul (hKey.order_dvd _),
      C.jacToAffine_toG _ hsc, C.affineScalarMul_toG _ _ hKey.h_onCurve]
  set a0 := aFinal.getD 0 0
  set b0 := bFinal.getD 0 0
  set g0 := gFinal.getD 0 C.ipaOps.affineInf
  have huInvs_eq : batchInvert us = us.map (·⁻¹) := batchInvert_eq_map_inv' us
  have hb0_final : b0 = computeFinalB rPoint us (batchInvert us) := by
    rw [hb_rec, extract_zero_of_size_eq us hus, huInvs_eq,
      extract_zero_of_size_eq (us.map (·⁻¹)) (by simp [hus])]
    exact computeFinalB_eq_innerProd_evals hus (by simp [hus])
  have hg0U_j : C.isOnJac (C.ipaOps.jacAdd (C.ipaOps.affineToJac g0) (C.ipaOps.affineScalarMul uScaled b0)) :=
    C.jacAdd_onCurve _ _ (C.affineToJac_onCurve g0 hg0_on) (C.affineScalarMul_onCurve uScaled b0 huScaled_on)
  set g0PlusB0U := C.ipaOps.jacToAffine (C.ipaOps.jacAdd (C.ipaOps.affineToJac g0) (C.ipaOps.affineScalarMul uScaled b0))
  have hg0U_on : C.ipaOps.affineIsOnCurve g0PlusB0U = true := C.jacToAffine_onCurve _ hg0U_j
  have hg0U_G : C.toG g0PlusB0U = C.toG g0 + (FieldModel.toNat b0) • C.toG uScaled := by
    dsimp only [g0PlusB0U]
    rw [C.jacToAffine_toG _ hg0U_j, C.jacAdd_toG _ _ (C.affineToJac_onCurve g0 hg0_on)
      (C.affineScalarMul_onCurve uScaled b0 huScaled_on),
      C.affineToJac_toG g0 hg0_on, C.affineScalarMul_toG uScaled b0 huScaled_on]
  have hrS_j : C.isOnJac (C.ipaOps.jacAdd (C.ipaOps.affineScalarMul g0PlusB0U d) (C.ipaOps.affineScalarMul (C.ckH ck) s)) :=
    C.jacAdd_onCurve _ _ (C.affineScalarMul_onCurve g0PlusB0U d hg0U_on) (C.affineScalarMul_onCurve (C.ckH ck) s hKey.h_onCurve)
  set rSchnorrR := C.ipaOps.jacToAffine
    (C.ipaOps.jacAdd (C.ipaOps.affineScalarMul g0PlusB0U d) (C.ipaOps.affineScalarMul (C.ckH ck) s))
  have hrSR_on : C.ipaOps.affineIsOnCurve rSchnorrR = true := C.jacToAffine_onCurve _ hrS_j
  have hrSR_G : C.toG rSchnorrR = (FieldModel.toNat d) • C.toG g0 + (FieldModel.toNat (d * b0)) • C.toG uScaled +
      (FieldModel.toNat s) • C.toG (C.ckH ck) := by
    dsimp only [rSchnorrR]
    rw [C.jacToAffine_toG _ hrS_j, C.jacAdd_toG _ _ (C.affineScalarMul_onCurve g0PlusB0U d hg0U_on)
      (C.affineScalarMul_onCurve (C.ckH ck) s hKey.h_onCurve),
      C.affineScalarMul_toG _ _ hg0U_on, C.affineScalarMul_toG _ _ hKey.h_onCurve,
      hg0U_G, smul_add, toNat_mul_smul (hKey.order_dvd _)]
  set z1 := c * a0 + d
  set z2 := c * rAFn + s
  have hL_on : ∀ i (hi : i < rPoint.size), C.ipaOps.affineIsOnCurve (lsT[i]'(hls_sz ▸ hi)) = true := fun i hi => by
    have h1 := (htail i hi).1
    rwa [ArrayLemmas.array_getD_eq_getElem _ i _ (hls_sz ▸ hi)] at h1
  have hR_on : ∀ i (hi : i < rPoint.size), C.ipaOps.affineIsOnCurve (rsT[i]'(hrs_sz ▸ hi)) = true := fun i hi => by
    have h1 := (htail i hi).2.1
    rwa [ArrayLemmas.array_getD_eq_getElem _ i _ (hrs_sz ▸ hi)] at h1
  set uInvs := batchInvert us
  have huInvs_sz : uInvs.size = rPoint.size := by simp [uInvs, batchInvert_size, hus]
  set lhsBase := C.ipaOps.jacAdd (C.ipaOps.affineScalarMul comm c) (C.ipaOps.affineScalarMul uScaled (c * vEval))
  have hlhsBase_on : C.isOnJac lhsBase :=
    C.jacAdd_onCurve _ _ (C.affineScalarMul_onCurve comm c hC_on) (C.affineScalarMul_onCurve uScaled (c * vEval) huScaled_on)
  have hlhsBase_G : C.toGJ lhsBase =
      (FieldModel.toNat c) • (C.toG comm + (FieldModel.toNat vEval) • C.toG uScaled) := by
    dsimp only [lhsBase]
    rw [C.jacAdd_toG _ _ (C.affineScalarMul_onCurve comm c hC_on) (C.affineScalarMul_onCurve uScaled (c * vEval) huScaled_on),
      C.affineScalarMul_toG comm c hC_on, C.affineScalarMul_toG uScaled (c * vEval) huScaled_on,
      toNat_mul_smul (hKey.order_dvd _), smul_add]
  obtain ⟨hlhsNoR_on, hlhsNoR_G⟩ := verifyLhsLoop_spec (C := C) lsT rsT us uInvs c
    hls_sz hrs_sz hus huInvs_sz hL_on hR_on rPoint.size 0 (Nat.sub_zero _).symm (Nat.zero_le _) lhsBase hlhsBase_on
  set lhsNoR := IPACore.verifyLhsLoop C.ipaOps lsT rsT us uInvs c 0 lhsBase
  have hs'_sz : (foldGenScalars z1 us uInvs).size = 2 ^ rPoint.size := by
    rw [foldGenScalars_size, huInvs_sz, hus, min_self]
  have hcc : C.commitChecked ck (foldGenScalars z1 us uInvs) =
      .ok (C.commit ck (foldGenScalars z1 us uInvs)) :=
    C.commitChecked_eq_commit ck _ (hs'_sz ▸ hlen)
  have hgAcc_on : C.isOnJac (C.commit ck (foldGenScalars z1 us uInvs)) :=
    CommitmentModel.commit_isOnCurve hKey _ (hs'_sz ▸ hlen)
  have hgAcc_G : C.toGJ (C.commit ck (foldGenScalars z1 us uInvs)) =
      (FieldModel.toNat z1) • C.toG g0 := by
    rw [CommitmentModel.commit_toGJ_fin hKey _ hs'_sz hlen]
    have hg' := hgen z1
    have hexU : us.extract 0 rPoint.size = us := extract_zero_of_size_eq us hus
    have hexI : (us.map (·⁻¹)).extract 0 rPoint.size = uInvs := by
      rw [huInvs_eq]; exact extract_zero_of_size_eq (us.map (·⁻¹)) (by simp [hus])
    rw [hg']
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [hexU, hexI, gInit, Array.getElem_extract, Nat.zero_add]
  set rhs := C.ipaOps.jacAdd (C.ipaOps.jacAdd (C.commit ck (foldGenScalars z1 us uInvs))
      (C.ipaOps.affineScalarMul uScaled (z1 * b0)))
    (C.ipaOps.affineScalarMul (C.ckH ck) z2)
  have hrhs_on : C.isOnJac rhs :=
    C.jacAdd_onCurve _ _ (C.jacAdd_onCurve _ _ hgAcc_on (C.affineScalarMul_onCurve uScaled (z1 * b0) huScaled_on))
      (C.affineScalarMul_onCurve (C.ckH ck) z2 hKey.h_onCurve)
  have hrhs_G : C.toGJ rhs =
      (FieldModel.toNat z1) • C.toG g0 + (FieldModel.toNat (z1 * b0)) • C.toG uScaled +
      (FieldModel.toNat z2) • C.toG (C.ckH ck) := by
    dsimp only [rhs]
    rw [C.jacAdd_toG _ _ (C.jacAdd_onCurve _ _ hgAcc_on (C.affineScalarMul_onCurve uScaled (z1 * b0) huScaled_on))
        (C.affineScalarMul_onCurve (C.ckH ck) z2 hKey.h_onCurve),
      C.jacAdd_toG _ _ hgAcc_on (C.affineScalarMul_onCurve uScaled (z1 * b0) huScaled_on),
      hgAcc_G, C.affineScalarMul_toG uScaled (z1 * b0) huScaled_on,
      C.affineScalarMul_toG (C.ckH ck) z2 hKey.h_onCurve]
  have hverify_alg : C.toGJ lhsNoR + C.toG rSchnorrR = C.toGJ rhs := by
    have hinit_sum : (∑ i : Fin (2 ^ rPoint.size), (FieldModel.toNat (a[i.val]'(ha.symm ▸ i.isLt))) •
          C.toG (gInit[i.val]'(hg_sz.symm ▸ i.isLt))) +
        (FieldModel.toNat (MLE.innerProd a bInit)) • C.toG uScaled + (FieldModel.toNat rA) • C.toG (C.ckH ck) =
        C.toG comm + (FieldModel.toNat vEval) • C.toG uScaled := by
      have hg_sum : (∑ i : Fin (2 ^ rPoint.size), (FieldModel.toNat (a[i.val]'(ha.symm ▸ i.isLt))) •
            C.toG (gInit[i.val]'(hg_sz.symm ▸ i.isLt))) =
          ∑ i : Fin (2 ^ rPoint.size), (FieldModel.toNat (a[i.val]'(ha.symm ▸ i.isLt))) •
            C.toG ((C.ckGens ck)[i.val]'(lt_of_lt_of_le i.isLt hlen)) :=
        Finset.sum_congr rfl fun i _ => by simp [gInit]
      rw [hg_sum, ← heval, hC_open]; abel
    have hP := halg
    rw [hinit_sum] at hP
    have hschnorr : (FieldModel.toNat c) • ((FieldModel.toNat a0) • C.toG g0 +
          (FieldModel.toNat (a0 * b0)) • C.toG uScaled +
          (FieldModel.toNat rAFn) • C.toG (C.ckH ck)) + C.toG rSchnorrR =
        C.toGJ rhs := by
      rw [hrhs_G, hrSR_G]
      have h1 : (FieldModel.toNat z1) • C.toG g0 =
          (FieldModel.toNat c) • ((FieldModel.toNat a0) • C.toG g0) + (FieldModel.toNat d) • C.toG g0 := by
        dsimp only [z1]; rw [toNat_add_smul (hKey.order_dvd _), toNat_mul_smul (hKey.order_dvd _)]
      have h2 : (FieldModel.toNat (z1 * b0)) • C.toG uScaled =
          (FieldModel.toNat c) • ((FieldModel.toNat (a0 * b0)) • C.toG uScaled) +
          (FieldModel.toNat (d * b0)) • C.toG uScaled := by
        dsimp only [z1]
        rw [show (c * a0 + d) * b0 = c * (a0 * b0) + d * b0 by ring, toNat_add_smul (hKey.order_dvd _)]
        congr 1; exact toNat_mul_smul (hKey.order_dvd _) _ _
      have h3 : (FieldModel.toNat z2) • C.toG (C.ckH ck) =
          (FieldModel.toNat c) • ((FieldModel.toNat rAFn) • C.toG (C.ckH ck)) +
          (FieldModel.toNat s) • C.toG (C.ckH ck) := by
        dsimp only [z2]; rw [toNat_add_smul (hKey.order_dvd _), toNat_mul_smul (hKey.order_dvd _)]
      rw [h1, h2, h3, smul_add, smul_add]; abel
    have hc_dist : C.toGJ lhsNoR =
        (FieldModel.toNat c) • ((C.toG comm + (FieldModel.toNat vEval) • C.toG uScaled) +
          ∑ t : Fin rPoint.size, ((FieldModel.toNat (us[0 + t.val]'(by omega) * us[0 + t.val]'(by omega))) •
              C.toG (lsT.getD t.val C.ipaOps.affineInf) +
            (FieldModel.toNat ((us[0 + t.val]'(by omega))⁻¹ * (us[0 + t.val]'(by omega))⁻¹)) •
              C.toG (rsT.getD t.val C.ipaOps.affineInf))) := by
      dsimp only [lhsNoR]
      rw [hlhsNoR_G, hlhsBase_G]
      conv_rhs => rw [smul_add, Finset.smul_sum]
      congr 1; refine Finset.sum_congr rfl fun t _ => ?_
      have huI : uInvs[0 + t.val]'(by omega) = (us[0 + t.val]'(by omega))⁻¹ := by
        simp [uInvs, huInvs_eq]
      rw [ArrayLemmas.array_getD_eq_getElem lsT t.val _ (by omega),
        ArrayLemmas.array_getD_eq_getElem rsT t.val _ (by omega),
        huI, smul_add, ← toNat_mul_smul (hKey.order_dvd _), ← toNat_mul_smul (hKey.order_dvd _)]
      simp only [Nat.zero_add]
    rw [← hschnorr, ← hloop_indep, hc_dist, ← hP]
  have hneg_on : C.isOnJac (C.ipaOps.affineScalarMul (C.ipaOps.jacToAffine lhsNoR) (-1)) :=
    C.affineScalarMul_onCurve _ (-1) (C.jacToAffine_onCurve _ hlhsNoR_on)
  have hadd_on : C.isOnJac (C.ipaOps.jacAdd rhs (C.ipaOps.affineScalarMul (C.ipaOps.jacToAffine lhsNoR) (-1))) :=
    C.jacAdd_onCurve _ _ hrhs_on hneg_on
  have hrS_eq : rSchnorrR = C.ipaOps.jacToAffine
      (C.ipaOps.jacAdd rhs (C.ipaOps.affineScalarMul (C.ipaOps.jacToAffine lhsNoR) (-1))) := by
    apply C.toG_injective hrSR_on (C.jacToAffine_onCurve _ hadd_on)
    rw [C.jacToAffine_toG _ hadd_on, C.jacAdd_toG _ _ hrhs_on hneg_on,
      C.affineScalarMul_toG _ (-1) (C.jacToAffine_onCurve _ hlhsNoR_on),
      C.jacToAffine_toG _ hlhsNoR_on, toNat_neg_one_smul (hKey.order_dvd _)]
    exact eq_add_neg_of_add_eq (by rw [add_comm]; exact hverify_alg)
  have h_ls_fn : (Array.ofFn fun j : Fin rPoint.size => C.ipaOps.jacToAffine (C.ipaOps.affineScalarMul (C.ckH ck)
        (Vector.ofFn fun j : Fin rPoint.size => shiftL j + rL[j.val])[j.val])) = lsT :=
    (congrArg Array.ofFn (funext fun j => by simp [Vector.getElem_ofFn])).trans hls_eq.symm
  have h_rs_fn : (Array.ofFn fun j : Fin rPoint.size => C.ipaOps.jacToAffine (C.ipaOps.affineScalarMul (C.ckH ck)
        (Vector.ofFn fun j : Fin rPoint.size => shiftR j + rR[j.val])[j.val])) = rsT :=
    (congrArg Array.ofFn (funext fun j => by simp [Vector.getElem_ofFn])).trans hrs_eq.symm
  dsimp only [realIPAInteractive, simIPADet]
  dsimp only [uScaled] at hloop_eq hloop_indep
  rw [hcap, hloop_eq, hloop_indep]
  dsimp only
  congr 1
  · exact h_ls_fn.symm
  · exact h_rs_fn.symm
  · rw [h_ls_fn, h_rs_fn, hcc, ← hb0_final]
    exact hrS_eq

private theorem ipa_hvzk_transport {F α : Type} [FieldModel F] [SampleableType F]
    (n : Nat) (f : Vector F n → Vector F n → F → F → α)
    (shiftL shiftR : Fin n → F) (c a0 : F) (rAFn : Vector F n → Vector F n → F) :
    (do
      let rL ← ($ᵗ (Vector F n))
      let rR ← ($ᵗ (Vector F n))
      let d ← ($ᵗ F)
      let s ← ($ᵗ F)
      pure (f (Vector.ofFn fun j => shiftL j + rL[j.val])
              (Vector.ofFn fun j => shiftR j + rR[j.val])
              (c * a0 + d) (c * rAFn rL rR + s))) =ᵈ
    (do
      let rL ← ($ᵗ (Vector F n))
      let rR ← ($ᵗ (Vector F n))
      let z1 ← ($ᵗ F)
      let z2 ← ($ᵗ F)
      pure (f rL rR z1 z2)) := by
  have hbij_add : ∀ x : F, Function.Bijective (fun y : F => x + y) := fun x =>
    ⟨fun _ _ h => add_left_cancel h, fun y => ⟨y - x, add_sub_cancel x y⟩⟩
  have hbij_vec : ∀ sh : Fin n → F,
      Function.Bijective (fun v : Vector F n => Vector.ofFn fun j => sh j + v[j.val]) := fun sh =>
    ⟨fun v1 v2 h => Vector.ext fun j hj =>
        add_left_cancel (a := sh ⟨j, hj⟩)
          (by simpa [Vector.getElem_ofFn] using congrArg (fun u : Vector F n => u[j]) h),
     fun v => ⟨Vector.ofFn fun j => v[j.val] - sh j,
        Vector.ext fun j hj => by simp [Vector.getElem_ofFn, add_sub_cancel]⟩⟩
  have hstep1 : ∀ (rL' rR' : Vector F n) (z1 shiftS : F),
      (do let s ← ($ᵗ F); pure (f rL' rR' z1 (shiftS + s))) =ᵈ
      (do let z2 ← ($ᵗ F); pure (f rL' rR' z1 z2)) := fun rL' rR' z1 shiftS => by
    have hb := EvalDistEq.bind_left (SampleableType.map_uniformSample_evalDistEq_of_bijective (hbij_add shiftS))
      (fun z2 => pure (f rL' rR' z1 z2))
    simpa [map_bind, Function.comp_def] using hb
  have hstep2 : ∀ (rL' rR' : Vector F n),
      (do let d ← ($ᵗ F); let z2 ← ($ᵗ F); pure (f rL' rR' (c * a0 + d) z2)) =ᵈ
      (do let z1 ← ($ᵗ F); let z2 ← ($ᵗ F); pure (f rL' rR' z1 z2)) := fun rL' rR' => by
    have hb := EvalDistEq.bind_left (SampleableType.map_uniformSample_evalDistEq_of_bijective (hbij_add (c * a0)))
      (fun z1 => do let z2 ← ($ᵗ F); pure (f rL' rR' z1 z2))
    simpa [map_bind, Function.comp_def] using hb
  have hstep3 : ∀ (rL' : Vector F n),
      (do let rR ← ($ᵗ (Vector F n)); let z1 ← ($ᵗ F); let z2 ← ($ᵗ F);
          pure (f rL' (Vector.ofFn fun j => shiftR j + rR[j.val]) z1 z2)) =ᵈ
      (do let rR' ← ($ᵗ (Vector F n)); let z1 ← ($ᵗ F); let z2 ← ($ᵗ F); pure (f rL' rR' z1 z2)) := fun rL' => by
    have hb := EvalDistEq.bind_left (SampleableType.map_uniformSample_evalDistEq_of_bijective (hbij_vec shiftR))
      (fun rR' => do let z1 ← ($ᵗ F); let z2 ← ($ᵗ F); pure (f rL' rR' z1 z2))
    simpa [map_bind, Function.comp_def] using hb
  have hstep4 :
      (do let rL ← ($ᵗ (Vector F n)); let rR' ← ($ᵗ (Vector F n)); let z1 ← ($ᵗ F); let z2 ← ($ᵗ F);
          pure (f (Vector.ofFn fun j => shiftL j + rL[j.val]) rR' z1 z2)) =ᵈ
      (do let rL' ← ($ᵗ (Vector F n)); let rR' ← ($ᵗ (Vector F n)); let z1 ← ($ᵗ F); let z2 ← ($ᵗ F);
          pure (f rL' rR' z1 z2)) := by
    have hb := EvalDistEq.bind_left (SampleableType.map_uniformSample_evalDistEq_of_bijective (hbij_vec shiftL))
      (fun rL' => do let rR' ← ($ᵗ (Vector F n)); let z1 ← ($ᵗ F); let z2 ← ($ᵗ F); pure (f rL' rR' z1 z2))
    simpa [map_bind, Function.comp_def] using hb
  refine (EvalDistEq.bind_right ($ᵗ (Vector F n)) fun rL => ?_).trans hstep4
  refine (EvalDistEq.bind_right ($ᵗ (Vector F n)) fun rR => ?_).trans (hstep3 _)
  exact (EvalDistEq.bind_right ($ᵗ F) fun d => hstep1 _ _ _ _).trans (hstep2 _ _)

/-- **Interactive `PerfectHVZK` of Blinded Schnorr `IPACore` (`I2c`, `D19` Layer A, `Finding 8`)**:
over any `[LawfulCommitmentCurve]` where `(· • ck.h : F → G)` is bijective (`ValidNovaZKGenerators`),
for any valid multilinear Pedersen opening `(a, rA)` of `comm` at `rPoint` to `vEval` and **any**
verifier challenges `(w ≠ 0, us ≠ 0, c)`, the real interactive IPA transcript over
`IPARandomness.uniform F k` is **identically distributed (`=ᵈ`, statistical distance `0`)** to
the witness-free simulator `simIPAInteractive`! -/
theorem ipa_interactive_perfectHVZK
    {F Comm Jac CK StdInst RelInst G : Type}
    [FieldModel F] [TranscriptField F] [AddCommGroup G]
    [C : LawfulCommitmentCurve F Comm Jac CK StdInst RelInst G]
    [SampleableType F]
    {ck : CK} (hKey : LawfulCommitmentKey (C := C) ck)
    (hBij : letI : Module F G := FieldModel.moduleOfOrderDvd hKey.order_dvd
            Function.Bijective (fun r : F => r • C.toG (C.ckH ck)))
    (uIpa comm : Comm) (huIpa : C.ipaOps.affineIsOnCurve uIpa = true)
    (rPoint : Array F) (k : Nat) (hk : rPoint.size = k) (hkPos : 1 ≤ k) (hk62 : k ≤ 62)
    (hlen : 2 ^ k ≤ (C.ckGens ck).size) (hUS : 2 ^ k * 64 < USize.size)
    (a : Array F) (rA vEval : F) (ha : a.size = 2 ^ k)
    (hcomm : comm = C.commitBlindedAffine ck a rA)
    (heval : vEval = MLE.innerProd a (EqPoly.evals rPoint))
    (w : F) (hw : w ≠ 0) (us : Array F) (hus : us.size = k) (husNz : ∀ j (hj : j < k), us[j] ≠ 0)
    (c : F) :
    (realIPAInteractive C.ipaOps uIpa (C.ckGens ck) (C.ckH ck) comm rPoint a rA w us c <$>
      IPARandomness.uniform F k) =ᵈ
    simIPAInteractive C.ipaOps (C.ckH ck) uIpa comm (C.commitChecked ck) rPoint vEval w us c := by
  let _ := hw
  subst hk
  let _ : Module F G := FieldModel.moduleOfOrderDvd hKey.order_dvd
  have huScaled_on : C.ipaOps.affineIsOnCurve (C.ipaOps.jacToAffine (C.ipaOps.affineScalarMul uIpa w)) = true :=
    C.jacToAffine_onCurve _ (C.affineScalarMul_onCurve uIpa w huIpa)
  have hb_sz : (EqPoly.evals rPoint).size = 2 ^ rPoint.size := by simp [EqPoly.evals_size]
  have hg_sz : ((C.ckGens ck).extract 0 (2 ^ rPoint.size)).size = 2 ^ rPoint.size := by simp [hlen]
  have hg_on : ∀ i (hi : i < ((C.ckGens ck).extract 0 (2 ^ rPoint.size)).size),
      C.ipaOps.affineIsOnCurve ((C.ckGens ck).extract 0 (2 ^ rPoint.size))[i] = true := fun i hi => by
    simp only [Array.getElem_extract, Nat.zero_add]; exact hKey.gens_onCurve i (by rw [hg_sz] at hi; omega)
  obtain ⟨lsZ0, rsZ0, _, _, aZ0, bZ0, gZ0, rAZ1, _, hresZ0, _, hlsZ0_sz, hrsZ0_sz, _⟩ :=
    realIPAInteractiveLoop_spec (C := C) hKey.order_dvd
      (C.ipaOps.jacToAffine (C.ipaOps.affineScalarMul uIpa w)) (C.ckH ck)
      IPARandomness.zero us rPoint.size hus husNz huScaled_on hKey.h_onCurve
      rPoint.size 0 (Nat.sub_zero _).symm (Nat.zero_le _) hUS
      a (EqPoly.evals rPoint) ((C.ckGens ck).extract 0 (2 ^ rPoint.size)) rA rA #[] #[] #[] #[]
      ha hb_sz hg_sz hg_on
  simp only [Array.empty_append] at hresZ0
  let shiftL : Fin rPoint.size → F := fun j =>
    Classical.choose (hBij.surjective (C.toG (lsZ0[j.val]'(hlsZ0_sz.symm ▸ j.isLt))))
  let shiftR : Fin rPoint.size → F := fun j =>
    Classical.choose (hBij.surjective (C.toG (rsZ0[j.val]'(hrsZ0_sz.symm ▸ j.isLt))))
  have hshiftL : ∀ j : Fin rPoint.size,
      (FieldModel.toNat (shiftL j)) • C.toG (C.ckH ck) = C.toG (lsZ0[j.val]'(hlsZ0_sz.symm ▸ j.isLt)) :=
    fun j => Classical.choose_spec (hBij.surjective (C.toG (lsZ0[j.val]'(hlsZ0_sz.symm ▸ j.isLt))))
  have hshiftR : ∀ j : Fin rPoint.size,
      (FieldModel.toNat (shiftR j)) • C.toG (C.ckH ck) = C.toG (rsZ0[j.val]'(hrsZ0_sz.symm ▸ j.isLt)) :=
    fun j => Classical.choose_spec (hBij.surjective (C.toG (rsZ0[j.val]'(hrsZ0_sz.symm ▸ j.isLt))))
  have hvec : SampleableType.vector F rPoint.size = ($ᵗ (Vector F rPoint.size)) := rfl
  have hreal_unfold :
      (realIPAInteractive C.ipaOps uIpa (C.ckGens ck) (C.ckH ck) comm rPoint a rA w us c <$>
        IPARandomness.uniform F rPoint.size) =
      (do
        let rL ← ($ᵗ (Vector F rPoint.size))
        let rR ← ($ᵗ (Vector F rPoint.size))
        let d ← ($ᵗ F)
        let s ← ($ᵗ F)
        let rAFn := (realIPAInteractiveLoop C.ipaOps
          (C.ipaOps.jacToAffine (C.ipaOps.affineScalarMul uIpa w)) (C.ckH ck)
          { rL := rL.toArray, rR := rR.toArray, schnorrD := 0, schnorrS := 0 }
          us rPoint.size 0 a (EqPoly.evals rPoint) ((C.ckGens ck).extract 0 (2 ^ rPoint.size)) rA #[] #[]).2.2.2.2.2
        pure (simIPADet C.ipaOps (C.ckH ck) uIpa comm (C.commitChecked ck) rPoint vEval w us c
          (Vector.ofFn fun j => shiftL j + rL[j.val])
          (Vector.ofFn fun j => shiftR j + rR[j.val])
          (c * aZ0.getD 0 0 + d) (c * rAFn + s))) := by
    unfold IPARandomness.uniform
    simp only [← bind_pure_comp, bind_assoc, pure_bind, hvec]
    congr 1; funext rL; congr 1; funext rR; congr 1; funext d; congr 1; funext s
    exact congrArg pure (ipa_real_eq_simDet hKey uIpa comm huIpa rPoint hlen hUS a rA vEval ha hcomm
      heval w us hus husNz c lsZ0 rsZ0 hlsZ0_sz hrsZ0_sz aZ0 bZ0 gZ0 rAZ1 hresZ0 shiftL shiftR
      hshiftL hshiftR rL rR d s)
  have hsim_unfold :
      simIPAInteractive C.ipaOps (C.ckH ck) uIpa comm (C.commitChecked ck) rPoint vEval w us c =
      (do
        let rL ← ($ᵗ (Vector F rPoint.size))
        let rR ← ($ᵗ (Vector F rPoint.size))
        let z1 ← ($ᵗ F)
        let z2 ← ($ᵗ F)
        pure (simIPADet C.ipaOps (C.ckH ck) uIpa comm (C.commitChecked ck) rPoint vEval w us c rL rR z1 z2)) := by
    unfold simIPAInteractive simIPADet
    dsimp only
    rw [hvec]
  rw [hreal_unfold, hsim_unfold]
  exact ipa_hvzk_transport rPoint.size
    (simIPADet C.ipaOps (C.ckH ck) uIpa comm (C.commitChecked ck) rPoint vEval w us c)
    shiftL shiftR c (aZ0.getD 0 0)
    (fun rL rR => (realIPAInteractiveLoop C.ipaOps
      (C.ipaOps.jacToAffine (C.ipaOps.affineScalarMul uIpa w)) (C.ckH ck)
      { rL := rL.toArray, rR := rR.toArray, schnorrD := 0, schnorrS := 0 }
      us rPoint.size 0 a (EqPoly.evals rPoint) ((C.ckGens ck).extract 0 (2 ^ rPoint.size)) rA #[] #[]).2.2.2.2.2)

end BellaNova.Nova.Protocol

end
