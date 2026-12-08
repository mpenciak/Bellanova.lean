module

public import BellaNovaProofs.Nova.Protocol.Defs
public import BellaNovaProofs.Nova.Protocol.NIFSSecurity
public import BellaNovaProofs.Nova.Protocol.IPASecurity

/-!
# Split-`Z` Spartan + ZK-IPA Interactive Knowledge Soundness & `PerfectHVZK` (`I2d`)

Wave `I2d` specification and proofs: Stages 1–3 round-by-round + `SchwartzZippel` soundness,
Stage-4 `(2, 2, 5^k, 2)` extraction with the 2-run unsat commitment-collision guard
(`spartanStage4DoubleCheck`), full 4-stage interactive knowledge soundness, and joint
`RelaxedNIFS` + `Spartan` compression-branch `PerfectHVZK` (`simCompressionBranchInteractive`).
-/

@[expose] public section

namespace BellaNova.Nova.Protocol

open BellaNova BellaNova.Nova OracleComp OracleSpec
open scoped ENNReal


/-- Interactive 3-stage split-`Z` Spartan IOP error `(4 s_x + 2 s_y + 2 k + 5) / |F|`
(`s_x` Schwartz–Zippel + `3 s_x` deg-3 outer + `2` `r_in` + `2 s_y` deg-2 inner + `1` `beta` +
`2 k` deg-2 batch + `1` `alpha` commitment batching + `1` 2-run unsat `FirstSuccess` exhaustion). -/
noncomputable def spartanIOPInteractiveError (cardF : Nat) {Scalar : Type}
    (shape : R1CSShape Scalar) : ℝ≥0∞ :=
  ((4 * shape.numRoundsX + 2 * shape.numRoundsY + 2 * shape.numRoundsK + 5 : Nat) : ℝ≥0∞) /
    (cardF : ℝ≥0∞)

/-- Combined interactive `RelaxedR1CSSNARK` (`Spartan + IPA`) soundness error. -/
noncomputable def spartanInteractiveError (cardF : Nat) {Scalar : Type}
    (shape : R1CSShape Scalar) : ℝ≥0∞ :=
  spartanIOPInteractiveError cardF shape + ipaInteractiveError cardF shape.numRoundsK

/-- **Group-free computable Stage-4 Spartan (`alpha_0 ≠ alpha_1`) + IPA scalar extractor (`I2d`)**:
combines two `ipaScalarTreeExtract` outputs at distinct batching challenges `alpha0 ≠ alpha1` via
`extractVec2` / `vdm2Coeff` to recover a padded `RelaxedR1CSWitness F` (`wLen = eLen = 2^k`) or
forward non-zero `DiscreteLogRelation` coefficients on `Option (Fin (2 ^ k)) ⊕ Unit → F`. -/
def spartanStage4ScalarExtract {F : Type} [FieldModel F] (k : Nat)
    (alpha0 alpha1 : F)
    (ext0 ext1 : (Array F × F) ⊕ (Option (Fin (2 ^ k)) ⊕ Unit → F)) :
    RelaxedR1CSWitness F ⊕ (Option (Fin (2 ^ k)) ⊕ Unit → F) :=
  match ext0 with
  | .inr coeffs => .inr coeffs
  | .inl (v0, r0) =>
      match ext1 with
      | .inr coeffs => .inr coeffs
      | .inl (v1, r1) =>
          let (wPad, ePad) := extractVec2 (2 ^ k) alpha0 alpha1 v0 v1
          let (rW, rE) := vdm2Coeff alpha0 alpha1 r0 r1
          .inl { W := wPad, E := ePad, rW := rW, rE := rE }

private lemma arr_getD_lt {α : Type} (a : Array α) (i : Nat) {d : α} (h : i < a.size) :
    a.getD i d = a[i] := by
  simp [Array.getD, h]

private lemma prEvent_bind_eq_zero_of_forall {α β : Type} (ma : ProbComp α) (f : α → ProbComp β)
    (q : β → Prop) (h : ∀ a, Pr{let b ← f a}[q b] = 0) :
    Pr{let b ← (ma >>= f)}[q b] = 0 := by
  refine le_antisymm ?_ zero_le
  have h0 : Pr{let b ← ma >>= f}[q b] ≤ Pr{let _ ← ma}[False] + (0 : ℝ≥0∞) :=
    prEvent_bind_le_prEvent_add ma f (fun _ => False) q (fun a _ => (h a).le)
  simpa only [prEvent_false, add_zero] using h0

private lemma prEvent_pure_false_eq_zero {b : Bool} (hb : b = false) :
    Pr{let ok ← (pure b : ProbComp Bool)}[ok = true] = 0 := by
  simp [hb]

private lemma prEvent_vector_eq_finFunc {F : Type} [SampleableType F] (m : Nat)
    (p : Vector F m → Prop) :
    Pr{let v ← SampleableType.vector F m}[p v] =
      Pr{let f ← $ᵗ (Fin m → F)}[p (Vector.ofFn f)] := by
  have h1 : Pr{let v ← SampleableType.vector F m}[p v] =
      Pr{let v ← SampleableType.vector F m}[p (Vector.ofFn (fun i : Fin m => v[i.1]))] :=
    prEvent_congr _ _ _ fun v => by rw [Vector.ofFn_getElem]
  rw [h1]
  change _ = Pr{let x ← arrayVectorEquivFin F m <$> SampleableType.vector F m}[p (Vector.ofFn x)]
  rw [prEvent_map]; rfl

private lemma prEvent_poly_eq_le_div {F : Type} [FieldModel F] [SampleableType F] [Fintype F]
    (hCard : Fintype.card F = FieldModel.modulus F)
    {d : Nat} (p q : Polynomial F) (hpq : p ≠ q)
    (hp : p.natDegree ≤ d) (hq : q.natDegree ≤ d) :
    Pr{let x ← $ᵗ F}[p.eval x = q.eval x] ≤ (d : ℝ≥0∞) / (FieldModel.modulus F : ℝ≥0∞) := by
  classical
  rw [← hCard, SampleableType.prEvent_uniformSample]
  refine ENNReal.div_le_div_right ?_ _
  norm_cast
  have hSub : Finset.univ.filter (fun x : F => p.eval x = q.eval x) ⊆ (p - q).roots.toFinset := by
    intro x hx
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
    exact Multiset.mem_toFinset.mpr (Sumcheck.deg_le_root_mem hpq hx).1
  have hCardRoots : (p - q).roots.card ≤ d :=
    (Polynomial.card_roots' (p - q)).trans ((Polynomial.natDegree_sub_le p q).trans (max_le hp hq))
  calc (Finset.univ.filter (fun x : F => p.eval x = q.eval x)).card
      ≤ (p - q).roots.toFinset.card := Finset.card_le_card hSub
    _ ≤ (p - q).roots.card := Multiset.toFinset_card_le _
    _ ≤ d := hCardRoots

private lemma prEvent_poly_root_le_div {F : Type} [FieldModel F] [SampleableType F] [Fintype F]
    (hCard : Fintype.card F = FieldModel.modulus F)
    {d : Nat} (p : Polynomial F) (hp0 : p ≠ 0) (hd : p.natDegree ≤ d) :
    Pr{let x ← $ᵗ F}[p.eval x = 0] ≤ (d : ℝ≥0∞) / (FieldModel.modulus F : ℝ≥0∞) := by
  simpa only [Polynomial.eval_zero] using
    prEvent_poly_eq_le_div hCard p 0 hp0 hd (by simp)

private def foldPrvClaims {F P : Type} (evalPoly : P → F → F → F) {m : Nat}
    (prv : (j : Fin m) → (Fin j.val → F) → P) (init : F) (k : Nat) (hk : k ≤ m)
    (r : Fin k → F) : F :=
  (List.finRange k).foldl
    (fun cl (j : Fin k) =>
      evalPoly (prv ⟨j.val, lt_of_lt_of_le j.isLt hk⟩
        (fun i => r ⟨i.val, lt_trans i.isLt j.isLt⟩)) cl (r j))
    init

private lemma foldPrvClaims_snoc {F P : Type} (evalPoly : P → F → F → F) {m : Nat}
    (prv : (j : Fin m) → (Fin j.val → F) → P) (init : F) {n : Nat} (hn : n + 1 ≤ m)
    (y : Fin n → F) (x : F) :
    foldPrvClaims evalPoly prv init (n + 1) hn (Fin.snoc y x) =
      evalPoly (prv ⟨n, hn⟩ y)
        (foldPrvClaims evalPoly prv init n (Nat.le_of_lt hn) y) x := by
  let z : Fin (n + 1) → F := Fin.snoc y x
  change (List.finRange (n + 1)).foldl
    (fun cl (j : Fin (n + 1)) =>
      evalPoly (prv ⟨j.val, lt_of_lt_of_le j.isLt hn⟩
        (fun i => z ⟨i.val, lt_trans i.isLt j.isLt⟩)) cl (z j)) init = _
  rw [List.finRange_succ_last, List.foldl_append, List.foldl_map]
  simp only [List.foldl_cons, List.foldl_nil, Fin.val_last]
  have hz_last : z (Fin.last n) = x := by simp [z]
  have hLast : (fun i : Fin n => z ⟨i.val, lt_trans i.isLt (Fin.last n).isLt⟩) = y := by
    funext i
    have hiCast : (⟨i.val, lt_trans i.isLt (Fin.last n).isLt⟩ : Fin (n + 1)) = Fin.castSucc i := rfl
    rw [hiCast]
    simp [z]
  have hPre :
      List.foldl (fun cl (j : Fin n) =>
        evalPoly (prv ⟨(Fin.castSucc j).val, lt_of_lt_of_le (Fin.castSucc j).isLt hn⟩
          (fun i => z ⟨i.val, lt_trans i.isLt (Fin.castSucc j).isLt⟩))
          cl (z (Fin.castSucc j))) init (List.finRange n) =
      foldPrvClaims evalPoly prv init n (Nat.le_of_lt hn) y := by
    unfold foldPrvClaims
    dsimp only [Fin.castSucc, Fin.castAdd, Fin.castLE]
    congr 1; funext cl j
    have hj : z ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩ = y j := by
      rw [show (⟨j.val, Nat.lt_succ_of_lt j.isLt⟩ : Fin (n + 1)) = Fin.castSucc j from rfl]
      simp [z]
    have hFun :
        (fun i : Fin j.val =>
          z ⟨i.val, lt_trans i.isLt (Nat.lt_succ_of_lt j.isLt)⟩) =
        (fun i : Fin j.val => y ⟨i.val, lt_trans i.isLt j.isLt⟩) := by
      funext i
      have hiCast : (⟨i.val, lt_trans i.isLt (Nat.lt_succ_of_lt j.isLt)⟩ : Fin (n + 1)) =
          Fin.castSucc ⟨i.val, lt_trans i.isLt j.isLt⟩ := rfl
      rw [hiCast]; dsimp only [z]; rw [Fin.snoc_castSucc]
    rw [hj, hFun]
  rw [hPre, hz_last, hLast]

private lemma causalSumcheck_rbr_soundness {F P : Type} [FieldModel F] [SampleableType F]
    [Fintype F] (hCard : Fintype.card F = FieldModel.modulus F)
    {d m : Nat} (evalPoly : P → F → F → F) (toPoly : P → F → Polynomial F)
    (hpDeg : ∀ p c, (toPoly p c).natDegree ≤ d)
    (hpSum : ∀ p c, (toPoly p c).eval 0 + (toPoly p c).eval 1 = c)
    (hpEval : ∀ p c x, (toPoly p c).eval x = evalPoly p c x)
    (prv : (j : Fin m) → (Fin j.val → F) → P) (init : F)
    (tClaim : (k : Nat) → (hk : k ≤ m) → (Fin k → F) → F)
    (tPoly : (j : Nat) → (hj : j < m) → (Fin j → F) → Polynomial F)
    (htDeg : ∀ j hj r, (tPoly j hj r).natDegree ≤ d)
    (htSum : ∀ j hj r, (tPoly j hj r).eval 0 + (tPoly j hj r).eval 1 = tClaim j (Nat.le_of_lt hj) r)
    (htNext : ∀ j hj r x, (tPoly j hj r).eval x = tClaim (j + 1) hj (Fin.snoc r x))
    (hInit : init ≠ tClaim 0 (Nat.zero_le m) Fin.elim0) :
    ∀ k (hk : k ≤ m),
      Pr{let r ← $ᵗ (Fin k → F)}[foldPrvClaims evalPoly prv init k hk r = tClaim k hk r] ≤
        ((k * d : Nat) : ℝ≥0∞) / (FieldModel.modulus F : ℝ≥0∞) := by
  intro k hk
  induction k with
  | zero =>
    have hZ : Pr{let r ← $ᵗ (Fin 0 → F)}[foldPrvClaims evalPoly prv init 0 hk r = tClaim 0 hk r] = 0 := by
      refine prEvent_eq_zero_of_forall_not _ _ fun r hr' => ?_
      have hr : r = Fin.elim0 := Subsingleton.elim _ _
      rw [hr] at hr'
      simpa [foldPrvClaims] using hInit hr'
    rw [hZ]; exact zero_le
  | succ n ih =>
    have hn_le : n ≤ m := Nat.le_of_lt hk
    have hSnoc := SampleableType.prEvent_uniformSample_finSnoc_le_add
      (α := F) (n := n)
      (event := fun z => foldPrvClaims evalPoly prv init (n + 1) hk z = tClaim (n + 1) hk z)
      (bad := fun y => foldPrvClaims evalPoly prv init n hn_le y = tClaim n hn_le y)
      (ε := (d : ℝ≥0∞) / (FieldModel.modulus F : ℝ≥0∞))
      (fun y hy => by
        let cl := foldPrvClaims evalPoly prv init n hn_le y
        let pPoly := toPoly (prv ⟨n, hk⟩ y) cl
        let qPoly := tPoly n hk y
        have hpq : pPoly ≠ qPoly := fun h => by
          apply hy
          have hS := congrArg (fun g : Polynomial F => g.eval 0 + g.eval 1) h
          rwa [hpSum, htSum n hk y] at hS
        have hEq :
            Pr{let x ← $ᵗ F}[foldPrvClaims evalPoly prv init (n + 1) hk (Fin.snoc y x) =
              tClaim (n + 1) hk (Fin.snoc y x)] =
            Pr{let x ← $ᵗ F}[pPoly.eval x = qPoly.eval x] :=
          prEvent_congr _ _ _ fun x => by
            rw [foldPrvClaims_snoc, ← hpEval, ← htNext n hk y x]
        rw [hEq]
        exact prEvent_poly_eq_le_div hCard pPoly qPoly hpq (hpDeg _ _) (htDeg n hk y))
    refine hSnoc.trans ?_
    calc Pr{let y ← $ᵗ (Fin n → F)}[foldPrvClaims evalPoly prv init n hn_le y = tClaim n hn_le y] +
          (d : ℝ≥0∞) / (FieldModel.modulus F : ℝ≥0∞)
        ≤ ((n * d : Nat) : ℝ≥0∞) / (FieldModel.modulus F : ℝ≥0∞) +
            (d : ℝ≥0∞) / (FieldModel.modulus F : ℝ≥0∞) := by gcongr; exact ih hn_le
      _ = (((n + 1) * d : Nat) : ℝ≥0∞) / (FieldModel.modulus F : ℝ≥0∞) := by
          rw [← ENNReal.add_div]; norm_cast; rw [Nat.succ_mul]

private def foldBindFin {F : Type} [PrimeField F] (v : Array F) :
    (k : Nat) → (Fin k → F) → Array F
  | 0, _ => v
  | k + 1, r => MLE.bindFirst (foldBindFin v k (Fin.init r)) (r (Fin.last k))

private lemma foldBindFin_eq_foldBindFirst {F : Type} [FieldModel F]
    (v : Array F) {m : Nat} (r : Fin m → F) :
    ∀ k (hk : k ≤ m),
      foldBindFin v k (fun i : Fin k => r ⟨i.val, lt_of_lt_of_le i.isLt hk⟩) =
        Sumcheck.foldBindFirst v (Array.ofFn r) k := by
  intro k hk
  induction k with
  | zero => rfl
  | succ n ih =>
    have hnLt : n < m := hk
    change MLE.bindFirst (foldBindFin v n (fun i : Fin n => r ⟨i.val, lt_of_lt_of_le i.isLt (Nat.le_of_lt hk)⟩))
        (r ⟨n, hnLt⟩) =
      Sumcheck.foldBindFirst v (Array.ofFn r) (n + 1)
    rw [Sumcheck.foldBindFirst]
    simp only [Array.size_ofFn, hnLt, ↓reduceDIte, Array.getElem_ofFn, ih (Nat.le_of_lt hk)]

private lemma foldBindFin_snoc {F : Type} [PrimeField F]
    (v : Array F) {n : Nat} (y : Fin n → F) (x : F) :
    foldBindFin v (n + 1) (Fin.snoc y x) = MLE.bindFirst (foldBindFin v n y) x := by
  simp only [foldBindFin, Fin.init_snoc, Fin.snoc_last]

private lemma prEvent_eqPoly_inner_eq_zero_le_div {F : Type} [FieldModel F] [SampleableType F]
    [Fintype F] (hCard : Fintype.card F = FieldModel.modulus F)
    (s : Nat) (c : Fin (2 ^ s) → F) (hc : ∃ i₀, c i₀ ≠ 0) :
    Pr{let tau ← SampleableType.vector F s}[
      ∑ i : Fin (2 ^ s),
        (EqPoly.evals tau.toArray)[i.val]'(by rw [EqPoly.evals_size, tau.size_toArray]; exact i.isLt) *
          c i = 0] ≤
      (s : ℝ≥0∞) / (FieldModel.modulus F : ℝ≥0∞) := by
  classical
  rw [prEvent_vector_eq_finFunc]
  let p : MvPolynomial (Fin s) F :=
    ∑ i : Fin (2 ^ s),
      MvPolynomial.C (c i) *
        ∏ j : Fin s,
          if i.val.testBit (s - 1 - j.val) then MvPolynomial.X j else (1 - MvPolynomial.X j)
  have hEval : ∀ t : Fin s → F,
      MvPolynomial.eval t p =
        ∑ i : Fin (2 ^ s),
          (EqPoly.evals (Vector.ofFn t).toArray)[i.val]'(by
            rw [EqPoly.evals_size, Vector.size_toArray]; exact i.isLt) * c i := by
    intro t
    have hArr : (Vector.ofFn t).toArray = Array.ofFn t := Vector.toArray_ofFn
    simp only [p, map_sum, map_mul, map_prod, MvPolynomial.eval_C]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hFactor :
        (∏ j : Fin s,
          MvPolynomial.eval t
            (if i.val.testBit (s - 1 - j.val) then MvPolynomial.X j else (1 - MvPolynomial.X j))) =
          EqPoly.evalBits (Array.ofFn t) i.val := by
      rw [EqPoly.evalBits_eq_prod]
      have hProd := Fintype.prod_equiv (finCongr (Array.size_ofFn (f := t)).symm)
        (fun j : Fin s =>
          MvPolynomial.eval t
            (if i.val.testBit (s - 1 - j.val) then MvPolynomial.X j else (1 - MvPolynomial.X j)))
        (fun j : Fin (Array.ofFn t).size =>
          if i.val.testBit ((Array.ofFn t).size - 1 - j.val) then (Array.ofFn t)[j.val]
          else 1 - (Array.ofFn t)[j.val])
        (fun j => by
          simp only [finCongr_apply, Fin.val_cast, Array.size_ofFn, Array.getElem_ofFn]
          cases i.val.testBit (s - 1 - j.val) <;> simp)
      exact hProd
    have hEqArr :
        (EqPoly.evals (Vector.ofFn t).toArray)[i.val]'(by
          rw [EqPoly.evals_size, Vector.size_toArray]; exact i.isLt) =
        EqPoly.evalBits (Array.ofFn t) i.val := by
      simp [EqPoly.evals_getElem_eq_evalBits]
    rw [hFactor, ← hEqArr, mul_comm]
  obtain ⟨i₀, hi₀⟩ := hc
  have hp0 : p ≠ 0 := by
    intro hp
    have h0 := congrArg (MvPolynomial.eval (fun j : Fin s =>
      if i₀.val.testBit (s - 1 - j.val) then (1 : F) else 0)) hp
    rw [map_zero, hEval] at h0
    have hBit : (Vector.ofFn (fun j : Fin s =>
        if i₀.val.testBit (s - 1 - j.val) then (1 : F) else 0)).toArray =
        bitVecMSB (F := F) s i₀.val := by
      rw [Vector.toArray_ofFn]; rfl
    have hSum :
        (∑ i : Fin (2 ^ s),
          (EqPoly.evals (bitVecMSB (F := F) s i₀.val))[i.val]'(by
            rw [EqPoly.evals_size, bitVecMSB_size]; exact i.isLt) * c i) = c i₀ := by
      have hTerm : ∀ i : Fin (2 ^ s),
          (EqPoly.evals (bitVecMSB (F := F) s i₀.val))[i.val]'(by
            rw [EqPoly.evals_size, bitVecMSB_size]; exact i.isLt) * c i =
            if i = i₀ then c i₀ else 0 := fun i => by
        rw [EqPoly.evals_getElem_eq_evalBits _ (by rw [bitVecMSB_size]; exact i.isLt),
            EqPoly.evalBits_bool i.isLt i₀.isLt]
        by_cases heq : i = i₀
        · subst heq; simp
        · simp [heq, Fin.val_ne_of_ne heq]
      simp [hTerm]
    have h0' :
        (∑ i : Fin (2 ^ s),
          (EqPoly.evals (bitVecMSB (F := F) s i₀.val))[i.val]'(by
            rw [EqPoly.evals_size, bitVecMSB_size]; exact i.isLt) * c i) = 0 := by
      simpa only [hBit] using h0
    rw [hSum] at h0'
    exact hi₀ h0'
  have hDeg : p.totalDegree ≤ s := by
    refine MvPolynomial.totalDegree_finsetSum_le fun i _ => ?_
    refine (MvPolynomial.totalDegree_mul _ _).trans ?_
    rw [MvPolynomial.totalDegree_C, zero_add]
    let f : Fin s → MvPolynomial (Fin s) F := fun j =>
      if i.val.testBit (s - 1 - j.val) then MvPolynomial.X j else (1 - MvPolynomial.X j)
    have hf1 : ∀ j : Fin s, (f j).totalDegree ≤ 1 := fun j => by
      dsimp only [f]
      cases i.val.testBit (s - 1 - j.val)
      · simp only [Bool.false_eq_true, ↓reduceIte]
        exact (MvPolynomial.totalDegree_sub _ _).trans (max_le (by simp) (by simp))
      · simp
    have hProdDeg : ∀ S : Finset (Fin s), (∏ j ∈ S, f j).totalDegree ≤ S.card := fun S => by
      induction S using Finset.induction_on with
      | empty => simp
      | @insert a S ha ih =>
        rw [Finset.prod_insert ha, Finset.card_insert_of_notMem ha, Nat.add_comm S.card 1]
        exact (MvPolynomial.totalDegree_mul _ _).trans (Nat.add_le_add (hf1 a) ih)
    simpa [f] using hProdDeg Finset.univ
  have hPr := prEvent_eval_eq_zero_univ_le_div (ι := Fin s) p hp0 hDeg
  rw [hCard] at hPr
  simpa only [hEval] using hPr

private lemma mle_eval_liftPointMSB_extract {F : Type} [FieldModel F]
    (v r : Array F) {k : Nat} (hv : v.size = 2 ^ k) (hrk : r.size ≤ k) :
    MLE.eval v (MLE.liftPointMSB k r) = MLE.eval (v.extract 0 (2 ^ r.size)) r := by
  by_cases hEq : r.size = k
  · have hLift : MLE.liftPointMSB k r = r := by simp [MLE.liftPointMSB, hEq]
    have hExt : v.extract 0 (2 ^ r.size) = v := by
      apply Array.ext (by simp [hv, hEq])
      intro i hi _; simp
    rw [hLift, hExt]
  · have hlt : r.size < k := lt_of_le_of_ne hrk hEq
    have hLift : MLE.liftPointMSB k r = Array.replicate (k - r.size) 0 ++ r := by
      simp [MLE.liftPointMSB, hlt]
    have hLiftSz : (MLE.liftPointMSB k r).size = k := by
      rw [hLift, Array.size_append, Array.size_replicate]; omega
    have hExtSz : (v.extract 0 (2 ^ r.size)).size = 2 ^ r.size := by
      simp [hv, Nat.pow_le_pow_right (by decide : 1 ≤ 2) hrk]
    rw [MLE.eval_eq_dot_evals v _ (by rw [hv, hLiftSz]),
        MLE.eval_eq_dot_evals (v.extract 0 (2 ^ r.size)) r (by rw [hExtSz]),
        MLE.innerProd_eq_sum_range, MLE.innerProd_eq_sum_range,
        show min v.size (EqPoly.evals (MLE.liftPointMSB k r)).size = 2 ^ r.size + (2 ^ k - 2 ^ r.size) by
          rw [hv, EqPoly.evals_size, hLiftSz, min_self]
          have := Nat.pow_le_pow_right (by decide : 1 ≤ 2) hrk; omega,
        show min (v.extract 0 (2 ^ r.size)).size (EqPoly.evals r).size = 2 ^ r.size by
          rw [hExtSz, EqPoly.evals_size, min_self],
        Finset.sum_range_add]
    have hTail :
        ∑ i ∈ Finset.range (2 ^ k - 2 ^ r.size),
          v.getD (2 ^ r.size + i) 0 * (EqPoly.evals (MLE.liftPointMSB k r)).getD (2 ^ r.size + i) 0 = 0 := by
      refine Finset.sum_eq_zero fun i hi => ?_
      have hiLt : i < 2 ^ k - 2 ^ r.size := Finset.mem_range.mp hi
      have hidx : 2 ^ r.size + i < 2 ^ k := by omega
      rw [arr_getD_lt (EqPoly.evals (MLE.liftPointMSB k r)) (2 ^ r.size + i)
            (by rw [EqPoly.evals_size, hLiftSz]; exact hidx),
          EqPoly.evals_getElem_eq_evalBits _ (by rw [hLiftSz]; exact hidx),
          EqPoly.evalBits_eq_prod]
      have hBit : ∃ j : Fin (MLE.liftPointMSB k r).size,
          j.val < k - r.size ∧ (2 ^ r.size + i).testBit ((MLE.liftPointMSB k r).size - 1 - j.val) = true := by
        by_contra hall
        push Not at hall
        have hEqMod : 2 ^ r.size + i = (2 ^ r.size + i) % 2 ^ r.size := by
          refine Nat.eq_of_testBit_eq fun b => ?_
          by_cases hb1 : b < r.size
          · rw [Nat.testBit_mod_two_pow, decide_eq_true hb1, Bool.true_and]
          · by_cases hb2 : b < k
            · let j : Fin (MLE.liftPointMSB k r).size := ⟨k - 1 - b, by rw [hLiftSz]; omega⟩
              have hjLt : j.val < k - r.size := by dsimp only [j]; omega
              have hjEq : (MLE.liftPointMSB k r).size - 1 - j.val = b := by
                dsimp only [j]; omega
              have h0 := hall j hjLt
              rw [hjEq] at h0
              have hbFalse : (2 ^ r.size + i).testBit b = false := by
                cases hc : (2 ^ r.size + i).testBit b <;> simp_all
              rw [hbFalse, Nat.testBit_mod_two_pow, decide_eq_false hb1, Bool.false_and]
            · have h2p1 : 2 ^ r.size + i < 2 ^ b :=
                lt_of_lt_of_le hidx (Nat.pow_le_pow_right (by decide : 1 ≤ 2) (by omega))
              have h2p2 : (2 ^ r.size + i) % 2 ^ r.size < 2 ^ b :=
                lt_of_lt_of_le (Nat.mod_lt _ (Nat.two_pow_pos r.size))
                  (Nat.pow_le_pow_right (by decide : 1 ≤ 2) (by omega))
              rw [Nat.testBit_lt_two_pow h2p1, Nat.testBit_lt_two_pow h2p2]
        have hltMod : (2 ^ r.size + i) % 2 ^ r.size < 2 ^ r.size :=
          Nat.mod_lt _ (Nat.two_pow_pos r.size)
        omega
      obtain ⟨j, hjLt, hjBit⟩ := hBit
      have hZeroProd :
          (∏ t : Fin (MLE.liftPointMSB k r).size,
            if (2 ^ r.size + i).testBit ((MLE.liftPointMSB k r).size - 1 - t.val)
            then (MLE.liftPointMSB k r)[t.val]
            else 1 - (MLE.liftPointMSB k r)[t.val]) = 0 := by
        refine Finset.prod_eq_zero (Finset.mem_univ j) ?_
        rw [hjBit]; simp only [↓reduceIte]
        have hjA : j.val < (Array.replicate (k - r.size) (0 : F)).size := by simp [hjLt]
        simp only [hLift]
        rw [Array.getElem_append_left hjA]
        simp
      rw [hZeroProd, mul_zero]
    rw [hTail, add_zero]
    refine Finset.sum_congr rfl fun i hi => ?_
    have hiLt : i < 2 ^ r.size := Finset.mem_range.mp hi
    have hik : i < 2 ^ k :=
      lt_of_lt_of_le hiLt (Nat.pow_le_pow_right (by decide : 1 ≤ 2) hrk)
    have hExtGet : (v.extract 0 (2 ^ r.size))[i]'(by rw [hExtSz]; exact hiLt) =
        v[i]'(by rw [hv]; exact hik) := by simp [Array.getElem_extract]
    rw [arr_getD_lt v i (by rw [hv]; exact hik),
        arr_getD_lt (v.extract 0 (2 ^ r.size)) i (by rw [hExtSz]; exact hiLt),
        hExtGet,
        arr_getD_lt (EqPoly.evals (MLE.liftPointMSB k r)) i (by rw [EqPoly.evals_size, hLiftSz]; exact hik),
        arr_getD_lt (EqPoly.evals r) i (by rw [EqPoly.evals_size]; exact hiLt),
        EqPoly.evals_getElem_eq_evalBits _ (by rw [hLiftSz]; exact hik),
        EqPoly.evals_getElem_eq_evalBits r hiLt,
        EqPoly.evalBits_eq_prod, EqPoly.evalBits_eq_prod]
    congr 1
    let e : Fin (MLE.liftPointMSB k r).size ≃ Fin ((k - r.size) + r.size) :=
      finCongr (by rw [hLiftSz]; omega)
    have hProdSplit :
        (∏ t : Fin (MLE.liftPointMSB k r).size,
          if i.testBit ((MLE.liftPointMSB k r).size - 1 - t.val)
          then (MLE.liftPointMSB k r)[t.val]
          else 1 - (MLE.liftPointMSB k r)[t.val]) =
        (∏ t : Fin ((k - r.size) + r.size),
          if i.testBit (k - 1 - t.val)
          then (Array.replicate (k - r.size) (0 : F) ++ r)[t.val]'(by simp [t.isLt])
          else 1 - (Array.replicate (k - r.size) (0 : F) ++ r)[t.val]'(by simp [t.isLt])) := by
      refine Fintype.prod_equiv e _ _ fun t => ?_
      have h1 : (MLE.liftPointMSB k r).size - 1 - t.val = k - 1 - (e t).val := by
        simp [e, hLiftSz]
      have h2 : (MLE.liftPointMSB k r)[t.val] =
          (Array.replicate (k - r.size) (0 : F) ++ r)[(e t).val]'(by simp [(e t).isLt]) := by
        simp [e, hLift]
      rw [h1, h2]
    rw [hProdSplit, Fin.prod_univ_add]
    have hPref1 :
        (∏ t : Fin (k - r.size),
          if i.testBit (k - 1 - (Fin.castAdd r.size t).val)
          then (Array.replicate (k - r.size) (0 : F) ++ r)[(Fin.castAdd r.size t).val]'(by simp; omega)
          else 1 - (Array.replicate (k - r.size) (0 : F) ++ r)[(Fin.castAdd r.size t).val]'(by simp; omega)) = 1 := by
      refine Finset.prod_eq_one fun t _ => ?_
      have hPow : i < 2 ^ (k - 1 - t.val) :=
        lt_of_lt_of_le hiLt (Nat.pow_le_pow_right (by decide : 1 ≤ 2) (by omega))
      simp only [Fin.val_castAdd, Nat.testBit_lt_two_pow hPow, Bool.false_eq_true, ↓reduceIte]
      rw [Array.getElem_append_left (by simp [t.isLt]), Array.getElem_replicate]
      ring
    rw [hPref1, one_mul]
    refine Finset.prod_congr rfl fun t _ => ?_
    have hIdx : k - 1 - (Fin.natAdd (k - r.size) t).val = r.size - 1 - t.val := by
      simp [Fin.val_natAdd]; omega
    have hGet : (Array.replicate (k - r.size) (0 : F) ++ r)[(Fin.natAdd (k - r.size) t).val]'(by simp) =
        r[t.val] := by
      rw [Array.getElem_append_right (by simp [Fin.val_natAdd])]
      simp [Fin.val_natAdd]
    rw [hIdx, hGet]

private lemma spartanRowEval_assembleSplitZ_half {F : Type} [FieldModel F]
    (shape : R1CSShape F) (W : Array F) (u : F) (X : Array F) (row : Row F)
    (hwSz : W.size = shape.ipaKeySize) (hX : X.size = shape.numPub)
    (hbounds : ∀ p ∈ row.toList, p.1 < shape.numVars) :
    let W_raw := W.extract 0 shape.numAux
    let W_half := W.extract 0 shape.paddedVarsHalf
    spartanRowEval shape.numAux shape.paddedVarsHalf row (MLE.assembleSplitZ shape W_half u X) =
      spartanRowEval shape.numAux shape.paddedVarsHalf row (MLE.assembleSplitZ shape W_raw u X) := by
  dsimp only
  have hAux_half := (shape.paddedVarsHalf_eq_pow2).2.1
  have hHalf_ipa := (R1CSShape.ipaKeySize_eq_pow2 shape).2.2.1
  have hAux_ipa := R1CSShape.numAux_le_ipaKeySize shape
  have hX_le : 1 + X.size ≤ shape.paddedVarsHalf := hX ▸ shape.paddedVarsHalf_eq_pow2.2.2.1
  have hW_raw_sz : (W.extract 0 shape.numAux).size = shape.numAux := by simp [hwSz, hAux_ipa]
  have hW_half_sz : (W.extract 0 shape.paddedVarsHalf).size = shape.paddedVarsHalf := by
    simp [hwSz, hHalf_ipa]
  have hZ1_sz : (MLE.assembleSplitZ shape (W.extract 0 shape.paddedVarsHalf) u X).size =
      2 * shape.paddedVarsHalf := by
    unfold MLE.assembleSplitZ
    simp only [Array.size_append, MLE.padPow2Zero_size, hW_half_sz, List.size_toArray,
      List.length_singleton]
    rw [max_self, max_eq_right hX_le]; ring
  have hZ2_sz : (MLE.assembleSplitZ shape (W.extract 0 shape.numAux) u X).size =
      2 * shape.paddedVarsHalf := by
    unfold MLE.assembleSplitZ
    simp only [Array.size_append, MLE.padPow2Zero_size, hW_raw_sz, List.size_toArray,
      List.length_singleton]
    rw [max_eq_right hAux_half, max_eq_right hX_le]; ring
  have hColEq : ∀ j, j < shape.numVars →
      (MLE.assembleSplitZ shape (W.extract 0 shape.paddedVarsHalf) u X).getD
          (R1CSShape.spartanCol shape.numAux shape.paddedVarsHalf j) 0 =
        (MLE.assembleSplitZ shape (W.extract 0 shape.numAux) u X).getD
          (R1CSShape.spartanCol shape.numAux shape.paddedVarsHalf j) 0 := by
    intro j hj
    have hj' : j < shape.numAux + 1 + X.size := hX ▸ hj
    have hlt := R1CSShape.spartanCol_lt shape.numAux shape.paddedVarsHalf X.size j hAux_half hX_le hj'
    rw [arr_getD_lt _ (R1CSShape.spartanCol shape.numAux shape.paddedVarsHalf j) (by rw [hZ1_sz]; exact hlt),
        arr_getD_lt _ (R1CSShape.spartanCol shape.numAux shape.paddedVarsHalf j) (by rw [hZ2_sz]; exact hlt)]
    unfold R1CSShape.spartanCol MLE.assembleSplitZ
    split_ifs with hjAux
    · have hLeft1 : (MLE.padPow2Zero (W.extract 0 shape.paddedVarsHalf) shape.paddedVarsHalf).size =
          shape.paddedVarsHalf := by simp [hW_half_sz]
      have hLeft2 : (MLE.padPow2Zero (W.extract 0 shape.numAux) shape.paddedVarsHalf).size =
          shape.paddedVarsHalf := by simp [hW_raw_sz, hAux_half]
      rw [Array.getElem_append_left (by omega), Array.getElem_append_left (by omega)]
      have hPad1 : MLE.padPow2Zero (W.extract 0 shape.paddedVarsHalf) shape.paddedVarsHalf =
          W.extract 0 shape.paddedVarsHalf := by simp [MLE.padPow2Zero, hW_half_sz]
      simp only [hPad1]
      rw [MLE.padPow2Zero_getElem_lt _ _ (by rw [hW_raw_sz]; exact hjAux)]
      simp [Array.getElem_extract]
    · have hjGe : ¬ shape.paddedVarsHalf + (j - shape.numAux) <
          (MLE.padPow2Zero (W.extract 0 shape.paddedVarsHalf) shape.paddedVarsHalf).size := by
        simp [hW_half_sz]
      have hjGe2 : ¬ shape.paddedVarsHalf + (j - shape.numAux) <
          (MLE.padPow2Zero (W.extract 0 shape.numAux) shape.paddedVarsHalf).size := by
        simp [hW_raw_sz, hAux_half]
      rw [Array.getElem_append_right (le_of_not_gt hjGe),
          Array.getElem_append_right (le_of_not_gt hjGe2)]
      simp [hW_half_sz, hW_raw_sz, hAux_half]
  unfold spartanRowEval
  suffices ∀ l : List (Nat × F), (∀ p ∈ l, p.1 < shape.numVars) →
      rowListEval (l.map fun (j, c) => (R1CSShape.spartanCol shape.numAux shape.paddedVarsHalf j, c))
        (MLE.assembleSplitZ shape (W.extract 0 shape.paddedVarsHalf) u X) =
      rowListEval (l.map fun (j, c) => (R1CSShape.spartanCol shape.numAux shape.paddedVarsHalf j, c))
        (MLE.assembleSplitZ shape (W.extract 0 shape.numAux) u X) from this row.toList hbounds
  intro l
  induction l with
  | nil => intro _; simp
  | cons p tl ih =>
    intro hl
    simp only [List.map_cons, rowListEval_cons, ih fun q hq => hl q (List.mem_cons_of_mem _ hq),
      hColEq p.1 (hl p (List.mem_cons_self ..))]

private lemma innerProd_buildBoundMatrixRowComb_half {F : Type} [FieldModel F]
    (shape : R1CSShape F) (W : Array F) (u : F) (X rX : Array F) (rIn : F)
    (hwf : shape.isWellFormed = true) (hwSz : W.size = shape.ipaKeySize)
    (hX : X.size = shape.numPub) (hrx : rX.size = shape.numRoundsX) :
    let W_raw := W.extract 0 shape.numAux
    let W_half := W.extract 0 shape.paddedVarsHalf
    let z := R1CSShape.assembleRelaxed W_raw u X
    MLE.innerProd (MLE.buildBoundMatrixRowComb shape (EqPoly.evals rX) rIn)
        (MLE.assembleSplitZ shape W_half u X) =
      MLE.eval (R1CSShape.mulVec shape.r1cs.a z) rX +
      rIn * MLE.eval (R1CSShape.mulVec shape.r1cs.b z) rX +
      rIn ^ 2 * MLE.eval (R1CSShape.mulVec shape.r1cs.c z) rX := by
  dsimp only
  have hAux_ipa := R1CSShape.numAux_le_ipaKeySize shape
  have hHalf_ipa := (R1CSShape.ipaKeySize_eq_pow2 shape).2.2.1
  have hW_raw_sz : (W.extract 0 shape.numAux).size = shape.numAux := by simp [hwSz, hAux_ipa]
  have hW_half_sz : (W.extract 0 shape.paddedVarsHalf).size = shape.paddedVarsHalf := by
    simp [hwSz, hHalf_ipa]
  have hX_le : 1 + X.size ≤ shape.paddedVarsHalf := hX ▸ shape.paddedVarsHalf_eq_pow2.2.2.1
  have hAux_half := shape.paddedVarsHalf_eq_pow2.2.1
  have hcons : shape.numCons ≤ (EqPoly.evals rX).size := by
    rw [EqPoly.evals_size, hrx, ← shape.paddedCons_eq_pow2.1]; exact shape.paddedCons_eq_pow2.2.1
  have hZ1_sz : (MLE.assembleSplitZ shape (W.extract 0 shape.paddedVarsHalf) u X).size =
      2 * shape.paddedVarsHalf := by
    unfold MLE.assembleSplitZ
    simp only [Array.size_append, MLE.padPow2Zero_size, hW_half_sz, List.size_toArray,
      List.length_singleton]
    rw [max_self, max_eq_right hX_le]; ring
  have hZ2_sz : (MLE.assembleSplitZ shape (W.extract 0 shape.numAux) u X).size =
      2 * shape.paddedVarsHalf := by
    unfold MLE.assembleSplitZ
    simp only [Array.size_append, MLE.padPow2Zero_size, hW_raw_sz, List.size_toArray,
      List.length_singleton]
    rw [max_eq_right hAux_half, max_eq_right hX_le]; ring
  rw [MLE.innerProd_buildBoundMatrixRowComb shape _ rIn _ hwf hcons hZ1_sz]
  obtain ⟨_, _, _, _, hab, hac, hba, hbb, hbc⟩ := (R1CSShape.isWellFormed_eq_true_iff shape).mp hwf
  have hEq :
      (∑ i : Fin shape.numCons, (EqPoly.evals rX)[i.val]'(lt_of_lt_of_le i.isLt hcons) *
        spartanRowEval shape.numAux shape.paddedVarsHalf (shape.r1cs.a.getD i.val #[])
          (MLE.assembleSplitZ shape (W.extract 0 shape.paddedVarsHalf) u X)) +
      rIn * (∑ i : Fin shape.numCons, (EqPoly.evals rX)[i.val]'(lt_of_lt_of_le i.isLt hcons) *
        spartanRowEval shape.numAux shape.paddedVarsHalf (shape.r1cs.b.getD i.val #[])
          (MLE.assembleSplitZ shape (W.extract 0 shape.paddedVarsHalf) u X)) +
      rIn ^ 2 * (∑ i : Fin shape.numCons, (EqPoly.evals rX)[i.val]'(lt_of_lt_of_le i.isLt hcons) *
        spartanRowEval shape.numAux shape.paddedVarsHalf (shape.r1cs.c.getD i.val #[])
          (MLE.assembleSplitZ shape (W.extract 0 shape.paddedVarsHalf) u X)) =
      MLE.innerProd (MLE.buildBoundMatrixRowComb shape (EqPoly.evals rX) rIn)
        (MLE.assembleSplitZ shape (W.extract 0 shape.numAux) u X) := by
    rw [MLE.innerProd_buildBoundMatrixRowComb shape _ rIn _ hwf hcons hZ2_sz]
    have hMat : ∀ (M : Array (Row F)) (hM : M.size = shape.numCons)
        (hb : ∀ row ∈ M.toList, ∀ p ∈ row.toList, p.1 < shape.numVars),
        ∑ i : Fin shape.numCons, (EqPoly.evals rX)[i.val]'(lt_of_lt_of_le i.isLt hcons) *
          spartanRowEval shape.numAux shape.paddedVarsHalf (M.getD i.val #[])
            (MLE.assembleSplitZ shape (W.extract 0 shape.paddedVarsHalf) u X) =
        ∑ i : Fin shape.numCons, (EqPoly.evals rX)[i.val]'(lt_of_lt_of_le i.isLt hcons) *
          spartanRowEval shape.numAux shape.paddedVarsHalf (M.getD i.val #[])
            (MLE.assembleSplitZ shape (W.extract 0 shape.numAux) u X) := fun M hM hb => by
      refine Finset.sum_congr rfl fun i _ => ?_
      have hiM : i.val < M.size := by rw [hM]; exact i.isLt
      rw [arr_getD_lt M i.val hiM, spartanRowEval_assembleSplitZ_half shape W u X _ hwSz hX
        (hb _ (Array.mem_toList_iff.mpr (Array.getElem_mem _)))]
    rw [hMat _ rfl hba, hMat _ hab.symm hbb, hMat _ hac.symm hbc]
  rw [hEq]
  exact MLE.sparseMat_sum_eq shape (W.extract 0 shape.numAux) u X rX rIn hwf hW_raw_sz hX hrx

private lemma spartan_stage1_outer_bound {F : Type} [FieldModel F] [SampleableType F] [Fintype F]
    (hCard : Fintype.card F = FieldModel.modulus F)
    (shape : R1CSShape F) (u : F) (az bz cz E_pad : Array F)
    (haz_sz : az.size = 2 ^ shape.numRoundsX) (hbz_sz : bz.size = 2 ^ shape.numRoundsX)
    (hcz_sz : cz.size = 2 ^ shape.numRoundsX) (hE_pad_sz : E_pad.size = 2 ^ shape.numRoundsX)
    (tau : Vector F shape.numRoundsX)
    (hTau : outerSumOf (EqPoly.evals tau.toArray) az bz cz E_pad u (2 ^ shape.numRoundsX) ≠ 0)
    (prvOuterPoly : (j : Fin shape.numRoundsX) → (Fin j.val → F) → UniPolyDeg3 F)
    (prvOuterEvals : Vector F shape.numRoundsX → F × F × F × F) :
    Pr{let rX ← SampleableType.vector F shape.numRoundsX}[
      let (vA, vB, vC, vE) := prvOuterEvals rX
      let eOuter := (List.finRange shape.numRoundsX).foldl
        (fun cl j => (prvOuterPoly j (fun i => rX[i.val]'(lt_trans i.isLt j.isLt))).eval cl rX[j.val]) 0
      (eOuter == EqPoly.eval tau.toArray rX.toArray * (vA * vB - u * vC - vE)) = true ∧
      prvOuterEvals rX =
        (MLE.eval az rX.toArray, MLE.eval bz rX.toArray, MLE.eval cz rX.toArray, MLE.eval E_pad rX.toArray)] ≤
      ((3 * shape.numRoundsX : Nat) : ℝ≥0∞) / (FieldModel.modulus F : ℝ≥0∞) := by
  let sX := shape.numRoundsX
  have hTau_arr : tau.toArray.size = sX := tau.size_toArray
  have hEqTau_sz : (EqPoly.evals tau.toArray).size = 2 ^ sX := by rw [EqPoly.evals_size, hTau_arr]
  let tClaim1 : (j : Nat) → (hj : j ≤ sX) → (Fin j → F) → F := fun j _ r =>
    outerSumOf
      (foldBindFin (EqPoly.evals tau.toArray) j r)
      (foldBindFin az j r) (foldBindFin bz j r) (foldBindFin cz j r) (foldBindFin E_pad j r)
      u (2 ^ (sX - j))
  let tPoly1 : (j : Nat) → (hj : j < sX) → (Fin j → F) → Polynomial F := fun j _ r =>
    outerRoundPoly
      (foldBindFin (EqPoly.evals tau.toArray) j r)
      (foldBindFin az j r) (foldBindFin bz j r) (foldBindFin cz j r) (foldBindFin E_pad j r)
      u (2 ^ (sX - 1 - j))
  have hOuter := causalSumcheck_rbr_soundness hCard (d := 3) (m := sX)
    UniPolyDeg3.eval UniPolyDeg3.toPolynomial
    UniPolyDeg3.toPolynomial_natDegree_le UniPolyDeg3.toPolynomial_eval_zero_add_one
    UniPolyDeg3.toPolynomial_eval prvOuterPoly 0 tClaim1 tPoly1
    (fun j hj r => outerRoundPoly_natDegree_le _ _ _ _ _ _ _)
    (fun j hj r => by
      dsimp only [tPoly1, tClaim1]
      rw [outerRoundPoly_eval_zero_add_one,
          show 2 * 2 ^ (sX - 1 - j) = 2 ^ (sX - j) by
            rw [show sX - j = (sX - 1 - j) + 1 by omega, Nat.pow_succ']])
    (fun j hj r x => by
      dsimp only [tPoly1, tClaim1]
      have hSub : sX - 1 - j = sX - (j + 1) := by omega
      have hFoldSz : ∀ v : Array F, v.size = 2 ^ sX →
          (foldBindFin v j r).size = 2 * 2 ^ (sX - 1 - j) := fun v hv => by
        rw [show r = (fun i : Fin j => r ⟨i.val, i.isLt⟩) from rfl]
        have := foldBindFin_eq_foldBindFirst v r j (le_refl j)
        rw [this, Sumcheck.foldBindFirst_size v (Array.ofFn r) hv (Nat.le_of_lt hj)
          (by rw [Array.size_ofFn]), show sX - j = (sX - 1 - j) + 1 by omega, Nat.pow_succ']
      rw [outerRoundPoly_eval _ _ _ _ _ _ _
            (hFoldSz _ hEqTau_sz) (hFoldSz _ haz_sz) (hFoldSz _ hbz_sz)
            (hFoldSz _ hcz_sz) (hFoldSz _ hE_pad_sz) x,
          foldBindFin_snoc, foldBindFin_snoc, foldBindFin_snoc, foldBindFin_snoc, foldBindFin_snoc,
          hSub])
    (by dsimp only [tClaim1, foldBindFin]; exact Ne.symm hTau)
    sX (le_refl sX)
  rw [prEvent_vector_eq_finFunc]
  refine (prEvent_mono _ _ _ fun f hf => ?_).trans (hOuter.trans_eq (by rw [Nat.mul_comm]))
  rcases hf with ⟨hOk1, hEvalEq⟩
  have hOk1' :
      (List.finRange sX).foldl
        (fun cl j => (prvOuterPoly j (fun i => (Vector.ofFn f)[i.val]'(lt_trans i.isLt j.isLt))).eval
          cl (Vector.ofFn f)[j.val]) 0 =
      EqPoly.eval tau.toArray (Vector.ofFn f).toArray *
        ((prvOuterEvals (Vector.ofFn f)).1 * (prvOuterEvals (Vector.ofFn f)).2.1 -
          u * (prvOuterEvals (Vector.ofFn f)).2.2.1 - (prvOuterEvals (Vector.ofFn f)).2.2.2) := by
    simpa [beq_iff_eq] using hOk1
  have hFoldPrv :
      foldPrvClaims UniPolyDeg3.eval prvOuterPoly 0 sX (le_refl sX) f =
        EqPoly.eval tau.toArray (Vector.ofFn f).toArray *
          ((prvOuterEvals (Vector.ofFn f)).1 * (prvOuterEvals (Vector.ofFn f)).2.1 -
            u * (prvOuterEvals (Vector.ofFn f)).2.2.1 - (prvOuterEvals (Vector.ofFn f)).2.2.2) := by
    simpa [foldPrvClaims] using hOk1'
  rw [hFoldPrv, hEvalEq]
  have hrs : (Array.ofFn f).size = sX := Array.size_ofFn
  have hArr : (Vector.ofFn f).toArray = Array.ofFn f := Vector.toArray_ofFn
  dsimp only [tClaim1, outerSumOf]
  rw [foldBindFin_eq_foldBindFirst _ f sX (le_refl sX),
      foldBindFin_eq_foldBindFirst _ f sX (le_refl sX),
      foldBindFin_eq_foldBindFirst _ f sX (le_refl sX),
      foldBindFin_eq_foldBindFirst _ f sX (le_refl sX),
      foldBindFin_eq_foldBindFirst _ f sX (le_refl sX),
      Nat.sub_self, pow_zero, Finset.range_one, Finset.sum_singleton,
      Sumcheck.foldBindFirst_end_eval _ _ hEqTau_sz hrs,
      Sumcheck.foldBindFirst_end_eval _ _ haz_sz hrs,
      Sumcheck.foldBindFirst_end_eval _ _ hbz_sz hrs,
      Sumcheck.foldBindFirst_end_eval _ _ hcz_sz hrs,
      Sumcheck.foldBindFirst_end_eval _ _ hE_pad_sz hrs,
      MLE.eval_eqPoly_evals tau.toArray (Array.ofFn f) (by rw [hTau_arr, hrs]),
      hArr]

private lemma spartan_stage2_inner_bound {F : Type} [FieldModel F] [SampleableType F] [Fintype F]
    (hCard : Fintype.card F = FieldModel.modulus F)
    (shape : R1CSShape F) (hwf : shape.isWellFormed = true)
    (W_half : Array F) (hW_half_sz : W_half.size = shape.paddedVarsHalf)
    (u : F) (x : Array F) (hx : x.size = shape.numPub)
    (rX : Vector F shape.numRoundsX) (rIn sIn0 : F)
    (hSIn0 : sIn0 ≠ MLE.innerProd (MLE.buildBoundMatrixRowComb shape (EqPoly.evals rX.toArray) rIn)
      (MLE.assembleSplitZ shape W_half u x))
    (prvInnerPoly : (j : Fin shape.numRoundsY) → (Fin j.val → F) → UniPolyDeg2 F)
    (prvInnerVW : Vector F shape.numRoundsY → F) :
    Pr{let rY ← SampleableType.vector F shape.numRoundsY}[
      (let eInner := (List.finRange shape.numRoundsY).foldl
        (fun cl j => (prvInnerPoly j (fun i => rY[i.val]'(lt_trans i.isLt j.isLt))).eval cl (rY[j.val]'j.isLt)) sIn0
       let vW := prvInnerVW rY
       let rY0 := rY.toArray.getD 0 0; let r'Y := rY.toArray.extract 1 shape.numRoundsY
       let (eA, eB, eC) := MLE.evalSparseABC shape rX.toArray rY.toArray
       let vUX := MLE.evalUX u x r'Y
       (eInner == (eA + rIn * eB + rIn * rIn * eC) * ((1 - rY0) * vW + rY0 * vUX)) = true) ∧
      prvInnerVW rY = MLE.eval W_half (rY.toArray.extract 1 shape.numRoundsY)] ≤
      ((2 * shape.numRoundsY : Nat) : ℝ≥0∞) / (FieldModel.modulus F : ℝ≥0∞) := by
  let sY := shape.numRoundsY
  have hPaddVars := shape.paddedVarsHalf_eq_pow2
  have hTwoVars := shape.two_paddedVarsHalf_eq_pow2
  let matComb := MLE.buildBoundMatrixRowComb shape (EqPoly.evals rX.toArray) rIn
  let Z_half := MLE.assembleSplitZ shape W_half u x
  have hMatSz : matComb.size = 2 ^ sY := by
    dsimp only [matComb]
    rw [MLE.buildBoundMatrixRowComb_size, hTwoVars]
  have hZhalfSz : Z_half.size = 2 ^ sY := by
    dsimp only [Z_half, MLE.assembleSplitZ]
    simp only [Array.size_append, MLE.padPow2Zero_size, hW_half_sz, List.size_toArray,
      List.length_singleton]
    rw [max_self, max_eq_right (hx ▸ hPaddVars.2.2.1), ← two_mul, hTwoVars]
  let tClaim2 : (j : Nat) → (hj : j ≤ sY) → (Fin j → F) → F := fun j _ r =>
    MLE.innerProd (foldBindFin matComb j r) (foldBindFin Z_half j r)
  let tPoly2 : (j : Nat) → (hj : j < sY) → (Fin j → F) → Polynomial F := fun j _ r =>
    productRoundPoly (foldBindFin matComb j r) (foldBindFin Z_half j r) (2 ^ (sY - 1 - j))
  have hInner := causalSumcheck_rbr_soundness hCard (d := 2) (m := sY)
    UniPolyDeg2.eval UniPolyDeg2.toPolynomial
    UniPolyDeg2.toPolynomial_natDegree_le UniPolyDeg2.toPolynomial_eval_zero_add_one
    UniPolyDeg2.toPolynomial_eval prvInnerPoly sIn0 tClaim2 tPoly2
    (fun j hj r => productRoundPoly_natDegree_le _ _ _)
    (fun j hj r => by
      dsimp only [tPoly2, tClaim2]
      have hFoldSz : ∀ v : Array F, v.size = 2 ^ sY →
          (foldBindFin v j r).size = 2 * 2 ^ (sY - 1 - j) := fun v hv => by
        rw [show r = (fun i : Fin j => r ⟨i.val, i.isLt⟩) from rfl]
        rw [foldBindFin_eq_foldBindFirst v r j (le_refl j),
            Sumcheck.foldBindFirst_size v (Array.ofFn r) hv (Nat.le_of_lt hj)
              (by rw [Array.size_ofFn]),
            show sY - j = (sY - 1 - j) + 1 by omega, Nat.pow_succ']
      exact productRoundPoly_eval_zero_add_one _ _ _ (hFoldSz _ hMatSz) (hFoldSz _ hZhalfSz))
    (fun j hj r yVal => by
      dsimp only [tPoly2, tClaim2]
      have hFoldSz : ∀ v : Array F, v.size = 2 ^ sY →
          (foldBindFin v j r).size = 2 * 2 ^ (sY - 1 - j) := fun v hv => by
        rw [show r = (fun i : Fin j => r ⟨i.val, i.isLt⟩) from rfl]
        rw [foldBindFin_eq_foldBindFirst v r j (le_refl j),
            Sumcheck.foldBindFirst_size v (Array.ofFn r) hv (Nat.le_of_lt hj)
              (by rw [Array.size_ofFn]),
            show sY - j = (sY - 1 - j) + 1 by omega, Nat.pow_succ']
      rw [productRoundPoly_eval _ _ _ (hFoldSz _ hMatSz) (hFoldSz _ hZhalfSz) yVal,
          foldBindFin_snoc, foldBindFin_snoc])
    (by dsimp only [tClaim2, foldBindFin]; exact hSIn0)
    sY (le_refl sY)
  rw [prEvent_vector_eq_finFunc]
  refine (prEvent_mono _ _ _ fun f hf => ?_).trans (hInner.trans_eq (by rw [Nat.mul_comm]))
  rcases hf with ⟨hOk2, hVW⟩
  have hOk2' :
      foldPrvClaims UniPolyDeg2.eval prvInnerPoly sIn0 sY (le_refl sY) f =
        ((MLE.evalSparseABC shape rX.toArray (Vector.ofFn f).toArray).1 +
          rIn * (MLE.evalSparseABC shape rX.toArray (Vector.ofFn f).toArray).2.1 +
          rIn * rIn * (MLE.evalSparseABC shape rX.toArray (Vector.ofFn f).toArray).2.2) *
          ((1 - (Vector.ofFn f).toArray.getD 0 0) * prvInnerVW (Vector.ofFn f) +
            (Vector.ofFn f).toArray.getD 0 0 *
              MLE.evalUX u x ((Vector.ofFn f).toArray.extract 1 sY)) := by
    simp only [beq_iff_eq] at hOk2
    simpa only [foldPrvClaims, Vector.getElem_ofFn] using hOk2
  rw [hOk2', hVW]
  have hrs : (Array.ofFn f).size = sY := Array.size_ofFn
  have hArr : (Vector.ofFn f).toArray = Array.ofFn f := Vector.toArray_ofFn
  rw [hArr]
  have hY0 : (Array.ofFn f).getD 0 0 =
      (Array.ofFn f)[0]'(by rw [hrs]; simp [sY, R1CSShape.numRoundsY]) := by
    rw [arr_getD_lt _ 0 (by rw [hrs]; simp [sY, R1CSShape.numRoundsY])]
  have hSplit := MLE.eval_sparseABC_mul_splitZ shape W_half u x rX.toArray (Array.ofFn f) rIn
    hwf (le_of_eq hW_half_sz) (hx ▸ hPaddVars.2.2.1) rX.size_toArray hrs
  dsimp only at hSplit
  rw [← hY0, hrs] at hSplit
  rw [show rIn * rIn = rIn ^ 2 by ring, hSplit]
  dsimp only [tClaim2]
  have hFM_sz : (Sumcheck.foldBindFirst matComb (Array.ofFn f) sY).size = 1 := by
    rw [Sumcheck.foldBindFirst_size matComb (Array.ofFn f) hMatSz (le_refl sY) (le_of_eq hrs.symm),
      Nat.sub_self, pow_zero]
  have hFZ_sz : (Sumcheck.foldBindFirst Z_half (Array.ofFn f) sY).size = 1 := by
    rw [Sumcheck.foldBindFirst_size Z_half (Array.ofFn f) hZhalfSz (le_refl sY) (le_of_eq hrs.symm),
      Nat.sub_self, pow_zero]
  rw [foldBindFin_eq_foldBindFirst _ f sY (le_refl sY),
      foldBindFin_eq_foldBindFirst _ f sY (le_refl sY),
      MLE.innerProd_eq_sum_range,
      hFM_sz, hFZ_sz, min_self, Finset.range_one, Finset.sum_singleton,
      arr_getD_lt _ 0 (by rw [hFM_sz]; omega),
      arr_getD_lt _ 0 (by rw [hFZ_sz]; omega),
      ← arr_getD_lt (Sumcheck.foldBindFirst matComb (Array.ofFn f) sY) 0 (by rw [hFM_sz]; omega),
      ← arr_getD_lt (Sumcheck.foldBindFirst Z_half (Array.ofFn f) sY) 0 (by rw [hFZ_sz]; omega),
      Sumcheck.foldBindFirst_end_eval _ _ hMatSz hrs,
      Sumcheck.foldBindFirst_end_eval _ _ hZhalfSz hrs]

private lemma spartan_stage3_batch_bound {F : Type} [FieldModel F] [SampleableType F] [Fintype F]
    (hCard : Fintype.card F = FieldModel.modulus F)
    (shape : R1CSShape F) (W : RelaxedR1CSWitness F)
    (hwSz : W.W.size = shape.ipaKeySize) (heSz : W.E.size = shape.ipaKeySize)
    (rX : Vector F shape.numRoundsX) (rY : Vector F shape.numRoundsY)
    (beta vW vE : F)
    (hBeta : vW + beta * vE ≠
      MLE.eval (W.W.extract 0 shape.paddedVarsHalf) (rY.toArray.extract 1 shape.numRoundsY) +
        beta * MLE.eval (W.E.extract 0 shape.paddedCons) rX.toArray)
    (prvBatchPoly : (j : Fin shape.numRoundsK) → (Fin j.val → F) → UniPolyDeg2 F) :
    Pr{let rU ← SampleableType.vector F shape.numRoundsK}[
      (let eBatch := (List.finRange shape.numRoundsK).foldl
        (fun cl j => (prvBatchPoly j (fun i => rU[i.val]'(lt_trans i.isLt j.isLt))).eval cl (rU[j.val]'j.isLt))
        (vW + beta * vE)
       let wU := MLE.eval W.W rU.toArray; let eU := MLE.eval W.E rU.toArray
       let rHatW := MLE.liftPointMSB shape.numRoundsK (rY.toArray.extract 1 shape.numRoundsY)
       let rHatE := MLE.liftPointMSB shape.numRoundsK rX.toArray
       eBatch == wU * EqPoly.eval rHatW rU.toArray + beta * eU * EqPoly.eval rHatE rU.toArray) = true] ≤
      ((2 * shape.numRoundsK : Nat) : ℝ≥0∞) / (FieldModel.modulus F : ℝ≥0∞) := by
  let sY := shape.numRoundsY
  let k := shape.numRoundsK
  have hPaddCons := shape.paddedCons_eq_pow2
  have hPaddVars := shape.paddedVarsHalf_eq_pow2
  have hkPow := R1CSShape.ipaKeySize_eq_pow2 shape
  let r'Y := rY.toArray.extract 1 sY
  let rHatW := MLE.liftPointMSB k r'Y
  let rHatE := MLE.liftPointMSB k rX.toArray
  have hr'YSz : r'Y.size = shape.numRoundsW := by
    simp [r'Y, rY.size_toArray, sY, R1CSShape.numRoundsY]
  have hrHatWSz : (EqPoly.evals rHatW).size = 2 ^ k := by
    rw [EqPoly.evals_size, MLE.liftPointMSB_size k r'Y (by rw [hr'YSz]; exact hkPow.2.2.2.2.2.1)]
  have hrHatESz : (EqPoly.evals rHatE).size = 2 ^ k := by
    rw [EqPoly.evals_size, MLE.liftPointMSB_size k rX.toArray (by rw [rX.size_toArray]; exact hkPow.2.2.2.2.1)]
  have hWKSz : W.W.size = 2 ^ k := hwSz.trans hkPow.1
  have hEKSz : W.E.size = 2 ^ k := heSz.trans hkPow.1
  have hvWEq : MLE.eval W.W rHatW = MLE.eval (W.W.extract 0 shape.paddedVarsHalf) r'Y := by
    dsimp only [rHatW]
    rw [mle_eval_liftPointMSB_extract W.W r'Y hWKSz (by rw [hr'YSz]; exact hkPow.2.2.2.2.2.1),
        hr'YSz, hPaddVars.1]
  have hvEEq : MLE.eval W.E rHatE = MLE.eval (W.E.extract 0 shape.paddedCons) rX.toArray := by
    dsimp only [rHatE]
    rw [mle_eval_liftPointMSB_extract W.E rX.toArray hEKSz (by rw [rX.size_toArray]; exact hkPow.2.2.2.2.1),
        rX.size_toArray, ← hPaddCons.1]
  let init3 := vW + beta * vE
  have hInit3Ne : init3 ≠
      batchSumOf W.W W.E (EqPoly.evals rHatW) (EqPoly.evals rHatE) beta (2 ^ k) := by
    rw [batchSumOf_eq_innerProd W.W W.E (EqPoly.evals rHatW) (EqPoly.evals rHatE) beta
          (2 ^ k) hWKSz hEKSz hrHatWSz hrHatESz,
        ← MLE.eval_eq_dot_evals W.W rHatW (by rw [hWKSz, MLE.liftPointMSB_size k r'Y (by rw [hr'YSz]; exact hkPow.2.2.2.2.2.1)]),
        ← MLE.eval_eq_dot_evals W.E rHatE (by rw [hEKSz, MLE.liftPointMSB_size k rX.toArray (by rw [rX.size_toArray]; exact hkPow.2.2.2.2.1)]),
        hvWEq, hvEEq]
    exact hBeta
  let tClaim3 : (j : Nat) → (hj : j ≤ k) → (Fin j → F) → F := fun j _ r =>
    batchSumOf (foldBindFin W.W j r) (foldBindFin W.E j r)
      (foldBindFin (EqPoly.evals rHatW) j r) (foldBindFin (EqPoly.evals rHatE) j r)
      beta (2 ^ (k - j))
  let tPoly3 : (j : Nat) → (hj : j < k) → (Fin j → F) → Polynomial F := fun j _ r =>
    batchRoundPoly (foldBindFin W.W j r) (foldBindFin W.E j r)
      (foldBindFin (EqPoly.evals rHatW) j r) (foldBindFin (EqPoly.evals rHatE) j r)
      beta (2 ^ (k - 1 - j))
  have hBatch := causalSumcheck_rbr_soundness hCard (d := 2) (m := k)
    UniPolyDeg2.eval UniPolyDeg2.toPolynomial
    UniPolyDeg2.toPolynomial_natDegree_le UniPolyDeg2.toPolynomial_eval_zero_add_one
    UniPolyDeg2.toPolynomial_eval prvBatchPoly init3 tClaim3 tPoly3
    (fun j hj r => batchRoundPoly_natDegree_le _ _ _ _ _ _)
    (fun j hj r => by
      dsimp only [tPoly3, tClaim3]
      rw [batchRoundPoly_eval_zero_add_one,
          show 2 * 2 ^ (k - 1 - j) = 2 ^ (k - j) by
            rw [show k - j = (k - 1 - j) + 1 by omega, Nat.pow_succ']])
    (fun j hj r uVal => by
      dsimp only [tPoly3, tClaim3]
      have hSub : k - 1 - j = k - (j + 1) := by omega
      have hFoldSz : ∀ v : Array F, v.size = 2 ^ k →
          (foldBindFin v j r).size = 2 * 2 ^ (k - 1 - j) := fun v hv => by
        rw [show r = (fun i : Fin j => r ⟨i.val, i.isLt⟩) from rfl]
        rw [foldBindFin_eq_foldBindFirst v r j (le_refl j),
            Sumcheck.foldBindFirst_size v (Array.ofFn r) hv (Nat.le_of_lt hj)
              (by rw [Array.size_ofFn]),
            show k - j = (k - 1 - j) + 1 by omega, Nat.pow_succ']
      rw [batchRoundPoly_eval _ _ _ _ _ _
            (hFoldSz _ hWKSz) (hFoldSz _ hEKSz) (hFoldSz _ hrHatWSz) (hFoldSz _ hrHatESz) uVal,
          foldBindFin_snoc, foldBindFin_snoc, foldBindFin_snoc, foldBindFin_snoc, hSub])
    (by dsimp only [tClaim3, foldBindFin]; exact hInit3Ne)
    k (le_refl k)
  rw [prEvent_vector_eq_finFunc]
  refine (prEvent_mono _ _ _ fun f hf => ?_).trans (hBatch.trans_eq (by rw [Nat.mul_comm]))
  have hOk3 :
      foldPrvClaims UniPolyDeg2.eval prvBatchPoly init3 k (le_refl k) f =
        MLE.eval W.W (Vector.ofFn f).toArray * EqPoly.eval rHatW (Vector.ofFn f).toArray +
          beta * MLE.eval W.E (Vector.ofFn f).toArray * EqPoly.eval rHatE (Vector.ofFn f).toArray := by
    rw [beq_iff_eq] at hf
    simpa only [foldPrvClaims, init3, rHatW, rHatE, r'Y, Vector.getElem_ofFn] using hf
  have hrs : (Array.ofFn f).size = k := Array.size_ofFn
  have hArr : (Vector.ofFn f).toArray = Array.ofFn f := Vector.toArray_ofFn
  rw [hOk3, hArr,
      ← MLE.eval_eqPoly_evals rHatW (Array.ofFn f) (by rw [hrs]; exact MLE.liftPointMSB_size k r'Y (by rw [hr'YSz]; exact hkPow.2.2.2.2.2.1)),
      ← MLE.eval_eqPoly_evals rHatE (Array.ofFn f) (by rw [hrs]; exact MLE.liftPointMSB_size k rX.toArray (by rw [rX.size_toArray]; exact hkPow.2.2.2.2.1))]
  dsimp only [tClaim3, batchSumOf]
  rw [foldBindFin_eq_foldBindFirst _ f k (le_refl k),
      foldBindFin_eq_foldBindFirst _ f k (le_refl k),
      foldBindFin_eq_foldBindFirst _ f k (le_refl k),
      foldBindFin_eq_foldBindFirst _ f k (le_refl k),
      Nat.sub_self, pow_zero, Finset.range_one, Finset.sum_singleton,
      Sumcheck.foldBindFirst_end_eval _ _ hWKSz hrs,
      Sumcheck.foldBindFirst_end_eval _ _ hEKSz hrs,
      Sumcheck.foldBindFirst_end_eval _ _ hrHatWSz hrs,
      Sumcheck.foldBindFirst_end_eval _ _ hrHatESz hrs]
  ring

private lemma spartan_stages123_sharp_bound
    {F Comm Jac CK StdInst RelInst G : Type}
    [FieldModel F] [TranscriptField F] [AddCommGroup G]
    [C : LawfulCommitmentCurve F Comm Jac CK StdInst RelInst G]
    [SampleableType F] [Fintype F]
    (hCard : Fintype.card F = FieldModel.modulus F)
    {ck : CK} (hKey : LawfulCommitmentKey (C := C) ck)
    (shape : R1CSShape F) (hwf : shape.isWellFormed = true)
    (U : RelInst) (hx : (C.rnifsOps.instX U).size = shape.numPub)
    (hck : shape.ipaKeySize ≤ (C.ckGens ck).size)
    (W : RelaxedR1CSWitness F)
    (hwSz : W.W.size = shape.ipaKeySize) (heSz : W.E.size = shape.ipaKeySize)
    (hcw : C.rnifsOps.instCommW U = C.commitBlindedAffine ck W.W W.rW)
    (hce : C.rnifsOps.instCommE U = C.commitBlindedAffine ck W.E W.rE)
    (hNotSat : ¬ CommitmentModel.SatRelaxedAt (C := C) shape.ipaKeySize shape.ipaKeySize shape ck U W)
    (prvOuterPoly : Vector F shape.numRoundsX → (j : Fin shape.numRoundsX) →
      (Fin j.val → F) → UniPolyDeg3 F)
    (prvOuterEvals : Vector F shape.numRoundsX → Vector F shape.numRoundsX → F × F × F × F)
    (prvInnerPoly : Vector F shape.numRoundsX → Vector F shape.numRoundsX → F →
      (j : Fin shape.numRoundsY) → (Fin j.val → F) → UniPolyDeg2 F)
    (prvInnerVW : Vector F shape.numRoundsX → Vector F shape.numRoundsX → F →
      Vector F shape.numRoundsY → F)
    (prvBatchPoly : Vector F shape.numRoundsX → Vector F shape.numRoundsX → F →
      Vector F shape.numRoundsY → F → (j : Fin shape.numRoundsK) → (Fin j.val → F) → UniPolyDeg2 F) :
    Pr{let ok ← do
         let tau ← SampleableType.vector F shape.numRoundsX
         let rX ← SampleableType.vector F shape.numRoundsX
         let rIn ← $ᵗ F
         let rY ← SampleableType.vector F shape.numRoundsY
         let beta ← $ᵗ F
         let rU ← SampleableType.vector F shape.numRoundsK
         let u := C.rnifsOps.instU U; let x := C.rnifsOps.instX U
         let (vA, vB, vC, vE) := prvOuterEvals tau rX
         let eOuter := (List.finRange shape.numRoundsX).foldl
           (fun cl j => (prvOuterPoly tau j (fun i => rX[i.val]'(lt_trans i.isLt j.isLt))).eval cl rX[j.val]) 0
         let ok1 := eOuter == EqPoly.eval tau.toArray rX.toArray * (vA * vB - u * vC - vE)
         let sIn0 := vA + rIn * vB + rIn * rIn * vC
         let eInner := (List.finRange shape.numRoundsY).foldl
           (fun cl j => (prvInnerPoly tau rX rIn j (fun i => rY[i.val]'(lt_trans i.isLt j.isLt))).eval cl rY[j.val]) sIn0
         let vW := prvInnerVW tau rX rIn rY
         let rY0 := rY.toArray.getD 0 0; let r'Y := rY.toArray.extract 1 shape.numRoundsY
         let (eA, eB, eC) := MLE.evalSparseABC shape rX.toArray rY.toArray
         let vUX := MLE.evalUX u x r'Y
         let ok2 := eInner == (eA + rIn * eB + rIn * rIn * eC) * ((1 - rY0) * vW + rY0 * vUX)
         let eBatch := (List.finRange shape.numRoundsK).foldl
           (fun cl j => (prvBatchPoly tau rX rIn rY beta j (fun i => rU[i.val]'(lt_trans i.isLt j.isLt))).eval cl rU[j.val])
           (vW + beta * vE)
         let wU := MLE.eval W.W rU.toArray; let eU := MLE.eval W.E rU.toArray
         let rHatW := MLE.liftPointMSB shape.numRoundsK r'Y
         let rHatE := MLE.liftPointMSB shape.numRoundsK rX.toArray
         let ok3 := eBatch == wU * EqPoly.eval rHatW rU.toArray + beta * eU * EqPoly.eval rHatE rU.toArray
         pure (ok1 && ok2 && ok3)}[ok = true] ≤
      ((4 * shape.numRoundsX + 2 * shape.numRoundsY + 2 * shape.numRoundsK + 3 : Nat) : ℝ≥0∞) /
        (FieldModel.modulus F : ℝ≥0∞) := by
  let _ := hKey
  let u := C.rnifsOps.instU U
  let x := C.rnifsOps.instX U
  let sX := shape.numRoundsX
  let sY := shape.numRoundsY
  let k := shape.numRoundsK
  have hPaddCons := shape.paddedCons_eq_pow2
  have hPaddVars := shape.paddedVarsHalf_eq_pow2
  have hTwoVars := shape.two_paddedVarsHalf_eq_pow2
  have hkPow := R1CSShape.ipaKeySize_eq_pow2 shape
  have hAux_ipa := R1CSShape.numAux_le_ipaKeySize shape
  have hCons_ipa := R1CSShape.numCons_le_ipaKeySize shape
  let W_raw := W.W.extract 0 shape.numAux
  let E_raw := W.E.extract 0 shape.numCons
  let W_half := W.W.extract 0 shape.paddedVarsHalf
  let E_pad := W.E.extract 0 shape.paddedCons
  have hW_raw_sz : W_raw.size = shape.numAux := by simp [W_raw, hwSz, hAux_ipa]
  have hE_raw_sz : E_raw.size = shape.numCons := by simp [E_raw, heSz, hCons_ipa]
  have hW_half_sz : W_half.size = shape.paddedVarsHalf := by
    simp [W_half, hwSz, hkPow.2.2.1]
  have hE_pad_sz : E_pad.size = 2 ^ sX := by
    rw [← hPaddCons.1]; simp [E_pad, heSz, hkPow.2.1]
  have hckMin : max shape.ipaKeySize shape.ipaKeySize ≤ (C.ckGens ck).size := by
    rw [max_self]; exact hck
  have hNotCons : ¬ shape.SatRelaxedConstraints W_raw E_raw u x := by
    intro hsat
    exact hNotSat ⟨hckMin, hAux_ipa, hCons_ipa, hwSz, heSz, hsat, hcw, hce⟩
  let z := R1CSShape.assembleRelaxed W_raw u x
  let Az := R1CSShape.mulVec shape.r1cs.a z
  let Bz := R1CSShape.mulVec shape.r1cs.b z
  let Cz := R1CSShape.mulVec shape.r1cs.c z
  let az := MLE.padPow2Zero Az shape.paddedCons
  let bz := MLE.padPow2Zero Bz shape.paddedCons
  let cz := MLE.padPow2Zero Cz shape.paddedCons
  obtain ⟨_, _, _, _, hab, hac, _⟩ := (R1CSShape.isWellFormed_eq_true_iff shape).mp hwf
  have hAz_sz : Az.size = shape.numCons := by rw [R1CSShape.mulVec_size]; rfl
  have hBz_sz : Bz.size = shape.numCons := by rw [R1CSShape.mulVec_size, ← hab]; rfl
  have hCz_sz : Cz.size = shape.numCons := by rw [R1CSShape.mulVec_size, ← hac]; rfl
  have haz_sz : az.size = 2 ^ sX := by
    rw [← hPaddCons.1]; simp [az, hAz_sz, hPaddCons.2.1]
  have hbz_sz : bz.size = 2 ^ sX := by
    rw [← hPaddCons.1]; simp [bz, hBz_sz, hPaddCons.2.1]
  have hcz_sz : cz.size = 2 ^ sX := by
    rw [← hPaddCons.1]; simp [cz, hCz_sz, hPaddCons.2.1]
  have hUnsatRow : ∃ i₀ : Fin (2 ^ sX),
      (az[i₀.val]'(by omega) * bz[i₀.val]'(by omega) - u * cz[i₀.val]'(by omega) -
        E_pad[i₀.val]'(by omega)) ≠ 0 := by
    by_contra hall
    push Not at hall
    apply hNotCons
    refine ⟨hwf, hW_raw_sz, hE_raw_sz, hx, fun i hi => ?_⟩
    have hiX : i < 2 ^ sX := lt_of_lt_of_le hi (hPaddCons.1 ▸ hPaddCons.2.1)
    have hiPC : i < shape.paddedCons := hPaddCons.1 ▸ hiX
    have h0 := hall ⟨i, hiX⟩
    dsimp only [az, bz, cz, E_pad, Az, Bz, Cz] at h0
    have hA0 : (MLE.padPow2Zero (R1CSShape.mulVec shape.r1cs.a z) shape.paddedCons)[i]'(by
        rw [MLE.padPow2Zero_size, hAz_sz, max_eq_right hPaddCons.2.1]; exact hiPC) =
        (shape.r1cs.a.getD i #[]).eval z := by
      rw [MLE.padPow2Zero_getElem_lt _ _ (by rw [hAz_sz]; exact hi),
          R1CSShape.mulVec_getElem _ _ (by rw [hAz_sz]; exact hi),
          arr_getD_lt shape.r1cs.a i (by exact hi)]
      rfl
    have hB0 : (MLE.padPow2Zero (R1CSShape.mulVec shape.r1cs.b z) shape.paddedCons)[i]'(by
        rw [MLE.padPow2Zero_size, hBz_sz, max_eq_right hPaddCons.2.1]; exact hiPC) =
        (shape.r1cs.b.getD i #[]).eval z := by
      rw [MLE.padPow2Zero_getElem_lt _ _ (by rw [hBz_sz]; exact hi),
          R1CSShape.mulVec_getElem _ _ (by rw [hBz_sz]; exact hi),
          arr_getD_lt shape.r1cs.b i (by rw [← hab]; exact hi)]
    have hC0 : (MLE.padPow2Zero (R1CSShape.mulVec shape.r1cs.c z) shape.paddedCons)[i]'(by
        rw [MLE.padPow2Zero_size, hCz_sz, max_eq_right hPaddCons.2.1]; exact hiPC) =
        (shape.r1cs.c.getD i #[]).eval z := by
      rw [MLE.padPow2Zero_getElem_lt _ _ (by rw [hCz_sz]; exact hi),
          R1CSShape.mulVec_getElem _ _ (by rw [hCz_sz]; exact hi),
          arr_getD_lt shape.r1cs.c i (by rw [← hac]; exact hi)]
    have hE0' : (W.E.extract 0 shape.paddedCons)[i]'(by
        rw [Array.size_extract, heSz, min_eq_left hkPow.2.1]; exact hiPC) =
        E_raw[i]'(by rw [hE_raw_sz]; exact hi) := by
      simp [E_raw, Array.getElem_extract]
    have hE0 : (W.E.extract 0 shape.paddedCons)[i]'(by
        rw [Array.size_extract, heSz, min_eq_left hkPow.2.1]; exact hiPC) = E_raw.getD i 0 := by
      rw [arr_getD_lt E_raw i (by rw [hE_raw_sz]; exact hi), hE0']
    rw [hA0, hB0, hC0, hE0] at h0
    unfold R1CSShape.RowSatRelaxed
    linear_combination h0
  let cTau : Fin (2 ^ sX) → F := fun i =>
    az[i.val]'(by omega) * bz[i.val]'(by omega) - u * cz[i.val]'(by omega) - E_pad[i.val]'(by omega)
  let claim1 : Vector F sX → F := fun tau =>
    outerSumOf (EqPoly.evals tau.toArray) az bz cz E_pad u (2 ^ sX)
  have hTauBound :
      Pr{let tau ← SampleableType.vector F sX}[claim1 tau = 0] ≤
        (sX : ℝ≥0∞) / (FieldModel.modulus F : ℝ≥0∞) := by
    have hEqTau : ∀ tau : Vector F sX,
        claim1 tau =
          ∑ i : Fin (2 ^ sX),
            (EqPoly.evals tau.toArray)[i.val]'(by rw [EqPoly.evals_size, tau.size_toArray]; exact i.isLt) *
              cTau i := fun tau => by
      dsimp only [claim1, outerSumOf, cTau]
      rw [← Fin.sum_univ_eq_sum_range]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [arr_getD_lt (EqPoly.evals tau.toArray) i.val (by rw [EqPoly.evals_size, tau.size_toArray]; exact i.isLt),
          arr_getD_lt az i.val (by omega), arr_getD_lt bz i.val (by omega),
          arr_getD_lt cz i.val (by omega), arr_getD_lt E_pad i.val (by omega)]
    rw [prEvent_congr _ _ _ fun tau => by rw [hEqTau tau]]
    exact prEvent_eqPoly_inner_eq_zero_le_div hCard sX cTau hUnsatRow
  let kBeta : Vector F sX → Vector F sX → F → Vector F sY → F → ProbComp Bool :=
    fun tau rX rIn rY beta => do
      let rU ← SampleableType.vector F k
      let (vA, vB, vC, vE) := prvOuterEvals tau rX
      let eOuter := (List.finRange sX).foldl
        (fun cl j => (prvOuterPoly tau j (fun i => rX[i.val]'(lt_trans i.isLt j.isLt))).eval cl rX[j.val]) 0
      let ok1 := eOuter == EqPoly.eval tau.toArray rX.toArray * (vA * vB - u * vC - vE)
      let sIn0 := vA + rIn * vB + rIn * rIn * vC
      let eInner := (List.finRange sY).foldl
        (fun cl j => (prvInnerPoly tau rX rIn j (fun i => rY[i.val]'(lt_trans i.isLt j.isLt))).eval cl rY[j.val]) sIn0
      let vW := prvInnerVW tau rX rIn rY
      let rY0 := rY.toArray.getD 0 0; let r'Y := rY.toArray.extract 1 sY
      let (eA, eB, eC) := MLE.evalSparseABC shape rX.toArray rY.toArray
      let vUX := MLE.evalUX u x r'Y
      let ok2 := eInner == (eA + rIn * eB + rIn * rIn * eC) * ((1 - rY0) * vW + rY0 * vUX)
      let eBatch := (List.finRange k).foldl
        (fun cl j => (prvBatchPoly tau rX rIn rY beta j (fun i => rU[i.val]'(lt_trans i.isLt j.isLt))).eval cl rU[j.val])
        (vW + beta * vE)
      let wU := MLE.eval W.W rU.toArray; let eU := MLE.eval W.E rU.toArray
      let rHatW := MLE.liftPointMSB k r'Y
      let rHatE := MLE.liftPointMSB k rX.toArray
      let ok3 := eBatch == wU * EqPoly.eval rHatW rU.toArray + beta * eU * EqPoly.eval rHatE rU.toArray
      pure (ok1 && ok2 && ok3)
  let kRY : Vector F sX → Vector F sX → F → Vector F sY → ProbComp Bool :=
    fun tau rX rIn rY => ($ᵗ F) >>= kBeta tau rX rIn rY
  let kRIn : Vector F sX → Vector F sX → F → ProbComp Bool :=
    fun tau rX rIn => SampleableType.vector F sY >>= kRY tau rX rIn
  let kRX : Vector F sX → Vector F sX → ProbComp Bool :=
    fun tau rX => ($ᵗ F) >>= kRIn tau rX
  let kTau : Vector F sX → ProbComp Bool :=
    fun tau => SampleableType.vector F sX >>= kRX tau
  have hGoalEq :
      Pr{let ok ← do
           let tau ← SampleableType.vector F shape.numRoundsX
           let rX ← SampleableType.vector F shape.numRoundsX
           let rIn ← $ᵗ F
           let rY ← SampleableType.vector F shape.numRoundsY
           let beta ← $ᵗ F
           let rU ← SampleableType.vector F shape.numRoundsK
           let u := C.rnifsOps.instU U; let x := C.rnifsOps.instX U
           let (vA, vB, vC, vE) := prvOuterEvals tau rX
           let eOuter := (List.finRange shape.numRoundsX).foldl
             (fun cl j => (prvOuterPoly tau j (fun i => rX[i.val]'(lt_trans i.isLt j.isLt))).eval cl rX[j.val]) 0
           let ok1 := eOuter == EqPoly.eval tau.toArray rX.toArray * (vA * vB - u * vC - vE)
           let sIn0 := vA + rIn * vB + rIn * rIn * vC
           let eInner := (List.finRange shape.numRoundsY).foldl
             (fun cl j => (prvInnerPoly tau rX rIn j (fun i => rY[i.val]'(lt_trans i.isLt j.isLt))).eval cl rY[j.val]) sIn0
           let vW := prvInnerVW tau rX rIn rY
           let rY0 := rY.toArray.getD 0 0; let r'Y := rY.toArray.extract 1 shape.numRoundsY
           let (eA, eB, eC) := MLE.evalSparseABC shape rX.toArray rY.toArray
           let vUX := MLE.evalUX u x r'Y
           let ok2 := eInner == (eA + rIn * eB + rIn * rIn * eC) * ((1 - rY0) * vW + rY0 * vUX)
           let eBatch := (List.finRange shape.numRoundsK).foldl
             (fun cl j => (prvBatchPoly tau rX rIn rY beta j (fun i => rU[i.val]'(lt_trans i.isLt j.isLt))).eval cl rU[j.val])
             (vW + beta * vE)
           let wU := MLE.eval W.W rU.toArray; let eU := MLE.eval W.E rU.toArray
           let rHatW := MLE.liftPointMSB shape.numRoundsK r'Y
           let rHatE := MLE.liftPointMSB shape.numRoundsK rX.toArray
           let ok3 := eBatch == wU * EqPoly.eval rHatW rU.toArray + beta * eU * EqPoly.eval rHatE rU.toArray
           pure (ok1 && ok2 && ok3)}[ok = true] =
      Pr{let ok ← (SampleableType.vector F sX >>= kTau)}[ok = true] := by
    simp only [kTau, kRX, kRIn, kRY, kBeta, prEvent_norm]
    dsimp only [sX, sY, k, u, x]
  rw [hGoalEq]
  -- Peel `tau`
  refine (prEvent_bind_le_prEvent_add (SampleableType.vector F sX) kTau
    (fun tau => claim1 tau = 0) (fun ok : Bool => ok = true)
    (ε := ((3 * sX + 2 + 2 * sY + 1 + 2 * k : Nat) : ℝ≥0∞) /
      (FieldModel.modulus F : ℝ≥0∞)) fun tau hTau => ?_).trans ?_
  · -- Fixed `tau` with `claim1 tau ≠ 0`, peel `rX`
    have hStage1Bound :
        Pr{let rX ← SampleableType.vector F sX}[
          let (vA, vB, vC, vE) := prvOuterEvals tau rX
          let eOuter := (List.finRange sX).foldl
            (fun cl j => (prvOuterPoly tau j (fun i => rX[i.val]'(lt_trans i.isLt j.isLt))).eval cl rX[j.val]) 0
          (eOuter == EqPoly.eval tau.toArray rX.toArray * (vA * vB - u * vC - vE)) = true ∧
          prvOuterEvals tau rX =
            (MLE.eval az rX.toArray, MLE.eval bz rX.toArray, MLE.eval cz rX.toArray, MLE.eval E_pad rX.toArray)] ≤
        ((3 * sX : Nat) : ℝ≥0∞) / (FieldModel.modulus F : ℝ≥0∞) :=
      spartan_stage1_outer_bound hCard shape u az bz cz E_pad haz_sz hbz_sz hcz_sz hE_pad_sz
        tau hTau (prvOuterPoly tau) (prvOuterEvals tau)
    rw [show (3 * sX + 2 + 2 * sY + 1 + 2 * k : Nat) = 3 * sX + (2 + 2 * sY + 1 + 2 * k) by omega,
      Nat.cast_add, ENNReal.add_div]
    refine (prEvent_bind_le_prEvent_add (SampleableType.vector F sX) (kRX tau)
      (fun rX =>
        let (vA, vB, vC, vE) := prvOuterEvals tau rX
        let eOuter := (List.finRange sX).foldl
          (fun cl j => (prvOuterPoly tau j (fun i => rX[i.val]'(lt_trans i.isLt j.isLt))).eval cl rX[j.val]) 0
        (eOuter == EqPoly.eval tau.toArray rX.toArray * (vA * vB - u * vC - vE)) = true ∧
        prvOuterEvals tau rX =
          (MLE.eval az rX.toArray, MLE.eval bz rX.toArray, MLE.eval cz rX.toArray, MLE.eval E_pad rX.toArray))
      (fun ok : Bool => ok = true)
      (ε := ((2 + 2 * sY + 1 + 2 * k : Nat) : ℝ≥0∞) / (FieldModel.modulus F : ℝ≥0∞))
      fun rX hrX => ?_).trans (add_le_add hStage1Bound le_rfl)
    -- Fixed `rX` with `¬ bad2 rX`
    let eOuter := (List.finRange sX).foldl
      (fun cl j => (prvOuterPoly tau j (fun i => rX[i.val]'(lt_trans i.isLt j.isLt))).eval cl (rX[j.val]'j.isLt)) 0
    let ok1 := eOuter == EqPoly.eval tau.toArray rX.toArray *
      ((prvOuterEvals tau rX).1 * (prvOuterEvals tau rX).2.1 - u * (prvOuterEvals tau rX).2.2.1 -
        (prvOuterEvals tau rX).2.2.2)
    by_cases hOk1 : ok1 = false
    · refine le_trans (le_of_eq ?_) zero_le
      dsimp only [ok1, eOuter] at hOk1
      dsimp only [kRX, kRIn, kRY, kBeta]
      simp only [hOk1, Bool.false_and, Bool.false_eq_true, prEvent_norm]
      simp
    · have hOk1T : ok1 = true := Bool.eq_true_of_not_eq_false hOk1
      have hOuterNe : prvOuterEvals tau rX ≠
          (MLE.eval az rX.toArray, MLE.eval bz rX.toArray, MLE.eval cz rX.toArray, MLE.eval E_pad rX.toArray) :=
        fun h => hrX ⟨hOk1T, h⟩
      let vA := (prvOuterEvals tau rX).1
      let vB := (prvOuterEvals tau rX).2.1
      let vC := (prvOuterEvals tau rX).2.2.1
      let vE := (prvOuterEvals tau rX).2.2.2
      let vA_true := MLE.eval az rX.toArray
      let vB_true := MLE.eval bz rX.toArray
      let vC_true := MLE.eval cz rX.toArray
      let vE_true := MLE.eval E_pad rX.toArray
      have hAzEq : MLE.eval Az rX.toArray = vA_true :=
        (MLE.eval_padPow2Zero_self Az rX.toArray shape.paddedCons
          (by rw [hAz_sz]; exact hPaddCons.2.1) (by rw [rX.size_toArray, ← hPaddCons.1])).symm
      have hBzEq : MLE.eval Bz rX.toArray = vB_true :=
        (MLE.eval_padPow2Zero_self Bz rX.toArray shape.paddedCons
          (by rw [hBz_sz]; exact hPaddCons.2.1) (by rw [rX.size_toArray, ← hPaddCons.1])).symm
      have hCzEq : MLE.eval Cz rX.toArray = vC_true :=
        (MLE.eval_padPow2Zero_self Cz rX.toArray shape.paddedCons
          (by rw [hCz_sz]; exact hPaddCons.2.1) (by rw [rX.size_toArray, ← hPaddCons.1])).symm
      have hRInBound :
          Pr{let rIn ← $ᵗ F}[
            (vA, vB, vC) ≠ (vA_true, vB_true, vC_true) ∧
            vA + rIn * vB + rIn * rIn * vC = vA_true + rIn * vB_true + rIn * rIn * vC_true] ≤
          ((2 : Nat) : ℝ≥0∞) / (FieldModel.modulus F : ℝ≥0∞) := by
        by_cases hABC : (vA, vB, vC) = (vA_true, vB_true, vC_true)
        · rw [prEvent_eq_zero_of_forall_not _ _ fun rIn ⟨hne, _⟩ => hne hABC]; exact zero_le
        · let pR : Polynomial F :=
            Polynomial.C (vA - vA_true) + Polynomial.C (vB - vB_true) * Polynomial.X +
              Polynomial.C (vC - vC_true) * Polynomial.X ^ 2
          have hpR0 : pR ≠ 0 := by
            intro hp
            have h0 := congrArg (fun q : Polynomial F => q.coeff 0) hp
            have h1 := congrArg (fun q : Polynomial F => q.coeff 1) hp
            have h2 := congrArg (fun q : Polynomial F => q.coeff 2) hp
            simp only [pR, Polynomial.coeff_add, Polynomial.coeff_C, Polynomial.coeff_C_mul_X,
              Polynomial.coeff_C_mul_X_pow, Polynomial.coeff_zero] at h0 h1 h2
            norm_num at h0 h1 h2
            simp only [sub_eq_zero] at h0 h1 h2
            apply hABC; exact Prod.ext h0 (Prod.ext h1 h2)
          have hpRdeg : pR.natDegree ≤ 2 := by
            dsimp only [pR]
            exact (Polynomial.natDegree_add_le _ _).trans (max_le
              ((Polynomial.natDegree_add_le _ _).trans (max_le (by simp)
                ((Polynomial.natDegree_C_mul_le _ _).trans (by simp))))
              ((Polynomial.natDegree_C_mul_le _ _).trans (by simp)))
          refine (prEvent_mono _ _ _ fun rIn ⟨_, hEq⟩ => ?_).trans
            (prEvent_poly_root_le_div hCard pR hpR0 hpRdeg)
          simp only [pR, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
            Polynomial.eval_X, Polynomial.eval_pow]
          linear_combination hEq
      -- Peel `rIn`
      rw [show (2 + 2 * sY + 1 + 2 * k : Nat) = 2 + (2 * sY + 1 + 2 * k) by omega,
        Nat.cast_add, ENNReal.add_div]
      refine (prEvent_bind_le_prEvent_add ($ᵗ F) (kRIn tau rX)
        (fun rIn => (vA, vB, vC) ≠ (vA_true, vB_true, vC_true) ∧
          vA + rIn * vB + rIn * rIn * vC = vA_true + rIn * vB_true + rIn * rIn * vC_true)
        (fun ok : Bool => ok = true)
        (ε := ((2 * sY + 1 + 2 * k : Nat) : ℝ≥0∞) / (FieldModel.modulus F : ℝ≥0∞))
        fun rIn hrIn => ?_).trans (add_le_add hRInBound le_rfl)
      -- Fixed `rIn` with `¬ bad3 rIn`
      let matComb := MLE.buildBoundMatrixRowComb shape (EqPoly.evals rX.toArray) rIn
      let Z_half := MLE.assembleSplitZ shape W_half u x
      have hMatSz : matComb.size = 2 ^ sY := by
        dsimp only [matComb]
        rw [MLE.buildBoundMatrixRowComb_size, hTwoVars]
      have hZhalfSz : Z_half.size = 2 ^ sY := by
        dsimp only [Z_half, MLE.assembleSplitZ]
        simp only [Array.size_append, MLE.padPow2Zero_size, hW_half_sz, List.size_toArray,
          List.length_singleton]
        rw [max_self, max_eq_right (hx ▸ hPaddVars.2.2.1), ← two_mul, hTwoVars]
      have hClaim2Eq :
          MLE.innerProd matComb Z_half = vA_true + rIn * vB_true + rIn * rIn * vC_true := by
        dsimp only [matComb, Z_half]
        rw [innerProd_buildBoundMatrixRowComb_half shape W.W u x rX.toArray rIn hwf hwSz hx rX.size_toArray,
            hAzEq, hBzEq, hCzEq]
        ring
      let sIn0 := vA + rIn * vB + rIn * rIn * vC
      let fInner : Vector F sY → F := fun rY =>
        (List.finRange sY).foldl
          (fun cl j => (prvInnerPoly tau rX rIn j (fun i => rY[i.val]'(lt_trans i.isLt j.isLt))).eval cl (rY[j.val]'j.isLt)) sIn0
      let bInner : Vector F sY → Bool := fun rY =>
        let vW := prvInnerVW tau rX rIn rY
        let rY0 := rY.toArray.getD 0 0; let r'Y := rY.toArray.extract 1 sY
        let (eA, eB, eC) := MLE.evalSparseABC shape rX.toArray rY.toArray
        let vUX := MLE.evalUX u x r'Y
        fInner rY == (eA + rIn * eB + rIn * rIn * eC) * ((1 - rY0) * vW + rY0 * vUX)
      have hStage2Bound :
          Pr{let rY ← SampleableType.vector F sY}[
            (sIn0 ≠ MLE.innerProd matComb Z_half) ∧
            bInner rY = true ∧
            prvInnerVW tau rX rIn rY = MLE.eval W_half (rY.toArray.extract 1 sY)] ≤
          ((2 * sY : Nat) : ℝ≥0∞) / (FieldModel.modulus F : ℝ≥0∞) := by
        by_cases hSIn0 : sIn0 = MLE.innerProd matComb Z_half
        · rw [prEvent_eq_zero_of_forall_not _ _ fun rY h => h.1 hSIn0]; exact zero_le
        · refine (prEvent_mono _ _ _ fun rY h => h.2).trans ?_
          exact spartan_stage2_inner_bound hCard shape hwf W_half hW_half_sz u x hx rX rIn sIn0
            hSIn0 (prvInnerPoly tau rX rIn) (prvInnerVW tau rX rIn)
      -- Peel `rY`
      rw [show (2 * sY + 1 + 2 * k : Nat) = 2 * sY + (1 + 2 * k) by omega,
        Nat.cast_add, ENNReal.add_div]
      refine (prEvent_bind_le_prEvent_add (SampleableType.vector F sY) (kRY tau rX rIn)
        (fun rY =>
          (sIn0 ≠ MLE.innerProd matComb Z_half) ∧
          bInner rY = true ∧
          prvInnerVW tau rX rIn rY = MLE.eval W_half (rY.toArray.extract 1 sY))
        (fun ok : Bool => ok = true)
        (ε := ((1 + 2 * k : Nat) : ℝ≥0∞) / (FieldModel.modulus F : ℝ≥0∞))
        fun rY hrY => ?_).trans (add_le_add hStage2Bound le_rfl)
      -- Fixed `rY` with `¬ bad4 rY`
      by_cases hOk2 : bInner rY = false
      · dsimp only [kRY, kBeta]
        refine (prEvent_bind_eq_zero_of_forall _ _ _ fun beta =>
          prEvent_bind_eq_zero_of_forall _ _ _ fun rU =>
          prEvent_pure_false_eq_zero ?_).le.trans zero_le
        dsimp only [bInner, fInner, sIn0, vA, vB, vC] at hOk2
        rcases hPE : prvOuterEvals tau rX with ⟨a1, b1, c1, e1⟩
        rw [hPE] at hOk2
        rw [hOk2, Bool.and_false, Bool.false_and]
      · have hOk2T : bInner rY = true := Bool.eq_true_of_not_eq_false hOk2
        let vW := prvInnerVW tau rX rIn rY
        let vW_true := MLE.eval W_half (rY.toArray.extract 1 sY)
        have hWENe : (vW, vE) ≠ (vW_true, vE_true) := by
          intro hPair
          have ⟨hWEq, hEEq⟩ := Prod.mk.inj hPair
          by_cases hSIn0 : sIn0 = MLE.innerProd matComb Z_half
          · have hABC_eq : (vA, vB, vC) = (vA_true, vB_true, vC_true) := by
              by_contra hNe
              exact hrIn ⟨hNe, hSIn0.trans hClaim2Eq⟩
            have hAeq : vA = vA_true := congrArg Prod.fst hABC_eq
            have hBeq : vB = vB_true := congrArg (fun p : F × F × F => p.2.1) hABC_eq
            have hCeq : vC = vC_true := congrArg (fun p : F × F × F => p.2.2) hABC_eq
            exact hOuterNe (Prod.ext hAeq (Prod.ext hBeq (Prod.ext hCeq hEEq)))
          · exact hrY ⟨hSIn0, hOk2T, hWEq⟩
        have hBetaBound :
            Pr{let beta ← $ᵗ F}[vW + beta * vE = vW_true + beta * vE_true] ≤
              ((1 : Nat) : ℝ≥0∞) / (FieldModel.modulus F : ℝ≥0∞) := by
          let pB : Polynomial F := Polynomial.C (vW - vW_true) + Polynomial.C (vE - vE_true) * Polynomial.X
          have hpB0 : pB ≠ 0 := by
            intro hp
            have h0 := congrArg (fun q : Polynomial F => q.coeff 0) hp
            have h1 := congrArg (fun q : Polynomial F => q.coeff 1) hp
            simp only [pB, Polynomial.coeff_add, Polynomial.coeff_C, Polynomial.coeff_C_mul_X,
              Polynomial.coeff_zero] at h0 h1
            norm_num at h0 h1
            simp only [sub_eq_zero] at h0 h1
            exact hWENe (Prod.ext h0 h1)
          have hpBdeg : pB.natDegree ≤ 1 :=
            (Polynomial.natDegree_add_le _ _).trans (max_le (by simp)
              ((Polynomial.natDegree_C_mul_le _ _).trans (by simp)))
          refine (prEvent_mono _ _ _ fun beta hEq => ?_).trans
            (prEvent_poly_root_le_div hCard pB hpB0 hpBdeg)
          simp only [pB, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
            Polynomial.eval_X]
          linear_combination hEq
        -- Peel `beta`
        rw [Nat.cast_add, ENNReal.add_div]
        refine (prEvent_bind_le_prEvent_add ($ᵗ F) (kBeta tau rX rIn rY)
          (fun beta => vW + beta * vE = vW_true + beta * vE_true)
          (fun ok : Bool => ok = true)
          (ε := ((2 * k : Nat) : ℝ≥0∞) / (FieldModel.modulus F : ℝ≥0∞))
          fun beta hBeta => ?_).trans (add_le_add hBetaBound le_rfl)
        -- Fixed `beta` with `vW + beta * vE ≠ vW_true + beta * vE_true`, peel `rU`
        simp only [kBeta, prEvent_norm]
        refine (prEvent_mono _ _ _ fun rU hrU => ?_).trans
          (spartan_stage3_batch_bound hCard shape W hwSz heSz rX rY beta vW vE ?_
            (prvBatchPoly tau rX rIn rY beta))
        · simp only [Bool.and_eq_true] at hrU
          exact hrU.2
        · simpa only [W_half, E_pad, vW_true, vE_true] using hBeta
  · refine (add_le_add hTauBound le_rfl).trans ?_
    rw [← ENNReal.add_div, ← Nat.cast_add]
    exact ENNReal.div_le_div_right (Nat.cast_le.mpr (by dsimp only [sX, sY, k]; omega)) _

/-- **Interactive 3-Stage Split-`Z` Spartan Soundness (`RoundByRound` + `SchwartzZippel`, `I2d`)**:
conditioned on fixed padded commitment openings `(W.W, W.E)` of `(U.commW, U.commE)` (extracted
from Stage 4 via `spartanStage4ScalarExtract`), if `(U, W)` does NOT satisfy
`SatRelaxedAt shape.ipaKeySize shape.ipaKeySize shape ck U W`, then across uniform Spartan IOP
challenges `(outer_tau, rX, inner_r, rY, batch_beta, rU)`, the probability that any adaptive
unbounded prover makes Stages 1–3 accept with `wU = MLE.eval W.W rU ∧ eU = MLE.eval W.E rU` is
bounded by `spartanIOPInteractiveError (FieldModel.modulus F) shape`. -/
theorem spartan_stages123_rbr_schwartzZippel_soundness
    {F Comm Jac CK StdInst RelInst G : Type}
    [FieldModel F] [TranscriptField F] [AddCommGroup G]
    [C : LawfulCommitmentCurve F Comm Jac CK StdInst RelInst G]
    [SampleableType F] [Fintype F]
    (hCard : Fintype.card F = FieldModel.modulus F)
    {ck : CK} (hKey : LawfulCommitmentKey (C := C) ck)
    (shape : R1CSShape F) (hwf : shape.isWellFormed = true)
    (U : RelInst) (hx : (C.rnifsOps.instX U).size = shape.numPub)
    (hck : shape.ipaKeySize ≤ (C.ckGens ck).size)
    (W : RelaxedR1CSWitness F)
    (hwSz : W.W.size = shape.ipaKeySize) (heSz : W.E.size = shape.ipaKeySize)
    (hcw : C.rnifsOps.instCommW U = C.commitBlindedAffine ck W.W W.rW)
    (hce : C.rnifsOps.instCommE U = C.commitBlindedAffine ck W.E W.rE)
    (hNotSat : ¬ CommitmentModel.SatRelaxedAt (C := C) shape.ipaKeySize shape.ipaKeySize shape ck U W)
    (prvOuterPoly : Vector F shape.numRoundsX → (j : Fin shape.numRoundsX) →
      (Fin j.val → F) → UniPolyDeg3 F)
    (prvOuterEvals : Vector F shape.numRoundsX → Vector F shape.numRoundsX → F × F × F × F)
    (prvInnerPoly : Vector F shape.numRoundsX → Vector F shape.numRoundsX → F →
      (j : Fin shape.numRoundsY) → (Fin j.val → F) → UniPolyDeg2 F)
    (prvInnerVW : Vector F shape.numRoundsX → Vector F shape.numRoundsX → F →
      Vector F shape.numRoundsY → F)
    (prvBatchPoly : Vector F shape.numRoundsX → Vector F shape.numRoundsX → F →
      Vector F shape.numRoundsY → F → (j : Fin shape.numRoundsK) → (Fin j.val → F) → UniPolyDeg2 F) :
    Pr{let ok ← do
         let tau ← SampleableType.vector F shape.numRoundsX
         let rX ← SampleableType.vector F shape.numRoundsX
         let rIn ← $ᵗ F
         let rY ← SampleableType.vector F shape.numRoundsY
         let beta ← $ᵗ F
         let rU ← SampleableType.vector F shape.numRoundsK
         let u := C.rnifsOps.instU U; let x := C.rnifsOps.instX U
         let (vA, vB, vC, vE) := prvOuterEvals tau rX
         let eOuter := (List.finRange shape.numRoundsX).foldl
           (fun cl j => (prvOuterPoly tau j (fun i => rX[i.val]'(lt_trans i.isLt j.isLt))).eval cl rX[j.val]) 0
         let ok1 := eOuter == EqPoly.eval tau.toArray rX.toArray * (vA * vB - u * vC - vE)
         let sIn0 := vA + rIn * vB + rIn * rIn * vC
         let eInner := (List.finRange shape.numRoundsY).foldl
           (fun cl j => (prvInnerPoly tau rX rIn j (fun i => rY[i.val]'(lt_trans i.isLt j.isLt))).eval cl rY[j.val]) sIn0
         let vW := prvInnerVW tau rX rIn rY
         let rY0 := rY.toArray.getD 0 0; let r'Y := rY.toArray.extract 1 shape.numRoundsY
         let (eA, eB, eC) := MLE.evalSparseABC shape rX.toArray rY.toArray
         let vUX := MLE.evalUX u x r'Y
         let ok2 := eInner == (eA + rIn * eB + rIn * rIn * eC) * ((1 - rY0) * vW + rY0 * vUX)
         let eBatch := (List.finRange shape.numRoundsK).foldl
           (fun cl j => (prvBatchPoly tau rX rIn rY beta j (fun i => rU[i.val]'(lt_trans i.isLt j.isLt))).eval cl rU[j.val])
           (vW + beta * vE)
         let wU := MLE.eval W.W rU.toArray; let eU := MLE.eval W.E rU.toArray
         let rHatW := MLE.liftPointMSB shape.numRoundsK r'Y
         let rHatE := MLE.liftPointMSB shape.numRoundsK rX.toArray
         let ok3 := eBatch == wU * EqPoly.eval rHatW rU.toArray + beta * eU * EqPoly.eval rHatE rU.toArray
         pure (ok1 && ok2 && ok3)}[ok = true] ≤
      spartanIOPInteractiveError (FieldModel.modulus F) shape := by
  refine (spartan_stages123_sharp_bound hCard hKey shape hwf U hx hck W hwSz heSz hcw hce hNotSat
    prvOuterPoly prvOuterEvals prvInnerPoly prvInnerVW prvBatchPoly).trans ?_
  unfold spartanIOPInteractiveError
  exact ENNReal.div_le_div_right (Nat.cast_le.mpr (by omega)) _

/-- Challenge family `(alpha ∈ F, w ∈ Fˣ, u_0..u_{k-1} ∈ Fˣ, c ∈ F)` for Spartan Stage 4 (`k + 3` rounds). -/
def SpartanStage4ChallengeFamily (F : Type) [FieldModel F] (k : Nat) : Fin (k + 3) → Type :=
  Fin.cons F (IPAChallengeFamily F k)

/-- Branching thresholds `(2, 2, 5, ..., 5, 2)` (`∏ = 8 * 5^k`) for Spartan Stage 4. -/
def spartanStage4Thresholds (k : Nat) : Fin (k + 3) → Nat :=
  Fin.cons 2 (ipaThresholds k)

@[instance_reducible] def finEnumSpartanStage4Challenge (F : Type) [FieldModel F] (k : Nat) :
    (i : Fin (k + 3)) → FinEnum (SpartanStage4ChallengeFamily F k i) :=
  Fin.cons (FieldModel.finEnum F) (finEnumIPAChallenge F k)

theorem nonemptySpartanStage4Challenge (F : Type) [FieldModel F] (k : Nat) :
    (i : Fin (k + 3)) → Nonempty (SpartanStage4ChallengeFamily F k i) :=
  Fin.cons (⟨0⟩ : Nonempty F) (nonemptyIPAChallenge F k)

@[instance_reducible] def sampleableSpartanStage4Challenge (F : Type) [FieldModel F] (k : Nat)
    (i : Fin (k + 3)) : SampleableType (SpartanStage4ChallengeFamily F k i) :=
  @FinEnum.SampleableType _ (finEnumSpartanStage4Challenge F k i)
    (nonemptySpartanStage4Challenge F k i)

/-- **Group-free computable 2-run unsat commitment-collision guard for Spartan (`Finding 7`)**:
if Stage-4 extraction `ext1` yields a witness `W1` that already satisfies
`isSatRelaxedConstraints shape (W1.W.extract 0 numAux) (W1.E.extract 0 numCons) u x`, returns
`some (.inl W1)` immediately; if `ext1 = .inr dlr`, returns `some (.inr dlr)`; otherwise runs
`VCVio.Algorithms.FirstSuccess.run attempt2 budget` to obtain a second independent Stage-4
extraction `W2` and extracts a non-zero Pedersen `DiscreteLogRelation` collision whenever
`(W1.W, W1.rW) ≠ (W2.W, W2.rW)` or `(W1.E, W1.rE) ≠ (W2.E, W2.rE)`! -/
def spartanStage4DoubleCheck {m : Type → Type} [Monad m] {F : Type} [FieldModel F]
    (shape : R1CSShape F) (u : F) (x : Array F) (budget : Nat)
    (ext1 : RelaxedR1CSWitness F ⊕ (Option (Fin shape.ipaKeySize) ⊕ Unit → F))
    (attempt2 : m (Option (RelaxedR1CSWitness F ⊕ (Option (Fin shape.ipaKeySize) ⊕ Unit → F)))) :
    m (Option (RelaxedR1CSWitness F ⊕ (Option (Fin shape.ipaKeySize) ⊕ Unit → F))) :=
  match ext1 with
  | .inr coeffs => pure (some (.inr coeffs))
  | .inl W1 =>
      if isSatRelaxedConstraints shape
          (W1.W.extract 0 shape.numAux) (W1.E.extract 0 shape.numCons) u x then
        pure (some (.inl W1))
      else do
        let res2? ← VCVio.Algorithms.FirstSuccess.run attempt2 budget
        match res2? with
        | none => pure none
        | some (.inr coeffs) => pure (some (.inr coeffs))
        | some (.inl W2) =>
            let n := shape.ipaKeySize
            if (List.finRange n).any (fun i => W1.W.getD i.val 0 != W2.W.getD i.val 0) ||
                W1.rW != W2.rW then
              let d := pedersenOpeningDiff n W1.W W2.W W1.rW W2.rW
              pure (some (.inr fun | .inl idx => d idx | .inr () => 0))
            else if (List.finRange n).any (fun i => W1.E.getD i.val 0 != W2.E.getD i.val 0) ||
                W1.rE != W2.rE then
              let d := pedersenOpeningDiff n W1.E W2.E W1.rE W2.rE
              pure (some (.inr fun | .inl idx => d idx | .inr () => 0))
            else
              pure none

private lemma ennreal_mul_one_sub_pow_le_div {M : Nat} (hM : 1 ≤ M) {s : ℝ≥0∞} (hs : s ≤ 1) :
    s * (1 - s) ^ (M - 1) ≤ ((1 : Nat) : ℝ≥0∞) / (M : ℝ≥0∞) := by
  have h1 : (1 : ℝ≥0∞) = (s + (1 - s)) ^ M := by
    rw [add_tsub_cancel_of_le hs, one_pow]
  have hBin := add_pow s (1 - s) M
  have hMem : 1 ∈ Finset.range (M + 1) := Finset.mem_range.mpr (by omega)
  have hTerm := Finset.single_le_sum (f := fun k => s ^ k * (1 - s) ^ (M - k) * ↑(M.choose k))
    (fun _ _ => zero_le) hMem
  rw [← hBin, ← h1, pow_one, Nat.choose_one_right] at hTerm
  have hMul : (M : ℝ≥0∞) * (s * (1 - s) ^ (M - 1)) ≤ ((1 : Nat) : ℝ≥0∞) := by
    simpa [mul_comm, mul_left_comm, mul_assoc] using hTerm
  exact (ENNReal.le_div_iff_mul_le (Or.inl (by exact_mod_cast (by omega : M ≠ 0)))
    (Or.inl (ENNReal.natCast_ne_top M))).mpr (by simpa [mul_comm] using hMul)

private lemma geomSum_mul_le_one_ennreal {s : ℝ≥0∞} (hs : s ≤ 1) (b : Nat) :
    s * (∑ j ∈ Finset.range b, (1 - s) ^ j) ≤ 1 := by
  induction b with
  | zero => simp
  | succ b ih =>
    rw [Finset.sum_range_succ', pow_zero]
    have hFactor : ∑ j ∈ Finset.range b, (1 - s) ^ (j + 1) =
        (1 - s) * ∑ j ∈ Finset.range b, (1 - s) ^ j := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [pow_succ']
    rw [hFactor, mul_add, mul_one, ← mul_assoc, mul_comm s (1 - s), mul_assoc]
    calc (1 - s) * (s * ∑ j ∈ Finset.range b, (1 - s) ^ j) + s
        ≤ (1 - s) * 1 + s := add_le_add (mul_le_mul_of_nonneg_left ih zero_le) le_rfl
      _ = 1 := by rw [mul_one, tsub_add_cancel_of_le hs]

private lemma lintegral_ite_const_evalDist {α : Type} (mx : ProbComp α) (p : α → Prop)
    [DecidablePred p] (c : ℝ≥0∞) :
    letI : MeasurableSpace α := ⊤
    (∫⁻ x, (if p x then c else 0) ∂𝒟[mx]) = c * Pr{let x ← mx}[p x] := by
  let : MeasurableSpace α := ⊤
  have h1 : Pr{let x ← mx}[p x] = ∫⁻ x, (if p x then (1 : ℝ≥0∞) else 0) ∂𝒟[mx] := by
    have hb : Pr{let x ← mx >>= pure}[p x] =
        ∫⁻ x, Pr{let y ← (pure x : ProbComp α)}[p y] ∂𝒟[mx] :=
      prEvent_bind_eq_lintegral_of_discrete mx pure p
    simpa only [bind_pure, prEvent_pure] using hb
  rw [h1, ← MeasureTheory.lintegral_const_mul _ measurable_from_top]
  refine MeasureTheory.lintegral_congr fun x => ?_
  by_cases hx : p x <;> simp [hx]

private lemma prEvent_none_eq_one_sub_isSome {α : Type} (mx : ProbComp (Option α × Nat)) :
    Pr{let z ← mx}[z.1 = none] = 1 - Pr{let z ← mx}[z.1.isSome] := by
  let : MeasurableSpace (Option α × Nat) := ⊤
  have hAdd : Pr{let z ← mx}[z.1.isSome] + Pr{let z ← mx}[z.1 = none] = 1 := by
    rw [← one_mul Pr{let z ← mx}[z.1.isSome],
      ← lintegral_ite_const_evalDist mx (fun z => z.1.isSome = true) 1,
      ← one_mul Pr{let z ← mx}[z.1 = none],
      ← lintegral_ite_const_evalDist mx (fun z => z.1 = none) 1]
    rw [← MeasureTheory.lintegral_add_left measurable_from_top]
    have hCon :
        (∫⁻ z, ((if z.1.isSome = true then (1 : ℝ≥0∞) else 0) +
          if z.1 = none then 1 else 0) ∂𝒟[mx]) = ∫⁻ _, (1 : ℝ≥0∞) ∂𝒟[mx] :=
      MeasureTheory.lintegral_congr fun z => by cases z.1 <;> simp
    rw [hCon, MeasureTheory.lintegral_const, evalDist_apply_univ_eq_one, mul_one]
  exact ENNReal.eq_sub_of_add_eq (ne_top_of_le_ne_top ENNReal.one_ne_top (prEvent_le_one _))
    (add_comm _ _ |>.trans hAdd)

private lemma firstSuccess_stateT_run_succ {α : Type} (attempt : StateT Nat ProbComp (Option α))
    (b n : Nat) :
    (VCVio.Algorithms.FirstSuccess.run attempt (b + 1)).run n =
      attempt.run n >>= fun z =>
        match z.1 with
        | some v => pure (some v, z.2)
        | none => (VCVio.Algorithms.FirstSuccess.run attempt b).run z.2 := by
  rw [VCVio.Algorithms.FirstSuccess.run, VCVio.Algorithms.FirstSuccess.runWith_succ, StateT.run_bind]
  congr 1; funext z
  cases z.1 <;> rfl

private lemma expectedCalls_firstSuccess_run_stateT {α : Type}
    (attempt : StateT Nat ProbComp (Option α))
    (hShift : ∀ n, attempt.run n = (fun z : Option α × Nat => (z.1, n + z.2)) <$> attempt.run 0)
    (b n : Nat) :
    Rewinding.expectedCalls ((VCVio.Algorithms.FirstSuccess.run attempt b).run n) =
      (n : ℝ≥0∞) +
        (∑ j ∈ Finset.range b, (1 - Pr{let z ← attempt.run 0}[z.1.isSome]) ^ j) *
          Rewinding.expectedCalls (attempt.run 0) := by
  induction b generalizing n with
  | zero =>
    simp [VCVio.Algorithms.FirstSuccess.run, VCVio.Algorithms.FirstSuccess.runWith]
  | succ b ih =>
    let k : Option α × Nat → ProbComp (Option α × Nat) := fun z =>
      match z.1 with
      | some v => pure (some v, n + z.2)
      | none => (VCVio.Algorithms.FirstSuccess.run attempt b).run (n + z.2)
    have hRun : (VCVio.Algorithms.FirstSuccess.run attempt (b + 1)).run n = attempt.run 0 >>= k := by
      rw [firstSuccess_stateT_run_succ, hShift n, bind_map_left]
    rw [hRun]
    let : MeasurableSpace (Option α × Nat) := ⊤
    rw [Rewinding.expectedCalls_bind]
    have hcongr :
        (∫⁻ z, Rewinding.expectedCalls (k z) ∂𝒟[attempt.run 0]) =
        ∫⁻ z, ((n : ℝ≥0∞) + (z.2 : ℝ≥0∞) +
          (if z.1 = none then
            (∑ j ∈ Finset.range b, (1 - Pr{let z' ← attempt.run 0}[z'.1.isSome]) ^ j) *
              Rewinding.expectedCalls (attempt.run 0)
          else 0)) ∂𝒟[attempt.run 0] := by
      refine MeasureTheory.lintegral_congr fun z => ?_
      dsimp only [k]
      cases hz : z.1 with
      | some v => simp [Rewinding.expectedCalls_pure]
      | none =>
        simp only [↓reduceIte]
        rw [ih (n + z.2), Nat.cast_add, add_assoc]
    have hExp : (∫⁻ z : Option α × Nat, (z.2 : ℝ≥0∞) ∂𝒟[attempt.run 0]) =
        Rewinding.expectedCalls (attempt.run 0) := by
      rw [Rewinding.expectedCalls_eq_lintegral_counter, lintegral_evalDist_map_of_discrete]
    rw [hcongr, MeasureTheory.lintegral_add_left measurable_from_top,
      MeasureTheory.lintegral_add_left measurable_from_top,
      MeasureTheory.lintegral_const, evalDist_apply_univ_eq_one, mul_one,
      hExp,
      lintegral_ite_const_evalDist (attempt.run 0) (fun z => z.1 = none),
      prEvent_none_eq_one_sub_isSome]
    have hFactor :
        ∑ j ∈ Finset.range (b + 1), (1 - Pr{let z ← attempt.run 0}[z.1.isSome]) ^ j =
        1 + (1 - Pr{let z ← attempt.run 0}[z.1.isSome]) *
          ∑ j ∈ Finset.range b, (1 - Pr{let z ← attempt.run 0}[z.1.isSome]) ^ j := by
      rw [Finset.sum_range_succ', pow_zero, add_comm]
      congr 1
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [pow_succ']
    rw [hFactor]
    ring

private lemma prEvent_firstSuccess_stateT_none {α : Type}
    (attempt : StateT Nat ProbComp (Option α))
    (hShift : ∀ n, attempt.run n = (fun z : Option α × Nat => (z.1, n + z.2)) <$> attempt.run 0)
    (b n : Nat) :
    Pr{let z ← (VCVio.Algorithms.FirstSuccess.run attempt b).run n}[z.1 = none] =
      (1 - Pr{let z ← attempt.run 0}[z.1.isSome]) ^ b := by
  induction b generalizing n with
  | zero =>
    simp [VCVio.Algorithms.FirstSuccess.run, VCVio.Algorithms.FirstSuccess.runWith]
  | succ b ih =>
    let k : Option α × Nat → ProbComp (Option α × Nat) := fun z =>
      match z.1 with
      | some v => pure (some v, n + z.2)
      | none => (VCVio.Algorithms.FirstSuccess.run attempt b).run (n + z.2)
    have hRun : (VCVio.Algorithms.FirstSuccess.run attempt (b + 1)).run n = attempt.run 0 >>= k := by
      rw [firstSuccess_stateT_run_succ, hShift n, bind_map_left]
    rw [hRun]
    let : MeasurableSpace (Option α × Nat) := ⊤
    rw [prEvent_bind_eq_lintegral_of_discrete]
    have hcongr :
        (∫⁻ z, Pr{let z' ← k z}[z'.1 = none] ∂𝒟[attempt.run 0]) =
        ∫⁻ z, (if z.1 = none then
          (1 - Pr{let z' ← attempt.run 0}[z'.1.isSome]) ^ b else 0) ∂𝒟[attempt.run 0] := by
      refine MeasureTheory.lintegral_congr fun z => ?_
      dsimp only [k]
      cases hz : z.1 with
      | some v => simp
      | none =>
        simp only [↓reduceIte]
        exact ih (n + z.2)
    rw [hcongr, lintegral_ite_const_evalDist (attempt.run 0) (fun z => z.1 = none),
      prEvent_none_eq_one_sub_isSome, pow_succ]

private lemma prEvent_firstSuccess_stateT_some_eq {α : Type}
    (attempt : StateT Nat ProbComp (Option α))
    (hShift : ∀ n, attempt.run n = (fun z : Option α × Nat => (z.1, n + z.2)) <$> attempt.run 0)
    (b n : Nat) (x : α) :
    Pr{let z ← (VCVio.Algorithms.FirstSuccess.run attempt b).run n}[z.1 = some x] =
      Pr{let z ← attempt.run 0}[z.1 = some x] *
        ∑ j ∈ Finset.range b, (1 - Pr{let z ← attempt.run 0}[z.1.isSome]) ^ j := by
  classical
  induction b generalizing n with
  | zero =>
    simp [VCVio.Algorithms.FirstSuccess.run, VCVio.Algorithms.FirstSuccess.runWith]
  | succ b ih =>
    let k : Option α × Nat → ProbComp (Option α × Nat) := fun z =>
      match z.1 with
      | some v => pure (some v, n + z.2)
      | none => (VCVio.Algorithms.FirstSuccess.run attempt b).run (n + z.2)
    have hRun : (VCVio.Algorithms.FirstSuccess.run attempt (b + 1)).run n = attempt.run 0 >>= k := by
      rw [firstSuccess_stateT_run_succ, hShift n, bind_map_left]
    rw [hRun]
    let : MeasurableSpace (Option α × Nat) := ⊤
    rw [prEvent_bind_eq_lintegral_of_discrete]
    have hcongr :
        (∫⁻ z, Pr{let z' ← k z}[z'.1 = some x] ∂𝒟[attempt.run 0]) =
        ∫⁻ z, ((if z.1 = some x then (1 : ℝ≥0∞) else 0) +
          (if z.1 = none then Pr{let z' ← attempt.run 0}[z'.1 = some x] *
            ∑ j ∈ Finset.range b, (1 - Pr{let z' ← attempt.run 0}[z'.1.isSome]) ^ j else 0))
          ∂𝒟[attempt.run 0] := by
      refine MeasureTheory.lintegral_congr fun z => ?_
      dsimp only [k]
      cases hz : z.1 with
      | some v =>
        simp only [prEvent_norm, reduceCtorEq, ↓reduceIte, add_zero]
        by_cases hv : v = x <;> simp [hv]
      | none =>
        simp only [↓reduceIte]
        have hnone : (if (none : Option α) = some x then (1 : ℝ≥0∞) else 0) = 0 := by simp
        rw [hnone, zero_add]
        exact ih (n + z.2)
    rw [hcongr, MeasureTheory.lintegral_add_left measurable_from_top,
      lintegral_ite_const_evalDist (attempt.run 0) (fun z => z.1 = some x), one_mul,
      lintegral_ite_const_evalDist (attempt.run 0) (fun z => z.1 = none),
      prEvent_none_eq_one_sub_isSome]
    have hFactor :
        ∑ j ∈ Finset.range (b + 1), (1 - Pr{let z ← attempt.run 0}[z.1.isSome]) ^ j =
        1 + (1 - Pr{let z ← attempt.run 0}[z.1.isSome]) *
          ∑ j ∈ Finset.range b, (1 - Pr{let z ← attempt.run 0}[z.1.isSome]) ^ j := by
      rw [Finset.sum_range_succ', pow_zero, add_comm]
      congr 1
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [pow_succ']
    rw [hFactor]
    ring

private lemma pedersenOpeningDiff_sound
    {F Comm Jac CK StdInst RelInst G : Type}
    [FieldModel F] [TranscriptField F] [AddCommGroup G]
    [C : LawfulCommitmentCurve F Comm Jac CK StdInst RelInst G]
    {ck : CK} (hKey : LawfulCommitmentKey (C := C) ck) (uIpa : Comm)
    {n : Nat} (hlen : n ≤ (C.ckGens ck).size)
    {v1 v2 : Array F} (hv1 : v1.size = n) (hv2 : v2.size = n) {r1 r2 : F}
    (hComm : C.commitBlindedAffine ck v1 r1 = C.commitBlindedAffine ck v2 r2)
    (hNe : ((List.finRange n).any (fun i => v1.getD i.val 0 != v2.getD i.val 0) || r1 != r2) = true) :
    letI : Module F G := FieldModel.moduleOfOrderDvd hKey.order_dvd
    let d := pedersenOpeningDiff n v1 v2 r1 r2
    let coeffs : Option (Fin n) ⊕ Unit → F := fun | .inl idx => d idx | .inr () => 0
    coeffs ≠ 0 ∧
      DiscreteLogRelation.representationEval
        (ipaBasis (F := F) (G := G) (C := C) ck uIpa n hlen) coeffs = 0 := by
  let _ : Module F G := FieldModel.moduleOfOrderDvd hKey.order_dvd
  let d := pedersenOpeningDiff n v1 v2 r1 r2
  let coeffs : Option (Fin n) ⊕ Unit → F := fun | .inl idx => d idx | .inr () => 0
  refine ⟨?_, ?_⟩
  · intro hc
    simp only [Bool.or_eq_true, List.any_eq_true, List.mem_finRange, bne_iff_ne, ne_eq,
      true_and] at hNe
    rcases hNe with ⟨i, hi⟩ | hr
    · have h0 := congrFun hc (.inl (some i))
      simp only [pedersenOpeningDiff, Pi.zero_apply, sub_eq_zero] at h0
      exact hi h0
    · have h0 := congrFun hc (.inl none)
      simp only [pedersenOpeningDiff, Pi.zero_apply, sub_eq_zero] at h0
      exact hr h0
  · unfold DiscreteLogRelation.representationEval
    rw [Fintype.sum_sum_type, Fintype.sum_option, Fintype.sum_unique (ι := Unit)]
    simp only [zero_smul, add_zero]
    simp only [pedersenOpeningDiff, ipaBasis, pedersenBasis]
    have hSub :
        (r1 - r2) • C.toG (C.ckH ck) +
          ∑ i : Fin n, (v1.getD i.val 0 - v2.getD i.val 0) •
            C.toG ((C.ckGens ck)[i.val]'(lt_of_lt_of_le i.isLt hlen)) =
        (∑ i : Fin n, v1.getD i.val 0 • C.toG ((C.ckGens ck)[i.val]'(lt_of_lt_of_le i.isLt hlen)) +
            r1 • C.toG (C.ckH ck)) -
          (∑ i : Fin n, v2.getD i.val 0 • C.toG ((C.ckGens ck)[i.val]'(lt_of_lt_of_le i.isLt hlen)) +
            r2 • C.toG (C.ckH ck)) := by
      simp only [sub_smul, Finset.sum_sub_distrib]
      abel
    rw [hSub]
    have hc1 := commitBlindedAffine_eq_vectorPedersen hKey hlen v1 hv1 r1
    have hc2 := commitBlindedAffine_eq_vectorPedersen hKey hlen v2 hv2 r2
    unfold VectorPedersen.commitValue DiscreteLogRelation.representationEval at hc1 hc2
    have h1 :
        ∑ i : Fin n, v1.getD i.val 0 • C.toG ((C.ckGens ck)[i.val]'(lt_of_lt_of_le i.isLt hlen)) +
          r1 • C.toG (C.ckH ck) = C.toG (C.commitBlindedAffine ck v1 r1) := by
      rw [hc1]
      congr 1
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [arr_getD_lt v1 i.val (by rw [hv1]; exact i.isLt)]
    have h2 :
        ∑ i : Fin n, v2.getD i.val 0 • C.toG ((C.ckGens ck)[i.val]'(lt_of_lt_of_le i.isLt hlen)) +
          r2 • C.toG (C.ckH ck) = C.toG (C.commitBlindedAffine ck v2 r2) := by
      rw [hc2]
      congr 1
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [arr_getD_lt v2 i.val (by rw [hv2]; exact i.isLt)]
    rw [h1, h2, hComm, sub_self]

private lemma cast_raw_ext_sound
    {F Comm Jac CK StdInst RelInst G : Type}
    [FieldModel F] [TranscriptField F] [AddCommGroup G]
    [C : LawfulCommitmentCurve F Comm Jac CK StdInst RelInst G]
    {ck : CK} (hKey : LawfulCommitmentKey (C := C) ck) (uIpa : Comm)
    {n m : Nat} (hmn : n = m) (hn : n ≤ (C.ckGens ck).size) (hm : m ≤ (C.ckGens ck).size)
    (hpf : (RelaxedR1CSWitness F ⊕ (Option (Fin m) ⊕ Unit → F)) =
      (RelaxedR1CSWitness F ⊕ (Option (Fin n) ⊕ Unit → F)))
    (P_inl : RelaxedR1CSWitness F → Prop)
    (raw : RelaxedR1CSWitness F ⊕ (Option (Fin m) ⊕ Unit → F))
    (hraw : letI : Module F G := FieldModel.moduleOfOrderDvd hKey.order_dvd
      match raw with
      | .inl W => P_inl W
      | .inr coeffs => coeffs ≠ 0 ∧
          DiscreteLogRelation.representationEval
            (ipaBasis (F := F) (G := G) (C := C) ck uIpa m hm) coeffs = 0) :
    letI : Module F G := FieldModel.moduleOfOrderDvd hKey.order_dvd
    match cast hpf raw with
    | .inl W => P_inl W
    | .inr coeffs => coeffs ≠ 0 ∧
        DiscreteLogRelation.representationEval
          (ipaBasis (F := F) (G := G) (C := C) ck uIpa n hn) coeffs = 0 := by
  subst hmn
  simpa using hraw

private lemma mle_innerProd_vecAddScaled {F : Type} [FieldModel F] {n : Nat}
    (a b eq : Array F) (alpha : F)
    (ha : a.size = n) (hb : b.size = n) (heq : eq.size = n) :
    MLE.innerProd (vecAddScaled a b alpha) eq =
      MLE.innerProd a eq + alpha * MLE.innerProd b eq := by
  have hvs : (vecAddScaled a b alpha).size = n := by
    simp [vecAddScaled_size, ha, hb]
  simp only [MLE.innerProd_eq_sum_range, hvs, ha, hb, heq, min_self]
  rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i hi => ?_
  have hin : i < n := Finset.mem_range.mp hi
  rw [arr_getD_lt _ i (by rw [hvs]; exact hin),
    vecAddScaled_getElem,
    arr_getD_lt a i (by rw [ha]; exact hin),
    arr_getD_lt b i (by rw [hb]; exact hin),
    arr_getD_lt eq i (by rw [heq]; exact hin)]
  ring

private lemma extractVec2_innerProd_solve {F : Type} [FieldModel F] {n : Nat}
    {alpha0 alpha1 : F} (h01 : alpha0 ≠ alpha1)
    {v0 v1 eq : Array F} (hv0 : v0.size = n) (hv1 : v1.size = n) (heq : eq.size = n)
    {wU eU : F}
    (h0 : wU + alpha0 * eU = MLE.innerProd v0 eq)
    (h1 : wU + alpha1 * eU = MLE.innerProd v1 eq) :
    wU = MLE.innerProd (extractVec2 n alpha0 alpha1 v0 v1).1 eq ∧
    eU = MLE.innerProd (extractVec2 n alpha0 alpha1 v0 v1).2 eq := by
  let wPad := (extractVec2 n alpha0 alpha1 v0 v1).1
  let ePad := (extractVec2 n alpha0 alpha1 v0 v1).2
  have hwSz : wPad.size = n := extractVec2_fst_size ..
  have heSz : ePad.size = n := extractVec2_snd_size ..
  have hEv0 : MLE.innerProd wPad eq + alpha0 * MLE.innerProd ePad eq = wU + alpha0 * eU := by
    rw [← mle_innerProd_vecAddScaled wPad ePad eq alpha0 hwSz heSz heq,
      extractVec2_eval0 h01 hv0, h0]
  have hEv1 : MLE.innerProd wPad eq + alpha1 * MLE.innerProd ePad eq = wU + alpha1 * eU := by
    rw [← mle_innerProd_vecAddScaled wPad ePad eq alpha1 hwSz heSz heq,
      extractVec2_eval1 h01 hv1, h1]
  have hDiff : (alpha0 - alpha1) * (eU - MLE.innerProd ePad eq) = 0 := by
    linear_combination hEv1 - hEv0
  have heU : eU = MLE.innerProd ePad eq :=
    sub_eq_zero.mp ((mul_eq_zero.mp hDiff).resolve_left (sub_ne_zero.mpr h01))
  have hwU : wU = MLE.innerProd wPad eq := by
    rw [← heU] at hEv0
    linear_combination -hEv0
  exact ⟨hwU, heU⟩

private lemma finEnum_card_cast {α β : Type} (h : β = α) (fe : FinEnum α)
    (hp : FinEnum α = FinEnum β) : @FinEnum.card β (cast hp fe) = @FinEnum.card α fe := by
  subst h; rfl

private lemma finEnumIPAChallenge_card {F : Type} [FieldModel F] (k : Nat) (j : Fin (k + 2)) :
    @FinEnum.card (IPAChallengeFamily F k j) (finEnumIPAChallenge F k j) =
      if j.val == 0 then FieldModel.modulus F - 1
      else if j.val < k + 1 then FieldModel.modulus F - 1
      else FieldModel.modulus F := by
  by_cases h0 : (j.val == 0) = true
  · have hInst : finEnumIPAChallenge F k j =
        cast (by simp [IPAChallengeFamily, h0]) (FieldModel.unitsFinEnum F) := by
      unfold finEnumIPAChallenge; simp [h0]
    simp only [h0, ↓reduceIte]
    rw [hInst, finEnum_card_cast (by simp [IPAChallengeFamily, h0]) (FieldModel.unitsFinEnum F)]
    rfl
  · have h0b : (j.val == 0) = false := Bool.eq_false_iff.mpr h0
    by_cases hk1 : j.val < k + 1
    · have hInst : finEnumIPAChallenge F k j =
          cast (by simp [IPAChallengeFamily, h0, hk1]) (FieldModel.unitsFinEnum F) := by
        unfold finEnumIPAChallenge; simp [h0, hk1]
      simp only [h0b, Bool.false_eq_true, ↓reduceIte, hk1]
      rw [hInst, finEnum_card_cast (by simp [IPAChallengeFamily, h0, hk1]) (FieldModel.unitsFinEnum F)]
      rfl
    · have hInst : finEnumIPAChallenge F k j =
          cast (by simp [IPAChallengeFamily, h0, hk1]) (FieldModel.finEnum F) := by
        unfold finEnumIPAChallenge; simp [h0, hk1]
      simp only [h0b, Bool.false_eq_true, ↓reduceIte, hk1]
      rw [hInst, finEnum_card_cast (by simp [IPAChallengeFamily, h0, hk1]) (FieldModel.finEnum F)]
      rfl

private lemma spartanStage4_thresholds_le_card {F : Type} [FieldModel F]
    (hCard : 5 ≤ FieldModel.modulus F - 1) (k : Nat) :
    letI : FinEnum F := FieldModel.finEnum F
    letI : ∀ i, FinEnum (SpartanStage4ChallengeFamily F k i) := finEnumSpartanStage4Challenge F k
    ∀ i, 1 ≤ spartanStage4Thresholds k i ∧
      spartanStage4Thresholds k i ≤ Fintype.card (SpartanStage4ChallengeFamily F k i) := by
  let _ : FinEnum F := FieldModel.finEnum F
  let _ : ∀ i, FinEnum (SpartanStage4ChallengeFamily F k i) := finEnumSpartanStage4Challenge F k
  intro i
  cases i using Fin.cases with
  | zero =>
    have hc : Fintype.card (SpartanStage4ChallengeFamily F k 0) = FieldModel.modulus F := by
      rw [← @FinEnum.card_eq_fintypeCard _ (finEnumSpartanStage4Challenge F k 0)]; rfl
    rw [hc, spartanStage4Thresholds, Fin.cons_zero]
    omega
  | succ j =>
    rw [spartanStage4Thresholds, Fin.cons_succ,
      ← @FinEnum.card_eq_fintypeCard _ (finEnumSpartanStage4Challenge F k j.succ)]
    change 1 ≤ ipaThresholds k j ∧
      ipaThresholds k j ≤ @FinEnum.card (IPAChallengeFamily F k j) (finEnumIPAChallenge F k j)
    rw [finEnumIPAChallenge_card]
    dsimp only [ipaThresholds]
    split_ifs <;> omega

private lemma spartanStage4_prod_thresholds (k : Nat) :
    (∏ i : Fin (k + 3), (spartanStage4Thresholds k i : ℝ≥0∞)) = 8 * (5 : ℝ≥0∞) ^ k := by
  rw [Fin.prod_univ_succ]
  have h0 : (spartanStage4Thresholds k 0 : ℝ≥0∞) = 2 := rfl
  rw [h0]
  have hTail : (∏ j : Fin (k + 2), (spartanStage4Thresholds k j.succ : ℝ≥0∞)) = 4 * (5 : ℝ≥0∞) ^ k := by
    have hsucc : ∀ j : Fin (k + 2), spartanStage4Thresholds k j.succ = ipaThresholds k j := fun _ => rfl
    simp only [hsucc]
    rw [Fin.prod_univ_succ]
    have h0' : (ipaThresholds k 0 : ℝ≥0∞) = 2 := by simp [ipaThresholds]
    rw [h0', Fin.prod_univ_castSucc]
    have hLast : (ipaThresholds k (Fin.last k).succ : ℝ≥0∞) = 2 := by simp [ipaThresholds]
    rw [hLast]
    have hMid : (∏ j : Fin k, (ipaThresholds k j.castSucc.succ : ℝ≥0∞)) = (5 : ℝ≥0∞) ^ k := by
      have : ∀ j : Fin k, (ipaThresholds k j.castSucc.succ : ℝ≥0∞) = 5 := fun j => by
        simp [ipaThresholds]
      simp [this]
    rw [hMid]
    ring
  rw [hTail]
  ring

private lemma spartanStage4_thresholdError_le {F : Type} [FieldModel F] (k : Nat) :
    letI : FinEnum F := FieldModel.finEnum F
    letI : ∀ i, FinEnum (SpartanStage4ChallengeFamily F k i) := finEnumSpartanStage4Challenge F k
    Rewinding.thresholdError (SpartanStage4ChallengeFamily F k) (spartanStage4Thresholds k) ≤
      ((1 : Nat) : ℝ≥0∞) / (FieldModel.modulus F : ℝ≥0∞) +
        ipaInteractiveError (FieldModel.modulus F) k := by
  let _ : FinEnum F := FieldModel.finEnum F
  let _ : ∀ i, FinEnum (SpartanStage4ChallengeFamily F k i) := finEnumSpartanStage4Challenge F k
  refine (Rewinding.thresholdError_le_sum (SpartanStage4ChallengeFamily F k)
    (spartanStage4Thresholds k)).trans ?_
  rw [Fin.sum_univ_succ]
  have h0 : ((spartanStage4Thresholds k 0 - 1 : Nat) : ℝ≥0∞) /
      (Fintype.card (SpartanStage4ChallengeFamily F k 0) : ℝ≥0∞) =
      ((1 : Nat) : ℝ≥0∞) / (FieldModel.modulus F : ℝ≥0∞) := by
    rw [← @FinEnum.card_eq_fintypeCard _ (finEnumSpartanStage4Challenge F k 0)]
    rfl
  rw [h0]
  refine add_le_add le_rfl ?_
  rw [Fin.sum_univ_succ, Fin.sum_univ_castSucc]
  have h1 : ((spartanStage4Thresholds k (Fin.succ 0) - 1 : Nat) : ℝ≥0∞) /
      (Fintype.card (SpartanStage4ChallengeFamily F k (Fin.succ 0)) : ℝ≥0∞) =
      ((1 : Nat) : ℝ≥0∞) / ((FieldModel.modulus F - 1 : Nat) : ℝ≥0∞) := by
    rw [← @FinEnum.card_eq_fintypeCard _ (finEnumSpartanStage4Challenge F k (Fin.succ 0))]
    change ((ipaThresholds k 0 - 1 : Nat) : ℝ≥0∞) /
      (@FinEnum.card (IPAChallengeFamily F k 0) (finEnumIPAChallenge F k 0) : ℝ≥0∞) = _
    rw [finEnumIPAChallenge_card]
    simp [ipaThresholds]
  have hMid :
      ∑ j : Fin k, ((spartanStage4Thresholds k j.castSucc.succ.succ - 1 : Nat) : ℝ≥0∞) /
        (Fintype.card (SpartanStage4ChallengeFamily F k j.castSucc.succ.succ) : ℝ≥0∞) =
      ((4 * k : Nat) : ℝ≥0∞) / ((FieldModel.modulus F - 1 : Nat) : ℝ≥0∞) := by
    have hTerm : ∀ j : Fin k,
        ((spartanStage4Thresholds k j.castSucc.succ.succ - 1 : Nat) : ℝ≥0∞) /
          (Fintype.card (SpartanStage4ChallengeFamily F k j.castSucc.succ.succ) : ℝ≥0∞) =
        ((4 : Nat) : ℝ≥0∞) / ((FieldModel.modulus F - 1 : Nat) : ℝ≥0∞) := fun j => by
      rw [← @FinEnum.card_eq_fintypeCard _ (finEnumSpartanStage4Challenge F k j.castSucc.succ.succ)]
      change ((ipaThresholds k j.castSucc.succ - 1 : Nat) : ℝ≥0∞) /
        (@FinEnum.card (IPAChallengeFamily F k j.castSucc.succ) (finEnumIPAChallenge F k j.castSucc.succ) : ℝ≥0∞) = _
      rw [finEnumIPAChallenge_card]
      simp [ipaThresholds]
    simp only [hTerm, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    rw [div_eq_mul_inv, div_eq_mul_inv, ← mul_assoc, ← Nat.cast_mul, mul_comm k 4]
  have hLast : ((spartanStage4Thresholds k (Fin.last k).succ.succ - 1 : Nat) : ℝ≥0∞) /
      (Fintype.card (SpartanStage4ChallengeFamily F k (Fin.last k).succ.succ) : ℝ≥0∞) =
      ((1 : Nat) : ℝ≥0∞) / (FieldModel.modulus F : ℝ≥0∞) := by
    rw [← @FinEnum.card_eq_fintypeCard _ (finEnumSpartanStage4Challenge F k (Fin.last k).succ.succ)]
    change ((ipaThresholds k (Fin.last k).succ - 1 : Nat) : ℝ≥0∞) /
      (@FinEnum.card (IPAChallengeFamily F k (Fin.last k).succ) (finEnumIPAChallenge F k (Fin.last k).succ) : ℝ≥0∞) = _
    rw [finEnumIPAChallenge_card]
    simp [ipaThresholds]
  rw [h1, hMid, hLast]
  unfold ipaInteractiveError
  rw [← add_assoc, ← ENNReal.add_div, ← Nat.cast_add, Nat.add_comm 1 (4 * k)]
  simp

private lemma fun_update_cons_succ {n : Nat} {α : Fin (n + 1) → Type}
    (x : α 0) (p : ∀ i : Fin n, α i.succ) (r : Fin n) (v : α r.succ) :
    Function.update (Fin.cons x p) r.succ v = Fin.cons x (Function.update p r v) := by
  funext s
  cases s using Fin.cases with
  | zero => simp [Function.update_of_ne (Fin.succ_ne_zero r).symm]
  | succ s' =>
    by_cases hs : s' = r
    · subst hs; simp
    · simp [Function.update_of_ne (Fin.succ_inj.ne.mpr hs), Function.update_of_ne hs]

private lemma spartanStage4_subTree_isStructured {F : Type} [FieldModel F] (k : Nat)
    (tree : Rewinding.VecTree (SpartanStage4ChallengeFamily F k) (spartanStage4Thresholds k))
    (hStruct : tree.IsStructured (fun _ ch => Function.Injective ch)) (b : Fin 2) :
    ∃ sub : Rewinding.VecTree (IPAChallengeFamily F k) (ipaThresholds k),
      (∀ p, sub.leaf p = fun i : Fin (k + 2) => tree.leaf (Fin.cons b p) i.succ) ∧
      sub.IsStructured (fun _ ch => Function.Injective ch) := by
  let mkPath : (∀ r : Fin (k + 2), Fin (ipaThresholds k r)) →
      (∀ i : Fin (k + 3), Fin (spartanStage4Thresholds k i)) :=
    Fin.cons (α := fun i => Fin (spartanStage4Thresholds k i)) b
  have hmkZero : ∀ p, mkPath p 0 = b := fun _ => rfl
  have hmkSucc : ∀ p (i : Fin (k + 2)), mkPath p i.succ = p i := fun _ _ => rfl
  let sub : Rewinding.VecTree (IPAChallengeFamily F k) (ipaThresholds k) :=
    { leaf := fun p i => tree.leaf (mkPath p) i.succ
      causal := fun p p' r h => by
        apply tree.causal (mkPath p) (mkPath p') r.succ
        intro s hs
        by_cases hs0 : s = 0
        · subst hs0
          rw [hmkZero, hmkZero]
        · obtain ⟨s', rfl⟩ := Fin.eq_succ_of_ne_zero hs0
          rw [hmkSucc, hmkSucc]
          exact h s' (Fin.succ_le_succ_iff.mp hs) }
  refine ⟨sub, fun _ => rfl, fun p r => ?_⟩
  have ht := hStruct (mkPath p) r.succ
  have hUpd : ∀ (j : Fin (spartanStage4Thresholds k r.succ)),
      Function.update (mkPath p) r.succ j = mkPath (Function.update p r j) := fun j => by
    change Function.update (Fin.cons (α := fun i => Fin (spartanStage4Thresholds k i)) b p) r.succ j =
      Fin.cons (α := fun i => Fin (spartanStage4Thresholds k i)) b
        (Function.update (β := fun i => Fin (spartanStage4Thresholds k i.succ)) p r j)
    exact fun_update_cons_succ (α := fun i => Fin (spartanStage4Thresholds k i)) b p r j
  have hEqFun : (fun j : Fin (ipaThresholds k r) =>
      sub.leaf (Function.update p r j) r) =
      (fun j : Fin (spartanStage4Thresholds k r.succ) =>
        tree.leaf (Function.update (mkPath p) r.succ j) r.succ) := by
    funext j
    exact congrArg (fun path => tree.leaf path r.succ) (hUpd j).symm
  unfold Rewinding.VecTree.siblings at ht ⊢
  rw [hEqFun]
  exact ht

private lemma prEvent_add_prEvent_not {α : Type} (mx : ProbComp α) (p : α → Prop)
    [DecidablePred p] :
    Pr{let x ← mx}[p x] + Pr{let x ← mx}[¬ p x] = 1 := by
  let : MeasurableSpace α := ⊤
  rw [← one_mul Pr{let x ← mx}[p x], ← lintegral_ite_const_evalDist mx p 1,
    ← one_mul Pr{let x ← mx}[¬ p x], ← lintegral_ite_const_evalDist mx (fun x => ¬ p x) 1,
    ← MeasureTheory.lintegral_add_left measurable_from_top]
  have hCon : (∫⁻ x, ((if p x then (1 : ℝ≥0∞) else 0) +
      if ¬ p x then 1 else 0) ∂𝒟[mx]) = ∫⁻ _, (1 : ℝ≥0∞) ∂𝒟[mx] :=
    MeasureTheory.lintegral_congr fun x => by by_cases hx : p x <;> simp [hx]
  rw [hCon, MeasureTheory.lintegral_const, evalDist_apply_univ_eq_one, mul_one]

private lemma firstSuccess_stateT_support_some {α : Type}
    (attempt : StateT Nat ProbComp (Option α))
    (hShift : ∀ n, attempt.run n = (fun z : Option α × Nat => (z.1, n + z.2)) <$> attempt.run 0)
    (b n : Nat) (z : Option α × Nat)
    (hz : z ∈ support ((VCVio.Algorithms.FirstSuccess.run attempt b).run n))
    (x : α) (hx : z.1 = some x) :
    ∃ z0 ∈ support (attempt.run 0), z0.1 = some x := by
  induction b generalizing n with
  | zero =>
    simp [VCVio.Algorithms.FirstSuccess.run, VCVio.Algorithms.FirstSuccess.runWith] at hz
    subst hz
    simp at hx
  | succ b ih =>
    rw [firstSuccess_stateT_run_succ, hShift n, bind_map_left] at hz
    simp only [support_bind, Set.mem_iUnion, exists_prop] at hz
    rcases hz with ⟨z0, hz0, hzCont⟩
    cases hz01 : z0.1 with
    | some v =>
      rw [hz01] at hzCont
      simp only [support_pure, Set.mem_singleton_iff] at hzCont
      subst hzCont
      simp only at hx
      exact ⟨z0, hz0, by rw [hz01, hx]⟩
    | none =>
      rw [hz01] at hzCont
      exact ih (n + z0.2) hzCont

private lemma spartan_stage4_tree_soundness
    {F Comm Jac CK StdInst RelInst G : Type}
    [FieldModel F] [TranscriptField F] [AddCommGroup G]
    [C : LawfulCommitmentCurve F Comm Jac CK StdInst RelInst G]
    {ck : CK} (hKey : LawfulCommitmentKey (C := C) ck)
    (uIpa : Comm) (huIpa : C.ipaOps.affineIsOnCurve uIpa = true)
    (shape : R1CSShape F) (hk62 : shape.numRoundsK ≤ 62)
    (hck : shape.ipaKeySize ≤ (C.ckGens ck).size) (hUS : shape.ipaKeySize * 64 < USize.size)
    (hCard : 5 ≤ FieldModel.modulus F - 1)
    (U : RelInst)
    (hcwOn : C.ipaOps.affineIsOnCurve (C.rnifsOps.instCommW U) = true)
    (hceOn : C.ipaOps.affineIsOnCurve (C.rnifsOps.instCommE U) = true)
    (rU : Vector F shape.numRoundsK)
    (wU eU : F)
    (prvLR : F → Fˣ → (j : Fin shape.numRoundsK) → (Fin j.val → Fˣ) → Comm × Comm)
    (prvS : F → Fˣ → (Fin shape.numRoundsK → Fˣ) → Comm)
    (prvResp : F → Fˣ → (Fin shape.numRoundsK → Fˣ) → F → F × F)
    (tree : Rewinding.VecTree (SpartanStage4ChallengeFamily F shape.numRoundsK)
      (spartanStage4Thresholds shape.numRoundsK))
    (hStruct : tree.IsStructured (fun _ ch => Function.Injective ch))
    (hAcc : ∀ path : (i : Fin (shape.numRoundsK + 3)) → Fin (spartanStage4Thresholds shape.numRoundsK i),
      let k := shape.numRoundsK
      let ch4 := tree.leaf path
      let alpha : F := ch4 0
      let chIpa : (i : Fin (k + 2)) → IPAChallengeFamily F k i := fun i => ch4 i.succ
      let w : Fˣ := cast (by simp [IPAChallengeFamily]) (chIpa ⟨0, by omega⟩)
      let uVec : Fin k → Fˣ := fun j =>
        cast (by dsimp [IPAChallengeFamily]; simp [Nat.succ_lt_succ j.isLt]) (chIpa ⟨j.val + 1, by omega⟩)
      let c : F := cast (by dsimp [IPAChallengeFamily]; simp) (chIpa ⟨k + 1, by omega⟩)
      let ls := Array.ofFn fun j : Fin k => (prvLR alpha w j (fun i => uVec ⟨i.val, lt_trans i.isLt j.isLt⟩)).1
      let rs := Array.ofFn fun j : Fin k => (prvLR alpha w j (fun i => uVec ⟨i.val, lt_trans i.isLt j.isLt⟩)).2
      let rS := prvS alpha w uVec
      let (z1, z2) := prvResp alpha w uVec c
      let cComb := SpartanCore.combineCommitments C.ipaOps (C.rnifsOps.instCommW U) (C.rnifsOps.instCommE U) alpha
      ipaAcceptsAtChallenges C.ipaOps uIpa (C.ckH ck) cComb (C.commitChecked ck)
        rU.toArray (wU + alpha * eU) ls rs w.val (Array.ofFn fun j => (uVec j).val) rS c z1 z2 = true) :
    letI : Module F G := FieldModel.moduleOfOrderDvd hKey.order_dvd
    let k := shape.numRoundsK
    let toFIpa : (i : Fin (k + 2)) → IPAChallengeFamily F k i → F := fun i x =>
      if h0 : i.val == 0 then (cast (by simp [IPAChallengeFamily, h0]) x : Fˣ).val
      else if hk1 : i.val < k + 1 then (cast (by simp [IPAChallengeFamily, h0, hk1]) x : Fˣ).val
      else cast (by simp [IPAChallengeFamily, h0, hk1]) x
    let pRoot (b : Fin 2) : (i : Fin (k + 3)) → Fin (spartanStage4Thresholds k i) :=
      Fin.cons (α := fun i => Fin (spartanStage4Thresholds k i)) b
        (fun i => (⟨0, by simp only [spartanStage4Thresholds, Fin.cons_succ, ipaThresholds]; split_ifs <;> omega⟩ :
          Fin (spartanStage4Thresholds k i.succ)))
    let alpha0 : F := tree.leaf (pRoot 0) 0
    let alpha1 : F := tree.leaf (pRoot 1) 0
    let ipaExt (b : Fin 2) :=
      ipaScalarTreeExtract k rU.toArray (wU + (if b == 0 then alpha0 else alpha1) * eU)
        (fun p i => toFIpa i (tree.leaf (Fin.cons b p) i.succ))
        (fun p =>
          let ch4 := tree.leaf (Fin.cons b p)
          let chIpa : (i : Fin (k + 2)) → IPAChallengeFamily F k i := fun i => ch4 i.succ
          let w : Fˣ := cast (by simp [IPAChallengeFamily]) (chIpa ⟨0, by omega⟩)
          let uVec : Fin k → Fˣ := fun j =>
            cast (by dsimp [IPAChallengeFamily]; simp [Nat.succ_lt_succ j.isLt]) (chIpa ⟨j.val + 1, by omega⟩)
          let c : F := cast (by dsimp [IPAChallengeFamily]; simp) (chIpa ⟨k + 1, by omega⟩)
          prvResp (ch4 0) w uVec c)
    let raw := spartanStage4ScalarExtract k alpha0 alpha1 (ipaExt 0) (ipaExt 1)
    match (cast (by rw [shape.ipaKeySize_eq_pow2.1]) raw :
        RelaxedR1CSWitness F ⊕ (Option (Fin shape.ipaKeySize) ⊕ Unit → F)) with
    | .inl W =>
        W.W.size = shape.ipaKeySize ∧ W.E.size = shape.ipaKeySize ∧
        C.rnifsOps.instCommW U = C.commitBlindedAffine ck W.W W.rW ∧
        C.rnifsOps.instCommE U = C.commitBlindedAffine ck W.E W.rE ∧
        wU = MLE.eval W.W rU.toArray ∧ eU = MLE.eval W.E rU.toArray
    | .inr coeffs =>
        coeffs ≠ 0 ∧
        DiscreteLogRelation.representationEval
          (ipaBasis (F := F) (G := G) (C := C) ck uIpa shape.ipaKeySize hck) coeffs = 0 := by
  let _ : Module F G := FieldModel.moduleOfOrderDvd hKey.order_dvd
  intro k toFIpa pRoot alpha0 alpha1 ipaExt raw
  have hkPow := R1CSShape.ipaKeySize_eq_pow2 shape
  have hck2k : 2 ^ k ≤ (C.ckGens ck).size := by rw [← hkPow.1]; exact hck
  have hUS2k : 2 ^ k * 64 < USize.size := by rw [← hkPow.1]; exact hUS
  have hkPos : 1 ≤ k := hkPow.2.2.2.2.2.2
  have hrUSz : rU.toArray.size = k := rU.size_toArray
  have hSib0 : tree.siblings (pRoot 0) 0 (0 : Fin 2) = alpha0 := by
    unfold Rewinding.VecTree.siblings
    have hEq : Function.update (pRoot 0) 0 (0 : Fin 2) = pRoot 0 := by
      funext i
      dsimp only [Function.update]
      split_ifs with hi
      · subst hi; rfl
      · rfl
    exact congrArg (fun path => tree.leaf path 0) hEq
  have hSib1 : tree.siblings (pRoot 0) 0 (1 : Fin 2) = alpha1 := by
    unfold Rewinding.VecTree.siblings
    have hEq : Function.update (pRoot 0) 0 (1 : Fin 2) = pRoot 1 := by
      funext i
      dsimp only [Function.update]
      split_ifs with hi
      · subst hi; rfl
      · obtain ⟨j, rfl⟩ := Fin.eq_succ_of_ne_zero hi
        rfl
    exact congrArg (fun path => tree.leaf path 0) hEq
  have hAlphaNe : alpha0 ≠ alpha1 := by
    intro hEq
    have hInj := hStruct (pRoot 0) 0 (a₁ := (0 : Fin 2)) (a₂ := (1 : Fin 2))
      (by dsimp only [spartanStage4Thresholds] at *; rw [hSib0, hSib1]; exact hEq)
    exact Fin.zero_ne_one hInj
  let alphaB : Fin 2 → F := fun b => if b == 0 then alpha0 else alpha1
  have hLeaf0 : ∀ (b : Fin 2) (p : (i : Fin (k + 2)) → Fin (ipaThresholds k i)),
      tree.leaf (Fin.cons b p) 0 = alphaB b := fun b p => by
    have hcausal : tree.leaf (Fin.cons b p) 0 = tree.leaf (pRoot b) 0 := by
      apply tree.causal (Fin.cons b p) (pRoot b) 0
      intro s hs
      have hs0 : s = 0 := Fin.le_zero_iff.mp hs
      subst hs0
      fin_cases b <;> rfl
    rw [hcausal]
    fin_cases b <;> rfl
  let cComb : Fin 2 → Comm := fun b =>
    SpartanCore.combineCommitments C.ipaOps (C.rnifsOps.instCommW U) (C.rnifsOps.instCommE U) (alphaB b)
  have hcCombSpec : ∀ b : Fin 2,
      C.ipaOps.affineIsOnCurve (cComb b) = true ∧
      C.toG (cComb b) = C.toG (C.rnifsOps.instCommW U) + (FieldModel.toNat (alphaB b)) • C.toG (C.rnifsOps.instCommE U) :=
    fun b => CommitmentModel.combineCommitments_spec
      (C.rnifsOps.instCommW U) (C.rnifsOps.instCommE U) (alphaB b) hcwOn hceOn
  have hBranch : ∀ b : Fin 2,
      match ipaExt b with
      | .inl (a, rA) =>
          a.size = 2 ^ k ∧ cComb b = C.commitBlindedAffine ck a rA ∧
          wU + alphaB b * eU = MLE.innerProd a (EqPoly.evals rU.toArray)
      | .inr coeffs =>
          coeffs ≠ 0 ∧
          DiscreteLogRelation.representationEval (ipaBasis (F := F) (G := G) (C := C) ck uIpa (2 ^ k) hck2k) coeffs = 0 := by
    intro b
    obtain ⟨sub, hSubLeaf, hSubStruct⟩ := spartanStage4_subTree_isStructured k tree hStruct b
    have hIpa := ipa_threshold_tree_soundness hKey uIpa (cComb b) huIpa rU.toArray k hrUSz hkPos hk62
      hck2k hUS2k hCard (wU + alphaB b * eU)
      (prvLR (alphaB b)) (prvS (alphaB b)) (prvResp (alphaB b)) sub hSubStruct
      (fun p => by
        have hp := hAcc (Fin.cons b p)
        dsimp only at hp ⊢
        rw [hLeaf0 b p] at hp
        simpa only [hSubLeaf p] using hp)
    dsimp only at hIpa
    have hEqIpa : ipaExt b = ipaScalarTreeExtract k rU.toArray (wU + alphaB b * eU)
        (fun p i => toFIpa i (sub.leaf p i))
        (fun p =>
          let ch := sub.leaf p
          let w : Fˣ := cast (by simp [IPAChallengeFamily]) (ch ⟨0, by omega⟩)
          let uVec : Fin k → Fˣ := fun j =>
            cast (by dsimp [IPAChallengeFamily]; simp [Nat.succ_lt_succ j.isLt]) (ch ⟨j.val + 1, by omega⟩)
          let c : F := cast (by dsimp [IPAChallengeFamily]; simp) (ch ⟨k + 1, by omega⟩)
          prvResp (alphaB b) w uVec c) := by
      dsimp only [ipaExt]
      congr 1
      · funext p i; rw [hSubLeaf p]
      · funext p; rw [hSubLeaf p, hLeaf0 b p]
    rw [hEqIpa]
    exact hIpa
  have hRaw :
      match raw with
      | .inl W =>
          W.W.size = shape.ipaKeySize ∧ W.E.size = shape.ipaKeySize ∧
          C.rnifsOps.instCommW U = C.commitBlindedAffine ck W.W W.rW ∧
          C.rnifsOps.instCommE U = C.commitBlindedAffine ck W.E W.rE ∧
          wU = MLE.eval W.W rU.toArray ∧ eU = MLE.eval W.E rU.toArray
      | .inr coeffs =>
          coeffs ≠ 0 ∧
          DiscreteLogRelation.representationEval
            (ipaBasis (F := F) (G := G) (C := C) ck uIpa (2 ^ k) hck2k) coeffs = 0 := by
    dsimp only [raw, spartanStage4ScalarExtract]
    cases h0 : ipaExt 0 with
    | inr coeffs0 =>
      have hb0 := hBranch 0
      rw [h0] at hb0
      exact hb0
    | inl p0 =>
      rcases p0 with ⟨v0, r0⟩
      cases h1 : ipaExt 1 with
      | inr coeffs1 =>
        have hb1 := hBranch 1
        rw [h1] at hb1
        exact hb1
      | inl p1 =>
        rcases p1 with ⟨v1, r1⟩
        dsimp only
        have hb0 := hBranch 0; rw [h0] at hb0
        have hb1 := hBranch 1; rw [h1] at hb1
        rcases hb0 with ⟨hv0, hc0, hev0⟩
        rcases hb1 with ⟨hv1, hc1, hev1⟩
        have h10 : ((1 : Fin 2) == 0) = false := by decide
        dsimp only [alphaB] at hc0 hev0 hc1 hev1
        simp only [beq_self_eq_true, ↓reduceIte] at hc0 hev0
        simp only [h10, Bool.false_eq_true, ↓reduceIte] at hc1 hev1
        let wPad := (extractVec2 (2 ^ k) alpha0 alpha1 v0 v1).1
        let ePad := (extractVec2 (2 ^ k) alpha0 alpha1 v0 v1).2
        let rW := (vdm2Coeff alpha0 alpha1 r0 r1).1
        let rE := (vdm2Coeff alpha0 alpha1 r0 r1).2
        have hwSz2k : wPad.size = 2 ^ k := extractVec2_fst_size ..
        have heSz2k : ePad.size = 2 ^ k := extractVec2_snd_size ..
        have hG0 : C.toG (C.rnifsOps.instCommW U) + (FieldModel.toNat alpha0) • C.toG (C.rnifsOps.instCommE U) =
            (∑ i ∈ Finset.range (2 ^ k),
              (FieldModel.toNat (v0.getD i 0)) • C.toG ((C.ckGens ck).getD i C.ipaOps.affineInf)) +
            (FieldModel.toNat r0) • C.toG (C.ckH ck) := by
          have hct0 := (hcCombSpec 0).2
          dsimp only [alphaB] at hct0
          simp only [beq_self_eq_true, ↓reduceIte] at hct0
          rw [← hct0, hc0, hKey.commitBlindedAffine_toG v0 r0 (hv0 ▸ hck2k), hv0]
        have hG1 : C.toG (C.rnifsOps.instCommW U) + (FieldModel.toNat alpha1) • C.toG (C.rnifsOps.instCommE U) =
            (∑ i ∈ Finset.range (2 ^ k),
              (FieldModel.toNat (v1.getD i 0)) • C.toG ((C.ckGens ck).getD i C.ipaOps.affineInf)) +
            (FieldModel.toNat r1) • C.toG (C.ckH ck) := by
          have hct1 := (hcCombSpec 1).2
          dsimp only [alphaB] at hct1
          simp only [h10, Bool.false_eq_true, ↓reduceIte] at hct1
          rw [← hct1, hc1, hKey.commitBlindedAffine_toG v1 r1 (hv1 ▸ hck2k), hv1]
        obtain ⟨hGW, hGE⟩ := pedersen_extract_two_challenges_rnifs hKey.order_dvd
          (fun i => C.toG ((C.ckGens ck).getD i C.ipaOps.affineInf)) (C.toG (C.ckH ck))
          (C.toG (C.rnifsOps.instCommW U)) (C.toG (C.rnifsOps.instCommE U))
          hAlphaNe hv0 hv1 hG0 hG1
        have hcwEq : C.rnifsOps.instCommW U = C.commitBlindedAffine ck wPad rW := by
          refine C.toG_injective hcwOn (hKey.commitBlindedAffine_isOnCurve wPad rW (hwSz2k ▸ hck2k)) ?_
          rw [hGW, hKey.commitBlindedAffine_toG wPad rW (hwSz2k ▸ hck2k), hwSz2k]
        have hceEq : C.rnifsOps.instCommE U = C.commitBlindedAffine ck ePad rE := by
          refine C.toG_injective hceOn (hKey.commitBlindedAffine_isOnCurve ePad rE (heSz2k ▸ hck2k)) ?_
          rw [hGE, hKey.commitBlindedAffine_toG ePad rE (heSz2k ▸ hck2k), heSz2k]
        have hEqSz : (EqPoly.evals rU.toArray).size = 2 ^ k := by
          rw [EqPoly.evals_size, hrUSz]
        obtain ⟨hwU, heU⟩ := extractVec2_innerProd_solve hAlphaNe hv0 hv1 hEqSz hev0 hev1
        rw [← MLE.eval_eq_dot_evals wPad rU.toArray (by rw [hwSz2k, hrUSz])] at hwU
        rw [← MLE.eval_eq_dot_evals ePad rU.toArray (by rw [heSz2k, hrUSz])] at heU
        exact ⟨by rw [hkPow.1]; exact hwSz2k, by rw [hkPow.1]; exact heSz2k, hcwEq, hceEq, hwU, heU⟩
  have hPf : (RelaxedR1CSWitness F ⊕ (Option (Fin (2 ^ k)) ⊕ Unit → F)) =
      (RelaxedR1CSWitness F ⊕ (Option (Fin shape.ipaKeySize) ⊕ Unit → F)) := by
    rw [hkPow.1]
  have hRes := cast_raw_ext_sound hKey uIpa (m := 2 ^ k) hkPow.1 hck hck2k hPf
    (fun W => W.W.size = shape.ipaKeySize ∧ W.E.size = shape.ipaKeySize ∧
      C.rnifsOps.instCommW U = C.commitBlindedAffine ck W.W W.rW ∧
      C.rnifsOps.instCommE U = C.commitBlindedAffine ck W.E W.rE ∧
      wU = MLE.eval W.W rU.toArray ∧ eU = MLE.eval W.E rU.toArray) raw (by convert hRaw; cases raw <;> rfl)
  cases hC : (cast (by rw [shape.ipaKeySize_eq_pow2.1]) raw :
      RelaxedR1CSWitness F ⊕ (Option (Fin shape.ipaKeySize) ⊕ Unit → F)) with
  | inl W =>
    have hEqC : cast hPf raw = .inl W := by simpa only using hC
    simpa only [hEqC] using hRes
  | inr coeffs =>
    have hEqC : cast hPf raw = .inr coeffs := by simpa only using hC
    simpa only [hEqC] using hRes

private lemma stateT_lift_run_bind {m : Type → Type} [Monad m] [LawfulMonad m]
    {σ α β : Type} (mx : m α) (k : α → StateT σ m β) (s : σ) :
    (StateT.lift mx >>= k).run s = mx >>= fun a => (k a).run s := by
  simp [StateT.run_bind, StateT.run_lift, bind_map_left]

private lemma stateT_modify_run_bind {m : Type → Type} [Monad m] [LawfulMonad m]
    {σ β : Type} (f : σ → σ) (k : Unit → StateT σ m β) (s : σ) :
    (modify f >>= k).run s = (k ()).run (f s) := by
  rw [StateT.run_bind]
  exact pure_bind ((), f s) (fun p => (k p.1).run p.2)

private lemma expectedCalls_bind_le_const {α β : Type} (ma : ProbComp α) (f : α → ProbComp (β × Nat))
    {c : ℝ≥0∞} (hf : ∀ a, Rewinding.expectedCalls (f a) ≤ c) :
    Rewinding.expectedCalls (ma >>= f) ≤ c := by
  let : MeasurableSpace α := ⊤
  rw [Rewinding.expectedCalls_bind]
  calc
    (∫⁻ a, Rewinding.expectedCalls (f a) ∂𝒟[ma]) ≤ ∫⁻ _a, c ∂𝒟[ma] :=
      MeasureTheory.lintegral_mono hf
    _ = c * 𝒟[ma] Set.univ := MeasureTheory.lintegral_const c
    _ = c := by rw [evalDist_apply_univ_eq_one, mul_one]

private lemma prEvent_bind_le_add_prEvent_of_forall {α β γ : Type} (ma : ProbComp α)
    (f : α → ProbComp β) (g : α → ProbComp γ) (pf : β → Prop) (pg : γ → Prop)
    {ε : ℝ≥0∞} (h : ∀ a, Pr{let b ← f a}[pf b] ≤ ε + Pr{let c ← g a}[pg c]) :
    Pr{let b ← (ma >>= f)}[pf b] ≤ ε + Pr{let c ← (ma >>= g)}[pg c] := by
  let : MeasurableSpace α := ⊤
  rw [prEvent_bind_eq_lintegral_of_discrete, prEvent_bind_eq_lintegral_of_discrete]
  calc
    (∫⁻ a, Pr{let b ← f a}[pf b] ∂𝒟[ma]) ≤ ∫⁻ a, (ε + Pr{let c ← g a}[pg c]) ∂𝒟[ma] :=
      MeasureTheory.lintegral_mono h
    _ = (∫⁻ _a, ε ∂𝒟[ma]) + ∫⁻ a, Pr{let c ← g a}[pg c] ∂𝒟[ma] :=
      MeasureTheory.lintegral_add_left measurable_const _
    _ = ε + ∫⁻ a, Pr{let c ← g a}[pg c] ∂𝒟[ma] := by
      rw [MeasureTheory.lintegral_const, evalDist_apply_univ_eq_one, mul_one]

private lemma prEvent_bind_eq_zero_of_support {α β : Type} (ma : ProbComp α) (f : α → ProbComp β)
    (q : β → Prop) (h : ∀ a ∈ support ma, Pr{let b ← f a}[q b] = 0) :
    Pr{let b ← (ma >>= f)}[q b] = 0 := by
  let : MeasurableSpace α := ⊤
  rw [prEvent_bind_eq_lintegral_of_discrete]
  have hAE : ∀ᵐ a ∂𝒟[ma], Pr{let b ← f a}[q b] = 0 :=
    evalDist.ae_of_forall_mem_support ma _ MeasurableSet.of_discrete h
  rw [MeasureTheory.lintegral_congr_ae hAE]
  simp

private def SpartanDoubleCheckOutGood
    {F Comm Jac CK StdInst RelInst G : Type}
    [FieldModel F] [TranscriptField F] [AddCommGroup G]
    [C : LawfulCommitmentCurve F Comm Jac CK StdInst RelInst G]
    {ck : CK} (hKey : LawfulCommitmentKey (C := C) ck)
    (uIpa : Comm) (shape : R1CSShape F)
    (hck : shape.ipaKeySize ≤ (C.ckGens ck).size) (U : RelInst) :
    RelaxedR1CSWitness F ⊕ (Option (Fin shape.ipaKeySize) ⊕ Unit → F) → Prop
  | .inl W => CommitmentModel.SatRelaxedAt (C := C) shape.ipaKeySize shape.ipaKeySize shape ck U W
  | .inr coeffs =>
      letI : Module F G := FieldModel.moduleOfOrderDvd hKey.order_dvd
      coeffs ≠ 0 ∧
      DiscreteLogRelation.representationEval
        (ipaBasis (F := F) (G := G) (C := C) ck uIpa shape.ipaKeySize hck) coeffs = 0

private def SpartanDoubleCheckGood
    {F Comm Jac CK StdInst RelInst G : Type}
    [FieldModel F] [TranscriptField F] [AddCommGroup G]
    [C : LawfulCommitmentCurve F Comm Jac CK StdInst RelInst G]
    {ck : CK} (hKey : LawfulCommitmentKey (C := C) ck)
    (uIpa : Comm) (shape : R1CSShape F)
    (hck : shape.ipaKeySize ≤ (C.ckGens ck).size) (U : RelInst) :
    Option (RelaxedR1CSWitness F ⊕ (Option (Fin shape.ipaKeySize) ⊕ Unit → F)) → Prop
  | none => False
  | some out => SpartanDoubleCheckOutGood hKey uIpa shape hck U out

private def spartanDoubleCheckMapPost {F : Type} [FieldModel F] (shape : R1CSShape F)
    (W1 : RelaxedR1CSWitness F)
    (res2? : Option (RelaxedR1CSWitness F ⊕ (Option (Fin shape.ipaKeySize) ⊕ Unit → F))) :
    Option (RelaxedR1CSWitness F ⊕ (Option (Fin shape.ipaKeySize) ⊕ Unit → F)) :=
  match res2? with
  | none => none
  | some (.inr coeffs) => some (.inr coeffs)
  | some (.inl W2) =>
      let n := shape.ipaKeySize
      if (List.finRange n).any (fun i => W1.W.getD i.val 0 != W2.W.getD i.val 0) || W1.rW != W2.rW then
        let d := pedersenOpeningDiff n W1.W W2.W W1.rW W2.rW
        some (.inr fun | .inl idx => d idx | .inr () => 0)
      else if (List.finRange n).any (fun i => W1.E.getD i.val 0 != W2.E.getD i.val 0) || W1.rE != W2.rE then
        let d := pedersenOpeningDiff n W1.E W2.E W1.rE W2.rE
        some (.inr fun | .inl idx => d idx | .inr () => 0)
      else
        none

private lemma spartanDoubleCheck_run_eq {F : Type} [FieldModel F] (shape : R1CSShape F)
    (u : F) (x : Array F) (budget : Nat)
    (sample : StateT Nat ProbComp
      (Option (RelaxedR1CSWitness F ⊕ (Option (Fin shape.ipaKeySize) ⊕ Unit → F))))
    (W1 : RelaxedR1CSWitness F) (n : Nat)
    (hUnsat : isSatRelaxedConstraints shape
      (W1.W.extract 0 shape.numAux) (W1.E.extract 0 shape.numCons) u x = false) :
    (spartanStage4DoubleCheck shape u x budget (.inl W1) sample).run n =
      (fun p : Option (RelaxedR1CSWitness F ⊕ (Option (Fin shape.ipaKeySize) ⊕ Unit → F)) × Nat =>
        (spartanDoubleCheckMapPost shape W1 p.1, p.2)) <$>
        (VCVio.Algorithms.FirstSuccess.run sample budget).run n := by
  unfold spartanStage4DoubleCheck
  dsimp only
  rw [hUnsat]
  simp only [Bool.false_eq_true, ↓reduceIte]
  rw [StateT.run_bind, ← bind_pure_comp (m := ProbComp)
    (fun p : Option (RelaxedR1CSWitness F ⊕ (Option (Fin shape.ipaKeySize) ⊕ Unit → F)) × Nat =>
      (spartanDoubleCheckMapPost shape W1 p.1, p.2))
    ((VCVio.Algorithms.FirstSuccess.run sample budget).run n)]
  congr 1; funext p
  cases hp1 : p.1 with
  | none => rfl
  | some ext2 =>
    cases ext2 with
    | inr coeffs => rfl
    | inl W2 =>
      dsimp only [spartanDoubleCheckMapPost]
      by_cases h1 : (((List.finRange shape.ipaKeySize).any fun i =>
          W1.W.getD i.val 0 != W2.W.getD i.val 0) || W1.rW != W2.rW) = true
      · simp only [h1, ↓reduceIte]; rfl
      · simp only [h1, Bool.false_eq_true, ↓reduceIte]
        by_cases h2 : (((List.finRange shape.ipaKeySize).any fun i =>
            W1.E.getD i.val 0 != W2.E.getD i.val 0) || W1.rE != W2.rE) = true
        · simp only [h2, ↓reduceIte]; rfl
        · simp only [h2, Bool.false_eq_true, ↓reduceIte]; rfl

private lemma spartanDoubleCheck_expectedCalls_le {F : Type} [FieldModel F]
    (shape : R1CSShape F) (u : F) (x : Array F) (budget : Nat)
    (sample : StateT Nat ProbComp
      (Option (RelaxedR1CSWitness F ⊕ (Option (Fin shape.ipaKeySize) ⊕ Unit → F))))
    (hShift : ∀ n, sample.run n =
      (fun z : Option (RelaxedR1CSWitness F ⊕ (Option (Fin shape.ipaKeySize) ⊕ Unit → F)) × Nat =>
        (z.1, n + z.2)) <$> sample.run 0) :
    Rewinding.expectedCalls
      ((do
        let ext1? ← sample
        match ext1? with
        | none => pure none
        | some ext1 => spartanStage4DoubleCheck shape u x budget ext1 sample).run 0) ≤
      2 * Rewinding.expectedCalls (sample.run 0) := by
  classical
  let s := Pr{let z ← sample.run 0}[z.1.isSome]
  let E := Rewinding.expectedCalls (sample.run 0)
  let geom := ∑ j ∈ Finset.range budget, (1 - s) ^ j
  rw [StateT.run_bind]
  let : MeasurableSpace (Option (RelaxedR1CSWitness F ⊕ (Option (Fin shape.ipaKeySize) ⊕ Unit → F)) × Nat) := ⊤
  rw [Rewinding.expectedCalls_bind]
  have hPoint : ∀ z : Option (RelaxedR1CSWitness F ⊕ (Option (Fin shape.ipaKeySize) ⊕ Unit → F)) × Nat,
      Rewinding.expectedCalls ((match z.1 with
        | none => pure none
        | some ext1 => spartanStage4DoubleCheck shape u x budget ext1 sample).run z.2) ≤
        (z.2 : ℝ≥0∞) + if z.1.isSome then geom * E else 0 := by
    intro z
    cases hz : z.1 with
    | none => simp [Rewinding.expectedCalls_pure]
    | some ext1 =>
      simp only [Option.isSome_some, ↓reduceIte]
      cases ext1 with
      | inr coeffs =>
        unfold spartanStage4DoubleCheck
        simp [Rewinding.expectedCalls_pure]
      | inl W1 =>
        by_cases hSat : isSatRelaxedConstraints shape
            (W1.W.extract 0 shape.numAux) (W1.E.extract 0 shape.numCons) u x = true
        · unfold spartanStage4DoubleCheck
          simp [hSat, Rewinding.expectedCalls_pure]
        · have hUnsat : isSatRelaxedConstraints shape
              (W1.W.extract 0 shape.numAux) (W1.E.extract 0 shape.numCons) u x = false :=
            Bool.eq_false_iff.mpr hSat
          rw [spartanDoubleCheck_run_eq shape u x budget sample W1 z.2 hUnsat,
            Rewinding.expectedCalls_map_output,
            expectedCalls_firstSuccess_run_stateT sample hShift]
  have hExp0 : (∫⁻ z : Option (RelaxedR1CSWitness F ⊕ (Option (Fin shape.ipaKeySize) ⊕ Unit → F)) × Nat,
      (z.2 : ℝ≥0∞) ∂𝒟[sample.run 0]) = E := by
    dsimp only [E]
    rw [Rewinding.expectedCalls_eq_lintegral_counter, lintegral_evalDist_map_of_discrete]
  refine (MeasureTheory.lintegral_mono hPoint).trans ?_
  calc
    (∫⁻ z, ((z.2 : ℝ≥0∞) + if z.1.isSome then geom * E else 0) ∂𝒟[sample.run 0]) =
      E + (s * geom) * E := by
        rw [MeasureTheory.lintegral_add_left measurable_from_top, hExp0,
          lintegral_ite_const_evalDist (sample.run 0) (fun z => z.1.isSome) (geom * E)]
        ring
    _ ≤ E + 1 * E :=
        add_le_add le_rfl (mul_le_mul_of_nonneg_right (geomSum_mul_le_one_ennreal (prEvent_le_one _) budget) zero_le)
    _ = 2 * E := by ring

private lemma spartanDoubleCheck_sound
    {F Comm Jac CK StdInst RelInst G : Type}
    [FieldModel F] [TranscriptField F] [AddCommGroup G]
    [C : LawfulCommitmentCurve F Comm Jac CK StdInst RelInst G]
    {ck : CK} (hKey : LawfulCommitmentKey (C := C) ck)
    (uIpa : Comm) (shape : R1CSShape F)
    (hck : shape.ipaKeySize ≤ (C.ckGens ck).size)
    (U : RelInst) (hMpos : 0 < FieldModel.modulus F)
    (sample : StateT Nat ProbComp
      (Option (RelaxedR1CSWitness F ⊕ (Option (Fin shape.ipaKeySize) ⊕ Unit → F))))
    (hShift : ∀ n, sample.run n =
      (fun z : Option (RelaxedR1CSWitness F ⊕ (Option (Fin shape.ipaKeySize) ⊕ Unit → F)) × Nat =>
        (z.1, n + z.2)) <$> sample.run 0)
    (ε123 : ℝ≥0∞)
    (hSampleSupport : ∀ z ∈ support (sample.run 0), ∀ ext, z.1 = some ext →
      match ext with
      | .inl W =>
          W.W.size = shape.ipaKeySize ∧ W.E.size = shape.ipaKeySize ∧
          C.rnifsOps.instCommW U = C.commitBlindedAffine ck W.W W.rW ∧
          C.rnifsOps.instCommE U = C.commitBlindedAffine ck W.E W.rE
      | .inr coeffs =>
          letI : Module F G := FieldModel.moduleOfOrderDvd hKey.order_dvd
          coeffs ≠ 0 ∧
          DiscreteLogRelation.representationEval
            (ipaBasis (F := F) (G := G) (C := C) ck uIpa shape.ipaKeySize hck) coeffs = 0)
    (hSampleWitPr : ∀ W : RelaxedR1CSWitness F,
      W.W.size = shape.ipaKeySize → W.E.size = shape.ipaKeySize →
      C.rnifsOps.instCommW U = C.commitBlindedAffine ck W.W W.rW →
      C.rnifsOps.instCommE U = C.commitBlindedAffine ck W.E W.rE →
      ¬ CommitmentModel.SatRelaxedAt (C := C) shape.ipaKeySize shape.ipaKeySize shape ck U W →
      Pr{let z ← sample.run 0}[z.1 = some (.inl W)] ≤ ε123) :
    Pr{let z ← sample.run 0}[z.1.isSome] ≤
      ((1 : Nat) : ℝ≥0∞) / (FieldModel.modulus F : ℝ≥0∞) + ε123 +
        Pr{let z ← (do
          let ext1? ← sample
          match ext1? with
          | none => pure none
          | some ext1 =>
              spartanStage4DoubleCheck shape (C.rnifsOps.instU U) (C.rnifsOps.instX U)
                (FieldModel.modulus F - 1) ext1 sample).run 0}[
          SpartanDoubleCheckGood hKey uIpa shape hck U z.1] := by
  classical
  let : MeasurableSpace (Option (RelaxedR1CSWitness F ⊕ (Option (Fin shape.ipaKeySize) ⊕ Unit → F)) × Nat) := ⊤
  let Good := SpartanDoubleCheckGood hKey uIpa shape hck U
  let GoodOut := SpartanDoubleCheckOutGood hKey uIpa shape hck U
  let s := Pr{let z ← sample.run 0}[z.1.isSome]
  let geom := ∑ j ∈ Finset.range (FieldModel.modulus F - 1), (1 - s) ^ j
  let err := (1 - s) ^ (FieldModel.modulus F - 1) + ε123 * geom
  let runStrat := (do
    let ext1? ← sample
    match ext1? with
    | none => pure none
    | some ext1 =>
        spartanStage4DoubleCheck shape (C.rnifsOps.instU U) (C.rnifsOps.instX U)
          (FieldModel.modulus F - 1) ext1 sample).run 0
  have hsLhs : s = ∫⁻ z, (if z.1.isSome then (1 : ℝ≥0∞) else 0) ∂𝒟[sample.run 0] := by
    rw [lintegral_ite_const_evalDist (sample.run 0) (fun z => z.1.isSome) 1, one_mul]
  have hsErr : s * err = ∫⁻ z, (if z.1.isSome then err else 0) ∂𝒟[sample.run 0] := by
    rw [lintegral_ite_const_evalDist (sample.run 0) (fun z => z.1.isSome) err]
    ring
  have hRunBind :
      Pr{let z ← runStrat}[Good z.1] =
      ∫⁻ z, Pr{let z' ← (match z.1 with
        | none => pure none
        | some ext1 =>
            spartanStage4DoubleCheck shape (C.rnifsOps.instU U) (C.rnifsOps.instX U)
              (FieldModel.modulus F - 1) ext1 sample).run z.2}[Good z'.1] ∂𝒟[sample.run 0] := by
    dsimp only [runStrat]
    rw [StateT.run_bind, prEvent_bind_eq_lintegral_of_discrete]
  have hAE : ∀ᵐ z ∂𝒟[sample.run 0],
      (if z.1.isSome then (1 : ℝ≥0∞) else 0) ≤
      Pr{let z' ← (match z.1 with
        | none => pure none
        | some ext1 =>
            spartanStage4DoubleCheck shape (C.rnifsOps.instU U) (C.rnifsOps.instX U)
              (FieldModel.modulus F - 1) ext1 sample).run z.2}[Good z'.1] +
        if z.1.isSome then err else 0 := by
    refine evalDist.ae_of_forall_mem_support _ _ MeasurableSet.of_discrete fun z hz => ?_
    cases hz1 : z.1 with
    | none => simp
    | some ext1 =>
      simp only [Option.isSome_some, ↓reduceIte]
      have hSup1 := hSampleSupport z hz ext1 hz1
      cases ext1 with
      | inr coeffs =>
        unfold spartanStage4DoubleCheck
        simp only [StateT.run_pure, prEvent_pure]
        simp [Good, SpartanDoubleCheckGood, SpartanDoubleCheckOutGood, hSup1]
      | inl W1 =>
        by_cases hSat1 : CommitmentModel.SatRelaxedAt (C := C) shape.ipaKeySize shape.ipaKeySize shape ck U W1
        · have hCons : isSatRelaxedConstraints shape (W1.W.extract 0 shape.numAux)
              (W1.E.extract 0 shape.numCons) (C.rnifsOps.instU U) (C.rnifsOps.instX U) = true :=
            (isSatRelaxedConstraints_eq_true_iff ..).mpr hSat1.2.2.2.2.2.1
          unfold spartanStage4DoubleCheck
          simp only [hCons, ↓reduceIte, StateT.run_pure, prEvent_pure]
          simp only [Good, SpartanDoubleCheckGood, SpartanDoubleCheckOutGood]
          simp [hSat1]
        · have hNotCons : ¬ shape.SatRelaxedConstraints (W1.W.extract 0 shape.numAux)
              (W1.E.extract 0 shape.numCons) (C.rnifsOps.instU U) (C.rnifsOps.instX U) := by
            intro hcons
            apply hSat1
            refine ⟨by rw [max_self]; exact hck, R1CSShape.numAux_le_ipaKeySize shape,
              R1CSShape.numCons_le_ipaKeySize shape, hSup1.1, hSup1.2.1, hcons,
              hSup1.2.2.1, hSup1.2.2.2⟩
          have hUnsat : isSatRelaxedConstraints shape (W1.W.extract 0 shape.numAux)
              (W1.E.extract 0 shape.numCons) (C.rnifsOps.instU U) (C.rnifsOps.instX U) = false :=
            Bool.eq_false_iff.mpr fun hT =>
              hNotCons ((isSatRelaxedConstraints_eq_true_iff ..).mp hT)
          let attempt2 := (VCVio.Algorithms.FirstSuccess.run sample (FieldModel.modulus F - 1)).run z.2
          have hSum1 : Pr{let z' ← (spartanStage4DoubleCheck shape (C.rnifsOps.instU U)
              (C.rnifsOps.instX U) (FieldModel.modulus F - 1) (.inl W1) sample).run z.2}[Good z'.1] +
              Pr{let z' ← (spartanStage4DoubleCheck shape (C.rnifsOps.instU U)
              (C.rnifsOps.instX U) (FieldModel.modulus F - 1) (.inl W1) sample).run z.2}[¬ Good z'.1] = 1 :=
            prEvent_add_prEvent_not _ _
          have hFailBound :
              Pr{let z' ← (spartanStage4DoubleCheck shape (C.rnifsOps.instU U)
                (C.rnifsOps.instX U) (FieldModel.modulus F - 1) (.inl W1) sample).run z.2}[¬ Good z'.1] ≤
              err := by
            rw [spartanDoubleCheck_run_eq shape (C.rnifsOps.instU U) (C.rnifsOps.instX U)
              (FieldModel.modulus F - 1) sample W1 z.2 hUnsat, prEvent_map]
            rw [← one_mul Pr{let p ← attempt2}[¬ Good (spartanDoubleCheckMapPost shape W1 p.1)],
              ← lintegral_ite_const_evalDist attempt2
                (fun p => ¬ Good (spartanDoubleCheckMapPost shape W1 p.1)) 1]
            have hAE2 : ∀ᵐ p ∂𝒟[attempt2],
                (if ¬ Good (spartanDoubleCheckMapPost shape W1 p.1) then (1 : ℝ≥0∞) else 0) ≤
                (if p.1 = none then 1 else 0) + (if p.1 = some (.inl W1) then 1 else 0) := by
              refine evalDist.ae_of_forall_mem_support attempt2 _ MeasurableSet.of_discrete fun p hp => ?_
              cases hp1 : p.1 with
              | none => simp [spartanDoubleCheckMapPost, Good, SpartanDoubleCheckGood]
              | some ext2 =>
                obtain ⟨z2, hz2, hz2eq⟩ := firstSuccess_stateT_support_some
                  sample hShift (FieldModel.modulus F - 1) z.2 p hp ext2 hp1
                have hSup2 := hSampleSupport z2 hz2 ext2 hz2eq
                cases ext2 with
                | inr coeffs =>
                  simp [spartanDoubleCheckMapPost, Good, SpartanDoubleCheckGood, SpartanDoubleCheckOutGood] at hSup2 ⊢
                  exact hSup2
                | inl W2 =>
                  dsimp only [spartanDoubleCheckMapPost]
                  by_cases hNeW : ((List.finRange shape.ipaKeySize).any
                      (fun i => W1.W.getD i.val 0 != W2.W.getD i.val 0) || W1.rW != W2.rW) = true
                  · simp only [hNeW, ite_true]
                    obtain ⟨hc1, hc2⟩ := pedersenOpeningDiff_sound hKey uIpa hck hSup1.1 hSup2.1
                      (hSup1.2.2.1.symm.trans hSup2.2.2.1) hNeW
                    refine le_trans ?_ zero_le
                    split_ifs with hGood
                    · exact le_rfl
                    · exfalso
                      apply hGood
                      dsimp only [Good, SpartanDoubleCheckGood, SpartanDoubleCheckOutGood]
                      refine ⟨?_, ?_⟩
                      · convert hc1; cases ‹_› <;> rfl
                      · convert hc2; cases ‹_› <;> rfl
                  · have hNeWf : ((List.finRange shape.ipaKeySize).any
                        (fun i => W1.W.getD i.val 0 != W2.W.getD i.val 0) || W1.rW != W2.rW) = false :=
                      Bool.eq_false_iff.mpr hNeW
                    simp only [hNeWf, Bool.false_eq_true, ite_false]
                    by_cases hNeE : ((List.finRange shape.ipaKeySize).any
                        (fun i => W1.E.getD i.val 0 != W2.E.getD i.val 0) || W1.rE != W2.rE) = true
                    · simp only [hNeE, ite_true]
                      obtain ⟨hc1, hc2⟩ := pedersenOpeningDiff_sound hKey uIpa hck hSup1.2.1 hSup2.2.1
                        (hSup1.2.2.2.symm.trans hSup2.2.2.2) hNeE
                      refine le_trans ?_ zero_le
                      split_ifs with hGood
                      · exact le_rfl
                      · exfalso
                        apply hGood
                        dsimp only [Good, SpartanDoubleCheckGood, SpartanDoubleCheckOutGood]
                        refine ⟨?_, ?_⟩
                        · convert hc1; cases ‹_› <;> rfl
                        · convert hc2; cases ‹_› <;> rfl
                    · have hNeEf : ((List.finRange shape.ipaKeySize).any
                          (fun i => W1.E.getD i.val 0 != W2.E.getD i.val 0) || W1.rE != W2.rE) = false :=
                        Bool.eq_false_iff.mpr hNeE
                      simp only [hNeEf, Bool.false_eq_true, ite_false]
                      have hW2eqW1 : W2 = W1 := by
                        have hNeWf' := Bool.or_eq_false_iff.mp hNeWf
                        have hNeEf' := Bool.or_eq_false_iff.mp hNeEf
                        have hrW : W2.rW = W1.rW := by
                          by_contra hne
                          have hT : (W1.rW != W2.rW) = true := bne_iff_ne.mpr (Ne.symm hne)
                          rw [hNeWf'.2] at hT; cases hT
                        have hrE : W2.E.size = W1.E.size := hSup2.2.1.trans hSup1.2.1.symm
                        have hrEr : W2.rE = W1.rE := by
                          by_contra hne
                          have hT : (W1.rE != W2.rE) = true := bne_iff_ne.mpr (Ne.symm hne)
                          rw [hNeEf'.2] at hT; cases hT
                        have hAnyW : ∀ i (hi : i < shape.ipaKeySize), W1.W.getD i 0 = W2.W.getD i 0 := by
                          intro i hi
                          by_contra hne
                          have hT : ((List.finRange shape.ipaKeySize).any
                              (fun idx => W1.W.getD idx.val 0 != W2.W.getD idx.val 0)) = true :=
                            List.any_eq_true.mpr ⟨⟨i, hi⟩, List.mem_finRange _, bne_iff_ne.mpr hne⟩
                          rw [hNeWf'.1] at hT; cases hT
                        have hAnyE : ∀ i (hi : i < shape.ipaKeySize), W1.E.getD i 0 = W2.E.getD i 0 := by
                          intro i hi
                          by_contra hne
                          have hT : ((List.finRange shape.ipaKeySize).any
                              (fun idx => W1.E.getD idx.val 0 != W2.E.getD idx.val 0)) = true :=
                            List.any_eq_true.mpr ⟨⟨i, hi⟩, List.mem_finRange _, bne_iff_ne.mpr hne⟩
                          rw [hNeEf'.1] at hT; cases hT
                        cases W1; cases W2
                        simp only [RelaxedR1CSWitness.mk.injEq]
                        refine ⟨?_, ?_, hrW, hrEr⟩
                        · refine Array.ext (by rw [hSup2.1, hSup1.1]) fun i hi1 hi2 => ?_
                          have hi : i < shape.ipaKeySize := by rw [← hSup2.1]; exact hi1
                          have hget := hAnyW i hi
                          rwa [arr_getD_lt _ i hi2, arr_getD_lt _ i hi1, eq_comm] at hget
                        · refine Array.ext hrE fun i hi1 hi2 => ?_
                          have hi : i < shape.ipaKeySize := by rw [← hSup2.2.1]; exact hi1
                          have hget := hAnyE i hi
                          rwa [arr_getD_lt _ i hi2, arr_getD_lt _ i hi1, eq_comm] at hget
                      simp [hW2eqW1, Good, SpartanDoubleCheckGood]
            calc
              (∫⁻ p, (if ¬ Good (spartanDoubleCheckMapPost shape W1 p.1) then (1 : ℝ≥0∞) else 0) ∂𝒟[attempt2]) ≤
                ∫⁻ p, ((if p.1 = none then (1 : ℝ≥0∞) else 0) +
                  (if p.1 = some (.inl W1) then 1 else 0)) ∂𝒟[attempt2] :=
                MeasureTheory.lintegral_mono_ae hAE2
              _ = Pr{let p ← attempt2}[p.1 = none] + Pr{let p ← attempt2}[p.1 = some (.inl W1)] := by
                rw [MeasureTheory.lintegral_add_left measurable_from_top,
                  lintegral_ite_const_evalDist attempt2 (fun p => p.1 = none) 1,
                  lintegral_ite_const_evalDist attempt2 (fun p => p.1 = some (.inl W1)) 1,
                  one_mul, one_mul]
              _ = (1 - s) ^ (FieldModel.modulus F - 1) +
                  Pr{let z' ← sample.run 0}[z'.1 = some (.inl W1)] * geom := by
                rw [prEvent_firstSuccess_stateT_none sample hShift,
                  prEvent_firstSuccess_stateT_some_eq sample hShift]
              _ ≤ err := by
                refine add_le_add le_rfl (mul_le_mul_of_nonneg_right ?_ zero_le)
                exact hSampleWitPr W1 hSup1.1 hSup1.2.1 hSup1.2.2.1 hSup1.2.2.2 hSat1
          calc
            (1 : ℝ≥0∞) =
              Pr{let z' ← (spartanStage4DoubleCheck shape (C.rnifsOps.instU U)
                (C.rnifsOps.instX U) (FieldModel.modulus F - 1) (.inl W1) sample).run z.2}[Good z'.1] +
              Pr{let z' ← (spartanStage4DoubleCheck shape (C.rnifsOps.instU U)
                (C.rnifsOps.instX U) (FieldModel.modulus F - 1) (.inl W1) sample).run z.2}[¬ Good z'.1] := hSum1.symm
            _ ≤ Pr{let z' ← (spartanStage4DoubleCheck shape (C.rnifsOps.instU U)
                (C.rnifsOps.instX U) (FieldModel.modulus F - 1) (.inl W1) sample).run z.2}[Good z'.1] +
                err := add_le_add le_rfl hFailBound
  have hInt : s ≤ Pr{let z ← runStrat}[Good z.1] + s * err := by
    rw [hsErr, hsLhs, hRunBind, ← MeasureTheory.lintegral_add_left measurable_from_top]
    exact MeasureTheory.lintegral_mono_ae hAE
  have hMulErr : s * err ≤ ((1 : Nat) : ℝ≥0∞) / (FieldModel.modulus F : ℝ≥0∞) + ε123 := by
    dsimp only [err]
    rw [mul_add, show s * (ε123 * geom) = ε123 * (s * geom) by ring]
    exact add_le_add (ennreal_mul_one_sub_pow_le_div hMpos (prEvent_le_one _))
      (mul_le_of_le_one_right zero_le (geomSum_mul_le_one_ennreal (prEvent_le_one _) _))
  exact hInt.trans (by rw [add_comm]; exact add_le_add hMulErr le_rfl)

private lemma spartanStage4Acc_le
    {F Ch6 Out : Type} [FieldModel F] (hCard : 5 ≤ FieldModel.modulus F - 1)
    (k : Nat) (mx6 : ProbComp Ch6)
    (sampleOne : StateT Nat ProbComp (Option Out))
    (evalBool : Ch6 → ((i : Fin (k + 3)) → SpartanStage4ChallengeFamily F k i) → Bool)
    (extFn : Ch6 → Rewinding.VecTree (SpartanStage4ChallengeFamily F k) (spartanStage4Thresholds k) → Out)
    (hSampleRun0 :
      letI : FinEnum F := FieldModel.finEnum F
      letI : DecidableEq F := FieldModel.decEq
      letI : ∀ i, FinEnum (SpartanStage4ChallengeFamily F k i) := finEnumSpartanStage4Challenge F k
      letI : ∀ i, Nonempty (SpartanStage4ChallengeFamily F k i) := nonemptySpartanStage4Challenge F k
      letI : ∀ i, SampleableType (SpartanStage4ChallengeFamily F k i) :=
        sampleableSpartanStage4Challenge F k
      letI : ∀ i, DecidableEq (SpartanStage4ChallengeFamily F k i) :=
        fun i => (finEnumSpartanStage4Challenge F k i).decEq
      sampleOne.run 0 =
        mx6 >>= fun ch6 =>
          Rewinding.runFinder
            (Rewinding.thresholdFinder (SpartanStage4ChallengeFamily F k) (spartanStage4Thresholds k))
            (evalBool ch6) >>=
            fun tc => pure (Option.map (extFn ch6) tc.1, 0 + tc.2)) :
    letI : FinEnum F := FieldModel.finEnum F
    letI : DecidableEq F := FieldModel.decEq
    letI : ∀ i, FinEnum (SpartanStage4ChallengeFamily F k i) := finEnumSpartanStage4Challenge F k
    letI : ∀ i, Nonempty (SpartanStage4ChallengeFamily F k i) := nonemptySpartanStage4Challenge F k
    letI : ∀ i, SampleableType (SpartanStage4ChallengeFamily F k i) :=
      sampleableSpartanStage4Challenge F k
    letI : ∀ i, DecidableEq (SpartanStage4ChallengeFamily F k i) :=
      fun i => (finEnumSpartanStage4Challenge F k i).decEq
    letI : SampleableType ((i : Fin (k + 3)) → SpartanStage4ChallengeFamily F k i) :=
      SampleableType.piOfFintype (SpartanStage4ChallengeFamily F k)
    Pr{let ok ← (mx6 >>= fun ch6 => do
        let ch4 ← $ᵗ ((i : Fin (k + 3)) → SpartanStage4ChallengeFamily F k i)
        pure (evalBool ch6 ch4))}[ok = true] ≤
      ((1 : Nat) : ℝ≥0∞) / (FieldModel.modulus F : ℝ≥0∞) +
        ipaInteractiveError (FieldModel.modulus F) k +
        Pr{let z ← sampleOne.run 0}[z.1.isSome] := by
  let _ : FinEnum F := FieldModel.finEnum F
  let _ : DecidableEq F := FieldModel.decEq
  let _ : ∀ i, FinEnum (SpartanStage4ChallengeFamily F k i) := finEnumSpartanStage4Challenge F k
  let _ : ∀ i, Nonempty (SpartanStage4ChallengeFamily F k i) := nonemptySpartanStage4Challenge F k
  let _ : ∀ i, SampleableType (SpartanStage4ChallengeFamily F k i) :=
    sampleableSpartanStage4Challenge F k
  let _ : ∀ i, DecidableEq (SpartanStage4ChallengeFamily F k i) :=
    fun i => (finEnumSpartanStage4Challenge F k i).decEq
  let _ : SampleableType ((i : Fin (k + 3)) → SpartanStage4ChallengeFamily F k i) :=
    SampleableType.piOfFintype (SpartanStage4ChallengeFamily F k)
  let runFinderCh6 : Ch6 → ProbComp
      (Option (Rewinding.VecTree (SpartanStage4ChallengeFamily F k) (spartanStage4Thresholds k)) × Nat) :=
    fun ch6 => Rewinding.runFinder
      (Rewinding.thresholdFinder (SpartanStage4ChallengeFamily F k) (spartanStage4Thresholds k))
      (evalBool ch6)
  let : MeasurableSpace Ch6 := ⊤
  have hsEq : Pr{let z ← sampleOne.run 0}[z.1.isSome] =
      ∫⁻ ch6, Pr{let tc ← runFinderCh6 ch6}[tc.1.isSome] ∂𝒟[mx6] := by
    dsimp only [runFinderCh6]
    rw [hSampleRun0, prEvent_bind_eq_lintegral_of_discrete]
    refine MeasureTheory.lintegral_congr fun ch6 => ?_
    have hMap :
        (Rewinding.runFinder
          (Rewinding.thresholdFinder (SpartanStage4ChallengeFamily F k) (spartanStage4Thresholds k))
          (evalBool ch6) >>= fun tc => pure (Option.map (extFn ch6) tc.1, 0 + tc.2)) =
        (fun tc : Option _ × Nat => (Option.map (extFn ch6) tc.1, tc.2)) <$>
          Rewinding.runFinder
            (Rewinding.thresholdFinder (SpartanStage4ChallengeFamily F k) (spartanStage4Thresholds k))
            (evalBool ch6) := by
      simp only [zero_add, ← bind_pure_comp]
    rw [hMap, prEvent_map]
    exact prEvent_congr _ _ _ fun tc => by cases tc.1 <;> simp
  rw [prEvent_bind_eq_lintegral_of_discrete, hsEq]
  refine (MeasureTheory.lintegral_mono
    (g := fun ch6 => ((1 : Nat) : ℝ≥0∞) / (FieldModel.modulus F : ℝ≥0∞) +
      ipaInteractiveError (FieldModel.modulus F) k + Pr{let tc ← runFinderCh6 ch6}[tc.1.isSome])
    fun ch6 => ?_).trans ?_
  · have hUni :
        Pr{let ok ← (do
            let ch4 ← $ᵗ ((i : Fin (k + 3)) → SpartanStage4ChallengeFamily F k i)
            pure (evalBool ch6 ch4))}[ok = true] =
        Rewinding.acceptRate (evalBool ch6) := by
      simp only [bind_pure_comp, prEvent_map, SampleableType.prEvent_uniformSample]
      rfl
    have hSc := Rewinding.thresholdFinder_success_scaled (SpartanStage4ChallengeFamily F k)
      (spartanStage4Thresholds k) (spartanStage4_thresholds_le_card hCard k) (evalBool ch6)
    have hOneSub :
        (1 - Rewinding.thresholdError (SpartanStage4ChallengeFamily F k) (spartanStage4Thresholds k)) *
          Pr{let tc ← runFinderCh6 ch6}[tc.1.isSome] ≤
        Pr{let tc ← runFinderCh6 ch6}[tc.1.isSome] :=
      mul_le_of_le_one_left zero_le tsub_le_self
    rw [hUni]
    exact hSc.trans (add_le_add (spartanStage4_thresholdError_le k) hOneSub)
  · exact le_of_eq (by
      rw [MeasureTheory.lintegral_add_left measurable_const, MeasureTheory.lintegral_const,
        evalDist_apply_univ_eq_one, mul_one])

private lemma spartanStage4_errSum {F : Type} [FieldModel F] (shape : R1CSShape F) :
    ((1 : Nat) : ℝ≥0∞) / (FieldModel.modulus F : ℝ≥0∞) +
      ipaInteractiveError (FieldModel.modulus F) shape.numRoundsK +
      (((1 : Nat) : ℝ≥0∞) / (FieldModel.modulus F : ℝ≥0∞) +
        ((4 * shape.numRoundsX + 2 * shape.numRoundsY + 2 * shape.numRoundsK + 3 : Nat) : ℝ≥0∞) /
          (FieldModel.modulus F : ℝ≥0∞)) =
    spartanInteractiveError (FieldModel.modulus F) shape := by
  unfold spartanInteractiveError spartanIOPInteractiveError
  rw [show ((1 : Nat) : ℝ≥0∞) / (FieldModel.modulus F : ℝ≥0∞) +
      ipaInteractiveError (FieldModel.modulus F) shape.numRoundsK +
      (((1 : Nat) : ℝ≥0∞) / (FieldModel.modulus F : ℝ≥0∞) +
        ((4 * shape.numRoundsX + 2 * shape.numRoundsY + 2 * shape.numRoundsK + 3 : Nat) : ℝ≥0∞) /
          (FieldModel.modulus F : ℝ≥0∞)) =
      (((1 : Nat) : ℝ≥0∞) / (FieldModel.modulus F : ℝ≥0∞) +
        ((1 : Nat) : ℝ≥0∞) / (FieldModel.modulus F : ℝ≥0∞) +
        ((4 * shape.numRoundsX + 2 * shape.numRoundsY + 2 * shape.numRoundsK + 3 : Nat) : ℝ≥0∞) /
          (FieldModel.modulus F : ℝ≥0∞)) +
        ipaInteractiveError (FieldModel.modulus F) shape.numRoundsK by ring]
  congr 1
  rw [← ENNReal.add_div, ← ENNReal.add_div, ← Nat.cast_add, ← Nat.cast_add]
  congr 1
  norm_cast
  omega

private lemma spartanStage4Tree_sound_generic
    {F Comm Jac CK StdInst RelInst G : Type}
    [FieldModel F] [TranscriptField F] [AddCommGroup G]
    [C : LawfulCommitmentCurve F Comm Jac CK StdInst RelInst G]
    {ck : CK} (hKey : LawfulCommitmentKey (C := C) ck)
    (uIpa : Comm) (huIpa : C.ipaOps.affineIsOnCurve uIpa = true)
    (shape : R1CSShape F) (hk62 : shape.numRoundsK ≤ 62)
    (hck : shape.ipaKeySize ≤ (C.ckGens ck).size) (hUS : shape.ipaKeySize * 64 < USize.size)
    (hCard : 5 ≤ FieldModel.modulus F - 1)
    (U : RelInst)
    (hcwOn : C.ipaOps.affineIsOnCurve (C.rnifsOps.instCommW U) = true)
    (hceOn : C.ipaOps.affineIsOnCurve (C.rnifsOps.instCommE U) = true)
    (rU : Vector F shape.numRoundsK) (ok123 : Bool) (wU eU : F)
    (prvLR : F → Fˣ → (j : Fin shape.numRoundsK) → (Fin j.val → Fˣ) → Comm × Comm)
    (prvS : F → Fˣ → (Fin shape.numRoundsK → Fˣ) → Comm)
    (prvResp : F → Fˣ → (Fin shape.numRoundsK → Fˣ) → F → F × F)
    (tree : Rewinding.VecTree (SpartanStage4ChallengeFamily F shape.numRoundsK)
      (spartanStage4Thresholds shape.numRoundsK))
    (hStruct : tree.IsStructured (fun _ ch => Function.Injective ch))
    (hAcc : ∀ path : (i : Fin (shape.numRoundsK + 3)) → Fin (spartanStage4Thresholds shape.numRoundsK i),
      let k := shape.numRoundsK
      let ch4 := tree.leaf path
      let alpha : F := ch4 0
      let chIpa : (i : Fin (k + 2)) → IPAChallengeFamily F k i := fun i => ch4 i.succ
      let w : Fˣ := cast (by simp [IPAChallengeFamily]) (chIpa ⟨0, by omega⟩)
      let uVec : Fin k → Fˣ := fun j =>
        cast (by dsimp [IPAChallengeFamily]; simp [Nat.succ_lt_succ j.isLt]) (chIpa ⟨j.val + 1, by omega⟩)
      let c : F := cast (by dsimp [IPAChallengeFamily]; simp) (chIpa ⟨k + 1, by omega⟩)
      let ls := Array.ofFn fun j : Fin k => (prvLR alpha w j (fun i => uVec ⟨i.val, lt_trans i.isLt j.isLt⟩)).1
      let rs := Array.ofFn fun j : Fin k => (prvLR alpha w j (fun i => uVec ⟨i.val, lt_trans i.isLt j.isLt⟩)).2
      let rS := prvS alpha w uVec
      let (z1, z2) := prvResp alpha w uVec c
      let cComb := SpartanCore.combineCommitments C.ipaOps (C.rnifsOps.instCommW U) (C.rnifsOps.instCommE U) alpha
      (ok123 && ipaAcceptsAtChallenges C.ipaOps uIpa (C.ckH ck) cComb (C.commitChecked ck)
        rU.toArray (wU + alpha * eU) ls rs w.val (Array.ofFn fun j => (uVec j).val) rS c z1 z2) = true) :
    letI : Module F G := FieldModel.moduleOfOrderDvd hKey.order_dvd
    let k := shape.numRoundsK
    let toFIpa : (i : Fin (k + 2)) → IPAChallengeFamily F k i → F := fun i x =>
      if h0 : i.val == 0 then (cast (by simp [IPAChallengeFamily, h0]) x : Fˣ).val
      else if hk1 : i.val < k + 1 then (cast (by simp [IPAChallengeFamily, h0, hk1]) x : Fˣ).val
      else cast (by simp [IPAChallengeFamily, h0, hk1]) x
    let pRoot (b : Fin 2) : (i : Fin (k + 3)) → Fin (spartanStage4Thresholds k i) :=
      Fin.cons (α := fun i => Fin (spartanStage4Thresholds k i)) b
        (fun i => (⟨0, by simp only [spartanStage4Thresholds, Fin.cons_succ, ipaThresholds]; split_ifs <;> omega⟩ :
          Fin (spartanStage4Thresholds k i.succ)))
    let alpha0 : F := tree.leaf (pRoot 0) 0
    let alpha1 : F := tree.leaf (pRoot 1) 0
    let ipaExt (b : Fin 2) :=
      ipaScalarTreeExtract k rU.toArray (wU + (if b == 0 then alpha0 else alpha1) * eU)
        (fun p i => toFIpa i (tree.leaf (Fin.cons b p) i.succ))
        (fun p =>
          let ch4 := tree.leaf (Fin.cons b p)
          let chIpa : (i : Fin (k + 2)) → IPAChallengeFamily F k i := fun i => ch4 i.succ
          let w : Fˣ := cast (by simp [IPAChallengeFamily]) (chIpa ⟨0, by omega⟩)
          let uVec : Fin k → Fˣ := fun j =>
            cast (by dsimp [IPAChallengeFamily]; simp [Nat.succ_lt_succ j.isLt]) (chIpa ⟨j.val + 1, by omega⟩)
          let c : F := cast (by dsimp [IPAChallengeFamily]; simp) (chIpa ⟨k + 1, by omega⟩)
          prvResp (ch4 0) w uVec c)
    let raw := spartanStage4ScalarExtract k alpha0 alpha1 (ipaExt 0) (ipaExt 1)
    match (cast (by rw [shape.ipaKeySize_eq_pow2.1]) raw :
        RelaxedR1CSWitness F ⊕ (Option (Fin shape.ipaKeySize) ⊕ Unit → F)) with
    | .inl W =>
        W.W.size = shape.ipaKeySize ∧ W.E.size = shape.ipaKeySize ∧
        C.rnifsOps.instCommW U = C.commitBlindedAffine ck W.W W.rW ∧
        C.rnifsOps.instCommE U = C.commitBlindedAffine ck W.E W.rE ∧
        ok123 = true ∧
        wU = MLE.eval W.W rU.toArray ∧ eU = MLE.eval W.E rU.toArray
    | .inr coeffs =>
        coeffs ≠ 0 ∧
        DiscreteLogRelation.representationEval
          (ipaBasis (F := F) (G := G) (C := C) ck uIpa shape.ipaKeySize hck) coeffs = 0 := by
  let _ : Module F G := FieldModel.moduleOfOrderDvd hKey.order_dvd
  intro k toFIpa pRoot alpha0 alpha1 ipaExt raw
  have hok123 : ok123 = true := (Bool.and_eq_true _ _ |>.mp (hAcc (pRoot 0))).1
  have hipaAcc : ∀ path : (i : Fin (k + 3)) → Fin (spartanStage4Thresholds k i), _ :=
    fun path => (Bool.and_eq_true _ _ |>.mp (hAcc path)).2
  have hSt4 := spartan_stage4_tree_soundness hKey uIpa huIpa shape hk62 hck hUS hCard U hcwOn hceOn
    rU wU eU prvLR prvS prvResp tree hStruct hipaAcc
  change match (cast (by rw [shape.ipaKeySize_eq_pow2.1]) raw :
      RelaxedR1CSWitness F ⊕ (Option (Fin shape.ipaKeySize) ⊕ Unit → F)) with
    | .inl W =>
        W.W.size = shape.ipaKeySize ∧ W.E.size = shape.ipaKeySize ∧
        C.rnifsOps.instCommW U = C.commitBlindedAffine ck W.W W.rW ∧
        C.rnifsOps.instCommE U = C.commitBlindedAffine ck W.E W.rE ∧
        wU = MLE.eval W.W rU.toArray ∧ eU = MLE.eval W.E rU.toArray
    | .inr coeffs =>
        coeffs ≠ 0 ∧
        DiscreteLogRelation.representationEval
          (ipaBasis (F := F) (G := G) (C := C) ck uIpa shape.ipaKeySize hck) coeffs = 0 at hSt4
  cases hExt : (cast (by rw [shape.ipaKeySize_eq_pow2.1]) raw :
      RelaxedR1CSWitness F ⊕ (Option (Fin shape.ipaKeySize) ⊕ Unit → F)) with
  | inl W =>
    rw [hExt] at hSt4
    rcases hSt4 with ⟨h1, h2, h3, h4, h5, h6⟩
    exact ⟨h1, h2, h3, h4, hok123, h5, h6⟩
  | inr coeffs =>
    rw [hExt] at hSt4
    exact hSt4

/-- **Full 4-Stage Interactive `Spartan + ZK-IPA` Knowledge Soundness (`Finding 7`, `G4`, `I2d`)**:
eliminates the quantifier reversal of `spartan_stages123_rbr_schwartzZippel_soundness` by composing
Stages 1–3 Sumcheck interaction with Stage-4 `(alpha, w, us, c)` threshold rewinding AND
`spartanStage4DoubleCheck` (`expectedCalls ≤ 16 * 5 ^ shape.numRoundsK`): for **any** causal
4-stage randomized prover, the explicit group-blind extractor outputs either a valid padded witness
`SatRelaxedAt shape.ipaKeySize shape.ipaKeySize shape ck U W` or a non-trivial
`DiscreteLogRelation` on `ipaBasis ck uIpa shape.ipaKeySize` with probability at least
`Pr[4-stage verifier accepts] - spartanInteractiveError (FieldModel.modulus F) shape`!

**Call accounting.** `Rewinding.expectedCalls` counts the evaluations of the prover's strategy made
by `Rewinding.runFinder` while it searches for an accepting challenge tree. After the tree is found
the extractor reads the prover's responses at the tree's leaves by evaluating the same
deterministic strategy again; those re-evaluations repeat executions the finder already made (a
transcript cache would serve them) and are not counted a second time. -/
theorem spartan_full_interactive_knowledge_soundness
    {F Comm Jac CK StdInst RelInst G : Type}
    [FieldModel F] [TranscriptField F] [AddCommGroup G]
    [C : LawfulCommitmentCurve F Comm Jac CK StdInst RelInst G]
    {ck : CK} (hKey : LawfulCommitmentKey (C := C) ck)
    (uIpa : Comm) (huIpa : C.ipaOps.affineIsOnCurve uIpa = true)
    (shape : R1CSShape F) (hwf : shape.isWellFormed = true)
    (hk62 : shape.numRoundsK ≤ 62)
    (hck : shape.ipaKeySize ≤ (C.ckGens ck).size) (hUS : shape.ipaKeySize * 64 < USize.size)
    (hCard : 5 ≤ FieldModel.modulus F - 1)
    (U : RelInst) (hx : (C.rnifsOps.instX U).size = shape.numPub)
    (hcwOn : C.ipaOps.affineIsOnCurve (C.rnifsOps.instCommW U) = true)
    (hceOn : C.ipaOps.affineIsOnCurve (C.rnifsOps.instCommE U) = true)
    (prover : ProbComp
      ((Vector F shape.numRoundsX → (j : Fin shape.numRoundsX) → (Fin j.val → F) → UniPolyDeg3 F) ×
       (Vector F shape.numRoundsX → Vector F shape.numRoundsX → F × F × F × F) ×
       (Vector F shape.numRoundsX → Vector F shape.numRoundsX → F →
         (j : Fin shape.numRoundsY) → (Fin j.val → F) → UniPolyDeg2 F) ×
       (Vector F shape.numRoundsX → Vector F shape.numRoundsX → F → Vector F shape.numRoundsY → F) ×
       (Vector F shape.numRoundsX → Vector F shape.numRoundsX → F → Vector F shape.numRoundsY → F →
         (j : Fin shape.numRoundsK) → (Fin j.val → F) → UniPolyDeg2 F) ×
       (Vector F shape.numRoundsX → Vector F shape.numRoundsX → F → Vector F shape.numRoundsY → F →
         Vector F shape.numRoundsK → F × F) ×
       (Vector F shape.numRoundsX → Vector F shape.numRoundsX → F → Vector F shape.numRoundsY → F →
         Vector F shape.numRoundsK → F → Fˣ →
         (j : Fin shape.numRoundsK) → (Fin j.val → Fˣ) → Comm × Comm) ×
       (Vector F shape.numRoundsX → Vector F shape.numRoundsX → F → Vector F shape.numRoundsY → F →
         Vector F shape.numRoundsK → F → Fˣ → (Fin shape.numRoundsK → Fˣ) → Comm) ×
       (Vector F shape.numRoundsX → Vector F shape.numRoundsX → F → Vector F shape.numRoundsY → F →
         Vector F shape.numRoundsK → F → Fˣ → (Fin shape.numRoundsK → Fˣ) → F → F × F))) :
    letI : Module F G := FieldModel.moduleOfOrderDvd hKey.order_dvd
    letI : FinEnum F := FieldModel.finEnum F
    letI : DecidableEq F := FieldModel.decEq
    let k := shape.numRoundsK
    letI : ∀ i, FinEnum (SpartanStage4ChallengeFamily F k i) := finEnumSpartanStage4Challenge F k
    letI : ∀ i, Nonempty (SpartanStage4ChallengeFamily F k i) := nonemptySpartanStage4Challenge F k
    letI : ∀ i, SampleableType (SpartanStage4ChallengeFamily F k i) :=
      sampleableSpartanStage4Challenge F k
    letI : ∀ i, DecidableEq (SpartanStage4ChallengeFamily F k i) :=
      fun i => (finEnumSpartanStage4Challenge F k i).decEq
    letI : SampleableType ((i : Fin (k + 3)) → SpartanStage4ChallengeFamily F k i) :=
      SampleableType.piOfFintype (SpartanStage4ChallengeFamily F k)
    let evalStages123 := fun (strat : _) (tau rX : Vector F shape.numRoundsX) (rIn : F)
        (rY : Vector F shape.numRoundsY) (beta : F) (rU : Vector F k) =>
      let (pOut, pOutEv, pIn, pInVW, pBat, pBatEv, _, _, _) := strat
      let u := C.rnifsOps.instU U; let x := C.rnifsOps.instX U
      let (vA, vB, vC, vE) := pOutEv tau rX
      let eOuter := (List.finRange shape.numRoundsX).foldl
        (fun cl j => (pOut tau j (fun i => rX[i.val]'(lt_trans i.isLt j.isLt))).eval cl rX[j.val]) 0
      let ok1 := eOuter == EqPoly.eval tau.toArray rX.toArray * (vA * vB - u * vC - vE)
      let sIn0 := vA + rIn * vB + rIn * rIn * vC
      let eInner := (List.finRange shape.numRoundsY).foldl
        (fun cl j => (pIn tau rX rIn j (fun i => rY[i.val]'(lt_trans i.isLt j.isLt))).eval cl rY[j.val]) sIn0
      let vW := pInVW tau rX rIn rY
      let rY0 := rY.toArray.getD 0 0; let r'Y := rY.toArray.extract 1 shape.numRoundsY
      let (eA, eB, eC) := MLE.evalSparseABC shape rX.toArray rY.toArray
      let vUX := MLE.evalUX u x r'Y
      let ok2 := eInner == (eA + rIn * eB + rIn * rIn * eC) * ((1 - rY0) * vW + rY0 * vUX)
      let eBatch := (List.finRange k).foldl
        (fun cl j => (pBat tau rX rIn rY beta j (fun i => rU[i.val]'(lt_trans i.isLt j.isLt))).eval cl rU[j.val])
        (vW + beta * vE)
      let (wU, eU) := pBatEv tau rX rIn rY beta rU
      let rHatW := MLE.liftPointMSB k r'Y
      let rHatE := MLE.liftPointMSB k rX.toArray
      let ok3 := eBatch == wU * EqPoly.eval rHatW rU.toArray + beta * eU * EqPoly.eval rHatE rU.toArray
      (ok1 && ok2 && ok3, wU, eU)
    let evalStage4 := fun (strat : _) (tau rX : Vector F shape.numRoundsX) (rIn : F)
        (rY : Vector F shape.numRoundsY) (beta : F) (rU : Vector F k)
        (ch4 : (i : Fin (k + 3)) → SpartanStage4ChallengeFamily F k i) =>
      let (ok123, wU, eU) := evalStages123 strat tau rX rIn rY beta rU
      let (_, _, _, _, _, _, prvLR, prvS, prvResp) := strat
      let alpha : F := ch4 0
      let chIpa : (i : Fin (k + 2)) → IPAChallengeFamily F k i := fun i => ch4 i.succ
      let w : Fˣ := cast (by simp [IPAChallengeFamily]) (chIpa ⟨0, by omega⟩)
      let uVec : Fin k → Fˣ := fun j =>
        cast (by dsimp [IPAChallengeFamily]; simp [Nat.succ_lt_succ j.isLt]) (chIpa ⟨j.val + 1, by omega⟩)
      let c : F := cast (by dsimp [IPAChallengeFamily]; simp) (chIpa ⟨k + 1, by omega⟩)
      let ls := Array.ofFn fun j : Fin k =>
        (prvLR tau rX rIn rY beta rU alpha w j (fun i => uVec ⟨i.val, lt_trans i.isLt j.isLt⟩)).1
      let rs := Array.ofFn fun j : Fin k =>
        (prvLR tau rX rIn rY beta rU alpha w j (fun i => uVec ⟨i.val, lt_trans i.isLt j.isLt⟩)).2
      let rS := prvS tau rX rIn rY beta rU alpha w uVec
      let (z1, z2) := prvResp tau rX rIn rY beta rU alpha w uVec c
      let cComb := SpartanCore.combineCommitments C.ipaOps
        (C.rnifsOps.instCommW U) (C.rnifsOps.instCommE U) alpha
      let ok4 := ipaAcceptsAtChallenges C.ipaOps uIpa (C.ckH ck) cComb (C.commitChecked ck)
        rU.toArray (wU + alpha * eU) ls rs w.val (Array.ofFn fun j => (uVec j).val) rS c z1 z2
      (ok123 && ok4, (wU, eU, z1, z2))
    let toFIpa : (i : Fin (k + 2)) → IPAChallengeFamily F k i → F := fun i x =>
      if h0 : i.val == 0 then (cast (by simp [IPAChallengeFamily, h0]) x : Fˣ).val
      else if hk1 : i.val < k + 1 then (cast (by simp [IPAChallengeFamily, h0, hk1]) x : Fˣ).val
      else cast (by simp [IPAChallengeFamily, h0, hk1]) x
    let sampleOneCounted := fun (strat : _) =>
      (show StateT Nat ProbComp
          (Option (RelaxedR1CSWitness F ⊕ (Option (Fin shape.ipaKeySize) ⊕ Unit → F))) from do
        let tau ← StateT.lift (SampleableType.vector F shape.numRoundsX)
        let rX ← StateT.lift (SampleableType.vector F shape.numRoundsX)
        let rIn ← StateT.lift ($ᵗ F)
        let rY ← StateT.lift (SampleableType.vector F shape.numRoundsY)
        let beta ← StateT.lift ($ᵗ F)
        let rU ← StateT.lift (SampleableType.vector F k)
        let tbl := fun ch4 => evalStage4 strat tau rX rIn rY beta rU ch4
        let (tree?, calls) ← StateT.lift (Rewinding.runFinder
          (Rewinding.thresholdFinder (SpartanStage4ChallengeFamily F k)
            (spartanStage4Thresholds k))
          (fun ch4 => (tbl ch4).1))
        modify (· + calls)
        match tree? with
        | none => pure none
        | some tree =>
            let pRoot (b : Fin 2) : (i : Fin (k + 3)) → Fin (spartanStage4Thresholds k i) :=
              Fin.cons (α := fun i => Fin (spartanStage4Thresholds k i)) b
                (fun i => (⟨0, by simp only [spartanStage4Thresholds, Fin.cons_succ, ipaThresholds]; split_ifs <;> omega⟩ :
                  Fin (spartanStage4Thresholds k i.succ)))
            let alpha0 : F := tree.leaf (pRoot 0) 0
            let alpha1 : F := tree.leaf (pRoot 1) 0
            let (_, wU, eU, _, _) := tbl (tree.leaf (pRoot 0))
            let ipaExt (b : Fin 2) :=
              ipaScalarTreeExtract k rU.toArray (wU + (if b == 0 then alpha0 else alpha1) * eU)
                (fun p i => toFIpa i (tree.leaf (Fin.cons b p) i.succ))
                (fun p => let (_, _, _, z1, z2) := tbl (tree.leaf (Fin.cons b p)); (z1, z2))
            let raw := spartanStage4ScalarExtract k alpha0 alpha1 (ipaExt 0) (ipaExt 1)
            pure (some (cast (by rw [shape.ipaKeySize_eq_pow2.1]) raw)))
    let countedExtractor : ProbComp
        (Option (RelaxedR1CSWitness F ⊕ (Option (Fin shape.ipaKeySize) ⊕ Unit → F)) × Nat) := do
      let strat ← prover
      (do
        let ext1? ← sampleOneCounted strat
        match ext1? with
        | none => pure none
        | some ext1 =>
            spartanStage4DoubleCheck shape (C.rnifsOps.instU U) (C.rnifsOps.instX U)
              (FieldModel.modulus F - 1) ext1 (sampleOneCounted strat)).run 0
    Rewinding.expectedCalls countedExtractor ≤ 16 * (5 : ℝ≥0∞) ^ k ∧
    Pr{let ok ← do
         let strat ← prover
         let tau ← SampleableType.vector F shape.numRoundsX
         let rX ← SampleableType.vector F shape.numRoundsX
         let rIn ← $ᵗ F
         let rY ← SampleableType.vector F shape.numRoundsY
         let beta ← $ᵗ F
         let rU ← SampleableType.vector F k
         let ch4 ← $ᵗ ((i : Fin (k + 3)) → SpartanStage4ChallengeFamily F k i)
         pure (evalStage4 strat tau rX rIn rY beta rU ch4).1}[ok = true] ≤
      spartanInteractiveError (FieldModel.modulus F) shape +
      Pr{let ok ← do
           let (final?, _) ← countedExtractor
           pure (match final? with
             | none => false
             | some (.inl W) =>
                 (Classical.propDecidable
                   (CommitmentModel.SatRelaxedAt (C := C) shape.ipaKeySize shape.ipaKeySize
                     shape ck U W)).decide
             | some (.inr coeffs) =>
                 (Classical.propDecidable (coeffs ≠ 0 ∧
                   DiscreteLogRelation.representationEval
                     (ipaBasis (F := F) (G := G) (C := C) ck uIpa shape.ipaKeySize hck)
                     coeffs = 0)).decide)}[ok = true] := by
  intro k evalStages123 evalStage4 toFIpa sampleOneCounted countedExtractor
  let _ : Module F G := FieldModel.moduleOfOrderDvd hKey.order_dvd
  let _ : FinEnum F := FieldModel.finEnum F
  let _ : DecidableEq F := FieldModel.decEq
  let _ : ∀ i, FinEnum (SpartanStage4ChallengeFamily F k i) := finEnumSpartanStage4Challenge F k
  let _ : ∀ i, Nonempty (SpartanStage4ChallengeFamily F k i) := nonemptySpartanStage4Challenge F k
  let _ : ∀ i, SampleableType (SpartanStage4ChallengeFamily F k i) :=
    sampleableSpartanStage4Challenge F k
  let _ : ∀ i, DecidableEq (SpartanStage4ChallengeFamily F k i) :=
    fun i => (finEnumSpartanStage4Challenge F k i).decEq
  let _ : SampleableType ((i : Fin (k + 3)) → SpartanStage4ChallengeFamily F k i) :=
    SampleableType.piOfFintype (SpartanStage4ChallengeFamily F k)
  let _ : Fintype ((i : Fin (k + 3)) → SpartanStage4ChallengeFamily F k i) := inferInstance
  have hFCard : Fintype.card F = FieldModel.modulus F := by
    rw [← @FinEnum.card_eq_fintypeCard F (FieldModel.finEnum F)]; rfl
  have hMpos : 1 ≤ FieldModel.modulus F := by omega
  have hkPow := R1CSShape.ipaKeySize_eq_pow2 shape
  let Ch6 := Vector F shape.numRoundsX × Vector F shape.numRoundsX × F ×
    Vector F shape.numRoundsY × F × Vector F k
  let mx6 : ProbComp Ch6 := do
    let tau ← SampleableType.vector F shape.numRoundsX
    let rX ← SampleableType.vector F shape.numRoundsX
    let rIn ← $ᵗ F
    let rY ← SampleableType.vector F shape.numRoundsY
    let beta ← $ᵗ F
    let rU ← SampleableType.vector F k
    pure (tau, rX, rIn, rY, beta, rU)
  let extractTree := fun (strat : _) (ch6 : Ch6)
      (tree : Rewinding.VecTree (SpartanStage4ChallengeFamily F k) (spartanStage4Thresholds k)) =>
    let (tau, rX, rIn, rY, beta, rU) := ch6
    let pRoot (b : Fin 2) : (i : Fin (k + 3)) → Fin (spartanStage4Thresholds k i) :=
      Fin.cons (α := fun i => Fin (spartanStage4Thresholds k i)) b
        (fun i => (⟨0, by simp only [spartanStage4Thresholds, Fin.cons_succ, ipaThresholds]; split_ifs <;> omega⟩ :
          Fin (spartanStage4Thresholds k i.succ)))
    let alpha0 : F := tree.leaf (pRoot 0) 0
    let alpha1 : F := tree.leaf (pRoot 1) 0
    let (_, wU, eU, _, _) := evalStage4 strat tau rX rIn rY beta rU (tree.leaf (pRoot 0))
    let ipaExt (b : Fin 2) :=
      ipaScalarTreeExtract k rU.toArray (wU + (if b == 0 then alpha0 else alpha1) * eU)
        (fun p i => toFIpa i (tree.leaf (Fin.cons b p) i.succ))
        (fun p => let (_, _, _, z1, z2) := evalStage4 strat tau rX rIn rY beta rU (tree.leaf (Fin.cons b p)); (z1, z2))
    (cast (by rw [shape.ipaKeySize_eq_pow2.1])
      (spartanStage4ScalarExtract k alpha0 alpha1 (ipaExt 0) (ipaExt 1)) :
      RelaxedR1CSWitness F ⊕ (Option (Fin shape.ipaKeySize) ⊕ Unit → F))
  let GoodOut : RelaxedR1CSWitness F ⊕ (Option (Fin shape.ipaKeySize) ⊕ Unit → F) → Prop :=
    SpartanDoubleCheckOutGood hKey uIpa shape hck U
  let Good : Option (RelaxedR1CSWitness F ⊕ (Option (Fin shape.ipaKeySize) ⊕ Unit → F)) → Prop :=
    SpartanDoubleCheckGood hKey uIpa shape hck U
  let ε123 : ℝ≥0∞ :=
    ((4 * shape.numRoundsX + 2 * shape.numRoundsY + 2 * shape.numRoundsK + 3 : Nat) : ℝ≥0∞) /
      (FieldModel.modulus F : ℝ≥0∞)
  have hSampleRun : ∀ strat n, (sampleOneCounted strat).run n =
      mx6 >>= fun ch6 =>
        Rewinding.runFinder
          (Rewinding.thresholdFinder (SpartanStage4ChallengeFamily F k) (spartanStage4Thresholds k))
          (fun ch4 => (evalStage4 strat ch6.1 ch6.2.1 ch6.2.2.1 ch6.2.2.2.1 ch6.2.2.2.2.1 ch6.2.2.2.2.2 ch4).1) >>=
          fun tc => pure (Option.map (extractTree strat ch6) tc.1, n + tc.2) := by
    intro strat n
    dsimp only [sampleOneCounted, mx6]
    simp only [stateT_lift_run_bind, stateT_modify_run_bind, bind_assoc, pure_bind]
    congr 1; funext tau; congr 1; funext rX; congr 1; funext rIn; congr 1; funext rY
    congr 1; funext beta; congr 1; funext rU; congr 1; funext tc
    cases tc.1 <;> rfl
  have hShift : ∀ strat n, (sampleOneCounted strat).run n =
      (fun z : Option _ × Nat => (z.1, n + z.2)) <$> (sampleOneCounted strat).run 0 := by
    intro strat n
    rw [hSampleRun strat n, hSampleRun strat 0]
    simp only [← bind_pure_comp, bind_assoc, pure_bind, zero_add]
  have hSampleExp : ∀ strat,
      Rewinding.expectedCalls ((sampleOneCounted strat).run 0) ≤ 8 * (5 : ℝ≥0∞) ^ k := by
    intro strat
    rw [hSampleRun strat 0]
    refine expectedCalls_bind_le_const mx6 _ fun ch6 => ?_
    have hMap :
        (Rewinding.runFinder
          (Rewinding.thresholdFinder (SpartanStage4ChallengeFamily F k) (spartanStage4Thresholds k))
          (fun ch4 => (evalStage4 strat ch6.1 ch6.2.1 ch6.2.2.1 ch6.2.2.2.1 ch6.2.2.2.2.1 ch6.2.2.2.2.2 ch4).1) >>=
            fun tc => pure (Option.map (extractTree strat ch6) tc.1, 0 + tc.2)) =
        (fun tc => (Option.map (extractTree strat ch6) tc.1, tc.2)) <$>
          Rewinding.runFinder
            (Rewinding.thresholdFinder (SpartanStage4ChallengeFamily F k) (spartanStage4Thresholds k))
            (fun ch4 => (evalStage4 strat ch6.1 ch6.2.1 ch6.2.2.1 ch6.2.2.2.1 ch6.2.2.2.2.1 ch6.2.2.2.2.2 ch4).1) := by
      simp only [zero_add, ← bind_pure_comp]
    rw [hMap, Rewinding.expectedCalls_map_output]
    exact (Rewinding.expectedCalls_thresholdFinder (SpartanStage4ChallengeFamily F k)
      (spartanStage4Thresholds k) _).trans (spartanStage4_prod_thresholds k).le
  have hTreeSound : ∀ strat (ch6 : Ch6)
      (tree : Rewinding.VecTree (SpartanStage4ChallengeFamily F k) (spartanStage4Thresholds k)),
      tree.IsStructured (fun _ ch => Function.Injective ch) →
      (∀ path, (evalStage4 strat ch6.1 ch6.2.1 ch6.2.2.1 ch6.2.2.2.1 ch6.2.2.2.2.1 ch6.2.2.2.2.2 (tree.leaf path)).1 = true) →
      match extractTree strat ch6 tree with
      | .inl W =>
          W.W.size = shape.ipaKeySize ∧ W.E.size = shape.ipaKeySize ∧
          C.rnifsOps.instCommW U = C.commitBlindedAffine ck W.W W.rW ∧
          C.rnifsOps.instCommE U = C.commitBlindedAffine ck W.E W.rE ∧
          (evalStages123 strat ch6.1 ch6.2.1 ch6.2.2.1 ch6.2.2.2.1 ch6.2.2.2.2.1 ch6.2.2.2.2.2).1 = true ∧
          (evalStages123 strat ch6.1 ch6.2.1 ch6.2.2.1 ch6.2.2.2.1 ch6.2.2.2.2.1 ch6.2.2.2.2.2).2.1 =
            MLE.eval W.W ch6.2.2.2.2.2.toArray ∧
          (evalStages123 strat ch6.1 ch6.2.1 ch6.2.2.1 ch6.2.2.2.1 ch6.2.2.2.2.1 ch6.2.2.2.2.2).2.2 =
            MLE.eval W.E ch6.2.2.2.2.2.toArray
      | .inr coeffs =>
          coeffs ≠ 0 ∧
          DiscreteLogRelation.representationEval
            (ipaBasis (F := F) (G := G) (C := C) ck uIpa shape.ipaKeySize hck) coeffs = 0 := by
    intro strat ch6 tree hStruct hAcc
    rcases ch6 with ⟨tau, rX, rIn, rY, beta, rU⟩
    rcases strat with ⟨pOut, pOutEv, pIn, pInVW, pBat, pBatEv, prvLR, prvS, prvResp⟩
    exact spartanStage4Tree_sound_generic hKey uIpa huIpa shape hk62 hck hUS hCard U hcwOn hceOn rU
      (evalStages123 (pOut, pOutEv, pIn, pInVW, pBat, pBatEv, prvLR, prvS, prvResp) tau rX rIn rY beta rU).1
      (evalStages123 (pOut, pOutEv, pIn, pInVW, pBat, pBatEv, prvLR, prvS, prvResp) tau rX rIn rY beta rU).2.1
      (evalStages123 (pOut, pOutEv, pIn, pInVW, pBat, pBatEv, prvLR, prvS, prvResp) tau rX rIn rY beta rU).2.2
      (prvLR tau rX rIn rY beta rU) (prvS tau rX rIn rY beta rU) (prvResp tau rX rIn rY beta rU)
      tree hStruct hAcc
  have hSampleSupport : ∀ strat z, z ∈ support ((sampleOneCounted strat).run 0) →
      ∀ ext, z.1 = some ext →
      match ext with
      | .inl W =>
          W.W.size = shape.ipaKeySize ∧ W.E.size = shape.ipaKeySize ∧
          C.rnifsOps.instCommW U = C.commitBlindedAffine ck W.W W.rW ∧
          C.rnifsOps.instCommE U = C.commitBlindedAffine ck W.E W.rE
      | .inr coeffs => GoodOut (.inr coeffs) := by
    intro strat z hz ext hzx
    rw [hSampleRun strat 0] at hz
    simp only [support_bind, Set.mem_iUnion, exists_prop] at hz
    rcases hz with ⟨ch6, _, tc, htc, hzEq⟩
    simp only [support_pure, Set.mem_singleton_iff] at hzEq
    subst hzEq
    simp only at hzx
    cases htc1 : tc.1 with
    | none => simp [htc1] at hzx
    | some tree =>
      rw [htc1] at hzx
      simp only [Option.map_some, Option.some.injEq] at hzx
      obtain ⟨hStruct, hAcc⟩ := Rewinding.thresholdFinder_sound (SpartanStage4ChallengeFamily F k)
        (spartanStage4Thresholds k) _ tc htc tree htc1
      have hSound := hTreeSound strat ch6 tree hStruct hAcc
      rw [hzx] at hSound
      cases ext with
      | inl W => exact ⟨hSound.1, hSound.2.1, hSound.2.2.1, hSound.2.2.2.1⟩
      | inr coeffs => exact hSound
  have hSampleWitPr : ∀ strat (W : RelaxedR1CSWitness F),
      W.W.size = shape.ipaKeySize → W.E.size = shape.ipaKeySize →
      C.rnifsOps.instCommW U = C.commitBlindedAffine ck W.W W.rW →
      C.rnifsOps.instCommE U = C.commitBlindedAffine ck W.E W.rE →
      ¬ CommitmentModel.SatRelaxedAt (C := C) shape.ipaKeySize shape.ipaKeySize shape ck U W →
      Pr{let z ← (sampleOneCounted strat).run 0}[z.1 = some (.inl W)] ≤ ε123 := by
    intro strat W hwSz heSz hcw hce hNotSat
    rcases strat with ⟨pOut, pOutEv, pIn, pInVW, pBat, pBatEv, prvLR, prvS, prvResp⟩
    let check123 : Ch6 → Bool := fun ch6 =>
      let (tau, rX, rIn, rY, beta, rU) := ch6
      let u := C.rnifsOps.instU U; let x := C.rnifsOps.instX U
      let (vA, vB, vC, vE) := pOutEv tau rX
      let eOuter := (List.finRange shape.numRoundsX).foldl
        (fun cl j => (pOut tau j (fun i => rX[i.val]'(lt_trans i.isLt j.isLt))).eval cl rX[j.val]) 0
      let ok1 := eOuter == EqPoly.eval tau.toArray rX.toArray * (vA * vB - u * vC - vE)
      let sIn0 := vA + rIn * vB + rIn * rIn * vC
      let eInner := (List.finRange shape.numRoundsY).foldl
        (fun cl j => (pIn tau rX rIn j (fun i => rY[i.val]'(lt_trans i.isLt j.isLt))).eval cl rY[j.val]) sIn0
      let vW := pInVW tau rX rIn rY
      let rY0 := rY.toArray.getD 0 0; let r'Y := rY.toArray.extract 1 shape.numRoundsY
      let (eA, eB, eC) := MLE.evalSparseABC shape rX.toArray rY.toArray
      let vUX := MLE.evalUX u x r'Y
      let ok2 := eInner == (eA + rIn * eB + rIn * rIn * eC) * ((1 - rY0) * vW + rY0 * vUX)
      let eBatch := (List.finRange shape.numRoundsK).foldl
        (fun cl j => (pBat tau rX rIn rY beta j (fun i => rU[i.val]'(lt_trans i.isLt j.isLt))).eval cl rU[j.val])
        (vW + beta * vE)
      let wU := MLE.eval W.W rU.toArray; let eU := MLE.eval W.E rU.toArray
      let rHatW := MLE.liftPointMSB shape.numRoundsK r'Y
      let rHatE := MLE.liftPointMSB shape.numRoundsK rX.toArray
      let ok3 := eBatch == wU * EqPoly.eval rHatW rU.toArray + beta * eU * EqPoly.eval rHatE rU.toArray
      ok1 && ok2 && ok3
    have hSharp : Pr{let ch6 ← mx6}[check123 ch6 = true] ≤ ε123 := by
      simpa only [mx6, check123, bind_assoc, pure_bind, prEvent_norm] using
        spartan_stages123_sharp_bound hFCard hKey shape hwf U hx hck W hwSz heSz hcw hce hNotSat
          pOut pOutEv pIn pInVW pBat
    let : MeasurableSpace Ch6 := ⊤
    rw [hSampleRun (pOut, pOutEv, pIn, pInVW, pBat, pBatEv, prvLR, prvS, prvResp) 0,
      prEvent_bind_eq_lintegral_of_discrete]
    calc
      (∫⁻ ch6, Pr{let z ←
          (Rewinding.runFinder
            (Rewinding.thresholdFinder (SpartanStage4ChallengeFamily F k) (spartanStage4Thresholds k))
            (fun ch4 => (evalStage4 (pOut, pOutEv, pIn, pInVW, pBat, pBatEv, prvLR, prvS, prvResp)
              ch6.1 ch6.2.1 ch6.2.2.1 ch6.2.2.2.1 ch6.2.2.2.2.1 ch6.2.2.2.2.2 ch4).1) >>=
            fun tc => pure (Option.map (extractTree (pOut, pOutEv, pIn, pInVW, pBat, pBatEv, prvLR, prvS, prvResp) ch6) tc.1, 0 + tc.2))}[z.1 = some (.inl W)] ∂𝒟[mx6]) ≤
        ∫⁻ ch6, (if check123 ch6 = true then (1 : ℝ≥0∞) else 0) ∂𝒟[mx6] := by
          refine MeasureTheory.lintegral_mono fun ch6 => ?_
          rcases ch6 with ⟨tau, rX, rIn, rY, beta, rU⟩
          by_cases hc : check123 (tau, rX, rIn, rY, beta, rU) = true
          · simp only [hc, ite_true]
            exact prEvent_le_one _
          · simp only [hc]
            have hZero :
                ∀ tc ∈ support (Rewinding.runFinder
                  (Rewinding.thresholdFinder (SpartanStage4ChallengeFamily F k) (spartanStage4Thresholds k))
                  (fun ch4 => (evalStage4 (pOut, pOutEv, pIn, pInVW, pBat, pBatEv, prvLR, prvS, prvResp)
                    tau rX rIn rY beta rU ch4).1)),
                  Option.map (extractTree (pOut, pOutEv, pIn, pInVW, pBat, pBatEv, prvLR, prvS, prvResp)
                    (tau, rX, rIn, rY, beta, rU)) tc.1 ≠ some (.inl W) := by
              intro tc htc hMap
              cases htc1 : tc.1 with
              | none => simp [htc1] at hMap
              | some tree =>
                rw [htc1] at hMap
                simp only [Option.map_some, Option.some.injEq] at hMap
                obtain ⟨hStruct, hAcc⟩ := Rewinding.thresholdFinder_sound (SpartanStage4ChallengeFamily F k)
                  (spartanStage4Thresholds k) _ tc htc tree htc1
                have hSound := hTreeSound (pOut, pOutEv, pIn, pInVW, pBat, pBatEv, prvLR, prvS, prvResp)
                  (tau, rX, rIn, rY, beta, rU) tree hStruct hAcc
                rw [hMap] at hSound
                rcases hSound with ⟨_, _, _, _, h123, hwU, heU⟩
                dsimp only [evalStages123] at h123 hwU heU
                apply hc
                dsimp only [check123]
                simpa only [← hwU, ← heU] using h123
            exact (prEvent_bind_eq_zero_of_support _ _ _ fun tc htc => by
              simp [hZero tc htc]).le
      _ = Pr{let ch6 ← mx6}[check123 ch6 = true] := by
          rw [lintegral_ite_const_evalDist mx6 (fun ch6 => check123 ch6 = true) 1, one_mul]
      _ ≤ ε123 := hSharp
  let runStrat := fun strat =>
    (do
      let ext1? ← sampleOneCounted strat
      match ext1? with
      | none => pure none
      | some ext1 =>
          spartanStage4DoubleCheck shape (C.rnifsOps.instU U) (C.rnifsOps.instX U)
            (FieldModel.modulus F - 1) ext1 (sampleOneCounted strat)).run 0
  refine ⟨?_, ?_⟩
  · -- Part 1: Expected calls ≤ 16 * 5 ^ k
    refine expectedCalls_bind_le_const prover _ fun strat => ?_
    calc
      Rewinding.expectedCalls (runStrat strat) ≤
          2 * Rewinding.expectedCalls ((sampleOneCounted strat).run 0) :=
        spartanDoubleCheck_expectedCalls_le shape (C.rnifsOps.instU U) (C.rnifsOps.instX U)
          (FieldModel.modulus F - 1) (sampleOneCounted strat) (hShift strat)
      _ ≤ 2 * (8 * (5 : ℝ≥0∞) ^ k) := mul_le_mul_of_nonneg_left (hSampleExp strat) zero_le
      _ = 16 * (5 : ℝ≥0∞) ^ k := by ring
  · -- Part 2: Knowledge extraction soundness probability
    let goodBool : Option (RelaxedR1CSWitness F ⊕ (Option (Fin shape.ipaKeySize) ⊕ Unit → F)) → Bool :=
      fun
      | none => false
      | some (.inl W) =>
          (Classical.propDecidable
            (CommitmentModel.SatRelaxedAt (C := C) shape.ipaKeySize shape.ipaKeySize shape ck U W)).decide
      | some (.inr coeffs) =>
          (Classical.propDecidable (coeffs ≠ 0 ∧
            DiscreteLogRelation.representationEval
              (ipaBasis (F := F) (G := G) (C := C) ck uIpa shape.ipaKeySize hck) coeffs = 0)).decide
    have hGoalRewrite :
        (do
          let (final?, _) ← countedExtractor
          pure (goodBool final?)) =
        (prover >>= fun strat => do
          let (final?, _) ← runStrat strat
          pure (goodBool final?)) := by
      dsimp only [countedExtractor, runStrat]
      rw [bind_assoc]
      rfl
    have hAccRewrite :
        Pr{let ok ← do
             let strat ← prover
             let tau ← SampleableType.vector F shape.numRoundsX
             let rX ← SampleableType.vector F shape.numRoundsX
             let rIn ← $ᵗ F
             let rY ← SampleableType.vector F shape.numRoundsY
             let beta ← $ᵗ F
             let rU ← SampleableType.vector F k
             let ch4 ← $ᵗ ((i : Fin (k + 3)) → SpartanStage4ChallengeFamily F k i)
             pure (evalStage4 strat tau rX rIn rY beta rU ch4).1}[ok = true] =
        Pr{let ok ← (prover >>= fun strat =>
          mx6 >>= fun ch6 => do
            let ch4 ← $ᵗ ((i : Fin (k + 3)) → SpartanStage4ChallengeFamily F k i)
            pure (evalStage4 strat ch6.1 ch6.2.1 ch6.2.2.1 ch6.2.2.2.1 ch6.2.2.2.2.1 ch6.2.2.2.2.2 ch4).1)}[ok = true] := by
      congr 1
      conv_rhs => rw [← bind_pure_comp (m := ProbComp)]
      dsimp only [mx6]
      rw [bind_assoc]; congr 1; funext strat
      rw [bind_assoc, bind_assoc]; congr 1; funext tau
      rw [bind_assoc]; congr 1; funext rX
      rw [bind_assoc]; congr 1; funext rIn
      rw [bind_assoc]; congr 1; funext rY
      rw [bind_assoc]; congr 1; funext beta
      rw [bind_assoc]; congr 1; funext rU
      rw [pure_bind, bind_assoc]; rfl
    have hGoalEq :
        Pr{let ok ← do
            let (final?, _) ← countedExtractor
            pure (match final? with
              | none => false
              | some (.inl W) =>
                  (Classical.propDecidable
                    (CommitmentModel.SatRelaxedAt (C := C) shape.ipaKeySize shape.ipaKeySize shape ck U W)).decide
              | some (.inr coeffs) =>
                  (Classical.propDecidable (coeffs ≠ 0 ∧
                    DiscreteLogRelation.representationEval
                      (ipaBasis (F := F) (G := G) (C := C) ck uIpa shape.ipaKeySize hck) coeffs = 0)).decide)}[ok = true] =
        Pr{let ok ← (do let (final?, _) ← countedExtractor; pure (goodBool final?))}[ok = true] := by
      congr 1
      conv_rhs => rw [← bind_pure_comp (m := ProbComp), bind_assoc]
    rw [hAccRewrite, hGoalEq, hGoalRewrite]
    refine prEvent_bind_le_add_prEvent_of_forall prover _ _ _ _ fun strat => ?_
    let s := Pr{let z ← (sampleOneCounted strat).run 0}[z.1.isSome]
    have hStage4Acc :
        Pr{let ok ← (mx6 >>= fun ch6 => do
            let ch4 ← $ᵗ ((i : Fin (k + 3)) → SpartanStage4ChallengeFamily F k i)
            pure (evalStage4 strat ch6.1 ch6.2.1 ch6.2.2.1 ch6.2.2.2.1 ch6.2.2.2.2.1 ch6.2.2.2.2.2 ch4).1)}[ok = true] ≤
          ((1 : Nat) : ℝ≥0∞) / (FieldModel.modulus F : ℝ≥0∞) +
            ipaInteractiveError (FieldModel.modulus F) k + s :=
      spartanStage4Acc_le hCard k mx6 (sampleOneCounted strat)
        (fun ch6 ch4 => (evalStage4 strat ch6.1 ch6.2.1 ch6.2.2.1 ch6.2.2.2.1 ch6.2.2.2.2.1 ch6.2.2.2.2.2 ch4).1)
        (extractTree strat) (hSampleRun strat 0)
    have hGoodEq :
        Pr{let ok ← (do let (final?, _) ← runStrat strat; pure (goodBool final?))}[ok = true] =
        Pr{let z ← runStrat strat}[Good z.1] := by
      have hMap :
          (do let (final?, _) ← runStrat strat; pure (goodBool final?)) =
          (fun z : Option (RelaxedR1CSWitness F ⊕ (Option (Fin shape.ipaKeySize) ⊕ Unit → F)) × Nat =>
            goodBool z.1) <$> runStrat strat := by
        rw [← bind_pure_comp (m := ProbComp)]
      rw [hMap, prEvent_map]
      refine prEvent_congr _ _ _ fun z => by
        cases z.1 with
        | none => simp [goodBool, Good, SpartanDoubleCheckGood]
        | some ext =>
          cases ext with
          | inl W => simp [goodBool, Good, SpartanDoubleCheckGood, SpartanDoubleCheckOutGood]
          | inr coeffs => simp [goodBool, Good, SpartanDoubleCheckGood, SpartanDoubleCheckOutGood]
    have hDoubleSound : s ≤ ((1 : Nat) : ℝ≥0∞) / (FieldModel.modulus F : ℝ≥0∞) + ε123 +
        Pr{let z ← runStrat strat}[Good z.1] :=
      spartanDoubleCheck_sound hKey uIpa shape hck U hMpos (sampleOneCounted strat) (hShift strat)
        ε123 (hSampleSupport strat) (hSampleWitPr strat)
    have hErrSum :
        ((1 : Nat) : ℝ≥0∞) / (FieldModel.modulus F : ℝ≥0∞) +
          ipaInteractiveError (FieldModel.modulus F) k +
          (((1 : Nat) : ℝ≥0∞) / (FieldModel.modulus F : ℝ≥0∞) + ε123) =
        spartanInteractiveError (FieldModel.modulus F) shape :=
      spartanStage4_errSum shape
    rw [hGoodEq]
    calc
      Pr{let ok ← (mx6 >>= fun ch6 => do
          let ch4 ← $ᵗ ((i : Fin (k + 3)) → SpartanStage4ChallengeFamily F k i)
          pure (evalStage4 strat ch6.1 ch6.2.1 ch6.2.2.1 ch6.2.2.2.1 ch6.2.2.2.2.1 ch6.2.2.2.2.2 ch4).1)}[ok = true] ≤
        ((1 : Nat) : ℝ≥0∞) / (FieldModel.modulus F : ℝ≥0∞) +
          ipaInteractiveError (FieldModel.modulus F) k + s := hStage4Acc
      _ ≤ ((1 : Nat) : ℝ≥0∞) / (FieldModel.modulus F : ℝ≥0∞) +
          ipaInteractiveError (FieldModel.modulus F) k +
          (((1 : Nat) : ℝ≥0∞) / (FieldModel.modulus F : ℝ≥0∞) + ε123 +
            Pr{let z ← runStrat strat}[Good z.1]) := add_le_add le_rfl hDoubleSound
      _ = spartanInteractiveError (FieldModel.modulus F) shape +
          Pr{let z ← runStrat strat}[Good z.1] := by
        rw [← add_assoc, hErrSum]

/-- Pure Sumcheck round generator on explicit challenges `rs : Array F` (used by `simCompressionBranch`
for deterministic Stages 1–3 Sumcheck polynomial computation on simulated `(wStar, eStar, uStar, xStar)`). -/
def evalSumcheckRoundsAtChallenges {F P S : Type} [Zero F]
    (roundPoly : S → Nat → P) (bindState : S → F → S)
    (numRounds j : Nat) (rs : Array F) (state : S) (polys : Array P) :
    Array P × S :=
  if _hj : j < numRounds then
    let half := 2 ^ (numRounds - 1 - j)
    let p := roundPoly state half
    let rj := rs.getD j 0
    evalSumcheckRoundsAtChallenges roundPoly bindState numRounds (j + 1)
      rs (bindState state rj) (polys.push p)
  else
    (polys, state)
termination_by numRounds - j

/-- **Computable Witness-Free Interactive Compression-Branch Simulator (`RelaxedNIFS + Spartan + IPA`,
`D19` Layer A)**:
given **only** `(rnifsOps, ipaOps, commitBlindedAffine, ckH, commitChecked, shape, ck, uIpa, U1)`
and verifier challenges `(ρ, tau, rX, rIn, rY, beta, rU, alpha, wIpa, usIpa, cIpa)` (taking **zero**
witness `W1`!), simulates `(RelaxedNIFSProof, RelaxedR1CSSNARK)` with **exact `=ᵈ` (`PerfectHVZK`,
`ζ_zk = 0`)**! -/
def simCompressionBranchInteractive
    {F Comm Jac CK RelInst : Type}
    [PrimeField F] [TranscriptField F] [SampleableType F]
    (rnifsOps : RelaxedNIFSOps F Comm Jac CK RelInst)
    (ipaOps : IPACurveOps Comm Jac F)
    (commitBlindedAffine : CK → Array F → F → Comm)
    (ckH : CK → Comm)
    (commitChecked : CK → Array F → Except String Jac)
    (shape : R1CSShape F) (ck : CK) (uIpa : Comm) (U1 : RelInst)
    (ρ : F) (tau rX : Array F) (rIn : F) (rY : Array F) (beta : F) (rU : Array F)
    (alpha wIpa : F) (usIpa : Array F) (cIpa : F) :
    ProbComp (RelaxedNIFSProof RelInst Comm × RelaxedR1CSSNARK Comm F) := do
  let wStarV ← SampleableType.vector F shape.numAux
  let uStarVal ← $ᵗ F
  let xStarV ← SampleableType.vector F shape.numPub
  let rWSim ← $ᵗ F; let rESim ← $ᵗ F; let rTSim ← $ᵗ F
  let wStar := wStarV.toArray; let xStar := xStarV.toArray
  let ρInv := ρ⁻¹
  let uRandS := ρInv * (uStarVal - rnifsOps.instU U1)
  let xRandS := Array.ofFn (n := shape.numPub) fun i =>
    ρInv * (xStarV[i.val] - (rnifsOps.instX U1).getD i.val 0)
  let uRand := rnifsOps.mkInst
    (commitBlindedAffine ck #[] rWSim)
    (commitBlindedAffine ck #[] rESim) uRandS xRandS
  let commT := commitBlindedAffine ck #[] rTSim
  let uStarInst := RelaxedNIFSCore.foldInstance rnifsOps U1 uRand commT ρ
  let eStar := rnifsOps.computeRandE shape uStarVal
    (R1CSShape.assembleRelaxed wStar uStarVal xStar)
  let sX := shape.numRoundsX; let sY := shape.numRoundsY; let k := shape.numRoundsK
  let abc := shape.mulVecABC (R1CSShape.assembleRelaxed wStar uStarVal xStar)
  let (outerPolys, (_, aF, bF, cF, eF)) := evalSumcheckRoundsAtChallenges
    (fun (cq, ca, cb, cc, ce) half =>
      let (y0, y1, y2, y3) := Sumcheck.outerRoundEvals cq ca cb cc ce uStarVal half 0 0 0 0 0
      UniPolyDeg3.fromEvals y0 y1 y2 y3)
    (fun (cq, ca, cb, cc, ce) rj =>
      (MLE.bindFirst cq rj, MLE.bindFirst ca rj, MLE.bindFirst cb rj,
       MLE.bindFirst cc rj, MLE.bindFirst ce rj))
    sX 0 rX
    (EqPoly.evals tau, MLE.padPow2Zero abc.1 shape.paddedCons,
     MLE.padPow2Zero abc.2.1 shape.paddedCons, MLE.padPow2Zero abc.2.2 shape.paddedCons,
     MLE.padPow2Zero eStar shape.paddedCons)
    (Array.emptyWithCapacity sX)
  let vA := aF.getD 0 0; let vB := bF.getD 0 0; let vC := cF.getD 0 0; let vE := eF.getD 0 0
  let (innerPolys, _) := evalSumcheckRoundsAtChallenges
    (fun (curA, curB) half =>
      let (y0, y1, y2) := Sumcheck.productRoundEvals curA curB half 0 0 0 0
      UniPolyDeg2.fromEvals y0 y1 y2)
    (fun (curA, curB) rj => (MLE.bindFirst curA rj, MLE.bindFirst curB rj))
    sY 0 rY
    (MLE.buildBoundMatrixRowComb shape (EqPoly.evals rX) rIn,
     MLE.assembleSplitZ shape wStar uStarVal xStar)
    (Array.emptyWithCapacity sY)
  let r'Y := rY.extract 1 rY.size
  let vW := MLE.eval (MLE.padPow2Zero wStar shape.paddedVarsHalf) r'Y
  let wPadK := MLE.padPow2Zero wStar shape.ipaKeySize
  let ePadK := MLE.padPow2Zero eStar shape.ipaKeySize
  let (batchPolys, (wF, eF', _, _)) := evalSumcheckRoundsAtChallenges
    (fun (cw, ce, cbW, cbE) half =>
      let (y0, y1, y2) := Sumcheck.batchRoundEvals cw ce cbW cbE beta half 0 0 0 0
      UniPolyDeg2.fromEvals y0 y1 y2)
    (fun (cw, ce, cbW, cbE) rj =>
      (MLE.bindFirst cw rj, MLE.bindFirst ce rj, MLE.bindFirst cbW rj, MLE.bindFirst cbE rj))
    k 0 rU
    (wPadK, ePadK, EqPoly.evals (MLE.liftPointMSB k r'Y), EqPoly.evals (MLE.liftPointMSB k rX))
    (Array.emptyWithCapacity k)
  let wU := wF.getD 0 0; let eU := eF'.getD 0 0
  let cComb := SpartanCore.combineCommitments ipaOps
    (rnifsOps.instCommW uStarInst) (rnifsOps.instCommE uStarInst) alpha
  let ipaPrf ← simIPAInteractive ipaOps (ckH ck) uIpa cComb (commitChecked ck)
    rU (wU + alpha * eU) wIpa usIpa cIpa
  let rnPrf : RelaxedNIFSProof RelInst Comm := ⟨uRand, commT⟩
  let spPrf : RelaxedR1CSSNARK Comm F :=
    ⟨⟨outerPolys⟩, vA, vB, vC, vE, ⟨innerPolys⟩, vW, ⟨batchPolys⟩, wU, eU, ipaPrf⟩
  pure (rnPrf, spPrf)

/-- Pure interactive `RelaxedNIFS + Spartan + IPA` branch prover at fixed verifier challenges,
mirroring the honest compression branch over `RandomRelaxedSeed` and `IPARandomness`.

Like `realIPAInteractive`, this is a proof-side mirror: its agreement with the runtime compression
branch at the same challenges is not stated in this module. -/
def realCompressionBranchInteractive
    {F Comm Jac CK RelInst : Type} [PrimeField F] [TranscriptField F]
    (rnifsOps : RelaxedNIFSOps F Comm Jac CK RelInst)
    (ipaOps : IPACurveOps Comm Jac F)
    (commitBlindedAffine : CK → Array F → F → Comm)
    (ckGens : CK → Array Comm) (ckH : CK → Comm)
    (shape : R1CSShape F) (ck : CK) (uIpa : Comm)
    (U1 : RelInst) (W1 : RelaxedR1CSWitness F)
    (rnd : RandomRelaxedSeed F) (ipaRand : IPARandomness F)
    (ρ : F) (tau rX : Array F) (rIn : F) (rY : Array F) (beta : F) (rU : Array F)
    (alpha wIpa : F) (usIpa : Array F) (cIpa : F) :
    RelaxedNIFSProof RelInst Comm × RelaxedR1CSSNARK Comm F :=
  let zRand := R1CSShape.assembleRelaxed rnd.W rnd.u rnd.x
  let eRand := rnifsOps.computeRandE shape rnd.u zRand
  let uRand := rnifsOps.mkInst
    (commitBlindedAffine ck rnd.W rnd.rW)
    (commitBlindedAffine ck eRand rnd.rE) rnd.u rnd.x
  let wRand : RelaxedR1CSWitness F := ⟨rnd.W, eRand, rnd.rW, rnd.rE⟩
  let z1 := R1CSShape.assembleRelaxed W1.W (rnifsOps.instU U1) (rnifsOps.instX U1)
  let tVec := rnifsOps.computeCrossTermFast shape (rnifsOps.instU U1) rnd.u z1 zRand
  let commT := commitBlindedAffine ck tVec rnd.rT
  let uStar := RelaxedNIFSCore.foldInstance rnifsOps U1 uRand commT ρ
  let wStar := RelaxedNIFSCore.foldWitness W1 wRand tVec rnd.rT ρ
  let u := rnifsOps.instU uStar; let x := rnifsOps.instX uStar
  let sX := shape.numRoundsX; let sY := shape.numRoundsY; let k := shape.numRoundsK
  let abc := shape.mulVecABC (R1CSShape.assembleRelaxed wStar.W u x)
  let (outerPolys, (_, aF, bF, cF, eF)) := evalSumcheckRoundsAtChallenges
    (fun (cq, ca, cb, cc, ce) half =>
      let (y0, y1, y2, y3) := Sumcheck.outerRoundEvals cq ca cb cc ce u half 0 0 0 0 0
      UniPolyDeg3.fromEvals y0 y1 y2 y3)
    (fun (cq, ca, cb, cc, ce) rj =>
      (MLE.bindFirst cq rj, MLE.bindFirst ca rj, MLE.bindFirst cb rj,
       MLE.bindFirst cc rj, MLE.bindFirst ce rj))
    sX 0 rX
    (EqPoly.evals tau, MLE.padPow2Zero abc.1 shape.paddedCons,
     MLE.padPow2Zero abc.2.1 shape.paddedCons, MLE.padPow2Zero abc.2.2 shape.paddedCons,
     MLE.padPow2Zero wStar.E shape.paddedCons)
    (Array.emptyWithCapacity sX)
  let vA := aF.getD 0 0; let vB := bF.getD 0 0; let vC := cF.getD 0 0; let vE := eF.getD 0 0
  let (innerPolys, _) := evalSumcheckRoundsAtChallenges
    (fun (curA, curB) half =>
      let (y0, y1, y2) := Sumcheck.productRoundEvals curA curB half 0 0 0 0
      UniPolyDeg2.fromEvals y0 y1 y2)
    (fun (curA, curB) rj => (MLE.bindFirst curA rj, MLE.bindFirst curB rj))
    sY 0 rY
    (MLE.buildBoundMatrixRowComb shape (EqPoly.evals rX) rIn,
     MLE.assembleSplitZ shape wStar.W u x)
    (Array.emptyWithCapacity sY)
  let r'Y := rY.extract 1 rY.size
  let vW := MLE.eval (MLE.padPow2Zero wStar.W shape.paddedVarsHalf) r'Y
  let wPadK := MLE.padPow2Zero wStar.W shape.ipaKeySize
  let ePadK := MLE.padPow2Zero wStar.E shape.ipaKeySize
  let (batchPolys, (wF, eF', _, _)) := evalSumcheckRoundsAtChallenges
    (fun (cw, ce, cbW, cbE) half =>
      let (y0, y1, y2) := Sumcheck.batchRoundEvals cw ce cbW cbE beta half 0 0 0 0
      UniPolyDeg2.fromEvals y0 y1 y2)
    (fun (cw, ce, cbW, cbE) rj =>
      (MLE.bindFirst cw rj, MLE.bindFirst ce rj, MLE.bindFirst cbW rj, MLE.bindFirst cbE rj))
    k 0 rU
    (wPadK, ePadK, EqPoly.evals (MLE.liftPointMSB k r'Y), EqPoly.evals (MLE.liftPointMSB k rX))
    (Array.emptyWithCapacity k)
  let wU := wF.getD 0 0; let eU := eF'.getD 0 0
  let cComb := SpartanCore.combineCommitments ipaOps
    (rnifsOps.instCommW uStar) (rnifsOps.instCommE uStar) alpha
  let ipaPrf := realIPAInteractive ipaOps uIpa (ckGens ck) (ckH ck) cComb rU
    (vecAddScaled wPadK ePadK alpha) (wStar.rW + alpha * wStar.rE) wIpa usIpa cIpa ipaRand
  (⟨uRand, commT⟩, ⟨⟨outerPolys⟩, vA, vB, vC, vE, ⟨innerPolys⟩, vW, ⟨batchPolys⟩, wU, eU, ipaPrf⟩)

private lemma evalSumcheckRoundsAtChallenges_proj_eq {F P S : Type} [FieldModel F]
    (roundPoly : S → Nat → P) (bindState : S → F → S)
    (proj : S → Array F) (hproj : ∀ s r, proj (bindState s r) = MLE.bindFirst (proj s) r)
    (v0 rs : Array F) {numRounds j : Nat} (hj : j ≤ numRounds) (hrs : numRounds ≤ rs.size)
    (s : S) (hs : proj s = Sumcheck.foldBindFirst v0 rs j) (polys : Array P) :
    proj (evalSumcheckRoundsAtChallenges roundPoly bindState numRounds j rs s polys).2 =
      Sumcheck.foldBindFirst v0 rs numRounds := by
  rw [evalSumcheckRoundsAtChallenges]
  split_ifs with hjLt
  · have hjRs : j < rs.size := lt_of_lt_of_le hjLt hrs
    refine evalSumcheckRoundsAtChallenges_proj_eq roundPoly bindState proj hproj v0 rs
      hjLt hrs (bindState s (rs.getD j 0)) ?_ _
    rw [hproj, hs]
    have hget : rs.getD j 0 = rs[j] := by simp [Array.getD, hjRs]
    rw [hget]
    simp [Sumcheck.foldBindFirst, hjRs]
  · have hjEq : j = numRounds := by omega
    subst hjEq; exact hs
termination_by numRounds - j

private lemma foldWitness_eq_fields {F : Type} [FieldModel F]
    (W1 W2 : RelaxedR1CSWitness F) (T : Array F) (rT rho : F) :
    RelaxedNIFSCore.foldWitness W1 W2 T rT rho =
      { W := vecAddScaled W1.W W2.W rho
        E := vecAddScaled (vecAddScaled W1.E T rho) W2.E (rho * rho)
        rW := W1.rW + rho * W2.rW
        rE := W1.rE + rho * rT + (rho * rho) * W2.rE } := by
  unfold RelaxedNIFSCore.foldWitness; split_ifs <;> rfl

private lemma jacAddScaled_spec'
    {F Comm Jac CK StdInst RelInst G : Type}
    [FieldModel F] [TranscriptField F] [AddCommGroup G]
    [C : LawfulCommitmentCurve F Comm Jac CK StdInst RelInst G]
    (j : Jac) (P : Comm) (s : F)
    (hj : C.isOnJac j) (hP : C.ipaOps.affineIsOnCurve P = true) :
    let j' := if (s == 0) = true then j else C.ipaOps.jacAdd j (C.ipaOps.affineScalarMul P s)
    C.isOnJac j' ∧ C.toGJ j' = C.toGJ j + (FieldModel.toNat s) • C.toG P := by
  dsimp only; split_ifs with hs
  · have hs0 : s = 0 := by simpa [beq_iff_eq] using hs
    rw [hs0, FieldModel.toNat_zero, zero_smul, add_zero]; exact ⟨hj, rfl⟩
  · exact ⟨C.jacAdd_onCurve _ _ hj (C.affineScalarMul_onCurve P s hP),
      by rw [C.jacAdd_toG _ _ hj (C.affineScalarMul_onCurve P s hP),
        C.affineScalarMul_toG P s hP]⟩

private lemma foldInstance_preserves_commitments
    {F Comm Jac CK StdInst RelInst G : Type}
    [FieldModel F] [TranscriptField F] [AddCommGroup G]
    [C : LawfulCommitmentCurve F Comm Jac CK StdInst RelInst G]
    {ck : CK} (hKey : LawfulCommitmentKey (C := C) ck)
    {U1 U2 : RelInst} {W1 W2 : RelaxedR1CSWitness F} {T : Array F} {commT : Comm} {rT rho : F}
    (hW : W1.W.size = W2.W.size) (hE1T : W1.E.size = T.size) (hE2T : T.size = W2.E.size)
    (hWle : W1.W.size ≤ (C.ckGens ck).size) (hEle : W1.E.size ≤ (C.ckGens ck).size)
    (hcW1 : C.rnifsOps.instCommW U1 = C.commitBlindedAffine ck W1.W W1.rW)
    (hcE1 : C.rnifsOps.instCommE U1 = C.commitBlindedAffine ck W1.E W1.rE)
    (hcW2 : C.rnifsOps.instCommW U2 = C.commitBlindedAffine ck W2.W W2.rW)
    (hcE2 : C.rnifsOps.instCommE U2 = C.commitBlindedAffine ck W2.E W2.rE)
    (hcT : commT = C.commitBlindedAffine ck T rT) :
    let UStar := RelaxedNIFSCore.foldInstance C.rnifsOps U1 U2 commT rho
    let WStar := RelaxedNIFSCore.foldWitness W1 W2 T rT rho
    C.rnifsOps.instCommW UStar = C.commitBlindedAffine ck WStar.W WStar.rW ∧
    C.rnifsOps.instCommE UStar = C.commitBlindedAffine ck WStar.E WStar.rE := by
  have hW1c := hcW1 ▸ hKey.commitBlindedAffine_isOnCurve W1.W W1.rW hWle
  have hE1c := hcE1 ▸ hKey.commitBlindedAffine_isOnCurve W1.E W1.rE hEle
  have hW2c := hcW2 ▸ hKey.commitBlindedAffine_isOnCurve W2.W W2.rW (hW ▸ hWle)
  have hE2c := hcE2 ▸ hKey.commitBlindedAffine_isOnCurve W2.E W2.rE (hE2T ▸ hE1T ▸ hEle)
  have hTc := hcT ▸ hKey.commitBlindedAffine_isOnCurve T rT (hE1T ▸ hEle)
  dsimp only [RelaxedNIFSCore.foldInstance]
  rw [C.rnifsOps_affineToJac, C.rnifsOps_jacAdd, C.rnifsOps_affineScalarMul,
      C.rnifsOps_batchToAffine, C.rnifsOps_affineInf, C.relCommW_mk, C.relCommE_mk,
      foldWitness_eq_fields]
  obtain ⟨hjW1, hjW2⟩ := jacAddScaled_spec' (C := C)
    (C.ipaOps.affineToJac (C.rnifsOps.instCommW U1))
    (C.rnifsOps.instCommW U2) rho (C.affineToJac_onCurve _ hW1c) hW2c
  obtain ⟨hjEb1, hjEb2⟩ := jacAddScaled_spec' (C := C)
    (C.ipaOps.affineToJac (C.rnifsOps.instCommE U1))
    commT rho (C.affineToJac_onCurve _ hE1c) hTc
  obtain ⟨hjE1, hjE2⟩ := jacAddScaled_spec' (C := C) _ (C.rnifsOps.instCommE U2)
    (rho * rho) hjEb1 hE2c
  rw [C.affineToJac_toG _ hW1c] at hjW2
  rw [C.affineToJac_toG _ hE1c] at hjEb2; rw [hjEb2] at hjE2
  let js : Array Jac :=
    #[if (rho == 0) = true then C.ipaOps.affineToJac (C.rnifsOps.instCommW U1)
      else C.ipaOps.jacAdd (C.ipaOps.affineToJac (C.rnifsOps.instCommW U1))
        (C.ipaOps.affineScalarMul (C.rnifsOps.instCommW U2) rho),
      if (rho * rho == 0) = true then
        if (rho == 0) = true then C.ipaOps.affineToJac (C.rnifsOps.instCommE U1)
        else C.ipaOps.jacAdd (C.ipaOps.affineToJac (C.rnifsOps.instCommE U1))
          (C.ipaOps.affineScalarMul commT rho)
      else C.ipaOps.jacAdd
        (if (rho == 0) = true then C.ipaOps.affineToJac (C.rnifsOps.instCommE U1)
         else C.ipaOps.jacAdd (C.ipaOps.affineToJac (C.rnifsOps.instCommE U1))
           (C.ipaOps.affineScalarMul commT rho))
        (C.ipaOps.affineScalarMul (C.rnifsOps.instCommE U2) (rho * rho))]
  have hjs_sz : js.size = 2 := rfl
  change (C.ipaOps.batchToAffine js).getD 0 C.ipaOps.affineInf = _ ∧
    (C.ipaOps.batchToAffine js).getD 1 C.ipaOps.affineInf = _
  rw [arr_getD_lt _ 0 (by rw [C.batchToAffine_size, hjs_sz]; omega),
      C.batchToAffine_getElem js 0 (by rw [hjs_sz]; omega),
      arr_getD_lt _ 1 (by rw [C.batchToAffine_size, hjs_sz]; omega),
      C.batchToAffine_getElem js 1 (by rw [hjs_sz]; omega)]
  have hjs0 : js[0] =
      (if (rho == 0) = true then C.ipaOps.affineToJac (C.rnifsOps.instCommW U1)
       else C.ipaOps.jacAdd (C.ipaOps.affineToJac (C.rnifsOps.instCommW U1))
         (C.ipaOps.affineScalarMul (C.rnifsOps.instCommW U2) rho)) := rfl
  have hjs1 : js[1] =
      (if (rho * rho == 0) = true then
         if (rho == 0) = true then C.ipaOps.affineToJac (C.rnifsOps.instCommE U1)
         else C.ipaOps.jacAdd (C.ipaOps.affineToJac (C.rnifsOps.instCommE U1))
           (C.ipaOps.affineScalarMul commT rho)
       else C.ipaOps.jacAdd
         (if (rho == 0) = true then C.ipaOps.affineToJac (C.rnifsOps.instCommE U1)
          else C.ipaOps.jacAdd (C.ipaOps.affineToJac (C.rnifsOps.instCommE U1))
            (C.ipaOps.affineScalarMul commT rho))
         (C.ipaOps.affineScalarMul (C.rnifsOps.instCommE U2) (rho * rho))) := rfl
  rw [hjs0, hjs1]
  have hE1Tsz : (vecAddScaled W1.E T rho).size = W2.E.size := by
    rw [vecAddScaled_size, hE1T, max_self, hE2T]
  refine ⟨?_, ?_⟩
  · refine C.toG_injective (C.jacToAffine_onCurve _ hjW1)
      (hKey.commitBlindedAffine_isOnCurve _ _ (by simp [vecAddScaled_size, ← hW, hWle])) ?_
    rw [C.jacToAffine_toG _ hjW1, hjW2, hcW1, hcW2,
      CommitmentModel.commitBlindedAffine_vecAddScaled_toG hKey W1.rW W2.rW rho hW hWle]
  · refine C.toG_injective (C.jacToAffine_onCurve _ hjE1)
      (hKey.commitBlindedAffine_isOnCurve _ _
        (by rw [vecAddScaled_size, hE1Tsz, max_self]; exact hE2T ▸ hE1T ▸ hEle)) ?_
    rw [C.jacToAffine_toG _ hjE1, hjE2, hcE1, hcT, hcE2,
      CommitmentModel.commitBlindedAffine_vecAddScaled_toG hKey (W1.rE + rho * rT) W2.rE (rho * rho)
        hE1Tsz (hE1Tsz ▸ hE2T ▸ hE1T ▸ hEle),
      CommitmentModel.commitBlindedAffine_vecAddScaled_toG hKey W1.rE rT rho hE1T hEle]

private lemma computeRandE_size_of_lawful
    {F Comm Jac CK StdInst RelInst G : Type}
    [FieldModel F] [TranscriptField F] [AddCommGroup G]
    [C : LawfulCommitmentCurve F Comm Jac CK StdInst RelInst G]
    [L : LawfulRNIFSCurve F Comm Jac CK StdInst RelInst G]
    (shape : R1CSShape F) (u : F) (z : Array F) :
    (C.rnifsOps.computeRandE shape u z).size = shape.numCons := by
  rw [L.computeRandE_eq]; simp

private lemma computeRandE_eq_of_sat
    {F Comm Jac CK StdInst RelInst G : Type}
    [FieldModel F] [TranscriptField F] [AddCommGroup G]
    [C : LawfulCommitmentCurve F Comm Jac CK StdInst RelInst G]
    [L : LawfulRNIFSCurve F Comm Jac CK StdInst RelInst G]
    {shape : R1CSShape F} {W E x : Array F} {u : F}
    (hsat : shape.SatRelaxedConstraints W E u x) :
    E = C.rnifsOps.computeRandE shape u (R1CSShape.assembleRelaxed W u x) := by
  obtain ⟨_, _, hE_sz, _, hrows⟩ := hsat
  rw [L.computeRandE_eq]
  refine Array.ext_iff.mpr ⟨by simp [hE_sz], fun i hiE hiFn => ?_⟩
  have hi : i < shape.numCons := hE_sz ▸ hiE
  have hrow := hrows i hi
  unfold R1CSShape.RowSatRelaxed at hrow
  have hget : E.getD i 0 = E[i] := by simp [Array.getD, hiE]
  rw [hget] at hrow
  simp only [Array.getElem_ofFn]
  rw [eq_sub_iff_add_eq, add_comm]
  exact hrow.symm

/-- **Combined Interactive `PerfectHVZK` of `RelaxedNIFS + 3-Stage Spartan + ZK-IPA` (`D19` Layer A, `Finding 8`)**:
over any `[LawfulCommitmentCurve]` + `[LawfulRNIFSCurve]` where `(· • ck.h : F → G)` is bijective,
for any satisfying `(U1, W1)` and **any** verifier challenges `(ρ ≠ 0, tau, rX, rIn, rY, beta, rU,
alpha, wIpa ≠ 0, usIpa ≠ 0, cIpa)`, the real compression-branch transcript distribution equals the
computable witness-free simulator `simCompressionBranchInteractive` (`=ᵈ`, **`0` statistical distance**)! -/
theorem relaxedNIFS_spartan_interactive_perfectHVZK
    {F Comm Jac CK StdInst RelInst G : Type}
    [FieldModel F] [TranscriptField F] [AddCommGroup G]
    [C : LawfulCommitmentCurve F Comm Jac CK StdInst RelInst G]
    [LawfulRNIFSCurve F Comm Jac CK StdInst RelInst G]
    [SampleableType F]
    {ck : CK} (hKey : LawfulCommitmentKey (C := C) ck)
    (hBij : letI : Module F G := FieldModel.moduleOfOrderDvd hKey.order_dvd
            Function.Bijective (fun r : F => r • C.toG (C.ckH ck)))
    (uIpa : Comm) (huIpa : C.ipaOps.affineIsOnCurve uIpa = true)
    (shape : R1CSShape F) (hwf : shape.isWellFormed = true)
    (hkPos : 1 ≤ shape.numRoundsK) (hk62 : shape.numRoundsK ≤ 62)
    (hck : shape.ipaKeySize ≤ (C.ckGens ck).size) (hUS : shape.ipaKeySize * 64 < USize.size)
    (U1 : RelInst) (W1 : RelaxedR1CSWitness F)
    (hsat1 : CommitmentModel.SatRelaxedAt (C := C) shape.numAux shape.numCons shape ck U1 W1)
    (hx1 : (C.rnifsOps.instX U1).size = shape.numPub)
    (ρ : F) (hρ : ρ ≠ 0)
    (tau rX : Array F) (htau : tau.size = shape.numRoundsX) (hrX : rX.size = shape.numRoundsX)
    (rIn : F) (rY : Array F) (hrY : rY.size = shape.numRoundsY)
    (beta : F) (rU : Array F) (hrU : rU.size = shape.numRoundsK)
    (alpha wIpa : F) (hwIpa : wIpa ≠ 0)
    (usIpa : Array F) (hus : usIpa.size = shape.numRoundsK)
    (husNz : ∀ j (hj : j < shape.numRoundsK), usIpa[j] ≠ 0) (cIpa : F) :
    (do
      let rnd ← RandomRelaxedSeed.uniform F shape.numAux shape.numPub
      let ipaRand ← IPARandomness.uniform F shape.numRoundsK
      pure (realCompressionBranchInteractive C.rnifsOps C.ipaOps C.commitBlindedAffine
        C.ckGens C.ckH shape ck uIpa U1 W1 rnd ipaRand ρ tau rX rIn rY beta rU
        alpha wIpa usIpa cIpa)) =ᵈ
    simCompressionBranchInteractive C.rnifsOps C.ipaOps C.commitBlindedAffine C.ckH C.commitChecked
      shape ck uIpa U1 ρ tau rX rIn rY beta rU alpha wIpa usIpa cIpa := by
  let _ := htau; let _ := hrX; let _ := hrY
  have ⟨_, _, _, hW1_sz, hE1_sz, hsatC1, hcW1, hcE1⟩ := hsat1
  rw [extract_zero_of_size_eq W1.W hW1_sz, extract_zero_of_size_eq W1.E hE1_sz] at hsatC1
  have hmin_ck : shape.minGenerators ≤ (C.ckGens ck).size :=
    le_trans (R1CSShape.minGenerators_le_ipaKeySize shape) hck
  have hAux_ck : shape.numAux ≤ (C.ckGens ck).size :=
    le_trans (R1CSShape.numAux_le_ipaKeySize shape) hck
  have hCons_ck : shape.numCons ≤ (C.ckGens ck).size :=
    le_trans (R1CSShape.numCons_le_ipaKeySize shape) hck
  have hkPow : shape.ipaKeySize = 2 ^ shape.numRoundsK := (R1CSShape.ipaKeySize_eq_pow2 shape).1
  let cont : RelInst × Comm × Array F × F × Array F →
      ProbComp (RelaxedNIFSProof RelInst Comm × RelaxedR1CSSNARK Comm F) :=
    fun (uRand, commT, wStar, uStarVal, xStar) => do
      let uStarInst := RelaxedNIFSCore.foldInstance C.rnifsOps U1 uRand commT ρ
      let eStar := C.rnifsOps.computeRandE shape uStarVal
        (R1CSShape.assembleRelaxed wStar uStarVal xStar)
      let sX := shape.numRoundsX; let sY := shape.numRoundsY; let k := shape.numRoundsK
      let abc := shape.mulVecABC (R1CSShape.assembleRelaxed wStar uStarVal xStar)
      let (outerPolys, (_, aF, bF, cF, eF)) := evalSumcheckRoundsAtChallenges
        (fun (cq, ca, cb, cc, ce) half =>
          let (y0, y1, y2, y3) := Sumcheck.outerRoundEvals cq ca cb cc ce uStarVal half 0 0 0 0 0
          UniPolyDeg3.fromEvals y0 y1 y2 y3)
        (fun (cq, ca, cb, cc, ce) rj =>
          (MLE.bindFirst cq rj, MLE.bindFirst ca rj, MLE.bindFirst cb rj,
           MLE.bindFirst cc rj, MLE.bindFirst ce rj))
        sX 0 rX
        (EqPoly.evals tau, MLE.padPow2Zero abc.1 shape.paddedCons,
         MLE.padPow2Zero abc.2.1 shape.paddedCons, MLE.padPow2Zero abc.2.2 shape.paddedCons,
         MLE.padPow2Zero eStar shape.paddedCons)
        (Array.emptyWithCapacity sX)
      let vA := aF.getD 0 0; let vB := bF.getD 0 0; let vC := cF.getD 0 0; let vE := eF.getD 0 0
      let (innerPolys, _) := evalSumcheckRoundsAtChallenges
        (fun (curA, curB) half =>
          let (y0, y1, y2) := Sumcheck.productRoundEvals curA curB half 0 0 0 0
          UniPolyDeg2.fromEvals y0 y1 y2)
        (fun (curA, curB) rj => (MLE.bindFirst curA rj, MLE.bindFirst curB rj))
        sY 0 rY
        (MLE.buildBoundMatrixRowComb shape (EqPoly.evals rX) rIn,
         MLE.assembleSplitZ shape wStar uStarVal xStar)
        (Array.emptyWithCapacity sY)
      let r'Y := rY.extract 1 rY.size
      let vW := MLE.eval (MLE.padPow2Zero wStar shape.paddedVarsHalf) r'Y
      let wPadK := MLE.padPow2Zero wStar shape.ipaKeySize
      let ePadK := MLE.padPow2Zero eStar shape.ipaKeySize
      let (batchPolys, (wF, eF', _, _)) := evalSumcheckRoundsAtChallenges
        (fun (cw, ce, cbW, cbE) half =>
          let (y0, y1, y2) := Sumcheck.batchRoundEvals cw ce cbW cbE beta half 0 0 0 0
          UniPolyDeg2.fromEvals y0 y1 y2)
        (fun (cw, ce, cbW, cbE) rj =>
          (MLE.bindFirst cw rj, MLE.bindFirst ce rj, MLE.bindFirst cbW rj, MLE.bindFirst cbE rj))
        k 0 rU
        (wPadK, ePadK, EqPoly.evals (MLE.liftPointMSB k r'Y), EqPoly.evals (MLE.liftPointMSB k rX))
        (Array.emptyWithCapacity k)
      let wU := wF.getD 0 0; let eU := eF'.getD 0 0
      let cComb := SpartanCore.combineCommitments C.ipaOps
        (C.rnifsOps.instCommW uStarInst) (C.rnifsOps.instCommE uStarInst) alpha
      let ipaPrf ← simIPAInteractive C.ipaOps (C.ckH ck) uIpa cComb (C.commitChecked ck)
        rU (wU + alpha * eU) wIpa usIpa cIpa
      pure (⟨uRand, commT⟩,
        ⟨⟨outerPolys⟩, vA, vB, vC, vE, ⟨innerPolys⟩, vW, ⟨batchPolys⟩, wU, eU, ipaPrf⟩)
  -- Step 1: Replace `realIPAInteractive` with `simIPAInteractive` for each sampled `rnd`
  have hStep1 :
      (do
        let rnd ← RandomRelaxedSeed.uniform F shape.numAux shape.numPub
        let ipaRand ← IPARandomness.uniform F shape.numRoundsK
        pure (realCompressionBranchInteractive C.rnifsOps C.ipaOps C.commitBlindedAffine
          C.ckGens C.ckH shape ck uIpa U1 W1 rnd ipaRand ρ tau rX rIn rY beta rU
          alpha wIpa usIpa cIpa)) =ᵈ
      ((do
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
        pure (uRand, commT, wStar, uStar, xStar)) >>= cont) := by
    simp only [bind_assoc, pure_bind]
    refine OracleComp.EvalDistEq.bind_congr_of_support _ fun rnd hrnd => ?_
    have ⟨hrW, hrX_sz⟩ : rnd.W.size = shape.numAux ∧ rnd.x.size = shape.numPub := by
      simp only [RandomRelaxedSeed.uniform, mem_support_bind_iff, support_pure,
        Set.mem_singleton_iff] at hrnd
      rcases hrnd with ⟨W, _, _, _, X, _, _, _, _, _, _, _, hEq⟩
      cases hEq
      exact ⟨W.size_toArray, X.size_toArray⟩
    let zRand := R1CSShape.assembleRelaxed rnd.W rnd.u rnd.x
    let eRand := C.rnifsOps.computeRandE shape rnd.u zRand
    have heRand_sz : eRand.size = shape.numCons := computeRandE_size_of_lawful shape rnd.u zRand
    have hsatRand : shape.SatRelaxedConstraints rnd.W eRand rnd.u rnd.x := by
      refine satRelaxedConstraints_of_randE shape hwf rnd.W rnd.u rnd.x eRand hrW hrX_sz heRand_sz
        fun i hi => ?_
      have hGet := LawfulRNIFSCurve.computeRandE_eq (C := C) shape rnd.u zRand
      simp only [eRand, hGet, Array.getElem_ofFn]; rfl
    let wRand : RelaxedR1CSWitness F := ⟨rnd.W, eRand, rnd.rW, rnd.rE⟩
    let uRand := C.rnifsOps.mkInst
      (C.commitBlindedAffine ck rnd.W rnd.rW)
      (C.commitBlindedAffine ck eRand rnd.rE) rnd.u rnd.x
    let z1 := R1CSShape.assembleRelaxed W1.W (C.rnifsOps.instU U1) (C.rnifsOps.instX U1)
    let tVec := C.rnifsOps.computeCrossTermFast shape (C.rnifsOps.instU U1) rnd.u z1 zRand
    have htVec_eq : tVec = computeCrossTermGeneral shape (C.rnifsOps.instU U1) rnd.u z1 zRand :=
      LawfulRNIFSCurve.computeCrossTermFast_eq (C := C) shape (C.rnifsOps.instU U1) rnd.u z1 zRand
    have htVec_sz : tVec.size = shape.numCons := by
      rw [htVec_eq]; exact computeCrossTermGeneral_size shape _ _ _ _
    let commT := C.commitBlindedAffine ck tVec rnd.rT
    let uStarInst := RelaxedNIFSCore.foldInstance C.rnifsOps U1 uRand commT ρ
    let wStar := RelaxedNIFSCore.foldWitness W1 wRand tVec rnd.rT ρ
    have hwStar_fields := foldWitness_eq_fields W1 wRand tVec rnd.rT ρ
    have huStar_u : C.rnifsOps.instU uStarInst = C.rnifsOps.instU U1 + ρ * rnd.u := by
      dsimp only [uStarInst, uRand, RelaxedNIFSCore.foldInstance]
      rw [C.relU_mk, C.relU_mk]
    have huStar_x : C.rnifsOps.instX uStarInst = vecAddScaled (C.rnifsOps.instX U1) rnd.x ρ := by
      dsimp only [uStarInst, uRand, RelaxedNIFSCore.foldInstance]
      rw [C.relX_mk, C.relX_mk]
    have hsatStar : shape.SatRelaxedConstraints wStar.W wStar.E
        (C.rnifsOps.instU uStarInst) (C.rnifsOps.instX uStarInst) := by
      dsimp only [wStar]
      rw [hwStar_fields, huStar_u, huStar_x]
      dsimp only [wRand]
      rw [htVec_eq]
      exact satRelaxedConstraints_fold_relaxed shape hsatC1 hsatRand ρ
    have hwStarE_eq : wStar.E = C.rnifsOps.computeRandE shape (C.rnifsOps.instU uStarInst)
        (R1CSShape.assembleRelaxed wStar.W (C.rnifsOps.instU uStarInst) (C.rnifsOps.instX uStarInst)) :=
      computeRandE_eq_of_sat hsatStar
    have hcStar := foldInstance_preserves_commitments (C := C) hKey
      (U1 := U1) (U2 := uRand) (W1 := W1) (W2 := wRand) (T := tVec) (commT := commT)
      (rT := rnd.rT) (rho := ρ)
      (by simp [wRand, hW1_sz, hrW]) (by rw [hE1_sz, htVec_sz])
      (by rw [htVec_sz]; exact heRand_sz.symm)
      (by rw [hW1_sz]; exact hAux_ck) (by rw [hE1_sz]; exact hCons_ck)
      hcW1 hcE1 (by dsimp only [uRand]; rw [C.relCommW_mk])
      (by dsimp only [uRand]; rw [C.relCommE_mk]) rfl
    have hwStarW_sz : wStar.W.size = shape.numAux := by
      dsimp only [wStar]; rw [hwStar_fields]; simp [wRand, vecAddScaled_size, hW1_sz, hrW]
    have hwStarE_sz : wStar.E.size = shape.numCons := by
      dsimp only [wStar]; rw [hwStar_fields]; simp [wRand, vecAddScaled_size, hE1_sz, htVec_sz, heRand_sz]
    let wPadK := MLE.padPow2Zero wStar.W shape.ipaKeySize
    let ePadK := MLE.padPow2Zero wStar.E shape.ipaKeySize
    have hwPadK_le : wStar.W.size ≤ shape.ipaKeySize :=
      hwStarW_sz ▸ R1CSShape.numAux_le_ipaKeySize shape
    have hePadK_le : wStar.E.size ≤ shape.ipaKeySize :=
      hwStarE_sz ▸ R1CSShape.numCons_le_ipaKeySize shape
    have hwPadK_sz : wPadK.size = 2 ^ shape.numRoundsK := by
      rw [← hkPow]; dsimp only [wPadK]; rw [MLE.padPow2Zero_size, max_eq_right hwPadK_le]
    have hePadK_sz : ePadK.size = 2 ^ shape.numRoundsK := by
      rw [← hkPow]; dsimp only [ePadK]; rw [MLE.padPow2Zero_size, max_eq_right hePadK_le]
    let cComb := SpartanCore.combineCommitments C.ipaOps
      (C.rnifsOps.instCommW uStarInst) (C.rnifsOps.instCommE uStarInst) alpha
    have hcComb : cComb = C.commitBlindedAffine ck (vecAddScaled wPadK ePadK alpha)
        (wStar.rW + alpha * wStar.rE) := by
      dsimp only [cComb]
      rw [hcStar.1, hcStar.2,
        ← CommitmentModel.commitBlindedAffine_padPow2Zero hKey wStar.W shape.ipaKeySize wStar.rW
            hwPadK_le hck,
        ← CommitmentModel.commitBlindedAffine_padPow2Zero hKey wStar.E shape.ipaKeySize wStar.rE
            hePadK_le hck]
      exact CommitmentModel.combineCommitments_vecAddScaled hKey wStar.rW wStar.rE alpha
        (hwPadK_sz.trans hePadK_sz.symm) (by rw [hwPadK_sz, ← hkPow]; exact hck)
    let r'Y := rY.extract 1 rY.size
    let bInit := (wPadK, ePadK, EqPoly.evals (MLE.liftPointMSB shape.numRoundsK r'Y),
      EqPoly.evals (MLE.liftPointMSB shape.numRoundsK rX))
    let batchRes := evalSumcheckRoundsAtChallenges
      (fun (cw, ce, cbW, cbE) half =>
        let (y0, y1, y2) := Sumcheck.batchRoundEvals cw ce cbW cbE beta half 0 0 0 0
        UniPolyDeg2.fromEvals y0 y1 y2)
      (fun (cw, ce, cbW, cbE) rj =>
        (MLE.bindFirst cw rj, MLE.bindFirst ce rj, MLE.bindFirst cbW rj, MLE.bindFirst cbE rj))
      shape.numRoundsK 0 rU bInit (Array.emptyWithCapacity shape.numRoundsK)
    have hwF_eq : batchRes.2.1 = Sumcheck.foldBindFirst wPadK rU shape.numRoundsK :=
      evalSumcheckRoundsAtChallenges_proj_eq _ _ (fun s => s.1) (fun _ _ => rfl) wPadK rU
        (Nat.zero_le _) (le_of_eq hrU.symm) bInit rfl _
    have heF'_eq : batchRes.2.2.1 = Sumcheck.foldBindFirst ePadK rU shape.numRoundsK :=
      evalSumcheckRoundsAtChallenges_proj_eq _ _ (fun s => s.2.1) (fun _ _ => rfl) ePadK rU
        (Nat.zero_le _) (le_of_eq hrU.symm) bInit rfl _
    have hwU_eq : batchRes.2.1.getD 0 0 = MLE.innerProd wPadK (EqPoly.evals rU) := by
      rw [hwF_eq, Sumcheck.foldBindFirst_end_eval wPadK rU hwPadK_sz hrU,
        MLE.eval_eq_dot_evals wPadK rU (by rw [hwPadK_sz, hrU])]
    have heU_eq : batchRes.2.2.1.getD 0 0 = MLE.innerProd ePadK (EqPoly.evals rU) := by
      rw [heF'_eq, Sumcheck.foldBindFirst_end_eval ePadK rU hePadK_sz hrU,
        MLE.eval_eq_dot_evals ePadK rU (by rw [hePadK_sz, hrU])]
    have heval_sum : batchRes.2.1.getD 0 0 + alpha * batchRes.2.2.1.getD 0 0 =
        MLE.innerProd (vecAddScaled wPadK ePadK alpha) (EqPoly.evals rU) := by
      rw [hwU_eq, heU_eq,
        ← MLE.eval_eq_dot_evals wPadK rU (by rw [hwPadK_sz, hrU]),
        ← MLE.eval_eq_dot_evals ePadK rU (by rw [hePadK_sz, hrU]),
        ← MLE.eval_eq_dot_evals (vecAddScaled wPadK ePadK alpha) rU
          (by rw [vecAddScaled_size, hwPadK_sz, hePadK_sz, max_self, hrU]),
        MLE.eval_vecAddScaled wPadK ePadK rU alpha (hwPadK_sz.trans hePadK_sz.symm)
          (by rw [hwPadK_sz, hrU])]
    have hIpa := ipa_interactive_perfectHVZK (C := C) hKey hBij uIpa cComb huIpa rU
      shape.numRoundsK hrU hkPos hk62 (hkPow ▸ hck) (hkPow ▸ hUS)
      (vecAddScaled wPadK ePadK alpha) (wStar.rW + alpha * wStar.rE)
      (batchRes.2.1.getD 0 0 + alpha * batchRes.2.2.1.getD 0 0)
      (by rw [vecAddScaled_size, hwPadK_sz, hePadK_sz, max_self]) hcComb heval_sum
      wIpa hwIpa usIpa hus husNz cIpa
    have hLhsEq :
        (do
          let ipaRand ← IPARandomness.uniform F shape.numRoundsK
          pure (realCompressionBranchInteractive C.rnifsOps C.ipaOps C.commitBlindedAffine
            C.ckGens C.ckH shape ck uIpa U1 W1 rnd ipaRand ρ tau rX rIn rY beta rU
            alpha wIpa usIpa cIpa)) =
        (fun ipaPrf =>
          (⟨uRand, commT⟩,
            ⟨⟨(evalSumcheckRoundsAtChallenges
                (fun (cq, ca, cb, cc, ce) half =>
                  let (y0, y1, y2, y3) := Sumcheck.outerRoundEvals cq ca cb cc ce
                    (C.rnifsOps.instU uStarInst) half 0 0 0 0 0
                  UniPolyDeg3.fromEvals y0 y1 y2 y3)
                (fun (cq, ca, cb, cc, ce) rj =>
                  (MLE.bindFirst cq rj, MLE.bindFirst ca rj, MLE.bindFirst cb rj,
                   MLE.bindFirst cc rj, MLE.bindFirst ce rj))
                shape.numRoundsX 0 rX
                (EqPoly.evals tau,
                 MLE.padPow2Zero (shape.mulVecABC (R1CSShape.assembleRelaxed wStar.W
                   (C.rnifsOps.instU uStarInst) (C.rnifsOps.instX uStarInst))).1 shape.paddedCons,
                 MLE.padPow2Zero (shape.mulVecABC (R1CSShape.assembleRelaxed wStar.W
                   (C.rnifsOps.instU uStarInst) (C.rnifsOps.instX uStarInst))).2.1 shape.paddedCons,
                 MLE.padPow2Zero (shape.mulVecABC (R1CSShape.assembleRelaxed wStar.W
                   (C.rnifsOps.instU uStarInst) (C.rnifsOps.instX uStarInst))).2.2 shape.paddedCons,
                 MLE.padPow2Zero wStar.E shape.paddedCons)
                (Array.emptyWithCapacity shape.numRoundsX)).1⟩,
             (evalSumcheckRoundsAtChallenges
                (fun (cq, ca, cb, cc, ce) half =>
                  let (y0, y1, y2, y3) := Sumcheck.outerRoundEvals cq ca cb cc ce
                    (C.rnifsOps.instU uStarInst) half 0 0 0 0 0
                  UniPolyDeg3.fromEvals y0 y1 y2 y3)
                (fun (cq, ca, cb, cc, ce) rj =>
                  (MLE.bindFirst cq rj, MLE.bindFirst ca rj, MLE.bindFirst cb rj,
                   MLE.bindFirst cc rj, MLE.bindFirst ce rj))
                shape.numRoundsX 0 rX
                (EqPoly.evals tau,
                 MLE.padPow2Zero (shape.mulVecABC (R1CSShape.assembleRelaxed wStar.W
                   (C.rnifsOps.instU uStarInst) (C.rnifsOps.instX uStarInst))).1 shape.paddedCons,
                 MLE.padPow2Zero (shape.mulVecABC (R1CSShape.assembleRelaxed wStar.W
                   (C.rnifsOps.instU uStarInst) (C.rnifsOps.instX uStarInst))).2.1 shape.paddedCons,
                 MLE.padPow2Zero (shape.mulVecABC (R1CSShape.assembleRelaxed wStar.W
                   (C.rnifsOps.instU uStarInst) (C.rnifsOps.instX uStarInst))).2.2 shape.paddedCons,
                 MLE.padPow2Zero wStar.E shape.paddedCons)
                (Array.emptyWithCapacity shape.numRoundsX)).2.2.1.getD 0 0,
             (evalSumcheckRoundsAtChallenges
                (fun (cq, ca, cb, cc, ce) half =>
                  let (y0, y1, y2, y3) := Sumcheck.outerRoundEvals cq ca cb cc ce
                    (C.rnifsOps.instU uStarInst) half 0 0 0 0 0
                  UniPolyDeg3.fromEvals y0 y1 y2 y3)
                (fun (cq, ca, cb, cc, ce) rj =>
                  (MLE.bindFirst cq rj, MLE.bindFirst ca rj, MLE.bindFirst cb rj,
                   MLE.bindFirst cc rj, MLE.bindFirst ce rj))
                shape.numRoundsX 0 rX
                (EqPoly.evals tau,
                 MLE.padPow2Zero (shape.mulVecABC (R1CSShape.assembleRelaxed wStar.W
                   (C.rnifsOps.instU uStarInst) (C.rnifsOps.instX uStarInst))).1 shape.paddedCons,
                 MLE.padPow2Zero (shape.mulVecABC (R1CSShape.assembleRelaxed wStar.W
                   (C.rnifsOps.instU uStarInst) (C.rnifsOps.instX uStarInst))).2.1 shape.paddedCons,
                 MLE.padPow2Zero (shape.mulVecABC (R1CSShape.assembleRelaxed wStar.W
                   (C.rnifsOps.instU uStarInst) (C.rnifsOps.instX uStarInst))).2.2 shape.paddedCons,
                 MLE.padPow2Zero wStar.E shape.paddedCons)
                (Array.emptyWithCapacity shape.numRoundsX)).2.2.2.1.getD 0 0,
             (evalSumcheckRoundsAtChallenges
                (fun (cq, ca, cb, cc, ce) half =>
                  let (y0, y1, y2, y3) := Sumcheck.outerRoundEvals cq ca cb cc ce
                    (C.rnifsOps.instU uStarInst) half 0 0 0 0 0
                  UniPolyDeg3.fromEvals y0 y1 y2 y3)
                (fun (cq, ca, cb, cc, ce) rj =>
                  (MLE.bindFirst cq rj, MLE.bindFirst ca rj, MLE.bindFirst cb rj,
                   MLE.bindFirst cc rj, MLE.bindFirst ce rj))
                shape.numRoundsX 0 rX
                (EqPoly.evals tau,
                 MLE.padPow2Zero (shape.mulVecABC (R1CSShape.assembleRelaxed wStar.W
                   (C.rnifsOps.instU uStarInst) (C.rnifsOps.instX uStarInst))).1 shape.paddedCons,
                 MLE.padPow2Zero (shape.mulVecABC (R1CSShape.assembleRelaxed wStar.W
                   (C.rnifsOps.instU uStarInst) (C.rnifsOps.instX uStarInst))).2.1 shape.paddedCons,
                 MLE.padPow2Zero (shape.mulVecABC (R1CSShape.assembleRelaxed wStar.W
                   (C.rnifsOps.instU uStarInst) (C.rnifsOps.instX uStarInst))).2.2 shape.paddedCons,
                 MLE.padPow2Zero wStar.E shape.paddedCons)
                (Array.emptyWithCapacity shape.numRoundsX)).2.2.2.2.1.getD 0 0,
             (evalSumcheckRoundsAtChallenges
                (fun (cq, ca, cb, cc, ce) half =>
                  let (y0, y1, y2, y3) := Sumcheck.outerRoundEvals cq ca cb cc ce
                    (C.rnifsOps.instU uStarInst) half 0 0 0 0 0
                  UniPolyDeg3.fromEvals y0 y1 y2 y3)
                (fun (cq, ca, cb, cc, ce) rj =>
                  (MLE.bindFirst cq rj, MLE.bindFirst ca rj, MLE.bindFirst cb rj,
                   MLE.bindFirst cc rj, MLE.bindFirst ce rj))
                shape.numRoundsX 0 rX
                (EqPoly.evals tau,
                 MLE.padPow2Zero (shape.mulVecABC (R1CSShape.assembleRelaxed wStar.W
                   (C.rnifsOps.instU uStarInst) (C.rnifsOps.instX uStarInst))).1 shape.paddedCons,
                 MLE.padPow2Zero (shape.mulVecABC (R1CSShape.assembleRelaxed wStar.W
                   (C.rnifsOps.instU uStarInst) (C.rnifsOps.instX uStarInst))).2.1 shape.paddedCons,
                 MLE.padPow2Zero (shape.mulVecABC (R1CSShape.assembleRelaxed wStar.W
                   (C.rnifsOps.instU uStarInst) (C.rnifsOps.instX uStarInst))).2.2 shape.paddedCons,
                 MLE.padPow2Zero wStar.E shape.paddedCons)
                (Array.emptyWithCapacity shape.numRoundsX)).2.2.2.2.2.getD 0 0,
             ⟨(evalSumcheckRoundsAtChallenges
                (fun (curA, curB) half =>
                  let (y0, y1, y2) := Sumcheck.productRoundEvals curA curB half 0 0 0 0
                  UniPolyDeg2.fromEvals y0 y1 y2)
                (fun (curA, curB) rj => (MLE.bindFirst curA rj, MLE.bindFirst curB rj))
                shape.numRoundsY 0 rY
                (MLE.buildBoundMatrixRowComb shape (EqPoly.evals rX) rIn,
                 MLE.assembleSplitZ shape wStar.W (C.rnifsOps.instU uStarInst)
                   (C.rnifsOps.instX uStarInst))
                (Array.emptyWithCapacity shape.numRoundsY)).1⟩,
             MLE.eval (MLE.padPow2Zero wStar.W shape.paddedVarsHalf) (rY.extract 1 rY.size),
             ⟨batchRes.1⟩, batchRes.2.1.getD 0 0, batchRes.2.2.1.getD 0 0, ipaPrf⟩)) <$>
          (realIPAInteractive C.ipaOps uIpa (C.ckGens ck) (C.ckH ck) cComb rU
            (vecAddScaled wPadK ePadK alpha) (wStar.rW + alpha * wStar.rE) wIpa usIpa cIpa <$>
              IPARandomness.uniform F shape.numRoundsK) := by
      dsimp only [realCompressionBranchInteractive]
      simp only [map_eq_bind_pure_comp, bind_assoc]
      rfl
    have hRhsEq :
        cont (uRand, commT, vecAddScaled W1.W rnd.W ρ, C.rnifsOps.instU U1 + ρ * rnd.u,
          vecAddScaled (C.rnifsOps.instX U1) rnd.x ρ) =
        (fun ipaPrf =>
          (⟨uRand, commT⟩,
            ⟨⟨(evalSumcheckRoundsAtChallenges
                (fun (cq, ca, cb, cc, ce) half =>
                  let (y0, y1, y2, y3) := Sumcheck.outerRoundEvals cq ca cb cc ce
                    (C.rnifsOps.instU uStarInst) half 0 0 0 0 0
                  UniPolyDeg3.fromEvals y0 y1 y2 y3)
                (fun (cq, ca, cb, cc, ce) rj =>
                  (MLE.bindFirst cq rj, MLE.bindFirst ca rj, MLE.bindFirst cb rj,
                   MLE.bindFirst cc rj, MLE.bindFirst ce rj))
                shape.numRoundsX 0 rX
                (EqPoly.evals tau,
                 MLE.padPow2Zero (shape.mulVecABC (R1CSShape.assembleRelaxed wStar.W
                   (C.rnifsOps.instU uStarInst) (C.rnifsOps.instX uStarInst))).1 shape.paddedCons,
                 MLE.padPow2Zero (shape.mulVecABC (R1CSShape.assembleRelaxed wStar.W
                   (C.rnifsOps.instU uStarInst) (C.rnifsOps.instX uStarInst))).2.1 shape.paddedCons,
                 MLE.padPow2Zero (shape.mulVecABC (R1CSShape.assembleRelaxed wStar.W
                   (C.rnifsOps.instU uStarInst) (C.rnifsOps.instX uStarInst))).2.2 shape.paddedCons,
                 MLE.padPow2Zero wStar.E shape.paddedCons)
                (Array.emptyWithCapacity shape.numRoundsX)).1⟩,
             (evalSumcheckRoundsAtChallenges
                (fun (cq, ca, cb, cc, ce) half =>
                  let (y0, y1, y2, y3) := Sumcheck.outerRoundEvals cq ca cb cc ce
                    (C.rnifsOps.instU uStarInst) half 0 0 0 0 0
                  UniPolyDeg3.fromEvals y0 y1 y2 y3)
                (fun (cq, ca, cb, cc, ce) rj =>
                  (MLE.bindFirst cq rj, MLE.bindFirst ca rj, MLE.bindFirst cb rj,
                   MLE.bindFirst cc rj, MLE.bindFirst ce rj))
                shape.numRoundsX 0 rX
                (EqPoly.evals tau,
                 MLE.padPow2Zero (shape.mulVecABC (R1CSShape.assembleRelaxed wStar.W
                   (C.rnifsOps.instU uStarInst) (C.rnifsOps.instX uStarInst))).1 shape.paddedCons,
                 MLE.padPow2Zero (shape.mulVecABC (R1CSShape.assembleRelaxed wStar.W
                   (C.rnifsOps.instU uStarInst) (C.rnifsOps.instX uStarInst))).2.1 shape.paddedCons,
                 MLE.padPow2Zero (shape.mulVecABC (R1CSShape.assembleRelaxed wStar.W
                   (C.rnifsOps.instU uStarInst) (C.rnifsOps.instX uStarInst))).2.2 shape.paddedCons,
                 MLE.padPow2Zero wStar.E shape.paddedCons)
                (Array.emptyWithCapacity shape.numRoundsX)).2.2.1.getD 0 0,
             (evalSumcheckRoundsAtChallenges
                (fun (cq, ca, cb, cc, ce) half =>
                  let (y0, y1, y2, y3) := Sumcheck.outerRoundEvals cq ca cb cc ce
                    (C.rnifsOps.instU uStarInst) half 0 0 0 0 0
                  UniPolyDeg3.fromEvals y0 y1 y2 y3)
                (fun (cq, ca, cb, cc, ce) rj =>
                  (MLE.bindFirst cq rj, MLE.bindFirst ca rj, MLE.bindFirst cb rj,
                   MLE.bindFirst cc rj, MLE.bindFirst ce rj))
                shape.numRoundsX 0 rX
                (EqPoly.evals tau,
                 MLE.padPow2Zero (shape.mulVecABC (R1CSShape.assembleRelaxed wStar.W
                   (C.rnifsOps.instU uStarInst) (C.rnifsOps.instX uStarInst))).1 shape.paddedCons,
                 MLE.padPow2Zero (shape.mulVecABC (R1CSShape.assembleRelaxed wStar.W
                   (C.rnifsOps.instU uStarInst) (C.rnifsOps.instX uStarInst))).2.1 shape.paddedCons,
                 MLE.padPow2Zero (shape.mulVecABC (R1CSShape.assembleRelaxed wStar.W
                   (C.rnifsOps.instU uStarInst) (C.rnifsOps.instX uStarInst))).2.2 shape.paddedCons,
                 MLE.padPow2Zero wStar.E shape.paddedCons)
                (Array.emptyWithCapacity shape.numRoundsX)).2.2.2.1.getD 0 0,
             (evalSumcheckRoundsAtChallenges
                (fun (cq, ca, cb, cc, ce) half =>
                  let (y0, y1, y2, y3) := Sumcheck.outerRoundEvals cq ca cb cc ce
                    (C.rnifsOps.instU uStarInst) half 0 0 0 0 0
                  UniPolyDeg3.fromEvals y0 y1 y2 y3)
                (fun (cq, ca, cb, cc, ce) rj =>
                  (MLE.bindFirst cq rj, MLE.bindFirst ca rj, MLE.bindFirst cb rj,
                   MLE.bindFirst cc rj, MLE.bindFirst ce rj))
                shape.numRoundsX 0 rX
                (EqPoly.evals tau,
                 MLE.padPow2Zero (shape.mulVecABC (R1CSShape.assembleRelaxed wStar.W
                   (C.rnifsOps.instU uStarInst) (C.rnifsOps.instX uStarInst))).1 shape.paddedCons,
                 MLE.padPow2Zero (shape.mulVecABC (R1CSShape.assembleRelaxed wStar.W
                   (C.rnifsOps.instU uStarInst) (C.rnifsOps.instX uStarInst))).2.1 shape.paddedCons,
                 MLE.padPow2Zero (shape.mulVecABC (R1CSShape.assembleRelaxed wStar.W
                   (C.rnifsOps.instU uStarInst) (C.rnifsOps.instX uStarInst))).2.2 shape.paddedCons,
                 MLE.padPow2Zero wStar.E shape.paddedCons)
                (Array.emptyWithCapacity shape.numRoundsX)).2.2.2.2.1.getD 0 0,
             (evalSumcheckRoundsAtChallenges
                (fun (cq, ca, cb, cc, ce) half =>
                  let (y0, y1, y2, y3) := Sumcheck.outerRoundEvals cq ca cb cc ce
                    (C.rnifsOps.instU uStarInst) half 0 0 0 0 0
                  UniPolyDeg3.fromEvals y0 y1 y2 y3)
                (fun (cq, ca, cb, cc, ce) rj =>
                  (MLE.bindFirst cq rj, MLE.bindFirst ca rj, MLE.bindFirst cb rj,
                   MLE.bindFirst cc rj, MLE.bindFirst ce rj))
                shape.numRoundsX 0 rX
                (EqPoly.evals tau,
                 MLE.padPow2Zero (shape.mulVecABC (R1CSShape.assembleRelaxed wStar.W
                   (C.rnifsOps.instU uStarInst) (C.rnifsOps.instX uStarInst))).1 shape.paddedCons,
                 MLE.padPow2Zero (shape.mulVecABC (R1CSShape.assembleRelaxed wStar.W
                   (C.rnifsOps.instU uStarInst) (C.rnifsOps.instX uStarInst))).2.1 shape.paddedCons,
                 MLE.padPow2Zero (shape.mulVecABC (R1CSShape.assembleRelaxed wStar.W
                   (C.rnifsOps.instU uStarInst) (C.rnifsOps.instX uStarInst))).2.2 shape.paddedCons,
                 MLE.padPow2Zero wStar.E shape.paddedCons)
                (Array.emptyWithCapacity shape.numRoundsX)).2.2.2.2.2.getD 0 0,
             ⟨(evalSumcheckRoundsAtChallenges
                (fun (curA, curB) half =>
                  let (y0, y1, y2) := Sumcheck.productRoundEvals curA curB half 0 0 0 0
                  UniPolyDeg2.fromEvals y0 y1 y2)
                (fun (curA, curB) rj => (MLE.bindFirst curA rj, MLE.bindFirst curB rj))
                shape.numRoundsY 0 rY
                (MLE.buildBoundMatrixRowComb shape (EqPoly.evals rX) rIn,
                 MLE.assembleSplitZ shape wStar.W (C.rnifsOps.instU uStarInst)
                   (C.rnifsOps.instX uStarInst))
                (Array.emptyWithCapacity shape.numRoundsY)).1⟩,
             MLE.eval (MLE.padPow2Zero wStar.W shape.paddedVarsHalf) (rY.extract 1 rY.size),
             ⟨batchRes.1⟩, batchRes.2.1.getD 0 0, batchRes.2.2.1.getD 0 0, ipaPrf⟩)) <$>
          simIPAInteractive C.ipaOps (C.ckH ck) uIpa cComb (C.commitChecked ck)
            rU (batchRes.2.1.getD 0 0 + alpha * batchRes.2.2.1.getD 0 0) wIpa usIpa cIpa := by
      dsimp only [cont]
      have hwEq : vecAddScaled W1.W rnd.W ρ = wStar.W := by dsimp only [wStar]; rw [hwStar_fields]
      have huEq : C.rnifsOps.instU U1 + ρ * rnd.u = C.rnifsOps.instU uStarInst := huStar_u.symm
      have hxEq : vecAddScaled (C.rnifsOps.instX U1) rnd.x ρ = C.rnifsOps.instX uStarInst :=
        huStar_x.symm
      rw [hwEq, huEq, hxEq, ← hwStarE_eq, map_eq_bind_pure_comp]
      rfl
    rw [hLhsEq, hRhsEq]
    exact hIpa.map _
  -- Step 2: Apply `relaxedNIFS_otp_perfectHVZK` on the outer NIFS tuple
  have hNIFS := relaxedNIFS_otp_perfectHVZK (C := C) hKey hBij shape hwf hmin_ck U1 W1
    hsat1 hx1 ρ hρ
  have hStep2 :
      ((do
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
        pure (uRand, commT, wStar, uStar, xStar)) >>= cont) =ᵈ
      simCompressionBranchInteractive C.rnifsOps C.ipaOps C.commitBlindedAffine C.ckH C.commitChecked
        shape ck uIpa U1 ρ tau rX rIn rY beta rU alpha wIpa usIpa cIpa := by
    refine (EvalDistEq.bind_left hNIFS cont).trans ?_
    simp only [bind_assoc, pure_bind]
    rfl
  exact hStep1.trans hStep2

end BellaNova.Nova.Protocol

end
