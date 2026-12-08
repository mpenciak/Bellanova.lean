module

public import BellaNovaProofs.Curve.Pasta
public import BellaNovaProofs.Nova.RelaxedR1CS
public import BellaNovaProofs.Nova.Augmented
public import BellaNova.Nova.NIFS

/-!
# Formal Verification of Native Nova NIFS & Native ↔ In-Circuit Equivalence (AUD-23)

Formally verifies `BellaNova/Nova/NIFS.lean` on both sides of the Pallas/Vesta cycle (`BellaNova.Nova.Pallas`
and `BellaNova.Nova.Vesta`) with zero `sorry` and standard Lean axioms only, factoring all shared
cycle-folding, canonical-limb, and completeness proofs polymorphically across both sides.
-/

set_option experimental.vcgen true

@[expose] public section

namespace BellaNova.Nova

open BellaNova
open scoped Std.WP

/-! ## Section 1: Polymorphic Helpers for Bits, Limbs, Curve Folding, and NIFS Completeness -/

section PolymorphicHelpers

private theorem getD_of_lt {α : Type} (a : Array α) (d : α) {i : Nat} (h : i < a.size) :
    a.getD i d = a[i] := by simp [Array.getD, h]

private theorem two_pow_128_lt_p : 2 ^ nifsChallBits < Pasta.p := by change 2 ^ 128 < Pasta.p; decide
private theorem two_pow_128_lt_q : 2 ^ nifsChallBits < Pasta.q := by change 2 ^ 128 < Pasta.q; decide
private theorem pasta_p_lt_2_256 : Pasta.p < (2 ^ 64) ^ 4 := by decide
private theorem pasta_q_lt_2_256 : Pasta.q < (2 ^ 64) ^ 4 := by decide

private theorem bitsToNat_ofFn_testBit {F : Type} [FieldModel F] (n k : Nat) :
    bitsToNat (Vector.ofFn fun i : Fin k => if n.testBit i.val then (1 : F) else 0) = n % 2 ^ k :=
  bitsToNat_of_testBit (F := F) (n % 2 ^ k) (Nat.mod_lt n (Nat.two_pow_pos k)) _ fun i hi => by
    simp [Nat.testBit_mod_two_pow, hi]

private theorem isBool_ofFn_testBit {F : Type} [FieldModel F] (n k : Nat) :
    ∀ (i : Nat) (hi : i < k),
      IsBool ((Vector.ofFn fun j : Fin k => if n.testBit j.val then (1 : F) else 0)[i]) := fun i hi => by
  simp only [Vector.getElem_ofFn]; split_ifs <;> [exact Or.inr rfl; exact Or.inl rfl]

private theorem natToLimbs_zero_eq_default {F : Type} [FieldModel F] (k w : Nat) :
    natToLimbs (F := F) k w 0 = defaultZeroLimbs k := by
  unfold natToLimbs defaultZeroLimbs; congr 1; ext i hi; simp

private theorem xLimbs_default_generic {F B : Type} [FieldModel F] [FieldModel B] (arity : Nat) :
    (Vector.ofFn fun j : Fin arity =>
      natToLimbs (F := B) 4 64 (FieldModel.toNat ((Array.replicate arity (0 : F)).getD j.val 0))) =
    Vector.replicate arity (defaultZeroLimbs (F := B) 4) := by
  ext j hj; simp [Array.getD, FieldModel.toNat_zero, natToLimbs_zero_eq_default]

private theorem xLimbs_canonical_generic {F B : Type} [FieldModel F] [FieldModel B]
    (h64 : 2 ^ 64 ≤ FieldModel.modulus B) (hF : FieldModel.modulus F < (2 ^ 64) ^ 4)
    (xs : Array F) (j : Nat) :
    limbsBounded 64 (natToLimbs (F := B) 4 64 (FieldModel.toNat (xs.getD j 0))) ∧
    limbsToNat 64 (natToLimbs (F := B) 4 64 (FieldModel.toNat (xs.getD j 0))) < FieldModel.modulus F := by
  have hlt := FieldModel.toNat_lt (F := F) (xs.getD j 0)
  exact ⟨limbsBounded_natToLimbs h64 _, by rw [limbsToNat_natToLimbs h64 (lt_trans hlt hF)]; exact hlt⟩

private theorem ofCycle_toCycle_x_generic {F B : Type} [FieldModel F] [FieldModel B]
    (h64 : 2 ^ 64 ≤ FieldModel.modulus B) (hF : FieldModel.modulus F < (2 ^ 64) ^ 4)
    {arity : Nat} {xs : Array F} (hx : xs.size = arity) :
    Array.map (fun ls => ((limbsToNat 64 ls : Nat) : F))
      (Vector.ofFn fun j : Fin arity =>
        natToLimbs (F := B) 4 64 (FieldModel.toNat (xs.getD j.val 0))).toArray = xs := by
  apply Array.ext (by simp [hx]); intro i _ hi2
  simp only [Array.getElem_map, Vector.getElem_toArray, Vector.getElem_ofFn, getD_of_lt _ _ hi2]
  rw [limbsToNat_natToLimbs h64 (lt_trans (FieldModel.toNat_lt (F := F) xs[i]) hF)]
  exact FieldModel.cast_toNat xs[i]

private theorem limbsToNatAux_inj {B : Type} [FieldModel B] {w k : Nat} {a b : Vector B k}
    (ha : ∀ i (hi : i < k), FieldModel.toNat a[i] < 2 ^ w)
    (hb : ∀ i (hi : i < k), FieldModel.toNat b[i] < 2 ^ w) :
    ∀ (m : Nat) (hm : m ≤ k),
      limbsToNatAux w a m hm = limbsToNatAux w b m hm →
      ∀ i (hi : i < m), a[i]'(lt_of_lt_of_le hi hm) = b[i]'(lt_of_lt_of_le hi hm)
  | 0, _, _, i, hi => absurd hi (Nat.not_lt_zero i)
  | m + 1, hm, heq, i, hi => by
    simp only [limbsToNatAux, FieldModel.primeField_toNat] at heq
    have ha_lo : limbsToNatAux w a m (Nat.le_of_succ_le hm) < (2 ^ w) ^ m :=
      limbsToNatAux_lt w a m (Nat.le_of_succ_le hm) fun j hj => ha j (lt_of_lt_of_le hj (Nat.le_of_succ_le hm))
    have hb_lo : limbsToNatAux w b m (Nat.le_of_succ_le hm) < (2 ^ w) ^ m :=
      limbsToNatAux_lt w b m (Nat.le_of_succ_le hm) fun j hj => hb j (lt_of_lt_of_le hj (Nat.le_of_succ_le hm))
    have hhi_eq : FieldModel.toNat (a[m]'hm) = FieldModel.toNat (b[m]'hm) := by
      by_contra hne
      rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
      · have hle : (FieldModel.toNat (a[m]'hm) + 1) * (2 ^ w) ^ m ≤ FieldModel.toNat (b[m]'hm) * (2 ^ w) ^ m :=
          Nat.mul_le_mul_right _ hlt
        rw [Nat.add_mul, Nat.one_mul] at hle; omega
      · have hle : (FieldModel.toNat (b[m]'hm) + 1) * (2 ^ w) ^ m ≤ FieldModel.toNat (a[m]'hm) * (2 ^ w) ^ m :=
          Nat.mul_le_mul_right _ hgt
        rw [Nat.add_mul, Nat.one_mul] at hle; omega
    have hlo_eq : limbsToNatAux w a m (Nat.le_of_succ_le hm) = limbsToNatAux w b m (Nat.le_of_succ_le hm) := by
      rw [hhi_eq] at heq; omega
    rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hlt | rfl
    · exact limbsToNatAux_inj ha hb m (Nat.le_of_succ_le hm) hlo_eq i hlt
    · exact FieldModel.toNat_injective hhi_eq

private theorem limbsToNat_injective {B : Type} [FieldModel B] {w k : Nat} {a b : Limbs k B}
    (ha : limbsBounded w a) (hb : limbsBounded w b) (heq : limbsToNat w a = limbsToNat w b) :
    a = b := by
  cases a with | mk va => cases b with | mk vb =>
  congr 1; apply Vector.ext; intro i hi
  exact limbsToNatAux_inj
    (fun j hj => by simpa [limbsBounded, FieldModel.primeField_toNat] using ha j hj)
    (fun j hj => by simpa [limbsBounded, FieldModel.primeField_toNat] using hb j hj)
    k (Nat.le_refl k) heq i hi

private theorem natToLimbs_limbsToNat {B : Type} [FieldModel B] {w k : Nat}
    (hw : 2 ^ w ≤ FieldModel.modulus B) {l : Limbs k B} (hl : limbsBounded w l) :
    natToLimbs (F := B) k w (limbsToNat w l) = l :=
  limbsToNat_injective (limbsBounded_natToLimbs hw _) hl (limbsToNat_natToLimbs hw (limbsToNat_lt hl))

private theorem toCycle_ofCycle_x_generic {F B : Type} [FieldModel F] [FieldModel B]
    (h64 : 2 ^ 64 ≤ FieldModel.modulus B) {arity : Nat} {xs : Vector (Limbs 4 B) arity}
    (hcanon : ∀ (j : Nat) (hj : j < arity),
      limbsBounded 64 xs[j] ∧ limbsToNat 64 xs[j] < FieldModel.modulus F) :
    (Vector.ofFn fun j : Fin arity =>
      natToLimbs (F := B) 4 64
        (FieldModel.toNat ((Array.map (fun ls => ((limbsToNat 64 ls : Nat) : F)) xs.toArray).getD j.val 0))) = xs := by
  apply Vector.ext; intro j hj
  have hjArr : j < (Array.map (fun ls => ((limbsToNat 64 ls : Nat) : F)) xs.toArray).size := by simp [hj]
  simp only [Vector.getElem_ofFn, getD_of_lt _ _ hjArr, Array.getElem_map, Vector.getElem_toArray]
  rw [FieldModel.toNat_natCast_of_lt (hcanon j hj).2]
  exact natToLimbs_limbsToNat h64 (hcanon j hj).1

private theorem fold_curvePoint_eq_inCircuit {F : Type} [FieldModel F] {b : F}
    (h3 : 3 < FieldModel.modulus F) (hb : b ≠ 0) {p q res : CurvePoint F}
    (hp : onCurve b p) (hq : onCurve b q) (hres : onCurve b res)
    {chBits : Nat} (rBits : Vector F chBits) (hbits : ∀ (i : Nat) (hi : i < chBits), IsBool rBits[i])
    (rNat : Nat) (hr : rNat = bitsToNat rBits)
    (hmath : toWeierstrassPoint h3 hb res hres =
      toWeierstrassPoint h3 hb p hp + rNat • toWeierstrassPoint h3 hb q hq) :
    res = pointAdd p (scalarMulBits q rBits) := by
  have hsc : onCurve b (scalarMulBits q rBits) := onCurve_scalarMulBits hq
  apply toWeierstrassPoint_injective h3 hb hres (onCurve_pointAdd hp hsc)
  rw [hmath, hr, toWeierstrassPoint_add h3 hb hp hsc, toWeierstrassPoint_scalarMulBits h3 hb q hq rBits hbits]

private theorem foldPair_spec_generic {F Comm Jac CK StdInst RelInst G : Type}
    [FieldModel F] [TranscriptField F] [AddCommGroup G]
    [C : LawfulCommitmentCurve F Comm Jac CK StdInst RelInst G]
    (P1 Q1 P2 Q2 : Comm) (r : F)
    (hP1 : C.ipaOps.affineIsOnCurve P1 = true) (hQ1 : C.ipaOps.affineIsOnCurve Q1 = true)
    (hP2 : C.ipaOps.affineIsOnCurve P2 = true) (hQ2 : C.ipaOps.affineIsOnCurve Q2 = true) :
    let j1 := if r == 0 then C.ipaOps.affineToJac P1 else C.ipaOps.jacAdd (C.ipaOps.affineToJac P1) (C.ipaOps.affineScalarMul Q1 r)
    let j2 := if r == 0 then C.ipaOps.affineToJac P2 else C.ipaOps.jacAdd (C.ipaOps.affineToJac P2) (C.ipaOps.affineScalarMul Q2 r)
    let aff := C.ipaOps.batchToAffine #[j1, j2]
    C.ipaOps.affineIsOnCurve (aff.getD 0 C.ipaOps.affineInf) = true ∧
    C.ipaOps.affineIsOnCurve (aff.getD 1 C.ipaOps.affineInf) = true ∧
    C.toG (aff.getD 0 C.ipaOps.affineInf) = C.toG P1 + (FieldModel.toNat r) • C.toG Q1 ∧
    C.toG (aff.getD 1 C.ipaOps.affineInf) = C.toG P2 + (FieldModel.toNat r) • C.toG Q2 := by
  intro j1 j2 aff
  have h1 := CommitmentModel.foldSingle_spec (C := C) P1 Q1 r hP1 hQ1
  have h2 := CommitmentModel.foldSingle_spec (C := C) P2 Q2 r hP2 hQ2
  have hsz : aff.size = 2 := C.batchToAffine_size #[j1, j2]
  have ha0 : aff.getD 0 C.ipaOps.affineInf = C.ipaOps.jacToAffine j1 := by
    rw [getD_of_lt _ _ (by omega)]; simpa [aff] using C.batchToAffine_getElem #[j1, j2] 0 (by simp)
  have ha1 : aff.getD 1 C.ipaOps.affineInf = C.ipaOps.jacToAffine j2 := by
    rw [getD_of_lt _ _ (by omega)]; simpa [aff] using C.batchToAffine_getElem #[j1, j2] 1 (by simp)
  rw [ha0, ha1]; exact ⟨C.jacToAffine_onCurve j1 h1.1, C.jacToAffine_onCurve j2 h2.1, h1.2, h2.2⟩

private theorem toCycleFold_eq_generic {F B Comm Jac CK StdInst RelInst : Type}
    [FieldModel F] [FieldModel B] [TranscriptField F] {b : B}
    (h3 : 3 < FieldModel.modulus B) (hb : b ≠ 0)
    (h64 : 2 ^ 64 ≤ FieldModel.modulus B) (hF : FieldModel.modulus F < (2 ^ 64) ^ 4)
    (h128 : 2 ^ nifsChallBits < FieldModel.modulus F)
    [C : LawfulCommitmentCurve F Comm Jac CK StdInst RelInst ((shortWeierstrass b).toAffine.Point)]
    (toCP : Comm → CurvePoint B) (hOnCP : ∀ P, C.ipaOps.affineIsOnCurve P = true → onCurve b (toCP P))
    (hToW : ∀ P (hP : C.ipaOps.affineIsOnCurve P = true), C.toG P = toWeierstrassPoint h3 hb (toCP P) (hOnCP P hP))
    {modLimbs : Limbs 4 B} (hMod : limbsToNat 64 modLimbs = FieldModel.modulus F)
    {arity : Nat} (W1 E1 W2 T W' E' : Comm) (u1 : F) (x1 x2 : Array F) (rFull : B) (r : F)
    (hW1 : C.ipaOps.affineIsOnCurve W1 = true) (hE1 : C.ipaOps.affineIsOnCurve E1 = true)
    (hW2 : C.ipaOps.affineIsOnCurve W2 = true) (hT : C.ipaOps.affineIsOnCurve T = true)
    (hW' : C.ipaOps.affineIsOnCurve W' = true) (hE' : C.ipaOps.affineIsOnCurve E' = true)
    (hW'g : C.toG W' = C.toG W1 + (FieldModel.toNat r) • C.toG W2)
    (hE'g : C.toG E' = C.toG E1 + (FieldModel.toNat r) • C.toG T)
    (hrNat : FieldModel.toNat r = FieldModel.toNat rFull % 2 ^ nifsChallBits)
    (huAdd : FieldModel.toNat (u1 + r) = FieldModel.toNat u1 + FieldModel.toNat r) :
    let rBits : Vector B nifsChallBits :=
      Vector.ofFn fun i : Fin nifsChallBits => if (FieldModel.toNat rFull).testBit i.val then 1 else 0
    CycleRelaxedR1CSInstance.mk (toCP W') (toCP E') ((FieldModel.toNat (u1 + r) : Nat) : B)
      (Vector.ofFn fun j : Fin arity =>
        natToLimbs (F := B) 4 64 (FieldModel.toNat ((vecAddScaled x1 x2 r).getD j.val 0))) =
    cycleNovaFold nifsLimbWidth modLimbs
      ⟨CycleRelaxedR1CSInstance.mk (toCP W1) (toCP E1) ((FieldModel.toNat u1 : Nat) : B)
          (Vector.ofFn fun j : Fin arity => natToLimbs (F := B) 4 64 (FieldModel.toNat (x1.getD j.val 0))),
       CycleR1CSInstance.mk (toCP W2)
          (Vector.ofFn fun j : Fin arity => natToLimbs (F := B) 4 64 (FieldModel.toNat (x2.getD j.val 0))),
       toCP T, ((bitsToNat rBits : Nat) : B), rBits,
       natToLimbs 4 nifsLimbWidth (FieldModel.toNat rFull % 2 ^ nifsChallBits)⟩ := by
  intro rBits; unfold cycleNovaFold nifsLimbWidth; dsimp only
  have hbitsNat : bitsToNat rBits = FieldModel.toNat r := by
    rw [hrNat]; exact bitsToNat_ofFn_testBit (F := B) (FieldModel.toNat rFull) nifsChallBits
  have hbitsBool := isBool_ofFn_testBit (F := B) (FieldModel.toNat rFull) nifsChallBits
  have hW_eq : toCP W' = pointAdd (toCP W1) (scalarMulBits (toCP W2) rBits) :=
    fold_curvePoint_eq_inCircuit h3 hb (hOnCP W1 hW1) (hOnCP W2 hW2) (hOnCP W' hW')
      rBits hbitsBool (FieldModel.toNat r) hbitsNat.symm (by rwa [← hToW W' hW', ← hToW W1 hW1, ← hToW W2 hW2])
  have hE_eq : toCP E' = pointAdd (toCP E1) (scalarMulBits (toCP T) rBits) :=
    fold_curvePoint_eq_inCircuit h3 hb (hOnCP E1 hE1) (hOnCP T hT) (hOnCP E' hE')
      rBits hbitsBool (FieldModel.toNat r) hbitsNat.symm (by rwa [← hToW E' hE', ← hToW E1 hE1, ← hToW T hT])
  have hu_eq : ((FieldModel.toNat (u1 + r) : Nat) : B) = ((FieldModel.toNat u1 : Nat) : B) + ((bitsToNat rBits : Nat) : B) := by
    rw [huAdd, hbitsNat, Nat.cast_add]
  have hx_eq :
      (Vector.ofFn fun j : Fin arity =>
        natToLimbs (F := B) 4 64 (FieldModel.toNat ((vecAddScaled x1 x2 r).getD j.val 0))) =
      (Vector.ofFn fun j : Fin arity =>
        natToLimbs (F := B) 4 64
          ((limbsToNat 64 (natToLimbs (F := B) 4 64 (FieldModel.toNat (x1.getD j.val 0))) +
            limbsToNat 64 (natToLimbs (F := B) 4 64 (FieldModel.toNat rFull % 2 ^ nifsChallBits)) *
            limbsToNat 64 (natToLimbs (F := B) 4 64 (FieldModel.toNat (x2.getD j.val 0)))) %
            limbsToNat 64 modLimbs)) := by
    refine Vector.ext fun j _ => ?_; simp only [Vector.getElem_ofFn, hMod]
    rw [limbsToNat_natToLimbs h64 (lt_trans (FieldModel.toNat_lt (F := F) _) hF),
        limbsToNat_natToLimbs h64 (lt_trans (FieldModel.toNat_lt (F := F) _) hF),
        limbsToNat_natToLimbs h64 (lt_trans (Nat.mod_lt _ (Nat.two_pow_pos _)) (lt_trans h128 hF)),
        vecAddScaled_getD, FieldModel.toNat_add, FieldModel.toNat_mul, Nat.add_mod_mod, hrNat]
  simpa only [Fin.getElem_fin, Vector.getElem_ofFn] using
    congr (congr (congr (congrArg CycleRelaxedR1CSInstance.mk hW_eq) hE_eq) hu_eq) hx_eq

private theorem task_get_spawn {α : Type} (f : Unit → α) : (Task.spawn f).get = f () := rfl

private theorem triple_top_of_except {α : Type} (e : Except String α) :
    Std.WP.Triple e True (fun _ => True) ⊤ := ⟨fun _ => by cases e <;> trivial⟩

end PolymorphicHelpers

/-! ## Section 2: Pallas-Side Native ↔ In-Circuit NIFS & Completeness -/

namespace Pallas

/-- Unconditional 2-point batch folding spec on Pallas via `LawfulCommitmentCurve`. -/
theorem foldPair_spec_of_pasta (P1 Q1 P2 Q2 : BellaNova.Pallas.Affine) (r : VestaFp)
    (hP1 : P1.isOnCurve = true) (hQ1 : Q1.isOnCurve = true)
    (hP2 : P2.isOnCurve = true) (hQ2 : Q2.isOnCurve = true) :
    let j1 := if r == VestaFp.zero then P1.toJacobian else P1.toJacobian.add (Q1.scalarMul r)
    let j2 := if r == VestaFp.zero then P2.toJacobian else P2.toJacobian.add (Q2.scalarMul r)
    let aff := BellaNova.Pallas.batchToAffine #[j1, j2]
    (aff.getD 0 BellaNova.Pallas.Affine.inf).isOnCurve = true ∧
    (aff.getD 1 BellaNova.Pallas.Affine.inf).isOnCurve = true ∧
    toMathlib (aff.getD 0 BellaNova.Pallas.Affine.inf) = toMathlib P1 + r.toNat • toMathlib Q1 ∧
    toMathlib (aff.getD 1 BellaNova.Pallas.Affine.inf) = toMathlib P2 + r.toNat • toMathlib Q2 :=
  foldPair_spec_generic (C := instLawfulCommitmentCurvePallas) P1 Q1 P2 Q2 r hP1 hQ1 hP2 hQ2

/-- `Pallas.RelaxedR1CSInstance.default` maps to `defaultCycleRelaxedInstance`. -/
theorem toCycleInstanceWith_default (arity : Nat) :
    (RelaxedR1CSInstance.default arity).toCycleInstanceWith arity =
      defaultCycleRelaxedInstance (F := PallasFp) arity 4 := by
  unfold RelaxedR1CSInstance.default RelaxedR1CSInstance.toCycleInstanceWith defaultCycleRelaxedInstance
  have hinf : BellaNova.Pallas.Affine.inf.toCurvePoint = CurvePoint.inf := by
    simp [BellaNova.Pallas.Affine.toCurvePoint, BellaNova.Pallas.Affine.inf]
  have hu0 : PallasFp.ofNat VestaFp.zero.toNat = 0 := by
    rw [show VestaFp.zero.toNat = 0 from FieldModel.toNat_zero (F := VestaFp)]; rfl
  exact congr (congr (congr (congrArg CycleRelaxedR1CSInstance.mk hinf) hinf) hu0)
    (xLimbs_default_generic (F := VestaFp) (B := PallasFp) arity)

/-- Every on-curve `Pallas.RelaxedR1CSInstance` satisfies `CycleRunningValid Pallas.b 64`. -/
theorem cycleRunningValid_toCycleInstanceWith {arity : Nat} {U : RelaxedR1CSInstance}
    (hW : U.commW.isOnCurve = true) (hE : U.commE.isOnCurve = true) :
    CycleRunningValid BellaNova.Pallas.b 64 (U.toCycleInstanceWith arity) :=
  ⟨onCurve_toCurvePoint hW, onCurve_toCurvePoint hE, fun _ _ => by
    simp only [RelaxedR1CSInstance.toCycleInstanceWith, Vector.getElem_ofFn]
    exact limbsBounded_natToLimbs pallas_two_pow_64_le _⟩

theorem toCycleInstanceWith_r1cs_x_canonical {arity : Nat} (u : R1CSInstance) (j : Nat) (hj : j < arity) :
    limbsBounded 64 (u.toCycleInstanceWith arity).x[j] ∧
    limbsToNat 64 (u.toCycleInstanceWith arity).x[j] < Pasta.q := by
  simp only [R1CSInstance.toCycleInstanceWith, Vector.getElem_ofFn]
  exact xLimbs_canonical_generic (F := VestaFp) (B := PallasFp) pallas_two_pow_64_le pasta_q_lt_2_256 u.x j

theorem toCycleInstanceWith_relaxed_x_canonical {arity : Nat} (U : RelaxedR1CSInstance) (j : Nat) (hj : j < arity) :
    limbsBounded 64 (U.toCycleInstanceWith arity).x[j] ∧
    limbsToNat 64 (U.toCycleInstanceWith arity).x[j] < Pasta.q := by
  simp only [RelaxedR1CSInstance.toCycleInstanceWith, Vector.getElem_ofFn]
  exact xLimbs_canonical_generic (F := VestaFp) (B := PallasFp) pallas_two_pow_64_le pasta_q_lt_2_256 U.x j

theorem ofCycleInstance_toCycleInstanceWith_r1cs {arity : Nat} {u : R1CSInstance}
    (hW : u.commW.isOnCurve = true) (hx : u.x.size = arity) :
    R1CSInstance.ofCycleInstance (u.toCycleInstanceWith arity) = u := by
  cases u with | mk cW xs =>
  simp only [R1CSInstance.ofCycleInstance, R1CSInstance.toCycleInstanceWith] at hx ⊢
  exact congrArg₂ R1CSInstance.mk (BellaNova.Pallas.Affine.ofCurvePoint_toCurvePoint hW)
    (ofCycle_toCycle_x_generic (F := VestaFp) (B := PallasFp) pallas_two_pow_64_le pasta_q_lt_2_256 hx)

theorem ofCycleInstance_toCycleInstanceWith_relaxed {arity : Nat} {U : RelaxedR1CSInstance}
    (hW : U.commW.isOnCurve = true) (hE : U.commE.isOnCurve = true)
    (hu : U.u.toNat < Pasta.p) (hx : U.x.size = arity) :
    RelaxedR1CSInstance.ofCycleInstance (U.toCycleInstanceWith arity) = U := by
  cases U with | mk cW cE u xs =>
  simp only [RelaxedR1CSInstance.ofCycleInstance, RelaxedR1CSInstance.toCycleInstanceWith] at hu hx ⊢
  refine congr (congr (congr (congrArg RelaxedR1CSInstance.mk
    (BellaNova.Pallas.Affine.ofCurvePoint_toCurvePoint hW))
    (BellaNova.Pallas.Affine.ofCurvePoint_toCurvePoint hE)) ?_)
    (ofCycle_toCycle_x_generic (F := VestaFp) (B := PallasFp) pallas_two_pow_64_le pasta_q_lt_2_256 hx)
  rw [PallasFp.toNat_natCast, Nat.mod_eq_of_lt hu]; exact FieldModel.cast_toNat (F := VestaFp) u

theorem toCycleInstanceWith_ofCycleInstance_r1cs {arity : Nat}
    {u : CycleR1CSInstance arity 4 PallasFp}
    (hW : onCurve BellaNova.Pallas.b u.commW)
    (hx : ∀ (j : Nat) (hj : j < arity), limbsBounded 64 u.x[j] ∧ limbsToNat 64 u.x[j] < Pasta.q) :
    (R1CSInstance.ofCycleInstance u).commW.isOnCurve = true ∧
    (R1CSInstance.ofCycleInstance u).x.size = arity ∧
    (R1CSInstance.ofCycleInstance u).toCycleInstanceWith arity = u := by
  cases u with | mk cW xs =>
  refine ⟨BellaNova.Pallas.Affine.isOnCurve_ofCurvePoint hW, by simp [R1CSInstance.ofCycleInstance], ?_⟩
  simp only [R1CSInstance.ofCycleInstance, R1CSInstance.toCycleInstanceWith] at hW hx ⊢
  exact congrArg₂ CycleR1CSInstance.mk (BellaNova.Pallas.Affine.toCurvePoint_ofCurvePoint hW)
    (toCycle_ofCycle_x_generic (F := VestaFp) (B := PallasFp) pallas_two_pow_64_le hx)

theorem toCycleInstanceWith_ofCycleInstance_relaxed {arity : Nat}
    {U : CycleRelaxedR1CSInstance arity 4 PallasFp}
    (hValid : CycleRunningValid BellaNova.Pallas.b 64 U)
    (hx : ∀ (j : Nat) (hj : j < arity), limbsToNat 64 U.x[j] < Pasta.q) :
    (RelaxedR1CSInstance.ofCycleInstance U).commW.isOnCurve = true ∧
    (RelaxedR1CSInstance.ofCycleInstance U).commE.isOnCurve = true ∧
    (RelaxedR1CSInstance.ofCycleInstance U).x.size = arity ∧
    (RelaxedR1CSInstance.ofCycleInstance U).u.toNat = U.u.toNat ∧
    (RelaxedR1CSInstance.ofCycleInstance U).toCycleInstanceWith arity = U := by
  cases U with | mk cW cE u xs =>
  obtain ⟨hW, hE, hBd⟩ := hValid
  have huNat : (VestaFp.ofNat u.toNat).toNat = u.toNat :=
    VestaFp.toNat_natCast u.toNat |>.trans
      (Nat.mod_eq_of_lt (lt_trans (FieldModel.toNat_lt (F := PallasFp) u) pasta_p_lt_vesta_modulus))
  refine ⟨BellaNova.Pallas.Affine.isOnCurve_ofCurvePoint hW,
    BellaNova.Pallas.Affine.isOnCurve_ofCurvePoint hE,
    by simp [RelaxedR1CSInstance.ofCycleInstance], huNat, ?_⟩
  simp only [RelaxedR1CSInstance.ofCycleInstance, RelaxedR1CSInstance.toCycleInstanceWith]
  exact congr (congr (congr (congrArg CycleRelaxedR1CSInstance.mk
    (BellaNova.Pallas.Affine.toCurvePoint_ofCurvePoint hW))
    (BellaNova.Pallas.Affine.toCurvePoint_ofCurvePoint hE))
    (by rw [huNat]; exact FieldModel.cast_toNat (F := PallasFp) u))
    (toCycle_ofCycle_x_generic (F := VestaFp) (B := PallasFp) pallas_two_pow_64_le fun j hj => ⟨hBd j hj, hx j hj⟩)

namespace NIFS

theorem challengeFull_eq {arity : Nat} (ppDigest : PallasFp)
    (U1 : RelaxedR1CSInstance) (u2 : R1CSInstance) (commT : BellaNova.Pallas.Affine) (hx : U1.x.size = arity) :
    challengeFull ppDigest U1 u2 commT =
      cycleNovaNIFSChallengeWith (rate := nifsRate) (by decide)
        (poseidonPerm BellaNova.Pallas.poseidonT3Params) (toCycleNIFSInputWith arity ppDigest U1 u2 commT) := by
  subst hx; rfl

theorem challenge_toNat (ppDigest : PallasFp)
    (U1 : RelaxedR1CSInstance) (u2 : R1CSInstance) (commT : BellaNova.Pallas.Affine) :
    (challenge ppDigest U1 u2 commT).toNat = (challengeFull ppDigest U1 u2 commT).toNat % 2 ^ nifsChallBits := by
  unfold challenge; rw [VestaFp.toNat_natCast]
  exact Nat.mod_eq_of_lt (lt_trans (Nat.mod_lt _ (Nat.two_pow_pos _)) two_pow_128_lt_q)

theorem challenge_lt (ppDigest : PallasFp)
    (U1 : RelaxedR1CSInstance) (u2 : R1CSInstance) (commT : BellaNova.Pallas.Affine) :
    (challenge ppDigest U1 u2 commT).toNat < 2 ^ nifsChallBits := by
  rw [challenge_toNat]; exact Nat.mod_lt _ (Nat.two_pow_pos _)

theorem toCycleInstanceWith_fold_eq_cycleNovaNIFSVerifyWith {arity : Nat}
    (ppDigest : PallasFp) (U1 : RelaxedR1CSInstance) (u2 : R1CSInstance) (commT : BellaNova.Pallas.Affine)
    (hW1 : U1.commW.isOnCurve = true) (hE1 : U1.commE.isOnCurve = true)
    (hW2 : u2.commW.isOnCurve = true) (hT : commT.isOnCurve = true)
    (hX1 : U1.x.size = arity) (hX2 : u2.x.size = arity)
    (hNoWrap : U1.u.toNat + 2 ^ nifsChallBits < min Pasta.p Pasta.q) :
    let r := challenge ppDigest U1 u2 commT
    let U' := RelaxedR1CSInstance.fold U1 u2 commT r
    U'.commW.isOnCurve = true ∧ U'.commE.isOnCurve = true ∧
    U'.u.toNat = U1.u.toNat + r.toNat ∧ U'.x.size = arity ∧
    U'.toCycleInstanceWith arity =
      cycleNovaNIFSVerifyWith (rate := nifsRate) (by decide)
        (poseidonPerm BellaNova.Pallas.poseidonT3Params) nifsLimbWidth qLimbsPallas nifsChallBits
        (toCycleNIFSInputWith arity ppDigest U1 u2 commT) := by
  dsimp only; set r := challenge ppDigest U1 u2 commT; set U' := RelaxedR1CSInstance.fold U1 u2 commT r
  have hrLt : r.toNat < 2 ^ nifsChallBits := challenge_lt ppDigest U1 u2 commT
  have hPair := foldPair_spec_of_pasta U1.commW u2.commW U1.commE commT r hW1 hW2 hE1 hT
  have hU'_u : U'.u.toNat = U1.u.toNat + r.toNat := by
    have hadd : (U1.u + r).toNat = (U1.u.toNat + r.toNat) % Pasta.q := FieldModel.toNat_add U1.u r
    change (U1.u + r).toNat = _; rw [hadd, Nat.mod_eq_of_lt (by omega)]
  refine ⟨hPair.1, hPair.2.1, hU'_u, by change (vecAddScaled U1.x u2.x r).size = arity; rw [vecAddScaled_size, hX1, hX2, max_self], ?_⟩
  unfold cycleNovaNIFSVerifyWith; rw [← challengeFull_eq ppDigest U1 u2 commT hX1]
  exact toCycleFold_eq_generic (C := instLawfulCommitmentCurvePallas)
    pallas_three_lt_p pallas_b_ne_zero pallas_two_pow_64_le pasta_q_lt_2_256 two_pow_128_lt_q
    BellaNova.Pallas.Affine.toCurvePoint (fun _ => onCurve_toCurvePoint)
    (fun P hP => by change P.isOnCurve = true at hP; unfold LawfulCommitmentCurve.toG instLawfulCommitmentCurvePallas toMathlib toWeierstrassOrZero; simp only [hP, ↓reduceDIte])
    limbsToNat_qLimbsPallas U1.commW U1.commE u2.commW commT U'.commW U'.commE U1.u U1.x u2.x
    (challengeFull ppDigest U1 u2 commT) r hW1 hE1 hW2 hT hPair.1 hPair.2.1 hPair.2.2.1 hPair.2.2.2
    (challenge_toNat ppDigest U1 u2 commT) hU'_u

/-- Exact iff characterization of `Pallas.NIFS.verify` (via `Std.WP` `vcgen`). -/
theorem verify_eq_ok_iff (ppDigest : PallasFp) (U1 : RelaxedR1CSInstance) (u2 : R1CSInstance)
    (proof : NIFSProof) (U' : RelaxedR1CSInstance) :
    verify ppDigest U1 u2 proof = .ok U' ↔
      U1.commW.isOnCurve = true ∧ U1.commE.isOnCurve = true ∧ u2.commW.isOnCurve = true ∧
      proof.commT.isOnCurve = true ∧ U1.x.size = u2.x.size ∧
      U1.u.toNat + 2 ^ nifsChallBits < min Pasta.p Pasta.q ∧
      U' = RelaxedR1CSInstance.fold U1 u2 proof.commT (challenge ppDigest U1 u2 proof.commT) := by
  refine except_eq_ok_iff_of_triples (prog := verify ppDigest U1 u2 proof)
    (Q := fun v => U1.commW.isOnCurve = true ∧ U1.commE.isOnCurve = true ∧ u2.commW.isOnCurve = true ∧
      proof.commT.isOnCurve = true ∧ U1.x.size = u2.x.size ∧ U1.u.toNat + 2 ^ nifsChallBits < min Pasta.p Pasta.q ∧
      v = RelaxedR1CSInstance.fold U1 u2 proof.commT (challenge ppDigest U1 u2 proof.commT)) ?_ ?_ U'
  · unfold verify; vcgen <;> simp_all
  · rintro _ ⟨hW1, hE1, hW2, hT, hX, hU, rfl⟩; unfold verify; vcgen <;> simp_all; omega

/-- Named `Prop` verification spec for `Pallas.NIFS.verify` (avoiding `min Pasta.p Pasta.q`
`Decidable` reduction inside `Type` structure elaborators). -/
structure VerifyProp (ppDigest : PallasFp) (U1 : RelaxedR1CSInstance) (u2 : R1CSInstance)
    (proof : NIFSProof) (U' : RelaxedR1CSInstance) : Prop where
  commW1_onCurve : U1.commW.isOnCurve = true
  commE1_onCurve : U1.commE.isOnCurve = true
  commW2_onCurve : u2.commW.isOnCurve = true
  commT_onCurve : proof.commT.isOnCurve = true
  x_size_eq : U1.x.size = u2.x.size
  u_noWrap : U1.u.toNat + 2 ^ nifsChallBits < Pasta.p
  out_eq : U' = RelaxedR1CSInstance.fold U1 u2 proof.commT (challenge ppDigest U1 u2 proof.commT)

theorem verify_iff_verifyProp (ppDigest : PallasFp) (U1 : RelaxedR1CSInstance) (u2 : R1CSInstance)
    (proof : NIFSProof) (U' : RelaxedR1CSInstance) :
    verify ppDigest U1 u2 proof = .ok U' ↔ VerifyProp ppDigest U1 u2 proof U' := by
  have hpq : min Pasta.p Pasta.q = Pasta.p := Nat.min_eq_left (Nat.le_of_lt pasta_p_lt_vesta_modulus)
  rw [verify_eq_ok_iff, hpq]
  exact ⟨fun ⟨h1, h2, h3, h4, h5, h6, h7⟩ => ⟨h1, h2, h3, h4, h5, h6, h7⟩,
    fun ⟨h1, h2, h3, h4, h5, h6, h7⟩ => ⟨h1, h2, h3, h4, h5, h6, h7⟩⟩

theorem toCycleInstanceWith_of_verify_ok {arity : Nat} {ppDigest : PallasFp}
    {U1 U' : RelaxedR1CSInstance} {u2 : R1CSInstance} {proof : NIFSProof}
    (hX : U1.x.size = arity) (hver : verify ppDigest U1 u2 proof = .ok U') :
    U'.commW.isOnCurve = true ∧ U'.commE.isOnCurve = true ∧
    U'.u.toNat = U1.u.toNat + (challenge ppDigest U1 u2 proof.commT).toNat ∧ U'.x.size = arity ∧
    U'.toCycleInstanceWith arity =
      cycleNovaNIFSVerifyWith (rate := nifsRate) (by decide)
        (poseidonPerm BellaNova.Pallas.poseidonT3Params) nifsLimbWidth qLimbsPallas nifsChallBits
        (toCycleNIFSInputWith arity ppDigest U1 u2 proof.commT) := by
  obtain ⟨hW1, hE1, hW2, hT, hXeq, hNoWrap, rfl⟩ := (verify_eq_ok_iff ..).mp hver
  exact toCycleInstanceWith_fold_eq_cycleNovaNIFSVerifyWith ppDigest U1 u2 proof.commT
    hW1 hE1 hW2 hT hX (hXeq.symm.trans hX) hNoWrap

theorem verify_of_cycleFold_eq {ppDigest : PallasFp}
    {rU1 : RelaxedR1CSInstance}
    {U1 : CycleRelaxedR1CSInstance 2 4 PallasFp}
    {u1 : CycleR1CSInstance 2 4 PallasFp}
    {commT1 : CurvePoint PallasFp}
    (hrW : rU1.commW.isOnCurve = true) (hrE : rU1.commE.isOnCurve = true)
    (hrX : rU1.x.size = 2) (hrU : rU1.u.toNat < Pasta.p)
    (hRun : CycleRunningValid BellaNova.Pallas.b 64 U1)
    (hRunX : ∀ j (hj : j < 2), limbsToNat 64 U1.x[j] < Pasta.q)
    (hRunU : U1.u.toNat + 2 ^ nifsChallBits < Pasta.p)
    (hu1W : onCurve BellaNova.Pallas.b u1.commW)
    (hu1X : ∀ j (hj : j < 2), limbsBounded 64 u1.x[j] ∧ limbsToNat 64 u1.x[j] < Pasta.q)
    (hTW : onCurve BellaNova.Pallas.b commT1)
    (hFold : rU1.toCycleInstance = secondaryNIFSFold ppDigest U1 u1 commT1) :
    verify ppDigest (RelaxedR1CSInstance.ofCycleInstance U1)
      (R1CSInstance.ofCycleInstance u1) ⟨BellaNova.Pallas.Affine.ofCurvePoint commT1⟩ = .ok rU1 := by
  obtain ⟨hU1W, hU1E, hU1X, hU1u, hU1cyc⟩ := toCycleInstanceWith_ofCycleInstance_relaxed hRun hRunX
  obtain ⟨hu1W', hu1X', hu1cyc⟩ := toCycleInstanceWith_ofCycleInstance_r1cs hu1W hu1X
  have hTW' := BellaNova.Pallas.Affine.isOnCurve_ofCurvePoint hTW
  have hTcyc := BellaNova.Pallas.Affine.toCurvePoint_ofCurvePoint hTW
  have hnw : (RelaxedR1CSInstance.ofCycleInstance U1).u.toNat + 2 ^ nifsChallBits < min Pasta.p Pasta.q := by
    have : Pasta.p < Pasta.q := pasta_p_lt_vesta_modulus
    omega
  obtain ⟨hfW, hfE, hfu, hfX, hfcyc⟩ := toCycleInstanceWith_fold_eq_cycleNovaNIFSVerifyWith ppDigest
    (RelaxedR1CSInstance.ofCycleInstance U1) (R1CSInstance.ofCycleInstance u1)
    (BellaNova.Pallas.Affine.ofCurvePoint commT1) hU1W hU1E hu1W' hTW' hU1X hu1X' hnw
  have hrLt := challenge_lt ppDigest (RelaxedR1CSInstance.ofCycleInstance U1)
    (R1CSInstance.ofCycleInstance u1) (BellaNova.Pallas.Affine.ofCurvePoint commT1)
  have hfU_lt : (RelaxedR1CSInstance.fold (RelaxedR1CSInstance.ofCycleInstance U1)
      (R1CSInstance.ofCycleInstance u1) (BellaNova.Pallas.Affine.ofCurvePoint commT1)
      (challenge ppDigest (RelaxedR1CSInstance.ofCycleInstance U1)
        (R1CSInstance.ofCycleInstance u1) (BellaNova.Pallas.Affine.ofCurvePoint commT1))).u.toNat < Pasta.p := by
    omega
  have hInputEq : toCycleNIFSInputWith 2 ppDigest (RelaxedR1CSInstance.ofCycleInstance U1)
      (R1CSInstance.ofCycleInstance u1) (BellaNova.Pallas.Affine.ofCurvePoint commT1) =
      ⟨ppDigest, U1, u1, commT1⟩ := by
    unfold toCycleNIFSInputWith; rw [hU1cyc, hu1cyc, hTcyc]
  have hcycEq : (RelaxedR1CSInstance.fold (RelaxedR1CSInstance.ofCycleInstance U1)
      (R1CSInstance.ofCycleInstance u1) (BellaNova.Pallas.Affine.ofCurvePoint commT1)
      (challenge ppDigest (RelaxedR1CSInstance.ofCycleInstance U1)
        (R1CSInstance.ofCycleInstance u1) (BellaNova.Pallas.Affine.ofCurvePoint commT1))).toCycleInstanceWith 2 =
      rU1.toCycleInstanceWith 2 := by
    rw [hfcyc, hInputEq]; exact hFold.symm
  have hrU1_eq : rU1 = _ := (ofCycleInstance_toCycleInstanceWith_relaxed hrW hrE hrU hrX).symm.trans
    (hcycEq ▸ ofCycleInstance_toCycleInstanceWith_relaxed hfW hfE hfU_lt hfX)
  exact (verify_eq_ok_iff ..).mpr ⟨hU1W, hU1E, hu1W', hTW', hU1X.trans hu1X'.symm, hnw, hrU1_eq⟩

/-- Exact iff characterization of `Pallas.NIFS.proveChecked` (via `Std.WP` `vcgen`). -/
theorem proveChecked_eq_ok_iff (ppDigest : PallasFp) (shape : R1CSShape VestaFp)
    (ck : BellaNova.Pallas.GeneratorParams) (U1 : RelaxedR1CSInstance) (W1 : RelaxedR1CSWitness VestaFp)
    (u2 : R1CSInstance) (W2 : R1CSWitness VestaFp) (rT : VestaFp)
    (res : NIFSProof × RelaxedR1CSInstance × RelaxedR1CSWitness VestaFp) :
    proveChecked ppDigest shape ck U1 W1 u2 W2 rT = .ok res ↔
      shape.isWellFormed = true ∧ shape.minGenerators ≤ ck.gens.size ∧
      W1.W.size = shape.numAux ∧ W1.E.size = shape.numCons ∧ W2.W.size = shape.numAux ∧
      U1.x.size = shape.numPub ∧ u2.x.size = shape.numPub ∧
      res = prove ppDigest shape ck U1 W1 u2 W2 rT := by
  have hfwd : shape.isWellFormed = true → shape.minGenerators ≤ ck.gens.size →
      W1.W.size = shape.numAux → W1.E.size = shape.numCons → W2.W.size = shape.numAux →
      U1.x.size = shape.numPub → u2.x.size = shape.numPub →
      proveChecked ppDigest shape ck U1 W1 u2 W2 rT = .ok (prove ppDigest shape ck U1 W1 u2 W2 rT) := by
    intro hwf hck hW1 hE1 hW2 hX1 hX2
    have hCT := (commitTChecked_eq_ok_iff shape ck U1 W1 u2 W2 rT _).mpr
      ⟨hwf, le_trans (Nat.le_max_right _ _) hck, hW1, hW2, hX1, hX2, rfl⟩
    have hTsz : (commitT shape ck U1 W1 u2 W2 rT).1.size = shape.numCons := by
      unfold commitT; split_ifs <;> simp [computeCrossTermFast_eq, computeCrossTerm_size]
    have hFoldW := (RelaxedR1CSWitness.foldChecked_eq_ok_iff W1 W2 (commitT shape ck U1 W1 u2 W2 rT).1 rT
      (challenge ppDigest U1 u2 (commitT shape ck U1 W1 u2 W2 rT).2) _).mpr ⟨hW1.trans hW2.symm, hE1.trans hTsz.symm, rfl⟩
    have hFoldU := (RelaxedR1CSInstance.foldChecked_eq_ok_iff U1 u2 (commitT shape ck U1 W1 u2 W2 rT).2
      (challenge ppDigest U1 u2 (commitT shape ck U1 W1 u2 W2 rT).2) _).mpr ⟨hX1.trans hX2.symm, rfl⟩
    unfold proveChecked prove
    simp only [hwf, Bool.not_true, Bool.false_eq_true, ↓reduceIte, show ¬ shape.minGenerators > ck.gens.size by omega,
      hW1, hE1, hW2, hX1, hX2, bne_self_eq_false, bind, Except.bind, pure, Except.pure, hCT, task_get_spawn, hFoldW, hFoldU]
  refine ⟨fun hok => ?_, fun ⟨hwf, hck, hW1, hE1, hW2, hX1, hX2, hr⟩ => hr ▸ hfwd hwf hck hW1 hE1 hW2 hX1 hX2⟩
  have hP := except_of_triple_top (prog := proveChecked ppDigest shape ck U1 W1 u2 W2 rT) (P := True)
    (Q := fun _ => shape.isWellFormed = true ∧ shape.minGenerators ≤ ck.gens.size ∧
      W1.W.size = shape.numAux ∧ W1.E.size = shape.numCons ∧ W2.W.size = shape.numAux ∧
      U1.x.size = shape.numPub ∧ u2.x.size = shape.numPub) (by
        have hct := triple_top_of_except (commitTChecked shape ck U1 W1 u2 W2 rT)
        have hfw := fun T' r' => triple_top_of_except (W1.foldChecked W2 T' rT r')
        have hfu := fun t : Task (Except String RelaxedR1CSInstance) => triple_top_of_except t.get
        unfold proveChecked; vcgen [hct, hfw, hfu] <;> simp_all) trivial hok
  obtain ⟨hwf, hck, hW1, hE1, hW2, hX1, hX2⟩ := hP
  rw [hfwd hwf hck hW1 hE1 hW2 hX1 hX2] at hok; cases hok
  exact ⟨hwf, hck, hW1, hE1, hW2, hX1, hX2, rfl⟩

theorem prove_verify_complete {ck : BellaNova.Pallas.GeneratorParams}
    (hPed : PedersenHomomorphic ck) (ppDigest : PallasFp) (shape : R1CSShape VestaFp)
    {U1 : RelaxedR1CSInstance} {W1 : RelaxedR1CSWitness VestaFp}
    {u2 : R1CSInstance} {W2 : R1CSWitness VestaFp}
    (h1 : isSatRelaxed shape ck U1 W1 = true) (h2 : isSat shape ck u2 W2 = true)
    (hNoWrap : U1.u.toNat + 2 ^ nifsChallBits < min Pasta.p Pasta.q) (rT : VestaFp := 0) :
    let (proof, U', W') := prove ppDigest shape ck U1 W1 u2 W2 rT
    proveChecked ppDigest shape ck U1 W1 u2 W2 rT = .ok (proof, U', W') ∧
    verify ppDigest U1 u2 proof = .ok U' ∧ isSatRelaxed shape ck U' W' = true ∧
    U'.commW.isOnCurve = true ∧ U'.commE.isOnCurve = true ∧
    U'.u.toNat = U1.u.toNat + (challenge ppDigest U1 u2 proof.commT).toNat ∧ U'.x.size = shape.numPub ∧
    U'.toCycleInstanceWith shape.numPub =
      cycleNovaNIFSVerifyWith (rate := nifsRate) (by decide)
        (poseidonPerm BellaNova.Pallas.poseidonT3Params) nifsLimbWidth qLimbsPallas nifsChallBits
        (toCycleNIFSInputWith shape.numPub ppDigest U1 u2 proof.commT) := by
  obtain ⟨hck, ⟨hwf, hW1, hE1, hX1, _⟩, hcW1, hcE1⟩ := (isSatRelaxed_eq_true_iff hPed shape U1 W1).mp h1
  obtain ⟨_, ⟨_, hW2, hX2, _⟩, hcW2⟩ := (isSat_eq_true_iff shape ck u2 W2).mp h2
  have hAux := le_trans (Nat.le_max_left _ _) hck; have hCons := le_trans (Nat.le_max_right _ _) hck
  dsimp only [prove]; rw [task_get_spawn]
  set T := (commitT shape ck U1 W1 u2 W2 rT).1; set commT := (commitT shape ck U1 W1 u2 W2 rT).2
  set r := challenge ppDigest U1 u2 commT
  have hTspec := commitT_eq_spec hPed shape U1 W1 u2 W2 rT hCons
  have hver : verify ppDigest U1 u2 ⟨commT⟩ = .ok (U1.fold u2 commT r) := (verify_eq_ok_iff ..).mpr
    ⟨hcW1 ▸ hPed.commitBlindedAffine_isOnCurve W1.W W1.rW (hW1 ▸ hAux),
     hcE1 ▸ hPed.commitBlindedAffine_isOnCurve W1.E W1.rE (hE1 ▸ hCons),
     hcW2 ▸ hPed.commitBlindedAffine_isOnCurve W2.W W2.rW (hW2 ▸ hAux),
     by change commT.isOnCurve = true; rw [show commT = _ from hTspec.2]
        exact hPed.commitBlindedAffine_isOnCurve T rT (by rw [show T = _ from hTspec.1, computeCrossTerm_size]; exact hCons),
     hX1.trans hX2.symm, hNoWrap, rfl⟩
  have hcyc := toCycleInstanceWith_of_verify_ok hX1 hver
  exact ⟨(proveChecked_eq_ok_iff ..).mpr ⟨hwf, hck, hW1, hE1, hW2, hX1, hX2, rfl⟩,
    hver, (isSatRelaxed_fold hPed shape h1 h2 rT r).2.2.2, hcyc.1, hcyc.2.1, hcyc.2.2.1, hcyc.2.2.2.1, hcyc.2.2.2.2⟩

end NIFS
end Pallas

/-! ## Section 3: Vesta-Side Native ↔ In-Circuit NIFS & Completeness -/

namespace Vesta

/-- Unconditional 2-point batch folding spec on Vesta via `LawfulCommitmentCurve`. -/
theorem foldPair_spec_of_pasta (P1 Q1 P2 Q2 : BellaNova.Vesta.Affine) (r : PallasFp)
    (hP1 : P1.isOnCurve = true) (hQ1 : Q1.isOnCurve = true)
    (hP2 : P2.isOnCurve = true) (hQ2 : Q2.isOnCurve = true) :
    let j1 := if r == PallasFp.zero then P1.toJacobian else P1.toJacobian.add (Q1.scalarMul r)
    let j2 := if r == PallasFp.zero then P2.toJacobian else P2.toJacobian.add (Q2.scalarMul r)
    let aff := BellaNova.Vesta.batchToAffine #[j1, j2]
    (aff.getD 0 BellaNova.Vesta.Affine.inf).isOnCurve = true ∧
    (aff.getD 1 BellaNova.Vesta.Affine.inf).isOnCurve = true ∧
    toMathlib (aff.getD 0 BellaNova.Vesta.Affine.inf) = toMathlib P1 + r.toNat • toMathlib Q1 ∧
    toMathlib (aff.getD 1 BellaNova.Vesta.Affine.inf) = toMathlib P2 + r.toNat • toMathlib Q2 :=
  foldPair_spec_generic (C := instLawfulCommitmentCurveVesta) P1 Q1 P2 Q2 r hP1 hQ1 hP2 hQ2

/-- `Vesta.RelaxedR1CSInstance.default` maps to `defaultCycleRelaxedInstance`. -/
theorem toCycleInstanceWith_default (arity : Nat) :
    (RelaxedR1CSInstance.default arity).toCycleInstanceWith arity =
      defaultCycleRelaxedInstance (F := VestaFp) arity 4 := by
  unfold RelaxedR1CSInstance.default RelaxedR1CSInstance.toCycleInstanceWith defaultCycleRelaxedInstance
  have hinf : BellaNova.Vesta.Affine.inf.toCurvePoint = CurvePoint.inf := by
    simp [BellaNova.Vesta.Affine.toCurvePoint, BellaNova.Vesta.Affine.inf]
  have hu0 : VestaFp.ofNat PallasFp.zero.toNat = 0 := by
    rw [show PallasFp.zero.toNat = 0 from FieldModel.toNat_zero (F := PallasFp)]; rfl
  exact congr (congr (congr (congrArg CycleRelaxedR1CSInstance.mk hinf) hinf) hu0)
    (xLimbs_default_generic (F := PallasFp) (B := VestaFp) arity)

theorem cycleRunningValid_toCycleInstanceWith {arity : Nat} {U : RelaxedR1CSInstance}
    (hW : U.commW.isOnCurve = true) (hE : U.commE.isOnCurve = true) :
    CycleRunningValid BellaNova.Vesta.b 64 (U.toCycleInstanceWith arity) :=
  ⟨onCurve_toCurvePoint hW, onCurve_toCurvePoint hE, fun _ _ => by
    simp only [RelaxedR1CSInstance.toCycleInstanceWith, Vector.getElem_ofFn]
    exact limbsBounded_natToLimbs vesta_two_pow_64_le _⟩

theorem toCycleInstanceWith_r1cs_x_canonical {arity : Nat} (u : R1CSInstance) (j : Nat) (hj : j < arity) :
    limbsBounded 64 (u.toCycleInstanceWith arity).x[j] ∧
    limbsToNat 64 (u.toCycleInstanceWith arity).x[j] < Pasta.p := by
  simp only [R1CSInstance.toCycleInstanceWith, Vector.getElem_ofFn]
  exact xLimbs_canonical_generic (F := PallasFp) (B := VestaFp) vesta_two_pow_64_le pasta_p_lt_2_256 u.x j

theorem toCycleInstanceWith_relaxed_x_canonical {arity : Nat} (U : RelaxedR1CSInstance) (j : Nat) (hj : j < arity) :
    limbsBounded 64 (U.toCycleInstanceWith arity).x[j] ∧
    limbsToNat 64 (U.toCycleInstanceWith arity).x[j] < Pasta.p := by
  simp only [RelaxedR1CSInstance.toCycleInstanceWith, Vector.getElem_ofFn]
  exact xLimbs_canonical_generic (F := PallasFp) (B := VestaFp) vesta_two_pow_64_le pasta_p_lt_2_256 U.x j

theorem ofCycleInstance_toCycleInstanceWith_r1cs {arity : Nat} {u : R1CSInstance}
    (hW : u.commW.isOnCurve = true) (hx : u.x.size = arity) :
    R1CSInstance.ofCycleInstance (u.toCycleInstanceWith arity) = u := by
  cases u with | mk cW xs =>
  simp only [R1CSInstance.ofCycleInstance, R1CSInstance.toCycleInstanceWith] at hx ⊢
  exact congrArg₂ R1CSInstance.mk (BellaNova.Vesta.Affine.ofCurvePoint_toCurvePoint hW)
    (ofCycle_toCycle_x_generic (F := PallasFp) (B := VestaFp) vesta_two_pow_64_le pasta_p_lt_2_256 hx)

theorem ofCycleInstance_toCycleInstanceWith_relaxed {arity : Nat} {U : RelaxedR1CSInstance}
    (hW : U.commW.isOnCurve = true) (hE : U.commE.isOnCurve = true) (hx : U.x.size = arity) :
    RelaxedR1CSInstance.ofCycleInstance (U.toCycleInstanceWith arity) = U := by
  cases U with | mk cW cE u xs =>
  simp only [RelaxedR1CSInstance.ofCycleInstance, RelaxedR1CSInstance.toCycleInstanceWith] at hx ⊢
  refine congr (congr (congr (congrArg RelaxedR1CSInstance.mk
    (BellaNova.Vesta.Affine.ofCurvePoint_toCurvePoint hW))
    (BellaNova.Vesta.Affine.ofCurvePoint_toCurvePoint hE)) ?_)
    (ofCycle_toCycle_x_generic (F := PallasFp) (B := VestaFp) vesta_two_pow_64_le pasta_p_lt_2_256 hx)
  have huQ : u.toNat < Pasta.q := lt_trans (FieldModel.toNat_lt (F := PallasFp) u) pasta_p_lt_vesta_modulus
  rw [VestaFp.toNat_natCast, Nat.mod_eq_of_lt huQ]; exact FieldModel.cast_toNat (F := PallasFp) u

theorem toCycleInstanceWith_ofCycleInstance_r1cs {arity : Nat}
    {u : CycleR1CSInstance arity 4 VestaFp}
    (hW : onCurve BellaNova.Vesta.b u.commW)
    (hx : ∀ (j : Nat) (hj : j < arity), limbsBounded 64 u.x[j] ∧ limbsToNat 64 u.x[j] < Pasta.p) :
    (R1CSInstance.ofCycleInstance u).commW.isOnCurve = true ∧
    (R1CSInstance.ofCycleInstance u).x.size = arity ∧
    (R1CSInstance.ofCycleInstance u).toCycleInstanceWith arity = u := by
  cases u with | mk cW xs =>
  refine ⟨BellaNova.Vesta.Affine.isOnCurve_ofCurvePoint hW, by simp [R1CSInstance.ofCycleInstance], ?_⟩
  simp only [R1CSInstance.ofCycleInstance, R1CSInstance.toCycleInstanceWith] at hW hx ⊢
  exact congrArg₂ CycleR1CSInstance.mk (BellaNova.Vesta.Affine.toCurvePoint_ofCurvePoint hW)
    (toCycle_ofCycle_x_generic (F := PallasFp) (B := VestaFp) vesta_two_pow_64_le hx)

theorem toCycleInstanceWith_ofCycleInstance_relaxed {arity : Nat}
    {U : CycleRelaxedR1CSInstance arity 4 VestaFp}
    (hValid : CycleRunningValid BellaNova.Vesta.b 64 U)
    (hx : ∀ (j : Nat) (hj : j < arity), limbsToNat 64 U.x[j] < Pasta.p)
    (hu : U.u.toNat < Pasta.p) :
    (RelaxedR1CSInstance.ofCycleInstance U).commW.isOnCurve = true ∧
    (RelaxedR1CSInstance.ofCycleInstance U).commE.isOnCurve = true ∧
    (RelaxedR1CSInstance.ofCycleInstance U).x.size = arity ∧
    (RelaxedR1CSInstance.ofCycleInstance U).u.toNat = U.u.toNat ∧
    (RelaxedR1CSInstance.ofCycleInstance U).toCycleInstanceWith arity = U := by
  cases U with | mk cW cE u xs =>
  obtain ⟨hW, hE, hBd⟩ := hValid
  have huNat : (PallasFp.ofNat u.toNat).toNat = u.toNat :=
    PallasFp.toNat_natCast u.toNat |>.trans (Nat.mod_eq_of_lt hu)
  refine ⟨BellaNova.Vesta.Affine.isOnCurve_ofCurvePoint hW,
    BellaNova.Vesta.Affine.isOnCurve_ofCurvePoint hE,
    by simp [RelaxedR1CSInstance.ofCycleInstance], huNat, ?_⟩
  simp only [RelaxedR1CSInstance.ofCycleInstance, RelaxedR1CSInstance.toCycleInstanceWith]
  exact congr (congr (congr (congrArg CycleRelaxedR1CSInstance.mk
    (BellaNova.Vesta.Affine.toCurvePoint_ofCurvePoint hW))
    (BellaNova.Vesta.Affine.toCurvePoint_ofCurvePoint hE))
    (by rw [huNat]; exact FieldModel.cast_toNat (F := VestaFp) u))
    (toCycle_ofCycle_x_generic (F := PallasFp) (B := VestaFp) vesta_two_pow_64_le fun j hj => ⟨hBd j hj, hx j hj⟩)

namespace NIFS

theorem challengeFull_eq {arity : Nat} (ppDigest : VestaFp)
    (U1 : RelaxedR1CSInstance) (u2 : R1CSInstance) (commT : BellaNova.Vesta.Affine) (hx : U1.x.size = arity) :
    challengeFull ppDigest U1 u2 commT =
      cycleNovaNIFSChallengeWith (rate := nifsRate) (by decide)
        (poseidonPerm BellaNova.Vesta.poseidonT3Params) (toCycleNIFSInputWith arity ppDigest U1 u2 commT) := by
  subst hx; rfl

theorem challenge_toNat (ppDigest : VestaFp)
    (U1 : RelaxedR1CSInstance) (u2 : R1CSInstance) (commT : BellaNova.Vesta.Affine) :
    (challenge ppDigest U1 u2 commT).toNat = (challengeFull ppDigest U1 u2 commT).toNat % 2 ^ nifsChallBits := by
  unfold challenge; rw [PallasFp.toNat_natCast]
  exact Nat.mod_eq_of_lt (lt_trans (Nat.mod_lt _ (Nat.two_pow_pos _)) two_pow_128_lt_p)

theorem challenge_lt (ppDigest : VestaFp)
    (U1 : RelaxedR1CSInstance) (u2 : R1CSInstance) (commT : BellaNova.Vesta.Affine) :
    (challenge ppDigest U1 u2 commT).toNat < 2 ^ nifsChallBits := by
  rw [challenge_toNat]; exact Nat.mod_lt _ (Nat.two_pow_pos _)

theorem toCycleInstanceWith_fold_eq_cycleNovaNIFSVerifyWith {arity : Nat}
    (ppDigest : VestaFp) (U1 : RelaxedR1CSInstance) (u2 : R1CSInstance) (commT : BellaNova.Vesta.Affine)
    (hW1 : U1.commW.isOnCurve = true) (hE1 : U1.commE.isOnCurve = true)
    (hW2 : u2.commW.isOnCurve = true) (hT : commT.isOnCurve = true)
    (hX1 : U1.x.size = arity) (hX2 : u2.x.size = arity)
    (hNoWrap : U1.u.toNat + 2 ^ nifsChallBits < min Pasta.p Pasta.q) :
    let r := challenge ppDigest U1 u2 commT
    let U' := RelaxedR1CSInstance.fold U1 u2 commT r
    U'.commW.isOnCurve = true ∧ U'.commE.isOnCurve = true ∧
    U'.u.toNat = U1.u.toNat + r.toNat ∧ U'.x.size = arity ∧
    U'.toCycleInstanceWith arity =
      cycleNovaNIFSVerifyWith (rate := nifsRate) (by decide)
        (poseidonPerm BellaNova.Vesta.poseidonT3Params) nifsLimbWidth pLimbsVesta nifsChallBits
        (toCycleNIFSInputWith arity ppDigest U1 u2 commT) := by
  dsimp only; set r := challenge ppDigest U1 u2 commT; set U' := RelaxedR1CSInstance.fold U1 u2 commT r
  have hrLt : r.toNat < 2 ^ nifsChallBits := challenge_lt ppDigest U1 u2 commT
  have hPair := foldPair_spec_of_pasta U1.commW u2.commW U1.commE commT r hW1 hW2 hE1 hT
  have hU'_u : U'.u.toNat = U1.u.toNat + r.toNat := by
    have hadd : (U1.u + r).toNat = (U1.u.toNat + r.toNat) % Pasta.p := FieldModel.toNat_add U1.u r
    change (U1.u + r).toNat = _; rw [hadd, Nat.mod_eq_of_lt (by omega)]
  refine ⟨hPair.1, hPair.2.1, hU'_u, by change (vecAddScaled U1.x u2.x r).size = arity; rw [vecAddScaled_size, hX1, hX2, max_self], ?_⟩
  unfold cycleNovaNIFSVerifyWith; rw [← challengeFull_eq ppDigest U1 u2 commT hX1]
  exact toCycleFold_eq_generic (C := instLawfulCommitmentCurveVesta)
    vesta_three_lt_q vesta_b_ne_zero vesta_two_pow_64_le pasta_p_lt_2_256 two_pow_128_lt_p
    BellaNova.Vesta.Affine.toCurvePoint (fun _ => onCurve_toCurvePoint)
    (fun P hP => by change P.isOnCurve = true at hP; unfold LawfulCommitmentCurve.toG instLawfulCommitmentCurveVesta toMathlib toWeierstrassOrZero; simp only [hP, ↓reduceDIte])
    limbsToNat_pLimbsVesta U1.commW U1.commE u2.commW commT U'.commW U'.commE U1.u U1.x u2.x
    (challengeFull ppDigest U1 u2 commT) r hW1 hE1 hW2 hT hPair.1 hPair.2.1 hPair.2.2.1 hPair.2.2.2
    (challenge_toNat ppDigest U1 u2 commT) hU'_u

/-- Exact iff characterization of `Vesta.NIFS.verify` (via `Std.WP` `vcgen`). -/
theorem verify_eq_ok_iff (ppDigest : VestaFp) (U1 : RelaxedR1CSInstance) (u2 : R1CSInstance)
    (proof : NIFSProof) (U' : RelaxedR1CSInstance) :
    verify ppDigest U1 u2 proof = .ok U' ↔
      U1.commW.isOnCurve = true ∧ U1.commE.isOnCurve = true ∧ u2.commW.isOnCurve = true ∧
      proof.commT.isOnCurve = true ∧ U1.x.size = u2.x.size ∧
      U1.u.toNat + 2 ^ nifsChallBits < min Pasta.p Pasta.q ∧
      U' = RelaxedR1CSInstance.fold U1 u2 proof.commT (challenge ppDigest U1 u2 proof.commT) := by
  refine except_eq_ok_iff_of_triples (prog := verify ppDigest U1 u2 proof)
    (Q := fun v => U1.commW.isOnCurve = true ∧ U1.commE.isOnCurve = true ∧ u2.commW.isOnCurve = true ∧
      proof.commT.isOnCurve = true ∧ U1.x.size = u2.x.size ∧ U1.u.toNat + 2 ^ nifsChallBits < min Pasta.p Pasta.q ∧
      v = RelaxedR1CSInstance.fold U1 u2 proof.commT (challenge ppDigest U1 u2 proof.commT)) ?_ ?_ U'
  · unfold verify; vcgen <;> simp_all
  · rintro _ ⟨hW1, hE1, hW2, hT, hX, hU, rfl⟩; unfold verify; vcgen <;> simp_all; omega

/-- Named `Prop` verification spec for `Vesta.NIFS.verify` (avoiding `min Pasta.p Pasta.q`
`Decidable` reduction inside `Type` structure elaborators). -/
structure VerifyProp (ppDigest : VestaFp) (U1 : RelaxedR1CSInstance) (u2 : R1CSInstance)
    (proof : NIFSProof) (U' : RelaxedR1CSInstance) : Prop where
  commW1_onCurve : U1.commW.isOnCurve = true
  commE1_onCurve : U1.commE.isOnCurve = true
  commW2_onCurve : u2.commW.isOnCurve = true
  commT_onCurve : proof.commT.isOnCurve = true
  x_size_eq : U1.x.size = u2.x.size
  u_noWrap : U1.u.toNat + 2 ^ nifsChallBits < Pasta.p
  out_eq : U' = RelaxedR1CSInstance.fold U1 u2 proof.commT (challenge ppDigest U1 u2 proof.commT)

theorem verify_iff_verifyProp (ppDigest : VestaFp) (U1 : RelaxedR1CSInstance) (u2 : R1CSInstance)
    (proof : NIFSProof) (U' : RelaxedR1CSInstance) :
    verify ppDigest U1 u2 proof = .ok U' ↔ VerifyProp ppDigest U1 u2 proof U' := by
  have hpq : min Pasta.p Pasta.q = Pasta.p := Nat.min_eq_left (Nat.le_of_lt pasta_p_lt_vesta_modulus)
  rw [verify_eq_ok_iff, hpq]
  exact ⟨fun ⟨h1, h2, h3, h4, h5, h6, h7⟩ => ⟨h1, h2, h3, h4, h5, h6, h7⟩,
    fun ⟨h1, h2, h3, h4, h5, h6, h7⟩ => ⟨h1, h2, h3, h4, h5, h6, h7⟩⟩

theorem toCycleInstanceWith_of_verify_ok {arity : Nat} {ppDigest : VestaFp}
    {U1 U' : RelaxedR1CSInstance} {u2 : R1CSInstance} {proof : NIFSProof}
    (hX : U1.x.size = arity) (hver : verify ppDigest U1 u2 proof = .ok U') :
    U'.commW.isOnCurve = true ∧ U'.commE.isOnCurve = true ∧
    U'.u.toNat = U1.u.toNat + (challenge ppDigest U1 u2 proof.commT).toNat ∧ U'.x.size = arity ∧
    U'.toCycleInstanceWith arity =
      cycleNovaNIFSVerifyWith (rate := nifsRate) (by decide)
        (poseidonPerm BellaNova.Vesta.poseidonT3Params) nifsLimbWidth pLimbsVesta nifsChallBits
        (toCycleNIFSInputWith arity ppDigest U1 u2 proof.commT) := by
  obtain ⟨hW1, hE1, hW2, hT, hXeq, hNoWrap, rfl⟩ := (verify_eq_ok_iff ..).mp hver
  exact toCycleInstanceWith_fold_eq_cycleNovaNIFSVerifyWith ppDigest U1 u2 proof.commT
    hW1 hE1 hW2 hT hX (hXeq.symm.trans hX) hNoWrap

theorem verify_of_cycleFold_eq {ppDigest : VestaFp}
    {rU2 : RelaxedR1CSInstance}
    {U2 : CycleRelaxedR1CSInstance 2 4 VestaFp}
    {u2 : CycleR1CSInstance 2 4 VestaFp}
    {commT2 : CurvePoint VestaFp}
    (hrW : rU2.commW.isOnCurve = true) (hrE : rU2.commE.isOnCurve = true)
    (hrX : rU2.x.size = 2)
    (hRun : CycleRunningValid BellaNova.Vesta.b 64 U2)
    (hRunX : ∀ j (hj : j < 2), limbsToNat 64 U2.x[j] < Pasta.p)
    (hRunU : U2.u.toNat + 2 ^ nifsChallBits < Pasta.p)
    (hu2W : onCurve BellaNova.Vesta.b u2.commW)
    (hu2X : ∀ j (hj : j < 2), limbsBounded 64 u2.x[j] ∧ limbsToNat 64 u2.x[j] < Pasta.p)
    (hTW : onCurve BellaNova.Vesta.b commT2)
    (hFold : rU2.toCycleInstance = primaryNIFSFold ppDigest U2 u2 commT2) :
    verify ppDigest (RelaxedR1CSInstance.ofCycleInstance U2)
      (R1CSInstance.ofCycleInstance u2) ⟨BellaNova.Vesta.Affine.ofCurvePoint commT2⟩ = .ok rU2 := by
  have hu2_lt : U2.u.toNat < Pasta.p := lt_of_le_of_lt (Nat.le_add_right _ _) hRunU
  obtain ⟨hU2W, hU2E, hU2X, hU2u, hU2cyc⟩ := toCycleInstanceWith_ofCycleInstance_relaxed hRun hRunX hu2_lt
  obtain ⟨hu2W', hu2X', hu2cyc⟩ := toCycleInstanceWith_ofCycleInstance_r1cs hu2W hu2X
  have hTW' := BellaNova.Vesta.Affine.isOnCurve_ofCurvePoint hTW
  have hTcyc := BellaNova.Vesta.Affine.toCurvePoint_ofCurvePoint hTW
  have hnw : (RelaxedR1CSInstance.ofCycleInstance U2).u.toNat + 2 ^ nifsChallBits < min Pasta.p Pasta.q := by
    have : Pasta.p < Pasta.q := pasta_p_lt_vesta_modulus
    omega
  obtain ⟨hfW, hfE, _, hfX, hfcyc⟩ := toCycleInstanceWith_fold_eq_cycleNovaNIFSVerifyWith ppDigest
    (RelaxedR1CSInstance.ofCycleInstance U2) (R1CSInstance.ofCycleInstance u2)
    (BellaNova.Vesta.Affine.ofCurvePoint commT2) hU2W hU2E hu2W' hTW' hU2X hu2X' hnw
  have hInputEq : toCycleNIFSInputWith 2 ppDigest (RelaxedR1CSInstance.ofCycleInstance U2)
      (R1CSInstance.ofCycleInstance u2) (BellaNova.Vesta.Affine.ofCurvePoint commT2) =
      ⟨ppDigest, U2, u2, commT2⟩ := by
    unfold toCycleNIFSInputWith; rw [hU2cyc, hu2cyc, hTcyc]
  have hcycEq : (RelaxedR1CSInstance.fold (RelaxedR1CSInstance.ofCycleInstance U2)
      (R1CSInstance.ofCycleInstance u2) (BellaNova.Vesta.Affine.ofCurvePoint commT2)
      (challenge ppDigest (RelaxedR1CSInstance.ofCycleInstance U2)
        (R1CSInstance.ofCycleInstance u2) (BellaNova.Vesta.Affine.ofCurvePoint commT2))).toCycleInstanceWith 2 =
      rU2.toCycleInstanceWith 2 := by
    rw [hfcyc, hInputEq]; exact hFold.symm
  have hrU2_eq : rU2 = _ := (ofCycleInstance_toCycleInstanceWith_relaxed hrW hrE hrX).symm.trans
    (hcycEq ▸ ofCycleInstance_toCycleInstanceWith_relaxed hfW hfE hfX)
  exact (verify_eq_ok_iff ..).mpr ⟨hU2W, hU2E, hu2W', hTW', hU2X.trans hu2X'.symm, hnw, hrU2_eq⟩

/-- Exact iff characterization of `Vesta.NIFS.proveChecked` (via `Std.WP` `vcgen`). -/
theorem proveChecked_eq_ok_iff (ppDigest : VestaFp) (shape : R1CSShape PallasFp)
    (ck : BellaNova.Vesta.GeneratorParams) (U1 : RelaxedR1CSInstance) (W1 : RelaxedR1CSWitness PallasFp)
    (u2 : R1CSInstance) (W2 : R1CSWitness PallasFp) (rT : PallasFp)
    (res : NIFSProof × RelaxedR1CSInstance × RelaxedR1CSWitness PallasFp) :
    proveChecked ppDigest shape ck U1 W1 u2 W2 rT = .ok res ↔
      shape.isWellFormed = true ∧ shape.minGenerators ≤ ck.gens.size ∧
      W1.W.size = shape.numAux ∧ W1.E.size = shape.numCons ∧ W2.W.size = shape.numAux ∧
      U1.x.size = shape.numPub ∧ u2.x.size = shape.numPub ∧
      res = prove ppDigest shape ck U1 W1 u2 W2 rT := by
  have hfwd : shape.isWellFormed = true → shape.minGenerators ≤ ck.gens.size →
      W1.W.size = shape.numAux → W1.E.size = shape.numCons → W2.W.size = shape.numAux →
      U1.x.size = shape.numPub → u2.x.size = shape.numPub →
      proveChecked ppDigest shape ck U1 W1 u2 W2 rT = .ok (prove ppDigest shape ck U1 W1 u2 W2 rT) := by
    intro hwf hck hW1 hE1 hW2 hX1 hX2
    have hCT := (commitTChecked_eq_ok_iff shape ck U1 W1 u2 W2 rT _).mpr
      ⟨hwf, le_trans (Nat.le_max_right _ _) hck, hW1, hW2, hX1, hX2, rfl⟩
    have hTsz : (commitT shape ck U1 W1 u2 W2 rT).1.size = shape.numCons := by
      unfold commitT; split_ifs <;> simp [computeCrossTermFast_eq, computeCrossTerm_size]
    have hFoldW := (RelaxedR1CSWitness.foldChecked_eq_ok_iff W1 W2 (commitT shape ck U1 W1 u2 W2 rT).1 rT
      (challenge ppDigest U1 u2 (commitT shape ck U1 W1 u2 W2 rT).2) _).mpr ⟨hW1.trans hW2.symm, hE1.trans hTsz.symm, rfl⟩
    have hFoldU := (RelaxedR1CSInstance.foldChecked_eq_ok_iff U1 u2 (commitT shape ck U1 W1 u2 W2 rT).2
      (challenge ppDigest U1 u2 (commitT shape ck U1 W1 u2 W2 rT).2) _).mpr ⟨hX1.trans hX2.symm, rfl⟩
    unfold proveChecked prove
    simp only [hwf, Bool.not_true, Bool.false_eq_true, ↓reduceIte, show ¬ shape.minGenerators > ck.gens.size by omega,
      hW1, hE1, hW2, hX1, hX2, bne_self_eq_false, bind, Except.bind, pure, Except.pure, hCT, task_get_spawn, hFoldW, hFoldU]
  refine ⟨fun hok => ?_, fun ⟨hwf, hck, hW1, hE1, hW2, hX1, hX2, hr⟩ => hr ▸ hfwd hwf hck hW1 hE1 hW2 hX1 hX2⟩
  have hP := except_of_triple_top (prog := proveChecked ppDigest shape ck U1 W1 u2 W2 rT) (P := True)
    (Q := fun _ => shape.isWellFormed = true ∧ shape.minGenerators ≤ ck.gens.size ∧
      W1.W.size = shape.numAux ∧ W1.E.size = shape.numCons ∧ W2.W.size = shape.numAux ∧
      U1.x.size = shape.numPub ∧ u2.x.size = shape.numPub) (by
        have hct := triple_top_of_except (commitTChecked shape ck U1 W1 u2 W2 rT)
        have hfw := fun T' r' => triple_top_of_except (W1.foldChecked W2 T' rT r')
        have hfu := fun t : Task (Except String RelaxedR1CSInstance) => triple_top_of_except t.get
        unfold proveChecked; vcgen [hct, hfw, hfu] <;> simp_all) trivial hok
  obtain ⟨hwf, hck, hW1, hE1, hW2, hX1, hX2⟩ := hP
  rw [hfwd hwf hck hW1 hE1 hW2 hX1 hX2] at hok; cases hok
  exact ⟨hwf, hck, hW1, hE1, hW2, hX1, hX2, rfl⟩

theorem prove_verify_complete {ck : BellaNova.Vesta.GeneratorParams}
    (hPed : PedersenHomomorphic ck) (ppDigest : VestaFp) (shape : R1CSShape PallasFp)
    {U1 : RelaxedR1CSInstance} {W1 : RelaxedR1CSWitness PallasFp}
    {u2 : R1CSInstance} {W2 : R1CSWitness PallasFp}
    (h1 : isSatRelaxed shape ck U1 W1 = true) (h2 : isSat shape ck u2 W2 = true)
    (hNoWrap : U1.u.toNat + 2 ^ nifsChallBits < min Pasta.p Pasta.q) (rT : PallasFp := 0) :
    let (proof, U', W') := prove ppDigest shape ck U1 W1 u2 W2 rT
    proveChecked ppDigest shape ck U1 W1 u2 W2 rT = .ok (proof, U', W') ∧
    verify ppDigest U1 u2 proof = .ok U' ∧ isSatRelaxed shape ck U' W' = true ∧
    U'.commW.isOnCurve = true ∧ U'.commE.isOnCurve = true ∧
    U'.u.toNat = U1.u.toNat + (challenge ppDigest U1 u2 proof.commT).toNat ∧ U'.x.size = shape.numPub ∧
    U'.toCycleInstanceWith shape.numPub =
      cycleNovaNIFSVerifyWith (rate := nifsRate) (by decide)
        (poseidonPerm BellaNova.Vesta.poseidonT3Params) nifsLimbWidth pLimbsVesta nifsChallBits
        (toCycleNIFSInputWith shape.numPub ppDigest U1 u2 proof.commT) := by
  obtain ⟨hck, ⟨hwf, hW1, hE1, hX1, _⟩, hcW1, hcE1⟩ := (isSatRelaxed_eq_true_iff hPed shape U1 W1).mp h1
  obtain ⟨_, ⟨_, hW2, hX2, _⟩, hcW2⟩ := (isSat_eq_true_iff shape ck u2 W2).mp h2
  have hAux := le_trans (Nat.le_max_left _ _) hck; have hCons := le_trans (Nat.le_max_right _ _) hck
  dsimp only [prove]; rw [task_get_spawn]
  set T := (commitT shape ck U1 W1 u2 W2 rT).1; set commT := (commitT shape ck U1 W1 u2 W2 rT).2
  set r := challenge ppDigest U1 u2 commT
  have hTspec := commitT_eq_spec hPed shape U1 W1 u2 W2 rT hCons
  have hver : verify ppDigest U1 u2 ⟨commT⟩ = .ok (U1.fold u2 commT r) := (verify_eq_ok_iff ..).mpr
    ⟨hcW1 ▸ hPed.commitBlindedAffine_isOnCurve W1.W W1.rW (hW1 ▸ hAux),
     hcE1 ▸ hPed.commitBlindedAffine_isOnCurve W1.E W1.rE (hE1 ▸ hCons),
     hcW2 ▸ hPed.commitBlindedAffine_isOnCurve W2.W W2.rW (hW2 ▸ hAux),
     by change commT.isOnCurve = true; rw [show commT = _ from hTspec.2]
        exact hPed.commitBlindedAffine_isOnCurve T rT (by rw [show T = _ from hTspec.1, computeCrossTerm_size]; exact hCons),
     hX1.trans hX2.symm, hNoWrap, rfl⟩
  have hcyc := toCycleInstanceWith_of_verify_ok hX1 hver
  exact ⟨(proveChecked_eq_ok_iff ..).mpr ⟨hwf, hck, hW1, hE1, hW2, hX1, hX2, rfl⟩,
    hver, (isSatRelaxed_fold hPed shape h1 h2 rT r).2.2.2, hcyc.1, hcyc.2.1, hcyc.2.2.1, hcyc.2.2.2.1, hcyc.2.2.2.2⟩

end NIFS
end Vesta
end BellaNova.Nova
