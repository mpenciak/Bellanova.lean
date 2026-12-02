module

public import BellaNovaProofs.PastaField
public import BellaNovaProofs.Nova.CommitmentModel
public import BellaNovaProofs.Nova.RelaxedR1CS
public import BellaNovaProofs.Nova.PedersenBridge
public import VCVio.Schemes.VectorPedersen
public import VCVio.CryptoFoundations.HardnessAssumptions.DiscreteLogRelation
public import VCVio.CryptoFoundations.HardnessAssumptions.CollisionResistance
public import VCVio.CryptoFoundations.Rewinding.ThresholdSound
public import VCVio.CryptoFoundations.Rewinding.ThresholdBounds
public import VCVio.CryptoFoundations.RoundByRound
public import VCVio.CryptoFoundations.SigmaProtocol
public import VCVio.CryptoFoundations.CoordinateFork.SpecialSoundness
public import VCVio.CryptoFoundations.FiatShamir.Sigma.KnowledgeExtraction
public import VCVio.CryptoFoundations.FiatShamir.Sigma.Security
public import VCVio.OracleComp.Constructions.SampleableType.SchwartzZippel
public import VCVio.ProgramLogic.Tactics

/-!
# Nova Cryptographic Protocol Foundations (`I1`, `D17`)

Bridges `BellaNovaProofs` (`FieldModel`, `PallasFp`, `VestaFp`, `LawfulCommitmentCurve`, and
`LawfulCommitmentKey`) to [`Verified-zkEVM/VCVio`](https://github.com/Verified-zkEVM/VCVio)
(`docs/nova-protocol-security-design.md` §2):

1. **Diamond-free `FinEnum` / `Fintype` / `SampleableType` bridges**:
   - `FieldModel.equivFin` (`Fin (FieldModel.modulus F) ≃ F`) and `FieldModel.finEnum`.
   - `O(1)` unit enumeration `FieldModel.equivFinUnits` (`Fin (FieldModel.modulus F - 1) ≃ Fˣ`)
     and `FieldModel.unitsFinEnum` (avoiding `Subtype.finEnum`'s `O(p)` `toList` enumeration).
   - Global `FinEnum` instances for `PallasFp`, `VestaFp`, `PallasFpˣ`, and `VestaFpˣ`, from
     which Mathlib synthesizes `Fintype` and `VCVio` synthesizes `SampleableType` (`$ᵗ`).
2. **Definitional `Module F G` from prime group order (`FieldModel.moduleOfOrderDvd`)**:
   - Equips any `AddCommGroup G` satisfying `∀ P : G, FieldModel.modulus F • P = 0` with a
     `Module F G` structure whose scalar action `r • P := (FieldModel.toNat r) • P` is
     definitionally equal (`rfl`) to the `Nat`-smul action in `CommitmentModel.lean`.
3. **`commitBlindedAffine` ↔ `VectorPedersen.commitValue` bridge**:
   - Identifies `BellaNova`'s runtime `commitBlindedAffine` directly with
     `VCVio`'s `VectorPedersen.commitValue` and `DiscreteLogRelation.representationEval`.
-/

@[expose] public section

namespace BellaNova.FieldModel

section Enumeration

variable (F : Type) [FieldModel F]

/-- Canonical bijection `Fin (FieldModel.modulus F) ≃ F` via `Nat.cast` and `FieldModel.toNat`. -/
def equivFin : Fin (modulus F) ≃ F where
  toFun i := (i.val : F)
  invFun x := ⟨toNat x, toNat_lt x⟩
  left_inv i := Fin.ext (toNat_natCast_of_lt i.isLt)
  right_inv x := cast_toNat x

/-- Computable `FinEnum F` for any `[FieldModel F]` (named definition rather than global instance
to avoid colliding with `VCVio`'s `FinEnum (ZMod n)` on `ZMod p`). -/
@[instance_reducible] def finEnum : FinEnum F where
  card := modulus F
  equiv := (equivFin F).symm
  decEq := FieldModel.decEq

theorem pos_modulus_sub_one : 0 < modulus F - 1 := by
  have := one_lt_modulus (F := F); omega

instance neZero_modulus_sub_one : NeZero (modulus F - 1) :=
  ⟨Nat.ne_of_gt (pos_modulus_sub_one F)⟩

private theorem unit_toNat_pos (u : Fˣ) : 0 < toNat u.val := by
  by_contra h
  have hz : toNat u.val = 0 := by omega
  exact u.ne_zero (toNat_eq_zero.mp hz)

/-- `O(1)` canonical bijection `Fin (FieldModel.modulus F - 1) ≃ Fˣ` shifting indices by `+ 1` so
non-zero challenge sampling (`RelaxedNIFS`, `IPA`) never materializes an `O(p)` list. -/
def equivFinUnits : Fin (modulus F - 1) ≃ Fˣ where
  toFun i :=
    have hlt : i.val + 1 < modulus F := by omega
    Units.mk0 ((i.val + 1 : ℕ) : F) (natCast_ne_zero_of_lt (by omega) hlt)
  invFun u :=
    ⟨toNat u.val - 1, by
      have hpos := unit_toNat_pos F u
      have hlt := toNat_lt u.val
      omega⟩
  left_inv i := by
    ext
    dsimp only [Units.val_mk0]
    rw [toNat_natCast_of_lt (by omega)]
    omega
  right_inv u := by
    ext
    dsimp only [Units.val_mk0]
    have hpos := unit_toNat_pos F u
    have hsub : toNat u.val - 1 + 1 = toNat u.val := by omega
    rw [hsub, cast_toNat]

/-- Computable `O(1)` `FinEnum Fˣ` for non-zero field challenges. -/
@[instance_reducible] def unitsFinEnum : FinEnum Fˣ where
  card := modulus F - 1
  equiv := (equivFinUnits F).symm
  decEq := by
    letI : DecidableEq F := FieldModel.decEq
    infer_instance

end Enumeration

section PrimeOrderModule

/-- Equip an `AddCommGroup G` killed by `FieldModel.modulus F` with a `Module F G` structure whose
scalar action `r • P` is definitionally `(FieldModel.toNat r) • P`. -/
@[instance_reducible] def moduleOfOrderDvd {F G : Type} [FieldModel F] [AddCommGroup G]
    (hord : ∀ P : G, modulus F • P = 0) : Module F G where
  smul r P := (toNat r) • P
  one_smul P := by change (toNat (1 : F)) • P = P; rw [toNat_one, one_nsmul]
  mul_smul r s P := Nova.toNat_mul_smul (hord P) r s
  smul_zero r := nsmul_zero (toNat r)
  smul_add r P Q := nsmul_add P Q (toNat r)
  add_smul r s P := Nova.toNat_add_smul (hord P) r s
  zero_smul P := by change (toNat (0 : F)) • P = 0; rw [toNat_zero, zero_nsmul]

@[simp] theorem moduleOfOrderDvd_smul {F G : Type} [FieldModel F] [AddCommGroup G]
    (hord : ∀ P : G, modulus F • P = 0) (r : F) (P : G) :
    @HSMul.hSMul F G G (@instHSMul F G (moduleOfOrderDvd hord).toSMul) r P =
      (toNat r) • P := rfl

end PrimeOrderModule

end BellaNova.FieldModel

namespace BellaNova

instance instFinEnumPallasFp : FinEnum PallasFp := FieldModel.finEnum PallasFp
instance instFinEnumVestaFp : FinEnum VestaFp := FieldModel.finEnum VestaFp
instance instFinEnumPallasFpUnits : FinEnum PallasFpˣ := FieldModel.unitsFinEnum PallasFp
instance instFinEnumVestaFpUnits : FinEnum VestaFpˣ := FieldModel.unitsFinEnum VestaFp

@[simp] theorem card_pallasFp : Fintype.card PallasFp = Pasta.p :=
  FinEnum.card_eq_fintypeCard.symm

@[simp] theorem card_vestaFp : Fintype.card VestaFp = Pasta.q :=
  FinEnum.card_eq_fintypeCard.symm

@[simp] theorem card_pallasFpUnits : Fintype.card PallasFpˣ = Pasta.p - 1 :=
  FinEnum.card_eq_fintypeCard.symm

@[simp] theorem card_vestaFpUnits : Fintype.card VestaFpˣ = Pasta.q - 1 :=
  FinEnum.card_eq_fintypeCard.symm

end BellaNova

namespace BellaNova.Nova.Protocol

open BellaNova OracleComp

/-- Bridge from `BellaNova`'s `LawfulCommitmentCurve.commitBlindedAffine` to `VCVio`'s
`VectorPedersen.commitValue` under `FieldModel.moduleOfOrderDvd`. -/
theorem commitBlindedAffine_eq_vectorPedersen
    {F Comm Jac CK StdInst RelInst G : Type}
    [FieldModel F] [TranscriptField F] [AddCommGroup G]
    [C : LawfulCommitmentCurve F Comm Jac CK StdInst RelInst G]
    {ck : CK} (hKey : LawfulCommitmentKey (C := C) ck)
    {n : Nat} (hlen : n ≤ (C.ckGens ck).size)
    (v : Array F) (hv : v.size = n) (r : F) :
    letI : Module F G := FieldModel.moduleOfOrderDvd hKey.order_dvd
    C.toG (C.commitBlindedAffine ck v r) =
      VectorPedersen.commitValue
        (fun i : Fin n => C.toG ((C.ckGens ck)[i.val]'(lt_of_lt_of_le i.isLt hlen)))
        (C.toG (C.ckH ck))
        (fun i : Fin n => v[i.val]'(hv ▸ i.isLt))
        r := by
  let _ : Module F G := FieldModel.moduleOfOrderDvd hKey.order_dvd
  rw [hKey.commitBlindedAffine_toG v r (hv ▸ hlen)]
  subst hv
  unfold VectorPedersen.commitValue DiscreteLogRelation.representationEval
  congr 1
  rw [← Fin.sum_univ_eq_sum_range]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hig : i.val < (C.ckGens ck).size := lt_of_lt_of_le i.isLt hlen
  simp only [Array.getD, i.isLt, hig, ↓reduceDIte]
  rfl

/-- Concrete `Pallas` specialization of `commitBlindedAffine_eq_vectorPedersen`. -/
theorem pallas_commitBlindedAffine_eq_vectorPedersen
    {ck : BellaNova.Pallas.GeneratorParams} (hPed : Pallas.PedersenHomomorphic ck)
    {n : Nat} (hlen : n ≤ ck.gens.size) (v : Array VestaFp) (hv : v.size = n) (r : VestaFp) :
    letI : Module VestaFp Pallas.PallasCurve := FieldModel.moduleOfOrderDvd hPed.order_dvd
    Pallas.toMathlib (BellaNova.Pallas.commitBlindedAffine ck v r) =
      VectorPedersen.commitValue
        (fun i : Fin n => Pallas.toMathlib (ck.gens[i.val]'(lt_of_lt_of_le i.isLt hlen)))
        (Pallas.toMathlib ck.h)
        (fun i : Fin n => v[i.val]'(hv ▸ i.isLt))
        r :=
  commitBlindedAffine_eq_vectorPedersen hPed hlen v hv r

/-- Concrete `Vesta` specialization of `commitBlindedAffine_eq_vectorPedersen`. -/
theorem vesta_commitBlindedAffine_eq_vectorPedersen
    {ck : BellaNova.Vesta.GeneratorParams} (hPed : Vesta.PedersenHomomorphic ck)
    {n : Nat} (hlen : n ≤ ck.gens.size) (v : Array PallasFp) (hv : v.size = n) (r : PallasFp) :
    letI : Module PallasFp Vesta.VestaCurve := FieldModel.moduleOfOrderDvd hPed.order_dvd
    Vesta.toMathlib (BellaNova.Vesta.commitBlindedAffine ck v r) =
      VectorPedersen.commitValue
        (fun i : Fin n => Vesta.toMathlib (ck.gens[i.val]'(lt_of_lt_of_le i.isLt hlen)))
        (Vesta.toMathlib ck.h)
        (fun i : Fin n => v[i.val]'(hv ▸ i.isLt))
        r :=
  commitBlindedAffine_eq_vectorPedersen hPed hlen v hv r

/-- Smoke-check that `$ᵗ PallasFp`, `$ᵗ VestaFp`, `$ᵗ PallasFpˣ`, and `$ᵗ VestaFpˣ` synthesize
through `VCVio`'s `SampleableType` without typeclass diamonds. -/
theorem pasta_sampleable_fullSupport :
    support ($ᵗ PallasFp) = Set.univ ∧
    support ($ᵗ VestaFp) = Set.univ ∧
    support ($ᵗ PallasFpˣ) = Set.univ ∧
    support ($ᵗ VestaFpˣ) = Set.univ :=
  ⟨support_uniformSample PallasFp,
   support_uniformSample VestaFp,
   support_uniformSample PallasFpˣ,
   support_uniformSample VestaFpˣ⟩

end BellaNova.Nova.Protocol

end
