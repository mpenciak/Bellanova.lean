module

public import BellaNovaProofs.Nova.Protocol.Defs

/-!
# Vector Pedersen Binding, Perfect Hiding, `DLR` → `DLog`, & ROM Generator Setup (`I2a`)

Wave `I2a` specification and proofs specializing `VCVio`'s `VectorPedersen` and
`DiscreteLogRelation` theorems to `Pallas.PallasCurve` (`VestaFp` scalars) and
`Vesta.VestaCurve` (`PallasFp` scalars).
-/

@[expose] public section

namespace BellaNova.Nova.Protocol

open BellaNova BellaNova.Nova OracleComp OracleSpec
open scoped ENNReal

section Helpers

/-- Generic `VectorPedersen` binding-to-`DiscreteLogRelation` and `dlogExperiment` reduction
parameterized by an opaque field cardinality `q` (`Fintype.card F = q`). -/
private theorem pedersen_binding_le_dlog
    {F G : Type} [Field F] [Fintype F] [DecidableEq F] [SampleableType F]
    [AddCommGroup G] [Module F G] [DecidableEq G]
    {q : Nat} (hcard : Fintype.card F = q)
    (n : Nat) (g : G) (hg : g ≠ 0)
    (binder : CommitmentScheme.BindingAdversary (Option (Fin n) → G) (Fin n → F) G F) :
    (VectorPedersen.scheme (VectorPedersen.uniformSetup (F := F) (ι := Fin n) g)).bindingAdvantage binder ≤
      Pr{let b ← DiscreteLogRelation.plainExperiment g
          (VectorPedersen.bindingReduction binder)}[b = true] ∧
    (VectorPedersen.scheme (VectorPedersen.uniformSetup (F := F) (ι := Fin n) g)).bindingAdvantage binder ≤
      Pr{let b ← DiffieHellman.dlogExperiment g
          (DiscreteLogRelation.plainReduction (VectorPedersen.bindingReduction binder))}[b = true] +
        1 / (q : ℝ≥0∞) := by
  have hrel := VectorPedersen.bindingAdvantage_le_relation (F := F) (ι := Fin n) (G := G) g binder
  have hdlog := VectorPedersen.bindingAdvantage_le_dlog (F := F) (ι := Fin n) (G := G) g hg binder
  rw [hcard] at hdlog
  exact ⟨by convert hrel, by convert hdlog⟩

/-- Generic `DiscreteLogRelation.plainExperiment` to `DiffieHellman.dlogExperiment` reduction
parameterized by an opaque field cardinality `q` (`Fintype.card F = q`). -/
private theorem dlr_le_dlogExperiment
    {ι F G : Type} [FinEnum ι] [Field F] [Fintype F] [DecidableEq F] [SampleableType F]
    [AddCommGroup G] [Module F G] [DecidableEq G]
    {q : Nat} (hcard : Fintype.card F = q)
    (g : G) (hg : g ≠ 0)
    (adv : DiscreteLogRelation.Adversary F G ι unifSpec) :
    Pr{let b ← DiscreteLogRelation.plainExperiment g adv}[b = true] ≤
      Pr{let b ← DiffieHellman.dlogExperiment g (DiscreteLogRelation.plainReduction adv)}[b = true] +
        1 / (q : ℝ≥0∞) := by
  have h := DiscreteLogRelation.experiment_le
    (F := F) (G := G) (ι := ι)
    DiscreteLogRelation.plainImpl () g hg (DiscreteLogRelation.plainAdversary adv)
  rwa [hcard] at h

/-- Generic `LawfulCommitmentCurve` Vector Pedersen perfect hiding lifted from `G` back to `Comm`
via any left-inverse `ofG` on canonical on-curve points. -/
private theorem pedersen_perfectlyHiding
    {F Comm Jac CK StdInst RelInst G : Type}
    [FieldModel F] [TranscriptField F] [SampleableType F]
    [AddCommGroup G] [C : LawfulCommitmentCurve F Comm Jac CK StdInst RelInst G]
    {ck : CK} (hKey : LawfulCommitmentKey (C := C) ck)
    (ofG : G → Comm) (hofG : ∀ p, C.ipaOps.affineIsOnCurve p = true → ofG (C.toG p) = p)
    (hBlind : C.ckH ck ≠ C.ipaOps.affineInf)
    {q : Nat} (hCard : Nat.card G = q) (hMod : FieldModel.modulus F = q)
    {n : Nat} (hlen : n ≤ (C.ckGens ck).size)
    (v₁ v₂ : Array F) (hv₁ : v₁.size = n) (hv₂ : v₂.size = n) :
    (C.commitBlindedAffine ck v₁ <$> ($ᵗ F)) =ᵈ
      (C.commitBlindedAffine ck v₂ <$> ($ᵗ F)) := by
  let : Module F G := FieldModel.moduleOfOrderDvd hKey.order_dvd
  let : DecidableEq G := Classical.typeDecidableEq _
  have hne : C.toG (C.ckH ck) ≠ 0 := fun hz =>
    hBlind (C.toG_injective hKey.h_onCurve C.inf_onCurve (hz.trans C.inf_toG.symm))
  have hbij : Function.Bijective (fun r : F => r • C.toG (C.ckH ck)) :=
    FieldModel.smul_bijective_of_card_eq hKey.order_dvd (hCard.trans hMod.symm) hne
  let gs : Fin n → G :=
    fun i => C.toG ((C.ckGens ck)[i.val]'(lt_of_lt_of_le i.isLt hlen))
  have hph := VectorPedersen.perfectlyHiding (F := F) gs (C.toG (C.ckH ck)) hbij
  have heq : ∀ (v : Array F) (hv : v.size = n) (r : F),
      C.toG (C.commitBlindedAffine ck v r) =
        @VectorPedersen.commitValue F G (Fin n) FinEnum.instFintype _ _ _
          gs (C.toG (C.ckH ck)) (fun i : Fin n => v[i.val]'(hv ▸ i.isLt)) r := fun v hv r => by
    convert commitBlindedAffine_eq_vectorPedersen hKey hlen v hv r
  have hdist :
      (letI : MeasurableSpace G := ⊤
       evalDist ((fun r : F => C.toG (C.commitBlindedAffine ck v₁ r)) <$> ($ᵗ F)) =
       evalDist ((fun r : F => C.toG (C.commitBlindedAffine ck v₂ r)) <$> ($ᵗ F))) := by
    have h := hph (fun i => i.elim (C.toG (C.ckH ck)) gs) (by simp [VectorPedersen.scheme])
      (fun i : Fin n => v₁[i.val]'(hv₁ ▸ i.isLt)) (fun i : Fin n => v₂[i.val]'(hv₂ ▸ i.isLt))
    simpa only [VectorPedersen.scheme, map_eq_bind_pure_comp, Function.comp_def, bind_assoc,
      pure_bind, Option.elim, ← heq v₁ hv₁, ← heq v₂ hv₂] using h
  have heqG :
      ((fun r : F => C.toG (C.commitBlindedAffine ck v₁ r)) <$> ($ᵗ F)) =ᵈ
        ((fun r : F => C.toG (C.commitBlindedAffine ck v₂ r)) <$> ($ᵗ F)) :=
    evalDistEq_iff_evalDist_eq.mpr hdist
  have hleft : ∀ (v : Array F) (hv : v.size = n) (r : F),
      ofG (C.toG (C.commitBlindedAffine ck v r)) = C.commitBlindedAffine ck v r := fun v hv r =>
    hofG _ (hKey.commitBlindedAffine_isOnCurve v r (hv ▸ hlen))
  simpa only [Functor.map_map, Function.comp_def, hleft v₁ hv₁, hleft v₂ hv₂] using heqG.map ofG

end Helpers


/-! ## Section 3: Knowledge Soundness (`D18`, `D20`, Deliverable 2) -/

/-! ### 3.1 Vector Pedersen Binding, DLR → DLog Reductions & ROM Generator Setup (`I2a`) -/

/-- **Pallas Vector Pedersen Binding → `DiscreteLogRelation` & `dlogExperiment` (`I2a`, `D20`)**:
specializes `VectorPedersen.bindingAdvantage_le_relation` and `bindingAdvantage_le_dlog` to
`Pallas.PallasCurve` (`VestaFp` scalars, modulus `Pasta.q`) using `VCVio`'s explicit
`VectorPedersen.bindingReduction` and `DiscreteLogRelation.plainReduction`. -/
theorem pallas_pedersen_binding_le_dlog (n : Nat)
    (hord : ∀ P : Pallas.PallasCurve, Pasta.q • P = 0)
    (g : Pallas.PallasCurve) (hg : g ≠ 0) :
    letI : Module VestaFp Pallas.PallasCurve := FieldModel.moduleOfOrderDvd hord
    letI : DecidableEq Pallas.PallasCurve := Classical.typeDecidableEq _
    ∀ binder : CommitmentScheme.BindingAdversary
        (Option (Fin n) → Pallas.PallasCurve) (Fin n → VestaFp) Pallas.PallasCurve VestaFp,
      (VectorPedersen.scheme (VectorPedersen.uniformSetup (F := VestaFp) (ι := Fin n) g)).bindingAdvantage binder ≤
        Pr{let b ← DiscreteLogRelation.plainExperiment g
            (VectorPedersen.bindingReduction binder)}[b = true] ∧
      (VectorPedersen.scheme (VectorPedersen.uniformSetup (F := VestaFp) (ι := Fin n) g)).bindingAdvantage binder ≤
        Pr{let b ← DiffieHellman.dlogExperiment g
            (DiscreteLogRelation.plainReduction (VectorPedersen.bindingReduction binder))}[b = true] +
          1 / (Pasta.q : ℝ≥0∞) := by
  let : Module VestaFp Pallas.PallasCurve := FieldModel.moduleOfOrderDvd hord
  let : DecidableEq Pallas.PallasCurve := Classical.typeDecidableEq _
  exact pedersen_binding_le_dlog card_vestaFp n g hg

/-- **Vesta Vector Pedersen Binding → `DiscreteLogRelation` & `dlogExperiment` (`I2a`, `D20`)**. -/
theorem vesta_pedersen_binding_le_dlog (n : Nat)
    (hord : ∀ P : Vesta.VestaCurve, Pasta.p • P = 0)
    (g : Vesta.VestaCurve) (hg : g ≠ 0) :
    letI : Module PallasFp Vesta.VestaCurve := FieldModel.moduleOfOrderDvd hord
    letI : DecidableEq Vesta.VestaCurve := Classical.typeDecidableEq _
    ∀ binder : CommitmentScheme.BindingAdversary
        (Option (Fin n) → Vesta.VestaCurve) (Fin n → PallasFp) Vesta.VestaCurve PallasFp,
      (VectorPedersen.scheme (VectorPedersen.uniformSetup (F := PallasFp) (ι := Fin n) g)).bindingAdvantage binder ≤
        Pr{let b ← DiscreteLogRelation.plainExperiment g
            (VectorPedersen.bindingReduction binder)}[b = true] ∧
      (VectorPedersen.scheme (VectorPedersen.uniformSetup (F := PallasFp) (ι := Fin n) g)).bindingAdvantage binder ≤
        Pr{let b ← DiffieHellman.dlogExperiment g
            (DiscreteLogRelation.plainReduction (VectorPedersen.bindingReduction binder))}[b = true] +
          1 / (Pasta.p : ℝ≥0∞) := by
  let : Module PallasFp Vesta.VestaCurve := FieldModel.moduleOfOrderDvd hord
  let : DecidableEq Vesta.VestaCurve := Classical.typeDecidableEq _
  exact pedersen_binding_le_dlog card_pallasFp n g hg

/-- **General Pallas `DiscreteLogRelation` → `DiffieHellman.dlogExperiment` Reduction (`I2a`, `D20`)**:
any `DiscreteLogRelation.Adversary` on `Pallas.PallasCurve` over any finite basis index `ι` (including
`Option (Fin n)` for Pedersen and `Option (Fin (2^k)) ⊕ Unit` for IPA) reduces directly to single-base
`DiffieHellman.dlogExperiment g (DiscreteLogRelation.plainReduction adv)` with `+ 1 / Pasta.q`. -/
theorem pallas_dlr_le_dlogExperiment {ι : Type} [FinEnum ι]
    (hord : ∀ P : Pallas.PallasCurve, Pasta.q • P = 0)
    (g : Pallas.PallasCurve) (hg : g ≠ 0) :
    letI : Module VestaFp Pallas.PallasCurve := FieldModel.moduleOfOrderDvd hord
    letI : DecidableEq Pallas.PallasCurve := Classical.typeDecidableEq _
    ∀ adv : DiscreteLogRelation.Adversary VestaFp Pallas.PallasCurve ι unifSpec,
      Pr{let b ← DiscreteLogRelation.plainExperiment g adv}[b = true] ≤
        Pr{let b ← DiffieHellman.dlogExperiment g (DiscreteLogRelation.plainReduction adv)}[b = true] +
          1 / (Pasta.q : ℝ≥0∞) := by
  let : Module VestaFp Pallas.PallasCurve := FieldModel.moduleOfOrderDvd hord
  let : DecidableEq Pallas.PallasCurve := Classical.typeDecidableEq _
  exact dlr_le_dlogExperiment card_vestaFp g hg

/-- **General Vesta `DiscreteLogRelation` → `DiffieHellman.dlogExperiment` Reduction (`I2a`, `D20`)**. -/
theorem vesta_dlr_le_dlogExperiment {ι : Type} [FinEnum ι]
    (hord : ∀ P : Vesta.VestaCurve, Pasta.p • P = 0)
    (g : Vesta.VestaCurve) (hg : g ≠ 0) :
    letI : Module PallasFp Vesta.VestaCurve := FieldModel.moduleOfOrderDvd hord
    letI : DecidableEq Vesta.VestaCurve := Classical.typeDecidableEq _
    ∀ adv : DiscreteLogRelation.Adversary PallasFp Vesta.VestaCurve ι unifSpec,
      Pr{let b ← DiscreteLogRelation.plainExperiment g adv}[b = true] ≤
        Pr{let b ← DiffieHellman.dlogExperiment g (DiscreteLogRelation.plainReduction adv)}[b = true] +
          1 / (Pasta.p : ℝ≥0∞) := by
  let : Module PallasFp Vesta.VestaCurve := FieldModel.moduleOfOrderDvd hord
  let : DecidableEq Vesta.VestaCurve := Classical.typeDecidableEq _
  exact dlr_le_dlogExperiment card_pallasFp g hg

/-- **ROM Generator-Oracle Basis Indistinguishability (`I2a`, `D20` item 3)**:
querying a fresh group-valued random oracle on distinct generator labels `(G_0..G_{n-1}, H, U_ipa)`
produces the exact scalar-multiple basis distribution `fun x i => x i • g` of
`DiscreteLogRelation.plainExperiment` whenever `(· • g : F → G)` is bijective (which holds for every
non-identity `g ≠ 0` on prime-order `PallasCurve` and `VestaCurve`). -/
theorem rom_generator_setup_evalDistEq
    {ι κ F G : Type} [FinEnum ι] [DecidableEq κ]
    [Field F] [SampleableType F] [SampleableType G] [AddCommGroup G] [Module F G]
    (labels : ι → κ) (hinj : Function.Injective labels)
    (g : G) (hbij : Function.Bijective (· • g : F → G)) :
    (simulateQ (κ →ₒ G).randomOracle (DiscreteLogRelation.queryBasis (G := G) labels)).run' ∅ =ᵈ
      ((fun (x : ι → F) i => x i • g) <$> ($ᵗ (ι → F))) := by
  exact DiscreteLogRelation.queryBasis_empty_evalDistEq_scalar labels hinj g hbij

/-! ## Section 4: Zero-Knowledge — Layer A (`PerfectHVZK` & $\mathcal{S}_{\text{Comp}}$) & Layer B ($\mathcal{S}_{\text{IVC}}$) (`D19`, Deliverable 3) -/

/-! ### 4.1 Vector Pedersen Perfect Hiding (`I2a`) -/

/-- **Pallas Vector Pedersen Perfect Hiding (`I2a`, `D19`, `Finding 8`)**:
for any valid `Pallas` commitment key `ck` with non-identity blinding generator `ck.h ≠ .inf` on
prime-order `PallasCurve` (`Nat.card Pallas.PallasCurve = Pasta.q`) and any two message vectors
`v₁, v₂ : Array VestaFp` of equal length `n ≤ ck.gens.size`, committing under a uniform blinding
scalar `$ᵗ VestaFp` yields identical distributions (`=ᵈ`, `0` TV distance), specializing
`VectorPedersen.perfectlyHiding` via `pallas_commitBlindedAffine_eq_vectorPedersen` and
`FieldModel.smul_bijective_of_card_eq`. -/
theorem pallas_pedersen_perfectlyHiding
    {ck : BellaNova.Pallas.GeneratorParams} (hPed : Pallas.PedersenHomomorphic ck)
    (hBlind : ck.h ≠ BellaNova.Pallas.Affine.inf)
    (hCard : Nat.card Pallas.PallasCurve = Pasta.q)
    {n : Nat} (hlen : n ≤ ck.gens.size)
    (v₁ v₂ : Array VestaFp) (hv₁ : v₁.size = n) (hv₂ : v₂.size = n) :
    (BellaNova.Pallas.commitBlindedAffine ck v₁ <$> ($ᵗ VestaFp)) =ᵈ
      (BellaNova.Pallas.commitBlindedAffine ck v₂ <$> ($ᵗ VestaFp)) := by
  exact pedersen_perfectlyHiding hPed BellaNova.Pallas.Affine.ofWeierstrass
    (fun p hp => by
      change BellaNova.Pallas.Affine.ofWeierstrass (Pallas.toMathlib p) = p
      rw [Pallas.toMathlib_eq_toWeierstrass hp, BellaNova.Pallas.Affine.ofWeierstrass_toWeierstrass p hp])
    hBlind hCard rfl hlen v₁ v₂ hv₁ hv₂

/-- **Vesta Vector Pedersen Perfect Hiding (`I2a`, `D19`, `Finding 8`)**:
exact cycle dual on prime-order `VestaCurve` (`Nat.card Vesta.VestaCurve = Pasta.p`, `ck.h ≠ .inf`)
under uniform `$ᵗ PallasFp` blinding. -/
theorem vesta_pedersen_perfectlyHiding
    {ck : BellaNova.Vesta.GeneratorParams} (hPed : Vesta.PedersenHomomorphic ck)
    (hBlind : ck.h ≠ BellaNova.Vesta.Affine.inf)
    (hCard : Nat.card Vesta.VestaCurve = Pasta.p)
    {n : Nat} (hlen : n ≤ ck.gens.size)
    (v₁ v₂ : Array PallasFp) (hv₁ : v₁.size = n) (hv₂ : v₂.size = n) :
    (BellaNova.Vesta.commitBlindedAffine ck v₁ <$> ($ᵗ PallasFp)) =ᵈ
      (BellaNova.Vesta.commitBlindedAffine ck v₂ <$> ($ᵗ PallasFp)) := by
  exact pedersen_perfectlyHiding hPed BellaNova.Vesta.Affine.ofWeierstrass
    (fun p hp => by
      change BellaNova.Vesta.Affine.ofWeierstrass (Vesta.toMathlib p) = p
      rw [Vesta.toMathlib_eq_toWeierstrass hp, BellaNova.Vesta.Affine.ofWeierstrass_toWeierstrass p hp])
    hBlind hCard rfl hlen v₁ v₂ hv₁ hv₂

end BellaNova.Nova.Protocol

end
