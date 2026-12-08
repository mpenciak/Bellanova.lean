module

public import BellaNovaProofs.Nova.Protocol.Defs
public import BellaNovaProofs.Nova.Protocol.TranscriptROM
public import BellaNovaProofs.Nova.Protocol.SpartanSecurity

/-!
# Layer A — 2-Stage Adaptive Programmable-ROM Zero-Knowledge of `CompressedSNARK` (`I3c`)

Wave `I3c` specification and proofs: programmable `Sha256ROSpec` transcript helpers, witness-free
compression-layer simulator `simCompressedLayerA` ($\mathcal{S}_{\text{Comp}}$), and the 2-stage
adaptive programmable-ROM zero-knowledge bound (`compressedSNARK_layerA_rom_zk`).
-/

@[expose] public section

namespace BellaNova.Nova.Protocol

open BellaNova BellaNova.Nova OracleComp OracleSpec
open scoped ENNReal


/-- Encode canonical 255-bit `Limbs4` (`< 2^255`) with an explicit bit 255 (`topBit`) into `Digest32`,
inverting `bytesTo255BitLimbs4` uniformly across the 2 preimages of each canonical `Limbs4`. -/
def encodeLimbs4WithTopBit (l : Limbs4) (topBit : Bool) : Digest32 :=
  let raw := BellaNova.MSM.pushLimbs4LE ByteArray.empty l
  Vector.ofFn fun i : Fin 32 =>
    let b := raw.data.getD i.val 0
    if i.val == 31 then
      if topBit then (b &&& 0x7f) ||| 0x80 else b &&& 0x7f
    else b

/-- Canonical rejection-sampling inverse for programmable-ROM `sampleFromBase`: populates
`Sha256ROSpec.QueryCache` with authentic rejected 256-bit digests until the first accepted attempt,
then programs `encodeLimbs4WithTopBit (toLimbs target) topBit` so `romSampleFromBase` outputs
`target` with `< 2⁻¹⁰²⁴` statistical distance from `Sha256ROSpec.randomOracle`. -/
def programSampleFromBase {F : Type}
    (modLimbs : Limbs4) (toLimbs : F → Limbs4) (nonZero : Bool)
    (domainTag : String) (seed : Digest32) (ctr : UInt64) (target : F) :
    Nat → StateT Sha256ROSpec.QueryCache ProbComp UInt64
  | 0 => pure ctr
  | rem + 1 => do
      let cand ← StateT.lift ($ᵗ Digest32)
      let l := bytesTo255BitLimbs4 cand.toByteArray
      let qKey := encodeExpandQueryBytes domainTag seed ctr
      if Limbs4.lt l modLimbs && (!nonZero || !limbs4IsZero l) then
        let topBit ← StateT.lift ($ᵗ Bool)
        let progD := encodeLimbs4WithTopBit (toLimbs target) topBit
        modify fun cache => cache.cacheQuery qKey progD
        pure (ctr + 1)
      else
        modify fun cache => cache.cacheQuery qKey cand
        programSampleFromBase modLimbs toLimbs nonZero domainTag seed (ctr + 1) target rem

/-- Program a single `ROTranscript` squeeze (`ratchet` + `programSampleFromBase`) to output `target`. -/
def programTranscriptSqueeze {F : Type}
    (modLimbs : Limbs4) (toLimbs : F → Limbs4) (nonZero : Bool)
    (tr : ROTranscript) (label : String) (target : F) :
    StateT Sha256ROSpec.QueryCache ProbComp ROTranscript := do
  let seed ← StateT.lift ($ᵗ Digest32)
  modify fun cache => cache.cacheQuery (tr.buf ++ encodeFramedHeaderBytes transcriptTagRatchet label) seed
  let _ ← programSampleFromBase modLimbs toLimbs nonZero
    transcriptExpandDomainTag seed 0 target transcriptSqueezeMaxAttempts
  pure ⟨transcriptRatchetDomainTag.toUTF8 ++ seed.toByteArray⟩

/-- Program an array `ROTranscript` squeeze (`ratchet` + `n` sequential `programSampleFromBase`s). -/
def programTranscriptSqueezeArray {F : Type}
    (modLimbs : Limbs4) (toLimbs : F → Limbs4)
    (tr : ROTranscript) (label : String) (targets : Array F) :
    StateT Sha256ROSpec.QueryCache ProbComp ROTranscript := do
  let seed ← StateT.lift ($ᵗ Digest32)
  modify fun cache => cache.cacheQuery (tr.buf ++ encodeFramedHeaderBytes transcriptTagRatchet label) seed
  let _ ← targets.foldlM (fun ctr t =>
    programSampleFromBase modLimbs toLimbs false
      transcriptExpandDomainTag seed ctr t transcriptSqueezeMaxAttempts) 0
  pure ⟨transcriptRatchetDomainTag.toUTF8 ++ seed.toByteArray⟩

/-- Program all `Sha256ROSpec` queries along a simulated compression branch (`RelaxedNIFS + Spartan + IPA`)
for pre-sampled challenges and simulated proof `(rnPrf, spPrf)`. -/
def programCompressionBranchTranscript {Scalar Affine Jacobian CK Inst : Type} [PrimeField Scalar]
    (ops : RelaxedNIFSOps Scalar Affine Jacobian CK Inst)
    (ipaOps : IPACurveOps Affine Jacobian Scalar)
    (trOps : ROTranscriptOps Scalar Affine)
    (modLimbs : Limbs4) (toLimbs : Scalar → Limbs4)
    (deriveU : Affine) (shape : R1CSShape Scalar) (trInit : ROTranscript)
    (U1 : Inst) (rnPrf : RelaxedNIFSProof Inst Affine) (spPrf : RelaxedR1CSSNARK Affine Scalar)
    (ρ : Scalar) (tau rX : Array Scalar) (rIn : Scalar) (rY : Array Scalar)
    (beta : Scalar) (rU : Array Scalar) (alpha wIpa : Scalar) (usIpa : Array Scalar) (cIpa : Scalar) :
    StateT Sha256ROSpec.QueryCache ProbComp Unit := do
  let tr9 := trOps.absorbPoint (trOps.absorbScalarArray (trOps.absorbScalar
    (trOps.absorbPoint (trOps.absorbPoint
      (trOps.absorbScalarArray (trOps.absorbScalar
        (trOps.absorbPoint (trOps.absorbPoint trInit "rnifs_U1_commW" (ops.instCommW U1))
          "rnifs_U1_commE" (ops.instCommE U1)) "rnifs_U1_u" (ops.instU U1))
        "rnifs_U1_x" (ops.instX U1)) "rnifs_U2_commW" (ops.instCommW rnPrf.U2))
      "rnifs_U2_commE" (ops.instCommE rnPrf.U2)) "rnifs_U2_u" (ops.instU rnPrf.U2))
    "rnifs_U2_x" (ops.instX rnPrf.U2)) "rnifs_commT" rnPrf.commT
  let trP1 ← programTranscriptSqueeze modLimbs toLimbs true tr9 "rnifs_rho" ρ
  let uStar := RelaxedNIFSCore.foldInstance ops U1 rnPrf.U2 rnPrf.commT ρ
  let tr0 := trOps.absorbScalarArray (trOps.absorbScalar
    (trOps.absorbPoint (trOps.absorbPoint
      (ROTranscript.absorbU64 (ROTranscript.absorbU64
        (ROTranscript.absorbU64 trP1 "spartan_numCons" shape.numCons.toUInt64)
        "spartan_numAux" shape.numAux.toUInt64)
        "spartan_numPub" shape.numPub.toUInt64)
      "spartan_U_commW" (ops.instCommW uStar))
      "spartan_U_commE" (ops.instCommE uStar))
      "spartan_U_u" (ops.instU uStar)) "spartan_U_x" (ops.instX uStar)
  let tr1 ← programTranscriptSqueezeArray modLimbs toLimbs tr0 "outer_tau" tau
  let tr2 ← (List.range shape.numRoundsX).foldlM (fun trCur j => do
    let p := spPrf.outerProof.polys.getD j ⟨0, 0, 0⟩
    let rL := Sumcheck.roundLabel "outer" j
    let trA := trOps.absorbScalarArray trCur rL #[p.c0, p.c2, p.c3]
    programTranscriptSqueeze modLimbs toLimbs false trA rL (rX.getD j 0)) tr1
  let tr2' := trOps.absorbScalarArray tr2 "outer_evals" #[spPrf.vA, spPrf.vB, spPrf.vC, spPrf.vE]
  let tr3 ← programTranscriptSqueeze modLimbs toLimbs false tr2' "inner_r" rIn
  let tr4 ← (List.range shape.numRoundsY).foldlM (fun trCur j => do
    let p := spPrf.innerProof.polys.getD j ⟨0, 0⟩
    let rL := Sumcheck.roundLabel "inner" j
    let trA := trOps.absorbScalarArray trCur rL #[p.c0, p.c2]
    programTranscriptSqueeze modLimbs toLimbs false trA rL (rY.getD j 0)) tr3
  let tr4' := trOps.absorbScalar tr4 "inner_vW" spPrf.vW
  let tr5 ← programTranscriptSqueeze modLimbs toLimbs false tr4' "batch_beta" beta
  let tr6 ← (List.range shape.numRoundsK).foldlM (fun trCur j => do
    let p := spPrf.batchProof.polys.getD j ⟨0, 0⟩
    let rL := Sumcheck.roundLabel "batch" j
    let trA := trOps.absorbScalarArray trCur rL #[p.c0, p.c2]
    programTranscriptSqueeze modLimbs toLimbs false trA rL (rU.getD j 0)) tr5
  let tr6' := trOps.absorbScalarArray tr6 "batch_evals" #[spPrf.wU, spPrf.eU]
  let tr7 ← programTranscriptSqueeze modLimbs toLimbs false tr6' "ipa_alpha" alpha
  let cComb := SpartanCore.combineCommitments ipaOps
    (ops.instCommW uStar) (ops.instCommE uStar) alpha
  let trI4 := trOps.absorbScalar (trOps.absorbScalarArray
    (trOps.absorbPoint (trOps.absorbPoint tr7 "ipa_U" deriveU) "ipa_C" cComb)
    "ipa_r" rU) "ipa_v" (spPrf.wU + alpha * spPrf.eU)
  let trI5 ← programTranscriptSqueeze modLimbs toLimbs true trI4 "ipa_u_scale" wIpa
  let trI6 ← (List.range shape.numRoundsK).foldlM (fun trCur j => do
    let lj := spPrf.ipaProof.L.getD j ops.affineInf
    let rj := spPrf.ipaProof.R.getD j ops.affineInf
    let trA := trOps.absorbPoint (trOps.absorbPoint trCur "ipa_L" lj) "ipa_R" rj
    programTranscriptSqueeze modLimbs toLimbs true trA "ipa_round" (usIpa.getD j 1)) trI5
  let trI7 := trOps.absorbPoint trI6 "ipa_schnorr" spPrf.ipaProof.rSchnorr
  let _ ← programTranscriptSqueeze modLimbs toLimbs false trI7 "ipa_schnorr" cIpa
  pure ()

/-- Lift a `Sha256ROSpec.QueryCache` programming step onto the `Sha256ROSpec` (`.inl`) slice of
`NovaROSpec.QueryCache`, leaving all `PallasNIFSROSpec` and `VestaNIFSROSpec` entries untouched. -/
def liftSha256CacheProg {α : Type} (m : StateT Sha256ROSpec.QueryCache ProbComp α) :
    StateT NovaROSpec.QueryCache ProbComp α := fun fullCache => do
  let shaSlice : Sha256ROSpec.QueryCache := ⟨fun q => fullCache.toFn (.inl q)⟩
  let (a, shaSlice') ← m shaSlice
  let fullCache' : NovaROSpec.QueryCache := ⟨fun
    | .inl q => shaSlice'.toFn q
    | .inr q => fullCache.toFn (.inr q)⟩
  pure (a, fullCache')

/-- **Computable Witness-Free Programmable-ROM Layer-A Simulator $\mathcal{S}_{\text{Comp}}$
(`simCompressedLayerA`, `D19` Layer A, `D28`, `Finding 9`, `Finding 10`)**:
takes **only** the public `RecursiveSNARK` instance header `(pp, numSteps, z0, zi, rU1, rU2, l_u2,
ri1, ri2)` (and optional pre-challenge `NovaROSpec.QueryCache` `preCache`) — **zero** witnesses
`(rW1, rW2, l_w2)`! Simulates `nifsU2` via a fresh witness-free Vesta commitment
`⟨commitBlindedAffine pp.ckSecondary #[] rTnifsSim⟩`, lazily evaluates `VestaNIFSROSpec` on
`preCache` identically to `NovaROSpec.randomOracle`, and programs both `Sha256ROSpec` compression
branches onto the resulting cache. -/
def simCompressedLayerA {arity : Nat} {UserH : Type}
    (pp : PublicParams arity UserH) (numSteps : Nat)
    (z0 zi : Vector VestaFp arity)
    (rU1 : Pallas.RelaxedR1CSInstance) (rU2 : Vesta.RelaxedR1CSInstance)
    (l_u2 : Vesta.R1CSInstance)
    (ri1 : VestaFp) (ri2 : PallasFp)
    (preCache : NovaROSpec.QueryCache := ∅) :
    ProbComp (CompressedSNARK arity × NovaROSpec.QueryCache) := do
  let rTnifsSim ← $ᵗ PallasFp
  let nifsU2 : Vesta.NIFSProof :=
    ⟨BellaNova.Vesta.commitBlindedAffine pp.ckSecondary #[] rTnifsSim⟩
  let uPallas := Pallas.IPA.deriveU?.getD BellaNova.Pallas.Affine.inf
  let uVesta := Vesta.IPA.deriveU?.getD BellaNova.Vesta.Affine.inf
  let inp2 := Vesta.toCycleNIFSInput pp.digest.primary rU2 l_u2 nifsU2.commT
  let (rFull2, cacheAfterNifs) ←
    match preCache (.inr (.inr inp2)) with
    | some v => pure (v, preCache)
    | none => do
        let v ← $ᵗ VestaFp
        pure (v, preCache.cacheQuery (.inr (.inr inp2)) v)
  let r2 := PallasFp.ofNat (rFull2.toNat % 2 ^ nifsChallBits)
  let rU2' := rU2.fold l_u2 nifsU2.commT r2
  let trBase := romInitCompressedTranscript pp.digest numSteps z0 zi rU1 rU2 l_u2 nifsU2 ri1 ri2
  let trPrim := trBase.absorbU64 "curve_branch" 0
  let trSec := trBase.absorbU64 "curve_branch" 1
  -- Sample ideal Primary challenges
  let sP := pp.shapePrimary
  let rhoP ← $ᵗ VestaFpˣ
  let tauP ← SampleableType.vector VestaFp sP.numRoundsX
  let rXP ← SampleableType.vector VestaFp sP.numRoundsX
  let rInP ← $ᵗ VestaFp
  let rYP ← SampleableType.vector VestaFp sP.numRoundsY
  let betaP ← $ᵗ VestaFp
  let rUP ← SampleableType.vector VestaFp sP.numRoundsK
  let alphaP ← $ᵗ VestaFp
  let wIpaP ← $ᵗ VestaFpˣ
  let usIpaPV ← SampleableType.vector VestaFpˣ sP.numRoundsK
  let usIpaP := usIpaPV.toArray.map Units.val
  let cIpaP ← $ᵗ VestaFp
  let (zkFoldPrimary, snarkPrimary) ← simCompressionBranchInteractive
    Pallas.relaxedNIFSOps Pallas.IPA.ops BellaNova.Pallas.commitBlindedAffine
    (·.h) BellaNova.Pallas.commitChecked
    sP pp.ckPrimary uPallas rU1 rhoP.val tauP.toArray rXP.toArray rInP rYP.toArray
    betaP rUP.toArray alphaP wIpaP.val usIpaP cIpaP
  -- Sample ideal Secondary challenges
  let sS := pp.shapeSecondary
  let rhoS ← $ᵗ PallasFpˣ
  let tauS ← SampleableType.vector PallasFp sS.numRoundsX
  let rXS ← SampleableType.vector PallasFp sS.numRoundsX
  let rInS ← $ᵗ PallasFp
  let rYS ← SampleableType.vector PallasFp sS.numRoundsY
  let betaS ← $ᵗ PallasFp
  let rUS ← SampleableType.vector PallasFp sS.numRoundsK
  let alphaS ← $ᵗ PallasFp
  let wIpaS ← $ᵗ PallasFpˣ
  let usIpaSV ← SampleableType.vector PallasFpˣ sS.numRoundsK
  let usIpaS := usIpaSV.toArray.map Units.val
  let cIpaS ← $ᵗ PallasFp
  let (zkFoldSecondary, snarkSecondary) ← simCompressionBranchInteractive
    Vesta.relaxedNIFSOps Vesta.IPA.ops BellaNova.Vesta.commitBlindedAffine
    (·.h) BellaNova.Vesta.commitChecked
    sS pp.ckSecondary uVesta rU2' rhoS.val tauS.toArray rXS.toArray rInS rYS.toArray
    betaS rUS.toArray alphaS wIpaS.val usIpaS cIpaS
  let (_, progCache) ← (liftSha256CacheProg do
    programCompressionBranchTranscript Pallas.relaxedNIFSOps Pallas.IPA.ops vestaROTranscriptOps
      Pasta.qLimbs VestaFp.toLimbs4 uPallas sP trPrim rU1 zkFoldPrimary snarkPrimary
      rhoP.val tauP.toArray rXP.toArray rInP rYP.toArray betaP rUP.toArray
      alphaP wIpaP.val usIpaP cIpaP
    programCompressionBranchTranscript Vesta.relaxedNIFSOps Vesta.IPA.ops pallasROTranscriptOps
      Pasta.pLimbs PallasFp.toLimbs4 uVesta sS trSec rU2' zkFoldSecondary snarkSecondary
      rhoS.val tauS.toArray rXS.toArray rInS rYS.toArray betaS rUS.toArray
      alphaS wIpaS.val usIpaS cIpaS).run cacheAfterNifs
  let prf : CompressedSNARK arity := {
    rU1 := rU1, rU2 := rU2, l_u2 := l_u2, nifsU2 := nifsU2,
    zkFoldPrimary := zkFoldPrimary, zkFoldSecondary := zkFoldSecondary,
    snarkPrimary := snarkPrimary, snarkSecondary := snarkSecondary,
    zi := zi, ri1 := ri1, ri2 := ri2 }
  pure (prf, progCache)

/-! ## Step 1: Field, `Limbs4`, `Digest32`, and Domain-Tag Preliminaries -/

private theorem two_pow_254_lt_p : 2 ^ 254 < Pasta.p := by decide
private theorem two_pow_254_lt_q : 2 ^ 254 < Pasta.q := by decide

private theorem ratchet_tag_size : transcriptRatchetDomainTag.toUTF8.size = 28 := by decide
private theorem expand_tag_size : transcriptExpandDomainTag.toUTF8.size = 28 := by decide
private theorem ratchet_ne_expand :
    transcriptRatchetDomainTag.toUTF8 ≠ transcriptExpandDomainTag.toUTF8 := by decide

private theorem init_header_byte0_ne_ratchet (label : String) :
    (encodeFramedHeaderBytes transcriptTagInit label).data[0]! ≠
      transcriptRatchetDomainTag.toUTF8.data[0]! := by
  have h1 : (encodeFramedHeaderBytes transcriptTagInit label).data[0]! = transcriptTagInit := by
    unfold encodeFramedHeaderBytes
    simp
  have h2 : transcriptRatchetDomainTag.toUTF8.data[0]! = 0x62 := by decide
  rw [h1, h2]
  decide

private theorem init_header_byte0_ne_expand (label : String) :
    (encodeFramedHeaderBytes transcriptTagInit label).data[0]! ≠
      transcriptExpandDomainTag.toUTF8.data[0]! := by
  have h1 : (encodeFramedHeaderBytes transcriptTagInit label).data[0]! = transcriptTagInit := by
    unfold encodeFramedHeaderBytes
    simp
  have h2 : transcriptExpandDomainTag.toUTF8.data[0]! = 0x62 := by decide
  rw [h1, h2]
  decide

private structure CanonicalSqueezeOps (F : Type) [FieldModel F] where
  modLimbs : Limbs4
  ofCanonical : Limbs4 → F
  toLimbs : F → Limbs4
  fallback : F
  modLimbs_toNat : modLimbs.toNat = FieldModel.modulus F
  two_pow_254_lt : 2 ^ 254 < FieldModel.modulus F
  modulus_lt_two_pow_255 : FieldModel.modulus F < 2 ^ 255
  ofCanonical_eq_natCast : ∀ l : Limbs4, ofCanonical l = (l.toNat : F)
  toLimbs_toNat : ∀ x : F, (toLimbs x).toNat = FieldModel.toNat x

private theorem CanonicalSqueezeOps.toLimbs_lt {F : Type} [FieldModel F]
    (ops : CanonicalSqueezeOps F) (x : F) : (ops.toLimbs x).toNat < 2 ^ 255 := by
  rw [ops.toLimbs_toNat]
  exact lt_trans (FieldModel.toNat_lt x) ops.modulus_lt_two_pow_255

private theorem CanonicalSqueezeOps.toLimbs_ofCanonical {F : Type} [FieldModel F]
    (ops : CanonicalSqueezeOps F) {l : Limbs4} (hl : l.toNat < FieldModel.modulus F) :
    ops.toLimbs (ops.ofCanonical l) = l := by
  apply Limbs4.toNat_injective
  rw [ops.toLimbs_toNat, ops.ofCanonical_eq_natCast, FieldModel.toNat_natCast_of_lt hl]

private theorem CanonicalSqueezeOps.ofCanonical_toLimbs {F : Type} [FieldModel F]
    (ops : CanonicalSqueezeOps F) (x : F) :
    ops.ofCanonical (ops.toLimbs x) = x := by
  rw [ops.ofCanonical_eq_natCast, ops.toLimbs_toNat, FieldModel.cast_toNat]

private theorem canonical_montMul_toZMod {p : ℕ} [Fact (Nat.Prime p)]
    (mLimbs r2L : Limbs4) (negInv : UInt64)
    (hp2 : 2 < p) (hm : mLimbs.toNat = p) (hmLt : mLimbs.toNat < 2 ^ 255)
    (hr2Lt : r2L.toNat < p) (hr2 : r2L.toNat = 2 ^ 256 * 2 ^ 256 % p)
    (hneg : negInv.toNat * mLimbs.l0.toNat % 2 ^ 64 = 2 ^ 64 - 1)
    (l : Limbs4) :
    ((Limbs4.montMul mLimbs negInv l r2L).toNat : ZMod p) * (2 ^ 256 : ZMod p)⁻¹ =
      (l.toNat : ZMod p) := by
  have hR : (2 ^ 256 : ZMod p) ≠ 0 := by
    apply pow_ne_zero
    intro h0
    have hd := Nat.le_of_dvd (by decide) ((ZMod.natCast_eq_zero_iff 2 p).mp (by simpa using h0))
    omega
  have hmul := Limbs4.montMul_toZMod hmLt (hm ▸ hr2Lt) hneg (a := l)
  rw [hm] at hmul
  have hr2z : (r2L.toNat : ZMod p) = (2 ^ 256 : ZMod p) * (2 ^ 256 : ZMod p) := by
    rw [hr2, ZMod.natCast_mod, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
  rw [hr2z] at hmul
  have h1 := congrArg (· * ((2 ^ 256 : ZMod p)⁻¹ * (2 ^ 256 : ZMod p)⁻¹)) hmul
  have hL : ((Limbs4.montMul mLimbs negInv l r2L).toNat : ZMod p) * (2 ^ 256 : ZMod p) *
      ((2 ^ 256 : ZMod p)⁻¹ * (2 ^ 256 : ZMod p)⁻¹) =
      ((Limbs4.montMul mLimbs negInv l r2L).toNat : ZMod p) * (2 ^ 256 : ZMod p)⁻¹ := by
    calc
      _ = ((Limbs4.montMul mLimbs negInv l r2L).toNat : ZMod p) *
            ((2 ^ 256 : ZMod p) * (2 ^ 256 : ZMod p)⁻¹) * (2 ^ 256 : ZMod p)⁻¹ := by ring
      _ = _ := by rw [mul_inv_cancel₀ hR, mul_one]
  have hR' : (l.toNat : ZMod p) * ((2 ^ 256 : ZMod p) * (2 ^ 256 : ZMod p)) *
      ((2 ^ 256 : ZMod p)⁻¹ * (2 ^ 256 : ZMod p)⁻¹) = (l.toNat : ZMod p) := by
    calc
      _ = (l.toNat : ZMod p) *
            (((2 ^ 256 : ZMod p) * (2 ^ 256 : ZMod p)⁻¹) *
             ((2 ^ 256 : ZMod p) * (2 ^ 256 : ZMod p)⁻¹)) := by ring
      _ = _ := by rw [mul_inv_cancel₀ hR, one_mul, mul_one]
  rwa [hL, hR'] at h1

private def vestaCanonicalSqueezeOps : CanonicalSqueezeOps VestaFp where
  modLimbs := Pasta.qLimbs
  ofCanonical := vestaOfCanonicalLimbs4
  toLimbs := VestaFp.toLimbs4
  fallback := VestaFp.zero
  modLimbs_toNat := Pasta.qLimbs_toNat
  two_pow_254_lt := two_pow_254_lt_q
  modulus_lt_two_pow_255 := by show Pasta.q < 2 ^ 255; rw [← Pasta.qLimbs_toNat]; exact Pasta.qLimbs_lt
  ofCanonical_eq_natCast l := by
    apply VestaFp.toZMod_injective
    have hz : (vestaOfCanonicalLimbs4 l).toZMod = (l.toNat : ZMod Pasta.q) := by
      rw [VestaFp.toZMod_eq]
      exact canonical_montMul_toZMod Pasta.qLimbs Pasta.qR2Mod Pasta.qNegInv
        Pasta.two_lt_q_fact.out Pasta.qLimbs_toNat Pasta.qLimbs_lt
        Pasta.qR2Mod_lt Pasta.qR2Mod_toNat (by decide) l
    exact hz.trans (VestaFp.toZMod_ofNat l.toNat).symm
  toLimbs_toNat _ := rfl

private def pallasCanonicalSqueezeOps : CanonicalSqueezeOps PallasFp where
  modLimbs := Pasta.pLimbs
  ofCanonical := pallasOfCanonicalLimbs4
  toLimbs := PallasFp.toLimbs4
  fallback := PallasFp.zero
  modLimbs_toNat := Pasta.pLimbs_toNat
  two_pow_254_lt := two_pow_254_lt_p
  modulus_lt_two_pow_255 := by show Pasta.p < 2 ^ 255; rw [← Pasta.pLimbs_toNat]; exact Pasta.pLimbs_lt
  ofCanonical_eq_natCast l := by
    apply PallasFp.toZMod_injective
    have hz : (pallasOfCanonicalLimbs4 l).toZMod = (l.toNat : ZMod Pasta.p) := by
      rw [PallasFp.toZMod_eq]
      exact canonical_montMul_toZMod Pasta.pLimbs Pasta.pR2Mod Pasta.pNegInv
        Pasta.two_lt_p_fact.out Pasta.pLimbs_toNat Pasta.pLimbs_lt
        Pasta.pR2Mod_lt Pasta.pR2Mod_toNat (by decide) l
    exact hz.trans (PallasFp.toZMod_ofNat l.toNat).symm
  toLimbs_toNat _ := rfl

private def digestTopBit (d : Digest32) : Bool := (d[31] &&& 0x80) != 0

private theorem limbs4_toNat_lt_two_pow_255_iff (l : Limbs4) :
    l.toNat < 2 ^ 255 ↔ l.l3.toNat < 2 ^ 63 := by
  have h0 : l.l0.toNat < 2 ^ 64 := l.l0.toBitVec.isLt
  have h1 : l.l1.toNat < 2 ^ 64 := l.l1.toBitVec.isLt
  have h2 : l.l2.toNat < 2 ^ 64 := l.l2.toBitVec.isLt
  have heq : l.toNat =
      l.l0.toNat + l.l1.toNat * 2 ^ 64 + l.l2.toNat * 2 ^ 128 + l.l3.toNat * 2 ^ 192 := rfl
  rw [heq]
  omega

private theorem bytesTo255BitLimbs4_toNat_lt (d : ByteArray) :
    (bytesTo255BitLimbs4 d).toNat < 2 ^ 255 := by
  rw [limbs4_toNat_lt_two_pow_255_iff]
  change (loadUInt64LE d 24 &&& (0x7fffffffffffffff : UInt64)).toBitVec.toNat < 2 ^ 63
  rw [UInt64.toBitVec_and, BitVec.toNat_and]
  exact Nat.lt_of_le_of_lt Nat.and_le_right (by decide)

private theorem uint64_and_or_distrib_right (x y z : UInt64) :
    (x ||| y) &&& z = (x &&& z) ||| (y &&& z) := by
  apply UInt64.eq_of_toBitVec_eq; bv_normalize
  rename_i h1 h2; clear h1; simp only [Bool.not_eq_true', beq_eq_false_iff_ne] at h2
  exfalso; apply h2; clear h2; ext i hi
  simp only [BitVec.getElem_not, BitVec.getElem_and]; grind

private theorem uint64_toUInt8_or (x y : UInt64) : (x ||| y).toUInt8 = x.toUInt8 ||| y.toUInt8 := by
  apply UInt8.eq_of_toBitVec_eq; bv_normalize
  rename_i h1 h2; clear h1; simp only [Bool.not_eq_true', beq_eq_false_iff_ne] at h2
  exfalso; apply h2; clear h2; ext i hi
  simp only [BitVec.getElem_not, BitVec.getElem_and, BitVec.getElem_extractLsb']; grind

private theorem uint64_shiftRight_and_distrib (x z k : UInt64) :
    (x &&& z) >>> k = (x >>> k) &&& (z >>> k) := by
  apply UInt64.eq_of_toBitVec_eq
  rw [UInt64.toBitVec_shiftRight, UInt64.toBitVec_and, UInt64.toBitVec_and,
    UInt64.toBitVec_shiftRight, UInt64.toBitVec_shiftRight]
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp [BitVec.getLsbD_ushiftRight, BitVec.getLsbD_and]

private theorem uint64_toUInt8_and (x y : UInt64) : (x &&& y).toUInt8 = x.toUInt8 &&& y.toUInt8 := by
  apply UInt8.eq_of_toBitVec_eq
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp [hi]

private theorem uint64_shiftRight_or (x y k : UInt64) : (x ||| y) >>> k = (x >>> k) ||| (y >>> k) := by
  apply UInt64.eq_of_toBitVec_eq
  rw [UInt64.toBitVec_shiftRight, UInt64.toBitVec_or, UInt64.toBitVec_or,
    UInt64.toBitVec_shiftRight, UInt64.toBitVec_shiftRight]
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp [BitVec.getLsbD_ushiftRight, BitVec.getLsbD_or]

private theorem byte7_shift56_mask63 (b7 : UInt8) (tb : Bool) :
    let b7' := if tb then (b7 &&& 0x7f) ||| 0x80 else b7 &&& 0x7f
    ((b7'.toUInt64 <<< 56) &&& (0x7fffffffffffffff : UInt64)) =
      ((b7.toUInt64 <<< 56) &&& (0x7fffffffffffffff : UInt64)) := by
  revert b7; cases tb <;> decide

private theorem uint64_pack_bytes_mask63 (b0 b1 b2 b3 b4 b5 b6 b7 : UInt8) (tb : Bool) :
    let b7' := if tb then (b7 &&& 0x7f) ||| 0x80 else b7 &&& 0x7f
    ((b0.toUInt64 ||| (b1.toUInt64 <<< 8) ||| (b2.toUInt64 <<< 16) ||| (b3.toUInt64 <<< 24) |||
      (b4.toUInt64 <<< 32) ||| (b5.toUInt64 <<< 40) ||| (b6.toUInt64 <<< 48) |||
      (b7'.toUInt64 <<< 56) : UInt64) &&& (0x7fffffffffffffff : UInt64)) =
    ((b0.toUInt64 ||| (b1.toUInt64 <<< 8) ||| (b2.toUInt64 <<< 16) ||| (b3.toUInt64 <<< 24) |||
      (b4.toUInt64 <<< 32) ||| (b5.toUInt64 <<< 40) ||| (b6.toUInt64 <<< 48) |||
      (b7.toUInt64 <<< 56) : UInt64) &&& (0x7fffffffffffffff : UInt64)) := by
  dsimp only
  conv_lhs => rw [uint64_and_or_distrib_right]
  conv_rhs => rw [uint64_and_or_distrib_right]
  rw [byte7_shift56_mask63 b7 tb]

private theorem uint64_pack_bytes_reconstruct (v : UInt64) :
    v.toUInt8.toUInt64 ||| ((v >>> 8).toUInt8.toUInt64 <<< 8) ||| ((v >>> 16).toUInt8.toUInt64 <<< 16) |||
      ((v >>> 24).toUInt8.toUInt64 <<< 24) ||| ((v >>> 32).toUInt8.toUInt64 <<< 32) |||
      ((v >>> 40).toUInt8.toUInt64 <<< 40) ||| ((v >>> 48).toUInt8.toUInt64 <<< 48) |||
      ((v >>> 56).toUInt8.toUInt64 <<< 56) = v := by
  apply UInt64.eq_of_toBitVec_eq; bv_normalize
  rename_i h1 h2; clear h1; simp only [Bool.not_eq_true', beq_eq_false_iff_ne] at h2
  exfalso; apply h2; clear h2
  ext i hi; simp only [BitVec.getElem_not, BitVec.getElem_and]; grind (splits := 16)

private theorem uint64_and_mask63_eq_self {v : UInt64} (hv : v.toNat < 2 ^ 63) :
    v &&& (0x7fffffffffffffff : UInt64) = v := by
  apply UInt64.eq_of_toBitVec_eq
  apply BitVec.eq_of_toNat_eq
  rw [UInt64.toBitVec_and, BitVec.toNat_and]
  have hlt : v.toBitVec.toNat < 2 ^ 63 := hv
  have hmod : (0x7fffffffffffffff : UInt64).toBitVec.toNat = 2 ^ 63 - 1 := by decide
  rw [hmod]
  exact Nat.and_two_pow_sub_one_eq_mod _ _ |>.trans (Nat.mod_eq_of_lt hlt)

private theorem digestTopBit_encode (b : UInt8) (tb : Bool) :
    ((if tb then (b &&& 0x7f) ||| 0x80 else b &&& 0x7f) &&& 0x80 != 0) = tb := by
  revert b; cases tb <;> decide

private theorem encode_byte31_roundtrip (b : UInt8) :
    (if (b &&& 0x80 = 0) then ((b &&& 0x7f) &&& 0x7f) else ((b &&& 0x7f) &&& 0x7f) ||| 0x80) = b := by
  revert b; decide

private theorem uint64_shift_byte_table (b : UInt8) :
    (b.toUInt64).toUInt8 = b ∧
    ((b.toUInt64 <<< 8) >>> 8).toUInt8 = b ∧
    ((b.toUInt64 <<< 16) >>> 16).toUInt8 = b ∧
    ((b.toUInt64 <<< 24) >>> 24).toUInt8 = b ∧
    ((b.toUInt64 <<< 32) >>> 32).toUInt8 = b ∧
    ((b.toUInt64 <<< 40) >>> 40).toUInt8 = b ∧
    ((b.toUInt64 <<< 48) >>> 48).toUInt8 = b ∧
    ((b.toUInt64 <<< 56) >>> 56).toUInt8 = b := by
  revert b; decide

private theorem uint64_shift_byte_off (b : UInt8) :
    (∀ s k : Fin 8, s ≠ k → (((b.toUInt64 <<< (s.val * 8 : Nat).toUInt64) >>> (k.val * 8 : Nat).toUInt64).toUInt8 = 0)) := by
  revert b; decide

private theorem uint8_or_zero (b : UInt8) : b ||| 0 = b ∧ 0 ||| b = b := by revert b; decide

private theorem uint64_pack_get_bytes (b0 b1 b2 b3 b4 b5 b6 b7 : UInt8) :
    let w : UInt64 := b0.toUInt64 ||| (b1.toUInt64 <<< 8) ||| (b2.toUInt64 <<< 16) |||
      (b3.toUInt64 <<< 24) ||| (b4.toUInt64 <<< 32) ||| (b5.toUInt64 <<< 40) |||
      (b6.toUInt64 <<< 48) ||| (b7.toUInt64 <<< 56)
    w.toUInt8 = b0 ∧ (w >>> 8).toUInt8 = b1 ∧ (w >>> 16).toUInt8 = b2 ∧ (w >>> 24).toUInt8 = b3 ∧
    (w >>> 32).toUInt8 = b4 ∧ (w >>> 40).toUInt8 = b5 ∧ (w >>> 48).toUInt8 = b6 ∧ (w >>> 56).toUInt8 = b7 := by
  dsimp only
  have h0 := fun b => uint64_shift_byte_off b
  have h1 := fun b => uint64_shift_byte_table b
  have hzero := fun b => uint8_or_zero b
  simp only [uint64_shiftRight_or, uint64_toUInt8_or]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have := (h1 b0).1
    have := h0 b1 1 0 (by decide); have := h0 b2 2 0 (by decide); have := h0 b3 3 0 (by decide)
    have := h0 b4 4 0 (by decide); have := h0 b5 5 0 (by decide); have := h0 b6 6 0 (by decide)
    have := h0 b7 7 0 (by decide)
    simp_all
  · have := (h1 b1).2.1
    have := h0 b0 0 1 (by decide); have := h0 b2 2 1 (by decide); have := h0 b3 3 1 (by decide)
    have := h0 b4 4 1 (by decide); have := h0 b5 5 1 (by decide); have := h0 b6 6 1 (by decide)
    have := h0 b7 7 1 (by decide)
    simp_all
  · have := (h1 b2).2.2.1
    have := h0 b0 0 2 (by decide); have := h0 b1 1 2 (by decide); have := h0 b3 3 2 (by decide)
    have := h0 b4 4 2 (by decide); have := h0 b5 5 2 (by decide); have := h0 b6 6 2 (by decide)
    have := h0 b7 7 2 (by decide)
    simp_all
  · have := (h1 b3).2.2.2.1
    have := h0 b0 0 3 (by decide); have := h0 b1 1 3 (by decide); have := h0 b2 2 3 (by decide)
    have := h0 b4 4 3 (by decide); have := h0 b5 5 3 (by decide); have := h0 b6 6 3 (by decide)
    have := h0 b7 7 3 (by decide)
    simp_all
  · have := (h1 b4).2.2.2.2.1
    have := h0 b0 0 4 (by decide); have := h0 b1 1 4 (by decide); have := h0 b2 2 4 (by decide)
    have := h0 b3 3 4 (by decide); have := h0 b5 5 4 (by decide); have := h0 b6 6 4 (by decide)
    have := h0 b7 7 4 (by decide)
    simp_all
  · have := (h1 b5).2.2.2.2.2.1
    have := h0 b0 0 5 (by decide); have := h0 b1 1 5 (by decide); have := h0 b2 2 5 (by decide)
    have := h0 b3 3 5 (by decide); have := h0 b4 4 5 (by decide); have := h0 b6 6 5 (by decide)
    have := h0 b7 7 5 (by decide)
    simp_all
  · have := (h1 b6).2.2.2.2.2.2.1
    have := h0 b0 0 6 (by decide); have := h0 b1 1 6 (by decide); have := h0 b2 2 6 (by decide)
    have := h0 b3 3 6 (by decide); have := h0 b4 4 6 (by decide); have := h0 b5 5 6 (by decide)
    have := h0 b7 7 6 (by decide)
    simp_all
  · have := (h1 b7).2.2.2.2.2.2.2
    have := h0 b0 0 7 (by decide); have := h0 b1 1 7 (by decide); have := h0 b2 2 7 (by decide)
    have := h0 b3 3 7 (by decide); have := h0 b4 4 7 (by decide); have := h0 b5 5 7 (by decide)
    have := h0 b6 6 7 (by decide)
    simp_all

private theorem uint8_and_0xff : ∀ b : UInt8, b &&& 0xff = b := by decide

private theorem uint64_pack_get_bytes_mask63 (b0 b1 b2 b3 b4 b5 b6 b7 : UInt8) :
    let w : UInt64 := (b0.toUInt64 ||| (b1.toUInt64 <<< 8) ||| (b2.toUInt64 <<< 16) |||
      (b3.toUInt64 <<< 24) ||| (b4.toUInt64 <<< 32) ||| (b5.toUInt64 <<< 40) |||
      (b6.toUInt64 <<< 48) ||| (b7.toUInt64 <<< 56) : UInt64) &&& (0x7fffffffffffffff : UInt64)
    w.toUInt8 = b0 ∧ (w >>> 8).toUInt8 = b1 ∧ (w >>> 16).toUInt8 = b2 ∧ (w >>> 24).toUInt8 = b3 ∧
    (w >>> 32).toUInt8 = b4 ∧ (w >>> 40).toUInt8 = b5 ∧ (w >>> 48).toUInt8 = b6 ∧
    (w >>> 56).toUInt8 = (b7 &&& 0x7f) := by
  dsimp only
  have hbase := uint64_pack_get_bytes b0 b1 b2 b3 b4 b5 b6 b7
  dsimp only at hbase
  simp only [uint64_shiftRight_and_distrib, uint64_toUInt8_and]
  have hm0 : (0x7fffffffffffffff : UInt64).toUInt8 = 0xff := by decide
  have hm1 : ((0x7fffffffffffffff : UInt64) >>> 8).toUInt8 = 0xff := by decide
  have hm2 : ((0x7fffffffffffffff : UInt64) >>> 16).toUInt8 = 0xff := by decide
  have hm3 : ((0x7fffffffffffffff : UInt64) >>> 24).toUInt8 = 0xff := by decide
  have hm4 : ((0x7fffffffffffffff : UInt64) >>> 32).toUInt8 = 0xff := by decide
  have hm5 : ((0x7fffffffffffffff : UInt64) >>> 40).toUInt8 = 0xff := by decide
  have hm6 : ((0x7fffffffffffffff : UInt64) >>> 48).toUInt8 = 0xff := by decide
  have hm7 : ((0x7fffffffffffffff : UInt64) >>> 56).toUInt8 = 0x7f := by decide
  rw [hm0, hm1, hm2, hm3, hm4, hm5, hm6, hm7, hbase.1, hbase.2.1, hbase.2.2.1, hbase.2.2.2.1,
    hbase.2.2.2.2.1, hbase.2.2.2.2.2.1, hbase.2.2.2.2.2.2.1, hbase.2.2.2.2.2.2.2]
  simp [uint8_and_0xff]

private theorem byteArrayHasU64LE_get! {ba : ByteArray} {off : Nat} {v : UInt64}
    (h : BellaNova.MSM.ByteArrayHasU64LE ba off v) :
    ba.get! off = v.toUInt8 ∧ ba.get! (off + 1) = (v >>> 8).toUInt8 ∧
    ba.get! (off + 2) = (v >>> 16).toUInt8 ∧ ba.get! (off + 3) = (v >>> 24).toUInt8 ∧
    ba.get! (off + 4) = (v >>> 32).toUInt8 ∧ ba.get! (off + 5) = (v >>> 40).toUInt8 ∧
    ba.get! (off + 6) = (v >>> 48).toUInt8 ∧ ba.get! (off + 7) = (v >>> 56).toUInt8 := by
  obtain ⟨hsz, h0, h1, h2, h3, h4, h5, h6, h7⟩ := h
  have hdsz : ba.size = ba.data.size := rfl
  have hget : ∀ k (hk : off + k < ba.size),
      ba.get! (off + k) = ba.data[off + k]'(by omega) := fun k hk => by
    unfold ByteArray.get!
    exact getElem!_pos ba.data (off + k) (by omega)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact (hget 0 (by omega)).trans (by simpa using h0)
  · exact (hget 1 (by omega)).trans h1
  · exact (hget 2 (by omega)).trans h2
  · exact (hget 3 (by omega)).trans h3
  · exact (hget 4 (by omega)).trans h4
  · exact (hget 5 (by omega)).trans h5
  · exact (hget 6 (by omega)).trans h6
  · exact (hget 7 (by omega)).trans h7

private def limbs4Byte (l : Limbs4) (k : Nat) : UInt8 :=
  let w := match k / 8 with | 0 => l.l0 | 1 => l.l1 | 2 => l.l2 | _ => l.l3
  (w >>> (k % 8 * 8 : Nat).toUInt64).toUInt8

private theorem pushLimbs4LE_empty_get! (l : Limbs4) {k : Nat} (hk : k < 32) :
    (BellaNova.MSM.pushLimbs4LE ByteArray.empty l).get! k = limbs4Byte l k := by
  have hhas := BellaNova.MSM.byteArrayHasLimbs4LE_pushLimbs4LE_self ByteArray.empty l
  generalize BellaNova.MSM.pushLimbs4LE ByteArray.empty l = raw at hhas ⊢
  have hsz0 : ByteArray.empty.size = 0 := rfl
  rw [hsz0] at hhas
  change BellaNova.MSM.ByteArrayHasU64LE raw 0 l.l0 ∧
      BellaNova.MSM.ByteArrayHasU64LE raw 8 l.l1 ∧
      BellaNova.MSM.ByteArrayHasU64LE raw 16 l.l2 ∧
      BellaNova.MSM.ByteArrayHasU64LE raw 24 l.l3 at hhas
  rcases hhas with ⟨h0, h1, h2, h3⟩
  have ⟨g00, g01, g02, g03, g04, g05, g06, g07⟩ := byteArrayHasU64LE_get! h0
  have ⟨g10, g11, g12, g13, g14, g15, g16, g17⟩ := byteArrayHasU64LE_get! h1
  have ⟨g20, g21, g22, g23, g24, g25, g26, g27⟩ := byteArrayHasU64LE_get! h2
  have ⟨g30, g31, g32, g33, g34, g35, g36, g37⟩ := byteArrayHasU64LE_get! h3
  interval_cases k <;>
    simp [limbs4Byte, g00, g01, g02, g03, g04, g05, g06, g07,
      g10, g11, g12, g13, g14, g15, g16, g17,
      g20, g21, g22, g23, g24, g25, g26, g27,
      g30, g31, g32, g33, g34, g35, g36, g37]

private theorem digest_toByteArray_get! (d : Digest32) {k : Nat} (hk : k < 32) :
    d.toByteArray.get! k = d[k] := by
  dsimp only [Digest32.toByteArray, ByteArray.get!]
  rw [getElem!_pos _ k (by simpa using hk)]
  rfl

private theorem encodeLimbs4WithTopBit_get (l : Limbs4) (tb : Bool) {k : Nat} (hk : k < 32) :
    (encodeLimbs4WithTopBit l tb)[k] =
      if k == 31 then
        if tb then (limbs4Byte l 31 &&& 0x7f) ||| 0x80 else limbs4Byte l 31 &&& 0x7f
      else limbs4Byte l k := by
  have hraw : (BellaNova.MSM.pushLimbs4LE ByteArray.empty l).get! k = limbs4Byte l k :=
    pushLimbs4LE_empty_get! l hk
  have hsz : (BellaNova.MSM.pushLimbs4LE ByteArray.empty l).size = 32 :=
    BellaNova.MSM.pushLimbs4LE_size ByteArray.empty l
  unfold encodeLimbs4WithTopBit
  generalize BellaNova.MSM.pushLimbs4LE ByteArray.empty l = raw at hraw hsz ⊢
  have hlt : k < raw.data.size := by change k < raw.size; rw [hsz]; exact hk
  have hgetD : raw.data.getD k 0 = raw.get! k := by
    cases raw with
    | mk bs =>
      unfold ByteArray.get!
      dsimp only
      rw [getElem!_pos bs k hlt]
      simp [Array.getD, hlt]
  simp only [Vector.getElem_ofFn, hgetD, hraw]
  by_cases hk31 : k = 31
  · subst hk31; rfl
  · simp [hk31]

private theorem encodeLimbs4WithTopBit_get! (l : Limbs4) (tb : Bool) {k : Nat} (hk : k < 32) :
    (encodeLimbs4WithTopBit l tb).toByteArray.get! k =
      if k == 31 then
        if tb then (limbs4Byte l 31 &&& 0x7f) ||| 0x80 else limbs4Byte l 31 &&& 0x7f
      else limbs4Byte l k :=
  (digest_toByteArray_get! _ hk).trans (encodeLimbs4WithTopBit_get l tb hk)

private theorem digestEquiv_left_inv (d : Digest32) :
    encodeLimbs4WithTopBit (bytesTo255BitLimbs4 d.toByteArray) (digestTopBit d) = d := by
  have hget : ∀ k (hk : k < 32), d.toByteArray.get! k = d[k] := fun k hk =>
    digest_toByteArray_get! d hk
  have hload0 : loadUInt64LE d.toByteArray 0 =
      d[0].toUInt64 ||| (d[1].toUInt64 <<< 8) ||| (d[2].toUInt64 <<< 16) ||| (d[3].toUInt64 <<< 24) |||
      (d[4].toUInt64 <<< 32) ||| (d[5].toUInt64 <<< 40) ||| (d[6].toUInt64 <<< 48) ||| (d[7].toUInt64 <<< 56) := by
    simp [loadUInt64LE, hget]
  have hload1 : loadUInt64LE d.toByteArray 8 =
      d[8].toUInt64 ||| (d[9].toUInt64 <<< 8) ||| (d[10].toUInt64 <<< 16) ||| (d[11].toUInt64 <<< 24) |||
      (d[12].toUInt64 <<< 32) ||| (d[13].toUInt64 <<< 40) ||| (d[14].toUInt64 <<< 48) ||| (d[15].toUInt64 <<< 56) := by
    simp [loadUInt64LE, hget]
  have hload2 : loadUInt64LE d.toByteArray 16 =
      d[16].toUInt64 ||| (d[17].toUInt64 <<< 8) ||| (d[18].toUInt64 <<< 16) ||| (d[19].toUInt64 <<< 24) |||
      (d[20].toUInt64 <<< 32) ||| (d[21].toUInt64 <<< 40) ||| (d[22].toUInt64 <<< 48) ||| (d[23].toUInt64 <<< 56) := by
    simp [loadUInt64LE, hget]
  have hload3 : loadUInt64LE d.toByteArray 24 =
      d[24].toUInt64 ||| (d[25].toUInt64 <<< 8) ||| (d[26].toUInt64 <<< 16) ||| (d[27].toUInt64 <<< 24) |||
      (d[28].toUInt64 <<< 32) ||| (d[29].toUInt64 <<< 40) ||| (d[30].toUInt64 <<< 48) ||| (d[31].toUInt64 <<< 56) := by
    simp [loadUInt64LE, hget]
  have hg0 := uint64_pack_get_bytes d[0] d[1] d[2] d[3] d[4] d[5] d[6] d[7]
  have hg1 := uint64_pack_get_bytes d[8] d[9] d[10] d[11] d[12] d[13] d[14] d[15]
  have hg2 := uint64_pack_get_bytes d[16] d[17] d[18] d[19] d[20] d[21] d[22] d[23]
  have hg3 := uint64_pack_get_bytes_mask63 d[24] d[25] d[26] d[27] d[28] d[29] d[30] d[31]
  rw [← hload0] at hg0
  rw [← hload1] at hg1
  rw [← hload2] at hg2
  rw [← hload3] at hg3
  generalize hl : bytesTo255BitLimbs4 d.toByteArray = l
  have hl0 : l.l0 = loadUInt64LE d.toByteArray 0 := by rw [← hl]; rfl
  have hl1 : l.l1 = loadUInt64LE d.toByteArray 8 := by rw [← hl]; rfl
  have hl2 : l.l2 = loadUInt64LE d.toByteArray 16 := by rw [← hl]; rfl
  have hl3 : l.l3 = loadUInt64LE d.toByteArray 24 &&& (0x7fffffffffffffff : UInt64) := by rw [← hl]; rfl
  ext i hi
  change (encodeLimbs4WithTopBit l (digestTopBit d))[i] = d[i]
  rw [encodeLimbs4WithTopBit_get l (digestTopBit d) hi]
  interval_cases i <;>
    simp [limbs4Byte, hl0, hl1, hl2, hl3, hg0, hg1, hg2, hg3, digestTopBit, encode_byte31_roundtrip]

private theorem digestEquiv_right_inv (l : Limbs4) (hl : l.toNat < 2 ^ 255) (tb : Bool) :
    bytesTo255BitLimbs4 (encodeLimbs4WithTopBit l tb).toByteArray = l ∧
    digestTopBit (encodeLimbs4WithTopBit l tb) = tb := by
  have htb : digestTopBit (encodeLimbs4WithTopBit l tb) = tb := by
    unfold digestTopBit
    rw [encodeLimbs4WithTopBit_get l tb (by decide)]
    simpa using digestTopBit_encode (limbs4Byte l 31) tb
  refine ⟨?_, htb⟩
  cases l with
  | mk l0 l1 l2 l3 =>
    have g := fun {k : Nat} (hk : k < 32) => encodeLimbs4WithTopBit_get! ⟨l0, l1, l2, l3⟩ tb hk
    unfold bytesTo255BitLimbs4
    simp only [Limbs4.mk.injEq]
    refine ⟨?_, ?_, ?_, ?_⟩
    · unfold loadUInt64LE
      rw [g (by decide), g (by decide), g (by decide), g (by decide),
          g (by decide), g (by decide), g (by decide), g (by decide)]
      simpa [limbs4Byte] using uint64_pack_bytes_reconstruct l0
    · unfold loadUInt64LE
      rw [g (by decide), g (by decide), g (by decide), g (by decide),
          g (by decide), g (by decide), g (by decide), g (by decide)]
      simpa [limbs4Byte] using uint64_pack_bytes_reconstruct l1
    · unfold loadUInt64LE
      rw [g (by decide), g (by decide), g (by decide), g (by decide),
          g (by decide), g (by decide), g (by decide), g (by decide)]
      simpa [limbs4Byte] using uint64_pack_bytes_reconstruct l2
    · unfold loadUInt64LE
      rw [g (by decide), g (by decide), g (by decide), g (by decide),
          g (by decide), g (by decide), g (by decide), g (by decide)]
      dsimp only [limbs4Byte]
      simp only [beq_iff_eq, Nat.reduceEqDiff, ↓reduceIte]
      rw [uint64_pack_bytes_mask63 _ _ _ _ _ _ _ _ tb]
      have hrec : (l3.toUInt8.toUInt64 ||| (l3 >>> 8).toUInt8.toUInt64 <<< 8 |||
          (l3 >>> 16).toUInt8.toUInt64 <<< 16 ||| (l3 >>> 24).toUInt8.toUInt64 <<< 24 |||
          (l3 >>> 32).toUInt8.toUInt64 <<< 32 ||| (l3 >>> 40).toUInt8.toUInt64 <<< 40 |||
          (l3 >>> 48).toUInt8.toUInt64 <<< 48 ||| (l3 >>> 56).toUInt8.toUInt64 <<< 56) = l3 :=
        uint64_pack_bytes_reconstruct l3
      simpa [Nat.reduceDiv, Nat.reduceMod] using
        (congrArg (· &&& (0x7fffffffffffffff : UInt64)) hrec).trans
          (uint64_and_mask63_eq_self ((limbs4_toNat_lt_two_pow_255_iff ⟨l0, l1, l2, l3⟩).mp hl))

private def digestEquivLimbs4TopBit :
    Digest32 ≃ {l : Limbs4 // l.toNat < 2 ^ 255} × Bool where
  toFun d := (⟨bytesTo255BitLimbs4 d.toByteArray, bytesTo255BitLimbs4_toNat_lt _⟩, digestTopBit d)
  invFun p := encodeLimbs4WithTopBit p.1.1 p.2
  left_inv d := digestEquiv_left_inv d
  right_inv p := by
    obtain ⟨⟨l, hl⟩, tb⟩ := p
    obtain ⟨h1, h2⟩ := digestEquiv_right_inv l hl tb
    exact Prod.ext (Subtype.ext h1) h2

/-! ## Step 2: `discreteETVDist`, Query Injectivity, & Rejection-Sampling Coupling -/

section ETVCoupling

open MeasureTheory ProbabilityTheory

private theorem discreteETVDist_self {m : Type → Type _} [EvalDistSemantics m] {α : Type}
    (mx : m α) : discreteETVDist mx mx = 0 := by
  let : MeasurableSpace α := ⊤
  exact measureETVDist_self mx

private theorem discreteETVDist_comm {m : Type → Type _} [EvalDistSemantics m] {α : Type}
    (mx my : m α) : discreteETVDist mx my = discreteETVDist my mx := by
  let : MeasurableSpace α := ⊤
  exact measureETVDist_comm mx my

private theorem discreteETVDist_triangle {m : Type → Type _} [EvalDistSemantics m] {α : Type}
    (mx my mz : m α) : discreteETVDist mx mz ≤ discreteETVDist mx my + discreteETVDist my mz := by
  let : MeasurableSpace α := ⊤
  exact measureETVDist_triangle mx my mz

private theorem discreteETVDist_le_one {α : Type} (mx my : ProbComp α) :
    discreteETVDist mx my ≤ 1 := by
  let : MeasurableSpace α := ⊤
  exact measureETVDist_le_one mx my

private theorem discreteETVDist_eq_zero_of_evalDistEq {α : Type}
    {mx my : ProbComp α} (h : mx =ᵈ my) : discreteETVDist mx my = 0 := by
  let : MeasurableSpace α := ⊤
  change measureETVDist mx my = 0
  rw [measureETVDist, h.evalDist_eq, Measure.statEDist_self]

private theorem discreteETVDist_bind_le {α β : Type}
    (mx my : ProbComp α) (f : α → ProbComp β) :
    discreteETVDist (mx >>= f) (my >>= f) ≤ discreteETVDist mx my := by
  let : MeasurableSpace α := ⊤
  let : MeasurableSpace β := ⊤
  exact measureETVDist_bind_le mx my f Measurable.of_discrete

private theorem discreteETVDist_map_le {α β : Type}
    (mx my : ProbComp α) (f : α → β) :
    discreteETVDist (f <$> mx) (f <$> my) ≤ discreteETVDist mx my := by
  simpa only [map_eq_bind_pure_comp] using discreteETVDist_bind_le mx my (pure ∘ f)

private theorem discreteETVDist_bind_bind_le_lintegral {α β : Type}
    (mx : ProbComp α) (f g : α → ProbComp β) (bound : α → ℝ≥0∞)
    (hbound : ∀ a ∈ support mx, discreteETVDist (f a) (g a) ≤ bound a) :
    discreteETVDist (mx >>= f) (mx >>= g) ≤
      (let : MeasurableSpace α := ⊤; ∫⁻ a, bound a ∂𝒟[mx]) := by
  let : MeasurableSpace α := ⊤
  let : MeasurableSpace β := ⊤
  exact measureETVDist_bind_bind_le_lintegral mx f g
    Measurable.of_discrete Measurable.of_discrete bound
    ((evalDist_ae_mem_support mx).mono fun a ha => hbound a ha)

private theorem discreteETVDist_bind_bind_le_add_lintegral {α β : Type}
    (mx my : ProbComp α) (f g : α → ProbComp β) (bound : α → ℝ≥0∞)
    (hbound : ∀ a ∈ support my, discreteETVDist (f a) (g a) ≤ bound a) :
    discreteETVDist (mx >>= f) (my >>= g) ≤
      discreteETVDist mx my + (let : MeasurableSpace α := ⊤; ∫⁻ a, bound a ∂𝒟[my]) := by
  let : MeasurableSpace α := ⊤
  let : MeasurableSpace β := ⊤
  exact measureETVDist_bind_bind_le_add_lintegral mx my f g
    Measurable.of_discrete Measurable.of_discrete bound
    ((evalDist_ae_mem_support my).mono fun a ha => hbound a ha)

private theorem discreteETVDist_bind_bind_le_of_bad {α β : Type}
    (mx : ProbComp α) (f g : α → ProbComp β) (bad : Set α) (ε : ℝ≥0∞)
    (hgood : ∀ a ∈ support mx, a ∉ bad → discreteETVDist (f a) (g a) ≤ ε) :
    discreteETVDist (mx >>= f) (mx >>= g) ≤
      (let : MeasurableSpace α := ⊤; 𝒟[mx] bad) + ε := by
  let : MeasurableSpace α := ⊤
  let : MeasurableSpace β := ⊤
  have hae : ∀ᵐ a ∂𝒟[mx], a ∉ bad → measureETVDist (f a) (g a) ≤ ε :=
    (evalDist_ae_mem_support mx).mono fun a ha hnb => hgood a ha hnb
  have h := measureETVDist_bind_bind_le_of_bad mx f g
    Measurable.of_discrete Measurable.of_discrete MeasurableSet.of_discrete ε hae
  have hle : ε * 𝒟[mx] badᶜ ≤ ε :=
    mul_le_of_le_one_right bot_le
      ((measure_mono (Set.subset_univ _)).trans_eq (evalDist_apply_univ_eq_one mx))
  exact h.trans (add_le_add le_rfl hle)

private theorem discreteETVDist_bind_congr_right {α β : Type}
    (mx my : ProbComp α) (f g : α → ProbComp β) (ε₁ ε₂ : ℝ≥0∞)
    (hpref : discreteETVDist mx my ≤ ε₁)
    (hsuff : ∀ a ∈ support my, discreteETVDist (f a) (g a) ≤ ε₂) :
    discreteETVDist (mx >>= f) (my >>= g) ≤ ε₁ + ε₂ := by
  let : MeasurableSpace α := ⊤
  have h1 := discreteETVDist_bind_bind_le_add_lintegral mx my f g (fun _ => ε₂) hsuff
  have h2 : (∫⁻ _ : α, ε₂ ∂𝒟[my]) ≤ ε₂ := by
    rw [lintegral_const, evalDist_apply_univ_eq_one, mul_one]
  exact h1.trans (add_le_add hpref h2)

private theorem discreteETVDist_eq_of_evalDistEq_right {α : Type}
    {mx my mz : ProbComp α} (h : my =ᵈ mz) :
    discreteETVDist mx mz = discreteETVDist mx my := by
  let : MeasurableSpace α := ⊤
  change measureETVDist mx mz = measureETVDist mx my
  rw [measureETVDist, measureETVDist, h.evalDist_eq]

end ETVCoupling

private theorem byteArray_append_inj_right {a b₁ b₂ : ByteArray}
    (h : a ++ b₁ = a ++ b₂) : b₁ = b₂ :=
  (ByteArray.append_right_inj a).mp h

private theorem byteArray_append_inj_left {a₁ a₂ b₁ b₂ : ByteArray}
    (hb : b₁.size = b₂.size) (h : a₁ ++ b₁ = a₂ ++ b₂) : a₁ = a₂ ∧ b₁ = b₂ :=
  (ByteArray.append_eq_append_iff_of_size_eq_right hb).mp h

private theorem encodeUInt64LE_byte {x : UInt64} {k : Nat} (hk : k < 64) :
    UInt8.ofNat ((x.toNat >>> k) &&& 0xff) = (x >>> UInt64.ofNat k).toUInt8 := by
  apply UInt8.eq_of_toBitVec_eq
  apply BitVec.eq_of_toNat_eq
  change ((x.toNat >>> k) &&& 0xff) % 256 = (x >>> UInt64.ofNat k).toUInt8.toNat
  have hmask : ∀ n : Nat, (n &&& 0xff) = n % 256 := fun n => by
    change n &&& (2 ^ 8 - 1) = n % 2 ^ 8
    exact Nat.and_two_pow_sub_one_eq_mod n 8
  have hmod : ((UInt64.ofNat k).toNat % 64) = k := by
    rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega : k < 2 ^ 64), Nat.mod_eq_of_lt hk]
  rw [hmask, UInt64.toNat_toUInt8, UInt64.toNat_shiftRight, hmod, Nat.mod_mod]

private theorem encodeUInt64LE_inj {x y : UInt64}
    (h : encodeUInt64LE x = encodeUInt64LE y) : x = y := by
  have hget : ∀ (z : UInt64) (k : Nat) (hk : k < 8),
      (encodeUInt64LE z).data[k]'(by unfold encodeUInt64LE; simp; omega) =
      (match k with
       | 0 => UInt8.ofNat ((z.toNat >>> 0) &&& 0xff)
       | 1 => UInt8.ofNat ((z.toNat >>> 8) &&& 0xff)
       | 2 => UInt8.ofNat ((z.toNat >>> 16) &&& 0xff)
       | 3 => UInt8.ofNat ((z.toNat >>> 24) &&& 0xff)
       | 4 => UInt8.ofNat ((z.toNat >>> 32) &&& 0xff)
       | 5 => UInt8.ofNat ((z.toNat >>> 40) &&& 0xff)
       | 6 => UInt8.ofNat ((z.toNat >>> 48) &&& 0xff)
       | _ => UInt8.ofNat ((z.toNat >>> 56) &&& 0xff)) := fun z k hk => by
    interval_cases k <;> rfl
  have hb : ∀ (k : Nat) (hk : k < 8),
      (encodeUInt64LE x).data[k]'(by unfold encodeUInt64LE; simp; omega) =
      (encodeUInt64LE y).data[k]'(by unfold encodeUInt64LE; simp; omega) := fun k hk => by
    have ha := congrArg (fun b : ByteArray => b.data[k]?) h
    have hx : (encodeUInt64LE x).data[k]? =
        some ((encodeUInt64LE x).data[k]'(by unfold encodeUInt64LE; simp; omega)) := by
      simp
    have hy : (encodeUInt64LE y).data[k]? =
        some ((encodeUInt64LE y).data[k]'(by unfold encodeUInt64LE; simp; omega)) := by
      simp
    rw [hx, hy] at ha
    exact Option.some.inj ha
  have hs : ∀ (k : Nat) (hk : k < 8),
      (x >>> UInt64.ofNat (k * 8)).toUInt8 = (y >>> UInt64.ofNat (k * 8)).toUInt8 := fun k hk => by
    rw [← encodeUInt64LE_byte (by omega : k * 8 < 64), ← encodeUInt64LE_byte (by omega : k * 8 < 64)]
    have hxy := hb k hk
    rw [hget x k hk, hget y k hk] at hxy
    interval_cases k <;> exact hxy
  have h0 : x.toUInt8 = y.toUInt8 := by simpa using hs 0 (by decide)
  have h1 : (x >>> 8).toUInt8 = (y >>> 8).toUInt8 := hs 1 (by decide)
  have h2 : (x >>> 16).toUInt8 = (y >>> 16).toUInt8 := hs 2 (by decide)
  have h3 : (x >>> 24).toUInt8 = (y >>> 24).toUInt8 := hs 3 (by decide)
  have h4 : (x >>> 32).toUInt8 = (y >>> 32).toUInt8 := hs 4 (by decide)
  have h5 : (x >>> 40).toUInt8 = (y >>> 40).toUInt8 := hs 5 (by decide)
  have h6 : (x >>> 48).toUInt8 = (y >>> 48).toUInt8 := hs 6 (by decide)
  have h7 : (x >>> 56).toUInt8 = (y >>> 56).toUInt8 := hs 7 (by decide)
  rw [← uint64_pack_bytes_reconstruct x, ← uint64_pack_bytes_reconstruct y,
    h0, h1, h2, h3, h4, h5, h6, h7]

private theorem encodeUInt64LE_size (x : UInt64) : (encodeUInt64LE x).size = 8 := by
  unfold encodeUInt64LE; rfl

private theorem digest32_toByteArray_inj {s₁ s₂ : Digest32}
    (h : s₁.toByteArray = s₂.toByteArray) : s₁ = s₂ := by
  have ha := congrArg ByteArray.data h
  cases s₁ with | mk a1 ha1 => cases s₂ with | mk a2 ha2 =>
    have heq : a1 = a2 := ha
    subst heq; rfl

private theorem digest32_toByteArray_size (s : Digest32) : s.toByteArray.size = 32 := by
  simp [Digest32.toByteArray, ByteArray.size]

private theorem encodeExpandQueryBytes_inj_seed {tag : String} {s₁ s₂ : Digest32} {c₁ c₂ : UInt64}
    (h : encodeExpandQueryBytes tag s₁ c₁ = encodeExpandQueryBytes tag s₂ c₂) :
    s₁ = s₂ ∧ c₁ = c₂ := by
  unfold encodeExpandQueryBytes at h
  have h1 := byteArray_append_inj_left ((encodeUInt64LE_size c₁).trans (encodeUInt64LE_size c₂).symm) h
  have hs := byteArray_append_inj_right h1.1
  exact ⟨digest32_toByteArray_inj hs, encodeUInt64LE_inj h1.2⟩

private theorem uint64_add_nat_ne {ctr : UInt64} {j k : Nat} (hj : j < UInt64.size)
    (hk : k < UInt64.size) (hjk : j ≠ k) :
    ctr + UInt64.ofNat j ≠ ctr + UInt64.ofNat k := by
  intro heq
  have h := congrArg UInt64.toNat heq
  rw [UInt64.toNat_add, UInt64.toNat_add, UInt64.toNat_ofNat', UInt64.toNat_ofNat',
    Nat.mod_eq_of_lt hj, Nat.mod_eq_of_lt hk] at h
  change (ctr.toNat + j) % UInt64.size = (ctr.toNat + k) % UInt64.size at h
  rw [show UInt64.size = 2 ^ 64 by rfl] at h hj hk
  have hc : ctr.toNat < 2 ^ 64 := ctr.toBitVec.isLt
  omega

private theorem nat_card_digest32 : Nat.card Digest32 = 2 ^ 256 := by
  have e : Digest32 ≃ (Fin 32 → Fin 256) :=
    { toFun := fun v i => equivFinUInt8.symm (v[i.val])
      invFun := fun f => Vector.ofFn (fun i => equivFinUInt8 (f i))
      left_inv := fun v => by ext i hi; simp
      right_inv := fun f => by ext i; simp }
  rw [Nat.card_congr e, Nat.card_fun, Nat.card_fin, Nat.card_fin]
  decide

private theorem nat_card_fieldModel (F : Type) [FieldModel F] :
    Nat.card F = FieldModel.modulus F := by
  rw [Nat.card_congr (FieldModel.equivFin F).symm, Nat.card_fin]

private theorem nat_card_fieldModel_units (F : Type) [FieldModel F] :
    Nat.card Fˣ = FieldModel.modulus F - 1 := by
  rw [Nat.card_congr (FieldModel.equivFinUnits F).symm, Nat.card_fin]

private def goodDigest {F : Type} [FieldModel F] (ops : CanonicalSqueezeOps F)
    (nonZero : Bool) (d : Digest32) : Bool :=
  let l := bytesTo255BitLimbs4 d.toByteArray
  Limbs4.lt l ops.modLimbs && (!nonZero || !limbs4IsZero l)

private theorem goodDigest_iff {F : Type} [FieldModel F] (ops : CanonicalSqueezeOps F)
    (nonZero : Bool) (d : Digest32) :
    goodDigest ops nonZero d = true ↔
      (bytesTo255BitLimbs4 d.toByteArray).toNat < FieldModel.modulus F ∧
      (nonZero = true → (bytesTo255BitLimbs4 d.toByteArray).toNat ≠ 0) := by
  unfold goodDigest
  have hlt : Limbs4.lt (bytesTo255BitLimbs4 d.toByteArray) ops.modLimbs = true ↔
      (bytesTo255BitLimbs4 d.toByteArray).toNat < FieldModel.modulus F := by
    rw [Limbs4.lt_iff, ops.modLimbs_toNat]
  have hz : limbs4IsZero (bytesTo255BitLimbs4 d.toByteArray) = true ↔
      (bytesTo255BitLimbs4 d.toByteArray).toNat = 0 := by
    rw [limbs4IsZero_eq_true_iff]
    constructor
    · intro h; rw [h, Limbs4.toNat_zero]
    · intro h; exact Limbs4.toNat_injective (by simpa [Limbs4.toNat_zero] using h)
  have hnz : limbs4IsZero (bytesTo255BitLimbs4 d.toByteArray) = false ↔
      (bytesTo255BitLimbs4 d.toByteArray).toNat ≠ 0 :=
    Bool.eq_false_iff.trans (not_congr hz)
  cases nonZero <;> simp [hlt, hnz]

private theorem goodDigest_encode {F : Type} [FieldModel F] (ops : CanonicalSqueezeOps F)
    (nonZero : Bool) (x : F) (hx : nonZero = true → x ≠ 0) (tb : Bool) :
    goodDigest ops nonZero (encodeLimbs4WithTopBit (ops.toLimbs x) tb) = true ∧
    ops.ofCanonical (bytesTo255BitLimbs4 (encodeLimbs4WithTopBit (ops.toLimbs x) tb).toByteArray) = x := by
  have hrt := (digestEquiv_right_inv (ops.toLimbs x) (ops.toLimbs_lt x) tb).1
  refine ⟨(goodDigest_iff ops nonZero _).mpr ?_, ?_⟩
  · rw [hrt, ops.toLimbs_toNat]
    refine ⟨FieldModel.toNat_lt x, fun hnz => ?_⟩
    intro hz
    exact hx hnz (FieldModel.toNat_eq_zero.mp hz)
  · rw [hrt, ops.ofCanonical_toLimbs]

private def idealChallenge (F : Type) [FieldModel F] [SampleableType F] [SampleableType Fˣ]
    (nonZero : Bool) : ProbComp F :=
  if nonZero then Units.val <$> ($ᵗ Fˣ) else ($ᵗ F)

private noncomputable def realSampleFromBase {F : Type} [FieldModel F]
    (ops : CanonicalSqueezeOps F) (nonZero : Bool) (domainTag : String) (seed : Digest32)
    (ctr : UInt64) (rem : Nat) (cache : Sha256ROSpec.QueryCache) :
    ProbComp ((F × UInt64) × Sha256ROSpec.QueryCache) :=
  (simulateQ Sha256ROSpec.randomOracle
    (romSampleFromBase ops.modLimbs ops.ofCanonical ops.fallback nonZero domainTag seed ctr rem)).run cache

private def progSampleWithIdeal {F : Type} [FieldModel F] [SampleableType F] [SampleableType Fˣ]
    (ops : CanonicalSqueezeOps F) (nonZero : Bool) (domainTag : String) (seed : Digest32)
    (ctr : UInt64) (rem : Nat) (cache : Sha256ROSpec.QueryCache) :
    ProbComp ((F × UInt64) × Sha256ROSpec.QueryCache) := do
  let target ← idealChallenge F nonZero
  let (nextCtr, cache') ← programSampleFromBase ops.modLimbs ops.toLimbs nonZero
    domainTag seed ctr target rem cache
  pure ((target, nextCtr), cache')

private noncomputable def realSampleArrayFromBase {F : Type} [FieldModel F]
    (ops : CanonicalSqueezeOps F) (domainTag : String) (seed : Digest32)
    (initCtr : UInt64) (n : Nat) (cache : Sha256ROSpec.QueryCache) :
    ProbComp ((Array F × UInt64) × Sha256ROSpec.QueryCache) :=
  (simulateQ Sha256ROSpec.randomOracle
    (romSampleArrayFromBase ops.modLimbs ops.ofCanonical ops.fallback domainTag seed initCtr n)).run cache

private def progSampleArrayWithIdeal {F : Type} [FieldModel F] [SampleableType F]
    (ops : CanonicalSqueezeOps F) (domainTag : String) (seed : Digest32)
    (initCtr : UInt64) (n : Nat) (cache : Sha256ROSpec.QueryCache) :
    ProbComp ((Array F × UInt64) × Sha256ROSpec.QueryCache) := do
  let vec ← SampleableType.vector F n
  let (nextCtr, cache') ← (vec.toArray.foldlM (fun ctr t =>
    programSampleFromBase ops.modLimbs ops.toLimbs false domainTag seed ctr t
      transcriptSqueezeMaxAttempts) initCtr).run cache
  pure ((vec.toArray, nextCtr), cache')

section RejectionCoupling

open MeasureTheory ProbabilityTheory

private theorem evalDist_uniformSample_singleton {α : Type} [SampleableType α]
    [MeasurableSpace α] [MeasurableSingletonClass α] (x : α) :
    𝒟[$ᵗ α] {x} = (Nat.card α : ℝ≥0∞)⁻¹ := by
  let : Fintype α := Fintype.ofFinite α
  rw [SampleableType.evalDist_uniformSample, uniformOn_univ_apply_singleton, Fintype.card_eq_nat_card]

private theorem evalDist_uniformSample_apply {α : Type} [SampleableType α]
    [MeasurableSpace α] [MeasurableSingletonClass α] (s : Set α) :
    𝒟[$ᵗ α] s = (s.encard : ℝ≥0∞) * (Nat.card α : ℝ≥0∞)⁻¹ := by
  let : Fintype α := Fintype.ofFinite α
  rw [SampleableType.evalDist_uniformSample, uniformOn_univ,
    Measure.count_apply MeasurableSet.of_discrete, div_eq_mul_inv, Fintype.card_eq_nat_card]

private def sampleGoodDigest {F : Type} [FieldModel F] [SampleableType F]
    [SampleableType Fˣ] (ops : CanonicalSqueezeOps F) (nonZero : Bool) : ProbComp Digest32 := do
  let t ← idealChallenge F nonZero
  let tb ← $ᵗ Bool
  pure (encodeLimbs4WithTopBit (ops.toLimbs t) tb)

private def resampleIfGood {F : Type} [FieldModel F] [SampleableType F]
    [SampleableType Fˣ] (ops : CanonicalSqueezeOps F) (nonZero : Bool) : ProbComp Digest32 := do
  let c ← $ᵗ Digest32
  if goodDigest ops nonZero c then sampleGoodDigest ops nonZero else pure c

private noncomputable def goodCard {F : Type} [FieldModel F] (_ops : CanonicalSqueezeOps F)
    (nonZero : Bool) : Nat :=
  2 * (if nonZero then FieldModel.modulus F - 1 else FieldModel.modulus F)

private theorem goodCard_pos {F : Type} [FieldModel F] (ops : CanonicalSqueezeOps F)
    (nonZero : Bool) : 0 < goodCard ops nonZero := by
  unfold goodCard
  have hgt := ops.two_pow_254_lt
  cases nonZero <;> simp <;> omega

private theorem goodCard_ge_two_pow_255 {F : Type} [FieldModel F] (ops : CanonicalSqueezeOps F)
    (nonZero : Bool) : 2 ^ 255 ≤ goodCard ops nonZero := by
  unfold goodCard
  have hgt := ops.two_pow_254_lt
  cases nonZero <;> simp <;> omega

private theorem goodDigest_set_encard {F : Type} [FieldModel F]
    (ops : CanonicalSqueezeOps F) (nonZero : Bool) :
    {d : Digest32 | goodDigest ops nonZero d = true}.encard = (goodCard ops nonZero : ℕ∞) := by
  let S := {d : Digest32 | goodDigest ops nonZero d = true}
  let T := {x : F // nonZero = true → x ≠ 0}
  have e : S ≃ T × Bool :=
    { toFun := fun d =>
        (⟨ops.ofCanonical (bytesTo255BitLimbs4 d.1.toByteArray), fun hnz => by
          have hd := (goodDigest_iff ops nonZero d.1).mp d.2
          rw [ops.ofCanonical_eq_natCast]
          exact FieldModel.natCast_ne_zero_of_lt (Nat.pos_of_ne_zero (hd.2 hnz)) hd.1⟩,
          digestTopBit d.1)
      invFun := fun p =>
        ⟨encodeLimbs4WithTopBit (ops.toLimbs p.1.1) p.2,
          (goodDigest_encode ops nonZero p.1.1 p.1.2 p.2).1⟩
      left_inv := fun d => by
        have hlt := ((goodDigest_iff ops nonZero d.1).mp d.2).1
        apply Subtype.ext
        dsimp only
        rw [ops.toLimbs_ofCanonical hlt]
        exact digestEquiv_left_inv d.1
      right_inv := fun p => by
        obtain ⟨hgd, hval⟩ := goodDigest_encode ops nonZero p.1.1 p.1.2 p.2
        have hrt := digestEquiv_right_inv (ops.toLimbs p.1.1) (ops.toLimbs_lt p.1.1) p.2
        exact Prod.ext (Subtype.ext hval) hrt.2 }
  have hcardT : Nat.card T = if nonZero then FieldModel.modulus F - 1 else FieldModel.modulus F := by
    cases nonZero with
    | false =>
      have eT : T ≃ F :=
        { toFun := Subtype.val
          invFun := fun x => ⟨x, fun h => by cases h⟩
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl }
      simp [Nat.card_congr eT, nat_card_fieldModel]
    | true =>
      have eT : T ≃ Fˣ :=
        { toFun := fun x => Units.mk0 x.1 (x.2 rfl)
          invFun := fun u => ⟨u.val, fun _ => u.ne_zero⟩
          left_inv := fun _ => rfl
          right_inv := fun _ => Units.ext rfl }
      simp [Nat.card_congr eT, nat_card_fieldModel_units]
  have hcard : Nat.card S = goodCard ops nonZero := by
    rw [Nat.card_congr e, Nat.card_prod, hcardT, Nat.card_eq_fintype_card, Fintype.card_bool,
      goodCard, mul_comm]
  have hfin : S.Finite := Set.toFinite S
  calc S.encard = (S.ncard : ℕ∞) := hfin.cast_ncard_eq.symm
    _ = (Nat.card S : ℕ∞) := by rw [Nat.card_coe_set_eq]
    _ = (goodCard ops nonZero : ℕ∞) := by rw [hcard]

private theorem idealChallenge_ne_zero_of_mem_support {F : Type} [FieldModel F]
    [SampleableType F] [SampleableType Fˣ] {nonZero : Bool} {t : F}
    (ht : t ∈ support (idealChallenge F nonZero)) (hnz : nonZero = true) : t ≠ 0 := by
  subst hnz
  simp only [idealChallenge, ↓reduceIte, map_eq_bind_pure_comp] at ht
  rcases MonadAttach.mem_support_bind.mp ht with ⟨u, _, hu⟩
  simp only [Function.comp_apply, support_pure, Set.mem_singleton_iff] at hu
  subst hu
  exact u.ne_zero

private theorem evalDist_idealChallenge_singleton {F : Type} [FieldModel F]
    [SampleableType F] [SampleableType Fˣ]
    [MeasurableSpace F] [MeasurableSingletonClass F] (nonZero : Bool) (t : F) :
    𝒟[idealChallenge F nonZero] {t} =
      if nonZero then
        if t = 0 then 0 else ((FieldModel.modulus F - 1 : Nat) : ℝ≥0∞)⁻¹
      else (FieldModel.modulus F : ℝ≥0∞)⁻¹ := by
  let : MeasurableSpace Fˣ := ⊤
  cases nonZero with
  | false =>
    simp [idealChallenge, evalDist_uniformSample_singleton, nat_card_fieldModel]
  | true =>
    simp only [idealChallenge, ↓reduceIte]
    rw [evalDist_map_of_discrete, Measure.map_apply Measurable.of_discrete MeasurableSet.of_discrete]
    by_cases ht : t = 0
    · subst ht
      have hpre : Units.val ⁻¹' {(0 : F)} = ∅ := by
        ext u; simp [u.ne_zero]
      simp only [↓reduceIte, hpre, measure_empty]
    · have hpre : Units.val ⁻¹' {t} = ({Units.mk0 t ht} : Set Fˣ) := by
        ext u; simp [Units.ext_iff]
      simp only [ht, ↓reduceIte, hpre, evalDist_uniformSample_singleton, nat_card_fieldModel_units]

private theorem evalDist_sampleGoodDigest_singleton {F : Type} [FieldModel F]
    [SampleableType F] [SampleableType Fˣ]
    (ops : CanonicalSqueezeOps F) (nonZero : Bool) (d : Digest32) :
    (let : MeasurableSpace Digest32 := ⊤;
      𝒟[sampleGoodDigest ops nonZero] {d} =
        if goodDigest ops nonZero d then (goodCard ops nonZero : ℝ≥0∞)⁻¹ else 0) := by
  dsimp only
  let : MeasurableSpace Digest32 := ⊤
  let : MeasurableSpace F := ⊤
  let : MeasurableSpace Bool := ⊤
  unfold sampleGoodDigest
  rw [evalDist_bind_of_discrete, Measure.bind_apply MeasurableSet.of_discrete Measurable.of_discrete.aemeasurable]
  simp_rw [evalDist_bind_of_discrete, Measure.bind_apply MeasurableSet.of_discrete Measurable.of_discrete.aemeasurable,
    evalDist_pure]
  rw [lintegral_countable']
  simp_rw [lintegral_countable']
  have hsingle : ∀ (t : F) (tb : Bool),
      (Measure.dirac (encodeLimbs4WithTopBit (ops.toLimbs t) tb) {d}) =
        if encodeLimbs4WithTopBit (ops.toLimbs t) tb = d then 1 else 0 := fun t tb => by
    rw [Measure.dirac_apply' _ MeasurableSet.of_discrete]
    simp [Set.indicator_apply, eq_comm]
  simp_rw [hsingle, evalDist_uniformSample_singleton, Nat.card_eq_fintype_card, Fintype.card_bool,
    Nat.cast_ofNat]
  have hbool : ∀ t : F,
      (∑' tb : Bool, (if encodeLimbs4WithTopBit (ops.toLimbs t) tb = d then 1 else 0) * (2 : ℝ≥0∞)⁻¹) =
        if encodeLimbs4WithTopBit (ops.toLimbs t) (digestTopBit d) = d then (2 : ℝ≥0∞)⁻¹ else 0 := by
    intro t
    have htb : ∀ tb : Bool, encodeLimbs4WithTopBit (ops.toLimbs t) tb = d → tb = digestTopBit d := by
      intro tb h
      subst h
      exact (digestEquiv_right_inv (ops.toLimbs t) (ops.toLimbs_lt t) tb).2.symm
    rw [tsum_eq_single (digestTopBit d)]
    · split_ifs <;> simp
    · intro tb hne
      have hnot : encodeLimbs4WithTopBit (ops.toLimbs t) tb ≠ d := fun heq => hne (htb tb heq)
      simp [hnot]
  simp_rw [hbool]
  by_cases hgd : goodDigest ops nonZero d = true
  · simp only [hgd, ↓reduceIte]
    let t0 : F := ops.ofCanonical (bytesTo255BitLimbs4 d.toByteArray)
    have ht0 : encodeLimbs4WithTopBit (ops.toLimbs t0) (digestTopBit d) = d := by
      have hd := ((goodDigest_iff ops nonZero d).mp hgd).1
      dsimp only [t0]
      rw [ops.toLimbs_ofCanonical hd]
      exact digestEquiv_left_inv d
    have ht0_nz : nonZero = true → t0 ≠ 0 := by
      intro hnz hz
      have hd := (goodDigest_iff ops nonZero d).mp hgd
      dsimp only [t0] at hz
      rw [ops.ofCanonical_eq_natCast] at hz
      exact hd.2 hnz ((FieldModel.toNat_natCast_of_lt hd.1).symm.trans (by rw [hz, FieldModel.toNat_zero]))
    have huniq : ∀ t : F, encodeLimbs4WithTopBit (ops.toLimbs t) (digestTopBit d) = d → t = t0 := by
      intro t h
      have hrt := (digestEquiv_right_inv (ops.toLimbs t) (ops.toLimbs_lt t) (digestTopBit d)).1
      rw [h] at hrt
      dsimp only [t0]
      rw [hrt, ops.ofCanonical_toLimbs]
    rw [tsum_eq_single t0]
    · simp only [ht0, ↓reduceIte, evalDist_idealChallenge_singleton]
      unfold goodCard
      cases nonZero with
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte, mul_comm (2 : Nat)]
        have hm0 : (FieldModel.modulus F : ℝ≥0∞) ≠ 0 :=
          Nat.cast_ne_zero.mpr (by have := ops.two_pow_254_lt; omega)
        rw [Nat.cast_mul, ENNReal.mul_inv (Or.inl hm0) (Or.inl (ENNReal.natCast_ne_top _))]
        simp [mul_comm]
      | true =>
        simp only [↓reduceIte, ht0_nz rfl, mul_comm (2 : Nat)]
        have hm1 : ((FieldModel.modulus F - 1 : Nat) : ℝ≥0∞) ≠ 0 :=
          Nat.cast_ne_zero.mpr (by have := ops.two_pow_254_lt; omega)
        rw [Nat.cast_mul, ENNReal.mul_inv (Or.inl hm1) (Or.inl (ENNReal.natCast_ne_top _))]
        simp [mul_comm]
    · intro t hne
      have hnot : encodeLimbs4WithTopBit (ops.toLimbs t) (digestTopBit d) ≠ d := fun heq => hne (huniq t heq)
      simp [hnot]
  · simp only [hgd, Bool.false_eq_true, ↓reduceIte]
    refine tsum_eq_zero_iff.mpr fun t => ?_
    by_cases hnz0 : nonZero = true ∧ t = 0
    · rcases hnz0 with ⟨hnz, rfl⟩
      simp [evalDist_idealChallenge_singleton, hnz]
    · have ht_nz : nonZero = true → t ≠ 0 := fun hnz hz => hnz0 ⟨hnz, hz⟩
      have hnot : encodeLimbs4WithTopBit (ops.toLimbs t) (digestTopBit d) ≠ d := by
        intro heq
        exact hgd (heq ▸ (goodDigest_encode ops nonZero t ht_nz (digestTopBit d)).1)
      simp [hnot]

private theorem resampleIfGood_evalDistEq {F : Type} [FieldModel F]
    [SampleableType F] [SampleableType Fˣ]
    (ops : CanonicalSqueezeOps F) (nonZero : Bool) :
    resampleIfGood ops nonZero =ᵈ ($ᵗ Digest32) := by
  let : MeasurableSpace Digest32 := ⊤
  refine EvalDistEq.of_evalDist_eq (Measure.ext_of_singleton fun d => ?_)
  unfold resampleIfGood
  rw [evalDist_bind_of_discrete, Measure.bind_apply MeasurableSet.of_discrete Measurable.of_discrete.aemeasurable]
  rw [lintegral_countable', evalDist_uniformSample_singleton, nat_card_digest32]
  have hstep : ∀ c : Digest32,
      𝒟[if goodDigest ops nonZero c then sampleGoodDigest ops nonZero else pure c] {d} =
        if goodDigest ops nonZero c then
          (if goodDigest ops nonZero d then (goodCard ops nonZero : ℝ≥0∞)⁻¹ else 0)
        else (if c = d then 1 else 0) := fun c => by
    by_cases hgc : goodDigest ops nonZero c = true
    · simp only [hgc, ↓reduceIte]
      exact evalDist_sampleGoodDigest_singleton ops nonZero d
    · simp [hgc, Pi.single_apply]
  simp_rw [hstep, evalDist_uniformSample_singleton, nat_card_digest32]
  by_cases hgd : goodDigest ops nonZero d = true
  · have hsum :
        (∑' c : Digest32,
          (if goodDigest ops nonZero c = true then
            (if goodDigest ops nonZero d = true then (goodCard ops nonZero : ℝ≥0∞)⁻¹ else 0)
          else (if c = d then 1 else 0)) * ((2 ^ 256 : Nat) : ℝ≥0∞)⁻¹) =
        ∑' c : Digest32,
          if goodDigest ops nonZero c = true then
            ((2 ^ 256 : Nat) : ℝ≥0∞)⁻¹ * (goodCard ops nonZero : ℝ≥0∞)⁻¹ else 0 := by
      refine tsum_congr fun c => ?_
      by_cases hgc : goodDigest ops nonZero c = true
      · simp [hgc, hgd, mul_comm]
      · by_cases hcd : c = d
        · exfalso; exact hgc (hcd ▸ hgd)
        · simp [hgc, hcd]
    rw [hsum]
    have henc := goodDigest_set_encard ops nonZero
    have hcount :
        (∑' c : Digest32,
          if goodDigest ops nonZero c = true then
            ((2 ^ 256 : Nat) : ℝ≥0∞)⁻¹ * (goodCard ops nonZero : ℝ≥0∞)⁻¹ else 0) =
        (goodCard ops nonZero : ℝ≥0∞) *
          (((2 ^ 256 : Nat) : ℝ≥0∞)⁻¹ * (goodCard ops nonZero : ℝ≥0∞)⁻¹) := by
      have hind : ∀ c : Digest32,
          (if goodDigest ops nonZero c = true then
            ((2 ^ 256 : Nat) : ℝ≥0∞)⁻¹ * (goodCard ops nonZero : ℝ≥0∞)⁻¹ else 0) =
          ({c : Digest32 | goodDigest ops nonZero c = true}.indicator
            (fun _ => ((2 ^ 256 : Nat) : ℝ≥0∞)⁻¹ * (goodCard ops nonZero : ℝ≥0∞)⁻¹) c) :=
        fun c => by simp [Set.indicator_apply]
      simp_rw [hind]
      have hl := lintegral_countable' (μ := (Measure.count : Measure Digest32))
        (f := {c : Digest32 | goodDigest ops nonZero c = true}.indicator
          (fun _ => ((2 ^ 256 : Nat) : ℝ≥0∞)⁻¹ * (goodCard ops nonZero : ℝ≥0∞)⁻¹))
      simp only [Measure.count_apply MeasurableSet.of_discrete, Set.encard_singleton,
        ENat.toENNReal_one, mul_one] at hl
      rw [← hl, lintegral_indicator MeasurableSet.of_discrete, setLIntegral_const,
        Measure.count_apply MeasurableSet.of_discrete, henc, ENat.toENNReal_coe, mul_comm]
    rw [hcount]
    have hpos : (goodCard ops nonZero : ℝ≥0∞) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.ne_of_gt (goodCard_pos ops nonZero))
    have htop : (goodCard ops nonZero : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top _
    rw [mul_left_comm, ENNReal.mul_inv_cancel hpos htop, mul_one]
  · rw [tsum_eq_single d]
    · simp [hgd]
    · intro c hne
      simp [hgd, hne]

private theorem prob_not_goodDigest_le {F : Type} [FieldModel F]
    (ops : CanonicalSqueezeOps F) (nonZero : Bool) :
    (let : MeasurableSpace Digest32 := ⊤;
      𝒟[$ᵗ Digest32] {d : Digest32 | !goodDigest ops nonZero d} ≤ (1 / 2 : ℝ≥0∞)) := by
  dsimp only
  let : MeasurableSpace Digest32 := ⊤
  rw [evalDist_uniformSample_apply, nat_card_digest32]
  have hcomp : {d : Digest32 | !goodDigest ops nonZero d} =
      {d : Digest32 | goodDigest ops nonZero d = true}ᶜ := by
    ext d; simp
  have hsum : {d : Digest32 | goodDigest ops nonZero d = true}.encard +
      {d : Digest32 | !goodDigest ops nonZero d}.encard = ((2 ^ 256 : Nat) : ℕ∞) := by
    rw [hcomp, Set.encard_add_encard_compl, ENat.card_eq_coe_natCard, nat_card_digest32]
  rw [goodDigest_set_encard] at hsum
  have hge := goodCard_ge_two_pow_255 ops nonZero
  have hle : {d : Digest32 | !goodDigest ops nonZero d}.encard ≤ ((2 ^ 255 : Nat) : ℕ∞) := by
    have hle' : ((2 ^ 255 : Nat) : ℕ∞) + {d : Digest32 | !goodDigest ops nonZero d}.encard ≤
        ((2 ^ 256 : Nat) : ℕ∞) := by
      calc ((2 ^ 255 : Nat) : ℕ∞) + {d : Digest32 | !goodDigest ops nonZero d}.encard
          ≤ (goodCard ops nonZero : ℕ∞) + {d : Digest32 | !goodDigest ops nonZero d}.encard :=
            add_le_add (Nat.cast_le.mpr hge) le_rfl
        _ = ((2 ^ 256 : Nat) : ℕ∞) := hsum
    have hfinB : {d : Digest32 | !goodDigest ops nonZero d}.Finite := Set.toFinite _
    rw [← hfinB.cast_ncard_eq] at hle' ⊢
    norm_cast at hle' ⊢
    omega
  calc ({d : Digest32 | !goodDigest ops nonZero d}.encard : ℝ≥0∞) * ((2 ^ 256 : Nat) : ℝ≥0∞)⁻¹
      ≤ ((2 ^ 255 : Nat) : ℝ≥0∞) * ((2 ^ 256 : Nat) : ℝ≥0∞)⁻¹ := by
        gcongr
        simpa using ENat.toENNReal_le.mpr hle
    _ = (1 / 2 : ℝ≥0∞) := by
        rw [show ((2 ^ 256 : Nat) : ℝ≥0∞) = ((2 ^ 255 : Nat) : ℝ≥0∞) * 2 by norm_num,
          ENNReal.mul_inv (Or.inl (by norm_num)) (Or.inl (by norm_num)),
          ← mul_assoc, ENNReal.mul_inv_cancel (by norm_num) (by norm_num), one_mul, one_div]

private theorem uint64_ofNat_add (a b : Nat) :
    UInt64.ofNat a + UInt64.ofNat b = UInt64.ofNat (a + b) := by
  apply UInt64.eq_of_toBitVec_eq
  apply BitVec.eq_of_toNat_eq
  simp [UInt64.ofNat, Nat.add_mod]

private theorem uint64_add_ofNat (c : UInt64) (a b : Nat) :
    c + UInt64.ofNat a + UInt64.ofNat b = c + UInt64.ofNat (a + b) := by
  apply UInt64.eq_of_toBitVec_eq
  apply BitVec.eq_of_toNat_eq
  simp [UInt64.ofNat, Nat.add_mod_mod, Nat.mod_add_mod, Nat.add_assoc]

private theorem uint64_add_one_add_ofNat (c : UInt64) (a : Nat) :
    (c + 1) + UInt64.ofNat a = c + UInt64.ofNat (1 + a) := by
  apply UInt64.eq_of_toBitVec_eq
  apply BitVec.eq_of_toNat_eq
  simp [UInt64.ofNat, Nat.add_mod_mod, Nat.mod_add_mod, Nat.add_assoc]

private theorem uint64_ofNat_zero : UInt64.ofNat 0 = 0 := rfl
private theorem uint64_ofNat_one : UInt64.ofNat 1 = 1 := rfl

private theorem sha256_query_run_of_none {q : Sha256ROSpec.Domain}
    {cache : Sha256ROSpec.QueryCache} (hq : cache q = none) :
    (simulateQ Sha256ROSpec.randomOracle (Sha256ROSpec.query q)).run cache =
      ($ᵗ Digest32) >>= fun d => pure (d, cache.cacheQuery q d) := by
  rw [simulateQ_query]
  simp [hq, map_eq_bind_pure_comp, bind_assoc]

private theorem romSampleFromBase_succ {F : Type}
    (modLimbs : Limbs4) (ofCanonical : Limbs4 → F) (fallback : F)
    (nonZero : Bool) (domainTag : String) (seed : Digest32) (ctr : UInt64) (rem : Nat) :
    romSampleFromBase modLimbs ofCanonical fallback nonZero domainTag seed ctr (rem + 1) =
      (do
        let d ← Sha256ROSpec.query (encodeExpandQueryBytes domainTag seed ctr)
        let l := bytesTo255BitLimbs4 d.toByteArray
        if Limbs4.lt l modLimbs && (!nonZero || !limbs4IsZero l) then
          pure (ofCanonical l, ctr + 1)
        else
          romSampleFromBase modLimbs ofCanonical fallback nonZero domainTag seed (ctr + 1) rem) := rfl

private theorem programSampleFromBase_succ {F : Type}
    (modLimbs : Limbs4) (toLimbs : F → Limbs4) (nonZero : Bool)
    (domainTag : String) (seed : Digest32) (ctr : UInt64) (target : F) (rem : Nat) :
    programSampleFromBase modLimbs toLimbs nonZero domainTag seed ctr target (rem + 1) =
      (do
        let cand ← StateT.lift ($ᵗ Digest32)
        let l := bytesTo255BitLimbs4 cand.toByteArray
        let qKey := encodeExpandQueryBytes domainTag seed ctr
        if Limbs4.lt l modLimbs && (!nonZero || !limbs4IsZero l) then
          let topBit ← StateT.lift ($ᵗ Bool)
          let progD := encodeLimbs4WithTopBit (toLimbs target) topBit
          modify fun cache => cache.cacheQuery qKey progD
          pure (ctr + 1)
        else
          modify fun cache => cache.cacheQuery qKey cand
          programSampleFromBase modLimbs toLimbs nonZero domainTag seed (ctr + 1) target rem) := rfl

private theorem programSampleFromBase_succ_run {F : Type}
    (modLimbs : Limbs4) (toLimbs : F → Limbs4) (nonZero : Bool)
    (domainTag : String) (seed : Digest32) (ctr : UInt64) (target : F)
    (rem : Nat) (cache : Sha256ROSpec.QueryCache) :
    (programSampleFromBase modLimbs toLimbs nonZero domainTag seed ctr target (rem + 1)).run cache =
      (do
        let cand ← $ᵗ Digest32
        if Limbs4.lt (bytesTo255BitLimbs4 cand.toByteArray) modLimbs &&
            (!nonZero || !limbs4IsZero (bytesTo255BitLimbs4 cand.toByteArray)) then
          let topBit ← $ᵗ Bool
          let progD := encodeLimbs4WithTopBit (toLimbs target) topBit
          pure (ctr + 1, cache.cacheQuery (encodeExpandQueryBytes domainTag seed ctr) progD)
        else
          (programSampleFromBase modLimbs toLimbs nonZero domainTag seed (ctr + 1) target rem).run
            (cache.cacheQuery (encodeExpandQueryBytes domainTag seed ctr) cand)) := by
  rw [programSampleFromBase_succ, StateT.run_bind, StateT.run_lift]
  simp only [bind_assoc, pure_bind]
  congr 1; funext cand
  by_cases hacc : (Limbs4.lt (bytesTo255BitLimbs4 cand.toByteArray) modLimbs &&
      (!nonZero || !limbs4IsZero (bytesTo255BitLimbs4 cand.toByteArray))) = true
  · simp [hacc, StateT.run_bind, StateT.run_lift, StateT.run_modify, StateT.run_pure,
      map_eq_bind_pure_comp, bind_assoc, pure_bind]
  · simp [hacc, StateT.run_bind, StateT.run_modify]

private theorem romSampleArrayFromBase_succ {F : Type}
    (modLimbs : Limbs4) (ofCanonical : Limbs4 → F) (fallback : F)
    (domainTag : String) (seed : Digest32) (initCtr : UInt64) (m : Nat) :
    romSampleArrayFromBase modLimbs ofCanonical fallback domainTag seed initCtr (m + 1) =
      (do
        let (xs, ctr) ← romSampleArrayFromBase modLimbs ofCanonical fallback domainTag seed initCtr m
        let (x, nextCtr) ← romSampleFromBase modLimbs ofCanonical fallback false
          domainTag seed ctr transcriptSqueezeMaxAttempts
        pure (xs.push x, nextCtr)) := rfl

private theorem uint64_add_ofNat_zero (c : UInt64) : c + UInt64.ofNat 0 = c := by
  apply UInt64.eq_of_toBitVec_eq
  apply BitVec.eq_of_toNat_eq
  simp [UInt64.ofNat]

private theorem realSampleFromBase_support {F : Type} [FieldModel F]
    (ops : CanonicalSqueezeOps F) (nonZero : Bool) (domainTag : String) (seed : Digest32)
    (ctr : UInt64) (rem : Nat) (hrem : rem < UInt64.size)
    (cache : Sha256ROSpec.QueryCache)
    (hfresh : ∀ j < rem, cache (encodeExpandQueryBytes domainTag seed (ctr + UInt64.ofNat j)) = none)
    {res : (F × UInt64) × Sha256ROSpec.QueryCache}
    (hmem : res ∈ support (realSampleFromBase ops nonZero domainTag seed ctr rem cache)) :
    ∃ k ≤ rem, res.1.2 = ctr + UInt64.ofNat k ∧
      ∀ q, res.2 q ≠ cache q →
        ∃ j < k, q = encodeExpandQueryBytes domainTag seed (ctr + UInt64.ofNat j) := by
  induction rem generalizing ctr cache res with
  | zero =>
    simp only [realSampleFromBase, romSampleFromBase, simulateQ_pure, StateT.run_pure,
      support_pure, Set.mem_singleton_iff] at hmem
    subst hmem
    exact ⟨0, le_rfl, (uint64_add_ofNat_zero ctr).symm, fun q hq => by contradiction⟩
  | succ rem ih =>
    have hq0 := hfresh 0 (Nat.zero_lt_succ rem)
    rw [uint64_add_ofNat_zero] at hq0
    unfold realSampleFromBase at hmem
    rw [romSampleFromBase_succ, simulateQ_bind, StateT.run_bind,
      sha256_query_run_of_none hq0, bind_assoc] at hmem
    simp only [pure_bind] at hmem
    rcases MonadAttach.mem_support_bind.mp hmem with ⟨d, _, hd⟩
    split_ifs at hd with hacc
    · simp only [simulateQ_pure, StateT.run_pure, support_pure, Set.mem_singleton_iff] at hd
      subst hd
      refine ⟨1, Nat.succ_le_succ (Nat.zero_le _), rfl, fun q hq => ?_⟩
      by_cases hqd : q = encodeExpandQueryBytes domainTag seed ctr
      · exact ⟨0, Nat.zero_lt_succ 0, by rw [uint64_add_ofNat_zero]; exact hqd⟩
      · exfalso; apply hq
        exact QueryCache.cacheQuery_of_ne _ _ hqd
    · have hfresh' : ∀ j < rem,
          (cache.cacheQuery (encodeExpandQueryBytes domainTag seed ctr) d)
            (encodeExpandQueryBytes domainTag seed ((ctr + 1) + UInt64.ofNat j)) = none := by
        intro j hj
        have hne : (ctr + 1) + UInt64.ofNat j ≠ ctr := by
          rw [uint64_add_one_add_ofNat]
          have h0 := uint64_add_ofNat_zero ctr
          intro heq
          exact uint64_add_nat_ne (ctr := ctr) (j := 1 + j) (k := 0)
            (by omega) (by decide) (by omega) (heq.trans h0.symm)
        have hqne : encodeExpandQueryBytes domainTag seed ((ctr + 1) + UInt64.ofNat j) ≠
            encodeExpandQueryBytes domainTag seed ctr := fun h =>
          hne (encodeExpandQueryBytes_inj_seed h).2
        rw [QueryCache.cacheQuery_of_ne _ _ hqne, uint64_add_one_add_ofNat]
        exact hfresh (1 + j) (by omega)
      obtain ⟨k, hk, hctr, hch⟩ := ih (ctr + 1) (by omega) _ hfresh' hd
      refine ⟨k + 1, Nat.succ_le_succ hk, ?_, fun q hq => ?_⟩
      · rw [hctr, uint64_add_one_add_ofNat, Nat.add_comm 1 k]
      · by_cases hqd : q = encodeExpandQueryBytes domainTag seed ctr
        · exact ⟨0, Nat.zero_lt_succ k, by rw [uint64_add_ofNat_zero]; exact hqd⟩
        · have hne' : res.2 q ≠ (cache.cacheQuery (encodeExpandQueryBytes domainTag seed ctr) d) q := by
            rwa [QueryCache.cacheQuery_of_ne _ _ hqd]
          obtain ⟨j, hj, hqj⟩ := hch q hne'
          refine ⟨j + 1, Nat.succ_lt_succ hj, ?_⟩
          rw [hqj, uint64_add_one_add_ofNat, Nat.add_comm 1 j]

private theorem programSampleFromBase_support {F : Type}
    (modLimbs : Limbs4) (toLimbs : F → Limbs4) (nonZero : Bool)
    (domainTag : String) (seed : Digest32) (ctr : UInt64) (target : F)
    (rem : Nat) (hrem : rem < UInt64.size) (cache : Sha256ROSpec.QueryCache)
    {res : UInt64 × Sha256ROSpec.QueryCache}
    (hmem : res ∈ support ((programSampleFromBase modLimbs toLimbs nonZero
      domainTag seed ctr target rem).run cache)) :
    ∃ k ≤ rem, res.1 = ctr + UInt64.ofNat k ∧
      ∀ q, res.2 q ≠ cache q →
        ∃ j < k, q = encodeExpandQueryBytes domainTag seed (ctr + UInt64.ofNat j) := by
  induction rem generalizing ctr cache res with
  | zero =>
    simp only [programSampleFromBase, StateT.run_pure, support_pure, Set.mem_singleton_iff] at hmem
    subst hmem
    exact ⟨0, le_rfl, (uint64_add_ofNat_zero ctr).symm, fun q hq => by contradiction⟩
  | succ rem ih =>
    rw [programSampleFromBase_succ_run] at hmem
    rcases MonadAttach.mem_support_bind.mp hmem with ⟨cand, _, hc⟩
    split_ifs at hc with hacc
    · rcases MonadAttach.mem_support_bind.mp hc with ⟨tb, _, htb⟩
      rw [support_pure, Set.mem_singleton_iff] at htb
      subst htb
      refine ⟨1, Nat.succ_le_succ (Nat.zero_le _), rfl, fun q hq => ?_⟩
      by_cases hqd : q = encodeExpandQueryBytes domainTag seed ctr
      · exact ⟨0, Nat.zero_lt_succ 0, by rw [uint64_add_ofNat_zero]; exact hqd⟩
      · exfalso; apply hq; exact QueryCache.cacheQuery_of_ne _ _ hqd
    · obtain ⟨k, hk, hctr, hch⟩ := ih (ctr + 1) (by omega) _ hc
      refine ⟨k + 1, Nat.succ_le_succ hk, ?_, fun q hq => ?_⟩
      · rw [hctr, uint64_add_one_add_ofNat, Nat.add_comm 1 k]
      · by_cases hqd : q = encodeExpandQueryBytes domainTag seed ctr
        · exact ⟨0, Nat.zero_lt_succ k, by rw [uint64_add_ofNat_zero]; exact hqd⟩
        · have hne' : res.2 q ≠ (cache.cacheQuery (encodeExpandQueryBytes domainTag seed ctr) cand) q := by
            rwa [QueryCache.cacheQuery_of_ne _ _ hqd]
          obtain ⟨j, hj, hqj⟩ := hch q hne'
          refine ⟨j + 1, Nat.succ_lt_succ hj, ?_⟩
          rw [hqj, uint64_add_one_add_ofNat, Nat.add_comm 1 j]

private theorem realSampleFromBase_approx {F : Type} [FieldModel F]
    [SampleableType F] [SampleableType Fˣ]
    (ops : CanonicalSqueezeOps F) (nonZero : Bool) (domainTag : String) (seed : Digest32)
    (ctr : UInt64) (rem : Nat) (hrem : rem < UInt64.size)
    (cache : Sha256ROSpec.QueryCache)
    (hfresh : ∀ j < rem, cache (encodeExpandQueryBytes domainTag seed (ctr + UInt64.ofNat j)) = none) :
    discreteETVDist
      (realSampleFromBase ops nonZero domainTag seed ctr rem cache)
      (progSampleWithIdeal ops nonZero domainTag seed ctr rem cache) ≤ (1 / 2 : ℝ≥0∞) ^ rem := by
  induction rem generalizing ctr cache with
  | zero =>
    rw [pow_zero]
    exact discreteETVDist_le_one _ _
  | succ rem ih =>
    have hq0 := hfresh 0 (Nat.zero_lt_succ rem)
    rw [uint64_add_ofNat_zero] at hq0
    let fReal : Digest32 → ProbComp ((F × UInt64) × Sha256ROSpec.QueryCache) := fun c =>
      if goodDigest ops nonZero c then do
        let target ← idealChallenge F nonZero
        let tb ← $ᵗ Bool
        let progD := encodeLimbs4WithTopBit (ops.toLimbs target) tb
        pure ((target, ctr + 1), cache.cacheQuery (encodeExpandQueryBytes domainTag seed ctr) progD)
      else
        realSampleFromBase ops nonZero domainTag seed (ctr + 1) rem
          (cache.cacheQuery (encodeExpandQueryBytes domainTag seed ctr) c)
    let fProg : Digest32 → ProbComp ((F × UInt64) × Sha256ROSpec.QueryCache) := fun c =>
      if goodDigest ops nonZero c then do
        let target ← idealChallenge F nonZero
        let tb ← $ᵗ Bool
        let progD := encodeLimbs4WithTopBit (ops.toLimbs target) tb
        pure ((target, ctr + 1), cache.cacheQuery (encodeExpandQueryBytes domainTag seed ctr) progD)
      else
        progSampleWithIdeal ops nonZero domainTag seed (ctr + 1) rem
          (cache.cacheQuery (encodeExpandQueryBytes domainTag seed ctr) c)
    have hreal :
        realSampleFromBase ops nonZero domainTag seed ctr (rem + 1) cache =ᵈ
          (($ᵗ Digest32) >>= fReal) := by
      have h1 :
          realSampleFromBase ops nonZero domainTag seed ctr (rem + 1) cache =
            (do
              let d ← $ᵗ Digest32
              let l := bytesTo255BitLimbs4 d.toByteArray
              let cache' := cache.cacheQuery (encodeExpandQueryBytes domainTag seed ctr) d
              if Limbs4.lt l ops.modLimbs && (!nonZero || !limbs4IsZero l) then
                pure ((ops.ofCanonical l, ctr + 1), cache')
              else
                realSampleFromBase ops nonZero domainTag seed (ctr + 1) rem cache') := by
        unfold realSampleFromBase
        rw [romSampleFromBase_succ, simulateQ_bind, StateT.run_bind,
          sha256_query_run_of_none hq0, bind_assoc]
        simp only [pure_bind]
        congr 1; funext d
        split_ifs with hacc
        · simp [simulateQ_pure, StateT.run_pure]
        · rfl
      rw [h1]
      refine ((resampleIfGood_evalDistEq ops nonZero).symm.bind_left _).trans ?_
      unfold resampleIfGood sampleGoodDigest
      rw [bind_assoc]
      refine EvalDistEq.bind_right _ fun c => ?_
      dsimp only [fReal]
      split_ifs with hgc
      · simp only [bind_assoc, pure_bind]
        refine EvalDistEq.bind_congr_of_support _ fun t ht => ?_
        refine EvalDistEq.bind_right _ fun tb => ?_
        have hnz : nonZero = true → t ≠ 0 := fun h => idealChallenge_ne_zero_of_mem_support ht h
        obtain ⟨hgd, hval⟩ := goodDigest_encode ops nonZero t hnz tb
        have hgd' : (Limbs4.lt (bytesTo255BitLimbs4
            (encodeLimbs4WithTopBit (ops.toLimbs t) tb).toByteArray) ops.modLimbs &&
            (!nonZero || !limbs4IsZero (bytesTo255BitLimbs4
              (encodeLimbs4WithTopBit (ops.toLimbs t) tb).toByteArray))) = true := hgd
        simp only [hgd', ↓reduceIte, hval]
        exact EvalDistEq.refl _
      · simp only [pure_bind]
        have hg' : ¬(Limbs4.lt (bytesTo255BitLimbs4 c.toByteArray) ops.modLimbs &&
            (!nonZero || !limbs4IsZero (bytesTo255BitLimbs4 c.toByteArray))) = true := hgc
        simp only [hg', Bool.false_eq_true, ↓reduceIte]
        exact EvalDistEq.refl _
    have hprog :
        progSampleWithIdeal ops nonZero domainTag seed ctr (rem + 1) cache =ᵈ
          (($ᵗ Digest32) >>= fProg) := by
      unfold progSampleWithIdeal
      conv_lhs =>
        arg 2; ext target
        rw [show programSampleFromBase ops.modLimbs ops.toLimbs nonZero domainTag seed ctr target
            (rem + 1) cache =
          (programSampleFromBase ops.modLimbs ops.toLimbs nonZero domainTag seed ctr target
            (rem + 1)).run cache from rfl,
          programSampleFromBase_succ_run]
      simp only [bind_assoc]
      refine (EvalDistEq.bind_bind_swap (idealChallenge F nonZero) ($ᵗ Digest32) _).trans ?_
      refine EvalDistEq.bind_right _ fun c => ?_
      dsimp only [fProg]
      have hg : ∀ x : Digest32, (Limbs4.lt (bytesTo255BitLimbs4 x.toByteArray) ops.modLimbs &&
          (!nonZero || !limbs4IsZero (bytesTo255BitLimbs4 x.toByteArray))) =
          goodDigest ops nonZero x := fun _ => rfl
      by_cases hgc : goodDigest ops nonZero c = true
      · simp only [hg, hgc, ↓reduceIte]
        exact EvalDistEq.refl _
      · simp only [hg, hgc, Bool.false_eq_true, ↓reduceIte]
        exact EvalDistEq.refl _
    have htri : discreteETVDist
        (realSampleFromBase ops nonZero domainTag seed ctr (rem + 1) cache)
        (progSampleWithIdeal ops nonZero domainTag seed ctr (rem + 1) cache) ≤
        discreteETVDist (($ᵗ Digest32) >>= fReal) (($ᵗ Digest32) >>= fProg) := by
      have htri1 := discreteETVDist_triangle
        (realSampleFromBase ops nonZero domainTag seed ctr (rem + 1) cache)
        (($ᵗ Digest32) >>= fReal)
        (progSampleWithIdeal ops nonZero domainTag seed ctr (rem + 1) cache)
      have htri2 := discreteETVDist_triangle
        (($ᵗ Digest32) >>= fReal)
        (($ᵗ Digest32) >>= fProg)
        (progSampleWithIdeal ops nonZero domainTag seed ctr (rem + 1) cache)
      have hz1 := discreteETVDist_eq_zero_of_evalDistEq hreal
      have hz2 := discreteETVDist_eq_zero_of_evalDistEq hprog.symm
      rw [hz1, zero_add] at htri1
      rw [hz2, add_zero] at htri2
      exact htri1.trans htri2
    have hlint : discreteETVDist (($ᵗ Digest32) >>= fReal) (($ᵗ Digest32) >>= fProg) ≤
        (let : MeasurableSpace Digest32 := ⊤;
          ∫⁻ c, (if goodDigest ops nonZero c then 0 else (1 / 2 : ℝ≥0∞) ^ rem) ∂𝒟[$ᵗ Digest32]) := by
      refine discreteETVDist_bind_bind_le_lintegral ($ᵗ Digest32) fReal fProg _ fun c _ => ?_
      dsimp only [fReal, fProg]
      split_ifs with hgc
      · exact (discreteETVDist_self _).le
      · refine ih (ctr + 1) (by omega) _ fun j hj => ?_
        have hne : (ctr + 1) + UInt64.ofNat j ≠ ctr := by
          rw [uint64_add_one_add_ofNat]
          have h0 := uint64_add_ofNat_zero ctr
          intro heq
          exact uint64_add_nat_ne (ctr := ctr) (j := 1 + j) (k := 0)
            (by omega) (by decide) (by omega) (heq.trans h0.symm)
        have hqne : encodeExpandQueryBytes domainTag seed ((ctr + 1) + UInt64.ofNat j) ≠
            encodeExpandQueryBytes domainTag seed ctr := fun h =>
          hne (encodeExpandQueryBytes_inj_seed h).2
        rw [QueryCache.cacheQuery_of_ne _ _ hqne, uint64_add_one_add_ofNat]
        exact hfresh (1 + j) (by omega)
    have htail :
        (let : MeasurableSpace Digest32 := ⊤;
          ∫⁻ c, (if goodDigest ops nonZero c then 0 else (1 / 2 : ℝ≥0∞) ^ rem) ∂𝒟[$ᵗ Digest32]) ≤
          (1 / 2 : ℝ≥0∞) ^ (rem + 1) := by
      dsimp only
      let : MeasurableSpace Digest32 := ⊤
      have hfn : ∀ c : Digest32,
          (if goodDigest ops nonZero c = true then (0 : ℝ≥0∞) else (1 / 2 : ℝ≥0∞) ^ rem) =
            {d : Digest32 | !goodDigest ops nonZero d}.indicator (fun _ => (1 / 2 : ℝ≥0∞) ^ rem) c :=
        fun c => by cases hgc : goodDigest ops nonZero c <;> simp [hgc]
      simp_rw [hfn]
      rw [lintegral_indicator MeasurableSet.of_discrete, setLIntegral_const]
      calc ((1 / 2 : ℝ≥0∞) ^ rem) * 𝒟[$ᵗ Digest32] {d : Digest32 | !goodDigest ops nonZero d}
          ≤ ((1 / 2 : ℝ≥0∞) ^ rem) * (1 / 2 : ℝ≥0∞) := by
            gcongr
            exact prob_not_goodDigest_le ops nonZero
        _ = (1 / 2 : ℝ≥0∞) ^ (rem + 1) := (pow_succ _ _).symm
    exact htri.trans (hlint.trans htail)

private theorem vector_zero_evalDistEq (α : Type) [SampleableType α] :
    SampleableType.vector α 0 =ᵈ (pure #v[] : ProbComp (Vector α 0)) := by
  let : MeasurableSpace (Vector α 0) := ⊤
  let : Fintype (Vector α 0) := Fintype.ofFinite _
  refine EvalDistEq.of_evalDist_eq (Measure.ext_of_singleton fun v => ?_)
  have hv : v = #v[] := by ext i; omega
  subst hv
  rw [SampleableType.evalDist_vector, evalDist_pure, Measure.dirac_apply' _ MeasurableSet.of_discrete,
    uniformOn_univ_apply_singleton, Fintype.card_eq_nat_card, Nat.card_arrayVector]
  simp

private theorem vector_succ_evalDistEq (α : Type) [SampleableType α] (m : Nat) :
    SampleableType.vector α (m + 1) =ᵈ Vector.push <$> SampleableType.vector α m <*> ($ᵗ α) := by
  let : MeasurableSpace (Vector α (m + 1)) := ⊤
  let : MeasurableSpace (Vector α m) := ⊤
  let : MeasurableSpace α := ⊤
  refine EvalDistEq.of_evalDist_eq ?_
  rw [SampleableType.evalDist_vector]
  exact (evalDist_seq_map_eq_uniformOn (SampleableType.vector α m) ($ᵗ α) Vector.push
    (SampleableType.evalDist_vector α m) SampleableType.evalDist_uniformSample
    Measurable.of_discrete
    ⟨fun x y h => Prod.ext (Vector.push_eq_push.mp h).2 (Vector.push_eq_push.mp h).1,
      fun x => ⟨(x.pop, x.back), Vector.push_pop_back x⟩⟩).symm

private theorem list_foldlM_programSampleFromBase_support {F : Type}
    (modLimbs : Limbs4) (toLimbs : F → Limbs4)
    (domainTag : String) (seed : Digest32)
    (targets : List F) (initCtr : UInt64)
    (hn : targets.length * transcriptSqueezeMaxAttempts < UInt64.size)
    (cache : Sha256ROSpec.QueryCache)
    {res : UInt64 × Sha256ROSpec.QueryCache}
    (hmem : res ∈ support ((targets.foldlM (fun ctr t =>
      programSampleFromBase modLimbs toLimbs false domainTag seed ctr t
        transcriptSqueezeMaxAttempts) initCtr).run cache)) :
    ∃ k ≤ targets.length * transcriptSqueezeMaxAttempts, res.1 = initCtr + UInt64.ofNat k ∧
      ∀ q, res.2 q ≠ cache q →
        ∃ j < k, q = encodeExpandQueryBytes domainTag seed (initCtr + UInt64.ofNat j) := by
  have hmax : transcriptSqueezeMaxAttempts = 1024 := rfl
  rw [hmax] at hn ⊢
  induction targets generalizing initCtr cache res with
  | nil =>
    simp only [List.foldlM_nil, StateT.run_pure, support_pure, Set.mem_singleton_iff] at hmem
    subst hmem
    exact ⟨0, Nat.zero_le _, (uint64_add_ofNat_zero initCtr).symm,
      fun q hq => False.elim (hq rfl)⟩
  | cons t ts ih =>
    simp only [List.foldlM_cons, StateT.run_bind] at hmem
    rcases MonadAttach.mem_support_bind.mp hmem with ⟨⟨ctr1, cache1⟩, h1, h2⟩
    have hlen : (t :: ts).length * 1024 = 1024 + ts.length * 1024 := by
      simp [Nat.succ_mul, Nat.add_comm]
    obtain ⟨k1, hk1, hctr1, hch1⟩ := programSampleFromBase_support modLimbs toLimbs false
      domainTag seed initCtr t transcriptSqueezeMaxAttempts (by decide) cache h1
    dsimp only at hctr1 hch1
    rw [hmax] at hk1
    have hts : ts.length * 1024 < UInt64.size :=
      Nat.lt_of_le_of_lt (Nat.mul_le_mul_right 1024 (by simp)) hn
    obtain ⟨k2, hk2, hctr2, hch2⟩ := ih ctr1 hts cache1 h2
    refine ⟨k1 + k2, ?_, ?_, fun q hq => ?_⟩
    · exact (Nat.add_le_add hk1 hk2).trans_eq hlen.symm
    · rw [hctr2, hctr1, uint64_add_ofNat]
    · by_cases hq1 : cache1 q = cache q
      · have hne2 : res.2 q ≠ cache1 q := by simpa [hq1] using hq
        obtain ⟨j, hj, hqj⟩ := hch2 q hne2
        refine ⟨k1 + j, by omega, ?_⟩
        rw [hqj, hctr1, uint64_add_ofNat]
      · obtain ⟨j, hj, hqj⟩ := hch1 q hq1
        exact ⟨j, by omega, hqj⟩

private theorem progSampleArrayWithIdeal_support {F : Type} [FieldModel F] [SampleableType F]
    (ops : CanonicalSqueezeOps F) (domainTag : String) (seed : Digest32)
    (initCtr : UInt64) (n : Nat) (hn : n * transcriptSqueezeMaxAttempts < UInt64.size)
    (cache : Sha256ROSpec.QueryCache)
    {res : (Array F × UInt64) × Sha256ROSpec.QueryCache}
    (hmem : res ∈ support (progSampleArrayWithIdeal ops domainTag seed initCtr n cache)) :
    res.1.1.size = n ∧
      ∃ k ≤ n * transcriptSqueezeMaxAttempts, res.1.2 = initCtr + UInt64.ofNat k ∧
        ∀ q, res.2 q ≠ cache q →
          ∃ j < k, q = encodeExpandQueryBytes domainTag seed (initCtr + UInt64.ofNat j) := by
  unfold progSampleArrayWithIdeal at hmem
  rcases MonadAttach.mem_support_bind.mp hmem with ⟨v, _, hv⟩
  rcases MonadAttach.mem_support_bind.mp hv with ⟨⟨nextCtr, cache'⟩, hrun, hpure⟩
  rw [support_pure, Set.mem_singleton_iff] at hpure
  subst hpure
  rw [← Array.foldlM_toList] at hrun
  have hlen : v.toArray.toList.length = n := by simp
  refine ⟨v.size_toArray, ?_⟩
  simpa [hlen] using list_foldlM_programSampleFromBase_support ops.modLimbs ops.toLimbs domainTag seed
    v.toArray.toList initCtr (by simpa [hlen] using hn) cache hrun

private theorem realSampleArrayFromBase_approx {F : Type} [FieldModel F]
    [SampleableType F] [SampleableType Fˣ]
    (ops : CanonicalSqueezeOps F) (domainTag : String) (seed : Digest32)
    (initCtr : UInt64) (n : Nat) (hn : n * transcriptSqueezeMaxAttempts < UInt64.size)
    (cache : Sha256ROSpec.QueryCache)
    (hfresh : ∀ j < n * transcriptSqueezeMaxAttempts,
      cache (encodeExpandQueryBytes domainTag seed (initCtr + UInt64.ofNat j)) = none) :
    discreteETVDist
      (realSampleArrayFromBase ops domainTag seed initCtr n cache)
      (progSampleArrayWithIdeal ops domainTag seed initCtr n cache) ≤
      (n : ℝ≥0∞) * squeezeTailBound := by
  have hu64 : UInt64.size = 2 ^ 64 := rfl
  have hmax : transcriptSqueezeMaxAttempts = 1024 := rfl
  induction n with
  | zero =>
    have hprog0 : progSampleArrayWithIdeal ops domainTag seed initCtr 0 cache =ᵈ
        (pure ((#[], initCtr), cache) : ProbComp _) := by
      unfold progSampleArrayWithIdeal
      refine ((vector_zero_evalDistEq F).bind_left _).trans ?_
      simp [Vector.toArray_empty, StateT.run_pure]
    unfold realSampleArrayFromBase romSampleArrayFromBase
    simp only [simulateQ_pure, StateT.run_pure, Nat.cast_zero, zero_mul]
    exact (discreteETVDist_eq_zero_of_evalDistEq hprog0.symm).le
  | succ n ih =>
    have hreal :
        realSampleArrayFromBase ops domainTag seed initCtr (n + 1) cache =
          (do
            let ((xs, ctr), cache') ← realSampleArrayFromBase ops domainTag seed initCtr n cache
            let ((x, nextCtr), cache'') ← realSampleFromBase ops false domainTag seed ctr
              transcriptSqueezeMaxAttempts cache'
            pure ((xs.push x, nextCtr), cache'')) := by
      unfold realSampleArrayFromBase realSampleFromBase
      rw [romSampleArrayFromBase_succ, simulateQ_bind, StateT.run_bind]
      refine bind_congr fun ⟨⟨xs, ctr⟩, cache'⟩ => ?_
      dsimp only
      simp only [simulateQ_bind, StateT.run_bind, simulateQ_pure, StateT.run_pure]
    have hprog :
        progSampleArrayWithIdeal ops domainTag seed initCtr (n + 1) cache =ᵈ
          (do
            let ((xs, ctr), cache') ← progSampleArrayWithIdeal ops domainTag seed initCtr n cache
            let ((x, nextCtr), cache'') ← progSampleWithIdeal ops false domainTag seed ctr
              transcriptSqueezeMaxAttempts cache'
            pure ((xs.push x, nextCtr), cache'')) := by
      unfold progSampleArrayWithIdeal
      refine ((vector_succ_evalDistEq F n).bind_left _).trans ?_
      simp only [seq_eq_bind_map, map_eq_bind_pure_comp, Function.comp_apply, bind_assoc, pure_bind,
        Vector.toArray_push, Array.foldlM_push, StateT.run_bind]
      refine EvalDistEq.bind_right _ fun v => ?_
      refine (EvalDistEq.bind_bind_swap ($ᵗ F) _ _).trans ?_
      refine EvalDistEq.bind_right _ fun ⟨ctr, cache'⟩ => ?_
      unfold progSampleWithIdeal idealChallenge
      simp only [Bool.false_eq_true, ↓reduceIte, bind_assoc, pure_bind]
      exact EvalDistEq.refl _
    have hn_prev : n * transcriptSqueezeMaxAttempts < UInt64.size :=
      Nat.lt_of_le_of_lt (Nat.mul_le_mul_right _ (Nat.le_succ n)) hn
    have hih := ih hn_prev
      (fun j hj => hfresh j (Nat.lt_of_lt_of_le hj (Nat.mul_le_mul_right _ (Nat.le_succ n))))
    have hcont : ∀ p ∈ support (progSampleArrayWithIdeal ops domainTag seed initCtr n cache),
        discreteETVDist
          (do
            let ((x, nextCtr), cache'') ← realSampleFromBase ops false domainTag seed p.1.2
              transcriptSqueezeMaxAttempts p.2
            pure ((p.1.1.push x, nextCtr), cache''))
          (do
            let ((x, nextCtr), cache'') ← progSampleWithIdeal ops false domainTag seed p.1.2
              transcriptSqueezeMaxAttempts p.2
            pure ((p.1.1.push x, nextCtr), cache'')) ≤ squeezeTailBound := by
      intro ⟨⟨xs, ctr⟩, cache'⟩ hmem
      obtain ⟨_, k, hk, hctr, hch⟩ := progSampleArrayWithIdeal_support ops domainTag seed initCtr n
        hn_prev cache hmem
      dsimp only at hctr hch
      have hfresh' : ∀ j < transcriptSqueezeMaxAttempts,
          cache' (encodeExpandQueryBytes domainTag seed (ctr + UInt64.ofNat j)) = none := by
        intro j hj
        have hn1 : (n + 1) * transcriptSqueezeMaxAttempts < UInt64.size := hn
        rw [hmax, Nat.succ_mul] at hn1
        have hk' : k ≤ n * 1024 := hk
        have hj' : j < 1024 := hj
        have hlt : k + j < (n + 1) * transcriptSqueezeMaxAttempts := by
          rw [hmax, Nat.succ_mul]
          omega
        have hce : cache' (encodeExpandQueryBytes domainTag seed (ctr + UInt64.ofNat j)) =
            cache (encodeExpandQueryBytes domainTag seed (ctr + UInt64.ofNat j)) := by
          by_contra hne
          obtain ⟨j0, hj0, hq⟩ := hch _ hne
          rw [hctr, uint64_add_ofNat] at hq
          have hne_ctr : initCtr + UInt64.ofNat (k + j) ≠ initCtr + UInt64.ofNat j0 :=
            uint64_add_nat_ne (by rw [hu64]; omega) (by rw [hu64]; omega) (by omega)
          exact hne_ctr (encodeExpandQueryBytes_inj_seed hq).2
        rw [hce, hctr, uint64_add_ofNat]
        exact hfresh (k + j) hlt
      let f : (F × UInt64) × Sha256ROSpec.QueryCache →
          (Array F × UInt64) × Sha256ROSpec.QueryCache := fun q => ((xs.push q.1.1, q.1.2), q.2)
      have hmap_real :
          (do
            let ((x, nextCtr), cache'') ← realSampleFromBase ops false domainTag seed ctr
              transcriptSqueezeMaxAttempts cache'
            pure ((xs.push x, nextCtr), cache'')) =
          f <$> realSampleFromBase ops false domainTag seed ctr
            transcriptSqueezeMaxAttempts cache' := by
        rw [map_eq_bind_pure_comp]
        refine bind_congr fun ⟨⟨x, nextCtr⟩, cache''⟩ => rfl
      have hmap_prog :
          (do
            let ((x, nextCtr), cache'') ← progSampleWithIdeal ops false domainTag seed ctr
              transcriptSqueezeMaxAttempts cache'
            pure ((xs.push x, nextCtr), cache'')) =
          f <$> progSampleWithIdeal ops false domainTag seed ctr
            transcriptSqueezeMaxAttempts cache' := by
        rw [map_eq_bind_pure_comp]
        refine bind_congr fun ⟨⟨x, nextCtr⟩, cache''⟩ => rfl
      dsimp only
      rw [hmap_real, hmap_prog]
      exact (discreteETVDist_map_le _ _ f).trans
        (realSampleFromBase_approx ops false domainTag seed ctr transcriptSqueezeMaxAttempts
          (by decide) cache' hfresh')
    calc discreteETVDist
          (realSampleArrayFromBase ops domainTag seed initCtr (n + 1) cache)
          (progSampleArrayWithIdeal ops domainTag seed initCtr (n + 1) cache)
        ≤ discreteETVDist (realSampleArrayFromBase ops domainTag seed initCtr (n + 1) cache)
            (do
              let ((xs, ctr), cache') ← progSampleArrayWithIdeal ops domainTag seed initCtr n cache
              let ((x, nextCtr), cache'') ← progSampleWithIdeal ops false domainTag seed ctr
                transcriptSqueezeMaxAttempts cache'
              pure ((xs.push x, nextCtr), cache'')) + 0 := by
          refine (discreteETVDist_triangle _ _ _).trans (add_le_add le_rfl ?_)
          exact (discreteETVDist_eq_zero_of_evalDistEq hprog.symm).le
      _ ≤ ((n : ℝ≥0∞) * squeezeTailBound + squeezeTailBound) + 0 := by
          gcongr
          rw [hreal]
          exact discreteETVDist_bind_congr_right _ _ _ _ ((n : ℝ≥0∞) * squeezeTailBound)
            squeezeTailBound hih hcont
      _ = ((n + 1 : Nat) : ℝ≥0∞) * squeezeTailBound := by
          simp [Nat.cast_add, add_mul]

end RejectionCoupling

/-! ## Step 3: Branch Transcript Programming & Challenge Reordering -/

section BranchProgramming

open MeasureTheory ProbabilityTheory

private theorem transcriptTagInit_ne_ratchet0 :
    transcriptTagInit ≠ transcriptRatchetDomainTag.toUTF8.data[0]! := by decide

private theorem transcriptTagInit_ne_expand0 :
    transcriptTagInit ≠ transcriptExpandDomainTag.toUTF8.data[0]! := by decide

private theorem byteArray_append_byte0 {a b : ByteArray} (ha : 0 < a.size) :
    (a ++ b).data[0]! = a.data[0]! := by
  have hda : 0 < a.data.size := ha
  have hdab : 0 < (a.data ++ b.data).size := by rw [Array.size_append]; omega
  rw [ByteArray.data_append, getElem!_pos _ 0 hdab, Array.getElem_append_left hda,
    ← getElem!_pos a.data 0 hda]

private theorem byteArray_extract_zero_append (a b : ByteArray) :
    (a ++ b).extract 0 a.size = a := by
  simpa using ByteArray.extract_append_eq_left (a := a) (b := b) rfl

private theorem byteArray_extract_zero_extract_le (q : ByteArray) {m n : Nat}
    (hmn : m ≤ n) : (q.extract 0 n).extract 0 m = q.extract 0 m := by
  apply ByteArray.ext
  apply Array.ext
  · simp only [ByteArray.data_extract, Array.size_extract]; omega
  · intro i hi1 hi2
    simp only [ByteArray.data_extract, Array.getElem_extract]
    congr 1; omega

private theorem byteArray_extract_zero_eq_of_le {q p b : ByteArray}
    (hpb : p.size ≤ b.size) (_hqsz : b.size ≤ q.size) (hq : q.extract 0 b.size = b) :
    q.extract 0 p.size = b.extract 0 p.size := by
  rw [← hq, byteArray_extract_zero_extract_le q hpb]

private theorem byteArray_prefix_append_right {p : ByteArray} {q b : ByteArray}
    (hsz : p.size ≤ q.size) (hq : q.extract 0 p.size = p) :
    (q ++ b).size ≥ p.size ∧ (q ++ b).extract 0 p.size = p := by
  refine ⟨by rw [ByteArray.size_append]; omega, ?_⟩
  exact (byteArray_extract_zero_eq_of_le hsz (by rw [ByteArray.size_append]; omega)
    (byteArray_extract_zero_append q b)).trans hq

private def extractSeed60 (q : ByteArray) : Digest32 :=
  Vector.ofFn fun i : Fin 32 => (q.extract 28 60).data[i.val]!

private theorem digest32_ofByteArray_extract {a b : ByteArray} (s : Digest32) (ha : a.size = 28) :
    extractSeed60 ((a ++ s.toByteArray) ++ b) = s := by
  unfold extractSeed60
  ext i hi
  simp only [Vector.getElem_ofFn]
  have hs : s.toByteArray.size = 32 := digest32_toByteArray_size s
  have ha' : a.data.size = 28 := ha
  have hs' : s.toByteArray.data.size = 32 := hs
  have h1 : i < ((a ++ s.toByteArray ++ b).data.extract 28 60).size := by
    rw [Array.size_extract, ByteArray.data_append, ByteArray.data_append,
      Array.size_append, Array.size_append, ha', hs']
    omega
  rw [ByteArray.data_extract, getElem!_pos _ i h1, Array.getElem_extract]
  simp_rw [ByteArray.data_append]
  rw [Array.getElem_append_left (by rw [Array.size_append, ha', hs']; omega),
    Array.getElem_append_right (by rw [ha']; omega)]
  have hidx : 28 + i - a.data.size = i := by omega
  simp_rw [hidx]
  rfl

private theorem extractSeed60_expand (s : Digest32) (ctr : UInt64) :
    extractSeed60 (encodeExpandQueryBytes transcriptExpandDomainTag s ctr) = s :=
  digest32_ofByteArray_extract s expand_tag_size

private theorem extractSeed60_ratchet (s : Digest32) (suffix : ByteArray) :
    extractSeed60 ((transcriptRatchetDomainTag.toUTF8 ++ s.toByteArray) ++ suffix) = s :=
  digest32_ofByteArray_extract s ratchet_tag_size

private def CanonicalSqueezeOps.withFallback {F : Type} [FieldModel F]
    (ops : CanonicalSqueezeOps F) (fb : F) : CanonicalSqueezeOps F :=
  { ops with fallback := fb }

private structure CanonicalTranscriptOps (F Comm : Type) [FieldModel F]
    (ops : CanonicalSqueezeOps F) (trOps : ROTranscriptOps F Comm) : Prop where
  absorbScalar_buf : ∀ tr l x, ∃ item, trOps.absorbScalar tr l x = tr.absorbItem item
  absorbScalarArray_buf : ∀ tr l xs, ∃ item, trOps.absorbScalarArray tr l xs = tr.absorbItem item
  absorbPoint_buf : ∀ tr l p, ∃ item, trOps.absorbPoint tr l p = tr.absorbItem item
  squeeze_eq : trOps.squeeze = ROTranscript.squeezeWith ops.modLimbs ops.ofCanonical ops.fallback false
  squeezeNonZero_eq : ∃ fb, trOps.squeezeNonZero = ROTranscript.squeezeWith ops.modLimbs ops.ofCanonical fb true
  squeezeArray_eq : trOps.squeezeArray = ROTranscript.squeezeArrayWith ops.modLimbs ops.ofCanonical ops.fallback

private theorem vestaCanonicalTranscriptOps :
    CanonicalTranscriptOps VestaFp BellaNova.Pallas.Affine
      vestaCanonicalSqueezeOps vestaROTranscriptOps where
  absorbScalar_buf _ l x := ⟨.vesta l x, rfl⟩
  absorbScalarArray_buf _ l xs := ⟨.vestaArray l xs, rfl⟩
  absorbPoint_buf _ l p := ⟨.pallasPoint l p, rfl⟩
  squeeze_eq := rfl
  squeezeNonZero_eq := ⟨VestaFp.one, rfl⟩
  squeezeArray_eq := rfl

private theorem pallasCanonicalTranscriptOps :
    CanonicalTranscriptOps PallasFp BellaNova.Vesta.Affine
      pallasCanonicalSqueezeOps pallasROTranscriptOps where
  absorbScalar_buf _ l x := ⟨.pallas l x, rfl⟩
  absorbScalarArray_buf _ l xs := ⟨.pallasArray l xs, rfl⟩
  absorbPoint_buf _ l p := ⟨.vestaPoint l p, rfl⟩
  squeeze_eq := rfl
  squeezeNonZero_eq := ⟨PallasFp.one, rfl⟩
  squeezeArray_eq := rfl

private def BadSeeds (baseCache : Sha256ROSpec.QueryCache) : Set Digest32 :=
  {s | ∃ q, baseCache q ≠ none ∧
    ((∃ ctr, q = encodeExpandQueryBytes transcriptExpandDomainTag s ctr) ∨
     (∃ suffix, q = (transcriptRatchetDomainTag.toUTF8 ++ s.toByteArray) ++ suffix))}

private theorem badSeeds_encard_le {baseCache : Sha256ROSpec.QueryCache} {Q₁ : Nat}
    (hQ₁ : {q : ByteArray | baseCache q ≠ none}.encard ≤ (Q₁ : ℕ∞)) :
    (BadSeeds baseCache).encard ≤ (Q₁ : ℕ∞) := by
  have hsub : BadSeeds baseCache ⊆ extractSeed60 '' {q : ByteArray | baseCache q ≠ none} := by
    intro s hs
    obtain ⟨q, hq, ⟨ctr, hqc⟩ | ⟨suffix, hqr⟩⟩ := hs
    · refine ⟨q, hq, ?_⟩
      rw [hqc, extractSeed60_expand]
    · refine ⟨q, hq, ?_⟩
      rw [hqr, extractSeed60_ratchet]
  exact (Set.encard_le_encard hsub).trans ((Set.encard_image_le _ _).trans hQ₁)

private structure ProgInv (baseCache : Sha256ROSpec.QueryCache)
    (initQs : Finset ByteArray) (usedSeeds ratchetedSeeds : Finset Digest32)
    (cache : Sha256ROSpec.QueryCache) : Prop where
  ratchet_sub : ratchetedSeeds ⊆ usedSeeds
  used_not_bad : ∀ s ∈ usedSeeds, s ∉ BadSeeds baseCache
  init_byte0 : ∀ q ∈ initQs, 0 < q.size ∧ q.data[0]! = transcriptTagInit
  diff_mem : ∀ q, cache q ≠ baseCache q →
    q ∈ initQs ∨
    (∃ s ∈ usedSeeds, ∃ ctr, q = encodeExpandQueryBytes transcriptExpandDomainTag s ctr) ∨
    (∃ s ∈ ratchetedSeeds, ∃ suffix, q = (transcriptRatchetDomainTag.toUTF8 ++ s.toByteArray) ++ suffix)

private theorem progInv_base (baseCache : Sha256ROSpec.QueryCache) :
    ProgInv baseCache ∅ ∅ ∅ baseCache where
  ratchet_sub := Finset.Subset.refl _
  used_not_bad _ h := absurd h (Finset.notMem_empty _)
  init_byte0 _ h := absurd h (Finset.notMem_empty _)
  diff_mem _ h := absurd rfl h

private inductive TrSafe (baseCache : Sha256ROSpec.QueryCache)
    (initQs : Finset ByteArray) (usedSeeds ratchetedSeeds : Finset Digest32)
    (tr : ROTranscript) : Prop
  | init : 0 < tr.buf.size → tr.buf.data[0]! = transcriptTagInit →
      (∀ q : ByteArray, q.size ≥ tr.buf.size → q.extract 0 tr.buf.size = tr.buf →
        baseCache q = none ∧ q ∉ initQs) →
      TrSafe baseCache initQs usedSeeds ratchetedSeeds tr
  | seed (s : Digest32) (rest : ByteArray) :
      s ∈ usedSeeds → s ∉ ratchetedSeeds →
      tr.buf = (transcriptRatchetDomainTag.toUTF8 ++ s.toByteArray) ++ rest →
      TrSafe baseCache initQs usedSeeds ratchetedSeeds tr

private theorem trSafe_absorbItem {baseCache : Sha256ROSpec.QueryCache}
    {initQs : Finset ByteArray} {usedSeeds ratchetedSeeds : Finset Digest32}
    {tr : ROTranscript} (hs : TrSafe baseCache initQs usedSeeds ratchetedSeeds tr)
    (item : TranscriptItem) :
    TrSafe baseCache initQs usedSeeds ratchetedSeeds (tr.absorbItem item) := by
  cases hs with
  | init hsz h0 hpref =>
    refine TrSafe.init (by simp [ROTranscript.absorbItem, ByteArray.size_append]; omega)
      (by rw [ROTranscript.absorbItem, byteArray_append_byte0 hsz]; exact h0) ?_
    intro q hqsz hqext
    have hq1 : q.size ≥ tr.buf.size := by
      simp [ROTranscript.absorbItem, ByteArray.size_append] at hqsz; omega
    have hle : tr.buf.size ≤ (tr.absorbItem item).buf.size := by
      simp [ROTranscript.absorbItem, ByteArray.size_append]
    have hq2 : q.extract 0 tr.buf.size = tr.buf := by
      rw [byteArray_extract_zero_eq_of_le hle hqsz hqext]
      exact byteArray_extract_zero_append tr.buf item.encodeBytes
    exact hpref q hq1 hq2
  | seed s rest hs hnr hbuf =>
    refine TrSafe.seed s (rest ++ item.encodeBytes) hs hnr ?_
    simp only [ROTranscript.absorbItem, hbuf, ByteArray.append_assoc]

private theorem ratchetQuery_eq_ratchet_ne_expand {tag1 tag2 : String} (ht1 : tag1.toUTF8.size = 28)
    (ht2 : tag2.toUTF8.size = 28) (hne : tag1.toUTF8 ≠ tag2.toUTF8)
    (s1 s2 : Digest32) (b1 b2 : ByteArray) :
    (tag1.toUTF8 ++ s1.toByteArray) ++ b1 ≠ (tag2.toUTF8 ++ s2.toByteArray) ++ b2 := by
  intro heq
  have heq' : tag1.toUTF8 ++ (s1.toByteArray ++ b1) = tag2.toUTF8 ++ (s2.toByteArray ++ b2) := by
    simpa [ByteArray.append_assoc] using heq
  have hpref : (tag1.toUTF8 ++ (s1.toByteArray ++ b1)).extract 0 28 =
      (tag2.toUTF8 ++ (s2.toByteArray ++ b2)).extract 0 28 := congrArg (fun x => x.extract 0 28) heq'
  have h1 : (tag1.toUTF8 ++ (s1.toByteArray ++ b1)).extract 0 28 = tag1.toUTF8 := by
    rw [← ht1, byteArray_extract_zero_append]
  have h2 : (tag2.toUTF8 ++ (s2.toByteArray ++ b2)).extract 0 28 = tag2.toUTF8 := by
    rw [← ht2, byteArray_extract_zero_append]
  exact hne (h1.symm.trans (hpref.trans h2))

private theorem ratchetQuery_seed_inj {s1 s2 : Digest32} {b1 b2 : ByteArray}
    (h : (transcriptRatchetDomainTag.toUTF8 ++ s1.toByteArray) ++ b1 =
      (transcriptRatchetDomainTag.toUTF8 ++ s2.toByteArray) ++ b2) : s1 = s2 := by
  have hs := congrArg extractSeed60 h
  rwa [extractSeed60_ratchet, extractSeed60_ratchet] at hs

private theorem ratchetQuery_byte0 (s : Digest32) (b : ByteArray) :
    ((transcriptRatchetDomainTag.toUTF8 ++ s.toByteArray) ++ b).data[0]! =
      transcriptRatchetDomainTag.toUTF8.data[0]! := by
  have h1 : 0 < transcriptRatchetDomainTag.toUTF8.size := by rw [ratchet_tag_size]; decide
  have h2 : 0 < (transcriptRatchetDomainTag.toUTF8 ++ s.toByteArray).size := by
    rw [ByteArray.size_append]; omega
  rw [byteArray_append_byte0 h2, byteArray_append_byte0 h1]

private theorem expandQuery_byte0 (s : Digest32) (ctr : UInt64) :
    (encodeExpandQueryBytes transcriptExpandDomainTag s ctr).data[0]! =
      transcriptExpandDomainTag.toUTF8.data[0]! := by
  unfold encodeExpandQueryBytes
  have h1 : 0 < transcriptExpandDomainTag.toUTF8.size := by rw [expand_tag_size]; decide
  have h2 : 0 < (transcriptExpandDomainTag.toUTF8 ++ s.toByteArray).size := by
    rw [ByteArray.size_append]; omega
  rw [byteArray_append_byte0 h2, byteArray_append_byte0 h1]

private theorem trSafe_ratchetQuery_none {baseCache : Sha256ROSpec.QueryCache}
    {initQs : Finset ByteArray} {usedSeeds ratchetedSeeds : Finset Digest32}
    {cache : Sha256ROSpec.QueryCache} {tr : ROTranscript}
    (hInv : ProgInv baseCache initQs usedSeeds ratchetedSeeds cache)
    (hSafe : TrSafe baseCache initQs usedSeeds ratchetedSeeds tr)
    (label : String) :
    cache (tr.buf ++ encodeFramedHeaderBytes transcriptTagRatchet label) = none := by
  let qR := tr.buf ++ encodeFramedHeaderBytes transcriptTagRatchet label
  cases hSafe with
  | init hsz h0 hpref =>
    have hpre := hpref qR (by simp [qR, ByteArray.size_append]) (byteArray_extract_zero_append _ _)
    by_contra hne
    have hdiff : cache qR ≠ baseCache qR := by rw [hpre.1]; exact hne
    rcases hInv.diff_mem qR hdiff with hqinit | ⟨s, _, ctr, hqexp⟩ | ⟨s, _, suf, hqrat⟩
    · exact hpre.2 hqinit
    · have hb0 : qR.data[0]! = transcriptTagInit := by
        rw [show qR = tr.buf ++ encodeFramedHeaderBytes transcriptTagRatchet label from rfl,
          byteArray_append_byte0 hsz]
        exact h0
      have hb1 : qR.data[0]! = transcriptExpandDomainTag.toUTF8.data[0]! := by
        rw [hqexp]; exact expandQuery_byte0 s ctr
      exact transcriptTagInit_ne_expand0 (hb0.symm.trans hb1)
    · have hb0 : qR.data[0]! = transcriptTagInit := by
        rw [show qR = tr.buf ++ encodeFramedHeaderBytes transcriptTagRatchet label from rfl,
          byteArray_append_byte0 hsz]
        exact h0
      have hb1 : qR.data[0]! = transcriptRatchetDomainTag.toUTF8.data[0]! := by
        rw [hqrat]; exact ratchetQuery_byte0 s suf
      exact transcriptTagInit_ne_ratchet0 (hb0.symm.trans hb1)
  | seed s rest hs hnr hbuf =>
    have hqR_eq : qR = (transcriptRatchetDomainTag.toUTF8 ++ s.toByteArray) ++
        (rest ++ encodeFramedHeaderBytes transcriptTagRatchet label) := by
      simp [qR, hbuf, ByteArray.append_assoc]
    have hbase : baseCache qR = none := by
      by_contra hne
      exact hInv.used_not_bad s hs ⟨qR, hne, Or.inr ⟨_, hqR_eq⟩⟩
    by_contra hne
    have hdiff : cache qR ≠ baseCache qR := by rw [hbase]; exact hne
    rcases hInv.diff_mem qR hdiff with hqinit | ⟨s', _, ctr, hqexp⟩ | ⟨s', hs'r, suf, hqrat⟩
    · have hb0 := (hInv.init_byte0 qR hqinit).2
      have hb1 : qR.data[0]! = transcriptRatchetDomainTag.toUTF8.data[0]! := by
        rw [hqR_eq]; exact ratchetQuery_byte0 s _
      exact transcriptTagInit_ne_ratchet0 (hb0.symm.trans hb1)
    · unfold encodeExpandQueryBytes at hqexp
      exact ratchetQuery_eq_ratchet_ne_expand ratchet_tag_size expand_tag_size ratchet_ne_expand
        s s' _ (encodeUInt64LE ctr) (hqR_eq.symm.trans hqexp)
    · have hseq : s = s' := ratchetQuery_seed_inj (hqR_eq.symm.trans hqrat)
      subst hseq; exact hnr hs'r

private theorem freshSeed_expand_none {baseCache : Sha256ROSpec.QueryCache}
    {initQs : Finset ByteArray} {usedSeeds ratchetedSeeds : Finset Digest32}
    {cache : Sha256ROSpec.QueryCache} {tr : ROTranscript}
    (hInv : ProgInv baseCache initQs usedSeeds ratchetedSeeds cache)
    (hSafe : TrSafe baseCache initQs usedSeeds ratchetedSeeds tr)
    (label : String) {seed : Digest32} (hnb : seed ∉ BadSeeds baseCache)
    (hnu : seed ∉ usedSeeds) (ctr : UInt64) :
    let qR := tr.buf ++ encodeFramedHeaderBytes transcriptTagRatchet label
    (cache.cacheQuery qR seed) (encodeExpandQueryBytes transcriptExpandDomainTag seed ctr) = none := by
  intro qR
  let qE := encodeExpandQueryBytes transcriptExpandDomainTag seed ctr
  have hneQR : qE ≠ qR := by
    intro heq
    cases hSafe with
    | init hsz h0 _ =>
      have hb0 : qR.data[0]! = transcriptTagInit := by
        rw [show qR = tr.buf ++ encodeFramedHeaderBytes transcriptTagRatchet label from rfl,
          byteArray_append_byte0 hsz]
        exact h0
      have hb1 : qE.data[0]! = transcriptExpandDomainTag.toUTF8.data[0]! := expandQuery_byte0 seed ctr
      exact transcriptTagInit_ne_expand0 (hb0.symm.trans (heq ▸ hb1))
    | seed s rest _ _ hbuf =>
      have hqR_eq : qR = (transcriptRatchetDomainTag.toUTF8 ++ s.toByteArray) ++
          (rest ++ encodeFramedHeaderBytes transcriptTagRatchet label) := by
        simp [qR, hbuf, ByteArray.append_assoc]
      unfold qE encodeExpandQueryBytes at heq
      exact ratchetQuery_eq_ratchet_ne_expand expand_tag_size ratchet_tag_size
        ratchet_ne_expand.symm seed s (encodeUInt64LE ctr) _ (heq.trans hqR_eq)
  rw [QueryCache.cacheQuery_of_ne _ _ hneQR]
  have hbase : baseCache qE = none := by
    by_contra hne
    exact hnb ⟨qE, hne, Or.inl ⟨ctr, rfl⟩⟩
  by_contra hne
  have hdiff : cache qE ≠ baseCache qE := by rw [hbase]; exact hne
  rcases hInv.diff_mem qE hdiff with hqinit | ⟨s', hs', ctr', hqexp⟩ | ⟨s', _, suf, hqrat⟩
  · have hb0 := (hInv.init_byte0 qE hqinit).2
    have hb1 := expandQuery_byte0 seed ctr
    exact transcriptTagInit_ne_expand0 (hb0.symm.trans hb1)
  · have hseq : seed = s' := (encodeExpandQueryBytes_inj_seed hqexp).1
    subst hseq; exact hnu hs'
  · unfold qE encodeExpandQueryBytes at hqrat
    exact ratchetQuery_eq_ratchet_ne_expand expand_tag_size ratchet_tag_size
      ratchet_ne_expand.symm seed s' (encodeUInt64LE ctr) suf hqrat

private noncomputable def ratchetNextInitQs (initQs : Finset ByteArray) (tr : ROTranscript)
    (label : String) : Finset ByteArray :=
  if tr.buf.data[0]! == transcriptTagInit then
    insert (tr.buf ++ encodeFramedHeaderBytes transcriptTagRatchet label) initQs
  else initQs

private noncomputable def ratchetNextRatcheted (ratchetedSeeds : Finset Digest32)
    (tr : ROTranscript) : Finset Digest32 :=
  if tr.buf.data[0]! == transcriptTagInit then ratchetedSeeds
  else insert (extractSeed60 tr.buf) ratchetedSeeds

private theorem progInv_after_ratchet {baseCache : Sha256ROSpec.QueryCache}
    {initQs : Finset ByteArray} {usedSeeds ratchetedSeeds : Finset Digest32}
    {cache : Sha256ROSpec.QueryCache} {tr : ROTranscript}
    (hInv : ProgInv baseCache initQs usedSeeds ratchetedSeeds cache)
    (hSafe : TrSafe baseCache initQs usedSeeds ratchetedSeeds tr)
    (label : String) {seed : Digest32} (hnb : seed ∉ BadSeeds baseCache)
    (hnu : seed ∉ usedSeeds)
    {cacheFinal : Sha256ROSpec.QueryCache}
    (hexp : ∀ q, cacheFinal q ≠
        (cache.cacheQuery (tr.buf ++ encodeFramedHeaderBytes transcriptTagRatchet label) seed) q →
      ∃ ctr, q = encodeExpandQueryBytes transcriptExpandDomainTag seed ctr) :
    let initQs' := ratchetNextInitQs initQs tr label
    let usedSeeds' := insert seed usedSeeds
    let ratchetedSeeds' := ratchetNextRatcheted ratchetedSeeds tr
    ProgInv baseCache initQs' usedSeeds' ratchetedSeeds' cacheFinal ∧
    TrSafe baseCache initQs' usedSeeds' ratchetedSeeds'
      ⟨transcriptRatchetDomainTag.toUTF8 ++ seed.toByteArray⟩ ∧
    usedSeeds'.card = usedSeeds.card + 1 ∧
    (∀ q ∈ initQs', q ∈ initQs ∨
      (tr.buf.data[0]! = transcriptTagInit ∧ 0 < q.size ∧ q.extract 0 tr.buf.size = tr.buf)) := by
  intro initQs' usedSeeds' ratchetedSeeds'
  let qR := tr.buf ++ encodeFramedHeaderBytes transcriptTagRatchet label
  have hrsub : ratchetedSeeds' ⊆ usedSeeds' := by
    intro x hx
    dsimp only [ratchetedSeeds', ratchetNextRatcheted] at hx
    split_ifs at hx with htag
    · exact Finset.mem_insert_of_mem (hInv.ratchet_sub hx)
    · rcases Finset.mem_insert.mp hx with rfl | hx'
      · cases hSafe with
        | init hsz h0 _ => simp [h0] at htag
        | seed s rest hs _ hbuf =>
          have hex : extractSeed60 tr.buf = s := by
            simpa [hbuf] using extractSeed60_ratchet s rest
          rw [hex]
          exact Finset.mem_insert_of_mem hs
      · exact Finset.mem_insert_of_mem (hInv.ratchet_sub hx')
  have hnotbad : ∀ s ∈ usedSeeds', s ∉ BadSeeds baseCache := by
    intro s hs
    rcases Finset.mem_insert.mp hs with rfl | hs'
    · exact hnb
    · exact hInv.used_not_bad s hs'
  have hinit0 : ∀ q ∈ initQs', 0 < q.size ∧ q.data[0]! = transcriptTagInit := by
    intro q hq
    dsimp only [initQs', ratchetNextInitQs] at hq
    split_ifs at hq with htag
    · rcases Finset.mem_insert.mp hq with rfl | hq'
      · cases hSafe with
        | init hsz h0 _ =>
          refine ⟨by rw [ByteArray.size_append]; omega, ?_⟩
          rw [byteArray_append_byte0 hsz]; exact h0
        | seed s rest _ _ hbuf =>
          have hb0 : tr.buf.data[0]! = transcriptRatchetDomainTag.toUTF8.data[0]! := by
            rw [hbuf]; exact ratchetQuery_byte0 s rest
          have : tr.buf.data[0]! = transcriptTagInit := by simpa using htag
          exact absurd (this.symm.trans hb0) transcriptTagInit_ne_ratchet0
      · exact hInv.init_byte0 q hq'
    · exact hInv.init_byte0 q hq
  have hdiff : ∀ q, cacheFinal q ≠ baseCache q →
      q ∈ initQs' ∨
      (∃ s ∈ usedSeeds', ∃ ctr, q = encodeExpandQueryBytes transcriptExpandDomainTag s ctr) ∨
      (∃ s ∈ ratchetedSeeds', ∃ suffix, q = (transcriptRatchetDomainTag.toUTF8 ++ s.toByteArray) ++ suffix) := by
    intro q hq
    by_cases h1 : cacheFinal q = (cache.cacheQuery qR seed) q
    · by_cases h2 : q = qR
      · subst h2
        cases hSafe with
        | init hsz h0 _ =>
          refine Or.inl ?_
          dsimp only [initQs', ratchetNextInitQs]
          simp [qR, h0]
        | seed s rest hs _ hbuf =>
          refine Or.inr (Or.inr ⟨s, ?_, rest ++ encodeFramedHeaderBytes transcriptTagRatchet label, ?_⟩)
          · have hb0 : tr.buf.data[0]! = transcriptRatchetDomainTag.toUTF8.data[0]! := by
              rw [hbuf]; exact ratchetQuery_byte0 s rest
            have hne : (tr.buf.data[0]! == transcriptTagInit) = false := by
              rw [hb0]; exact beq_false_of_ne transcriptTagInit_ne_ratchet0.symm
            have hex : extractSeed60 tr.buf = s := by
              simpa [hbuf] using extractSeed60_ratchet s rest
            dsimp only [ratchetedSeeds', ratchetNextRatcheted]
            rw [hne]; simp [hex]
          · simp [qR, hbuf, ByteArray.append_assoc]
      · have hc : cache q ≠ baseCache q := by
          simpa [h1, QueryCache.cacheQuery_of_ne _ _ h2] using hq
        rcases hInv.diff_mem q hc with hqi | ⟨s, hs, ctr, hqe⟩ | ⟨s, hs, suf, hqr⟩
        · refine Or.inl ?_
          dsimp only [initQs', ratchetNextInitQs]
          split_ifs; exact Finset.mem_insert_of_mem hqi; exact hqi
        · exact Or.inr (Or.inl ⟨s, Finset.mem_insert_of_mem hs, ctr, hqe⟩)
        · refine Or.inr (Or.inr ⟨s, ?_, suf, hqr⟩)
          dsimp only [ratchetedSeeds', ratchetNextRatcheted]
          split_ifs; exact hs; exact Finset.mem_insert_of_mem hs
    · obtain ⟨ctr, hctr⟩ := hexp q h1
      exact Or.inr (Or.inl ⟨seed, Finset.mem_insert_self seed usedSeeds, ctr, hctr⟩)
  have htr : TrSafe baseCache initQs' usedSeeds' ratchetedSeeds'
      ⟨transcriptRatchetDomainTag.toUTF8 ++ seed.toByteArray⟩ := by
    refine TrSafe.seed seed ByteArray.empty (Finset.mem_insert_self seed usedSeeds) ?_
      (by simp)
    dsimp only [ratchetedSeeds', ratchetNextRatcheted]
    split_ifs with htag
    · intro hmem; exact hnu (hInv.ratchet_sub hmem)
    · rw [Finset.mem_insert, not_or]
      refine ⟨?_, fun hmem => hnu (hInv.ratchet_sub hmem)⟩
      cases hSafe with
      | init _ h0 _ => simp [h0] at htag
      | seed s rest hs _ hbuf =>
        have hex : extractSeed60 tr.buf = s := by
          simpa [hbuf] using extractSeed60_ratchet s rest
        rw [hex]; exact fun h => hnu (h ▸ hs)
  have hcard : usedSeeds'.card = usedSeeds.card + 1 := Finset.card_insert_of_notMem hnu
  have hinitmem : ∀ q ∈ initQs', q ∈ initQs ∨
      (tr.buf.data[0]! = transcriptTagInit ∧ 0 < q.size ∧ q.extract 0 tr.buf.size = tr.buf) := by
    intro q hq
    dsimp only [initQs', ratchetNextInitQs] at hq
    split_ifs at hq with htag
    · rcases Finset.mem_insert.mp hq with rfl | hq'
      · refine Or.inr ⟨beq_iff_eq.mp htag, ?_, byteArray_extract_zero_append tr.buf _⟩
        cases hSafe with
        | init hsz _ _ => rw [ByteArray.size_append]; omega
        | seed s rest _ _ hbuf =>
          have hsz : 0 < tr.buf.size := by
            rw [hbuf, ByteArray.size_append, ByteArray.size_append, ratchet_tag_size]
            omega
          rw [ByteArray.size_append]; omega
      · exact Or.inl hq'
    · exact Or.inl hq
  exact ⟨⟨hrsub, hnotbad, hinit0, hdiff⟩, htr, hcard, hinitmem⟩

private theorem trSafe_buf_size_pos {baseCache : Sha256ROSpec.QueryCache}
    {initQs : Finset ByteArray} {usedSeeds ratchetedSeeds : Finset Digest32}
    {tr : ROTranscript} (hs : TrSafe baseCache initQs usedSeeds ratchetedSeeds tr) :
    0 < tr.buf.size := by
  cases hs with
  | init hsz _ _ => exact hsz
  | seed s rest _ _ hbuf =>
    rw [hbuf, ByteArray.size_append, ByteArray.size_append, ratchet_tag_size]
    omega

private theorem squeezeStep_cps {F Comm β : Type} [FieldModel F]
    [SampleableType F] [SampleableType Fˣ]
    (ops : CanonicalSqueezeOps F) (trOps : ROTranscriptOps F Comm)
    (hTrOps : CanonicalTranscriptOps F Comm ops trOps)
    (nonZero : Bool) (tr : ROTranscript) (label : String)
    (baseCache : Sha256ROSpec.QueryCache) {Q₁ : Nat}
    (hBase : {q : ByteArray | baseCache q ≠ none}.encard ≤ (Q₁ : ℕ∞))
    (initQs : Finset ByteArray) (usedSeeds ratchetedSeeds : Finset Digest32)
    (cache : Sha256ROSpec.QueryCache)
    (hInv : ProgInv baseCache initQs usedSeeds ratchetedSeeds cache)
    (hSafe : TrSafe baseCache initQs usedSeeds ratchetedSeeds tr)
    (contReal : F × ROTranscript → OracleComp Sha256ROSpec β)
    (contProg : F × ROTranscript → Sha256ROSpec.QueryCache → ProbComp (β × Sha256ROSpec.QueryCache))
    (εCont : ℝ≥0∞)
    (hCont : ∀ (x : F) (tr' : ROTranscript) (cache' : Sha256ROSpec.QueryCache)
        (initQs' : Finset ByteArray) (usedSeeds' ratchetedSeeds' : Finset Digest32),
        (nonZero = true → x ≠ 0) →
        ProgInv baseCache initQs' usedSeeds' ratchetedSeeds' cache' →
        TrSafe baseCache initQs' usedSeeds' ratchetedSeeds' tr' →
        usedSeeds'.card = usedSeeds.card + 1 →
        (∀ q ∈ initQs', q ∈ initQs ∨
          (tr.buf.data[0]! = transcriptTagInit ∧ 0 < q.size ∧ q.extract 0 tr.buf.size = tr.buf)) →
        tr'.buf.data[0]! ≠ transcriptTagInit →
        discreteETVDist
          ((simulateQ Sha256ROSpec.randomOracle (contReal (x, tr'))).run cache')
          (contProg (x, tr') cache') ≤ εCont) :
    let sqComp := if nonZero then trOps.squeezeNonZero tr label else trOps.squeeze tr label
    discreteETVDist
      ((simulateQ Sha256ROSpec.randomOracle (sqComp >>= contReal)).run cache)
      (do
        let x ← idealChallenge F nonZero
        let (tr', cache') ← programTranscriptSqueeze ops.modLimbs ops.toLimbs nonZero tr label x cache
        contProg (x, tr') cache') ≤
      ((Q₁ + usedSeeds.card : Nat) : ℝ≥0∞) / (2 ^ 256 : ℝ≥0∞) + squeezeTailBound + εCont := by
  intro sqComp
  obtain ⟨fb, hsqnz⟩ := hTrOps.squeezeNonZero_eq
  let ops' : CanonicalSqueezeOps F := ops.withFallback (if nonZero then fb else ops.fallback)
  have hsqEq : sqComp = ROTranscript.squeezeWith ops'.modLimbs ops'.ofCanonical ops'.fallback
      nonZero tr label := by
    cases nonZero with
    | false => dsimp only [sqComp, ops', CanonicalSqueezeOps.withFallback]; rw [hTrOps.squeeze_eq]; rfl
    | true => dsimp only [sqComp, ops', CanonicalSqueezeOps.withFallback]; rw [hsqnz]; rfl
  have hqR_none : cache (tr.buf ++ encodeFramedHeaderBytes transcriptTagRatchet label) = none :=
    trSafe_ratchetQuery_none hInv hSafe label
  let qR := tr.buf ++ encodeFramedHeaderBytes transcriptTagRatchet label
  let fReal : Digest32 → ProbComp (β × Sha256ROSpec.QueryCache) := fun seed => do
    let ((x, _), cache') ← realSampleFromBase ops' nonZero transcriptExpandDomainTag seed 0
      transcriptSqueezeMaxAttempts (cache.cacheQuery qR seed)
    let tr' : ROTranscript := ⟨transcriptRatchetDomainTag.toUTF8 ++ seed.toByteArray⟩
    (simulateQ Sha256ROSpec.randomOracle (contReal (x, tr'))).run cache'
  let fProg : Digest32 → ProbComp (β × Sha256ROSpec.QueryCache) := fun seed => do
    let ((x, _), cache') ← progSampleWithIdeal ops' nonZero transcriptExpandDomainTag seed 0
      transcriptSqueezeMaxAttempts (cache.cacheQuery qR seed)
    let tr' : ROTranscript := ⟨transcriptRatchetDomainTag.toUTF8 ++ seed.toByteArray⟩
    contProg (x, tr') cache'
  have hreal :
      ((simulateQ Sha256ROSpec.randomOracle (sqComp >>= contReal)).run cache) =ᵈ
        (($ᵗ Digest32) >>= fReal) := by
    rw [hsqEq]
    unfold ROTranscript.squeezeWith ROTranscript.ratchet
    simp only [bind_assoc, simulateQ_bind, StateT.run_bind, sha256_query_run_of_none hqR_none,
      pure_bind]
    exact EvalDistEq.refl _
  have hprog :
      (do
        let x ← idealChallenge F nonZero
        let (tr', cache') ← programTranscriptSqueeze ops.modLimbs ops.toLimbs nonZero tr label x cache
        contProg (x, tr') cache') =ᵈ (($ᵗ Digest32) >>= fProg) := by
    have hrun :
        (do
          let x ← idealChallenge F nonZero
          let (tr', cache') ← programTranscriptSqueeze ops.modLimbs ops.toLimbs nonZero tr label x cache
          contProg (x, tr') cache') =
          (do
            let x ← idealChallenge F nonZero
            let (tr', cache') ← (programTranscriptSqueeze ops.modLimbs ops.toLimbs nonZero tr label x).run cache
            contProg (x, tr') cache') := rfl
    rw [hrun]
    unfold programTranscriptSqueeze
    simp only [StateT.run_bind, StateT.run_lift, StateT.run_modify, StateT.run_pure, bind_assoc,
      pure_bind]
    refine (EvalDistEq.bind_bind_swap (idealChallenge F nonZero) ($ᵗ Digest32) _).trans ?_
    refine EvalDistEq.bind_right _ fun seed => ?_
    dsimp only [fProg, progSampleWithIdeal, ops', CanonicalSqueezeOps.withFallback]
    simp only [bind_assoc, pure_bind]
    exact EvalDistEq.refl _
  let bad : Set Digest32 := BadSeeds baseCache ∪ (usedSeeds : Set Digest32)
  have hbad : (let : MeasurableSpace Digest32 := ⊤; 𝒟[$ᵗ Digest32] bad) ≤
      ((Q₁ + usedSeeds.card : Nat) : ℝ≥0∞) / (2 ^ 256 : ℝ≥0∞) := by
    let : MeasurableSpace Digest32 := ⊤
    rw [evalDist_uniformSample_apply, nat_card_digest32]
    have henc : bad.encard ≤ ((Q₁ + usedSeeds.card : Nat) : ℕ∞) := by
      calc bad.encard ≤ (BadSeeds baseCache).encard + (usedSeeds : Set Digest32).encard :=
            Set.encard_union_le _ _
        _ ≤ (Q₁ : ℕ∞) + (usedSeeds.card : ℕ∞) := by
            gcongr
            · exact badSeeds_encard_le hBase
            · simp [Set.encard_coe_eq_coe_finsetCard]
        _ = ((Q₁ + usedSeeds.card : Nat) : ℕ∞) := by simp
    have hcoe : (bad.encard : ℝ≥0∞) ≤ ((Q₁ + usedSeeds.card : Nat) : ℝ≥0∞) := by
      exact_mod_cast henc
    rw [div_eq_mul_inv]
    gcongr
    norm_num
  have hgood : ∀ seed ∈ support ($ᵗ Digest32), seed ∉ bad →
      discreteETVDist (fReal seed) (fProg seed) ≤ squeezeTailBound + εCont := by
    intro seed _ hnbad
    have hnb : seed ∉ BadSeeds baseCache := fun h => hnbad (Or.inl h)
    have hnu : seed ∉ usedSeeds := fun h => hnbad (Or.inr h)
    let cache1 := cache.cacheQuery qR seed
    let tr' : ROTranscript := ⟨transcriptRatchetDomainTag.toUTF8 ++ seed.toByteArray⟩
    have hfresh : ∀ j < transcriptSqueezeMaxAttempts,
        cache1 (encodeExpandQueryBytes transcriptExpandDomainTag seed (0 + UInt64.ofNat j)) = none :=
      fun j _ => freshSeed_expand_none hInv hSafe label hnb hnu _
    have hpref : discreteETVDist
        (realSampleFromBase ops' nonZero transcriptExpandDomainTag seed 0
          transcriptSqueezeMaxAttempts cache1)
        (progSampleWithIdeal ops' nonZero transcriptExpandDomainTag seed 0
          transcriptSqueezeMaxAttempts cache1) ≤ squeezeTailBound :=
      realSampleFromBase_approx ops' nonZero transcriptExpandDomainTag seed 0
        transcriptSqueezeMaxAttempts (by decide) cache1 hfresh
    have hsuff : ∀ res ∈ support (progSampleWithIdeal ops' nonZero transcriptExpandDomainTag seed 0
          transcriptSqueezeMaxAttempts cache1),
        discreteETVDist
          ((simulateQ Sha256ROSpec.randomOracle (contReal (res.1.1, tr'))).run res.2)
          (contProg (res.1.1, tr') res.2) ≤ εCont := by
      intro ⟨⟨x, nextCtr⟩, cache2⟩ hmem
      unfold progSampleWithIdeal at hmem
      rcases MonadAttach.mem_support_bind.mp hmem with ⟨x0, hx0, hxrun⟩
      rcases MonadAttach.mem_support_bind.mp hxrun with ⟨⟨ctr2, cache2'⟩, hrun, hpure⟩
      rw [support_pure, Set.mem_singleton_iff] at hpure
      have hx_eq : x = x0 := congrArg (·.1.1) hpure
      have hc2_eq : cache2 = cache2' := congrArg (·.2) hpure
      rw [hx_eq, hc2_eq]
      have hnz : nonZero = true → x0 ≠ 0 :=
        fun h => idealChallenge_ne_zero_of_mem_support hx0 h
      have hexp : ∀ q, cache2' q ≠ cache1 q →
          ∃ ctr, q = encodeExpandQueryBytes transcriptExpandDomainTag seed ctr := by
        intro q hne
        obtain ⟨_, _, _, hqdiff⟩ := programSampleFromBase_support ops'.modLimbs ops'.toLimbs nonZero
          transcriptExpandDomainTag seed 0 x0 transcriptSqueezeMaxAttempts (by decide) cache1 hrun
        obtain ⟨j, _, hqj⟩ := hqdiff q hne
        exact ⟨0 + UInt64.ofNat j, hqj⟩
      obtain ⟨hInv', hSafe', hcard', hinit'⟩ := progInv_after_ratchet hInv hSafe label hnb hnu hexp
      have hbt : tr'.buf.data[0]! ≠ transcriptTagInit := by
        have h0 : tr'.buf.data[0]! = transcriptRatchetDomainTag.toUTF8.data[0]! := by
          change (transcriptRatchetDomainTag.toUTF8 ++ seed.toByteArray).data[0]! = _
          exact byteArray_append_byte0 (by rw [ratchet_tag_size]; decide)
        rw [h0]
        exact transcriptTagInit_ne_ratchet0.symm
      exact hCont x0 tr' cache2' (ratchetNextInitQs initQs tr label) (insert seed usedSeeds)
        (ratchetNextRatcheted ratchetedSeeds tr) hnz hInv' hSafe' hcard' hinit' hbt
    exact discreteETVDist_bind_congr_right _ _ _ _ squeezeTailBound εCont hpref hsuff
  have hmain := discreteETVDist_bind_bind_le_of_bad ($ᵗ Digest32) fReal fProg bad
    (squeezeTailBound + εCont) hgood
  have htri : discreteETVDist
      ((simulateQ Sha256ROSpec.randomOracle (sqComp >>= contReal)).run cache)
      (do
        let x ← idealChallenge F nonZero
        let (tr', cache') ← programTranscriptSqueeze ops.modLimbs ops.toLimbs nonZero tr label x cache
        contProg (x, tr') cache') ≤
      discreteETVDist (($ᵗ Digest32) >>= fReal) (($ᵗ Digest32) >>= fProg) := by
    have ht1 := discreteETVDist_triangle
      ((simulateQ Sha256ROSpec.randomOracle (sqComp >>= contReal)).run cache)
      (($ᵗ Digest32) >>= fReal)
      (do
        let x ← idealChallenge F nonZero
        let (tr', cache') ← programTranscriptSqueeze ops.modLimbs ops.toLimbs nonZero tr label x cache
        contProg (x, tr') cache')
    have ht2 := discreteETVDist_triangle
      (($ᵗ Digest32) >>= fReal) (($ᵗ Digest32) >>= fProg)
      (do
        let x ← idealChallenge F nonZero
        let (tr', cache') ← programTranscriptSqueeze ops.modLimbs ops.toLimbs nonZero tr label x cache
        contProg (x, tr') cache')
    rw [discreteETVDist_eq_zero_of_evalDistEq hreal, zero_add] at ht1
    rw [discreteETVDist_eq_zero_of_evalDistEq hprog.symm, add_zero] at ht2
    exact ht1.trans ht2
  exact htri.trans (hmain.trans (by
    rw [add_assoc]
    exact add_le_add hbad le_rfl))

private theorem squeezeArrayStep_cps {F Comm β : Type} [FieldModel F]
    [SampleableType F] [SampleableType Fˣ]
    (ops : CanonicalSqueezeOps F) (trOps : ROTranscriptOps F Comm)
    (hTrOps : CanonicalTranscriptOps F Comm ops trOps)
    (tr : ROTranscript) (label : String) (n : Nat)
    (hn : n * transcriptSqueezeMaxAttempts < UInt64.size)
    (baseCache : Sha256ROSpec.QueryCache) {Q₁ : Nat}
    (hBase : {q : ByteArray | baseCache q ≠ none}.encard ≤ (Q₁ : ℕ∞))
    (initQs : Finset ByteArray) (usedSeeds ratchetedSeeds : Finset Digest32)
    (cache : Sha256ROSpec.QueryCache)
    (hInv : ProgInv baseCache initQs usedSeeds ratchetedSeeds cache)
    (hSafe : TrSafe baseCache initQs usedSeeds ratchetedSeeds tr)
    (contReal : Array F × ROTranscript → OracleComp Sha256ROSpec β)
    (contProg : Array F × ROTranscript → Sha256ROSpec.QueryCache → ProbComp (β × Sha256ROSpec.QueryCache))
    (εCont : ℝ≥0∞)
    (hCont : ∀ (xs : Vector F n) (tr' : ROTranscript) (cache' : Sha256ROSpec.QueryCache)
        (initQs' : Finset ByteArray) (usedSeeds' ratchetedSeeds' : Finset Digest32),
        ProgInv baseCache initQs' usedSeeds' ratchetedSeeds' cache' →
        TrSafe baseCache initQs' usedSeeds' ratchetedSeeds' tr' →
        usedSeeds'.card = usedSeeds.card + 1 →
        (∀ q ∈ initQs', q ∈ initQs ∨
          (tr.buf.data[0]! = transcriptTagInit ∧ 0 < q.size ∧ q.extract 0 tr.buf.size = tr.buf)) →
        tr'.buf.data[0]! ≠ transcriptTagInit →
        discreteETVDist
          ((simulateQ Sha256ROSpec.randomOracle (contReal (xs.toArray, tr'))).run cache')
          (contProg (xs.toArray, tr') cache') ≤ εCont) :
    discreteETVDist
      ((simulateQ Sha256ROSpec.randomOracle (trOps.squeezeArray tr label n >>= contReal)).run cache)
      (do
        let xs ← SampleableType.vector F n
        let (tr', cache') ← programTranscriptSqueezeArray ops.modLimbs ops.toLimbs tr label xs.toArray cache
        contProg (xs.toArray, tr') cache') ≤
      ((Q₁ + usedSeeds.card : Nat) : ℝ≥0∞) / (2 ^ 256 : ℝ≥0∞) +
        (n : ℝ≥0∞) * squeezeTailBound + εCont := by
  have hqR_none : cache (tr.buf ++ encodeFramedHeaderBytes transcriptTagRatchet label) = none :=
    trSafe_ratchetQuery_none hInv hSafe label
  let qR := tr.buf ++ encodeFramedHeaderBytes transcriptTagRatchet label
  let fReal : Digest32 → ProbComp (β × Sha256ROSpec.QueryCache) := fun seed => do
    let ((xs, _), cache') ← realSampleArrayFromBase ops transcriptExpandDomainTag seed 0 n
      (cache.cacheQuery qR seed)
    let tr' : ROTranscript := ⟨transcriptRatchetDomainTag.toUTF8 ++ seed.toByteArray⟩
    (simulateQ Sha256ROSpec.randomOracle (contReal (xs, tr'))).run cache'
  let fProg : Digest32 → ProbComp (β × Sha256ROSpec.QueryCache) := fun seed => do
    let ((xs, _), cache') ← progSampleArrayWithIdeal ops transcriptExpandDomainTag seed 0 n
      (cache.cacheQuery qR seed)
    let tr' : ROTranscript := ⟨transcriptRatchetDomainTag.toUTF8 ++ seed.toByteArray⟩
    contProg (xs, tr') cache'
  have hreal :
      ((simulateQ Sha256ROSpec.randomOracle (trOps.squeezeArray tr label n >>= contReal)).run cache) =ᵈ
        (($ᵗ Digest32) >>= fReal) := by
    rw [hTrOps.squeezeArray_eq]
    unfold ROTranscript.squeezeArrayWith ROTranscript.ratchet
    simp only [bind_assoc, simulateQ_bind, StateT.run_bind, sha256_query_run_of_none hqR_none,
      pure_bind]
    exact EvalDistEq.refl _
  have hprog :
      (do
        let xs ← SampleableType.vector F n
        let (tr', cache') ← programTranscriptSqueezeArray ops.modLimbs ops.toLimbs tr label xs.toArray cache
        contProg (xs.toArray, tr') cache') =ᵈ (($ᵗ Digest32) >>= fProg) := by
    have hrun :
        (do
          let xs ← SampleableType.vector F n
          let (tr', cache') ← programTranscriptSqueezeArray ops.modLimbs ops.toLimbs tr label xs.toArray cache
          contProg (xs.toArray, tr') cache') =
          (do
            let xs ← SampleableType.vector F n
            let (tr', cache') ← (programTranscriptSqueezeArray ops.modLimbs ops.toLimbs tr label xs.toArray).run cache
            contProg (xs.toArray, tr') cache') := rfl
    rw [hrun]
    unfold programTranscriptSqueezeArray
    simp only [StateT.run_bind, StateT.run_lift, StateT.run_modify, StateT.run_pure, bind_assoc,
      pure_bind]
    refine (EvalDistEq.bind_bind_swap (SampleableType.vector F n) ($ᵗ Digest32) _).trans ?_
    refine EvalDistEq.bind_right _ fun seed => ?_
    dsimp only [fProg, progSampleArrayWithIdeal]
    simp only [bind_assoc, pure_bind]
    exact EvalDistEq.refl _
  let bad : Set Digest32 := BadSeeds baseCache ∪ (usedSeeds : Set Digest32)
  have hbad : (let : MeasurableSpace Digest32 := ⊤; 𝒟[$ᵗ Digest32] bad) ≤
      ((Q₁ + usedSeeds.card : Nat) : ℝ≥0∞) / (2 ^ 256 : ℝ≥0∞) := by
    let : MeasurableSpace Digest32 := ⊤
    rw [evalDist_uniformSample_apply, nat_card_digest32]
    have henc : bad.encard ≤ ((Q₁ + usedSeeds.card : Nat) : ℕ∞) := by
      calc bad.encard ≤ (BadSeeds baseCache).encard + (usedSeeds : Set Digest32).encard :=
            Set.encard_union_le _ _
        _ ≤ (Q₁ : ℕ∞) + (usedSeeds.card : ℕ∞) := by
            gcongr
            · exact badSeeds_encard_le hBase
            · simp [Set.encard_coe_eq_coe_finsetCard]
        _ = ((Q₁ + usedSeeds.card : Nat) : ℕ∞) := by simp
    have hcoe : (bad.encard : ℝ≥0∞) ≤ ((Q₁ + usedSeeds.card : Nat) : ℝ≥0∞) := by
      exact_mod_cast henc
    rw [div_eq_mul_inv]
    gcongr
    norm_num
  have hgood : ∀ seed ∈ support ($ᵗ Digest32), seed ∉ bad →
      discreteETVDist (fReal seed) (fProg seed) ≤ (n : ℝ≥0∞) * squeezeTailBound + εCont := by
    intro seed _ hnbad
    have hnb : seed ∉ BadSeeds baseCache := fun h => hnbad (Or.inl h)
    have hnu : seed ∉ usedSeeds := fun h => hnbad (Or.inr h)
    let cache1 := cache.cacheQuery qR seed
    let tr' : ROTranscript := ⟨transcriptRatchetDomainTag.toUTF8 ++ seed.toByteArray⟩
    have hfresh : ∀ j < n * transcriptSqueezeMaxAttempts,
        cache1 (encodeExpandQueryBytes transcriptExpandDomainTag seed (0 + UInt64.ofNat j)) = none :=
      fun j _ => freshSeed_expand_none hInv hSafe label hnb hnu _
    have hpref : discreteETVDist
        (realSampleArrayFromBase ops transcriptExpandDomainTag seed 0 n cache1)
        (progSampleArrayWithIdeal ops transcriptExpandDomainTag seed 0 n cache1) ≤
        (n : ℝ≥0∞) * squeezeTailBound :=
      realSampleArrayFromBase_approx ops transcriptExpandDomainTag seed 0 n hn cache1 hfresh
    have hsuff : ∀ res ∈ support (progSampleArrayWithIdeal ops transcriptExpandDomainTag seed 0 n cache1),
        discreteETVDist
          ((simulateQ Sha256ROSpec.randomOracle (contReal (res.1.1, tr'))).run res.2)
          (contProg (res.1.1, tr') res.2) ≤ εCont := by
      intro ⟨⟨xsArr, nextCtr⟩, cache2⟩ hmem
      have hsup := progSampleArrayWithIdeal_support ops transcriptExpandDomainTag seed 0 n hn cache1 hmem
      unfold progSampleArrayWithIdeal at hmem
      rcases MonadAttach.mem_support_bind.mp hmem with ⟨xsVec, _, hv⟩
      rcases MonadAttach.mem_support_bind.mp hv with ⟨⟨ctr2, cache2'⟩, hrun, hpure⟩
      rw [support_pure, Set.mem_singleton_iff] at hpure
      have hxs : xsVec.toArray = xsArr := (congrArg (·.1.1) hpure).symm
      have hc2 : cache2' = cache2 := (congrArg (·.2) hpure).symm
      subst hxs; subst hc2
      have hexp : ∀ q, cache2' q ≠ cache1 q →
          ∃ ctr, q = encodeExpandQueryBytes transcriptExpandDomainTag seed ctr := by
        intro q hne
        obtain ⟨_, _, _, hqdiff⟩ := hsup.2
        obtain ⟨j, _, hqj⟩ := hqdiff q hne
        exact ⟨0 + UInt64.ofNat j, hqj⟩
      obtain ⟨hInv', hSafe', hcard', hinit'⟩ := progInv_after_ratchet hInv hSafe label hnb hnu hexp
      have hbt : tr'.buf.data[0]! ≠ transcriptTagInit := by
        have h0 : tr'.buf.data[0]! = transcriptRatchetDomainTag.toUTF8.data[0]! := by
          change (transcriptRatchetDomainTag.toUTF8 ++ seed.toByteArray).data[0]! = _
          exact byteArray_append_byte0 (by rw [ratchet_tag_size]; decide)
        rw [h0]
        exact transcriptTagInit_ne_ratchet0.symm
      exact hCont xsVec tr' cache2' (ratchetNextInitQs initQs tr label) (insert seed usedSeeds)
        (ratchetNextRatcheted ratchetedSeeds tr) hInv' hSafe' hcard' hinit' hbt
    exact discreteETVDist_bind_congr_right _ _ _ _ ((n : ℝ≥0∞) * squeezeTailBound) εCont hpref hsuff
  have hmain := discreteETVDist_bind_bind_le_of_bad ($ᵗ Digest32) fReal fProg bad
    ((n : ℝ≥0∞) * squeezeTailBound + εCont) hgood
  have htri : discreteETVDist
      ((simulateQ Sha256ROSpec.randomOracle (trOps.squeezeArray tr label n >>= contReal)).run cache)
      (do
        let xs ← SampleableType.vector F n
        let (tr', cache') ← programTranscriptSqueezeArray ops.modLimbs ops.toLimbs tr label xs.toArray cache
        contProg (xs.toArray, tr') cache') ≤
      discreteETVDist (($ᵗ Digest32) >>= fReal) (($ᵗ Digest32) >>= fProg) := by
    have ht1 := discreteETVDist_triangle
      ((simulateQ Sha256ROSpec.randomOracle (trOps.squeezeArray tr label n >>= contReal)).run cache)
      (($ᵗ Digest32) >>= fReal)
      (do
        let xs ← SampleableType.vector F n
        let (tr', cache') ← programTranscriptSqueezeArray ops.modLimbs ops.toLimbs tr label xs.toArray cache
        contProg (xs.toArray, tr') cache')
    have ht2 := discreteETVDist_triangle
      (($ᵗ Digest32) >>= fReal) (($ᵗ Digest32) >>= fProg)
      (do
        let xs ← SampleableType.vector F n
        let (tr', cache') ← programTranscriptSqueezeArray ops.modLimbs ops.toLimbs tr label xs.toArray cache
        contProg (xs.toArray, tr') cache')
    rw [discreteETVDist_eq_zero_of_evalDistEq hreal, zero_add] at ht1
    rw [discreteETVDist_eq_zero_of_evalDistEq hprog.symm, add_zero] at ht2
    exact ht1.trans ht2
  exact htri.trans (hmain.trans (by
    rw [add_assoc]
    exact add_le_add hbad le_rfl))

private noncomputable def collisionSum (Q₁ used₀ m : Nat) : ℝ≥0∞ :=
  ∑ i ∈ Finset.range m, ((Q₁ + (used₀ + i) : Nat) : ℝ≥0∞) / (2 ^ 256 : ℝ≥0∞)

private theorem collisionSum_zero (Q₁ used₀ : Nat) : collisionSum Q₁ used₀ 0 = 0 := by
  simp [collisionSum]

private theorem collisionSum_succ (Q₁ used₀ m : Nat) :
    collisionSum Q₁ used₀ (m + 1) =
      ((Q₁ + used₀ : Nat) : ℝ≥0∞) / (2 ^ 256 : ℝ≥0∞) + collisionSum Q₁ (used₀ + 1) m := by
  unfold collisionSum
  rw [Finset.sum_range_succ', Nat.add_zero, add_comm]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [show used₀ + (i + 1) = used₀ + 1 + i by omega]

private theorem collisionSum_add (Q₁ used₀ a b : Nat) :
    collisionSum Q₁ used₀ (a + b) = collisionSum Q₁ used₀ a + collisionSum Q₁ (used₀ + a) b := by
  unfold collisionSum
  rw [Finset.sum_range_add]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Nat.add_assoc]

private theorem nat_two_mul_sum_range (Q₁ R : Nat) :
    2 * ∑ i ∈ Finset.range R, (Q₁ + i) = 2 * R * Q₁ + R * (R - 1) := by
  induction R with
  | zero => simp
  | succ R ih =>
    rw [Finset.sum_range_succ, Nat.mul_add, ih]
    cases R with
    | zero => simp
    | succ r => simp; ring

private theorem sum_ratchet_collisions_le_sha256BirthdayBound
    {Q₁ Q₂ R s : Nat} (hs : 18 ≤ s) (hR : R ≤ s + 2) :
    collisionSum Q₁ 0 R ≤ sha256BirthdayBound (Q₁ + Q₂ + s * (1 + transcriptSqueezeMaxAttempts)) := by
  unfold collisionSum sha256BirthdayBound
  have hsum : ∑ i ∈ Finset.range R, ((Q₁ + (0 + i) : Nat) : ℝ≥0∞) / (2 ^ 256 : ℝ≥0∞) =
      ((∑ i ∈ Finset.range R, (Q₁ + i) : Nat) : ℝ≥0∞) / (2 ^ 256 : ℝ≥0∞) := by
    simp only [Nat.zero_add]
    symm
    rw [Nat.cast_sum, ENNReal.div_eq_inv_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => ENNReal.div_eq_inv_mul.symm
  rw [hsum]
  have hmax : transcriptSqueezeMaxAttempts = 1024 := rfl
  let N := Q₁ + Q₂ + s * (1 + transcriptSqueezeMaxAttempts)
  have hnat : 2 * ∑ i ∈ Finset.range R, (Q₁ + i) ≤ (N + 2) * (N + 1) := by
    rw [nat_two_mul_sum_range]
    have hN : Q₁ + s * 1025 ≤ N := by dsimp only [N]; rw [hmax]; omega
    have hR1 : R * (R - 1) ≤ (s + 2) * (s + 1) := by
      have : R - 1 ≤ s + 1 := by omega
      exact Nat.mul_le_mul hR this
    have hR2 : 2 * R ≤ 2 * s + 4 := by omega
    have h1 : 2 * R * Q₁ ≤ (2 * s + 4) * Q₁ := Nat.mul_le_mul_right Q₁ hR2
    have h2 : (2 * s + 4) * Q₁ + (s + 2) * (s + 1) ≤
        (2 * (s * 1025) + 3) * Q₁ + (s * 1025 + 2) * (s * 1025 + 1) := by
      nlinarith
    have h3 : (2 * (s * 1025) + 3) * Q₁ + (s * 1025 + 2) * (s * 1025 + 1) ≤ (N + 2) * (N + 1) := by
      have : (2 * (s * 1025) + 3) * Q₁ + (s * 1025 + 2) * (s * 1025 + 1) ≤
          (Q₁ + s * 1025 + 2) * (Q₁ + s * 1025 + 1) := by nlinarith
      exact this.trans (Nat.mul_le_mul (by omega) (by omega))
    omega
  have hcoe : (2 : ℝ≥0∞) * ((∑ i ∈ Finset.range R, (Q₁ + i) : Nat) : ℝ≥0∞) ≤
      (((N + 2) * (N + 1) : Nat) : ℝ≥0∞) := by
    exact_mod_cast hnat
  have hmul : ((∑ i ∈ Finset.range R, (Q₁ + i) : Nat) : ℝ≥0∞) / (2 ^ 256 : ℝ≥0∞) =
      ((2 : ℝ≥0∞) * ((∑ i ∈ Finset.range R, (Q₁ + i) : Nat) : ℝ≥0∞)) / (2 * (2 ^ 256 : ℝ≥0∞)) := by
    rw [ENNReal.div_eq_inv_mul, ENNReal.div_eq_inv_mul,
      ENNReal.mul_inv (Or.inl (by norm_num)) (Or.inl (by norm_num))]
    calc (2 ^ 256 : ℝ≥0∞)⁻¹ * ↑(∑ i ∈ Finset.range R, (Q₁ + i))
        = (2 ^ 256 : ℝ≥0∞)⁻¹ * (((2 : ℝ≥0∞)⁻¹ * 2) * ↑(∑ i ∈ Finset.range R, (Q₁ + i))) := by
            rw [ENNReal.inv_mul_cancel (by norm_num) (by norm_num), one_mul]
      _ = (2 : ℝ≥0∞)⁻¹ * (2 ^ 256 : ℝ≥0∞)⁻¹ * (2 * ↑(∑ i ∈ Finset.range R, (Q₁ + i))) := by ring
  rw [hmul]
  exact ENNReal.div_le_div_right hcoe _

private theorem array_append_cons_getD {α : Type} (xs ys : Array α) (x d : α) :
    (xs ++ (#[x] ++ ys)).getD xs.size d = x := by
  have hlt : xs.size < (xs ++ (#[x] ++ ys)).size := by
    simp only [Array.size_append, Array.size_singleton]
    omega
  simp only [Array.getD, hlt, ↓reduceDIte]
  change (xs ++ (#[x] ++ ys))[xs.size]'hlt = x
  rw [Array.getElem_append_right (le_refl _)]
  simp

private theorem array_push_getD_eq {α : Type} (xs : Array α) (x d : α) :
    (xs.push x).getD xs.size d = x := by
  have hlt : xs.size < (xs.push x).size := by simp [Array.size_push]
  simp only [Array.getD, hlt, ↓reduceDIte]
  rw [show (xs.push x).getInternal xs.size hlt = (xs.push x)[xs.size]'hlt from rfl,
    Array.getElem_push_eq]

private theorem array_push_getD_lt {α : Type} (xs : Array α) (x d : α) {idx : Nat}
    (hidx : idx < xs.size) :
    (xs.push x).getD idx d = xs.getD idx d := by
  have hlt' : idx < (xs.push x).size := by simp [Array.size_push]; omega
  simp only [Array.getD, hlt', ↓reduceDIte, hidx]
  exact Array.getElem_push_lt hidx

private def vectorCons {α : Type} {m : Nat} (x : α) (v : Vector α m) : Vector α (m + 1) :=
  ⟨#[x] ++ v.toArray, by simp; omega⟩

private theorem vectorCons_toArray {α : Type} {m : Nat} (x : α) (v : Vector α m) :
    (vectorCons x v).toArray = #[x] ++ v.toArray := rfl

private theorem vectorCons_getElem_zero {α : Type} {m : Nat} (x : α) (v : Vector α m) :
    (vectorCons x v)[0] = x := by
  simp [vectorCons]

private theorem vectorCons_getElem_succ {α : Type} {m : Nat} (x : α) (v : Vector α m)
    {i : Nat} (hi : i < m) : (vectorCons x v)[i + 1] = v[i] := by
  simp [vectorCons, Array.getElem_append_right]

private theorem vector_cons_evalDistEq (α : Type) [SampleableType α] (m : Nat) :
    SampleableType.vector α (m + 1) =ᵈ vectorCons <$> ($ᵗ α) <*> SampleableType.vector α m := by
  let : MeasurableSpace (Vector α (m + 1)) := ⊤
  let : MeasurableSpace (Vector α m) := ⊤
  let : MeasurableSpace α := ⊤
  refine EvalDistEq.of_evalDist_eq ?_
  rw [SampleableType.evalDist_vector]
  refine (evalDist_seq_map_eq_uniformOn ($ᵗ α) (SampleableType.vector α m) vectorCons
    SampleableType.evalDist_uniformSample (SampleableType.evalDist_vector α m)
    Measurable.of_discrete ⟨?_, ?_⟩).symm
  · rintro ⟨x1, v1⟩ ⟨x2, v2⟩ h
    have hx : x1 = x2 := by
      simpa [vectorCons_getElem_zero] using congrArg (fun v : Vector α (m + 1) => v[0]) h
    have hv : v1 = v2 := by
      ext i hi
      have helem := congrArg (fun v : Vector α (m + 1) => v[i + 1]) h
      simpa [vectorCons_getElem_succ _ _ hi] using helem
    exact Prod.ext hx hv
  · intro w
    refine ⟨(w[0], Vector.ofFn fun i : Fin m => w[i.val + 1]), ?_⟩
    ext i hi
    cases i with
    | zero => exact vectorCons_getElem_zero _ _
    | succ k => simp [vectorCons_getElem_succ _ _ (by omega : k < m)]

private theorem evalSumcheckRoundsAtChallenges_ge {F P S : Type} [Zero F]
    (roundPoly : S → Nat → P) (bindState : S → F → S)
    (numRounds j : Nat) (hj : ¬ j < numRounds) (rs : Array F) (state : S) (polys : Array P) :
    evalSumcheckRoundsAtChallenges roundPoly bindState numRounds j rs state polys = (polys, state) := by
  rw [evalSumcheckRoundsAtChallenges]
  simp [hj]

private theorem evalSumcheckRoundsAtChallenges_step {F P S : Type} [Zero F]
    (roundPoly : S → Nat → P) (bindState : S → F → S)
    (numRounds j : Nat) (hj : j < numRounds) (rs : Array F) (state : S) (polys : Array P) :
    evalSumcheckRoundsAtChallenges roundPoly bindState numRounds j rs state polys =
      let half := 2 ^ (numRounds - 1 - j)
      let p := roundPoly state half
      let rj := rs.getD j 0
      evalSumcheckRoundsAtChallenges roundPoly bindState numRounds (j + 1)
        rs (bindState state rj) (polys.push p) := by
  rw [evalSumcheckRoundsAtChallenges]
  simp [hj]

private theorem evalSumcheckRoundsAtChallenges_size {F P S : Type} [Zero F]
    (roundPoly : S → Nat → P) (bindState : S → F → S)
    (numRounds j : Nat) (hj : j ≤ numRounds) (rs : Array F) (state : S) (polys : Array P) :
    (evalSumcheckRoundsAtChallenges roundPoly bindState numRounds j rs state polys).1.size =
      polys.size + (numRounds - j) := by
  obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le hj
  induction m generalizing j state polys with
  | zero =>
    have hnj : ¬ j < numRounds := by omega
    rw [evalSumcheckRoundsAtChallenges_ge _ _ _ _ hnj]
    simp [hm]
  | succ m ih =>
    have hlt : j < numRounds := by omega
    rw [evalSumcheckRoundsAtChallenges_step _ _ _ _ hlt]
    dsimp only
    rw [ih (j + 1) (by omega) _ _ (by omega)]
    simp; omega

private theorem evalSumcheckRoundsAtChallenges_getD_lt {F P S : Type} [Zero F]
    (roundPoly : S → Nat → P) (bindState : S → F → S)
    (numRounds j : Nat) (rs : Array F) (state : S) (polys : Array P)
    {idx : Nat} (hidx : idx < polys.size) (defaultPoly : P) :
    (evalSumcheckRoundsAtChallenges roundPoly bindState numRounds j rs state polys).1.getD idx defaultPoly =
      polys.getD idx defaultPoly := by
  by_cases hj : j ≤ numRounds
  · obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le hj
    induction m generalizing j state polys with
    | zero =>
      have hnj : ¬ j < numRounds := by omega
      rw [evalSumcheckRoundsAtChallenges_ge _ _ _ _ hnj]
    | succ m ih =>
      have hlt : j < numRounds := by omega
      rw [evalSumcheckRoundsAtChallenges_step _ _ _ _ hlt]
      dsimp only
      have hlt' : idx < (polys.push (roundPoly state (2 ^ (numRounds - 1 - j)))).size := by
        simp; omega
      rw [ih (j + 1) _ _ hlt' (by omega) (by omega)]
      simp only [Array.getD, hlt', ↓reduceDIte, hidx]
      exact Array.getElem_push_lt hidx
  · rw [evalSumcheckRoundsAtChallenges_ge _ _ _ _ (by omega)]

private theorem romProveSumcheckRounds_ge {F Affine P S : Type} [PrimeField F]
    (trOps : ROTranscriptOps F Affine)
    (roundPoly : S → Nat → P) (encodePoly : P → Array F) (bindState : S → F → S)
    (label : String) (numRounds j : Nat) (hj : ¬ j < numRounds) (tr : ROTranscript)
    (state : S) (polys : Array P) (rs : Array F) :
    romProveSumcheckRounds trOps roundPoly encodePoly bindState label numRounds j tr state polys rs =
      pure (polys, rs, state, tr) := by
  rw [romProveSumcheckRounds]
  simp [hj]

private theorem romProveSumcheckRounds_lt {F Affine P S : Type} [PrimeField F]
    (trOps : ROTranscriptOps F Affine)
    (roundPoly : S → Nat → P) (encodePoly : P → Array F) (bindState : S → F → S)
    (label : String) (numRounds j : Nat) (hj : j < numRounds) (tr : ROTranscript)
    (state : S) (polys : Array P) (rs : Array F) :
    romProveSumcheckRounds trOps roundPoly encodePoly bindState label numRounds j tr state polys rs =
      (do
        let half := 2 ^ (numRounds - 1 - j)
        let p := roundPoly state half
        let rLabel := Sumcheck.roundLabel label j
        let tr1 := trOps.absorbScalarArray tr rLabel (encodePoly p)
        let (rj, tr2) ← trOps.squeeze tr1 rLabel
        romProveSumcheckRounds trOps roundPoly encodePoly bindState label numRounds (j + 1)
          tr2 (bindState state rj) (polys.push p) (rs.push rj)) := by
  rw [romProveSumcheckRounds]
  simp [hj]

private def sumcheckTranscriptFold {F Comm P : Type} [FieldModel F]
    (ops : CanonicalSqueezeOps F) (trOps : ROTranscriptOps F Comm)
    (encodePoly : P → Array F) (label : String)
    (polys : Array P) (defaultPoly : P) (rs : Array F)
    (js : List Nat) (trStart : ROTranscript) :
    StateT Sha256ROSpec.QueryCache ProbComp ROTranscript :=
  js.foldlM (fun trCur idx => do
    let p := polys.getD idx defaultPoly
    let rL := Sumcheck.roundLabel label idx
    let trA := trOps.absorbScalarArray trCur rL (encodePoly p)
    programTranscriptSqueeze ops.modLimbs ops.toLimbs false trA rL (rs.getD idx 0)) trStart

private theorem romProveSumcheckRounds_cps {F Comm P S β : Type} [FieldModel F]
    [SampleableType F] [SampleableType Fˣ]
    (ops : CanonicalSqueezeOps F) (trOps : ROTranscriptOps F Comm)
    (hTrOps : CanonicalTranscriptOps F Comm ops trOps)
    (roundPoly : S → Nat → P) (encodePoly : P → Array F) (bindState : S → F → S)
    (label : String) (defaultPoly : P) (numRounds j : Nat) (hj : j ≤ numRounds)
    (tr : ROTranscript) (state : S) (polys : Array P) (rs : Array F)
    (hPolys : polys.size = j) (hRs : rs.size = j)
    (baseCache : Sha256ROSpec.QueryCache) {Q₁ : Nat}
    (hBase : {q : ByteArray | baseCache q ≠ none}.encard ≤ (Q₁ : ℕ∞))
    (initQs : Finset ByteArray) (usedSeeds ratchetedSeeds : Finset Digest32)
    (cache : Sha256ROSpec.QueryCache)
    (hInv : ProgInv baseCache initQs usedSeeds ratchetedSeeds cache)
    (hSafe : TrSafe baseCache initQs usedSeeds ratchetedSeeds tr)
    (contReal : Array P × Array F × S × ROTranscript → OracleComp Sha256ROSpec β)
    (contProg : Array P × Array F × S × ROTranscript → Sha256ROSpec.QueryCache →
      ProbComp (β × Sha256ROSpec.QueryCache))
    (εCont : ℝ≥0∞)
    (hCont : ∀ (res : Array P × Array F × S × ROTranscript) (cache' : Sha256ROSpec.QueryCache)
        (initQs' : Finset ByteArray) (usedSeeds' ratchetedSeeds' : Finset Digest32),
        ProgInv baseCache initQs' usedSeeds' ratchetedSeeds' cache' →
        TrSafe baseCache initQs' usedSeeds' ratchetedSeeds' res.2.2.2 →
        usedSeeds'.card = usedSeeds.card + (numRounds - j) →
        (∀ q ∈ initQs', q ∈ initQs ∨
          (tr.buf.data[0]! = transcriptTagInit ∧ 0 < q.size ∧ q.extract 0 tr.buf.size = tr.buf)) →
        (tr.buf.data[0]! ≠ transcriptTagInit → res.2.2.2.buf.data[0]! ≠ transcriptTagInit) →
        res.2.1.size = numRounds →
        discreteETVDist
          ((simulateQ Sha256ROSpec.randomOracle (contReal res)).run cache')
          (contProg res cache') ≤ εCont) :
    let m := numRounds - j
    discreteETVDist
      ((simulateQ Sha256ROSpec.randomOracle
        (romProveSumcheckRounds trOps roundPoly encodePoly bindState label numRounds j tr state polys rs >>=
          contReal)).run cache)
      (do
        let rsTail ← SampleableType.vector F m
        let rsFull := rs ++ rsTail.toArray
        let (finalPolys, finalState) :=
          evalSumcheckRoundsAtChallenges roundPoly bindState numRounds j rsFull state polys
        let (trFinal, cacheFinal) ← (sumcheckTranscriptFold ops trOps encodePoly label
          finalPolys defaultPoly rsFull (List.range' j m) tr).run cache
        contProg (finalPolys, rsFull, finalState, trFinal) cacheFinal) ≤
      collisionSum Q₁ usedSeeds.card m + (m : ℝ≥0∞) * squeezeTailBound + εCont := by
  intro m
  obtain ⟨m', hm'⟩ := Nat.exists_eq_add_of_le hj
  have hm_eq : m = m' := by dsimp only [m]; omega
  rw [hm_eq]
  induction m' generalizing j tr state polys rs initQs usedSeeds ratchetedSeeds cache with
  | zero =>
    have hnj : ¬ j < numRounds := by omega
    rw [romProveSumcheckRounds_ge _ _ _ _ _ _ _ hnj]
    simp only [pure_bind, collisionSum_zero, Nat.cast_zero, zero_mul, zero_add]
    have hprog :
        (do
          let rsTail ← SampleableType.vector F 0
          let rsFull := rs ++ rsTail.toArray
          let (finalPolys, finalState) :=
            evalSumcheckRoundsAtChallenges roundPoly bindState numRounds j rsFull state polys
          let (trFinal, cacheFinal) ← (sumcheckTranscriptFold ops trOps encodePoly label
            finalPolys defaultPoly rsFull (List.range' j 0) tr).run cache
          contProg (finalPolys, rsFull, finalState, trFinal) cacheFinal) =ᵈ
          contProg (polys, rs, state, tr) cache := by
      refine ((vector_zero_evalDistEq F).bind_left _).trans ?_
      simp only [pure_bind, Array.append_empty,
        evalSumcheckRoundsAtChallenges_ge _ _ _ _ hnj, List.range'_zero, sumcheckTranscriptFold,
        List.foldlM_nil, StateT.run_pure]
      exact EvalDistEq.refl _
    have htri := discreteETVDist_triangle
      ((simulateQ Sha256ROSpec.randomOracle (contReal (polys, rs, state, tr))).run cache)
      (contProg (polys, rs, state, tr) cache)
      (do
        let rsTail ← SampleableType.vector F 0
        let rsFull := rs ++ rsTail.toArray
        let (finalPolys, finalState) :=
          evalSumcheckRoundsAtChallenges roundPoly bindState numRounds j rsFull state polys
        let (trFinal, cacheFinal) ← (sumcheckTranscriptFold ops trOps encodePoly label
          finalPolys defaultPoly rsFull (List.range' j 0) tr).run cache
        contProg (finalPolys, rsFull, finalState, trFinal) cacheFinal)
    rw [discreteETVDist_eq_zero_of_evalDistEq hprog.symm, add_zero] at htri
    exact htri.trans (hCont (polys, rs, state, tr) cache initQs usedSeeds ratchetedSeeds hInv hSafe
      (by omega) (fun _ h => Or.inl h) id (by dsimp only; omega))
  | succ k ih =>
    have hlt : j < numRounds := by omega
    rw [romProveSumcheckRounds_lt _ _ _ _ _ _ _ hlt]
    dsimp only
    rw [bind_assoc]
    let p := roundPoly state (2 ^ (numRounds - 1 - j))
    let rLabel := Sumcheck.roundLabel label j
    let tr1 := trOps.absorbScalarArray tr rLabel (encodePoly p)
    obtain ⟨item, hitem⟩ := hTrOps.absorbScalarArray_buf tr rLabel (encodePoly p)
    have hSafe1 : TrSafe baseCache initQs usedSeeds ratchetedSeeds tr1 := by
      simpa [tr1, hitem] using trSafe_absorbItem hSafe item
    have htr_pos := trSafe_buf_size_pos hSafe
    have htr1_b0 : tr1.buf.data[0]! = tr.buf.data[0]! := by
      rw [show tr1 = tr.absorbItem item from hitem, ROTranscript.absorbItem,
        byteArray_append_byte0 htr_pos]
    let progLoop : F × ROTranscript → Sha256ROSpec.QueryCache → ProbComp (β × Sha256ROSpec.QueryCache) :=
      fun ⟨rj, tr2⟩ cache2 => do
        let rsTail ← SampleableType.vector F k
        let rsFull := (rs.push rj) ++ rsTail.toArray
        let (finalPolys, finalState) :=
          evalSumcheckRoundsAtChallenges roundPoly bindState numRounds (j + 1)
            rsFull (bindState state rj) (polys.push p)
        let (trFinal, cacheFinal) ← (sumcheckTranscriptFold ops trOps encodePoly label
          finalPolys defaultPoly rsFull (List.range' (j + 1) k) tr2).run cache2
        contProg (finalPolys, rsFull, finalState, trFinal) cacheFinal
    have hsq := squeezeStep_cps ops trOps hTrOps false tr1 rLabel baseCache hBase
      initQs usedSeeds ratchetedSeeds cache hInv hSafe1
      (fun ⟨rj, tr2⟩ => romProveSumcheckRounds trOps roundPoly encodePoly bindState
        label numRounds (j + 1) tr2 (bindState state rj) (polys.push p) (rs.push rj) >>= contReal)
      progLoop (collisionSum Q₁ (usedSeeds.card + 1) k + (k : ℝ≥0∞) * squeezeTailBound + εCont)
      (fun rj tr2 cache2 initQs2 usedSeeds2 ratchetedSeeds2 _ hInv2 hSafe2 hcard2 hinit2 hbt2 => by
        dsimp only [progLoop]
        have hih := ih (j + 1) (by omega) tr2 (bindState state rj) (polys.push p) (rs.push rj)
          (by rw [Array.size_push, hPolys]) (by rw [Array.size_push, hRs])
          initQs2 usedSeeds2 ratchetedSeeds2 cache2 hInv2 hSafe2
          (fun res cacheFinal initQsFinal usedSeedsFinal ratchetedSeedsFinal hInvF hSafeF hcardF hinitF hbtF hrszF => by
            refine hCont res cacheFinal initQsFinal usedSeedsFinal ratchetedSeedsFinal hInvF hSafeF
              (by rw [hcardF, hcard2]; omega) (fun q hq => ?_) (fun _ => hbtF hbt2) hrszF
            rcases hinitF q hq with hq2 | ⟨hb2, _⟩
            · rcases hinit2 q hq2 with hqi | ⟨hb1, hqsz, hqext⟩
              · exact Or.inl hqi
              · refine Or.inr ⟨htr1_b0 ▸ hb1, hqsz, ?_⟩
                have hsz_le : tr.buf.size ≤ tr1.buf.size := by
                  rw [show tr1 = tr.absorbItem item from hitem, ROTranscript.absorbItem,
                    ByteArray.size_append]
                  omega
                have hq1_ge : tr1.buf.size ≤ q.size := by
                  rw [← hqext]; rw [ByteArray.size_extract]; exact min_le_right _ _
                rw [byteArray_extract_zero_eq_of_le hsz_le hq1_ge hqext]
                rw [show tr1 = tr.absorbItem item from hitem, ROTranscript.absorbItem]
                exact byteArray_extract_zero_append tr.buf item.encodeBytes
            · exact absurd hb2 hbt2)
          (by omega)
        rw [hcard2] at hih
        simpa [show numRounds - (j + 1) = k by omega] using hih)
    have hprogEq :
        (do
          let rj ← idealChallenge F false
          let (tr2, cache2) ← programTranscriptSqueeze ops.modLimbs ops.toLimbs false tr1 rLabel rj cache
          progLoop (rj, tr2) cache2) =ᵈ
        (do
          let rsTail ← SampleableType.vector F (k + 1)
          let rsFull := rs ++ rsTail.toArray
          let (finalPolys, finalState) :=
            evalSumcheckRoundsAtChallenges roundPoly bindState numRounds j rsFull state polys
          let (trFinal, cacheFinal) ← (sumcheckTranscriptFold ops trOps encodePoly label
            finalPolys defaultPoly rsFull (List.range' j (k + 1)) tr).run cache
          contProg (finalPolys, rsFull, finalState, trFinal) cacheFinal) := by
      have hL :
          (do
            let rj ← idealChallenge F false
            let (tr2, cache2) ← programTranscriptSqueeze ops.modLimbs ops.toLimbs false tr1 rLabel rj cache
            progLoop (rj, tr2) cache2) =ᵈ
          (do
            let rj ← $ᵗ F
            let rsTail ← SampleableType.vector F k
            let rsFull := rs ++ (vectorCons rj rsTail).toArray
            let (finalPolys, finalState) :=
              evalSumcheckRoundsAtChallenges roundPoly bindState numRounds (j + 1)
                rsFull (bindState state rj) (polys.push p)
            let (tr2, cache2) ← (programTranscriptSqueeze ops.modLimbs ops.toLimbs false tr1 rLabel rj).run cache
            let (trFinal, cacheFinal) ← (sumcheckTranscriptFold ops trOps encodePoly label
              finalPolys defaultPoly rsFull (List.range' (j + 1) k) tr2).run cache2
            contProg (finalPolys, rsFull, finalState, trFinal) cacheFinal) := by
        refine EvalDistEq.bind_right ($ᵗ F) fun rj => ?_
        dsimp only [progLoop]
        have hswap := EvalDistEq.bind_bind_swap
          ((programTranscriptSqueeze ops.modLimbs ops.toLimbs false tr1 rLabel rj).run cache)
          (SampleableType.vector F k)
          (fun p2 rsTail =>
            let rsFull := rs.push rj ++ rsTail.toArray
            let res := evalSumcheckRoundsAtChallenges roundPoly bindState numRounds (j + 1)
              rsFull (bindState state rj) (polys.push p)
            do
              let pF ← (sumcheckTranscriptFold ops trOps encodePoly label
                res.1 defaultPoly rsFull (List.range' (j + 1) k) p2.1).run p2.2
              contProg (res.1, rsFull, res.2, pF.1) pF.2)
        refine hswap.trans ?_
        refine EvalDistEq.bind_right (SampleableType.vector F k) fun rsTail => ?_
        refine EvalDistEq.bind_right _ fun ⟨tr2, cache2⟩ => ?_
        have hrsEq : rs.push rj ++ rsTail.toArray = rs ++ (vectorCons rj rsTail).toArray := by
          rw [vectorCons_toArray, Array.push_eq_append, Array.append_assoc]
        simp only [hrsEq]
        exact EvalDistEq.refl _
      have hR :
          (do
            let rsRem ← SampleableType.vector F (k + 1)
            let rsFull := rs ++ rsRem.toArray
            let (finalPolys, finalState) :=
              evalSumcheckRoundsAtChallenges roundPoly bindState numRounds j rsFull state polys
            let (trFinal, cacheFinal) ← (sumcheckTranscriptFold ops trOps encodePoly label
              finalPolys defaultPoly rsFull (List.range' j (k + 1)) tr).run cache
            contProg (finalPolys, rsFull, finalState, trFinal) cacheFinal) =ᵈ
          (do
            let rj ← $ᵗ F
            let rsTail ← SampleableType.vector F k
            let rsFull := rs ++ (vectorCons rj rsTail).toArray
            let (finalPolys, finalState) :=
              evalSumcheckRoundsAtChallenges roundPoly bindState numRounds (j + 1)
                rsFull (bindState state rj) (polys.push p)
            let (tr2, cache2) ← (programTranscriptSqueeze ops.modLimbs ops.toLimbs false tr1 rLabel rj).run cache
            let (trFinal, cacheFinal) ← (sumcheckTranscriptFold ops trOps encodePoly label
              finalPolys defaultPoly rsFull (List.range' (j + 1) k) tr2).run cache2
            contProg (finalPolys, rsFull, finalState, trFinal) cacheFinal) := by
        refine ((vector_cons_evalDistEq F k).bind_left _).trans ?_
        simp only [seq_eq_bind_map, map_eq_bind_pure_comp, Function.comp_apply, bind_assoc, pure_bind]
        refine EvalDistEq.bind_right ($ᵗ F) fun rj => ?_
        refine EvalDistEq.bind_right (SampleableType.vector F k) fun rsTail => ?_
        set rsFull := rs ++ (vectorCons rj rsTail).toArray
        have hrs_j : rsFull.getD j 0 = rj := by
          dsimp only [rsFull]
          rw [vectorCons_toArray, ← hRs]
          exact array_append_cons_getD rs rsTail.toArray rj 0
        have heval : evalSumcheckRoundsAtChallenges roundPoly bindState numRounds j rsFull state polys =
            evalSumcheckRoundsAtChallenges roundPoly bindState numRounds (j + 1)
              rsFull (bindState state rj) (polys.push p) := by
          rw [evalSumcheckRoundsAtChallenges_step _ _ _ _ hlt, hrs_j]
        have hpoly_j : (evalSumcheckRoundsAtChallenges roundPoly bindState numRounds (j + 1)
              rsFull (bindState state rj) (polys.push p)).1.getD j defaultPoly = p := by
          have hj_lt : j < (polys.push p).size := by simp [hPolys]
          rw [evalSumcheckRoundsAtChallenges_getD_lt _ _ _ _ _ _ _ hj_lt defaultPoly, ← hPolys]
          exact array_push_getD_eq polys p defaultPoly
        simp only [heval]
        rw [List.range'_succ]
        unfold sumcheckTranscriptFold
        rw [List.foldlM_cons, StateT.run_bind]
        simp only [hpoly_j, hrs_j, rLabel, p, tr1]
        rw [bind_assoc]
      exact hL.trans hR.symm
    have htri := discreteETVDist_triangle
      ((simulateQ Sha256ROSpec.randomOracle
        (do
          let (rj, tr2) ← trOps.squeeze tr1 rLabel
          romProveSumcheckRounds trOps roundPoly encodePoly bindState label numRounds (j + 1)
            tr2 (bindState state rj) (polys.push p) (rs.push rj) >>= contReal)).run cache)
      (do
        let rj ← idealChallenge F false
        let (tr2, cache2) ← programTranscriptSqueeze ops.modLimbs ops.toLimbs false tr1 rLabel rj cache
        progLoop (rj, tr2) cache2)
      (do
        let rsTail ← SampleableType.vector F (k + 1)
        let rsFull := rs ++ rsTail.toArray
        let (finalPolys, finalState) :=
          evalSumcheckRoundsAtChallenges roundPoly bindState numRounds j rsFull state polys
        let (trFinal, cacheFinal) ← (sumcheckTranscriptFold ops trOps encodePoly label
          finalPolys defaultPoly rsFull (List.range' j (k + 1)) tr).run cache
        contProg (finalPolys, rsFull, finalState, trFinal) cacheFinal)
    rw [discreteETVDist_eq_zero_of_evalDistEq hprogEq, add_zero] at htri
    have hbound : ((Q₁ + usedSeeds.card : Nat) : ℝ≥0∞) / (2 ^ 256 : ℝ≥0∞) + squeezeTailBound +
        (collisionSum Q₁ (usedSeeds.card + 1) k + (k : ℝ≥0∞) * squeezeTailBound + εCont) =
        collisionSum Q₁ usedSeeds.card (k + 1) + ((k + 1 : Nat) : ℝ≥0∞) * squeezeTailBound + εCont := by
      rw [collisionSum_succ]
      push_cast
      ring
    exact htri.trans (hsq.trans (le_of_eq hbound))

private theorem realIPAInteractiveLoop_ge {Affine Jacobian Scalar : Type} [PrimeField Scalar]
    (ops : IPACurveOps Affine Jacobian Scalar) (uScaled ckH : Affine)
    (rand : IPARandomness Scalar) (us : Array Scalar) (k j : Nat) (hj : ¬ j < k)
    (aCur bCur : Array Scalar) (gCur : Array Affine) (rACur : Scalar) (ls rs : Array Affine) :
    realIPAInteractiveLoop ops uScaled ckH rand us k j aCur bCur gCur rACur ls rs =
      (ls, rs, aCur, bCur, gCur, rACur) := by
  rw [realIPAInteractiveLoop]; simp [hj]

private theorem realIPAInteractiveLoop_step {Affine Jacobian Scalar : Type} [PrimeField Scalar]
    (ops : IPACurveOps Affine Jacobian Scalar) (uScaled ckH : Affine)
    (rand : IPARandomness Scalar) (us : Array Scalar) (k j : Nat) (hj : j < k)
    (aCur bCur : Array Scalar) (gCur : Array Affine) (rACur : Scalar) (ls rs : Array Affine) :
    realIPAInteractiveLoop ops uScaled ckH rand us k j aCur bCur gCur rACur ls rs =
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
        (ls.push lj) (rs.push rj) := by
  rw [realIPAInteractiveLoop]; simp [hj]

private theorem foldGenHalves_size_of {Affine Jacobian Scalar : Type}
    (ops : IPACurveOps Affine Jacobian Scalar)
    (hbatch : ∀ js, (ops.batchToAffine js).size = js.size)
    (gL gR : Array Affine) (uInv u : Scalar) :
    (IPACore.foldGenHalves ops gL gR uInv u).size = min gL.size gR.size := by
  unfold IPACore.foldGenHalves
  rw [hbatch, BellaNova.Util.parallelMap_eq_ofFn, Array.size_ofFn]

private theorem realIPAInteractiveLoop_sizes {Affine Jacobian Scalar : Type} [PrimeField Scalar]
    (ops : IPACurveOps Affine Jacobian Scalar)
    (hbatch : ∀ js, (ops.batchToAffine js).size = js.size)
    (uScaled ckH : Affine)
    (rand : IPARandomness Scalar) (us : Array Scalar) (k j : Nat) (hj : j ≤ k)
    (aCur bCur : Array Scalar) (gCur : Array Affine) (rACur : Scalar) (ls rs : Array Affine)
    (ha : aCur.size = 2 ^ (k - j)) (hb : bCur.size = 2 ^ (k - j)) (hg : gCur.size = 2 ^ (k - j)) :
    let res := realIPAInteractiveLoop ops uScaled ckH rand us k j aCur bCur gCur rACur ls rs
    res.1.size = ls.size + (k - j) ∧
    res.2.1.size = rs.size + (k - j) ∧
    res.2.2.1.size = 1 ∧ res.2.2.2.1.size = 1 ∧ res.2.2.2.2.1.size = 1 := by
  obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le hj
  induction m generalizing j aCur bCur gCur rACur ls rs with
  | zero =>
    have hnj : ¬ j < k := by omega
    rw [realIPAInteractiveLoop_ge _ _ _ _ _ _ _ hnj]
    have hkm : k - j = 0 := by omega
    simp [hkm, ha, hb, hg]
  | succ m' ih =>
    have hlt : j < k := by omega
    have hpow : 2 ^ (k - j) = 2 * 2 ^ m' := by
      have : k - j = m' + 1 := by omega
      rw [this, Nat.pow_succ']
    have hhalf : aCur.size / 2 = 2 ^ m' := by rw [ha, hpow]; omega
    rw [realIPAInteractiveLoop_step _ _ _ _ _ _ _ hlt]
    dsimp only
    have haN : (IPACore.foldScalarHalves (aCur.extract 0 (aCur.size / 2))
        (aCur.extract (aCur.size / 2) (2 * (aCur.size / 2))) (us.getD j 1) (us.getD j 1)⁻¹).size =
        2 ^ (k - (j + 1)) := by
      rw [IPACore.foldScalarHalves_size, Array.size_extract, Array.size_extract, hhalf, ha, hpow]
      have h1 : min (2 ^ m') (2 * 2 ^ m') = 2 ^ m' := by omega
      have h2 : min (2 * 2 ^ m') (2 * 2 ^ m') - 2 ^ m' = 2 ^ m' := by omega
      rw [Nat.sub_zero, h1, h2, min_self, show k - (j + 1) = m' by omega]
    have hbN : (IPACore.foldScalarHalves (bCur.extract 0 (aCur.size / 2))
        (bCur.extract (aCur.size / 2) (2 * (aCur.size / 2))) (us.getD j 1)⁻¹ (us.getD j 1)).size =
        2 ^ (k - (j + 1)) := by
      rw [IPACore.foldScalarHalves_size, Array.size_extract, Array.size_extract, hhalf, hb, hpow]
      have h1 : min (2 ^ m') (2 * 2 ^ m') = 2 ^ m' := by omega
      have h2 : min (2 * 2 ^ m') (2 * 2 ^ m') - 2 ^ m' = 2 ^ m' := by omega
      rw [Nat.sub_zero, h1, h2, min_self, show k - (j + 1) = m' by omega]
    have hgN : (IPACore.foldGenHalves ops (gCur.extract 0 (aCur.size / 2))
        (gCur.extract (aCur.size / 2) (2 * (aCur.size / 2))) (us.getD j 1)⁻¹ (us.getD j 1)).size =
        2 ^ (k - (j + 1)) := by
      rw [foldGenHalves_size_of ops hbatch, Array.size_extract, Array.size_extract, hhalf, hg, hpow]
      have h1 : min (2 ^ m') (2 * 2 ^ m') = 2 ^ m' := by omega
      have h2 : min (2 * 2 ^ m') (2 * 2 ^ m') - 2 ^ m' = 2 ^ m' := by omega
      rw [Nat.sub_zero, h1, h2, min_self, show k - (j + 1) = m' by omega]
    refine ⟨(ih (j + 1) (by omega) _ _ _ _ _ _ haN hbN hgN (by omega)).1.trans (by simp; omega),
      (ih (j + 1) (by omega) _ _ _ _ _ _ haN hbN hgN (by omega)).2.1.trans (by simp; omega),
      (ih (j + 1) (by omega) _ _ _ _ _ _ haN hbN hgN (by omega)).2.2.1,
      (ih (j + 1) (by omega) _ _ _ _ _ _ haN hbN hgN (by omega)).2.2.2.1,
      (ih (j + 1) (by omega) _ _ _ _ _ _ haN hbN hgN (by omega)).2.2.2.2⟩

private theorem realIPAInteractiveLoop_ls_getD_lt {Affine Jacobian Scalar : Type} [PrimeField Scalar]
    (ops : IPACurveOps Affine Jacobian Scalar) (uScaled ckH : Affine)
    (rand : IPARandomness Scalar) (us : Array Scalar) (k j : Nat)
    (aCur bCur : Array Scalar) (gCur : Array Affine) (rACur : Scalar) (ls rs : Array Affine)
    {idx : Nat} (hidx : idx < ls.size) :
    (realIPAInteractiveLoop ops uScaled ckH rand us k j aCur bCur gCur rACur ls rs).1.getD idx
        ops.affineInf = ls.getD idx ops.affineInf := by
  by_cases hj : j ≤ k
  · obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le hj
    induction m generalizing j aCur bCur gCur rACur ls rs with
    | zero =>
      have hnj : ¬ j < k := by omega
      rw [realIPAInteractiveLoop_ge _ _ _ _ _ _ _ hnj]
    | succ m ih =>
      have hlt : j < k := by omega
      rw [realIPAInteractiveLoop_step _ _ _ _ _ _ _ hlt]
      dsimp only
      rw [ih (j + 1) _ _ _ _ _ _ (by simp [Array.size_push]; omega) (by omega) (by omega)]
      exact array_push_getD_lt _ _ _ hidx
  · rw [realIPAInteractiveLoop_ge _ _ _ _ _ _ _ (by omega)]

private theorem realIPAInteractiveLoop_rs_getD_lt {Affine Jacobian Scalar : Type} [PrimeField Scalar]
    (ops : IPACurveOps Affine Jacobian Scalar) (uScaled ckH : Affine)
    (rand : IPARandomness Scalar) (us : Array Scalar) (k j : Nat)
    (aCur bCur : Array Scalar) (gCur : Array Affine) (rACur : Scalar) (ls rs : Array Affine)
    {idx : Nat} (hidx : idx < rs.size) :
    (realIPAInteractiveLoop ops uScaled ckH rand us k j aCur bCur gCur rACur ls rs).2.1.getD idx
        ops.affineInf = rs.getD idx ops.affineInf := by
  by_cases hj : j ≤ k
  · obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le hj
    induction m generalizing j aCur bCur gCur rACur ls rs with
    | zero =>
      have hnj : ¬ j < k := by omega
      rw [realIPAInteractiveLoop_ge _ _ _ _ _ _ _ hnj]
    | succ m ih =>
      have hlt : j < k := by omega
      rw [realIPAInteractiveLoop_step _ _ _ _ _ _ _ hlt]
      dsimp only
      rw [ih (j + 1) _ _ _ _ _ _ (by simp [Array.size_push]; omega) (by omega) (by omega)]
      exact array_push_getD_lt _ _ _ hidx
  · rw [realIPAInteractiveLoop_ge _ _ _ _ _ _ _ (by omega)]

private theorem romProveIPARounds_ge {Affine Jacobian Scalar : Type} [PrimeField Scalar]
    (ops : IPACurveOps Affine Jacobian Scalar) (trOps : ROTranscriptOps Scalar Affine)
    (uScaled ckH : Affine) (rand : IPARandomness Scalar) (k j : Nat) (hj : ¬ j < k)
    (tr : ROTranscript) (aCur bCur : Array Scalar) (gCur : Array Affine) (rACur : Scalar)
    (ls rs : Array Affine) :
    romProveIPARounds ops trOps uScaled ckH rand k j tr aCur bCur gCur rACur ls rs =
      pure (.ok (ls, rs, aCur, bCur, gCur, rACur, tr)) := by
  rw [romProveIPARounds]; simp [hj]

private theorem romProveIPARounds_lt {Affine Jacobian Scalar : Type} [PrimeField Scalar]
    {ops : IPACurveOps Affine Jacobian Scalar} {trOps : ROTranscriptOps Scalar Affine}
    {uScaled ckH : Affine} {rand : IPARandomness Scalar} {k j : Nat} (hj : j < k)
    {tr : ROTranscript} {aCur bCur : Array Scalar} {gCur : Array Affine} {rACur : Scalar}
    {ls rs : Array Affine}
    (ha : aCur.size = 2 ^ (k - j)) (hb : bCur.size = 2 ^ (k - j)) (hg : gCur.size = 2 ^ (k - j)) :
    romProveIPARounds ops trOps uScaled ckH rand k j tr aCur bCur gCur rACur ls rs =
      (let half := aCur.size / 2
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
      let tr2 := trOps.absorbPoint (trOps.absorbPoint tr "ipa_L" lj) "ipa_R" rj
      do
        let (uj, tr3) ← trOps.squeezeNonZero tr2 "ipa_round"
        if uj == 0 then return .error "romProveIPARounds: zero challenge"
        let uInvj := uj⁻¹
        romProveIPARounds ops trOps uScaled ckH rand k (j + 1) tr3
          (IPACore.foldScalarHalves aL aR uj uInvj)
          (IPACore.foldScalarHalves bL bR uInvj uj)
          (IPACore.foldGenHalves ops gL gR uInvj uj)
          (rACur + (uj * uj) * rLj + (uInvj * uInvj) * rRj)
          (ls.push lj) (rs.push rj)) := by
  have hpow : 2 ^ (k - j) = 2 * 2 ^ (k - j - 1) := by
    conv_lhs => rw [show k - j = (k - j - 1) + 1 by omega, Nat.pow_succ']
  have hhalf : aCur.size / 2 = 2 ^ (k - j - 1) := by rw [ha, hpow]; omega
  have hpos : 0 < aCur.size / 2 := by rw [hhalf]; exact Nat.pow_pos (by decide)
  have ha2 : aCur.size = 2 * (aCur.size / 2) := by rw [hhalf, ha, hpow]
  have hb2 : bCur.size = 2 * (aCur.size / 2) := by rw [hhalf, hb, hpow]
  have hg2 : gCur.size = 2 * (aCur.size / 2) := by rw [hhalf, hg, hpow]
  have hcond : (aCur.size / 2 == 0 || aCur.size != 2 * (aCur.size / 2) ||
      bCur.size != 2 * (aCur.size / 2) || gCur.size != 2 * (aCur.size / 2)) = false := by
    have hneq : (aCur.size / 2 == 0) = false := beq_false_of_ne (Nat.ne_of_gt hpos)
    have h2a : (aCur.size != 2 * (aCur.size / 2)) = false := by
      conv_lhs => rhs; rw [← ha2]
      exact bne_self_eq_false _
    have h2b : (bCur.size != 2 * (aCur.size / 2)) = false := by
      rw [← hb2]; exact bne_self_eq_false _
    have h2g : (gCur.size != 2 * (aCur.size / 2)) = false := by
      rw [← hg2]; exact bne_self_eq_false _
    rw [hneq, h2a, h2b, h2g]
    rfl
  rw [romProveIPARounds]
  simp only [hj, ↓reduceDIte, hcond, Bool.false_eq_true, ↓reduceIte]

private def ipaRoundsTranscriptFold {F Comm : Type} [FieldModel F]
    (ops : CanonicalSqueezeOps F) (trOps : ROTranscriptOps F Comm)
    (inf : Comm) (ls rs : Array Comm) (us : Array F)
    (js : List Nat) (trStart : ROTranscript) :
    StateT Sha256ROSpec.QueryCache ProbComp ROTranscript :=
  js.foldlM (fun trCur idx => do
    let lj := ls.getD idx inf
    let rj := rs.getD idx inf
    let trA := trOps.absorbPoint (trOps.absorbPoint trCur "ipa_L" lj) "ipa_R" rj
    programTranscriptSqueeze ops.modLimbs ops.toLimbs true trA "ipa_round" (us.getD idx 1)) trStart

private theorem romProveIPARounds_cps {F Comm Jac β : Type} [FieldModel F]
    [SampleableType F] [SampleableType Fˣ]
    (ops : CanonicalSqueezeOps F) (trOps : ROTranscriptOps F Comm)
    (hTrOps : CanonicalTranscriptOps F Comm ops trOps)
    (ipaOps : IPACurveOps Comm Jac F)
    (hbatch : ∀ js, (ipaOps.batchToAffine js).size = js.size)
    (uScaled ckH : Comm) (rand : IPARandomness F) (k j : Nat) (hj : j ≤ k)
    (tr : ROTranscript) (aCur bCur : Array F) (gCur : Array Comm) (rACur : F)
    (ls rs : Array Comm) (us : Array F)
    (ha : aCur.size = 2 ^ (k - j)) (hb : bCur.size = 2 ^ (k - j)) (hg : gCur.size = 2 ^ (k - j))
    (hls : ls.size = j) (hrs : rs.size = j) (hus : us.size = j)
    (baseCache : Sha256ROSpec.QueryCache) {Q₁ : Nat}
    (hBase : {q : ByteArray | baseCache q ≠ none}.encard ≤ (Q₁ : ℕ∞))
    (initQs : Finset ByteArray) (usedSeeds ratchetedSeeds : Finset Digest32)
    (cache : Sha256ROSpec.QueryCache)
    (hInv : ProgInv baseCache initQs usedSeeds ratchetedSeeds cache)
    (hSafe : TrSafe baseCache initQs usedSeeds ratchetedSeeds tr)
    (errVal : β)
    (contReal : Array Comm × Array Comm × Array F × Array F × Array Comm × F × ROTranscript →
      OracleComp Sha256ROSpec β)
    (contProg : Array Comm × Array Comm × Array F × Array F × Array Comm × F × ROTranscript →
      Sha256ROSpec.QueryCache → ProbComp (β × Sha256ROSpec.QueryCache))
    (εCont : ℝ≥0∞)
    (hCont : ∀ (res : Array Comm × Array Comm × Array F × Array F × Array Comm × F × ROTranscript)
        (cache' : Sha256ROSpec.QueryCache)
        (initQs' : Finset ByteArray) (usedSeeds' ratchetedSeeds' : Finset Digest32),
        ProgInv baseCache initQs' usedSeeds' ratchetedSeeds' cache' →
        TrSafe baseCache initQs' usedSeeds' ratchetedSeeds' res.2.2.2.2.2.2 →
        usedSeeds'.card = usedSeeds.card + (k - j) →
        (∀ q ∈ initQs', q ∈ initQs ∨
          (tr.buf.data[0]! = transcriptTagInit ∧ 0 < q.size ∧ q.extract 0 tr.buf.size = tr.buf)) →
        (tr.buf.data[0]! ≠ transcriptTagInit → res.2.2.2.2.2.2.buf.data[0]! ≠ transcriptTagInit) →
        res.2.2.1.size = 1 → res.2.2.2.1.size = 1 → res.2.2.2.2.1.size = 1 →
        discreteETVDist
          ((simulateQ Sha256ROSpec.randomOracle (contReal res)).run cache')
          (contProg res cache') ≤ εCont) :
    let m := k - j
    discreteETVDist
      ((simulateQ Sha256ROSpec.randomOracle
        (romProveIPARounds ipaOps trOps uScaled ckH rand k j tr aCur bCur gCur rACur ls rs >>=
          fun r => match r with | .ok res => contReal res | .error _ => pure errVal)).run cache)
      (do
        let usTail ← SampleableType.vector Fˣ m
        let usFull := us ++ (usTail.toArray.map Units.val)
        let (lsF, rsF, aF, bF, gF, rAF) :=
          realIPAInteractiveLoop ipaOps uScaled ckH rand usFull k j aCur bCur gCur rACur ls rs
        let (trFinal, cacheFinal) ← (ipaRoundsTranscriptFold ops trOps ipaOps.affineInf
          lsF rsF usFull (List.range' j m) tr).run cache
        contProg (lsF, rsF, aF, bF, gF, rAF, trFinal) cacheFinal) ≤
      collisionSum Q₁ usedSeeds.card m + (m : ℝ≥0∞) * squeezeTailBound + εCont := by
  intro m
  obtain ⟨m', hm'⟩ := Nat.exists_eq_add_of_le hj
  have hm_eq : m = m' := by dsimp only [m]; omega
  rw [hm_eq]
  induction m' generalizing j tr aCur bCur gCur rACur ls rs us initQs usedSeeds ratchetedSeeds cache with
  | zero =>
    have hnj : ¬ j < k := by omega
    rw [romProveIPARounds_ge _ _ _ _ _ _ _ hnj]
    simp only [pure_bind, collisionSum_zero, Nat.cast_zero, zero_mul, zero_add]
    have hkm : k - j = 0 := by omega
    rw [hkm, Nat.pow_zero] at ha hb hg
    have hprog :
        (do
          let usTail ← SampleableType.vector Fˣ 0
          let usFull := us ++ (usTail.toArray.map Units.val)
          let (lsF, rsF, aF, bF, gF, rAF) :=
            realIPAInteractiveLoop ipaOps uScaled ckH rand usFull k j aCur bCur gCur rACur ls rs
          let (trFinal, cacheFinal) ← (ipaRoundsTranscriptFold ops trOps ipaOps.affineInf
            lsF rsF usFull (List.range' j 0) tr).run cache
          contProg (lsF, rsF, aF, bF, gF, rAF, trFinal) cacheFinal) =ᵈ
          contProg (ls, rs, aCur, bCur, gCur, rACur, tr) cache := by
      refine ((vector_zero_evalDistEq Fˣ).bind_left _).trans ?_
      simp only [pure_bind,
        realIPAInteractiveLoop_ge _ _ _ _ _ _ _ hnj, List.range'_zero, ipaRoundsTranscriptFold,
        List.foldlM_nil, StateT.run_pure]
      exact EvalDistEq.refl _
    have htri := discreteETVDist_triangle
      ((simulateQ Sha256ROSpec.randomOracle (contReal (ls, rs, aCur, bCur, gCur, rACur, tr))).run cache)
      (contProg (ls, rs, aCur, bCur, gCur, rACur, tr) cache)
      (do
        let usTail ← SampleableType.vector Fˣ 0
        let usFull := us ++ (usTail.toArray.map Units.val)
        let (lsF, rsF, aF, bF, gF, rAF) :=
          realIPAInteractiveLoop ipaOps uScaled ckH rand usFull k j aCur bCur gCur rACur ls rs
        let (trFinal, cacheFinal) ← (ipaRoundsTranscriptFold ops trOps ipaOps.affineInf
          lsF rsF usFull (List.range' j 0) tr).run cache
        contProg (lsF, rsF, aF, bF, gF, rAF, trFinal) cacheFinal)
    rw [discreteETVDist_eq_zero_of_evalDistEq hprog.symm, add_zero] at htri
    exact htri.trans (hCont (ls, rs, aCur, bCur, gCur, rACur, tr) cache initQs usedSeeds ratchetedSeeds
      hInv hSafe (by omega) (fun _ h => Or.inl h) id ha hb hg)
  | succ k' ih =>
    have hlt : j < k := by omega
    rw [romProveIPARounds_lt hlt ha hb hg]
    dsimp only
    rw [bind_assoc]
    let half := aCur.size / 2
    let aL := aCur.extract 0 half; let aR := aCur.extract half (2 * half)
    let bL := bCur.extract 0 half; let bR := bCur.extract half (2 * half)
    let gL := gCur.extract 0 half; let gR := gCur.extract half (2 * half)
    let cL := MLE.innerProd aL bR; let cR := MLE.innerProd aR bL
    let rLj := rand.rL.getD j 0; let rRj := rand.rR.getD j 0
    let ljJ := ipaOps.jacAdd (ipaOps.jacAdd (ipaOps.msm gR aL) (ipaOps.affineScalarMul uScaled cL))
      (ipaOps.affineScalarMul ckH rLj)
    let rjJ := ipaOps.jacAdd (ipaOps.jacAdd (ipaOps.msm gL aR) (ipaOps.affineScalarMul uScaled cR))
      (ipaOps.affineScalarMul ckH rRj)
    let lrAff := ipaOps.batchToAffine #[ljJ, rjJ]
    let lj := lrAff.getD 0 ipaOps.affineInf; let rj := lrAff.getD 1 ipaOps.affineInf
    let tr1 := trOps.absorbPoint tr "ipa_L" lj
    let tr2 := trOps.absorbPoint tr1 "ipa_R" rj
    obtain ⟨item1, hitem1⟩ := hTrOps.absorbPoint_buf tr "ipa_L" lj
    obtain ⟨item2, hitem2⟩ := hTrOps.absorbPoint_buf tr1 "ipa_R" rj
    have hSafe1 : TrSafe baseCache initQs usedSeeds ratchetedSeeds tr1 := by
      simpa [tr1, hitem1] using trSafe_absorbItem hSafe item1
    have hSafe2 : TrSafe baseCache initQs usedSeeds ratchetedSeeds tr2 := by
      simpa [tr2, hitem2] using trSafe_absorbItem hSafe1 item2
    have htr_pos := trSafe_buf_size_pos hSafe
    have htr1_pos := trSafe_buf_size_pos hSafe1
    have htr2_b0 : tr2.buf.data[0]! = tr.buf.data[0]! := by
      rw [show tr2 = tr1.absorbItem item2 from hitem2, ROTranscript.absorbItem,
        byteArray_append_byte0 htr1_pos, show tr1 = tr.absorbItem item1 from hitem1,
        ROTranscript.absorbItem, byteArray_append_byte0 htr_pos]
    let progLoop : F × ROTranscript → Sha256ROSpec.QueryCache → ProbComp (β × Sha256ROSpec.QueryCache) :=
      fun ⟨uj, tr3⟩ cache3 => do
        let usTail ← SampleableType.vector Fˣ k'
        let usFull := (us.push uj) ++ (usTail.toArray.map Units.val)
        let uInvj := uj⁻¹
        let (lsF, rsF, aF, bF, gF, rAF) :=
          realIPAInteractiveLoop ipaOps uScaled ckH rand usFull k (j + 1)
            (IPACore.foldScalarHalves aL aR uj uInvj)
            (IPACore.foldScalarHalves bL bR uInvj uj)
            (IPACore.foldGenHalves ipaOps gL gR uInvj uj)
            (rACur + (uj * uj) * rLj + (uInvj * uInvj) * rRj)
            (ls.push lj) (rs.push rj)
        let (trFinal, cacheFinal) ← (ipaRoundsTranscriptFold ops trOps ipaOps.affineInf
          lsF rsF usFull (List.range' (j + 1) k') tr3).run cache3
        contProg (lsF, rsF, aF, bF, gF, rAF, trFinal) cacheFinal
    have hsq := squeezeStep_cps ops trOps hTrOps true tr2 "ipa_round" baseCache hBase
      initQs usedSeeds ratchetedSeeds cache hInv hSafe2
      (fun ⟨uj, tr3⟩ => do
        if uj == 0 then return errVal
        else
          let uInvj := uj⁻¹
          let r ← romProveIPARounds ipaOps trOps uScaled ckH rand k (j + 1) tr3
            (IPACore.foldScalarHalves aL aR uj uInvj)
            (IPACore.foldScalarHalves bL bR uInvj uj)
            (IPACore.foldGenHalves ipaOps gL gR uInvj uj)
            (rACur + (uj * uj) * rLj + (uInvj * uInvj) * rRj)
            (ls.push lj) (rs.push rj)
          match r with | .ok res => contReal res | .error _ => pure errVal)
      progLoop (collisionSum Q₁ (usedSeeds.card + 1) k' + (k' : ℝ≥0∞) * squeezeTailBound + εCont)
      (fun uj tr3 cache3 initQs3 usedSeeds3 ratchetedSeeds3 hnz hInv3 hSafe3 hcard3 hinit3 hbt3 => by
        dsimp only [progLoop]
        have hnz' : (uj == 0) = false := beq_false_of_ne (hnz rfl)
        simp only [hnz', Bool.false_eq_true, ↓reduceIte]
        have hpow : 2 ^ (k - j) = 2 * 2 ^ k' := by
          rw [show k - j = k' + 1 by omega, Nat.pow_succ']
        have hhalf : half = 2 ^ k' := by dsimp only [half]; rw [ha, hpow]; omega
        have h1 : min (2 ^ k') (2 * 2 ^ k') = 2 ^ k' := by omega
        have h2 : min (2 * 2 ^ k') (2 * 2 ^ k') - 2 ^ k' = 2 ^ k' := by omega
        have haN : (IPACore.foldScalarHalves aL aR uj uj⁻¹).size = 2 ^ (k - (j + 1)) := by
          dsimp only [aL, aR]
          rw [IPACore.foldScalarHalves_size, Array.size_extract, Array.size_extract, ha, hhalf, hpow,
            Nat.sub_zero, h1, h2, min_self, show k - (j + 1) = k' by omega]
        have hbN : (IPACore.foldScalarHalves bL bR uj⁻¹ uj).size = 2 ^ (k - (j + 1)) := by
          dsimp only [bL, bR]
          rw [IPACore.foldScalarHalves_size, Array.size_extract, Array.size_extract, hb, hhalf, hpow,
            Nat.sub_zero, h1, h2, min_self, show k - (j + 1) = k' by omega]
        have hgN : (IPACore.foldGenHalves ipaOps gL gR uj⁻¹ uj).size = 2 ^ (k - (j + 1)) := by
          dsimp only [gL, gR]
          rw [foldGenHalves_size_of ipaOps hbatch, Array.size_extract, Array.size_extract, hhalf, hg, hpow,
            Nat.sub_zero, h1, h2, min_self, show k - (j + 1) = k' by omega]
        have hih := ih (j + 1) (by omega) tr3
          (IPACore.foldScalarHalves aL aR uj uj⁻¹) (IPACore.foldScalarHalves bL bR uj⁻¹ uj)
          (IPACore.foldGenHalves ipaOps gL gR uj⁻¹ uj)
          (rACur + (uj * uj) * rLj + (uj⁻¹ * uj⁻¹) * rRj)
          (ls.push lj) (rs.push rj) (us.push uj)
          haN hbN hgN (by rw [Array.size_push, hls]) (by rw [Array.size_push, hrs]) (by rw [Array.size_push, hus])
          initQs3 usedSeeds3 ratchetedSeeds3 cache3 hInv3 hSafe3
          (fun res cacheFinal initQsFinal usedSeedsFinal ratchetedSeedsFinal hInvF hSafeF hcardF hinitF hbtF haF hbF hgF => by
            refine hCont res cacheFinal initQsFinal usedSeedsFinal ratchetedSeedsFinal hInvF hSafeF
              (by rw [hcardF, hcard3]; omega) (fun q hq => ?_) (fun _ => hbtF hbt3) haF hbF hgF
            rcases hinitF q hq with hq3 | ⟨hb3, _⟩
            · rcases hinit3 q hq3 with hqi | ⟨hb2, hqsz, hqext⟩
              · exact Or.inl hqi
              · refine Or.inr ⟨htr2_b0 ▸ hb2, hqsz, ?_⟩
                have hsz1 : tr.buf.size ≤ tr1.buf.size := by
                  rw [show tr1 = tr.absorbItem item1 from hitem1, ROTranscript.absorbItem,
                    ByteArray.size_append]
                  omega
                have hsz2 : tr1.buf.size ≤ tr2.buf.size := by
                  rw [show tr2 = tr1.absorbItem item2 from hitem2, ROTranscript.absorbItem,
                    ByteArray.size_append]
                  omega
                have hq2_ge : tr2.buf.size ≤ q.size := by
                  rw [← hqext, ByteArray.size_extract]; exact min_le_right _ _
                have hqext1 : q.extract 0 tr1.buf.size = tr1.buf := by
                  rw [byteArray_extract_zero_eq_of_le hsz2 hq2_ge hqext,
                    show tr2 = tr1.absorbItem item2 from hitem2, ROTranscript.absorbItem]
                  exact byteArray_extract_zero_append tr1.buf item2.encodeBytes
                have hq1_ge : tr1.buf.size ≤ q.size := le_trans hsz2 hq2_ge
                rw [byteArray_extract_zero_eq_of_le hsz1 hq1_ge hqext1,
                  show tr1 = tr.absorbItem item1 from hitem1, ROTranscript.absorbItem]
                exact byteArray_extract_zero_append tr.buf item1.encodeBytes
            · exact absurd hb3 hbt3)
          (by omega)
        rw [hcard3] at hih
        simpa [show k - (j + 1) = k' by omega] using hih)
    have hprogEq :
        (do
          let uj ← idealChallenge F true
          let (tr3, cache3) ← programTranscriptSqueeze ops.modLimbs ops.toLimbs true tr2 "ipa_round" uj cache
          progLoop (uj, tr3) cache3) =ᵈ
        (do
          let usTail ← SampleableType.vector Fˣ (k' + 1)
          let usFull := us ++ (usTail.toArray.map Units.val)
          let (lsF, rsF, aF, bF, gF, rAF) :=
            realIPAInteractiveLoop ipaOps uScaled ckH rand usFull k j aCur bCur gCur rACur ls rs
          let (trFinal, cacheFinal) ← (ipaRoundsTranscriptFold ops trOps ipaOps.affineInf
            lsF rsF usFull (List.range' j (k' + 1)) tr).run cache
          contProg (lsF, rsF, aF, bF, gF, rAF, trFinal) cacheFinal) := by
      have hL :
          (do
            let uj ← idealChallenge F true
            let (tr3, cache3) ← programTranscriptSqueeze ops.modLimbs ops.toLimbs true tr2 "ipa_round" uj cache
            progLoop (uj, tr3) cache3) =ᵈ
          (do
            let ujU ← $ᵗ Fˣ
            let usTail ← SampleableType.vector Fˣ k'
            let usFull := us ++ ((vectorCons ujU usTail).toArray.map Units.val)
            let uInvj := ujU.val⁻¹
            let (lsF, rsF, aF, bF, gF, rAF) :=
              realIPAInteractiveLoop ipaOps uScaled ckH rand usFull k (j + 1)
                (IPACore.foldScalarHalves aL aR ujU.val uInvj)
                (IPACore.foldScalarHalves bL bR uInvj ujU.val)
                (IPACore.foldGenHalves ipaOps gL gR uInvj ujU.val)
                (rACur + (ujU.val * ujU.val) * rLj + (uInvj * uInvj) * rRj)
                (ls.push lj) (rs.push rj)
            let (tr3, cache3) ← (programTranscriptSqueeze ops.modLimbs ops.toLimbs true tr2 "ipa_round" ujU.val).run cache
            let (trFinal, cacheFinal) ← (ipaRoundsTranscriptFold ops trOps ipaOps.affineInf
              lsF rsF usFull (List.range' (j + 1) k') tr3).run cache3
            contProg (lsF, rsF, aF, bF, gF, rAF, trFinal) cacheFinal) := by
        dsimp only [idealChallenge, progLoop]
        simp only [↓reduceIte, map_eq_bind_pure_comp, Function.comp_apply, bind_assoc, pure_bind]
        refine EvalDistEq.bind_right ($ᵗ Fˣ) fun ujU => ?_
        have hswap := EvalDistEq.bind_bind_swap
          ((programTranscriptSqueeze ops.modLimbs ops.toLimbs true tr2 "ipa_round" ujU.val).run cache)
          (SampleableType.vector Fˣ k')
          (fun p3 usTail =>
            let usFull := (us.push ujU.val) ++ (usTail.toArray.map Units.val)
            let uInvj := ujU.val⁻¹
            let res := realIPAInteractiveLoop ipaOps uScaled ckH rand usFull k (j + 1)
              (IPACore.foldScalarHalves aL aR ujU.val uInvj)
              (IPACore.foldScalarHalves bL bR uInvj ujU.val)
              (IPACore.foldGenHalves ipaOps gL gR uInvj ujU.val)
              (rACur + (ujU.val * ujU.val) * rLj + (uInvj * uInvj) * rRj)
              (ls.push lj) (rs.push rj)
            do
              let pF ← (ipaRoundsTranscriptFold ops trOps ipaOps.affineInf
                res.1 res.2.1 usFull (List.range' (j + 1) k') p3.1).run p3.2
              contProg (res.1, res.2.1, res.2.2.1, res.2.2.2.1, res.2.2.2.2.1, res.2.2.2.2.2, pF.1) pF.2)
        refine hswap.trans ?_
        refine EvalDistEq.bind_right (SampleableType.vector Fˣ k') fun usTail => ?_
        refine EvalDistEq.bind_right _ fun ⟨tr3, cache3⟩ => ?_
        have husEq : (us.push ujU.val) ++ (usTail.toArray.map Units.val) =
            us ++ ((vectorCons ujU usTail).toArray.map Units.val) := by
          rw [vectorCons_toArray, Array.map_append, Array.push_eq_append, Array.append_assoc]
          simp
        simp only [husEq]
        exact EvalDistEq.refl _
      have hR :
          (do
            let usRem ← SampleableType.vector Fˣ (k' + 1)
            let usFull := us ++ (usRem.toArray.map Units.val)
            let (lsF, rsF, aF, bF, gF, rAF) :=
              realIPAInteractiveLoop ipaOps uScaled ckH rand usFull k j aCur bCur gCur rACur ls rs
            let (trFinal, cacheFinal) ← (ipaRoundsTranscriptFold ops trOps ipaOps.affineInf
              lsF rsF usFull (List.range' j (k' + 1)) tr).run cache
            contProg (lsF, rsF, aF, bF, gF, rAF, trFinal) cacheFinal) =ᵈ
          (do
            let ujU ← $ᵗ Fˣ
            let usTail ← SampleableType.vector Fˣ k'
            let usFull := us ++ ((vectorCons ujU usTail).toArray.map Units.val)
            let uInvj := ujU.val⁻¹
            let (lsF, rsF, aF, bF, gF, rAF) :=
              realIPAInteractiveLoop ipaOps uScaled ckH rand usFull k (j + 1)
                (IPACore.foldScalarHalves aL aR ujU.val uInvj)
                (IPACore.foldScalarHalves bL bR uInvj ujU.val)
                (IPACore.foldGenHalves ipaOps gL gR uInvj ujU.val)
                (rACur + (ujU.val * ujU.val) * rLj + (uInvj * uInvj) * rRj)
                (ls.push lj) (rs.push rj)
            let (tr3, cache3) ← (programTranscriptSqueeze ops.modLimbs ops.toLimbs true tr2 "ipa_round" ujU.val).run cache
            let (trFinal, cacheFinal) ← (ipaRoundsTranscriptFold ops trOps ipaOps.affineInf
              lsF rsF usFull (List.range' (j + 1) k') tr3).run cache3
            contProg (lsF, rsF, aF, bF, gF, rAF, trFinal) cacheFinal) := by
        refine ((vector_cons_evalDistEq Fˣ k').bind_left _).trans ?_
        simp only [seq_eq_bind_map, map_eq_bind_pure_comp, Function.comp_apply, bind_assoc, pure_bind]
        refine EvalDistEq.bind_right ($ᵗ Fˣ) fun ujU => ?_
        refine EvalDistEq.bind_right (SampleableType.vector Fˣ k') fun usTail => ?_
        set usFull := us ++ ((vectorCons ujU usTail).toArray.map Units.val)
        have hus_j : usFull.getD j 1 = ujU.val := by
          dsimp only [usFull]
          rw [vectorCons_toArray, Array.map_append, List.map_toArray, List.map_cons, List.map_nil,
            ← hus]
          exact array_append_cons_getD us (usTail.toArray.map Units.val) ujU.val 1
        have heval : realIPAInteractiveLoop ipaOps uScaled ckH rand usFull k j aCur bCur gCur rACur ls rs =
            realIPAInteractiveLoop ipaOps uScaled ckH rand usFull k (j + 1)
              (IPACore.foldScalarHalves aL aR ujU.val ujU.val⁻¹)
              (IPACore.foldScalarHalves bL bR ujU.val⁻¹ ujU.val)
              (IPACore.foldGenHalves ipaOps gL gR ujU.val⁻¹ ujU.val)
              (rACur + (ujU.val * ujU.val) * rLj + (ujU.val⁻¹ * ujU.val⁻¹) * rRj)
              (ls.push lj) (rs.push rj) := by
          rw [realIPAInteractiveLoop_step _ _ _ _ _ _ _ hlt, hus_j]
        have hls_j : (realIPAInteractiveLoop ipaOps uScaled ckH rand usFull k (j + 1)
              (IPACore.foldScalarHalves aL aR ujU.val ujU.val⁻¹)
              (IPACore.foldScalarHalves bL bR ujU.val⁻¹ ujU.val)
              (IPACore.foldGenHalves ipaOps gL gR ujU.val⁻¹ ujU.val)
              (rACur + (ujU.val * ujU.val) * rLj + (ujU.val⁻¹ * ujU.val⁻¹) * rRj)
              (ls.push lj) (rs.push rj)).1.getD j ipaOps.affineInf = lj := by
          have hj_lt : j < (ls.push lj).size := by simp [hls]
          rw [realIPAInteractiveLoop_ls_getD_lt _ _ _ _ _ _ _ _ _ _ _ _ _ hj_lt, ← hls]
          exact array_push_getD_eq ls lj ipaOps.affineInf
        have hrs_j : (realIPAInteractiveLoop ipaOps uScaled ckH rand usFull k (j + 1)
              (IPACore.foldScalarHalves aL aR ujU.val ujU.val⁻¹)
              (IPACore.foldScalarHalves bL bR ujU.val⁻¹ ujU.val)
              (IPACore.foldGenHalves ipaOps gL gR ujU.val⁻¹ ujU.val)
              (rACur + (ujU.val * ujU.val) * rLj + (ujU.val⁻¹ * ujU.val⁻¹) * rRj)
              (ls.push lj) (rs.push rj)).2.1.getD j ipaOps.affineInf = rj := by
          have hj_lt : j < (rs.push rj).size := by simp [hrs]
          rw [realIPAInteractiveLoop_rs_getD_lt _ _ _ _ _ _ _ _ _ _ _ _ _ hj_lt, ← hrs]
          exact array_push_getD_eq rs rj ipaOps.affineInf
        simp only [heval]
        rw [List.range'_succ]
        unfold ipaRoundsTranscriptFold
        rw [List.foldlM_cons, StateT.run_bind]
        simp only [hls_j, hrs_j, hus_j, lj, rj, ljJ, rjJ, lrAff, cL, cR, rLj, rRj,
          aL, aR, bL, bR, gL, gR, half, tr1, tr2]
        rw [bind_assoc]
      exact hL.trans hR.symm
    have hbind :
        (trOps.squeezeNonZero tr2 "ipa_round" >>= fun x =>
          (if (x.1 == 0) = true then pure (Except.error "romProveIPARounds: zero challenge")
           else
             let uInvj := x.1⁻¹
             romProveIPARounds ipaOps trOps uScaled ckH rand k (j + 1) x.2
               (IPACore.foldScalarHalves aL aR x.1 uInvj)
               (IPACore.foldScalarHalves bL bR uInvj x.1)
               (IPACore.foldGenHalves ipaOps gL gR uInvj x.1)
               (rACur + (x.1 * x.1) * rLj + (uInvj * uInvj) * rRj)
               (ls.push lj) (rs.push rj)) >>= fun r =>
            match r with | .ok res => contReal res | .error _ => pure errVal) =
        (trOps.squeezeNonZero tr2 "ipa_round" >>= fun ⟨uj, tr3⟩ =>
          if uj == 0 then pure errVal
          else
            let uInvj := uj⁻¹
            romProveIPARounds ipaOps trOps uScaled ckH rand k (j + 1) tr3
              (IPACore.foldScalarHalves aL aR uj uInvj)
              (IPACore.foldScalarHalves bL bR uInvj uj)
              (IPACore.foldGenHalves ipaOps gL gR uInvj uj)
              (rACur + (uj * uj) * rLj + (uInvj * uInvj) * rRj)
              (ls.push lj) (rs.push rj) >>=
              fun r => match r with | .ok res => contReal res | .error _ => pure errVal) := by
      congr 1; funext ⟨uj, tr3⟩
      cases h0 : (uj == 0)
      · simp only [h0, Bool.false_eq_true, ↓reduceIte]
      · simp only [h0, ↓reduceIte, pure_bind]
    have hsq' :
        discreteETVDist
          ((simulateQ Sha256ROSpec.randomOracle
            (trOps.squeezeNonZero tr2 "ipa_round" >>= fun x =>
              (if (x.1 == 0) = true then pure (Except.error "romProveIPARounds: zero challenge")
               else
                 let uInvj := x.1⁻¹
                 romProveIPARounds ipaOps trOps uScaled ckH rand k (j + 1) x.2
                   (IPACore.foldScalarHalves aL aR x.1 uInvj)
                   (IPACore.foldScalarHalves bL bR uInvj x.1)
                   (IPACore.foldGenHalves ipaOps gL gR uInvj x.1)
                   (rACur + (x.1 * x.1) * rLj + (uInvj * uInvj) * rRj)
                   (ls.push lj) (rs.push rj)) >>= fun r =>
                match r with | .ok res => contReal res | .error _ => pure errVal)).run cache)
          (do
            let uj ← idealChallenge F true
            let (tr3, cache3) ← programTranscriptSqueeze ops.modLimbs ops.toLimbs true tr2 "ipa_round" uj cache
            progLoop (uj, tr3) cache3) ≤
        ((Q₁ + usedSeeds.card : Nat) : ℝ≥0∞) / (2 ^ 256 : ℝ≥0∞) + squeezeTailBound +
          (collisionSum Q₁ (usedSeeds.card + 1) k' + (k' : ℝ≥0∞) * squeezeTailBound + εCont) := by
      rw [hbind]
      exact hsq
    have htri := discreteETVDist_triangle
      ((simulateQ Sha256ROSpec.randomOracle
        (trOps.squeezeNonZero tr2 "ipa_round" >>= fun x =>
          (if (x.1 == 0) = true then pure (Except.error "romProveIPARounds: zero challenge")
           else
             let uInvj := x.1⁻¹
             romProveIPARounds ipaOps trOps uScaled ckH rand k (j + 1) x.2
               (IPACore.foldScalarHalves aL aR x.1 uInvj)
               (IPACore.foldScalarHalves bL bR uInvj x.1)
               (IPACore.foldGenHalves ipaOps gL gR uInvj x.1)
               (rACur + (x.1 * x.1) * rLj + (uInvj * uInvj) * rRj)
               (ls.push lj) (rs.push rj)) >>= fun r =>
            match r with | .ok res => contReal res | .error _ => pure errVal)).run cache)
      (do
        let uj ← idealChallenge F true
        let (tr3, cache3) ← programTranscriptSqueeze ops.modLimbs ops.toLimbs true tr2 "ipa_round" uj cache
        progLoop (uj, tr3) cache3)
      (do
        let usTail ← SampleableType.vector Fˣ (k' + 1)
        let usFull := us ++ (usTail.toArray.map Units.val)
        let (lsF, rsF, aF, bF, gF, rAF) :=
          realIPAInteractiveLoop ipaOps uScaled ckH rand usFull k j aCur bCur gCur rACur ls rs
        let (trFinal, cacheFinal) ← (ipaRoundsTranscriptFold ops trOps ipaOps.affineInf
          lsF rsF usFull (List.range' j (k' + 1)) tr).run cache
        contProg (lsF, rsF, aF, bF, gF, rAF, trFinal) cacheFinal)
    rw [discreteETVDist_eq_zero_of_evalDistEq hprogEq, add_zero] at htri
    have hbound : ((Q₁ + usedSeeds.card : Nat) : ℝ≥0∞) / (2 ^ 256 : ℝ≥0∞) + squeezeTailBound +
        (collisionSum Q₁ (usedSeeds.card + 1) k' + (k' : ℝ≥0∞) * squeezeTailBound + εCont) =
        collisionSum Q₁ usedSeeds.card (k' + 1) + ((k' + 1 : Nat) : ℝ≥0∞) * squeezeTailBound + εCont := by
      rw [collisionSum_succ]; push_cast; ring
    exact htri.trans (hsq'.trans (le_of_eq hbound))

private theorem array_ext_of_all_beq_zero {F : Type} [BEq F] [LawfulBEq F] [Zero F]
    {a : Array F} {n : Nat} (hsz : a.size = n) (hz : a.all (· == 0) = true) :
    a = Array.replicate n 0 := by
  have hall := (array_all_beq_zero_iff a).mp hz
  refine Array.ext (by simp [hsz]) fun i hi _ => ?_
  rw [hall i hi, Array.getElem_replicate]

private theorem sampleRandomSatisfyingRelaxed_eq_real
    {F Comm Jac CK StdInst RelInst G : Type}
    [FieldModel F] [TranscriptField F] [AddCommGroup G]
    [C : LawfulCommitmentCurve F Comm Jac CK StdInst RelInst G]
    [LawfulRNIFSCurve F Comm Jac CK StdInst RelInst G]
    (prefix_ : String) {ck : CK} (hKey : LawfulCommitmentKey (C := C) ck)
    (shape : R1CSShape F) (hwf : shape.isWellFormed = true)
    (hck : shape.minGenerators ≤ (C.ckGens ck).size)
    (hpub : 1 ≤ shape.numPub)
    (rnd : RandomRelaxedSeed F) (hW : rnd.W.size = shape.numAux) (hX : rnd.x.size = shape.numPub) :
    let zRand := R1CSShape.assembleRelaxed rnd.W rnd.u rnd.x
    let eRand := C.rnifsOps.computeRandE shape rnd.u zRand
    let uRand := C.rnifsOps.mkInst
      (C.commitBlindedAffine ck rnd.W rnd.rW) (C.commitBlindedAffine ck eRand rnd.rE) rnd.u rnd.x
    let wRand : RelaxedR1CSWitness F := ⟨rnd.W, eRand, rnd.rW, rnd.rE⟩
    RelaxedNIFSCore.sampleRandomSatisfyingRelaxed prefix_ C.rnifsOps shape ck rnd = .ok (uRand, wRand) ∧
      wRand.W.size = shape.numAux ∧ wRand.E.size = shape.numCons ∧
      (C.rnifsOps.instX uRand).size = shape.numPub := by
  intro zRand eRand uRand wRand
  have hRE_sz : eRand.size = shape.numCons := by
    dsimp only [eRand]
    rw [LawfulRNIFSCurve.computeRandE_eq, Array.size_ofFn]
  have hAuxLe : shape.numAux ≤ (C.ckGens ck).size := le_trans (Nat.le_max_left _ _) hck
  have hConsLe : shape.numCons ≤ (C.ckGens ck).size := le_trans (Nat.le_max_right _ _) hck
  have hdim : wRand.W.size = shape.numAux ∧ wRand.E.size = shape.numCons ∧
      (C.rnifsOps.instX uRand).size = shape.numPub :=
    ⟨hW, hRE_sz, by simp only [uRand, C.relX_mk, hX]⟩
  refine ⟨?_, hdim⟩
  unfold RelaxedNIFSCore.sampleRandomSatisfyingRelaxed
  rw [← C.ckGens_size ck]
  have hgt : ¬ shape.minGenerators > (C.ckGens ck).size := by omega
  simp only [hwf, Bool.not_true, Bool.false_eq_true, ↓reduceIte, hgt, bind, Except.bind]
  have hxEmpty : rnd.x.isEmpty = false := by
    unfold Array.isEmpty; simp [hX]; omega
  set isSizedZero := rnd.W.size == shape.numAux && rnd.x.size == shape.numPub &&
    rnd.u == 0 && rnd.rW == 0 && rnd.rE == 0 && rnd.W.all (· == 0) && rnd.x.all (· == 0)
  by_cases hsz : isSizedZero = true
  · have hcond : ((rnd.W.isEmpty && rnd.x.isEmpty && rnd.u == 0 && rnd.rW == 0 && rnd.rE == 0 &&
        rnd.rT == 0) || isSizedZero) = true := by simp [hsz]
    simp only [hcond, ↓reduceIte, pure, Except.pure, Except.ok.injEq]
    dsimp only [isSizedZero] at hsz
    simp only [Bool.and_eq_true, beq_iff_eq] at hsz
    rcases hsz with ⟨⟨⟨⟨⟨⟨_, _⟩, hu0⟩, hrW0⟩, hrE0⟩, hW0⟩, hX0⟩
    have hWrep := array_ext_of_all_beq_zero hW hW0
    have hXrep := array_ext_of_all_beq_zero hX hX0
    have hzAll : ∀ j (hj : j < zRand.size), zRand[j] = 0 := by
      intro j hj
      dsimp only [zRand, R1CSShape.assembleRelaxed] at hj ⊢
      rw [Array.getElem_append]
      split_ifs with hj1
      · rw [Array.getElem_push]
        split_ifs with hj2
        · simp only [hWrep, Array.getElem_replicate]
        · exact hu0
      · simp only [hXrep, Array.getElem_replicate]
    have hErep : eRand = Array.replicate shape.numCons 0 := by
      refine Array.ext (by simp [hRE_sz]) fun i hi _ => ?_
      dsimp only [eRand]
      simp only [LawfulRNIFSCurve.computeRandE_eq, Array.getElem_ofFn, Array.getElem_replicate,
        Row.eval_zero_of_forall _ hzAll, hu0, mul_zero, sub_zero]
    have hcW : C.commitBlindedAffine ck rnd.W rnd.rW = C.ipaOps.affineInf := by
      rw [hWrep, hrW0]; exact CommitmentModel.commitBlindedAffine_replicate_zero_zero hKey hAuxLe
    have hcE : C.commitBlindedAffine ck eRand rnd.rE = C.ipaOps.affineInf := by
      rw [hErep, hrE0]; exact CommitmentModel.commitBlindedAffine_replicate_zero_zero hKey hConsLe
    rw [C.defaultInst_eq]
    congr 1
    · dsimp only [uRand]; rw [hcW, hcE, hu0, hXrep]
    · dsimp only [wRand, RelaxedR1CSWitness.default]; rw [hWrep, hErep, hrW0, hrE0]
  · have hszF : isSizedZero = false := Bool.eq_false_iff.mpr hsz
    have hcond : ((rnd.W.isEmpty && rnd.x.isEmpty && rnd.u == 0 && rnd.rW == 0 && rnd.rE == 0 &&
        rnd.rT == 0) || isSizedZero) = false := by
      simp [hxEmpty, hszF]
    have hWne : (rnd.W.size != shape.numAux) = false := by simp [hW]
    have hXne : (rnd.x.size != shape.numPub) = false := by simp [hX]
    have hcW : C.rnifsOps.commitBlindedAffineChecked ck rnd.W rnd.rW =
        .ok (C.commitBlindedAffine ck rnd.W rnd.rW) :=
      (C.commitBlindedAffineChecked_iff ..).mpr ⟨hW ▸ hAuxLe, rfl⟩
    have hcE : C.rnifsOps.commitBlindedAffineChecked ck eRand rnd.rE =
        .ok (C.commitBlindedAffine ck eRand rnd.rE) :=
      (C.commitBlindedAffineChecked_iff ..).mpr ⟨hRE_sz ▸ hConsLe, rfl⟩
    have htask : (Task.spawn fun _ => C.rnifsOps.commitBlindedAffineChecked ck rnd.W rnd.rW).get =
        .ok (C.commitBlindedAffine ck rnd.W rnd.rW) := hcW
    simp only [hcond, hWne, hXne]
    dsimp only [bind, Except.bind, pure, Except.pure]
    rw [hcE]; dsimp only; rw [htask]; rfl

private theorem byteArray_extract_zero_self (a : ByteArray) : a.extract 0 a.size = a := by
  apply ByteArray.ext; apply Array.ext
  · simp
  · intro i hi1 hi2
    simp only [ByteArray.data_extract, Array.getElem_extract, Nat.zero_add]

private theorem trSafe_fold_absorb {baseCache : Sha256ROSpec.QueryCache}
    {initQs : Finset ByteArray} {usedSeeds ratchetedSeeds : Finset Digest32}
    {tr : ROTranscript} (hSafe : TrSafe baseCache initQs usedSeeds ratchetedSeeds tr)
    (items : List TranscriptItem) :
    let tr' := items.foldl ROTranscript.absorbItem tr
    TrSafe baseCache initQs usedSeeds ratchetedSeeds tr' ∧
      tr.buf.size ≤ tr'.buf.size ∧
      tr'.buf.data[0]! = tr.buf.data[0]! ∧
      tr'.buf.extract 0 tr.buf.size = tr.buf := by
  induction items generalizing tr with
  | nil =>
    exact ⟨hSafe, le_rfl, rfl, byteArray_extract_zero_self tr.buf⟩
  | cons item rest ih =>
    have h1 := trSafe_absorbItem hSafe item
    have hsz : 0 < tr.buf.size := trSafe_buf_size_pos hSafe
    have hle1 : tr.buf.size ≤ (tr.absorbItem item).buf.size := by
      rw [ROTranscript.absorbItem, ByteArray.size_append]; omega
    have hb1 : (tr.absorbItem item).buf.data[0]! = tr.buf.data[0]! := by
      rw [ROTranscript.absorbItem]; exact byteArray_append_byte0 hsz
    have hext1 : (tr.absorbItem item).buf.extract 0 tr.buf.size = tr.buf := by
      rw [ROTranscript.absorbItem]; exact byteArray_extract_zero_append _ _
    obtain ⟨hSafeR, hleR, hbR, hextR⟩ := ih h1
    refine ⟨hSafeR, le_trans hle1 hleR, hbR.trans hb1, ?_⟩
    dsimp only [List.foldl_cons] at hextR ⊢
    rw [byteArray_extract_zero_eq_of_le hle1 hleR hextR, hext1]

private theorem romProveRelaxedNIFS_cps {F Comm Jac CK StdInst RelInst G β : Type}
    [FieldModel F] [TranscriptField F] [AddCommGroup G]
    [C : LawfulCommitmentCurve F Comm Jac CK StdInst RelInst G]
    [LawfulRNIFSCurve F Comm Jac CK StdInst RelInst G]
    [SampleableType F] [SampleableType Fˣ]
    (ops : CanonicalSqueezeOps F) (trOps : ROTranscriptOps F Comm)
    (hTrOps : CanonicalTranscriptOps F Comm ops trOps)
    (shape : R1CSShape F) (ck : CK) (hKey : LawfulCommitmentKey (C := C) ck)
    (hwf : shape.isWellFormed = true) (hck : shape.minGenerators ≤ (C.ckGens ck).size)
    (tr : ROTranscript)
    (U1 : RelInst) (W1 : RelaxedR1CSWitness F)
    (hW1 : W1.W.size = shape.numAux) (hE1 : W1.E.size = shape.numCons)
    (hX1 : (C.rnifsOps.instX U1).size = shape.numPub)
    (U2 : RelInst) (W2 : RelaxedR1CSWitness F)
    (hW2 : W2.W.size = shape.numAux) (hE2 : W2.E.size = shape.numCons)
    (hX2 : (C.rnifsOps.instX U2).size = shape.numPub)
    (rT : F)
    (baseCache : Sha256ROSpec.QueryCache) {Q₁ : Nat}
    (hBase : {q : ByteArray | baseCache q ≠ none}.encard ≤ (Q₁ : ℕ∞))
    (initQs : Finset ByteArray) (usedSeeds ratchetedSeeds : Finset Digest32)
    (cache : Sha256ROSpec.QueryCache)
    (hInv : ProgInv baseCache initQs usedSeeds ratchetedSeeds cache)
    (hSafe : TrSafe baseCache initQs usedSeeds ratchetedSeeds tr)
    (errVal : β)
    (contReal : RelaxedNIFSProof RelInst Comm × RelInst × RelaxedR1CSWitness F × ROTranscript →
      OracleComp Sha256ROSpec β)
    (contProg : RelaxedNIFSProof RelInst Comm × RelInst × RelaxedR1CSWitness F × ROTranscript →
      Sha256ROSpec.QueryCache → ProbComp (β × Sha256ROSpec.QueryCache))
    (εCont : ℝ≥0∞)
    (hCont :
        let z1 := R1CSShape.assembleRelaxed W1.W (C.rnifsOps.instU U1) (C.rnifsOps.instX U1)
        let z2 := R1CSShape.assembleRelaxed W2.W (C.rnifsOps.instU U2) (C.rnifsOps.instX U2)
        let tVec := C.rnifsOps.computeCrossTermFast shape (C.rnifsOps.instU U1) (C.rnifsOps.instU U2) z1 z2
        let commT := C.commitBlindedAffine ck tVec rT
        ∀ (rho : F) (tr' : ROTranscript)
          (cache' : Sha256ROSpec.QueryCache)
          (initQs' : Finset ByteArray) (usedSeeds' ratchetedSeeds' : Finset Digest32),
          let res : RelaxedNIFSProof RelInst Comm × RelInst × RelaxedR1CSWitness F × ROTranscript :=
            ({ U2 := U2, commT := commT },
             RelaxedNIFSCore.foldInstance C.rnifsOps U1 U2 commT rho,
             RelaxedNIFSCore.foldWitness W1 W2 tVec rT rho, tr')
          ProgInv baseCache initQs' usedSeeds' ratchetedSeeds' cache' →
          TrSafe baseCache initQs' usedSeeds' ratchetedSeeds' tr' →
          usedSeeds'.card = usedSeeds.card + 1 →
          (∀ q ∈ initQs', q ∈ initQs ∨
            (tr.buf.data[0]! = transcriptTagInit ∧ 0 < q.size ∧ q.extract 0 tr.buf.size = tr.buf)) →
          tr'.buf.data[0]! ≠ transcriptTagInit →
          discreteETVDist
            ((simulateQ Sha256ROSpec.randomOracle (contReal res)).run cache')
            (contProg res cache') ≤ εCont) :
    let z1 := R1CSShape.assembleRelaxed W1.W (C.rnifsOps.instU U1) (C.rnifsOps.instX U1)
    let z2 := R1CSShape.assembleRelaxed W2.W (C.rnifsOps.instU U2) (C.rnifsOps.instX U2)
    let tVec := C.rnifsOps.computeCrossTermFast shape (C.rnifsOps.instU U1) (C.rnifsOps.instU U2) z1 z2
    let commT := C.commitBlindedAffine ck tVec rT
    let tr9 := trOps.absorbPoint (trOps.absorbScalarArray (trOps.absorbScalar
      (trOps.absorbPoint (trOps.absorbPoint
        (trOps.absorbScalarArray (trOps.absorbScalar
          (trOps.absorbPoint (trOps.absorbPoint tr "rnifs_U1_commW" (C.rnifsOps.instCommW U1))
            "rnifs_U1_commE" (C.rnifsOps.instCommE U1)) "rnifs_U1_u" (C.rnifsOps.instU U1))
          "rnifs_U1_x" (C.rnifsOps.instX U1)) "rnifs_U2_commW" (C.rnifsOps.instCommW U2))
        "rnifs_U2_commE" (C.rnifsOps.instCommE U2)) "rnifs_U2_u" (C.rnifsOps.instU U2))
      "rnifs_U2_x" (C.rnifsOps.instX U2)) "rnifs_commT" commT
    discreteETVDist
      ((simulateQ Sha256ROSpec.randomOracle
        (do
          let r ← romProveRelaxedNIFS C.rnifsOps trOps shape ck tr U1 W1 U2 W2 rT
          match r with | .ok res => contReal res | .error _ => pure errVal)).run cache)
      (do
        let rho ← $ᵗ Fˣ
        let (tr', cache') ← (programTranscriptSqueeze ops.modLimbs ops.toLimbs true tr9 "rnifs_rho" rho.val).run cache
        contProg ({ U2 := U2, commT := commT }, RelaxedNIFSCore.foldInstance C.rnifsOps U1 U2 commT rho.val,
          RelaxedNIFSCore.foldWitness W1 W2 tVec rT rho.val, tr') cache') ≤
      ((Q₁ + usedSeeds.card : Nat) : ℝ≥0∞) / (2 ^ 256 : ℝ≥0∞) + squeezeTailBound + εCont := by
  intro z1 z2 tVec commT tr9
  have hT_sz : tVec.size = shape.numCons := by
    dsimp only [tVec]
    rw [LawfulRNIFSCurve.computeCrossTermFast_eq, computeCrossTermGeneral_size]
  have hConsLe : shape.numCons ≤ (C.ckGens ck).size := le_trans (Nat.le_max_right _ _) hck
  have htc :
      (if (C.rnifsOps.instU U1 == 0 && (C.rnifsOps.instX U1).all (· == 0) && W1.W.all (· == 0) ||
            C.rnifsOps.instU U2 == 0 && (C.rnifsOps.instX U2).all (· == 0) && W2.W.all (· == 0)) = true
       then Except.ok (Array.replicate shape.numCons (0 : F),
         if (rT == 0) = true then C.rnifsOps.affineInf
         else C.rnifsOps.jacToAffine (C.rnifsOps.affineScalarMul (C.rnifsOps.ckH ck) rT))
       else do
         let T := C.rnifsOps.computeCrossTermFast shape (C.rnifsOps.instU U1) (C.rnifsOps.instU U2) z1 z2
         let cT ← C.rnifsOps.commitBlindedAffineChecked ck T rT
         pure (T, cT)) = Except.ok (tVec, commT) := by
    by_cases hzero : (C.rnifsOps.instU U1 == 0 && (C.rnifsOps.instX U1).all (· == 0) && W1.W.all (· == 0) ||
          C.rnifsOps.instU U2 == 0 && (C.rnifsOps.instX U2).all (· == 0) && W2.W.all (· == 0)) = true
    · simp only [hzero, ↓reduceIte]
      simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at hzero
      have allZero : ∀ (W : Array F) (u : F) (X : Array F),
          W.all (· == 0) = true → u = 0 → X.all (· == 0) = true →
          ∀ j (hj : j < (R1CSShape.assembleRelaxed W u X).size),
            (R1CSShape.assembleRelaxed W u X)[j] = 0 := by
        intro W u X hW0 hu0 hX0 j hj
        have hWz := (array_all_beq_zero_iff W).mp hW0
        have hXz := (array_all_beq_zero_iff X).mp hX0
        unfold R1CSShape.assembleRelaxed at hj ⊢
        rw [Array.getElem_append]; split_ifs
        · rw [Array.getElem_push]; split_ifs
          · exact hWz j ‹_›
          · exact hu0
        · exact hXz _ (by simp only [Array.size_append] at hj; omega)
      have hTzero : tVec = Array.replicate shape.numCons 0 := by
        dsimp only [tVec]
        rw [LawfulRNIFSCurve.computeCrossTermFast_eq]
        rcases hzero with ⟨⟨hu0, hx0⟩, hw0⟩ | ⟨⟨hu0, hx0⟩, hw0⟩
        · rw [hu0]; exact computeCrossTermGeneral_zero_left shape _ (allZero _ _ _ hw0 hu0 hx0) z2
        · rw [hu0]; exact computeCrossTermGeneral_zero_right shape _ z1 (allZero _ _ _ hw0 hu0 hx0)
      have hcT : (if (rT == 0) = true then C.rnifsOps.affineInf
          else C.rnifsOps.jacToAffine (C.rnifsOps.affineScalarMul (C.rnifsOps.ckH ck) rT)) = commT := by
        dsimp only [commT]
        rw [hTzero, C.rnifsOps_affineInf, C.rnifsOps_jacToAffine, C.rnifsOps_affineScalarMul, C.rnifsOps_ckH]
        exact CommitmentModel.commitBlindedAffine_all_zero_ite hKey rT (by simp [hConsLe])
          (by rw [array_all_beq_zero_iff]; simp)
      exact congrArg Except.ok (Prod.ext hTzero.symm hcT)
    · have hzeroF : (C.rnifsOps.instU U1 == 0 && (C.rnifsOps.instX U1).all (· == 0) && W1.W.all (· == 0) ||
          C.rnifsOps.instU U2 == 0 && (C.rnifsOps.instX U2).all (· == 0) && W2.W.all (· == 0)) = false :=
        Bool.eq_false_iff.mpr hzero
      simp only [hzeroF, Bool.false_eq_true, ↓reduceIte]
      have hc : C.rnifsOps.commitBlindedAffineChecked ck tVec rT = .ok commT :=
        (C.commitBlindedAffineChecked_iff ..).mpr ⟨hT_sz ▸ hConsLe, rfl⟩
      dsimp only [bind, Except.bind, pure, Except.pure]
      rw [hc]
  have hrom :
      (do
        let r ← romProveRelaxedNIFS C.rnifsOps trOps shape ck tr U1 W1 U2 W2 rT
        match r with | .ok res => contReal res | .error _ => pure errVal) =
      (trOps.squeezeNonZero tr9 "rnifs_rho" >>= fun ⟨rho, tr'⟩ =>
        contReal ({ U2 := U2, commT := commT },
          RelaxedNIFSCore.foldInstance C.rnifsOps U1 U2 commT rho,
          RelaxedNIFSCore.foldWitness W1 W2 tVec rT rho, tr')) := by
    unfold romProveRelaxedNIFS
    rw [← C.ckGens_size ck]
    have hcond : (!shape.isWellFormed || shape.minGenerators > (C.ckGens ck).size ||
        W1.W.size != shape.numAux || W1.E.size != shape.numCons ||
        W2.W.size != shape.numAux || W2.E.size != shape.numCons ||
        (C.rnifsOps.instX U1).size != shape.numPub ||
        (C.rnifsOps.instX U2).size != shape.numPub) = false := by
      simp [hwf, hW1, hE1, hW2, hE2, hX1, hX2]; omega
    simp only [hcond, Bool.false_eq_true, ↓reduceIte]
    have htc' :
        (if (C.rnifsOps.instU U1 == 0 && (C.rnifsOps.instX U1).all (· == 0) && W1.W.all (· == 0) ||
              C.rnifsOps.instU U2 == 0 && (C.rnifsOps.instX U2).all (· == 0) && W2.W.all (· == 0)) = true
         then Except.ok (Array.replicate shape.numCons (0 : F),
           if (rT == 0) = true then C.rnifsOps.affineInf
           else C.rnifsOps.jacToAffine (C.rnifsOps.affineScalarMul (C.rnifsOps.ckH ck) rT))
         else do
           let T := C.rnifsOps.computeCrossTermFast shape (C.rnifsOps.instU U1) (C.rnifsOps.instU U2)
             (R1CSShape.assembleRelaxed W1.W (C.rnifsOps.instU U1) (C.rnifsOps.instX U1))
             (R1CSShape.assembleRelaxed W2.W (C.rnifsOps.instU U2) (C.rnifsOps.instX U2))
           let cT ← C.rnifsOps.commitBlindedAffineChecked ck T rT
           pure (T, cT)) = Except.ok (tVec, commT) := htc
    rw [htc']; dsimp only; rw [bind_assoc]; simp only [pure_bind]
    rfl
  rw [hrom]
  obtain ⟨i1, hi1⟩ := hTrOps.absorbPoint_buf tr "rnifs_U1_commW" (C.rnifsOps.instCommW U1)
  obtain ⟨i2, hi2⟩ := hTrOps.absorbPoint_buf _ "rnifs_U1_commE" (C.rnifsOps.instCommE U1)
  obtain ⟨i3, hi3⟩ := hTrOps.absorbScalar_buf _ "rnifs_U1_u" (C.rnifsOps.instU U1)
  obtain ⟨i4, hi4⟩ := hTrOps.absorbScalarArray_buf _ "rnifs_U1_x" (C.rnifsOps.instX U1)
  obtain ⟨i5, hi5⟩ := hTrOps.absorbPoint_buf _ "rnifs_U2_commW" (C.rnifsOps.instCommW U2)
  obtain ⟨i6, hi6⟩ := hTrOps.absorbPoint_buf _ "rnifs_U2_commE" (C.rnifsOps.instCommE U2)
  obtain ⟨i7, hi7⟩ := hTrOps.absorbScalar_buf _ "rnifs_U2_u" (C.rnifsOps.instU U2)
  obtain ⟨i8, hi8⟩ := hTrOps.absorbScalarArray_buf _ "rnifs_U2_x" (C.rnifsOps.instX U2)
  obtain ⟨i9, hi9⟩ := hTrOps.absorbPoint_buf _ "rnifs_commT" commT
  have htr9_fold : tr9 = [i1, i2, i3, i4, i5, i6, i7, i8, i9].foldl ROTranscript.absorbItem tr := by
    dsimp only [tr9]; rw [hi1, hi2, hi3, hi4, hi5, hi6, hi7, hi8, hi9]; rfl
  obtain ⟨hSafe9, hle9, hb9, hext9⟩ := htr9_fold ▸ trSafe_fold_absorb hSafe [i1, i2, i3, i4, i5, i6, i7, i8, i9]
  have hsq := squeezeStep_cps ops trOps hTrOps true tr9 "rnifs_rho" baseCache hBase
    initQs usedSeeds ratchetedSeeds cache hInv hSafe9
    (fun ⟨rho, tr'⟩ => contReal ({ U2 := U2, commT := commT },
      RelaxedNIFSCore.foldInstance C.rnifsOps U1 U2 commT rho,
      RelaxedNIFSCore.foldWitness W1 W2 tVec rT rho, tr'))
    (fun ⟨rho, tr'⟩ cache' => contProg ({ U2 := U2, commT := commT },
      RelaxedNIFSCore.foldInstance C.rnifsOps U1 U2 commT rho,
      RelaxedNIFSCore.foldWitness W1 W2 tVec rT rho, tr') cache')
    εCont
    (fun rho tr' cache' initQs' usedSeeds' ratchetedSeeds' _ hInv' hSafe' hcard' hinit' hbt' => by
      refine hCont rho tr' cache' initQs' usedSeeds' ratchetedSeeds' hInv' hSafe' hcard' (fun q hq => ?_) hbt'
      rcases hinit' q hq with hq0 | ⟨hbq, hqsz, hqext⟩
      · exact Or.inl hq0
      · refine Or.inr ⟨hb9 ▸ hbq, hqsz, ?_⟩
        have hq9_ge : tr9.buf.size ≤ q.size := by
          rw [← hqext, ByteArray.size_extract]; exact min_le_right _ _
        rw [byteArray_extract_zero_eq_of_le hle9 hq9_ge hqext, hext9])
  have hL :
      (do
        let rho ← idealChallenge F true
        let (tr', cache') ← programTranscriptSqueeze ops.modLimbs ops.toLimbs true tr9 "rnifs_rho" rho cache
        contProg ({ U2 := U2, commT := commT },
          RelaxedNIFSCore.foldInstance C.rnifsOps U1 U2 commT rho,
          RelaxedNIFSCore.foldWitness W1 W2 tVec rT rho, tr') cache') =ᵈ
      (do
        let rho ← $ᵗ Fˣ
        let (tr', cache') ← (programTranscriptSqueeze ops.modLimbs ops.toLimbs true tr9 "rnifs_rho" rho.val).run cache
        contProg ({ U2 := U2, commT := commT },
          RelaxedNIFSCore.foldInstance C.rnifsOps U1 U2 commT rho.val,
          RelaxedNIFSCore.foldWitness W1 W2 tVec rT rho.val, tr') cache') := by
    unfold idealChallenge
    simp only [↓reduceIte, map_eq_bind_pure_comp, Function.comp_apply, bind_assoc, pure_bind]
    exact EvalDistEq.refl _
  have htri := discreteETVDist_triangle
    ((simulateQ Sha256ROSpec.randomOracle
      (trOps.squeezeNonZero tr9 "rnifs_rho" >>= fun ⟨rho, tr'⟩ =>
        contReal ({ U2 := U2, commT := commT },
          RelaxedNIFSCore.foldInstance C.rnifsOps U1 U2 commT rho,
          RelaxedNIFSCore.foldWitness W1 W2 tVec rT rho, tr'))).run cache)
    (do
      let rho ← idealChallenge F true
      let (tr', cache') ← programTranscriptSqueeze ops.modLimbs ops.toLimbs true tr9 "rnifs_rho" rho cache
      contProg ({ U2 := U2, commT := commT },
        RelaxedNIFSCore.foldInstance C.rnifsOps U1 U2 commT rho,
        RelaxedNIFSCore.foldWitness W1 W2 tVec rT rho, tr') cache')
    (do
      let rho ← $ᵗ Fˣ
      let (tr', cache') ← (programTranscriptSqueeze ops.modLimbs ops.toLimbs true tr9 "rnifs_rho" rho.val).run cache
      contProg ({ U2 := U2, commT := commT },
        RelaxedNIFSCore.foldInstance C.rnifsOps U1 U2 commT rho.val,
        RelaxedNIFSCore.foldWitness W1 W2 tVec rT rho.val, tr') cache')
  rw [discreteETVDist_eq_zero_of_evalDistEq hL, add_zero] at htri
  exact htri.trans hsq

private theorem list_range'_zero_eq_range (n : Nat) : List.range' 0 n = List.range n := by
  refine List.ext_getElem (by simp) fun i hi1 hi2 => by simp

private theorem romProveIPA_cps {F Comm Jac CK StdInst RelInst G β : Type}
    [FieldModel F] [TranscriptField F] [AddCommGroup G]
    [C : LawfulCommitmentCurve F Comm Jac CK StdInst RelInst G]
    [SampleableType F] [SampleableType Fˣ]
    (ops : CanonicalSqueezeOps F) (trOps : ROTranscriptOps F Comm)
    (hTrOps : CanonicalTranscriptOps F Comm ops trOps)
    (deriveU? : Option Comm) (uIpa : Comm) (hderive : deriveU? = some uIpa)
    (ck : CK) (hKey : LawfulCommitmentKey (C := C) ck)
    (tr : ROTranscript) (comm : Comm) (rPoint : Array F) (vEval : F)
    (a : Array F) (rA : F) (rand : IPARandomness F)
    (k : Nat) (hk : rPoint.size = k) (hkPos : 1 ≤ k) (hk62 : k ≤ 62)
    (ha : a.size = 2 ^ k) (hck : 2 ^ k ≤ (C.ckGens ck).size)
    (baseCache : Sha256ROSpec.QueryCache) {Q₁ : Nat}
    (hBase : {q : ByteArray | baseCache q ≠ none}.encard ≤ (Q₁ : ℕ∞))
    (initQs : Finset ByteArray) (usedSeeds ratchetedSeeds : Finset Digest32)
    (cache : Sha256ROSpec.QueryCache)
    (hInv : ProgInv baseCache initQs usedSeeds ratchetedSeeds cache)
    (hSafe : TrSafe baseCache initQs usedSeeds ratchetedSeeds tr)
    (hbt : tr.buf.data[0]! ≠ transcriptTagInit)
    (errVal : β)
    (contReal : IPAProof Comm F × ROTranscript → OracleComp Sha256ROSpec β)
    (contProg : IPAProof Comm F × ROTranscript → Sha256ROSpec.QueryCache →
      ProbComp (β × Sha256ROSpec.QueryCache))
    (εCont : ℝ≥0∞)
    (hCont : ∀ (res : IPAProof Comm F × ROTranscript) (cache' : Sha256ROSpec.QueryCache)
        (initQs' : Finset ByteArray) (usedSeeds' ratchetedSeeds' : Finset Digest32),
        ProgInv baseCache initQs' usedSeeds' ratchetedSeeds' cache' →
        TrSafe baseCache initQs' usedSeeds' ratchetedSeeds' res.2 →
        usedSeeds'.card = usedSeeds.card + (k + 2) →
        (∀ q ∈ initQs', q ∈ initQs) →
        res.2.buf.data[0]! ≠ transcriptTagInit →
        discreteETVDist
          ((simulateQ Sha256ROSpec.randomOracle (contReal res)).run cache')
          (contProg res cache') ≤ εCont) :
    discreteETVDist
      ((simulateQ Sha256ROSpec.randomOracle
        (do
          let r ← romProveIPA C.ipaOps trOps deriveU? (C.ckGens ck) (C.ckH ck) tr comm rPoint vEval a rA rand
          match r with | .ok res => contReal res | .error _ => pure errVal)).run cache)
      (do
        let wIpa ← $ᵗ Fˣ
        let usV ← SampleableType.vector Fˣ k
        let cIpa ← $ᵗ F
        let usIpa := usV.toArray.map Units.val
        let ipaPrf := realIPAInteractive C.ipaOps uIpa (C.ckGens ck) (C.ckH ck) comm rPoint
          a rA wIpa.val usIpa cIpa rand
        let (trFinal, cacheFinal) ← (do
          let tr4 := trOps.absorbScalar (trOps.absorbScalarArray
            (trOps.absorbPoint (trOps.absorbPoint tr "ipa_U" uIpa) "ipa_C" comm) "ipa_r" rPoint) "ipa_v" vEval
          let tr5 ← programTranscriptSqueeze ops.modLimbs ops.toLimbs true tr4 "ipa_u_scale" wIpa.val
          let tr6 ← (List.range k).foldlM (fun trCur j => do
            let lj := ipaPrf.L.getD j C.ipaOps.affineInf
            let rj := ipaPrf.R.getD j C.ipaOps.affineInf
            let trA := trOps.absorbPoint (trOps.absorbPoint trCur "ipa_L" lj) "ipa_R" rj
            programTranscriptSqueeze ops.modLimbs ops.toLimbs true trA "ipa_round" (usIpa.getD j 1)) tr5
          let tr7 := trOps.absorbPoint tr6 "ipa_schnorr" ipaPrf.rSchnorr
          programTranscriptSqueeze ops.modLimbs ops.toLimbs false tr7 "ipa_schnorr" cIpa).run cache
        contProg (ipaPrf, trFinal) cacheFinal) ≤
      collisionSum Q₁ usedSeeds.card (k + 2) + ((k + 2 : Nat) : ℝ≥0∞) * squeezeTailBound + εCont := by
  subst hk
  let bigK := 2 ^ rPoint.size
  let tr4 := trOps.absorbScalar (trOps.absorbScalarArray
    (trOps.absorbPoint (trOps.absorbPoint tr "ipa_U" uIpa) "ipa_C" comm) "ipa_r" rPoint) "ipa_v" vEval
  obtain ⟨i1, hi1⟩ := hTrOps.absorbPoint_buf tr "ipa_U" uIpa
  obtain ⟨i2, hi2⟩ := hTrOps.absorbPoint_buf _ "ipa_C" comm
  obtain ⟨i3, hi3⟩ := hTrOps.absorbScalarArray_buf _ "ipa_r" rPoint
  obtain ⟨i4, hi4⟩ := hTrOps.absorbScalar_buf _ "ipa_v" vEval
  have htr4_fold : tr4 = [i1, i2, i3, i4].foldl ROTranscript.absorbItem tr := by
    dsimp only [tr4]; rw [hi1, hi2, hi3, hi4]; rfl
  obtain ⟨hSafe4, _, hb4, _⟩ := htr4_fold ▸ trSafe_fold_absorb hSafe [i1, i2, i3, i4]
  have hbt4 : tr4.buf.data[0]! ≠ transcriptTagInit := hb4 ▸ hbt
  have hrom :
      (do
        let r ← romProveIPA C.ipaOps trOps deriveU? (C.ckGens ck) (C.ckH ck) tr comm rPoint vEval a rA rand
        match r with | .ok res => contReal res | .error _ => pure errVal) =
      (trOps.squeezeNonZero tr4 "ipa_u_scale" >>= fun ⟨w, tr5⟩ =>
        if (w == 0) = true then pure errVal
        else
          let uScaled := C.ipaOps.jacToAffine (C.ipaOps.affineScalarMul uIpa w)
          do
            let rds ← romProveIPARounds C.ipaOps trOps uScaled (C.ckH ck) rand rPoint.size 0 tr5 a
              (EqPoly.evals rPoint) ((C.ckGens ck).extract 0 bigK) rA
              (Array.emptyWithCapacity rPoint.size) (Array.emptyWithCapacity rPoint.size)
            match rds with
            | .ok (ls, rs, aFinal, bFinal, gFinal, rAFinal, tr6) =>
                if haF : 0 < aFinal.size then
                  if hbF : 0 < bFinal.size then
                    if hgF : 0 < gFinal.size then do
                      let g0PlusB0U := C.ipaOps.jacToAffine
                        (C.ipaOps.jacAdd (C.ipaOps.affineToJac gFinal[0]) (C.ipaOps.affineScalarMul uScaled bFinal[0]))
                      let rSchnorr := C.ipaOps.jacToAffine
                        (C.ipaOps.jacAdd (C.ipaOps.affineScalarMul g0PlusB0U rand.schnorrD)
                          (C.ipaOps.affineScalarMul (C.ckH ck) rand.schnorrS))
                      let tr7 := trOps.absorbPoint tr6 "ipa_schnorr" rSchnorr
                      let (c, tr8) ← trOps.squeeze tr7 "ipa_schnorr"
                      contReal (⟨ls, rs, rSchnorr, c * aFinal[0] + rand.schnorrD, c * rAFinal + rand.schnorrS⟩, tr8)
                    else pure errVal
                  else pure errVal
                else pure errVal
            | .error _ => pure errVal) := by
    unfold romProveIPA
    have hcond : (rPoint.size == 0 || rPoint.size > 62 || a.size != 2 ^ rPoint.size ||
        2 ^ rPoint.size > (C.ckGens ck).size || !C.ipaOps.affineIsOnCurve (C.ckH ck)) = false := by
      have h1 : (rPoint.size == 0) = false := beq_false_of_ne (by omega)
      have h2 : decide (rPoint.size > 62) = false := decide_eq_false_iff_not.mpr (by omega)
      have h3 : (a.size != 2 ^ rPoint.size) = false := by rw [ha]; exact bne_self_eq_false _
      have h4 : decide (2 ^ rPoint.size > (C.ckGens ck).size) = false := decide_eq_false_iff_not.mpr (by omega)
      have h5 : (!C.ipaOps.affineIsOnCurve (C.ckH ck)) = false := by simp [hKey.h_onCurve]
      rw [h1, h2, h3, h4, h5]; rfl
    rw [hderive]; dsimp only
    rw [hcond]; simp only [Bool.false_eq_true, ↓reduceIte]
    rw [bind_assoc]
    congr 1; funext ⟨w, tr5⟩
    cases hw : (w == 0)
    · simp only [Bool.false_eq_true, ↓reduceIte, bind_assoc]
      congr 1; funext rds
      rcases rds with _ | ⟨ls, rs, aF, bF, gF, rAF, tr6⟩
      · simp only [pure_bind]
      · dsimp only
        split_ifs <;> simp only [pure_bind, bind_assoc]
    · simp only [↓reduceIte, pure_bind]
  rw [hrom]
  let restProg : F × ROTranscript → Sha256ROSpec.QueryCache → ProbComp (β × Sha256ROSpec.QueryCache) :=
    fun ⟨w, tr5⟩ cache5 => do
      let usV ← SampleableType.vector Fˣ rPoint.size
      let cIpa ← $ᵗ F
      let usIpa := usV.toArray.map Units.val
      let uScaled := C.ipaOps.jacToAffine (C.ipaOps.affineScalarMul uIpa w)
      let (ls, rs, aF, bF, gF, rAF) :=
        realIPAInteractiveLoop C.ipaOps uScaled (C.ckH ck) rand usIpa rPoint.size 0 a
          (EqPoly.evals rPoint) ((C.ckGens ck).extract 0 bigK) rA
          (Array.emptyWithCapacity rPoint.size) (Array.emptyWithCapacity rPoint.size)
      let (tr6, cache6) ← (ipaRoundsTranscriptFold ops trOps C.ipaOps.affineInf ls rs usIpa
        (List.range' 0 rPoint.size) tr5).run cache5
      let g0 := gF.getD 0 C.ipaOps.affineInf; let b0 := bF.getD 0 0; let a0 := aF.getD 0 0
      let g0PlusB0U := C.ipaOps.jacToAffine
        (C.ipaOps.jacAdd (C.ipaOps.affineToJac g0) (C.ipaOps.affineScalarMul uScaled b0))
      let rSchnorr := C.ipaOps.jacToAffine
        (C.ipaOps.jacAdd (C.ipaOps.affineScalarMul g0PlusB0U rand.schnorrD)
          (C.ipaOps.affineScalarMul (C.ckH ck) rand.schnorrS))
      let tr7 := trOps.absorbPoint tr6 "ipa_schnorr" rSchnorr
      let (tr8, cache8) ← (programTranscriptSqueeze ops.modLimbs ops.toLimbs false tr7 "ipa_schnorr" cIpa).run cache6
      contProg (⟨ls, rs, rSchnorr, cIpa * a0 + rand.schnorrD, cIpa * rAF + rand.schnorrS⟩, tr8) cache8
  have hsq1 := squeezeStep_cps ops trOps hTrOps true tr4 "ipa_u_scale" baseCache hBase
    initQs usedSeeds ratchetedSeeds cache hInv hSafe4
    (fun ⟨w, tr5⟩ =>
      if (w == 0) = true then pure errVal
      else
        let uScaled := C.ipaOps.jacToAffine (C.ipaOps.affineScalarMul uIpa w)
        do
          let rds ← romProveIPARounds C.ipaOps trOps uScaled (C.ckH ck) rand rPoint.size 0 tr5 a
            (EqPoly.evals rPoint) ((C.ckGens ck).extract 0 bigK) rA
            (Array.emptyWithCapacity rPoint.size) (Array.emptyWithCapacity rPoint.size)
          match rds with
          | .ok (ls, rs, aFinal, bFinal, gFinal, rAFinal, tr6) =>
              if haF : 0 < aFinal.size then
                if hbF : 0 < bFinal.size then
                  if hgF : 0 < gFinal.size then do
                    let g0PlusB0U := C.ipaOps.jacToAffine
                      (C.ipaOps.jacAdd (C.ipaOps.affineToJac gFinal[0]) (C.ipaOps.affineScalarMul uScaled bFinal[0]))
                    let rSchnorr := C.ipaOps.jacToAffine
                      (C.ipaOps.jacAdd (C.ipaOps.affineScalarMul g0PlusB0U rand.schnorrD)
                        (C.ipaOps.affineScalarMul (C.ckH ck) rand.schnorrS))
                    let tr7 := trOps.absorbPoint tr6 "ipa_schnorr" rSchnorr
                    let (c, tr8) ← trOps.squeeze tr7 "ipa_schnorr"
                    contReal (⟨ls, rs, rSchnorr, c * aFinal[0] + rand.schnorrD, c * rAFinal + rand.schnorrS⟩, tr8)
                  else pure errVal
                else pure errVal
              else pure errVal
          | .error _ => pure errVal)
    restProg
    (collisionSum Q₁ (usedSeeds.card + 1) rPoint.size + (rPoint.size : ℝ≥0∞) * squeezeTailBound +
      (((Q₁ + (usedSeeds.card + 1 + rPoint.size) : Nat) : ℝ≥0∞) / (2 ^ 256 : ℝ≥0∞) +
        squeezeTailBound + εCont))
    (fun w tr5 cache5 initQs5 usedSeeds5 ratchetedSeeds5 hnz5 hInv5 hSafe5 hcard5 hinit5 hbt5 => by
      have hwnz : (w == 0) = false := beq_false_of_ne (hnz5 rfl)
      simp only [hwnz, Bool.false_eq_true, ↓reduceIte]
      have hinit5' : ∀ q ∈ initQs5, q ∈ initQs := fun q hq => by
        rcases hinit5 q hq with hq0 | ⟨hbq, _⟩
        · exact hq0
        · exact absurd hbq hbt4
      let uScaled := C.ipaOps.jacToAffine (C.ipaOps.affineScalarMul uIpa w)
      have hbSz : (EqPoly.evals rPoint).size = 2 ^ (rPoint.size - 0) := by simp [EqPoly.evals_size]
      have hgSz : ((C.ckGens ck).extract 0 bigK).size = 2 ^ (rPoint.size - 0) := by
        rw [Array.size_extract, Nat.sub_zero, Nat.sub_zero]
        dsimp only [bigK]
        exact min_eq_left hck
      let rdsProg : Array Comm × Array Comm × Array F × Array F × Array Comm × F × ROTranscript →
          Sha256ROSpec.QueryCache → ProbComp (β × Sha256ROSpec.QueryCache) :=
        fun ⟨ls, rs, aF, bF, gF, rAF, tr6⟩ cache6 => do
          let cIpa ← $ᵗ F
          let g0 := gF.getD 0 C.ipaOps.affineInf; let b0 := bF.getD 0 0; let a0 := aF.getD 0 0
          let g0PlusB0U := C.ipaOps.jacToAffine
            (C.ipaOps.jacAdd (C.ipaOps.affineToJac g0) (C.ipaOps.affineScalarMul uScaled b0))
          let rSchnorr := C.ipaOps.jacToAffine
            (C.ipaOps.jacAdd (C.ipaOps.affineScalarMul g0PlusB0U rand.schnorrD)
              (C.ipaOps.affineScalarMul (C.ckH ck) rand.schnorrS))
          let tr7 := trOps.absorbPoint tr6 "ipa_schnorr" rSchnorr
          let (tr8, cache8) ← (programTranscriptSqueeze ops.modLimbs ops.toLimbs false tr7 "ipa_schnorr" cIpa).run cache6
          contProg (⟨ls, rs, rSchnorr, cIpa * a0 + rand.schnorrD, cIpa * rAF + rand.schnorrS⟩, tr8) cache8
      let contRds : Array Comm × Array Comm × Array F × Array F × Array Comm × F × ROTranscript →
          OracleComp Sha256ROSpec β := fun ⟨ls, rs, aF, bF, gF, rAF, tr6⟩ =>
        if haF : 0 < aF.size then
          if hbF : 0 < bF.size then
            if hgF : 0 < gF.size then do
              let g0PlusB0U := C.ipaOps.jacToAffine
                (C.ipaOps.jacAdd (C.ipaOps.affineToJac gF[0]) (C.ipaOps.affineScalarMul uScaled bF[0]))
              let rSchnorr := C.ipaOps.jacToAffine
                (C.ipaOps.jacAdd (C.ipaOps.affineScalarMul g0PlusB0U rand.schnorrD)
                  (C.ipaOps.affineScalarMul (C.ckH ck) rand.schnorrS))
              let tr7 := trOps.absorbPoint tr6 "ipa_schnorr" rSchnorr
              let (c, tr8) ← trOps.squeeze tr7 "ipa_schnorr"
              contReal (⟨ls, rs, rSchnorr, c * aF[0] + rand.schnorrD, c * rAF + rand.schnorrS⟩, tr8)
            else pure errVal
          else pure errVal
        else pure errVal
      have hrds := romProveIPARounds_cps ops trOps hTrOps C.ipaOps C.batchToAffine_size
        uScaled (C.ckH ck) rand rPoint.size 0 (Nat.zero_le _) tr5 a (EqPoly.evals rPoint)
        ((C.ckGens ck).extract 0 bigK) rA (Array.emptyWithCapacity rPoint.size)
        (Array.emptyWithCapacity rPoint.size) #[] ha hbSz hgSz (by simp) (by simp) rfl
        baseCache hBase initQs5 usedSeeds5 ratchetedSeeds5 cache5 hInv5 hSafe5 errVal
        contRds rdsProg
        (((Q₁ + (usedSeeds.card + 1 + rPoint.size) : Nat) : ℝ≥0∞) / (2 ^ 256 : ℝ≥0∞) +
          squeezeTailBound + εCont)
        (fun ⟨ls, rs, aF, bF, gF, rAF, tr6⟩ cache6 initQs6 usedSeeds6 ratchetedSeeds6
            hInv6 hSafe6 hcard6 hinit6 hbt6 haF hbF hgF => by
          have hinit6' : ∀ q ∈ initQs6, q ∈ initQs := fun q hq => by
            rcases hinit6 q hq with hq5 | ⟨hbq, _⟩
            · exact hinit5' q hq5
            · exact absurd hbq hbt5
          have hbt6' : tr6.buf.data[0]! ≠ transcriptTagInit := hbt6 hbt5
          have haP : 0 < aF.size := haF ▸ Nat.one_pos
          have hbP : 0 < bF.size := hbF ▸ Nat.one_pos
          have hgP : 0 < gF.size := hgF ▸ Nat.one_pos
          dsimp only [contRds]
          simp only [haP, hbP, hgP, ↓reduceDIte]
          have ha0 : aF[0] = aF.getD 0 0 := (ArrayLemmas.array_getD_eq_getElem aF 0 0 haP).symm
          have hb0 : bF[0] = bF.getD 0 0 := (ArrayLemmas.array_getD_eq_getElem bF 0 0 hbP).symm
          have hg0 : gF[0] = gF.getD 0 C.ipaOps.affineInf :=
            (ArrayLemmas.array_getD_eq_getElem gF 0 C.ipaOps.affineInf hgP).symm
          dsimp only [rdsProg]
          rw [ha0, hb0, hg0]
          let g0PlusB0U := C.ipaOps.jacToAffine
            (C.ipaOps.jacAdd (C.ipaOps.affineToJac (gF.getD 0 C.ipaOps.affineInf))
              (C.ipaOps.affineScalarMul uScaled (bF.getD 0 0)))
          let rSchnorr := C.ipaOps.jacToAffine
            (C.ipaOps.jacAdd (C.ipaOps.affineScalarMul g0PlusB0U rand.schnorrD)
              (C.ipaOps.affineScalarMul (C.ckH ck) rand.schnorrS))
          let tr7 := trOps.absorbPoint tr6 "ipa_schnorr" rSchnorr
          obtain ⟨iS, hiS⟩ := hTrOps.absorbPoint_buf tr6 "ipa_schnorr" rSchnorr
          have hSafe7 : TrSafe baseCache initQs6 usedSeeds6 ratchetedSeeds6 tr7 := by
            simpa [tr7, hiS] using trSafe_absorbItem hSafe6 iS
          have htr6_pos := trSafe_buf_size_pos hSafe6
          have hbt7 : tr7.buf.data[0]! ≠ transcriptTagInit := by
            rw [show tr7 = tr6.absorbItem iS from hiS, ROTranscript.absorbItem,
              byteArray_append_byte0 htr6_pos]
            exact hbt6'
          have hsq3 := squeezeStep_cps ops trOps hTrOps false tr7 "ipa_schnorr" baseCache hBase
            initQs6 usedSeeds6 ratchetedSeeds6 cache6 hInv6 hSafe7
            (fun ⟨c, tr8⟩ => contReal (⟨ls, rs, rSchnorr, c * aF.getD 0 0 + rand.schnorrD,
              c * rAF + rand.schnorrS⟩, tr8))
            (fun ⟨c, tr8⟩ cache8 => contProg (⟨ls, rs, rSchnorr, c * aF.getD 0 0 + rand.schnorrD,
              c * rAF + rand.schnorrS⟩, tr8) cache8)
            εCont
            (fun c tr8 cache8 initQs8 usedSeeds8 ratchetedSeeds8 _ hInv8 hSafe8 hcard8 hinit8 hbt8 =>
              hCont _ cache8 initQs8 usedSeeds8 ratchetedSeeds8 hInv8 hSafe8
                (by rw [hcard8, hcard6, hcard5]; omega)
                (fun q hq => by
                  rcases hinit8 q hq with hq6 | ⟨hbq, _⟩
                  · exact hinit6' q hq6
                  · exact absurd hbq hbt7)
                hbt8)
          have hL3 :
              (do
                let c ← idealChallenge F false
                let (tr8, cache8) ← programTranscriptSqueeze ops.modLimbs ops.toLimbs false tr7 "ipa_schnorr" c cache6
                contProg (⟨ls, rs, rSchnorr, c * aF.getD 0 0 + rand.schnorrD, c * rAF + rand.schnorrS⟩, tr8)
                  cache8) =ᵈ
              (do
                let cIpa ← $ᵗ F
                let (tr8, cache8) ← (programTranscriptSqueeze ops.modLimbs ops.toLimbs false tr7
                  "ipa_schnorr" cIpa).run cache6
                contProg (⟨ls, rs, rSchnorr, cIpa * aF.getD 0 0 + rand.schnorrD, cIpa * rAF + rand.schnorrS⟩, tr8)
                  cache8) := by
            unfold idealChallenge
            simp only [Bool.false_eq_true, ↓reduceIte]
            exact EvalDistEq.refl _
          have htri3 := discreteETVDist_triangle
            ((simulateQ Sha256ROSpec.randomOracle
              (trOps.squeeze tr7 "ipa_schnorr" >>= fun ⟨c, tr8⟩ =>
                contReal (⟨ls, rs, rSchnorr, c * aF.getD 0 0 + rand.schnorrD, c * rAF + rand.schnorrS⟩, tr8))).run cache6)
            (do
              let c ← idealChallenge F false
              let (tr8, cache8) ← programTranscriptSqueeze ops.modLimbs ops.toLimbs false tr7 "ipa_schnorr" c cache6
              contProg (⟨ls, rs, rSchnorr, c * aF.getD 0 0 + rand.schnorrD, c * rAF + rand.schnorrS⟩, tr8) cache8)
            (do
              let cIpa ← $ᵗ F
              let (tr8, cache8) ← (programTranscriptSqueeze ops.modLimbs ops.toLimbs false tr7
                "ipa_schnorr" cIpa).run cache6
              contProg (⟨ls, rs, rSchnorr, cIpa * aF.getD 0 0 + rand.schnorrD, cIpa * rAF + rand.schnorrS⟩, tr8) cache8)
          rw [discreteETVDist_eq_zero_of_evalDistEq hL3, add_zero] at htri3
          rw [hcard6, hcard5] at hsq3
          exact htri3.trans (by simpa [Nat.sub_zero, Nat.add_assoc] using hsq3))
      have hswap2 :
          (do
            let usTail ← SampleableType.vector Fˣ rPoint.size
            let usFull := #[] ++ (usTail.toArray.map Units.val)
            let (lsF, rsF, aF, bF, gF, rAF) :=
              realIPAInteractiveLoop C.ipaOps uScaled (C.ckH ck) rand usFull rPoint.size 0 a
                (EqPoly.evals rPoint) ((C.ckGens ck).extract 0 bigK) rA
                (Array.emptyWithCapacity rPoint.size) (Array.emptyWithCapacity rPoint.size)
            let (tr6, cache6) ← (ipaRoundsTranscriptFold ops trOps C.ipaOps.affineInf lsF rsF usFull
              (List.range' 0 rPoint.size) tr5).run cache5
            rdsProg (lsF, rsF, aF, bF, gF, rAF, tr6) cache6) =ᵈ
          restProg (w, tr5) cache5 := by
        dsimp only [rdsProg, restProg]
        simp only [Array.empty_append]
        refine EvalDistEq.bind_right (SampleableType.vector Fˣ rPoint.size) fun usV => ?_
        exact EvalDistEq.bind_bind_swap _ ($ᵗ F) _
      have htri2 := discreteETVDist_triangle
        ((simulateQ Sha256ROSpec.randomOracle
          (romProveIPARounds C.ipaOps trOps uScaled (C.ckH ck) rand rPoint.size 0 tr5 a
            (EqPoly.evals rPoint) ((C.ckGens ck).extract 0 bigK) rA
            (Array.emptyWithCapacity rPoint.size) (Array.emptyWithCapacity rPoint.size) >>=
            fun r => match r with | .ok res => contRds res | .error _ => pure errVal)).run cache5)
        (do
          let usTail ← SampleableType.vector Fˣ rPoint.size
          let usFull := #[] ++ (usTail.toArray.map Units.val)
          let (lsF, rsF, aF, bF, gF, rAF) :=
            realIPAInteractiveLoop C.ipaOps uScaled (C.ckH ck) rand usFull rPoint.size 0 a
              (EqPoly.evals rPoint) ((C.ckGens ck).extract 0 bigK) rA
              (Array.emptyWithCapacity rPoint.size) (Array.emptyWithCapacity rPoint.size)
          let (tr6, cache6) ← (ipaRoundsTranscriptFold ops trOps C.ipaOps.affineInf lsF rsF usFull
            (List.range' 0 rPoint.size) tr5).run cache5
          rdsProg (lsF, rsF, aF, bF, gF, rAF, tr6) cache6)
        (restProg (w, tr5) cache5)
      rw [discreteETVDist_eq_zero_of_evalDistEq hswap2, add_zero] at htri2
      rw [hcard5, Nat.sub_zero] at hrds
      have hrds' :
          discreteETVDist
            ((simulateQ Sha256ROSpec.randomOracle
              (romProveIPARounds C.ipaOps trOps uScaled (C.ckH ck) rand rPoint.size 0 tr5 a
                (EqPoly.evals rPoint) ((C.ckGens ck).extract 0 bigK) rA
                (Array.emptyWithCapacity rPoint.size) (Array.emptyWithCapacity rPoint.size) >>=
                fun r => match r with | .ok res => contRds res | .error _ => pure errVal)).run cache5)
            (do
              let usTail ← SampleableType.vector Fˣ rPoint.size
              let usFull := #[] ++ (usTail.toArray.map Units.val)
              let (lsF, rsF, aF, bF, gF, rAF) :=
                realIPAInteractiveLoop C.ipaOps uScaled (C.ckH ck) rand usFull rPoint.size 0 a
                  (EqPoly.evals rPoint) ((C.ckGens ck).extract 0 bigK) rA
                  (Array.emptyWithCapacity rPoint.size) (Array.emptyWithCapacity rPoint.size)
              let (tr6, cache6) ← (ipaRoundsTranscriptFold ops trOps C.ipaOps.affineInf lsF rsF usFull
                (List.range' 0 rPoint.size) tr5).run cache5
              rdsProg (lsF, rsF, aF, bF, gF, rAF, tr6) cache6) ≤
          collisionSum Q₁ (usedSeeds.card + 1) rPoint.size + (rPoint.size : ℝ≥0∞) * squeezeTailBound +
            (((Q₁ + (usedSeeds.card + 1 + rPoint.size) : Nat) : ℝ≥0∞) / (2 ^ 256 : ℝ≥0∞) +
              squeezeTailBound + εCont) := hrds
      have hmatch :
          (romProveIPARounds C.ipaOps trOps uScaled (C.ckH ck) rand rPoint.size 0 tr5 a
            (EqPoly.evals rPoint) ((C.ckGens ck).extract 0 bigK) rA
            (Array.emptyWithCapacity rPoint.size) (Array.emptyWithCapacity rPoint.size) >>= fun rds =>
            match rds with
            | .ok (ls, rs, aFinal, bFinal, gFinal, rAFinal, tr6) =>
                if haF : 0 < aFinal.size then
                  if hbF : 0 < bFinal.size then
                    if hgF : 0 < gFinal.size then do
                      let g0PlusB0U := C.ipaOps.jacToAffine
                        (C.ipaOps.jacAdd (C.ipaOps.affineToJac gFinal[0]) (C.ipaOps.affineScalarMul uScaled bFinal[0]))
                      let rSchnorr := C.ipaOps.jacToAffine
                        (C.ipaOps.jacAdd (C.ipaOps.affineScalarMul g0PlusB0U rand.schnorrD)
                          (C.ipaOps.affineScalarMul (C.ckH ck) rand.schnorrS))
                      let tr7 := trOps.absorbPoint tr6 "ipa_schnorr" rSchnorr
                      let (c, tr8) ← trOps.squeeze tr7 "ipa_schnorr"
                      contReal (⟨ls, rs, rSchnorr, c * aFinal[0] + rand.schnorrD, c * rAFinal + rand.schnorrS⟩, tr8)
                    else pure errVal
                  else pure errVal
                else pure errVal
            | .error _ => pure errVal) =
          (romProveIPARounds C.ipaOps trOps uScaled (C.ckH ck) rand rPoint.size 0 tr5 a
            (EqPoly.evals rPoint) ((C.ckGens ck).extract 0 bigK) rA
            (Array.emptyWithCapacity rPoint.size) (Array.emptyWithCapacity rPoint.size) >>= fun r =>
            match r with | .ok res => contRds res | .error _ => pure errVal) := by
        congr 1; funext rds
        rcases rds with _ | ⟨ls, rs, aF, bF, gF, rAF, tr6⟩ <;> rfl
      rw [hmatch]
      exact htri2.trans hrds')
  have hprogEq :
      (do
        let w ← idealChallenge F true
        let (tr5, cache5) ← programTranscriptSqueeze ops.modLimbs ops.toLimbs true tr4 "ipa_u_scale" w cache
        restProg (w, tr5) cache5) =ᵈ
      (do
        let wIpa ← $ᵗ Fˣ
        let usV ← SampleableType.vector Fˣ rPoint.size
        let cIpa ← $ᵗ F
        let usIpa := usV.toArray.map Units.val
        let ipaPrf := realIPAInteractive C.ipaOps uIpa (C.ckGens ck) (C.ckH ck) comm rPoint
          a rA wIpa.val usIpa cIpa rand
        let (trFinal, cacheFinal) ← (do
          let tr4 := trOps.absorbScalar (trOps.absorbScalarArray
            (trOps.absorbPoint (trOps.absorbPoint tr "ipa_U" uIpa) "ipa_C" comm) "ipa_r" rPoint) "ipa_v" vEval
          let tr5 ← programTranscriptSqueeze ops.modLimbs ops.toLimbs true tr4 "ipa_u_scale" wIpa.val
          let tr6 ← (List.range rPoint.size).foldlM (fun trCur j => do
            let lj := ipaPrf.L.getD j C.ipaOps.affineInf
            let rj := ipaPrf.R.getD j C.ipaOps.affineInf
            let trA := trOps.absorbPoint (trOps.absorbPoint trCur "ipa_L" lj) "ipa_R" rj
            programTranscriptSqueeze ops.modLimbs ops.toLimbs true trA "ipa_round" (usIpa.getD j 1)) tr5
          let tr7 := trOps.absorbPoint tr6 "ipa_schnorr" ipaPrf.rSchnorr
          programTranscriptSqueeze ops.modLimbs ops.toLimbs false tr7 "ipa_schnorr" cIpa).run cache
        contProg (ipaPrf, trFinal) cacheFinal) := by
    unfold idealChallenge
    simp only [↓reduceIte, map_eq_bind_pure_comp, Function.comp_apply, bind_assoc, pure_bind]
    refine EvalDistEq.bind_right ($ᵗ Fˣ) fun wIpa => ?_
    dsimp only [restProg]
    refine (EvalDistEq.bind_bind_swap _ (SampleableType.vector Fˣ rPoint.size) _).trans ?_
    refine EvalDistEq.bind_right (SampleableType.vector Fˣ rPoint.size) fun usV => ?_
    refine (EvalDistEq.bind_bind_swap _ ($ᵗ F) _).trans ?_
    refine EvalDistEq.bind_right ($ᵗ F) fun cIpa => ?_
    simp only [StateT.run_bind, bind_assoc, ← list_range'_zero_eq_range]
    rfl
  have htri1 := discreteETVDist_triangle
    ((simulateQ Sha256ROSpec.randomOracle
      (trOps.squeezeNonZero tr4 "ipa_u_scale" >>= fun ⟨w, tr5⟩ =>
        if (w == 0) = true then pure errVal
        else
          let uScaled := C.ipaOps.jacToAffine (C.ipaOps.affineScalarMul uIpa w)
          do
            let rds ← romProveIPARounds C.ipaOps trOps uScaled (C.ckH ck) rand rPoint.size 0 tr5 a
              (EqPoly.evals rPoint) ((C.ckGens ck).extract 0 bigK) rA
              (Array.emptyWithCapacity rPoint.size) (Array.emptyWithCapacity rPoint.size)
            match rds with
            | .ok (ls, rs, aFinal, bFinal, gFinal, rAFinal, tr6) =>
                if haF : 0 < aFinal.size then
                  if hbF : 0 < bFinal.size then
                    if hgF : 0 < gFinal.size then do
                      let g0PlusB0U := C.ipaOps.jacToAffine
                        (C.ipaOps.jacAdd (C.ipaOps.affineToJac gFinal[0]) (C.ipaOps.affineScalarMul uScaled bFinal[0]))
                      let rSchnorr := C.ipaOps.jacToAffine
                        (C.ipaOps.jacAdd (C.ipaOps.affineScalarMul g0PlusB0U rand.schnorrD)
                          (C.ipaOps.affineScalarMul (C.ckH ck) rand.schnorrS))
                      let tr7 := trOps.absorbPoint tr6 "ipa_schnorr" rSchnorr
                      let (c, tr8) ← trOps.squeeze tr7 "ipa_schnorr"
                      contReal (⟨ls, rs, rSchnorr, c * aFinal[0] + rand.schnorrD, c * rAFinal + rand.schnorrS⟩, tr8)
                    else pure errVal
                  else pure errVal
                else pure errVal
            | .error _ => pure errVal)).run cache)
    (do
      let w ← idealChallenge F true
      let (tr5, cache5) ← programTranscriptSqueeze ops.modLimbs ops.toLimbs true tr4 "ipa_u_scale" w cache
      restProg (w, tr5) cache5)
    (do
      let wIpa ← $ᵗ Fˣ
      let usV ← SampleableType.vector Fˣ rPoint.size
      let cIpa ← $ᵗ F
      let usIpa := usV.toArray.map Units.val
      let ipaPrf := realIPAInteractive C.ipaOps uIpa (C.ckGens ck) (C.ckH ck) comm rPoint
        a rA wIpa.val usIpa cIpa rand
      let (trFinal, cacheFinal) ← (do
        let tr4 := trOps.absorbScalar (trOps.absorbScalarArray
          (trOps.absorbPoint (trOps.absorbPoint tr "ipa_U" uIpa) "ipa_C" comm) "ipa_r" rPoint) "ipa_v" vEval
        let tr5 ← programTranscriptSqueeze ops.modLimbs ops.toLimbs true tr4 "ipa_u_scale" wIpa.val
        let tr6 ← (List.range rPoint.size).foldlM (fun trCur j => do
          let lj := ipaPrf.L.getD j C.ipaOps.affineInf
          let rj := ipaPrf.R.getD j C.ipaOps.affineInf
          let trA := trOps.absorbPoint (trOps.absorbPoint trCur "ipa_L" lj) "ipa_R" rj
          programTranscriptSqueeze ops.modLimbs ops.toLimbs true trA "ipa_round" (usIpa.getD j 1)) tr5
        let tr7 := trOps.absorbPoint tr6 "ipa_schnorr" ipaPrf.rSchnorr
        programTranscriptSqueeze ops.modLimbs ops.toLimbs false tr7 "ipa_schnorr" cIpa).run cache
      contProg (ipaPrf, trFinal) cacheFinal)
  rw [discreteETVDist_eq_zero_of_evalDistEq hprogEq, add_zero] at htri1
  have hbound :
      ((Q₁ + usedSeeds.card : Nat) : ℝ≥0∞) / (2 ^ 256 : ℝ≥0∞) + squeezeTailBound +
        (collisionSum Q₁ (usedSeeds.card + 1) rPoint.size + (rPoint.size : ℝ≥0∞) * squeezeTailBound +
          (((Q₁ + (usedSeeds.card + 1 + rPoint.size) : Nat) : ℝ≥0∞) / (2 ^ 256 : ℝ≥0∞) +
            squeezeTailBound + εCont)) =
      collisionSum Q₁ usedSeeds.card (rPoint.size + 2) +
        ((rPoint.size + 2 : Nat) : ℝ≥0∞) * squeezeTailBound + εCont := by
    have hs1 : collisionSum Q₁ usedSeeds.card (rPoint.size + 2) =
        ((Q₁ + usedSeeds.card : Nat) : ℝ≥0∞) / (2 ^ 256 : ℝ≥0∞) +
          collisionSum Q₁ (usedSeeds.card + 1) (rPoint.size + 1) := by
      simpa using collisionSum_succ Q₁ usedSeeds.card (rPoint.size + 1)
    have hs2 : collisionSum Q₁ (usedSeeds.card + 1) (rPoint.size + 1) =
        collisionSum Q₁ (usedSeeds.card + 1) rPoint.size +
          ((Q₁ + (usedSeeds.card + 1 + rPoint.size) : Nat) : ℝ≥0∞) / (2 ^ 256 : ℝ≥0∞) := by
      have h := collisionSum_add Q₁ (usedSeeds.card + 1) rPoint.size 1
      have h1 : collisionSum Q₁ (usedSeeds.card + 1 + rPoint.size) 1 =
          ((Q₁ + (usedSeeds.card + 1 + rPoint.size) : Nat) : ℝ≥0∞) / (2 ^ 256 : ℝ≥0∞) := by
        simp [collisionSum]
      rw [h, h1]
    rw [hs1, hs2]; push_cast; ring
  exact htri1.trans (hsq1.trans (le_of_eq hbound))

private def spartanOuterRound {F : Type} [PrimeField F] [TranscriptField F] (u : F)
    (st : Array F × Array F × Array F × Array F × Array F) (half : Nat) : UniPolyDeg3 F :=
  let (cq, ca, cb, cc, ce) := st
  let (y0, y1, y2, y3) := Sumcheck.outerRoundEvals cq ca cb cc ce u half 0 0 0 0 0
  UniPolyDeg3.fromEvals y0 y1 y2 y3

private def spartanOuterBind {F : Type} [PrimeField F]
    (st : Array F × Array F × Array F × Array F × Array F) (rj : F) :
    Array F × Array F × Array F × Array F × Array F :=
  let (cq, ca, cb, cc, ce) := st
  (MLE.bindFirst cq rj, MLE.bindFirst ca rj, MLE.bindFirst cb rj,
   MLE.bindFirst cc rj, MLE.bindFirst ce rj)

private def spartanInnerRound {F : Type} [PrimeField F] [TranscriptField F]
    (st : Array F × Array F) (half : Nat) : UniPolyDeg2 F :=
  let (y0, y1, y2) := Sumcheck.productRoundEvals st.1 st.2 half 0 0 0 0
  UniPolyDeg2.fromEvals y0 y1 y2

private def spartanInnerBind {F : Type} [PrimeField F]
    (st : Array F × Array F) (rj : F) : Array F × Array F :=
  (MLE.bindFirst st.1 rj, MLE.bindFirst st.2 rj)

private def spartanBatchRound {F : Type} [PrimeField F] [TranscriptField F] (beta : F)
    (st : Array F × Array F × Array F × Array F) (half : Nat) : UniPolyDeg2 F :=
  let (cw, ce, cbW, cbE) := st
  let (y0, y1, y2) := Sumcheck.batchRoundEvals cw ce cbW cbE beta half 0 0 0 0
  UniPolyDeg2.fromEvals y0 y1 y2

private def spartanBatchBind {F : Type} [PrimeField F]
    (st : Array F × Array F × Array F × Array F) (rj : F) :
    Array F × Array F × Array F × Array F :=
  let (cw, ce, cbW, cbE) := st
  (MLE.bindFirst cw rj, MLE.bindFirst ce rj, MLE.bindFirst cbW rj, MLE.bindFirst cbE rj)

private def spartanBatchIPA_comp {F Comm Jac CK StdInst RelInst G : Type}
    [FieldModel F] [TranscriptField F] [AddCommGroup G]
    [C : LawfulCommitmentCurve F Comm Jac CK StdInst RelInst G]
    (trOps : ROTranscriptOps F Comm) (deriveU? : Option Comm)
    (shape : R1CSShape F) (ck : CK) (tr4' : ROTranscript)
    (U : RelInst) (W : RelaxedR1CSWitness F) (ipaRand : IPARandomness F)
    (rX r'Y : Array F) :
    OracleComp Sha256ROSpec
      (Except String (Array (UniPolyDeg2 F) × F × F × IPAProof Comm F × ROTranscript)) := do
  let k := shape.numRoundsK
  let (beta, tr5) ← trOps.squeeze tr4' "batch_beta"
  let wPadK := MLE.padPow2Zero W.W shape.ipaKeySize
  let ePadK := MLE.padPow2Zero W.E shape.ipaKeySize
  let (batchPolys, rU, (wF, eF', _, _), tr6) ← romProveSumcheckRounds trOps
    (spartanBatchRound beta) (fun p => #[p.c0, p.c2]) spartanBatchBind "batch" k 0 tr5
    (wPadK, ePadK, EqPoly.evals (MLE.liftPointMSB k r'Y), EqPoly.evals (MLE.liftPointMSB k rX))
    (Array.emptyWithCapacity k) (Array.emptyWithCapacity k)
  let wU := wF.getD 0 0; let eU := eF'.getD 0 0
  let tr6' := trOps.absorbScalarArray tr6 "batch_evals" #[wU, eU]
  let (alpha, tr7) ← trOps.squeeze tr6' "ipa_alpha"
  let cComb := SpartanCore.combineCommitments C.ipaOps (C.rnifsOps.instCommW U) (C.rnifsOps.instCommE U) alpha
  let ipaRes ← romProveIPA C.ipaOps trOps deriveU? (C.ckGens ck) (C.ckH ck) tr7 cComb rU
    (wU + alpha * eU) (vecAddScaled wPadK ePadK alpha) (W.rW + alpha * W.rE) ipaRand
  match ipaRes with
  | .ok (ipaProof, tr8) => pure (.ok (batchPolys, wU, eU, ipaProof, tr8))
  | .error _ => pure (.error "romProveSpartan: IPA failed")

private def ipaFullTranscriptFold {F Comm Jac CK StdInst RelInst G : Type}
    [FieldModel F] [TranscriptField F] [AddCommGroup G]
    [C : LawfulCommitmentCurve F Comm Jac CK StdInst RelInst G]
    (ops : CanonicalSqueezeOps F) (trOps : ROTranscriptOps F Comm)
    (uIpa cComb : Comm) (rU : Array F) (vEval : F) (ipaPrf : IPAProof Comm F)
    (k : Nat) (wIpa : F) (usIpa : Array F) (cIpa : F) (tr7 : ROTranscript) :
    StateT Sha256ROSpec.QueryCache ProbComp ROTranscript := do
  let trI4 := trOps.absorbScalar (trOps.absorbScalarArray
    (trOps.absorbPoint (trOps.absorbPoint tr7 "ipa_U" uIpa) "ipa_C" cComb)
    "ipa_r" rU) "ipa_v" vEval
  let trI5 ← programTranscriptSqueeze ops.modLimbs ops.toLimbs true trI4 "ipa_u_scale" wIpa
  let trI6 ← (List.range k).foldlM (fun trCur j => do
    let lj := ipaPrf.L.getD j C.ipaOps.affineInf
    let rj := ipaPrf.R.getD j C.ipaOps.affineInf
    let trA := trOps.absorbPoint (trOps.absorbPoint trCur "ipa_L" lj) "ipa_R" rj
    programTranscriptSqueeze ops.modLimbs ops.toLimbs true trA "ipa_round" (usIpa.getD j 1)) trI5
  let trI7 := trOps.absorbPoint trI6 "ipa_schnorr" ipaPrf.rSchnorr
  programTranscriptSqueeze ops.modLimbs ops.toLimbs false trI7 "ipa_schnorr" cIpa

private def spartanBatchIPATranscriptFold {F Comm Jac CK StdInst RelInst G : Type}
    [FieldModel F] [TranscriptField F] [AddCommGroup G]
    [C : LawfulCommitmentCurve F Comm Jac CK StdInst RelInst G]
    (ops : CanonicalSqueezeOps F) (trOps : ROTranscriptOps F Comm)
    (uIpa : Comm) (shape : R1CSShape F) (tr4' : ROTranscript)
    (U : RelInst) (batchPolys : Array (UniPolyDeg2 F)) (wU eU : F) (ipaPrf : IPAProof Comm F)
    (beta : F) (rU : Array F) (alpha wIpa : F) (usIpa : Array F) (cIpa : F) :
    StateT Sha256ROSpec.QueryCache ProbComp ROTranscript := do
  let tr5 ← programTranscriptSqueeze ops.modLimbs ops.toLimbs false tr4' "batch_beta" beta
  let tr6 ← (List.range shape.numRoundsK).foldlM (fun trCur j => do
    let p := batchPolys.getD j ⟨0, 0⟩
    let rL := Sumcheck.roundLabel "batch" j
    let trA := trOps.absorbScalarArray trCur rL #[p.c0, p.c2]
    programTranscriptSqueeze ops.modLimbs ops.toLimbs false trA rL (rU.getD j 0)) tr5
  let tr6' := trOps.absorbScalarArray tr6 "batch_evals" #[wU, eU]
  let tr7 ← programTranscriptSqueeze ops.modLimbs ops.toLimbs false tr6' "ipa_alpha" alpha
  let cComb := SpartanCore.combineCommitments C.ipaOps (C.rnifsOps.instCommW U) (C.rnifsOps.instCommE U) alpha
  ipaFullTranscriptFold (C := C) ops trOps uIpa cComb rU (wU + alpha * eU) ipaPrf
    shape.numRoundsK wIpa usIpa cIpa tr7

private theorem spartanBatchIPATranscriptFold_run {F Comm Jac CK StdInst RelInst G : Type}
    [FieldModel F] [TranscriptField F] [AddCommGroup G]
    [C : LawfulCommitmentCurve F Comm Jac CK StdInst RelInst G]
    (ops : CanonicalSqueezeOps F) (trOps : ROTranscriptOps F Comm)
    (uIpa : Comm) (shape : R1CSShape F) (tr4' : ROTranscript)
    (U : RelInst) (batchPolys : Array (UniPolyDeg2 F)) (wU eU : F) (ipaPrf : IPAProof Comm F)
    (beta : F) (rU : Array F) (alpha wIpa : F) (usIpa : Array F) (cIpa : F)
    (cache : Sha256ROSpec.QueryCache) :
    (spartanBatchIPATranscriptFold (C := C) ops trOps uIpa shape tr4' U batchPolys wU eU ipaPrf
      beta rU alpha wIpa usIpa cIpa).run cache =
    (do
      let (tr5, cache5) ← (programTranscriptSqueeze ops.modLimbs ops.toLimbs false tr4' "batch_beta" beta).run cache
      let (tr6, cache6) ← (sumcheckTranscriptFold ops trOps (fun p : UniPolyDeg2 F => #[p.c0, p.c2])
        "batch" batchPolys ⟨0, 0⟩ rU (List.range' 0 shape.numRoundsK) tr5).run cache5
      let tr6' := trOps.absorbScalarArray tr6 "batch_evals" #[wU, eU]
      let (tr7, cache7) ← (programTranscriptSqueeze ops.modLimbs ops.toLimbs false tr6' "ipa_alpha" alpha).run cache6
      let cComb := SpartanCore.combineCommitments C.ipaOps (C.rnifsOps.instCommW U) (C.rnifsOps.instCommE U) alpha
      (ipaFullTranscriptFold (C := C) ops trOps uIpa cComb rU (wU + alpha * eU) ipaPrf
        shape.numRoundsK wIpa usIpa cIpa tr7).run cache7) := by
  unfold spartanBatchIPATranscriptFold sumcheckTranscriptFold
  simp only [StateT.run_bind, list_range'_zero_eq_range]

private theorem collisionSum_one (Q₁ used₀ : Nat) :
    collisionSum Q₁ used₀ 1 = ((Q₁ + used₀ : Nat) : ℝ≥0∞) / (2 ^ 256 : ℝ≥0∞) := by
  simp [collisionSum]

private structure IPAChallenges (F : Type) [Monoid F] (k : Nat) where
  wIpa : Fˣ
  usV : Vector Fˣ k
  cIpa : F

private def sampleIPAChallenges (F : Type) [Monoid F] [SampleableType F] [SampleableType Fˣ] (k : Nat) :
    ProbComp (IPAChallenges F k) := do
  let wIpa ← $ᵗ Fˣ
  let usV ← SampleableType.vector Fˣ k
  let cIpa ← $ᵗ F
  pure ⟨wIpa, usV, cIpa⟩

private structure BatchIPAChallenges (F : Type) [Monoid F] (k : Nat) where
  beta : F
  rUV : Vector F k
  alpha : F
  ipa : IPAChallenges F k

private def sampleBatchIPAChallenges (F : Type) [Monoid F] [SampleableType F] [SampleableType Fˣ] (k : Nat) :
    ProbComp (BatchIPAChallenges F k) := do
  let beta ← $ᵗ F
  let rUV ← SampleableType.vector F k
  let alpha ← $ᵗ F
  let ipa ← sampleIPAChallenges F k
  pure ⟨beta, rUV, alpha, ipa⟩

private theorem romProveIPA_cps_ch {F Comm Jac CK StdInst RelInst G β : Type}
    [FieldModel F] [TranscriptField F] [AddCommGroup G]
    [C : LawfulCommitmentCurve F Comm Jac CK StdInst RelInst G]
    [SampleableType F] [SampleableType Fˣ]
    (ops : CanonicalSqueezeOps F) (trOps : ROTranscriptOps F Comm)
    (hTrOps : CanonicalTranscriptOps F Comm ops trOps)
    (deriveU? : Option Comm) (uIpa : Comm) (hderive : deriveU? = some uIpa)
    (ck : CK) (hKey : LawfulCommitmentKey (C := C) ck)
    (tr : ROTranscript) (comm : Comm) (rPoint : Array F) (vEval : F)
    (a : Array F) (rA : F) (rand : IPARandomness F)
    (k : Nat) (hk : rPoint.size = k) (hkPos : 1 ≤ k) (hk62 : k ≤ 62)
    (ha : a.size = 2 ^ k) (hck : 2 ^ k ≤ (C.ckGens ck).size)
    (baseCache : Sha256ROSpec.QueryCache) {Q₁ : Nat}
    (hBase : {q : ByteArray | baseCache q ≠ none}.encard ≤ (Q₁ : ℕ∞))
    (initQs : Finset ByteArray) (usedSeeds ratchetedSeeds : Finset Digest32)
    (cache : Sha256ROSpec.QueryCache)
    (hInv : ProgInv baseCache initQs usedSeeds ratchetedSeeds cache)
    (hSafe : TrSafe baseCache initQs usedSeeds ratchetedSeeds tr)
    (hbt : tr.buf.data[0]! ≠ transcriptTagInit)
    (errVal : β)
    (contReal : IPAProof Comm F × ROTranscript → OracleComp Sha256ROSpec β)
    (contProg : IPAProof Comm F × ROTranscript → Sha256ROSpec.QueryCache →
      ProbComp (β × Sha256ROSpec.QueryCache))
    (εCont : ℝ≥0∞)
    (hCont : ∀ (res : IPAProof Comm F × ROTranscript) (cache' : Sha256ROSpec.QueryCache)
        (initQs' : Finset ByteArray) (usedSeeds' ratchetedSeeds' : Finset Digest32),
        ProgInv baseCache initQs' usedSeeds' ratchetedSeeds' cache' →
        TrSafe baseCache initQs' usedSeeds' ratchetedSeeds' res.2 →
        usedSeeds'.card = usedSeeds.card + (k + 2) →
        (∀ q ∈ initQs', q ∈ initQs) →
        res.2.buf.data[0]! ≠ transcriptTagInit →
        discreteETVDist
          ((simulateQ Sha256ROSpec.randomOracle (contReal res)).run cache')
          (contProg res cache') ≤ εCont) :
    discreteETVDist
      ((simulateQ Sha256ROSpec.randomOracle
        (do
          let r ← romProveIPA C.ipaOps trOps deriveU? (C.ckGens ck) (C.ckH ck) tr comm rPoint vEval a rA rand
          match r with | .ok res => contReal res | .error _ => pure errVal)).run cache)
      (do
        let ch ← sampleIPAChallenges F k
        let usIpa := ch.usV.toArray.map Units.val
        let ipaPrf := realIPAInteractive C.ipaOps uIpa (C.ckGens ck) (C.ckH ck) comm rPoint
          a rA ch.wIpa.val usIpa ch.cIpa rand
        let (trFinal, cacheFinal) ← (ipaFullTranscriptFold (C := C) ops trOps uIpa comm rPoint vEval
          ipaPrf k ch.wIpa.val usIpa ch.cIpa tr).run cache
        contProg (ipaPrf, trFinal) cacheFinal) ≤
      collisionSum Q₁ usedSeeds.card (k + 2) + ((k + 2 : Nat) : ℝ≥0∞) * squeezeTailBound + εCont := by
  have hbase := romProveIPA_cps ops trOps hTrOps deriveU? uIpa hderive ck hKey tr comm rPoint
    vEval a rA rand k hk hkPos hk62 ha hck baseCache hBase initQs usedSeeds ratchetedSeeds cache
    hInv hSafe hbt errVal contReal contProg εCont hCont
  have heq :
      (do
        let wIpa ← $ᵗ Fˣ
        let usV ← SampleableType.vector Fˣ k
        let cIpa ← $ᵗ F
        let usIpa := usV.toArray.map Units.val
        let ipaPrf := realIPAInteractive C.ipaOps uIpa (C.ckGens ck) (C.ckH ck) comm rPoint
          a rA wIpa.val usIpa cIpa rand
        let (trFinal, cacheFinal) ← (do
          let tr4 := trOps.absorbScalar (trOps.absorbScalarArray
            (trOps.absorbPoint (trOps.absorbPoint tr "ipa_U" uIpa) "ipa_C" comm) "ipa_r" rPoint) "ipa_v" vEval
          let tr5 ← programTranscriptSqueeze ops.modLimbs ops.toLimbs true tr4 "ipa_u_scale" wIpa.val
          let tr6 ← (List.range k).foldlM (fun trCur j => do
            let lj := ipaPrf.L.getD j C.ipaOps.affineInf
            let rj := ipaPrf.R.getD j C.ipaOps.affineInf
            let trA := trOps.absorbPoint (trOps.absorbPoint trCur "ipa_L" lj) "ipa_R" rj
            programTranscriptSqueeze ops.modLimbs ops.toLimbs true trA "ipa_round" (usIpa.getD j 1)) tr5
          let tr7 := trOps.absorbPoint tr6 "ipa_schnorr" ipaPrf.rSchnorr
          programTranscriptSqueeze ops.modLimbs ops.toLimbs false tr7 "ipa_schnorr" cIpa).run cache
        contProg (ipaPrf, trFinal) cacheFinal) =
      (do
        let ch ← sampleIPAChallenges F k
        let usIpa := ch.usV.toArray.map Units.val
        let ipaPrf := realIPAInteractive C.ipaOps uIpa (C.ckGens ck) (C.ckH ck) comm rPoint
          a rA ch.wIpa.val usIpa ch.cIpa rand
        let (trFinal, cacheFinal) ← (ipaFullTranscriptFold (C := C) ops trOps uIpa comm rPoint vEval
          ipaPrf k ch.wIpa.val usIpa ch.cIpa tr).run cache
        contProg (ipaPrf, trFinal) cacheFinal) := by
    unfold sampleIPAChallenges ipaFullTranscriptFold
    simp only [bind_assoc, pure_bind]
  rwa [← heq]

private theorem spartanBatchIPA_cps {F Comm Jac CK StdInst RelInst G β : Type}
    [FieldModel F] [TranscriptField F] [AddCommGroup G]
    [C : LawfulCommitmentCurve F Comm Jac CK StdInst RelInst G]
    [SampleableType F] [SampleableType Fˣ]
    (ops : CanonicalSqueezeOps F) (trOps : ROTranscriptOps F Comm)
    (hTrOps : CanonicalTranscriptOps F Comm ops trOps)
    (deriveU? : Option Comm) (uIpa : Comm) (hderive : deriveU? = some uIpa)
    (shape : R1CSShape F) (ck : CK) (hKey : LawfulCommitmentKey (C := C) ck)
    (hck : shape.ipaKeySize ≤ (C.ckGens ck).size) (hUS : (C.ckGens ck).size * 64 < USize.size)
    (tr4' : ROTranscript) (U : RelInst) (W : RelaxedR1CSWitness F)
    (hW : W.W.size = shape.numAux) (hE : W.E.size = shape.numCons)
    (ipaRand : IPARandomness F) (rX r'Y : Array F)
    (baseCache : Sha256ROSpec.QueryCache) {Q₁ : Nat}
    (hBase : {q : ByteArray | baseCache q ≠ none}.encard ≤ (Q₁ : ℕ∞))
    (initQs : Finset ByteArray) (usedSeeds ratchetedSeeds : Finset Digest32)
    (cache : Sha256ROSpec.QueryCache)
    (hInv : ProgInv baseCache initQs usedSeeds ratchetedSeeds cache)
    (hSafe : TrSafe baseCache initQs usedSeeds ratchetedSeeds tr4')
    (hbt4' : tr4'.buf.data[0]! ≠ transcriptTagInit)
    (errVal : β)
    (contReal : Array (UniPolyDeg2 F) × F × F × IPAProof Comm F × ROTranscript →
      OracleComp Sha256ROSpec β)
    (contProg : Array (UniPolyDeg2 F) × F × F × IPAProof Comm F × ROTranscript →
      Sha256ROSpec.QueryCache → ProbComp (β × Sha256ROSpec.QueryCache))
    (εCont : ℝ≥0∞)
    (hCont : ∀ (res : Array (UniPolyDeg2 F) × F × F × IPAProof Comm F × ROTranscript)
        (cache' : Sha256ROSpec.QueryCache)
        (initQs' : Finset ByteArray) (usedSeeds' ratchetedSeeds' : Finset Digest32),
        ProgInv baseCache initQs' usedSeeds' ratchetedSeeds' cache' →
        TrSafe baseCache initQs' usedSeeds' ratchetedSeeds' res.2.2.2.2 →
        usedSeeds'.card = usedSeeds.card + (2 * shape.numRoundsK + 4) →
        (∀ q ∈ initQs', q ∈ initQs) →
        res.2.2.2.2.buf.data[0]! ≠ transcriptTagInit →
        discreteETVDist
          ((simulateQ Sha256ROSpec.randomOracle (contReal res)).run cache')
          (contProg res cache') ≤ εCont) :
    let k := shape.numRoundsK
    let wPadK := MLE.padPow2Zero W.W shape.ipaKeySize
    let ePadK := MLE.padPow2Zero W.E shape.ipaKeySize
    discreteETVDist
      ((simulateQ Sha256ROSpec.randomOracle
        (do
          let r ← spartanBatchIPA_comp (C := C) trOps deriveU? shape ck tr4' U W ipaRand rX r'Y
          match r with | .ok res => contReal res | .error _ => pure errVal)).run cache)
      (do
        let ch ← sampleBatchIPAChallenges F k
        let rU := ch.rUV.toArray; let usIpa := ch.ipa.usV.toArray.map Units.val
        let (batchPolys, (wF, eF', _, _)) := evalSumcheckRoundsAtChallenges
          (spartanBatchRound ch.beta) spartanBatchBind k 0 rU
          (wPadK, ePadK, EqPoly.evals (MLE.liftPointMSB k r'Y), EqPoly.evals (MLE.liftPointMSB k rX))
          (Array.emptyWithCapacity k)
        let wU := wF.getD 0 0; let eU := eF'.getD 0 0
        let cComb := SpartanCore.combineCommitments C.ipaOps (C.rnifsOps.instCommW U) (C.rnifsOps.instCommE U) ch.alpha
        let ipaPrf := realIPAInteractive C.ipaOps uIpa (C.ckGens ck) (C.ckH ck) cComb rU
          (vecAddScaled wPadK ePadK ch.alpha) (W.rW + ch.alpha * W.rE) ch.ipa.wIpa.val usIpa ch.ipa.cIpa ipaRand
        let (tr8, cache8) ← (spartanBatchIPATranscriptFold (C := C) ops trOps uIpa shape tr4' U
          batchPolys wU eU ipaPrf ch.beta rU ch.alpha ch.ipa.wIpa.val usIpa ch.ipa.cIpa).run cache
        contProg (batchPolys, wU, eU, ipaPrf, tr8) cache8) ≤
      collisionSum Q₁ usedSeeds.card (2 * k + 4) +
        ((2 * k + 4 : Nat) : ℝ≥0∞) * squeezeTailBound + εCont := by
  intro k wPadK ePadK
  have hk_pow := shape.ipaKeySize_eq_pow2.1
  have hkPos : 1 ≤ k := shape.ipaKeySize_eq_pow2.2.2.2.2.2.2
  have hk62 : k ≤ 62 := le_trans (shape.numRoundsK_le_of_mul_64_lt_USize hck hUS) (by omega)
  have hwPadSz : wPadK.size = 2 ^ k := by
    dsimp only [wPadK]
    rw [MLE.padPow2Zero_size, max_eq_right (hW ▸ ArrayLemmas.numAux_le_ipaKeySize shape), hk_pow]
  have hePadSz : ePadK.size = 2 ^ k := by
    dsimp only [ePadK]
    rw [MLE.padPow2Zero_size, max_eq_right (hE ▸ ArrayLemmas.numCons_le_ipaKeySize shape), hk_pow]
  have hck' : 2 ^ k ≤ (C.ckGens ck).size := hk_pow ▸ hck
  have hcompEq :
      (do
        let r ← spartanBatchIPA_comp (C := C) trOps deriveU? shape ck tr4' U W ipaRand rX r'Y
        match r with | .ok res => contReal res | .error _ => pure errVal) =
      (trOps.squeeze tr4' "batch_beta" >>= fun ⟨beta, tr5⟩ =>
        romProveSumcheckRounds trOps (spartanBatchRound beta) (fun p => #[p.c0, p.c2])
          spartanBatchBind "batch" k 0 tr5
          (wPadK, ePadK, EqPoly.evals (MLE.liftPointMSB k r'Y), EqPoly.evals (MLE.liftPointMSB k rX))
          (Array.emptyWithCapacity k) (Array.emptyWithCapacity k) >>=
          fun ⟨batchPolys, rU, stF, tr6⟩ =>
            trOps.squeeze (trOps.absorbScalarArray tr6 "batch_evals" #[stF.1.getD 0 0, stF.2.1.getD 0 0])
              "ipa_alpha" >>= fun ⟨alpha, tr7⟩ =>
              romProveIPA C.ipaOps trOps deriveU? (C.ckGens ck) (C.ckH ck) tr7
                (SpartanCore.combineCommitments C.ipaOps (C.rnifsOps.instCommW U) (C.rnifsOps.instCommE U) alpha)
                rU (stF.1.getD 0 0 + alpha * stF.2.1.getD 0 0) (vecAddScaled wPadK ePadK alpha)
                (W.rW + alpha * W.rE) ipaRand >>=
                fun ipaRes => match ipaRes with
                  | .ok res => contReal (batchPolys, stF.1.getD 0 0, stF.2.1.getD 0 0, res.1, res.2)
                  | .error _ => pure errVal) := by
    unfold spartanBatchIPA_comp
    simp only [bind_assoc]
    congr 1; funext ⟨beta, tr5⟩
    congr 1; funext ⟨batchPolys, rU, ⟨wF, eF', cw_, ce_⟩, tr6⟩
    congr 1; funext ⟨alpha, tr7⟩
    congr 1; funext ipaRes
    rcases ipaRes with _ | ⟨ipaProof, tr8⟩ <;> simp only [pure_bind]
  rw [hcompEq]
  let progAfterBeta : F × ROTranscript → Sha256ROSpec.QueryCache → ProbComp (β × Sha256ROSpec.QueryCache) :=
    fun ⟨beta, tr5⟩ cache5 => do
      let rUV ← SampleableType.vector F k
      let alpha ← $ᵗ F
      let ipaCh ← sampleIPAChallenges F k
      let rU := rUV.toArray; let usIpa := ipaCh.usV.toArray.map Units.val
      let (batchPolys, stF) := evalSumcheckRoundsAtChallenges
        (spartanBatchRound beta) spartanBatchBind k 0 rU
        (wPadK, ePadK, EqPoly.evals (MLE.liftPointMSB k r'Y), EqPoly.evals (MLE.liftPointMSB k rX))
        (Array.emptyWithCapacity k)
      let wU := stF.1.getD 0 0; let eU := stF.2.1.getD 0 0
      let cComb := SpartanCore.combineCommitments C.ipaOps (C.rnifsOps.instCommW U) (C.rnifsOps.instCommE U) alpha
      let ipaPrf := realIPAInteractive C.ipaOps uIpa (C.ckGens ck) (C.ckH ck) cComb rU
        (vecAddScaled wPadK ePadK alpha) (W.rW + alpha * W.rE) ipaCh.wIpa.val usIpa ipaCh.cIpa ipaRand
      let (tr6, cache6) ← (sumcheckTranscriptFold ops trOps (fun p : UniPolyDeg2 F => #[p.c0, p.c2])
        "batch" batchPolys ⟨0, 0⟩ rU (List.range' 0 k) tr5).run cache5
      let tr6' := trOps.absorbScalarArray tr6 "batch_evals" #[wU, eU]
      let (tr7, cache7) ← (programTranscriptSqueeze ops.modLimbs ops.toLimbs false tr6' "ipa_alpha" alpha).run cache6
      let (tr8, cache8) ← (ipaFullTranscriptFold (C := C) ops trOps uIpa cComb rU (wU + alpha * eU)
        ipaPrf k ipaCh.wIpa.val usIpa ipaCh.cIpa tr7).run cache7
      contProg (batchPolys, wU, eU, ipaPrf, tr8) cache8
  have hsqBeta := squeezeStep_cps ops trOps hTrOps false tr4' "batch_beta" baseCache hBase
    initQs usedSeeds ratchetedSeeds cache hInv hSafe
    (fun ⟨beta, tr5⟩ =>
      romProveSumcheckRounds trOps (spartanBatchRound beta) (fun p => #[p.c0, p.c2])
        spartanBatchBind "batch" k 0 tr5
        (wPadK, ePadK, EqPoly.evals (MLE.liftPointMSB k r'Y), EqPoly.evals (MLE.liftPointMSB k rX))
        (Array.emptyWithCapacity k) (Array.emptyWithCapacity k) >>=
        fun ⟨batchPolys, rU, stF, tr6⟩ =>
          trOps.squeeze (trOps.absorbScalarArray tr6 "batch_evals" #[stF.1.getD 0 0, stF.2.1.getD 0 0])
            "ipa_alpha" >>= fun ⟨alpha, tr7⟩ =>
            romProveIPA C.ipaOps trOps deriveU? (C.ckGens ck) (C.ckH ck) tr7
              (SpartanCore.combineCommitments C.ipaOps (C.rnifsOps.instCommW U) (C.rnifsOps.instCommE U) alpha)
              rU (stF.1.getD 0 0 + alpha * stF.2.1.getD 0 0) (vecAddScaled wPadK ePadK alpha)
              (W.rW + alpha * W.rE) ipaRand >>=
              fun ipaRes => match ipaRes with
                | .ok res => contReal (batchPolys, stF.1.getD 0 0, stF.2.1.getD 0 0, res.1, res.2)
                | .error _ => pure errVal)
    progAfterBeta
    (collisionSum Q₁ (usedSeeds.card + 1) k + (k : ℝ≥0∞) * squeezeTailBound +
      (((Q₁ + (usedSeeds.card + 1 + k) : Nat) : ℝ≥0∞) / (2 ^ 256 : ℝ≥0∞) + squeezeTailBound +
        (collisionSum Q₁ (usedSeeds.card + 1 + k + 1) (k + 2) + ((k + 2 : Nat) : ℝ≥0∞) * squeezeTailBound + εCont)))
    (fun beta tr5 cache5 initQs5 usedSeeds5 ratchetedSeeds5 _ hInv5 hSafe5 hcard5 hinit5 hbt5 => by
      have hinit5' : ∀ q ∈ initQs5, q ∈ initQs := fun q hq => by
        rcases hinit5 q hq with hq0 | ⟨hbq, _⟩
        · exact hq0
        · exact absurd hbq hbt4'
      let progAfterBatch : Array (UniPolyDeg2 F) × Array F ×
          (Array F × Array F × Array F × Array F) × ROTranscript →
          Sha256ROSpec.QueryCache → ProbComp (β × Sha256ROSpec.QueryCache) :=
        fun ⟨batchPolys, rU, stF, tr6⟩ cache6 => do
          let alpha ← $ᵗ F
          let ipaCh ← sampleIPAChallenges F k
          let usIpa := ipaCh.usV.toArray.map Units.val
          let wU := stF.1.getD 0 0; let eU := stF.2.1.getD 0 0
          let cComb := SpartanCore.combineCommitments C.ipaOps (C.rnifsOps.instCommW U) (C.rnifsOps.instCommE U) alpha
          let ipaPrf := realIPAInteractive C.ipaOps uIpa (C.ckGens ck) (C.ckH ck) cComb rU
            (vecAddScaled wPadK ePadK alpha) (W.rW + alpha * W.rE) ipaCh.wIpa.val usIpa ipaCh.cIpa ipaRand
          let tr6' := trOps.absorbScalarArray tr6 "batch_evals" #[wU, eU]
          let (tr7, cache7) ← (programTranscriptSqueeze ops.modLimbs ops.toLimbs false tr6' "ipa_alpha" alpha).run cache6
          let (tr8, cache8) ← (ipaFullTranscriptFold (C := C) ops trOps uIpa cComb rU (wU + alpha * eU)
            ipaPrf k ipaCh.wIpa.val usIpa ipaCh.cIpa tr7).run cache7
          contProg (batchPolys, wU, eU, ipaPrf, tr8) cache8
      have hsc := romProveSumcheckRounds_cps ops trOps hTrOps (spartanBatchRound beta)
        (fun p => #[p.c0, p.c2]) spartanBatchBind "batch" ⟨0, 0⟩ k 0 (Nat.zero_le _) tr5
        (wPadK, ePadK, EqPoly.evals (MLE.liftPointMSB k r'Y), EqPoly.evals (MLE.liftPointMSB k rX))
        (Array.emptyWithCapacity k) (Array.emptyWithCapacity k) (by simp) (by simp)
        baseCache hBase initQs5 usedSeeds5 ratchetedSeeds5 cache5 hInv5 hSafe5
        (fun ⟨batchPolys, rU, stF, tr6⟩ =>
          trOps.squeeze (trOps.absorbScalarArray tr6 "batch_evals" #[stF.1.getD 0 0, stF.2.1.getD 0 0])
            "ipa_alpha" >>= fun ⟨alpha, tr7⟩ =>
            romProveIPA C.ipaOps trOps deriveU? (C.ckGens ck) (C.ckH ck) tr7
              (SpartanCore.combineCommitments C.ipaOps (C.rnifsOps.instCommW U) (C.rnifsOps.instCommE U) alpha)
              rU (stF.1.getD 0 0 + alpha * stF.2.1.getD 0 0) (vecAddScaled wPadK ePadK alpha)
              (W.rW + alpha * W.rE) ipaRand >>=
              fun ipaRes => match ipaRes with
                | .ok res => contReal (batchPolys, stF.1.getD 0 0, stF.2.1.getD 0 0, res.1, res.2)
                | .error _ => pure errVal)
        progAfterBatch
        (((Q₁ + (usedSeeds.card + 1 + k) : Nat) : ℝ≥0∞) / (2 ^ 256 : ℝ≥0∞) + squeezeTailBound +
          (collisionSum Q₁ (usedSeeds.card + 1 + k + 1) (k + 2) + ((k + 2 : Nat) : ℝ≥0∞) * squeezeTailBound + εCont))
        (fun ⟨batchPolys, rU, stF, tr6⟩ cache6 initQs6 usedSeeds6 ratchetedSeeds6
            hInv6 hSafe6 hcard6 hinit6 hbt6 hrU_sz => by
          have hinit6' : ∀ q ∈ initQs6, q ∈ initQs := fun q hq => by
            rcases hinit6 q hq with hq5 | ⟨hbq, _⟩
            · exact hinit5' q hq5
            · exact absurd hbq hbt5
          have hbt6' : tr6.buf.data[0]! ≠ transcriptTagInit := hbt6 hbt5
          let wU := stF.1.getD 0 0; let eU := stF.2.1.getD 0 0
          let tr6' := trOps.absorbScalarArray tr6 "batch_evals" #[wU, eU]
          obtain ⟨iB, hiB⟩ := hTrOps.absorbScalarArray_buf tr6 "batch_evals" #[wU, eU]
          have hSafe6' : TrSafe baseCache initQs6 usedSeeds6 ratchetedSeeds6 tr6' := by
            simpa [tr6', hiB] using trSafe_absorbItem hSafe6 iB
          have hbt6'_ne : tr6'.buf.data[0]! ≠ transcriptTagInit := by
            rw [show tr6' = tr6.absorbItem iB from hiB, ROTranscript.absorbItem,
              byteArray_append_byte0 (trSafe_buf_size_pos hSafe6)]
            exact hbt6'
          dsimp only [progAfterBatch]
          let progAfterAlpha : F × ROTranscript → Sha256ROSpec.QueryCache → ProbComp (β × Sha256ROSpec.QueryCache) :=
            fun ⟨alpha, tr7⟩ cache7 => do
              let ipaCh ← sampleIPAChallenges F k
              let usIpa := ipaCh.usV.toArray.map Units.val
              let cComb := SpartanCore.combineCommitments C.ipaOps (C.rnifsOps.instCommW U) (C.rnifsOps.instCommE U) alpha
              let ipaPrf := realIPAInteractive C.ipaOps uIpa (C.ckGens ck) (C.ckH ck) cComb rU
                (vecAddScaled wPadK ePadK alpha) (W.rW + alpha * W.rE) ipaCh.wIpa.val usIpa ipaCh.cIpa ipaRand
              let (tr8, cache8) ← (ipaFullTranscriptFold (C := C) ops trOps uIpa cComb rU (wU + alpha * eU)
                ipaPrf k ipaCh.wIpa.val usIpa ipaCh.cIpa tr7).run cache7
              contProg (batchPolys, wU, eU, ipaPrf, tr8) cache8
          have hsqAlpha := squeezeStep_cps ops trOps hTrOps false tr6' "ipa_alpha" baseCache hBase
            initQs6 usedSeeds6 ratchetedSeeds6 cache6 hInv6 hSafe6'
            (fun ⟨alpha, tr7⟩ =>
              romProveIPA C.ipaOps trOps deriveU? (C.ckGens ck) (C.ckH ck) tr7
                (SpartanCore.combineCommitments C.ipaOps (C.rnifsOps.instCommW U) (C.rnifsOps.instCommE U) alpha)
                rU (wU + alpha * eU) (vecAddScaled wPadK ePadK alpha) (W.rW + alpha * W.rE) ipaRand >>=
                fun ipaRes => match ipaRes with
                  | .ok res => contReal (batchPolys, wU, eU, res.1, res.2)
                  | .error _ => pure errVal)
            progAfterAlpha
            (collisionSum Q₁ (usedSeeds.card + 1 + k + 1) (k + 2) + ((k + 2 : Nat) : ℝ≥0∞) * squeezeTailBound + εCont)
            (fun alpha tr7 cache7 initQs7 usedSeeds7 ratchetedSeeds7 _ hInv7 hSafe7 hcard7 hinit7 hbt7 => by
              have hinit7' : ∀ q ∈ initQs7, q ∈ initQs := fun q hq => by
                rcases hinit7 q hq with hq6 | ⟨hbq, _⟩
                · exact hinit6' q hq6
                · exact absurd hbq hbt6'_ne
              have hVecSz : (vecAddScaled wPadK ePadK alpha).size = 2 ^ k := by
                rw [vecAddScaled_size, hwPadSz, hePadSz, max_self]
              have hipa := romProveIPA_cps_ch ops trOps hTrOps deriveU? uIpa hderive ck hKey
                tr7 (SpartanCore.combineCommitments C.ipaOps (C.rnifsOps.instCommW U) (C.rnifsOps.instCommE U) alpha)
                rU (wU + alpha * eU) (vecAddScaled wPadK ePadK alpha) (W.rW + alpha * W.rE)
                ipaRand k hrU_sz hkPos hk62 hVecSz hck' baseCache hBase
                initQs7 usedSeeds7 ratchetedSeeds7 cache7 hInv7 hSafe7 hbt7 errVal
                (fun ⟨ipaProof, tr8⟩ => contReal (batchPolys, wU, eU, ipaProof, tr8))
                (fun ⟨ipaProof, tr8⟩ cache8 => contProg (batchPolys, wU, eU, ipaProof, tr8) cache8)
                εCont
                (fun ⟨ipaProof, tr8⟩ cache8 initQs8 usedSeeds8 ratchetedSeeds8 hInv8 hSafe8 hcard8 hinit8 hbt8 =>
                  hCont (batchPolys, wU, eU, ipaProof, tr8) cache8 initQs8 usedSeeds8 ratchetedSeeds8
                    hInv8 hSafe8 (by rw [hcard8, hcard7, hcard6, hcard5]; omega)
                    (fun q hq => hinit7' q (hinit8 q hq)) hbt8)
              rw [hcard7, hcard6, hcard5] at hipa
              exact hipa)
          have hL_alpha :
              (do
                let alpha ← idealChallenge F false
                let (tr7, cache7) ← programTranscriptSqueeze ops.modLimbs ops.toLimbs false tr6' "ipa_alpha" alpha cache6
                progAfterAlpha (alpha, tr7) cache7) =ᵈ
              progAfterBatch (batchPolys, rU, stF, tr6) cache6 := by
            unfold idealChallenge
            simp only [Bool.false_eq_true, ↓reduceIte]
            refine EvalDistEq.bind_right ($ᵗ F) fun alpha => ?_
            dsimp only [progAfterAlpha]
            exact EvalDistEq.bind_bind_swap _ (sampleIPAChallenges F k) _
          have htriA := discreteETVDist_triangle
            ((simulateQ Sha256ROSpec.randomOracle
              (trOps.squeeze tr6' "ipa_alpha" >>= fun ⟨alpha, tr7⟩ =>
                romProveIPA C.ipaOps trOps deriveU? (C.ckGens ck) (C.ckH ck) tr7
                  (SpartanCore.combineCommitments C.ipaOps (C.rnifsOps.instCommW U) (C.rnifsOps.instCommE U) alpha)
                  rU (wU + alpha * eU) (vecAddScaled wPadK ePadK alpha) (W.rW + alpha * W.rE) ipaRand >>=
                  fun ipaRes => match ipaRes with
                    | .ok res => contReal (batchPolys, wU, eU, res.1, res.2)
                    | .error _ => pure errVal)).run cache6)
            (do
              let alpha ← idealChallenge F false
              let (tr7, cache7) ← programTranscriptSqueeze ops.modLimbs ops.toLimbs false tr6' "ipa_alpha" alpha cache6
              progAfterAlpha (alpha, tr7) cache7)
            (progAfterBatch (batchPolys, rU, stF, tr6) cache6)
          rw [discreteETVDist_eq_zero_of_evalDistEq hL_alpha, add_zero] at htriA
          rw [hcard6, hcard5] at hsqAlpha
          exact htriA.trans hsqAlpha)
      have hL_batch :
          (do
            let rsTail ← SampleableType.vector F (k - 0)
            let rsFull := (Array.emptyWithCapacity k) ++ rsTail.toArray
            let (finalPolys, finalState) := evalSumcheckRoundsAtChallenges
              (spartanBatchRound beta) spartanBatchBind k 0 rsFull
              (wPadK, ePadK, EqPoly.evals (MLE.liftPointMSB k r'Y), EqPoly.evals (MLE.liftPointMSB k rX))
              (Array.emptyWithCapacity k)
            let (tr6, cache6) ← (sumcheckTranscriptFold ops trOps (fun p : UniPolyDeg2 F => #[p.c0, p.c2])
              "batch" finalPolys ⟨0, 0⟩ rsFull (List.range' 0 (k - 0)) tr5).run cache5
            progAfterBatch (finalPolys, rsFull, finalState, tr6) cache6) =ᵈ
          progAfterBeta (beta, tr5) cache5 := by
        dsimp only [progAfterBatch, progAfterBeta]
        rw [Nat.sub_zero]
        refine EvalDistEq.bind_right (SampleableType.vector F k) fun rUV => ?_
        rw [show (Array.emptyWithCapacity k : Array F) ++ rUV.toArray = rUV.toArray from by simp]
        rcases evalSumcheckRoundsAtChallenges (spartanBatchRound beta) spartanBatchBind k 0 rUV.toArray
          (wPadK, ePadK, EqPoly.evals (MLE.liftPointMSB k r'Y), EqPoly.evals (MLE.liftPointMSB k rX))
          (Array.emptyWithCapacity k) with ⟨batchPolys, stF⟩
        dsimp only
        refine (EvalDistEq.bind_bind_swap _ ($ᵗ F) _).trans ?_
        refine EvalDistEq.bind_right ($ᵗ F) fun alpha => ?_
        refine (EvalDistEq.bind_bind_swap _ (sampleIPAChallenges F k) _).trans ?_
        refine EvalDistEq.bind_right (sampleIPAChallenges F k) fun ipaCh => ?_
        rfl
      have htriB := discreteETVDist_triangle
        ((simulateQ Sha256ROSpec.randomOracle
          (romProveSumcheckRounds trOps (spartanBatchRound beta) (fun p => #[p.c0, p.c2])
            spartanBatchBind "batch" k 0 tr5
            (wPadK, ePadK, EqPoly.evals (MLE.liftPointMSB k r'Y), EqPoly.evals (MLE.liftPointMSB k rX))
            (Array.emptyWithCapacity k) (Array.emptyWithCapacity k) >>=
            fun ⟨batchPolys, rU, stF, tr6⟩ =>
              trOps.squeeze (trOps.absorbScalarArray tr6 "batch_evals" #[stF.1.getD 0 0, stF.2.1.getD 0 0])
                "ipa_alpha" >>= fun ⟨alpha, tr7⟩ =>
                romProveIPA C.ipaOps trOps deriveU? (C.ckGens ck) (C.ckH ck) tr7
                  (SpartanCore.combineCommitments C.ipaOps (C.rnifsOps.instCommW U) (C.rnifsOps.instCommE U) alpha)
                  rU (stF.1.getD 0 0 + alpha * stF.2.1.getD 0 0) (vecAddScaled wPadK ePadK alpha)
                  (W.rW + alpha * W.rE) ipaRand >>=
                  fun ipaRes => match ipaRes with
                    | .ok res => contReal (batchPolys, stF.1.getD 0 0, stF.2.1.getD 0 0, res.1, res.2)
                    | .error _ => pure errVal)).run cache5)
        (do
          let rsTail ← SampleableType.vector F (k - 0)
          let rsFull := (Array.emptyWithCapacity k) ++ rsTail.toArray
          let (finalPolys, finalState) := evalSumcheckRoundsAtChallenges
            (spartanBatchRound beta) spartanBatchBind k 0 rsFull
            (wPadK, ePadK, EqPoly.evals (MLE.liftPointMSB k r'Y), EqPoly.evals (MLE.liftPointMSB k rX))
            (Array.emptyWithCapacity k)
          let (tr6, cache6) ← (sumcheckTranscriptFold ops trOps (fun p : UniPolyDeg2 F => #[p.c0, p.c2])
            "batch" finalPolys ⟨0, 0⟩ rsFull (List.range' 0 (k - 0)) tr5).run cache5
          progAfterBatch (finalPolys, rsFull, finalState, tr6) cache6)
        (progAfterBeta (beta, tr5) cache5)
      rw [discreteETVDist_eq_zero_of_evalDistEq hL_batch, add_zero] at htriB
      rw [hcard5, Nat.sub_zero] at hsc
      exact htriB.trans hsc)
  have hprogEq :
      (do
        let beta ← idealChallenge F false
        let (tr5, cache5) ← programTranscriptSqueeze ops.modLimbs ops.toLimbs false tr4' "batch_beta" beta cache
        progAfterBeta (beta, tr5) cache5) =ᵈ
      (do
        let ch ← sampleBatchIPAChallenges F k
        let rU := ch.rUV.toArray; let usIpa := ch.ipa.usV.toArray.map Units.val
        let (batchPolys, (wF, eF', _, _)) := evalSumcheckRoundsAtChallenges
          (spartanBatchRound ch.beta) spartanBatchBind k 0 rU
          (wPadK, ePadK, EqPoly.evals (MLE.liftPointMSB k r'Y), EqPoly.evals (MLE.liftPointMSB k rX))
          (Array.emptyWithCapacity k)
        let wU := wF.getD 0 0; let eU := eF'.getD 0 0
        let cComb := SpartanCore.combineCommitments C.ipaOps (C.rnifsOps.instCommW U) (C.rnifsOps.instCommE U) ch.alpha
        let ipaPrf := realIPAInteractive C.ipaOps uIpa (C.ckGens ck) (C.ckH ck) cComb rU
          (vecAddScaled wPadK ePadK ch.alpha) (W.rW + ch.alpha * W.rE) ch.ipa.wIpa.val usIpa ch.ipa.cIpa ipaRand
        let (tr8, cache8) ← (spartanBatchIPATranscriptFold (C := C) ops trOps uIpa shape tr4' U
          batchPolys wU eU ipaPrf ch.beta rU ch.alpha ch.ipa.wIpa.val usIpa ch.ipa.cIpa).run cache
        contProg (batchPolys, wU, eU, ipaPrf, tr8) cache8) := by
    unfold idealChallenge sampleBatchIPAChallenges
    simp only [Bool.false_eq_true, ↓reduceIte, bind_assoc, pure_bind, spartanBatchIPATranscriptFold_run]
    refine EvalDistEq.bind_right ($ᵗ F) fun beta => ?_
    dsimp only [progAfterBeta]
    refine (EvalDistEq.bind_bind_swap _ (SampleableType.vector F k) _).trans ?_
    refine EvalDistEq.bind_right (SampleableType.vector F k) fun rUV => ?_
    rcases evalSumcheckRoundsAtChallenges (spartanBatchRound beta) spartanBatchBind k 0 rUV.toArray
      (wPadK, ePadK, EqPoly.evals (MLE.liftPointMSB k r'Y), EqPoly.evals (MLE.liftPointMSB k rX))
      (Array.emptyWithCapacity k) with ⟨batchPolys, ⟨wF, eF', cw_, ce_⟩⟩
    dsimp only
    refine (EvalDistEq.bind_bind_swap _ ($ᵗ F) _).trans ?_
    refine EvalDistEq.bind_right ($ᵗ F) fun alpha => ?_
    refine (EvalDistEq.bind_bind_swap _ (sampleIPAChallenges F k) _).trans ?_
    refine EvalDistEq.bind_right (sampleIPAChallenges F k) fun ipaCh => ?_
    rfl
  have hbound :
      ((Q₁ + usedSeeds.card : Nat) : ℝ≥0∞) / (2 ^ 256 : ℝ≥0∞) + squeezeTailBound +
        (collisionSum Q₁ (usedSeeds.card + 1) k + (k : ℝ≥0∞) * squeezeTailBound +
          (((Q₁ + (usedSeeds.card + 1 + k) : Nat) : ℝ≥0∞) / (2 ^ 256 : ℝ≥0∞) + squeezeTailBound +
            (collisionSum Q₁ (usedSeeds.card + 1 + k + 1) (k + 2) + ((k + 2 : Nat) : ℝ≥0∞) * squeezeTailBound + εCont))) =
      collisionSum Q₁ usedSeeds.card (2 * k + 4) +
        ((2 * k + 4 : Nat) : ℝ≥0∞) * squeezeTailBound + εCont := by
    rw [← collisionSum_one Q₁ usedSeeds.card, ← collisionSum_one Q₁ (usedSeeds.card + 1 + k)]
    have hcs : collisionSum Q₁ usedSeeds.card (2 * k + 4) =
        collisionSum Q₁ usedSeeds.card 1 +
          collisionSum Q₁ (usedSeeds.card + 1) k +
          collisionSum Q₁ (usedSeeds.card + 1 + k) 1 +
          collisionSum Q₁ (usedSeeds.card + 1 + k + 1) (k + 2) := by
      rw [show 2 * k + 4 = 1 + k + 1 + (k + 2) by omega]
      rw [collisionSum_add, collisionSum_add, collisionSum_add]
      simp only [← Nat.add_assoc]
    rw [hcs]; push_cast; ring
  refine le_trans (discreteETVDist_triangle _
    (do
      let beta ← idealChallenge F false
      let (tr5, cache5) ← programTranscriptSqueeze ops.modLimbs ops.toLimbs false tr4' "batch_beta" beta cache
      progAfterBeta (beta, tr5) cache5)
    _) ?_
  rw [discreteETVDist_eq_zero_of_evalDistEq hprogEq, add_zero]
  exact hsqBeta.trans (le_of_eq hbound)

private structure InnerRestChallenges (F : Type) [Monoid F] (sY k : Nat) where
  rIn : F
  rYV : Vector F sY
  rest : BatchIPAChallenges F k

private def sampleInnerRestChallenges (F : Type) [Monoid F] [SampleableType F] [SampleableType Fˣ]
    (sY k : Nat) : ProbComp (InnerRestChallenges F sY k) := do
  let rIn ← $ᵗ F
  let rYV ← SampleableType.vector F sY
  let rest ← sampleBatchIPAChallenges F k
  pure ⟨rIn, rYV, rest⟩

private def spartanInnerRest_comp {F Comm Jac CK StdInst RelInst G : Type}
    [FieldModel F] [TranscriptField F] [AddCommGroup G]
    [C : LawfulCommitmentCurve F Comm Jac CK StdInst RelInst G]
    (trOps : ROTranscriptOps F Comm) (deriveU? : Option Comm)
    (shape : R1CSShape F) (ck : CK) (tr2' : ROTranscript)
    (U : RelInst) (W : RelaxedR1CSWitness F) (ipaRand : IPARandomness F) (rX : Array F) :
    OracleComp Sha256ROSpec
      (Except String (Array (UniPolyDeg2 F) × F × Array (UniPolyDeg2 F) × F × F × IPAProof Comm F × ROTranscript)) := do
  let u := C.rnifsOps.instU U; let x := C.rnifsOps.instX U
  let sY := shape.numRoundsY
  let (rIn, tr3) ← trOps.squeeze tr2' "inner_r"
  let (innerPolys, rY, _, tr4) ← romProveSumcheckRounds trOps
    spartanInnerRound (fun p => #[p.c0, p.c2]) spartanInnerBind "inner" sY 0 tr3
    (MLE.buildBoundMatrixRowComb shape (EqPoly.evals rX) rIn, MLE.assembleSplitZ shape W.W u x)
    (Array.emptyWithCapacity sY) (Array.emptyWithCapacity sY)
  let r'Y := rY.extract 1 rY.size
  let vW := MLE.eval (MLE.padPow2Zero W.W shape.paddedVarsHalf) r'Y
  let tr4' := trOps.absorbScalar tr4 "inner_vW" vW
  let bRes ← spartanBatchIPA_comp (C := C) trOps deriveU? shape ck tr4' U W ipaRand rX r'Y
  match bRes with
  | .ok (batchPolys, wU, eU, ipaProof, tr8) =>
      pure (.ok (innerPolys, vW, batchPolys, wU, eU, ipaProof, tr8))
  | .error e => pure (.error e)

private def spartanInnerRestTranscriptFold {F Comm Jac CK StdInst RelInst G : Type}
    [FieldModel F] [TranscriptField F] [AddCommGroup G]
    [C : LawfulCommitmentCurve F Comm Jac CK StdInst RelInst G]
    (ops : CanonicalSqueezeOps F) (trOps : ROTranscriptOps F Comm)
    (uIpa : Comm) (shape : R1CSShape F) (tr2' : ROTranscript) (U : RelInst)
    (innerPolys : Array (UniPolyDeg2 F)) (vW : F)
    (batchPolys : Array (UniPolyDeg2 F)) (wU eU : F) (ipaPrf : IPAProof Comm F)
    (rIn : F) (rY : Array F)
    (beta : F) (rU : Array F) (alpha wIpa : F) (usIpa : Array F) (cIpa : F) :
    StateT Sha256ROSpec.QueryCache ProbComp ROTranscript := do
  let tr3 ← programTranscriptSqueeze ops.modLimbs ops.toLimbs false tr2' "inner_r" rIn
  let tr4 ← (List.range shape.numRoundsY).foldlM (fun trCur j => do
    let p := innerPolys.getD j ⟨0, 0⟩
    let rL := Sumcheck.roundLabel "inner" j
    let trA := trOps.absorbScalarArray trCur rL #[p.c0, p.c2]
    programTranscriptSqueeze ops.modLimbs ops.toLimbs false trA rL (rY.getD j 0)) tr3
  let tr4' := trOps.absorbScalar tr4 "inner_vW" vW
  spartanBatchIPATranscriptFold (C := C) ops trOps uIpa shape tr4' U batchPolys wU eU ipaPrf
    beta rU alpha wIpa usIpa cIpa

private theorem spartanInnerRestTranscriptFold_run {F Comm Jac CK StdInst RelInst G : Type}
    [FieldModel F] [TranscriptField F] [AddCommGroup G]
    [C : LawfulCommitmentCurve F Comm Jac CK StdInst RelInst G]
    (ops : CanonicalSqueezeOps F) (trOps : ROTranscriptOps F Comm)
    (uIpa : Comm) (shape : R1CSShape F) (tr2' : ROTranscript) (U : RelInst)
    (innerPolys : Array (UniPolyDeg2 F)) (vW : F)
    (batchPolys : Array (UniPolyDeg2 F)) (wU eU : F) (ipaPrf : IPAProof Comm F)
    (rIn : F) (rY : Array F)
    (beta : F) (rU : Array F) (alpha wIpa : F) (usIpa : Array F) (cIpa : F)
    (cache : Sha256ROSpec.QueryCache) :
    (spartanInnerRestTranscriptFold (C := C) ops trOps uIpa shape tr2' U
      innerPolys vW batchPolys wU eU ipaPrf rIn rY beta rU alpha wIpa usIpa cIpa).run cache =
    (do
      let (tr3, cache3) ← (programTranscriptSqueeze ops.modLimbs ops.toLimbs false tr2' "inner_r" rIn).run cache
      let (tr4, cache4) ← (sumcheckTranscriptFold ops trOps (fun p : UniPolyDeg2 F => #[p.c0, p.c2])
        "inner" innerPolys ⟨0, 0⟩ rY (List.range' 0 shape.numRoundsY) tr3).run cache3
      let tr4' := trOps.absorbScalar tr4 "inner_vW" vW
      (spartanBatchIPATranscriptFold (C := C) ops trOps uIpa shape tr4' U batchPolys wU eU ipaPrf
        beta rU alpha wIpa usIpa cIpa).run cache4) := by
  unfold spartanInnerRestTranscriptFold sumcheckTranscriptFold
  simp only [StateT.run_bind, list_range'_zero_eq_range]

private theorem spartanInnerRest_cps {F Comm Jac CK StdInst RelInst G β : Type}
    [FieldModel F] [TranscriptField F] [AddCommGroup G]
    [C : LawfulCommitmentCurve F Comm Jac CK StdInst RelInst G]
    [SampleableType F] [SampleableType Fˣ]
    (ops : CanonicalSqueezeOps F) (trOps : ROTranscriptOps F Comm)
    (hTrOps : CanonicalTranscriptOps F Comm ops trOps)
    (deriveU? : Option Comm) (uIpa : Comm) (hderive : deriveU? = some uIpa)
    (shape : R1CSShape F) (ck : CK) (hKey : LawfulCommitmentKey (C := C) ck)
    (hck : shape.ipaKeySize ≤ (C.ckGens ck).size) (hUS : (C.ckGens ck).size * 64 < USize.size)
    (tr2' : ROTranscript) (U : RelInst) (W : RelaxedR1CSWitness F)
    (hW : W.W.size = shape.numAux) (hE : W.E.size = shape.numCons)
    (ipaRand : IPARandomness F) (rX : Array F)
    (baseCache : Sha256ROSpec.QueryCache) {Q₁ : Nat}
    (hBase : {q : ByteArray | baseCache q ≠ none}.encard ≤ (Q₁ : ℕ∞))
    (initQs : Finset ByteArray) (usedSeeds ratchetedSeeds : Finset Digest32)
    (cache : Sha256ROSpec.QueryCache)
    (hInv : ProgInv baseCache initQs usedSeeds ratchetedSeeds cache)
    (hSafe : TrSafe baseCache initQs usedSeeds ratchetedSeeds tr2')
    (hbt2' : tr2'.buf.data[0]! ≠ transcriptTagInit)
    (errVal : β)
    (contReal : Array (UniPolyDeg2 F) × F × Array (UniPolyDeg2 F) × F × F × IPAProof Comm F × ROTranscript →
      OracleComp Sha256ROSpec β)
    (contProg : Array (UniPolyDeg2 F) × F × Array (UniPolyDeg2 F) × F × F × IPAProof Comm F × ROTranscript →
      Sha256ROSpec.QueryCache → ProbComp (β × Sha256ROSpec.QueryCache))
    (εCont : ℝ≥0∞)
    (hCont : ∀ (res : Array (UniPolyDeg2 F) × F × Array (UniPolyDeg2 F) × F × F × IPAProof Comm F × ROTranscript)
        (cache' : Sha256ROSpec.QueryCache)
        (initQs' : Finset ByteArray) (usedSeeds' ratchetedSeeds' : Finset Digest32),
        ProgInv baseCache initQs' usedSeeds' ratchetedSeeds' cache' →
        TrSafe baseCache initQs' usedSeeds' ratchetedSeeds' res.2.2.2.2.2.2 →
        usedSeeds'.card = usedSeeds.card + (shape.numRoundsY + 2 * shape.numRoundsK + 5) →
        (∀ q ∈ initQs', q ∈ initQs) →
        res.2.2.2.2.2.2.buf.data[0]! ≠ transcriptTagInit →
        discreteETVDist
          ((simulateQ Sha256ROSpec.randomOracle (contReal res)).run cache')
          (contProg res cache') ≤ εCont) :
    let u := C.rnifsOps.instU U; let x := C.rnifsOps.instX U
    let sY := shape.numRoundsY; let k := shape.numRoundsK
    let wPadK := MLE.padPow2Zero W.W shape.ipaKeySize
    let ePadK := MLE.padPow2Zero W.E shape.ipaKeySize
    discreteETVDist
      ((simulateQ Sha256ROSpec.randomOracle
        (do
          let r ← spartanInnerRest_comp (C := C) trOps deriveU? shape ck tr2' U W ipaRand rX
          match r with | .ok res => contReal res | .error _ => pure errVal)).run cache)
      (do
        let ch ← sampleInnerRestChallenges F sY k
        let rY := ch.rYV.toArray
        let (innerPolys, _) := evalSumcheckRoundsAtChallenges spartanInnerRound spartanInnerBind sY 0 rY
          (MLE.buildBoundMatrixRowComb shape (EqPoly.evals rX) ch.rIn, MLE.assembleSplitZ shape W.W u x)
          (Array.emptyWithCapacity sY)
        let r'Y := rY.extract 1 rY.size
        let vW := MLE.eval (MLE.padPow2Zero W.W shape.paddedVarsHalf) r'Y
        let rU := ch.rest.rUV.toArray; let usIpa := ch.rest.ipa.usV.toArray.map Units.val
        let (batchPolys, (wF, eF', _, _)) := evalSumcheckRoundsAtChallenges
          (spartanBatchRound ch.rest.beta) spartanBatchBind k 0 rU
          (wPadK, ePadK, EqPoly.evals (MLE.liftPointMSB k r'Y), EqPoly.evals (MLE.liftPointMSB k rX))
          (Array.emptyWithCapacity k)
        let wU := wF.getD 0 0; let eU := eF'.getD 0 0
        let cComb := SpartanCore.combineCommitments C.ipaOps (C.rnifsOps.instCommW U) (C.rnifsOps.instCommE U) ch.rest.alpha
        let ipaPrf := realIPAInteractive C.ipaOps uIpa (C.ckGens ck) (C.ckH ck) cComb rU
          (vecAddScaled wPadK ePadK ch.rest.alpha) (W.rW + ch.rest.alpha * W.rE)
          ch.rest.ipa.wIpa.val usIpa ch.rest.ipa.cIpa ipaRand
        let (tr8, cache8) ← (spartanInnerRestTranscriptFold (C := C) ops trOps uIpa shape tr2' U
          innerPolys vW batchPolys wU eU ipaPrf ch.rIn rY ch.rest.beta rU ch.rest.alpha
          ch.rest.ipa.wIpa.val usIpa ch.rest.ipa.cIpa).run cache
        contProg (innerPolys, vW, batchPolys, wU, eU, ipaPrf, tr8) cache8) ≤
      collisionSum Q₁ usedSeeds.card (sY + 2 * k + 5) +
        ((sY + 2 * k + 5 : Nat) : ℝ≥0∞) * squeezeTailBound + εCont := by
  intro u x sY k wPadK ePadK
  have hcompEq :
      (do
        let r ← spartanInnerRest_comp (C := C) trOps deriveU? shape ck tr2' U W ipaRand rX
        match r with | .ok res => contReal res | .error _ => pure errVal) =
      (trOps.squeeze tr2' "inner_r" >>= fun ⟨rIn, tr3⟩ =>
        romProveSumcheckRounds trOps spartanInnerRound (fun p => #[p.c0, p.c2]) spartanInnerBind "inner"
          sY 0 tr3 (MLE.buildBoundMatrixRowComb shape (EqPoly.evals rX) rIn, MLE.assembleSplitZ shape W.W u x)
          (Array.emptyWithCapacity sY) (Array.emptyWithCapacity sY) >>= fun ⟨innerPolys, rY, _, tr4⟩ =>
            let r'Y := rY.extract 1 rY.size
            let vW := MLE.eval (MLE.padPow2Zero W.W shape.paddedVarsHalf) r'Y
            let tr4' := trOps.absorbScalar tr4 "inner_vW" vW
            spartanBatchIPA_comp (C := C) trOps deriveU? shape ck tr4' U W ipaRand rX r'Y >>= fun bRes =>
              match bRes with
              | .ok res => contReal (innerPolys, vW, res.1, res.2.1, res.2.2.1, res.2.2.2.1, res.2.2.2.2)
              | .error _ => pure errVal) := by
    unfold spartanInnerRest_comp
    simp only [bind_assoc]
    congr 1; funext ⟨rIn, tr3⟩
    congr 1; funext ⟨innerPolys, rY, st_, tr4⟩
    congr 1; funext bRes
    rcases bRes with _ | ⟨batchPolys, wU, eU, ipaProof, tr8⟩ <;> simp only [pure_bind]
  rw [hcompEq]
  let progAfterRIn : F × ROTranscript → Sha256ROSpec.QueryCache → ProbComp (β × Sha256ROSpec.QueryCache) :=
    fun ⟨rIn, tr3⟩ cache3 => do
      let rYV ← SampleableType.vector F sY
      let rest ← sampleBatchIPAChallenges F k
      let rY := rYV.toArray
      let (innerPolys, _) := evalSumcheckRoundsAtChallenges spartanInnerRound spartanInnerBind sY 0 rY
        (MLE.buildBoundMatrixRowComb shape (EqPoly.evals rX) rIn, MLE.assembleSplitZ shape W.W u x)
        (Array.emptyWithCapacity sY)
      let r'Y := rY.extract 1 rY.size
      let vW := MLE.eval (MLE.padPow2Zero W.W shape.paddedVarsHalf) r'Y
      let rU := rest.rUV.toArray; let usIpa := rest.ipa.usV.toArray.map Units.val
      let (batchPolys, stF) := evalSumcheckRoundsAtChallenges
        (spartanBatchRound rest.beta) spartanBatchBind k 0 rU
        (wPadK, ePadK, EqPoly.evals (MLE.liftPointMSB k r'Y), EqPoly.evals (MLE.liftPointMSB k rX))
        (Array.emptyWithCapacity k)
      let wU := stF.1.getD 0 0; let eU := stF.2.1.getD 0 0
      let cComb := SpartanCore.combineCommitments C.ipaOps (C.rnifsOps.instCommW U) (C.rnifsOps.instCommE U) rest.alpha
      let ipaPrf := realIPAInteractive C.ipaOps uIpa (C.ckGens ck) (C.ckH ck) cComb rU
        (vecAddScaled wPadK ePadK rest.alpha) (W.rW + rest.alpha * W.rE)
        rest.ipa.wIpa.val usIpa rest.ipa.cIpa ipaRand
      let (tr4, cache4) ← (sumcheckTranscriptFold ops trOps (fun p : UniPolyDeg2 F => #[p.c0, p.c2])
        "inner" innerPolys ⟨0, 0⟩ rY (List.range' 0 sY) tr3).run cache3
      let tr4' := trOps.absorbScalar tr4 "inner_vW" vW
      let (tr8, cache8) ← (spartanBatchIPATranscriptFold (C := C) ops trOps uIpa shape tr4' U
        batchPolys wU eU ipaPrf rest.beta rU rest.alpha rest.ipa.wIpa.val usIpa rest.ipa.cIpa).run cache4
      contProg (innerPolys, vW, batchPolys, wU, eU, ipaPrf, tr8) cache8
  have hsqRIn := squeezeStep_cps ops trOps hTrOps false tr2' "inner_r" baseCache hBase
    initQs usedSeeds ratchetedSeeds cache hInv hSafe
    (fun ⟨rIn, tr3⟩ =>
      romProveSumcheckRounds trOps spartanInnerRound (fun p => #[p.c0, p.c2]) spartanInnerBind "inner"
        sY 0 tr3 (MLE.buildBoundMatrixRowComb shape (EqPoly.evals rX) rIn, MLE.assembleSplitZ shape W.W u x)
        (Array.emptyWithCapacity sY) (Array.emptyWithCapacity sY) >>= fun ⟨innerPolys, rY, _, tr4⟩ =>
          let r'Y := rY.extract 1 rY.size
          let vW := MLE.eval (MLE.padPow2Zero W.W shape.paddedVarsHalf) r'Y
          let tr4' := trOps.absorbScalar tr4 "inner_vW" vW
          spartanBatchIPA_comp (C := C) trOps deriveU? shape ck tr4' U W ipaRand rX r'Y >>= fun bRes =>
            match bRes with
            | .ok res => contReal (innerPolys, vW, res.1, res.2.1, res.2.2.1, res.2.2.2.1, res.2.2.2.2)
            | .error _ => pure errVal)
    progAfterRIn
    (collisionSum Q₁ (usedSeeds.card + 1) sY + (sY : ℝ≥0∞) * squeezeTailBound +
      (collisionSum Q₁ (usedSeeds.card + 1 + sY) (2 * k + 4) + ((2 * k + 4 : Nat) : ℝ≥0∞) * squeezeTailBound + εCont))
    (fun rIn tr3 cache3 initQs3 usedSeeds3 ratchetedSeeds3 _ hInv3 hSafe3 hcard3 hinit3 hbt3 => by
      have hinit3' : ∀ q ∈ initQs3, q ∈ initQs := fun q hq => by
        rcases hinit3 q hq with hq0 | ⟨hbq, _⟩
        · exact hq0
        · exact absurd hbq hbt2'
      let progAfterInner : Array (UniPolyDeg2 F) × Array F × (Array F × Array F) × ROTranscript →
          Sha256ROSpec.QueryCache → ProbComp (β × Sha256ROSpec.QueryCache) :=
        fun ⟨innerPolys, rY, _, tr4⟩ cache4 => do
          let rest ← sampleBatchIPAChallenges F k
          let r'Y := rY.extract 1 rY.size
          let vW := MLE.eval (MLE.padPow2Zero W.W shape.paddedVarsHalf) r'Y
          let rU := rest.rUV.toArray; let usIpa := rest.ipa.usV.toArray.map Units.val
          let (batchPolys, stF) := evalSumcheckRoundsAtChallenges
            (spartanBatchRound rest.beta) spartanBatchBind k 0 rU
            (wPadK, ePadK, EqPoly.evals (MLE.liftPointMSB k r'Y), EqPoly.evals (MLE.liftPointMSB k rX))
            (Array.emptyWithCapacity k)
          let wU := stF.1.getD 0 0; let eU := stF.2.1.getD 0 0
          let cComb := SpartanCore.combineCommitments C.ipaOps (C.rnifsOps.instCommW U) (C.rnifsOps.instCommE U) rest.alpha
          let ipaPrf := realIPAInteractive C.ipaOps uIpa (C.ckGens ck) (C.ckH ck) cComb rU
            (vecAddScaled wPadK ePadK rest.alpha) (W.rW + rest.alpha * W.rE)
            rest.ipa.wIpa.val usIpa rest.ipa.cIpa ipaRand
          let tr4' := trOps.absorbScalar tr4 "inner_vW" vW
          let (tr8, cache8) ← (spartanBatchIPATranscriptFold (C := C) ops trOps uIpa shape tr4' U
            batchPolys wU eU ipaPrf rest.beta rU rest.alpha rest.ipa.wIpa.val usIpa rest.ipa.cIpa).run cache4
          contProg (innerPolys, vW, batchPolys, wU, eU, ipaPrf, tr8) cache8
      have hscI := romProveSumcheckRounds_cps ops trOps hTrOps spartanInnerRound (fun p => #[p.c0, p.c2])
        spartanInnerBind "inner" ⟨0, 0⟩ sY 0 (Nat.zero_le _) tr3
        (MLE.buildBoundMatrixRowComb shape (EqPoly.evals rX) rIn, MLE.assembleSplitZ shape W.W u x)
        (Array.emptyWithCapacity sY) (Array.emptyWithCapacity sY) (by simp) (by simp)
        baseCache hBase initQs3 usedSeeds3 ratchetedSeeds3 cache3 hInv3 hSafe3
        (fun ⟨innerPolys, rY, _, tr4⟩ =>
          let r'Y := rY.extract 1 rY.size
          let vW := MLE.eval (MLE.padPow2Zero W.W shape.paddedVarsHalf) r'Y
          let tr4' := trOps.absorbScalar tr4 "inner_vW" vW
          spartanBatchIPA_comp (C := C) trOps deriveU? shape ck tr4' U W ipaRand rX r'Y >>= fun bRes =>
            match bRes with
            | .ok res => contReal (innerPolys, vW, res.1, res.2.1, res.2.2.1, res.2.2.2.1, res.2.2.2.2)
            | .error _ => pure errVal)
        progAfterInner
        (collisionSum Q₁ (usedSeeds.card + 1 + sY) (2 * k + 4) +
          ((2 * k + 4 : Nat) : ℝ≥0∞) * squeezeTailBound + εCont)
        (fun ⟨innerPolys, rY, _, tr4⟩ cache4 initQs4 usedSeeds4 ratchetedSeeds4
            hInv4 hSafe4 hcard4 hinit4 hbt4 _ => by
          have hinit4' : ∀ q ∈ initQs4, q ∈ initQs := fun q hq => by
            rcases hinit4 q hq with hq3 | ⟨hbq, _⟩
            · exact hinit3' q hq3
            · exact absurd hbq hbt3
          have hbt4' : tr4.buf.data[0]! ≠ transcriptTagInit := hbt4 hbt3
          let r'Y := rY.extract 1 rY.size
          let vW := MLE.eval (MLE.padPow2Zero W.W shape.paddedVarsHalf) r'Y
          let tr4' := trOps.absorbScalar tr4 "inner_vW" vW
          obtain ⟨iV, hiV⟩ := hTrOps.absorbScalar_buf tr4 "inner_vW" vW
          have hSafe4' : TrSafe baseCache initQs4 usedSeeds4 ratchetedSeeds4 tr4' := by
            simpa [tr4', hiV] using trSafe_absorbItem hSafe4 iV
          have hbt4'_ne : tr4'.buf.data[0]! ≠ transcriptTagInit := by
            rw [show tr4' = tr4.absorbItem iV from hiV, ROTranscript.absorbItem,
              byteArray_append_byte0 (trSafe_buf_size_pos hSafe4)]
            exact hbt4'
          have hbat := spartanBatchIPA_cps (C := C) ops trOps hTrOps deriveU? uIpa hderive
            shape ck hKey hck hUS tr4' U W hW hE ipaRand rX r'Y
            baseCache hBase initQs4 usedSeeds4 ratchetedSeeds4 cache4 hInv4 hSafe4' hbt4'_ne errVal
            (fun res => contReal (innerPolys, vW, res.1, res.2.1, res.2.2.1, res.2.2.2.1, res.2.2.2.2))
            (fun ⟨batchPolys, wU, eU, ipaProof, tr8⟩ cache8 =>
              contProg (innerPolys, vW, batchPolys, wU, eU, ipaProof, tr8) cache8)
            εCont
            (fun ⟨batchPolys, wU, eU, ipaProof, tr8⟩ cache8 initQs8 usedSeeds8 ratchetedSeeds8
                hInv8 hSafe8 hcard8 hinit8 hbt8 =>
              hCont (innerPolys, vW, batchPolys, wU, eU, ipaProof, tr8) cache8
                initQs8 usedSeeds8 ratchetedSeeds8 hInv8 hSafe8
                (by rw [hcard8, hcard4, hcard3]; omega)
                (fun q hq => hinit4' q (hinit8 q hq)) hbt8)
          rw [hcard4, hcard3] at hbat
          exact hbat)
      have hL_inner :
          (do
            let rsTail ← SampleableType.vector F (sY - 0)
            let rsFull := (Array.emptyWithCapacity sY) ++ rsTail.toArray
            let (finalPolys, finalState) := evalSumcheckRoundsAtChallenges spartanInnerRound spartanInnerBind
              sY 0 rsFull (MLE.buildBoundMatrixRowComb shape (EqPoly.evals rX) rIn, MLE.assembleSplitZ shape W.W u x)
              (Array.emptyWithCapacity sY)
            let (tr4, cache4) ← (sumcheckTranscriptFold ops trOps (fun p : UniPolyDeg2 F => #[p.c0, p.c2])
              "inner" finalPolys ⟨0, 0⟩ rsFull (List.range' 0 (sY - 0)) tr3).run cache3
            progAfterInner (finalPolys, rsFull, finalState, tr4) cache4) =ᵈ
          progAfterRIn (rIn, tr3) cache3 := by
        dsimp only [progAfterInner, progAfterRIn]
        rw [Nat.sub_zero]
        refine EvalDistEq.bind_right (SampleableType.vector F sY) fun rYV => ?_
        rw [show (Array.emptyWithCapacity sY : Array F) ++ rYV.toArray = rYV.toArray from by simp]
        rcases evalSumcheckRoundsAtChallenges spartanInnerRound spartanInnerBind sY 0 rYV.toArray
          (MLE.buildBoundMatrixRowComb shape (EqPoly.evals rX) rIn, MLE.assembleSplitZ shape W.W u x)
          (Array.emptyWithCapacity sY) with ⟨innerPolys, innerSt⟩
        dsimp only
        refine (EvalDistEq.bind_bind_swap _ (sampleBatchIPAChallenges F k) _).trans ?_
        refine EvalDistEq.bind_right (sampleBatchIPAChallenges F k) fun rest => ?_
        rfl
      have htriI := discreteETVDist_triangle
        ((simulateQ Sha256ROSpec.randomOracle
          (romProveSumcheckRounds trOps spartanInnerRound (fun p => #[p.c0, p.c2]) spartanInnerBind "inner"
            sY 0 tr3 (MLE.buildBoundMatrixRowComb shape (EqPoly.evals rX) rIn, MLE.assembleSplitZ shape W.W u x)
            (Array.emptyWithCapacity sY) (Array.emptyWithCapacity sY) >>= fun ⟨innerPolys, rY, _, tr4⟩ =>
              let r'Y := rY.extract 1 rY.size
              let vW := MLE.eval (MLE.padPow2Zero W.W shape.paddedVarsHalf) r'Y
              let tr4' := trOps.absorbScalar tr4 "inner_vW" vW
              spartanBatchIPA_comp (C := C) trOps deriveU? shape ck tr4' U W ipaRand rX r'Y >>= fun bRes =>
                match bRes with
                | .ok res => contReal (innerPolys, vW, res.1, res.2.1, res.2.2.1, res.2.2.2.1, res.2.2.2.2)
                | .error _ => pure errVal)).run cache3)
        (do
          let rsTail ← SampleableType.vector F (sY - 0)
          let rsFull := (Array.emptyWithCapacity sY) ++ rsTail.toArray
          let (finalPolys, finalState) := evalSumcheckRoundsAtChallenges spartanInnerRound spartanInnerBind
            sY 0 rsFull (MLE.buildBoundMatrixRowComb shape (EqPoly.evals rX) rIn, MLE.assembleSplitZ shape W.W u x)
            (Array.emptyWithCapacity sY)
          let (tr4, cache4) ← (sumcheckTranscriptFold ops trOps (fun p : UniPolyDeg2 F => #[p.c0, p.c2])
            "inner" finalPolys ⟨0, 0⟩ rsFull (List.range' 0 (sY - 0)) tr3).run cache3
          progAfterInner (finalPolys, rsFull, finalState, tr4) cache4)
        (progAfterRIn (rIn, tr3) cache3)
      rw [discreteETVDist_eq_zero_of_evalDistEq hL_inner, add_zero] at htriI
      rw [hcard3, Nat.sub_zero] at hscI
      exact htriI.trans hscI)
  have hprogEq :
      (do
        let rIn ← idealChallenge F false
        let (tr3, cache3) ← programTranscriptSqueeze ops.modLimbs ops.toLimbs false tr2' "inner_r" rIn cache
        progAfterRIn (rIn, tr3) cache3) =ᵈ
      (do
        let ch ← sampleInnerRestChallenges F sY k
        let rY := ch.rYV.toArray
        let (innerPolys, _) := evalSumcheckRoundsAtChallenges spartanInnerRound spartanInnerBind sY 0 rY
          (MLE.buildBoundMatrixRowComb shape (EqPoly.evals rX) ch.rIn, MLE.assembleSplitZ shape W.W u x)
          (Array.emptyWithCapacity sY)
        let r'Y := rY.extract 1 rY.size
        let vW := MLE.eval (MLE.padPow2Zero W.W shape.paddedVarsHalf) r'Y
        let rU := ch.rest.rUV.toArray; let usIpa := ch.rest.ipa.usV.toArray.map Units.val
        let (batchPolys, (wF, eF', _, _)) := evalSumcheckRoundsAtChallenges
          (spartanBatchRound ch.rest.beta) spartanBatchBind k 0 rU
          (wPadK, ePadK, EqPoly.evals (MLE.liftPointMSB k r'Y), EqPoly.evals (MLE.liftPointMSB k rX))
          (Array.emptyWithCapacity k)
        let wU := wF.getD 0 0; let eU := eF'.getD 0 0
        let cComb := SpartanCore.combineCommitments C.ipaOps (C.rnifsOps.instCommW U) (C.rnifsOps.instCommE U) ch.rest.alpha
        let ipaPrf := realIPAInteractive C.ipaOps uIpa (C.ckGens ck) (C.ckH ck) cComb rU
          (vecAddScaled wPadK ePadK ch.rest.alpha) (W.rW + ch.rest.alpha * W.rE)
          ch.rest.ipa.wIpa.val usIpa ch.rest.ipa.cIpa ipaRand
        let (tr8, cache8) ← (spartanInnerRestTranscriptFold (C := C) ops trOps uIpa shape tr2' U
          innerPolys vW batchPolys wU eU ipaPrf ch.rIn rY ch.rest.beta rU ch.rest.alpha
          ch.rest.ipa.wIpa.val usIpa ch.rest.ipa.cIpa).run cache
        contProg (innerPolys, vW, batchPolys, wU, eU, ipaPrf, tr8) cache8) := by
    unfold idealChallenge sampleInnerRestChallenges
    simp only [Bool.false_eq_true, ↓reduceIte, bind_assoc, pure_bind, spartanInnerRestTranscriptFold_run]
    refine EvalDistEq.bind_right ($ᵗ F) fun rIn => ?_
    dsimp only [progAfterRIn]
    refine (EvalDistEq.bind_bind_swap _ (SampleableType.vector F sY) _).trans ?_
    refine EvalDistEq.bind_right (SampleableType.vector F sY) fun rYV => ?_
    rcases evalSumcheckRoundsAtChallenges spartanInnerRound spartanInnerBind sY 0 rYV.toArray
      (MLE.buildBoundMatrixRowComb shape (EqPoly.evals rX) rIn, MLE.assembleSplitZ shape W.W u x)
      (Array.emptyWithCapacity sY) with ⟨innerPolys, innerSt⟩
    dsimp only
    refine (EvalDistEq.bind_bind_swap _ (sampleBatchIPAChallenges F k) _).trans ?_
    refine EvalDistEq.bind_right (sampleBatchIPAChallenges F k) fun rest => ?_
    rcases evalSumcheckRoundsAtChallenges (spartanBatchRound rest.beta) spartanBatchBind k 0 rest.rUV.toArray
      (wPadK, ePadK, EqPoly.evals (MLE.liftPointMSB k (rYV.toArray.extract 1 rYV.toArray.size)),
        EqPoly.evals (MLE.liftPointMSB k rX))
      (Array.emptyWithCapacity k) with ⟨batchPolys, ⟨wF, eF', cw_, ce_⟩⟩
    rfl
  have hbound :
      ((Q₁ + usedSeeds.card : Nat) : ℝ≥0∞) / (2 ^ 256 : ℝ≥0∞) + squeezeTailBound +
        (collisionSum Q₁ (usedSeeds.card + 1) sY + (sY : ℝ≥0∞) * squeezeTailBound +
          (collisionSum Q₁ (usedSeeds.card + 1 + sY) (2 * k + 4) +
            ((2 * k + 4 : Nat) : ℝ≥0∞) * squeezeTailBound + εCont)) =
      collisionSum Q₁ usedSeeds.card (sY + 2 * k + 5) +
        ((sY + 2 * k + 5 : Nat) : ℝ≥0∞) * squeezeTailBound + εCont := by
    rw [← collisionSum_one Q₁ usedSeeds.card]
    have hcs : collisionSum Q₁ usedSeeds.card (sY + 2 * k + 5) =
        collisionSum Q₁ usedSeeds.card 1 +
          collisionSum Q₁ (usedSeeds.card + 1) sY +
          collisionSum Q₁ (usedSeeds.card + 1 + sY) (2 * k + 4) := by
      rw [show sY + 2 * k + 5 = 1 + sY + (2 * k + 4) by omega]
      rw [collisionSum_add, collisionSum_add, Nat.add_assoc]
    rw [hcs]; push_cast; ring
  refine le_trans (discreteETVDist_triangle _
    (do
      let rIn ← idealChallenge F false
      let (tr3, cache3) ← programTranscriptSqueeze ops.modLimbs ops.toLimbs false tr2' "inner_r" rIn cache
      progAfterRIn (rIn, tr3) cache3)
    _) ?_
  rw [discreteETVDist_eq_zero_of_evalDistEq hprogEq, add_zero]
  exact hsqRIn.trans (le_of_eq hbound)

private structure OuterRestChallenges (F : Type) [Monoid F] (sX sY k : Nat) where
  tauV : Vector F sX
  rXV : Vector F sX
  inner : InnerRestChallenges F sY k

private def sampleOuterRestChallenges (F : Type) [Monoid F] [SampleableType F] [SampleableType Fˣ]
    (sX sY k : Nat) : ProbComp (OuterRestChallenges F sX sY k) := do
  let tauV ← SampleableType.vector F sX
  let rXV ← SampleableType.vector F sX
  let inner ← sampleInnerRestChallenges F sY k
  pure ⟨tauV, rXV, inner⟩

private def spartanOuterRest_comp {F Comm Jac CK StdInst RelInst G : Type}
    [FieldModel F] [TranscriptField F] [AddCommGroup G]
    [C : LawfulCommitmentCurve F Comm Jac CK StdInst RelInst G]
    (trOps : ROTranscriptOps F Comm) (deriveU? : Option Comm)
    (shape : R1CSShape F) (ck : CK) (tr0 : ROTranscript)
    (U : RelInst) (W : RelaxedR1CSWitness F) (ipaRand : IPARandomness F) :
    OracleComp Sha256ROSpec (Except String (RelaxedR1CSSNARK Comm F × ROTranscript)) := do
  let u := C.rnifsOps.instU U; let x := C.rnifsOps.instX U
  let sX := shape.numRoundsX
  let (tau, tr1) ← trOps.squeezeArray tr0 "outer_tau" sX
  let abc := shape.mulVecABC (R1CSShape.assembleRelaxed W.W u x)
  let (outerPolys, rX, (_, aF, bF, cF, eF), tr2) ← romProveSumcheckRounds trOps
    (spartanOuterRound u) (fun p => #[p.c0, p.c2, p.c3]) spartanOuterBind "outer" sX 0 tr1
    (EqPoly.evals tau, MLE.padPow2Zero abc.1 shape.paddedCons,
      MLE.padPow2Zero abc.2.1 shape.paddedCons, MLE.padPow2Zero abc.2.2 shape.paddedCons,
      MLE.padPow2Zero W.E shape.paddedCons)
    (Array.emptyWithCapacity sX) (Array.emptyWithCapacity sX)
  let vA := aF.getD 0 0; let vB := bF.getD 0 0; let vC := cF.getD 0 0; let vE := eF.getD 0 0
  let tr2' := trOps.absorbScalarArray tr2 "outer_evals" #[vA, vB, vC, vE]
  let restRes ← spartanInnerRest_comp (C := C) trOps deriveU? shape ck tr2' U W ipaRand rX
  match restRes with
  | .ok (innerPolys, vW, batchPolys, wU, eU, ipaProof, tr8) =>
      pure (.ok (⟨⟨outerPolys⟩, vA, vB, vC, vE, ⟨innerPolys⟩, vW, ⟨batchPolys⟩, wU, eU, ipaProof⟩, tr8))
  | .error e => pure (.error e)

private def spartanOuterRestTranscriptFold {F Comm Jac CK StdInst RelInst G : Type}
    [FieldModel F] [TranscriptField F] [AddCommGroup G]
    [C : LawfulCommitmentCurve F Comm Jac CK StdInst RelInst G]
    (ops : CanonicalSqueezeOps F) (trOps : ROTranscriptOps F Comm)
    (uIpa : Comm) (shape : R1CSShape F) (tr0 : ROTranscript) (U : RelInst)
    (outerPolys : Array (UniPolyDeg3 F)) (vA vB vC vE : F)
    (innerPolys : Array (UniPolyDeg2 F)) (vW : F)
    (batchPolys : Array (UniPolyDeg2 F)) (wU eU : F) (ipaPrf : IPAProof Comm F)
    (tau rX : Array F) (rIn : F) (rY : Array F)
    (beta : F) (rU : Array F) (alpha wIpa : F) (usIpa : Array F) (cIpa : F) :
    StateT Sha256ROSpec.QueryCache ProbComp ROTranscript := do
  let tr1 ← programTranscriptSqueezeArray ops.modLimbs ops.toLimbs tr0 "outer_tau" tau
  let tr2 ← (List.range shape.numRoundsX).foldlM (fun trCur j => do
    let p := outerPolys.getD j ⟨0, 0, 0⟩
    let rL := Sumcheck.roundLabel "outer" j
    let trA := trOps.absorbScalarArray trCur rL #[p.c0, p.c2, p.c3]
    programTranscriptSqueeze ops.modLimbs ops.toLimbs false trA rL (rX.getD j 0)) tr1
  let tr2' := trOps.absorbScalarArray tr2 "outer_evals" #[vA, vB, vC, vE]
  spartanInnerRestTranscriptFold (C := C) ops trOps uIpa shape tr2' U
    innerPolys vW batchPolys wU eU ipaPrf rIn rY beta rU alpha wIpa usIpa cIpa

private theorem spartanOuterRestTranscriptFold_run {F Comm Jac CK StdInst RelInst G : Type}
    [FieldModel F] [TranscriptField F] [AddCommGroup G]
    [C : LawfulCommitmentCurve F Comm Jac CK StdInst RelInst G]
    (ops : CanonicalSqueezeOps F) (trOps : ROTranscriptOps F Comm)
    (uIpa : Comm) (shape : R1CSShape F) (tr0 : ROTranscript) (U : RelInst)
    (outerPolys : Array (UniPolyDeg3 F)) (vA vB vC vE : F)
    (innerPolys : Array (UniPolyDeg2 F)) (vW : F)
    (batchPolys : Array (UniPolyDeg2 F)) (wU eU : F) (ipaPrf : IPAProof Comm F)
    (tau rX : Array F) (rIn : F) (rY : Array F)
    (beta : F) (rU : Array F) (alpha wIpa : F) (usIpa : Array F) (cIpa : F)
    (cache : Sha256ROSpec.QueryCache) :
    (spartanOuterRestTranscriptFold (C := C) ops trOps uIpa shape tr0 U
      outerPolys vA vB vC vE innerPolys vW batchPolys wU eU ipaPrf
      tau rX rIn rY beta rU alpha wIpa usIpa cIpa).run cache =
    (do
      let (tr1, cache1) ← (programTranscriptSqueezeArray ops.modLimbs ops.toLimbs tr0 "outer_tau" tau).run cache
      let (tr2, cache2) ← (sumcheckTranscriptFold ops trOps (fun p : UniPolyDeg3 F => #[p.c0, p.c2, p.c3])
        "outer" outerPolys ⟨0, 0, 0⟩ rX (List.range' 0 shape.numRoundsX) tr1).run cache1
      let tr2' := trOps.absorbScalarArray tr2 "outer_evals" #[vA, vB, vC, vE]
      (spartanInnerRestTranscriptFold (C := C) ops trOps uIpa shape tr2' U
        innerPolys vW batchPolys wU eU ipaPrf rIn rY beta rU alpha wIpa usIpa cIpa).run cache2) := by
  unfold spartanOuterRestTranscriptFold sumcheckTranscriptFold
  simp only [StateT.run_bind, list_range'_zero_eq_range]

private theorem spartanOuterRest_cps {F Comm Jac CK StdInst RelInst G β : Type}
    [FieldModel F] [TranscriptField F] [AddCommGroup G]
    [C : LawfulCommitmentCurve F Comm Jac CK StdInst RelInst G]
    [SampleableType F] [SampleableType Fˣ]
    (ops : CanonicalSqueezeOps F) (trOps : ROTranscriptOps F Comm)
    (hTrOps : CanonicalTranscriptOps F Comm ops trOps)
    (deriveU? : Option Comm) (uIpa : Comm) (hderive : deriveU? = some uIpa)
    (shape : R1CSShape F) (ck : CK) (hKey : LawfulCommitmentKey (C := C) ck)
    (hck : shape.ipaKeySize ≤ (C.ckGens ck).size) (hUS : (C.ckGens ck).size * 64 < USize.size)
    (tr0 : ROTranscript) (U : RelInst) (W : RelaxedR1CSWitness F)
    (hW : W.W.size = shape.numAux) (hE : W.E.size = shape.numCons)
    (ipaRand : IPARandomness F)
    (baseCache : Sha256ROSpec.QueryCache) {Q₁ : Nat}
    (hBase : {q : ByteArray | baseCache q ≠ none}.encard ≤ (Q₁ : ℕ∞))
    (initQs : Finset ByteArray) (usedSeeds ratchetedSeeds : Finset Digest32)
    (cache : Sha256ROSpec.QueryCache)
    (hInv : ProgInv baseCache initQs usedSeeds ratchetedSeeds cache)
    (hSafe : TrSafe baseCache initQs usedSeeds ratchetedSeeds tr0)
    (hbt0 : tr0.buf.data[0]! ≠ transcriptTagInit)
    (errVal : β)
    (contReal : RelaxedR1CSSNARK Comm F × ROTranscript → OracleComp Sha256ROSpec β)
    (contProg : RelaxedR1CSSNARK Comm F × ROTranscript → Sha256ROSpec.QueryCache →
      ProbComp (β × Sha256ROSpec.QueryCache))
    (εCont : ℝ≥0∞)
    (hCont : ∀ (res : RelaxedR1CSSNARK Comm F × ROTranscript)
        (cache' : Sha256ROSpec.QueryCache)
        (initQs' : Finset ByteArray) (usedSeeds' ratchetedSeeds' : Finset Digest32),
        ProgInv baseCache initQs' usedSeeds' ratchetedSeeds' cache' →
        TrSafe baseCache initQs' usedSeeds' ratchetedSeeds' res.2 →
        usedSeeds'.card = usedSeeds.card + (shape.numRoundsX + shape.numRoundsY + 2 * shape.numRoundsK + 6) →
        (∀ q ∈ initQs', q ∈ initQs) →
        res.2.buf.data[0]! ≠ transcriptTagInit →
        discreteETVDist
          ((simulateQ Sha256ROSpec.randomOracle (contReal res)).run cache')
          (contProg res cache') ≤ εCont) :
    let u := C.rnifsOps.instU U; let x := C.rnifsOps.instX U
    let sX := shape.numRoundsX; let sY := shape.numRoundsY; let k := shape.numRoundsK
    let abc := shape.mulVecABC (R1CSShape.assembleRelaxed W.W u x)
    let wPadK := MLE.padPow2Zero W.W shape.ipaKeySize
    let ePadK := MLE.padPow2Zero W.E shape.ipaKeySize
    discreteETVDist
      ((simulateQ Sha256ROSpec.randomOracle
        (do
          let r ← spartanOuterRest_comp (C := C) trOps deriveU? shape ck tr0 U W ipaRand
          match r with | .ok res => contReal res | .error _ => pure errVal)).run cache)
      (do
        let ch ← sampleOuterRestChallenges F sX sY k
        let tau := ch.tauV.toArray; let rX := ch.rXV.toArray; let rY := ch.inner.rYV.toArray
        let (outerPolys, (_, aF, bF, cF, eF)) := evalSumcheckRoundsAtChallenges
          (spartanOuterRound u) spartanOuterBind sX 0 rX
          (EqPoly.evals tau, MLE.padPow2Zero abc.1 shape.paddedCons,
            MLE.padPow2Zero abc.2.1 shape.paddedCons, MLE.padPow2Zero abc.2.2 shape.paddedCons,
            MLE.padPow2Zero W.E shape.paddedCons)
          (Array.emptyWithCapacity sX)
        let vA := aF.getD 0 0; let vB := bF.getD 0 0; let vC := cF.getD 0 0; let vE := eF.getD 0 0
        let (innerPolys, _) := evalSumcheckRoundsAtChallenges spartanInnerRound spartanInnerBind sY 0 rY
          (MLE.buildBoundMatrixRowComb shape (EqPoly.evals rX) ch.inner.rIn, MLE.assembleSplitZ shape W.W u x)
          (Array.emptyWithCapacity sY)
        let r'Y := rY.extract 1 rY.size
        let vW := MLE.eval (MLE.padPow2Zero W.W shape.paddedVarsHalf) r'Y
        let rU := ch.inner.rest.rUV.toArray; let usIpa := ch.inner.rest.ipa.usV.toArray.map Units.val
        let (batchPolys, (wF, eF', _, _)) := evalSumcheckRoundsAtChallenges
          (spartanBatchRound ch.inner.rest.beta) spartanBatchBind k 0 rU
          (wPadK, ePadK, EqPoly.evals (MLE.liftPointMSB k r'Y), EqPoly.evals (MLE.liftPointMSB k rX))
          (Array.emptyWithCapacity k)
        let wU := wF.getD 0 0; let eU := eF'.getD 0 0
        let cComb := SpartanCore.combineCommitments C.ipaOps (C.rnifsOps.instCommW U) (C.rnifsOps.instCommE U) ch.inner.rest.alpha
        let ipaPrf := realIPAInteractive C.ipaOps uIpa (C.ckGens ck) (C.ckH ck) cComb rU
          (vecAddScaled wPadK ePadK ch.inner.rest.alpha) (W.rW + ch.inner.rest.alpha * W.rE)
          ch.inner.rest.ipa.wIpa.val usIpa ch.inner.rest.ipa.cIpa ipaRand
        let spPrf : RelaxedR1CSSNARK Comm F :=
          ⟨⟨outerPolys⟩, vA, vB, vC, vE, ⟨innerPolys⟩, vW, ⟨batchPolys⟩, wU, eU, ipaPrf⟩
        let (tr8, cache8) ← (spartanOuterRestTranscriptFold (C := C) ops trOps uIpa shape tr0 U
          outerPolys vA vB vC vE innerPolys vW batchPolys wU eU ipaPrf
          tau rX ch.inner.rIn rY ch.inner.rest.beta rU ch.inner.rest.alpha
          ch.inner.rest.ipa.wIpa.val usIpa ch.inner.rest.ipa.cIpa).run cache
        contProg (spPrf, tr8) cache8) ≤
      collisionSum Q₁ usedSeeds.card (sX + sY + 2 * k + 6) +
        ((2 * sX + sY + 2 * k + 5 : Nat) : ℝ≥0∞) * squeezeTailBound + εCont := by
  intro u x sX sY k abc wPadK ePadK
  have hsX_le : sX ≤ 57 :=
    le_trans shape.ipaKeySize_eq_pow2.2.2.2.2.1 (shape.numRoundsK_le_of_mul_64_lt_USize hck hUS)
  have hsX_att : sX * transcriptSqueezeMaxAttempts < UInt64.size := by
    simp only [transcriptSqueezeMaxAttempts, UInt64.size]; omega
  have hcompEq :
      (do
        let r ← spartanOuterRest_comp (C := C) trOps deriveU? shape ck tr0 U W ipaRand
        match r with | .ok res => contReal res | .error _ => pure errVal) =
      (trOps.squeezeArray tr0 "outer_tau" sX >>= fun ⟨tau, tr1⟩ =>
        romProveSumcheckRounds trOps (spartanOuterRound u) (fun p => #[p.c0, p.c2, p.c3]) spartanOuterBind "outer"
          sX 0 tr1
          (EqPoly.evals tau, MLE.padPow2Zero abc.1 shape.paddedCons,
            MLE.padPow2Zero abc.2.1 shape.paddedCons, MLE.padPow2Zero abc.2.2 shape.paddedCons,
            MLE.padPow2Zero W.E shape.paddedCons)
          (Array.emptyWithCapacity sX) (Array.emptyWithCapacity sX) >>=
          fun ⟨outerPolys, rX, (_, aF, bF, cF, eF), tr2⟩ =>
            let vA := aF.getD 0 0; let vB := bF.getD 0 0; let vC := cF.getD 0 0; let vE := eF.getD 0 0
            let tr2' := trOps.absorbScalarArray tr2 "outer_evals" #[vA, vB, vC, vE]
            spartanInnerRest_comp (C := C) trOps deriveU? shape ck tr2' U W ipaRand rX >>= fun rRes =>
              match rRes with
              | .ok res => contReal (⟨⟨outerPolys⟩, vA, vB, vC, vE, ⟨res.1⟩, res.2.1,
                  ⟨res.2.2.1⟩, res.2.2.2.1, res.2.2.2.2.1, res.2.2.2.2.2.1⟩, res.2.2.2.2.2.2)
              | .error _ => pure errVal) := by
    unfold spartanOuterRest_comp
    simp only [bind_assoc]
    congr 1; funext ⟨tau, tr1⟩
    congr 1; funext ⟨outerPolys, rX, ⟨_, aF, bF, cF, eF⟩, tr2⟩
    congr 1; funext rRes
    rcases rRes with _ | ⟨innerPolys, vW, batchPolys, wU, eU, ipaProof, tr8⟩ <;> simp only [pure_bind]
  rw [hcompEq]
  let progAfterTau : Array F × ROTranscript → Sha256ROSpec.QueryCache → ProbComp (β × Sha256ROSpec.QueryCache) :=
    fun ⟨tau, tr1⟩ cache1 => do
      let rXV ← SampleableType.vector F sX
      let innerCh ← sampleInnerRestChallenges F sY k
      let rX := rXV.toArray; let rY := innerCh.rYV.toArray
      let (outerPolys, (_, aF, bF, cF, eF)) := evalSumcheckRoundsAtChallenges
        (spartanOuterRound u) spartanOuterBind sX 0 rX
        (EqPoly.evals tau, MLE.padPow2Zero abc.1 shape.paddedCons,
          MLE.padPow2Zero abc.2.1 shape.paddedCons, MLE.padPow2Zero abc.2.2 shape.paddedCons,
          MLE.padPow2Zero W.E shape.paddedCons)
        (Array.emptyWithCapacity sX)
      let vA := aF.getD 0 0; let vB := bF.getD 0 0; let vC := cF.getD 0 0; let vE := eF.getD 0 0
      let (innerPolys, _) := evalSumcheckRoundsAtChallenges spartanInnerRound spartanInnerBind sY 0 rY
        (MLE.buildBoundMatrixRowComb shape (EqPoly.evals rX) innerCh.rIn, MLE.assembleSplitZ shape W.W u x)
        (Array.emptyWithCapacity sY)
      let r'Y := rY.extract 1 rY.size
      let vW := MLE.eval (MLE.padPow2Zero W.W shape.paddedVarsHalf) r'Y
      let rU := innerCh.rest.rUV.toArray; let usIpa := innerCh.rest.ipa.usV.toArray.map Units.val
      let (batchPolys, stF) := evalSumcheckRoundsAtChallenges
        (spartanBatchRound innerCh.rest.beta) spartanBatchBind k 0 rU
        (wPadK, ePadK, EqPoly.evals (MLE.liftPointMSB k r'Y), EqPoly.evals (MLE.liftPointMSB k rX))
        (Array.emptyWithCapacity k)
      let wU := stF.1.getD 0 0; let eU := stF.2.1.getD 0 0
      let cComb := SpartanCore.combineCommitments C.ipaOps (C.rnifsOps.instCommW U) (C.rnifsOps.instCommE U) innerCh.rest.alpha
      let ipaPrf := realIPAInteractive C.ipaOps uIpa (C.ckGens ck) (C.ckH ck) cComb rU
        (vecAddScaled wPadK ePadK innerCh.rest.alpha) (W.rW + innerCh.rest.alpha * W.rE)
        innerCh.rest.ipa.wIpa.val usIpa innerCh.rest.ipa.cIpa ipaRand
      let spPrf : RelaxedR1CSSNARK Comm F :=
        ⟨⟨outerPolys⟩, vA, vB, vC, vE, ⟨innerPolys⟩, vW, ⟨batchPolys⟩, wU, eU, ipaPrf⟩
      let (tr2, cache2) ← (sumcheckTranscriptFold ops trOps (fun p : UniPolyDeg3 F => #[p.c0, p.c2, p.c3])
        "outer" outerPolys ⟨0, 0, 0⟩ rX (List.range' 0 sX) tr1).run cache1
      let tr2' := trOps.absorbScalarArray tr2 "outer_evals" #[vA, vB, vC, vE]
      let (tr8, cache8) ← (spartanInnerRestTranscriptFold (C := C) ops trOps uIpa shape tr2' U
        innerPolys vW batchPolys wU eU ipaPrf innerCh.rIn rY innerCh.rest.beta rU innerCh.rest.alpha
        innerCh.rest.ipa.wIpa.val usIpa innerCh.rest.ipa.cIpa).run cache2
      contProg (spPrf, tr8) cache8
  have hsqTau := squeezeArrayStep_cps ops trOps hTrOps tr0 "outer_tau" sX hsX_att baseCache hBase
    initQs usedSeeds ratchetedSeeds cache hInv hSafe
    (fun ⟨tau, tr1⟩ =>
      romProveSumcheckRounds trOps (spartanOuterRound u) (fun p => #[p.c0, p.c2, p.c3]) spartanOuterBind "outer"
        sX 0 tr1
        (EqPoly.evals tau, MLE.padPow2Zero abc.1 shape.paddedCons,
          MLE.padPow2Zero abc.2.1 shape.paddedCons, MLE.padPow2Zero abc.2.2 shape.paddedCons,
          MLE.padPow2Zero W.E shape.paddedCons)
        (Array.emptyWithCapacity sX) (Array.emptyWithCapacity sX) >>=
        fun ⟨outerPolys, rX, (_, aF, bF, cF, eF), tr2⟩ =>
          let vA := aF.getD 0 0; let vB := bF.getD 0 0; let vC := cF.getD 0 0; let vE := eF.getD 0 0
          let tr2' := trOps.absorbScalarArray tr2 "outer_evals" #[vA, vB, vC, vE]
          spartanInnerRest_comp (C := C) trOps deriveU? shape ck tr2' U W ipaRand rX >>= fun rRes =>
            match rRes with
            | .ok res => contReal (⟨⟨outerPolys⟩, vA, vB, vC, vE, ⟨res.1⟩, res.2.1,
                ⟨res.2.2.1⟩, res.2.2.2.1, res.2.2.2.2.1, res.2.2.2.2.2.1⟩, res.2.2.2.2.2.2)
            | .error _ => pure errVal)
    progAfterTau
    (collisionSum Q₁ (usedSeeds.card + 1) sX + (sX : ℝ≥0∞) * squeezeTailBound +
      (collisionSum Q₁ (usedSeeds.card + 1 + sX) (sY + 2 * k + 5) +
        ((sY + 2 * k + 5 : Nat) : ℝ≥0∞) * squeezeTailBound + εCont))
    (fun tauV tr1 cache1 initQs1 usedSeeds1 ratchetedSeeds1 hInv1 hSafe1 hcard1 hinit1 hbt1 => by
      have hinit1' : ∀ q ∈ initQs1, q ∈ initQs := fun q hq => by
        rcases hinit1 q hq with hq0 | ⟨hbq, _⟩
        · exact hq0
        · exact absurd hbq hbt0
      let tau := tauV.toArray
      let progAfterOuter : Array (UniPolyDeg3 F) × Array F ×
          (Array F × Array F × Array F × Array F × Array F) × ROTranscript →
          Sha256ROSpec.QueryCache → ProbComp (β × Sha256ROSpec.QueryCache) :=
        fun ⟨outerPolys, rX, (_, aF, bF, cF, eF), tr2⟩ cache2 => do
          let innerCh ← sampleInnerRestChallenges F sY k
          let vA := aF.getD 0 0; let vB := bF.getD 0 0; let vC := cF.getD 0 0; let vE := eF.getD 0 0
          let rY := innerCh.rYV.toArray
          let (innerPolys, _) := evalSumcheckRoundsAtChallenges spartanInnerRound spartanInnerBind sY 0 rY
            (MLE.buildBoundMatrixRowComb shape (EqPoly.evals rX) innerCh.rIn, MLE.assembleSplitZ shape W.W u x)
            (Array.emptyWithCapacity sY)
          let r'Y := rY.extract 1 rY.size
          let vW := MLE.eval (MLE.padPow2Zero W.W shape.paddedVarsHalf) r'Y
          let rU := innerCh.rest.rUV.toArray; let usIpa := innerCh.rest.ipa.usV.toArray.map Units.val
          let (batchPolys, stF) := evalSumcheckRoundsAtChallenges
            (spartanBatchRound innerCh.rest.beta) spartanBatchBind k 0 rU
            (wPadK, ePadK, EqPoly.evals (MLE.liftPointMSB k r'Y), EqPoly.evals (MLE.liftPointMSB k rX))
            (Array.emptyWithCapacity k)
          let wU := stF.1.getD 0 0; let eU := stF.2.1.getD 0 0
          let cComb := SpartanCore.combineCommitments C.ipaOps (C.rnifsOps.instCommW U) (C.rnifsOps.instCommE U) innerCh.rest.alpha
          let ipaPrf := realIPAInteractive C.ipaOps uIpa (C.ckGens ck) (C.ckH ck) cComb rU
            (vecAddScaled wPadK ePadK innerCh.rest.alpha) (W.rW + innerCh.rest.alpha * W.rE)
            innerCh.rest.ipa.wIpa.val usIpa innerCh.rest.ipa.cIpa ipaRand
          let spPrf : RelaxedR1CSSNARK Comm F :=
            ⟨⟨outerPolys⟩, vA, vB, vC, vE, ⟨innerPolys⟩, vW, ⟨batchPolys⟩, wU, eU, ipaPrf⟩
          let tr2' := trOps.absorbScalarArray tr2 "outer_evals" #[vA, vB, vC, vE]
          let (tr8, cache8) ← (spartanInnerRestTranscriptFold (C := C) ops trOps uIpa shape tr2' U
            innerPolys vW batchPolys wU eU ipaPrf innerCh.rIn rY innerCh.rest.beta rU innerCh.rest.alpha
            innerCh.rest.ipa.wIpa.val usIpa innerCh.rest.ipa.cIpa).run cache2
          contProg (spPrf, tr8) cache8
      have hscO := romProveSumcheckRounds_cps ops trOps hTrOps (spartanOuterRound u)
        (fun p => #[p.c0, p.c2, p.c3]) spartanOuterBind "outer" ⟨0, 0, 0⟩ sX 0 (Nat.zero_le _) tr1
        (EqPoly.evals tau, MLE.padPow2Zero abc.1 shape.paddedCons,
          MLE.padPow2Zero abc.2.1 shape.paddedCons, MLE.padPow2Zero abc.2.2 shape.paddedCons,
          MLE.padPow2Zero W.E shape.paddedCons)
        (Array.emptyWithCapacity sX) (Array.emptyWithCapacity sX) (by simp) (by simp)
        baseCache hBase initQs1 usedSeeds1 ratchetedSeeds1 cache1 hInv1 hSafe1
        (fun ⟨outerPolys, rX, (_, aF, bF, cF, eF), tr2⟩ =>
          let vA := aF.getD 0 0; let vB := bF.getD 0 0; let vC := cF.getD 0 0; let vE := eF.getD 0 0
          let tr2' := trOps.absorbScalarArray tr2 "outer_evals" #[vA, vB, vC, vE]
          spartanInnerRest_comp (C := C) trOps deriveU? shape ck tr2' U W ipaRand rX >>= fun rRes =>
            match rRes with
            | .ok res => contReal (⟨⟨outerPolys⟩, vA, vB, vC, vE, ⟨res.1⟩, res.2.1,
                ⟨res.2.2.1⟩, res.2.2.2.1, res.2.2.2.2.1, res.2.2.2.2.2.1⟩, res.2.2.2.2.2.2)
            | .error _ => pure errVal)
        progAfterOuter
        (collisionSum Q₁ (usedSeeds.card + 1 + sX) (sY + 2 * k + 5) +
          ((sY + 2 * k + 5 : Nat) : ℝ≥0∞) * squeezeTailBound + εCont)
        (fun ⟨outerPolys, rX, (_, aF, bF, cF, eF), tr2⟩ cache2 initQs2 usedSeeds2 ratchetedSeeds2
            hInv2 hSafe2 hcard2 hinit2 hbt2 _ => by
          have hinit2' : ∀ q ∈ initQs2, q ∈ initQs := fun q hq => by
            rcases hinit2 q hq with hq1 | ⟨hbq, _⟩
            · exact hinit1' q hq1
            · exact absurd hbq hbt1
          have hbt2' : tr2.buf.data[0]! ≠ transcriptTagInit := hbt2 hbt1
          let vA := aF.getD 0 0; let vB := bF.getD 0 0; let vC := cF.getD 0 0; let vE := eF.getD 0 0
          let tr2' := trOps.absorbScalarArray tr2 "outer_evals" #[vA, vB, vC, vE]
          obtain ⟨iO, hiO⟩ := hTrOps.absorbScalarArray_buf tr2 "outer_evals" #[vA, vB, vC, vE]
          have hSafe2' : TrSafe baseCache initQs2 usedSeeds2 ratchetedSeeds2 tr2' := by
            simpa [tr2', hiO] using trSafe_absorbItem hSafe2 iO
          have hbt2'_ne : tr2'.buf.data[0]! ≠ transcriptTagInit := by
            rw [show tr2' = tr2.absorbItem iO from hiO, ROTranscript.absorbItem,
              byteArray_append_byte0 (trSafe_buf_size_pos hSafe2)]
            exact hbt2'
          have hin := spartanInnerRest_cps (C := C) ops trOps hTrOps deriveU? uIpa hderive
            shape ck hKey hck hUS tr2' U W hW hE ipaRand rX
            baseCache hBase initQs2 usedSeeds2 ratchetedSeeds2 cache2 hInv2 hSafe2' hbt2'_ne errVal
            (fun res => contReal (⟨⟨outerPolys⟩, vA, vB, vC, vE, ⟨res.1⟩, res.2.1,
              ⟨res.2.2.1⟩, res.2.2.2.1, res.2.2.2.2.1, res.2.2.2.2.2.1⟩, res.2.2.2.2.2.2))
            (fun ⟨innerPolys, vW, batchPolys, wU, eU, ipaPrf, tr8⟩ cache8 =>
              contProg (⟨⟨outerPolys⟩, vA, vB, vC, vE, ⟨innerPolys⟩, vW,
                ⟨batchPolys⟩, wU, eU, ipaPrf⟩, tr8) cache8)
            εCont
            (fun ⟨innerPolys, vW, batchPolys, wU, eU, ipaPrf, tr8⟩ cache8 initQs8 usedSeeds8 ratchetedSeeds8
                hInv8 hSafe8 hcard8 hinit8 hbt8 =>
              hCont _ cache8 initQs8 usedSeeds8 ratchetedSeeds8 hInv8 hSafe8
                (by rw [hcard8, hcard2, hcard1]; omega)
                (fun q hq => hinit2' q (hinit8 q hq)) hbt8)
          rw [hcard2, hcard1] at hin
          exact hin)
      have hL_outer :
          (do
            let rsTail ← SampleableType.vector F (sX - 0)
            let rsFull := (Array.emptyWithCapacity sX) ++ rsTail.toArray
            let (finalPolys, finalState) := evalSumcheckRoundsAtChallenges
              (spartanOuterRound u) spartanOuterBind sX 0 rsFull
              (EqPoly.evals tau, MLE.padPow2Zero abc.1 shape.paddedCons,
                MLE.padPow2Zero abc.2.1 shape.paddedCons, MLE.padPow2Zero abc.2.2 shape.paddedCons,
                MLE.padPow2Zero W.E shape.paddedCons)
              (Array.emptyWithCapacity sX)
            let (tr2, cache2) ← (sumcheckTranscriptFold ops trOps (fun p : UniPolyDeg3 F => #[p.c0, p.c2, p.c3])
              "outer" finalPolys ⟨0, 0, 0⟩ rsFull (List.range' 0 (sX - 0)) tr1).run cache1
            progAfterOuter (finalPolys, rsFull, finalState, tr2) cache2) =ᵈ
          progAfterTau (tau, tr1) cache1 := by
        dsimp only [progAfterOuter, progAfterTau]
        rw [Nat.sub_zero]
        refine EvalDistEq.bind_right (SampleableType.vector F sX) fun rXV => ?_
        rw [show (Array.emptyWithCapacity sX : Array F) ++ rXV.toArray = rXV.toArray from by simp]
        rcases evalSumcheckRoundsAtChallenges (spartanOuterRound u) spartanOuterBind sX 0 rXV.toArray
          (EqPoly.evals tau, MLE.padPow2Zero abc.1 shape.paddedCons,
            MLE.padPow2Zero abc.2.1 shape.paddedCons, MLE.padPow2Zero abc.2.2 shape.paddedCons,
            MLE.padPow2Zero W.E shape.paddedCons)
          (Array.emptyWithCapacity sX) with ⟨outerPolys, _, aF, bF, cF, eF⟩
        dsimp only
        refine (EvalDistEq.bind_bind_swap _ (sampleInnerRestChallenges F sY k) _).trans ?_
        refine EvalDistEq.bind_right (sampleInnerRestChallenges F sY k) fun innerCh => ?_
        rfl
      dsimp only
      refine le_trans (discreteETVDist_triangle _
        (do
          let rsTail ← SampleableType.vector F (sX - 0)
          let rsFull := (Array.emptyWithCapacity sX) ++ rsTail.toArray
          let (finalPolys, finalState) := evalSumcheckRoundsAtChallenges
            (spartanOuterRound u) spartanOuterBind sX 0 rsFull
            (EqPoly.evals tau, MLE.padPow2Zero abc.1 shape.paddedCons,
              MLE.padPow2Zero abc.2.1 shape.paddedCons, MLE.padPow2Zero abc.2.2 shape.paddedCons,
              MLE.padPow2Zero W.E shape.paddedCons)
            (Array.emptyWithCapacity sX)
          let (tr2, cache2) ← (sumcheckTranscriptFold ops trOps (fun p : UniPolyDeg3 F => #[p.c0, p.c2, p.c3])
            "outer" finalPolys ⟨0, 0, 0⟩ rsFull (List.range' 0 (sX - 0)) tr1).run cache1
          progAfterOuter (finalPolys, rsFull, finalState, tr2) cache2)
        (progAfterTau (tau, tr1) cache1)) ?_
      rw [discreteETVDist_eq_zero_of_evalDistEq hL_outer, add_zero]
      rw [hcard1, Nat.sub_zero] at hscO
      exact hscO)
  have hprogEq :
      (do
        let xs ← SampleableType.vector F sX
        let (tr1, cache1) ← programTranscriptSqueezeArray ops.modLimbs ops.toLimbs tr0 "outer_tau" xs.toArray cache
        progAfterTau (xs.toArray, tr1) cache1) =ᵈ
      (do
        let ch ← sampleOuterRestChallenges F sX sY k
        let tau := ch.tauV.toArray; let rX := ch.rXV.toArray; let rY := ch.inner.rYV.toArray
        let (outerPolys, (_, aF, bF, cF, eF)) := evalSumcheckRoundsAtChallenges
          (spartanOuterRound u) spartanOuterBind sX 0 rX
          (EqPoly.evals tau, MLE.padPow2Zero abc.1 shape.paddedCons,
            MLE.padPow2Zero abc.2.1 shape.paddedCons, MLE.padPow2Zero abc.2.2 shape.paddedCons,
            MLE.padPow2Zero W.E shape.paddedCons)
          (Array.emptyWithCapacity sX)
        let vA := aF.getD 0 0; let vB := bF.getD 0 0; let vC := cF.getD 0 0; let vE := eF.getD 0 0
        let (innerPolys, _) := evalSumcheckRoundsAtChallenges spartanInnerRound spartanInnerBind sY 0 rY
          (MLE.buildBoundMatrixRowComb shape (EqPoly.evals rX) ch.inner.rIn, MLE.assembleSplitZ shape W.W u x)
          (Array.emptyWithCapacity sY)
        let r'Y := rY.extract 1 rY.size
        let vW := MLE.eval (MLE.padPow2Zero W.W shape.paddedVarsHalf) r'Y
        let rU := ch.inner.rest.rUV.toArray; let usIpa := ch.inner.rest.ipa.usV.toArray.map Units.val
        let (batchPolys, (wF, eF', _, _)) := evalSumcheckRoundsAtChallenges
          (spartanBatchRound ch.inner.rest.beta) spartanBatchBind k 0 rU
          (wPadK, ePadK, EqPoly.evals (MLE.liftPointMSB k r'Y), EqPoly.evals (MLE.liftPointMSB k rX))
          (Array.emptyWithCapacity k)
        let wU := wF.getD 0 0; let eU := eF'.getD 0 0
        let cComb := SpartanCore.combineCommitments C.ipaOps (C.rnifsOps.instCommW U) (C.rnifsOps.instCommE U) ch.inner.rest.alpha
        let ipaPrf := realIPAInteractive C.ipaOps uIpa (C.ckGens ck) (C.ckH ck) cComb rU
          (vecAddScaled wPadK ePadK ch.inner.rest.alpha) (W.rW + ch.inner.rest.alpha * W.rE)
          ch.inner.rest.ipa.wIpa.val usIpa ch.inner.rest.ipa.cIpa ipaRand
        let spPrf : RelaxedR1CSSNARK Comm F :=
          ⟨⟨outerPolys⟩, vA, vB, vC, vE, ⟨innerPolys⟩, vW, ⟨batchPolys⟩, wU, eU, ipaPrf⟩
        let (tr8, cache8) ← (spartanOuterRestTranscriptFold (C := C) ops trOps uIpa shape tr0 U
          outerPolys vA vB vC vE innerPolys vW batchPolys wU eU ipaPrf
          tau rX ch.inner.rIn rY ch.inner.rest.beta rU ch.inner.rest.alpha
          ch.inner.rest.ipa.wIpa.val usIpa ch.inner.rest.ipa.cIpa).run cache
        contProg (spPrf, tr8) cache8) := by
    unfold sampleOuterRestChallenges
    simp only [bind_assoc, pure_bind, spartanOuterRestTranscriptFold_run]
    refine EvalDistEq.bind_right (SampleableType.vector F sX) fun tauV => ?_
    dsimp only [progAfterTau]
    refine (EvalDistEq.bind_bind_swap _ (SampleableType.vector F sX) _).trans ?_
    refine EvalDistEq.bind_right (SampleableType.vector F sX) fun rXV => ?_
    rcases evalSumcheckRoundsAtChallenges (spartanOuterRound u) spartanOuterBind sX 0 rXV.toArray
      (EqPoly.evals tauV.toArray, MLE.padPow2Zero abc.1 shape.paddedCons,
        MLE.padPow2Zero abc.2.1 shape.paddedCons, MLE.padPow2Zero abc.2.2 shape.paddedCons,
        MLE.padPow2Zero W.E shape.paddedCons)
      (Array.emptyWithCapacity sX) with ⟨outerPolys, _, aF, bF, cF, eF⟩
    dsimp only
    refine (EvalDistEq.bind_bind_swap _ (sampleInnerRestChallenges F sY k) _).trans ?_
    refine EvalDistEq.bind_right (sampleInnerRestChallenges F sY k) fun innerCh => ?_
    rcases evalSumcheckRoundsAtChallenges spartanInnerRound spartanInnerBind sY 0 innerCh.rYV.toArray
      (MLE.buildBoundMatrixRowComb shape (EqPoly.evals rXV.toArray) innerCh.rIn, MLE.assembleSplitZ shape W.W u x)
      (Array.emptyWithCapacity sY) with ⟨innerPolys, innerSt⟩
    dsimp only
    rcases evalSumcheckRoundsAtChallenges (spartanBatchRound innerCh.rest.beta) spartanBatchBind k 0
      innerCh.rest.rUV.toArray
      (wPadK, ePadK, EqPoly.evals (MLE.liftPointMSB k (innerCh.rYV.toArray.extract 1 innerCh.rYV.toArray.size)),
        EqPoly.evals (MLE.liftPointMSB k rXV.toArray))
      (Array.emptyWithCapacity k) with ⟨batchPolys, ⟨wF, eF', cw_, ce_⟩⟩
    rfl
  have hbound :
      ((Q₁ + usedSeeds.card : Nat) : ℝ≥0∞) / (2 ^ 256 : ℝ≥0∞) + (sX : ℝ≥0∞) * squeezeTailBound +
        (collisionSum Q₁ (usedSeeds.card + 1) sX + (sX : ℝ≥0∞) * squeezeTailBound +
          (collisionSum Q₁ (usedSeeds.card + 1 + sX) (sY + 2 * k + 5) +
            ((sY + 2 * k + 5 : Nat) : ℝ≥0∞) * squeezeTailBound + εCont)) =
      collisionSum Q₁ usedSeeds.card (sX + sY + 2 * k + 6) +
        ((2 * sX + sY + 2 * k + 5 : Nat) : ℝ≥0∞) * squeezeTailBound + εCont := by
    rw [← collisionSum_one Q₁ usedSeeds.card]
    have hcs : collisionSum Q₁ usedSeeds.card (sX + sY + 2 * k + 6) =
        collisionSum Q₁ usedSeeds.card 1 +
          collisionSum Q₁ (usedSeeds.card + 1) sX +
          collisionSum Q₁ (usedSeeds.card + 1 + sX) (sY + 2 * k + 5) := by
      rw [show sX + sY + 2 * k + 6 = 1 + sX + (sY + 2 * k + 5) by omega]
      rw [collisionSum_add, collisionSum_add]
      simp only [← Nat.add_assoc]
    rw [hcs]; push_cast; ring
  refine le_trans (discreteETVDist_triangle _
    (do
      let xs ← SampleableType.vector F sX
      let (tr1, cache1) ← programTranscriptSqueezeArray ops.modLimbs ops.toLimbs tr0 "outer_tau" xs.toArray cache
      progAfterTau (xs.toArray, tr1) cache1)
    _) ?_
  rw [discreteETVDist_eq_zero_of_evalDistEq hprogEq, add_zero]
  exact hsqTau.trans (le_of_eq hbound)

private def spartanTranscriptFold {F Comm Jac CK StdInst RelInst G : Type}
    [FieldModel F] [TranscriptField F] [AddCommGroup G]
    [C : LawfulCommitmentCurve F Comm Jac CK StdInst RelInst G]
    (ops : CanonicalSqueezeOps F) (trOps : ROTranscriptOps F Comm)
    (uIpa : Comm) (shape : R1CSShape F) (tr : ROTranscript) (U : RelInst)
    (spPrf : RelaxedR1CSSNARK Comm F)
    (tau rX : Array F) (rIn : F) (rY : Array F)
    (beta : F) (rU : Array F) (alpha wIpa : F) (usIpa : Array F) (cIpa : F) :
    StateT Sha256ROSpec.QueryCache ProbComp ROTranscript :=
  let tr0 := trOps.absorbScalarArray (trOps.absorbScalar
    (trOps.absorbPoint (trOps.absorbPoint
      (ROTranscript.absorbU64 (ROTranscript.absorbU64
        (ROTranscript.absorbU64 tr "spartan_numCons" shape.numCons.toUInt64)
        "spartan_numAux" shape.numAux.toUInt64)
        "spartan_numPub" shape.numPub.toUInt64)
      "spartan_U_commW" (C.rnifsOps.instCommW U))
      "spartan_U_commE" (C.rnifsOps.instCommE U))
      "spartan_U_u" (C.rnifsOps.instU U)) "spartan_U_x" (C.rnifsOps.instX U)
  spartanOuterRestTranscriptFold (C := C) ops trOps uIpa shape tr0 U
    spPrf.outerProof.polys spPrf.vA spPrf.vB spPrf.vC spPrf.vE
    spPrf.innerProof.polys spPrf.vW spPrf.batchProof.polys spPrf.wU spPrf.eU spPrf.ipaProof
    tau rX rIn rY beta rU alpha wIpa usIpa cIpa

private theorem romProveSpartan_cps {F Comm Jac CK StdInst RelInst G β : Type}
    [FieldModel F] [TranscriptField F] [AddCommGroup G]
    [C : LawfulCommitmentCurve F Comm Jac CK StdInst RelInst G]
    [SampleableType F] [SampleableType Fˣ]
    (ops : CanonicalSqueezeOps F) (trOps : ROTranscriptOps F Comm)
    (hTrOps : CanonicalTranscriptOps F Comm ops trOps)
    (spOps : SpartanOps Comm Jac F CK RelInst)
    (hspIpa : spOps.ipaOps = C.ipaOps)
    (hspCW : spOps.instCommW = C.rnifsOps.instCommW)
    (hspCE : spOps.instCommE = C.rnifsOps.instCommE)
    (hspU : spOps.instU = C.rnifsOps.instU)
    (hspX : spOps.instX = C.rnifsOps.instX)
    (hspSz : ∀ c, spOps.ckGensSize c = (C.ckGens c).size)
    (side : String) (deriveU? : Option Comm) (uIpa : Comm) (hderive : deriveU? = some uIpa)
    (shape : R1CSShape F) (ck : CK) (hKey : LawfulCommitmentKey (C := C) ck)
    (hwf : shape.isWellFormed = true)
    (hck : shape.ipaKeySize ≤ (C.ckGens ck).size) (hUS : (C.ckGens ck).size * 64 < USize.size)
    (tr : ROTranscript) (U : RelInst) (W : RelaxedR1CSWitness F)
    (hW : W.W.size = shape.numAux) (hE : W.E.size = shape.numCons)
    (hX : (C.rnifsOps.instX U).size = shape.numPub)
    (ipaRand : IPARandomness F)
    (baseCache : Sha256ROSpec.QueryCache) {Q₁ : Nat}
    (hBase : {q : ByteArray | baseCache q ≠ none}.encard ≤ (Q₁ : ℕ∞))
    (initQs : Finset ByteArray) (usedSeeds ratchetedSeeds : Finset Digest32)
    (cache : Sha256ROSpec.QueryCache)
    (hInv : ProgInv baseCache initQs usedSeeds ratchetedSeeds cache)
    (hSafe : TrSafe baseCache initQs usedSeeds ratchetedSeeds tr)
    (hbt : tr.buf.data[0]! ≠ transcriptTagInit)
    (errVal : β)
    (contReal : RelaxedR1CSSNARK Comm F × ROTranscript → OracleComp Sha256ROSpec β)
    (contProg : RelaxedR1CSSNARK Comm F × ROTranscript → Sha256ROSpec.QueryCache →
      ProbComp (β × Sha256ROSpec.QueryCache))
    (εCont : ℝ≥0∞)
    (hCont : ∀ (res : RelaxedR1CSSNARK Comm F × ROTranscript)
        (cache' : Sha256ROSpec.QueryCache)
        (initQs' : Finset ByteArray) (usedSeeds' ratchetedSeeds' : Finset Digest32),
        ProgInv baseCache initQs' usedSeeds' ratchetedSeeds' cache' →
        TrSafe baseCache initQs' usedSeeds' ratchetedSeeds' res.2 →
        usedSeeds'.card = usedSeeds.card + (shape.numRoundsX + shape.numRoundsY + 2 * shape.numRoundsK + 6) →
        (∀ q ∈ initQs', q ∈ initQs) →
        res.2.buf.data[0]! ≠ transcriptTagInit →
        discreteETVDist
          ((simulateQ Sha256ROSpec.randomOracle (contReal res)).run cache')
          (contProg res cache') ≤ εCont) :
    let u := C.rnifsOps.instU U; let x := C.rnifsOps.instX U
    let sX := shape.numRoundsX; let sY := shape.numRoundsY; let k := shape.numRoundsK
    let abc := shape.mulVecABC (R1CSShape.assembleRelaxed W.W u x)
    let wPadK := MLE.padPow2Zero W.W shape.ipaKeySize
    let ePadK := MLE.padPow2Zero W.E shape.ipaKeySize
    discreteETVDist
      ((simulateQ Sha256ROSpec.randomOracle
        (do
          let r ← romProveSpartan spOps trOps side deriveU? C.ckGens C.ckH shape ck tr U W ipaRand
          match r with | .ok res => contReal res | .error _ => pure errVal)).run cache)
      (do
        let ch ← sampleOuterRestChallenges F sX sY k
        let tau := ch.tauV.toArray; let rX := ch.rXV.toArray; let rY := ch.inner.rYV.toArray
        let (outerPolys, (_, aF, bF, cF, eF)) := evalSumcheckRoundsAtChallenges
          (spartanOuterRound u) spartanOuterBind sX 0 rX
          (EqPoly.evals tau, MLE.padPow2Zero abc.1 shape.paddedCons,
            MLE.padPow2Zero abc.2.1 shape.paddedCons, MLE.padPow2Zero abc.2.2 shape.paddedCons,
            MLE.padPow2Zero W.E shape.paddedCons)
          (Array.emptyWithCapacity sX)
        let vA := aF.getD 0 0; let vB := bF.getD 0 0; let vC := cF.getD 0 0; let vE := eF.getD 0 0
        let (innerPolys, _) := evalSumcheckRoundsAtChallenges spartanInnerRound spartanInnerBind sY 0 rY
          (MLE.buildBoundMatrixRowComb shape (EqPoly.evals rX) ch.inner.rIn, MLE.assembleSplitZ shape W.W u x)
          (Array.emptyWithCapacity sY)
        let r'Y := rY.extract 1 rY.size
        let vW := MLE.eval (MLE.padPow2Zero W.W shape.paddedVarsHalf) r'Y
        let rU := ch.inner.rest.rUV.toArray; let usIpa := ch.inner.rest.ipa.usV.toArray.map Units.val
        let (batchPolys, (wF, eF', _, _)) := evalSumcheckRoundsAtChallenges
          (spartanBatchRound ch.inner.rest.beta) spartanBatchBind k 0 rU
          (wPadK, ePadK, EqPoly.evals (MLE.liftPointMSB k r'Y), EqPoly.evals (MLE.liftPointMSB k rX))
          (Array.emptyWithCapacity k)
        let wU := wF.getD 0 0; let eU := eF'.getD 0 0
        let cComb := SpartanCore.combineCommitments C.ipaOps (C.rnifsOps.instCommW U) (C.rnifsOps.instCommE U) ch.inner.rest.alpha
        let ipaPrf := realIPAInteractive C.ipaOps uIpa (C.ckGens ck) (C.ckH ck) cComb rU
          (vecAddScaled wPadK ePadK ch.inner.rest.alpha) (W.rW + ch.inner.rest.alpha * W.rE)
          ch.inner.rest.ipa.wIpa.val usIpa ch.inner.rest.ipa.cIpa ipaRand
        let spPrf : RelaxedR1CSSNARK Comm F :=
          ⟨⟨outerPolys⟩, vA, vB, vC, vE, ⟨innerPolys⟩, vW, ⟨batchPolys⟩, wU, eU, ipaPrf⟩
        let (tr8, cache8) ← (spartanTranscriptFold (C := C) ops trOps uIpa shape tr U spPrf
          tau rX ch.inner.rIn rY ch.inner.rest.beta rU ch.inner.rest.alpha
          ch.inner.rest.ipa.wIpa.val usIpa ch.inner.rest.ipa.cIpa).run cache
        contProg (spPrf, tr8) cache8) ≤
      collisionSum Q₁ usedSeeds.card (sX + sY + 2 * k + 6) +
        ((2 * sX + sY + 2 * k + 5 : Nat) : ℝ≥0∞) * squeezeTailBound + εCont := by
  intro u x sX sY k abc wPadK ePadK
  let tr0 := trOps.absorbScalarArray (trOps.absorbScalar
    (trOps.absorbPoint (trOps.absorbPoint
      (ROTranscript.absorbU64 (ROTranscript.absorbU64
        (ROTranscript.absorbU64 tr "spartan_numCons" shape.numCons.toUInt64)
        "spartan_numAux" shape.numAux.toUInt64)
        "spartan_numPub" shape.numPub.toUInt64)
      "spartan_U_commW" (C.rnifsOps.instCommW U))
      "spartan_U_commE" (C.rnifsOps.instCommE U))
      "spartan_U_u" (C.rnifsOps.instU U)) "spartan_U_x" (C.rnifsOps.instX U)
  have hcheck : SpartanCore.checkProveInputs spOps side shape ck U W = .ok () := by
    unfold SpartanCore.checkProveInputs
    rw [hspX, hspSz]
    have hnx : ((C.rnifsOps.instX U).size != shape.numPub) = false := by simp [hX]
    have hgs : ((C.ckGens ck).size < shape.ipaKeySize) = false := by simp [hck]
    have hnw : (W.W.size != shape.numAux) = false := by simp [hW]
    have hne : (W.E.size != shape.numCons) = false := by simp [hE]
    simp [hwf, hnx, hgs, hnw, hne]
  have hrealEq :
      (do
        let r ← romProveSpartan spOps trOps side deriveU? C.ckGens C.ckH shape ck tr U W ipaRand
        match r with | .ok res => contReal res | .error _ => pure errVal) =
      (do
        let r ← spartanOuterRest_comp (C := C) trOps deriveU? shape ck tr0 U W ipaRand
        match r with | .ok res => contReal res | .error _ => pure errVal) := by
    unfold romProveSpartan spartanOuterRest_comp spartanInnerRest_comp spartanBatchIPA_comp
    rw [hcheck, hspIpa, hspCW, hspCE, hspU, hspX]
    simp only [bind_assoc]
    congr 1; funext ⟨tau, tr1⟩
    congr 1; funext ⟨outerPolys, rX, ⟨_, aF, bF, cF, eF⟩, tr2⟩
    congr 1; funext ⟨rIn, tr3⟩
    congr 1; funext ⟨innerPolys, rY, _, tr4⟩
    congr 1; funext ⟨beta, tr5⟩
    congr 1; funext ⟨batchPolys, rU, ⟨wF, eF', cw_, ce_⟩, tr6⟩
    congr 1; funext ⟨alpha, tr7⟩
    congr 1; funext ipaRes
    rcases ipaRes with _ | ⟨ipaProof, tr8⟩ <;> simp only [pure_bind]
  rw [hrealEq]
  obtain ⟨iCW, hiCW⟩ := hTrOps.absorbPoint_buf _ "spartan_U_commW" (C.rnifsOps.instCommW U)
  obtain ⟨iCE, hiCE⟩ := hTrOps.absorbPoint_buf _ "spartan_U_commE" (C.rnifsOps.instCommE U)
  obtain ⟨iU, hiU⟩ := hTrOps.absorbScalar_buf _ "spartan_U_u" (C.rnifsOps.instU U)
  obtain ⟨iX, hiX⟩ := hTrOps.absorbScalarArray_buf _ "spartan_U_x" (C.rnifsOps.instX U)
  have htr0_fold : tr0 = [TranscriptItem.u64 "spartan_numCons" shape.numCons.toUInt64,
      .u64 "spartan_numAux" shape.numAux.toUInt64, .u64 "spartan_numPub" shape.numPub.toUInt64,
      iCW, iCE, iU, iX].foldl ROTranscript.absorbItem tr := by
    dsimp only [tr0]
    rw [hiCW, hiCE, hiU, hiX]; rfl
  obtain ⟨hSafe0, _, hb0, _⟩ := htr0_fold ▸ trSafe_fold_absorb hSafe
    [.u64 "spartan_numCons" shape.numCons.toUInt64, .u64 "spartan_numAux" shape.numAux.toUInt64,
     .u64 "spartan_numPub" shape.numPub.toUInt64, iCW, iCE, iU, iX]
  have hbt0 : tr0.buf.data[0]! ≠ transcriptTagInit := fun heq => hbt (hb0.symm.trans heq)
  exact spartanOuterRest_cps ops trOps hTrOps deriveU? uIpa hderive shape ck hKey hck hUS
    tr0 U W hW hE ipaRand baseCache hBase initQs usedSeeds ratchetedSeeds cache hInv hSafe0 hbt0
    errVal contReal contProg εCont hCont

private structure BranchChallenges (F : Type) [Monoid F] (sX sY k : Nat) where
  rho : Fˣ
  outer : OuterRestChallenges F sX sY k

private def sampleBranchChallenges (F : Type) [Monoid F] [SampleableType F] [SampleableType Fˣ]
    (sX sY k : Nat) : ProbComp (BranchChallenges F sX sY k) := do
  let rho ← $ᵗ Fˣ
  let outer ← sampleOuterRestChallenges F sX sY k
  pure ⟨rho, outer⟩

private def branchRatchets {F : Type} (shape : R1CSShape F) : Nat :=
  shape.numRoundsX + shape.numRoundsY + 2 * shape.numRoundsK + 7

private def branchSqueezesCount {F : Type} (shape : R1CSShape F) : Nat :=
  2 * shape.numRoundsX + shape.numRoundsY + 2 * shape.numRoundsK + 6

private theorem foldInstance_x_size {F Comm Jac CK StdInst RelInst G : Type}
    [FieldModel F] [TranscriptField F] [AddCommGroup G]
    [C : LawfulCommitmentCurve F Comm Jac CK StdInst RelInst G]
    (U1 U2 : RelInst) (commT : Comm) (rho : F) :
    (C.rnifsOps.instX (RelaxedNIFSCore.foldInstance C.rnifsOps U1 U2 commT rho)).size =
      max (C.rnifsOps.instX U1).size (C.rnifsOps.instX U2).size := by
  simp [RelaxedNIFSCore.foldInstance, C.relX_mk, vecAddScaled_size]

private theorem foldWitness_W_size {F : Type} [FieldModel F]
    (W1 W2 : RelaxedR1CSWitness F) (T : Array F) (rT rho : F) :
    (RelaxedNIFSCore.foldWitness W1 W2 T rT rho).W.size = max W1.W.size W2.W.size := by
  have h : RelaxedNIFSCore.foldWitness W1 W2 T rT rho =
      { W := vecAddScaled W1.W W2.W rho
        E := vecAddScaled (vecAddScaled W1.E T rho) W2.E (rho * rho)
        rW := W1.rW + rho * W2.rW
        rE := W1.rE + rho * rT + (rho * rho) * W2.rE } := by
    unfold RelaxedNIFSCore.foldWitness; split_ifs <;> rfl
  rw [h]; exact vecAddScaled_size _ _ _

private theorem foldWitness_E_size {F : Type} [FieldModel F]
    (W1 W2 : RelaxedR1CSWitness F) (T : Array F) (rT rho : F) :
    (RelaxedNIFSCore.foldWitness W1 W2 T rT rho).E.size =
      max (max W1.E.size T.size) W2.E.size := by
  have h : RelaxedNIFSCore.foldWitness W1 W2 T rT rho =
      { W := vecAddScaled W1.W W2.W rho
        E := vecAddScaled (vecAddScaled W1.E T rho) W2.E (rho * rho)
        rW := W1.rW + rho * W2.rW
        rE := W1.rE + rho * rT + (rho * rho) * W2.rE } := by
    unfold RelaxedNIFSCore.foldWitness; split_ifs <;> rfl
  rw [h]; dsimp only; rw [vecAddScaled_size, vecAddScaled_size]

private theorem realCompressionBranchInteractive_eq
    {F Comm Jac CK StdInst RelInst G : Type}
    [FieldModel F] [TranscriptField F] [AddCommGroup G]
    [C : LawfulCommitmentCurve F Comm Jac CK StdInst RelInst G]
    (shape : R1CSShape F) (ck : CK) (uIpa : Comm)
    (U1 : RelInst) (W1 : RelaxedR1CSWitness F)
    (rnd : RandomRelaxedSeed F) (ipaRand : IPARandomness F)
    (ρ : F) (tau rX : Array F) (rIn : F) (rY : Array F) (beta : F) (rU : Array F)
    (alpha wIpa : F) (usIpa : Array F) (cIpa : F) :
    realCompressionBranchInteractive C.rnifsOps C.ipaOps C.commitBlindedAffine
      C.ckGens C.ckH shape ck uIpa U1 W1 rnd ipaRand ρ tau rX rIn rY beta rU alpha wIpa usIpa cIpa =
    (let zRand := R1CSShape.assembleRelaxed rnd.W rnd.u rnd.x
     let eRand := C.rnifsOps.computeRandE shape rnd.u zRand
     let uRand := C.rnifsOps.mkInst
       (C.commitBlindedAffine ck rnd.W rnd.rW)
       (C.commitBlindedAffine ck eRand rnd.rE) rnd.u rnd.x
     let wRand : RelaxedR1CSWitness F := ⟨rnd.W, eRand, rnd.rW, rnd.rE⟩
     let z1 := R1CSShape.assembleRelaxed W1.W (C.rnifsOps.instU U1) (C.rnifsOps.instX U1)
     let tVec := C.rnifsOps.computeCrossTermFast shape (C.rnifsOps.instU U1) rnd.u z1 zRand
     let commT := C.commitBlindedAffine ck tVec rnd.rT
     let uStar := RelaxedNIFSCore.foldInstance C.rnifsOps U1 uRand commT ρ
     let wStar := RelaxedNIFSCore.foldWitness W1 wRand tVec rnd.rT ρ
     let u := C.rnifsOps.instU uStar; let x := C.rnifsOps.instX uStar
     let sX := shape.numRoundsX; let sY := shape.numRoundsY; let k := shape.numRoundsK
     let abc := shape.mulVecABC (R1CSShape.assembleRelaxed wStar.W u x)
     let (outerPolys, (_, aF, bF, cF, eF)) := evalSumcheckRoundsAtChallenges
       (spartanOuterRound u) spartanOuterBind sX 0 rX
       (EqPoly.evals tau, MLE.padPow2Zero abc.1 shape.paddedCons,
         MLE.padPow2Zero abc.2.1 shape.paddedCons, MLE.padPow2Zero abc.2.2 shape.paddedCons,
         MLE.padPow2Zero wStar.E shape.paddedCons)
       (Array.emptyWithCapacity sX)
     let vA := aF.getD 0 0; let vB := bF.getD 0 0; let vC := cF.getD 0 0; let vE := eF.getD 0 0
     let (innerPolys, _) := evalSumcheckRoundsAtChallenges spartanInnerRound spartanInnerBind sY 0 rY
       (MLE.buildBoundMatrixRowComb shape (EqPoly.evals rX) rIn, MLE.assembleSplitZ shape wStar.W u x)
       (Array.emptyWithCapacity sY)
     let r'Y := rY.extract 1 rY.size
     let vW := MLE.eval (MLE.padPow2Zero wStar.W shape.paddedVarsHalf) r'Y
     let wPadK := MLE.padPow2Zero wStar.W shape.ipaKeySize
     let ePadK := MLE.padPow2Zero wStar.E shape.ipaKeySize
     let (batchPolys, (wF, eF', _, _)) := evalSumcheckRoundsAtChallenges
       (spartanBatchRound beta) spartanBatchBind k 0 rU
       (wPadK, ePadK, EqPoly.evals (MLE.liftPointMSB k r'Y), EqPoly.evals (MLE.liftPointMSB k rX))
       (Array.emptyWithCapacity k)
     let wU := wF.getD 0 0; let eU := eF'.getD 0 0
     let cComb := SpartanCore.combineCommitments C.ipaOps
       (C.rnifsOps.instCommW uStar) (C.rnifsOps.instCommE uStar) alpha
     let ipaPrf := realIPAInteractive C.ipaOps uIpa (C.ckGens ck) (C.ckH ck) cComb rU
       (vecAddScaled wPadK ePadK alpha) (wStar.rW + alpha * wStar.rE) wIpa usIpa cIpa ipaRand
     (⟨uRand, commT⟩, ⟨⟨outerPolys⟩, vA, vB, vC, vE, ⟨innerPolys⟩, vW, ⟨batchPolys⟩, wU, eU, ipaPrf⟩)) := by
  unfold realCompressionBranchInteractive spartanOuterRound spartanOuterBind
    spartanInnerRound spartanInnerBind spartanBatchRound spartanBatchBind
  rfl

private theorem programCompressionBranchTranscript_run {F Comm Jac CK StdInst RelInst G β : Type}
    [FieldModel F] [TranscriptField F] [AddCommGroup G]
    [C : LawfulCommitmentCurve F Comm Jac CK StdInst RelInst G]
    (ops : CanonicalSqueezeOps F) (trOps : ROTranscriptOps F Comm)
    (uIpa : Comm) (shape : R1CSShape F) (trInit : ROTranscript)
    (U1 : RelInst) (rnPrf : RelaxedNIFSProof RelInst Comm) (spPrf : RelaxedR1CSSNARK Comm F)
    (ρ : F) (tau rX : Array F) (rIn : F) (rY : Array F)
    (beta : F) (rU : Array F) (alpha wIpa : F) (usIpa : Array F) (cIpa : F)
    (cache : Sha256ROSpec.QueryCache)
    (kCont : Sha256ROSpec.QueryCache → ProbComp β) :
    (do
      let ((), cache') ← (programCompressionBranchTranscript C.rnifsOps C.ipaOps trOps
        ops.modLimbs ops.toLimbs uIpa shape trInit U1 rnPrf spPrf
        ρ tau rX rIn rY beta rU alpha wIpa usIpa cIpa).run cache
      kCont cache') =
    (do
      let tr9 := trOps.absorbPoint (trOps.absorbScalarArray (trOps.absorbScalar
        (trOps.absorbPoint (trOps.absorbPoint
          (trOps.absorbScalarArray (trOps.absorbScalar
            (trOps.absorbPoint (trOps.absorbPoint trInit "rnifs_U1_commW" (C.rnifsOps.instCommW U1))
              "rnifs_U1_commE" (C.rnifsOps.instCommE U1)) "rnifs_U1_u" (C.rnifsOps.instU U1))
            "rnifs_U1_x" (C.rnifsOps.instX U1)) "rnifs_U2_commW" (C.rnifsOps.instCommW rnPrf.U2))
          "rnifs_U2_commE" (C.rnifsOps.instCommE rnPrf.U2)) "rnifs_U2_u" (C.rnifsOps.instU rnPrf.U2))
        "rnifs_U2_x" (C.rnifsOps.instX rnPrf.U2)) "rnifs_commT" rnPrf.commT
      let (trP1, cacheP1) ← (programTranscriptSqueeze ops.modLimbs ops.toLimbs true tr9 "rnifs_rho" ρ).run cache
      let uStar := RelaxedNIFSCore.foldInstance C.rnifsOps U1 rnPrf.U2 rnPrf.commT ρ
      let (_, cache8) ← (spartanTranscriptFold (C := C) ops trOps uIpa shape trP1 uStar spPrf
        tau rX rIn rY beta rU alpha wIpa usIpa cIpa).run cacheP1
      kCont cache8) := by
  unfold programCompressionBranchTranscript spartanTranscriptFold spartanOuterRestTranscriptFold
    spartanInnerRestTranscriptFold spartanBatchIPATranscriptFold ipaFullTranscriptFold
  simp only [StateT.run_bind, StateT.run_pure, pure_bind, bind_assoc, C.rnifsOps_affineInf]

private theorem romCompressionBranch_cps {F Comm Jac CK StdInst RelInst G β : Type}
    [FieldModel F] [TranscriptField F] [AddCommGroup G]
    [C : LawfulCommitmentCurve F Comm Jac CK StdInst RelInst G]
    [LawfulRNIFSCurve F Comm Jac CK StdInst RelInst G]
    [SampleableType F] [SampleableType Fˣ]
    (ops : CanonicalSqueezeOps F) (trOps : ROTranscriptOps F Comm)
    (hTrOps : CanonicalTranscriptOps F Comm ops trOps)
    (spOps : SpartanOps Comm Jac F CK RelInst)
    (hspIpa : spOps.ipaOps = C.ipaOps)
    (hspCW : spOps.instCommW = C.rnifsOps.instCommW)
    (hspCE : spOps.instCommE = C.rnifsOps.instCommE)
    (hspU : spOps.instU = C.rnifsOps.instU)
    (hspX : spOps.instX = C.rnifsOps.instX)
    (hspSz : ∀ c, spOps.ckGensSize c = (C.ckGens c).size)
    (side : String) (deriveU? : Option Comm) (uIpa : Comm) (hderive : deriveU? = some uIpa)
    (shape : R1CSShape F) (ck : CK) (hKey : LawfulCommitmentKey (C := C) ck)
    (hwf : shape.isWellFormed = true) (hpub : 1 ≤ shape.numPub)
    (hck : shape.ipaKeySize ≤ (C.ckGens ck).size) (hUS : (C.ckGens ck).size * 64 < USize.size)
    (tr : ROTranscript) (U1 : RelInst) (W1 : RelaxedR1CSWitness F)
    (hW1 : W1.W.size = shape.numAux) (hE1 : W1.E.size = shape.numCons)
    (hX1 : (C.rnifsOps.instX U1).size = shape.numPub)
    (rnd : RandomRelaxedSeed F) (hrW : rnd.W.size = shape.numAux) (hrX : rnd.x.size = shape.numPub)
    (ipaRand : IPARandomness F)
    (baseCache : Sha256ROSpec.QueryCache) {Q₁ : Nat}
    (hBase : {q : ByteArray | baseCache q ≠ none}.encard ≤ (Q₁ : ℕ∞))
    (initQs : Finset ByteArray) (usedSeeds ratchetedSeeds : Finset Digest32)
    (cache : Sha256ROSpec.QueryCache)
    (hInv : ProgInv baseCache initQs usedSeeds ratchetedSeeds cache)
    (hSafe : TrSafe baseCache initQs usedSeeds ratchetedSeeds tr)
    (errVal : β)
    (contReal : RelaxedNIFSProof RelInst Comm × RelaxedR1CSSNARK Comm F →
      OracleComp Sha256ROSpec β)
    (contProg : RelaxedNIFSProof RelInst Comm × RelaxedR1CSSNARK Comm F →
      Sha256ROSpec.QueryCache → ProbComp (β × Sha256ROSpec.QueryCache))
    (εCont : ℝ≥0∞)
    (hCont : ∀ (res : RelaxedNIFSProof RelInst Comm × RelaxedR1CSSNARK Comm F)
        (cache' : Sha256ROSpec.QueryCache)
        (initQs' : Finset ByteArray) (usedSeeds' ratchetedSeeds' : Finset Digest32),
        ProgInv baseCache initQs' usedSeeds' ratchetedSeeds' cache' →
        usedSeeds'.card = usedSeeds.card + branchRatchets shape →
        (∀ q ∈ initQs', q ∈ initQs ∨
          (tr.buf.data[0]! = transcriptTagInit ∧ 0 < q.size ∧ q.extract 0 tr.buf.size = tr.buf)) →
        discreteETVDist
          ((simulateQ Sha256ROSpec.randomOracle (contReal res)).run cache')
          (contProg res cache') ≤ εCont) :
    discreteETVDist
      ((simulateQ Sha256ROSpec.randomOracle
        (do
          let .ok (uRand, wRand) :=
            RelaxedNIFSCore.sampleRandomSatisfyingRelaxed side C.rnifsOps shape ck rnd
            | return errVal
          let rn ← romProveRelaxedNIFS C.rnifsOps trOps shape ck tr U1 W1 uRand wRand rnd.rT
          let .ok (zkFold, uStar, wStar, trP1) := rn | return errVal
          let sp ← romProveSpartan spOps trOps side deriveU? C.ckGens C.ckH shape ck trP1 uStar wStar ipaRand
          let .ok (snark, _) := sp | return errVal
          contReal (zkFold, snark))).run cache)
      (do
        let ch ← sampleBranchChallenges F shape.numRoundsX shape.numRoundsY shape.numRoundsK
        let tau := ch.outer.tauV.toArray
        let rX := ch.outer.rXV.toArray
        let rY := ch.outer.inner.rYV.toArray
        let rU := ch.outer.inner.rest.rUV.toArray
        let usIpa := ch.outer.inner.rest.ipa.usV.toArray.map Units.val
        let (rnPrf, spPrf) := realCompressionBranchInteractive C.rnifsOps C.ipaOps C.commitBlindedAffine
          C.ckGens C.ckH shape ck uIpa U1 W1 rnd ipaRand ch.rho.val tau rX ch.outer.inner.rIn rY
          ch.outer.inner.rest.beta rU ch.outer.inner.rest.alpha ch.outer.inner.rest.ipa.wIpa.val
          usIpa ch.outer.inner.rest.ipa.cIpa
        let ((), cache8) ← (programCompressionBranchTranscript C.rnifsOps C.ipaOps trOps
          ops.modLimbs ops.toLimbs uIpa shape tr U1 rnPrf spPrf ch.rho.val tau rX
          ch.outer.inner.rIn rY ch.outer.inner.rest.beta rU ch.outer.inner.rest.alpha
          ch.outer.inner.rest.ipa.wIpa.val usIpa ch.outer.inner.rest.ipa.cIpa).run cache
        contProg (rnPrf, spPrf) cache8) ≤
      collisionSum Q₁ usedSeeds.card (branchRatchets shape) +
        ((branchSqueezesCount shape : Nat) : ℝ≥0∞) * squeezeTailBound + εCont := by
  have hmin : shape.minGenerators ≤ (C.ckGens ck).size := by
    rw [R1CSShape.minGenerators]
    exact le_trans (max_le (ArrayLemmas.numAux_le_ipaKeySize shape) (ArrayLemmas.numCons_le_ipaKeySize shape)) hck
  have ⟨hsmp, hW2, hE2, hX2⟩ := sampleRandomSatisfyingRelaxed_eq_real side hKey shape hwf hmin hpub rnd hrW hrX
  let zRand := R1CSShape.assembleRelaxed rnd.W rnd.u rnd.x
  let eRand := C.rnifsOps.computeRandE shape rnd.u zRand
  let uRand := C.rnifsOps.mkInst
    (C.commitBlindedAffine ck rnd.W rnd.rW) (C.commitBlindedAffine ck eRand rnd.rE) rnd.u rnd.x
  let wRand : RelaxedR1CSWitness F := ⟨rnd.W, eRand, rnd.rW, rnd.rE⟩
  let tVec := C.rnifsOps.computeCrossTermFast shape (C.rnifsOps.instU U1) (C.rnifsOps.instU uRand)
    (R1CSShape.assembleRelaxed W1.W (C.rnifsOps.instU U1) (C.rnifsOps.instX U1))
    (R1CSShape.assembleRelaxed wRand.W (C.rnifsOps.instU uRand) (C.rnifsOps.instX uRand))
  let commT := C.commitBlindedAffine ck tVec rnd.rT
  have huRandU : C.rnifsOps.instU uRand = rnd.u := by simp [uRand, C.relU_mk]
  have huRandX : C.rnifsOps.instX uRand = rnd.x := by simp [uRand, C.relX_mk]
  have hT_sz : tVec.size = shape.numCons := by
    dsimp only [tVec]; rw [LawfulRNIFSCurve.computeCrossTermFast_eq, computeCrossTermGeneral_size]
  have hrealEq :
      (do
        let .ok (uRand', wRand') :=
          RelaxedNIFSCore.sampleRandomSatisfyingRelaxed side C.rnifsOps shape ck rnd
          | return errVal
        let rn ← romProveRelaxedNIFS C.rnifsOps trOps shape ck tr U1 W1 uRand' wRand' rnd.rT
        let .ok (zkFold, uStar, wStar, trP1) := rn | return errVal
        let sp ← romProveSpartan spOps trOps side deriveU? C.ckGens C.ckH shape ck trP1 uStar wStar ipaRand
        let .ok (snark, _) := sp | return errVal
        contReal (zkFold, snark)) =
      (do
        let r ← romProveRelaxedNIFS C.rnifsOps trOps shape ck tr U1 W1 uRand wRand rnd.rT
        match r with
        | .ok rnRes =>
            do
              let sp ← romProveSpartan spOps trOps side deriveU? C.ckGens C.ckH shape ck
                rnRes.2.2.2 rnRes.2.1 rnRes.2.2.1 ipaRand
              match sp with
              | .ok res => contReal (rnRes.1, res.1)
              | .error _ => pure errVal
        | .error _ => pure errVal) := by
    rw [hsmp]; dsimp only
    congr 1; funext rn
    rcases rn with _ | ⟨zkFold, uStar, wStar, trP1⟩
    · rfl
    · dsimp only; congr 1; funext sp
      rcases sp with _ | ⟨snark, tr8⟩ <;> rfl
  rw [hrealEq]
  let progAfterRho : RelaxedNIFSProof RelInst Comm × RelInst × RelaxedR1CSWitness F × ROTranscript →
      Sha256ROSpec.QueryCache → ProbComp (β × Sha256ROSpec.QueryCache) :=
    fun ⟨zkFold, uStar, wStar, trP1⟩ cache1 => do
      let ch ← sampleOuterRestChallenges F shape.numRoundsX shape.numRoundsY shape.numRoundsK
      let u := C.rnifsOps.instU uStar; let x := C.rnifsOps.instX uStar
      let sX := shape.numRoundsX; let sY := shape.numRoundsY; let k := shape.numRoundsK
      let abc := shape.mulVecABC (R1CSShape.assembleRelaxed wStar.W u x)
      let wPadK := MLE.padPow2Zero wStar.W shape.ipaKeySize
      let ePadK := MLE.padPow2Zero wStar.E shape.ipaKeySize
      let tau := ch.tauV.toArray; let rX := ch.rXV.toArray; let rY := ch.inner.rYV.toArray
      let (outerPolys, (_, aF, bF, cF, eF)) := evalSumcheckRoundsAtChallenges
        (spartanOuterRound u) spartanOuterBind sX 0 rX
        (EqPoly.evals tau, MLE.padPow2Zero abc.1 shape.paddedCons,
          MLE.padPow2Zero abc.2.1 shape.paddedCons, MLE.padPow2Zero abc.2.2 shape.paddedCons,
          MLE.padPow2Zero wStar.E shape.paddedCons)
        (Array.emptyWithCapacity sX)
      let vA := aF.getD 0 0; let vB := bF.getD 0 0; let vC := cF.getD 0 0; let vE := eF.getD 0 0
      let (innerPolys, _) := evalSumcheckRoundsAtChallenges spartanInnerRound spartanInnerBind sY 0 rY
        (MLE.buildBoundMatrixRowComb shape (EqPoly.evals rX) ch.inner.rIn, MLE.assembleSplitZ shape wStar.W u x)
        (Array.emptyWithCapacity sY)
      let r'Y := rY.extract 1 rY.size
      let vW := MLE.eval (MLE.padPow2Zero wStar.W shape.paddedVarsHalf) r'Y
      let rU := ch.inner.rest.rUV.toArray; let usIpa := ch.inner.rest.ipa.usV.toArray.map Units.val
      let (batchPolys, stF) := evalSumcheckRoundsAtChallenges
        (spartanBatchRound ch.inner.rest.beta) spartanBatchBind k 0 rU
        (wPadK, ePadK, EqPoly.evals (MLE.liftPointMSB k r'Y), EqPoly.evals (MLE.liftPointMSB k rX))
        (Array.emptyWithCapacity k)
      let wU := stF.1.getD 0 0; let eU := stF.2.1.getD 0 0
      let cComb := SpartanCore.combineCommitments C.ipaOps (C.rnifsOps.instCommW uStar) (C.rnifsOps.instCommE uStar) ch.inner.rest.alpha
      let ipaPrf := realIPAInteractive C.ipaOps uIpa (C.ckGens ck) (C.ckH ck) cComb rU
        (vecAddScaled wPadK ePadK ch.inner.rest.alpha) (wStar.rW + ch.inner.rest.alpha * wStar.rE)
        ch.inner.rest.ipa.wIpa.val usIpa ch.inner.rest.ipa.cIpa ipaRand
      let spPrf : RelaxedR1CSSNARK Comm F :=
        ⟨⟨outerPolys⟩, vA, vB, vC, vE, ⟨innerPolys⟩, vW, ⟨batchPolys⟩, wU, eU, ipaPrf⟩
      let (_, cache8) ← (spartanTranscriptFold (C := C) ops trOps uIpa shape trP1 uStar spPrf
        tau rX ch.inner.rIn rY ch.inner.rest.beta rU ch.inner.rest.alpha
        ch.inner.rest.ipa.wIpa.val usIpa ch.inner.rest.ipa.cIpa).run cache1
      contProg (zkFold, spPrf) cache8
  have hrnifs := romProveRelaxedNIFS_cps ops trOps hTrOps shape ck hKey hwf hmin tr
    U1 W1 hW1 hE1 hX1 uRand wRand hW2 hE2 hX2 rnd.rT baseCache hBase
    initQs usedSeeds ratchetedSeeds cache hInv hSafe errVal
    (fun rnRes => do
      let sp ← romProveSpartan spOps trOps side deriveU? C.ckGens C.ckH shape ck
        rnRes.2.2.2 rnRes.2.1 rnRes.2.2.1 ipaRand
      match sp with
      | .ok res => contReal (rnRes.1, res.1)
      | .error _ => pure errVal)
    progAfterRho
    (collisionSum Q₁ (usedSeeds.card + 1) (shape.numRoundsX + shape.numRoundsY + 2 * shape.numRoundsK + 6) +
      ((2 * shape.numRoundsX + shape.numRoundsY + 2 * shape.numRoundsK + 5 : Nat) : ℝ≥0∞) * squeezeTailBound + εCont)
    (fun rho trP1 cache1 initQs1 usedSeeds1 ratchetedSeeds1
        hInv1 hSafe1 hcard1 hinit1 hbt1 => by
      let uStar := RelaxedNIFSCore.foldInstance C.rnifsOps U1 uRand commT rho
      let wStar := RelaxedNIFSCore.foldWitness W1 wRand tVec rnd.rT rho
      have hWstar : wStar.W.size = shape.numAux := by
        dsimp only [wStar]; rw [foldWitness_W_size, hW1, hW2, max_self]
      have hEstar : wStar.E.size = shape.numCons := by
        dsimp only [wStar]; rw [foldWitness_E_size, hE1, hT_sz, hE2, max_self, max_self]
      have hXstar : (C.rnifsOps.instX uStar).size = shape.numPub := by
        dsimp only [uStar]; rw [foldInstance_x_size, hX1, hX2, max_self]
      dsimp only [progAfterRho]
      have hsp := romProveSpartan_cps ops trOps hTrOps spOps hspIpa hspCW hspCE hspU hspX hspSz
        side deriveU? uIpa hderive shape ck hKey hwf hck hUS trP1 uStar wStar
        hWstar hEstar hXstar ipaRand baseCache hBase initQs1 usedSeeds1 ratchetedSeeds1 cache1
        hInv1 hSafe1 hbt1 errVal
        (fun res => contReal ({ U2 := uRand, commT := commT }, res.1))
        (fun res cache8 => contProg ({ U2 := uRand, commT := commT }, res.1) cache8)
        εCont
        (fun res cache8 initQs8 usedSeeds8 ratchetedSeeds8 hInv8 hSafe8 hcard8 hinit8 _ =>
          hCont ({ U2 := uRand, commT := commT }, res.1) cache8 initQs8 usedSeeds8 ratchetedSeeds8 hInv8
            (by rw [hcard8, hcard1]; unfold branchRatchets; omega)
            (fun q hq => hinit1 q (hinit8 q hq)))
      rw [hcard1] at hsp
      exact hsp)
  have hprogEq :
      (do
        let rho ← $ᵗ Fˣ
        let (trP1, cacheP1) ← (programTranscriptSqueeze ops.modLimbs ops.toLimbs true
          (trOps.absorbPoint (trOps.absorbScalarArray (trOps.absorbScalar
            (trOps.absorbPoint (trOps.absorbPoint
              (trOps.absorbScalarArray (trOps.absorbScalar
                (trOps.absorbPoint (trOps.absorbPoint tr "rnifs_U1_commW" (C.rnifsOps.instCommW U1))
                  "rnifs_U1_commE" (C.rnifsOps.instCommE U1)) "rnifs_U1_u" (C.rnifsOps.instU U1))
                "rnifs_U1_x" (C.rnifsOps.instX U1)) "rnifs_U2_commW" (C.rnifsOps.instCommW uRand))
              "rnifs_U2_commE" (C.rnifsOps.instCommE uRand)) "rnifs_U2_u" (C.rnifsOps.instU uRand))
            "rnifs_U2_x" (C.rnifsOps.instX uRand)) "rnifs_commT" commT) "rnifs_rho" rho.val).run cache
        progAfterRho ({ U2 := uRand, commT := commT },
          RelaxedNIFSCore.foldInstance C.rnifsOps U1 uRand commT rho.val,
          RelaxedNIFSCore.foldWitness W1 wRand tVec rnd.rT rho.val, trP1) cacheP1) =ᵈ
      (do
        let ch ← sampleBranchChallenges F shape.numRoundsX shape.numRoundsY shape.numRoundsK
        let tau := ch.outer.tauV.toArray
        let rX := ch.outer.rXV.toArray
        let rY := ch.outer.inner.rYV.toArray
        let rU := ch.outer.inner.rest.rUV.toArray
        let usIpa := ch.outer.inner.rest.ipa.usV.toArray.map Units.val
        let (rnPrf, spPrf) := realCompressionBranchInteractive C.rnifsOps C.ipaOps C.commitBlindedAffine
          C.ckGens C.ckH shape ck uIpa U1 W1 rnd ipaRand ch.rho.val tau rX ch.outer.inner.rIn rY
          ch.outer.inner.rest.beta rU ch.outer.inner.rest.alpha ch.outer.inner.rest.ipa.wIpa.val
          usIpa ch.outer.inner.rest.ipa.cIpa
        let ((), cache8) ← (programCompressionBranchTranscript C.rnifsOps C.ipaOps trOps
          ops.modLimbs ops.toLimbs uIpa shape tr U1 rnPrf spPrf ch.rho.val tau rX
          ch.outer.inner.rIn rY ch.outer.inner.rest.beta rU ch.outer.inner.rest.alpha
          ch.outer.inner.rest.ipa.wIpa.val usIpa ch.outer.inner.rest.ipa.cIpa).run cache
        contProg (rnPrf, spPrf) cache8) := by
    unfold sampleBranchChallenges sampleOuterRestChallenges sampleInnerRestChallenges
      sampleBatchIPAChallenges sampleIPAChallenges
    simp only [bind_assoc, pure_bind]
    simp_rw [realCompressionBranchInteractive_eq, programCompressionBranchTranscript_run]
    refine EvalDistEq.bind_right ($ᵗ Fˣ) fun rho => ?_
    dsimp only [progAfterRho]
    refine (EvalDistEq.bind_bind_swap _ (sampleOuterRestChallenges F shape.numRoundsX shape.numRoundsY shape.numRoundsK) _).trans ?_
    unfold sampleOuterRestChallenges sampleInnerRestChallenges sampleBatchIPAChallenges sampleIPAChallenges
    simp only [bind_assoc, pure_bind]
    refine EvalDistEq.bind_right (SampleableType.vector F shape.numRoundsX) fun tauV => ?_
    refine EvalDistEq.bind_right (SampleableType.vector F shape.numRoundsX) fun rXV => ?_
    refine EvalDistEq.bind_right ($ᵗ F) fun rIn => ?_
    refine EvalDistEq.bind_right (SampleableType.vector F shape.numRoundsY) fun rYV => ?_
    refine EvalDistEq.bind_right ($ᵗ F) fun beta => ?_
    refine EvalDistEq.bind_right (SampleableType.vector F shape.numRoundsK) fun rUV => ?_
    refine EvalDistEq.bind_right ($ᵗ F) fun alpha => ?_
    refine EvalDistEq.bind_right ($ᵗ Fˣ) fun wIpa => ?_
    refine EvalDistEq.bind_right (SampleableType.vector Fˣ shape.numRoundsK) fun usV => ?_
    refine EvalDistEq.bind_right ($ᵗ F) fun cIpa => ?_
    dsimp only [zRand, eRand, uRand, wRand, tVec, commT]
    simp only [C.relU_mk, C.relX_mk]
    rcases evalSumcheckRoundsAtChallenges
      (spartanOuterRound (C.rnifsOps.instU (RelaxedNIFSCore.foldInstance C.rnifsOps U1
        (C.rnifsOps.mkInst (C.commitBlindedAffine ck rnd.W rnd.rW)
          (C.commitBlindedAffine ck (C.rnifsOps.computeRandE shape rnd.u
            (R1CSShape.assembleRelaxed rnd.W rnd.u rnd.x)) rnd.rE) rnd.u rnd.x)
        (C.commitBlindedAffine ck (C.rnifsOps.computeCrossTermFast shape (C.rnifsOps.instU U1) rnd.u
          (R1CSShape.assembleRelaxed W1.W (C.rnifsOps.instU U1) (C.rnifsOps.instX U1))
          (R1CSShape.assembleRelaxed rnd.W rnd.u rnd.x)) rnd.rT) rho.val)))
      spartanOuterBind shape.numRoundsX 0 rXV.toArray _ (Array.emptyWithCapacity shape.numRoundsX) with
      ⟨outerPolys, _, aF, bF, cF, eF⟩
    rcases evalSumcheckRoundsAtChallenges spartanInnerRound spartanInnerBind shape.numRoundsY 0 rYV.toArray
      _ (Array.emptyWithCapacity shape.numRoundsY) with ⟨innerPolys, innerSt⟩
    rcases evalSumcheckRoundsAtChallenges (spartanBatchRound beta) spartanBatchBind shape.numRoundsK 0 rUV.toArray
      _ (Array.emptyWithCapacity shape.numRoundsK) with ⟨batchPolys, ⟨wF, eF', cw_, ce_⟩⟩
    rfl
  have hbound :
      ((Q₁ + usedSeeds.card : Nat) : ℝ≥0∞) / (2 ^ 256 : ℝ≥0∞) + squeezeTailBound +
        (collisionSum Q₁ (usedSeeds.card + 1) (shape.numRoundsX + shape.numRoundsY + 2 * shape.numRoundsK + 6) +
          ((2 * shape.numRoundsX + shape.numRoundsY + 2 * shape.numRoundsK + 5 : Nat) : ℝ≥0∞) * squeezeTailBound + εCont) =
      collisionSum Q₁ usedSeeds.card (branchRatchets shape) +
        ((branchSqueezesCount shape : Nat) : ℝ≥0∞) * squeezeTailBound + εCont := by
    rw [← collisionSum_one Q₁ usedSeeds.card]
    have hcs : collisionSum Q₁ usedSeeds.card (branchRatchets shape) =
        collisionSum Q₁ usedSeeds.card 1 +
          collisionSum Q₁ (usedSeeds.card + 1) (shape.numRoundsX + shape.numRoundsY + 2 * shape.numRoundsK + 6) := by
      unfold branchRatchets
      rw [show shape.numRoundsX + shape.numRoundsY + 2 * shape.numRoundsK + 7 =
        1 + (shape.numRoundsX + shape.numRoundsY + 2 * shape.numRoundsK + 6) by omega]
      rw [collisionSum_add]
    rw [hcs]; unfold branchSqueezesCount; push_cast; ring
  rw [discreteETVDist_eq_of_evalDistEq_right hprogEq, ← hbound]
  exact hrnifs

end BranchProgramming

section LayerAAssembly

private theorem roQueryBound_sha_cache_le {α : Type} {Q₁ : Nat}
    (adv₁ : OracleComp (unifSpec + NovaROSpec) α)
    (hQ₁ : IsROQueryBound adv₁ Q₁)
    {z : α × NovaROSpec.QueryCache}
    (hz : z ∈ support ((simulateQ
      ((QueryImpl.ofLift unifSpec (StateT NovaROSpec.QueryCache ProbComp)) +
        NovaROSpec.randomOracle) adv₁).run ∅)) :
    {q : ByteArray | z.2 (.inl q) ≠ none}.encard ≤ (Q₁ : ℕ∞) := by
  let impl := (QueryImpl.ofLift unifSpec (StateT NovaROSpec.QueryCache ProbComp)) +
    NovaROSpec.randomOracle
  have key := hQ₁.resource_le_add_of_mem_support_run_simulateQ
    (fun c : NovaROSpec.QueryCache => ({q : ByteArray | c (.inl q) ≠ none}).encard)
    (fun t c w hw => by
      rcases t with i | q
      · change w ∈ support (do
            let a ← (liftM (unifSpec.query i) : ProbComp (unifSpec.Range i))
            pure (a, c)) at hw
        rw [mem_support_bind_iff] at hw
        obtain ⟨_, -, hv⟩ := hw
        rw [support_pure, Set.mem_singleton_iff] at hv
        subst hv
        simp
      · change w ∈ support ((NovaROSpec.randomOracle q).run c) at hw
        rw [_root_.randomOracle.run_eq] at hw
        rcases hc : c q with _ | u <;> rw [hc] at hw
        · rw [mem_support_bind_iff] at hw
          obtain ⟨v, -, hv⟩ := hw
          rw [support_pure, Set.mem_singleton_iff] at hv
          subst hv
          cases q with
          | inl qSha =>
            have hsub : {q' : ByteArray | (c.cacheQuery (.inl qSha) v) (.inl q') ≠ none} ⊆
                insert qSha {q' : ByteArray | c (.inl q') ≠ none} := by
              intro q' hq'
              by_cases heq : q' = qSha
              · exact heq ▸ Set.mem_insert _ _
              · exact Set.mem_insert_of_mem _ (by simpa [OracleSpec.QueryCache.cacheQuery, heq] using hq')
            calc ({q' : ByteArray | (c.cacheQuery (.inl qSha) v) (.inl q') ≠ none}).encard
                ≤ (insert qSha {q' : ByteArray | c (.inl q') ≠ none}).encard :=
                    Set.encard_le_encard hsub
              _ ≤ ({q' : ByteArray | c (.inl q') ≠ none}).encard + 1 := Set.encard_insert_le _ _
              _ = ({q' : ByteArray | c (.inl q') ≠ none}).encard +
                    if (Sum.inr (.inl qSha) : (unifSpec + NovaROSpec).Domain).isRight then 1 else 0 := by simp
          | inr qNifs =>
            have heqSet : {q' : ByteArray | (c.cacheQuery (.inr qNifs) v) (.inl q') ≠ none} =
                {q' : ByteArray | c (.inl q') ≠ none} := by
              ext q'; simp [OracleSpec.QueryCache.cacheQuery]
            rw [heqSet]
            simp
        · rw [support_pure, Set.mem_singleton_iff] at hw
          subst hw
          simp)
    hz
  simpa using key

private theorem simulateQ_nova_liftSha256 {β : Type}
    (oa : OracleComp Sha256ROSpec β) (cache : NovaROSpec.QueryCache) :
    (simulateQ NovaROSpec.randomOracle (liftM oa : OracleComp NovaROSpec β)).run cache =
      liftSha256CacheProg (simulateQ Sha256ROSpec.randomOracle oa).run cache := by
  have hpar := OracleComp.map_run_simulateQ_parallelStateT_randomOracle
    (spec₁ := Sha256ROSpec) (spec₂ := PallasNIFSROSpec + VestaNIFSROSpec)
    (liftComp oa NovaROSpec) (cache.fst, cache.snd)
  have hinv : (OracleSpec.QueryCache.addEquiv Sha256ROSpec (PallasNIFSROSpec + VestaNIFSROSpec))
      (cache.fst, cache.snd) = cache :=
    (OracleSpec.QueryCache.addEquiv Sha256ROSpec (PallasNIFSROSpec + VestaNIFSROSpec)).right_inv cache
  rw [hinv] at hpar
  rw [← OracleComp.liftComp_eq_liftM, ← hpar]
  rw [QueryImpl.run_simulateQ_parallelStateT_liftComp_left]
  simp only [map_eq_bind_pure_comp, bind_assoc, pure_bind, Function.comp_apply,
    Prod.map_apply, id_eq, liftSha256CacheProg]
  refine bind_congr fun x => ?_
  congr 2
  ext q
  cases q <;> rfl

private theorem simulateQ_nova_vestaNIFS
    (inp2 : CycleNovaNIFSInput 2 4 VestaFp) (cache : NovaROSpec.QueryCache) :
    (simulateQ NovaROSpec.randomOracle
      (liftM (VestaNIFSROSpec.query inp2 : OracleComp (PallasNIFSROSpec + VestaNIFSROSpec) VestaFp) :
        OracleComp NovaROSpec VestaFp)).run cache =ᵈ
      (match cache (.inr (.inr inp2)) with
      | Option.some v => pure (v, cache)
      | Option.none => (do
          let v ← $ᵗ VestaFp
          pure (v, cache.cacheQuery (.inr (.inr inp2)) v))) := by
  have hq : (liftM (VestaNIFSROSpec.query inp2 : OracleComp (PallasNIFSROSpec + VestaNIFSROSpec) VestaFp) :
      OracleComp NovaROSpec VestaFp) = NovaROSpec.query (.inr (.inr inp2)) := by
    rw [OracleComp.liftM_eq_liftComp_liftM (superSpec := PallasNIFSROSpec + VestaNIFSROSpec)]
    simp only [OracleComp.liftComp_def, liftM, monadLift, MonadLift.monadLift,
      MonadLiftT.monadLift, OracleSpec.query, simulateQ]
    rfl
  rw [hq, simulateQ_spec_query, _root_.randomOracle.run_eq]
  rcases cache (.inr (.inr inp2)) with _ | v
  · dsimp only
    exact EvalDistEq.bind_left ((evalDistEq_iff_evalDist_eq (α := VestaFp)).mpr rfl) _
  · dsimp only
    exact EvalDistEq.refl _

private theorem discreteETVDist_liftSha256CacheProg_le {α : Type}
    (m₁ m₂ : StateT Sha256ROSpec.QueryCache ProbComp α) (cache : NovaROSpec.QueryCache) :
    discreteETVDist (liftSha256CacheProg m₁ cache) (liftSha256CacheProg m₂ cache) ≤
      discreteETVDist (m₁ ⟨fun q => cache.toFn (.inl q)⟩) (m₂ ⟨fun q => cache.toFn (.inl q)⟩) := by
  let f : α × Sha256ROSpec.QueryCache → α × NovaROSpec.QueryCache := fun p =>
    (p.1, ⟨fun | .inl q => p.2.toFn q | .inr q => cache.toFn (.inr q)⟩)
  have heq : ∀ m : StateT Sha256ROSpec.QueryCache ProbComp α,
      liftSha256CacheProg m cache = f <$> m ⟨fun q => cache.toFn (.inl q)⟩ := fun m => by
    unfold liftSha256CacheProg
    rw [map_eq_bind_pure_comp]
    rfl
  rw [heq m₁, heq m₂]
  exact discreteETVDist_map_le _ _ f

private theorem byteArrayHasU64LE_inj {ba : ByteArray} {off : Nat} {u₁ u₂ : UInt64}
    (h₁ : BellaNova.MSM.ByteArrayHasU64LE ba off u₁)
    (h₂ : BellaNova.MSM.ByteArrayHasU64LE ba off u₂) : u₁ = u₂ := by
  have g₁ := byteArrayHasU64LE_get! h₁
  have g₂ := byteArrayHasU64LE_get! h₂
  rw [← uint64_pack_bytes_reconstruct u₁, ← uint64_pack_bytes_reconstruct u₂]
  have b0 : u₁.toUInt8 = u₂.toUInt8 := g₁.1.symm.trans g₂.1
  have b1 : (u₁ >>> 8).toUInt8 = (u₂ >>> 8).toUInt8 := g₁.2.1.symm.trans g₂.2.1
  have b2 : (u₁ >>> 16).toUInt8 = (u₂ >>> 16).toUInt8 := g₁.2.2.1.symm.trans g₂.2.2.1
  have b3 : (u₁ >>> 24).toUInt8 = (u₂ >>> 24).toUInt8 := g₁.2.2.2.1.symm.trans g₂.2.2.2.1
  have b4 : (u₁ >>> 32).toUInt8 = (u₂ >>> 32).toUInt8 := g₁.2.2.2.2.1.symm.trans g₂.2.2.2.2.1
  have b5 : (u₁ >>> 40).toUInt8 = (u₂ >>> 40).toUInt8 := g₁.2.2.2.2.2.1.symm.trans g₂.2.2.2.2.2.1
  have b6 : (u₁ >>> 48).toUInt8 = (u₂ >>> 48).toUInt8 := g₁.2.2.2.2.2.2.1.symm.trans g₂.2.2.2.2.2.2.1
  have b7 : (u₁ >>> 56).toUInt8 = (u₂ >>> 56).toUInt8 := g₁.2.2.2.2.2.2.2.symm.trans g₂.2.2.2.2.2.2.2
  rw [b0, b1, b2, b3, b4, b5, b6, b7]

private theorem byteArrayHasLimbs4LE_inj {ba : ByteArray} {off : Nat} {l₁ l₂ : Limbs4}
    (h₁ : BellaNova.MSM.ByteArrayHasLimbs4LE ba off l₁)
    (h₂ : BellaNova.MSM.ByteArrayHasLimbs4LE ba off l₂) : l₁ = l₂ := by
  cases l₁; cases l₂
  have h0 := byteArrayHasU64LE_inj h₁.1 h₂.1
  have h1 := byteArrayHasU64LE_inj h₁.2.1 h₂.2.1
  have h2 := byteArrayHasU64LE_inj h₁.2.2.1 h₂.2.2.1
  have h3 := byteArrayHasU64LE_inj h₁.2.2.2 h₂.2.2.2
  congr

private theorem pushLimbs4LE_get0 {ba : ByteArray} (v : Limbs4) (hba : 0 < ba.size) :
    (BellaNova.MSM.pushLimbs4LE ba v).data[0]'(by
      show 0 < (BellaNova.MSM.pushLimbs4LE ba v).size
      rw [BellaNova.MSM.pushLimbs4LE_size]; omega) =
    ba.data[0]'(by show 0 < ba.size; exact hba) := by
  unfold BellaNova.MSM.pushLimbs4LE
  rw [BellaNova.MSM.pushU64LE_get_lt _ _ (by
        rw [BellaNova.MSM.pushU64LE_size, BellaNova.MSM.pushU64LE_size,
          BellaNova.MSM.pushU64LE_size]; omega),
      BellaNova.MSM.pushU64LE_get_lt _ _ (by
        rw [BellaNova.MSM.pushU64LE_size, BellaNova.MSM.pushU64LE_size]; omega),
      BellaNova.MSM.pushU64LE_get_lt _ _ (by rw [BellaNova.MSM.pushU64LE_size]; omega),
      BellaNova.MSM.pushU64LE_get_lt _ _ hba]

private theorem byteArray_get0!_eq {a b : ByteArray}
    (ha : 0 < a.data.size) (hb : 0 < b.data.size) (h : a.data[0]'ha = b.data[0]'hb) :
    a.data[0]! = b.data[0]! := by
  rw [getElem!_pos a.data 0 ha, getElem!_pos b.data 0 hb]
  exact h

private theorem pushLimbs4LE_get0! {ba : ByteArray} (v : Limbs4) (hba : 0 < ba.size) :
    (BellaNova.MSM.pushLimbs4LE ba v).data[0]! = ba.data[0]! :=
  byteArray_get0!_eq
    (by show 0 < (BellaNova.MSM.pushLimbs4LE ba v).size; rw [BellaNova.MSM.pushLimbs4LE_size]; omega)
    hba (pushLimbs4LE_get0 v hba)

private theorem pushLimbs4LE_byte0 (b : UInt8) (x y : Limbs4) :
    (BellaNova.MSM.pushLimbs4LE (BellaNova.MSM.pushLimbs4LE (ByteArray.mk #[b]) x) y).data[0]! = b := by
  have hlt1 : (0 : Nat) < (ByteArray.mk #[b]).size := by simp [ByteArray.size]
  have hlt2 : (0 : Nat) < (BellaNova.MSM.pushLimbs4LE (ByteArray.mk #[b]) x).size := by
    rw [BellaNova.MSM.pushLimbs4LE_size]; omega
  rw [pushLimbs4LE_get0! y hlt2, pushLimbs4LE_get0! x hlt1]
  rfl

private theorem encodeCanonicalPointBytes_size {F : Type} (toLimbs : F → Limbs4)
    (isInf : Bool) (x y : F) :
    (encodeCanonicalPointBytes toLimbs isInf x y).size = 65 := by
  unfold encodeCanonicalPointBytes
  by_cases hi : isInf
  · simp only [hi, ↓reduceIte, BellaNova.MSM.pushLimbs4LE_size]; rfl
  · simp only [hi, Bool.false_eq_true, ↓reduceIte, BellaNova.MSM.pushLimbs4LE_size]; rfl

private theorem encodeCanonicalPointBytes_byte0 {F : Type} (toLimbs : F → Limbs4)
    (isInf : Bool) (x y : F) :
    (encodeCanonicalPointBytes toLimbs isInf x y).data[0]! = if isInf then 1 else 0 := by
  cases isInf
  · simp [encodeCanonicalPointBytes, pushLimbs4LE_byte0]
  · simp [encodeCanonicalPointBytes, pushLimbs4LE_byte0]

private theorem vesta_encodeCanonicalPointBytes_inj {p₁ p₂ : BellaNova.Vesta.Affine}
    (hp₁ : p₁.isOnCurve = true) (hp₂ : p₂.isOnCurve = true)
    (heq : encodeCanonicalPointBytes VestaFp.toLimbs4 p₁.isInf p₁.x p₁.y =
      encodeCanonicalPointBytes VestaFp.toLimbs4 p₂.isInf p₂.x p₂.y) : p₁ = p₂ := by
  have hb0 : (encodeCanonicalPointBytes VestaFp.toLimbs4 p₁.isInf p₁.x p₁.y).data[0]! =
      (encodeCanonicalPointBytes VestaFp.toLimbs4 p₂.isInf p₂.x p₂.y).data[0]! := by
    rw [heq]
  rw [encodeCanonicalPointBytes_byte0, encodeCanonicalPointBytes_byte0] at hb0
  have hinf : p₁.isInf = p₂.isInf := by
    by_cases hi1 : p₁.isInf <;> by_cases hi2 : p₂.isInf <;> simp [hi1, hi2] at hb0 ⊢
  cases hi1 : p₁.isInf
  · rw [hi1] at hinf
    have hi2 := hinf.symm
    simp only [encodeCanonicalPointBytes, hi1, hi2, Bool.false_eq_true, ↓reduceIte] at heq
    have hx1 : BellaNova.MSM.ByteArrayHasLimbs4LE
        (BellaNova.MSM.pushLimbs4LE (BellaNova.MSM.pushLimbs4LE (ByteArray.mk #[0]) p₁.x.toLimbs4) p₁.y.toLimbs4)
        1 p₁.x.toLimbs4 :=
      BellaNova.MSM.byteArrayHasLimbs4LE_pushLimbs4LE_old
        (BellaNova.MSM.byteArrayHasLimbs4LE_pushLimbs4LE_self (ByteArray.mk #[0]) p₁.x.toLimbs4) p₁.y.toLimbs4
    have hx2 : BellaNova.MSM.ByteArrayHasLimbs4LE
        (BellaNova.MSM.pushLimbs4LE (BellaNova.MSM.pushLimbs4LE (ByteArray.mk #[0]) p₁.x.toLimbs4) p₁.y.toLimbs4)
        1 p₂.x.toLimbs4 := by
      rw [heq]
      exact BellaNova.MSM.byteArrayHasLimbs4LE_pushLimbs4LE_old
        (BellaNova.MSM.byteArrayHasLimbs4LE_pushLimbs4LE_self (ByteArray.mk #[0]) p₂.x.toLimbs4) p₂.y.toLimbs4
    have hy1 : BellaNova.MSM.ByteArrayHasLimbs4LE
        (BellaNova.MSM.pushLimbs4LE (BellaNova.MSM.pushLimbs4LE (ByteArray.mk #[0]) p₁.x.toLimbs4) p₁.y.toLimbs4)
        33 p₁.y.toLimbs4 := by
      have hs := BellaNova.MSM.byteArrayHasLimbs4LE_pushLimbs4LE_self
        (BellaNova.MSM.pushLimbs4LE (ByteArray.mk #[0]) p₁.x.toLimbs4) p₁.y.toLimbs4
      rwa [BellaNova.MSM.pushLimbs4LE_size] at hs
    have hy2 : BellaNova.MSM.ByteArrayHasLimbs4LE
        (BellaNova.MSM.pushLimbs4LE (BellaNova.MSM.pushLimbs4LE (ByteArray.mk #[0]) p₁.x.toLimbs4) p₁.y.toLimbs4)
        33 p₂.y.toLimbs4 := by
      rw [heq]
      have hs := BellaNova.MSM.byteArrayHasLimbs4LE_pushLimbs4LE_self
        (BellaNova.MSM.pushLimbs4LE (ByteArray.mk #[0]) p₂.x.toLimbs4) p₂.y.toLimbs4
      rwa [BellaNova.MSM.pushLimbs4LE_size] at hs
    have hlx := byteArrayHasLimbs4LE_inj hx1 hx2
    have hly := byteArrayHasLimbs4LE_inj hy1 hy2
    have hnx : p₁.x.toNat = p₂.x.toNat := congrArg Limbs4.toNat hlx
    have hny : p₁.y.toNat = p₂.y.toNat := congrArg Limbs4.toNat hly
    have hx := FieldModel.toNat_injective (F := VestaFp) hnx
    have hy := FieldModel.toNat_injective (F := VestaFp) hny
    cases p₁; cases p₂; simp only [BellaNova.Vesta.Affine.mk.injEq] at *
    exact ⟨hx, hy, hi1.trans hi2.symm⟩
  · rw [hi1] at hinf
    have hi2 := hinf.symm
    have ⟨hx1, hy1⟩ := ((BellaNova.Vesta.Affine.isOnCurve_iff p₁).mp hp₁).1 hi1
    have ⟨hx2, hy2⟩ := ((BellaNova.Vesta.Affine.isOnCurve_iff p₂).mp hp₂).1 hi2
    cases p₁; cases p₂; simp only [BellaNova.Vesta.Affine.mk.injEq] at *
    exact ⟨hx1.trans hx2.symm, hy1.trans hy2.symm, hi1.trans hi2.symm⟩

private theorem vesta_commitBlindedAffine_inj {arity : Nat} {UserH : Type}
    {pp : PublicParams arity UserH} (hGen : ValidNovaZKGenerators pp)
    (hPed2 : Vesta.PedersenHomomorphic pp.ckSecondary)
    {v : Array PallasFp} (hv : v.size ≤ pp.ckSecondary.gens.size)
    {r₁ r₂ : PallasFp}
    (heq : BellaNova.Vesta.commitBlindedAffine pp.ckSecondary v r₁ =
      BellaNova.Vesta.commitBlindedAffine pp.ckSecondary v r₂) : r₁ = r₂ := by
  let _ : Module PallasFp Vesta.VestaCurve :=
    FieldModel.moduleOfOrderDvd (Vesta.curveOrder_of_affine hGen.orderSecondary)
  have h1 : Vesta.toMathlib (BellaNova.Vesta.commitBlindedAffine pp.ckSecondary v r₁) =
      (∑ i ∈ Finset.range v.size,
        (FieldModel.toNat (v.getD i 0)) • Vesta.toMathlib (pp.ckSecondary.gens.getD i BellaNova.Vesta.Affine.inf)) +
      (FieldModel.toNat r₁) • Vesta.toMathlib pp.ckSecondary.h :=
    hPed2.commitBlindedAffine_toG v r₁ hv
  have h2 : Vesta.toMathlib (BellaNova.Vesta.commitBlindedAffine pp.ckSecondary v r₂) =
      (∑ i ∈ Finset.range v.size,
        (FieldModel.toNat (v.getD i 0)) • Vesta.toMathlib (pp.ckSecondary.gens.getD i BellaNova.Vesta.Affine.inf)) +
      (FieldModel.toNat r₂) • Vesta.toMathlib pp.ckSecondary.h :=
    hPed2.commitBlindedAffine_toG v r₂ hv
  have hG := congrArg Vesta.toMathlib heq
  rw [h1, h2] at hG
  have hsmul : (r₁.toNat) • Vesta.toMathlib pp.ckSecondary.h =
      (r₂.toNat) • Vesta.toMathlib pp.ckSecondary.h := add_left_cancel hG
  change r₁ • Vesta.toMathlib pp.ckSecondary.h = r₂ • Vesta.toMathlib pp.ckSecondary.h at hsmul
  exact (ValidNovaZKGenerators.bijectiveSecondary hGen).1 hsmul

private theorem trPrim_trSec_ne_and_size (trBase : ROTranscript) :
    let trPrim := trBase.absorbU64 "curve_branch" 0
    let trSec := trBase.absorbU64 "curve_branch" 1
    trPrim.buf.size = trSec.buf.size ∧ trPrim.buf ≠ trSec.buf := by
  dsimp only [ROTranscript.absorbU64, ROTranscript.absorbItem]
  refine ⟨by simp [ByteArray.size_append, TranscriptItem.encodeBytes, encodeUInt64LE_size], ?_⟩
  intro heq
  have hitem := byteArray_append_inj_right heq
  exact absurd hitem (by decide)

private theorem romInitCompressedTranscript_buf_size {arity : Nat} (ppDigest : PPDigest)
    (numSteps : Nat) (z0 zi : Vector VestaFp arity)
    (rU1 : Pallas.RelaxedR1CSInstance) (rU2 : Vesta.RelaxedR1CSInstance)
    (l_u2 : Vesta.R1CSInstance) (ri1 : VestaFp) (ri2 : PallasFp)
    (p₁ p₂ : BellaNova.Vesta.Affine) :
    (romInitCompressedTranscript ppDigest numSteps z0 zi rU1 rU2 l_u2 ⟨p₁⟩ ri1 ri2).buf.size =
      (romInitCompressedTranscript ppDigest numSteps z0 zi rU1 rU2 l_u2 ⟨p₂⟩ ri1 ri2).buf.size := by
  unfold romInitCompressedTranscript
  generalize (ROTranscript.init "bellanova/nova/compressed_snark/v1"
    |>.absorbVesta "pp_primary" ppDigest.primary
    |>.absorbPallas "pp_secondary" ppDigest.secondary
    |>.absorbVesta "num_steps" (VestaFp.ofNat numSteps)
    |>.absorbVestaArray "z0" z0.toArray
    |>.absorbVestaArray "zi" zi.toArray
    |>.absorbPallasPoint "rU1_commW" rU1.commW
    |>.absorbPallasPoint "rU1_commE" rU1.commE
    |>.absorbVesta "rU1_u" rU1.u
    |>.absorbVestaArray "rU1_x" rU1.x
    |>.absorbVestaPoint "rU2_commW" rU2.commW
    |>.absorbVestaPoint "rU2_commE" rU2.commE
    |>.absorbPallas "rU2_u" rU2.u
    |>.absorbPallasArray "rU2_x" rU2.x
    |>.absorbVestaPoint "l_u2_commW" l_u2.commW
    |>.absorbPallasArray "l_u2_x" l_u2.x) = trPre
  simp only [ROTranscript.absorbVestaPoint, ROTranscript.absorbVesta, ROTranscript.absorbPallas,
    ROTranscript.absorbItem, TranscriptItem.encodeBytes, ByteArray.size_append,
    encodeCanonicalPointBytes_size]

private theorem romInitCompressedTranscript_inj_commT {arity : Nat} (ppDigest : PPDigest)
    (numSteps : Nat) (z0 zi : Vector VestaFp arity)
    (rU1 : Pallas.RelaxedR1CSInstance) (rU2 : Vesta.RelaxedR1CSInstance)
    (l_u2 : Vesta.R1CSInstance) (ri1 : VestaFp) (ri2 : PallasFp)
    {p₁ p₂ : BellaNova.Vesta.Affine} (hp₁ : p₁.isOnCurve = true) (hp₂ : p₂.isOnCurve = true)
    (heq : (romInitCompressedTranscript ppDigest numSteps z0 zi rU1 rU2 l_u2 ⟨p₁⟩ ri1 ri2).buf =
      (romInitCompressedTranscript ppDigest numSteps z0 zi rU1 rU2 l_u2 ⟨p₂⟩ ri1 ri2).buf) :
    p₁ = p₂ := by
  unfold romInitCompressedTranscript at heq
  generalize (ROTranscript.init "bellanova/nova/compressed_snark/v1"
    |>.absorbVesta "pp_primary" ppDigest.primary
    |>.absorbPallas "pp_secondary" ppDigest.secondary
    |>.absorbVesta "num_steps" (VestaFp.ofNat numSteps)
    |>.absorbVestaArray "z0" z0.toArray
    |>.absorbVestaArray "zi" zi.toArray
    |>.absorbPallasPoint "rU1_commW" rU1.commW
    |>.absorbPallasPoint "rU1_commE" rU1.commE
    |>.absorbVesta "rU1_u" rU1.u
    |>.absorbVestaArray "rU1_x" rU1.x
    |>.absorbVestaPoint "rU2_commW" rU2.commW
    |>.absorbVestaPoint "rU2_commE" rU2.commE
    |>.absorbPallas "rU2_u" rU2.u
    |>.absorbPallasArray "rU2_x" rU2.x
    |>.absorbVestaPoint "l_u2_commW" l_u2.commW
    |>.absorbPallasArray "l_u2_x" l_u2.x) = trPre at heq
  simp only [ROTranscript.absorbVestaPoint, ROTranscript.absorbVesta, ROTranscript.absorbPallas,
    ROTranscript.absorbItem, TranscriptItem.encodeBytes, ByteArray.append_assoc] at heq
  have h1 := byteArray_append_inj_right (byteArray_append_inj_right heq)
  have h2 := (byteArray_append_inj_left rfl h1).1
  exact vesta_encodeCanonicalPointBytes_inj hp₁ hp₂ h2

private theorem evalDist_prefixSet_le {α : Type} [SampleableType α]
    (trFn : α → ByteArray)
    (htrSize : ∀ r₁ r₂ : α, (trFn r₁).size = (trFn r₂).size)
    (htrInj : Function.Injective trFn)
    (shaCache : Sha256ROSpec.QueryCache) {Q₁ : Nat}
    (hBase : {q : ByteArray | shaCache q ≠ none}.encard ≤ (Q₁ : ℕ∞)) :
    let bad : Set α := {r | ∃ q : ByteArray, shaCache q ≠ none ∧
      q.size ≥ (trFn r).size ∧ q.extract 0 (trFn r).size = trFn r}
    (let : MeasurableSpace α := ⊤
     𝒟[$ᵗ α] bad ≤ (Q₁ : ℝ≥0∞) / (Nat.card α : ℝ≥0∞)) := by
  classical
  let bad : Set α := {r | ∃ q : ByteArray, shaCache q ≠ none ∧
    q.size ≥ (trFn r).size ∧ q.extract 0 (trFn r).size = trFn r}
  let S : Set ByteArray := {q : ByteArray | shaCache q ≠ none}
  let qOf : α → ByteArray := fun r =>
    if hr : r ∈ bad then Classical.choose hr else ByteArray.empty
  have hinjOn : Set.InjOn qOf bad := by
    intro r₁ hr₁ r₂ hr₂ heq
    simp only [qOf, hr₁, hr₂, ↓reduceDIte] at heq
    have hs₁ := Classical.choose_spec hr₁
    have hs₂ := Classical.choose_spec hr₂
    have hext : trFn r₁ = trFn r₂ := by
      calc trFn r₁ = (Classical.choose hr₁).extract 0 (trFn r₁).size := hs₁.2.2.symm
        _ = (Classical.choose hr₂).extract 0 (trFn r₂).size := by rw [heq, htrSize r₁ r₂]
        _ = trFn r₂ := hs₂.2.2
    exact htrInj hext
  have himgSub : qOf '' bad ⊆ S := by
    rintro _ ⟨r, hr, rfl⟩
    simp only [qOf, hr, ↓reduceDIte]
    exact (Classical.choose_spec hr).1
  have hbadCard : bad.encard ≤ (Q₁ : ℕ∞) := by
    calc bad.encard = (qOf '' bad).encard := (hinjOn.encard_image).symm
      _ ≤ S.encard := Set.encard_le_encard himgSub
      _ ≤ (Q₁ : ℕ∞) := hBase
  let : MeasurableSpace α := ⊤
  refine (SampleableType.evalDist_uniformSample_le_encard_div bad).trans ?_
  exact ENNReal.div_le_div_right (ENat.toENNReal_le.mpr hbadCard) _

private theorem evalDist_badCommitR_le {arity : Nat} {UserH : Type}
    (pp : PublicParams arity UserH) (hGen : ValidNovaZKGenerators pp)
    (hPed2 : Vesta.PedersenHomomorphic pp.ckSecondary)
    (numSteps : Nat) (z0 zi : Vector VestaFp arity)
    (rU1 : Pallas.RelaxedR1CSInstance) (rU2 : Vesta.RelaxedR1CSInstance)
    (l_u2 : Vesta.R1CSInstance) (ri1 : VestaFp) (ri2 : PallasFp)
    (T : Array PallasFp) (hT : T.size ≤ pp.ckSecondary.gens.size)
    (shaCache : Sha256ROSpec.QueryCache) {Q₁ : Nat}
    (hBase : {q : ByteArray | shaCache q ≠ none}.encard ≤ (Q₁ : ℕ∞)) :
    let commT (r : PallasFp) := BellaNova.Vesta.commitBlindedAffine pp.ckSecondary T r
    let trBase (r : PallasFp) := romInitCompressedTranscript pp.digest numSteps z0 zi
      rU1 rU2 l_u2 ⟨commT r⟩ ri1 ri2
    let badR : Set PallasFp := {r | ∃ q : ByteArray, shaCache q ≠ none ∧
      q.size ≥ (trBase r).buf.size ∧ q.extract 0 (trBase r).buf.size = (trBase r).buf}
    (let : MeasurableSpace PallasFp := ⊤
     𝒟[$ᵗ PallasFp] badR ≤ (Q₁ : ℝ≥0∞) / (Pasta.p : ℝ≥0∞)) := by
  let commT (r : PallasFp) := BellaNova.Vesta.commitBlindedAffine pp.ckSecondary T r
  let trBase (r : PallasFp) := romInitCompressedTranscript pp.digest numSteps z0 zi
    rU1 rU2 l_u2 ⟨commT r⟩ ri1 ri2
  have hcard : Nat.card PallasFp = Pasta.p := by
    rw [Nat.card_eq_fintype_card, BellaNova.card_pallasFp]
  rw [← hcard]
  exact evalDist_prefixSet_le (fun r => (trBase r).buf)
    (fun r₁ r₂ => romInitCompressedTranscript_buf_size pp.digest numSteps z0 zi
      rU1 rU2 l_u2 ri1 ri2 (commT r₁) (commT r₂))
    (fun r₁ r₂ heq => vesta_commitBlindedAffine_inj hGen hPed2 hT
      (romInitCompressedTranscript_inj_commT pp.digest numSteps z0 zi rU1 rU2 l_u2 ri1 ri2
        (hPed2.commitBlindedAffine_isOnCurve T r₁ hT)
        (hPed2.commitBlindedAffine_isOnCurve T r₂ hT) heq))
    shaCache hBase

private theorem branchSqueezes_sum {arity : Nat} {UserH : Type}
    (pp : PublicParams arity UserH) :
    branchSqueezesCount pp.shapePrimary + branchSqueezesCount pp.shapeSecondary =
      compressedSNARKTranscriptSqueezes pp := by
  unfold branchSqueezesCount compressedSNARKTranscriptSqueezes
  dsimp only
  omega

private theorem branchRatchets_bound {arity : Nat} {UserH : Type}
    (pp : PublicParams arity UserH) :
    18 ≤ compressedSNARKTranscriptSqueezes pp ∧
      branchRatchets pp.shapePrimary + branchRatchets pp.shapeSecondary ≤
        compressedSNARKTranscriptSqueezes pp + 2 := by
  have hy1 := pp.shapePrimary.numRoundsY_pos
  have hy2 := pp.shapeSecondary.numRoundsY_pos
  have hk1 := pp.shapePrimary.ipaKeySize_eq_pow2.2.2.2.2.2.2
  have hk2 := pp.shapeSecondary.ipaKeySize_eq_pow2.2.2.2.2.2.2
  unfold compressedSNARKTranscriptSqueezes branchRatchets
  dsimp only
  omega

private theorem roTranscript_init_byte0 (ds : String) :
    0 < (ROTranscript.init ds).buf.size ∧ (ROTranscript.init ds).buf.data[0]! = transcriptTagInit := by
  have h1 : 0 < (encodeFramedHeaderBytes transcriptTagInit ds).size := by
    unfold encodeFramedHeaderBytes
    simp only [ByteArray.size_append]
    rw [show (ByteArray.mk #[transcriptTagInit]).size = 1 from rfl]
    omega
  have h2 : (encodeFramedHeaderBytes transcriptTagInit ds).data[0]! = transcriptTagInit := by
    unfold encodeFramedHeaderBytes
    rw [byteArray_append_byte0 (by
          simp only [ByteArray.size_append]
          rw [show (ByteArray.mk #[transcriptTagInit]).size = 1 from rfl]
          omega),
      byteArray_append_byte0 (by decide)]
    rfl
  exact ⟨h1, h2⟩

private theorem roTranscript_absorbItem_byte0 {tr : ROTranscript}
    (h0 : 0 < tr.buf.size ∧ tr.buf.data[0]! = transcriptTagInit) (item : TranscriptItem) :
    0 < (tr.absorbItem item).buf.size ∧ (tr.absorbItem item).buf.data[0]! = transcriptTagInit :=
  ⟨by simp only [ROTranscript.absorbItem, ByteArray.size_append]; omega,
   by rw [ROTranscript.absorbItem, byteArray_append_byte0 h0.1]; exact h0.2⟩

private theorem romInitCompressedTranscript_buf_byte0 {arity : Nat} (ppDigest : PPDigest)
    (numSteps : Nat) (z0 zi : Vector VestaFp arity)
    (rU1 : Pallas.RelaxedR1CSInstance) (rU2 : Vesta.RelaxedR1CSInstance)
    (l_u2 : Vesta.R1CSInstance) (nifsU2 : Vesta.NIFSProof)
    (ri1 : VestaFp) (ri2 : PallasFp) :
    0 < (romInitCompressedTranscript ppDigest numSteps z0 zi rU1 rU2 l_u2 nifsU2 ri1 ri2).buf.size ∧
      (romInitCompressedTranscript ppDigest numSteps z0 zi rU1 rU2 l_u2 nifsU2 ri1 ri2).buf.data[0]! =
        transcriptTagInit := by
  unfold romInitCompressedTranscript ROTranscript.absorbVesta ROTranscript.absorbPallas
    ROTranscript.absorbVestaArray ROTranscript.absorbPallasArray ROTranscript.absorbPallasPoint
    ROTranscript.absorbVestaPoint
  repeat apply roTranscript_absorbItem_byte0
  exact roTranscript_init_byte0 _

private theorem trSafe_sec_of_prim_initQs
    (shaCache : Sha256ROSpec.QueryCache) (trBase : ROTranscript)
    (hSafeBase : ∀ q : ByteArray, q.size ≥ trBase.buf.size →
      q.extract 0 trBase.buf.size = trBase.buf → shaCache q = none)
    (hBase0 : 0 < trBase.buf.size ∧ trBase.buf.data[0]! = transcriptTagInit)
    (initQs₁ : Finset ByteArray) (usedSeeds₁ ratchetedSeeds₁ : Finset Digest32)
    (hinit₁ : ∀ q ∈ initQs₁, q ∈ (∅ : Finset ByteArray) ∨
      ((trBase.absorbU64 "curve_branch" 0).buf.data[0]! = transcriptTagInit ∧
        0 < q.size ∧
        q.extract 0 (trBase.absorbU64 "curve_branch" 0).buf.size =
          (trBase.absorbU64 "curve_branch" 0).buf)) :
    TrSafe shaCache initQs₁ usedSeeds₁ ratchetedSeeds₁ (trBase.absorbU64 "curve_branch" 1) := by
  let trPrim := trBase.absorbU64 "curve_branch" 0
  let trSec := trBase.absorbU64 "curve_branch" 1
  have hSec0 := roTranscript_absorbItem_byte0 hBase0 (.u64 "curve_branch" 1)
  have ⟨hszEq, hne⟩ := trPrim_trSec_ne_and_size trBase
  refine TrSafe.init hSec0.1 hSec0.2 ?_
  intro q hqsz hqext
  have hbaseLe : trBase.buf.size ≤ trSec.buf.size := by
    simp [trSec, ROTranscript.absorbU64, ROTranscript.absorbItem, ByteArray.size_append]
  have hqBase : q.extract 0 trBase.buf.size = trBase.buf := by
    rw [byteArray_extract_zero_eq_of_le hbaseLe hqsz hqext]
    exact byteArray_extract_zero_append trBase.buf (TranscriptItem.u64 "curve_branch" 1).encodeBytes
  refine ⟨hSafeBase q (le_trans hbaseLe hqsz) hqBase, fun hqMem => ?_⟩
  rcases hinit₁ q hqMem with hEmp | ⟨_, _, hqPrim⟩
  · exact Finset.notMem_empty q hEmp
  · apply hne
    rw [← hqPrim, hszEq, hqext]

private theorem pallas_inst_rnifsOps_eq :
    LawfulCommitmentCurve.rnifsOps (self := Pallas.instLawfulCommitmentCurvePallas) =
      Pallas.relaxedNIFSOps := rfl

private theorem pallas_inst_ipaOps_eq :
    LawfulCommitmentCurve.ipaOps (self := Pallas.instLawfulCommitmentCurvePallas) =
      Pallas.IPA.ops := rfl

private theorem pallas_inst_ckGens_eq :
    LawfulCommitmentCurve.ckGens (self := Pallas.instLawfulCommitmentCurvePallas) =
      (·.gens : BellaNova.Pallas.GeneratorParams → Array BellaNova.Pallas.Affine) := rfl

private theorem pallas_inst_ckH_eq :
    LawfulCommitmentCurve.ckH (self := Pallas.instLawfulCommitmentCurvePallas) =
      (·.h : BellaNova.Pallas.GeneratorParams → BellaNova.Pallas.Affine) := rfl

private theorem pallas_inst_commitBlindedAffine_eq :
    LawfulCommitmentCurve.commitBlindedAffine (self := Pallas.instLawfulCommitmentCurvePallas) =
      BellaNova.Pallas.commitBlindedAffine := rfl

private theorem pallas_inst_commitChecked_eq :
    LawfulCommitmentCurve.commitChecked (self := Pallas.instLawfulCommitmentCurvePallas) =
      BellaNova.Pallas.commitChecked := rfl

private theorem pallas_sampleRand_eq :
    Pallas.sampleRandomSatisfyingRelaxed =
      RelaxedNIFSCore.sampleRandomSatisfyingRelaxed "Pallas" Pallas.relaxedNIFSOps := rfl

private theorem vesta_inst_rnifsOps_eq :
    LawfulCommitmentCurve.rnifsOps (self := Vesta.instLawfulCommitmentCurveVesta) =
      Vesta.relaxedNIFSOps := rfl

private theorem vesta_inst_ipaOps_eq :
    LawfulCommitmentCurve.ipaOps (self := Vesta.instLawfulCommitmentCurveVesta) =
      Vesta.IPA.ops := rfl

private theorem vesta_inst_ckGens_eq :
    LawfulCommitmentCurve.ckGens (self := Vesta.instLawfulCommitmentCurveVesta) =
      (·.gens : BellaNova.Vesta.GeneratorParams → Array BellaNova.Vesta.Affine) := rfl

private theorem vesta_inst_ckH_eq :
    LawfulCommitmentCurve.ckH (self := Vesta.instLawfulCommitmentCurveVesta) =
      (·.h : BellaNova.Vesta.GeneratorParams → BellaNova.Vesta.Affine) := rfl

private theorem vesta_inst_commitBlindedAffine_eq :
    LawfulCommitmentCurve.commitBlindedAffine (self := Vesta.instLawfulCommitmentCurveVesta) =
      BellaNova.Vesta.commitBlindedAffine := rfl

private theorem vesta_inst_commitChecked_eq :
    LawfulCommitmentCurve.commitChecked (self := Vesta.instLawfulCommitmentCurveVesta) =
      BellaNova.Vesta.commitChecked := rfl

private theorem vesta_sampleRand_eq :
    Vesta.sampleRandomSatisfyingRelaxed =
      RelaxedNIFSCore.sampleRandomSatisfyingRelaxed "Vesta" Vesta.relaxedNIFSOps := rfl

private theorem vesta_squeeze_modLimbs_eq : vestaCanonicalSqueezeOps.modLimbs = Pasta.qLimbs := rfl
private theorem vesta_squeeze_toLimbs_eq : vestaCanonicalSqueezeOps.toLimbs = VestaFp.toLimbs4 := rfl
private theorem pallas_squeeze_modLimbs_eq : pallasCanonicalSqueezeOps.modLimbs = Pasta.pLimbs := rfl
private theorem pallas_squeeze_toLimbs_eq : pallasCanonicalSqueezeOps.toLimbs = PallasFp.toLimbs4 := rfl

private theorem prod_eta_mk {α β : Type*} (p : α × β) : (p.1, p.2) = p := by
  cases p; rfl

private def layerARealBranches {arity : Nat}
    (shapePrim : R1CSShape VestaFp) (ckPrim : BellaNova.Pallas.GeneratorParams)
    (shapeSec : R1CSShape PallasFp) (ckSec : BellaNova.Vesta.GeneratorParams)
    (trPrim trSec : ROTranscript)
    (rU1 : Pallas.RelaxedR1CSInstance) (rW1 : RelaxedR1CSWitness VestaFp)
    (rU2' : Vesta.RelaxedR1CSInstance) (rW2' : RelaxedR1CSWitness PallasFp)
    (randPrim : RandomRelaxedSeed VestaFp) (randSec : RandomRelaxedSeed PallasFp)
    (ipaPrim : IPARandomness VestaFp) (ipaSec : IPARandomness PallasFp)
    (mkPrf : RelaxedNIFSProof Pallas.RelaxedR1CSInstance BellaNova.Pallas.Affine ×
        RelaxedR1CSSNARK BellaNova.Pallas.Affine VestaFp →
      RelaxedNIFSProof Vesta.RelaxedR1CSInstance BellaNova.Vesta.Affine ×
        RelaxedR1CSSNARK BellaNova.Vesta.Affine PallasFp →
      CompressedSNARK arity) :
    OracleComp Sha256ROSpec (Option (CompressedSNARK arity)) := do
  let .ok (uRand1, wRand1) := Pallas.sampleRandomSatisfyingRelaxed shapePrim ckPrim randPrim
    | return none
  let rn1 ← romProveRelaxedNIFS Pallas.relaxedNIFSOps vestaROTranscriptOps
    shapePrim ckPrim trPrim rU1 rW1 uRand1 wRand1 randPrim.rT
  let .ok (zkFoldPrimary, u1Star, w1Star, trP1) := rn1 | return none
  let sp1 ← romProveSpartan Pallas.RelaxedR1CSSNARK.ops vestaROTranscriptOps "Pallas"
    Pallas.IPA.deriveU? (·.gens) (·.h) shapePrim ckPrim trP1 u1Star w1Star ipaPrim
  let .ok (snarkPrimary, _) := sp1 | return none
  let .ok (uRand2, wRand2) := Vesta.sampleRandomSatisfyingRelaxed shapeSec ckSec randSec
    | return none
  let rn2 ← romProveRelaxedNIFS Vesta.relaxedNIFSOps pallasROTranscriptOps
    shapeSec ckSec trSec rU2' rW2' uRand2 wRand2 randSec.rT
  let .ok (zkFoldSecondary, u2Star, w2Star, trS1) := rn2 | return none
  let sp2 ← romProveSpartan Vesta.RelaxedR1CSSNARK.ops pallasROTranscriptOps "Vesta"
    Vesta.IPA.deriveU? (·.gens) (·.h) shapeSec ckSec trS1 u2Star w2Star ipaSec
  let .ok (snarkSecondary, _) := sp2 | return none
  return some (mkPrf (zkFoldPrimary, snarkPrimary) (zkFoldSecondary, snarkSecondary))

private def layerAProgBranches {arity : Nat}
    (uPallas : BellaNova.Pallas.Affine) (uVesta : BellaNova.Vesta.Affine)
    (shapePrim : R1CSShape VestaFp) (ckPrim : BellaNova.Pallas.GeneratorParams)
    (shapeSec : R1CSShape PallasFp) (ckSec : BellaNova.Vesta.GeneratorParams)
    (trPrim trSec : ROTranscript)
    (rU1 : Pallas.RelaxedR1CSInstance) (rW1 : RelaxedR1CSWitness VestaFp)
    (rU2' : Vesta.RelaxedR1CSInstance) (rW2' : RelaxedR1CSWitness PallasFp)
    (randPrim : RandomRelaxedSeed VestaFp) (randSec : RandomRelaxedSeed PallasFp)
    (ipaPrim : IPARandomness VestaFp) (ipaSec : IPARandomness PallasFp)
    (mkPrf : RelaxedNIFSProof Pallas.RelaxedR1CSInstance BellaNova.Pallas.Affine ×
        RelaxedR1CSSNARK BellaNova.Pallas.Affine VestaFp →
      RelaxedNIFSProof Vesta.RelaxedR1CSInstance BellaNova.Vesta.Affine ×
        RelaxedR1CSSNARK BellaNova.Vesta.Affine PallasFp →
      CompressedSNARK arity)
    (shaCache : Sha256ROSpec.QueryCache) :
    ProbComp (Option (CompressedSNARK arity) × Sha256ROSpec.QueryCache) := do
  let chP ← sampleBranchChallenges VestaFp shapePrim.numRoundsX
    shapePrim.numRoundsY shapePrim.numRoundsK
  let pRes := realCompressionBranchInteractive Pallas.relaxedNIFSOps Pallas.IPA.ops
    BellaNova.Pallas.commitBlindedAffine (·.gens) (·.h) shapePrim ckPrim uPallas
    rU1 rW1 randPrim ipaPrim chP.rho.val chP.outer.tauV.toArray chP.outer.rXV.toArray
    chP.outer.inner.rIn chP.outer.inner.rYV.toArray chP.outer.inner.rest.beta
    chP.outer.inner.rest.rUV.toArray chP.outer.inner.rest.alpha
    chP.outer.inner.rest.ipa.wIpa.val (chP.outer.inner.rest.ipa.usV.toArray.map Units.val)
    chP.outer.inner.rest.ipa.cIpa
  let ((), cache1) ← (programCompressionBranchTranscript Pallas.relaxedNIFSOps Pallas.IPA.ops
    vestaROTranscriptOps Pasta.qLimbs VestaFp.toLimbs4 uPallas shapePrim trPrim rU1
    pRes.1 pRes.2 chP.rho.val chP.outer.tauV.toArray chP.outer.rXV.toArray
    chP.outer.inner.rIn chP.outer.inner.rYV.toArray chP.outer.inner.rest.beta
    chP.outer.inner.rest.rUV.toArray chP.outer.inner.rest.alpha
    chP.outer.inner.rest.ipa.wIpa.val (chP.outer.inner.rest.ipa.usV.toArray.map Units.val)
    chP.outer.inner.rest.ipa.cIpa).run shaCache
  let chS ← sampleBranchChallenges PallasFp shapeSec.numRoundsX
    shapeSec.numRoundsY shapeSec.numRoundsK
  let sRes := realCompressionBranchInteractive Vesta.relaxedNIFSOps Vesta.IPA.ops
    BellaNova.Vesta.commitBlindedAffine (·.gens) (·.h) shapeSec ckSec uVesta
    rU2' rW2' randSec ipaSec chS.rho.val chS.outer.tauV.toArray chS.outer.rXV.toArray
    chS.outer.inner.rIn chS.outer.inner.rYV.toArray chS.outer.inner.rest.beta
    chS.outer.inner.rest.rUV.toArray chS.outer.inner.rest.alpha
    chS.outer.inner.rest.ipa.wIpa.val (chS.outer.inner.rest.ipa.usV.toArray.map Units.val)
    chS.outer.inner.rest.ipa.cIpa
  let ((), cache2) ← (programCompressionBranchTranscript Vesta.relaxedNIFSOps Vesta.IPA.ops
    pallasROTranscriptOps Pasta.pLimbs PallasFp.toLimbs4 uVesta shapeSec trSec rU2'
    sRes.1 sRes.2 chS.rho.val chS.outer.tauV.toArray chS.outer.rXV.toArray
    chS.outer.inner.rIn chS.outer.inner.rYV.toArray chS.outer.inner.rest.beta
    chS.outer.inner.rest.rUV.toArray chS.outer.inner.rest.alpha
    chS.outer.inner.rest.ipa.wIpa.val (chS.outer.inner.rest.ipa.usV.toArray.map Units.val)
    chS.outer.inner.rest.ipa.cIpa).run cache1
  pure (some (mkPrf pRes sRes), cache2)

private theorem branch_pair_cps {arity : Nat} {UserH : Type}
    {pp : PublicParams arity UserH} (hGen : ValidNovaZKGenerators pp)
    {uPallas : BellaNova.Pallas.Affine} (hUP : Pallas.IPA.deriveU? = some uPallas)
    {uVesta : BellaNova.Vesta.Affine} (hUV : Vesta.IPA.deriveU? = some uVesta)
    (hCompV : pp.ValidForCompression) (hValidV : pp.Valid)
    (hPed1 : Pallas.PedersenHomomorphic pp.ckPrimary)
    (hPed2 : Vesta.PedersenHomomorphic pp.ckSecondary)
    (hpub1 : 1 ≤ pp.shapePrimary.numPub) (hpub2 : 1 ≤ pp.shapeSecondary.numPub)
    (trBase : ROTranscript)
    (rU1 : Pallas.RelaxedR1CSInstance) (rW1 : RelaxedR1CSWitness VestaFp)
    (hW1 : rW1.W.size = pp.shapePrimary.numAux) (hE1 : rW1.E.size = pp.shapePrimary.numCons)
    (hX1 : rU1.x.size = pp.shapePrimary.numPub)
    (rU2' : Vesta.RelaxedR1CSInstance) (rW2' : RelaxedR1CSWitness PallasFp)
    (hW2' : rW2'.W.size = pp.shapeSecondary.numAux) (hE2' : rW2'.E.size = pp.shapeSecondary.numCons)
    (hX2' : rU2'.x.size = pp.shapeSecondary.numPub)
    (randPrim : RandomRelaxedSeed VestaFp)
    (hrW1 : randPrim.W.size = pp.shapePrimary.numAux) (hrX1 : randPrim.x.size = pp.shapePrimary.numPub)
    (randSec : RandomRelaxedSeed PallasFp)
    (hrW2 : randSec.W.size = pp.shapeSecondary.numAux) (hrX2 : randSec.x.size = pp.shapeSecondary.numPub)
    (ipaPrim : IPARandomness VestaFp) (ipaSec : IPARandomness PallasFp)
    (shaCache : Sha256ROSpec.QueryCache) {Q₁ : Nat}
    (hBase : {q : ByteArray | shaCache q ≠ none}.encard ≤ (Q₁ : ℕ∞))
    (hSafeBase : ∀ q : ByteArray, q.size ≥ trBase.buf.size →
      q.extract 0 trBase.buf.size = trBase.buf → shaCache q = none)
    (hBase0 : 0 < trBase.buf.size ∧ trBase.buf.data[0]! = transcriptTagInit)
    (mkPrf : RelaxedNIFSProof Pallas.RelaxedR1CSInstance BellaNova.Pallas.Affine ×
        RelaxedR1CSSNARK BellaNova.Pallas.Affine VestaFp →
      RelaxedNIFSProof Vesta.RelaxedR1CSInstance BellaNova.Vesta.Affine ×
        RelaxedR1CSSNARK BellaNova.Vesta.Affine PallasFp →
      CompressedSNARK arity) :
    let trPrim := trBase.absorbU64 "curve_branch" 0
    let trSec := trBase.absorbU64 "curve_branch" 1
    discreteETVDist
      ((simulateQ Sha256ROSpec.randomOracle
        (layerARealBranches pp.shapePrimary pp.ckPrimary pp.shapeSecondary pp.ckSecondary
          trPrim trSec rU1 rW1 rU2' rW2' randPrim randSec ipaPrim ipaSec mkPrf)).run shaCache)
      (layerAProgBranches uPallas uVesta pp.shapePrimary pp.ckPrimary pp.shapeSecondary pp.ckSecondary
        trPrim trSec rU1 rW1 rU2' rW2' randPrim randSec ipaPrim ipaSec mkPrf shaCache) ≤
      collisionSum Q₁ 0 (branchRatchets pp.shapePrimary + branchRatchets pp.shapeSecondary) +
        ((compressedSNARKTranscriptSqueezes pp : Nat) : ℝ≥0∞) * squeezeTailBound := by
  let trPrim := trBase.absorbU64 "curve_branch" 0
  let trSec := trBase.absorbU64 "curve_branch" 1
  have hPrim0 := roTranscript_absorbItem_byte0 hBase0 (.u64 "curve_branch" 0)
  have hSafePrim : TrSafe shaCache ∅ ∅ ∅ trPrim := by
    refine TrSafe.init hPrim0.1 hPrim0.2 fun q hqsz hqext => ⟨?_, Finset.notMem_empty q⟩
    have hle : trBase.buf.size ≤ trPrim.buf.size := by
      simp [trPrim, ROTranscript.absorbU64, ROTranscript.absorbItem, ByteArray.size_append]
    exact hSafeBase q (le_trans hle hqsz) (by
      rw [byteArray_extract_zero_eq_of_le hle hqsz hqext]
      exact byteArray_extract_zero_append trBase.buf (TranscriptItem.u64 "curve_branch" 0).encodeBytes)
  have hP := romCompressionBranch_cps vestaCanonicalSqueezeOps vestaROTranscriptOps
    vestaCanonicalTranscriptOps Pallas.RelaxedR1CSSNARK.ops rfl rfl rfl rfl rfl (fun _ => rfl)
    "Pallas" Pallas.IPA.deriveU? uPallas hUP pp.shapePrimary pp.ckPrimary hPed1
    hValidV.shapePrimary_wf hpub1 hCompV.ckPrimary_ipa hGen.usizePrimary
    trPrim rU1 rW1 hW1 hE1 hX1 randPrim hrW1 hrX1 ipaPrim
    shaCache hBase ∅ ∅ ∅ shaCache (progInv_base shaCache) hSafePrim
    (none : Option (CompressedSNARK arity))
    (fun pRes => do
      let .ok (uRand2, wRand2) := Vesta.sampleRandomSatisfyingRelaxed pp.shapeSecondary pp.ckSecondary randSec
        | return none
      let rn2 ← romProveRelaxedNIFS Vesta.relaxedNIFSOps pallasROTranscriptOps
        pp.shapeSecondary pp.ckSecondary trSec rU2' rW2' uRand2 wRand2 randSec.rT
      let .ok (zkFoldSecondary, u2Star, w2Star, trS1) := rn2 | return none
      let sp2 ← romProveSpartan Vesta.RelaxedR1CSSNARK.ops pallasROTranscriptOps "Vesta"
        Vesta.IPA.deriveU? (·.gens) (·.h) pp.shapeSecondary pp.ckSecondary trS1 u2Star w2Star ipaSec
      let .ok (snarkSecondary, _) := sp2 | return none
      return some (mkPrf pRes (zkFoldSecondary, snarkSecondary)))
    (fun pRes cache1 => do
      let chS ← sampleBranchChallenges PallasFp pp.shapeSecondary.numRoundsX
        pp.shapeSecondary.numRoundsY pp.shapeSecondary.numRoundsK
      let sRes := realCompressionBranchInteractive Vesta.relaxedNIFSOps Vesta.IPA.ops
        BellaNova.Vesta.commitBlindedAffine (·.gens) (·.h) pp.shapeSecondary pp.ckSecondary uVesta
        rU2' rW2' randSec ipaSec chS.rho.val chS.outer.tauV.toArray chS.outer.rXV.toArray
        chS.outer.inner.rIn chS.outer.inner.rYV.toArray chS.outer.inner.rest.beta
        chS.outer.inner.rest.rUV.toArray chS.outer.inner.rest.alpha
        chS.outer.inner.rest.ipa.wIpa.val (chS.outer.inner.rest.ipa.usV.toArray.map Units.val)
        chS.outer.inner.rest.ipa.cIpa
      let ((), cache2) ← (programCompressionBranchTranscript Vesta.relaxedNIFSOps Vesta.IPA.ops
        pallasROTranscriptOps Pasta.pLimbs PallasFp.toLimbs4 uVesta pp.shapeSecondary trSec rU2'
        sRes.1 sRes.2 chS.rho.val chS.outer.tauV.toArray chS.outer.rXV.toArray
        chS.outer.inner.rIn chS.outer.inner.rYV.toArray chS.outer.inner.rest.beta
        chS.outer.inner.rest.rUV.toArray chS.outer.inner.rest.alpha
        chS.outer.inner.rest.ipa.wIpa.val (chS.outer.inner.rest.ipa.usV.toArray.map Units.val)
        chS.outer.inner.rest.ipa.cIpa).run cache1
      pure (some (mkPrf pRes sRes), cache2))
    (collisionSum Q₁ (branchRatchets pp.shapePrimary) (branchRatchets pp.shapeSecondary) +
      ((branchSqueezesCount pp.shapeSecondary : Nat) : ℝ≥0∞) * squeezeTailBound)
    (fun pRes cache1 initQs1 usedSeeds1 ratchetedSeeds1 hInv1 hcard1 hinit1 => by
      have hSafeSec := trSafe_sec_of_prim_initQs shaCache trBase hSafeBase hBase0
        initQs1 usedSeeds1 ratchetedSeeds1 hinit1
      have hS := romCompressionBranch_cps pallasCanonicalSqueezeOps pallasROTranscriptOps
        pallasCanonicalTranscriptOps Vesta.RelaxedR1CSSNARK.ops rfl rfl rfl rfl rfl (fun _ => rfl)
        "Vesta" Vesta.IPA.deriveU? uVesta hUV pp.shapeSecondary pp.ckSecondary hPed2
        hValidV.shapeSecondary_wf hpub2 hCompV.ckSecondary_ipa hGen.usizeSecondary
        trSec rU2' rW2' hW2' hE2' hX2' randSec hrW2 hrX2 ipaSec
        shaCache hBase initQs1 usedSeeds1 ratchetedSeeds1 cache1 hInv1 hSafeSec
        (none : Option (CompressedSNARK arity))
        (fun sRes => pure (some (mkPrf pRes sRes)))
        (fun sRes cache2 => pure (some (mkPrf pRes sRes), cache2))
        0
        (fun sRes cache2 _ _ _ _ _ _ => by
          rw [simulateQ_pure, StateT.run_pure]
          exact (discreteETVDist_self _).le)
      rw [hcard1, Finset.card_empty, Nat.zero_add, add_zero] at hS
      simp only [vesta_inst_rnifsOps_eq, vesta_inst_ipaOps_eq, vesta_inst_ckGens_eq, vesta_inst_ckH_eq,
        vesta_inst_commitBlindedAffine_eq, pallas_squeeze_modLimbs_eq, pallas_squeeze_toLimbs_eq,
        prod_eta_mk, ← vesta_sampleRand_eq] at hS
      convert hS
      cases Vesta.sampleRandomSatisfyingRelaxed pp.shapeSecondary pp.ckSecondary randSec with
      | error _ => rfl
      | ok _ =>
          dsimp only
          congr 1; funext rn
          cases rn with
          | error _ => rfl
          | ok _ =>
              dsimp only
              congr 1; funext sp
              cases sp <;> rfl)
  have hbound :
      collisionSum Q₁ (∅ : Finset Digest32).card (branchRatchets pp.shapePrimary) +
        ((branchSqueezesCount pp.shapePrimary : Nat) : ℝ≥0∞) * squeezeTailBound +
        (collisionSum Q₁ (branchRatchets pp.shapePrimary) (branchRatchets pp.shapeSecondary) +
          ((branchSqueezesCount pp.shapeSecondary : Nat) : ℝ≥0∞) * squeezeTailBound) =
      collisionSum Q₁ 0 (branchRatchets pp.shapePrimary + branchRatchets pp.shapeSecondary) +
        ((compressedSNARKTranscriptSqueezes pp : Nat) : ℝ≥0∞) * squeezeTailBound := by
    rw [Finset.card_empty, ← branchSqueezes_sum pp, Nat.cast_add, collisionSum_add]
    simp only [add_mul]
    ac_rfl
  rw [← hbound]
  unfold layerARealBranches layerAProgBranches
  dsimp only
  simp only [pallas_inst_rnifsOps_eq, pallas_inst_ipaOps_eq, pallas_inst_ckGens_eq, pallas_inst_ckH_eq,
    pallas_inst_commitBlindedAffine_eq, vesta_squeeze_modLimbs_eq, vesta_squeeze_toLimbs_eq,
    prod_eta_mk, ← pallas_sampleRand_eq] at hP
  convert hP
  cases Pallas.sampleRandomSatisfyingRelaxed pp.shapePrimary pp.ckPrimary randPrim with
  | error _ => rfl
  | ok _ =>
      dsimp only
      congr 1; funext rn1
      cases rn1 with
      | error _ => rfl
      | ok _ =>
          dsimp only
          congr 1; funext sp1
          cases sp1 <;> rfl

private theorem simBranches_perfectHVZK {arity : Nat} {UserH β : Type}
    {pp : PublicParams arity UserH} (hGen : ValidNovaZKGenerators pp)
    {uPallas : BellaNova.Pallas.Affine} (hUP : Pallas.IPA.deriveU? = some uPallas)
    {uVesta : BellaNova.Vesta.Affine} (hUV : Vesta.IPA.deriveU? = some uVesta)
    (hCompV : pp.ValidForCompression) (hValidV : pp.Valid)
    (hPed1 : Pallas.PedersenHomomorphic pp.ckPrimary)
    (hPed2 : Vesta.PedersenHomomorphic pp.ckSecondary)
    (trPrim trSec : ROTranscript)
    (rU1 : Pallas.RelaxedR1CSInstance) (rW1 : RelaxedR1CSWitness VestaFp)
    (hsat1 : CommitmentModel.SatRelaxedAt (C := Pallas.instLawfulCommitmentCurvePallas)
      pp.shapePrimary.numAux pp.shapePrimary.numCons pp.shapePrimary pp.ckPrimary rU1 rW1)
    (hX1 : rU1.x.size = pp.shapePrimary.numPub)
    (rU2' : Vesta.RelaxedR1CSInstance) (rW2' : RelaxedR1CSWitness PallasFp)
    (hsat2 : CommitmentModel.SatRelaxedAt (C := Vesta.instLawfulCommitmentCurveVesta)
      pp.shapeSecondary.numAux pp.shapeSecondary.numCons pp.shapeSecondary pp.ckSecondary rU2' rW2')
    (hX2' : rU2'.x.size = pp.shapeSecondary.numPub)
    (cacheAfterNifs : NovaROSpec.QueryCache)
    (mkPrf : RelaxedNIFSProof Pallas.RelaxedR1CSInstance BellaNova.Pallas.Affine ×
        RelaxedR1CSSNARK BellaNova.Pallas.Affine VestaFp →
      RelaxedNIFSProof Vesta.RelaxedR1CSInstance BellaNova.Vesta.Affine ×
        RelaxedR1CSSNARK BellaNova.Vesta.Affine PallasFp →
      CompressedSNARK arity)
    (contAdv : CompressedSNARK arity × NovaROSpec.QueryCache → ProbComp β) :
    let shaSlice : Sha256ROSpec.QueryCache := ⟨fun q => cacheAfterNifs.toFn (.inl q)⟩
    (do
      let randPrim ← RandomRelaxedSeed.uniform VestaFp pp.shapePrimary.numAux pp.shapePrimary.numPub
      let randSec ← RandomRelaxedSeed.uniform PallasFp pp.shapeSecondary.numAux pp.shapeSecondary.numPub
      let ipaPrim ← IPARandomness.uniform VestaFp pp.shapePrimary.numRoundsK
      let ipaSec ← IPARandomness.uniform PallasFp pp.shapeSecondary.numRoundsK
      let chP ← sampleBranchChallenges VestaFp pp.shapePrimary.numRoundsX
        pp.shapePrimary.numRoundsY pp.shapePrimary.numRoundsK
      let pRes := realCompressionBranchInteractive Pallas.relaxedNIFSOps Pallas.IPA.ops
        BellaNova.Pallas.commitBlindedAffine (·.gens) (·.h) pp.shapePrimary pp.ckPrimary uPallas
        rU1 rW1 randPrim ipaPrim chP.rho.val chP.outer.tauV.toArray chP.outer.rXV.toArray
        chP.outer.inner.rIn chP.outer.inner.rYV.toArray chP.outer.inner.rest.beta
        chP.outer.inner.rest.rUV.toArray chP.outer.inner.rest.alpha
        chP.outer.inner.rest.ipa.wIpa.val (chP.outer.inner.rest.ipa.usV.toArray.map Units.val)
        chP.outer.inner.rest.ipa.cIpa
      let ((), cache1) ← (programCompressionBranchTranscript Pallas.relaxedNIFSOps Pallas.IPA.ops
        vestaROTranscriptOps Pasta.qLimbs VestaFp.toLimbs4 uPallas pp.shapePrimary trPrim rU1
        pRes.1 pRes.2 chP.rho.val chP.outer.tauV.toArray chP.outer.rXV.toArray
        chP.outer.inner.rIn chP.outer.inner.rYV.toArray chP.outer.inner.rest.beta
        chP.outer.inner.rest.rUV.toArray chP.outer.inner.rest.alpha
        chP.outer.inner.rest.ipa.wIpa.val (chP.outer.inner.rest.ipa.usV.toArray.map Units.val)
        chP.outer.inner.rest.ipa.cIpa).run shaSlice
      let chS ← sampleBranchChallenges PallasFp pp.shapeSecondary.numRoundsX
        pp.shapeSecondary.numRoundsY pp.shapeSecondary.numRoundsK
      let sRes := realCompressionBranchInteractive Vesta.relaxedNIFSOps Vesta.IPA.ops
        BellaNova.Vesta.commitBlindedAffine (·.gens) (·.h) pp.shapeSecondary pp.ckSecondary uVesta
        rU2' rW2' randSec ipaSec chS.rho.val chS.outer.tauV.toArray chS.outer.rXV.toArray
        chS.outer.inner.rIn chS.outer.inner.rYV.toArray chS.outer.inner.rest.beta
        chS.outer.inner.rest.rUV.toArray chS.outer.inner.rest.alpha
        chS.outer.inner.rest.ipa.wIpa.val (chS.outer.inner.rest.ipa.usV.toArray.map Units.val)
        chS.outer.inner.rest.ipa.cIpa
      let ((), cache2) ← (programCompressionBranchTranscript Vesta.relaxedNIFSOps Vesta.IPA.ops
        pallasROTranscriptOps Pasta.pLimbs PallasFp.toLimbs4 uVesta pp.shapeSecondary trSec rU2'
        sRes.1 sRes.2 chS.rho.val chS.outer.tauV.toArray chS.outer.rXV.toArray
        chS.outer.inner.rIn chS.outer.inner.rYV.toArray chS.outer.inner.rest.beta
        chS.outer.inner.rest.rUV.toArray chS.outer.inner.rest.alpha
        chS.outer.inner.rest.ipa.wIpa.val (chS.outer.inner.rest.ipa.usV.toArray.map Units.val)
        chS.outer.inner.rest.ipa.cIpa).run cache1
      let fullCache : NovaROSpec.QueryCache :=
        ⟨fun | .inl q => cache2.toFn q | .inr q => cacheAfterNifs.toFn (.inr q)⟩
      contAdv (mkPrf pRes sRes, fullCache)) =ᵈ
    (do
      let chP ← sampleBranchChallenges VestaFp pp.shapePrimary.numRoundsX
        pp.shapePrimary.numRoundsY pp.shapePrimary.numRoundsK
      let pRes ← simCompressionBranchInteractive Pallas.relaxedNIFSOps Pallas.IPA.ops
        BellaNova.Pallas.commitBlindedAffine (·.h) BellaNova.Pallas.commitChecked
        pp.shapePrimary pp.ckPrimary uPallas rU1 chP.rho.val chP.outer.tauV.toArray
        chP.outer.rXV.toArray chP.outer.inner.rIn chP.outer.inner.rYV.toArray
        chP.outer.inner.rest.beta chP.outer.inner.rest.rUV.toArray
        chP.outer.inner.rest.alpha chP.outer.inner.rest.ipa.wIpa.val
        (chP.outer.inner.rest.ipa.usV.toArray.map Units.val) chP.outer.inner.rest.ipa.cIpa
      let chS ← sampleBranchChallenges PallasFp pp.shapeSecondary.numRoundsX
        pp.shapeSecondary.numRoundsY pp.shapeSecondary.numRoundsK
      let sRes ← simCompressionBranchInteractive Vesta.relaxedNIFSOps Vesta.IPA.ops
        BellaNova.Vesta.commitBlindedAffine (·.h) BellaNova.Vesta.commitChecked
        pp.shapeSecondary pp.ckSecondary uVesta rU2' chS.rho.val chS.outer.tauV.toArray
        chS.outer.rXV.toArray chS.outer.inner.rIn chS.outer.inner.rYV.toArray
        chS.outer.inner.rest.beta chS.outer.inner.rest.rUV.toArray
        chS.outer.inner.rest.alpha chS.outer.inner.rest.ipa.wIpa.val
        (chS.outer.inner.rest.ipa.usV.toArray.map Units.val) chS.outer.inner.rest.ipa.cIpa
      let (_, progCache) ← (liftSha256CacheProg do
        programCompressionBranchTranscript Pallas.relaxedNIFSOps Pallas.IPA.ops
          vestaROTranscriptOps Pasta.qLimbs VestaFp.toLimbs4 uPallas pp.shapePrimary trPrim rU1
          pRes.1 pRes.2 chP.rho.val chP.outer.tauV.toArray chP.outer.rXV.toArray
          chP.outer.inner.rIn chP.outer.inner.rYV.toArray chP.outer.inner.rest.beta
          chP.outer.inner.rest.rUV.toArray chP.outer.inner.rest.alpha
          chP.outer.inner.rest.ipa.wIpa.val (chP.outer.inner.rest.ipa.usV.toArray.map Units.val)
          chP.outer.inner.rest.ipa.cIpa
        programCompressionBranchTranscript Vesta.relaxedNIFSOps Vesta.IPA.ops
          pallasROTranscriptOps Pasta.pLimbs PallasFp.toLimbs4 uVesta pp.shapeSecondary trSec rU2'
          sRes.1 sRes.2 chS.rho.val chS.outer.tauV.toArray chS.outer.rXV.toArray
          chS.outer.inner.rIn chS.outer.inner.rYV.toArray chS.outer.inner.rest.beta
          chS.outer.inner.rest.rUV.toArray chS.outer.inner.rest.alpha
          chS.outer.inner.rest.ipa.wIpa.val (chS.outer.inner.rest.ipa.usV.toArray.map Units.val)
          chS.outer.inner.rest.ipa.cIpa).run cacheAfterNifs
      contAdv (mkPrf pRes sRes, progCache)) := by
  have hd1 := Pallas.IPA.deriveU_isOnCurve_of_isSome (by simp [hUP])
  have huPallasOn : uPallas.isOnCurve = true :=
    (Option.some.inj (hUP.symm.trans hd1.1)) ▸ hd1.2
  have hd2 := Vesta.IPA.deriveU_isOnCurve_of_isSome (by simp [hUV])
  have huVestaOn : uVesta.isOnCurve = true :=
    (Option.some.inj (hUV.symm.trans hd2.1)) ▸ hd2.2
  have hkPos1 := pp.shapePrimary.ipaKeySize_eq_pow2.2.2.2.2.2.2
  have hk62_1 : pp.shapePrimary.numRoundsK ≤ 62 :=
    le_trans (pp.shapePrimary.numRoundsK_le_of_mul_64_lt_USize hCompV.ckPrimary_ipa hGen.usizePrimary)
      (by decide)
  have hUS1 : pp.shapePrimary.ipaKeySize * 64 < USize.size :=
    Nat.lt_of_le_of_lt (Nat.mul_le_mul_right 64 hCompV.ckPrimary_ipa) hGen.usizePrimary
  have hkPos2 := pp.shapeSecondary.ipaKeySize_eq_pow2.2.2.2.2.2.2
  have hk62_2 : pp.shapeSecondary.numRoundsK ≤ 62 :=
    le_trans (pp.shapeSecondary.numRoundsK_le_of_mul_64_lt_USize hCompV.ckSecondary_ipa hGen.usizeSecondary)
      (by decide)
  have hUS2 : pp.shapeSecondary.ipaKeySize * 64 < USize.size :=
    Nat.lt_of_le_of_lt (Nat.mul_le_mul_right 64 hCompV.ckSecondary_ipa) hGen.usizeSecondary
  have hBij1 : letI : Module VestaFp Pallas.PallasCurve :=
      FieldModel.moduleOfOrderDvd hPed1.order_dvd
      Function.Bijective (fun r : VestaFp => r • Pallas.toMathlib pp.ckPrimary.h) :=
    ValidNovaZKGenerators.bijectivePrimary hGen
  have hBij2 : letI : Module PallasFp Vesta.VestaCurve :=
      FieldModel.moduleOfOrderDvd hPed2.order_dvd
      Function.Bijective (fun r : PallasFp => r • Vesta.toMathlib pp.ckSecondary.h) :=
    ValidNovaZKGenerators.bijectiveSecondary hGen
  let sampRandPrim : ProbComp (RandomRelaxedSeed VestaFp) :=
    RandomRelaxedSeed.uniform VestaFp pp.shapePrimary.numAux pp.shapePrimary.numPub
  let sampRandSec : ProbComp (RandomRelaxedSeed PallasFp) :=
    RandomRelaxedSeed.uniform PallasFp pp.shapeSecondary.numAux pp.shapeSecondary.numPub
  let sampIpaPrim : ProbComp (IPARandomness VestaFp) :=
    IPARandomness.uniform VestaFp pp.shapePrimary.numRoundsK
  let sampIpaSec : ProbComp (IPARandomness PallasFp) :=
    IPARandomness.uniform PallasFp pp.shapeSecondary.numRoundsK
  let sampChP := sampleBranchChallenges VestaFp pp.shapePrimary.numRoundsX
    pp.shapePrimary.numRoundsY pp.shapePrimary.numRoundsK
  let sampChS := sampleBranchChallenges PallasFp pp.shapeSecondary.numRoundsX
    pp.shapeSecondary.numRoundsY pp.shapeSecondary.numRoundsK
  let progP (pRes : RelaxedNIFSProof Pallas.RelaxedR1CSInstance BellaNova.Pallas.Affine ×
      RelaxedR1CSSNARK BellaNova.Pallas.Affine VestaFp)
      (chP : BranchChallenges VestaFp pp.shapePrimary.numRoundsX
        pp.shapePrimary.numRoundsY pp.shapePrimary.numRoundsK) :=
    programCompressionBranchTranscript Pallas.relaxedNIFSOps Pallas.IPA.ops
      vestaROTranscriptOps Pasta.qLimbs VestaFp.toLimbs4 uPallas pp.shapePrimary trPrim rU1
      pRes.1 pRes.2 chP.rho.val chP.outer.tauV.toArray chP.outer.rXV.toArray
      chP.outer.inner.rIn chP.outer.inner.rYV.toArray chP.outer.inner.rest.beta
      chP.outer.inner.rest.rUV.toArray chP.outer.inner.rest.alpha
      chP.outer.inner.rest.ipa.wIpa.val (chP.outer.inner.rest.ipa.usV.toArray.map Units.val)
      chP.outer.inner.rest.ipa.cIpa
  let progS (sRes : RelaxedNIFSProof Vesta.RelaxedR1CSInstance BellaNova.Vesta.Affine ×
      RelaxedR1CSSNARK BellaNova.Vesta.Affine PallasFp)
      (chS : BranchChallenges PallasFp pp.shapeSecondary.numRoundsX
        pp.shapeSecondary.numRoundsY pp.shapeSecondary.numRoundsK) :=
    programCompressionBranchTranscript Vesta.relaxedNIFSOps Vesta.IPA.ops
      pallasROTranscriptOps Pasta.pLimbs PallasFp.toLimbs4 uVesta pp.shapeSecondary trSec rU2'
      sRes.1 sRes.2 chS.rho.val chS.outer.tauV.toArray chS.outer.rXV.toArray
      chS.outer.inner.rIn chS.outer.inner.rYV.toArray chS.outer.inner.rest.beta
      chS.outer.inner.rest.rUV.toArray chS.outer.inner.rest.alpha
      chS.outer.inner.rest.ipa.wIpa.val (chS.outer.inner.rest.ipa.usV.toArray.map Units.val)
      chS.outer.inner.rest.ipa.cIpa
  let shaSlice : Sha256ROSpec.QueryCache := ⟨fun q => cacheAfterNifs.toFn (.inl q)⟩
  have hRHS_eq :
      (do
        let chP ← sampChP
        let pRes ← simCompressionBranchInteractive Pallas.relaxedNIFSOps Pallas.IPA.ops
          BellaNova.Pallas.commitBlindedAffine (·.h) BellaNova.Pallas.commitChecked
          pp.shapePrimary pp.ckPrimary uPallas rU1 chP.rho.val chP.outer.tauV.toArray
          chP.outer.rXV.toArray chP.outer.inner.rIn chP.outer.inner.rYV.toArray
          chP.outer.inner.rest.beta chP.outer.inner.rest.rUV.toArray
          chP.outer.inner.rest.alpha chP.outer.inner.rest.ipa.wIpa.val
          (chP.outer.inner.rest.ipa.usV.toArray.map Units.val) chP.outer.inner.rest.ipa.cIpa
        let chS ← sampChS
        let sRes ← simCompressionBranchInteractive Vesta.relaxedNIFSOps Vesta.IPA.ops
          BellaNova.Vesta.commitBlindedAffine (·.h) BellaNova.Vesta.commitChecked
          pp.shapeSecondary pp.ckSecondary uVesta rU2' chS.rho.val chS.outer.tauV.toArray
          chS.outer.rXV.toArray chS.outer.inner.rIn chS.outer.inner.rYV.toArray
          chS.outer.inner.rest.beta chS.outer.inner.rest.rUV.toArray
          chS.outer.inner.rest.alpha chS.outer.inner.rest.ipa.wIpa.val
          (chS.outer.inner.rest.ipa.usV.toArray.map Units.val) chS.outer.inner.rest.ipa.cIpa
        let ((), cache1) ← (progP pRes chP).run shaSlice
        let ((), cache2) ← (progS sRes chS).run cache1
        let fullCache : NovaROSpec.QueryCache :=
          ⟨fun | .inl q => cache2.toFn q | .inr q => cacheAfterNifs.toFn (.inr q)⟩
        contAdv (mkPrf pRes sRes, fullCache)) =
      (do
        let chP ← sampChP
        let pRes ← simCompressionBranchInteractive Pallas.relaxedNIFSOps Pallas.IPA.ops
          BellaNova.Pallas.commitBlindedAffine (·.h) BellaNova.Pallas.commitChecked
          pp.shapePrimary pp.ckPrimary uPallas rU1 chP.rho.val chP.outer.tauV.toArray
          chP.outer.rXV.toArray chP.outer.inner.rIn chP.outer.inner.rYV.toArray
          chP.outer.inner.rest.beta chP.outer.inner.rest.rUV.toArray
          chP.outer.inner.rest.alpha chP.outer.inner.rest.ipa.wIpa.val
          (chP.outer.inner.rest.ipa.usV.toArray.map Units.val) chP.outer.inner.rest.ipa.cIpa
        let chS ← sampChS
        let sRes ← simCompressionBranchInteractive Vesta.relaxedNIFSOps Vesta.IPA.ops
          BellaNova.Vesta.commitBlindedAffine (·.h) BellaNova.Vesta.commitChecked
          pp.shapeSecondary pp.ckSecondary uVesta rU2' chS.rho.val chS.outer.tauV.toArray
          chS.outer.rXV.toArray chS.outer.inner.rIn chS.outer.inner.rYV.toArray
          chS.outer.inner.rest.beta chS.outer.inner.rest.rUV.toArray
          chS.outer.inner.rest.alpha chS.outer.inner.rest.ipa.wIpa.val
          (chS.outer.inner.rest.ipa.usV.toArray.map Units.val) chS.outer.inner.rest.ipa.cIpa
        let (_, progCache) ← (liftSha256CacheProg do
          progP pRes chP
          progS sRes chS).run cacheAfterNifs
        contAdv (mkPrf pRes sRes, progCache)) := by
    refine bind_congr fun chP => bind_congr fun pRes => bind_congr fun chS =>
      bind_congr fun sRes => ?_
    have hseq : (progP pRes chP >>= fun __r => progS sRes chS) { toFn := fun q => cacheAfterNifs.toFn (.inl q) } =
        (do let __x ← progP pRes chP shaSlice; progS sRes chS __x.2) := by
      change ((progP pRes chP >>= fun __r => progS sRes chS).run shaSlice) = _
      rw [StateT.run_bind]
      rfl
    dsimp only [liftSha256CacheProg, StateT.run]
    rw [hseq]
    simp only [bind_assoc, pure_bind]
  rw [← hRHS_eq]
  -- Define opaque continuations so `bind_bind_swap` matches with zero metavariable ambiguity
  let fullTail
      (randPrim : RandomRelaxedSeed VestaFp) (randSec : RandomRelaxedSeed PallasFp)
      (ipaPrim : IPARandomness VestaFp) (ipaSec : IPARandomness PallasFp)
      (chP : BranchChallenges VestaFp pp.shapePrimary.numRoundsX
        pp.shapePrimary.numRoundsY pp.shapePrimary.numRoundsK) : ProbComp β := do
    let pRes := realCompressionBranchInteractive Pallas.relaxedNIFSOps Pallas.IPA.ops
      BellaNova.Pallas.commitBlindedAffine (·.gens) (·.h) pp.shapePrimary pp.ckPrimary uPallas
      rU1 rW1 randPrim ipaPrim chP.rho.val chP.outer.tauV.toArray chP.outer.rXV.toArray
      chP.outer.inner.rIn chP.outer.inner.rYV.toArray chP.outer.inner.rest.beta
      chP.outer.inner.rest.rUV.toArray chP.outer.inner.rest.alpha
      chP.outer.inner.rest.ipa.wIpa.val (chP.outer.inner.rest.ipa.usV.toArray.map Units.val)
      chP.outer.inner.rest.ipa.cIpa
    let ((), cache1) ← (progP pRes chP).run shaSlice
    let chS ← sampChS
    let sRes := realCompressionBranchInteractive Vesta.relaxedNIFSOps Vesta.IPA.ops
      BellaNova.Vesta.commitBlindedAffine (·.gens) (·.h) pp.shapeSecondary pp.ckSecondary uVesta
      rU2' rW2' randSec ipaSec chS.rho.val chS.outer.tauV.toArray chS.outer.rXV.toArray
      chS.outer.inner.rIn chS.outer.inner.rYV.toArray chS.outer.inner.rest.beta
      chS.outer.inner.rest.rUV.toArray chS.outer.inner.rest.alpha
      chS.outer.inner.rest.ipa.wIpa.val (chS.outer.inner.rest.ipa.usV.toArray.map Units.val)
      chS.outer.inner.rest.ipa.cIpa
    let ((), cache2) ← (progS sRes chS).run cache1
    let fullCache : NovaROSpec.QueryCache :=
      ⟨fun | .inl q => cache2.toFn q | .inr q => cacheAfterNifs.toFn (.inr q)⟩
    contAdv (mkPrf pRes sRes, fullCache)
  -- Move `sampChP` outermost across `(sampRandPrim, sampRandSec, sampIpaPrim, sampIpaSec)`
  have hchP_out :
      (do
        let randPrim ← sampRandPrim
        let randSec ← sampRandSec
        let ipaPrim ← sampIpaPrim
        let ipaSec ← sampIpaSec
        let chP ← sampChP
        fullTail randPrim randSec ipaPrim ipaSec chP) =ᵈ
      (do
        let chP ← sampChP
        let randPrim ← sampRandPrim
        let ipaPrim ← sampIpaPrim
        let randSec ← sampRandSec
        let ipaSec ← sampIpaSec
        fullTail randPrim randSec ipaPrim ipaSec chP) := by
    have h4 :
        (do
          let randPrim ← sampRandPrim
          let randSec ← sampRandSec
          let ipaPrim ← sampIpaPrim
          let ipaSec ← sampIpaSec
          let chP ← sampChP
          fullTail randPrim randSec ipaPrim ipaSec chP) =ᵈ
        (do
          let randPrim ← sampRandPrim
          let randSec ← sampRandSec
          let ipaPrim ← sampIpaPrim
          let chP ← sampChP
          let ipaSec ← sampIpaSec
          fullTail randPrim randSec ipaPrim ipaSec chP) :=
      EvalDistEq.bind_right sampRandPrim fun rp =>
        EvalDistEq.bind_right sampRandSec fun rs =>
        EvalDistEq.bind_right sampIpaPrim fun ip =>
        EvalDistEq.bind_bind_swap sampIpaSec sampChP fun is chP => fullTail rp rs ip is chP
    have h3 :
        (do
          let randPrim ← sampRandPrim
          let randSec ← sampRandSec
          let ipaPrim ← sampIpaPrim
          let chP ← sampChP
          let ipaSec ← sampIpaSec
          fullTail randPrim randSec ipaPrim ipaSec chP) =ᵈ
        (do
          let randPrim ← sampRandPrim
          let randSec ← sampRandSec
          let chP ← sampChP
          let ipaPrim ← sampIpaPrim
          let ipaSec ← sampIpaSec
          fullTail randPrim randSec ipaPrim ipaSec chP) :=
      EvalDistEq.bind_right sampRandPrim fun rp =>
        EvalDistEq.bind_right sampRandSec fun rs =>
        EvalDistEq.bind_bind_swap sampIpaPrim sampChP fun ip chP =>
          sampIpaSec >>= fun is => fullTail rp rs ip is chP
    have h2 :
        (do
          let randPrim ← sampRandPrim
          let randSec ← sampRandSec
          let chP ← sampChP
          let ipaPrim ← sampIpaPrim
          let ipaSec ← sampIpaSec
          fullTail randPrim randSec ipaPrim ipaSec chP) =ᵈ
        (do
          let randPrim ← sampRandPrim
          let chP ← sampChP
          let randSec ← sampRandSec
          let ipaPrim ← sampIpaPrim
          let ipaSec ← sampIpaSec
          fullTail randPrim randSec ipaPrim ipaSec chP) :=
      EvalDistEq.bind_right sampRandPrim fun rp =>
        EvalDistEq.bind_bind_swap sampRandSec sampChP fun rs chP =>
          sampIpaPrim >>= fun ip => sampIpaSec >>= fun is => fullTail rp rs ip is chP
    have h1 :
        (do
          let randPrim ← sampRandPrim
          let chP ← sampChP
          let randSec ← sampRandSec
          let ipaPrim ← sampIpaPrim
          let ipaSec ← sampIpaSec
          fullTail randPrim randSec ipaPrim ipaSec chP) =ᵈ
        (do
          let chP ← sampChP
          let randPrim ← sampRandPrim
          let randSec ← sampRandSec
          let ipaPrim ← sampIpaPrim
          let ipaSec ← sampIpaSec
          fullTail randPrim randSec ipaPrim ipaSec chP) :=
      EvalDistEq.bind_bind_swap sampRandPrim sampChP fun rp chP =>
        sampRandSec >>= fun rs => sampIpaPrim >>= fun ip => sampIpaSec >>= fun is =>
          fullTail rp rs ip is chP
    have h0 :
        (do
          let chP ← sampChP
          let randPrim ← sampRandPrim
          let randSec ← sampRandSec
          let ipaPrim ← sampIpaPrim
          let ipaSec ← sampIpaSec
          fullTail randPrim randSec ipaPrim ipaSec chP) =ᵈ
        (do
          let chP ← sampChP
          let randPrim ← sampRandPrim
          let ipaPrim ← sampIpaPrim
          let randSec ← sampRandSec
          let ipaSec ← sampIpaSec
          fullTail randPrim randSec ipaPrim ipaSec chP) :=
      EvalDistEq.bind_right sampChP fun chP =>
        EvalDistEq.bind_right sampRandPrim fun rp =>
        EvalDistEq.bind_bind_swap sampRandSec sampIpaPrim fun rs ip =>
          sampIpaSec >>= fun is => fullTail rp rs ip is chP
    exact h4.trans (h3.trans (h2.trans (h1.trans h0)))
  refine hchP_out.trans ?_
  refine EvalDistEq.bind_right sampChP fun chP => ?_
  dsimp only [fullTail]
  have hP_hvzk := relaxedNIFS_spartan_interactive_perfectHVZK
    (C := Pallas.instLawfulCommitmentCurvePallas) hPed1 hBij1 uPallas huPallasOn
    pp.shapePrimary hValidV.shapePrimary_wf hkPos1 hk62_1 hCompV.ckPrimary_ipa hUS1
    rU1 rW1 hsat1 hX1 chP.rho.val (Units.ne_zero _)
    chP.outer.tauV.toArray chP.outer.rXV.toArray
    (by simp) (by simp) chP.outer.inner.rIn chP.outer.inner.rYV.toArray
    (by simp) chP.outer.inner.rest.beta chP.outer.inner.rest.rUV.toArray
    (by simp) chP.outer.inner.rest.alpha chP.outer.inner.rest.ipa.wIpa.val
    (Units.ne_zero _) (chP.outer.inner.rest.ipa.usV.toArray.map Units.val)
    (by simp) (fun j hj => by
      simp only [Array.getElem_map]
      exact Units.ne_zero _) chP.outer.inner.rest.ipa.cIpa
  let mkP (randPrim : RandomRelaxedSeed VestaFp) (ipaPrim : IPARandomness VestaFp) :=
    realCompressionBranchInteractive Pallas.relaxedNIFSOps Pallas.IPA.ops
      BellaNova.Pallas.commitBlindedAffine (·.gens) (·.h) pp.shapePrimary pp.ckPrimary uPallas
      rU1 rW1 randPrim ipaPrim chP.rho.val chP.outer.tauV.toArray chP.outer.rXV.toArray
      chP.outer.inner.rIn chP.outer.inner.rYV.toArray chP.outer.inner.rest.beta
      chP.outer.inner.rest.rUV.toArray chP.outer.inner.rest.alpha
      chP.outer.inner.rest.ipa.wIpa.val (chP.outer.inner.rest.ipa.usV.toArray.map Units.val)
      chP.outer.inner.rest.ipa.cIpa
  let mkS (randSec : RandomRelaxedSeed PallasFp) (ipaSec : IPARandomness PallasFp)
      (chS : BranchChallenges PallasFp pp.shapeSecondary.numRoundsX
        pp.shapeSecondary.numRoundsY pp.shapeSecondary.numRoundsK) :=
    realCompressionBranchInteractive Vesta.relaxedNIFSOps Vesta.IPA.ops
      BellaNova.Vesta.commitBlindedAffine (·.gens) (·.h) pp.shapeSecondary pp.ckSecondary uVesta
      rU2' rW2' randSec ipaSec chS.rho.val chS.outer.tauV.toArray chS.outer.rXV.toArray
      chS.outer.inner.rIn chS.outer.inner.rYV.toArray chS.outer.inner.rest.beta
      chS.outer.inner.rest.rUV.toArray chS.outer.inner.rest.alpha
      chS.outer.inner.rest.ipa.wIpa.val (chS.outer.inner.rest.ipa.usV.toArray.map Units.val)
      chS.outer.inner.rest.ipa.cIpa
  let secTail (pRes : RelaxedNIFSProof Pallas.RelaxedR1CSInstance BellaNova.Pallas.Affine ×
        RelaxedR1CSSNARK BellaNova.Pallas.Affine VestaFp)
      (cache1 : Sha256ROSpec.QueryCache)
      (chS : BranchChallenges PallasFp pp.shapeSecondary.numRoundsX
        pp.shapeSecondary.numRoundsY pp.shapeSecondary.numRoundsK)
      (randSec : RandomRelaxedSeed PallasFp) (ipaSec : IPARandomness PallasFp) : ProbComp β := do
    let sRes := mkS randSec ipaSec chS
    let ((), cache2) ← (progS sRes chS).run cache1
    let fullCache : NovaROSpec.QueryCache :=
      ⟨fun | .inl q => cache2.toFn q | .inr q => cacheAfterNifs.toFn (.inr q)⟩
    contAdv (mkPrf pRes sRes, fullCache)
  -- Move `(sampRandSec, sampIpaSec)` past `(progP ... chP).run shaSlice` and `sampChS`
  have hmoveS1 :
      (do
        let randPrim ← sampRandPrim
        let ipaPrim ← sampIpaPrim
        let randSec ← sampRandSec
        let ipaSec ← sampIpaSec
        let ((), cache1) ← (progP (mkP randPrim ipaPrim) chP).run shaSlice
        let chS ← sampChS
        secTail (mkP randPrim ipaPrim) cache1 chS randSec ipaSec) =ᵈ
      (do
        let randPrim ← sampRandPrim
        let ipaPrim ← sampIpaPrim
        let ((), cache1) ← (progP (mkP randPrim ipaPrim) chP).run shaSlice
        let chS ← sampChS
        let randSec ← sampRandSec
        let ipaSec ← sampIpaSec
        secTail (mkP randPrim ipaPrim) cache1 chS randSec ipaSec) := by
    refine EvalDistEq.bind_right sampRandPrim fun rp =>
      EvalDistEq.bind_right sampIpaPrim fun ip => ?_
    have ha :
        (do
          let randSec ← sampRandSec
          let ipaSec ← sampIpaSec
          let ((), cache1) ← (progP (mkP rp ip) chP).run shaSlice
          let chS ← sampChS
          secTail (mkP rp ip) cache1 chS randSec ipaSec) =ᵈ
        (do
          let randSec ← sampRandSec
          let ((), cache1) ← (progP (mkP rp ip) chP).run shaSlice
          let ipaSec ← sampIpaSec
          let chS ← sampChS
          secTail (mkP rp ip) cache1 chS randSec ipaSec) :=
      EvalDistEq.bind_right sampRandSec fun rs =>
        EvalDistEq.bind_bind_swap sampIpaSec ((progP (mkP rp ip) chP).run shaSlice)
          fun is uc1 => sampChS >>= fun chS => secTail (mkP rp ip) uc1.2 chS rs is
    have hb :
        (do
          let randSec ← sampRandSec
          let ((), cache1) ← (progP (mkP rp ip) chP).run shaSlice
          let ipaSec ← sampIpaSec
          let chS ← sampChS
          secTail (mkP rp ip) cache1 chS randSec ipaSec) =ᵈ
        (do
          let ((), cache1) ← (progP (mkP rp ip) chP).run shaSlice
          let randSec ← sampRandSec
          let ipaSec ← sampIpaSec
          let chS ← sampChS
          secTail (mkP rp ip) cache1 chS randSec ipaSec) :=
      EvalDistEq.bind_bind_swap sampRandSec ((progP (mkP rp ip) chP).run shaSlice)
        fun rs uc1 => sampIpaSec >>= fun is => sampChS >>= fun chS =>
          secTail (mkP rp ip) uc1.2 chS rs is
    have hc :
        (do
          let ((), cache1) ← (progP (mkP rp ip) chP).run shaSlice
          let randSec ← sampRandSec
          let ipaSec ← sampIpaSec
          let chS ← sampChS
          secTail (mkP rp ip) cache1 chS randSec ipaSec) =ᵈ
        (do
          let ((), cache1) ← (progP (mkP rp ip) chP).run shaSlice
          let randSec ← sampRandSec
          let chS ← sampChS
          let ipaSec ← sampIpaSec
          secTail (mkP rp ip) cache1 chS randSec ipaSec) :=
      EvalDistEq.bind_right ((progP (mkP rp ip) chP).run shaSlice) fun uc1 =>
        EvalDistEq.bind_right sampRandSec fun rs =>
        EvalDistEq.bind_bind_swap sampIpaSec sampChS fun is chS =>
          secTail (mkP rp ip) uc1.2 chS rs is
    have hd :
        (do
          let ((), cache1) ← (progP (mkP rp ip) chP).run shaSlice
          let randSec ← sampRandSec
          let chS ← sampChS
          let ipaSec ← sampIpaSec
          secTail (mkP rp ip) cache1 chS randSec ipaSec) =ᵈ
        (do
          let ((), cache1) ← (progP (mkP rp ip) chP).run shaSlice
          let chS ← sampChS
          let randSec ← sampRandSec
          let ipaSec ← sampIpaSec
          secTail (mkP rp ip) cache1 chS randSec ipaSec) :=
      EvalDistEq.bind_right ((progP (mkP rp ip) chP).run shaSlice) fun uc1 =>
        EvalDistEq.bind_bind_swap sampRandSec sampChS fun rs chS =>
          sampIpaSec >>= fun is => secTail (mkP rp ip) uc1.2 chS rs is
    exact ha.trans (hb.trans (hc.trans hd))
  refine hmoveS1.trans ?_
  -- Collapse Primary `(sampRandPrim, sampIpaPrim)` to `simCompressionBranchInteractive`
  have hP_sub :
      (do
        let randPrim ← sampRandPrim
        let ipaPrim ← sampIpaPrim
        let ((), cache1) ← (progP (mkP randPrim ipaPrim) chP).run shaSlice
        let chS ← sampChS
        let randSec ← sampRandSec
        let ipaSec ← sampIpaSec
        secTail (mkP randPrim ipaPrim) cache1 chS randSec ipaSec) =ᵈ
      (do
        let pRes ← simCompressionBranchInteractive Pallas.relaxedNIFSOps Pallas.IPA.ops
          BellaNova.Pallas.commitBlindedAffine (·.h) BellaNova.Pallas.commitChecked
          pp.shapePrimary pp.ckPrimary uPallas rU1 chP.rho.val chP.outer.tauV.toArray
          chP.outer.rXV.toArray chP.outer.inner.rIn chP.outer.inner.rYV.toArray
          chP.outer.inner.rest.beta chP.outer.inner.rest.rUV.toArray
          chP.outer.inner.rest.alpha chP.outer.inner.rest.ipa.wIpa.val
          (chP.outer.inner.rest.ipa.usV.toArray.map Units.val) chP.outer.inner.rest.ipa.cIpa
        let ((), cache1) ← (progP pRes chP).run shaSlice
        let chS ← sampChS
        let randSec ← sampRandSec
        let ipaSec ← sampIpaSec
        secTail pRes cache1 chS randSec ipaSec) := by
    have hfac :
        (do
          let randPrim ← sampRandPrim
          let ipaPrim ← sampIpaPrim
          let ((), cache1) ← (progP (mkP randPrim ipaPrim) chP).run shaSlice
          let chS ← sampChS
          let randSec ← sampRandSec
          let ipaSec ← sampIpaSec
          secTail (mkP randPrim ipaPrim) cache1 chS randSec ipaSec) =
        ((do
          let randPrim ← sampRandPrim
          let ipaPrim ← sampIpaPrim
          pure (mkP randPrim ipaPrim)) >>= fun pRes => do
            let ((), cache1) ← (progP pRes chP).run shaSlice
            let chS ← sampChS
            let randSec ← sampRandSec
            let ipaSec ← sampIpaSec
            secTail pRes cache1 chS randSec ipaSec) := by
      simp only [bind_assoc, pure_bind]
    rw [hfac]
    simp only [pallas_inst_rnifsOps_eq, pallas_inst_ipaOps_eq, pallas_inst_ckGens_eq, pallas_inst_ckH_eq,
      pallas_inst_commitBlindedAffine_eq, pallas_inst_commitChecked_eq] at hP_hvzk
    exact EvalDistEq.bind_left hP_hvzk _
  refine hP_sub.trans ?_
  -- Collapse Secondary `(sampRandSec, sampIpaSec)` and swap `cache1` after `(chS, sRes)`
  refine EvalDistEq.bind_right _ fun pRes => ?_
  have hS_step :
      (do
        let ((), cache1) ← (progP pRes chP).run shaSlice
        let chS ← sampChS
        let randSec ← sampRandSec
        let ipaSec ← sampIpaSec
        secTail pRes cache1 chS randSec ipaSec) =ᵈ
      (do
        let ((), cache1) ← (progP pRes chP).run shaSlice
        let chS ← sampChS
        let sRes ← simCompressionBranchInteractive Vesta.relaxedNIFSOps Vesta.IPA.ops
          BellaNova.Vesta.commitBlindedAffine (·.h) BellaNova.Vesta.commitChecked
          pp.shapeSecondary pp.ckSecondary uVesta rU2' chS.rho.val chS.outer.tauV.toArray
          chS.outer.rXV.toArray chS.outer.inner.rIn chS.outer.inner.rYV.toArray
          chS.outer.inner.rest.beta chS.outer.inner.rest.rUV.toArray
          chS.outer.inner.rest.alpha chS.outer.inner.rest.ipa.wIpa.val
          (chS.outer.inner.rest.ipa.usV.toArray.map Units.val) chS.outer.inner.rest.ipa.cIpa
        let ((), cache2) ← (progS sRes chS).run cache1
        let fullCache : NovaROSpec.QueryCache :=
          ⟨fun | .inl q => cache2.toFn q | .inr q => cacheAfterNifs.toFn (.inr q)⟩
        contAdv (mkPrf pRes sRes, fullCache)) := by
    refine EvalDistEq.bind_right ((progP pRes chP).run shaSlice) fun uc1 =>
      EvalDistEq.bind_right sampChS fun chS => ?_
    have hS_hvzk := relaxedNIFS_spartan_interactive_perfectHVZK
      (C := Vesta.instLawfulCommitmentCurveVesta) hPed2 hBij2 uVesta huVestaOn
      pp.shapeSecondary hValidV.shapeSecondary_wf hkPos2 hk62_2 hCompV.ckSecondary_ipa hUS2
      rU2' rW2' hsat2 hX2' chS.rho.val (Units.ne_zero _)
      chS.outer.tauV.toArray chS.outer.rXV.toArray
      (by simp) (by simp) chS.outer.inner.rIn chS.outer.inner.rYV.toArray
      (by simp) chS.outer.inner.rest.beta chS.outer.inner.rest.rUV.toArray
      (by simp) chS.outer.inner.rest.alpha chS.outer.inner.rest.ipa.wIpa.val
      (Units.ne_zero _) (chS.outer.inner.rest.ipa.usV.toArray.map Units.val)
      (by simp) (fun j hj => by
        simp only [Array.getElem_map]
        exact Units.ne_zero _) chS.outer.inner.rest.ipa.cIpa
    have hfacS :
        (do
          let randSec ← sampRandSec
          let ipaSec ← sampIpaSec
          secTail pRes uc1.2 chS randSec ipaSec) =
        ((do
          let randSec ← sampRandSec
          let ipaSec ← sampIpaSec
          pure (mkS randSec ipaSec chS)) >>= fun sRes => do
            let ((), cache2) ← (progS sRes chS).run uc1.2
            let fullCache : NovaROSpec.QueryCache :=
              ⟨fun | .inl q => cache2.toFn q | .inr q => cacheAfterNifs.toFn (.inr q)⟩
            contAdv (mkPrf pRes sRes, fullCache)) := by
      simp only [secTail, bind_assoc, pure_bind]
    rw [hfacS]
    simp only [vesta_inst_rnifsOps_eq, vesta_inst_ipaOps_eq, vesta_inst_ckGens_eq, vesta_inst_ckH_eq,
      vesta_inst_commitBlindedAffine_eq, vesta_inst_commitChecked_eq] at hS_hvzk
    exact EvalDistEq.bind_left hS_hvzk _
  refine hS_step.trans ?_
  -- Move `(progP pRes chP).run shaSlice` past `sampChS` and `simCompressionBranchInteractive`
  let simS (chS : BranchChallenges PallasFp pp.shapeSecondary.numRoundsX
        pp.shapeSecondary.numRoundsY pp.shapeSecondary.numRoundsK) :=
    simCompressionBranchInteractive Vesta.relaxedNIFSOps Vesta.IPA.ops
      BellaNova.Vesta.commitBlindedAffine (·.h) BellaNova.Vesta.commitChecked
      pp.shapeSecondary pp.ckSecondary uVesta rU2' chS.rho.val chS.outer.tauV.toArray
      chS.outer.rXV.toArray chS.outer.inner.rIn chS.outer.inner.rYV.toArray
      chS.outer.inner.rest.beta chS.outer.inner.rest.rUV.toArray
      chS.outer.inner.rest.alpha chS.outer.inner.rest.ipa.wIpa.val
      (chS.outer.inner.rest.ipa.usV.toArray.map Units.val) chS.outer.inner.rest.ipa.cIpa
  have hs1 :
      (do
        let ((), cache1) ← (progP pRes chP).run shaSlice
        let chS ← sampChS
        let sRes ← simS chS
        let ((), cache2) ← (progS sRes chS).run cache1
        let fullCache : NovaROSpec.QueryCache :=
          ⟨fun | .inl q => cache2.toFn q | .inr q => cacheAfterNifs.toFn (.inr q)⟩
        contAdv (mkPrf pRes sRes, fullCache)) =ᵈ
      (do
        let chS ← sampChS
        let ((), cache1) ← (progP pRes chP).run shaSlice
        let sRes ← simS chS
        let ((), cache2) ← (progS sRes chS).run cache1
        let fullCache : NovaROSpec.QueryCache :=
          ⟨fun | .inl q => cache2.toFn q | .inr q => cacheAfterNifs.toFn (.inr q)⟩
        contAdv (mkPrf pRes sRes, fullCache)) :=
    EvalDistEq.bind_bind_swap ((progP pRes chP).run shaSlice) sampChS
      fun uc1 chS => simS chS >>= fun sRes => (progS sRes chS).run uc1.2 >>= fun uc2 =>
        contAdv (mkPrf pRes sRes,
          ⟨fun | .inl q => uc2.2.toFn q | .inr q => cacheAfterNifs.toFn (.inr q)⟩)
  have hs2 :
      (do
        let chS ← sampChS
        let ((), cache1) ← (progP pRes chP).run shaSlice
        let sRes ← simS chS
        let ((), cache2) ← (progS sRes chS).run cache1
        let fullCache : NovaROSpec.QueryCache :=
          ⟨fun | .inl q => cache2.toFn q | .inr q => cacheAfterNifs.toFn (.inr q)⟩
        contAdv (mkPrf pRes sRes, fullCache)) =ᵈ
      (do
        let chS ← sampChS
        let sRes ← simS chS
        let ((), cache1) ← (progP pRes chP).run shaSlice
        let ((), cache2) ← (progS sRes chS).run cache1
        let fullCache : NovaROSpec.QueryCache :=
          ⟨fun | .inl q => cache2.toFn q | .inr q => cacheAfterNifs.toFn (.inr q)⟩
        contAdv (mkPrf pRes sRes, fullCache)) :=
    EvalDistEq.bind_right sampChS fun chS =>
      EvalDistEq.bind_bind_swap ((progP pRes chP).run shaSlice) (simS chS)
        fun uc1 sRes => (progS sRes chS).run uc1.2 >>= fun uc2 =>
          contAdv (mkPrf pRes sRes,
            ⟨fun | .inl q => uc2.2.toFn q | .inr q => cacheAfterNifs.toFn (.inr q)⟩)
  exact hs1.trans hs2

private theorem vesta_commT_hiding {arity : Nat} {UserH : Type}
    {pp : PublicParams arity UserH} (hGen : ValidNovaZKGenerators pp)
    (hPed2 : Vesta.PedersenHomomorphic pp.ckSecondary)
    (T : Array PallasFp) (hT : T.size = pp.shapeSecondary.numCons)
    (hConsLe : pp.shapeSecondary.numCons ≤ pp.ckSecondary.gens.size) :
    (BellaNova.Vesta.commitBlindedAffine pp.ckSecondary T <$> ($ᵗ PallasFp)) =ᵈ
      (BellaNova.Vesta.commitBlindedAffine pp.ckSecondary #[] <$> ($ᵗ PallasFp)) := by
  have hh := vesta_pedersen_perfectlyHiding hPed2 hGen.blindSecondary hGen.cardSecondary hConsLe
    T (Array.replicate pp.shapeSecondary.numCons 0) hT (Array.size_replicate ..)
  have hrep : (BellaNova.Vesta.commitBlindedAffine pp.ckSecondary
      (Array.replicate pp.shapeSecondary.numCons 0) <$> ($ᵗ PallasFp)) =
      (BellaNova.Vesta.commitBlindedAffine pp.ckSecondary #[] <$> ($ᵗ PallasFp)) := by
    congr 1
    funext r
    have ha := Vesta.commitBlindedAffine_append_replicate_zero hPed2 #[] pp.shapeSecondary.numCons r
      (by simpa using hConsLe)
    simpa only [Array.empty_append] using ha
  exact hrep ▸ hh

private theorem mem_support_randomRelaxedSeed_uniform {F : Type} [Zero F] [SampleableType F]
    {numAux numPub : Nat} {rnd : RandomRelaxedSeed F}
    (hr : rnd ∈ support (RandomRelaxedSeed.uniform F numAux numPub)) :
    rnd.W.size = numAux ∧ rnd.x.size = numPub := by
  unfold RandomRelaxedSeed.uniform at hr
  simp only [mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at hr
  rcases hr with ⟨W, -, _, -, x, -, _, -, _, -, _, -, rfl⟩
  exact ⟨Vector.size_toArray W, Vector.size_toArray x⟩

private theorem liftSha256CacheProg_map {α β : Type} (f : α → β)
    (m : StateT Sha256ROSpec.QueryCache ProbComp α) (c : NovaROSpec.QueryCache) :
    liftSha256CacheProg (f <$> m) c = Prod.map f id <$> liftSha256CacheProg m c := by
  rw [map_eq_bind_pure_comp (m := ProbComp) (f := Prod.map f id)]
  dsimp only [liftSha256CacheProg]
  have hmap : (f <$> m) { toFn := fun q => c.toFn (.inl q) } =
      (m { toFn := fun q => c.toFn (.inl q) } >>= fun p => pure (f p.1, p.2)) := by
    change (f <$> m).run { toFn := fun q => c.toFn (.inl q) } = _
    rw [StateT.run_map, map_eq_bind_pure_comp]
    rfl
  rw [hmap]
  simp only [bind_assoc, pure_bind, Function.comp_def, Prod.map_apply, id_eq]

private theorem nextVestaNIFS_support_sha_eq
    (cache₁ : NovaROSpec.QueryCache) (inp2 : CycleNovaNIFSInput 2 4 VestaFp)
    {rFull2 : VestaFp} {cacheAfterNifs : NovaROSpec.QueryCache}
    (hmem : (rFull2, cacheAfterNifs) ∈ support (match cache₁ (.inr (.inr inp2)) with
      | some v => pure (v, cache₁)
      | none => (do
          let v ← $ᵗ VestaFp
          pure (v, cache₁.cacheQuery (.inr (.inr inp2)) v)))) :
    ∀ q : ByteArray, cacheAfterNifs.toFn (.inl q) = cache₁.toFn (.inl q) := by
  rcases hc : cache₁ (.inr (.inr inp2)) with _ | v <;> rw [hc] at hmem
  · rw [mem_support_bind_iff] at hmem
    obtain ⟨v', -, hv'⟩ := hmem
    rw [support_pure, Set.mem_singleton_iff] at hv'
    cases hv'
    intro q
    rfl
  · rw [support_pure, Set.mem_singleton_iff] at hmem
    cases hmem
    intro q
    rfl

private theorem realBranches_toOption_eq {arity : Nat}
    (shapePrim : R1CSShape VestaFp) (ckPrim : BellaNova.Pallas.GeneratorParams)
    (shapeSec : R1CSShape PallasFp) (ckSec : BellaNova.Vesta.GeneratorParams)
    (trPrim trSec : ROTranscript)
    (rU1 : Pallas.RelaxedR1CSInstance) (rW1 : RelaxedR1CSWitness VestaFp)
    (rU2' : Vesta.RelaxedR1CSInstance) (rW2' : RelaxedR1CSWitness PallasFp)
    (randPrim : RandomRelaxedSeed VestaFp) (randSec : RandomRelaxedSeed PallasFp)
    (ipaPrim : IPARandomness VestaFp) (ipaSec : IPARandomness PallasFp)
    (e1 e2 e3 e4 e5 e6 : String)
    (mkPrf : RelaxedNIFSProof Pallas.RelaxedR1CSInstance BellaNova.Pallas.Affine ×
        RelaxedR1CSSNARK BellaNova.Pallas.Affine VestaFp →
      RelaxedNIFSProof Vesta.RelaxedR1CSInstance BellaNova.Vesta.Affine ×
        RelaxedR1CSSNARK BellaNova.Vesta.Affine PallasFp →
      CompressedSNARK arity) :
    (Except.toOption <$> (do
      let .ok (uRand1, wRand1) := Pallas.sampleRandomSatisfyingRelaxed shapePrim ckPrim randPrim
        | return .error e1
      let rn1 ← romProveRelaxedNIFS Pallas.relaxedNIFSOps vestaROTranscriptOps
        shapePrim ckPrim trPrim rU1 rW1 uRand1 wRand1 randPrim.rT
      let .ok (zkFoldPrimary, u1Star, w1Star, trP1) := rn1 | return .error e2
      let sp1 ← romProveSpartan Pallas.RelaxedR1CSSNARK.ops vestaROTranscriptOps "Pallas"
        Pallas.IPA.deriveU? (·.gens) (·.h) shapePrim ckPrim trP1 u1Star w1Star ipaPrim
      let .ok (snarkPrimary, _) := sp1 | return .error e3
      let .ok (uRand2, wRand2) := Vesta.sampleRandomSatisfyingRelaxed shapeSec ckSec randSec
        | return .error e4
      let rn2 ← romProveRelaxedNIFS Vesta.relaxedNIFSOps pallasROTranscriptOps
        shapeSec ckSec trSec rU2' rW2' uRand2 wRand2 randSec.rT
      let .ok (zkFoldSecondary, u2Star, w2Star, trS1) := rn2 | return .error e5
      let sp2 ← romProveSpartan Vesta.RelaxedR1CSSNARK.ops pallasROTranscriptOps "Vesta"
        Vesta.IPA.deriveU? (·.gens) (·.h) shapeSec ckSec trS1 u2Star w2Star ipaSec
      let .ok (snarkSecondary, _) := sp2 | return .error e6
      return .ok (mkPrf (zkFoldPrimary, snarkPrimary) (zkFoldSecondary, snarkSecondary)))) =
    layerARealBranches shapePrim ckPrim shapeSec ckSec trPrim trSec rU1 rW1 rU2' rW2'
      randPrim randSec ipaPrim ipaSec mkPrf := by
  unfold layerARealBranches
  cases Pallas.sampleRandomSatisfyingRelaxed shapePrim ckPrim randPrim with
  | error _ => simp [Functor.map, Except.toOption]
  | ok _ =>
      dsimp only
      rw [map_bind]
      congr 1; funext rn1
      cases rn1 with
      | error _ => simp [Functor.map, Except.toOption]
      | ok _ =>
          dsimp only
          rw [map_bind]
          congr 1; funext sp1
          cases sp1 with
          | error _ => simp [Functor.map, Except.toOption]
          | ok _ =>
              dsimp only
              cases Vesta.sampleRandomSatisfyingRelaxed shapeSec ckSec randSec with
              | error _ => simp [Functor.map, Except.toOption]
              | ok _ =>
                  dsimp only
                  rw [map_bind]
                  congr 1; funext rn2
                  cases rn2 with
                  | error _ => simp [Functor.map, Except.toOption]
                  | ok _ =>
                      dsimp only
                      rw [map_bind]
                      congr 1; funext sp2
                      cases sp2 with
                      | error _ => simp [Functor.map, Except.toOption]
                      | ok _ => simp [Functor.map, Except.toOption]

private theorem simCompressedLayerA_bind_eq {arity : Nat} {UserH β : Type}
    (pp : PublicParams arity UserH)
    {uPallas : BellaNova.Pallas.Affine} (hUP : Pallas.IPA.deriveU? = some uPallas)
    {uVesta : BellaNova.Vesta.Affine} (hUV : Vesta.IPA.deriveU? = some uVesta)
    (numSteps : Nat) (z0 zi : Vector VestaFp arity)
    (rU1 : Pallas.RelaxedR1CSInstance) (rU2 : Vesta.RelaxedR1CSInstance)
    (l_u2 : Vesta.R1CSInstance) (ri1 : VestaFp) (ri2 : PallasFp)
    (cache₁ : NovaROSpec.QueryCache)
    (contAdv : CompressedSNARK arity × NovaROSpec.QueryCache → ProbComp β) :
    (do
      let rTnifsSim ← $ᵗ PallasFp
      let commT := BellaNova.Vesta.commitBlindedAffine pp.ckSecondary #[] rTnifsSim
      let inp2 := Vesta.toCycleNIFSInput pp.digest.primary rU2 l_u2 commT
      let (rFull2, cacheAfterNifs) ←
        match cache₁ (.inr (.inr inp2)) with
        | some v => pure (v, cache₁)
        | none => do
            let v ← $ᵗ VestaFp
            pure (v, cache₁.cacheQuery (.inr (.inr inp2)) v)
      let r2 := PallasFp.ofNat (rFull2.toNat % 2 ^ nifsChallBits)
      let rU2' := rU2.fold l_u2 commT r2
      let trBase := romInitCompressedTranscript pp.digest numSteps z0 zi rU1 rU2 l_u2 ⟨commT⟩ ri1 ri2
      let trPrim := trBase.absorbU64 "curve_branch" 0
      let trSec := trBase.absorbU64 "curve_branch" 1
      let chP ← sampleBranchChallenges VestaFp pp.shapePrimary.numRoundsX
        pp.shapePrimary.numRoundsY pp.shapePrimary.numRoundsK
      let pRes ← simCompressionBranchInteractive Pallas.relaxedNIFSOps Pallas.IPA.ops
        BellaNova.Pallas.commitBlindedAffine (·.h) BellaNova.Pallas.commitChecked
        pp.shapePrimary pp.ckPrimary uPallas rU1 chP.rho.val chP.outer.tauV.toArray
        chP.outer.rXV.toArray chP.outer.inner.rIn chP.outer.inner.rYV.toArray
        chP.outer.inner.rest.beta chP.outer.inner.rest.rUV.toArray
        chP.outer.inner.rest.alpha chP.outer.inner.rest.ipa.wIpa.val
        (chP.outer.inner.rest.ipa.usV.toArray.map Units.val) chP.outer.inner.rest.ipa.cIpa
      let chS ← sampleBranchChallenges PallasFp pp.shapeSecondary.numRoundsX
        pp.shapeSecondary.numRoundsY pp.shapeSecondary.numRoundsK
      let sRes ← simCompressionBranchInteractive Vesta.relaxedNIFSOps Vesta.IPA.ops
        BellaNova.Vesta.commitBlindedAffine (·.h) BellaNova.Vesta.commitChecked
        pp.shapeSecondary pp.ckSecondary uVesta rU2' chS.rho.val chS.outer.tauV.toArray
        chS.outer.rXV.toArray chS.outer.inner.rIn chS.outer.inner.rYV.toArray
        chS.outer.inner.rest.beta chS.outer.inner.rest.rUV.toArray
        chS.outer.inner.rest.alpha chS.outer.inner.rest.ipa.wIpa.val
        (chS.outer.inner.rest.ipa.usV.toArray.map Units.val) chS.outer.inner.rest.ipa.cIpa
      let (_, progCache) ← (liftSha256CacheProg do
        programCompressionBranchTranscript Pallas.relaxedNIFSOps Pallas.IPA.ops
          vestaROTranscriptOps Pasta.qLimbs VestaFp.toLimbs4 uPallas pp.shapePrimary trPrim rU1
          pRes.1 pRes.2 chP.rho.val chP.outer.tauV.toArray chP.outer.rXV.toArray
          chP.outer.inner.rIn chP.outer.inner.rYV.toArray chP.outer.inner.rest.beta
          chP.outer.inner.rest.rUV.toArray chP.outer.inner.rest.alpha
          chP.outer.inner.rest.ipa.wIpa.val (chP.outer.inner.rest.ipa.usV.toArray.map Units.val)
          chP.outer.inner.rest.ipa.cIpa
        programCompressionBranchTranscript Vesta.relaxedNIFSOps Vesta.IPA.ops
          pallasROTranscriptOps Pasta.pLimbs PallasFp.toLimbs4 uVesta pp.shapeSecondary trSec rU2'
          sRes.1 sRes.2 chS.rho.val chS.outer.tauV.toArray chS.outer.rXV.toArray
          chS.outer.inner.rIn chS.outer.inner.rYV.toArray chS.outer.inner.rest.beta
          chS.outer.inner.rest.rUV.toArray chS.outer.inner.rest.alpha
          chS.outer.inner.rest.ipa.wIpa.val (chS.outer.inner.rest.ipa.usV.toArray.map Units.val)
          chS.outer.inner.rest.ipa.cIpa).run cacheAfterNifs
      let prf : CompressedSNARK arity := {
        rU1 := rU1, rU2 := rU2, l_u2 := l_u2, nifsU2 := ⟨commT⟩,
        zkFoldPrimary := pRes.1, zkFoldSecondary := sRes.1,
        snarkPrimary := pRes.2, snarkSecondary := sRes.2,
        zi := zi, ri1 := ri1, ri2 := ri2 }
      contAdv (prf, progCache)) =
    (do
      let (prf, progCache) ← simCompressedLayerA pp numSteps z0 zi rU1 rU2 l_u2 ri1 ri2 cache₁
      contAdv (prf, progCache)) := by
  unfold simCompressedLayerA
  rw [hUP, hUV]
  simp only [Option.getD_some, sampleBranchChallenges, sampleOuterRestChallenges,
    sampleInnerRestChallenges, sampleBatchIPAChallenges, sampleIPAChallenges,
    bind_assoc, pure_bind]
  refine bind_congr fun rTnifsSim => ?_
  rcases cache₁.toFn (.inr (.inr (Vesta.toCycleNIFSInput pp.digest.primary rU2 l_u2
      (BellaNova.Vesta.commitBlindedAffine pp.ckSecondary #[] rTnifsSim)))) with _ | v
  · dsimp only
    simp only [bind_assoc, pure_bind]
  · dsimp only
    simp only [bind_assoc, pure_bind]

end LayerAAssembly

/-- Quantitative 2-stage adaptive programmable-ROM ZK advantage bound for Layer A
(`simCompressedLayerA`, `Q₁` pre-challenge and `Q₂` post-challenge `NovaROSpec` queries):
accounts for pre-challenge collision with the fresh uniform `nifsU2.commT` (`Q₁ / Pasta.p`),
the `compressedSNARKTranscriptSqueezes pp` rejection-sampling tails (`< 2⁻¹⁰²⁴` each), and
SHA-256 ratchet-seed / query collision probability (`sha256BirthdayBound`). -/
noncomputable def layerAROMZKBound {arity : Nat} {UserH : Type}
    (pp : PublicParams arity UserH) (Q₁ Q₂ : Nat) : ℝ≥0∞ :=
  let s := compressedSNARKTranscriptSqueezes pp
  (Q₁ : ℝ≥0∞) / (Pasta.p : ℝ≥0∞) +
    (s : ℝ≥0∞) * squeezeTailBound +
    sha256BirthdayBound (Q₁ + Q₂ + s * (1 + transcriptSqueezeMaxAttempts))

/-- **Layer A — 2-Stage Adaptive Programmable-ROM Zero-Knowledge of `CompressedSNARK`
(`D19` Layer A, `D28`, `G2`, `Finding 9`, `Finding 10`)**:
stated in the unified `NovaROSpec` model (`romProveCompressedSNARKFull`): under
`ValidNovaZKGenerators pp`, for **any** 2-stage adaptive distinguisher `(adv₁, adv₂)` where
`adv₁` makes `≤ Q₁` `NovaROSpec` queries before adaptively choosing a valid `recSnark` (with
single-step `rU2.u` no-wrap slack) and `adv₂` makes `≤ Q₂` post-challenge `NovaROSpec` queries,
running `romProveCompressedSNARKFull` in `NovaROSpec.randomOracle` is within `layerAROMZKBound pp Q₁ Q₂`
TV distance of running witness-free `simCompressedLayerA` (given **only** `(rU1, rU2, l_u2, zi,
ri1, ri2)` and `cache₁`, **zero** witnesses `(rW1, rW2, l_w2)`!) and continuing `adv₂` against `progCache`! -/
theorem compressedSNARK_layerA_rom_zk {arity : Nat} {UserH State α : Type}
    {pp : PublicParams arity UserH} (hGen : ValidNovaZKGenerators pp)
    {uPallas : BellaNova.Pallas.Affine} (hUP : Pallas.IPA.deriveU? = some uPallas)
    {uVesta : BellaNova.Vesta.Affine} (hUV : Vesta.IPA.deriveU? = some uVesta)
    (harity : arity < 2 ^ 32)
    (Q₁ Q₂ : Nat)
    (adv₁ : OracleComp (unifSpec + NovaROSpec) (RecursiveSNARK arity × State))
    (adv₂ : CompressedSNARK arity → State → OracleComp (unifSpec + NovaROSpec) α)
    (hQ₁ : IsROQueryBound adv₁ Q₁)
    (hQ₂ : ∀ prf st, IsROQueryBound (adv₂ prf st) Q₂) :
    let roImpl :=
      (QueryImpl.ofLift unifSpec (StateT NovaROSpec.QueryCache ProbComp)) +
        NovaROSpec.randomOracle
    let isValidTarget (recSnark : RecursiveSNARK arity) : Bool :=
      (Classical.propDecidable
        (RecursiveSNARK.verify pp recSnark recSnark.i recSnark.z0 = .ok recSnark.zi ∧
         recSnark.rU2.u.toNat + 2 ^ nifsChallBits < min Pasta.p Pasta.q)).decide
    let realGame : ProbComp (Option α) := do
      let ((recSnark, st), cache₁) ← (simulateQ roImpl adv₁).run ∅
      if !isValidTarget recSnark then pure none
      else
        let rand ← CompressRandomness.uniform pp.shapePrimary pp.shapeSecondary
        (simulateQ roImpl do
          let prfRes ← liftM (romProveCompressedSNARKFull pp recSnark rand)
          match prfRes with
          | .ok prf => some <$> adv₂ prf st
          | .error _ => pure none).run' cache₁
    let simGame : ProbComp (Option α) := do
      let ((recSnark, st), cache₁) ← (simulateQ roImpl adv₁).run ∅
      if !isValidTarget recSnark then pure none
      else
        let (prf, progCache) ← simCompressedLayerA pp recSnark.i recSnark.z0 recSnark.zi
          recSnark.rU1 recSnark.rU2 recSnark.l_u2 recSnark.ri1 recSnark.ri2 cache₁
        some <$> (simulateQ roImpl (adv₂ prf st)).run' progCache
    discreteETVDist realGame simGame ≤ layerAROMZKBound pp Q₁ Q₂ := by
  intro roImpl isValidTarget realGame simGame
  have _ := And.intro harity hQ₂
  have hCompV := (PublicParams.isValidForCompression_iff pp).mp hGen.isValidForCompression
  have hValidV := (PublicParams.isValid_iff pp).mp hCompV.isValid
  have hPed1 : Pallas.PedersenHomomorphic pp.ckPrimary :=
    Pallas.mkPedersenHomomorphic pp.ckPrimary hValidV.ckPrimary_packed hGen.gensPrimary
      hGen.hPrimary hGen.usizePrimary hGen.orderPrimary
  have hPed2 : Vesta.PedersenHomomorphic pp.ckSecondary :=
    Vesta.mkPedersenHomomorphic pp.ckSecondary hValidV.ckSecondary_packed hGen.gensSecondary
      hGen.hSecondary hGen.usizeSecondary hGen.orderSecondary
  have hRatchet := branchRatchets_bound pp
  let prefixRun := (simulateQ roImpl adv₁).run ∅
  refine (discreteETVDist_bind_bind_le_lintegral prefixRun _ _
    (fun _ => layerAROMZKBound pp Q₁ Q₂) ?_).trans ?_
  · rintro ⟨⟨recSnark, st⟩, cache₁⟩ hz
    by_cases hTgt : isValidTarget recSnark = true
    · simp only [hTgt, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      have ⟨hver, hNoWrap2⟩ := @of_decide_eq_true _ (Classical.propDecidable _) hTgt
      obtain ⟨hvp, _⟩ := (RecursiveSNARK.verify_eq_ok_iff ..).mp hver
      have hQ1_sha : {q : ByteArray | cache₁.toFn (.inl q) ≠ none}.encard ≤ (Q₁ : ℕ∞) :=
        roQueryBound_sha_cache_le adv₁ hQ₁ hz
      have hHeader : IVCHeaderProp pp.digest recSnark.i recSnark.z0 recSnark.zi
          recSnark.rU1 recSnark.rU2 recSnark.l_u2 recSnark.ri1 recSnark.ri2 :=
        ⟨hvp.step_eq ▸ hvp.step_pos, hvp.step_eq ▸ hvp.noWrap, hvp.l_u2_x_size,
         hvp.rU1_x_size, hvp.rU2_x_size, hvp.rU1_u_lt, hNoWrap2,
         hvp.rU1_commW_onCurve, hvp.rU1_commE_onCurve, hvp.rU2_commW_onCurve,
         hvp.rU2_commE_onCurve, hvp.l_u2_commW_onCurve,
         by rw [hvp.step_eq, hvp.z0_eq]; exact hvp.hash_primary,
         by rw [hvp.step_eq]; exact hvp.hash_secondary⟩
      have hValOk := (CompressedSNARK.validateIVCHeader_eq_ok_iff pp.digest recSnark.i
        recSnark.z0 recSnark.zi recSnark.rU1 recSnark.rU2 recSnark.l_u2 recSnark.ri1
        recSnark.ri2).mpr hHeader
      have hsat1 := (CommitmentModel.isSatRelaxed_iff_satRelaxedAt hPed1 ..).mp hvp.sat_rU1
      have hW1 : recSnark.rW1.W.size = pp.shapePrimary.numAux := hsat1.2.2.2.1
      have hE1 : recSnark.rW1.E.size = pp.shapePrimary.numCons := hsat1.2.2.2.2.1
      have hSat1_c := ((Pallas.isSatRelaxed_eq_true_iff hPed1 ..).mp hvp.sat_rU1).2.1
      have hX1 : recSnark.rU1.x.size = pp.shapePrimary.numPub := hSat1_c.2.2.2.1
      have hpub1 : 1 ≤ pp.shapePrimary.numPub := by rw [← hX1, hvp.rU1_x_size]; omega
      have hNifs' := Vesta.NIFS.prove_verify_complete hPed2 pp.digest.primary pp.shapeSecondary
        hvp.sat_rU2 hvp.sat_l_u2 hNoWrap2 0
      obtain ⟨hwf2, hmin2, hW2, hE2, hLW2, hX2, hLX2, _⟩ :=
        (Vesta.NIFS.proveChecked_eq_ok_iff ..).mp hNifs'.1
      have hpub2 : 1 ≤ pp.shapeSecondary.numPub := by rw [← hX2, hvp.rU2_x_size]; omega
      have hConsLe2 : pp.shapeSecondary.numCons ≤ pp.ckSecondary.gens.size :=
        le_trans (le_max_right _ _) hmin2
      let T := computeCrossTerm pp.shapeSecondary recSnark.rU2.u
        (R1CSShape.assembleRelaxed recSnark.rW2.W recSnark.rU2.u recSnark.rU2.x)
        (R1CSShape.assemble recSnark.l_w2.W recSnark.l_u2.x)
      have hT_sz : T.size = pp.shapeSecondary.numCons := computeCrossTerm_size ..
      have hPub2Eq2 : pp.shapeSecondary.numPub = 2 := hX2.symm.trans hvp.rU2_x_size
      have hCTSpec : ∀ rT,
          Vesta.commitT pp.shapeSecondary pp.ckSecondary recSnark.rU2 recSnark.rW2
            recSnark.l_u2 recSnark.l_w2 rT =
            (T, BellaNova.Vesta.commitBlindedAffine pp.ckSecondary T rT) := fun rT => by
        have h := Vesta.commitT_eq_spec hPed2 pp.shapeSecondary recSnark.rU2 recSnark.rW2
          recSnark.l_u2 recSnark.l_w2 rT hConsLe2
        exact Prod.ext h.1 (by rw [h.2, h.1])
      have hFoldAll : ∀ rT r2,
          Vesta.commitTChecked pp.shapeSecondary pp.ckSecondary recSnark.rU2 recSnark.rW2
            recSnark.l_u2 recSnark.l_w2 rT =
            .ok (T, BellaNova.Vesta.commitBlindedAffine pp.ckSecondary T rT) ∧
          recSnark.rU2.foldChecked recSnark.l_u2
            (BellaNova.Vesta.commitBlindedAffine pp.ckSecondary T rT) r2 =
            .ok (recSnark.rU2.fold recSnark.l_u2
              (BellaNova.Vesta.commitBlindedAffine pp.ckSecondary T rT) r2) ∧
          recSnark.rW2.foldChecked recSnark.l_w2 T rT r2 =
            .ok (recSnark.rW2.fold recSnark.l_w2 T rT r2) ∧
          Vesta.isSatRelaxed pp.shapeSecondary pp.ckSecondary
            (recSnark.rU2.fold recSnark.l_u2
              (BellaNova.Vesta.commitBlindedAffine pp.ckSecondary T rT) r2)
            (recSnark.rW2.fold recSnark.l_w2 T rT r2) = true := fun rT r2 => by
        have hs := Vesta.isSatRelaxed_fold hPed2 pp.shapeSecondary hvp.sat_rU2 hvp.sat_l_u2 rT r2
        rw [hCTSpec rT] at hs
        exact hs
      let shaCache₁ : Sha256ROSpec.QueryCache := ⟨fun q => cache₁.toFn (.inl q)⟩
      let contRes (p : Option (CompressedSNARK arity) × NovaROSpec.QueryCache) :
          ProbComp (Option α) :=
        match p.1 with
        | some prf => some <$> (simulateQ roImpl (adv₂ prf st)).run' p.2
        | none => pure none
      let contAdv (p : CompressedSNARK arity × NovaROSpec.QueryCache) : ProbComp (Option α) :=
        some <$> (simulateQ roImpl (adv₂ p.1 st)).run' p.2
      let sampRandPrim :=
        RandomRelaxedSeed.uniform VestaFp pp.shapePrimary.numAux pp.shapePrimary.numPub
      let sampRandSec :=
        RandomRelaxedSeed.uniform PallasFp pp.shapeSecondary.numAux pp.shapeSecondary.numPub
      let sampIpaPrim := IPARandomness.uniform VestaFp pp.shapePrimary.numRoundsK
      let sampIpaSec := IPARandomness.uniform PallasFp pp.shapeSecondary.numRoundsK
      let simWithCommT (commT : BellaNova.Vesta.Affine) : ProbComp (Option α) := do
        let inp2 := Vesta.toCycleNIFSInput pp.digest.primary recSnark.rU2 recSnark.l_u2 commT
        let (rFull2, cacheAfterNifs) ←
          match cache₁ (.inr (.inr inp2)) with
          | some v => pure (v, cache₁)
          | none => do
              let v ← $ᵗ VestaFp
              pure (v, cache₁.cacheQuery (.inr (.inr inp2)) v)
        let r2 := PallasFp.ofNat (rFull2.toNat % 2 ^ nifsChallBits)
        let rU2' := recSnark.rU2.fold recSnark.l_u2 commT r2
        let trBase := romInitCompressedTranscript pp.digest recSnark.i recSnark.z0 recSnark.zi
          recSnark.rU1 recSnark.rU2 recSnark.l_u2 ⟨commT⟩ recSnark.ri1 recSnark.ri2
        let trPrim := trBase.absorbU64 "curve_branch" 0
        let trSec := trBase.absorbU64 "curve_branch" 1
        let chP ← sampleBranchChallenges VestaFp pp.shapePrimary.numRoundsX
          pp.shapePrimary.numRoundsY pp.shapePrimary.numRoundsK
        let pRes ← simCompressionBranchInteractive Pallas.relaxedNIFSOps Pallas.IPA.ops
          BellaNova.Pallas.commitBlindedAffine (·.h) BellaNova.Pallas.commitChecked
          pp.shapePrimary pp.ckPrimary uPallas recSnark.rU1 chP.rho.val chP.outer.tauV.toArray
          chP.outer.rXV.toArray chP.outer.inner.rIn chP.outer.inner.rYV.toArray
          chP.outer.inner.rest.beta chP.outer.inner.rest.rUV.toArray
          chP.outer.inner.rest.alpha chP.outer.inner.rest.ipa.wIpa.val
          (chP.outer.inner.rest.ipa.usV.toArray.map Units.val) chP.outer.inner.rest.ipa.cIpa
        let chS ← sampleBranchChallenges PallasFp pp.shapeSecondary.numRoundsX
          pp.shapeSecondary.numRoundsY pp.shapeSecondary.numRoundsK
        let sRes ← simCompressionBranchInteractive Vesta.relaxedNIFSOps Vesta.IPA.ops
          BellaNova.Vesta.commitBlindedAffine (·.h) BellaNova.Vesta.commitChecked
          pp.shapeSecondary pp.ckSecondary uVesta rU2' chS.rho.val chS.outer.tauV.toArray
          chS.outer.rXV.toArray chS.outer.inner.rIn chS.outer.inner.rYV.toArray
          chS.outer.inner.rest.beta chS.outer.inner.rest.rUV.toArray
          chS.outer.inner.rest.alpha chS.outer.inner.rest.ipa.wIpa.val
          (chS.outer.inner.rest.ipa.usV.toArray.map Units.val) chS.outer.inner.rest.ipa.cIpa
        let (_, progCache) ← (liftSha256CacheProg do
          programCompressionBranchTranscript Pallas.relaxedNIFSOps Pallas.IPA.ops
            vestaROTranscriptOps Pasta.qLimbs VestaFp.toLimbs4 uPallas pp.shapePrimary trPrim
            recSnark.rU1 pRes.1 pRes.2 chP.rho.val chP.outer.tauV.toArray chP.outer.rXV.toArray
            chP.outer.inner.rIn chP.outer.inner.rYV.toArray chP.outer.inner.rest.beta
            chP.outer.inner.rest.rUV.toArray chP.outer.inner.rest.alpha
            chP.outer.inner.rest.ipa.wIpa.val (chP.outer.inner.rest.ipa.usV.toArray.map Units.val)
            chP.outer.inner.rest.ipa.cIpa
          programCompressionBranchTranscript Vesta.relaxedNIFSOps Vesta.IPA.ops
            pallasROTranscriptOps Pasta.pLimbs PallasFp.toLimbs4 uVesta pp.shapeSecondary trSec rU2'
            sRes.1 sRes.2 chS.rho.val chS.outer.tauV.toArray chS.outer.rXV.toArray
            chS.outer.inner.rIn chS.outer.inner.rYV.toArray chS.outer.inner.rest.beta
            chS.outer.inner.rest.rUV.toArray chS.outer.inner.rest.alpha
            chS.outer.inner.rest.ipa.wIpa.val (chS.outer.inner.rest.ipa.usV.toArray.map Units.val)
            chS.outer.inner.rest.ipa.cIpa).run cacheAfterNifs
        let prf : CompressedSNARK arity := {
          rU1 := recSnark.rU1, rU2 := recSnark.rU2, l_u2 := recSnark.l_u2, nifsU2 := ⟨commT⟩,
          zkFoldPrimary := pRes.1, zkFoldSecondary := sRes.1,
          snarkPrimary := pRes.2, snarkSecondary := sRes.2,
          zi := recSnark.zi, ri1 := recSnark.ri1, ri2 := recSnark.ri2 }
        contAdv (prf, progCache)
      have hSimEq :
          (do
            let (prf, progCache) ← simCompressedLayerA pp recSnark.i recSnark.z0 recSnark.zi
              recSnark.rU1 recSnark.rU2 recSnark.l_u2 recSnark.ri1 recSnark.ri2 cache₁
            contAdv (prf, progCache)) =
          (($ᵗ PallasFp) >>= fun r =>
            simWithCommT (BellaNova.Vesta.commitBlindedAffine pp.ckSecondary #[] r)) :=
        (simCompressedLayerA_bind_eq pp hUP hUV recSnark.i recSnark.z0 recSnark.zi
          recSnark.rU1 recSnark.rU2 recSnark.l_u2 recSnark.ri1 recSnark.ri2 cache₁ contAdv).symm
      have hHide :
          (($ᵗ PallasFp) >>= fun r =>
            simWithCommT (BellaNova.Vesta.commitBlindedAffine pp.ckSecondary T r)) =ᵈ
          (($ᵗ PallasFp) >>= fun r =>
            simWithCommT (BellaNova.Vesta.commitBlindedAffine pp.ckSecondary #[] r)) := by
        have hh := (vesta_commT_hiding hGen hPed2 T hT_sz hConsLe2).bind_left simWithCommT
        simpa only [map_eq_bind_pure_comp, bind_assoc, pure_bind, Function.comp_apply] using hh
      dsimp only [contAdv] at hSimEq
      rw [hSimEq, discreteETVDist_eq_of_evalDistEq_right hHide]
      let nextNifs (commT : BellaNova.Vesta.Affine) : ProbComp (VestaFp × NovaROSpec.QueryCache) :=
        let inp2 := Vesta.toCycleNIFSInput pp.digest.primary recSnark.rU2 recSnark.l_u2 commT
        match cache₁ (.inr (.inr inp2)) with
        | some v => pure (v, cache₁)
        | none => do
            let v ← $ᵗ VestaFp
            pure (v, cache₁.cacheQuery (.inr (.inr inp2)) v)
      let realWithR (rTnifsU2 : PallasFp) : ProbComp (Option α) := do
        let commT := BellaNova.Vesta.commitBlindedAffine pp.ckSecondary T rTnifsU2
        let (rFull2, cacheAfterNifs) ← nextNifs commT
        let randPrim ← sampRandPrim
        let randSec ← sampRandSec
        let ipaPrim ← sampIpaPrim
        let ipaSec ← sampIpaSec
        let r2 := PallasFp.ofNat (rFull2.toNat % 2 ^ nifsChallBits)
        let rU2' := recSnark.rU2.fold recSnark.l_u2 commT r2
        let rW2' := recSnark.rW2.fold recSnark.l_w2 T rTnifsU2 r2
        let trBase := romInitCompressedTranscript pp.digest recSnark.i recSnark.z0 recSnark.zi
          recSnark.rU1 recSnark.rU2 recSnark.l_u2 ⟨commT⟩ recSnark.ri1 recSnark.ri2
        let trPrim := trBase.absorbU64 "curve_branch" 0
        let trSec := trBase.absorbU64 "curve_branch" 1
        let mkPrf := fun (p : RelaxedNIFSProof Pallas.RelaxedR1CSInstance BellaNova.Pallas.Affine ×
              RelaxedR1CSSNARK BellaNova.Pallas.Affine VestaFp)
            (s : RelaxedNIFSProof Vesta.RelaxedR1CSInstance BellaNova.Vesta.Affine ×
              RelaxedR1CSSNARK BellaNova.Vesta.Affine PallasFp) =>
          ({ rU1 := recSnark.rU1, rU2 := recSnark.rU2, l_u2 := recSnark.l_u2, nifsU2 := ⟨commT⟩,
             zkFoldPrimary := p.1, zkFoldSecondary := s.1,
             snarkPrimary := p.2, snarkSecondary := s.2,
             zi := recSnark.zi, ri1 := recSnark.ri1, ri2 := recSnark.ri2 } : CompressedSNARK arity)
        let realBranches := layerARealBranches pp.shapePrimary pp.ckPrimary pp.shapeSecondary
          pp.ckSecondary trPrim trSec recSnark.rU1 recSnark.rW1 rU2' rW2'
          randPrim randSec ipaPrim ipaSec mkPrf
        let res ← liftSha256CacheProg (simulateQ Sha256ROSpec.randomOracle realBranches).run
          cacheAfterNifs
        contRes res
      have hRealEq :
          (do
            let rand ← CompressRandomness.uniform pp.shapePrimary pp.shapeSecondary
            (simulateQ roImpl do
              let prfRes ← liftM (romProveCompressedSNARKFull pp recSnark rand)
              match prfRes with
              | .ok prf => some <$> adv₂ prf st
              | .error _ => pure none).run' cache₁) =ᵈ
          (($ᵗ PallasFp) >>= realWithR) := by
        unfold CompressRandomness.uniform
        simp only [bind_assoc, pure_bind]
        refine EvalDistEq.bind_right ($ᵗ PallasFp) fun rTnifsU2 => ?_
        let commT := BellaNova.Vesta.commitBlindedAffine pp.ckSecondary T rTnifsU2
        let inp2 := Vesta.toCycleNIFSInput pp.digest.primary recSnark.rU2 recSnark.l_u2 commT
        have hCT := (hFoldAll rTnifsU2 0).1
        let tailBody (rFull2 : VestaFp) (cacheAfterNifs : NovaROSpec.QueryCache)
            (randPrim : RandomRelaxedSeed VestaFp) (randSec : RandomRelaxedSeed PallasFp)
            (ipaPrim : IPARandomness VestaFp) (ipaSec : IPARandomness PallasFp) :
            ProbComp (Option α) := do
          let r2 := PallasFp.ofNat (rFull2.toNat % 2 ^ nifsChallBits)
          let rU2' := recSnark.rU2.fold recSnark.l_u2 commT r2
          let rW2' := recSnark.rW2.fold recSnark.l_w2 T rTnifsU2 r2
          let trBase := romInitCompressedTranscript pp.digest recSnark.i recSnark.z0 recSnark.zi
            recSnark.rU1 recSnark.rU2 recSnark.l_u2 ⟨commT⟩ recSnark.ri1 recSnark.ri2
          let trPrim := trBase.absorbU64 "curve_branch" 0
          let trSec := trBase.absorbU64 "curve_branch" 1
          let mkPrf := fun (p : RelaxedNIFSProof Pallas.RelaxedR1CSInstance BellaNova.Pallas.Affine ×
                RelaxedR1CSSNARK BellaNova.Pallas.Affine VestaFp)
              (s : RelaxedNIFSProof Vesta.RelaxedR1CSInstance BellaNova.Vesta.Affine ×
                RelaxedR1CSSNARK BellaNova.Vesta.Affine PallasFp) =>
            ({ rU1 := recSnark.rU1, rU2 := recSnark.rU2, l_u2 := recSnark.l_u2, nifsU2 := ⟨commT⟩,
               zkFoldPrimary := p.1, zkFoldSecondary := s.1,
               snarkPrimary := p.2, snarkSecondary := s.2,
               zi := recSnark.zi, ri1 := recSnark.ri1, ri2 := recSnark.ri2 } : CompressedSNARK arity)
          let realBranches := layerARealBranches pp.shapePrimary pp.ckPrimary pp.shapeSecondary
            pp.ckSecondary trPrim trSec recSnark.rU1 recSnark.rW1 rU2' rW2'
            randPrim randSec ipaPrim ipaSec mkPrf
          let res ← liftSha256CacheProg (simulateQ Sha256ROSpec.randomOracle realBranches).run
            cacheAfterNifs
          contRes res
        have hStepEq : ∀ randPrim randSec ipaPrim ipaSec,
            (simulateQ roImpl do
              let prfRes ← liftM (romProveCompressedSNARKFull pp recSnark
                { rTnifsU2, randPrim, randSec, ipaPrim, ipaSec })
              match prfRes with
              | .ok prf => some <$> adv₂ prf st
              | .error _ => pure none).run' cache₁ =ᵈ
            (do
              let (rFull2, cacheAfterNifs) ← nextNifs commT
              tailBody rFull2 cacheAfterNifs randPrim randSec ipaPrim ipaSec) := by
          intro randPrim randSec ipaPrim ipaSec
          have hUnf :
              (simulateQ roImpl do
                let prfRes ← liftM (romProveCompressedSNARKFull pp recSnark
                  { rTnifsU2, randPrim, randSec, ipaPrim, ipaSec })
                match prfRes with
                | .ok prf => some <$> adv₂ prf st
                | .error _ => pure none).run' cache₁ =
              ((simulateQ NovaROSpec.randomOracle (romProveCompressedSNARKFull pp recSnark
                { rTnifsU2, randPrim, randSec, ipaPrim, ipaSec })).run cache₁) >>=
                  fun p => contRes (p.1.toOption, p.2) := by
            rw [StateT.run'_eq, simulateQ_bind, StateT.run_bind, map_bind]
            rw [← OracleComp.liftComp_eq_liftM, QueryImpl.simulateQ_add_liftComp_right]
            congr 1
            funext ⟨prfRes, cEnd⟩
            rcases prfRes with _ | prf
            · simp only [Except.toOption, simulateQ_pure, StateT.run_pure, map_pure]
              rfl
            · simp only [Except.toOption, simulateQ_map, StateT.run_map, Functor.map_map]
              dsimp only [contRes]
              rw [StateT.run'_eq, Functor.map_map]
          rw [hUnf]
          have hSimProve :
              ((simulateQ NovaROSpec.randomOracle (romProveCompressedSNARKFull pp recSnark
                { rTnifsU2, randPrim, randSec, ipaPrim, ipaSec })).run cache₁ >>=
                  fun p => contRes (p.1.toOption, p.2)) =
              ((simulateQ NovaROSpec.randomOracle
                (liftM (VestaNIFSROSpec.query inp2 :
                  OracleComp (PallasNIFSROSpec + VestaNIFSROSpec) VestaFp) :
                  OracleComp NovaROSpec VestaFp)).run cache₁ >>= fun (rFull2, cacheAfterNifs) =>
                tailBody rFull2 cacheAfterNifs randPrim randSec ipaPrim ipaSec) := by
            unfold romProveCompressedSNARKFull
            simp only [hGen.isValidForCompression, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
              hValOk, hwf2, show ¬ pp.shapeSecondary.minGenerators > pp.ckSecondary.gens.size by omega,
              hW2, hE2, hLW2, hX2, hLX2, hPub2Eq2, bne_self_eq_false, Bool.or_false,
              decide_false, hCT]
            rw [simulateQ_bind, StateT.run_bind, bind_assoc]
            congr 1
            funext ⟨rFull2, cacheAfterNifs⟩
            dsimp only
            set r2 := PallasFp.ofNat (rFull2.toNat % 2 ^ nifsChallBits)
            have hFold := hFoldAll rTnifsU2 r2
            rw [hFold.2.1, hFold.2.2.1]
            dsimp only
            rw [simulateQ_nova_liftSha256]
            have hToOptBind (pb : OracleComp Sha256ROSpec (Except String (CompressedSNARK arity))) :
                ((liftSha256CacheProg (simulateQ Sha256ROSpec.randomOracle pb).run cacheAfterNifs) >>=
                  fun x => contRes (x.1.toOption, x.2)) =
                ((liftSha256CacheProg (simulateQ Sha256ROSpec.randomOracle
                  (Except.toOption <$> pb)).run cacheAfterNifs) >>= contRes) := by
              rw [simulateQ_map]
              rw [show (Except.toOption <$> simulateQ Sha256ROSpec.randomOracle pb).run =
                  Except.toOption <$> simulateQ Sha256ROSpec.randomOracle pb from rfl,
                liftSha256CacheProg_map, bind_map_left]
              rfl
            rw [hToOptBind]
            exact congrArg (fun x => (liftSha256CacheProg (simulateQ Sha256ROSpec.randomOracle x).run
                cacheAfterNifs) >>= contRes)
              (realBranches_toOption_eq pp.shapePrimary pp.ckPrimary pp.shapeSecondary pp.ckSecondary
                ((romInitCompressedTranscript pp.digest recSnark.i recSnark.z0 recSnark.zi
                  recSnark.rU1 recSnark.rU2 recSnark.l_u2 ⟨commT⟩ recSnark.ri1
                  recSnark.ri2).absorbU64 "curve_branch" 0)
                ((romInitCompressedTranscript pp.digest recSnark.i recSnark.z0 recSnark.zi
                  recSnark.rU1 recSnark.rU2 recSnark.l_u2 ⟨commT⟩ recSnark.ri1
                  recSnark.ri2).absorbU64 "curve_branch" 1)
                recSnark.rU1 recSnark.rW1
                (recSnark.rU2.fold recSnark.l_u2 commT r2)
                (recSnark.rW2.fold recSnark.l_w2 T rTnifsU2 r2)
                randPrim randSec ipaPrim ipaSec
                "romProveCompressedSNARKFull: Pallas sampleRandom failed"
                "romProveCompressedSNARKFull: Pallas RelaxedNIFS failed"
                "romProveCompressedSNARKFull: Pallas Spartan failed"
                "romProveCompressedSNARKFull: Vesta sampleRandom failed"
                "romProveCompressedSNARKFull: Vesta RelaxedNIFS failed"
                "romProveCompressedSNARKFull: Vesta Spartan failed"
                fun p s => {
                  rU1 := recSnark.rU1, rU2 := recSnark.rU2, l_u2 := recSnark.l_u2,
                  nifsU2 := ⟨commT⟩, zkFoldPrimary := p.1, zkFoldSecondary := s.1,
                  snarkPrimary := p.2, snarkSecondary := s.2, zi := recSnark.zi,
                  ri1 := recSnark.ri1, ri2 := recSnark.ri2 })
          rw [hSimProve]
          exact EvalDistEq.bind_left (simulateQ_nova_vestaNIFS inp2 cache₁) _
        have hComb :
            (do
              let randPrim ← sampRandPrim
              let randSec ← sampRandSec
              let ipaPrim ← sampIpaPrim
              let ipaSec ← sampIpaSec
              (simulateQ roImpl do
                let prfRes ← liftM (romProveCompressedSNARKFull pp recSnark
                  { rTnifsU2, randPrim, randSec, ipaPrim, ipaSec })
                match prfRes with
                | .ok prf => some <$> adv₂ prf st
                | .error _ => pure none).run' cache₁) =ᵈ
            (do
              let randPrim ← sampRandPrim
              let randSec ← sampRandSec
              let ipaPrim ← sampIpaPrim
              let ipaSec ← sampIpaSec
              let (rFull2, cacheAfterNifs) ← nextNifs commT
              tailBody rFull2 cacheAfterNifs randPrim randSec ipaPrim ipaSec) :=
          EvalDistEq.bind_right sampRandPrim fun rp =>
            EvalDistEq.bind_right sampRandSec fun rs =>
            EvalDistEq.bind_right sampIpaPrim fun ip =>
            EvalDistEq.bind_right sampIpaSec fun is => hStepEq rp rs ip is
        refine hComb.trans ?_
        have hs4 :
            (do
              let randPrim ← sampRandPrim
              let randSec ← sampRandSec
              let ipaPrim ← sampIpaPrim
              let ipaSec ← sampIpaSec
              let (rFull2, cacheAfterNifs) ← nextNifs commT
              tailBody rFull2 cacheAfterNifs randPrim randSec ipaPrim ipaSec) =ᵈ
            (do
              let randPrim ← sampRandPrim
              let randSec ← sampRandSec
              let ipaPrim ← sampIpaPrim
              let (rFull2, cacheAfterNifs) ← nextNifs commT
              let ipaSec ← sampIpaSec
              tailBody rFull2 cacheAfterNifs randPrim randSec ipaPrim ipaSec) :=
          EvalDistEq.bind_right sampRandPrim fun rp =>
            EvalDistEq.bind_right sampRandSec fun rs =>
            EvalDistEq.bind_right sampIpaPrim fun ip =>
            EvalDistEq.bind_bind_swap sampIpaSec (nextNifs commT) fun is rc =>
              tailBody rc.1 rc.2 rp rs ip is
        have hs3 :
            (do
              let randPrim ← sampRandPrim
              let randSec ← sampRandSec
              let ipaPrim ← sampIpaPrim
              let (rFull2, cacheAfterNifs) ← nextNifs commT
              let ipaSec ← sampIpaSec
              tailBody rFull2 cacheAfterNifs randPrim randSec ipaPrim ipaSec) =ᵈ
            (do
              let randPrim ← sampRandPrim
              let randSec ← sampRandSec
              let (rFull2, cacheAfterNifs) ← nextNifs commT
              let ipaPrim ← sampIpaPrim
              let ipaSec ← sampIpaSec
              tailBody rFull2 cacheAfterNifs randPrim randSec ipaPrim ipaSec) :=
          EvalDistEq.bind_right sampRandPrim fun rp =>
            EvalDistEq.bind_right sampRandSec fun rs =>
            EvalDistEq.bind_bind_swap sampIpaPrim (nextNifs commT) fun ip rc =>
              sampIpaSec >>= fun is => tailBody rc.1 rc.2 rp rs ip is
        have hs2 :
            (do
              let randPrim ← sampRandPrim
              let randSec ← sampRandSec
              let (rFull2, cacheAfterNifs) ← nextNifs commT
              let ipaPrim ← sampIpaPrim
              let ipaSec ← sampIpaSec
              tailBody rFull2 cacheAfterNifs randPrim randSec ipaPrim ipaSec) =ᵈ
            (do
              let randPrim ← sampRandPrim
              let (rFull2, cacheAfterNifs) ← nextNifs commT
              let randSec ← sampRandSec
              let ipaPrim ← sampIpaPrim
              let ipaSec ← sampIpaSec
              tailBody rFull2 cacheAfterNifs randPrim randSec ipaPrim ipaSec) :=
          EvalDistEq.bind_right sampRandPrim fun rp =>
            EvalDistEq.bind_bind_swap sampRandSec (nextNifs commT) fun rs rc =>
              sampIpaPrim >>= fun ip => sampIpaSec >>= fun is => tailBody rc.1 rc.2 rp rs ip is
        have hs1 :
            (do
              let randPrim ← sampRandPrim
              let (rFull2, cacheAfterNifs) ← nextNifs commT
              let randSec ← sampRandSec
              let ipaPrim ← sampIpaPrim
              let ipaSec ← sampIpaSec
              tailBody rFull2 cacheAfterNifs randPrim randSec ipaPrim ipaSec) =ᵈ
            (do
              let (rFull2, cacheAfterNifs) ← nextNifs commT
              let randPrim ← sampRandPrim
              let randSec ← sampRandSec
              let ipaPrim ← sampIpaPrim
              let ipaSec ← sampIpaSec
              tailBody rFull2 cacheAfterNifs randPrim randSec ipaPrim ipaSec) :=
          EvalDistEq.bind_bind_swap sampRandPrim (nextNifs commT) fun rp rc =>
            sampRandSec >>= fun rs => sampIpaPrim >>= fun ip => sampIpaSec >>= fun is =>
              tailBody rc.1 rc.2 rp rs ip is
        exact hs4.trans (hs3.trans (hs2.trans hs1))
      rw [discreteETVDist_comm, discreteETVDist_eq_of_evalDistEq_right hRealEq.symm, discreteETVDist_comm]
      let trBase (r : PallasFp) := romInitCompressedTranscript pp.digest recSnark.i recSnark.z0
        recSnark.zi recSnark.rU1 recSnark.rU2 recSnark.l_u2
        ⟨BellaNova.Vesta.commitBlindedAffine pp.ckSecondary T r⟩ recSnark.ri1 recSnark.ri2
      let badR : Set PallasFp := {r | ∃ q : ByteArray, shaCache₁ q ≠ none ∧
        q.size ≥ (trBase r).buf.size ∧ q.extract 0 (trBase r).buf.size = (trBase r).buf}
      let branchBound :=
        collisionSum Q₁ 0 (branchRatchets pp.shapePrimary + branchRatchets pp.shapeSecondary) +
          ((compressedSNARKTranscriptSqueezes pp : Nat) : ℝ≥0∞) * squeezeTailBound
      have hbadLe := evalDist_badCommitR_le pp hGen hPed2 recSnark.i recSnark.z0 recSnark.zi
        recSnark.rU1 recSnark.rU2 recSnark.l_u2 recSnark.ri1 recSnark.ri2 T (hT_sz ▸ hConsLe2)
        shaCache₁ hQ1_sha
      have hOuter :
          discreteETVDist (($ᵗ PallasFp) >>= realWithR)
            (($ᵗ PallasFp) >>= fun r =>
              simWithCommT (BellaNova.Vesta.commitBlindedAffine pp.ckSecondary T r)) ≤
          (let : MeasurableSpace PallasFp := ⊤; 𝒟[$ᵗ PallasFp] badR) + branchBound := by
        refine discreteETVDist_bind_bind_le_of_bad ($ᵗ PallasFp) realWithR
          (fun r => simWithCommT (BellaNova.Vesta.commitBlindedAffine pp.ckSecondary T r))
          badR branchBound ?_
        intro rTnifsU2 _ hnotBad
        let commT := BellaNova.Vesta.commitBlindedAffine pp.ckSecondary T rTnifsU2
        let inp2 := Vesta.toCycleNIFSInput pp.digest.primary recSnark.rU2 recSnark.l_u2 commT
        let trB := trBase rTnifsU2
        let trPrim := trB.absorbU64 "curve_branch" 0
        let trSec := trB.absorbU64 "curve_branch" 1
        let mkPrf := fun (p : RelaxedNIFSProof Pallas.RelaxedR1CSInstance BellaNova.Pallas.Affine ×
              RelaxedR1CSSNARK BellaNova.Pallas.Affine VestaFp)
            (s : RelaxedNIFSProof Vesta.RelaxedR1CSInstance BellaNova.Vesta.Affine ×
              RelaxedR1CSSNARK BellaNova.Vesta.Affine PallasFp) =>
          ({ rU1 := recSnark.rU1, rU2 := recSnark.rU2, l_u2 := recSnark.l_u2, nifsU2 := ⟨commT⟩,
             zkFoldPrimary := p.1, zkFoldSecondary := s.1,
             snarkPrimary := p.2, snarkSecondary := s.2,
             zi := recSnark.zi, ri1 := recSnark.ri1, ri2 := recSnark.ri2 } : CompressedSNARK arity)
        have hBase0 := romInitCompressedTranscript_buf_byte0 pp.digest recSnark.i recSnark.z0
          recSnark.zi recSnark.rU1 recSnark.rU2 recSnark.l_u2 ⟨commT⟩ recSnark.ri1 recSnark.ri2
        have hSimFactor :
            simWithCommT commT =
              (nextNifs commT >>= fun (rFull2, cacheAfterNifs) => do
                let r2 := PallasFp.ofNat (rFull2.toNat % 2 ^ nifsChallBits)
                let rU2' := recSnark.rU2.fold recSnark.l_u2 commT r2
                let chP ← sampleBranchChallenges VestaFp pp.shapePrimary.numRoundsX
                  pp.shapePrimary.numRoundsY pp.shapePrimary.numRoundsK
                let pRes ← simCompressionBranchInteractive Pallas.relaxedNIFSOps Pallas.IPA.ops
                  BellaNova.Pallas.commitBlindedAffine (·.h) BellaNova.Pallas.commitChecked
                  pp.shapePrimary pp.ckPrimary uPallas recSnark.rU1 chP.rho.val chP.outer.tauV.toArray
                  chP.outer.rXV.toArray chP.outer.inner.rIn chP.outer.inner.rYV.toArray
                  chP.outer.inner.rest.beta chP.outer.inner.rest.rUV.toArray
                  chP.outer.inner.rest.alpha chP.outer.inner.rest.ipa.wIpa.val
                  (chP.outer.inner.rest.ipa.usV.toArray.map Units.val) chP.outer.inner.rest.ipa.cIpa
                let chS ← sampleBranchChallenges PallasFp pp.shapeSecondary.numRoundsX
                  pp.shapeSecondary.numRoundsY pp.shapeSecondary.numRoundsK
                let sRes ← simCompressionBranchInteractive Vesta.relaxedNIFSOps Vesta.IPA.ops
                  BellaNova.Vesta.commitBlindedAffine (·.h) BellaNova.Vesta.commitChecked
                  pp.shapeSecondary pp.ckSecondary uVesta rU2' chS.rho.val chS.outer.tauV.toArray
                  chS.outer.rXV.toArray chS.outer.inner.rIn chS.outer.inner.rYV.toArray
                  chS.outer.inner.rest.beta chS.outer.inner.rest.rUV.toArray
                  chS.outer.inner.rest.alpha chS.outer.inner.rest.ipa.wIpa.val
                  (chS.outer.inner.rest.ipa.usV.toArray.map Units.val) chS.outer.inner.rest.ipa.cIpa
                let (_, progCache) ← (liftSha256CacheProg do
                  programCompressionBranchTranscript Pallas.relaxedNIFSOps Pallas.IPA.ops
                    vestaROTranscriptOps Pasta.qLimbs VestaFp.toLimbs4 uPallas pp.shapePrimary
                    trPrim recSnark.rU1 pRes.1 pRes.2 chP.rho.val chP.outer.tauV.toArray
                    chP.outer.rXV.toArray chP.outer.inner.rIn chP.outer.inner.rYV.toArray
                    chP.outer.inner.rest.beta chP.outer.inner.rest.rUV.toArray
                    chP.outer.inner.rest.alpha chP.outer.inner.rest.ipa.wIpa.val
                    (chP.outer.inner.rest.ipa.usV.toArray.map Units.val)
                    chP.outer.inner.rest.ipa.cIpa
                  programCompressionBranchTranscript Vesta.relaxedNIFSOps Vesta.IPA.ops
                    pallasROTranscriptOps Pasta.pLimbs PallasFp.toLimbs4 uVesta pp.shapeSecondary
                    trSec rU2' sRes.1 sRes.2 chS.rho.val chS.outer.tauV.toArray
                    chS.outer.rXV.toArray chS.outer.inner.rIn chS.outer.inner.rYV.toArray
                    chS.outer.inner.rest.beta chS.outer.inner.rest.rUV.toArray
                    chS.outer.inner.rest.alpha chS.outer.inner.rest.ipa.wIpa.val
                    (chS.outer.inner.rest.ipa.usV.toArray.map Units.val)
                    chS.outer.inner.rest.ipa.cIpa).run cacheAfterNifs
                contAdv (mkPrf pRes sRes, progCache)) := by
          dsimp only [simWithCommT, nextNifs]
          rcases cache₁ (.inr (.inr inp2)) with _ | v <;>
            simp only [bind_assoc, pure_bind] <;> rfl
        rw [hSimFactor]
        refine (discreteETVDist_bind_bind_le_lintegral (nextNifs commT) _ _
          (fun _ => branchBound) ?_).trans ?_
        · rintro ⟨rFull2, cacheAfterNifs⟩ hmemNifs
          have hShaEq := nextVestaNIFS_support_sha_eq cache₁ inp2 hmemNifs
          let shaSlice : Sha256ROSpec.QueryCache := ⟨fun q => cacheAfterNifs.toFn (.inl q)⟩
          have hBaseAfter : {q : ByteArray | shaSlice.toFn q ≠ none}.encard ≤ (Q₁ : ℕ∞) := by
            have hset : {q : ByteArray | shaSlice.toFn q ≠ none} =
                {q : ByteArray | shaCache₁ q ≠ none} := by
              ext q; exact iff_of_eq (congrArg (· ≠ none) (hShaEq q))
            rw [hset]
            exact hQ1_sha
          have hSafeAfter : ∀ q : ByteArray, q.size ≥ trB.buf.size →
              q.extract 0 trB.buf.size = trB.buf → shaSlice.toFn q = none := by
            intro q hqsz hqext
            rw [hShaEq q]
            by_contra hne
            exact hnotBad ⟨q, hne, hqsz, hqext⟩
          let r2 := PallasFp.ofNat (rFull2.toNat % 2 ^ nifsChallBits)
          let rU2' := recSnark.rU2.fold recSnark.l_u2 commT r2
          let rW2' := recSnark.rW2.fold recSnark.l_w2 T rTnifsU2 r2
          have hFoldSat := (hFoldAll rTnifsU2 r2).2.2.2
          have hsat2' := (CommitmentModel.isSatRelaxed_iff_satRelaxedAt hPed2 ..).mp hFoldSat
          have hW2' : rW2'.W.size = pp.shapeSecondary.numAux := hsat2'.2.2.2.1
          have hE2' : rW2'.E.size = pp.shapeSecondary.numCons := hsat2'.2.2.2.2.1
          have hX2' : rU2'.x.size = pp.shapeSecondary.numPub :=
            ((Vesta.isSatRelaxed_eq_true_iff hPed2 ..).mp hFoldSat).2.1.2.2.2.1
          have hHVZK := simBranches_perfectHVZK hGen hUP hUV hCompV hValidV hPed1 hPed2
            trPrim trSec recSnark.rU1 recSnark.rW1 hsat1 hX1 rU2' rW2' hsat2' hX2'
            cacheAfterNifs mkPrf contAdv
          rw [discreteETVDist_eq_of_evalDistEq_right hHVZK]
          let midInner
              (randPrim : RandomRelaxedSeed VestaFp) (randSec : RandomRelaxedSeed PallasFp)
              (ipaPrim : IPARandomness VestaFp) (ipaSec : IPARandomness PallasFp) :
              ProbComp (Option α) := do
            let chP ← sampleBranchChallenges VestaFp pp.shapePrimary.numRoundsX
              pp.shapePrimary.numRoundsY pp.shapePrimary.numRoundsK
            let pRes := realCompressionBranchInteractive Pallas.relaxedNIFSOps Pallas.IPA.ops
              BellaNova.Pallas.commitBlindedAffine (·.gens) (·.h) pp.shapePrimary pp.ckPrimary
              uPallas recSnark.rU1 recSnark.rW1 randPrim ipaPrim chP.rho.val chP.outer.tauV.toArray
              chP.outer.rXV.toArray chP.outer.inner.rIn chP.outer.inner.rYV.toArray
              chP.outer.inner.rest.beta chP.outer.inner.rest.rUV.toArray
              chP.outer.inner.rest.alpha chP.outer.inner.rest.ipa.wIpa.val
              (chP.outer.inner.rest.ipa.usV.toArray.map Units.val) chP.outer.inner.rest.ipa.cIpa
            let ((), cache1) ← (programCompressionBranchTranscript Pallas.relaxedNIFSOps
              Pallas.IPA.ops vestaROTranscriptOps Pasta.qLimbs VestaFp.toLimbs4 uPallas
              pp.shapePrimary trPrim recSnark.rU1 pRes.1 pRes.2 chP.rho.val
              chP.outer.tauV.toArray chP.outer.rXV.toArray chP.outer.inner.rIn
              chP.outer.inner.rYV.toArray chP.outer.inner.rest.beta
              chP.outer.inner.rest.rUV.toArray chP.outer.inner.rest.alpha
              chP.outer.inner.rest.ipa.wIpa.val (chP.outer.inner.rest.ipa.usV.toArray.map Units.val)
              chP.outer.inner.rest.ipa.cIpa).run shaSlice
            let chS ← sampleBranchChallenges PallasFp pp.shapeSecondary.numRoundsX
              pp.shapeSecondary.numRoundsY pp.shapeSecondary.numRoundsK
            let sRes := realCompressionBranchInteractive Vesta.relaxedNIFSOps Vesta.IPA.ops
              BellaNova.Vesta.commitBlindedAffine (·.gens) (·.h) pp.shapeSecondary pp.ckSecondary
              uVesta rU2' rW2' randSec ipaSec chS.rho.val chS.outer.tauV.toArray
              chS.outer.rXV.toArray chS.outer.inner.rIn chS.outer.inner.rYV.toArray
              chS.outer.inner.rest.beta chS.outer.inner.rest.rUV.toArray
              chS.outer.inner.rest.alpha chS.outer.inner.rest.ipa.wIpa.val
              (chS.outer.inner.rest.ipa.usV.toArray.map Units.val) chS.outer.inner.rest.ipa.cIpa
            let ((), cache2) ← (programCompressionBranchTranscript Vesta.relaxedNIFSOps
              Vesta.IPA.ops pallasROTranscriptOps Pasta.pLimbs PallasFp.toLimbs4 uVesta
              pp.shapeSecondary trSec rU2' sRes.1 sRes.2 chS.rho.val chS.outer.tauV.toArray
              chS.outer.rXV.toArray chS.outer.inner.rIn chS.outer.inner.rYV.toArray
              chS.outer.inner.rest.beta chS.outer.inner.rest.rUV.toArray
              chS.outer.inner.rest.alpha chS.outer.inner.rest.ipa.wIpa.val
              (chS.outer.inner.rest.ipa.usV.toArray.map Units.val) chS.outer.inner.rest.ipa.cIpa).run
                cache1
            let fullCache : NovaROSpec.QueryCache :=
              ⟨fun | .inl q => cache2.toFn q | .inr q => cacheAfterNifs.toFn (.inr q)⟩
            contAdv (mkPrf pRes sRes, fullCache)
          let liftCache (c : Sha256ROSpec.QueryCache) : NovaROSpec.QueryCache :=
            ⟨fun | .inl q => c.toFn q | .inr q => cacheAfterNifs.toFn (.inr q)⟩
          refine (discreteETVDist_bind_bind_le_lintegral sampRandPrim _ _
            (fun _ => branchBound) ?_).trans ?_
          · intro randPrim hrp
            have ⟨hrW1, hrX1⟩ := mem_support_randomRelaxedSeed_uniform hrp
            refine (discreteETVDist_bind_bind_le_lintegral sampRandSec _ _
              (fun _ => branchBound) ?_).trans ?_
            · intro randSec hrs
              have ⟨hrW2, hrX2⟩ := mem_support_randomRelaxedSeed_uniform hrs
              refine (discreteETVDist_bind_bind_le_lintegral sampIpaPrim _ _
                (fun _ => branchBound) ?_).trans ?_
              · intro ipaPrim _
                refine (discreteETVDist_bind_bind_le_lintegral sampIpaSec _ _
                  (fun _ => branchBound) ?_).trans ?_
                · intro ipaSec _
                  have hbc := branch_pair_cps hGen hUP hUV hCompV hValidV hPed1 hPed2
                    hpub1 hpub2 trB recSnark.rU1 recSnark.rW1 hW1 hE1 hX1 rU2' rW2' hW2' hE2' hX2'
                    randPrim hrW1 hrX1 randSec hrW2 hrX2 ipaPrim ipaSec shaSlice
                    hBaseAfter hSafeAfter hBase0 mkPrf
                  have hmid :
                      midInner randPrim randSec ipaPrim ipaSec =
                        (layerAProgBranches uPallas uVesta pp.shapePrimary pp.ckPrimary
                          pp.shapeSecondary pp.ckSecondary trPrim trSec recSnark.rU1 recSnark.rW1
                          rU2' rW2' randPrim randSec ipaPrim ipaSec mkPrf shaSlice) >>=
                        fun p => contRes (p.1, liftCache p.2) := by
                    dsimp only [midInner, layerAProgBranches, contRes, liftCache, shaSlice]
                    simp only [bind_assoc, pure_bind]
                    rfl
                  dsimp only [midInner, shaSlice] at hmid
                  rw [hmid]
                  have hrealWrap :
                      (liftSha256CacheProg (simulateQ Sha256ROSpec.randomOracle
                        (layerARealBranches pp.shapePrimary pp.ckPrimary pp.shapeSecondary
                          pp.ckSecondary trPrim trSec recSnark.rU1 recSnark.rW1 rU2' rW2'
                          randPrim randSec ipaPrim ipaSec mkPrf)).run cacheAfterNifs >>=
                        contRes) =
                      ((simulateQ Sha256ROSpec.randomOracle
                        (layerARealBranches pp.shapePrimary pp.ckPrimary pp.shapeSecondary
                          pp.ckSecondary trPrim trSec recSnark.rU1 recSnark.rW1 rU2' rW2'
                          randPrim randSec ipaPrim ipaSec mkPrf)).run shaSlice >>=
                        fun p => contRes (p.1, liftCache p.2)) := by
                    dsimp only [liftSha256CacheProg, StateT.run, liftCache, shaSlice]
                    simp only [bind_assoc, pure_bind]
                  rw [hrealWrap]
                  change discreteETVDist
                      ((simulateQ Sha256ROSpec.randomOracle
                        (layerARealBranches pp.shapePrimary pp.ckPrimary pp.shapeSecondary
                          pp.ckSecondary trPrim trSec recSnark.rU1 recSnark.rW1 rU2' rW2'
                          randPrim randSec ipaPrim ipaSec mkPrf)).run shaSlice >>=
                        fun p => contRes (p.1, liftCache p.2))
                      (layerAProgBranches uPallas uVesta pp.shapePrimary pp.ckPrimary
                        pp.shapeSecondary pp.ckSecondary trPrim trSec recSnark.rU1 recSnark.rW1
                        rU2' rW2' randPrim randSec ipaPrim ipaSec mkPrf shaSlice >>=
                        fun p => contRes (p.1, liftCache p.2)) ≤
                    branchBound
                  have hstep := discreteETVDist_bind_le
                    ((simulateQ Sha256ROSpec.randomOracle
                      (layerARealBranches pp.shapePrimary pp.ckPrimary pp.shapeSecondary
                        pp.ckSecondary trPrim trSec recSnark.rU1 recSnark.rW1 rU2' rW2'
                        randPrim randSec ipaPrim ipaSec mkPrf)).run shaSlice)
                    (layerAProgBranches uPallas uVesta pp.shapePrimary pp.ckPrimary
                      pp.shapeSecondary pp.ckSecondary trPrim trSec recSnark.rU1 recSnark.rW1
                      rU2' rW2' randPrim randSec ipaPrim ipaSec mkPrf shaSlice)
                    (fun p => contRes (p.1, liftCache p.2))
                  dsimp only [trPrim, trSec] at hstep
                  dsimp only [trPrim, trSec]
                  dsimp only at hbc
                  exact hstep.trans hbc
                · let : MeasurableSpace (IPARandomness PallasFp) := ⊤
                  rw [MeasureTheory.lintegral_const, evalDist_apply_univ_eq_one, mul_one]
              · let : MeasurableSpace (IPARandomness VestaFp) := ⊤
                rw [MeasureTheory.lintegral_const, evalDist_apply_univ_eq_one, mul_one]
            · let : MeasurableSpace (RandomRelaxedSeed PallasFp) := ⊤
              rw [MeasureTheory.lintegral_const, evalDist_apply_univ_eq_one, mul_one]
          · let : MeasurableSpace (RandomRelaxedSeed VestaFp) := ⊤
            rw [MeasureTheory.lintegral_const, evalDist_apply_univ_eq_one, mul_one]
        · let : MeasurableSpace (VestaFp × NovaROSpec.QueryCache) := ⊤
          rw [MeasureTheory.lintegral_const, evalDist_apply_univ_eq_one, mul_one]
      have hArith :
          (let : MeasurableSpace PallasFp := ⊤; 𝒟[$ᵗ PallasFp] badR) + branchBound ≤
            layerAROMZKBound pp Q₁ Q₂ := by
        unfold layerAROMZKBound
        dsimp only
        have hcol := sum_ratchet_collisions_le_sha256BirthdayBound
          (Q₁ := Q₁) (Q₂ := Q₂) hRatchet.1 hRatchet.2
        calc (let : MeasurableSpace PallasFp := ⊤; 𝒟[$ᵗ PallasFp] badR) + branchBound
            ≤ (Q₁ : ℝ≥0∞) / (Pasta.p : ℝ≥0∞) +
                (sha256BirthdayBound (Q₁ + Q₂ + compressedSNARKTranscriptSqueezes pp *
                  (1 + transcriptSqueezeMaxAttempts)) +
                  ((compressedSNARKTranscriptSqueezes pp : Nat) : ℝ≥0∞) * squeezeTailBound) :=
              add_le_add hbadLe (add_le_add hcol le_rfl)
          _ = layerAROMZKBound pp Q₁ Q₂ := by
            rw [add_comm (sha256BirthdayBound _), ← add_assoc]
            rfl
      exact hOuter.trans hArith
    · have hF : isValidTarget recSnark = false := Bool.eq_false_iff.mpr hTgt
      simp only [hF, Bool.not_false, ↓reduceIte]
      exact (discreteETVDist_self (pure none)).trans_le zero_le
  · let : MeasurableSpace ((RecursiveSNARK arity × State) × NovaROSpec.QueryCache) := ⊤
    rw [MeasureTheory.lintegral_const, evalDist_apply_univ_eq_one, mul_one]

end BellaNova.Nova.Protocol

end
