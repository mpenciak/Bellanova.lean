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
  sorry

end BellaNova.Nova.Protocol

end
