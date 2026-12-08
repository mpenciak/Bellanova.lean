module

public import BellaNovaProofs.Nova.Protocol.Foundations
public import BellaNovaProofs.Nova.IVC
public import BellaNovaProofs.Nova.CompressedSNARK
public import BellaNovaProofs.Gadgets.Transcript
public import VCVio.EvalDist.DiscreteTVDist
public import VCVio.CryptoFoundations.Rewinding.Extraction
public import VCVio.CryptoFoundations.Rewinding.FixedTape
public import VCVio.CryptoFoundations.Rewinding.ThresholdFinder
public import VCVio.CryptoFoundations.Rewinding.Instances
public import VCVio.Algorithms.FirstSuccess.Basic

/-!
# Nova Cryptographic Protocol Security — Shared Definitions (`D20`, `D22`)

`sorry`-free shared definitions for the Milestone `I` Nova cryptographic protocol security proofs:
random-oracle specifications (`Sha256ROSpec`, `PallasNIFSROSpec`, `VestaNIFSROSpec`, `NovaROSpec`),
query-bound predicates (`IsROQueryBound`), Pedersen/IPA group bases, ideal uniform randomness
samplers, framed `ByteTranscript` / `ROTranscript` / `ROSeededRNG` models, oracle-backed
verifiers and provers (`romVerify*`, `romProve*`), `"BNVACS01"` byte-size formulas, and shared
commitment-satisfaction abbreviations.

All definitions in this module are completely `sorry`-free and compile cleanly under `--wfail`.
-/

@[expose] public section

namespace BellaNova.Nova.Protocol

open BellaNova BellaNova.Nova OracleComp OracleSpec
open scoped ENNReal


/-! ## Section 0: Shared Cryptographic Foundations, Bases, Samplers, & Random-Oracle Specs -/

/-- Extended (`ℝ≥0∞`) total variation distance under the discrete σ-algebra `⊤` on `α`,
matching `discreteTVDist` in `VCVio.EvalDist.DiscreteTVDist` without `MeasurableSpace` clutter. -/
noncomputable def discreteETVDist {m : Type → Type _} [EvalDistSemantics m] {α : Type}
    (mx my : m α) : ℝ≥0∞ :=
  letI : MeasurableSpace α := ⊤
  measureETVDist mx my

/-- `O(1)` canonical bijection `Fin 256 ≃ UInt8` equipping `UInt8` (and `Digest32`) with
computable `FinEnum` and `SampleableType` instances. -/
def equivFinUInt8 : Fin 256 ≃ UInt8 where
  toFun i := UInt8.ofFin i
  invFun b := b.toFin
  left_inv i := UInt8.toFin_ofFin i
  right_inv b := UInt8.ofFin_toFin b

instance instFinEnumUInt8 : FinEnum UInt8 where
  card := 256
  equiv := equivFinUInt8.symm

/-- 32-byte (256-bit) digest output of an idealized SHA-256 random oracle. -/
abbrev Digest32 : Type := Vector UInt8 32

/-- Convert a `Digest32` into a 32-byte `ByteArray`. -/
def Digest32.toByteArray (d : Digest32) : ByteArray :=
  ByteArray.mk d.toArray

/-- Extract a `Digest32` from any `ByteArray` (padding with `0` if `< 32` bytes). -/
def Digest32.ofByteArray (b : ByteArray) : Digest32 :=
  Vector.ofFn fun i : Fin 32 => b.data.getD i.val 0

/-- Random-oracle query specification `ByteArray →ₒ Digest32` modeling off-circuit SHA-256
finalization across `ByteTranscript` (`ratchet`, `sampleFromBase`) and `SeededRNG`. -/
abbrev Sha256ROSpec : OracleSpec ByteArray := ByteArray →ₒ Digest32

/-- Random-oracle query specification for Primary (`Pallas`, `PallasFp` sponge) NIFS challenges. -/
abbrev PallasNIFSROSpec : OracleSpec (CycleNovaNIFSInput 2 4 PallasFp) :=
  CycleNovaNIFSInput 2 4 PallasFp →ₒ PallasFp

/-- Random-oracle query specification for Secondary (`Vesta`, `VestaFp` sponge) NIFS challenges. -/
abbrev VestaNIFSROSpec : OracleSpec (CycleNovaNIFSInput 2 4 VestaFp) :=
  CycleNovaNIFSInput 2 4 VestaFp →ₒ VestaFp

/-- Combined random-oracle specification for Nova `CompressedSNARK` compression + off-circuit
`Vesta.NIFS` (`D18`). -/
abbrev NovaROSpec :
    OracleSpec (ByteArray ⊕ (CycleNovaNIFSInput 2 4 PallasFp ⊕ CycleNovaNIFSInput 2 4 VestaFp)) :=
  Sha256ROSpec + (PallasNIFSROSpec + VestaNIFSROSpec)

/-- Predicate-targeted random-oracle query bound (`OracleComp.IsQueryBoundP oa (·.isRight) Q`):
bounds ONLY random-oracle queries in `OracleComp (unifSpec + roSpec) α` while leaving private
uniform coin flips (`unifSpec`) unbounded (`B4`). -/
abbrev IsROQueryBound {ι α : Type} {roSpec : OracleSpec ι}
    (oa : OracleComp (unifSpec + roSpec) α) (Q : Nat) : Prop :=
  OracleComp.IsQueryBoundP oa (fun q => q.isRight) Q

/-- Deterministic handler instantiating `Sha256ROSpec` with `BellaNova.Nova.Sha256.hash`. -/
def concreteSha256Impl : QueryImpl Sha256ROSpec Id where
  toFun msg := Digest32.ofByteArray (Sha256.hash msg)

/-- Deterministic handler instantiating `NovaROSpec` with `Sha256.hash` and native Poseidon NIFS. -/
def concreteNovaROImpl : QueryImpl NovaROSpec Id :=
  concreteSha256Impl +
    ((⟨fun inp => (cycleNovaNIFSChallengeWith (F := PallasFp) (rate := nifsRate) (by decide)
        (poseidonPerm BellaNova.Pallas.poseidonT3Params) inp : PallasFp)⟩ :
          QueryImpl PallasNIFSROSpec Id) +
     (⟨fun inp => (cycleNovaNIFSChallengeWith (F := VestaFp) (rate := nifsRate) (by decide)
        (poseidonPerm BellaNova.Vesta.poseidonT3Params) inp : VestaFp)⟩ :
          QueryImpl VestaNIFSROSpec Id))

/-! ### Pedersen & Blinded-IPA Group Bases (`D20` item 3) -/

/-- `Option (Fin n)` Pedersen commitment basis `(G_0, ..., G_{n-1}, H)` in `G` (`none ↦ H`,
`some i ↦ G_i`), matching `VectorPedersen.scheme` in `VCVio`. -/
def pedersenBasis {F Comm Jac CK StdInst RelInst G : Type}
    [FieldModel F] [TranscriptField F] [AddCommGroup G]
    [C : LawfulCommitmentCurve F Comm Jac CK StdInst RelInst G]
    (ck : CK) (n : Nat) (hlen : n ≤ (C.ckGens ck).size) : Option (Fin n) → G
  | none => C.toG (C.ckH ck)
  | some i => C.toG ((C.ckGens ck)[i.val]'(lt_of_lt_of_le i.isLt hlen))

/-- Extended `(Option (Fin n) ⊕ Unit)` basis `(G_0, ..., G_{n-1}, H, U_ipa)` in `G` for blinded
Schnorr ZK-IPA `DiscreteLogRelation` extraction (`D20` item 3). -/
def ipaBasis {F Comm Jac CK StdInst RelInst G : Type}
    [FieldModel F] [TranscriptField F] [AddCommGroup G]
    [C : LawfulCommitmentCurve F Comm Jac CK StdInst RelInst G]
    (ck : CK) (uIpa : Comm) (n : Nat) (hlen : n ≤ (C.ckGens ck).size) :
    Option (Fin n) ⊕ Unit → G
  | .inl idx => pedersenBasis ck n hlen idx
  | .inr () => C.toG uIpa

/-- Concrete `Pallas` Pedersen basis (`VestaFp` scalars, `Pallas.PallasCurve` group). -/
noncomputable abbrev pallasPedersenBasis (ck : BellaNova.Pallas.GeneratorParams) (n : Nat)
    (hlen : n ≤ ck.gens.size) : Option (Fin n) → Pallas.PallasCurve :=
  pedersenBasis
    (F := VestaFp) (Comm := BellaNova.Pallas.Affine) (Jac := BellaNova.Pallas.Jacobian)
    (StdInst := Pallas.R1CSInstance) (RelInst := Pallas.RelaxedR1CSInstance)
    (G := Pallas.PallasCurve) ck n hlen

/-- Concrete `Vesta` Pedersen basis (`PallasFp` scalars, `Vesta.VestaCurve` group). -/
noncomputable abbrev vestaPedersenBasis (ck : BellaNova.Vesta.GeneratorParams) (n : Nat)
    (hlen : n ≤ ck.gens.size) : Option (Fin n) → Vesta.VestaCurve :=
  pedersenBasis
    (F := PallasFp) (Comm := BellaNova.Vesta.Affine) (Jac := BellaNova.Vesta.Jacobian)
    (StdInst := Vesta.R1CSInstance) (RelInst := Vesta.RelaxedR1CSInstance)
    (G := Vesta.VestaCurve) ck n hlen

/-- Concrete `Pallas` IPA basis `(ck.gens[0..n), ck.h, U_ipa)`. -/
noncomputable abbrev pallasIPABasis (ck : BellaNova.Pallas.GeneratorParams)
    (uIpa : BellaNova.Pallas.Affine) (n : Nat)
    (hlen : n ≤ ck.gens.size) : Option (Fin n) ⊕ Unit → Pallas.PallasCurve :=
  ipaBasis
    (F := VestaFp) (Comm := BellaNova.Pallas.Affine) (Jac := BellaNova.Pallas.Jacobian)
    (StdInst := Pallas.R1CSInstance) (RelInst := Pallas.RelaxedR1CSInstance)
    (G := Pallas.PallasCurve) ck uIpa n hlen

/-- Concrete `Vesta` IPA basis `(ck.gens[0..n), ck.h, U_ipa)`. -/
noncomputable abbrev vestaIPABasis (ck : BellaNova.Vesta.GeneratorParams)
    (uIpa : BellaNova.Vesta.Affine) (n : Nat)
    (hlen : n ≤ ck.gens.size) : Option (Fin n) ⊕ Unit → Vesta.VestaCurve :=
  ipaBasis
    (F := PallasFp) (Comm := BellaNova.Vesta.Affine) (Jac := BellaNova.Vesta.Jacobian)
    (StdInst := Vesta.R1CSInstance) (RelInst := Vesta.RelaxedR1CSInstance)
    (G := Vesta.VestaCurve) ck uIpa n hlen

/-! ### Ideal Uniform Prover Randomness Samplers (`ProbComp`, `D20` item 2) -/

/-- Ideal uniform sampler for a single per-step `BlindingSchedule` (`$ᵗ VestaFp` / `$ᵗ PallasFp`). -/
def BlindingSchedule.uniform : ProbComp BlindingSchedule := do
  let rW1 ← $ᵗ VestaFp
  let rT1 ← $ᵗ VestaFp
  let rW2 ← $ᵗ PallasFp
  let rT2 ← $ᵗ PallasFp
  let rNext1 ← $ᵗ VestaFp
  let rNext2 ← $ᵗ PallasFp
  pure { rW1, rT1, rW2, rT2, rNext1, rNext2 }

/-- Ideal uniform sampler conditioned on non-zero witness/salt blindings (`$ᵗ Fˣ`), matching
`CompressedSNARK.proveIO`'s non-zero guard (`AUD-41`). -/
def BlindingSchedule.uniformNonZero : ProbComp BlindingSchedule := do
  let rW1 ← $ᵗ VestaFpˣ
  let rT1 ← $ᵗ VestaFp
  let rW2 ← $ᵗ PallasFpˣ
  let rT2 ← $ᵗ PallasFp
  let rNext1 ← $ᵗ VestaFpˣ
  let rNext2 ← $ᵗ PallasFpˣ
  pure { rW1 := rW1.val, rT1, rW2 := rW2.val, rT2, rNext1 := rNext1.val, rNext2 := rNext2.val }

/-- Sample `n` independent uniform `BlindingSchedule`s (avoiding `O(p^6)` `FinEnum` products). -/
def BlindingSchedule.uniformVec : (n : Nat) → ProbComp (Vector BlindingSchedule n)
  | 0 => pure #v[]
  | m + 1 => do
      let prefixVec ← BlindingSchedule.uniformVec m
      let b ← BlindingSchedule.uniform
      pure (prefixVec.push b)

/-- Sample `n` independent non-zero-guarded `BlindingSchedule`s (`AUD-41`). -/
def BlindingSchedule.uniformNonZeroVec : (n : Nat) → ProbComp (Vector BlindingSchedule n)
  | 0 => pure #v[]
  | m + 1 => do
      let prefixVec ← BlindingSchedule.uniformNonZeroVec m
      let b ← BlindingSchedule.uniformNonZero
      pure (prefixVec.push b)

/-- Ideal uniform sampler for `RandomRelaxedSeed F` of dimensions `(numAux, numPub)`. -/
def RandomRelaxedSeed.uniform (F : Type) [Zero F] [SampleableType F]
    (numAux numPub : Nat) : ProbComp (RandomRelaxedSeed F) := do
  let W ← SampleableType.vector F numAux
  let u ← $ᵗ F
  let x ← SampleableType.vector F numPub
  let rW ← $ᵗ F
  let rE ← $ᵗ F
  let rT ← $ᵗ F
  pure { W := W.toArray, u, x := x.toArray, rW, rE, rT }

/-- Ideal uniform sampler for `IPARandomness F` over `k` halving rounds. -/
def IPARandomness.uniform (F : Type) [Zero F] [SampleableType F]
    (k : Nat) : ProbComp (IPARandomness F) := do
  let rL ← SampleableType.vector F k
  let rR ← SampleableType.vector F k
  let schnorrD ← $ᵗ F
  let schnorrS ← $ᵗ F
  pure { rL := rL.toArray, rR := rR.toArray, schnorrD, schnorrS }

/-- Ideal uniform sampler for `CompressRandomness` matching `CompressRandomness.sample`. -/
def CompressRandomness.uniform
    (shapePrim : R1CSShape VestaFp) (shapeSec : R1CSShape PallasFp) :
    ProbComp CompressRandomness := do
  let rTnifsU2 ← $ᵗ PallasFp
  let randPrim ← RandomRelaxedSeed.uniform VestaFp shapePrim.numAux shapePrim.numPub
  let randSec ← RandomRelaxedSeed.uniform PallasFp shapeSec.numAux shapeSec.numPub
  let ipaPrim ← IPARandomness.uniform VestaFp shapePrim.numRoundsK
  let ipaSec ← IPARandomness.uniform PallasFp shapeSec.numRoundsK
  pure { rTnifsU2, randPrim, randSec, ipaPrim, ipaSec }

/-- Total number of scalar draws made by `CompressRandomness.sample rng shapePrim shapeSec`. -/
def compressRandomnessScalarCount
    (shapePrim : R1CSShape VestaFp) (shapeSec : R1CSShape PallasFp) : Nat :=
  1 + (shapePrim.numAux + shapePrim.numPub + 4) +
    (shapeSec.numAux + shapeSec.numPub + 4) +
    (2 * shapePrim.numRoundsK + 2) +
    (2 * shapeSec.numRoundsK + 2)

/-! ## Section 1: Transcript Framing Injectivity & RNG Oracle Refinement (`D20`) -/

/-- Rejection-sampling tail bound `(1 / 2) ^ 1024` for a single `sampleFromBase` squeeze (`D20`). -/
noncomputable def squeezeTailBound : ℝ≥0∞ :=
  (1 / 2 : ℝ≥0∞) ^ transcriptSqueezeMaxAttempts

/-- Birthday collision bound `((t + 2) * (t + 1)) / (2 * 2^256)` on `Sha256ROSpec` cache collisions
across `t` queries (matching `CollisionResistance.romCRAdvantage_le_birthday`). -/
noncomputable def sha256BirthdayBound (t : Nat) : ℝ≥0∞ :=
  (((t + 2) * (t + 1) : Nat) : ℝ≥0∞) / (2 * (2 ^ 256 : ℝ≥0∞))

/-- Complete registry of off-circuit SHA-256 domain separation strings in `BellaNova/Nova/`
(including parallel sparse-matrix chunk hashing `ppDigestMatChunkTag`). -/
def novaSha256DomainTags : List String :=
  [ "bellanova/nova/compressed_snark/v1",
    transcriptRatchetDomainTag,
    transcriptExpandDomainTag,
    seededRngSeedDomainTag,
    seededRngExpandDomainTag,
    ppDigestMatrixTag,
    ppDigestMatChunkTag,
    ppDigestShapeTag,
    ppDigestCKPallasTag,
    ppDigestCKVestaTag,
    ppDigestRootTag ]

/-- Structured AST of atomic typed absorption items in a `ByteTranscript` segment (between ratchets). -/
inductive TranscriptItem where
  | u64 (label : String) (val : UInt64)
  | vesta (label : String) (val : VestaFp)
  | pallas (label : String) (val : PallasFp)
  | pallasPoint (label : String) (pt : BellaNova.Pallas.Affine)
  | vestaPoint (label : String) (pt : BellaNova.Vesta.Affine)
  | vestaArray (label : String) (vals : Array VestaFp)
  | pallasArray (label : String) (vals : Array PallasFp)
  | pallasPointArray (label : String) (pts : Array BellaNova.Pallas.Affine)
  | vestaPointArray (label : String) (pts : Array BellaNova.Vesta.Affine)
  deriving BEq, DecidableEq

/-- Well-formedness of a `TranscriptItem` (UTF-8 label byte lengths & array counts `< 2^64`, and
canonical on-curve affine points so `(isInf, x, y)` uniquely represents the point). -/
def TranscriptItem.WellFormed : TranscriptItem → Prop
  | .u64 l _ | .vesta l _ | .pallas l _ => l.toUTF8.size < UInt64.size
  | .pallasPoint l p => l.toUTF8.size < UInt64.size ∧ p.isOnCurve = true
  | .vestaPoint l p => l.toUTF8.size < UInt64.size ∧ p.isOnCurve = true
  | .vestaArray l xs => l.toUTF8.size < UInt64.size ∧ xs.size < UInt64.size
  | .pallasArray l xs => l.toUTF8.size < UInt64.size ∧ xs.size < UInt64.size
  | .pallasPointArray l ps =>
      l.toUTF8.size < UInt64.size ∧ ps.size < UInt64.size ∧ ∀ p ∈ ps, p.isOnCurve = true
  | .vestaPointArray l ps =>
      l.toUTF8.size < UInt64.size ∧ ps.size < UInt64.size ∧ ∀ p ∈ ps, p.isOnCurve = true

/-- Apply a `TranscriptItem` directly to a `Sha256.State` using `ByteTranscript`'s exact framing. -/
def TranscriptItem.applyState (st : Sha256.State) : TranscriptItem → Sha256.State
  | .u64 l x => (ByteTranscript.absorbU64 ⟨st⟩ l x).state
  | .vesta l x => (ByteTranscript.absorbVesta ⟨st⟩ l x).state
  | .pallas l x => (ByteTranscript.absorbPallas ⟨st⟩ l x).state
  | .pallasPoint l p => (ByteTranscript.absorbPallasPoint ⟨st⟩ l p).state
  | .vestaPoint l p => (ByteTranscript.absorbVestaPoint ⟨st⟩ l p).state
  | .vestaArray l xs => (ByteTranscript.absorbVestaArray ⟨st⟩ l xs).state
  | .pallasArray l xs => (ByteTranscript.absorbPallasArray ⟨st⟩ l xs).state
  | .pallasPointArray l ps => (ByteTranscript.absorbPallasPointArray ⟨st⟩ l ps).state
  | .vestaPointArray l ps => (ByteTranscript.absorbVestaPointArray ⟨st⟩ l ps).state

/-- Header of a `ByteTranscript` segment: either initial `0x00 || len(domainSep) || domainSep` or
post-ratchet `"bellanova/nova/tr_ratchet/v1" || prevSeed (32B)`. -/
inductive SegmentHeader where
  | init (domainSep : String)
  | ratcheted (prevSeed : Digest32)
  deriving BEq, DecidableEq

/-- Initialize the concrete streaming `ByteTranscript` state corresponding to a `SegmentHeader`. -/
def SegmentHeader.initTranscript : SegmentHeader → ByteTranscript
  | .init ds => ByteTranscript.init ds
  | .ratcheted prevSeed => ⟨expandSeedBase transcriptRatchetDomainTag prevSeed.toByteArray⟩

/-- A complete `ByteTranscript` absorption segment ending at a `ratchet ratchetLabel` call. -/
structure TranscriptSegment where
  header : SegmentHeader
  items : List TranscriptItem
  ratchetLabel : String
  deriving BEq, DecidableEq

/-- Well-formedness of a `TranscriptSegment`. -/
def TranscriptSegment.WellFormed (seg : TranscriptSegment) : Prop :=
  (match seg.header with
   | .init ds => ds.toUTF8.size < UInt64.size
   | .ratcheted _ => True) ∧
  (∀ item ∈ seg.items, item.WellFormed) ∧
  seg.ratchetLabel.toUTF8.size < UInt64.size

/-- Pure byte-level encoder for a `UInt64` in 8-byte little-endian order. -/
def encodeUInt64LE (x : UInt64) : ByteArray :=
  ByteArray.mk #[
    UInt8.ofNat (x.toNat &&& 0xff),
    UInt8.ofNat ((x.toNat >>> 8) &&& 0xff),
    UInt8.ofNat ((x.toNat >>> 16) &&& 0xff),
    UInt8.ofNat ((x.toNat >>> 24) &&& 0xff),
    UInt8.ofNat ((x.toNat >>> 32) &&& 0xff),
    UInt8.ofNat ((x.toNat >>> 40) &&& 0xff),
    UInt8.ofNat ((x.toNat >>> 48) &&& 0xff),
    UInt8.ofNat ((x.toNat >>> 56) &&& 0xff) ]

/-- Pure byte-level encoder for a framed `(tag, label)` header (`1B + 8B LE + UTF8`). -/
def encodeFramedHeaderBytes (tag : UInt8) (label : String) : ByteArray :=
  let lb := label.toUTF8
  (ByteArray.mk #[tag] ++ encodeUInt64LE lb.size.toUInt64) ++ lb

/-- Pure byte-level encoder for a canonical 65-byte affine point (`1B` `isInf` + `64B` LE). -/
def encodeCanonicalPointBytes {F : Type} (toLimbs : F → Limbs4)
    (isInf : Bool) (x y : F) : ByteArray :=
  if isInf then
    BellaNova.MSM.pushLimbs4LE (BellaNova.MSM.pushLimbs4LE (ByteArray.mk #[1]) Limbs4.zero) Limbs4.zero
  else
    BellaNova.MSM.pushLimbs4LE (BellaNova.MSM.pushLimbs4LE (ByteArray.mk #[0]) (toLimbs x)) (toLimbs y)

/-- Pure byte-level encoder for a single `TranscriptItem`. -/
def TranscriptItem.encodeBytes : TranscriptItem → ByteArray
  | .u64 l x => encodeFramedHeaderBytes transcriptTagU64 l ++ encodeUInt64LE x
  | .vesta l x =>
      BellaNova.MSM.pushLimbs4LE (encodeFramedHeaderBytes transcriptTagVesta l) x.toLimbs4
  | .pallas l x =>
      BellaNova.MSM.pushLimbs4LE (encodeFramedHeaderBytes transcriptTagPallas l) x.toLimbs4
  | .pallasPoint l p =>
      encodeFramedHeaderBytes transcriptTagPallasPoint l ++
        encodeCanonicalPointBytes PallasFp.toLimbs4 p.isInf p.x p.y
  | .vestaPoint l p =>
      encodeFramedHeaderBytes transcriptTagVestaPoint l ++
        encodeCanonicalPointBytes VestaFp.toLimbs4 p.isInf p.x p.y
  | .vestaArray l xs =>
      xs.foldl (fun acc x => BellaNova.MSM.pushLimbs4LE acc x.toLimbs4)
        (encodeFramedHeaderBytes (transcriptTagArrayMask ||| transcriptTagVesta) l ++
          encodeUInt64LE xs.size.toUInt64)
  | .pallasArray l xs =>
      xs.foldl (fun acc x => BellaNova.MSM.pushLimbs4LE acc x.toLimbs4)
        (encodeFramedHeaderBytes (transcriptTagArrayMask ||| transcriptTagPallas) l ++
          encodeUInt64LE xs.size.toUInt64)
  | .pallasPointArray l ps =>
      ps.foldl (fun acc p => acc ++ encodeCanonicalPointBytes PallasFp.toLimbs4 p.isInf p.x p.y)
        (encodeFramedHeaderBytes (transcriptTagArrayMask ||| transcriptTagPallasPoint) l ++
          encodeUInt64LE ps.size.toUInt64)
  | .vestaPointArray l ps =>
      ps.foldl (fun acc p => acc ++ encodeCanonicalPointBytes VestaFp.toLimbs4 p.isInf p.x p.y)
        (encodeFramedHeaderBytes (transcriptTagArrayMask ||| transcriptTagVestaPoint) l ++
          encodeUInt64LE ps.size.toUInt64)

/-- Pure byte-level serialization of a complete `TranscriptSegment` through its `0xFE` ratchet tag. -/
def TranscriptSegment.encodeBytes (seg : TranscriptSegment) : ByteArray :=
  let hdr := match seg.header with
    | .init ds => encodeFramedHeaderBytes transcriptTagInit ds
    | .ratcheted seed => transcriptRatchetDomainTag.toUTF8 ++ seed.toByteArray
  let body := seg.items.foldl (fun acc item => acc ++ item.encodeBytes) hdr
  body ++ encodeFramedHeaderBytes transcriptTagRatchet seg.ratchetLabel

/-- Byte-level encoding of a counter-expansion query `domainTag || seed (32B) || ctr (8B LE)`. -/
def encodeExpandQueryBytes (domainTag : String) (seed : Digest32) (ctr : UInt64) : ByteArray :=
  (domainTag.toUTF8 ++ seed.toByteArray) ++ encodeUInt64LE ctr

/-! ### Oracle-Backed Rejection Sampler & `ROTranscript` (`D20` items 1–2) -/

/-- Oracle-backed mirror of `BellaNova.Nova.sampleFromBase` querying `Sha256ROSpec` at
`encodeExpandQueryBytes domainTag seed ctr`. -/
def romSampleFromBase {F : Type}
    (modLimbs : Limbs4) (ofCanonical : Limbs4 → F) (fallback : F)
    (nonZero : Bool) (domainTag : String) (seed : Digest32) (ctr : UInt64) :
    Nat → OracleComp Sha256ROSpec (F × UInt64)
  | 0 => pure (fallback, ctr)
  | rem + 1 => do
      let d ← Sha256ROSpec.query (encodeExpandQueryBytes domainTag seed ctr)
      let l := bytesTo255BitLimbs4 d.toByteArray
      if Limbs4.lt l modLimbs && (!nonZero || !limbs4IsZero l) then
        pure (ofCanonical l, ctr + 1)
      else
        romSampleFromBase modLimbs ofCanonical fallback nonZero domainTag seed (ctr + 1) rem

/-- Oracle-backed mirror of `BellaNova.Nova.sampleArrayFromBase` over `Sha256ROSpec`. -/
def romSampleArrayFromBase {F : Type}
    (modLimbs : Limbs4) (ofCanonical : Limbs4 → F) (fallback : F)
    (domainTag : String) (seed : Digest32) (initCtr : UInt64) :
    Nat → OracleComp Sha256ROSpec (Array F × UInt64)
  | 0 => pure (#[], initCtr)
  | m + 1 => do
      let (xs, ctr) ← romSampleArrayFromBase modLimbs ofCanonical fallback domainTag seed initCtr m
      let (x, nextCtr) ← romSampleFromBase modLimbs ofCanonical fallback false
        domainTag seed ctr transcriptSqueezeMaxAttempts
      pure (xs.push x, nextCtr)

/-- Oracle-backed mirror of `SeededRNG` (`BellaNova/Nova/Transcript.lean`) over `Sha256ROSpec`. -/
structure ROSeededRNG where
  seed : Digest32
  counter : UInt64 := 0
  deriving BEq, DecidableEq

namespace ROSeededRNG

/-- Project `ROSeededRNG` to the runtime `SeededRNG` (`seed` bytes + `counter`). -/
def toSeededRNG (rng : ROSeededRNG) : SeededRNG :=
  { seed := rng.seed.toByteArray, counter := rng.counter }

def ofSeed (rawSeed : ByteArray) : OracleComp Sha256ROSpec ROSeededRNG := do
  let d ← Sha256ROSpec.query (seededRngSeedDomainTag.toUTF8 ++ rawSeed)
  pure { seed := d, counter := 0 }

def nextVesta (rng : ROSeededRNG) : OracleComp Sha256ROSpec (VestaFp × ROSeededRNG) := do
  let (x, ctr') ← romSampleFromBase Pasta.qLimbs vestaOfCanonicalLimbs4 VestaFp.zero
    false seededRngExpandDomainTag rng.seed rng.counter transcriptSqueezeMaxAttempts
  pure (x, { rng with counter := ctr' })

def nextPallas (rng : ROSeededRNG) : OracleComp Sha256ROSpec (PallasFp × ROSeededRNG) := do
  let (x, ctr') ← romSampleFromBase Pasta.pLimbs pallasOfCanonicalLimbs4 PallasFp.zero
    false seededRngExpandDomainTag rng.seed rng.counter transcriptSqueezeMaxAttempts
  pure (x, { rng with counter := ctr' })

def nextVestaArray (rng : ROSeededRNG) (n : Nat) :
    OracleComp Sha256ROSpec (Array VestaFp × ROSeededRNG) := do
  let (xs, ctr') ← romSampleArrayFromBase Pasta.qLimbs vestaOfCanonicalLimbs4 VestaFp.zero
    seededRngExpandDomainTag rng.seed rng.counter n
  pure (xs, { rng with counter := ctr' })

def nextPallasArray (rng : ROSeededRNG) (n : Nat) :
    OracleComp Sha256ROSpec (Array PallasFp × ROSeededRNG) := do
  let (xs, ctr') ← romSampleArrayFromBase Pasta.pLimbs pallasOfCanonicalLimbs4 PallasFp.zero
    seededRngExpandDomainTag rng.seed rng.counter n
  pure (xs, { rng with counter := ctr' })

def sampleBlindingSchedule (rng : ROSeededRNG) :
    OracleComp Sha256ROSpec (BlindingSchedule × ROSeededRNG) := do
  let (rW1, rng1) ← rng.nextVesta
  let (rT1, rng2) ← rng1.nextVesta
  let (rW2, rng3) ← rng2.nextPallas
  let (rT2, rng4) ← rng3.nextPallas
  let (rNext1, rng5) ← rng4.nextVesta
  let (rNext2, rng6) ← rng5.nextPallas
  pure ({ rW1, rT1, rW2, rT2, rNext1, rNext2 }, rng6)

def sampleCompressRandomness (rng : ROSeededRNG)
    (shapePrim : R1CSShape VestaFp) (shapeSec : R1CSShape PallasFp) :
    OracleComp Sha256ROSpec (CompressRandomness × ROSeededRNG) := do
  let (rTnifsU2, r0) ← rng.nextPallas
  let (wP, r1) ← r0.nextVestaArray shapePrim.numAux
  let (uP, r2) ← r1.nextVesta
  let (xP, r3) ← r2.nextVestaArray shapePrim.numPub
  let (rWP, r4) ← r3.nextVesta
  let (rEP, r5) ← r4.nextVesta
  let (rTP, r6) ← r5.nextVesta
  let (wS, r7) ← r6.nextPallasArray shapeSec.numAux
  let (uS, r8) ← r7.nextPallas
  let (xS, r9) ← r8.nextPallasArray shapeSec.numPub
  let (rWS, r10) ← r9.nextPallas
  let (rES, r11) ← r10.nextPallas
  let (rTS, r12) ← r11.nextPallas
  let (rLP, r13) ← r12.nextVestaArray shapePrim.numRoundsK
  let (rRP, r14) ← r13.nextVestaArray shapePrim.numRoundsK
  let (dP, r15) ← r14.nextVesta
  let (sP, r16) ← r15.nextVesta
  let (rLS, r17) ← r16.nextPallasArray shapeSec.numRoundsK
  let (rRS, r18) ← r17.nextPallasArray shapeSec.numRoundsK
  let (dS, r19) ← r18.nextPallas
  let (sS, r20) ← r19.nextPallas
  pure ({
    rTnifsU2
    randPrim := { W := wP, u := uP, x := xP, rW := rWP, rE := rEP, rT := rTP }
    randSec := { W := wS, u := uS, x := xS, rW := rWS, rE := rES, rT := rTS }
    ipaPrim := { rL := rLP, rR := rRP, schnorrD := dP, schnorrS := sP }
    ipaSec := { rL := rLS, rR := rRS, schnorrD := dS, schnorrS := sS }
  }, r20)

end ROSeededRNG

/-- Byte-buffered mirror of `ByteTranscript` routing `ratchet` and `squeeze*` through `Sha256ROSpec`. -/
structure ROTranscript where
  buf : ByteArray
  deriving BEq, DecidableEq

namespace ROTranscript

def init (domainSep : String) : ROTranscript :=
  ⟨encodeFramedHeaderBytes transcriptTagInit domainSep⟩

def absorbItem (tr : ROTranscript) (item : TranscriptItem) : ROTranscript :=
  ⟨tr.buf ++ item.encodeBytes⟩

def absorbU64 (tr : ROTranscript) (l : String) (x : UInt64) : ROTranscript :=
  tr.absorbItem (.u64 l x)

def absorbVesta (tr : ROTranscript) (l : String) (x : VestaFp) : ROTranscript :=
  tr.absorbItem (.vesta l x)

def absorbPallas (tr : ROTranscript) (l : String) (x : PallasFp) : ROTranscript :=
  tr.absorbItem (.pallas l x)

def absorbPallasPoint (tr : ROTranscript) (l : String) (p : BellaNova.Pallas.Affine) : ROTranscript :=
  tr.absorbItem (.pallasPoint l p)

def absorbVestaPoint (tr : ROTranscript) (l : String) (p : BellaNova.Vesta.Affine) : ROTranscript :=
  tr.absorbItem (.vestaPoint l p)

def absorbVestaArray (tr : ROTranscript) (l : String) (xs : Array VestaFp) : ROTranscript :=
  tr.absorbItem (.vestaArray l xs)

def absorbPallasArray (tr : ROTranscript) (l : String) (xs : Array PallasFp) : ROTranscript :=
  tr.absorbItem (.pallasArray l xs)

def ratchet (tr : ROTranscript) (label : String) :
    OracleComp Sha256ROSpec (Digest32 × ROTranscript) := do
  let seed ← Sha256ROSpec.query (tr.buf ++ encodeFramedHeaderBytes transcriptTagRatchet label)
  pure (seed, ⟨transcriptRatchetDomainTag.toUTF8 ++ seed.toByteArray⟩)

def squeezeWith {F : Type} (modLimbs : Limbs4) (ofCanonical : Limbs4 → F)
    (fallback : F) (nonZero : Bool) (tr : ROTranscript) (label : String) :
    OracleComp Sha256ROSpec (F × ROTranscript) := do
  let (seed, tr') ← tr.ratchet label
  let (x, _) ← romSampleFromBase modLimbs ofCanonical fallback nonZero
    transcriptExpandDomainTag seed 0 transcriptSqueezeMaxAttempts
  pure (x, tr')

def squeezeArrayWith {F : Type} (modLimbs : Limbs4) (ofCanonical : Limbs4 → F)
    (fallback : F) (tr : ROTranscript) (label : String) (n : Nat) :
    OracleComp Sha256ROSpec (Array F × ROTranscript) := do
  let (seed, tr') ← tr.ratchet label
  let (xs, _) ← romSampleArrayFromBase modLimbs ofCanonical fallback
    transcriptExpandDomainTag seed 0 n
  pure (xs, tr')

end ROTranscript

/-! ### Oracle-Backed Protocol Verifiers & Provers (`OracleComp Sha256ROSpec`, `D20`) -/

/-- Polymorphic `ROTranscript` field/point operations shared across Pallas and Vesta. -/
structure ROTranscriptOps (Scalar Affine : Type) where
  absorbScalar : ROTranscript → String → Scalar → ROTranscript
  absorbScalarArray : ROTranscript → String → Array Scalar → ROTranscript
  absorbPoint : ROTranscript → String → Affine → ROTranscript
  squeeze : ROTranscript → String → OracleComp Sha256ROSpec (Scalar × ROTranscript)
  squeezeNonZero : ROTranscript → String → OracleComp Sha256ROSpec (Scalar × ROTranscript)
  squeezeArray : ROTranscript → String → Nat → OracleComp Sha256ROSpec (Array Scalar × ROTranscript)

def vestaROTranscriptOps : ROTranscriptOps VestaFp BellaNova.Pallas.Affine where
  absorbScalar := ROTranscript.absorbVesta
  absorbScalarArray := ROTranscript.absorbVestaArray
  absorbPoint := ROTranscript.absorbPallasPoint
  squeeze := ROTranscript.squeezeWith Pasta.qLimbs vestaOfCanonicalLimbs4 VestaFp.zero false
  squeezeNonZero := ROTranscript.squeezeWith Pasta.qLimbs vestaOfCanonicalLimbs4 VestaFp.one true
  squeezeArray := ROTranscript.squeezeArrayWith Pasta.qLimbs vestaOfCanonicalLimbs4 VestaFp.zero

def pallasROTranscriptOps : ROTranscriptOps PallasFp BellaNova.Vesta.Affine where
  absorbScalar := ROTranscript.absorbPallas
  absorbScalarArray := ROTranscript.absorbPallasArray
  absorbPoint := ROTranscript.absorbVestaPoint
  squeeze := ROTranscript.squeezeWith Pasta.pLimbs pallasOfCanonicalLimbs4 PallasFp.zero false
  squeezeNonZero := ROTranscript.squeezeWith Pasta.pLimbs pallasOfCanonicalLimbs4 PallasFp.one true
  squeezeArray := ROTranscript.squeezeArrayWith Pasta.pLimbs pallasOfCanonicalLimbs4 PallasFp.zero

/-- Replay compressed Sumcheck rounds in `OracleComp Sha256ROSpec`. -/
def romVerifySumcheckRounds {F Affine P : Type}
    (trOps : ROTranscriptOps F Affine) (encodePoly : P → Array F) (evalPoly : P → F → F → F)
    (label : String) (polys : Array P) (j : Nat) (claim : F)
    (rs : Array F) (tr : ROTranscript) :
    OracleComp Sha256ROSpec (Array F × F × ROTranscript) :=
  if hj : j < polys.size then do
    let p := polys[j]
    let rLabel := Sumcheck.roundLabel label j
    let tr1 := trOps.absorbScalarArray tr rLabel (encodePoly p)
    let (rj, tr2) ← trOps.squeeze tr1 rLabel
    romVerifySumcheckRounds trOps encodePoly evalPoly label polys (j + 1)
      (evalPoly p claim rj) (rs.push rj) tr2
  else
    pure (rs, claim, tr)
termination_by polys.size - j

/-- Oracle-backed `RelaxedNIFSCore.verify` over `Sha256ROSpec`. -/
def romVerifyRelaxedNIFS {Scalar Affine Jacobian CK Inst : Type} [PrimeField Scalar]
    (prefix_ : String) (ops : RelaxedNIFSOps Scalar Affine Jacobian CK Inst)
    (trOps : ROTranscriptOps Scalar Affine)
    (tr : ROTranscript) (U1 : Inst) (proof : RelaxedNIFSProof Inst Affine) :
    OracleComp Sha256ROSpec (Except String (Inst × ROTranscript)) := do
  if !ops.affineIsOnCurve (ops.instCommW U1) || !ops.affineIsOnCurve (ops.instCommE U1) ||
      !ops.affineIsOnCurve (ops.instCommW proof.U2) || !ops.affineIsOnCurve (ops.instCommE proof.U2) ||
      !ops.affineIsOnCurve proof.commT || (ops.instX U1).size != (ops.instX proof.U2).size then
    return .error s!"{prefix_}.RelaxedNIFS.verify: invalid instance or commitment"
  let tr1 := trOps.absorbPoint tr "rnifs_U1_commW" (ops.instCommW U1)
  let tr2 := trOps.absorbPoint tr1 "rnifs_U1_commE" (ops.instCommE U1)
  let tr3 := trOps.absorbScalar tr2 "rnifs_U1_u" (ops.instU U1)
  let tr4 := trOps.absorbScalarArray tr3 "rnifs_U1_x" (ops.instX U1)
  let tr5 := trOps.absorbPoint tr4 "rnifs_U2_commW" (ops.instCommW proof.U2)
  let tr6 := trOps.absorbPoint tr5 "rnifs_U2_commE" (ops.instCommE proof.U2)
  let tr7 := trOps.absorbScalar tr6 "rnifs_U2_u" (ops.instU proof.U2)
  let tr8 := trOps.absorbScalarArray tr7 "rnifs_U2_x" (ops.instX proof.U2)
  let tr9 := trOps.absorbPoint tr8 "rnifs_commT" proof.commT
  let (rho, tr') ← trOps.squeezeNonZero tr9 "rnifs_rho"
  if rho == 0 then
    return .error s!"{prefix_}.RelaxedNIFS.verify: derived zero challenge"
  return .ok (RelaxedNIFSCore.foldInstance ops U1 proof.U2 proof.commT rho, tr')

/-- Replay IPA halving round challenges in `OracleComp Sha256ROSpec`. -/
def romReplayIPARounds {Affine Scalar : Type} [PrimeField Scalar]
    (trOps : ROTranscriptOps Scalar Affine) (side : String)
    (ls rs : Array Affine) (j : Nat) (tr : ROTranscript) (us : Array Scalar) :
    OracleComp Sha256ROSpec (Except String (Array Scalar × ROTranscript)) :=
  if hj : j < ls.size then
    if hrj : j < rs.size then do
      let tr1 := trOps.absorbPoint tr "ipa_L" ls[j]
      let tr2 := trOps.absorbPoint tr1 "ipa_R" rs[j]
      let (uj, tr3) ← trOps.squeezeNonZero tr2 "ipa_round"
      if uj == 0 then
        return .error s!"{side}.IPA.verify: squeezed zero challenge"
      else
        romReplayIPARounds trOps side ls rs (j + 1) tr3 (us.push uj)
    else
      pure (.error s!"{side}.IPA.verify: proof.R length mismatch")
  else
    pure (.ok (us, tr))
termination_by ls.size - j

/-- Oracle-backed `IPACore.verifyWith` over `Sha256ROSpec`. -/
def romVerifyIPA {Affine Jacobian Scalar : Type} [PrimeField Scalar]
    (ops : IPACurveOps Affine Jacobian Scalar) (trOps : ROTranscriptOps Scalar Affine)
    (side : String) (deriveU? : Option Affine) (gensCount : Nat) (ckH : Affine)
    (commitChecked : Array Scalar → Except String Jacobian)
    (tr : ROTranscript) (C : Affine) (rPoint : Array Scalar) (vEval : Scalar)
    (proof : IPAProof Affine Scalar) :
    OracleComp Sha256ROSpec (Except String ROTranscript) := do
  let k := rPoint.size
  let bigK := 2 ^ k
  let some U := deriveU? | return .error s!"{side}.IPA.verify: failed to derive U_ipa"
  if k == 0 || k > 62 || bigK > gensCount || proof.L.size != k || proof.R.size != k ||
      !ops.affineIsOnCurve U || !ops.affineIsOnCurve ckH || !ops.affineIsOnCurve C ||
      !ops.affineIsOnCurve proof.rSchnorr || !proof.L.all ops.affineIsOnCurve ||
      !proof.R.all ops.affineIsOnCurve then
    return .error s!"{side}.IPA.verify: invalid inputs"
  let tr4 := trOps.absorbScalar (trOps.absorbScalarArray
    (trOps.absorbPoint (trOps.absorbPoint tr "ipa_U" U) "ipa_C" C) "ipa_r" rPoint) "ipa_v" vEval
  let (w, tr5) ← trOps.squeezeNonZero tr4 "ipa_u_scale"
  if w == 0 then return .error s!"{side}.IPA.verify: zero w"
  let roundsRes ← romReplayIPARounds trOps side proof.L proof.R 0 tr5 (Array.emptyWithCapacity k)
  let .ok (us, tr6) := roundsRes | return .error s!"{side}.IPA.verify: round replay failed"
  let tr7 := trOps.absorbPoint tr6 "ipa_schnorr" proof.rSchnorr
  let (c, tr8) ← trOps.squeeze tr7 "ipa_schnorr"
  let uInvs := batchInvert us
  let b0 := computeFinalB rPoint us uInvs
  let s' := foldGenScalars proof.z1 us uInvs
  let .ok gAcc := commitChecked s' | return .error s!"{side}.IPA.verify: commitChecked failed"
  let uScaled := ops.jacToAffine (ops.affineScalarMul U w)
  let lhsBase := ops.jacAdd (ops.affineScalarMul C c) (ops.affineScalarMul uScaled (c * vEval))
  let lhs := ops.jacAdd (IPACore.verifyLhsLoop ops proof.L proof.R us uInvs c 0 lhsBase)
    (ops.affineToJac proof.rSchnorr)
  let rhs := ops.jacAdd (ops.jacAdd gAcc (ops.affineScalarMul uScaled (proof.z1 * b0)))
    (ops.affineScalarMul ckH proof.z2)
  if !ops.jacEq lhs rhs then return .error s!"{side}.IPA.verify: Schnorr check failed"
  return .ok tr8

/-- Oracle-backed `SpartanCore.verifyWith` over `Sha256ROSpec`. -/
def romVerifySpartan {Affine Jacobian Scalar CK Inst : Type} [PrimeField Scalar]
    (ops : SpartanOps Affine Jacobian Scalar CK Inst)
    (trOps : ROTranscriptOps Scalar Affine) (side : String)
    (deriveU? : Option Affine) (ckH : CK → Affine)
    (commitChecked : CK → Array Scalar → Except String Jacobian)
    (shape : R1CSShape Scalar) (ck : CK) (tr : ROTranscript)
    (U : Inst) (proof : RelaxedR1CSSNARK Affine Scalar) :
    OracleComp Sha256ROSpec (Except String ROTranscript) := do
  let .ok () := SpartanCore.checkVerifyInputs ops side shape ck U
    | return .error s!"{side}.Spartan: invalid inputs"
  let u := ops.instU U
  let x := ops.instX U
  let sX := shape.numRoundsX
  let sY := shape.numRoundsY
  let k := shape.numRoundsK
  if proof.outerProof.polys.size != sX || proof.innerProof.polys.size != sY ||
      proof.batchProof.polys.size != k then
    return .error s!"{side}.Spartan: sumcheck round mismatch"
  let tr0 := trOps.absorbScalarArray (trOps.absorbScalar
    (trOps.absorbPoint (trOps.absorbPoint
      (ROTranscript.absorbU64 (ROTranscript.absorbU64
        (ROTranscript.absorbU64 tr "spartan_numCons" shape.numCons.toUInt64)
        "spartan_numAux" shape.numAux.toUInt64)
        "spartan_numPub" shape.numPub.toUInt64)
      "spartan_U_commW" (ops.instCommW U))
      "spartan_U_commE" (ops.instCommE U))
      "spartan_U_u" u) "spartan_U_x" x
  let (tau, tr1) ← trOps.squeezeArray tr0 "outer_tau" sX
  let (rX, eOuter, tr2) ← romVerifySumcheckRounds trOps (fun p => #[p.c0, p.c2, p.c3])
    UniPolyDeg3.eval "outer" proof.outerProof.polys 0 0 (Array.emptyWithCapacity sX) tr1
  let tr2' := trOps.absorbScalarArray tr2 "outer_evals" #[proof.vA, proof.vB, proof.vC, proof.vE]
  if eOuter != EqPoly.eval tau rX * (proof.vA * proof.vB - u * proof.vC - proof.vE) then
    return .error s!"{side}.Spartan: outer sumcheck failed"
  let (rIn, tr3) ← trOps.squeeze tr2' "inner_r"
  let sIn0 := proof.vA + rIn * proof.vB + rIn * rIn * proof.vC
  let (rY, eInner, tr4) ← romVerifySumcheckRounds trOps (fun p => #[p.c0, p.c2])
    UniPolyDeg2.eval "inner" proof.innerProof.polys 0 sIn0 (Array.emptyWithCapacity sY) tr3
  let tr4' := trOps.absorbScalar tr4 "inner_vW" proof.vW
  if hry : 0 < rY.size then
    let rY0 := rY[0]
    let r'Y := rY.extract 1 rY.size
    let (eA, eB, eC) := MLE.evalSparseABC shape rX rY
    let vUX := MLE.evalUX u x r'Y
    if eInner != (eA + rIn * eB + rIn * rIn * eC) * ((1 - rY0) * proof.vW + rY0 * vUX) then
      return .error s!"{side}.Spartan: inner sumcheck failed"
    let rHatW := MLE.liftPointMSB k r'Y
    let rHatE := MLE.liftPointMSB k rX
    let (beta, tr5) ← trOps.squeeze tr4' "batch_beta"
    let (rU, eBatch, tr6) ← romVerifySumcheckRounds trOps (fun p => #[p.c0, p.c2])
      UniPolyDeg2.eval "batch" proof.batchProof.polys 0 (proof.vW + beta * proof.vE)
      (Array.emptyWithCapacity k) tr5
    let tr6' := trOps.absorbScalarArray tr6 "batch_evals" #[proof.wU, proof.eU]
    if eBatch != proof.wU * EqPoly.eval rHatW rU + beta * proof.eU * EqPoly.eval rHatE rU then
      return .error s!"{side}.Spartan: batch sumcheck failed"
    let (alpha, tr7) ← trOps.squeeze tr6' "ipa_alpha"
    let cComb := SpartanCore.combineCommitments ops.ipaOps (ops.instCommW U) (ops.instCommE U) alpha
    romVerifyIPA ops.ipaOps trOps side deriveU? (ops.ckGensSize ck) (ckH ck)
      (commitChecked ck) tr7 cComb rU (proof.wU + alpha * proof.eU) proof.ipaProof
  else
    return .error s!"{side}.Spartan: empty rY"

/-- Initialize `ROTranscript` for `CompressedSNARK` matching `CompressedSNARK.initTranscript`. -/
def romInitCompressedTranscript {arity : Nat} (ppDigest : PPDigest) (numSteps : Nat)
    (z0 zi : Vector VestaFp arity)
    (rU1 : Pallas.RelaxedR1CSInstance) (rU2 : Vesta.RelaxedR1CSInstance)
    (l_u2 : Vesta.R1CSInstance) (nifsU2 : Vesta.NIFSProof)
    (ri1 : VestaFp) (ri2 : PallasFp) : ROTranscript :=
  ROTranscript.init "bellanova/nova/compressed_snark/v1"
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
    |>.absorbPallasArray "l_u2_x" l_u2.x
    |>.absorbVestaPoint "nifsU2_commT" nifsU2.commT
    |>.absorbVesta "ri1" ri1
    |>.absorbPallas "ri2" ri2

/-- Oracle-backed `CompressedSNARK.verify` over `Sha256ROSpec` (keeping native Poseidon for `nifsU2`).
The unified idealized protocol used across completeness, zero-knowledge, and knowledge soundness is
`romProveCompressedSNARKFull` / `romVerifyCompressedSNARKFull` over `NovaROSpec` (`D28`). -/
def romVerifyCompressedSNARK {arity : Nat} {UserH : Type}
    (pp : PublicParams arity UserH) (proof : CompressedSNARK arity)
    (numSteps : Nat) (z0 : Vector VestaFp arity) :
    OracleComp Sha256ROSpec Bool := do
  let .ok () := CompressedSNARK.validateIVCHeader pp.digest numSteps z0 proof.zi
    proof.rU1 proof.rU2 proof.l_u2 proof.ri1 proof.ri2 | return false
  if !proof.nifsU2.commT.isOnCurve then return false
  let .ok rU2' := Vesta.NIFS.verify pp.digest.primary proof.rU2 proof.l_u2 proof.nifsU2
    | return false
  let trBase := romInitCompressedTranscript pp.digest numSteps z0 proof.zi
    proof.rU1 proof.rU2 proof.l_u2 proof.nifsU2 proof.ri1 proof.ri2
  let trPrim := trBase.absorbU64 "curve_branch" 0
  let trSec := trBase.absorbU64 "curve_branch" 1
  let rn1 ← romVerifyRelaxedNIFS "Pallas" Pallas.relaxedNIFSOps vestaROTranscriptOps
    trPrim proof.rU1 proof.zkFoldPrimary
  let .ok (u1Star, trP1) := rn1 | return false
  let sp1 ← romVerifySpartan Pallas.RelaxedR1CSSNARK.ops vestaROTranscriptOps "Pallas"
    Pallas.IPA.deriveU? (·.h) BellaNova.Pallas.commitChecked
    pp.shapePrimary pp.ckPrimary trP1 u1Star proof.snarkPrimary
  let .ok _ := sp1 | return false
  let rn2 ← romVerifyRelaxedNIFS "Vesta" Vesta.relaxedNIFSOps pallasROTranscriptOps
    trSec rU2' proof.zkFoldSecondary
  let .ok (u2Star, trS1) := rn2 | return false
  let sp2 ← romVerifySpartan Vesta.RelaxedR1CSSNARK.ops pallasROTranscriptOps "Vesta"
    Vesta.IPA.deriveU? (·.h) BellaNova.Vesta.commitChecked
    pp.shapeSecondary pp.ckSecondary trS1 u2Star proof.snarkSecondary
  return sp2.isOk

/-- Full-ROM `CompressedSNARK` verifier in `OracleComp NovaROSpec` additionally querying
`VestaNIFSROSpec` for the off-circuit Secondary fold `nifsU2`. -/
def romVerifyCompressedSNARKFull {arity : Nat} {UserH : Type}
    (pp : PublicParams arity UserH) (proof : CompressedSNARK arity)
    (numSteps : Nat) (z0 : Vector VestaFp arity) :
    OracleComp NovaROSpec Bool := do
  let .ok () := CompressedSNARK.validateIVCHeader pp.digest numSteps z0 proof.zi
    proof.rU1 proof.rU2 proof.l_u2 proof.ri1 proof.ri2 | return false
  if !proof.nifsU2.commT.isOnCurve || proof.rU2.x.size != 2 || proof.l_u2.x.size != 2 then
    return false
  let inp2 := Vesta.toCycleNIFSInput pp.digest.primary proof.rU2 proof.l_u2 proof.nifsU2.commT
  let rFull2 ← liftM (VestaNIFSROSpec.query inp2 :
    OracleComp (PallasNIFSROSpec + VestaNIFSROSpec) VestaFp)
  let r2 := PallasFp.ofNat (rFull2.toNat % 2 ^ nifsChallBits)
  let rU2' := proof.rU2.fold proof.l_u2 proof.nifsU2.commT r2
  let trBase := romInitCompressedTranscript pp.digest numSteps z0 proof.zi
    proof.rU1 proof.rU2 proof.l_u2 proof.nifsU2 proof.ri1 proof.ri2
  let trPrim := trBase.absorbU64 "curve_branch" 0
  let trSec := trBase.absorbU64 "curve_branch" 1
  let checkBranches : OracleComp Sha256ROSpec Bool := do
    let rn1 ← romVerifyRelaxedNIFS "Pallas" Pallas.relaxedNIFSOps vestaROTranscriptOps
      trPrim proof.rU1 proof.zkFoldPrimary
    let .ok (u1Star, trP1) := rn1 | return false
    let sp1 ← romVerifySpartan Pallas.RelaxedR1CSSNARK.ops vestaROTranscriptOps "Pallas"
      Pallas.IPA.deriveU? (·.h) BellaNova.Pallas.commitChecked
      pp.shapePrimary pp.ckPrimary trP1 u1Star proof.snarkPrimary
    let .ok _ := sp1 | return false
    let rn2 ← romVerifyRelaxedNIFS "Vesta" Vesta.relaxedNIFSOps pallasROTranscriptOps
      trSec rU2' proof.zkFoldSecondary
    let .ok (u2Star, trS1) := rn2 | return false
    let sp2 ← romVerifySpartan Vesta.RelaxedR1CSSNARK.ops pallasROTranscriptOps "Vesta"
      Vesta.IPA.deriveU? (·.h) BellaNova.Vesta.commitChecked
      pp.shapeSecondary pp.ckSecondary trS1 u2Star proof.snarkSecondary
    return sp2.isOk
  liftM checkBranches

/-- Output-returning `Sha256ROSpec` `CompressedSNARK` verifier returning `some proof.zi` on
acceptance and `none` on rejection (`Finding 12`, `Finding 14`). -/
def romVerifyCompressedSNARKOut {arity : Nat} {UserH : Type}
    (pp : PublicParams arity UserH) (proof : CompressedSNARK arity)
    (numSteps : Nat) (z0 : Vector VestaFp arity) :
    OracleComp Sha256ROSpec (Option (Vector VestaFp arity)) := do
  let ok ← romVerifyCompressedSNARK pp proof numSteps z0
  pure (if ok then some proof.zi else none)

/-- Output-returning `NovaROSpec` `CompressedSNARK` verifier returning `some proof.zi` on acceptance. -/
def romVerifyCompressedSNARKFullOut {arity : Nat} {UserH : Type}
    (pp : PublicParams arity UserH) (proof : CompressedSNARK arity)
    (numSteps : Nat) (z0 : Vector VestaFp arity) :
    OracleComp NovaROSpec (Option (Vector VestaFp arity)) := do
  let ok ← romVerifyCompressedSNARKFull pp proof numSteps z0
  pure (if ok then some proof.zi else none)

/-! ## Section 2: Distributional Completeness (`I`, Deliverable 1) -/

/-- Oracle-backed Sumcheck round prover over `Sha256ROSpec`. -/
def romProveSumcheckRounds {F Affine P S : Type} [PrimeField F]
    (trOps : ROTranscriptOps F Affine)
    (roundPoly : S → Nat → P) (encodePoly : P → Array F) (bindState : S → F → S)
    (label : String) (numRounds j : Nat) (tr : ROTranscript) (state : S)
    (polys : Array P) (rs : Array F) :
    OracleComp Sha256ROSpec (Array P × Array F × S × ROTranscript) :=
  if _hj : j < numRounds then do
    let half := 2 ^ (numRounds - 1 - j)
    let p := roundPoly state half
    let rLabel := Sumcheck.roundLabel label j
    let tr1 := trOps.absorbScalarArray tr rLabel (encodePoly p)
    let (rj, tr2) ← trOps.squeeze tr1 rLabel
    romProveSumcheckRounds trOps roundPoly encodePoly bindState label numRounds (j + 1)
      tr2 (bindState state rj) (polys.push p) (rs.push rj)
  else
    pure (polys, rs, state, tr)
termination_by numRounds - j

/-- Oracle-backed `IPACore.proveRoundsLoop` over `Sha256ROSpec`. -/
def romProveIPARounds {Affine Jacobian Scalar : Type} [PrimeField Scalar]
    (ops : IPACurveOps Affine Jacobian Scalar) (trOps : ROTranscriptOps Scalar Affine)
    (uScaled ckH : Affine) (rand : IPARandomness Scalar) (k j : Nat)
    (tr : ROTranscript) (aCur bCur : Array Scalar) (gCur : Array Affine) (rACur : Scalar)
    (ls rs : Array Affine) :
    OracleComp Sha256ROSpec
      (Except String (Array Affine × Array Affine × Array Scalar × Array Scalar × Array Affine × Scalar × ROTranscript)) :=
  if _hj : j < k then do
    let half := aCur.size / 2
    if half == 0 || aCur.size != 2 * half || bCur.size != 2 * half || gCur.size != 2 * half then
      return .error "romProveIPARounds: invalid halving sizes"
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
    let (uj, tr3) ← trOps.squeezeNonZero tr2 "ipa_round"
    if uj == 0 then return .error "romProveIPARounds: zero challenge"
    let uInvj := uj⁻¹
    romProveIPARounds ops trOps uScaled ckH rand k (j + 1) tr3
      (IPACore.foldScalarHalves aL aR uj uInvj)
      (IPACore.foldScalarHalves bL bR uInvj uj)
      (IPACore.foldGenHalves ops gL gR uInvj uj)
      (rACur + (uj * uj) * rLj + (uInvj * uInvj) * rRj)
      (ls.push lj) (rs.push rj)
  else
    pure (.ok (ls, rs, aCur, bCur, gCur, rACur, tr))
termination_by k - j

/-- Oracle-backed `IPACore.proveWith` over `Sha256ROSpec`. -/
def romProveIPA {Affine Jacobian Scalar : Type} [PrimeField Scalar]
    (ops : IPACurveOps Affine Jacobian Scalar) (trOps : ROTranscriptOps Scalar Affine)
    (deriveU? : Option Affine) (gens : Array Affine) (ckH : Affine)
    (tr : ROTranscript) (C : Affine) (rPoint : Array Scalar) (vEval : Scalar)
    (a : Array Scalar) (rA : Scalar) (rand : IPARandomness Scalar) :
    OracleComp Sha256ROSpec (Except String (IPAProof Affine Scalar × ROTranscript)) := do
  let k := rPoint.size; let bigK := 2 ^ k
  let some U := deriveU? | return .error "romProveIPA: failed to derive U_ipa"
  if k == 0 || k > 62 || a.size != bigK || bigK > gens.size || !ops.affineIsOnCurve ckH then
    return .error "romProveIPA: invalid inputs"
  let tr4 := trOps.absorbScalar (trOps.absorbScalarArray
    (trOps.absorbPoint (trOps.absorbPoint tr "ipa_U" U) "ipa_C" C) "ipa_r" rPoint) "ipa_v" vEval
  let (w, tr5) ← trOps.squeezeNonZero tr4 "ipa_u_scale"
  if w == 0 then return .error "romProveIPA: zero w"
  let uScaled := ops.jacToAffine (ops.affineScalarMul U w)
  let rds ← romProveIPARounds ops trOps uScaled ckH rand k 0 tr5 a (EqPoly.evals rPoint)
    (gens.extract 0 bigK) rA (Array.emptyWithCapacity k) (Array.emptyWithCapacity k)
  let .ok (ls, rs, aFinal, bFinal, gFinal, rAFinal, tr6) := rds
    | return .error "romProveIPA: rounds failed"
  if ha : 0 < aFinal.size then
    if hb : 0 < bFinal.size then
      if hg : 0 < gFinal.size then
        let g0PlusB0U := ops.jacToAffine
          (ops.jacAdd (ops.affineToJac gFinal[0]) (ops.affineScalarMul uScaled bFinal[0]))
        let rSchnorr := ops.jacToAffine
          (ops.jacAdd (ops.affineScalarMul g0PlusB0U rand.schnorrD)
            (ops.affineScalarMul ckH rand.schnorrS))
        let tr7 := trOps.absorbPoint tr6 "ipa_schnorr" rSchnorr
        let (c, tr8) ← trOps.squeeze tr7 "ipa_schnorr"
        let ipaPrf : IPAProof Affine Scalar :=
          ⟨ls, rs, rSchnorr, c * aFinal[0] + rand.schnorrD, c * rAFinal + rand.schnorrS⟩
        return .ok (ipaPrf, tr8)
      else return .error "romProveIPA: empty gFinal"
    else return .error "romProveIPA: empty bFinal"
  else return .error "romProveIPA: empty aFinal"

/-- Oracle-backed `SpartanCore.proveWith` over `Sha256ROSpec`. -/
def romProveSpartan {Affine Jacobian Scalar CK Inst : Type}
    [PrimeField Scalar] [TranscriptField Scalar]
    (ops : SpartanOps Affine Jacobian Scalar CK Inst) (trOps : ROTranscriptOps Scalar Affine)
    (side : String) (deriveU? : Option Affine) (ckGens : CK → Array Affine) (ckH : CK → Affine)
    (shape : R1CSShape Scalar) (ck : CK) (tr : ROTranscript)
    (U : Inst) (W : RelaxedR1CSWitness Scalar) (ipaRand : IPARandomness Scalar) :
    OracleComp Sha256ROSpec (Except String (RelaxedR1CSSNARK Affine Scalar × ROTranscript)) := do
  let .ok () := SpartanCore.checkProveInputs ops side shape ck U W
    | return .error "romProveSpartan: invalid inputs"
  let u := ops.instU U; let x := ops.instX U
  let sX := shape.numRoundsX; let sY := shape.numRoundsY; let k := shape.numRoundsK
  let tr0 := trOps.absorbScalarArray (trOps.absorbScalar
    (trOps.absorbPoint (trOps.absorbPoint
      (ROTranscript.absorbU64 (ROTranscript.absorbU64
        (ROTranscript.absorbU64 tr "spartan_numCons" shape.numCons.toUInt64)
        "spartan_numAux" shape.numAux.toUInt64)
        "spartan_numPub" shape.numPub.toUInt64)
      "spartan_U_commW" (ops.instCommW U))
      "spartan_U_commE" (ops.instCommE U))
      "spartan_U_u" u) "spartan_U_x" x
  let (tau, tr1) ← trOps.squeezeArray tr0 "outer_tau" sX
  let abc := shape.mulVecABC (R1CSShape.assembleRelaxed W.W u x)
  let outerRound := fun (st : Array Scalar × Array Scalar × Array Scalar × Array Scalar × Array Scalar)
      (half : Nat) =>
    let (cq, ca, cb, cc, ce) := st
    let (y0, y1, y2, y3) := Sumcheck.outerRoundEvals cq ca cb cc ce u half 0 0 0 0 0
    UniPolyDeg3.fromEvals y0 y1 y2 y3
  let outerBind := fun (st : Array Scalar × Array Scalar × Array Scalar × Array Scalar × Array Scalar)
      (rj : Scalar) =>
    let (cq, ca, cb, cc, ce) := st
    (MLE.bindFirst cq rj, MLE.bindFirst ca rj, MLE.bindFirst cb rj,
     MLE.bindFirst cc rj, MLE.bindFirst ce rj)
  let (outerPolys, rX, (_, aF, bF, cF, eF), tr2) ← romProveSumcheckRounds trOps
    outerRound (fun p => #[p.c0, p.c2, p.c3]) outerBind "outer" sX 0 tr1
    (EqPoly.evals tau, MLE.padPow2Zero abc.1 shape.paddedCons,
     MLE.padPow2Zero abc.2.1 shape.paddedCons, MLE.padPow2Zero abc.2.2 shape.paddedCons,
     MLE.padPow2Zero W.E shape.paddedCons)
    (Array.emptyWithCapacity sX) (Array.emptyWithCapacity sX)
  let vA := aF.getD 0 0; let vB := bF.getD 0 0; let vC := cF.getD 0 0; let vE := eF.getD 0 0
  let tr2' := trOps.absorbScalarArray tr2 "outer_evals" #[vA, vB, vC, vE]
  let (rIn, tr3) ← trOps.squeeze tr2' "inner_r"
  let innerRound := fun (st : Array Scalar × Array Scalar) (half : Nat) =>
    let (y0, y1, y2) := Sumcheck.productRoundEvals st.1 st.2 half 0 0 0 0
    UniPolyDeg2.fromEvals y0 y1 y2
  let innerBind := fun (st : Array Scalar × Array Scalar) (rj : Scalar) =>
    (MLE.bindFirst st.1 rj, MLE.bindFirst st.2 rj)
  let (innerPolys, rY, _, tr4) ← romProveSumcheckRounds trOps
    innerRound (fun p => #[p.c0, p.c2]) innerBind "inner" sY 0 tr3
    (MLE.buildBoundMatrixRowComb shape (EqPoly.evals rX) rIn, MLE.assembleSplitZ shape W.W u x)
    (Array.emptyWithCapacity sY) (Array.emptyWithCapacity sY)
  let r'Y := rY.extract 1 rY.size
  let vW := MLE.eval (MLE.padPow2Zero W.W shape.paddedVarsHalf) r'Y
  let tr4' := trOps.absorbScalar tr4 "inner_vW" vW
  let (beta, tr5) ← trOps.squeeze tr4' "batch_beta"
  let wPadK := MLE.padPow2Zero W.W shape.ipaKeySize
  let ePadK := MLE.padPow2Zero W.E shape.ipaKeySize
  let batchRound := fun (st : Array Scalar × Array Scalar × Array Scalar × Array Scalar) (half : Nat) =>
    let (cw, ce, cbW, cbE) := st
    let (y0, y1, y2) := Sumcheck.batchRoundEvals cw ce cbW cbE beta half 0 0 0 0
    UniPolyDeg2.fromEvals y0 y1 y2
  let batchBind := fun (st : Array Scalar × Array Scalar × Array Scalar × Array Scalar) (rj : Scalar) =>
    let (cw, ce, cbW, cbE) := st
    (MLE.bindFirst cw rj, MLE.bindFirst ce rj, MLE.bindFirst cbW rj, MLE.bindFirst cbE rj)
  let (batchPolys, rU, (wF, eF', _, _), tr6) ← romProveSumcheckRounds trOps
    batchRound (fun p => #[p.c0, p.c2]) batchBind "batch" k 0 tr5
    (wPadK, ePadK, EqPoly.evals (MLE.liftPointMSB k r'Y), EqPoly.evals (MLE.liftPointMSB k rX))
    (Array.emptyWithCapacity k) (Array.emptyWithCapacity k)
  let wU := wF.getD 0 0; let eU := eF'.getD 0 0
  let tr6' := trOps.absorbScalarArray tr6 "batch_evals" #[wU, eU]
  let (alpha, tr7) ← trOps.squeeze tr6' "ipa_alpha"
  let cComb := SpartanCore.combineCommitments ops.ipaOps (ops.instCommW U) (ops.instCommE U) alpha
  let ipaRes ← romProveIPA ops.ipaOps trOps deriveU? (ckGens ck) (ckH ck) tr7 cComb rU
    (wU + alpha * eU) (vecAddScaled wPadK ePadK alpha) (W.rW + alpha * W.rE) ipaRand
  let .ok (ipaProof, tr8) := ipaRes | return .error "romProveSpartan: IPA failed"
  let spPrf : RelaxedR1CSSNARK Affine Scalar :=
    ⟨⟨outerPolys⟩, vA, vB, vC, vE, ⟨innerPolys⟩, vW, ⟨batchPolys⟩, wU, eU, ipaProof⟩
  return .ok (spPrf, tr8)

/-- Oracle-backed `RelaxedNIFSCore.prove` over `Sha256ROSpec`. -/
def romProveRelaxedNIFS {Scalar Affine Jacobian CK Inst : Type} [PrimeField Scalar]
    (ops : RelaxedNIFSOps Scalar Affine Jacobian CK Inst)
    (trOps : ROTranscriptOps Scalar Affine)
    (shape : R1CSShape Scalar) (ck : CK) (tr : ROTranscript)
    (U1 : Inst) (W1 : RelaxedR1CSWitness Scalar)
    (U2 : Inst) (W2 : RelaxedR1CSWitness Scalar) (rT : Scalar) :
    OracleComp Sha256ROSpec
      (Except String (RelaxedNIFSProof Inst Affine × Inst × RelaxedR1CSWitness Scalar × ROTranscript)) := do
  if !shape.isWellFormed || shape.minGenerators > ops.ckGensSize ck ||
      W1.W.size != shape.numAux || W1.E.size != shape.numCons ||
      W2.W.size != shape.numAux || W2.E.size != shape.numCons ||
      (ops.instX U1).size != shape.numPub || (ops.instX U2).size != shape.numPub then
    return .error "romProveRelaxedNIFS: invalid inputs"
  let u1Zero := ops.instU U1 == 0 && (ops.instX U1).all (· == 0) && W1.W.all (· == 0)
  let u2Zero := ops.instU U2 == 0 && (ops.instX U2).all (· == 0) && W2.W.all (· == 0)
  let tcRes : Except String (Array Scalar × Affine) :=
    if u1Zero || u2Zero then
      .ok (Array.replicate shape.numCons 0,
        if rT == 0 then ops.affineInf else ops.jacToAffine (ops.affineScalarMul (ops.ckH ck) rT))
    else do
      let z1 := R1CSShape.assembleRelaxed W1.W (ops.instU U1) (ops.instX U1)
      let z2 := R1CSShape.assembleRelaxed W2.W (ops.instU U2) (ops.instX U2)
      let T := ops.computeCrossTermFast shape (ops.instU U1) (ops.instU U2) z1 z2
      let commT ← ops.commitBlindedAffineChecked ck T rT
      pure (T, commT)
  let .ok (T, commT) := tcRes | return .error "romProveRelaxedNIFS: commitT failed"
  let tr9 := trOps.absorbPoint (trOps.absorbScalarArray (trOps.absorbScalar
    (trOps.absorbPoint (trOps.absorbPoint
      (trOps.absorbScalarArray (trOps.absorbScalar
        (trOps.absorbPoint (trOps.absorbPoint tr "rnifs_U1_commW" (ops.instCommW U1))
          "rnifs_U1_commE" (ops.instCommE U1)) "rnifs_U1_u" (ops.instU U1))
        "rnifs_U1_x" (ops.instX U1)) "rnifs_U2_commW" (ops.instCommW U2))
      "rnifs_U2_commE" (ops.instCommE U2)) "rnifs_U2_u" (ops.instU U2))
    "rnifs_U2_x" (ops.instX U2)) "rnifs_commT" commT
  let (rho, tr') ← trOps.squeezeNonZero tr9 "rnifs_rho"
  return .ok ({ U2 := U2, commT := commT }, RelaxedNIFSCore.foldInstance ops U1 U2 commT rho,
    RelaxedNIFSCore.foldWitness W1 W2 T rT rho, tr')

/-- Oracle-backed `CompressedSNARK.prove` over `Sha256ROSpec`. -/
def romProveCompressedSNARK {arity : Nat} {UserH : Type}
    (pp : PublicParams arity UserH) (recSnark : RecursiveSNARK arity)
    (rand : CompressRandomness) :
    OracleComp Sha256ROSpec (Except String (CompressedSNARK arity)) := do
  if !pp.isValidForCompression then return .error "romProveCompressedSNARK: invalid pp"
  let .ok () := CompressedSNARK.validateIVCHeader pp.digest recSnark.i recSnark.z0 recSnark.zi
    recSnark.rU1 recSnark.rU2 recSnark.l_u2 recSnark.ri1 recSnark.ri2
    | return .error "romProveCompressedSNARK: invalid IVC header"
  let .ok (nifsU2, rU2', rW2') := Vesta.NIFS.proveChecked pp.digest.primary pp.shapeSecondary
    pp.ckSecondary recSnark.rU2 recSnark.rW2 recSnark.l_u2 recSnark.l_w2 rand.rTnifsU2
    | return .error "romProveCompressedSNARK: Vesta.NIFS failed"
  let trBase := romInitCompressedTranscript pp.digest recSnark.i recSnark.z0 recSnark.zi
    recSnark.rU1 recSnark.rU2 recSnark.l_u2 nifsU2 recSnark.ri1 recSnark.ri2
  let trPrim := trBase.absorbU64 "curve_branch" 0
  let trSec := trBase.absorbU64 "curve_branch" 1
  let .ok (uRand1, wRand1) := Pallas.sampleRandomSatisfyingRelaxed pp.shapePrimary pp.ckPrimary rand.randPrim
    | return .error "romProveCompressedSNARK: Pallas sampleRandom failed"
  let rn1 ← romProveRelaxedNIFS Pallas.relaxedNIFSOps vestaROTranscriptOps
    pp.shapePrimary pp.ckPrimary trPrim recSnark.rU1 recSnark.rW1 uRand1 wRand1 rand.randPrim.rT
  let .ok (zkFoldPrimary, u1Star, w1Star, trP1) := rn1
    | return .error "romProveCompressedSNARK: Pallas RelaxedNIFS failed"
  let sp1 ← romProveSpartan Pallas.RelaxedR1CSSNARK.ops vestaROTranscriptOps "Pallas"
    Pallas.IPA.deriveU? (·.gens) (·.h) pp.shapePrimary pp.ckPrimary trP1 u1Star w1Star rand.ipaPrim
  let .ok (snarkPrimary, _) := sp1
    | return .error "romProveCompressedSNARK: Pallas Spartan failed"
  let .ok (uRand2, wRand2) := Vesta.sampleRandomSatisfyingRelaxed pp.shapeSecondary pp.ckSecondary rand.randSec
    | return .error "romProveCompressedSNARK: Vesta sampleRandom failed"
  let rn2 ← romProveRelaxedNIFS Vesta.relaxedNIFSOps pallasROTranscriptOps
    pp.shapeSecondary pp.ckSecondary trSec rU2' rW2' uRand2 wRand2 rand.randSec.rT
  let .ok (zkFoldSecondary, u2Star, w2Star, trS1) := rn2
    | return .error "romProveCompressedSNARK: Vesta RelaxedNIFS failed"
  let sp2 ← romProveSpartan Vesta.RelaxedR1CSSNARK.ops pallasROTranscriptOps "Vesta"
    Vesta.IPA.deriveU? (·.gens) (·.h) pp.shapeSecondary pp.ckSecondary trS1 u2Star w2Star rand.ipaSec
  let .ok (snarkSecondary, _) := sp2
    | return .error "romProveCompressedSNARK: Vesta Spartan failed"
  return .ok {
    rU1 := recSnark.rU1, rU2 := recSnark.rU2, l_u2 := recSnark.l_u2, nifsU2 := nifsU2,
    zkFoldPrimary := zkFoldPrimary, zkFoldSecondary := zkFoldSecondary,
    snarkPrimary := snarkPrimary, snarkSecondary := snarkSecondary,
    zi := recSnark.zi, ri1 := recSnark.ri1, ri2 := recSnark.ri2 }

/-- Full-ROM `CompressedSNARK.prove` over `NovaROSpec` (`D28`): queries `VestaNIFSROSpec` for the
off-circuit Secondary fold `nifsU2` and `Sha256ROSpec` for both compression branches, matching
`romVerifyCompressedSNARKFull` and agreeing bit-for-bit with `CompressedSNARK.prove` under
`concreteNovaROImpl`. -/
def romProveCompressedSNARKFull {arity : Nat} {UserH : Type}
    (pp : PublicParams arity UserH) (recSnark : RecursiveSNARK arity)
    (rand : CompressRandomness) :
    OracleComp NovaROSpec (Except String (CompressedSNARK arity)) := do
  if !pp.isValidForCompression then return .error "romProveCompressedSNARKFull: invalid pp"
  let .ok () := CompressedSNARK.validateIVCHeader pp.digest recSnark.i recSnark.z0 recSnark.zi
    recSnark.rU1 recSnark.rU2 recSnark.l_u2 recSnark.ri1 recSnark.ri2
    | return .error "romProveCompressedSNARKFull: invalid IVC header"
  if !pp.shapeSecondary.isWellFormed || pp.shapeSecondary.minGenerators > pp.ckSecondary.gens.size ||
      recSnark.rW2.W.size != pp.shapeSecondary.numAux ||
      recSnark.rW2.E.size != pp.shapeSecondary.numCons ||
      recSnark.l_w2.W.size != pp.shapeSecondary.numAux ||
      recSnark.rU2.x.size != pp.shapeSecondary.numPub ||
      recSnark.l_u2.x.size != pp.shapeSecondary.numPub ||
      recSnark.rU2.x.size != 2 || recSnark.l_u2.x.size != 2 then
    return .error "romProveCompressedSNARKFull: Vesta.NIFS preconditions failed"
  let .ok (T, commT) := Vesta.commitTChecked pp.shapeSecondary pp.ckSecondary
    recSnark.rU2 recSnark.rW2 recSnark.l_u2 recSnark.l_w2 rand.rTnifsU2
    | return .error "romProveCompressedSNARKFull: Vesta.NIFS commitT failed"
  let inp2 := Vesta.toCycleNIFSInput pp.digest.primary recSnark.rU2 recSnark.l_u2 commT
  let rFull2 ← liftM (VestaNIFSROSpec.query inp2 :
    OracleComp (PallasNIFSROSpec + VestaNIFSROSpec) VestaFp)
  let r2 := PallasFp.ofNat (rFull2.toNat % 2 ^ nifsChallBits)
  let .ok rU2' := recSnark.rU2.foldChecked recSnark.l_u2 commT r2
    | return .error "romProveCompressedSNARKFull: Vesta.NIFS foldChecked failed"
  let .ok rW2' := recSnark.rW2.foldChecked recSnark.l_w2 T rand.rTnifsU2 r2
    | return .error "romProveCompressedSNARKFull: Vesta.NIFS witness foldChecked failed"
  let nifsU2 : Vesta.NIFSProof := ⟨commT⟩
  let trBase := romInitCompressedTranscript pp.digest recSnark.i recSnark.z0 recSnark.zi
    recSnark.rU1 recSnark.rU2 recSnark.l_u2 nifsU2 recSnark.ri1 recSnark.ri2
  let trPrim := trBase.absorbU64 "curve_branch" 0
  let trSec := trBase.absorbU64 "curve_branch" 1
  let proveBranches : OracleComp Sha256ROSpec (Except String (CompressedSNARK arity)) := do
    let .ok (uRand1, wRand1) := Pallas.sampleRandomSatisfyingRelaxed pp.shapePrimary pp.ckPrimary rand.randPrim
      | return .error "romProveCompressedSNARKFull: Pallas sampleRandom failed"
    let rn1 ← romProveRelaxedNIFS Pallas.relaxedNIFSOps vestaROTranscriptOps
      pp.shapePrimary pp.ckPrimary trPrim recSnark.rU1 recSnark.rW1 uRand1 wRand1 rand.randPrim.rT
    let .ok (zkFoldPrimary, u1Star, w1Star, trP1) := rn1
      | return .error "romProveCompressedSNARKFull: Pallas RelaxedNIFS failed"
    let sp1 ← romProveSpartan Pallas.RelaxedR1CSSNARK.ops vestaROTranscriptOps "Pallas"
      Pallas.IPA.deriveU? (·.gens) (·.h) pp.shapePrimary pp.ckPrimary trP1 u1Star w1Star rand.ipaPrim
    let .ok (snarkPrimary, _) := sp1
      | return .error "romProveCompressedSNARKFull: Pallas Spartan failed"
    let .ok (uRand2, wRand2) := Vesta.sampleRandomSatisfyingRelaxed pp.shapeSecondary pp.ckSecondary rand.randSec
      | return .error "romProveCompressedSNARKFull: Vesta sampleRandom failed"
    let rn2 ← romProveRelaxedNIFS Vesta.relaxedNIFSOps pallasROTranscriptOps
      pp.shapeSecondary pp.ckSecondary trSec rU2' rW2' uRand2 wRand2 rand.randSec.rT
    let .ok (zkFoldSecondary, u2Star, w2Star, trS1) := rn2
      | return .error "romProveCompressedSNARKFull: Vesta RelaxedNIFS failed"
    let sp2 ← romProveSpartan Vesta.RelaxedR1CSSNARK.ops pallasROTranscriptOps "Vesta"
      Vesta.IPA.deriveU? (·.gens) (·.h) pp.shapeSecondary pp.ckSecondary trS1 u2Star w2Star rand.ipaSec
    let .ok (snarkSecondary, _) := sp2
      | return .error "romProveCompressedSNARKFull: Vesta Spartan failed"
    return .ok {
      rU1 := recSnark.rU1, rU2 := recSnark.rU2, l_u2 := recSnark.l_u2, nifsU2 := nifsU2,
      zkFoldPrimary := zkFoldPrimary, zkFoldSecondary := zkFoldSecondary,
      snarkPrimary := snarkPrimary, snarkSecondary := snarkSecondary,
      zi := recSnark.zi, ri1 := recSnark.ri1, ri2 := recSnark.ri2 }
  liftM proveBranches

/-- Total number of `ByteTranscript` scalar squeezes executed during `CompressedSNARK` proving /
verification (`rnifs_rho` + `outer_tau` + 3 Sumchecks + `ipa_alpha` + `w` + `k` IPA rounds + `c`
across both Primary and Secondary branches). -/
def compressedSNARKTranscriptSqueezes {arity : Nat} {UserH : Type}
    (pp : PublicParams arity UserH) : Nat :=
  let branchSqueezes {F : Type} (s : R1CSShape F) : Nat :=
    1 + s.numRoundsX + s.numRoundsX + 1 + s.numRoundsY + 1 + s.numRoundsK + 1 +
      (1 + s.numRoundsK + 1)
  branchSqueezes pp.shapePrimary + branchSqueezes pp.shapeSecondary

/-- Sample `n` `BlindingSchedule`s sequentially from a single `ROSeededRNG` over `Sha256ROSpec`. -/
def sampleROBlindingVec :
    (n : Nat) → ROSeededRNG → OracleComp Sha256ROSpec (Vector BlindingSchedule n × ROSeededRNG)
  | 0, rng => pure (#v[], rng)
  | m + 1, rng => do
      let (prefixVec, rng') ← sampleROBlindingVec m rng
      let (b, rng'') ← rng'.sampleBlindingSchedule
      pure (prefixVec.push b, rng'')

/-- Exact serialized byte length of one `RelaxedR1CSSNARK` branch (`341 + 96 s_x + 64 s_y + 130 k`). -/
def snarkBranchByteSize {F : Type} (s : R1CSShape F) : Nat :=
  341 + 96 * s.numRoundsX + 64 * s.numRoundsY + 130 * s.numRoundsK

/-- Exact serialized byte length of a verified `CompressedSNARK arity` under `"BNVACS01"` (`D83`):
`O(arity + log |circuit|)` and **strictly independent of `numSteps`**! -/
def compressedSNARKByteSize {arity : Nat} {UserH : Type} (pp : PublicParams arity UserH) : Nat :=
  940 + 32 * arity + snarkBranchByteSize pp.shapePrimary + snarkBranchByteSize pp.shapeSecondary

/-- Non-zero coefficient vector witnessing a discrete-log relation without referencing `G`. -/
abbrev NonZeroCoeffs (ι F : Type) [Zero F] : Type :=
  { coeffs : ι → F // coeffs ≠ 0 }

/-- Build a non-zero coefficient difference on `Option (Fin n)` from two distinct openings
`(v₁, r₁) ≠ (v₂, r₂)` in `F` (group-free computable analogue of `VectorPedersen.openingDifference`). -/
def pedersenOpeningDiff {F : Type} [FieldModel F] (n : Nat)
    (v₁ v₂ : Array F) (r₁ r₂ : F) : Option (Fin n) → F
  | none => r₁ - r₂
  | some i => v₁.getD i.val 0 - v₂.getD i.val 0

/-- Concrete `(wLen, eLen)`-parameterized `SatRelaxedAt` on `Pallas` (`VestaFp` scalars). -/
abbrev pallasSatRelaxedAt (wLen eLen : Nat) (shape : R1CSShape VestaFp)
    (ck : BellaNova.Pallas.GeneratorParams) (U : Pallas.RelaxedR1CSInstance)
    (W : RelaxedR1CSWitness VestaFp) : Prop :=
  CommitmentModel.SatRelaxedAt
    (F := VestaFp) (Comm := BellaNova.Pallas.Affine) (Jac := BellaNova.Pallas.Jacobian)
    (CK := BellaNova.Pallas.GeneratorParams) (StdInst := Pallas.R1CSInstance)
    (RelInst := Pallas.RelaxedR1CSInstance) (G := Pallas.PallasCurve)
    wLen eLen shape ck U W

/-- Concrete `wLen`-parameterized `SatAt` on `Pallas` (`VestaFp` scalars). -/
abbrev pallasSatAt (wLen : Nat) (shape : R1CSShape VestaFp)
    (ck : BellaNova.Pallas.GeneratorParams) (u : Pallas.R1CSInstance)
    (w : R1CSWitness VestaFp) : Prop :=
  CommitmentModel.SatAt
    (F := VestaFp) (Comm := BellaNova.Pallas.Affine) (Jac := BellaNova.Pallas.Jacobian)
    (CK := BellaNova.Pallas.GeneratorParams) (StdInst := Pallas.R1CSInstance)
    (RelInst := Pallas.RelaxedR1CSInstance) (G := Pallas.PallasCurve)
    wLen shape ck u w

/-- Concrete `(wLen, eLen)`-parameterized `SatRelaxedAt` on `Vesta` (`PallasFp` scalars). -/
abbrev vestaSatRelaxedAt (wLen eLen : Nat) (shape : R1CSShape PallasFp)
    (ck : BellaNova.Vesta.GeneratorParams) (U : Vesta.RelaxedR1CSInstance)
    (W : RelaxedR1CSWitness PallasFp) : Prop :=
  CommitmentModel.SatRelaxedAt
    (F := PallasFp) (Comm := BellaNova.Vesta.Affine) (Jac := BellaNova.Vesta.Jacobian)
    (CK := BellaNova.Vesta.GeneratorParams) (StdInst := Vesta.R1CSInstance)
    (RelInst := Vesta.RelaxedR1CSInstance) (G := Vesta.VestaCurve)
    wLen eLen shape ck U W

/-- Concrete `wLen`-parameterized `SatAt` on `Vesta` (`PallasFp` scalars). -/
abbrev vestaSatAt (wLen : Nat) (shape : R1CSShape PallasFp)
    (ck : BellaNova.Vesta.GeneratorParams) (u : Vesta.R1CSInstance)
    (w : R1CSWitness PallasFp) : Prop :=
  CommitmentModel.SatAt
    (F := PallasFp) (Comm := BellaNova.Vesta.Affine) (Jac := BellaNova.Vesta.Jacobian)
    (CK := BellaNova.Vesta.GeneratorParams) (StdInst := Vesta.R1CSInstance)
    (RelInst := Vesta.RelaxedR1CSInstance) (G := Vesta.VestaCurve)
    wLen shape ck u w

end BellaNova.Nova.Protocol

end
