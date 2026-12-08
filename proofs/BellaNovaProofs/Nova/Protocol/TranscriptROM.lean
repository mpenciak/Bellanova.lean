module

public import BellaNovaProofs.Nova.Protocol.Defs

/-!
# Transcript Framing Injectivity, RNG Refinement, Runtime Anchors, & Wire Codec (`I3a`)

Wave `I3a` specification and proofs: `ByteTranscript` & SAFE `IOPattern` domain separation and
duplex-sponge injectivity modulo reachable capacity-lane collision, `< (1 / 2) ^ 1024`
rejection-sampling TV bounds, state-preserving `SeededRNG` refinement, concrete SHA-256
prover/verifier refinement anchors, and `"BNVACS01"` succinct byte-size and canonical wire codec.
-/

@[expose] public section

namespace BellaNova.Nova.Protocol

open BellaNova BellaNova.Nova OracleComp OracleSpec
open scoped ENNReal


/-! ### Top-Level Theorems — Pillar 4: Transcript & RNG Oracle Refinement (`D20`) -/

/-- **Domain-tag disjointness & prefix-freeness (`D20` item 1)**: all SHA-256 domain separation
tags in `novaSha256DomainTags` are pairwise distinct, strictly non-empty, and prefix-free as UTF-8
byte arrays, and Primary/Secondary branch forks (`absorbU64 "curve_branch" 0` vs. `1`) are distinct. -/
theorem novaSha256DomainTags_prefixFree_disjoint :
    novaSha256DomainTags.Nodup ∧
    (∀ t ∈ novaSha256DomainTags, 0 < t.toUTF8.size) ∧
    (∀ t₁ ∈ novaSha256DomainTags, ∀ t₂ ∈ novaSha256DomainTags,
      t₁.toUTF8.data.toList <+: t₂.toUTF8.data.toList → t₁ = t₂) ∧
    (TranscriptItem.u64 "curve_branch" 0).encodeBytes ≠
      (TranscriptItem.u64 "curve_branch" 1).encodeBytes := by
  sorry

/-- **Prefix-free byte-framing injectivity of `ByteTranscript` segments (`D20` item 1)**:
for any two well-formed `TranscriptSegment`s, if one encoded byte stream is a prefix of the other,
the two segments are identical. -/
theorem byteTranscript_segment_prefixFree_injective
    (seg₁ seg₂ : TranscriptSegment)
    (hwf₁ : seg₁.WellFormed) (hwf₂ : seg₂.WellFormed)
    (hpref : seg₁.encodeBytes.data.toList <+: seg₂.encodeBytes.data.toList) :
    seg₁ = seg₂ := by
  sorry

/-- **Streaming-to-byte-array refinement of `ByteTranscript.ratchet` (`D20` item 1)**:
for any well-formed `TranscriptSegment` (covering both `.init ds` and post-ratchet
`.ratcheted prevSeed` headers), running `SegmentHeader.initTranscript` + `TranscriptItem.applyState`
+ `ratchet` produces both the exact SHA-256 digest `Sha256.hash seg.encodeBytes` and the exact
post-ratchet continuation state `expandSeedBase transcriptRatchetDomainTag ...` whenever
`seg.encodeBytes.size < 2^61`. -/
theorem byteTranscript_ratchet_eq_hashBytes (seg : TranscriptSegment)
    (hwf : seg.WellFormed)
    (hlen : seg.encodeBytes.size < 2 ^ 61) :
    let tr0 := seg.header.initTranscript
    let st := seg.items.foldl TranscriptItem.applyState tr0.state
    let rOut := ByteTranscript.ratchet ⟨st⟩ seg.ratchetLabel
    rOut.1 = Sha256.hash seg.encodeBytes ∧
      rOut.2.state = expandSeedBase transcriptRatchetDomainTag (Sha256.hash seg.encodeBytes) := by
  sorry

/-- **SAFE `IOPattern` capacity-tag injectivity across Nova protocols (`D10`, `D20` item 1)**:
across all valid single-round `[.absorb n, .squeeze 1]` patterns (`0 < n < 2^31`) and all registered
protocol separators in `DomainTag.protocolDomainSeps` (`"NIFS"`, `"NCYC"`, `"IVCS"`, `"PPDG"`,
`"SPNG"`), the 128-bit SAFE capacity tag `DomainTag.ioPatternTag [.absorb n, .squeeze 1] sep` is
strictly `< 2^128` and injective in `(n, sep)` (both in `Nat` and when cast into any `[FieldModel F]`
with `2 ^ 128 < FieldModel.modulus F`, including `PallasFp` and `VestaFp`). -/
theorem safe_novaIOPattern_tag_injective
    {F : Type} [FieldModel F] (hMod : 2 ^ 128 < FieldModel.modulus F)
    {n₁ n₂ : Nat} {sep₁ sep₂ : UInt32}
    (hn₁ : 0 < n₁ ∧ n₁ < DomainTag.SpongeOp.countBound)
    (hn₂ : 0 < n₂ ∧ n₂ < DomainTag.SpongeOp.countBound)
    (hsep₁ : sep₁ ∈ DomainTag.protocolDomainSeps.map Prod.snd)
    (hsep₂ : sep₂ ∈ DomainTag.protocolDomainSeps.map Prod.snd)
    (heq : ((DomainTag.ioPatternTag [.absorb n₁, .squeeze 1] sep₁ : Nat) : F) =
           ((DomainTag.ioPatternTag [.absorb n₂, .squeeze 1] sep₂ : Nat) : F)) :
    n₁ = n₂ ∧ sep₁ = sep₂ := by
  sorry

/-- Sponge states fed to `perm` while absorbing `xs` from `st`, in order (one entry per
permutation call made by `BellaNova.Transcript.absorbFieldsWith`). -/
def absorbPermInputs {F : Type} [FieldModel F] {rate : Nat} (hr : 0 < rate)
    (perm : Vector F (rate + 1) → Vector F (rate + 1)) :
    TranscriptState rate F → List F → List (Vector F (rate + 1))
  | _, [] => []
  | st, x :: xs =>
      (if st.squeezing || decide (rate ≤ st.pos) then [st.state] else []) ++
        absorbPermInputs hr perm (BellaNova.Transcript.absorbFieldWith hr perm st x) xs

/-- **Duplex-sponge absorption injectivity modulo a trace-derived capacity-lane collision (`D10`,
`D20` item 1)**: in any width-`(rate + 1)` additive duplex sponge (`0 < rate`), if two equal-length
absorption streams `(pat₁, sep₁, xs)` and `(pat₂, sep₂, ys)` yield equal sponge state vectors after
`absorbFieldsWith`, then either the initial capacity-lane tags AND absorbed field-element lists are
identical, or the two absorptions themselves contain a capacity-lane collision: distinct states
`u ≠ v`, with `u` fed to `nativePerm` while absorbing `xs` and `v` while absorbing `ys`
(`absorbPermInputs`), such that `(nativePerm u)[0] = (nativePerm v)[0]`.

The colliding pair is drawn from the two computations, never from the whole state space: an
arbitrary capacity-lane collision exists for every `nativePerm` by counting (`|F|^(rate+1)` inputs,
`|F|` lane values) and would make the statement vacuous. No injectivity of `nativePerm` is assumed
(a full-state collision is in particular a capacity-lane collision). That reachable-state
collisions are infeasible is the sponge's ideal-permutation security claim (`≈ q² / |F|` for `q`
permutation calls); it is an assumption about Poseidon, not derived here. -/
theorem safe_sponge_absorb_injective_or_capacityCollision
    {F : Type} [FieldModel F] {rate : Nat} (hr : 0 < rate)
    (nativePerm : Vector F (rate + 1) → Vector F (rate + 1))
    (pat₁ pat₂ : DomainTag.IOPattern) (sep₁ sep₂ : UInt32)
    (xs ys : List F) (hlen : xs.length = ys.length)
    (heq : (BellaNova.Transcript.absorbFieldsWith hr nativePerm
              (BellaNova.Transcript.initPattern (F := F) (rate := rate) pat₁ sep₁) xs).state =
           (BellaNova.Transcript.absorbFieldsWith hr nativePerm
              (BellaNova.Transcript.initPattern (F := F) (rate := rate) pat₂ sep₂) ys).state) :
    (((DomainTag.ioPatternTag pat₁ sep₁ : Nat) : F) =
       ((DomainTag.ioPatternTag pat₂ sep₂ : Nat) : F) ∧ xs = ys) ∨
      ∃ u ∈ absorbPermInputs hr nativePerm
          (BellaNova.Transcript.initPattern (F := F) (rate := rate) pat₁ sep₁) xs,
        ∃ v ∈ absorbPermInputs hr nativePerm
            (BellaNova.Transcript.initPattern (F := F) (rate := rate) pat₂ sep₂) ys,
          u ≠ v ∧ (nativePerm u)[0]'(by omega) = (nativePerm v)[0]'(by omega) := by
  sorry

/-- **Single-squeeze `VestaFp` counter rejection-sampling TV bound (`< 2⁻¹⁰²⁴`, `D20` item 1)**. -/
theorem sampleFromBase_vesta_tvDist_lt (domainTag : String) (seed : Digest32) (initCtr : UInt64)
    (hnoWrap : initCtr.toNat + transcriptSqueezeMaxAttempts ≤ UInt64.size) :
    discreteETVDist
      (Prod.fst <$> (simulateQ Sha256ROSpec.randomOracle
        (romSampleFromBase Pasta.qLimbs vestaOfCanonicalLimbs4 VestaFp.zero
          false domainTag seed initCtr transcriptSqueezeMaxAttempts)).run' ∅)
      ($ᵗ VestaFp) < squeezeTailBound := by
  sorry

/-- **Single-squeeze `PallasFp` counter rejection-sampling TV bound (`< 2⁻¹⁰²⁴`, `D20` item 1)**. -/
theorem sampleFromBase_pallas_tvDist_lt (domainTag : String) (seed : Digest32) (initCtr : UInt64)
    (hnoWrap : initCtr.toNat + transcriptSqueezeMaxAttempts ≤ UInt64.size) :
    discreteETVDist
      (Prod.fst <$> (simulateQ Sha256ROSpec.randomOracle
        (romSampleFromBase Pasta.pLimbs pallasOfCanonicalLimbs4 PallasFp.zero
          false domainTag seed initCtr transcriptSqueezeMaxAttempts)).run' ∅)
      ($ᵗ PallasFp) < squeezeTailBound := by
  sorry

/-- **Non-zero `VestaFpˣ` counter rejection-sampling TV bound (`< 2⁻¹⁰²⁴`, `D20` item 1)**. -/
theorem sampleFromBase_vestaUnits_tvDist_lt (domainTag : String) (seed : Digest32) (initCtr : UInt64)
    (hnoWrap : initCtr.toNat + transcriptSqueezeMaxAttempts ≤ UInt64.size) :
    discreteETVDist
      (Prod.fst <$> (simulateQ Sha256ROSpec.randomOracle
        (romSampleFromBase Pasta.qLimbs vestaOfCanonicalLimbs4 VestaFp.one
          true domainTag seed initCtr transcriptSqueezeMaxAttempts)).run' ∅)
      (Units.val <$> ($ᵗ VestaFpˣ)) < squeezeTailBound := by
  sorry

/-- **Non-zero `PallasFpˣ` counter rejection-sampling TV bound (`< 2⁻¹⁰²⁴`, `D20` item 1)**. -/
theorem sampleFromBase_pallasUnits_tvDist_lt (domainTag : String) (seed : Digest32) (initCtr : UInt64)
    (hnoWrap : initCtr.toNat + transcriptSqueezeMaxAttempts ≤ UInt64.size) :
    discreteETVDist
      (Prod.fst <$> (simulateQ Sha256ROSpec.randomOracle
        (romSampleFromBase Pasta.pLimbs pallasOfCanonicalLimbs4 PallasFp.one
          true domainTag seed initCtr transcriptSqueezeMaxAttempts)).run' ∅)
      (Units.val <$> ($ᵗ PallasFpˣ)) < squeezeTailBound := by
  sorry

/-- **Sequential array rejection-sampling TV bound (`≤ n · 2⁻¹⁰²⁴`, `D20` item 1)**:
`romSampleArrayFromBase` over `n` elements stays within `n * squeezeTailBound` of `$ᵗ (Vector F n)`
whenever `initCtr + n * 1024 ≤ 2^64` (so counter increments never wrap modulo `2^64`). -/
theorem sampleArrayFromBase_vesta_tvDist_le (domainTag : String) (seed : Digest32)
    (initCtr : UInt64) (n : Nat)
    (hnoWrap : initCtr.toNat + n * transcriptSqueezeMaxAttempts ≤ UInt64.size) :
    discreteETVDist
      (Prod.fst <$> (simulateQ Sha256ROSpec.randomOracle
        (romSampleArrayFromBase Pasta.qLimbs vestaOfCanonicalLimbs4 VestaFp.zero
          domainTag seed initCtr n)).run' ∅)
      (Vector.toArray <$> ($ᵗ (Vector VestaFp n))) ≤ (n : ℝ≥0∞) * squeezeTailBound := by
  sorry

/-- **Sequential `PallasFp` array rejection-sampling TV bound (`≤ n · 2⁻¹⁰²⁴`, `D20` item 1)**. -/
theorem sampleArrayFromBase_pallas_tvDist_le (domainTag : String) (seed : Digest32)
    (initCtr : UInt64) (n : Nat)
    (hnoWrap : initCtr.toNat + n * transcriptSqueezeMaxAttempts ≤ UInt64.size) :
    discreteETVDist
      (Prod.fst <$> (simulateQ Sha256ROSpec.randomOracle
        (romSampleArrayFromBase Pasta.pLimbs pallasOfCanonicalLimbs4 PallasFp.zero
          domainTag seed initCtr n)).run' ∅)
      (Vector.toArray <$> ($ᵗ (Vector PallasFp n))) ≤ (n : ℝ≥0∞) * squeezeTailBound := by
  sorry

/-- **`SeededRNG` state-preserving ideal-sampling refinement for `BlindingSchedule.sample` (`D20` item 2)**:
1. Instantiating `Sha256ROSpec` with `concreteSha256Impl` refines both the sampled `BlindingSchedule`
   AND the updated `SeededRNG` counter/seed state (`toSeededRNG`), enabling non-overlapping
   multi-step sequential composition;
2. From any `freshSeed` and starting counter `initCtr` with `initCtr + 6 * 1024 < 2^64`,
   `ROSeededRNG.sampleBlindingSchedule` stays within `6 * 2⁻¹⁰²⁴` TV distance of
   `BlindingSchedule.uniform` and advances `counter` within `[initCtr, initCtr + 6 * 1024]`.

The bound on `initCtr` is **strict**: the sampler increments the 64-bit counter after every
attempt, including a rejected one, so at `initCtr + 6 * 1024 = 2^64` the all-rejection run wraps
the successor counter to `0` and the monotonicity claim would be false. (The value-only lemmas
above only read counters `initCtr, …, initCtr + 1023` and may keep `≤`.) -/
theorem seededRNG_blindingSchedule_refinement (rawSeed : ByteArray)
    (hlen : seededRngSeedDomainTag.toUTF8.size + rawSeed.size < 2 ^ 61) :
    ((simulateQ concreteSha256Impl do
        let rng ← ROSeededRNG.ofSeed rawSeed
        let (b, rng') ← rng.sampleBlindingSchedule
        pure (b, rng'.toSeededRNG)) : BlindingSchedule × SeededRNG) =
      BlindingSchedule.sample (SeededRNG.ofSeed rawSeed) ∧
    ∀ (freshSeed : Digest32) (initCtr : UInt64),
      initCtr.toNat + 6 * transcriptSqueezeMaxAttempts < UInt64.size →
      (∀ p ∈ support ((simulateQ Sha256ROSpec.randomOracle
          (ROSeededRNG.sampleBlindingSchedule ⟨freshSeed, initCtr⟩)).run' ∅),
        p.2.seed = freshSeed ∧
        initCtr.toNat ≤ p.2.counter.toNat ∧
        p.2.counter.toNat ≤ initCtr.toNat + 6 * transcriptSqueezeMaxAttempts) ∧
      discreteETVDist
        (Prod.fst <$> (simulateQ Sha256ROSpec.randomOracle
          (ROSeededRNG.sampleBlindingSchedule ⟨freshSeed, initCtr⟩)).run' ∅)
        BlindingSchedule.uniform ≤ 6 * squeezeTailBound := by
  sorry

/-- **`SeededRNG` state-preserving ideal-sampling refinement for `CompressRandomness.sample` (`D20` item 2)**:
refines both the sampled `CompressRandomness` AND the successor `SeededRNG` state under
`concreteSha256Impl`, and bounds the SHA-256 ROM TV distance from `CompressRandomness.uniform`
from any `initCtr` with `initCtr + compressRandomnessScalarCount * 1024 < 2^64` (strict, so that
the successor counter cannot wrap; see `seededRNG_blindingSchedule_refinement`). -/
theorem seededRNG_compressRandomness_refinement (rawSeed : ByteArray)
    (shapePrim : R1CSShape VestaFp) (shapeSec : R1CSShape PallasFp)
    (hlen : seededRngSeedDomainTag.toUTF8.size + rawSeed.size < 2 ^ 61) :
    ((simulateQ concreteSha256Impl do
        let rng ← ROSeededRNG.ofSeed rawSeed
        let (cr, rng') ← rng.sampleCompressRandomness shapePrim shapeSec
        pure (cr, rng'.toSeededRNG)) : CompressRandomness × SeededRNG) =
      CompressRandomness.sample (SeededRNG.ofSeed rawSeed) shapePrim shapeSec ∧
    ∀ (freshSeed : Digest32) (initCtr : UInt64),
      initCtr.toNat + compressRandomnessScalarCount shapePrim shapeSec *
        transcriptSqueezeMaxAttempts < UInt64.size →
      (∀ p ∈ support ((simulateQ Sha256ROSpec.randomOracle
          (ROSeededRNG.sampleCompressRandomness ⟨freshSeed, initCtr⟩ shapePrim shapeSec)).run' ∅),
        p.2.seed = freshSeed ∧
        initCtr.toNat ≤ p.2.counter.toNat ∧
        p.2.counter.toNat ≤ initCtr.toNat +
          compressRandomnessScalarCount shapePrim shapeSec * transcriptSqueezeMaxAttempts) ∧
      discreteETVDist
        (Prod.fst <$> (simulateQ Sha256ROSpec.randomOracle
          (ROSeededRNG.sampleCompressRandomness ⟨freshSeed, initCtr⟩ shapePrim shapeSec)).run' ∅)
        (CompressRandomness.uniform shapePrim shapeSec) ≤
          (compressRandomnessScalarCount shapePrim shapeSec : ℝ≥0∞) * squeezeTailBound := by
  sorry

/-- **Exact executable output refinement of `romVerifyCompressedSNARKOut` (`D20` item 1)**:
instantiating `Sha256ROSpec` with `concreteSha256Impl` (and `NovaROSpec` with `concreteNovaROImpl`)
agrees identically with `(BellaNova.Nova.CompressedSNARK.verify pp proof numSteps z0).toOption`
(preserving both acceptance/rejection AND the verified output state `Vector VestaFp arity`). -/
theorem romVerifyCompressedSNARK_eq_runtime {arity : Nat} {UserH : Type}
    (pp : PublicParams arity UserH) (proof : CompressedSNARK arity)
    (numSteps : Nat) (z0 : Vector VestaFp arity)
    (harity : arity < 2 ^ 32) :
    ((simulateQ concreteSha256Impl (romVerifyCompressedSNARKOut pp proof numSteps z0) :
        Id (Option (Vector VestaFp arity))) =
      (CompressedSNARK.verify pp proof numSteps z0).toOption) ∧
    ((simulateQ concreteNovaROImpl (romVerifyCompressedSNARKFullOut pp proof numSteps z0) :
        Id (Option (Vector VestaFp arity))) =
      (CompressedSNARK.verify pp proof numSteps z0).toOption) := by
  sorry

/-- **Executable `.toOption` refinement of `romProveCompressedSNARK` & `romProveCompressedSNARKFull`
(`D20` item 1, `D28`, `Finding 14`)**: instantiating `Sha256ROSpec` with `concreteSha256Impl` (and
`NovaROSpec` with `concreteNovaROImpl`) produces the exact same `Option (CompressedSNARK arity)`
result (succeeding with the identical proof or failing on the exact same inputs) as
`BellaNova.Nova.CompressedSNARK.prove` whenever `arity < 2 ^ 32`. -/
theorem romProveCompressedSNARK_eq_runtime {arity : Nat} {UserH : Type}
    (pp : PublicParams arity UserH) (recSnark : RecursiveSNARK arity) (rand : CompressRandomness)
    (harity : arity < 2 ^ 32) :
    ((simulateQ concreteSha256Impl (romProveCompressedSNARK pp recSnark rand) :
        Id (Except String (CompressedSNARK arity))).toOption =
      (CompressedSNARK.prove pp recSnark rand).toOption) ∧
    ((simulateQ concreteNovaROImpl (romProveCompressedSNARKFull pp recSnark rand) :
        Id (Except String (CompressedSNARK arity))).toOption =
      (CompressedSNARK.prove pp recSnark rand).toOption) := by
  sorry

/-- **Succinctness of `CompressedSNARK.toBytes` (`D83`)**:
every `proof` accepted by `CompressedSNARK.verify pp proof numSteps z0` serializes to
**exact** byte length `compressedSNARKByteSize pp = O(arity + log |circuit|)`, with **zero**
growth in the IVC step count `numSteps`. -/
theorem compressedSNARK_succinct_byteSize {arity : Nat} {UserH : Type}
    (pp : PublicParams arity UserH) (proof : CompressedSNARK arity)
    (numSteps : Nat) (z0 : Vector VestaFp arity)
    (hVer : (CompressedSNARK.verify pp proof numSteps z0).isOk = true) :
    proof.toBytes.size = compressedSNARKByteSize pp := by
  sorry

/-- **Canonical Round-Trip & Unique Encoding of the `"BNVACS01"` Wire Codec (`D83`)**:
whenever `arity < 2 ^ 32`:
1. Every `proof` accepted by `CompressedSNARK.verifyChecked` (and hence every honestly generated
   `CompressedSNARK.prove` output under `ValidNovaCompressionGenerators`) round-trips losslessly
   through `CompressedSNARK.ofBytes arity proof.toBytes = .ok proof`;
2. `CompressedSNARK.ofBytes` is **strictly canonical**: any byte buffer `bytes` accepted by
   `ofBytes` re-encodes to the **exact** same byte sequence (`proof.toBytes = bytes`), so a proof
   has exactly one accepted encoding.

This is encoding malleability only. It is not proof non-malleability (simulation extractability):
nothing here prevents an adversary who sees a proof from deriving a *different* valid proof, for
the same or a related statement. -/
theorem compressedSNARK_wireCodec_roundTrip_and_canonical {arity : Nat} {UserH : Type}
    (harity : arity < 2 ^ 32) :
    (∀ (pp : PublicParams arity UserH) (proof : CompressedSNARK arity)
       (numSteps : Nat) (z0 : Vector VestaFp arity),
      (CompressedSNARK.verifyChecked pp proof numSteps z0).isOk = true →
      CompressedSNARK.ofBytes arity proof.toBytes = .ok proof) ∧
    (∀ (bytes : ByteArray) (proof : CompressedSNARK arity),
      CompressedSNARK.ofBytes arity bytes = .ok proof →
      proof.toBytes = bytes) := by
  sorry

end BellaNova.Nova.Protocol

end
