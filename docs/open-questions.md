# Proposals, Implementation Choices, and Open Questions

Entries here carry status **Proposed**, **Implemented, not reviewed**, or **Open** (see [README.md](README.md)). Confirmed choices move to [decisions.md](decisions.md).

## Proposals (Nova Protocol Cryptographic Security — Milestone `I`)

Full technical details and theorem shapes are specified in [nova-protocol-security-design.md](nova-protocol-security-design.md) (`D17`).

- **P1. Two-tier IVC knowledge-soundness theorem structure (Proposed, 2026-12-02).**
  Because each Nova IVC cycle folds via an *in-circuit* Poseidon challenge (`cycleNovaNIFSVerifyCheckedCompact`), naive 3-challenge black-box rewinding nested across $N$ cycles scales as $3^N$. Follow Kothapalli–Setty–Tzialla '22 (Theorem 4) by proving **both**:
  1. **Unconditional sub-protocol & constant-depth IVC security** in the Random Oracle Model (reducing to `DiscreteLogRelation` / `DiffieHellman.dlogExperiment` on Pallas & Vesta and Poseidon `CollisionResistance`) for standalone 1-step `NIFS`, `RelaxedNIFS`, 3-stage `Spartan`, blinded Schnorr ZK-IPA, and $N = O(1)$ IVC; and
  2. **Arbitrary-$N$ `CompressedSNARK` composition** discharging `RelaxedR1CSSNARKExtractor` and the final off-circuit `Vesta.NIFS` fold unconditionally in the ROM + `DLR` model while composing across $N$ in-circuit steps via the explicit `CompressedNIFSExtractor pp` knowledge-extractor hypothesis.

- **P2. Two-layer Zero-Knowledge specification for `CompressedSNARK` (Proposed, 2026-12-02).**
  Target witness-free `CompressedSNARK` (`D12`; uncompressed `RecursiveSNARK` carries clear witnesses by design) in two composable layers:
  1. **Layer A (Compression-layer `PerfectHVZK` & programmable-ROM ZK)**: conditioned on any valid IVC header `(rU1, rU2, l_u2, zi, ri1, ri2)` and generating blinding bases `ck.h ≠ .inf`, construct a simulator $\mathcal{S}_{\text{Comp}}$ proved indistinguishable (`=ᵈ` / `RelTriple`) from `(nifsU2, zkFoldPrimary, zkFoldSecondary, snarkPrimary, snarkSecondary)` via `VectorPedersen.perfectlyHiding`, `otpMaskMap_bijective`, and Schnorr/IPA blinding.
  2. **Layer B (End-to-end IVC cycle-boundary hiding)**: prove that independent per-cycle uniform `BlindingSchedule`s (`rW1, rT1, rW2, rT2, rNext1, rNext2`, matching `CompressedSNARK.proveIO`) hide all intermediate step states $z_1, \dots, z_{N-1}$ and step witnesses in `(rU1, rU2, l_u2, ri1, ri2)` under `VectorPedersen.perfectlyHiding` and ROM/PRF hiding of the `r_i`-salted `ivcStateHashCompact` Poseidon sponge.

- **P3. Pure proof-side oracle refinement for `ByteTranscript`, `SeededRNG`, and `GeneratorParams` (Proposed, 2026-12-02).**
  Keep `BellaNova/Nova/*` monomorphic and untouched (`D1`, `D15`). Connect runtime code to `VCVio` by:
  1. Proving prefix-free byte-framing injectivity of `ByteTranscript` (`"bellanova/nova/..."` domain tags, type tags `0x00..0x05`, `0x10 | elemTag`, `0xFE`, `"curve_branch"` `0` vs. `1`) and SAFE `IOPattern` domain separation (`D10`), and bounding `sampleFromBase`'s 1024-try counter rejection-sampling fallback at $< 2^{-1024}$ total variation distance from `$ᵗ F` / `$ᵗ Fˣ`;
  2. Modeling OS-seeded `SeededRNG` (`IO.getRandomBytes 32` + SHA-256 CTR) as ideal uniform sampling (`unifSpec` / `$ᵗ`) at the prover boundary; and
  3. Stating knowledge soundness constructively against `DiscreteLogRelation.RelationWitness` on `(ck.gens, ck.h, U_ipa)`, lifted to `DiffieHellman.dlogExperiment` under ROM generator setup (`DiscreteLogRelation.experiment_le` + `queryBasis_empty_evalDistEq_uniform`).

- **P4. Four-wave modular execution (`I1`–`I4`) under `BellaNovaProofs/Nova/Protocol/` (Proposed, 2026-12-02).**
  Stage implementation into `I1` (`Foundations.lean`: `VCVio` wiring, `FieldModel` `FinEnum`/`SampleableType` & `Module F G` / `VectorPedersen` bridges), `I2` (`PedersenSecurity`, `NIFSSecurity`, `IPASecurity`, `SpartanSecurity`: interactive public-coin soundness & HVZK), `I3` (`TranscriptROM`: byte-framing injectivity, rejection-sampling bound, & ROM Fiat–Shamir lifts), and `I4` (`Composition`: turnkey `[StepCircuit]` / `LawfulStepCircuit` end-to-end theorems).
