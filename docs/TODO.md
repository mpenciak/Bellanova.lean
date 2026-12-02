# Backlog & Planned Work (`BellaNova.lean`)

## Formal Verification Extensions
- **Nova Protocol Cryptographic Security (`I`, `D17`, `P1`–`P4`; [nova-protocol-security-design.md](nova-protocol-security-design.md))**: Prove distributional completeness, interactive & ROM knowledge soundness (reducing to `DiscreteLogRelation` / `DiffieHellman.dlogExperiment` on Pallas & Vesta and Poseidon `CollisionResistance`), and `PerfectHVZK` / programmable-ROM Zero-Knowledge for Nova IVC and `CompressedSNARK` via `Verified-zkEVM/VCVio` across four waves:
  - **`I1` (`Nova/Protocol/Foundations.lean`) — Done (`RG-3`)**: Pinned `VCVio` in `proofs/lakefile.toml` and built diamond-free `FieldModel` (`PallasFp`, `VestaFp`, `PallasFpˣ`, `VestaFpˣ`) `FinEnum`/`SampleableType`, `FieldModel.moduleOfOrderDvd`, and `VectorPedersen.commitValue` bridges.
  - **`I2` (`Nova/Protocol/{PedersenSecurity,NIFSSecurity,IPASecurity,SpartanSecurity}.lean`)**: Prove `Pallas`/`Vesta` `VectorPedersen` hiding & `DLR`/`DLog` binding, 3-special soundness for `NIFS` & `RelaxedNIFS` + OTP `EvalDistEq`, `(2, 5^k, 2)` `Rewinding.thresholdFinder` extraction & `PerfectHVZK` for `IPACore`, and 3-stage split-`Z` `Spartan` `RoundByRound` + `SchwartzZippel` soundness.
  - **`I3` (`Nova/Protocol/TranscriptROM.lean`)**: Prove prefix-free framing injectivity of `ByteTranscript` and SAFE `IOPattern`, $< 2^{-1024}$ counter rejection-sampling TV bound in `sampleFromBase`, and ROM Fiat–Shamir soundness + programmable-ROM ZK lifts.
  - **`I4` (`Nova/Protocol/Composition.lean`)**: Connect `I2`–`I3` to `unwindIVCPadded_sound` and `LawfulStepCircuit` for turnkey end-to-end `CompressedSNARK` ROM knowledge soundness (constant-depth $N = O(1)$ and arbitrary-$N$ Nova Theorem 4 regimes) and Zero-Knowledge over any `[StepCircuit]`.
- **End-to-End Pasta Curve Group-Order Certificates**: Discharge the `Pasta.q • P = 0` (Pallas) and `Pasta.p • P = 0` (Vesta) curve group-order hypotheses in `ValidNovaGenerators` (`BellaNovaProofs/Nova/PedersenBridge.lean`) inside Mathlib.

## Performance & Protocol Extensions
- **Non-Native In-Circuit Scalar-Mul & Limb Reduction Refinements (`R4`)**: Optimize `BellaNova/Gadgets/{NonNative,Curve,NovaFold}.lean` (signed/GLV windowed scalar multiplication and tighter non-native limb reductions) via `*With` verified refinements to shrink Primary/Secondary Nova folding circuit overhead (`~16.3k` constraints).
- **SIMD / Batched Affine MSM Acceleration**: Further narrow the parallel Pippenger MSM gap vs. `rayon`/Rust at $n \ge 2^{14}$ (`BellaNova/Curve/MSM.lean`).
- **Non-Uniform IVC (SuperNova / HyperNova)**: Extend `StepCircuit` to multi-circuit NIVC selector dispatch where each step chooses among $K$ registered step circuits without paying for inactive branches.
