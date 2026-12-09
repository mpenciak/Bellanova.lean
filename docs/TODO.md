# Backlog & Planned Work (`BellaNova.lean`)

## Formal Verification Extensions
- **Wire-reading `AugmentedDecoder` & Optional Advice Extraction (`D25`, post-`I4`)**: Export the hash-preimage opening (and optionally step advice `UserH`) of the two augmented circuits as a function of the R1CS assignment `aux`, replacing `AugmentedDecoder.ofChoice` so `crPrimOfEndToEnd` / `crSecOfEndToEnd` are computable algorithms.
- **Standalone Uncompressed `RecursiveSNARK` Theorem 1 & Size (`D30`, post-`I4`)**: State and prove probabilistic knowledge soundness for uncompressed `RecursiveSNARK.verify` and `numSteps`-independent `RecursiveSNARK` size.
- **End-to-End Pasta Curve Group-Order Certificates**: Discharge the `Pasta.q • P = 0` (Pallas) and `Pasta.p • P = 0` (Vesta) curve group-order hypotheses in `ValidNovaGenerators` (`BellaNovaProofs/Nova/PedersenBridge.lean`) inside Mathlib.

## Performance & Protocol Extensions
- **Non-Native In-Circuit Scalar-Mul & Limb Reduction Refinements (`R4`)**: Optimize `BellaNova/Gadgets/{NonNative,Curve,NovaFold}.lean` (signed/GLV windowed scalar multiplication and tighter non-native limb reductions) via `*With` verified refinements to shrink Primary/Secondary Nova folding circuit overhead (`~16.3k` constraints).
- **SIMD / Batched Affine MSM Acceleration**: Further narrow the parallel Pippenger MSM gap vs. `rayon`/Rust at $n \ge 2^{14}$ (`BellaNova/Curve/MSM.lean`).
- **Non-Uniform IVC (SuperNova / HyperNova)**: Extend `StepCircuit` to multi-circuit NIVC selector dispatch where each step chooses among $K$ registered step circuits without paying for inactive branches.
