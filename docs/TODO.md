# Backlog & Planned Work (`BellaNova.lean`)

## Formal Verification Extensions
- **Probabilistic ROM / Forking-Lemma Soundness Layer**: Layer a concrete probabilistic game-playing / ROM / discrete-log reduction theorem on top of the constructive algebraic extractors (`NIFSExtractor`, `CompressedNIFSExtractor`, `RelaxedR1CSSNARKExtractor` in `BellaNovaProofs/Nova/{IVC,CompressedSNARK}.lean`) bounding end-to-end knowledge error $\varepsilon_{\text{total}}$.
- **End-to-End Pasta Curve Group-Order Certificates**: Discharge the `Pasta.q • P = 0` (Pallas) and `Pasta.p • P = 0` (Vesta) curve group-order hypotheses in `ValidNovaGenerators` (`BellaNovaProofs/Nova/PedersenBridge.lean`) inside Mathlib.

## Performance & Protocol Extensions
- **Non-Native In-Circuit Scalar-Mul & Limb Reduction Refinements (`R4`)**: Optimize `BellaNova/Gadgets/{NonNative,Curve,NovaFold}.lean` (signed/GLV windowed scalar multiplication and tighter non-native limb reductions) via `*With` verified refinements to shrink Primary/Secondary Nova folding circuit overhead (`~16.3k` constraints).
- **SIMD / Batched Affine MSM Acceleration**: Further narrow the parallel Pippenger MSM gap vs. `rayon`/Rust at $n \ge 2^{14}$ (`BellaNova/Curve/MSM.lean`).
- **Non-Uniform IVC (SuperNova / HyperNova)**: Extend `StepCircuit` to multi-circuit NIVC selector dispatch where each step chooses among $K$ registered step circuits without paying for inactive branches.
