# Benchmark Baselines (`BellaNova.lean`)

Performance baselines comparing `BellaNova.lean` (`lake exe bench`) on AMD Ryzen 9 7950X (16 cores / 32 threads, Linux x86-64, Lean `v4.36.0`) against Rust `pasta_curves` v0.5.2 (`rustc 1.91.0 --release`).

## 1. Field Arithmetic (`PallasFp` vs. `pasta_curves::Fp`)

4-limb `UInt64` CIOS Montgomery arithmetic (`BellaNova/Field/Limbs4.lean`, `BellaNova/Field/Pasta.lean`):

| Operation | Lean (`PallasFp`) | Rust (`--release`) | Rust (`-C target-cpu=native`) |
| :--- | ---: | ---: | ---: |
| `add` (1M) | 2.7 ns/op | 3.25 ns/op | 3.02 ns/op |
| `sub` (1M) | 1.9 ns/op | 2.61 ns/op | 2.42 ns/op |
| `mul` (1M) | 17.1 ns/op | 15.75 ns/op | 15.09 ns/op |
| `sqr` (1M, dedicated `sqrWide`) | ~13.0 ns/op | 14.18 ns/op | 15.21 ns/op |

## 2. Elliptic Curve & `FlatXYZZ` Signed-Bucket Pippenger MSM (`BellaNova/Curve/`)

- Unboxed `ByteArray`-backed `FlatXYZZ` signed-bucket Pippenger MSM (`BellaNova/Curve/MSM.lean`) parallelized across chunks via `BellaNova.Util.Parallel`.
- Reproduce locally with `lake exe bench field` and `lake exe bench curve`.

## 3. Cycle-of-Curves Nova `RecursiveSNARK` + ZK `CompressedSNARK` (`cubicStep`, `arity = 1`)

Reproduce with `lake exe bench nova` (`BellaNovaTests/NovaBench.lean`, `z ↦ z³ + z + 5` with full Pedersen blinding):

- **Primary R1CS (`VestaFp`, Pallas commitments)**: `16,532` constraints, `16,526` aux, `2` public inputs, `262,811` nnz, `32,768` IPA generators (`0` blowup warnings).
- **Secondary R1CS (`PallasFp`, Vesta commitments)**: `16,312` constraints, `16,282` aux, `2` public inputs, `251,281` nnz, `16,384` IPA generators (`0` blowup warnings).
- **Typical timings**:
  - `PublicParams.setup`: `~645 ms` total (`~149 ms` compile + `~407 ms` parallel Pedersen keygen + `~88 ms` parallel SHA-256 `ppDigest`).
  - `RecursiveSNARK.proveStep`: `~59 ms` base (`0 → 1`), `~98 ms/step` recursive (blinded) / `~71 ms/step` (zero-blinded).
  - `RecursiveSNARK.verify`: `~53 ms` (constant in step count).
  - `CompressedSNARK.proveIO`: `~1.30 s`; `CompressedSNARK.verifyChecked`: `~182 ms`; serialized `toBytes` proof size: **`10,192` bytes**.
