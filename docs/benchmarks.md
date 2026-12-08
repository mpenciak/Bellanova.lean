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

- **Primary R1CS (`VestaFp`, Pallas commitments)**: `17,569` constraints, `17,543` aux, `2` public inputs, `268,183` nnz, `32,768` IPA generators (`0` blowup warnings).
- **Secondary R1CS (`PallasFp`, Vesta commitments)**: `17,349` constraints, `17,299` aux, `2` public inputs, `256,677` nnz, `32,768` IPA generators (`0` blowup warnings).
- These sizes include the in-circuit running-instance checks (`D11`). Without them the circuits were `16,532` / `16,312` constraints and the Secondary circuit fit in `16,384` generators; the checks add about `1,040` constraints each and push the Secondary circuit past `2^14`.
- **Timings (single run, 2026-12-02, with the running-instance checks)**:
  - `PublicParams.setup`: `~848 ms` total (`~191 ms` compile + `~530 ms` parallel Pedersen keygen + `~127 ms` parallel SHA-256 `ppDigest`).
  - `RecursiveSNARK.proveStep`: `~72 ms` base (`0 → 1`), `~118 ms/step` recursive (blinded) / `~97 ms/step` (zero-blinded).
  - `RecursiveSNARK.verify`: `~63–71 ms` (constant in step count).
  - `CompressedSNARK.proveIO`: `~1.66 s`; `CompressedSNARK.verifyChecked`: `~228 ms`; serialized `toBytes` proof size: **`10,482` bytes**.
  - Before the checks the same benchmark reported `~645 ms` setup, `~98 ms/step`, `~1.30 s` compression, `~182 ms` compressed verification and a `10,192`-byte proof; those figures were not re-measured in the same session, so the difference includes run-to-run noise.
