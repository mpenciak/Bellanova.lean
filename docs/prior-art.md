# Prior Art

External Lean 4 and Rust zero-knowledge / finite-field libraries surveyed when designing `BellaNova.lean`:

- **`bellpepper` & `arecibo`** (Rust): inspiration for composable R1CS gadget synthesis (`R1`–`R3`), cycle-of-curves Nova IVC + Spartan/IPA `CompressedSNARK`, and the `StepCircuit` trait abstraction (`BellaNova.Nova.StepCircuit`).
- **`neptune`** (Rust): reference specification for Grain-LFSR round constants, Cauchy MDS matrices, `HashType` domain tags, and SAFE duplex sponge `IOPattern` hashing (`BellaNova/Gadgets/{DomainTag,Poseidon,Transcript}.lean`).
- **`clean`** (`github.com/Verified-zkEVM/clean`): Lean 4 circuit DSL and formal verification framework (`Clean/Circuit/Formal.lean`).
- **`CompPoly`** (`github.com/Verified-zkEVM/CompPoly`): verified Montgomery arithmetic for Pallas/Vesta fields in Lean 4 (`CompPoly/Fields/Pasta/Fast.lean`).
- **`zkLean`** (`github.com/GaloisInc/zk-lean`): R1CS specification DSL in Lean 4.
- **`ArkLib`** (`github.com/Verified-zkEVM/ArkLib`): Mathlib R1CS relation formalization (`ArkLib/ProofSystem/ConstraintSystem/R1CS.lean`).
- **`PrimeCert`** (`github.com/b-mehta/PrimeCert`): kernel-checked primality certificates in Lean 4 over Mathlib without `native_decide`.
- **`lean4-scalar-arrays`** (`github.com/fgdorais/lean4-scalar-arrays`): unboxed `ByteArray`/`sarray` representation techniques informing `FlatXYZZ` in `BellaNova/Curve/MSM.lean`.
