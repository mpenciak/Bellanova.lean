# Design notes (`BellaNova.lean`)

`BellaNova.lean` is design-led. Context across sessions is maintained here in `docs/`.

## Entry statuses

Every entry in `requirements.md`, `decisions.md`, and `open-questions.md` carries a status:

- **Decided**: settled architectural choice; follow it unless a new reason arises.
- **Proposed**: recommendation awaiting confirmation; do not build on it as settled.
- **Implemented, not reviewed**: choice made while writing code that has not yet been confirmed.
- **Open**: unanswered design question.

## Files in `docs/`

- [requirements.md](requirements.md): settled requirements (`R`).
- [decisions.md](decisions.md): confirmed architectural decisions (`D`).
- [open-questions.md](open-questions.md): proposals (`P`), unreviewed choices (`I`), and open questions (`Q`).
- [TODO.md](TODO.md): planned work and future optimization/verification items.
- [gadget-guide.md](gadget-guide.md): practical guide to building, profiling, and verifying R1CS gadgets and `StepCircuit`s.
- [compressed-snark-design.md](compressed-snark-design.md): zero-knowledge Spartan + IPA `CompressedSNARK` design & wire format (`"BNVACS01"`).
- [nova-protocol-security-design.md](nova-protocol-security-design.md): cryptographic protocol security blueprint (`VCVio`, completeness, interactive/ROM knowledge soundness, HVZK & programmable-ROM ZK; Milestone `I`).
- [proof-modernization-design.md](proof-modernization-design.md): `Std.WP`/`vcgen`, `@[circuit_norm]`, `@[circuit_sym]`, `circuit_sym_simp`, `circuit_verify`, `@[grind]`, and proof-side curve/Nova models.
- [benchmarks.md](benchmarks.md): Pasta field, curve, Pippenger MSM, and Nova IVC/`CompressedSNARK` benchmarks.
- [prior-art.md](prior-art.md): surveyed external Lean and Rust ZK libraries.
- [review-guide.md](review-guide.md): per-commit human review checklists (`R`).
- [log.md](log.md): session-by-session design log.

## Where things stand (2026-12-08)

- **Runtime library (`BellaNova/`, 0 external dependencies, 0 Mathlib)**:
  - `BellaNova/Field/`: `PrimeField` typeclass, reference `Fp p`, 4-limb `UInt64` CIOS Montgomery `Limbs4` (`mulHi` inline C `__uint128_t`), and `PallasFp` / `VestaFp` with Tonelli-Shanks `sqrt`.
  - `BellaNova/Curve/`: Jacobian/affine `Pallas` & `Vesta`, `FlatXYZZ` signed-bucket `Task.spawn` Pippenger MSM, and SHA-256 hash-to-curve `GeneratorParams` (`packedBases`).
  - `BellaNova/Circuit/`: `Lin F` (`compact` / `compactIfLarge`), `Circuit F H` builder monad, `Shape` / `Spec` / `AssertSpec`, `PubShape` / `PubCircuit`, R1CS compiler, and per-scope diagnostics (`BlowupWarning`).
  - `BellaNova/Gadgets/`: boolean/arithmetic/mux gadgets, `toBits` / `lessThan`, generic tagged hash-pointer & DAG cell gadgets (`Ptr`, `HasConsPreimage`, `consWith`, `uncons`), Neptune `DomainTag` (`appCustomTag` `≥ 64`), Cauchy/Neptune Poseidon (`poseidonPermCompactGadget`), arity-4 Merkle proofs, SAFE duplex `Transcript`, affine curve arithmetic & scalar multiplication, `4 × 64`-bit `NonNative` limb arithmetic, and in-circuit `NovaFold`.
  - `BellaNova/Nova/`: `arecibo`-style `StepCircuit` typeclass (`ofPure`, `FnStepCircuit`, `ofPubShape`, `validateNoPub`), `RelaxedR1CS`, `NIFS`, parallel SHA-256 `PPDigest`, SHA-256 `ByteTranscript` & `SeededRNG`, `MLE`, `Sumcheck`, blinded `IPA`, `RelaxedNIFS`, `Spartan`, `CompressedSNARK` (`"BNVACS01"` 33-byte point-compressed codec), Primary/Secondary `Augmented` circuits, and `PublicParams` / `RecursiveSNARK` IVC.
- **Formal verification (`proofs/BellaNovaProofs/`, `VCVio` + `mathlib @ v4.36.0`)**:
  - End-to-end kernel-checked proofs across 49 `sorry`-free modules (including Wave `I1` `Nova/Protocol/Foundations.lean` and shared protocol definitions `Nova/Protocol/Defs.lean`) with zero `sorry`/`admit`/`native_decide`/`bv_decide`/custom `axiom`s, zero `maxHeartbeats`/`maxRecDepth` overrides, and standard Lean axioms (`[propext, Classical.choice, Quot.sound]`) only.
  - Spec Wave (`D22`–`D30`, approved and swarm-ready): the top-level protocol specification is split across 9 parallel wave modules under `Nova/Protocol/` (`PedersenSecurity`, `NIFSSecurity`, `IPASecurity`, `SpartanSecurity`, `TranscriptROM`, `Completeness`, `ROMSoundness`, `ROMZK`, `Composition`) and re-exported by `Nova/Protocol/Spec.lean`, unified on `NovaROSpec` (`D28`) with a 1-shot fixed-`u` sampled-basis DLog reduction (`D29`). All definitions are `sorry`-free (none depends on `sorryAx`); `7` of the `70` theorems are already proved and `63` remain `sorry`-bodied ready for parallel `I2`–`I4` proof implementation, so `cd proofs && lake build --wfail` does not pass until `I2`–`I4` land.
