# BellaNova.lean

A standalone, zero-dependency, formally verified **R1CS circuit DSL**, **cryptographic gadget library**, **Pasta field/curve/Pippenger-MSM engine**, and **cycle-of-curves Nova `RecursiveSNARK` (IVC) + zero-knowledge Spartan/IPA `CompressedSNARK`** library in Lean 4 (`v4.36.0`).

Downstream applications implement the `BellaNova.Nova.StepCircuit` typeclass (inspired by `bellpepper` and `arecibo`) to fold and compress arbitrary step computations over the Pallas/Vesta elliptic-curve cycle, and optionally import `BellaNovaProofs` (`subDir = "proofs"`) to prove end-to-end soundness and completeness against Mathlib.

---

## Architecture & Package Split

`BellaNova.lean` strictly separates **Mathlib-free runtime code** from **Mathlib-backed formal verification** across two Lake packages in one repository:

| Package | Path | Dependencies | Contents |
| :--- | :--- | :--- | :--- |
| **`bellanova`** | `./lakefile.toml` | **Zero external packages** (Lean `v4.36.0` stdlib + 1-line inline C `__uint128_t` `mulHi`) | `BellaNova/{Field,Util,Curve,Circuit,Gadgets,Nova}` + `BellaNovaTests` (`lake test`, `lake exe bench`) |
| **`bellanovaProofs`** | `./proofs/lakefile.toml` | `bellanova` (`path = ".."`), `VCVio`, `mathlib @ v4.36.0` | `BellaNovaProofs/*`: Lucas primality certificates, `ZMod` & Weierstrass curve bridges, `Std.WP`/`vcgen` + `SymM` `circuit_verify`, verified gadgets, MSM, Nova IVC, `CompressedSNARK`, and `VCVio` protocol bridges |

Every theorem in `BellaNovaProofs` outside the `D22` Spec Wave modules under `Nova/Protocol/` compiles with `--wfail`, zero `sorry` / `admit` / `native_decide` / `bv_decide` / custom `axiom`s, zero `maxHeartbeats` / `maxRecDepth` overrides, and depends strictly on Lean's three standard axioms (`[propext, Classical.choice, Quot.sound]`). Under `Nova/Protocol/`, `Foundations.lean` and `Defs.lean` are `sorry`-free and compile with `--wfail`, while the 9 parallel wave modules (`PedersenSecurity`, `NIFSSecurity`, `IPASecurity`, `SpartanSecurity`, `TranscriptROM`, `Completeness`, `ROMSoundness`, `ROMZK`, `Composition`, re-exported by `Spec.lean`) hold the approved `D22` cryptographic protocol specifications (`D23`–`D30`): `63` of their `70` theorem statements remain `sorry`-bodied ready for Wave `I2`–`I4` proof implementation, so `cd proofs && lake build --wfail` does not pass until Waves `I2`–`I4` land.

---

## Quick Start: Defining & Verifying a `StepCircuit`

### 1. Downstream `lakefile.toml`

Runtime package (`0` Mathlib dependencies):
```toml
[[require]]
name = "bellanova"
git = "https://github.com/mpenciak/bellanova.lean"
rev = "main"
```

Optional formal verification package (`proofs/lakefile.toml`, unified by Lake without duplicate builds):
```toml
[[require]]
name = "bellanovaProofs"
git = "https://github.com/mpenciak/bellanova.lean"
rev = "main"
subDir = "proofs"
```

### 2. Runtime `StepCircuit` + IVC + `CompressedSNARK`

```lean
import BellaNova

open BellaNova BellaNova.Nova

structure CubicStep where
  c : VestaFp := VestaFp.ofNat 5

instance : StepCircuit VestaFp CubicStep 1 Unit :=
  StepCircuit.ofPure fun step z => scope "cubicStep" do
    let x := z[0]
    let x2 ← square x
    let x3 ← mul x2 x
    pure #v[x3 + x + .const step.c]

def runExample : IO Unit := do
  let .ok pp := PublicParams.setup ({} : CubicStep) | throw (IO.userError "setup failed")
  let z0 := #v[VestaFp.ofNat 3]
  let .ok snark1 := RecursiveSNARK.init pp z0 () | throw (IO.userError "init failed")
  let .ok snark2 := RecursiveSNARK.step pp snark1 () | throw (IO.userError "step failed")
  let .ok zi := snark2.verifyChecked pp 2 z0 | throw (IO.userError "verify failed")
  let proof ← CompressedSNARK.proveIO pp snark2
  let .ok _ := proof.verifyChecked pp 2 z0 | throw (IO.userError "compressed verify failed")
  IO.println s!"Verified 2-step IVC + CompressedSNARK: z2 = {zi[0].toNat}"
```

For structured state types implementing `[PubShape S]` (e.g., `Ptr`), use `StepCircuit.ofPubShape S` together with `encodeStateShape S` and `decodeStateShape S` for zero-constraint wire projection. For application-specific Neptune Poseidon domain tags guaranteed disjoint from all `BellaNova` protocol tags, use `DomainTag.appCustomTag appId` (`BellaNova/Gadgets/DomainTag.lean`).

### 3. Proving `LawfulStepCircuit` in One Pass (`BellaNovaProofs`)

```lean
import BellaNovaProofs

set_option experimental.vcgen true

open BellaNova BellaNova.Nova
open scoped Std.WP

theorem cubicStep_lawful (c : VestaFp) :
    LawfulStepCircuit (cubicStepCircuit c) (cubicStepSpec c) :=
  LawfulStepCircuit.of_relocVerified (cubicStepCircuit c) (cubicStepSpec c) fun _ =>
    cubicBody_relocVerified c
```

---

## Building, Testing & Benchmarking

```bash
# Runtime library, test suite, and benchmarks (zero external dependencies)
lake build --wfail
lake test
lake exe bench        # [all|field|curve|nova]

# Formal verification package (first build: fetch Mathlib's precompiled cache!)
cd proofs
lake exe cache get
lake build --wfail
```

See [`docs/README.md`](docs/README.md) for the full design notes, [`docs/gadget-guide.md`](docs/gadget-guide.md) for gadget authoring and verification, [`docs/compressed-snark-design.md`](docs/compressed-snark-design.md) for the ZK Spartan + IPA `CompressedSNARK` protocol, and [`docs/proof-modernization-design.md`](docs/proof-modernization-design.md) for the `Std.WP` / `vcgen` / `@[grind]` / `SymM` proof architecture.
