# Writing and Verifying R1CS Gadgets & `StepCircuit`s

A practical guide to building, profiling, and formally verifying R1CS gadgets and Nova `StepCircuit`s in `BellaNova.lean`. Runtime APIs live in `BellaNova/` and formal verification APIs live in `proofs/BellaNovaProofs/`.

## 1. Package Split and Core Rules

- **Runtime package (`BellaNova/`) has zero external dependencies and never imports Mathlib** (`D1`, `D2`). Gadgets are generic over `[PrimeField F]` (`BellaNova/Field/Basic.lean`), which exposes operations and `0⁻¹ = 0` without laws, and polymorphic in prover advice `{H : Type}` unless they request a capability class (`D3`).
- **Proofs package (`proofs/BellaNovaProofs/`)** imports `BellaNova` and Mathlib. Specs and proofs use `[FieldModel F]` (`BellaNovaProofs/Field.lean`), which extends `Field F` and `PrimeField F` with canonical `toNat` and prime `modulus` laws.
- **Uniform circuit shape (`D4`)**: `Circuit F H α` builds a static operation list without seeing witness values. Control flow (`if`, loops, recursion) may branch only on compile-time parameters (bit-width `k`, round counts, sponge cursor `pos`), never on wire values. Validate static soundness bounds at build time with `guard cond msg` (`Op.fail`).
- **Safe defaults & naming**: default gadget names enforce full invariants (`uncons` checks `p.tag = consTag`; `divChecked`, `lessThanChecked`, `assertOneHotStrict` check preconditions). Variants that skip checks or use test-only hashes carry `Unchecked` or `Toy`.
- **Domain tags & SAFE `Transcript` (`D10`)**: library protocol tags live in `BellaNova/Gadgets/DomainTag.lean` (`customTag 1..63`); downstream applications allocate collision-free tags via `DomainTag.appCustomTag appId` (`appCustomTag_not_mem_registryTags`).

## 2. Building a Gadget (`BellaNova/Circuit/`)

- **Free linear combinations (`Lin F`)**: `+`, `-`, `-x`, `Lin.scale`, constants, and `Lin.{sum,dot,comb}` cost **zero constraints and zero allocations**. Use `Lin.compact` / `Lin.compactIfLarge` to normalize iterative linear combinations without adding constraints, or `materialize` (1 constraint, 1 alloc) when sharing a dense linear combination across many constraints reduces `nnz`. Assert `compiled.blowupWarnings.isEmpty` in tests.
- **Tandem witness + constraints**:
  ```lean
  def mul [PrimeField F] (x y : Lin F) : Circuit F H (Lin F) := do
    let z ← alloc fun _ env => x.eval env * y.eval env
    enforce x y z
    pure z
  ```
  For non-deterministic hints (`inv`, `toBits`, `uncons`), allocate via `alloc` / `allocN` with a total generator closure `H → Env F → F` (returning `0` on missing advice so the constraint fails cleanly) and enforce constraints separately inside `scope "myGadget" do ...`.

## 3. Specifying & Proving Gadgets in One Pass (`BellaNovaProofs/`)

- **Shapes (`BellaNova/Circuit/Spec.lean`, `BellaNovaProofs/Shape.lean`)**: `Single`, `Pair`, `Triple`, `Vec k`, `UnitShape`, or custom `Shape` + `LawfulShape` structures (`Ptr`, `CurvePoint`, `Limbs k`) map `Lin F` in-circuit to `F` in specs via `evalShape env`.
- **`Spec` vs. `AssertSpec`**: value-returning gadgets use `Spec F H In Out` (`pre`, completeness-only `advice`, `post`); `Unit`-returning assertion gadgets use `AssertSpec F H In` (`pre`, `prop`, `advice`) so `Sound` never assumes the asserted property.
- **Single-pass 4-mode verification (`cwp_to_relocVerified` + `circuit_verify`)**:
  ```lean
  set_option experimental.vcgen true
  open BellaNova
  open scoped Std.WP

  theorem boolAnd_relocVerified [FieldModel F] :
      (boolAndSpec (F := F) (H := H)).RelocVerified
        (fun ab => boolAnd (H := H) ab.1 ab.2) := by
    apply cwp_to_relocVerified; intro ab; unfold boolAnd boolAndSpec; circuit_verify
  ```
  `RelocVerified` proves `Sound`, `Complete`, `GadgetCausal`, `.pub`-freedom (`Reloc.OpsNoPub`), and aux-only causality (`Reloc.OpsAuxOnlyCausal`) in a single pass; `.verified`, `.sound`, `.complete`, and `.causal` are 1-line projections, and `.spec` produces a composable `@[spec]` lemma for parent `vcgen` proofs.

## 4. Implementing & Verifying a Nova `StepCircuit`

1. **Pure step circuit**: implement `StepCircuit.ofPure fun step z => ...`.
2. **Advice-carrying step circuit**: implement `StepCircuit VestaFp MyStep arity MyAdvice` with `synthesize step {_} getAdvice z := ...` (reading prover hints only via `getAdvice : H → MyAdvice` and never emitting raw `pubInput`).
3. **Structured state `[PubShape S]`**: use `StepCircuit.ofPubShape S` paired with `encodeStateShape S` and `decodeStateShape S`.
4. **Formal Nova bridge (`BellaNovaProofs/Nova/StepContract.lean`)**: prove `(mySpec.mapAdvice proj).RelocVerified (StepCircuit.synthesize step proj)` and pass it to `LawfulStepCircuit.of_relocVerified`, immediately unlocking `PublicParams.setup_compiled`, `setup_isValidForCompression`, `RecursiveSNARK.proveSteps_complete_exact_of_generators`, `RecursiveSNARK.verify_sound`, and `CompressedSNARK.{prove_complete_of_generators,verify_sound}`.
