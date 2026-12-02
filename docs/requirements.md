# Requirements

All four requirements are **Decided** (originating from experience building R1CS gadgets and folding step circuits in `bellpepper` and `arecibo`).

- **R1. Composability.** Large circuits are built from small, reusable gadgets. Composing sub-gadgets in `do`-notation must combine both their constraints and their witness generators automatically.
- **R2. A gadget owns both its constraints and its witness generation.** Often the two are defined in tandem (allocate `z = x * y` and enforce `x * y = z` in one step). Non-deterministic hints (inverses, bit decompositions, square roots, hash preimages) are equally essential, so witness generators can also be written separately from constraints and parameterized by typed prover advice.
- **R3. Observability.** Gadgets are uniquely named in hierarchical scopes and constraints are indexed within each scope. Unsatisfied constraints report their exact scope path and label, and `Compiled.report` emits per-scope constraint, allocation, `nnz`, and linear-combination tree size metrics (`BlowupWarning`).
- **R4. Verification and verified refinement.** Every gadget and protocol layer admits formal soundness, completeness, and relocation/causality specifications in `proofs/`, and `*With`-parameterized parent gadgets compose over child `Spec`s so an unoptimized gadget can be replaced by an optimized refinement without re-proving callers.
