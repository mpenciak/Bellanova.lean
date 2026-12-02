# Instructions for agents

## Before you start

Read `README.md` and the design notes in `docs/` in full:

1. `README.md`: what `BellaNova.lean` provides and the fixed constraints (Lean `v4.36.0`, zero-dependency Mathlib-free runtime, Nova + ZK Spartan/IPA `CompressedSNARK`, the Pallas/Vesta cycle).
2. `docs/`: the design notes, split by topic:
   - `docs/README.md`: overview, entry statuses, and current state.
   - `docs/requirements.md`: settled requirements (`R1`–`R4`).
   - `docs/decisions.md`: confirmed design decisions (`D1`–`D17`).
   - `docs/open-questions.md`: proposals (`P`), unreviewed implementation choices (`I`), and open questions (`Q`).
   - `docs/gadget-guide.md`: authoring, profiling, and verifying R1CS gadgets and `StepCircuit`s.
   - `docs/compressed-snark-design.md`: zero-knowledge Spartan + IPA `CompressedSNARK` specification.
   - `docs/nova-protocol-security-design.md`: cryptographic protocol security blueprint (`VCVio`, completeness, interactive/ROM knowledge soundness, HVZK & programmable-ROM ZK).
   - `docs/proof-modernization-design.md`: authoritative proof-automation architecture (`Std.WP`/`vcgen`, `@[circuit_norm]`, `@[circuit_sym]`, `circuit_sym_simp`, `circuit_verify`, `@[grind]`, proof-side curve/Nova models).
   - `docs/benchmarks.md`: field, curve, Pippenger MSM, and Nova benchmarks.
   - `docs/prior-art.md`: surveyed external projects (read when relevant).
   - `docs/review-guide.md`: per-commit human review guides (`RG` entries; check the latest tag before committing).
3. `docs/TODO.md`: planned work and backlog items. Add to it when new work comes up, and delete an item when it is finished.

Respect the status of each entry in `docs/`. A **Decided** entry is settled: follow it, and do not reopen it unless you have a reason that was not considered. A **Proposed** entry is a recommendation that Matej has not confirmed: do not build on it as if it were settled. An **Implemented, not reviewed** entry is a choice made while writing code that Matej has not confirmed. An **Open** entry has no answer yet.

## Build and test

- **Default inner-loop workflow (`lean-beam`)**: load the `lean-beam` skill and use its MCP tools (`lean_update`, `lean_goals`, `lean_run_at`, `lean_hover`, `lean_sync`, `lean_save`, `lean_refresh`)—or the installed CLI wrapper (`elan run v4.36.0 lean-beam ...`) when MCP tools are not wired in—as the default workflow for all Lean editing, tactic probing, profiling (`--profile`), and error checking. Do **not** run repeated batch `lake build`s or cold `lake env lean --stdin` / scratch-file probes during inner-loop iteration (cold processes reload Mathlib and stall).
- **Final pre-commit verification only**: call `lean_drop_workspace` on affected workspace(s) (or stop any CLI `lean-beam` daemon and verify cleanup), then run `lake build --wfail && lake test` (runtime package at repository root) and `cd proofs && lake build --wfail` (proofs package; first build needs `lake exe cache get` to fetch Mathlib's cache).
- **Lean `module` encapsulation**: keep internal or proof-carrying structures whose reduction causes `whnf` or elaboration blow-ups (such as `Circuit`'s `Array` accumulator and `wf` field) in a plain `public section` (without `@[expose]`) and expose only a minimal `public theorem` equational API, expanding it only when a downstream module genuinely needs another lemma.
- **Standalone library boundary**: the runtime package (`BellaNova/`) must have **zero external Lake dependencies**, must not import Mathlib, and must remain completely application-agnostic (zero references to downstream consumers such as Lurk in `BellaNova/`, `BellaNovaTests/`, or `proofs/BellaNovaProofs/`).

## Proof authoring guidelines (Modern Lean `v4.36.0` infrastructure)

All proofs in `proofs/BellaNovaProofs/` must follow `docs/proof-modernization-design.md`:

### 1. Proof quality bar (short, declarative, subtractive)

- Optimize for **short, readable, refactor-resilient** proofs that reason at specification boundaries rather than stepping through low-level wire offsets or tactic scripts.
- **Subtractive refactoring**: when migrating or refactoring a proof, **replace and delete** old proof bodies (deriving any legacy public theorem names as 1-line projections). Never stack a new abstraction on top of an old proof; treat growing proof LOC during a refactor as a red flag.
- **Trusted boundary & resource hygiene**: zero `sorry`, `admit`, `native_decide`, **`bv_decide`** (introduces `Lean.ofReduceBool`), custom `axiom`, `set_option maxHeartbeats`, or `set_option maxRecDepth` overrides. `#print axioms` on every public theorem must contain **only** `[propext, Classical.choice, Quot.sound]`.

### 2. Circuit & `StepCircuit` verification (`CircuitWP`, `Shape`, `Tactics/Sym`, `StepContract`)

- **Single-pass `RelocVerified` & `LawfulStepCircuit`**: prove `Spec.RelocVerified` / `AssertSpec.RelocVerified` in one pass via `cwp_to_relocVerified` / `cwp_to_assert_relocVerified` + `vcgen` / `circuit_verify` + `grind` (`CircuitWP.lean`, `Tactics/Sym.lean`), deriving `.verified` / `.sound` / `.complete` / `.causal` as 1-line projections, and lift step circuits to Nova via `LawfulStepCircuit.of_relocVerified` (`Nova/StepContract.lean`). Use `cwp_to_verified` only for non-relocatable circuits that reference `pubInput`.
- **Five mandatory `Std.WP` + `vcgen` rules**:
  1. Set `set_option experimental.vcgen true` in every file calling `vcgen`.
  2. `open scoped Std.WP`, and always qualify **`Std.WP.Triple`** and **`Std.WP.EStackEnd`** inside `namespace BellaNova` (to avoid colliding with the 3-wire `BellaNova.Triple` shape).
  3. Keep mode types (`CMode`) as top-level `inductive`s (never local `let` bindings).
  4. **Never pass `Std.WP.WP.wp` to unrestricted `simp`** (`WP.trans_apply_eq` loops); unfold at entry boundaries via `dsimp only [Std.WP.WP.wp, cwp]` or targeted `rw [wp_circuit_eq]`.
  5. Keep `∧` and `∀ out m, n ≤ m → ...` at the **outer lattice head** of `@[spec]` preconditions (outside `match mode with`) so `vcgen` steps through deep `do`-blocks in $O(N)$ without wire-offset arithmetic.
- **Avoid mode-splitting anti-patterns**: **never** write repetitive `cases mode` / `| .sound | .complete | .causal` 4-way splits at every bind after `vcgen`. Factor mode-uniform `@[spec]` / helper lemmas and let `grind` (or `circuit_verify`) close VCs uniformly across modes.
- **Shapes & generic gadgets**: implement `LawfulShape` / `ShapeOps` (`Shape.lean`) and `LawfulPubShape` (following `lawfulPubShape_of_iso` in `PublicInput.lean`), and use generic `assertShapeEq`, `condAssertShapeEq`, and `selectShape` instead of per-record offset or mux proofs.
- **`SymM` DAG tactics (`Tactics/Sym.lean`)**: use `@[circuit_norm]`, `@[circuit_sym]`, `circuit_sym_simp`, `sym_lift_lets`, and `circuit_verify` for shared `let`-DAGs and straight-line coordinate arithmetic instead of `maxRecDepth`, `maxHeartbeats`, or `zeta := false`.

### 3. `@[grind]` & kernel-only `bv_normalize`

- **Prefer `grind`** over long `simp` / `rw` / `omega` / `ring` chains; when a domain lemma is missing, register a clean `@[grind]` rule at the defining module boundary rather than repeating tactic blocks.
- **Active `@[grind]` rule sets & solvers**:
  - **Fields & bounds (`Field.lean`)**: `FieldModel.instCharP` activates `Grind.Field` Gröbner-basis solving; `@[grind hom_pred] FieldModel.toNat_lt`, `toNat_{zero,one,natCast_of_lt}`, and `natCast_injective_of_lt` feed `cutsat`.
  - **Wires, booleans & transcripts**: `Lin.eval_*` / `Lin.wfBelow_*` / `Lin.noPub_*` (`Witness.lean`, `Compiler.lean`), `IsBool` / `bool_constraint_iff` / `isBool_mul_zero_of_sum_*` (`Gadgets/Basic.lean`, `Tactics.lean`), and `IOPattern.step{Absorb,AbsorbN}_mkAbsorb` / `stepSqueezeN_mkSqueeze` (`Gadgets/Transcript.lean`).
  - **Curve group homs (`Gadgets/CurveGroup.lean`)**: `toWeierstrassPoint_{inf,neg,add,double,scalarMulBits}` and `toWeierstrassPoint_injective` connect curve equations to `AddCommGroup`.
  - **Arrays (`Nova/ArrayLemmas.lean`)**: `padPow2Zero_*`, `extract_padPow2Zero*`, and `R1CSShape` padding bounds.
- **`UInt64` & bitvectors**: use **kernel-only `bv_normalize`** together with `Init.Grind.Homo.UInt64` (`@[grind hom]`) — **never `bv_decide`**.
- **Large-modulus hygiene (`PastaField.lean`)**: keep `ZMod n` bridge lemmas parameterized by an opaque `n : ℕ` so `ring` / `simp` / `grind` never unfold 255-bit moduli (`Pasta.p`, `Pasta.q`) in `whnf`.

### 4. Proof-side curve, protocol & imperative models

- **Proof-only unification**: keep all curve/field/protocol unification models (`MontLimbs4Model` in `PastaField.lean`, `TonelliSqrtModel` in `Field/Sqrt.lean`, `FlatCurveModel` / `FlatXYZZModel` in `Curve/Model.lean`, `FlatMSMModel` in `Curve/MSM.lean`, and `(wLen, eLen)`-parameterized `LawfulCommitmentCurve` / `SatRelaxedAt` in `Nova/CommitmentModel.lean`) strictly in `proofs/BellaNovaProofs/`. Never introduce polymorphic typeclasses into concrete hot loops in `BellaNova/`.
- **`Except` provers/verifiers & transcripts**: verify `Except String` protocols with `Std.WP` `vcgen` (`except_eq_ok_of_triple_bot` with `eposts := ⊥` for completeness; `except_of_triple_top` with `eposts := ⊤` + named `Prop` spec `structure`s for soundness) and share pure `initTranscript` helpers across provers, verifiers, and theorem statements (`BellaNova/Nova/{IPA,RelaxedNIFS,Spartan,CompressedSNARK}.lean`).
- **`Id.run do` loops & parallelism**: prove imperative loops using `Std.Do` / `Std.WP` range invariants (zero `__do_jp` references or copied loop bodies) and `BellaNova.Util.Parallel` / `BellaNovaProofs.Util.Parallel` (`parallelChunks_eq_seq`, `parallelChunkAll_eq_seq`, `parallelMap_eq_ofFn`).

## Git commits & Review guide

Keep a clean git history with small, focused commits separated by concern:

- Make one logical change per commit; keep both `lake build --wfail && lake test` and `cd proofs && lake build --wfail` green at every commit.
- Every commit must prepend a new sequential entry (`## [RG-<n>] <commit subject> (<YYYY-MM-DD>)`, newest first, never reusing a number) to `docs/review-guide.md` highlighting top-level specifications, design trade-offs, public APIs, and soundness boundaries (omitting routine tactic boilerplate), and include a `Review-Guide: RG-<n>` trailer in the commit message.
- Keep `docs/` (`README.md`, `requirements.md`, `decisions.md`, `open-questions.md`, `TODO.md`, `log.md`, `review-guide.md`) current in the same session whenever design choices, requirements, or backlog items change.
