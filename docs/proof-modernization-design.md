# Proof Suite Modernization & Automation Architecture (`G`)

This document is the authoritative specification and wave-ordered implementation blueprint for
modernizing `proofs/BellaNovaProofs/` (and small, benchmark-neutral supporting hooks in `BellaNova/`) using
Lean `v4.36.0`'s `SymM`-backed `Std.WP` + `vcgen`, `Std.Do` / `mvcgen`, `@[grind]` (`@[grind hom]`,
`@[grind hom_pred]`, Gröbner-basis `Grind.Field`, `cutsat`), kernel-only `bv_normalize`,
`register_sym_simp`, and proof-side curve/protocol/VM abstractions (`TODO.md` Milestone `G`;
decisions `D85`–`D88` in [decisions.md](decisions.md), extending `D4`, `D14`–`D16`, `D22`–`D27`,
`D31`, `D40`–`D41`, `D60`, `D72`–`D73`, `D75`–`D76`, `D78`, `D82`).

Every architectural choice in this document is **Decided** (`D85`–`D88`). Agents implementing any
slice of `G` must follow the exact invariants, typeclass boundaries, `Std.WP`/`vcgen` conventions,
and file-ownership waves specified here; if an unforeseen design choice arises while writing code,
record it as an `I` entry in [open-questions.md](open-questions.md) per [`AGENTS.md`](../AGENTS.md).

---

## 1. Baseline Diagnosis, Goals & Fixed Invariants

### 1.1 Quantitative Baseline

Across `proofs/BellaNovaProofs/`, **66 files** currently total **94,372 lines** of Lean `v4.36.0` proofs
verifying ~19,639 lines of runtime code (`4.8×` proof-to-code ratio):

| Subsystem | Files | Current Lines | Target Lines | Key Multiplier Eliminated |
| :--- | ---: | ---: | ---: | :--- |
| **Nova IVC & `CompressedSNARK`** (`Nova/*`) | 11 | 27,604 | ~9,000 | Pallas/Vesta + padded/unpadded (`RG-158`) cloning, 15-deep `Except` `by_cases` pyramids, 4× `Task.spawn` loop proofs, inline `tr1..tr4` chains |
| **Gadgets, Causality & DSL Core** (`Gadgets/*`, `Causality/*`, `Tactics*`, `Witness`, `Compiler`, `PublicInput`) | 37 | 26,378 | ~7,400 | 3-pass `Sound`/`Complete`/`Causal` split (`Causality/*` `7,438L`), `child.sound` re-runs inside `Complete`, manual `n + 1 + ...` wire offsets, `mergeSortedAux` 3× copy-paste |
| **Fields, Curves & Pippenger MSM** (`Pasta*`, `Field/Sqrt`, `Curve/*`) | 8 | 13,176 | ~7,000 | 100%-identical Vesta mirrors (`~4,385L`), `accumChunk`/`accumPrepackedChunk` split, whole-loop `Id.run do` copy-pasting, `maxRecDepth 20000` `let`-DAG blowups |
| **Total** | **66** | **94,372** | **~30,400** (`-68%`) | Single-pass VCG, declarative `@[grind]` APIs, zero curve-mirror duplication, $O(N)$ `SymM` elaboration |

### 1.2 Fixed Invariants (Non-Negotiable)

1. **Zero Runtime Slowdown (`D4`, `D40`, `D75`, `D76`, `D87`)**:
   - Hot runtime types and inner loops in `BellaNova/` — `Limbs4`, `PallasFp`, `VestaFp`, flat
     12-`UInt64` `Jacobian`, flat 16-`UInt64` `FlatXYZZ`, `ByteArray` Pippenger bucket windows,
     `evalRow{Vesta,Pallas}Loop`, `computeCrossTermAndSatFast`, and `Lin.eval`/`Compiled.witgen` —
     **must remain concrete and structurally unchanged** so Lean's compiler preserves unboxed
     register layout and zero-RC specialization.
   - Curve, shape, and commitment unification typeclasses (`FlatCurveModel`,
     `LawfulCommitmentCurve`, `LawfulShape`, `ValidNovaGenerators`,
     `Std.WP.WPMonad (Circuit F H)`) live **strictly in `proofs/BellaNovaProofs/`** (`D4`).
   - Any runtime-side helper refactoring (`BellaNova/Util/Parallel.lean`, `initTranscript` helpers) preserves:
     - Zero Mathlib imports and zero new `@[extern]` primitives.
     - Exact R1CS constraint counts (`cycleNovaNIFSVerifyCheckedCompact` = `11,104` constraints, `0` `blowupWarnings`).
     - `lake exe bench` throughput within measurement noise.
2. **Standard Lean Axioms Only (`D41`, `D86`)**:
   - Every theorem in `proofs/` must depend **only** on `[propext, Classical.choice, Quot.sound]`.
   - Zero `sorry`, zero `admit`, zero `native_decide`, and **never `bv_decide`** (`bv_decide`
     introduces `Lean.ofReduceBool`, trusting the compiler evaluator and violating `D41`). For
     `UInt64` and bitvector arithmetic, use `bv_normalize` (kernel-only simp/simprocs) together with
     Lean `v4.36.0`'s `@[grind hom]` rules in `Init.Grind.Homo.UInt64`.
3. **Lean `module` Encapsulation & Large-Modulus Hygiene (`D31`)**:
   - Every `.lean` file in `BellaNova/`, `BellaNovaTests/`, and `proofs/BellaNovaProofs/` begins with `module` and
     compiles with `--wfail` (`0` warnings).
   - Keep internal/proof-carrying structures (`Circuit`'s `Array` accumulator and `wf` field,
     internal tactic caches) inside plain `public section`s without `@[expose]`, exposing only clean
     `public theorem` equational APIs.
   - In `PastaField.lean`, preserve opaque-`n` `ZMod n` bridge lemmas (`n := Pasta.p` / `Pasta.q`
     generalized before `ring`/`grind`) so tactics never reduce 255-bit modulus literals in `whnf`.
4. **Preservation (or Strengthening) of Top-Level Specifications**:
   - All public soundness, completeness, non-vacuity, and security-audit regression theorems across
     `PastaPrime`, `PastaField`, `Field/Sqrt`, `Curve/{Pasta,MSM}`, `Compiler`, `Witness`,
     `PointerStep.prepareTrace` additionally verified to discharge `ExactHonestStep` directly.

---

## 2. Foundational Typeclass & Compiler Fixes (`G1a`, `D86`)

Three small root-level fixes eliminate widespread proof workarounds before downstream refactoring:

### 2.1 Breaking the `[PrimeField F]` / `[FieldModel F]` Diamond

Currently `BellaNova/Nova/Transcript.lean` declares:
```lean
class TranscriptField (F : Type) extends PrimeField F where ...
```
while `proofs/BellaNovaProofs/Field.lean` declares `instance [FieldModel F] : PrimeField F`. On an
abstract type `F [TranscriptField F] [FieldModel F]`, `TranscriptField.toPrimeField` and
`FieldModel`'s `PrimeField F` instance are **not definitionally equal**, forcing `_aux` duplicate
theorems and `subst hpf` rewrites across `Nova/{IPA,Sumcheck,CompressedSNARK}.lean`.

**Specification**:
- Change `TranscriptField` in `BellaNova/Nova/Transcript.lean` from `extends PrimeField F` to an instance
  parameter:
  ```lean
  class TranscriptField (F : Type) [PrimeField F] where
    absorbScalar : ByteTranscript → String → F → ByteTranscript
    absorbArray : ByteTranscript → String → Array F → ByteTranscript
    squeezeScalar : ByteTranscript → String → F × ByteTranscript
    squeezeNonZeroScalar : ByteTranscript → String → F × ByteTranscript
  ```
- Update all `[TranscriptField F]` signatures in `BellaNova/Nova/{Transcript,MLE,Sumcheck,IPA,RelaxedNIFS,Spartan}.lean`
  to `[PrimeField F] [TranscriptField F]`. Now both `TranscriptField F` and `FieldModel F` share the
  single `[PrimeField F]` parameter definitionally (`rfl` on concrete `PallasFp`/`VestaFp` and
  identical instance variable on abstract `F`).

### 2.2 Promoting `FieldModel.charP` to a Typeclass Instance

In `proofs/BellaNovaProofs/Field.lean`:
- Replace `public import Mathlib.Algebra.CharP.Defs` with `public import Mathlib.Algebra.CharP.Basic`.
- Promote `FieldModel.charP` to an instance:
  ```lean
  public instance [FieldModel F] : CharP F (FieldModel.modulus F) := FieldModel.charP
  ```
Because Mathlib's `Mathlib.Algebra.Field.Basic` registers `Field.toGrindField` and
`Mathlib.Algebra.CharP.Basic` registers `[CharP α p] → Lean.Grind.IsCharP α p`, every `[FieldModel F]`
immediately activates Lean `v4.36.0`'s Gröbner-basis `Grind.Field` solver with characteristic
`FieldModel.modulus F`.

### 2.3 Fixing `Lin.compact` Typeclass Scope & `@[circuit_norm, grind =]`

In `proofs/BellaNovaProofs/Compiler.lean`:
- Weaken `Lin.auxBelow_compact`, `Lin.noPub_compact` (and their `mergeSortedAux` helpers) from
  `[FieldModel F]` to `[PrimeField F]` (`scale == 0` filtering and wire-index ordering depend only on
  `BEq`/`Ord`, not `FieldModel`).
- Tag `Lin.eval_compact` and `Lin.eval_compactIfLarge` with `@[circuit_norm, grind =]`.
- Delete the three copy-pasted 103-line `mergeSortedAux_auxBelow` proofs in
  `Causality/{Bits,Poseidon,NonNative}.lean`.

---

## 3. Single-Pass Circuit Verification via `Std.WP` + `SymM` `vcgen` (`G1b`, `G2a`, `D85`)

### 3.1 Unified 4-Mode `CMode` & `Std.WP.WPMonad (Circuit F H)`

Instead of walking every circuit `do`-block 3 to 7 separate times (`*_sound`, `*_complete`,
`*_causal`, `RelocMode` `*_ok`), define a single 4-mode weakest-precondition semantics in
`proofs/BellaNovaProofs/CircuitWP.lean` (re-exported by `Tactics.lean`):

```lean
public inductive CMode (F H : Type) where
  | sound    (env : Env F)         -- arbitrary prover assignment: ConstraintsHold → post
  | complete (h : H) (env : Env F) -- honest prover + advice: Honest → ConstraintsHold ∧ post
  | causal   (noPub : Bool)        -- false = GadgetCausal; true = OpsNoPub ∧ OpsAuxOnlyCausal

public def Lin.wfBelow (noPub : Bool) (n : Nat) : BellaNova.Lin F → Prop :=
  fun l => (if noPub then l.noPub else True) ∧ l.auxBelow n

public def cwp [PrimeField F] (c : Circuit F H α)
    (post : α → CMode F H → Nat → Prop) : CMode F H → Nat → Prop
  | .sound env, n =>
      ConstraintsHold env (c.ops n) →
        post (c.output n) (.sound env) (n + c.size n)
  | .complete h env, n =>
      Honest h env n (c.ops n) →
        ConstraintsHold env (c.ops n) ∧
          post (c.output n) (.complete h env) (n + c.size n)
  | .causal false, n =>
      OpsCausal n (c.ops n) ∧
        post (c.output n) (.causal false) (n + c.size n)
  | .causal true, n =>
      OpsNoPub (c.ops n) ∧ OpsAuxOnlyCausal n (c.ops n) ∧
        post (c.output n) (.causal true) (n + c.size n)
```

Register `Std.WP.WP (Circuit F H) (CMode F H → Nat → Prop) Std.WP.EStackEnd` and
`Std.WP.WPMonad (Circuit F H) (CMode F H → Nat → Prop) Std.WP.EStackEnd`:
- `pure_eq`: `cwp (pure a) post = post a` (proven via `funext mode n; cases mode <;> simp [cwp, ...]`).
- `bind_le_wp_bind`: follows from `Circuit.ops_bind`, `ConstraintsHold` / `Honest` / `OpsCausal` /
  `OpsNoPub` / `OpsAuxOnlyCausal` append splitting, and `Nat.add_assoc`. Crucially, in `.complete h env`,
  the `ConstraintsHold env (c.ops n)` conjunct established on `c` automatically feeds `c`'s soundness
  postcondition into `f`'s completeness precondition — **eliminating all re-invocations of
  `child.sound` inside `*_complete` proofs**.

### 3.2 `RelocVerified` Bundle & Primitive `@[spec]` Library

Define `Spec.RelocVerified` (and `AssertSpec.RelocVerified`), which extends `Verified` (`Sound`,
`Complete`, `GadgetCausal` from `noPub = false`) with relocation-safe `NoPub` + `AuxOnlyCausal`
(`noPub = true`), and provide one bridge theorem `cwp_to_relocVerified` (with a zero-argument
projection `.verified : S.RelocVerified g → S.Verified g` preserving existing downstream signatures).

Provide `@[spec]` triples (with schematic `post` and `eposts`) for:
1. **Core primitives**: `alloc`, `enforce`, `assertZero`, `mul`, `materialize`, `guard`, `fail`,
   `scope`, `pubInput`.
   - Note on `guard cond msg`: when `cond = false`, `Op.fail` makes `ConstraintsHold = False`, so
     `.sound` receives `cond = true` for free, `.complete` emits `cond = true` as a single VC, and
     `.causal _` holds trivially!
2. **Collection combinators**: loop-invariant `@[spec]` rules for `forList`, `forVec`, `forFin`,
   `mapList`, `mapVec`, `foldList`, `foldVec`, `foldFin` parameterized by an index-indexed invariant
   `Inv : Nat → β → CMode F H → Nat → Prop` so bounded loops require zero manual `Nat` induction on
   wire offsets.
3. **Child gadget lifters (`Verified.spec` & `AssertSpec.Verified.spec`)**:
   ```lean
   @[spec] public theorem RelocVerified.spec [PrimeField F] [LawfulShape In] [LawfulShape Out]
       {S : Spec F H In Out} {g : In (Lin F) → Circuit F H (Out (Lin F))}
       (hv : S.RelocVerified g) (x : In (Lin F))
       (post : Out (Lin F) → CMode F H → Nat → Prop) (eposts) :
       Std.WP.Triple (g x)
         (fun mode n =>
           (match mode with
             | .sound env => S.pre (evalShape env x)
             | .complete h env => S.pre (evalShape env x) ∧ S.advice h (evalShape env x)
             | .causal b => AllWires.all (Lin.wfBelow b n) x) ∧
           ∀ out m, n ≤ m →
             (match mode with
               | .sound env | .complete _ env => S.post (evalShape env x) (evalShape env out)
               | .causal b => AllWires.all (Lin.wfBelow b m) out) →
             post out mode m)
         post eposts
   ```

### 3.3 Mandatory `Std.WP` + `vcgen` Technical Rules (Verified on `v4.36.0`)

Every module defining or invoking `Std.WP` / `vcgen` **must** observe these five rules (verified
against the `leanprover/lean4:v4.36.0` implementation in `Std/WP/*` and `Lean/Elab/Tactic/VCGen/*`):

1. **Enable `experimental.vcgen`**: set `set_option experimental.vcgen true` in files calling `vcgen`.
2. **Namespace & Scoped Instances**: always `open scoped Std.WP` (required so `Assertion (CMode F H →
   Nat → Prop)` synthesizes `instCompleteLatticeProp`) and qualify **`Std.WP.Triple`** and
   **`Std.WP.EStackEnd`** inside `namespace BellaNova` (because `BellaNova.Triple` in
   `BellaNova/Circuit/Spec.lean` is the 3-wire `Shape` abbreviation).
3. **Top-Level Reducible Mode Type**: keep `CMode` as a top-level `inductive` (never a local `let`
   binding inside tactic mode, which blocks reducible lattice synthesis).
4. **Never Pass `Std.WP.WP.wp` to Unrestricted `simp`**: `Std.WP.WP.trans_apply_eq` is a `@[simp]`
   lemma that rewrites in reverse against raw `WP.wp` unfolding and causes `simp` loops. Unfold at
   the top-level entry (`cwp_to_relocVerified`) using `dsimp only [Std.WP.WP.wp, cwp]` or targeted
   `rw`.
5. **Keep `∧` and `∀ out m, n ≤ m → ...` at the Outer Lattice Head of `@[spec]` Preconditions**:
   never wrap `match mode with` around the entire precondition. `vcgen`'s built-in `SymM` splitters
   (`splitLatticeOp?` and `splitForallLe?`) inspect the outer `∧` / `∀` spine to separate the
   immediate obligation from the continuation quantifier; placing `∧` and `∀ out m, n ≤ m → ...`
   outside `match mode with` lets `vcgen` step through 50-bind `do` blocks (including inline `let`s,
   `scope`, `if`, `guard`, and tail calls) in $O(N)$ without custom `@[frameproc]`s or `n + size`
   arithmetic.

### 3.4 `LawfulShape` & Generic Shape Gadgets

In `proofs/BellaNovaProofs/Shape.lean` (or `Witness.lean` + `PublicInput.lean`):
- Define `class LawfulShape (S : Type → Type) [Shape S] [AllWires S]` bundling:
  - `all_mono : (∀ x, P x → Q x) → AllWires.all P s → AllWires.all Q s` (`@[grind →]` specialized to
    `Lin.wfBelow` monotonicity `n ≤ m → AllWires.all (Lin.wfBelow b n) s → AllWires.all (Lin.wfBelow b m) s`).
  - `evalShape_congr` / `map_map` laws.
- Provide `LawfulShape` instances for `IdShape`, `UnitShape`, `Pair`, `BellaNova.Triple`, `Vec n`,
  `Limbs k`, `PointShape`, `PtrShape`, and Nova `RelaxedInstanceShape` / `StepIO` shapes, plus
  `LawfulPubShape` laws for `PubShape` allocation offsets.
- Prove generic single-pass `@[spec]` theorems for structural equality assertions (`assertShapeEq`),
  conditional equality assertions (`condAssertShapeEq`), and shape muxes (`selectShape`), replacing
  ~600 lines of bespoke per-record proofs in `Gadgets/NovaAugmented.lean` and ~260 lines of manual
  `offset + k` proofs in `PublicInput.lean`.


- `LawfulStepCircuit.of_relocVerified` derives `OpsNoPub` and `OpsAuxOnlyCausal` directly from the
  `.causal true` mode of any `RelocVerified` `StepCircuit` (`BellaNovaProofs/Nova/StepContract.lean`).

---

## 4. Project-Wide `@[grind]` & `bv_normalize` API (`G1c`, `D86`)

### 4.1 Homomorphism Rules (`@[grind hom]` & `@[grind hom_pred]`)

Configure translation rules into Lean `v4.36.0`'s built-in theory solvers (`Grind.Field`,
`Grind.CommRing`, `Grind.AddCommGroup`, `cutsat`):

1. **Wires → Field (`Lin.eval env : Lin F → F`)**:
   Tag `Lin.eval_const`, `eval_var`, `eval_add`, `eval_sub`, `eval_neg`, `eval_scale`, `eval_zero`,
   `eval_one`, `eval_natCast`, `eval_compact`, and `eval_compactIfLarge` with `@[grind =]`. R1CS
   equations over `Lin F` normalize directly into `Grind.Field F` (e.g., solving Vieta elliptic-curve
   chord identities and `isZero` R1CS systems in 1-line `by grind`).
2. **Field → Bounded `Nat` (`FieldModel.toNat : F → Nat`)**:
   - `@[grind hom_pred] FieldModel.toNat_lt : ∀ x : F, FieldModel.toNat x < FieldModel.modulus F`
     (automatically feeds `0 ≤ toNat x < modulus F` to `cutsat` whenever `toNat x` is internalized).
   - `@[grind =]` on `FieldModel.toNat_zero`, `toNat_one`, `toNat_add_of_lt`, `toNat_mul_of_lt`,
     `toNat_natCast_of_lt`.
   - `@[grind →] FieldModel.natCast_injective_of_lt` (lifts `(a : F) = (b : F)` to `a = b` in `Nat`
     whenever `cutsat` establishes `a < modulus F` and `b < modulus F`).
3. **Curve Points → Abelian Group (`toWeierstrassPoint` / `toMathlib`)**:
   Tag `toWeierstrassPoint_inf`, `toWeierstrassPoint_neg`, `toWeierstrassPoint_add`,
   `toWeierstrassPoint_double`, `toWeierstrassPoint_scalarMulBits`, and `@[grind inj]
   toWeierstrassPoint_injective` so `grind`'s `AddCommGroup` / `NatModule` solver discharges Pedersen
   folding, NIFS cross-term equations, and Schnorr ZK-IPA commitment identities directly.
4. **64-Bit Limbs & Bitvectors (`bv_normalize` + `UInt64` `@[grind hom]`)**:
   - Use Lean `v4.36.0`'s `Init.Grind.Homo.UInt64` (`@[grind hom]` to `Int`/`BitVec 64`) and
     `bv_normalize` for fixed-width shift/mask/window reconstructions (`Curve/MSM.lean`,
     `BellaNova/Field/Limbs4.lean`).
   - **Strict prohibition**: never invoke `bv_decide` (`Lean.ofReduceBool` violates `D41`).

### 4.2 Domain `@[grind]` Rule Sets

| Module | Declarations & Annotations | Boilerplate Replaced |
| :--- | :--- | :--- |
| `Tactics.lean` / `Gadgets/Bool.lean` / `Mux.lean` | `@[grind =] IsBool`, `@[grind →] isBool_mul_zero_of_sum_isBool`, `@[grind =] Lin.wfBelow_mono` | One-hot selector cross-terms (`sel_i * sel_j = 0`), booleanity side conditions, causal watermark transitivity |
| `Gadgets/Transcript.lean` | `@[grind =] stepAbsorbN_mkAbsorb`, `stepSqueezeN_mkSqueeze` | 265 lines of manual `hr0..hr9` SAFE `IOPattern` stepping in `NovaFold.lean` and `NovaAugmented.lean` |
| `Nova/ArrayLemmas.lean` (new) | `@[grind =]` / `@[grind →]` on `padPow2Zero_size`, `padPow2Zero_getElem_lt`, `padPow2Zero_getElem_ge`, `extract_padPow2Zero`, `Array.getD_eq_getElem`, `R1CSShape.numAux_le_ipaKeySize` | Repeated `Array.getD` / `padPow2Zero` / `extract` index-bound proofs across `MLE`, `Sumcheck`, `IPA`, `RelaxedNIFS`, `CompressedSNARK` |

---

## 5. `SymM` Tactics & Pure/Imperative `vcgen` / `mvcgen` (`G1b`, `G2b`–`G2d`, `D85`, `D88`)

### 5.1 `register_sym_simp` & `sym =>` Pipeline (`BellaNovaProofs/Tactics/Sym.lean`)

`maxHeartbeats 4800000`, `Curve/Pasta.lean` `maxRecDepth 20000`, `Curve/MSM.lean` `maxRecDepth 8000`):
- Register a `SymM` simplifier variant `register_sym_simp circuit_sym_simp` configured over `[circuit_norm]`
  and shape evaluation lemmas (`evalShape`, `Lin.eval`). `Sym.Simp` memoizes per hash-consed `ExprPtr`
  and skips proof/typeclass arguments via `ProofInstInfo`, simplifying shared DAGs in $O(\text{DAG size})$.
- Provide a `sym_lift_lets` tactic wrapping `Lean.Meta.Sym.liftLets` / `letToHave` for 12-limb
  `Jacobian` and 16-limb `FlatXYZZ` straight-line coordinate functions (`Curve/Pasta.lean`,
  `Curve/MSM.lean`), eliminating `maxRecDepth 20000` / `8000` and fragile `zeta := false` workarounds.
- Provide a `circuit_verify` macro wrapping `sym => intros; vcgen [...]; ...; finish` so `vcgen`,
  `circuit_sym_simp`, and `grind` share one persistent `SymM` / `Grind.Goal` E-graph across all VCs,
  eliminating every `maxHeartbeats` override in `proofs/`.

### 5.2 `vcgen` on `Except String` Verifiers & Provers + Named Spec Structs + `initTranscript`

1. **`Except ε` `vcgen`**:
   - **Prover completeness** (`prove* = .ok out`): prove `Std.WP.Triple prog Pre (fun r => r = expected) ⊥`
     (`eposts := fun _ => False`). `vcgen` steps forward through `if bad then throw msg` and sub-calls
     in `SymM` without `Eq.ndrec` substitution of massive `witgen` terms (replacing the 148-line
     8× `witgen` copy-paste in `proveStep_recursive_eval` at `Nova/IVC.lean`).
   - **Verifier soundness** (`verify* = .ok ()`): prove `Std.WP.Triple verifyProg True (fun _ => SpecStruct) ⊤`
     (`eposts := fun _ => True`), collapsing 13–15 level nested `by_cases` pyramids (`RecursiveSNARK.verify`,
     `validateIVCHeader`, `IPA.verifyWith`, `Spartan.verifyWith`).
2. **Named `Prop` Specification Structures**:
   Replace fragile right-nested 12-to-18-way `∧`-chains (`isValidForCompression_eq_true_iff`,
   `validateIVCHeader_ok_iff`, `verify_eq_ok_iff`) with named `Prop` `structure`s so adding a header
   bound (`RG-157`) never breaks positional `rcases` destructuring in downstream callers.
3. **Named Transcript Initialization Helpers (`BellaNova/Nova/{IPA,RelaxedNIFS,Spartan}.lean`)**:
   Factor initial transcript absorptions into named pure helpers (`IPACore.initTranscript`,
   `RelaxedNIFSCore.initTranscript`, `SpartanCore.initTranscript`) called by both `prove*` and
   `verify*`, and reference those helpers in theorem statements instead of inlining `let tr1..tr4`
   chains (`RG-156` resilience).

### 5.3 Imperative Loops (`mvcgen` / `forInPureWithInvariant`) & Shared `Parallel.lean`

1. **Imperative `Id.run do` Loops**:
   Replace manual `have hloop` whole-body copy-pasting and `__do_jp` references in `Field/Sqrt.lean`,
   `Curve/Pasta.lean` (`batchToAffine`), `Curve/MSM.lean` (`splitSubWindow`, `accumChunk`), and
   `Nova/*` with `Std.Do` / `Std.WP` range invariants (`[:n]`, `[lo:hi]`, `ForInStep.done` early
   `break`, `Array.modify`).
2. **Shared Parallel Chunking (`BellaNova/Util/Parallel.lean` + `proofs/BellaNovaProofs/Util/Parallel.lean`)**:
   Factor a single `@[inline] @[specialize]` parallel range combinator (`parallelChunks` /
   `parallelChunkAll`) in `BellaNova/Util/Parallel.lean` with a single proof in
   `proofs/BellaNovaProofs/Util/Parallel.lean` showing observational equivalence to sequential evaluation
   (`Task.get (Task.spawn fn) = fn ()`), replacing 4 separate `Std.Legacy.Range.forIn'.loop` +
   `Task.spawn` proofs across `Nova/{RelaxedR1CS,RelaxedNIFS,IPA}.lean` (while verifying zero
   regression on `lake exe bench`).

## 6. Proof-Side Curve & Protocol Unification (`G2b`, `G2c`, `D87`)

### 6.1 `FlatCurveModel` (`PastaField`, `Field/Sqrt`, `Curve/Pasta`, `Curve/MSM`)

Without touching concrete `PallasFp`/`VestaFp`/`Jacobian`/`FlatXYZZ` in `BellaNova/`:
- Define a proof-side `FlatCurveModel` structure/typeclass in `proofs/BellaNovaProofs/Curve/Model.lean`
  capturing the shared field + $y^2 = x^3 + 5$ Weierstrass curve + flat limb projection interface
  satisfied by both `(PallasFp, Pallas.AffinePoint, Pallas.Jacobian, Pallas.FlatXYZZ)` and
  `(VestaFp, Vesta.AffinePoint, Vesta.Jacobian, Vesta.FlatXYZZ)` (and similarly factor shared
  4-limb CIOS Montgomery & Tonelli-Shanks `sqrt` proofs over a proof-side `MontLimbs4Model` in
  `PastaField.lean` and `Field/Sqrt.lean`).
- Prove all Jacobian (`dbl-2009-l`, `madd-2007-bl`, `add-2007-bl`, `batchToAffine`, `scalarMul`),
  `FlatXYZZ`, signed-bucket Pippenger MSM, and Pedersen generator/commitment theorems **once** over
  `[FlatCurveModel C]`, and instantiate Pallas and Vesta as thin 1-line specializations (saving
  ~4,400 lines).
- In `Curve/MSM.lean` (and optionally a tiny shared helper in `BellaNova/Curve/MSM.lean` if `lake exe bench`
  is unchanged), unify `accumChunk` and `accumPrepackedChunk` (`PackedChunk` is `ScalarChunk` at
  `baseStart = 0`), saving ~650 lines.

### 6.2 `(wLen, eLen)`-Parameterized `LawfulCommitmentCurve` (`Nova/*`)

In `proofs/BellaNovaProofs/Nova/CommitmentModel.lean`:
- Consolidate `IPACurveOps`, `RelaxedNIFSOps`, `SpartanOps`, `IPACoreModel`, `CoreBridge`, and
  `PedersenHomomorphic` into a single proof-side `class LawfulCommitmentCurve` relating a scalar field
  `F`, commitment type `Comm`, commitment key `CK`, and Mathlib `AddCommGroup G`.
- Parameterize `SatRelaxedAt (wLen eLen : Nat)` by explicit Pedersen commitment opening lengths
  `(wLen, eLen)`:
  - Unpadded IVC (`RecursiveSNARK` / `NIFS` / `unwindIVC`): `(wLen, eLen) = (shape.numAux, shape.numCons)`.
  - Padded `CompressedSNARK` (`RG-158` / `AUD-40` / `unwindIVCPadded`):
    `(wLen, eLen) = (shape.ipaKeySize, shape.paddedCons)` with constraint satisfaction checked on
    `W.extract 0 shape.numAux` and `E.extract 0 shape.numCons` (which reduces to `W` and `E` when
    `wLen = shape.numAux` and `eLen = shape.numCons`!).
- Prove `RelaxedR1CS` folding, `NIFS`, 3-challenge `RelaxedNIFS` Vandermonde extraction + OTP
  bijection, blinded Schnorr ZK-IPA, Spartan reduction, `PedersenBridge`, and `unwindIVCGeneric`
  **once** over `[LawfulCommitmentCurve ...]`, deriving both Pallas and Vesta and both unpadded and
  padded theorems as thin specializations (~5,400 lines saved).

---
