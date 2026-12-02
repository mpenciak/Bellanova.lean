module

public import BellaNova.Circuit.PubInput

/-!
# Nova Step Circuit Typeclass and State Adapters

Provides an `arecibo`-style `StepCircuit` typeclass (`docs/decisions.md` D90) decoupling the Nova
folding and compression stack from downstream applications:

- **`StepCircuit F C arity Advice`**: typeclass implemented by any user step-circuit configuration
  `C` over field `F`, with type-level state width `arity` and per-step prover advice `Advice`
  (`Unit` when no external hints are needed). Synthesized once at setup time (`D6`, `D7`) with
  strictly zero hot-loop proving or verification overhead.
- **`StepCircuit.ofPure`**: convenience constructor for pure (`Advice = Unit`) step circuits.
- **`FnStepCircuit F arity Advice`** (`FnStepCircuit.ofPure`, `StepCircuit.toFn`): first-class
  packaged step circuit value implementing `StepCircuit`, convenient for inline/anonymous circuits.
- **`StepCircuit.ofPubShape`** (`encodeStateShape`, `decodeStateShape`): zero-constraint adapter
  lifting a typed-state circuit `S (Lin F) → Circuit F H (S (Lin F))` over any `[PubShape S]` into
  a `StepCircuit` of width `PubShape.pubWidth (T := S)`.
- **`StepCircuit.validateNoPub`**: build-time guard rejecting step circuits that emit raw
  `.var (.pub _)` references when synthesized on `.aux` input wires (`AUD-22`).
-/

@[expose] public section

namespace BellaNova.Nova

open BellaNova

/-! ## Syntactic `.pub`-Freedom Helpers (`AUD-22`) -/

/-- Whether a linear combination `l` references any public-input variable `.var (.pub _)`. -/
def linHasPub {F : Type} : Lin F → Bool
  | .var (.pub _) => true
  | .var (.aux _) => false
  | .const _ => false
  | .add a b | .sub a b => linHasPub a || linHasPub b
  | .neg a | .scale _ a => linHasPub a

/-- Whether a circuit operation references any public-input variable `.var (.pub _)`. -/
def opHasPub {F H : Type} : Op F H → Bool
  | .enforce a b c _ => linHasPub a || linHasPub b || linHasPub c
  | .alloc _ | .allocN _ _ | .enter _ | .exit | .fail _ => false

/-! ## `StepCircuit` Typeclass & Companion Wrappers -/

universe u

/-- An `arecibo`-style IVC step computation `z_i ↦ z_{i+1}` over field `F` with state width `arity`
and per-step prover advice `Advice` (`Unit` when no external hints are needed; `D6`, `D90`).

### Dual-synthesis and relocatability contract (`AUD-22`)

`PublicParams.setup` synthesizes `StepCircuit.synthesize step` **twice**:
1. Standalone (`compiledStep`) at starting aux index `0` with `numPub = arity`, passing
   `zi = PubShape.pubWires (T := Vec arity) 0` (`.var (.pub 0..arity-1)`).
2. Embedded inside `primaryAugmentedBody` at starting aux index `n₀ > 0` with `numPub = 2`,
   passing `.aux` input wires `zi` where `.var (.pub 0..1)` are the augmented circuit's IVC state
   hashes.

Implementations MUST therefore satisfy:
- **No raw `pubInput`**: when given `.aux`-only input wires `zi`, `synthesize` must not emit any
  `.var (.pub _)` in its operations or output `Lin`s (checked at setup/compile time by
  `StepCircuit.validateNoPub`).
- **Relocatable causal witnesses**: witness generators must be causal (`GadgetCausal`), depend on
  prover advice only through the supplied `H → Advice` projection, and read wire values only via
  `Lin.eval env` on `zi` and previously allocated wires (never inspecting `env.pub` or hardcoded
  aux indices). -/
class StepCircuit (F : Type) [PrimeField F] (C : Type u)
    (arity : outParam Nat) (Advice : outParam Type) where
  /-- Synthesize one step `z_i ↦ z_{i+1}` in-circuit, reading user advice via `H → Advice`. -/
  synthesize : C → ∀ {H : Type},
    (H → Advice) → Vector (Lin F) arity → Circuit F H (Vector (Lin F) arity)

/-- Build a pure (`Advice = Unit`) `StepCircuit` instance without mentioning `Advice` or `proj`. -/
@[instance_reducible, inline] def StepCircuit.ofPure {F : Type} [PrimeField F]
    {C : Type u} {arity : Nat}
    (synth : ∀ {H : Type}, C → Vector (Lin F) arity → Circuit F H (Vector (Lin F) arity)) :
    StepCircuit F C arity Unit where
  synthesize c {_} _ z := synth c z

/-- First-class packaged step circuit value over field `F` with state width `arity` and per-step
prover advice `Advice` (defaults to `Unit`). Implements `StepCircuit` directly. -/
structure FnStepCircuit (F : Type) (arity : Nat) (Advice : Type := Unit) : Type 1 where
  /-- Synthesize one step `z_i ↦ z_{i+1}` in-circuit. -/
  synthesize : ∀ {H : Type},
    (H → Advice) → Vector (Lin F) arity → Circuit F H (Vector (Lin F) arity)

instance {F : Type} [PrimeField F] {arity : Nat} {Advice : Type} :
    StepCircuit F (FnStepCircuit F arity Advice) arity Advice where
  synthesize fn := fn.synthesize

/-- Construct a pure (`Advice = Unit`) `FnStepCircuit` from an advice-free synthesis function. -/
@[inline] def FnStepCircuit.ofPure {F : Type} {arity : Nat}
    (synth : ∀ {H : Type}, Vector (Lin F) arity → Circuit F H (Vector (Lin F) arity)) :
    FnStepCircuit F arity Unit where
  synthesize {_} _ z := synth z

/-- Erase a concrete `StepCircuit` configuration `c : C` to a `FnStepCircuit F arity Advice`
with definitionally identical `StepCircuit.synthesize`. -/
@[inline] def StepCircuit.toFn {F : Type} [PrimeField F]
    {C : Type u} {arity : Nat} {Advice : Type}
    [StepCircuit F C arity Advice] (c : C) : FnStepCircuit F arity Advice :=
  ⟨StepCircuit.synthesize c⟩

@[simp] theorem StepCircuit.synthesize_toFn {F : Type} [PrimeField F]
    {C : Type u} {arity : Nat} {Advice : Type}
    [StepCircuit F C arity Advice] (c : C) {H : Type} :
    StepCircuit.synthesize (F := F) (H := H) (StepCircuit.toFn (F := F) c) =
      StepCircuit.synthesize (F := F) (H := H) c := rfl

/-! ## Structured-State `PubShape` Adapter (`D90`) -/

/-- Encode a structured value `s : S α` of `[PubShape S]` into a fixed-width `Vector α (pubWidth S)`
(works both natively for `α = F` and zero-constraint in-circuit for `α = Lin F`). -/
@[inline] def encodeStateShape (S : Type → Type) [PubShape S] {α : Type} [Zero α] (s : S α) :
    Vector α (PubShape.pubWidth (T := S)) :=
  let arr := PubShape.encodePub (T := S) s
  Vector.ofFn fun i : Fin (PubShape.pubWidth (T := S)) => arr.getD i.val 0

/-- Decode a fixed-width state vector `z : Vector α (pubWidth S)` into a structured value `S α`
(works both natively for `α = F` and zero-constraint in-circuit for `α = Lin F`). -/
@[inline] def decodeStateShape (S : Type → Type) [PubShape S] {α : Type} [Zero α]
    (z : Vector α (PubShape.pubWidth (T := S))) : S α :=
  PubShape.decodePub (T := S) z.toArray 0

/-- Build a `StepCircuit` instance from a step body operating over any structured `[PubShape S]`
wire container (`arity := PubShape.pubWidth (T := S)`), adding zero R1CS constraints or wire
allocations. -/
@[instance_reducible, inline] def StepCircuit.ofPubShape {F : Type} [PrimeField F]
    (S : Type → Type) [PubShape S] {C : Type u} {Advice : Type}
    (synth : ∀ {H : Type}, C → (H → Advice) → S (Lin F) → Circuit F H (S (Lin F))) :
    StepCircuit F C (PubShape.pubWidth (T := S)) Advice where
  synthesize c {_} proj zi := do
    let sOut ← synth c proj (decodeStateShape S zi)
    pure (encodeStateShape S sOut)

/-! ## Build-Time `.pub`-Freedom Validation (`AUD-22`) -/

/-- Validate at circuit build time that `StepCircuit.synthesize step` emits no raw `.var (.pub _)`
references in any constraint or output `Lin` when synthesized on fresh `.aux` input wires
(`AUD-22`). -/
def StepCircuit.validateNoPub {F : Type} [PrimeField F]
    {C : Type u} {arity : Nat} {Advice : Type}
    [StepCircuit F C arity Advice] (step : C) : Except String Unit :=
  let dummyZi : Vector (Lin F) arity :=
    Vector.ofFn fun i : Fin arity => .var (.aux i.val)
  let (outWires, ops) := (StepCircuit.synthesize step id dummyZi).build arity
  if ops.any opHasPub then
    .error "StepCircuit.validateNoPub: step circuit references raw public input (.pub) in constraints"
  else if outWires.toArray.any linHasPub then
    .error "StepCircuit.validateNoPub: step circuit references raw public input (.pub) in output wires"
  else
    .ok ()

end BellaNova.Nova
