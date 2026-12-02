# Review guide

A per-commit checklist of the top-level items that warrant human verification and validation ([D16](decisions.md)).

## Conventions

- Entries are tagged sequentially (`RG-1`, `RG-2`, …; numbers are never reused) and ordered **newest first**.
- Each commit includes a `Review-Guide: RG-<n>` trailer in its commit message.
- Focus on top-level specifications, design trade-offs, public APIs, `@[extern]` primitives, and soundness boundaries; skip routine boilerplate and tactic scripts.

---

## [RG-3] Wire VCVio into bellanovaProofs and add Nova protocol foundations (I1) (2026-12-02)

Completes Wave `I1` of `docs/nova-protocol-security-design.md` (`D17`): wires `Verified-zkEVM/VCVio` into `bellanovaProofs` (`proofs/lakefile.toml`) and implements the algebraic/typeclass foundation bridge in `proofs/BellaNovaProofs/Nova/Protocol/Foundations.lean`.

- **Proofs-only Lake dependency & `D16` axiom hygiene (`proofs/lakefile.toml`, `proofs/lake-manifest.json`, `lakefile.toml`)**:
  Verify `bellanova` (`./lakefile.toml`) remains completely untouched with zero external dependencies (`D1`), `proofs/lakefile.toml` pins `VCVio` at `e67ca152d12e319fbb1d733c5b4d5431f06ea2e8` sharing the exact `mathlib @ v4.36.0` revision (`fc4f59e577feb1a4956671bc04ac18aaaf8cd842`), and all imported `VCVio` theorems (`VectorPedersen`, `DiscreteLogRelation`, `Rewinding.thresholdFinder_sound`, `FiatShamir.euf_cma_bound`, `prEvent_eval_eq_zero_univ_le_div`) depend solely on `[propext, Classical.choice, Quot.sound]`.
- **`FieldModel`, Pasta `$ᵗ` samplers, & `VectorPedersen` bridges (`proofs/BellaNovaProofs/Nova/Protocol/Foundations.lean`, `proofs/BellaNovaProofs.lean`)**:
  Verify `FieldModel.equivFin` / `finEnum` (kept as named `@[instance_reducible]` definitions to avoid colliding with `VCVio`'s `FinEnum (ZMod n)`), `O(1)` `FieldModel.equivFinUnits` / `unitsFinEnum` (`Fin (modulus F - 1) ≃ Fˣ`, avoiding `O(p)` `Subtype.finEnum` enumeration), global `FinEnum` instances for `PallasFp`, `VestaFp`, `PallasFpˣ`, and `VestaFpˣ` (`pasta_sampleable_fullSupport`), definitional `FieldModel.moduleOfOrderDvd` (`r • P = (FieldModel.toNat r) • P`), and `commitBlindedAffine_eq_vectorPedersen` (`pallas_*` / `vesta_*`).

## [RG-2] Add Nova cryptographic protocol security blueprint and VCVio decision (2026-12-02)

Migrates the Nova protocol cryptographic verification survey, decision (`D17`), boundary proposals (`P1`–`P4`), and 4-wave execution blueprint (`I1`–`I4`) into `BellaNova.lean`.

- **Framework selection (`docs/decisions.md` `D17`, `docs/prior-art.md`)**:
  Verify the choice of `Verified-zkEVM/VCVio` (`Option B`, confined strictly to `proofs/lakefile.toml` per `D1` and verified `D16`-compliant) over custom `PMF` definitions or `ArkLib` (`Option A`).
- **Boundary proposals (`docs/open-questions.md` `P1`–`P4`)**:
  Review the four proposed security-model boundaries before Wave `I2`–`I4` execution: `P1` (two-tier $N = O(1)$ plain-ROM vs. arbitrary-$N$ Nova Theorem 4 IVC knowledge soundness), `P2` (compression-layer `PerfectHVZK` + per-cycle `BlindingSchedule` IVC trace hiding for `CompressedSNARK`), `P3` (prefix-free `ByteTranscript` framing injectivity, $< 2^{-1024}$ rejection-sampling bound, and constructive `DiscreteLogRelation` / `dlogExperiment` binding reduction with zero runtime edits), and `P4` (`I1`–`I4` wave staging).
- **Technical specification (`docs/nova-protocol-security-design.md`)**:
  Verify §3.1 (`k = 3` 3-challenge requirement for both `NIFS` and `RelaxedNIFS` due to the quadratic R1CS residual), §3.2 (`(2, 5^k, 2)` threshold challenge tree for blinded Schnorr ZK-IPA so 5 challenges in $F^\times$ yield $\ge 3$ distinct squares $u_j^2$, plus `w ∈ Fˣ` `U_ipa` inner-product discharge), and §3.3–§5 (3-stage Spartan `RoundByRound` + `SchwartzZippel` error bounds, `otpMaskMap_bijective` witness-masking simulation, and ROM Fiat–Shamir lift).

## [RG-1] Initial standalone BellaNova.lean library and formal verification suite (2026-12-02)

Initial standalone release of `BellaNova.lean` (`bellanova` runtime package + `bellanovaProofs` Mathlib verification package).

- **Two-package zero-dependency boundary (`lakefile.toml`, `proofs/lakefile.toml`, `BellaNova.lean`, `proofs/BellaNovaProofs.lean`)**:
  Verify `bellanova` builds as a pure library with zero external Lake dependencies and zero Mathlib imports, `BellaNova/Field/Limbs4.lean` contains the sole `@[extern]` primitive (`mulHi` with bit-identical pure-Lean fallback), and `bellanovaProofs` (`subDir = "proofs"`) verifies against `mathlib @ v4.36.0` with zero `sorry`/`admit`/`native_decide`/`bv_decide`/`maxHeartbeats`/`maxRecDepth` and strictly `[propext, Classical.choice, Quot.sound]` axioms.
- **`StepCircuit` typeclass & Nova setup/verification contract (`BellaNova/Nova/{StepCircuit,Augmented,IVC}.lean`, `proofs/BellaNovaProofs/Nova/{StepContract,IVC,PedersenBridge,CompressedSNARK}.lean`)**:
  Verify `class StepCircuit F C arity Advice` (`ofPure`, `FnStepCircuit`, `ofPubShape`, `validateNoPub`), zero-runtime-overhead `@[inline, specialize]` synthesis in `PublicParams.setup`, `LawfulStepCircuit.of_relocVerified`, and promoted `ValidNovaGenerators` / `ValidNovaCompressionGenerators` / `NovaIVCHashCollision`.
- **Protocol domain tags, wire magic, & application-agnostic hygiene (`BellaNova/Gadgets/{DomainTag,Cons}.lean`, `BellaNova/Nova/{Digest,Transcript,CompressedSNARK}.lean`)**:
  Verify `DomainTag.appCustomTag (appId : Nat) := customTag (64 + appId)` (`appCustomTag_not_mem_registryTags`), `"bellanova/nova/..."` SHA-256 domain tags, `"BNVACS01"` `CompressedSNARK` wire magic, generic tagged hash-pointer framing in `Cons.lean`, neutral `@[circuit_norm]`/`@[circuit_sym]`/`circuit_sym_simp` proof attributes, and zero downstream Lurk references across `BellaNova/`, `BellaNovaTests/`, and `proofs/BellaNovaProofs/`.
