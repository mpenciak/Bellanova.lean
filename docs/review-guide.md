# Review guide

A per-commit checklist of the top-level items that warrant human verification and validation ([D16](decisions.md)).

## Conventions

- Entries are tagged sequentially (`RG-1`, `RG-2`, …; numbers are never reused) and ordered **newest first**.
- Each commit includes a `Review-Guide: RG-<n>` trailer in its commit message.
- Focus on top-level specifications, design trade-offs, public APIs, `@[extern]` primitives, and soundness boundaries; skip routine boilerplate and tactic scripts.

---

## [RG-6] Complete Milestone I Nova protocol security proofs (I2–I4) (2026-12-09)

Discharges all `63` remaining `sorry` obligations (`70/70` top-level theorems proved) across Waves `I2`–`I4`, completing Milestone `I` (`D17`–`D30`).

- **Wave `I2`–`I4` proof commits (`f46e6b6`..`7b32ea0`, `proofs/BellaNovaProofs/Nova/Protocol/`)**:
  Verify the 9 module proof commits in topological order: `PedersenSecurity` (`f46e6b6`, 7/7), `NIFSSecurity` (`25f0777`, 6/6), `IPASecurity` (`3eee8c3`, 4/4), `Completeness` (`1d2be33`, 6/6), `SpartanSecurity` (`9e79cfe`, 3/3), `ROMZK` (`0c08b5f`, 1/1), `TranscriptROM` (`ba0aa57`, 17/17), `Composition` (`8414dcd`, 8/8), and `ROMSoundness` (`7b32ea0`, 11/11).
- **Strict spec preservation & runtime isolation (`git diff 0c675d3..7b32ea0`)**:
  Verify zero edits to `BellaNova/`, `BellaNovaTests/`, or `proofs/BellaNovaProofs/Nova/Protocol/{Foundations,Defs,Spec}.lean`; verify that across all 9 wave modules only the `63` `-  sorry` lines were removed (all tentative `D27` call/error constants proved as stated without adjustment); and note the 4 `set_option linter.unusedVariables false in` annotations immediately preceding the unchanged `{pallas,vesta}_{ipa,spartan}_rom_knowledge_soundness` declarations in `ROMSoundness.lean` so their existing non-dependent `(hU : ...) (hUS : ...)` spec binders pass `--wfail` without altering theorem signatures.
- **Private `Internal/` helper submodules (`proofs/BellaNovaProofs/Nova/Protocol/Internal/`)**:
  Verify the 12 helper submodules (`ROMSoundness{Core,Stage4,Stage4Err,IPA,Spartan}` and `Composition{Core,Calls,Prefill,Stage4Err,SpartanErr,SpartanStages,Final}`) are imported exclusively via private `import` (never `public import`) inside `ROMSoundness.lean` and `Composition.lean`, preserving `Nova/Protocol/Spec.lean`'s public API unchanged.
- **Trusted-boundary & full-build audit (`D16`)**:
  Confirm `lake build --wfail && lake test` (`88` jobs, all tests passed), `cd proofs && lake build --wfail` (`7,302` jobs, `0` warnings, `0` sorries), `#print axioms` on all `70/70` public theorems strictly $\subseteq$ `[propext, Classical.choice, Quot.sound]`, and zero `sorry` / `admit` / `native_decide` / `bv_decide` / custom `axiom` / `maxHeartbeats` / `maxRecDepth` in code.

## [RG-5] Lock D22 Spec Wave decisions (D23–D30), unify on NovaROSpec, and add sampled-basis DLog reduction (2026-12-08)

Finalizes and approves the `D22` Spec Wave gate (`D23`–`D30`), clearing all open questions before launching the `I2`–`I4` proof swarm.

- **Unified `NovaROSpec` protocol (`D28`, `Defs.lean`, `TranscriptROM.lean`, `Completeness.lean`, `ROMZK.lean`, `Composition.lean`, `Spec.lean`)**:
  Verify `romProveCompressedSNARKFull` mirrors `Vesta.NIFS.proveChecked` + `romProveCompressedSNARK` over `NovaROSpec` (anchored in `romProveCompressedSNARK_eq_runtime` under `concreteNovaROImpl`), `compressedSNARK_rom_distributional_complete` runs against `(romProveCompressedSNARKFull, romVerifyCompressedSNARKFullOut)`, and `simCompressedLayerA` / `simCompressedIVC` / `layerBHashReduction` / `compressedSNARK_{layerA,endToEnd}_rom_zk` operate over `NovaROSpec.QueryCache` (lazily evaluating `VestaNIFSROSpec` on `preCache` and programming `Sha256ROSpec` via `liftSha256CacheProg`).
- **1-shot fixed-`u` & sampled-basis DLog reductions (`D29`, `ROMSoundness.lean`, `Composition.lean`)**:
  Verify `dlogAdversaryOfFixedUROMExperiment` (`a i • Y + b i • g` on `.inl i` with fixed `g` on `.inr ()`), `romExtraction_dlrHit_fixedU_le_dlogExperiment` (`1 / |F|` loss), `publicParamsWithSampledBases` (via `PublicParams.fromComponents` + `GeneratorParams.ofGens`), and `compressedSNARK_sampledBasis_dlr_le_dlog`.
- **§3.3 call-bound alignment, trivial-precondition corollary, & decision registry (`D23`–`D30`, `ROMSoundness.lean`, `Composition.lean`, `docs/{decisions,open-questions,TODO,README,nova-protocol-security-design,log}.md`)**:
  Verify all 8 §3.3 sub-protocol ROM theorems bind `expectedCalls` under `IsROQueryBound prover Q` (matching `CompressionBoundaryRewinderSpec`), `compressedSNARK_endToEnd_soundness_trivialPre` is proved cleanly from `compressedSNARK_endToEnd_soundness`, and `I5`–`I8` / `Q1`–`Q6` are promoted to `D23`–`D30`.

## [RG-4] Add Nova protocol security Spec Wave and split into parallel wave modules (D22) (2026-12-08)

Lands the reviewed `D22` specification gate for Milestone `I` (cryptographic completeness, interactive & ROM knowledge soundness, and Layer-A/Layer-B zero-knowledge) together with the upstream runtime/proof prerequisites, split into an acyclic wave module DAG ready for parallel swarm implementation once `I5`–`I8` and `Q1`–`Q6` in `docs/open-questions.md` are resolved.

- **In-circuit running-instance checks (`BellaNova/Gadgets/NovaFold.lean`, `BellaNovaTests/GadgetsNova.lean`, `proofs/BellaNovaProofs/Gadgets/NovaFold.lean`, `proofs/BellaNovaProofs/Nova/{Augmented,NIFS}.lean`, `D11`)**:
  Verify `cycleNovaNIFSVerifyCheckedWith` enforces on-curve `running.commW`/`running.commE`, canonical limbs on `running.x`, and strict no-wrap `running.u < min(|F|, m) - 2^challBits` so backward IVC unwinding converts circuit satisfaction directly into native `{Pallas,Vesta}.NIFS.VerifyProp` without external running-instance side-conditions (`Q3` records the `+1,040`-constraint trade-off).
- **Choice-free candidate-extractor unwinding & `ValidNovaZKGenerators` (`proofs/BellaNovaProofs/Nova/{IVC,CompressedSNARK,PedersenBridge,Protocol/Foundations}.lean`)**:
  Verify `unwindIVCPadded_oracle_preTrace` / `unwindIVCPadded_oracle_trace_sound` over `NIFSOpeningOracle` and explicit `AugmentedDecoder` (`I5`, `I7`), `RecursiveSNARK.step_complete_of_verify_exact`, `ValidNovaZKGenerators` (`h ≠ ∞` and prime Pasta curve cardinalities), `LawfulRNIFSCurve`, and zero `sorry` / standard Lean axioms across all non-Spec-Wave modules.
- **Swarm-ready Spec Wave split (`proofs/BellaNovaProofs/Nova/Protocol/{Defs,PedersenSecurity,NIFSSecurity,IPASecurity,SpartanSecurity,TranscriptROM,Completeness,ROMSoundness,ROMZK,Composition,Spec}.lean`)**:
  Verify `Defs.lean` is `sorry`-free and passes `--wfail`; all `67` top-level protocol statements (`6` proved, `61` `sorry`-bodied) are partitioned across the 9 parallel wave modules with identical public names/signatures re-exported by `Spec.lean`; no definition depends on `sorryAx` (`CompressionBoundaryRewinderSpec` avoids `Classical.choose` on Theorem 3.4A); and `docs/open-questions.md` accurately captures the remaining pre-swarm decisions (`I5`–`I8`, `Q1`–`Q6`).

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
