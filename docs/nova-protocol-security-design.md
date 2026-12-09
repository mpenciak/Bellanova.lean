# Nova Protocol Cryptographic Security Verification (`I`)

This document is the authoritative specification and wave-ordered implementation blueprint for proving the full cryptographic protocol properties—**completeness**, **knowledge soundness** (interactive & Random Oracle Model), and **zero-knowledge** (HVZK & programmable-ROM simulation)—of `BellaNova`'s cycle-of-curves Nova `RecursiveSNARK` (IVC) and Spartan/IPA `CompressedSNARK`, connected directly to the executable runtime implementation in `BellaNova/Nova/*` via [`Verified-zkEVM/VCVio`](https://github.com/Verified-zkEVM/VCVio) (`D17`–`D30` in [decisions.md](decisions.md)).

---

## 1. Baseline, Scope & Non-Negotiable Invariants

### 1.1 Algebraic & Implementation Refinement Baseline (Already Machine-Checked)

`BellaNovaProofs/Nova/*` already proves the deterministic, algebraic, and code-refinement half of Nova directly against `BellaNova/Nova/*` (zero `sorry`, standard Lean axioms only):

1. **Exact executable-to-specification equivalence (`Std.WP` + `vcgen`)**:
   - `verify = .ok _ ↔ SpecProp` characterizations for `NIFS`, `RelaxedNIFS`, `Sumcheck` (deg-2 & deg-3), `IPA` (`IPACore.verifyWith`), `SpartanCore` (`SpartanVerifySpec`), `RecursiveSNARK.{verify,verifyChecked}` (`IVCVerifyProp`), and `CompressedSNARK.{verify,verifyChecked}` (`CompressedVerifyProp`).
   - Bit-for-bit equivalence between native `Pallas.NIFS` / `Vesta.NIFS` and the in-circuit `cycleNovaNIFSVerifyCheckedCompact` verifier (`BellaNovaProofs/Nova/NIFS.lean`).
2. **Deterministic completeness**:
   - End-to-end prover-to-verifier completeness for `RecursiveSNARK.proveSteps` (`ExactHonestStep` & `StepDeterministic`) and `CompressedSNARK.prove` down to concrete `Pallas`/`Vesta` Jacobian curves, signed-bucket Pippenger MSM, and `GeneratorParams` (`BellaNovaProofs/Nova/{IVC,PedersenBridge,CompressedSNARK}.lean`).
3. **Deterministic algebraic building blocks for soundness & witness masking**:
   - 2-challenge linear and 3-challenge quadratic Vandermonde commitment/witness extraction (`pedersen_extract_two_challenges`, `pedersen_extract_three_challenges_rnifs`, `quad_zero_of_three_roots` in `BellaNovaProofs/Nova/{CommitmentModel,RelaxedNIFS}.lean`).
   - Sumcheck round-consistency lemmas and MSB-first `MLE` / `EqPoly` / split-`Z` identities (`BellaNovaProofs/Nova/{MLE,Sumcheck}.lean`).
   - Bijective one-time-pad witness masking `otpMaskMap_bijective` for `RelaxedNIFS` (`BellaNovaProofs/Nova/RelaxedNIFS.lean`).
   - Constructive backward $N$-step IVC unwinding (`RecursiveSNARK.verify_sound`, `unwindIVCPadded_sound`, `CompressedSNARK.verify_sound`) parameterized by deterministic extractor records (`NIFSExtractor`, `CompressedNIFSExtractor`, `RelaxedR1CSSNARKExtractor`; the two NIFS records are idealisations that are not shown to be inhabited, so these are conditional shape lemmas; the probabilistic layer uses the candidate-extractor form `unwindIVCPadded_oracle_preTrace` / `unwindIVCPadded_oracle_trace_sound` over `NIFSOpeningOracle` and an explicit `AugmentedDecoder` instead).

### 1.2 What Milestone `I` Adds (Cryptographic Protocol Layer)

Milestone `I` replaces those deterministic extractor assumptions with machine-checked probabilistic and game-based security proofs in `VCVio`:

1. **Distributional Completeness**: honest proving under uniform randomness (`$ᵗ` / `ProbComp`) and random-oracle transcripts accepts with probability `1` (up to the $< 2^{-1024}$ counter-mode rejection-sampling tail in `ByteTranscript`).
2. **Knowledge Soundness (Interactive & ROM)**:
   - Explicit rewinding and round-by-round reductions bounding knowledge error and reducing soundness breaks to **Discrete-Log Relation (`DiscreteLogRelation`) / Discrete Log (`DiffieHellman.dlogExperiment`)** on Pallas & Vesta and **Poseidon `CollisionResistance`**.
3. **Zero-Knowledge (HVZK & Programmable-ROM Simulation)**:
   - Explicit simulators proved indistinguishable (`EvalDistEq` / `RelTriple`) from real `CompressedSNARK` transcripts using `VectorPedersen.perfectlyHiding`, `otpMaskMap_bijective`, blinded IPA round commitments, Schnorr base blinding, and per-cycle `BlindingSchedule` state-hash salts.

### 1.3 Fixed Invariants

1. **Zero External Runtime Dependencies (`D1`, `D15`)**: `BellaNova/` (`./lakefile.toml`) remains 100% Mathlib-free and external-dependency-free (with monomorphic hot loops; the only runtime update for `D22` was adding in-circuit running-instance curve/canonical-limb/strict-`u` checks in `BellaNova/Gadgets/NovaFold.lean` so backward IVC unwinding requires zero external running-instance validity side-conditions). `VCVio` lives exclusively in `proofs/lakefile.toml` (`bellanovaProofs`).
2. **Standard Lean Axioms Only (`D16`)**: Every public theorem in `BellaNovaProofs` must satisfy `#print axioms` $\subseteq$ `[propext, Classical.choice, Quot.sound]` (zero `sorry`, `admit`, `native_decide`, `bv_decide`, or custom `axiom`s; zero `maxHeartbeats` / `maxRecDepth` overrides).
3. **Lean `module` & `--wfail` Hygiene**: Every new file in `proofs/BellaNovaProofs/Nova/Protocol/` uses `module` and compiles cleanly under `lake build --wfail`.
4. **Application-Agnostic Library Boundary**: Zero references to downstream consumers (`StepCircuit` applications) anywhere in `BellaNova/`, `BellaNovaTests/`, or `proofs/BellaNovaProofs/`.

---

## 2. `VCVio` Dependency & Foundational Bridges (`I1`)

### 2.1 Pinned `VCVio` Package & Module Map (`D17`)

`proofs/lakefile.toml` pins `Verified-zkEVM/VCVio` at revision `e67ca152d12e319fbb1d733c5b4d5431f06ea2e8` (`leanprover/lean4:v4.36.0`, matching `mathlib` `fc4f59e577feb1a4956671bc04ac18aaaf8cd842` bit-for-bit with zero `sorry` / `axiom` / `bv_decide` / `native_decide` across `VCVio` and `ToMathlib`).

| Protocol Obligation in `BellaNova` | Off-the-Shelf `VCVio` Module & Declarations |
| :--- | :--- |
| Oracle monad, uniform sampling `$ᵗ`, measure semantics `𝒟[·]` | `VCVio.OracleComp.ProbComp.Basic`, `VCVio.OracleComp.Constructions.SampleableType.{Basic,Measure}`, `VCVio.EvalDist.EvalDistEq` |
| Vector Pedersen correctness, perfect hiding, & `DLR` / `DLog` binding | `VCVio.Schemes.VectorPedersen` (`scheme`, `correct`, `perfectlyHiding`, `bindingAdvantage_le_relation`, `bindingAdvantage_le_dlog`) |
| Discrete-log relations, `U_ipa` slot discharge, & ROM generator setup | `VCVio.CryptoFoundations.HardnessAssumptions.DiscreteLogRelation` & `.Algebra` & `.RandomOracle` (`RelationWitness.{ofCollision,ofParts,embed,extractLog,discharge}`, `experiment_le`, `queryBasis_empty_evalDistEq_uniform`) |
| Recursive $(k_0, \dots, k_{n-1})$ challenge-tree rewinding (IPA) | `VCVio.CryptoFoundations.Rewinding.{Threshold,ThresholdSound,ThresholdBounds,ThresholdAnalysis}` (`VecTree`, `thresholdFinder`, `thresholdFinder_sound`, `thresholdError_le_sum`) |
| Round-by-round (RBR) IOP soundness (Spartan 3-stage sumchecks) | `VCVio.CryptoFoundations.RoundByRound` (`GameFamily`, `KnowledgeTransitionFamily`, `KnowledgeExtractionFamily`) |
| Multivariate Schwartz–Zippel over `$ᵗ (ι → F)` (`outer_tau`) | `VCVio.OracleComp.Constructions.SampleableType.SchwartzZippel` (`prEvent_eval_eq_zero_univ_le_div`, `prEvent_eval_eq_zero_le_div`) |
| $\Sigma$-protocols, $k$-special soundness, & ROM Fiat–Shamir | `VCVio.CryptoFoundations.SigmaProtocol`, `CoordinateFork.SpecialSoundness` (`KSpeciallySoundAt`), `FiatShamir.Sigma.{KnowledgeExtraction,Security,Fork}` |
| Hash collision resistance & birthday bounds (`ivcStateHash`, NIFS) | `VCVio.CryptoFoundations.HardnessAssumptions.CollisionResistance` (`crExperiment`, `crAdvantage`, `romCRAdvantage_le_birthday`) |
| Relational ZK simulation & quantitative bad-event game hops | `VCVio.ProgramLogic.Tactics` (`RelTriple`, `by_equiv`, `rvcstep`, `HoareTriple`, `by_hoare`, `vcstep`) |

### 2.2 Diamond-Free Algebraic Bridges (`BellaNovaProofs/Nova/Protocol/Foundations.lean`)

1. **`FieldModel` ↔ `FinEnum` / `Fintype` / `SampleableType` without `ZMod` diamonds**:
   - `VCVio` already registers `instance [NeZero n] : FinEnum (ZMod n)` while `BellaNovaProofs/Field.lean` registers `instance [Fact (Nat.Prime p)] : FieldModel (ZMod p)`. Registering a global `instance [FieldModel F] : FinEnum F` would create a `FinEnum (ZMod p)` diamond.
   - Instead, `Foundations.lean` defines computable `FieldModel.equivFin : Fin (FieldModel.modulus F) ≃ F`, `FieldModel.finEnum`, `FieldModel.fintype`, `FieldModel.sampleableType`, and non-zero unit sampling `FieldModel.unitsFinEnum : FinEnum Fˣ` (`card = FieldModel.modulus F - 1`, using `FieldModel.one_lt_modulus`), and registers global `FinEnum` / `Fintype` (hence `SampleableType` via `FinEnum.SampleableType`) instances directly on the concrete Pasta fields **`PallasFp`**, **`VestaFp`**, **`PallasFpˣ`**, and **`VestaFpˣ`** (keeping `Pasta.p` and `Pasta.q` unreduced in `whnf`).
2. **Definitional `Module F G` from prime group order (`FieldModel.moduleOfOrderDvd`)**:
   - Given `[FieldModel F]`, `[AddCommGroup G]`, and `hord : ∀ P : G, FieldModel.modulus F • P = 0`, `FieldModel.moduleOfOrderDvd hord` constructs `Module F G` with scalar action `r • P := (FieldModel.toNat r) • P`.
   - Because `r • P` is **definitionally equal (`rfl`)** to `(FieldModel.toNat r) • P`, `VectorPedersen.commitValue` and `DiscreteLogRelation.representationEval` unify directly with `CommitmentModel`'s `(FieldModel.toNat (v.getD i 0)) • gen i + (FieldModel.toNat r) • H` sums across `BellaNovaProofs/Nova/*`.

---

## 3. Sub-Protocol Knowledge Soundness & `DLR` Reductions (`I2`, `P1`)

All interactive reductions are parameterized polymorphically over `[LawfulCommitmentCurve F Comm Jac CK StdInst RelInst G]` before specializing to `Pallas` (`VestaFp` scalars) and `Vesta` (`PallasFp` scalars).

### 3.1 Single-Step `NIFS` (`3`-Special Soundness)

- **Challenge space**: $C_{\text{NIFS}} := \text{Fin}(2^{128})$ embedded into `F` (`nifsChallBits = 128`, $2^{128} < \min(p, q)$).
- **2-transcript extraction**: Given commitment key `ck` (`LawfulCommitmentKey`), statement `(U_1, u_2)`, prover message `commT`, and two accepting folded witnesses `(W'_0, W'_1)` at distinct challenges $r_0 \neq r_1 \in C_{\text{NIFS}}$:
  1. Apply `pedersen_extract_two_challenges` (`CommitmentModel.lean`) to `commW' = commW_1 + r commW_2` and `commE' = commE_1 + r commT` to extract candidate openings `(W_1, r_{W1})` for `commW_1`, `(W_2, r_{W2})` for `commW_2`, `(E_1, r_{E1})` for `commE_1`, and `(T, r_T)` for `commT`.
  2. By `row_fold_relaxed_quadratic_identity`, each constraint residual $P_i(r) := (Az(r))_i (Bz(r))_i - (u_1 + r)(Cz(r))_i - (E_1 + r T)_i$ is a quadratic polynomial in $r$ whose $r^2$ coefficient is $(Az_2)_i (Bz_2)_i - (Cz_2)_i$. Because the residual has degree `2` in $r$, extraction needs accepting transcripts at **3 distinct challenges** $(r_0, r_1, r_2)$ (the fresh instance is standard R1CS, `u_2 = 1`, with no error term of its own), not `2`.
     > [!IMPORTANT]
     > **3-Challenge Degree-2 Check in `NIFS` (`KSpeciallySoundAt` with $k = 3$)**:
     > Although `commW' = commW_1 + r commW_2` and `commE' = commE_1 + r commT` are *linear* in $r$ (so 2 challenges extract openings for `commW_1, commW_2, commE_1, commT`), the folded R1CS equation $(A(z_1 + r z_2)) \circ (B(z_1 + r z_2)) - (u_1 + r) C(z_1 + r z_2) - (E_1 + r T) = 0$ is **degree 2** in $r$ (`a + r b + r^2 c = 0`, where $c_i = (Az_2)_i (Bz_2)_i - (Cz_2)_i$)! Vanishing at **3 distinct challenges** $r_0, r_1, r_2$ is required for `quad_zero_of_three_roots` (`CommitmentModel.lean` line 340) to conclude $a = b = c = 0$ (unless a third transcript disagrees with the 2-challenge linear opening, which immediately yields a non-trivial `DiscreteLogRelation.RelationWitness` via `RelationWitness.ofCollision`!).
     > Therefore **both `NIFS` and `RelaxedNIFS` use $k = 3$ transcripts** (`NIFS` error $2 / 2^{128} = 2^{-127}$; `RelaxedNIFS` error $2 / (|F| - 1)$):
     > - In `NIFS`: 2 challenges extract `(W_1, W_2, E_1, T)`; the 3rd challenge either agrees on the linear combination `(W_1 + r_2 W_2, E_1 + r_2 T)`—giving 3 roots of the quadratic R1CS error polynomial so `SatRelaxedConstraints W_1 E_1 u_1 x_1 ∧ SatConstraints W_2 x_2` holds—**or** differs from the linear combination while opening the same curve point `commW_1 + r_2 commW_2` / `commE_1 + r_2 commT`, yielding a `DiscreteLogRelation.RelationWitness` on `(ck.gens, ck.h)`!
     > - In `RelaxedNIFS`: 3 challenges $\rho_0, \rho_1, \rho_2 \in F^\times$ directly extract `(W_1, W_2)` (plus collision check on the 3rd challenge for `commW`) and `(E_1, T, E_2)` via `pedersen_extract_three_challenges_rnifs`, and `quad_zero_of_three_roots` yields `SatRelaxedConstraints` on both `U_1` and `U_2` (or a `RelationWitness` if the 3rd `commW*` opening collides)!

### 3.2 Blinded Schnorr ZK-IPA (`(2, 5^k, 2)` Threshold Tree Extraction)

`IPACore.verifyWith` (`BellaNova/Nova/IPA.lean`) runs $k + 2$ challenge rounds over $K = 2^k$ generators:
1. **Round `0` (`w ∈ Fˣ`, threshold $k_0 = 2$)**: scales `U_ipa` to `U_scaled := w • U_ipa`.
2. **Rounds `1 .. k` (`u_j ∈ Fˣ`, threshold $k_j = 5$ per round)**: folds $P_{j+1} = u_j^2 L_j + P_j + u_j^{-2} R_j$ with $G_{j+1} = u_j^{-1} G_{j,L} + u_j G_{j,R}$ and $b_{j+1} = u_j^{-1} b_{j,L} + u_j b_{j,R}$.
3. **Round `k + 1` (`c ∈ F`, threshold $k_{k+1} = 2$)**: Schnorr check $z_1 (G_{\text{final}} + b_0 w U_{\text{ipa}}) + z_2 H = R_{\text{schnorr}} + c P_{\text{final}}$.

Using `Rewinding.thresholdFinder` (`VCVio/CryptoFoundations/Rewinding/ThresholdSound.lean`):
- **Base extraction ($k_{k+1} = 2$)**: two distinct challenges $c_0 \neq c_1$ at fixed $R_{\text{schnorr}}$ give $a_0 := (z_1^{(1)} - z_1^{(0)})(c_1 - c_0)^{-1}$ and $r_{\text{final}} := (z_2^{(1)} - z_2^{(0)})(c_1 - c_0)^{-1}$ opening $P_{\text{final}} = a_0 (G_{\text{final}} + b_0 w U_{\text{ipa}}) + r_{\text{final}} H$.
- **Inductive halving extraction ($k_j = 5$)**: since $u \mapsto u^2$ is at most 2-to-1 on $F^\times$, 5 distinct challenges $u^{(0..4)} \in F^\times$ contain at least 3 challenges with pairwise-distinct squares $X_0, X_1, X_2$. Multiplying $u^2 L_j + P_j + u^{-2} R_j$ by $u^2$ yields a quadratic in $X = u^2$, so `vdm3Coeff` expresses $P_j$ in the round-$j$ folded basis. Equating coefficients across $(G_{j,L}, G_{j,R})$ either satisfies the folded vector linear-independence equations (recovering length-$2^{k-j}$ vector $a_j$ and scalar $y_j$ on $w U_{\text{ipa}}$) or produces a non-trivial `DiscreteLogRelation.RelationWitness` lifted along the invertible generator-folding matrix to `(G[0..K), H, U_ipa)`.
- **Inner-product discharge ($k_0 = 2$)**: two distinct $w_0 \neq w_1 \in F^\times$ give two representations $C + v_u w_m U_{\text{ipa}} = \langle a^{(m)}, G \rangle + y^{(m)} w_m U_{\text{ipa}} + r^{(m)} H$ ($m \in \{0, 1\}$). By `DiscreteLogRelation.RelationWitness.discharge`, either $(a^{(0)}, r^{(0)}) = (a^{(1)}, r^{(1)})$ and $\langle a^{(0)}, \widetilde{\text{eq}}(r_u) \rangle = v_u$ (a valid multilinear evaluation opening of $C$!), or subtracting yields a non-trivial `RelationWitness` on `(G[0..K), H, U_ipa)`.
- **Tree threshold error** (`Rewinding.thresholdError_le_sum`):
  $$\varepsilon_{\text{IPA}}(k) \le \frac{1}{|F| - 1} + \frac{4 k}{|F| - 1} + \frac{1}{|F|} = \frac{4 k + 1}{|F| - 1} + \frac{1}{|F|}.$$

### 3.3 Full 4-Stage Split-`Z` Spartan + ZK-IPA (`spartanStage4DoubleCheck`)

To avoid any quantifier reversal between Stage 4 commitment extraction and Stages 1–3 Sumcheck challenges, `spartan_full_interactive_knowledge_soundness` composes Stages 1–3 Sumcheck interaction with Stage-4 `(alpha, w, us, c)` threshold rewinding (`(2, 2, 5^k, 2)` tree, `8 · 5^k` expected calls) and the computable 2-run unsat commitment-collision guard `spartanStage4DoubleCheck` (`VCVio.Algorithms.FirstSuccess.run`, total expected calls `≤ 16 · 5^k`, interactive error `(4 s_x + 2 s_y + 2 k + 5) / |F| + ε_IPA`):
1. **Stage-4 extraction (`α ∈ F` + `(2, 5^k, 2)` IPA)**: extracts padded openings $(W^*_{\text{pad}}, r_W^*)$ of `commW*` and $(E^*_{\text{pad}}, r_E^*)$ of `commE*` (or a `DiscreteLogRelation` on `ipaBasis`) with $w_u = \widetilde{W^*_{\text{pad}}}(r_u)$ and $e_u = \widetilde{E^*_{\text{pad}}}(r_u)$.
2. **2-run unsat collision guard (`spartanStage4DoubleCheck`)**: if the extracted `W_1` satisfies `isSatRelaxedConstraints`, returns `.inl W_1` immediately; otherwise runs `FirstSuccess.run` (`budget = |F| - 1`, exhaustion error $s(1-s)^{|F|-1} \le 1/|F|$) to obtain a second opening `W_2` and outputs `pedersenOpeningDiff` if $(W_1, r_{W1}) \neq (W_2, r_{W2})$ or $(E_1, r_{E1}) \neq (E_2, r_{E2})$.
3. **Stages 1–3 Sumcheck + `SchwartzZippel`**: conditioned on a unique bound commitment opening $(W^*, E^*)$ violating `SatRelaxedAt`, `spartan_stages123_rbr_schwartzZippel_soundness` bounds acceptance across `(outer_tau, rX, inner_r, rY, batch_beta, rU)` by `(4 s_x + 2 s_y + 2 k + 3) / |F|`.

---

## 4. Zero-Knowledge Specification & Simulation (`I2`–`I3`, `D19`)

Zero-knowledge targets `CompressedSNARK` (`D12`; uncompressed `RecursiveSNARK` carries clear witnesses by design) under `ValidNovaZKGenerators pp` (`ck.h ≠ .inf` plus prime-order Pasta curve cardinalities `#E_Pallas = q`, `#E_Vesta = p`) across two composable layers against 2-stage adaptive `(adv₁, adv₂)` ROM distinguishers:

### 4.1 Layer A — Compression-Layer Perfect HVZK & 2-Stage Programmable-ROM ZK

Conditioned on any valid IVC instance header `(rU1, rU2, l_u2, zi, ri1, ri2)` (**without** `nifsU2` or witnesses) and non-zero challenges (`w, u_j, ρ ∈ Fˣ`):

1. **Standalone `NIFS` & ZK-IPA `PerfectHVZK` (`ζ_zk = 0`)**:
   - `nifs_interactive_perfectHVZK` proves fresh blinders `(rW, rT)` make `(u_2.commW, commT)` identically distributed (`=ᵈ`) to witness-free empty-vector commitments.
   - Simulator $\mathcal{S}_{\text{IPA}}(C, r_u, v_u, w, \vec{u}, c)$ (`simIPAInteractive`) samples independent uniform curve elements $L_j, R_j$ (via $r_{L,j}, r_{R,j} \leftarrow \$^t F$ on $H$), samples $z_1, z_2 \leftarrow \$^t F$, and sets $R_{\text{schnorr}} := z_1 (G_{\text{final}} + b_0 w U_{\text{ipa}}) + z_2 H - c P_{\text{final}}$.
2. **`RelaxedNIFS` + `Spartan` Witness-Masking & `simCompressedLayerA`**:
   - Over `[LawfulRNIFSCurve]`, `relaxedNIFS_otp_perfectHVZK` and `relaxedNIFS_spartan_interactive_perfectHVZK` prove `0` statistical distance between honest compression-branch proving and witness-free `simCompressionBranchInteractive`.
   - Programmable-ROM simulator `simCompressedLayerA` samples witness-free `nifsU2 := ⟨commitBlindedAffine ckSecondary #[] rTnifsSim⟩` and programs both compression branches onto the Stage-1 distinguisher's RO cache `preCache` within `layerAROMZKBound pp Q₁ Q₂ = Q₁ / Pasta.p + s · 2⁻¹⁰²⁴ + sha256BirthdayBound`.

### 4.2 Layer B — End-to-End IVC Cycle-Boundary Hiding (`SaltedPrimaryHashAdversary`)

When an `N`-cycle IVC run uses independent uniform `BlindingSchedule`s per cycle (`rW1, rT1, rW2, rT2, rNext1, rNext2`):
- `ivcHeader_witness_perfectlyHiding` proves in the standard model (`0` hash/ROM assumptions) that all step advices are hidden with `0` statistical loss for all $N \ge 1$ and full header hiding holds with `0` loss at $N = 1$.
- For $N \ge 2$, `layerBHashReduction` gives an explicit black-box per-cycle reduction from 2-stage `CompressedSNARK` distinguishers `(adv₁, adv₂)` to standalone `SaltedPrimaryHashAdversary` (`saltedPrimaryHashHidingAdvantage`), which `saltedPrimaryHash_poseidonROM_bound` bounds by $\le (Q_1 + Q_2) / q$ per cycle in `PrimaryHashROSpec`.

---

## 5. Transcript Framing Injectivity & Coupled ROM Fiat–Shamir Lift (`I3`, `D20`)

To bridge `BellaNova/Nova/Transcript.lean` (`ByteTranscript`) and `BellaNova/Gadgets/Transcript.lean` (SAFE Poseidon) to `VCVio`'s `randomOracle`:

1. **Canonical Prefix-Free Byte Framing & SAFE Sponge Injectivity**:
   - `novaSha256DomainTags_prefixFree_disjoint` covers all 6 SHA-256 domain tags (including `ppDigestMatChunkTag`), and `byteTranscript_framed_stream_injective` proves exact absorption-history injectivity from arbitrary `SegmentHeader` initial states.
   - `safe_novaIOPattern_tag_injective` proves strict `ioPatternTag` injectivity across Nova `[.absorb n, .squeeze 1]` patterns and `protocolDomainSeps`, and `safe_sponge_absorb_injective_or_capacityCollision` states multi-rate duplex sponge injectivity modulo a capacity-lane collision between two distinct permutation inputs occurring in the two absorb traces (`absorbPermInputs`).
2. **Rejection-Sampling Statistical Distance & State-Preserving `SeededRNG`**:
   - Across `transcriptSqueezeMaxAttempts = 1024` counter steps, total variation distance between `sampleFromBase` and `$ᵗ F` (or `$ᵗ Fˣ`) is $< (1 / 2)^{1024}$ (`squeezeTailBound`).
   - `seededRNG_blindingSchedule_refinement` and `seededRNG_compressRandomness_refinement` preserve successor `SeededRNG` counter state (`toSeededRNG`) across multi-step IVC + compression sampling (`compressedSNARK_rom_distributional_complete`).
3. **Coupled Group-Blind ROM Extraction (`evalSeededRerunSpec` + `runROMExtractionExperiment`)**:
   - `withVerifierForkQueries` logs verifier challenge queries inside `progFull`, and `evalSeededRerunSpec` maps them to pure `Nat` birth slots (`RerunView Ans Proj := Option (Proj × List Nat) × List Ans`) so `GroupBlindROMRewinder` forks multi-round trees in $O((Q + 1) \cdot 5^k)$ calls without ever seeing group elements.
   - `runROMExtractionExperiment` executes one designated reference run first and couples extracted witnesses directly to that reference execution under predicate-targeted `IsROQueryBound` (`·.isRight`).

---

## 6. End-to-End IVC & `CompressedSNARK` Composition (`I4`, `D18`)

In `BellaNovaProofs/Nova/Protocol/Composition.lean`, connect the protocol reductions directly to `BellaNovaProofs/Nova/{IVC,CompressedSNARK}.lean` (`LawfulStepCircuit`, `ValidNovaCompressionGenerators`, `ValidNovaZKGenerators`):

1. **`CompressedSNARK` Knowledge Soundness (Two-Theorem Architecture)**:
   - **Theorem 3.4A (`compressedSNARK_compressionBoundary_rom_knowledge_soundness`)**: In `NovaROSpec`, with no computational assumption, for all $N \ge 1$ (`expectedCalls ≤ 162 * (Q + 1) * (5 ^ kPrim + 5 ^ kSec)`), extracting valid padded header witnesses `CompressedHeaderWitnessesValid pp p numSteps z0 p.zi rW1 rW2 l_w2` on the designated reference proof `p` or non-zero Pallas/Vesta `DiscreteLogRelation` on the IPA bases of `pp`. The theorem asserts that some rewinder family, fixed before `pp`, satisfies the predicate `CompressionBoundaryRewinderSpec` (expected-call bound, and `Pr[reference accepts ∧ extraction fails] ≤ compressedSNARKTheorem4ROMError` in the joint experiment `boundaryExperiment`). The end-to-end theorems take a family and a proof of that predicate as arguments; nothing is obtained by `Classical.choose`. The relation branch reduces to `dlogExperiment` for a uniformly sampled basis (`romExtraction_dlrHit_le_dlogExperiment`, proved); for the fixed bases of a concrete `pp` it stays an explicit error term.
   - **Theorem 3.4B (`compressedSNARK_endToEnd_knowledge_soundness`, Nova Theorem 4)**: Composes Theorem 3.4A with the per-fold in-circuit NIFS knowledge hypothesis `IVCNIFSKnowledgeAssumption` (a coupled `(bundle, NIFSOpeningOracle)` distribution with per-cycle failure `≤ ε_nifs`, composed to `2·N·ε_nifs` by `ivc_unwinding_foldFail_le`; this is the paper's standard-model heuristic, since the in-circuit challenge is a concrete Poseidon hash) and explicit Poseidon `CollisionResistance` reductions (`crPrimOfEndToEnd`, `crSecOfEndToEnd`). For depth `≤ N` it bounds, in one coupled experiment, the probability that the reference run accepts and no `PreValidStepWitnessTrace` is extracted for it by `endToEndKnowledgeError`; the trace is a `ValidStepWitnessTrace` whenever `stepSpec.pre z0` holds (`stepChain_of_boundaryUnwindKind`, proved). `compressedSNARK_endToEnd_soundness` is the relational `StepChain` corollary in the real acceptance experiment, under the same hypothesis. The unwinding takes an explicit `AugmentedDecoder` (`D25` in [decisions.md](decisions.md); wire-reading extraction and post-`I4` follow-ups are tracked in [TODO.md](TODO.md)); with `AugmentedDecoder.ofChoice` the statements are non-vacuous, while relational traces do not decode per-step advice (`D23`–`D30`).
2. **`CompressedSNARK` Succinctness, Canonical `"BNVACS01"` Codec, & End-to-End Zero-Knowledge**:
   - `compressedSNARK_succinct_byteSize` and `compressedSNARK_wireCodec_roundTrip_and_canonical` establish exact `numSteps`-independent proof byte size and canonical (unique-encoding) deserialization; this is not proof non-malleability.
   - `compressedSNARK_endToEnd_rom_zk` proves 2-stage adaptive programmable-ROM indistinguishability against witness-and-intermediate-state-free $\mathcal{S}_{\text{IVC}}(\text{pp}, N, z_0, z_N)$.

---

## 7. Module Layout & Wave-Ordered Execution Plan

All new modules live under `proofs/BellaNovaProofs/Nova/Protocol/` and are exported from `proofs/BellaNovaProofs.lean`:

| Wave | Module | Scope & Deliverable |
| :--- | :--- | :--- |
| **`I1`** *(Done, `RG-3`)* | `Nova/Protocol/Foundations.lean` | Pin `VCVio` in `proofs/lakefile.toml`; re-export core `VCVio` modules; provide diamond-free `FieldModel` ↔ `FinEnum`/`Fintype`/`SampleableType` (`PallasFp`, `VestaFp`, `PallasFpˣ`, `VestaFpˣ`), `FieldModel.moduleOfOrderDvd`, and the `commitBlindedAffine` = `VectorPedersen.commitValue` bridge. |
| **Shared Defs** *(Done, `RG-4`, 0 `sorry`)* | `Nova/Protocol/Defs.lean` | `sorry`-free shared definitions: `Sha256ROSpec`/`NovaROSpec`, `IsROQueryBound`, Pedersen/IPA group bases, ideal uniform samplers, framed `ByteTranscript`/`ROTranscript`/`ROSeededRNG`, oracle-backed verifiers/provers (`romVerify*`/`romProve*`), `"BNVACS01"` byte-size formulas, and shared satisfaction abbreviations. |
| **`I2a`** *(Done, `0` `sorry`, `RG-6`)* | `Nova/Protocol/PedersenSecurity.lean` | Specialize `VectorPedersen.{correct,perfectlyHiding,bindingAdvantage_le_relation,bindingAdvantage_le_dlog}` and `DiscreteLogRelation.{experiment_le,queryBasis_empty_evalDistEq_uniform}` to `LawfulCommitmentCurve`, `Pallas`, and `Vesta`. |
| **`I2b`** *(Done, `0` `sorry`, `RG-6`)* | `Nova/Protocol/NIFSSecurity.lean` | Prove 3-special soundness (`KSpeciallySoundAt` $\to$ witness or `RelationWitness`) and `Rewinding.fixedTape` interactive knowledge soundness for single-step `NIFS` and `RelaxedNIFS`, plus commitment hiding and distributional OTP witness-masking `EvalDistEq` from `otpMaskMap_bijective`. |
| **`I2c`** *(Done, `0` `sorry`, `RG-6`)* | `Nova/Protocol/IPASecurity.lean` | Prove `(2, 5^k, 2)` `Rewinding.thresholdFinder` extraction ($\to$ multilinear opening or `RelationWitness` via `RelationWitness.discharge`), `romVerifyIPA` acceptance characterization, and `RelTriple` `PerfectHVZK` (`ζ_zk = 0`) for `IPACore` (`Pallas.IPA`, `Vesta.IPA`). |
| **`I2d`** *(Done, `0` `sorry`, `RG-6`)* | `Nova/Protocol/SpartanSecurity.lean` | Prove 3-stage split-`Z` Spartan `RoundByRound` + `SchwartzZippel` soundness and compose with `IPASecurity` + `NIFSSecurity` (`spartanStage4DoubleCheck`) to obtain full interactive `RelaxedR1CSSNARK` knowledge soundness & joint compression-branch `PerfectHVZK`. |
| **`I3a`** *(Done, `0` `sorry`, `RG-6`)* | `Nova/Protocol/TranscriptROM.lean` | Prove `ByteTranscript` & SAFE `IOPattern` framing injectivity, `sampleFromBase` $< 2^{-1024}$ rejection-sampling TV bounds, state-preserving `SeededRNG` refinement, concrete SHA-256 prover/verifier refinement anchors, and `"BNVACS01"` succinctness & canonical wire-codec round-trip. |
| **`I3` Completeness** *(Done, `0` `sorry`, `RG-6`)* | `Nova/Protocol/Completeness.lean` | Prove honest-chain, incremental-step, accepted-predecessor, `proveIO`-guard, and full-ROM distributional completeness for `RecursiveSNARK` and `CompressedSNARK`. |
| **`I3b`** *(Done, `0` `sorry`, `RG-6`)* | `Nova/Protocol/ROMSoundness.lean` (+ private `Internal/ROMSoundness{Core,Stage4,Stage4Err,IPA,Spartan}.lean`) | Coupled group-blind ROM rewinding harness (`evalSeededRerunSpec`, `runROMExtractionExperiment`), reference-run marginal, `romExtraction_dlrHit_le_dlogExperiment`, 1-shot fixed-`u` DLog reduction (`romExtraction_dlrHit_fixedU_le_dlogExperiment`, `D29`), and the 8 adaptive sub-protocol ROM knowledge-soundness theorems (`D27`). |
| **`I3c`** *(Done, `0` `sorry`, `RG-6`)* | `Nova/Protocol/ROMZK.lean` | Programmable-ROM transcript helpers (`liftSha256CacheProg`), witness-free `simCompressedLayerA` ($\mathcal{S}_{\text{Comp}}$) over `NovaROSpec` (`D28`), and Layer A 2-stage adaptive programmable-ROM zero-knowledge (`compressedSNARK_layerA_rom_zk`). |
| **`I4`** *(Done, `0` `sorry`, `RG-6`)* | `Nova/Protocol/Composition.lean` (+ private `Internal/Composition{Core,Calls,Prefill,Stage4Err,SpartanErr,SpartanStages,Final}.lean`) | Compose `I2`–`I3` with `unwindIVCPadded_oracle_preTrace` and `LawfulStepCircuit` to deliver end-to-end `CompressedSNARK` ROM knowledge soundness (Theorems 3.4A & 3.4B + relational & trivial-precondition soundness corollaries, `D30`), sampled-basis DLog reduction (`compressedSNARK_sampledBasis_dlr_le_dlog`, `D29`), and Layer B end-to-end cycle-boundary Zero-Knowledge over `NovaROSpec` (`D28`). |
| **Spec Gate** *(Done, `D22`–`D30`, `RG-6`, `0` `sorry`)* | `Nova/Protocol/Spec.lean` | Thin top-level public re-export of `Foundations`, `Defs`, and all 9 wave modules above; all `70/70` top-level theorems proved as stated with zero spec modifications. |
