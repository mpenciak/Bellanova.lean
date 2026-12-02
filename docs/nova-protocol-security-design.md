# Nova Protocol Cryptographic Security Verification (`I`)

This document is the authoritative specification and wave-ordered implementation blueprint for proving the full cryptographic protocol properties—**completeness**, **knowledge soundness** (interactive & Random Oracle Model), and **zero-knowledge** (HVZK & programmable-ROM simulation)—of `BellaNova`'s cycle-of-curves Nova `RecursiveSNARK` (IVC) and Spartan/IPA `CompressedSNARK`, connected directly to the executable runtime implementation in `BellaNova/Nova/*` via [`Verified-zkEVM/VCVio`](https://github.com/Verified-zkEVM/VCVio) (`D17` in [decisions.md](decisions.md), proposals `P1`–`P4` in [open-questions.md](open-questions.md)).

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
   - Constructive backward $N$-step IVC unwinding (`RecursiveSNARK.verify_sound`, `unwindIVCPadded_sound`, `CompressedSNARK.verify_sound`) parameterized by deterministic extractor records (`NIFSExtractor`, `CompressedNIFSExtractor`, `RelaxedR1CSSNARKExtractor`).

### 1.2 What Milestone `I` Adds (Cryptographic Protocol Layer)

Milestone `I` replaces those deterministic extractor assumptions with machine-checked probabilistic and game-based security proofs in `VCVio`:

1. **Distributional Completeness**: honest proving under uniform randomness (`$ᵗ` / `ProbComp`) and random-oracle transcripts accepts with probability `1` (up to the $< 2^{-1024}$ counter-mode rejection-sampling tail in `ByteTranscript`).
2. **Knowledge Soundness (Interactive & ROM)**:
   - Explicit rewinding and round-by-round reductions bounding knowledge error and reducing soundness breaks to **Discrete-Log Relation (`DiscreteLogRelation`) / Discrete Log (`DiffieHellman.dlogExperiment`)** on Pallas & Vesta and **Poseidon `CollisionResistance`**.
3. **Zero-Knowledge (HVZK & Programmable-ROM Simulation)**:
   - Explicit simulators proved indistinguishable (`EvalDistEq` / `RelTriple`) from real `CompressedSNARK` transcripts using `VectorPedersen.perfectlyHiding`, `otpMaskMap_bijective`, blinded IPA round commitments, Schnorr base blinding, and per-cycle `BlindingSchedule` state-hash salts.

### 1.3 Fixed Invariants

1. **Zero Runtime Changes or Dependencies (`D1`, `D15`)**: `BellaNova/` (`./lakefile.toml`) remains 100% Mathlib-free and external-dependency-free. `VCVio` lives exclusively in `proofs/lakefile.toml` (`bellanovaProofs`).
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

### 3.1 Single-Step `NIFS` (`2`-Special Soundness)

- **Challenge space**: $C_{\text{NIFS}} := \text{Fin}(2^{128})$ embedded into `F` (`nifsChallBits = 128`, $2^{128} < \min(p, q)$).
- **2-transcript extraction**: Given commitment key `ck` (`LawfulCommitmentKey`), statement `(U_1, u_2)`, prover message `commT`, and two accepting folded witnesses `(W'_0, W'_1)` at distinct challenges $r_0 \neq r_1 \in C_{\text{NIFS}}$:
  1. Apply `pedersen_extract_two_challenges` (`CommitmentModel.lean`) to `commW' = commW_1 + r commW_2` and `commE' = commE_1 + r commT` to extract candidate openings `(W_1, r_{W1})` for `commW_1`, `(W_2, r_{W2})` for `commW_2`, `(E_1, r_{E1})` for `commE_1`, and `(T, r_T)` for `commT`.
  2. By `row_fold_relaxed_quadratic_identity`, each constraint residual $P_i(r) := (Az(r))_i (Bz(r))_i - (u_1 + r)(Cz(r))_i - (E_1 + r T)_i$ is a quadratic polynomial in $r$ whose $r^2$ coefficient is $(Az_2)_i (Bz_2)_i - (Cz_2)_i$. Wait—note carefully why standard Nova `NIFS` needs **either** `u_2 = 1` standard R1CS checked across **3 challenges** $(r_0, r_1, r_2)$!!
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

### 3.3 3-Stage Split-`Z` Spartan (`RoundByRound` + `SchwartzZippel`)

Given an IPA extractor opening $C = \text{commW}^* + \alpha \cdot \text{commE}^*$ at $r_u \in F^k$ to vector $a_{\alpha}$ with $\widetilde{a}_{\alpha}(r_u) = w_u + \alpha e_u$:
1. **Commitment batching (`α ∈ F`, 2-transcript / RBR error $1/|F|$)**: extracts padded openings $(W^*_{\text{pad}}, r_W^*)$ of `commW*` and $(E^*_{\text{pad}}, r_E^*)$ of `commE*` (or a `RelationWitness` on `(G[0..K), H)`) such that $w_u = \widetilde{W^*_{\text{pad}}}(r_u)$ and $e_u = \widetilde{E^*_{\text{pad}}}(r_u)$.
2. **Stage 3 batch sumcheck ($k$ deg-2 rounds + `β ∈ F`)**: `Polynomial.card_roots'` bounds per-round soundness error by $2/|F|$ ($2k/|F|$ total), establishing $v_W + \beta v_E = \widetilde{W^*_{\text{pad}}}(\hat{r}_W) + \beta \widetilde{E^*_{\text{pad}}}(\hat{r}_E) = \widetilde{W^*}(r'_y) + \beta \widetilde{E^*}(r_x)$; `β ∈ F` separates $v_W = \widetilde{W^*}(r'_y)$ and $v_E = \widetilde{E^*}(r_x)$ with error $1/|F|$.
3. **Stage 2 inner sumcheck ($s_y = s_w + 1$ deg-2 rounds + `r_in ∈ F`)**: $s_y$ deg-2 rounds give error $2 s_y / |F|$, establishing $v_A + r_{\text{in}} v_B + r_{\text{in}}^2 v_C = \widetilde{Az^*}(r_x) + r_{\text{in}} \widetilde{Bz^*}(r_x) + r_{\text{in}}^2 \widetilde{Cz^*}(r_x)$; `r_in ∈ F` (degree 2) separates $(v_A, v_B, v_C)$ with error $2/|F|$.
4. **Stage 1 outer sumcheck ($s_x$ deg-3 rounds + `outer_tau ∈ F^{s_x}`)**: $s_x$ deg-3 rounds give error $3 s_x / |F|$, establishing $\sum_{x \in \{0,1\}^{s_x}} \widetilde{\text{eq}}(\tau, x) \cdot \Delta_x = 0$ where $\Delta_x := (Az^*)_x (Bz^*)_x - u^* (Cz^*)_x - E^*_x$. Viewed as a multilinear polynomial in $\tau \in F^{s_x}$ of total degree $\le s_x$, if $\Delta \neq 0$, `prEvent_eval_eq_zero_univ_le_div` (`SchwartzZippel.lean`) bounds $\Pr_\tau[\sum_x \widetilde{\text{eq}}(\tau, x) \Delta_x = 0] \le s_x / |F|$. Hence $\Delta_x = 0$ for all $x < \text{numCons}$, establishing `isSatRelaxedPadded shape ck U* W*`!

---

## 4. Zero-Knowledge Specification & Simulation (`I2`–`I3`, `P2`)

Zero-knowledge targets `CompressedSNARK` (`D12`; uncompressed `RecursiveSNARK` carries clear witnesses by design) across two composable layers:

### 4.1 Layer A — Compression-Layer Perfect HVZK & Programmable-ROM ZK

Conditioned on any valid IVC header `(rU1, rU2, l_u2, zi, ri1, ri2)` and non-zero challenges (`w, u_j, ρ ∈ Fˣ`), assuming non-trivial blinding generators (`ckPrimary.h ≠ .inf`, `ckSecondary.h ≠ .inf` on prime-order Pasta curves, so `r ↦ r • H` is bijective on the prime-order subgroup):

1. **Standalone ZK-IPA `PerfectHVZK` (`ζ_zk = 0`)**:
   - Simulator $\mathcal{S}_{\text{IPA}}(C, r_u, v_u, w, \vec{u}, c)$ samples independent uniform curve elements $L_j, R_j$ (via $r_{L,j}, r_{R,j} \leftarrow \$^t F$ on $H$), samples $z_1, z_2 \leftarrow \$^t F$, and sets $R_{\text{schnorr}} := z_1 (G_{\text{final}} + b_0 w U_{\text{ipa}}) + z_2 H - c P_{\text{final}}$.
   - Proved equal in distribution (`=ᵈ`) to the honest `IPACore.proveWith` transcript via `VCVio`'s relational `RelTriple` (`by_equiv`) + `SampleableType.map_uniformSample_evalDistEq_of_bijective`.
2. **`RelaxedNIFS` + `Spartan` Witness-Masking Simulation**:
   - In `RelaxedNIFS`, `U_rand` has perfectly hidden `commW_rand, commE_rand` (`VectorPedersen.perfectlyHiding` via `rW_rand, rE_rand`), `commT` is perfectly hidden via `rT`, and for every $\rho \in F^\times$, `otpMaskMap_bijective` (`BellaNovaProofs/Nova/RelaxedNIFS.lean`) maps uniform `(W_rand, u_rand, x_rand, rW_rand, rT)` bijectively onto a uniform `(W*, u*, x*, rW*, rE*)` satisfying `SatRelaxedConstraints`!
   - Consequently, the entire `(U*, W*)` pair fed into `SpartanCore.proveWith` is **identically distributed** to a freshly sampled `sampleRandomSatisfyingRelaxed` pair—independent of the secret witness `(W_1, r_{W1}, r_{E1})`! Simulator $\mathcal{S}_{\text{Comp}}$ simply samples `(U*, W*)` via `sampleRandomSatisfyingRelaxed`, back-solves $U_{\text{rand}} := \rho^{-1}(U^* - U_1)$ and $\text{commT}$ at programmed challenge $\rho \in F^\times$, and runs honest `Spartan` + `IPA` on the simulated `(U*, W*)`!

### 4.2 Layer B — End-to-End IVC Cycle-Boundary Hiding

When an `N`-cycle IVC run uses independent uniform `BlindingSchedule`s per cycle (`rW1, rT1, rW2, rT2, rNext1, rNext2`, matching `CompressedSNARK.proveIO` / `BlindingSchedule.sampleIO`):
- Every commitment in `(rU1, rU2, l_u2, nifsU2.commT)` is blinded by a fresh uniform scalar (`VectorPedersen.perfectlyHiding`), making all curve points in the `CompressedSNARK` header statistically independent of the underlying step witnesses and intermediate states $z_1, \dots, z_{N-1}$.
- Under a random-oracle / PRF assumption on the last- lane `r_i`-salted `ivcStateHashCompact` Poseidon sponge (`BellaNova/Nova/AugmentedGadgets.lean`), `(l_u2.x[0], l_u2.x[1])` and `(ri1, ri2)` are computationally/statistically indistinguishable from random 250-bit digests paired with uniform salts, yielding a full witness-and-intermediate-state simulator $\mathcal{S}_{\text{IVC}}(\text{pp}, N, z_0, z_N)$.

---

## 5. Transcript Framing Injectivity & ROM Fiat–Shamir Lift (`I3`, `P3`)

To bridge `BellaNova/Nova/Transcript.lean` (`ByteTranscript`) and `BellaNova/Gadgets/Transcript.lean` (SAFE Poseidon) to `VCVio`'s `randomOracle` without modifying runtime code:

1. **Canonical Prefix-Free Byte Framing (`TranscriptROM.lean`)**:
   - Prove `ByteTranscript` absorption transcripts form a prefix-free, uniquely decodable stream:
     - Distinct tag bytes: `0x00` (`init`), `0x01` (`U64`), `0x02` (`VestaFp`), `0x03` (`PallasFp`), `0x04` (`Pallas.Affine`), `0x05` (`Vesta.Affine`), `0x10 | elemTag` (`Array`), `0xFE` (`ratchet`).
     - Length-prefixed labels (`label.utf8ByteSize : UInt64 LE` when $< 2^{64}$) and array counts (`arr.size : UInt64 LE` when $< 2^{64}$), canonical 32B LE `toLimbs4` scalars (`toLimbs4` injective by `PastaField`), and canonical 65B affine points (`isInf` flag + `(0, 0)` or `(x, y)`).
     - Disjoint SHA-256 domain prefixes (`"bellanova/nova/compressed_snark/v1"`, `"bellanova/nova/tr_ratchet/v1"`, `"bellanova/nova/tr_expand/v01"`, `"bellanova/nova/seeded_rng/v1"`, `"bellanova/nova/rng_expand/v1"`) and Primary/Secondary fork separation (`absorbU64 "curve_branch" 0` vs. `1`).
2. **Rejection-Sampling Statistical Distance (`sampleFromBase`)**:
   - Under uniform 256-bit oracle outputs masked to 255 bits (`bytesTo255BitLimbs4`), each attempt lands in $[0, \text{modulus})$ (or $[1, \text{modulus})$) with probability $p_{\text{acc}} \ge (\min(p, q) - 1) / 2^{255} > 0.5$, conditioned on which the accepted output is **exact uniform** (`$ᵗ F` or `$ᵗ Fˣ`).
   - Across `transcriptSqueezeMaxAttempts = 1024` counter steps, total variation distance between `sampleFromBase` and `$ᵗ F` (or `$ᵗ Fˣ`) is $(1 - p_{\text{acc}})^{1024} < 2^{-1024}$.
3. **ROM Fiat–Shamir Compilation**:
   - Instantiate SHA-256 block finalization (`Sha256.finalize` on distinct framed transcript histories) with `VCVio`'s caching `randomOracle`, lifting the interactive RBR (`Spartan`) and special-sound (`RelaxedNIFS`, `IPA`, 1-step `NIFS`) reductions to $Q$-query non-interactive `KnowledgeProver` bounds (`Q · ε_round` for RBR / state-restoration rounds and Forking / replay bounds for rewinding rounds), and programming the random oracle on fresh squeeze queries for non-interactive ZK.

---

## 6. End-to-End IVC & `CompressedSNARK` Composition (`I4`, `P1`)

In `BellaNovaProofs/Nova/Protocol/Composition.lean`, connect the protocol reductions directly to `BellaNovaProofs/Nova/{IVC,CompressedSNARK}.lean` (`LawfulStepCircuit`, `ValidNovaGenerators`, `ValidNovaCompressionGenerators`):

1. **`CompressedSNARK` End-to-End ROM Knowledge Soundness**:
   - **Regime A (Constant-depth IVC, $N = O(1)$)**: Unconditional reduction in the Random Oracle Model to `DiscreteLogRelation` / `DiffieHellman.dlogExperiment` on `(Pallas, Vesta)` and Poseidon `CollisionResistance` (`NovaIVCHashCollision`), with zero external extractor assumptions.
   - **Regime B (Arbitrary polynomial steps, $N \ge 1$, Nova Theorem 4)**: Unconditional ROM + `DLR` discharge of the entire `CompressedSNARK` layer (`RelaxedR1CSSNARKExtractor` + final `Vesta.NIFS` fold) composed with `unwindIVCPadded_sound` under Nova's explicit multi-step NIFS knowledge-extractor hypothesis `CompressedNIFSExtractor pp` (capturing the standard non-black-box recursive hash boundary where black-box rewinding would scale as $3^N$).
2. **`CompressedSNARK` End-to-End Zero-Knowledge**:
   - Any `LawfulStepCircuit` trajectory proven via uniform `BlindingSchedule`s and `CompressRandomness` produces a `CompressedSNARK` whose distribution in the programmable ROM is indistinguishable from $\mathcal{S}(\text{pp}, N, z_0, z_N)$ (depending **only** on public parameters `pp`, step count `N`, initial state `z0`, and final state `zN`).

---

## 7. Module Layout & Wave-Ordered Execution Plan

All new modules live under `proofs/BellaNovaProofs/Nova/Protocol/` and are exported from `proofs/BellaNovaProofs.lean`:

| Wave | Module | Scope & Deliverable |
| :--- | :--- | :--- |
| **`I1`** *(Done, `RG-3`)* | `Nova/Protocol/Foundations.lean` | Pin `VCVio` in `proofs/lakefile.toml`; re-export core `VCVio` modules; provide diamond-free `FieldModel` ↔ `FinEnum`/`Fintype`/`SampleableType` (`PallasFp`, `VestaFp`, `PallasFpˣ`, `VestaFpˣ`), `FieldModel.moduleOfOrderDvd`, and the `commitBlindedAffine` = `VectorPedersen.commitValue` bridge. |
| **`I2a`** | `Nova/Protocol/PedersenSecurity.lean` | Specialize `VectorPedersen.{correct,perfectlyHiding,bindingAdvantage_le_relation,bindingAdvantage_le_dlog}` and `DiscreteLogRelation.{experiment_le,queryBasis_empty_evalDistEq_uniform}` to `LawfulCommitmentCurve`, `Pallas`, and `Vesta`. |
| **`I2b`** | `Nova/Protocol/NIFSSecurity.lean` | Prove 3-special soundness (`KSpeciallySoundAt` $\to$ witness or `RelationWitness`) for single-step `NIFS` and `RelaxedNIFS`, plus distributional OTP witness-masking `EvalDistEq` for `RelaxedNIFS` from `otpMaskMap_bijective`. |
| **`I2c`** | `Nova/Protocol/IPASecurity.lean` | Prove `(2, 5^k, 2)` `Rewinding.thresholdFinder` extraction ($\to$ multilinear opening or `RelationWitness` via `RelationWitness.discharge`) and `RelTriple` `PerfectHVZK` (`ζ_zk = 0`) for `IPACore` (`Pallas.IPA`, `Vesta.IPA`). |
| **`I2d`** | `Nova/Protocol/SpartanSecurity.lean` | Prove 3-stage split-`Z` Spartan `RoundByRound` + `SchwartzZippel` soundness and compose with `IPASecurity` + `NIFSSecurity` to obtain full interactive `RelaxedR1CSSNARK` knowledge soundness & HVZK. |
| **`I3`** | `Nova/Protocol/TranscriptROM.lean` | Prove `ByteTranscript` & SAFE `IOPattern` framing injectivity, `sampleFromBase` $< 2^{-1024}$ rejection-sampling TV bound, and ROM Fiat–Shamir soundness & programmable-ROM ZK lifts. |
| **`I4`** | `Nova/Protocol/Composition.lean` | Compose `I2`–`I3` with `unwindIVCPadded_sound` and `LawfulStepCircuit` to deliver turnkey end-to-end `CompressedSNARK` ROM knowledge-soundness (Regimes A & B) and Zero-Knowledge theorems for any `[StepCircuit]`. |
