module

public import BellaNovaProofs.Nova.Protocol.Foundations
public import BellaNovaProofs.Nova.Protocol.Defs
public import BellaNovaProofs.Nova.Protocol.PedersenSecurity
public import BellaNovaProofs.Nova.Protocol.NIFSSecurity
public import BellaNovaProofs.Nova.Protocol.IPASecurity
public import BellaNovaProofs.Nova.Protocol.SpartanSecurity
public import BellaNovaProofs.Nova.Protocol.TranscriptROM
public import BellaNovaProofs.Nova.Protocol.Completeness
public import BellaNovaProofs.Nova.Protocol.ROMSoundness
public import BellaNovaProofs.Nova.Protocol.ROMZK
public import BellaNovaProofs.Nova.Protocol.Composition

/-!
# Nova Cryptographic Protocol Security Specifications — Spec Wave (`D22`, Milestone `I`)

Authoritative top-level machine-checked specification gate (`D22` in `docs/decisions.md`,
`docs/nova-protocol-security-design.md`) for the cryptographic protocol properties of `BellaNova`'s
cycle-of-curves Nova `RecursiveSNARK` (IVC) and zero-knowledge Spartan/IPA `CompressedSNARK`,
expressed in [`Verified-zkEVM/VCVio`](https://github.com/Verified-zkEVM/VCVio).

## Scope & Review Invariants (`D17`–`D22`)

1. **Zero `sorry` in Definitions; `sorry` Only in Theorem Bodies (`D22`)**:
   Every security game, random-oracle transcript model, ideal randomness sampler, group-free scalar
   extractor, black-box reduction wrapper, zero-knowledge simulator, and quantitative error formula
   in this module is **fully defined without `sorry`**. Only `theorem` proof bodies carry `sorry`
   pending human review before swarm implementation of Waves `I2`–`I4` (`D16`).
2. **Structural Non-Vacuity Against Classical / Brute-Force Omniscience**:
   - All witness-and-relation-coefficient extractors (`nifsScalarExtract3`, `rnifsScalarExtract3`,
     `ipaScalarTreeExtract`, `spartanStage4ScalarExtract`, `spartanStage4DoubleCheck`) are
     **computable functions of `F`-scalars alone** (taking zero curve points or commitment keys as
     arguments), making it impossible to fabricate `DiscreteLogRelation` witnesses via
     `Classical.choice` on `G`.
   - All `DiffieHellman.dlogExperiment`, `CollisionResistance.crAdvantage`, and
     `saltedPrimaryHashHidingAdvantage` bounds name the adversary they are about as an explicit
     term (`dlrAdversaryOfROMExperiment`, `crPrimOfEndToEnd`, `crSecOfEndToEnd`,
     `layerBHashReduction`), built from data the theorem takes as arguments. No definition in
     this module is obtained by `Classical.choose` from an existence theorem.
   - The rewinders of the sub-protocol theorems of Section 3.3 and of Theorem 3.4A are
     existentially quantified (`∃ rewinder`, fixed before the commitment keys). The end-to-end
     statements (Theorem 3.4B and its corollary) do **not** consume those existentials: they take
     a rewinder family and a proof of `CompressionBoundaryRewinderSpec` as arguments, so every term
     of their bound is about a rewinder the caller names.
   - `ProbComp` / `OracleComp` carry no running time. Query bounds (`IsROQueryBound`) and
     `Rewinding.expectedCalls` bounds count oracle queries and prover executions only; efficiency
     of a named reduction is a property of the data it is built from (`IVCNIFSKnowledgeAssumption`,
     `AugmentedDecoder`, the Layer B witness checker), stated in the respective docstrings and not
     enforced by a type.
   - All zero-knowledge simulators (`simIPAInteractive`, `simCompressionBranchInteractive`,
     `simCompressedLayerA`, `simIVCHeader`, `simCompressedIVC`) take **only public statement data**
     in their type signatures (zero witnesses, zero intermediate states $z_1, \dots, z_{N-1}$).
3. **Four Specification Pillars**:
   - **Section 1 (`D20`)**: `ByteTranscript` & SAFE `IOPattern` domain separation and duplex-sponge
     capacity-collision injectivity, `< (1 / 2) ^ 1024` counter rejection-sampling TV distance,
     state-preserving `SeededRNG` refinement, and SHA-256 ROM prover/verifier refinement.
   - **Section 2 (`I`)**: Distributional & incremental completeness of `RecursiveSNARK` and
     `CompressedSNARK` (including `proveIO` non-zero guard & ROM execution), succinct `numSteps`-free
     proof byte-size formula, and `"BNVACS01"` canonical (unique-encoding) wire codec round-trip.
   - **Section 3 (`D18`, `D20`)**: Interactive & adaptive ROM knowledge soundness for Vector
     Pedersen, `NIFS`, `RelaxedNIFS`, `IPACore`, full 4-stage `Spartan + IPA`, ROM
     `CompressedSNARK` compression-boundary extraction (Theorem 3.4A, with no computational
     assumption), and depth-`≤ N` witness-trace (`PreValidStepWitnessTrace` /
     `ValidStepWitnessTrace`) composition (Theorem 3.4B, Nova Theorems 1 + 4), stated as a bound
     on the joint event "the reference run accepts and no trace is extracted for it" in one
     extraction experiment. Theorem 3.4B is parametric in a decoder of augmented-circuit openings
     (`AugmentedDecoder`) and in a rewinder family with its specification, and it is
     conditional on the per-fold in-circuit NIFS knowledge hypothesis
     `IVCNIFSKnowledgeAssumption` (the in-circuit Fiat–Shamir challenge is a concrete Poseidon
     hash, so this is the standard-model heuristic of the Nova paper, stated per cycle and
     composed by a union bound), and its discrete-log-relation term is on the fixed bases of
     `pp`; `romExtraction_dlrHit_le_dlogExperiment` reduces that event to `dlogExperiment` only
     for a uniformly sampled basis.
   - **Section 4 (`D19`)**: Layer A compression-layer `PerfectHVZK` & 2-stage adaptive
     programmable-ROM simulator $\mathcal{S}_{\text{Comp}}$ (simulating `nifsU2.commT` without
     witnesses), and Layer B end-to-end cycle-boundary hiding simulator
     $\mathcal{S}_{\text{IVC}}(\text{pp}, N, z_0, z_N)$ reduced to standalone
     `SaltedPrimaryHashAdversary` hiding against bit-output distinguishers.
4. **Two random-oracle idealisations (`Q4`)**: completeness and zero knowledge are stated for
   `romVerifyCompressedSNARK` / `romProveCompressedSNARK`, where only SHA-256 is a random oracle
   and the final off-circuit fold `nifsU2` uses the native Poseidon challenge; knowledge soundness
   is stated for `romVerifyCompressedSNARKFull`, where that fold's challenge is also a random
   oracle (`NovaROSpec`). These are two different ideal verifiers. No single idealised protocol
   is shown here to be complete, zero knowledge and knowledge sound at once.
-/
