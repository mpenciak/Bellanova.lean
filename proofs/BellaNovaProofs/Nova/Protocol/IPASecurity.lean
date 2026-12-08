module

public import BellaNovaProofs.Nova.Protocol.Defs
public import BellaNovaProofs.Nova.Protocol.PedersenSecurity

/-!
# Blinded Schnorr ZK-IPA `(2, 5^k, 2)` Extraction & `PerfectHVZK` (`I2c`)

Wave `I2c` specification and proofs: `(2, 5^k, 2)` challenge-tree scalar extractor
(`ipaScalarTreeExtract`), deterministic threshold-tree soundness, `romVerifyIPA` acceptance
characterization, probabilistic interactive knowledge soundness via `Rewinding.thresholdFinder`,
and interactive `PerfectHVZK` (`simIPAInteractive`).
-/

@[expose] public section

namespace BellaNova.Nova.Protocol

open BellaNova BellaNova.Nova OracleComp OracleSpec
open scoped ENNReal


/-- Interactive `(2, 5^k, 2)` threshold tree error `(4k + 1) / (|F| - 1) + 1 / |F|` for `IPACore`. -/
noncomputable def ipaInteractiveError (cardF k : Nat) : ℝ≥0∞ :=
  ((4 * k + 1 : Nat) : ℝ≥0∞) / ((cardF - 1 : Nat) : ℝ≥0∞) + 1 / (cardF : ℝ≥0∞)

/-- Round challenge types `(w ∈ Fˣ, u_0..u_{k-1} ∈ Fˣ, c ∈ F)` of `IPACore` (`k + 2` rounds). -/
def IPAChallengeFamily (F : Type) [FieldModel F] (k : Nat) : Fin (k + 2) → Type :=
  fun i =>
    if i.val == 0 then Fˣ
    else if i.val < k + 1 then Fˣ
    else F

/-- Branching thresholds `(2, 5, ..., 5, 2)` of the `(2, 5^k, 2)` `IPACore` extraction tree. -/
def ipaThresholds (k : Nat) : Fin (k + 2) → Nat :=
  fun i =>
    if i.val == 0 then 2
    else if i.val < k + 1 then 5
    else 2

/-- Select 3 indices in `Fin 5` whose challenges `u` have pairwise-distinct squares `u^2`. -/
def pickThreeDistinctSquares {F : Type} [FieldModel F] (us : Fin 5 → F) :
    Fin 5 × Fin 5 × Fin 5 :=
  let pairs :=
    [(0, 1, 2), (0, 1, 3), (0, 1, 4), (0, 2, 3), (0, 2, 4),
     (0, 3, 4), (1, 2, 3), (1, 2, 4), (1, 3, 4), (2, 3, 4)]
  match pairs.find? fun (a, b, c) =>
      let xa := us a * us a; let xb := us b * us b; let xc := us c * us c
      xa != xb && xa != xc && xb != xc with
  | some p => p
  | none => (0, 1, 2)

/-- Recursive inner halving scalar extractor over rounds `1 .. k + 1` of an IPA `VecTree`
(taking **only** `(c, z1, z2)` and `u_j` scalars, **zero** curve points!). -/
def ipaHalvingScalarExtract {F : Type} [FieldModel F] :
    (rem : Nat) →
    (chal : (Fin (rem + 1) → Nat) → Fin (rem + 1) → F) →
    (resp : (Fin (rem + 1) → Nat) → F × F) →
    Array F × F
  | 0, chal, resp =>
      let p0 : Fin 1 → Nat := fun _ => 0
      let p1 : Fin 1 → Nat := fun _ => 1
      let c0 := chal p0 0; let c1 := chal p1 0
      let (z10, z20) := resp p0; let (z11, z21) := resp p1
      let invDc := (c1 - c0)⁻¹
      (#[(z11 - z10) * invDc], (z21 - z20) * invDc)
  | rem' + 1, chal, resp =>
      let uAt : Fin 5 → F := fun b =>
        chal (fun idx => if idx.val == 0 then b.val else 0) 0
      let (b0, b1, b2) := pickThreeDistinctSquares uAt
      let child (b : Fin 5) : Array F × F :=
        ipaHalvingScalarExtract rem'
          (fun tail r => chal (Fin.cons b.val tail) r.succ)
          (fun tail => resp (Fin.cons b.val tail))
      let (a0, r0) := child b0; let (a1, r1) := child b1; let (a2, r2) := child b2
      let u0 := uAt b0; let u1 := uAt b1; let u2 := uAt b2
      let x0 := u0 * u0; let x1 := u1 * u1; let x2 := u2 * u2
      let (m0, m1, m2) := vdm3Beta x0 x1 x2
      let half := 2 ^ rem'
      let aL := Array.ofFn (n := half) fun i =>
        m0 * u0 * a0.getD i.val 0 + m1 * u1 * a1.getD i.val 0 + m2 * u2 * a2.getD i.val 0
      let aR := Array.ofFn (n := half) fun i =>
        m0 * (u0 * x0) * a0.getD i.val 0 + m1 * (u1 * x1) * a1.getD i.val 0 +
          m2 * (u2 * x2) * a2.getD i.val 0
      let rP := m0 * x0 * r0 + m1 * x1 * r1 + m2 * x2 * r2
      (aL ++ aR, rP)

/-- **Group-free computable `(2, 5^k, 2)` `IPACore` scalar tree extractor (`I2c`, `D18`, `D20`)**:
from `rPoint`, `vEval`, and a `(2, 5^k, 2)` tree of challenges & `(z1, z2)` responses (taking
**zero** curve points as input!), computes either a valid opening `(a, rA)` with
`⟨a, EqPoly.evals rPoint⟩ = vEval` or non-zero `DiscreteLogRelation` coefficients on
`Option (Fin (2 ^ k)) ⊕ Unit → F` (`(G[0..2^k), H, U_ipa)`). -/
def ipaScalarTreeExtract {F : Type} [FieldModel F] (k : Nat)
    (rPoint : Array F) (vEval : F)
    (chalVal : ((i : Fin (k + 2)) → Fin (ipaThresholds k i)) → Fin (k + 2) → F)
    (leafResp : ((i : Fin (k + 2)) → Fin (ipaThresholds k i)) → F × F) :
    (Array F × F) ⊕ (Option (Fin (2 ^ k)) ⊕ Unit → F) :=
  let clampIdx (i : Fin (k + 1)) (n : Nat) : Fin (ipaThresholds k i.succ) :=
    ⟨min n (ipaThresholds k i.succ - 1), by
      dsimp only [ipaThresholds]
      split_ifs <;> omega⟩
  let branch (m : Fin 2) : Array F × F :=
    ipaHalvingScalarExtract k
      (fun p r => chalVal (Fin.cons ⟨m.val, by dsimp [ipaThresholds]; omega⟩
        (fun i => clampIdx i (p i))) r.succ)
      (fun p => leafResp (Fin.cons ⟨m.val, by dsimp [ipaThresholds]; omega⟩
        (fun i => clampIdx i (p i))))
  let pRoot (m : Fin 2) : (i : Fin (k + 2)) → Fin (ipaThresholds k i) :=
    fun i => if hi : i.val = 0 then ⟨m.val, by dsimp [ipaThresholds]; simp [hi]; omega⟩
             else ⟨0, by dsimp [ipaThresholds]; split_ifs <;> omega⟩
  let w0 := chalVal (pRoot 0) 0
  let w1 := chalVal (pRoot 1) 0
  let (a0, r0) := branch 0
  let (a1, r1) := branch 1
  let b := EqPoly.evals rPoint
  let y0 := w0 * (MLE.innerProd a0 b - vEval)
  let y1 := w1 * (MLE.innerProd a1 b - vEval)
  let bigK := 2 ^ k
  if (List.finRange bigK).all (fun i => a0.getD i.val 0 == a1.getD i.val 0) &&
      r0 == r1 && MLE.innerProd a0 b == vEval then
    .inl (a0, r0)
  else
    .inr fun
      | .inl none => r0 - r1
      | .inl (some i) => a0.getD i.val 0 - a1.getD i.val 0
      | .inr () => y0 - y1

/-- Pure algebraic IPA verification predicate on explicit challenges `(w, us, c)` (matching
`IPACore.verifyWith` after Fiat–Shamir transcript replay). -/
def ipaAcceptsAtChallenges {Affine Jacobian Scalar : Type} [PrimeField Scalar]
    (ops : IPACurveOps Affine Jacobian Scalar) (U ckH C : Affine)
    (commitChecked : Array Scalar → Except String Jacobian)
    (rPoint : Array Scalar) (vEval : Scalar)
    (L R : Array Affine) (w : Scalar) (us : Array Scalar)
    (rSchnorr : Affine) (c z1 z2 : Scalar) : Bool :=
  let k := rPoint.size
  if k == 0 || k > 62 || L.size != k || R.size != k || us.size != k || w == 0 ||
      us.any (· == 0) || !ops.affineIsOnCurve U || !ops.affineIsOnCurve ckH ||
      !ops.affineIsOnCurve C || !ops.affineIsOnCurve rSchnorr ||
      !L.all ops.affineIsOnCurve || !R.all ops.affineIsOnCurve then
    false
  else
    let uInvs := batchInvert us
    let b0 := computeFinalB rPoint us uInvs
    let s' := foldGenScalars z1 us uInvs
    match commitChecked s' with
    | .error _ => false
    | .ok gAcc =>
        let uScaled := ops.jacToAffine (ops.affineScalarMul U w)
        let lhsBase := ops.jacAdd (ops.affineScalarMul C c) (ops.affineScalarMul uScaled (c * vEval))
        let lhs := ops.jacAdd (IPACore.verifyLhsLoop ops L R us uInvs c 0 lhsBase)
          (ops.affineToJac rSchnorr)
        let rhs := ops.jacAdd (ops.jacAdd gAcc (ops.affineScalarMul uScaled (z1 * b0)))
          (ops.affineScalarMul ckH z2)
        ops.jacEq lhs rhs

/-- **Interactive `(2, 5^k, 2)` Threshold Tree Extraction Soundness for `IPACore` (`I2c`, `D18`)**:
for any causal interactive prover strategy `(proverLR, proverSchnorr, proverResp)` against
`ipaAcceptsAtChallenges` and any structured `(2, 5^k, 2)` `Rewinding.VecTree` produced by
`Rewinding.thresholdFinder` (which succeeds with probability `≥ acceptRate - ipaInteractiveError`
and expected calls `≤ 4 * 5 ^ k`), `ipaScalarTreeExtract` outputs either a valid multilinear
Pedersen opening `(a, rA)` of `comm` at `rPoint` to `vEval` or a non-trivial `DiscreteLogRelation`
on `ipaBasis ck uIpa (2 ^ k)`. -/
theorem ipa_threshold_tree_soundness
    {F Comm Jac CK StdInst RelInst G : Type}
    [FieldModel F] [TranscriptField F] [AddCommGroup G]
    [C : LawfulCommitmentCurve F Comm Jac CK StdInst RelInst G]
    {ck : CK} (hKey : LawfulCommitmentKey (C := C) ck)
    (uIpa comm : Comm) (huIpa : C.ipaOps.affineIsOnCurve uIpa = true)
    (rPoint : Array F) (k : Nat) (hk : rPoint.size = k) (hkPos : 1 ≤ k) (hk62 : k ≤ 62)
    (hlen : 2 ^ k ≤ (C.ckGens ck).size) (hUS : 2 ^ k * 64 < USize.size)
    (hCard : 5 ≤ FieldModel.modulus F - 1) (vEval : F)
    (proverLR : Fˣ → (j : Fin k) → (Fin j.val → Fˣ) → Comm × Comm)
    (proverSchnorr : Fˣ → (Fin k → Fˣ) → Comm)
    (proverResp : Fˣ → (Fin k → Fˣ) → F → F × F)
    (tree : Rewinding.VecTree (IPAChallengeFamily F k) (ipaThresholds k))
    (hStruct : tree.IsStructured (fun _ ch => Function.Injective ch))
    (hAcc : ∀ path : (i : Fin (k + 2)) → Fin (ipaThresholds k i),
      let ch := tree.leaf path
      let w : Fˣ := cast (by simp [IPAChallengeFamily]) (ch ⟨0, by omega⟩)
      let uVec : Fin k → Fˣ := fun j =>
        cast (by dsimp [IPAChallengeFamily]; simp [Nat.succ_lt_succ j.isLt])
          (ch ⟨j.val + 1, by omega⟩)
      let c : F := cast (by dsimp [IPAChallengeFamily]; simp) (ch ⟨k + 1, by omega⟩)
      let ls := Array.ofFn fun j : Fin k => (proverLR w j (fun i => uVec ⟨i.val, lt_trans i.isLt j.isLt⟩)).1
      let rs := Array.ofFn fun j : Fin k => (proverLR w j (fun i => uVec ⟨i.val, lt_trans i.isLt j.isLt⟩)).2
      let rS := proverSchnorr w uVec
      let (z1, z2) := proverResp w uVec c
      ipaAcceptsAtChallenges C.ipaOps uIpa (C.ckH ck) comm (C.commitChecked ck) rPoint vEval
        ls rs w.val (Array.ofFn fun j => (uVec j).val) rS c z1 z2 = true) :
    letI : Module F G := FieldModel.moduleOfOrderDvd hKey.order_dvd
    let toF : (i : Fin (k + 2)) → IPAChallengeFamily F k i → F := fun i x =>
      if h0 : i.val == 0 then (cast (by simp [IPAChallengeFamily, h0]) x : Fˣ).val
      else if hk1 : i.val < k + 1 then (cast (by simp [IPAChallengeFamily, h0, hk1]) x : Fˣ).val
      else cast (by simp [IPAChallengeFamily, h0, hk1]) x
    let leafResp := fun path =>
      let ch := tree.leaf path
      let w : Fˣ := cast (by simp [IPAChallengeFamily]) (ch ⟨0, by omega⟩)
      let uVec : Fin k → Fˣ := fun j =>
        cast (by dsimp [IPAChallengeFamily]; simp [Nat.succ_lt_succ j.isLt])
          (ch ⟨j.val + 1, by omega⟩)
      let c : F := cast (by dsimp [IPAChallengeFamily]; simp) (ch ⟨k + 1, by omega⟩)
      proverResp w uVec c
    match ipaScalarTreeExtract k rPoint vEval (fun p i => toF i (tree.leaf p i)) leafResp with
    | .inl (a, rA) =>
        a.size = 2 ^ k ∧
        comm = C.commitBlindedAffine ck a rA ∧
        vEval = MLE.innerProd a (EqPoly.evals rPoint)
    | .inr coeffs =>
        coeffs ≠ 0 ∧
        DiscreteLogRelation.representationEval (ipaBasis (F := F) (G := G) (C := C) ck uIpa (2 ^ k) hlen) coeffs = 0 := by
  sorry

/-- **Anchoring Lemma for `ipaAcceptsAtChallenges` (`S6`)**:
a run of `romVerifyIPA` from oracle cache `qc` ends in `res` with `res.1` accepting **iff** it
decomposes into the three Fiat–Shamir challenge derivations of the verifier, chained through the
intermediate caches `qc → qc1 → qc2 → res.2` (`ipa_u_scale` squeeze giving `w`, halving-round replay
giving `us`, `ipa_schnorr` squeeze giving `c`), followed by the pure algebraic check
`ipaAcceptsAtChallenges` **at exactly those derived challenges** `(w, us, c)`.

The challenges are tied to the run on purpose: an unconstrained `∃ w us c` would be satisfied by a
proof valid for challenges the oracle never produced, making the right-to-left direction false. -/
theorem romVerifyIPA_ok_iff_ipaAcceptsAtChallenges
    {Affine Jacobian Scalar : Type} [PrimeField Scalar]
    (ops : IPACurveOps Affine Jacobian Scalar) (trOps : ROTranscriptOps Scalar Affine)
    (side : String) (deriveU? : Option Affine) (gensCount : Nat) (ckH : Affine)
    (commitChecked : Array Scalar → Except String Jacobian)
    (tr : ROTranscript) (C : Affine) (rPoint : Array Scalar) (vEval : Scalar)
    (proof : IPAProof Affine Scalar)
    (qc : Sha256ROSpec.QueryCache)
    (res : Except String ROTranscript × Sha256ROSpec.QueryCache) :
    (res ∈ support ((simulateQ Sha256ROSpec.randomOracle
        (romVerifyIPA ops trOps side deriveU? gensCount ckH commitChecked tr C rPoint vEval proof)).run qc) ∧
      res.1.isOk = true) ↔
      ∃ (U : Affine) (w : Scalar) (us : Array Scalar) (c : Scalar)
        (tr5 tr6 tr8 : ROTranscript) (qc1 qc2 : Sha256ROSpec.QueryCache),
        deriveU? = some U ∧ 2 ^ rPoint.size ≤ gensCount ∧
        ((w, tr5), qc1) ∈ support ((simulateQ Sha256ROSpec.randomOracle
          (trOps.squeezeNonZero (trOps.absorbScalar (trOps.absorbScalarArray
            (trOps.absorbPoint (trOps.absorbPoint tr "ipa_U" U) "ipa_C" C) "ipa_r" rPoint)
            "ipa_v" vEval) "ipa_u_scale")).run qc) ∧
        ((Except.ok (us, tr6) : Except String (Array Scalar × ROTranscript)), qc2) ∈
          support ((simulateQ Sha256ROSpec.randomOracle
            (romReplayIPARounds trOps side proof.L proof.R 0 tr5
              (Array.emptyWithCapacity rPoint.size))).run qc1) ∧
        ((c, tr8), res.2) ∈ support ((simulateQ Sha256ROSpec.randomOracle
          (trOps.squeeze (trOps.absorbPoint tr6 "ipa_schnorr" proof.rSchnorr) "ipa_schnorr")).run qc2) ∧
        res.1 = .ok tr8 ∧
        ipaAcceptsAtChallenges ops U ckH C commitChecked rPoint vEval
          proof.L proof.R w us proof.rSchnorr c proof.z1 proof.z2 = true := by
  sorry

/-- Computable `FinEnum` instance for `IPAChallengeFamily F k i` via `FieldModel.finEnum` / `unitsFinEnum`. -/
@[instance_reducible] def finEnumIPAChallenge (F : Type) [FieldModel F] (k : Nat)
    (i : Fin (k + 2)) : FinEnum (IPAChallengeFamily F k i) :=
  if h0 : i.val == 0 then
    cast (by simp [IPAChallengeFamily, h0]) (FieldModel.unitsFinEnum F)
  else if hk1 : i.val < k + 1 then
    cast (by simp [IPAChallengeFamily, h0, hk1]) (FieldModel.unitsFinEnum F)
  else
    cast (by simp [IPAChallengeFamily, h0, hk1]) (FieldModel.finEnum F)

/-- Computable `DecidableEq` instance for `IPAChallengeFamily F k i`. -/
@[instance_reducible] def decEqIPAChallenge (F : Type) [FieldModel F] (k : Nat)
    (i : Fin (k + 2)) : DecidableEq (IPAChallengeFamily F k i) :=
  (finEnumIPAChallenge F k i).decEq

/-- `Nonempty` witness for `IPAChallengeFamily F k i`. -/
theorem nonemptyIPAChallenge (F : Type) [FieldModel F] (k : Nat)
    (i : Fin (k + 2)) : Nonempty (IPAChallengeFamily F k i) :=
  if h0 : i.val == 0 then
    cast (by simp [IPAChallengeFamily, h0]) (⟨1⟩ : Nonempty Fˣ)
  else if hk1 : i.val < k + 1 then
    cast (by simp [IPAChallengeFamily, h0, hk1]) (⟨1⟩ : Nonempty Fˣ)
  else
    cast (by simp [IPAChallengeFamily, h0, hk1]) (⟨0⟩ : Nonempty F)

/-- Computable `SampleableType` instance for `IPAChallengeFamily F k i`. -/
@[instance_reducible] def sampleableIPAChallenge (F : Type) [FieldModel F] (k : Nat)
    (i : Fin (k + 2)) : SampleableType (IPAChallengeFamily F k i) :=
  @FinEnum.SampleableType _ (finEnumIPAChallenge F k i) (nonemptyIPAChallenge F k i)

/-- **Probabilistic Interactive Knowledge Soundness of `IPACore` (`G4`, `I2c`)**:
for any randomized `(k + 2)`-round interactive `IPACore` prover run under `Rewinding.fixedTape`,
`Rewinding.recover` + `Rewinding.thresholdFinder` (`expectedCalls ≤ 4 * 5 ^ k`) +
`ipaScalarTreeExtract` extracts either a valid multilinear Pedersen opening `(a, rA)` of `comm`
at `rPoint` to `vEval` or a non-trivial `DiscreteLogRelation` on `ipaBasis ck uIpa (2 ^ k)`. -/
theorem ipa_interactive_knowledge_soundness
    {F Comm Jac CK StdInst RelInst G : Type}
    [FieldModel F] [TranscriptField F] [AddCommGroup G]
    [C : LawfulCommitmentCurve F Comm Jac CK StdInst RelInst G]
    {ck : CK} (hKey : LawfulCommitmentKey (C := C) ck)
    (uIpa comm : Comm) (huIpa : C.ipaOps.affineIsOnCurve uIpa = true)
    (rPoint : Array F) (k : Nat) (hk : rPoint.size = k) (hkPos : 1 ≤ k) (hk62 : k ≤ 62)
    (hlen : 2 ^ k ≤ (C.ckGens ck).size) (hUS : 2 ^ k * 64 < USize.size)
    (hCard : 5 ≤ FieldModel.modulus F - 1) (vEval : F)
    (prover : ProbComp
      ((Fˣ → (j : Fin k) → (Fin j.val → Fˣ) → Comm × Comm) ×
       (Fˣ → (Fin k → Fˣ) → Comm) ×
       (Fˣ → (Fin k → Fˣ) → F → F × F))) :
    letI : Module F G := FieldModel.moduleOfOrderDvd hKey.order_dvd
    letI : ∀ i, FinEnum (IPAChallengeFamily F k i) := finEnumIPAChallenge F k
    letI : ∀ i, Nonempty (IPAChallengeFamily F k i) := nonemptyIPAChallenge F k
    letI : ∀ i, SampleableType (IPAChallengeFamily F k i) := sampleableIPAChallenge F k
    letI : ∀ i, DecidableEq (IPAChallengeFamily F k i) := decEqIPAChallenge F k
    letI : SampleableType ((i : Fin (k + 2)) → IPAChallengeFamily F k i) :=
      SampleableType.piOfFintype (IPAChallengeFamily F k)
    let toF : (i : Fin (k + 2)) → IPAChallengeFamily F k i → F := fun i x =>
      if h0 : i.val == 0 then (cast (by simp [IPAChallengeFamily, h0]) x : Fˣ).val
      else if hk1 : i.val < k + 1 then (cast (by simp [IPAChallengeFamily, h0, hk1]) x : Fˣ).val
      else cast (by simp [IPAChallengeFamily, h0, hk1]) x
    let run : ((i : Fin (k + 2)) → IPAChallengeFamily F k i) → ProbComp (Bool × (F × F)) := fun ch => do
      let (prvLR, prvS, prvResp) ← prover
      let w : Fˣ := cast (by simp [IPAChallengeFamily]) (ch ⟨0, by omega⟩)
      let uVec : Fin k → Fˣ := fun j =>
        cast (by dsimp [IPAChallengeFamily]; simp [Nat.succ_lt_succ j.isLt]) (ch ⟨j.val + 1, by omega⟩)
      let c : F := cast (by dsimp [IPAChallengeFamily]; simp) (ch ⟨k + 1, by omega⟩)
      let ls := Array.ofFn fun j : Fin k => (prvLR w j (fun i => uVec ⟨i.val, lt_trans i.isLt j.isLt⟩)).1
      let rs := Array.ofFn fun j : Fin k => (prvLR w j (fun i => uVec ⟨i.val, lt_trans i.isLt j.isLt⟩)).2
      let rS := prvS w uVec
      let (z1, z2) := prvResp w uVec c
      let ok := ipaAcceptsAtChallenges C.ipaOps uIpa (C.ckH ck) comm (C.commitChecked ck)
        rPoint vEval ls rs w.val (Array.ofFn fun j => (uVec j).val) rS c z1 z2
      pure (ok, (z1, z2))
    let extFun : Rewinding.VecTree (IPAChallengeFamily F k) (ipaThresholds k) →
        (((i : Fin (k + 2)) → Fin (ipaThresholds k i)) → Bool × (F × F)) →
        ProbComp ((Array F × F) ⊕ (Option (Fin (2 ^ k)) ⊕ Unit → F)) :=
      fun tree resp =>
        pure (ipaScalarTreeExtract k rPoint vEval
          (fun p i => toF i (tree.leaf p i)) (fun p => (resp p).2))
    let attempt := Rewinding.fixedTape.attempt run
      (Rewinding.recover (fun _ p => p.1)
        (Rewinding.thresholdFinder (IPAChallengeFamily F k) (ipaThresholds k))
        Rewinding.VecTree.leaf extFun)
    Rewinding.expectedCalls attempt ≤ 4 * (5 : ℝ≥0∞) ^ k ∧
    Pr{let ok ← do
         let ch ← $ᵗ ((i : Fin (k + 2)) → IPAChallengeFamily F k i)
         Prod.fst <$> run ch}[ok = true] ≤
      ipaInteractiveError (FieldModel.modulus F) k +
      Pr{let z ← attempt}[∃ out, z.1 = some out ∧
        match out with
        | .inl (a, rA) =>
            a.size = 2 ^ k ∧
            comm = C.commitBlindedAffine ck a rA ∧
            vEval = MLE.innerProd a (EqPoly.evals rPoint)
        | .inr coeffs =>
            coeffs ≠ 0 ∧
            DiscreteLogRelation.representationEval
              (ipaBasis (F := F) (G := G) (C := C) ck uIpa (2 ^ k) hlen) coeffs = 0] := by
  sorry

/-- **Explicit Witness-Free Interactive `IPACore` Simulator (`I2c`, `D19` Layer A)**:
takes **only** public inputs `(ops, ckH, uIpa, comm, commitChecked, rPoint, vEval)` and verifier
challenges `(w, us, c)` — **zero** opening witness `(a, rA)`! Samples uniform curve elements
`L_j = [rL_j] • ckH`, `R_j = [rR_j] • ckH` (`j < k`) and final Schnorr responses `(z1, z2)`, then
solves uniquely in the curve group for `rSchnorr = rhs(z1, z2) - lhsWithoutRSchnorr`. -/
def simIPAInteractive {Affine Jacobian Scalar : Type} [PrimeField Scalar] [SampleableType Scalar]
    (ops : IPACurveOps Affine Jacobian Scalar) (ckH uIpa comm : Affine)
    (commitChecked : Array Scalar → Except String Jacobian)
    (rPoint : Array Scalar) (vEval : Scalar)
    (w : Scalar) (us : Array Scalar) (c : Scalar) :
    ProbComp (IPAProof Affine Scalar) := do
  let k := rPoint.size
  let rL ← SampleableType.vector Scalar k
  let rR ← SampleableType.vector Scalar k
  let z1 ← $ᵗ Scalar
  let z2 ← $ᵗ Scalar
  let ls := Array.ofFn fun j : Fin k => ops.jacToAffine (ops.affineScalarMul ckH rL[j.val])
  let rs := Array.ofFn fun j : Fin k => ops.jacToAffine (ops.affineScalarMul ckH rR[j.val])
  let uInvs := batchInvert us
  let b0 := computeFinalB rPoint us uInvs
  let s' := foldGenScalars z1 us uInvs
  let gAcc := match commitChecked s' with
    | .ok g => g
    | .error _ => ops.affineToJac ops.affineInf
  let uScaled := ops.jacToAffine (ops.affineScalarMul uIpa w)
  let lhsBase := ops.jacAdd (ops.affineScalarMul comm c) (ops.affineScalarMul uScaled (c * vEval))
  let lhsNoR := IPACore.verifyLhsLoop ops ls rs us uInvs c 0 lhsBase
  let rhs := ops.jacAdd (ops.jacAdd gAcc (ops.affineScalarMul uScaled (z1 * b0)))
    (ops.affineScalarMul ckH z2)
  let negLhsNoR := ops.affineScalarMul (ops.jacToAffine lhsNoR) (-1)
  let rSchnorr := ops.jacToAffine (ops.jacAdd rhs negLhsNoR)
  pure ⟨ls, rs, rSchnorr, z1, z2⟩

/-- Pure interactive `IPACore` prover at fixed challenges `(w, us, c)` over explicit randomness
`rand : IPARandomness Scalar` (matching `IPACore.proveWith` round-by-round). -/
def realIPAInteractiveLoop {Affine Jacobian Scalar : Type} [PrimeField Scalar]
    (ops : IPACurveOps Affine Jacobian Scalar) (uScaled ckH : Affine)
    (rand : IPARandomness Scalar) (us : Array Scalar) (k j : Nat)
    (aCur bCur : Array Scalar) (gCur : Array Affine) (rACur : Scalar)
    (ls rs : Array Affine) :
    Array Affine × Array Affine × Array Scalar × Array Scalar × Array Affine × Scalar :=
  if _hj : j < k then
    let half := aCur.size / 2
    let aL := aCur.extract 0 half; let aR := aCur.extract half (2 * half)
    let bL := bCur.extract 0 half; let bR := bCur.extract half (2 * half)
    let gL := gCur.extract 0 half; let gR := gCur.extract half (2 * half)
    let cL := MLE.innerProd aL bR; let cR := MLE.innerProd aR bL
    let rLj := rand.rL.getD j 0; let rRj := rand.rR.getD j 0
    let ljJ := ops.jacAdd (ops.jacAdd (ops.msm gR aL) (ops.affineScalarMul uScaled cL))
      (ops.affineScalarMul ckH rLj)
    let rjJ := ops.jacAdd (ops.jacAdd (ops.msm gL aR) (ops.affineScalarMul uScaled cR))
      (ops.affineScalarMul ckH rRj)
    let lrAff := ops.batchToAffine #[ljJ, rjJ]
    let lj := lrAff.getD 0 ops.affineInf; let rj := lrAff.getD 1 ops.affineInf
    let uj := us.getD j 1; let uInvj := uj⁻¹
    realIPAInteractiveLoop ops uScaled ckH rand us k (j + 1)
      (IPACore.foldScalarHalves aL aR uj uInvj)
      (IPACore.foldScalarHalves bL bR uInvj uj)
      (IPACore.foldGenHalves ops gL gR uInvj uj)
      (rACur + (uj * uj) * rLj + (uInvj * uInvj) * rRj)
      (ls.push lj) (rs.push rj)
  else
    (ls, rs, aCur, bCur, gCur, rACur)
termination_by k - j

/-- Pure interactive `IPACore` prover transcript at fixed challenges `(w, us, c)`.

This is a proof-side mirror of the runtime IPA prover written against explicit challenges. Its
agreement with the runtime prover (run on a transcript whose squeezes are those challenges) is not
stated in this module, so the interactive zero-knowledge statements are statements about this
mirror. The ROM statements (`compressedSNARK_layerA_rom_zk`, `compressedSNARK_endToEnd_rom_zk`) are
about `romProveCompressedSNARK` and do not depend on the mirror being faithful. -/
def realIPAInteractive {Affine Jacobian Scalar : Type} [PrimeField Scalar]
    (ops : IPACurveOps Affine Jacobian Scalar) (uIpa : Affine)
    (gens : Array Affine) (ckH comm : Affine)
    (rPoint : Array Scalar) (a : Array Scalar) (rA : Scalar)
    (w : Scalar) (us : Array Scalar) (c : Scalar)
    (rand : IPARandomness Scalar) : IPAProof Affine Scalar :=
  let _ := comm
  let k := rPoint.size; let bigK := 2 ^ k
  let uScaled := ops.jacToAffine (ops.affineScalarMul uIpa w)
  let (ls, rs, aFinal, bFinal, gFinal, rAFinal) :=
    realIPAInteractiveLoop ops uScaled ckH rand us k 0 a (EqPoly.evals rPoint)
      (gens.extract 0 bigK) rA (Array.emptyWithCapacity k) (Array.emptyWithCapacity k)
  let g0 := gFinal.getD 0 ops.affineInf
  let b0 := bFinal.getD 0 0
  let a0 := aFinal.getD 0 0
  let g0PlusB0U := ops.jacToAffine (ops.jacAdd (ops.affineToJac g0) (ops.affineScalarMul uScaled b0))
  let rSchnorr := ops.jacToAffine
    (ops.jacAdd (ops.affineScalarMul g0PlusB0U rand.schnorrD)
      (ops.affineScalarMul ckH rand.schnorrS))
  ⟨ls, rs, rSchnorr, c * a0 + rand.schnorrD, c * rAFinal + rand.schnorrS⟩

/-- **Interactive `PerfectHVZK` of Blinded Schnorr `IPACore` (`I2c`, `D19` Layer A, `Finding 8`)**:
over any `[LawfulCommitmentCurve]` where `(· • ck.h : F → G)` is bijective (`ValidNovaZKGenerators`),
for any valid multilinear Pedersen opening `(a, rA)` of `comm` at `rPoint` to `vEval` and **any**
verifier challenges `(w ≠ 0, us ≠ 0, c)`, the real interactive IPA transcript over
`IPARandomness.uniform F k` is **identically distributed (`=ᵈ`, statistical distance `0`)** to
the witness-free simulator `simIPAInteractive`! -/
theorem ipa_interactive_perfectHVZK
    {F Comm Jac CK StdInst RelInst G : Type}
    [FieldModel F] [TranscriptField F] [AddCommGroup G]
    [C : LawfulCommitmentCurve F Comm Jac CK StdInst RelInst G]
    [SampleableType F]
    {ck : CK} (hKey : LawfulCommitmentKey (C := C) ck)
    (hBij : letI : Module F G := FieldModel.moduleOfOrderDvd hKey.order_dvd
            Function.Bijective (fun r : F => r • C.toG (C.ckH ck)))
    (uIpa comm : Comm) (huIpa : C.ipaOps.affineIsOnCurve uIpa = true)
    (rPoint : Array F) (k : Nat) (hk : rPoint.size = k) (hkPos : 1 ≤ k) (hk62 : k ≤ 62)
    (hlen : 2 ^ k ≤ (C.ckGens ck).size) (hUS : 2 ^ k * 64 < USize.size)
    (a : Array F) (rA vEval : F) (ha : a.size = 2 ^ k)
    (hcomm : comm = C.commitBlindedAffine ck a rA)
    (heval : vEval = MLE.innerProd a (EqPoly.evals rPoint))
    (w : F) (hw : w ≠ 0) (us : Array F) (hus : us.size = k) (husNz : ∀ j (hj : j < k), us[j] ≠ 0)
    (c : F) :
    (realIPAInteractive C.ipaOps uIpa (C.ckGens ck) (C.ckH ck) comm rPoint a rA w us c <$>
      IPARandomness.uniform F k) =ᵈ
    simIPAInteractive C.ipaOps (C.ckH ck) uIpa comm (C.commitChecked ck) rPoint vEval w us c := by
  sorry

end BellaNova.Nova.Protocol

end
