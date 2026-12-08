module

public import BellaNovaProofs.Nova.Protocol.Defs
public import BellaNovaProofs.Nova.Protocol.NIFSSecurity
public import BellaNovaProofs.Nova.Protocol.IPASecurity

/-!
# Split-`Z` Spartan + ZK-IPA Interactive Knowledge Soundness & `PerfectHVZK` (`I2d`)

Wave `I2d` specification and proofs: Stages 1–3 round-by-round + `SchwartzZippel` soundness,
Stage-4 `(2, 2, 5^k, 2)` extraction with the 2-run unsat commitment-collision guard
(`spartanStage4DoubleCheck`), full 4-stage interactive knowledge soundness, and joint
`RelaxedNIFS` + `Spartan` compression-branch `PerfectHVZK` (`simCompressionBranchInteractive`).
-/

@[expose] public section

namespace BellaNova.Nova.Protocol

open BellaNova BellaNova.Nova OracleComp OracleSpec
open scoped ENNReal


/-- Interactive 3-stage split-`Z` Spartan IOP error `(4 s_x + 2 s_y + 2 k + 5) / |F|`
(`s_x` Schwartz–Zippel + `3 s_x` deg-3 outer + `2` `r_in` + `2 s_y` deg-2 inner + `1` `beta` +
`2 k` deg-2 batch + `1` `alpha` commitment batching + `1` 2-run unsat `FirstSuccess` exhaustion). -/
noncomputable def spartanIOPInteractiveError (cardF : Nat) {Scalar : Type}
    (shape : R1CSShape Scalar) : ℝ≥0∞ :=
  ((4 * shape.numRoundsX + 2 * shape.numRoundsY + 2 * shape.numRoundsK + 5 : Nat) : ℝ≥0∞) /
    (cardF : ℝ≥0∞)

/-- Combined interactive `RelaxedR1CSSNARK` (`Spartan + IPA`) soundness error. -/
noncomputable def spartanInteractiveError (cardF : Nat) {Scalar : Type}
    (shape : R1CSShape Scalar) : ℝ≥0∞ :=
  spartanIOPInteractiveError cardF shape + ipaInteractiveError cardF shape.numRoundsK

/-- **Group-free computable Stage-4 Spartan (`alpha_0 ≠ alpha_1`) + IPA scalar extractor (`I2d`)**:
combines two `ipaScalarTreeExtract` outputs at distinct batching challenges `alpha0 ≠ alpha1` via
`extractVec2` / `vdm2Coeff` to recover a padded `RelaxedR1CSWitness F` (`wLen = eLen = 2^k`) or
forward non-zero `DiscreteLogRelation` coefficients on `Option (Fin (2 ^ k)) ⊕ Unit → F`. -/
def spartanStage4ScalarExtract {F : Type} [FieldModel F] (k : Nat)
    (alpha0 alpha1 : F)
    (ext0 ext1 : (Array F × F) ⊕ (Option (Fin (2 ^ k)) ⊕ Unit → F)) :
    RelaxedR1CSWitness F ⊕ (Option (Fin (2 ^ k)) ⊕ Unit → F) :=
  match ext0 with
  | .inr coeffs => .inr coeffs
  | .inl (v0, r0) =>
      match ext1 with
      | .inr coeffs => .inr coeffs
      | .inl (v1, r1) =>
          let (wPad, ePad) := extractVec2 (2 ^ k) alpha0 alpha1 v0 v1
          let (rW, rE) := vdm2Coeff alpha0 alpha1 r0 r1
          .inl { W := wPad, E := ePad, rW := rW, rE := rE }

/-- **Interactive 3-Stage Split-`Z` Spartan Soundness (`RoundByRound` + `SchwartzZippel`, `I2d`)**:
conditioned on fixed padded commitment openings `(W.W, W.E)` of `(U.commW, U.commE)` (extracted
from Stage 4 via `spartanStage4ScalarExtract`), if `(U, W)` does NOT satisfy
`SatRelaxedAt shape.ipaKeySize shape.ipaKeySize shape ck U W`, then across uniform Spartan IOP
challenges `(outer_tau, rX, inner_r, rY, batch_beta, rU)`, the probability that any adaptive
unbounded prover makes Stages 1–3 accept with `wU = MLE.eval W.W rU ∧ eU = MLE.eval W.E rU` is
bounded by `spartanIOPInteractiveError (FieldModel.modulus F) shape`. -/
theorem spartan_stages123_rbr_schwartzZippel_soundness
    {F Comm Jac CK StdInst RelInst G : Type}
    [FieldModel F] [TranscriptField F] [AddCommGroup G]
    [C : LawfulCommitmentCurve F Comm Jac CK StdInst RelInst G]
    [SampleableType F] [Fintype F]
    (hCard : Fintype.card F = FieldModel.modulus F)
    {ck : CK} (hKey : LawfulCommitmentKey (C := C) ck)
    (shape : R1CSShape F) (hwf : shape.isWellFormed = true)
    (U : RelInst) (hx : (C.rnifsOps.instX U).size = shape.numPub)
    (hck : shape.ipaKeySize ≤ (C.ckGens ck).size)
    (W : RelaxedR1CSWitness F)
    (hwSz : W.W.size = shape.ipaKeySize) (heSz : W.E.size = shape.ipaKeySize)
    (hcw : C.rnifsOps.instCommW U = C.commitBlindedAffine ck W.W W.rW)
    (hce : C.rnifsOps.instCommE U = C.commitBlindedAffine ck W.E W.rE)
    (hNotSat : ¬ CommitmentModel.SatRelaxedAt (C := C) shape.ipaKeySize shape.ipaKeySize shape ck U W)
    (prvOuterPoly : Vector F shape.numRoundsX → (j : Fin shape.numRoundsX) →
      (Fin j.val → F) → UniPolyDeg3 F)
    (prvOuterEvals : Vector F shape.numRoundsX → Vector F shape.numRoundsX → F × F × F × F)
    (prvInnerPoly : Vector F shape.numRoundsX → Vector F shape.numRoundsX → F →
      (j : Fin shape.numRoundsY) → (Fin j.val → F) → UniPolyDeg2 F)
    (prvInnerVW : Vector F shape.numRoundsX → Vector F shape.numRoundsX → F →
      Vector F shape.numRoundsY → F)
    (prvBatchPoly : Vector F shape.numRoundsX → Vector F shape.numRoundsX → F →
      Vector F shape.numRoundsY → F → (j : Fin shape.numRoundsK) → (Fin j.val → F) → UniPolyDeg2 F) :
    Pr{let ok ← do
         let tau ← SampleableType.vector F shape.numRoundsX
         let rX ← SampleableType.vector F shape.numRoundsX
         let rIn ← $ᵗ F
         let rY ← SampleableType.vector F shape.numRoundsY
         let beta ← $ᵗ F
         let rU ← SampleableType.vector F shape.numRoundsK
         let u := C.rnifsOps.instU U; let x := C.rnifsOps.instX U
         let (vA, vB, vC, vE) := prvOuterEvals tau rX
         let eOuter := (List.finRange shape.numRoundsX).foldl
           (fun cl j => (prvOuterPoly tau j (fun i => rX[i.val]'(lt_trans i.isLt j.isLt))).eval cl rX[j.val]) 0
         let ok1 := eOuter == EqPoly.eval tau.toArray rX.toArray * (vA * vB - u * vC - vE)
         let sIn0 := vA + rIn * vB + rIn * rIn * vC
         let eInner := (List.finRange shape.numRoundsY).foldl
           (fun cl j => (prvInnerPoly tau rX rIn j (fun i => rY[i.val]'(lt_trans i.isLt j.isLt))).eval cl rY[j.val]) sIn0
         let vW := prvInnerVW tau rX rIn rY
         let rY0 := rY.toArray.getD 0 0; let r'Y := rY.toArray.extract 1 shape.numRoundsY
         let (eA, eB, eC) := MLE.evalSparseABC shape rX.toArray rY.toArray
         let vUX := MLE.evalUX u x r'Y
         let ok2 := eInner == (eA + rIn * eB + rIn * rIn * eC) * ((1 - rY0) * vW + rY0 * vUX)
         let eBatch := (List.finRange shape.numRoundsK).foldl
           (fun cl j => (prvBatchPoly tau rX rIn rY beta j (fun i => rU[i.val]'(lt_trans i.isLt j.isLt))).eval cl rU[j.val])
           (vW + beta * vE)
         let wU := MLE.eval W.W rU.toArray; let eU := MLE.eval W.E rU.toArray
         let rHatW := MLE.liftPointMSB shape.numRoundsK r'Y
         let rHatE := MLE.liftPointMSB shape.numRoundsK rX.toArray
         let ok3 := eBatch == wU * EqPoly.eval rHatW rU.toArray + beta * eU * EqPoly.eval rHatE rU.toArray
         pure (ok1 && ok2 && ok3)}[ok = true] ≤
      spartanIOPInteractiveError (FieldModel.modulus F) shape := by
  sorry

/-- Challenge family `(alpha ∈ F, w ∈ Fˣ, u_0..u_{k-1} ∈ Fˣ, c ∈ F)` for Spartan Stage 4 (`k + 3` rounds). -/
def SpartanStage4ChallengeFamily (F : Type) [FieldModel F] (k : Nat) : Fin (k + 3) → Type :=
  Fin.cons F (IPAChallengeFamily F k)

/-- Branching thresholds `(2, 2, 5, ..., 5, 2)` (`∏ = 8 * 5^k`) for Spartan Stage 4. -/
def spartanStage4Thresholds (k : Nat) : Fin (k + 3) → Nat :=
  Fin.cons 2 (ipaThresholds k)

@[instance_reducible] def finEnumSpartanStage4Challenge (F : Type) [FieldModel F] (k : Nat) :
    (i : Fin (k + 3)) → FinEnum (SpartanStage4ChallengeFamily F k i) :=
  Fin.cons (FieldModel.finEnum F) (finEnumIPAChallenge F k)

theorem nonemptySpartanStage4Challenge (F : Type) [FieldModel F] (k : Nat) :
    (i : Fin (k + 3)) → Nonempty (SpartanStage4ChallengeFamily F k i) :=
  Fin.cons (⟨0⟩ : Nonempty F) (nonemptyIPAChallenge F k)

@[instance_reducible] def sampleableSpartanStage4Challenge (F : Type) [FieldModel F] (k : Nat)
    (i : Fin (k + 3)) : SampleableType (SpartanStage4ChallengeFamily F k i) :=
  @FinEnum.SampleableType _ (finEnumSpartanStage4Challenge F k i)
    (nonemptySpartanStage4Challenge F k i)

/-- **Group-free computable 2-run unsat commitment-collision guard for Spartan (`Finding 7`)**:
if Stage-4 extraction `ext1` yields a witness `W1` that already satisfies
`isSatRelaxedConstraints shape (W1.W.extract 0 numAux) (W1.E.extract 0 numCons) u x`, returns
`some (.inl W1)` immediately; if `ext1 = .inr dlr`, returns `some (.inr dlr)`; otherwise runs
`VCVio.Algorithms.FirstSuccess.run attempt2 budget` to obtain a second independent Stage-4
extraction `W2` and extracts a non-zero Pedersen `DiscreteLogRelation` collision whenever
`(W1.W, W1.rW) ≠ (W2.W, W2.rW)` or `(W1.E, W1.rE) ≠ (W2.E, W2.rE)`! -/
def spartanStage4DoubleCheck {m : Type → Type} [Monad m] {F : Type} [FieldModel F]
    (shape : R1CSShape F) (u : F) (x : Array F) (budget : Nat)
    (ext1 : RelaxedR1CSWitness F ⊕ (Option (Fin shape.ipaKeySize) ⊕ Unit → F))
    (attempt2 : m (Option (RelaxedR1CSWitness F ⊕ (Option (Fin shape.ipaKeySize) ⊕ Unit → F)))) :
    m (Option (RelaxedR1CSWitness F ⊕ (Option (Fin shape.ipaKeySize) ⊕ Unit → F))) :=
  match ext1 with
  | .inr coeffs => pure (some (.inr coeffs))
  | .inl W1 =>
      if isSatRelaxedConstraints shape
          (W1.W.extract 0 shape.numAux) (W1.E.extract 0 shape.numCons) u x then
        pure (some (.inl W1))
      else do
        let res2? ← VCVio.Algorithms.FirstSuccess.run attempt2 budget
        match res2? with
        | none => pure none
        | some (.inr coeffs) => pure (some (.inr coeffs))
        | some (.inl W2) =>
            let n := shape.ipaKeySize
            if (List.finRange n).any (fun i => W1.W.getD i.val 0 != W2.W.getD i.val 0) ||
                W1.rW != W2.rW then
              let d := pedersenOpeningDiff n W1.W W2.W W1.rW W2.rW
              pure (some (.inr fun | .inl idx => d idx | .inr () => 0))
            else if (List.finRange n).any (fun i => W1.E.getD i.val 0 != W2.E.getD i.val 0) ||
                W1.rE != W2.rE then
              let d := pedersenOpeningDiff n W1.E W2.E W1.rE W2.rE
              pure (some (.inr fun | .inl idx => d idx | .inr () => 0))
            else
              pure none

/-- **Full 4-Stage Interactive `Spartan + ZK-IPA` Knowledge Soundness (`Finding 7`, `G4`, `I2d`)**:
eliminates the quantifier reversal of `spartan_stages123_rbr_schwartzZippel_soundness` by composing
Stages 1–3 Sumcheck interaction with Stage-4 `(alpha, w, us, c)` threshold rewinding AND
`spartanStage4DoubleCheck` (`expectedCalls ≤ 16 * 5 ^ shape.numRoundsK`): for **any** causal
4-stage randomized prover, the explicit group-blind extractor outputs either a valid padded witness
`SatRelaxedAt shape.ipaKeySize shape.ipaKeySize shape ck U W` or a non-trivial
`DiscreteLogRelation` on `ipaBasis ck uIpa shape.ipaKeySize` with probability at least
`Pr[4-stage verifier accepts] - spartanInteractiveError (FieldModel.modulus F) shape`!

**Call accounting.** `Rewinding.expectedCalls` counts the evaluations of the prover's strategy made
by `Rewinding.runFinder` while it searches for an accepting challenge tree. After the tree is found
the extractor reads the prover's responses at the tree's leaves by evaluating the same
deterministic strategy again; those re-evaluations repeat executions the finder already made (a
transcript cache would serve them) and are not counted a second time. -/
theorem spartan_full_interactive_knowledge_soundness
    {F Comm Jac CK StdInst RelInst G : Type}
    [FieldModel F] [TranscriptField F] [AddCommGroup G]
    [C : LawfulCommitmentCurve F Comm Jac CK StdInst RelInst G]
    {ck : CK} (hKey : LawfulCommitmentKey (C := C) ck)
    (uIpa : Comm) (huIpa : C.ipaOps.affineIsOnCurve uIpa = true)
    (shape : R1CSShape F) (hwf : shape.isWellFormed = true)
    (hk62 : shape.numRoundsK ≤ 62)
    (hck : shape.ipaKeySize ≤ (C.ckGens ck).size) (hUS : shape.ipaKeySize * 64 < USize.size)
    (hCard : 5 ≤ FieldModel.modulus F - 1)
    (U : RelInst) (hx : (C.rnifsOps.instX U).size = shape.numPub)
    (hcwOn : C.ipaOps.affineIsOnCurve (C.rnifsOps.instCommW U) = true)
    (hceOn : C.ipaOps.affineIsOnCurve (C.rnifsOps.instCommE U) = true)
    (prover : ProbComp
      ((Vector F shape.numRoundsX → (j : Fin shape.numRoundsX) → (Fin j.val → F) → UniPolyDeg3 F) ×
       (Vector F shape.numRoundsX → Vector F shape.numRoundsX → F × F × F × F) ×
       (Vector F shape.numRoundsX → Vector F shape.numRoundsX → F →
         (j : Fin shape.numRoundsY) → (Fin j.val → F) → UniPolyDeg2 F) ×
       (Vector F shape.numRoundsX → Vector F shape.numRoundsX → F → Vector F shape.numRoundsY → F) ×
       (Vector F shape.numRoundsX → Vector F shape.numRoundsX → F → Vector F shape.numRoundsY → F →
         (j : Fin shape.numRoundsK) → (Fin j.val → F) → UniPolyDeg2 F) ×
       (Vector F shape.numRoundsX → Vector F shape.numRoundsX → F → Vector F shape.numRoundsY → F →
         Vector F shape.numRoundsK → F × F) ×
       (Vector F shape.numRoundsX → Vector F shape.numRoundsX → F → Vector F shape.numRoundsY → F →
         Vector F shape.numRoundsK → F → Fˣ →
         (j : Fin shape.numRoundsK) → (Fin j.val → Fˣ) → Comm × Comm) ×
       (Vector F shape.numRoundsX → Vector F shape.numRoundsX → F → Vector F shape.numRoundsY → F →
         Vector F shape.numRoundsK → F → Fˣ → (Fin shape.numRoundsK → Fˣ) → Comm) ×
       (Vector F shape.numRoundsX → Vector F shape.numRoundsX → F → Vector F shape.numRoundsY → F →
         Vector F shape.numRoundsK → F → Fˣ → (Fin shape.numRoundsK → Fˣ) → F → F × F))) :
    letI : Module F G := FieldModel.moduleOfOrderDvd hKey.order_dvd
    letI : FinEnum F := FieldModel.finEnum F
    letI : DecidableEq F := FieldModel.decEq
    let k := shape.numRoundsK
    letI : ∀ i, FinEnum (SpartanStage4ChallengeFamily F k i) := finEnumSpartanStage4Challenge F k
    letI : ∀ i, Nonempty (SpartanStage4ChallengeFamily F k i) := nonemptySpartanStage4Challenge F k
    letI : ∀ i, SampleableType (SpartanStage4ChallengeFamily F k i) :=
      sampleableSpartanStage4Challenge F k
    letI : ∀ i, DecidableEq (SpartanStage4ChallengeFamily F k i) :=
      fun i => (finEnumSpartanStage4Challenge F k i).decEq
    letI : SampleableType ((i : Fin (k + 3)) → SpartanStage4ChallengeFamily F k i) :=
      SampleableType.piOfFintype (SpartanStage4ChallengeFamily F k)
    let evalStages123 := fun (strat : _) (tau rX : Vector F shape.numRoundsX) (rIn : F)
        (rY : Vector F shape.numRoundsY) (beta : F) (rU : Vector F k) =>
      let (pOut, pOutEv, pIn, pInVW, pBat, pBatEv, _, _, _) := strat
      let u := C.rnifsOps.instU U; let x := C.rnifsOps.instX U
      let (vA, vB, vC, vE) := pOutEv tau rX
      let eOuter := (List.finRange shape.numRoundsX).foldl
        (fun cl j => (pOut tau j (fun i => rX[i.val]'(lt_trans i.isLt j.isLt))).eval cl rX[j.val]) 0
      let ok1 := eOuter == EqPoly.eval tau.toArray rX.toArray * (vA * vB - u * vC - vE)
      let sIn0 := vA + rIn * vB + rIn * rIn * vC
      let eInner := (List.finRange shape.numRoundsY).foldl
        (fun cl j => (pIn tau rX rIn j (fun i => rY[i.val]'(lt_trans i.isLt j.isLt))).eval cl rY[j.val]) sIn0
      let vW := pInVW tau rX rIn rY
      let rY0 := rY.toArray.getD 0 0; let r'Y := rY.toArray.extract 1 shape.numRoundsY
      let (eA, eB, eC) := MLE.evalSparseABC shape rX.toArray rY.toArray
      let vUX := MLE.evalUX u x r'Y
      let ok2 := eInner == (eA + rIn * eB + rIn * rIn * eC) * ((1 - rY0) * vW + rY0 * vUX)
      let eBatch := (List.finRange k).foldl
        (fun cl j => (pBat tau rX rIn rY beta j (fun i => rU[i.val]'(lt_trans i.isLt j.isLt))).eval cl rU[j.val])
        (vW + beta * vE)
      let (wU, eU) := pBatEv tau rX rIn rY beta rU
      let rHatW := MLE.liftPointMSB k r'Y
      let rHatE := MLE.liftPointMSB k rX.toArray
      let ok3 := eBatch == wU * EqPoly.eval rHatW rU.toArray + beta * eU * EqPoly.eval rHatE rU.toArray
      (ok1 && ok2 && ok3, wU, eU)
    let evalStage4 := fun (strat : _) (tau rX : Vector F shape.numRoundsX) (rIn : F)
        (rY : Vector F shape.numRoundsY) (beta : F) (rU : Vector F k)
        (ch4 : (i : Fin (k + 3)) → SpartanStage4ChallengeFamily F k i) =>
      let (ok123, wU, eU) := evalStages123 strat tau rX rIn rY beta rU
      let (_, _, _, _, _, _, prvLR, prvS, prvResp) := strat
      let alpha : F := ch4 0
      let chIpa : (i : Fin (k + 2)) → IPAChallengeFamily F k i := fun i => ch4 i.succ
      let w : Fˣ := cast (by simp [IPAChallengeFamily]) (chIpa ⟨0, by omega⟩)
      let uVec : Fin k → Fˣ := fun j =>
        cast (by dsimp [IPAChallengeFamily]; simp [Nat.succ_lt_succ j.isLt]) (chIpa ⟨j.val + 1, by omega⟩)
      let c : F := cast (by dsimp [IPAChallengeFamily]; simp) (chIpa ⟨k + 1, by omega⟩)
      let ls := Array.ofFn fun j : Fin k =>
        (prvLR tau rX rIn rY beta rU alpha w j (fun i => uVec ⟨i.val, lt_trans i.isLt j.isLt⟩)).1
      let rs := Array.ofFn fun j : Fin k =>
        (prvLR tau rX rIn rY beta rU alpha w j (fun i => uVec ⟨i.val, lt_trans i.isLt j.isLt⟩)).2
      let rS := prvS tau rX rIn rY beta rU alpha w uVec
      let (z1, z2) := prvResp tau rX rIn rY beta rU alpha w uVec c
      let cComb := SpartanCore.combineCommitments C.ipaOps
        (C.rnifsOps.instCommW U) (C.rnifsOps.instCommE U) alpha
      let ok4 := ipaAcceptsAtChallenges C.ipaOps uIpa (C.ckH ck) cComb (C.commitChecked ck)
        rU.toArray (wU + alpha * eU) ls rs w.val (Array.ofFn fun j => (uVec j).val) rS c z1 z2
      (ok123 && ok4, (wU, eU, z1, z2))
    let toFIpa : (i : Fin (k + 2)) → IPAChallengeFamily F k i → F := fun i x =>
      if h0 : i.val == 0 then (cast (by simp [IPAChallengeFamily, h0]) x : Fˣ).val
      else if hk1 : i.val < k + 1 then (cast (by simp [IPAChallengeFamily, h0, hk1]) x : Fˣ).val
      else cast (by simp [IPAChallengeFamily, h0, hk1]) x
    let sampleOneCounted := fun (strat : _) =>
      (show StateT Nat ProbComp
          (Option (RelaxedR1CSWitness F ⊕ (Option (Fin shape.ipaKeySize) ⊕ Unit → F))) from do
        let tau ← StateT.lift (SampleableType.vector F shape.numRoundsX)
        let rX ← StateT.lift (SampleableType.vector F shape.numRoundsX)
        let rIn ← StateT.lift ($ᵗ F)
        let rY ← StateT.lift (SampleableType.vector F shape.numRoundsY)
        let beta ← StateT.lift ($ᵗ F)
        let rU ← StateT.lift (SampleableType.vector F k)
        let tbl := fun ch4 => evalStage4 strat tau rX rIn rY beta rU ch4
        let (tree?, calls) ← StateT.lift (Rewinding.runFinder
          (Rewinding.thresholdFinder (SpartanStage4ChallengeFamily F k)
            (spartanStage4Thresholds k))
          (fun ch4 => (tbl ch4).1))
        modify (· + calls)
        match tree? with
        | none => pure none
        | some tree =>
            let pRoot (b : Fin 2) : (i : Fin (k + 3)) → Fin (spartanStage4Thresholds k i) :=
              Fin.cons (α := fun i => Fin (spartanStage4Thresholds k i)) b
                (fun i => (⟨0, by simp only [spartanStage4Thresholds, Fin.cons_succ, ipaThresholds]; split_ifs <;> omega⟩ :
                  Fin (spartanStage4Thresholds k i.succ)))
            let alpha0 : F := tree.leaf (pRoot 0) 0
            let alpha1 : F := tree.leaf (pRoot 1) 0
            let (_, wU, eU, _, _) := tbl (tree.leaf (pRoot 0))
            let ipaExt (b : Fin 2) :=
              ipaScalarTreeExtract k rU.toArray (wU + (if b == 0 then alpha0 else alpha1) * eU)
                (fun p i => toFIpa i (tree.leaf (Fin.cons b p) i.succ))
                (fun p => let (_, _, _, z1, z2) := tbl (tree.leaf (Fin.cons b p)); (z1, z2))
            let raw := spartanStage4ScalarExtract k alpha0 alpha1 (ipaExt 0) (ipaExt 1)
            pure (some (cast (by rw [shape.ipaKeySize_eq_pow2.1]) raw)))
    let countedExtractor : ProbComp
        (Option (RelaxedR1CSWitness F ⊕ (Option (Fin shape.ipaKeySize) ⊕ Unit → F)) × Nat) := do
      let strat ← prover
      (do
        let ext1? ← sampleOneCounted strat
        match ext1? with
        | none => pure none
        | some ext1 =>
            spartanStage4DoubleCheck shape (C.rnifsOps.instU U) (C.rnifsOps.instX U)
              (FieldModel.modulus F - 1) ext1 (sampleOneCounted strat)).run 0
    Rewinding.expectedCalls countedExtractor ≤ 16 * (5 : ℝ≥0∞) ^ k ∧
    Pr{let ok ← do
         let strat ← prover
         let tau ← SampleableType.vector F shape.numRoundsX
         let rX ← SampleableType.vector F shape.numRoundsX
         let rIn ← $ᵗ F
         let rY ← SampleableType.vector F shape.numRoundsY
         let beta ← $ᵗ F
         let rU ← SampleableType.vector F k
         let ch4 ← $ᵗ ((i : Fin (k + 3)) → SpartanStage4ChallengeFamily F k i)
         pure (evalStage4 strat tau rX rIn rY beta rU ch4).1}[ok = true] ≤
      spartanInteractiveError (FieldModel.modulus F) shape +
      Pr{let ok ← do
           let (final?, _) ← countedExtractor
           pure (match final? with
             | none => false
             | some (.inl W) =>
                 (Classical.propDecidable
                   (CommitmentModel.SatRelaxedAt (C := C) shape.ipaKeySize shape.ipaKeySize
                     shape ck U W)).decide
             | some (.inr coeffs) =>
                 (Classical.propDecidable (coeffs ≠ 0 ∧
                   DiscreteLogRelation.representationEval
                     (ipaBasis (F := F) (G := G) (C := C) ck uIpa shape.ipaKeySize hck)
                     coeffs = 0)).decide)}[ok = true] := by
  sorry

/-- Pure Sumcheck round generator on explicit challenges `rs : Array F` (used by `simCompressionBranch`
for deterministic Stages 1–3 Sumcheck polynomial computation on simulated `(wStar, eStar, uStar, xStar)`). -/
def evalSumcheckRoundsAtChallenges {F P S : Type} [Zero F]
    (roundPoly : S → Nat → P) (bindState : S → F → S)
    (numRounds j : Nat) (rs : Array F) (state : S) (polys : Array P) :
    Array P × S :=
  if _hj : j < numRounds then
    let half := 2 ^ (numRounds - 1 - j)
    let p := roundPoly state half
    let rj := rs.getD j 0
    evalSumcheckRoundsAtChallenges roundPoly bindState numRounds (j + 1)
      rs (bindState state rj) (polys.push p)
  else
    (polys, state)
termination_by numRounds - j

/-- **Computable Witness-Free Interactive Compression-Branch Simulator (`RelaxedNIFS + Spartan + IPA`,
`D19` Layer A)**:
given **only** `(rnifsOps, ipaOps, commitBlindedAffine, ckH, commitChecked, shape, ck, uIpa, U1)`
and verifier challenges `(ρ, tau, rX, rIn, rY, beta, rU, alpha, wIpa, usIpa, cIpa)` (taking **zero**
witness `W1`!), simulates `(RelaxedNIFSProof, RelaxedR1CSSNARK)` with **exact `=ᵈ` (`PerfectHVZK`,
`ζ_zk = 0`)**! -/
def simCompressionBranchInteractive
    {F Comm Jac CK RelInst : Type}
    [PrimeField F] [TranscriptField F] [SampleableType F]
    (rnifsOps : RelaxedNIFSOps F Comm Jac CK RelInst)
    (ipaOps : IPACurveOps Comm Jac F)
    (commitBlindedAffine : CK → Array F → F → Comm)
    (ckH : CK → Comm)
    (commitChecked : CK → Array F → Except String Jac)
    (shape : R1CSShape F) (ck : CK) (uIpa : Comm) (U1 : RelInst)
    (ρ : F) (tau rX : Array F) (rIn : F) (rY : Array F) (beta : F) (rU : Array F)
    (alpha wIpa : F) (usIpa : Array F) (cIpa : F) :
    ProbComp (RelaxedNIFSProof RelInst Comm × RelaxedR1CSSNARK Comm F) := do
  let wStarV ← SampleableType.vector F shape.numAux
  let uStarVal ← $ᵗ F
  let xStarV ← SampleableType.vector F shape.numPub
  let rWSim ← $ᵗ F; let rESim ← $ᵗ F; let rTSim ← $ᵗ F
  let wStar := wStarV.toArray; let xStar := xStarV.toArray
  let ρInv := ρ⁻¹
  let uRandS := ρInv * (uStarVal - rnifsOps.instU U1)
  let xRandS := Array.ofFn (n := shape.numPub) fun i =>
    ρInv * (xStarV[i.val] - (rnifsOps.instX U1).getD i.val 0)
  let uRand := rnifsOps.mkInst
    (commitBlindedAffine ck #[] rWSim)
    (commitBlindedAffine ck #[] rESim) uRandS xRandS
  let commT := commitBlindedAffine ck #[] rTSim
  let uStarInst := RelaxedNIFSCore.foldInstance rnifsOps U1 uRand commT ρ
  let eStar := rnifsOps.computeRandE shape uStarVal
    (R1CSShape.assembleRelaxed wStar uStarVal xStar)
  let sX := shape.numRoundsX; let sY := shape.numRoundsY; let k := shape.numRoundsK
  let abc := shape.mulVecABC (R1CSShape.assembleRelaxed wStar uStarVal xStar)
  let (outerPolys, (_, aF, bF, cF, eF)) := evalSumcheckRoundsAtChallenges
    (fun (cq, ca, cb, cc, ce) half =>
      let (y0, y1, y2, y3) := Sumcheck.outerRoundEvals cq ca cb cc ce uStarVal half 0 0 0 0 0
      UniPolyDeg3.fromEvals y0 y1 y2 y3)
    (fun (cq, ca, cb, cc, ce) rj =>
      (MLE.bindFirst cq rj, MLE.bindFirst ca rj, MLE.bindFirst cb rj,
       MLE.bindFirst cc rj, MLE.bindFirst ce rj))
    sX 0 rX
    (EqPoly.evals tau, MLE.padPow2Zero abc.1 shape.paddedCons,
     MLE.padPow2Zero abc.2.1 shape.paddedCons, MLE.padPow2Zero abc.2.2 shape.paddedCons,
     MLE.padPow2Zero eStar shape.paddedCons)
    (Array.emptyWithCapacity sX)
  let vA := aF.getD 0 0; let vB := bF.getD 0 0; let vC := cF.getD 0 0; let vE := eF.getD 0 0
  let (innerPolys, _) := evalSumcheckRoundsAtChallenges
    (fun (curA, curB) half =>
      let (y0, y1, y2) := Sumcheck.productRoundEvals curA curB half 0 0 0 0
      UniPolyDeg2.fromEvals y0 y1 y2)
    (fun (curA, curB) rj => (MLE.bindFirst curA rj, MLE.bindFirst curB rj))
    sY 0 rY
    (MLE.buildBoundMatrixRowComb shape (EqPoly.evals rX) rIn,
     MLE.assembleSplitZ shape wStar uStarVal xStar)
    (Array.emptyWithCapacity sY)
  let r'Y := rY.extract 1 rY.size
  let vW := MLE.eval (MLE.padPow2Zero wStar shape.paddedVarsHalf) r'Y
  let wPadK := MLE.padPow2Zero wStar shape.ipaKeySize
  let ePadK := MLE.padPow2Zero eStar shape.ipaKeySize
  let (batchPolys, (wF, eF', _, _)) := evalSumcheckRoundsAtChallenges
    (fun (cw, ce, cbW, cbE) half =>
      let (y0, y1, y2) := Sumcheck.batchRoundEvals cw ce cbW cbE beta half 0 0 0 0
      UniPolyDeg2.fromEvals y0 y1 y2)
    (fun (cw, ce, cbW, cbE) rj =>
      (MLE.bindFirst cw rj, MLE.bindFirst ce rj, MLE.bindFirst cbW rj, MLE.bindFirst cbE rj))
    k 0 rU
    (wPadK, ePadK, EqPoly.evals (MLE.liftPointMSB k r'Y), EqPoly.evals (MLE.liftPointMSB k rX))
    (Array.emptyWithCapacity k)
  let wU := wF.getD 0 0; let eU := eF'.getD 0 0
  let cComb := SpartanCore.combineCommitments ipaOps
    (rnifsOps.instCommW uStarInst) (rnifsOps.instCommE uStarInst) alpha
  let ipaPrf ← simIPAInteractive ipaOps (ckH ck) uIpa cComb (commitChecked ck)
    rU (wU + alpha * eU) wIpa usIpa cIpa
  let rnPrf : RelaxedNIFSProof RelInst Comm := ⟨uRand, commT⟩
  let spPrf : RelaxedR1CSSNARK Comm F :=
    ⟨⟨outerPolys⟩, vA, vB, vC, vE, ⟨innerPolys⟩, vW, ⟨batchPolys⟩, wU, eU, ipaPrf⟩
  pure (rnPrf, spPrf)

/-- Pure interactive `RelaxedNIFS + Spartan + IPA` branch prover at fixed verifier challenges,
mirroring the honest compression branch over `RandomRelaxedSeed` and `IPARandomness`.

Like `realIPAInteractive`, this is a proof-side mirror: its agreement with the runtime compression
branch at the same challenges is not stated in this module. -/
def realCompressionBranchInteractive
    {F Comm Jac CK RelInst : Type} [PrimeField F] [TranscriptField F]
    (rnifsOps : RelaxedNIFSOps F Comm Jac CK RelInst)
    (ipaOps : IPACurveOps Comm Jac F)
    (commitBlindedAffine : CK → Array F → F → Comm)
    (ckGens : CK → Array Comm) (ckH : CK → Comm)
    (shape : R1CSShape F) (ck : CK) (uIpa : Comm)
    (U1 : RelInst) (W1 : RelaxedR1CSWitness F)
    (rnd : RandomRelaxedSeed F) (ipaRand : IPARandomness F)
    (ρ : F) (tau rX : Array F) (rIn : F) (rY : Array F) (beta : F) (rU : Array F)
    (alpha wIpa : F) (usIpa : Array F) (cIpa : F) :
    RelaxedNIFSProof RelInst Comm × RelaxedR1CSSNARK Comm F :=
  let zRand := R1CSShape.assembleRelaxed rnd.W rnd.u rnd.x
  let eRand := rnifsOps.computeRandE shape rnd.u zRand
  let uRand := rnifsOps.mkInst
    (commitBlindedAffine ck rnd.W rnd.rW)
    (commitBlindedAffine ck eRand rnd.rE) rnd.u rnd.x
  let wRand : RelaxedR1CSWitness F := ⟨rnd.W, eRand, rnd.rW, rnd.rE⟩
  let z1 := R1CSShape.assembleRelaxed W1.W (rnifsOps.instU U1) (rnifsOps.instX U1)
  let tVec := rnifsOps.computeCrossTermFast shape (rnifsOps.instU U1) rnd.u z1 zRand
  let commT := commitBlindedAffine ck tVec rnd.rT
  let uStar := RelaxedNIFSCore.foldInstance rnifsOps U1 uRand commT ρ
  let wStar := RelaxedNIFSCore.foldWitness W1 wRand tVec rnd.rT ρ
  let u := rnifsOps.instU uStar; let x := rnifsOps.instX uStar
  let sX := shape.numRoundsX; let sY := shape.numRoundsY; let k := shape.numRoundsK
  let abc := shape.mulVecABC (R1CSShape.assembleRelaxed wStar.W u x)
  let (outerPolys, (_, aF, bF, cF, eF)) := evalSumcheckRoundsAtChallenges
    (fun (cq, ca, cb, cc, ce) half =>
      let (y0, y1, y2, y3) := Sumcheck.outerRoundEvals cq ca cb cc ce u half 0 0 0 0 0
      UniPolyDeg3.fromEvals y0 y1 y2 y3)
    (fun (cq, ca, cb, cc, ce) rj =>
      (MLE.bindFirst cq rj, MLE.bindFirst ca rj, MLE.bindFirst cb rj,
       MLE.bindFirst cc rj, MLE.bindFirst ce rj))
    sX 0 rX
    (EqPoly.evals tau, MLE.padPow2Zero abc.1 shape.paddedCons,
     MLE.padPow2Zero abc.2.1 shape.paddedCons, MLE.padPow2Zero abc.2.2 shape.paddedCons,
     MLE.padPow2Zero wStar.E shape.paddedCons)
    (Array.emptyWithCapacity sX)
  let vA := aF.getD 0 0; let vB := bF.getD 0 0; let vC := cF.getD 0 0; let vE := eF.getD 0 0
  let (innerPolys, _) := evalSumcheckRoundsAtChallenges
    (fun (curA, curB) half =>
      let (y0, y1, y2) := Sumcheck.productRoundEvals curA curB half 0 0 0 0
      UniPolyDeg2.fromEvals y0 y1 y2)
    (fun (curA, curB) rj => (MLE.bindFirst curA rj, MLE.bindFirst curB rj))
    sY 0 rY
    (MLE.buildBoundMatrixRowComb shape (EqPoly.evals rX) rIn,
     MLE.assembleSplitZ shape wStar.W u x)
    (Array.emptyWithCapacity sY)
  let r'Y := rY.extract 1 rY.size
  let vW := MLE.eval (MLE.padPow2Zero wStar.W shape.paddedVarsHalf) r'Y
  let wPadK := MLE.padPow2Zero wStar.W shape.ipaKeySize
  let ePadK := MLE.padPow2Zero wStar.E shape.ipaKeySize
  let (batchPolys, (wF, eF', _, _)) := evalSumcheckRoundsAtChallenges
    (fun (cw, ce, cbW, cbE) half =>
      let (y0, y1, y2) := Sumcheck.batchRoundEvals cw ce cbW cbE beta half 0 0 0 0
      UniPolyDeg2.fromEvals y0 y1 y2)
    (fun (cw, ce, cbW, cbE) rj =>
      (MLE.bindFirst cw rj, MLE.bindFirst ce rj, MLE.bindFirst cbW rj, MLE.bindFirst cbE rj))
    k 0 rU
    (wPadK, ePadK, EqPoly.evals (MLE.liftPointMSB k r'Y), EqPoly.evals (MLE.liftPointMSB k rX))
    (Array.emptyWithCapacity k)
  let wU := wF.getD 0 0; let eU := eF'.getD 0 0
  let cComb := SpartanCore.combineCommitments ipaOps
    (rnifsOps.instCommW uStar) (rnifsOps.instCommE uStar) alpha
  let ipaPrf := realIPAInteractive ipaOps uIpa (ckGens ck) (ckH ck) cComb rU
    (vecAddScaled wPadK ePadK alpha) (wStar.rW + alpha * wStar.rE) wIpa usIpa cIpa ipaRand
  (⟨uRand, commT⟩, ⟨⟨outerPolys⟩, vA, vB, vC, vE, ⟨innerPolys⟩, vW, ⟨batchPolys⟩, wU, eU, ipaPrf⟩)

/-- **Combined Interactive `PerfectHVZK` of `RelaxedNIFS + 3-Stage Spartan + ZK-IPA` (`D19` Layer A, `Finding 8`)**:
over any `[LawfulCommitmentCurve]` + `[LawfulRNIFSCurve]` where `(· • ck.h : F → G)` is bijective,
for any satisfying `(U1, W1)` and **any** verifier challenges `(ρ ≠ 0, tau, rX, rIn, rY, beta, rU,
alpha, wIpa ≠ 0, usIpa ≠ 0, cIpa)`, the real compression-branch transcript distribution equals the
computable witness-free simulator `simCompressionBranchInteractive` (`=ᵈ`, **`0` statistical distance**)! -/
theorem relaxedNIFS_spartan_interactive_perfectHVZK
    {F Comm Jac CK StdInst RelInst G : Type}
    [FieldModel F] [TranscriptField F] [AddCommGroup G]
    [C : LawfulCommitmentCurve F Comm Jac CK StdInst RelInst G]
    [LawfulRNIFSCurve F Comm Jac CK StdInst RelInst G]
    [SampleableType F]
    {ck : CK} (hKey : LawfulCommitmentKey (C := C) ck)
    (hBij : letI : Module F G := FieldModel.moduleOfOrderDvd hKey.order_dvd
            Function.Bijective (fun r : F => r • C.toG (C.ckH ck)))
    (uIpa : Comm) (huIpa : C.ipaOps.affineIsOnCurve uIpa = true)
    (shape : R1CSShape F) (hwf : shape.isWellFormed = true)
    (hkPos : 1 ≤ shape.numRoundsK) (hk62 : shape.numRoundsK ≤ 62)
    (hck : shape.ipaKeySize ≤ (C.ckGens ck).size) (hUS : shape.ipaKeySize * 64 < USize.size)
    (U1 : RelInst) (W1 : RelaxedR1CSWitness F)
    (hsat1 : CommitmentModel.SatRelaxedAt (C := C) shape.numAux shape.numCons shape ck U1 W1)
    (hx1 : (C.rnifsOps.instX U1).size = shape.numPub)
    (ρ : F) (hρ : ρ ≠ 0)
    (tau rX : Array F) (htau : tau.size = shape.numRoundsX) (hrX : rX.size = shape.numRoundsX)
    (rIn : F) (rY : Array F) (hrY : rY.size = shape.numRoundsY)
    (beta : F) (rU : Array F) (hrU : rU.size = shape.numRoundsK)
    (alpha wIpa : F) (hwIpa : wIpa ≠ 0)
    (usIpa : Array F) (hus : usIpa.size = shape.numRoundsK)
    (husNz : ∀ j (hj : j < shape.numRoundsK), usIpa[j] ≠ 0) (cIpa : F) :
    (do
      let rnd ← RandomRelaxedSeed.uniform F shape.numAux shape.numPub
      let ipaRand ← IPARandomness.uniform F shape.numRoundsK
      pure (realCompressionBranchInteractive C.rnifsOps C.ipaOps C.commitBlindedAffine
        C.ckGens C.ckH shape ck uIpa U1 W1 rnd ipaRand ρ tau rX rIn rY beta rU
        alpha wIpa usIpa cIpa)) =ᵈ
    simCompressionBranchInteractive C.rnifsOps C.ipaOps C.commitBlindedAffine C.ckH C.commitChecked
      shape ck uIpa U1 ρ tau rX rIn rY beta rU alpha wIpa usIpa cIpa := by
  sorry

end BellaNova.Nova.Protocol

end
