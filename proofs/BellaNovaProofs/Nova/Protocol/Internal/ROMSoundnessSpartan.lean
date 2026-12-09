module

public import BellaNovaProofs.Nova.Protocol.Internal.ROMSoundnessStage4

/-!
# Adaptive ROM Knowledge Soundness Infrastructure for Spartan (`ROMSoundnessSpartan`)

Generic (curve- and field-polymorphic) adaptive ROM knowledge-soundness building blocks for
`romVerifySpartan` (`Pallas` and `Vesta`), built on `ROMSoundnessCore` and `ROMSoundnessStage4`:

1. `spartanProgDet`, `spartanDecodeFull`, `spartanDecodeStage4`, `spartanRootSlotOf`,
   `spartanIsSat`, and group-blind `spartanRewinder` (calling `ROMSoundnessStage4.stage4DoubleCheck`).
2. `isTotalQueryBound_romVerifySpartan` & `isReachableVerifierBound_romVerifySpartan`.
3. `spartan_slotUniqueAfterProver_{root,alpha,w,u,c}` & `spartan_keyMultiplicityBound_{alpha,c,u}`.
4. `spartan_trace_spec` (all fields needed for `Stage4TraceHyp` + `extraAncSlots = batchSlots`).
5. Unconditional deterministic soundness `spartan_stage4DoubleCheck_sound`.
6. `RatchetOnlyState`, `spartan_combined_rForb_rootExp_le` (1-copy Combined Martingale),
   `spartan_rom_stages123_rbr_le` (inline sorry-free Stages 1–3 + `alpha` RBR soundness),
   and `spartan_squeezeFallback_le`.
7. `spartan_expectedCalls_le` (`≤ 18 * (Q + 1) * 5 ^ shape.numRoundsK`) and
   `spartan_error_arith` (total error `≤ spartanROMError nMod shape Q`).
-/

@[expose] public section

namespace BellaNova.Nova.Protocol

open BellaNova BellaNova.Nova OracleComp OracleSpec
open scoped ENNReal

/-! ### Section 1: Spartan Dimensions, Trace Decoders & Group-Blind Rewinder (Deliverable 1) -/

namespace SpartanAux

lemma shape_ipaKeySize_eq_pow2 {F : Type} (shape : R1CSShape F) :
    shape.ipaKeySize = 2 ^ shape.numRoundsK ∧
    shape.numRoundsX ≤ shape.numRoundsK ∧
    shape.numRoundsW ≤ shape.numRoundsK ∧
    1 ≤ shape.numRoundsX ∧
    1 ≤ shape.numRoundsW ∧
    2 ≤ shape.numRoundsY ∧
    1 ≤ shape.numRoundsK := by
  obtain ⟨hX_eq, _, hX2⟩ := shape.paddedCons_eq_pow2
  obtain ⟨hW_eq, _, _, hW2⟩ := shape.paddedVarsHalf_eq_pow2
  have hX1 : 1 ≤ shape.numRoundsX := by
    by_contra h0
    have hz : shape.numRoundsX = 0 := by omega
    rw [hz, pow_zero] at hX_eq; omega
  have hW1 : 1 ≤ shape.numRoundsW := by
    by_contra h0
    have hz : shape.numRoundsW = 0 := by omega
    rw [hz, pow_zero] at hW_eq; omega
  have hY2 : 2 ≤ shape.numRoundsY := by unfold R1CSShape.numRoundsY; omega
  have hlog : ∀ n, Nat.log2 (2 ^ n) = n := fun n => by
    rw [Nat.log2_eq_log_two, Nat.log_pow (by decide : 1 < 2)]
  have hK_eq : shape.ipaKeySize = 2 ^ shape.numRoundsK := by
    unfold R1CSShape.numRoundsK R1CSShape.ipaKeySize log2Pow2
    rw [hX_eq, hW_eq]
    by_cases hle : shape.numRoundsX ≤ shape.numRoundsW
    · have hpow : 2 ^ shape.numRoundsX ≤ 2 ^ shape.numRoundsW :=
        Nat.pow_le_pow_right (by decide) hle
      rw [Nat.max_eq_right hpow, hlog]
    · have hpow : 2 ^ shape.numRoundsW ≤ 2 ^ shape.numRoundsX :=
        Nat.pow_le_pow_right (by decide) (by omega)
      rw [Nat.max_eq_left hpow, hlog]
  have hXK : shape.numRoundsX ≤ shape.numRoundsK := by
    have hpow : 2 ^ shape.numRoundsX ≤ 2 ^ shape.numRoundsK := by
      rw [← hX_eq, ← hK_eq]; exact ArrayLemmas.paddedCons_le_ipaKeySize shape
    exact (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp hpow
  have hWK : shape.numRoundsW ≤ shape.numRoundsK := by
    have hpow : 2 ^ shape.numRoundsW ≤ 2 ^ shape.numRoundsK := by
      rw [← hW_eq, ← hK_eq]; exact ArrayLemmas.paddedVarsHalf_le_ipaKeySize shape
    exact (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp hpow
  exact ⟨hK_eq, hXK, hWK, hX1, hW1, hY2, by omega⟩

lemma shape_numRoundsK_le_62 {F : Type} (shape : R1CSShape F)
    (hUS : shape.ipaKeySize * 64 < USize.size) :
    shape.numRoundsK ≤ 62 ∧ shape.numRoundsX * transcriptSqueezeMaxAttempts < UInt64.size := by
  have hK_eq := (shape_ipaKeySize_eq_pow2 shape).1
  have hXK := (shape_ipaKeySize_eq_pow2 shape).2.1
  have hUS_le : USize.size ≤ 2 ^ 64 := by
    rcases USize.size_eq with h32 | h64
    · rw [h32]; norm_num
    · rw [h64]; norm_num
  have hlt64 : 2 ^ shape.numRoundsK * 64 < 2 ^ 64 := by
    rw [← hK_eq]; exact lt_of_lt_of_le hUS hUS_le
  have hK58 : shape.numRoundsK < 58 := by
    by_contra hge
    have hpow : 2 ^ 58 ≤ 2 ^ shape.numRoundsK := Nat.pow_le_pow_right (by decide) (by omega)
    have hbig : 2 ^ 64 ≤ 2 ^ shape.numRoundsK * 64 := by
      calc 2 ^ 64 = 2 ^ 58 * 64 := by norm_num
        _ ≤ 2 ^ shape.numRoundsK * 64 := Nat.mul_le_mul_right 64 hpow
    exact not_lt_of_ge hbig hlt64
  refine ⟨by omega, ?_⟩
  have hsz : UInt64.size = 2 ^ 64 := rfl
  have ht : transcriptSqueezeMaxAttempts = 1024 := rfl
  rw [hsz, ht]
  have h58 : 58 * 1024 < 2 ^ 64 := by norm_num
  have hle : shape.numRoundsX * 1024 ≤ 58 * 1024 := Nat.mul_le_mul_right 1024 (by omega)
  exact lt_of_le_of_lt hle h58

/-- Parse one `romSampleFromBase` expand sequence from `forkSlots` (total: succeeds on both
accepted and fallback traces). -/
def parseExpandSlot {F : Type} (modLimbs : Limbs4) (ofCanonical : Limbs4 → F) (fallback : F)
    (nonZero : Bool) (ans : List Digest32) : Nat → List Nat → Option (F × List Nat)
  | 0, rest => some (fallback, rest)
  | _ + 1, [] => none
  | m + 1, j :: rest =>
      let d := ans.getD j default
      if digestAccepted modLimbs nonZero d then
        some (ofCanonical (bytesTo255BitLimbs4 d.toByteArray), rest)
      else
        parseExpandSlot modLimbs ofCanonical fallback nonZero ans m rest

/-- Parse one `ROTranscript.squeezeWith` (`1` ratchet + up to `1024` expand queries). -/
def parseSqueezeSlot {F : Type} (modLimbs : Limbs4) (ofCanonical : Limbs4 → F) (fallback : F)
    (nonZero : Bool) (ans : List Digest32) : List Nat → Option (Nat × F × List Nat)
  | [] => none
  | b_r :: rest => do
      let (x, tail) ← parseExpandSlot modLimbs ofCanonical fallback nonZero ans
        transcriptSqueezeMaxAttempts rest
      some (b_r, x, tail)

/-- Parse `n` sequential `romSampleFromBase` draws inside `romSampleArrayFromBase`. -/
def parseSqueezeArrayLoop {F : Type} (modLimbs : Limbs4) (ofCanonical : Limbs4 → F) (fallback : F)
    (ans : List Digest32) : Nat → List Nat → Option (Array F × List Nat)
  | 0, rest => some (#[], rest)
  | n + 1, rest => do
      let (xs, rest1) ← parseSqueezeArrayLoop modLimbs ofCanonical fallback ans n rest
      let (x, rest2) ← parseExpandSlot modLimbs ofCanonical fallback false ans
        transcriptSqueezeMaxAttempts rest1
      some (xs.push x, rest2)

/-- Parse one `ROTranscript.squeezeArrayWith` (`1` ratchet + `n` sequential expands). -/
def parseSqueezeArraySlot {F : Type} (modLimbs : Limbs4) (ofCanonical : Limbs4 → F) (fallback : F)
    (ans : List Digest32) (n : Nat) : List Nat → Option (Nat × Array F × List Nat)
  | [] => none
  | b_r :: rest => do
      let (xs, tail) ← parseSqueezeArrayLoop modLimbs ofCanonical fallback ans n rest
      some (b_r, xs, tail)

/-- Parse `n` consecutive `ROTranscript.squeezeWith` calls. -/
def parseSqueezeSeqSlot {F : Type} (modLimbs : Limbs4) (ofCanonical : Limbs4 → F) (fallback : F)
    (nonZero : Bool) (ans : List Digest32) : Nat → List Nat → Option (Array Nat × Array F × List Nat)
  | 0, rest => some (#[], #[], rest)
  | n + 1, rest => do
      let (bs, xs, rest1) ← parseSqueezeSeqSlot modLimbs ofCanonical fallback nonZero ans n rest
      let (b, x, rest2) ← parseSqueezeSlot modLimbs ofCanonical fallback nonZero ans rest1
      some (bs.push b, xs.push x, rest2)

lemma parseSqueezeArrayLoop_size {F : Type} (modLimbs : Limbs4) (ofCanonical : Limbs4 → F)
    (fallback : F) (ans : List Digest32) :
    ∀ (n : Nat) (s : List Nat) (xs : Array F) (rest : List Nat),
      parseSqueezeArrayLoop modLimbs ofCanonical fallback ans n s = some (xs, rest) →
      xs.size = n
  | 0, _, xs, _, h => by
      simp only [parseSqueezeArrayLoop, Option.some.injEq, Prod.mk.injEq] at h
      rw [← h.1]; rfl
  | n + 1, s, xs, rest, h => by
      dsimp only [parseSqueezeArrayLoop] at h
      cases h1 : parseSqueezeArrayLoop modLimbs ofCanonical fallback ans n s with
      | none => simp [h1] at h
      | some p1 =>
          rcases p1 with ⟨xs1, rest1⟩
          simp only [h1, bind, Option.bind_some] at h
          cases h2 : parseExpandSlot modLimbs ofCanonical fallback false ans
              transcriptSqueezeMaxAttempts rest1 with
          | none => simp [h2] at h
          | some p2 =>
              rcases p2 with ⟨x, rest2⟩
              simp only [h2, Option.bind_some, Option.some.injEq, Prod.mk.injEq] at h
              rw [← h.1, Array.size_push, parseSqueezeArrayLoop_size modLimbs ofCanonical fallback ans n s xs1 rest1 h1]

lemma parseSqueezeSeqSlot_size {F : Type} (modLimbs : Limbs4) (ofCanonical : Limbs4 → F)
    (fallback : F) (nonZero : Bool) (ans : List Digest32) :
    ∀ (n : Nat) (s : List Nat) (bs : Array Nat) (xs : Array F) (rest : List Nat),
      parseSqueezeSeqSlot modLimbs ofCanonical fallback nonZero ans n s = some (bs, xs, rest) →
      bs.size = n ∧ xs.size = n
  | 0, _, bs, xs, _, h => by
      simp only [parseSqueezeSeqSlot, Option.some.injEq, Prod.mk.injEq] at h
      rw [← h.1, ← h.2.1]; exact ⟨rfl, rfl⟩
  | n + 1, s, bs, xs, rest, h => by
      dsimp only [parseSqueezeSeqSlot] at h
      cases h1 : parseSqueezeSeqSlot modLimbs ofCanonical fallback nonZero ans n s with
      | none => simp [h1] at h
      | some p1 =>
          rcases p1 with ⟨bs1, xs1, rest1⟩
          simp only [h1, bind, Option.bind_some] at h
          cases h2 : parseSqueezeSlot modLimbs ofCanonical fallback nonZero ans rest1 with
          | none => simp [h2] at h
          | some p2 =>
              rcases p2 with ⟨b, x, rest2⟩
              simp only [h2, Option.bind_some, Option.some.injEq, Prod.mk.injEq] at h
              have ih := parseSqueezeSeqSlot_size modLimbs ofCanonical fallback nonZero ans n s bs1 xs1 rest1 h1
              rw [← h.1, ← h.2.1, Array.size_push, Array.size_push, ih.1, ih.2]
              exact ⟨rfl, rfl⟩

end SpartanAux

/-- Total number of ratchet queries issued by `romVerifySpartan` (`sX + sY + 2 * k + 6`). -/
def spartanNumRatchets {Scalar : Type} (shape : R1CSShape Scalar) : Nat :=
  shape.numRoundsX + shape.numRoundsY + 2 * shape.numRoundsK + 6

/-- Total number of squeezed field scalars in `romVerifySpartan` (definitionally matching `rSq`
in `spartanROMError`). -/
def spartanNumSqueezes {Scalar : Type} (shape : R1CSShape Scalar) : Nat :=
  shape.numRoundsX + shape.numRoundsX + 1 + shape.numRoundsY + 1 +
    shape.numRoundsK + 1 + (1 + shape.numRoundsK + 1)

/-- Upper bound on total `Sha256ROSpec` queries issued by `romVerifySpartan`
(`(rSq + 1) * (1 + transcriptSqueezeMaxAttempts)`). -/
def spartanVerifQueryBound {Scalar : Type} (shape : R1CSShape Scalar) : Nat :=
  (spartanNumSqueezes shape + 1) * (1 + transcriptSqueezeMaxAttempts)

/-- Group-erase curve points from a `RelaxedR1CSSNARK` (definitionally identical to
`eraseSpartanSNARK`). -/
def spartanEraseSNARK {Affine Scalar : Type} (p : RelaxedR1CSSNARK Affine Scalar) :
    RelaxedR1CSSNARK Unit Scalar where
  outerProof := p.outerProof; vA := p.vA; vB := p.vB; vC := p.vC; vE := p.vE
  innerProof := p.innerProof; vW := p.vW; batchProof := p.batchProof; wU := p.wU; eU := p.eU
  ipaProof := ⟨p.ipaProof.L.map (fun _ => ()), p.ipaProof.R.map (fun _ => ()), (),
    p.ipaProof.z1, p.ipaProof.z2⟩

/-- Verifier continuation for deterministic Spartan ROM extraction experiments. -/
def spartanVerifDet
    {F Comm Jac CK StdInst RelInst G : Type}
    [FieldModel F] [TranscriptField F] [AddCommGroup G]
    [C : LawfulCommitmentCurve F Comm Jac CK StdInst RelInst G]
    (trOps : ROTranscriptOps F Comm) (shape : R1CSShape F) (ck : CK)
    (inp : ROTranscript × RelInst × RelaxedR1CSSNARK Comm F) :
    OracleComp Sha256ROSpec
      (Option (RelInst × (F × Array F × RelaxedR1CSSNARK Unit F) × List ByteArray)) := do
  let (tr0, U, prf) := inp
  let (ver, forkQs) ← withForkLog (romVerifySpartan C.spartanOps trOps C.side C.deriveU? C.ckH
    C.commitChecked shape ck tr0 U prf)
  pure (if ver.isOk
    then some (U, (C.rnifsOps.instU U, C.rnifsOps.instX U, spartanEraseSNARK prf), forkQs)
    else none)

/-- Combined deterministic prover + Spartan verifier program `detProver >>= spartanVerifDet`. -/
def spartanProgDet
    {F Comm Jac CK StdInst RelInst G : Type}
    [FieldModel F] [TranscriptField F] [AddCommGroup G]
    [C : LawfulCommitmentCurve F Comm Jac CK StdInst RelInst G]
    (trOps : ROTranscriptOps F Comm) (shape : R1CSShape F) (ck : CK)
    (detProver : OracleComp Sha256ROSpec (ROTranscript × RelInst × RelaxedR1CSSNARK Comm F)) :
    OracleComp Sha256ROSpec
      (Option (RelInst × (F × Array F × RelaxedR1CSSNARK Unit F) × List ByteArray)) :=
  detProver >>= spartanVerifDet (C := C) trOps shape ck

/-- Full decoded Spartan ratchet slots and squeezed challenges from a group-erased `Stage4View`. -/
structure DecodedSpartanFull (F : Type) (sX sY k : Nat) where
  rootSlot : Nat
  tau : Array F
  rXSlots : Fin sX → Nat
  rX : Array F
  rInSlot : Nat
  rIn : F
  rYSlots : Fin sY → Nat
  rY : Array F
  betaSlot : Nat
  beta : F
  rUSlots : Fin k → Nat
  rU : Array F
  alphaSlot : Nat
  alpha : F
  wSlot : Nat
  w : F
  uSlots : Fin k → Nat
  us : Fin k → F
  cSlot : Nat
  c : F
  z1 : F
  z2 : F
  wU : F
  eU : F

/-- Project `DecodedSpartanFull` to the generic Stage-4 structure `DecodedStage4 F k`. -/
def DecodedSpartanFull.toStage4 {F : Type} {sX sY k : Nat}
    (d : DecodedSpartanFull F sX sY k) : DecodedStage4 F k where
  prefixSlots :=
    [d.rootSlot] ++
    (List.finRange sX).map d.rXSlots ++
    [d.rInSlot] ++
    (List.finRange sY).map d.rYSlots ++
    [d.betaSlot] ++
    (List.finRange k).map d.rUSlots
  hasAlpha := true
  alphaSlot := d.alphaSlot
  alpha := d.alpha
  wSlot := d.wSlot
  w := d.w
  uSlots := d.uSlots
  us := d.us
  cSlot := d.cSlot
  c := d.c
  rU := d.rU
  z1 := d.z1
  z2 := d.z2
  wU := d.wU
  eU := d.eU

/-- Decode all Stages 1–4 Spartan ratchet slots and challenges purely from a group-erased view. -/
def spartanDecodeFull {F : Type}
    (modLimbs : Limbs4) (ofCanonical : Limbs4 → F) (fallbackZero fallbackOne : F)
    (sX sY k : Nat)
    (v : Stage4View (F × Array F × RelaxedR1CSSNARK Unit F)) :
    Option (DecodedSpartanFull F sX sY k) := do
  let ((_, _, prf), slots, ans) := v
  let (rootSlot, tau, s1) ← SpartanAux.parseSqueezeArraySlot modLimbs ofCanonical fallbackZero ans sX slots
  let (rXBs, rX, s2) ← SpartanAux.parseSqueezeSeqSlot modLimbs ofCanonical fallbackZero false ans sX s1
  let (rInSlot, rIn, s3) ← SpartanAux.parseSqueezeSlot modLimbs ofCanonical fallbackZero false ans s2
  let (rYBs, rY, s4) ← SpartanAux.parseSqueezeSeqSlot modLimbs ofCanonical fallbackZero false ans sY s3
  let (betaSlot, beta, s5) ← SpartanAux.parseSqueezeSlot modLimbs ofCanonical fallbackZero false ans s4
  let (rUBs, rU, s6) ← SpartanAux.parseSqueezeSeqSlot modLimbs ofCanonical fallbackZero false ans k s5
  let (alphaSlot, alpha, s7) ← SpartanAux.parseSqueezeSlot modLimbs ofCanonical fallbackZero false ans s6
  let (wSlot, w, s8) ← SpartanAux.parseSqueezeSlot modLimbs ofCanonical fallbackOne true ans s7
  let (uBs, usArr, s9) ← SpartanAux.parseSqueezeSeqSlot modLimbs ofCanonical fallbackOne true ans k s8
  let (cSlot, c, _) ← SpartanAux.parseSqueezeSlot modLimbs ofCanonical fallbackZero false ans s9
  if h1 : rXBs.size = sX then
    if h2 : rYBs.size = sY then
      if h3 : rUBs.size = k then
        if h4 : uBs.size = k then
          if h5 : usArr.size = k then
            some {
              rootSlot, tau
              rXSlots := fun i => rXBs[i.val]'(h1.symm ▸ i.isLt)
              rX
              rInSlot, rIn
              rYSlots := fun i => rYBs[i.val]'(h2.symm ▸ i.isLt)
              rY
              betaSlot, beta
              rUSlots := fun i => rUBs[i.val]'(h3.symm ▸ i.isLt)
              rU
              alphaSlot, alpha
              wSlot, w
              uSlots := fun i => uBs[i.val]'(h4.symm ▸ i.isLt)
              us := fun i => usArr[i.val]'(h5.symm ▸ i.isLt)
              cSlot, c
              z1 := prf.ipaProof.z1
              z2 := prf.ipaProof.z2
              wU := prf.wU
              eU := prf.eU
            }
          else none
        else none
      else none
    else none
  else none

/-- Generic Stage-4 decoder for Spartan (`DecodedStage4 F shape.numRoundsK`). -/
def spartanDecodeStage4 {F : Type}
    (modLimbs : Limbs4) (ofCanonical : Limbs4 → F) (fallbackZero fallbackOne : F)
    (shape : R1CSShape F)
    (v : Stage4View (F × Array F × RelaxedR1CSSNARK Unit F)) :
    Option (DecodedStage4 F shape.numRoundsK) :=
  (spartanDecodeFull modLimbs ofCanonical fallbackZero fallbackOne
    shape.numRoundsX shape.numRoundsY shape.numRoundsK v).map (·.toStage4)

/-- Root ratchet slot (`"outer_tau"`) extractor for Spartan double-check rewinding. -/
def spartanRootSlotOf {F : Type}
    (modLimbs : Limbs4) (ofCanonical : Limbs4 → F) (fallbackZero fallbackOne : F)
    (shape : R1CSShape F)
    (v : Stage4View (F × Array F × RelaxedR1CSSNARK Unit F)) : Option Nat :=
  (spartanDecodeFull modLimbs ofCanonical fallbackZero fallbackOne
    shape.numRoundsX shape.numRoundsY shape.numRoundsK v).map (·.rootSlot)

/-- Pure computable check that `(wVec.extract 0 numAux, eVec.extract 0 numCons)` satisfies
`shape.SatRelaxedConstraints` against `(v.1.1, v.1.2.1)`. -/
def spartanIsSat {F : Type} [FieldModel F] (shape : R1CSShape F)
    (v : Stage4View (F × Array F × RelaxedR1CSSNARK Unit F))
    (wVec : Array F) (_rW : F) (eVec : Array F) (_rE : F) : Bool :=
  let u := v.1.1
  let X := v.1.2.1
  let W := wVec.extract 0 shape.numAux
  let E := eVec.extract 0 shape.numCons
  let z := R1CSShape.assembleRelaxed W u X
  shape.isWellFormed &&
  (W.size == shape.numAux) &&
  (E.size == shape.numCons) &&
  (X.size == shape.numPub) &&
  (List.finRange shape.numCons).all fun i =>
    (shape.r1cs.a.getD i.val #[]).eval z * (shape.r1cs.b.getD i.val #[]).eval z ==
      u * (shape.r1cs.c.getD i.val #[]).eval z + E.getD i.val 0

lemma spartanIsSat_eq_true_iff {F : Type} [FieldModel F] (shape : R1CSShape F)
    (v : Stage4View (F × Array F × RelaxedR1CSSNARK Unit F))
    (wVec : Array F) (rW : F) (eVec : Array F) (rE : F) :
    spartanIsSat shape v wVec rW eVec rE = true ↔
      shape.SatRelaxedConstraints (wVec.extract 0 shape.numAux) (eVec.extract 0 shape.numCons)
        v.1.1 v.1.2.1 := by
  dsimp only [spartanIsSat, R1CSShape.SatRelaxedConstraints, R1CSShape.RowSatRelaxed]
  simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true, List.mem_finRange, true_implies]
  constructor
  · rintro ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩
    exact ⟨h1, h2, h3, h4, fun i hi => h5 ⟨i, hi⟩⟩
  · rintro ⟨h1, h2, h3, h4, h5⟩
    exact ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, fun i => h5 i.val i.isLt⟩

/-- Group-blind black-box ROM rewinder for `RelaxedR1CSSNARK` (`Spartan + ZK-IPA`).
Calls `ROMSoundnessStage4.stage4DoubleCheck` under the `182 * 2^121` cutoff (where
`sha256BirthdayBound ≥ 1`) so expected calls hold unconditionally for all `Q : Nat`. -/
def spartanRewinder {F : Type} [FieldModel F]
    (modLimbs : Limbs4) (ofCanonical : Limbs4 → F) (fallbackZero fallbackOne : F)
    (nMod : Nat) (shape : R1CSShape F) (Q : Nat) :
    InternalROMRewinder Digest32
      (F × Array F × RelaxedR1CSSNARK Unit F)
      (RelaxedR1CSWitness F ⊕ (Option (Fin shape.ipaKeySize) ⊕ Unit → F)) :=
  if 182 * 2 ^ 121 ≤ Q + spartanVerifQueryBound shape then
    fun _ => pure none
  else
    fun v0 => do
      let out? ← stage4DoubleCheck
        (spartanDecodeStage4 modLimbs ofCanonical fallbackZero fallbackOne shape)
        (spartanRootSlotOf modLimbs ofCanonical fallbackZero fallbackOne shape)
        (spartanIsSat shape) (nMod - 1) v0
      match out? with
      | none => pure none
      | some (.dlr coeffs) =>
          pure (some (.inr (castIPABasisDlr (SpartanAux.shape_ipaKeySize_eq_pow2 shape).1.symm coeffs)))
      | some (.single _ _) => pure none
      | some (.splitWE wVec rW eVec rE) =>
          pure (some (.inl { W := wVec, E := eVec, rW := rW, rE := rE }))

/-! ### Section 2: Verifier Query & Reachable-Ratchet Bounds (Deliverable 2) -/

namespace SpartanAux

lemma isTotalQueryBound_romSampleArrayFromBase {F : Type} (modLimbs : Limbs4)
    (ofCanonical : Limbs4 → F) (fallback : F) (tag : String) (seed : Digest32) (initCtr : UInt64) :
    ∀ n : Nat, OracleComp.IsTotalQueryBound
      (romSampleArrayFromBase modLimbs ofCanonical fallback tag seed initCtr n)
      (n * transcriptSqueezeMaxAttempts)
  | 0 => by dsimp only [romSampleArrayFromBase]; trivial
  | n + 1 => by
      dsimp only [romSampleArrayFromBase]
      have hmul : (n + 1) * transcriptSqueezeMaxAttempts =
          n * transcriptSqueezeMaxAttempts + transcriptSqueezeMaxAttempts := Nat.succ_mul _ _
      rw [hmul]
      refine isTotalQueryBound_bind
        (isTotalQueryBound_romSampleArrayFromBase modLimbs ofCanonical fallback tag seed initCtr n)
        fun p => ?_
      rw [← Nat.add_zero transcriptSqueezeMaxAttempts]
      exact isTotalQueryBound_bind
        (isTotalQueryBound_romSampleFromBase modLimbs ofCanonical fallback false tag seed p.2
          transcriptSqueezeMaxAttempts)
        fun _ => trivial

lemma isTotalQueryBound_squeezeArrayWith {F : Type} (modLimbs : Limbs4)
    (ofCanonical : Limbs4 → F) (fallback : F) (tr : ROTranscript) (label : String) (n : Nat) :
    OracleComp.IsTotalQueryBound
      (ROTranscript.squeezeArrayWith modLimbs ofCanonical fallback tr label n)
      (1 + n * transcriptSqueezeMaxAttempts) := by
  dsimp only [ROTranscript.squeezeArrayWith, ROTranscript.ratchet]
  refine isTotalQueryBound_bind ?_ fun p => ?_
  · rw [isTotalQueryBound_query_bind_iff]; exact ⟨Nat.zero_lt_one, fun _ => trivial⟩
  · rw [← Nat.add_zero (n * transcriptSqueezeMaxAttempts)]
    exact isTotalQueryBound_bind
      (isTotalQueryBound_romSampleArrayFromBase modLimbs ofCanonical fallback
        transcriptExpandDomainTag p.1 0 n)
      fun _ => trivial

lemma isTotalQueryBound_romVerifySumcheckRounds {F Affine P : Type} [FieldModel F]
    {isOn : Affine → Bool} {trOps : ROTranscriptOps F Affine}
    (hOps : LawfulROTranscriptOps F Affine isOn trOps)
    (encodePoly : P → Array F) (evalPoly : P → F → F → F)
    (label : String) (polys : Array P) :
    ∀ (rem j : Nat), polys.size - j = rem →
    ∀ (claim : F) (rs : Array F) (tr : ROTranscript),
      OracleComp.IsTotalQueryBound
        (romVerifySumcheckRounds trOps encodePoly evalPoly label polys j claim rs tr)
        (rem * (1 + transcriptSqueezeMaxAttempts)) := by
  intro rem
  induction rem with
  | zero =>
      intro j hj claim rs tr
      rw [romVerifySumcheckRounds]
      simp only [show ¬ j < polys.size by omega, ↓reduceDIte]
      trivial
  | succ m ih =>
      intro j hj claim rs tr
      have hjlt : j < polys.size := by omega
      rw [romVerifySumcheckRounds]
      simp only [hjlt, ↓reduceDIte, hOps.squeeze_eq]
      have hmul : (m + 1) * (1 + transcriptSqueezeMaxAttempts) =
          (1 + transcriptSqueezeMaxAttempts) + m * (1 + transcriptSqueezeMaxAttempts) := by ring
      rw [hmul]
      exact isTotalQueryBound_bind
        (isTotalQueryBound_squeezeWith hOps.modLimbs hOps.ofCanonical hOps.fallbackZero false _ _)
        fun p => ih (j + 1) (by omega) _ _ p.2

lemma isTotalQueryBound_romReplayIPARounds {F Affine : Type} [FieldModel F]
    {isOn : Affine → Bool} {trOps : ROTranscriptOps F Affine}
    (hOps : LawfulROTranscriptOps F Affine isOn trOps)
    (side : String) (ls rs : Array Affine) :
    ∀ (rem j : Nat), ls.size - j = rem →
    ∀ (tr : ROTranscript) (us : Array F),
      OracleComp.IsTotalQueryBound
        (romReplayIPARounds trOps side ls rs j tr us)
        (rem * (1 + transcriptSqueezeMaxAttempts)) := by
  intro rem
  induction rem with
  | zero =>
      intro j hj tr us
      rw [romReplayIPARounds]
      simp only [show ¬ j < ls.size by omega, ↓reduceDIte]
      trivial
  | succ m ih =>
      intro j hj tr us
      have hjlt : j < ls.size := by omega
      rw [romReplayIPARounds]
      simp only [hjlt, ↓reduceDIte]
      by_cases hrj : j < rs.size
      · simp only [hrj, ↓reduceDIte, hOps.squeezeNonZero_eq]
        have hmul : (m + 1) * (1 + transcriptSqueezeMaxAttempts) =
            (1 + transcriptSqueezeMaxAttempts) + m * (1 + transcriptSqueezeMaxAttempts) := by ring
        rw [hmul]
        refine isTotalQueryBound_bind
          (isTotalQueryBound_squeezeWith hOps.modLimbs hOps.ofCanonical hOps.fallbackOne true _ _)
          fun p => ?_
        split_ifs
        · trivial
        · exact ih (j + 1) (by omega) p.2 _
      · simp only [hrj, ↓reduceDIte]; trivial

lemma isTotalQueryBound_romVerifyIPA {F Affine Jacobian : Type} [FieldModel F]
    {isOn : Affine → Bool} {trOps : ROTranscriptOps F Affine}
    (hOps : LawfulROTranscriptOps F Affine isOn trOps)
    (ops : IPACurveOps Affine Jacobian F) (side : String) (deriveU? : Option Affine)
    (gensCount : Nat) (ckH : Affine) (commitChecked : Array F → Except String Jacobian)
    (tr : ROTranscript) (comm : Affine) (rPoint : Array F) (vEval : F)
    (proof : IPAProof Affine F) :
    OracleComp.IsTotalQueryBound
      (romVerifyIPA ops trOps side deriveU? gensCount ckH commitChecked tr comm rPoint vEval proof)
      ((rPoint.size + 2) * (1 + transcriptSqueezeMaxAttempts)) := by
  dsimp only [romVerifyIPA]
  cases deriveU? with
  | none => trivial
  | some U =>
      dsimp only
      split_ifs with hbad
      · trivial
      · simp only [Bool.or_eq_true, bne_iff_ne, ne_eq, not_or, not_not] at hbad
        have hLsz : proof.L.size = rPoint.size := by tauto
        have hsplit : (rPoint.size + 2) * (1 + transcriptSqueezeMaxAttempts) =
            (1 + transcriptSqueezeMaxAttempts) +
              (rPoint.size * (1 + transcriptSqueezeMaxAttempts) +
                (1 + transcriptSqueezeMaxAttempts)) := by ring
        rw [hsplit, hOps.squeezeNonZero_eq]
        refine isTotalQueryBound_bind
          (isTotalQueryBound_squeezeWith hOps.modLimbs hOps.ofCanonical hOps.fallbackOne true _ _)
          fun pW => ?_
        split_ifs
        · trivial
        · refine isTotalQueryBound_bind
            (isTotalQueryBound_romReplayIPARounds hOps side proof.L proof.R rPoint.size 0
              (by rw [hLsz, Nat.sub_zero]) pW.2 _)
            fun res => ?_
          cases res with
          | error _ => trivial
          | ok pU =>
              dsimp only
              rw [hOps.squeeze_eq, ← Nat.add_zero (1 + transcriptSqueezeMaxAttempts)]
              refine isTotalQueryBound_bind
                (isTotalQueryBound_squeezeWith hOps.modLimbs hOps.ofCanonical hOps.fallbackZero false _ _)
                fun _ => ?_
              cases commitChecked _ with
              | error _ => trivial
              | ok _ => dsimp only; split_ifs <;> trivial

lemma isTotalQueryBound_mono {ι α : Type} {roSpec : OracleSpec ι}
    {oa : OracleComp roSpec α} {m n : Nat} (hmn : m ≤ n)
    (h : OracleComp.IsTotalQueryBound oa m) : OracleComp.IsTotalQueryBound oa n := by
  induction oa using OracleComp.inductionOn generalizing m n with
  | pure x => trivial
  | query_bind q k ih =>
      rw [isTotalQueryBound_query_bind_iff] at h ⊢
      exact ⟨by omega, fun v => ih v (by omega) (h.2 v)⟩

lemma romVerifySumcheckRounds_rs_size {F Affine P : Type}
    (trOps : ROTranscriptOps F Affine) (encodePoly : P → Array F) (evalPoly : P → F → F → F)
    (label : String) (polys : Array P) :
    ∀ (rem j : Nat), polys.size - j = rem →
    ∀ (claim : F) (rs : Array F) (tr : ROTranscript) (x : Array F × F × ROTranscript),
      x ∈ support (romVerifySumcheckRounds trOps encodePoly evalPoly label polys j claim rs tr) →
      x.1.size = rs.size + rem := by
  intro rem
  induction rem with
  | zero =>
      intro j hj claim rs tr x hx
      rw [romVerifySumcheckRounds] at hx
      simp only [show ¬ j < polys.size by omega, ↓reduceDIte, support_pure, Set.mem_singleton_iff] at hx
      simp [hx]
  | succ m ih =>
      intro j hj claim rs tr x hx
      have hjlt : j < polys.size := by omega
      rw [romVerifySumcheckRounds] at hx
      simp only [hjlt, ↓reduceDIte, mem_support_bind_iff] at hx
      rcases hx with ⟨p, _, hx'⟩
      have hrec := ih (j + 1) (by omega) _ (rs.push p.1) p.2 x hx'
      rw [Array.size_push] at hrec; omega

lemma isTotalQueryBound_bind_support {ι α β : Type} {roSpec : OracleSpec ι}
    {oa : OracleComp roSpec α} {k : α → OracleComp roSpec β} {n1 n2 : Nat}
    (h1 : OracleComp.IsTotalQueryBound oa n1)
    (h2 : ∀ x ∈ support oa, OracleComp.IsTotalQueryBound (k x) n2) :
    OracleComp.IsTotalQueryBound (oa >>= k) (n1 + n2) := by
  induction oa using OracleComp.inductionOn generalizing n1 with
  | pure x =>
      simp only [pure_bind]
      exact isTotalQueryBound_mono (Nat.le_add_left n2 n1) (h2 x (by simp))
  | query_bind q cont ih =>
      rw [isTotalQueryBound_query_bind_iff] at h1
      rw [bind_assoc, isTotalQueryBound_query_bind_iff]
      refine ⟨by omega, fun v => ?_⟩
      have hsub : n1 + n2 - 1 = (n1 - 1) + n2 := by omega
      rw [hsub]
      exact ih v (h1.2 v) fun x hx =>
        h2 x (by rw [mem_support_bind_iff]; exact ⟨v, by simp, hx⟩)

end SpartanAux

/-- Exact total `Sha256ROSpec` query bound for `romVerifySpartan`:
`≤ spartanVerifQueryBound shape = (spartanNumSqueezes shape + 1) * (1 + transcriptSqueezeMaxAttempts)`. -/
theorem isTotalQueryBound_romVerifySpartan
    {F Comm Jac CK Inst : Type} [FieldModel F]
    {isOn : Comm → Bool} {trOps : ROTranscriptOps F Comm}
    (hOps : LawfulROTranscriptOps F Comm isOn trOps)
    (ops : SpartanOps Comm Jac F CK Inst) (side : String) (deriveU? : Option Comm)
    (ckH : CK → Comm) (commitChecked : CK → Array F → Except String Jac)
    (shape : R1CSShape F) (ck : CK) (tr : ROTranscript) (U : Inst)
    (proof : RelaxedR1CSSNARK Comm F) :
    OracleComp.IsTotalQueryBound
      (romVerifySpartan ops trOps side deriveU? ckH commitChecked shape ck tr U proof)
      (spartanVerifQueryBound shape) := by
  dsimp only [romVerifySpartan]
  cases SpartanCore.checkVerifyInputs ops side shape ck U with
  | error _ => trivial
  | ok _ =>
      dsimp only
      split_ifs with hmis
      · trivial
      · simp only [Bool.or_eq_true, bne_iff_ne, ne_eq, not_or, not_not] at hmis
        rcases hmis with ⟨⟨hXsz, hYsz⟩, hKsz⟩
        set sX := shape.numRoundsX
        set sY := shape.numRoundsY
        set k := shape.numRoundsK
        set B1 := 1 + transcriptSqueezeMaxAttempts
        have hTot :
            (1 + sX * transcriptSqueezeMaxAttempts) +
              (sX * B1 + (B1 + (sY * B1 + (B1 + (k * B1 + (B1 + (k + 2) * B1)))))) ≤
              spartanVerifQueryBound shape := by
          dsimp only [spartanVerifQueryBound, spartanNumSqueezes, B1]
          change 1 + sX * transcriptSqueezeMaxAttempts +
            (sX * (1 + transcriptSqueezeMaxAttempts) +
              (1 + transcriptSqueezeMaxAttempts +
                (sY * (1 + transcriptSqueezeMaxAttempts) +
                  (1 + transcriptSqueezeMaxAttempts +
                    (k * (1 + transcriptSqueezeMaxAttempts) +
                      (1 + transcriptSqueezeMaxAttempts + (k + 2) * (1 + transcriptSqueezeMaxAttempts))))))) ≤
            (sX + sX + 1 + sY + 1 + k + 1 + (1 + k + 1) + 1) * (1 + transcriptSqueezeMaxAttempts)
          have hmul : sX * transcriptSqueezeMaxAttempts ≤ sX * (1 + transcriptSqueezeMaxAttempts) :=
            Nat.mul_le_mul_left sX (Nat.le_add_left _ _)
          have h1 : 1 ≤ 1 + transcriptSqueezeMaxAttempts := Nat.le_add_right _ _
          nlinarith
        refine SpartanAux.isTotalQueryBound_mono hTot ?_
        rw [hOps.squeezeArray_eq]
        refine isTotalQueryBound_bind
          (SpartanAux.isTotalQueryBound_squeezeArrayWith hOps.modLimbs hOps.ofCanonical
            hOps.fallbackZero _ _ sX) fun pTau => ?_
        refine isTotalQueryBound_bind
          (SpartanAux.isTotalQueryBound_romVerifySumcheckRounds hOps _ _ "outer" proof.outerProof.polys
            sX 0 (by rw [hXsz, Nat.sub_zero]) 0 _ pTau.2) fun pOut => ?_
        split_ifs
        · trivial
        · rw [hOps.squeeze_eq]
          refine isTotalQueryBound_bind
            (isTotalQueryBound_squeezeWith hOps.modLimbs hOps.ofCanonical hOps.fallbackZero false _ _)
            fun pIn => ?_
          refine isTotalQueryBound_bind
            (SpartanAux.isTotalQueryBound_romVerifySumcheckRounds hOps _ _ "inner" proof.innerProof.polys
              sY 0 (by rw [hYsz, Nat.sub_zero]) _ _ pIn.2) fun pY => ?_
          by_cases hry : 0 < pY.1.size
          · simp only [hry, ↓reduceDIte]
            split_ifs
            · trivial
            · refine isTotalQueryBound_bind
                (isTotalQueryBound_squeezeWith hOps.modLimbs hOps.ofCanonical hOps.fallbackZero false _ _)
                fun pBeta => ?_
              refine SpartanAux.isTotalQueryBound_bind_support
                (SpartanAux.isTotalQueryBound_romVerifySumcheckRounds hOps _ _ "batch" proof.batchProof.polys
                  k 0 (by rw [hKsz, Nat.sub_zero]) _ _ pBeta.2) fun pU hpU => ?_
              have hrUsz : pU.1.size = k := by
                have h := SpartanAux.romVerifySumcheckRounds_rs_size trOps _ _ "batch" proof.batchProof.polys
                  k 0 (by rw [hKsz, Nat.sub_zero]) _ (Array.emptyWithCapacity k) pBeta.2 pU hpU
                simpa using h
              split_ifs
              · trivial
              · refine isTotalQueryBound_bind
                  (isTotalQueryBound_squeezeWith hOps.modLimbs hOps.ofCanonical hOps.fallbackZero false _ _)
                  fun pAlpha => ?_
                simpa [hrUsz] using SpartanAux.isTotalQueryBound_romVerifyIPA hOps ops.ipaOps side deriveU?
                  (ops.ckGensSize ck) (ckH ck) (commitChecked ck) pAlpha.2 _ pU.1 _ proof.ipaProof
          · simp only [hry, ↓reduceDIte]; trivial

lemma isTotalQueryBound_spartanVerifDet
    {F Comm Jac CK StdInst RelInst G : Type}
    [FieldModel F] [TranscriptField F] [AddCommGroup G]
    [C : LawfulCommitmentCurve F Comm Jac CK StdInst RelInst G]
    {trOps : ROTranscriptOps F Comm}
    (hOps : LawfulROTranscriptOps F Comm C.ipaOps.affineIsOnCurve trOps)
    (shape : R1CSShape F) (ck : CK)
    (inp : ROTranscript × RelInst × RelaxedR1CSSNARK Comm F) :
    OracleComp.IsTotalQueryBound (spartanVerifDet (C := C) trOps shape ck inp) (spartanVerifQueryBound shape) := by
  rcases inp with ⟨tr0, U, prf⟩
  dsimp only [spartanVerifDet]
  rw [← Nat.add_zero (spartanVerifQueryBound shape)]
  refine isTotalQueryBound_bind (isTotalQueryBound_withForkLog _ _ ?_) fun _ => trivial
  exact isTotalQueryBound_romVerifySpartan hOps C.spartanOps C.side C.deriveU? C.ckH
    C.commitChecked shape ck tr0 U prf

/-! ### Section 2B: `IsReachableVerifierBound` for `romVerifySpartan` -/

namespace SpartanAux

lemma isReachableVerifierBound_bind_support (firstLabels : List String) {α β : Type}
    (oa : OracleComp Sha256ROSpec α) (k : α → OracleComp Sha256ROSpec β) :
    ∀ (r1 r2 : Nat) (S : Finset Digest32),
      IsReachableVerifierBound firstLabels oa r1 S →
      (∀ (x : α), x ∈ support oa → ∀ (S' : Finset Digest32), S ⊆ S' →
        IsReachableVerifierBound firstLabels (k x) r2 S') →
      IsReachableVerifierBound firstLabels (oa >>= k) (r1 + r2) S := by
  induction oa using OracleComp.inductionOn with
  | pure x =>
      intro r1 r2 S _ hk
      simp only [pure_bind]
      exact isReachableVerifierBound_mono firstLabels (k x) (Nat.le_add_left r2 r1) subset_rfl
        (hk x (by simp) S subset_rfl)
  | query_bind q k0 ih =>
      intro r1 r2 S h1 hk
      rw [bind_assoc, isReachableVerifierBound_query_bind]
      rw [isReachableVerifierBound_query_bind] at h1
      rcases h1 with ⟨s, ctr, hex, hs, hk0⟩ | ⟨hne, hpos, hreach, hk0⟩
      · exact Or.inl ⟨s, ctr, hex, hs, fun d => ih d r1 r2 S (hk0 d)
          (fun x hx S' hS' => hk x (by rw [mem_support_bind_iff]; exact ⟨d, by simp, hx⟩) S' hS')⟩
      · refine Or.inr ⟨hne, by omega, hreach, fun d => ?_⟩
        have hsub : r1 + r2 - 1 = (r1 - 1) + r2 := by omega
        rw [hsub]
        exact ih d (r1 - 1) r2 (insert d S) (hk0 d)
          (fun x hx S' hS' => hk x (by rw [mem_support_bind_iff]; exact ⟨d, by simp, hx⟩) S'
            ((Finset.subset_insert d S).trans hS'))

lemma isReachableVerifierBound_withForkLog (firstLabels : List String) {α : Type}
    (oa : OracleComp Sha256ROSpec α) :
    ∀ (r : Nat) (S : Finset Digest32),
      IsReachableVerifierBound firstLabels oa r S →
      IsReachableVerifierBound firstLabels (withForkLog oa) r S := by
  induction oa using OracleComp.inductionOn with
  | pure x => intro r S _; rw [withForkLog_pure]; exact isReachableVerifierBound_pure ..
  | query_bind q k ih =>
      intro r S h
      rw [withForkLog_query_bind, isReachableVerifierBound_query_bind]
      rw [isReachableVerifierBound_query_bind] at h
      rcases h with ⟨s, ctr, hex, hs, hk⟩ | ⟨hne, hpos, hreach, hk⟩
      · refine Or.inl ⟨s, ctr, hex, hs, fun d => ?_⟩
        have h0 : r = r + 0 := (Nat.add_zero r).symm
        rw [h0]
        exact isReachableVerifierBound_bind firstLabels _ _ r 0 S (ih d r S (hk d))
          fun _ _ _ => isReachableVerifierBound_pure ..
      · refine Or.inr ⟨hne, hpos, hreach, fun d => ?_⟩
        have h0 : r - 1 = (r - 1) + 0 := (Nat.add_zero _).symm
        rw [h0]
        exact isReachableVerifierBound_bind firstLabels _ _ (r - 1) 0 (insert d S)
          (ih d (r - 1) (insert d S) (hk d))
          fun _ _ _ => isReachableVerifierBound_pure ..

lemma isReachableVerifierBound_romSampleFromBase (firstLabels : List String)
    {F : Type} (modLimbs : Limbs4) (ofCanonical : Limbs4 → F) (fallback : F)
    (nonZero : Bool) (seed : Digest32) (S : Finset Digest32) (hs : seed ∈ S) :
    ∀ (m : Nat) (ctr : UInt64),
      IsReachableVerifierBound firstLabels
        (romSampleFromBase modLimbs ofCanonical fallback nonZero transcriptExpandDomainTag seed ctr m) 0 S
  | 0, _ => isReachableVerifierBound_pure ..
  | m + 1, ctr => by
      dsimp only [romSampleFromBase]
      rw [isReachableVerifierBound_query_bind]
      refine Or.inl ⟨seed, ctr, expandSeedOf_encodeExpandQueryBytes seed ctr, hs, fun d => ?_⟩
      split_ifs
      · exact isReachableVerifierBound_pure ..
      · exact isReachableVerifierBound_romSampleFromBase firstLabels modLimbs ofCanonical fallback
          nonZero seed S hs m (ctr + 1)

lemma isReachableVerifierBound_romSampleArrayFromBase (firstLabels : List String)
    {F : Type} (modLimbs : Limbs4) (ofCanonical : Limbs4 → F) (fallback : F)
    (seed : Digest32) (initCtr : UInt64) (S : Finset Digest32) (hs : seed ∈ S) :
    ∀ n : Nat,
      IsReachableVerifierBound firstLabels
        (romSampleArrayFromBase modLimbs ofCanonical fallback transcriptExpandDomainTag seed initCtr n) 0 S
  | 0 => isReachableVerifierBound_pure ..
  | n + 1 => by
      dsimp only [romSampleArrayFromBase]
      have h0 : (0 : Nat) = 0 + 0 := rfl
      rw [h0]
      refine isReachableVerifierBound_bind firstLabels _ _ 0 0 S
        (isReachableVerifierBound_romSampleArrayFromBase firstLabels modLimbs ofCanonical fallback
          seed initCtr S hs n)
        fun p S' hS' => ?_
      rw [h0]
      exact isReachableVerifierBound_bind firstLabels _ _ 0 0 S'
        (isReachableVerifierBound_romSampleFromBase firstLabels modLimbs ofCanonical fallback false
          seed S' (hS' hs) transcriptSqueezeMaxAttempts p.2)
        fun _ _ _ => isReachableVerifierBound_pure ..

lemma isReachableVerifierBound_squeezeWith_of_seed (firstLabels : List String)
    {F : Type} (modLimbs : Limbs4) (ofCanonical : Limbs4 → F) (fallback : F)
    (nonZero : Bool) (tr : ROTranscript) (label : String)
    (S : Finset Digest32) (seed0 : Digest32) (hs0 : seed0 ∈ S)
    (hpref : ∃ rest : ByteArray, tr.buf = transcriptRatchetDomainTag.toUTF8 ++ seed0.toByteArray ++ rest) :
    IsReachableVerifierBound firstLabels
      (ROTranscript.squeezeWith modLimbs ofCanonical fallback nonZero tr label) 1 S := by
  rcases hpref with ⟨rest, hbuf⟩
  dsimp only [ROTranscript.squeezeWith, ROTranscript.ratchet]
  rw [bind_assoc]
  simp only [pure_bind]
  rw [isReachableVerifierBound_query_bind]
  have hrat : ratchetSeedOf (tr.buf ++ encodeFramedHeaderBytes transcriptTagRatchet label) = some seed0 := by
    rw [hbuf]; exact ratchetSeedOf_append_ratchet seed0 rest label
  have hnot_exp : !isExpandQuery (tr.buf ++ encodeFramedHeaderBytes transcriptTagRatchet label) = true := by
    unfold ratchetSeedOf at hrat
    dsimp only at hrat
    split_ifs at hrat with hc
    simp only [Bool.and_eq_true] at hc; exact hc.1.1
  refine Or.inr ⟨hnot_exp, Nat.zero_lt_one, Or.inr ⟨seed0, hrat, hs0⟩, fun d => ?_⟩
  have h0 : 1 - 1 = 0 + 0 := rfl
  rw [h0]
  exact isReachableVerifierBound_bind firstLabels _ _ 0 0 (insert d S)
    (isReachableVerifierBound_romSampleFromBase firstLabels modLimbs ofCanonical fallback nonZero
      d (insert d S) (Finset.mem_insert_self d S) transcriptSqueezeMaxAttempts 0)
    fun _ _ _ => isReachableVerifierBound_pure ..

lemma isReachableVerifierBound_squeezeArrayWith_first
    {F : Type} (modLimbs : Limbs4) (ofCanonical : Limbs4 → F) (fallback : F)
    (tr : ROTranscript) (label : String) (n : Nat) (S : Finset Digest32)
    (htr : 68 < tr.buf.size) :
    IsReachableVerifierBound [label]
      (ROTranscript.squeezeArrayWith modLimbs ofCanonical fallback tr label n) 1 S := by
  dsimp only [ROTranscript.squeezeArrayWith, ROTranscript.ratchet]
  rw [bind_assoc]
  simp only [pure_bind]
  rw [isReachableVerifierBound_query_bind]
  have hq_sz : 68 < (tr.buf ++ encodeFramedHeaderBytes transcriptTagRatchet label).size := by
    rw [ByteArray.size_append]; omega
  have hnot_exp : isExpandQuery (tr.buf ++ encodeFramedHeaderBytes transcriptTagRatchet label) = false :=
    isExpandQuery_false_of_size_lt hq_sz
  have hfirst : isFirstRatchetQuery [label] (tr.buf ++ encodeFramedHeaderBytes transcriptTagRatchet label) = true :=
    isFirstRatchetQuery_of_mem (by simp) hnot_exp
  refine Or.inr ⟨by simp [hnot_exp], Nat.zero_lt_one, Or.inl hfirst, fun d => ?_⟩
  have h0 : 1 - 1 = 0 + 0 := rfl
  rw [h0]
  exact isReachableVerifierBound_bind [label] _ _ 0 0 (insert d S)
    (isReachableVerifierBound_romSampleArrayFromBase [label] modLimbs ofCanonical fallback
      d 0 (insert d S) (Finset.mem_insert_self d S) n)
    fun _ _ _ => isReachableVerifierBound_pure ..

/-- A `ROTranscript` has a ratcheted seed belonging to `S` if its buffer begins with
`transcriptRatchetDomainTag || s` for some `s ∈ S`. -/
def TrHasSeedIn (S : Finset Digest32) (tr : ROTranscript) : Prop :=
  ∃ s ∈ S, ∃ rest : ByteArray, tr.buf = transcriptRatchetDomainTag.toUTF8 ++ s.toByteArray ++ rest

lemma trHasSeedIn_mono {S1 S2 : Finset Digest32} (h : S1 ⊆ S2) {tr : ROTranscript}
    (ht : TrHasSeedIn S1 tr) : TrHasSeedIn S2 tr := by
  rcases ht with ⟨s, hs, rest, hbuf⟩
  exact ⟨s, h hs, rest, hbuf⟩

lemma trHasSeedIn_append {S : Finset Digest32} {tr : ROTranscript} (ht : TrHasSeedIn S tr)
    (extra : ByteArray) : TrHasSeedIn S ⟨tr.buf ++ extra⟩ := by
  rcases ht with ⟨s, hs, rest, hbuf⟩
  exact ⟨s, hs, rest ++ extra, by rw [hbuf, ByteArray.append_assoc]⟩

lemma trHasSeedIn_absorbPoint {F Affine : Type} [FieldModel F] {isOn : Affine → Bool}
    {trOps : ROTranscriptOps F Affine} (hOps : LawfulROTranscriptOps F Affine isOn trOps)
    {S : Finset Digest32} {tr : ROTranscript} (ht : TrHasSeedIn S tr)
    (label : String) (pt : Affine) : TrHasSeedIn S (trOps.absorbPoint tr label pt) := by
  rcases ht with ⟨s, hs, rest, hbuf⟩
  exact ⟨s, hs, rest ++ hOps.pointEnc label pt, by rw [hOps.absorbPoint_eq, hbuf, ByteArray.append_assoc]⟩

lemma trHasSeedIn_absorbScalar {F Affine : Type} [FieldModel F] {isOn : Affine → Bool}
    {trOps : ROTranscriptOps F Affine} (hOps : LawfulROTranscriptOps F Affine isOn trOps)
    {S : Finset Digest32} {tr : ROTranscript} (ht : TrHasSeedIn S tr)
    (label : String) (x : F) : TrHasSeedIn S (trOps.absorbScalar tr label x) := by
  rcases ht with ⟨s, hs, rest, hbuf⟩
  exact ⟨s, hs, rest ++ hOps.scalarEnc label x, by rw [hOps.absorbScalar_eq, hbuf, ByteArray.append_assoc]⟩

lemma trHasSeedIn_absorbScalarArray {F Affine : Type} [FieldModel F] {isOn : Affine → Bool}
    {trOps : ROTranscriptOps F Affine} (hOps : LawfulROTranscriptOps F Affine isOn trOps)
    {S : Finset Digest32} {tr : ROTranscript} (ht : TrHasSeedIn S tr)
    (label : String) (xs : Array F) : TrHasSeedIn S (trOps.absorbScalarArray tr label xs) := by
  rcases ht with ⟨s, hs, rest, hbuf⟩
  exact ⟨s, hs, rest ++ hOps.arrayEnc label xs, by rw [hOps.absorbScalarArray_eq, hbuf, ByteArray.append_assoc]⟩

lemma isReachableVerifierBound_squeezeWith_cont (firstLabels : List String)
    {F β : Type} (modLimbs : Limbs4) (ofCanonical : Limbs4 → F) (fallback : F)
    (nonZero : Bool) (tr : ROTranscript) (label : String)
    (k : F × ROTranscript → OracleComp Sha256ROSpec β) (r : Nat) (S : Finset Digest32)
    (htr : TrHasSeedIn S tr)
    (hk : ∀ (x : F) (d : Digest32),
      IsReachableVerifierBound firstLabels
        (k (x, ⟨transcriptRatchetDomainTag.toUTF8 ++ d.toByteArray⟩)) r (insert d S)) :
    IsReachableVerifierBound firstLabels
      (ROTranscript.squeezeWith modLimbs ofCanonical fallback nonZero tr label >>= k) (1 + r) S := by
  rcases htr with ⟨seed0, hs0, rest, hbuf⟩
  dsimp only [ROTranscript.squeezeWith, ROTranscript.ratchet]
  simp only [bind_assoc, pure_bind]
  rw [isReachableVerifierBound_query_bind]
  have hrat : ratchetSeedOf (tr.buf ++ encodeFramedHeaderBytes transcriptTagRatchet label) = some seed0 := by
    rw [hbuf]; exact ratchetSeedOf_append_ratchet seed0 rest label
  have hnot_exp : !isExpandQuery (tr.buf ++ encodeFramedHeaderBytes transcriptTagRatchet label) = true := by
    unfold ratchetSeedOf at hrat; dsimp only at hrat
    split_ifs at hrat with hc
    simp only [Bool.and_eq_true] at hc; exact hc.1.1
  refine Or.inr ⟨hnot_exp, by omega, Or.inr ⟨seed0, hrat, hs0⟩, fun d => ?_⟩
  have hsub : 1 + r - 1 = 0 + r := by omega
  rw [hsub]
  exact isReachableVerifierBound_bind firstLabels _ _ 0 r (insert d S)
    (isReachableVerifierBound_romSampleFromBase firstLabels modLimbs ofCanonical fallback nonZero
      d (insert d S) (Finset.mem_insert_self d S) transcriptSqueezeMaxAttempts 0)
    fun p S' hS' =>
      isReachableVerifierBound_mono firstLabels _ le_rfl hS' (hk p.1 d)

lemma isReachableVerifierBound_romVerifySumcheckRounds_cont (firstLabels : List String)
    {F Affine P β : Type} [FieldModel F]
    {isOn : Affine → Bool} {trOps : ROTranscriptOps F Affine}
    (hOps : LawfulROTranscriptOps F Affine isOn trOps)
    (encodePoly : P → Array F) (evalPoly : P → F → F → F)
    (label : String) (polys : Array P)
    (k : Array F × F × ROTranscript → OracleComp Sha256ROSpec β) (rTail : Nat) :
    ∀ (rem j : Nat), polys.size - j = rem →
    ∀ (claim : F) (rs : Array F) (tr : ROTranscript) (S : Finset Digest32),
      TrHasSeedIn S tr →
      (∀ (x : Array F × F × ROTranscript) (S' : Finset Digest32),
        x.1.size = rs.size + rem → S ⊆ S' → TrHasSeedIn S' x.2.2 →
        IsReachableVerifierBound firstLabels (k x) rTail S') →
      IsReachableVerifierBound firstLabels
        (romVerifySumcheckRounds trOps encodePoly evalPoly label polys j claim rs tr >>= k)
        (rem + rTail) S := by
  intro rem
  induction rem with
  | zero =>
      intro j hj claim rs tr S htr hk
      rw [romVerifySumcheckRounds]
      simp only [show ¬ j < polys.size by omega, ↓reduceDIte, pure_bind, Nat.zero_add]
      exact hk (rs, claim, tr) S (by simp) subset_rfl htr
  | succ m ih =>
      intro j hj claim rs tr S htr hk
      have hjlt : j < polys.size := by omega
      rw [romVerifySumcheckRounds]
      simp only [hjlt, ↓reduceDIte, bind_assoc, hOps.squeeze_eq]
      have hadd : m + 1 + rTail = 1 + (m + rTail) := by omega
      rw [hadd]
      have htr1 : TrHasSeedIn S (trOps.absorbScalarArray tr (Sumcheck.roundLabel label j) (encodePoly polys[j])) := by
        rcases htr with ⟨s, hs, rest, hbuf⟩
        exact ⟨s, hs, rest ++ hOps.arrayEnc _ _, by rw [hOps.absorbScalarArray_eq, hbuf, ByteArray.append_assoc]⟩
      refine isReachableVerifierBound_squeezeWith_cont firstLabels hOps.modLimbs hOps.ofCanonical
        hOps.fallbackZero false _ _ _ (m + rTail) S htr1 fun rj d => ?_
      have htr2 : TrHasSeedIn (insert d S) ⟨transcriptRatchetDomainTag.toUTF8 ++ d.toByteArray⟩ :=
        ⟨d, Finset.mem_insert_self d S, ByteArray.empty, by simp⟩
      exact ih (j + 1) (by omega) _ (rs.push rj) _ (insert d S) htr2 fun x S' hsz hS' htr' =>
        hk x S' (by rw [Array.size_push] at hsz; omega) ((Finset.subset_insert d S).trans hS') htr'

lemma isReachableVerifierBound_romReplayIPARounds_cont (firstLabels : List String)
    {F Affine β : Type} [FieldModel F]
    {isOn : Affine → Bool} {trOps : ROTranscriptOps F Affine}
    (hOps : LawfulROTranscriptOps F Affine isOn trOps)
    (side : String) (ls rs : Array Affine)
    (k : Except String (Array F × ROTranscript) → OracleComp Sha256ROSpec β) (rTail : Nat) :
    ∀ (rem j : Nat), ls.size - j = rem →
    ∀ (tr : ROTranscript) (us : Array F) (S : Finset Digest32),
      TrHasSeedIn S tr →
      (∀ (err : String) (S' : Finset Digest32), S ⊆ S' →
        IsReachableVerifierBound firstLabels (k (.error err)) rTail S') →
      (∀ (p : Array F × ROTranscript) (S' : Finset Digest32),
        S ⊆ S' → TrHasSeedIn S' p.2 →
        IsReachableVerifierBound firstLabels (k (.ok p)) rTail S') →
      IsReachableVerifierBound firstLabels
        (romReplayIPARounds trOps side ls rs j tr us >>= k) (rem + rTail) S := by
  intro rem
  induction rem with
  | zero =>
      intro j hj tr us S htr _ hok
      rw [romReplayIPARounds]
      simp only [show ¬ j < ls.size by omega, ↓reduceDIte, pure_bind, Nat.zero_add]
      exact hok (us, tr) S subset_rfl htr
  | succ m ih =>
      intro j hj tr us S htr herr hok
      have hjlt : j < ls.size := by omega
      rw [romReplayIPARounds]
      simp only [hjlt, ↓reduceDIte]
      by_cases hrj : j < rs.size
      · simp only [hrj, ↓reduceDIte, bind_assoc, hOps.squeezeNonZero_eq]
        have hadd : m + 1 + rTail = 1 + (m + rTail) := by omega
        rw [hadd]
        have htr2 : TrHasSeedIn S (trOps.absorbPoint (trOps.absorbPoint tr "ipa_L" ls[j]) "ipa_R" rs[j]) :=
          trHasSeedIn_absorbPoint hOps (trHasSeedIn_absorbPoint hOps htr _ _) _ _
        refine isReachableVerifierBound_squeezeWith_cont firstLabels hOps.modLimbs hOps.ofCanonical
          hOps.fallbackOne true _ _ _ (m + rTail) S htr2 fun uj d => ?_
        split_ifs
        · simp only [pure_bind]
          exact isReachableVerifierBound_mono firstLabels _ (Nat.le_add_left rTail m) subset_rfl
            (herr _ (insert d S) (Finset.subset_insert d S))
        · have htr3 : TrHasSeedIn (insert d S) ⟨transcriptRatchetDomainTag.toUTF8 ++ d.toByteArray⟩ :=
            ⟨d, Finset.mem_insert_self d S, ByteArray.empty, by simp⟩
          exact ih (j + 1) (by omega) _ (us.push uj) (insert d S) htr3
            (fun err S' hS' => herr err S' ((Finset.subset_insert d S).trans hS'))
            (fun p S' hS' htr' => hok p S' ((Finset.subset_insert d S).trans hS') htr')
      · simp only [hrj, ↓reduceDIte, pure_bind]
        exact isReachableVerifierBound_mono firstLabels _ (Nat.le_add_left rTail (m + 1)) subset_rfl
          (herr _ S subset_rfl)

lemma isReachableVerifierBound_romVerifyIPA (firstLabels : List String)
    {F Affine Jacobian : Type} [FieldModel F]
    {isOn : Affine → Bool} {trOps : ROTranscriptOps F Affine}
    (hOps : LawfulROTranscriptOps F Affine isOn trOps)
    (ops : IPACurveOps Affine Jacobian F) (side : String) (deriveU? : Option Affine)
    (gensCount : Nat) (ckH : Affine) (commitChecked : Array F → Except String Jacobian)
    (tr : ROTranscript) (comm : Affine) (rPoint : Array F) (vEval : F)
    (proof : IPAProof Affine F) (S : Finset Digest32) (htr : TrHasSeedIn S tr) :
    IsReachableVerifierBound firstLabels
      (romVerifyIPA ops trOps side deriveU? gensCount ckH commitChecked tr comm rPoint vEval proof)
      (rPoint.size + 2) S := by
  dsimp only [romVerifyIPA]
  cases deriveU? with
  | none => exact isReachableVerifierBound_pure ..
  | some U =>
      dsimp only
      split_ifs with hbad
      · exact isReachableVerifierBound_pure ..
      · simp only [Bool.or_eq_true, bne_iff_ne, ne_eq, not_or, not_not] at hbad
        have hLsz : proof.L.size = rPoint.size := by tauto
        have htr4 : TrHasSeedIn S (trOps.absorbScalar (trOps.absorbScalarArray
            (trOps.absorbPoint (trOps.absorbPoint tr "ipa_U" U) "ipa_C" comm) "ipa_r" rPoint) "ipa_v" vEval) :=
          trHasSeedIn_absorbScalar hOps (trHasSeedIn_absorbScalarArray hOps
            (trHasSeedIn_absorbPoint hOps (trHasSeedIn_absorbPoint hOps htr _ _) _ _) _ _) _ _
        have hsplit : rPoint.size + 2 = 1 + (rPoint.size + 1) := by omega
        rw [hsplit, hOps.squeezeNonZero_eq]
        refine isReachableVerifierBound_squeezeWith_cont firstLabels hOps.modLimbs hOps.ofCanonical
          hOps.fallbackOne true _ _ _ (rPoint.size + 1) S htr4 fun w dW => ?_
        split_ifs
        · exact isReachableVerifierBound_pure ..
        · have htr5 : TrHasSeedIn (insert dW S) ⟨transcriptRatchetDomainTag.toUTF8 ++ dW.toByteArray⟩ :=
            ⟨dW, Finset.mem_insert_self dW S, ByteArray.empty, by simp⟩
          refine isReachableVerifierBound_romReplayIPARounds_cont firstLabels hOps side proof.L proof.R
            _ 1 rPoint.size 0 (by rw [hLsz, Nat.sub_zero]) _ _ (insert dW S) htr5
            (fun _ _ _ => isReachableVerifierBound_pure ..)
            fun pU S' _ htr6 => ?_
          dsimp only
          have htr7 : TrHasSeedIn S' (trOps.absorbPoint pU.2 "ipa_schnorr" proof.rSchnorr) := by
            rcases htr6 with ⟨s, hs, rest, hbuf⟩
            exact ⟨s, hs, rest ++ hOps.pointEnc _ _, by rw [hOps.absorbPoint_eq, hbuf, ByteArray.append_assoc]⟩
          rw [hOps.squeeze_eq, show (1 : Nat) = 1 + 0 from rfl]
          refine isReachableVerifierBound_squeezeWith_cont firstLabels hOps.modLimbs hOps.ofCanonical
            hOps.fallbackZero false _ _ _ 0 S' htr7 fun c dC => ?_
          cases commitChecked _ with
          | error _ => exact isReachableVerifierBound_pure ..
          | ok _ => dsimp only; split_ifs <;> exact isReachableVerifierBound_pure ..

end SpartanAux

/-- Reachable-ratchet verifier bound for `romVerifySpartan`: at most `spartanNumRatchets shape`
reachable non-expand ratchet queries starting from `["outer_tau"]`, with every expand query
using a previously realized reachable seed. -/
theorem isReachableVerifierBound_romVerifySpartan
    {F Comm Jac CK Inst : Type} [FieldModel F]
    {isOn : Comm → Bool} {trOps : ROTranscriptOps F Comm}
    (hOps : LawfulROTranscriptOps F Comm isOn trOps)
    (ops : SpartanOps Comm Jac F CK Inst) (side : String) (deriveU? : Option Comm)
    (ckH : CK → Comm) (commitChecked : CK → Array F → Except String Jac)
    (shape : R1CSShape F) (ck : CK) (tr : ROTranscript) (U : Inst)
    (proof : RelaxedR1CSSNARK Comm F) (S : Finset Digest32) :
    IsReachableVerifierBound ["outer_tau"]
      (romVerifySpartan ops trOps side deriveU? ckH commitChecked shape ck tr U proof)
      (spartanNumRatchets shape) S := by
  dsimp only [romVerifySpartan]
  cases SpartanCore.checkVerifyInputs ops side shape ck U with
  | error _ => exact isReachableVerifierBound_pure ..
  | ok _ =>
      dsimp only
      split_ifs with hmis
      · exact isReachableVerifierBound_pure ..
      · simp only [Bool.or_eq_true, bne_iff_ne, ne_eq, not_or, not_not] at hmis
        rcases hmis with ⟨⟨hXsz, hYsz⟩, hKsz⟩
        set sX := shape.numRoundsX
        set sY := shape.numRoundsY
        set k := shape.numRoundsK
        set tr0 := trOps.absorbScalarArray (trOps.absorbScalar
          (trOps.absorbPoint (trOps.absorbPoint
            (ROTranscript.absorbU64 (ROTranscript.absorbU64
              (ROTranscript.absorbU64 tr "spartan_numCons" shape.numCons.toUInt64)
              "spartan_numAux" shape.numAux.toUInt64)
              "spartan_numPub" shape.numPub.toUInt64)
            "spartan_U_commW" (ops.instCommW U))
            "spartan_U_commE" (ops.instCommE U))
            "spartan_U_u" (ops.instU U)) "spartan_U_x" (ops.instX U)
        have htr0_sz : 68 < tr0.buf.size := by
          dsimp only [tr0]
          rw [hOps.absorbScalarArray_eq, hOps.absorbScalar_eq, hOps.absorbPoint_eq, hOps.absorbPoint_eq]
          simp only [ByteArray.size_append, hOps.pointEnc_size, hOps.scalarEnc_size, hOps.arrayEnc_size]
          omega
        have hRatSplit : spartanNumRatchets shape = 1 + (sX + (1 + (sY + (1 + (k + (1 + (k + 2))))))) := by
          dsimp only [spartanNumRatchets, sX, sY, k]; omega
        rw [hRatSplit, hOps.squeezeArray_eq]
        dsimp only [ROTranscript.squeezeArrayWith, ROTranscript.ratchet]
        simp only [bind_assoc, pure_bind]
        rw [isReachableVerifierBound_query_bind]
        have hq_sz : 68 < (tr0.buf ++ encodeFramedHeaderBytes transcriptTagRatchet "outer_tau").size := by
          rw [ByteArray.size_append]; omega
        have hnot_exp : isExpandQuery (tr0.buf ++ encodeFramedHeaderBytes transcriptTagRatchet "outer_tau") = false :=
          isExpandQuery_false_of_size_lt hq_sz
        have hfirst : isFirstRatchetQuery ["outer_tau"]
            (tr0.buf ++ encodeFramedHeaderBytes transcriptTagRatchet "outer_tau") = true :=
          isFirstRatchetQuery_of_mem (by simp) hnot_exp
        refine Or.inr ⟨by simp [hnot_exp], by omega, Or.inl hfirst, fun dRoot => ?_⟩
        have hsub0 : 1 + (sX + (1 + (sY + (1 + (k + (1 + (k + 2))))))) - 1 =
            0 + (sX + (1 + (sY + (1 + (k + (1 + (k + 2))))))) := by omega
        rw [hsub0]
        refine isReachableVerifierBound_bind ["outer_tau"] _ _ 0 _ (insert dRoot S)
          (SpartanAux.isReachableVerifierBound_romSampleArrayFromBase ["outer_tau"] hOps.modLimbs
            hOps.ofCanonical hOps.fallbackZero dRoot 0 (insert dRoot S) (Finset.mem_insert_self dRoot S) sX)
          fun pTau S1 hS1 => ?_
        have htr1 : SpartanAux.TrHasSeedIn S1 ⟨transcriptRatchetDomainTag.toUTF8 ++ dRoot.toByteArray⟩ :=
          ⟨dRoot, hS1 (Finset.mem_insert_self dRoot S), ByteArray.empty, by simp⟩
        refine SpartanAux.isReachableVerifierBound_romVerifySumcheckRounds_cont ["outer_tau"] hOps _ _
          "outer" proof.outerProof.polys _ _ sX 0 (by rw [hXsz, Nat.sub_zero]) 0 _ _ S1 htr1
          fun pOut S2 _ _ htr2 => ?_
        split_ifs
        · exact isReachableVerifierBound_pure ..
        · have htr2' : SpartanAux.TrHasSeedIn S2
              (trOps.absorbScalarArray pOut.2.2 "outer_evals" #[proof.vA, proof.vB, proof.vC, proof.vE]) := by
            rcases htr2 with ⟨s, hs, rest, hbuf⟩
            exact ⟨s, hs, rest ++ hOps.arrayEnc _ _, by rw [hOps.absorbScalarArray_eq, hbuf, ByteArray.append_assoc]⟩
          rw [hOps.squeeze_eq]
          refine SpartanAux.isReachableVerifierBound_squeezeWith_cont ["outer_tau"] hOps.modLimbs
            hOps.ofCanonical hOps.fallbackZero false _ _ _ _ S2 htr2' fun rIn dIn => ?_
          have htr3 : SpartanAux.TrHasSeedIn (insert dIn S2)
              ⟨transcriptRatchetDomainTag.toUTF8 ++ dIn.toByteArray⟩ :=
            ⟨dIn, Finset.mem_insert_self dIn S2, ByteArray.empty, by simp⟩
          refine SpartanAux.isReachableVerifierBound_romVerifySumcheckRounds_cont ["outer_tau"] hOps _ _
            "inner" proof.innerProof.polys _ _ sY 0 (by rw [hYsz, Nat.sub_zero]) _ _ _ (insert dIn S2) htr3
            fun pY S3 _ _ htr4 => ?_
          by_cases hry : 0 < pY.1.size
          · simp only [hry, ↓reduceDIte]
            split_ifs
            · exact isReachableVerifierBound_pure ..
            · have htr4' : SpartanAux.TrHasSeedIn S3 (trOps.absorbScalar pY.2.2 "inner_vW" proof.vW) :=
                SpartanAux.trHasSeedIn_absorbScalar hOps htr4 _ _
              refine SpartanAux.isReachableVerifierBound_squeezeWith_cont ["outer_tau"] hOps.modLimbs
                hOps.ofCanonical hOps.fallbackZero false _ _ _ _ S3 htr4' fun beta dBeta => ?_
              have htr5 : SpartanAux.TrHasSeedIn (insert dBeta S3)
                  ⟨transcriptRatchetDomainTag.toUTF8 ++ dBeta.toByteArray⟩ :=
                ⟨dBeta, Finset.mem_insert_self dBeta S3, ByteArray.empty, by simp⟩
              refine SpartanAux.isReachableVerifierBound_romVerifySumcheckRounds_cont ["outer_tau"] hOps _ _
                "batch" proof.batchProof.polys _ _ k 0 (by rw [hKsz, Nat.sub_zero]) _ _ _ (insert dBeta S3) htr5
                fun pU S4 hrUsz _ htr6 => ?_
              have hrUk : pU.1.size = k := by simpa using hrUsz
              split_ifs
              · exact isReachableVerifierBound_pure ..
              · have htr6' : SpartanAux.TrHasSeedIn S4
                    (trOps.absorbScalarArray pU.2.2 "batch_evals" #[proof.wU, proof.eU]) :=
                  SpartanAux.trHasSeedIn_absorbScalarArray hOps htr6 _ _
                refine SpartanAux.isReachableVerifierBound_squeezeWith_cont ["outer_tau"] hOps.modLimbs
                  hOps.ofCanonical hOps.fallbackZero false _ _ _ _ S4 htr6' fun alpha dAlpha => ?_
                have htr7 : SpartanAux.TrHasSeedIn (insert dAlpha S4)
                    ⟨transcriptRatchetDomainTag.toUTF8 ++ dAlpha.toByteArray⟩ :=
                  ⟨dAlpha, Finset.mem_insert_self dAlpha S4, ByteArray.empty, by simp⟩
                simpa [hrUk] using SpartanAux.isReachableVerifierBound_romVerifyIPA ["outer_tau"] hOps
                  ops.ipaOps side deriveU? (ops.ckGensSize ck) (ckH ck) (commitChecked ck)
                  _ _ pU.1 _ proof.ipaProof (insert dAlpha S4) htr7
          · simp only [hry, ↓reduceDIte]; exact isReachableVerifierBound_pure ..

lemma isReachableVerifierBound_spartanVerifDet
    {F Comm Jac CK StdInst RelInst G : Type}
    [FieldModel F] [TranscriptField F] [AddCommGroup G]
    [C : LawfulCommitmentCurve F Comm Jac CK StdInst RelInst G]
    {trOps : ROTranscriptOps F Comm}
    (hOps : LawfulROTranscriptOps F Comm C.ipaOps.affineIsOnCurve trOps)
    (shape : R1CSShape F) (ck : CK)
    (inp : ROTranscript × RelInst × RelaxedR1CSSNARK Comm F) (S : Finset Digest32) :
    IsReachableVerifierBound ["outer_tau"] (spartanVerifDet (C := C) trOps shape ck inp)
      (spartanNumRatchets shape) S := by
  rcases inp with ⟨tr0, U, prf⟩
  dsimp only [spartanVerifDet]
  have h0 : spartanNumRatchets shape = spartanNumRatchets shape + 0 := (Nat.add_zero _).symm
  rw [h0]
  refine isReachableVerifierBound_bind ["outer_tau"] _ _ (spartanNumRatchets shape) 0 S ?_
    fun _ _ _ => isReachableVerifierBound_pure ..
  exact SpartanAux.isReachableVerifierBound_withForkLog ["outer_tau"] _ _ S
    (isReachableVerifierBound_romVerifySpartan hOps C.spartanOps C.side C.deriveU? C.ckH
      C.commitChecked shape ck tr0 U prf S)

/-! ### Section 3: Deterministic Trace Characterization & `spartan_trace_spec` (Deliverable 4) -/

namespace SpartanAux

/-- Invariant maintained by `detEval (fun _ d => d) default ω` for any tape `ω` (without any
length restriction on `ω`). -/
structure DetStateInv (ω : List Digest32)
    (c : Sha256ROSpec.QueryCache) (b : ByteArray → Option Nat) (r : Array Digest32) : Prop where
  cbInv : DetCacheBirthInv (fun _ d => d) default ω c b
  birth_lt : ∀ q j, b q = some j → j < r.size
  realized_eq : ∀ i (hi : i < r.size), r[i]'hi = ω.getD i default

lemma detStateInv_empty (ω : List Digest32) :
    DetStateInv ω ∅ (fun _ => none) #[] where
  cbInv := fun _ => ⟨⟨fun _ => rfl, fun _ => rfl⟩, fun _ _ h => by cases h⟩
  birth_lt := fun _ _ h => by cases h
  realized_eq := fun _ hi => absurd hi (Nat.not_lt_zero _)

lemma detStateInv_step (ω : List Digest32) {c : Sha256ROSpec.QueryCache}
    {b : ByteArray → Option Nat} {r : Array Digest32}
    (hinv : DetStateInv ω c b r) {q : ByteArray} (hq : c q = none) :
    let d := ω.getD r.size default
    DetStateInv ω (c.cacheQuery q d) (Function.update b q (some r.size)) (r.push d) := by
  intro d
  refine ⟨fun q' => ?_, fun q' j hj => ?_, fun i hi => ?_⟩
  · by_cases h : q' = q
    · subst h
      exact ⟨by simp [OracleSpec.QueryCache.cacheQuery_self, Function.update_self],
        fun v j hv hj => by
          simp only [OracleSpec.QueryCache.cacheQuery_self, Option.some.injEq] at hv
          simp only [Function.update_self, Option.some.injEq] at hj
          subst hv hj; rfl⟩
    · simp only [OracleSpec.QueryCache.cacheQuery_of_ne _ _ h, Function.update_of_ne h]
      exact hinv.cbInv q'
  · by_cases h : q' = q
    · subst h
      simp only [Function.update_self, Option.some.injEq] at hj
      subst hj; rw [Array.size_push]; omega
    · rw [Function.update_of_ne h] at hj
      have := hinv.birth_lt q' j hj; rw [Array.size_push]; omega
  · rw [Array.size_push] at hi
    by_cases hlt : i < r.size
    · rw [Array.getElem_push_lt hlt]; exact hinv.realized_eq i hlt
    · have heq : i = r.size := by omega
      subst heq; simp [d]

/-- Monotonicity and invariant preservation of `detEval`. -/
lemma detEval_state_inv {α : Type} (ω : List Digest32) (oa : OracleComp Sha256ROSpec α) :
    ∀ (c : Sha256ROSpec.QueryCache) (b : ByteArray → Option Nat) (r : Array Digest32),
      DetStateInv ω c b r →
      let res := detEval (fun _ d => d) default ω oa c b r
      DetStateInv ω res.2.1 res.2.2.1 res.2.2.2 ∧
      r.size ≤ res.2.2.2.size ∧
      (∀ q j, b q = some j → res.2.2.1 q = some j) ∧
      (∀ q v, c q = some v → res.2.1 q = some v) := by
  induction oa using OracleComp.inductionOn with
  | pure x =>
      intro c b r hinv
      exact ⟨hinv, le_rfl, fun _ _ h => h, fun _ _ h => h⟩
  | query_bind q k ih =>
      intro c b r hinv
      rw [detEval_query_bind]
      cases hq : c q with
      | some v => exact ih v c b r hinv
      | none =>
          dsimp only
          have hinv' := detStateInv_step ω hinv hq
          have hrec := ih (ω.getD r.size default) _ _ _ hinv'
          refine ⟨hrec.1, ?_, fun q' j hj => ?_, fun q' v hv => ?_⟩
          · have hsz := hrec.2.1; rw [Array.size_push] at hsz; omega
          · have hne : q' ≠ q := fun heq => by
              subst heq
              have hnone := (hinv.cbInv q').1.mp hq
              rw [hnone] at hj; cases hj
            exact hrec.2.2.1 q' j (by rw [Function.update_of_ne hne]; exact hj)
          · have hne : q' ≠ q := fun heq => by subst heq; rw [hq] at hv; cases hv
            exact hrec.2.2.2 q' v (by rw [OracleSpec.QueryCache.cacheQuery_of_ne _ _ hne]; exact hv)

/-- Relation expressing that a final `(cF, bF, ans)` extends an intermediate `(c, b, r)` on `ω`. -/
structure FinalExtends (ω : List Digest32)
    (c : Sha256ROSpec.QueryCache) (b : ByteArray → Option Nat) (r : Array Digest32)
    (cF : Sha256ROSpec.QueryCache) (bF : ByteArray → Option Nat) (ans : List Digest32) : Prop where
  birth_ext : ∀ q j, b q = some j → bF q = some j
  cache_ext : ∀ q v, c q = some v → cF q = some v
  len_le : r.size ≤ ans.length
  ans_eq : ∀ i, i < ans.length → ans.getD i default = ω.getD i default

lemma finalExtends_self {ω : List Digest32} {c : Sha256ROSpec.QueryCache}
    {b : ByteArray → Option Nat} {r : Array Digest32} (hinv : DetStateInv ω c b r) :
    FinalExtends ω c b r c b r.toList where
  birth_ext := fun _ _ h => h
  cache_ext := fun _ _ h => h
  len_le := by simp
  ans_eq := fun i hi => by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]
    simpa using hinv.realized_eq i (by simpa using hi)

lemma finalExtends_trans {ω : List Digest32}
    {c1 c2 cF : Sha256ROSpec.QueryCache}
    {b1 b2 bF : ByteArray → Option Nat} {r1 r2 : Array Digest32} {ans : List Digest32}
    (h12_b : ∀ q j, b1 q = some j → b2 q = some j)
    (h12_c : ∀ q v, c1 q = some v → c2 q = some v)
    (h12_r : r1.size ≤ r2.size)
    (h2F : FinalExtends ω c2 b2 r2 cF bF ans) :
    FinalExtends ω c1 b1 r1 cF bF ans where
  birth_ext := fun q j h => h2F.birth_ext q j (h12_b q j h)
  cache_ext := fun q v h => h2F.cache_ext q v (h12_c q v h)
  len_le := le_trans h12_r h2F.len_le
  ans_eq := h2F.ans_eq

lemma finalExtends_of_detEval {α : Type} {ω : List Digest32} (oa : OracleComp Sha256ROSpec α)
    {c cF : Sha256ROSpec.QueryCache} {b bF : ByteArray → Option Nat}
    {r : Array Digest32} {ans : List Digest32}
    (hinv : DetStateInv ω c b r)
    (hext : FinalExtends ω
      (detEval (fun _ d => d) default ω oa c b r).2.1
      (detEval (fun _ d => d) default ω oa c b r).2.2.1
      (detEval (fun _ d => d) default ω oa c b r).2.2.2 cF bF ans) :
    FinalExtends ω c b r cF bF ans := by
  have hst := detEval_state_inv ω oa c b r hinv
  exact finalExtends_trans hst.2.2.1 hst.2.2.2 hst.2.1 hext

lemma detEval_withForkLog_eq {α : Type} (ω : List Digest32) (oa : OracleComp Sha256ROSpec α) :
    ∀ (c : Sha256ROSpec.QueryCache) (b : ByteArray → Option Nat) (r : Array Digest32),
      DetStateInv ω c b r →
      let wf := detEval (fun _ d => d) default ω (withForkLog oa) c b r
      let raw := detEval (fun _ d => d) default ω oa c b r
      wf.1.1 = raw.1 ∧ wf.2 = raw.2 ∧
      ∀ q ∈ wf.1.2, ∃ j, wf.2.2.1 q = some j ∧ j < wf.2.2.2.size := by
  induction oa using OracleComp.inductionOn with
  | pure x =>
      intro c b r _
      simp [withForkLog_pure, detEval_pure]
  | query_bind q k ih =>
      intro c b r hinv
      rw [withForkLog_query_bind, detEval_query_bind, detEval_query_bind]
      cases hq : c q with
      | some v =>
          dsimp only
          have hst := detEval_state_inv ω (withForkLog (k v)) c b r hinv
          have hrec := ih v c b r hinv
          rw [detEval_bind]
          simp only [detEval_pure]
          refine ⟨hrec.1, hrec.2.1, fun q' hq' => ?_⟩
          rcases List.mem_cons.mp hq' with hEq | hmem
          · subst hEq
            have hbq : b q' ≠ none := fun hnone => by
              have := (hinv.cbInv q').1.mpr hnone; rw [hq] at this; cases this
            cases hb0 : b q' with
            | none => exact absurd hb0 hbq
            | some j =>
                exact ⟨j, hst.2.2.1 q' j hb0, lt_of_lt_of_le (hinv.birth_lt q' j hb0) hst.2.1⟩
          · exact hrec.2.2 q' hmem
      | none =>
          dsimp only
          have hinv' := detStateInv_step ω hinv hq
          have hst := detEval_state_inv ω (withForkLog (k (ω.getD r.size default))) _ _ _ hinv'
          have hrec := ih (ω.getD r.size default) _ _ _ hinv'
          rw [detEval_bind]
          simp only [detEval_pure]
          refine ⟨hrec.1, hrec.2.1, fun q' hq' => ?_⟩
          rcases List.mem_cons.mp hq' with hEq | hmem
          · subst hEq
            exact ⟨r.size, hst.2.2.1 q' r.size (by simp),
              lt_of_lt_of_le (by rw [Array.size_push]; omega) hst.2.1⟩
          · exact hrec.2.2 q' hmem

lemma detEval_withForkLog_bind {α β : Type} (ω : List Digest32)
    (oa : OracleComp Sha256ROSpec α) (k : α → OracleComp Sha256ROSpec β)
    (c : Sha256ROSpec.QueryCache) (b : ByteArray → Option Nat) (r : Array Digest32) :
    let r1 := detEval (fun _ d => d) default ω (withForkLog oa) c b r
    let r2 := detEval (fun _ d => d) default ω (withForkLog (k r1.1.1)) r1.2.1 r1.2.2.1 r1.2.2.2
    detEval (fun _ d => d) default ω (withForkLog (oa >>= k)) c b r =
      ((r2.1.1, r1.1.2 ++ r2.1.2), r2.2) := by
  rw [withForkLog_bind, detEval_bind]
  dsimp only
  rw [detEval_bind]
  simp only [detEval_pure]

lemma uInt64_add_zero_nat (ctr : UInt64) : ctr + (0 : Nat).toUInt64 = ctr := by
  apply UInt64.toNat_inj.mp
  change (ctr.toNat + 0) % UInt64.size = ctr.toNat
  rw [Nat.add_zero, Nat.mod_eq_of_lt ctr.toNat_lt_size]

lemma uInt64_add_succ_nat (ctr : UInt64) (i : Nat) :
    ctr + (i + 1).toUInt64 = ctr + 1 + i.toUInt64 := by
  apply UInt64.toNat_inj.mp
  have h1 : (1 : UInt64).toNat = 1 := rfl
  simp only [UInt64.toNat_add, h1, Nat.toUInt64, UInt64.toNat_ofNat']
  rw [Nat.add_mod_mod, Nat.mod_add_mod, Nat.add_mod_mod]
  congr 1; omega

end SpartanAux

/-- The `transcriptSqueezeMaxAttempts` (`1024`) expand query keys associated with `seed`
(definitionally identical to `stage4ExpandKeys`). -/
def spartanExpandKeys (seed : Digest32) : List ByteArray :=
  (List.range transcriptSqueezeMaxAttempts).map fun i =>
    encodeExpandQueryBytes transcriptExpandDomainTag seed i.toUInt64

/-- Field value decoded from `seed` under a random-oracle cache `cache`
(definitionally identical to `stage4DecodeSeed`). -/
def spartanDecodeSeed {F : Type} (modLimbs : Limbs4) (ofCanonical : Limbs4 → F)
    (fallback : F) (nonZero : Bool) (cache : Sha256ROSpec.QueryCache) (seed : Digest32) : F :=
  match firstAcceptedDigest modLimbs nonZero
      ((spartanExpandKeys seed).map fun q => (cache q).getD default) with
  | some d => digestToField ofCanonical d
  | none => fallback

/-- Auxiliary prefix-decided check on a list of expand queries (identical to `stage4KeysDecided`). -/
def spartanKeysDecided (modLimbs : Limbs4) (nonZero : Bool)
    (cache : Sha256ROSpec.QueryCache) : List ByteArray → Bool
  | [] => true
  | q :: rest =>
      match cache q with
      | none => false
      | some d => if digestAccepted modLimbs nonZero d then true else spartanKeysDecided modLimbs nonZero cache rest

/-- Whether `cache` already fixes `firstAcceptedDigest` on `spartanExpandKeys seed`
(identical to `stage4SeedDecided`). -/
def spartanSeedDecided (modLimbs : Limbs4) (nonZero : Bool)
    (cache : Sha256ROSpec.QueryCache) (seed : Digest32) : Bool :=
  spartanKeysDecided modLimbs nonZero cache (spartanExpandKeys seed)

namespace SpartanAux

lemma spartanKeysDecided_mono (modLimbs : Limbs4) (nonZero : Bool)
    (c1 c2 : Sha256ROSpec.QueryCache) (hext : ∀ q v, c1 q = some v → c2 q = some v) :
    ∀ qs : List ByteArray,
      spartanKeysDecided modLimbs nonZero c1 qs = true →
      spartanKeysDecided modLimbs nonZero c2 qs = true
  | [], _ => rfl
  | q :: rest, h => by
      dsimp only [spartanKeysDecided] at h ⊢
      cases hq : c1 q with
      | none => simp [hq] at h
      | some d =>
          rw [hq] at h
          rw [hext q d hq]
          by_cases hacc : digestAccepted modLimbs nonZero d = true
          · simp [hacc]
          · simp only [hacc, Bool.false_eq_true, ↓reduceIte] at h ⊢
            exact spartanKeysDecided_mono modLimbs nonZero c1 c2 hext rest h

lemma spartanSeedDecided_mono (modLimbs : Limbs4) (nonZero : Bool)
    (c1 c2 : Sha256ROSpec.QueryCache) (hext : ∀ q v, c1 q = some v → c2 q = some v)
    (seed : Digest32) (h : spartanSeedDecided modLimbs nonZero c1 seed = true) :
    spartanSeedDecided modLimbs nonZero c2 seed = true :=
  spartanKeysDecided_mono modLimbs nonZero c1 c2 hext (spartanExpandKeys seed) h

lemma spartanKeysDecided_firstAccepted_none (modLimbs : Limbs4) (nonZero : Bool)
    (cF : Sha256ROSpec.QueryCache) :
    ∀ qs : List ByteArray,
      spartanKeysDecided modLimbs nonZero cF qs = true →
      firstAcceptedDigest modLimbs nonZero (qs.map fun q => (cF q).getD default) = none →
      ∀ q ∈ qs, ∃ d, cF q = some d ∧ digestAccepted modLimbs nonZero d = false
  | [], _, _, _, hmem => nomatch hmem
  | q :: rest, hdec, hnone, q', hmem => by
      dsimp only [spartanKeysDecided] at hdec
      cases hq : cF q with
      | none => simp [hq] at hdec
      | some d =>
          rw [hq] at hdec
          simp only [List.map_cons, hq, Option.getD_some, firstAcceptedDigest] at hnone
          by_cases hacc : digestAccepted modLimbs nonZero d = true
          · simp [hacc] at hnone
          · have haccF : digestAccepted modLimbs nonZero d = false := Bool.eq_false_iff.mpr hacc
            simp only [haccF, Bool.false_eq_true, ↓reduceIte] at hdec hnone
            rcases List.mem_cons.mp hmem with rfl | htl
            · exact ⟨d, hq, haccF⟩
            · exact spartanKeysDecided_firstAccepted_none modLimbs nonZero cF rest hdec hnone q' htl

/-- Field element produced by `romSampleFromBase` from a query cache `cF` (without unfolding
`List.range 1024` during unification). -/
def evalExpandDigest {F : Type} (modLimbs : Limbs4) (ofCanonical : Limbs4 → F) (fallback : F)
    (nonZero : Bool) (cF : Sha256ROSpec.QueryCache) (seed : Digest32) (ctr : UInt64) (m : Nat) : F :=
  match firstAcceptedDigest modLimbs nonZero
    ((List.range m).map fun i =>
      (cF (encodeExpandQueryBytes transcriptExpandDomainTag seed (ctr + i.toUInt64))).getD default) with
  | some d => digestToField ofCanonical d
  | none => fallback

/-- Pure cache-based evaluation of one `romSampleFromBase` draw, tracking `(value, nextCtr, hitFallback)`. -/
def evalExpandStep {F : Type} (modLimbs : Limbs4) (ofCanonical : Limbs4 → F) (fallback : F)
    (nonZero : Bool) (cF : Sha256ROSpec.QueryCache) (seed : Digest32) : UInt64 → Nat → F × UInt64 × Bool
  | ctr, 0 => (fallback, ctr, true)
  | ctr, m + 1 =>
      let d := (cF (encodeExpandQueryBytes transcriptExpandDomainTag seed ctr)).getD default
      if digestAccepted modLimbs nonZero d then (digestToField ofCanonical d, ctr + 1, false)
      else evalExpandStep modLimbs ofCanonical fallback nonZero cF seed (ctr + 1) m

/-- Pure cache-based evaluation of `romSampleArrayFromBase`, tracking `(vals, nextCtr, anyFallback)`. -/
def evalExpandArray {F : Type} (modLimbs : Limbs4) (ofCanonical : Limbs4 → F) (fallback : F)
    (cF : Sha256ROSpec.QueryCache) (seed : Digest32) (initCtr : UInt64) : Nat → Array F × UInt64 × Bool
  | 0 => (#[], initCtr, false)
  | n + 1 =>
      let (xs, ctr1, fb1) := evalExpandArray modLimbs ofCanonical fallback cF seed initCtr n
      let (x, ctr2, fb2) := evalExpandStep modLimbs ofCanonical fallback false cF seed ctr1 transcriptSqueezeMaxAttempts
      (xs.push x, ctr2, fb1 || fb2)

/-- Cache-decidedness predicate for one `romSampleFromBase` draw, returning `(decided, nextCtr)`. -/
def evalExpandStepDecided (modLimbs : Limbs4) (nonZero : Bool) (cF : Sha256ROSpec.QueryCache)
    (seed : Digest32) : UInt64 → Nat → Bool × UInt64
  | ctr, 0 => (true, ctr)
  | ctr, m + 1 =>
      match cF (encodeExpandQueryBytes transcriptExpandDomainTag seed ctr) with
      | none => (false, ctr)
      | some d =>
          if digestAccepted modLimbs nonZero d then (true, ctr + 1)
          else evalExpandStepDecided modLimbs nonZero cF seed (ctr + 1) m

/-- Cache-decidedness predicate for `romSampleArrayFromBase`, returning `(decided, nextCtr)`. -/
def evalExpandArrayDecided (modLimbs : Limbs4) (cF : Sha256ROSpec.QueryCache)
    (seed : Digest32) (initCtr : UInt64) : Nat → Bool × UInt64
  | 0 => (true, initCtr)
  | n + 1 =>
      let (ok1, ctr1) := evalExpandArrayDecided modLimbs cF seed initCtr n
      if ok1 then evalExpandStepDecided modLimbs false cF seed ctr1 transcriptSqueezeMaxAttempts
      else (false, ctr1)

lemma uint64_add_succ_toUInt64 (ctr : UInt64) (i : Nat) :
    ctr + (i + 1).toUInt64 = (ctr + 1) + i.toUInt64 := by
  apply UInt64.toNat_inj.mp
  rw [UInt64.toNat_add, UInt64.toNat_add, UInt64.toNat_add, UInt64.toNat_one,
    show (i + 1).toUInt64.toNat = (i + 1) % 2 ^ 64 from UInt64.toNat_ofNat',
    show i.toUInt64.toNat = i % 2 ^ 64 from UInt64.toNat_ofNat']
  conv_lhs => rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
  conv_rhs => rw [Nat.add_mod, Nat.mod_mod, Nat.mod_mod, ← Nat.add_mod]
  congr 1; omega

lemma evalExpandStepDecided_of_spartanKeysDecided {F : Type}
    (modLimbs : Limbs4) (ofCanonical : Limbs4 → F) (fallback : F)
    (nonZero : Bool) (cF : Sha256ROSpec.QueryCache) (seed : Digest32) :
    ∀ (m : Nat) (ctr : UInt64),
      spartanKeysDecided modLimbs nonZero cF
        ((List.range m).map fun i => encodeExpandQueryBytes transcriptExpandDomainTag seed (ctr + i.toUInt64)) = true →
      evalExpandStepDecided modLimbs nonZero cF seed ctr m =
        (true, (evalExpandStep modLimbs ofCanonical fallback nonZero cF seed ctr m).2.1)
  | 0, ctr, _ => rfl
  | m + 1, ctr, hdec => by
      have hRange : List.range (m + 1) = 0 :: (List.range m).map (· + 1) := List.range_succ_eq_map
      rw [hRange, List.map_cons, show (0 : Nat).toUInt64 = 0 from rfl, UInt64.add_zero] at hdec
      dsimp only [spartanKeysDecided] at hdec
      dsimp only [evalExpandStepDecided, evalExpandStep]
      cases hq : cF (encodeExpandQueryBytes transcriptExpandDomainTag seed ctr) with
      | none => rw [hq] at hdec; cases hdec
      | some d =>
          rw [hq] at hdec
          simp only [Option.getD_some]
          by_cases hacc : digestAccepted modLimbs nonZero d = true
          · simp [hacc]
          · simp only [hacc, Bool.false_eq_true, ↓reduceIte] at hdec ⊢
            rw [List.map_map] at hdec
            have hfn : ((fun i : Nat => encodeExpandQueryBytes transcriptExpandDomainTag seed (ctr + i.toUInt64)) ∘ (· + 1)) =
                (fun i : Nat => encodeExpandQueryBytes transcriptExpandDomainTag seed ((ctr + 1) + i.toUInt64)) := by
              funext i; dsimp only [Function.comp_apply]
              rw [uint64_add_succ_toUInt64]
            rw [hfn] at hdec
            exact evalExpandStepDecided_of_spartanKeysDecided modLimbs ofCanonical fallback nonZero cF seed m (ctr + 1) hdec

lemma evalExpandStepDecided_mono {F : Type}
    (modLimbs : Limbs4) (ofCanonical : Limbs4 → F) (fallback : F)
    (nonZero : Bool) (c1 c2 : Sha256ROSpec.QueryCache)
    (hext : ∀ q v, c1 q = some v → c2 q = some v) (seed : Digest32) :
    ∀ (m : Nat) (ctr : UInt64),
      (evalExpandStepDecided modLimbs nonZero c1 seed ctr m).1 = true →
      evalExpandStepDecided modLimbs nonZero c2 seed ctr m =
        evalExpandStepDecided modLimbs nonZero c1 seed ctr m ∧
      evalExpandStep modLimbs ofCanonical fallback nonZero c2 seed ctr m =
        evalExpandStep modLimbs ofCanonical fallback nonZero c1 seed ctr m
  | 0, _, _ => ⟨rfl, rfl⟩
  | m + 1, ctr, hdec => by
      dsimp only [evalExpandStepDecided] at hdec ⊢
      dsimp only [evalExpandStep]
      cases hq : c1 (encodeExpandQueryBytes transcriptExpandDomainTag seed ctr) with
      | none => rw [hq] at hdec; simp at hdec
      | some d =>
          rw [hq] at hdec
          rw [hext _ d hq]
          simp only [Option.getD_some]
          by_cases hacc : digestAccepted modLimbs nonZero d = true
          · simp [hacc]
          · simp only [hacc, Bool.false_eq_true, ↓reduceIte] at hdec ⊢
            exact evalExpandStepDecided_mono modLimbs ofCanonical fallback nonZero c1 c2 hext seed m (ctr + 1) hdec

lemma evalExpandArrayDecided_mono {F : Type}
    (modLimbs : Limbs4) (ofCanonical : Limbs4 → F) (fallback : F)
    (c1 c2 : Sha256ROSpec.QueryCache)
    (hext : ∀ q v, c1 q = some v → c2 q = some v) (seed : Digest32) :
    ∀ (n : Nat) (initCtr : UInt64),
      (evalExpandArrayDecided modLimbs c1 seed initCtr n).1 = true →
      evalExpandArrayDecided modLimbs c2 seed initCtr n =
        evalExpandArrayDecided modLimbs c1 seed initCtr n ∧
      evalExpandArray modLimbs ofCanonical fallback c2 seed initCtr n =
        evalExpandArray modLimbs ofCanonical fallback c1 seed initCtr n
  | 0, _, _ => ⟨rfl, rfl⟩
  | n + 1, initCtr, hdec => by
      dsimp only [evalExpandArrayDecided] at hdec ⊢
      dsimp only [evalExpandArray]
      cases h1 : (evalExpandArrayDecided modLimbs c1 seed initCtr n).1 with
      | false => rw [h1] at hdec; simp at hdec
      | true =>
          simp only [h1, ↓reduceIte] at hdec
          obtain ⟨hDec1, hArr1⟩ := evalExpandArrayDecided_mono modLimbs ofCanonical fallback c1 c2 hext seed n initCtr h1
          have hCtrEq : (evalExpandArrayDecided modLimbs c1 seed initCtr n).2 =
              (evalExpandArray modLimbs ofCanonical fallback c1 seed initCtr n).2.1 := by
            clear hDec1 hArr1 hdec
            induction n generalizing initCtr with
            | zero => rfl
            | succ k ihk =>
                dsimp only [evalExpandArrayDecided] at h1 ⊢
                dsimp only [evalExpandArray]
                cases hk : (evalExpandArrayDecided modLimbs c1 seed initCtr k).1 with
                | false => rw [hk] at h1; simp at h1
                | true =>
                    simp only [hk, ↓reduceIte] at h1 ⊢
                    rw [ihk initCtr hk] at h1 ⊢
                    have hStepCtr : ∀ (m : Nat) (c : UInt64),
                        (evalExpandStepDecided modLimbs false c1 seed c m).1 = true →
                        (evalExpandStepDecided modLimbs false c1 seed c m).2 =
                          (evalExpandStep modLimbs ofCanonical fallback false c1 seed c m).2.1 := by
                      intro m
                      induction m with
                      | zero => intro c _; rfl
                      | succ m' ihm =>
                          intro c hm
                          dsimp only [evalExpandStepDecided] at hm ⊢
                          dsimp only [evalExpandStep]
                          cases hc : c1 (encodeExpandQueryBytes transcriptExpandDomainTag seed c) with
                          | none => rw [hc] at hm; simp at hm
                          | some d =>
                              rw [hc] at hm; simp only [Option.getD_some]
                              by_cases ha : digestAccepted modLimbs false d = true
                              · simp [ha]
                              · simp only [ha, Bool.false_eq_true, ↓reduceIte] at hm ⊢
                                exact ihm (c + 1) hm
                    exact hStepCtr _ _ h1
          rw [hDec1, h1, hArr1]
          simp only [↓reduceIte]
          obtain ⟨hStepDec, hStepEq⟩ := evalExpandStepDecided_mono modLimbs ofCanonical fallback false c1 c2 hext seed
            transcriptSqueezeMaxAttempts (evalExpandArrayDecided modLimbs c1 seed initCtr n).2 hdec
          rw [hCtrEq] at hStepEq
          exact ⟨hStepDec, by rw [hStepEq]⟩

lemma evalExpandDigest_zero_eq_spartanDecodeSeed {F : Type}
    (modLimbs : Limbs4) (ofCanonical : Limbs4 → F) (fallback : F)
    (nonZero : Bool) (cF : Sha256ROSpec.QueryCache) (seed : Digest32) :
    evalExpandDigest modLimbs ofCanonical fallback nonZero cF seed 0 transcriptSqueezeMaxAttempts =
      spartanDecodeSeed modLimbs ofCanonical fallback nonZero cF seed := by
  dsimp only [evalExpandDigest, spartanDecodeSeed, spartanExpandKeys]
  rw [List.map_map]
  have hfn : (fun i : Nat => (cF (encodeExpandQueryBytes transcriptExpandDomainTag seed (0 + i.toUInt64))).getD default) =
      ((fun q => (cF q).getD default) ∘ fun i : Nat => encodeExpandQueryBytes transcriptExpandDomainTag seed i.toUInt64) := by
    funext i; dsimp only [Function.comp_apply]; rw [UInt64.zero_add]
  rw [hfn]

/-- `detEval` of `withForkLog (romSampleFromBase ...)` matches `parseExpandSlot`,
`evalExpandDigest`, `evalExpandStep`, and `spartanKeysDecided` on any final state extending the result. -/
lemma detEval_withForkLog_romSampleFromBase {F : Type}
    (modLimbs : Limbs4) (ofCanonical : Limbs4 → F) (fallback : F)
    (nonZero : Bool) (seed : Digest32) (ω : List Digest32) :
    ∀ (m : Nat) (ctr : UInt64)
      (c cF : Sha256ROSpec.QueryCache) (b bF : ByteArray → Option Nat)
      (r : Array Digest32) (ans : List Digest32),
      DetStateInv ω c b r →
      let res := detEval (fun _ d => d) default ω
        (withForkLog (romSampleFromBase modLimbs ofCanonical fallback nonZero
          transcriptExpandDomainTag seed ctr m)) c b r
      FinalExtends ω res.2.1 res.2.2.1 res.2.2.2 cF bF ans →
      (∀ rest : List Nat,
        parseExpandSlot modLimbs ofCanonical fallback nonZero ans m
          (res.1.2.filterMap bF ++ rest) = some (res.1.1.1, rest)) ∧
      (∀ q ∈ res.1.2, isExpandQuery q = true) ∧
      (ctr.toNat + m < UInt64.size →
        ctr.toNat ≤ res.1.1.2.toNat ∧ res.1.1.2.toNat ≤ ctr.toNat + m) ∧
      res.1.1.1 = evalExpandDigest modLimbs ofCanonical fallback nonZero cF seed ctr m ∧
      (∀ c' : Sha256ROSpec.QueryCache, (∀ q' ∈ res.1.2, c' q' = cF q') →
        spartanKeysDecided modLimbs nonZero c'
          ((List.range m).map fun i => encodeExpandQueryBytes transcriptExpandDomainTag seed (ctr + i.toUInt64)) = true) ∧
      (let stp := evalExpandStep modLimbs ofCanonical fallback nonZero cF seed ctr m
       stp.1 = res.1.1.1 ∧ stp.2.1 = res.1.1.2 ∧
       (stp.2.2 = true → ∀ i < m, ∃ d,
         cF (encodeExpandQueryBytes transcriptExpandDomainTag seed (ctr + i.toUInt64)) = some d ∧
         digestAccepted modLimbs nonZero d = false))
  | 0, ctr, c, cF, b, bF, r, ans, _, _ => by
      simp [romSampleFromBase, withForkLog_pure, detEval_pure, parseExpandSlot, evalExpandDigest,
        firstAcceptedDigest, spartanKeysDecided, evalExpandStep]
  | m + 1, ctr, c, cF, b, bF, r, ans, hinv, hext => by
      let q := encodeExpandQueryBytes transcriptExpandDomainTag seed ctr
      have hbody :
          romSampleFromBase modLimbs ofCanonical fallback nonZero transcriptExpandDomainTag seed ctr (m + 1) =
          (liftM (Sha256ROSpec.query q) >>= fun d =>
            if digestAccepted modLimbs nonZero d then
              pure (digestToField ofCanonical d, ctr + 1)
            else
              romSampleFromBase modLimbs ofCanonical fallback nonZero transcriptExpandDomainTag seed (ctr + 1) m) := by
        rfl
      have hwf_step : ∀ (d : Digest32) (c1 : Sha256ROSpec.QueryCache) (b1 : ByteArray → Option Nat)
          (r1 : Array Digest32) (jq : Nat),
          DetStateInv ω c1 b1 r1 →
          c1 q = some d → b1 q = some jq → jq < r1.size → d = ω.getD jq default →
          let k := fun d => if digestAccepted modLimbs nonZero d then
              pure (digestToField ofCanonical d, ctr + 1)
            else
              romSampleFromBase modLimbs ofCanonical fallback nonZero transcriptExpandDomainTag seed (ctr + 1) m
          let resK := detEval (fun _ d => d) default ω (withForkLog (k d)) c1 b1 r1
          FinalExtends ω resK.2.1 resK.2.2.1 resK.2.2.2 cF bF ans →
          (∀ rest : List Nat,
            parseExpandSlot modLimbs ofCanonical fallback nonZero ans (m + 1)
              ((q :: resK.1.2).filterMap bF ++ rest) = some (resK.1.1.1, rest)) ∧
          (∀ q' ∈ q :: resK.1.2, isExpandQuery q' = true) ∧
          (ctr.toNat + (m + 1) < UInt64.size →
            ctr.toNat ≤ resK.1.1.2.toNat ∧ resK.1.1.2.toNat ≤ ctr.toNat + (m + 1)) ∧
          resK.1.1.1 = evalExpandDigest modLimbs ofCanonical fallback nonZero cF seed ctr (m + 1) ∧
          (∀ c' : Sha256ROSpec.QueryCache, (∀ q' ∈ q :: resK.1.2, c' q' = cF q') →
            spartanKeysDecided modLimbs nonZero c'
              ((List.range (m + 1)).map fun i => encodeExpandQueryBytes transcriptExpandDomainTag seed (ctr + i.toUInt64)) = true) ∧
          (let stp := evalExpandStep modLimbs ofCanonical fallback nonZero cF seed ctr (m + 1)
           stp.1 = resK.1.1.1 ∧ stp.2.1 = resK.1.1.2 ∧
           (stp.2.2 = true → ∀ i < m + 1, ∃ d',
             cF (encodeExpandQueryBytes transcriptExpandDomainTag seed (ctr + i.toUInt64)) = some d' ∧
             digestAccepted modLimbs nonZero d' = false)) := by
        intro d c1 b1 r1 jq hinv1 hc1 hb1 hjlt hd_eq k resK hextK
        have hstK := detEval_state_inv ω (withForkLog (k d)) c1 b1 r1 hinv1
        have hbfq : bF q = some jq := hextK.birth_ext q jq (hstK.2.2.1 q jq hb1)
        have hcfq : cF q = some d := hextK.cache_ext q d (hstK.2.2.2 q d hc1)
        have hjlt_ans : jq < ans.length := lt_of_lt_of_le (lt_of_lt_of_le hjlt hstK.2.1) hextK.len_le
        have hans_q : ans.getD jq default = d := (hextK.ans_eq jq hjlt_ans).trans hd_eq.symm
        have hkeys_eq : ((List.range (m + 1)).map fun i =>
              encodeExpandQueryBytes transcriptExpandDomainTag seed (ctr + i.toUInt64)) =
            q :: ((List.range m).map fun i =>
              encodeExpandQueryBytes transcriptExpandDomainTag seed ((ctr + 1) + i.toUInt64)) := by
          rw [List.range_succ_eq_map, List.map_cons, List.map_map]
          congr 1
          · rw [uInt64_add_zero_nat]
          · refine List.map_congr_left fun i _ => ?_
            rw [Function.comp_apply, uInt64_add_succ_nat]
        have hrange_eq : ((List.range (m + 1)).map fun i =>
              (cF (encodeExpandQueryBytes transcriptExpandDomainTag seed (ctr + i.toUInt64))).getD default) =
            d :: ((List.range m).map fun i =>
              (cF (encodeExpandQueryBytes transcriptExpandDomainTag seed ((ctr + 1) + i.toUInt64))).getD default) := by
          rw [List.range_succ_eq_map, List.map_cons, List.map_map]
          congr 1
          · rw [uInt64_add_zero_nat]; exact congrArg (Option.getD · default) hcfq
          · refine List.map_congr_left fun i _ => ?_
            rw [Function.comp_apply, uInt64_add_succ_nat]
        have hctr1 : ctr.toNat + (m + 1) < UInt64.size → (ctr + 1).toNat = ctr.toNat + 1 := fun hlt => by
          have h1 : (1 : UInt64).toNat = 1 := rfl
          have hlt1 : ctr.toNat + 1 < UInt64.size := by omega
          have hadd : (ctr + 1).toNat = (ctr.toNat + 1) % UInt64.size := by
            rw [UInt64.toNat_add, h1]
          rw [hadd, Nat.mod_eq_of_lt hlt1]
        by_cases hacc : digestAccepted modLimbs nonZero d = true
        · have hresK : resK = (((digestToField ofCanonical d, ctr + 1), []), c1, b1, r1) := by
            simp [resK, k, hacc, withForkLog_pure, detEval_pure]
          refine ⟨fun rest => ?_, fun q' hq' => ?_, fun hlt => ?_, ?_, fun c' hc' => ?_, ?_⟩
          · simp only [hresK, List.filterMap_cons, hbfq, List.filterMap_nil, List.cons_append,
              List.nil_append, parseExpandSlot, hans_q, hacc, ↓reduceIte, digestToField]
          · rw [hresK] at hq'; simp only [List.mem_singleton] at hq'; subst hq'
            exact isExpandQuery_encodeExpandQueryBytes seed ctr
          · rw [hresK]; simp only [hctr1 hlt]; omega
          · rw [hresK]; dsimp only [evalExpandDigest]; rw [hrange_eq]; simp [firstAcceptedDigest, hacc]
          · rw [hkeys_eq]
            have hc'q : c' q = some d := (hc' q (by simp)).trans hcfq
            simp [spartanKeysDecided, hc'q, hacc]
          · dsimp only [evalExpandStep]
            have hcfq' : cF (encodeExpandQueryBytes transcriptExpandDomainTag seed ctr) = some d := hcfq
            simp [hcfq', hacc, hresK]
        · have haccF : digestAccepted modLimbs nonZero d = false := Bool.eq_false_iff.mpr hacc
          have hkd : k d = romSampleFromBase modLimbs ofCanonical fallback nonZero
              transcriptExpandDomainTag seed (ctr + 1) m := by simp [k, haccF]
          have hresK_eq : resK = detEval (fun _ d => d) default ω
              (withForkLog (romSampleFromBase modLimbs ofCanonical fallback nonZero
                transcriptExpandDomainTag seed (ctr + 1) m)) c1 b1 r1 := by
            simp [resK, hkd]
          have ih := detEval_withForkLog_romSampleFromBase modLimbs ofCanonical fallback nonZero seed ω
            m (ctr + 1) c1 cF b1 bF r1 ans hinv1 (hresK_eq ▸ hextK)
          refine ⟨fun rest => ?_, fun q' hq' => ?_, fun hlt => ?_, ?_, fun c' hc' => ?_, ?_⟩
          · simp only [List.filterMap_cons, hbfq, List.cons_append, parseExpandSlot, hans_q, haccF,
              Bool.false_eq_true, ↓reduceIte]
            rw [hresK_eq]; exact ih.1 rest
          · rcases List.mem_cons.mp hq' with rfl | hm
            · exact isExpandQuery_encodeExpandQueryBytes seed ctr
            · rw [hresK_eq] at hm; exact ih.2.1 q' hm
          · have hc1 := hctr1 hlt
            have hrec := ih.2.2.1 (by omega)
            rw [hresK_eq]; omega
          · dsimp only [evalExpandDigest]
            rw [hrange_eq, firstAcceptedDigest, haccF]
            simp only [Bool.false_eq_true, ↓reduceIte]
            rw [hresK_eq]; exact ih.2.2.2.1
          · rw [hkeys_eq]
            have hc'q : c' q = some d := (hc' q (by simp)).trans hcfq
            simp only [spartanKeysDecided, hc'q, haccF, Bool.false_eq_true, ↓reduceIte]
            exact ih.2.2.2.2.1 c' fun q' hq' => hc' q' (List.mem_cons_of_mem _ (hresK_eq ▸ hq'))
          · dsimp only [evalExpandStep]
            have hcfq' : cF (encodeExpandQueryBytes transcriptExpandDomainTag seed ctr) = some d := hcfq
            simp only [hcfq', Option.getD_some, haccF, Bool.false_eq_true, ↓reduceIte]
            refine ⟨ih.2.2.2.2.2.1.trans (congrArg (fun x => x.1.1.1) hresK_eq.symm),
              ih.2.2.2.2.2.2.1.trans (congrArg (fun x => x.1.1.2) hresK_eq.symm), fun hfb i hi => ?_⟩
            cases i with
            | zero =>
                rw [uInt64_add_zero_nat]
                exact ⟨d, hcfq', haccF⟩
            | succ i' =>
                rw [uInt64_add_succ_nat]
                exact ih.2.2.2.2.2.2.2 hfb i' (by omega)
      -- Now evaluate the single query `q`
      rw [hbody, withForkLog_query_bind, detEval_query_bind] at hext ⊢
      cases hq : c q with
      | some d =>
          simp only [hq, detEval_bind, detEval_pure] at hext ⊢
          have hbq_ne : b q ≠ none := fun hnone => by
            have := (hinv.cbInv q).1.mpr hnone; rw [hq] at this; cases this
          cases hb0 : b q with
          | none => exact absurd hb0 hbq_ne
          | some jq =>
              exact hwf_step d c b r jq hinv hq hb0 (hinv.birth_lt q jq hb0)
                ((hinv.cbInv q).2 d jq hq hb0) hext
      | none =>
          simp only [hq, detEval_bind, detEval_pure] at hext ⊢
          exact hwf_step (ω.getD r.size default) _ _ _ r.size
            (detStateInv_step ω hinv hq) (by simp) (by simp) (by rw [Array.size_push]; omega) rfl hext

lemma detEval_withForkLog_squeezeWith {F : Type}
    (modLimbs : Limbs4) (ofCanonical : Limbs4 → F) (fallback : F)
    (nonZero : Bool) (tr : ROTranscript) (label : String) (ω : List Digest32)
    (c cF : Sha256ROSpec.QueryCache) (b bF : ByteArray → Option Nat)
    (r : Array Digest32) (ans : List Digest32)
    (hinv : DetStateInv ω c b r) :
    let res := detEval (fun _ d => d) default ω
      (withForkLog (ROTranscript.squeezeWith modLimbs ofCanonical fallback nonZero tr label)) c b r
    FinalExtends ω res.2.1 res.2.2.1 res.2.2.2 cF bF ans →
    let q_r := tr.buf ++ encodeFramedHeaderBytes transcriptTagRatchet label
    ∃ b_r : Nat,
      res.2.2.1 q_r = some b_r ∧ b_r < res.2.2.2.size ∧
      res.1.1.2.buf = transcriptRatchetDomainTag.toUTF8 ++ (ω.getD b_r default).toByteArray ∧
      (∀ rest : List Nat,
        parseSqueezeSlot modLimbs ofCanonical fallback nonZero ans
          (res.1.2.filterMap bF ++ rest) = some (b_r, res.1.1.1, rest)) ∧
      (res.1.1.1 = evalExpandDigest modLimbs ofCanonical fallback nonZero cF
        (ω.getD b_r default) 0 transcriptSqueezeMaxAttempts ∧
        (∀ c' : Sha256ROSpec.QueryCache, (∀ q' ∈ res.1.2, c' q' = cF q') →
          spartanSeedDecided modLimbs nonZero c' (ω.getD b_r default) = true)) ∧
      (∃ qsExp, res.1.2 = q_r :: qsExp ∧ ∀ q ∈ qsExp, isExpandQuery q = true) := by
  intro res hext q_r
  have hsq : ROTranscript.squeezeWith modLimbs ofCanonical fallback nonZero tr label =
      (liftM (Sha256ROSpec.query q_r) >>= fun d => do
        let (x, _) ← romSampleFromBase modLimbs ofCanonical fallback nonZero
          transcriptExpandDomainTag d 0 transcriptSqueezeMaxAttempts
        pure (x, ROTranscript.mk (transcriptRatchetDomainTag.toUTF8 ++ d.toByteArray))) := by
    dsimp only [ROTranscript.squeezeWith, ROTranscript.ratchet, q_r]
    simp only [bind_assoc, pure_bind]
  have hcont : ∀ (d : Digest32) (c1 : Sha256ROSpec.QueryCache) (b1 : ByteArray → Option Nat)
      (r1 : Array Digest32) (b_r : Nat),
      DetStateInv ω c1 b1 r1 →
      b1 q_r = some b_r → b_r < r1.size → d = ω.getD b_r default →
      let k := fun d => do
        let (x, _) ← romSampleFromBase modLimbs ofCanonical fallback nonZero
          transcriptExpandDomainTag d 0 transcriptSqueezeMaxAttempts
        pure (x, ROTranscript.mk (transcriptRatchetDomainTag.toUTF8 ++ d.toByteArray))
      let resK := detEval (fun _ d => d) default ω (withForkLog (k d)) c1 b1 r1
      FinalExtends ω resK.2.1 resK.2.2.1 resK.2.2.2 cF bF ans →
      ∃ b_r' : Nat,
        resK.2.2.1 q_r = some b_r' ∧ b_r' < resK.2.2.2.size ∧
        resK.1.1.2.buf = transcriptRatchetDomainTag.toUTF8 ++ (ω.getD b_r' default).toByteArray ∧
        (∀ rest : List Nat,
          parseSqueezeSlot modLimbs ofCanonical fallback nonZero ans
            ((q_r :: resK.1.2).filterMap bF ++ rest) = some (b_r', resK.1.1.1, rest)) ∧
        (resK.1.1.1 = evalExpandDigest modLimbs ofCanonical fallback nonZero cF
          (ω.getD b_r' default) 0 transcriptSqueezeMaxAttempts ∧
          (∀ c' : Sha256ROSpec.QueryCache, (∀ q' ∈ q_r :: resK.1.2, c' q' = cF q') →
            spartanSeedDecided modLimbs nonZero c' (ω.getD b_r' default) = true)) ∧
        (∃ qsExp, q_r :: resK.1.2 = q_r :: qsExp ∧ ∀ q ∈ qsExp, isExpandQuery q = true) := by
    intro d c1 b1 r1 b_r hinv1 hb1 hlt1 hd_eq k resK hextK
    set rS := detEval (fun _ d => d) default ω
      (withForkLog (romSampleFromBase modLimbs ofCanonical fallback nonZero
        transcriptExpandDomainTag d 0 transcriptSqueezeMaxAttempts)) c1 b1 r1
    have hKeq : resK =
        (((rS.1.1.1, ROTranscript.mk (transcriptRatchetDomainTag.toUTF8 ++ d.toByteArray)), rS.1.2), rS.2) := by
      dsimp only [resK, k]
      rw [detEval_withForkLog_bind]
      simp [rS, withForkLog_pure, detEval_pure]
    have hstS := detEval_state_inv ω
      (withForkLog (romSampleFromBase modLimbs ofCanonical fallback nonZero
        transcriptExpandDomainTag d 0 transcriptSqueezeMaxAttempts)) c1 b1 r1 hinv1
    have hhextS : FinalExtends ω rS.2.1 rS.2.2.1 rS.2.2.2 cF bF ans := by
      rw [hKeq] at hextK; exact hextK
    have hSpec := detEval_withForkLog_romSampleFromBase modLimbs ofCanonical fallback nonZero d ω
      transcriptSqueezeMaxAttempts 0 c1 cF b1 bF r1 ans hinv1 hhextS
    have hbr_end : rS.2.2.1 q_r = some b_r := hstS.2.2.1 q_r b_r hb1
    have hbf_q : bF q_r = some b_r := hhextS.birth_ext q_r b_r hbr_end
    refine ⟨b_r, ?_, ?_, ?_, fun rest => ?_, ?_, ⟨rS.1.2, ?_, hSpec.2.1⟩⟩
    · rw [hKeq]; exact hbr_end
    · rw [hKeq]; exact lt_of_lt_of_le hlt1 hstS.2.1
    · rw [hKeq, hd_eq]
    · rw [hKeq]
      simp only [List.filterMap_cons, hbf_q, List.cons_append, parseSqueezeSlot]
      rw [hSpec.1 rest]; rfl
    · rw [hKeq, ← hd_eq]
      refine ⟨hSpec.2.2.2.1, fun c' hc' => ?_⟩
      have hkeys : ((List.range transcriptSqueezeMaxAttempts).map fun i =>
          encodeExpandQueryBytes transcriptExpandDomainTag d (0 + i.toUInt64)) = spartanExpandKeys d := by
        dsimp only [spartanExpandKeys]
        exact List.map_congr_left fun i _ => by rw [UInt64.zero_add]
      dsimp only [spartanSeedDecided]
      rw [← hkeys]
      exact hSpec.2.2.2.2.1 c' fun q' hq' => hc' q' (List.mem_cons_of_mem _ hq')
    · exact congrArg (q_r :: ·) (congrArg (fun x => x.1.2) hKeq)
  dsimp only [res] at hext ⊢
  rw [hsq, withForkLog_query_bind, detEval_query_bind] at hext ⊢
  cases hq : c q_r with
  | some d =>
      simp only [hq, detEval_bind, detEval_pure] at hext ⊢
      have hbq_ne : b q_r ≠ none := fun hnone => by
        have := (hinv.cbInv q_r).1.mpr hnone; rw [hq] at this; cases this
      cases hb0 : b q_r with
      | none => exact absurd hb0 hbq_ne
      | some b_r =>
          exact hcont d c b r b_r hinv hb0 (hinv.birth_lt q_r b_r hb0)
            ((hinv.cbInv q_r).2 d b_r hq hb0) hext
  | none =>
      simp only [hq, detEval_bind, detEval_pure] at hext ⊢
      exact hcont (ω.getD r.size default) _ _ _ r.size
        (detStateInv_step ω hinv hq) (by simp) (by rw [Array.size_push]; omega) rfl hext

lemma detEval_withForkLog_romSampleArrayFromBase {F : Type}
    (modLimbs : Limbs4) (ofCanonical : Limbs4 → F) (fallback : F)
    (seed : Digest32) (ω : List Digest32) :
    ∀ (n : Nat) (initCtr : UInt64)
      (c cF : Sha256ROSpec.QueryCache) (b bF : ByteArray → Option Nat)
      (r : Array Digest32) (ans : List Digest32),
      DetStateInv ω c b r →
      let res := detEval (fun _ d => d) default ω
        (withForkLog (romSampleArrayFromBase modLimbs ofCanonical fallback
          transcriptExpandDomainTag seed initCtr n)) c b r
      FinalExtends ω res.2.1 res.2.2.1 res.2.2.2 cF bF ans →
      (∀ rest : List Nat,
        parseSqueezeArrayLoop modLimbs ofCanonical fallback ans n
          (res.1.2.filterMap bF ++ rest) = some (res.1.1.1, rest)) ∧
      res.1.1.1.size = n ∧
      (∀ q ∈ res.1.2, isExpandQuery q = true) ∧
      (initCtr.toNat + n * transcriptSqueezeMaxAttempts < UInt64.size →
        initCtr.toNat ≤ res.1.1.2.toNat ∧
        res.1.1.2.toNat ≤ initCtr.toNat + n * transcriptSqueezeMaxAttempts) ∧
      (let arr := evalExpandArray modLimbs ofCanonical fallback cF seed initCtr n
       arr.1 = res.1.1.1 ∧ arr.2.1 = res.1.1.2 ∧
       evalExpandArrayDecided modLimbs cF seed initCtr n = (true, res.1.1.2) ∧
       (initCtr.toNat + n * transcriptSqueezeMaxAttempts < UInt64.size →
        arr.2.2 = true →
        ∃ ctr0 : UInt64,
          initCtr.toNat ≤ ctr0.toNat ∧
          ctr0.toNat + transcriptSqueezeMaxAttempts ≤ initCtr.toNat + n * transcriptSqueezeMaxAttempts ∧
          ∀ i < transcriptSqueezeMaxAttempts, ∃ d,
            cF (encodeExpandQueryBytes transcriptExpandDomainTag seed (ctr0 + i.toUInt64)) = some d ∧
            digestAccepted modLimbs false d = false))
  | 0, initCtr, _, _, _, _, _, _, _, _ => by
      dsimp only [romSampleArrayFromBase, withForkLog_pure, detEval_pure, parseSqueezeArrayLoop,
        evalExpandArray, evalExpandArrayDecided]
      simp
  | n + 1, initCtr, c, cF, b, bF, r, ans, hinv, hext => by
      set r1 := detEval (fun _ d => d) default ω
        (withForkLog (romSampleArrayFromBase modLimbs ofCanonical fallback
          transcriptExpandDomainTag seed initCtr n)) c b r
      set r2 := detEval (fun _ d => d) default ω
        (withForkLog (romSampleFromBase modLimbs ofCanonical fallback false
          transcriptExpandDomainTag seed r1.1.1.2 transcriptSqueezeMaxAttempts))
        r1.2.1 r1.2.2.1 r1.2.2.2
      have hres_eq : detEval (fun _ d => d) default ω
          (withForkLog (romSampleArrayFromBase modLimbs ofCanonical fallback
            transcriptExpandDomainTag seed initCtr (n + 1))) c b r =
          (((r1.1.1.1.push r2.1.1.1, r2.1.1.2), r1.1.2 ++ r2.1.2), r2.2) := by
        dsimp only [romSampleArrayFromBase]
        rw [detEval_withForkLog_bind]
        dsimp only [r1]
        rw [detEval_withForkLog_bind]
        simp [r1, r2, withForkLog_pure, detEval_pure]
      have hst1 := detEval_state_inv ω
        (withForkLog (romSampleArrayFromBase modLimbs ofCanonical fallback
          transcriptExpandDomainTag seed initCtr n)) c b r hinv
      have hst2 := detEval_state_inv ω
        (withForkLog (romSampleFromBase modLimbs ofCanonical fallback false
          transcriptExpandDomainTag seed r1.1.1.2 transcriptSqueezeMaxAttempts))
        r1.2.1 r1.2.2.1 r1.2.2.2 hst1.1
      have hext2 : FinalExtends ω r2.2.1 r2.2.2.1 r2.2.2.2 cF bF ans := by
        rw [hres_eq] at hext; exact hext
      have hext1 : FinalExtends ω r1.2.1 r1.2.2.1 r1.2.2.2 cF bF ans :=
        finalExtends_trans hst2.2.2.1 hst2.2.2.2 hst2.2.1 hext2
      have ih1 := detEval_withForkLog_romSampleArrayFromBase modLimbs ofCanonical fallback seed ω
        n initCtr c cF b bF r ans hinv hext1
      have ih2 := detEval_withForkLog_romSampleFromBase modLimbs ofCanonical fallback false seed ω
        transcriptSqueezeMaxAttempts r1.1.1.2 r1.2.1 cF r1.2.2.1 bF r1.2.2.2 ans hst1.1 hext2
      change (∀ rest : List Nat,
        parseSqueezeArrayLoop modLimbs ofCanonical fallback ans (n + 1)
          ((detEval (fun _ d => d) default ω
            (withForkLog (romSampleArrayFromBase modLimbs ofCanonical fallback
              transcriptExpandDomainTag seed initCtr (n + 1))) c b r).1.2.filterMap bF ++ rest) =
          some ((detEval (fun _ d => d) default ω
            (withForkLog (romSampleArrayFromBase modLimbs ofCanonical fallback
              transcriptExpandDomainTag seed initCtr (n + 1))) c b r).1.1.1, rest)) ∧ _
      rw [hres_eq]
      refine ⟨fun rest => ?_, ?_, fun q hq => ?_, fun hlt => ?_, ?_⟩
      · simp only [List.filterMap_append, List.append_assoc, parseSqueezeArrayLoop]
        rw [ih1.1 (r2.1.2.filterMap bF ++ rest)]
        simp only [bind, Option.bind_some]
        rw [ih2.1 rest]
        rfl
      · simp only [Array.size_push]; exact congrArg (· + 1) ih1.2.1
      · rcases List.mem_append.mp hq with h1 | h2
        · exact ih1.2.2.1 q h1
        · exact ih2.2.1 q h2
      · have hmul : (n + 1) * transcriptSqueezeMaxAttempts =
            n * transcriptSqueezeMaxAttempts + transcriptSqueezeMaxAttempts := Nat.succ_mul _ _
        have h1 : initCtr.toNat ≤ r1.1.1.2.toNat ∧
            r1.1.1.2.toNat ≤ initCtr.toNat + n * transcriptSqueezeMaxAttempts := ih1.2.2.2.1 (by omega)
        have h2 : r1.1.1.2.toNat ≤ r2.1.1.2.toNat ∧
            r2.1.1.2.toNat ≤ r1.1.1.2.toNat + transcriptSqueezeMaxAttempts := ih2.2.2.1 (by omega)
        dsimp only
        exact ⟨le_trans h1.1 h2.1, by omega⟩
      · dsimp only [evalExpandArray, evalExpandArrayDecided]
        have h1a := ih1.2.2.2.2
        have h2a := ih2.2.2.2.2.2
        dsimp only at h1a h2a
        rw [h1a.2.1, h1a.1, h2a.1, h2a.2.1, h1a.2.2.1]
        dsimp only [↓reduceIte]
        have hStepDec := evalExpandStepDecided_of_spartanKeysDecided modLimbs ofCanonical fallback false cF seed
          transcriptSqueezeMaxAttempts r1.1.1.2 (ih2.2.2.2.2.1 cF fun _ _ => rfl)
        rw [h2a.2.1] at hStepDec
        refine ⟨rfl, rfl, hStepDec, fun hlt hfb => ?_⟩
        have hmul : (n + 1) * transcriptSqueezeMaxAttempts =
            n * transcriptSqueezeMaxAttempts + transcriptSqueezeMaxAttempts := Nat.succ_mul _ _
        rcases Bool.or_eq_true_iff.mp hfb with hfb1 | hfb2
        · obtain ⟨ctr0, hle1, hle2, hall⟩ := h1a.2.2.2 (by omega) hfb1
          exact ⟨ctr0, hle1, by omega, hall⟩
        · have h1 : initCtr.toNat ≤ r1.1.1.2.toNat ∧
              r1.1.1.2.toNat ≤ initCtr.toNat + n * transcriptSqueezeMaxAttempts := ih1.2.2.2.1 (by omega)
          exact ⟨r1.1.1.2, h1.1, by omega, h2a.2.2 hfb2⟩

lemma detEval_withForkLog_squeezeArrayWith {F : Type}
    (modLimbs : Limbs4) (ofCanonical : Limbs4 → F) (fallback : F)
    (tr : ROTranscript) (label : String) (n : Nat) (ω : List Digest32)
    (c cF : Sha256ROSpec.QueryCache) (b bF : ByteArray → Option Nat)
    (r : Array Digest32) (ans : List Digest32)
    (hinv : DetStateInv ω c b r) :
    let res := detEval (fun _ d => d) default ω
      (withForkLog (ROTranscript.squeezeArrayWith modLimbs ofCanonical fallback tr label n)) c b r
    FinalExtends ω res.2.1 res.2.2.1 res.2.2.2 cF bF ans →
    let q_r := tr.buf ++ encodeFramedHeaderBytes transcriptTagRatchet label
    ∃ b_r : Nat,
      res.2.2.1 q_r = some b_r ∧ b_r < res.2.2.2.size ∧
      (res.1.1.1.size = n ∧
        let arr := evalExpandArray modLimbs ofCanonical fallback cF (ω.getD b_r default) 0 n
        arr.1 = res.1.1.1 ∧
        (evalExpandArrayDecided modLimbs cF (ω.getD b_r default) 0 n).1 = true ∧
        (n * transcriptSqueezeMaxAttempts < UInt64.size →
          arr.2.2 = true →
          ∃ ctr0 : UInt64,
            ctr0.toNat + transcriptSqueezeMaxAttempts ≤ n * transcriptSqueezeMaxAttempts ∧
            ∀ i < transcriptSqueezeMaxAttempts, ∃ d,
              cF (encodeExpandQueryBytes transcriptExpandDomainTag (ω.getD b_r default) (ctr0 + i.toUInt64)) = some d ∧
              digestAccepted modLimbs false d = false)) ∧
      res.1.1.2.buf = transcriptRatchetDomainTag.toUTF8 ++ (ω.getD b_r default).toByteArray ∧
      (∀ rest : List Nat,
        parseSqueezeArraySlot modLimbs ofCanonical fallback ans n
          (res.1.2.filterMap bF ++ rest) = some (b_r, res.1.1.1, rest)) ∧
      (∃ qsExp, res.1.2 = q_r :: qsExp ∧ ∀ q ∈ qsExp, isExpandQuery q = true) := by
  intro res hext q_r
  have hsq : ROTranscript.squeezeArrayWith modLimbs ofCanonical fallback tr label n =
      (liftM (Sha256ROSpec.query q_r) >>= fun d => do
        let (xs, _) ← romSampleArrayFromBase modLimbs ofCanonical fallback
          transcriptExpandDomainTag d 0 n
        pure (xs, ROTranscript.mk (transcriptRatchetDomainTag.toUTF8 ++ d.toByteArray))) := by
    dsimp only [ROTranscript.squeezeArrayWith, ROTranscript.ratchet, q_r]
    simp only [bind_assoc, pure_bind]
  have hcont : ∀ (d : Digest32) (c1 : Sha256ROSpec.QueryCache) (b1 : ByteArray → Option Nat)
      (r1 : Array Digest32) (b_r : Nat),
      DetStateInv ω c1 b1 r1 →
      b1 q_r = some b_r → b_r < r1.size → d = ω.getD b_r default →
      let k := fun d => do
        let (xs, _) ← romSampleArrayFromBase modLimbs ofCanonical fallback
          transcriptExpandDomainTag d 0 n
        pure (xs, ROTranscript.mk (transcriptRatchetDomainTag.toUTF8 ++ d.toByteArray))
      let resK := detEval (fun _ d => d) default ω (withForkLog (k d)) c1 b1 r1
      FinalExtends ω resK.2.1 resK.2.2.1 resK.2.2.2 cF bF ans →
      ∃ b_r' : Nat,
        resK.2.2.1 q_r = some b_r' ∧ b_r' < resK.2.2.2.size ∧
        (resK.1.1.1.size = n ∧
          let arr := evalExpandArray modLimbs ofCanonical fallback cF (ω.getD b_r' default) 0 n
          arr.1 = resK.1.1.1 ∧
          (evalExpandArrayDecided modLimbs cF (ω.getD b_r' default) 0 n).1 = true ∧
          (n * transcriptSqueezeMaxAttempts < UInt64.size →
            arr.2.2 = true →
            ∃ ctr0 : UInt64,
              ctr0.toNat + transcriptSqueezeMaxAttempts ≤ n * transcriptSqueezeMaxAttempts ∧
              ∀ i < transcriptSqueezeMaxAttempts, ∃ d',
                cF (encodeExpandQueryBytes transcriptExpandDomainTag (ω.getD b_r' default) (ctr0 + i.toUInt64)) = some d' ∧
                digestAccepted modLimbs false d' = false)) ∧
        resK.1.1.2.buf = transcriptRatchetDomainTag.toUTF8 ++ (ω.getD b_r' default).toByteArray ∧
        (∀ rest : List Nat,
          parseSqueezeArraySlot modLimbs ofCanonical fallback ans n
            ((q_r :: resK.1.2).filterMap bF ++ rest) = some (b_r', resK.1.1.1, rest)) ∧
        (∃ qsExp, q_r :: resK.1.2 = q_r :: qsExp ∧ ∀ q ∈ qsExp, isExpandQuery q = true) := by
    intro d c1 b1 r1 b_r hinv1 hb1 hlt1 hd_eq k resK hextK
    set rS := detEval (fun _ d => d) default ω
      (withForkLog (romSampleArrayFromBase modLimbs ofCanonical fallback
        transcriptExpandDomainTag d 0 n)) c1 b1 r1
    have hKeq : resK =
        (((rS.1.1.1, ROTranscript.mk (transcriptRatchetDomainTag.toUTF8 ++ d.toByteArray)), rS.1.2), rS.2) := by
      dsimp only [resK, k]
      rw [detEval_withForkLog_bind]
      simp [rS, withForkLog_pure, detEval_pure]
    have hstS := detEval_state_inv ω
      (withForkLog (romSampleArrayFromBase modLimbs ofCanonical fallback
        transcriptExpandDomainTag d 0 n)) c1 b1 r1 hinv1
    have hhextS : FinalExtends ω rS.2.1 rS.2.2.1 rS.2.2.2 cF bF ans := by
      rw [hKeq] at hextK; exact hextK
    have hSpec := detEval_withForkLog_romSampleArrayFromBase modLimbs ofCanonical fallback d ω
      n 0 c1 cF b1 bF r1 ans hinv1 hhextS
    have hbr_end : rS.2.2.1 q_r = some b_r := hstS.2.2.1 q_r b_r hb1
    have hbf_q : bF q_r = some b_r := hhextS.birth_ext q_r b_r hbr_end
    refine ⟨b_r, ?_, ?_, ?_, ?_, fun rest => ?_, ⟨rS.1.2, ?_, hSpec.2.2.1⟩⟩
    · rw [hKeq]; exact hbr_end
    · rw [hKeq]; exact lt_of_lt_of_le hlt1 hstS.2.1
    · rw [hKeq, ← hd_eq]
      refine ⟨hSpec.2.1, hSpec.2.2.2.2.1, by rw [hSpec.2.2.2.2.2.2.1], fun hlt hfb => ?_⟩
      obtain ⟨ctr0, _, hle2, hall⟩ := hSpec.2.2.2.2.2.2.2 (by simpa using hlt) hfb
      exact ⟨ctr0, by simpa using hle2, hall⟩
    · rw [hKeq, hd_eq]
    · rw [hKeq]
      simp only [List.filterMap_cons, hbf_q, List.cons_append, parseSqueezeArraySlot]
      rw [hSpec.1 rest]; rfl
    · rw [hKeq]
  dsimp only [res] at hext ⊢
  rw [hsq, withForkLog_query_bind, detEval_query_bind] at hext ⊢
  cases hq : c q_r with
  | some d =>
      simp only [hq, detEval_bind, detEval_pure] at hext ⊢
      have hbq_ne : b q_r ≠ none := fun hnone => by
        have := (hinv.cbInv q_r).1.mpr hnone; rw [hq] at this; cases this
      cases hb0 : b q_r with
      | none => exact absurd hb0 hbq_ne
      | some b_r =>
          exact hcont d c b r b_r hinv hb0 (hinv.birth_lt q_r b_r hb0)
            ((hinv.cbInv q_r).2 d b_r hq hb0) hext
  | none =>
      simp only [hq, detEval_bind, detEval_pure] at hext ⊢
      exact hcont (ω.getD r.size default) _ _ _ r.size
        (detStateInv_step ω hinv hq) (by simp) (by rw [Array.size_push]; omega) rfl hext

lemma parseSqueezeSeqSlot_cons {F : Type} (modLimbs : Limbs4) (ofCanonical : Limbs4 → F)
    (fallback : F) (nonZero : Bool) (ans : List Digest32) :
    ∀ (n : Nat) (s1 s2 rest : List Nat) (b0 : Nat) (x0 : F) (bs : Array Nat) (xs : Array F),
      (∀ t : List Nat, parseSqueezeSlot modLimbs ofCanonical fallback nonZero ans (s1 ++ t) = some (b0, x0, t)) →
      parseSqueezeSeqSlot modLimbs ofCanonical fallback nonZero ans n s2 = some (bs, xs, rest) →
      parseSqueezeSeqSlot modLimbs ofCanonical fallback nonZero ans (n + 1) (s1 ++ s2) =
        some (#[b0] ++ bs, #[x0] ++ xs, rest)
  | 0, s1, s2, rest, b0, x0, bs, xs, h0, hseq => by
      simp only [parseSqueezeSeqSlot, Option.some.injEq, Prod.mk.injEq] at hseq ⊢
      rcases hseq with ⟨rfl, rfl, rfl⟩
      simp only [bind, Option.bind_some, h0 s2, Array.append_empty]
      rfl
  | n + 1, s1, s2, rest, b0, x0, bs, xs, h0, hseq => by
      dsimp only [parseSqueezeSeqSlot] at hseq
      cases h1 : parseSqueezeSeqSlot modLimbs ofCanonical fallback nonZero ans n s2 with
      | none => simp [h1] at hseq
      | some p1 =>
          rcases p1 with ⟨bs1, xs1, rest1⟩
          simp only [h1, bind, Option.bind_some] at hseq
          cases h2 : parseSqueezeSlot modLimbs ofCanonical fallback nonZero ans rest1 with
          | none => simp [h2] at hseq
          | some p2 =>
              rcases p2 with ⟨bL, xL, rest2⟩
              simp only [h2, Option.bind_some, Option.some.injEq, Prod.mk.injEq] at hseq
              rcases hseq with ⟨rfl, rfl, rfl⟩
              have ih := parseSqueezeSeqSlot_cons modLimbs ofCanonical fallback nonZero ans
                n s1 s2 rest1 b0 x0 bs1 xs1 h0 h1
              conv_lhs => unfold parseSqueezeSeqSlot
              rw [ih]
              simp only [bind, Option.bind_some, h2, Array.push_eq_append, Array.append_assoc]

lemma list_filter_not_expand_of_all_expand {qs : List ByteArray}
    (h : ∀ q ∈ qs, isExpandQuery q = true) :
    qs.filter (fun q => !isExpandQuery q) = [] := by
  induction qs with
  | nil => rfl
  | cons q tl ih =>
      simp only [List.filter_cons, h q (by simp), Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      exact ih fun q' hq' => h q' (by simp [hq'])

lemma isExpandQuery_false_of_ratchetSeedOf {q : ByteArray} {s : Digest32}
    (h : ratchetSeedOf q = some s) : (!isExpandQuery q) = true := by
  unfold ratchetSeedOf at h
  dsimp only at h
  split_ifs at h with hc
  simp only [Bool.and_eq_true] at hc
  exact hc.1.1

lemma ratchetSeedOf_append_ratchet2 (seed : Digest32) (r1 r2 : ByteArray) (lbl : String) :
    ratchetSeedOf (transcriptRatchetDomainTag.toUTF8 ++ seed.toByteArray ++ r1 ++ r2 ++
      encodeFramedHeaderBytes transcriptTagRatchet lbl) = some seed := by
  rw [@ByteArray.append_assoc (transcriptRatchetDomainTag.toUTF8 ++ seed.toByteArray) r1 r2]
  exact ratchetSeedOf_append_ratchet seed (r1 ++ r2) lbl

lemma ratchetSeedOf_append_ratchet3 (seed : Digest32) (r1 r2 r3 : ByteArray) (lbl : String) :
    ratchetSeedOf (transcriptRatchetDomainTag.toUTF8 ++ seed.toByteArray ++ r1 ++ r2 ++ r3 ++
      encodeFramedHeaderBytes transcriptTagRatchet lbl) = some seed := by
  rw [@ByteArray.append_assoc (transcriptRatchetDomainTag.toUTF8 ++ seed.toByteArray) r1 r2]
  exact ratchetSeedOf_append_ratchet2 seed (r1 ++ r2) r3 lbl

lemma ratchetSeedOf_append_ratchet4 (seed : Digest32) (r1 r2 r3 r4 : ByteArray) (lbl : String) :
    ratchetSeedOf (transcriptRatchetDomainTag.toUTF8 ++ seed.toByteArray ++ r1 ++ r2 ++ r3 ++ r4 ++
      encodeFramedHeaderBytes transcriptTagRatchet lbl) = some seed := by
  rw [@ByteArray.append_assoc (transcriptRatchetDomainTag.toUTF8 ++ seed.toByteArray) r1 r2]
  exact ratchetSeedOf_append_ratchet3 seed (r1 ++ r2) r3 r4 lbl

lemma array_singleton_append_getD_zero {α : Type} (x : α) (xs : Array α) (d : α) :
    (#[x] ++ xs).getD 0 d = x := by
  simp [Array.getD]

lemma array_singleton_append_getD_succ {α : Type} (x : α) (xs : Array α) (i : Nat) (d : α) :
    (#[x] ++ xs).getD (i + 1) d = xs.getD i d := by
  by_cases hi : i < xs.size
  · have hlt : i + 1 < (#[x] ++ xs).size := by simp; omega
    rw [ArrayLemmas.array_getD_eq_getElem _ _ _ hlt, ArrayLemmas.array_getD_eq_getElem _ _ _ hi,
      Array.getElem_append_right (by simp)]
    simp
  · have hge : ¬ i + 1 < (#[x] ++ xs).size := by simp; omega
    simp only [Array.getD, hge, hi, ↓reduceDIte]

/-- Recursive characterization of `detEval (withForkLog (romVerifySumcheckRounds ...))`. -/
lemma detEval_withForkLog_romVerifySumcheckRounds
    {F Affine P : Type} [FieldModel F]
    {isOn : Affine → Bool} {trOps : ROTranscriptOps F Affine}
    (hOps : LawfulROTranscriptOps F Affine isOn trOps)
    (encodePoly : P → Array F) (evalPoly : P → F → F → F)
    (label : String) (polys : Array P) (ω : List Digest32) :
    ∀ (rem j : Nat) (_hj : polys.size - j = rem)
      (claim : F) (rsAcc : Array F) (tr : ROTranscript) (sPrev : Digest32) (sufPrev : ByteArray),
      tr.buf = transcriptRatchetDomainTag.toUTF8 ++ sPrev.toByteArray ++ sufPrev →
      ∀ (c cF : Sha256ROSpec.QueryCache) (b bF : ByteArray → Option Nat)
        (r : Array Digest32) (ans : List Digest32),
      DetStateInv ω c b r →
      FinalExtends ω
        (detEval (fun _ d => d) default ω
          (withForkLog (romVerifySumcheckRounds trOps encodePoly evalPoly label polys j claim rsAcc tr))
          c b r).2.1
        (detEval (fun _ d => d) default ω
          (withForkLog (romVerifySumcheckRounds trOps encodePoly evalPoly label polys j claim rsAcc tr))
          c b r).2.2.1
        (detEval (fun _ d => d) default ω
          (withForkLog (romVerifySumcheckRounds trOps encodePoly evalPoly label polys j claim rsAcc tr))
          c b r).2.2.2 cF bF ans →
      let res := detEval (fun _ d => d) default ω
        (withForkLog (romVerifySumcheckRounds trOps encodePoly evalPoly label polys j claim rsAcc tr))
        c b r
      ∃ (bs : Array Nat) (rsNew : Array F) (rQs : List ByteArray) (claims : Fin (rem + 1) → F),
        bs.size = rem ∧ rsNew.size = rem ∧ rQs.length = rem ∧
        res.1.1.1 = rsAcc ++ rsNew ∧
        res.1.1.2.1 = claims (Fin.last rem) ∧
        claims 0 = claim ∧
        (∀ i : Fin rem,
          claims i.succ = evalPoly (polys[j + i.val]'(by omega)) (claims i.castSucc) (rsNew.getD i.val 0)) ∧
        (∀ rest : List Nat,
          parseSqueezeSeqSlot hOps.modLimbs hOps.ofCanonical hOps.fallbackZero false ans rem
            (res.1.2.filterMap bF ++ rest) = some (bs, rsNew, rest)) ∧
        res.1.2.filter (fun q => !isExpandQuery q) = rQs ∧
        (∀ i : Fin rem,
          let qi := rQs.getD i.val ByteArray.empty
          let bi := bs.getD i.val 0
          res.2.2.1 qi = some bi ∧ bi < res.2.2.2.size ∧ (!isExpandQuery qi) = true ∧
          ratchetSeedOf qi = some (if i.val = 0 then sPrev else ω.getD (bs.getD (i.val - 1) 0) default) ∧
          (rsNew.getD i.val 0 =
            evalExpandDigest hOps.modLimbs hOps.ofCanonical hOps.fallbackZero false cF
              (ω.getD bi default) 0 transcriptSqueezeMaxAttempts ∧
            spartanSeedDecided hOps.modLimbs false cF (ω.getD bi default) = true) ∧
          qi = (if i.val = 0 then tr.buf
                else transcriptRatchetDomainTag.toUTF8 ++ (ω.getD (bs.getD (i.val - 1) 0) default).toByteArray) ++
               hOps.arrayEnc (Sumcheck.roundLabel label (j + i.val)) (encodePoly (polys[j + i.val]'(by omega))) ++
               encodeFramedHeaderBytes transcriptTagRatchet (Sumcheck.roundLabel label (j + i.val))) ∧
        (0 < rem →
          res.1.1.2.2.buf =
            transcriptRatchetDomainTag.toUTF8 ++ (ω.getD (bs.getD (rem - 1) 0) default).toByteArray) := by
  intro rem
  induction rem with
  | zero =>
      intro j hj claim rsAcc tr sPrev sufPrev _ c cF b bF r ans _ _
      have hge : ¬ j < polys.size := by omega
      have hres : detEval (fun _ d => d) default ω
          (withForkLog (romVerifySumcheckRounds trOps encodePoly evalPoly label polys j claim rsAcc tr)) c b r =
          (((rsAcc, claim, tr), []), c, b, r) := by
        rw [romVerifySumcheckRounds]; simp [hge, withForkLog_pure, detEval_pure]
      dsimp only
      rw [hres]
      refine ⟨#[], #[], [], fun _ => claim, rfl, rfl, rfl, by simp, rfl, rfl,
        fun i => Fin.elim0 i, fun rest => by simp [parseSqueezeSeqSlot], rfl,
        fun i => Fin.elim0 i, fun hpos => absurd hpos (by omega)⟩
  | succ m ih =>
      intro j hj claim rsAcc tr sPrev sufPrev htr c cF b bF r ans hinv hext
      have hjlt : j < polys.size := by omega
      rw [romVerifySumcheckRounds] at hext ⊢
      simp only [hjlt, ↓reduceDIte, hOps.squeeze_eq] at hext ⊢
      let trAbs := trOps.absorbScalarArray tr (Sumcheck.roundLabel label j) (encodePoly polys[j])
      have htrAbs_buf : trAbs.buf = tr.buf ++ hOps.arrayEnc (Sumcheck.roundLabel label j) (encodePoly polys[j]) :=
        hOps.absorbScalarArray_eq tr _ _
      have hst1 := detEval_state_inv ω
        (withForkLog (ROTranscript.squeezeWith hOps.modLimbs hOps.ofCanonical hOps.fallbackZero false
          trAbs (Sumcheck.roundLabel label j))) c b r hinv
      have hsq1 := detEval_withForkLog_squeezeWith hOps.modLimbs hOps.ofCanonical hOps.fallbackZero false
        trAbs (Sumcheck.roundLabel label j) ω c cF b bF r ans hinv
      rw [detEval_withForkLog_bind] at hext ⊢
      dsimp only at hext hst1 hsq1 ⊢
      generalize hr1 : detEval (fun _ d => d) default ω
        (withForkLog (ROTranscript.squeezeWith hOps.modLimbs hOps.ofCanonical hOps.fallbackZero false
          trAbs (Sumcheck.roundLabel label j))) c b r = r1 at hext hst1 hsq1 ⊢
      have hst2 := detEval_state_inv ω
        (withForkLog (romVerifySumcheckRounds trOps encodePoly evalPoly label polys (j + 1)
          (evalPoly polys[j] claim r1.1.1.1) (rsAcc.push r1.1.1.1) r1.1.1.2))
        r1.2.1 r1.2.2.1 r1.2.2.2 hst1.1
      have hext1 : FinalExtends ω r1.2.1 r1.2.2.1 r1.2.2.2 cF bF ans :=
        finalExtends_trans hst2.2.2.1 hst2.2.2.2 hst2.2.1 hext
      obtain ⟨b0, hb0_r1, hb0_lt1, htr1_buf, hparse0, heval0, qsExp0, hqs1_eq, hexp0⟩ := hsq1 hext1
      let q0 := trAbs.buf ++ encodeFramedHeaderBytes transcriptTagRatchet (Sumcheck.roundLabel label j)
      have hrat0 : ratchetSeedOf q0 = some sPrev := by
        dsimp only [q0]; rw [htrAbs_buf, htr]
        exact ratchetSeedOf_append_ratchet2 sPrev _ _ _
      have hnotexp0 : (!isExpandQuery q0) = true := isExpandQuery_false_of_ratchetSeedOf hrat0
      have htr1_buf' : r1.1.1.2.buf =
          transcriptRatchetDomainTag.toUTF8 ++ (ω.getD b0 default).toByteArray ++ ByteArray.empty := by
        simp [htr1_buf]
      obtain ⟨bsTail, rsTail, rQsTail, claimsTail, hbs_sz, hrs_sz, hrqs_len, hacc2, hcl_last, hcl_0,
        hcl_step, hparse_tail, hfilt_tail, hi_tail, hbuf_tail⟩ :=
        ih (j + 1) (by omega) (evalPoly polys[j] claim r1.1.1.1) (rsAcc.push r1.1.1.1) r1.1.1.2
          (ω.getD b0 default) ByteArray.empty htr1_buf'
          r1.2.1 cF r1.2.2.1 bF r1.2.2.2 ans hst1.1 hext
      generalize hr2 : detEval (fun _ d => d) default ω
        (withForkLog (romVerifySumcheckRounds trOps encodePoly evalPoly label polys (j + 1)
          (evalPoly polys[j] claim r1.1.1.1) (rsAcc.push r1.1.1.1) r1.1.1.2))
        r1.2.1 r1.2.2.1 r1.2.2.2 = r2 at hst2 hacc2 hcl_last hparse_tail hfilt_tail hi_tail hbuf_tail ⊢
      let claims : Fin (m + 2) → F := Fin.cons claim claimsTail
      refine ⟨#[b0] ++ bsTail, #[r1.1.1.1] ++ rsTail, q0 :: rQsTail, claims,
        by simp [hbs_sz]; omega, by simp [hrs_sz]; omega, by simp [hrqs_len],
        by rw [hacc2, Array.push_eq_append, Array.append_assoc], hcl_last, rfl, ?_,
        fun rest => ?_, ?_, ?_, fun _ => ?_⟩
      · intro i
        refine Fin.cases ?_ (fun i' => ?_) i
        · simp only [claims, Fin.cons_zero, Fin.castSucc_zero, Fin.cons_succ, hcl_0, Fin.val_zero,
            Nat.add_zero]
          rw [array_singleton_append_getD_zero]
        · have hstep := hcl_step i'
          simp only [claims, Fin.castSucc_succ, Fin.cons_succ, Fin.val_succ]
          rw [array_singleton_append_getD_succ]
          have hj_eq : j + (i'.val + 1) = j + 1 + i'.val := by omega
          simpa only [hj_eq] using hstep
      · rw [List.filterMap_append, List.append_assoc]
        exact parseSqueezeSeqSlot_cons hOps.modLimbs hOps.ofCanonical hOps.fallbackZero false ans m
          (r1.1.2.filterMap bF) (r2.1.2.filterMap bF ++ rest) rest b0 r1.1.1.1 bsTail rsTail
          hparse0 (hparse_tail rest)
      · rw [List.filter_append, hqs1_eq, List.filter_cons]
        have hne0 : (!isExpandQuery (trAbs.buf ++ encodeFramedHeaderBytes transcriptTagRatchet (Sumcheck.roundLabel label j))) = true :=
          hnotexp0
        simp only [hne0, ↓reduceIte, list_filter_not_expand_of_all_expand hexp0, hfilt_tail]
        rfl
      · intro i
        refine Fin.cases ?_ (fun i' => ?_) i
        · simp only [Fin.val_zero, List.getD_cons_zero, ↓reduceIte, Nat.add_zero]
          rw [array_singleton_append_getD_zero, array_singleton_append_getD_zero]
          refine ⟨hst2.2.2.1 q0 b0 hb0_r1, lt_of_lt_of_le hb0_lt1 hst2.2.1, hnotexp0, hrat0,
            ⟨heval0.1, heval0.2 cF fun _ _ => rfl⟩, ?_⟩
          dsimp only [q0]; rw [htrAbs_buf]
        · have ht := hi_tail i'
          simp only [Fin.val_succ, List.getD_cons_succ,
            Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, Nat.add_sub_cancel]
          rw [array_singleton_append_getD_succ, array_singleton_append_getD_succ]
          have hj_eq : j + (i'.val + 1) = j + 1 + i'.val := by omega
          refine ⟨ht.1, ht.2.1, ht.2.2.1, ?_, ht.2.2.2.2.1, ?_⟩
          · by_cases hi0 : i'.val = 0
            · simp only [hi0, ↓reduceIte] at ht ⊢
              rw [array_singleton_append_getD_zero]; exact ht.2.2.2.1
            · obtain ⟨k', hk'⟩ := Nat.exists_eq_succ_of_ne_zero hi0
              have hprev : (#[b0] ++ bsTail).getD i'.val 0 = bsTail.getD (i'.val - 1) 0 := by
                rw [hk', Nat.succ_sub_one]; exact array_singleton_append_getD_succ b0 bsTail k' 0
              rw [hprev]
              simp only [hi0, ↓reduceIte] at ht
              exact ht.2.2.2.1
          · by_cases hi0 : i'.val = 0
            · simp only [hi0, ↓reduceIte] at ht ⊢
              rw [array_singleton_append_getD_zero, ← htr1_buf]
              simpa only [hj_eq] using ht.2.2.2.2.2
            · obtain ⟨k', hk'⟩ := Nat.exists_eq_succ_of_ne_zero hi0
              have hprev : (#[b0] ++ bsTail).getD i'.val 0 = bsTail.getD (i'.val - 1) 0 := by
                rw [hk', Nat.succ_sub_one]; exact array_singleton_append_getD_succ b0 bsTail k' 0
              rw [hprev]
              simp only [hi0, ↓reduceIte] at ht
              simpa only [hj_eq] using ht.2.2.2.2.2
      · cases m with
        | zero =>
            have hr2_eq : r2 = (((rsAcc.push r1.1.1.1, evalPoly polys[j] claim r1.1.1.1, r1.1.1.2), []), r1.2) := by
              rw [← hr2, romVerifySumcheckRounds]
              simp [show ¬ (j + 1 < polys.size) by omega, withForkLog_pure, detEval_pure]
            rw [hr2_eq]
            simp only [Nat.add_sub_cancel]
            rw [array_singleton_append_getD_zero]
            exact htr1_buf
        | succ m' =>
            simp only [Nat.add_sub_cancel]
            rw [array_singleton_append_getD_succ]
            exact hbuf_tail (Nat.zero_lt_succ m')

/-- Recursive characterization of `detEval (withForkLog (romReplayIPARounds ...))` on `.ok`. -/
lemma detEval_withForkLog_romReplayIPARounds
    {F Affine : Type} [FieldModel F]
    {isOn : Affine → Bool} {trOps : ROTranscriptOps F Affine}
    (hOps : LawfulROTranscriptOps F Affine isOn trOps)
    (side : String) (ls rs : Array Affine) (hLR : ls.size = rs.size) (ω : List Digest32) :
    ∀ (rem j : Nat) (_hj : ls.size - j = rem)
      (tr : ROTranscript) (usAcc : Array F) (sPrev : Digest32) (sufPrev : ByteArray),
      tr.buf = transcriptRatchetDomainTag.toUTF8 ++ sPrev.toByteArray ++ sufPrev →
      ∀ (c cF : Sha256ROSpec.QueryCache) (b bF : ByteArray → Option Nat)
        (r : Array Digest32) (ans : List Digest32)
        (usOut : Array F) (trOut : ROTranscript),
      DetStateInv ω c b r →
      (detEval (fun _ d => d) default ω
        (withForkLog (romReplayIPARounds trOps side ls rs j tr usAcc)) c b r).1.1 = .ok (usOut, trOut) →
      FinalExtends ω
        (detEval (fun _ d => d) default ω
          (withForkLog (romReplayIPARounds trOps side ls rs j tr usAcc)) c b r).2.1
        (detEval (fun _ d => d) default ω
          (withForkLog (romReplayIPARounds trOps side ls rs j tr usAcc)) c b r).2.2.1
        (detEval (fun _ d => d) default ω
          (withForkLog (romReplayIPARounds trOps side ls rs j tr usAcc)) c b r).2.2.2 cF bF ans →
      let res := detEval (fun _ d => d) default ω
        (withForkLog (romReplayIPARounds trOps side ls rs j tr usAcc)) c b r
      ∃ (bs : Array Nat) (usNew : Array F) (rQs : List ByteArray),
        bs.size = rem ∧ usNew.size = rem ∧ rQs.length = rem ∧
        usOut = usAcc ++ usNew ∧
        (∀ i : Fin rem, usNew.getD i.val 0 ≠ 0) ∧
        (∀ rest : List Nat,
          parseSqueezeSeqSlot hOps.modLimbs hOps.ofCanonical hOps.fallbackOne true ans rem
            (res.1.2.filterMap bF ++ rest) = some (bs, usNew, rest)) ∧
        res.1.2.filter (fun q => !isExpandQuery q) = rQs ∧
        (∀ i : Fin rem,
          let qi := rQs.getD i.val ByteArray.empty
          let bi := bs.getD i.val 0
          res.2.2.1 qi = some bi ∧ bi < res.2.2.2.size ∧ (!isExpandQuery qi) = true ∧
          ratchetSeedOf qi = some (if i.val = 0 then sPrev else ω.getD (bs.getD (i.val - 1) 0) default) ∧
          (usNew.getD i.val 0 =
            evalExpandDigest hOps.modLimbs hOps.ofCanonical hOps.fallbackOne true cF
              (ω.getD bi default) 0 transcriptSqueezeMaxAttempts ∧
            spartanSeedDecided hOps.modLimbs true cF (ω.getD bi default) = true) ∧
          qi = (if i.val = 0 then tr.buf
                else transcriptRatchetDomainTag.toUTF8 ++ (ω.getD (bs.getD (i.val - 1) 0) default).toByteArray) ++
               hOps.pointEnc "ipa_L" (ls[j + i.val]'(by omega)) ++
               hOps.pointEnc "ipa_R" (rs[j + i.val]'(by omega)) ++
               encodeFramedHeaderBytes transcriptTagRatchet "ipa_round") ∧
        (0 < rem →
          trOut.buf =
            transcriptRatchetDomainTag.toUTF8 ++ (ω.getD (bs.getD (rem - 1) 0) default).toByteArray ∧
          (∃ suf, res.1.2 = rQs.getD 0 ByteArray.empty :: suf) ∧
          (∀ (i : Fin rem) (_hi : i.val + 1 < rem),
            ∃ pref suf, res.1.2 = pref ++ rQs.getD (i.val + 1) ByteArray.empty :: suf ∧
              pref.filter (fun q => !isExpandQuery q) = rQs.take (i.val + 1) ∧
              ∀ c' : Sha256ROSpec.QueryCache, (∀ q' ∈ pref, c' q' = cF q') →
                spartanSeedDecided hOps.modLimbs true c' (ω.getD (bs.getD i.val 0) default) = true)) := by
  intro rem
  induction rem with
  | zero =>
      intro j hj tr usAcc sPrev sufPrev _ c cF b bF r ans usOut trOut _ hok _
      have hge : ¬ j < ls.size := by omega
      have hres : detEval (fun _ d => d) default ω
          (withForkLog (romReplayIPARounds trOps side ls rs j tr usAcc)) c b r =
          ((.ok (usAcc, tr), []), c, b, r) := by
        rw [romReplayIPARounds]; simp [hge, withForkLog_pure, detEval_pure]
      rw [hres] at hok
      simp only [Except.ok.injEq, Prod.mk.injEq] at hok
      rcases hok with ⟨rfl, rfl⟩
      dsimp only
      rw [hres]
      refine ⟨#[], #[], [], rfl, rfl, rfl, by simp, fun i => Fin.elim0 i,
        fun rest => by simp [parseSqueezeSeqSlot], rfl, fun i => Fin.elim0 i,
        fun hpos => absurd hpos (by omega)⟩
  | succ m ih =>
      intro j hj tr usAcc sPrev sufPrev htr c cF b bF r ans usOut trOut hinv hok hext
      have hjlt : j < ls.size := by omega
      have hrj : j < rs.size := by omega
      rw [romReplayIPARounds] at hok hext ⊢
      simp only [hjlt, hrj, ↓reduceDIte, hOps.squeezeNonZero_eq] at hok hext ⊢
      let trAbs := trOps.absorbPoint (trOps.absorbPoint tr "ipa_L" ls[j]) "ipa_R" rs[j]
      have htrAbs_buf : trAbs.buf = tr.buf ++ hOps.pointEnc "ipa_L" ls[j] ++ hOps.pointEnc "ipa_R" rs[j] := by
        dsimp only [trAbs]; rw [hOps.absorbPoint_eq, hOps.absorbPoint_eq]
      have hst1 := detEval_state_inv ω
        (withForkLog (ROTranscript.squeezeWith hOps.modLimbs hOps.ofCanonical hOps.fallbackOne true
          trAbs "ipa_round")) c b r hinv
      have hsq1 := detEval_withForkLog_squeezeWith hOps.modLimbs hOps.ofCanonical hOps.fallbackOne true
        trAbs "ipa_round" ω c cF b bF r ans hinv
      rw [detEval_withForkLog_bind] at hok hext ⊢
      dsimp only at hok hext hst1 hsq1 ⊢
      generalize hr1 : detEval (fun _ d => d) default ω
        (withForkLog (ROTranscript.squeezeWith hOps.modLimbs hOps.ofCanonical hOps.fallbackOne true
          trAbs "ipa_round")) c b r = r1 at hok hext hst1 hsq1 ⊢
      have huj_ne : r1.1.1.1 ≠ 0 := by
        intro hz
        simp [hz, withForkLog_pure, detEval_pure] at hok
      have hbeq : (r1.1.1.1 == 0) = false := beq_false_of_ne huj_ne
      simp only [hbeq, Bool.false_eq_true, ↓reduceIte] at hok hext ⊢
      have hst2 := detEval_state_inv ω
        (withForkLog (romReplayIPARounds trOps side ls rs (j + 1) r1.1.1.2 (usAcc.push r1.1.1.1)))
        r1.2.1 r1.2.2.1 r1.2.2.2 hst1.1
      have hext1 : FinalExtends ω r1.2.1 r1.2.2.1 r1.2.2.2 cF bF ans :=
        finalExtends_trans hst2.2.2.1 hst2.2.2.2 hst2.2.1 hext
      obtain ⟨b0, hb0_r1, hb0_lt1, htr1_buf, hparse0, heval0, qsExp0, hqs1_eq, hexp0⟩ := hsq1 hext1
      let q0 := trAbs.buf ++ encodeFramedHeaderBytes transcriptTagRatchet "ipa_round"
      have hrat0 : ratchetSeedOf q0 = some sPrev := by
        dsimp only [q0]; rw [htrAbs_buf, htr]
        exact ratchetSeedOf_append_ratchet3 sPrev _ _ _ _
      have hnotexp0 : (!isExpandQuery q0) = true := isExpandQuery_false_of_ratchetSeedOf hrat0
      have htr1_buf' : r1.1.1.2.buf =
          transcriptRatchetDomainTag.toUTF8 ++ (ω.getD b0 default).toByteArray ++ ByteArray.empty := by
        simp [htr1_buf]
      obtain ⟨bsTail, usTail, rQsTail, hbs_sz, hus_sz, hrqs_len, husOut, hnz_tail, hparse_tail,
        hfilt_tail, hi_tail, hbuf_tail⟩ :=
        ih (j + 1) (by omega) r1.1.1.2 (usAcc.push r1.1.1.1) (ω.getD b0 default) ByteArray.empty
          htr1_buf' r1.2.1 cF r1.2.2.1 bF r1.2.2.2 ans usOut trOut hst1.1 hok hext
      generalize hr2 : detEval (fun _ d => d) default ω
        (withForkLog (romReplayIPARounds trOps side ls rs (j + 1) r1.1.1.2 (usAcc.push r1.1.1.1)))
        r1.2.1 r1.2.2.1 r1.2.2.2 = r2 at hok hst2 hparse_tail hfilt_tail hi_tail hbuf_tail ⊢
      refine ⟨#[b0] ++ bsTail, #[r1.1.1.1] ++ usTail, q0 :: rQsTail,
        by simp [hbs_sz]; omega, by simp [hus_sz]; omega, by simp [hrqs_len],
        by rw [husOut, Array.push_eq_append, Array.append_assoc], ?_, fun rest => ?_, ?_, ?_, fun _ => ?_⟩
      · intro i
        refine Fin.cases ?_ (fun i' => ?_) i
        · rw [Fin.val_zero, array_singleton_append_getD_zero]; exact huj_ne
        · rw [Fin.val_succ, array_singleton_append_getD_succ]; exact hnz_tail i'
      · rw [List.filterMap_append, List.append_assoc]
        exact parseSqueezeSeqSlot_cons hOps.modLimbs hOps.ofCanonical hOps.fallbackOne true ans m
          (r1.1.2.filterMap bF) (r2.1.2.filterMap bF ++ rest) rest b0 r1.1.1.1 bsTail usTail
          hparse0 (hparse_tail rest)
      · rw [List.filter_append, hqs1_eq, List.filter_cons]
        have hne0 : (!isExpandQuery (trAbs.buf ++ encodeFramedHeaderBytes transcriptTagRatchet "ipa_round")) = true :=
          hnotexp0
        simp only [hne0, ↓reduceIte, list_filter_not_expand_of_all_expand hexp0, hfilt_tail]
        rfl
      · intro i
        refine Fin.cases ?_ (fun i' => ?_) i
        · simp only [Fin.val_zero, List.getD_cons_zero, ↓reduceIte, Nat.add_zero]
          rw [array_singleton_append_getD_zero, array_singleton_append_getD_zero]
          refine ⟨hst2.2.2.1 q0 b0 hb0_r1, lt_of_lt_of_le hb0_lt1 hst2.2.1, hnotexp0, hrat0,
            ⟨heval0.1, heval0.2 cF fun _ _ => rfl⟩, ?_⟩
          dsimp only [q0]; rw [htrAbs_buf]
        · have ht := hi_tail i'
          simp only [Fin.val_succ, List.getD_cons_succ,
            Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, Nat.add_sub_cancel]
          rw [array_singleton_append_getD_succ, array_singleton_append_getD_succ]
          have hj_eq : j + (i'.val + 1) = j + 1 + i'.val := by omega
          refine ⟨ht.1, ht.2.1, ht.2.2.1, ?_, ht.2.2.2.2.1, ?_⟩
          · by_cases hi0 : i'.val = 0
            · simp only [hi0, ↓reduceIte] at ht ⊢
              rw [array_singleton_append_getD_zero]; exact ht.2.2.2.1
            · obtain ⟨k', hk'⟩ := Nat.exists_eq_succ_of_ne_zero hi0
              have hprev : (#[b0] ++ bsTail).getD i'.val 0 = bsTail.getD (i'.val - 1) 0 := by
                rw [hk', Nat.succ_sub_one]; exact array_singleton_append_getD_succ b0 bsTail k' 0
              rw [hprev]
              simp only [hi0, ↓reduceIte] at ht
              exact ht.2.2.2.1
          · by_cases hi0 : i'.val = 0
            · simp only [hi0, ↓reduceIte] at ht ⊢
              rw [array_singleton_append_getD_zero, ← htr1_buf]
              simpa only [hj_eq] using ht.2.2.2.2.2
            · obtain ⟨k', hk'⟩ := Nat.exists_eq_succ_of_ne_zero hi0
              have hprev : (#[b0] ++ bsTail).getD i'.val 0 = bsTail.getD (i'.val - 1) 0 := by
                rw [hk', Nat.succ_sub_one]; exact array_singleton_append_getD_succ b0 bsTail k' 0
              rw [hprev]
              simp only [hi0, ↓reduceIte] at ht
              simpa only [hj_eq] using ht.2.2.2.2.2
      · refine ⟨?_, ⟨qsExp0 ++ r2.1.2, by rw [hqs1_eq, List.cons_append]; rfl⟩, fun i hi => ?_⟩
        · cases m with
          | zero =>
              have hr2_eq : r2 = ((.ok (usAcc.push r1.1.1.1, r1.1.1.2), []), r1.2) := by
                rw [← hr2, romReplayIPARounds]
                simp [show ¬ (j + 1 < ls.size) by omega, withForkLog_pure, detEval_pure]
              rw [hr2_eq] at hok
              simp only [Except.ok.injEq, Prod.mk.injEq] at hok
              rw [← hok.2]; simp only [Nat.add_sub_cancel]
              rw [array_singleton_append_getD_zero]; exact htr1_buf
          | succ m' =>
              simp only [Nat.add_sub_cancel]
              rw [array_singleton_append_getD_succ]
              exact (hbuf_tail (Nat.zero_lt_succ m')).1
        · cases m with
          | zero => omega
          | succ m' =>
              have hbt := hbuf_tail (Nat.zero_lt_succ m')
              refine Fin.cases ?_ (fun i' => ?_) i hi
              · intro _
                obtain ⟨suf2, hsuf2⟩ := hbt.2.1
                refine ⟨r1.1.2, suf2, ?_, ?_, fun c' hc' => ?_⟩
                · rw [hsuf2]; rfl
                · rw [hqs1_eq, List.filter_cons]
                  have hne0 : (!isExpandQuery (trAbs.buf ++ encodeFramedHeaderBytes transcriptTagRatchet "ipa_round")) = true :=
                    hnotexp0
                  simp only [hne0, ↓reduceIte, list_filter_not_expand_of_all_expand hexp0]
                  rfl
                · rw [Fin.val_zero, array_singleton_append_getD_zero]
                  exact heval0.2 c' hc'
              · intro hi'
                obtain ⟨pref2, suf2, hsplit2, hfilt2, hdec2⟩ := hbt.2.2 i' (by dsimp at hi'; omega)
                refine ⟨r1.1.2 ++ pref2, suf2, ?_, ?_, fun c' hc' => ?_⟩
                · rw [hsplit2, List.append_assoc]; rfl
                · rw [List.filter_append, hqs1_eq, List.filter_cons]
                  have hne0 : (!isExpandQuery (trAbs.buf ++ encodeFramedHeaderBytes transcriptTagRatchet "ipa_round")) = true :=
                    hnotexp0
                  simp only [hne0, ↓reduceIte, list_filter_not_expand_of_all_expand hexp0, hfilt2]
                  rfl
                · rw [Fin.val_succ, array_singleton_append_getD_succ]
                  exact hdec2 c' fun q' hq' => hc' q' (List.mem_append_right _ hq')

/-- Full deterministic trace characterization of `detEval (withForkLog (romVerifyIPA ...))` on `.ok`. -/
lemma detEval_withForkLog_romVerifyIPA
    {F Affine Jacobian : Type} [FieldModel F]
    {isOn : Affine → Bool} {trOps : ROTranscriptOps F Affine}
    (hOps : LawfulROTranscriptOps F Affine isOn trOps)
    (ops : IPACurveOps Affine Jacobian F) (side : String) (deriveU? : Option Affine)
    (gensCount : Nat) (ckH : Affine) (commitChecked : Array F → Except String Jacobian)
    (tr : ROTranscript) (comm : Affine) (rPoint : Array F) (vEval : F)
    (proof : IPAProof Affine F) (sPrev : Digest32) (ω : List Digest32)
    (htr : tr.buf = transcriptRatchetDomainTag.toUTF8 ++ sPrev.toByteArray)
    (c cF : Sha256ROSpec.QueryCache) (b bF : ByteArray → Option Nat)
    (r : Array Digest32) (ans : List Digest32) (trFinal : ROTranscript)
    (hinv : DetStateInv ω c b r)
    (hok : (detEval (fun _ d => d) default ω
      (withForkLog (romVerifyIPA ops trOps side deriveU? gensCount ckH commitChecked tr comm rPoint vEval proof))
      c b r).1.1 = .ok trFinal)
    (hext : FinalExtends ω
      (detEval (fun _ d => d) default ω
        (withForkLog (romVerifyIPA ops trOps side deriveU? gensCount ckH commitChecked tr comm rPoint vEval proof))
        c b r).2.1
      (detEval (fun _ d => d) default ω
        (withForkLog (romVerifyIPA ops trOps side deriveU? gensCount ckH commitChecked tr comm rPoint vEval proof))
        c b r).2.2.1
      (detEval (fun _ d => d) default ω
        (withForkLog (romVerifyIPA ops trOps side deriveU? gensCount ckH commitChecked tr comm rPoint vEval proof))
        c b r).2.2.2 cF bF ans) :
    let res := detEval (fun _ d => d) default ω
      (withForkLog (romVerifyIPA ops trOps side deriveU? gensCount ckH commitChecked tr comm rPoint vEval proof))
      c b r
    let k := rPoint.size
    ∃ (uIpa : Affine) (bW : Nat) (w : F) (uBs : Array Nat) (us : Array F) (bC : Nat) (cVal : F)
      (qW : ByteArray) (qUs : List ByteArray) (qC : ByteArray),
      deriveU? = some uIpa ∧
      1 ≤ k ∧ k ≤ 62 ∧ 2 ^ k ≤ gensCount ∧
      proof.L.size = k ∧ proof.R.size = k ∧
      ops.affineIsOnCurve uIpa = true ∧ ops.affineIsOnCurve ckH = true ∧
      ops.affineIsOnCurve comm = true ∧ ops.affineIsOnCurve proof.rSchnorr = true ∧
      proof.L.all ops.affineIsOnCurve = true ∧ proof.R.all ops.affineIsOnCurve = true ∧
      w ≠ 0 ∧ uBs.size = k ∧ us.size = k ∧ qUs.length = k ∧
      (∀ i : Fin k, us.getD i.val 0 ≠ 0) ∧
      ipaAcceptsAtChallenges ops uIpa ckH comm commitChecked rPoint vEval proof.L proof.R w us
        proof.rSchnorr cVal proof.z1 proof.z2 = true ∧
      (∀ rest : List Nat,
        (do
          let (bW', w', s1) ← parseSqueezeSlot hOps.modLimbs hOps.ofCanonical hOps.fallbackOne true ans
            (res.1.2.filterMap bF ++ rest)
          let (uBs', us', s2) ← parseSqueezeSeqSlot hOps.modLimbs hOps.ofCanonical hOps.fallbackOne true ans k s1
          let (bC', c', s3) ← parseSqueezeSlot hOps.modLimbs hOps.ofCanonical hOps.fallbackZero false ans s2
          some (bW', w', uBs', us', bC', c', s3)) =
        some (bW, w, uBs, us, bC, cVal, rest)) ∧
      res.1.2.filter (fun q => !isExpandQuery q) = qW :: qUs ++ [qC] ∧
      res.2.2.1 qW = some bW ∧ bW < res.2.2.2.size ∧ (!isExpandQuery qW) = true ∧
      ratchetSeedOf qW = some sPrev ∧
      (w = evalExpandDigest hOps.modLimbs hOps.ofCanonical hOps.fallbackOne true cF
        (ω.getD bW default) 0 transcriptSqueezeMaxAttempts ∧
        spartanSeedDecided hOps.modLimbs true cF (ω.getD bW default) = true) ∧
      qW = tr.buf ++ hOps.pointEnc "ipa_U" uIpa ++ hOps.pointEnc "ipa_C" comm ++
           hOps.arrayEnc "ipa_r" rPoint ++ hOps.scalarEnc "ipa_v" vEval ++
           encodeFramedHeaderBytes transcriptTagRatchet "ipa_u_scale" ∧
      (∀ i : Fin k,
        let qi := qUs.getD i.val ByteArray.empty
        let bi := uBs.getD i.val 0
        res.2.2.1 qi = some bi ∧ bi < res.2.2.2.size ∧ (!isExpandQuery qi) = true ∧
        ratchetSeedOf qi = some (if i.val = 0 then ω.getD bW default else ω.getD (uBs.getD (i.val - 1) 0) default) ∧
        (us.getD i.val 0 =
          evalExpandDigest hOps.modLimbs hOps.ofCanonical hOps.fallbackOne true cF
            (ω.getD bi default) 0 transcriptSqueezeMaxAttempts ∧
          spartanSeedDecided hOps.modLimbs true cF (ω.getD bi default) = true) ∧
        qi = transcriptRatchetDomainTag.toUTF8 ++
             (if i.val = 0 then ω.getD bW default else ω.getD (uBs.getD (i.val - 1) 0) default).toByteArray ++
             hOps.pointEnc "ipa_L" (proof.L.getD i.val ops.affineInf) ++
             hOps.pointEnc "ipa_R" (proof.R.getD i.val ops.affineInf) ++
             encodeFramedHeaderBytes transcriptTagRatchet "ipa_round") ∧
      res.2.2.1 qC = some bC ∧ bC < res.2.2.2.size ∧ (!isExpandQuery qC) = true ∧
      ratchetSeedOf qC = some (ω.getD (uBs.getD (k - 1) 0) default) ∧
      (cVal = evalExpandDigest hOps.modLimbs hOps.ofCanonical hOps.fallbackZero false cF
        (ω.getD bC default) 0 transcriptSqueezeMaxAttempts ∧
        spartanSeedDecided hOps.modLimbs false cF (ω.getD bC default) = true) ∧
      qC = transcriptRatchetDomainTag.toUTF8 ++ (ω.getD (uBs.getD (k - 1) 0) default).toByteArray ++
           hOps.pointEnc "ipa_schnorr" proof.rSchnorr ++
           encodeFramedHeaderBytes transcriptTagRatchet "ipa_schnorr" ∧
      (∀ (i : Fin k) (_hi : i.val + 1 < k),
        ∃ pref suf, res.1.2 = pref ++ qUs.getD (i.val + 1) ByteArray.empty :: suf ∧
          pref.filter (fun q => !isExpandQuery q) = qW :: qUs.take (i.val + 1) ∧
          ∀ c' : Sha256ROSpec.QueryCache, (∀ q' ∈ pref, c' q' = cF q') →
            spartanSeedDecided hOps.modLimbs true c' (ω.getD (uBs.getD i.val 0) default) = true) := by
  dsimp only [romVerifyIPA] at hok hext ⊢
  cases hU : deriveU? with
  | none => simp [hU, withForkLog_pure, detEval_pure] at hok
  | some uIpa =>
      simp only [hU] at hok hext ⊢
      by_cases hbad : (rPoint.size == 0 || decide (rPoint.size > 62) || decide (2 ^ rPoint.size > gensCount) ||
          proof.L.size != rPoint.size || proof.R.size != rPoint.size || !ops.affineIsOnCurve uIpa ||
          !ops.affineIsOnCurve ckH || !ops.affineIsOnCurve comm || !ops.affineIsOnCurve proof.rSchnorr ||
          !proof.L.all ops.affineIsOnCurve || !proof.R.all ops.affineIsOnCurve) = true
      · simp [hbad, withForkLog_pure, detEval_pure] at hok
      · have hbadF : (rPoint.size == 0 || decide (rPoint.size > 62) || decide (2 ^ rPoint.size > gensCount) ||
            proof.L.size != rPoint.size || proof.R.size != rPoint.size || !ops.affineIsOnCurve uIpa ||
            !ops.affineIsOnCurve ckH || !ops.affineIsOnCurve comm || !ops.affineIsOnCurve proof.rSchnorr ||
            !proof.L.all ops.affineIsOnCurve || !proof.R.all ops.affineIsOnCurve) = false :=
          Bool.eq_false_iff.mpr hbad
        simp only [Bool.or_eq_true, bne_iff_ne, beq_iff_eq, decide_eq_true_eq, Bool.not_eq_true',
          not_or, not_not] at hbad
        have hk1 : 1 ≤ rPoint.size := by
          have h0 : rPoint.size ≠ 0 := by tauto
          omega
        have hk62 : rPoint.size ≤ 62 := by
          have h0 : ¬ rPoint.size > 62 := by tauto
          omega
        have h2k : 2 ^ rPoint.size ≤ gensCount := by
          have h0 : ¬ 2 ^ rPoint.size > gensCount := by tauto
          omega
        have hLsz : proof.L.size = rPoint.size := by tauto
        have hRsz : proof.R.size = rPoint.size := by tauto
        have hU_on : ops.affineIsOnCurve uIpa = true :=
          Bool.eq_true_of_not_eq_false (by tauto)
        have hH_on : ops.affineIsOnCurve ckH = true :=
          Bool.eq_true_of_not_eq_false (by tauto)
        have hC_on : ops.affineIsOnCurve comm = true :=
          Bool.eq_true_of_not_eq_false (by tauto)
        have hrS_on : ops.affineIsOnCurve proof.rSchnorr = true :=
          Bool.eq_true_of_not_eq_false (by tauto)
        have hL_on : proof.L.all ops.affineIsOnCurve = true :=
          Bool.eq_true_of_not_eq_false (by tauto)
        have hR_on : proof.R.all ops.affineIsOnCurve = true :=
          Bool.eq_true_of_not_eq_false (by tauto)
        simp only [hbadF, Bool.false_eq_true, ↓reduceIte, hOps.squeezeNonZero_eq, hOps.squeeze_eq] at hok hext ⊢
        let tr4 := trOps.absorbScalar (trOps.absorbScalarArray
          (trOps.absorbPoint (trOps.absorbPoint tr "ipa_U" uIpa) "ipa_C" comm) "ipa_r" rPoint) "ipa_v" vEval
        have htr4_buf : tr4.buf = tr.buf ++ hOps.pointEnc "ipa_U" uIpa ++ hOps.pointEnc "ipa_C" comm ++
            hOps.arrayEnc "ipa_r" rPoint ++ hOps.scalarEnc "ipa_v" vEval := by
          dsimp only [tr4]
          rw [hOps.absorbScalar_eq, hOps.absorbScalarArray_eq, hOps.absorbPoint_eq, hOps.absorbPoint_eq]
        have hstW := detEval_state_inv ω (withForkLog (ROTranscript.squeezeWith hOps.modLimbs
          hOps.ofCanonical hOps.fallbackOne true tr4 "ipa_u_scale")) c b r hinv
        have hsqW := detEval_withForkLog_squeezeWith hOps.modLimbs hOps.ofCanonical hOps.fallbackOne true
          tr4 "ipa_u_scale" ω c cF b bF r ans hinv
        rw [detEval_withForkLog_bind] at hok hext ⊢
        dsimp only at hok hext hstW hsqW ⊢
        generalize hrW : detEval (fun _ d => d) default ω
          (withForkLog (ROTranscript.squeezeWith hOps.modLimbs hOps.ofCanonical hOps.fallbackOne true
            tr4 "ipa_u_scale")) c b r = rW at hok hext hstW hsqW ⊢
        have hw_ne : rW.1.1.1 ≠ 0 := by
          intro hz
          simp [hz, withForkLog_pure, detEval_pure] at hok
        have hw_beq : (rW.1.1.1 == 0) = false := beq_false_of_ne hw_ne
        simp only [hw_beq, Bool.false_eq_true, ↓reduceIte] at hok hext ⊢
        have hstU := detEval_state_inv ω (withForkLog (romReplayIPARounds trOps side proof.L proof.R
          0 rW.1.1.2 (Array.emptyWithCapacity rPoint.size))) rW.2.1 rW.2.2.1 rW.2.2.2 hstW.1
        rw [detEval_withForkLog_bind] at hok hext ⊢
        dsimp only at hok hext hstU ⊢
        generalize hrU : detEval (fun _ d => d) default ω
          (withForkLog (romReplayIPARounds trOps side proof.L proof.R 0 rW.1.1.2
            (Array.emptyWithCapacity rPoint.size))) rW.2.1 rW.2.2.1 rW.2.2.2 = rU at hok hext hstU ⊢
        cases hUres : rU.1.1 with
        | error err =>
            simp [hUres, withForkLog_pure, detEval_pure] at hok
        | ok pairU =>
            rcases pairU with ⟨us, tr6⟩
            simp only [hUres] at hok hext ⊢
            let trC := trOps.absorbPoint tr6 "ipa_schnorr" proof.rSchnorr
            have hstC := detEval_state_inv ω (withForkLog (ROTranscript.squeezeWith hOps.modLimbs
              hOps.ofCanonical hOps.fallbackZero false trC "ipa_schnorr")) rU.2.1 rU.2.2.1 rU.2.2.2 hstU.1
            have hsqC := detEval_withForkLog_squeezeWith hOps.modLimbs hOps.ofCanonical hOps.fallbackZero false
              trC "ipa_schnorr" ω rU.2.1 cF rU.2.2.1 bF rU.2.2.2 ans hstU.1
            rw [detEval_withForkLog_bind] at hok hext ⊢
            dsimp only at hok hext hstC hsqC ⊢
            generalize hrC : detEval (fun _ d => d) default ω
              (withForkLog (ROTranscript.squeezeWith hOps.modLimbs hOps.ofCanonical hOps.fallbackZero false
                trC "ipa_schnorr")) rU.2.1 rU.2.2.1 rU.2.2.2 = rC at hok hext hstC hsqC ⊢
            let uInvs := batchInvert us
            let s' := foldGenScalars proof.z1 us uInvs
            cases hCC : commitChecked s' with
            | error err =>
                simp [s', uInvs, hCC, withForkLog_pure, detEval_pure] at hok
            | ok gAcc =>
                simp only [s', uInvs, hCC] at hok hext ⊢
                let uScaled := ops.jacToAffine (ops.affineScalarMul uIpa rW.1.1.1)
                let lhsBase := ops.jacAdd (ops.affineScalarMul comm rC.1.1.1)
                  (ops.affineScalarMul uScaled (rC.1.1.1 * vEval))
                let lhs := ops.jacAdd (IPACore.verifyLhsLoop ops proof.L proof.R us uInvs rC.1.1.1 0 lhsBase)
                  (ops.affineToJac proof.rSchnorr)
                let rhs := ops.jacAdd (ops.jacAdd gAcc (ops.affineScalarMul uScaled
                  (proof.z1 * computeFinalB rPoint us uInvs))) (ops.affineScalarMul ckH proof.z2)
                have hEqJac : ops.jacEq lhs rhs = true := by
                  by_contra hne
                  have hf : ops.jacEq lhs rhs = false := Bool.eq_false_iff.mpr hne
                  have htr : (!ops.jacEq lhs rhs) = true := by simp [hf]
                  change (detEval (fun _ d => d) default ω
                    (withForkLog (if (!ops.jacEq lhs rhs) = true then
                      pure (Except.error s!"{side}.IPA.verify: Schnorr check failed")
                    else pure (Except.ok rC.1.1.2))) rC.2.1 rC.2.2.1 rC.2.2.2).1.1 = .ok trFinal at hok
                  rw [htr] at hok
                  simp [withForkLog_pure, detEval_pure] at hok
                have hnotEq : (!ops.jacEq lhs rhs) = false := by simp [hEqJac]
                have hIfEq : (if (!ops.jacEq lhs rhs) = true then
                    pure (Except.error s!"{side}.IPA.verify: Schnorr check failed")
                  else pure (Except.ok rC.1.1.2)) =
                    (pure (Except.ok rC.1.1.2) : OracleComp Sha256ROSpec (Except String ROTranscript)) := by
                  simp [hnotEq]
                change FinalExtends ω
                  (detEval (fun _ d => d) default ω (withForkLog (if (!ops.jacEq lhs rhs) = true then
                    pure (Except.error s!"{side}.IPA.verify: Schnorr check failed")
                  else pure (Except.ok rC.1.1.2))) rC.2.1 rC.2.2.1 rC.2.2.2).2.1 _ _ cF bF ans at hext
                rw [hIfEq, withForkLog_pure, detEval_pure] at hext
                have hGoalRewrite : detEval (fun _ d => d) default ω
                    (withForkLog (if (!ops.jacEq lhs rhs) = true then
                      pure (Except.error s!"{side}.IPA.verify: Schnorr check failed")
                    else pure (Except.ok rC.1.1.2))) rC.2.1 rC.2.2.1 rC.2.2.2 =
                    ((.ok rC.1.1.2, []), rC.2) := by
                  rw [hIfEq, withForkLog_pure, detEval_pure]
                change ∃ uIpa bW w uBs us bC cVal qW qUs qC, _
                simp only [show (detEval (fun _ d => d) default ω
                    (withForkLog (if (!ops.jacEq (ops.jacAdd (IPACore.verifyLhsLoop ops proof.L proof.R us
                      (batchInvert us) rC.1.1.1 0 (ops.jacAdd (ops.affineScalarMul comm rC.1.1.1)
                        (ops.affineScalarMul (ops.jacToAffine (ops.affineScalarMul uIpa rW.1.1.1))
                          (rC.1.1.1 * vEval)))) (ops.affineToJac proof.rSchnorr))
                      (ops.jacAdd (ops.jacAdd gAcc (ops.affineScalarMul
                        (ops.jacToAffine (ops.affineScalarMul uIpa rW.1.1.1))
                        (proof.z1 * computeFinalB rPoint us (batchInvert us))))
                        (ops.affineScalarMul ckH proof.z2))) = true then
                      pure (Except.error s!"{side}.IPA.verify: Schnorr check failed")
                    else pure (Except.ok rC.1.1.2))) rC.2.1 rC.2.2.1 rC.2.2.2) =
                    ((.ok rC.1.1.2, []), rC.2) from hGoalRewrite, List.append_nil]
                have hextU : FinalExtends ω rU.2.1 rU.2.2.1 rU.2.2.2 cF bF ans :=
                  finalExtends_trans hstC.2.2.1 hstC.2.2.2 hstC.2.1 hext
                have hextW : FinalExtends ω rW.2.1 rW.2.2.1 rW.2.2.2 cF bF ans :=
                  finalExtends_trans hstU.2.2.1 hstU.2.2.2 hstU.2.1 hextU
                obtain ⟨bW, hbW_rW, hbW_ltW, htrW_buf, hparseW, hevalW, qsExpW, hqsW_eq, hexpW⟩ := hsqW hextW
                let qW := tr4.buf ++ encodeFramedHeaderBytes transcriptTagRatchet "ipa_u_scale"
                have hratW : ratchetSeedOf qW = some sPrev := by
                  dsimp only [qW]; rw [htr4_buf, htr]
                  exact ratchetSeedOf_append_ratchet4 sPrev _ _ _ _ _
                have hnotexpW : (!isExpandQuery qW) = true := isExpandQuery_false_of_ratchetSeedOf hratW
                have htrW_buf' : rW.1.1.2.buf =
                    transcriptRatchetDomainTag.toUTF8 ++ (ω.getD bW default).toByteArray ++ ByteArray.empty := by
                  simp [htrW_buf]
                have hRep := detEval_withForkLog_romReplayIPARounds hOps side proof.L proof.R (by omega) ω
                  rPoint.size 0 (by omega) rW.1.1.2 (Array.emptyWithCapacity rPoint.size)
                  (ω.getD bW default) ByteArray.empty htrW_buf' rW.2.1 cF rW.2.2.1 bF rW.2.2.2 ans us tr6 hstW.1
                rw [hrU] at hRep
                obtain ⟨uBs, usNew, qUs, huBs_sz, husNew_sz, hqUs_len, hus_eq, hus_nz, hparseU, hfiltU,
                  hU_spec, htr6_buf⟩ := hRep hUres hextU
                have hus_eq' : us = usNew := by simpa using hus_eq
                have htr6_exact : tr6.buf =
                    transcriptRatchetDomainTag.toUTF8 ++ (ω.getD (uBs.getD (rPoint.size - 1) 0) default).toByteArray :=
                  (htr6_buf (by omega)).1
                have hU_before := (htr6_buf (by omega)).2.2
                obtain ⟨bC, hbC_rC, hbC_ltC, _, hparseC, hevalC, qsExpC, hqsC_eq, hexpC⟩ := hsqC hext
                let qC := trC.buf ++ encodeFramedHeaderBytes transcriptTagRatchet "ipa_schnorr"
                have htrC_buf : trC.buf = tr6.buf ++ hOps.pointEnc "ipa_schnorr" proof.rSchnorr :=
                  hOps.absorbPoint_eq tr6 "ipa_schnorr" proof.rSchnorr
                have hratC : ratchetSeedOf qC = some (ω.getD (uBs.getD (rPoint.size - 1) 0) default) := by
                  dsimp only [qC]; rw [htrC_buf, htr6_exact]
                  exact ratchetSeedOf_append_ratchet _ _ _
                have hnotexpC : (!isExpandQuery qC) = true := isExpandQuery_false_of_ratchetSeedOf hratC
                have hIpaAcc : ipaAcceptsAtChallenges ops uIpa ckH comm commitChecked rPoint vEval
                    proof.L proof.R rW.1.1.1 us proof.rSchnorr rC.1.1.1 proof.z1 proof.z2 = true := by
                  dsimp only [ipaAcceptsAtChallenges]
                  have hus_sz : us.size = rPoint.size := hus_eq' ▸ husNew_sz
                  have hnoAny0 : us.any (· == 0) = false := by
                    by_contra htrue
                    have h := Array.any_iff_exists.mp (Bool.eq_true_of_not_eq_false htrue)
                    rcases h with ⟨i, hi, hzi⟩
                    have hiN : i < usNew.size := hus_eq' ▸ hi
                    have hnz := hus_nz ⟨i, husNew_sz ▸ hiN⟩
                    rw [ArrayLemmas.array_getD_eq_getElem _ _ 0 hiN] at hnz
                    have hget : us[i] = usNew[i] := by simp [hus_eq']
                    exact hnz (hget ▸ beq_iff_eq.mp hzi.2.2)
                  have hcond : (rPoint.size == 0 || decide (rPoint.size > 62) || proof.L.size != rPoint.size ||
                      proof.R.size != rPoint.size || us.size != rPoint.size || rW.1.1.1 == 0 ||
                      us.any (· == 0) || !ops.affineIsOnCurve uIpa || !ops.affineIsOnCurve ckH ||
                      !ops.affineIsOnCurve comm || !ops.affineIsOnCurve proof.rSchnorr ||
                      !proof.L.all ops.affineIsOnCurve || !proof.R.all ops.affineIsOnCurve) = false := by
                    simp only [Bool.or_eq_false_iff, beq_eq_false_iff_ne, decide_eq_false_iff_not,
                      bne_eq_false_iff_eq, Bool.not_eq_false']
                    exact ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨by omega, by omega⟩, hLsz⟩, hRsz⟩, hus_sz⟩, hw_ne⟩, hnoAny0⟩,
                      hU_on⟩, hH_on⟩, hC_on⟩, hrS_on⟩, hL_on⟩, hR_on⟩
                  simp only [hcond, Bool.false_eq_true, ↓reduceIte]
                  change (match commitChecked s' with | .error _ => false | .ok gAcc => _) = true
                  rw [hCC]
                  exact hEqJac
                refine ⟨uIpa, bW, rW.1.1.1, uBs, us, bC, rC.1.1.1, qW, qUs, qC, rfl,
                  hk1, hk62, h2k, hLsz, hRsz, hU_on, hH_on, hC_on, hrS_on, hL_on, hR_on,
                  hw_ne, huBs_sz, hus_eq' ▸ husNew_sz, hqUs_len, hus_eq' ▸ hus_nz, hIpaAcc,
                  fun rest => ?_, ?_, hstC.2.2.1 qW bW (hstU.2.2.1 qW bW hbW_rW),
                  lt_of_lt_of_le (lt_of_lt_of_le hbW_ltW hstU.2.1) hstC.2.1,
                  hnotexpW, hratW, ⟨hevalW.1, hevalW.2 cF fun _ _ => rfl⟩, by dsimp only [qW]; rw [htr4_buf],
                  ?_, hbC_rC, hbC_ltC, hnotexpC, hratC, ⟨hevalC.1, hevalC.2 cF fun _ _ => rfl⟩,
                  by dsimp only [qC]; rw [htrC_buf, htr6_exact], ?_⟩
                · simp only [List.filterMap_append, List.append_assoc]
                  rw [hparseW (rU.1.2.filterMap bF ++ (rC.1.2.filterMap bF ++ rest))]
                  simp only [bind, Option.bind_some]
                  rw [hparseU (rC.1.2.filterMap bF ++ rest)]
                  simp only [Option.bind_some, hus_eq']
                  rw [hparseC rest]; rfl
                · simp only [List.filter_append]
                  have hneW : (!isExpandQuery (tr4.buf ++ encodeFramedHeaderBytes transcriptTagRatchet "ipa_u_scale")) = true :=
                    hnotexpW
                  have hneC : (!isExpandQuery (trC.buf ++ encodeFramedHeaderBytes transcriptTagRatchet "ipa_schnorr")) = true :=
                    hnotexpC
                  rw [hqsW_eq, List.filter_cons]
                  simp only [hneW, ↓reduceIte, list_filter_not_expand_of_all_expand hexpW, hfiltU]
                  rw [hqsC_eq, List.filter_cons]
                  simp only [hneC, ↓reduceIte, list_filter_not_expand_of_all_expand hexpC]
                  rfl
                · intro i
                  have hu := hU_spec i
                  refine ⟨hstC.2.2.1 _ _ hu.1, lt_of_lt_of_le hu.2.1 hstC.2.1, hu.2.2.1, hu.2.2.2.1,
                    hus_eq' ▸ hu.2.2.2.2.1, ?_⟩
                  have hqi := hu.2.2.2.2.2
                  have hLget : proof.L.getD i.val ops.affineInf = proof.L[0 + i.val]'(by omega) := by
                    simp [Array.getD, show i.val < proof.L.size by omega]
                  have hRget : proof.R.getD i.val ops.affineInf = proof.R[0 + i.val]'(by omega) := by
                    simp [Array.getD, show i.val < proof.R.size by omega]
                  rw [hLget, hRget]
                  by_cases hi0 : i.val = 0
                  · simp only [hi0, ↓reduceIte] at hqi ⊢
                    rw [hqi, htrW_buf]
                  · simp only [hi0, ↓reduceIte] at hqi ⊢
                    exact hqi
                · intro i hi
                  obtain ⟨prefU, sufU, hsplitU, hfiltU', hdecU⟩ := hU_before i hi
                  refine ⟨rW.1.2 ++ prefU, sufU ++ rC.1.2, ?_, ?_, fun c' hc' => ?_⟩
                  · rw [hsplitU]; simp [List.append_assoc]
                  · rw [List.filter_append, hqsW_eq, List.filter_cons]
                    have hneW : (!isExpandQuery (tr4.buf ++ encodeFramedHeaderBytes transcriptTagRatchet "ipa_u_scale")) = true :=
                      hnotexpW
                    simp only [hneW, ↓reduceIte, list_filter_not_expand_of_all_expand hexpW, hfiltU']
                    rfl
                  · exact hdecU c' fun q' hq' => hc' q' (List.mem_append_right _ hq')

/-! ### Section 3C: Framing Injectivity & Master `spartan_trace_spec` (Deliverable 4) -/

lemma spartan_qRoot_inj
    {F Comm Jac CK StdInst RelInst G : Type}
    [FieldModel F] [TranscriptField F] [AddCommGroup G]
    [C : LawfulCommitmentCurve F Comm Jac CK StdInst RelInst G]
    {trOps : ROTranscriptOps F Comm}
    (hOps : LawfulROTranscriptOps F Comm C.ipaOps.affineIsOnCurve trOps)
    (shape : R1CSShape F) (pre1 pre2 : ByteArray) (U1 U2 : RelInst)
    (hX1 : (C.rnifsOps.instX U1).size = shape.numPub)
    (hX2 : (C.rnifsOps.instX U2).size = shape.numPub)
    (hW1 : C.ipaOps.affineIsOnCurve (C.rnifsOps.instCommW U1) = true)
    (hW2 : C.ipaOps.affineIsOnCurve (C.rnifsOps.instCommW U2) = true)
    (hE1 : C.ipaOps.affineIsOnCurve (C.rnifsOps.instCommE U1) = true)
    (hE2 : C.ipaOps.affineIsOnCurve (C.rnifsOps.instCommE U2) = true)
    (heq : pre1 ++ hOps.pointEnc "spartan_U_commW" (C.rnifsOps.instCommW U1) ++
        hOps.pointEnc "spartan_U_commE" (C.rnifsOps.instCommE U1) ++
        hOps.scalarEnc "spartan_U_u" (C.rnifsOps.instU U1) ++
        hOps.arrayEnc "spartan_U_x" (C.rnifsOps.instX U1) ++
        encodeFramedHeaderBytes transcriptTagRatchet "outer_tau" =
      pre2 ++ hOps.pointEnc "spartan_U_commW" (C.rnifsOps.instCommW U2) ++
        hOps.pointEnc "spartan_U_commE" (C.rnifsOps.instCommE U2) ++
        hOps.scalarEnc "spartan_U_u" (C.rnifsOps.instU U2) ++
        hOps.arrayEnc "spartan_U_x" (C.rnifsOps.instX U2) ++
        encodeFramedHeaderBytes transcriptTagRatchet "outer_tau") :
    U1 = U2 := by
  have h1 := (byteArray_append_right_inj_of_size_eq rfl heq).1
  have h2 := byteArray_append_right_inj_of_size_eq
    (by rw [hOps.arrayEnc_size, hOps.arrayEnc_size, hX1, hX2]) h1
  have h3 := byteArray_append_right_inj_of_size_eq
    (by rw [hOps.scalarEnc_size, hOps.scalarEnc_size]) h2.1
  have h4 := byteArray_append_right_inj_of_size_eq
    (by rw [hOps.pointEnc_size, hOps.pointEnc_size]) h3.1
  have h5 := byteArray_append_right_inj_of_size_eq
    (by rw [hOps.pointEnc_size, hOps.pointEnc_size]) h4.1
  exact C.relInst_ext
    (hOps.pointEnc_inj "spartan_U_commW" hW1 hW2 h5.2)
    (hOps.pointEnc_inj "spartan_U_commE" hE1 hE2 h4.2)
    (hOps.scalarEnc_inj "spartan_U_u" h3.2)
    (hOps.arrayEnc_inj "spartan_U_x" (hX1.trans hX2.symm) h2.2)

lemma spartan_qAlpha_inj
    {F Comm : Type} [FieldModel F] {isOn : Comm → Bool}
    {trOps : ROTranscriptOps F Comm} (hOps : LawfulROTranscriptOps F Comm isOn trOps)
    (pre1 pre2 : ByteArray) (wU1 eU1 wU2 eU2 : F)
    (heq : pre1 ++ hOps.arrayEnc "batch_evals" #[wU1, eU1] ++
        encodeFramedHeaderBytes transcriptTagRatchet "ipa_alpha" =
      pre2 ++ hOps.arrayEnc "batch_evals" #[wU2, eU2] ++
        encodeFramedHeaderBytes transcriptTagRatchet "ipa_alpha") :
    wU1 = wU2 ∧ eU1 = eU2 := by
  have hsz : (#[wU1, eU1] : Array F).size = (#[wU2, eU2] : Array F).size := rfl
  have h1 := (byteArray_append_right_inj_of_size_eq rfl heq).1
  have h2 := (byteArray_append_right_inj_of_size_eq
    (by rw [hOps.arrayEnc_size, hOps.arrayEnc_size, hsz]) h1).2
  have harr := hOps.arrayEnc_inj "batch_evals" hsz h2
  have h0 := congrArg (fun a : Array F => a.getD 0 0) harr
  have h1' := congrArg (fun a : Array F => a.getD 1 0) harr
  exact ⟨by simpa using h0, by simpa using h1'⟩

lemma spartan_qW_inj
    {F Comm : Type} [FieldModel F] {isOn : Comm → Bool}
    {trOps : ROTranscriptOps F Comm} (hOps : LawfulROTranscriptOps F Comm isOn trOps)
    (pre1 pre2 : ByteArray) (u1 u2 c1 c2 : Comm) (r1 r2 : Array F) (v1 v2 : F)
    (hr : r1.size = r2.size) (hc1 : isOn c1 = true) (hc2 : isOn c2 = true)
    (heq : pre1 ++ hOps.pointEnc "ipa_U" u1 ++ hOps.pointEnc "ipa_C" c1 ++
        hOps.arrayEnc "ipa_r" r1 ++ hOps.scalarEnc "ipa_v" v1 ++
        encodeFramedHeaderBytes transcriptTagRatchet "ipa_u_scale" =
      pre2 ++ hOps.pointEnc "ipa_U" u2 ++ hOps.pointEnc "ipa_C" c2 ++
        hOps.arrayEnc "ipa_r" r2 ++ hOps.scalarEnc "ipa_v" v2 ++
        encodeFramedHeaderBytes transcriptTagRatchet "ipa_u_scale") :
    c1 = c2 ∧ r1 = r2 ∧ v1 = v2 := by
  have h1 := (byteArray_append_right_inj_of_size_eq rfl heq).1
  have h2 := byteArray_append_right_inj_of_size_eq
    (by rw [hOps.scalarEnc_size, hOps.scalarEnc_size]) h1
  have h3 := byteArray_append_right_inj_of_size_eq
    (by rw [hOps.arrayEnc_size, hOps.arrayEnc_size, hr]) h2.1
  have h4 := byteArray_append_right_inj_of_size_eq
    (by rw [hOps.pointEnc_size, hOps.pointEnc_size]) h3.1
  exact ⟨hOps.pointEnc_inj "ipa_C" hc1 hc2 h4.2,
    hOps.arrayEnc_inj "ipa_r" hr h3.2,
    hOps.scalarEnc_inj "ipa_v" h2.2⟩

lemma spartan_qU_inj
    {F Comm : Type} [FieldModel F] {isOn : Comm → Bool}
    {trOps : ROTranscriptOps F Comm} (hOps : LawfulROTranscriptOps F Comm isOn trOps)
    (pre1 pre2 : ByteArray) (L1 R1 L2 R2 : Comm)
    (hL1 : isOn L1 = true) (hL2 : isOn L2 = true)
    (hR1 : isOn R1 = true) (hR2 : isOn R2 = true)
    (heq : pre1 ++ hOps.pointEnc "ipa_L" L1 ++ hOps.pointEnc "ipa_R" R1 ++
        encodeFramedHeaderBytes transcriptTagRatchet "ipa_round" =
      pre2 ++ hOps.pointEnc "ipa_L" L2 ++ hOps.pointEnc "ipa_R" R2 ++
        encodeFramedHeaderBytes transcriptTagRatchet "ipa_round") :
    L1 = L2 ∧ R1 = R2 := by
  have h1 := (byteArray_append_right_inj_of_size_eq rfl heq).1
  have h2 := byteArray_append_right_inj_of_size_eq
    (by rw [hOps.pointEnc_size, hOps.pointEnc_size]) h1
  have h3 := byteArray_append_right_inj_of_size_eq
    (by rw [hOps.pointEnc_size, hOps.pointEnc_size]) h2.1
  exact ⟨hOps.pointEnc_inj "ipa_L" hL1 hL2 h3.2, hOps.pointEnc_inj "ipa_R" hR1 hR2 h2.2⟩

lemma spartan_qC_inj
    {F Comm : Type} [FieldModel F] {isOn : Comm → Bool}
    {trOps : ROTranscriptOps F Comm} (hOps : LawfulROTranscriptOps F Comm isOn trOps)
    (pre1 pre2 : ByteArray) (rS1 rS2 : Comm)
    (h1 : isOn rS1 = true) (h2 : isOn rS2 = true)
    (heq : pre1 ++ hOps.pointEnc "ipa_schnorr" rS1 ++
        encodeFramedHeaderBytes transcriptTagRatchet "ipa_schnorr" =
      pre2 ++ hOps.pointEnc "ipa_schnorr" rS2 ++
        encodeFramedHeaderBytes transcriptTagRatchet "ipa_schnorr") :
    rS1 = rS2 := by
  have hA := (byteArray_append_right_inj_of_size_eq rfl heq).1
  have hB := (byteArray_append_right_inj_of_size_eq
    (by rw [hOps.pointEnc_size, hOps.pointEnc_size]) hA).2
  exact hOps.pointEnc_inj "ipa_schnorr" h1 h2 hB

lemma checkVerifyInputs_ok_spec
    {F Comm Jac CK Inst : Type} [Zero F]
    (ops : SpartanOps Comm Jac F CK Inst) (side : String)
    (shape : R1CSShape F) (ck : CK) (U : Inst)
    (h : SpartanCore.checkVerifyInputs ops side shape ck U = .ok ()) :
    shape.isWellFormed = true ∧
    (ops.instX U).size = shape.numPub ∧
    shape.ipaKeySize ≤ ops.ckGensSize ck ∧
    ops.ipaOps.affineIsOnCurve (ops.instCommW U) = true ∧
    ops.ipaOps.affineIsOnCurve (ops.instCommE U) = true := by
  simp only [SpartanCore.checkVerifyInputs, throw, throwThe, MonadExceptOf.throw,
    bind, Except.bind, pure, Except.pure, Bool.not_eq_true', bne_iff_ne] at h
  split_ifs at h with h1 h2 h3 h4 h5
  exact ⟨Bool.eq_true_of_not_eq_false h1, not_not.mp h2, Nat.le_of_not_lt h3,
    Bool.eq_true_of_not_eq_false h4, Bool.eq_true_of_not_eq_false h5⟩

/-- Helper: `DecodedSpartanFull.toStage4.slotsThroughC` has exact length `spartanNumRatchets shape`. -/
lemma decodedSpartan_slotsThroughC_length {F : Type} (shape : R1CSShape F)
    (df : DecodedSpartanFull F shape.numRoundsX shape.numRoundsY shape.numRoundsK) :
    df.toStage4.slotsThroughC.length = spartanNumRatchets shape := by
  simp only [DecodedStage4.slotsThroughC, DecodedStage4.slotsThroughW, DecodedStage4.slotsThroughAlpha,
    DecodedSpartanFull.toStage4, spartanNumRatchets, ↓reduceIte, List.length_append,
    List.length_cons, List.length_nil, List.length_map, List.length_finRange]
  omega

/-- Helper: `DecodedSpartanFull.toStage4.slotsThroughAlpha` has exact length `sX + sY + k + 4`. -/
lemma decodedSpartan_slotsThroughAlpha_length {F : Type} (shape : R1CSShape F)
    (df : DecodedSpartanFull F shape.numRoundsX shape.numRoundsY shape.numRoundsK) :
    df.toStage4.slotsThroughAlpha.length = shape.numRoundsX + shape.numRoundsY + shape.numRoundsK + 4 := by
  simp only [DecodedStage4.slotsThroughAlpha, DecodedSpartanFull.toStage4, ↓reduceIte,
    List.length_append, List.length_cons, List.length_nil, List.length_map, List.length_finRange]
  omega

end SpartanAux

/-- Complete deterministic trace record for an accepting run of `spartanProgDet` on tape `ω`. -/
structure SpartanTraceData
    {F Comm Jac CK StdInst RelInst G : Type}
    [FieldModel F] [TranscriptField F] [AddCommGroup G]
    [C : LawfulCommitmentCurve F Comm Jac CK StdInst RelInst G]
    {trOps : ROTranscriptOps F Comm}
    (hOps : LawfulROTranscriptOps F Comm C.ipaOps.affineIsOnCurve trOps)
    (shape : R1CSShape F) (ck : CK)
    (detProver : OracleComp Sha256ROSpec (ROTranscript × RelInst × RelaxedR1CSSNARK Comm F))
    (ω : List Digest32) (v : Stage4View (F × Array F × RelaxedR1CSSNARK Unit F)) where
  trInit : ROTranscript
  U : RelInst
  prf : RelaxedR1CSSNARK Comm F
  forkQs : List ByteArray
  df : DecodedSpartanFull F shape.numRoundsX shape.numRoundsY shape.numRoundsK
  uIpa : Comm
  outerClaims : Fin (shape.numRoundsX + 1) → F
  innerClaims : Fin (shape.numRoundsY + 1) → F
  batchClaims : Fin (shape.numRoundsK + 1) → F
  ratchetQs : List ByteArray
  -- Prover & verifier outputs
  hProver : (detEval (fun _ d => d) default ω detProver ∅ (fun _ => none) #[]).1 = (trInit, U, prf)
  hOut : (detEval (fun _ d => d) default ω (spartanProgDet (C := C) trOps shape ck detProver)
    ∅ (fun _ => none) #[]).1 = some (U, (C.rnifsOps.instU U, C.rnifsOps.instX U, spartanEraseSNARK prf), forkQs)
  hViewProj : v.1 = (C.rnifsOps.instU U, C.rnifsOps.instX U, spartanEraseSNARK prf)
  hViewSlots : v.2.1 = forkQs.filterMap (detEval (fun _ d => d) default ω
    (spartanProgDet (C := C) trOps shape ck detProver) ∅ (fun _ => none) #[]).2.2.1
  hViewAns : v.2.2 = (detEval (fun _ d => d) default ω
    (spartanProgDet (C := C) trOps shape ck detProver) ∅ (fun _ => none) #[]).2.2.2.toList
  -- Decoding succeeds
  hDecodeFull : spartanDecodeFull hOps.modLimbs hOps.ofCanonical hOps.fallbackZero hOps.fallbackOne
    shape.numRoundsX shape.numRoundsY shape.numRoundsK v = some df
  -- Input & curve well-formedness
  hWF : shape.isWellFormed = true
  hXsz : (C.rnifsOps.instX U).size = shape.numPub
  hKeyLen : shape.ipaKeySize ≤ (C.ckGens ck).size
  hCommW_on : C.ipaOps.affineIsOnCurve (C.rnifsOps.instCommW U) = true
  hCommE_on : C.ipaOps.affineIsOnCurve (C.rnifsOps.instCommE U) = true
  hDeriveU : C.deriveU? = some uIpa
  hU_on : C.ipaOps.affineIsOnCurve uIpa = true
  hH_on : C.ipaOps.affineIsOnCurve (C.ckH ck) = true
  hOutSz : prf.outerProof.polys.size = shape.numRoundsX
  hInSz : prf.innerProof.polys.size = shape.numRoundsY
  hBatchSz : prf.batchProof.polys.size = shape.numRoundsK
  hTauSz : df.tau.size = shape.numRoundsX
  hRXSz : df.rX.size = shape.numRoundsX
  hRYSz : df.rY.size = shape.numRoundsY
  hRUSz : df.rU.size = shape.numRoundsK
  hK1 : 1 ≤ shape.numRoundsK
  hK62 : shape.numRoundsK ≤ 62
  hLsz : prf.ipaProof.L.size = shape.numRoundsK
  hRsz : prf.ipaProof.R.size = shape.numRoundsK
  hL_on : prf.ipaProof.L.all C.ipaOps.affineIsOnCurve = true
  hR_on : prf.ipaProof.R.all C.ipaOps.affineIsOnCurve = true
  hrS_on : C.ipaOps.affineIsOnCurve prf.ipaProof.rSchnorr = true
  hw_nz : df.w ≠ 0
  hus_nz : ∀ j : Fin shape.numRoundsK, df.us j ≠ 0
  -- Sumcheck & IPA verification equations
  hOuter0 : outerClaims 0 = 0
  hOuterStep : ∀ i : Fin shape.numRoundsX,
    outerClaims i.succ = UniPolyDeg3.eval (prf.outerProof.polys[i.val]'(by omega))
      (outerClaims i.castSucc) (df.rX.getD i.val 0)
  hOuterFinal : outerClaims (Fin.last shape.numRoundsX) =
    EqPoly.eval df.tau df.rX * (prf.vA * prf.vB - C.rnifsOps.instU U * prf.vC - prf.vE)
  hInner0 : innerClaims 0 = prf.vA + df.rIn * prf.vB + df.rIn * df.rIn * prf.vC
  hInnerStep : ∀ i : Fin shape.numRoundsY,
    innerClaims i.succ = UniPolyDeg2.eval (prf.innerProof.polys[i.val]'(by omega))
      (innerClaims i.castSucc) (df.rY.getD i.val 0)
  hInnerFinal : innerClaims (Fin.last shape.numRoundsY) =
    ((MLE.evalSparseABC shape df.rX df.rY).1 +
        df.rIn * (MLE.evalSparseABC shape df.rX df.rY).2.1 +
        df.rIn * df.rIn * (MLE.evalSparseABC shape df.rX df.rY).2.2) *
      ((1 - df.rY.getD 0 0) * prf.vW +
        df.rY.getD 0 0 * MLE.evalUX (C.rnifsOps.instU U) (C.rnifsOps.instX U) (df.rY.extract 1))
  hBatch0 : batchClaims 0 = prf.vW + df.beta * prf.vE
  hBatchStep : ∀ i : Fin shape.numRoundsK,
    batchClaims i.succ = UniPolyDeg2.eval (prf.batchProof.polys[i.val]'(by omega))
      (batchClaims i.castSucc) (df.rU.getD i.val 0)
  hBatchFinal : batchClaims (Fin.last shape.numRoundsK) =
    prf.wU * EqPoly.eval (MLE.liftPointMSB shape.numRoundsK (df.rY.extract 1)) df.rU +
      df.beta * prf.eU * EqPoly.eval (MLE.liftPointMSB shape.numRoundsK df.rX) df.rU
  hIpaAcc : ipaAcceptsAtChallenges C.ipaOps uIpa (C.ckH ck)
    (SpartanCore.combineCommitments C.ipaOps (C.rnifsOps.instCommW U) (C.rnifsOps.instCommE U) df.alpha)
    (C.commitChecked ck) df.rU (prf.wU + df.alpha * prf.eU) prf.ipaProof.L prf.ipaProof.R
    df.w (Array.ofFn df.us) prf.ipaProof.rSchnorr df.c prf.ipaProof.z1 prf.ipaProof.z2 = true
  -- Complete ratchet chain (length `spartanNumRatchets shape`), births, and seed links
  hRatchetLen : ratchetQs.length = spartanNumRatchets shape
  hForkFilter : forkQs.filter (fun q => !isExpandQuery q) = ratchetQs
  hRatchetBirth : ∀ i : Fin (spartanNumRatchets shape),
    let bF := (detEval (fun _ d => d) default ω (spartanProgDet (C := C) trOps shape ck detProver)
      ∅ (fun _ => none) #[]).2.2.1
    let rF := (detEval (fun _ d => d) default ω (spartanProgDet (C := C) trOps shape ck detProver)
      ∅ (fun _ => none) #[]).2.2.2
    let qi := ratchetQs.getD i.val ByteArray.empty
    let si := df.toStage4.slotsThroughC.getD i.val 0
    bF qi = some si ∧ si < rF.size ∧ (!isExpandQuery qi) = true
  hRatchetStep : ∀ (i : Nat), i + 1 < spartanNumRatchets shape →
    ratchetSeedOf (ratchetQs.getD (i + 1) ByteArray.empty) =
      some (ω.getD (df.toStage4.slotsThroughC.getD i 0) default)
  -- Explicit framing formulas for root, alpha, w, u_j, c
  hQRoot : ∃ pre : ByteArray,
    ratchetQs.getD 0 ByteArray.empty =
      pre ++ hOps.pointEnc "spartan_U_commW" (C.rnifsOps.instCommW U) ++
        hOps.pointEnc "spartan_U_commE" (C.rnifsOps.instCommE U) ++
        hOps.scalarEnc "spartan_U_u" (C.rnifsOps.instU U) ++
        hOps.arrayEnc "spartan_U_x" (C.rnifsOps.instX U) ++
        encodeFramedHeaderBytes transcriptTagRatchet "outer_tau"
  hQOuter : ∀ j : Fin shape.numRoundsX, ∃ pre : ByteArray,
    ratchetQs.getD (1 + j.val) ByteArray.empty =
      pre ++ hOps.arrayEnc (Sumcheck.roundLabel "outer" j.val)
          (let p := prf.outerProof.polys[j.val]'(by omega); #[p.c0, p.c2, p.c3]) ++
        encodeFramedHeaderBytes transcriptTagRatchet (Sumcheck.roundLabel "outer" j.val)
  hQInnerR : ∃ pre : ByteArray,
    ratchetQs.getD (shape.numRoundsX + 1) ByteArray.empty =
      pre ++ hOps.arrayEnc "outer_evals" #[prf.vA, prf.vB, prf.vC, prf.vE] ++
        encodeFramedHeaderBytes transcriptTagRatchet "inner_r"
  hQInner : ∀ j : Fin shape.numRoundsY, ∃ pre : ByteArray,
    ratchetQs.getD (shape.numRoundsX + 2 + j.val) ByteArray.empty =
      pre ++ hOps.arrayEnc (Sumcheck.roundLabel "inner" j.val)
          (let p := prf.innerProof.polys[j.val]'(by omega); #[p.c0, p.c2]) ++
        encodeFramedHeaderBytes transcriptTagRatchet (Sumcheck.roundLabel "inner" j.val)
  hQBatchBeta : ∃ pre : ByteArray,
    ratchetQs.getD (shape.numRoundsX + shape.numRoundsY + 2) ByteArray.empty =
      pre ++ hOps.scalarEnc "inner_vW" prf.vW ++
        encodeFramedHeaderBytes transcriptTagRatchet "batch_beta"
  hQBatch : ∀ j : Fin shape.numRoundsK, ∃ pre : ByteArray,
    ratchetQs.getD (shape.numRoundsX + shape.numRoundsY + 3 + j.val) ByteArray.empty =
      pre ++ hOps.arrayEnc (Sumcheck.roundLabel "batch" j.val)
          (let p := prf.batchProof.polys[j.val]'(by omega); #[p.c0, p.c2]) ++
        encodeFramedHeaderBytes transcriptTagRatchet (Sumcheck.roundLabel "batch" j.val)
  hQAlpha : ∃ pre : ByteArray,
    ratchetQs.getD (shape.numRoundsX + shape.numRoundsY + shape.numRoundsK + 3) ByteArray.empty =
      pre ++ hOps.arrayEnc "batch_evals" #[prf.wU, prf.eU] ++
        encodeFramedHeaderBytes transcriptTagRatchet "ipa_alpha"
  hQW : ∃ pre : ByteArray,
    ratchetQs.getD (shape.numRoundsX + shape.numRoundsY + shape.numRoundsK + 4) ByteArray.empty =
      pre ++ hOps.pointEnc "ipa_U" uIpa ++
        hOps.pointEnc "ipa_C"
          (SpartanCore.combineCommitments C.ipaOps (C.rnifsOps.instCommW U) (C.rnifsOps.instCommE U) df.alpha) ++
        hOps.arrayEnc "ipa_r" df.rU ++ hOps.scalarEnc "ipa_v" (prf.wU + df.alpha * prf.eU) ++
        encodeFramedHeaderBytes transcriptTagRatchet "ipa_u_scale"
  hQU : ∀ j : Fin shape.numRoundsK, ∃ pre : ByteArray,
    ratchetQs.getD (shape.numRoundsX + shape.numRoundsY + shape.numRoundsK + 5 + j.val) ByteArray.empty =
      pre ++ hOps.pointEnc "ipa_L" (prf.ipaProof.L.getD j.val C.ipaOps.affineInf) ++
        hOps.pointEnc "ipa_R" (prf.ipaProof.R.getD j.val C.ipaOps.affineInf) ++
        encodeFramedHeaderBytes transcriptTagRatchet "ipa_round"
  hQC : ∃ pre : ByteArray,
    ratchetQs.getD (shape.numRoundsX + shape.numRoundsY + 2 * shape.numRoundsK + 5) ByteArray.empty =
      pre ++ hOps.pointEnc "ipa_schnorr" prf.ipaProof.rSchnorr ++
        encodeFramedHeaderBytes transcriptTagRatchet "ipa_schnorr"
  -- Exact challenge-from-cache & seed-decided formulas for `outer_tau` and all single-scalar squeezes
  hEvalTau :
    let arr := SpartanAux.evalExpandArray hOps.modLimbs hOps.ofCanonical hOps.fallbackZero
      (detEval (fun _ d => d) default ω (spartanProgDet (C := C) trOps shape ck detProver)
        ∅ (fun _ => none) #[]).2.1 (ω.getD df.rootSlot default) 0 shape.numRoundsX
    arr.1 = df.tau ∧
    (SpartanAux.evalExpandArrayDecided hOps.modLimbs
      (detEval (fun _ d => d) default ω (spartanProgDet (C := C) trOps shape ck detProver)
        ∅ (fun _ => none) #[]).2.1 (ω.getD df.rootSlot default) 0 shape.numRoundsX).1 = true ∧
    (shape.numRoundsX * transcriptSqueezeMaxAttempts < UInt64.size →
      arr.2.2 = true →
      ∃ ctr0 : UInt64,
        ctr0.toNat + transcriptSqueezeMaxAttempts ≤ shape.numRoundsX * transcriptSqueezeMaxAttempts ∧
        ∀ i < transcriptSqueezeMaxAttempts, ∃ d,
          (detEval (fun _ d => d) default ω (spartanProgDet (C := C) trOps shape ck detProver)
            ∅ (fun _ => none) #[]).2.1
            (encodeExpandQueryBytes transcriptExpandDomainTag (ω.getD df.rootSlot default) (ctr0 + i.toUInt64)) = some d ∧
          digestAccepted hOps.modLimbs false d = false)
  hEvalRX : ∀ j : Fin shape.numRoundsX,
    df.rX.getD j.val 0 = SpartanAux.evalExpandDigest hOps.modLimbs hOps.ofCanonical hOps.fallbackZero false
      (detEval (fun _ d => d) default ω (spartanProgDet (C := C) trOps shape ck detProver)
        ∅ (fun _ => none) #[]).2.1 (ω.getD (df.rXSlots j) default) 0 transcriptSqueezeMaxAttempts
  hDecRX : ∀ j : Fin shape.numRoundsX,
    spartanSeedDecided hOps.modLimbs false
      (detEval (fun _ d => d) default ω (spartanProgDet (C := C) trOps shape ck detProver)
        ∅ (fun _ => none) #[]).2.1 (ω.getD (df.rXSlots j) default) = true
  hEvalRIn : df.rIn = SpartanAux.evalExpandDigest hOps.modLimbs hOps.ofCanonical hOps.fallbackZero false
    (detEval (fun _ d => d) default ω (spartanProgDet (C := C) trOps shape ck detProver)
      ∅ (fun _ => none) #[]).2.1 (ω.getD df.rInSlot default) 0 transcriptSqueezeMaxAttempts
  hDecRIn : spartanSeedDecided hOps.modLimbs false
    (detEval (fun _ d => d) default ω (spartanProgDet (C := C) trOps shape ck detProver)
      ∅ (fun _ => none) #[]).2.1 (ω.getD df.rInSlot default) = true
  hEvalRY : ∀ j : Fin shape.numRoundsY,
    df.rY.getD j.val 0 = SpartanAux.evalExpandDigest hOps.modLimbs hOps.ofCanonical hOps.fallbackZero false
      (detEval (fun _ d => d) default ω (spartanProgDet (C := C) trOps shape ck detProver)
        ∅ (fun _ => none) #[]).2.1 (ω.getD (df.rYSlots j) default) 0 transcriptSqueezeMaxAttempts
  hDecRY : ∀ j : Fin shape.numRoundsY,
    spartanSeedDecided hOps.modLimbs false
      (detEval (fun _ d => d) default ω (spartanProgDet (C := C) trOps shape ck detProver)
        ∅ (fun _ => none) #[]).2.1 (ω.getD (df.rYSlots j) default) = true
  hEvalBeta : df.beta = SpartanAux.evalExpandDigest hOps.modLimbs hOps.ofCanonical hOps.fallbackZero false
    (detEval (fun _ d => d) default ω (spartanProgDet (C := C) trOps shape ck detProver)
      ∅ (fun _ => none) #[]).2.1 (ω.getD df.betaSlot default) 0 transcriptSqueezeMaxAttempts
  hDecBeta : spartanSeedDecided hOps.modLimbs false
    (detEval (fun _ d => d) default ω (spartanProgDet (C := C) trOps shape ck detProver)
      ∅ (fun _ => none) #[]).2.1 (ω.getD df.betaSlot default) = true
  hEvalRU : ∀ j : Fin shape.numRoundsK,
    df.rU.getD j.val 0 = SpartanAux.evalExpandDigest hOps.modLimbs hOps.ofCanonical hOps.fallbackZero false
      (detEval (fun _ d => d) default ω (spartanProgDet (C := C) trOps shape ck detProver)
        ∅ (fun _ => none) #[]).2.1 (ω.getD (df.rUSlots j) default) 0 transcriptSqueezeMaxAttempts
  hDecRU : ∀ j : Fin shape.numRoundsK,
    spartanSeedDecided hOps.modLimbs false
      (detEval (fun _ d => d) default ω (spartanProgDet (C := C) trOps shape ck detProver)
        ∅ (fun _ => none) #[]).2.1 (ω.getD (df.rUSlots j) default) = true
  hEvalAlpha : df.alpha = SpartanAux.evalExpandDigest hOps.modLimbs hOps.ofCanonical hOps.fallbackZero false
    (detEval (fun _ d => d) default ω (spartanProgDet (C := C) trOps shape ck detProver)
      ∅ (fun _ => none) #[]).2.1 (ω.getD df.alphaSlot default) 0 transcriptSqueezeMaxAttempts
  hDecAlpha : spartanSeedDecided hOps.modLimbs false
    (detEval (fun _ d => d) default ω (spartanProgDet (C := C) trOps shape ck detProver)
      ∅ (fun _ => none) #[]).2.1 (ω.getD df.alphaSlot default) = true
  hEvalW : df.w = SpartanAux.evalExpandDigest hOps.modLimbs hOps.ofCanonical hOps.fallbackOne true
    (detEval (fun _ d => d) default ω (spartanProgDet (C := C) trOps shape ck detProver)
      ∅ (fun _ => none) #[]).2.1 (ω.getD df.wSlot default) 0 transcriptSqueezeMaxAttempts
  hDecW : spartanSeedDecided hOps.modLimbs true
    (detEval (fun _ d => d) default ω (spartanProgDet (C := C) trOps shape ck detProver)
      ∅ (fun _ => none) #[]).2.1 (ω.getD df.wSlot default) = true
  hEvalU : ∀ j : Fin shape.numRoundsK,
    df.us j = SpartanAux.evalExpandDigest hOps.modLimbs hOps.ofCanonical hOps.fallbackOne true
      (detEval (fun _ d => d) default ω (spartanProgDet (C := C) trOps shape ck detProver)
        ∅ (fun _ => none) #[]).2.1 (ω.getD (df.uSlots j) default) 0 transcriptSqueezeMaxAttempts
  hDecU : ∀ j : Fin shape.numRoundsK,
    spartanSeedDecided hOps.modLimbs true
      (detEval (fun _ d => d) default ω (spartanProgDet (C := C) trOps shape ck detProver)
        ∅ (fun _ => none) #[]).2.1 (ω.getD (df.uSlots j) default) = true
  hEvalC : df.c = SpartanAux.evalExpandDigest hOps.modLimbs hOps.ofCanonical hOps.fallbackZero false
    (detEval (fun _ d => d) default ω (spartanProgDet (C := C) trOps shape ck detProver)
      ∅ (fun _ => none) #[]).2.1 (ω.getD df.cSlot default) 0 transcriptSqueezeMaxAttempts
  hDecC : spartanSeedDecided hOps.modLimbs false
    (detEval (fun _ d => d) default ω (spartanProgDet (C := C) trOps shape ck detProver)
      ∅ (fun _ => none) #[]).2.1 (ω.getD df.cSlot default) = true
  hUExpandBeforeNext : ∀ (j : Fin shape.numRoundsK), j.val + 1 < shape.numRoundsK →
    ∃ pref suf,
      forkQs = pref ++ ratchetQs.getD (shape.numRoundsX + shape.numRoundsY + shape.numRoundsK + 5 + (j.val + 1)) ByteArray.empty :: suf ∧
      pref.filter (fun q => !isExpandQuery q) =
        ratchetQs.take (shape.numRoundsX + shape.numRoundsY + shape.numRoundsK + 5 + (j.val + 1)) ∧
      ∀ c' : Sha256ROSpec.QueryCache,
        (∀ q' ∈ pref, c' q' = (detEval (fun _ d => d) default ω (spartanProgDet (C := C) trOps shape ck detProver)
          ∅ (fun _ => none) #[]).2.1 q') →
        spartanSeedDecided hOps.modLimbs true c' (ω.getD (df.uSlots j) default) = true

namespace SpartanAux

/-- Helper for indexing into concatenated lists `l1 ++ l2`. -/
lemma list_getD_append_left {α : Type} (l1 l2 : List α) (i : Nat) (d : α) (hi : i < l1.length) :
    (l1 ++ l2).getD i d = l1.getD i d := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_append_left hi]

lemma list_getD_append_right {α : Type} (l1 l2 : List α) (i : Nat) (d : α) (hi : l1.length ≤ i) :
    (l1 ++ l2).getD i d = l2.getD (i - l1.length) d := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_append_right hi]

lemma list_getD_map_finRange {α : Type} (n : Nat) (f : Fin n → α) (i : Nat) (hi : i < n) (d : α) :
    ((List.finRange n).map f).getD i d = f ⟨i, hi⟩ := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simp [hi])]
  simp

/-- Compositional invariant for a contiguous block of ratchet queries and their birth slots. -/
def RatchetChainOk (bF : ByteArray → Option Nat) (rFSize : Nat) (ω : List Digest32)
    (qs : List ByteArray) (bs : List Nat) : Prop :=
  qs.length = bs.length ∧
  (∀ i, i < qs.length →
    bF (qs.getD i ByteArray.empty) = some (bs.getD i 0) ∧
    bs.getD i 0 < rFSize ∧
    (!isExpandQuery (qs.getD i ByteArray.empty)) = true) ∧
  (∀ i, i + 1 < qs.length →
    ratchetSeedOf (qs.getD (i + 1) ByteArray.empty) = some (ω.getD (bs.getD i 0) default))

lemma ratchetChainOk_singleton {bF : ByteArray → Option Nat} {rFSize : Nat} {ω : List Digest32}
    {q : ByteArray} {b : Nat}
    (hb : bF q = some b) (hlt : b < rFSize) (hne : (!isExpandQuery q) = true) :
    RatchetChainOk bF rFSize ω [q] [b] := by
  refine ⟨rfl, fun i hi => ?_, fun i hi => by simp at hi⟩
  have h0 : i = 0 := by simp at hi; omega
  subst h0; exact ⟨hb, hlt, hne⟩

lemma ratchetChainOk_append {bF : ByteArray → Option Nat} {rFSize : Nat} {ω : List Digest32}
    {qs1 qs2 : List ByteArray} {bs1 bs2 : List Nat}
    (h1 : RatchetChainOk bF rFSize ω qs1 bs1) (h2 : RatchetChainOk bF rFSize ω qs2 bs2)
    (_hne1 : 0 < qs1.length)
    (hseam : 0 < qs2.length →
      ratchetSeedOf (qs2.getD 0 ByteArray.empty) = some (ω.getD (bs1.getD (qs1.length - 1) 0) default)) :
    RatchetChainOk bF rFSize ω (qs1 ++ qs2) (bs1 ++ bs2) := by
  have hlen1 := h1.1
  have hlen2 := h2.1
  refine ⟨by simp [hlen1, hlen2], fun i hi => ?_, fun i hi => ?_⟩
  · simp only [List.length_append] at hi
    by_cases hlt : i < qs1.length
    · rw [list_getD_append_left qs1 qs2 i _ hlt, list_getD_append_left bs1 bs2 i _ (by omega)]
      exact h1.2.1 i hlt
    · have hge : qs1.length ≤ i := Nat.le_of_not_lt hlt
      rw [list_getD_append_right qs1 qs2 i _ hge, list_getD_append_right bs1 bs2 i _ (by omega), ← hlen1]
      exact h2.2.1 (i - qs1.length) (by omega)
  · simp only [List.length_append] at hi
    by_cases hlt : i + 1 < qs1.length
    · rw [list_getD_append_left qs1 qs2 (i + 1) _ hlt, list_getD_append_left bs1 bs2 i _ (by omega)]
      exact h1.2.2 i hlt
    · by_cases heq : i + 1 = qs1.length
      · have hpos2 : 0 < qs2.length := by omega
        rw [list_getD_append_right qs1 qs2 (i + 1) _ (by omega), heq, Nat.sub_self,
          list_getD_append_left bs1 bs2 i _ (by omega)]
        have hiEq : i = qs1.length - 1 := by omega
        rw [hiEq]; exact hseam hpos2
      · rw [list_getD_append_right qs1 qs2 (i + 1) _ (by omega),
          list_getD_append_right bs1 bs2 i _ (by omega), ← hlen1]
        have hsub : i + 1 - qs1.length = (i - qs1.length) + 1 := by omega
        rw [hsub]
        exact h2.2.2 (i - qs1.length) (by omega)

lemma ratchetChainOk_of_block {bF : ByteArray → Option Nat} {rFSize : Nat} {ω : List Digest32}
    {n : Nat} {qs : List ByteArray} {bs : List Nat}
    (hqLen : qs.length = n) (hbLen : bs.length = n)
    (hbirth : ∀ i : Fin n,
      bF (qs.getD i.val ByteArray.empty) = some (bs.getD i.val 0) ∧
      bs.getD i.val 0 < rFSize ∧
      (!isExpandQuery (qs.getD i.val ByteArray.empty)) = true)
    (hstep : ∀ i : Fin n, i.val ≠ 0 →
      ratchetSeedOf (qs.getD i.val ByteArray.empty) = some (ω.getD (bs.getD (i.val - 1) 0) default)) :
    RatchetChainOk bF rFSize ω qs bs := by
  refine ⟨by omega, fun i hi => hbirth ⟨i, by omega⟩, fun i hi => ?_⟩
  have h := hstep ⟨i + 1, by rw [← hqLen]; exact hi⟩ (Nat.succ_ne_zero i)
  simpa using h

lemma spartan_decodeFull_of_parsers {F : Type}
    (modLimbs : Limbs4) (ofCanonical : Limbs4 → F) (fallbackZero fallbackOne : F)
    (sX sY k : Nat) (uVal : F) (xVal : Array F) (prf : RelaxedR1CSSNARK Unit F)
    (ans : List Digest32)
    (sTau sOut sIn sY' sBeta sBatch sAlpha sIPA : List Nat)
    (bRoot bIn bBeta bAlpha bW bC : Nat)
    (tau rX rY rU usArr : Array F) (rXBs rYBs rUBs uBs : Array Nat)
    (rIn beta alpha wVal cVal : F)
    (hrXBs : rXBs.size = sX) (hrYBs : rYBs.size = sY) (hrUBs : rUBs.size = k)
    (huBs : uBs.size = k) (husArr : usArr.size = k)
    (h1 : ∀ rest, parseSqueezeArraySlot modLimbs ofCanonical fallbackZero ans sX (sTau ++ rest) = some (bRoot, tau, rest))
    (h2 : ∀ rest, parseSqueezeSeqSlot modLimbs ofCanonical fallbackZero false ans sX (sOut ++ rest) = some (rXBs, rX, rest))
    (h3 : ∀ rest, parseSqueezeSlot modLimbs ofCanonical fallbackZero false ans (sIn ++ rest) = some (bIn, rIn, rest))
    (h4 : ∀ rest, parseSqueezeSeqSlot modLimbs ofCanonical fallbackZero false ans sY (sY' ++ rest) = some (rYBs, rY, rest))
    (h5 : ∀ rest, parseSqueezeSlot modLimbs ofCanonical fallbackZero false ans (sBeta ++ rest) = some (bBeta, beta, rest))
    (h6 : ∀ rest, parseSqueezeSeqSlot modLimbs ofCanonical fallbackZero false ans k (sBatch ++ rest) = some (rUBs, rU, rest))
    (h7 : ∀ rest, parseSqueezeSlot modLimbs ofCanonical fallbackZero false ans (sAlpha ++ rest) = some (bAlpha, alpha, rest))
    (h8 : (do
        let (bW', w', s1) ← parseSqueezeSlot modLimbs ofCanonical fallbackOne true ans sIPA
        let (uBs', us', s2) ← parseSqueezeSeqSlot modLimbs ofCanonical fallbackOne true ans k s1
        let (bC', c', s3) ← parseSqueezeSlot modLimbs ofCanonical fallbackZero false ans s2
        some (bW', w', uBs', us', bC', c', s3)) = some (bW, wVal, uBs, usArr, bC, cVal, [])) :
    spartanDecodeFull modLimbs ofCanonical fallbackZero fallbackOne sX sY k
      ((uVal, xVal, prf), sTau ++ (sOut ++ (sIn ++ (sY' ++ (sBeta ++ (sBatch ++ (sAlpha ++ sIPA)))))), ans) =
    some {
      rootSlot := bRoot, tau
      rXSlots := fun i => rXBs[i.val]'(hrXBs.symm ▸ i.isLt), rX
      rInSlot := bIn, rIn
      rYSlots := fun i => rYBs[i.val]'(hrYBs.symm ▸ i.isLt), rY
      betaSlot := bBeta, beta
      rUSlots := fun i => rUBs[i.val]'(hrUBs.symm ▸ i.isLt), rU
      alphaSlot := bAlpha, alpha
      wSlot := bW, w := wVal
      uSlots := fun i => uBs[i.val]'(huBs.symm ▸ i.isLt)
      us := fun i => usArr[i.val]'(husArr.symm ▸ i.isLt)
      cSlot := bC, c := cVal
      z1 := prf.ipaProof.z1, z2 := prf.ipaProof.z2, wU := prf.wU, eU := prf.eU
    } := by
  unfold spartanDecodeFull
  dsimp only
  rw [h1]; change Option.bind (parseSqueezeSeqSlot _ _ _ _ _ _ _) _ = _
  rw [h2]; change Option.bind (parseSqueezeSlot _ _ _ _ _ _) _ = _
  rw [h3]; change Option.bind (parseSqueezeSeqSlot _ _ _ _ _ _ _) _ = _
  rw [h4]; change Option.bind (parseSqueezeSlot _ _ _ _ _ _) _ = _
  rw [h5]; change Option.bind (parseSqueezeSeqSlot _ _ _ _ _ _ _) _ = _
  rw [h6]; change Option.bind (parseSqueezeSlot _ _ _ _ _ _) _ = _
  rw [h7]; change Option.bind (parseSqueezeSlot _ _ _ _ _ _) _ = _
  cases hW1 : parseSqueezeSlot modLimbs ofCanonical fallbackOne true ans sIPA with
  | none => rw [hW1] at h8; cases h8
  | some pW =>
      rcases pW with ⟨bW', w', s1⟩
      rw [hW1] at h8
      change Option.bind (parseSqueezeSeqSlot _ _ _ _ _ _ _) _ = _ at h8 ⊢
      cases hU1 : parseSqueezeSeqSlot modLimbs ofCanonical fallbackOne true ans k s1 with
      | none => rw [hU1] at h8; cases h8
      | some pU =>
          rcases pU with ⟨uBs', us', s2⟩
          rw [hU1] at h8
          change Option.bind (parseSqueezeSlot _ _ _ _ _ _) _ = _ at h8 ⊢
          cases hC1 : parseSqueezeSlot modLimbs ofCanonical fallbackZero false ans s2 with
          | none => rw [hC1] at h8; cases h8
          | some pC =>
              rcases pC with ⟨bC', c', s3⟩
              rw [hC1] at h8
              simp only [Option.bind_some, Option.some.injEq, Prod.mk.injEq] at h8
              rcases h8 with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
              simp only [Option.bind_some, hrXBs, hrYBs, hrUBs, huBs, husArr, ↓reduceDIte]

lemma spartan_ratchetChain_assemble
    {bF : ByteArray → Option Nat} {rFSize : Nat} {ω : List Digest32}
    {sX sY k : Nat} (hsX : 1 ≤ sX) (hsY : 2 ≤ sY) (hk : 1 ≤ k)
    {qRoot qIn qBeta qAlpha qW qC : ByteArray}
    {qOut qY qBatch qUs : List ByteArray}
    {bRoot bIn bBeta bAlpha bW bC : Nat}
    {sXList sYList sUList sIpaUList : List Nat}
    (hqOut : qOut.length = sX) (hqY : qY.length = sY) (hqBatch : qBatch.length = k) (hqUs : qUs.length = k)
    (hsXLen : sXList.length = sX) (hsYLen : sYList.length = sY) (hsULen : sUList.length = k)
    (hsIULen : sIpaUList.length = k)
    (hcRoot : RatchetChainOk bF rFSize ω [qRoot] [bRoot])
    (hcOut : RatchetChainOk bF rFSize ω qOut sXList)
    (hcIn : RatchetChainOk bF rFSize ω [qIn] [bIn])
    (hcY : RatchetChainOk bF rFSize ω qY sYList)
    (hcBeta : RatchetChainOk bF rFSize ω [qBeta] [bBeta])
    (hcBatch : RatchetChainOk bF rFSize ω qBatch sUList)
    (hcAlpha : RatchetChainOk bF rFSize ω [qAlpha] [bAlpha])
    (hcW : RatchetChainOk bF rFSize ω [qW] [bW])
    (hcUs : RatchetChainOk bF rFSize ω qUs sIpaUList)
    (hcC : RatchetChainOk bF rFSize ω [qC] [bC])
    (hSeam1 : ratchetSeedOf (qOut.getD 0 ByteArray.empty) = some (ω.getD bRoot default))
    (hSeam2 : ratchetSeedOf qIn = some (ω.getD (sXList.getD (sX - 1) 0) default))
    (hSeam3 : ratchetSeedOf (qY.getD 0 ByteArray.empty) = some (ω.getD bIn default))
    (hSeam4 : ratchetSeedOf qBeta = some (ω.getD (sYList.getD (sY - 1) 0) default))
    (hSeam5 : ratchetSeedOf (qBatch.getD 0 ByteArray.empty) = some (ω.getD bBeta default))
    (hSeam6 : ratchetSeedOf qAlpha = some (ω.getD (sUList.getD (k - 1) 0) default))
    (hSeam7 : ratchetSeedOf qW = some (ω.getD bAlpha default))
    (hSeam8 : ratchetSeedOf (qUs.getD 0 ByteArray.empty) = some (ω.getD bW default))
    (hSeam9 : ratchetSeedOf qC = some (ω.getD (sIpaUList.getD (k - 1) 0) default)) :
    let ratchetQs := [qRoot] ++ qOut ++ [qIn] ++ qY ++ [qBeta] ++ qBatch ++ [qAlpha] ++ [qW] ++ qUs ++ [qC]
    let slots := [bRoot] ++ sXList ++ [bIn] ++ sYList ++ [bBeta] ++ sUList ++ [bAlpha] ++ [bW] ++ sIpaUList ++ [bC]
    RatchetChainOk bF rFSize ω ratchetQs slots ∧
    ratchetQs.getD 0 ByteArray.empty = qRoot ∧
    (∀ j : Fin sX, ratchetQs.getD (1 + j.val) ByteArray.empty = qOut.getD j.val ByteArray.empty) ∧
    ratchetQs.getD (sX + 1) ByteArray.empty = qIn ∧
    (∀ j : Fin sY, ratchetQs.getD (sX + 2 + j.val) ByteArray.empty = qY.getD j.val ByteArray.empty) ∧
    ratchetQs.getD (sX + sY + 2) ByteArray.empty = qBeta ∧
    (∀ j : Fin k, ratchetQs.getD (sX + sY + 3 + j.val) ByteArray.empty = qBatch.getD j.val ByteArray.empty) ∧
    ratchetQs.getD (sX + sY + k + 3) ByteArray.empty = qAlpha ∧
    ratchetQs.getD (sX + sY + k + 4) ByteArray.empty = qW ∧
    (∀ j : Fin k, ratchetQs.getD (sX + sY + k + 5 + j.val) ByteArray.empty = qUs.getD j.val ByteArray.empty) ∧
    ratchetQs.getD (sX + sY + 2 * k + 5) ByteArray.empty = qC := by
  dsimp only
  have hc1 := ratchetChainOk_append hcRoot hcOut (by simp) (fun _ => hSeam1)
  have hc2 := ratchetChainOk_append hc1 hcIn (by simp) (fun _ => by
    rw [list_getD_append_right [bRoot] sXList _ _ (by simp [hqOut]; omega)]
    have hsub : ([qRoot] ++ qOut).length - 1 - [bRoot].length = sX - 1 := by simp [hqOut]
    rw [hsub]; exact hSeam2)
  have hc3 := ratchetChainOk_append hc2 hcY (by simp) (fun _ => by
    rw [list_getD_append_right _ [bIn] _ _ (by simp [hqOut, hsXLen])]
    have hsub : ([qRoot] ++ qOut ++ [qIn]).length - 1 - ([bRoot] ++ sXList).length = 0 := by simp [hqOut, hsXLen]
    rw [hsub]; exact hSeam3)
  have hc4 := ratchetChainOk_append hc3 hcBeta (by simp) (fun _ => by
    rw [list_getD_append_right _ sYList _ _ (by simp [hqOut, hqY, hsXLen]; omega)]
    have hsub : ([qRoot] ++ qOut ++ [qIn] ++ qY).length - 1 - ([bRoot] ++ sXList ++ [bIn]).length = sY - 1 := by
      simp [hqOut, hqY, hsXLen]; omega
    rw [hsub]; exact hSeam4)
  have hc5 := ratchetChainOk_append hc4 hcBatch (by simp) (fun _ => by
    rw [list_getD_append_right _ [bBeta] _ _ (by simp [hqOut, hqY, hsXLen, hsYLen])]
    have hsub : ([qRoot] ++ qOut ++ [qIn] ++ qY ++ [qBeta]).length - 1 -
        ([bRoot] ++ sXList ++ [bIn] ++ sYList).length = 0 := by simp [hqOut, hqY, hsXLen, hsYLen]; omega
    rw [hsub]; exact hSeam5)
  have hc6 := ratchetChainOk_append hc5 hcAlpha (by simp) (fun _ => by
    rw [list_getD_append_right _ sUList _ _ (by simp [hqOut, hqY, hqBatch, hsXLen, hsYLen]; omega)]
    have hsub : ([qRoot] ++ qOut ++ [qIn] ++ qY ++ [qBeta] ++ qBatch).length - 1 -
        ([bRoot] ++ sXList ++ [bIn] ++ sYList ++ [bBeta]).length = k - 1 := by
      simp [hqOut, hqY, hqBatch, hsXLen, hsYLen]; omega
    rw [hsub]; exact hSeam6)
  have hc7 := ratchetChainOk_append hc6 hcW (by simp) (fun _ => by
    rw [list_getD_append_right _ [bAlpha] _ _ (by simp [hqOut, hqY, hqBatch, hsXLen, hsYLen, hsULen])]
    have hsub : ([qRoot] ++ qOut ++ [qIn] ++ qY ++ [qBeta] ++ qBatch ++ [qAlpha]).length - 1 -
        ([bRoot] ++ sXList ++ [bIn] ++ sYList ++ [bBeta] ++ sUList).length = 0 := by
      simp [hqOut, hqY, hqBatch, hsXLen, hsYLen, hsULen]; omega
    rw [hsub]; exact hSeam7)
  have hc8 := ratchetChainOk_append hc7 hcUs (by simp) (fun _ => by
    rw [list_getD_append_right _ [bW] _ _ (by simp [hqOut, hqY, hqBatch, hsXLen, hsYLen, hsULen])]
    have hsub : ([qRoot] ++ qOut ++ [qIn] ++ qY ++ [qBeta] ++ qBatch ++ [qAlpha] ++ [qW]).length - 1 -
        ([bRoot] ++ sXList ++ [bIn] ++ sYList ++ [bBeta] ++ sUList ++ [bAlpha]).length = 0 := by
      simp [hqOut, hqY, hqBatch, hsXLen, hsYLen, hsULen]; omega
    rw [hsub]; exact hSeam8)
  have hcAll := ratchetChainOk_append hc8 hcC (by simp) (fun _ => by
    rw [list_getD_append_right _ sIpaUList _ _ (by simp [hqOut, hqY, hqBatch, hqUs, hsXLen, hsYLen, hsULen]; omega)]
    have hsub : ([qRoot] ++ qOut ++ [qIn] ++ qY ++ [qBeta] ++ qBatch ++ [qAlpha] ++ [qW] ++ qUs).length - 1 -
        ([bRoot] ++ sXList ++ [bIn] ++ sYList ++ [bBeta] ++ sUList ++ [bAlpha] ++ [bW]).length = k - 1 := by
      simp [hqOut, hqY, hqBatch, hqUs, hsXLen, hsYLen, hsULen]; omega
    rw [hsub]; exact hSeam9)
  refine ⟨hcAll, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [list_getD_append_left _ _ _ _ (by simp [hqOut, hqY, hqBatch, hqUs]),
      list_getD_append_left _ _ _ _ (by simp [hqOut, hqY, hqBatch]),
      list_getD_append_left _ _ _ _ (by simp [hqOut, hqY, hqBatch]),
      list_getD_append_left _ _ _ _ (by simp [hqOut, hqY, hqBatch]),
      list_getD_append_left _ _ _ _ (by simp [hqOut, hqY]),
      list_getD_append_left _ _ _ _ (by simp [hqOut, hqY]),
      list_getD_append_left _ _ _ _ (by simp [hqOut]),
      list_getD_append_left _ _ _ _ (by simp [hqOut]),
      list_getD_append_left _ _ _ _ (by simp)]
    rfl
  · intro j
    rw [list_getD_append_left _ _ _ _ (by simp [hqOut, hqY, hqBatch, hqUs]; have := j.isLt; omega),
      list_getD_append_left _ _ _ _ (by simp [hqOut, hqY, hqBatch]; have := j.isLt; omega),
      list_getD_append_left _ _ _ _ (by simp [hqOut, hqY, hqBatch]; have := j.isLt; omega),
      list_getD_append_left _ _ _ _ (by simp [hqOut, hqY, hqBatch]; have := j.isLt; omega),
      list_getD_append_left _ _ _ _ (by simp [hqOut, hqY]; have := j.isLt; omega),
      list_getD_append_left _ _ _ _ (by simp [hqOut, hqY]; have := j.isLt; omega),
      list_getD_append_left _ _ _ _ (by simp [hqOut]; have := j.isLt; omega),
      list_getD_append_left _ _ _ _ (by simp [hqOut]; have := j.isLt; omega),
      list_getD_append_right _ _ _ _ (by simp)]
    have hsub : 1 + j.val - [qRoot].length = j.val := by simp
    rw [hsub]
  · rw [list_getD_append_left _ _ _ _ (by simp [hqOut, hqY, hqBatch, hqUs]),
      list_getD_append_left _ _ _ _ (by simp [hqOut, hqY, hqBatch]),
      list_getD_append_left _ _ _ _ (by simp [hqOut, hqY, hqBatch]),
      list_getD_append_left _ _ _ _ (by simp [hqOut, hqY, hqBatch]),
      list_getD_append_left _ _ _ _ (by simp [hqOut, hqY]),
      list_getD_append_left _ _ _ _ (by simp [hqOut, hqY]),
      list_getD_append_left _ _ _ _ (by simp [hqOut]),
      list_getD_append_right _ _ _ _ (by simp [hqOut])]
    have hsub : sX + 1 - ([qRoot] ++ qOut).length = 0 := by simp [hqOut]
    rw [hsub]; rfl
  · intro j
    rw [list_getD_append_left _ _ _ _ (by simp [hqOut, hqY, hqBatch, hqUs]; have := j.isLt; omega),
      list_getD_append_left _ _ _ _ (by simp [hqOut, hqY, hqBatch]; have := j.isLt; omega),
      list_getD_append_left _ _ _ _ (by simp [hqOut, hqY, hqBatch]; have := j.isLt; omega),
      list_getD_append_left _ _ _ _ (by simp [hqOut, hqY, hqBatch]; have := j.isLt; omega),
      list_getD_append_left _ _ _ _ (by simp [hqOut, hqY]; have := j.isLt; omega),
      list_getD_append_left _ _ _ _ (by simp [hqOut, hqY]; have := j.isLt; omega),
      list_getD_append_right _ _ _ _ (by simp [hqOut])]
    have hsub : sX + 2 + j.val - ([qRoot] ++ qOut ++ [qIn]).length = j.val := by simp [hqOut]
    rw [hsub]
  · rw [list_getD_append_left _ _ _ _ (by simp [hqOut, hqY, hqBatch, hqUs]; omega),
      list_getD_append_left _ _ _ _ (by simp [hqOut, hqY, hqBatch]; omega),
      list_getD_append_left _ _ _ _ (by simp [hqOut, hqY, hqBatch]; omega),
      list_getD_append_left _ _ _ _ (by simp [hqOut, hqY, hqBatch]; omega),
      list_getD_append_left _ _ _ _ (by simp [hqOut, hqY]; omega),
      list_getD_append_right _ _ _ _ (by simp [hqOut, hqY]; omega)]
    have hsub : sX + sY + 2 - ([qRoot] ++ qOut ++ [qIn] ++ qY).length = 0 := by simp [hqOut, hqY]
    rw [hsub]; rfl
  · intro j
    rw [list_getD_append_left _ _ _ _ (by simp [hqOut, hqY, hqBatch, hqUs]; have := j.isLt; omega),
      list_getD_append_left _ _ _ _ (by simp [hqOut, hqY, hqBatch]; have := j.isLt; omega),
      list_getD_append_left _ _ _ _ (by simp [hqOut, hqY, hqBatch]; have := j.isLt; omega),
      list_getD_append_left _ _ _ _ (by simp [hqOut, hqY, hqBatch]; have := j.isLt; omega),
      list_getD_append_right _ _ _ _ (by simp [hqOut, hqY]; omega)]
    have hsub : sX + sY + 3 + j.val - ([qRoot] ++ qOut ++ [qIn] ++ qY ++ [qBeta]).length = j.val := by
      simp [hqOut, hqY]; omega
    rw [hsub]
  · rw [list_getD_append_left _ _ _ _ (by simp [hqOut, hqY, hqBatch, hqUs]; omega),
      list_getD_append_left _ _ _ _ (by simp [hqOut, hqY, hqBatch]; omega),
      list_getD_append_left _ _ _ _ (by simp [hqOut, hqY, hqBatch]; omega),
      list_getD_append_right _ _ _ _ (by simp [hqOut, hqY, hqBatch]; omega)]
    have hsub : sX + sY + k + 3 - ([qRoot] ++ qOut ++ [qIn] ++ qY ++ [qBeta] ++ qBatch).length = 0 := by
      simp [hqOut, hqY, hqBatch]; omega
    rw [hsub]; rfl
  · rw [list_getD_append_left _ _ _ _ (by simp [hqOut, hqY, hqBatch, hqUs]; omega),
      list_getD_append_left _ _ _ _ (by simp [hqOut, hqY, hqBatch]; omega),
      list_getD_append_right _ _ _ _ (by simp [hqOut, hqY, hqBatch]; omega)]
    have hsub : sX + sY + k + 4 - ([qRoot] ++ qOut ++ [qIn] ++ qY ++ [qBeta] ++ qBatch ++ [qAlpha]).length = 0 := by
      simp [hqOut, hqY, hqBatch]; omega
    rw [hsub]; rfl
  · intro j
    rw [list_getD_append_left _ _ _ _ (by simp [hqOut, hqY, hqBatch, hqUs]; have := j.isLt; omega),
      list_getD_append_right _ _ _ _ (by simp [hqOut, hqY, hqBatch]; omega)]
    have hsub : sX + sY + k + 5 + j.val -
        ([qRoot] ++ qOut ++ [qIn] ++ qY ++ [qBeta] ++ qBatch ++ [qAlpha] ++ [qW]).length = j.val := by
      simp [hqOut, hqY, hqBatch]; omega
    rw [hsub]
  · rw [list_getD_append_right _ _ _ _ (by simp [hqOut, hqY, hqBatch, hqUs]; omega)]
    have hsub : sX + sY + 2 * k + 5 -
        ([qRoot] ++ qOut ++ [qIn] ++ qY ++ [qBeta] ++ qBatch ++ [qAlpha] ++ [qW] ++ qUs).length = 0 := by
      simp [hqOut, hqY, hqBatch, hqUs]; omega
    rw [hsub]; rfl

end SpartanAux

/-- Master deterministic trace theorem for `spartanProgDet` (Deliverable 4): every accepting
`runView (spartanProgDet ...) ω = some v` yields a complete `SpartanTraceData`. -/
theorem spartan_trace_spec
    {F Comm Jac CK StdInst RelInst G : Type}
    [FieldModel F] [TranscriptField F] [AddCommGroup G]
    [C : LawfulCommitmentCurve F Comm Jac CK StdInst RelInst G]
    {trOps : ROTranscriptOps F Comm}
    (hOps : LawfulROTranscriptOps F Comm C.ipaOps.affineIsOnCurve trOps)
    (shape : R1CSShape F) (ck : CK)
    (detProver : OracleComp Sha256ROSpec (ROTranscript × RelInst × RelaxedR1CSSNARK Comm F))
    (ω : List Digest32) (v : Stage4View (F × Array F × RelaxedR1CSSNARK Unit F))
    (hRun : runView (spartanProgDet (C := C) trOps shape ck detProver) ω = some v) :
    Nonempty (SpartanTraceData (C := C) hOps shape ck detProver ω v) := by
  dsimp only [runView, evalDetPure] at hRun
  have hDetBind := detEval_bind (fun _ d => d) default ω detProver
    (spartanVerifDet (C := C) trOps shape ck) ∅ (fun _ => none) #[]
  have hstP := SpartanAux.detEval_state_inv ω detProver ∅ (fun _ => none) #[]
    (SpartanAux.detStateInv_empty ω)
  generalize hrP : detEval (fun _ d => d) default ω detProver ∅ (fun _ => none) #[] = rP at hDetBind hstP
  dsimp only at hDetBind hstP
  rcases hP1 : rP.1 with ⟨trInit, U, prf⟩
  rw [hP1] at hDetBind
  dsimp only [spartanVerifDet] at hDetBind
  conv_rhs at hDetBind => rw [detEval_bind]; dsimp only; rw [detEval_pure]
  have hstVer := SpartanAux.detEval_state_inv ω
    (withForkLog (romVerifySpartan C.spartanOps trOps C.side C.deriveU? C.ckH
      C.commitChecked shape ck trInit U prf)) rP.2.1 rP.2.2.1 rP.2.2.2 hstP.1
  generalize hrVer : detEval (fun _ d => d) default ω
    (withForkLog (romVerifySpartan C.spartanOps trOps C.side C.deriveU? C.ckH
      C.commitChecked shape ck trInit U prf)) rP.2.1 rP.2.2.1 rP.2.2.2 = rVer at hDetBind hstVer
  dsimp only at hDetBind hstVer
  have hVerOk : rVer.1.1.isOk = true := by
    by_contra hne
    have hf : rVer.1.1.isOk = false := Bool.eq_false_iff.mpr hne
    dsimp only [spartanProgDet] at hRun
    rw [hDetBind] at hRun
    simp [hf] at hRun
  cases hVerVal : rVer.1.1 with
  | error err => rw [hVerVal] at hVerOk; cases hVerOk
  | ok trEnd =>
      have hDetFull : detEval (fun _ d => d) default ω
          (spartanProgDet (C := C) trOps shape ck detProver) ∅ (fun _ => none) #[] =
          (some (U, (C.rnifsOps.instU U, C.rnifsOps.instX U, spartanEraseSNARK prf), rVer.1.2), rVer.2) := by
        dsimp only [spartanProgDet]
        rw [hDetBind, hVerOk]
        simp only [↓reduceIte]
      have hv_eq : v = ((C.rnifsOps.instU U, C.rnifsOps.instX U, spartanEraseSNARK prf),
          rVer.1.2.filterMap rVer.2.2.1, rVer.2.2.2.toList) := by
        rw [hDetFull] at hRun
        simp only [Option.map_some, Option.some.injEq] at hRun
        exact hRun.symm
      set cF := rVer.2.1
      set bF := rVer.2.2.1
      set rF := rVer.2.2.2
      set ans := rF.toList
      have hextVer : SpartanAux.FinalExtends ω rVer.2.1 rVer.2.2.1 rVer.2.2.2 cF bF ans :=
        SpartanAux.finalExtends_self hstVer.1
      -- Now walk `romVerifySpartan` step-by-step using `generalize` (0 heartbeat blowups!)
      have hVerStep : (detEval (fun _ d => d) default ω
          (withForkLog (romVerifySpartan C.spartanOps trOps C.side C.deriveU? C.ckH
            C.commitChecked shape ck trInit U prf)) rP.2.1 rP.2.2.1 rP.2.2.2) = rVer := hrVer
      have hVerOk' : (detEval (fun _ d => d) default ω
          (withForkLog (romVerifySpartan C.spartanOps trOps C.side C.deriveU? C.ckH
            C.commitChecked shape ck trInit U prf)) rP.2.1 rP.2.2.1 rP.2.2.2).1.1 = .ok trEnd := by
        rw [hrVer]; exact hVerVal
      have hextVer' : SpartanAux.FinalExtends ω
          (detEval (fun _ d => d) default ω
            (withForkLog (romVerifySpartan C.spartanOps trOps C.side C.deriveU? C.ckH
              C.commitChecked shape ck trInit U prf)) rP.2.1 rP.2.2.1 rP.2.2.2).2.1
          (detEval (fun _ d => d) default ω
            (withForkLog (romVerifySpartan C.spartanOps trOps C.side C.deriveU? C.ckH
              C.commitChecked shape ck trInit U prf)) rP.2.1 rP.2.2.1 rP.2.2.2).2.2.1
          (detEval (fun _ d => d) default ω
            (withForkLog (romVerifySpartan C.spartanOps trOps C.side C.deriveU? C.ckH
              C.commitChecked shape ck trInit U prf)) rP.2.1 rP.2.2.1 rP.2.2.2).2.2.2 cF bF ans := by
        rw [hrVer]; exact hextVer
      dsimp only [romVerifySpartan] at hVerStep hVerOk' hextVer'
      cases hChk : SpartanCore.checkVerifyInputs C.spartanOps C.side shape ck U with
      | error err => simp [hChk, withForkLog_pure, detEval_pure] at hVerOk'
      | ok u =>
          rcases u with ⟨⟩
          obtain ⟨hWF, hXsz', hKeyLen', hCommW_on', hCommE_on'⟩ :=
            SpartanAux.checkVerifyInputs_ok_spec C.spartanOps C.side shape ck U hChk
          have hXsz : (C.rnifsOps.instX U).size = shape.numPub := by rwa [C.spartanOps_instX] at hXsz'
          have hKeyLen : shape.ipaKeySize ≤ (C.ckGens ck).size := by
            rw [C.ckGens_size, ← C.spartanOps_ckGensSize]; exact hKeyLen'
          have hCommW_on : C.ipaOps.affineIsOnCurve (C.rnifsOps.instCommW U) = true := by
            rwa [C.spartanOps_ipaOps, C.spartanOps_instCommW] at hCommW_on'
          have hCommE_on : C.ipaOps.affineIsOnCurve (C.rnifsOps.instCommE U) = true := by
            rwa [C.spartanOps_ipaOps, C.spartanOps_instCommE] at hCommE_on'
          simp only [hChk] at hVerStep hVerOk' hextVer'
          set sX := shape.numRoundsX
          set sY := shape.numRoundsY
          set k := shape.numRoundsK
          have hDims := SpartanAux.shape_ipaKeySize_eq_pow2 shape
          have hsX1 : 1 ≤ sX := hDims.2.2.2.1
          have hsY2 : 2 ≤ sY := hDims.2.2.2.2.2.1
          have hk1 : 1 ≤ k := hDims.2.2.2.2.2.2
          by_cases hmis : (prf.outerProof.polys.size != sX || prf.innerProof.polys.size != sY ||
              prf.batchProof.polys.size != k) = true
          · simp [hmis, sX, sY, k, withForkLog_pure, detEval_pure] at hVerOk'
          · have hmisF : (prf.outerProof.polys.size != sX || prf.innerProof.polys.size != sY ||
                prf.batchProof.polys.size != k) = false := Bool.eq_false_iff.mpr hmis
            simp only [Bool.or_eq_true, bne_iff_ne, ne_eq, not_or, not_not] at hmis
            rcases hmis with ⟨⟨hOutSz, hInSz⟩, hBatchSz⟩
            simp only [hmisF, Bool.false_eq_true, ↓reduceIte, hOps.squeezeArray_eq, hOps.squeeze_eq] at hVerStep hVerOk' hextVer'
            -- Step 1: outer_tau (`squeezeArrayWith`)
            let trPreShape := ROTranscript.absorbU64 (ROTranscript.absorbU64
              (ROTranscript.absorbU64 trInit "spartan_numCons" shape.numCons.toUInt64)
              "spartan_numAux" shape.numAux.toUInt64)
              "spartan_numPub" shape.numPub.toUInt64
            let tr0 := trOps.absorbScalarArray (trOps.absorbScalar
              (trOps.absorbPoint (trOps.absorbPoint trPreShape
                "spartan_U_commW" (C.spartanOps.instCommW U))
                "spartan_U_commE" (C.spartanOps.instCommE U))
                "spartan_U_u" (C.spartanOps.instU U)) "spartan_U_x" (C.spartanOps.instX U)
            have htr0_buf : tr0.buf = trPreShape.buf ++
                hOps.pointEnc "spartan_U_commW" (C.rnifsOps.instCommW U) ++
                hOps.pointEnc "spartan_U_commE" (C.rnifsOps.instCommE U) ++
                hOps.scalarEnc "spartan_U_u" (C.rnifsOps.instU U) ++
                hOps.arrayEnc "spartan_U_x" (C.rnifsOps.instX U) := by
              dsimp only [tr0]
              rw [hOps.absorbScalarArray_eq, hOps.absorbScalar_eq, hOps.absorbPoint_eq, hOps.absorbPoint_eq,
                C.spartanOps_instCommW, C.spartanOps_instCommE, C.spartanOps_instU, C.spartanOps_instX]
            have htr0_sz : 68 < tr0.buf.size := by
              rw [htr0_buf]; simp only [ByteArray.size_append, hOps.pointEnc_size, hOps.scalarEnc_size, hOps.arrayEnc_size]; omega
            have hstTau := SpartanAux.detEval_state_inv ω
              (withForkLog (ROTranscript.squeezeArrayWith hOps.modLimbs hOps.ofCanonical hOps.fallbackZero
                tr0 "outer_tau" sX)) rP.2.1 rP.2.2.1 rP.2.2.2 hstP.1
            have hsqTau := SpartanAux.detEval_withForkLog_squeezeArrayWith hOps.modLimbs hOps.ofCanonical
              hOps.fallbackZero tr0 "outer_tau" sX ω rP.2.1 cF rP.2.2.1 bF rP.2.2.2 ans hstP.1
            rw [SpartanAux.detEval_withForkLog_bind] at hVerStep hVerOk' hextVer'
            dsimp only at hVerStep hVerOk' hextVer' hstTau hsqTau
            generalize hrTau : detEval (fun _ d => d) default ω
              (withForkLog (ROTranscript.squeezeArrayWith hOps.modLimbs hOps.ofCanonical hOps.fallbackZero
                tr0 "outer_tau" sX)) rP.2.1 rP.2.2.1 rP.2.2.2 = rTau at hVerStep hVerOk' hextVer' hstTau hsqTau
            -- Step 2: outer sumcheck (`sX` rounds)
            have hstOut := SpartanAux.detEval_state_inv ω
              (withForkLog (romVerifySumcheckRounds trOps (fun p => #[p.c0, p.c2, p.c3]) UniPolyDeg3.eval
                "outer" prf.outerProof.polys 0 0 (Array.emptyWithCapacity sX) rTau.1.1.2))
              rTau.2.1 rTau.2.2.1 rTau.2.2.2 hstTau.1
            rw [SpartanAux.detEval_withForkLog_bind] at hVerStep hVerOk' hextVer'
            dsimp only at hVerStep hVerOk' hextVer' hstOut
            generalize hrOut : detEval (fun _ d => d) default ω
              (withForkLog (romVerifySumcheckRounds trOps (fun p => #[p.c0, p.c2, p.c3]) UniPolyDeg3.eval
                "outer" prf.outerProof.polys 0 0 (Array.emptyWithCapacity sX) rTau.1.1.2))
              rTau.2.1 rTau.2.2.1 rTau.2.2.2 = rOut at hVerStep hVerOk' hextVer' hstOut
            have hOutChk : rOut.1.1.2.1 = EqPoly.eval rTau.1.1.1 rOut.1.1.1 *
                (prf.vA * prf.vB - C.spartanOps.instU U * prf.vC - prf.vE) := by
              by_contra hne
              have hb : (rOut.1.1.2.1 != EqPoly.eval rTau.1.1.1 rOut.1.1.1 *
                  (prf.vA * prf.vB - C.spartanOps.instU U * prf.vC - prf.vE)) = true := bne_iff_ne.mpr hne
              simp [hb, withForkLog_pure, detEval_pure] at hVerOk'
            have hOutChkF : (rOut.1.1.2.1 != EqPoly.eval rTau.1.1.1 rOut.1.1.1 *
                (prf.vA * prf.vB - C.spartanOps.instU U * prf.vC - prf.vE)) = false :=
              bne_eq_false_iff_eq.mpr hOutChk
            simp only [hOutChkF, Bool.false_eq_true, ↓reduceIte] at hVerStep hVerOk' hextVer'
            -- Step 3: inner_r
            let trInAbs := trOps.absorbScalarArray rOut.1.1.2.2 "outer_evals" #[prf.vA, prf.vB, prf.vC, prf.vE]
            have hstIn := SpartanAux.detEval_state_inv ω
              (withForkLog (ROTranscript.squeezeWith hOps.modLimbs hOps.ofCanonical hOps.fallbackZero false
                trInAbs "inner_r")) rOut.2.1 rOut.2.2.1 rOut.2.2.2 hstOut.1
            have hsqIn := SpartanAux.detEval_withForkLog_squeezeWith hOps.modLimbs hOps.ofCanonical
              hOps.fallbackZero false trInAbs "inner_r" ω rOut.2.1 cF rOut.2.2.1 bF rOut.2.2.2 ans hstOut.1
            rw [SpartanAux.detEval_withForkLog_bind] at hVerStep hVerOk' hextVer'
            dsimp only at hVerStep hVerOk' hextVer' hstIn hsqIn
            generalize hrIn : detEval (fun _ d => d) default ω
              (withForkLog (ROTranscript.squeezeWith hOps.modLimbs hOps.ofCanonical hOps.fallbackZero false
                trInAbs "inner_r")) rOut.2.1 rOut.2.2.1 rOut.2.2.2 = rIn at hVerStep hVerOk' hextVer' hstIn hsqIn
            -- Step 4: inner sumcheck (`sY` rounds)
            let innerClaim0 := prf.vA + rIn.1.1.1 * prf.vB + rIn.1.1.1 * rIn.1.1.1 * prf.vC
            have hstY := SpartanAux.detEval_state_inv ω
              (withForkLog (romVerifySumcheckRounds trOps (fun p => #[p.c0, p.c2]) UniPolyDeg2.eval
                "inner" prf.innerProof.polys 0 innerClaim0 (Array.emptyWithCapacity sY) rIn.1.1.2))
              rIn.2.1 rIn.2.2.1 rIn.2.2.2 hstIn.1
            rw [SpartanAux.detEval_withForkLog_bind] at hVerStep hVerOk' hextVer'
            dsimp only at hVerStep hVerOk' hextVer' hstY
            generalize hrY : detEval (fun _ d => d) default ω
              (withForkLog (romVerifySumcheckRounds trOps (fun p => #[p.c0, p.c2]) UniPolyDeg2.eval
                "inner" prf.innerProof.polys 0 innerClaim0 (Array.emptyWithCapacity sY) rIn.1.1.2))
              rIn.2.1 rIn.2.2.1 rIn.2.2.2 = rY at hVerStep hVerOk' hextVer' hstY
            have hryPos : 0 < rY.1.1.1.size := by
              by_contra h0
              simp [h0, withForkLog_pure, detEval_pure] at hVerOk'
            simp only [hryPos, ↓reduceDIte] at hVerStep hVerOk' hextVer'
            have hInChk : rY.1.1.2.1 =
                ((MLE.evalSparseABC shape rOut.1.1.1 rY.1.1.1).1 +
                  rIn.1.1.1 * (MLE.evalSparseABC shape rOut.1.1.1 rY.1.1.1).2.1 +
                  rIn.1.1.1 * rIn.1.1.1 * (MLE.evalSparseABC shape rOut.1.1.1 rY.1.1.1).2.2) *
                (((1 : F) - rY.1.1.1[0]'hryPos) * prf.vW +
                  rY.1.1.1[0]'hryPos * MLE.evalUX (C.spartanOps.instU U) (C.spartanOps.instX U)
                    (rY.1.1.1.extract 1)) := by
              by_contra hne
              have hb : (rY.1.1.2.1 !=
                  ((MLE.evalSparseABC shape rOut.1.1.1 rY.1.1.1).1 +
                    rIn.1.1.1 * (MLE.evalSparseABC shape rOut.1.1.1 rY.1.1.1).2.1 +
                    rIn.1.1.1 * rIn.1.1.1 * (MLE.evalSparseABC shape rOut.1.1.1 rY.1.1.1).2.2) *
                  (((1 : F) - rY.1.1.1[0]'hryPos) * prf.vW +
                    rY.1.1.1[0]'hryPos * MLE.evalUX (C.spartanOps.instU U) (C.spartanOps.instX U)
                      (rY.1.1.1.extract 1))) = true := bne_iff_ne.mpr hne
              simp only [hb, ↓reduceIte, withForkLog_pure, detEval_pure] at hVerOk'
              cases hVerOk'
            have hInChkF : (rY.1.1.2.1 !=
                ((MLE.evalSparseABC shape rOut.1.1.1 rY.1.1.1).1 +
                  rIn.1.1.1 * (MLE.evalSparseABC shape rOut.1.1.1 rY.1.1.1).2.1 +
                  rIn.1.1.1 * rIn.1.1.1 * (MLE.evalSparseABC shape rOut.1.1.1 rY.1.1.1).2.2) *
                (((1 : F) - rY.1.1.1[0]'hryPos) * prf.vW +
                  rY.1.1.1[0]'hryPos * MLE.evalUX (C.spartanOps.instU U) (C.spartanOps.instX U)
                    (rY.1.1.1.extract 1))) = false := bne_eq_false_iff_eq.mpr hInChk
            simp only [hInChkF, Bool.false_eq_true, ↓reduceIte] at hVerStep hVerOk' hextVer'
            -- Step 5: batch_beta
            let trBetaAbs := trOps.absorbScalar rY.1.1.2.2 "inner_vW" prf.vW
            have hstBeta := SpartanAux.detEval_state_inv ω
              (withForkLog (ROTranscript.squeezeWith hOps.modLimbs hOps.ofCanonical hOps.fallbackZero false
                trBetaAbs "batch_beta")) rY.2.1 rY.2.2.1 rY.2.2.2 hstY.1
            have hsqBeta := SpartanAux.detEval_withForkLog_squeezeWith hOps.modLimbs hOps.ofCanonical
              hOps.fallbackZero false trBetaAbs "batch_beta" ω rY.2.1 cF rY.2.2.1 bF rY.2.2.2 ans hstY.1
            rw [SpartanAux.detEval_withForkLog_bind] at hVerStep hVerOk' hextVer'
            dsimp only at hVerStep hVerOk' hextVer' hstBeta hsqBeta
            generalize hrBeta : detEval (fun _ d => d) default ω
              (withForkLog (ROTranscript.squeezeWith hOps.modLimbs hOps.ofCanonical hOps.fallbackZero false
                trBetaAbs "batch_beta")) rY.2.1 rY.2.2.1 rY.2.2.2 = rBeta at hVerStep hVerOk' hextVer' hstBeta hsqBeta
            -- Step 6: batch sumcheck (`k` rounds)
            let batchClaim0 := prf.vW + rBeta.1.1.1 * prf.vE
            have hstBatch := SpartanAux.detEval_state_inv ω
              (withForkLog (romVerifySumcheckRounds trOps (fun p => #[p.c0, p.c2]) UniPolyDeg2.eval
                "batch" prf.batchProof.polys 0 batchClaim0 (Array.emptyWithCapacity k) rBeta.1.1.2))
              rBeta.2.1 rBeta.2.2.1 rBeta.2.2.2 hstBeta.1
            rw [SpartanAux.detEval_withForkLog_bind] at hVerStep hVerOk' hextVer'
            dsimp only at hVerStep hVerOk' hextVer' hstBatch
            generalize hrBatch : detEval (fun _ d => d) default ω
              (withForkLog (romVerifySumcheckRounds trOps (fun p => #[p.c0, p.c2]) UniPolyDeg2.eval
                "batch" prf.batchProof.polys 0 batchClaim0 (Array.emptyWithCapacity k) rBeta.1.1.2))
              rBeta.2.1 rBeta.2.2.1 rBeta.2.2.2 = rBatch at hVerStep hVerOk' hextVer' hstBatch
            have hBatchChk : rBatch.1.1.2.1 =
                prf.wU * EqPoly.eval (MLE.liftPointMSB k (rY.1.1.1.extract 1)) rBatch.1.1.1 +
                rBeta.1.1.1 * prf.eU * EqPoly.eval (MLE.liftPointMSB k rOut.1.1.1) rBatch.1.1.1 := by
              by_contra hne
              have hb := bne_iff_ne.mpr hne
              simp [hb, withForkLog_pure, detEval_pure] at hVerOk'
            have hBatchChkF := bne_eq_false_iff_eq.mpr hBatchChk
            simp only [hBatchChkF, Bool.false_eq_true, ↓reduceIte] at hVerStep hVerOk' hextVer'
            -- Step 7: ipa_alpha
            let trAlphaAbs := trOps.absorbScalarArray rBatch.1.1.2.2 "batch_evals" #[prf.wU, prf.eU]
            have hstAlpha := SpartanAux.detEval_state_inv ω
              (withForkLog (ROTranscript.squeezeWith hOps.modLimbs hOps.ofCanonical hOps.fallbackZero false
                trAlphaAbs "ipa_alpha")) rBatch.2.1 rBatch.2.2.1 rBatch.2.2.2 hstBatch.1
            have hsqAlpha := SpartanAux.detEval_withForkLog_squeezeWith hOps.modLimbs hOps.ofCanonical
              hOps.fallbackZero false trAlphaAbs "ipa_alpha" ω rBatch.2.1 cF rBatch.2.2.1 bF rBatch.2.2.2 ans hstBatch.1
            rw [SpartanAux.detEval_withForkLog_bind] at hVerStep hVerOk' hextVer'
            dsimp only at hVerStep hVerOk' hextVer' hstAlpha hsqAlpha
            generalize hrAlpha : detEval (fun _ d => d) default ω
              (withForkLog (ROTranscript.squeezeWith hOps.modLimbs hOps.ofCanonical hOps.fallbackZero false
                trAlphaAbs "ipa_alpha")) rBatch.2.1 rBatch.2.2.1 rBatch.2.2.2 = rAlpha at hVerStep hVerOk' hextVer' hstAlpha hsqAlpha
            -- Step 8: romVerifyIPA
            let cComb := SpartanCore.combineCommitments C.spartanOps.ipaOps
              (C.spartanOps.instCommW U) (C.spartanOps.instCommE U) rAlpha.1.1.1
            have hcComb_eq : cComb = SpartanCore.combineCommitments C.ipaOps
                (C.rnifsOps.instCommW U) (C.rnifsOps.instCommE U) rAlpha.1.1.1 := by
              dsimp only [cComb]; rw [C.spartanOps_ipaOps, C.spartanOps_instCommW, C.spartanOps_instCommE]
            have hstIPA := SpartanAux.detEval_state_inv ω
              (withForkLog (romVerifyIPA C.spartanOps.ipaOps trOps C.side C.deriveU?
                (C.spartanOps.ckGensSize ck) (C.ckH ck) (C.commitChecked ck)
                rAlpha.1.1.2 cComb rBatch.1.1.1 (prf.wU + rAlpha.1.1.1 * prf.eU) prf.ipaProof))
              rAlpha.2.1 rAlpha.2.2.1 rAlpha.2.2.2 hstAlpha.1
            generalize hrIPA : detEval (fun _ d => d) default ω
              (withForkLog (romVerifyIPA C.spartanOps.ipaOps trOps C.side C.deriveU?
                (C.spartanOps.ckGensSize ck) (C.ckH ck) (C.commitChecked ck)
                rAlpha.1.1.2 cComb rBatch.1.1.1 (prf.wU + rAlpha.1.1.1 * prf.eU) prf.ipaProof))
              rAlpha.2.1 rAlpha.2.2.1 rAlpha.2.2.2 = rIPA at hVerStep hVerOk' hextVer' hstIPA
            -- Chain `FinalExtends` backwards from `rIPA` to `rTau`
            have hextIPA : SpartanAux.FinalExtends ω rIPA.2.1 rIPA.2.2.1 rIPA.2.2.2 cF bF ans := hextVer'
            have hextAlpha : SpartanAux.FinalExtends ω rAlpha.2.1 rAlpha.2.2.1 rAlpha.2.2.2 cF bF ans :=
              SpartanAux.finalExtends_trans hstIPA.2.2.1 hstIPA.2.2.2 hstIPA.2.1 hextIPA
            have hextBatch : SpartanAux.FinalExtends ω rBatch.2.1 rBatch.2.2.1 rBatch.2.2.2 cF bF ans :=
              SpartanAux.finalExtends_trans hstAlpha.2.2.1 hstAlpha.2.2.2 hstAlpha.2.1 hextAlpha
            have hextBeta : SpartanAux.FinalExtends ω rBeta.2.1 rBeta.2.2.1 rBeta.2.2.2 cF bF ans :=
              SpartanAux.finalExtends_trans hstBatch.2.2.1 hstBatch.2.2.2 hstBatch.2.1 hextBatch
            have hextY : SpartanAux.FinalExtends ω rY.2.1 rY.2.2.1 rY.2.2.2 cF bF ans :=
              SpartanAux.finalExtends_trans hstBeta.2.2.1 hstBeta.2.2.2 hstBeta.2.1 hextBeta
            have hextIn : SpartanAux.FinalExtends ω rIn.2.1 rIn.2.2.1 rIn.2.2.2 cF bF ans :=
              SpartanAux.finalExtends_trans hstY.2.2.1 hstY.2.2.2 hstY.2.1 hextY
            have hextOut : SpartanAux.FinalExtends ω rOut.2.1 rOut.2.2.1 rOut.2.2.2 cF bF ans :=
              SpartanAux.finalExtends_trans hstIn.2.2.1 hstIn.2.2.2 hstIn.2.1 hextIn
            have hextTau : SpartanAux.FinalExtends ω rTau.2.1 rTau.2.2.1 rTau.2.2.2 cF bF ans :=
              SpartanAux.finalExtends_trans hstOut.2.2.1 hstOut.2.2.2 hstOut.2.1 hextOut
            -- Extract every stage's specs!
            obtain ⟨bRoot, hbRoot_tau, hbRoot_lt, hTauSpec, htrTau_buf, hparseTau, qsExpTau, hqsTau_eq, hexpTau⟩ :=
              hsqTau hextTau
            have hTauSz : rTau.1.1.1.size = sX := hTauSpec.1
            let qRoot := tr0.buf ++ encodeFramedHeaderBytes transcriptTagRatchet "outer_tau"
            have hqRoot_notexp : (!isExpandQuery qRoot) = true := by
              have hsz : 68 < qRoot.size := by dsimp only [qRoot]; rw [ByteArray.size_append]; omega
              simp [isExpandQuery_false_of_size_lt hsz]
            have htrTau_buf' : rTau.1.1.2.buf =
                transcriptRatchetDomainTag.toUTF8 ++ (ω.getD bRoot default).toByteArray ++ ByteArray.empty := by
              simp [htrTau_buf]
            have hOutSpec := SpartanAux.detEval_withForkLog_romVerifySumcheckRounds hOps
              (fun p => #[p.c0, p.c2, p.c3]) UniPolyDeg3.eval "outer" prf.outerProof.polys ω
              sX 0 (by omega) 0 (Array.emptyWithCapacity sX) rTau.1.1.2 (ω.getD bRoot default) ByteArray.empty
              htrTau_buf' rTau.2.1 cF rTau.2.2.1 bF rTau.2.2.2 ans hstTau.1
            rw [hrOut] at hOutSpec
            obtain ⟨rXBs, rXNew, qOut, outerClaims, hrXBs_sz, hrXNew_sz, hqOut_len, hrX_eq, hOutLast, hOut0,
              hOutStep, hparseOut, hfiltOut, hOut_i, htrOut_buf⟩ := hOutSpec hextOut
            have hrX_eq' : rOut.1.1.1 = rXNew := by simpa using hrX_eq
            have htrOut_exact : rOut.1.1.2.2.buf =
                transcriptRatchetDomainTag.toUTF8 ++ (ω.getD (rXBs.getD (sX - 1) 0) default).toByteArray :=
              htrOut_buf (by omega)
            obtain ⟨bIn, hbIn_in, hbIn_lt, htrIn_buf, hparseIn, hevalIn, qsExpIn, hqsIn_eq, hexpIn⟩ :=
              hsqIn hextIn
            let qIn := trInAbs.buf ++ encodeFramedHeaderBytes transcriptTagRatchet "inner_r"
            have hratIn : ratchetSeedOf qIn = some (ω.getD (rXBs.getD (sX - 1) 0) default) := by
              dsimp only [qIn, trInAbs]; rw [hOps.absorbScalarArray_eq, htrOut_exact]
              exact ratchetSeedOf_append_ratchet _ _ _
            have hqIn_notexp : (!isExpandQuery qIn) = true := SpartanAux.isExpandQuery_false_of_ratchetSeedOf hratIn
            have htrIn_buf' : rIn.1.1.2.buf =
                transcriptRatchetDomainTag.toUTF8 ++ (ω.getD bIn default).toByteArray ++ ByteArray.empty := by
              simp [htrIn_buf]
            have hYSpec := SpartanAux.detEval_withForkLog_romVerifySumcheckRounds hOps
              (fun p => #[p.c0, p.c2]) UniPolyDeg2.eval "inner" prf.innerProof.polys ω
              sY 0 (by omega) innerClaim0 (Array.emptyWithCapacity sY) rIn.1.1.2 (ω.getD bIn default) ByteArray.empty
              htrIn_buf' rIn.2.1 cF rIn.2.2.1 bF rIn.2.2.2 ans hstIn.1
            rw [hrY] at hYSpec
            obtain ⟨rYBs, rYNew, qY, innerClaims, hrYBs_sz, hrYNew_sz, hqY_len, hrY_eq, hInLast, hIn0,
              hInStep, hparseY, hfiltY, hY_i, htrY_buf⟩ := hYSpec hextY
            have hrY_eq' : rY.1.1.1 = rYNew := by simpa using hrY_eq
            have htrY_exact : rY.1.1.2.2.buf =
                transcriptRatchetDomainTag.toUTF8 ++ (ω.getD (rYBs.getD (sY - 1) 0) default).toByteArray :=
              htrY_buf (by omega)
            obtain ⟨bBeta, hbBeta_b, hbBeta_lt, htrBeta_buf, hparseBeta, hevalBeta, qsExpBeta, hqsBeta_eq, hexpBeta⟩ :=
              hsqBeta hextBeta
            let qBeta := trBetaAbs.buf ++ encodeFramedHeaderBytes transcriptTagRatchet "batch_beta"
            have hratBeta : ratchetSeedOf qBeta = some (ω.getD (rYBs.getD (sY - 1) 0) default) := by
              dsimp only [qBeta, trBetaAbs]; rw [hOps.absorbScalar_eq, htrY_exact]
              exact ratchetSeedOf_append_ratchet _ _ _
            have hqBeta_notexp : (!isExpandQuery qBeta) = true := SpartanAux.isExpandQuery_false_of_ratchetSeedOf hratBeta
            have htrBeta_buf' : rBeta.1.1.2.buf =
                transcriptRatchetDomainTag.toUTF8 ++ (ω.getD bBeta default).toByteArray ++ ByteArray.empty := by
              simp [htrBeta_buf]
            have hBatchSpec := SpartanAux.detEval_withForkLog_romVerifySumcheckRounds hOps
              (fun p => #[p.c0, p.c2]) UniPolyDeg2.eval "batch" prf.batchProof.polys ω
              k 0 (by omega) batchClaim0 (Array.emptyWithCapacity k) rBeta.1.1.2 (ω.getD bBeta default) ByteArray.empty
              htrBeta_buf' rBeta.2.1 cF rBeta.2.2.1 bF rBeta.2.2.2 ans hstBeta.1
            rw [hrBatch] at hBatchSpec
            obtain ⟨rUBs, rUNew, qBatch, batchClaims, hrUBs_sz, hrUNew_sz, hqBatch_len, hrU_eq, hBatchLast,
              hBatch0, hBatchStep, hparseBatch, hfiltBatch, hBatch_i, htrBatch_buf⟩ := hBatchSpec hextBatch
            have hrU_eq' : rBatch.1.1.1 = rUNew := by simpa using hrU_eq
            have htrBatch_exact : rBatch.1.1.2.2.buf =
                transcriptRatchetDomainTag.toUTF8 ++ (ω.getD (rUBs.getD (k - 1) 0) default).toByteArray :=
              htrBatch_buf (by omega)
            obtain ⟨bAlpha, hbAlpha_a, hbAlpha_lt, htrAlpha_buf, hparseAlpha, hevalAlpha, qsExpAlpha, hqsAlpha_eq, hexpAlpha⟩ :=
              hsqAlpha hextAlpha
            let qAlpha := trAlphaAbs.buf ++ encodeFramedHeaderBytes transcriptTagRatchet "ipa_alpha"
            have hratAlpha : ratchetSeedOf qAlpha = some (ω.getD (rUBs.getD (k - 1) 0) default) := by
              dsimp only [qAlpha, trAlphaAbs]; rw [hOps.absorbScalarArray_eq, htrBatch_exact]
              exact ratchetSeedOf_append_ratchet _ _ _
            have hqAlpha_notexp : (!isExpandQuery qAlpha) = true := SpartanAux.isExpandQuery_false_of_ratchetSeedOf hratAlpha
            let hOpsS : LawfulROTranscriptOps F Comm C.spartanOps.ipaOps.affineIsOnCurve trOps :=
              { hOps with pointEnc_inj := by rw [C.spartanOps_ipaOps]; exact hOps.pointEnc_inj }
            have hIPASpec := SpartanAux.detEval_withForkLog_romVerifyIPA
              hOpsS C.spartanOps.ipaOps C.side C.deriveU?
              (C.spartanOps.ckGensSize ck) (C.ckH ck) (C.commitChecked ck)
              rAlpha.1.1.2 cComb rBatch.1.1.1 (prf.wU + rAlpha.1.1.1 * prf.eU) prf.ipaProof
              (ω.getD bAlpha default) ω htrAlpha_buf rAlpha.2.1 cF rAlpha.2.2.1 bF rAlpha.2.2.2 ans trEnd hstAlpha.1
            rw [hrIPA] at hIPASpec
            obtain ⟨uIpa, bW, wVal, uBs, usArr, bC, cVal, qW, qUs, qC, hDeriveU, _, hK62', _,
              hLsz', hRsz', hU_on', hH_on', _, hrS_on', hL_on', hR_on', hw_nz, huBs_sz', husArr_sz',
              hqUs_len', hus_nz', hIpaAcc', hparseIPA, hfiltIPA, hbW_ipa, hbW_lt, hqW_notexp, hratW,
              hevalW, hqW_eq, hU_i, hbC_ipa, hbC_lt, hqC_notexp, hratC, hevalC, hqC_eq, hU_bef⟩ := hIPASpec hVerOk' hextIPA
            have hrUsz : rBatch.1.1.1.size = k := hrU_eq' ▸ hrUNew_sz
            have hK62 : k ≤ 62 := hrUsz ▸ hK62'
            have hLsz : prf.ipaProof.L.size = k := hrUsz ▸ hLsz'
            have hRsz : prf.ipaProof.R.size = k := hrUsz ▸ hRsz'
            have huBs_sz : uBs.size = k := hrUsz ▸ huBs_sz'
            have husArr_sz : usArr.size = k := hrUsz ▸ husArr_sz'
            have hqUs_len : qUs.length = k := hrUsz ▸ hqUs_len'
            have hU_on : C.ipaOps.affineIsOnCurve uIpa = true := by rwa [C.spartanOps_ipaOps] at hU_on'
            have hH_on : C.ipaOps.affineIsOnCurve (C.ckH ck) = true := by rwa [C.spartanOps_ipaOps] at hH_on'
            have hrS_on : C.ipaOps.affineIsOnCurve prf.ipaProof.rSchnorr = true := by rwa [C.spartanOps_ipaOps] at hrS_on'
            have hL_on : prf.ipaProof.L.all C.ipaOps.affineIsOnCurve = true := by rwa [C.spartanOps_ipaOps] at hL_on'
            have hR_on : prf.ipaProof.R.all C.ipaOps.affineIsOnCurve = true := by rwa [C.spartanOps_ipaOps] at hR_on'
            -- Assemble `df : DecodedSpartanFull` and prove `spartanDecodeFull ... v = some df`
            let df : DecodedSpartanFull F sX sY k := {
              rootSlot := bRoot
              tau := rTau.1.1.1
              rXSlots := fun i => rXBs[i.val]'(hrXBs_sz.symm ▸ i.isLt)
              rX := rXNew
              rInSlot := bIn
              rIn := rIn.1.1.1
              rYSlots := fun i => rYBs[i.val]'(hrYBs_sz.symm ▸ i.isLt)
              rY := rYNew
              betaSlot := bBeta
              beta := rBeta.1.1.1
              rUSlots := fun i => rUBs[i.val]'(hrUBs_sz.symm ▸ i.isLt)
              rU := rUNew
              alphaSlot := bAlpha
              alpha := rAlpha.1.1.1
              wSlot := bW
              w := wVal
              uSlots := fun i => uBs[i.val]'(huBs_sz.symm ▸ i.isLt)
              us := fun i => usArr[i.val]'(husArr_sz.symm ▸ i.isLt)
              cSlot := bC
              c := cVal
              z1 := prf.ipaProof.z1
              z2 := prf.ipaProof.z2
              wU := prf.wU
              eU := prf.eU
            }
            have hrVer_qs : rVer.1.2 =
                rTau.1.2 ++ (rOut.1.2 ++ (rIn.1.2 ++ (rY.1.2 ++ (rBeta.1.2 ++
                  (rBatch.1.2 ++ (rAlpha.1.2 ++ rIPA.1.2)))))) := by
              rw [← hVerStep]
            have hrVer_st : rVer.2 = rIPA.2 := by rw [← hVerStep]
            have hDecodeFull : spartanDecodeFull hOps.modLimbs hOps.ofCanonical hOps.fallbackZero hOps.fallbackOne
                sX sY k v = some df := by
              rw [hv_eq, hrVer_qs, List.filterMap_append, List.filterMap_append, List.filterMap_append,
                List.filterMap_append, List.filterMap_append, List.filterMap_append, List.filterMap_append]
              have hIPA0 := hparseIPA []
              simp only [List.append_nil] at hIPA0
              have hIPA0' : (do
                  let (bW', w', s1) ← SpartanAux.parseSqueezeSlot hOps.modLimbs hOps.ofCanonical
                    hOps.fallbackOne true ans (rIPA.1.2.filterMap bF)
                  let (uBs', us', s2) ← SpartanAux.parseSqueezeSeqSlot hOps.modLimbs hOps.ofCanonical
                    hOps.fallbackOne true ans k s1
                  let (bC', c', s3) ← SpartanAux.parseSqueezeSlot hOps.modLimbs hOps.ofCanonical
                    hOps.fallbackZero false ans s2
                  some (bW', w', uBs', us', bC', c', s3)) =
                  some (bW, wVal, uBs, usArr, bC, cVal, []) := by
                simpa only [hrUsz, C.spartanOps_ipaOps] using hIPA0
              exact SpartanAux.spartan_decodeFull_of_parsers hOps.modLimbs hOps.ofCanonical
                hOps.fallbackZero hOps.fallbackOne sX sY k (C.rnifsOps.instU U) (C.rnifsOps.instX U)
                (spartanEraseSNARK prf) ans _ _ _ _ _ _ _ _ bRoot bIn bBeta bAlpha bW bC
                rTau.1.1.1 rXNew rYNew rUNew usArr rXBs rYBs rUBs uBs rIn.1.1.1 rBeta.1.1.1
                rAlpha.1.1.1 wVal cVal hrXBs_sz hrYBs_sz hrUBs_sz huBs_sz husArr_sz
                hparseTau hparseOut hparseIn hparseY hparseBeta hparseBatch hparseAlpha hIPA0'
            -- Assemble complete ratchet query list `ratchetQs`
            let ratchetQs : List ByteArray :=
              [qRoot] ++ qOut ++ [qIn] ++ qY ++ [qBeta] ++ qBatch ++ [qAlpha] ++ [qW] ++ qUs ++ [qC]
            have hRatchetLen : ratchetQs.length = spartanNumRatchets shape := by
              simp only [ratchetQs, spartanNumRatchets, List.length_append, List.length_cons,
                List.length_nil, hqOut_len, hqY_len, hqBatch_len, hqUs_len]
              omega
            have hForkFilter : rVer.1.2.filter (fun q => !isExpandQuery q) = ratchetQs := by
              rw [hrVer_qs]
              simp only [List.filter_append]
              rw [hqsTau_eq, List.filter_cons]
              have hneRoot : (!isExpandQuery (tr0.buf ++ encodeFramedHeaderBytes transcriptTagRatchet "outer_tau")) = true :=
                hqRoot_notexp
              have hneIn : (!isExpandQuery (trInAbs.buf ++ encodeFramedHeaderBytes transcriptTagRatchet "inner_r")) = true :=
                hqIn_notexp
              have hneBeta : (!isExpandQuery (trBetaAbs.buf ++ encodeFramedHeaderBytes transcriptTagRatchet "batch_beta")) = true :=
                hqBeta_notexp
              have hneAlpha : (!isExpandQuery (trAlphaAbs.buf ++ encodeFramedHeaderBytes transcriptTagRatchet "ipa_alpha")) = true :=
                hqAlpha_notexp
              simp only [hneRoot, ↓reduceIte, SpartanAux.list_filter_not_expand_of_all_expand hexpTau,
                hfiltOut, hqsIn_eq, List.filter_cons, hneIn,
                SpartanAux.list_filter_not_expand_of_all_expand hexpIn,
                hfiltY, hqsBeta_eq, hneBeta,
                SpartanAux.list_filter_not_expand_of_all_expand hexpBeta,
                hfiltBatch, hqsAlpha_eq, hneAlpha,
                SpartanAux.list_filter_not_expand_of_all_expand hexpAlpha, hfiltIPA]
              simp only [ratchetQs, qRoot, qIn, qBeta, qAlpha, List.append_assoc, List.cons_append, List.nil_append]
            -- Helpers for lifting births & realized sizes to `rF`
            have hb_lift_tau : ∀ q j, rTau.2.2.1 q = some j → j < rTau.2.2.2.size → bF q = some j ∧ j < rF.size :=
              fun q j hb hlt => ⟨hextTau.birth_ext q j hb, lt_of_lt_of_le hlt hextTau.len_le⟩
            have hb_lift_out : ∀ q j, rOut.2.2.1 q = some j → j < rOut.2.2.2.size → bF q = some j ∧ j < rF.size :=
              fun q j hb hlt => ⟨hextOut.birth_ext q j hb, lt_of_lt_of_le hlt hextOut.len_le⟩
            have hb_lift_in : ∀ q j, rIn.2.2.1 q = some j → j < rIn.2.2.2.size → bF q = some j ∧ j < rF.size :=
              fun q j hb hlt => ⟨hextIn.birth_ext q j hb, lt_of_lt_of_le hlt hextIn.len_le⟩
            have hb_lift_y : ∀ q j, rY.2.2.1 q = some j → j < rY.2.2.2.size → bF q = some j ∧ j < rF.size :=
              fun q j hb hlt => ⟨hextY.birth_ext q j hb, lt_of_lt_of_le hlt hextY.len_le⟩
            have hb_lift_beta : ∀ q j, rBeta.2.2.1 q = some j → j < rBeta.2.2.2.size → bF q = some j ∧ j < rF.size :=
              fun q j hb hlt => ⟨hextBeta.birth_ext q j hb, lt_of_lt_of_le hlt hextBeta.len_le⟩
            have hb_lift_batch : ∀ q j, rBatch.2.2.1 q = some j → j < rBatch.2.2.2.size → bF q = some j ∧ j < rF.size :=
              fun q j hb hlt => ⟨hextBatch.birth_ext q j hb, lt_of_lt_of_le hlt hextBatch.len_le⟩
            have hb_lift_alpha : ∀ q j, rAlpha.2.2.1 q = some j → j < rAlpha.2.2.2.size → bF q = some j ∧ j < rF.size :=
              fun q j hb hlt => ⟨hextAlpha.birth_ext q j hb, lt_of_lt_of_le hlt hextAlpha.len_le⟩
            have hb_lift_ipa : ∀ q j, rIPA.2.2.1 q = some j → j < rIPA.2.2.2.size → bF q = some j ∧ j < rF.size :=
              fun q j hb hlt => ⟨hextIPA.birth_ext q j hb, lt_of_lt_of_le hlt hextIPA.len_le⟩
            -- Build the exact `slotsThroughC` list as concatenation matching `ratchetQs`
            let sXList := (List.finRange sX).map df.rXSlots
            let sYList := (List.finRange sY).map df.rYSlots
            let sUList := (List.finRange k).map df.rUSlots
            let sIpaUList := (List.finRange k).map df.uSlots
            have hSlotsEq : df.toStage4.slotsThroughC =
                [bRoot] ++ sXList ++ [bIn] ++ sYList ++ [bBeta] ++ sUList ++ [bAlpha] ++ [bW] ++ sIpaUList ++ [bC] := by
              simp only [DecodedStage4.slotsThroughC, DecodedStage4.slotsThroughW, DecodedStage4.slotsThroughAlpha,
                DecodedSpartanFull.toStage4, df, sXList, sYList, sUList, sIpaUList, ↓reduceIte, List.append_assoc]
            have hGetD_rX : ∀ m (hm : m < sX), sXList.getD m 0 = rXBs.getD m 0 := fun m hm => by
              rw [SpartanAux.list_getD_map_finRange sX df.rXSlots m hm 0]
              dsimp only [df]
              rw [ArrayLemmas.array_getD_eq_getElem _ _ 0 (hrXBs_sz.symm ▸ hm)]
            have hGetD_rY : ∀ m (hm : m < sY), sYList.getD m 0 = rYBs.getD m 0 := fun m hm => by
              rw [SpartanAux.list_getD_map_finRange sY df.rYSlots m hm 0]
              dsimp only [df]
              rw [ArrayLemmas.array_getD_eq_getElem _ _ 0 (hrYBs_sz.symm ▸ hm)]
            have hGetD_rU : ∀ m (hm : m < k), sUList.getD m 0 = rUBs.getD m 0 := fun m hm => by
              rw [SpartanAux.list_getD_map_finRange k df.rUSlots m hm 0]
              dsimp only [df]
              rw [ArrayLemmas.array_getD_eq_getElem _ _ 0 (hrUBs_sz.symm ▸ hm)]
            have hGetD_u : ∀ m (hm : m < k), sIpaUList.getD m 0 = uBs.getD m 0 := fun m hm => by
              rw [SpartanAux.list_getD_map_finRange k df.uSlots m hm 0]
              dsimp only [df]
              rw [ArrayLemmas.array_getD_eq_getElem _ _ 0 (huBs_sz.symm ▸ hm)]
            -- Compositional `RatchetChainOk` across all 10 blocks (fast, O(1) heartbeats!)
            have hcRoot : SpartanAux.RatchetChainOk bF rF.size ω [qRoot] [bRoot] :=
              SpartanAux.ratchetChainOk_singleton
                (hb_lift_tau qRoot bRoot hbRoot_tau hbRoot_lt).1
                (hb_lift_tau qRoot bRoot hbRoot_tau hbRoot_lt).2 hqRoot_notexp
            have hcOut : SpartanAux.RatchetChainOk bF rF.size ω qOut sXList :=
              SpartanAux.ratchetChainOk_of_block hqOut_len (by simp [sXList])
                (fun i => by
                  rw [hGetD_rX i.val i.isLt]
                  have ho := hOut_i i
                  obtain ⟨h1, h2⟩ := hb_lift_out _ _ ho.1 ho.2.1
                  exact ⟨h1, h2, ho.2.2.1⟩)
                (fun i hne => by
                  rw [hGetD_rX (i.val - 1) (by omega)]
                  have ho := (hOut_i i).2.2.2.1
                  simpa [hne] using ho)
            have hcIn : SpartanAux.RatchetChainOk bF rF.size ω [qIn] [bIn] :=
              SpartanAux.ratchetChainOk_singleton
                (hb_lift_in qIn bIn hbIn_in hbIn_lt).1
                (hb_lift_in qIn bIn hbIn_in hbIn_lt).2 hqIn_notexp
            have hcY : SpartanAux.RatchetChainOk bF rF.size ω qY sYList :=
              SpartanAux.ratchetChainOk_of_block hqY_len (by simp [sYList])
                (fun i => by
                  rw [hGetD_rY i.val i.isLt]
                  have hy := hY_i i
                  obtain ⟨h1, h2⟩ := hb_lift_y _ _ hy.1 hy.2.1
                  exact ⟨h1, h2, hy.2.2.1⟩)
                (fun i hne => by
                  rw [hGetD_rY (i.val - 1) (by omega)]
                  have hy := (hY_i i).2.2.2.1
                  simpa [hne] using hy)
            have hcBeta : SpartanAux.RatchetChainOk bF rF.size ω [qBeta] [bBeta] :=
              SpartanAux.ratchetChainOk_singleton
                (hb_lift_beta qBeta bBeta hbBeta_b hbBeta_lt).1
                (hb_lift_beta qBeta bBeta hbBeta_b hbBeta_lt).2 hqBeta_notexp
            have hcBatch : SpartanAux.RatchetChainOk bF rF.size ω qBatch sUList :=
              SpartanAux.ratchetChainOk_of_block hqBatch_len (by simp [sUList])
                (fun i => by
                  rw [hGetD_rU i.val i.isLt]
                  have hba := hBatch_i i
                  obtain ⟨h1, h2⟩ := hb_lift_batch _ _ hba.1 hba.2.1
                  exact ⟨h1, h2, hba.2.2.1⟩)
                (fun i hne => by
                  rw [hGetD_rU (i.val - 1) (by omega)]
                  have hba := (hBatch_i i).2.2.2.1
                  simpa [hne] using hba)
            have hcAlpha : SpartanAux.RatchetChainOk bF rF.size ω [qAlpha] [bAlpha] :=
              SpartanAux.ratchetChainOk_singleton
                (hb_lift_alpha qAlpha bAlpha hbAlpha_a hbAlpha_lt).1
                (hb_lift_alpha qAlpha bAlpha hbAlpha_a hbAlpha_lt).2 hqAlpha_notexp
            have hcW : SpartanAux.RatchetChainOk bF rF.size ω [qW] [bW] :=
              SpartanAux.ratchetChainOk_singleton
                (hb_lift_ipa qW bW hbW_ipa hbW_lt).1
                (hb_lift_ipa qW bW hbW_ipa hbW_lt).2 hqW_notexp
            have hcUs : SpartanAux.RatchetChainOk bF rF.size ω qUs sIpaUList :=
              SpartanAux.ratchetChainOk_of_block hqUs_len (by simp [sIpaUList])
                (fun i => by
                  rw [hGetD_u i.val i.isLt]
                  have hu := hU_i ⟨i.val, by omega⟩
                  obtain ⟨h1, h2⟩ := hb_lift_ipa _ _ hu.1 hu.2.1
                  exact ⟨h1, h2, hu.2.2.1⟩)
                (fun i hne => by
                  rw [hGetD_u (i.val - 1) (by omega)]
                  have hu := (hU_i ⟨i.val, by omega⟩).2.2.2.1
                  simpa [hne] using hu)
            have hcC : SpartanAux.RatchetChainOk bF rF.size ω [qC] [bC] :=
              SpartanAux.ratchetChainOk_singleton
                (hb_lift_ipa qC bC hbC_ipa hbC_lt).1
                (hb_lift_ipa qC bC hbC_ipa hbC_lt).2 hqC_notexp
            obtain ⟨hcAll, hQ_root, hQ_out, hQ_in, hQ_y, hQ_beta, hQ_batch, hQ_alpha, hQ_w, hQ_u, hQ_c⟩ :=
              SpartanAux.spartan_ratchetChain_assemble hsX1 hsY2 hk1
                hqOut_len hqY_len hqBatch_len hqUs_len
                (by simp [sXList]) (by simp [sYList]) (by simp [sUList]) (by simp [sIpaUList])
                hcRoot hcOut hcIn hcY hcBeta hcBatch hcAlpha hcW hcUs hcC
                (by simpa using (hOut_i ⟨0, by omega⟩).2.2.2.1)
                (by rw [hGetD_rX (sX - 1) (by omega)]; exact hratIn)
                (by simpa using (hY_i ⟨0, by omega⟩).2.2.2.1)
                (by rw [hGetD_rY (sY - 1) (by omega)]; exact hratBeta)
                (by simpa using (hBatch_i ⟨0, by omega⟩).2.2.2.1)
                (by rw [hGetD_rU (k - 1) (by omega)]; exact hratAlpha)
                hratW
                (by simpa using (hU_i ⟨0, by omega⟩).2.2.2.1)
                (by rw [hGetD_u (k - 1) (by omega)]; simpa [hrUsz] using hratC)
            refine ⟨{
              trInit, U, prf, forkQs := rVer.1.2, df, uIpa, outerClaims, innerClaims, batchClaims, ratchetQs
              hProver := by rw [hrP, hP1]
              hOut := congrArg Prod.fst hDetFull
              hViewProj := by rw [hv_eq]
              hViewSlots := by rw [hv_eq, hDetFull]
              hViewAns := by rw [hv_eq, hDetFull]
              hDecodeFull
              hWF, hXsz, hKeyLen, hCommW_on, hCommE_on, hDeriveU, hU_on, hH_on
              hOutSz, hInSz, hBatchSz, hTauSz, hRXSz := hrXNew_sz, hRYSz := hrYNew_sz, hRUSz := hrUNew_sz
              hK1 := hk1, hK62, hLsz, hRsz, hL_on, hR_on, hrS_on, hw_nz
              hus_nz := fun j => by
                have h := hus_nz' ⟨j.val, by omega⟩
                rwa [ArrayLemmas.array_getD_eq_getElem _ _ 0 (husArr_sz.symm ▸ j.isLt)] at h
              hOuter0 := hOut0
              hOuterStep := fun i => by simpa [df] using hOutStep i
              hOuterFinal := by
                dsimp only [df]
                rw [← hOutLast, ← hrX_eq', ← C.spartanOps_instU]
                exact hOutChk
              hInner0 := hIn0
              hInnerStep := fun i => by simpa [df] using hInStep i
              hInnerFinal := by
                dsimp only [df]
                rw [← hInLast, ← hrY_eq', ← hrX_eq', ← C.spartanOps_instU, ← C.spartanOps_instX]
                simpa [ArrayLemmas.array_getD_eq_getElem _ _ 0 hryPos] using hInChk
              hBatch0 := hBatch0
              hBatchStep := fun i => by simpa [df] using hBatchStep i
              hBatchFinal := by
                dsimp only [df]
                rw [← hBatchLast, ← hrU_eq', ← hrY_eq', ← hrX_eq']
                exact hBatchChk
              hIpaAcc := by
                dsimp only [df]
                have hArr : Array.ofFn (fun i : Fin k => usArr[i.val]'(husArr_sz.symm ▸ i.isLt)) = usArr := by
                  apply Array.ext
                  · simp [husArr_sz]
                  · intro i hi1 hi2; simp
                rw [hArr, ← hcComb_eq, ← hrU_eq', ← C.spartanOps_ipaOps]
                exact hIpaAcc'
              hRatchetLen, hForkFilter
              hRatchetBirth := fun i => by
                dsimp only; rw [hDetFull, hSlotsEq]
                exact hcAll.2.1 i.val (by rw [hRatchetLen]; exact i.isLt)
              hRatchetStep := fun i hi => by
                rw [hSlotsEq]
                exact hcAll.2.2 i (by rw [hRatchetLen]; exact hi)
              hQRoot := ⟨trPreShape.buf, by rw [hQ_root]; dsimp only [qRoot]; rw [htr0_buf]⟩
              hQOuter := fun j => by
                rw [hQ_out j]
                exact ⟨_, by simpa using (hOut_i j).2.2.2.2.2⟩
              hQInnerR := ⟨rOut.1.1.2.2.buf, by
                rw [hQ_in]; dsimp only [qIn, trInAbs]; rw [hOps.absorbScalarArray_eq]⟩
              hQInner := fun j => by
                rw [hQ_y j]
                exact ⟨_, by simpa using (hY_i j).2.2.2.2.2⟩
              hQBatchBeta := ⟨rY.1.1.2.2.buf, by
                rw [hQ_beta]; dsimp only [qBeta, trBetaAbs]; rw [hOps.absorbScalar_eq]⟩
              hQBatch := fun j => by
                rw [hQ_batch j]
                exact ⟨_, by simpa using (hBatch_i j).2.2.2.2.2⟩
              hQAlpha := ⟨rBatch.1.1.2.2.buf, by
                rw [hQ_alpha]; dsimp only [qAlpha, trAlphaAbs]; rw [hOps.absorbScalarArray_eq]⟩
              hQW := ⟨rAlpha.1.1.2.buf, by dsimp only [df]; rw [hQ_w, hqW_eq, ← hcComb_eq, ← hrU_eq']⟩
              hQU := fun j => by
                rw [hQ_u j]
                have hu := (hU_i ⟨j.val, by omega⟩).2.2.2.2.2
                have hinf : C.spartanOps.ipaOps.affineInf = C.ipaOps.affineInf :=
                  congrArg (fun o => o.affineInf) C.spartanOps_ipaOps
                rw [hinf] at hu
                exact ⟨_, hu⟩
              hQC := by rw [hQ_c]; exact ⟨_, hqC_eq⟩
              hEvalTau := by
                dsimp only [df]; rw [hDetFull]
                exact hTauSpec.2
              hEvalRX := fun j => by
                rw [hDetFull]
                have ho := (hOut_i j).2.2.2.2.1.1
                dsimp only [df]
                rw [ArrayLemmas.array_getD_eq_getElem rXBs _ 0 (hrXBs_sz.symm ▸ j.isLt)] at ho
                exact ho
              hDecRX := fun j => by
                rw [hDetFull]
                have ho := (hOut_i j).2.2.2.2.1.2
                dsimp only [df]
                rw [ArrayLemmas.array_getD_eq_getElem rXBs _ 0 (hrXBs_sz.symm ▸ j.isLt)] at ho
                exact ho
              hEvalRIn := by rw [hDetFull]; exact hevalIn.1
              hDecRIn := by rw [hDetFull]; exact hevalIn.2 cF fun _ _ => rfl
              hEvalRY := fun j => by
                rw [hDetFull]
                have hy := (hY_i j).2.2.2.2.1.1
                dsimp only [df]
                rw [ArrayLemmas.array_getD_eq_getElem rYBs _ 0 (hrYBs_sz.symm ▸ j.isLt)] at hy
                exact hy
              hDecRY := fun j => by
                rw [hDetFull]
                have hy := (hY_i j).2.2.2.2.1.2
                dsimp only [df]
                rw [ArrayLemmas.array_getD_eq_getElem rYBs _ 0 (hrYBs_sz.symm ▸ j.isLt)] at hy
                exact hy
              hEvalBeta := by rw [hDetFull]; exact hevalBeta.1
              hDecBeta := by rw [hDetFull]; exact hevalBeta.2 cF fun _ _ => rfl
              hEvalRU := fun j => by
                rw [hDetFull]
                have hba := (hBatch_i j).2.2.2.2.1.1
                dsimp only [df]
                rw [ArrayLemmas.array_getD_eq_getElem rUBs _ 0 (hrUBs_sz.symm ▸ j.isLt)] at hba
                exact hba
              hDecRU := fun j => by
                rw [hDetFull]
                have hba := (hBatch_i j).2.2.2.2.1.2
                dsimp only [df]
                rw [ArrayLemmas.array_getD_eq_getElem rUBs _ 0 (hrUBs_sz.symm ▸ j.isLt)] at hba
                exact hba
              hEvalAlpha := by rw [hDetFull]; exact hevalAlpha.1
              hDecAlpha := by rw [hDetFull]; exact hevalAlpha.2 cF fun _ _ => rfl
              hEvalW := by rw [hDetFull]; exact hevalW.1
              hDecW := by rw [hDetFull]; exact hevalW.2
              hEvalU := fun j => by
                rw [hDetFull]
                have hu := (hU_i ⟨j.val, by omega⟩).2.2.2.2.1.1
                dsimp only [df]
                rw [ArrayLemmas.array_getD_eq_getElem usArr _ 0 (husArr_sz.symm ▸ j.isLt),
                  ArrayLemmas.array_getD_eq_getElem uBs _ 0 (huBs_sz.symm ▸ j.isLt)] at hu
                exact hu
              hDecU := fun j => by
                rw [hDetFull]
                have hu := (hU_i ⟨j.val, by omega⟩).2.2.2.2.1.2
                dsimp only [df]
                rw [ArrayLemmas.array_getD_eq_getElem uBs _ 0 (huBs_sz.symm ▸ j.isLt)] at hu
                exact hu
              hEvalC := by rw [hDetFull]; exact hevalC.1
              hDecC := by rw [hDetFull]; exact hevalC.2
              hUExpandBeforeNext := fun j hj => by
                obtain ⟨prefI, sufI, hsplitI, hfiltI, hdecI⟩ := hU_bef ⟨j.val, by omega⟩ (by dsimp; omega)
                refine ⟨rTau.1.2 ++ rOut.1.2 ++ rIn.1.2 ++ rY.1.2 ++ rBeta.1.2 ++ rBatch.1.2 ++ rAlpha.1.2 ++ prefI, sufI,
                  ?_, ?_, fun c' hc' => ?_⟩
                · have hqJ1 : ratchetQs.getD (sX + sY + k + 5 + (j.val + 1)) ByteArray.empty =
                      qUs.getD (j.val + 1) ByteArray.empty := hQ_u ⟨j.val + 1, hj⟩
                  have hVerFork : rVer.1.2 = rTau.1.2 ++ (rOut.1.2 ++ (rIn.1.2 ++ (rY.1.2 ++
                      (rBeta.1.2 ++ (rBatch.1.2 ++ (rAlpha.1.2 ++ rIPA.1.2)))))) :=
                    (congrArg (fun x => x.1.2) hVerStep).symm
                  rw [hqJ1, hVerFork, hsplitI]
                  simp [List.append_assoc]
                · have hneRoot : (!isExpandQuery (tr0.buf ++ encodeFramedHeaderBytes transcriptTagRatchet "outer_tau")) = true :=
                    hqRoot_notexp
                  have hneIn : (!isExpandQuery (trInAbs.buf ++ encodeFramedHeaderBytes transcriptTagRatchet "inner_r")) = true :=
                    hqIn_notexp
                  have hneBeta : (!isExpandQuery (trBetaAbs.buf ++ encodeFramedHeaderBytes transcriptTagRatchet "batch_beta")) = true :=
                    hqBeta_notexp
                  have hneAlpha : (!isExpandQuery (trAlphaAbs.buf ++ encodeFramedHeaderBytes transcriptTagRatchet "ipa_alpha")) = true :=
                    hqAlpha_notexp
                  simp only [List.filter_append, hqsTau_eq, hqsIn_eq, hqsBeta_eq, hqsAlpha_eq,
                    List.filter_cons, hneRoot, hneIn, hneBeta, hneAlpha, ↓reduceIte,
                    SpartanAux.list_filter_not_expand_of_all_expand hexpTau,
                    SpartanAux.list_filter_not_expand_of_all_expand hexpIn,
                    SpartanAux.list_filter_not_expand_of_all_expand hexpBeta,
                    SpartanAux.list_filter_not_expand_of_all_expand hexpAlpha,
                    hfiltOut, hfiltY, hfiltBatch, hfiltI]
                  dsimp only [ratchetQs]
                  set preList := [qRoot] ++ qOut ++ [qIn] ++ qY ++ [qBeta] ++ qBatch ++ [qAlpha] ++ [qW]
                  have hPreLen : preList.length = sX + sY + k + 5 := by
                    simp [preList, hqOut_len, hqY_len, hqBatch_len]; omega
                  have hRatEq : [qRoot] ++ qOut ++ [qIn] ++ qY ++ [qBeta] ++ qBatch ++ [qAlpha] ++ [qW] ++ qUs ++ [qC] =
                      (preList ++ qUs) ++ [qC] := by simp [preList]
                  rw [hRatEq, List.take_append_of_le_length (by simp [hPreLen, hqUs_len]; omega),
                    List.take_append, List.take_of_length_le (l := preList) (by rw [hPreLen]; omega), hPreLen]
                  have hsub : sX + sY + k + 5 + (j.val + 1) - (sX + sY + k + 5) = j.val + 1 := by omega
                  rw [hsub]
                  simp [preList, List.append_assoc, qRoot, qIn, qBeta, qAlpha]
                · rw [hDetFull] at hc'
                  dsimp only [df]
                  have hdec' := hdecI c' fun q' hq' => hc' q' (List.mem_append_right _ hq')
                  rwa [ArrayLemmas.array_getD_eq_getElem uBs _ 0 (huBs_sz.symm ▸ j.isLt)] at hdec'
            }⟩

/-! ### Section 4: `SlotUniqueAfterProver` & `KeyMultiplicityBound` (Deliverable 3) -/

namespace SpartanAux

lemma listStrictlyInc_append_right : ∀ (l1 l2 : List Nat),
    listStrictlyInc (l1 ++ l2) = true → listStrictlyInc l2 = true
  | [], _, h => h
  | [_], [], _ => rfl
  | [_], _ :: _, h => by
      simp only [List.singleton_append, listStrictlyInc, Bool.and_eq_true] at h
      exact h.2
  | a :: b :: rest, l2, h => by
      simp only [List.cons_append, listStrictlyInc, Bool.and_eq_true] at h
      exact listStrictlyInc_append_right (b :: rest) l2 h.2

/-- If two tapes agree on `< m` and `detEval` on `tape1` finishes with `realized.size ≤ m`,
then `detEval` on `tape2` yields the exact same result and final state. -/
lemma detEval_agree_of_lt {α : Type} (oa : OracleComp Sha256ROSpec α)
    (ω1 ω2 : List Digest32) (m : Nat)
    (hAgree : ∀ s < m, ω1.getD s default = ω2.getD s default) :
    ∀ (c : Sha256ROSpec.QueryCache) (b : ByteArray → Option Nat) (r : Array Digest32),
      (detEval (fun _ d => d) default ω1 oa c b r).2.2.2.size ≤ m →
      detEval (fun _ d => d) default ω1 oa c b r = detEval (fun _ d => d) default ω2 oa c b r := by
  induction oa using OracleComp.inductionOn with
  | pure x =>
      intro c b r _
      simp [detEval_pure]
  | query_bind q k ih =>
      intro c b r hle
      rw [detEval_query_bind, detEval_query_bind]
      rw [detEval_query_bind] at hle
      cases hq : c.toFn q with
      | some v =>
          rw [hq] at hle
          exact ih v c b r hle
      | none =>
          rw [hq] at hle
          dsimp only at hle ⊢
          have hstep := detEval_state_inv ω1 (k (ω1.getD r.size default))
            (c.cacheQuery q (ω1.getD r.size default))
            (Function.update b q (some r.size)) (r.push (ω1.getD r.size default))
          -- Simply observe `r.size < (r.push _).size ≤ final.size ≤ m`
          have hmon : ∀ (ob : OracleComp Sha256ROSpec α) (c' : Sha256ROSpec.QueryCache)
              (b' : ByteArray → Option Nat) (r' : Array Digest32),
              r'.size ≤ (detEval (fun _ d => d) default ω1 ob c' b' r').2.2.2.size := by
            intro ob
            induction ob using OracleComp.inductionOn with
            | pure _ => intro _ _ _; simp [detEval_pure]
            | query_bind q' k' ih' =>
                intro c' b' r'
                rw [detEval_query_bind]
                cases c'.toFn q' with
                | some v' => exact ih' v' c' b' r'
                | none =>
                    exact le_trans (by simp : r'.size ≤ (r'.push _).size) (ih' _ _ _ _)
          have hr_lt : r.size < m := by
            have := hmon (k (ω1.getD r.size default)) (c.cacheQuery q (ω1.getD r.size default))
              (Function.update b q (some r.size)) (r.push (ω1.getD r.size default))
            simp only [Array.size_push] at this
            omega
          have hd : ω1.getD r.size default = ω2.getD r.size default := hAgree r.size hr_lt
          rw [← hd]
          exact ih (ω1.getD r.size default) _ _ _ hle

/-- Fork-log prefix agreement up to slot `j`: if `ω1` and `ω2` agree on `< j` and `r.size ≤ j`,
then either `withForkLog oa` stays within `≤ j` queries (yielding identical outcomes), or both
executions emit the exact same prefix `qsPre` (all born `< j`) followed by the exact same fresh
query `qStar` born at slot `j`. -/
lemma detEval_withForkLog_agree_lt {α : Type} (oa : OracleComp Sha256ROSpec α)
    (ω1 ω2 : List Digest32) (j : Nat)
    (hAgree : ∀ s < j, ω1.getD s default = ω2.getD s default) :
    ∀ (c : Sha256ROSpec.QueryCache) (b : ByteArray → Option Nat) (r : Array Digest32),
      r.size ≤ j → DetStateInv ω1 c b r → DetStateInv ω2 c b r →
      (let r1 := detEval (fun _ d => d) default ω1 (withForkLog oa) c b r
       let r2 := detEval (fun _ d => d) default ω2 (withForkLog oa) c b r
       (r1.2.2.2.size ≤ j ∧ r1 = r2) ∨
       (∃ (qsPre : List ByteArray) (qStar : ByteArray) (tl1 tl2 : List ByteArray),
         r1.1.2 = qsPre ++ qStar :: tl1 ∧
         r2.1.2 = qsPre ++ qStar :: tl2 ∧
         (∀ q ∈ qsPre, ∃ s < j, r1.2.2.1 q = some s ∧ r2.2.2.1 q = some s) ∧
         r1.2.2.1 qStar = some j ∧ r2.2.2.1 qStar = some j)) := by
  induction oa using OracleComp.inductionOn with
  | pure x =>
      intro c b r hr _ _
      exact Or.inl ⟨by simpa [withForkLog_pure, detEval_pure] using hr, by simp [withForkLog_pure, detEval_pure]⟩
  | query_bind q k ih =>
      intro c b r hr hInv1 hInv2
      dsimp only
      rw [withForkLog_query_bind, detEval_query_bind, detEval_query_bind]
      cases hq : c.toFn q with
      | some v =>
          dsimp only
          have hbind1 := detEval_bind (fun _ d => d) default ω1 (withForkLog (k v))
            (fun (a, qs) => pure (a, q :: qs)) c b r
          have hbind2 := detEval_bind (fun _ d => d) default ω2 (withForkLog (k v))
            (fun (a, qs) => pure (a, q :: qs)) c b r
          simp only [detEval_pure] at hbind1 hbind2
          rw [hbind1, hbind2]
          rcases ih v c b r hr hInv1 hInv2 with ⟨hle, heq⟩ | ⟨qsPre, qStar, tl1, tl2, h1, h2, hpre, hs1, hs2⟩
          · exact Or.inl ⟨hle, by rw [heq]⟩
          · have hbn : b q ≠ none := fun h => by
              have hc0 := (hInv1.cbInv q).1.mpr h
              rw [hq] at hc0; cases hc0
            obtain ⟨s0, hb0⟩ := Option.ne_none_iff_exists'.mp hbn
            have hs0_lt : s0 < r.size := hInv1.birth_lt q s0 hb0
            have hst1 := detEval_state_inv ω1 (withForkLog (k v)) c b r hInv1
            have hst2 := detEval_state_inv ω2 (withForkLog (k v)) c b r hInv2
            refine Or.inr ⟨q :: qsPre, qStar, tl1, tl2, by simp [h1], by simp [h2], ?_, hs1, hs2⟩
            intro q' hq'
            rcases List.mem_cons.mp hq' with rfl | hmem
            · exact ⟨s0, lt_of_lt_of_le hs0_lt hr, hst1.2.2.1 q' s0 hb0, hst2.2.2.1 q' s0 hb0⟩
            · exact hpre q' hmem
      | none =>
          dsimp only
          have hbind1 := detEval_bind (fun _ d => d) default ω1
            (withForkLog (k (ω1.getD r.size default))) (fun (a, qs) => pure (a, q :: qs))
            (c.cacheQuery q (ω1.getD r.size default))
            (Function.update b q (some r.size)) (r.push (ω1.getD r.size default))
          have hbind2 := detEval_bind (fun _ d => d) default ω2
            (withForkLog (k (ω2.getD r.size default))) (fun (a, qs) => pure (a, q :: qs))
            (c.cacheQuery q (ω2.getD r.size default))
            (Function.update b q (some r.size)) (r.push (ω2.getD r.size default))
          simp only [detEval_pure] at hbind1 hbind2
          rw [hbind1, hbind2]
          have hInv1' := detStateInv_step ω1 hInv1 hq
          have hInv2' := detStateInv_step ω2 hInv2 hq
          by_cases hlt : r.size < j
          · have hd : ω1.getD r.size default = ω2.getD r.size default := hAgree r.size hlt
            rw [← hd] at hInv2' ⊢
            rcases ih (ω1.getD r.size default)
                (c.cacheQuery q (ω1.getD r.size default))
                (Function.update b q (some r.size)) (r.push (ω1.getD r.size default))
                (by simp; omega) hInv1' hInv2' with ⟨hle, heq⟩ | ⟨qsPre, qStar, tl1, tl2, h1, h2, hpre, hs1, hs2⟩
            · exact Or.inl ⟨hle, by rw [heq]⟩
            · have hst1 := detEval_state_inv ω1 (withForkLog (k (ω1.getD r.size default)))
                (c.cacheQuery q (ω1.getD r.size default))
                (Function.update b q (some r.size)) (r.push (ω1.getD r.size default)) hInv1'
              have hst2 := detEval_state_inv ω2 (withForkLog (k (ω1.getD r.size default)))
                (c.cacheQuery q (ω1.getD r.size default))
                (Function.update b q (some r.size)) (r.push (ω1.getD r.size default)) hInv2'
              refine Or.inr ⟨q :: qsPre, qStar, tl1, tl2, by rw [h1]; rfl, by rw [h2]; rfl, ?_, hs1, hs2⟩
              intro q' hq'
              rcases List.mem_cons.mp hq' with rfl | hmem
              · exact ⟨r.size, hlt,
                  hst1.2.2.1 q' r.size (Function.update_self q' (some r.size) b),
                  hst2.2.2.1 q' r.size (Function.update_self q' (some r.size) b)⟩
              · exact hpre q' hmem
          · have hEqJ : r.size = j := by omega
            have hst1 := detEval_state_inv ω1 (withForkLog (k (ω1.getD r.size default)))
              (c.cacheQuery q (ω1.getD r.size default))
              (Function.update b q (some r.size)) (r.push (ω1.getD r.size default)) hInv1'
            have hst2 := detEval_state_inv ω2 (withForkLog (k (ω2.getD r.size default)))
              (c.cacheQuery q (ω2.getD r.size default))
              (Function.update b q (some r.size)) (r.push (ω2.getD r.size default)) hInv2'
            refine Or.inr ⟨[], q, _, _, rfl, rfl, fun _ h => absurd h List.not_mem_nil, ?_, ?_⟩
            · exact hst1.2.2.1 q j (by rw [← hEqJ, Function.update_self])
            · exact hst2.2.2.1 q j (by rw [← hEqJ, Function.update_self])

/-- Universal `SlotUniqueAfterProver` for ANY Spartan ratchet index `idx`: if `slotOf v = some j`
extracts `df.toStage4.slotsThroughC.getD idx.val 0` and guarantees that every earlier ratchet slot
`< idx.val` is strictly smaller than `j`, then `slotOf` is unique after `detProver`. -/
lemma spartan_ratchetSlot_uniqueAfterProver
    {F Comm Jac CK StdInst RelInst G : Type}
    [FieldModel F] [TranscriptField F] [AddCommGroup G]
    [C : LawfulCommitmentCurve F Comm Jac CK StdInst RelInst G]
    {trOps : ROTranscriptOps F Comm}
    (hOps : LawfulROTranscriptOps F Comm C.ipaOps.affineIsOnCurve trOps)
    (shape : R1CSShape F) (ck : CK)
    (detProver : OracleComp Sha256ROSpec (ROTranscript × RelInst × RelaxedR1CSSNARK Comm F))
    (idx : Fin (spartanNumRatchets shape))
    (slotOf : Stage4View (F × Array F × RelaxedR1CSSNARK Unit F) → Option Nat)
    (hSlot : ∀ (ω : List Digest32) (v : Stage4View (F × Array F × RelaxedR1CSSNARK Unit F)) (j : Nat),
      runView (spartanProgDet (C := C) trOps shape ck detProver) ω = some v →
      slotOf v = some j →
      ∀ td : SpartanTraceData (C := C) hOps shape ck detProver ω v,
        td.df.toStage4.slotsThroughC.getD idx.val 0 = j ∧
        ∀ m < idx.val, td.df.toStage4.slotsThroughC.getD m 0 < j) :
    SlotUniqueAfterProver detProver (spartanVerifDet (C := C) trOps shape ck) slotOf := by
  have hAux : ∀ (ω : List Digest32) (j1 j2 : Nat) (tail1 tail2 : List Digest32)
      (v1 v2 : Stage4View (F × Array F × RelaxedR1CSSNARK Unit F)),
      let qp := (detEval (fun _ d => d) default ω detProver ∅ (fun _ => none) #[]).2.2.2.size
      qp ≤ j1 → j1 < j2 → j2 < ω.length →
      runView (detProver >>= spartanVerifDet (C := C) trOps shape ck) (ω.take j1 ++ tail1) = some v1 →
      slotOf v1 = some j1 →
      runView (detProver >>= spartanVerifDet (C := C) trOps shape ck) (ω.take j2 ++ tail2) = some v2 →
      slotOf v2 = some j2 → False := by
    intro ω j1 j2 tail1 tail2 v1 v2 qp hqp hlt hj2 hRun1 hs1 hRun2 hs2
    set ω1 := ω.take j1 ++ tail1
    set ω2 := ω.take j2 ++ tail2
    have hAg1 : ∀ s < j1, ω.getD s default = ω1.getD s default := fun s hs => by
      dsimp only [ω1]
      rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
        List.getElem?_append_left (by simp; omega), List.getElem?_take_of_lt hs]
    have hAg2 : ∀ s < j2, ω.getD s default = ω2.getD s default := fun s hs => by
      dsimp only [ω2]
      rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
        List.getElem?_append_left (by simp; omega), List.getElem?_take_of_lt hs]
    have hAg12 : ∀ s < j1, ω1.getD s default = ω2.getD s default := fun s hs =>
      (hAg1 s hs).symm.trans (hAg2 s (lt_trans hs hlt))
    have hP1 : detEval (fun _ d => d) default ω detProver ∅ (fun _ => none) #[] =
        detEval (fun _ d => d) default ω1 detProver ∅ (fun _ => none) #[] :=
      detEval_agree_of_lt detProver ω ω1 j1 hAg1 ∅ (fun _ => none) #[] hqp
    have hP2 : detEval (fun _ d => d) default ω detProver ∅ (fun _ => none) #[] =
        detEval (fun _ d => d) default ω2 detProver ∅ (fun _ => none) #[] :=
      detEval_agree_of_lt detProver ω ω2 j2 hAg2 ∅ (fun _ => none) #[] (le_trans hqp (Nat.le_of_lt hlt))
    have hP12 : detEval (fun _ d => d) default ω1 detProver ∅ (fun _ => none) #[] =
        detEval (fun _ d => d) default ω2 detProver ∅ (fun _ => none) #[] := hP1.symm.trans hP2
    have td1 := Classical.choice (spartan_trace_spec hOps shape ck detProver ω1 v1 hRun1)
    have td2 := Classical.choice (spartan_trace_spec hOps shape ck detProver ω2 v2 hRun2)
    obtain ⟨hS1, hPrev1⟩ := hSlot ω1 v1 j1 hRun1 hs1 td1
    obtain ⟨hS2, _⟩ := hSlot ω2 v2 j2 hRun2 hs2 td2
    -- Same prover output `(trInit, U, prf)` and post-prover state `(cP, bP, rP)` with `rP.size = qp ≤ j1`
    have hSameP : (td1.trInit, td1.U, td1.prf) = (td2.trInit, td2.U, td2.prf) := by
      rw [← td1.hProver, ← td2.hProver, hP12]
    rcases Prod.mk.inj hSameP with ⟨hTrEq, hPSub⟩
    rcases Prod.mk.inj hPSub with ⟨hUEq, hPrfEq⟩
    set rP := detEval (fun _ d => d) default ω1 detProver ∅ (fun _ => none) #[]
    have hrP_sz : rP.2.2.2.size ≤ j1 := by rw [← hP1]; exact hqp
    have hInvP1 : DetStateInv ω1 rP.2.1 rP.2.2.1 rP.2.2.2 :=
      (detEval_state_inv ω1 detProver ∅ (fun _ => none) #[] (detStateInv_empty ω1)).1
    have hInvP2 : DetStateInv ω2 rP.2.1 rP.2.2.1 rP.2.2.2 := by
      have h := (detEval_state_inv ω2 detProver ∅ (fun _ => none) #[] (detStateInv_empty ω2)).1
      simpa [rP, hP12] using h
    -- Relate `detEval` of `spartanProgDet` on `ω1` and `ω2` to `withForkLog (romVerifySpartan ...)`
    have hVerEq : ∀ (ω' : List Digest32) (v' : Stage4View (F × Array F × RelaxedR1CSSNARK Unit F))
        (td' : SpartanTraceData (C := C) hOps shape ck detProver ω' v')
        (hrP' : detEval (fun _ d => d) default ω' detProver ∅ (fun _ => none) #[] = rP),
        let rv := detEval (fun _ d => d) default ω'
          (withForkLog (romVerifySpartan C.spartanOps trOps C.side C.deriveU? C.ckH
            C.commitChecked shape ck td'.trInit td'.U td'.prf)) rP.2.1 rP.2.2.1 rP.2.2.2
        rv.1.2 = td'.forkQs ∧
        rv.2 = (detEval (fun _ d => d) default ω'
          (spartanProgDet (C := C) trOps shape ck detProver) ∅ (fun _ => none) #[]).2 := by
      intro ω' v' td' hrP'
      have hb := detEval_bind (fun _ d => d) default ω' detProver
        (spartanVerifDet (C := C) trOps shape ck) ∅ (fun _ => none) #[]
      have h1 : (detEval (fun _ d => d) default ω' detProver ∅ (fun _ => none) #[]).1 =
          (td'.trInit, td'.U, td'.prf) := td'.hProver
      rw [hrP'] at h1 hb
      dsimp only at hb
      rw [h1] at hb
      dsimp only [spartanVerifDet] at hb
      conv_rhs at hb => rw [detEval_bind]; dsimp only; rw [detEval_pure]
      have hout := td'.hOut
      dsimp only [spartanProgDet] at hout ⊢
      rw [hb] at hout ⊢
      split_ifs at hout with hok
      simp only [Option.some.injEq, Prod.mk.injEq] at hout
      exact ⟨hout.2.2, rfl⟩
    have hv1 := hVerEq ω1 v1 td1 rfl
    have hv2 := hVerEq ω2 v2 td2 hP12.symm
    rw [← hTrEq, ← hUEq, ← hPrfEq] at hv2
    -- Apply `detEval_withForkLog_agree_lt` at `j = j1`
    have hFork := detEval_withForkLog_agree_lt
      (romVerifySpartan C.spartanOps trOps C.side C.deriveU? C.ckH
        C.commitChecked shape ck td1.trInit td1.U td1.prf)
      ω1 ω2 j1 hAg12 rP.2.1 rP.2.2.1 rP.2.2.2 hrP_sz hInvP1 hInvP2
    dsimp only at hFork
    rw [hv1.1, hv2.1, hv1.2, hv2.2] at hFork
    have hB1 := td1.hRatchetBirth idx
    have hB2 := td2.hRatchetBirth idx
    rw [hS1] at hB1
    rw [hS2] at hB2
    rcases hFork with ⟨hle, _⟩ | ⟨qsPre, qStar, tl1, tl2, hF1, hF2, hPre, hStar1, hStar2⟩
    · omega
    · -- `qStar` has birth `j1` in run 1, and `td1.ratchetQs.getD idx` also has birth `j1` in run 1 → equal!
      have hqStar_eq : qStar = td1.ratchetQs.getD idx.val ByteArray.empty :=
        detEval_birth_unique_agree (fun _ d => d) default ω1 ω1 j1 (fun _ _ => rfl)
          (spartanProgDet (C := C) trOps shape ck detProver) ∅ (fun _ => none) #[]
          (Nat.zero_le _) (fun _ _ h => by cases h) qStar (td1.ratchetQs.getD idx.val ByteArray.empty)
          hStar1 hB1.1
      have hqStar_notexp : (!isExpandQuery qStar) = true := hqStar_eq ▸ hB1.2.2
      set rPre := qsPre.filter (fun q => !isExpandQuery q)
      have hR1 : td1.ratchetQs = rPre ++ qStar :: (tl1.filter (fun q => !isExpandQuery q)) := by
        rw [← td1.hForkFilter, hF1, List.filter_append, List.filter_cons, hqStar_notexp]; simp [rPre]
      have hR2 : td2.ratchetQs = rPre ++ qStar :: (tl2.filter (fun q => !isExpandQuery q)) := by
        rw [← td2.hForkFilter, hF2, List.filter_append, List.filter_cons, hqStar_notexp]; simp [rPre]
      by_cases hltPre : idx.val < rPre.length
      · have hmem : td1.ratchetQs.getD idx.val ByteArray.empty ∈ qsPre := by
          rw [hR1, list_getD_append_left rPre _ idx.val _ hltPre,
            List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hltPre]
          exact (List.mem_filter.mp (List.getElem_mem hltPre)).1
        obtain ⟨s, hs_lt, hs_b1, _⟩ := hPre _ hmem
        rw [hB1.1] at hs_b1; cases hs_b1; omega
      · by_cases hgtPre : rPre.length < idx.val
        · have hidxPre : rPre.length < spartanNumRatchets shape := lt_trans hgtPre idx.isLt
          have hqAt : td1.ratchetQs.getD rPre.length ByteArray.empty = qStar := by
            rw [hR1, list_getD_append_right rPre _ rPre.length _ le_rfl, Nat.sub_self]; rfl
          have hB1Pre := (td1.hRatchetBirth ⟨rPre.length, hidxPre⟩).1
          dsimp only at hB1Pre
          rw [hqAt, hStar1] at hB1Pre
          have hEqSlot : td1.df.toStage4.slotsThroughC.getD rPre.length 0 = j1 :=
            Option.some.inj hB1Pre.symm
          have hLtSlot := hPrev1 rPre.length hgtPre
          omega
        · have hEqPre : rPre.length = idx.val := by omega
          have hqAt2 : td2.ratchetQs.getD idx.val ByteArray.empty = qStar := by
            rw [hR2, list_getD_append_right rPre _ idx.val _ (by omega), hEqPre, Nat.sub_self]; rfl
          have hB2_1 := hB2.1
          rw [hqAt2, hStar2] at hB2_1
          have hEqJ : j1 = j2 := Option.some.inj hB2_1
          omega
  intro ω j1 j2 tail1 tail2 v1 v2 qp hqp1 hqp2 hj1 hj2 hRun1 hs1 hRun2 hs2
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · exact hAux ω j1 j2 tail1 tail2 v1 v2 hqp1 hlt hj2 hRun1 hs1 hRun2 hs2
  · exact hAux ω j2 j1 tail2 tail1 v2 v1 hqp2 hgt hj1 hRun2 hs2 hRun1 hs1

/-- Indexing lemmas for `DecodedSpartanFull.toStage4.slotsThroughC` and its prefixes/chains. -/
lemma decodedSpartan_slotsThroughAlpha_length' {F : Type} {sX sY k : Nat}
    (df : DecodedSpartanFull F sX sY k) :
    df.toStage4.slotsThroughAlpha.length = sX + sY + k + 4 := by
  simp only [DecodedStage4.slotsThroughAlpha, DecodedSpartanFull.toStage4, ↓reduceIte,
    List.length_append, List.length_cons, List.length_nil, List.length_map, List.length_finRange]
  omega

lemma decodedSpartan_slotsThroughC_length' {F : Type} {sX sY k : Nat}
    (df : DecodedSpartanFull F sX sY k) :
    df.toStage4.slotsThroughC.length = sX + sY + 2 * k + 6 := by
  simp only [DecodedStage4.slotsThroughC, DecodedStage4.slotsThroughW, DecodedStage4.slotsThroughAlpha,
    DecodedSpartanFull.toStage4, ↓reduceIte, List.length_append, List.length_cons, List.length_nil,
    List.length_map, List.length_finRange]
  omega

lemma decodedSpartan_slotsThroughAlpha_eq_take {F : Type} {sX sY k : Nat}
    (df : DecodedSpartanFull F sX sY k) :
    df.toStage4.slotsThroughAlpha = df.toStage4.slotsThroughC.take (sX + sY + k + 4) := by
  have hlen := decodedSpartan_slotsThroughAlpha_length' df
  dsimp only [DecodedStage4.slotsThroughC, DecodedStage4.slotsThroughW]
  rw [List.append_assoc, List.append_assoc, ← hlen, List.take_left]

lemma decodedSpartan_slotsThroughW_eq_take {F : Type} {sX sY k : Nat}
    (df : DecodedSpartanFull F sX sY k) :
    df.toStage4.slotsThroughW = df.toStage4.slotsThroughC.take (sX + sY + k + 5) := by
  have hlen : df.toStage4.slotsThroughW.length = sX + sY + k + 5 := by
    simp [DecodedStage4.slotsThroughW, decodedSpartan_slotsThroughAlpha_length']
  dsimp only [DecodedStage4.slotsThroughC]
  rw [List.append_assoc, ← hlen, List.take_left]

lemma decodedSpartan_slotsThroughU_eq_take {F : Type} {sX sY k : Nat}
    (df : DecodedSpartanFull F sX sY k) (j : Fin k) :
    df.toStage4.slotsThroughU j = df.toStage4.slotsThroughC.take (sX + sY + k + 6 + j.val) := by
  have hWlen : df.toStage4.slotsThroughW.length = sX + sY + k + 5 := by
    simp [DecodedStage4.slotsThroughW, decodedSpartan_slotsThroughAlpha_length']
  have hMap : (List.finRange k).map df.toStage4.uSlots =
      (List.finRange (j.val + 1)).map (fun i => df.toStage4.uSlots ⟨i.val, by omega⟩) ++
      ((List.finRange k).map df.toStage4.uSlots).drop (j.val + 1) := by
    refine List.ext_getElem (by simp) fun n hn1 hn2 => ?_
    by_cases hlt : n < j.val + 1
    · rw [List.getElem_append_left (by simp [hlt])]
      simp
    · rw [List.getElem_append_right (by simp; omega)]
      simp only [List.length_map, List.length_finRange, List.getElem_drop, List.getElem_map,
        List.getElem_finRange]
      congr 1; apply Fin.ext; simp only [Fin.val_cast]; omega
  dsimp only [DecodedStage4.slotsThroughC, DecodedStage4.slotsThroughU]
  rw [hMap, ← List.append_assoc, List.append_assoc _ _ [df.toStage4.cSlot]]
  have hlen : (df.toStage4.slotsThroughW ++
      (List.finRange (j.val + 1)).map (fun i => df.toStage4.uSlots ⟨i.val, by omega⟩)).length =
      sX + sY + k + 6 + j.val := by
    simp [hWlen]; omega
  rw [← hlen, List.take_left]

lemma decodedSpartan_slotsThroughC_getD_key {F : Type} {sX sY k : Nat}
    (df : DecodedSpartanFull F sX sY k) :
    df.toStage4.slotsThroughC.getD 0 0 = df.rootSlot ∧
    df.toStage4.slotsThroughC.getD (sX + sY + k + 3) 0 = df.alphaSlot ∧
    df.toStage4.slotsThroughC.getD (sX + sY + k + 4) 0 = df.wSlot ∧
    (∀ j : Fin k, df.toStage4.slotsThroughC.getD (sX + sY + k + 5 + j.val) 0 = df.uSlots j) ∧
    df.toStage4.slotsThroughC.getD (sX + sY + 2 * k + 5) 0 = df.cSlot := by
  have hAlen := decodedSpartan_slotsThroughAlpha_length' df
  have hWlen : df.toStage4.slotsThroughW.length = sX + sY + k + 5 := by
    simp [DecodedStage4.slotsThroughW, hAlen]
  have hClen := decodedSpartan_slotsThroughC_length' df
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · simp [DecodedStage4.slotsThroughC, DecodedStage4.slotsThroughW, DecodedStage4.slotsThroughAlpha,
      DecodedSpartanFull.toStage4]
  · have h1 := decodedSpartan_slotsThroughAlpha_eq_take df
    have hget : df.toStage4.slotsThroughAlpha.getD (sX + sY + k + 3) 0 = df.alphaSlot := by
      have hlast : df.toStage4.slotsThroughAlpha.getLastD 0 = df.alphaSlot :=
        DecodedStage4.slotsThroughAlpha_getLastD df.toStage4 rfl
      rw [list_getLastD_eq_getElem _ 0 (by omega)] at hlast
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega)]
      have hsub : df.toStage4.slotsThroughAlpha.length - 1 = sX + sY + k + 3 := by omega
      simpa only [hsub, Option.getD_some] using hlast
    rw [h1, List.getD_eq_getElem?_getD, List.getElem?_take_of_lt (by omega), ← List.getD_eq_getElem?_getD] at hget
    exact hget
  · have h1 := decodedSpartan_slotsThroughW_eq_take df
    have hget : df.toStage4.slotsThroughW.getD (sX + sY + k + 4) 0 = df.wSlot := by
      dsimp only [DecodedStage4.slotsThroughW]
      rw [list_getD_append_right _ _ _ _ (by omega), hAlen, Nat.sub_self]; rfl
    rw [h1, List.getD_eq_getElem?_getD, List.getElem?_take_of_lt (by omega), ← List.getD_eq_getElem?_getD] at hget
    exact hget
  · intro j
    dsimp only [DecodedStage4.slotsThroughC]
    rw [list_getD_append_left _ _ _ _ (by simp [hWlen]),
      list_getD_append_right _ _ _ _ (by omega), hWlen]
    have hsub : sX + sY + k + 5 + j.val - (sX + sY + k + 5) = j.val := by omega
    rw [hsub, list_getD_map_finRange k df.toStage4.uSlots j.val j.isLt 0]; rfl
  · dsimp only [DecodedStage4.slotsThroughC]
    rw [list_getD_append_right _ _ _ _ (by simp [hWlen]; omega)]
    have hsub : sX + sY + 2 * k + 5 - (df.toStage4.slotsThroughW ++ (List.finRange k).map df.toStage4.uSlots).length = 0 := by
      simp [hWlen]; omega
    rw [hsub]; rfl

lemma listStrictlyInc_take_getD_lt (l : List Nat) {idx : Nat} (hidx : idx < l.length)
    (hInc : listStrictlyInc (l.take (idx + 1)) = true) {m : Nat} (hm : m < idx) :
    l.getD m 0 < l.getD idx 0 := by
  have hTakeLen : (l.take (idx + 1)).length = idx + 1 := by
    rw [List.length_take]; exact Nat.min_eq_left (by omega)
  have hlt := listStrictlyInc_getElem_lt _ hInc (i := m) (j := idx) (by omega) (by omega) hm
  rw [List.getElem_take, List.getElem_take] at hlt
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
    List.getElem?_eq_getElem (by omega), List.getElem?_eq_getElem hidx]
  exact hlt

lemma decodedSpartan_chainThroughU_getD {F : Type} {sX sY k : Nat}
    (df : DecodedSpartanFull F sX sY k) (j : Fin k) :
    let off := sX + sY + k + 4
    (listStrictlyInc (df.toStage4.slotsThroughU j) = true → listStrictlyInc (df.toStage4.chainThroughU j) = true) ∧
    (df.toStage4.chainThroughU j).length = j.val + 2 ∧
    ∀ m (hm : m < j.val + 2),
      df.toStage4.slotsThroughC.getD (off + m) 0 = (df.toStage4.chainThroughU j)[m]'(by simp [DecodedStage4.chainThroughU]; omega) := by
  dsimp only
  have hSplit : df.toStage4.slotsThroughU j =
      df.toStage4.slotsThroughAlpha ++ df.toStage4.chainThroughU j := by
    simp [DecodedStage4.slotsThroughU, DecodedStage4.slotsThroughW, DecodedStage4.chainThroughU,
      List.append_assoc]
  have hAlen : df.toStage4.slotsThroughAlpha.length = sX + sY + k + 4 :=
    decodedSpartan_slotsThroughAlpha_length' df
  have hTake := decodedSpartan_slotsThroughU_eq_take df j
  have hClen := decodedSpartan_slotsThroughC_length' df
  have hChLen : (df.toStage4.chainThroughU j).length = j.val + 2 := by
    simp [DecodedStage4.chainThroughU]
  refine ⟨fun hInc => listStrictlyInc_append_right _ _ (hSplit ▸ hInc), hChLen, fun m hm => ?_⟩
  have hlt1 : sX + sY + k + 4 + m < (df.toStage4.slotsThroughU j).length := by
    rw [hSplit, List.length_append, hAlen, hChLen]; omega
  have h1 : (df.toStage4.slotsThroughU j)[sX + sY + k + 4 + m]'hlt1 =
      (df.toStage4.chainThroughU j)[m]'(hChLen.symm ▸ hm) := by
    have hge : df.toStage4.slotsThroughAlpha.length ≤ sX + sY + k + 4 + m := by omega
    have hsub : sX + sY + k + 4 + m - df.toStage4.slotsThroughAlpha.length = m := by omega
    rw [List.getElem_of_eq hSplit hlt1, List.getElem_append_right hge]
    congr 1
  have h2 : (df.toStage4.slotsThroughU j)[sX + sY + k + 4 + m]'hlt1 =
      df.toStage4.slotsThroughC[sX + sY + k + 4 + m]'(by have := j.isLt; omega) := by
    rw [List.getElem_of_eq hTake hlt1, List.getElem_take]
  rw [← h1, h2, List.getD_eq_getElem?_getD,
    List.getElem?_eq_getElem (by have := j.isLt; omega)]
  rfl

lemma decodedSpartan_chainThroughC_getD {F : Type} {sX sY k : Nat}
    (df : DecodedSpartanFull F sX sY k) :
    let off := sX + sY + k + 4
    (listStrictlyInc df.toStage4.slotsThroughC = true → listStrictlyInc df.toStage4.chainThroughC = true) ∧
    df.toStage4.chainThroughC.length = k + 2 ∧
    ∀ m (hm : m < k + 2),
      df.toStage4.slotsThroughC.getD (off + m) 0 = df.toStage4.chainThroughC[m]'(by simp [DecodedStage4.chainThroughC]; omega) := by
  dsimp only
  have hSplit : df.toStage4.slotsThroughC =
      df.toStage4.slotsThroughAlpha ++ df.toStage4.chainThroughC := by
    simp [DecodedStage4.slotsThroughC, DecodedStage4.slotsThroughW, DecodedStage4.chainThroughC,
      List.append_assoc]
  have hAlen : df.toStage4.slotsThroughAlpha.length = sX + sY + k + 4 :=
    decodedSpartan_slotsThroughAlpha_length' df
  have hClen := decodedSpartan_slotsThroughC_length' df
  have hChLen : df.toStage4.chainThroughC.length = k + 2 := by
    simp [DecodedStage4.chainThroughC]
  refine ⟨fun hInc => listStrictlyInc_append_right _ _ (hSplit ▸ hInc), hChLen, fun m hm => ?_⟩
  have hlt1 : sX + sY + k + 4 + m < df.toStage4.slotsThroughC.length := by omega
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt1, Option.getD_some]
  have hge : df.toStage4.slotsThroughAlpha.length ≤ sX + sY + k + 4 + m := by omega
  have hsub : sX + sY + k + 4 + m - df.toStage4.slotsThroughAlpha.length = m := by omega
  rw [List.getElem_of_eq hSplit hlt1, List.getElem_append_right hge]
  congr 1

end SpartanAux

/-- `SlotUniqueAfterProver` for any ratchet index `idx` guarded by `listStrictlyInc (slotsThroughC.take (idx + 1))`. -/
theorem spartan_slotUniqueAfterProver_idx
    {F Comm Jac CK StdInst RelInst G : Type}
    [FieldModel F] [TranscriptField F] [AddCommGroup G]
    [C : LawfulCommitmentCurve F Comm Jac CK StdInst RelInst G]
    {trOps : ROTranscriptOps F Comm}
    (hOps : LawfulROTranscriptOps F Comm C.ipaOps.affineIsOnCurve trOps)
    (shape : R1CSShape F) (ck : CK)
    (detProver : OracleComp Sha256ROSpec (ROTranscript × RelInst × RelaxedR1CSSNARK Comm F))
    (idx : Fin (spartanNumRatchets shape)) :
    SlotUniqueAfterProver detProver (spartanVerifDet (C := C) trOps shape ck)
      (fun v => (spartanDecodeStage4 hOps.modLimbs hOps.ofCanonical hOps.fallbackZero hOps.fallbackOne
        shape v).bind fun sp =>
          if listStrictlyInc (sp.slotsThroughC.take (idx.val + 1)) then
            some (sp.slotsThroughC.getD idx.val 0)
          else none) := by
  apply SpartanAux.spartan_ratchetSlot_uniqueAfterProver hOps shape ck detProver idx
  intro ω v j _ hSlot td
  have hDec : spartanDecodeStage4 hOps.modLimbs hOps.ofCanonical hOps.fallbackZero hOps.fallbackOne
      shape v = some td.df.toStage4 := by
    simp [spartanDecodeStage4, td.hDecodeFull]
  rw [hDec, Option.bind_some] at hSlot
  split_ifs at hSlot with hInc
  cases hSlot
  have hLenC := SpartanAux.decodedSpartan_slotsThroughC_length shape td.df
  exact ⟨rfl, fun m hm => SpartanAux.listStrictlyInc_take_getD_lt _ (hLenC.symm ▸ idx.isLt) hInc hm⟩

theorem spartan_slotUniqueAfterProver_root
    {F Comm Jac CK StdInst RelInst G : Type}
    [FieldModel F] [TranscriptField F] [AddCommGroup G]
    [C : LawfulCommitmentCurve F Comm Jac CK StdInst RelInst G]
    {trOps : ROTranscriptOps F Comm}
    (hOps : LawfulROTranscriptOps F Comm C.ipaOps.affineIsOnCurve trOps)
    (shape : R1CSShape F) (ck : CK)
    (detProver : OracleComp Sha256ROSpec (ROTranscript × RelInst × RelaxedR1CSSNARK Comm F)) :
    SlotUniqueAfterProver detProver (spartanVerifDet (C := C) trOps shape ck)
      (spartanRootSlotOf hOps.modLimbs hOps.ofCanonical hOps.fallbackZero hOps.fallbackOne shape) := by
  apply SpartanAux.spartan_ratchetSlot_uniqueAfterProver hOps shape ck detProver
    ⟨0, by dsimp only [spartanNumRatchets]; omega⟩
  intro ω v j _ hSlot td
  dsimp only [spartanRootSlotOf] at hSlot
  rw [td.hDecodeFull, Option.map_some, Option.some.injEq] at hSlot
  exact ⟨(SpartanAux.decodedSpartan_slotsThroughC_getD_key td.df).1.trans hSlot, fun m hm => absurd hm (Nat.not_lt_zero _)⟩

theorem spartan_slotUniqueAfterProver_alpha
    {F Comm Jac CK StdInst RelInst G : Type}
    [FieldModel F] [TranscriptField F] [AddCommGroup G]
    [C : LawfulCommitmentCurve F Comm Jac CK StdInst RelInst G]
    {trOps : ROTranscriptOps F Comm}
    (hOps : LawfulROTranscriptOps F Comm C.ipaOps.affineIsOnCurve trOps)
    (shape : R1CSShape F) (ck : CK)
    (detProver : OracleComp Sha256ROSpec (ROTranscript × RelInst × RelaxedR1CSSNARK Comm F)) :
    SlotUniqueAfterProver detProver (spartanVerifDet (C := C) trOps shape ck)
      (stage4SlotAlpha (spartanDecodeStage4 hOps.modLimbs hOps.ofCanonical hOps.fallbackZero hOps.fallbackOne shape)) := by
  let idx : Fin (spartanNumRatchets shape) :=
    ⟨shape.numRoundsX + shape.numRoundsY + shape.numRoundsK + 3, by dsimp only [spartanNumRatchets]; omega⟩
  apply SpartanAux.spartan_ratchetSlot_uniqueAfterProver hOps shape ck detProver idx
  intro ω v j _ hSlot td
  dsimp only [stage4SlotAlpha, spartanDecodeStage4] at hSlot
  rw [td.hDecodeFull, Option.map_some, Option.bind_some] at hSlot
  split_ifs at hSlot with hInc
  cases hSlot
  have hKey := (SpartanAux.decodedSpartan_slotsThroughC_getD_key td.df).2.1
  have hLenC := SpartanAux.decodedSpartan_slotsThroughC_length shape td.df
  rw [SpartanAux.decodedSpartan_slotsThroughAlpha_eq_take] at hInc
  refine ⟨hKey, fun m hm => ?_⟩
  have hlt := SpartanAux.listStrictlyInc_take_getD_lt _ (hLenC.symm ▸ idx.isLt) hInc hm
  change td.df.toStage4.slotsThroughC.getD m 0 < td.df.alphaSlot
  rw [← hKey]; exact hlt

theorem spartan_slotUniqueAfterProver_w
    {F Comm Jac CK StdInst RelInst G : Type}
    [FieldModel F] [TranscriptField F] [AddCommGroup G]
    [C : LawfulCommitmentCurve F Comm Jac CK StdInst RelInst G]
    {trOps : ROTranscriptOps F Comm}
    (hOps : LawfulROTranscriptOps F Comm C.ipaOps.affineIsOnCurve trOps)
    (shape : R1CSShape F) (ck : CK)
    (detProver : OracleComp Sha256ROSpec (ROTranscript × RelInst × RelaxedR1CSSNARK Comm F)) :
    SlotUniqueAfterProver detProver (spartanVerifDet (C := C) trOps shape ck)
      (stage4SlotW (spartanDecodeStage4 hOps.modLimbs hOps.ofCanonical hOps.fallbackZero hOps.fallbackOne shape)) := by
  let idx : Fin (spartanNumRatchets shape) :=
    ⟨shape.numRoundsX + shape.numRoundsY + shape.numRoundsK + 4, by dsimp only [spartanNumRatchets]; omega⟩
  apply SpartanAux.spartan_ratchetSlot_uniqueAfterProver hOps shape ck detProver idx
  intro ω v j _ hSlot td
  dsimp only [stage4SlotW, spartanDecodeStage4] at hSlot
  rw [td.hDecodeFull, Option.map_some, Option.bind_some] at hSlot
  split_ifs at hSlot with hInc
  cases hSlot
  have hKey := (SpartanAux.decodedSpartan_slotsThroughC_getD_key td.df).2.2.1
  have hLenC := SpartanAux.decodedSpartan_slotsThroughC_length shape td.df
  rw [SpartanAux.decodedSpartan_slotsThroughW_eq_take] at hInc
  refine ⟨hKey, fun m hm => ?_⟩
  have hlt := SpartanAux.listStrictlyInc_take_getD_lt _ (hLenC.symm ▸ idx.isLt) hInc hm
  change td.df.toStage4.slotsThroughC.getD m 0 < td.df.wSlot
  rw [← hKey]; exact hlt

theorem spartan_slotUniqueAfterProver_u
    {F Comm Jac CK StdInst RelInst G : Type}
    [FieldModel F] [TranscriptField F] [AddCommGroup G]
    [C : LawfulCommitmentCurve F Comm Jac CK StdInst RelInst G]
    {trOps : ROTranscriptOps F Comm}
    (hOps : LawfulROTranscriptOps F Comm C.ipaOps.affineIsOnCurve trOps)
    (shape : R1CSShape F) (ck : CK)
    (detProver : OracleComp Sha256ROSpec (ROTranscript × RelInst × RelaxedR1CSSNARK Comm F))
    (j : Fin shape.numRoundsK) :
    SlotUniqueAfterProver detProver (spartanVerifDet (C := C) trOps shape ck)
      (stage4SlotU (spartanDecodeStage4 hOps.modLimbs hOps.ofCanonical hOps.fallbackZero hOps.fallbackOne shape) j) := by
  let idx : Fin (spartanNumRatchets shape) :=
    ⟨shape.numRoundsX + shape.numRoundsY + shape.numRoundsK + 5 + j.val,
      by dsimp only [spartanNumRatchets]; have := j.isLt; omega⟩
  apply SpartanAux.spartan_ratchetSlot_uniqueAfterProver hOps shape ck detProver idx
  intro ω v slot _ hSlot td
  dsimp only [stage4SlotU, spartanDecodeStage4] at hSlot
  rw [td.hDecodeFull, Option.map_some, Option.bind_some] at hSlot
  split_ifs at hSlot with hInc
  cases hSlot
  have hKey := (SpartanAux.decodedSpartan_slotsThroughC_getD_key td.df).2.2.2.1 j
  have hLenC := SpartanAux.decodedSpartan_slotsThroughC_length shape td.df
  rw [SpartanAux.decodedSpartan_slotsThroughU_eq_take] at hInc
  have hEqTake : shape.numRoundsX + shape.numRoundsY + shape.numRoundsK + 6 + j.val = idx.val + 1 := by
    dsimp only [idx]; omega
  rw [hEqTake] at hInc
  refine ⟨hKey, fun m hm => ?_⟩
  have hlt := SpartanAux.listStrictlyInc_take_getD_lt _ (hLenC.symm ▸ idx.isLt) hInc hm
  change td.df.toStage4.slotsThroughC.getD m 0 < td.df.uSlots j
  rw [← hKey]; exact hlt

theorem spartan_slotUniqueAfterProver_c
    {F Comm Jac CK StdInst RelInst G : Type}
    [FieldModel F] [TranscriptField F] [AddCommGroup G]
    [C : LawfulCommitmentCurve F Comm Jac CK StdInst RelInst G]
    {trOps : ROTranscriptOps F Comm}
    (hOps : LawfulROTranscriptOps F Comm C.ipaOps.affineIsOnCurve trOps)
    (shape : R1CSShape F) (ck : CK)
    (detProver : OracleComp Sha256ROSpec (ROTranscript × RelInst × RelaxedR1CSSNARK Comm F)) :
    SlotUniqueAfterProver detProver (spartanVerifDet (C := C) trOps shape ck)
      (stage4SlotC (spartanDecodeStage4 hOps.modLimbs hOps.ofCanonical hOps.fallbackZero hOps.fallbackOne shape)) := by
  let idx : Fin (spartanNumRatchets shape) :=
    ⟨shape.numRoundsX + shape.numRoundsY + 2 * shape.numRoundsK + 5,
      by dsimp only [spartanNumRatchets]; omega⟩
  apply SpartanAux.spartan_ratchetSlot_uniqueAfterProver hOps shape ck detProver idx
  intro ω v j _ hSlot td
  dsimp only [stage4SlotC, spartanDecodeStage4] at hSlot
  rw [td.hDecodeFull, Option.map_some, Option.bind_some] at hSlot
  split_ifs at hSlot with hInc
  cases hSlot
  have hKey := (SpartanAux.decodedSpartan_slotsThroughC_getD_key td.df).2.2.2.2
  have hLenC := SpartanAux.decodedSpartan_slotsThroughC_length shape td.df
  have hTakeAll : td.df.toStage4.slotsThroughC.take (idx.val + 1) = td.df.toStage4.slotsThroughC :=
    List.take_of_length_le (by rw [hLenC]; dsimp only [spartanNumRatchets, idx]; omega)
  refine ⟨hKey, fun m hm => ?_⟩
  have hlt := SpartanAux.listStrictlyInc_take_getD_lt _ (hLenC.symm ▸ idx.isLt) (hTakeAll.symm ▸ hInc) hm
  change td.df.toStage4.slotsThroughC.getD m 0 < td.df.cSlot
  rw [← hKey]; exact hlt

/-- `KeyMultiplicityBound` for `stage4OkAlpha` (`slotsThroughAlpha` backward ratchet chain). -/
theorem spartan_keyMultiplicityBound_alpha
    {F Comm Jac CK StdInst RelInst G : Type}
    [FieldModel F] [TranscriptField F] [AddCommGroup G]
    [C : LawfulCommitmentCurve F Comm Jac CK StdInst RelInst G]
    {trOps : ROTranscriptOps F Comm}
    (hOps : LawfulROTranscriptOps F Comm C.ipaOps.affineIsOnCurve trOps)
    (shape : R1CSShape F) (ck : CK)
    (detProver : OracleComp Sha256ROSpec (ROTranscript × RelInst × RelaxedR1CSSNARK Comm F)) :
    KeyMultiplicityBound (spartanProgDet (C := C) trOps shape ck detProver)
      (fun ch v => stage4OkAlpha
        (spartanDecodeStage4 hOps.modLimbs hOps.ofCanonical hOps.fallbackZero hOps.fallbackOne shape)
        (ch.getLastD 0) ch v)
      (fun ch => ch.getLastD 0) (fun pref => 2 ^ listDupCount pref) := by
  apply keyMultiplicityBound_of_backwardRatchetChain _ _
    (shape.numRoundsX + shape.numRoundsY + shape.numRoundsK + 2)
  intro ω ch v hRun hOk
  have td := Classical.choice (spartan_trace_spec hOps shape ck detProver ω v hRun)
  dsimp only [stage4OkAlpha, spartanDecodeStage4] at hOk
  rw [td.hDecodeFull, Option.map_some] at hOk
  simp only [Bool.and_eq_true, beq_iff_eq] at hOk
  rcases hOk with ⟨⟨⟨_, _⟩, hInc⟩, hChEq⟩
  have hLen : ch.length = shape.numRoundsX + shape.numRoundsY + shape.numRoundsK + 2 + 2 := by
    rw [← hChEq, SpartanAux.decodedSpartan_slotsThroughAlpha_length' td.df]
  have hTake := SpartanAux.decodedSpartan_slotsThroughAlpha_eq_take td.df
  have hLenC := SpartanAux.decodedSpartan_slotsThroughC_length shape td.df
  refine ⟨hLen, fun i hi => listStrictlyInc_getElem_lt ch (hChEq ▸ hInc) (by omega) hi (by omega),
    fun i => td.ratchetQs.getD i.val ByteArray.empty, ?_, ?_⟩
  · intro i
    have hB := (td.hRatchetBirth ⟨i.val, by dsimp only [spartanNumRatchets]; have := i.isLt; omega⟩).1
    dsimp only at hB
    have hGet : td.df.toStage4.slotsThroughC.getD i.val 0 = ch[i.val]'(by omega) := by
      have h1 : ch[i.val]'(by omega) = (td.df.toStage4.slotsThroughC.take (shape.numRoundsX + shape.numRoundsY + shape.numRoundsK + 4))[i.val]'(by rw [← hTake, hChEq]; omega) := by
        simp only [← hTake, hChEq]
      rw [h1, List.getElem_take, List.getD_eq_getElem?_getD,
        List.getElem?_eq_getElem (by rw [hLenC]; dsimp only [spartanNumRatchets]; have := i.isLt; omega)]
      rfl
    rw [hGet] at hB; exact hB
  · intro i hi
    have hS := td.hRatchetStep i (by dsimp only [spartanNumRatchets]; omega)
    have hGet : td.df.toStage4.slotsThroughC.getD i 0 = ch[i]'(by omega) := by
      have h1 : ch[i]'(by omega) = (td.df.toStage4.slotsThroughC.take (shape.numRoundsX + shape.numRoundsY + shape.numRoundsK + 4))[i]'(by rw [← hTake, hChEq]; omega) := by
        simp only [← hTake, hChEq]
      rw [h1, List.getElem_take, List.getD_eq_getElem?_getD,
        List.getElem?_eq_getElem (by rw [hLenC]; dsimp only [spartanNumRatchets]; omega)]
      rfl
    rw [hGet] at hS; exact hS

/-- `KeyMultiplicityBound` for `stage4OkU` (`chainThroughU j` backward ratchet chain). -/
theorem spartan_keyMultiplicityBound_u
    {F Comm Jac CK StdInst RelInst G : Type}
    [FieldModel F] [TranscriptField F] [AddCommGroup G]
    [C : LawfulCommitmentCurve F Comm Jac CK StdInst RelInst G]
    {trOps : ROTranscriptOps F Comm}
    (hOps : LawfulROTranscriptOps F Comm C.ipaOps.affineIsOnCurve trOps)
    (shape : R1CSShape F) (ck : CK)
    (detProver : OracleComp Sha256ROSpec (ROTranscript × RelInst × RelaxedR1CSSNARK Comm F))
    (j : Fin shape.numRoundsK) :
    KeyMultiplicityBound (spartanProgDet (C := C) trOps shape ck detProver)
      (fun ch v => stage4OkU
        (spartanDecodeStage4 hOps.modLimbs hOps.ofCanonical hOps.fallbackZero hOps.fallbackOne shape)
        j (ch.getLastD 0) ch v)
      (fun ch => ch.getLastD 0) (fun pref => 2 ^ listDupCount pref) := by
  apply keyMultiplicityBound_of_backwardRatchetChain _ _ j.val
  intro ω ch v hRun hOk
  have td := Classical.choice (spartan_trace_spec hOps shape ck detProver ω v hRun)
  dsimp only [stage4OkU, spartanDecodeStage4] at hOk
  rw [td.hDecodeFull, Option.map_some] at hOk
  simp only [Bool.and_eq_true, beq_iff_eq] at hOk
  rcases hOk with ⟨⟨_, hInc⟩, hChEq⟩
  obtain ⟨hIncCh', hLen', hGet'⟩ := SpartanAux.decodedSpartan_chainThroughU_getD td.df j
  subst hChEq
  let off := shape.numRoundsX + shape.numRoundsY + shape.numRoundsK + 4
  refine ⟨hLen', fun i hi => listStrictlyInc_getElem_lt _ (hIncCh' hInc) (by omega) hi (by omega),
    fun i => td.ratchetQs.getD (off + i.val) ByteArray.empty, ?_, ?_⟩
  · intro i
    have hB := (td.hRatchetBirth ⟨off + i.val, by dsimp only [spartanNumRatchets, off]; have := j.isLt; have := i.isLt; omega⟩).1
    dsimp only at hB
    rw [hGet' i.val i.isLt] at hB; exact hB
  · intro i hi
    have hS := td.hRatchetStep (off + i) (by dsimp only [spartanNumRatchets, off]; have := j.isLt; omega)
    have hadd : off + i + 1 = off + (i + 1) := by omega
    rw [hadd, hGet' i (by omega)] at hS; exact hS

/-- `KeyMultiplicityBound` for `stage4OkC` (`chainThroughC` backward ratchet chain). -/
theorem spartan_keyMultiplicityBound_c
    {F Comm Jac CK StdInst RelInst G : Type}
    [FieldModel F] [TranscriptField F] [AddCommGroup G]
    [C : LawfulCommitmentCurve F Comm Jac CK StdInst RelInst G]
    {trOps : ROTranscriptOps F Comm}
    (hOps : LawfulROTranscriptOps F Comm C.ipaOps.affineIsOnCurve trOps)
    (shape : R1CSShape F) (ck : CK)
    (detProver : OracleComp Sha256ROSpec (ROTranscript × RelInst × RelaxedR1CSSNARK Comm F)) :
    KeyMultiplicityBound (spartanProgDet (C := C) trOps shape ck detProver)
      (fun ch v => stage4OkC
        (spartanDecodeStage4 hOps.modLimbs hOps.ofCanonical hOps.fallbackZero hOps.fallbackOne shape)
        (ch.getLastD 0) ch v)
      (fun ch => ch.getLastD 0) (fun pref => 2 ^ listDupCount pref) := by
  apply keyMultiplicityBound_of_backwardRatchetChain _ _ shape.numRoundsK
  intro ω ch v hRun hOk
  have td := Classical.choice (spartan_trace_spec hOps shape ck detProver ω v hRun)
  dsimp only [stage4OkC, spartanDecodeStage4] at hOk
  rw [td.hDecodeFull, Option.map_some] at hOk
  simp only [Bool.and_eq_true, beq_iff_eq] at hOk
  rcases hOk with ⟨⟨_, hInc⟩, hChEq⟩
  obtain ⟨hIncCh', hLen', hGet'⟩ := SpartanAux.decodedSpartan_chainThroughC_getD td.df
  subst hChEq
  let off := shape.numRoundsX + shape.numRoundsY + shape.numRoundsK + 4
  refine ⟨hLen', fun i hi => listStrictlyInc_getElem_lt _ (hIncCh' hInc) (by omega) hi (by omega),
    fun i => td.ratchetQs.getD (off + i.val) ByteArray.empty, ?_, ?_⟩
  · intro i
    have hB := (td.hRatchetBirth ⟨off + i.val, by dsimp only [spartanNumRatchets, off]; have := i.isLt; omega⟩).1
    dsimp only at hB
    rw [hGet' i.val i.isLt] at hB; exact hB
  · intro i hi
    have hS := td.hRatchetStep (off + i) (by dsimp only [spartanNumRatchets, off]; omega)
    have hadd : off + i + 1 = off + (i + 1) := by omega
    rw [hadd, hGet' i (by omega)] at hS; exact hS

/-! ### Section 5: Unconditional Deterministic Soundness (`spartan_stage4DoubleCheck_sound`, Deliverable 5) -/

namespace SpartanAux

lemma mem_support_evalPureRew_bind {Full Proj α β : Type}
    (progDet : OracleComp Sha256ROSpec (Option (Full × Proj × List ByteArray)))
    (N_max : Nat)
    (c1 : OracleComp (unifSpec + InternalSeededRerunSpec Digest32 Proj) α)
    (c2 : α → OracleComp (unifSpec + InternalSeededRerunSpec Digest32 Proj) β)
    (b : β) (n : Nat) :
    (b, n) ∈ support (evalPureRew progDet N_max (c1 >>= c2)) ↔
      ∃ (a : α) (n1 n2 : Nat),
        (a, n1) ∈ support (evalPureRew progDet N_max c1) ∧
        (b, n2) ∈ support (evalPureRew progDet N_max (c2 a)) ∧
        n1 + n2 = n := by
  rw [evalPureRew_bind, mem_support_bind_iff]
  constructor
  · rintro ⟨⟨a, n1⟩, h1, h2⟩
    dsimp only at h2
    rw [mem_support_bind_iff] at h2
    rcases h2 with ⟨⟨b', n2⟩, h2', h3⟩
    simp only [mem_support_pure_iff, Prod.mk.injEq] at h3
    rcases h3 with ⟨rfl, rfl⟩
    exact ⟨a, n1, n2, h1, h2', rfl⟩
  · rintro ⟨a, n1, n2, h1, h2, rfl⟩
    refine ⟨(a, n1), h1, ?_⟩
    dsimp only
    rw [mem_support_bind_iff]
    exact ⟨(b, n2), h2, by simp⟩

lemma spartanDecodeFull_fields {F : Type}
    (modLimbs : Limbs4) (ofCanonical : Limbs4 → F) (fallbackZero fallbackOne : F)
    (sX sY k : Nat) (v : Stage4View (F × Array F × RelaxedR1CSSNARK Unit F))
    (df : DecodedSpartanFull F sX sY k)
    (hDec : spartanDecodeFull modLimbs ofCanonical fallbackZero fallbackOne sX sY k v = some df) :
    df.z1 = v.1.2.2.ipaProof.z1 ∧ df.z2 = v.1.2.2.ipaProof.z2 ∧
    df.wU = v.1.2.2.wU ∧ df.eU = v.1.2.2.eU := by
  rcases v with ⟨⟨u, x, prf⟩, slots, ans⟩
  unfold spartanDecodeFull at hDec
  dsimp only at hDec ⊢
  cases h1 : parseSqueezeArraySlot modLimbs ofCanonical fallbackZero ans sX slots with
  | none => rw [h1] at hDec; cases hDec
  | some p1 =>
    rw [h1] at hDec; dsimp only [Bind.bind, Option.bind] at hDec
    cases h2 : parseSqueezeSeqSlot modLimbs ofCanonical fallbackZero false ans sX p1.2.2 with
    | none => rw [h2] at hDec; cases hDec
    | some p2 =>
      rw [h2] at hDec; dsimp only [Bind.bind, Option.bind] at hDec
      cases h3 : parseSqueezeSlot modLimbs ofCanonical fallbackZero false ans p2.2.2 with
      | none => rw [h3] at hDec; cases hDec
      | some p3 =>
        rw [h3] at hDec; dsimp only [Bind.bind, Option.bind] at hDec
        cases h4 : parseSqueezeSeqSlot modLimbs ofCanonical fallbackZero false ans sY p3.2.2 with
        | none => rw [h4] at hDec; cases hDec
        | some p4 =>
          rw [h4] at hDec; dsimp only [Bind.bind, Option.bind] at hDec
          cases h5 : parseSqueezeSlot modLimbs ofCanonical fallbackZero false ans p4.2.2 with
          | none => rw [h5] at hDec; cases hDec
          | some p5 =>
            rw [h5] at hDec; dsimp only [Bind.bind, Option.bind] at hDec
            cases h6 : parseSqueezeSeqSlot modLimbs ofCanonical fallbackZero false ans k p5.2.2 with
            | none => rw [h6] at hDec; cases hDec
            | some p6 =>
              rw [h6] at hDec; dsimp only [Bind.bind, Option.bind] at hDec
              cases h7 : parseSqueezeSlot modLimbs ofCanonical fallbackZero false ans p6.2.2 with
              | none => rw [h7] at hDec; cases hDec
              | some p7 =>
                rw [h7] at hDec; dsimp only [Bind.bind, Option.bind] at hDec
                cases h8 : parseSqueezeSlot modLimbs ofCanonical fallbackOne true ans p7.2.2 with
                | none => rw [h8] at hDec; cases hDec
                | some p8 =>
                  rw [h8] at hDec; dsimp only [Bind.bind, Option.bind] at hDec
                  cases h9 : parseSqueezeSeqSlot modLimbs ofCanonical fallbackOne true ans k p8.2.2 with
                  | none => rw [h9] at hDec; cases hDec
                  | some p9 =>
                    rw [h9] at hDec; dsimp only [Bind.bind, Option.bind] at hDec
                    cases h10 : parseSqueezeSlot modLimbs ofCanonical fallbackZero false ans p9.2.2 with
                    | none => rw [h10] at hDec; cases hDec
                    | some p10 =>
                      rw [h10] at hDec; dsimp only [Bind.bind, Option.bind] at hDec
                      split_ifs at hDec
                      simp only [Option.some.injEq] at hDec
                      subst hDec; exact ⟨rfl, rfl, rfl, rfl⟩

lemma mem_support_attemptRun_some {α : Type} (trial : ProbComp (Option α × Nat)) :
    ∀ (B : Nat) (a : α) (n : Nat),
      (some a, n) ∈ support (attemptRun trial B) → ∃ n', (some a, n') ∈ support trial
  | 0, _, _, h => by simp [attemptRun] at h
  | B + 1, a, n, h => by
      simp only [attemptRun, mem_support_bind_iff] at h
      rcases h with ⟨⟨opt, c1⟩, h1, h2⟩
      cases opt with
      | some a' =>
          simp only [mem_support_pure_iff, Prod.mk.injEq, Option.some.injEq] at h2
          rcases h2 with ⟨rfl, _⟩
          exact ⟨c1, h1⟩
      | none =>
          simp only [mem_support_bind_iff] at h2
          rcases h2 with ⟨⟨opt2, c2⟩, h2', h3⟩
          simp only [mem_support_pure_iff, Prod.mk.injEq] at h3
          rcases h3 with ⟨rfl, _⟩
          exact mem_support_attemptRun_some trial B a c2 h2'

lemma mem_support_evalPureRew_stage4RerunAt_some {Full Proj α : Type}
    (progDet : OracleComp Sha256ROSpec (Option (Full × Proj × List ByteArray)))
    (N_max : Nat) (pref : List Digest32) (ok : Stage4View Proj → Bool)
    (cont : Stage4View Proj → OracleComp (unifSpec + InternalSeededRerunSpec Digest32 Proj) (Option α))
    (a : α) (n : Nat)
    (hMem : (some a, n) ∈ support (evalPureRew progDet N_max (stage4RerunAt pref ok cont))) :
    ∃ (tail : List Digest32) (v' : Stage4View Proj) (n' : Nat),
      runView progDet (pref ++ tail) = some v' ∧ ok v' = true ∧
      (some a, n') ∈ support (evalPureRew progDet N_max (cont v')) := by
  have hUnfold : evalPureRew progDet N_max (stage4RerunAt pref ok cont) =
      (do
        let tail ← sampleList (Ans := Digest32) N_max
        match runView progDet (pref ++ tail) with
        | none => pure (none, 1)
        | some v' =>
            if ok v' = true then
              (fun q : Option α × Nat => (q.1, q.2 + 1)) <$> evalPureRew progDet N_max (cont v')
            else pure (none, 1)) := by
    dsimp only [evalPureRew, stage4RerunAt]
    have hLift : (liftM ((InternalSeededRerunSpec Digest32 Proj).query pref) :
        OracleComp (unifSpec + InternalSeededRerunSpec Digest32 Proj) _) =
        liftM (OracleSpec.query (spec := unifSpec + InternalSeededRerunSpec Digest32 Proj) (Sum.inr pref)) := rfl
    rw [hLift, simulateQ_add_query_bind_inr, StateT.run_bind]
    have hs : (rewRunHandlerPure progDet N_max pref).run 0 =
        (do let tail ← sampleList (Ans := Digest32) N_max
            let (mapped, ans) := evalDetPure (fun _ d => d) default progDet (pref ++ tail)
            pure ((mapped.map fun (_, proj, slots) => (proj, slots), ans), 1)) := by
      simp [rewRunHandlerPure, StateT.run_lift]
    rw [hs]
    simp only [bind_assoc, pure_bind]
    congr 1; funext tail
    dsimp only [runView]
    cases (evalDetPure (fun _ d => d) default progDet (pref ++ tail)).1 with
    | none => simp
    | some triple =>
        rcases triple with ⟨full, proj, slots⟩
        simp only [Option.map_some]
        split_ifs
        · exact simulateQ_evalPureRew_shift progDet N_max _ 1
        · simp
  rw [hUnfold, mem_support_bind_iff] at hMem
  rcases hMem with ⟨tail, _, h2⟩
  cases hRun : runView progDet (pref ++ tail) with
  | none => rw [hRun] at h2; simp at h2
  | some v' =>
      rw [hRun] at h2
      dsimp only at h2
      split_ifs at h2 with hOk
      · rw [map_eq_bind_pure_comp, mem_support_bind_iff] at h2
        rcases h2 with ⟨⟨opt', n'⟩, hsup, heq⟩
        simp only [Function.comp_apply, mem_support_pure_iff, Prod.mk.injEq] at heq
        rcases heq with ⟨rfl, _⟩
        exact ⟨tail, v', n', hRun, hOk, hsup⟩
      · simp at h2

lemma mem_support_evalPureRew_firstSuccess_rerun_some {Full Proj α : Type}
    (progDet : OracleComp Sha256ROSpec (Option (Full × Proj × List ByteArray)))
    (N_max B : Nat) (pref : List Digest32) (ok : Stage4View Proj → Bool)
    (cont : Stage4View Proj → OracleComp (unifSpec + InternalSeededRerunSpec Digest32 Proj) (Option α))
    (a : α) (n : Nat)
    (hMem : (some a, n) ∈ support (evalPureRew progDet N_max (firstSuccessRun (stage4RerunAt pref ok cont) B))) :
    ∃ (tail : List Digest32) (v' : Stage4View Proj) (n' : Nat),
      runView progDet (pref ++ tail) = some v' ∧ ok v' = true ∧
      (some a, n') ∈ support (evalPureRew progDet N_max (cont v')) := by
  rw [evalPureRew_firstSuccess] at hMem
  obtain ⟨n1, h1⟩ := mem_support_attemptRun_some _ B a n hMem
  exact mem_support_evalPureRew_stage4RerunAt_some progDet N_max pref ok cont a n1 h1

/-- Any rerun tape `v.2.2.take b ++ tail` agrees with `ω` on all indices `< b` when `b < v.2.2.length`. -/
lemma spartan_trace_take_agree
    {F Comm Jac CK StdInst RelInst G : Type}
    [FieldModel F] [TranscriptField F] [AddCommGroup G]
    [C : LawfulCommitmentCurve F Comm Jac CK StdInst RelInst G]
    {trOps : ROTranscriptOps F Comm}
    {hOps : LawfulROTranscriptOps F Comm C.ipaOps.affineIsOnCurve trOps}
    {shape : R1CSShape F} {ck : CK}
    {detProver : OracleComp Sha256ROSpec (ROTranscript × RelInst × RelaxedR1CSSNARK Comm F)}
    {ω : List Digest32} {v : Stage4View (F × Array F × RelaxedR1CSSNARK Unit F)}
    (td : SpartanTraceData (C := C) hOps shape ck detProver ω v)
    {b : Nat} (hb : b ≤ v.2.2.length) (tail : List Digest32) :
    ∀ s < b, ω.getD s default = (v.2.2.take b ++ tail).getD s default := by
  intro s hs
  have hInv := (detEval_state_inv ω (spartanProgDet (C := C) trOps shape ck detProver)
    ∅ (fun _ => none) #[] (detStateInv_empty ω)).1
  have hLenV : v.2.2.length = (detEval (fun _ d => d) default ω
      (spartanProgDet (C := C) trOps shape ck detProver) ∅ (fun _ => none) #[]).2.2.2.size := by
    rw [td.hViewAns, Array.length_toList]
  have hsLen : s < (detEval (fun _ d => d) default ω
      (spartanProgDet (C := C) trOps shape ck detProver) ∅ (fun _ => none) #[]).2.2.2.size := by omega
  have hRe := hInv.realized_eq s hsLen
  rw [← hRe, List.getD_eq_getElem?_getD, List.getElem?_append_left (by simp; omega),
    List.getElem?_take_of_lt hs, td.hViewAns, List.getElem?_eq_getElem (by simpa using hsLen)]
  rfl

/-- Agreement of `detEval` births on `ω1, ω2` agreeing on `< s` yields equality of ratchet query `idx`
whenever both traces assign ratchet `idx` to slot `s`. -/
lemma spartan_trace_ratchet_eq_of_slot_agree
    {F Comm Jac CK StdInst RelInst G : Type}
    [FieldModel F] [TranscriptField F] [AddCommGroup G]
    [C : LawfulCommitmentCurve F Comm Jac CK StdInst RelInst G]
    {trOps : ROTranscriptOps F Comm}
    {hOps : LawfulROTranscriptOps F Comm C.ipaOps.affineIsOnCurve trOps}
    {shape : R1CSShape F} {ck : CK}
    {detProver : OracleComp Sha256ROSpec (ROTranscript × RelInst × RelaxedR1CSSNARK Comm F)}
    {ω1 ω2 : List Digest32} {v1 v2 : Stage4View (F × Array F × RelaxedR1CSSNARK Unit F)}
    (td1 : SpartanTraceData (C := C) hOps shape ck detProver ω1 v1)
    (td2 : SpartanTraceData (C := C) hOps shape ck detProver ω2 v2)
    (idx : Fin (spartanNumRatchets shape)) {s : Nat}
    (hAgree : ∀ i < s, ω1.getD i default = ω2.getD i default)
    (hs1 : td1.df.toStage4.slotsThroughC.getD idx.val 0 = s)
    (hs2 : td2.df.toStage4.slotsThroughC.getD idx.val 0 = s) :
    td1.ratchetQs.getD idx.val ByteArray.empty = td2.ratchetQs.getD idx.val ByteArray.empty := by
  have hb1 := (td1.hRatchetBirth idx).1
  have hb2 := (td2.hRatchetBirth idx).1
  rw [hs1] at hb1
  rw [hs2] at hb2
  exact detEval_birth_unique_agree (fun _ d => d) default ω1 ω2 s hAgree
    (spartanProgDet (C := C) trOps shape ck detProver) ∅ (fun _ => none) #[]
    (Nat.zero_le _) (fun _ _ h => by cases h) _ _ hb1 hb2

/-- Extracting `U1 = U2` when two traces share `rootSlot` and agree on `< rootSlot`. -/
lemma spartan_trace_U_eq_of_root_agree
    {F Comm Jac CK StdInst RelInst G : Type}
    [FieldModel F] [TranscriptField F] [AddCommGroup G]
    [C : LawfulCommitmentCurve F Comm Jac CK StdInst RelInst G]
    {trOps : ROTranscriptOps F Comm}
    {hOps : LawfulROTranscriptOps F Comm C.ipaOps.affineIsOnCurve trOps}
    {shape : R1CSShape F} {ck : CK}
    {detProver : OracleComp Sha256ROSpec (ROTranscript × RelInst × RelaxedR1CSSNARK Comm F)}
    {ω1 ω2 : List Digest32} {v1 v2 : Stage4View (F × Array F × RelaxedR1CSSNARK Unit F)}
    (td1 : SpartanTraceData (C := C) hOps shape ck detProver ω1 v1)
    (td2 : SpartanTraceData (C := C) hOps shape ck detProver ω2 v2)
    (hRootEq : td1.df.rootSlot = td2.df.rootSlot)
    (hAgree : ∀ i < td1.df.rootSlot, ω1.getD i default = ω2.getD i default) :
    td1.U = td2.U := by
  have hqEq := spartan_trace_ratchet_eq_of_slot_agree td1 td2
    ⟨0, by dsimp only [spartanNumRatchets]; omega⟩ hAgree
    (decodedSpartan_slotsThroughC_getD_key td1.df).1
    ((decodedSpartan_slotsThroughC_getD_key td2.df).1.trans hRootEq.symm)
  obtain ⟨pre1, hq1⟩ := td1.hQRoot
  obtain ⟨pre2, hq2⟩ := td2.hQRoot
  rw [hq1, hq2] at hqEq
  exact spartan_qRoot_inj hOps shape pre1 pre2 td1.U td2.U td1.hXsz td2.hXsz
    td1.hCommW_on td2.hCommW_on td1.hCommE_on td2.hCommE_on hqEq

/-- Helper: `td.hIpaAcc` yields the group equation required by `stage4SolveBase_sound`. -/
lemma spartan_trace_ipa_group_eq
    {F Comm Jac CK StdInst RelInst G : Type}
    [FieldModel F] [TranscriptField F] [AddCommGroup G]
    [C : LawfulCommitmentCurve F Comm Jac CK StdInst RelInst G]
    {trOps : ROTranscriptOps F Comm}
    {hOps : LawfulROTranscriptOps F Comm C.ipaOps.affineIsOnCurve trOps}
    {shape : R1CSShape F} {ck : CK} (hKey : LawfulCommitmentKey (C := C) ck)
    {detProver : OracleComp Sha256ROSpec (ROTranscript × RelInst × RelaxedR1CSSNARK Comm F)}
    {ω : List Digest32} {v : Stage4View (F × Array F × RelaxedR1CSSNARK Unit F)}
    (td : SpartanTraceData (C := C) hOps shape ck detProver ω v) :
    letI : Module F G := FieldModel.moduleOfOrderDvd hKey.order_dvd
    let k := shape.numRoundsK
    let hlen : 2 ^ k ≤ (C.ckGens ck).size := by rw [← (shape_ipaKeySize_eq_pow2 shape).1]; exact td.hKeyLen
    let cComb := SpartanCore.combineCommitments C.ipaOps (C.rnifsOps.instCommW td.U) (C.rnifsOps.instCommE td.U) td.df.alpha
    let L : Fin k → Comm := fun j => td.prf.ipaProof.L.getD j.val C.ipaOps.affineInf
    let R : Fin k → Comm := fun j => td.prf.ipaProof.R.getD j.val C.ipaOps.affineInf
    let usArr := Array.ofFn td.df.us
    let rawA := foldGenScalars td.df.z1 usArr (batchInvert usArr)
    td.df.c • C.toG cComb +
      td.df.c • (∑ j : Fin k, ((td.df.us j * td.df.us j) • C.toG (L j) +
        ((td.df.us j)⁻¹ * (td.df.us j)⁻¹) • C.toG (R j))) + C.toG td.prf.ipaProof.rSchnorr =
    (∑ i : Fin (2 ^ k), (rawA.getD i.val 0) • C.toG ((C.ckGens ck)[i.val]'(lt_of_lt_of_le i.isLt hlen))) +
      td.df.z2 • C.toG (C.ckH ck) +
      ((MLE.innerProd rawA (EqPoly.evals td.df.rU) - td.df.c * (td.df.wU + td.df.alpha * td.df.eU)) * td.df.w) • C.toG td.uIpa := by
  let : Module F G := FieldModel.moduleOfOrderDvd hKey.order_dvd
  intro k hlen cComb L R usArr rawA
  have hComb := CommitmentModel.combineCommitments_spec (C := C) (C.rnifsOps.instCommW td.U)
    (C.rnifsOps.instCommE td.U) td.df.alpha td.hCommW_on td.hCommE_on
  have hArrL : Array.ofFn L = td.prf.ipaProof.L := by
    apply Array.ext
    · rw [Array.size_ofFn, td.hLsz]
    · intro i hi1 hi2
      simp only [L, Array.getElem_ofFn, ArrayLemmas.array_getD_eq_getElem _ _ _ hi2]
  have hArrR : Array.ofFn R = td.prf.ipaProof.R := by
    apply Array.ext
    · rw [Array.size_ofFn, td.hRsz]
    · intro i hi1 hi2
      simp only [R, Array.getElem_ofFn, ArrayLemmas.array_getD_eq_getElem _ _ _ hi2]
  have hL_on : ∀ m : Fin k, C.ipaOps.affineIsOnCurve (L m) = true := fun m => by
    have hall := Array.all_eq_true.mp td.hL_on
    have hm : m.val < td.prf.ipaProof.L.size := td.hLsz.symm ▸ m.isLt
    dsimp only [L]; rw [ArrayLemmas.array_getD_eq_getElem _ _ _ hm]
    exact hall m.val hm
  have hR_on : ∀ m : Fin k, C.ipaOps.affineIsOnCurve (R m) = true := fun m => by
    have hall := Array.all_eq_true.mp td.hR_on
    have hm : m.val < td.prf.ipaProof.R.size := td.hRsz.symm ▸ m.isLt
    dsimp only [R]; rw [ArrayLemmas.array_getD_eq_getElem _ _ _ hm]
    exact hall m.val hm
  obtain ⟨hz1, hz2, hwU, heU⟩ := spartanDecodeFull_fields hOps.modLimbs hOps.ofCanonical
    hOps.fallbackZero hOps.fallbackOne _ _ _ _ td.df td.hDecodeFull
  rw [td.hViewProj] at hz1 hz2 hwU heU
  dsimp only [spartanEraseSNARK] at hz1 hz2 hwU heU
  have hAcc : ipaAcceptsAtChallenges C.ipaOps td.uIpa (C.ckH ck) cComb (C.commitChecked ck)
      td.df.rU (td.df.wU + td.df.alpha * td.df.eU) (Array.ofFn L) (Array.ofFn R)
      td.df.w (Array.ofFn td.df.us) td.prf.ipaProof.rSchnorr td.df.c td.df.z1 td.df.z2 = true := by
    rw [hArrL, hArrR, hz1, hz2, hwU, heU]; exact td.hIpaAcc
  exact (ipaAcceptsAtChallenges_group_eq (C := C) hKey _ rfl td.uIpa cComb td.df.rU
    (td.df.wU + td.df.alpha * td.df.eU) td.hK1 td.hK62 td.hRUSz hlen L R td.prf.ipaProof.rSchnorr
    td.df.w td.df.c td.df.z1 td.df.z2 td.df.us td.hU_on hComb.1 td.hH_on hL_on hR_on td.hrS_on
    td.hus_nz hAcc).symm

/-- Base soundness for `stage4SolveBase` on a Spartan trace. -/
lemma spartan_stage4SolveBase_sound
    {F Comm Jac CK StdInst RelInst G : Type}
    [FieldModel F] [TranscriptField F] [AddCommGroup G]
    [C : LawfulCommitmentCurve F Comm Jac CK StdInst RelInst G]
    {trOps : ROTranscriptOps F Comm}
    {hOps : LawfulROTranscriptOps F Comm C.ipaOps.affineIsOnCurve trOps}
    {shape : R1CSShape F} {ck : CK} (hKey : LawfulCommitmentKey (C := C) ck)
    {detProver : OracleComp Sha256ROSpec (ROTranscript × RelInst × RelaxedR1CSSNARK Comm F)}
    {ω : List Digest32} {v : Stage4View (F × Array F × RelaxedR1CSSNARK Unit F)}
    (td : SpartanTraceData (C := C) hOps shape ck detProver ω v)
    {o : Stage4LinOut F shape.numRoundsK}
    (hBase : stage4SolveBase
      (spartanDecodeStage4 hOps.modLimbs hOps.ofCanonical hOps.fallbackZero hOps.fallbackOne shape) v = some o) :
    letI : Module F G := FieldModel.moduleOfOrderDvd hKey.order_dvd
    let hlen : 2 ^ shape.numRoundsK ≤ (C.ckGens ck).size := by rw [← (shape_ipaKeySize_eq_pow2 shape).1]; exact td.hKeyLen
    let cComb := SpartanCore.combineCommitments C.ipaOps (C.rnifsOps.instCommW td.U) (C.rnifsOps.instCommE td.U) td.df.alpha
    let L : Fin shape.numRoundsK → G := fun j => C.toG (td.prf.ipaProof.L.getD j.val C.ipaOps.affineInf)
    let R : Fin shape.numRoundsK → G := fun j => C.toG (td.prf.ipaProof.R.getD j.val C.ipaOps.affineInf)
    ValidStage4LinOut ck td.uIpa hlen (C.toG cComb) (C.toG td.prf.ipaProof.rSchnorr) L R o := by
  let : Module F G := FieldModel.moduleOfOrderDvd hKey.order_dvd
  intro hlen cComb L R
  dsimp only [stage4SolveBase, spartanDecodeStage4] at hBase
  rw [td.hDecodeFull, Option.map_some] at hBase
  dsimp only [Bind.bind, Option.bind] at hBase
  split_ifs at hBase with hBad
  simp only [Bool.or_eq_true, beq_iff_eq, bne_iff_ne, Bool.not_eq_true', not_or] at hBad
  have hc0 : td.df.c ≠ 0 := hBad.1.1
  simp only [Option.some.injEq] at hBase
  subst hBase
  exact stage4SolveBase_sound ck td.uIpa hlen (C.toG cComb) (C.toG td.prf.ipaProof.rSchnorr) L R
    td.df.toStage4 hc0 td.hRUSz (spartan_trace_ipa_group_eq hKey td)

/-- `stage4SolveC` soundness: extracts `ValidStage4LinOut` for `(cComb, rS, L, R)` with `o.cInv = 0`. -/
lemma spartan_stage4SolveC_sound
    {F Comm Jac CK StdInst RelInst G : Type}
    [FieldModel F] [TranscriptField F] [AddCommGroup G]
    [C : LawfulCommitmentCurve F Comm Jac CK StdInst RelInst G]
    {trOps : ROTranscriptOps F Comm}
    {hOps : LawfulROTranscriptOps F Comm C.ipaOps.affineIsOnCurve trOps}
    {shape : R1CSShape F} {ck : CK} (hKey : LawfulCommitmentKey (C := C) ck)
    {detProver : OracleComp Sha256ROSpec (ROTranscript × RelInst × RelaxedR1CSSNARK Comm F)}
    {N_max B : Nat} {ω : List Digest32} {v0 : Stage4View (F × Array F × RelaxedR1CSSNARK Unit F)}
    (td0 : SpartanTraceData (C := C) hOps shape ck detProver ω v0)
    {o : Stage4LinOut F shape.numRoundsK} {n : Nat}
    (hMem : (some o, n) ∈ support (evalPureRew (spartanProgDet (C := C) trOps shape ck detProver) N_max
      (stage4SolveC (spartanDecodeStage4 hOps.modLimbs hOps.ofCanonical hOps.fallbackZero hOps.fallbackOne shape) B v0))) :
    letI : Module F G := FieldModel.moduleOfOrderDvd hKey.order_dvd
    let hlen : 2 ^ shape.numRoundsK ≤ (C.ckGens ck).size := by rw [← (shape_ipaKeySize_eq_pow2 shape).1]; exact td0.hKeyLen
    let cComb := SpartanCore.combineCommitments C.ipaOps (C.rnifsOps.instCommW td0.U) (C.rnifsOps.instCommE td0.U) td0.df.alpha
    let L : Fin shape.numRoundsK → G := fun j => C.toG (td0.prf.ipaProof.L.getD j.val C.ipaOps.affineInf)
    let R : Fin shape.numRoundsK → G := fun j => C.toG (td0.prf.ipaProof.R.getD j.val C.ipaOps.affineInf)
    ValidStage4LinOut ck td0.uIpa hlen (C.toG cComb) (C.toG td0.prf.ipaProof.rSchnorr) L R o ∧
      o.cInv = 0 := by
  let : Module F G := FieldModel.moduleOfOrderDvd hKey.order_dvd
  intro hlen cComb L R
  dsimp only [stage4SolveC] at hMem
  have hDec0 : spartanDecodeStage4 hOps.modLimbs hOps.ofCanonical hOps.fallbackZero hOps.fallbackOne shape v0 =
      some td0.df.toStage4 := by simp [spartanDecodeStage4, td0.hDecodeFull]
  rw [hDec0] at hMem; dsimp only at hMem
  split_ifs at hMem with hBad
  · simp [evalPureRew_pure] at hMem
  · simp only [Bool.not_eq_true', Bool.and_eq_false_iff, decide_eq_false_iff_not, not_or, not_not,
      Bool.not_eq_false] at hBad
    rcases hBad with ⟨hbLt, hInc0⟩
    cases hB0 : stage4SolveBase (spartanDecodeStage4 hOps.modLimbs hOps.ofCanonical hOps.fallbackZero hOps.fallbackOne shape) v0 with
    | none => rw [hB0] at hMem; simp [evalPureRew_pure] at hMem
    | some o0 =>
        rw [hB0] at hMem
        obtain ⟨opt1, c1, c2, hSup1, hSup2, _⟩ := (mem_support_evalPureRew_bind _ _ _ _ _ _).mp hMem
        cases opt1 with
        | none => simp [evalPureRew_pure] at hSup2
        | some o1 =>
            dsimp only at hSup2
            split_ifs at hSup2 with hEqC
            · simp [evalPureRew_pure] at hSup2
            · simp only [evalPureRew_pure, mem_support_pure_iff, Prod.mk.injEq, Option.some.injEq] at hSup2
              rcases hSup2 with ⟨rfl, _⟩
              have hneC : o0.cInv ≠ o1.cInv := by simpa [beq_iff_eq] using hEqC
              obtain ⟨tail, v1, n1, hRun1, hOk1, hBase1'⟩ :=
                mem_support_evalPureRew_firstSuccess_rerun_some _ N_max B _ _ _ o1 c1 hSup1
              simp only [evalPureRew_pure, mem_support_pure_iff, Prod.mk.injEq] at hBase1'
              have hBase1 : stage4SolveBase (spartanDecodeStage4 hOps.modLimbs hOps.ofCanonical
                  hOps.fallbackZero hOps.fallbackOne shape) v1 = some o1 := hBase1'.1.symm
              have td1 := Classical.choice (spartan_trace_spec hOps shape ck detProver
                (v0.2.2.take td0.df.cSlot ++ tail) v1 hRun1)
              have hUipaEq : td1.uIpa = td0.uIpa := Option.some.inj (td1.hDeriveU.symm.trans td0.hDeriveU)
              dsimp only [stage4OkC, spartanDecodeStage4] at hOk1
              rw [td1.hDecodeFull, Option.map_some] at hOk1
              simp only [Bool.and_eq_true, beq_iff_eq] at hOk1
              rcases hOk1 with ⟨⟨hcSlotEq, _⟩, hChEq⟩
              -- All slots in `chainThroughC` match and are `≤ td0.df.cSlot`
              have hAg := spartan_trace_take_agree td0 (Nat.le_of_lt hbLt) tail
              obtain ⟨hIncCh0, hLenCh0, hGetCh0⟩ := decodedSpartan_chainThroughC_getD td0.df
              obtain ⟨_, _, hGetCh1⟩ := decodedSpartan_chainThroughC_getD td1.df
              have hIncCh0' := hIncCh0 hInc0
              let off := shape.numRoundsX + shape.numRoundsY + shape.numRoundsK + 4
              have hSlotMatch : ∀ m (hm : m < shape.numRoundsK + 2),
                  td1.df.toStage4.slotsThroughC.getD (off + m) 0 = td0.df.toStage4.slotsThroughC.getD (off + m) 0 ∧
                  td0.df.toStage4.slotsThroughC.getD (off + m) 0 ≤ td0.df.cSlot := fun m hm => by
                rw [hGetCh0 m hm, hGetCh1 m hm]
                have hlast : td0.df.toStage4.chainThroughC.getLast (by simp [DecodedStage4.chainThroughC]) = td0.df.cSlot := by
                  have h1 : td0.df.toStage4.chainThroughC.getLastD 0 = td0.df.cSlot :=
                    DecodedStage4.chainThroughC_getLastD td0.df.toStage4
                  rw [list_getLastD_eq_getElem _ 0 (by simp [DecodedStage4.chainThroughC])] at h1
                  exact (List.getLast_eq_getElem _).trans h1
                refine ⟨by simp [hChEq], hlast ▸ listStrictlyInc_le_last _ hIncCh0' _ m (by omega)⟩
              -- 1. `cComb1 = cComb0` (from `wSlot` agreement, `m = 0`)
              have hCombEq : SpartanCore.combineCommitments C.ipaOps (C.rnifsOps.instCommW td1.U)
                  (C.rnifsOps.instCommE td1.U) td1.df.alpha = cComb := by
                obtain ⟨hsw, hlew⟩ := hSlotMatch 0 (by omega)
                have hqW := spartan_trace_ratchet_eq_of_slot_agree td1 td0
                  ⟨off, by dsimp only [spartanNumRatchets, off]; omega⟩
                  (fun i hi => (hAg i (lt_of_lt_of_le hi hlew)).symm) hsw rfl
                obtain ⟨p1, hp1⟩ := td1.hQW; obtain ⟨p0, hp0⟩ := td0.hQW
                rw [hp1, hp0] at hqW
                have hc1 := (CommitmentModel.combineCommitments_spec (C := C) (C.rnifsOps.instCommW td1.U)
                  (C.rnifsOps.instCommE td1.U) td1.df.alpha td1.hCommW_on td1.hCommE_on).1
                have hc0 := (CommitmentModel.combineCommitments_spec (C := C) (C.rnifsOps.instCommW td0.U)
                  (C.rnifsOps.instCommE td0.U) td0.df.alpha td0.hCommW_on td0.hCommE_on).1
                exact (spartan_qW_inj hOps p1 p0 _ _ _ _ _ _ _ _ (td1.hRUSz.trans td0.hRUSz.symm) hc1 hc0 hqW).1
              -- 2. `L1 j = L0 j ∧ R1 j = R0 j` for all `j : Fin k` (`m = j + 1`)
              have hLREq : ∀ j : Fin shape.numRoundsK,
                  td1.prf.ipaProof.L.getD j.val C.ipaOps.affineInf = td0.prf.ipaProof.L.getD j.val C.ipaOps.affineInf ∧
                  td1.prf.ipaProof.R.getD j.val C.ipaOps.affineInf = td0.prf.ipaProof.R.getD j.val C.ipaOps.affineInf := fun j => by
                obtain ⟨hsu, hleu⟩ := hSlotMatch (j.val + 1) (by have := j.isLt; omega)
                have hadd : off + (j.val + 1) = shape.numRoundsX + shape.numRoundsY + shape.numRoundsK + 5 + j.val := by
                  dsimp only [off]; omega
                rw [hadd] at hsu hleu
                have hqU := spartan_trace_ratchet_eq_of_slot_agree td1 td0
                  ⟨shape.numRoundsX + shape.numRoundsY + shape.numRoundsK + 5 + j.val,
                    by dsimp only [spartanNumRatchets]; have := j.isLt; omega⟩
                  (fun i hi => (hAg i (lt_of_lt_of_le hi hleu)).symm) hsu rfl
                obtain ⟨p1, hp1⟩ := td1.hQU j; obtain ⟨p0, hp0⟩ := td0.hQU j
                rw [hp1, hp0] at hqU
                have honL1 : C.ipaOps.affineIsOnCurve (td1.prf.ipaProof.L.getD j.val C.ipaOps.affineInf) = true := by
                  have hm : j.val < td1.prf.ipaProof.L.size := td1.hLsz.symm ▸ j.isLt
                  simpa [ArrayLemmas.array_getD_eq_getElem _ _ _ hm] using Array.all_eq_true.mp td1.hL_on j.val hm
                have honL0 : C.ipaOps.affineIsOnCurve (td0.prf.ipaProof.L.getD j.val C.ipaOps.affineInf) = true := by
                  have hm : j.val < td0.prf.ipaProof.L.size := td0.hLsz.symm ▸ j.isLt
                  simpa [ArrayLemmas.array_getD_eq_getElem _ _ _ hm] using Array.all_eq_true.mp td0.hL_on j.val hm
                have honR1 : C.ipaOps.affineIsOnCurve (td1.prf.ipaProof.R.getD j.val C.ipaOps.affineInf) = true := by
                  have hm : j.val < td1.prf.ipaProof.R.size := td1.hRsz.symm ▸ j.isLt
                  simpa [ArrayLemmas.array_getD_eq_getElem _ _ _ hm] using Array.all_eq_true.mp td1.hR_on j.val hm
                have honR0 : C.ipaOps.affineIsOnCurve (td0.prf.ipaProof.R.getD j.val C.ipaOps.affineInf) = true := by
                  have hm : j.val < td0.prf.ipaProof.R.size := td0.hRsz.symm ▸ j.isLt
                  simpa [ArrayLemmas.array_getD_eq_getElem _ _ _ hm] using Array.all_eq_true.mp td0.hR_on j.val hm
                exact spartan_qU_inj hOps p1 p0 _ _ _ _ honL1 honL0 honR1 honR0 hqU
              -- 3. `rS1 = rS0` (from `cSlot` agreement)
              have hrSEq : td1.prf.ipaProof.rSchnorr = td0.prf.ipaProof.rSchnorr := by
                have hqC := spartan_trace_ratchet_eq_of_slot_agree td1 td0
                  ⟨shape.numRoundsX + shape.numRoundsY + 2 * shape.numRoundsK + 5,
                    by dsimp only [spartanNumRatchets]; omega⟩
                  (fun i hi => (hAg i hi).symm)
                  ((decodedSpartan_slotsThroughC_getD_key td1.df).2.2.2.2.trans hcSlotEq)
                  (decodedSpartan_slotsThroughC_getD_key td0.df).2.2.2.2
                obtain ⟨p1, hp1⟩ := td1.hQC; obtain ⟨p0, hp0⟩ := td0.hQC
                rw [hp1, hp0] at hqC
                exact spartan_qC_inj hOps p1 p0 _ _ td1.hrS_on td0.hrS_on hqC
              have hV0 := spartan_stage4SolveBase_sound hKey td0 hB0
              have hV1 := spartan_stage4SolveBase_sound hKey td1 hBase1
              have hV1' : ValidStage4LinOut ck td0.uIpa hlen (C.toG cComb)
                  (C.toG td0.prf.ipaProof.rSchnorr) L R o1 := by
                have hLeq : (fun j : Fin shape.numRoundsK => C.toG (td1.prf.ipaProof.L.getD j.val C.ipaOps.affineInf)) = L :=
                  funext fun j => congrArg C.toG (hLREq j).1
                have hReq : (fun j : Fin shape.numRoundsK => C.toG (td1.prf.ipaProof.R.getD j.val C.ipaOps.affineInf)) = R :=
                  funext fun j => congrArg C.toG (hLREq j).2
                simpa only [hUipaEq, hCombEq, hrSEq, hLeq, hReq] using hV1
              exact stage4SolveC_comb_sound ck td0.uIpa hlen (C.toG cComb)
                (C.toG td0.prf.ipaProof.rSchnorr) L R o0 o1 hV0 hV1' hneC

/-- `stage4SolveU` soundness by induction on `rem ≤ k`: eliminates `rS` (`cInv = 0`) and all
`(L r, R r)` for `r ≥ k - rem`. -/
lemma spartan_stage4SolveU_sound
    {F Comm Jac CK StdInst RelInst G : Type}
    [FieldModel F] [TranscriptField F] [AddCommGroup G]
    [C : LawfulCommitmentCurve F Comm Jac CK StdInst RelInst G]
    {trOps : ROTranscriptOps F Comm}
    {hOps : LawfulROTranscriptOps F Comm C.ipaOps.affineIsOnCurve trOps}
    {shape : R1CSShape F} {ck : CK} (hKey : LawfulCommitmentKey (C := C) ck)
    {detProver : OracleComp Sha256ROSpec (ROTranscript × RelInst × RelaxedR1CSSNARK Comm F)}
    {N_max B : Nat} :
    ∀ (rem : Nat) (_hrem : rem ≤ shape.numRoundsK)
      (ω : List Digest32) (v0 : Stage4View (F × Array F × RelaxedR1CSSNARK Unit F))
      (td0 : SpartanTraceData (C := C) hOps shape ck detProver ω v0)
      (o : Stage4LinOut F shape.numRoundsK) (n : Nat),
      (some o, n) ∈ support (evalPureRew (spartanProgDet (C := C) trOps shape ck detProver) N_max
        (stage4SolveU (spartanDecodeStage4 hOps.modLimbs hOps.ofCanonical hOps.fallbackZero hOps.fallbackOne shape) B rem v0)) →
      letI : Module F G := FieldModel.moduleOfOrderDvd hKey.order_dvd
      let hlen : 2 ^ shape.numRoundsK ≤ (C.ckGens ck).size := by rw [← (shape_ipaKeySize_eq_pow2 shape).1]; exact td0.hKeyLen
      let cComb := SpartanCore.combineCommitments C.ipaOps (C.rnifsOps.instCommW td0.U) (C.rnifsOps.instCommE td0.U) td0.df.alpha
      let L : Fin shape.numRoundsK → G := fun j => C.toG (td0.prf.ipaProof.L.getD j.val C.ipaOps.affineInf)
      let R : Fin shape.numRoundsK → G := fun j => C.toG (td0.prf.ipaProof.R.getD j.val C.ipaOps.affineInf)
      ValidStage4LinOut ck td0.uIpa hlen (C.toG cComb) (C.toG td0.prf.ipaProof.rSchnorr) L R o ∧
        o.cInv = 0 ∧
        (∀ r : Fin shape.numRoundsK, shape.numRoundsK - rem ≤ r.val → o.uL r = 0 ∧ o.uR r = 0) := by
  let : Module F G := FieldModel.moduleOfOrderDvd hKey.order_dvd
  intro rem
  induction rem with
  | zero =>
      intro _ ω v0 td0 o n hMem
      obtain ⟨hV, hc⟩ := spartan_stage4SolveC_sound hKey td0 hMem
      exact ⟨hV, hc, fun r hr => by have := r.isLt; omega⟩
  | succ rem ih =>
      intro hrem ω v0 td0 o n hMem hlen cComb L R
      dsimp only [stage4SolveU] at hMem
      have hlt : rem < shape.numRoundsK := by omega
      simp only [hlt, ↓reduceDIte] at hMem
      let j : Fin shape.numRoundsK := ⟨shape.numRoundsK - 1 - rem, by omega⟩
      have hDec0 : spartanDecodeStage4 hOps.modLimbs hOps.ofCanonical hOps.fallbackZero hOps.fallbackOne shape v0 =
          some td0.df.toStage4 := by simp [spartanDecodeStage4, td0.hDecodeFull]
      rw [hDec0] at hMem; dsimp only at hMem
      split_ifs at hMem with hBad
      · simp [evalPureRew_pure] at hMem
      · simp only [Bool.not_eq_true', Bool.and_eq_false_iff, decide_eq_false_iff_not, not_or, not_not,
          Bool.not_eq_false] at hBad
        rcases hBad with ⟨hbLt, hInc0⟩
        obtain ⟨opt0, c0, _, hSup0, hMem1, _⟩ := (mem_support_evalPureRew_bind _ _ _ _ _ _).mp hMem
        cases opt0 with
        | none => simp [evalPureRew_pure] at hMem1
        | some o0 =>
            obtain ⟨opt1, c1, _, hSup1, hMem2, _⟩ := (mem_support_evalPureRew_bind _ _ _ _ _ _).mp hMem1
            cases opt1 with
            | none => simp [evalPureRew_pure] at hMem2
            | some o1 =>
                dsimp only at hMem2
                split_ifs at hMem2 with hDet01
                · simp [evalPureRew_pure] at hMem2
                · obtain ⟨opt2, c2, _, hSup2, hMem3, _⟩ := (mem_support_evalPureRew_bind _ _ _ _ _ _).mp hMem2
                  cases opt2 with
                  | none => simp [evalPureRew_pure] at hMem3
                  | some o2 =>
                      dsimp only at hMem3
                      split_ifs at hMem3 with hDet
                      · simp [evalPureRew_pure] at hMem3
                      · simp only [evalPureRew_pure, mem_support_pure_iff, Prod.mk.injEq, Option.some.injEq] at hMem3
                        rcases hMem3 with ⟨rfl, _⟩
                        have hDetNe : (o1.uL j * o2.uR j - o2.uL j * o1.uR j) +
                            (o2.uL j * o0.uR j - o0.uL j * o2.uR j) +
                            (o0.uL j * o1.uR j - o1.uL j * o0.uR j) ≠ 0 := by
                          simpa [beq_iff_eq] using hDet
                        -- Re-anchor helper: any rerun passing `stage4OkU j` matches `cComb` and `(L r, R r)` for all `r ≤ j`,
                        -- so its `stage4SolveU rem` output is ALSO valid for `(cComb, rS0, L, R)`!
                        have hReanchor : ∀ (ox : Stage4LinOut F shape.numRoundsK) (cx : Nat),
                            (some ox, cx) ∈ support (evalPureRew (spartanProgDet (C := C) trOps shape ck detProver) N_max
                              (firstSuccessRun (stage4RerunAt (v0.2.2.take (td0.df.uSlots j))
                                (stage4OkU (spartanDecodeStage4 hOps.modLimbs hOps.ofCanonical hOps.fallbackZero hOps.fallbackOne shape)
                                  j (td0.df.uSlots j) (td0.df.toStage4.chainThroughU j))
                                (stage4SolveU (spartanDecodeStage4 hOps.modLimbs hOps.ofCanonical hOps.fallbackZero hOps.fallbackOne shape) B rem)) B)) →
                            ValidStage4LinOut ck td0.uIpa hlen (C.toG cComb) (C.toG td0.prf.ipaProof.rSchnorr) L R ox ∧
                              ox.cInv = 0 ∧ (∀ r : Fin shape.numRoundsK, j < r → ox.uL r = 0 ∧ ox.uR r = 0) := by
                          intro ox cx hSupX
                          obtain ⟨tail, vx, nx, hRunX, hOkX, hSubX⟩ :=
                            mem_support_evalPureRew_firstSuccess_rerun_some _ N_max B _ _ _ ox cx hSupX
                          have tdx := Classical.choice (spartan_trace_spec hOps shape ck detProver
                            (v0.2.2.take (td0.df.uSlots j) ++ tail) vx hRunX)
                          have hUipaEq : tdx.uIpa = td0.uIpa := Option.some.inj (tdx.hDeriveU.symm.trans td0.hDeriveU)
                          obtain ⟨hVx, hcx, hgtX⟩ := ih (Nat.le_of_lt hlt) _ vx tdx ox nx hSubX
                          have hgtJ : ∀ r : Fin shape.numRoundsK, j < r → ox.uL r = 0 ∧ ox.uR r = 0 := fun r hr =>
                            hgtX r (by have : j.val < r.val := hr; dsimp only [j] at this; omega)
                          dsimp only [stage4OkU, spartanDecodeStage4] at hOkX
                          rw [tdx.hDecodeFull, Option.map_some] at hOkX
                          simp only [Bool.and_eq_true, beq_iff_eq] at hOkX
                          rcases hOkX with ⟨⟨_, _⟩, hChEq⟩
                          have hAg := spartan_trace_take_agree td0 (Nat.le_of_lt hbLt) tail
                          obtain ⟨hIncCh0, _, hGetCh0⟩ := decodedSpartan_chainThroughU_getD td0.df j
                          obtain ⟨_, _, hGetChX⟩ := decodedSpartan_chainThroughU_getD tdx.df j
                          have hIncCh0' := hIncCh0 hInc0
                          let off := shape.numRoundsX + shape.numRoundsY + shape.numRoundsK + 4
                          have hSlotMatch : ∀ m (hm : m < j.val + 2),
                              tdx.df.toStage4.slotsThroughC.getD (off + m) 0 = td0.df.toStage4.slotsThroughC.getD (off + m) 0 ∧
                              td0.df.toStage4.slotsThroughC.getD (off + m) 0 ≤ td0.df.uSlots j := fun m hm => by
                            rw [hGetCh0 m hm, hGetChX m hm]
                            have hlast : (td0.df.toStage4.chainThroughU j).getLast (by simp [DecodedStage4.chainThroughU]) = td0.df.uSlots j := by
                              have h1 : (td0.df.toStage4.chainThroughU j).getLastD 0 = td0.df.uSlots j :=
                                DecodedStage4.chainThroughU_getLastD td0.df.toStage4 j
                              rw [list_getLastD_eq_getElem _ 0 (by simp [DecodedStage4.chainThroughU])] at h1
                              exact (List.getLast_eq_getElem _).trans h1
                            refine ⟨by simp [hChEq], hlast ▸ listStrictlyInc_le_last _ hIncCh0' _ m (by simp [DecodedStage4.chainThroughU]; omega)⟩
                          have hCombEq : SpartanCore.combineCommitments C.ipaOps (C.rnifsOps.instCommW tdx.U)
                              (C.rnifsOps.instCommE tdx.U) tdx.df.alpha = cComb := by
                            obtain ⟨hsw, hlew⟩ := hSlotMatch 0 (by omega)
                            have hqW := spartan_trace_ratchet_eq_of_slot_agree tdx td0
                              ⟨off, by dsimp only [spartanNumRatchets, off]; omega⟩
                              (fun i hi => (hAg i (lt_of_lt_of_le hi hlew)).symm) hsw rfl
                            obtain ⟨p1, hp1⟩ := tdx.hQW; obtain ⟨p0, hp0⟩ := td0.hQW
                            rw [hp1, hp0] at hqW
                            have hc1 := (CommitmentModel.combineCommitments_spec (C := C) (C.rnifsOps.instCommW tdx.U)
                              (C.rnifsOps.instCommE tdx.U) tdx.df.alpha tdx.hCommW_on tdx.hCommE_on).1
                            have hc0 := (CommitmentModel.combineCommitments_spec (C := C) (C.rnifsOps.instCommW td0.U)
                              (C.rnifsOps.instCommE td0.U) td0.df.alpha td0.hCommW_on td0.hCommE_on).1
                            exact (spartan_qW_inj hOps p1 p0 _ _ _ _ _ _ _ _ (tdx.hRUSz.trans td0.hRUSz.symm) hc1 hc0 hqW).1
                          have hLRLe : ∀ r : Fin shape.numRoundsK, r ≤ j →
                              tdx.prf.ipaProof.L.getD r.val C.ipaOps.affineInf = td0.prf.ipaProof.L.getD r.val C.ipaOps.affineInf ∧
                              tdx.prf.ipaProof.R.getD r.val C.ipaOps.affineInf = td0.prf.ipaProof.R.getD r.val C.ipaOps.affineInf := fun r hr => by
                            obtain ⟨hsu, hleu⟩ := hSlotMatch (r.val + 1) (by omega)
                            have hadd : off + (r.val + 1) = shape.numRoundsX + shape.numRoundsY + shape.numRoundsK + 5 + r.val := by
                              dsimp only [off]; omega
                            rw [hadd] at hsu hleu
                            have hqU := spartan_trace_ratchet_eq_of_slot_agree tdx td0
                              ⟨shape.numRoundsX + shape.numRoundsY + shape.numRoundsK + 5 + r.val,
                                by dsimp only [spartanNumRatchets]; have := r.isLt; omega⟩
                              (fun i hi => (hAg i (lt_of_lt_of_le hi hleu)).symm) hsu rfl
                            obtain ⟨p1, hp1⟩ := tdx.hQU r; obtain ⟨p0, hp0⟩ := td0.hQU r
                            rw [hp1, hp0] at hqU
                            have honL1 : C.ipaOps.affineIsOnCurve (tdx.prf.ipaProof.L.getD r.val C.ipaOps.affineInf) = true := by
                              have hm : r.val < tdx.prf.ipaProof.L.size := tdx.hLsz.symm ▸ r.isLt
                              simpa [ArrayLemmas.array_getD_eq_getElem _ _ _ hm] using Array.all_eq_true.mp tdx.hL_on r.val hm
                            have honL0 : C.ipaOps.affineIsOnCurve (td0.prf.ipaProof.L.getD r.val C.ipaOps.affineInf) = true := by
                              have hm : r.val < td0.prf.ipaProof.L.size := td0.hLsz.symm ▸ r.isLt
                              simpa [ArrayLemmas.array_getD_eq_getElem _ _ _ hm] using Array.all_eq_true.mp td0.hL_on r.val hm
                            have honR1 : C.ipaOps.affineIsOnCurve (tdx.prf.ipaProof.R.getD r.val C.ipaOps.affineInf) = true := by
                              have hm : r.val < tdx.prf.ipaProof.R.size := tdx.hRsz.symm ▸ r.isLt
                              simpa [ArrayLemmas.array_getD_eq_getElem _ _ _ hm] using Array.all_eq_true.mp tdx.hR_on r.val hm
                            have honR0 : C.ipaOps.affineIsOnCurve (td0.prf.ipaProof.R.getD r.val C.ipaOps.affineInf) = true := by
                              have hm : r.val < td0.prf.ipaProof.R.size := td0.hRsz.symm ▸ r.isLt
                              simpa [ArrayLemmas.array_getD_eq_getElem _ _ _ hm] using Array.all_eq_true.mp td0.hR_on r.val hm
                            exact spartan_qU_inj hOps p1 p0 _ _ _ _ honL1 honL0 honR1 honR0 hqU
                          refine ⟨⟨hVx.1, ?_⟩, hcx, hgtJ⟩
                          have hEq := hVx.2
                          rw [hUipaEq, hCombEq, hcx, zero_smul, add_zero] at hEq
                          rw [hEq, hcx, zero_smul, add_zero]
                          congr 1
                          refine Finset.sum_congr rfl fun r _ => ?_
                          by_cases hrj : r ≤ j
                          · dsimp only [L, R]; rw [(hLRLe r hrj).1, (hLRLe r hrj).2]
                          · have hgt : j < r := lt_of_not_ge hrj
                            rw [(hgtJ r hgt).1, (hgtJ r hgt).2, zero_smul, zero_smul, zero_smul, zero_smul]
                        obtain ⟨hV0, hc0, hgt0'⟩ := ih (Nat.le_of_lt hlt) ω v0 td0 o0 c0 hSup0
                        have hgt0 : ∀ r : Fin shape.numRoundsK, j < r → o0.uL r = 0 ∧ o0.uR r = 0 := fun r hr =>
                          hgt0' r (by have : j.val < r.val := hr; dsimp only [j] at this; omega)
                        obtain ⟨hV1, hc1, hgt1⟩ := hReanchor o1 c1 hSup1
                        obtain ⟨hV2, hc2, hgt2⟩ := hReanchor o2 c2 hSup2
                        obtain ⟨hV, hc, hge⟩ := stage4SolveU_comb_sound ck td0.uIpa hlen (C.toG cComb)
                          (C.toG td0.prf.ipaProof.rSchnorr) L R j o0 o1 o2 hV0 hV1 hV2 hc0 hc1 hc2
                          hgt0 hgt1 hgt2 hDetNe
                        refine ⟨hV, hc, fun r hr => hge r (by dsimp only [j]; change shape.numRoundsK - 1 - rem ≤ r.val; omega)⟩

/-- `stage4SolveW` soundness: returns either a valid non-zero DLR on `ipaBasis (2^k)` or a clean
opening `(a, r)` of `C.toG commW + alpha • C.toG commE` with `MLE.innerProd a (EqPoly.evals rU) = wU + alpha * eU`. -/
lemma spartan_stage4SolveW_sound
    {F Comm Jac CK StdInst RelInst G : Type}
    [FieldModel F] [TranscriptField F] [AddCommGroup G]
    [C : LawfulCommitmentCurve F Comm Jac CK StdInst RelInst G]
    {trOps : ROTranscriptOps F Comm}
    {hOps : LawfulROTranscriptOps F Comm C.ipaOps.affineIsOnCurve trOps}
    {shape : R1CSShape F} {ck : CK} (hKey : LawfulCommitmentKey (C := C) ck)
    {detProver : OracleComp Sha256ROSpec (ROTranscript × RelInst × RelaxedR1CSSNARK Comm F)}
    {N_max B : Nat} {ω : List Digest32} {v0 : Stage4View (F × Array F × RelaxedR1CSSNARK Unit F)}
    (td0 : SpartanTraceData (C := C) hOps shape ck detProver ω v0)
    {out : Stage4Out F (2 ^ shape.numRoundsK)} {n : Nat}
    (hMem : (some out, n) ∈ support (evalPureRew (spartanProgDet (C := C) trOps shape ck detProver) N_max
      (stage4SolveW (spartanDecodeStage4 hOps.modLimbs hOps.ofCanonical hOps.fallbackZero hOps.fallbackOne shape) B v0))) :
    letI : Module F G := FieldModel.moduleOfOrderDvd hKey.order_dvd
    let hlen : 2 ^ shape.numRoundsK ≤ (C.ckGens ck).size := by rw [← (shape_ipaKeySize_eq_pow2 shape).1]; exact td0.hKeyLen
    match out with
    | .dlr d =>
        d ≠ 0 ∧ DiscreteLogRelation.representationEval (ipaBasis (F := F) (G := G) (C := C) ck td0.uIpa (2 ^ shape.numRoundsK) hlen) d = 0
    | .single a r =>
        a.size = 2 ^ shape.numRoundsK ∧
        openTripleEval ck td0.uIpa (2 ^ shape.numRoundsK) hlen (a, r, 0) =
          C.toG (C.rnifsOps.instCommW td0.U) + td0.df.alpha • C.toG (C.rnifsOps.instCommE td0.U) ∧
        MLE.innerProd a (EqPoly.evals td0.df.rU) = td0.df.wU + td0.df.alpha * td0.df.eU
    | .splitWE _ _ _ _ => False := by
  let : Module F G := FieldModel.moduleOfOrderDvd hKey.order_dvd
  intro hlen
  have hComb := CommitmentModel.combineCommitments_spec (C := C) (C.rnifsOps.instCommW td0.U)
    (C.rnifsOps.instCommE td0.U) td0.df.alpha td0.hCommW_on td0.hCommE_on
  have hCombG : C.toG (SpartanCore.combineCommitments C.ipaOps (C.rnifsOps.instCommW td0.U)
      (C.rnifsOps.instCommE td0.U) td0.df.alpha) =
      C.toG (C.rnifsOps.instCommW td0.U) + td0.df.alpha • C.toG (C.rnifsOps.instCommE td0.U) := by
    rw [hComb.2, FieldModel.moduleOfOrderDvd_smul hKey.order_dvd]
  dsimp only [stage4SolveW] at hMem
  have hDec0 : spartanDecodeStage4 hOps.modLimbs hOps.ofCanonical hOps.fallbackZero hOps.fallbackOne shape v0 =
      some td0.df.toStage4 := by simp [spartanDecodeStage4, td0.hDecodeFull]
  rw [hDec0] at hMem; dsimp only at hMem
  split_ifs at hMem with hBad
  · simp [evalPureRew_pure] at hMem
  · simp only [Bool.not_eq_true', Bool.and_eq_false_iff, decide_eq_false_iff_not, beq_iff_eq,
      not_or, not_not, Bool.not_eq_false] at hBad
    rcases hBad with ⟨⟨hbLt, _⟩, _⟩
    obtain ⟨opt0, c0, _, hSup0, hMem1, _⟩ := (mem_support_evalPureRew_bind _ _ _ _ _ _).mp hMem
    cases opt0 with
    | none => simp [evalPureRew_pure] at hMem1
    | some o0 =>
        obtain ⟨hV0, hc0, hu0⟩ := spartan_stage4SolveU_sound hKey shape.numRoundsK le_rfl ω v0 td0 o0 c0 hSup0
        have hOpen0 := validStage4LinOut_zero_eq_comm ck td0.uIpa hlen _ _ _ _ o0 hV0 hc0
          (fun r => hu0 r (by omega))
        dsimp only at hMem1
        split_ifs at hMem1 with hClean
        · simp only [Bool.and_eq_true, beq_iff_eq] at hClean
          simp only [evalPureRew_pure, mem_support_pure_iff, Prod.mk.injEq, Option.some.injEq] at hMem1
          rcases hMem1 with ⟨rfl, _⟩
          refine ⟨hV0.1, ?_, hClean.2⟩
          rw [← hClean.1, hOpen0, hCombG]
        · obtain ⟨opt1, c1, _, hSup1, hMem2, _⟩ := (mem_support_evalPureRew_bind _ _ _ _ _ _).mp hMem1
          cases opt1 with
          | none => simp [evalPureRew_pure] at hMem2
          | some o1 =>
              dsimp only at hMem2
              split_ifs at hMem2 with hDiff
              · simp only [evalPureRew_pure, mem_support_pure_iff, Prod.mk.injEq, Option.some.injEq] at hMem2
                rcases hMem2 with ⟨rfl, _⟩
                obtain ⟨tail, v1, n1, hRun1, hOk1, hSub1⟩ :=
                  mem_support_evalPureRew_firstSuccess_rerun_some _ N_max B _ _ _ o1 c1 hSup1
                have td1 := Classical.choice (spartan_trace_spec hOps shape ck detProver
                  (v0.2.2.take td0.df.wSlot ++ tail) v1 hRun1)
                have hUipaEq : td1.uIpa = td0.uIpa := Option.some.inj (td1.hDeriveU.symm.trans td0.hDeriveU)
                obtain ⟨hV1, hc1, hu1⟩ := spartan_stage4SolveU_sound hKey shape.numRoundsK le_rfl _ v1 td1 o1 n1 hSub1
                have hOpen1 := validStage4LinOut_zero_eq_comm ck td1.uIpa _ _ _ _ _ o1 hV1 hc1
                  (fun r => hu1 r (by omega))
                dsimp only [stage4OkW, spartanDecodeStage4] at hOk1
                rw [td1.hDecodeFull, Option.map_some] at hOk1
                simp only [Bool.and_eq_true, beq_iff_eq] at hOk1
                have hAg := spartan_trace_take_agree td0 (Nat.le_of_lt hbLt) tail
                have hqW := spartan_trace_ratchet_eq_of_slot_agree td1 td0
                  ⟨shape.numRoundsX + shape.numRoundsY + shape.numRoundsK + 4,
                    by dsimp only [spartanNumRatchets]; omega⟩
                  (fun i hi => (hAg i hi).symm)
                  ((decodedSpartan_slotsThroughC_getD_key td1.df).2.2.1.trans hOk1.1)
                  (decodedSpartan_slotsThroughC_getD_key td0.df).2.2.1
                obtain ⟨p1, hp1⟩ := td1.hQW; obtain ⟨p0, hp0⟩ := td0.hQW
                rw [hp1, hp0] at hqW
                have hc1' := (CommitmentModel.combineCommitments_spec (C := C) (C.rnifsOps.instCommW td1.U)
                  (C.rnifsOps.instCommE td1.U) td1.df.alpha td1.hCommW_on td1.hCommE_on).1
                have hCombEq := (spartan_qW_inj hOps p1 p0 _ _ _ _ _ _ _ _ (td1.hRUSz.trans td0.hRUSz.symm) hc1' hComb.1 hqW).1
                have hOpen1' : openTripleEval ck td0.uIpa (2 ^ shape.numRoundsK) hlen (o1.a, o1.r, o1.y) =
                    C.toG (SpartanCore.combineCommitments C.ipaOps (C.rnifsOps.instCommW td0.U)
                      (C.rnifsOps.instCommE td0.U) td0.df.alpha) := by
                  simpa only [hUipaEq, hCombEq] using hOpen1
                exact stage4DiffDLR_sound ck td0.uIpa (2 ^ shape.numRoundsK) hlen
                  o0.a o0.r o0.y o1.a o1.r o1.y _ hOpen0 hOpen1' hDiff
              · simp [evalPureRew_pure] at hMem2

/-- `stage4SolveAlpha` unconditional soundness: returns either a valid non-zero DLR on `ipaBasis (2^k)`
or a split opening `(wVec, rW, eVec, rE)` of `(instCommW td0.U, instCommE td0.U)`. -/
lemma spartan_stage4SolveAlpha_sound
    {F Comm Jac CK StdInst RelInst G : Type}
    [FieldModel F] [TranscriptField F] [AddCommGroup G]
    [C : LawfulCommitmentCurve F Comm Jac CK StdInst RelInst G]
    {trOps : ROTranscriptOps F Comm}
    {hOps : LawfulROTranscriptOps F Comm C.ipaOps.affineIsOnCurve trOps}
    {shape : R1CSShape F} {ck : CK} (hKey : LawfulCommitmentKey (C := C) ck)
    {detProver : OracleComp Sha256ROSpec (ROTranscript × RelInst × RelaxedR1CSSNARK Comm F)}
    {N_max B : Nat} {ω : List Digest32} {v0 : Stage4View (F × Array F × RelaxedR1CSSNARK Unit F)}
    (td0 : SpartanTraceData (C := C) hOps shape ck detProver ω v0)
    {out : Stage4Out F (2 ^ shape.numRoundsK)} {n : Nat}
    (hMem : (some out, n) ∈ support (evalPureRew (spartanProgDet (C := C) trOps shape ck detProver) N_max
      (stage4SolveAlpha (spartanDecodeStage4 hOps.modLimbs hOps.ofCanonical hOps.fallbackZero hOps.fallbackOne shape) B v0))) :
    letI : Module F G := FieldModel.moduleOfOrderDvd hKey.order_dvd
    let hlen : 2 ^ shape.numRoundsK ≤ (C.ckGens ck).size := by rw [← (shape_ipaKeySize_eq_pow2 shape).1]; exact td0.hKeyLen
    match out with
    | .dlr d =>
        d ≠ 0 ∧ DiscreteLogRelation.representationEval (ipaBasis (F := F) (G := G) (C := C) ck td0.uIpa (2 ^ shape.numRoundsK) hlen) d = 0
    | .splitWE wVec rW eVec rE =>
        wVec.size = 2 ^ shape.numRoundsK ∧ eVec.size = 2 ^ shape.numRoundsK ∧
        openTripleEval ck td0.uIpa (2 ^ shape.numRoundsK) hlen (wVec, rW, 0) = C.toG (C.rnifsOps.instCommW td0.U) ∧
        openTripleEval ck td0.uIpa (2 ^ shape.numRoundsK) hlen (eVec, rE, 0) = C.toG (C.rnifsOps.instCommE td0.U)
    | .single _ _ => False := by
  let : Module F G := FieldModel.moduleOfOrderDvd hKey.order_dvd
  intro hlen
  dsimp only [stage4SolveAlpha] at hMem
  have hDec0 : spartanDecodeStage4 hOps.modLimbs hOps.ofCanonical hOps.fallbackZero hOps.fallbackOne shape v0 =
      some td0.df.toStage4 := by simp [spartanDecodeStage4, td0.hDecodeFull]
  rw [hDec0] at hMem; dsimp only at hMem
  split_ifs at hMem with hBad
  · simp [evalPureRew_pure] at hMem
  · simp only [Bool.not_eq_true', Bool.and_eq_false_iff, decide_eq_false_iff_not, not_or, not_not,
      Bool.not_eq_false] at hBad
    rcases hBad with ⟨⟨hbLt, _⟩, hInc0⟩
    obtain ⟨opt0, c0, _, hSup0, hMem1, _⟩ := (mem_support_evalPureRew_bind _ _ _ _ _ _).mp hMem
    cases opt0 with
    | none => simp [evalPureRew_pure] at hMem1
    | some out0 =>
        have hS0 := spartan_stage4SolveW_sound hKey td0 hSup0
        cases out0 with
        | dlr d =>
            simp only [evalPureRew_pure, mem_support_pure_iff, Prod.mk.injEq, Option.some.injEq] at hMem1
            rcases hMem1 with ⟨rfl, _⟩; exact hS0
        | splitWE _ _ _ _ => exact False.elim hS0
        | single a0 r0 =>
            rcases hS0 with ⟨ha0_sz, hopen0, _⟩
            obtain ⟨opt1, c1, _, hSup1, hMem2, _⟩ := (mem_support_evalPureRew_bind _ _ _ _ _ _).mp hMem1
            cases opt1 with
            | none => simp [evalPureRew_pure] at hMem2
            | some pair1 =>
                rcases pair1 with ⟨alpha1, out1⟩
                obtain ⟨tail, v1, n1, hRun1, hOk1, hCont1⟩ :=
                  mem_support_evalPureRew_firstSuccess_rerun_some _ N_max B _ _ _ (alpha1, out1) c1 hSup1
                have td1 := Classical.choice (spartan_trace_spec hOps shape ck detProver
                  (v0.2.2.take td0.df.alphaSlot ++ tail) v1 hRun1)
                have hUipaEq : td1.uIpa = td0.uIpa := Option.some.inj (td1.hDeriveU.symm.trans td0.hDeriveU)
                have hDec1 : spartanDecodeStage4 hOps.modLimbs hOps.ofCanonical hOps.fallbackZero hOps.fallbackOne shape v1 =
                    some td1.df.toStage4 := by simp [spartanDecodeStage4, td1.hDecodeFull]
                rw [hDec1] at hCont1; dsimp only at hCont1
                obtain ⟨optW1, cW1, _, hSupW1, hSupW1', _⟩ := (mem_support_evalPureRew_bind _ _ _ _ _ _).mp hCont1
                cases optW1 with
                | none => simp [evalPureRew_pure] at hSupW1'
                | some out1' =>
                    simp only [evalPureRew_pure, mem_support_pure_iff, Prod.mk.injEq, Option.some.injEq] at hSupW1'
                    rcases hSupW1' with ⟨⟨rfl, rfl⟩, _⟩
                    have hS1 := spartan_stage4SolveW_sound hKey td1 hSupW1
                    cases out1 with
                    | dlr d =>
                        simp only [evalPureRew_pure, mem_support_pure_iff, Prod.mk.injEq, Option.some.injEq] at hMem2
                        rcases hMem2 with ⟨rfl, _⟩
                        simpa only [hUipaEq] using hS1
                    | splitWE _ _ _ _ => exact False.elim hS1
                    | single a1 r1 =>
                        dsimp only at hMem2
                        split_ifs at hMem2 with hEqA
                        · simp [evalPureRew_pure] at hMem2
                        · simp only [evalPureRew_pure, mem_support_pure_iff, Prod.mk.injEq, Option.some.injEq] at hMem2
                          rcases hMem2 with ⟨rfl, _⟩
                          have hneA : td0.df.alpha ≠ td1.df.alpha := by
                            simpa [DecodedSpartanFull.toStage4, beq_iff_eq] using hEqA
                          rcases hS1 with ⟨ha1_sz, hopen1, _⟩
                          -- `stage4OkAlpha` matches `slotsThroughAlpha`, fixing `rootSlot < alphaSlot`, hence `td1.U = td0.U`!
                          dsimp only [stage4OkAlpha, spartanDecodeStage4] at hOk1
                          rw [td1.hDecodeFull, Option.map_some] at hOk1
                          simp only [Bool.and_eq_true, beq_iff_eq] at hOk1
                          rcases hOk1 with ⟨⟨⟨_, _⟩, _⟩, hSlotsA⟩
                          have hRootEq : td1.df.rootSlot = td0.df.rootSlot := by
                            have h0 := congrArg (fun l => l.getD 0 0) hSlotsA
                            simpa [DecodedStage4.slotsThroughAlpha, DecodedSpartanFull.toStage4] using h0
                          have hRootLt : td0.df.rootSlot < td0.df.alphaSlot := by
                            have hAlen := decodedSpartan_slotsThroughAlpha_length' td0.df
                            have hlt := listStrictlyInc_getElem_lt _ hInc0 (i := 0)
                              (j := td0.df.toStage4.slotsThroughAlpha.length - 1) (by omega) (by omega) (by omega)
                            have hfirst : td0.df.toStage4.slotsThroughAlpha[0]'(by omega) = td0.df.rootSlot := by
                              simp [DecodedStage4.slotsThroughAlpha, DecodedSpartanFull.toStage4]
                            have hlast : td0.df.toStage4.slotsThroughAlpha[td0.df.toStage4.slotsThroughAlpha.length - 1]'(by omega) =
                                td0.df.alphaSlot := by
                              have := DecodedStage4.slotsThroughAlpha_getLastD td0.df.toStage4 rfl
                              rwa [list_getLastD_eq_getElem _ 0 (by omega)] at this
                            rwa [hfirst, hlast] at hlt
                          have hAg := spartan_trace_take_agree td0 (Nat.le_of_lt hbLt) tail
                          have hUEq : td1.U = td0.U := spartan_trace_U_eq_of_root_agree td1 td0 hRootEq
                            (fun i hi => (hAg i (lt_trans (hRootEq ▸ hi) hRootLt)).symm)
                          have hopen1' : openTripleEval ck td0.uIpa (2 ^ shape.numRoundsK) hlen (a1, r1, 0) =
                              C.toG (C.rnifsOps.instCommW td0.U) + td1.df.alpha • C.toG (C.rnifsOps.instCommE td0.U) := by
                            simpa only [hUipaEq, hUEq] using hopen1
                          -- Algebraically split `(a0, r0)` and `(a1, r1)` via `stage4SolveAlpha_splitWE_sound`
                          let rDummy : Array F := Array.replicate shape.numRoundsK 0
                          let p0 := MLE.innerProd a0 (EqPoly.evals rDummy)
                          let p1 := MLE.innerProd a1 (EqPoly.evals rDummy)
                          let eU' := (p1 - p0) * (td1.df.alpha - td0.df.alpha)⁻¹
                          let wU' := p0 - td0.df.alpha * eU'
                          have hdiff : td1.df.alpha - td0.df.alpha ≠ 0 := sub_ne_zero.mpr hneA.symm
                          have hip0' : MLE.innerProd a0 (EqPoly.evals rDummy) = wU' + td0.df.alpha * eU' := by
                            dsimp only [wU', p0]; ring
                          have hip1' : MLE.innerProd a1 (EqPoly.evals rDummy) = wU' + td1.df.alpha * eU' := by
                            dsimp only [wU', eU', p0, p1]
                            calc p1 = p0 + (p1 - p0) * ((td1.df.alpha - td0.df.alpha)⁻¹ * (td1.df.alpha - td0.df.alpha)) := by
                                  rw [inv_mul_cancel₀ hdiff, mul_one]; ring
                              _ = p0 - td0.df.alpha * ((p1 - p0) * (td1.df.alpha - td0.df.alpha)⁻¹) +
                                  td1.df.alpha * ((p1 - p0) * (td1.df.alpha - td0.df.alpha)⁻¹) := by ring
                          have hSplit := stage4SolveAlpha_splitWE_sound hKey td0.uIpa hlen
                            (C.toG (C.rnifsOps.instCommW td0.U)) (C.toG (C.rnifsOps.instCommE td0.U))
                            rDummy (by simp [rDummy]) wU' eU' td0.df.alpha td1.df.alpha hneA
                            a0 a1 r0 r1 ha0_sz ha1_sz hopen0 hopen1' hip0' hip1'
                          exact ⟨hSplit.1, hSplit.2.1, hSplit.2.2.1, hSplit.2.2.2.1⟩

end SpartanAux

/-- **100% Unconditional Deterministic Soundness of `spartanRewinder` / `stage4DoubleCheck` (Deliverable 5)**.
For EVERY tape `ω` with `runView (spartanProgDet ...) ω = some v0` (with ZERO `rForbHit` assumption!),
every `some res` in the support of `evalPureRew (spartanProgDet ...) N_max (spartanRewinder ... v0)` is either:
- `.inl W` satisfying `CommitmentModel.SatRelaxedAt shape.ipaKeySize shape.ipaKeySize shape ck U0 W`, OR
- `.inr coeffs` giving a non-zero discrete log relation on `ipaBasis ck uIpa shape.ipaKeySize hlen`. -/
theorem spartan_stage4DoubleCheck_sound
    {F Comm Jac CK StdInst RelInst G : Type}
    [FieldModel F] [TranscriptField F] [AddCommGroup G]
    [C : LawfulCommitmentCurve F Comm Jac CK StdInst RelInst G]
    {trOps : ROTranscriptOps F Comm}
    (hOps : LawfulROTranscriptOps F Comm C.ipaOps.affineIsOnCurve trOps)
    (shape : R1CSShape F) (ck : CK) (hKey : LawfulCommitmentKey (C := C) ck)
    (detProver : OracleComp Sha256ROSpec (ROTranscript × RelInst × RelaxedR1CSSNARK Comm F))
    (nMod Q N_max : Nat)
    (ω : List Digest32) (v0 : Stage4View (F × Array F × RelaxedR1CSSNARK Unit F))
    (hRun0 : runView (spartanProgDet (C := C) trOps shape ck detProver) ω = some v0)
    (res : RelaxedR1CSWitness F ⊕ (Option (Fin shape.ipaKeySize) ⊕ Unit → F)) (n : Nat)
    (hMem : (some res, n) ∈ support (evalPureRew (spartanProgDet (C := C) trOps shape ck detProver) N_max
      (spartanRewinder hOps.modLimbs hOps.ofCanonical hOps.fallbackZero hOps.fallbackOne nMod shape Q v0))) :
    letI : Module F G := FieldModel.moduleOfOrderDvd hKey.order_dvd
    ∃ (U0 : RelInst) (uIpa : Comm) (hlen : shape.ipaKeySize ≤ (C.ckGens ck).size),
      (detEval (fun _ d => d) default ω (spartanProgDet (C := C) trOps shape ck detProver)
        ∅ (fun _ => none) #[]).1.map Prod.fst = some U0 ∧
      C.deriveU? = some uIpa ∧
      match res with
      | .inl W => CommitmentModel.SatRelaxedAt (C := C) shape.ipaKeySize shape.ipaKeySize shape ck U0 W
      | .inr coeffs =>
          coeffs ≠ 0 ∧
          DiscreteLogRelation.representationEval
            (ipaBasis (F := F) (G := G) (C := C) ck uIpa shape.ipaKeySize hlen) coeffs = 0 := by
  let : Module F G := FieldModel.moduleOfOrderDvd hKey.order_dvd
  have td0 := Classical.choice (spartan_trace_spec hOps shape ck detProver ω v0 hRun0)
  have hDims := SpartanAux.shape_ipaKeySize_eq_pow2 shape
  have hlenPow : 2 ^ shape.numRoundsK ≤ (C.ckGens ck).size := hDims.1 ▸ td0.hKeyLen
  refine ⟨td0.U, td0.uIpa, td0.hKeyLen, by rw [td0.hOut]; rfl, td0.hDeriveU, ?_⟩
  dsimp only [spartanRewinder] at hMem
  split_ifs at hMem with hCut
  · simp [evalPureRew_pure] at hMem
  · obtain ⟨optDC, cDC, _, hSupDC, hMapDC, _⟩ := (SpartanAux.mem_support_evalPureRew_bind _ _ _ _ _ _).mp hMem
    cases optDC with
    | none => simp [evalPureRew_pure] at hMapDC
    | some outDC =>
        -- Unfold `stage4DoubleCheck`
        dsimp only [stage4DoubleCheck] at hSupDC
        obtain ⟨optA, cA, _, hSupA, hContDC, _⟩ := (SpartanAux.mem_support_evalPureRew_bind _ _ _ _ _ _).mp hSupDC
        cases optA with
        | none => simp [evalPureRew_pure] at hContDC
        | some outA =>
            have hSA := SpartanAux.spartan_stage4SolveAlpha_sound hKey td0 hSupA
            cases outA with
            | single _ _ => exact False.elim hSA
            | dlr d =>
                simp only [evalPureRew_pure, mem_support_pure_iff, Prod.mk.injEq, Option.some.injEq] at hContDC
                rcases hContDC with ⟨rfl, _⟩
                simp only [evalPureRew_pure, mem_support_pure_iff, Prod.mk.injEq, Option.some.injEq] at hMapDC
                rcases hMapDC with ⟨rfl, _⟩
                exact castIPABasisDlr_sound hDims.1.symm hSA
            | splitWE w1 rW1 e1 rE1 =>
                rcases hSA with ⟨hw1_sz, he1_sz, hopenW, hopenE⟩
                dsimp only at hContDC
                split_ifs at hContDC with hSat
                · simp only [evalPureRew_pure, mem_support_pure_iff, Prod.mk.injEq, Option.some.injEq] at hContDC
                  rcases hContDC with ⟨rfl, _⟩
                  simp only [evalPureRew_pure, mem_support_pure_iff, Prod.mk.injEq, Option.some.injEq] at hMapDC
                  rcases hMapDC with ⟨rfl, _⟩
                  have hSatC := (spartanIsSat_eq_true_iff shape v0 w1 rW1 e1 rE1).mp hSat
                  rw [td0.hViewProj] at hSatC
                  have hCommW : C.rnifsOps.instCommW td0.U = C.commitBlindedAffine ck w1 rW1 := by
                    apply C.toG_injective td0.hCommW_on
                      (hKey.commitBlindedAffine_isOnCurve w1 rW1 (hw1_sz.symm ▸ hlenPow))
                    rw [← openTripleEval_zero_eq_commitBlinded hKey td0.uIpa hlenPow w1 hw1_sz rW1, hopenW]
                  have hCommE : C.rnifsOps.instCommE td0.U = C.commitBlindedAffine ck e1 rE1 := by
                    apply C.toG_injective td0.hCommE_on
                      (hKey.commitBlindedAffine_isOnCurve e1 rE1 (he1_sz.symm ▸ hlenPow))
                    rw [← openTripleEval_zero_eq_commitBlinded hKey td0.uIpa hlenPow e1 he1_sz rE1, hopenE]
                  exact ⟨by rw [max_self]; exact td0.hKeyLen,
                    ArrayLemmas.numAux_le_ipaKeySize shape, ArrayLemmas.numCons_le_ipaKeySize shape,
                    hw1_sz.trans hDims.1.symm, he1_sz.trans hDims.1.symm, hSatC, hCommW, hCommE⟩
                · have hRoot0 : spartanRootSlotOf hOps.modLimbs hOps.ofCanonical hOps.fallbackZero hOps.fallbackOne
                      shape v0 = some td0.df.rootSlot := by
                    simp [spartanRootSlotOf, td0.hDecodeFull]
                  rw [hRoot0] at hContDC; dsimp only at hContDC
                  split_ifs at hContDC with hBadR
                  · simp [evalPureRew_pure] at hContDC
                  · simp only [Bool.not_eq_true', decide_eq_false_iff_not, not_not] at hBadR
                    obtain ⟨opt2, c2, _, hSup2, hCont2, _⟩ := (SpartanAux.mem_support_evalPureRew_bind _ _ _ _ _ _).mp hContDC
                    cases opt2 with
                    | none => simp [evalPureRew_pure] at hCont2
                    | some pair2 =>
                        rcases pair2 with ⟨alpha2, out2⟩
                        obtain ⟨tail, v2, n2, hRun2, hOk2, hContW2⟩ :=
                          SpartanAux.mem_support_evalPureRew_firstSuccess_rerun_some _ N_max _ _ _ _ (alpha2, out2) c2 hSup2
                        have td2 := Classical.choice (spartan_trace_spec hOps shape ck detProver
                          (v0.2.2.take td0.df.rootSlot ++ tail) v2 hRun2)
                        have hUipaEq : td2.uIpa = td0.uIpa := Option.some.inj (td2.hDeriveU.symm.trans td0.hDeriveU)
                        have hDec2 : spartanDecodeStage4 hOps.modLimbs hOps.ofCanonical hOps.fallbackZero hOps.fallbackOne shape v2 =
                            some td2.df.toStage4 := by simp [spartanDecodeStage4, td2.hDecodeFull]
                        rw [hDec2] at hContW2; dsimp only at hContW2
                        obtain ⟨optW2, cW2, _, hSupW2, hSupW2', _⟩ := (SpartanAux.mem_support_evalPureRew_bind _ _ _ _ _ _).mp hContW2
                        cases optW2 with
                        | none => simp [evalPureRew_pure] at hSupW2'
                        | some out2' =>
                            simp only [evalPureRew_pure, mem_support_pure_iff, Prod.mk.injEq, Option.some.injEq] at hSupW2'
                            rcases hSupW2' with ⟨⟨rfl, rfl⟩, _⟩
                            have hS2 := SpartanAux.spartan_stage4SolveW_sound hKey td2 hSupW2
                            cases out2 with
                            | splitWE _ _ _ _ => exact False.elim hS2
                            | dlr d =>
                                simp only [evalPureRew_pure, mem_support_pure_iff, Prod.mk.injEq, Option.some.injEq] at hCont2
                                rcases hCont2 with ⟨rfl, _⟩
                                simp only [evalPureRew_pure, mem_support_pure_iff, Prod.mk.injEq, Option.some.injEq] at hMapDC
                                rcases hMapDC with ⟨rfl, _⟩
                                exact castIPABasisDlr_sound hDims.1.symm (by simpa only [hUipaEq] using hS2)
                            | single a2 r2 =>
                                dsimp only at hCont2
                                split_ifs at hCont2 with hDiff2
                                · simp only [evalPureRew_pure, mem_support_pure_iff, Prod.mk.injEq, Option.some.injEq] at hCont2
                                  rcases hCont2 with ⟨rfl, _⟩
                                  simp only [evalPureRew_pure, mem_support_pure_iff, Prod.mk.injEq, Option.some.injEq] at hMapDC
                                  rcases hMapDC with ⟨rfl, _⟩
                                  -- `stage4OkRoot` gives `td2.df.rootSlot = td0.df.rootSlot`, so `td2.U = td0.U`!
                                  dsimp only [stage4OkRoot, spartanRootSlotOf] at hOk2
                                  rw [td2.hDecodeFull, Option.map_some, beq_iff_eq, Option.some.injEq] at hOk2
                                  have hAg := SpartanAux.spartan_trace_take_agree td0 (Nat.le_of_lt hBadR) tail
                                  have hUEq : td2.U = td0.U :=
                                    SpartanAux.spartan_trace_U_eq_of_root_agree td2 td0 hOk2
                                      (fun i hi => (hAg i (by omega)).symm)
                                  have hOpen2 : openTripleEval ck td0.uIpa (2 ^ shape.numRoundsK) hlenPow (a2, r2, 0) =
                                      C.toG (C.rnifsOps.instCommW td0.U) + td2.df.alpha • C.toG (C.rnifsOps.instCommE td0.U) := by
                                    simpa only [hUipaEq, hUEq] using hS2.2.1
                                  let wComb := Array.ofFn (n := 2 ^ shape.numRoundsK) fun i =>
                                    w1.getD i.val 0 + td2.df.alpha * e1.getD i.val 0
                                  let rComb := rW1 + td2.df.alpha * rE1
                                  have hOpenComb : openTripleEval ck td0.uIpa (2 ^ shape.numRoundsK) hlenPow (wComb, rComb, 0) =
                                      C.toG (C.rnifsOps.instCommW td0.U) + td2.df.alpha • C.toG (C.rnifsOps.instCommE td0.U) := by
                                    have hlin : openTripleEval ck td0.uIpa (2 ^ shape.numRoundsK) hlenPow (wComb, rComb, 0) =
                                        openTripleEval ck td0.uIpa (2 ^ shape.numRoundsK) hlenPow (w1, rW1, 0) +
                                        td2.df.alpha • openTripleEval ck td0.uIpa (2 ^ shape.numRoundsK) hlenPow (e1, rE1, 0) := by
                                      dsimp only [openTripleEval]
                                      have hget : ∀ i : Fin (2 ^ shape.numRoundsK),
                                          wComb.getD i.val 0 = w1.getD i.val 0 + td2.df.alpha * e1.getD i.val 0 := fun i => by
                                        simp [wComb, Array.getD, i.isLt]
                                      simp_rw [hget, add_smul, mul_smul, Finset.sum_add_distrib, ← Finset.smul_sum,
                                        zero_smul, add_zero, smul_add]
                                      dsimp only [rComb]
                                      rw [add_smul, mul_smul]
                                      abel
                                    rw [hlin, hopenW, hopenE]
                                  have hDiff3 : ((List.finRange (2 ^ shape.numRoundsK)).any
                                      (fun i => a2.getD i.val 0 != wComb.getD i.val 0) ||
                                      r2 != rComb || (0 : F) != 0) = true := by
                                    rw [Bool.or_eq_true]; exact Or.inl hDiff2
                                  exact castIPABasisDlr_sound hDims.1.symm
                                    (stage4DiffDLR_sound ck td0.uIpa (2 ^ shape.numRoundsK) hlenPow
                                      a2 r2 0 wComb rComb 0 _ hOpen2 hOpenComb hDiff3)
                                · simp [evalPureRew_pure] at hCont2

/-! ### Section 5B: `Stage4TraceHyp` & `Stage4AlphaHyp` Integration Lemmas -/

/-- Total query bound for `spartanProgDet` (`Q + spartanVerifQueryBound shape`). -/
lemma isTotalQueryBound_spartanProgDet
    {F Comm Jac CK StdInst RelInst G : Type}
    [FieldModel F] [TranscriptField F] [AddCommGroup G]
    [C : LawfulCommitmentCurve F Comm Jac CK StdInst RelInst G]
    {trOps : ROTranscriptOps F Comm}
    (hOps : LawfulROTranscriptOps F Comm C.ipaOps.affineIsOnCurve trOps)
    (shape : R1CSShape F) (ck : CK) {Q : Nat}
    (detProver : OracleComp Sha256ROSpec (ROTranscript × RelInst × RelaxedR1CSSNARK Comm F))
    (hQ : detProver.IsTotalQueryBound Q) :
    (spartanProgDet (C := C) trOps shape ck detProver).IsTotalQueryBound
      (Q + spartanVerifQueryBound shape) :=
  OracleComp.isTotalQueryBound_bind hQ (isTotalQueryBound_spartanVerifDet hOps shape ck)

namespace SpartanAux

lemma detEval_birth_ge_of_cache_none {α : Type} (ω : List Digest32) (oa : OracleComp Sha256ROSpec α) :
    ∀ (c : Sha256ROSpec.QueryCache) (b : ByteArray → Option Nat) (r : Array Digest32)
      (q : ByteArray) (t : Nat),
      DetStateInv ω c b r →
      c q = none →
      (detEval (fun _ d => d) default ω oa c b r).2.2.1 q = some t →
      r.size ≤ t := by
  induction oa using OracleComp.inductionOn with
  | pure x =>
      intro c b r q t hinv hnone hb
      simp only [detEval_pure] at hb
      have hbn := (hinv.cbInv q).1.mp hnone
      rw [hbn] at hb; cases hb
  | query_bind q0 k ih =>
      intro c b r q t hinv hnone hb
      rw [detEval_query_bind] at hb
      cases hq0 : c q0 with
      | some v =>
          simp only [hq0] at hb
          exact ih v c b r q t hinv hnone hb
      | none =>
          simp only [hq0] at hb
          by_cases hqq : q = q0
          · subst hqq
            have hst := detEval_state_inv ω (k (ω.getD r.size default))
              (c.cacheQuery q (ω.getD r.size default)) (Function.update b q (some r.size))
              (r.push (ω.getD r.size default)) (detStateInv_step ω hinv hq0)
            have hbq := hst.2.2.1 q r.size (by simp)
            have hteq : t = r.size := Option.some.inj (hb.symm.trans hbq)
            omega
          · have hnone' : (c.cacheQuery q0 (ω.getD r.size default)) q = none := by
              rw [OracleSpec.QueryCache.cacheQuery_of_ne _ _ hqq]; exact hnone
            have hge := ih (ω.getD r.size default) _ _ _ q t (detStateInv_step ω hinv hq0) hnone' hb
            rw [Array.size_push] at hge; omega

/-- If `q2` appears for the first time in `withForkLog oa` after `pref` and was uncached before
`oa`, then every query `q1 ∈ pref` has strictly smaller birth index than `q2`. -/
lemma detEval_withForkLog_birth_lt_of_prefix {α : Type} (ω : List Digest32)
    (oa : OracleComp Sha256ROSpec α) :
    ∀ (c : Sha256ROSpec.QueryCache) (b : ByteArray → Option Nat) (r : Array Digest32),
      DetStateInv ω c b r →
      let res := detEval (fun _ d => d) default ω (withForkLog oa) c b r
      ∀ (pref suf : List ByteArray) (q2 : ByteArray),
        res.1.2 = pref ++ q2 :: suf →
        c q2 = none →
        q2 ∉ pref →
        ∀ q1 ∈ pref, ∃ t1 t2, res.2.2.1 q1 = some t1 ∧ res.2.2.1 q2 = some t2 ∧ t1 < t2 := by
  induction oa using OracleComp.inductionOn with
  | pure x =>
      intro c b r _ res pref suf q2 hsplit
      dsimp only [res] at hsplit
      simp only [withForkLog_pure, detEval_pure] at hsplit
      have hlen := congrArg List.length hsplit
      simp at hlen
  | query_bind q k ih =>
      intro c b r hinv res pref suf q2 hsplit hnone hnotmem q1 hq1
      have hstep : ∀ (v : Digest32) (c1 : Sha256ROSpec.QueryCache) (b1 : ByteArray → Option Nat)
          (r1 : Array Digest32) (tq : Nat),
          DetStateInv ω c1 b1 r1 →
          b1 q = some tq → tq < r1.size →
          (∀ q', q' ≠ q → c1 q' = c q') →
          let resK := detEval (fun _ d => d) default ω (withForkLog (k v)) c1 b1 r1
          q :: resK.1.2 = pref ++ q2 :: suf →
          ∃ t1 t2, resK.2.2.1 q1 = some t1 ∧ resK.2.2.1 q2 = some t2 ∧ t1 < t2 := by
        intro v c1 b1 r1 tq hinv1 hbq1 htq hceq resK hsp
        cases pref with
        | nil => simp at hq1
        | cons hd tl =>
            simp only [List.cons_append, List.cons.injEq] at hsp
            rcases hsp with ⟨rfl, htl⟩
            have hne : q2 ≠ q := fun h => hnotmem (h ▸ List.mem_cons_self ..)
            have hnotmem' : q2 ∉ tl := fun h => hnotmem (List.mem_cons_of_mem _ h)
            have hnone1 : c1 q2 = none := (hceq q2 hne).trans hnone
            rcases List.mem_cons.mp hq1 with hEq | hmem
            · subst hEq
              have hstK := detEval_state_inv ω (withForkLog (k v)) c1 b1 r1 hinv1
              have hwfK := detEval_withForkLog_eq ω (k v) c1 b1 r1 hinv1
              obtain ⟨t2, ht2, _⟩ := hwfK.2.2 q2 (by rw [htl]; simp)
              have ht2_ge : r1.size ≤ t2 :=
                detEval_birth_ge_of_cache_none ω (withForkLog (k v)) c1 b1 r1 q2 t2 hinv1 hnone1 ht2
              exact ⟨tq, t2, hstK.2.2.1 q1 tq hbq1, ht2, by omega⟩
            · exact ih v c1 b1 r1 hinv1 tl suf q2 htl hnone1 hnotmem' q1 hmem
      dsimp only [res] at hsplit ⊢
      rw [withForkLog_query_bind, detEval_query_bind] at hsplit ⊢
      cases hcq : c q with
      | some v =>
          simp only [hcq, detEval_bind, detEval_pure] at hsplit ⊢
          have hbq_ne : b q ≠ none := fun hn => by
            have := (hinv.cbInv q).1.mpr hn; rw [hcq] at this; cases this
          cases hbq : b q with
          | none => exact absurd hbq hbq_ne
          | some tq =>
              exact hstep v c b r tq hinv hbq (hinv.birth_lt q tq hbq) (fun _ _ => rfl) hsplit
      | none =>
          simp only [hcq, detEval_bind, detEval_pure] at hsplit ⊢
          exact hstep (ω.getD r.size default) _ _ _ r.size
            (detStateInv_step ω hinv hcq) (by simp) (by rw [Array.size_push]; omega)
            (fun q' hne => OracleSpec.QueryCache.cacheQuery_of_ne _ _ hne) hsplit

lemma runPrefix_detStateInv {β : Type} (pref tail : List Digest32) (ob : OracleComp Sha256ROSpec β) :
    ∀ (c : Sha256ROSpec.QueryCache) (b : ByteArray → Option Nat) (r : Array Digest32),
      DetStateInv (pref ++ tail) c b r → r.size ≤ pref.length →
      match runPrefix pref ob c b r with
      | Sum.inl (_, c', b', r') => DetStateInv (pref ++ tail) c' b' r'
      | Sum.inr ⟨_, _, c', b', r'⟩ => DetStateInv (pref ++ tail) c' b' r' := by
  induction ob using OracleComp.inductionOn with
  | pure x => intro c b r hinv _; simpa [runPrefix] using hinv
  | query_bind q0 k0 ih =>
      intro c b r hinv hle
      simp only [runPrefix, OracleComp.construct_query_bind]
      cases hq : c q0 with
      | some v =>
          exact ih v c b r hinv hle
      | none =>
          by_cases hlt : r.size < pref.length
          · simp only [hlt, ↓reduceIte]
            have hdEq : pref.getD r.size default = (pref ++ tail).getD r.size default := by
              rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_append_left hlt]
            have hstep := detStateInv_step (pref ++ tail) hinv hq
            rw [← hdEq] at hstep
            exact ih _ _ _ _ hstep (by rw [Array.size_push]; omega)
          · simp only [hlt, ↓reduceIte]
            exact hinv

/-- Any query with birth `< pref.length` in `detEval (pref ++ tail)` is already cached with the
same value in `cPre0` at `runPrefix pref`. -/
lemma runPrefix_cache_of_birth_lt {α : Type} (pref tail : List Digest32)
    (oa : OracleComp Sha256ROSpec α)
    {q : ByteArray} {k' : Digest32 → OracleComp Sha256ROSpec α}
    {cPre0 : Sha256ROSpec.QueryCache} {bPre0 : ByteArray → Option Nat} {rPre0 : Array Digest32}
    (hRP : runPrefix pref oa ∅ (fun _ => none) #[] = Sum.inr ⟨q, k', cPre0, bPre0, rPre0⟩)
    (q0 : ByteArray) (t0 : Nat)
    (hb : (detEval (fun _ d => d) default (pref ++ tail) oa ∅ (fun _ => none) #[]).2.2.1 q0 = some t0)
    (hlt : t0 < pref.length) :
    cPre0 q0 = (detEval (fun _ d => d) default (pref ++ tail) oa ∅ (fun _ => none) #[]).2.1 q0 := by
  have heq := detEval_eq_runPrefix pref tail oa ∅ (fun _ => none) #[] (Nat.zero_le _)
  rw [hRP] at heq
  dsimp only at heq
  rcases heq with ⟨_, hrSz, hDetEq⟩
  have hinvPre : DetStateInv (pref ++ tail) cPre0 bPre0 rPre0 := by
    have hinv0 := runPrefix_detStateInv pref tail oa ∅ (fun _ => none) #[]
      (detStateInv_empty (pref ++ tail)) (Nat.zero_le _)
    rw [hRP] at hinv0; exact hinv0
  have hcPre_ne : cPre0 q0 ≠ none := by
    intro hnone
    rw [hDetEq] at hb
    have hge := detEval_birth_ge_of_cache_none (pref ++ tail) (liftM (Sha256ROSpec.query q) >>= k')
      cPre0 bPre0 rPre0 q0 t0 hinvPre hnone hb
    omega
  cases hcq0 : cPre0 q0 with
  | none => exact absurd hcq0 hcPre_ne
  | some v =>
      have hst := detEval_state_inv (pref ++ tail) (liftM (Sha256ROSpec.query q) >>= k')
        cPre0 bPre0 rPre0 hinvPre
      rw [hDetEq]
      exact (hst.2.2.2 q0 v hcq0).symm

/-- Variable-length descending backward ratchet chain stopping iff `nextDigest x = none`. -/
def IsVarDescChain (pref : List Digest32) (nextDigest : Nat → Option Digest32) : List Nat → Prop
  | [] => False
  | [x] => nextDigest x = none
  | hi :: lo :: rest =>
      lo < hi ∧ pref[lo]? = nextDigest hi ∧ IsVarDescChain pref nextDigest (lo :: rest)

lemma isVarDescChain_lt_head (pref : List Digest32) (nextDigest : Nat → Option Digest32) :
    ∀ {l : List Nat}, IsVarDescChain pref nextDigest l → ∀ x ∈ l, x ≤ l.headD 0
  | [], h => False.elim h
  | [_], _ => fun x hx => by simp only [List.mem_singleton] at hx; subst hx; simp
  | hi :: lo :: rest, ⟨hlo, _, hrest⟩ => fun x hx => by
      rcases List.mem_cons.mp hx with rfl | hx'
      · simp
      · have hle := isVarDescChain_lt_head pref nextDigest hrest x hx'
        simp only [List.headD_cons] at hle ⊢
        omega

lemma isVarDescChain_take (pref : List Digest32) (nextDigest : Nat → Option Digest32) (m : Nat) :
    ∀ {l : List Nat}, (∀ x ∈ l, x < m) → IsVarDescChain pref nextDigest l →
      IsVarDescChain (pref.take m) nextDigest l
  | [], _, h => False.elim h
  | [_], _, h => h
  | hi :: lo :: rest, hlt, ⟨hlo, hget, hrest⟩ => by
      refine ⟨hlo, ?_, isVarDescChain_take pref nextDigest m (fun x hx => hlt x (List.mem_cons_of_mem hi hx)) hrest⟩
      rw [List.getElem?_take_of_lt (hlt lo (List.mem_cons_of_mem hi (List.mem_cons_self ..)))]
      exact hget

lemma descChain_varLen_card_le :
    ∀ (n : Nat) (pref : List Digest32), pref.length = n →
      ∀ (nextDigest : Nat → Option Digest32) (d_top : Digest32) (S : Finset (List Nat)),
        (∀ l ∈ S, l.headD 0 < n ∧ pref[l.headD 0]? = some d_top ∧
          IsVarDescChain pref nextDigest l) →
        S.card ≤ 2 ^ listDupCount pref := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
      intro pref hLen nextDigest d_top S hS
      let I : Finset Nat := (Finset.range n).filter (fun t => pref[t]? = some d_top)
      by_cases hIne : I.Nonempty
      · let t_max := I.max' hIne
        have ht_mem : t_max ∈ I := Finset.max'_mem I hIne
        have ht_lt : t_max < n := Finset.mem_range.mp (Finset.mem_filter.mp ht_mem).1
        have ht_get : pref[t_max]? = some d_top := (Finset.mem_filter.mp ht_mem).2
        have ht_ge : ∀ l ∈ S, l.headD 0 ≤ t_max := fun l hl => by
          have h := hS l hl
          exact Finset.le_max' I (l.headD 0) (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr h.1, h.2.1⟩)
        let S_eq := S.filter (fun l => l.headD 0 = t_max)
        let S_lt := S.filter (fun l => l.headD 0 ≠ t_max)
        have hSplit : S.card = S_eq.card + S_lt.card :=
          (Finset.card_filter_add_card_filter_not (s := S) (p := fun l => l.headD 0 = t_max)).symm
        have hTakeLen : (pref.take t_max).length = t_max := by
          rw [List.length_take, hLen]; exact Nat.min_eq_left (Nat.le_of_lt ht_lt)
        have hEqLe : S_eq.card ≤ 2 ^ listDupCount (pref.take t_max) := by
          cases hnd : nextDigest t_max with
          | none =>
              have hSub : S_eq ⊆ {[t_max]} := by
                intro l hl
                have hlS := (Finset.mem_filter.mp hl).1
                have hlH := (Finset.mem_filter.mp hl).2
                have hlC := (hS l hlS).2.2
                cases l with
                | nil => exact False.elim hlC
                | cons a rest =>
                    simp only [List.headD_cons] at hlH
                    subst hlH
                    cases rest with
                    | nil => simp
                    | cons lo rest2 =>
                        rcases hlC with ⟨hlo, hget, _⟩
                        rw [hnd] at hget
                        have hltN : lo < pref.length := by omega
                        rw [List.getElem?_eq_getElem hltN] at hget
                        cases hget
              exact (Finset.card_le_card hSub).trans (by
                simpa using Nat.one_le_pow (listDupCount (pref.take t_max)) 2 (by norm_num))
          | some d' =>
              have hInj : Set.InjOn List.tail (S_eq : Set (List Nat)) := by
                intro l1 hl1 l2 hl2 htail
                have h1 := Finset.mem_filter.mp hl1
                have h2 := Finset.mem_filter.mp hl2
                have hC1 := (hS l1 h1.1).2.2
                have hC2 := (hS l2 h2.1).2.2
                cases l1 with
                | nil => exact False.elim hC1
                | cons a1 r1 =>
                    cases l2 with
                    | nil => exact False.elim hC2
                    | cons a2 r2 =>
                        simp only [List.headD_cons] at h1 h2
                        simp only [List.tail_cons] at htail
                        rw [h1.2, h2.2, htail]
              rw [← Finset.card_image_of_injOn hInj]
              refine ih t_max ht_lt (pref.take t_max) hTakeLen nextDigest d' (S_eq.image List.tail) ?_
              intro lt hlt
              rcases Finset.mem_image.mp hlt with ⟨l, hl, rfl⟩
              have hlS := (Finset.mem_filter.mp hl).1
              have hlH := (Finset.mem_filter.mp hl).2
              have hC := (hS l hlS).2.2
              cases l with
              | nil => exact False.elim hC
              | cons hi rest =>
                  simp only [List.headD_cons] at hlH
                  subst hlH
                  cases rest with
                  | nil =>
                      dsimp only [IsVarDescChain] at hC
                      rw [hnd] at hC; cases hC
                  | cons lo rest2 =>
                      rcases hC with ⟨hlo, hget, hrest⟩
                      simp only [List.tail_cons, List.headD_cons]
                      refine ⟨hlo, ?_, ?_⟩
                      · rw [List.getElem?_take_of_lt hlo, hget, hnd]
                      · refine isVarDescChain_take pref nextDigest t_max (fun x hx => ?_) hrest
                        have hle := isVarDescChain_lt_head pref nextDigest hrest x hx
                        simp only [List.headD_cons] at hle
                        omega
        by_cases hLtNe : S_lt.Nonempty
        · rcases hLtNe with ⟨l0, hl0⟩
          have hl0S := (Finset.mem_filter.mp hl0).1
          have hl0Ne := (Finset.mem_filter.mp hl0).2
          have hl0Lt : l0.headD 0 < t_max := lt_of_le_of_ne (ht_ge l0 hl0S) hl0Ne
          have hDup : listDupCount (pref.take t_max) + 1 ≤ listDupCount pref := by
            have hget0 := (hS l0 hl0S).2.1
            have h1len : l0.headD 0 < pref.length := by omega
            have h2len : t_max < pref.length := by omega
            have heq : pref[l0.headD 0]'h1len = pref[t_max]'h2len := by
              have hA : some (pref[l0.headD 0]'h1len) = some d_top := by
                rw [← List.getElem?_eq_getElem h1len]; exact hget0
              have hB : some (pref[t_max]'h2len) = some d_top := by
                rw [← List.getElem?_eq_getElem h2len]; exact ht_get
              exact Option.some.inj (hA.trans hB.symm)
            exact listDupCount_take_lt_of_dup pref hl0Lt h2len heq
          have hLtLe : S_lt.card ≤ 2 ^ listDupCount (pref.take t_max) := by
            refine ih t_max ht_lt (pref.take t_max) hTakeLen nextDigest d_top S_lt ?_
            intro l hl
            have hlS := (Finset.mem_filter.mp hl).1
            have hlNe := (Finset.mem_filter.mp hl).2
            have hlLt : l.headD 0 < t_max := lt_of_le_of_ne (ht_ge l hlS) hlNe
            have hinfo := hS l hlS
            refine ⟨hlLt, ?_, ?_⟩
            · rw [List.getElem?_take_of_lt hlLt]; exact hinfo.2.1
            · refine isVarDescChain_take pref nextDigest t_max (fun x hx => ?_) hinfo.2.2
              have hle := isVarDescChain_lt_head pref nextDigest hinfo.2.2 x hx
              omega
          calc S.card = S_eq.card + S_lt.card := hSplit
            _ ≤ 2 ^ listDupCount (pref.take t_max) + 2 ^ listDupCount (pref.take t_max) :=
                Nat.add_le_add hEqLe hLtLe
            _ = 2 ^ (listDupCount (pref.take t_max) + 1) := by rw [pow_succ]; omega
            _ ≤ 2 ^ listDupCount pref := Nat.pow_le_pow_right (by norm_num) hDup
        · have hLtZero : S_lt.card = 0 := Finset.card_eq_zero.mpr (Finset.not_nonempty_iff_eq_empty.mp hLtNe)
          rw [hSplit, hLtZero, add_zero]
          exact hEqLe.trans (Nat.pow_le_pow_right (by norm_num) (listDupCount_take_le pref t_max))
      · have hEmpty : S = ∅ := by
          ext l; simp only [Finset.notMem_empty, iff_false]
          intro hl
          have h := hS l hl
          exact hIne ⟨l.headD 0, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr h.1, h.2.1⟩⟩
        rw [hEmpty]; simp

lemma isVarDescChain_of_strictInc_chain (pref : List Digest32) (nextDigest : Nat → Option Digest32) :
    ∀ (ch : List Nat) (hLen : 1 ≤ ch.length),
      (∀ (i : Nat) (hi : i + 1 < ch.length), ch[i] < ch[i + 1]) →
      (∀ (i : Nat) (hi : i + 1 < ch.length), nextDigest ch[i + 1] = pref[ch[i]]?) →
      nextDigest ch[0] = none →
      IsVarDescChain pref nextDigest ch.reverse := by
  intro ch
  refine List.reverseRecOn ch ?_ ?_
  · intro hLen; simp at hLen
  · intro init last ih _ hinc hstep hnone
    cases init using List.reverseRecOn with
    | nil =>
        simp only [List.nil_append, List.reverse_singleton, IsVarDescChain]
        simpa using hnone
    | append_singleton init' prev =>
        have hSub : IsVarDescChain pref nextDigest (init' ++ [prev]).reverse := by
          refine ih (by simp) ?_ ?_ ?_
          · intro i hi
            have h := hinc i (by simp at hi ⊢; omega)
            have hl1 : ((init' ++ [prev]) ++ [last])[i]'(by simp at hi ⊢; omega) = (init' ++ [prev])[i]'(by omega) :=
              List.getElem_append_left (by omega)
            have hl2 : ((init' ++ [prev]) ++ [last])[i + 1]'(by simp at hi ⊢; omega) = (init' ++ [prev])[i + 1]'hi :=
              List.getElem_append_left hi
            rwa [hl1, hl2] at h
          · intro i hi
            have h := hstep i (by simp at hi ⊢; omega)
            have hl1 : ((init' ++ [prev]) ++ [last])[i]'(by simp at hi ⊢; omega) = (init' ++ [prev])[i]'(by omega) :=
              List.getElem_append_left (by omega)
            have hl2 : ((init' ++ [prev]) ++ [last])[i + 1]'(by simp at hi ⊢; omega) = (init' ++ [prev])[i + 1]'hi :=
              List.getElem_append_left hi
            rwa [hl1, hl2] at h
          · have h := hnone
            have hl0 : ((init' ++ [prev]) ++ [last])[0]'(by simp) = (init' ++ [prev])[0]'(by simp) :=
              List.getElem_append_left (by simp)
            rwa [hl0] at h
        rw [List.reverse_append, List.reverse_singleton, List.singleton_append] at hSub ⊢
        rw [List.reverse_append, List.reverse_singleton, List.singleton_append]
        have hincL := hinc init'.length (by simp)
        have hstepL := hstep init'.length (by simp)
        have hgetPrev : ((init' ++ [prev]) ++ [last])[init'.length]'(by simp) = prev := by
          rw [List.getElem_append_left (by simp), List.getElem_append_right (le_refl _)]
          simp
        have hgetLast : ((init' ++ [prev]) ++ [last])[init'.length + 1]'(by simp) = last := by
          rw [List.getElem_append_right (by simp)]
          simp
        rw [hgetPrev, hgetLast] at hincL hstepL
        exact ⟨hincL, hstepL.symm, hSub⟩

lemma decodedSpartan_slot_lt_uSlot_of_strictInc {F : Type} {sX sY k : Nat}
    (df : DecodedSpartanFull F sX sY k)
    (j : Fin k) (hj : j.val + 1 < k)
    (hInc : listStrictlyInc (df.toStage4.slotsThroughU ⟨j.val + 1, hj⟩) = true)
    (m : Nat) (hm : m < sX + sY + k + 5 + (j.val + 1)) :
    df.toStage4.slotsThroughC.getD m 0 < df.uSlots ⟨j.val + 1, hj⟩ := by
  let j1 : Fin k := ⟨j.val + 1, hj⟩
  let sp := df.toStage4
  let L := sp.slotsThroughU j1
  have hWlen : sp.slotsThroughW.length = sX + sY + k + 5 := by
    simp only [sp, DecodedStage4.slotsThroughW, DecodedStage4.slotsThroughAlpha, DecodedSpartanFull.toStage4,
      ↓reduceIte, List.length_append, List.length_cons, List.length_nil, List.length_map, List.length_finRange]
    omega
  have hLlen : L.length = sX + sY + k + 5 + (j.val + 1) + 1 := by
    dsimp only [L, DecodedStage4.slotsThroughU]
    rw [List.length_append, hWlen, List.length_map, List.length_finRange]
    dsimp only [j1]; omega
  have hSplitC : sp.slotsThroughC = L ++
      (((List.finRange k).drop (j.val + 2)).map sp.uSlots ++ [sp.cSlot]) := by
    have hRangeSplit : (List.finRange k).map sp.uSlots =
        (List.finRange (j1.val + 1)).map (fun i => sp.uSlots ⟨i.val, by omega⟩) ++
        ((List.finRange k).drop (j.val + 2)).map sp.uSlots := by
      apply List.ext_getElem
      · simp [j1]; omega
      · intro idx h1 h2
        by_cases hlt : idx < j.val + 2
        · rw [List.getElem_append_left (by simp [j1]; omega)]; simp
        · rw [List.getElem_append_right (by simp [j1]; omega)]
          simp only [List.length_map, List.length_finRange, List.getElem_map, List.getElem_finRange,
            List.getElem_drop, j1]
          apply congrArg sp.uSlots; exact Fin.ext (by simp; omega)
    dsimp only [L, DecodedStage4.slotsThroughC, DecodedStage4.slotsThroughU]
    rw [hRangeSplit, List.append_assoc, List.append_assoc, ← List.append_assoc sp.slotsThroughW]
  have hmLtL : m < L.length := by omega
  have hLastLtL : sX + sY + k + 5 + (j.val + 1) < L.length := by omega
  have hLt := listStrictlyInc_getElem_lt L hInc hmLtL hLastLtL hm
  have hGm : sp.slotsThroughC.getD m 0 = L[m]'hmLtL := by
    rw [hSplitC, list_getD_append_left _ _ _ _ hmLtL, List.getD_eq_getElem?_getD,
      List.getElem?_eq_getElem hmLtL, Option.getD_some]
  have hGlast : L[sX + sY + k + 5 + (j.val + 1)]'hLastLtL = df.uSlots j1 := by
    have h1 : sp.slotsThroughC.getD (sX + sY + k + 5 + (j.val + 1)) 0 =
        L[sX + sY + k + 5 + (j.val + 1)]'hLastLtL := by
      rw [hSplitC, list_getD_append_left _ _ _ _ hLastLtL, List.getD_eq_getElem?_getD,
        List.getElem?_eq_getElem hLastLtL, Option.getD_some]
    rw [← h1]
    exact (decodedSpartan_slotsThroughC_getD_key df).2.2.2.1 j1
  rw [hGm, ← hGlast]
  exact hLt

end SpartanAux

/-- For ANY ratchet index `idx` of an accepting Spartan trace, the query born at `slotsThroughC[idx]`
in `runPrefix (ω.take slot)` is NOT an expand query (`!isExpandQuery q = true`). -/
lemma spartan_runPrefix_not_expand
    {F Comm Jac CK StdInst RelInst G : Type}
    [FieldModel F] [TranscriptField F] [AddCommGroup G]
    [C : LawfulCommitmentCurve F Comm Jac CK StdInst RelInst G]
    {trOps : ROTranscriptOps F Comm}
    {hOps : LawfulROTranscriptOps F Comm C.ipaOps.affineIsOnCurve trOps}
    {shape : R1CSShape F} {ck : CK}
    {detProver : OracleComp Sha256ROSpec (ROTranscript × RelInst × RelaxedR1CSSNARK Comm F)}
    {ω : List Digest32} {v : Stage4View (F × Array F × RelaxedR1CSSNARK Unit F)}
    (td : SpartanTraceData (C := C) hOps shape ck detProver ω v)
    (idx : Fin (spartanNumRatchets shape))
    (hlt : td.df.toStage4.slotsThroughC.getD idx.val 0 < ω.length)
    {q : ByteArray}
    {k' : Digest32 → OracleComp Sha256ROSpec (Option (RelInst × (F × Array F × RelaxedR1CSSNARK Unit F) × List ByteArray))}
    {c' : Sha256ROSpec.QueryCache} {b' : ByteArray → Option Nat} {r' : Array Digest32}
    (hRP : runPrefix (ω.take (td.df.toStage4.slotsThroughC.getD idx.val 0))
      (spartanProgDet (C := C) trOps shape ck detProver) ∅ (fun _ => none) #[] =
      Sum.inr ⟨q, k', c', b', r'⟩) :
    (!isExpandQuery q) = true := by
  set slot := td.df.toStage4.slotsThroughC.getD idx.val 0
  set progDet := spartanProgDet (C := C) trOps shape ck detProver
  have hTakeLen : (ω.take slot).length = slot := List.length_take_of_le (Nat.le_of_lt hlt)
  have heq := detEval_eq_runPrefix (ω.take slot) (ω.drop slot) progDet ∅ (fun _ => none) #[] (Nat.zero_le _)
  rw [List.take_append_drop, hRP] at heq
  dsimp only at heq
  rcases heq with ⟨hc'q, hr'Sz, hDetEq⟩
  have hslotEq : r'.size = slot := hr'Sz.trans hTakeLen
  have hinvPre : SpartanAux.DetStateInv ω c' b' r' := by
    have h0 := SpartanAux.runPrefix_detStateInv
      (ω.take slot) (ω.drop slot) progDet ∅ (fun _ => none) #[]
      (SpartanAux.detStateInv_empty (ω.take slot ++ ω.drop slot)) (Nat.zero_le _)
    rw [List.take_append_drop, hRP] at h0
    exact h0
  have hbq : (detEval (fun _ d => d) default ω progDet ∅ (fun _ => none) #[]).2.2.1 q = some slot := by
    rw [hDetEq, detEval_query_bind, hc'q]
    dsimp only
    have hst := SpartanAux.detEval_state_inv ω (k' (ω.getD r'.size default))
      (c'.cacheQuery q (ω.getD r'.size default)) (Function.update b' q (some r'.size))
      (r'.push (ω.getD r'.size default)) (SpartanAux.detStateInv_step ω hinvPre hc'q)
    rw [← hslotEq]
    exact hst.2.2.1 q r'.size (by simp)
  have hbIdx := td.hRatchetBirth idx
  have hqEq : q = td.ratchetQs.getD idx.val ByteArray.empty :=
    detEval_birth_unique_agree (fun _ d => d) default ω ω slot (fun _ _ => rfl)
      progDet ∅ (fun _ => none) #[] (Nat.zero_le _) (fun _ _ h => by cases h) _ _ hbq hbIdx.1
  rw [hqEq]
  exact hbIdx.2.2

/-- Full Stage-4 trace & seed-decided summary for `spartanProgDet` (supplies every field of
`Stage4TraceHyp.hTrace` and `Stage4AlphaHyp.hTraceA`). -/
lemma spartan_trace_seed_decided
    {F Comm Jac CK StdInst RelInst G : Type}
    [FieldModel F] [TranscriptField F] [AddCommGroup G]
    [C : LawfulCommitmentCurve F Comm Jac CK StdInst RelInst G]
    {trOps : ROTranscriptOps F Comm}
    (hOps : LawfulROTranscriptOps F Comm C.ipaOps.affineIsOnCurve trOps)
    (shape : R1CSShape F) (ck : CK) {Q : Nat}
    (detProver : OracleComp Sha256ROSpec (ROTranscript × RelInst × RelaxedR1CSSNARK Comm F))
    (hQ : detProver.IsTotalQueryBound Q)
    (ω : List Digest32) (v : Stage4View (F × Array F × RelaxedR1CSSNARK Unit F))
    (hLen : ω.length = Q + spartanVerifQueryBound shape)
    (hRun : runView (spartanProgDet (C := C) trOps shape ck detProver) ω = some v) :
    let progDet := spartanProgDet (C := C) trOps shape ck detProver
    let cFinal := (detEval (fun _ d => d) default ω progDet ∅ (fun _ => none) #[]).2.1
    ∃ sp : DecodedStage4 F shape.numRoundsK,
      spartanDecodeStage4 hOps.modLimbs hOps.ofCanonical hOps.fallbackZero hOps.fallbackOne shape v = some sp ∧
      sp.hasAlpha = true ∧
      sp.rU.size = shape.numRoundsK ∧ sp.w ≠ 0 ∧ (∀ j : Fin shape.numRoundsK, sp.us j ≠ 0) ∧
      sp.alphaSlot < v.2.2.length ∧ sp.wSlot < v.2.2.length ∧
      (∀ j : Fin shape.numRoundsK, sp.uSlots j < v.2.2.length) ∧ sp.cSlot < v.2.2.length ∧
      (sp.alpha = spartanDecodeSeed hOps.modLimbs hOps.ofCanonical hOps.fallbackZero false cFinal (ω.getD sp.alphaSlot default) ∧
        spartanSeedDecided hOps.modLimbs false cFinal (ω.getD sp.alphaSlot default) = true ∧
        ∀ q k' c' b' r',
          runPrefix (ω.take sp.alphaSlot) progDet ∅ (fun _ => none) #[] = Sum.inr ⟨q, k', c', b', r'⟩ →
          (!isExpandQuery q) = true) ∧
      (sp.w = spartanDecodeSeed hOps.modLimbs hOps.ofCanonical hOps.fallbackOne true cFinal (ω.getD sp.wSlot default) ∧
        spartanSeedDecided hOps.modLimbs true cFinal (ω.getD sp.wSlot default) = true ∧
        ∀ q k' c' b' r',
          runPrefix (ω.take sp.wSlot) progDet ∅ (fun _ => none) #[] = Sum.inr ⟨q, k', c', b', r'⟩ →
          (!isExpandQuery q) = true) ∧
      (∀ j : Fin shape.numRoundsK,
        sp.us j = spartanDecodeSeed hOps.modLimbs hOps.ofCanonical hOps.fallbackOne true cFinal (ω.getD (sp.uSlots j) default) ∧
        spartanSeedDecided hOps.modLimbs true cFinal (ω.getD (sp.uSlots j) default) = true ∧
        ∀ q k' c' b' r',
          runPrefix (ω.take (sp.uSlots j)) progDet ∅ (fun _ => none) #[] = Sum.inr ⟨q, k', c', b', r'⟩ →
          (!isExpandQuery q) = true) ∧
      (sp.c = spartanDecodeSeed hOps.modLimbs hOps.ofCanonical hOps.fallbackZero false cFinal (ω.getD sp.cSlot default) ∧
        spartanSeedDecided hOps.modLimbs false cFinal (ω.getD sp.cSlot default) = true ∧
        ∀ q k' c' b' r',
          runPrefix (ω.take sp.cSlot) progDet ∅ (fun _ => none) #[] = Sum.inr ⟨q, k', c', b', r'⟩ →
          (!isExpandQuery q) = true) := by
  intro progDet cFinal
  have td := Classical.choice (spartan_trace_spec hOps shape ck detProver ω v hRun)
  have hKeys := SpartanAux.decodedSpartan_slotsThroughC_getD_key td.df
  have hLenAns : v.2.2.length =
      (detEval (fun _ d => d) default ω progDet ∅ (fun _ => none) #[]).2.2.2.size := by
    rw [td.hViewAns, Array.length_toList]
  have hSzLe : (detEval (fun _ d => d) default ω progDet ∅ (fun _ => none) #[]).2.2.2.size ≤ ω.length := by
    rw [hLen]
    simpa using detEval_realized_size_le_of_isTotalQueryBound (fun _ d => d) default ω progDet
      (Q + spartanVerifQueryBound shape) (isTotalQueryBound_spartanProgDet hOps shape ck detProver hQ)
      ∅ (fun _ => none) #[]
  have hAlphaLt : td.df.alphaSlot < v.2.2.length := by
    rw [hLenAns, ← hKeys.2.1]; exact (td.hRatchetBirth ⟨_, by dsimp [spartanNumRatchets]; omega⟩).2.1
  have hWLt : td.df.wSlot < v.2.2.length := by
    rw [hLenAns, ← hKeys.2.2.1]; exact (td.hRatchetBirth ⟨_, by dsimp [spartanNumRatchets]; omega⟩).2.1
  have hULt : ∀ j : Fin shape.numRoundsK, td.df.uSlots j < v.2.2.length := fun j => by
    rw [hLenAns, ← hKeys.2.2.2.1 j]
    exact (td.hRatchetBirth ⟨_, by dsimp [spartanNumRatchets]; have := j.isLt; omega⟩).2.1
  have hCLt : td.df.cSlot < v.2.2.length := by
    rw [hLenAns, ← hKeys.2.2.2.2]; exact (td.hRatchetBirth ⟨_, by dsimp [spartanNumRatchets]; omega⟩).2.1
  refine ⟨td.df.toStage4, by simp [spartanDecodeStage4, td.hDecodeFull], rfl,
    td.hRUSz, td.hw_nz, td.hus_nz, hAlphaLt, hWLt, hULt, hCLt, ?_, ?_, ?_, ?_⟩
  · refine ⟨td.hEvalAlpha.trans (SpartanAux.evalExpandDigest_zero_eq_spartanDecodeSeed ..),
      td.hDecAlpha, fun q k' c' b' r' hRP => ?_⟩
    exact spartan_runPrefix_not_expand td
      ⟨shape.numRoundsX + shape.numRoundsY + shape.numRoundsK + 3, by dsimp [spartanNumRatchets]; omega⟩
      (by rw [hKeys.2.1]; omega) (by rw [hKeys.2.1]; exact hRP)
  · refine ⟨td.hEvalW.trans (SpartanAux.evalExpandDigest_zero_eq_spartanDecodeSeed ..),
      td.hDecW, fun q k' c' b' r' hRP => ?_⟩
    exact spartan_runPrefix_not_expand td
      ⟨shape.numRoundsX + shape.numRoundsY + shape.numRoundsK + 4, by dsimp [spartanNumRatchets]; omega⟩
      (by rw [hKeys.2.2.1]; omega) (by rw [hKeys.2.2.1]; exact hRP)
  · intro j
    refine ⟨(td.hEvalU j).trans (SpartanAux.evalExpandDigest_zero_eq_spartanDecodeSeed ..),
      td.hDecU j, fun q k' c' b' r' hRP => ?_⟩
    exact spartan_runPrefix_not_expand td
      ⟨shape.numRoundsX + shape.numRoundsY + shape.numRoundsK + 5 + j.val, by dsimp [spartanNumRatchets]; have := j.isLt; omega⟩
      (by rw [hKeys.2.2.2.1 j]; have := hULt j; omega) (by rw [hKeys.2.2.2.1 j]; exact hRP)
  · refine ⟨td.hEvalC.trans (SpartanAux.evalExpandDigest_zero_eq_spartanDecodeSeed ..),
      td.hDecC, fun q k' c' b' r' hRP => ?_⟩
    exact spartan_runPrefix_not_expand td
      ⟨shape.numRoundsX + shape.numRoundsY + 2 * shape.numRoundsK + 5, by dsimp [spartanNumRatchets]; omega⟩
      (by rw [hKeys.2.2.2.2]; omega) (by rw [hKeys.2.2.2.2]; exact hRP)

/-- `Stage4TraceHyp.hWFixed` for `spartanProgDet`: two accepting runs sharing prefix `pref` of
length `b` with `stage4OkW ... b = true` have identical `rU` and `wU + alpha * eU`. -/
lemma spartan_wFixed
    {F Comm Jac CK StdInst RelInst G : Type}
    [FieldModel F] [TranscriptField F] [AddCommGroup G]
    [C : LawfulCommitmentCurve F Comm Jac CK StdInst RelInst G]
    {trOps : ROTranscriptOps F Comm}
    (hOps : LawfulROTranscriptOps F Comm C.ipaOps.affineIsOnCurve trOps)
    (shape : R1CSShape F) (ck : CK)
    (detProver : OracleComp Sha256ROSpec (ROTranscript × RelInst × RelaxedR1CSSNARK Comm F))
    (b : Nat) (pref tail1 tail2 : List Digest32)
    (v1 v2 : Stage4View (F × Array F × RelaxedR1CSSNARK Unit F))
    (sp1 sp2 : DecodedStage4 F shape.numRoundsK)
    (hPrefLen : pref.length = b)
    (hRun1 : runView (spartanProgDet (C := C) trOps shape ck detProver) (pref ++ tail1) = some v1)
    (hOk1 : stage4OkW (spartanDecodeStage4 hOps.modLimbs hOps.ofCanonical hOps.fallbackZero hOps.fallbackOne shape) b v1 = true)
    (hDec1 : spartanDecodeStage4 hOps.modLimbs hOps.ofCanonical hOps.fallbackZero hOps.fallbackOne shape v1 = some sp1)
    (hRun2 : runView (spartanProgDet (C := C) trOps shape ck detProver) (pref ++ tail2) = some v2)
    (hOk2 : stage4OkW (spartanDecodeStage4 hOps.modLimbs hOps.ofCanonical hOps.fallbackZero hOps.fallbackOne shape) b v2 = true)
    (hDec2 : spartanDecodeStage4 hOps.modLimbs hOps.ofCanonical hOps.fallbackZero hOps.fallbackOne shape v2 = some sp2) :
    sp1.rU = sp2.rU ∧ sp1.wU + sp1.alpha * sp1.eU = sp2.wU + sp2.alpha * sp2.eU := by
  have td1 := Classical.choice (spartan_trace_spec hOps shape ck detProver (pref ++ tail1) v1 hRun1)
  have td2 := Classical.choice (spartan_trace_spec hOps shape ck detProver (pref ++ tail2) v2 hRun2)
  have hsp1 : sp1 = td1.df.toStage4 := Option.some.inj (hDec1.symm.trans (by simp [spartanDecodeStage4, td1.hDecodeFull]))
  have hsp2 : sp2 = td2.df.toStage4 := Option.some.inj (hDec2.symm.trans (by simp [spartanDecodeStage4, td2.hDecodeFull]))
  subst hsp1; subst hsp2
  dsimp only [stage4OkW] at hOk1 hOk2
  rw [hDec1] at hOk1; rw [hDec2] at hOk2
  simp only [Bool.and_eq_true, beq_iff_eq] at hOk1 hOk2
  have hw1 : td1.df.wSlot = b := hOk1.1
  have hw2 : td2.df.wSlot = b := hOk2.1
  have hKeys1 := SpartanAux.decodedSpartan_slotsThroughC_getD_key td1.df
  have hKeys2 := SpartanAux.decodedSpartan_slotsThroughC_getD_key td2.df
  have hAgree : ∀ i < b, (pref ++ tail1).getD i default = (pref ++ tail2).getD i default := fun i hi => by
    have hi' : i < pref.length := by omega
    simp [List.getD_eq_getElem?_getD, List.getElem?_append_left hi']
  have hqEq := SpartanAux.spartan_trace_ratchet_eq_of_slot_agree td1 td2
    ⟨shape.numRoundsX + shape.numRoundsY + shape.numRoundsK + 4, by dsimp [spartanNumRatchets]; omega⟩
    hAgree (hKeys1.2.2.1.trans hw1) (hKeys2.2.2.1.trans hw2)
  obtain ⟨pre1, hq1⟩ := td1.hQW
  obtain ⟨pre2, hq2⟩ := td2.hQW
  rw [hq1, hq2] at hqEq
  have hc1 := CommitmentModel.combineCommitments_spec (C := C)
    (C.rnifsOps.instCommW td1.U) (C.rnifsOps.instCommE td1.U) td1.df.alpha td1.hCommW_on td1.hCommE_on
  have hc2 := CommitmentModel.combineCommitments_spec (C := C)
    (C.rnifsOps.instCommW td2.U) (C.rnifsOps.instCommE td2.U) td2.df.alpha td2.hCommW_on td2.hCommE_on
  have hInj := SpartanAux.spartan_qW_inj hOps pre1 pre2 td1.uIpa td2.uIpa _ _ td1.df.rU td2.df.rU
    (td1.prf.wU + td1.df.alpha * td1.prf.eU) (td2.prf.wU + td2.df.alpha * td2.prf.eU)
    (td1.hRUSz.trans td2.hRUSz.symm) hc1.1 hc2.1 hqEq
  obtain ⟨_, _, hwU1, heU1⟩ := SpartanAux.spartanDecodeFull_fields hOps.modLimbs hOps.ofCanonical
    hOps.fallbackZero hOps.fallbackOne _ _ _ _ td1.df td1.hDecodeFull
  obtain ⟨_, _, hwU2, heU2⟩ := SpartanAux.spartanDecodeFull_fields hOps.modLimbs hOps.ofCanonical
    hOps.fallbackZero hOps.fallbackOne _ _ _ _ td2.df td2.hDecodeFull
  rw [td1.hViewProj] at hwU1 heU1; rw [td2.hViewProj] at hwU2 heU2
  dsimp only [spartanEraseSNARK] at hwU1 heU1 hwU2 heU2
  exact ⟨hInj.2.1, by simpa only [DecodedSpartanFull.toStage4, hwU1, heU1, hwU2, heU2] using hInj.2.2⟩

/-- `Stage4TraceHyp.hVerifOrderU` for `spartanProgDet`: at any verifier-phase IPA round `j + 1`,
`cPre0` at `runPrefix (ω.take (uSlots (j + 1)))` already decides `uSlots j`. -/
lemma spartan_verifOrderU_decided
    {F Comm Jac CK StdInst RelInst G : Type}
    [FieldModel F] [TranscriptField F] [AddCommGroup G]
    [C : LawfulCommitmentCurve F Comm Jac CK StdInst RelInst G]
    {trOps : ROTranscriptOps F Comm}
    (hOps : LawfulROTranscriptOps F Comm C.ipaOps.affineIsOnCurve trOps)
    (shape : R1CSShape F) (ck : CK) {Q : Nat}
    (detProver : OracleComp Sha256ROSpec (ROTranscript × RelInst × RelaxedR1CSSNARK Comm F))
    (hQ : detProver.IsTotalQueryBound Q)
    (ω : List Digest32) (v : Stage4View (F × Array F × RelaxedR1CSSNARK Unit F))
    (sp : DecodedStage4 F shape.numRoundsK)
    (j : Fin shape.numRoundsK) (hj : j.val + 1 < shape.numRoundsK)
    (hLen : ω.length = Q + spartanVerifQueryBound shape)
    (hRun : runView (spartanProgDet (C := C) trOps shape ck detProver) ω = some v)
    (hDec : spartanDecodeStage4 hOps.modLimbs hOps.ofCanonical hOps.fallbackZero hOps.fallbackOne shape v = some sp)
    (hInc : listStrictlyInc (sp.slotsThroughU ⟨j.val + 1, hj⟩) = true)
    (hqp : (detEval (fun _ d => d) default ω detProver ∅ (fun _ => none) #[]).2.2.2.size ≤
      sp.uSlots ⟨j.val + 1, hj⟩)
    {q : ByteArray}
    {k' : Digest32 → OracleComp Sha256ROSpec (Option (RelInst × (F × Array F × RelaxedR1CSSNARK Unit F) × List ByteArray))}
    {cPre0 : Sha256ROSpec.QueryCache} {bPre0 : ByteArray → Option Nat} {rPre0 : Array Digest32}
    (hRP : runPrefix (ω.take (sp.uSlots ⟨j.val + 1, hj⟩))
      (spartanProgDet (C := C) trOps shape ck detProver) ∅ (fun _ => none) #[] =
      Sum.inr ⟨q, k', cPre0, bPre0, rPre0⟩) :
    spartanSeedDecided hOps.modLimbs true cPre0 (ω.getD (sp.uSlots j) default) = true := by
  set progDet := spartanProgDet (C := C) trOps shape ck detProver
  have td := Classical.choice (spartan_trace_spec hOps shape ck detProver ω v hRun)
  have hsp : sp = td.df.toStage4 := Option.some.inj (hDec.symm.trans (by simp [spartanDecodeStage4, td.hDecodeFull]))
  subst hsp
  set idxNext : Nat := shape.numRoundsX + shape.numRoundsY + shape.numRoundsK + 5 + (j.val + 1)
  set j1 : Fin shape.numRoundsK := ⟨j.val + 1, hj⟩
  set b_next := td.df.uSlots j1
  set qNext := td.ratchetQs.getD idxNext ByteArray.empty
  obtain ⟨prefF, sufF, hForkSplit, hPrefFilt, hDecU⟩ := td.hUExpandBeforeNext j hj
  have hKeys := SpartanAux.decodedSpartan_slotsThroughC_getD_key td.df
  have hSlotNext : td.df.toStage4.slotsThroughC.getD idxNext 0 = b_next := hKeys.2.2.2.1 j1
  have hbNext : (detEval (fun _ d => d) default ω progDet ∅ (fun _ => none) #[]).2.2.1 qNext = some b_next := by
    have hb := (td.hRatchetBirth ⟨idxNext, by dsimp [spartanNumRatchets, idxNext]; omega⟩).1
    simpa only [hSlotNext] using hb
  have hbNextLt : b_next < ω.length := by
    have hlt : b_next < (detEval (fun _ d => d) default ω progDet ∅ (fun _ => none) #[]).2.2.2.size := by
      have h0 := (td.hRatchetBirth ⟨idxNext, by dsimp [spartanNumRatchets, idxNext]; omega⟩).2.1
      simpa only [hSlotNext] using h0
    have hSzLe : (detEval (fun _ d => d) default ω progDet ∅ (fun _ => none) #[]).2.2.2.size ≤ ω.length := by
      rw [hLen]
      simpa using detEval_realized_size_le_of_isTotalQueryBound (fun _ d => d) default ω progDet
        (Q + spartanVerifQueryBound shape) (isTotalQueryBound_spartanProgDet hOps shape ck detProver hQ)
        ∅ (fun _ => none) #[]
    omega
  -- Split `detEval` of `progDet` into `detProver` followed by `withForkLog (romVerifySpartan ...)`
  have hDetBind := detEval_bind (fun _ d => d) default ω detProver
    (spartanVerifDet (C := C) trOps shape ck) ∅ (fun _ => none) #[]
  have hstP := SpartanAux.detEval_state_inv ω detProver ∅ (fun _ => none) #[]
    (SpartanAux.detStateInv_empty ω)
  generalize hrP : detEval (fun _ d => d) default ω detProver ∅ (fun _ => none) #[] = rP at hDetBind hstP hqp
  dsimp only at hDetBind hstP
  have hP1 : rP.1 = (td.trInit, td.U, td.prf) := by rw [← hrP]; exact td.hProver
  rw [hP1] at hDetBind
  dsimp only [spartanVerifDet] at hDetBind
  conv_rhs at hDetBind => rw [detEval_bind]; dsimp only; rw [detEval_pure]
  set verRaw := romVerifySpartan C.spartanOps trOps C.side C.deriveU? C.ckH
    C.commitChecked shape ck td.trInit td.U td.prf
  generalize hrVer : detEval (fun _ d => d) default ω (withForkLog verRaw) rP.2.1 rP.2.2.1 rP.2.2.2 = rVer at hDetBind
  have hVerState : (detEval (fun _ d => d) default ω progDet ∅ (fun _ => none) #[]).2 = rVer.2 := by
    have hFull : detEval (fun _ d => d) default ω progDet ∅ (fun _ => none) #[] =
        ((if rVer.1.1.isOk then some (td.U, (C.rnifsOps.instU td.U, C.rnifsOps.instX td.U,
          spartanEraseSNARK td.prf), rVer.1.2) else none), rVer.2) := hDetBind
    rw [hFull]
  have hForkEq : rVer.1.2 = td.forkQs := by
    have hOut := td.hOut
    rw [show detEval (fun _ d => d) default ω progDet ∅ (fun _ => none) #[] =
        ((if rVer.1.1.isOk then some (td.U, (C.rnifsOps.instU td.U, C.rnifsOps.instX td.U,
          spartanEraseSNARK td.prf), rVer.1.2) else none), rVer.2) from hDetBind] at hOut
    dsimp only at hOut
    split_ifs at hOut
    · simp only [Option.some.injEq, Prod.mk.injEq] at hOut
      exact hOut.2.2
  -- `qNext` was NOT cached during `detProver` (since its birth `b_next ≥ rP.2.2.2.size`)
  have hNotCachedP : rP.2.1 qNext = none := by
    by_contra hne
    have hbn : rP.2.2.1 qNext ≠ none := fun h => hne ((hstP.1.cbInv qNext).1.mpr h)
    cases hbp : rP.2.2.1 qNext with
    | none => exact absurd hbp hbn
    | some tp =>
        have htpLt : tp < rP.2.2.2.size := hstP.1.birth_lt qNext tp hbp
        have hstV := SpartanAux.detEval_state_inv ω (withForkLog verRaw) rP.2.1 rP.2.2.1 rP.2.2.2 hstP.1
        rw [hrVer] at hstV
        have hbf := hstV.2.2.1 qNext tp hbp
        have hVerB : (detEval (fun _ d => d) default ω progDet ∅ (fun _ => none) #[]).2.2.1 = rVer.2.2.1 :=
          congrArg (fun x => x.2.1) hVerState
        rw [hVerB] at hbNext
        have heq : tp = b_next := Option.some.inj (hbf.symm.trans hbNext)
        have hqp' : rP.2.2.2.size ≤ b_next := hqp
        omega
  -- `qNext` does NOT appear in `prefF` (since `slotsThroughU j1` is strictly increasing)
  have hNotMemPref : qNext ∉ prefF := by
    intro hmem
    have hneExp : (!isExpandQuery qNext) = true :=
      (td.hRatchetBirth ⟨idxNext, by dsimp [spartanNumRatchets, idxNext]; omega⟩).2.2
    have hInFilt : qNext ∈ prefF.filter (fun q => !isExpandQuery q) :=
      List.mem_filter.mpr ⟨hmem, hneExp⟩
    rw [hPrefFilt] at hInFilt
    obtain ⟨m, hmLt, hmEq⟩ := List.getElem_of_mem hInFilt
    rw [List.length_take] at hmLt
    have hmLtIdx : m < idxNext := by omega
    have hmLtRat : m < td.ratchetQs.length := by rw [td.hRatchetLen]; dsimp [spartanNumRatchets, idxNext] at *; omega
    rw [List.getElem_take] at hmEq
    have hqMEq : td.ratchetQs.getD m ByteArray.empty = qNext := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hmLtRat, Option.getD_some]; exact hmEq
    have hbM := (td.hRatchetBirth ⟨m, by rw [← td.hRatchetLen]; exact hmLtRat⟩).1
    rw [hqMEq] at hbM
    have hSlotEq : td.df.toStage4.slotsThroughC.getD m 0 = b_next := Option.some.inj (hbM.symm.trans hbNext)
    have hLt := SpartanAux.decodedSpartan_slot_lt_uSlot_of_strictInc td.df j hj hInc m hmLtIdx
    exact Nat.ne_of_lt hLt hSlotEq
  -- Every `q1 ∈ prefF` has birth `< b_next`, hence agrees between `cPre0` and `cFinal`!
  refine hDecU cPre0 fun q1 hq1 => ?_
  have hLt := SpartanAux.detEval_withForkLog_birth_lt_of_prefix ω verRaw
    rP.2.1 rP.2.2.1 rP.2.2.2 hstP.1 prefF sufF qNext (by rw [hrVer, hForkEq]; exact hForkSplit)
    hNotCachedP hNotMemPref q1 hq1
  rw [hrVer] at hLt
  obtain ⟨t1, t2, ht1, ht2, h12⟩ := hLt
  have hVerB : (detEval (fun _ d => d) default ω progDet ∅ (fun _ => none) #[]).2.2.1 = rVer.2.2.1 :=
    congrArg (fun x => x.2.1) hVerState
  have ht2Eq : t2 = b_next := Option.some.inj (ht2.symm.trans (hVerB ▸ hbNext))
  have ht1Full : (detEval (fun _ d => d) default (ω.take b_next ++ ω.drop b_next) progDet ∅ (fun _ => none) #[]).2.2.1 q1 = some t1 := by
    rw [List.take_append_drop, hVerB]; exact ht1
  have hTakeLen : (ω.take b_next).length = b_next := List.length_take_of_le (Nat.le_of_lt hbNextLt)
  have hc := SpartanAux.runPrefix_cache_of_birth_lt (ω.take b_next) (ω.drop b_next) progDet hRP
    q1 t1 ht1Full (by omega)
  rwa [List.take_append_drop] at hc

/-- `Stage4TraceHyp.hKeyAllU` for `spartanProgDet`: combined multiplicity bound `2 ^ listDupCount pref`
across all `j : Fin shape.numRoundsK` simultaneously. -/
lemma spartan_keyMultiplicityBound_allU
    {F Comm Jac CK StdInst RelInst G : Type}
    [FieldModel F] [TranscriptField F] [AddCommGroup G]
    [C : LawfulCommitmentCurve F Comm Jac CK StdInst RelInst G]
    {trOps : ROTranscriptOps F Comm}
    (hOps : LawfulROTranscriptOps F Comm C.ipaOps.affineIsOnCurve trOps)
    (shape : R1CSShape F) (ck : CK)
    (detProver : OracleComp Sha256ROSpec (ROTranscript × RelInst × RelaxedR1CSSNARK Comm F)) :
    KeyMultiplicityBound (spartanProgDet (C := C) trOps shape ck detProver)
      (fun ch v =>
        if h : 2 ≤ ch.length ∧ ch.length - 2 < shape.numRoundsK then
          stage4OkU (spartanDecodeStage4 hOps.modLimbs hOps.ofCanonical hOps.fallbackZero hOps.fallbackOne shape)
            ⟨ch.length - 2, h.2⟩ (ch.getLastD 0) ch v
        else false)
      (fun ch => ch.getLastD 0) (fun pref => 2 ^ listDupCount pref) := by
  classical
  set progDet := spartanProgDet (C := C) trOps shape ck detProver
  set okAll : List Nat → Stage4View (F × Array F × RelaxedR1CSSNARK Unit F) → Bool := fun ch v =>
    if h : 2 ≤ ch.length ∧ ch.length - 2 < shape.numRoundsK then
      stage4OkU (spartanDecodeStage4 hOps.modLimbs hOps.ofCanonical hOps.fallbackZero hOps.fallbackOne shape)
        ⟨ch.length - 2, h.2⟩ (ch.getLastD 0) ch v
    else false
  intro b pref hPrefLen
  by_cases hEx : ∃ (ch : List Nat) (tail : List Digest32) (v : Stage4View (F × Array F × RelaxedR1CSSNARK Unit F)),
      runView progDet (pref ++ tail) = some v ∧ okAll ch v = true ∧ ch.getLastD 0 = b
  · rcases hEx with ⟨ch0, tail0, v0, hr0, hok0, hlast0⟩
    have hq_unique : ∀ (t : Nat) (tail1 tail2 : List Digest32) (q1 q2 : ByteArray),
        t ≤ b →
        (detEval (fun _ d => d) default (pref ++ tail1) progDet ∅ (fun _ => none) #[]).2.2.1 q1 = some t →
        (detEval (fun _ d => d) default (pref ++ tail2) progDet ∅ (fun _ => none) #[]).2.2.1 q2 = some t →
        q1 = q2 := fun t tail1 tail2 q1 q2 ht hb1 hb2 =>
      detEval_birth_unique_agree (fun _ d => d) default (pref ++ tail1) (pref ++ tail2) t
        (fun s hs => by
          have hs' : s < pref.length := by omega
          simp [List.getD_eq_getElem?_getD, List.getElem?_append_left hs'])
        progDet ∅ (fun _ => none) #[] (Nat.zero_le _) (fun _ _ h => by cases h) q1 q2 hb1 hb2
    let nextDigest : Nat → Option Digest32 := fun t =>
      if h : ∃ (tail : List Digest32) (q : ByteArray),
          (detEval (fun _ d => d) default (pref ++ tail) progDet ∅ (fun _ => none) #[]).2.2.1 q = some t then
        let q := Classical.choose (Classical.choose_spec h)
        if isFirstRatchetQuery ["ipa_u_scale"] q then none else ratchetSeedOf q
      else none
    have hNextEq : ∀ (t : Nat) (tail : List Digest32) (q : ByteArray),
        t ≤ b →
        (detEval (fun _ d => d) default (pref ++ tail) progDet ∅ (fun _ => none) #[]).2.2.1 q = some t →
        nextDigest t = if isFirstRatchetQuery ["ipa_u_scale"] q then none else ratchetSeedOf q := fun t tail q ht hb => by
      have hex : ∃ (tl : List Digest32) (q' : ByteArray),
          (detEval (fun _ d => d) default (pref ++ tl) progDet ∅ (fun _ => none) #[]).2.2.1 q' = some t :=
        ⟨tail, q, hb⟩
      dsimp only [nextDigest]
      rw [dite_eq_left hex]
      have hspec := Classical.choose_spec (Classical.choose_spec hex)
      rw [hq_unique t _ tail _ q ht hspec hb]
    have hExtract : ∀ (tail : List Digest32) (ch : List Nat) (v : Stage4View (F × Array F × RelaxedR1CSSNARK Unit F)),
        runView progDet (pref ++ tail) = some v → okAll ch v = true → ch.getLastD 0 = b →
        ∃ d_top : Digest32,
          nextDigest b = some d_top ∧
          ch.reverse.tail.headD 0 < b ∧
          pref[ch.reverse.tail.headD 0]? = some d_top ∧
          SpartanAux.IsVarDescChain pref nextDigest ch.reverse.tail ∧
          ch = (b :: ch.reverse.tail).reverse := by
      intro tail ch v hr hok hlast
      dsimp only [okAll] at hok
      split_ifs at hok with hLenCond
      · let j : Fin shape.numRoundsK := ⟨ch.length - 2, hLenCond.2⟩
        have td := Classical.choice (spartan_trace_spec hOps shape ck detProver (pref ++ tail) v hr)
        dsimp only [stage4OkU] at hok
        rw [show spartanDecodeStage4 hOps.modLimbs hOps.ofCanonical hOps.fallbackZero hOps.fallbackOne shape v =
            some td.df.toStage4 by simp [spartanDecodeStage4, td.hDecodeFull]] at hok
        simp only [Bool.and_eq_true, beq_iff_eq] at hok
        obtain ⟨⟨_, hIncU⟩, hChEq⟩ := hok
        have hChLen : ch.length = j.val + 2 := by dsimp only [j]; omega
        -- Extract strictly increasing chain `ch = wSlot :: uSlots 0 :: ... :: uSlots j`
        have hIncCh : listStrictlyInc ch = true := by
          rw [← hChEq]
          have hSplit : td.df.toStage4.slotsThroughU j =
              td.df.toStage4.slotsThroughAlpha ++ td.df.toStage4.chainThroughU j := by
            simp [DecodedStage4.slotsThroughU, DecodedStage4.slotsThroughW, DecodedStage4.chainThroughU,
              List.append_assoc]
          rw [hSplit] at hIncU
          exact SpartanAux.listStrictlyInc_append_right _ _ hIncU
        have hInc : ∀ (i : Nat) (hi : i + 1 < ch.length), ch[i] < ch[i + 1] := fun i hi =>
          listStrictlyInc_getElem_lt ch hIncCh (by omega) hi (by omega)
        have hGetCh0 : ch[0]'(by omega) = td.df.wSlot := by
          have h := congrArg (fun l => l.getD 0 0) hChEq.symm
          rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega), Option.getD_some] at h
          exact h
        have hGetChSucc : ∀ (m : Nat) (hm : m < j.val + 1),
            ch[m + 1]'(by omega) = td.df.uSlots ⟨m, by omega⟩ := fun m hm => by
          have h := congrArg (fun l => l.getD (m + 1) 0) hChEq.symm
          rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega), Option.getD_some] at h
          rw [h]
          simp only [DecodedStage4.chainThroughU, List.getD_cons_succ]
          exact SpartanAux.list_getD_map_finRange (j.val + 1) _ m hm 0
        have hChNe : ch ≠ [] := by intro h; rw [h] at hChLen; simp at hChLen
        have hLastCh : ch[j.val + 1]'(by omega) = b := by
          have h1 : ch.getLast hChNe = b := by
            rw [← hlast, List.getLastD_eq_getLast?, List.getLast?_eq_some_getLast hChNe]
            rfl
          rw [List.getLast_eq_getElem] at h1
          simpa [hChLen] using h1
        have hLeB : ∀ (i : Nat) (hi : i < ch.length), ch[i] ≤ b := fun i hi => by
          by_cases hEq : i = j.val + 1
          · subst hEq; exact le_of_eq hLastCh
          · exact Nat.le_of_lt (hLastCh ▸ listStrictlyInc_getElem_lt ch hIncCh hi (by omega) (by omega))
        have hLtB : ∀ (i : Nat) (hi : i < j.val + 1), ch[i] < b := fun i hi =>
          hLastCh ▸ listStrictlyInc_getElem_lt ch hIncCh (by omega) (by omega) (by omega)
        have hKeys := SpartanAux.decodedSpartan_slotsThroughC_getD_key td.df
        -- `nextDigest ch[0] = none` because `qW` has label `"ipa_u_scale"`!
        have hNext0 : nextDigest (ch[0]'(by omega)) = none := by
          rw [hGetCh0]
          set idxW := shape.numRoundsX + shape.numRoundsY + shape.numRoundsK + 4
          have hbW := (td.hRatchetBirth ⟨idxW, by dsimp [spartanNumRatchets, idxW]; omega⟩).1
          rw [hKeys.2.2.1] at hbW
          rw [hNextEq td.df.wSlot tail (td.ratchetQs.getD idxW ByteArray.empty)
            (hGetCh0 ▸ hLeB 0 (by omega)) hbW]
          obtain ⟨preW, hqW⟩ := td.hQW
          have hnotE : isExpandQuery (td.ratchetQs.getD idxW ByteArray.empty) = false := by
            have hne := (td.hRatchetBirth ⟨idxW, by dsimp [spartanNumRatchets, idxW]; omega⟩).2.2
            exact Bool.eq_false_iff.mpr fun ht => by rw [ht] at hne; cases hne
          have hFirstW : isFirstRatchetQuery ["ipa_u_scale"] (td.ratchetQs.getD idxW ByteArray.empty) = true := by
            rw [hqW] at hnotE ⊢
            exact isFirstRatchetQuery_of_mem (by simp) hnotE
          rw [hFirstW]; rfl
        -- `nextDigest ch[m + 1] = pref[ch[m]]?` because `qU m` has label `"ipa_round"` ≠ `"ipa_u_scale"`!
        have hNextStep : ∀ (m : Nat) (hm : m + 1 < ch.length),
            nextDigest (ch[m + 1]'hm) = pref[ch[m]'(by omega)]? := fun m hm => by
          have hmJ : m < j.val + 1 := by omega
          rw [hGetChSucc m hmJ]
          set idxUm := shape.numRoundsX + shape.numRoundsY + shape.numRoundsK + 5 + m
          have hbUm := (td.hRatchetBirth ⟨idxUm, by dsimp [spartanNumRatchets, idxUm]; omega⟩).1
          rw [hKeys.2.2.2.1 ⟨m, by omega⟩] at hbUm
          rw [hNextEq (td.df.uSlots ⟨m, by omega⟩) tail (td.ratchetQs.getD idxUm ByteArray.empty)
            (hGetChSucc m hmJ ▸ hLeB (m + 1) hm) hbUm]
          obtain ⟨preU, hqU⟩ := td.hQU ⟨m, by omega⟩
          have hNotFirst : isFirstRatchetQuery ["ipa_u_scale"] (td.ratchetQs.getD idxUm ByteArray.empty) = false := by
            rw [hqU]
            exact isFirstRatchetQuery_false_of_lastByte_ne (by decide) fun s hs => by
              simp only [List.mem_singleton] at hs; subst hs
              exact ⟨by decide, by decide⟩
          simp only [hNotFirst, Bool.false_eq_true, ↓reduceIte]
          have hStep := td.hRatchetStep (shape.numRoundsX + shape.numRoundsY + shape.numRoundsK + 4 + m)
            (by dsimp [spartanNumRatchets]; omega)
          have hIdxEq : shape.numRoundsX + shape.numRoundsY + shape.numRoundsK + 4 + m + 1 = idxUm := by
            dsimp only [idxUm]; omega
          rw [hIdxEq] at hStep
          have hPrevSlot : td.df.toStage4.slotsThroughC.getD
              (shape.numRoundsX + shape.numRoundsY + shape.numRoundsK + 4 + m) 0 = ch[m]'(by omega) := by
            cases m with
            | zero => rw [hGetCh0]; exact hKeys.2.2.1
            | succ m' =>
                rw [hGetChSucc m' (by omega)]
                have heq : shape.numRoundsX + shape.numRoundsY + shape.numRoundsK + 4 + (m' + 1) =
                    shape.numRoundsX + shape.numRoundsY + shape.numRoundsK + 5 + m' := by omega
                rw [heq]; exact hKeys.2.2.2.1 ⟨m', by omega⟩
          rw [hPrevSlot] at hStep
          rw [hStep]
          have hltPref : ch[m]'(by omega) < pref.length := by rw [hPrefLen]; exact hLtB m hmJ
          rw [List.getD_eq_getElem?_getD, List.getElem?_append_left hltPref, List.getElem?_eq_getElem hltPref]
          rfl
        have hRevHead : ch.reverse = b :: ch.reverse.tail := by
          have hsp : ch = ch.dropLast ++ [ch.getLast hChNe] := (List.dropLast_append_getLast hChNe).symm
          have hlast' : ch.getLast hChNe = b := by rw [List.getLast_eq_getElem]; simpa [hChLen] using hLastCh
          conv_lhs => rw [hsp, hlast', List.reverse_append]
          simp
        have hChRec : ch = (b :: ch.reverse.tail).reverse := by rw [← hRevHead, List.reverse_reverse]
        have hDropEq : ch.reverse.tail = ch.dropLast.reverse := by
          have hsp : ch = ch.dropLast ++ [ch.getLast hChNe] := (List.dropLast_append_getLast hChNe).symm
          conv_lhs => rw [hsp, List.reverse_append]; simp
        have hChainFull := SpartanAux.isVarDescChain_of_strictInc_chain pref nextDigest ch (by omega)
          hInc hNextStep hNext0
        rw [hRevHead] at hChainFull
        cases htl : ch.reverse.tail with
        | nil =>
            have hlen := congrArg List.length htl
            rw [hDropEq, List.length_reverse, List.length_dropLast, hChLen] at hlen
            simp at hlen
        | cons lo rest =>
            rw [htl] at hChainFull hChRec
            rcases hChainFull with ⟨hloLt, hloGet, hVar⟩
            have hloPref : lo < pref.length := by rw [hPrefLen]; exact hloLt
            refine ⟨pref[lo]'hloPref, ?_, ?_, ?_, hVar, hChRec⟩
            · rw [← hloGet, List.getElem?_eq_getElem hloPref]
            · simpa using hloLt
            · simp [List.getElem?_eq_getElem hloPref]
    -- Fix `d_top` from the witness `ch0, tail0, v0`
    obtain ⟨d_top, hd_top, _, _, _, _⟩ := hExtract tail0 ch0 v0 hr0 hok0 hlast0
    -- Every valid key `ch` satisfies `ch.reverse.tail` is a `IsVarDescChain` headed by `d_top`
    let goodChains : Set (List Nat) :=
      {l | l.headD 0 < b ∧ pref[l.headD 0]? = some d_top ∧ SpartanAux.IsVarDescChain pref nextDigest l}
    have hFin : goodChains.Finite := by
      have hSub : goodChains ⊆ {l | l.length ≤ b + 1 ∧ ∀ x ∈ l, x < b} := by
        intro l hl
        refine ⟨?_, fun x hx => lt_of_le_of_lt (SpartanAux.isVarDescChain_lt_head pref nextDigest hl.2.2 x hx) hl.1⟩
        have hlen : ∀ (k : List Nat), SpartanAux.IsVarDescChain pref nextDigest k → k.length ≤ k.headD 0 + 1 := by
          intro k
          induction k with
          | nil => intro h; exact False.elim h
          | cons a r ihk =>
              cases r with
              | nil => intro _; simp
              | cons c r2 =>
                  intro ⟨hca, _, hr⟩
                  have := ihk hr
                  simp only [List.length_cons, List.headD_cons] at this ⊢
                  omega
        have h1 := hlen l hl.2.2
        have h2 := hl.1
        omega
      refine Set.Finite.subset ?_ hSub
      have hU : {l : List Nat | l.length ≤ b + 1 ∧ ∀ x ∈ l, x < b} =
          ⋃ m ∈ Finset.range (b + 2),
            (fun v : Fin m → Fin b => (List.finRange m).map fun i => (v i).val) '' Set.univ := by
        ext l
        simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Finset.mem_range, Set.mem_image, Set.mem_univ, true_and]
        constructor
        · rintro ⟨hlen, hlt⟩
          refine ⟨l.length, by omega, fun i => ⟨l[i.val]'i.isLt, hlt _ (List.getElem_mem _)⟩, ?_⟩
          apply List.ext_getElem <;> simp
        · rintro ⟨m, hm, f, rfl⟩
          exact ⟨by simp; omega, fun x hx => by
            rcases List.mem_map.mp hx with ⟨i, _, rfl⟩; exact (f i).isLt⟩
      rw [hU]
      exact (Finset.finite_toSet _).biUnion fun _ _ => Set.toFinite _
    let S : Finset (List Nat) := hFin.toFinset
    have hSCard : S.card ≤ 2 ^ listDupCount pref :=
      SpartanAux.descChain_varLen_card_le b pref hPrefLen nextDigest d_top S fun l hl =>
        hFin.mem_toFinset.mp hl
    refine ⟨S.image (fun l => (b :: l).reverse), (Finset.card_image_le).trans hSCard, ?_⟩
    intro ch tail v hr hok hlast
    obtain ⟨d', hd', hlt', hget', hvar', hrec'⟩ := hExtract tail ch v hr hok hlast
    have hdEq : d' = d_top := Option.some.inj (hd'.symm.trans hd_top)
    subst hdEq
    exact Finset.mem_image.mpr ⟨ch.reverse.tail, hFin.mem_toFinset.mpr ⟨hlt', hget', hvar'⟩, hrec'.symm⟩
  · refine ⟨∅, by simp, fun ch tail v hr hok hlast => False.elim (hEx ⟨ch, tail, v, hr, hok, hlast⟩)⟩

/-! ### Section 6A: `spartan_forbHit_le` & 1-Copy Combined Martingale (`SpartanCombState`) -/

/-- Ratchet-only `forbHit` probability bound for `spartanProgDet`:
`Pr[forbHit = true] ≤ ((Q + spartanNumRatchets shape) * (Q + spartanNumRatchets shape - 1) / 2) / 2^256`. -/
theorem spartan_forbHit_le
    {F Comm Jac CK StdInst RelInst G : Type}
    [FieldModel F] [TranscriptField F] [AddCommGroup G]
    [C : LawfulCommitmentCurve F Comm Jac CK StdInst RelInst G]
    {trOps : ROTranscriptOps F Comm}
    (hOps : LawfulROTranscriptOps F Comm C.ipaOps.affineIsOnCurve trOps)
    (shape : R1CSShape F) (ck : CK) {Q : Nat}
    (detProver : OracleComp Sha256ROSpec (ROTranscript × RelInst × RelaxedR1CSSNARK Comm F))
    (hQ : detProver.IsTotalQueryBound Q) :
    Pr{let ω ← sampleList (Ans := Digest32) (Q + spartanVerifQueryBound shape)}[
        (ratchetTrackEval ["outer_tau"] ω
          (spartanProgDet (C := C) trOps shape ck detProver) {}).2.forbHit = true] ≤
      (((Q + spartanNumRatchets shape) * (Q + spartanNumRatchets shape - 1) / 2 : Nat) : ℝ≥0∞) /
        (2 ^ 256 : ℝ≥0∞) :=
  prEvent_ratchetTrackEval_proverVerif_forbHit_le ["outer_tau"] detProver
    (spartanVerifDet (C := C) trOps shape ck)
    Q (spartanVerifQueryBound shape) (spartanNumRatchets shape) hQ
    (isTotalQueryBound_spartanVerifDet hOps shape ck)
    (fun inp => isReachableVerifierBound_spartanVerifDet hOps shape ck inp ∅)

/-- Combined 1-copy tracking state separating ratchet forbidden seeds (`rForb`) from expand-query
seeds (`expSeeds`), so `|rForb| + |expSeeds|` grows by at most `1` per prover query and
`Pr[rForbHit] + Pr[rootExpHit]` pays only ONE copy of the SHA-256 birthday bound. -/
structure SpartanCombState where
  cache : Sha256ROSpec.QueryCache := ∅
  births : ByteArray → Option Nat := fun _ => none
  realized : Array Digest32 := #[]
  rForb : Finset Digest32 := ∅
  expSeeds : Finset Digest32 := ∅
  reachable : Finset Digest32 := ∅
  rForbHit : Bool := false
  rootExpHit : Bool := false

/-- Single fresh-query transition for `SpartanCombState`. -/
def spartanCombStep (q : ByteArray) (d : Digest32) (st : SpartanCombState) : SpartanCombState :=
  let hitR := !isExpandQuery q && decide (d ∈ st.rForb)
  let hitRoot := isFirstRatchetQuery ["outer_tau"] q && decide (d ∈ st.expSeeds)
  let isReach := !isExpandQuery q &&
    (isFirstRatchetQuery ["outer_tau"] q ||
      match ratchetSeedOf q with
      | some s => decide (s ∈ st.reachable)
      | none => false)
  let rForb' :=
    if isExpandQuery q then st.rForb
    else if isReach then insert d st.rForb
    else match ratchetSeedOf q with
      | some s => insert s st.rForb
      | none => st.rForb
  let expSeeds' :=
    match expandSeedOf q with
    | some (s, _) => insert s st.expSeeds
    | none => st.expSeeds
  let reachable' := if isReach then insert d st.reachable else st.reachable
  { cache := st.cache.cacheQuery q d
    births := Function.update st.births q (some st.realized.size)
    realized := st.realized.push d
    rForb := rForb'
    expSeeds := expSeeds'
    reachable := reachable'
    rForbHit := st.rForbHit || hitR
    rootExpHit := st.rootExpHit || hitRoot }

/-- Deterministic evaluation of an oracle computation with `SpartanCombState` tracking. -/
def spartanCombEval (tape : List Digest32) {α : Type}
    (oa : OracleComp Sha256ROSpec α) :
    SpartanCombState → α × SpartanCombState :=
  OracleComp.construct
    (fun x st => (x, st))
    (fun q _ rec st =>
      match st.cache q with
      | some v => rec v st
      | none =>
          let d := tape.getD st.realized.size default
          rec d (spartanCombStep q d st))
    oa

lemma spartanCombEval_pure (tape : List Digest32) {α : Type} (x : α) (st : SpartanCombState) :
    spartanCombEval tape (pure x) st = (x, st) := rfl

lemma spartanCombEval_query_bind (tape : List Digest32) {α : Type}
    (q : ByteArray) (k : Digest32 → OracleComp Sha256ROSpec α) (st : SpartanCombState) :
    spartanCombEval tape (liftM (Sha256ROSpec.query q) >>= k) st =
      match st.cache q with
      | some v => spartanCombEval tape (k v) st
      | none =>
          let d := tape.getD st.realized.size default
          spartanCombEval tape (k d) (spartanCombStep q d st) := by
  simp only [spartanCombEval, OracleComp.construct_query_bind]
  rfl

lemma spartanCombEval_bind (tape : List Digest32) {α β : Type}
    (oa : OracleComp Sha256ROSpec α) (k : α → OracleComp Sha256ROSpec β)
    (st : SpartanCombState) :
    spartanCombEval tape (oa >>= k) st =
      let res := spartanCombEval tape oa st
      spartanCombEval tape (k res.1) res.2 := by
  induction oa using OracleComp.inductionOn generalizing st with
  | pure x => rfl
  | query_bind q k0 ih =>
      rw [bind_assoc, spartanCombEval_query_bind, spartanCombEval_query_bind]
      cases hq : st.cache q with
      | some v => exact ih v st
      | none => exact ih _ _

lemma spartanCombEval_detEval (tape : List Digest32)
    {α : Type} (oa : OracleComp Sha256ROSpec α) (st : SpartanCombState) :
    let res := spartanCombEval tape oa st
    (res.1, res.2.cache, res.2.births, res.2.realized) =
      detEval (fun _ d => d) default tape oa st.cache st.births st.realized := by
  induction oa using OracleComp.inductionOn generalizing st with
  | pure x => rfl
  | query_bind q k ih =>
      rw [spartanCombEval_query_bind, detEval_query_bind]
      cases hq : st.cache q with
      | some v => exact ih v st
      | none => exact ih _ _

namespace SpartanAux

lemma outer_tau_lastByte :
    0 < "outer_tau".toUTF8.size ∧
      "outer_tau".toUTF8["outer_tau".toUTF8.size - 1]'(by decide) = 117 := by
  decide

lemma isFirstRatchetQuery_outer_tau_false_of_lastByte_ne {pref : ByteArray} {lbl : String}
    (hlbl : 0 < lbl.toUTF8.size)
    (hne : lbl.toUTF8[lbl.toUTF8.size - 1]'(by omega) ≠ 117) :
    isFirstRatchetQuery ["outer_tau"]
      (pref ++ encodeFramedHeaderBytes transcriptTagRatchet lbl) = false := by
  refine isFirstRatchetQuery_false_of_lastByte_ne hlbl fun s hs => ?_
  simp only [List.mem_singleton] at hs
  subst hs
  exact ⟨outer_tau_lastByte.1, fun h => hne (h.symm.trans outer_tau_lastByte.2)⟩

lemma byteArray_last_append {a b : ByteArray} (hb : 0 < b.size) :
    (a ++ b)[(a ++ b).size - 1]'(by rw [ByteArray.size_append]; omega) =
      b[b.size - 1]'(by omega) := by
  rw [ByteArray.getElem_append_right (by rw [ByteArray.size_append]; omega)]
  congr 1
  rw [ByteArray.size_append]
  omega

lemma nat_repr_lastByte_ne_117_of_lt10 {d : Nat} (hd : d < 10) :
    ∃ (hpos : 0 < (Nat.repr d).toUTF8.size),
      (Nat.repr d).toUTF8[(Nat.repr d).toUTF8.size - 1]'(by omega) ≠ 117 := by
  simp only [Nat.repr_of_lt hd, String.toUTF8, String.toByteArray_singleton, List.utf8Encode_singleton]
  have hchar : ∀ c : Char, c = '0' ∨ c = '1' ∨ c = '2' ∨ c = '3' ∨ c = '4' ∨
      c = '5' ∨ c = '6' ∨ c = '7' ∨ c = '8' ∨ c = '9' →
      ∃ (hpos : 0 < (String.utf8EncodeChar c).toByteArray.size),
        (String.utf8EncodeChar c).toByteArray[(String.utf8EncodeChar c).toByteArray.size - 1]'(by omega) ≠ 117 := by
    intro c hc
    rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact ⟨by decide, by decide +revert⟩
  refine hchar d.digitChar ?_
  interval_cases d
  · exact Or.inl (Nat.digitChar_eq_zero.mpr rfl)
  · exact Or.inr (Or.inl (Nat.digitChar_eq_one.mpr rfl))
  · exact Or.inr (Or.inr (Or.inl (Nat.digitChar_eq_two.mpr rfl)))
  · exact Or.inr (Or.inr (Or.inr (Or.inl (Nat.digitChar_eq_three.mpr rfl))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (Nat.digitChar_eq_four.mpr rfl)))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (Nat.digitChar_eq_five.mpr rfl))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (Nat.digitChar_eq_six.mpr rfl)))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (Nat.digitChar_eq_seven.mpr rfl))))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (Nat.digitChar_eq_eight.mpr rfl)))))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Nat.digitChar_eq_nine.mpr rfl)))))))))

lemma nat_repr_lastByte_ne_117 (n : Nat) :
    ∃ (hpos : 0 < (Nat.repr n).toUTF8.size),
      (Nat.repr n).toUTF8[(Nat.repr n).toUTF8.size - 1]'(by omega) ≠ 117 := by
  by_cases h10 : n < 10
  · exact nat_repr_lastByte_ne_117_of_lt10 h10
  · have hge : 10 ≤ n := Nat.le_of_not_lt h10
    have hmod : n % 10 < 10 := Nat.mod_lt n (by decide)
    obtain ⟨hpos, hne⟩ := nat_repr_lastByte_ne_117_of_lt10 hmod
    have hEq : n.repr.toUTF8 = (n / 10).repr.toUTF8 ++ (n % 10).repr.toUTF8 := by
      change n.repr.toByteArray = (n / 10).repr.toByteArray ++ (n % 10).repr.toByteArray
      rw [Nat.repr_eq_repr_append_repr hge, String.toByteArray_append]
    have hpos' : 0 < n.repr.toUTF8.size := by
      rw [hEq, ByteArray.size_append]; exact Nat.add_pos_right _ hpos
    refine ⟨hpos', ?_⟩
    have hcongr : ∀ {a b : ByteArray} {i : Nat} (ha : i < a.size) (hb : i < b.size),
        a = b → a[i]'ha = b[i]'hb := by rintro a _ i ha _ rfl; rfl
    have hsz : n.repr.toUTF8.size = ((n / 10).repr.toUTF8 ++ (n % 10).repr.toUTF8).size :=
      congrArg ByteArray.size hEq
    rw [hcongr (by omega) (by omega) hEq]
    have hidx : n.repr.toUTF8.size - 1 = ((n / 10).repr.toUTF8 ++ (n % 10).repr.toUTF8).size - 1 := by omega
    simp only [hidx]
    rw [byteArray_last_append hpos]
    exact hne

lemma isFirstRatchetQuery_outer_tau_false_roundLabel (pref : ByteArray) (lbl : String) (n : Nat) :
    isFirstRatchetQuery ["outer_tau"]
      (pref ++ encodeFramedHeaderBytes transcriptTagRatchet (Sumcheck.roundLabel lbl n)) = false := by
  have hrl : Sumcheck.roundLabel lbl n = lbl ++ "_" ++ Nat.repr n := by
    unfold Sumcheck.roundLabel
    simp [toString]
  rw [hrl]
  obtain ⟨hpos, hne⟩ := nat_repr_lastByte_ne_117 n
  have hutf : (lbl ++ "_" ++ Nat.repr n).toUTF8 = (lbl ++ "_").toUTF8 ++ (Nat.repr n).toUTF8 :=
    String.toByteArray_append
  have hsz : (lbl ++ "_" ++ Nat.repr n).toUTF8.size =
      (lbl ++ "_").toUTF8.size + (Nat.repr n).toUTF8.size := by
    rw [hutf, ByteArray.size_append]
  have hpos_all : 0 < (lbl ++ "_" ++ Nat.repr n).toUTF8.size := by omega
  refine isFirstRatchetQuery_outer_tau_false_of_lastByte_ne hpos_all ?_
  have hget : (lbl ++ "_" ++ Nat.repr n).toUTF8[(lbl ++ "_" ++ Nat.repr n).toUTF8.size - 1]'(by omega) =
      (Nat.repr n).toUTF8[(Nat.repr n).toUTF8.size - 1]'(by omega) := by
    have hcongr : ∀ {a b : ByteArray} {i : Nat} (ha : i < a.size) (hb : i < b.size),
        a = b → a[i]'ha = b[i]'hb := by rintro a _ i ha _ rfl; rfl
    rw [hcongr (by omega) (by rw [ByteArray.size_append]; omega) hutf]
    exact byteArray_last_append hpos
  rw [hget]
  exact hne

lemma isFirstRatchetQuery_outer_tau_false_const (pref : ByteArray) {lbl : String}
    (hlbl : lbl = "inner_r" ∨ lbl = "batch_beta" ∨ lbl = "ipa_alpha" ∨
            lbl = "ipa_u_scale" ∨ lbl = "ipa_round" ∨ lbl = "ipa_schnorr") :
    isFirstRatchetQuery ["outer_tau"]
      (pref ++ encodeFramedHeaderBytes transcriptTagRatchet lbl) = false := by
  rcases hlbl with rfl | rfl | rfl | rfl | rfl | rfl <;>
    exact isFirstRatchetQuery_outer_tau_false_of_lastByte_ne (by decide) (by decide)

/-- Specialized reachable-verifier discipline for `romVerifySpartan`: `allowRoot = true` permits
the single initial `"outer_tau"` ratchet (which switches `allowRoot` to `false`); once
`allowRoot = false`, every ratchet has `isFirstRatchetQuery ["outer_tau"] q = false` and uses a
seed in `S`, and every expand uses a seed in `S`. -/
def IsSpartanVerifierBound {α : Type} (oa : OracleComp Sha256ROSpec α) :
    Nat → Bool → Finset Digest32 → Prop :=
  OracleComp.construct
    (fun _ _ _ _ => True)
    (fun q _ rec r allowRoot S =>
      (allowRoot = false ∧
        ∃ s ctr, expandSeedOf q = some (s, ctr) ∧ s ∈ S ∧ ∀ d, rec d r false S) ∨
      (allowRoot = true ∧ !isExpandQuery q = true ∧ isFirstRatchetQuery ["outer_tau"] q = true ∧
        0 < r ∧ ∀ d, rec d (r - 1) false (insert d S)) ∨
      (allowRoot = false ∧ !isExpandQuery q = true ∧ isFirstRatchetQuery ["outer_tau"] q = false ∧
        0 < r ∧ (∃ s, ratchetSeedOf q = some s ∧ s ∈ S) ∧
        ∀ d, rec d (r - 1) false (insert d S)))
    oa

lemma isSpartanVerifierBound_pure {α : Type} (x : α) (r : Nat) (allowRoot : Bool)
    (S : Finset Digest32) :
    IsSpartanVerifierBound (pure x) r allowRoot S := trivial

lemma isSpartanVerifierBound_query_bind {α : Type} (q : ByteArray)
    (k : Digest32 → OracleComp Sha256ROSpec α) (r : Nat) (allowRoot : Bool) (S : Finset Digest32) :
    IsSpartanVerifierBound (liftM (Sha256ROSpec.query q) >>= k) r allowRoot S ↔
      (allowRoot = false ∧
        ∃ s ctr, expandSeedOf q = some (s, ctr) ∧ s ∈ S ∧
          ∀ d, IsSpartanVerifierBound (k d) r false S) ∨
      (allowRoot = true ∧ !isExpandQuery q = true ∧ isFirstRatchetQuery ["outer_tau"] q = true ∧
        0 < r ∧ ∀ d, IsSpartanVerifierBound (k d) (r - 1) false (insert d S)) ∨
      (allowRoot = false ∧ !isExpandQuery q = true ∧ isFirstRatchetQuery ["outer_tau"] q = false ∧
        0 < r ∧ (∃ s, ratchetSeedOf q = some s ∧ s ∈ S) ∧
        ∀ d, IsSpartanVerifierBound (k d) (r - 1) false (insert d S)) := by
  simp only [IsSpartanVerifierBound, OracleComp.construct_query_bind]

lemma isSpartanVerifierBound_mono {α : Type} (oa : OracleComp Sha256ROSpec α) :
    ∀ {r1 r2 : Nat} {allowRoot : Bool} {S1 S2 : Finset Digest32},
      r1 ≤ r2 → S1 ⊆ S2 →
      IsSpartanVerifierBound oa r1 allowRoot S1 →
      IsSpartanVerifierBound oa r2 allowRoot S2 := by
  induction oa using OracleComp.inductionOn with
  | pure x => intro _ _ _ _ _ _ _ _; trivial
  | query_bind q k ih =>
      intro r1 r2 allowRoot S1 S2 hr hS h
      rw [isSpartanVerifierBound_query_bind] at h ⊢
      rcases h with ⟨ha, s, ctr, hex, hs, hk⟩ | ⟨ha, hne, hf, hpos, hk⟩ | ⟨ha, hne, hnf, hpos, ⟨s, hrs, hs⟩, hk⟩
      · exact Or.inl ⟨ha, s, ctr, hex, hS hs, fun d => ih d hr hS (hk d)⟩
      · exact Or.inr (Or.inl ⟨ha, hne, hf, by omega, fun d =>
          ih d (by omega) (Finset.insert_subset_insert d hS) (hk d)⟩)
      · exact Or.inr (Or.inr ⟨ha, hne, hnf, by omega, ⟨s, hrs, hS hs⟩, fun d =>
          ih d (by omega) (Finset.insert_subset_insert d hS) (hk d)⟩)

lemma isSpartanVerifierBound_bind_false {α β : Type}
    (oa : OracleComp Sha256ROSpec α) (k : α → OracleComp Sha256ROSpec β) :
    ∀ (r1 r2 : Nat) (S : Finset Digest32),
      IsSpartanVerifierBound oa r1 false S →
      (∀ (x : α) (S' : Finset Digest32), S ⊆ S' → IsSpartanVerifierBound (k x) r2 false S') →
      IsSpartanVerifierBound (oa >>= k) (r1 + r2) false S := by
  induction oa using OracleComp.inductionOn with
  | pure x =>
      intro r1 r2 S _ hk
      simp only [pure_bind]
      exact isSpartanVerifierBound_mono (k x) (Nat.le_add_left r2 r1) subset_rfl (hk x S subset_rfl)
  | query_bind q k0 ih =>
      intro r1 r2 S h1 hk
      rw [bind_assoc, isSpartanVerifierBound_query_bind]
      rw [isSpartanVerifierBound_query_bind] at h1
      rcases h1 with ⟨_, s, ctr, hex, hs, hk0⟩ | ⟨ha, _⟩ | ⟨_, hne, hnf, hpos, hs, hk0⟩
      · exact Or.inl ⟨rfl, s, ctr, hex, hs, fun d => ih d r1 r2 S (hk0 d) hk⟩
      · cases ha
      · refine Or.inr (Or.inr ⟨rfl, hne, hnf, by omega, hs, fun d => ?_⟩)
        rw [show r1 + r2 - 1 = (r1 - 1) + r2 by omega]
        exact ih d (r1 - 1) r2 (insert d S) (hk0 d)
          (fun x S' hS' => hk x S' ((Finset.subset_insert d S).trans hS'))

lemma isSpartanVerifierBound_withForkLog {α : Type} (oa : OracleComp Sha256ROSpec α) :
    ∀ (r : Nat) (allowRoot : Bool) (S : Finset Digest32),
      IsSpartanVerifierBound oa r allowRoot S →
      IsSpartanVerifierBound (withForkLog oa) r allowRoot S := by
  induction oa using OracleComp.inductionOn with
  | pure x => intro r allowRoot S _; rw [withForkLog_pure]; trivial
  | query_bind q k ih =>
      intro r allowRoot S h
      rw [withForkLog_query_bind, isSpartanVerifierBound_query_bind]
      rw [isSpartanVerifierBound_query_bind] at h
      rcases h with ⟨ha, s, ctr, hex, hs, hk⟩ | ⟨ha, hne, hf, hpos, hk⟩ | ⟨ha, hne, hnf, hpos, hs, hk⟩
      · refine Or.inl ⟨ha, s, ctr, hex, hs, fun d => ?_⟩
        rw [show r = r + 0 from (Nat.add_zero r).symm]
        exact isSpartanVerifierBound_bind_false _ _ r 0 S (ih d r false S (hk d))
          fun _ _ _ => trivial
      · refine Or.inr (Or.inl ⟨ha, hne, hf, hpos, fun d => ?_⟩)
        rw [show r - 1 = (r - 1) + 0 from (Nat.add_zero _).symm]
        exact isSpartanVerifierBound_bind_false _ _ (r - 1) 0 (insert d S)
          (ih d (r - 1) false (insert d S) (hk d)) fun _ _ _ => trivial
      · refine Or.inr (Or.inr ⟨ha, hne, hnf, hpos, hs, fun d => ?_⟩)
        rw [show r - 1 = (r - 1) + 0 from (Nat.add_zero _).symm]
        exact isSpartanVerifierBound_bind_false _ _ (r - 1) 0 (insert d S)
          (ih d (r - 1) false (insert d S) (hk d)) fun _ _ _ => trivial

lemma isSpartanVerifierBound_romSampleFromBase {F : Type}
    (modLimbs : Limbs4) (ofCanonical : Limbs4 → F) (fallback : F)
    (nonZero : Bool) (seed : Digest32) (S : Finset Digest32) (hs : seed ∈ S) :
    ∀ (m : Nat) (ctr : UInt64),
      IsSpartanVerifierBound
        (romSampleFromBase modLimbs ofCanonical fallback nonZero transcriptExpandDomainTag seed ctr m)
        0 false S
  | 0, _ => trivial
  | m + 1, ctr => by
      dsimp only [romSampleFromBase]
      rw [isSpartanVerifierBound_query_bind]
      refine Or.inl ⟨rfl, seed, ctr, expandSeedOf_encodeExpandQueryBytes seed ctr, hs, fun d => ?_⟩
      split_ifs
      · trivial
      · exact isSpartanVerifierBound_romSampleFromBase modLimbs ofCanonical fallback nonZero seed S hs m (ctr + 1)

lemma isSpartanVerifierBound_romSampleArrayFromBase {F : Type}
    (modLimbs : Limbs4) (ofCanonical : Limbs4 → F) (fallback : F)
    (seed : Digest32) (initCtr : UInt64) (S : Finset Digest32) (hs : seed ∈ S) :
    ∀ n : Nat,
      IsSpartanVerifierBound
        (romSampleArrayFromBase modLimbs ofCanonical fallback transcriptExpandDomainTag seed initCtr n)
        0 false S
  | 0 => trivial
  | n + 1 => by
      dsimp only [romSampleArrayFromBase]
      have h0 : (0 : Nat) = 0 + 0 := rfl
      rw [h0]
      refine isSpartanVerifierBound_bind_false _ _ 0 0 S
        (isSpartanVerifierBound_romSampleArrayFromBase modLimbs ofCanonical fallback seed initCtr S hs n)
        fun p S' hS' => ?_
      rw [h0]
      exact isSpartanVerifierBound_bind_false _ _ 0 0 S'
        (isSpartanVerifierBound_romSampleFromBase modLimbs ofCanonical fallback false seed S' (hS' hs)
          transcriptSqueezeMaxAttempts p.2)
        fun _ _ _ => trivial

lemma isSpartanVerifierBound_squeezeWith_cont {F β : Type}
    (modLimbs : Limbs4) (ofCanonical : Limbs4 → F) (fallback : F)
    (nonZero : Bool) (tr : ROTranscript) (label : String)
    (hnf : isFirstRatchetQuery ["outer_tau"]
      (tr.buf ++ encodeFramedHeaderBytes transcriptTagRatchet label) = false)
    (k : F × ROTranscript → OracleComp Sha256ROSpec β) (r : Nat) (S : Finset Digest32)
    (htr : TrHasSeedIn S tr)
    (hk : ∀ (x : F) (d : Digest32),
      IsSpartanVerifierBound
        (k (x, ⟨transcriptRatchetDomainTag.toUTF8 ++ d.toByteArray⟩)) r false (insert d S)) :
    IsSpartanVerifierBound
      (ROTranscript.squeezeWith modLimbs ofCanonical fallback nonZero tr label >>= k)
      (1 + r) false S := by
  rcases htr with ⟨seed0, hs0, rest, hbuf⟩
  dsimp only [ROTranscript.squeezeWith, ROTranscript.ratchet]
  simp only [bind_assoc, pure_bind]
  rw [isSpartanVerifierBound_query_bind]
  have hrat : ratchetSeedOf (tr.buf ++ encodeFramedHeaderBytes transcriptTagRatchet label) = some seed0 := by
    rw [hbuf]; exact ratchetSeedOf_append_ratchet seed0 rest label
  have hnot_exp : !isExpandQuery (tr.buf ++ encodeFramedHeaderBytes transcriptTagRatchet label) = true :=
    isExpandQuery_false_of_ratchetSeedOf hrat
  refine Or.inr (Or.inr ⟨rfl, hnot_exp, hnf, by omega, ⟨seed0, hrat, hs0⟩, fun d => ?_⟩)
  rw [show 1 + r - 1 = 0 + r by omega]
  exact isSpartanVerifierBound_bind_false _ _ 0 r (insert d S)
    (isSpartanVerifierBound_romSampleFromBase modLimbs ofCanonical fallback nonZero d (insert d S)
      (Finset.mem_insert_self d S) transcriptSqueezeMaxAttempts 0)
    fun p S' hS' => isSpartanVerifierBound_mono _ le_rfl hS' (hk p.1 d)

lemma isSpartanVerifierBound_romVerifySumcheckRounds_cont {F Affine P β : Type} [FieldModel F]
    {isOn : Affine → Bool} {trOps : ROTranscriptOps F Affine}
    (hOps : LawfulROTranscriptOps F Affine isOn trOps)
    (encodePoly : P → Array F) (evalPoly : P → F → F → F)
    (label : String) (polys : Array P)
    (k : Array F × F × ROTranscript → OracleComp Sha256ROSpec β) (rTail : Nat) :
    ∀ (rem j : Nat), polys.size - j = rem →
    ∀ (claim : F) (rs : Array F) (tr : ROTranscript) (S : Finset Digest32),
      TrHasSeedIn S tr →
      (∀ (x : Array F × F × ROTranscript) (S' : Finset Digest32),
        x.1.size = rs.size + rem → S ⊆ S' → TrHasSeedIn S' x.2.2 →
        IsSpartanVerifierBound (k x) rTail false S') →
      IsSpartanVerifierBound
        (romVerifySumcheckRounds trOps encodePoly evalPoly label polys j claim rs tr >>= k)
        (rem + rTail) false S := by
  intro rem
  induction rem with
  | zero =>
      intro j hj claim rs tr S htr hk
      rw [romVerifySumcheckRounds]
      simp only [show ¬ j < polys.size by omega, ↓reduceDIte, pure_bind, Nat.zero_add]
      exact hk (rs, claim, tr) S (by simp) subset_rfl htr
  | succ m ih =>
      intro j hj claim rs tr S htr hk
      have hjlt : j < polys.size := by omega
      rw [romVerifySumcheckRounds]
      simp only [hjlt, ↓reduceDIte, bind_assoc, hOps.squeeze_eq]
      rw [show m + 1 + rTail = 1 + (m + rTail) by omega]
      have htr1 : TrHasSeedIn S
          (trOps.absorbScalarArray tr (Sumcheck.roundLabel label j) (encodePoly polys[j])) :=
        trHasSeedIn_absorbScalarArray hOps htr _ _
      refine isSpartanVerifierBound_squeezeWith_cont hOps.modLimbs hOps.ofCanonical
        hOps.fallbackZero false _ _ (isFirstRatchetQuery_outer_tau_false_roundLabel _ label j)
        _ (m + rTail) S htr1 fun rj d => ?_
      have htr2 : TrHasSeedIn (insert d S) ⟨transcriptRatchetDomainTag.toUTF8 ++ d.toByteArray⟩ :=
        ⟨d, Finset.mem_insert_self d S, ByteArray.empty, by simp⟩
      exact ih (j + 1) (by omega) _ (rs.push rj) _ (insert d S) htr2 fun x S' hsz hS' htr' =>
        hk x S' (by rw [Array.size_push] at hsz; omega) ((Finset.subset_insert d S).trans hS') htr'

lemma isSpartanVerifierBound_romReplayIPARounds_cont {F Affine β : Type} [FieldModel F]
    {isOn : Affine → Bool} {trOps : ROTranscriptOps F Affine}
    (hOps : LawfulROTranscriptOps F Affine isOn trOps)
    (side : String) (ls rs : Array Affine)
    (k : Except String (Array F × ROTranscript) → OracleComp Sha256ROSpec β) (rTail : Nat) :
    ∀ (rem j : Nat), ls.size - j = rem →
    ∀ (tr : ROTranscript) (us : Array F) (S : Finset Digest32),
      TrHasSeedIn S tr →
      (∀ (err : String) (S' : Finset Digest32), S ⊆ S' →
        IsSpartanVerifierBound (k (.error err)) rTail false S') →
      (∀ (p : Array F × ROTranscript) (S' : Finset Digest32),
        S ⊆ S' → TrHasSeedIn S' p.2 →
        IsSpartanVerifierBound (k (.ok p)) rTail false S') →
      IsSpartanVerifierBound
        (romReplayIPARounds trOps side ls rs j tr us >>= k) (rem + rTail) false S := by
  intro rem
  induction rem with
  | zero =>
      intro j hj tr us S htr _ hok
      rw [romReplayIPARounds]
      simp only [show ¬ j < ls.size by omega, ↓reduceDIte, pure_bind, Nat.zero_add]
      exact hok (us, tr) S subset_rfl htr
  | succ m ih =>
      intro j hj tr us S htr herr hok
      have hjlt : j < ls.size := by omega
      rw [romReplayIPARounds]
      simp only [hjlt, ↓reduceDIte]
      by_cases hrj : j < rs.size
      · simp only [hrj, ↓reduceDIte, bind_assoc, hOps.squeezeNonZero_eq]
        rw [show m + 1 + rTail = 1 + (m + rTail) by omega]
        have htr2 : TrHasSeedIn S (trOps.absorbPoint (trOps.absorbPoint tr "ipa_L" ls[j]) "ipa_R" rs[j]) :=
          trHasSeedIn_absorbPoint hOps (trHasSeedIn_absorbPoint hOps htr _ _) _ _
        refine isSpartanVerifierBound_squeezeWith_cont hOps.modLimbs hOps.ofCanonical
          hOps.fallbackOne true _ _
          (isFirstRatchetQuery_outer_tau_false_const _ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))
          _ (m + rTail) S htr2 fun uj d => ?_
        split_ifs
        · simp only [pure_bind]
          exact isSpartanVerifierBound_mono _ (Nat.le_add_left rTail m) subset_rfl
            (herr _ (insert d S) (Finset.subset_insert d S))
        · have htr3 : TrHasSeedIn (insert d S) ⟨transcriptRatchetDomainTag.toUTF8 ++ d.toByteArray⟩ :=
            ⟨d, Finset.mem_insert_self d S, ByteArray.empty, by simp⟩
          exact ih (j + 1) (by omega) _ (us.push uj) (insert d S) htr3
            (fun err S' hS' => herr err S' ((Finset.subset_insert d S).trans hS'))
            (fun p S' hS' htr' => hok p S' ((Finset.subset_insert d S).trans hS') htr')
      · simp only [hrj, ↓reduceDIte, pure_bind]
        exact isSpartanVerifierBound_mono _ (Nat.le_add_left rTail (m + 1)) subset_rfl
          (herr _ S subset_rfl)

lemma isSpartanVerifierBound_romVerifyIPA {F Affine Jacobian : Type} [FieldModel F]
    {isOn : Affine → Bool} {trOps : ROTranscriptOps F Affine}
    (hOps : LawfulROTranscriptOps F Affine isOn trOps)
    (ops : IPACurveOps Affine Jacobian F) (side : String) (deriveU? : Option Affine)
    (gensCount : Nat) (ckH : Affine) (commitChecked : Array F → Except String Jacobian)
    (tr : ROTranscript) (comm : Affine) (rPoint : Array F) (vEval : F)
    (proof : IPAProof Affine F) (S : Finset Digest32) (htr : TrHasSeedIn S tr) :
    IsSpartanVerifierBound
      (romVerifyIPA ops trOps side deriveU? gensCount ckH commitChecked tr comm rPoint vEval proof)
      (rPoint.size + 2) false S := by
  dsimp only [romVerifyIPA]
  cases deriveU? with
  | none => trivial
  | some U =>
      dsimp only
      split_ifs with hbad
      · trivial
      · simp only [Bool.or_eq_true, bne_iff_ne, ne_eq, not_or, not_not] at hbad
        have hLsz : proof.L.size = rPoint.size := by tauto
        have htr4 : TrHasSeedIn S (trOps.absorbScalar (trOps.absorbScalarArray
            (trOps.absorbPoint (trOps.absorbPoint tr "ipa_U" U) "ipa_C" comm) "ipa_r" rPoint) "ipa_v" vEval) :=
          trHasSeedIn_absorbScalar hOps (trHasSeedIn_absorbScalarArray hOps
            (trHasSeedIn_absorbPoint hOps (trHasSeedIn_absorbPoint hOps htr _ _) _ _) _ _) _ _
        rw [show rPoint.size + 2 = 1 + (rPoint.size + 1) by omega, hOps.squeezeNonZero_eq]
        refine isSpartanVerifierBound_squeezeWith_cont hOps.modLimbs hOps.ofCanonical
          hOps.fallbackOne true _ _
          (isFirstRatchetQuery_outer_tau_false_const _ (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))
          _ (rPoint.size + 1) S htr4 fun w dW => ?_
        split_ifs
        · trivial
        · have htr5 : TrHasSeedIn (insert dW S) ⟨transcriptRatchetDomainTag.toUTF8 ++ dW.toByteArray⟩ :=
            ⟨dW, Finset.mem_insert_self dW S, ByteArray.empty, by simp⟩
          refine isSpartanVerifierBound_romReplayIPARounds_cont hOps side proof.L proof.R
            _ 1 rPoint.size 0 (by rw [hLsz, Nat.sub_zero]) _ _ (insert dW S) htr5
            (fun _ _ _ => trivial)
            fun pU S' _ htr6 => ?_
          dsimp only
          have htr7 : TrHasSeedIn S' (trOps.absorbPoint pU.2 "ipa_schnorr" proof.rSchnorr) :=
            trHasSeedIn_absorbPoint hOps htr6 _ _
          rw [hOps.squeeze_eq, show (1 : Nat) = 1 + 0 from rfl]
          refine isSpartanVerifierBound_squeezeWith_cont hOps.modLimbs hOps.ofCanonical
            hOps.fallbackZero false _ _
            (isFirstRatchetQuery_outer_tau_false_const _ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl))))))
            _ 0 S' htr7 fun c dC => ?_
          cases commitChecked _ with
          | error _ => trivial
          | ok _ => dsimp only; split_ifs <;> trivial

lemma isSpartanVerifierBound_romVerifySpartan
    {F Comm Jac CK Inst : Type} [FieldModel F]
    {isOn : Comm → Bool} {trOps : ROTranscriptOps F Comm}
    (hOps : LawfulROTranscriptOps F Comm isOn trOps)
    (ops : SpartanOps Comm Jac F CK Inst) (side : String) (deriveU? : Option Comm)
    (ckH : CK → Comm) (commitChecked : CK → Array F → Except String Jac)
    (shape : R1CSShape F) (ck : CK) (tr : ROTranscript) (U : Inst)
    (proof : RelaxedR1CSSNARK Comm F) :
    IsSpartanVerifierBound
      (romVerifySpartan ops trOps side deriveU? ckH commitChecked shape ck tr U proof)
      (spartanNumRatchets shape) true ∅ := by
  dsimp only [romVerifySpartan]
  cases SpartanCore.checkVerifyInputs ops side shape ck U with
  | error _ => trivial
  | ok _ =>
      dsimp only
      split_ifs with hmis
      · trivial
      · simp only [Bool.or_eq_true, bne_iff_ne, ne_eq, not_or, not_not] at hmis
        rcases hmis with ⟨⟨hXsz, hYsz⟩, hKsz⟩
        set sX := shape.numRoundsX
        set sY := shape.numRoundsY
        set k := shape.numRoundsK
        set tr0 := trOps.absorbScalarArray (trOps.absorbScalar
          (trOps.absorbPoint (trOps.absorbPoint
            (ROTranscript.absorbU64 (ROTranscript.absorbU64
              (ROTranscript.absorbU64 tr "spartan_numCons" shape.numCons.toUInt64)
              "spartan_numAux" shape.numAux.toUInt64)
              "spartan_numPub" shape.numPub.toUInt64)
            "spartan_U_commW" (ops.instCommW U))
            "spartan_U_commE" (ops.instCommE U))
            "spartan_U_u" (ops.instU U)) "spartan_U_x" (ops.instX U)
        have htr0_sz : 68 < tr0.buf.size := by
          dsimp only [tr0]
          rw [hOps.absorbScalarArray_eq, hOps.absorbScalar_eq, hOps.absorbPoint_eq, hOps.absorbPoint_eq]
          simp only [ByteArray.size_append, hOps.pointEnc_size, hOps.scalarEnc_size, hOps.arrayEnc_size]
          omega
        have hRatSplit : spartanNumRatchets shape = 1 + (sX + (1 + (sY + (1 + (k + (1 + (k + 2))))))) := by
          dsimp only [spartanNumRatchets, sX, sY, k]; omega
        rw [hRatSplit, hOps.squeezeArray_eq]
        dsimp only [ROTranscript.squeezeArrayWith, ROTranscript.ratchet]
        simp only [bind_assoc, pure_bind]
        rw [isSpartanVerifierBound_query_bind]
        have hq_sz : 68 < (tr0.buf ++ encodeFramedHeaderBytes transcriptTagRatchet "outer_tau").size := by
          rw [ByteArray.size_append]; omega
        have hnot_exp : isExpandQuery (tr0.buf ++ encodeFramedHeaderBytes transcriptTagRatchet "outer_tau") = false :=
          isExpandQuery_false_of_size_lt hq_sz
        have hfirst : isFirstRatchetQuery ["outer_tau"]
            (tr0.buf ++ encodeFramedHeaderBytes transcriptTagRatchet "outer_tau") = true :=
          isFirstRatchetQuery_of_mem (by simp) hnot_exp
        refine Or.inr (Or.inl ⟨rfl, by simp [hnot_exp], hfirst, by omega, fun dRoot => ?_⟩)
        rw [show 1 + (sX + (1 + (sY + (1 + (k + (1 + (k + 2))))))) - 1 =
            0 + (sX + (1 + (sY + (1 + (k + (1 + (k + 2))))))) by omega]
        refine isSpartanVerifierBound_bind_false _ _ 0 _ (insert dRoot ∅)
          (isSpartanVerifierBound_romSampleArrayFromBase hOps.modLimbs hOps.ofCanonical hOps.fallbackZero
            dRoot 0 (insert dRoot ∅) (Finset.mem_insert_self dRoot ∅) sX)
          fun pTau S1 hS1 => ?_
        have htr1 : TrHasSeedIn S1 ⟨transcriptRatchetDomainTag.toUTF8 ++ dRoot.toByteArray⟩ :=
          ⟨dRoot, hS1 (Finset.mem_insert_self dRoot ∅), ByteArray.empty, by simp⟩
        refine isSpartanVerifierBound_romVerifySumcheckRounds_cont hOps _ _ "outer" proof.outerProof.polys
          _ _ sX 0 (by rw [hXsz, Nat.sub_zero]) 0 _ _ S1 htr1 fun pOut S2 _ _ htr2 => ?_
        split_ifs
        · trivial
        · have htr2' : TrHasSeedIn S2
              (trOps.absorbScalarArray pOut.2.2 "outer_evals" #[proof.vA, proof.vB, proof.vC, proof.vE]) :=
            trHasSeedIn_absorbScalarArray hOps htr2 _ _
          rw [hOps.squeeze_eq]
          refine isSpartanVerifierBound_squeezeWith_cont hOps.modLimbs hOps.ofCanonical hOps.fallbackZero
            false _ _ (isFirstRatchetQuery_outer_tau_false_const _ (Or.inl rfl))
            _ _ S2 htr2' fun rIn dIn => ?_
          have htr3 : TrHasSeedIn (insert dIn S2) ⟨transcriptRatchetDomainTag.toUTF8 ++ dIn.toByteArray⟩ :=
            ⟨dIn, Finset.mem_insert_self dIn S2, ByteArray.empty, by simp⟩
          refine isSpartanVerifierBound_romVerifySumcheckRounds_cont hOps _ _ "inner" proof.innerProof.polys
            _ _ sY 0 (by rw [hYsz, Nat.sub_zero]) _ _ _ (insert dIn S2) htr3 fun pY S3 _ _ htr4 => ?_
          by_cases hry : 0 < pY.1.size
          · simp only [hry, ↓reduceDIte]
            split_ifs
            · trivial
            · have htr4' : TrHasSeedIn S3 (trOps.absorbScalar pY.2.2 "inner_vW" proof.vW) :=
                trHasSeedIn_absorbScalar hOps htr4 _ _
              refine isSpartanVerifierBound_squeezeWith_cont hOps.modLimbs hOps.ofCanonical hOps.fallbackZero
                false _ _ (isFirstRatchetQuery_outer_tau_false_const _ (Or.inr (Or.inl rfl)))
                _ _ S3 htr4' fun beta dBeta => ?_
              have htr5 : TrHasSeedIn (insert dBeta S3) ⟨transcriptRatchetDomainTag.toUTF8 ++ dBeta.toByteArray⟩ :=
                ⟨dBeta, Finset.mem_insert_self dBeta S3, ByteArray.empty, by simp⟩
              refine isSpartanVerifierBound_romVerifySumcheckRounds_cont hOps _ _ "batch" proof.batchProof.polys
                _ _ k 0 (by rw [hKsz, Nat.sub_zero]) _ _ _ (insert dBeta S3) htr5
                fun pU S4 hrUsz _ htr6 => ?_
              have hrUk : pU.1.size = k := by simpa using hrUsz
              split_ifs
              · trivial
              · have htr6' : TrHasSeedIn S4
                    (trOps.absorbScalarArray pU.2.2 "batch_evals" #[proof.wU, proof.eU]) :=
                  trHasSeedIn_absorbScalarArray hOps htr6 _ _
                refine isSpartanVerifierBound_squeezeWith_cont hOps.modLimbs hOps.ofCanonical hOps.fallbackZero
                  false _ _ (isFirstRatchetQuery_outer_tau_false_const _ (Or.inr (Or.inr (Or.inl rfl))))
                  _ _ S4 htr6' fun alpha dAlpha => ?_
                have htr7 : TrHasSeedIn (insert dAlpha S4) ⟨transcriptRatchetDomainTag.toUTF8 ++ dAlpha.toByteArray⟩ :=
                  ⟨dAlpha, Finset.mem_insert_self dAlpha S4, ByteArray.empty, by simp⟩
                simpa [hrUk] using isSpartanVerifierBound_romVerifyIPA hOps ops.ipaOps side deriveU?
                  (ops.ckGensSize ck) (ckH ck) (commitChecked ck) _ _ pU.1 _ proof.ipaProof
                  (insert dAlpha S4) htr7
          · simp only [hry, ↓reduceDIte]; trivial

lemma isSpartanVerifierBound_spartanVerifDet
    {F Comm Jac CK StdInst RelInst G : Type}
    [FieldModel F] [TranscriptField F] [AddCommGroup G]
    [C : LawfulCommitmentCurve F Comm Jac CK StdInst RelInst G]
    {trOps : ROTranscriptOps F Comm}
    (hOps : LawfulROTranscriptOps F Comm C.ipaOps.affineIsOnCurve trOps)
    (shape : R1CSShape F) (ck : CK)
    (inp : ROTranscript × RelInst × RelaxedR1CSSNARK Comm F) :
    IsSpartanVerifierBound (spartanVerifDet (C := C) trOps shape ck inp)
      (spartanNumRatchets shape) true ∅ := by
  rcases inp with ⟨tr0, U, prf⟩
  dsimp only [spartanVerifDet]
  have h1 := isSpartanVerifierBound_withForkLog _ _ true ∅
    (isSpartanVerifierBound_romVerifySpartan hOps C.spartanOps C.side C.deriveU? C.ckH
      C.commitChecked shape ck tr0 U prf)
  -- `withForkLog oa >>= fun _ => pure _` preserves `IsSpartanVerifierBound` for `allowRoot = true`
  have hBindPure : ∀ {α β : Type} (ob : OracleComp Sha256ROSpec α) (f : α → β)
      (r : Nat) (allowRoot : Bool) (S : Finset Digest32),
      IsSpartanVerifierBound ob r allowRoot S →
      IsSpartanVerifierBound (ob >>= fun x => pure (f x)) r allowRoot S := by
    intro α β ob f
    induction ob using OracleComp.inductionOn with
    | pure x => intro r allowRoot S _; simp only [pure_bind]; trivial
    | query_bind q k ih =>
        intro r allowRoot S h
        rw [bind_assoc, isSpartanVerifierBound_query_bind]
        rw [isSpartanVerifierBound_query_bind] at h
        rcases h with ⟨ha, s, ctr, hex, hs, hk⟩ | ⟨ha, hne, hf, hpos, hk⟩ | ⟨ha, hne, hnf, hpos, hs, hk⟩
        · exact Or.inl ⟨ha, s, ctr, hex, hs, fun d => ih d r false S (hk d)⟩
        · exact Or.inr (Or.inl ⟨ha, hne, hf, hpos, fun d => ih d (r - 1) false (insert d S) (hk d)⟩)
        · exact Or.inr (Or.inr ⟨ha, hne, hnf, hpos, hs, fun d => ih d (r - 1) false (insert d S) (hk d)⟩)
  exact hBindPure _ _ _ true ∅ h1

/-- Combined 1-copy potential `1_{rForbHit} + 1_{rootExpHit}`. -/
def combPhi (st : SpartanCombState) : ℝ≥0∞ :=
  (if st.rForbHit then 1 else 0) + (if st.rootExpHit then 1 else 0)

lemma spartanCombEval_append_extra {α : Type} (oa : OracleComp Sha256ROSpec α) :
    ∀ (rem : Nat), OracleComp.IsTotalQueryBound oa rem →
    ∀ (pref extra : List Digest32) (st : SpartanCombState),
      st.realized.size + rem ≤ pref.length →
      spartanCombEval (pref ++ extra) oa st = spartanCombEval pref oa st := by
  induction oa using OracleComp.inductionOn with
  | pure x => intro _ _ _ _ _ _; rfl
  | query_bind q k ih =>
      intro rem hrem pref extra st hlen
      rw [isTotalQueryBound_query_bind_iff] at hrem
      have hpos : 0 < rem := hrem.1
      rw [spartanCombEval_query_bind, spartanCombEval_query_bind]
      cases hq : st.cache q with
      | some v => exact ih v (rem - 1) (hrem.2 v) pref extra st (by omega)
      | none =>
          have hlt : st.realized.size < pref.length := by omega
          have hget : (pref ++ extra).getD st.realized.size default =
              pref.getD st.realized.size default := by
            rw [List.getD_eq_getElem?_getD, List.getElem?_append_left hlt, List.getD_eq_getElem?_getD]
          rw [hget]
          exact ih _ (rem - 1) (hrem.2 _) pref extra _
            (by dsimp only [spartanCombStep]; rw [Array.size_push]; omega)

lemma spartanCombStep_card_sum_le (q : ByteArray) (d : Digest32) (st : SpartanCombState) :
    (spartanCombStep q d st).rForb.card + (spartanCombStep q d st).expSeeds.card ≤
      st.rForb.card + st.expSeeds.card + 1 := by
  dsimp only [spartanCombStep]
  cases hex : expandSeedOf q with
  | some p =>
      have hexq : isExpandQuery q = true := by simp [isExpandQuery, hex]
      simp only [hexq, ↓reduceIte]
      have h1 := Finset.card_insert_le p.1 st.expSeeds
      omega
  | none =>
      have hexq : isExpandQuery q = false := by simp [isExpandQuery, hex]
      simp only [hexq, Bool.false_eq_true, ↓reduceIte]
      split_ifs
      · have h1 := Finset.card_insert_le d st.rForb; omega
      · cases hrat : ratchetSeedOf q with
        | some s => dsimp only; have h1 := Finset.card_insert_le s st.rForb; omega
        | none => dsimp only; omega

lemma spartanCombStep_rForb_card_le (q : ByteArray) (d : Digest32) (st : SpartanCombState) :
    (spartanCombStep q d st).rForb.card ≤ st.rForb.card + 1 := by
  dsimp only [spartanCombStep]
  split_ifs
  · omega
  · exact Finset.card_insert_le _ _
  · cases hrat : ratchetSeedOf q with
    | some s => dsimp only; exact Finset.card_insert_le _ _
    | none => dsimp only; omega

lemma spartanCombStep_combPhi_le (q : ByteArray) (d : Digest32) (st : SpartanCombState) :
    combPhi (spartanCombStep q d st) ≤
      combPhi st + (if d ∈ st.rForb then (1 : ℝ≥0∞) else 0) +
        (if d ∈ st.expSeeds then (1 : ℝ≥0∞) else 0) := by
  dsimp only [combPhi, spartanCombStep]
  have h1 : (if (st.rForbHit || (!isExpandQuery q && decide (d ∈ st.rForb))) = true then (1 : ℝ≥0∞) else 0) ≤
      (if st.rForbHit = true then 1 else 0) + (if d ∈ st.rForb then 1 else 0) := by
    cases st.rForbHit <;> cases isExpandQuery q <;> by_cases hd : d ∈ st.rForb <;> simp [hd]
  have h2 : (if (st.rootExpHit || (isFirstRatchetQuery ["outer_tau"] q && decide (d ∈ st.expSeeds))) = true then (1 : ℝ≥0∞) else 0) ≤
      (if st.rootExpHit = true then 1 else 0) + (if d ∈ st.expSeeds then 1 else 0) := by
    cases st.rootExpHit <;> cases isFirstRatchetQuery ["outer_tau"] q <;> by_cases hd : d ∈ st.expSeeds <;> simp [hd]
  calc _ ≤ ((if st.rForbHit = true then (1 : ℝ≥0∞) else 0) + (if d ∈ st.rForb then 1 else 0)) +
           ((if st.rootExpHit = true then 1 else 0) + (if d ∈ st.expSeeds then 1 else 0)) := add_le_add h1 h2
    _ = _ := by ring

/-- When `allowRoot = false` and `st.rForbHit = true`, neither `rForbHit` nor `rootExpHit` changes! -/
lemma spartanCombEval_combPhi_eq_of_allowRoot_false_rForbHit {α : Type}
    (tape : List Digest32) (oa : OracleComp Sha256ROSpec α) :
    ∀ (r : Nat) (S : Finset Digest32) (st : SpartanCombState),
      IsSpartanVerifierBound oa r false S →
      st.rForbHit = true →
      combPhi (spartanCombEval tape oa st).2 = combPhi st := by
  induction oa using OracleComp.inductionOn with
  | pure x => intro _ _ _ _ _; rfl
  | query_bind q k ih =>
      intro r S st hvb hfh
      rw [spartanCombEval_query_bind]
      rw [isSpartanVerifierBound_query_bind] at hvb
      rcases hvb with ⟨_, s, ctr, hex, _, hk⟩ | ⟨ha, _⟩ | ⟨_, hne, hnf, _, _, hk⟩
      · cases hq : st.cache q with
        | some v => dsimp only; exact ih v r S st (hk v) hfh
        | none =>
            dsimp only
            have hnf_exp : isFirstRatchetQuery ["outer_tau"] q = false := by
              have hexq : isExpandQuery q = true := by simp [isExpandQuery, hex]
              simp [isFirstRatchetQuery, hexq]
            have hst' : (spartanCombStep q (tape.getD st.realized.size default) st).rForbHit = true ∧
                (spartanCombStep q (tape.getD st.realized.size default) st).rootExpHit = st.rootExpHit := by
              simp [spartanCombStep, hfh, hnf_exp]
            rw [ih _ r S _ (hk _) hst'.1]
            simp only [combPhi, hst'.1, hst'.2, hfh]
      · cases ha
      · cases hq : st.cache q with
        | some v => dsimp only; exact ih v (r - 1) (insert v S) st (hk v) hfh
        | none =>
            dsimp only
            have hst' : (spartanCombStep q (tape.getD st.realized.size default) st).rForbHit = true ∧
                (spartanCombStep q (tape.getD st.realized.size default) st).rootExpHit = st.rootExpHit := by
              simp [spartanCombStep, hfh, hnf]
            rw [ih _ (r - 1) (insert _ S) _ (hk _) hst'.1]
            simp only [combPhi, hst'.1, hst'.2, hfh]

/-- Cache/tape consistency invariant for `SpartanCombState`. -/
structure CombCacheTapeInv (tape : List Digest32) (st : SpartanCombState) : Prop where
  none_iff : ∀ q, st.cache q = none ↔ st.births q = none
  births_ok : ∀ q b, st.births q = some b →
    b < st.realized.size ∧ st.cache q = some (tape.getD b default) ∧
      st.realized[b]? = some (tape.getD b default)

lemma combCacheTapeInv_empty (tape : List Digest32) : CombCacheTapeInv tape {} where
  none_iff _ := ⟨fun _ => rfl, fun _ => rfl⟩
  births_ok _ _ h := by cases h

lemma combCacheTapeInv_step (tape : List Digest32) (q : ByteArray) (st : SpartanCombState)
    (hq : st.cache q = none) (hinv : CombCacheTapeInv tape st) :
    CombCacheTapeInv tape (spartanCombStep q (tape.getD st.realized.size default) st) := by
  let d := tape.getD st.realized.size default
  have hcache_eq : ∀ q', (spartanCombStep q d st).cache q' =
      if q' = q then some d else st.cache q' := fun q' => by
    dsimp only [spartanCombStep, OracleSpec.QueryCache.cacheQuery]
    by_cases hqq : q' = q <;> simp [Function.update, hqq]
  have hbirths_eq : ∀ q', (spartanCombStep q d st).births q' =
      if q' = q then some st.realized.size else st.births q' := fun q' => by
    dsimp only [spartanCombStep]
    by_cases hqq : q' = q <;> simp [Function.update, hqq]
  refine ⟨?_, ?_⟩
  · intro q'
    rw [hcache_eq, hbirths_eq]
    by_cases hqq : q' = q <;> simp [hqq, hinv.none_iff q']
  · intro q' b hb
    rw [hbirths_eq] at hb
    by_cases hqq : q' = q
    · subst hqq
      simp only [↓reduceIte, Option.some.injEq] at hb
      subst hb
      refine ⟨by dsimp only [spartanCombStep]; rw [Array.size_push]; omega,
        by rw [hcache_eq, ite_eq_left rfl], by dsimp only [spartanCombStep]; rw [Array.getElem?_push_size]⟩
    · simp only [hqq, ↓reduceIte] at hb
      obtain ⟨hlt, hcq, hreal⟩ := hinv.births_ok q' b hb
      refine ⟨by dsimp only [spartanCombStep]; rw [Array.size_push]; omega,
        by rwa [hcache_eq, ite_eq_right hqq], by
          dsimp only [spartanCombStep]
          rw [Array.getElem?_push_lt hlt, ← Array.getElem?_eq_getElem hlt]
          exact hreal⟩

/-- Ratchet-only ordering invariant preserved whenever `st.rForbHit = false`. -/
structure SpartanCombInv (st : SpartanCombState) : Prop where
  reach_sub : st.reachable ⊆ st.rForb
  ratchet_in_rForb : ∀ q d, st.cache q = some d → !isExpandQuery q = true →
    !isFirstRatchetQuery ["outer_tau"] q = true → ∀ s, ratchetSeedOf q = some s → s ∈ st.rForb
  reach_mem : ∀ q d, st.cache q = some d → !isExpandQuery q = true →
    (isFirstRatchetQuery ["outer_tau"] q = true ∨ ∃ s, ratchetSeedOf q = some s ∧ s ∈ st.reachable) →
    d ∈ st.reachable
  ratchet_order_lt : ∀ q1 d1, st.cache q1 = some d1 → !isExpandQuery q1 = true →
    (isFirstRatchetQuery ["outer_tau"] q1 = true ∨ ∃ s, ratchetSeedOf q1 = some s ∧ s ∈ st.reachable) →
    ∀ q2, st.cache q2 ≠ none →
      !isExpandQuery q2 = true → !isFirstRatchetQuery ["outer_tau"] q2 = true →
      ratchetSeedOf q2 = some d1 →
      ∃ b1 b2, st.births q1 = some b1 ∧ st.births q2 = some b2 ∧ b1 < b2

lemma spartanCombInv_empty : SpartanCombInv {} where
  reach_sub _ h := by simp at h
  ratchet_in_rForb _ _ h := by simp at h
  reach_mem _ _ h := by simp at h
  ratchet_order_lt _ _ h := by simp at h

lemma spartanCombInv_step (tape : List Digest32) (q : ByteArray) (st : SpartanCombState)
    (hq : st.cache q = none) (hc : CombCacheTapeInv tape st) (hfo : SpartanCombInv st)
    (hfh : (spartanCombStep q (tape.getD st.realized.size default) st).rForbHit = false) :
    SpartanCombInv (spartanCombStep q (tape.getD st.realized.size default) st) := by
  let d := tape.getD st.realized.size default
  let st' := spartanCombStep q d st
  have hnot_hit : (!isExpandQuery q) = true → d ∉ st.rForb := by
    intro hne hd
    have : st'.rForbHit = true := by dsimp only [st', spartanCombStep]; simp [hne, hd]
    rw [hfh] at this; cases this
  have hrForb_sub : st.rForb ⊆ st'.rForb := by
    intro x hx
    dsimp only [st', spartanCombStep]
    split_ifs
    · exact hx
    · exact Finset.mem_insert_of_mem hx
    · cases ratchetSeedOf q with
      | some _ => exact Finset.mem_insert_of_mem hx
      | none => exact hx
  have hreach_sub_old : st.reachable ⊆ st'.reachable := by
    intro x hx
    dsimp only [st', spartanCombStep]
    split_ifs
    · exact Finset.mem_insert_of_mem hx
    · exact hx
  have hcache_eq : ∀ q', st'.cache q' = if q' = q then some d else st.cache q' := fun q' => by
    dsimp only [st', spartanCombStep, OracleSpec.QueryCache.cacheQuery]
    by_cases hqq : q' = q <;> simp [Function.update, hqq]
  have hbirths_eq : ∀ q', st'.births q' = if q' = q then some st.realized.size else st.births q' :=
    fun q' => by
      dsimp only [st', spartanCombStep]
      by_cases hqq : q' = q <;> simp [Function.update, hqq]
  have hreach_sub : st'.reachable ⊆ st'.rForb := by
    intro x hx
    dsimp only [st', spartanCombStep] at hx
    split_ifs at hx with hr
    · have hne : isExpandQuery q = false := by
        simp only [Bool.and_eq_true, Bool.not_eq_true'] at hr; exact hr.1
      rcases Finset.mem_insert.mp hx with rfl | hx'
      · dsimp only [st', spartanCombStep]
        rw [ite_eq_right (by simp [hne]), ite_eq_left hr]
        exact Finset.mem_insert_self _ _
      · exact hrForb_sub (hfo.reach_sub hx')
    · exact hrForb_sub (hfo.reach_sub hx)
  have hrat_forb : ∀ q' d', st'.cache q' = some d' → !isExpandQuery q' = true →
      !isFirstRatchetQuery ["outer_tau"] q' = true → ∀ s, ratchetSeedOf q' = some s →
      s ∈ st'.rForb := by
    intro q' d' hcq' hneq' hnf' s hrs
    rw [hcache_eq] at hcq'
    by_cases hqq : q' = q
    · subst hqq
      have hexq : isExpandQuery q' = false := by simpa using hneq'
      dsimp only [st', spartanCombStep]
      rw [ite_eq_right (by simp [hexq])]
      split_ifs with hr
      · simp only [Bool.and_eq_true, Bool.or_eq_true] at hr
        rcases hr.2 with hf | hsr
        · simp [hf] at hnf'
        · rw [hrs] at hsr
          exact Finset.mem_insert_of_mem (hfo.reach_sub (of_decide_eq_true hsr))
      · simp [hrs]
    · simp only [hqq, ↓reduceIte] at hcq'
      exact hrForb_sub (hfo.ratchet_in_rForb q' d' hcq' hneq' hnf' s hrs)
  have hreach_old_of_new : ∀ q' d', st.cache q' = some d' → !isExpandQuery q' = true →
      (isFirstRatchetQuery ["outer_tau"] q' = true ∨
        ∃ s, ratchetSeedOf q' = some s ∧ s ∈ st'.reachable) →
      isFirstRatchetQuery ["outer_tau"] q' = true ∨
        ∃ s, ratchetSeedOf q' = some s ∧ s ∈ st.reachable := by
    intro q' d' hcq' hneq' h
    rcases h with h1 | ⟨s, hrs, hsr⟩
    · exact Or.inl h1
    · dsimp only [st', spartanCombStep] at hsr
      split_ifs at hsr with hr
      · rcases Finset.mem_insert.mp hsr with rfl | hsr_old
        · by_cases hf : isFirstRatchetQuery ["outer_tau"] q' = true
          · exact Or.inl hf
          · exfalso
            have hnf' : !isFirstRatchetQuery ["outer_tau"] q' = true := by
              cases h : isFirstRatchetQuery ["outer_tau"] q' <;> simp_all
            have hneq_q : (!isExpandQuery q) = true := by
              simp only [Bool.and_eq_true] at hr; exact hr.1
            exact hnot_hit hneq_q (hfo.ratchet_in_rForb q' d' hcq' hneq' hnf' d hrs)
        · exact Or.inr ⟨s, hrs, hsr_old⟩
      · exact Or.inr ⟨s, hrs, hsr⟩
  have hreach_mem : ∀ q' d', st'.cache q' = some d' → !isExpandQuery q' = true →
      (isFirstRatchetQuery ["outer_tau"] q' = true ∨
        ∃ s, ratchetSeedOf q' = some s ∧ s ∈ st'.reachable) →
      d' ∈ st'.reachable := by
    intro q' d' hcq' hneq' h
    rw [hcache_eq] at hcq'
    by_cases hqq : q' = q
    · subst hqq
      simp only [↓reduceIte, Option.some.injEq] at hcq'
      subst hcq'
      have hcond : (!isExpandQuery q' && (isFirstRatchetQuery ["outer_tau"] q' ||
          match ratchetSeedOf q' with | some s => decide (s ∈ st.reachable) | none => false)) = true := by
        simp only [Bool.and_eq_true, Bool.or_eq_true]
        refine ⟨hneq', ?_⟩
        by_cases hf : isFirstRatchetQuery ["outer_tau"] q' = true
        · exact Or.inl hf
        · right
          rcases h with hf' | ⟨s, hrs, hsr⟩
          · exact absurd hf' hf
          · rw [hrs]
            dsimp only [st', spartanCombStep] at hsr
            split_ifs at hsr with hr
            · rcases Finset.mem_insert.mp hsr with rfl | hsr_old
              · simp only [Bool.and_eq_true, Bool.or_eq_true, hf, hrs] at hr
                exact hr.2.resolve_left (by decide)
              · exact decide_eq_true hsr_old
            · exact decide_eq_true hsr
      dsimp only [st', spartanCombStep]
      rw [ite_eq_left hcond]
      exact Finset.mem_insert_self _ _
    · simp only [hqq, ↓reduceIte] at hcq'
      exact hreach_sub_old (hfo.reach_mem q' d' hcq' hneq' (hreach_old_of_new q' d' hcq' hneq' h))
  refine ⟨hreach_sub, hrat_forb, hreach_mem, ?_⟩
  intro q1 d1 hc1 hne1 hr1 q2 hc2 hne2 hnf2 hrs2
  rw [hcache_eq] at hc1 hc2
  by_cases hq1 : q1 = q
  · subst hq1
    simp only [↓reduceIte, Option.some.injEq] at hc1
    subst hc1
    by_cases hq2 : q2 = q1
    · subst hq2
      exfalso
      rcases hr1 with hf | ⟨s, hrs', hsr⟩
      · simp [hf] at hnf2
      · rw [hrs2] at hrs'
        injection hrs' with hs
        subst hs
        have hdin : d ∈ st.rForb := by
          dsimp only [st', spartanCombStep] at hsr
          split_ifs at hsr with hr
          · rcases Finset.mem_insert.mp hsr with _ | hsr_old
            · simp only [Bool.and_eq_true, Bool.or_eq_true, hrs2] at hr
              rcases hr.2 with hf | hsr_old
              · simp [hf] at hnf2
              · exact hfo.reach_sub (of_decide_eq_true hsr_old)
            · exact hfo.reach_sub hsr_old
          · exact hfo.reach_sub hsr
        exact hnot_hit hne1 hdin
    · simp only [hq2, ↓reduceIte] at hc2
      exfalso
      obtain ⟨d2, hd2⟩ := Option.ne_none_iff_exists'.mp hc2
      exact hnot_hit hne1 (hfo.ratchet_in_rForb q2 d2 hd2 hne2 hnf2 d hrs2)
  · simp only [hq1, ↓reduceIte] at hc1
    have hr1_old := hreach_old_of_new q1 d1 hc1 hne1 hr1
    by_cases hq2 : q2 = q
    · subst hq2
      have hb1_ne : st.births q1 ≠ none := by
        intro hnone; rw [(hc.none_iff q1).mpr hnone] at hc1; cases hc1
      obtain ⟨b1, hb1⟩ := Option.ne_none_iff_exists'.mp hb1_ne
      have hb1_lt : b1 < st.realized.size := (hc.births_ok q1 b1 hb1).1
      exact ⟨b1, st.realized.size, by rw [hbirths_eq, ite_eq_right hq1]; exact hb1,
        by rw [hbirths_eq, ite_eq_left rfl], hb1_lt⟩
    · simp only [hq2, ↓reduceIte] at hc2
      obtain ⟨b1, b2, hb1, hb2, hlt⟩ := hfo.ratchet_order_lt q1 d1 hc1 hne1 hr1_old q2 hc2 hne2 hnf2 hrs2
      exact ⟨b1, b2, by rw [hbirths_eq, ite_eq_right hq1]; exact hb1,
        by rw [hbirths_eq, ite_eq_right hq2]; exact hb2, hlt⟩

/-- Root-expand freshness invariant preserved whenever `st.rootExpHit = false` (independent of
`rForbHit`). -/
structure SpartanCombExpInv (st : SpartanCombState) : Prop where
  exp_in_expSeeds : ∀ q, st.cache q ≠ none → ∀ s ctr, expandSeedOf q = some (s, ctr) →
    s ∈ st.expSeeds
  root_before_expand : ∀ q1 d1, st.cache q1 = some d1 →
    isFirstRatchetQuery ["outer_tau"] q1 = true →
    ∀ q2 ctr, st.cache q2 ≠ none → expandSeedOf q2 = some (d1, ctr) →
    ∃ b1 b2, st.births q1 = some b1 ∧ st.births q2 = some b2 ∧ b1 < b2

lemma spartanCombExpInv_empty : SpartanCombExpInv {} where
  exp_in_expSeeds _ h := by simp at h
  root_before_expand _ _ h := by simp at h

lemma spartanCombExpInv_step (tape : List Digest32) (q : ByteArray) (st : SpartanCombState)
    (hq : st.cache q = none) (hc : CombCacheTapeInv tape st) (hexp : SpartanCombExpInv st)
    (hno : (spartanCombStep q (tape.getD st.realized.size default) st).rootExpHit = false) :
    SpartanCombExpInv (spartanCombStep q (tape.getD st.realized.size default) st) := by
  let d := tape.getD st.realized.size default
  let st' := spartanCombStep q d st
  have hnot_hit : isFirstRatchetQuery ["outer_tau"] q = true → d ∉ st.expSeeds := by
    intro hf hd
    have : st'.rootExpHit = true := by dsimp only [st', spartanCombStep]; simp [hf, hd]
    rw [hno] at this; cases this
  have hexp_sub : st.expSeeds ⊆ st'.expSeeds := by
    intro x hx
    dsimp only [st', spartanCombStep]
    cases expandSeedOf q with
    | some _ => exact Finset.mem_insert_of_mem hx
    | none => exact hx
  have hcache_eq : ∀ q', st'.cache q' = if q' = q then some d else st.cache q' := fun q' => by
    dsimp only [st', spartanCombStep, OracleSpec.QueryCache.cacheQuery]
    by_cases hqq : q' = q <;> simp [Function.update, hqq]
  have hbirths_eq : ∀ q', st'.births q' = if q' = q then some st.realized.size else st.births q' :=
    fun q' => by
      dsimp only [st', spartanCombStep]
      by_cases hqq : q' = q <;> simp [Function.update, hqq]
  refine ⟨?_, ?_⟩
  · intro q' hne s ctr hex
    rw [hcache_eq] at hne
    by_cases hqq : q' = q
    · subst hqq
      dsimp only [st', spartanCombStep]; rw [hex]; exact Finset.mem_insert_self _ _
    · simp only [hqq, ↓reduceIte] at hne
      exact hexp_sub (hexp.exp_in_expSeeds q' hne s ctr hex)
  · intro q1 d1 hc1 hf1 q2 ctr hc2 hex2
    rw [hcache_eq] at hc1 hc2
    by_cases hq1 : q1 = q
    · subst hq1
      simp only [↓reduceIte, Option.some.injEq] at hc1
      subst hc1
      by_cases hq2 : q2 = q1
      · subst hq2
        exfalso
        have hexq : isExpandQuery q2 = true := by simp [isExpandQuery, hex2]
        simp [isFirstRatchetQuery, hexq] at hf1
      · simp only [hq2, ↓reduceIte] at hc2
        exact absurd (hexp.exp_in_expSeeds q2 hc2 d ctr hex2) (hnot_hit hf1)
    · simp only [hq1, ↓reduceIte] at hc1
      by_cases hq2 : q2 = q
      · subst hq2
        have hb1_ne : st.births q1 ≠ none := by
          intro hnone; rw [(hc.none_iff q1).mpr hnone] at hc1; cases hc1
        obtain ⟨b1, hb1⟩ := Option.ne_none_iff_exists'.mp hb1_ne
        have hb1_lt : b1 < st.realized.size := (hc.births_ok q1 b1 hb1).1
        exact ⟨b1, st.realized.size, by rw [hbirths_eq, ite_eq_right hq1]; exact hb1,
          by rw [hbirths_eq, ite_eq_left rfl], hb1_lt⟩
      · simp only [hq2, ↓reduceIte] at hc2
        obtain ⟨b1, b2, hb1, hb2, hlt⟩ := hexp.root_before_expand q1 d1 hc1 hf1 q2 ctr hc2 hex2
        exact ⟨b1, b2, by rw [hbirths_eq, ite_eq_right hq1]; exact hb1,
          by rw [hbirths_eq, ite_eq_right hq2]; exact hb2, hlt⟩

lemma spartanCombEval_invs (tape : List Digest32) {α : Type}
    (oa : OracleComp Sha256ROSpec α) :
    ∀ (st : SpartanCombState),
      CombCacheTapeInv tape st →
      (st.rForbHit = false → SpartanCombInv st) →
      (st.rootExpHit = false → SpartanCombExpInv st) →
      let stF := (spartanCombEval tape oa st).2
      CombCacheTapeInv tape stF ∧
      (stF.rForbHit = false → SpartanCombInv stF) ∧
      (stF.rootExpHit = false → SpartanCombExpInv stF) := by
  induction oa using OracleComp.inductionOn with
  | pure x => intro st hc hfo hexp; exact ⟨hc, hfo, hexp⟩
  | query_bind q k ih =>
      intro st hc hfo hexp
      dsimp only
      rw [spartanCombEval_query_bind]
      cases hq : st.cache q with
      | some v => exact ih v st hc hfo hexp
      | none =>
          have hstepC := combCacheTapeInv_step tape q st hq hc
          have hstepF : (spartanCombStep q (tape.getD st.realized.size default) st).rForbHit = false →
              SpartanCombInv (spartanCombStep q (tape.getD st.realized.size default) st) := by
            intro hnf
            have hstF : st.rForbHit = false := by
              by_contra ht
              have htr := Bool.eq_true_of_not_eq_false ht
              have : (spartanCombStep q (tape.getD st.realized.size default) st).rForbHit = true := by
                simp [spartanCombStep, htr]
              rw [hnf] at this; cases this
            exact spartanCombInv_step tape q st hq hc (hfo hstF) hnf
          have hstepE : (spartanCombStep q (tape.getD st.realized.size default) st).rootExpHit = false →
              SpartanCombExpInv (spartanCombStep q (tape.getD st.realized.size default) st) := by
            intro hne
            have hstE : st.rootExpHit = false := by
              by_contra ht
              have htr := Bool.eq_true_of_not_eq_false ht
              have : (spartanCombStep q (tape.getD st.realized.size default) st).rootExpHit = true := by
                simp [spartanCombStep, htr]
              rw [hne] at this; cases this
            exact spartanCombExpInv_step tape q st hq hc (hexp hstE) hne
          exact ih _ _ hstepC hstepF hstepE

lemma comb_tri_step (m r : Nat) (hr : 0 < r) :
    m + ((m + 1) * (r - 1) + (r - 1) * (r - 1 - 1) / 2) = m * r + r * (r - 1) / 2 := by
  have htri : (r - 1) + (r - 1) * (r - 1 - 1) / 2 = r * (r - 1) / 2 := by
    rcases r with _ | n
    · omega
    · simp only [Nat.add_sub_cancel]
      have hmul : (n + 1) * n = 2 * n + n * (n - 1) := by
        cases n with
        | zero => simp
        | succ k => simp only [Nat.add_sub_cancel]; ring
      rw [hmul, Nat.add_comm (2 * n), Nat.add_mul_div_left _ _ (by norm_num), Nat.add_comm]
  have hreq : r = 1 + (r - 1) := by omega
  calc m + ((m + 1) * (r - 1) + (r - 1) * (r - 1 - 1) / 2)
      = m * (1 + (r - 1)) + ((r - 1) + (r - 1) * (r - 1 - 1) / 2) := by ring
    _ = m * r + r * (r - 1) / 2 := by rw [← hreq, htri]

/-- Verifier `allowRoot = false` combined-potential martingale bound. -/
lemma lintegral_spartanCombEval_verifier_false_le {α : Type} (oa : OracleComp Sha256ROSpec α) :
    ∀ (rem r : Nat), OracleComp.IsTotalQueryBound oa rem →
    ∀ (pref : List Digest32) (st : SpartanCombState) (knownReach : Finset Digest32),
      st.realized.size = pref.length →
      CombCacheTapeInv pref st →
      (st.rForbHit = false → SpartanCombInv st) →
      (st.rForbHit = false → knownReach ⊆ st.reachable) →
      IsSpartanVerifierBound oa r false knownReach →
      let : MeasurableSpace (List Digest32) := ⊤
      (∫⁻ suff : List Digest32,
          combPhi (spartanCombEval (pref ++ suff) oa st).2
        ∂𝒟[sampleList (Ans := Digest32) rem]) ≤
        combPhi st +
          if st.rForbHit then 0
          else ((st.rForb.card * r + r * (r - 1) / 2 : Nat) : ℝ≥0∞) / (2 ^ 256 : ℝ≥0∞) := by
  let : MeasurableSpace Digest32 := ⊤
  induction oa using OracleComp.inductionOn with
  | pure x =>
      intro rem r _ pref st _ _ _ _ _ _ _
      simp only [spartanCombEval_pure, MeasureTheory.lintegral_const, evalDist_apply_univ_eq_one, mul_one]
      exact le_self_add
  | query_bind q k ih =>
      intro rem r hrem pref st knownReach hlen hc hfo hsub hvb _
      cases hfh0 : st.rForbHit with
      | true =>
          simp only [↓reduceIte, add_zero]
          have hcon : ∀ suff : List Digest32,
              combPhi (spartanCombEval (pref ++ suff) (liftM (Sha256ROSpec.query q) >>= k) st).2 =
                combPhi st := fun suff =>
            spartanCombEval_combPhi_eq_of_allowRoot_false_rForbHit (pref ++ suff) _ r knownReach st hvb hfh0
          simp_rw [hcon]
          rw [MeasureTheory.lintegral_const, evalDist_apply_univ_eq_one, mul_one]
      | false =>
          simp only [Bool.false_eq_true, ↓reduceIte]
          rw [isTotalQueryBound_query_bind_iff] at hrem
          have hpos : 0 < rem := hrem.1
          obtain ⟨rem', rfl⟩ : ∃ rem', rem = rem' + 1 := ⟨rem - 1, by omega⟩
          have hrem' : ∀ v, OracleComp.IsTotalQueryBound (k v) rem' := fun v => by simpa using hrem.2 v
          have hfo0 := hfo hfh0
          have hsub0 := hsub hfh0
          cases hq : st.cache q with
          | some v =>
              have hdrop :
                  (∫⁻ suff : List Digest32,
                    combPhi (spartanCombEval (pref ++ suff) (liftM (Sha256ROSpec.query q) >>= k) st).2
                    ∂𝒟[sampleList (Ans := Digest32) (rem' + 1)]) =
                  (∫⁻ suff : List Digest32,
                    combPhi (spartanCombEval (pref ++ suff) (k v) st).2
                    ∂𝒟[sampleList (Ans := Digest32) rem']) := by
                have heqv := evalDistEq_sampleList_add (Ans := Digest32) rem' 1
                rw [heqv.evalDist_eq, lintegral_evalDist_bind_of_discrete _ _ Measurable.of_discrete]
                refine MeasureTheory.lintegral_congr_ae (evalDist.ae_of_forall_mem_support _ _
                  MeasurableSet.of_discrete fun s1 hs1 => ?_)
                have hs1_len := length_of_mem_support_sampleList rem' s1 hs1
                dsimp only
                rw [lintegral_evalDist_bind_of_discrete _ _ Measurable.of_discrete]
                have hc1 : ∀ s2 ∈ support (sampleList (Ans := Digest32) 1),
                    (∫⁻ y : List Digest32,
                      combPhi (spartanCombEval (pref ++ y) (liftM (Sha256ROSpec.query q) >>= k) st).2
                      ∂𝒟[(pure (s1 ++ s2) : ProbComp (List Digest32))]) =
                    combPhi (spartanCombEval (pref ++ s1) (k v) st).2 := by
                  intro s2 _
                  rw [evalDist_pure, MeasureTheory.lintegral_dirac, spartanCombEval_query_bind, hq]
                  dsimp only
                  rw [← List.append_assoc,
                    spartanCombEval_append_extra (k v) rem' (hrem' v) (pref ++ s1) s2 st
                      (by simp [hlen, hs1_len])]
                rw [MeasureTheory.lintegral_congr_ae (evalDist.ae_of_forall_mem_support _ _
                  MeasurableSet.of_discrete hc1), MeasureTheory.lintegral_const,
                  evalDist_apply_univ_eq_one, mul_one]
              rw [hdrop]
              rw [isSpartanVerifierBound_query_bind] at hvb
              rcases hvb with ⟨_, _, _, _, _, hk⟩ | ⟨ha, _⟩ | ⟨_, hne, _, _, ⟨s, hrs, hs⟩, hk⟩
              · simpa [hfh0] using ih v rem' r (hrem' v) pref st knownReach hlen hc hfo hsub (hk v)
              · cases ha
              · have hv_reach : v ∈ st.reachable :=
                  hfo0.reach_mem q v hq hne (Or.inr ⟨s, hrs, hsub0 hs⟩)
                have h := ih v rem' (r - 1) (hrem' v) pref st (insert v knownReach) hlen hc hfo
                  (fun _ => Finset.insert_subset_iff.mpr ⟨hv_reach, hsub0⟩) (hk v)
                simp only [hfh0, Bool.false_eq_true, ↓reduceIte] at h
                refine h.trans (add_le_add le_rfl (ENNReal.div_le_div_right ?_ _))
                exact_mod_cast Nat.add_le_add (Nat.mul_le_mul_left _ (Nat.sub_le _ _))
                  (Nat.div_le_div_right (Nat.mul_le_mul (Nat.sub_le _ _) (by omega)))
          | none =>
              have hpeel :
                  (∫⁻ suff : List Digest32,
                    combPhi (spartanCombEval (pref ++ suff) (liftM (Sha256ROSpec.query q) >>= k) st).2
                    ∂𝒟[sampleList (Ans := Digest32) (rem' + 1)]) =
                  ∫⁻ d : Digest32,
                    (∫⁻ suff' : List Digest32,
                      combPhi (spartanCombEval ((pref ++ [d]) ++ suff') (k d)
                        (spartanCombStep q d st)).2
                      ∂𝒟[sampleList (Ans := Digest32) rem'])
                    ∂𝒟[($ᵗ Digest32 : ProbComp Digest32)] := by
                have hsmp : (sampleList (Ans := Digest32) (rem' + 1)) =
                    (do let d ← $ᵗ Digest32; let suff' ← sampleList rem'; pure (d :: suff')) := rfl
                rw [hsmp, lintegral_evalDist_bind_of_discrete _ _ Measurable.of_discrete]
                refine MeasureTheory.lintegral_congr fun d => ?_
                rw [lintegral_evalDist_bind_of_discrete _ _ Measurable.of_discrete]
                refine MeasureTheory.lintegral_congr_ae (evalDist.ae_of_forall_mem_support _ _
                  MeasurableSet.of_discrete fun suff' _ => ?_)
                dsimp only
                rw [evalDist_pure, MeasureTheory.lintegral_dirac, spartanCombEval_query_bind, hq]
                dsimp only
                have hget : (pref ++ d :: suff').getD st.realized.size default = d := by
                  rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by omega), hlen,
                    Nat.sub_self, List.getElem?_cons_zero]; rfl
                rw [hget, List.append_assoc, List.singleton_append]
              rw [hpeel]
              have hc_ext : ∀ d : Digest32, CombCacheTapeInv (pref ++ [d]) st := fun d =>
                ⟨hc.none_iff, fun q' b hb => by
                  obtain ⟨hlt, hcq', hreal⟩ := hc.births_ok q' b hb
                  have hget : (pref ++ [d]).getD b default = pref.getD b default := by
                    rw [List.getD_eq_getElem?_getD, List.getElem?_append_left (by omega), List.getD_eq_getElem?_getD]
                  exact ⟨hlt, hget.symm ▸ hcq', hget.symm ▸ hreal⟩⟩
              have hget_end : ∀ d : Digest32, (pref ++ [d]).getD st.realized.size default = d := fun d => by
                rw [hlen, List.getD_eq_getElem?_getD, List.getElem?_append_right le_rfl, Nat.sub_self]; rfl
              rw [isSpartanVerifierBound_query_bind] at hvb
              rcases hvb with ⟨_, s, ctr, hex, _, hk⟩ | ⟨ha, _⟩ | ⟨_, hne, hnf, hrpos, ⟨s, hrs, hs⟩, hk⟩
              · -- Expand query: ZERO cost, ZERO `rForb` growth!
                have hexq : isExpandQuery q = true := by simp [isExpandQuery, hex]
                have hnf_exp : isFirstRatchetQuery ["outer_tau"] q = false := by
                  simp [isFirstRatchetQuery, hexq]
                have hPerD : ∀ d : Digest32,
                    (∫⁻ suff' : List Digest32,
                      combPhi (spartanCombEval ((pref ++ [d]) ++ suff') (k d)
                        (spartanCombStep q d st)).2
                      ∂𝒟[sampleList (Ans := Digest32) rem']) ≤
                    combPhi st + ((st.rForb.card * r + r * (r - 1) / 2 : Nat) : ℝ≥0∞) / (2 ^ 256 : ℝ≥0∞) := by
                  intro d
                  have hfh_step : (spartanCombStep q d st).rForbHit = false := by
                    simp [spartanCombStep, hfh0, hexq]
                  have hphi_step : combPhi (spartanCombStep q d st) = combPhi st := by
                    simp [combPhi, spartanCombStep, hfh0, hexq, hnf_exp]
                  have hrForb_step : (spartanCombStep q d st).rForb = st.rForb := by
                    dsimp only [spartanCombStep]; simp [hexq]
                  have hreach_step : (spartanCombStep q d st).reachable = st.reachable := by
                    dsimp only [spartanCombStep]; simp [hexq]
                  have hc1 := hget_end d ▸ combCacheTapeInv_step (pref ++ [d]) q st hq (hc_ext d)
                  have hfo1 : (spartanCombStep q d st).rForbHit = false → SpartanCombInv (spartanCombStep q d st) :=
                    fun hf => by
                      have hstep_fo := spartanCombInv_step (pref ++ [d]) q st hq (hc_ext d) hfo0
                      rw [hget_end d] at hstep_fo; exact hstep_fo hf
                  have h := ih d rem' r (hrem' d) (pref ++ [d]) (spartanCombStep q d st) knownReach
                    (by dsimp only [spartanCombStep]; rw [Array.size_push, List.length_append, hlen]; rfl)
                    hc1 hfo1 (fun _ => hreach_step.symm ▸ hsub0) (hk d)
                  simpa [hfh_step, hphi_step, hrForb_step] using h
                refine (MeasureTheory.lintegral_mono hPerD).trans ?_
                rw [MeasureTheory.lintegral_const, evalDist_apply_univ_eq_one, mul_one]
              · cases ha
              · -- Subsequent ratchet query: `isFirstRatchetQuery = false`, `r → r - 1`
                have hReachCond : (!isExpandQuery q && (isFirstRatchetQuery ["outer_tau"] q ||
                    match ratchetSeedOf q with | some s => decide (s ∈ st.reachable) | none => false)) = true := by
                  simp only [Bool.and_eq_true, Bool.or_eq_true]
                  exact ⟨hne, Or.inr (by rw [hrs]; exact decide_eq_true (hsub0 hs))⟩
                set tailB : ℝ≥0∞ :=
                  (((st.rForb.card + 1) * (r - 1) + (r - 1) * (r - 1 - 1) / 2 : Nat) : ℝ≥0∞) /
                    (2 ^ 256 : ℝ≥0∞)
                have hPerD : ∀ d : Digest32,
                    (∫⁻ suff' : List Digest32,
                      combPhi (spartanCombEval ((pref ++ [d]) ++ suff') (k d)
                        (spartanCombStep q d st)).2
                      ∂𝒟[sampleList (Ans := Digest32) rem']) ≤
                    combPhi st + (if d ∈ st.rForb then (1 : ℝ≥0∞) else 0) + tailB := by
                  intro d
                  have hroot_step : (spartanCombStep q d st).rootExpHit = st.rootExpHit := by
                    simp [spartanCombStep, hnf]
                  by_cases hd : d ∈ st.rForb
                  · have hfh_step : (spartanCombStep q d st).rForbHit = true := by
                      have hne' : isExpandQuery q = false := by simpa using hne
                      dsimp only [spartanCombStep]; simp [hne', hd]
                    have hcon : ∀ suff', combPhi (spartanCombEval ((pref ++ [d]) ++ suff') (k d)
                        (spartanCombStep q d st)).2 = combPhi (spartanCombStep q d st) := fun suff' =>
                      spartanCombEval_combPhi_eq_of_allowRoot_false_rForbHit _ _ (r - 1) (insert d knownReach)
                        _ (hk d) hfh_step
                    simp_rw [hcon]
                    rw [MeasureTheory.lintegral_const, evalDist_apply_univ_eq_one, mul_one]
                    have hphi_eq : combPhi (spartanCombStep q d st) = combPhi st + 1 := by
                      simp only [combPhi, hfh_step, hfh0, hroot_step, ↓reduceIte, Bool.false_eq_true, zero_add]
                      ring
                    rw [hphi_eq, ite_eq_left hd]
                    exact le_self_add
                  · have hfh_step : (spartanCombStep q d st).rForbHit = false := by
                      simp [spartanCombStep, hfh0, hd]
                    have hphi_eq : combPhi (spartanCombStep q d st) = combPhi st := by
                      simp [combPhi, hfh_step, hfh0, hroot_step]
                    have hreach_step : (spartanCombStep q d st).reachable = insert d st.reachable := by
                      dsimp only [spartanCombStep]; rw [ite_eq_left hReachCond]
                    have hc1 := hget_end d ▸ combCacheTapeInv_step (pref ++ [d]) q st hq (hc_ext d)
                    have hfo1 : (spartanCombStep q d st).rForbHit = false → SpartanCombInv (spartanCombStep q d st) :=
                      fun hf => by
                        have hstep_fo := spartanCombInv_step (pref ++ [d]) q st hq (hc_ext d) hfo0
                        rw [hget_end d] at hstep_fo; exact hstep_fo hf
                    have h := ih d rem' (r - 1) (hrem' d) (pref ++ [d]) (spartanCombStep q d st)
                      (insert d knownReach)
                      (by dsimp only [spartanCombStep]; rw [Array.size_push, List.length_append, hlen]; rfl)
                      hc1 hfo1 (fun _ => hreach_step.symm ▸ Finset.insert_subset_insert d hsub0) (hk d)
                    simp only [hfh_step, hphi_eq, Bool.false_eq_true, ↓reduceIte] at h
                    rw [ite_eq_right hd, add_zero]
                    refine h.trans (add_le_add le_rfl (ENNReal.div_le_div_right ?_ _))
                    exact_mod_cast Nat.add_le_add_right
                      (Nat.mul_le_mul_right (r - 1) (spartanCombStep_rForb_card_le q d st)) _
                refine (MeasureTheory.lintegral_mono hPerD).trans ?_
                have hadd : (fun d : Digest32 => combPhi st + (if d ∈ st.rForb then (1 : ℝ≥0∞) else 0) + tailB) =
                    fun d : Digest32 => (if d ∈ st.rForb then (1 : ℝ≥0∞) else 0) + (combPhi st + tailB) := by
                  funext d; ring
                rw [hadd, MeasureTheory.lintegral_add_right _ measurable_const,
                  MeasureTheory.lintegral_const, evalDist_apply_univ_eq_one, mul_one,
                  lintegral_uniformDigest32_mem_finset]
                dsimp only [tailB]
                rw [← add_assoc, add_comm ((st.rForb.card : ℝ≥0∞) / (2 ^ 256 : ℝ≥0∞)) (combPhi st),
                  add_assoc, ← ENNReal.add_div, ← Nat.cast_add, comb_tri_step st.rForb.card r hrpos]

/-- Verifier `allowRoot = true` combined-potential martingale bound. -/
lemma lintegral_spartanCombEval_verifier_true_le {α : Type} (oa : OracleComp Sha256ROSpec α) :
    ∀ (rem r : Nat), OracleComp.IsTotalQueryBound oa rem →
    ∀ (pref : List Digest32) (st : SpartanCombState),
      st.realized.size = pref.length →
      CombCacheTapeInv pref st →
      (st.rForbHit = false → SpartanCombInv st) →
      IsSpartanVerifierBound oa r true ∅ →
      let : MeasurableSpace (List Digest32) := ⊤
      (∫⁻ suff : List Digest32,
          combPhi (spartanCombEval (pref ++ suff) oa st).2
        ∂𝒟[sampleList (Ans := Digest32) rem]) ≤
        combPhi st +
          (((st.rForb.card + st.expSeeds.card) * r + r * (r - 1) / 2 : Nat) : ℝ≥0∞) /
            (2 ^ 256 : ℝ≥0∞) := by
  let : MeasurableSpace Digest32 := ⊤
  induction oa using OracleComp.inductionOn with
  | pure x =>
      intro rem r _ pref st _ _ _ _ _
      simp only [spartanCombEval_pure, MeasureTheory.lintegral_const, evalDist_apply_univ_eq_one, mul_one]
      exact le_self_add
  | query_bind q k _ =>
      intro rem r hrem pref st hlen hc hfo hvb _
      rw [isTotalQueryBound_query_bind_iff] at hrem
      have hpos : 0 < rem := hrem.1
      obtain ⟨rem', rfl⟩ : ∃ rem', rem = rem' + 1 := ⟨rem - 1, by omega⟩
      have hrem' : ∀ v, OracleComp.IsTotalQueryBound (k v) rem' := fun v => by simpa using hrem.2 v
      rw [isSpartanVerifierBound_query_bind] at hvb
      rcases hvb with ⟨ha, _⟩ | ⟨_, hne, hf, hrpos, hk⟩ | ⟨ha, _⟩
      · cases ha
      · set M := st.rForb.card + st.expSeeds.card
        cases hq : st.cache q with
        | some v =>
            have hdrop :
                (∫⁻ suff : List Digest32,
                  combPhi (spartanCombEval (pref ++ suff) (liftM (Sha256ROSpec.query q) >>= k) st).2
                  ∂𝒟[sampleList (Ans := Digest32) (rem' + 1)]) =
                (∫⁻ suff : List Digest32,
                  combPhi (spartanCombEval (pref ++ suff) (k v) st).2
                  ∂𝒟[sampleList (Ans := Digest32) rem']) := by
              have heqv := evalDistEq_sampleList_add (Ans := Digest32) rem' 1
              rw [heqv.evalDist_eq, lintegral_evalDist_bind_of_discrete _ _ Measurable.of_discrete]
              refine MeasureTheory.lintegral_congr_ae (evalDist.ae_of_forall_mem_support _ _
                MeasurableSet.of_discrete fun s1 hs1 => ?_)
              have hs1_len := length_of_mem_support_sampleList rem' s1 hs1
              dsimp only
              rw [lintegral_evalDist_bind_of_discrete _ _ Measurable.of_discrete]
              have hc1 : ∀ s2 ∈ support (sampleList (Ans := Digest32) 1),
                  (∫⁻ y : List Digest32,
                    combPhi (spartanCombEval (pref ++ y) (liftM (Sha256ROSpec.query q) >>= k) st).2
                    ∂𝒟[(pure (s1 ++ s2) : ProbComp (List Digest32))]) =
                  combPhi (spartanCombEval (pref ++ s1) (k v) st).2 := by
                intro s2 _
                rw [evalDist_pure, MeasureTheory.lintegral_dirac, spartanCombEval_query_bind, hq]
                dsimp only
                rw [← List.append_assoc,
                  spartanCombEval_append_extra (k v) rem' (hrem' v) (pref ++ s1) s2 st
                    (by simp [hlen, hs1_len])]
              rw [MeasureTheory.lintegral_congr_ae (evalDist.ae_of_forall_mem_support _ _
                MeasurableSet.of_discrete hc1), MeasureTheory.lintegral_const,
                evalDist_apply_univ_eq_one, mul_one]
            rw [hdrop]
            have hsubV : st.rForbHit = false → insert v ∅ ⊆ st.reachable := fun hfh =>
              Finset.singleton_subset_iff.mpr ((hfo hfh).reach_mem q v hq hne (Or.inl hf))
            have h := lintegral_spartanCombEval_verifier_false_le (k v) rem' (r - 1) (hrem' v)
              pref st (insert v ∅) hlen hc hfo hsubV (hk v)
            refine h.trans (add_le_add le_rfl ?_)
            cases st.rForbHit
            · simp only [Bool.false_eq_true, ↓reduceIte]
              refine ENNReal.div_le_div_right ?_ _
              exact_mod_cast Nat.add_le_add
                (Nat.mul_le_mul (Nat.le_add_right _ _) (Nat.sub_le _ _))
                (Nat.div_le_div_right (Nat.mul_le_mul (Nat.sub_le _ _) (by omega)))
            · simp
        | none =>
            have hpeel :
                (∫⁻ suff : List Digest32,
                  combPhi (spartanCombEval (pref ++ suff) (liftM (Sha256ROSpec.query q) >>= k) st).2
                  ∂𝒟[sampleList (Ans := Digest32) (rem' + 1)]) =
                ∫⁻ d : Digest32,
                  (∫⁻ suff' : List Digest32,
                    combPhi (spartanCombEval ((pref ++ [d]) ++ suff') (k d)
                      (spartanCombStep q d st)).2
                    ∂𝒟[sampleList (Ans := Digest32) rem'])
                  ∂𝒟[($ᵗ Digest32 : ProbComp Digest32)] := by
              have hsmp : (sampleList (Ans := Digest32) (rem' + 1)) =
                  (do let d ← $ᵗ Digest32; let suff' ← sampleList rem'; pure (d :: suff')) := rfl
              rw [hsmp, lintegral_evalDist_bind_of_discrete _ _ Measurable.of_discrete]
              refine MeasureTheory.lintegral_congr fun d => ?_
              rw [lintegral_evalDist_bind_of_discrete _ _ Measurable.of_discrete]
              refine MeasureTheory.lintegral_congr_ae (evalDist.ae_of_forall_mem_support _ _
                MeasurableSet.of_discrete fun suff' _ => ?_)
              dsimp only
              rw [evalDist_pure, MeasureTheory.lintegral_dirac, spartanCombEval_query_bind, hq]
              dsimp only
              have hget : (pref ++ d :: suff').getD st.realized.size default = d := by
                rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by omega), hlen,
                  Nat.sub_self, List.getElem?_cons_zero]; rfl
              rw [hget, List.append_assoc, List.singleton_append]
            rw [hpeel]
            have hc_ext : ∀ d : Digest32, CombCacheTapeInv (pref ++ [d]) st := fun d =>
              ⟨hc.none_iff, fun q' b hb => by
                obtain ⟨hlt, hcq', hreal⟩ := hc.births_ok q' b hb
                have hget : (pref ++ [d]).getD b default = pref.getD b default := by
                  rw [List.getD_eq_getElem?_getD, List.getElem?_append_left (by omega), List.getD_eq_getElem?_getD]
                exact ⟨hlt, hget.symm ▸ hcq', hget.symm ▸ hreal⟩⟩
            have hget_end : ∀ d : Digest32, (pref ++ [d]).getD st.realized.size default = d := fun d => by
              rw [hlen, List.getD_eq_getElem?_getD, List.getElem?_append_right le_rfl, Nat.sub_self]; rfl
            set tailB : ℝ≥0∞ :=
              (((M + 1) * (r - 1) + (r - 1) * (r - 1 - 1) / 2 : Nat) : ℝ≥0∞) / (2 ^ 256 : ℝ≥0∞)
            have hPerD : ∀ d : Digest32,
                (∫⁻ suff' : List Digest32,
                  combPhi (spartanCombEval ((pref ++ [d]) ++ suff') (k d)
                    (spartanCombStep q d st)).2
                  ∂𝒟[sampleList (Ans := Digest32) rem']) ≤
                combPhi st + (if d ∈ st.rForb then (1 : ℝ≥0∞) else 0) +
                  (if d ∈ st.expSeeds then (1 : ℝ≥0∞) else 0) + tailB := by
              intro d
              have hReachCond : (!isExpandQuery q && (isFirstRatchetQuery ["outer_tau"] q ||
                  match ratchetSeedOf q with | some s => decide (s ∈ st.reachable) | none => false)) = true := by
                have hne' : isExpandQuery q = false := by simpa using hne
                simp [hne', hf]
              have hreach_step : (spartanCombStep q d st).reachable = insert d st.reachable := by
                dsimp only [spartanCombStep]; rw [ite_eq_left hReachCond]
              have hc1 := hget_end d ▸ combCacheTapeInv_step (pref ++ [d]) q st hq (hc_ext d)
              have hfo1 : (spartanCombStep q d st).rForbHit = false → SpartanCombInv (spartanCombStep q d st) := by
                intro hnf
                have hstF : st.rForbHit = false := by
                  by_contra ht
                  have htr := Bool.eq_true_of_not_eq_false ht
                  have : (spartanCombStep q d st).rForbHit = true := by simp [spartanCombStep, htr]
                  rw [hnf] at this; cases this
                have hstep_fo := spartanCombInv_step (pref ++ [d]) q st hq (hc_ext d) (hfo hstF)
                rw [hget_end d] at hstep_fo; exact hstep_fo hnf
              have h := lintegral_spartanCombEval_verifier_false_le (k d) rem' (r - 1) (hrem' d)
                (pref ++ [d]) (spartanCombStep q d st) (insert d ∅)
                (by dsimp only [spartanCombStep]; rw [Array.size_push, List.length_append, hlen]; rfl)
                hc1 hfo1 (fun _ => hreach_step.symm ▸ Finset.insert_subset_insert d (Finset.empty_subset _))
                (hk d)
              refine h.trans (add_le_add (spartanCombStep_combPhi_le q d st) ?_)
              cases (spartanCombStep q d st).rForbHit
              · simp only [Bool.false_eq_true, ↓reduceIte]
                refine ENNReal.div_le_div_right ?_ _
                have hcard : (spartanCombStep q d st).rForb.card ≤ M + 1 :=
                  (spartanCombStep_rForb_card_le q d st).trans (by dsimp only [M]; omega)
                exact_mod_cast Nat.add_le_add_right (Nat.mul_le_mul_right (r - 1) hcard) _
              · simp
            refine (MeasureTheory.lintegral_mono hPerD).trans ?_
            have hrearr : (fun d : Digest32 => combPhi st + (if d ∈ st.rForb then (1 : ℝ≥0∞) else 0) +
                (if d ∈ st.expSeeds then (1 : ℝ≥0∞) else 0) + tailB) =
                fun d : Digest32 => ((if d ∈ st.rForb then (1 : ℝ≥0∞) else 0) +
                  (if d ∈ st.expSeeds then (1 : ℝ≥0∞) else 0)) + (combPhi st + tailB) := by
              funext d; ring
            rw [hrearr, MeasureTheory.lintegral_add_right _ measurable_const,
              MeasureTheory.lintegral_add_left Measurable.of_discrete,
              MeasureTheory.lintegral_const, evalDist_apply_univ_eq_one, mul_one,
              lintegral_uniformDigest32_mem_finset, lintegral_uniformDigest32_mem_finset]
            dsimp only [tailB]
            rw [← ENNReal.add_div, ← Nat.cast_add]
            change ((M : Nat) : ℝ≥0∞) / (2 ^ 256 : ℝ≥0∞) + _ ≤ _
            rw [← add_assoc, add_comm ((M : ℝ≥0∞) / (2 ^ 256 : ℝ≥0∞)) (combPhi st),
              add_assoc, ← ENNReal.add_div, ← Nat.cast_add, comb_tri_step M r hrpos]
      · cases ha

/-- Prover + verifier combined-potential martingale bound. -/
lemma lintegral_spartanCombEval_proverVerif_le {α β : Type}
    (prover : OracleComp Sha256ROSpec α) (verif : α → OracleComp Sha256ROSpec β)
    (remV R : Nat)
    (hV : ∀ x, OracleComp.IsTotalQueryBound (verif x) remV)
    (hRV : ∀ x, IsSpartanVerifierBound (verif x) R true ∅) :
    ∀ (Q : Nat), OracleComp.IsTotalQueryBound prover Q →
    ∀ (pref : List Digest32) (st : SpartanCombState),
      st.realized.size = pref.length →
      CombCacheTapeInv pref st →
      (st.rForbHit = false → SpartanCombInv st) →
      let : MeasurableSpace (List Digest32) := ⊤
      (∫⁻ suff : List Digest32,
          combPhi (spartanCombEval (pref ++ suff) (prover >>= verif) st).2
        ∂𝒟[sampleList (Ans := Digest32) (Q + remV)]) ≤
        combPhi st +
          (((st.rForb.card + st.expSeeds.card) * (Q + R) + (Q + R) * (Q + R - 1) / 2 : Nat) : ℝ≥0∞) /
            (2 ^ 256 : ℝ≥0∞) := by
  let : MeasurableSpace Digest32 := ⊤
  induction prover using OracleComp.inductionOn with
  | pure x =>
      intro Q _ pref st hlen hc hfo _
      simp only [pure_bind]
      have hdrop :
          (∫⁻ suff : List Digest32,
            combPhi (spartanCombEval (pref ++ suff) (verif x) st).2
            ∂𝒟[sampleList (Ans := Digest32) (Q + remV)]) =
          (∫⁻ suff : List Digest32,
            combPhi (spartanCombEval (pref ++ suff) (verif x) st).2
            ∂𝒟[sampleList (Ans := Digest32) remV]) := by
        have heqv := evalDistEq_sampleList_add (Ans := Digest32) remV Q
        rw [Nat.add_comm Q remV, heqv.evalDist_eq,
          lintegral_evalDist_bind_of_discrete _ _ Measurable.of_discrete]
        refine MeasureTheory.lintegral_congr_ae (evalDist.ae_of_forall_mem_support _ _
          MeasurableSet.of_discrete fun s1 hs1 => ?_)
        have hs1_len := length_of_mem_support_sampleList remV s1 hs1
        dsimp only
        rw [lintegral_evalDist_bind_of_discrete _ _ Measurable.of_discrete]
        have hc1 : ∀ s2 ∈ support (sampleList (Ans := Digest32) Q),
            (∫⁻ y : List Digest32,
              combPhi (spartanCombEval (pref ++ y) (verif x) st).2
              ∂𝒟[(pure (s1 ++ s2) : ProbComp (List Digest32))]) =
            combPhi (spartanCombEval (pref ++ s1) (verif x) st).2 := by
          intro s2 _
          rw [evalDist_pure, MeasureTheory.lintegral_dirac, ← List.append_assoc,
            spartanCombEval_append_extra (verif x) remV (hV x) (pref ++ s1) s2 st
              (by simp [hlen, hs1_len])]
        rw [MeasureTheory.lintegral_congr_ae (evalDist.ae_of_forall_mem_support _ _
          MeasurableSet.of_discrete hc1), MeasureTheory.lintegral_const,
          evalDist_apply_univ_eq_one, mul_one]
      rw [hdrop]
      refine (lintegral_spartanCombEval_verifier_true_le (verif x) remV R (hV x) pref st hlen hc hfo (hRV x)).trans ?_
      refine add_le_add le_rfl (ENNReal.div_le_div_right ?_ _)
      exact_mod_cast Nat.add_le_add (Nat.mul_le_mul_left _ (Nat.le_add_left R Q))
        (Nat.div_le_div_right (Nat.mul_le_mul (Nat.le_add_left R Q) (by omega)))
  | query_bind q k ih =>
      intro Q hQ pref st hlen hc hfo _
      rw [isTotalQueryBound_query_bind_iff] at hQ
      have hpos : 0 < Q := hQ.1
      obtain ⟨Q', rfl⟩ : ∃ Q', Q = Q' + 1 := ⟨Q - 1, by omega⟩
      have hQ' : ∀ v, OracleComp.IsTotalQueryBound (k v) Q' := fun v => by simpa using hQ.2 v
      rw [bind_assoc]
      set M := st.rForb.card + st.expSeeds.card
      cases hq : st.cache q with
      | some v =>
          have hdrop :
              (∫⁻ suff : List Digest32,
                combPhi (spartanCombEval (pref ++ suff) (liftM (Sha256ROSpec.query q) >>= fun v => k v >>= verif) st).2
                ∂𝒟[sampleList (Ans := Digest32) (Q' + 1 + remV)]) =
              (∫⁻ suff : List Digest32,
                combPhi (spartanCombEval (pref ++ suff) (k v >>= verif) st).2
                ∂𝒟[sampleList (Ans := Digest32) (Q' + remV)]) := by
            have heqv := evalDistEq_sampleList_add (Ans := Digest32) (Q' + remV) 1
            rw [show Q' + 1 + remV = (Q' + remV) + 1 by omega, heqv.evalDist_eq,
              lintegral_evalDist_bind_of_discrete _ _ Measurable.of_discrete]
            refine MeasureTheory.lintegral_congr_ae (evalDist.ae_of_forall_mem_support _ _
              MeasurableSet.of_discrete fun s1 hs1 => ?_)
            have hs1_len := length_of_mem_support_sampleList (Q' + remV) s1 hs1
            dsimp only
            rw [lintegral_evalDist_bind_of_discrete _ _ Measurable.of_discrete]
            have hc1 : ∀ s2 ∈ support (sampleList (Ans := Digest32) 1),
                (∫⁻ y : List Digest32,
                  combPhi (spartanCombEval (pref ++ y) (liftM (Sha256ROSpec.query q) >>= fun v => k v >>= verif) st).2
                  ∂𝒟[(pure (s1 ++ s2) : ProbComp (List Digest32))]) =
                combPhi (spartanCombEval (pref ++ s1) (k v >>= verif) st).2 := by
              intro s2 _
              rw [evalDist_pure, MeasureTheory.lintegral_dirac, spartanCombEval_query_bind, hq]
              dsimp only
              rw [← List.append_assoc,
                spartanCombEval_append_extra (k v >>= verif) (Q' + remV)
                  (isTotalQueryBound_bind (hQ' v) hV) (pref ++ s1) s2 st (by simp [hlen, hs1_len])]
            rw [MeasureTheory.lintegral_congr_ae (evalDist.ae_of_forall_mem_support _ _
              MeasurableSet.of_discrete hc1), MeasureTheory.lintegral_const,
              evalDist_apply_univ_eq_one, mul_one]
          rw [hdrop]
          refine (ih v Q' (hQ' v) pref st hlen hc hfo).trans (add_le_add le_rfl (ENNReal.div_le_div_right ?_ _))
          exact_mod_cast Nat.add_le_add (Nat.mul_le_mul_left _ (by omega))
            (Nat.div_le_div_right (Nat.mul_le_mul (by omega) (by omega)))
      | none =>
          have hpeel :
              (∫⁻ suff : List Digest32,
                combPhi (spartanCombEval (pref ++ suff) (liftM (Sha256ROSpec.query q) >>= fun v => k v >>= verif) st).2
                ∂𝒟[sampleList (Ans := Digest32) (Q' + 1 + remV)]) =
              ∫⁻ d : Digest32,
                (∫⁻ suff' : List Digest32,
                  combPhi (spartanCombEval ((pref ++ [d]) ++ suff') (k d >>= verif)
                    (spartanCombStep q d st)).2
                  ∂𝒟[sampleList (Ans := Digest32) (Q' + remV)])
                ∂𝒟[($ᵗ Digest32 : ProbComp Digest32)] := by
            rw [show Q' + 1 + remV = (Q' + remV) + 1 by omega]
            have hsmp : (sampleList (Ans := Digest32) ((Q' + remV) + 1)) =
                (do let d ← $ᵗ Digest32; let suff' ← sampleList (Q' + remV); pure (d :: suff')) := rfl
            rw [hsmp, lintegral_evalDist_bind_of_discrete _ _ Measurable.of_discrete]
            refine MeasureTheory.lintegral_congr fun d => ?_
            rw [lintegral_evalDist_bind_of_discrete _ _ Measurable.of_discrete]
            refine MeasureTheory.lintegral_congr_ae (evalDist.ae_of_forall_mem_support _ _
              MeasurableSet.of_discrete fun suff' _ => ?_)
            dsimp only
            rw [evalDist_pure, MeasureTheory.lintegral_dirac, spartanCombEval_query_bind, hq]
            dsimp only
            have hget : (pref ++ d :: suff').getD st.realized.size default = d := by
              rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by omega), hlen,
                Nat.sub_self, List.getElem?_cons_zero]; rfl
            rw [hget, List.append_assoc, List.singleton_append]
          rw [hpeel]
          have hc_ext : ∀ d : Digest32, CombCacheTapeInv (pref ++ [d]) st := fun d =>
            ⟨hc.none_iff, fun q' b hb => by
              obtain ⟨hlt, hcq', hreal⟩ := hc.births_ok q' b hb
              have hget : (pref ++ [d]).getD b default = pref.getD b default := by
                rw [List.getD_eq_getElem?_getD, List.getElem?_append_left (by omega), List.getD_eq_getElem?_getD]
              exact ⟨hlt, hget.symm ▸ hcq', hget.symm ▸ hreal⟩⟩
          have hget_end : ∀ d : Digest32, (pref ++ [d]).getD st.realized.size default = d := fun d => by
            rw [hlen, List.getD_eq_getElem?_getD, List.getElem?_append_right le_rfl, Nat.sub_self]; rfl
          set tailB : ℝ≥0∞ :=
            (((M + 1) * (Q' + R) + (Q' + R) * (Q' + R - 1) / 2 : Nat) : ℝ≥0∞) / (2 ^ 256 : ℝ≥0∞)
          have hPerD : ∀ d : Digest32,
              (∫⁻ suff' : List Digest32,
                combPhi (spartanCombEval ((pref ++ [d]) ++ suff') (k d >>= verif)
                  (spartanCombStep q d st)).2
                ∂𝒟[sampleList (Ans := Digest32) (Q' + remV)]) ≤
              combPhi st + (if d ∈ st.rForb then (1 : ℝ≥0∞) else 0) +
                (if d ∈ st.expSeeds then (1 : ℝ≥0∞) else 0) + tailB := by
            intro d
            have hc1 := hget_end d ▸ combCacheTapeInv_step (pref ++ [d]) q st hq (hc_ext d)
            have hfo1 : (spartanCombStep q d st).rForbHit = false → SpartanCombInv (spartanCombStep q d st) := by
              intro hnf
              have hstF : st.rForbHit = false := by
                by_contra ht
                have htr := Bool.eq_true_of_not_eq_false ht
                have : (spartanCombStep q d st).rForbHit = true := by simp [spartanCombStep, htr]
                rw [hnf] at this; cases this
              have hstep_fo := spartanCombInv_step (pref ++ [d]) q st hq (hc_ext d) (hfo hstF)
              rw [hget_end d] at hstep_fo; exact hstep_fo hnf
            have h := ih d Q' (hQ' d) (pref ++ [d]) (spartanCombStep q d st)
              (by dsimp only [spartanCombStep]; rw [Array.size_push, List.length_append, hlen]; rfl)
              hc1 hfo1
            refine h.trans (add_le_add (spartanCombStep_combPhi_le q d st) (ENNReal.div_le_div_right ?_ _))
            exact_mod_cast Nat.add_le_add_right
              (Nat.mul_le_mul_right (Q' + R) (spartanCombStep_card_sum_le q d st)) _
          refine (MeasureTheory.lintegral_mono hPerD).trans ?_
          have hrearr : (fun d : Digest32 => combPhi st + (if d ∈ st.rForb then (1 : ℝ≥0∞) else 0) +
              (if d ∈ st.expSeeds then (1 : ℝ≥0∞) else 0) + tailB) =
              fun d : Digest32 => ((if d ∈ st.rForb then (1 : ℝ≥0∞) else 0) +
                (if d ∈ st.expSeeds then (1 : ℝ≥0∞) else 0)) + (combPhi st + tailB) := by
            funext d; ring
          rw [hrearr, MeasureTheory.lintegral_add_right _ measurable_const,
            MeasureTheory.lintegral_add_left Measurable.of_discrete,
            MeasureTheory.lintegral_const, evalDist_apply_univ_eq_one, mul_one,
            lintegral_uniformDigest32_mem_finset, lintegral_uniformDigest32_mem_finset]
          dsimp only [tailB]
          rw [← ENNReal.add_div, ← Nat.cast_add]
          change ((M : Nat) : ℝ≥0∞) / (2 ^ 256 : ℝ≥0∞) + _ ≤ _
          rw [← add_assoc, add_comm ((M : ℝ≥0∞) / (2 ^ 256 : ℝ≥0∞)) (combPhi st),
            add_assoc, ← ENNReal.add_div, ← Nat.cast_add]
          have hstep_tri : M + ((M + 1) * (Q' + R) + (Q' + R) * (Q' + R - 1) / 2) =
              M * (Q' + 1 + R) + (Q' + 1 + R) * (Q' + 1 + R - 1) / 2 := by
            have h := comb_tri_step M (Q' + 1 + R) (by omega)
            have hsub : Q' + 1 + R - 1 = Q' + R := by omega
            simpa only [hsub] using h
          rw [hstep_tri]

end SpartanAux

/-- 1-copy Combined Martingale bound: the sum `Pr[rForbHit] + Pr[rootExpHit]` pays only ONE copy
of the SHA-256 birthday bound with `R = spartanNumRatchets shape`. -/
theorem spartan_combined_rForb_rootExp_le
    {F Comm Jac CK StdInst RelInst G : Type}
    [FieldModel F] [TranscriptField F] [AddCommGroup G]
    [C : LawfulCommitmentCurve F Comm Jac CK StdInst RelInst G]
    {trOps : ROTranscriptOps F Comm}
    (hOps : LawfulROTranscriptOps F Comm C.ipaOps.affineIsOnCurve trOps)
    (shape : R1CSShape F) (ck : CK) {Q : Nat}
    (detProver : OracleComp Sha256ROSpec (ROTranscript × RelInst × RelaxedR1CSSNARK Comm F))
    (hQ : detProver.IsTotalQueryBound Q) :
    Pr{let ω ← sampleList (Ans := Digest32) (Q + spartanVerifQueryBound shape)}[
        (spartanCombEval ω (spartanProgDet (C := C) trOps shape ck detProver) {}).2.rForbHit = true] +
      Pr{let ω ← sampleList (Ans := Digest32) (Q + spartanVerifQueryBound shape)}[
        (spartanCombEval ω (spartanProgDet (C := C) trOps shape ck detProver) {}).2.rootExpHit = true] ≤
      (((Q + spartanNumRatchets shape) * (Q + spartanNumRatchets shape - 1) / 2 : Nat) : ℝ≥0∞) /
        (2 ^ 256 : ℝ≥0∞) := by
  let : MeasurableSpace (List Digest32) := ⊤
  set prog := spartanProgDet (C := C) trOps shape ck detProver
  have h1 : Pr{let ω ← sampleList (Ans := Digest32) (Q + spartanVerifQueryBound shape)}[
        (spartanCombEval ω prog {}).2.rForbHit = true] =
      ∫⁻ ω, (if (spartanCombEval ω prog {}).2.rForbHit = true then (1 : ℝ≥0∞) else 0)
        ∂𝒟[sampleList (Ans := Digest32) (Q + spartanVerifQueryBound shape)] := by
    rw [prEvent_eq_evalDist_of_discrete, ← MeasureTheory.lintegral_indicator_one MeasurableSet.of_discrete]
    refine MeasureTheory.lintegral_congr fun ω => ?_
    by_cases h : (spartanCombEval ω prog {}).2.rForbHit = true <;> simp [Set.indicator, h]
  have h2 : Pr{let ω ← sampleList (Ans := Digest32) (Q + spartanVerifQueryBound shape)}[
        (spartanCombEval ω prog {}).2.rootExpHit = true] =
      ∫⁻ ω, (if (spartanCombEval ω prog {}).2.rootExpHit = true then (1 : ℝ≥0∞) else 0)
        ∂𝒟[sampleList (Ans := Digest32) (Q + spartanVerifQueryBound shape)] := by
    rw [prEvent_eq_evalDist_of_discrete, ← MeasureTheory.lintegral_indicator_one MeasurableSet.of_discrete]
    refine MeasureTheory.lintegral_congr fun ω => ?_
    by_cases h : (spartanCombEval ω prog {}).2.rootExpHit = true <;> simp [Set.indicator, h]
  rw [h1, h2, ← MeasureTheory.lintegral_add_left Measurable.of_discrete]
  have hB := SpartanAux.lintegral_spartanCombEval_proverVerif_le detProver
    (spartanVerifDet (C := C) trOps shape ck)
    (spartanVerifQueryBound shape) (spartanNumRatchets shape)
    (isTotalQueryBound_spartanVerifDet hOps shape ck)
    (SpartanAux.isSpartanVerifierBound_spartanVerifDet hOps shape ck)
    Q hQ [] {} rfl (SpartanAux.combCacheTapeInv_empty []) (fun _ => SpartanAux.spartanCombInv_empty)
  simpa [SpartanAux.combPhi, prog, spartanProgDet] using hB

namespace SpartanAux

lemma listStrictlyInc_of_spartanCombInv (ω : List Digest32) (stF : SpartanCombState)
    (hCT : CombCacheTapeInv ω stF) (hComb : SpartanCombInv stF)
    (R : Nat) (_hRPos : 0 < R) (qs : List ByteArray) (bs : List Nat) (hBsLen : bs.length = R)
    (hBirth : ∀ i : Fin R,
      stF.births (qs.getD i.val ByteArray.empty) = some (bs.getD i.val 0) ∧
      (!isExpandQuery (qs.getD i.val ByteArray.empty)) = true)
    (hStep : ∀ (i : Nat), i + 1 < R →
      ratchetSeedOf (qs.getD (i + 1) ByteArray.empty) = some (ω.getD (bs.getD i 0) default))
    (hQ0 : isFirstRatchetQuery ["outer_tau"] (qs.getD 0 ByteArray.empty) = true)
    (hQi : ∀ (i : Nat), i < R → 0 < i →
      isFirstRatchetQuery ["outer_tau"] (qs.getD i ByteArray.empty) = false) :
    listStrictlyInc bs = true := by
  have hReachAt : ∀ (i : Nat), i < R → ω.getD (bs.getD i 0) default ∈ stF.reachable := by
    intro i
    induction i with
    | zero =>
        intro hi
        obtain ⟨hb0, hne0⟩ := hBirth ⟨0, hi⟩
        exact hComb.reach_mem _ _ (hCT.births_ok _ _ hb0).2.1 hne0 (Or.inl hQ0)
    | succ m ih =>
        intro hi
        obtain ⟨hb, hne⟩ := hBirth ⟨m + 1, hi⟩
        exact hComb.reach_mem _ _ (hCT.births_ok _ _ hb).2.1 hne
          (Or.inr ⟨ω.getD (bs.getD m 0) default, hStep m hi, ih (by omega)⟩)
  have hAdj : ∀ (i : Nat) (hi : i + 1 < bs.length), bs[i]'(by omega) < bs[i + 1]'hi := by
    intro i hi
    have hi1 : i + 1 < R := by omega
    have hi0 : i < R := by omega
    obtain ⟨hb1, hne1⟩ := hBirth ⟨i, hi0⟩
    obtain ⟨hb2, hne2⟩ := hBirth ⟨i + 1, hi1⟩
    have hc1 := (hCT.births_ok _ _ hb1).2.1
    have hc2 := (hCT.births_ok _ _ hb2).2.1
    have hnf2 : (!isFirstRatchetQuery ["outer_tau"] (qs.getD (i + 1) ByteArray.empty)) = true := by
      rw [hQi (i + 1) hi1 (by omega)]; rfl
    have hReach1 : isFirstRatchetQuery ["outer_tau"] (qs.getD i ByteArray.empty) = true ∨
        ∃ s, ratchetSeedOf (qs.getD i ByteArray.empty) = some s ∧ s ∈ stF.reachable := by
      cases i with
      | zero => exact Or.inl hQ0
      | succ m => exact Or.inr ⟨ω.getD (bs.getD m 0) default, hStep m hi0, hReachAt m (by omega)⟩
    obtain ⟨b1, b2, hbb1, hbb2, hlt⟩ := hComb.ratchet_order_lt
      (qs.getD i ByteArray.empty) (ω.getD (bs.getD i 0) default) hc1 hne1 hReach1
      (qs.getD (i + 1) ByteArray.empty) (by rw [hc2]; simp) hne2 hnf2 (hStep i hi1)
    have heq1 : b1 = bs.getD i 0 := Option.some.inj (hbb1.symm.trans hb1)
    have heq2 : b2 = bs.getD (i + 1) 0 := Option.some.inj (hbb2.symm.trans hb2)
    have hg1 : bs.getD i 0 = bs[i]'(by omega) := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega)]; rfl
    have hg2 : bs.getD (i + 1) 0 = bs[i + 1]'hi := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]; rfl
    omega
  have hAux : ∀ (l : List Nat), (∀ i (hi : i + 1 < l.length), l[i]'(by omega) < l[i + 1]'hi) →
      listStrictlyInc l = true := by
    intro l
    induction l with
    | nil => intro _; rfl
    | cons a tl ih =>
        intro hall
        cases tl with
        | nil => rfl
        | cons b rest =>
            simp only [listStrictlyInc, Bool.and_eq_true, decide_eq_true_eq]
            refine ⟨hall 0 (by simp), ih fun i hi => ?_⟩
            exact hall (i + 1) (Nat.succ_lt_succ hi)
  exact hAux bs hAdj

lemma spartan_slotsThroughC_length {F : Type} {sX sY k : Nat}
    (df : DecodedSpartanFull F sX sY k) :
    df.toStage4.slotsThroughC.length = sX + sY + 2 * k + 6 := by
  dsimp only [DecodedStage4.slotsThroughC, DecodedStage4.slotsThroughW,
    DecodedStage4.slotsThroughAlpha, DecodedSpartanFull.toStage4]
  simp only [List.length_append, List.length_cons, List.length_nil, List.length_map,
    List.length_finRange, ↓reduceIte]
  omega

end SpartanAux

/-- Consequence 1 of the 1-copy Combined Martingale: `rForbHit = false` implies the entire
Stages 1–4 ratchet slot chain `slotsThroughC` is strictly increasing. -/
theorem spartan_slotsThroughC_strictlyInc_of_not_rForbHit
    {F Comm Jac CK StdInst RelInst G : Type}
    [FieldModel F] [TranscriptField F] [AddCommGroup G]
    [C : LawfulCommitmentCurve F Comm Jac CK StdInst RelInst G]
    {trOps : ROTranscriptOps F Comm}
    (hOps : LawfulROTranscriptOps F Comm C.ipaOps.affineIsOnCurve trOps)
    (shape : R1CSShape F) (ck : CK)
    (detProver : OracleComp Sha256ROSpec (ROTranscript × RelInst × RelaxedR1CSSNARK Comm F))
    (ω : List Digest32) (v : Stage4View (F × Array F × RelaxedR1CSSNARK Unit F))
    (td : SpartanTraceData (C := C) hOps shape ck detProver ω v)
    (hNoR : (spartanCombEval ω (spartanProgDet (C := C) trOps shape ck detProver) {}).2.rForbHit = false) :
    listStrictlyInc td.df.toStage4.slotsThroughC = true := by
  set prog := spartanProgDet (C := C) trOps shape ck detProver
  have hDetEq := spartanCombEval_detEval ω prog {}
  have hBirthsEq : (spartanCombEval ω prog {}).2.births =
      (detEval (fun _ d => d) default ω prog ∅ (fun _ => none) #[]).2.2.1 :=
    congrArg (fun x => x.2.2.1) hDetEq
  have hInvs := SpartanAux.spartanCombEval_invs ω prog {}
    (SpartanAux.combCacheTapeInv_empty ω) (fun _ => SpartanAux.spartanCombInv_empty)
    (fun _ => SpartanAux.spartanCombExpInv_empty)
  have hRPos : 0 < spartanNumRatchets shape := by dsimp only [spartanNumRatchets]; omega
  refine SpartanAux.listStrictlyInc_of_spartanCombInv ω (spartanCombEval ω prog {}).2
    hInvs.1 (hInvs.2.1 hNoR) (spartanNumRatchets shape) hRPos td.ratchetQs
    td.df.toStage4.slotsThroughC (SpartanAux.spartan_slotsThroughC_length td.df)
    (fun i => by
      obtain ⟨hb, _, hne⟩ := td.hRatchetBirth i
      exact ⟨by rw [hBirthsEq]; exact hb, hne⟩)
    td.hRatchetStep ?_ ?_
  · obtain ⟨_, _, hne0⟩ := td.hRatchetBirth ⟨0, hRPos⟩
    rcases td.hQRoot with ⟨pre, hq⟩
    rw [hq]
    exact isFirstRatchetQuery_of_mem (by simp) (by rw [← hq]; simpa using hne0)
  · intro i hi hpos_i
    have hRLen : spartanNumRatchets shape = shape.numRoundsX + shape.numRoundsY + 2 * shape.numRoundsK + 6 := rfl
    by_cases h1 : i ≤ shape.numRoundsX
    · rcases td.hQOuter ⟨i - 1, by omega⟩ with ⟨pre, hqi⟩
      rw [show 1 + (i - 1) = i by omega] at hqi
      rw [hqi]
      exact SpartanAux.isFirstRatchetQuery_outer_tau_false_roundLabel _ "outer" (i - 1)
    · by_cases h2 : i = shape.numRoundsX + 1
      · rcases td.hQInnerR with ⟨pre, hqi⟩
        rw [h2, hqi]
        exact SpartanAux.isFirstRatchetQuery_outer_tau_false_const _ (Or.inl rfl)
      · by_cases h3 : i ≤ shape.numRoundsX + shape.numRoundsY + 1
        · rcases td.hQInner ⟨i - (shape.numRoundsX + 2), by omega⟩ with ⟨pre, hqi⟩
          rw [show shape.numRoundsX + 2 + (i - (shape.numRoundsX + 2)) = i by omega] at hqi
          rw [hqi]
          exact SpartanAux.isFirstRatchetQuery_outer_tau_false_roundLabel _ "inner" (i - (shape.numRoundsX + 2))
        · by_cases h4 : i = shape.numRoundsX + shape.numRoundsY + 2
          · rcases td.hQBatchBeta with ⟨pre, hqi⟩
            rw [h4, hqi]
            exact SpartanAux.isFirstRatchetQuery_outer_tau_false_const _ (Or.inr (Or.inl rfl))
          · by_cases h5 : i ≤ shape.numRoundsX + shape.numRoundsY + shape.numRoundsK + 2
            · rcases td.hQBatch ⟨i - (shape.numRoundsX + shape.numRoundsY + 3), by omega⟩ with ⟨pre, hqi⟩
              rw [show shape.numRoundsX + shape.numRoundsY + 3 + (i - (shape.numRoundsX + shape.numRoundsY + 3)) = i by omega] at hqi
              rw [hqi]
              exact SpartanAux.isFirstRatchetQuery_outer_tau_false_roundLabel _ "batch"
                (i - (shape.numRoundsX + shape.numRoundsY + 3))
            · by_cases h6 : i = shape.numRoundsX + shape.numRoundsY + shape.numRoundsK + 3
              · rcases td.hQAlpha with ⟨pre, hqi⟩
                rw [h6, hqi]
                exact SpartanAux.isFirstRatchetQuery_outer_tau_false_const _ (Or.inr (Or.inr (Or.inl rfl)))
              · by_cases h7 : i = shape.numRoundsX + shape.numRoundsY + shape.numRoundsK + 4
                · rcases td.hQW with ⟨pre, hqi⟩
                  rw [h7, hqi]
                  exact SpartanAux.isFirstRatchetQuery_outer_tau_false_const _
                    (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
                · by_cases h8 : i ≤ shape.numRoundsX + shape.numRoundsY + 2 * shape.numRoundsK + 4
                  · rcases td.hQU ⟨i - (shape.numRoundsX + shape.numRoundsY + shape.numRoundsK + 5), by omega⟩ with ⟨pre, hqi⟩
                    rw [show shape.numRoundsX + shape.numRoundsY + shape.numRoundsK + 5 +
                        (i - (shape.numRoundsX + shape.numRoundsY + shape.numRoundsK + 5)) = i by omega] at hqi
                    rw [hqi]
                    exact SpartanAux.isFirstRatchetQuery_outer_tau_false_const _
                      (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))
                  · have h9 : i = shape.numRoundsX + shape.numRoundsY + 2 * shape.numRoundsK + 5 := by omega
                    rcases td.hQC with ⟨pre, hqi⟩
                    rw [h9, hqi]
                    exact SpartanAux.isFirstRatchetQuery_outer_tau_false_const _
                      (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl)))))

/-- Consequence 2a of the 1-copy Combined Martingale: `rootExpHit = false` implies every cached
expand query of the root seed `ω.getD td.df.rootSlot default` has birth strictly greater than
`td.df.rootSlot`. -/
theorem spartan_rootExpand_birth_gt_of_not_rootExpHit
    {F Comm Jac CK StdInst RelInst G : Type}
    [FieldModel F] [TranscriptField F] [AddCommGroup G]
    [C : LawfulCommitmentCurve F Comm Jac CK StdInst RelInst G]
    {trOps : ROTranscriptOps F Comm}
    (hOps : LawfulROTranscriptOps F Comm C.ipaOps.affineIsOnCurve trOps)
    (shape : R1CSShape F) (ck : CK)
    (detProver : OracleComp Sha256ROSpec (ROTranscript × RelInst × RelaxedR1CSSNARK Comm F))
    (ω : List Digest32) (v : Stage4View (F × Array F × RelaxedR1CSSNARK Unit F))
    (td : SpartanTraceData (C := C) hOps shape ck detProver ω v)
    (hNoE : (spartanCombEval ω (spartanProgDet (C := C) trOps shape ck detProver) {}).2.rootExpHit = false) :
    ∀ (ctr : UInt64) (b2 : Nat),
      (detEval (fun _ d => d) default ω (spartanProgDet (C := C) trOps shape ck detProver)
        ∅ (fun _ => none) #[]).2.2.1
        (encodeExpandQueryBytes transcriptExpandDomainTag (ω.getD td.df.rootSlot default) ctr) = some b2 →
      td.df.rootSlot < b2 := by
  set prog := spartanProgDet (C := C) trOps shape ck detProver
  set stF := (spartanCombEval ω prog {}).2
  have hDetEq := spartanCombEval_detEval ω prog {}
  have hBirthsEq : stF.births =
      (detEval (fun _ d => d) default ω prog ∅ (fun _ => none) #[]).2.2.1 :=
    congrArg (fun x => x.2.2.1) hDetEq
  have hInvs := SpartanAux.spartanCombEval_invs ω prog {}
    (SpartanAux.combCacheTapeInv_empty ω) (fun _ => SpartanAux.spartanCombInv_empty)
    (fun _ => SpartanAux.spartanCombExpInv_empty)
  have hExp := hInvs.2.2 hNoE
  have hCT := hInvs.1
  have hRPos : 0 < spartanNumRatchets shape := by dsimp only [spartanNumRatchets]; omega
  obtain ⟨hb0, _, hne0⟩ := td.hRatchetBirth ⟨0, hRPos⟩
  set qRoot := td.ratchetQs.getD 0 ByteArray.empty
  have hSlot0 : td.df.toStage4.slotsThroughC.getD 0 0 = td.df.rootSlot := by
    dsimp only [DecodedStage4.slotsThroughC, DecodedStage4.slotsThroughW, DecodedSpartanFull.toStage4]
    rfl
  rw [hSlot0] at hb0
  have hb0' : stF.births qRoot = some td.df.rootSlot := by rw [hBirthsEq]; exact hb0
  have hc0 : stF.cache qRoot = some (ω.getD td.df.rootSlot default) := (hCT.births_ok _ _ hb0').2.1
  have hf0 : isFirstRatchetQuery ["outer_tau"] qRoot = true := by
    rcases td.hQRoot with ⟨pre, hq⟩
    have hq' : qRoot = pre ++ hOps.pointEnc "spartan_U_commW" (C.rnifsOps.instCommW td.U) ++
        hOps.pointEnc "spartan_U_commE" (C.rnifsOps.instCommE td.U) ++
        hOps.scalarEnc "spartan_U_u" (C.rnifsOps.instU td.U) ++
        hOps.arrayEnc "spartan_U_x" (C.rnifsOps.instX td.U) ++
        encodeFramedHeaderBytes transcriptTagRatchet "outer_tau" := hq
    rw [hq']
    exact isFirstRatchetQuery_of_mem (by simp) (by rw [← hq']; simpa using hne0)
  intro ctr b2 hb2
  set q2 := encodeExpandQueryBytes transcriptExpandDomainTag (ω.getD td.df.rootSlot default) ctr
  have hb2' : stF.births q2 = some b2 := by rw [hBirthsEq]; exact hb2
  have hc2 : stF.cache q2 ≠ none := by rw [(hCT.births_ok _ _ hb2').2.1]; simp
  obtain ⟨b1, b2', hbb1, hbb2, hlt⟩ := hExp.root_before_expand qRoot (ω.getD td.df.rootSlot default)
    hc0 hf0 q2 ctr hc2 (expandSeedOf_encodeExpandQueryBytes _ ctr)
  have heq1 : b1 = td.df.rootSlot := Option.some.inj (hbb1.symm.trans hb0')
  have heq2 : b2' = b2 := Option.some.inj (hbb2.symm.trans hb2')
  omega

/-- Consequence 2b of the 1-copy Combined Martingale: `rootExpHit = false` implies NO expand query
of the root seed `ω.getD td.df.rootSlot default` is cached in `cPre0` before `td.df.rootSlot`. -/
theorem spartan_rootExpand_fresh_of_not_rootExpHit
    {F Comm Jac CK StdInst RelInst G : Type}
    [FieldModel F] [TranscriptField F] [AddCommGroup G]
    [C : LawfulCommitmentCurve F Comm Jac CK StdInst RelInst G]
    {trOps : ROTranscriptOps F Comm}
    (hOps : LawfulROTranscriptOps F Comm C.ipaOps.affineIsOnCurve trOps)
    (shape : R1CSShape F) (ck : CK)
    (detProver : OracleComp Sha256ROSpec (ROTranscript × RelInst × RelaxedR1CSSNARK Comm F))
    (ω : List Digest32) (v : Stage4View (F × Array F × RelaxedR1CSSNARK Unit F))
    (td : SpartanTraceData (C := C) hOps shape ck detProver ω v)
    (hNoE : (spartanCombEval ω (spartanProgDet (C := C) trOps shape ck detProver) {}).2.rootExpHit = false)
    {q : ByteArray}
    {k' : Digest32 → OracleComp Sha256ROSpec
      (Option (RelInst × (F × Array F × RelaxedR1CSSNARK Unit F) × List ByteArray))}
    {cPre0 : Sha256ROSpec.QueryCache} {bPre0 : ByteArray → Option Nat} {rPre0 : Array Digest32}
    (hRP : runPrefix (ω.take td.df.rootSlot) (spartanProgDet (C := C) trOps shape ck detProver)
      ∅ (fun _ => none) #[] = Sum.inr ⟨q, k', cPre0, bPre0, rPre0⟩) :
    ∀ ctr : UInt64,
      cPre0 (encodeExpandQueryBytes transcriptExpandDomainTag (ω.getD td.df.rootSlot default) ctr) = none := by
  intro ctr
  set q2 := encodeExpandQueryBytes transcriptExpandDomainTag (ω.getD td.df.rootSlot default) ctr
  by_contra hne
  have hSplit : ω = ω.take td.df.rootSlot ++ ω.drop td.df.rootSlot := (List.take_append_drop _ _).symm
  have hDetPre := detEval_eq_runPrefix (ω.take td.df.rootSlot) (ω.drop td.df.rootSlot)
    (spartanProgDet (C := C) trOps shape ck detProver) ∅ (fun _ => none) #[] (Nat.zero_le _)
  rw [hRP] at hDetPre
  dsimp only at hDetPre
  rcases hDetPre with ⟨_, hrSz, hDetEq⟩
  have hinvPre : SpartanAux.DetStateInv ω cPre0 bPre0 rPre0 := by
    have h0 := SpartanAux.runPrefix_detStateInv (ω.take td.df.rootSlot) (ω.drop td.df.rootSlot)
      (spartanProgDet (C := C) trOps shape ck detProver) ∅ (fun _ => none) #[]
      (by rw [← hSplit]; exact SpartanAux.detStateInv_empty ω) (Nat.zero_le _)
    rw [hRP, ← hSplit] at h0
    exact h0
  have hbPre_ne : bPre0 q2 ≠ none := fun hnone => hne ((hinvPre.cbInv q2).1.mpr hnone)
  obtain ⟨b2, hb2_pre⟩ := Option.ne_none_iff_exists'.mp hbPre_ne
  have hb2_lt : b2 < td.df.rootSlot := by
    have h1 := hinvPre.birth_lt q2 b2 hb2_pre
    have h2 : (ω.take td.df.rootSlot).length ≤ td.df.rootSlot := List.length_take_le _ _
    omega
  have hstTail := SpartanAux.detEval_state_inv ω (liftM (Sha256ROSpec.query q) >>= k')
    cPre0 bPre0 rPre0 hinvPre
  have hb2_final : (detEval (fun _ d => d) default ω (spartanProgDet (C := C) trOps shape ck detProver)
      ∅ (fun _ => none) #[]).2.2.1 q2 = some b2 := by
    conv_lhs => rw [hSplit]
    rw [hDetEq, ← hSplit]
    exact hstTail.2.2.1 q2 b2 hb2_pre
  have hgt := spartan_rootExpand_birth_gt_of_not_rootExpHit hOps shape ck detProver ω v td hNoE ctr b2 hb2_final
  omega

/-! ### Section 6C: Universal Squeeze-Fallback Bound (`spartan_squeezeFallback_le`) -/

namespace SpartanAux

lemma detTrackedEval_wellFormedWBlock (B : Nat) (modLimbs : Limbs4)
    (firstLabels : List String) (tape : List Digest32)
    {α : Type} (oa : OracleComp Sha256ROSpec α) (st : ROTrackState)
    (hwf : WellFormedWBlock B modLimbs st) :
    WellFormedWBlock B modLimbs (detTrackedEval B modLimbs firstLabels tape oa st).2 := by
  induction oa using OracleComp.inductionOn generalizing st with
  | pure x => exact hwf
  | query_bind q k ih =>
      rw [detTrackedEval_query_bind]
      cases hq : st.cache q with
      | some v => exact ih v st hwf
      | none => exact ih _ _ (wellFormedWBlock_step B modLimbs firstLabels q _ st hq hwf)

lemma digestAccepted_true_false_of_false (modLimbs : Limbs4) (nonZero : Bool) (d : Digest32)
    (h : digestAccepted modLimbs nonZero d = false) :
    digestAccepted modLimbs true d = false := by
  cases nonZero
  · unfold digestAccepted at h ⊢
    simp only [Bool.not_false, Bool.true_or, Bool.and_true] at h
    simp [h]
  · exact h

/-- Every contiguous window of `1024` counters `[ctr0, ctr0 + 1024)` (without `UInt64` wraparound)
contains a full `512`-aligned block `[b * 512, b * 512 + 512)`. -/
lemma exists_aligned512_block_of_1024 (ctr0 : UInt64)
    (hbound : ctr0.toNat + transcriptSqueezeMaxAttempts ≤ UInt64.size) :
    ∃ b : Nat, b * 512 + 512 ≤ UInt64.size ∧
      ∀ i : Fin 512, ∃ t < transcriptSqueezeMaxAttempts,
        UInt64.ofNat (b * 512 + i.val) = ctr0 + t.toUInt64 := by
  have h1024 : transcriptSqueezeMaxAttempts = 1024 := rfl
  rw [h1024] at hbound ⊢
  refine ⟨(ctr0.toNat + 511) / 512, ?_, fun i => ?_⟩
  · omega
  · set b := (ctr0.toNat + 511) / 512
    have hge : ctr0.toNat ≤ b * 512 := by omega
    have hle : b * 512 ≤ ctr0.toNat + 511 := by omega
    refine ⟨b * 512 + i.val - ctr0.toNat, by have := i.isLt; omega, ?_⟩
    apply UInt64.toNat_inj.mp
    have hsz : UInt64.size = 2 ^ 64 := rfl
    have h1 : b * 512 + i.val < 2 ^ 64 := by have := i.isLt; rw [hsz] at hbound; omega
    have h2 : b * 512 + i.val - ctr0.toNat < 2 ^ 64 := by omega
    rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt h1, UInt64.toNat_add, UInt64.toNat_ofNat',
      Nat.mod_eq_of_lt h2, Nat.mod_eq_of_lt (by omega)]
    omega

end SpartanAux

/-- Universal squeeze-fallback bound for `spartanProgDet`: the probability that ANY seed `s`
and ANY contiguous window of `1024` expand counters (including `outer_tau` at arbitrary `ctr0`
as well as every single-scalar squeeze at `ctr0 = 0`) are all cached and rejected is at most
`(Q + spartanVerifQueryBound shape) * (1 / 2) ^ 512`. -/
theorem spartan_squeezeFallback_le
    {F Comm Jac CK StdInst RelInst G : Type}
    [FieldModel F] [TranscriptField F] [AddCommGroup G]
    [C : LawfulCommitmentCurve F Comm Jac CK StdInst RelInst G]
    {trOps : ROTranscriptOps F Comm}
    (hOps : LawfulROTranscriptOps F Comm C.ipaOps.affineIsOnCurve trOps)
    (shape : R1CSShape F) (ck : CK) {Q nMod : Nat}
    (hMod : hOps.modLimbs.toNat = nMod) (hBound : nMod < 2 ^ 255) (h254 : 2 ^ 254 < nMod)
    (detProver : OracleComp Sha256ROSpec (ROTranscript × RelInst × RelaxedR1CSSNARK Comm F))
    (hQ : detProver.IsTotalQueryBound Q) :
    Pr{let ω ← sampleList (Ans := Digest32) (Q + spartanVerifQueryBound shape)}[
        ∃ (s : Digest32) (ctr0 : UInt64),
          ctr0.toNat + transcriptSqueezeMaxAttempts ≤ UInt64.size ∧
          ∀ i < transcriptSqueezeMaxAttempts, ∃ d,
            (detEval (fun _ d => d) default ω
              (spartanProgDet (C := C) trOps shape ck detProver) ∅ (fun _ => none) #[]).2.1
              (encodeExpandQueryBytes transcriptExpandDomainTag s (ctr0 + i.toUInt64)) = some d ∧
            digestAccepted hOps.modLimbs true d = false] ≤
      ((Q + spartanVerifQueryBound shape : Nat) : ℝ≥0∞) * (1 / 2 : ℝ≥0∞) ^ 512 := by
  let : MeasurableSpace (List Digest32) := ⊤
  set prog := spartanProgDet (C := C) trOps shape ck detProver
  set N_max := Q + spartanVerifQueryBound shape
  have hQG : prog.IsTotalQueryBound N_max := isTotalQueryBound_spartanProgDet hOps shape ck detProver hQ
  set E : Set (List Digest32) := {ω | ∃ (s : Digest32) (ctr0 : UInt64),
    ctr0.toNat + transcriptSqueezeMaxAttempts ≤ UInt64.size ∧
    ∀ i < transcriptSqueezeMaxAttempts, ∃ d,
      (detEval (fun _ d => d) default ω prog ∅ (fun _ => none) #[]).2.1
        (encodeExpandQueryBytes transcriptExpandDomainTag s (ctr0 + i.toUInt64)) = some d ∧
      digestAccepted hOps.modLimbs true d = false}
  have hW := lintegral_detTrackedEval_wBlock_le 512 (by norm_num) hOps.modLimbs nMod hMod hBound h254
    ["outer_tau"] prog N_max hQG [] {} rfl (wellFormedWBlock_empty 512 hOps.modLimbs)
  have hW0 : wBlock 512 ({} : ROTrackState) = 0 := by simp [wBlock]
  rw [hW0, zero_add] at hW
  rw [prEvent_eq_evalDist_of_discrete]
  change 𝒟[sampleList (Ans := Digest32) N_max] E ≤ _
  rw [← MeasureTheory.lintegral_indicator_one MeasurableSet.of_discrete]
  refine (MeasureTheory.lintegral_mono fun ω => ?_).trans (by simpa using hW)
  by_cases hE : ω ∈ E
  · simp only [Set.indicator_of_mem hE, Pi.one_apply]
    rcases hE with ⟨s, ctr0, hbound, hmiss⟩
    obtain ⟨b, hbBnd, hbMap⟩ := SpartanAux.exists_aligned512_block_of_1024 ctr0 hbound
    set st := (detTrackedEval 512 hOps.modLimbs ["outer_tau"] ω prog {}).2
    have hwf : WellFormedWBlock 512 hOps.modLimbs st :=
      SpartanAux.detTrackedEval_wellFormedWBlock 512 hOps.modLimbs ["outer_tau"] ω prog {}
        (wellFormedWBlock_empty 512 hOps.modLimbs)
    have hCacheEq : st.cache = (detEval (fun _ d => d) default ω prog ∅ (fun _ => none) #[]).2.1 :=
      congrArg (fun x => x.2.1) (detTrackedEval_detEval 512 hOps.modLimbs ["outer_tau"] ω prog {})
    refine one_le_wBlock_of_block_all_missed 512 (by norm_num) hOps.modLimbs st hwf s b hbBnd fun i => ?_
    obtain ⟨t, ht, hctrEq⟩ := hbMap i
    obtain ⟨d, hcd, hacc⟩ := hmiss t ht
    exact ⟨d, by rw [hCacheEq, hctrEq]; exact hcd, hacc⟩
  · simp [Set.indicator_of_notMem hE]

/-! ### Section 6B: Inline Sorry-Free Spartan Stages 1–3 + `alpha` ROM RBR Soundness -/

namespace SpartanAux

/-! #### 6B.1: Pure Algebraic Disjunct (Padding-Safe) -/

lemma eqPoly_evals_prepend_replicate_zero_aux {F : Type} [FieldModel F] (m : Nat) (r : Array F) :
    EqPoly.evals (Array.replicate m (0 : F) ++ r) =
      EqPoly.evals r ++ Array.replicate ((2 ^ m - 1) * 2 ^ r.size) (0 : F) := by
  induction m with
  | zero => simp
  | succ m ih =>
      rw [show Array.replicate (m + 1) (0 : F) = #[(0 : F)] ++ Array.replicate m (0 : F) by
          apply Array.ext (by simp; omega); intro i _ _; cases i <;> simp [Array.getElem_append_right],
        Array.append_assoc, EqPoly.evals_cons, ih]
      simp only [sub_zero, one_mul, zero_mul]
      rw [show (EqPoly.evals r ++ Array.replicate ((2 ^ m - 1) * 2 ^ r.size) (0 : F)).map (fun x : F => x) =
            EqPoly.evals r ++ Array.replicate ((2 ^ m - 1) * 2 ^ r.size) (0 : F) by
            apply Array.ext (by simp); intro i _ _; simp,
          show (EqPoly.evals r ++ Array.replicate ((2 ^ m - 1) * 2 ^ r.size) (0 : F)).map (fun _ : F => (0 : F)) =
            Array.replicate (2 ^ r.size + (2 ^ m - 1) * 2 ^ r.size) (0 : F) by
            apply Array.ext (by simp [EqPoly.evals_size]); intro i _ _; rw [Array.getElem_map, Array.getElem_replicate],
          Array.append_assoc,
          show ∀ a b, Array.replicate a (0 : F) ++ Array.replicate b (0 : F) = Array.replicate (a + b) (0 : F) from
            fun a b => by
              apply Array.ext (by simp); intro i _ _; by_cases hi : i < a
              · rw [Array.getElem_append_left (by simp [hi])]; simp
              · rw [Array.getElem_append_right (by simp; omega)]; simp]
      congr 2
      have hm : 0 < 2 ^ m := Nat.two_pow_pos m
      rw [show (2 ^ m - 1) * 2 ^ r.size + (2 ^ r.size + (2 ^ m - 1) * 2 ^ r.size) =
        ((2 ^ m - 1) + 1 + (2 ^ m - 1)) * 2 ^ r.size by ring, Nat.pow_succ']
      congr 1; omega

lemma innerProd_eqPoly_liftPointMSB {F : Type} [FieldModel F]
    (v r : Array F) (k : Nat) (hv : v.size = 2 ^ k) (hrk : r.size ≤ k) :
    MLE.innerProd v (EqPoly.evals (MLE.liftPointMSB k r)) = MLE.eval (v.extract 0 (2 ^ r.size)) r := by
  have hPowLe : 2 ^ r.size ≤ 2 ^ k := Nat.pow_le_pow_right (by decide) hrk
  have hSubSz : (v.extract 0 (2 ^ r.size)).size = 2 ^ r.size := by simp [hv]; omega
  rw [MLE.eval_eq_dot_evals _ _ (le_of_eq hSubSz)]
  unfold MLE.liftPointMSB
  split_ifs with hlt
  · rw [eqPoly_evals_prepend_replicate_zero_aux]
    rw [MLE.innerProd_eq_sum_range, MLE.innerProd_eq_sum_range]
    have hSzR : (EqPoly.evals r ++ Array.replicate ((2 ^ (k - r.size) - 1) * 2 ^ r.size) (0 : F)).size = 2 ^ k := by
      simp only [Array.size_append, EqPoly.evals_size, Array.size_replicate]
      have h1 : 1 ≤ 2 ^ (k - r.size) := Nat.one_le_two_pow
      have hEq : 2 ^ r.size + (2 ^ (k - r.size) - 1) * 2 ^ r.size = 2 ^ (k - r.size) * 2 ^ r.size := by
        cases h2 : 2 ^ (k - r.size) with
        | zero => omega
        | succ t => simp [Nat.succ_mul]; omega
      rw [hEq, ← Nat.pow_add, Nat.sub_add_cancel hrk]
    rw [hv, hSzR, min_self, hSubSz, EqPoly.evals_size, min_self]
    rw [← Finset.sum_subset (Finset.range_mono hPowLe)]
    · refine Finset.sum_congr rfl fun i hi => ?_
      rw [Finset.mem_range] at hi
      have hik : i < 2 ^ k := lt_of_lt_of_le hi hPowLe
      have hV : v.getD i 0 = (v.extract 0 (2 ^ r.size)).getD i 0 := by
        simp [Array.getD, hv, hik, hSubSz, hi]
      have hE : (EqPoly.evals r ++ Array.replicate ((2 ^ (k - r.size) - 1) * 2 ^ r.size) (0 : F)).getD i 0 =
          (EqPoly.evals r).getD i 0 := by
        have hltA : i < (EqPoly.evals r ++ Array.replicate ((2 ^ (k - r.size) - 1) * 2 ^ r.size) (0 : F)).size := by
          rw [hSzR]; exact hik
        have hltB : i < (EqPoly.evals r).size := by rw [EqPoly.evals_size]; exact hi
        simp only [Array.getD, hltA, hltB, ↓reduceDIte]
        change (EqPoly.evals r ++ _)[i] = (EqPoly.evals r)[i]
        rw [Array.getElem_append_left hltB]
      rw [hV, hE]
    · intro i hi hnot
      rw [Finset.mem_range] at hi hnot
      have hltA : i < (EqPoly.evals r ++ Array.replicate ((2 ^ (k - r.size) - 1) * 2 ^ r.size) (0 : F)).size := by
        rw [hSzR]; exact hi
      have hgeB : (EqPoly.evals r).size ≤ i := by rw [EqPoly.evals_size]; omega
      have hE : (EqPoly.evals r ++ Array.replicate ((2 ^ (k - r.size) - 1) * 2 ^ r.size) (0 : F)).getD i 0 = 0 := by
        simp only [Array.getD, hltA, ↓reduceDIte]
        change (EqPoly.evals r ++ Array.replicate _ (0 : F))[i] = 0
        rw [Array.getElem_append_right hgeB, Array.getElem_replicate]
      rw [hE, mul_zero]
  · have hEq : r.size = k := by omega
    have hExt : v.extract 0 (2 ^ r.size) = v := by
      apply Array.ext
      · simp [hv, hEq]
      · intro i hi1 hi2; simp
    rw [hExt]

lemma spartanRowEval_assembleSplitZ_padH {F : Type} [FieldModel F]
    (shape : R1CSShape F) (row : Row F) (W_star : Array F) (u : F) (X : Array F)
    (hWStar : shape.paddedVarsHalf ≤ W_star.size) (hX : X.size = shape.numPub)
    (hbounds : ∀ p ∈ row.toList, p.1 < shape.numVars) :
    spartanRowEval shape.numAux shape.paddedVarsHalf row
        (MLE.assembleSplitZ shape (W_star.extract 0 shape.paddedVarsHalf) u X) =
      row.eval (R1CSShape.assembleRelaxed (W_star.extract 0 shape.numAux) u X) := by
  have hNumAuxLe : shape.numAux ≤ shape.paddedVarsHalf := shape.paddedVarsHalf_eq_pow2.2.1
  have hW0Sz : (W_star.extract 0 shape.numAux).size = shape.numAux := by simp; omega
  rw [← spartanRowEval_assembleSplitZ shape row (W_star.extract 0 shape.numAux) u X hW0Sz hX hbounds]
  unfold spartanRowEval
  suffices ∀ l : List (Nat × F), (∀ p ∈ l, p.1 < shape.numVars) →
      rowListEval (l.map fun (j, c) => (R1CSShape.spartanCol shape.numAux shape.paddedVarsHalf j, c))
        (MLE.assembleSplitZ shape (W_star.extract 0 shape.paddedVarsHalf) u X) =
      rowListEval (l.map fun (j, c) => (R1CSShape.spartanCol shape.numAux shape.paddedVarsHalf j, c))
        (MLE.assembleSplitZ shape (W_star.extract 0 shape.numAux) u X) from this row.toList hbounds
  intro l
  induction l with
  | nil => intro _; rfl
  | cons p tl ih =>
      intro hl
      have hp : p.1 < shape.numAux + 1 + shape.numPub := hl p (List.mem_cons_self ..)
      simp only [List.map_cons, rowListEval_cons, ih fun q hq => hl q (List.mem_cons_of_mem _ hq)]
      congr 1; congr 1
      unfold MLE.assembleSplitZ R1CSShape.spartanCol
      have hPad1Sz : (MLE.padPow2Zero (W_star.extract 0 shape.paddedVarsHalf) shape.paddedVarsHalf).size =
          shape.paddedVarsHalf := by rw [MLE.padPow2Zero_size]; simp [hWStar]
      have hPad0Sz : (MLE.padPow2Zero (W_star.extract 0 shape.numAux) shape.paddedVarsHalf).size =
          shape.paddedVarsHalf := by rw [MLE.padPow2Zero_size]; simp; omega
      have hUXSz : (MLE.padPow2Zero (#[u] ++ X) shape.paddedVarsHalf).size = shape.paddedVarsHalf := by
        rw [MLE.padPow2Zero_size]; have := shape.paddedVarsHalf_eq_pow2.2.2.1; simp [hX]; omega
      split_ifs with hlt
      · have h1 : p.1 < (MLE.padPow2Zero (W_star.extract 0 shape.paddedVarsHalf) shape.paddedVarsHalf ++
            MLE.padPow2Zero (#[u] ++ X) shape.paddedVarsHalf).size := by simp [hPad1Sz]; omega
        have h2 : p.1 < (MLE.padPow2Zero (W_star.extract 0 shape.numAux) shape.paddedVarsHalf ++
            MLE.padPow2Zero (#[u] ++ X) shape.paddedVarsHalf).size := by simp [hPad0Sz]; omega
        simp only [Array.getD, h1, h2, ↓reduceDIte]
        change (MLE.padPow2Zero (W_star.extract 0 shape.paddedVarsHalf) shape.paddedVarsHalf ++ _)[p.1] =
          (MLE.padPow2Zero (W_star.extract 0 shape.numAux) shape.paddedVarsHalf ++ _)[p.1]
        rw [Array.getElem_append_left (by rw [hPad1Sz]; omega), Array.getElem_append_left (by rw [hPad0Sz]; omega)]
        have hGetPad : ∀ (v : Array F) (hv : p.1 < v.size) (ht : v.size ≤ shape.paddedVarsHalf),
            (MLE.padPow2Zero v shape.paddedVarsHalf)[p.1]'(by rw [MLE.padPow2Zero_size]; omega) = v[p.1]'hv := by
          intro v hv ht
          unfold MLE.padPow2Zero
          split_ifs
          · rw [Array.getElem_append_left hv]
          · rfl
        rw [hGetPad _ (by simp; omega) (by simp), hGetPad _ (by simp; omega) (by simp; omega)]
        simp
      · have hIdx : shape.paddedVarsHalf + (p.1 - shape.numAux) < 2 * shape.paddedVarsHalf := by
          have := shape.paddedVarsHalf_eq_pow2.2.2.1; omega
        have h1 : shape.paddedVarsHalf + (p.1 - shape.numAux) <
            (MLE.padPow2Zero (W_star.extract 0 shape.paddedVarsHalf) shape.paddedVarsHalf ++
             MLE.padPow2Zero (#[u] ++ X) shape.paddedVarsHalf).size := by simp [hPad1Sz, hUXSz]; omega
        have h2 : shape.paddedVarsHalf + (p.1 - shape.numAux) <
            (MLE.padPow2Zero (W_star.extract 0 shape.numAux) shape.paddedVarsHalf ++
             MLE.padPow2Zero (#[u] ++ X) shape.paddedVarsHalf).size := by simp [hPad0Sz, hUXSz]; omega
        simp only [Array.getD, h1, h2, ↓reduceDIte]
        change (_ ++ MLE.padPow2Zero (#[u] ++ X) shape.paddedVarsHalf)[shape.paddedVarsHalf + (p.1 - shape.numAux)] =
          (_ ++ MLE.padPow2Zero (#[u] ++ X) shape.paddedVarsHalf)[shape.paddedVarsHalf + (p.1 - shape.numAux)]
        rw [Array.getElem_append_right (by rw [hPad1Sz]; omega), Array.getElem_append_right (by rw [hPad0Sz]; omega)]
        simp [hPad1Sz, hPad0Sz]

def paddedMatEval {F : Type} [FieldModel F] (shape : R1CSShape F) (M : Array (Row F)) (z0 : Array F) : Array F :=
  Array.ofFn (n := shape.paddedCons) fun i =>
    if i.val < shape.numCons then (M.getD i.val #[]).eval z0 else 0

def spartanResidualVec {F : Type} [FieldModel F]
    (shape : R1CSShape F) (W_star E_star : Array F) (u : F) (X : Array F) : Array F :=
  let z0 := R1CSShape.assembleRelaxed (W_star.extract 0 shape.numAux) u X
  let az := paddedMatEval shape shape.r1cs.a z0
  let bz := paddedMatEval shape shape.r1cs.b z0
  let cz := paddedMatEval shape shape.r1cs.c z0
  Array.ofFn (n := shape.paddedCons) fun i =>
    az.getD i.val 0 * bz.getD i.val 0 - u * cz.getD i.val 0 - (E_star.extract 0 shape.paddedCons).getD i.val 0

lemma paddedMatEval_size {F : Type} [FieldModel F] (shape : R1CSShape F) (M : Array (Row F)) (z0 : Array F) :
    (paddedMatEval shape M z0).size = 2 ^ shape.numRoundsX := by
  simp [paddedMatEval, shape.paddedCons_eq_pow2.1]

lemma spartanResidualVec_size {F : Type} [FieldModel F]
    (shape : R1CSShape F) (W_star E_star : Array F) (u : F) (X : Array F) :
    (spartanResidualVec shape W_star E_star u X).size = 2 ^ shape.numRoundsX := by
  simp [spartanResidualVec, shape.paddedCons_eq_pow2.1]

lemma not_satRelaxedConstraints_exists_D_ne_zero {F : Type} [FieldModel F]
    (shape : R1CSShape F) (hwf : shape.isWellFormed = true)
    (W_star E_star : Array F) (u : F) (X : Array F)
    (hWSz : W_star.size = 2 ^ shape.numRoundsK) (hESz : E_star.size = 2 ^ shape.numRoundsK)
    (hXSz : X.size = shape.numPub)
    (hNotSat : ¬ shape.SatRelaxedConstraints (W_star.extract 0 shape.numAux) (E_star.extract 0 shape.numCons) u X) :
    let D := spartanResidualVec shape W_star E_star u X
    ∃ i : Fin D.size, D[i] ≠ 0 := by
  have hK := (shape_ipaKeySize_eq_pow2 shape).1
  have hPadConsLe : shape.paddedCons ≤ 2 ^ shape.numRoundsK :=
    hK ▸ ArrayLemmas.paddedCons_le_ipaKeySize shape
  have hPadVarsLe : shape.paddedVarsHalf ≤ 2 ^ shape.numRoundsK :=
    hK ▸ ArrayLemmas.paddedVarsHalf_le_ipaKeySize shape
  have hConsLe : shape.numCons ≤ shape.paddedCons := shape.paddedCons_eq_pow2.2.1
  have hAuxLe : shape.numAux ≤ shape.paddedVarsHalf := shape.paddedVarsHalf_eq_pow2.2.1
  have hW0Sz : (W_star.extract 0 shape.numAux).size = shape.numAux := by simp [hWSz]; omega
  have hE0Sz : (E_star.extract 0 shape.numCons).size = shape.numCons := by simp [hESz]; omega
  obtain ⟨_, _, _, _, hab, hac, _⟩ := (R1CSShape.isWellFormed_eq_true_iff shape).mp hwf
  have haSz : shape.r1cs.a.size = shape.numCons := rfl
  have hbSz : shape.r1cs.b.size = shape.numCons := hab.symm
  have hcSz : shape.r1cs.c.size = shape.numCons := hac.symm
  have hEx : ∃ i : Fin shape.numCons,
      (shape.r1cs.a[i.val]'(by omega)).eval (R1CSShape.assembleRelaxed (W_star.extract 0 shape.numAux) u X) *
      (shape.r1cs.b[i.val]'(by omega)).eval (R1CSShape.assembleRelaxed (W_star.extract 0 shape.numAux) u X) ≠
      u * (shape.r1cs.c[i.val]'(by omega)).eval (R1CSShape.assembleRelaxed (W_star.extract 0 shape.numAux) u X) +
        (E_star.extract 0 shape.numCons)[i.val]'(by omega) := by
    by_contra hAll
    push Not at hAll
    apply hNotSat
    refine ⟨hwf, hW0Sz, hE0Sz, hXSz, fun i hi => ?_⟩
    unfold R1CSShape.RowSatRelaxed
    simpa [Array.getD, haSz, hbSz, hcSz, hi, hE0Sz] using hAll ⟨i, hi⟩
  rcases hEx with ⟨i, hiNe⟩
  refine ⟨⟨i.val, by simp [spartanResidualVec]; omega⟩, ?_⟩
  simp only [spartanResidualVec, paddedMatEval, Array.getD, Array.size_ofFn, haSz, hbSz, hcSz]
  have hEeq : (E_star.extract 0 shape.paddedCons).getD i.val 0 = (E_star.extract 0 shape.numCons)[i.val]'(by omega) := by
    have hSzE : (E_star.extract 0 shape.paddedCons).size = shape.paddedCons := by simp [hESz]; omega
    simp only [Array.getD, hSzE, show i.val < shape.paddedCons by omega, ↓reduceDIte]
    change (E_star.extract 0 shape.paddedCons)[i.val] = (E_star.extract 0 shape.numCons)[i.val]
    simp
  simp only [Array.getD, show i.val < (E_star.extract 0 shape.paddedCons).size by simp [hESz]; omega, ↓reduceDIte] at hEeq ⊢
  intro hZ
  apply hiNe
  have hiE : i.val < E_star.size := by omega
  have hZ' : (shape.r1cs.a[i.val]'(by omega)).eval (R1CSShape.assembleRelaxed (W_star.extract 0 shape.numAux) u X) *
      (shape.r1cs.b[i.val]'(by omega)).eval (R1CSShape.assembleRelaxed (W_star.extract 0 shape.numAux) u X) -
      u * (shape.r1cs.c[i.val]'(by omega)).eval (R1CSShape.assembleRelaxed (W_star.extract 0 shape.numAux) u X) -
      (E_star.extract 0 shape.numCons)[i.val]'(by omega) = 0 := by
    simpa [hEeq, hiE] using hZ
  exact sub_eq_zero.mp (by rw [sub_sub] at hZ'; exact hZ')

lemma outerSumOf_eq_mle_eval_D {F : Type} [FieldModel F]
    (shape : R1CSShape F) (W_star E_star : Array F) (u : F) (X tau : Array F)
    (htau : tau.size = shape.numRoundsX) :
    let z0 := R1CSShape.assembleRelaxed (W_star.extract 0 shape.numAux) u X
    outerSumOf (EqPoly.evals tau)
      (paddedMatEval shape shape.r1cs.a z0)
      (paddedMatEval shape shape.r1cs.b z0)
      (paddedMatEval shape shape.r1cs.c z0)
      (E_star.extract 0 shape.paddedCons) u (2 ^ shape.numRoundsX) =
      MLE.eval (spartanResidualVec shape W_star E_star u X) tau := by
  have hSzD : (spartanResidualVec shape W_star E_star u X).size = 2 ^ tau.size := by
    rw [htau]; exact spartanResidualVec_size shape W_star E_star u X
  rw [MLE.eval_eq_dot_evals _ _ (le_of_eq hSzD), MLE.innerProd_eq_sum_range,
    hSzD, EqPoly.evals_size, min_self, htau]
  unfold outerSumOf
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [Finset.mem_range] at hi
  have hiC : i < shape.paddedCons := by rw [shape.paddedCons_eq_pow2.1]; exact hi
  have hDget : (spartanResidualVec shape W_star E_star u X).getD i 0 =
      (paddedMatEval shape shape.r1cs.a (R1CSShape.assembleRelaxed (W_star.extract 0 shape.numAux) u X)).getD i 0 *
      (paddedMatEval shape shape.r1cs.b (R1CSShape.assembleRelaxed (W_star.extract 0 shape.numAux) u X)).getD i 0 -
      u * (paddedMatEval shape shape.r1cs.c (R1CSShape.assembleRelaxed (W_star.extract 0 shape.numAux) u X)).getD i 0 -
      (E_star.extract 0 shape.paddedCons).getD i 0 := by
    simp [spartanResidualVec, Array.getD, hiC]
  rw [hDget, mul_comm]

lemma innerProd_buildBoundMatrixRowComb_splitZ_padH {F : Type} [FieldModel F]
    (shape : R1CSShape F) (hwf : shape.isWellFormed = true)
    (W_star : Array F) (u : F) (X rX : Array F) (rIn : F)
    (hWSz : W_star.size = 2 ^ shape.numRoundsK) (hXSz : X.size = shape.numPub)
    (hrX : rX.size = shape.numRoundsX) :
    let z0 := R1CSShape.assembleRelaxed (W_star.extract 0 shape.numAux) u X
    MLE.innerProd (MLE.buildBoundMatrixRowComb shape (EqPoly.evals rX) rIn)
      (MLE.assembleSplitZ shape (W_star.extract 0 shape.paddedVarsHalf) u X) =
      MLE.eval (paddedMatEval shape shape.r1cs.a z0) rX +
      rIn * MLE.eval (paddedMatEval shape shape.r1cs.b z0) rX +
      rIn * rIn * MLE.eval (paddedMatEval shape shape.r1cs.c z0) rX := by
  have hK := (shape_ipaKeySize_eq_pow2 shape).1
  have hPadVarsLe : shape.paddedVarsHalf ≤ 2 ^ shape.numRoundsK :=
    hK ▸ ArrayLemmas.paddedVarsHalf_le_ipaKeySize shape
  have hConsLe : shape.numCons ≤ shape.paddedCons := shape.paddedCons_eq_pow2.2.1
  have hConsEq : shape.paddedCons = 2 ^ shape.numRoundsX := shape.paddedCons_eq_pow2.1
  have hWPadSz : (W_star.extract 0 shape.paddedVarsHalf).size = shape.paddedVarsHalf := by simp [hWSz]; omega
  have hZSz : (MLE.assembleSplitZ shape (W_star.extract 0 shape.paddedVarsHalf) u X).size =
      2 * shape.paddedVarsHalf := by
    unfold MLE.assembleSplitZ
    simp only [Array.size_append, MLE.padPow2Zero_size, hWPadSz]
    have := shape.paddedVarsHalf_eq_pow2.2.2.1; simp [hXSz]; omega
  have hEqCons : shape.numCons ≤ (EqPoly.evals rX).size := by
    rw [EqPoly.evals_size, hrX]; omega
  obtain ⟨_, _, _, _, hab, hac, hBndA, hBndB, hBndC⟩ := (R1CSShape.isWellFormed_eq_true_iff shape).mp hwf
  have haSz : shape.r1cs.a.size = shape.numCons := rfl
  have hbSz : shape.r1cs.b.size = shape.numCons := hab.symm
  have hcSz : shape.r1cs.c.size = shape.numCons := hac.symm
  rw [MLE.innerProd_buildBoundMatrixRowComb shape (EqPoly.evals rX) rIn _ hwf hEqCons hZSz]
  have hEvalM : ∀ (M : Array (Row F)),
      (∀ i (hi : i < shape.numCons), ∀ p ∈ (M.getD i #[]).toList, p.1 < shape.numVars) →
      (∑ i : Fin shape.numCons, (EqPoly.evals rX)[i.val]'(lt_of_lt_of_le i.isLt hEqCons) *
        spartanRowEval shape.numAux shape.paddedVarsHalf (M.getD i.val #[])
          (MLE.assembleSplitZ shape (W_star.extract 0 shape.paddedVarsHalf) u X)) =
      MLE.eval (paddedMatEval shape M (R1CSShape.assembleRelaxed (W_star.extract 0 shape.numAux) u X)) rX := by
    intro M hBM
    have hMinEq : min (2 ^ shape.numRoundsX) (EqPoly.evals rX).size = shape.paddedCons := by
      rw [EqPoly.evals_size, hrX, min_self, ← hConsEq]
    rw [MLE.eval_eq_dot_evals _ _ (by rw [paddedMatEval_size, hrX]), MLE.innerProd_eq_sum_range,
      paddedMatEval_size, hMinEq]
    symm
    rw [← Finset.sum_subset (Finset.range_mono hConsLe)]
    · rw [← Fin.sum_univ_eq_sum_range]
      refine Finset.sum_congr rfl fun i _ => ?_
      have hRow := spartanRowEval_assembleSplitZ_padH shape (M.getD i.val #[]) W_star u X
        (by rw [hWSz]; omega) hXSz (hBM i.val i.isLt)
      rw [hRow, mul_comm]
      congr 1
      · simp [Array.getD, EqPoly.evals_size, hrX, show i.val < 2 ^ shape.numRoundsX by omega]
      · simp [paddedMatEval, Array.getD, show i.val < shape.paddedCons by omega, i.isLt]
    · intro i hi hnot
      rw [Finset.mem_range] at hi hnot
      have h0 : (paddedMatEval shape M (R1CSShape.assembleRelaxed (W_star.extract 0 shape.numAux) u X)).getD i 0 = 0 := by
        simp [paddedMatEval, Array.getD, hi, hnot]
      rw [h0, zero_mul]
  have hBA : ∀ i (hi : i < shape.numCons), ∀ p ∈ (shape.r1cs.a.getD i #[]).toList, p.1 < shape.numVars := by
    intro i hi
    have hMem : shape.r1cs.a.getD i #[] ∈ shape.r1cs.a.toList := by
      have : shape.r1cs.a.getD i #[] = shape.r1cs.a[i]'(by omega) := by simp [Array.getD, haSz, hi]
      rw [this]; exact Array.getElem_mem_toList (by omega)
    exact hBndA _ hMem
  have hBB : ∀ i (hi : i < shape.numCons), ∀ p ∈ (shape.r1cs.b.getD i #[]).toList, p.1 < shape.numVars := by
    intro i hi
    have hMem : shape.r1cs.b.getD i #[] ∈ shape.r1cs.b.toList := by
      have : shape.r1cs.b.getD i #[] = shape.r1cs.b[i]'(by omega) := by simp [Array.getD, hbSz, hi]
      rw [this]; exact Array.getElem_mem_toList (by omega)
    exact hBndB _ hMem
  have hBC : ∀ i (hi : i < shape.numCons), ∀ p ∈ (shape.r1cs.c.getD i #[]).toList, p.1 < shape.numVars := by
    intro i hi
    have hMem : shape.r1cs.c.getD i #[] ∈ shape.r1cs.c.toList := by
      have : shape.r1cs.c.getD i #[] = shape.r1cs.c[i]'(by omega) := by simp [Array.getD, hcSz, hi]
      rw [this]; exact Array.getElem_mem_toList (by omega)
    exact hBndC _ hMem
  rw [hEvalM shape.r1cs.a hBA, hEvalM shape.r1cs.b hBB, hEvalM shape.r1cs.c hBC, sq]

/-- Iterative sumcheck verifier claim after `j` rounds (depends only on `polys[0..j-1]` and `rs[0..j-1]`). -/
def sumcheckClaimAt {F P : Type} [Zero F] (evalPoly : P → F → F → F)
    (polys : Array P) (rs : Array F) (init : F) : Nat → F
  | 0 => init
  | j + 1 =>
      if h : j < polys.size then
        evalPoly polys[j] (sumcheckClaimAt evalPoly polys rs init j) (rs.getD j 0)
      else
        sumcheckClaimAt evalPoly polys rs init j

lemma sumcheckClaimAt_congr_lt {F P : Type} [Zero F] (evalPoly : P → F → F → F)
    (polys₀ polys₁ : Array P) (rs₀ rs₁ : Array F) (init₀ init₁ : F) (hInit : init₀ = init₁) :
    ∀ j, (∀ i < j, i < polys₀.size ∧ i < polys₁.size ∧
        ∀ (h0 : i < polys₀.size) (h1 : i < polys₁.size), polys₀[i]'h0 = polys₁[i]'h1) →
      (∀ i < j, rs₀.getD i 0 = rs₁.getD i 0) →
      sumcheckClaimAt evalPoly polys₀ rs₀ init₀ j = sumcheckClaimAt evalPoly polys₁ rs₁ init₁ j
  | 0, _, _ => hInit
  | j + 1, hp, hr => by
      have hPrev := sumcheckClaimAt_congr_lt evalPoly polys₀ polys₁ rs₀ rs₁ init₀ init₁ hInit j
        (fun i hi => hp i (Nat.lt_succ_of_lt hi)) (fun i hi => hr i (Nat.lt_succ_of_lt hi))
      obtain ⟨h0, h1, hEqP⟩ := hp j (Nat.lt_succ_self j)
      simp only [sumcheckClaimAt, h0, h1, ↓reduceDIte]
      rw [hEqP h0 h1, hPrev, hr j (Nat.lt_succ_self j)]

lemma foldBindFirst_congr_lt {F : Type} [FieldModel F] (v rs₀ rs₁ : Array F) :
    ∀ j, (∀ i < j, i < rs₀.size ∧ i < rs₁.size ∧
        ∀ (h0 : i < rs₀.size) (h1 : i < rs₁.size), rs₀[i]'h0 = rs₁[i]'h1) →
      Sumcheck.foldBindFirst v rs₀ j = Sumcheck.foldBindFirst v rs₁ j
  | 0, _ => rfl
  | j + 1, hr => by
      have hPrev := foldBindFirst_congr_lt v rs₀ rs₁ j (fun i hi => hr i (Nat.lt_succ_of_lt hi))
      obtain ⟨h0, h1, hEqR⟩ := hr j (Nat.lt_succ_self j)
      simp only [Sumcheck.foldBindFirst, h0, h1, ↓reduceDIte]
      rw [hPrev, hEqR h0 h1]

lemma claims_eq_sumcheckClaimAt {F P : Type} [Zero F] (evalPoly : P → F → F → F)
    (numRounds : Nat) (init : F) (polys : Array P) (rs : Array F)
    (hpSz : polys.size = numRounds)
    (claims : Fin (numRounds + 1) → F)
    (h0 : claims 0 = init)
    (hStep : ∀ i : Fin numRounds,
      claims i.succ = evalPoly (polys[i.val]'(by omega)) (claims i.castSucc) (rs.getD i.val 0)) :
    ∀ i : Fin (numRounds + 1), claims i = sumcheckClaimAt evalPoly polys rs init i.val := by
  intro ⟨j, hj⟩
  induction j with
  | zero => exact h0
  | succ m ih =>
      have hm : m < numRounds := by omega
      have hst := hStep ⟨m, hm⟩
      have hprev := ih (by omega)
      have hmP : m < polys.size := by omega
      change claims ⟨m + 1, hj⟩ = sumcheckClaimAt evalPoly polys rs init (m + 1)
      simp only [sumcheckClaimAt, hmP, ↓reduceDIte]
      rw [← hprev]
      exact hst

lemma sumcheck_mismatch_step_claims {F P : Type} [FieldModel F]
    (evalPoly : P → F → F → F) (toPoly : P → F → Polynomial F)
    (hSum : ∀ p c, (toPoly p c).eval 0 + (toPoly p c).eval 1 = c)
    (hEval : ∀ p c x, (toPoly p c).eval x = evalPoly p c x)
    (numRounds : Nat) (init : F) (polys : Array P) (rs : Array F)
    (hpSz : polys.size = numRounds) (hrs : rs.size = numRounds)
    (claims : Fin (numRounds + 1) → F)
    (h0 : claims 0 = init)
    (hStep : ∀ i : Fin numRounds,
      claims i.succ = evalPoly (polys[i.val]'(by omega)) (claims i.castSucc) (rs.getD i.val 0))
    (trueClaim : Nat → F) (truePoly : Nat → Polynomial F)
    (htSum : ∀ j, j < numRounds → (truePoly j).eval 0 + (truePoly j).eval 1 = trueClaim j)
    (htNext : ∀ j (hj : j < numRounds), (truePoly j).eval (rs[j]'(by omega)) = trueClaim (j + 1))
    (hne0 : init ≠ trueClaim 0)
    (heqEnd : claims (Fin.last numRounds) = trueClaim numRounds) :
    ∃ j : Fin numRounds,
      let claim_j := sumcheckClaimAt evalPoly polys rs init j.val
      let proverPoly := toPoly (polys[j.val]'(by omega)) claim_j
      proverPoly ≠ truePoly j.val ∧
      proverPoly.eval (rs.getD j.val 0) = (truePoly j.val).eval (rs.getD j.val 0) := by
  have hEndAt : sumcheckClaimAt evalPoly polys rs init numRounds = trueClaim numRounds := by
    have hEq := claims_eq_sumcheckClaimAt evalPoly numRounds init polys rs hpSz claims h0 hStep (Fin.last numRounds)
    exact hEq.symm.trans heqEnd
  have hExists : ∀ (n : Nat) (f g : Nat → F), f 0 ≠ g 0 → f n = g n →
      ∃ j < n, f j ≠ g j ∧ f (j + 1) = g (j + 1) := by
    intro n f g h0' hn
    induction n with
    | zero => exact absurd hn h0'
    | succ m ih =>
        by_cases hm : f m = g m
        · obtain ⟨j, hj, h1, h2⟩ := ih hm; exact ⟨j, Nat.lt_succ_of_lt hj, h1, h2⟩
        · exact ⟨m, Nat.lt_succ_self m, hm, hn⟩
  obtain ⟨j, hj, hne_j, heq_j1⟩ := hExists numRounds
    (sumcheckClaimAt evalPoly polys rs init) trueClaim (by simpa [sumcheckClaimAt] using hne0) hEndAt
  refine ⟨⟨j, hj⟩, ?_, ?_⟩
  · intro hpoly
    apply hne_j
    have hs := congrArg (fun p : Polynomial F => p.eval 0 + p.eval 1) hpoly
    rwa [hSum, htSum j hj] at hs
  · rw [hEval]
    have hStepJ : sumcheckClaimAt evalPoly polys rs init (j + 1) =
        evalPoly (polys[j]'(by omega)) (sumcheckClaimAt evalPoly polys rs init j) (rs.getD j 0) := by
      simp only [sumcheckClaimAt, show j < polys.size by omega, ↓reduceDIte]
    have hgetR : rs.getD j 0 = rs[j]'(by omega) := by
      simp [Array.getD, show j < rs.size by omega]
    rw [← hStepJ, heq_j1, hgetR, htNext j hj]

lemma poly_roots_finset_card_le {F : Type} [FieldModel F]
    (p : Polynomial F) (d : Nat) (_hp : p ≠ 0) (hdeg : p.natDegree ≤ d) :
    p.roots.toFinset.card ≤ d :=
  le_trans (Multiset.toFinset_card_le _) (le_trans (Polynomial.card_roots' p) hdeg)

lemma mem_roots_toFinset_of_eval_eq {F : Type} [FieldModel F]
    {p q : Polynomial F} {x : F} (hne : p ≠ q) (hev : p.eval x = q.eval x) :
    x ∈ (p - q).roots.toFinset := by
  rw [Multiset.mem_toFinset, Polynomial.mem_roots (sub_ne_zero.mpr hne), Polynomial.IsRoot.def,
    Polynomial.eval_sub, hev, sub_self]

lemma poly_sub_natDegree_le {F : Type} [FieldModel F]
    {p q : Polynomial F} {d : Nat} (hp : p.natDegree ≤ d) (hq : q.natDegree ≤ d) :
    (p - q).natDegree ≤ d :=
  le_trans (Polynomial.natDegree_sub_le p q) (max_le hp hq)

lemma deg1_root_finset {F : Type} [FieldModel F] (a b : F) (hne : a ≠ 0 ∨ b ≠ 0) :
    let p : Polynomial F := Polynomial.C a + Polynomial.C b * Polynomial.X
    p.roots.toFinset.card ≤ 1 ∧ ∀ x, a + x * b = 0 → x ∈ p.roots.toFinset := by
  let p : Polynomial F := Polynomial.C a + Polynomial.C b * Polynomial.X
  have hpNe : p ≠ 0 := by
    intro h0
    rcases hne with ha | hb
    · have := congrArg (fun q : Polynomial F => q.coeff 0) h0
      simp [p] at this; exact ha this
    · have := congrArg (fun q : Polynomial F => q.coeff 1) h0
      simp [p] at this; exact hb this
  have hdeg : p.natDegree ≤ 1 := by
    refine le_trans (Polynomial.natDegree_add_le _ _) (max_le (by simp) ?_)
    exact le_trans (Polynomial.natDegree_C_mul_le _ _) (by simp)
  refine ⟨poly_roots_finset_card_le p 1 hpNe hdeg, fun x hx => ?_⟩
  rw [Multiset.mem_toFinset, Polynomial.mem_roots hpNe, Polynomial.IsRoot.def]
  simp only [p, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
  rw [mul_comm]; exact hx

lemma deg2_root_finset {F : Type} [FieldModel F] (a b c : F) (hne : a ≠ 0 ∨ b ≠ 0 ∨ c ≠ 0) :
    let p : Polynomial F := Polynomial.C a + Polynomial.C b * Polynomial.X + Polynomial.C c * Polynomial.X ^ 2
    p.roots.toFinset.card ≤ 2 ∧ ∀ x, a + x * b + x * x * c = 0 → x ∈ p.roots.toFinset := by
  let p : Polynomial F := Polynomial.C a + Polynomial.C b * Polynomial.X + Polynomial.C c * Polynomial.X ^ 2
  have hpNe : p ≠ 0 := by
    intro h0
    rcases hne with ha | hb | hc
    · have := congrArg (fun q : Polynomial F => q.coeff 0) h0
      simp [p] at this; exact ha this
    · have := congrArg (fun q : Polynomial F => q.coeff 1) h0
      simp [p] at this; exact hb this
    · have := congrArg (fun q : Polynomial F => q.coeff 2) h0
      simp [p] at this; exact hc this
  have hdeg : p.natDegree ≤ 2 := by
    refine le_trans (Polynomial.natDegree_add_le _ _) (max_le ?_ ?_)
    · refine le_trans (Polynomial.natDegree_add_le _ _) (max_le (by simp) ?_)
      exact le_trans (Polynomial.natDegree_C_mul_le _ _) (by simp)
    · exact le_trans (Polynomial.natDegree_C_mul_le _ _) (by simp)
  refine ⟨poly_roots_finset_card_le p 2 hpNe hdeg, fun x hx => ?_⟩
  rw [Multiset.mem_toFinset, Polynomial.mem_roots hpNe, Polynomial.IsRoot.def]
  simp only [p, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_C, Polynomial.eval_X]
  calc a + b * x + c * x ^ 2 = a + x * b + x * x * c := by ring
    _ = 0 := hx

/-- **Stages 1–3 + `alpha` Pure Algebraic Disjunct** directly on `SpartanTraceData`: if `(w1, e1)`
fails `spartanIsSat` yet satisfies `w1 · eq(rU) + alpha * (e1 · eq(rU)) = wU + alpha * eU`, then
at least one of the 7 challenge points (`tau`, some `rX[j]`, `rIn`, some `rY[j]`, `beta`, some
`rU[j]`, or `alpha`) hits an explicit low-degree root / zero-locus determined strictly by earlier
transcript messages and earlier challenges. -/
lemma spartan_stages123_algebraic_disjunct
    {F Comm Jac CK StdInst RelInst G : Type}
    [FieldModel F] [TranscriptField F] [AddCommGroup G]
    [C : LawfulCommitmentCurve F Comm Jac CK StdInst RelInst G]
    {trOps : ROTranscriptOps F Comm}
    (hOps : LawfulROTranscriptOps F Comm C.ipaOps.affineIsOnCurve trOps)
    (shape : R1CSShape F) (ck : CK)
    (detProver : OracleComp Sha256ROSpec (ROTranscript × RelInst × RelaxedR1CSSNARK Comm F))
    (ω : List Digest32) (v : Stage4View (F × Array F × RelaxedR1CSSNARK Unit F))
    (td : SpartanTraceData (C := C) hOps shape ck detProver ω v)
    (W_star E_star : Array F)
    (hWSz : W_star.size = 2 ^ shape.numRoundsK) (hESz : E_star.size = 2 ^ shape.numRoundsK)
    (_hNotSat : ¬ shape.SatRelaxedConstraints (W_star.extract 0 shape.numAux) (E_star.extract 0 shape.numCons)
      (C.rnifsOps.instU td.U) (C.rnifsOps.instX td.U))
    (hAlphaEq : MLE.innerProd W_star (EqPoly.evals td.df.rU) +
        td.df.alpha * MLE.innerProd E_star (EqPoly.evals td.df.rU) =
      td.prf.wU + td.df.alpha * td.prf.eU) :
    let u := C.rnifsOps.instU td.U
    let X := C.rnifsOps.instX td.U
    let z0 := R1CSShape.assembleRelaxed (W_star.extract 0 shape.numAux) u X
    let az := paddedMatEval shape shape.r1cs.a z0
    let bz := paddedMatEval shape shape.r1cs.b z0
    let cz := paddedMatEval shape shape.r1cs.c z0
    let ePadM := E_star.extract 0 shape.paddedCons
    let wPadH := W_star.extract 0 shape.paddedVarsHalf
    let zFull := MLE.assembleSplitZ shape wPadH u X
    let rowComb := MLE.buildBoundMatrixRowComb shape (EqPoly.evals td.df.rX) td.df.rIn
    let bW := EqPoly.evals (MLE.liftPointMSB shape.numRoundsK (td.df.rY.extract 1))
    let bE := EqPoly.evals (MLE.liftPointMSB shape.numRoundsK td.df.rX)
    -- 1. tau hits zero of nonzero D_vec
    (MLE.eval (spartanResidualVec shape W_star E_star u X) td.df.tau = 0) ∨
    -- 2. outer sumcheck mismatch at some round j < numRoundsX
    (∃ j : Fin shape.numRoundsX,
      let claim_j := sumcheckClaimAt UniPolyDeg3.eval td.prf.outerProof.polys td.df.rX 0 j.val
      let pP := (td.prf.outerProof.polys[j.val]'(by have := td.hOutSz; omega)).toPolynomial claim_j
      let tP := outerRoundPoly
        (Sumcheck.foldBindFirst (EqPoly.evals td.df.tau) td.df.rX j.val)
        (Sumcheck.foldBindFirst az td.df.rX j.val)
        (Sumcheck.foldBindFirst bz td.df.rX j.val)
        (Sumcheck.foldBindFirst cz td.df.rX j.val)
        (Sumcheck.foldBindFirst ePadM td.df.rX j.val) u (2 ^ (shape.numRoundsX - 1 - j.val))
      pP ≠ tP ∧ pP.eval (td.df.rX.getD j.val 0) = tP.eval (td.df.rX.getD j.val 0) ∧
        pP.natDegree ≤ 3 ∧ tP.natDegree ≤ 3) ∨
    -- 3. inner_r linear combination collision (degree ≤ 2)
    ((td.prf.vA ≠ MLE.eval az td.df.rX ∨ td.prf.vB ≠ MLE.eval bz td.df.rX ∨ td.prf.vC ≠ MLE.eval cz td.df.rX) ∧
      (td.prf.vA - MLE.eval az td.df.rX) + td.df.rIn * (td.prf.vB - MLE.eval bz td.df.rX) +
        td.df.rIn * td.df.rIn * (td.prf.vC - MLE.eval cz td.df.rX) = 0) ∨
    -- 4. inner sumcheck mismatch at some round j < numRoundsY
    (∃ j : Fin shape.numRoundsY,
      let claim_j := sumcheckClaimAt UniPolyDeg2.eval td.prf.innerProof.polys td.df.rY
        (td.prf.vA + td.df.rIn * td.prf.vB + td.df.rIn * td.df.rIn * td.prf.vC) j.val
      let pP := (td.prf.innerProof.polys[j.val]'(by have := td.hInSz; omega)).toPolynomial claim_j
      let tP := productRoundPoly
        (Sumcheck.foldBindFirst rowComb td.df.rY j.val)
        (Sumcheck.foldBindFirst zFull td.df.rY j.val) (2 ^ (shape.numRoundsY - 1 - j.val))
      pP ≠ tP ∧ pP.eval (td.df.rY.getD j.val 0) = tP.eval (td.df.rY.getD j.val 0) ∧
        pP.natDegree ≤ 2 ∧ tP.natDegree ≤ 2) ∨
    -- 5. batch_beta linear combination collision (degree ≤ 1)
    ((td.prf.vW ≠ MLE.eval wPadH (td.df.rY.extract 1) ∨ td.prf.vE ≠ MLE.eval ePadM td.df.rX) ∧
      (td.prf.vW - MLE.eval wPadH (td.df.rY.extract 1)) + td.df.beta * (td.prf.vE - MLE.eval ePadM td.df.rX) = 0) ∨
    -- 6. batch sumcheck mismatch at some round j < numRoundsK
    (∃ j : Fin shape.numRoundsK,
      let claim_j := sumcheckClaimAt UniPolyDeg2.eval td.prf.batchProof.polys td.df.rU
        (td.prf.vW + td.df.beta * td.prf.vE) j.val
      let pP := (td.prf.batchProof.polys[j.val]'(by have := td.hBatchSz; omega)).toPolynomial claim_j
      let tP := batchRoundPoly
        (Sumcheck.foldBindFirst W_star td.df.rU j.val)
        (Sumcheck.foldBindFirst E_star td.df.rU j.val)
        (Sumcheck.foldBindFirst bW td.df.rU j.val)
        (Sumcheck.foldBindFirst bE td.df.rU j.val) td.df.beta (2 ^ (shape.numRoundsK - 1 - j.val))
      pP ≠ tP ∧ pP.eval (td.df.rU.getD j.val 0) = tP.eval (td.df.rU.getD j.val 0) ∧
        pP.natDegree ≤ 2 ∧ tP.natDegree ≤ 2) ∨
    -- 7. alpha linear combination collision (degree ≤ 1)
    ((td.prf.wU ≠ MLE.eval W_star td.df.rU ∨ td.prf.eU ≠ MLE.eval E_star td.df.rU) ∧
      (td.prf.wU - MLE.eval W_star td.df.rU) + td.df.alpha * (td.prf.eU - MLE.eval E_star td.df.rU) = 0) := by
  dsimp only
  set u := C.rnifsOps.instU td.U
  set X := C.rnifsOps.instX td.U
  set z0 := R1CSShape.assembleRelaxed (W_star.extract 0 shape.numAux) u X
  set az := paddedMatEval shape shape.r1cs.a z0
  set bz := paddedMatEval shape shape.r1cs.b z0
  set cz := paddedMatEval shape shape.r1cs.c z0
  set ePadM := E_star.extract 0 shape.paddedCons
  set wPadH := W_star.extract 0 shape.paddedVarsHalf
  set zFull := MLE.assembleSplitZ shape wPadH u X
  set rowComb := MLE.buildBoundMatrixRowComb shape (EqPoly.evals td.df.rX) td.df.rIn
  set bW := EqPoly.evals (MLE.liftPointMSB shape.numRoundsK (td.df.rY.extract 1))
  set bE := EqPoly.evals (MLE.liftPointMSB shape.numRoundsK td.df.rX)
  obtain ⟨hK, hXK, hWK, _, _, hY2, _⟩ := shape_ipaKeySize_eq_pow2 shape
  have hPadConsLe : shape.paddedCons ≤ 2 ^ shape.numRoundsK :=
    hK ▸ ArrayLemmas.paddedCons_le_ipaKeySize shape
  have hPadVarsLe : shape.paddedVarsHalf ≤ 2 ^ shape.numRoundsK :=
    hK ▸ ArrayLemmas.paddedVarsHalf_le_ipaKeySize shape
  have hConsEq := shape.paddedCons_eq_pow2.1
  have hVarsEq := shape.paddedVarsHalf_eq_pow2.1
  have hTwoVarsEq := shape.two_paddedVarsHalf_eq_pow2
  have hEqTauSz : (EqPoly.evals td.df.tau).size = 2 ^ shape.numRoundsX := by rw [EqPoly.evals_size, td.hTauSz]
  have hAzSz : az.size = 2 ^ shape.numRoundsX := paddedMatEval_size shape shape.r1cs.a z0
  have hBzSz : bz.size = 2 ^ shape.numRoundsX := paddedMatEval_size shape shape.r1cs.b z0
  have hCzSz : cz.size = 2 ^ shape.numRoundsX := paddedMatEval_size shape shape.r1cs.c z0
  have hESzM : ePadM.size = 2 ^ shape.numRoundsX := by simp [ePadM, hESz, hConsEq]; omega
  have hWSzH : wPadH.size = shape.paddedVarsHalf := by simp [wPadH, hWSz]; omega
  have hXsz' : X.size = shape.numPub := td.hXsz
  have hRXSz' : td.df.rX.size = shape.numRoundsX := td.hRXSz
  have hRYSz' : td.df.rY.size = shape.numRoundsY := td.hRYSz
  have hRUSz' : td.df.rU.size = shape.numRoundsK := td.hRUSz
  have hRowSz : rowComb.size = 2 ^ shape.numRoundsY := by rw [MLE.buildBoundMatrixRowComb_size, hTwoVarsEq]
  have hZFullSz : zFull.size = 2 ^ shape.numRoundsY := by
    unfold zFull MLE.assembleSplitZ
    simp only [Array.size_append, MLE.padPow2Zero_size, hWSzH]
    have := shape.paddedVarsHalf_eq_pow2.2.2.1
    rw [← hTwoVarsEq]; simp [hXsz']; omega
  have hrY1Sz : (td.df.rY.extract 1).size = shape.numRoundsW := by
    simp [td.hRYSz, R1CSShape.numRoundsY]
  have hLiftWSz : (MLE.liftPointMSB shape.numRoundsK (td.df.rY.extract 1)).size = shape.numRoundsK := by
    unfold MLE.liftPointMSB; split_ifs <;> simp [hrY1Sz] <;> omega
  have hLiftESz : (MLE.liftPointMSB shape.numRoundsK td.df.rX).size = shape.numRoundsK := by
    unfold MLE.liftPointMSB; split_ifs <;> simp [td.hRXSz] <;> omega
  have hbWSz : bW.size = 2 ^ shape.numRoundsK := by rw [EqPoly.evals_size, hLiftWSz]
  have hbESz : bE.size = 2 ^ shape.numRoundsK := by rw [EqPoly.evals_size, hLiftESz]
  have hStage34 : (td.prf.vW ≠ MLE.eval wPadH (td.df.rY.extract 1) ∨ td.prf.vE ≠ MLE.eval ePadM td.df.rX) →
      ((td.prf.vW ≠ MLE.eval wPadH (td.df.rY.extract 1) ∨ td.prf.vE ≠ MLE.eval ePadM td.df.rX) ∧
        (td.prf.vW - MLE.eval wPadH (td.df.rY.extract 1)) + td.df.beta * (td.prf.vE - MLE.eval ePadM td.df.rX) = 0) ∨
      (∃ j : Fin shape.numRoundsK,
        let claim_j := sumcheckClaimAt UniPolyDeg2.eval td.prf.batchProof.polys td.df.rU
          (td.prf.vW + td.df.beta * td.prf.vE) j.val
        let pP := (td.prf.batchProof.polys[j.val]'(by have := td.hBatchSz; omega)).toPolynomial claim_j
        let tP := batchRoundPoly
          (Sumcheck.foldBindFirst W_star td.df.rU j.val)
          (Sumcheck.foldBindFirst E_star td.df.rU j.val)
          (Sumcheck.foldBindFirst bW td.df.rU j.val)
          (Sumcheck.foldBindFirst bE td.df.rU j.val) td.df.beta (2 ^ (shape.numRoundsK - 1 - j.val))
        pP ≠ tP ∧ pP.eval (td.df.rU.getD j.val 0) = tP.eval (td.df.rU.getD j.val 0) ∧
          pP.natDegree ≤ 2 ∧ tP.natDegree ≤ 2) ∨
      ((td.prf.wU ≠ MLE.eval W_star td.df.rU ∨ td.prf.eU ≠ MLE.eval E_star td.df.rU) ∧
        (td.prf.wU - MLE.eval W_star td.df.rU) + td.df.alpha * (td.prf.eU - MLE.eval E_star td.df.rU) = 0) := by
    intro hNeWE
    by_cases hBetaHit : (td.prf.vW - MLE.eval wPadH (td.df.rY.extract 1)) + td.df.beta * (td.prf.vE - MLE.eval ePadM td.df.rX) = 0
    · exact Or.inl ⟨hNeWE, hBetaHit⟩
    · right
      by_cases hWU : td.prf.wU = MLE.eval W_star td.df.rU ∧ td.prf.eU = MLE.eval E_star td.df.rU
      · left
        have hWInner : MLE.innerProd W_star bW = MLE.eval wPadH (td.df.rY.extract 1) := by
          have h := innerProd_eqPoly_liftPointMSB W_star (td.df.rY.extract 1) shape.numRoundsK hWSz (by omega)
          rwa [hrY1Sz, ← hVarsEq] at h
        have hEInner : MLE.innerProd E_star bE = MLE.eval ePadM td.df.rX := by
          have h := innerProd_eqPoly_liftPointMSB E_star td.df.rX shape.numRoundsK hESz (by omega)
          rwa [td.hRXSz, ← hConsEq] at h
        have hNe0 : td.prf.vW + td.df.beta * td.prf.vE ≠
            batchSumOf (Sumcheck.foldBindFirst W_star td.df.rU 0) (Sumcheck.foldBindFirst E_star td.df.rU 0)
              (Sumcheck.foldBindFirst bW td.df.rU 0) (Sumcheck.foldBindFirst bE td.df.rU 0) td.df.beta
              (2 ^ (shape.numRoundsK - 0)) := by
          dsimp only [Sumcheck.foldBindFirst]
          rw [Nat.sub_zero, batchSumOf_eq_innerProd W_star E_star bW bE td.df.beta _ hWSz hESz hbWSz hbESz,
            hWInner, hEInner]
          intro hEq; apply hBetaHit; linear_combination hEq
        have hEndEq : td.batchClaims (Fin.last shape.numRoundsK) =
            batchSumOf (Sumcheck.foldBindFirst W_star td.df.rU shape.numRoundsK)
              (Sumcheck.foldBindFirst E_star td.df.rU shape.numRoundsK)
              (Sumcheck.foldBindFirst bW td.df.rU shape.numRoundsK)
              (Sumcheck.foldBindFirst bE td.df.rU shape.numRoundsK) td.df.beta
              (2 ^ (shape.numRoundsK - shape.numRoundsK)) := by
          rw [td.hBatchFinal, hWU.1, hWU.2]
          dsimp only [batchSumOf]
          rw [Nat.sub_self, pow_zero, Finset.range_one, Finset.sum_singleton,
            Sumcheck.foldBindFirst_end_eval W_star td.df.rU hWSz td.hRUSz,
            Sumcheck.foldBindFirst_end_eval bW td.df.rU hbWSz td.hRUSz,
            Sumcheck.foldBindFirst_end_eval E_star td.df.rU hESz td.hRUSz,
            Sumcheck.foldBindFirst_end_eval bE td.df.rU hbESz td.hRUSz,
            MLE.eval_eqPoly_evals _ _ (by rw [hLiftWSz, td.hRUSz]),
            MLE.eval_eqPoly_evals _ _ (by rw [hLiftESz, td.hRUSz])]
          ring
        have hSzDbl : ∀ (v : Array F) (hv : v.size = 2 ^ shape.numRoundsK) (j : Nat) (hj : j < shape.numRoundsK),
            (Sumcheck.foldBindFirst v td.df.rU j).size = 2 * 2 ^ (shape.numRoundsK - 1 - j) := fun v hv j hj => by
          rw [Sumcheck.foldBindFirst_size v td.df.rU hv (by omega) (by omega),
            show shape.numRoundsK - j = (shape.numRoundsK - 1 - j) + 1 by omega, Nat.pow_succ']
        obtain ⟨j, hneP, hevP⟩ := sumcheck_mismatch_step_claims UniPolyDeg2.eval UniPolyDeg2.toPolynomial
          UniPolyDeg2.toPolynomial_eval_zero_add_one UniPolyDeg2.toPolynomial_eval
          shape.numRoundsK (td.prf.vW + td.df.beta * td.prf.vE) td.prf.batchProof.polys td.df.rU
          td.hBatchSz td.hRUSz td.batchClaims td.hBatch0 td.hBatchStep
          (fun j => batchSumOf (Sumcheck.foldBindFirst W_star td.df.rU j) (Sumcheck.foldBindFirst E_star td.df.rU j)
            (Sumcheck.foldBindFirst bW td.df.rU j) (Sumcheck.foldBindFirst bE td.df.rU j) td.df.beta (2 ^ (shape.numRoundsK - j)))
          (fun j => batchRoundPoly (Sumcheck.foldBindFirst W_star td.df.rU j) (Sumcheck.foldBindFirst E_star td.df.rU j)
            (Sumcheck.foldBindFirst bW td.df.rU j) (Sumcheck.foldBindFirst bE td.df.rU j) td.df.beta (2 ^ (shape.numRoundsK - 1 - j)))
          (fun j hj => by
            rw [batchRoundPoly_eval_zero_add_one,
              show 2 * 2 ^ (shape.numRoundsK - 1 - j) = 2 ^ (shape.numRoundsK - j) by
                rw [show shape.numRoundsK - j = (shape.numRoundsK - 1 - j) + 1 by omega, Nat.pow_succ']])
          (fun j hj => by
            rw [batchRoundPoly_eval _ _ _ _ _ _ (hSzDbl W_star hWSz j hj) (hSzDbl E_star hESz j hj)
              (hSzDbl bW hbWSz j hj) (hSzDbl bE hbESz j hj)]
            simp only [Sumcheck.foldBindFirst, show j < td.df.rU.size by have := td.hRUSz; omega, ↓reduceDIte,
              show shape.numRoundsK - 1 - j = shape.numRoundsK - (j + 1) by omega])
          hNe0 hEndEq
        exact ⟨j, hneP, hevP, UniPolyDeg2.toPolynomial_natDegree_le _ _, batchRoundPoly_natDegree_le ..⟩
      · right
        have hNeWU : td.prf.wU ≠ MLE.eval W_star td.df.rU ∨ td.prf.eU ≠ MLE.eval E_star td.df.rU := by
          by_contra hBoth; push Not at hBoth; exact hWU hBoth
        have hEvW : MLE.innerProd W_star (EqPoly.evals td.df.rU) = MLE.eval W_star td.df.rU :=
          (MLE.eval_eq_dot_evals W_star td.df.rU (by rw [hWSz, td.hRUSz])).symm
        have hEvE : MLE.innerProd E_star (EqPoly.evals td.df.rU) = MLE.eval E_star td.df.rU :=
          (MLE.eval_eq_dot_evals E_star td.df.rU (by rw [hESz, td.hRUSz])).symm
        rw [hEvW, hEvE] at hAlphaEq
        exact ⟨hNeWU, by linear_combination -hAlphaEq⟩
  by_cases hTauZero : MLE.eval (spartanResidualVec shape W_star E_star u X) td.df.tau = 0
  · exact Or.inl hTauZero
  · right
    by_cases hOuterEvals : td.prf.vA = MLE.eval az td.df.rX ∧ td.prf.vB = MLE.eval bz td.df.rX ∧
        td.prf.vC = MLE.eval cz td.df.rX ∧ td.prf.vE = MLE.eval ePadM td.df.rX
    · left
      have hNe0 : (0 : F) ≠ outerSumOf (Sumcheck.foldBindFirst (EqPoly.evals td.df.tau) td.df.rX 0)
          (Sumcheck.foldBindFirst az td.df.rX 0) (Sumcheck.foldBindFirst bz td.df.rX 0)
          (Sumcheck.foldBindFirst cz td.df.rX 0) (Sumcheck.foldBindFirst ePadM td.df.rX 0) u (2 ^ (shape.numRoundsX - 0)) := by
        dsimp only [Sumcheck.foldBindFirst]
        rw [Nat.sub_zero, outerSumOf_eq_mle_eval_D shape W_star E_star u X td.df.tau td.hTauSz]
        exact Ne.symm hTauZero
      have hEndEq : td.outerClaims (Fin.last shape.numRoundsX) =
          outerSumOf (Sumcheck.foldBindFirst (EqPoly.evals td.df.tau) td.df.rX shape.numRoundsX)
            (Sumcheck.foldBindFirst az td.df.rX shape.numRoundsX) (Sumcheck.foldBindFirst bz td.df.rX shape.numRoundsX)
            (Sumcheck.foldBindFirst cz td.df.rX shape.numRoundsX) (Sumcheck.foldBindFirst ePadM td.df.rX shape.numRoundsX)
            u (2 ^ (shape.numRoundsX - shape.numRoundsX)) := by
        rw [td.hOuterFinal, hOuterEvals.1, hOuterEvals.2.1, hOuterEvals.2.2.1, hOuterEvals.2.2.2]
        dsimp only [outerSumOf]
        rw [Nat.sub_self, pow_zero, Finset.range_one, Finset.sum_singleton,
          Sumcheck.foldBindFirst_end_eval (EqPoly.evals td.df.tau) td.df.rX hEqTauSz td.hRXSz,
          Sumcheck.foldBindFirst_end_eval az td.df.rX hAzSz td.hRXSz,
          Sumcheck.foldBindFirst_end_eval bz td.df.rX hBzSz td.hRXSz,
          Sumcheck.foldBindFirst_end_eval cz td.df.rX hCzSz td.hRXSz,
          Sumcheck.foldBindFirst_end_eval ePadM td.df.rX hESzM td.hRXSz,
          MLE.eval_eqPoly_evals td.df.tau td.df.rX (by rw [td.hTauSz, td.hRXSz])]
      have hSzDbl : ∀ (v : Array F) (hv : v.size = 2 ^ shape.numRoundsX) (j : Nat) (hj : j < shape.numRoundsX),
          (Sumcheck.foldBindFirst v td.df.rX j).size = 2 * 2 ^ (shape.numRoundsX - 1 - j) := fun v hv j hj => by
        rw [Sumcheck.foldBindFirst_size v td.df.rX hv (by omega) (by omega),
          show shape.numRoundsX - j = (shape.numRoundsX - 1 - j) + 1 by omega, Nat.pow_succ']
      obtain ⟨j, hneP, hevP⟩ := sumcheck_mismatch_step_claims UniPolyDeg3.eval UniPolyDeg3.toPolynomial
        UniPolyDeg3.toPolynomial_eval_zero_add_one UniPolyDeg3.toPolynomial_eval
        shape.numRoundsX 0 td.prf.outerProof.polys td.df.rX td.hOutSz td.hRXSz
        td.outerClaims td.hOuter0 td.hOuterStep
        (fun j => outerSumOf (Sumcheck.foldBindFirst (EqPoly.evals td.df.tau) td.df.rX j)
          (Sumcheck.foldBindFirst az td.df.rX j) (Sumcheck.foldBindFirst bz td.df.rX j)
          (Sumcheck.foldBindFirst cz td.df.rX j) (Sumcheck.foldBindFirst ePadM td.df.rX j) u (2 ^ (shape.numRoundsX - j)))
        (fun j => outerRoundPoly (Sumcheck.foldBindFirst (EqPoly.evals td.df.tau) td.df.rX j)
          (Sumcheck.foldBindFirst az td.df.rX j) (Sumcheck.foldBindFirst bz td.df.rX j)
          (Sumcheck.foldBindFirst cz td.df.rX j) (Sumcheck.foldBindFirst ePadM td.df.rX j) u (2 ^ (shape.numRoundsX - 1 - j)))
        (fun j hj => by
          rw [outerRoundPoly_eval_zero_add_one,
            show 2 * 2 ^ (shape.numRoundsX - 1 - j) = 2 ^ (shape.numRoundsX - j) by
              rw [show shape.numRoundsX - j = (shape.numRoundsX - 1 - j) + 1 by omega, Nat.pow_succ']])
        (fun j hj => by
          rw [outerRoundPoly_eval _ _ _ _ _ _ _ (hSzDbl _ hEqTauSz j hj) (hSzDbl az hAzSz j hj)
            (hSzDbl bz hBzSz j hj) (hSzDbl cz hCzSz j hj) (hSzDbl ePadM hESzM j hj)]
          simp only [Sumcheck.foldBindFirst, show j < td.df.rX.size by have := td.hRXSz; omega, ↓reduceDIte,
            show shape.numRoundsX - 1 - j = shape.numRoundsX - (j + 1) by omega])
        hNe0 hEndEq
      exact ⟨j, hneP, hevP, UniPolyDeg3.toPolynomial_natDegree_le _ _, outerRoundPoly_natDegree_le ..⟩
    · right
      by_cases hABC : td.prf.vA ≠ MLE.eval az td.df.rX ∨ td.prf.vB ≠ MLE.eval bz td.df.rX ∨ td.prf.vC ≠ MLE.eval cz td.df.rX
      · by_cases hrInHit : (td.prf.vA - MLE.eval az td.df.rX) + td.df.rIn * (td.prf.vB - MLE.eval bz td.df.rX) +
            td.df.rIn * td.df.rIn * (td.prf.vC - MLE.eval cz td.df.rX) = 0
        · exact Or.inl ⟨hABC, hrInHit⟩
        · right
          by_cases hvW : td.prf.vW = MLE.eval wPadH (td.df.rY.extract 1)
          · left
            have hNe0 : td.prf.vA + td.df.rIn * td.prf.vB + td.df.rIn * td.df.rIn * td.prf.vC ≠
                MLE.innerProd (Sumcheck.foldBindFirst rowComb td.df.rY 0) (Sumcheck.foldBindFirst zFull td.df.rY 0) := by
              dsimp only [Sumcheck.foldBindFirst]
              rw [innerProd_buildBoundMatrixRowComb_splitZ_padH shape td.hWF W_star u X td.df.rX td.df.rIn
                hWSz td.hXsz td.hRXSz]
              intro hEq; apply hrInHit; linear_combination hEq
            have hEndEq : td.innerClaims (Fin.last shape.numRoundsY) =
                MLE.innerProd (Sumcheck.foldBindFirst rowComb td.df.rY shape.numRoundsY)
                  (Sumcheck.foldBindFirst zFull td.df.rY shape.numRoundsY) := by
              have hSparse := MLE.eval_sparseABC_mul_splitZ shape wPadH u X td.df.rX td.df.rY td.df.rIn td.hWF
                (le_of_eq hWSzH) (by rw [td.hXsz]; exact shape.paddedVarsHalf_eq_pow2.2.2.1) td.hRXSz td.hRYSz
              dsimp only at hSparse
              have hRY0 : td.df.rY.getD 0 0 = td.df.rY[0]'(by rw [td.hRYSz]; omega) := by
                simp [Array.getD, td.hRYSz, show 0 < shape.numRoundsY by omega]
              rw [td.hInnerFinal, hvW, hRY0]
              rw [sq] at hSparse
              exact hSparse.trans (by
                rw [MLE.innerProd_eq_sum_range,
                  Sumcheck.foldBindFirst_size rowComb td.df.rY hRowSz le_rfl (by omega),
                  Sumcheck.foldBindFirst_size zFull td.df.rY hZFullSz le_rfl (by omega),
                  Nat.sub_self, pow_zero, min_self, Finset.range_one, Finset.sum_singleton,
                  Sumcheck.foldBindFirst_end_eval rowComb td.df.rY hRowSz td.hRYSz,
                  Sumcheck.foldBindFirst_end_eval zFull td.df.rY hZFullSz td.hRYSz])
            have hSzDbl : ∀ (v : Array F) (hv : v.size = 2 ^ shape.numRoundsY) (j : Nat) (hj : j < shape.numRoundsY),
                (Sumcheck.foldBindFirst v td.df.rY j).size = 2 * 2 ^ (shape.numRoundsY - 1 - j) := fun v hv j hj => by
              rw [Sumcheck.foldBindFirst_size v td.df.rY hv (by omega) (by omega),
                show shape.numRoundsY - j = (shape.numRoundsY - 1 - j) + 1 by omega, Nat.pow_succ']
            obtain ⟨j, hneP, hevP⟩ := sumcheck_mismatch_step_claims UniPolyDeg2.eval UniPolyDeg2.toPolynomial
              UniPolyDeg2.toPolynomial_eval_zero_add_one UniPolyDeg2.toPolynomial_eval
              shape.numRoundsY (td.prf.vA + td.df.rIn * td.prf.vB + td.df.rIn * td.df.rIn * td.prf.vC)
              td.prf.innerProof.polys td.df.rY td.hInSz td.hRYSz td.innerClaims td.hInner0 td.hInnerStep
              (fun j => MLE.innerProd (Sumcheck.foldBindFirst rowComb td.df.rY j) (Sumcheck.foldBindFirst zFull td.df.rY j))
              (fun j => productRoundPoly (Sumcheck.foldBindFirst rowComb td.df.rY j)
                (Sumcheck.foldBindFirst zFull td.df.rY j) (2 ^ (shape.numRoundsY - 1 - j)))
              (fun j hj => productRoundPoly_eval_zero_add_one _ _ _
                (hSzDbl rowComb hRowSz j hj) (hSzDbl zFull hZFullSz j hj))
              (fun j hj => by
                rw [productRoundPoly_eval _ _ _ (hSzDbl rowComb hRowSz j hj) (hSzDbl zFull hZFullSz j hj)]
                simp only [Sumcheck.foldBindFirst, show j < td.df.rY.size by have := td.hRYSz; omega, ↓reduceDIte])
              hNe0 hEndEq
            exact ⟨j, hneP, hevP, UniPolyDeg2.toPolynomial_natDegree_le _ _, productRoundPoly_natDegree_le ..⟩
          · exact Or.inr (hStage34 (Or.inl hvW))
      · have hvE : td.prf.vE ≠ MLE.eval ePadM td.df.rX := by
          intro hE; apply hOuterEvals
          push Not at hABC
          exact ⟨hABC.1, hABC.2.1, hABC.2.2, hE⟩
        exact Or.inr (Or.inr (hStage34 (Or.inr hvE)))

/-! #### 6B.2: Global `Freeze512State` Supermartingale, `fieldPairs`, & Monotone Prefix Sum -/

/-- Stopping-time supermartingale state freezing any seed that reaches `512` rejected expand
queries in `[0, 1023]` before seeing an accepted query (for `nonZero = false`). -/
structure Freeze512State where
  cache : Sha256ROSpec.QueryCache := ∅
  realized : Array Digest32 := #[]
  seen : Finset ByteArray := ∅
  active : Finset Digest32 := ∅
  killed : Finset Digest32 := ∅
  frozen : Finset Digest32 := ∅
  counts : Digest32 → Nat := fun _ => 0

def freeze512Step (modLimbs : Limbs4) (q : ByteArray) (d : Digest32)
    (st : Freeze512State) : Freeze512State :=
  let base : Freeze512State :=
    { st with
      cache := st.cache.cacheQuery q d
      realized := st.realized.push d }
  match expandSeedOf q with
  | some (s, ctr) =>
      if ctr.toNat < transcriptSqueezeMaxAttempts then
        let seen' := insert q st.seen
        if s ∈ st.frozen ∨ s ∈ st.killed then
          { base with seen := seen' }
        else if digestAccepted modLimbs false d then
          { base with seen := seen', killed := insert s st.killed }
        else
          let c' := st.counts s + 1
          let counts' := Function.update st.counts s c'
          if 512 ≤ c' then
            { base with seen := seen', counts := counts', frozen := insert s st.frozen }
          else
            { base with seen := seen', counts := counts', active := insert s st.active }
      else base
  | none => base

def freeze512Eval (modLimbs : Limbs4) (tape : List Digest32) {α : Type}
    (oa : OracleComp Sha256ROSpec α) : Freeze512State → α × Freeze512State :=
  OracleComp.construct
    (fun x st => (x, st))
    (fun q _ rec st =>
      match st.cache q with
      | some v => rec v st
      | none =>
          let d := tape.getD st.realized.size default
          rec d (freeze512Step modLimbs q d st))
    oa

lemma freeze512Eval_pure (modLimbs : Limbs4) (tape : List Digest32) {α : Type}
    (x : α) (st : Freeze512State) :
    freeze512Eval modLimbs tape (pure x) st = (x, st) := rfl

lemma freeze512Eval_query_bind (modLimbs : Limbs4) (tape : List Digest32) {α : Type}
    (q : ByteArray) (k : Digest32 → OracleComp Sha256ROSpec α) (st : Freeze512State) :
    freeze512Eval modLimbs tape (liftM (Sha256ROSpec.query q) >>= k) st =
      match st.cache q with
      | some v => freeze512Eval modLimbs tape (k v) st
      | none =>
          let d := tape.getD st.realized.size default
          freeze512Eval modLimbs tape (k d) (freeze512Step modLimbs q d st) := by
  simp only [freeze512Eval, OracleComp.construct_query_bind]; rfl

lemma freeze512Eval_detEval (modLimbs : Limbs4) (tape : List Digest32) {α : Type}
    (oa : OracleComp Sha256ROSpec α) (st : Freeze512State) (b : ByteArray → Option Nat) :
    let res := freeze512Eval modLimbs tape oa st
    let det := detEval (fun _ d => d) default tape oa st.cache b st.realized
    res.1 = det.1 ∧ res.2.cache = det.2.1 ∧ res.2.realized = det.2.2.2 := by
  induction oa using OracleComp.inductionOn generalizing st b with
  | pure x => exact ⟨rfl, rfl, rfl⟩
  | query_bind q k ih =>
      dsimp only
      rw [freeze512Eval_query_bind, detEval_query_bind]
      cases hq : st.cache q with
      | some v => exact ih v st b
      | none =>
          dsimp only
          have hstepC : (freeze512Step modLimbs q (tape.getD st.realized.size default) st).cache =
              st.cache.cacheQuery q (tape.getD st.realized.size default) := by
            unfold freeze512Step
            cases expandSeedOf q with
            | none => rfl
            | some p => dsimp only; split_ifs <;> rfl
          have hstepR : (freeze512Step modLimbs q (tape.getD st.realized.size default) st).realized =
              st.realized.push (tape.getD st.realized.size default) := by
            unfold freeze512Step
            cases expandSeedOf q with
            | none => rfl
            | some p => dsimp only; split_ifs <;> rfl
          have hrec := ih (tape.getD st.realized.size default)
            (freeze512Step modLimbs q (tape.getD st.realized.size default) st)
            (Function.update b q (some st.realized.size))
          rwa [hstepC, hstepR] at hrec

lemma freeze512Eval_append_extra (modLimbs : Limbs4) {α : Type} (oa : OracleComp Sha256ROSpec α) :
    ∀ (rem : Nat), OracleComp.IsTotalQueryBound oa rem →
    ∀ (pref extra : List Digest32) (st : Freeze512State),
      st.realized.size + rem ≤ pref.length →
      freeze512Eval modLimbs (pref ++ extra) oa st = freeze512Eval modLimbs pref oa st := by
  induction oa using OracleComp.inductionOn with
  | pure x => intro _ _ _ _ _ _; rfl
  | query_bind q k ih =>
      intro rem hrem pref extra st hlen
      rw [isTotalQueryBound_query_bind_iff] at hrem
      have hpos : 0 < rem := hrem.1
      rw [freeze512Eval_query_bind, freeze512Eval_query_bind]
      cases hq : st.cache q with
      | some v => exact ih v (rem - 1) (hrem.2 v) pref extra st (by omega)
      | none =>
          have hlt : st.realized.size < pref.length := by omega
          have hget : (pref ++ extra).getD st.realized.size default =
              pref.getD st.realized.size default := by
            rw [List.getD_eq_getElem?_getD, List.getElem?_append_left hlt, List.getD_eq_getElem?_getD]
          rw [hget]
          have hsz : (freeze512Step modLimbs q (pref.getD st.realized.size default) st).realized.size =
              st.realized.size + 1 := by
            unfold freeze512Step
            cases expandSeedOf q with
            | none => simp [Array.size_push]
            | some p => dsimp only; split_ifs <;> simp [Array.size_push]
          exact ih _ (rem - 1) (hrem.2 _) pref extra _ (by omega)

lemma freeze512Step_frozen_sub (modLimbs : Limbs4) (q : ByteArray) (d : Digest32)
    (st : Freeze512State) :
    st.frozen ⊆ (freeze512Step modLimbs q d st).frozen := by
  unfold freeze512Step
  cases expandSeedOf q with
  | none => exact subset_rfl
  | some p =>
      dsimp only
      split_ifs
      · exact subset_rfl
      · exact subset_rfl
      · exact Finset.subset_insert _ _
      · exact subset_rfl
      · exact subset_rfl

lemma freeze512Eval_frozen_sub (modLimbs : Limbs4) (tape : List Digest32) {α : Type}
    (oa : OracleComp Sha256ROSpec α) (st : Freeze512State) :
    st.frozen ⊆ (freeze512Eval modLimbs tape oa st).2.frozen := by
  induction oa using OracleComp.inductionOn generalizing st with
  | pure x => exact subset_rfl
  | query_bind q k ih =>
      rw [freeze512Eval_query_bind]
      cases hq : st.cache q with
      | some v => exact ih v st
      | none => exact (freeze512Step_frozen_sub modLimbs q _ st).trans (ih _ _)

/-- Predicate selecting expand queries of `s` with counter `< 1024`. -/
def isSeedExpand1024 (s : Digest32) (q : ByteArray) : Bool :=
  match expandSeedOf q with
  | some (s', ctr) => s' == s && decide (ctr.toNat < transcriptSqueezeMaxAttempts)
  | none => false

structure Freeze512WF (modLimbs : Limbs4) (st : Freeze512State) : Prop where
  seen_iff : ∀ q, q ∈ st.seen ↔
    st.cache q ≠ none ∧ ∃ s ctr, expandSeedOf q = some (s, ctr) ∧ ctr.toNat < transcriptSqueezeMaxAttempts
  zero_of_not_akf : ∀ s, s ∉ st.active → s ∉ st.killed → s ∉ st.frozen → st.counts s = 0
  counts_eq : ∀ s, s ∉ st.killed → s ∉ st.frozen →
    st.counts s = (st.seen.filter (fun q => isSeedExpand1024 s q)).card
  killed_imp : ∀ s ∈ st.killed, ∃ i < transcriptSqueezeMaxAttempts, ∃ d,
    st.cache (encodeExpandQueryBytes transcriptExpandDomainTag s i.toUInt64) = some d ∧
    digestAccepted modLimbs false d = true
  counts_lt : ∀ s, s ∉ st.killed → s ∉ st.frozen → st.counts s < 512

lemma freeze512WF_empty (modLimbs : Limbs4) : Freeze512WF modLimbs {} where
  seen_iff q := by simp
  zero_of_not_akf _ _ _ _ := rfl
  counts_eq _ _ _ := by simp
  killed_imp _ h := by simp at h
  counts_lt _ _ _ := by simp

lemma freeze512WF_step (modLimbs : Limbs4) (q : ByteArray) (d : Digest32) (st : Freeze512State)
    (hq : st.cache q = none) (hwf : Freeze512WF modLimbs st) :
    Freeze512WF modLimbs (freeze512Step modLimbs q d st) := by
  have hq_not_seen : q ∉ st.seen := fun h => ((hwf.seen_iff q).mp h).1 hq
  have hcache_eq : ∀ q', (st.cache.cacheQuery q d) q' = if q' = q then some d else st.cache q' := fun q' => by
    dsimp only [OracleSpec.QueryCache.cacheQuery]
    by_cases hqq : q' = q <;> simp [Function.update, hqq]
  unfold freeze512Step
  cases hex : expandSeedOf q with
  | none =>
      refine ⟨fun q' => ?_, hwf.zero_of_not_akf, hwf.counts_eq, fun s hs => ?_, hwf.counts_lt⟩
      · rw [hwf.seen_iff q', hcache_eq]
        by_cases hqq : q' = q
        · subst hqq; simp [hq, hex]
        · simp [hqq]
      · obtain ⟨i, hi, d', hc', hacc⟩ := hwf.killed_imp s hs
        refine ⟨i, hi, d', ?_, hacc⟩
        rw [hcache_eq]
        have hne : encodeExpandQueryBytes transcriptExpandDomainTag s i.toUInt64 ≠ q := by
          intro h; rw [← h, expandSeedOf_encodeExpandQueryBytes] at hex; cases hex
        rw [ite_eq_right hne]; exact hc'
  | some p =>
      rcases p with ⟨s0, ctr0⟩
      dsimp only
      by_cases hctr : ctr0.toNat < transcriptSqueezeMaxAttempts
      · simp only [hctr, ↓reduceIte]
        have hseen_iff_base : ∀ q', q' ∈ insert q st.seen ↔
            (st.cache.cacheQuery q d) q' ≠ none ∧
              ∃ s ctr, expandSeedOf q' = some (s, ctr) ∧ ctr.toNat < transcriptSqueezeMaxAttempts := by
          intro q'
          rw [Finset.mem_insert, hwf.seen_iff q', hcache_eq]
          by_cases hqq : q' = q
          · subst hqq; simp [hex, hctr]
          · simp [hqq]
        have hfilt_ne : ∀ s, s ≠ s0 →
            ((insert q st.seen).filter (fun q' => isSeedExpand1024 s q')).card =
              (st.seen.filter (fun q' => isSeedExpand1024 s q')).card := fun s hne => by
          rw [Finset.filter_insert]
          have hf : isSeedExpand1024 s q = false := by
            simp [isSeedExpand1024, hex, beq_false_of_ne hne.symm]
          simp [hf]
        have hfilt_eq : ((insert q st.seen).filter (fun q' => isSeedExpand1024 s0 q')).card =
            (st.seen.filter (fun q' => isSeedExpand1024 s0 q')).card + 1 := by
          rw [Finset.filter_insert]
          have ht : isSeedExpand1024 s0 q = true := by simp [isSeedExpand1024, hex, hctr]
          simp only [ht, ↓reduceIte]
          exact Finset.card_insert_of_notMem fun h => hq_not_seen (Finset.mem_filter.mp h).1
        have hkilled_ext : ∀ s ∈ st.killed, ∃ i < transcriptSqueezeMaxAttempts, ∃ d',
            (st.cache.cacheQuery q d) (encodeExpandQueryBytes transcriptExpandDomainTag s i.toUInt64) = some d' ∧
            digestAccepted modLimbs false d' = true := fun s hs => by
          obtain ⟨i, hi, d', hc', hacc⟩ := hwf.killed_imp s hs
          refine ⟨i, hi, d', ?_, hacc⟩
          rw [hcache_eq]
          have hne : encodeExpandQueryBytes transcriptExpandDomainTag s i.toUInt64 ≠ q := by
            intro h; rw [h, hq] at hc'; cases hc'
          rw [ite_eq_right hne]; exact hc'
        by_cases hfk : s0 ∈ st.frozen ∨ s0 ∈ st.killed
        · simp only [hfk, ↓reduceIte]
          refine ⟨hseen_iff_base, hwf.zero_of_not_akf, fun s hnk hnf => ?_, hkilled_ext, hwf.counts_lt⟩
          have hne : s ≠ s0 := fun h => by subst h; tauto
          rw [hfilt_ne s hne]; exact hwf.counts_eq s hnk hnf
        · simp only [hfk, ↓reduceIte]
          push Not at hfk
          rcases hfk with ⟨hnf0, hnk0⟩
          by_cases hacc : digestAccepted modLimbs false d = true
          · simp only [hacc, ↓reduceIte]
            refine ⟨hseen_iff_base, fun s hna hnk hnf =>
              hwf.zero_of_not_akf s hna (fun h => hnk (Finset.mem_insert_of_mem h)) hnf,
              fun s hnk hnf => ?_, fun s hs => ?_,
              fun s hnk hnf => hwf.counts_lt s (fun h => hnk (Finset.mem_insert_of_mem h)) hnf⟩
            · have hne : s ≠ s0 := fun h => hnk (h ▸ Finset.mem_insert_self s0 st.killed)
              rw [hfilt_ne s hne]
              exact hwf.counts_eq s (fun h => hnk (Finset.mem_insert_of_mem h)) hnf
            · rcases Finset.mem_insert.mp hs with rfl | hs'
              · have hq_eq : q = encodeExpandQueryBytes transcriptExpandDomainTag s ctr0 :=
                  (expandSeedOf_eq_some_iff q s ctr0).mp hex
                have hctr_u : ctr0.toNat.toUInt64 = ctr0 := UInt64.ofNat_toNat
                refine ⟨ctr0.toNat, hctr, d, ?_, hacc⟩
                rw [hctr_u, ← hq_eq, hcache_eq, ite_eq_left rfl]
              · exact hkilled_ext s hs'
          · have haccF : digestAccepted modLimbs false d = false := Bool.eq_false_iff.mpr hacc
            simp only [haccF, Bool.false_eq_true, ↓reduceIte]
            by_cases h512 : 512 ≤ st.counts s0 + 1
            · simp only [h512, ↓reduceIte]
              refine ⟨hseen_iff_base, fun s hna hnk hnf => ?_, fun s hnk hnf => ?_, hkilled_ext,
                fun s hnk hnf => ?_⟩
              · dsimp only at hna hnk hnf ⊢
                have hne : s ≠ s0 := fun h => hnf (h ▸ Finset.mem_insert_self s0 st.frozen)
                rw [Function.update_of_ne hne]
                exact hwf.zero_of_not_akf s hna hnk (fun h => hnf (Finset.mem_insert_of_mem h))
              · dsimp only at hnk hnf ⊢
                have hne : s ≠ s0 := fun h => hnf (h ▸ Finset.mem_insert_self s0 st.frozen)
                rw [Function.update_of_ne hne, hfilt_ne s hne]
                exact hwf.counts_eq s hnk (fun h => hnf (Finset.mem_insert_of_mem h))
              · dsimp only at hnk hnf ⊢
                have hne : s ≠ s0 := fun h => hnf (h ▸ Finset.mem_insert_self s0 st.frozen)
                rw [Function.update_of_ne hne]
                exact hwf.counts_lt s hnk (fun h => hnf (Finset.mem_insert_of_mem h))
            · simp only [h512, ↓reduceIte]
              refine ⟨hseen_iff_base, fun s hna hnk hnf => ?_, fun s hnk hnf => ?_, hkilled_ext,
                fun s hnk hnf => ?_⟩
              · dsimp only at hna hnk hnf ⊢
                have hne : s ≠ s0 := fun h => hna (h ▸ Finset.mem_insert_self s0 st.active)
                rw [Function.update_of_ne hne]
                exact hwf.zero_of_not_akf s (fun h => hna (Finset.mem_insert_of_mem h)) hnk hnf
              · dsimp only at hnk hnf ⊢
                by_cases hss : s = s0
                · subst hss; rw [Function.update_self, hfilt_eq, hwf.counts_eq s hnk hnf]
                · rw [Function.update_of_ne hss, hfilt_ne s hss]; exact hwf.counts_eq s hnk hnf
              · dsimp only at hnk hnf ⊢
                by_cases hss : s = s0
                · subst hss; rw [Function.update_self]; omega
                · rw [Function.update_of_ne hss]; exact hwf.counts_lt s hnk hnf
      · simp only [hctr, ↓reduceIte]
        refine ⟨fun q' => ?_, hwf.zero_of_not_akf, hwf.counts_eq, fun s hs => ?_, hwf.counts_lt⟩
        · rw [hwf.seen_iff q', hcache_eq]
          by_cases hqq : q' = q
          · subst hqq; simp [hq, hex, hctr]
          · simp [hqq]
        · obtain ⟨i, hi, d', hc', hacc⟩ := hwf.killed_imp s hs
          refine ⟨i, hi, d', ?_, hacc⟩
          rw [hcache_eq]
          have hne : encodeExpandQueryBytes transcriptExpandDomainTag s i.toUInt64 ≠ q := by
            intro h; rw [h, hq] at hc'; cases hc'
          rw [ite_eq_right hne]; exact hc'

lemma freeze512Eval_wf (modLimbs : Limbs4) (tape : List Digest32) {α : Type}
    (oa : OracleComp Sha256ROSpec α) (st : Freeze512State) (hwf : Freeze512WF modLimbs st) :
    Freeze512WF modLimbs (freeze512Eval modLimbs tape oa st).2 := by
  induction oa using OracleComp.inductionOn generalizing st with
  | pure x => exact hwf
  | query_bind q k ih =>
      rw [freeze512Eval_query_bind]
      cases hq : st.cache q with
      | some v => exact ih v st hwf
      | none => exact ih _ _ (freeze512WF_step modLimbs q _ st hq hwf)

noncomputable def freeze512W (st : Freeze512State) : ℝ≥0∞ :=
  (st.frozen.card : ℝ≥0∞) +
    ∑ s ∈ st.active \ (st.killed ∪ st.frozen), (1 / 2 : ℝ≥0∞) ^ (512 - st.counts s)

lemma lintegral_freeze512Step_le (modLimbs : Limbs4) (nMod : Nat)
    (hMod : modLimbs.toNat = nMod) (hBound : nMod < 2 ^ 255) (h254 : 2 ^ 254 < nMod)
    (q : ByteArray) (st : Freeze512State) (hwf : Freeze512WF modLimbs st) :
    let : MeasurableSpace Digest32 := ⊤
    (∫⁻ d : Digest32, freeze512W (freeze512Step modLimbs q d st)
      ∂𝒟[($ᵗ Digest32 : ProbComp Digest32)]) ≤
      freeze512W st + (1 / 2 : ℝ≥0∞) ^ 512 := by
  let : MeasurableSpace Digest32 := ⊤
  cases hex : expandSeedOf q with
  | none =>
      have hcon : ∀ d, freeze512W (freeze512Step modLimbs q d st) = freeze512W st := fun d => by
        simp [freeze512W, freeze512Step, hex]
      simp_rw [hcon]
      rw [MeasureTheory.lintegral_const, evalDist_apply_univ_eq_one, mul_one]
      exact le_self_add
  | some p =>
      rcases p with ⟨s0, ctr0⟩
      by_cases hctr : ctr0.toNat < transcriptSqueezeMaxAttempts
      · by_cases hfk : s0 ∈ st.frozen ∨ s0 ∈ st.killed
        · have hcon : ∀ d, freeze512W (freeze512Step modLimbs q d st) = freeze512W st := fun d => by
            simp [freeze512W, freeze512Step, hex, hctr, hfk]
          simp_rw [hcon]
          rw [MeasureTheory.lintegral_const, evalDist_apply_univ_eq_one, mul_one]
          exact le_self_add
        · push Not at hfk
          rcases hfk with ⟨hnf0, hnk0⟩
          have hlt0 : st.counts s0 < 512 := hwf.counts_lt s0 hnk0 hnf0
          set Rset := (st.active \ (st.killed ∪ st.frozen)) \ {s0}
          set baseW : ℝ≥0∞ := (st.frozen.card : ℝ≥0∞) + ∑ s ∈ Rset, (1 / 2 : ℝ≥0∞) ^ (512 - st.counts s)
          have hStepPt : ∀ d : Digest32,
              freeze512W (freeze512Step modLimbs q d st) ≤
                baseW + (if digestAccepted modLimbs false d = false then
                  (1 / 2 : ℝ≥0∞) ^ (512 - (st.counts s0 + 1)) else 0) := by
            intro d
            have hne_s : ∀ s ∈ Rset, s ≠ s0 := fun s hs => by
              intro h; subst h; exact (Finset.mem_sdiff.mp hs).2 (Finset.mem_singleton_self _)
            unfold freeze512Step
            simp only [hex, hctr, hnf0, hnk0, or_self, ↓reduceIte]
            cases hacc : digestAccepted modLimbs false d with
            | true =>
                simp only [↓reduceIte, Bool.true_eq_false, add_zero]
                dsimp only [freeze512W, baseW]
                have hset : st.active \ (insert s0 st.killed ∪ st.frozen) = Rset := by
                  ext s; simp only [Rset, Finset.mem_sdiff, Finset.mem_union, Finset.mem_insert,
                    Finset.mem_singleton]; tauto
                rw [hset]
            | false =>
                simp only [Bool.false_eq_true, ↓reduceIte]
                by_cases h512 : 512 ≤ st.counts s0 + 1
                · simp only [h512, ↓reduceIte]
                  dsimp only [freeze512W, baseW]
                  have hcard : (insert s0 st.frozen).card = st.frozen.card + 1 :=
                    Finset.card_insert_of_notMem hnf0
                  have hset : st.active \ (st.killed ∪ insert s0 st.frozen) = Rset := by
                    ext s; simp only [Rset, Finset.mem_sdiff, Finset.mem_union, Finset.mem_insert,
                      Finset.mem_singleton]; tauto
                  have hsum : ∑ s ∈ Rset, (1 / 2 : ℝ≥0∞) ^ (512 - Function.update st.counts s0 (st.counts s0 + 1) s) =
                      ∑ s ∈ Rset, (1 / 2 : ℝ≥0∞) ^ (512 - st.counts s) :=
                    Finset.sum_congr rfl fun s hs => by rw [Function.update_of_ne (hne_s s hs)]
                  rw [hcard, hset, hsum, Nat.cast_add, Nat.cast_one, show 512 - (st.counts s0 + 1) = 0 by omega,
                    pow_zero]
                  exact le_of_eq (by ring)
                · simp only [h512, ↓reduceIte]
                  dsimp only [freeze512W, baseW]
                  have hset : insert s0 st.active \ (st.killed ∪ st.frozen) = insert s0 Rset := by
                    ext s; simp only [Rset, Finset.mem_sdiff, Finset.mem_union, Finset.mem_insert,
                      Finset.mem_singleton]
                    by_cases hss : s = s0
                    · subst hss; simp [hnk0, hnf0]
                    · simp [hss]
                  have hnotR : s0 ∉ Rset := fun h => (Finset.mem_sdiff.mp h).2 (Finset.mem_singleton_self _)
                  have hsum : ∑ s ∈ Rset, (1 / 2 : ℝ≥0∞) ^ (512 - Function.update st.counts s0 (st.counts s0 + 1) s) =
                      ∑ s ∈ Rset, (1 / 2 : ℝ≥0∞) ^ (512 - st.counts s) :=
                    Finset.sum_congr rfl fun s hs => by rw [Function.update_of_ne (hne_s s hs)]
                  rw [hset, Finset.sum_insert hnotR, Function.update_self, hsum]
                  exact le_of_eq (by ring)
          refine (MeasureTheory.lintegral_mono hStepPt).trans ?_
          rw [MeasureTheory.lintegral_add_left Measurable.of_discrete,
            MeasureTheory.lintegral_const, evalDist_apply_univ_eq_one, mul_one]
          have hp : Pr{let d ← ($ᵗ Digest32 : ProbComp Digest32)}[
              digestAccepted modLimbs false d = false] ≤ (1 / 2 : ℝ≥0∞) :=
            prEvent_digestAccepted_false_le_half modLimbs nMod hMod (by omega) hBound false
          have hIntTerm :
              (∫⁻ d : Digest32, (if digestAccepted modLimbs false d = false then
                  (1 / 2 : ℝ≥0∞) ^ (512 - (st.counts s0 + 1)) else 0)
                ∂𝒟[($ᵗ Digest32 : ProbComp Digest32)]) ≤
              (1 / 2 : ℝ≥0∞) * (1 / 2 : ℝ≥0∞) ^ (512 - (st.counts s0 + 1)) := by
            have hfn : (fun d : Digest32 => if digestAccepted modLimbs false d = false then
                (1 / 2 : ℝ≥0∞) ^ (512 - (st.counts s0 + 1)) else 0) =
                fun d => ((1 / 2 : ℝ≥0∞) ^ (512 - (st.counts s0 + 1))) *
                  Set.indicator {d | digestAccepted modLimbs false d = false} 1 d := by
              funext d; by_cases hd : digestAccepted modLimbs false d = false <;> simp [Set.indicator, hd]
            rw [hfn, MeasureTheory.lintegral_const_mul _ Measurable.of_discrete,
              MeasureTheory.lintegral_indicator_one MeasurableSet.of_discrete,
              ← prEvent_eq_evalDist_of_discrete, mul_comm]
            exact mul_le_mul_of_nonneg_right hp zero_le
          refine (add_le_add le_rfl hIntTerm).trans ?_
          have hpow : (1 / 2 : ℝ≥0∞) * (1 / 2 : ℝ≥0∞) ^ (512 - (st.counts s0 + 1)) =
              (1 / 2 : ℝ≥0∞) ^ (512 - st.counts s0) := by
            rw [show 512 - st.counts s0 = (512 - (st.counts s0 + 1)) + 1 by omega, pow_succ']
          rw [hpow]
          by_cases hact : s0 ∈ st.active
          · have hmem : s0 ∈ st.active \ (st.killed ∪ st.frozen) :=
              Finset.mem_sdiff.mpr ⟨hact, by simp [hnk0, hnf0]⟩
            have hsplit : (∑ s ∈ Rset, (1 / 2 : ℝ≥0∞) ^ (512 - st.counts s)) +
                (1 / 2 : ℝ≥0∞) ^ (512 - st.counts s0) =
                ∑ s ∈ st.active \ (st.killed ∪ st.frozen), (1 / 2 : ℝ≥0∞) ^ (512 - st.counts s) := by
              have her : (st.active \ (st.killed ∪ st.frozen)).erase s0 = Rset := Finset.erase_eq _ _
              rw [← her, Finset.sum_erase_add _ _ hmem]
            dsimp only [baseW, freeze512W]
            rw [add_assoc, hsplit]
            exact le_self_add
          · have hnot : s0 ∉ st.active \ (st.killed ∪ st.frozen) := fun h => hact (Finset.mem_sdiff.mp h).1
            have hReq : Rset = st.active \ (st.killed ∪ st.frozen) := by
              dsimp only [Rset]; rw [← Finset.erase_eq, Finset.erase_eq_self.mpr hnot]
            have hcz : st.counts s0 = 0 := hwf.zero_of_not_akf s0 hact hnk0 hnf0
            dsimp only [baseW, freeze512W]
            rw [hReq, hcz, Nat.sub_zero]
      · have hcon : ∀ d, freeze512W (freeze512Step modLimbs q d st) = freeze512W st := fun d => by
          simp [freeze512W, freeze512Step, hex, hctr]
        simp_rw [hcon]
        rw [MeasureTheory.lintegral_const, evalDist_apply_univ_eq_one, mul_one]
        exact le_self_add

lemma lintegral_freeze512Eval_le (modLimbs : Limbs4) (nMod : Nat)
    (hMod : modLimbs.toNat = nMod) (hBound : nMod < 2 ^ 255) (h254 : 2 ^ 254 < nMod)
    {α : Type} (oa : OracleComp Sha256ROSpec α) :
    ∀ (rem : Nat), OracleComp.IsTotalQueryBound oa rem →
    ∀ (pref : List Digest32) (st : Freeze512State),
      st.realized.size = pref.length →
      Freeze512WF modLimbs st →
      let : MeasurableSpace (List Digest32) := ⊤
      (∫⁻ suff : List Digest32,
          freeze512W (freeze512Eval modLimbs (pref ++ suff) oa st).2
        ∂𝒟[sampleList (Ans := Digest32) rem]) ≤
        freeze512W st + (rem : ℝ≥0∞) * (1 / 2 : ℝ≥0∞) ^ 512 := by
  let : MeasurableSpace Digest32 := ⊤
  induction oa using OracleComp.inductionOn with
  | pure x =>
      intro rem _ pref st _ _ _
      simp only [freeze512Eval_pure, MeasureTheory.lintegral_const, evalDist_apply_univ_eq_one, mul_one]
      exact le_self_add
  | query_bind q k ih =>
      intro rem hrem pref st hlen hwf _
      rw [isTotalQueryBound_query_bind_iff] at hrem
      have hpos : 0 < rem := hrem.1
      obtain ⟨rem', rfl⟩ : ∃ rem', rem = rem' + 1 := ⟨rem - 1, by omega⟩
      have hrem' : ∀ v, OracleComp.IsTotalQueryBound (k v) rem' := fun v => by simpa using hrem.2 v
      cases hq : st.cache q with
      | some v =>
          have hdrop :
              (∫⁻ suff : List Digest32,
                freeze512W (freeze512Eval modLimbs (pref ++ suff) (liftM (Sha256ROSpec.query q) >>= k) st).2
                ∂𝒟[sampleList (Ans := Digest32) (rem' + 1)]) =
              (∫⁻ suff : List Digest32,
                freeze512W (freeze512Eval modLimbs (pref ++ suff) (k v) st).2
                ∂𝒟[sampleList (Ans := Digest32) rem']) := by
            have heqv := evalDistEq_sampleList_add (Ans := Digest32) rem' 1
            rw [heqv.evalDist_eq, lintegral_evalDist_bind_of_discrete _ _ Measurable.of_discrete]
            refine MeasureTheory.lintegral_congr_ae (evalDist.ae_of_forall_mem_support _ _
              MeasurableSet.of_discrete fun s1 hs1 => ?_)
            have hs1_len := length_of_mem_support_sampleList rem' s1 hs1
            dsimp only
            rw [lintegral_evalDist_bind_of_discrete _ _ Measurable.of_discrete]
            have hc1 : ∀ s2 ∈ support (sampleList (Ans := Digest32) 1),
                (∫⁻ y : List Digest32,
                  freeze512W (freeze512Eval modLimbs (pref ++ y) (liftM (Sha256ROSpec.query q) >>= k) st).2
                  ∂𝒟[(pure (s1 ++ s2) : ProbComp (List Digest32))]) =
                freeze512W (freeze512Eval modLimbs (pref ++ s1) (k v) st).2 := by
              intro s2 _
              rw [evalDist_pure, MeasureTheory.lintegral_dirac, freeze512Eval_query_bind, hq]
              dsimp only
              rw [← List.append_assoc,
                freeze512Eval_append_extra modLimbs (k v) rem' (hrem' v) (pref ++ s1) s2 st
                  (by simp [hlen, hs1_len])]
            rw [MeasureTheory.lintegral_congr_ae (evalDist.ae_of_forall_mem_support _ _
              MeasurableSet.of_discrete hc1), MeasureTheory.lintegral_const,
              evalDist_apply_univ_eq_one, mul_one]
          rw [hdrop]
          refine (ih v rem' (hrem' v) pref st hlen hwf).trans (add_le_add le_rfl ?_)
          gcongr; exact_mod_cast Nat.le_succ rem'
      | none =>
          have hpeel :
              (∫⁻ suff : List Digest32,
                freeze512W (freeze512Eval modLimbs (pref ++ suff) (liftM (Sha256ROSpec.query q) >>= k) st).2
                ∂𝒟[sampleList (Ans := Digest32) (rem' + 1)]) =
              ∫⁻ d : Digest32,
                (∫⁻ suff' : List Digest32,
                  freeze512W (freeze512Eval modLimbs ((pref ++ [d]) ++ suff') (k d)
                    (freeze512Step modLimbs q d st)).2
                  ∂𝒟[sampleList (Ans := Digest32) rem'])
                ∂𝒟[($ᵗ Digest32 : ProbComp Digest32)] := by
            have hsmp : (sampleList (Ans := Digest32) (rem' + 1)) =
                (do let d ← $ᵗ Digest32; let suff' ← sampleList rem'; pure (d :: suff')) := rfl
            rw [hsmp, lintegral_evalDist_bind_of_discrete _ _ Measurable.of_discrete]
            refine MeasureTheory.lintegral_congr fun d => ?_
            rw [lintegral_evalDist_bind_of_discrete _ _ Measurable.of_discrete]
            refine MeasureTheory.lintegral_congr_ae (evalDist.ae_of_forall_mem_support _ _
              MeasurableSet.of_discrete fun suff' _ => ?_)
            dsimp only
            rw [evalDist_pure, MeasureTheory.lintegral_dirac, freeze512Eval_query_bind, hq]
            dsimp only
            have hget : (pref ++ d :: suff').getD st.realized.size default = d := by
              rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by omega), hlen,
                Nat.sub_self, List.getElem?_cons_zero]; rfl
            rw [hget, List.append_assoc, List.singleton_append]
          rw [hpeel]
          have hPerD : ∀ d : Digest32,
              (∫⁻ suff' : List Digest32,
                freeze512W (freeze512Eval modLimbs ((pref ++ [d]) ++ suff') (k d)
                  (freeze512Step modLimbs q d st)).2
                ∂𝒟[sampleList (Ans := Digest32) rem']) ≤
              freeze512W (freeze512Step modLimbs q d st) + (rem' : ℝ≥0∞) * (1 / 2 : ℝ≥0∞) ^ 512 := by
            intro d
            have hsz : (freeze512Step modLimbs q d st).realized.size = (pref ++ [d]).length := by
              have hs : (freeze512Step modLimbs q d st).realized.size = st.realized.size + 1 := by
                unfold freeze512Step
                cases expandSeedOf q with
                | none => simp [Array.size_push]
                | some p => dsimp only; split_ifs <;> simp [Array.size_push]
              simp [hs, hlen]
            exact ih d rem' (hrem' d) (pref ++ [d]) (freeze512Step modLimbs q d st) hsz
              (freeze512WF_step modLimbs q d st hq hwf)
          refine (MeasureTheory.lintegral_mono hPerD).trans ?_
          rw [MeasureTheory.lintegral_add_right _ measurable_const,
            MeasureTheory.lintegral_const, evalDist_apply_univ_eq_one, mul_one]
          refine (add_le_add (lintegral_freeze512Step_le modLimbs nMod hMod hBound h254 q st hwf) le_rfl).trans ?_
          rw [Nat.cast_add, Nat.cast_one]
          exact le_of_eq (by ring)

lemma prEvent_freeze512_nonempty_le (modLimbs : Limbs4) (nMod : Nat)
    (hMod : modLimbs.toNat = nMod) (hBound : nMod < 2 ^ 255) (h254 : 2 ^ 254 < nMod)
    {α : Type} (oa : OracleComp Sha256ROSpec α) {N_max : Nat} (hQG : oa.IsTotalQueryBound N_max) :
    Pr{let ω ← sampleList (Ans := Digest32) N_max}[
        (freeze512Eval modLimbs ω oa {}).2.frozen.Nonempty] ≤
      (N_max : ℝ≥0∞) * (1 / 2 : ℝ≥0∞) ^ 512 := by
  let : MeasurableSpace (List Digest32) := ⊤
  have hL := lintegral_freeze512Eval_le modLimbs nMod hMod hBound h254 oa N_max hQG [] {} rfl
    (freeze512WF_empty modLimbs)
  have hW0 : freeze512W ({} : Freeze512State) = 0 := by simp [freeze512W]
  rw [hW0, zero_add] at hL
  set E : Set (List Digest32) := {ω | (freeze512Eval modLimbs ω oa {}).2.frozen.Nonempty}
  rw [prEvent_eq_evalDist_of_discrete]
  change 𝒟[sampleList (Ans := Digest32) N_max] E ≤ _
  rw [← MeasureTheory.lintegral_indicator_one MeasurableSet.of_discrete]
  refine (MeasureTheory.lintegral_mono fun ω => ?_).trans (by simpa using hL)
  by_cases hE : ω ∈ E
  · simp only [Set.indicator_of_mem hE, Pi.one_apply]
    have hpos : 1 ≤ (freeze512Eval modLimbs ω oa {}).2.frozen.card := Finset.card_pos.mpr hE
    dsimp only [freeze512W]
    exact le_trans (by exact_mod_cast hpos) le_self_add
  · simp [Set.indicator_of_notMem hE]

/-- Prefix state of `freeze512Eval` stopping right before step `pref.length`, aligned with
`runPrefix`. -/
def runFreezeState (modLimbs : Limbs4) (pref : List Digest32) {α : Type}
    (oa : OracleComp Sha256ROSpec α) : Freeze512State → Freeze512State :=
  OracleComp.construct
    (fun _ st => st)
    (fun q _ rec st =>
      match st.cache q with
      | some v => rec v st
      | none =>
          if st.realized.size < pref.length then
            let d := pref.getD st.realized.size default
            rec d (freeze512Step modLimbs q d st)
          else st)
    oa

lemma runFreezeState_wf (modLimbs : Limbs4) (pref : List Digest32) {α : Type}
    (oa : OracleComp Sha256ROSpec α) :
    ∀ (st : Freeze512State), Freeze512WF modLimbs st →
      Freeze512WF modLimbs (runFreezeState modLimbs pref oa st) := by
  induction oa using OracleComp.inductionOn with
  | pure x => intro st hwf; exact hwf
  | query_bind q k ih =>
      intro st hwf
      simp only [runFreezeState, OracleComp.construct_query_bind]
      cases hq : st.cache q with
      | some v => exact ih v st hwf
      | none =>
          dsimp only
          split_ifs
          · exact ih _ _ (freeze512WF_step modLimbs q _ st hq hwf)
          · exact hwf

lemma runFreezeState_frozen_sub (modLimbs : Limbs4) (pref tail : List Digest32) {α : Type}
    (oa : OracleComp Sha256ROSpec α) :
    ∀ (st : Freeze512State),
      (runFreezeState modLimbs pref oa st).frozen ⊆
        (freeze512Eval modLimbs (pref ++ tail) oa st).2.frozen := by
  induction oa using OracleComp.inductionOn with
  | pure x => intro st; exact subset_rfl
  | query_bind q k ih =>
      intro st
      simp only [runFreezeState, OracleComp.construct_query_bind]
      rw [freeze512Eval_query_bind]
      cases hq : st.cache q with
      | some v => exact ih v st
      | none =>
          dsimp only
          split_ifs with hlt
          · have hget : (pref ++ tail).getD st.realized.size default = pref.getD st.realized.size default := by
              rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_append_left hlt]
            rw [hget]
            exact ih _ _
          · exact (freeze512Step_frozen_sub modLimbs q _ st).trans (freeze512Eval_frozen_sub modLimbs _ _ _)

lemma runFreezeState_cache_eq_runPrefix (modLimbs : Limbs4) (pref : List Digest32) {α : Type}
    (oa : OracleComp Sha256ROSpec α) :
    ∀ (st : Freeze512State) (b : ByteArray → Option Nat),
      match runPrefix pref oa st.cache b st.realized with
      | Sum.inl (_, c', _, _) => (runFreezeState modLimbs pref oa st).cache = c'
      | Sum.inr ⟨_, _, c', _, _⟩ => (runFreezeState modLimbs pref oa st).cache = c' := by
  induction oa using OracleComp.inductionOn with
  | pure x => intro st b; rfl
  | query_bind q k ih =>
      intro st b
      simp only [runPrefix, runFreezeState, OracleComp.construct_query_bind]
      cases hq : st.cache q with
      | some v => exact ih v st b
      | none =>
          dsimp only
          split_ifs with hlt
          · have hstepC : (freeze512Step modLimbs q (pref.getD st.realized.size default) st).cache =
                st.cache.cacheQuery q (pref.getD st.realized.size default) := by
              unfold freeze512Step
              cases expandSeedOf q with
              | none => rfl
              | some p => dsimp only; split_ifs <;> rfl
            have hstepR : (freeze512Step modLimbs q (pref.getD st.realized.size default) st).realized =
                st.realized.push (pref.getD st.realized.size default) := by
              unfold freeze512Step
              cases expandSeedOf q with
              | none => rfl
              | some p => dsimp only; split_ifs <;> rfl
            have hrec := ih (pref.getD st.realized.size default)
              (freeze512Step modLimbs q (pref.getD st.realized.size default) st)
              (Function.update b q (some st.realized.size))
            rwa [hstepC, hstepR] at hrec
          · rfl

/-- If `st.frozen = ∅` and no expand query of `s` in `[0, 1023]` is accepted (`nonZero = false`) in
`st.cache`, then at least `513` keys in `spartanExpandKeys s` are unqueried (`none`) in `st.cache`. -/
lemma unqueried_spartanExpandKeys_ge_513 (modLimbs : Limbs4) (st : Freeze512State)
    (hwf : Freeze512WF modLimbs st) (hNoF : st.frozen = ∅) (s : Digest32)
    (hNoAcc : ∀ i < transcriptSqueezeMaxAttempts, ∀ d,
      st.cache (encodeExpandQueryBytes transcriptExpandDomainTag s i.toUInt64) = some d →
      digestAccepted modLimbs false d = false) :
    513 ≤ ((spartanExpandKeys s).filter (fun q => st.cache q == none)).length := by
  have hNotK : s ∉ st.killed := by
    intro hk
    obtain ⟨i, hi, d, hcd, hacc⟩ := hwf.killed_imp s hk
    have hf := hNoAcc i hi d hcd
    rw [hf] at hacc; cases hacc
  have hNotF : s ∉ st.frozen := by rw [hNoF]; simp
  have hCntLt : st.counts s < 512 := hwf.counts_lt s hNotK hNotF
  have hCntEq := hwf.counts_eq s hNotK hNotF
  have hTot : (spartanExpandKeys s).length = 1024 := by
    simp [spartanExpandKeys, transcriptSqueezeMaxAttempts]
  have hSplit : ((spartanExpandKeys s).filter (fun q => st.cache q == none)).length +
      ((spartanExpandKeys s).filter (fun q => !(st.cache q == none))).length = 1024 := by
    have hAux : ∀ (l : List ByteArray) (p : ByteArray → Bool),
        (l.filter p).length + (l.filter (fun q => !p q)).length = l.length := by
      intro l p
      induction l with
      | nil => rfl
      | cons a tl ih =>
          simp only [List.filter_cons]
          cases p a <;> simp <;> omega
    rw [hAux, hTot]
  have hNd' : (spartanExpandKeys s).Nodup := by
    dsimp only [spartanExpandKeys]
    refine List.Nodup.map_on (fun i hi j hj hij => ?_) List.nodup_range
    rw [List.mem_range] at hi hj
    have h1 := expandSeedOf_encodeExpandQueryBytes s i.toUInt64
    have h2 := expandSeedOf_encodeExpandQueryBytes s j.toUInt64
    rw [hij] at h1
    have hctr : i.toUInt64 = j.toUInt64 := congrArg Prod.snd (Option.some.inj (h1.symm.trans h2))
    have hnat := congrArg UInt64.toNat hctr
    have h1024 : transcriptSqueezeMaxAttempts = 1024 := rfl
    have hsz64 : (2 : Nat) ^ 64 = 18446744073709551616 := by norm_num
    rw [UInt64.toNat_ofNat', UInt64.toNat_ofNat',
      Nat.mod_eq_of_lt (by omega : i < 2 ^ 64), Nat.mod_eq_of_lt (by omega : j < 2 ^ 64)] at hnat
    exact hnat
  have hCachedLe : ((spartanExpandKeys s).filter (fun q => !(st.cache q == none))).length ≤ st.counts s := by
    rw [hCntEq]
    have hNdF : ((spartanExpandKeys s).filter (fun q => !(st.cache q == none))).Nodup :=
      hNd'.filter _
    rw [← List.toFinset_card_of_nodup hNdF]
    refine Finset.card_le_card fun q hq => ?_
    rw [List.mem_toFinset, List.mem_filter] at hq
    rcases hq with ⟨hqMem, hne⟩
    simp only [spartanExpandKeys, List.mem_map, List.mem_range] at hqMem
    rcases hqMem with ⟨i, hi, rfl⟩
    have hcNe : st.cache (encodeExpandQueryBytes transcriptExpandDomainTag s i.toUInt64) ≠ none := by
      intro hnone; simp [hnone] at hne
    have hctrLt : i.toUInt64.toNat < transcriptSqueezeMaxAttempts := by
      have h1024 : transcriptSqueezeMaxAttempts = 1024 := rfl
      have hsz64 : (2 : Nat) ^ 64 = 18446744073709551616 := by norm_num
      rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega : i < 2 ^ 64)]; exact hi
    refine Finset.mem_filter.mpr ⟨(hwf.seen_iff _).mpr ⟨hcNe, s, i.toUInt64,
      expandSeedOf_encodeExpandQueryBytes s i.toUInt64, hctrLt⟩, ?_⟩
    simp only [isSeedExpand1024, expandSeedOf_encodeExpandQueryBytes, beq_self_eq_true,
      decide_eq_true hctrLt, Bool.and_self]
  omega

/-- Field-value collision predicate on two digests (`nonZero = false`). -/
def sameFieldVal (modLimbs : Limbs4) (d1 d2 : Digest32) : Bool :=
  digestAccepted modLimbs false d1 && digestAccepted modLimbs false d2 &&
    ((bytesTo255BitLimbs4 d1.toByteArray).toNat == (bytesTo255BitLimbs4 d2.toByteArray).toNat)

/-- Number of pairs `(e1, e2)` with `e1 < e2 < l.length` whose digests decode to the same field value. -/
def fieldPairs (modLimbs : Limbs4) (l : List Digest32) : Nat :=
  ((Finset.range l.length ×ˢ Finset.range l.length).filter
    fun p => p.1 < p.2 ∧ sameFieldVal modLimbs (l.getD p.1 default) (l.getD p.2 default) = true).card

lemma fieldPairs_take_le (modLimbs : Limbs4) (ω : List Digest32) (b : Nat) :
    fieldPairs modLimbs (ω.take b) ≤ fieldPairs modLimbs ω := by
  dsimp only [fieldPairs]
  refine Finset.card_le_card fun p hp => ?_
  simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hp ⊢
  rcases hp with ⟨⟨h1, h2⟩, hlt, hsf⟩
  have hle : (ω.take b).length ≤ ω.length := List.length_take_le' b ω
  have hlt1 : p.1 < b := lt_of_lt_of_le h1 (List.length_take_le b ω)
  have hlt2 : p.2 < b := lt_of_lt_of_le h2 (List.length_take_le b ω)
  have hg1 : (ω.take b).getD p.1 default = ω.getD p.1 default := by
    rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_take_of_lt hlt1]
  have hg2 : (ω.take b).getD p.2 default = ω.getD p.2 default := by
    rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_take_of_lt hlt2]
  rw [hg1, hg2] at hsf
  exact ⟨⟨lt_of_lt_of_le h1 hle, lt_of_lt_of_le h2 hle⟩, hlt, hsf⟩

lemma prEvent_sameFieldVal_le (modLimbs : Limbs4) (nMod : Nat)
    (hMod : modLimbs.toNat = nMod) (hBound : nMod < 2 ^ 255) (d1 : Digest32) :
    Pr{let d2 ← ($ᵗ Digest32 : ProbComp Digest32)}[sameFieldVal modLimbs d1 d2 = true] ≤
      (2 : ℝ≥0∞) / (2 ^ 256 : ℝ≥0∞) := by
  let : MeasurableSpace Digest32 := ⊤
  by_cases h1 : digestAccepted modLimbs false d1 = true
  · let v := (bytesTo255BitLimbs4 d1.toByteArray).toNat
    have hv : v < nMod := by
      have h := (digestAccepted_iff modLimbs false d1).mp h1
      rw [hMod] at h; exact h.1
    let S : Finset Digest32 := {digestWithIdx false v 0, digestWithIdx false v 1}
    have hSub : ∀ d2 : Digest32, sameFieldVal modLimbs d1 d2 = true → d2 ∈ S := by
      intro d2 hsf
      simp only [sameFieldVal, h1, Bool.true_and, Bool.and_eq_true, beq_iff_eq] at hsf
      rcases hsf with ⟨h2, hEq⟩
      let eqv := digestAcceptedEquiv modLimbs nMod hMod hBound false
      have hfun := eqv.left_inv ⟨d2, h2⟩
      set p := eqv ⟨d2, h2⟩
      have hp1 : p.1.val = v := by
        dsimp only [p, eqv, digestAcceptedEquiv]
        simp only [Bool.false_eq_true, ↓reduceIte]
        exact hEq.symm
      have hd2_eq : d2 = digestWithIdx false p.1.val p.2 := by
        have := congrArg Subtype.val hfun
        simpa [eqv, digestAcceptedEquiv, p] using this.symm
      rw [hd2_eq, hp1]
      rcases p.2 with ⟨b, hb⟩
      have hb01 : b = 0 ∨ b = 1 := by omega
      rcases hb01 with rfl | rfl <;> simp [S]
    have hPrLe : Pr{let d2 ← ($ᵗ Digest32 : ProbComp Digest32)}[sameFieldVal modLimbs d1 d2 = true] ≤
        Pr{let d2 ← ($ᵗ Digest32 : ProbComp Digest32)}[d2 ∈ S] := by
      rw [prEvent_eq_evalDist_of_discrete, prEvent_eq_evalDist_of_discrete]
      exact MeasureTheory.measure_mono fun d2 hd2 => hSub d2 hd2
    refine hPrLe.trans ?_
    rw [prEvent_eq_evalDist_of_discrete, ← MeasureTheory.lintegral_indicator_one MeasurableSet.of_discrete]
    have hind : (fun d2 : Digest32 => Set.indicator {d2 : Digest32 | d2 ∈ S} (1 : Digest32 → ℝ≥0∞) d2) =
        fun d2 => if d2 ∈ S then (1 : ℝ≥0∞) else 0 := by
      funext d2; by_cases h : d2 ∈ S <;> simp [Set.indicator, h]
    rw [hind, lintegral_uniformDigest32_mem_finset]
    refine ENNReal.div_le_div_right ?_ _
    have hcard : S.card ≤ 2 := by
      dsimp only [S]
      exact (Finset.card_insert_le _ _).trans (by simp)
    exact_mod_cast hcard
  · have hzero : Pr{let d2 ← ($ᵗ Digest32 : ProbComp Digest32)}[sameFieldVal modLimbs d1 d2 = true] = 0 := by
      rw [prEvent_eq_zero_iff]
      intro d2 _ hsf
      simp [sameFieldVal, h1] at hsf
    rw [hzero]; exact zero_le

lemma lintegral_two_pow_listDupCount_mul_fieldPairs_le (modLimbs : Limbs4) (nMod : Nat)
    (hMod : modLimbs.toNat = nMod) (hBound : nMod < 2 ^ 255) {N : Nat} (hN : N < 182 * 2 ^ 121) :
    letI : MeasurableSpace (List Digest32) := ⊤
    (∫⁻ ω : List Digest32,
      (2 : ℝ≥0∞) ^ listDupCount ω * (fieldPairs modLimbs ω : ℝ≥0∞)
      ∂𝒟[sampleList (Ans := Digest32) N]) ≤ 13 := by
  let : MeasurableSpace (List Digest32) := ⊤
  let Pairs : Finset (Nat × Nat) :=
    (Finset.range N ×ˢ Finset.range N).filter (fun p => p.1 < p.2)
  have hPt : ∀ ω ∈ support (sampleList (Ans := Digest32) N),
      (2 : ℝ≥0∞) ^ listDupCount ω * (fieldPairs modLimbs ω : ℝ≥0∞) =
      ∑ p ∈ Pairs, (2 : ℝ≥0∞) ^ listDupCount ω *
        (if sameFieldVal modLimbs (ω.getD p.1 default) (ω.getD p.2 default) = true then 1 else 0) := by
    intro ω hω
    have hLen : ω.length = N := length_of_mem_support_sampleList N ω hω
    rw [← Finset.mul_sum]
    congr 1
    dsimp only [fieldPairs, Pairs]
    rw [hLen, ← Finset.filter_filter, Finset.card_filter, Nat.cast_sum]
    refine Finset.sum_congr rfl fun p _ => by split_ifs <;> simp
  rw [MeasureTheory.lintegral_congr_ae (evalDist.ae_of_forall_mem_support _ _ MeasurableSet.of_discrete hPt),
    MeasureTheory.lintegral_finsetSum _ fun _ _ => Measurable.of_discrete]
  have hEach : ∀ p ∈ Pairs,
      (∫⁻ ω : List Digest32, (2 : ℝ≥0∞) ^ listDupCount ω *
        (if sameFieldVal modLimbs (ω.getD p.1 default) (ω.getD p.2 default) = true then 1 else 0)
        ∂𝒟[sampleList (Ans := Digest32) N]) ≤ 6 * ((2 : ℝ≥0∞) / (2 ^ 256 : ℝ≥0∞)) := by
    intro p hp
    simp only [Pairs, Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hp
    exact lintegral_two_pow_listDupCount_mul_pair_le hN (sameFieldVal modLimbs)
      ((2 : ℝ≥0∞) / (2 ^ 256 : ℝ≥0∞)) (prEvent_sameFieldVal_le modLimbs nMod hMod hBound)
      p.1 p.2 hp.2 hp.1.2
  refine (Finset.sum_le_sum hEach).trans ?_
  rw [Finset.sum_const, nsmul_eq_mul]
  have hPairsCard : Pairs.card ≤ N * N / 2 := by
    have h2 : 2 * Pairs.card ≤ N * N := by
      let Pairs' : Finset (Nat × Nat) :=
        (Finset.range N ×ˢ Finset.range N).filter (fun p => p.2 < p.1)
      have hDisj : Disjoint Pairs Pairs' := Finset.disjoint_left.mpr fun p h1 h2 => by
        simp only [Pairs, Pairs', Finset.mem_filter] at h1 h2; omega
      have hSub : Pairs ∪ Pairs' ⊆ Finset.range N ×ˢ Finset.range N :=
        Finset.union_subset (Finset.filter_subset _ _) (Finset.filter_subset _ _)
      have hSwap : Pairs'.card = Pairs.card := by
        refine Finset.card_bij (fun p _ => (p.2, p.1)) ?_ ?_ ?_
        · intro p hp; simp only [Pairs, Pairs', Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hp ⊢
          exact ⟨⟨hp.1.2, hp.1.1⟩, hp.2⟩
        · intro a _ b _ h; exact Prod.ext (congrArg Prod.snd h) (congrArg Prod.fst h)
        · intro p hp; simp only [Pairs, Pairs', Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hp ⊢
          exact ⟨(p.2, p.1), ⟨⟨hp.1.2, hp.1.1⟩, hp.2⟩, rfl⟩
      have hc := Finset.card_le_card hSub
      rw [Finset.card_union_of_disjoint hDisj, hSwap, Finset.card_product, Finset.card_range] at hc
      omega
    omega
  calc (Pairs.card : ℝ≥0∞) * (6 * ((2 : ℝ≥0∞) / (2 ^ 256 : ℝ≥0∞)))
      = ((Pairs.card * 12 : Nat) : ℝ≥0∞) / (2 ^ 256 : ℝ≥0∞) := by
          rw [mul_div_assoc', mul_div_assoc', ← mul_assoc]; congr 1; push_cast; ring
    _ ≤ ((13 * 2 ^ 256 : Nat) : ℝ≥0∞) / (2 ^ 256 : ℝ≥0∞) := by
          refine ENNReal.div_le_div_right ?_ _
          have hNat : Pairs.card * 12 ≤ 13 * 2 ^ 256 := by
            have hNN : N * N ≤ (182 * 2 ^ 121) * (182 * 2 ^ 121) := Nat.mul_le_mul (by omega) (by omega)
            have h6 : Pairs.card * 12 ≤ 6 * (N * N) := by omega
            have hnum : 6 * ((182 * 2 ^ 121) * (182 * 2 ^ 121)) ≤ 13 * 2 ^ 256 := by norm_num
            exact h6.trans ((Nat.mul_le_mul_left 6 hNN).trans hnum)
          exact_mod_cast hNat
    _ = 13 := by
          rw [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
          exact ENNReal.mul_div_cancel_right (by positivity) (by finiteness)

/-- Monotone-variable generalization of `sum_prefix_key_le_of_uniqueAfterProver`: handles
`W key pref ≤ C_const + C_var pref` where `C_var (ω.take b) ≤ C_var ω`. -/
lemma sum_prefix_key_le_of_uniqueAfterProver_monotone {POut Full Proj Key : Type} [DecidableEq Key]
    {detProver : OracleComp Sha256ROSpec POut}
    {verif : POut → OracleComp Sha256ROSpec (Option (Full × Proj × List ByteArray))}
    {Q N_max : Nat}
    (hQ : OracleComp.IsTotalQueryBound detProver Q)
    {slotOf : Stage4View Proj → Option Nat}
    (hUniq : SlotUniqueAfterProver detProver verif slotOf)
    (slotOfKey : Key → Nat)
    (ok : Key → Stage4View Proj → Bool)
    (hOkSlot : ∀ key v, ok key v = true → slotOf v = some (slotOfKey key))
    (M : List Digest32 → Nat)
    (hKeyMult : KeyMultiplicityBound (detProver >>= verif) ok slotOfKey M)
    (hM_mono : ∀ ω b, M (ω.take b) ≤ M ω)
    (C_mult : ℝ≥0∞)
    (hM_int : letI : MeasurableSpace (List Digest32) := ⊤
      (∑ t ∈ Finset.range Q,
        ∫⁻ ω : List Digest32, (M (ω.take t) : ℝ≥0∞) ∂𝒟[sampleList (Ans := Digest32) N_max]) +
      (∫⁻ ω : List Digest32, (M ω : ℝ≥0∞) ∂𝒟[sampleList (Ans := Digest32) N_max]) ≤
        C_mult * (Q + 1 : ℝ≥0∞))
    (AllKeys : Finset Key) (hAllLt : ∀ key ∈ AllKeys, slotOfKey key < N_max)
    (W : Key → List Digest32 → ℝ≥0∞) (C_const : ℝ≥0∞) (C_var : List Digest32 → ℝ≥0∞)
    (hVarMono : ∀ ω b, C_var (ω.take b) ≤ C_var ω)
    (hBound : ∀ (key : Key) (pref : List Digest32),
      pref.length = slotOfKey key →
      (∃ tail v, runView (detProver >>= verif) (pref ++ tail) = some v ∧ ok key v = true) →
      W key pref ≤ C_const + C_var pref)
    (hZero : ∀ (key : Key) (pref : List Digest32),
      pref.length = slotOfKey key →
      ¬ (∃ tail v, runView (detProver >>= verif) (pref ++ tail) = some v ∧ ok key v = true) →
      W key pref = 0) :
    letI : MeasurableSpace (List Digest32) := ⊤
    ∑ key ∈ AllKeys,
      ∫⁻ pref : List Digest32, W key pref ∂𝒟[sampleList (Ans := Digest32) (slotOfKey key)] ≤
      C_mult * (Q + 1 : ℝ≥0∞) * C_const +
        (Q + 1 : ℝ≥0∞) * ∫⁻ ω : List Digest32, (M ω : ℝ≥0∞) * C_var ω ∂𝒟[sampleList (Ans := Digest32) N_max] := by
  classical
  let : MeasurableSpace (List Digest32) := ⊤
  have hTerm : ∀ key ∈ AllKeys,
      (∫⁻ pref : List Digest32, W key pref ∂𝒟[sampleList (Ans := Digest32) (slotOfKey key)]) =
      ∫⁻ ω : List Digest32, W key (ω.take (slotOfKey key)) ∂𝒟[sampleList (Ans := Digest32) N_max] := fun key hkey => by
    have hTake := evalDistEq_sampleList_take (Nat.le_of_lt (hAllLt key hkey))
    rw [← hTake.evalDist_eq, lintegral_evalDist_map_of_discrete]
  rw [Finset.sum_congr rfl hTerm, ← MeasureTheory.lintegral_finsetSum _ fun _ _ => Measurable.of_discrete]
  have hPt : ∀ ω ∈ support (sampleList (Ans := Digest32) N_max),
      (∑ key ∈ AllKeys, W key (ω.take (slotOfKey key))) ≤
      (((∑ t ∈ Finset.range Q, (M (ω.take t) : ℝ≥0∞)) + (M ω : ℝ≥0∞)) * C_const +
        (Q + 1 : ℝ≥0∞) * ((M ω : ℝ≥0∞) * C_var ω)) := by
    intro ω hω
    have hLen : ω.length = N_max := length_of_mem_support_sampleList N_max ω hω
    set qp := (detEval (fun _ d => d) default ω detProver ∅ (fun _ => none) #[]).2.2.2.size
    have hqpLe : qp ≤ Q := by
      simpa [qp] using detEval_realized_size_le_of_isTotalQueryBound (fun _ d => d) default ω detProver Q hQ ∅ (fun _ => none) #[]
    set S_act := AllKeys.filter (fun key =>
      ∃ tail v, runView (detProver >>= verif) (ω.take (slotOfKey key) ++ tail) = some v ∧ ok key v = true)
    set Slots : Finset (Fin N_max) := Finset.univ.filter (fun j : Fin N_max =>
      ∃ tail v, runView (detProver >>= verif) (ω.take j.val ++ tail) = some v ∧ slotOf v = some j.val)
    set Slt := Slots.filter (fun j : Fin N_max => j.val < qp)
    set Sge := Slots.filter (fun j : Fin N_max => ¬ j.val < qp)
    have hGeC : Sge.card ≤ 1 := by
      refine Finset.card_le_one.mpr fun a ha b hb => ?_
      rcases Finset.mem_filter.mp ha with ⟨haS, haGe⟩
      rcases Finset.mem_filter.mp hb with ⟨hbS, hbGe⟩
      rcases (Finset.mem_filter.mp haS).2 with ⟨t1, v1, hr1, hs1⟩
      rcases (Finset.mem_filter.mp hbS).2 with ⟨t2, v2, hr2, hs2⟩
      exact Fin.ext (hUniq ω a.val b.val t1 t2 v1 v2 (Nat.le_of_not_lt haGe) (Nat.le_of_not_lt hbGe)
        (hLen.symm ▸ a.isLt) (hLen.symm ▸ b.isLt) hr1 hs1 hr2 hs2)
    have hActCard : S_act.card ≤ (∑ t ∈ Finset.range Q, M (ω.take t)) + M ω := by
      have hFiber : S_act.card = ∑ j ∈ Slots, (S_act.filter (fun key => slotOfKey key = j.val)).card := by
        rw [← Finset.card_biUnion]
        · congr 1; ext key
          simp only [Finset.mem_biUnion, Finset.mem_filter, Slots, S_act, Finset.mem_univ, true_and]
          constructor
          · intro ⟨hIn, tail, v, hr, hok⟩
            exact ⟨⟨slotOfKey key, hAllLt key hIn⟩, ⟨tail, v, hr, hOkSlot key v hok⟩, ⟨hIn, tail, v, hr, hok⟩, rfl⟩
          · rintro ⟨_, _, hk, _⟩; exact hk
        · intro a _ b _ hab
          refine Finset.disjoint_left.mpr fun key hka hkb => hab (Fin.ext ?_)
          exact ((Finset.mem_filter.mp hka).2).symm.trans (Finset.mem_filter.mp hkb).2
      have hEach : ∀ j ∈ Slots, (S_act.filter (fun key => slotOfKey key = j.val)).card ≤ M (ω.take j.val) := fun j _ => by
        have hTakeLen : (ω.take j.val).length = j.val := List.length_take_of_le (by omega)
        rcases hKeyMult j.val (ω.take j.val) hTakeLen with ⟨Sj, hSjCard, hSjMem⟩
        have hSub : S_act.filter (fun key => slotOfKey key = j.val) ⊆ Sj := by
          intro key hkey
          rcases Finset.mem_filter.mp hkey with ⟨hkAct, hSlotEq⟩
          rcases (Finset.mem_filter.mp hkAct).2 with ⟨tail, v, hr, hok⟩
          rw [hSlotEq] at hr
          exact hSjMem key tail v hr hok hSlotEq
        exact (Finset.card_le_card hSub).trans hSjCard
      have hSplit : (∑ j ∈ Slots, M (ω.take j.val)) =
          (∑ j ∈ Slt, M (ω.take j.val)) + (∑ j ∈ Sge, M (ω.take j.val)) :=
        (Finset.sum_filter_add_sum_filter_not Slots (fun j : Fin N_max => j.val < qp) (fun j => M (ω.take j.val))).symm
      have hSltLe : (∑ j ∈ Slt, M (ω.take j.val)) ≤ ∑ t ∈ Finset.range Q, M (ω.take t) := by
        have hImg : (∑ j ∈ Slt, M (ω.take j.val)) = ∑ t ∈ Slt.image Fin.val, M (ω.take t) :=
          (Finset.sum_image (f := fun t => M (ω.take t)) (g := Fin.val) (fun a _ b _ hab => Fin.ext hab)).symm
        rw [hImg]
        refine Finset.sum_le_sum_of_subset fun t ht => ?_
        rcases Finset.mem_image.mp ht with ⟨j, hj, rfl⟩
        exact Finset.mem_range.mpr (lt_of_lt_of_le (Finset.mem_filter.mp hj).2 hqpLe)
      have hSgeLe : (∑ j ∈ Sge, M (ω.take j.val)) ≤ M ω := by
        calc (∑ j ∈ Sge, M (ω.take j.val))
            ≤ ∑ _j ∈ Sge, M ω := Finset.sum_le_sum fun j _ => hM_mono ω j.val
          _ = Sge.card * M ω := by simp [Finset.sum_const, smul_eq_mul]
          _ ≤ 1 * M ω := Nat.mul_le_mul_right _ hGeC
          _ = M ω := Nat.one_mul _
      rw [hFiber]
      exact (Finset.sum_le_sum hEach).trans (hSplit ▸ Nat.add_le_add hSltLe hSgeLe)
    have hMsumLe : (∑ t ∈ Finset.range Q, (M (ω.take t) : ℝ≥0∞)) + (M ω : ℝ≥0∞) ≤
        (Q + 1 : ℝ≥0∞) * (M ω : ℝ≥0∞) := by
      have h1 : (∑ t ∈ Finset.range Q, (M (ω.take t) : ℝ≥0∞)) ≤ (Q : ℝ≥0∞) * (M ω : ℝ≥0∞) := by
        calc _ ≤ ∑ _t ∈ Finset.range Q, (M ω : ℝ≥0∞) := Finset.sum_le_sum fun t _ => by exact_mod_cast hM_mono ω t
          _ = (Q : ℝ≥0∞) * (M ω : ℝ≥0∞) := by simp [Finset.sum_const, nsmul_eq_mul]
      calc _ ≤ (Q : ℝ≥0∞) * (M ω : ℝ≥0∞) + (M ω : ℝ≥0∞) := add_le_add h1 le_rfl
        _ = (Q + 1 : ℝ≥0∞) * (M ω : ℝ≥0∞) := by ring
    have hEqSum : ∑ key ∈ AllKeys, W key (ω.take (slotOfKey key)) =
        ∑ key ∈ S_act, W key (ω.take (slotOfKey key)) := by
      symm
      refine Finset.sum_subset (Finset.filter_subset _ _) fun key hIn hNot => ?_
      have hlt := hAllLt key hIn
      exact hZero key _ (List.length_take_of_le (by omega)) (by simpa [S_act, hIn] using hNot)
    rw [hEqSum]
    calc ∑ key ∈ S_act, W key (ω.take (slotOfKey key))
        ≤ ∑ _key ∈ S_act, (C_const + C_var ω) := Finset.sum_le_sum fun key hkey => by
            have hIn := (Finset.mem_filter.mp hkey).1
            have hlt := hAllLt key hIn
            exact (hBound key _ (List.length_take_of_le (by omega)) (Finset.mem_filter.mp hkey).2).trans
              (add_le_add le_rfl (hVarMono ω (slotOfKey key)))
      _ = (S_act.card : ℝ≥0∞) * (C_const + C_var ω) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (((∑ t ∈ Finset.range Q, (M (ω.take t) : ℝ≥0∞)) + (M ω : ℝ≥0∞)) * (C_const + C_var ω)) := by
            have hc : (S_act.card : ℝ≥0∞) ≤ (∑ t ∈ Finset.range Q, (M (ω.take t) : ℝ≥0∞)) + (M ω : ℝ≥0∞) := by
              have hcast : (((∑ t ∈ Finset.range Q, M (ω.take t)) + M ω : Nat) : ℝ≥0∞) =
                  (∑ t ∈ Finset.range Q, (M (ω.take t) : ℝ≥0∞)) + (M ω : ℝ≥0∞) := by push_cast; rfl
              rw [← hcast]; exact_mod_cast hActCard
            gcongr
      _ = ((∑ t ∈ Finset.range Q, (M (ω.take t) : ℝ≥0∞)) + (M ω : ℝ≥0∞)) * C_const +
          ((∑ t ∈ Finset.range Q, (M (ω.take t) : ℝ≥0∞)) + (M ω : ℝ≥0∞)) * C_var ω := mul_add _ _ _
      _ ≤ ((∑ t ∈ Finset.range Q, (M (ω.take t) : ℝ≥0∞)) + (M ω : ℝ≥0∞)) * C_const +
          ((Q + 1 : ℝ≥0∞) * (M ω : ℝ≥0∞)) * C_var ω := add_le_add le_rfl (mul_le_mul_of_nonneg_right hMsumLe zero_le)
      _ = _ := by rw [mul_assoc]
  refine (MeasureTheory.lintegral_mono_ae (evalDist.ae_of_forall_mem_support _ _ MeasurableSet.of_discrete hPt)).trans ?_
  rw [MeasureTheory.lintegral_add_left Measurable.of_discrete,
    MeasureTheory.lintegral_mul_const _ Measurable.of_discrete,
    MeasureTheory.lintegral_add_left Measurable.of_discrete,
    MeasureTheory.lintegral_finsetSum _ fun _ _ => Measurable.of_discrete,
    MeasureTheory.lintegral_const_mul _ Measurable.of_discrete]
  exact add_le_add (mul_le_mul_of_nonneg_right hM_int bot_le) le_rfl

/-! #### 6B.3: Stages 1–3 Framing Injectivity, Prefix-Chain Multiplicity, & `outer_tau` Schwartz-Zippel -/

lemma spartan_qOuter_inj {F Comm : Type} [FieldModel F] {isOn : Comm → Bool}
    {trOps : ROTranscriptOps F Comm} (hOps : LawfulROTranscriptOps F Comm isOn trOps)
    (j : Nat) (pre1 pre2 : ByteArray) (p1 p2 : UniPolyDeg3 F)
    (heq : pre1 ++ hOps.arrayEnc (Sumcheck.roundLabel "outer" j) #[p1.c0, p1.c2, p1.c3] ++
        encodeFramedHeaderBytes transcriptTagRatchet (Sumcheck.roundLabel "outer" j) =
      pre2 ++ hOps.arrayEnc (Sumcheck.roundLabel "outer" j) #[p2.c0, p2.c2, p2.c3] ++
        encodeFramedHeaderBytes transcriptTagRatchet (Sumcheck.roundLabel "outer" j)) :
    p1 = p2 := by
  have hsz : (#[p1.c0, p1.c2, p1.c3] : Array F).size = (#[p2.c0, p2.c2, p2.c3] : Array F).size := rfl
  have h1 := (byteArray_append_right_inj_of_size_eq rfl heq).1
  have h2 := (byteArray_append_right_inj_of_size_eq
    (by rw [hOps.arrayEnc_size, hOps.arrayEnc_size, hsz]) h1).2
  have harr := hOps.arrayEnc_inj (Sumcheck.roundLabel "outer" j) hsz h2
  have hc0 : p1.c0 = p2.c0 := by simpa using congrArg (fun a : Array F => a.getD 0 0) harr
  have hc2 : p1.c2 = p2.c2 := by simpa using congrArg (fun a : Array F => a.getD 1 0) harr
  have hc3 : p1.c3 = p2.c3 := by simpa using congrArg (fun a : Array F => a.getD 2 0) harr
  cases p1; cases p2; simp_all

lemma spartan_qInnerR_inj {F Comm : Type} [FieldModel F] {isOn : Comm → Bool}
    {trOps : ROTranscriptOps F Comm} (hOps : LawfulROTranscriptOps F Comm isOn trOps)
    (pre1 pre2 : ByteArray) (vA1 vB1 vC1 vE1 vA2 vB2 vC2 vE2 : F)
    (heq : pre1 ++ hOps.arrayEnc "outer_evals" #[vA1, vB1, vC1, vE1] ++
        encodeFramedHeaderBytes transcriptTagRatchet "inner_r" =
      pre2 ++ hOps.arrayEnc "outer_evals" #[vA2, vB2, vC2, vE2] ++
        encodeFramedHeaderBytes transcriptTagRatchet "inner_r") :
    vA1 = vA2 ∧ vB1 = vB2 ∧ vC1 = vC2 ∧ vE1 = vE2 := by
  have hsz : (#[vA1, vB1, vC1, vE1] : Array F).size = (#[vA2, vB2, vC2, vE2] : Array F).size := rfl
  have h1 := (byteArray_append_right_inj_of_size_eq rfl heq).1
  have h2 := (byteArray_append_right_inj_of_size_eq
    (by rw [hOps.arrayEnc_size, hOps.arrayEnc_size, hsz]) h1).2
  have harr := hOps.arrayEnc_inj "outer_evals" hsz h2
  refine ⟨?_, ?_, ?_, ?_⟩
  · simpa using congrArg (fun a : Array F => a.getD 0 0) harr
  · simpa using congrArg (fun a : Array F => a.getD 1 0) harr
  · simpa using congrArg (fun a : Array F => a.getD 2 0) harr
  · simpa using congrArg (fun a : Array F => a.getD 3 0) harr

lemma spartan_qInner_inj {F Comm : Type} [FieldModel F] {isOn : Comm → Bool}
    {trOps : ROTranscriptOps F Comm} (hOps : LawfulROTranscriptOps F Comm isOn trOps)
    (j : Nat) (pre1 pre2 : ByteArray) (p1 p2 : UniPolyDeg2 F)
    (heq : pre1 ++ hOps.arrayEnc (Sumcheck.roundLabel "inner" j) #[p1.c0, p1.c2] ++
        encodeFramedHeaderBytes transcriptTagRatchet (Sumcheck.roundLabel "inner" j) =
      pre2 ++ hOps.arrayEnc (Sumcheck.roundLabel "inner" j) #[p2.c0, p2.c2] ++
        encodeFramedHeaderBytes transcriptTagRatchet (Sumcheck.roundLabel "inner" j)) :
    p1 = p2 := by
  have hsz : (#[p1.c0, p1.c2] : Array F).size = (#[p2.c0, p2.c2] : Array F).size := rfl
  have h1 := (byteArray_append_right_inj_of_size_eq rfl heq).1
  have h2 := (byteArray_append_right_inj_of_size_eq
    (by rw [hOps.arrayEnc_size, hOps.arrayEnc_size, hsz]) h1).2
  have harr := hOps.arrayEnc_inj (Sumcheck.roundLabel "inner" j) hsz h2
  have hc0 : p1.c0 = p2.c0 := by simpa using congrArg (fun a : Array F => a.getD 0 0) harr
  have hc2 : p1.c2 = p2.c2 := by simpa using congrArg (fun a : Array F => a.getD 1 0) harr
  cases p1; cases p2; simp_all

lemma spartan_qBatchBeta_inj {F Comm : Type} [FieldModel F] {isOn : Comm → Bool}
    {trOps : ROTranscriptOps F Comm} (hOps : LawfulROTranscriptOps F Comm isOn trOps)
    (pre1 pre2 : ByteArray) (vW1 vW2 : F)
    (heq : pre1 ++ hOps.scalarEnc "inner_vW" vW1 ++
        encodeFramedHeaderBytes transcriptTagRatchet "batch_beta" =
      pre2 ++ hOps.scalarEnc "inner_vW" vW2 ++
        encodeFramedHeaderBytes transcriptTagRatchet "batch_beta") :
    vW1 = vW2 := by
  have h1 := (byteArray_append_right_inj_of_size_eq rfl heq).1
  have h2 := (byteArray_append_right_inj_of_size_eq
    (by rw [hOps.scalarEnc_size, hOps.scalarEnc_size]) h1).2
  exact hOps.scalarEnc_inj "inner_vW" h2

lemma spartan_qBatch_inj {F Comm : Type} [FieldModel F] {isOn : Comm → Bool}
    {trOps : ROTranscriptOps F Comm} (hOps : LawfulROTranscriptOps F Comm isOn trOps)
    (j : Nat) (pre1 pre2 : ByteArray) (p1 p2 : UniPolyDeg2 F)
    (heq : pre1 ++ hOps.arrayEnc (Sumcheck.roundLabel "batch" j) #[p1.c0, p1.c2] ++
        encodeFramedHeaderBytes transcriptTagRatchet (Sumcheck.roundLabel "batch" j) =
      pre2 ++ hOps.arrayEnc (Sumcheck.roundLabel "batch" j) #[p2.c0, p2.c2] ++
        encodeFramedHeaderBytes transcriptTagRatchet (Sumcheck.roundLabel "batch" j)) :
    p1 = p2 := by
  have hsz : (#[p1.c0, p1.c2] : Array F).size = (#[p2.c0, p2.c2] : Array F).size := rfl
  have h1 := (byteArray_append_right_inj_of_size_eq rfl heq).1
  have h2 := (byteArray_append_right_inj_of_size_eq
    (by rw [hOps.arrayEnc_size, hOps.arrayEnc_size, hsz]) h1).2
  have harr := hOps.arrayEnc_inj (Sumcheck.roundLabel "batch" j) hsz h2
  have hc0 : p1.c0 = p2.c0 := by simpa using congrArg (fun a : Array F => a.getD 0 0) harr
  have hc2 : p1.c2 = p2.c2 := by simpa using congrArg (fun a : Array F => a.getD 1 0) harr
  cases p1; cases p2; simp_all

/-- Slot-prefix predicate for ratchet index `idx`: checks that `slotsThroughC.take (idx + 1)`
is strictly increasing and equals `ch`. -/
def spartanOkPrefixIdx {F : Type}
    (modLimbs : Limbs4) (ofCanonical : Limbs4 → F) (fallbackZero fallbackOne : F)
    (shape : R1CSShape F) (idx : Fin (spartanNumRatchets shape))
    (ch : List Nat) (v : Stage4View (F × Array F × RelaxedR1CSSNARK Unit F)) : Bool :=
  match spartanDecodeStage4 modLimbs ofCanonical fallbackZero fallbackOne shape v with
  | none => false
  | some sp =>
      listStrictlyInc (sp.slotsThroughC.take (idx.val + 1)) &&
      (sp.slotsThroughC.take (idx.val + 1) == ch)

lemma spartanOkPrefixIdx_slot {F : Type}
    (modLimbs : Limbs4) (ofCanonical : Limbs4 → F) (fallbackZero fallbackOne : F)
    (shape : R1CSShape F) (idx : Fin (spartanNumRatchets shape))
    (ch : List Nat) (v : Stage4View (F × Array F × RelaxedR1CSSNARK Unit F))
    (hOk : spartanOkPrefixIdx modLimbs ofCanonical fallbackZero fallbackOne shape idx ch v = true) :
    ((spartanDecodeStage4 modLimbs ofCanonical fallbackZero fallbackOne shape v).bind fun sp =>
      if listStrictlyInc (sp.slotsThroughC.take (idx.val + 1)) then
        some (sp.slotsThroughC.getD idx.val 0)
      else none) = some (ch.getLastD 0) := by
  dsimp only [spartanOkPrefixIdx] at hOk
  cases hDec : spartanDecodeStage4 modLimbs ofCanonical fallbackZero fallbackOne shape v with
  | none => rw [hDec] at hOk; simp at hOk
  | some sp =>
      rw [hDec] at hOk
      simp only [Bool.and_eq_true, beq_iff_eq] at hOk
      rcases hOk with ⟨hInc, hChEq⟩
      simp only [Option.bind_some, hInc, ↓reduceIte, Option.some.injEq]
      cases hFull : spartanDecodeFull modLimbs ofCanonical fallbackZero fallbackOne
          shape.numRoundsX shape.numRoundsY shape.numRoundsK v with
      | none => simp [spartanDecodeStage4, hFull] at hDec
      | some df =>
          simp only [spartanDecodeStage4, hFull, Option.map_some, Option.some.injEq] at hDec
          subst hDec
          have hLenC := decodedSpartan_slotsThroughC_length shape df
          have hTakeLen : (df.toStage4.slotsThroughC.take (idx.val + 1)).length = idx.val + 1 := by
            rw [List.length_take]; exact Nat.min_eq_left (by omega)
          rw [← hChEq, list_getLastD_eq_getElem _ 0 (by omega), List.getElem_take,
            List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega)]
          simp [hTakeLen]

/-- `KeyMultiplicityBound` for any ratchet prefix chain `0..idx` (`1 ≤ idx`). -/
lemma spartan_keyMultiplicityBound_prefixIdx
    {F Comm Jac CK StdInst RelInst G : Type}
    [FieldModel F] [TranscriptField F] [AddCommGroup G]
    [C : LawfulCommitmentCurve F Comm Jac CK StdInst RelInst G]
    {trOps : ROTranscriptOps F Comm}
    (hOps : LawfulROTranscriptOps F Comm C.ipaOps.affineIsOnCurve trOps)
    (shape : R1CSShape F) (ck : CK)
    (detProver : OracleComp Sha256ROSpec (ROTranscript × RelInst × RelaxedR1CSSNARK Comm F))
    (idx : Fin (spartanNumRatchets shape)) (hidx : 1 ≤ idx.val) :
    KeyMultiplicityBound (spartanProgDet (C := C) trOps shape ck detProver)
      (spartanOkPrefixIdx hOps.modLimbs hOps.ofCanonical hOps.fallbackZero hOps.fallbackOne shape idx)
      (fun ch => ch.getLastD 0) (fun pref => 2 ^ listDupCount pref) := by
  apply keyMultiplicityBound_of_backwardRatchetChain _ _ (idx.val - 1)
  intro ω ch v hRun hOk
  have td := Classical.choice (spartan_trace_spec hOps shape ck detProver ω v hRun)
  dsimp only [spartanOkPrefixIdx, spartanDecodeStage4] at hOk
  rw [td.hDecodeFull, Option.map_some] at hOk
  simp only [Bool.and_eq_true, beq_iff_eq] at hOk
  rcases hOk with ⟨hInc, hChEq⟩
  have hLenC := decodedSpartan_slotsThroughC_length shape td.df
  have hTakeLen : (td.df.toStage4.slotsThroughC.take (idx.val + 1)).length = idx.val + 1 := by
    rw [List.length_take]; exact Nat.min_eq_left (by omega)
  have hLen : ch.length = (idx.val - 1) + 2 := by rw [← hChEq, hTakeLen]; omega
  refine ⟨hLen, fun i hi => listStrictlyInc_getElem_lt ch (hChEq ▸ hInc) (by omega) hi (by omega),
    fun i => td.ratchetQs.getD i.val ByteArray.empty, ?_, ?_⟩
  · intro i
    have hB := (td.hRatchetBirth ⟨i.val, by have := i.isLt; omega⟩).1
    dsimp only at hB
    have hGet : td.df.toStage4.slotsThroughC.getD i.val 0 = ch[i.val]'(by omega) := by
      have h1 : ch[i.val]'(by omega) = (td.df.toStage4.slotsThroughC.take (idx.val + 1))[i.val]'(by rw [hChEq]; omega) := by
        simp only [hChEq]
      rw [h1, List.getElem_take, List.getD_eq_getElem?_getD,
        List.getElem?_eq_getElem (by have := i.isLt; omega)]
      rfl
    rw [hGet] at hB; exact hB
  · intro i hi
    have hS := td.hRatchetStep i (by omega)
    have hGet : td.df.toStage4.slotsThroughC.getD i 0 = ch[i]'(by omega) := by
      have h1 : ch[i]'(by omega) = (td.df.toStage4.slotsThroughC.take (idx.val + 1))[i]'(by rw [hChEq]; omega) := by
        simp only [hChEq]
      rw [h1, List.getElem_take, List.getD_eq_getElem?_getD,
        List.getElem?_eq_getElem (by omega)]
      rfl
    rw [hGet] at hS; exact hS

lemma listStrictlyInc_take_of_listStrictlyInc : ∀ (l : List Nat) (n : Nat),
    listStrictlyInc l = true → listStrictlyInc (l.take n) = true
  | [], _, _ => by simp [listStrictlyInc]
  | [_], 0, _ => rfl
  | [_], _ + 1, _ => by simp [listStrictlyInc]
  | _ :: _ :: _, 0, _ => rfl
  | _ :: _ :: _, 1, _ => rfl
  | a :: b :: rest, n + 2, h => by
      simp only [List.take_succ_cons, listStrictlyInc, Bool.and_eq_true] at h ⊢
      exact ⟨h.1, listStrictlyInc_take_of_listStrictlyInc (b :: rest) (n + 1) h.2⟩

/-- Splitting a sum over `range (2 * M)` into even and odd indices. -/
lemma sum_range_two_mul {F : Type} [AddCommMonoid F] (f : Nat → F) :
    ∀ M : Nat, ∑ i ∈ Finset.range (2 * M), f i = ∑ k ∈ Finset.range M, (f (2 * k) + f (2 * k + 1))
  | 0 => by simp
  | M + 1 => by
      rw [show 2 * (M + 1) = (2 * M + 1) + 1 by omega, Finset.sum_range_succ,
        Finset.sum_range_succ, sum_range_two_mul f M, Finset.sum_range_succ, add_assoc]

/-- Pushing one coordinate onto `r` splits `EqPoly.evalBits` on even and odd hypercube indices. -/
lemma eqPoly_evalBits_push_even_odd {F : Type} [FieldModel F] (r : Array F) (x : F) (k : Nat) :
    EqPoly.evalBits (r.push x) (2 * k) = (1 - x) * EqPoly.evalBits r k ∧
    EqPoly.evalBits (r.push x) (2 * k + 1) = x * EqPoly.evalBits r k := by
  have hSplit : ∀ idx : Nat,
      EqPoly.evalBits (r.push x) idx =
        (if idx.testBit 0 then x else 1 - x) *
        ∏ j : Fin r.size, (if idx.testBit (r.size - j.val) then r[j.val] else 1 - r[j.val]) := fun idx => by
    rw [EqPoly.evalBits_eq_prod]
    have hsz : (r.push x).size = r.size + 1 := Array.size_push x
    have hFin : (∏ j : Fin (r.push x).size,
        (if idx.testBit ((r.push x).size - 1 - j.val) then (r.push x)[j.val] else 1 - (r.push x)[j.val])) =
        ∏ j : Fin (r.size + 1),
          (if idx.testBit (r.size - j.val) then (r.push x)[j.val]'(by rw [hsz]; exact j.isLt)
           else 1 - (r.push x)[j.val]'(by rw [hsz]; exact j.isLt)) := by
      refine Finset.prod_bij (fun (j : Fin (r.push x).size) _ => (⟨j.val, by omega⟩ : Fin (r.size + 1)))
        (fun _ _ => Finset.mem_univ _)
        (fun a _ b _ h => Fin.ext (by simpa using congrArg Fin.val h))
        (fun b _ => ⟨⟨b.val, by omega⟩, Finset.mem_univ _, Fin.ext rfl⟩)
        (fun j _ => by simp only [hsz, Nat.add_sub_cancel])
    rw [hFin, Fin.prod_univ_castSucc, mul_comm]
    congr 1
    · simp only [Fin.val_last, Nat.sub_self, Array.getElem_push_eq]
    · refine Finset.prod_congr rfl fun j _ => ?_
      simp only [Fin.val_castSucc, Array.getElem_push_lt j.isLt]
  have hBitEven : ∀ m, (2 * k).testBit (m + 1) = k.testBit m := fun m => by
    rw [Nat.testBit_succ, show (2 * k) / 2 = k by omega]
  have hBitOdd : ∀ m, (2 * k + 1).testBit (m + 1) = k.testBit m := fun m => by
    rw [Nat.testBit_succ, show (2 * k + 1) / 2 = k by omega]
  constructor
  · rw [hSplit (2 * k), EqPoly.evalBits_eq_prod]
    have h0 : (2 * k).testBit 0 = false := by simp [Nat.testBit]
    simp only [h0, Bool.false_eq_true, ↓reduceIte]
    congr 1
    refine Finset.prod_congr rfl fun j _ => ?_
    have hj : r.size - j.val = (r.size - 1 - j.val) + 1 := by have := j.isLt; omega
    rw [hj, hBitEven]
  · rw [hSplit (2 * k + 1), EqPoly.evalBits_eq_prod]
    have h0 : (2 * k + 1).testBit 0 = true := by simp [Nat.testBit]
    simp only [h0, ↓reduceIte]
    congr 1
    refine Finset.prod_congr rfl fun j _ => ?_
    have hj : r.size - j.val = (r.size - 1 - j.val) + 1 := by have := j.isLt; omega
    rw [hj, hBitOdd]

/-- Multilinear evaluation at `r.push x` is affine-linear in `x` with coefficients given by the
even and odd half-arrays of `D`. -/
lemma mle_eval_push {F : Type} [FieldModel F] {n : Nat}
    (D : Array F) (hD : D.size = 2 ^ (n + 1)) (r : Array F) (hr : r.size = n) (x : F) :
    let D_even : Array F := Array.ofFn (n := 2 ^ n) fun i => D[2 * i.val]'(by rw [hD, Nat.pow_succ']; omega)
    let D_odd : Array F := Array.ofFn (n := 2 ^ n) fun i => D[2 * i.val + 1]'(by rw [hD, Nat.pow_succ']; omega)
    MLE.eval D (r.push x) = (1 - x) * MLE.eval D_even r + x * MLE.eval D_odd r := by
  intro D_even D_odd
  have hPushSz : (r.push x).size = n + 1 := by simp [hr]
  have hEvSz : D_even.size = 2 ^ n := Array.size_ofFn
  have hOdSz : D_odd.size = 2 ^ n := Array.size_ofFn
  rw [MLE.eval_eq_dot_evals D (r.push x) (by rw [hD, hPushSz]),
    MLE.eval_eq_dot_evals D_even r (by rw [hEvSz, hr]),
    MLE.eval_eq_dot_evals D_odd r (by rw [hOdSz, hr]),
    MLE.innerProd_eq_sum_range, MLE.innerProd_eq_sum_range, MLE.innerProd_eq_sum_range,
    hD, EqPoly.evals_size, hPushSz, min_self,
    hEvSz, EqPoly.evals_size, hr, min_self,
    hOdSz, min_self, Nat.pow_succ', sum_range_two_mul,
    Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k hk => ?_
  have hkLt : k < 2 ^ n := Finset.mem_range.mp hk
  have h2kLt : 2 * k < 2 ^ (r.push x).size := by rw [hPushSz, Nat.pow_succ']; omega
  have h2k1Lt : 2 * k + 1 < 2 ^ (r.push x).size := by rw [hPushSz, Nat.pow_succ']; omega
  have hkR : k < 2 ^ r.size := by rw [hr]; exact hkLt
  have hGetD0 : D.getD (2 * k) 0 = D_even.getD k 0 := by
    rw [ArrayLemmas.array_getD_eq_getElem D _ 0 (by rw [hD, Nat.pow_succ']; omega),
      ArrayLemmas.array_getD_eq_getElem D_even _ 0 (by rw [hEvSz]; exact hkLt)]
    simp [D_even]
  have hGetD1 : D.getD (2 * k + 1) 0 = D_odd.getD k 0 := by
    rw [ArrayLemmas.array_getD_eq_getElem D _ 0 (by rw [hD, Nat.pow_succ']; omega),
      ArrayLemmas.array_getD_eq_getElem D_odd _ 0 (by rw [hOdSz]; exact hkLt)]
    simp [D_odd]
  rw [ArrayLemmas.array_getD_eq_getElem (EqPoly.evals (r.push x)) _ 0 (by rw [EqPoly.evals_size]; exact h2kLt),
    ArrayLemmas.array_getD_eq_getElem (EqPoly.evals (r.push x)) _ 0 (by rw [EqPoly.evals_size]; exact h2k1Lt),
    ArrayLemmas.array_getD_eq_getElem (EqPoly.evals r) _ 0 (by rw [EqPoly.evals_size]; exact hkR),
    EqPoly.evals_getElem_eq_evalBits (r.push x) h2kLt,
    EqPoly.evals_getElem_eq_evalBits (r.push x) h2k1Lt,
    EqPoly.evals_getElem_eq_evalBits r hkR,
    (eqPoly_evalBits_push_even_odd r x k).1, (eqPoly_evalBits_push_even_odd r x k).2,
    hGetD0, hGetD1]
  ring

/-- Contiguous range of `len` expand query keys starting from `initCtr`. -/
def expandKeysRange (seed : Digest32) (initCtr : UInt64) (len : Nat) : List ByteArray :=
  (List.range len).map fun i =>
    encodeExpandQueryBytes transcriptExpandDomainTag seed (initCtr + i.toUInt64)

lemma expandKeysRange_length (seed : Digest32) (initCtr : UInt64) (len : Nat) :
    (expandKeysRange seed initCtr len).length = len := by
  simp [expandKeysRange]

lemma expandKeysRange_nodup (seed : Digest32) (initCtr : UInt64) (len : Nat)
    (hBound : initCtr.toNat + len ≤ UInt64.size) :
    (expandKeysRange seed initCtr len).Nodup := by
  have hU64 : UInt64.size = 2 ^ 64 := rfl
  dsimp only [expandKeysRange]
  refine List.Nodup.map_on ?_ List.nodup_range
  intro i hi j hj heq
  rw [List.mem_range] at hi hj
  have hse := congrArg expandSeedOf heq
  rw [expandSeedOf_encodeExpandQueryBytes, expandSeedOf_encodeExpandQueryBytes] at hse
  have hctr : initCtr + i.toUInt64 = initCtr + j.toUInt64 := (Prod.mk.inj (Option.some.inj hse)).2
  have h1 : (initCtr + i.toUInt64).toNat = initCtr.toNat + i := by
    rw [UInt64.toNat_add, UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
  have h2 : (initCtr + j.toUInt64).toNat = initCtr.toNat + j := by
    rw [UInt64.toNat_add, UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
  have h3 := congrArg UInt64.toNat hctr
  omega

lemma evalExpandStep_ctr_bounds {F : Type} (modLimbs : Limbs4) (ofCanonical : Limbs4 → F)
    (fallback : F) (nonZero : Bool) (cF : Sha256ROSpec.QueryCache) (seed : Digest32) :
    ∀ (m : Nat) (ctr : UInt64), ctr.toNat + m < UInt64.size →
      let stp := evalExpandStep modLimbs ofCanonical fallback nonZero cF seed ctr m
      ctr.toNat ≤ stp.2.1.toNat ∧ stp.2.1.toNat ≤ ctr.toNat + m
  | 0, ctr, _ => by dsimp only [evalExpandStep]; exact ⟨le_rfl, by omega⟩
  | m + 1, ctr, hlt => by
      have hU64 : UInt64.size = 2 ^ 64 := rfl
      dsimp only [evalExpandStep]
      have hinc : (ctr + 1).toNat = ctr.toNat + 1 := by
        rw [UInt64.toNat_add, UInt64.toNat_one, Nat.mod_eq_of_lt (by omega)]
      split_ifs
      · exact ⟨by dsimp; omega, by dsimp; omega⟩
      · have ih := evalExpandStep_ctr_bounds modLimbs ofCanonical fallback nonZero cF seed m (ctr + 1) (by omega)
        dsimp only at ih
        exact ⟨by omega, by omega⟩

lemma evalExpandStep_fst_eq_evalExpandDigest {F : Type} (modLimbs : Limbs4) (ofCanonical : Limbs4 → F)
    (fallback : F) (nonZero : Bool) (cF : Sha256ROSpec.QueryCache) (seed : Digest32) :
    ∀ (m : Nat) (ctr : UInt64),
      (evalExpandStep modLimbs ofCanonical fallback nonZero cF seed ctr m).1 =
        evalExpandDigest modLimbs ofCanonical fallback nonZero cF seed ctr m
  | 0, ctr => by simp [evalExpandStep, evalExpandDigest, firstAcceptedDigest]
  | m + 1, ctr => by
      dsimp only [evalExpandStep, evalExpandDigest]
      have hRange : List.range (m + 1) = 0 :: (List.range m).map (· + 1) := List.range_succ_eq_map
      rw [hRange, List.map_cons, show (0 : Nat).toUInt64 = 0 from rfl, UInt64.add_zero, firstAcceptedDigest]
      split_ifs with hacc
      · rfl
      · rw [List.map_map]
        have hfn : ((fun i : Nat => (cF (encodeExpandQueryBytes transcriptExpandDomainTag seed (ctr + i.toUInt64))).getD default) ∘
            (· + 1)) =
            (fun i : Nat => (cF (encodeExpandQueryBytes transcriptExpandDomainTag seed ((ctr + 1) + i.toUInt64))).getD default) := by
          funext i; dsimp only [Function.comp_apply]; rw [uint64_add_succ_toUInt64]
        rw [hfn]
        exact evalExpandStep_fst_eq_evalExpandDigest modLimbs ofCanonical fallback nonZero cF seed m (ctr + 1)

lemma evalExpandStep_congr {F : Type} (modLimbs : Limbs4) (ofCanonical : Limbs4 → F)
    (fallback : F) (nonZero : Bool) (c1 c2 : Sha256ROSpec.QueryCache) (seed : Digest32) :
    ∀ (m : Nat) (ctr : UInt64),
      (∀ i < m, c1 (encodeExpandQueryBytes transcriptExpandDomainTag seed (ctr + i.toUInt64)) =
        c2 (encodeExpandQueryBytes transcriptExpandDomainTag seed (ctr + i.toUInt64))) →
      evalExpandStep modLimbs ofCanonical fallback nonZero c1 seed ctr m =
        evalExpandStep modLimbs ofCanonical fallback nonZero c2 seed ctr m
  | 0, _, _ => rfl
  | m + 1, ctr, hag => by
      dsimp only [evalExpandStep]
      have h0 := hag 0 (by omega)
      rw [show (0 : Nat).toUInt64 = 0 from rfl, UInt64.add_zero] at h0
      rw [h0]
      split_ifs
      · rfl
      · refine evalExpandStep_congr modLimbs ofCanonical fallback nonZero c1 c2 seed m (ctr + 1) fun i hi => ?_
        have h1 := hag (i + 1) (by omega)
        have hadd : ctr + (i + 1).toUInt64 = (ctr + 1) + i.toUInt64 := uint64_add_succ_toUInt64 ctr i
        rwa [hadd] at h1

lemma evalExpandArray_ctr_bounds_and_congr {F : Type} (modLimbs : Limbs4) (ofCanonical : Limbs4 → F)
    (fallback : F) (seed : Digest32) :
    ∀ (n : Nat) (initCtr : UInt64) (c1 c2 : Sha256ROSpec.QueryCache),
      initCtr.toNat + n * transcriptSqueezeMaxAttempts < UInt64.size →
      (∀ i < n * transcriptSqueezeMaxAttempts,
        c1 (encodeExpandQueryBytes transcriptExpandDomainTag seed (initCtr + i.toUInt64)) =
        c2 (encodeExpandQueryBytes transcriptExpandDomainTag seed (initCtr + i.toUInt64))) →
      let a1 := evalExpandArray modLimbs ofCanonical fallback c1 seed initCtr n
      let a2 := evalExpandArray modLimbs ofCanonical fallback c2 seed initCtr n
      a1 = a2 ∧ initCtr.toNat ≤ a1.2.1.toNat ∧ a1.2.1.toNat ≤ initCtr.toNat + n * transcriptSqueezeMaxAttempts
  | 0, initCtr, _, _, _, _ => by dsimp only [evalExpandArray]; exact ⟨rfl, le_rfl, by simp⟩
  | n + 1, initCtr, c1, c2, hlt, hag => by
      have hU64 : UInt64.size = 2 ^ 64 := rfl
      have hMul : (n + 1) * transcriptSqueezeMaxAttempts = n * transcriptSqueezeMaxAttempts + transcriptSqueezeMaxAttempts :=
        Nat.succ_mul _ _
      dsimp only [evalExpandArray]
      have ih := evalExpandArray_ctr_bounds_and_congr modLimbs ofCanonical fallback seed n initCtr c1 c2
        (by omega) (fun i hi => hag i (by omega))
      dsimp only at ih
      rcases ih with ⟨hPrevEq, hPrevLo, hPrevHi⟩
      set a1 := evalExpandArray modLimbs ofCanonical fallback c1 seed initCtr n
      have hStepEq : evalExpandStep modLimbs ofCanonical fallback false c1 seed a1.2.1 transcriptSqueezeMaxAttempts =
          evalExpandStep modLimbs ofCanonical fallback false c2 seed a1.2.1 transcriptSqueezeMaxAttempts := by
        refine evalExpandStep_congr modLimbs ofCanonical fallback false c1 c2 seed transcriptSqueezeMaxAttempts a1.2.1 fun i hi => ?_
        have hIdx : (a1.2.1.toNat - initCtr.toNat) + i < (n + 1) * transcriptSqueezeMaxAttempts := by omega
        have hCtrEq : initCtr + ((a1.2.1.toNat - initCtr.toNat) + i).toUInt64 = a1.2.1 + i.toUInt64 := by
          have h1 : (initCtr + ((a1.2.1.toNat - initCtr.toNat) + i).toUInt64).toNat = a1.2.1.toNat + i := by
            rw [UInt64.toNat_add, UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
            omega
          have h2 : (a1.2.1 + i.toUInt64).toNat = a1.2.1.toNat + i := by
            rw [UInt64.toNat_add, UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
          exact UInt64.toNat_inj.mp (h1.trans h2.symm)
        have hEq1 := hag _ hIdx
        rwa [hCtrEq] at hEq1
      have hStpBnd := evalExpandStep_ctr_bounds modLimbs ofCanonical fallback false c1 seed
        transcriptSqueezeMaxAttempts a1.2.1 (by omega)
      dsimp only at hStpBnd
      refine ⟨by rw [← hPrevEq, hStepEq], le_trans hPrevLo hStpBnd.1, le_trans hStpBnd.2 (by omega)⟩

lemma simulateQ_romSampleFromBase_of_cached {F : Type}
    (modLimbs : Limbs4) (ofCanonical : Limbs4 → F) (fallback : F)
    (nonZero : Bool) (seed : Digest32) (c : Sha256ROSpec.QueryCache) :
    ∀ (m : Nat) (ctr : UInt64),
      (∀ i < m, ∃ d, c (encodeExpandQueryBytes transcriptExpandDomainTag seed (ctr + i.toUInt64)) = some d) →
      let stp := evalExpandStep modLimbs ofCanonical fallback nonZero c seed ctr m
      (simulateQ Sha256ROSpec.randomOracle
        (romSampleFromBase modLimbs ofCanonical fallback nonZero transcriptExpandDomainTag seed ctr m)).run c =
      pure ((stp.1, stp.2.1), c)
  | 0, ctr, _ => by dsimp only [romSampleFromBase, evalExpandStep]; simp
  | m + 1, ctr, hcached => by
      dsimp only [romSampleFromBase, evalExpandStep]
      obtain ⟨d, hd⟩ := hcached 0 (by omega)
      rw [show (0 : Nat).toUInt64 = 0 from rfl, UInt64.add_zero] at hd
      rw [simulateQ_bind, simulateQ_spec_query, StateT.run_bind, randomOracle.run_eq, hd]
      simp only [pure_bind, Option.getD_some]
      have hacc_eq : (Limbs4.lt (bytesTo255BitLimbs4 d.toByteArray) modLimbs &&
          (!nonZero || !limbs4IsZero (bytesTo255BitLimbs4 d.toByteArray))) =
          digestAccepted modLimbs nonZero d := rfl
      rw [hacc_eq]
      split_ifs with hacc
      · simp [digestToField]
      · refine simulateQ_romSampleFromBase_of_cached modLimbs ofCanonical fallback nonZero seed c m (ctr + 1) fun i hi => ?_
        obtain ⟨d', hd'⟩ := hcached (i + 1) (by omega)
        have hadd : ctr + (i + 1).toUInt64 = (ctr + 1) + i.toUInt64 := uint64_add_succ_toUInt64 ctr i
        exact ⟨d', by rwa [← hadd]⟩

lemma simulateQ_romSampleArrayFromBase_of_cached {F : Type}
    (modLimbs : Limbs4) (ofCanonical : Limbs4 → F) (fallback : F)
    (seed : Digest32) (c : Sha256ROSpec.QueryCache) :
    ∀ (n : Nat) (initCtr : UInt64),
      initCtr.toNat + n * transcriptSqueezeMaxAttempts < UInt64.size →
      (∀ i < n * transcriptSqueezeMaxAttempts,
        ∃ d, c (encodeExpandQueryBytes transcriptExpandDomainTag seed (initCtr + i.toUInt64)) = some d) →
      let arr := evalExpandArray modLimbs ofCanonical fallback c seed initCtr n
      (simulateQ Sha256ROSpec.randomOracle
        (romSampleArrayFromBase modLimbs ofCanonical fallback transcriptExpandDomainTag seed initCtr n)).run c =
      pure ((arr.1, arr.2.1), c)
  | 0, initCtr, _, _ => by dsimp only [romSampleArrayFromBase, evalExpandArray]; simp
  | n + 1, initCtr, hlt, hcached => by
      have hU64 : UInt64.size = 2 ^ 64 := rfl
      dsimp only [romSampleArrayFromBase, evalExpandArray]
      rw [simulateQ_bind, StateT.run_bind]
      have hih := simulateQ_romSampleArrayFromBase_of_cached modLimbs ofCanonical fallback seed c n initCtr
        (by rw [Nat.add_mul, Nat.one_mul] at hlt; omega)
        (fun i hi => hcached i (by rw [Nat.add_mul, Nat.one_mul]; omega))
      rw [hih, pure_bind, simulateQ_bind, StateT.run_bind]
      have hBnd := (evalExpandArray_ctr_bounds_and_congr modLimbs ofCanonical fallback seed n initCtr c c
        (by rw [Nat.add_mul, Nat.one_mul] at hlt; omega) (fun _ _ => rfl)).2
      set a1 := evalExpandArray modLimbs ofCanonical fallback c seed initCtr n
      have hStep := simulateQ_romSampleFromBase_of_cached modLimbs ofCanonical fallback false seed c
        transcriptSqueezeMaxAttempts a1.2.1 fun i hi => by
          have hIdx : (a1.2.1.toNat - initCtr.toNat) + i < (n + 1) * transcriptSqueezeMaxAttempts := by
            rw [Nat.add_mul, Nat.one_mul]; omega
          have hCtrEq : initCtr + ((a1.2.1.toNat - initCtr.toNat) + i).toUInt64 = a1.2.1 + i.toUInt64 := by
            have h1 : (initCtr + ((a1.2.1.toNat - initCtr.toNat) + i).toUInt64).toNat = a1.2.1.toNat + i := by
              rw [UInt64.toNat_add, UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
              omega
            have h2 : (a1.2.1 + i.toUInt64).toNat = a1.2.1.toNat + i := by
              rw [UInt64.toNat_add, UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
            exact UInt64.toNat_inj.mp (h1.trans h2.symm)
          obtain ⟨d, hd⟩ := hcached _ hIdx
          exact ⟨d, by rwa [← hCtrEq]⟩
      rw [hStep, pure_bind]
      simp

/-- Rejection-tail probability: probability that all `L` uniform digests are rejected is `≤ (1/2)^L`. -/
lemma prEvent_firstAcceptedDigest_none_le (modLimbs : Limbs4) (nMod : Nat)
    (hMod : modLimbs.toNat = nMod) (h254 : 2 ^ 254 < nMod) (hBound : nMod < 2 ^ 255)
    (nonZero : Bool) :
    ∀ L : Nat,
      Pr{let xs ← sampleList (Ans := Digest32) L}[firstAcceptedDigest modLimbs nonZero xs = none] ≤
        (1 / 2 : ℝ≥0∞) ^ L
  | 0 => by simp [sampleList, firstAcceptedDigest]
  | L + 1 => by
      let : MeasurableSpace Digest32 := ⊤
      let : MeasurableSpace (List Digest32) := ⊤
      dsimp only [sampleList]
      rw [prEvent_bind_eq_lintegral_of_discrete]
      have hPt : ∀ d : Digest32,
          Pr{let rest ← sampleList (Ans := Digest32) L >>= fun rest => pure (d :: rest)}[
            firstAcceptedDigest modLimbs nonZero rest = none] ≤
          Set.indicator {d | digestAccepted modLimbs nonZero d = false}
            (fun _ => (1 / 2 : ℝ≥0∞) ^ L) d := fun d => by
        have hmap : (sampleList (Ans := Digest32) L >>= fun rest => pure (d :: rest)) =
            ((d :: ·) <$> sampleList (Ans := Digest32) L) := by rw [map_eq_bind_pure_comp]; rfl
        rw [hmap, prEvent_map]
        cases hacc : digestAccepted modLimbs nonZero d with
        | true =>
            have h0 : Pr{let rest ← sampleList (Ans := Digest32) L}[
                firstAcceptedDigest modLimbs nonZero (d :: rest) = none] = 0 := by
              rw [prEvent_eq_evalDist_of_discrete]
              have hemp : {rest : List Digest32 | firstAcceptedDigest modLimbs nonZero (d :: rest) = none} = ∅ := by
                ext rest; simp [firstAcceptedDigest, hacc]
              rw [hemp, MeasureTheory.measure_empty]
            simp [h0]
        | false =>
            have hsame : Pr{let rest ← sampleList (Ans := Digest32) L}[
                firstAcceptedDigest modLimbs nonZero (d :: rest) = none] =
                Pr{let rest ← sampleList (Ans := Digest32) L}[firstAcceptedDigest modLimbs nonZero rest = none] :=
              le_antisymm
                (prEvent_mono _ _ _ fun rest h => by simpa [firstAcceptedDigest, hacc] using h)
                (prEvent_mono _ _ _ fun rest h => by simpa [firstAcceptedDigest, hacc] using h)
            rw [hsame]
            simpa [Set.indicator, hacc] using prEvent_firstAcceptedDigest_none_le modLimbs nMod hMod h254 hBound nonZero L
      refine (MeasureTheory.lintegral_mono hPt).trans ?_
      rw [MeasureTheory.lintegral_indicator_const MeasurableSet.of_discrete,
        ← prEvent_eq_evalDist_of_discrete, pow_succ]
      have hHalf := prEvent_digestAccepted_false_le_half modLimbs nMod hMod h254 hBound nonZero
      exact mul_le_mul' le_rfl hHalf

/-- Field-set hit probability for `firstAcceptedDigest` on `L` fresh uniform digests. -/
lemma prEvent_firstAcceptedDigest_mem_finset_le {F : Type} [FieldModel F] [Fintype F] [DecidableEq F]
    (modLimbs : Limbs4) (ofCanonical : Limbs4 → F) (fallback : F)
    (hMod : modLimbs.toNat = FieldModel.modulus F)
    (hof : ∀ l : Limbs4, l.toNat < FieldModel.modulus F → ofCanonical l = (l.toNat : F))
    (hBound : FieldModel.modulus F < 2 ^ 255) (h254 : 2 ^ 254 < FieldModel.modulus F)
    (nonZero : Bool) (T : Finset F) (r : Nat) (hCard : T.card ≤ r) (L : Nat) :
    let N := if nonZero then FieldModel.modulus F - 1 else FieldModel.modulus F
    Pr{let xs ← sampleList (Ans := Digest32) L}[
      (match firstAcceptedDigest modLimbs nonZero xs with
       | some d => digestToField ofCanonical d
       | none => fallback) ∈ T] ≤
      (r : ℝ≥0∞) / (N : ℝ≥0∞) + (1 / 2 : ℝ≥0∞) ^ L := by
  intro N
  have hPos : 1 < FieldModel.modulus F := by omega
  have hUnion : Pr{let xs ← sampleList (Ans := Digest32) L}[
        (match firstAcceptedDigest modLimbs nonZero xs with
         | some d => digestToField ofCanonical d
         | none => fallback) ∈ T] ≤
      Pr{let xs ← sampleList (Ans := Digest32) L}[
        ∃ d, firstAcceptedDigest modLimbs nonZero xs = some d ∧ digestToField ofCanonical d ∈ T] +
      Pr{let xs ← sampleList (Ans := Digest32) L}[
        firstAcceptedDigest modLimbs nonZero xs = none] := by
    refine le_trans (prEvent_mono _ _ _ fun xs hxs => ?_) (prEvent_or_le _ _ _)
    cases hf : firstAcceptedDigest modLimbs nonZero xs with
    | none => exact Or.inr rfl
    | some d => rw [hf] at hxs; exact Or.inl ⟨d, rfl, hxs⟩
  refine hUnion.trans (add_le_add ?_ (prEvent_firstAcceptedDigest_none_le modLimbs (FieldModel.modulus F) hMod h254 hBound nonZero L))
  rw [prEvent_firstAcceptedDigest_pred_eq modLimbs (FieldModel.modulus F) hMod hBound hPos nonZero
    (fun d => digestToField ofCanonical d ∈ T) L]
  have h1 : Pr{let xs ← sampleList (Ans := Digest32) L}[(firstAcceptedDigest modLimbs nonZero xs).isSome] ≤ 1 :=
    prEvent_le_one _
  have h2 : Pr{let d ← sampleAcceptedDigestProb nonZero N}[digestToField ofCanonical d ∈ T] ≤
      (r : ℝ≥0∞) / (N : ℝ≥0∞) := by
    refine prEvent_sampleAcceptedDigestProb_fieldPred_le ofCanonical hof hBound hPos nonZero (· ∈ T) r ?_
    have hSub : (Finset.univ.filter fun x : F => (nonZero = true → x ≠ 0) ∧ x ∈ T) ⊆ T := fun x hx =>
      (Finset.mem_filter.mp hx).2.2
    convert (Finset.card_le_card hSub).trans hCard
  calc _ ≤ 1 * ((r : ℝ≥0∞) / (N : ℝ≥0∞)) := mul_le_mul' h1 h2
    _ = (r : ℝ≥0∞) / (N : ℝ≥0∞) := one_mul _

/-- Arithmetic absorption: `r / nMod + (1/2)^L ≤ r / (nMod - 1)` whenever `1 ≤ r`, `513 ≤ L`,
`2^254 < nMod < 2^255`. -/
lemma div_mod_add_half_pow_le_div_sub_one {nMod r L : Nat}
    (hr : 1 ≤ r) (hL : 513 ≤ L) (h254 : 2 ^ 254 < nMod) (hBound : nMod < 2 ^ 255) :
    (r : ℝ≥0∞) / (nMod : ℝ≥0∞) + (1 / 2 : ℝ≥0∞) ^ L ≤
      (r : ℝ≥0∞) / ((nMod - 1 : Nat) : ℝ≥0∞) := by
  have hMpos : 0 < nMod := by omega
  have hM1pos : 0 < nMod - 1 := by omega
  have hMne0 : (nMod : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr hMpos.ne'
  have hM1ne0 : ((nMod - 1 : Nat) : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr hM1pos.ne'
  have hMtop : (nMod : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top _
  have hM1top : ((nMod - 1 : Nat) : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top _
  have h513ne0 : ((2 ^ 513 : Nat) : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr (by positivity)
  have h513top : ((2 ^ 513 : Nat) : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top _
  have hProdNe0 : ((nMod * (nMod - 1) : Nat) : ℝ≥0∞) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.mul_pos hMpos hM1pos).ne'
  have hProdTop : ((nMod * (nMod - 1) : Nat) : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top _
  have hHalf : (1 / 2 : ℝ≥0∞) ^ L ≤ (1 : ℝ≥0∞) / ((2 ^ 513 : Nat) : ℝ≥0∞) := by
    rw [one_div, one_div, ← ENNReal.inv_pow, Nat.cast_pow, Nat.cast_ofNat]
    exact ENNReal.inv_le_inv.mpr (pow_le_pow_right₀ (by norm_num) hL)
  have hProd : (nMod : Nat) * (nMod - 1) ≤ r * 2 ^ 513 := by
    have h1 : nMod * (nMod - 1) ≤ 2 ^ 255 * 2 ^ 255 := Nat.mul_le_mul (by omega) (by omega)
    have hPowMul : ∀ a b c : Nat, a + b ≤ c → 2 ^ a * 2 ^ b ≤ 2 ^ c := fun a b c h => by
      rw [← Nat.pow_add]; exact Nat.pow_le_pow_right (by omega) h
    have h2 : 2 ^ 255 * 2 ^ 255 ≤ 2 ^ 513 := hPowMul 255 255 513 (by omega)
    have h3 : 2 ^ 513 ≤ r * 2 ^ 513 := Nat.le_mul_of_pos_left _ (by omega)
    exact h1.trans (h2.trans h3)
  have hTail : (1 : ℝ≥0∞) / ((2 ^ 513 : Nat) : ℝ≥0∞) ≤
      (r : ℝ≥0∞) / (((nMod * (nMod - 1) : Nat) : ℝ≥0∞)) := by
    rw [ENNReal.div_le_iff_le_mul (Or.inl h513ne0) (Or.inl h513top),
      mul_comm ((r : ℝ≥0∞) / _), ← mul_div_assoc,
      ENNReal.le_div_iff_mul_le (Or.inl hProdNe0) (Or.inl hProdTop), one_mul,
      mul_comm ((2 ^ 513 : Nat) : ℝ≥0∞)]
    have hCast : ((r * 2 ^ 513 : Nat) : ℝ≥0∞) = (r : ℝ≥0∞) * ((2 ^ 513 : Nat) : ℝ≥0∞) := Nat.cast_mul r (2 ^ 513)
    rw [← hCast]; exact_mod_cast hProd
  have hDiff : (r : ℝ≥0∞) / (nMod : ℝ≥0∞) + (r : ℝ≥0∞) / (((nMod * (nMod - 1) : Nat) : ℝ≥0∞)) =
      (r : ℝ≥0∞) / ((nMod - 1 : Nat) : ℝ≥0∞) := by
    have hDen : (((nMod * (nMod - 1) : Nat) : ℝ≥0∞)) = (nMod : ℝ≥0∞) * ((nMod - 1 : Nat) : ℝ≥0∞) := by
      push_cast; rfl
    rw [hDen]
    have h1 : (r : ℝ≥0∞) / (nMod : ℝ≥0∞) =
        ((r : ℝ≥0∞) * ((nMod - 1 : Nat) : ℝ≥0∞)) / ((nMod : ℝ≥0∞) * ((nMod - 1 : Nat) : ℝ≥0∞)) := by
      rw [ENNReal.mul_div_mul_right _ _ hM1ne0 hM1top]
    have h2 : (r : ℝ≥0∞) / ((nMod - 1 : Nat) : ℝ≥0∞) =
        ((r : ℝ≥0∞) * (nMod : ℝ≥0∞)) / ((nMod : ℝ≥0∞) * ((nMod - 1 : Nat) : ℝ≥0∞)) := by
      rw [mul_comm (r : ℝ≥0∞), ENNReal.mul_div_mul_left _ _ hMne0 hMtop]
    rw [h1, h2, ← ENNReal.add_div]
    congr 1
    have hAdd : ((nMod - 1 : Nat) : ℝ≥0∞) + 1 = (nMod : ℝ≥0∞) := by exact_mod_cast (by omega : nMod - 1 + 1 = nMod)
    rw [← hAdd]; ring
  calc (r : ℝ≥0∞) / (nMod : ℝ≥0∞) + (1 / 2 : ℝ≥0∞) ^ L
      ≤ (r : ℝ≥0∞) / (nMod : ℝ≥0∞) + (r : ℝ≥0∞) / (((nMod * (nMod - 1) : Nat) : ℝ≥0∞)) :=
        add_le_add le_rfl (hHalf.trans hTail)
    _ = (r : ℝ≥0∞) / ((nMod - 1 : Nat) : ℝ≥0∞) := hDiff

/-- Support invariant for `romSampleFromBase`: advances `ctr` by at most `m` and preserves freshness
for all counters `≥ nextCtr`. -/
lemma romSampleFromBase_support_fresh {F : Type}
    (modLimbs : Limbs4) (ofCanonical : Limbs4 → F) (fallback : F)
    (nonZero : Bool) (seed : Digest32) :
    ∀ (m : Nat) (ctr : UInt64) (c0 : Sha256ROSpec.QueryCache),
      ctr.toNat + m < UInt64.size →
      (∀ ctr' : UInt64, ctr.toNat ≤ ctr'.toNat →
        c0 (encodeExpandQueryBytes transcriptExpandDomainTag seed ctr') = none) →
      ∀ p ∈ support ((simulateQ Sha256ROSpec.randomOracle
        (romSampleFromBase modLimbs ofCanonical fallback nonZero transcriptExpandDomainTag seed ctr m)).run c0),
        ctr.toNat ≤ p.1.2.toNat ∧ p.1.2.toNat ≤ ctr.toNat + m ∧
        ∀ ctr' : UInt64, p.1.2.toNat ≤ ctr'.toNat →
          p.2 (encodeExpandQueryBytes transcriptExpandDomainTag seed ctr') = none
  | 0, ctr, c0, _, hFresh, p, hp => by
      simp only [romSampleFromBase, simulateQ_pure, StateT.run_pure, mem_support_pure_iff] at hp
      subst hp
      exact ⟨le_rfl, by simp, hFresh⟩
  | m + 1, ctr, c0, hlt, hFresh, p, hp => by
      have hU64 : UInt64.size = 2 ^ 64 := rfl
      dsimp only [romSampleFromBase] at hp
      rw [simulateQ_bind, simulateQ_spec_query, StateT.run_bind, randomOracle.run_eq, hFresh ctr le_rfl] at hp
      simp only [bind_assoc, pure_bind, mem_support_bind_iff] at hp
      rcases hp with ⟨d, _, hp'⟩
      have hinc : (ctr + 1).toNat = ctr.toNat + 1 := by
        rw [UInt64.toNat_add, UInt64.toNat_one, Nat.mod_eq_of_lt (by omega)]
      have hFresh1 : ∀ ctr' : UInt64, (ctr + 1).toNat ≤ ctr'.toNat →
          (c0.cacheQuery (encodeExpandQueryBytes transcriptExpandDomainTag seed ctr) d)
            (encodeExpandQueryBytes transcriptExpandDomainTag seed ctr') = none := fun ctr' hge => by
        have hne : encodeExpandQueryBytes transcriptExpandDomainTag seed ctr' ≠
            encodeExpandQueryBytes transcriptExpandDomainTag seed ctr := fun heq => by
          have hse := congrArg expandSeedOf heq
          rw [expandSeedOf_encodeExpandQueryBytes, expandSeedOf_encodeExpandQueryBytes] at hse
          have hc := congrArg UInt64.toNat (Prod.mk.inj (Option.some.inj hse)).2
          omega
        rw [QueryCache.cacheQuery_of_ne _ _ hne]
        exact hFresh ctr' (by omega)
      split_ifs at hp' with hacc
      · simp only [simulateQ_pure, StateT.run_pure, mem_support_pure_iff] at hp'
        subst hp'
        exact ⟨by dsimp; omega, by dsimp; omega, hFresh1⟩
      · obtain ⟨hLo, hHi, hF⟩ := romSampleFromBase_support_fresh modLimbs ofCanonical fallback nonZero seed
          m (ctr + 1) _ (by omega) hFresh1 p hp'
        exact ⟨by omega, by omega, hF⟩

/-- Support invariant for `romSampleArrayFromBase`: advances `initCtr` by at most `n * 1024`,
preserves freshness for all counters `≥ nextCtr`, and returns an array of size `n`. -/
lemma romSampleArrayFromBase_support_fresh {F : Type}
    (modLimbs : Limbs4) (ofCanonical : Limbs4 → F) (fallback : F)
    (seed : Digest32) :
    ∀ (n : Nat) (initCtr : UInt64) (c0 : Sha256ROSpec.QueryCache),
      initCtr.toNat + n * transcriptSqueezeMaxAttempts < UInt64.size →
      (∀ ctr' : UInt64, initCtr.toNat ≤ ctr'.toNat →
        c0 (encodeExpandQueryBytes transcriptExpandDomainTag seed ctr') = none) →
      ∀ p ∈ support ((simulateQ Sha256ROSpec.randomOracle
        (romSampleArrayFromBase modLimbs ofCanonical fallback transcriptExpandDomainTag seed initCtr n)).run c0),
        p.1.1.size = n ∧ initCtr.toNat ≤ p.1.2.toNat ∧
        p.1.2.toNat ≤ initCtr.toNat + n * transcriptSqueezeMaxAttempts ∧
        ∀ ctr' : UInt64, p.1.2.toNat ≤ ctr'.toNat →
          p.2 (encodeExpandQueryBytes transcriptExpandDomainTag seed ctr') = none
  | 0, initCtr, c0, _, hFresh, p, hp => by
      simp only [romSampleArrayFromBase, simulateQ_pure, StateT.run_pure, mem_support_pure_iff] at hp
      subst hp
      exact ⟨rfl, le_rfl, by simp, hFresh⟩
  | n + 1, initCtr, c0, hlt, hFresh, p, hp => by
      have hMul : (n + 1) * transcriptSqueezeMaxAttempts = n * transcriptSqueezeMaxAttempts + transcriptSqueezeMaxAttempts :=
        Nat.succ_mul _ _
      dsimp only [romSampleArrayFromBase] at hp
      rw [simulateQ_bind, StateT.run_bind, mem_support_bind_iff] at hp
      rcases hp with ⟨⟨⟨xs, ctr1⟩, c1⟩, hSup1, hp2⟩
      obtain ⟨hSz1, hLo1, hHi1, hF1⟩ := romSampleArrayFromBase_support_fresh modLimbs ofCanonical fallback seed
        n initCtr c0 (by omega) hFresh _ hSup1
      dsimp only at hSz1 hLo1 hHi1 hF1
      rw [simulateQ_bind, StateT.run_bind, mem_support_bind_iff] at hp2
      rcases hp2 with ⟨⟨⟨x, ctr2⟩, c2⟩, hSup2, hp3⟩
      simp only [simulateQ_pure, StateT.run_pure, mem_support_pure_iff] at hp3
      subst hp3
      obtain ⟨hLo2, hHi2, hF2⟩ := romSampleFromBase_support_fresh modLimbs ofCanonical fallback false seed
        transcriptSqueezeMaxAttempts ctr1 c1 (by omega) hF1 _ hSup2
      dsimp only at hLo2 hHi2 hF2
      exact ⟨by simp [hSz1], by dsimp; omega, by dsimp; omega, hF2⟩

/-- Single fresh `romSampleFromBase` call hits a field finset `T` (`|T| ≤ r`) with probability
`≤ r / nMod + (1/2)^m`. -/
lemma prEvent_romSampleFromBase_mem_le {F : Type} [FieldModel F] [Fintype F] [DecidableEq F]
    (modLimbs : Limbs4) (ofCanonical : Limbs4 → F) (fallback : F)
    (hMod : modLimbs.toNat = FieldModel.modulus F)
    (hof : ∀ l : Limbs4, l.toNat < FieldModel.modulus F → ofCanonical l = (l.toNat : F))
    (hBound : FieldModel.modulus F < 2 ^ 255) (h254 : 2 ^ 254 < FieldModel.modulus F)
    (nonZero : Bool) (seed : Digest32) (ctr : UInt64) (m : Nat)
    (hCtr : ctr.toNat + m ≤ UInt64.size)
    (c0 : Sha256ROSpec.QueryCache)
    (hFresh : ∀ i < m, c0 (encodeExpandQueryBytes transcriptExpandDomainTag seed (ctr + i.toUInt64)) = none)
    (T : Finset F) (r : Nat) (hCard : T.card ≤ r) :
    let N := if nonZero then FieldModel.modulus F - 1 else FieldModel.modulus F
    Pr{let p ← (simulateQ Sha256ROSpec.randomOracle
      (romSampleFromBase modLimbs ofCanonical fallback nonZero transcriptExpandDomainTag seed ctr m)).run c0}[
      p.1.1 ∈ T] ≤
      (r : ℝ≥0∞) / (N : ℝ≥0∞) + (1 / 2 : ℝ≥0∞) ^ m := by
  intro N
  let keys := expandKeysRange seed ctr m
  have hnd : keys.Nodup := expandKeysRange_nodup seed ctr m hCtr
  have hnone : ∀ q ∈ keys, c0 q = none := by
    intro q hq
    simp only [keys, expandKeysRange, List.mem_map, List.mem_range] at hq
    rcases hq with ⟨i, hi, rfl⟩
    exact hFresh i hi
  have hDist := presampleCache_evalDistEq
    (romSampleFromBase modLimbs ofCanonical fallback nonZero transcriptExpandDomainTag seed ctr m)
    keys c0 hnd hnone
  have hRhs : Pr{let p ← ((simulateQ Sha256ROSpec.randomOracle
        (romSampleFromBase modLimbs ofCanonical fallback nonZero transcriptExpandDomainTag seed ctr m)).run c0 >>=
      fun p => fillMissingCache keys p.2 >>= fun cFull => pure (p.1, cFull))}[p.1.1 ∈ T] =
      Pr{let p ← (simulateQ Sha256ROSpec.randomOracle
        (romSampleFromBase modLimbs ofCanonical fallback nonZero transcriptExpandDomainTag seed ctr m)).run c0}[p.1.1 ∈ T] := by
    let : MeasurableSpace ((F × UInt64) × Sha256ROSpec.QueryCache) := ⊤
    let : MeasurableSpace Sha256ROSpec.QueryCache := ⊤
    rw [prEvent_bind_eq_lintegral_of_discrete, prEvent_eq_evalDist_of_discrete,
      ← MeasureTheory.lintegral_indicator_one MeasurableSet.of_discrete]
    refine MeasureTheory.lintegral_congr fun p => ?_
    rw [prEvent_bind_eq_lintegral_of_discrete]
    have hIn : ∀ cFull : Sha256ROSpec.QueryCache,
        Pr{let y ← (pure (p.1, cFull) : ProbComp ((F × UInt64) × Sha256ROSpec.QueryCache))}[y.1.1 ∈ T] =
          if p.1.1 ∈ T then 1 else 0 := fun cFull => by rw [prEvent_pure]
    simp_rw [hIn]
    rw [MeasureTheory.lintegral_const, MeasureTheory.measure_univ, mul_one]
    by_cases hp : p.1.1 ∈ T <;> simp [Set.indicator, hp]
  rw [← hRhs, ← hDist.prEvent_eq (fun p => p.1.1 ∈ T), presampleCache_eq_sampleList, bind_assoc]
  rw [expandKeysRange_length]
  have hEqSample : Pr{let p ← (sampleList (Ans := Digest32) m >>= fun vals =>
        (simulateQ Sha256ROSpec.randomOracle
          (romSampleFromBase modLimbs ofCanonical fallback nonZero transcriptExpandDomainTag seed ctr m)).run
          (applyKeyVals keys vals c0))}[p.1.1 ∈ T] =
      Pr{let vals ← sampleList (Ans := Digest32) m}[
        (match firstAcceptedDigest modLimbs nonZero vals with
         | some d => digestToField ofCanonical d
         | none => fallback) ∈ T] := by
    let : MeasurableSpace (List Digest32) := ⊤
    rw [prEvent_bind_eq_lintegral_of_discrete, prEvent_eq_evalDist_of_discrete,
      ← MeasureTheory.lintegral_indicator_one MeasurableSet.of_discrete]
    refine MeasureTheory.lintegral_congr_ae
      (evalDist.ae_of_forall_mem_support _ _ MeasurableSet.of_discrete fun vals hvals => ?_)
    have hLenV : vals.length = m := length_of_mem_support_sampleList m vals hvals
    have hLenK : keys.length = m := expandKeysRange_length seed ctr m
    have hLook : ∀ i (hi : i < m),
        (applyKeyVals keys vals c0) (encodeExpandQueryBytes transcriptExpandDomainTag seed (ctr + i.toUInt64)) =
          some (vals[i]'(by omega)) := fun i hi => by
      have hKeyAt : keys[i]'(by omega) = encodeExpandQueryBytes transcriptExpandDomainTag seed (ctr + i.toUInt64) := by
        simp [keys, expandKeysRange]
      rw [← hKeyAt]
      exact applyKeyVals_lookup_of_mem_nodup keys vals c0 hnd (by omega) (by omega)
    have hSim := simulateQ_romSampleFromBase_of_cached modLimbs ofCanonical fallback nonZero seed
      (applyKeyVals keys vals c0) m ctr fun i hi => ⟨vals[i]'(by omega), hLook i hi⟩
    dsimp only
    rw [hSim, prEvent_pure, evalExpandStep_fst_eq_evalExpandDigest]
    have hMapEq : ((List.range m).map fun i =>
        ((applyKeyVals keys vals c0) (encodeExpandQueryBytes transcriptExpandDomainTag seed (ctr + i.toUInt64))).getD default) = vals := by
      refine List.ext_getElem (by simp [hLenV]) fun i hi1 hi2 => ?_
      have hiM : i < m := by simpa using hi1
      have h1 := hLook i hiM
      simp only [List.getElem_map]
      have hri : (List.range m)[i]'(by simp [hiM]) = i := by simp
      rw [hri]
      exact congrArg (fun o => Option.getD o default) h1
    have hEvalEq : evalExpandDigest modLimbs ofCanonical fallback nonZero (applyKeyVals keys vals c0) seed ctr m =
        match firstAcceptedDigest modLimbs nonZero vals with
        | some d => digestToField ofCanonical d
        | none => fallback := by
      dsimp only [evalExpandDigest]
      rw [hMapEq]
    rw [hEvalEq]
    by_cases hmem : (match firstAcceptedDigest modLimbs nonZero vals with
        | some d => digestToField ofCanonical d
        | none => fallback) ∈ T <;> simp [Set.indicator, hmem]
  simp only [pure_bind] at hEqSample ⊢
  rw [hEqSample]
  exact prEvent_firstAcceptedDigest_mem_finset_le modLimbs ofCanonical fallback hMod hof hBound h254 nonZero T r hCard m

/-- Multilinear Schwartz-Zippel directly over `romSampleArrayFromBase` on a fresh counter tail:
for any non-zero `D` of size `2^n`, `Pr[MLE.eval D xs = 0] ≤ n / (nMod - 1)`. -/
lemma prEvent_romSampleArrayFromBase_mle_zero_le {F : Type} [FieldModel F] [Fintype F] [DecidableEq F]
    (modLimbs : Limbs4) (ofCanonical : Limbs4 → F) (fallback : F)
    (hMod : modLimbs.toNat = FieldModel.modulus F)
    (hof : ∀ l : Limbs4, l.toNat < FieldModel.modulus F → ofCanonical l = (l.toNat : F))
    (hBound : FieldModel.modulus F < 2 ^ 255) (h254 : 2 ^ 254 < FieldModel.modulus F)
    (seed : Digest32) :
    ∀ (n : Nat) (D : Array F),
      D.size = 2 ^ n → (∃ i : Fin D.size, D[i] ≠ 0) →
      ∀ (initCtr : UInt64) (c0 : Sha256ROSpec.QueryCache),
        initCtr.toNat + n * transcriptSqueezeMaxAttempts < UInt64.size →
        (∀ ctr' : UInt64, initCtr.toNat ≤ ctr'.toNat →
          c0 (encodeExpandQueryBytes transcriptExpandDomainTag seed ctr') = none) →
        Pr{let p ← (simulateQ Sha256ROSpec.randomOracle
          (romSampleArrayFromBase modLimbs ofCanonical fallback transcriptExpandDomainTag seed initCtr n)).run c0}[
          MLE.eval D p.1.1 = 0] ≤
        (n : ℝ≥0∞) / ((FieldModel.modulus F - 1 : Nat) : ℝ≥0∞)
  | 0, D, hD, ⟨⟨i, hi⟩, hne⟩, initCtr, c0, _, _ => by
      have hi0 : i = 0 := by omega
      subst hi0
      simp only [romSampleArrayFromBase, simulateQ_pure, StateT.run_pure, prEvent_pure]
      have hev : MLE.eval D #[] = D[0]'hi := by
        rw [MLE.eval_eq_dot_evals D #[] (by rw [hD]; simp), MLE.innerProd_eq_sum_range]
        simp only [hD, EqPoly.evals_size, Array.size_empty, pow_zero, min_self,
          Finset.range_one, Finset.sum_singleton, ArrayLemmas.array_getD_eq_getElem D 0 0 hi]
        have hEq0 : (EqPoly.evals (#[] : Array F)).getD 0 0 = 1 := by
          rw [ArrayLemmas.array_getD_eq_getElem _ 0 0 (by rw [EqPoly.evals_size]; simp),
            EqPoly.evals_getElem_eq_evalBits #[] (by simp), EqPoly.evalBits_eq_prod]
          simp
        rw [hEq0, mul_one]
      have hne' : D[0]'hi ≠ 0 := hne
      rw [hev, ite_eq_right hne']; exact bot_le
  | n + 1, D, hD, ⟨⟨i, hi⟩, hne⟩, initCtr, c0, hlt, hFresh => by
      have hU64 : UInt64.size = 2 ^ 64 := rfl
      let : MeasurableSpace ((Array F × UInt64) × Sha256ROSpec.QueryCache) := ⊤
      let : MeasurableSpace ((F × UInt64) × Sha256ROSpec.QueryCache) := ⊤
      let D_even : Array F := Array.ofFn (n := 2 ^ n) fun k => D[2 * k.val]'(by rw [hD, Nat.pow_succ']; omega)
      let D_odd : Array F := Array.ofFn (n := 2 ^ n) fun k => D[2 * k.val + 1]'(by rw [hD, Nat.pow_succ']; omega)
      have hEvSz : D_even.size = 2 ^ n := Array.size_ofFn
      have hOdSz : D_odd.size = 2 ^ n := Array.size_ofFn
      have hNzDisj : (∃ k : Fin D_even.size, D_even[k] ≠ 0) ∨ (∃ k : Fin D_odd.size, D_odd[k] ≠ 0) := by
        have hhalf : i / 2 < 2 ^ n := by rw [hD, Nat.pow_succ'] at hi; omega
        have hne' : D[i]'hi ≠ 0 := hne
        by_cases hpar : i % 2 = 0
        · left; refine ⟨⟨i / 2, by omega⟩, ?_⟩
          change D_even[i / 2]'(by omega) ≠ 0
          simp only [D_even, Array.getElem_ofFn]
          have : 2 * (i / 2) = i := by omega
          simpa only [this] using hne'
        · right; refine ⟨⟨i / 2, by omega⟩, ?_⟩
          change D_odd[i / 2]'(by omega) ≠ 0
          simp only [D_odd, Array.getElem_ofFn]
          have : 2 * (i / 2) + 1 = i := by omega
          simpa only [this] using hne'
      have hPick : ∃ (D_nz : Array F), (D_nz = D_even ∨ D_nz = D_odd) ∧
          D_nz.size = 2 ^ n ∧ ∃ k : Fin D_nz.size, D_nz[k] ≠ 0 := by
        rcases hNzDisj with h1 | h2
        · exact ⟨D_even, Or.inl rfl, hEvSz, h1⟩
        · exact ⟨D_odd, Or.inr rfl, hOdSz, h2⟩
      rcases hPick with ⟨D_nz, hNzEq, hNzSz, hNzEx⟩
      dsimp only [romSampleArrayFromBase]
      rw [simulateQ_bind, StateT.run_bind, prEvent_bind_eq_lintegral_of_discrete]
      have hStepPt : ∀ p1 ∈ support ((simulateQ Sha256ROSpec.randomOracle
            (romSampleArrayFromBase modLimbs ofCanonical fallback transcriptExpandDomainTag seed initCtr n)).run c0),
          Pr{let p2 ← (simulateQ Sha256ROSpec.randomOracle
                (romSampleFromBase modLimbs ofCanonical fallback false transcriptExpandDomainTag seed p1.1.2 transcriptSqueezeMaxAttempts >>=
                  fun q => pure (p1.1.1.push q.1, q.2))).run p1.2}[MLE.eval D p2.1.1 = 0] ≤
            Set.indicator {p1 : (Array F × UInt64) × Sha256ROSpec.QueryCache | MLE.eval D_nz p1.1.1 = 0} 1 p1 +
            (1 : ℝ≥0∞) / ((FieldModel.modulus F - 1 : Nat) : ℝ≥0∞) := by
        intro p1 hp1
        obtain ⟨hSz1, hLo1, hHi1, hF1⟩ := romSampleArrayFromBase_support_fresh modLimbs ofCanonical fallback seed
          n initCtr c0 (by rw [Nat.add_mul, Nat.one_mul] at hlt; omega) hFresh p1 hp1
        by_cases hZero : MLE.eval D_nz p1.1.1 = 0
        · simp only [Set.mem_ofPred_eq, hZero, Set.indicator_of_mem, Pi.one_apply]
          exact (prEvent_le_one _).trans le_self_add
        · simp only [Set.mem_ofPred_eq, hZero, not_false_eq_true, Set.indicator_of_notMem, zero_add]
          set a := MLE.eval D_even p1.1.1
          set b := MLE.eval D_odd p1.1.1
          have habNe : a ≠ 0 ∨ b ≠ 0 := by
            rcases hNzEq with rfl | rfl
            · exact Or.inl hZero
            · exact Or.inr hZero
          let T : Finset F := if b - a = 0 then ∅ else {-(a * (b - a)⁻¹)}
          have hTcard : T.card ≤ 1 := by dsimp only [T]; split_ifs <;> simp
          have hEvImp : ∀ x : F, MLE.eval D (p1.1.1.push x) = 0 → x ∈ T := fun x hx => by
            have hlin := mle_eval_push D hD p1.1.1 hSz1 x
            dsimp only at hlin
            rw [hlin] at hx
            dsimp only [T]
            split_ifs with hba
            · have heq : b = a := sub_eq_zero.mp hba
              have hax : (1 - x) * a + x * b = a := by rw [heq]; ring
              rw [hax] at hx
              rcases habNe with ha | hb
              · exact absurd hx ha
              · exact absurd (heq.trans hx) hb
            · rw [Finset.mem_singleton]
              have hlin' : x * (b - a) = -a := by linear_combination hx
              calc x = (x * (b - a)) * (b - a)⁻¹ := by rw [mul_assoc, mul_inv_cancel₀ hba, mul_one]
                _ = -(a * (b - a)⁻¹) := by rw [hlin']; ring
          rw [simulateQ_bind, StateT.run_bind]
          have hMapEq : Pr{let p2 ← ((simulateQ Sha256ROSpec.randomOracle
                (romSampleFromBase modLimbs ofCanonical fallback false transcriptExpandDomainTag seed p1.1.2 transcriptSqueezeMaxAttempts)).run p1.2 >>=
              fun q => (simulateQ Sha256ROSpec.randomOracle (pure (p1.1.1.push q.1.1, q.1.2))).run q.2)}[MLE.eval D p2.1.1 = 0] =
              Pr{let q ← (simulateQ Sha256ROSpec.randomOracle
                (romSampleFromBase modLimbs ofCanonical fallback false transcriptExpandDomainTag seed p1.1.2 transcriptSqueezeMaxAttempts)).run p1.2}[
                MLE.eval D (p1.1.1.push q.1.1) = 0] := by
            rw [prEvent_bind_eq_lintegral_of_discrete, prEvent_eq_evalDist_of_discrete,
              ← MeasureTheory.lintegral_indicator_one MeasurableSet.of_discrete]
            refine MeasureTheory.lintegral_congr fun q => ?_
            simp only [simulateQ_pure, StateT.run_pure, prEvent_pure]
            by_cases hq : MLE.eval D (p1.1.1.push q.1.1) = 0 <;> simp [Set.indicator, hq]
          rw [hMapEq]
          have hMono : Pr{let q ← (simulateQ Sha256ROSpec.randomOracle
                (romSampleFromBase modLimbs ofCanonical fallback false transcriptExpandDomainTag seed p1.1.2 transcriptSqueezeMaxAttempts)).run p1.2}[
                MLE.eval D (p1.1.1.push q.1.1) = 0] ≤
              Pr{let q ← (simulateQ Sha256ROSpec.randomOracle
                (romSampleFromBase modLimbs ofCanonical fallback false transcriptExpandDomainTag seed p1.1.2 transcriptSqueezeMaxAttempts)).run p1.2}[
                q.1.1 ∈ T] := prEvent_mono _ _ _ fun q hq => hEvImp q.1.1 hq
          have hFreshM : ∀ i < transcriptSqueezeMaxAttempts,
              p1.2 (encodeExpandQueryBytes transcriptExpandDomainTag seed (p1.1.2 + i.toUInt64)) = none := fun i hi => by
            refine hF1 (p1.1.2 + i.toUInt64) ?_
            rw [UInt64.toNat_add, UInt64.toNat_ofNat',
              Nat.mod_eq_of_lt (by rw [Nat.add_mul, Nat.one_mul] at hlt; omega),
              Nat.mod_eq_of_lt (by rw [Nat.add_mul, Nat.one_mul] at hlt; omega)]
            omega
          have hBnd := prEvent_romSampleFromBase_mem_le modLimbs ofCanonical fallback hMod hof hBound h254 false
            seed p1.1.2 transcriptSqueezeMaxAttempts (by rw [Nat.add_mul, Nat.one_mul] at hlt; omega) p1.2 hFreshM T 1 hTcard
          dsimp only [Bool.false_eq_true, ↓reduceIte] at hBnd
          have hAbs := div_mod_add_half_pow_le_div_sub_one (nMod := FieldModel.modulus F) (r := 1)
            (L := transcriptSqueezeMaxAttempts) le_rfl (by decide) h254 hBound
          simpa using hMono.trans (hBnd.trans hAbs)
      refine (MeasureTheory.lintegral_mono_ae
        (evalDist.ae_of_forall_mem_support _ _ MeasurableSet.of_discrete hStepPt)).trans ?_
      rw [MeasureTheory.lintegral_add_left Measurable.of_discrete,
        MeasureTheory.lintegral_indicator_one MeasurableSet.of_discrete,
        ← prEvent_eq_evalDist_of_discrete,
        MeasureTheory.lintegral_const, MeasureTheory.measure_univ, mul_one]
      have hIH := prEvent_romSampleArrayFromBase_mle_zero_le modLimbs ofCanonical fallback hMod hof hBound h254 seed
        n D_nz hNzSz hNzEx initCtr c0 (by rw [Nat.add_mul, Nat.one_mul] at hlt; omega) hFresh
      calc _ ≤ (n : ℝ≥0∞) / ((FieldModel.modulus F - 1 : Nat) : ℝ≥0∞) +
            (1 : ℝ≥0∞) / ((FieldModel.modulus F - 1 : Nat) : ℝ≥0∞) := add_le_add hIH le_rfl
        _ = ((n + 1 : Nat) : ℝ≥0∞) / ((FieldModel.modulus F - 1 : Nat) : ℝ≥0∞) := by
            rw [← ENNReal.add_div]; push_cast; rfl

lemma runPrefix_inl_realized_le {α : Type} (pref : List Digest32) (oa : OracleComp Sha256ROSpec α) :
    ∀ (cache : Sha256ROSpec.QueryCache) (births : ByteArray → Option Nat) (realized : Array Digest32),
      realized.size ≤ pref.length →
      ∀ res, runPrefix pref oa cache births realized = Sum.inl res → res.2.2.2.size ≤ pref.length := by
  induction oa using OracleComp.inductionOn with
  | pure x =>
      intro cache births realized hsz res h
      dsimp only [runPrefix] at h
      cases h; exact hsz
  | query_bind q k ih =>
      intro cache births realized hsz res h
      change (match cache q with
        | some v => runPrefix pref (k v) cache births realized
        | none =>
            if realized.size < pref.length then
              let d := pref.getD realized.size default
              runPrefix pref (k d) (cache.cacheQuery q d)
                (Function.update births q (some realized.size)) (realized.push d)
            else Sum.inr ⟨q, k, cache, births, realized⟩) = Sum.inl res at h
      cases hq : cache q with
      | some v => rw [hq] at h; exact ih v cache births realized hsz res h
      | none =>
          rw [hq] at h
          dsimp only at h
          split_ifs at h with hlt
          exact ih _ _ _ _ (by simp; omega) res h

lemma simulateQ_randomOracle_preserves_cached {α : Type} (oa : OracleComp Sha256ROSpec α) :
    ∀ (c0 : Sha256ROSpec.QueryCache) (p : α × Sha256ROSpec.QueryCache),
      p ∈ support ((simulateQ Sha256ROSpec.randomOracle oa).run c0) →
      ∀ q v, c0 q = some v → p.2 q = some v := by
  induction oa using OracleComp.inductionOn with
  | pure x =>
      intro c0 p hp q v hq
      simp only [simulateQ_pure, StateT.run_pure, mem_support_pure_iff] at hp
      subst hp; exact hq
  | query_bind q0 k ih =>
      intro c0 p hp q v hq
      rw [simulateQ_bind, simulateQ_spec_query, StateT.run_bind, randomOracle.run_eq] at hp
      cases h0 : c0 q0 with
      | some d =>
          rw [h0] at hp; simp only [pure_bind] at hp
          exact ih d c0 p hp q v hq
      | none =>
          rw [h0] at hp; simp only [bind_assoc, pure_bind, mem_support_bind_iff] at hp
          rcases hp with ⟨d, _, hp'⟩
          have hne : q ≠ q0 := fun heq => by subst heq; rw [h0] at hq; cases hq
          exact ih d (c0.cacheQuery q0 d) p hp' q v (by rw [QueryCache.cacheQuery_of_ne _ _ hne]; exact hq)

lemma prEvent_exists_fin_le {α : Type} {n : Nat} (m : ProbComp α) (P : Fin n → α → Prop) :
    Pr{let x ← m}[∃ i : Fin n, P i x] ≤ ∑ i : Fin n, Pr{let x ← m}[P i x] := by
  let : MeasurableSpace α := ⊤
  simp_rw [prEvent_eq_evalDist_of_discrete]
  have hEq : {x : α | ∃ i : Fin n, P i x} = ⋃ i ∈ (Finset.univ : Finset (Fin n)), {x : α | P i x} := by
    ext x; simp
  rw [hEq]
  exact MeasureTheory.measure_biUnion_finset_le _ _

/-- `outer_tau` Schwartz-Zippel ROM RBR bound (Disjunct 1 of `spartan_stages123_algebraic_disjunct`):
under `rootExpHit = false`, the probability that the prover produces a valid Spartan transcript
whose residual vector for `yStar td.df.rootSlot (ω.take td.df.rootSlot)` is non-zero yet vanishes
at `td.df.tau` is `≤ shape.numRoundsX * (Q + 1) / (FieldModel.modulus F - 1)`. -/
lemma spartan_outerTau_rbr_le
    {F Comm Jac CK StdInst RelInst G : Type}
    [FieldModel F] [Fintype F] [DecidableEq F] [TranscriptField F] [AddCommGroup G]
    [C : LawfulCommitmentCurve F Comm Jac CK StdInst RelInst G]
    {trOps : ROTranscriptOps F Comm}
    (hOps : LawfulROTranscriptOps F Comm C.ipaOps.affineIsOnCurve trOps)
    (shape : R1CSShape F) (ck : CK) {Q : Nat}
    (detProver : OracleComp Sha256ROSpec (ROTranscript × RelInst × RelaxedR1CSSNARK Comm F))
    (hQ : detProver.IsTotalQueryBound Q)
    (hWF : shape.isWellFormed = true)
    (hK62 : shape.numRoundsK ≤ 62)
    (yStar : Nat → List Digest32 → Array F × Array F) :
    Pr{let ω ← sampleList (Ans := Digest32) (Q + spartanVerifQueryBound shape)}[
      (spartanCombEval ω (spartanProgDet (C := C) trOps shape ck detProver) {}).2.rootExpHit = false ∧
      ∃ v, runView (spartanProgDet (C := C) trOps shape ck detProver) ω = some v ∧
        ∃ td : SpartanTraceData (C := C) hOps shape ck detProver ω v,
          let (W_star, E_star) := yStar td.df.rootSlot (ω.take td.df.rootSlot)
          W_star.size = 2 ^ shape.numRoundsK ∧
          E_star.size = 2 ^ shape.numRoundsK ∧
          ¬ shape.SatRelaxedConstraints (W_star.extract 0 shape.numAux) (E_star.extract 0 shape.numCons)
              (C.rnifsOps.instU td.U) (C.rnifsOps.instX td.U) ∧
          MLE.eval (spartanResidualVec shape W_star E_star (C.rnifsOps.instU td.U) (C.rnifsOps.instX td.U)) td.df.tau = 0] ≤
      (shape.numRoundsX : ℝ≥0∞) * (Q + 1 : ℝ≥0∞) / ((FieldModel.modulus F - 1 : Nat) : ℝ≥0∞) := by
  classical
  let : MeasurableSpace (List Digest32) := ⊤
  set N_max := Q + spartanVerifQueryBound shape
  set progDet := spartanProgDet (C := C) trOps shape ck detProver
  set rootSlotOf := spartanRootSlotOf hOps.modLimbs hOps.ofCanonical hOps.fallbackZero hOps.fallbackOne shape
  have hQG : progDet.IsTotalQueryBound N_max := isTotalQueryBound_spartanProgDet hOps shape ck detProver hQ
  have hMod : hOps.modLimbs.toNat = FieldModel.modulus F := hOps.modLimbs_toNat
  have hBound : FieldModel.modulus F < 2 ^ 255 := hMod ▸ hOps.modLimbs_lt
  have h254 : 2 ^ 254 < FieldModel.modulus F := hOps.two_pow_254_lt_mod
  have hsX_le : shape.numRoundsX ≤ shape.numRoundsK := (shape_ipaKeySize_eq_pow2 shape).2.1
  have hsX_u64 : (0 : UInt64).toNat + shape.numRoundsX * transcriptSqueezeMaxAttempts < UInt64.size := by
    have h1 : (0 : UInt64).toNat = 0 := rfl
    have h2 : transcriptSqueezeMaxAttempts = 1024 := rfl
    have h3 : UInt64.size = 2 ^ 64 := rfl
    have h4 : shape.numRoundsX ≤ 62 := le_trans hsX_le hK62
    have h5 : 62 * 1024 < 2 ^ 64 := by norm_num
    have h6 : shape.numRoundsX * 1024 ≤ 62 * 1024 := Nat.mul_le_mul_right 1024 h4
    rw [h1, h2, h3]; omega
  -- Define the per-`(b, pref)` tail event weight
  let BadEv : List Digest32 → Prop := fun ω =>
    (spartanCombEval ω progDet {}).2.rootExpHit = false ∧
    ∃ v, runView progDet ω = some v ∧
      ∃ td : SpartanTraceData (C := C) hOps shape ck detProver ω v,
        let (W_star, E_star) := yStar td.df.rootSlot (ω.take td.df.rootSlot)
        W_star.size = 2 ^ shape.numRoundsK ∧
        E_star.size = 2 ^ shape.numRoundsK ∧
        ¬ shape.SatRelaxedConstraints (W_star.extract 0 shape.numAux) (E_star.extract 0 shape.numCons)
            (C.rnifsOps.instU td.U) (C.rnifsOps.instX td.U) ∧
        MLE.eval (spartanResidualVec shape W_star E_star (C.rnifsOps.instU td.U) (C.rnifsOps.instX td.U)) td.df.tau = 0
  let W : Fin N_max → List Digest32 → ℝ≥0∞ := fun b pref =>
    Pr{let tail ← sampleList (Ans := Digest32) (N_max - b.val)}[
      BadEv (pref ++ tail) ∧
      ∃ v, runView progDet (pref ++ tail) = some v ∧ rootSlotOf v = some b.val]
  -- Partition `Pr[BadEv]` by `b = rootSlot < N_max`
  have hPart : Pr{let ω ← sampleList (Ans := Digest32) N_max}[BadEv ω] ≤
      ∑ b : Fin N_max, ∫⁻ pref : List Digest32, W b pref ∂𝒟[sampleList (Ans := Digest32) b.val] := by
    have hSub : Pr{let ω ← sampleList (Ans := Digest32) N_max}[BadEv ω] ≤
        ∑ b : Fin N_max, Pr{let ω ← sampleList (Ans := Digest32) N_max}[
          BadEv ω ∧ ∃ v, runView progDet ω = some v ∧ rootSlotOf v = some b.val] := by
      refine le_trans (prEvent_mono _ _ _ fun ω hBad => ?_) (prEvent_exists_fin_le _ _)
      rcases hBad with ⟨hNoE, v, hRun, td, hRest⟩
      have hbLt : td.df.rootSlot < N_max := by
        have hbR := (td.hRatchetBirth ⟨0, by dsimp only [spartanNumRatchets]; omega⟩).2.1
        have hSlot0 : td.df.toStage4.slotsThroughC.getD 0 0 = td.df.rootSlot :=
          (decodedSpartan_slotsThroughC_getD_key td.df).1
        rw [hSlot0] at hbR
        have hSzLe := detEval_realized_size_le_of_isTotalQueryBound (fun _ d => d) default ω progDet N_max hQG ∅ (fun _ => none) #[]
        simp only [Array.size_empty, Nat.zero_add] at hSzLe
        change td.df.rootSlot < (detEval (fun _ d => d) default ω progDet ∅ (fun _ => none) #[]).2.2.2.size at hbR
        exact lt_of_lt_of_le hbR hSzLe
      refine ⟨⟨td.df.rootSlot, hbLt⟩, ⟨hNoE, v, hRun, td, hRest⟩, v, hRun, ?_⟩
      simp [rootSlotOf, spartanRootSlotOf, td.hDecodeFull]
    refine hSub.trans (le_of_eq (Finset.sum_congr rfl fun b _ => ?_))
    have hSplit : sampleList (Ans := Digest32) N_max =ᵈ
        (do let pref ← sampleList (Ans := Digest32) b.val
            let tail ← sampleList (Ans := Digest32) (N_max - b.val)
            pure (pref ++ tail)) := by
      have hAdd : b.val + (N_max - b.val) = N_max := Nat.add_sub_of_le (Nat.le_of_lt b.isLt)
      conv_lhs => rw [← hAdd]
      exact evalDistEq_sampleList_add b.val (N_max - b.val)
    rw [hSplit.prEvent_eq _, prEvent_bind_eq_lintegral_of_discrete]
    refine MeasureTheory.lintegral_congr fun pref => ?_
    dsimp only [W]
    have hMap : (sampleList (Ans := Digest32) (N_max - b.val) >>= fun tail => pure (pref ++ tail)) =
        ((pref ++ ·) <$> sampleList (Ans := Digest32) (N_max - b.val)) := by rw [map_eq_bind_pure_comp]; rfl
    rw [hMap, prEvent_map]
  refine hPart.trans ?_
  -- Apply `sum_prefix_le_of_uniqueAfterProver` on `rootSlotOf`
  have hSum := sum_prefix_le_of_uniqueAfterProver hQ
    (spartan_slotUniqueAfterProver_root hOps shape ck detProver)
    W ((shape.numRoundsX : ℝ≥0∞) / ((FieldModel.modulus F - 1 : Nat) : ℝ≥0∞)) ?_ ?_
  · calc _ ≤ (Q + 1 : ℝ≥0∞) * ((shape.numRoundsX : ℝ≥0∞) / ((FieldModel.modulus F - 1 : Nat) : ℝ≥0∞)) := hSum
      _ = (shape.numRoundsX : ℝ≥0∞) * (Q + 1 : ℝ≥0∞) / ((FieldModel.modulus F - 1 : Nat) : ℝ≥0∞) := by
          rw [mul_div_assoc', mul_comm (Q + 1 : ℝ≥0∞)]
  · -- Per-`(b, pref)` active bound: `W b pref ≤ shape.numRoundsX / (nMod - 1)`
    intro b pref hPrefLen hActive
    dsimp only [W]
    -- If there is no bad witness tail, the probability is 0 ≤ bound
    by_cases hHasBad : ∃ tail : List Digest32,
        BadEv (pref ++ tail) ∧ ∃ v, runView progDet (pref ++ tail) = some v ∧ rootSlotOf v = some b.val
    · rcases hHasBad with ⟨tail0, ⟨hNoE0, v0, hRun0, td0, hW0, hE0, hUnsat0, _⟩, v0', hRun0', hSlot0'⟩
      have hvEq0 : v0' = v0 := Option.some.inj (hRun0'.symm.trans hRun0)
      subst hvEq0
      have hbEq0 : td0.df.rootSlot = b.val := by
        simp only [rootSlotOf, spartanRootSlotOf, td0.hDecodeFull, Option.map_some, Option.some.injEq] at hSlot0'
        exact hSlot0'
      -- `runPrefix pref progDet` pauses at `q_root` with `!isExpandQuery q_root = true`
      have hDet0 := detEval_eq_runPrefix pref tail0 progDet ∅ (fun _ => none) #[] (Nat.zero_le _)
      cases hRP : runPrefix pref progDet ∅ (fun _ => none) #[] with
      | inl res =>
          rw [hRP] at hDet0
          have hbR := (td0.hRatchetBirth ⟨0, by dsimp only [spartanNumRatchets]; omega⟩).2.1
          rw [(decodedSpartan_slotsThroughC_getD_key td0.df).1, hbEq0] at hbR
          have hLen0 : res.2.2.2.size ≤ pref.length :=
            runPrefix_inl_realized_le pref progDet ∅ (fun _ => none) #[] (Nat.zero_le _) res hRP
          rw [hDet0] at hbR
          omega
      | inr st =>
          rcases st with ⟨q_root, k_root, cPre0, bPre0, rPre0⟩
          rw [hRP] at hDet0
          dsimp only at hDet0
          rcases hDet0 with ⟨hcq_none, hrSz, hDetEq0⟩
          have hTake0 : (pref ++ tail0).take td0.df.rootSlot = pref := by
            rw [hbEq0, ← hPrefLen, List.take_left]
          have hNotExp : (!isExpandQuery q_root) = true := by
            have hinvPre0 : DetStateInv (pref ++ tail0) cPre0 bPre0 rPre0 := by
              have h0 := runPrefix_detStateInv pref tail0 progDet ∅ (fun _ => none) #[]
                (detStateInv_empty (pref ++ tail0)) (Nat.zero_le _)
              rw [hRP] at h0; exact h0
            have hbq : (detEval (fun _ d => d) default (pref ++ tail0) progDet ∅ (fun _ => none) #[]).2.2.1 q_root = some b.val := by
              rw [hDetEq0, detEval_query_bind, hcq_none]
              dsimp only
              have hst := detEval_state_inv (pref ++ tail0) (k_root ((pref ++ tail0).getD rPre0.size default))
                (cPre0.cacheQuery q_root ((pref ++ tail0).getD rPre0.size default))
                (Function.update bPre0 q_root (some rPre0.size))
                (rPre0.push ((pref ++ tail0).getD rPre0.size default))
                (detStateInv_step (pref ++ tail0) hinvPre0 hcq_none)
              have hrEq : rPre0.size = b.val := hrSz.trans hPrefLen
              rw [← hrEq]
              exact hst.2.2.1 q_root rPre0.size (by simp)
            have hbIdx := td0.hRatchetBirth ⟨0, by dsimp only [spartanNumRatchets]; omega⟩
            have hbIdx1 := hbIdx.1
            rw [(decodedSpartan_slotsThroughC_getD_key td0.df).1, hbEq0] at hbIdx1
            have hqEq : q_root = td0.ratchetQs.getD 0 ByteArray.empty :=
              detEval_birth_unique_agree (fun _ d => d) default (pref ++ tail0) (pref ++ tail0) b.val
                (fun _ _ => rfl) progDet ∅ (fun _ => none) #[] (Nat.zero_le _)
                (fun _ _ h => by cases h) _ _ hbq hbIdx1
            rw [hqEq]; exact hbIdx.2.2
          -- Fix the unique residual vector `D_pref` for `(b, pref)`!
          set W_star := (yStar b.val pref).1
          set E_star := (yStar b.val pref).2
          have hTake0' : (pref ++ tail0).take b.val = pref := by rw [← hPrefLen, List.take_left]
          have hWSz : W_star.size = 2 ^ shape.numRoundsK := by
            dsimp only [W_star]; rw [hbEq0, hTake0'] at hW0; exact hW0
          have hESz : E_star.size = 2 ^ shape.numRoundsK := by
            dsimp only [E_star]; rw [hbEq0, hTake0'] at hE0; exact hE0
          have hUnsat : ¬ shape.SatRelaxedConstraints (W_star.extract 0 shape.numAux) (E_star.extract 0 shape.numCons)
              (C.rnifsOps.instU td0.U) (C.rnifsOps.instX td0.U) := by
            dsimp only [W_star, E_star]; rw [hbEq0, hTake0'] at hUnsat0; exact hUnsat0
          set D_pref := spartanResidualVec shape W_star E_star (C.rnifsOps.instU td0.U) (C.rnifsOps.instX td0.U)
          have hDSz : D_pref.size = 2 ^ shape.numRoundsX := spartanResidualVec_size shape W_star E_star _ _
          have hDNz : ∃ i : Fin D_pref.size, D_pref[i] ≠ 0 :=
            not_satRelaxedConstraints_exists_D_ne_zero shape hWF W_star E_star _ _ hWSz hESz td0.hXsz hUnsat
          -- Now reduce `Pr_{tail}` to `(simulateQ randomOracle oaRest).run cPre0`!
          let oaRest := liftM (Sha256ROSpec.query q_root) >>= k_root
          have hrb := runPrefix_bound pref progDet N_max hQG ∅ (fun _ => none) #[]
          rw [hRP] at hrb
          have hrem : oaRest.IsTotalQueryBound (N_max - b.val) := by
            have := hrb.1
            simp only [Array.size_empty, Nat.sub_zero, hrSz, hPrefLen] at this
            exact this
          -- For any `tail` satisfying the bad event, `(res.1, res.2.1)` witnesses that `q_root`
          -- returned `d_root` fresh in `cPre0`, `evalExpandArray` is cache-decided on `p.2`,
          -- and `MLE.eval D_pref (evalExpandArray p.2 d_root 0 sX).1 = 0`.
          let E_oc : Option (RelInst × (F × Array F × RelaxedR1CSSNARK Unit F) × List ByteArray) ×
              Sha256ROSpec.QueryCache → Prop := fun p =>
            ∃ d_root : Digest32,
              p.2 q_root = some d_root ∧
              (∀ ctr : UInt64, cPre0 (encodeExpandQueryBytes transcriptExpandDomainTag d_root ctr) = none) ∧
              (evalExpandArrayDecided hOps.modLimbs p.2 d_root 0 shape.numRoundsX).1 = true ∧
              MLE.eval D_pref (evalExpandArray hOps.modLimbs hOps.ofCanonical hOps.fallbackZero
                p.2 d_root 0 shape.numRoundsX).1 = 0
          have hStepToOC : Pr{let tail ← sampleList (Ans := Digest32) (N_max - b.val)}[
                BadEv (pref ++ tail) ∧ ∃ v, runView progDet (pref ++ tail) = some v ∧ rootSlotOf v = some b.val] ≤
              Pr{let tail ← sampleList (Ans := Digest32) (N_max - b.val)}[
                let res := detEval (fun _ d => d) default (pref ++ tail) progDet ∅ (fun _ => none) #[]
                E_oc (res.1, res.2.1)] := by
            refine prEvent_mono _ _ _ fun tail ⟨⟨hNoE, v, hRun, td, hWt, hEt, hUnsatt, hTau0⟩, v', hRun', hSlot'⟩ => ?_
            have hvEq : v' = v := Option.some.inj (hRun'.symm.trans hRun)
            subst hvEq
            have hbEq : td.df.rootSlot = b.val := by
              simp only [rootSlotOf, spartanRootSlotOf, td.hDecodeFull, Option.map_some, Option.some.injEq] at hSlot'
              exact hSlot'
            have hTake : (pref ++ tail).take td.df.rootSlot = pref := by
              rw [hbEq, ← hPrefLen, List.take_left]
            have hAg : ∀ i < td.df.rootSlot, (pref ++ tail).getD i default = (pref ++ tail0).getD i default := fun i hi => by
              rw [hbEq] at hi
              rw [list_getD_append_left pref tail i default (by omega),
                list_getD_append_left pref tail0 i default (by omega)]
            have hUEq : td.U = td0.U := spartan_trace_U_eq_of_root_agree td td0 (hbEq.trans hbEq0.symm) hAg
            have hDetT := detEval_eq_runPrefix pref tail progDet ∅ (fun _ => none) #[] (Nat.zero_le _)
            rw [hRP] at hDetT
            dsimp only at hDetT
            rcases hDetT with ⟨_, hrSzT, hDetEqT⟩
            have hinvPre : DetStateInv (pref ++ tail) cPre0 bPre0 rPre0 := by
              have h0 := runPrefix_detStateInv pref tail progDet ∅ (fun _ => none) #[]
                (detStateInv_empty (pref ++ tail)) (Nat.zero_le _)
              rw [hRP] at h0; exact h0
            have hstF := detEval_state_inv (pref ++ tail) (k_root ((pref ++ tail).getD rPre0.size default))
              (cPre0.cacheQuery q_root ((pref ++ tail).getD rPre0.size default))
              (Function.update bPre0 q_root (some rPre0.size))
              (rPre0.push ((pref ++ tail).getD rPre0.size default))
              (detStateInv_step (pref ++ tail) hinvPre hcq_none)
            set d_root := (pref ++ tail).getD b.val default
            have hdRootEq : (pref ++ tail).getD rPre0.size default = d_root := by
              dsimp only [d_root]; rw [hrSzT, hPrefLen]
            have hqCached : (detEval (fun _ d => d) default (pref ++ tail) progDet ∅ (fun _ => none) #[]).2.1 q_root = some d_root := by
              rw [hDetEqT, detEval_query_bind, hcq_none]
              dsimp only
              rw [hdRootEq] at hstF ⊢
              exact hstF.2.2.2 q_root d_root (by simp)
            have hFreshRoot : ∀ ctr : UInt64, cPre0 (encodeExpandQueryBytes transcriptExpandDomainTag d_root ctr) = none := by
              have hRP' : runPrefix ((pref ++ tail).take td.df.rootSlot) progDet ∅ (fun _ => none) #[] =
                  Sum.inr ⟨q_root, k_root, cPre0, bPre0, rPre0⟩ := by rw [hTake]; exact hRP
              have hF := spartan_rootExpand_fresh_of_not_rootExpHit hOps shape ck detProver (pref ++ tail) v' td hNoE hRP'
              intro ctr
              have h1 := hF ctr
              rwa [hbEq] at h1
            refine ⟨d_root, hqCached, hFreshRoot, ?_, ?_⟩
            · have hDecT := td.hEvalTau.2.1
              simpa only [hbEq, d_root] using hDecT
            · have hEvalT := td.hEvalTau.1
              have hTake' : (pref ++ tail).take b.val = pref := by rw [← hPrefLen, List.take_left]
              rw [hbEq] at hEvalT
              rw [hEvalT]
              rw [hbEq, hTake', hUEq] at hTau0
              exact hTau0
          refine hStepToOC.trans ?_
          have hToRO : Pr{let tail ← sampleList (Ans := Digest32) (N_max - b.val)}[
                let res := detEval (fun _ d => d) default (pref ++ tail) progDet ∅ (fun _ => none) #[]
                E_oc (res.1, res.2.1)] =
              Pr{let p ← (simulateQ Sha256ROSpec.randomOracle oaRest).run cPre0}[E_oc p] := by
            have hcongr : ∀ tail : List Digest32,
                let res := detEval (fun _ d => d) default (pref ++ tail) progDet ∅ (fun _ => none) #[]
                (res.1, res.2.1) =
                let res' := detEval (fun _ d => d) default (pref ++ tail) oaRest cPre0 bPre0 rPre0
                (res'.1, res'.2.1) := fun tail => by
              have heq := detEval_eq_runPrefix pref tail progDet ∅ (fun _ => none) #[] (Nat.zero_le _)
              rw [hRP] at heq; rw [heq.2.2]
            have h1 : Pr{let tail ← sampleList (Ans := Digest32) (N_max - b.val)}[
                  let res := detEval (fun _ d => d) default (pref ++ tail) progDet ∅ (fun _ => none) #[]
                  E_oc (res.1, res.2.1)] =
                Pr{let p ← ((fun tail =>
                  let res' := detEval (fun _ d => d) default (pref ++ tail) oaRest cPre0 bPre0 rPre0
                  (res'.1, res'.2.1)) <$> sampleList (Ans := Digest32) (N_max - b.val))}[E_oc p] := by
              rw [prEvent_map]
              exact le_antisymm
                (prEvent_mono _ _ _ fun tail h => by simpa [hcongr tail] using h)
                (prEvent_mono _ _ _ fun tail h => by simpa [hcongr tail] using h)
            rw [h1]
            exact (detEval_sampleList_evalDistEq_randomOracle oaRest (N_max - b.val) hrem pref cPre0 bPre0 rPre0 hrSz).prEvent_eq _
          rw [hToRO]
          dsimp only [oaRest]
          rw [simulateQ_bind, simulateQ_spec_query, StateT.run_bind, randomOracle.run_eq, hcq_none]
          simp only [bind_assoc, pure_bind]
          let : MeasurableSpace (Sha256ROSpec.Range q_root) := ⊤
          rw [prEvent_bind_eq_lintegral_of_discrete]
          have hPerD : ∀ d_root : Digest32,
              Pr{let p ← (simulateQ Sha256ROSpec.randomOracle (k_root d_root)).run (cPre0.cacheQuery q_root d_root)}[E_oc p] ≤
                (shape.numRoundsX : ℝ≥0∞) / ((FieldModel.modulus F - 1 : Nat) : ℝ≥0∞) := fun d_root => by
            let : MeasurableSpace (Option (RelInst × (F × Array F × RelaxedR1CSSNARK Unit F) × List ByteArray) × Sha256ROSpec.QueryCache) := ⊤
            let : MeasurableSpace Sha256ROSpec.QueryCache := ⊤
            set c1 := cPre0.cacheQuery q_root d_root
            by_cases hAllFresh : ∀ ctr : UInt64, cPre0 (encodeExpandQueryBytes transcriptExpandDomainTag d_root ctr) = none
            · have hFreshC1 : ∀ ctr : UInt64, c1 (encodeExpandQueryBytes transcriptExpandDomainTag d_root ctr) = none := fun ctr => by
                have hne : encodeExpandQueryBytes transcriptExpandDomainTag d_root ctr ≠ q_root := fun heq => by
                  have hExp : isExpandQuery (encodeExpandQueryBytes transcriptExpandDomainTag d_root ctr) = true :=
                    isExpandQuery_encodeExpandQueryBytes d_root ctr
                  rw [heq] at hExp
                  simp [hExp] at hNotExp
                rw [QueryCache.cacheQuery_of_ne _ _ hne]
                exact hAllFresh ctr
              let keys := expandKeysRange d_root 0 (shape.numRoundsX * transcriptSqueezeMaxAttempts)
              have hnd : keys.Nodup := expandKeysRange_nodup d_root 0 _ (Nat.le_of_lt hsX_u64)
              have hnone1 : ∀ q ∈ keys, c1 q = none := by
                intro q hq
                simp only [keys, expandKeysRange, List.mem_map, List.mem_range] at hq
                rcases hq with ⟨i, _, rfl⟩; exact hFreshC1 _
              -- Monotone cache property `E_d`: `evalExpandArray` is decided AND `MLE.eval D_pref ... = 0`
              let E_d : Option (RelInst × (F × Array F × RelaxedR1CSSNARK Unit F) × List ByteArray) ×
                  Sha256ROSpec.QueryCache → Prop := fun p =>
                (evalExpandArrayDecided hOps.modLimbs p.2 d_root 0 shape.numRoundsX).1 = true ∧
                MLE.eval D_pref (evalExpandArray hOps.modLimbs hOps.ofCanonical hOps.fallbackZero
                  p.2 d_root 0 shape.numRoundsX).1 = 0
              have hEocToEd : Pr{let p ← (simulateQ Sha256ROSpec.randomOracle (k_root d_root)).run c1}[E_oc p] ≤
                  Pr{let p ← (simulateQ Sha256ROSpec.randomOracle (k_root d_root)).run c1}[E_d p] := by
                rw [prEvent_eq_evalDist_of_discrete, prEvent_eq_evalDist_of_discrete,
                  ← MeasureTheory.lintegral_indicator_one MeasurableSet.of_discrete,
                  ← MeasureTheory.lintegral_indicator_one MeasurableSet.of_discrete]
                refine MeasureTheory.lintegral_mono_ae
                  (evalDist.ae_of_forall_mem_support _ _ MeasurableSet.of_discrete fun p hp => ?_)
                by_cases hE : E_oc p
                · rcases hE with ⟨d', hd', _, hDec', hEv'⟩
                  have hc1q : p.2 q_root = some d_root :=
                    simulateQ_randomOracle_preserves_cached (k_root d_root) c1 p hp q_root d_root (by simp [c1])
                  have hdEq : d' = d_root := Option.some.inj (hd'.symm.trans hc1q)
                  subst hdEq
                  simp only [Set.mem_ofPred_eq, E_d, hDec', hEv', and_self, Set.indicator_of_mem, Pi.one_apply]
                  exact Set.indicator_apply_le' (fun _ => le_rfl) (fun _ => bot_le)
                · simp [Set.indicator, hE]
              -- Step 1: extend `p.2` via `fillMissingCache keys p.2` (preserves `E_d` by `evalExpandArrayDecided_mono`!)
              have hFill : Pr{let p ← (simulateQ Sha256ROSpec.randomOracle (k_root d_root)).run c1}[E_d p] ≤
                  Pr{let p ← ((simulateQ Sha256ROSpec.randomOracle (k_root d_root)).run c1 >>=
                    fun p => fillMissingCache keys p.2 >>= fun cFull => pure (p.1, cFull))}[E_d p] := by
                rw [prEvent_bind_eq_lintegral_of_discrete, prEvent_eq_evalDist_of_discrete,
                  ← MeasureTheory.lintegral_indicator_one MeasurableSet.of_discrete]
                refine MeasureTheory.lintegral_mono fun p => ?_
                by_cases hEp : E_d p
                · simp only [Set.mem_ofPred_eq, hEp, Set.indicator_of_mem, Pi.one_apply]
                  rw [prEvent_bind_eq_lintegral_of_discrete]
                  have h1 : ∀ cFull ∈ support (fillMissingCache keys p.2),
                      Pr{let y ← (pure (p.1, cFull) : ProbComp (_ × Sha256ROSpec.QueryCache))}[E_d y] = 1 := fun cFull hcFull => by
                    rw [prEvent_pure]
                    obtain ⟨hDMono, hAMono⟩ := evalExpandArrayDecided_mono hOps.modLimbs hOps.ofCanonical hOps.fallbackZero
                      p.2 cFull (fillMissingCache_preserves_cached keys p.2 cFull hcFull) d_root shape.numRoundsX 0 hEp.1
                    have hEc : E_d (p.1, cFull) := ⟨by rw [hDMono]; exact hEp.1, by rw [hAMono]; exact hEp.2⟩
                    simp only [hEc, ↓reduceIte]
                  rw [MeasureTheory.lintegral_congr_ae
                    (evalDist.ae_of_forall_mem_support _ _ MeasurableSet.of_discrete h1),
                    MeasureTheory.lintegral_const, MeasureTheory.measure_univ, one_mul]
                · simp [Set.indicator, hEp]
              -- Step 2: swap via `presampleCache_evalDistEq` on `k_root d_root`!
              have hSwap1 := (presampleCache_evalDistEq (k_root d_root) keys c1 hnd hnone1).prEvent_eq E_d
              -- On the LHS (`cPre ← presampleCache keys c1`), every key of `keys` is cached in `cPre`, so any `p.2`
              -- extending `cPre` agrees with `cPre` on `keys`, fixing `evalExpandArray` to `cPre`!
              have hPresampLe : Pr{let p ← (presampleCache keys c1 >>= fun cPre =>
                    (simulateQ Sha256ROSpec.randomOracle (k_root d_root)).run cPre)}[E_d p] ≤
                  Pr{let cPre ← presampleCache keys c1}[
                    MLE.eval D_pref (evalExpandArray hOps.modLimbs hOps.ofCanonical hOps.fallbackZero
                      cPre d_root 0 shape.numRoundsX).1 = 0] := by
                rw [prEvent_bind_eq_lintegral_of_discrete, prEvent_eq_evalDist_of_discrete,
                  ← MeasureTheory.lintegral_indicator_one MeasurableSet.of_discrete]
                refine MeasureTheory.lintegral_mono_ae
                  (evalDist.ae_of_forall_mem_support _ _ MeasurableSet.of_discrete fun cPre hcPre => ?_)
                -- Helper: every key in `keys` is cached in `cPre`
                have hAllCached : ∀ i < shape.numRoundsX * transcriptSqueezeMaxAttempts,
                    ∃ d, cPre (encodeExpandQueryBytes transcriptExpandDomainTag d_root (0 + i.toUInt64)) = some d := by
                  rw [presampleCache_eq_sampleList, mem_support_bind_iff] at hcPre
                  rcases hcPre with ⟨vals, hvals, hcEq⟩
                  simp only [mem_support_pure_iff] at hcEq
                  subst hcEq
                  have hLenV := length_of_mem_support_sampleList _ vals hvals
                  intro i hi
                  have hKeyAt : keys[i]'(by simp [keys, expandKeysRange, hi]) =
                      encodeExpandQueryBytes transcriptExpandDomainTag d_root (0 + i.toUInt64) := by
                    simp [keys, expandKeysRange]
                  refine ⟨vals[i]'(by rw [hLenV, expandKeysRange_length]; exact hi), ?_⟩
                  rw [← hKeyAt]
                  exact applyKeyVals_lookup_of_mem_nodup keys vals c1 hnd hLenV (by simp [keys, expandKeysRange, hi])
                by_cases hZeroC : MLE.eval D_pref (evalExpandArray hOps.modLimbs hOps.ofCanonical hOps.fallbackZero
                    cPre d_root 0 shape.numRoundsX).1 = 0
                · simp only [Set.mem_ofPred_eq, hZeroC, Set.indicator_of_mem, Pi.one_apply]
                  exact prEvent_le_one _
                · simp only [Set.mem_ofPred_eq, hZeroC, not_false_eq_true, Set.indicator_of_notMem, nonpos_iff_eq_zero]
                  rw [prEvent_eq_evalDist_of_discrete, ← MeasureTheory.lintegral_indicator_one MeasurableSet.of_discrete,
                    MeasureTheory.lintegral_eq_zero_iff Measurable.of_discrete]
                  refine evalDist.ae_of_forall_mem_support _ _ MeasurableSet.of_discrete fun p hp => ?_
                  have hArrEq : evalExpandArray hOps.modLimbs hOps.ofCanonical hOps.fallbackZero p.2 d_root 0 shape.numRoundsX =
                      evalExpandArray hOps.modLimbs hOps.ofCanonical hOps.fallbackZero cPre d_root 0 shape.numRoundsX := by
                    refine (evalExpandArray_ctr_bounds_and_congr hOps.modLimbs hOps.ofCanonical hOps.fallbackZero
                      d_root shape.numRoundsX 0 p.2 cPre hsX_u64 fun i hi => ?_).1
                    obtain ⟨d, hd⟩ := hAllCached i hi
                    rw [hd]
                    exact simulateQ_randomOracle_preserves_cached (k_root d_root) cPre p hp _ d hd
                  have hNotE : ¬ E_d p := fun hEp => hZeroC (hArrEq ▸ hEp.2)
                  simp [Set.indicator, hNotE]
              -- Step 3: swap `presampleCache keys c1` into `(simulateQ randomOracle (romSampleArrayFromBase ...)).run c1`!
              have hToArr : Pr{let cPre ← presampleCache keys c1}[
                    MLE.eval D_pref (evalExpandArray hOps.modLimbs hOps.ofCanonical hOps.fallbackZero
                      cPre d_root 0 shape.numRoundsX).1 = 0] =
                  Pr{let p ← (simulateQ Sha256ROSpec.randomOracle
                    (romSampleArrayFromBase hOps.modLimbs hOps.ofCanonical hOps.fallbackZero
                      transcriptExpandDomainTag d_root 0 shape.numRoundsX)).run c1}[MLE.eval D_pref p.1.1 = 0] := by
                have hSwap2 := (presampleCache_evalDistEq
                  (romSampleArrayFromBase hOps.modLimbs hOps.ofCanonical hOps.fallbackZero
                    transcriptExpandDomainTag d_root 0 shape.numRoundsX)
                  keys c1 hnd hnone1).prEvent_eq (fun p => MLE.eval D_pref p.1.1 = 0)
                have hLhs2 : Pr{let p ← (presampleCache keys c1 >>= fun cPre =>
                      (simulateQ Sha256ROSpec.randomOracle
                        (romSampleArrayFromBase hOps.modLimbs hOps.ofCanonical hOps.fallbackZero
                          transcriptExpandDomainTag d_root 0 shape.numRoundsX)).run cPre)}[MLE.eval D_pref p.1.1 = 0] =
                    Pr{let cPre ← presampleCache keys c1}[
                      MLE.eval D_pref (evalExpandArray hOps.modLimbs hOps.ofCanonical hOps.fallbackZero
                        cPre d_root 0 shape.numRoundsX).1 = 0] := by
                  rw [prEvent_bind_eq_lintegral_of_discrete, prEvent_eq_evalDist_of_discrete,
                    ← MeasureTheory.lintegral_indicator_one MeasurableSet.of_discrete]
                  refine MeasureTheory.lintegral_congr_ae
                    (evalDist.ae_of_forall_mem_support _ _ MeasurableSet.of_discrete fun cPre hcPre => ?_)
                  have hAllCached : ∀ i < shape.numRoundsX * transcriptSqueezeMaxAttempts,
                      ∃ d, cPre (encodeExpandQueryBytes transcriptExpandDomainTag d_root (0 + i.toUInt64)) = some d := by
                    rw [presampleCache_eq_sampleList, mem_support_bind_iff] at hcPre
                    rcases hcPre with ⟨vals, hvals, hcEq⟩
                    simp only [mem_support_pure_iff] at hcEq; subst hcEq
                    have hLenV := length_of_mem_support_sampleList _ vals hvals
                    intro i hi
                    have hKeyAt : keys[i]'(by simp [keys, expandKeysRange, hi]) =
                        encodeExpandQueryBytes transcriptExpandDomainTag d_root (0 + i.toUInt64) := by
                      simp [keys, expandKeysRange]
                    refine ⟨vals[i]'(by rw [hLenV, expandKeysRange_length]; exact hi), ?_⟩
                    rw [← hKeyAt]
                    exact applyKeyVals_lookup_of_mem_nodup keys vals c1 hnd hLenV (by simp [keys, expandKeysRange, hi])
                  dsimp only
                  rw [simulateQ_romSampleArrayFromBase_of_cached hOps.modLimbs hOps.ofCanonical hOps.fallbackZero
                    d_root cPre shape.numRoundsX 0 hsX_u64 hAllCached, prEvent_pure]
                  by_cases hz : MLE.eval D_pref (evalExpandArray hOps.modLimbs hOps.ofCanonical hOps.fallbackZero
                      cPre d_root 0 shape.numRoundsX).1 = 0 <;> simp [Set.indicator, hz]
                have hRhs2 : Pr{let p ← ((simulateQ Sha256ROSpec.randomOracle
                        (romSampleArrayFromBase hOps.modLimbs hOps.ofCanonical hOps.fallbackZero
                          transcriptExpandDomainTag d_root 0 shape.numRoundsX)).run c1 >>=
                      fun p => fillMissingCache keys p.2 >>= fun cFull => pure (p.1, cFull))}[MLE.eval D_pref p.1.1 = 0] =
                    Pr{let p ← (simulateQ Sha256ROSpec.randomOracle
                      (romSampleArrayFromBase hOps.modLimbs hOps.ofCanonical hOps.fallbackZero
                        transcriptExpandDomainTag d_root 0 shape.numRoundsX)).run c1}[MLE.eval D_pref p.1.1 = 0] := by
                  let : MeasurableSpace ((Array F × UInt64) × Sha256ROSpec.QueryCache) := ⊤
                  rw [prEvent_bind_eq_lintegral_of_discrete, prEvent_eq_evalDist_of_discrete,
                    ← MeasureTheory.lintegral_indicator_one MeasurableSet.of_discrete]
                  refine MeasureTheory.lintegral_congr fun p => ?_
                  rw [prEvent_bind_eq_lintegral_of_discrete]
                  have hIn : ∀ cFull : Sha256ROSpec.QueryCache,
                      Pr{let y ← (pure (p.1, cFull) : ProbComp ((Array F × UInt64) × Sha256ROSpec.QueryCache))}[
                        MLE.eval D_pref y.1.1 = 0] = if MLE.eval D_pref p.1.1 = 0 then 1 else 0 := fun _ => by
                    rw [prEvent_pure]
                  simp_rw [hIn]
                  rw [MeasureTheory.lintegral_const, MeasureTheory.measure_univ, mul_one]
                  by_cases hz : MLE.eval D_pref p.1.1 = 0 <;> simp [Set.indicator, hz]
                rw [← hLhs2, hSwap2, hRhs2]
              calc Pr{let p ← (simulateQ Sha256ROSpec.randomOracle (k_root d_root)).run c1}[E_oc p]
                  ≤ Pr{let p ← (simulateQ Sha256ROSpec.randomOracle (k_root d_root)).run c1}[E_d p] := hEocToEd
                _ ≤ Pr{let p ← ((simulateQ Sha256ROSpec.randomOracle (k_root d_root)).run c1 >>=
                      fun p => fillMissingCache keys p.2 >>= fun cFull => pure (p.1, cFull))}[E_d p] := hFill
                _ = Pr{let p ← (presampleCache keys c1 >>= fun cPre =>
                      (simulateQ Sha256ROSpec.randomOracle (k_root d_root)).run cPre)}[E_d p] := hSwap1.symm
                _ ≤ Pr{let cPre ← presampleCache keys c1}[
                      MLE.eval D_pref (evalExpandArray hOps.modLimbs hOps.ofCanonical hOps.fallbackZero
                        cPre d_root 0 shape.numRoundsX).1 = 0] := hPresampLe
                _ = Pr{let p ← (simulateQ Sha256ROSpec.randomOracle
                      (romSampleArrayFromBase hOps.modLimbs hOps.ofCanonical hOps.fallbackZero
                        transcriptExpandDomainTag d_root 0 shape.numRoundsX)).run c1}[MLE.eval D_pref p.1.1 = 0] := hToArr
                _ ≤ (shape.numRoundsX : ℝ≥0∞) / ((FieldModel.modulus F - 1 : Nat) : ℝ≥0∞) :=
                    prEvent_romSampleArrayFromBase_mle_zero_le hOps.modLimbs hOps.ofCanonical hOps.fallbackZero
                      hMod hOps.ofCanonical_eq hBound h254 d_root shape.numRoundsX D_pref hDSz hDNz 0 c1 hsX_u64
                      (fun ctr' _ => hFreshC1 ctr')
            · have hZeroP : ∀ p ∈ support ((simulateQ Sha256ROSpec.randomOracle (k_root d_root)).run c1),
                  ¬ E_oc p := by
                intro p hp ⟨d', hd', hFr', _, _⟩
                have hc1q : p.2 q_root = some d_root :=
                  simulateQ_randomOracle_preserves_cached (k_root d_root) c1 p hp q_root d_root (by simp [c1])
                have hdEq : d' = d_root := Option.some.inj (hd'.symm.trans hc1q)
                subst hdEq
                exact hAllFresh hFr'
              rw [prEvent_eq_evalDist_of_discrete, ← MeasureTheory.lintegral_indicator_one MeasurableSet.of_discrete]
              have hZ : (∫⁻ p, Set.indicator {p | E_oc p} 1 p
                  ∂𝒟[(simulateQ Sha256ROSpec.randomOracle (k_root d_root)).run c1]) = 0 := by
                rw [MeasureTheory.lintegral_eq_zero_iff Measurable.of_discrete]
                exact evalDist.ae_of_forall_mem_support _ _ MeasurableSet.of_discrete fun p hp => by
                  simp [Set.indicator, hZeroP p hp]
              rw [hZ]; exact bot_le
          refine (MeasureTheory.lintegral_mono hPerD).trans ?_
          rw [MeasureTheory.lintegral_const, MeasureTheory.measure_univ, mul_one]
    · -- No bad witness tail exists, so `W b pref = 0`!
      rw [prEvent_eq_evalDist_of_discrete]
      have hemp : {tail : List Digest32 | BadEv (pref ++ tail) ∧
          ∃ v, runView progDet (pref ++ tail) = some v ∧ rootSlotOf v = some b.val} = ∅ := by
        ext tail; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
        intro h; exact hHasBad ⟨tail, h⟩
      rw [hemp, MeasureTheory.measure_empty]; exact bot_le
  · -- Zero outside active prefixes
    intro b pref _ hNoAct
    dsimp only [W]
    rw [prEvent_eq_evalDist_of_discrete]
    have hemp : {tail : List Digest32 | BadEv (pref ++ tail) ∧
        ∃ v, runView progDet (pref ++ tail) = some v ∧ rootSlotOf v = some b.val} = ∅ := by
      ext tail; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
      intro ⟨_, v, hRun, hSlot⟩; exact hNoAct ⟨tail, v, hRun, hSlot⟩
    rw [hemp, MeasureTheory.measure_empty]

/-! #### 6B.4: `spartan_hitSeeds_card_le`, Universal Single-Scalar Engine, & `spartan_rom_stages123_rbr_le` -/

/-- Seed extracted from the unique query born at slot `p` (if it is an expand query with
counter `< 1024`). -/
noncomputable def spartanHitSeedAt (bPre0 : ByteArray → Option Nat) (p : Nat) : Option Digest32 := by
  classical
  exact if h : ∃ q : ByteArray, bPre0 q = some p then
    match expandSeedOf (Classical.choose h) with
    | some (s, ctr) => if ctr.toNat < transcriptSqueezeMaxAttempts then some s else none
    | none => none
  else none

/-- Set of seeds whose `0..1023` expand queries contain at least one cached accepted digest in
`pref` whose decoded field element belongs to `T` (indexed directly over `Finset.range pref.length`,
avoiding `Finset.univ : Finset Digest32`). -/
noncomputable def spartanHitSeeds {F : Type} [DecidableEq F]
    (modLimbs : Limbs4) (ofCanonical : Limbs4 → F)
    (bPre0 : ByteArray → Option Nat) (pref : List Digest32) (T : Finset F) : Finset Digest32 :=
  ((Finset.range pref.length).filter fun p =>
    digestAccepted modLimbs false (pref.getD p default) = true ∧
    digestToField ofCanonical (pref.getD p default) ∈ T).biUnion fun p =>
      (spartanHitSeedAt bPre0 p).toFinset

lemma mem_spartanHitSeeds_of_cached {F : Type} [DecidableEq F]
    (modLimbs : Limbs4) (ofCanonical : Limbs4 → F)
    (pref tail : List Digest32) (cPre0 : Sha256ROSpec.QueryCache)
    (bPre0 : ByteArray → Option Nat) (rPre0 : Array Digest32)
    (hinv : DetStateInv (pref ++ tail) cPre0 bPre0 rPre0)
    (hrSz : rPre0.size = pref.length)
    (hBInj : ∀ q1 q2 p, bPre0 q1 = some p → bPre0 q2 = some p → q1 = q2)
    (T : Finset F) (s d : Digest32) (i : Nat) (hi : i < transcriptSqueezeMaxAttempts)
    (hcd : cPre0 (encodeExpandQueryBytes transcriptExpandDomainTag s i.toUInt64) = some d)
    (hacc : digestAccepted modLimbs false d = true)
    (hmemT : digestToField ofCanonical d ∈ T) :
    s ∈ spartanHitSeeds modLimbs ofCanonical bPre0 pref T := by
  set q := encodeExpandQueryBytes transcriptExpandDomainTag s i.toUInt64
  have hbn : bPre0 q ≠ none := fun hnone => by
    have := (hinv.cbInv q).1.mpr hnone
    rw [hcd] at this; cases this
  obtain ⟨p, hbp⟩ := Option.ne_none_iff_exists'.mp hbn
  have hpLt : p < pref.length := hrSz ▸ hinv.birth_lt q p hbp
  have hdEq : d = pref.getD p default := by
    have h1 : d = (pref ++ tail).getD p default := (hinv.cbInv q).2 d p hcd hbp
    rw [list_getD_append_left pref tail p default hpLt] at h1
    exact h1
  refine Finset.mem_biUnion.mpr ⟨p, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hpLt, hdEq ▸ hacc, hdEq ▸ hmemT⟩, ?_⟩
  have hEx : ∃ q' : ByteArray, bPre0 q' = some p := ⟨q, hbp⟩
  have hCh : Classical.choose hEx = q := hBInj _ _ p (Classical.choose_spec hEx) hbp
  have hiMax : transcriptSqueezeMaxAttempts = 1024 := rfl
  have hiToNat : i.toUInt64.toNat = i := by
    rw [show i.toUInt64.toNat = i % 2 ^ 64 from UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
  have hSeedAt : spartanHitSeedAt bPre0 p = some s := by
    unfold spartanHitSeedAt
    rw [dite_eq_left hEx, hCh, expandSeedOf_encodeExpandQueryBytes]
    simp [hiToNat, hi]
  rw [hSeedAt]; simp

/-- Pigeonhole bound: `|spartanHitSeeds modLimbs ofCanonical bPre0 pref T| ≤ |T| + fieldPairs modLimbs pref`. -/
lemma spartan_hitSeeds_card_le {F : Type} [FieldModel F] [DecidableEq F]
    (modLimbs : Limbs4) (ofCanonical : Limbs4 → F)
    (hMod : modLimbs.toNat = FieldModel.modulus F)
    (hof : ∀ l : Limbs4, l.toNat < FieldModel.modulus F → ofCanonical l = (l.toNat : F))
    (bPre0 : ByteArray → Option Nat) (pref : List Digest32) (T : Finset F) :
    (spartanHitSeeds modLimbs ofCanonical bPre0 pref T).card ≤ T.card + fieldPairs modLimbs pref := by
  classical
  set I : Finset Nat := (Finset.range pref.length).filter fun p =>
    digestAccepted modLimbs false (pref.getD p default) = true ∧
    digestToField ofCanonical (pref.getD p default) ∈ T
  have hCardLeI : (spartanHitSeeds modLimbs ofCanonical bPre0 pref T).card ≤ I.card := by
    refine (Finset.card_biUnion_le).trans ?_
    calc ∑ p ∈ I, (spartanHitSeedAt bPre0 p).toFinset.card
        ≤ ∑ _p ∈ I, 1 := Finset.sum_le_sum fun p _ => by
          cases spartanHitSeedAt bPre0 p <;> simp
      _ = I.card := by simp
  have hIProp : ∀ p ∈ I, p < pref.length ∧
      digestAccepted modLimbs false (pref.getD p default) = true ∧
      digestToField ofCanonical (pref.getD p default) ∈ T := by
    intro p hp
    rcases Finset.mem_filter.mp hp with ⟨hR, hA, hM⟩
    exact ⟨Finset.mem_range.mp hR, hA, hM⟩
  -- Partition `I` by field value `x ∈ T`
  let fiber : F → Finset Nat := fun x =>
    I.filter fun p => digestToField ofCanonical (pref.getD p default) = x
  have hIPart : I.card = ∑ x ∈ T, (fiber x).card := by
    rw [← Finset.card_biUnion]
    · congr 1; ext p
      simp only [Finset.mem_biUnion, fiber, Finset.mem_filter]
      constructor
      · intro hp; exact ⟨_, (hIProp p hp).2.2, hp, rfl⟩
      · rintro ⟨_, _, hp, _⟩; exact hp
    · intro x1 _ x2 _ hne
      refine Finset.disjoint_left.mpr fun p hp1 hp2 => hne ?_
      exact ((Finset.mem_filter.mp hp1).2).symm.trans (Finset.mem_filter.mp hp2).2
  -- For each fiber `F_x`, `|F_x| ≤ 1 + |{(a, b) ∈ F_x × F_x | a < b}|`
  let pairFiber : F → Finset (Nat × Nat) := fun x =>
    (fiber x ×ˢ fiber x).filter fun pq => pq.1 < pq.2
  have hFiberLe : ∀ x ∈ T, (fiber x).card ≤ 1 + (pairFiber x).card := fun x _ => by
    by_cases hne : (fiber x).Nonempty
    · set m := (fiber x).min' hne
      have hmMem : m ∈ fiber x := Finset.min'_mem _ hne
      have hEraseCard : ((fiber x).erase m).card + 1 = (fiber x).card :=
        Finset.card_erase_add_one hmMem
      have hInj : ((fiber x).erase m).card ≤ (pairFiber x).card := by
        refine Finset.card_le_card_of_injOn (fun p => (m, p)) ?_ (fun a _ b _ h => congrArg Prod.snd h)
        intro p hp
        rcases Finset.mem_erase.mp hp with ⟨hpm, hpF⟩
        have hle : m ≤ p := Finset.min'_le _ p hpF
        have hlt : m < p := lt_of_le_of_ne hle (Ne.symm hpm)
        exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hmMem, hpF⟩, hlt⟩
      omega
    · rw [Finset.not_nonempty_iff_eq_empty.mp hne]; simp
  -- Pairwise disjointness of `pairFiber x` across `x ∈ T` and inclusion in `fieldPairs`
  have hPairDisj : Set.PairwiseDisjoint (T : Set F) pairFiber := by
    intro x1 _ x2 _ hne
    refine Finset.disjoint_left.mpr fun pq h1 h2 => hne ?_
    have hp1 := (Finset.mem_product.mp (Finset.mem_filter.mp h1).1).1
    have hp2 := (Finset.mem_product.mp (Finset.mem_filter.mp h2).1).1
    exact ((Finset.mem_filter.mp hp1).2).symm.trans (Finset.mem_filter.mp hp2).2
  have hPairSub : T.biUnion pairFiber ⊆
      (Finset.range pref.length ×ˢ Finset.range pref.length).filter
        (fun p => p.1 < p.2 ∧ sameFieldVal modLimbs (pref.getD p.1 default) (pref.getD p.2 default) = true) := by
    intro pq hpq
    rcases Finset.mem_biUnion.mp hpq with ⟨x, _, hmem⟩
    rcases Finset.mem_filter.mp hmem with ⟨hprod, hlt⟩
    rcases Finset.mem_product.mp hprod with ⟨hp1, hp2⟩
    rcases Finset.mem_filter.mp hp1 with ⟨hp1I, hval1⟩
    rcases Finset.mem_filter.mp hp2 with ⟨hp2I, hval2⟩
    obtain ⟨h1Lt, h1Acc, _⟩ := hIProp pq.1 hp1I
    obtain ⟨h2Lt, h2Acc, _⟩ := hIProp pq.2 hp2I
    have hNatEq : (bytesTo255BitLimbs4 (pref.getD pq.1 default).toByteArray).toNat =
        (bytesTo255BitLimbs4 (pref.getD pq.2 default).toByteArray).toNat := by
      have h1LimbLt : (bytesTo255BitLimbs4 (pref.getD pq.1 default).toByteArray).toNat < FieldModel.modulus F :=
        hMod ▸ ((digestAccepted_iff modLimbs false _).mp h1Acc).1
      have h2LimbLt : (bytesTo255BitLimbs4 (pref.getD pq.2 default).toByteArray).toNat < FieldModel.modulus F :=
        hMod ▸ ((digestAccepted_iff modLimbs false _).mp h2Acc).1
      have hCastEq : ((bytesTo255BitLimbs4 (pref.getD pq.1 default).toByteArray).toNat : F) =
          ((bytesTo255BitLimbs4 (pref.getD pq.2 default).toByteArray).toNat : F) := by
        rw [← hof _ h1LimbLt, ← hof _ h2LimbLt]
        exact hval1.trans hval2.symm
      exact FieldModel.natCast_injective_of_lt (F := F) h1LimbLt h2LimbLt hCastEq
    have hSame : sameFieldVal modLimbs (pref.getD pq.1 default) (pref.getD pq.2 default) = true := by
      simp only [sameFieldVal, h1Acc, h2Acc, hNatEq, Bool.and_self, beq_self_eq_true]
    exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_range.mpr h1Lt, Finset.mem_range.mpr h2Lt⟩, hlt, hSame⟩
  have hPairSum : ∑ x ∈ T, (pairFiber x).card ≤ fieldPairs modLimbs pref := by
    rw [← Finset.card_biUnion hPairDisj]
    exact Finset.card_le_card hPairSub
  calc (spartanHitSeeds modLimbs ofCanonical bPre0 pref T).card ≤ I.card := hCardLeI
    _ = ∑ x ∈ T, (fiber x).card := hIPart
    _ ≤ ∑ x ∈ T, (1 + (pairFiber x).card) := Finset.sum_le_sum hFiberLe
    _ = T.card + ∑ x ∈ T, (pairFiber x).card := by rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, mul_one]
    _ ≤ T.card + fieldPairs modLimbs pref := Nat.add_le_add_left hPairSum T.card

/-- Helper: if `qs` is `Nodup` and `cPre = applyKeyVals (qs.filter (c · == none)) vals c`,
then (1) if `c` has an accepted key in `qs` and no accepted key in `c` lands in `T`, then landing
in `T` implies `firstAcceptedDigest` on `vals` hits `T`; (2) if `c` has NO accepted key in `qs`,
then `firstAcceptedDigest` on `cPre` over `qs` equals `firstAcceptedDigest` on `vals`. -/
lemma firstAcceptedDigest_applyKeyVals_filter {F : Type} [DecidableEq F]
    (modLimbs : Limbs4) (ofCanonical : Limbs4 → F) (fallback : F)
    (T : Finset F) :
    ∀ (qs : List ByteArray) (c : Sha256ROSpec.QueryCache) (vals : List Digest32),
      qs.Nodup →
      vals.length = (qs.filter (fun q => c q == none)).length →
      (∀ q ∈ qs, ∀ d, c q = some d → digestAccepted modLimbs false d = true → digestToField ofCanonical d ∉ T) →
      let cPre := applyKeyVals (qs.filter (fun q => c q == none)) vals c
      ((∃ q ∈ qs, ∃ d, c q = some d ∧ digestAccepted modLimbs false d = true) →
        (match firstAcceptedDigest modLimbs false (qs.map fun q => (cPre q).getD default) with
         | some d => digestToField ofCanonical d
         | none => fallback) ∈ T →
        ∃ d, firstAcceptedDigest modLimbs false vals = some d ∧ digestToField ofCanonical d ∈ T) ∧
      ((∀ q ∈ qs, ∀ d, c q = some d → digestAccepted modLimbs false d = false) →
        firstAcceptedDigest modLimbs false (qs.map fun q => (cPre q).getD default) =
          firstAcceptedDigest modLimbs false vals)
  | [], c, vals, _, hlen, _ => by
      cases vals with
      | nil =>
          dsimp only
          constructor
          · intro ⟨_, hq, _⟩ _; cases hq
          · intro _; rfl
      | cons _ _ => simp at hlen
  | q :: rest, c, vals, hnd, hlen, hNotT => by
      rw [List.nodup_cons] at hnd
      rcases hnd with ⟨hqNotIn, hndRest⟩
      have hPres : ∀ (ks : List ByteArray) (vs : List Digest32) (c' : Sha256ROSpec.QueryCache) (k0 : ByteArray),
          k0 ∉ ks → (applyKeyVals ks vs c') k0 = c' k0 := by
        intro ks
        induction ks with
        | nil => intro vs c' k0 _; cases vs <;> rfl
        | cons k1 kt ihk =>
            intro vs c' k0 hk0
            cases vs with
            | nil => rfl
            | cons v1 vt =>
                have hne : k0 ≠ k1 := fun h => hk0 (h ▸ List.mem_cons_self ..)
                have hnot : k0 ∉ kt := fun h => hk0 (List.mem_cons_of_mem _ h)
                dsimp only [applyKeyVals]
                rw [ihk vt _ k0 hnot, QueryCache.cacheQuery_of_ne _ _ hne]
      cases hcq : c q with
      | some d =>
          have hFilt : ((q :: rest).filter (fun q' => c q' == none)) = rest.filter (fun q' => c q' == none) := by
            simp [hcq]
          rw [hFilt] at hlen ⊢
          have hqNotInF : q ∉ rest.filter (fun q' => c q' == none) := fun hm =>
            hqNotIn (List.mem_filter.mp hm).1
          have hPreQ : (applyKeyVals (rest.filter (fun q' => c q' == none)) vals c) q = some d := by
            rw [hPres _ _ _ _ hqNotInF, hcq]
          have ih := firstAcceptedDigest_applyKeyVals_filter modLimbs ofCanonical fallback T
            rest c vals hndRest hlen (fun q' hq' => hNotT q' (List.mem_cons_of_mem _ hq'))
          dsimp only at ih ⊢
          constructor
          · intro ⟨qAcc, hqAccMem, dAcc, hcdAcc, haccAcc⟩ hMemT
            simp only [List.map_cons, hPreQ, Option.getD_some, firstAcceptedDigest] at hMemT
            by_cases haccD : digestAccepted modLimbs false d = true
            · simp only [haccD, ↓reduceIte] at hMemT
              exact absurd hMemT (hNotT q (List.mem_cons_self ..) d hcq haccD)
            · simp only [haccD, Bool.false_eq_true, ↓reduceIte] at hMemT
              rcases List.mem_cons.mp hqAccMem with rfl | hqInRest
              · rw [hcq] at hcdAcc; cases hcdAcc; exact absurd haccAcc haccD
              · exact ih.1 ⟨qAcc, hqInRest, dAcc, hcdAcc, haccAcc⟩ hMemT
          · intro hAllFalse
            have hFalseD : digestAccepted modLimbs false d = false := hAllFalse q (List.mem_cons_self ..) d hcq
            simp only [List.map_cons, hPreQ, Option.getD_some, firstAcceptedDigest, hFalseD,
              Bool.false_eq_true, ↓reduceIte]
            exact ih.2 fun q' hq' => hAllFalse q' (List.mem_cons_of_mem _ hq')
      | none =>
          have hFilt : ((q :: rest).filter (fun q' => c q' == none)) = q :: rest.filter (fun q' => c q' == none) := by
            simp [hcq]
          rw [hFilt] at hlen ⊢
          cases vals with
          | nil => simp at hlen
          | cons v vs =>
              simp only [List.length_cons, Nat.add_right_cancel_iff] at hlen
              have hqNotInF : q ∉ rest.filter (fun q' => c q' == none) := fun hm =>
                hqNotIn (List.mem_filter.mp hm).1
              have hFiltC1 : rest.filter (fun q' => (c.cacheQuery q v) q' == none) =
                  rest.filter (fun q' => c q' == none) := by
                refine List.filter_congr fun q' hq' => ?_
                have hne : q' ≠ q := fun h => hqNotIn (h ▸ hq')
                rw [QueryCache.cacheQuery_of_ne _ _ hne]
              have hPreQ : (applyKeyVals (rest.filter (fun q' => c q' == none)) vs (c.cacheQuery q v)) q = some v := by
                rw [hPres _ _ _ _ hqNotInF, QueryCache.cacheQuery_self]
              have hNotT1 : ∀ q' ∈ rest, ∀ d', (c.cacheQuery q v) q' = some d' →
                  digestAccepted modLimbs false d' = true → digestToField ofCanonical d' ∉ T := by
                intro q' hq' d' hcd'
                have hne : q' ≠ q := fun h => hqNotIn (h ▸ hq')
                rw [QueryCache.cacheQuery_of_ne _ _ hne] at hcd'
                exact hNotT q' (List.mem_cons_of_mem _ hq') d' hcd'
              have ih := firstAcceptedDigest_applyKeyVals_filter modLimbs ofCanonical fallback T
                rest (c.cacheQuery q v) vs hndRest (by rw [hFiltC1]; exact hlen) hNotT1
              dsimp only [applyKeyVals] at ih ⊢
              rw [hFiltC1] at ih
              constructor
              · intro ⟨qAcc, hqAccMem, dAcc, hcdAcc, haccAcc⟩ hMemT
                simp only [List.map_cons, hPreQ, Option.getD_some, firstAcceptedDigest] at hMemT ⊢
                by_cases haccV : digestAccepted modLimbs false v = true
                · simp only [haccV, ↓reduceIte] at hMemT ⊢
                  exact ⟨v, rfl, hMemT⟩
                · simp only [haccV, Bool.false_eq_true, ↓reduceIte] at hMemT ⊢
                  rcases List.mem_cons.mp hqAccMem with rfl | hqInRest
                  · rw [hcq] at hcdAcc; cases hcdAcc
                  · have hne : qAcc ≠ q := fun h => hqNotIn (h ▸ hqInRest)
                    refine ih.1 ⟨qAcc, hqInRest, dAcc, ?_, haccAcc⟩ hMemT
                    rw [QueryCache.cacheQuery_of_ne _ _ hne]; exact hcdAcc
              · intro hAllFalse
                simp only [List.map_cons, hPreQ, Option.getD_some, firstAcceptedDigest]
                by_cases haccV : digestAccepted modLimbs false v = true
                · simp [haccV]
                · simp only [haccV, Bool.false_eq_true, ↓reduceIte]
                  refine ih.2 fun q' hq' d' hcd' => ?_
                  have hne : q' ≠ q := fun h => hqNotIn (h ▸ hq')
                  rw [QueryCache.cacheQuery_of_ne _ _ hne] at hcd'
                  exact hAllFalse q' (List.mem_cons_of_mem _ hq') d' hcd'

lemma spartanDecodeSeed_applyKeyVals_of_filter {F : Type} [DecidableEq F]
    (modLimbs : Limbs4) (ofCanonical : Limbs4 → F) (fallback : F)
    (T : Finset F) (qs dbUnq : List ByteArray) (c : Sha256ROSpec.QueryCache) (vals : List Digest32)
    (hDbEq : dbUnq = qs.filter (fun q => c q == none))
    (hnd : qs.Nodup) (hlen : vals.length = dbUnq.length)
    (hNotT : ∀ q ∈ qs, ∀ d, c q = some d → digestAccepted modLimbs false d = true → digestToField ofCanonical d ∉ T) :
    ((∃ q ∈ qs, ∃ d, c q = some d ∧ digestAccepted modLimbs false d = true) →
      (match firstAcceptedDigest modLimbs false (qs.map fun q => ((applyKeyVals dbUnq vals c) q).getD default) with
       | some d => digestToField ofCanonical d
       | none => fallback) ∈ T →
      ∃ d, firstAcceptedDigest modLimbs false vals = some d ∧ digestToField ofCanonical d ∈ T) ∧
    ((∀ q ∈ qs, ∀ d, c q = some d → digestAccepted modLimbs false d = false) →
      firstAcceptedDigest modLimbs false (qs.map fun q => ((applyKeyVals dbUnq vals c) q).getD default) =
        firstAcceptedDigest modLimbs false vals) := by
  subst hDbEq
  exact firstAcceptedDigest_applyKeyVals_filter modLimbs ofCanonical fallback T qs c vals hnd hlen hNotT

/-- Finite set of all `List Nat` chains of length `m` with entries `< N_max`. -/
def allChainsOfLen (N_max : Nat) : Nat → Finset (List Nat)
  | 0 => {[]}
  | m + 1 => ((Finset.range N_max) ×ˢ allChainsOfLen N_max m).image fun p => p.1 :: p.2

lemma mem_allChainsOfLen {N_max : Nat} : ∀ (m : Nat) (ch : List Nat),
    ch.length = m → (∀ x ∈ ch, x < N_max) → ch ∈ allChainsOfLen N_max m
  | 0, [], _, _ => by simp [allChainsOfLen]
  | 0, _ :: _, hlen, _ => by simp at hlen
  | m + 1, [], hlen, _ => by simp at hlen
  | m + 1, a :: rest, hlen, hlt => by
      simp only [List.length_cons, Nat.add_right_cancel_iff] at hlen
      simp only [allChainsOfLen, Finset.mem_image, Finset.mem_product, Finset.mem_range]
      exact ⟨(a, rest), ⟨hlt a (List.mem_cons_self ..),
        mem_allChainsOfLen m rest hlen fun x hx => hlt x (List.mem_cons_of_mem _ hx)⟩, rfl⟩

lemma allChainsOfLen_getLastD_lt {N_max : Nat} : ∀ (m : Nat) (ch : List Nat),
    ch ∈ allChainsOfLen N_max (m + 1) → ch.getLastD 0 < N_max
  | 0, ch, hch => by
      simp only [allChainsOfLen, Finset.mem_image, Finset.mem_product, Finset.mem_range,
        Finset.mem_singleton] at hch
      rcases hch with ⟨⟨a, rest⟩, ⟨ha, rfl⟩, rfl⟩
      simpa using ha
  | m + 1, ch, hch => by
      unfold allChainsOfLen at hch
      rcases Finset.mem_image.mp hch with ⟨⟨a, rest⟩, hprod, rfl⟩
      have hrest : rest ∈ allChainsOfLen N_max (m + 1) := (Finset.mem_product.mp hprod).2
      cases rest with
      | nil =>
          unfold allChainsOfLen at hrest
          rcases Finset.mem_image.mp hrest with ⟨_, _, hnil⟩
          cases hnil
      | cons b tl =>
          simpa [List.getLastD] using allChainsOfLen_getLastD_lt m (b :: tl) hrest

/-- Ancestor expand query keys for a prefix chain `ch` (`ch[0]` gets all `sX * 1024` expand keys of
`outer_tau`; `ch[1..ch.length - 2]` each get their `1024` expand keys). -/
def spartanAncExpandKeys (sX : Nat) (ch : List Nat) (pref : List Digest32) : List ByteArray :=
  (expandKeysRange (pref.getD (ch.getD 0 0) default) 0 (sX * transcriptSqueezeMaxAttempts) ++
    ((List.range (ch.length - 1)).drop 1).flatMap fun m =>
      spartanExpandKeys (pref.getD (ch.getD m 0) default)).dedup

/-- Set of ancestor seeds `pref[ch[0]], ..., pref[ch[ch.length - 2]]`. -/
def spartanAncSeeds (ch : List Nat) (pref : List Digest32) : Finset Digest32 :=
  (Finset.range (ch.length - 1)).image fun m => pref.getD (ch.getD m 0) default

lemma spartanAncSeeds_card_le (ch : List Nat) (pref : List Digest32) :
    (spartanAncSeeds ch pref).card ≤ ch.length - 1 := by
  calc (spartanAncSeeds ch pref).card ≤ (Finset.range (ch.length - 1)).card := Finset.card_image_le
    _ = ch.length - 1 := Finset.card_range _

lemma spartanAncExpandKeys_isExpand_and_seed (sX : Nat) (ch : List Nat) (pref : List Digest32)
    (hLen : 2 ≤ ch.length) {q : ByteArray} (hq : q ∈ spartanAncExpandKeys sX ch pref) :
    isExpandQuery q = true ∧ ∃ s ∈ spartanAncSeeds ch pref, ∃ ctr : UInt64,
      q = encodeExpandQueryBytes transcriptExpandDomainTag s ctr := by
  rw [spartanAncExpandKeys, List.mem_dedup, List.mem_append] at hq
  rcases hq with h0 | hm
  · simp only [expandKeysRange, List.mem_map, List.mem_range] at h0
    rcases h0 with ⟨i, _, rfl⟩
    refine ⟨isExpandQuery_encodeExpandQueryBytes _ _, pref.getD (ch.getD 0 0) default, ?_, _, rfl⟩
    exact Finset.mem_image.mpr ⟨0, Finset.mem_range.mpr (by omega), rfl⟩
  · simp only [List.mem_flatMap, spartanExpandKeys, List.mem_map, List.mem_range] at hm
    rcases hm with ⟨m, hmDrop, i, _, rfl⟩
    have hmRange : m < ch.length - 1 := by
      have hmIn := List.mem_of_mem_drop hmDrop
      exact List.mem_range.mp hmIn
    refine ⟨isExpandQuery_encodeExpandQueryBytes _ _, pref.getD (ch.getD m 0) default, ?_, _, rfl⟩
    exact Finset.mem_image.mpr ⟨m, Finset.mem_range.mpr hmRange, rfl⟩

lemma spartan_trace_decided_at_idx
    {F Comm Jac CK StdInst RelInst G : Type}
    [FieldModel F] [TranscriptField F] [AddCommGroup G]
    [C : LawfulCommitmentCurve F Comm Jac CK StdInst RelInst G]
    {trOps : ROTranscriptOps F Comm}
    {hOps : LawfulROTranscriptOps F Comm C.ipaOps.affineIsOnCurve trOps}
    {shape : R1CSShape F} {ck : CK}
    {detProver : OracleComp Sha256ROSpec (ROTranscript × RelInst × RelaxedR1CSSNARK Comm F)}
    {ω : List Digest32} {v : Stage4View (F × Array F × RelaxedR1CSSNARK Unit F)}
    (td : SpartanTraceData (C := C) hOps shape ck detProver ω v)
    (idx : Fin (spartanNumRatchets shape))
    (hidx1 : 1 ≤ idx.val) (hidxHi : idx.val ≤ shape.numRoundsX + shape.numRoundsY + shape.numRoundsK + 3) :
    spartanSeedDecided hOps.modLimbs false
      (detEval (fun _ d => d) default ω (spartanProgDet (C := C) trOps shape ck detProver) ∅ (fun _ => none) #[]).2.1
      (ω.getD (td.df.toStage4.slotsThroughC.getD idx.val 0) default) = true := by
  set sX := shape.numRoundsX
  set sY := shape.numRoundsY
  set k := shape.numRoundsK
  have hTakeAlpha := decodedSpartan_slotsThroughAlpha_eq_take td.df
  have hGetAlpha : td.df.toStage4.slotsThroughC.getD idx.val 0 =
      td.df.toStage4.slotsThroughAlpha.getD idx.val 0 := by
    rw [hTakeAlpha]
    simp only [List.getD_eq_getElem?_getD,
      List.getElem?_take_of_lt (by omega : idx.val < shape.numRoundsX + shape.numRoundsY + shape.numRoundsK + 4)]
  rw [hGetAlpha]
  unfold DecodedStage4.slotsThroughAlpha DecodedSpartanFull.toStage4
  simp only [↓reduceIte]
  have hL1 : ([td.df.rootSlot] ++ (List.finRange sX).map td.df.rXSlots).length = 1 + sX := by
    simp only [List.length_append, List.length_cons, List.length_nil, List.length_map, List.length_finRange]
  have hL2 : ([td.df.rootSlot] ++ (List.finRange sX).map td.df.rXSlots ++ [td.df.rInSlot]).length = sX + 2 := by
    rw [List.length_append, hL1]; simp; omega
  have hL3 : ([td.df.rootSlot] ++ (List.finRange sX).map td.df.rXSlots ++ [td.df.rInSlot] ++
      (List.finRange sY).map td.df.rYSlots).length = sX + sY + 2 := by
    rw [List.length_append, hL2, List.length_map, List.length_finRange]; omega
  have hL4 : ([td.df.rootSlot] ++ (List.finRange sX).map td.df.rXSlots ++ [td.df.rInSlot] ++
      (List.finRange sY).map td.df.rYSlots ++ [td.df.betaSlot]).length = sX + sY + 3 := by
    rw [List.length_append, hL3]; simp
  have hL5 : ([td.df.rootSlot] ++ (List.finRange sX).map td.df.rXSlots ++ [td.df.rInSlot] ++
      (List.finRange sY).map td.df.rYSlots ++ [td.df.betaSlot] ++
      (List.finRange k).map td.df.rUSlots).length = sX + sY + k + 3 := by
    rw [List.length_append, hL4, List.length_map, List.length_finRange]; omega
  by_cases h1 : idx.val < 1 + sX
  · have hj : idx.val - 1 < sX := by omega
    rw [list_getD_append_left _ _ _ _ (by rw [hL5]; omega),
      list_getD_append_left _ _ _ _ (by rw [hL4]; omega),
      list_getD_append_left _ _ _ _ (by rw [hL3]; omega),
      list_getD_append_left _ _ _ _ (by rw [hL2]; omega),
      list_getD_append_left _ _ _ _ (by rw [hL1]; omega),
      list_getD_append_right _ _ _ _ (by simp; omega)]
    have hsub : idx.val - [td.df.rootSlot].length = idx.val - 1 := rfl
    rw [hsub, list_getD_map_finRange sX td.df.rXSlots (idx.val - 1) hj 0]
    exact td.hDecRX ⟨idx.val - 1, hj⟩
  · by_cases h2 : idx.val = sX + 1
    · rw [list_getD_append_left _ _ _ _ (by rw [hL5]; omega),
        list_getD_append_left _ _ _ _ (by rw [hL4]; omega),
        list_getD_append_left _ _ _ _ (by rw [hL3]; omega),
        list_getD_append_left _ _ _ _ (by rw [hL2]; omega),
        list_getD_append_right _ _ _ _ (by rw [hL1]; omega)]
      have hsub : idx.val - ([td.df.rootSlot] ++ (List.finRange sX).map td.df.rXSlots).length = 0 := by rw [hL1]; omega
      rw [hsub]; exact td.hDecRIn
    · by_cases h3 : idx.val < sX + sY + 2
      · have hj : idx.val - (sX + 2) < sY := by omega
        rw [list_getD_append_left _ _ _ _ (by rw [hL5]; omega),
          list_getD_append_left _ _ _ _ (by rw [hL4]; omega),
          list_getD_append_left _ _ _ _ (by rw [hL3]; omega),
          list_getD_append_right _ _ _ _ (by rw [hL2]; omega)]
        have hsub : idx.val - ([td.df.rootSlot] ++ (List.finRange sX).map td.df.rXSlots ++ [td.df.rInSlot]).length =
            idx.val - (sX + 2) := by rw [hL2]
        rw [hsub, list_getD_map_finRange sY td.df.rYSlots _ hj 0]
        exact td.hDecRY ⟨idx.val - (sX + 2), hj⟩
      · by_cases h4 : idx.val = sX + sY + 2
        · rw [list_getD_append_left _ _ _ _ (by rw [hL5]; omega),
            list_getD_append_left _ _ _ _ (by rw [hL4]; omega),
            list_getD_append_right _ _ _ _ (by rw [hL3]; omega)]
          have hsub : idx.val - ([td.df.rootSlot] ++ (List.finRange sX).map td.df.rXSlots ++ [td.df.rInSlot] ++
              (List.finRange sY).map td.df.rYSlots).length = 0 := by rw [hL3]; omega
          rw [hsub]; exact td.hDecBeta
        · by_cases h5 : idx.val < sX + sY + k + 3
          · have hj : idx.val - (sX + sY + 3) < k := by omega
            rw [list_getD_append_left _ _ _ _ (by rw [hL5]; omega),
              list_getD_append_right _ _ _ _ (by rw [hL4]; omega)]
            have hsub : idx.val - ([td.df.rootSlot] ++ (List.finRange sX).map td.df.rXSlots ++ [td.df.rInSlot] ++
                (List.finRange sY).map td.df.rYSlots ++ [td.df.betaSlot]).length =
                idx.val - (sX + sY + 3) := by rw [hL4]
            rw [hsub, list_getD_map_finRange k td.df.rUSlots _ hj 0]
            exact td.hDecRU ⟨idx.val - (sX + sY + 3), hj⟩
          · have h6 : idx.val = sX + sY + k + 3 := by omega
            rw [list_getD_append_right _ _ _ _ (by rw [hL5]; omega)]
            have hsub : idx.val - ([td.df.rootSlot] ++ (List.finRange sX).map td.df.rXSlots ++ [td.df.rInSlot] ++
                (List.finRange sY).map td.df.rYSlots ++ [td.df.betaSlot] ++
                (List.finRange k).map td.df.rUSlots).length = 0 := by rw [hL5]; omega
            rw [hsub]; exact td.hDecAlpha

lemma spartanSeedDecided_decode_ext {F : Type}
    (modLimbs : Limbs4) (ofCanonical : Limbs4 → F) (fallback : F)
    (nonZero : Bool) (c1 c2 : Sha256ROSpec.QueryCache)
    (hext : ∀ q v, c1 q = some v → c2 q = some v) (seed : Digest32)
    (hdec : spartanSeedDecided modLimbs nonZero c1 seed = true) :
    spartanDecodeSeed modLimbs ofCanonical fallback nonZero c2 seed =
      spartanDecodeSeed modLimbs ofCanonical fallback nonZero c1 seed := by
  have hAux : ∀ qs : List ByteArray,
      spartanKeysDecided modLimbs nonZero c1 qs = true →
      firstAcceptedDigest modLimbs nonZero (qs.map fun q => (c2 q).getD default) =
        firstAcceptedDigest modLimbs nonZero (qs.map fun q => (c1 q).getD default) := by
    intro qs
    induction qs with
    | nil => intro _; rfl
    | cons q rest ih =>
        intro hd
        dsimp only [spartanKeysDecided] at hd
        cases hq : c1 q with
        | none => rw [hq] at hd; simp at hd
        | some d =>
            rw [hq] at hd
            simp only [List.map_cons, hq, hext q d hq, Option.getD_some, firstAcceptedDigest]
            by_cases hacc : digestAccepted modLimbs nonZero d = true
            · simp [hacc]
            · simp only [hacc, Bool.false_eq_true, ↓reduceIte] at hd ⊢
              exact ih hd
  dsimp only [spartanDecodeSeed]
  rw [hAux (spartanExpandKeys seed) hdec]

/-- Ancestor-cache decidedness: `outer_tau` (`ch[0]`) is array-decided and every intermediate
single-scalar seed `ch[1..ch.length - 2]` is seed-decided in `c`. -/
def spartanAncDecided (modLimbs : Limbs4) (sX : Nat) (ch : List Nat) (pref : List Digest32)
    (c : Sha256ROSpec.QueryCache) : Prop :=
  (evalExpandArrayDecided modLimbs c (pref.getD (ch.getD 0 0) default) 0 sX).1 = true ∧
  ∀ m, 1 ≤ m → m + 1 < ch.length →
    spartanSeedDecided modLimbs false c (pref.getD (ch.getD m 0) default) = true

lemma spartanAncDecided_mono {F : Type} (modLimbs : Limbs4) (ofCanonical : Limbs4 → F) (fallback : F)
    {sX : Nat} {ch : List Nat} {pref : List Digest32} {c1 c2 : Sha256ROSpec.QueryCache}
    (hext : ∀ q v, c1 q = some v → c2 q = some v)
    (hdec : spartanAncDecided modLimbs sX ch pref c1) :
    spartanAncDecided modLimbs sX ch pref c2 := by
  refine ⟨?_, fun m hm1 hm2 => spartanSeedDecided_mono modLimbs false c1 c2 hext _ (hdec.2 m hm1 hm2)⟩
  have h1 := (evalExpandArrayDecided_mono modLimbs ofCanonical fallback c1 c2 hext _ sX 0 hdec.1).1
  rw [h1]; exact hdec.1

lemma presampleCache_preserves_and_caches :
    ∀ (keys : List ByteArray) (c0 c1 : Sha256ROSpec.QueryCache),
      keys.Nodup → (∀ q ∈ keys, c0 q = none) →
      c1 ∈ support (presampleCache keys c0) →
      (∀ q v, c0 q = some v → c1 q = some v) ∧
      (∀ q, q ∉ keys → c1 q = c0 q) ∧
      (∀ q ∈ keys, ∃ d, c1 q = some d)
  | [], c0, c1, _, _, hc1 => by
      simp only [presampleCache, mem_support_pure_iff] at hc1
      subst hc1
      exact ⟨fun _ _ h => h, fun _ _ => rfl, fun _ h => nomatch h⟩
  | k :: ks, c0, c1, hnd, hnone, hc1 => by
      rw [List.nodup_cons] at hnd
      rcases hnd with ⟨hkNotIn, hndKs⟩
      dsimp only [presampleCache] at hc1
      rw [mem_support_bind_iff] at hc1
      rcases hc1 with ⟨d, _, hc1'⟩
      have hnone' : ∀ q ∈ ks, (c0.cacheQuery k d) q = none := fun q hq => by
        have hne : q ≠ k := fun h => hkNotIn (h ▸ hq)
        rw [QueryCache.cacheQuery_of_ne _ _ hne]
        exact hnone q (List.mem_cons_of_mem _ hq)
      obtain ⟨hExt, hOut, hIn⟩ := presampleCache_preserves_and_caches ks (c0.cacheQuery k d) c1 hndKs hnone' hc1'
      refine ⟨fun q v hq => ?_, fun q hnot => ?_, fun q hmem => ?_⟩
      · have hne : q ≠ k := fun h => by
          subst h; rw [hnone q (List.mem_cons_self ..)] at hq; cases hq
        exact hExt q v (by rw [QueryCache.cacheQuery_of_ne _ _ hne]; exact hq)
      · have hne : q ≠ k := fun h => hnot (h ▸ List.mem_cons_self ..)
        have hnot' : q ∉ ks := fun h => hnot (List.mem_cons_of_mem _ h)
        rw [hOut q hnot', QueryCache.cacheQuery_of_ne _ _ hne]
      · rcases List.mem_cons.mp hmem with rfl | htl
        · exact ⟨d, by rw [hOut q hkNotIn, QueryCache.cacheQuery_self]⟩
        · exact hIn q htl

/-- **Universal Single-Scalar Round RBR Engine**: for ANY Stages 1–3 / `alpha` ratchet index
`1 ≤ idx ≤ sX + sY + k + 3`, ANY degree `1 ≤ deg`, and ANY ancestor-cache-determined root set
`T ch pref c` of cardinality `≤ deg`, bounds the probability (on `frozen = ∅`) that the
prover's trace passes `listStrictlyInc (slotsThroughC.take (idx + 1))` and its decoded challenge
at slot `idx` lands in `T ch pref cFinal`. -/
lemma spartan_singleScalar_round_rbr_le
    {F Comm Jac CK StdInst RelInst G : Type}
    [FieldModel F] [Fintype F] [DecidableEq F] [TranscriptField F] [AddCommGroup G]
    [C : LawfulCommitmentCurve F Comm Jac CK StdInst RelInst G]
    {trOps : ROTranscriptOps F Comm}
    (hOps : LawfulROTranscriptOps F Comm C.ipaOps.affineIsOnCurve trOps)
    (shape : R1CSShape F) (ck : CK) {Q : Nat}
    (detProver : OracleComp Sha256ROSpec (ROTranscript × RelInst × RelaxedR1CSSNARK Comm F))
    (hQ : detProver.IsTotalQueryBound Q)
    (_hWF : shape.isWellFormed = true)
    (hK62 : shape.numRoundsK ≤ 62)
    (hUS : Q + spartanVerifQueryBound shape < 182 * 2 ^ 121)
    (idx : Fin (spartanNumRatchets shape))
    (hidx1 : 1 ≤ idx.val)
    (hidxHi : idx.val ≤ shape.numRoundsX + shape.numRoundsY + shape.numRoundsK + 3)
    (deg : Nat) (hDeg1 : 1 ≤ deg)
    (T : List Nat → List Digest32 → Sha256ROSpec.QueryCache → Finset F)
    (hTcard : ∀ ch pref c, (T ch pref c).card ≤ deg)
    (hTinv : ∀ ch pref c1 c2,
      (∀ q ∈ spartanAncExpandKeys shape.numRoundsX ch pref, c1 q = c2 q) →
      T ch pref c1 = T ch pref c2)
    (hTdecExt : ∀ ch pref c1 c2,
      spartanAncDecided hOps.modLimbs shape.numRoundsX ch pref c1 →
      (∀ q v, c1 q = some v → c2 q = some v) →
      T ch pref c2 = T ch pref c1) :
    Pr{let ω ← sampleList (Ans := Digest32) (Q + spartanVerifQueryBound shape)}[
      (freeze512Eval hOps.modLimbs ω (spartanProgDet (C := C) trOps shape ck detProver) {}).2.frozen = ∅ ∧
      ∃ v, runView (spartanProgDet (C := C) trOps shape ck detProver) ω = some v ∧
        ∃ td : SpartanTraceData (C := C) hOps shape ck detProver ω v,
          listStrictlyInc (td.df.toStage4.slotsThroughC.take (idx.val + 1)) = true ∧
          let cFinal := (detEval (fun _ d => d) default ω
            (spartanProgDet (C := C) trOps shape ck detProver) ∅ (fun _ => none) #[]).2.1
          let ch := td.df.toStage4.slotsThroughC.take (idx.val + 1)
          let b := td.df.toStage4.slotsThroughC.getD idx.val 0
          spartanDecodeSeed hOps.modLimbs hOps.ofCanonical hOps.fallbackZero false cFinal (ω.getD b default) ∈
            T ch (ω.take b) cFinal] ≤
      (((2 * idx.val + 2 * deg + 13 : Nat) : ℝ≥0∞) * (Q + 1 : ℝ≥0∞)) / (2 ^ 256 : ℝ≥0∞) +
      ((2 * deg : Nat) : ℝ≥0∞) * (Q + 1 : ℝ≥0∞) / ((FieldModel.modulus F - 1 : Nat) : ℝ≥0∞) := by
  classical
  let : MeasurableSpace (List Digest32) := ⊤
  set N_max := Q + spartanVerifQueryBound shape
  set progDet := spartanProgDet (C := C) trOps shape ck detProver
  set okIdx := spartanOkPrefixIdx hOps.modLimbs hOps.ofCanonical hOps.fallbackZero hOps.fallbackOne shape idx
  have hQG : progDet.IsTotalQueryBound N_max := isTotalQueryBound_spartanProgDet hOps shape ck detProver hQ
  have hMod : hOps.modLimbs.toNat = FieldModel.modulus F := hOps.modLimbs_toNat
  have hBound : FieldModel.modulus F < 2 ^ 255 := hMod ▸ hOps.modLimbs_lt
  have h254 : 2 ^ 254 < FieldModel.modulus F := hOps.two_pow_254_lt_mod
  have hQle : Q ≤ N_max := Nat.le_add_right Q _
  have hGap : N_max ≤ Q + 2 ^ 121 := by
    have hD := shape_ipaKeySize_eq_pow2 shape
    have hsX : shape.numRoundsX ≤ 62 := le_trans hD.2.1 hK62
    have hsY : shape.numRoundsY ≤ 63 := by
      unfold R1CSShape.numRoundsY; have := hD.2.2.1; omega
    have hVerif : spartanVerifQueryBound shape ≤ 2 ^ 121 := by
      have hSq : spartanNumSqueezes shape + 1 ≤ 318 := by
        unfold spartanNumSqueezes; omega
      have hV1 : spartanVerifQueryBound shape ≤ 318 * 1025 := by
        unfold spartanVerifQueryBound transcriptSqueezeMaxAttempts
        exact Nat.mul_le_mul_right _ hSq
      have hV2 : 318 * 1025 ≤ 2 ^ 20 := by norm_num
      exact (hV1.trans hV2).trans (Nat.pow_le_pow_right (by norm_num) (by norm_num))
    dsimp only [N_max]; omega
  let BadEv : List Digest32 → Prop := fun ω =>
    (freeze512Eval hOps.modLimbs ω progDet {}).2.frozen = ∅ ∧
    ∃ v, runView progDet ω = some v ∧
      ∃ td : SpartanTraceData (C := C) hOps shape ck detProver ω v,
        listStrictlyInc (td.df.toStage4.slotsThroughC.take (idx.val + 1)) = true ∧
        let cFinal := (detEval (fun _ d => d) default ω progDet ∅ (fun _ => none) #[]).2.1
        let ch := td.df.toStage4.slotsThroughC.take (idx.val + 1)
        let b := td.df.toStage4.slotsThroughC.getD idx.val 0
        spartanDecodeSeed hOps.modLimbs hOps.ofCanonical hOps.fallbackZero false cFinal (ω.getD b default) ∈
          T ch (ω.take b) cFinal
  let AllKeys := allChainsOfLen N_max (idx.val + 1)
  let W : List Nat → List Digest32 → ℝ≥0∞ := fun ch pref =>
    Pr{let tail ← sampleList (Ans := Digest32) (N_max - ch.getLastD 0)}[
      BadEv (pref ++ tail) ∧
      ∃ v, runView progDet (pref ++ tail) = some v ∧ okIdx ch v = true]
  -- Partition `Pr[BadEv]` over `ch ∈ AllKeys`
  have hPart : Pr{let ω ← sampleList (Ans := Digest32) N_max}[BadEv ω] ≤
      ∑ ch ∈ AllKeys, ∫⁻ pref : List Digest32, W ch pref ∂𝒟[sampleList (Ans := Digest32) (ch.getLastD 0)] := by
    have hUnion : Pr{let ω ← sampleList (Ans := Digest32) N_max}[BadEv ω] ≤
        ∑ ch ∈ AllKeys, Pr{let ω ← sampleList (Ans := Digest32) N_max}[
          BadEv ω ∧ ∃ v, runView progDet ω = some v ∧ okIdx ch v = true] := by
      simp_rw [prEvent_eq_evalDist_of_discrete]
      refine (MeasureTheory.measure_mono fun ω hBad => ?_).trans (MeasureTheory.measure_biUnion_finset_le _ _)
      rcases hBad with ⟨hNoF, v, hRun, td, hInc, hInT⟩
      set ch := td.df.toStage4.slotsThroughC.take (idx.val + 1)
      have hLenC := decodedSpartan_slotsThroughC_length shape td.df
      have hChLen : ch.length = idx.val + 1 := by
        dsimp only [ch]; rw [List.length_take]; exact Nat.min_eq_left (by omega)
      have hSzLe := detEval_realized_size_le_of_isTotalQueryBound (fun _ d => d) default ω progDet N_max hQG ∅ (fun _ => none) #[]
      simp only [Array.size_empty, Nat.zero_add] at hSzLe
      have hChMem : ch ∈ AllKeys := by
        refine mem_allChainsOfLen (idx.val + 1) ch hChLen fun x hx => ?_
        rcases List.getElem_of_mem hx with ⟨m, hm, rfl⟩
        have hmLt : m < spartanNumRatchets shape := by omega
        have hbM := (td.hRatchetBirth ⟨m, hmLt⟩).2.1
        change td.df.toStage4.slotsThroughC.getD m 0 < (detEval (fun _ d => d) default ω progDet ∅ (fun _ => none) #[]).2.2.2.size at hbM
        have hGetEq : ch[m]'hm = td.df.toStage4.slotsThroughC.getD m 0 := by
          dsimp only [ch]
          rw [List.getElem_take, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega), Option.getD_some]
        rw [hGetEq]; exact lt_of_lt_of_le hbM hSzLe
      refine Set.mem_biUnion hChMem ⟨⟨hNoF, v, hRun, td, hInc, hInT⟩, v, hRun, ?_⟩
      simp [okIdx, spartanOkPrefixIdx, spartanDecodeStage4, td.hDecodeFull, hInc, ch]
    refine hUnion.trans (le_of_eq (Finset.sum_congr rfl fun ch hch => ?_))
    have hbLt : ch.getLastD 0 < N_max := allChainsOfLen_getLastD_lt idx.val ch hch
    have hSplit : sampleList (Ans := Digest32) N_max =ᵈ
        (do let pref ← sampleList (Ans := Digest32) (ch.getLastD 0)
            let tail ← sampleList (Ans := Digest32) (N_max - ch.getLastD 0)
            pure (pref ++ tail)) := by
      have hAdd : ch.getLastD 0 + (N_max - ch.getLastD 0) = N_max := Nat.add_sub_of_le (Nat.le_of_lt hbLt)
      conv_lhs => rw [← hAdd]
      exact evalDistEq_sampleList_add (ch.getLastD 0) (N_max - ch.getLastD 0)
    rw [hSplit.prEvent_eq _, prEvent_bind_eq_lintegral_of_discrete]
    refine MeasureTheory.lintegral_congr fun pref => ?_
    dsimp only [W]
    have hMap : (sampleList (Ans := Digest32) (N_max - ch.getLastD 0) >>= fun tail => pure (pref ++ tail)) =
        ((pref ++ ·) <$> sampleList (Ans := Digest32) (N_max - ch.getLastD 0)) := by rw [map_eq_bind_pure_comp]; rfl
    rw [hMap, prEvent_map]
  refine hPart.trans ?_
  -- Apply `sum_prefix_key_le_of_uniqueAfterProver_monotone` with `C_mult = 2`!
  let C_const : ℝ≥0∞ := ((idx.val + deg : Nat) : ℝ≥0∞) / (2 ^ 256 : ℝ≥0∞) +
      (deg : ℝ≥0∞) / ((FieldModel.modulus F - 1 : Nat) : ℝ≥0∞)
  let C_var : List Digest32 → ℝ≥0∞ := fun pref =>
      (fieldPairs hOps.modLimbs pref : ℝ≥0∞) / (2 ^ 256 : ℝ≥0∞)
  have hM_int :
      (∑ t ∈ Finset.range Q,
        ∫⁻ ω : List Digest32, ((2 ^ listDupCount (ω.take t) : Nat) : ℝ≥0∞) ∂𝒟[sampleList (Ans := Digest32) N_max]) +
      (∫⁻ ω : List Digest32, ((2 ^ listDupCount ω : Nat) : ℝ≥0∞) ∂𝒟[sampleList (Ans := Digest32) N_max]) ≤
        (2 : ℝ≥0∞) * (Q + 1 : ℝ≥0∞) := by
    simpa [Nat.cast_pow, Nat.cast_ofNat] using sum_lintegral_two_pow_listDupCount_le_two hQle hUS hGap
  have hSum := sum_prefix_key_le_of_uniqueAfterProver_monotone hQ
    (spartan_slotUniqueAfterProver_idx hOps shape ck detProver idx)
    (fun ch : List Nat => ch.getLastD 0) okIdx
    (spartanOkPrefixIdx_slot hOps.modLimbs hOps.ofCanonical hOps.fallbackZero hOps.fallbackOne shape idx)
    (fun pref => 2 ^ listDupCount pref)
    (spartan_keyMultiplicityBound_prefixIdx hOps shape ck detProver idx hidx1)
    (fun ω b => Nat.pow_le_pow_right (by norm_num) (listDupCount_take_le ω b))
    (2 : ℝ≥0∞) hM_int AllKeys (fun ch hch => allChainsOfLen_getLastD_lt idx.val ch hch)
    W C_const C_var
    (fun ω b => ENNReal.div_le_div_right (by exact_mod_cast fieldPairs_take_le hOps.modLimbs ω b) _)
    ?_ ?_
  · -- Final arithmetic folding `2 * (Q + 1) * C_const + (Q + 1) * E[2^D * fieldPairs / 2^256]`
    have hFP : (∫⁻ ω : List Digest32,
          ((2 ^ listDupCount ω : Nat) : ℝ≥0∞) * C_var ω ∂𝒟[sampleList (Ans := Digest32) N_max]) ≤
        (13 : ℝ≥0∞) / (2 ^ 256 : ℝ≥0∞) := by
      have hPull : (∫⁻ ω : List Digest32,
            ((2 ^ listDupCount ω : Nat) : ℝ≥0∞) * ((fieldPairs hOps.modLimbs ω : ℝ≥0∞) / (2 ^ 256 : ℝ≥0∞))
            ∂𝒟[sampleList (Ans := Digest32) N_max]) =
          (∫⁻ ω : List Digest32,
            ((2 ^ listDupCount ω : Nat) : ℝ≥0∞) * (fieldPairs hOps.modLimbs ω : ℝ≥0∞)
            ∂𝒟[sampleList (Ans := Digest32) N_max]) / (2 ^ 256 : ℝ≥0∞) := by
        simp_rw [← mul_div_assoc, div_eq_mul_inv]
        exact MeasureTheory.lintegral_mul_const _ Measurable.of_discrete
      dsimp only [C_var]
      rw [hPull]
      refine ENNReal.div_le_div_right ?_ _
      have h13 := lintegral_two_pow_listDupCount_mul_fieldPairs_le hOps.modLimbs (FieldModel.modulus F)
        hMod hBound hUS
      simpa [Nat.cast_pow, Nat.cast_ofNat] using h13
    refine hSum.trans ?_
    calc (2 : ℝ≥0∞) * (Q + 1 : ℝ≥0∞) * C_const +
          (Q + 1 : ℝ≥0∞) * (∫⁻ ω, ((2 ^ listDupCount ω : Nat) : ℝ≥0∞) * C_var ω ∂𝒟[sampleList (Ans := Digest32) N_max])
        ≤ (2 : ℝ≥0∞) * (Q + 1 : ℝ≥0∞) * C_const + (Q + 1 : ℝ≥0∞) * ((13 : ℝ≥0∞) / (2 ^ 256 : ℝ≥0∞)) :=
          add_le_add le_rfl (mul_le_mul_of_nonneg_left hFP bot_le)
      _ = (((2 * idx.val + 2 * deg + 13 : Nat) : ℝ≥0∞) * (Q + 1 : ℝ≥0∞)) / (2 ^ 256 : ℝ≥0∞) +
          ((2 * deg : Nat) : ℝ≥0∞) * (Q + 1 : ℝ≥0∞) / ((FieldModel.modulus F - 1 : Nat) : ℝ≥0∞) := by
          dsimp only [C_const]
          rw [mul_add, mul_div_assoc', mul_div_assoc', mul_div_assoc']
          rw [add_right_comm, ← ENNReal.add_div]
          congr 1
          · congr 1; push_cast; ring
          · congr 1; push_cast; ring
  · -- Per-`(ch, pref)` active bound: `W ch pref ≤ C_const + C_var pref`
    intro ch pref hPrefLen hActive
    dsimp only [W]
    by_cases hHasBad : ∃ tail : List Digest32,
        BadEv (pref ++ tail) ∧ ∃ v, runView progDet (pref ++ tail) = some v ∧ okIdx ch v = true
    · rcases hHasBad with ⟨tail0, ⟨hNoF0, v0, hRun0, td0, hInc0, _⟩, v0', hRun0', hOk0'⟩
      have hvEq0 : v0' = v0 := Option.some.inj (hRun0'.symm.trans hRun0)
      subst hvEq0
      -- Extract `ch = td0.df.toStage4.slotsThroughC.take (idx + 1)` and `b = ch.getLastD 0 = slotsThroughC[idx]`
      have hOk0'' : listStrictlyInc (td0.df.toStage4.slotsThroughC.take (idx.val + 1)) = true ∧
          td0.df.toStage4.slotsThroughC.take (idx.val + 1) = ch := by
        simpa [okIdx, spartanOkPrefixIdx, spartanDecodeStage4, td0.hDecodeFull] using hOk0'
      have hLenC0 := decodedSpartan_slotsThroughC_length shape td0.df
      have hChLen : ch.length = idx.val + 1 := by
        rw [← hOk0''.2, List.length_take]; exact Nat.min_eq_left (by omega)
      have hbEq0 : td0.df.toStage4.slotsThroughC.getD idx.val 0 = ch.getLastD 0 := by
        have hSlot := spartanOkPrefixIdx_slot hOps.modLimbs hOps.ofCanonical hOps.fallbackZero hOps.fallbackOne shape idx ch v0' hOk0'
        simp only [spartanDecodeStage4, td0.hDecodeFull, Option.map_some, Option.bind_some, hOk0''.1, ↓reduceIte,
          Option.some.injEq] at hSlot
        exact hSlot
      set b := ch.getLastD 0
      -- `runFreezeState` on `pref` has `frozen = ∅` (from `hNoF0` via `runFreezeState_frozen_sub`!)
      have hPreFrozenEmpty : (runFreezeState hOps.modLimbs pref progDet {}).frozen = ∅ := by
        have hSub := runFreezeState_frozen_sub hOps.modLimbs pref tail0 progDet {}
        rw [hNoF0] at hSub
        exact Finset.subset_empty.mp hSub
      -- `runPrefix pref progDet` pauses at `q_b` with `!isExpandQuery q_b = true`
      have hDet0 := detEval_eq_runPrefix pref tail0 progDet ∅ (fun _ => none) #[] (Nat.zero_le _)
      cases hRP : runPrefix pref progDet ∅ (fun _ => none) #[] with
      | inl res =>
          rw [hRP] at hDet0
          have hbR := (td0.hRatchetBirth idx).2.1
          change td0.df.toStage4.slotsThroughC.getD idx.val 0 < (detEval (fun _ d => d) default (pref ++ tail0) progDet ∅ (fun _ => none) #[]).2.2.2.size at hbR
          have hLen0 := runPrefix_inl_realized_le pref progDet ∅ (fun _ => none) #[] (Nat.zero_le _) res hRP
          rw [hDet0, hbEq0] at hbR
          omega
      | inr st =>
          rcases st with ⟨q_b, k_b, cPre0, bPre0, rPre0⟩
          rw [hRP] at hDet0
          dsimp only at hDet0
          rcases hDet0 with ⟨hcq_none, hrSz, hDetEq0⟩
          have hinvPre0 : DetStateInv (pref ++ tail0) cPre0 bPre0 rPre0 := by
            have h0 := runPrefix_detStateInv pref tail0 progDet ∅ (fun _ => none) #[]
              (detStateInv_empty (pref ++ tail0)) (Nat.zero_le _)
            rw [hRP] at h0; exact h0
          have hBPre0Inj : ∀ q1 q2 p, bPre0 q1 = some p → bPre0 q2 = some p → q1 = q2 := by
            intro q1 q2 p h1 h2
            have hst0 := detEval_state_inv (pref ++ tail0) (liftM (Sha256ROSpec.query q_b) >>= k_b)
              cPre0 bPre0 rPre0 hinvPre0
            have hbF1 : (detEval (fun _ d => d) default (pref ++ tail0) progDet ∅ (fun _ => none) #[]).2.2.1 q1 = some p := by
              rw [hDetEq0]; exact hst0.2.2.1 q1 p h1
            have hbF2 : (detEval (fun _ d => d) default (pref ++ tail0) progDet ∅ (fun _ => none) #[]).2.2.1 q2 = some p := by
              rw [hDetEq0]; exact hst0.2.2.1 q2 p h2
            exact detEval_birth_unique_agree (fun _ d => d) default (pref ++ tail0) (pref ++ tail0) p
              (fun _ _ => rfl) progDet ∅ (fun _ => none) #[] (Nat.zero_le _)
              (fun _ _ h => by cases h) q1 q2 hbF1 hbF2
          have hNotExp : (!isExpandQuery q_b) = true := by
            have hbq : (detEval (fun _ d => d) default (pref ++ tail0) progDet ∅ (fun _ => none) #[]).2.2.1 q_b = some b := by
              rw [hDetEq0, detEval_query_bind, hcq_none]
              dsimp only
              have hst := detEval_state_inv (pref ++ tail0) (k_b ((pref ++ tail0).getD rPre0.size default))
                (cPre0.cacheQuery q_b ((pref ++ tail0).getD rPre0.size default))
                (Function.update bPre0 q_b (some rPre0.size))
                (rPre0.push ((pref ++ tail0).getD rPre0.size default))
                (detStateInv_step (pref ++ tail0) hinvPre0 hcq_none)
              have hrEq : rPre0.size = b := hrSz.trans hPrefLen
              rw [← hrEq]
              exact hst.2.2.1 q_b rPre0.size (by simp)
            have hbIdx := td0.hRatchetBirth idx
            have hbIdx1 := hbIdx.1
            rw [hbEq0] at hbIdx1
            have hqEq : q_b = td0.ratchetQs.getD idx.val ByteArray.empty :=
              detEval_birth_unique_agree (fun _ d => d) default (pref ++ tail0) (pref ++ tail0) b
                (fun _ _ => rfl) progDet ∅ (fun _ => none) #[] (Nat.zero_le _)
                (fun _ _ h => by cases h) _ _ hbq hbIdx1
            rw [hqEq]; exact hbIdx.2.2
          -- Cache alignment between `runFreezeState` and `runPrefix`: `(runFreezeState ...).cache = cPre0`
          have hFreezeCache : (runFreezeState hOps.modLimbs pref progDet {}).cache = cPre0 := by
            have hEq := runFreezeState_cache_eq_runPrefix hOps.modLimbs pref progDet {} (fun _ => none)
            rw [hRP] at hEq; exact hEq
          have hFreezeWF : Freeze512WF hOps.modLimbs (runFreezeState hOps.modLimbs pref progDet {}) :=
            runFreezeState_wf hOps.modLimbs pref progDet {} (freeze512WF_empty hOps.modLimbs)
          -- Reduce to `(simulateQ randomOracle oaRest).run cPre0` on a monotone event `E_oc`!
          let oaRest := liftM (Sha256ROSpec.query q_b) >>= k_b
          have hrb := runPrefix_bound pref progDet N_max hQG ∅ (fun _ => none) #[]
          rw [hRP] at hrb
          have hrem : oaRest.IsTotalQueryBound (N_max - b) := by
            have := hrb.1
            simp only [Array.size_empty, Nat.sub_zero, hrSz, hPrefLen] at this
            exact this
          let E_oc : Option (RelInst × (F × Array F × RelaxedR1CSSNARK Unit F) × List ByteArray) ×
              Sha256ROSpec.QueryCache → Prop := fun p =>
            ∃ d_b : Digest32,
              p.2 q_b = some d_b ∧
              spartanAncDecided hOps.modLimbs shape.numRoundsX ch pref p.2 ∧
              spartanSeedDecided hOps.modLimbs false p.2 d_b = true ∧
              spartanDecodeSeed hOps.modLimbs hOps.ofCanonical hOps.fallbackZero false p.2 d_b ∈ T ch pref p.2
          have hEocMono : ∀ (x : Option (RelInst × (F × Array F × RelaxedR1CSSNARK Unit F) × List ByteArray))
              (c1 c2 : Sha256ROSpec.QueryCache),
              (∀ q v, c1 q = some v → c2 q = some v) → E_oc (x, c1) → E_oc (x, c2) := by
            intro x c1 c2 hext ⟨d_b, hqb, hAncD, hDecB, hInT⟩
            refine ⟨d_b, hext q_b d_b hqb,
              spartanAncDecided_mono hOps.modLimbs hOps.ofCanonical hOps.fallbackZero hext hAncD,
              spartanSeedDecided_mono hOps.modLimbs false c1 c2 hext d_b hDecB, ?_⟩
            rw [spartanSeedDecided_decode_ext hOps.modLimbs hOps.ofCanonical hOps.fallbackZero false c1 c2 hext d_b hDecB,
              hTdecExt ch pref c1 c2 hAncD hext]
            exact hInT
          have hStepToOC : Pr{let tail ← sampleList (Ans := Digest32) (N_max - b)}[
                BadEv (pref ++ tail) ∧ ∃ v, runView progDet (pref ++ tail) = some v ∧ okIdx ch v = true] ≤
              Pr{let tail ← sampleList (Ans := Digest32) (N_max - b)}[
                let res := detEval (fun _ d => d) default (pref ++ tail) progDet ∅ (fun _ => none) #[]
                E_oc (res.1, res.2.1)] := by
            refine prEvent_mono _ _ _ fun tail ⟨⟨_, v, hRun, td, hIncT, hInT⟩, v', hRun', hOk'⟩ => ?_
            have hvEq : v' = v := Option.some.inj (hRun'.symm.trans hRun)
            subst hvEq
            have hOk'' : td.df.toStage4.slotsThroughC.take (idx.val + 1) = ch := by
              have h1 : listStrictlyInc (td.df.toStage4.slotsThroughC.take (idx.val + 1)) = true ∧
                  td.df.toStage4.slotsThroughC.take (idx.val + 1) = ch := by
                simpa [okIdx, spartanOkPrefixIdx, spartanDecodeStage4, td.hDecodeFull] using hOk'
              exact h1.2
            have hbEq : td.df.toStage4.slotsThroughC.getD idx.val 0 = b := by
              have hSlot := spartanOkPrefixIdx_slot hOps.modLimbs hOps.ofCanonical hOps.fallbackZero hOps.fallbackOne shape idx ch v' hOk'
              simp only [spartanDecodeStage4, td.hDecodeFull, Option.map_some, Option.bind_some, hIncT, ↓reduceIte,
                Option.some.injEq] at hSlot
              exact hSlot
            have hTake : (pref ++ tail).take b = pref := by rw [← hPrefLen, List.take_left]
            have hDetT := detEval_eq_runPrefix pref tail progDet ∅ (fun _ => none) #[] (Nat.zero_le _)
            rw [hRP] at hDetT
            dsimp only at hDetT
            rcases hDetT with ⟨_, hrSzT, hDetEqT⟩
            have hinvPre : DetStateInv (pref ++ tail) cPre0 bPre0 rPre0 := by
              have h0 := runPrefix_detStateInv pref tail progDet ∅ (fun _ => none) #[]
                (detStateInv_empty (pref ++ tail)) (Nat.zero_le _)
              rw [hRP] at h0; exact h0
            have hstF := detEval_state_inv (pref ++ tail) (k_b ((pref ++ tail).getD rPre0.size default))
              (cPre0.cacheQuery q_b ((pref ++ tail).getD rPre0.size default))
              (Function.update bPre0 q_b (some rPre0.size))
              (rPre0.push ((pref ++ tail).getD rPre0.size default))
              (detStateInv_step (pref ++ tail) hinvPre hcq_none)
            set d_b := (pref ++ tail).getD b default
            have hdEq : (pref ++ tail).getD rPre0.size default = d_b := by
              dsimp only [d_b]; rw [hrSzT, hPrefLen]
            have hqCached : (detEval (fun _ d => d) default (pref ++ tail) progDet ∅ (fun _ => none) #[]).2.1 q_b = some d_b := by
              rw [hDetEqT, detEval_query_bind, hcq_none]; dsimp only
              rw [hdEq] at hstF ⊢
              exact hstF.2.2.2 q_b d_b (by simp)
            have hDecB := spartan_trace_decided_at_idx td idx hidx1 hidxHi
            rw [hbEq] at hDecB
            have hLenCT := decodedSpartan_slotsThroughC_length shape td.df
            have hChGetLt : ∀ m, m < idx.val →
                ch.getD m 0 = td.df.toStage4.slotsThroughC.getD m 0 ∧ ch.getD m 0 < b := fun m hm => by
              have hEqM : ch.getD m 0 = td.df.toStage4.slotsThroughC.getD m 0 := by
                rw [← hOk'', List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
                  List.getElem?_take_of_lt (by omega)]
              have hLtM := listStrictlyInc_take_getD_lt _ (hLenCT.symm ▸ idx.isLt) hIncT hm
              rw [hbEq] at hLtM
              exact ⟨hEqM, hEqM.symm ▸ hLtM⟩
            have hAncDec : spartanAncDecided hOps.modLimbs shape.numRoundsX ch pref
                (detEval (fun _ d => d) default (pref ++ tail) progDet ∅ (fun _ => none) #[]).2.1 := by
              refine ⟨?_, fun m hm1 hm2 => ?_⟩
              · obtain ⟨hEq0, hLt0⟩ := hChGetLt 0 (by omega)
                have hRoot0 : ch.getD 0 0 = td.df.rootSlot := hEq0.trans (decodedSpartan_slotsThroughC_getD_key td.df).1
                have hGet0 : pref.getD (ch.getD 0 0) default = (pref ++ tail).getD td.df.rootSlot default := by
                  rw [← hRoot0, list_getD_append_left pref tail _ default (by omega)]
                rw [hGet0]
                exact td.hEvalTau.2.1
              · obtain ⟨hEqM, hLtM⟩ := hChGetLt m (by omega)
                have hGetM : pref.getD (ch.getD m 0) default =
                    (pref ++ tail).getD (td.df.toStage4.slotsThroughC.getD m 0) default := by
                  rw [← hEqM, list_getD_append_left pref tail _ default (by omega)]
                rw [hGetM]
                have hmLtIdx : m < idx.val := by rw [hChLen] at hm2; omega
                exact spartan_trace_decided_at_idx td ⟨m, lt_trans hmLtIdx idx.isLt⟩ hm1 (by dsimp only; omega)
            refine ⟨d_b, hqCached, hAncDec, hDecB, ?_⟩
            dsimp only at hInT
            rwa [hOk'', hbEq, hTake] at hInT
          refine hStepToOC.trans ?_
          have hToRO : Pr{let tail ← sampleList (Ans := Digest32) (N_max - b)}[
                let res := detEval (fun _ d => d) default (pref ++ tail) progDet ∅ (fun _ => none) #[]
                E_oc (res.1, res.2.1)] =
              Pr{let p ← (simulateQ Sha256ROSpec.randomOracle oaRest).run cPre0}[E_oc p] := by
            have hcongr : ∀ tail : List Digest32,
                let res := detEval (fun _ d => d) default (pref ++ tail) progDet ∅ (fun _ => none) #[]
                (res.1, res.2.1) =
                let res' := detEval (fun _ d => d) default (pref ++ tail) oaRest cPre0 bPre0 rPre0
                (res'.1, res'.2.1) := fun tail => by
              have heq := detEval_eq_runPrefix pref tail progDet ∅ (fun _ => none) #[] (Nat.zero_le _)
              rw [hRP] at heq; rw [heq.2.2]
            have h1 : Pr{let tail ← sampleList (Ans := Digest32) (N_max - b)}[
                  let res := detEval (fun _ d => d) default (pref ++ tail) progDet ∅ (fun _ => none) #[]
                  E_oc (res.1, res.2.1)] =
                Pr{let p ← ((fun tail =>
                  let res' := detEval (fun _ d => d) default (pref ++ tail) oaRest cPre0 bPre0 rPre0
                  (res'.1, res'.2.1)) <$> sampleList (Ans := Digest32) (N_max - b))}[E_oc p] := by
              rw [prEvent_map]
              exact le_antisymm
                (prEvent_mono _ _ _ fun tail h => by simpa [hcongr tail] using h)
                (prEvent_mono _ _ _ fun tail h => by simpa [hcongr tail] using h)
            rw [h1]
            exact (detEval_sampleList_evalDistEq_randomOracle oaRest (N_max - b) hrem pref cPre0 bPre0 rPre0 hrSz).prEvent_eq _
          rw [hToRO]
          -- Pre-sample `ancUnq` (all unqueried ancestor expand keys) BEFORE running `oaRest`!
          let : MeasurableSpace (Option (RelInst × (F × Array F × RelaxedR1CSSNARK Unit F) × List ByteArray) × Sha256ROSpec.QueryCache) := ⊤
          let : MeasurableSpace Sha256ROSpec.QueryCache := ⊤
          let : MeasurableSpace Digest32 := ⊤
          let : MeasurableSpace (Sha256ROSpec.Range q_b) := ⊤
          let ancKeys := spartanAncExpandKeys shape.numRoundsX ch pref
          let ancUnq := ancKeys.filter (fun q => cPre0 q == none)
          have hAncNd : ancUnq.Nodup := (List.nodup_dedup _).filter _
          have hAncNone : ∀ q ∈ ancUnq, cPre0 q = none := fun q hq => by
            simpa using (List.mem_filter.mp hq).2
          have hqbNotAnc : q_b ∉ ancUnq := fun hmem => by
            have hExp := (spartanAncExpandKeys_isExpand_and_seed shape.numRoundsX ch pref (by omega)
              (List.mem_filter.mp hmem).1).1
            simp [hExp] at hNotExp
          -- Step 1: extend `p.2` via `fillMissingCache ancUnq p.2` (preserves `E_oc` via `hEocMono`)
          have hFillAnc : Pr{let p ← (simulateQ Sha256ROSpec.randomOracle oaRest).run cPre0}[E_oc p] ≤
              Pr{let p ← ((simulateQ Sha256ROSpec.randomOracle oaRest).run cPre0 >>=
                fun p => fillMissingCache ancUnq p.2 >>= fun cFull => pure (p.1, cFull))}[E_oc p] := by
            rw [prEvent_bind_eq_lintegral_of_discrete, prEvent_eq_evalDist_of_discrete,
              ← MeasureTheory.lintegral_indicator_one MeasurableSet.of_discrete]
            refine MeasureTheory.lintegral_mono fun p => ?_
            by_cases hEp : E_oc p
            · simp only [Set.mem_ofPred_eq, hEp, Set.indicator_of_mem, Pi.one_apply]
              rw [prEvent_bind_eq_lintegral_of_discrete]
              have h1 : ∀ cFull ∈ support (fillMissingCache ancUnq p.2),
                  Pr{let y ← (pure (p.1, cFull) : ProbComp (_ × Sha256ROSpec.QueryCache))}[E_oc y] = 1 := fun cFull hcFull => by
                rw [prEvent_pure]
                have hEc := hEocMono p.1 p.2 cFull (fillMissingCache_preserves_cached ancUnq p.2 cFull hcFull) hEp
                simp only [hEc, ↓reduceIte]
              rw [MeasureTheory.lintegral_congr_ae
                (evalDist.ae_of_forall_mem_support _ _ MeasurableSet.of_discrete h1),
                MeasureTheory.lintegral_const, MeasureTheory.measure_univ, one_mul]
            · simp [Set.indicator, hEp]
          have hSwapAnc := (presampleCache_evalDistEq oaRest ancUnq cPre0 hAncNd hAncNone).prEvent_eq E_oc
          refine hFillAnc.trans ?_
          rw [← hSwapAnc, prEvent_bind_eq_lintegral_of_discrete]
          -- Step 2: fix any `cAnc ∈ support (presampleCache ancUnq cPre0)`, fixing `T0 := T ch pref cAnc`!
          have hPerAnc : ∀ cAnc ∈ support (presampleCache ancUnq cPre0),
              Pr{let p ← (simulateQ Sha256ROSpec.randomOracle oaRest).run cAnc}[E_oc p] ≤ C_const + C_var pref := by
            intro cAnc hcAnc
            obtain ⟨hAncExt, hAncOut, hAncIn⟩ := presampleCache_preserves_and_caches ancUnq cPre0 cAnc hAncNd hAncNone hcAnc
            have hAncQb : cAnc q_b = none := by rw [hAncOut q_b hqbNotAnc, hcq_none]
            have hAncAllCached : ∀ q ∈ ancKeys, ∃ d, cAnc q = some d := fun q hq => by
              cases h0 : cPre0 q with
              | some d => exact ⟨d, hAncExt q d h0⟩
              | none => exact hAncIn q (List.mem_filter.mpr ⟨hq, by simp [h0]⟩)
            set T0 := T ch pref cAnc
            have hT0Card : T0.card ≤ deg := hTcard ch pref cAnc
            -- Unfold `oaRest = liftM (query q_b) >>= k_b` at `cAnc`
            dsimp only [oaRest]
            rw [simulateQ_bind, simulateQ_spec_query, StateT.run_bind, randomOracle.run_eq, hAncQb]
            simp only [bind_assoc, pure_bind]
            rw [prEvent_bind_eq_lintegral_of_discrete]
            set BadSeeds : Finset Digest32 :=
              spartanAncSeeds ch pref ∪ spartanHitSeeds hOps.modLimbs hOps.ofCanonical bPre0 pref T0
            -- Pointwise bound over `d_b : Digest32`: Case A (`d_b ∈ BadSeeds`) vs Case B (`d_b ∉ BadSeeds`)!
            have hPerDb : ∀ d_b : Digest32,
                Pr{let p ← (simulateQ Sha256ROSpec.randomOracle (k_b d_b)).run (cAnc.cacheQuery q_b d_b)}[E_oc p] ≤
                  Set.indicator (BadSeeds : Set Digest32) 1 d_b +
                  (deg : ℝ≥0∞) / ((FieldModel.modulus F - 1 : Nat) : ℝ≥0∞) := fun d_b => by
              by_cases hBad : d_b ∈ BadSeeds
              · simp only [Finset.mem_coe, hBad, Set.indicator_of_mem, Pi.one_apply]
                exact (prEvent_le_one _).trans le_self_add
              · simp only [Finset.mem_coe, hBad, not_false_eq_true, Set.indicator_of_notMem, zero_add]
                have hNotAncS : d_b ∉ spartanAncSeeds ch pref := fun h => hBad (Finset.mem_union_left _ h)
                have hNotHitS : d_b ∉ spartanHitSeeds hOps.modLimbs hOps.ofCanonical bPre0 pref T0 :=
                  fun h => hBad (Finset.mem_union_right _ h)
                set c1 := cAnc.cacheQuery q_b d_b
                -- `c1` agrees with `cPre0` on ALL of `spartanExpandKeys d_b`!
                have hc1EqPre : ∀ q ∈ spartanExpandKeys d_b, c1 q = cPre0 q := fun q hq => by
                  simp only [spartanExpandKeys, List.mem_map, List.mem_range] at hq
                  rcases hq with ⟨i, _, rfl⟩
                  have hneQb : encodeExpandQueryBytes transcriptExpandDomainTag d_b i.toUInt64 ≠ q_b := fun heq => by
                    have hExp := isExpandQuery_encodeExpandQueryBytes d_b i.toUInt64
                    rw [heq] at hExp; simp [hExp] at hNotExp
                  have hNotAncQ : encodeExpandQueryBytes transcriptExpandDomainTag d_b i.toUInt64 ∉ ancUnq := fun hm => by
                    obtain ⟨_, s', hs', ctr', hEqQ⟩ := spartanAncExpandKeys_isExpand_and_seed shape.numRoundsX ch pref
                      (by omega) (List.mem_filter.mp hm).1
                    have hse := congrArg expandSeedOf hEqQ
                    rw [expandSeedOf_encodeExpandQueryBytes, expandSeedOf_encodeExpandQueryBytes] at hse
                    have hsEq : d_b = s' := (Prod.mk.inj (Option.some.inj hse)).1
                    exact hNotAncS (hsEq ▸ hs')
                  rw [QueryCache.cacheQuery_of_ne _ _ hneQb, hAncOut _ hNotAncQ]
                -- Monotone event `E_b` on `(simulateQ (k_b d_b)).run c1`
                let E_b : Option (RelInst × (F × Array F × RelaxedR1CSSNARK Unit F) × List ByteArray) ×
                    Sha256ROSpec.QueryCache → Prop := fun p =>
                  spartanSeedDecided hOps.modLimbs false p.2 d_b = true ∧
                  spartanDecodeSeed hOps.modLimbs hOps.ofCanonical hOps.fallbackZero false p.2 d_b ∈ T0
                have hEocToEb : Pr{let p ← (simulateQ Sha256ROSpec.randomOracle (k_b d_b)).run c1}[E_oc p] ≤
                    Pr{let p ← (simulateQ Sha256ROSpec.randomOracle (k_b d_b)).run c1}[E_b p] := by
                  rw [prEvent_eq_evalDist_of_discrete, prEvent_eq_evalDist_of_discrete,
                    ← MeasureTheory.lintegral_indicator_one MeasurableSet.of_discrete,
                    ← MeasureTheory.lintegral_indicator_one MeasurableSet.of_discrete]
                  refine MeasureTheory.lintegral_mono_ae
                    (evalDist.ae_of_forall_mem_support _ _ MeasurableSet.of_discrete fun p hp => ?_)
                  by_cases hE : E_oc p
                  · rcases hE with ⟨d', hd', _, hDec', hInT'⟩
                    have hq1 : p.2 q_b = some d_b :=
                      simulateQ_randomOracle_preserves_cached (k_b d_b) c1 p hp q_b d_b (by simp [c1])
                    have hdEq : d' = d_b := Option.some.inj (hd'.symm.trans hq1)
                    subst hdEq
                    have hTEq : T ch pref p.2 = T0 := by
                      refine hTinv ch pref p.2 cAnc fun q hq => ?_
                      obtain ⟨dA, hdA⟩ := hAncAllCached q hq
                      have hneQb' : q ≠ q_b := fun heq => by
                        have hExp := (spartanAncExpandKeys_isExpand_and_seed shape.numRoundsX ch pref (by omega) hq).1
                        rw [heq] at hExp; simp [hExp] at hNotExp
                      rw [hdA]
                      exact simulateQ_randomOracle_preserves_cached (k_b d') c1 p hp q dA
                        (by rw [QueryCache.cacheQuery_of_ne _ _ hneQb']; exact hdA)
                    rw [hTEq] at hInT'
                    simp only [Set.mem_ofPred_eq, E_b, hDec', hInT', and_self, Set.indicator_of_mem, Pi.one_apply]
                    exact Set.indicator_apply_le' (fun _ => le_rfl) (fun _ => bot_le)
                  · simp [Set.indicator, hE]
                -- Pre-sample `dbUnq := (spartanExpandKeys d_b).filter (c1 · == none)`!
                have hExpNd : (spartanExpandKeys d_b).Nodup := by
                  have hEq : spartanExpandKeys d_b = expandKeysRange d_b 0 transcriptSqueezeMaxAttempts := by
                    dsimp only [spartanExpandKeys, expandKeysRange]
                    refine List.map_congr_left fun i _ => by rw [UInt64.zero_add]
                  rw [hEq]
                  have h1 : (0 : UInt64).toNat = 0 := rfl
                  have h2 : transcriptSqueezeMaxAttempts = 1024 := rfl
                  have h3 : UInt64.size = 2 ^ 64 := rfl
                  exact expandKeysRange_nodup d_b 0 transcriptSqueezeMaxAttempts (by rw [h1, h2, h3]; norm_num)
                let dbUnq := (spartanExpandKeys d_b).filter (fun q => c1 q == none)
                have hDbNd : dbUnq.Nodup := hExpNd.filter _
                have hDbNone : ∀ q ∈ dbUnq, c1 q = none := fun q hq => by
                  simpa using (List.mem_filter.mp hq).2
                have hFillDb : Pr{let p ← (simulateQ Sha256ROSpec.randomOracle (k_b d_b)).run c1}[E_b p] ≤
                    Pr{let p ← ((simulateQ Sha256ROSpec.randomOracle (k_b d_b)).run c1 >>=
                      fun p => fillMissingCache dbUnq p.2 >>= fun cFull => pure (p.1, cFull))}[E_b p] := by
                  rw [prEvent_bind_eq_lintegral_of_discrete, prEvent_eq_evalDist_of_discrete,
                    ← MeasureTheory.lintegral_indicator_one MeasurableSet.of_discrete]
                  refine MeasureTheory.lintegral_mono fun p => ?_
                  by_cases hEp : E_b p
                  · simp only [Set.mem_ofPred_eq, hEp, Set.indicator_of_mem, Pi.one_apply]
                    rw [prEvent_bind_eq_lintegral_of_discrete]
                    have h1 : ∀ cFull ∈ support (fillMissingCache dbUnq p.2),
                        Pr{let y ← (pure (p.1, cFull) : ProbComp (_ × Sha256ROSpec.QueryCache))}[E_b y] = 1 := fun cFull hcFull => by
                      rw [prEvent_pure]
                      have hext := fillMissingCache_preserves_cached dbUnq p.2 cFull hcFull
                      have hEc : E_b (p.1, cFull) :=
                        ⟨spartanSeedDecided_mono hOps.modLimbs false p.2 cFull hext d_b hEp.1,
                         by rw [spartanSeedDecided_decode_ext hOps.modLimbs hOps.ofCanonical hOps.fallbackZero false p.2 cFull hext d_b hEp.1]; exact hEp.2⟩
                      simp only [hEc, ↓reduceIte]
                    rw [MeasureTheory.lintegral_congr_ae
                      (evalDist.ae_of_forall_mem_support _ _ MeasurableSet.of_discrete h1),
                      MeasureTheory.lintegral_const, MeasureTheory.measure_univ, one_mul]
                  · simp [Set.indicator, hEp]
                have hSwapDb := (presampleCache_evalDistEq (k_b d_b) dbUnq c1 hDbNd hDbNone).prEvent_eq E_b
                have hPresampDbLe : Pr{let p ← (presampleCache dbUnq c1 >>= fun cPre =>
                      (simulateQ Sha256ROSpec.randomOracle (k_b d_b)).run cPre)}[E_b p] ≤
                    Pr{let cPre ← presampleCache dbUnq c1}[
                      spartanDecodeSeed hOps.modLimbs hOps.ofCanonical hOps.fallbackZero false cPre d_b ∈ T0] := by
                  rw [prEvent_bind_eq_lintegral_of_discrete, prEvent_eq_evalDist_of_discrete,
                    ← MeasureTheory.lintegral_indicator_one MeasurableSet.of_discrete]
                  refine MeasureTheory.lintegral_mono_ae
                    (evalDist.ae_of_forall_mem_support _ _ MeasurableSet.of_discrete fun cPre hcPre => ?_)
                  obtain ⟨hDbExt, _, hDbIn⟩ := presampleCache_preserves_and_caches dbUnq c1 cPre hDbNd hDbNone hcPre
                  by_cases hMemC : spartanDecodeSeed hOps.modLimbs hOps.ofCanonical hOps.fallbackZero false cPre d_b ∈ T0
                  · simp only [Set.mem_ofPred_eq, hMemC, Set.indicator_of_mem, Pi.one_apply]
                    exact prEvent_le_one _
                  · simp only [Set.mem_ofPred_eq, hMemC, not_false_eq_true, Set.indicator_of_notMem, nonpos_iff_eq_zero]
                    rw [prEvent_eq_evalDist_of_discrete, ← MeasureTheory.lintegral_indicator_one MeasurableSet.of_discrete,
                      MeasureTheory.lintegral_eq_zero_iff Measurable.of_discrete]
                    refine evalDist.ae_of_forall_mem_support _ _ MeasurableSet.of_discrete fun p hp => ?_
                    have hAgreeDb : ∀ q ∈ spartanExpandKeys d_b, p.2 q = cPre q := fun q hq => by
                      cases h0 : c1 q with
                      | some d =>
                          have hc := hDbExt q d h0
                          rw [hc]; exact simulateQ_randomOracle_preserves_cached (k_b d_b) cPre p hp q d hc
                      | none =>
                          obtain ⟨d, hd⟩ := hDbIn q (List.mem_filter.mpr ⟨hq, by simp [h0]⟩)
                          rw [hd]; exact simulateQ_randomOracle_preserves_cached (k_b d_b) cPre p hp q d hd
                    have hDecEq : spartanDecodeSeed hOps.modLimbs hOps.ofCanonical hOps.fallbackZero false p.2 d_b =
                        spartanDecodeSeed hOps.modLimbs hOps.ofCanonical hOps.fallbackZero false cPre d_b := by
                      dsimp only [spartanDecodeSeed]
                      have hMap : (spartanExpandKeys d_b).map (fun q => (p.2 q).getD default) =
                          (spartanExpandKeys d_b).map (fun q => (cPre q).getD default) :=
                        List.map_congr_left fun q hq => by rw [hAgreeDb q hq]
                      rw [hMap]
                    have hNotEb : ¬ E_b p := fun hEp => hMemC (hDecEq ▸ hEp.2)
                    simp [Set.indicator, hNotEb]
                -- Convert `presampleCache dbUnq c1` to `sampleList dbUnq.length` and split Subcase B1 vs B2!
                have hNotT0 : ∀ q ∈ spartanExpandKeys d_b, ∀ d, c1 q = some d →
                    digestAccepted hOps.modLimbs false d = true → digestToField hOps.ofCanonical d ∉ T0 := by
                  intro q hq d hcd hacc hmemT
                  rw [hc1EqPre q hq] at hcd
                  simp only [spartanExpandKeys, List.mem_map, List.mem_range] at hq
                  rcases hq with ⟨i, hi, rfl⟩
                  exact hNotHitS (mem_spartanHitSeeds_of_cached hOps.modLimbs hOps.ofCanonical
                    pref tail0 cPre0 bPre0 rPre0 hinvPre0 hrSz hBPre0Inj T0 d_b d i hi hcd hacc hmemT)
                have hSampleDb : Pr{let cPre ← presampleCache dbUnq c1}[
                      spartanDecodeSeed hOps.modLimbs hOps.ofCanonical hOps.fallbackZero false cPre d_b ∈ T0] ≤
                    (deg : ℝ≥0∞) / ((FieldModel.modulus F - 1 : Nat) : ℝ≥0∞) := by
                  rw [presampleCache_eq_sampleList]
                  have hMapEq : Pr{let cPre ← (sampleList (Ans := Digest32) dbUnq.length >>= fun vals =>
                        pure (applyKeyVals dbUnq vals c1))}[
                        spartanDecodeSeed hOps.modLimbs hOps.ofCanonical hOps.fallbackZero false cPre d_b ∈ T0] =
                      Pr{let vals ← sampleList (Ans := Digest32) dbUnq.length}[
                        spartanDecodeSeed hOps.modLimbs hOps.ofCanonical hOps.fallbackZero false
                          (applyKeyVals dbUnq vals c1) d_b ∈ T0] := by
                    have hm : (sampleList (Ans := Digest32) dbUnq.length >>= fun vals => pure (applyKeyVals dbUnq vals c1)) =
                        ((fun vals => applyKeyVals dbUnq vals c1) <$> sampleList (Ans := Digest32) dbUnq.length) := by
                      rw [map_eq_bind_pure_comp]; rfl
                    rw [hm, prEvent_map]
                  rw [hMapEq]
                  by_cases hHasAcc : ∃ q ∈ spartanExpandKeys d_b, ∃ d, c1 q = some d ∧ digestAccepted hOps.modLimbs false d = true
                  · -- Subcase B1: `c1` has an accepted key of `d_b` (outside `T0`) -> no fallback possible!
                    have hToFirst : Pr{let vals ← sampleList (Ans := Digest32) dbUnq.length}[
                          spartanDecodeSeed hOps.modLimbs hOps.ofCanonical hOps.fallbackZero false
                            (applyKeyVals dbUnq vals c1) d_b ∈ T0] ≤
                        Pr{let vals ← sampleList (Ans := Digest32) dbUnq.length}[
                          ∃ d, firstAcceptedDigest hOps.modLimbs false vals = some d ∧ digestToField hOps.ofCanonical d ∈ T0] := by
                      rw [prEvent_eq_evalDist_of_discrete, prEvent_eq_evalDist_of_discrete,
                        ← MeasureTheory.lintegral_indicator_one MeasurableSet.of_discrete,
                        ← MeasureTheory.lintegral_indicator_one MeasurableSet.of_discrete]
                      refine MeasureTheory.lintegral_mono_ae
                        (evalDist.ae_of_forall_mem_support _ _ MeasurableSet.of_discrete fun vals hvals => ?_)
                      have hLenV := length_of_mem_support_sampleList dbUnq.length vals hvals
                      by_cases hIn : spartanDecodeSeed hOps.modLimbs hOps.ofCanonical hOps.fallbackZero false
                          (applyKeyVals dbUnq vals c1) d_b ∈ T0
                      · have hFlt := (spartanDecodeSeed_applyKeyVals_of_filter hOps.modLimbs hOps.ofCanonical
                          hOps.fallbackZero T0 (spartanExpandKeys d_b) dbUnq c1 vals rfl hExpNd hLenV hNotT0).1
                        have hIn' : (match firstAcceptedDigest hOps.modLimbs false
                            ((spartanExpandKeys d_b).map fun q => ((applyKeyVals dbUnq vals c1) q).getD default) with
                            | some d => digestToField hOps.ofCanonical d
                            | none => hOps.fallbackZero) ∈ T0 := by
                          unfold spartanDecodeSeed at hIn
                          cases hfd : firstAcceptedDigest hOps.modLimbs false
                            ((spartanExpandKeys d_b).map fun q => ((applyKeyVals dbUnq vals c1) q).getD default) <;>
                            simpa [hfd] using hIn
                        have hEx := hFlt hHasAcc hIn'
                        simp only [Set.mem_ofPred_eq, hIn, hEx, Set.indicator_of_mem, Pi.one_apply, le_refl]
                      · simp [Set.indicator, hIn]
                    refine hToFirst.trans ?_
                    rw [prEvent_firstAcceptedDigest_pred_eq hOps.modLimbs (FieldModel.modulus F) hMod hBound
                      (by omega) false (fun d => digestToField hOps.ofCanonical d ∈ T0) dbUnq.length]
                    have h1 : Pr{let xs ← sampleList (Ans := Digest32) dbUnq.length}[
                        (firstAcceptedDigest hOps.modLimbs false xs).isSome] ≤ 1 := prEvent_le_one _
                    have h2 : Pr{let d ← sampleAcceptedDigestProb false (FieldModel.modulus F)}[
                        digestToField hOps.ofCanonical d ∈ T0] ≤ (deg : ℝ≥0∞) / (FieldModel.modulus F : ℝ≥0∞) := by
                      have hB := prEvent_sampleAcceptedDigestProb_fieldPred_le hOps.ofCanonical hOps.ofCanonical_eq
                        hBound (by omega) false (· ∈ T0) deg (by
                          have hSub : (Finset.univ.filter fun x : F => (false = true → x ≠ 0) ∧ x ∈ T0) ⊆ T0 :=
                            fun x hx => (Finset.mem_filter.mp hx).2.2
                          convert (Finset.card_le_card hSub).trans hT0Card)
                      simpa using hB
                    calc _ ≤ 1 * ((deg : ℝ≥0∞) / (FieldModel.modulus F : ℝ≥0∞)) := mul_le_mul' h1 h2
                      _ = (deg : ℝ≥0∞) / (FieldModel.modulus F : ℝ≥0∞) := one_mul _
                      _ ≤ (deg : ℝ≥0∞) / ((FieldModel.modulus F - 1 : Nat) : ℝ≥0∞) :=
                          ENNReal.div_le_div_left (by exact_mod_cast (by omega : FieldModel.modulus F - 1 ≤ FieldModel.modulus F)) _
                  · -- Subcase B2: `cPre0` has NO accepted key of `d_b` -> `513 ≤ dbUnq.length` by `unqueried_spartanExpandKeys_ge_513`!
                    have hAllFalse : ∀ q ∈ spartanExpandKeys d_b, ∀ d, c1 q = some d →
                        digestAccepted hOps.modLimbs false d = false := fun q hq d hcd => by
                      cases hacc : digestAccepted hOps.modLimbs false d
                      · rfl
                      · exact absurd ⟨q, hq, d, hcd, hacc⟩ hHasAcc
                    have hLen513 : 513 ≤ dbUnq.length := by
                      have hDbEqPre : dbUnq = (spartanExpandKeys d_b).filter
                          (fun q => (runFreezeState hOps.modLimbs pref progDet {}).cache q == none) := by
                        dsimp only [dbUnq]; rw [hFreezeCache]
                        exact List.filter_congr fun q hq => by rw [hc1EqPre q hq]
                      rw [hDbEqPre]
                      refine unqueried_spartanExpandKeys_ge_513 hOps.modLimbs _ hFreezeWF hPreFrozenEmpty d_b fun i hi d hcd => ?_
                      rw [hFreezeCache] at hcd
                      have hMemQ : encodeExpandQueryBytes transcriptExpandDomainTag d_b i.toUInt64 ∈ spartanExpandKeys d_b :=
                        List.mem_map.mpr ⟨i, List.mem_range.mpr hi, rfl⟩
                      exact hAllFalse _ hMemQ d (by rwa [hc1EqPre _ hMemQ])
                    have hEqDirect : Pr{let vals ← sampleList (Ans := Digest32) dbUnq.length}[
                          spartanDecodeSeed hOps.modLimbs hOps.ofCanonical hOps.fallbackZero false
                            (applyKeyVals dbUnq vals c1) d_b ∈ T0] =
                        Pr{let vals ← sampleList (Ans := Digest32) dbUnq.length}[
                          (match firstAcceptedDigest hOps.modLimbs false vals with
                           | some d => digestToField hOps.ofCanonical d
                           | none => hOps.fallbackZero) ∈ T0] := by
                      rw [prEvent_eq_evalDist_of_discrete, prEvent_eq_evalDist_of_discrete,
                        ← MeasureTheory.lintegral_indicator_one MeasurableSet.of_discrete,
                        ← MeasureTheory.lintegral_indicator_one MeasurableSet.of_discrete]
                      refine MeasureTheory.lintegral_congr_ae
                        (evalDist.ae_of_forall_mem_support _ _ MeasurableSet.of_discrete fun vals hvals => ?_)
                      have hLenV := length_of_mem_support_sampleList dbUnq.length vals hvals
                      have hEqF := (spartanDecodeSeed_applyKeyVals_of_filter hOps.modLimbs hOps.ofCanonical
                          hOps.fallbackZero T0 (spartanExpandKeys d_b) dbUnq c1 vals rfl hExpNd hLenV hNotT0).2 hAllFalse
                      have hEqVal : spartanDecodeSeed hOps.modLimbs hOps.ofCanonical hOps.fallbackZero false
                          (applyKeyVals dbUnq vals c1) d_b =
                          (match firstAcceptedDigest hOps.modLimbs false vals with
                           | some d => digestToField hOps.ofCanonical d
                           | none => hOps.fallbackZero) := by
                        unfold spartanDecodeSeed
                        rw [hEqF]
                      by_cases hMem : spartanDecodeSeed hOps.modLimbs hOps.ofCanonical hOps.fallbackZero false
                          (applyKeyVals dbUnq vals c1) d_b ∈ T0
                      · have hMem2 : (match firstAcceptedDigest hOps.modLimbs false vals with
                            | some d => digestToField hOps.ofCanonical d
                            | none => hOps.fallbackZero) ∈ T0 := hEqVal ▸ hMem
                        simp [Set.indicator, hMem, hMem2]
                      · have hMem2 : (match firstAcceptedDigest hOps.modLimbs false vals with
                            | some d => digestToField hOps.ofCanonical d
                            | none => hOps.fallbackZero) ∉ T0 := fun h => hMem (hEqVal.symm ▸ h)
                        simp [Set.indicator, hMem, hMem2]
                    rw [hEqDirect]
                    have hMemBnd := prEvent_firstAcceptedDigest_mem_finset_le hOps.modLimbs hOps.ofCanonical
                      hOps.fallbackZero hMod hOps.ofCanonical_eq hBound h254 false T0 deg hT0Card dbUnq.length
                    dsimp only [Bool.false_eq_true, ↓reduceIte] at hMemBnd
                    exact hMemBnd.trans (div_mod_add_half_pow_le_div_sub_one hDeg1 hLen513 h254 hBound)
                calc Pr{let p ← (simulateQ Sha256ROSpec.randomOracle (k_b d_b)).run c1}[E_oc p]
                    ≤ Pr{let p ← (simulateQ Sha256ROSpec.randomOracle (k_b d_b)).run c1}[E_b p] := hEocToEb
                  _ ≤ Pr{let p ← ((simulateQ Sha256ROSpec.randomOracle (k_b d_b)).run c1 >>=
                        fun p => fillMissingCache dbUnq p.2 >>= fun cFull => pure (p.1, cFull))}[E_b p] := hFillDb
                  _ = Pr{let p ← (presampleCache dbUnq c1 >>= fun cPre =>
                        (simulateQ Sha256ROSpec.randomOracle (k_b d_b)).run cPre)}[E_b p] := hSwapDb.symm
                  _ ≤ Pr{let cPre ← presampleCache dbUnq c1}[
                        spartanDecodeSeed hOps.modLimbs hOps.ofCanonical hOps.fallbackZero false cPre d_b ∈ T0] := hPresampDbLe
                  _ ≤ (deg : ℝ≥0∞) / ((FieldModel.modulus F - 1 : Nat) : ℝ≥0∞) := hSampleDb
            -- Integrate `hPerDb` over `d_b ← $ᵗ Digest32`!
            refine (MeasureTheory.lintegral_mono hPerDb).trans ?_
            rw [MeasureTheory.lintegral_add_left Measurable.of_discrete,
              MeasureTheory.lintegral_indicator_one MeasurableSet.of_discrete,
              MeasureTheory.lintegral_const, MeasureTheory.measure_univ, mul_one]
            have hCardBad : BadSeeds.card ≤ (idx.val + deg) + fieldPairs hOps.modLimbs pref := by
              have hU := Finset.card_union_le (spartanAncSeeds ch pref)
                (spartanHitSeeds hOps.modLimbs hOps.ofCanonical bPre0 pref T0)
              have hA := spartanAncSeeds_card_le ch pref
              rw [hChLen] at hA
              have hH := spartan_hitSeeds_card_le hOps.modLimbs hOps.ofCanonical hMod hOps.ofCanonical_eq
                bPre0 pref T0
              calc BadSeeds.card
                  ≤ (spartanAncSeeds ch pref).card + (spartanHitSeeds hOps.modLimbs hOps.ofCanonical bPre0 pref T0).card := hU
                _ ≤ (idx.val + deg) + fieldPairs hOps.modLimbs pref := by omega
            have hMeasBad : 𝒟[($ᵗ Digest32 : ProbComp Digest32)] (BadSeeds : Set Digest32) ≤
                ((idx.val + deg : Nat) : ℝ≥0∞) / (2 ^ 256 : ℝ≥0∞) + C_var pref := by
              have hUnif : 𝒟[($ᵗ Digest32 : ProbComp Digest32)] (BadSeeds : Set Digest32) =
                  (BadSeeds.card : ℝ≥0∞) / (2 ^ 256 : ℝ≥0∞) := by
                rw [← MeasureTheory.lintegral_indicator_one MeasurableSet.of_discrete, MeasureTheory.lintegral_fintype]
                simp_rw [SampleableType.evalDist_uniformSample,
                  ProbabilityTheory.uniformOn_univ_apply_singleton, digest32_card, Nat.cast_pow, Nat.cast_ofNat]
                rw [← Finset.sum_mul]
                have hSum1 : ∑ x : Digest32, (BadSeeds : Set Digest32).indicator (1 : Digest32 → ℝ≥0∞) x =
                    (BadSeeds.card : ℝ≥0∞) := by
                  rw [← Finset.sum_subset (Finset.subset_univ BadSeeds) (fun x _ hx => by simp [Set.indicator, hx])]
                  simp [Set.indicator]
                rw [hSum1, div_eq_mul_inv]
              rw [hUnif]
              dsimp only [C_var]
              rw [← ENNReal.add_div]
              refine ENNReal.div_le_div_right ?_ _
              exact_mod_cast hCardBad
            dsimp only [C_const]
            calc 𝒟[($ᵗ Digest32 : ProbComp Digest32)] (BadSeeds : Set Digest32) +
                  (deg : ℝ≥0∞) / ((FieldModel.modulus F - 1 : Nat) : ℝ≥0∞)
                ≤ (((idx.val + deg : Nat) : ℝ≥0∞) / (2 ^ 256 : ℝ≥0∞) + C_var pref) +
                  (deg : ℝ≥0∞) / ((FieldModel.modulus F - 1 : Nat) : ℝ≥0∞) := add_le_add hMeasBad le_rfl
              _ = (((idx.val + deg : Nat) : ℝ≥0∞) / (2 ^ 256 : ℝ≥0∞) +
                  (deg : ℝ≥0∞) / ((FieldModel.modulus F - 1 : Nat) : ℝ≥0∞)) + C_var pref := by ring
          refine (MeasureTheory.lintegral_mono_ae
            (evalDist.ae_of_forall_mem_support _ _ MeasurableSet.of_discrete hPerAnc)).trans ?_
          rw [MeasureTheory.lintegral_const, MeasureTheory.measure_univ, mul_one]
    · rw [prEvent_eq_evalDist_of_discrete]
      have hemp : {tail : List Digest32 | BadEv (pref ++ tail) ∧
          ∃ v, runView progDet (pref ++ tail) = some v ∧ okIdx ch v = true} = ∅ := by
        ext tail; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
        intro h; exact hHasBad ⟨tail, h⟩
      rw [hemp, MeasureTheory.measure_empty]; exact bot_le
  · intro ch pref _ hNoAct
    dsimp only [W]
    rw [prEvent_eq_evalDist_of_discrete]
    have hemp : {tail : List Digest32 | BadEv (pref ++ tail) ∧
        ∃ v, runView progDet (pref ++ tail) = some v ∧ okIdx ch v = true} = ∅ := by
      ext tail; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
      intro ⟨_, v, hRun, hOk⟩; exact hNoAct ⟨tail, v, hRun, hOk⟩
    rw [hemp, MeasureTheory.measure_empty]

/-- Simplified single-scalar round RBR corollary folding the `1 / 2^256` collision term into
`200 * (Q + 1) / (FieldModel.modulus F - 1)` for `deg ≤ 3` and `shape.numRoundsK ≤ 62`. -/
lemma spartan_singleScalar_round_rbr_simple_le
    {F Comm Jac CK StdInst RelInst G : Type}
    [FieldModel F] [Fintype F] [DecidableEq F] [TranscriptField F] [AddCommGroup G]
    [C : LawfulCommitmentCurve F Comm Jac CK StdInst RelInst G]
    {trOps : ROTranscriptOps F Comm}
    (hOps : LawfulROTranscriptOps F Comm C.ipaOps.affineIsOnCurve trOps)
    (shape : R1CSShape F) (ck : CK) {Q : Nat}
    (detProver : OracleComp Sha256ROSpec (ROTranscript × RelInst × RelaxedR1CSSNARK Comm F))
    (hQ : detProver.IsTotalQueryBound Q)
    (hWF : shape.isWellFormed = true)
    (hK62 : shape.numRoundsK ≤ 62)
    (hUS : Q + spartanVerifQueryBound shape < 182 * 2 ^ 121)
    (idx : Fin (spartanNumRatchets shape))
    (hidx1 : 1 ≤ idx.val)
    (hidxHi : idx.val ≤ shape.numRoundsX + shape.numRoundsY + shape.numRoundsK + 3)
    (deg : Nat) (hDeg1 : 1 ≤ deg) (hDeg3 : deg ≤ 3)
    (T : List Nat → List Digest32 → Sha256ROSpec.QueryCache → Finset F)
    (hTcard : ∀ ch pref c, (T ch pref c).card ≤ deg)
    (hTinv : ∀ ch pref c1 c2,
      (∀ q ∈ spartanAncExpandKeys shape.numRoundsX ch pref, c1 q = c2 q) →
      T ch pref c1 = T ch pref c2)
    (hTdecExt : ∀ ch pref c1 c2,
      spartanAncDecided hOps.modLimbs shape.numRoundsX ch pref c1 →
      (∀ q v, c1 q = some v → c2 q = some v) →
      T ch pref c2 = T ch pref c1) :
    Pr{let ω ← sampleList (Ans := Digest32) (Q + spartanVerifQueryBound shape)}[
      (freeze512Eval hOps.modLimbs ω (spartanProgDet (C := C) trOps shape ck detProver) {}).2.frozen = ∅ ∧
      ∃ v, runView (spartanProgDet (C := C) trOps shape ck detProver) ω = some v ∧
        ∃ td : SpartanTraceData (C := C) hOps shape ck detProver ω v,
          listStrictlyInc (td.df.toStage4.slotsThroughC.take (idx.val + 1)) = true ∧
          let cFinal := (detEval (fun _ d => d) default ω
            (spartanProgDet (C := C) trOps shape ck detProver) ∅ (fun _ => none) #[]).2.1
          let ch := td.df.toStage4.slotsThroughC.take (idx.val + 1)
          let b := td.df.toStage4.slotsThroughC.getD idx.val 0
          spartanDecodeSeed hOps.modLimbs hOps.ofCanonical hOps.fallbackZero false cFinal (ω.getD b default) ∈
            T ch (ω.take b) cFinal] ≤
      ((200 + 2 * deg : Nat) : ℝ≥0∞) * (Q + 1 : ℝ≥0∞) / ((FieldModel.modulus F - 1 : Nat) : ℝ≥0∞) := by
  refine (spartan_singleScalar_round_rbr_le hOps shape ck detProver hQ hWF hK62 hUS idx hidx1 hidxHi
    deg hDeg1 T hTcard hTinv hTdecExt).trans ?_
  have hD := shape_ipaKeySize_eq_pow2 shape
  have hsX : shape.numRoundsX ≤ 62 := le_trans hD.2.1 hK62
  have hsY : shape.numRoundsY ≤ 63 := by unfold R1CSShape.numRoundsY; have := hD.2.2.1; omega
  have hC400 : 2 * idx.val + 2 * deg + 13 ≤ 400 := by omega
  have hMod : hOps.modLimbs.toNat = FieldModel.modulus F := hOps.modLimbs_toNat
  have hBound : FieldModel.modulus F < 2 ^ 255 := hMod ▸ hOps.modLimbs_lt
  have h254 : 2 ^ 254 < FieldModel.modulus F := hOps.two_pow_254_lt_mod
  have hModPos : 0 < FieldModel.modulus F - 1 := by omega
  have hTwoMod : 2 * (FieldModel.modulus F - 1) ≤ 2 ^ 256 := by
    have h256 : 2 * 2 ^ 255 = 2 ^ 256 := by ring
    omega
  have hDivLe : (((2 * idx.val + 2 * deg + 13 : Nat) : ℝ≥0∞) * (Q + 1 : ℝ≥0∞)) / (2 ^ 256 : ℝ≥0∞) ≤
      (200 : ℝ≥0∞) * (Q + 1 : ℝ≥0∞) / ((FieldModel.modulus F - 1 : Nat) : ℝ≥0∞) := by
    have h1 : (((2 * idx.val + 2 * deg + 13 : Nat) : ℝ≥0∞) * (Q + 1 : ℝ≥0∞)) / (2 ^ 256 : ℝ≥0∞) ≤
        ((400 : ℝ≥0∞) * (Q + 1 : ℝ≥0∞)) / (2 ^ 256 : ℝ≥0∞) := by
      refine ENNReal.div_le_div_right (mul_le_mul_of_nonneg_right ?_ bot_le) _
      exact_mod_cast hC400
    refine h1.trans ?_
    have h2 : ((400 : ℝ≥0∞) * (Q + 1 : ℝ≥0∞)) / (2 ^ 256 : ℝ≥0∞) ≤
        ((400 : ℝ≥0∞) * (Q + 1 : ℝ≥0∞)) / ((2 : ℝ≥0∞) * ((FieldModel.modulus F - 1 : Nat) : ℝ≥0∞)) := by
      refine ENNReal.div_le_div_left ?_ _
      have hCast : ((2 : ℝ≥0∞) * ((FieldModel.modulus F - 1 : Nat) : ℝ≥0∞)) =
          ((2 * (FieldModel.modulus F - 1) : Nat) : ℝ≥0∞) := by push_cast; rfl
      rw [hCast]
      have h256Cast : (2 ^ 256 : ℝ≥0∞) = ((2 ^ 256 : Nat) : ℝ≥0∞) := by
        rw [Nat.cast_pow, Nat.cast_ofNat]
      rw [h256Cast]
      exact_mod_cast hTwoMod
    refine h2.trans_eq ?_
    have h400 : (400 : ℝ≥0∞) * (Q + 1 : ℝ≥0∞) = (2 : ℝ≥0∞) * ((200 : ℝ≥0∞) * (Q + 1 : ℝ≥0∞)) := by ring
    rw [h400, ENNReal.mul_div_mul_left _ _ (by norm_num) (by norm_num)]
  calc (((2 * idx.val + 2 * deg + 13 : Nat) : ℝ≥0∞) * (Q + 1 : ℝ≥0∞)) / (2 ^ 256 : ℝ≥0∞) +
        ((2 * deg : Nat) : ℝ≥0∞) * (Q + 1 : ℝ≥0∞) / ((FieldModel.modulus F - 1 : Nat) : ℝ≥0∞)
      ≤ (200 : ℝ≥0∞) * (Q + 1 : ℝ≥0∞) / ((FieldModel.modulus F - 1 : Nat) : ℝ≥0∞) +
        ((2 * deg : Nat) : ℝ≥0∞) * (Q + 1 : ℝ≥0∞) / ((FieldModel.modulus F - 1 : Nat) : ℝ≥0∞) :=
        add_le_add hDivLe le_rfl
    _ = ((200 + 2 * deg : Nat) : ℝ≥0∞) * (Q + 1 : ℝ≥0∞) / ((FieldModel.modulus F - 1 : Nat) : ℝ≥0∞) := by
        rw [← ENNReal.add_div, ← add_mul]; push_cast; rfl

/-- Ancestor `tau` vector decoded purely from `c` on `spartanAncExpandKeys`. -/
def ancTau {F : Type} (modLimbs : Limbs4) (ofCanonical : Limbs4 → F) (fallbackZero : F)
    (sX : Nat) (ch : List Nat) (pref : List Digest32) (c : Sha256ROSpec.QueryCache) : Array F :=
  (evalExpandArray modLimbs ofCanonical fallbackZero c (pref.getD (ch.getD 0 0) default) 0 sX).1

/-- Ancestor single-scalar challenge at ratchet index `m` (`1 ≤ m < ch.length - 1`). -/
def ancScalar {F : Type} (modLimbs : Limbs4) (ofCanonical : Limbs4 → F) (fallbackZero : F)
    (ch : List Nat) (pref : List Digest32) (c : Sha256ROSpec.QueryCache) (m : Nat) : F :=
  spartanDecodeSeed modLimbs ofCanonical fallbackZero false c (pref.getD (ch.getD m 0) default)

/-- Ancestor vector of `len` single-scalar challenges starting at ratchet index `offset`. -/
def ancVec {F : Type} (modLimbs : Limbs4) (ofCanonical : Limbs4 → F) (fallbackZero : F)
    (ch : List Nat) (pref : List Digest32) (c : Sha256ROSpec.QueryCache) (offset len : Nat) : Array F :=
  Array.ofFn fun i : Fin len => ancScalar modLimbs ofCanonical fallbackZero ch pref c (offset + i.val)

lemma ancTau_congr {F : Type} (modLimbs : Limbs4) (ofCanonical : Limbs4 → F) (fallbackZero : F)
    {sX : Nat} (hsX : sX ≤ 62) {ch : List Nat} {pref : List Digest32}
    {c1 c2 : Sha256ROSpec.QueryCache}
    (hag : ∀ q ∈ spartanAncExpandKeys sX ch pref, c1 q = c2 q) :
    ancTau modLimbs ofCanonical fallbackZero sX ch pref c1 =
      ancTau modLimbs ofCanonical fallbackZero sX ch pref c2 := by
  dsimp only [ancTau]
  have hU64 : UInt64.size = 2 ^ 64 := rfl
  have hMax : transcriptSqueezeMaxAttempts = 1024 := rfl
  have h0 : (0 : UInt64).toNat = 0 := rfl
  have hEq := (evalExpandArray_ctr_bounds_and_congr modLimbs ofCanonical fallbackZero
    (pref.getD (ch.getD 0 0) default) sX 0 c1 c2 (by rw [h0, hMax, hU64]; omega) fun i hi => by
      refine hag _ ?_
      rw [spartanAncExpandKeys, List.mem_dedup, List.mem_append]
      exact Or.inl (List.mem_map.mpr ⟨i, List.mem_range.mpr hi, rfl⟩)).1
  exact congrArg Prod.fst hEq

lemma ancScalar_congr {F : Type} (modLimbs : Limbs4) (ofCanonical : Limbs4 → F) (fallbackZero : F)
    {sX : Nat} {ch : List Nat} {pref : List Digest32}
    {c1 c2 : Sha256ROSpec.QueryCache}
    (hag : ∀ q ∈ spartanAncExpandKeys sX ch pref, c1 q = c2 q)
    {m : Nat} (hm1 : 1 ≤ m) (hm2 : m + 1 < ch.length) :
    ancScalar modLimbs ofCanonical fallbackZero ch pref c1 m =
      ancScalar modLimbs ofCanonical fallbackZero ch pref c2 m := by
  dsimp only [ancScalar, spartanDecodeSeed]
  have hMap : (spartanExpandKeys (pref.getD (ch.getD m 0) default)).map (fun q => (c1 q).getD default) =
      (spartanExpandKeys (pref.getD (ch.getD m 0) default)).map (fun q => (c2 q).getD default) := by
    refine List.map_congr_left fun q hq => ?_
    have hqMem : q ∈ spartanAncExpandKeys sX ch pref := by
      rw [spartanAncExpandKeys, List.mem_dedup, List.mem_append]
      right
      refine List.mem_flatMap.mpr ⟨m, ?_, hq⟩
      have hDrop : ((List.range (ch.length - 1)).drop 1) =
          (List.range (ch.length - 2)).map (· + 1) := by
        cases hlen : ch.length - 1 with
        | zero => omega
        | succ t =>
            have ht : t = ch.length - 2 := by omega
            rw [List.range_succ_eq_map, List.drop_succ_cons, List.drop_zero, ht]
      rw [hDrop, List.mem_map]
      exact ⟨m - 1, List.mem_range.mpr (by omega), by omega⟩
    rw [hag q hqMem]
  rw [hMap]

lemma ancVec_congr {F : Type} (modLimbs : Limbs4) (ofCanonical : Limbs4 → F) (fallbackZero : F)
    {sX : Nat} {ch : List Nat} {pref : List Digest32}
    {c1 c2 : Sha256ROSpec.QueryCache}
    (hag : ∀ q ∈ spartanAncExpandKeys sX ch pref, c1 q = c2 q)
    {offset len : Nat} (hoff : 1 ≤ offset) (hhi : offset + len < ch.length) :
    ancVec modLimbs ofCanonical fallbackZero ch pref c1 offset len =
      ancVec modLimbs ofCanonical fallbackZero ch pref c2 offset len := by
  dsimp only [ancVec]
  apply congrArg Array.ofFn; funext i
  exact ancScalar_congr modLimbs ofCanonical fallbackZero hag (by omega) (by omega)

lemma ancTau_decExt {F : Type} (modLimbs : Limbs4) (ofCanonical : Limbs4 → F) (fallbackZero : F)
    {sX : Nat} {ch : List Nat} {pref : List Digest32}
    {c1 c2 : Sha256ROSpec.QueryCache}
    (hdec : spartanAncDecided modLimbs sX ch pref c1)
    (hext : ∀ q v, c1 q = some v → c2 q = some v) :
    ancTau modLimbs ofCanonical fallbackZero sX ch pref c2 =
      ancTau modLimbs ofCanonical fallbackZero sX ch pref c1 := by
  dsimp only [ancTau]
  exact congrArg Prod.fst (evalExpandArrayDecided_mono modLimbs ofCanonical fallbackZero c1 c2 hext _ sX 0 hdec.1).2

lemma ancScalar_decExt {F : Type} (modLimbs : Limbs4) (ofCanonical : Limbs4 → F) (fallbackZero : F)
    {sX : Nat} {ch : List Nat} {pref : List Digest32}
    {c1 c2 : Sha256ROSpec.QueryCache}
    (hdec : spartanAncDecided modLimbs sX ch pref c1)
    (hext : ∀ q v, c1 q = some v → c2 q = some v)
    {m : Nat} (hm1 : 1 ≤ m) (hm2 : m + 1 < ch.length) :
    ancScalar modLimbs ofCanonical fallbackZero ch pref c2 m =
      ancScalar modLimbs ofCanonical fallbackZero ch pref c1 m :=
  spartanSeedDecided_decode_ext modLimbs ofCanonical fallbackZero false c1 c2 hext _ (hdec.2 m hm1 hm2)

lemma ancVec_decExt {F : Type} (modLimbs : Limbs4) (ofCanonical : Limbs4 → F) (fallbackZero : F)
    {sX : Nat} {ch : List Nat} {pref : List Digest32}
    {c1 c2 : Sha256ROSpec.QueryCache}
    (hdec : spartanAncDecided modLimbs sX ch pref c1)
    (hext : ∀ q v, c1 q = some v → c2 q = some v)
    {offset len : Nat} (hoff : 1 ≤ offset) (hhi : offset + len < ch.length) :
    ancVec modLimbs ofCanonical fallbackZero ch pref c2 offset len =
      ancVec modLimbs ofCanonical fallbackZero ch pref c1 offset len := by
  dsimp only [ancVec]
  apply congrArg Array.ofFn; funext i
  exact ancScalar_decExt modLimbs ofCanonical fallbackZero hdec hext (by omega) (by omega)

/-- Exact slot lookup in `slotsThroughC` for every Stages 1–3 / `alpha` ratchet position. -/
lemma spartan_slotsThroughC_getD_stages123 {F : Type} {sX sY k : Nat}
    (df : DecodedSpartanFull F sX sY k) :
    df.toStage4.slotsThroughC.getD 0 0 = df.rootSlot ∧
    (∀ j : Fin sX, df.toStage4.slotsThroughC.getD (1 + j.val) 0 = df.rXSlots j) ∧
    df.toStage4.slotsThroughC.getD (1 + sX) 0 = df.rInSlot ∧
    (∀ j : Fin sY, df.toStage4.slotsThroughC.getD (2 + sX + j.val) 0 = df.rYSlots j) ∧
    df.toStage4.slotsThroughC.getD (2 + sX + sY) 0 = df.betaSlot ∧
    (∀ j : Fin k, df.toStage4.slotsThroughC.getD (3 + sX + sY + j.val) 0 = df.rUSlots j) ∧
    df.toStage4.slotsThroughC.getD (3 + sX + sY + k) 0 = df.alphaSlot := by
  have hTake := decodedSpartan_slotsThroughAlpha_eq_take df
  have hEq : ∀ i, i < sX + sY + k + 4 →
      df.toStage4.slotsThroughC.getD i 0 = df.toStage4.slotsThroughAlpha.getD i 0 := fun i hi => by
    rw [hTake]
    simp only [List.getD_eq_getElem?_getD, List.getElem?_take_of_lt hi]
  have hL1 : ([df.rootSlot] ++ (List.finRange sX).map df.rXSlots).length = 1 + sX := by
    simp only [List.length_append, List.length_cons, List.length_nil, List.length_map, List.length_finRange]
  have hL2 : ([df.rootSlot] ++ (List.finRange sX).map df.rXSlots ++ [df.rInSlot]).length = sX + 2 := by
    rw [List.length_append, hL1]; simp; omega
  have hL3 : ([df.rootSlot] ++ (List.finRange sX).map df.rXSlots ++ [df.rInSlot] ++
      (List.finRange sY).map df.rYSlots).length = sX + sY + 2 := by
    rw [List.length_append, hL2, List.length_map, List.length_finRange]; omega
  have hL4 : ([df.rootSlot] ++ (List.finRange sX).map df.rXSlots ++ [df.rInSlot] ++
      (List.finRange sY).map df.rYSlots ++ [df.betaSlot]).length = sX + sY + 3 := by
    rw [List.length_append, hL3]; simp
  have hL5 : ([df.rootSlot] ++ (List.finRange sX).map df.rXSlots ++ [df.rInSlot] ++
      (List.finRange sY).map df.rYSlots ++ [df.betaSlot] ++
      (List.finRange k).map df.rUSlots).length = sX + sY + k + 3 := by
    rw [List.length_append, hL4, List.length_map, List.length_finRange]; omega
  refine ⟨(decodedSpartan_slotsThroughC_getD_key df).1, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro j
    rw [hEq (1 + j.val) (by omega)]
    unfold DecodedStage4.slotsThroughAlpha DecodedSpartanFull.toStage4; simp only [↓reduceIte]
    rw [list_getD_append_left _ _ _ _ (by rw [hL5]; omega),
      list_getD_append_left _ _ _ _ (by rw [hL4]; omega),
      list_getD_append_left _ _ _ _ (by rw [hL3]; omega),
      list_getD_append_left _ _ _ _ (by rw [hL2]; omega),
      list_getD_append_left _ _ _ _ (by rw [hL1]; omega),
      list_getD_append_right _ _ _ _ (by simp)]
    have hsub : 1 + j.val - [df.rootSlot].length = j.val := by simp
    rw [hsub, list_getD_map_finRange sX df.rXSlots j.val j.isLt 0]
  · rw [hEq (1 + sX) (by omega)]
    unfold DecodedStage4.slotsThroughAlpha DecodedSpartanFull.toStage4; simp only [↓reduceIte]
    rw [list_getD_append_left _ _ _ _ (by rw [hL5]; omega),
      list_getD_append_left _ _ _ _ (by rw [hL4]; omega),
      list_getD_append_left _ _ _ _ (by rw [hL3]; omega),
      list_getD_append_left _ _ _ _ (by rw [hL2]; omega),
      list_getD_append_right _ _ _ _ (by rw [hL1])]
    have hsub : 1 + sX - ([df.rootSlot] ++ (List.finRange sX).map df.rXSlots).length = 0 := by rw [hL1]; omega
    rw [hsub]; rfl
  · intro j
    rw [hEq (2 + sX + j.val) (by omega)]
    unfold DecodedStage4.slotsThroughAlpha DecodedSpartanFull.toStage4; simp only [↓reduceIte]
    rw [list_getD_append_left _ _ _ _ (by rw [hL5]; omega),
      list_getD_append_left _ _ _ _ (by rw [hL4]; omega),
      list_getD_append_left _ _ _ _ (by rw [hL3]; omega),
      list_getD_append_right _ _ _ _ (by rw [hL2]; omega)]
    have hsub : 2 + sX + j.val - ([df.rootSlot] ++ (List.finRange sX).map df.rXSlots ++ [df.rInSlot]).length =
        j.val := by rw [hL2]; omega
    rw [hsub, list_getD_map_finRange sY df.rYSlots j.val j.isLt 0]
  · rw [hEq (2 + sX + sY) (by omega)]
    unfold DecodedStage4.slotsThroughAlpha DecodedSpartanFull.toStage4; simp only [↓reduceIte]
    rw [list_getD_append_left _ _ _ _ (by rw [hL5]; omega),
      list_getD_append_left _ _ _ _ (by rw [hL4]; omega),
      list_getD_append_right _ _ _ _ (by rw [hL3]; omega)]
    have hsub : 2 + sX + sY - ([df.rootSlot] ++ (List.finRange sX).map df.rXSlots ++ [df.rInSlot] ++
        (List.finRange sY).map df.rYSlots).length = 0 := by rw [hL3]; omega
    rw [hsub]; rfl
  · intro j
    rw [hEq (3 + sX + sY + j.val) (by omega)]
    unfold DecodedStage4.slotsThroughAlpha DecodedSpartanFull.toStage4; simp only [↓reduceIte]
    rw [list_getD_append_left _ _ _ _ (by rw [hL5]; omega),
      list_getD_append_right _ _ _ _ (by rw [hL4]; omega)]
    have hsub : 3 + sX + sY + j.val - ([df.rootSlot] ++ (List.finRange sX).map df.rXSlots ++ [df.rInSlot] ++
        (List.finRange sY).map df.rYSlots ++ [df.betaSlot]).length = j.val := by rw [hL4]; omega
    rw [hsub, list_getD_map_finRange k df.rUSlots j.val j.isLt 0]
  · rw [hEq (3 + sX + sY + k) (by omega)]
    unfold DecodedStage4.slotsThroughAlpha DecodedSpartanFull.toStage4; simp only [↓reduceIte]
    rw [list_getD_append_right _ _ _ _ (by rw [hL5]; omega)]
    have hsub : 3 + sX + sY + k - ([df.rootSlot] ++ (List.finRange sX).map df.rXSlots ++ [df.rInSlot] ++
        (List.finRange sY).map df.rYSlots ++ [df.betaSlot] ++
        (List.finRange k).map df.rUSlots).length = 0 := by rw [hL5]; omega
    rw [hsub]; rfl

lemma sumcheckClaimAt_congr {F P : Type} [Zero F] (evalPoly : P → F → F → F)
    (polys1 polys2 : Array P) (rs1 rs2 : Array F) (init : F) :
    ∀ (n : Nat) (hp1 : n ≤ polys1.size) (hp2 : n ≤ polys2.size),
      (∀ i (hi : i < n), polys1[i]'(by omega) = polys2[i]'(by omega)) →
      (∀ i < n, rs1.getD i 0 = rs2.getD i 0) →
      sumcheckClaimAt evalPoly polys1 rs1 init n = sumcheckClaimAt evalPoly polys2 rs2 init n
  | 0, _, _, _, _ => rfl
  | n + 1, hp1, hp2, hpEq, hrEq => by
      dsimp only [sumcheckClaimAt]
      rw [dite_eq_left (by omega), dite_eq_left (by omega),
        hpEq n (Nat.lt_succ_self n), hrEq n (Nat.lt_succ_self n),
        sumcheckClaimAt_congr evalPoly polys1 polys2 rs1 rs2 init n (by omega) (by omega)
          (fun i hi => hpEq i (Nat.lt_succ_of_lt hi)) (fun i hi => hrEq i (Nat.lt_succ_of_lt hi))]

lemma foldBindFirst_congr {F : Type} [FieldModel F] (v : Array F) (rs1 rs2 : Array F) :
    ∀ (n : Nat) (h1 : n ≤ rs1.size) (h2 : n ≤ rs2.size),
      (∀ i (hi : i < n), rs1[i]'(by omega) = rs2[i]'(by omega)) →
      Sumcheck.foldBindFirst v rs1 n = Sumcheck.foldBindFirst v rs2 n
  | 0, _, _, _ => rfl
  | n + 1, h1, h2, hEq => by
      dsimp only [Sumcheck.foldBindFirst]
      rw [dite_eq_left (by omega), dite_eq_left (by omega), hEq n (Nat.lt_succ_self n),
        foldBindFirst_congr v rs1 rs2 n (by omega) (by omega) (fun i hi => hEq i (Nat.lt_succ_of_lt hi))]

/-- Guarded root finset of `p - q` with unconditional cardinality `≤ d`. -/
noncomputable def polyDiffRoots {F : Type} [FieldModel F] (d : Nat) (p q : Polynomial F) : Finset F :=
  if p ≠ q ∧ p.natDegree ≤ d ∧ q.natDegree ≤ d then (p - q).roots.toFinset else ∅

lemma polyDiffRoots_card_le {F : Type} [FieldModel F] (d : Nat) (p q : Polynomial F) :
    (polyDiffRoots d p q).card ≤ d := by
  unfold polyDiffRoots
  split_ifs with h
  · exact poly_roots_finset_card_le (p - q) d (sub_ne_zero.mpr h.1) (poly_sub_natDegree_le h.2.1 h.2.2)
  · simp

lemma mem_polyDiffRoots {F : Type} [FieldModel F] {d : Nat} {p q : Polynomial F} {x : F}
    (hne : p ≠ q) (hev : p.eval x = q.eval x) (hp : p.natDegree ≤ d) (hq : q.natDegree ≤ d) :
    x ∈ polyDiffRoots d p q := by
  unfold polyDiffRoots
  rw [ite_eq_left ⟨hne, hp, hq⟩]
  exact mem_roots_toFinset_of_eval_eq hne hev

/-- Guarded degree-1 root finset `{x | a + x * b = 0}` with unconditional cardinality `≤ 1`. -/
noncomputable def deg1Roots {F : Type} [FieldModel F] (a b : F) : Finset F :=
  if a ≠ 0 ∨ b ≠ 0 then (Polynomial.C a + Polynomial.C b * Polynomial.X).roots.toFinset else ∅

lemma deg1Roots_card_le {F : Type} [FieldModel F] (a b : F) : (deg1Roots a b).card ≤ 1 := by
  unfold deg1Roots; split_ifs with h
  · exact (deg1_root_finset a b h).1
  · simp

lemma mem_deg1Roots {F : Type} [FieldModel F] {a b x : F} (hne : a ≠ 0 ∨ b ≠ 0) (heq : a + x * b = 0) :
    x ∈ deg1Roots a b := by
  unfold deg1Roots; rw [ite_eq_left hne]; exact (deg1_root_finset a b hne).2 x heq

/-- Guarded degree-2 root finset `{x | a + x * b + x * x * c = 0}` with unconditional cardinality `≤ 2`. -/
noncomputable def deg2Roots {F : Type} [FieldModel F] (a b c : F) : Finset F :=
  if a ≠ 0 ∨ b ≠ 0 ∨ c ≠ 0 then
    (Polynomial.C a + Polynomial.C b * Polynomial.X + Polynomial.C c * Polynomial.X ^ 2).roots.toFinset
  else ∅

lemma deg2Roots_card_le {F : Type} [FieldModel F] (a b c : F) : (deg2Roots a b c).card ≤ 2 := by
  unfold deg2Roots; split_ifs with h
  · exact (deg2_root_finset a b c h).1
  · simp

lemma mem_deg2Roots {F : Type} [FieldModel F] {a b c x : F}
    (hne : a ≠ 0 ∨ b ≠ 0 ∨ c ≠ 0) (heq : a + x * b + x * x * c = 0) :
    x ∈ deg2Roots a b c := by
  unfold deg2Roots; rw [ite_eq_left hne]; exact (deg2_root_finset a b c hne).2 x heq

/-- Existence of a Spartan trace realizing prefix chain `ch` at ratchet index `idx` on prefix `pref`. -/
def HasSpartanPrefixTrace
    {F Comm Jac CK StdInst RelInst G : Type}
    [FieldModel F] [TranscriptField F] [AddCommGroup G]
    [C : LawfulCommitmentCurve F Comm Jac CK StdInst RelInst G]
    {trOps : ROTranscriptOps F Comm}
    (hOps : LawfulROTranscriptOps F Comm C.ipaOps.affineIsOnCurve trOps)
    (shape : R1CSShape F) (ck : CK)
    (detProver : OracleComp Sha256ROSpec (ROTranscript × RelInst × RelaxedR1CSSNARK Comm F))
    (idx : Fin (spartanNumRatchets shape)) (ch : List Nat) (pref : List Digest32) : Prop :=
  ∃ (ω0 : List Digest32) (v0 : Stage4View (F × Array F × RelaxedR1CSSNARK Unit F)),
    ∃ td0 : SpartanTraceData (C := C) hOps shape ck detProver ω0 v0,
      listStrictlyInc (td0.df.toStage4.slotsThroughC.take (idx.val + 1)) = true ∧
      td0.df.toStage4.slotsThroughC.take (idx.val + 1) = ch ∧
      ω0.take (td0.df.toStage4.slotsThroughC.getD idx.val 0) = pref

lemma hasSpartanPrefixTrace_ch_len
    {F Comm Jac CK StdInst RelInst G : Type}
    [FieldModel F] [TranscriptField F] [AddCommGroup G]
    [C : LawfulCommitmentCurve F Comm Jac CK StdInst RelInst G]
    {trOps : ROTranscriptOps F Comm}
    {hOps : LawfulROTranscriptOps F Comm C.ipaOps.affineIsOnCurve trOps}
    {shape : R1CSShape F} {ck : CK}
    {detProver : OracleComp Sha256ROSpec (ROTranscript × RelInst × RelaxedR1CSSNARK Comm F)}
    {idx : Fin (spartanNumRatchets shape)} {ch : List Nat} {pref : List Digest32}
    (h : HasSpartanPrefixTrace hOps shape ck detProver idx ch pref) :
    ch.length = idx.val + 1 := by
  rcases h with ⟨_, _, td0, _, hCh0, _⟩
  have hLen0 := decodedSpartan_slotsThroughC_length shape td0.df
  rw [← hCh0, List.length_take]; exact Nat.min_eq_left (by omega)

lemma hasSpartanPrefixTrace_slot_eq {l1 l2 : List Nat} {idx : Nat}
    (hTake : l1.take (idx + 1) = l2.take (idx + 1)) :
    l1.getD idx 0 = l2.getD idx 0 := by
  have h := congrArg (fun l : List Nat => l.getD idx 0) hTake
  simpa only [List.getD_eq_getElem?_getD, List.getElem?_take_of_lt (Nat.lt_succ_self idx)] using h

lemma getD_eq_of_take_eq {α : Type} [Inhabited α] {l1 l2 : List α} {b : Nat}
    (hTake : l1.take b = l2.take b) {i : Nat} (hi : i < b) :
    l1.getD i default = l2.getD i default := by
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
    ← List.getElem?_take_of_lt hi, hTake, List.getElem?_take_of_lt hi]

lemma yStar_eq_of_strictlyInc_take {F : Type} {sX sY k : Nat}
    (df : DecodedSpartanFull F sX sY k)
    (yStar : Nat → List Digest32 → Array F × Array F)
    (ω : List Digest32) {idx : Nat} (hidx1 : 1 ≤ idx) (hidxLt : idx < sX + sY + 2 * k + 6)
    (hIncCh : listStrictlyInc (df.toStage4.slotsThroughC.take (idx + 1)) = true) :
    let ch := df.toStage4.slotsThroughC.take (idx + 1)
    let b := df.toStage4.slotsThroughC.getD idx 0
    yStar (ch.getD 0 0) ((ω.take b).take (ch.getD 0 0)) = yStar df.rootSlot (ω.take df.rootSlot) := by
  dsimp only
  have hLenC : df.toStage4.slotsThroughC.length = sX + sY + 2 * k + 6 := by
    unfold DecodedStage4.slotsThroughC DecodedStage4.slotsThroughW DecodedStage4.slotsThroughAlpha
      DecodedSpartanFull.toStage4
    simp only [↓reduceIte, List.length_append, List.length_cons, List.length_nil,
      List.length_map, List.length_finRange]; omega
  have hCh0 : (df.toStage4.slotsThroughC.take (idx + 1)).getD 0 0 = df.rootSlot := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_take_of_lt (by omega),
      ← List.getD_eq_getElem?_getD, (decodedSpartan_slotsThroughC_getD_key df).1]
  have hLt0 := listStrictlyInc_take_getD_lt _ (by omega : idx < df.toStage4.slotsThroughC.length) hIncCh (by omega : 0 < idx)
  rw [(decodedSpartan_slotsThroughC_getD_key df).1] at hLt0
  rw [hCh0, List.take_take, Nat.min_eq_left (le_of_lt hLt0)]

/-- Two traces sharing a strictly-increasing prefix chain `ch` through ratchet index `idx` and
agreeing on `< ch.getD idx 0` must have identical `U` and identical prover messages at EVERY
Stages 1–3 / `alpha` position `≤ idx`. -/
lemma spartan_trace_prefix_msgs_eq
    {F Comm Jac CK StdInst RelInst G : Type}
    [FieldModel F] [TranscriptField F] [AddCommGroup G]
    [C : LawfulCommitmentCurve F Comm Jac CK StdInst RelInst G]
    {trOps : ROTranscriptOps F Comm}
    (hOps : LawfulROTranscriptOps F Comm C.ipaOps.affineIsOnCurve trOps)
    (shape : R1CSShape F) (ck : CK)
    (detProver : OracleComp Sha256ROSpec (ROTranscript × RelInst × RelaxedR1CSSNARK Comm F))
    (idx : Fin (spartanNumRatchets shape))
    {ω1 ω2 : List Digest32} {v1 v2 : Stage4View (F × Array F × RelaxedR1CSSNARK Unit F)}
    (td1 : SpartanTraceData (C := C) hOps shape ck detProver ω1 v1)
    (td2 : SpartanTraceData (C := C) hOps shape ck detProver ω2 v2)
    (hInc1 : listStrictlyInc (td1.df.toStage4.slotsThroughC.take (idx.val + 1)) = true)
    (hSameCh : td1.df.toStage4.slotsThroughC.take (idx.val + 1) =
      td2.df.toStage4.slotsThroughC.take (idx.val + 1))
    (hAgree : ∀ i < td1.df.toStage4.slotsThroughC.getD idx.val 0,
      ω1.getD i default = ω2.getD i default) :
    td1.U = td2.U ∧
    (∀ j : Fin shape.numRoundsX, 1 + j.val ≤ idx.val →
      td1.prf.outerProof.polys[j.val]'(by have := td1.hOutSz; omega) =
        td2.prf.outerProof.polys[j.val]'(by have := td2.hOutSz; omega)) ∧
    (shape.numRoundsX + 1 ≤ idx.val →
      td1.prf.vA = td2.prf.vA ∧ td1.prf.vB = td2.prf.vB ∧
        td1.prf.vC = td2.prf.vC ∧ td1.prf.vE = td2.prf.vE) ∧
    (∀ j : Fin shape.numRoundsY, shape.numRoundsX + 2 + j.val ≤ idx.val →
      td1.prf.innerProof.polys[j.val]'(by have := td1.hInSz; omega) =
        td2.prf.innerProof.polys[j.val]'(by have := td2.hInSz; omega)) ∧
    (shape.numRoundsX + shape.numRoundsY + 2 ≤ idx.val → td1.prf.vW = td2.prf.vW) ∧
    (∀ j : Fin shape.numRoundsK, shape.numRoundsX + shape.numRoundsY + 3 + j.val ≤ idx.val →
      td1.prf.batchProof.polys[j.val]'(by have := td1.hBatchSz; omega) =
        td2.prf.batchProof.polys[j.val]'(by have := td2.hBatchSz; omega)) ∧
    (shape.numRoundsX + shape.numRoundsY + shape.numRoundsK + 3 ≤ idx.val →
      td1.prf.wU = td2.prf.wU ∧ td1.prf.eU = td2.prf.eU) := by
  have hLen1 := decodedSpartan_slotsThroughC_length shape td1.df
  have hSlotEq : ∀ m, m ≤ idx.val →
      td1.df.toStage4.slotsThroughC.getD m 0 = td2.df.toStage4.slotsThroughC.getD m 0 ∧
      td1.df.toStage4.slotsThroughC.getD m 0 ≤ td1.df.toStage4.slotsThroughC.getD idx.val 0 := fun m hm => by
    have hEq : td1.df.toStage4.slotsThroughC.getD m 0 = td2.df.toStage4.slotsThroughC.getD m 0 := by
      have h1 := congrArg (fun l : List Nat => l.getD m 0) hSameCh
      simp only [List.getD_eq_getElem?_getD, List.getElem?_take_of_lt (by omega : m < idx.val + 1)] at h1
      exact h1
    have hLe : td1.df.toStage4.slotsThroughC.getD m 0 ≤ td1.df.toStage4.slotsThroughC.getD idx.val 0 := by
      rcases lt_or_eq_of_le hm with hlt | rfl
      · exact le_of_lt (listStrictlyInc_take_getD_lt _ (hLen1.symm ▸ idx.isLt) hInc1 hlt)
      · exact le_rfl
    exact ⟨hEq, hLe⟩
  have hQEq : ∀ (m : Nat) (hm : m ≤ idx.val),
      td1.ratchetQs.getD m ByteArray.empty = td2.ratchetQs.getD m ByteArray.empty := fun m hm => by
    obtain ⟨hsEq, hsLe⟩ := hSlotEq m hm
    exact spartan_trace_ratchet_eq_of_slot_agree td1 td2 ⟨m, lt_of_le_of_lt hm idx.isLt⟩
      (fun i hi => hAgree i (lt_of_lt_of_le hi hsLe)) rfl hsEq.symm
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · obtain ⟨hR0, hRLe⟩ := hSlotEq 0 (Nat.zero_le _)
    have hRoot1 := (decodedSpartan_slotsThroughC_getD_key td1.df).1
    have hRoot2 := (decodedSpartan_slotsThroughC_getD_key td2.df).1
    exact spartan_trace_U_eq_of_root_agree td1 td2 (by rw [← hRoot1, ← hRoot2, hR0])
      (fun i hi => hAgree i (lt_of_lt_of_le (hRoot1 ▸ hi) hRLe))
  · intro j hj
    have hq := hQEq (1 + j.val) hj
    obtain ⟨pre1, h1⟩ := td1.hQOuter j
    obtain ⟨pre2, h2⟩ := td2.hQOuter j
    rw [h1, h2] at hq
    exact spartan_qOuter_inj hOps j.val pre1 pre2 _ _ hq
  · intro hle
    have hq := hQEq (shape.numRoundsX + 1) hle
    obtain ⟨pre1, h1⟩ := td1.hQInnerR
    obtain ⟨pre2, h2⟩ := td2.hQInnerR
    rw [h1, h2] at hq
    exact spartan_qInnerR_inj hOps pre1 pre2 _ _ _ _ _ _ _ _ hq
  · intro j hj
    have hq := hQEq (shape.numRoundsX + 2 + j.val) hj
    obtain ⟨pre1, h1⟩ := td1.hQInner j
    obtain ⟨pre2, h2⟩ := td2.hQInner j
    rw [h1, h2] at hq
    exact spartan_qInner_inj hOps j.val pre1 pre2 _ _ hq
  · intro hle
    have hq := hQEq (shape.numRoundsX + shape.numRoundsY + 2) hle
    obtain ⟨pre1, h1⟩ := td1.hQBatchBeta
    obtain ⟨pre2, h2⟩ := td2.hQBatchBeta
    rw [h1, h2] at hq
    exact spartan_qBatchBeta_inj hOps pre1 pre2 _ _ hq
  · intro j hj
    have hq := hQEq (shape.numRoundsX + shape.numRoundsY + 3 + j.val) hj
    obtain ⟨pre1, h1⟩ := td1.hQBatch j
    obtain ⟨pre2, h2⟩ := td2.hQBatch j
    rw [h1, h2] at hq
    exact spartan_qBatch_inj hOps j.val pre1 pre2 _ _ hq
  · intro hle
    have hq := hQEq (shape.numRoundsX + shape.numRoundsY + shape.numRoundsK + 3) hle
    obtain ⟨pre1, h1⟩ := td1.hQAlpha
    obtain ⟨pre2, h2⟩ := td2.hQAlpha
    rw [h1, h2] at hq
    exact spartan_qAlpha_inj hOps pre1 pre2 _ _ _ _ hq

/-- Agreement of `ancTau` / `ancScalar` / `ancVec` on `(ch, ω.take b, cFinal)` with the trace's
decoded challenges (`tau`, `rX`, `rIn`, `rY`, `beta`, `rU`). -/
lemma spartan_anc_eq_trace
    {F Comm Jac CK StdInst RelInst G : Type}
    [FieldModel F] [TranscriptField F] [AddCommGroup G]
    [C : LawfulCommitmentCurve F Comm Jac CK StdInst RelInst G]
    {trOps : ROTranscriptOps F Comm}
    (hOps : LawfulROTranscriptOps F Comm C.ipaOps.affineIsOnCurve trOps)
    (shape : R1CSShape F) (ck : CK)
    (detProver : OracleComp Sha256ROSpec (ROTranscript × RelInst × RelaxedR1CSSNARK Comm F))
    {ω : List Digest32} {v : Stage4View (F × Array F × RelaxedR1CSSNARK Unit F)}
    (td : SpartanTraceData (C := C) hOps shape ck detProver ω v)
    (idx : Fin (spartanNumRatchets shape))
    (hidx1 : 1 ≤ idx.val)
    (hInc : listStrictlyInc (td.df.toStage4.slotsThroughC.take (idx.val + 1)) = true) :
    let cFinal := (detEval (fun _ d => d) default ω
      (spartanProgDet (C := C) trOps shape ck detProver) ∅ (fun _ => none) #[]).2.1
    let ch := td.df.toStage4.slotsThroughC.take (idx.val + 1)
    let b := td.df.toStage4.slotsThroughC.getD idx.val 0
    let pref := ω.take b
    ancTau hOps.modLimbs hOps.ofCanonical hOps.fallbackZero shape.numRoundsX ch pref cFinal = td.df.tau ∧
    (∀ (len : Nat) (hlen : len ≤ shape.numRoundsX), 1 + len ≤ idx.val →
      ∀ (i : Nat) (hi : i < len),
        (ancVec hOps.modLimbs hOps.ofCanonical hOps.fallbackZero ch pref cFinal 1 len)[i]'(by simp [ancVec, hi]) =
          td.df.rX[i]'(by rw [td.hRXSz]; omega)) ∧
    (shape.numRoundsX + 1 < idx.val →
      ancScalar hOps.modLimbs hOps.ofCanonical hOps.fallbackZero ch pref cFinal (1 + shape.numRoundsX) =
        td.df.rIn) ∧
    (∀ (len : Nat) (hlen : len ≤ shape.numRoundsY), 2 + shape.numRoundsX + len ≤ idx.val →
      ∀ (i : Nat) (hi : i < len),
        (ancVec hOps.modLimbs hOps.ofCanonical hOps.fallbackZero ch pref cFinal (2 + shape.numRoundsX) len)[i]'(by simp [ancVec, hi]) =
          td.df.rY[i]'(by rw [td.hRYSz]; omega)) ∧
    (shape.numRoundsX + shape.numRoundsY + 2 < idx.val →
      ancScalar hOps.modLimbs hOps.ofCanonical hOps.fallbackZero ch pref cFinal
        (2 + shape.numRoundsX + shape.numRoundsY) = td.df.beta) ∧
    (∀ (len : Nat) (hlen : len ≤ shape.numRoundsK), 3 + shape.numRoundsX + shape.numRoundsY + len ≤ idx.val →
      ∀ (i : Nat) (hi : i < len),
        (ancVec hOps.modLimbs hOps.ofCanonical hOps.fallbackZero ch pref cFinal
          (3 + shape.numRoundsX + shape.numRoundsY) len)[i]'(by simp [ancVec, hi]) =
          td.df.rU[i]'(by rw [td.hRUSz]; omega)) := by
  intro cFinal ch b pref
  have hLenC := decodedSpartan_slotsThroughC_length shape td.df
  have hSlot := spartan_slotsThroughC_getD_stages123 td.df
  have hPrefGet : ∀ m, m < idx.val →
      pref.getD (ch.getD m 0) default = ω.getD (td.df.toStage4.slotsThroughC.getD m 0) default := fun m hm => by
    have hChM : ch.getD m 0 = td.df.toStage4.slotsThroughC.getD m 0 := by
      dsimp only [ch]
      rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_take_of_lt (by omega)]
    have hLt := listStrictlyInc_take_getD_lt _ (hLenC.symm ▸ idx.isLt) hInc hm
    rw [hChM]
    dsimp only [pref]
    have h1 : (ω.take b).getD (td.df.toStage4.slotsThroughC.getD m 0) default =
        (ω.take b)[td.df.toStage4.slotsThroughC.getD m 0]?.getD default := List.getD_eq_getElem?_getD ..
    rw [h1, List.getElem?_take_of_lt hLt, ← List.getD_eq_getElem?_getD]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · dsimp only [ancTau]
    rw [hPrefGet 0 (by omega), hSlot.1]
    exact td.hEvalTau.1
  · intro len hlen hle i hi
    simp only [ancVec, Array.getElem_ofFn, ancScalar]
    rw [hPrefGet (1 + i) (by omega), hSlot.2.1 ⟨i, by omega⟩,
      ← evalExpandDigest_zero_eq_spartanDecodeSeed, ← td.hEvalRX ⟨i, by omega⟩]
    simp [Array.getD, td.hRXSz, show i < shape.numRoundsX by omega]
  · intro hlt
    dsimp only [ancScalar]
    rw [hPrefGet (1 + shape.numRoundsX) (by omega), hSlot.2.2.1,
      ← evalExpandDigest_zero_eq_spartanDecodeSeed, ← td.hEvalRIn]
  · intro len hlen hle i hi
    simp only [ancVec, Array.getElem_ofFn, ancScalar]
    rw [hPrefGet (2 + shape.numRoundsX + i) (by omega), hSlot.2.2.2.1 ⟨i, by omega⟩,
      ← evalExpandDigest_zero_eq_spartanDecodeSeed, ← td.hEvalRY ⟨i, by omega⟩]
    simp [Array.getD, td.hRYSz, show i < shape.numRoundsY by omega]
  · intro hlt
    dsimp only [ancScalar]
    rw [hPrefGet (2 + shape.numRoundsX + shape.numRoundsY) (by omega), hSlot.2.2.2.2.1,
      ← evalExpandDigest_zero_eq_spartanDecodeSeed, ← td.hEvalBeta]
  · intro len hlen hle i hi
    simp only [ancVec, Array.getElem_ofFn, ancScalar]
    rw [hPrefGet (3 + shape.numRoundsX + shape.numRoundsY + i) (by omega), hSlot.2.2.2.2.2.1 ⟨i, by omega⟩,
      ← evalExpandDigest_zero_eq_spartanDecodeSeed, ← td.hEvalRU ⟨i, by omega⟩]
    simp [Array.getD, td.hRUSz, show i < shape.numRoundsK by omega]


/-- Helper: `slotsThroughAlpha` strictly increasing implies `slotsThroughC.take (idx + 1)` strictly increasing. -/
lemma spartan_inc_take_of_alpha {F : Type} {sX sY k : Nat}
    (df : DecodedSpartanFull F sX sY k) {idx : Nat} (hidxHi : idx ≤ sX + sY + k + 3)
    (hIncA : listStrictlyInc df.toStage4.slotsThroughAlpha = true) :
    listStrictlyInc (df.toStage4.slotsThroughC.take (idx + 1)) = true := by
  have hTakeA := decodedSpartan_slotsThroughAlpha_eq_take df
  have hChEq : df.toStage4.slotsThroughC.take (idx + 1) = df.toStage4.slotsThroughAlpha.take (idx + 1) := by
    rw [hTakeA, List.take_take, Nat.min_eq_left (by omega)]
  rw [hChEq]
  exact listStrictlyInc_take_of_listStrictlyInc _ _ hIncA

/-- Disjunct 2 RBR bound: outer sumcheck mismatch at round `j : Fin shape.numRoundsX`. -/
lemma spartan_disjunct2_rbr_le
    {F Comm Jac CK StdInst RelInst G : Type}
    [FieldModel F] [Fintype F] [DecidableEq F] [TranscriptField F] [AddCommGroup G]
    [C : LawfulCommitmentCurve F Comm Jac CK StdInst RelInst G]
    {trOps : ROTranscriptOps F Comm}
    (hOps : LawfulROTranscriptOps F Comm C.ipaOps.affineIsOnCurve trOps)
    (shape : R1CSShape F) (ck : CK) {Q : Nat}
    (detProver : OracleComp Sha256ROSpec (ROTranscript × RelInst × RelaxedR1CSSNARK Comm F))
    (hQ : detProver.IsTotalQueryBound Q)
    (hWF : shape.isWellFormed = true)
    (hK62 : shape.numRoundsK ≤ 62)
    (hUS : Q + spartanVerifQueryBound shape < 182 * 2 ^ 121)
    (yStar : Nat → List Digest32 → Array F × Array F)
    (j : Fin shape.numRoundsX) :
    Pr{let ω ← sampleList (Ans := Digest32) (Q + spartanVerifQueryBound shape)}[
      (freeze512Eval hOps.modLimbs ω (spartanProgDet (C := C) trOps shape ck detProver) {}).2.frozen = ∅ ∧
      ∃ v, runView (spartanProgDet (C := C) trOps shape ck detProver) ω = some v ∧
        ∃ td : SpartanTraceData (C := C) hOps shape ck detProver ω v,
          listStrictlyInc td.df.toStage4.slotsThroughAlpha = true ∧
          let (W_star, E_star) := yStar td.df.rootSlot (ω.take td.df.rootSlot)
          let u := C.rnifsOps.instU td.U
          let X := C.rnifsOps.instX td.U
          let z0 := R1CSShape.assembleRelaxed (W_star.extract 0 shape.numAux) u X
          let az := paddedMatEval shape shape.r1cs.a z0
          let bz := paddedMatEval shape shape.r1cs.b z0
          let cz := paddedMatEval shape shape.r1cs.c z0
          let ePadM := E_star.extract 0 shape.paddedCons
          let claim_j := sumcheckClaimAt UniPolyDeg3.eval td.prf.outerProof.polys td.df.rX 0 j.val
          let pP := (td.prf.outerProof.polys[j.val]'(by have := td.hOutSz; omega)).toPolynomial claim_j
          let tP := outerRoundPoly
            (Sumcheck.foldBindFirst (EqPoly.evals td.df.tau) td.df.rX j.val)
            (Sumcheck.foldBindFirst az td.df.rX j.val)
            (Sumcheck.foldBindFirst bz td.df.rX j.val)
            (Sumcheck.foldBindFirst cz td.df.rX j.val)
            (Sumcheck.foldBindFirst ePadM td.df.rX j.val) u (2 ^ (shape.numRoundsX - 1 - j.val))
          pP ≠ tP ∧ pP.eval (td.df.rX.getD j.val 0) = tP.eval (td.df.rX.getD j.val 0) ∧
            pP.natDegree ≤ 3 ∧ tP.natDegree ≤ 3] ≤
      ((206 : Nat) : ℝ≥0∞) * (Q + 1 : ℝ≥0∞) / ((FieldModel.modulus F - 1 : Nat) : ℝ≥0∞) := by
  classical
  have hsX62 : shape.numRoundsX ≤ 62 := le_trans (shape_ipaKeySize_eq_pow2 shape).2.1 hK62
  let idx : Fin (spartanNumRatchets shape) :=
    ⟨1 + j.val, by dsimp only [spartanNumRatchets]; omega⟩
  let T : List Nat → List Digest32 → Sha256ROSpec.QueryCache → Finset F := fun ch pref c =>
    if h : HasSpartanPrefixTrace hOps shape ck detProver idx ch pref then
      let td0 := Classical.choose (Classical.choose_spec (Classical.choose_spec h))
      let (W_star, E_star) := yStar (ch.getD 0 0) (pref.take (ch.getD 0 0))
      let u := C.rnifsOps.instU td0.U
      let X := C.rnifsOps.instX td0.U
      let z0 := R1CSShape.assembleRelaxed (W_star.extract 0 shape.numAux) u X
      let az := paddedMatEval shape shape.r1cs.a z0
      let bz := paddedMatEval shape shape.r1cs.b z0
      let cz := paddedMatEval shape shape.r1cs.c z0
      let ePadM := E_star.extract 0 shape.paddedCons
      let tau := ancTau hOps.modLimbs hOps.ofCanonical hOps.fallbackZero shape.numRoundsX ch pref c
      let rXPref := ancVec hOps.modLimbs hOps.ofCanonical hOps.fallbackZero ch pref c 1 j.val
      let claim_j := sumcheckClaimAt UniPolyDeg3.eval td0.prf.outerProof.polys rXPref 0 j.val
      let pP := (td0.prf.outerProof.polys[j.val]'(by have := td0.hOutSz; omega)).toPolynomial claim_j
      let tP := outerRoundPoly
        (Sumcheck.foldBindFirst (EqPoly.evals tau) rXPref j.val)
        (Sumcheck.foldBindFirst az rXPref j.val)
        (Sumcheck.foldBindFirst bz rXPref j.val)
        (Sumcheck.foldBindFirst cz rXPref j.val)
        (Sumcheck.foldBindFirst ePadM rXPref j.val) u (2 ^ (shape.numRoundsX - 1 - j.val))
      polyDiffRoots 3 pP tP
    else ∅
  have hR := spartan_singleScalar_round_rbr_simple_le hOps shape ck detProver hQ hWF hK62 hUS
    idx (by dsimp only [idx]; omega) (by dsimp only [idx]; omega) 3 (by omega) (by omega) T
    (fun ch pref c => by dsimp only [T]; split_ifs; exact polyDiffRoots_card_le 3 _ _; simp)
    (fun ch pref c1 c2 hag => by
      dsimp only [T]; split_ifs with h
      · have hcl := hasSpartanPrefixTrace_ch_len h
        have hT := ancTau_congr hOps.modLimbs hOps.ofCanonical hOps.fallbackZero hsX62 hag
        have hV := ancVec_congr hOps.modLimbs hOps.ofCanonical hOps.fallbackZero hag
          (offset := 1) (len := j.val) le_rfl (by dsimp only [idx] at hcl; omega)
        rw [hT, hV]
      · rfl)
    (fun ch pref c1 c2 hdec hext => by
      dsimp only [T]; split_ifs with h
      · have hcl := hasSpartanPrefixTrace_ch_len h
        have hT := ancTau_decExt hOps.modLimbs hOps.ofCanonical hOps.fallbackZero hdec hext
        have hV := ancVec_decExt hOps.modLimbs hOps.ofCanonical hOps.fallbackZero hdec hext
          (offset := 1) (len := j.val) le_rfl (by dsimp only [idx] at hcl; omega)
        rw [hT, hV]
      · rfl)
  refine (prEvent_mono _ _ _ fun ω ⟨hFr, v, hRun, td, hIncA, hneP, hevP, hdpP, hdtP⟩ => ?_).trans hR
  have hIncCh := spartan_inc_take_of_alpha td.df (idx := idx.val) (by dsimp only [idx]; omega) hIncA
  refine ⟨hFr, v, hRun, td, hIncCh, ?_⟩
  have hHas : HasSpartanPrefixTrace hOps shape ck detProver idx
      (td.df.toStage4.slotsThroughC.take (idx.val + 1))
      (ω.take (td.df.toStage4.slotsThroughC.getD idx.val 0)) := ⟨ω, v, td, hIncCh, rfl, rfl⟩
  dsimp only [T]
  rw [dite_eq_left hHas]
  set ω0 := Classical.choose hHas
  set td0 := Classical.choose (Classical.choose_spec (Classical.choose_spec hHas))
  have htd0 := Classical.choose_spec (Classical.choose_spec (Classical.choose_spec hHas))
  have hMsgs := spartan_trace_prefix_msgs_eq hOps shape ck detProver idx td0 td htd0.1 htd0.2.1
    (fun i hi => getD_eq_of_take_eq (htd0.2.2.trans (congrArg (fun n => ω.take n) (hasSpartanPrefixTrace_slot_eq htd0.2.1).symm)) hi)
  have hAnc := spartan_anc_eq_trace hOps shape ck detProver td idx (by dsimp only [idx]; omega) hIncCh
  have hYS := yStar_eq_of_strictlyInc_take td.df yStar ω (by dsimp only [idx]; omega)
    (by dsimp only [idx]; omega) hIncCh
  have hSlot := spartan_slotsThroughC_getD_stages123 td.df
  have hClaimEq : sumcheckClaimAt UniPolyDeg3.eval td0.prf.outerProof.polys
      (ancVec hOps.modLimbs hOps.ofCanonical hOps.fallbackZero
        (td.df.toStage4.slotsThroughC.take (idx.val + 1))
        (ω.take (td.df.toStage4.slotsThroughC.getD idx.val 0))
        (detEval (fun _ d => d) default ω (spartanProgDet (C := C) trOps shape ck detProver) ∅ (fun _ => none) #[]).2.1
        1 j.val) 0 j.val =
      sumcheckClaimAt UniPolyDeg3.eval td.prf.outerProof.polys td.df.rX 0 j.val := by
    refine sumcheckClaimAt_congr UniPolyDeg3.eval _ _ _ _ 0 j.val
      (by rw [td0.hOutSz]; omega) (by rw [td.hOutSz]; omega)
      (fun i hi => hMsgs.2.1 ⟨i, by omega⟩ (by dsimp only [idx]; omega)) (fun i hi => ?_)
    have h1 := hAnc.2.1 j.val (le_of_lt j.isLt) (by dsimp only [idx]; omega) i hi
    simp only [Array.getD, ancVec, Array.size_ofFn, hi, ↓reduceDIte, td.hRXSz,
      show i < shape.numRoundsX by omega] at h1 ⊢
    exact h1
  have hFoldEq : ∀ (vA : Array F),
      Sumcheck.foldBindFirst vA
        (ancVec hOps.modLimbs hOps.ofCanonical hOps.fallbackZero
          (td.df.toStage4.slotsThroughC.take (idx.val + 1))
          (ω.take (td.df.toStage4.slotsThroughC.getD idx.val 0))
          (detEval (fun _ d => d) default ω (spartanProgDet (C := C) trOps shape ck detProver) ∅ (fun _ => none) #[]).2.1
          1 j.val) j.val =
      Sumcheck.foldBindFirst vA td.df.rX j.val := fun vA =>
    foldBindFirst_congr vA _ _ j.val (by simp [ancVec]) (by rw [td.hRXSz]; omega)
      (fun i hi => hAnc.2.1 j.val (le_of_lt j.isLt) (by dsimp only [idx]; omega) i hi)
  have hPolyEq : td0.prf.outerProof.polys[j.val]'(by have := td0.hOutSz; omega) =
      td.prf.outerProof.polys[j.val]'(by have := td.hOutSz; omega) :=
    hMsgs.2.1 j (by dsimp only [idx]; omega)
  have hValEq : spartanDecodeSeed hOps.modLimbs hOps.ofCanonical hOps.fallbackZero false
      (detEval (fun _ d => d) default ω (spartanProgDet (C := C) trOps shape ck detProver) ∅ (fun _ => none) #[]).2.1
      (ω.getD (td.df.toStage4.slotsThroughC.getD idx.val 0) default) = td.df.rX.getD j.val 0 := by
    dsimp only [idx]; rw [hSlot.2.1 j, ← evalExpandDigest_zero_eq_spartanDecodeSeed, ← td.hEvalRX j]
  rw [hValEq, hYS, hMsgs.1, hAnc.1, hClaimEq, hPolyEq, hFoldEq, hFoldEq, hFoldEq, hFoldEq, hFoldEq]
  exact mem_polyDiffRoots hneP hevP hdpP hdtP

/-- Disjunct 3 RBR bound: `inner_r` degree-2 linear-combination collision. -/
lemma spartan_disjunct3_rbr_le
    {F Comm Jac CK StdInst RelInst G : Type}
    [FieldModel F] [Fintype F] [DecidableEq F] [TranscriptField F] [AddCommGroup G]
    [C : LawfulCommitmentCurve F Comm Jac CK StdInst RelInst G]
    {trOps : ROTranscriptOps F Comm}
    (hOps : LawfulROTranscriptOps F Comm C.ipaOps.affineIsOnCurve trOps)
    (shape : R1CSShape F) (ck : CK) {Q : Nat}
    (detProver : OracleComp Sha256ROSpec (ROTranscript × RelInst × RelaxedR1CSSNARK Comm F))
    (hQ : detProver.IsTotalQueryBound Q)
    (hWF : shape.isWellFormed = true)
    (hK62 : shape.numRoundsK ≤ 62)
    (hUS : Q + spartanVerifQueryBound shape < 182 * 2 ^ 121)
    (yStar : Nat → List Digest32 → Array F × Array F) :
    Pr{let ω ← sampleList (Ans := Digest32) (Q + spartanVerifQueryBound shape)}[
      (freeze512Eval hOps.modLimbs ω (spartanProgDet (C := C) trOps shape ck detProver) {}).2.frozen = ∅ ∧
      ∃ v, runView (spartanProgDet (C := C) trOps shape ck detProver) ω = some v ∧
        ∃ td : SpartanTraceData (C := C) hOps shape ck detProver ω v,
          listStrictlyInc td.df.toStage4.slotsThroughAlpha = true ∧
          let (W_star, _) := yStar td.df.rootSlot (ω.take td.df.rootSlot)
          let z0 := R1CSShape.assembleRelaxed (W_star.extract 0 shape.numAux)
            (C.rnifsOps.instU td.U) (C.rnifsOps.instX td.U)
          let az := paddedMatEval shape shape.r1cs.a z0
          let bz := paddedMatEval shape shape.r1cs.b z0
          let cz := paddedMatEval shape shape.r1cs.c z0
          (td.prf.vA ≠ MLE.eval az td.df.rX ∨ td.prf.vB ≠ MLE.eval bz td.df.rX ∨ td.prf.vC ≠ MLE.eval cz td.df.rX) ∧
          (td.prf.vA - MLE.eval az td.df.rX) + td.df.rIn * (td.prf.vB - MLE.eval bz td.df.rX) +
            td.df.rIn * td.df.rIn * (td.prf.vC - MLE.eval cz td.df.rX) = 0] ≤
      ((204 : Nat) : ℝ≥0∞) * (Q + 1 : ℝ≥0∞) / ((FieldModel.modulus F - 1 : Nat) : ℝ≥0∞) := by
  classical
  let idx : Fin (spartanNumRatchets shape) :=
    ⟨1 + shape.numRoundsX, by dsimp only [spartanNumRatchets]; omega⟩
  let T : List Nat → List Digest32 → Sha256ROSpec.QueryCache → Finset F := fun ch pref c =>
    if h : HasSpartanPrefixTrace hOps shape ck detProver idx ch pref then
      let td0 := Classical.choose (Classical.choose_spec (Classical.choose_spec h))
      let (W_star, _) := yStar (ch.getD 0 0) (pref.take (ch.getD 0 0))
      let z0 := R1CSShape.assembleRelaxed (W_star.extract 0 shape.numAux)
        (C.rnifsOps.instU td0.U) (C.rnifsOps.instX td0.U)
      let rX := ancVec hOps.modLimbs hOps.ofCanonical hOps.fallbackZero ch pref c 1 shape.numRoundsX
      deg2Roots (td0.prf.vA - MLE.eval (paddedMatEval shape shape.r1cs.a z0) rX)
        (td0.prf.vB - MLE.eval (paddedMatEval shape shape.r1cs.b z0) rX)
        (td0.prf.vC - MLE.eval (paddedMatEval shape shape.r1cs.c z0) rX)
    else ∅
  have hR := spartan_singleScalar_round_rbr_simple_le hOps shape ck detProver hQ hWF hK62 hUS
    idx (by dsimp only [idx]; omega) (by dsimp only [idx]; omega) 2 (by omega) (by omega) T
    (fun ch pref c => by dsimp only [T]; split_ifs; exact deg2Roots_card_le _ _ _; simp)
    (fun ch pref c1 c2 hag => by
      dsimp only [T]; split_ifs with h
      · have hcl := hasSpartanPrefixTrace_ch_len h
        have hV := ancVec_congr hOps.modLimbs hOps.ofCanonical hOps.fallbackZero hag
          (offset := 1) (len := shape.numRoundsX) le_rfl (by dsimp only [idx] at hcl; omega)
        rw [hV]
      · rfl)
    (fun ch pref c1 c2 hdec hext => by
      dsimp only [T]; split_ifs with h
      · have hcl := hasSpartanPrefixTrace_ch_len h
        have hV := ancVec_decExt hOps.modLimbs hOps.ofCanonical hOps.fallbackZero hdec hext
          (offset := 1) (len := shape.numRoundsX) le_rfl (by dsimp only [idx] at hcl; omega)
        rw [hV]
      · rfl)
  refine (prEvent_mono _ _ _ fun ω ⟨hFr, v, hRun, td, hIncA, hNe3, hEq3⟩ => ?_).trans hR
  have hIncCh := spartan_inc_take_of_alpha td.df (idx := idx.val) (by dsimp only [idx]; omega) hIncA
  refine ⟨hFr, v, hRun, td, hIncCh, ?_⟩
  have hHas : HasSpartanPrefixTrace hOps shape ck detProver idx
      (td.df.toStage4.slotsThroughC.take (idx.val + 1))
      (ω.take (td.df.toStage4.slotsThroughC.getD idx.val 0)) := ⟨ω, v, td, hIncCh, rfl, rfl⟩
  dsimp only [T]
  rw [dite_eq_left hHas]
  set td0 := Classical.choose (Classical.choose_spec (Classical.choose_spec hHas))
  have htd0 := Classical.choose_spec (Classical.choose_spec (Classical.choose_spec hHas))
  have hMsgs := spartan_trace_prefix_msgs_eq hOps shape ck detProver idx td0 td htd0.1 htd0.2.1
    (fun i hi => getD_eq_of_take_eq (htd0.2.2.trans (congrArg (fun n => ω.take n) (hasSpartanPrefixTrace_slot_eq htd0.2.1).symm)) hi)
  have hAnc := spartan_anc_eq_trace hOps shape ck detProver td idx (by dsimp only [idx]; omega) hIncCh
  have hYS := yStar_eq_of_strictlyInc_take td.df yStar ω (by dsimp only [idx]; omega)
    (by dsimp only [idx]; omega) hIncCh
  have hSlot := spartan_slotsThroughC_getD_stages123 td.df
  have hRXEq : ancVec hOps.modLimbs hOps.ofCanonical hOps.fallbackZero
      (td.df.toStage4.slotsThroughC.take (idx.val + 1))
      (ω.take (td.df.toStage4.slotsThroughC.getD idx.val 0))
      (detEval (fun _ d => d) default ω (spartanProgDet (C := C) trOps shape ck detProver) ∅ (fun _ => none) #[]).2.1
      1 shape.numRoundsX = td.df.rX := by
    refine Array.ext (by simp [ancVec, td.hRXSz]) fun i hi1 hi2 => ?_
    exact hAnc.2.1 shape.numRoundsX le_rfl (by dsimp only [idx]; omega) i (by simpa [ancVec] using hi1)
  have hEvalM := hMsgs.2.2.1 (by dsimp only [idx]; omega)
  have hValEq : spartanDecodeSeed hOps.modLimbs hOps.ofCanonical hOps.fallbackZero false
      (detEval (fun _ d => d) default ω (spartanProgDet (C := C) trOps shape ck detProver) ∅ (fun _ => none) #[]).2.1
      (ω.getD (td.df.toStage4.slotsThroughC.getD idx.val 0) default) = td.df.rIn := by
    dsimp only [idx]; rw [hSlot.2.2.1, ← evalExpandDigest_zero_eq_spartanDecodeSeed, ← td.hEvalRIn]
  rw [hValEq, hYS, hMsgs.1, hRXEq, hEvalM.1, hEvalM.2.1, hEvalM.2.2.1]
  refine mem_deg2Roots ?_ hEq3
  rcases hNe3 with hA | hB | hC
  · exact Or.inl (sub_ne_zero.mpr hA)
  · exact Or.inr (Or.inl (sub_ne_zero.mpr hB))
  · exact Or.inr (Or.inr (sub_ne_zero.mpr hC))

/-- Disjunct 4 RBR bound: inner sumcheck mismatch at round `j : Fin shape.numRoundsY`. -/
lemma spartan_disjunct4_rbr_le
    {F Comm Jac CK StdInst RelInst G : Type}
    [FieldModel F] [Fintype F] [DecidableEq F] [TranscriptField F] [AddCommGroup G]
    [C : LawfulCommitmentCurve F Comm Jac CK StdInst RelInst G]
    {trOps : ROTranscriptOps F Comm}
    (hOps : LawfulROTranscriptOps F Comm C.ipaOps.affineIsOnCurve trOps)
    (shape : R1CSShape F) (ck : CK) {Q : Nat}
    (detProver : OracleComp Sha256ROSpec (ROTranscript × RelInst × RelaxedR1CSSNARK Comm F))
    (hQ : detProver.IsTotalQueryBound Q)
    (hWF : shape.isWellFormed = true)
    (hK62 : shape.numRoundsK ≤ 62)
    (hUS : Q + spartanVerifQueryBound shape < 182 * 2 ^ 121)
    (yStar : Nat → List Digest32 → Array F × Array F)
    (j : Fin shape.numRoundsY) :
    Pr{let ω ← sampleList (Ans := Digest32) (Q + spartanVerifQueryBound shape)}[
      (freeze512Eval hOps.modLimbs ω (spartanProgDet (C := C) trOps shape ck detProver) {}).2.frozen = ∅ ∧
      ∃ v, runView (spartanProgDet (C := C) trOps shape ck detProver) ω = some v ∧
        ∃ td : SpartanTraceData (C := C) hOps shape ck detProver ω v,
          listStrictlyInc td.df.toStage4.slotsThroughAlpha = true ∧
          let (W_star, _) := yStar td.df.rootSlot (ω.take td.df.rootSlot)
          let wPadH := W_star.extract 0 shape.paddedVarsHalf
          let zFull := MLE.assembleSplitZ shape wPadH (C.rnifsOps.instU td.U) (C.rnifsOps.instX td.U)
          let rowComb := MLE.buildBoundMatrixRowComb shape (EqPoly.evals td.df.rX) td.df.rIn
          let claim_j := sumcheckClaimAt UniPolyDeg2.eval td.prf.innerProof.polys td.df.rY
            (td.prf.vA + td.df.rIn * td.prf.vB + td.df.rIn * td.df.rIn * td.prf.vC) j.val
          let pP := (td.prf.innerProof.polys[j.val]'(by have := td.hInSz; omega)).toPolynomial claim_j
          let tP := productRoundPoly
            (Sumcheck.foldBindFirst rowComb td.df.rY j.val)
            (Sumcheck.foldBindFirst zFull td.df.rY j.val) (2 ^ (shape.numRoundsY - 1 - j.val))
          pP ≠ tP ∧ pP.eval (td.df.rY.getD j.val 0) = tP.eval (td.df.rY.getD j.val 0) ∧
            pP.natDegree ≤ 2 ∧ tP.natDegree ≤ 2] ≤
      ((204 : Nat) : ℝ≥0∞) * (Q + 1 : ℝ≥0∞) / ((FieldModel.modulus F - 1 : Nat) : ℝ≥0∞) := by
  classical
  let idx : Fin (spartanNumRatchets shape) :=
    ⟨2 + shape.numRoundsX + j.val, by dsimp only [spartanNumRatchets]; omega⟩
  let T : List Nat → List Digest32 → Sha256ROSpec.QueryCache → Finset F := fun ch pref c =>
    if h : HasSpartanPrefixTrace hOps shape ck detProver idx ch pref then
      let td0 := Classical.choose (Classical.choose_spec (Classical.choose_spec h))
      let (W_star, _) := yStar (ch.getD 0 0) (pref.take (ch.getD 0 0))
      let wPadH := W_star.extract 0 shape.paddedVarsHalf
      let zFull := MLE.assembleSplitZ shape wPadH (C.rnifsOps.instU td0.U) (C.rnifsOps.instX td0.U)
      let rX := ancVec hOps.modLimbs hOps.ofCanonical hOps.fallbackZero ch pref c 1 shape.numRoundsX
      let rIn := ancScalar hOps.modLimbs hOps.ofCanonical hOps.fallbackZero ch pref c (1 + shape.numRoundsX)
      let rYPref := ancVec hOps.modLimbs hOps.ofCanonical hOps.fallbackZero ch pref c (2 + shape.numRoundsX) j.val
      let rowComb := MLE.buildBoundMatrixRowComb shape (EqPoly.evals rX) rIn
      let claim_j := sumcheckClaimAt UniPolyDeg2.eval td0.prf.innerProof.polys rYPref
        (td0.prf.vA + rIn * td0.prf.vB + rIn * rIn * td0.prf.vC) j.val
      let pP := (td0.prf.innerProof.polys[j.val]'(by have := td0.hInSz; omega)).toPolynomial claim_j
      let tP := productRoundPoly
        (Sumcheck.foldBindFirst rowComb rYPref j.val)
        (Sumcheck.foldBindFirst zFull rYPref j.val) (2 ^ (shape.numRoundsY - 1 - j.val))
      polyDiffRoots 2 pP tP
    else ∅
  have hR := spartan_singleScalar_round_rbr_simple_le hOps shape ck detProver hQ hWF hK62 hUS
    idx (by dsimp only [idx]; omega) (by dsimp only [idx]; omega) 2 (by omega) (by omega) T
    (fun ch pref c => by dsimp only [T]; split_ifs; exact polyDiffRoots_card_le 2 _ _; simp)
    (fun ch pref c1 c2 hag => by
      dsimp only [T]; split_ifs with h
      · have hcl := hasSpartanPrefixTrace_ch_len h
        have hRX := ancVec_congr hOps.modLimbs hOps.ofCanonical hOps.fallbackZero hag
          (offset := 1) (len := shape.numRoundsX) le_rfl (by dsimp only [idx] at hcl; omega)
        have hRIn := ancScalar_congr hOps.modLimbs hOps.ofCanonical hOps.fallbackZero hag
          (m := 1 + shape.numRoundsX) (by omega) (by dsimp only [idx] at hcl; omega)
        have hRY := ancVec_congr hOps.modLimbs hOps.ofCanonical hOps.fallbackZero hag
          (offset := 2 + shape.numRoundsX) (len := j.val) (by omega) (by dsimp only [idx] at hcl; omega)
        rw [hRX, hRIn, hRY]
      · rfl)
    (fun ch pref c1 c2 hdec hext => by
      dsimp only [T]; split_ifs with h
      · have hcl := hasSpartanPrefixTrace_ch_len h
        have hRX := ancVec_decExt hOps.modLimbs hOps.ofCanonical hOps.fallbackZero hdec hext
          (offset := 1) (len := shape.numRoundsX) le_rfl (by dsimp only [idx] at hcl; omega)
        have hRIn := ancScalar_decExt hOps.modLimbs hOps.ofCanonical hOps.fallbackZero hdec hext
          (m := 1 + shape.numRoundsX) (by omega) (by dsimp only [idx] at hcl; omega)
        have hRY := ancVec_decExt hOps.modLimbs hOps.ofCanonical hOps.fallbackZero hdec hext
          (offset := 2 + shape.numRoundsX) (len := j.val) (by omega) (by dsimp only [idx] at hcl; omega)
        rw [hRX, hRIn, hRY]
      · rfl)
  refine (prEvent_mono _ _ _ fun ω ⟨hFr, v, hRun, td, hIncA, hneP, hevP, hdpP, hdtP⟩ => ?_).trans hR
  have hIncCh := spartan_inc_take_of_alpha td.df (idx := idx.val) (by dsimp only [idx]; omega) hIncA
  refine ⟨hFr, v, hRun, td, hIncCh, ?_⟩
  have hHas : HasSpartanPrefixTrace hOps shape ck detProver idx
      (td.df.toStage4.slotsThroughC.take (idx.val + 1))
      (ω.take (td.df.toStage4.slotsThroughC.getD idx.val 0)) := ⟨ω, v, td, hIncCh, rfl, rfl⟩
  dsimp only [T]
  rw [dite_eq_left hHas]
  set td0 := Classical.choose (Classical.choose_spec (Classical.choose_spec hHas))
  have htd0 := Classical.choose_spec (Classical.choose_spec (Classical.choose_spec hHas))
  have hMsgs := spartan_trace_prefix_msgs_eq hOps shape ck detProver idx td0 td htd0.1 htd0.2.1
    (fun i hi => getD_eq_of_take_eq (htd0.2.2.trans (congrArg (fun n => ω.take n) (hasSpartanPrefixTrace_slot_eq htd0.2.1).symm)) hi)
  have hAnc := spartan_anc_eq_trace hOps shape ck detProver td idx (by dsimp only [idx]; omega) hIncCh
  have hYS := yStar_eq_of_strictlyInc_take td.df yStar ω (by dsimp only [idx]; omega)
    (by dsimp only [idx]; omega) hIncCh
  have hSlot := spartan_slotsThroughC_getD_stages123 td.df
  have hRXEq : ancVec hOps.modLimbs hOps.ofCanonical hOps.fallbackZero
      (td.df.toStage4.slotsThroughC.take (idx.val + 1))
      (ω.take (td.df.toStage4.slotsThroughC.getD idx.val 0))
      (detEval (fun _ d => d) default ω (spartanProgDet (C := C) trOps shape ck detProver) ∅ (fun _ => none) #[]).2.1
      1 shape.numRoundsX = td.df.rX := by
    refine Array.ext (by simp [ancVec, td.hRXSz]) fun i hi1 hi2 => ?_
    exact hAnc.2.1 shape.numRoundsX le_rfl (by dsimp only [idx]; omega) i (by simpa [ancVec] using hi1)
  have hRInEq := hAnc.2.2.1 (by dsimp only [idx]; omega)
  have hEvalM := hMsgs.2.2.1 (by dsimp only [idx]; omega)
  have hClaimEq : sumcheckClaimAt UniPolyDeg2.eval td0.prf.innerProof.polys
      (ancVec hOps.modLimbs hOps.ofCanonical hOps.fallbackZero
        (td.df.toStage4.slotsThroughC.take (idx.val + 1))
        (ω.take (td.df.toStage4.slotsThroughC.getD idx.val 0))
        (detEval (fun _ d => d) default ω (spartanProgDet (C := C) trOps shape ck detProver) ∅ (fun _ => none) #[]).2.1
        (2 + shape.numRoundsX) j.val)
      (td.prf.vA + td.df.rIn * td.prf.vB + td.df.rIn * td.df.rIn * td.prf.vC) j.val =
      sumcheckClaimAt UniPolyDeg2.eval td.prf.innerProof.polys td.df.rY
        (td.prf.vA + td.df.rIn * td.prf.vB + td.df.rIn * td.df.rIn * td.prf.vC) j.val := by
    refine sumcheckClaimAt_congr UniPolyDeg2.eval _ _ _ _ _ j.val
      (by rw [td0.hInSz]; omega) (by rw [td.hInSz]; omega)
      (fun i hi => hMsgs.2.2.2.1 ⟨i, by omega⟩ (by dsimp only [idx]; omega)) (fun i hi => ?_)
    have h1 := hAnc.2.2.2.1 j.val (le_of_lt j.isLt) (by dsimp only [idx]; omega) i hi
    simp only [Array.getD, ancVec, Array.size_ofFn, hi, ↓reduceDIte, td.hRYSz,
      show i < shape.numRoundsY by omega] at h1 ⊢
    exact h1
  have hFoldEq : ∀ (vA : Array F),
      Sumcheck.foldBindFirst vA
        (ancVec hOps.modLimbs hOps.ofCanonical hOps.fallbackZero
          (td.df.toStage4.slotsThroughC.take (idx.val + 1))
          (ω.take (td.df.toStage4.slotsThroughC.getD idx.val 0))
          (detEval (fun _ d => d) default ω (spartanProgDet (C := C) trOps shape ck detProver) ∅ (fun _ => none) #[]).2.1
          (2 + shape.numRoundsX) j.val) j.val =
      Sumcheck.foldBindFirst vA td.df.rY j.val := fun vA =>
    foldBindFirst_congr vA _ _ j.val (by simp [ancVec]) (by rw [td.hRYSz]; omega)
      (fun i hi => hAnc.2.2.2.1 j.val (le_of_lt j.isLt) (by dsimp only [idx]; omega) i hi)
  have hPolyEq : td0.prf.innerProof.polys[j.val]'(by have := td0.hInSz; omega) =
      td.prf.innerProof.polys[j.val]'(by have := td.hInSz; omega) :=
    hMsgs.2.2.2.1 j (by dsimp only [idx]; omega)
  have hValEq : spartanDecodeSeed hOps.modLimbs hOps.ofCanonical hOps.fallbackZero false
      (detEval (fun _ d => d) default ω (spartanProgDet (C := C) trOps shape ck detProver) ∅ (fun _ => none) #[]).2.1
      (ω.getD (td.df.toStage4.slotsThroughC.getD idx.val 0) default) = td.df.rY.getD j.val 0 := by
    dsimp only [idx]; rw [hSlot.2.2.2.1 j, ← evalExpandDigest_zero_eq_spartanDecodeSeed, ← td.hEvalRY j]
  rw [hValEq, hYS, hMsgs.1, hRXEq, hRInEq, hEvalM.1, hEvalM.2.1, hEvalM.2.2.1,
    hClaimEq, hPolyEq, hFoldEq, hFoldEq]
  exact mem_polyDiffRoots hneP hevP hdpP hdtP

/-- Disjunct 5 RBR bound: `batch_beta` degree-1 linear-combination collision. -/
lemma spartan_disjunct5_rbr_le
    {F Comm Jac CK StdInst RelInst G : Type}
    [FieldModel F] [Fintype F] [DecidableEq F] [TranscriptField F] [AddCommGroup G]
    [C : LawfulCommitmentCurve F Comm Jac CK StdInst RelInst G]
    {trOps : ROTranscriptOps F Comm}
    (hOps : LawfulROTranscriptOps F Comm C.ipaOps.affineIsOnCurve trOps)
    (shape : R1CSShape F) (ck : CK) {Q : Nat}
    (detProver : OracleComp Sha256ROSpec (ROTranscript × RelInst × RelaxedR1CSSNARK Comm F))
    (hQ : detProver.IsTotalQueryBound Q)
    (hWF : shape.isWellFormed = true)
    (hK62 : shape.numRoundsK ≤ 62)
    (hUS : Q + spartanVerifQueryBound shape < 182 * 2 ^ 121)
    (yStar : Nat → List Digest32 → Array F × Array F) :
    Pr{let ω ← sampleList (Ans := Digest32) (Q + spartanVerifQueryBound shape)}[
      (freeze512Eval hOps.modLimbs ω (spartanProgDet (C := C) trOps shape ck detProver) {}).2.frozen = ∅ ∧
      ∃ v, runView (spartanProgDet (C := C) trOps shape ck detProver) ω = some v ∧
        ∃ td : SpartanTraceData (C := C) hOps shape ck detProver ω v,
          listStrictlyInc td.df.toStage4.slotsThroughAlpha = true ∧
          let (W_star, E_star) := yStar td.df.rootSlot (ω.take td.df.rootSlot)
          let wPadH := W_star.extract 0 shape.paddedVarsHalf
          let ePadM := E_star.extract 0 shape.paddedCons
          (td.prf.vW ≠ MLE.eval wPadH (td.df.rY.extract 1) ∨ td.prf.vE ≠ MLE.eval ePadM td.df.rX) ∧
          (td.prf.vW - MLE.eval wPadH (td.df.rY.extract 1)) +
            td.df.beta * (td.prf.vE - MLE.eval ePadM td.df.rX) = 0] ≤
      ((202 : Nat) : ℝ≥0∞) * (Q + 1 : ℝ≥0∞) / ((FieldModel.modulus F - 1 : Nat) : ℝ≥0∞) := by
  classical
  let idx : Fin (spartanNumRatchets shape) :=
    ⟨2 + shape.numRoundsX + shape.numRoundsY, by dsimp only [spartanNumRatchets]; omega⟩
  let T : List Nat → List Digest32 → Sha256ROSpec.QueryCache → Finset F := fun ch pref c =>
    if h : HasSpartanPrefixTrace hOps shape ck detProver idx ch pref then
      let td0 := Classical.choose (Classical.choose_spec (Classical.choose_spec h))
      let (W_star, E_star) := yStar (ch.getD 0 0) (pref.take (ch.getD 0 0))
      let rX := ancVec hOps.modLimbs hOps.ofCanonical hOps.fallbackZero ch pref c 1 shape.numRoundsX
      let rY := ancVec hOps.modLimbs hOps.ofCanonical hOps.fallbackZero ch pref c (2 + shape.numRoundsX) shape.numRoundsY
      deg1Roots (td0.prf.vW - MLE.eval (W_star.extract 0 shape.paddedVarsHalf) (rY.extract 1))
        (td0.prf.vE - MLE.eval (E_star.extract 0 shape.paddedCons) rX)
    else ∅
  have hR := spartan_singleScalar_round_rbr_simple_le hOps shape ck detProver hQ hWF hK62 hUS
    idx (by dsimp only [idx]; omega) (by dsimp only [idx]; omega) 1 (by omega) (by omega) T
    (fun ch pref c => by dsimp only [T]; split_ifs; exact deg1Roots_card_le _ _; simp)
    (fun ch pref c1 c2 hag => by
      dsimp only [T]; split_ifs with h
      · have hcl := hasSpartanPrefixTrace_ch_len h
        have hRX := ancVec_congr hOps.modLimbs hOps.ofCanonical hOps.fallbackZero hag
          (offset := 1) (len := shape.numRoundsX) le_rfl (by dsimp only [idx] at hcl; omega)
        have hRY := ancVec_congr hOps.modLimbs hOps.ofCanonical hOps.fallbackZero hag
          (offset := 2 + shape.numRoundsX) (len := shape.numRoundsY) (by omega) (by dsimp only [idx] at hcl; omega)
        rw [hRX, hRY]
      · rfl)
    (fun ch pref c1 c2 hdec hext => by
      dsimp only [T]; split_ifs with h
      · have hcl := hasSpartanPrefixTrace_ch_len h
        have hRX := ancVec_decExt hOps.modLimbs hOps.ofCanonical hOps.fallbackZero hdec hext
          (offset := 1) (len := shape.numRoundsX) le_rfl (by dsimp only [idx] at hcl; omega)
        have hRY := ancVec_decExt hOps.modLimbs hOps.ofCanonical hOps.fallbackZero hdec hext
          (offset := 2 + shape.numRoundsX) (len := shape.numRoundsY) (by omega) (by dsimp only [idx] at hcl; omega)
        rw [hRX, hRY]
      · rfl)
  refine (prEvent_mono _ _ _ fun ω ⟨hFr, v, hRun, td, hIncA, hNe5, hEq5⟩ => ?_).trans hR
  have hIncCh := spartan_inc_take_of_alpha td.df (idx := idx.val) (by dsimp only [idx]; omega) hIncA
  refine ⟨hFr, v, hRun, td, hIncCh, ?_⟩
  have hHas : HasSpartanPrefixTrace hOps shape ck detProver idx
      (td.df.toStage4.slotsThroughC.take (idx.val + 1))
      (ω.take (td.df.toStage4.slotsThroughC.getD idx.val 0)) := ⟨ω, v, td, hIncCh, rfl, rfl⟩
  dsimp only [T]
  rw [dite_eq_left hHas]
  set td0 := Classical.choose (Classical.choose_spec (Classical.choose_spec hHas))
  have htd0 := Classical.choose_spec (Classical.choose_spec (Classical.choose_spec hHas))
  have hMsgs := spartan_trace_prefix_msgs_eq hOps shape ck detProver idx td0 td htd0.1 htd0.2.1
    (fun i hi => getD_eq_of_take_eq (htd0.2.2.trans (congrArg (fun n => ω.take n) (hasSpartanPrefixTrace_slot_eq htd0.2.1).symm)) hi)
  have hAnc := spartan_anc_eq_trace hOps shape ck detProver td idx (by dsimp only [idx]; omega) hIncCh
  have hYS := yStar_eq_of_strictlyInc_take td.df yStar ω (by dsimp only [idx]; omega)
    (by dsimp only [idx]; omega) hIncCh
  have hSlot := spartan_slotsThroughC_getD_stages123 td.df
  have hRXEq : ancVec hOps.modLimbs hOps.ofCanonical hOps.fallbackZero
      (td.df.toStage4.slotsThroughC.take (idx.val + 1))
      (ω.take (td.df.toStage4.slotsThroughC.getD idx.val 0))
      (detEval (fun _ d => d) default ω (spartanProgDet (C := C) trOps shape ck detProver) ∅ (fun _ => none) #[]).2.1
      1 shape.numRoundsX = td.df.rX := by
    refine Array.ext (by simp [ancVec, td.hRXSz]) fun i hi1 hi2 => ?_
    exact hAnc.2.1 shape.numRoundsX le_rfl (by dsimp only [idx]; omega) i (by simpa [ancVec] using hi1)
  have hRYEq : ancVec hOps.modLimbs hOps.ofCanonical hOps.fallbackZero
      (td.df.toStage4.slotsThroughC.take (idx.val + 1))
      (ω.take (td.df.toStage4.slotsThroughC.getD idx.val 0))
      (detEval (fun _ d => d) default ω (spartanProgDet (C := C) trOps shape ck detProver) ∅ (fun _ => none) #[]).2.1
      (2 + shape.numRoundsX) shape.numRoundsY = td.df.rY := by
    refine Array.ext (by simp [ancVec, td.hRYSz]) fun i hi1 hi2 => ?_
    exact hAnc.2.2.2.1 shape.numRoundsY le_rfl (by dsimp only [idx]; omega) i (by simpa [ancVec] using hi1)
  have hvEEq := (hMsgs.2.2.1 (by dsimp only [idx]; omega)).2.2.2
  have hvWEq := hMsgs.2.2.2.2.1 (by dsimp only [idx]; omega)
  have hValEq : spartanDecodeSeed hOps.modLimbs hOps.ofCanonical hOps.fallbackZero false
      (detEval (fun _ d => d) default ω (spartanProgDet (C := C) trOps shape ck detProver) ∅ (fun _ => none) #[]).2.1
      (ω.getD (td.df.toStage4.slotsThroughC.getD idx.val 0) default) = td.df.beta := by
    dsimp only [idx]; rw [hSlot.2.2.2.2.1, ← evalExpandDigest_zero_eq_spartanDecodeSeed, ← td.hEvalBeta]
  rw [hValEq, hYS, hRXEq, hRYEq, hvWEq, hvEEq]
  refine mem_deg1Roots ?_ hEq5
  rcases hNe5 with hW | hE
  · exact Or.inl (sub_ne_zero.mpr hW)
  · exact Or.inr (sub_ne_zero.mpr hE)

/-- Disjunct 6 RBR bound: batch sumcheck mismatch at round `j : Fin shape.numRoundsK`. -/
lemma spartan_disjunct6_rbr_le
    {F Comm Jac CK StdInst RelInst G : Type}
    [FieldModel F] [Fintype F] [DecidableEq F] [TranscriptField F] [AddCommGroup G]
    [C : LawfulCommitmentCurve F Comm Jac CK StdInst RelInst G]
    {trOps : ROTranscriptOps F Comm}
    (hOps : LawfulROTranscriptOps F Comm C.ipaOps.affineIsOnCurve trOps)
    (shape : R1CSShape F) (ck : CK) {Q : Nat}
    (detProver : OracleComp Sha256ROSpec (ROTranscript × RelInst × RelaxedR1CSSNARK Comm F))
    (hQ : detProver.IsTotalQueryBound Q)
    (hWF : shape.isWellFormed = true)
    (hK62 : shape.numRoundsK ≤ 62)
    (hUS : Q + spartanVerifQueryBound shape < 182 * 2 ^ 121)
    (yStar : Nat → List Digest32 → Array F × Array F)
    (j : Fin shape.numRoundsK) :
    Pr{let ω ← sampleList (Ans := Digest32) (Q + spartanVerifQueryBound shape)}[
      (freeze512Eval hOps.modLimbs ω (spartanProgDet (C := C) trOps shape ck detProver) {}).2.frozen = ∅ ∧
      ∃ v, runView (spartanProgDet (C := C) trOps shape ck detProver) ω = some v ∧
        ∃ td : SpartanTraceData (C := C) hOps shape ck detProver ω v,
          listStrictlyInc td.df.toStage4.slotsThroughAlpha = true ∧
          let (W_star, E_star) := yStar td.df.rootSlot (ω.take td.df.rootSlot)
          let bW := EqPoly.evals (MLE.liftPointMSB shape.numRoundsK (td.df.rY.extract 1))
          let bE := EqPoly.evals (MLE.liftPointMSB shape.numRoundsK td.df.rX)
          let claim_j := sumcheckClaimAt UniPolyDeg2.eval td.prf.batchProof.polys td.df.rU
            (td.prf.vW + td.df.beta * td.prf.vE) j.val
          let pP := (td.prf.batchProof.polys[j.val]'(by have := td.hBatchSz; omega)).toPolynomial claim_j
          let tP := batchRoundPoly
            (Sumcheck.foldBindFirst W_star td.df.rU j.val)
            (Sumcheck.foldBindFirst E_star td.df.rU j.val)
            (Sumcheck.foldBindFirst bW td.df.rU j.val)
            (Sumcheck.foldBindFirst bE td.df.rU j.val) td.df.beta (2 ^ (shape.numRoundsK - 1 - j.val))
          pP ≠ tP ∧ pP.eval (td.df.rU.getD j.val 0) = tP.eval (td.df.rU.getD j.val 0) ∧
            pP.natDegree ≤ 2 ∧ tP.natDegree ≤ 2] ≤
      ((204 : Nat) : ℝ≥0∞) * (Q + 1 : ℝ≥0∞) / ((FieldModel.modulus F - 1 : Nat) : ℝ≥0∞) := by
  classical
  let idx : Fin (spartanNumRatchets shape) :=
    ⟨3 + shape.numRoundsX + shape.numRoundsY + j.val, by dsimp only [spartanNumRatchets]; omega⟩
  let T : List Nat → List Digest32 → Sha256ROSpec.QueryCache → Finset F := fun ch pref c =>
    if h : HasSpartanPrefixTrace hOps shape ck detProver idx ch pref then
      let td0 := Classical.choose (Classical.choose_spec (Classical.choose_spec h))
      let (W_star, E_star) := yStar (ch.getD 0 0) (pref.take (ch.getD 0 0))
      let rX := ancVec hOps.modLimbs hOps.ofCanonical hOps.fallbackZero ch pref c 1 shape.numRoundsX
      let rY := ancVec hOps.modLimbs hOps.ofCanonical hOps.fallbackZero ch pref c (2 + shape.numRoundsX) shape.numRoundsY
      let beta := ancScalar hOps.modLimbs hOps.ofCanonical hOps.fallbackZero ch pref c
        (2 + shape.numRoundsX + shape.numRoundsY)
      let rUPref := ancVec hOps.modLimbs hOps.ofCanonical hOps.fallbackZero ch pref c
        (3 + shape.numRoundsX + shape.numRoundsY) j.val
      let bW := EqPoly.evals (MLE.liftPointMSB shape.numRoundsK (rY.extract 1))
      let bE := EqPoly.evals (MLE.liftPointMSB shape.numRoundsK rX)
      let claim_j := sumcheckClaimAt UniPolyDeg2.eval td0.prf.batchProof.polys rUPref
        (td0.prf.vW + beta * td0.prf.vE) j.val
      let pP := (td0.prf.batchProof.polys[j.val]'(by have := td0.hBatchSz; omega)).toPolynomial claim_j
      let tP := batchRoundPoly
        (Sumcheck.foldBindFirst W_star rUPref j.val)
        (Sumcheck.foldBindFirst E_star rUPref j.val)
        (Sumcheck.foldBindFirst bW rUPref j.val)
        (Sumcheck.foldBindFirst bE rUPref j.val) beta (2 ^ (shape.numRoundsK - 1 - j.val))
      polyDiffRoots 2 pP tP
    else ∅
  have hR := spartan_singleScalar_round_rbr_simple_le hOps shape ck detProver hQ hWF hK62 hUS
    idx (by dsimp only [idx]; omega) (by dsimp only [idx]; omega) 2 (by omega) (by omega) T
    (fun ch pref c => by dsimp only [T]; split_ifs; exact polyDiffRoots_card_le 2 _ _; simp)
    (fun ch pref c1 c2 hag => by
      dsimp only [T]; split_ifs with h
      · have hcl := hasSpartanPrefixTrace_ch_len h
        have hRX := ancVec_congr hOps.modLimbs hOps.ofCanonical hOps.fallbackZero hag
          (offset := 1) (len := shape.numRoundsX) le_rfl (by dsimp only [idx] at hcl; omega)
        have hRY := ancVec_congr hOps.modLimbs hOps.ofCanonical hOps.fallbackZero hag
          (offset := 2 + shape.numRoundsX) (len := shape.numRoundsY) (by omega) (by dsimp only [idx] at hcl; omega)
        have hB := ancScalar_congr hOps.modLimbs hOps.ofCanonical hOps.fallbackZero hag
          (m := 2 + shape.numRoundsX + shape.numRoundsY) (by omega) (by dsimp only [idx] at hcl; omega)
        have hRU := ancVec_congr hOps.modLimbs hOps.ofCanonical hOps.fallbackZero hag
          (offset := 3 + shape.numRoundsX + shape.numRoundsY) (len := j.val) (by omega) (by dsimp only [idx] at hcl; omega)
        rw [hRX, hRY, hB, hRU]
      · rfl)
    (fun ch pref c1 c2 hdec hext => by
      dsimp only [T]; split_ifs with h
      · have hcl := hasSpartanPrefixTrace_ch_len h
        have hRX := ancVec_decExt hOps.modLimbs hOps.ofCanonical hOps.fallbackZero hdec hext
          (offset := 1) (len := shape.numRoundsX) le_rfl (by dsimp only [idx] at hcl; omega)
        have hRY := ancVec_decExt hOps.modLimbs hOps.ofCanonical hOps.fallbackZero hdec hext
          (offset := 2 + shape.numRoundsX) (len := shape.numRoundsY) (by omega) (by dsimp only [idx] at hcl; omega)
        have hB := ancScalar_decExt hOps.modLimbs hOps.ofCanonical hOps.fallbackZero hdec hext
          (m := 2 + shape.numRoundsX + shape.numRoundsY) (by omega) (by dsimp only [idx] at hcl; omega)
        have hRU := ancVec_decExt hOps.modLimbs hOps.ofCanonical hOps.fallbackZero hdec hext
          (offset := 3 + shape.numRoundsX + shape.numRoundsY) (len := j.val) (by omega) (by dsimp only [idx] at hcl; omega)
        rw [hRX, hRY, hB, hRU]
      · rfl)
  refine (prEvent_mono _ _ _ fun ω ⟨hFr, v, hRun, td, hIncA, hneP, hevP, hdpP, hdtP⟩ => ?_).trans hR
  have hIncCh := spartan_inc_take_of_alpha td.df (idx := idx.val) (by dsimp only [idx]; omega) hIncA
  refine ⟨hFr, v, hRun, td, hIncCh, ?_⟩
  have hHas : HasSpartanPrefixTrace hOps shape ck detProver idx
      (td.df.toStage4.slotsThroughC.take (idx.val + 1))
      (ω.take (td.df.toStage4.slotsThroughC.getD idx.val 0)) := ⟨ω, v, td, hIncCh, rfl, rfl⟩
  dsimp only [T]
  rw [dite_eq_left hHas]
  set td0 := Classical.choose (Classical.choose_spec (Classical.choose_spec hHas))
  have htd0 := Classical.choose_spec (Classical.choose_spec (Classical.choose_spec hHas))
  have hMsgs := spartan_trace_prefix_msgs_eq hOps shape ck detProver idx td0 td htd0.1 htd0.2.1
    (fun i hi => getD_eq_of_take_eq (htd0.2.2.trans (congrArg (fun n => ω.take n) (hasSpartanPrefixTrace_slot_eq htd0.2.1).symm)) hi)
  have hAnc := spartan_anc_eq_trace hOps shape ck detProver td idx (by dsimp only [idx]; omega) hIncCh
  have hYS := yStar_eq_of_strictlyInc_take td.df yStar ω (by dsimp only [idx]; omega)
    (by dsimp only [idx]; omega) hIncCh
  have hSlot := spartan_slotsThroughC_getD_stages123 td.df
  have hRXEq : ancVec hOps.modLimbs hOps.ofCanonical hOps.fallbackZero
      (td.df.toStage4.slotsThroughC.take (idx.val + 1))
      (ω.take (td.df.toStage4.slotsThroughC.getD idx.val 0))
      (detEval (fun _ d => d) default ω (spartanProgDet (C := C) trOps shape ck detProver) ∅ (fun _ => none) #[]).2.1
      1 shape.numRoundsX = td.df.rX := by
    refine Array.ext (by simp [ancVec, td.hRXSz]) fun i hi1 hi2 => ?_
    exact hAnc.2.1 shape.numRoundsX le_rfl (by dsimp only [idx]; omega) i (by simpa [ancVec] using hi1)
  have hRYEq : ancVec hOps.modLimbs hOps.ofCanonical hOps.fallbackZero
      (td.df.toStage4.slotsThroughC.take (idx.val + 1))
      (ω.take (td.df.toStage4.slotsThroughC.getD idx.val 0))
      (detEval (fun _ d => d) default ω (spartanProgDet (C := C) trOps shape ck detProver) ∅ (fun _ => none) #[]).2.1
      (2 + shape.numRoundsX) shape.numRoundsY = td.df.rY := by
    refine Array.ext (by simp [ancVec, td.hRYSz]) fun i hi1 hi2 => ?_
    exact hAnc.2.2.2.1 shape.numRoundsY le_rfl (by dsimp only [idx]; omega) i (by simpa [ancVec] using hi1)
  have hBetaEq := hAnc.2.2.2.2.1 (by dsimp only [idx]; omega)
  have hvEEq := (hMsgs.2.2.1 (by dsimp only [idx]; omega)).2.2.2
  have hvWEq := hMsgs.2.2.2.2.1 (by dsimp only [idx]; omega)
  have hClaimEq : sumcheckClaimAt UniPolyDeg2.eval td0.prf.batchProof.polys
      (ancVec hOps.modLimbs hOps.ofCanonical hOps.fallbackZero
        (td.df.toStage4.slotsThroughC.take (idx.val + 1))
        (ω.take (td.df.toStage4.slotsThroughC.getD idx.val 0))
        (detEval (fun _ d => d) default ω (spartanProgDet (C := C) trOps shape ck detProver) ∅ (fun _ => none) #[]).2.1
        (3 + shape.numRoundsX + shape.numRoundsY) j.val)
      (td.prf.vW + td.df.beta * td.prf.vE) j.val =
      sumcheckClaimAt UniPolyDeg2.eval td.prf.batchProof.polys td.df.rU
        (td.prf.vW + td.df.beta * td.prf.vE) j.val := by
    refine sumcheckClaimAt_congr UniPolyDeg2.eval _ _ _ _ _ j.val
      (by rw [td0.hBatchSz]; omega) (by rw [td.hBatchSz]; omega)
      (fun i hi => hMsgs.2.2.2.2.2.1 ⟨i, by omega⟩ (by dsimp only [idx]; omega)) (fun i hi => ?_)
    have h1 := hAnc.2.2.2.2.2 j.val (le_of_lt j.isLt) (by dsimp only [idx]; omega) i hi
    simp only [Array.getD, ancVec, Array.size_ofFn, hi, ↓reduceDIte, td.hRUSz,
      show i < shape.numRoundsK by omega] at h1 ⊢
    exact h1
  have hFoldEq : ∀ (vA : Array F),
      Sumcheck.foldBindFirst vA
        (ancVec hOps.modLimbs hOps.ofCanonical hOps.fallbackZero
          (td.df.toStage4.slotsThroughC.take (idx.val + 1))
          (ω.take (td.df.toStage4.slotsThroughC.getD idx.val 0))
          (detEval (fun _ d => d) default ω (spartanProgDet (C := C) trOps shape ck detProver) ∅ (fun _ => none) #[]).2.1
          (3 + shape.numRoundsX + shape.numRoundsY) j.val) j.val =
      Sumcheck.foldBindFirst vA td.df.rU j.val := fun vA =>
    foldBindFirst_congr vA _ _ j.val (by simp [ancVec]) (by rw [td.hRUSz]; omega)
      (fun i hi => hAnc.2.2.2.2.2 j.val (le_of_lt j.isLt) (by dsimp only [idx]; omega) i hi)
  have hPolyEq : td0.prf.batchProof.polys[j.val]'(by have := td0.hBatchSz; omega) =
      td.prf.batchProof.polys[j.val]'(by have := td.hBatchSz; omega) :=
    hMsgs.2.2.2.2.2.1 j (by dsimp only [idx]; omega)
  have hValEq : spartanDecodeSeed hOps.modLimbs hOps.ofCanonical hOps.fallbackZero false
      (detEval (fun _ d => d) default ω (spartanProgDet (C := C) trOps shape ck detProver) ∅ (fun _ => none) #[]).2.1
      (ω.getD (td.df.toStage4.slotsThroughC.getD idx.val 0) default) = td.df.rU.getD j.val 0 := by
    dsimp only [idx]; rw [hSlot.2.2.2.2.2.1 j, ← evalExpandDigest_zero_eq_spartanDecodeSeed, ← td.hEvalRU j]
  rw [hValEq, hYS, hRXEq, hRYEq, hBetaEq, hvWEq, hvEEq, hClaimEq, hPolyEq,
    hFoldEq, hFoldEq, hFoldEq, hFoldEq]
  exact mem_polyDiffRoots hneP hevP hdpP hdtP

/-- Disjunct 7 RBR bound: `alpha` degree-1 linear-combination collision. -/
lemma spartan_disjunct7_rbr_le
    {F Comm Jac CK StdInst RelInst G : Type}
    [FieldModel F] [Fintype F] [DecidableEq F] [TranscriptField F] [AddCommGroup G]
    [C : LawfulCommitmentCurve F Comm Jac CK StdInst RelInst G]
    {trOps : ROTranscriptOps F Comm}
    (hOps : LawfulROTranscriptOps F Comm C.ipaOps.affineIsOnCurve trOps)
    (shape : R1CSShape F) (ck : CK) {Q : Nat}
    (detProver : OracleComp Sha256ROSpec (ROTranscript × RelInst × RelaxedR1CSSNARK Comm F))
    (hQ : detProver.IsTotalQueryBound Q)
    (hWF : shape.isWellFormed = true)
    (hK62 : shape.numRoundsK ≤ 62)
    (hUS : Q + spartanVerifQueryBound shape < 182 * 2 ^ 121)
    (yStar : Nat → List Digest32 → Array F × Array F) :
    Pr{let ω ← sampleList (Ans := Digest32) (Q + spartanVerifQueryBound shape)}[
      (freeze512Eval hOps.modLimbs ω (spartanProgDet (C := C) trOps shape ck detProver) {}).2.frozen = ∅ ∧
      ∃ v, runView (spartanProgDet (C := C) trOps shape ck detProver) ω = some v ∧
        ∃ td : SpartanTraceData (C := C) hOps shape ck detProver ω v,
          listStrictlyInc td.df.toStage4.slotsThroughAlpha = true ∧
          let (W_star, E_star) := yStar td.df.rootSlot (ω.take td.df.rootSlot)
          (td.prf.wU ≠ MLE.eval W_star td.df.rU ∨ td.prf.eU ≠ MLE.eval E_star td.df.rU) ∧
          (td.prf.wU - MLE.eval W_star td.df.rU) + td.df.alpha * (td.prf.eU - MLE.eval E_star td.df.rU) = 0] ≤
      ((202 : Nat) : ℝ≥0∞) * (Q + 1 : ℝ≥0∞) / ((FieldModel.modulus F - 1 : Nat) : ℝ≥0∞) := by
  classical
  let idx : Fin (spartanNumRatchets shape) :=
    ⟨3 + shape.numRoundsX + shape.numRoundsY + shape.numRoundsK, by dsimp only [spartanNumRatchets]; omega⟩
  let T : List Nat → List Digest32 → Sha256ROSpec.QueryCache → Finset F := fun ch pref c =>
    if h : HasSpartanPrefixTrace hOps shape ck detProver idx ch pref then
      let td0 := Classical.choose (Classical.choose_spec (Classical.choose_spec h))
      let (W_star, E_star) := yStar (ch.getD 0 0) (pref.take (ch.getD 0 0))
      let rU := ancVec hOps.modLimbs hOps.ofCanonical hOps.fallbackZero ch pref c
        (3 + shape.numRoundsX + shape.numRoundsY) shape.numRoundsK
      deg1Roots (td0.prf.wU - MLE.eval W_star rU) (td0.prf.eU - MLE.eval E_star rU)
    else ∅
  have hR := spartan_singleScalar_round_rbr_simple_le hOps shape ck detProver hQ hWF hK62 hUS
    idx (by dsimp only [idx]; omega) (by dsimp only [idx]; omega) 1 (by omega) (by omega) T
    (fun ch pref c => by dsimp only [T]; split_ifs; exact deg1Roots_card_le _ _; simp)
    (fun ch pref c1 c2 hag => by
      dsimp only [T]; split_ifs with h
      · have hcl := hasSpartanPrefixTrace_ch_len h
        have hRU := ancVec_congr hOps.modLimbs hOps.ofCanonical hOps.fallbackZero hag
          (offset := 3 + shape.numRoundsX + shape.numRoundsY) (len := shape.numRoundsK)
          (by omega) (by dsimp only [idx] at hcl; omega)
        rw [hRU]
      · rfl)
    (fun ch pref c1 c2 hdec hext => by
      dsimp only [T]; split_ifs with h
      · have hcl := hasSpartanPrefixTrace_ch_len h
        have hRU := ancVec_decExt hOps.modLimbs hOps.ofCanonical hOps.fallbackZero hdec hext
          (offset := 3 + shape.numRoundsX + shape.numRoundsY) (len := shape.numRoundsK)
          (by omega) (by dsimp only [idx] at hcl; omega)
        rw [hRU]
      · rfl)
  refine (prEvent_mono _ _ _ fun ω ⟨hFr, v, hRun, td, hIncA, hNe7, hEq7⟩ => ?_).trans hR
  have hIncCh := spartan_inc_take_of_alpha td.df (idx := idx.val) (by dsimp only [idx]; omega) hIncA
  refine ⟨hFr, v, hRun, td, hIncCh, ?_⟩
  have hHas : HasSpartanPrefixTrace hOps shape ck detProver idx
      (td.df.toStage4.slotsThroughC.take (idx.val + 1))
      (ω.take (td.df.toStage4.slotsThroughC.getD idx.val 0)) := ⟨ω, v, td, hIncCh, rfl, rfl⟩
  dsimp only [T]
  rw [dite_eq_left hHas]
  set td0 := Classical.choose (Classical.choose_spec (Classical.choose_spec hHas))
  have htd0 := Classical.choose_spec (Classical.choose_spec (Classical.choose_spec hHas))
  have hMsgs := spartan_trace_prefix_msgs_eq hOps shape ck detProver idx td0 td htd0.1 htd0.2.1
    (fun i hi => getD_eq_of_take_eq (htd0.2.2.trans (congrArg (fun n => ω.take n) (hasSpartanPrefixTrace_slot_eq htd0.2.1).symm)) hi)
  have hAnc := spartan_anc_eq_trace hOps shape ck detProver td idx (by dsimp only [idx]; omega) hIncCh
  have hYS := yStar_eq_of_strictlyInc_take td.df yStar ω (by dsimp only [idx]; omega)
    (by dsimp only [idx]; omega) hIncCh
  have hSlot := spartan_slotsThroughC_getD_stages123 td.df
  have hRUEq : ancVec hOps.modLimbs hOps.ofCanonical hOps.fallbackZero
      (td.df.toStage4.slotsThroughC.take (idx.val + 1))
      (ω.take (td.df.toStage4.slotsThroughC.getD idx.val 0))
      (detEval (fun _ d => d) default ω (spartanProgDet (C := C) trOps shape ck detProver) ∅ (fun _ => none) #[]).2.1
      (3 + shape.numRoundsX + shape.numRoundsY) shape.numRoundsK = td.df.rU := by
    refine Array.ext (by simp [ancVec, td.hRUSz]) fun i hi1 hi2 => ?_
    exact hAnc.2.2.2.2.2 shape.numRoundsK le_rfl (by dsimp only [idx]; omega) i (by simpa [ancVec] using hi1)
  have hwueu := hMsgs.2.2.2.2.2.2 (by dsimp only [idx]; omega)
  have hValEq : spartanDecodeSeed hOps.modLimbs hOps.ofCanonical hOps.fallbackZero false
      (detEval (fun _ d => d) default ω (spartanProgDet (C := C) trOps shape ck detProver) ∅ (fun _ => none) #[]).2.1
      (ω.getD (td.df.toStage4.slotsThroughC.getD idx.val 0) default) = td.df.alpha := by
    dsimp only [idx]; rw [hSlot.2.2.2.2.2.2, ← evalExpandDigest_zero_eq_spartanDecodeSeed, ← td.hEvalAlpha]
  rw [hValEq, hYS, hRUEq, hwueu.1, hwueu.2]
  refine mem_deg1Roots ?_ hEq7
  rcases hNe7 with hW | hE
  · exact Or.inl (sub_ne_zero.mpr hW)
  · exact Or.inr (sub_ne_zero.mpr hE)

end SpartanAux

/-- **Stages 1–3 + `alpha` ROM RBR Soundness Bound** for `RelaxedR1CSSNARK`:
for ANY prefix-only candidate map `yStar b (ω.take b) = (W_star, E_star)`, under `rootExpHit = false`
and strictly increasing `slotsThroughAlpha`, the probability that the prover produces a valid Spartan
transcript whose extracted `(W_star, E_star)` fails `SatRelaxedConstraints` yet satisfies the Stage-4
batched evaluation identity `⟨W_star, eq(rU)⟩ + alpha * ⟨E_star, eq(rU)⟩ = wU + alpha * eU` is bounded by
`((207 * sX + 204 * sY + 204 * k + 608) * (Q + 1)) / (FieldModel.modulus F - 1) +
(Q + spartanVerifQueryBound shape) * (1 / 2) ^ 512`. -/
theorem spartan_rom_stages123_rbr_le
    {F Comm Jac CK StdInst RelInst G : Type}
    [FieldModel F] [Fintype F] [DecidableEq F] [TranscriptField F] [AddCommGroup G]
    [C : LawfulCommitmentCurve F Comm Jac CK StdInst RelInst G]
    {trOps : ROTranscriptOps F Comm}
    (hOps : LawfulROTranscriptOps F Comm C.ipaOps.affineIsOnCurve trOps)
    (shape : R1CSShape F) (ck : CK) {Q : Nat}
    (detProver : OracleComp Sha256ROSpec (ROTranscript × RelInst × RelaxedR1CSSNARK Comm F))
    (hQ : detProver.IsTotalQueryBound Q)
    (hWF : shape.isWellFormed = true)
    (hK62 : shape.numRoundsK ≤ 62)
    (hUS : Q + spartanVerifQueryBound shape < 182 * 2 ^ 121)
    (yStar : Nat → List Digest32 → Array F × Array F) :
    Pr{let ω ← sampleList (Ans := Digest32) (Q + spartanVerifQueryBound shape)}[
      (spartanCombEval ω (spartanProgDet (C := C) trOps shape ck detProver) {}).2.rootExpHit = false ∧
      ∃ v, runView (spartanProgDet (C := C) trOps shape ck detProver) ω = some v ∧
        ∃ td : SpartanTraceData (C := C) hOps shape ck detProver ω v,
          listStrictlyInc td.df.toStage4.slotsThroughAlpha = true ∧
          let (W_star, E_star) := yStar td.df.rootSlot (ω.take td.df.rootSlot)
          W_star.size = 2 ^ shape.numRoundsK ∧
          E_star.size = 2 ^ shape.numRoundsK ∧
          ¬ shape.SatRelaxedConstraints (W_star.extract 0 shape.numAux) (E_star.extract 0 shape.numCons)
              (C.rnifsOps.instU td.U) (C.rnifsOps.instX td.U) ∧
          MLE.innerProd W_star (EqPoly.evals td.df.rU) +
              td.df.alpha * MLE.innerProd E_star (EqPoly.evals td.df.rU) =
            td.prf.wU + td.df.alpha * td.prf.eU] ≤
      ((207 * shape.numRoundsX + 204 * shape.numRoundsY + 204 * shape.numRoundsK + 608 : Nat) : ℝ≥0∞) *
        (Q + 1 : ℝ≥0∞) / ((FieldModel.modulus F - 1 : Nat) : ℝ≥0∞) +
      ((Q + spartanVerifQueryBound shape : Nat) : ℝ≥0∞) * (1 / 2 : ℝ≥0∞) ^ 512 := by
  let : MeasurableSpace (List Digest32) := ⊤
  set N_max := Q + spartanVerifQueryBound shape
  set progDet := spartanProgDet (C := C) trOps shape ck detProver
  have hQG : progDet.IsTotalQueryBound N_max := isTotalQueryBound_spartanProgDet hOps shape ck detProver hQ
  have hMod : hOps.modLimbs.toNat = FieldModel.modulus F := hOps.modLimbs_toNat
  have hBound : FieldModel.modulus F < 2 ^ 255 := hMod ▸ hOps.modLimbs_lt
  have h254 : 2 ^ 254 < FieldModel.modulus F := hOps.two_pow_254_lt_mod
  have hUnionOr : ∀ (P R : List Digest32 → Prop),
      Pr{let ω ← sampleList (Ans := Digest32) N_max}[P ω ∨ R ω] ≤
      Pr{let ω ← sampleList (Ans := Digest32) N_max}[P ω] +
      Pr{let ω ← sampleList (Ans := Digest32) N_max}[R ω] := fun P R => by
    simp_rw [prEvent_eq_evalDist_of_discrete]
    exact MeasureTheory.measure_union_le _ _
  have hB0 := SpartanAux.prEvent_freeze512_nonempty_le hOps.modLimbs (FieldModel.modulus F)
    hMod hBound h254 progDet hQG
  have hB1 := SpartanAux.spartan_outerTau_rbr_le hOps shape ck detProver hQ hWF hK62 yStar
  have hB2 : Pr{let ω ← sampleList (Ans := Digest32) N_max}[
        ∃ j : Fin shape.numRoundsX,
          (SpartanAux.freeze512Eval hOps.modLimbs ω progDet {}).2.frozen = ∅ ∧
          ∃ v, runView progDet ω = some v ∧
            ∃ td : SpartanTraceData (C := C) hOps shape ck detProver ω v,
              listStrictlyInc td.df.toStage4.slotsThroughAlpha = true ∧
              let (W_star, E_star) := yStar td.df.rootSlot (ω.take td.df.rootSlot)
              let u := C.rnifsOps.instU td.U
              let X := C.rnifsOps.instX td.U
              let z0 := R1CSShape.assembleRelaxed (W_star.extract 0 shape.numAux) u X
              let az := SpartanAux.paddedMatEval shape shape.r1cs.a z0
              let bz := SpartanAux.paddedMatEval shape shape.r1cs.b z0
              let cz := SpartanAux.paddedMatEval shape shape.r1cs.c z0
              let ePadM := E_star.extract 0 shape.paddedCons
              let claim_j := SpartanAux.sumcheckClaimAt UniPolyDeg3.eval td.prf.outerProof.polys td.df.rX 0 j.val
              let pP := (td.prf.outerProof.polys[j.val]'(by have := td.hOutSz; omega)).toPolynomial claim_j
              let tP := outerRoundPoly
                (Sumcheck.foldBindFirst (EqPoly.evals td.df.tau) td.df.rX j.val)
                (Sumcheck.foldBindFirst az td.df.rX j.val)
                (Sumcheck.foldBindFirst bz td.df.rX j.val)
                (Sumcheck.foldBindFirst cz td.df.rX j.val)
                (Sumcheck.foldBindFirst ePadM td.df.rX j.val) u (2 ^ (shape.numRoundsX - 1 - j.val))
              pP ≠ tP ∧ pP.eval (td.df.rX.getD j.val 0) = tP.eval (td.df.rX.getD j.val 0) ∧
                pP.natDegree ≤ 3 ∧ tP.natDegree ≤ 3] ≤
      ((206 * shape.numRoundsX : Nat) : ℝ≥0∞) * (Q + 1 : ℝ≥0∞) / ((FieldModel.modulus F - 1 : Nat) : ℝ≥0∞) := by
    refine (SpartanAux.prEvent_exists_fin_le _ _).trans ?_
    refine (Finset.sum_le_sum fun j _ =>
      SpartanAux.spartan_disjunct2_rbr_le hOps shape ck detProver hQ hWF hK62 hUS yStar j).trans_eq ?_
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← mul_div_assoc, ← mul_assoc]
    congr 1; congr 1; push_cast; ring
  have hB3 := SpartanAux.spartan_disjunct3_rbr_le hOps shape ck detProver hQ hWF hK62 hUS yStar
  have hB4 : Pr{let ω ← sampleList (Ans := Digest32) N_max}[
        ∃ j : Fin shape.numRoundsY,
          (SpartanAux.freeze512Eval hOps.modLimbs ω progDet {}).2.frozen = ∅ ∧
          ∃ v, runView progDet ω = some v ∧
            ∃ td : SpartanTraceData (C := C) hOps shape ck detProver ω v,
              listStrictlyInc td.df.toStage4.slotsThroughAlpha = true ∧
              let (W_star, _) := yStar td.df.rootSlot (ω.take td.df.rootSlot)
              let wPadH := W_star.extract 0 shape.paddedVarsHalf
              let zFull := MLE.assembleSplitZ shape wPadH (C.rnifsOps.instU td.U) (C.rnifsOps.instX td.U)
              let rowComb := MLE.buildBoundMatrixRowComb shape (EqPoly.evals td.df.rX) td.df.rIn
              let claim_j := SpartanAux.sumcheckClaimAt UniPolyDeg2.eval td.prf.innerProof.polys td.df.rY
                (td.prf.vA + td.df.rIn * td.prf.vB + td.df.rIn * td.df.rIn * td.prf.vC) j.val
              let pP := (td.prf.innerProof.polys[j.val]'(by have := td.hInSz; omega)).toPolynomial claim_j
              let tP := productRoundPoly
                (Sumcheck.foldBindFirst rowComb td.df.rY j.val)
                (Sumcheck.foldBindFirst zFull td.df.rY j.val) (2 ^ (shape.numRoundsY - 1 - j.val))
              pP ≠ tP ∧ pP.eval (td.df.rY.getD j.val 0) = tP.eval (td.df.rY.getD j.val 0) ∧
                pP.natDegree ≤ 2 ∧ tP.natDegree ≤ 2] ≤
      ((204 * shape.numRoundsY : Nat) : ℝ≥0∞) * (Q + 1 : ℝ≥0∞) / ((FieldModel.modulus F - 1 : Nat) : ℝ≥0∞) := by
    refine (SpartanAux.prEvent_exists_fin_le _ _).trans ?_
    refine (Finset.sum_le_sum fun j _ =>
      SpartanAux.spartan_disjunct4_rbr_le hOps shape ck detProver hQ hWF hK62 hUS yStar j).trans_eq ?_
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← mul_div_assoc, ← mul_assoc]
    congr 1; congr 1; push_cast; ring
  have hB5 := SpartanAux.spartan_disjunct5_rbr_le hOps shape ck detProver hQ hWF hK62 hUS yStar
  have hB6 : Pr{let ω ← sampleList (Ans := Digest32) N_max}[
        ∃ j : Fin shape.numRoundsK,
          (SpartanAux.freeze512Eval hOps.modLimbs ω progDet {}).2.frozen = ∅ ∧
          ∃ v, runView progDet ω = some v ∧
            ∃ td : SpartanTraceData (C := C) hOps shape ck detProver ω v,
              listStrictlyInc td.df.toStage4.slotsThroughAlpha = true ∧
              let (W_star, E_star) := yStar td.df.rootSlot (ω.take td.df.rootSlot)
              let bW := EqPoly.evals (MLE.liftPointMSB shape.numRoundsK (td.df.rY.extract 1))
              let bE := EqPoly.evals (MLE.liftPointMSB shape.numRoundsK td.df.rX)
              let claim_j := SpartanAux.sumcheckClaimAt UniPolyDeg2.eval td.prf.batchProof.polys td.df.rU
                (td.prf.vW + td.df.beta * td.prf.vE) j.val
              let pP := (td.prf.batchProof.polys[j.val]'(by have := td.hBatchSz; omega)).toPolynomial claim_j
              let tP := batchRoundPoly
                (Sumcheck.foldBindFirst W_star td.df.rU j.val)
                (Sumcheck.foldBindFirst E_star td.df.rU j.val)
                (Sumcheck.foldBindFirst bW td.df.rU j.val)
                (Sumcheck.foldBindFirst bE td.df.rU j.val) td.df.beta (2 ^ (shape.numRoundsK - 1 - j.val))
              pP ≠ tP ∧ pP.eval (td.df.rU.getD j.val 0) = tP.eval (td.df.rU.getD j.val 0) ∧
                pP.natDegree ≤ 2 ∧ tP.natDegree ≤ 2] ≤
      ((204 * shape.numRoundsK : Nat) : ℝ≥0∞) * (Q + 1 : ℝ≥0∞) / ((FieldModel.modulus F - 1 : Nat) : ℝ≥0∞) := by
    refine (SpartanAux.prEvent_exists_fin_le _ _).trans ?_
    refine (Finset.sum_le_sum fun j _ =>
      SpartanAux.spartan_disjunct6_rbr_le hOps shape ck detProver hQ hWF hK62 hUS yStar j).trans_eq ?_
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← mul_div_assoc, ← mul_assoc]
    congr 1; congr 1; push_cast; ring
  have hB7 := SpartanAux.spartan_disjunct7_rbr_le hOps shape ck detProver hQ hWF hK62 hUS yStar
  have hMono : Pr{let ω ← sampleList (Ans := Digest32) N_max}[
        (spartanCombEval ω progDet {}).2.rootExpHit = false ∧
        ∃ v, runView progDet ω = some v ∧
          ∃ td : SpartanTraceData (C := C) hOps shape ck detProver ω v,
            listStrictlyInc td.df.toStage4.slotsThroughAlpha = true ∧
            let (W_star, E_star) := yStar td.df.rootSlot (ω.take td.df.rootSlot)
            W_star.size = 2 ^ shape.numRoundsK ∧ E_star.size = 2 ^ shape.numRoundsK ∧
            ¬ shape.SatRelaxedConstraints (W_star.extract 0 shape.numAux) (E_star.extract 0 shape.numCons)
                (C.rnifsOps.instU td.U) (C.rnifsOps.instX td.U) ∧
            MLE.innerProd W_star (EqPoly.evals td.df.rU) +
                td.df.alpha * MLE.innerProd E_star (EqPoly.evals td.df.rU) =
              td.prf.wU + td.df.alpha * td.prf.eU] ≤
      Pr{let ω ← sampleList (Ans := Digest32) N_max}[
        (SpartanAux.freeze512Eval hOps.modLimbs ω progDet {}).2.frozen.Nonempty ∨
        ((spartanCombEval ω progDet {}).2.rootExpHit = false ∧
          ∃ v, runView progDet ω = some v ∧
            ∃ td : SpartanTraceData (C := C) hOps shape ck detProver ω v,
              let (W_star, E_star) := yStar td.df.rootSlot (ω.take td.df.rootSlot)
              W_star.size = 2 ^ shape.numRoundsK ∧ E_star.size = 2 ^ shape.numRoundsK ∧
              ¬ shape.SatRelaxedConstraints (W_star.extract 0 shape.numAux) (E_star.extract 0 shape.numCons)
                  (C.rnifsOps.instU td.U) (C.rnifsOps.instX td.U) ∧
              MLE.eval (SpartanAux.spartanResidualVec shape W_star E_star
                  (C.rnifsOps.instU td.U) (C.rnifsOps.instX td.U)) td.df.tau = 0) ∨
        (∃ j : Fin shape.numRoundsX,
          (SpartanAux.freeze512Eval hOps.modLimbs ω progDet {}).2.frozen = ∅ ∧
          ∃ v, runView progDet ω = some v ∧
            ∃ td : SpartanTraceData (C := C) hOps shape ck detProver ω v,
              listStrictlyInc td.df.toStage4.slotsThroughAlpha = true ∧
              let (W_star, E_star) := yStar td.df.rootSlot (ω.take td.df.rootSlot)
              let u := C.rnifsOps.instU td.U
              let X := C.rnifsOps.instX td.U
              let z0 := R1CSShape.assembleRelaxed (W_star.extract 0 shape.numAux) u X
              let az := SpartanAux.paddedMatEval shape shape.r1cs.a z0
              let bz := SpartanAux.paddedMatEval shape shape.r1cs.b z0
              let cz := SpartanAux.paddedMatEval shape shape.r1cs.c z0
              let ePadM := E_star.extract 0 shape.paddedCons
              let claim_j := SpartanAux.sumcheckClaimAt UniPolyDeg3.eval td.prf.outerProof.polys td.df.rX 0 j.val
              let pP := (td.prf.outerProof.polys[j.val]'(by have := td.hOutSz; omega)).toPolynomial claim_j
              let tP := outerRoundPoly
                (Sumcheck.foldBindFirst (EqPoly.evals td.df.tau) td.df.rX j.val)
                (Sumcheck.foldBindFirst az td.df.rX j.val)
                (Sumcheck.foldBindFirst bz td.df.rX j.val)
                (Sumcheck.foldBindFirst cz td.df.rX j.val)
                (Sumcheck.foldBindFirst ePadM td.df.rX j.val) u (2 ^ (shape.numRoundsX - 1 - j.val))
              pP ≠ tP ∧ pP.eval (td.df.rX.getD j.val 0) = tP.eval (td.df.rX.getD j.val 0) ∧
                pP.natDegree ≤ 3 ∧ tP.natDegree ≤ 3) ∨
        ((SpartanAux.freeze512Eval hOps.modLimbs ω progDet {}).2.frozen = ∅ ∧
          ∃ v, runView progDet ω = some v ∧
            ∃ td : SpartanTraceData (C := C) hOps shape ck detProver ω v,
              listStrictlyInc td.df.toStage4.slotsThroughAlpha = true ∧
              let (W_star, _) := yStar td.df.rootSlot (ω.take td.df.rootSlot)
              let z0 := R1CSShape.assembleRelaxed (W_star.extract 0 shape.numAux)
                (C.rnifsOps.instU td.U) (C.rnifsOps.instX td.U)
              let az := SpartanAux.paddedMatEval shape shape.r1cs.a z0
              let bz := SpartanAux.paddedMatEval shape shape.r1cs.b z0
              let cz := SpartanAux.paddedMatEval shape shape.r1cs.c z0
              (td.prf.vA ≠ MLE.eval az td.df.rX ∨ td.prf.vB ≠ MLE.eval bz td.df.rX ∨ td.prf.vC ≠ MLE.eval cz td.df.rX) ∧
              (td.prf.vA - MLE.eval az td.df.rX) + td.df.rIn * (td.prf.vB - MLE.eval bz td.df.rX) +
                td.df.rIn * td.df.rIn * (td.prf.vC - MLE.eval cz td.df.rX) = 0) ∨
        (∃ j : Fin shape.numRoundsY,
          (SpartanAux.freeze512Eval hOps.modLimbs ω progDet {}).2.frozen = ∅ ∧
          ∃ v, runView progDet ω = some v ∧
            ∃ td : SpartanTraceData (C := C) hOps shape ck detProver ω v,
              listStrictlyInc td.df.toStage4.slotsThroughAlpha = true ∧
              let (W_star, _) := yStar td.df.rootSlot (ω.take td.df.rootSlot)
              let wPadH := W_star.extract 0 shape.paddedVarsHalf
              let zFull := MLE.assembleSplitZ shape wPadH (C.rnifsOps.instU td.U) (C.rnifsOps.instX td.U)
              let rowComb := MLE.buildBoundMatrixRowComb shape (EqPoly.evals td.df.rX) td.df.rIn
              let claim_j := SpartanAux.sumcheckClaimAt UniPolyDeg2.eval td.prf.innerProof.polys td.df.rY
                (td.prf.vA + td.df.rIn * td.prf.vB + td.df.rIn * td.df.rIn * td.prf.vC) j.val
              let pP := (td.prf.innerProof.polys[j.val]'(by have := td.hInSz; omega)).toPolynomial claim_j
              let tP := productRoundPoly
                (Sumcheck.foldBindFirst rowComb td.df.rY j.val)
                (Sumcheck.foldBindFirst zFull td.df.rY j.val) (2 ^ (shape.numRoundsY - 1 - j.val))
              pP ≠ tP ∧ pP.eval (td.df.rY.getD j.val 0) = tP.eval (td.df.rY.getD j.val 0) ∧
                pP.natDegree ≤ 2 ∧ tP.natDegree ≤ 2) ∨
        ((SpartanAux.freeze512Eval hOps.modLimbs ω progDet {}).2.frozen = ∅ ∧
          ∃ v, runView progDet ω = some v ∧
            ∃ td : SpartanTraceData (C := C) hOps shape ck detProver ω v,
              listStrictlyInc td.df.toStage4.slotsThroughAlpha = true ∧
              let (W_star, E_star) := yStar td.df.rootSlot (ω.take td.df.rootSlot)
              let wPadH := W_star.extract 0 shape.paddedVarsHalf
              let ePadM := E_star.extract 0 shape.paddedCons
              (td.prf.vW ≠ MLE.eval wPadH (td.df.rY.extract 1) ∨ td.prf.vE ≠ MLE.eval ePadM td.df.rX) ∧
              (td.prf.vW - MLE.eval wPadH (td.df.rY.extract 1)) +
                td.df.beta * (td.prf.vE - MLE.eval ePadM td.df.rX) = 0) ∨
        (∃ j : Fin shape.numRoundsK,
          (SpartanAux.freeze512Eval hOps.modLimbs ω progDet {}).2.frozen = ∅ ∧
          ∃ v, runView progDet ω = some v ∧
            ∃ td : SpartanTraceData (C := C) hOps shape ck detProver ω v,
              listStrictlyInc td.df.toStage4.slotsThroughAlpha = true ∧
              let (W_star, E_star) := yStar td.df.rootSlot (ω.take td.df.rootSlot)
              let bW := EqPoly.evals (MLE.liftPointMSB shape.numRoundsK (td.df.rY.extract 1))
              let bE := EqPoly.evals (MLE.liftPointMSB shape.numRoundsK td.df.rX)
              let claim_j := SpartanAux.sumcheckClaimAt UniPolyDeg2.eval td.prf.batchProof.polys td.df.rU
                (td.prf.vW + td.df.beta * td.prf.vE) j.val
              let pP := (td.prf.batchProof.polys[j.val]'(by have := td.hBatchSz; omega)).toPolynomial claim_j
              let tP := batchRoundPoly
                (Sumcheck.foldBindFirst W_star td.df.rU j.val)
                (Sumcheck.foldBindFirst E_star td.df.rU j.val)
                (Sumcheck.foldBindFirst bW td.df.rU j.val)
                (Sumcheck.foldBindFirst bE td.df.rU j.val) td.df.beta (2 ^ (shape.numRoundsK - 1 - j.val))
              pP ≠ tP ∧ pP.eval (td.df.rU.getD j.val 0) = tP.eval (td.df.rU.getD j.val 0) ∧
                pP.natDegree ≤ 2 ∧ tP.natDegree ≤ 2) ∨
        ((SpartanAux.freeze512Eval hOps.modLimbs ω progDet {}).2.frozen = ∅ ∧
          ∃ v, runView progDet ω = some v ∧
            ∃ td : SpartanTraceData (C := C) hOps shape ck detProver ω v,
              listStrictlyInc td.df.toStage4.slotsThroughAlpha = true ∧
              let (W_star, E_star) := yStar td.df.rootSlot (ω.take td.df.rootSlot)
              (td.prf.wU ≠ MLE.eval W_star td.df.rU ∨ td.prf.eU ≠ MLE.eval E_star td.df.rU) ∧
              (td.prf.wU - MLE.eval W_star td.df.rU) +
                td.df.alpha * (td.prf.eU - MLE.eval E_star td.df.rU) = 0)] := by
    refine prEvent_mono _ _ _ fun ω ⟨hNoR, v, hRun, td, hIncA, hWSz, hESz, hNotSat, hAlphaEq⟩ => ?_
    by_cases hFr : (SpartanAux.freeze512Eval hOps.modLimbs ω progDet {}).2.frozen.Nonempty
    · exact Or.inl hFr
    · right
      have hFrEmpty : (SpartanAux.freeze512Eval hOps.modLimbs ω progDet {}).2.frozen = ∅ :=
        Finset.not_nonempty_iff_eq_empty.mp hFr
      have hDisj := SpartanAux.spartan_stages123_algebraic_disjunct hOps shape ck detProver ω v td
        (yStar td.df.rootSlot (ω.take td.df.rootSlot)).1 (yStar td.df.rootSlot (ω.take td.df.rootSlot)).2
        hWSz hESz hNotSat hAlphaEq
      dsimp only at hDisj
      rcases hDisj with h1 | ⟨j, h2⟩ | h3 | ⟨j, h4⟩ | h5 | ⟨j, h6⟩ | h7
      · exact Or.inl ⟨hNoR, v, hRun, td, hWSz, hESz, hNotSat, h1⟩
      · exact Or.inr (Or.inl ⟨j, hFrEmpty, v, hRun, td, hIncA, h2⟩)
      · exact Or.inr (Or.inr (Or.inl ⟨hFrEmpty, v, hRun, td, hIncA, h3⟩))
      · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨j, hFrEmpty, v, hRun, td, hIncA, h4⟩)))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hFrEmpty, v, hRun, td, hIncA, h5⟩))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨j, hFrEmpty, v, hRun, td, hIncA, h6⟩)))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨hFrEmpty, v, hRun, td, hIncA, h7⟩)))))
  refine hMono.trans ?_
  calc _ ≤ Pr{let ω ← sampleList (Ans := Digest32) N_max}[
              (SpartanAux.freeze512Eval hOps.modLimbs ω progDet {}).2.frozen.Nonempty] +
            (Pr{let ω ← sampleList (Ans := Digest32) N_max}[_] +
             (Pr{let ω ← sampleList (Ans := Digest32) N_max}[_] +
              (Pr{let ω ← sampleList (Ans := Digest32) N_max}[_] +
               (Pr{let ω ← sampleList (Ans := Digest32) N_max}[_] +
                (Pr{let ω ← sampleList (Ans := Digest32) N_max}[_] +
                 (Pr{let ω ← sampleList (Ans := Digest32) N_max}[_] +
                  Pr{let ω ← sampleList (Ans := Digest32) N_max}[_])))))) := by
          refine (hUnionOr _ _).trans (add_le_add le_rfl ?_)
          refine (hUnionOr _ _).trans (add_le_add le_rfl ?_)
          refine (hUnionOr _ _).trans (add_le_add le_rfl ?_)
          refine (hUnionOr _ _).trans (add_le_add le_rfl ?_)
          refine (hUnionOr _ _).trans (add_le_add le_rfl ?_)
          refine (hUnionOr _ _).trans (add_le_add le_rfl ?_)
          exact hUnionOr _ _
    _ ≤ (N_max : ℝ≥0∞) * (1 / 2 : ℝ≥0∞) ^ 512 +
          ((shape.numRoundsX : ℝ≥0∞) * (Q + 1 : ℝ≥0∞) / ((FieldModel.modulus F - 1 : Nat) : ℝ≥0∞) +
           (((206 * shape.numRoundsX : Nat) : ℝ≥0∞) * (Q + 1 : ℝ≥0∞) / ((FieldModel.modulus F - 1 : Nat) : ℝ≥0∞) +
            (((204 : Nat) : ℝ≥0∞) * (Q + 1 : ℝ≥0∞) / ((FieldModel.modulus F - 1 : Nat) : ℝ≥0∞) +
             (((204 * shape.numRoundsY : Nat) : ℝ≥0∞) * (Q + 1 : ℝ≥0∞) / ((FieldModel.modulus F - 1 : Nat) : ℝ≥0∞) +
              (((202 : Nat) : ℝ≥0∞) * (Q + 1 : ℝ≥0∞) / ((FieldModel.modulus F - 1 : Nat) : ℝ≥0∞) +
               (((204 * shape.numRoundsK : Nat) : ℝ≥0∞) * (Q + 1 : ℝ≥0∞) / ((FieldModel.modulus F - 1 : Nat) : ℝ≥0∞) +
                ((202 : Nat) : ℝ≥0∞) * (Q + 1 : ℝ≥0∞) / ((FieldModel.modulus F - 1 : Nat) : ℝ≥0∞))))))) :=
          add_le_add hB0 (add_le_add hB1 (add_le_add hB2 (add_le_add hB3
            (add_le_add hB4 (add_le_add hB5 (add_le_add hB6 hB7))))))
    _ = ((207 * shape.numRoundsX + 204 * shape.numRoundsY + 204 * shape.numRoundsK + 608 : Nat) : ℝ≥0∞) *
          (Q + 1 : ℝ≥0∞) / ((FieldModel.modulus F - 1 : Nat) : ℝ≥0∞) +
        (N_max : ℝ≥0∞) * (1 / 2 : ℝ≥0∞) ^ 512 := by
          rw [add_comm ((N_max : ℝ≥0∞) * (1 / 2 : ℝ≥0∞) ^ 512)]
          congr 1
          repeat rw [← ENNReal.add_div]
          congr 1; push_cast; ring

/-! ### Section 7: Expected Calls & Arithmetic Error Slack (`spartan_expectedCalls_le`, `spartan_error_arith`) -/

/-- Unconditional expected-call bound for `spartanRewinder` (`≤ 18 * (Q + 1) * 5 ^ shape.numRoundsK`
for ALL `Q : Nat` and `shape.numRoundsK ≤ 62`). -/
theorem spartan_expectedCalls_le
    {F Comm Jac CK StdInst RelInst G : Type}
    [FieldModel F] [TranscriptField F] [AddCommGroup G]
    [C : LawfulCommitmentCurve F Comm Jac CK StdInst RelInst G]
    {trOps : ROTranscriptOps F Comm}
    (hOps : LawfulROTranscriptOps F Comm C.ipaOps.affineIsOnCurve trOps)
    (shape : R1CSShape F) (ck : CK) (nMod : Nat) {Q : Nat}
    (detProver : OracleComp Sha256ROSpec (ROTranscript × RelInst × RelaxedR1CSSNARK Comm F))
    (hQ : detProver.IsTotalQueryBound Q)
    (hK62 : shape.numRoundsK ≤ 62) :
    Rewinding.expectedCalls
      (runDetROMExtractionExperiment (fun _ d => d)
        (spartanProgDet (C := C) trOps shape ck detProver)
        (spartanRewinder hOps.modLimbs hOps.ofCanonical hOps.fallbackZero hOps.fallbackOne
          nMod shape Q)) ≤
      (18 * (Q + 1) * 5 ^ shape.numRoundsK : ℝ≥0∞) := by
  set progDet := spartanProgDet (C := C) trOps shape ck detProver
  set N_max := Q + spartanVerifQueryBound shape
  have hQG : progDet.IsTotalQueryBound N_max := isTotalQueryBound_spartanProgDet hOps shape ck detProver hQ
  have hD := SpartanAux.shape_ipaKeySize_eq_pow2 shape
  have hK1 : 1 ≤ shape.numRoundsK := hD.2.2.2.2.2.2
  have hsX62 : shape.numRoundsX ≤ 62 := le_trans hD.2.1 hK62
  have hsY63 : shape.numRoundsY ≤ 63 := by unfold R1CSShape.numRoundsY; have := hD.2.2.1; omega
  by_cases hLarge : 182 * 2 ^ 121 ≤ Q + spartanVerifQueryBound shape
  · have hRew : spartanRewinder hOps.modLimbs hOps.ofCanonical hOps.fallbackZero hOps.fallbackOne
        nMod shape Q = fun _ => pure none := by
      dsimp only [spartanRewinder]; simp only [hLarge, ↓reduceIte]
    rw [hRew]
    refine (expectedCalls_runDetROM_le_one_add progDet hQG (fun _ => pure none) 0 ?_).trans ?_
    · refine (MeasureTheory.lintegral_mono (g := fun _ => (0 : ℝ≥0∞)) fun ω => ?_).trans (by simp)
      cases runView progDet ω <;> simp [evalPureRew_pure, Rewinding.expectedCalls_pure]
    · rw [add_zero]
      have hNat : 1 ≤ 18 * (Q + 1) * 5 ^ shape.numRoundsK := by
        have h5 : 1 ≤ 5 ^ shape.numRoundsK := Nat.one_le_pow shape.numRoundsK 5 (by norm_num)
        nlinarith
      exact_mod_cast hNat
  · have hQle : Q ≤ N_max := Nat.le_add_right Q _
    have hNmax : N_max < 182 * 2 ^ 121 := Nat.lt_of_not_ge hLarge
    have hGap : N_max ≤ Q + 2 ^ 121 := by
      have hSq : spartanNumSqueezes shape + 1 ≤ 318 := by unfold spartanNumSqueezes; omega
      have hV1 : spartanVerifQueryBound shape ≤ 318 * 1025 := by
        unfold spartanVerifQueryBound transcriptSqueezeMaxAttempts
        exact Nat.mul_le_mul_right _ hSq
      have hV2 : 318 * 1025 ≤ 2 ^ 20 := by norm_num
      have hVerif : spartanVerifQueryBound shape ≤ 2 ^ 121 :=
        (hV1.trans hV2).trans (Nat.pow_le_pow_right (by norm_num) (by norm_num))
      dsimp only [N_max]; omega
    refine (expectedCalls_runDetROM_le_one_add progDet hQG _
      (((24 * 3 ^ shape.numRoundsK - 6 : Nat) : ℝ≥0∞) * (Q + 1 : ℝ≥0∞)) ?_).trans
      (expectedCalls_stage4_spartan_arith Q shape.numRoundsK hK1)
    have hPt : ∀ v0,
        Rewinding.expectedCalls (evalPureRew progDet N_max
          (spartanRewinder hOps.modLimbs hOps.ofCanonical hOps.fallbackZero hOps.fallbackOne
            nMod shape Q v0)) ≤
        Rewinding.expectedCalls (evalPureRew progDet N_max
          (stage4DoubleCheck
            (spartanDecodeStage4 hOps.modLimbs hOps.ofCanonical hOps.fallbackZero hOps.fallbackOne shape)
            (spartanRootSlotOf hOps.modLimbs hOps.ofCanonical hOps.fallbackZero hOps.fallbackOne shape)
            (spartanIsSat shape) (nMod - 1) v0)) := by
      intro v0
      dsimp only [spartanRewinder]
      simp only [hLarge, ↓reduceIte]
      let : MeasurableSpace (Option (Stage4Out F (2 ^ shape.numRoundsK)) × Nat) := ⊤
      rw [evalPureRew_bind, Rewinding.expectedCalls_bind, expectedCalls_eq_lintegral_snd]
      refine MeasureTheory.lintegral_mono fun ⟨opt, c⟩ => ?_
      cases opt with
      | none => simp [evalPureRew_pure, Rewinding.expectedCalls_pure]
      | some out =>
          cases out <;> simp [evalPureRew_pure, Rewinding.expectedCalls_pure]
    have hDC := expectedCalls_stage4DoubleCheck_le hQ hQG
      (spartanDecodeStage4 hOps.modLimbs hOps.ofCanonical hOps.fallbackZero hOps.fallbackOne shape)
      (spartanRootSlotOf hOps.modLimbs hOps.ofCanonical hOps.fallbackZero hOps.fallbackOne shape)
      (spartanIsSat shape)
      (spartan_slotUniqueAfterProver_root hOps shape ck detProver)
      (spartan_slotUniqueAfterProver_alpha hOps shape ck detProver)
      (spartan_slotUniqueAfterProver_w hOps shape ck detProver)
      (spartan_slotUniqueAfterProver_c hOps shape ck detProver)
      (spartan_slotUniqueAfterProver_u hOps shape ck detProver)
      (spartan_keyMultiplicityBound_alpha hOps shape ck detProver)
      (spartan_keyMultiplicityBound_c hOps shape ck detProver)
      (spartan_keyMultiplicityBound_u hOps shape ck detProver)
      hQle hNmax hGap (nMod - 1)
    dsimp only [progDet, spartanProgDet] at hPt ⊢
    refine (MeasureTheory.lintegral_mono fun ω => ?_).trans hDC
    cases runView (detProver >>= spartanVerifDet (C := C) trOps shape ck) ω with
    | none => exact le_rfl
    | some v0 => exact hPt v0

lemma spartan_three_mul_pasta_q_sub_one_le : 3 * (Pasta.q - 1) ≤ 2 ^ 256 := by
  unfold Pasta.q; norm_num

lemma spartan_three_mul_pasta_p_sub_one_le : 3 * (Pasta.p - 1) ≤ 2 ^ 256 := by
  unfold Pasta.p; norm_num

/-- Arithmetic slack folding the Spartan combined `rForbHit`/`rootExpHit` bound, squeeze-fallback
bound, Stage-4 double-check failure bound, and Stages 1–3 + `alpha` RBR bound (including the
`Freeze512` tail) into `spartanROMError nMod shape Q`. -/
lemma spartan_error_arith {F : Type} (shape : R1CSShape F) {nMod Q : Nat}
    (h254 : 2 ^ 254 < nMod) (hBound : nMod < 2 ^ 255)
    (hK62 : shape.numRoundsK ≤ 62)
    (hUS : Q + spartanVerifQueryBound shape < 182 * 2 ^ 121) :
    (((Q + spartanNumRatchets shape) * (Q + spartanNumRatchets shape - 1) / 2 : Nat) : ℝ≥0∞) / (2 ^ 256 : ℝ≥0∞) +
      ((Q + spartanNumSqueezes shape : Nat) : ℝ≥0∞) * squeezeTailBound +
      ((2 * shape.numRoundsK * (40 + shape.numRoundsK) + 6 * shape.numRoundsK + 201 : Nat) : ℝ≥0∞) *
        (Q + 1 : ℝ≥0∞) / ((nMod - 1 : Nat) : ℝ≥0∞) +
      (((207 * shape.numRoundsX + 204 * shape.numRoundsY + 204 * shape.numRoundsK + 608 : Nat) : ℝ≥0∞) *
        (Q + 1 : ℝ≥0∞) / ((nMod - 1 : Nat) : ℝ≥0∞) +
        ((Q + spartanVerifQueryBound shape : Nat) : ℝ≥0∞) * (1 / 2 : ℝ≥0∞) ^ 512) ≤
    (Q + 1 : ℝ≥0∞) * spartanInteractiveError nMod shape +
      (Q + spartanNumSqueezes shape + 1 : ℝ≥0∞) * squeezeTailBound +
      sha256BirthdayBound (Q + spartanVerifQueryBound shape) := by
  set rSq := spartanNumSqueezes shape
  set sX := shape.numRoundsX
  set sY := shape.numRoundsY
  set k := shape.numRoundsK
  have hD := SpartanAux.shape_ipaKeySize_eq_pow2 shape
  have hK1 : 1 ≤ k := hD.2.2.2.2.2.2
  have hsX62 : sX ≤ 62 := le_trans hD.2.1 hK62
  have hsY63 : sY ≤ 63 := by dsimp only [sY, R1CSShape.numRoundsY]; have := hD.2.2.1; omega
  have hrSqEq : rSq = 2 * sX + sY + 2 * k + 5 := by dsimp only [rSq, spartanNumSqueezes]; omega
  have hrSqGe : 1 ≤ rSq := by omega
  have hRatLe : spartanNumRatchets shape ≤ rSq + 1 := by
    dsimp only [spartanNumRatchets]; omega
  -- Step 1: relate `(Q + spartanNumRatchets) choose 2` to `(Q + rSq) choose 2 + Q + rSq`
  have hTriLe : (Q + spartanNumRatchets shape) * (Q + spartanNumRatchets shape - 1) / 2 ≤
      (Q + rSq) * (Q + rSq - 1) / 2 + Q + rSq := by
    have h1 : (Q + spartanNumRatchets shape) * (Q + spartanNumRatchets shape - 1) ≤
        (Q + rSq + 1) * (Q + rSq) := Nat.mul_le_mul (by omega) (by omega)
    have h2 : (Q + spartanNumRatchets shape) * (Q + spartanNumRatchets shape - 1) / 2 ≤
        (Q + rSq + 1) * (Q + rSq) / 2 := Nat.div_le_div_right h1
    have h3 : (Q + rSq + 1) * (Q + rSq) = (Q + rSq) * (Q + rSq - 1) + 2 * (Q + rSq) := by
      have hpos : 1 ≤ Q + rSq := by omega
      zify [hpos]; ring
    have h4 : (Q + rSq + 1) * (Q + rSq) / 2 = (Q + rSq) * (Q + rSq - 1) / 2 + (Q + rSq) := by
      rw [h3, Nat.add_mul_div_left _ _ (by norm_num)]
    omega
  have hQDiv : (Q : ℝ≥0∞) / (2 ^ 256 : ℝ≥0∞) ≤ (Q : ℝ≥0∞) / ((nMod - 1 : Nat) : ℝ≥0∞) := by
    refine ENNReal.div_le_div_left ?_ _
    have hlt : nMod - 1 ≤ 2 ^ 256 := by
      have : 2 ^ 255 ≤ 2 ^ 256 := Nat.pow_le_pow_right (by norm_num) (by norm_num)
      omega
    have h256 : (2 ^ 256 : ℝ≥0∞) = ((2 ^ 256 : Nat) : ℝ≥0∞) := by rw [Nat.cast_pow, Nat.cast_ofNat]
    rw [h256]; exact_mod_cast hlt
  have hRatBound :
      (((Q + spartanNumRatchets shape) * (Q + spartanNumRatchets shape - 1) / 2 : Nat) : ℝ≥0∞) / (2 ^ 256 : ℝ≥0∞) ≤
        (((Q + rSq) * (Q + rSq - 1) / 2 : Nat) : ℝ≥0∞) / (2 ^ 256 : ℝ≥0∞) +
        (rSq : ℝ≥0∞) / (2 ^ 256 : ℝ≥0∞) +
        (Q : ℝ≥0∞) / ((nMod - 1 : Nat) : ℝ≥0∞) := by
    have h1 : (((Q + spartanNumRatchets shape) * (Q + spartanNumRatchets shape - 1) / 2 : Nat) : ℝ≥0∞) / (2 ^ 256 : ℝ≥0∞) ≤
        ((((Q + rSq) * (Q + rSq - 1) / 2 + Q + rSq : Nat) : ℝ≥0∞)) / (2 ^ 256 : ℝ≥0∞) :=
      ENNReal.div_le_div_right (by exact_mod_cast hTriLe) _
    refine h1.trans ?_
    have hSplit : ((((Q + rSq) * (Q + rSq - 1) / 2 + Q + rSq : Nat) : ℝ≥0∞)) / (2 ^ 256 : ℝ≥0∞) =
        (((Q + rSq) * (Q + rSq - 1) / 2 : Nat) : ℝ≥0∞) / (2 ^ 256 : ℝ≥0∞) +
        (rSq : ℝ≥0∞) / (2 ^ 256 : ℝ≥0∞) + (Q : ℝ≥0∞) / (2 ^ 256 : ℝ≥0∞) := by
      rw [← ENNReal.add_div, ← ENNReal.add_div]; congr 1; push_cast; ring
    rw [hSplit]
    exact add_le_add le_rfl hQDiv
  -- Step 2: `(Q + spartanVerifQueryBound shape) * (1 / 2)^512 ≤ 1 / 2^256`
  have hFreezeBound :
      ((Q + spartanVerifQueryBound shape : Nat) : ℝ≥0∞) * (1 / 2 : ℝ≥0∞) ^ 512 ≤
        (1 : ℝ≥0∞) / (2 ^ 256 : ℝ≥0∞) := by
    have hLt256 : Q + spartanVerifQueryBound shape ≤ 2 ^ 256 := by
      have h1 : 182 * 2 ^ 121 ≤ 2 ^ 8 * 2 ^ 121 := Nat.mul_le_mul_right _ (by norm_num)
      have h2 : 2 ^ 8 * 2 ^ 121 = 2 ^ 129 := by rw [← Nat.pow_add]
      have h3 : 2 ^ 129 ≤ 2 ^ 256 := Nat.pow_le_pow_right (by norm_num) (by norm_num)
      omega
    have hHalf : (1 / 2 : ℝ≥0∞) ^ 512 = ((2 ^ 256 : ℝ≥0∞) * (2 ^ 256 : ℝ≥0∞))⁻¹ := by
      rw [one_div, ← ENNReal.inv_pow, ← pow_add, show 256 + 256 = 512 from rfl]
    rw [hHalf]
    have hCast : ((Q + spartanVerifQueryBound shape : Nat) : ℝ≥0∞) ≤ (2 ^ 256 : ℝ≥0∞) := by
      have h256 : (2 ^ 256 : ℝ≥0∞) = ((2 ^ 256 : Nat) : ℝ≥0∞) := by rw [Nat.cast_pow, Nat.cast_ofNat]
      rw [h256]; exact_mod_cast hLt256
    refine (mul_le_mul_of_nonneg_right hCast bot_le).trans_eq ?_
    have hne0 : (2 ^ 256 : ℝ≥0∞) ≠ 0 := by positivity
    have hnet : (2 ^ 256 : ℝ≥0∞) ≠ ⊤ := by finiteness
    rw [ENNReal.mul_inv (Or.inl hne0) (Or.inl hnet), ← mul_assoc,
      ENNReal.mul_inv_cancel hne0 hnet, one_mul, one_div]
  have hExtra256 :
      (rSq : ℝ≥0∞) / (2 ^ 256 : ℝ≥0∞) +
        ((Q + spartanVerifQueryBound shape : Nat) : ℝ≥0∞) * (1 / 2 : ℝ≥0∞) ^ 512 ≤
      ((1024 * rSq * rSq : Nat) : ℝ≥0∞) / (2 ^ 256 : ℝ≥0∞) := by
    refine (add_le_add le_rfl hFreezeBound).trans ?_
    rw [← ENNReal.add_div]
    refine ENNReal.div_le_div_right ?_ _
    have hNat : rSq + 1 ≤ 1024 * rSq * rSq := by nlinarith
    exact_mod_cast hNat
  -- Step 3: combine all `1 / (nMod - 1)` numerators into `(256 * rSq + 256) * Q + 131072 * rSq * rSq`
  have hModBound :
      (Q : ℝ≥0∞) / ((nMod - 1 : Nat) : ℝ≥0∞) +
        ((2 * k * (40 + k) + 6 * k + 201 : Nat) : ℝ≥0∞) * (Q + 1 : ℝ≥0∞) / ((nMod - 1 : Nat) : ℝ≥0∞) +
        ((207 * sX + 204 * sY + 204 * k + 608 : Nat) : ℝ≥0∞) * (Q + 1 : ℝ≥0∞) / ((nMod - 1 : Nat) : ℝ≥0∞) ≤
      (((256 * rSq + 256) * Q + 131072 * rSq * rSq : Nat) : ℝ≥0∞) / ((nMod - 1 : Nat) : ℝ≥0∞) := by
    rw [← ENNReal.add_div, ← ENNReal.add_div]
    refine ENNReal.div_le_div_right ?_ _
    have hNat : Q + (2 * k * (40 + k) + 6 * k + 201) * (Q + 1) +
        (207 * sX + 204 * sY + 204 * k + 608) * (Q + 1) ≤
        (256 * rSq + 256) * Q + 131072 * rSq * rSq := by
      have hA : 2 * k * (40 + k) + 6 * k + 201 + (207 * sX + 204 * sY + 204 * k + 608) + 1 ≤
          256 * rSq + 256 := by nlinarith
      have hB : 2 * k * (40 + k) + 6 * k + 201 + (207 * sX + 204 * sY + 204 * k + 608) ≤
          131072 * rSq * rSq := by nlinarith
      nlinarith
    have hCast : (Q : ℝ≥0∞) + ((2 * k * (40 + k) + 6 * k + 201 : Nat) : ℝ≥0∞) * (Q + 1 : ℝ≥0∞) +
        ((207 * sX + 204 * sY + 204 * k + 608 : Nat) : ℝ≥0∞) * (Q + 1 : ℝ≥0∞) =
        ((Q + (2 * k * (40 + k) + 6 * k + 201) * (Q + 1) +
          (207 * sX + 204 * sY + 204 * k + 608) * (Q + 1) : Nat) : ℝ≥0∞) := by
      push_cast; ring
    rw [hCast]
    exact_mod_cast hNat
  -- Step 4: apply `sha256BirthdayBound_ratchet_slack` at `R = rSq`
  have hSlack :
      (((Q + rSq) * (Q + rSq - 1) / 2 : Nat) : ℝ≥0∞) / (2 ^ 256 : ℝ≥0∞) +
        ((1024 * rSq * rSq : Nat) : ℝ≥0∞) / (2 ^ 256 : ℝ≥0∞) +
        (((256 * rSq + 256) * Q + 131072 * rSq * rSq : Nat) : ℝ≥0∞) / ((nMod - 1 : Nat) : ℝ≥0∞) ≤
      sha256BirthdayBound (Q + spartanVerifQueryBound shape) := by
    simpa [spartanVerifQueryBound, rSq] using sha256BirthdayBound_ratchet_slack (nMod := nMod) (Q := Q) (R := rSq) h254 hrSqGe
  have hSqLe : ((Q + rSq : Nat) : ℝ≥0∞) * squeezeTailBound ≤
      (Q + rSq + 1 : ℝ≥0∞) * squeezeTailBound := by
    refine mul_le_mul_of_nonneg_right ?_ bot_le
    push_cast; exact le_self_add
  calc (((Q + spartanNumRatchets shape) * (Q + spartanNumRatchets shape - 1) / 2 : Nat) : ℝ≥0∞) / (2 ^ 256 : ℝ≥0∞) +
        ((Q + rSq : Nat) : ℝ≥0∞) * squeezeTailBound +
        ((2 * k * (40 + k) + 6 * k + 201 : Nat) : ℝ≥0∞) * (Q + 1 : ℝ≥0∞) / ((nMod - 1 : Nat) : ℝ≥0∞) +
        (((207 * sX + 204 * sY + 204 * k + 608 : Nat) : ℝ≥0∞) * (Q + 1 : ℝ≥0∞) / ((nMod - 1 : Nat) : ℝ≥0∞) +
          ((Q + spartanVerifQueryBound shape : Nat) : ℝ≥0∞) * (1 / 2 : ℝ≥0∞) ^ 512)
      ≤ ((((Q + rSq) * (Q + rSq - 1) / 2 : Nat) : ℝ≥0∞) / (2 ^ 256 : ℝ≥0∞) +
          (rSq : ℝ≥0∞) / (2 ^ 256 : ℝ≥0∞) + (Q : ℝ≥0∞) / ((nMod - 1 : Nat) : ℝ≥0∞)) +
        ((Q + rSq : Nat) : ℝ≥0∞) * squeezeTailBound +
        ((2 * k * (40 + k) + 6 * k + 201 : Nat) : ℝ≥0∞) * (Q + 1 : ℝ≥0∞) / ((nMod - 1 : Nat) : ℝ≥0∞) +
        (((207 * sX + 204 * sY + 204 * k + 608 : Nat) : ℝ≥0∞) * (Q + 1 : ℝ≥0∞) / ((nMod - 1 : Nat) : ℝ≥0∞) +
          ((Q + spartanVerifQueryBound shape : Nat) : ℝ≥0∞) * (1 / 2 : ℝ≥0∞) ^ 512) :=
        add_le_add (add_le_add (add_le_add hRatBound le_rfl) le_rfl) le_rfl
    _ = ((Q + rSq : Nat) : ℝ≥0∞) * squeezeTailBound +
        ((((Q + rSq) * (Q + rSq - 1) / 2 : Nat) : ℝ≥0∞) / (2 ^ 256 : ℝ≥0∞) +
          ((rSq : ℝ≥0∞) / (2 ^ 256 : ℝ≥0∞) +
            ((Q + spartanVerifQueryBound shape : Nat) : ℝ≥0∞) * (1 / 2 : ℝ≥0∞) ^ 512) +
          ((Q : ℝ≥0∞) / ((nMod - 1 : Nat) : ℝ≥0∞) +
            ((2 * k * (40 + k) + 6 * k + 201 : Nat) : ℝ≥0∞) * (Q + 1 : ℝ≥0∞) / ((nMod - 1 : Nat) : ℝ≥0∞) +
            ((207 * sX + 204 * sY + 204 * k + 608 : Nat) : ℝ≥0∞) * (Q + 1 : ℝ≥0∞) / ((nMod - 1 : Nat) : ℝ≥0∞))) := by
        ring
    _ ≤ (Q + rSq + 1 : ℝ≥0∞) * squeezeTailBound +
        ((((Q + rSq) * (Q + rSq - 1) / 2 : Nat) : ℝ≥0∞) / (2 ^ 256 : ℝ≥0∞) +
          ((1024 * rSq * rSq : Nat) : ℝ≥0∞) / (2 ^ 256 : ℝ≥0∞) +
          (((256 * rSq + 256) * Q + 131072 * rSq * rSq : Nat) : ℝ≥0∞) / ((nMod - 1 : Nat) : ℝ≥0∞)) :=
        add_le_add hSqLe (add_le_add (add_le_add le_rfl hExtra256) hModBound)
    _ ≤ (Q + rSq + 1 : ℝ≥0∞) * squeezeTailBound + sha256BirthdayBound (Q + spartanVerifQueryBound shape) :=
        add_le_add le_rfl hSlack
    _ ≤ (Q + 1 : ℝ≥0∞) * spartanInteractiveError nMod shape +
        (Q + rSq + 1 : ℝ≥0∞) * squeezeTailBound +
        sha256BirthdayBound (Q + spartanVerifQueryBound shape) := by
        rw [add_assoc ((Q + 1 : ℝ≥0∞) * spartanInteractiveError nMod shape)]
        exact le_add_self

end BellaNova.Nova.Protocol

end
