module

public import BellaNovaProofs.Nova.Protocol.Internal.ROMSoundnessStage4

/-!
# Adaptive ROM Knowledge Soundness Components for `IPACore` (`ROMSoundnessIPA`)

Generic (curve-polymorphic) Stage-4 IPA ROM soundness building blocks instantiable for both
`Pallas.IPA` and `Vesta.IPA`:
1. `ipaVerifDet`, `ipaProgDet`, `ipaDecodeStage4`, `ipaRewinder`.
2. Query & reachable-verifier bounds (`isTotalQueryBound_romVerifyIPA`,
   `isReachableVerifierBound_romVerifyIPA`, `isTotalQueryBound_ipaVerifDet`,
   `isReachableVerifierBound_ipaVerifDet`).
3. Trace decomposition, `SlotUniqueAfterProver`, `KeyMultiplicityBound`, and `Stage4TraceHyp`
   integration lemmas.
4. Deterministic soundness of `stage4SolveW` on IPA traces.
5. `forbHit` and `wBlock 1024` squeeze-fallback probability bounds.
6. Expected-call bound `≤ 5 * (Q + 1) * 5 ^ k` and `ipaROMError` arithmetic slack.
-/

@[expose] public section

namespace BellaNova.Nova.Protocol

open BellaNova BellaNova.Nova OracleComp OracleSpec
open scoped ENNReal

/-! ## Section 1: `ipaVerifDet`, `ipaProgDet`, `ipaDecodeStage4`, and `ipaRewinder` -/

namespace IPAAux

/-- Group-erasure of an `IPAProof` (definitionally equal to `eraseIPAProof`). -/
def ipaEraseProof {Affine Scalar : Type} (p : IPAProof Affine Scalar) :
    IPAProof Unit Scalar :=
  ⟨p.L.map (fun _ => ()), p.R.map (fun _ => ()), (), p.z1, p.z2⟩

/-- Walk up to `rem` expand-query birth indices in `slots`, returning the first accepted field
scalar (or `fallback` if all `rem` attempts reject) together with the unconsumed tail of `slots`. -/
def parseExpandSlot {F : Type} (modLimbs : Limbs4) (ofCanonical : Limbs4 → F)
    (fallback : F) (nonZero : Bool) (ans : List Digest32) :
    Nat → List Nat → Option (F × List Nat)
  | 0, rest => some (fallback, rest)
  | rem + 1, j :: rest =>
      let d := ans.getD j default
      if digestAccepted modLimbs nonZero d then
        some (ofCanonical (bytesTo255BitLimbs4 d.toByteArray), rest)
      else
        parseExpandSlot modLimbs ofCanonical fallback nonZero ans rem rest
  | _ + 1, [] => none

/-- Consume one ratchet birth index `b` followed by its `1..1024` expand-query birth indices from
`slots`, recovering `(b, val, restSlots)` identically to `ROTranscript.squeezeWith`. -/
def parseSqueezeSlot {F : Type} (modLimbs : Limbs4) (ofCanonical : Limbs4 → F)
    (fallback : F) (nonZero : Bool) (ans : List Digest32) :
    List Nat → Option (Nat × F × List Nat)
  | [] => none
  | b :: rest => do
      let (val, tail) ← parseExpandSlot modLimbs ofCanonical fallback nonZero ans
        transcriptSqueezeMaxAttempts rest
      pure (b, val, tail)

/-- Consume `m` consecutive squeezes from `slots`. -/
def parseSqueezeLoop {F : Type} (modLimbs : Limbs4) (ofCanonical : Limbs4 → F)
    (fallback : F) (nonZero : Bool) (ans : List Digest32) :
    Nat → List Nat → Option (List (Nat × F) × List Nat)
  | 0, slots => some ([], slots)
  | m + 1, slots => do
      let (b, val, rest) ← parseSqueezeSlot modLimbs ofCanonical fallback nonZero ans slots
      let (pairs, tail) ← parseSqueezeLoop modLimbs ofCanonical fallback nonZero ans m rest
      pure ((b, val) :: pairs, tail)

lemma parseSqueezeLoop_length {F : Type} (modLimbs : Limbs4) (ofCanonical : Limbs4 → F)
    (fallback : F) (nonZero : Bool) (ans : List Digest32) :
    ∀ (m : Nat) (slots : List Nat) (pairs : List (Nat × F)) (tail : List Nat),
      parseSqueezeLoop modLimbs ofCanonical fallback nonZero ans m slots = some (pairs, tail) →
      pairs.length = m
  | 0, _, pairs, _, h => by
      simp only [parseSqueezeLoop, Option.some.injEq, Prod.mk.injEq] at h
      rw [← h.1]; rfl
  | m + 1, slots, pairs, tail, h => by
      dsimp only [parseSqueezeLoop] at h
      cases hs : parseSqueezeSlot modLimbs ofCanonical fallback nonZero ans slots with
      | none => simp [hs] at h
      | some p1 =>
          rcases p1 with ⟨b, val, rest⟩
          rw [hs] at h
          dsimp only [bind, Option.bind] at h
          cases hl : parseSqueezeLoop modLimbs ofCanonical fallback nonZero ans m rest with
          | none => simp [hl] at h
          | some p2 =>
              rcases p2 with ⟨ps, tl⟩
              rw [hl] at h
              simp only [pure, Option.some.injEq, Prod.mk.injEq] at h
              rw [← h.1, List.length_cons,
                parseSqueezeLoop_length modLimbs ofCanonical fallback nonZero ans m rest ps tl hl]

end IPAAux

open IPAAux

/-- Deterministic (`OracleComp Sha256ROSpec`) IPA verifier wrapper matching the verifier body of
`{pallas,vesta}_ipa_rom_knowledge_soundness` after coin freezing (`withForkLog`). -/
def ipaVerifDet {F Comm Jac CK StdInst RelInst G : Type}
    [FieldModel F] [TranscriptField F] [AddCommGroup G]
    [C : LawfulCommitmentCurve F Comm Jac CK StdInst RelInst G]
    (trOps : ROTranscriptOps F Comm) (side : String)
    (deriveU? : Option Comm) (ck : CK) (k : Nat)
    (pOut : ROTranscript × Comm × Array F × F × IPAProof Comm F) :
    OracleComp Sha256ROSpec
      (Option ((Comm × Array F × F) × (Array F × F × IPAProof Unit F) × List ByteArray)) := do
  let (tr0, comm, rPoint, vEval, prf) := pOut
  if rPoint.size != k then return none
  let (ver, forkQs) ← withForkLog (romVerifyIPA C.ipaOps trOps side deriveU?
    (C.ckGens ck).size (C.ckH ck) (C.commitChecked ck) tr0 comm rPoint vEval prf)
  return if ver.isOk
    then some ((comm, rPoint, vEval), (rPoint, vEval, ipaEraseProof prf), forkQs)
    else none

/-- Full deterministic IPA game (`detProver >>= ipaVerifDet`). -/
def ipaProgDet {F Comm Jac CK StdInst RelInst G : Type}
    [FieldModel F] [TranscriptField F] [AddCommGroup G]
    [C : LawfulCommitmentCurve F Comm Jac CK StdInst RelInst G]
    (trOps : ROTranscriptOps F Comm) (side : String)
    (deriveU? : Option Comm) (ck : CK) (k : Nat)
    (detProver : OracleComp Sha256ROSpec (ROTranscript × Comm × Array F × F × IPAProof Comm F)) :
    OracleComp Sha256ROSpec
      (Option ((Comm × Array F × F) × (Array F × F × IPAProof Unit F) × List ByteArray)) :=
  detProver >>= ipaVerifDet (C := C) trOps side deriveU? ck k

/-- Decode Stage-4 ratchet slots and challenges `(wSlot, w, uSlots, us, cSlot, c)` from the
group-blind IPA rerun view `(proj, forkSlots, ans)` with zero access to raw query bytes or curve
points. -/
def ipaDecodeStage4 {F : Type} [FieldModel F]
    (k : Nat) (modLimbs : Limbs4) (ofCanonical : Limbs4 → F)
    (fallbackZero fallbackOne : F)
    (v : Stage4View (Array F × F × IPAProof Unit F)) : Option (DecodedStage4 F k) := do
  let ((rPoint, vEval, prf), forkSlots, ans) := v
  if rPoint.size != k then none
  else
    let (wSlot, w, s1) ← parseSqueezeSlot modLimbs ofCanonical fallbackOne true ans forkSlots
    let (uList, s2) ← parseSqueezeLoop modLimbs ofCanonical fallbackOne true ans k s1
    let (cSlot, c, _) ← parseSqueezeSlot modLimbs ofCanonical fallbackZero false ans s2
    if hLen : uList.length = k then
      some {
        prefixSlots := []
        hasAlpha := false
        alphaSlot := 0
        alpha := 0
        wSlot := wSlot
        w := w
        uSlots := fun j => (uList[j.val]'(by rw [hLen]; exact j.isLt)).1
        us := fun j => (uList[j.val]'(by rw [hLen]; exact j.isLt)).2
        cSlot := cSlot
        c := c
        rU := rPoint
        z1 := prf.z1
        z2 := prf.z2
        wU := vEval
        eU := 0
      }
    else none

/-- Group-blind adaptive ROM rewinder for `IPACore` (`k` halving rounds, `Q` prover queries,
field modulus `nMod`): trivial when `sha256BirthdayBound ≥ 1`, else runs `stage4SolveW`. -/
def ipaRewinder {F : Type} [FieldModel F]
    (k Q nMod : Nat) (modLimbs : Limbs4) (ofCanonical : Limbs4 → F)
    (fallbackZero fallbackOne : F) :
    InternalROMRewinder Digest32 (Array F × F × IPAProof Unit F)
      ((Array F × F) ⊕ (Option (Fin (2 ^ k)) ⊕ Unit → F)) :=
  if 182 * 2 ^ 121 ≤ Q + (k + 3) * (1 + transcriptSqueezeMaxAttempts) then
    fun _ => pure none
  else
    fun v0 => do
      match ← stage4SolveW (ipaDecodeStage4 k modLimbs ofCanonical fallbackZero fallbackOne)
          (nMod - 1) v0 with
      | some (.single a r) => pure (some (.inl (a, r)))
      | some (.dlr d) => pure (some (.inr d))
      | _ => pure none

/-! ## Section 2: Query & Reachable-Verifier Bounds -/

namespace IPAAux

lemma isTotalQueryBound_romReplayIPARounds
    {F Affine : Type} [FieldModel F]
    {isOn : Affine → Bool} {trOps : ROTranscriptOps F Affine}
    (hTrOps : LawfulROTranscriptOps F Affine isOn trOps)
    (side : String) (ls rs : Array Affine) :
    ∀ (m j : Nat), ls.size - j = m → ∀ (tr : ROTranscript) (us : Array F),
      (romReplayIPARounds trOps side ls rs j tr us).IsTotalQueryBound
        (m * (1 + transcriptSqueezeMaxAttempts))
  | 0, j, hm, tr, us => by
      unfold romReplayIPARounds
      have hnot : ¬ (j < ls.size) := by omega
      simp only [hnot, ↓reduceDIte]
      dsimp only [OracleComp.IsTotalQueryBound, OracleComp.IsQueryBound]; trivial
  | m + 1, j, hm, tr, us => by
      unfold romReplayIPARounds
      have hj : j < ls.size := by omega
      simp only [hj, ↓reduceDIte]
      by_cases hrj : j < rs.size
      · simp only [hrj, ↓reduceDIte]
        have heq : (m + 1) * (1 + transcriptSqueezeMaxAttempts) =
            (1 + transcriptSqueezeMaxAttempts) + m * (1 + transcriptSqueezeMaxAttempts) := by ring
        rw [heq, hTrOps.squeezeNonZero_eq]
        refine isTotalQueryBound_bind (isTotalQueryBound_squeezeWith _ _ _ _ _ _) fun p => ?_
        split_ifs
        · dsimp only [OracleComp.IsTotalQueryBound, OracleComp.IsQueryBound]; trivial
        · exact isTotalQueryBound_romReplayIPARounds hTrOps side ls rs m (j + 1) (by omega) p.2 _
      · simp only [hrj, ↓reduceDIte]
        dsimp only [OracleComp.IsTotalQueryBound, OracleComp.IsQueryBound]; trivial

lemma isReachableVerifierBound_romSampleFromBase
    (firstLabels : List String) {F : Type}
    (modLimbs : Limbs4) (ofCanonical : Limbs4 → F) (fallback : F)
    (nonZero : Bool) (seed : Digest32) (S : Finset Digest32) (hseed : seed ∈ S) :
    ∀ (m : Nat) (ctr : UInt64),
      IsReachableVerifierBound firstLabels
        (romSampleFromBase modLimbs ofCanonical fallback nonZero
          transcriptExpandDomainTag seed ctr m) 0 S
  | 0, _ => isReachableVerifierBound_pure firstLabels _ 0 S
  | m + 1, ctr => by
      dsimp only [romSampleFromBase]
      rw [isReachableVerifierBound_query_bind]
      refine Or.inl ⟨seed, ctr, expandSeedOf_encodeExpandQueryBytes seed ctr, hseed, fun d => ?_⟩
      split_ifs
      · exact isReachableVerifierBound_pure firstLabels _ 0 S
      · exact isReachableVerifierBound_romSampleFromBase firstLabels modLimbs ofCanonical
          fallback nonZero seed S hseed m (ctr + 1)

lemma isReachableVerifierBound_squeezeWith_bind
    (firstLabels : List String) {F α : Type}
    (modLimbs : Limbs4) (ofCanonical : Limbs4 → F) (fallback : F)
    (nonZero : Bool) (tr : ROTranscript) (lbl : String)
    (r2 : Nat) (S : Finset Digest32)
    (hne : !isExpandQuery (tr.buf ++ encodeFramedHeaderBytes transcriptTagRatchet lbl) = true)
    (hreach : isFirstRatchetQuery firstLabels
        (tr.buf ++ encodeFramedHeaderBytes transcriptTagRatchet lbl) = true ∨
      ∃ s, ratchetSeedOf (tr.buf ++ encodeFramedHeaderBytes transcriptTagRatchet lbl) = some s ∧
        s ∈ S)
    (k : F × ROTranscript → OracleComp Sha256ROSpec α)
    (hk : ∀ (x : F) (d : Digest32),
      IsReachableVerifierBound firstLabels
        (k (x, ⟨transcriptRatchetDomainTag.toUTF8 ++ d.toByteArray⟩)) r2 (insert d S)) :
    IsReachableVerifierBound firstLabels
      (ROTranscript.squeezeWith modLimbs ofCanonical fallback nonZero tr lbl >>= k)
      (1 + r2) S := by
  dsimp only [ROTranscript.squeezeWith, ROTranscript.ratchet]
  simp only [bind_assoc, pure_bind]
  rw [isReachableVerifierBound_query_bind]
  refine Or.inr ⟨hne, by omega, hreach, fun d => ?_⟩
  have hsub : 1 + r2 - 1 = 0 + r2 := by omega
  rw [hsub]
  refine isReachableVerifierBound_bind firstLabels _ _ 0 r2 (insert d S)
    (isReachableVerifierBound_romSampleFromBase firstLabels modLimbs ofCanonical fallback
      nonZero d (insert d S) (Finset.mem_insert_self d S) transcriptSqueezeMaxAttempts 0) ?_
  intro p S' hS'
  exact isReachableVerifierBound_mono firstLabels _ le_rfl hS' (hk p.1 d)

lemma isReachableVerifierBound_withForkLog
    (firstLabels : List String) {α : Type} (oa : OracleComp Sha256ROSpec α) :
    ∀ (r : Nat) (S : Finset Digest32),
      IsReachableVerifierBound firstLabels oa r S →
      IsReachableVerifierBound firstLabels (withForkLog oa) r S := by
  induction oa using OracleComp.inductionOn with
  | pure x =>
      intro r S _
      exact isReachableVerifierBound_pure firstLabels (x, []) r S
  | query_bind q k ih =>
      intro r S h
      rw [isReachableVerifierBound_query_bind] at h
      rw [withForkLog_query_bind, isReachableVerifierBound_query_bind]
      rcases h with ⟨s, ctr, hex, hs, hk⟩ | ⟨hne, hr, hreach, hk⟩
      · refine Or.inl ⟨s, ctr, hex, hs, fun d => ?_⟩
        simpa using isReachableVerifierBound_bind firstLabels (withForkLog (k d))
          (fun p => pure (p.1, q :: p.2)) r 0 S (ih d r S (hk d))
          (fun _ _ _ => isReachableVerifierBound_pure firstLabels _ 0 _)
      · refine Or.inr ⟨hne, hr, hreach, fun d => ?_⟩
        simpa using isReachableVerifierBound_bind firstLabels (withForkLog (k d))
          (fun p => pure (p.1, q :: p.2)) (r - 1) 0 (insert d S) (ih d (r - 1) (insert d S) (hk d))
          (fun _ _ _ => isReachableVerifierBound_pure firstLabels _ 0 _)

lemma isReachableVerifierBound_romReplayIPARounds_bind
    (firstLabels : List String) {F Affine α : Type} [FieldModel F]
    {isOn : Affine → Bool} {trOps : ROTranscriptOps F Affine}
    (hTrOps : LawfulROTranscriptOps F Affine isOn trOps)
    (side : String) (ls rs : Array Affine) (r_after : Nat)
    {k : Except String (Array F × ROTranscript) → OracleComp Sha256ROSpec α}
    (hkErr : ∀ msg S, IsReachableVerifierBound firstLabels (k (.error msg)) r_after S)
    (hkOk : ∀ us d S, d ∈ S →
      IsReachableVerifierBound firstLabels
        (k (.ok (us, ⟨transcriptRatchetDomainTag.toUTF8 ++ d.toByteArray⟩))) r_after S) :
    ∀ (m j : Nat), ls.size - j = m → ∀ (seed : Digest32) (S : Finset Digest32),
      seed ∈ S → ∀ (us : Array F),
      IsReachableVerifierBound firstLabels
        (romReplayIPARounds trOps side ls rs j
          ⟨transcriptRatchetDomainTag.toUTF8 ++ seed.toByteArray⟩ us >>= k)
        (m + r_after) S
  | 0, j, hm, seed, S, hseed, us => by
      unfold romReplayIPARounds
      have hnot : ¬ (j < ls.size) := by omega
      simp only [hnot, ↓reduceDIte, pure_bind, Nat.zero_add]
      exact hkOk us seed S hseed
  | m + 1, j, hm, seed, S, hseed, us => by
      unfold romReplayIPARounds
      have hj : j < ls.size := by omega
      simp only [hj, ↓reduceDIte]
      by_cases hrj : j < rs.size
      · simp only [hrj, ↓reduceDIte, bind_assoc, hTrOps.squeezeNonZero_eq]
        have htr_buf :
            (trOps.absorbPoint
              (trOps.absorbPoint ⟨transcriptRatchetDomainTag.toUTF8 ++ seed.toByteArray⟩
                "ipa_L" ls[j]) "ipa_R" rs[j]).buf =
            transcriptRatchetDomainTag.toUTF8 ++ seed.toByteArray ++
              (hTrOps.pointEnc "ipa_L" ls[j] ++ hTrOps.pointEnc "ipa_R" rs[j]) := by
          rw [hTrOps.absorbPoint_eq, hTrOps.absorbPoint_eq, ByteArray.append_assoc]
        have hrs : ratchetSeedOf
            ((trOps.absorbPoint
              (trOps.absorbPoint ⟨transcriptRatchetDomainTag.toUTF8 ++ seed.toByteArray⟩
                "ipa_L" ls[j]) "ipa_R" rs[j]).buf ++
              encodeFramedHeaderBytes transcriptTagRatchet "ipa_round") = some seed := by
          rw [htr_buf]
          exact ratchetSeedOf_append_ratchet seed _ "ipa_round"
        have hq_sz : 68 <
            ((trOps.absorbPoint
              (trOps.absorbPoint ⟨transcriptRatchetDomainTag.toUTF8 ++ seed.toByteArray⟩
                "ipa_L" ls[j]) "ipa_R" rs[j]).buf ++
              encodeFramedHeaderBytes transcriptTagRatchet "ipa_round").size := by
          rw [ByteArray.size_append, hTrOps.absorbPoint_eq, ByteArray.size_append,
            hTrOps.pointEnc_size]
          omega
        have hne : !isExpandQuery
            ((trOps.absorbPoint
              (trOps.absorbPoint ⟨transcriptRatchetDomainTag.toUTF8 ++ seed.toByteArray⟩
                "ipa_L" ls[j]) "ipa_R" rs[j]).buf ++
              encodeFramedHeaderBytes transcriptTagRatchet "ipa_round") = true := by
          rw [isExpandQuery_false_of_size_lt hq_sz]; rfl
        have hadd : m + 1 + r_after = 1 + (m + r_after) := by omega
        rw [hadd]
        refine isReachableVerifierBound_squeezeWith_bind firstLabels _ _ _ _ _ _ (m + r_after) S
          hne (Or.inr ⟨seed, hrs, hseed⟩) _ fun x d => ?_
        split_ifs
        · simp only [pure_bind]
          exact isReachableVerifierBound_mono firstLabels _ (Nat.le_add_left r_after m) subset_rfl
            (hkErr _ (insert d S))
        · exact isReachableVerifierBound_romReplayIPARounds_bind firstLabels hTrOps side ls rs
            r_after hkErr hkOk m (j + 1) (by omega) d (insert d S) (Finset.mem_insert_self d S) _
      · simp only [hrj, ↓reduceDIte, pure_bind]
        exact isReachableVerifierBound_mono firstLabels _ (Nat.le_add_left r_after (m + 1)) subset_rfl
          (hkErr _ S)

end IPAAux

/-- Total query bound for `romVerifyIPA`: when `rPoint.size = k`, at most
`(k + 2) * (1 + transcriptSqueezeMaxAttempts)` SHA-256 RO queries. -/
lemma isTotalQueryBound_romVerifyIPA
    {F Affine Jacobian : Type} [FieldModel F]
    {isOn : Affine → Bool} {trOps : ROTranscriptOps F Affine}
    (hTrOps : LawfulROTranscriptOps F Affine isOn trOps)
    (ops : IPACurveOps Affine Jacobian F) (side : String)
    (deriveU? : Option Affine) (gensCount : Nat) (ckH : Affine)
    (commitChecked : Array F → Except String Jacobian)
    (tr : ROTranscript) (comm : Affine) (rPoint : Array F) (vEval : F)
    (proof : IPAProof Affine F) {k : Nat} (hr : rPoint.size = k) :
    (romVerifyIPA ops trOps side deriveU? gensCount ckH commitChecked tr comm rPoint vEval proof).IsTotalQueryBound
      ((k + 2) * (1 + transcriptSqueezeMaxAttempts)) := by
  unfold romVerifyIPA
  dsimp only
  cases deriveU? with
  | none => dsimp only [OracleComp.IsTotalQueryBound, OracleComp.IsQueryBound]; trivial
  | some U =>
      dsimp only
      split_ifs with hbad
      · dsimp only [OracleComp.IsTotalQueryBound, OracleComp.IsQueryBound]; trivial
      · have hLsz : proof.L.size = k := by
          simp only [Bool.or_eq_true, bne_iff_ne, ne_eq, not_or] at hbad
          have hL : proof.L.size = rPoint.size := by_contra fun hne => hbad.1.1.1.1.1.1.1.2 hne
          exact hL.trans hr
        have hsplit : (k + 2) * (1 + transcriptSqueezeMaxAttempts) =
            (1 + transcriptSqueezeMaxAttempts) + (k * (1 + transcriptSqueezeMaxAttempts) +
              (1 + transcriptSqueezeMaxAttempts)) := by ring
        rw [hsplit, hTrOps.squeezeNonZero_eq]
        refine isTotalQueryBound_bind (isTotalQueryBound_squeezeWith _ _ _ _ _ _) fun pW => ?_
        split_ifs
        · dsimp only [OracleComp.IsTotalQueryBound, OracleComp.IsQueryBound]; trivial
        · refine isTotalQueryBound_bind
            (isTotalQueryBound_romReplayIPARounds hTrOps side proof.L proof.R k 0 (by omega) pW.2 _)
            fun rRes => ?_
          cases rRes with
          | error _ => dsimp only [OracleComp.IsTotalQueryBound, OracleComp.IsQueryBound]; trivial
          | ok pU =>
              dsimp only
              rw [hTrOps.squeeze_eq, ← Nat.add_zero (1 + transcriptSqueezeMaxAttempts)]
              refine isTotalQueryBound_bind (isTotalQueryBound_squeezeWith _ _ _ _ _ _) fun pC => ?_
              cases commitChecked _ with
              | error _ => dsimp only [OracleComp.IsTotalQueryBound, OracleComp.IsQueryBound]; trivial
              | ok _ =>
                  dsimp only
                  split_ifs <;> (dsimp only [OracleComp.IsTotalQueryBound, OracleComp.IsQueryBound]; trivial)

/-- Total query bound for `ipaVerifDet`: `(k + 2) * (1 + transcriptSqueezeMaxAttempts)` for every
prover output `pOut`. -/
lemma isTotalQueryBound_ipaVerifDet
    {F Comm Jac CK StdInst RelInst G : Type}
    [FieldModel F] [TranscriptField F] [AddCommGroup G]
    [C : LawfulCommitmentCurve F Comm Jac CK StdInst RelInst G]
    {trOps : ROTranscriptOps F Comm}
    (hTrOps : LawfulROTranscriptOps F Comm C.ipaOps.affineIsOnCurve trOps)
    (side : String) (deriveU? : Option Comm) (ck : CK) (k : Nat)
    (pOut : ROTranscript × Comm × Array F × F × IPAProof Comm F) :
    (ipaVerifDet (C := C) trOps side deriveU? ck k pOut).IsTotalQueryBound
      ((k + 2) * (1 + transcriptSqueezeMaxAttempts)) := by
  rcases pOut with ⟨tr0, comm, rPoint, vEval, prf⟩
  dsimp only [ipaVerifDet]
  by_cases hsz : (rPoint.size != k) = true
  · simp only [hsz, ↓reduceIte]
    dsimp only [OracleComp.IsTotalQueryBound, OracleComp.IsQueryBound]; trivial
  · simp only [hsz, Bool.false_eq_true, ↓reduceIte]
    have hr : rPoint.size = k := by simpa [bne_iff_ne] using hsz
    rw [← Nat.add_zero ((k + 2) * (1 + transcriptSqueezeMaxAttempts))]
    refine isTotalQueryBound_bind
      (isTotalQueryBound_withForkLog _ _
        (isTotalQueryBound_romVerifyIPA hTrOps C.ipaOps side deriveU? (C.ckGens ck).size
          (C.ckH ck) (C.commitChecked ck) tr0 comm rPoint vEval prf hr))
      fun _ => by dsimp only [OracleComp.IsTotalQueryBound, OracleComp.IsQueryBound]; trivial

/-- Total query bound for `ipaProgDet`: `Q + (k + 2) * (1 + transcriptSqueezeMaxAttempts)`. -/
lemma isTotalQueryBound_ipaProgDet
    {F Comm Jac CK StdInst RelInst G : Type}
    [FieldModel F] [TranscriptField F] [AddCommGroup G]
    [C : LawfulCommitmentCurve F Comm Jac CK StdInst RelInst G]
    {trOps : ROTranscriptOps F Comm}
    (hTrOps : LawfulROTranscriptOps F Comm C.ipaOps.affineIsOnCurve trOps)
    (side : String) (deriveU? : Option Comm) (ck : CK) {k Q : Nat}
    (detProver : OracleComp Sha256ROSpec (ROTranscript × Comm × Array F × F × IPAProof Comm F))
    (hQ : detProver.IsTotalQueryBound Q) :
    (ipaProgDet (C := C) trOps side deriveU? ck k detProver).IsTotalQueryBound
      (Q + (k + 2) * (1 + transcriptSqueezeMaxAttempts)) :=
  isTotalQueryBound_bind hQ (isTotalQueryBound_ipaVerifDet hTrOps side deriveU? ck k)

/-- Exact reachable-ratchet verifier bound for `romVerifyIPA`: `R = k + 2` reachable ratchets
starting from `firstLabels = ["ipa_u_scale"]` and `knownReach = ∅`. -/
lemma isReachableVerifierBound_romVerifyIPA
    {F Affine Jacobian : Type} [FieldModel F]
    {isOn : Affine → Bool} {trOps : ROTranscriptOps F Affine}
    (hTrOps : LawfulROTranscriptOps F Affine isOn trOps)
    (ops : IPACurveOps Affine Jacobian F) (side : String)
    (deriveU? : Option Affine) (gensCount : Nat) (ckH : Affine)
    (commitChecked : Array F → Except String Jacobian)
    (tr : ROTranscript) (comm : Affine) (rPoint : Array F) (vEval : F)
    (proof : IPAProof Affine F) {k : Nat} (hr : rPoint.size = k) :
    IsReachableVerifierBound ["ipa_u_scale"]
      (romVerifyIPA ops trOps side deriveU? gensCount ckH commitChecked tr comm rPoint vEval proof)
      (k + 2) ∅ := by
  unfold romVerifyIPA
  dsimp only
  cases deriveU? with
  | none => exact isReachableVerifierBound_pure _ _ _ _
  | some U =>
      dsimp only
      split_ifs with hbad
      · exact isReachableVerifierBound_pure _ _ _ _
      · have hLsz : proof.L.size = k := by
          simp only [Bool.or_eq_true, bne_iff_ne, ne_eq, not_or] at hbad
          have hL : proof.L.size = rPoint.size := by_contra fun hne => hbad.1.1.1.1.1.1.1.2 hne
          exact hL.trans hr
        have htr4_sz : 68 <
            (trOps.absorbScalar (trOps.absorbScalarArray
              (trOps.absorbPoint (trOps.absorbPoint tr "ipa_U" U) "ipa_C" comm) "ipa_r" rPoint)
              "ipa_v" vEval).buf.size := by
          rw [hTrOps.absorbScalar_eq, hTrOps.absorbScalarArray_eq, hTrOps.absorbPoint_eq,
            ByteArray.size_append, ByteArray.size_append, ByteArray.size_append,
            hTrOps.pointEnc_size]
          omega
        have hqw_not_exp : isExpandQuery
            ((trOps.absorbScalar (trOps.absorbScalarArray
              (trOps.absorbPoint (trOps.absorbPoint tr "ipa_U" U) "ipa_C" comm) "ipa_r" rPoint)
              "ipa_v" vEval).buf ++
              encodeFramedHeaderBytes transcriptTagRatchet "ipa_u_scale") = false :=
          isExpandQuery_false_of_size_lt (by rw [ByteArray.size_append]; omega)
        have hqw_first : isFirstRatchetQuery ["ipa_u_scale"]
            ((trOps.absorbScalar (trOps.absorbScalarArray
              (trOps.absorbPoint (trOps.absorbPoint tr "ipa_U" U) "ipa_C" comm) "ipa_r" rPoint)
              "ipa_v" vEval).buf ++
              encodeFramedHeaderBytes transcriptTagRatchet "ipa_u_scale") = true :=
          isFirstRatchetQuery_of_mem (by simp) hqw_not_exp
        rw [show k + 2 = 1 + (k + 1) by omega, hTrOps.squeezeNonZero_eq]
        refine isReachableVerifierBound_squeezeWith_bind ["ipa_u_scale"] _ _ _ _ _ _ (k + 1) ∅
          (by simp [hqw_not_exp]) (Or.inl hqw_first) _ fun w dW => ?_
        dsimp only
        split_ifs
        · exact isReachableVerifierBound_pure _ _ _ _
        · refine isReachableVerifierBound_romReplayIPARounds_bind ["ipa_u_scale"] hTrOps side
            proof.L proof.R 1 ?_ ?_ k 0 (by omega) dW (insert dW ∅) (Finset.mem_insert_self dW ∅) _
          · intro _ _; exact isReachableVerifierBound_pure _ _ _ _
          · intro us dU S hdU
            dsimp only
            rw [hTrOps.squeeze_eq, show (1 : Nat) = 1 + 0 from rfl]
            have htr7_buf :
                (trOps.absorbPoint ⟨transcriptRatchetDomainTag.toUTF8 ++ dU.toByteArray⟩
                  "ipa_schnorr" proof.rSchnorr).buf =
                transcriptRatchetDomainTag.toUTF8 ++ dU.toByteArray ++
                  hTrOps.pointEnc "ipa_schnorr" proof.rSchnorr := by
              rw [hTrOps.absorbPoint_eq]
            have hrs : ratchetSeedOf
                ((trOps.absorbPoint ⟨transcriptRatchetDomainTag.toUTF8 ++ dU.toByteArray⟩
                  "ipa_schnorr" proof.rSchnorr).buf ++
                  encodeFramedHeaderBytes transcriptTagRatchet "ipa_schnorr") = some dU := by
              rw [htr7_buf]
              exact ratchetSeedOf_append_ratchet dU _ "ipa_schnorr"
            have hqc_sz : 68 <
                ((trOps.absorbPoint ⟨transcriptRatchetDomainTag.toUTF8 ++ dU.toByteArray⟩
                  "ipa_schnorr" proof.rSchnorr).buf ++
                  encodeFramedHeaderBytes transcriptTagRatchet "ipa_schnorr").size := by
              rw [ByteArray.size_append, hTrOps.absorbPoint_eq, ByteArray.size_append,
                hTrOps.pointEnc_size]
              omega
            refine isReachableVerifierBound_squeezeWith_bind ["ipa_u_scale"] _ _ _ _ _ _ 0 S
              (by rw [isExpandQuery_false_of_size_lt hqc_sz]; rfl) (Or.inr ⟨dU, hrs, hdU⟩) _ fun c _ => ?_
            dsimp only
            cases commitChecked _ with
            | error _ => exact isReachableVerifierBound_pure _ _ _ _
            | ok _ =>
                dsimp only
                split_ifs <;> exact isReachableVerifierBound_pure _ _ _ _

/-- Reachable-ratchet bound for `ipaVerifDet`: `R = k + 2` for every prover output `pOut`. -/
lemma isReachableVerifierBound_ipaVerifDet
    {F Comm Jac CK StdInst RelInst G : Type}
    [FieldModel F] [TranscriptField F] [AddCommGroup G]
    [C : LawfulCommitmentCurve F Comm Jac CK StdInst RelInst G]
    {trOps : ROTranscriptOps F Comm}
    (hTrOps : LawfulROTranscriptOps F Comm C.ipaOps.affineIsOnCurve trOps)
    (side : String) (deriveU? : Option Comm) (ck : CK) (k : Nat)
    (pOut : ROTranscript × Comm × Array F × F × IPAProof Comm F) :
    IsReachableVerifierBound ["ipa_u_scale"]
      (ipaVerifDet (C := C) trOps side deriveU? ck k pOut) (k + 2) ∅ := by
  rcases pOut with ⟨tr0, comm, rPoint, vEval, prf⟩
  dsimp only [ipaVerifDet]
  by_cases hsz : (rPoint.size != k) = true
  · simp only [hsz, ↓reduceIte]; exact isReachableVerifierBound_pure _ _ _ _
  · simp only [hsz, Bool.false_eq_true, ↓reduceIte]
    have hr : rPoint.size = k := by simpa [bne_iff_ne] using hsz
    rw [← Nat.add_zero (k + 2)]
    exact isReachableVerifierBound_bind ["ipa_u_scale"] _ _ (k + 2) 0 ∅
      (isReachableVerifierBound_withForkLog ["ipa_u_scale"] _ (k + 2) ∅
        (isReachableVerifierBound_romVerifyIPA hTrOps C.ipaOps side deriveU? (C.ckGens ck).size
          (C.ckH ck) (C.commitChecked ck) tr0 comm rPoint vEval prf hr))
      (fun _ _ _ => isReachableVerifierBound_pure _ _ 0 _)

/-! ## Section 3: Canonical Trace Decomposition & `Stage4TraceHyp` Lemmas -/

namespace IPAAux

lemma ratchetTrackEval_cache_births_preserved (firstLabels : List String)
    (tape : List Digest32) {α : Type} (oa : OracleComp Sha256ROSpec α) :
    ∀ (st : RatchetTrackState) (q : ByteArray),
      st.cache q ≠ none →
      (ratchetTrackEval firstLabels tape oa st).2.cache q = st.cache q ∧
      (ratchetTrackEval firstLabels tape oa st).2.births q = st.births q := by
  induction oa using OracleComp.inductionOn with
  | pure _ => intro st q _; exact ⟨rfl, rfl⟩
  | query_bind q0 k ih =>
      intro st q hne
      rw [ratchetTrackEval_query_bind]
      cases hq0 : st.cache q0 with
      | some v => exact ih v st q hne
      | none =>
          have hq_ne : q ≠ q0 := fun heq => by subst heq; exact hne hq0
          have hc' : (ratchetTrackStep firstLabels q0 (tape.getD st.realized.size default) st).cache q =
              st.cache q := by
            dsimp only [ratchetTrackStep, OracleSpec.QueryCache.cacheQuery]
            simp [Function.update, hq_ne]
          have hb' : (ratchetTrackStep firstLabels q0 (tape.getD st.realized.size default) st).births q =
              st.births q := by
            dsimp only [ratchetTrackStep]
            simp [Function.update, hq_ne]
          have hrec := ih (tape.getD st.realized.size default) _ q (hc'.symm ▸ hne)
          exact ⟨hrec.1.trans hc', hrec.2.trans hb'⟩

lemma ratchetTrackEval_cacheTapeInv (firstLabels : List String)
    (tape : List Digest32) {α : Type} (oa : OracleComp Sha256ROSpec α) :
    ∀ (st : RatchetTrackState),
      RatchetCacheTapeInv tape st →
      RatchetCacheTapeInv tape (ratchetTrackEval firstLabels tape oa st).2 := by
  induction oa using OracleComp.inductionOn with
  | pure _ => intro _ hc; exact hc
  | query_bind q0 k ih =>
      intro st hc
      rw [ratchetTrackEval_query_bind]
      cases hq0 : st.cache q0 with
      | some v => exact ih v st hc
      | none =>
          exact ih _ _ (ratchetCacheTapeInv_step firstLabels tape q0 st hq0 hc)

lemma ratchetTrackEval_realized_mono (firstLabels : List String)
    (tape : List Digest32) {α : Type} (oa : OracleComp Sha256ROSpec α) :
    ∀ (st : RatchetTrackState),
      st.realized.size ≤ (ratchetTrackEval firstLabels tape oa st).2.realized.size := by
  induction oa using OracleComp.inductionOn with
  | pure _ => intro _; exact le_rfl
  | query_bind q0 k ih =>
      intro st
      rw [ratchetTrackEval_query_bind]
      cases hq0 : st.cache q0 with
      | some v => exact ih v st
      | none =>
          refine le_trans ?_ (ih _ _)
          dsimp only [ratchetTrackStep]; rw [Array.size_push]; omega

lemma detEval_realized_mono {ι Ans α : Type} [DecidableEq ι] {roSpec : OracleSpec ι}
    (projAns : (i : ι) → Ans → roSpec.Range i) (aDef : Ans) (tape : List Ans)
    (oa : OracleComp roSpec α) :
    ∀ (cache : roSpec.QueryCache) (births : ι → Option Nat) (realized : Array Ans),
      realized.size ≤ (detEval projAns aDef tape oa cache births realized).2.2.2.size := by
  induction oa using OracleComp.inductionOn with
  | pure _ => intro _ _ _; exact le_rfl
  | query_bind q k ih =>
      intro cache births realized
      rw [detEval_query_bind]
      cases cache q with
      | some v => exact ih v cache births realized
      | none =>
          refine le_trans ?_ (ih _ _ _ _)
          rw [Array.size_push]; omega

lemma detEval_eq_of_agree_lt_realized {ι Ans α : Type} [DecidableEq ι] {roSpec : OracleSpec ι}
    (projAns : (i : ι) → Ans → roSpec.Range i) (aDef : Ans) (tape1 tape2 : List Ans)
    (oa : OracleComp roSpec α) :
    ∀ (cache : roSpec.QueryCache) (births : ι → Option Nat) (realized : Array Ans),
      (∀ i < (detEval projAns aDef tape1 oa cache births realized).2.2.2.size,
        tape1.getD i aDef = tape2.getD i aDef) →
      detEval projAns aDef tape2 oa cache births realized =
        detEval projAns aDef tape1 oa cache births realized := by
  induction oa using OracleComp.inductionOn with
  | pure _ => intro _ _ _ _; rfl
  | query_bind q k ih =>
      intro cache births realized hagree
      rw [detEval_query_bind] at hagree
      rw [detEval_query_bind, detEval_query_bind]
      cases hq : cache q with
      | some v =>
          rw [hq] at hagree
          exact ih v cache births realized hagree
      | none =>
          rw [hq] at hagree
          dsimp only at hagree ⊢
          have hlt : realized.size <
              (detEval projAns aDef tape1 (k (projAns q (tape1.getD realized.size aDef)))
                (cache.cacheQuery q (projAns q (tape1.getD realized.size aDef)))
                (Function.update births q (some realized.size))
                (realized.push (tape1.getD realized.size aDef))).2.2.2.size := by
            have hmono := detEval_realized_mono projAns aDef tape1
              (k (projAns q (tape1.getD realized.size aDef)))
              (cache.cacheQuery q (projAns q (tape1.getD realized.size aDef)))
              (Function.update births q (some realized.size))
              (realized.push (tape1.getD realized.size aDef))
            rw [Array.size_push] at hmono
            omega
          have hget : tape2.getD realized.size aDef = tape1.getD realized.size aDef :=
            (hagree realized.size hlt).symm
          rw [hget]
          exact ih _ _ _ _ hagree

lemma ratchetTrackEval_withForkLog_romSampleFromBase
    (firstLabels : List String) {F : Type}
    (modLimbs : Limbs4) (ofCanonical : Limbs4 → F) (fallback : F)
    (nonZero : Bool) (seed : Digest32) (ctr : UInt64) (m : Nat)
    (tape : List Digest32) (st : RatchetTrackState) (hc : RatchetCacheTapeInv tape st) :
    ctr.toNat + m < UInt64.size →
    let res := ratchetTrackEval firstLabels tape
      (withForkLog (romSampleFromBase modLimbs ofCanonical fallback nonZero
        transcriptExpandDomainTag seed ctr m)) st
    (∀ q ∈ res.1.2, ∃ t < m,
      q = encodeExpandQueryBytes transcriptExpandDomainTag seed (ctr + UInt64.ofNat t)) ∧
    (∀ q ∈ res.1.2, res.2.cache q ≠ none) ∧
    (∀ (st_ext : RatchetTrackState) (tail : List Nat),
      RatchetCacheTapeInv tape st_ext →
      (∀ q ∈ res.1.2, st_ext.births q = res.2.births q) →
      parseExpandSlot modLimbs ofCanonical fallback nonZero st_ext.realized.toList m
        (res.1.2.filterMap st_ext.births ++ tail) = some (res.1.1.1, tail)) ∧
    (∀ (cFinal : Sha256ROSpec.QueryCache),
      (∀ q d, res.2.cache q = some d → cFinal q = some d) →
      let qs := (List.range m).map fun i =>
        encodeExpandQueryBytes transcriptExpandDomainTag seed (ctr + UInt64.ofNat i)
      res.1.1.1 =
        (match firstAcceptedDigest modLimbs nonZero (qs.map fun q => (cFinal q).getD default) with
         | some d => digestToField ofCanonical d
         | none => fallback) ∧
      (firstAcceptedDigest modLimbs nonZero (qs.map fun q => (cFinal q).getD default) = none →
        ∀ t < m, ∃ d,
          cFinal (encodeExpandQueryBytes transcriptExpandDomainTag seed (ctr + UInt64.ofNat t)) = some d ∧
          digestAccepted modLimbs nonZero d = false)) := by
  have hsz : UInt64.size = 18446744073709551616 := rfl
  have h264 : (2 : Nat) ^ 64 = 18446744073709551616 := by norm_num
  induction m generalizing ctr st with
  | zero =>
      intro _
      have hres0 : ratchetTrackEval firstLabels tape
          (withForkLog (romSampleFromBase modLimbs ofCanonical fallback nonZero
            transcriptExpandDomainTag seed ctr 0)) st = (((fallback, ctr), []), st) := rfl
      dsimp only
      rw [hres0]
      refine ⟨by simp, by simp, fun _ _ _ _ => rfl, fun _ _ => ⟨rfl, fun _ t ht => by omega⟩⟩
  | succ m' ih =>
      intro hctr
      dsimp only
      let q0 := encodeExpandQueryBytes transcriptExpandDomainTag seed ctr
      have hctr_next : (ctr + 1).toNat + m' < UInt64.size := by
        have h1 : (ctr + 1).toNat = ctr.toNat + 1 := by
          rw [UInt64.toNat_add, UInt64.toNat_one, h264, Nat.mod_eq_of_lt (by rw [hsz] at hctr; omega)]
        omega
      have hadd_u_fn : ∀ t ≤ m', ctr + 1 + UInt64.ofNat t = ctr + UInt64.ofNat (t + 1) := by
        intro t ht
        apply UInt64.toNat_inj.mp
        have h1 : (ctr + 1).toNat = ctr.toNat + 1 := by
          rw [UInt64.toNat_add, UInt64.toNat_one, h264, Nat.mod_eq_of_lt (by rw [hsz] at hctr; omega)]
        have ht1 : (UInt64.ofNat t).toNat = t := by
          rw [UInt64.toNat_ofNat', h264, Nat.mod_eq_of_lt (by rw [hsz] at hctr; omega)]
        have ht2 : (UInt64.ofNat (t + 1)).toNat = t + 1 := by
          rw [UInt64.toNat_ofNat', h264, Nat.mod_eq_of_lt (by rw [hsz] at hctr; omega)]
        rw [UInt64.toNat_add, h1, ht1, h264, Nat.mod_eq_of_lt (by rw [hsz] at hctr; omega),
          UInt64.toNat_add, ht2, h264, Nat.mod_eq_of_lt (by rw [hsz] at hctr; omega)]
        omega
      have hqs_cons :
          ((List.range (m' + 1)).map fun i =>
            encodeExpandQueryBytes transcriptExpandDomainTag seed (ctr + UInt64.ofNat i)) =
          q0 :: ((List.range m').map fun i =>
            encodeExpandQueryBytes transcriptExpandDomainTag seed ((ctr + 1) + UInt64.ofNat i)) := by
        rw [List.range_succ_eq_map, List.map_cons, List.map_map]
        refine congrArg₂ List.cons (by simp [q0]) ?_
        refine List.map_congr_left fun t ht => ?_
        have htm : t < m' := List.mem_range.mp ht
        simp only [Function.comp_def]
        rw [hadd_u_fn t (Nat.le_of_lt htm)]
      have hstep :
          ratchetTrackEval firstLabels tape
            (withForkLog (romSampleFromBase modLimbs ofCanonical fallback nonZero
              transcriptExpandDomainTag seed ctr (m' + 1))) st =
          ratchetTrackEval firstLabels tape
            ((liftM (Sha256ROSpec.query q0)) >>= fun d =>
              let l := bytesTo255BitLimbs4 d.toByteArray
              if Limbs4.lt l modLimbs && (!nonZero || !limbs4IsZero l) then
                pure ((ofCanonical l, ctr + 1), [q0])
              else do
                let (p, qs) ← withForkLog (romSampleFromBase modLimbs ofCanonical fallback
                  nonZero transcriptExpandDomainTag seed (ctr + 1) m')
                pure (p, q0 :: qs)) st := by
        dsimp only [romSampleFromBase]
        rw [withForkLog_query_bind]
        congr 2; funext d; split_ifs <;> rfl
      have hstep1 : ∃ d st1 b0,
          st1.cache q0 = some d ∧ st1.births q0 = some b0 ∧
          tape.getD b0 default = d ∧ RatchetCacheTapeInv tape st1 ∧
          ratchetTrackEval firstLabels tape
            (withForkLog (romSampleFromBase modLimbs ofCanonical fallback nonZero
              transcriptExpandDomainTag seed ctr (m' + 1))) st =
          ratchetTrackEval firstLabels tape
            (let l := bytesTo255BitLimbs4 d.toByteArray
             if Limbs4.lt l modLimbs && (!nonZero || !limbs4IsZero l) then
               pure ((ofCanonical l, ctr + 1), [q0])
             else do
               let (p, qs) ← withForkLog (romSampleFromBase modLimbs ofCanonical fallback
                 nonZero transcriptExpandDomainTag seed (ctr + 1) m')
               pure (p, q0 :: qs)) st1 := by
        rw [hstep, ratchetTrackEval_query_bind]
        cases hq : st.cache q0 with
        | some d =>
            have hne : st.births q0 ≠ none := fun hb => by rw [(hc.none_iff q0).mpr hb] at hq; cases hq
            obtain ⟨b0, hb0⟩ := Option.ne_none_iff_exists'.mp hne
            have hok := hc.births_ok q0 b0 hb0
            have hd : tape.getD b0 default = d := Option.some.inj (hok.2.1.symm.trans hq)
            exact ⟨d, st, b0, hq, hb0, hd, hc, rfl⟩
        | none =>
            let d := tape.getD st.realized.size default
            let st1 := ratchetTrackStep firstLabels q0 d st
            have hc1 := ratchetCacheTapeInv_step firstLabels tape q0 st hq hc
            have hcq0 : st1.cache q0 = some d := by
              dsimp only [st1, ratchetTrackStep, OracleSpec.QueryCache.cacheQuery]; simp
            have hbq0 : st1.births q0 = some st.realized.size := by
              dsimp only [st1, ratchetTrackStep]; simp
            exact ⟨d, st1, st.realized.size, hcq0, hbq0, rfl, hc1, rfl⟩
      rcases hstep1 with ⟨d, st1, b0, hcq0, hbq0, hd0, hc1, heq⟩
      rw [heq]
      by_cases hacc : digestAccepted modLimbs nonZero d = true
      · have hcond : (Limbs4.lt (bytesTo255BitLimbs4 d.toByteArray) modLimbs &&
            (!nonZero || !limbs4IsZero (bytesTo255BitLimbs4 d.toByteArray))) = true := hacc
        simp only [hcond, ↓reduceIte, ratchetTrackEval_pure]
        refine ⟨?_, ?_, ?_, ?_⟩
        · intro q hq; simp only [List.mem_singleton] at hq; subst hq
          exact ⟨0, Nat.zero_lt_succ m', by simp [q0]⟩
        · intro q hq; simp only [List.mem_singleton] at hq; subst hq; rw [hcq0]; simp
        · intro st_ext tail hc_ext hb_ext
          have hb0_ext : st_ext.births q0 = some b0 := (hb_ext q0 (by simp)).trans hbq0
          have hget : st_ext.realized.toList.getD b0 default = d := by
            have hok := (hc_ext.births_ok q0 b0 hb0_ext).2.2
            rw [List.getD_eq_getElem?_getD, Array.getElem?_toList, hok]
            exact hd0
          simp only [List.filterMap_cons, hb0_ext, List.filterMap_nil, List.cons_append,
            List.nil_append, parseExpandSlot, hget, hacc, ↓reduceIte]
        · intro cFinal hcf
          have hc0 : cFinal q0 = some d := hcf q0 d hcq0
          rw [hqs_cons, List.map_cons, hc0, Option.getD_some, firstAcceptedDigest, ite_eq_left hacc]
          exact ⟨rfl, fun h => by cases h⟩
      · have haccf : digestAccepted modLimbs nonZero d = false := Bool.eq_false_iff.mpr hacc
        have hcond : (Limbs4.lt (bytesTo255BitLimbs4 d.toByteArray) modLimbs &&
            (!nonZero || !limbs4IsZero (bytesTo255BitLimbs4 d.toByteArray))) = false := haccf
        simp only [hcond, Bool.false_eq_true, ↓reduceIte, ratchetTrackEval_bind, ratchetTrackEval_pure]
        let res_sub := ratchetTrackEval firstLabels tape
          (withForkLog (romSampleFromBase modLimbs ofCanonical fallback nonZero
            transcriptExpandDomainTag seed (ctr + 1) m')) st1
        obtain ⟨hqs_sub, hc_sub, hparse_sub, hfa_sub⟩ := ih (ctr + 1) st1 hc1 hctr_next
        have hpres0 := ratchetTrackEval_cache_births_preserved firstLabels tape
          (withForkLog (romSampleFromBase modLimbs ofCanonical fallback nonZero
            transcriptExpandDomainTag seed (ctr + 1) m')) st1 q0 (by simp [hcq0])
        refine ⟨?_, ?_, ?_, ?_⟩
        · intro q hq
          rcases List.mem_cons.mp hq with rfl | hqm
          · exact ⟨0, Nat.zero_lt_succ m', by simp [q0]⟩
          · obtain ⟨t, ht, hqt⟩ := hqs_sub q hqm
            exact ⟨t + 1, Nat.succ_lt_succ ht, by rw [hqt, hadd_u_fn t (Nat.le_of_lt ht)]⟩
        · intro q hq
          rcases List.mem_cons.mp hq with rfl | hqm
          · rw [hpres0.1]; simp [hcq0]
          · exact hc_sub q hqm
        · intro st_ext tail hc_ext hb_ext
          have hb0_ext : st_ext.births q0 = some b0 :=
            (hb_ext q0 List.mem_cons_self).trans (hpres0.2.trans hbq0)
          have hget : st_ext.realized.toList.getD b0 default = d := by
            have hok := (hc_ext.births_ok q0 b0 hb0_ext).2.2
            rw [List.getD_eq_getElem?_getD, Array.getElem?_toList, hok]
            exact hd0
          rw [List.filterMap_cons, hb0_ext]
          dsimp only [Option.toList]
          rw [List.cons_append, parseExpandSlot, hget, ite_eq_right (by simp [haccf])]
          exact hparse_sub st_ext tail hc_ext (fun q hq => hb_ext q (List.mem_cons_of_mem _ hq))
        · intro cFinal hcf
          have hc0 : cFinal q0 = some d := hcf q0 d (hpres0.1.trans hcq0)
          obtain ⟨hval_sub, hmiss_sub⟩ := hfa_sub cFinal hcf
          rw [hqs_cons, List.map_cons, hc0, Option.getD_some, firstAcceptedDigest,
            ite_eq_right (by simp [haccf])]
          refine ⟨hval_sub, fun hnone t ht => ?_⟩
          cases t with
          | zero =>
              exact ⟨d, by rw [show ctr + UInt64.ofNat 0 = ctr from UInt64.add_zero ctr]; exact hc0, haccf⟩
          | succ t' =>
              obtain ⟨dt, hcdt, hadt⟩ := hmiss_sub hnone t' (Nat.lt_of_succ_lt_succ ht)
              exact ⟨dt, by rw [← hadd_u_fn t' (by omega)]; exact hcdt, hadt⟩

lemma ratchetTrackEval_withForkLog_ratchet
    (firstLabels : List String) (tape : List Digest32) (tr : ROTranscript) (label : String)
    (st : RatchetTrackState) (hc : RatchetCacheTapeInv tape st) :
    let q_r := tr.buf ++ encodeFramedHeaderBytes transcriptTagRatchet label
    let res := ratchetTrackEval firstLabels tape (withForkLog (tr.ratchet label)) st
    ∃ (seed : Digest32) (b_r : Nat),
      res.1.2 = [q_r] ∧
      res.2.births q_r = some b_r ∧
      res.2.cache q_r = some seed ∧
      tape.getD b_r default = seed ∧
      res.1.1 = (seed, ⟨transcriptRatchetDomainTag.toUTF8 ++ seed.toByteArray⟩) := by
  intro q_r res
  dsimp only [res, ROTranscript.ratchet]
  rw [withForkLog_query_bind, ratchetTrackEval_query_bind]
  cases hq : st.cache q_r with
  | some d =>
      simp only [withForkLog_pure, pure_bind, ratchetTrackEval_pure]
      have hne : st.births q_r ≠ none := fun hb => by rw [(hc.none_iff q_r).mpr hb] at hq; cases hq
      obtain ⟨b_r, hbr⟩ := Option.ne_none_iff_exists'.mp hne
      have hd : tape.getD b_r default = d := Option.some.inj ((hc.births_ok q_r b_r hbr).2.1.symm.trans hq)
      exact ⟨d, b_r, rfl, hbr, hq, hd, rfl⟩
  | none =>
      let d := tape.getD st.realized.size default
      dsimp only
      simp only [withForkLog_pure, pure_bind, ratchetTrackEval_pure]
      refine ⟨d, st.realized.size, rfl, ?_, ?_, rfl, rfl⟩
      · dsimp only [ratchetTrackStep]; simp [q_r]
      · dsimp only [ratchetTrackStep, OracleSpec.QueryCache.cacheQuery]; simp [q_r, d]

lemma ratchetTrackEval_withForkLog_squeezeWith
    (firstLabels : List String) {F : Type}
    (modLimbs : Limbs4) (ofCanonical : Limbs4 → F) (fallback : F)
    (nonZero : Bool) (tr : ROTranscript) (label : String)
    (tape : List Digest32) (st : RatchetTrackState) (hc : RatchetCacheTapeInv tape st) :
    let q_r := tr.buf ++ encodeFramedHeaderBytes transcriptTagRatchet label
    let res := ratchetTrackEval firstLabels tape
      (withForkLog (ROTranscript.squeezeWith modLimbs ofCanonical fallback nonZero tr label)) st
    ∃ (seed : Digest32) (b_r : Nat),
      res.1.2.head? = some q_r ∧
      (∀ q ∈ res.1.2, q = q_r ∨ isExpandQuery q = true) ∧
      (∀ q ∈ res.1.2, res.2.cache q ≠ none) ∧
      res.2.births q_r = some b_r ∧
      res.2.cache q_r = some seed ∧
      tape.getD b_r default = seed ∧
      res.1.1.2 = ⟨transcriptRatchetDomainTag.toUTF8 ++ seed.toByteArray⟩ ∧
      (∀ (st_ext : RatchetTrackState) (tail : List Nat),
        RatchetCacheTapeInv tape st_ext →
        (∀ q ∈ res.1.2, st_ext.births q = res.2.births q) →
        parseSqueezeSlot modLimbs ofCanonical fallback nonZero st_ext.realized.toList
          (res.1.2.filterMap st_ext.births ++ tail) = some (b_r, res.1.1.1, tail)) ∧
      (∀ (cFinal : Sha256ROSpec.QueryCache),
        (∀ q d, res.2.cache q = some d → cFinal q = some d) →
        let qs := (List.range transcriptSqueezeMaxAttempts).map fun i =>
          encodeExpandQueryBytes transcriptExpandDomainTag seed i.toUInt64
        res.1.1.1 =
          (match firstAcceptedDigest modLimbs nonZero (qs.map fun q => (cFinal q).getD default) with
           | some d => digestToField ofCanonical d
           | none => fallback) ∧
        (firstAcceptedDigest modLimbs nonZero (qs.map fun q => (cFinal q).getD default) = none →
          ∀ t < 1024, ∃ d,
            cFinal (encodeExpandQueryBytes transcriptExpandDomainTag seed (UInt64.ofNat t)) = some d ∧
            digestAccepted modLimbs nonZero d = false)) := by
  intro q_r res
  have hsz : (0 : UInt64).toNat + transcriptSqueezeMaxAttempts < UInt64.size := by
    change 0 + 1024 < 18446744073709551616; norm_num
  have hbind1 :
      res =
      let r1 := ratchetTrackEval firstLabels tape (withForkLog (tr.ratchet label)) st
      let r2 := ratchetTrackEval firstLabels tape
        (withForkLog (romSampleFromBase modLimbs ofCanonical fallback nonZero
          transcriptExpandDomainTag r1.1.1.1 0 transcriptSqueezeMaxAttempts)) r1.2
      (((r2.1.1.1, r1.1.1.2), r1.1.2 ++ r2.1.2), r2.2) := by
    dsimp only [res, ROTranscript.squeezeWith]
    rw [withForkLog_bind, ratchetTrackEval_bind]
    dsimp only
    rw [withForkLog_bind, ratchetTrackEval_bind]
    simp only [withForkLog_pure, pure_bind, List.append_nil]
    rw [ratchetTrackEval_bind]; dsimp only; simp only [ratchetTrackEval_pure]
  obtain ⟨seed, b_r, hqs1, hbr1, hcr1, htr1, hres1⟩ :=
    ratchetTrackEval_withForkLog_ratchet firstLabels tape tr label st hc
  let r1 := ratchetTrackEval firstLabels tape (withForkLog (tr.ratchet label)) st
  have hc1 : RatchetCacheTapeInv tape r1.2 :=
    ratchetTrackEval_cacheTapeInv firstLabels tape (withForkLog (tr.ratchet label)) st hc
  have hr1_seed : r1.1.1.1 = seed := by rw [hres1]
  have hr1_tr : r1.1.1.2 = ⟨transcriptRatchetDomainTag.toUTF8 ++ seed.toByteArray⟩ := by rw [hres1]
  let r2 := ratchetTrackEval firstLabels tape
    (withForkLog (romSampleFromBase modLimbs ofCanonical fallback nonZero
      transcriptExpandDomainTag seed 0 transcriptSqueezeMaxAttempts)) r1.2
  have hexp := ratchetTrackEval_withForkLog_romSampleFromBase firstLabels modLimbs ofCanonical fallback
    nonZero seed 0 transcriptSqueezeMaxAttempts tape r1.2 hc1 hsz
  have hres_eq : res = (((r2.1.1.1, r1.1.1.2), r1.1.2 ++ r2.1.2), r2.2) := by
    rw [hbind1]; dsimp only [r1, r2]; rw [hr1_seed]
  have hqs_eq : res.1.2 = q_r :: r2.1.2 := by rw [hres_eq]; dsimp only; rw [hqs1]; rfl
  have hst_eq : res.2 = r2.2 := by rw [hres_eq]
  have hpres_r := ratchetTrackEval_cache_births_preserved firstLabels tape
    (withForkLog (romSampleFromBase modLimbs ofCanonical fallback nonZero
      transcriptExpandDomainTag seed 0 transcriptSqueezeMaxAttempts)) r1.2 q_r
    (by dsimp only [r1, q_r]; rw [hcr1]; simp)
  refine ⟨seed, b_r, by rw [hqs_eq]; rfl, ?_, ?_, ?_, ?_, htr1, ?_, ?_, ?_⟩
  · intro q hq
    rw [hqs_eq] at hq
    rcases List.mem_cons.mp hq with rfl | hq2
    · exact Or.inl rfl
    · obtain ⟨t, _, hqt⟩ := hexp.1 q hq2
      exact Or.inr (by rw [hqt]; exact isExpandQuery_encodeExpandQueryBytes _ _)
  · intro q hq
    rw [hqs_eq] at hq
    rcases List.mem_cons.mp hq with rfl | hq2
    · rw [hst_eq]; dsimp only [r2]; rw [hpres_r.1, hcr1]; simp
    · rw [hst_eq]; exact hexp.2.1 q hq2
  · rw [hst_eq]; dsimp only [r2]; rw [hpres_r.2]; exact hbr1
  · rw [hst_eq]; dsimp only [r2]; rw [hpres_r.1]; exact hcr1
  · rw [hres_eq]; exact hr1_tr
  · intro st_ext tail hc_ext hb_ext
    have hbr_ext : st_ext.births q_r = some b_r := by
      have h1 := hb_ext q_r (by rw [hqs_eq]; simp)
      rw [h1, hst_eq]; dsimp only [r2]; rw [hpres_r.2]; exact hbr1
    have hparse := hexp.2.2.1 st_ext tail hc_ext fun q hq => by
      have h1 := hb_ext q (by rw [hqs_eq]; exact List.mem_cons_of_mem _ hq)
      rwa [hst_eq] at h1
    rw [hqs_eq, List.filterMap_cons, hbr_ext]
    dsimp only [Option.toList]
    rw [List.cons_append, parseSqueezeSlot]
    dsimp only
    rw [hparse]
    rw [hres_eq]
    rfl
  · intro cFinal hcf
    have hcf2 : ∀ q d, r2.2.cache q = some d → cFinal q = some d := fun q d h => hcf q d (hst_eq.symm ▸ h)
    obtain ⟨hval, hmiss⟩ := hexp.2.2.2 cFinal hcf2
    have hqs_u :
        ((List.range transcriptSqueezeMaxAttempts).map fun i =>
          encodeExpandQueryBytes transcriptExpandDomainTag seed ((0 : UInt64) + UInt64.ofNat i)) =
        ((List.range transcriptSqueezeMaxAttempts).map fun i =>
          encodeExpandQueryBytes transcriptExpandDomainTag seed i.toUInt64) := by
      refine List.map_congr_left fun i _ => ?_
      rw [UInt64.zero_add]
    rw [hqs_u] at hval hmiss
    refine ⟨by rw [hres_eq]; exact hval, fun hnone t ht => ?_⟩
    obtain ⟨d, hd, ha⟩ := hmiss hnone t ht
    rw [UInt64.zero_add] at hd
    exact ⟨d, hd, ha⟩

lemma ratchetTrackEval_withForkLog_romReplayIPARounds
    (firstLabels : List String) {F Affine : Type} [FieldModel F]
    {isOn : Affine → Bool} {trOps : ROTranscriptOps F Affine}
    (hTrOps : LawfulROTranscriptOps F Affine isOn trOps)
    (side : String) (ls rs : Array Affine) (tape : List Digest32) :
    ∀ (m j : Nat) (hm : j + m = ls.size) (hrs : ls.size = rs.size),
      ∀ (seedPrev : Digest32) (usIn : Array F) (st : RatchetTrackState),
        RatchetCacheTapeInv tape st →
        ∀ (usOut : Array F) (trOut : ROTranscript),
          let res := ratchetTrackEval firstLabels tape
            (withForkLog (romReplayIPARounds trOps side ls rs j
              ⟨transcriptRatchetDomainTag.toUTF8 ++ seedPrev.toByteArray⟩ usIn)) st
          res.1.1 = .ok (usOut, trOut) →
          ∃ (uSlots : Fin m → Nat) (uVals : Fin m → F) (uSeeds : Fin m → Digest32)
            (uQs : Fin m → ByteArray) (husSz : usOut.size = usIn.size + m),
            (∀ t (ht : t < usIn.size), usOut[t]'(by omega) = usIn[t]'ht) ∧
            (∀ r : Fin m, usOut[usIn.size + r.val]'(by omega) = uVals r ∧ uVals r ≠ 0) ∧
            (∀ r : Fin m,
              let prevS := if _hr : r.val = 0 then seedPrev else uSeeds ⟨r.val - 1, by omega⟩
              uQs r = (trOps.absorbPoint (trOps.absorbPoint
                ⟨transcriptRatchetDomainTag.toUTF8 ++ prevS.toByteArray⟩
                "ipa_L" (ls[j + r.val]'(by omega)))
                "ipa_R" (rs[j + r.val]'(by omega))).buf ++
                encodeFramedHeaderBytes transcriptTagRatchet "ipa_round") ∧
            trOut = (if hm : m = 0 then ⟨transcriptRatchetDomainTag.toUTF8 ++ seedPrev.toByteArray⟩
              else ⟨transcriptRatchetDomainTag.toUTF8 ++ (uSeeds ⟨m - 1, by omega⟩).toByteArray⟩) ∧
            (∀ q ∈ res.1.2, res.2.cache q ≠ none) ∧
            (∀ r : Fin m,
              res.2.births (uQs r) = some (uSlots r) ∧
              res.2.cache (uQs r) = some (uSeeds r) ∧
              tape.getD (uSlots r) default = uSeeds r) ∧
            (∀ (st_ext : RatchetTrackState) (tail : List Nat),
              RatchetCacheTapeInv tape st_ext →
              (∀ q ∈ res.1.2, st_ext.births q = res.2.births q) →
              parseSqueezeLoop hTrOps.modLimbs hTrOps.ofCanonical hTrOps.fallbackOne true
                st_ext.realized.toList m (res.1.2.filterMap st_ext.births ++ tail) =
                some ((List.finRange m).map (fun r => (uSlots r, uVals r)), tail)) ∧
            (∀ (cFinal : Sha256ROSpec.QueryCache),
              (∀ q d, res.2.cache q = some d → cFinal q = some d) →
              ∀ r : Fin m,
                let qs := (List.range transcriptSqueezeMaxAttempts).map fun i =>
                  encodeExpandQueryBytes transcriptExpandDomainTag (uSeeds r) i.toUInt64
                uVals r =
                  (match firstAcceptedDigest hTrOps.modLimbs true (qs.map fun q => (cFinal q).getD default) with
                   | some d => digestToField hTrOps.ofCanonical d
                   | none => hTrOps.fallbackOne) ∧
                (firstAcceptedDigest hTrOps.modLimbs true (qs.map fun q => (cFinal q).getD default) = none →
                  ∀ t < 1024, ∃ d,
                    cFinal (encodeExpandQueryBytes transcriptExpandDomainTag (uSeeds r) (UInt64.ofNat t)) = some d ∧
                    digestAccepted hTrOps.modLimbs true d = false)) := by
  intro m
  induction m with
  | zero =>
      intro j hm hrs seedPrev usIn st _ usOut trOut res hok
      have hnot : ¬ (j < ls.size) := by omega
      have hres0 : res =
          ((.ok (usIn, ⟨transcriptRatchetDomainTag.toUTF8 ++ seedPrev.toByteArray⟩), []), st) := by
        dsimp only [res]; unfold romReplayIPARounds; simp [hnot, withForkLog_pure, ratchetTrackEval_pure]
      rw [hres0] at hok ⊢
      simp only [Except.ok.injEq, Prod.mk.injEq] at hok
      rcases hok with ⟨rfl, rfl⟩
      refine ⟨Fin.elim0, Fin.elim0, Fin.elim0, Fin.elim0, by simp, fun t ht => rfl,
        fun r => Fin.elim0 r, fun r => Fin.elim0 r, by simp, by simp, fun r => Fin.elim0 r,
        fun _ _ _ _ => rfl, fun _ _ r => Fin.elim0 r⟩
  | succ m' ih =>
      intro j hm hrs seedPrev usIn st hc usOut trOut res hok
      have hj : j < ls.size := by omega
      have hrj : j < rs.size := by omega
      let tr2 := trOps.absorbPoint (trOps.absorbPoint
        ⟨transcriptRatchetDomainTag.toUTF8 ++ seedPrev.toByteArray⟩ "ipa_L" ls[j]) "ipa_R" rs[j]
      let q_j := tr2.buf ++ encodeFramedHeaderBytes transcriptTagRatchet "ipa_round"
      let r1 := ratchetTrackEval firstLabels tape
        (withForkLog (ROTranscript.squeezeWith hTrOps.modLimbs hTrOps.ofCanonical
          hTrOps.fallbackOne true tr2 "ipa_round")) st
      have hstep :
          res =
          let r2 := ratchetTrackEval firstLabels tape
            (withForkLog (if r1.1.1.1 == 0 then
              pure (.error s!"{side}.IPA.verify: squeezed zero challenge")
            else
              romReplayIPARounds trOps side ls rs (j + 1) r1.1.1.2 (usIn.push r1.1.1.1))) r1.2
          ((r2.1.1, r1.1.2 ++ r2.1.2), r2.2) := by
        dsimp only [res]
        conv_lhs => unfold romReplayIPARounds
        simp only [hj, hrj, ↓reduceDIte, hTrOps.squeezeNonZero_eq]
        rw [withForkLog_bind, ratchetTrackEval_bind]
        dsimp only [r1, tr2]
        rw [ratchetTrackEval_bind]; dsimp only; simp only [ratchetTrackEval_pure]
      rw [hstep] at hok ⊢
      obtain ⟨seed0, b0, _, _, hcr1_ne, hbr0, hcr0, htd0, htr1, hparse1, hfa1⟩ :=
        ratchetTrackEval_withForkLog_squeezeWith firstLabels hTrOps.modLimbs hTrOps.ofCanonical
          hTrOps.fallbackOne true tr2 "ipa_round" tape st hc
      have hc1 : RatchetCacheTapeInv tape r1.2 :=
        ratchetTrackEval_cacheTapeInv firstLabels tape _ st hc
      have huj_ne : r1.1.1.1 ≠ 0 := by
        intro h0
        simp only [h0, beq_self_eq_true, ↓reduceIte, withForkLog_pure, ratchetTrackEval_pure] at hok
        cases hok
      have hbeq_f : (r1.1.1.1 == 0) = false := beq_false_of_ne huj_ne
      have htr1' : r1.1.1.2 = ⟨transcriptRatchetDomainTag.toUTF8 ++ seed0.toByteArray⟩ := htr1
      simp only [hbeq_f, Bool.false_eq_true, ↓reduceIte, htr1'] at hok ⊢
      set r2 := ratchetTrackEval firstLabels tape
        (withForkLog (romReplayIPARounds trOps side ls rs (j + 1)
          ⟨transcriptRatchetDomainTag.toUTF8 ++ seed0.toByteArray⟩ (usIn.push r1.1.1.1))) r1.2
      have hok2 : r2.1.1 = .ok (usOut, trOut) := hok
      obtain ⟨uSlots', uVals', uSeeds', uQs', husSz', husPre', husVal', huQs', htrOut',
          hc2_ne, hb2, hparse2, hfa2⟩ :=
        ih (j + 1) (by omega) hrs seed0 (usIn.push r1.1.1.1) r1.2 hc1 usOut trOut hok2
      have hpres0 := ratchetTrackEval_cache_births_preserved firstLabels tape
        (withForkLog (romReplayIPARounds trOps side ls rs (j + 1)
          ⟨transcriptRatchetDomainTag.toUTF8 ++ seed0.toByteArray⟩ (usIn.push r1.1.1.1)))
        r1.2 q_j (by dsimp only [r1, q_j]; rw [hcr0]; simp)
      let uSlots : Fin (m' + 1) → Nat := Fin.cons b0 uSlots'
      let uVals : Fin (m' + 1) → F := Fin.cons r1.1.1.1 uVals'
      let uSeeds : Fin (m' + 1) → Digest32 := Fin.cons seed0 uSeeds'
      let uQs : Fin (m' + 1) → ByteArray := Fin.cons q_j uQs'
      refine ⟨uSlots, uVals, uSeeds, uQs, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · rw [husSz', Array.size_push]; omega
      · intro t ht
        have h1 := husPre' t (by rw [Array.size_push]; omega)
        rw [h1, Array.getElem_push_lt ht]
      · intro r
        refine Fin.cases ?_ ?_ r
        · simp only [Fin.val_zero, Nat.add_zero, uVals, Fin.cons_zero]
          have h1 := husPre' usIn.size (by rw [Array.size_push]; omega)
          rw [h1, Array.getElem_push_eq]
          exact ⟨rfl, huj_ne⟩
        · intro r'
          simp only [Fin.val_succ, uVals, Fin.cons_succ]
          have h1 := husVal' r'
          simp only [Array.size_push] at h1
          have hidx : usIn.size + 1 + r'.val = usIn.size + (r'.val + 1) := by omega
          simpa [hidx] using h1
      · intro r
        refine Fin.cases ?_ ?_ r
        · simp only [Fin.val_zero, ↓reduceDIte, Nat.add_zero, uQs, Fin.cons_zero, q_j, tr2]
        · intro r'
          simp only [Fin.val_succ, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceDIte,
            Nat.add_sub_cancel, uQs, Fin.cons_succ]
          have h1 := huQs' r'
          have hidx : j + 1 + r'.val = j + (r'.val + 1) := by omega
          have hprev :
              (if hr : r'.val = 0 then seed0 else uSeeds' ⟨r'.val - 1, by omega⟩) =
              uSeeds ⟨r'.val, by omega⟩ := by
            by_cases h0 : r'.val = 0
            · rw [dite_eq_left h0, show (⟨r'.val, by omega⟩ : Fin (m' + 1)) = 0 from Fin.ext h0]
              rfl
            · rw [dite_eq_right h0,
                show (⟨r'.val, by omega⟩ : Fin (m' + 1)) = Fin.succ ⟨r'.val - 1, by omega⟩ from
                  Fin.ext (by simp; omega)]
              rfl
          simpa [hidx, hprev] using h1
      · simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceDIte, Nat.add_sub_cancel]
        rw [htrOut']
        cases m' with
        | zero => simp [uSeeds]
        | succ m'' =>
            change _ = (⟨transcriptRatchetDomainTag.toUTF8 ++ (uSeeds (Fin.succ ⟨m'', by omega⟩)).toByteArray⟩ : ROTranscript)
            rfl
      · intro q hq
        rcases List.mem_append.mp hq with hq1 | hq2
        · have hne1 := hcr1_ne q hq1
          have hpres := ratchetTrackEval_cache_births_preserved firstLabels tape
            (withForkLog (romReplayIPARounds trOps side ls rs (j + 1)
              ⟨transcriptRatchetDomainTag.toUTF8 ++ seed0.toByteArray⟩ (usIn.push r1.1.1.1)))
            r1.2 q hne1
          rw [hpres.1]; exact hne1
        · exact hc2_ne q hq2
      · intro r
        refine Fin.cases ?_ ?_ r
        · simp only [uQs, uSlots, uSeeds, Fin.cons_zero]
          exact ⟨hpres0.2.trans hbr0, hpres0.1.trans hcr0, htd0⟩
        · intro r'
          simp only [uQs, uSlots, uSeeds, Fin.cons_succ]
          exact hb2 r'
      · intro st_ext tail hc_ext hb_ext
        have hb_ext1 : ∀ q ∈ r1.1.2, st_ext.births q = r1.2.births q := fun q hq => by
          have h1 := hb_ext q (List.mem_append_left _ hq)
          have hpres := ratchetTrackEval_cache_births_preserved firstLabels tape
            (withForkLog (romReplayIPARounds trOps side ls rs (j + 1)
              ⟨transcriptRatchetDomainTag.toUTF8 ++ seed0.toByteArray⟩ (usIn.push r1.1.1.1)))
            r1.2 q (hcr1_ne q hq)
          exact h1.trans hpres.2
        have hb_ext2 : ∀ q ∈ r2.1.2, st_ext.births q = r2.2.births q := fun q hq =>
          hb_ext q (List.mem_append_right _ hq)
        rw [List.filterMap_append, List.append_assoc, parseSqueezeLoop]
        dsimp only
        rw [hparse1 st_ext (r2.1.2.filterMap st_ext.births ++ tail) hc_ext hb_ext1]
        dsimp only [bind, Option.bind]
        rw [hparse2 st_ext tail hc_ext hb_ext2]
        dsimp only [pure]
        congr 1; congr 1
        rw [List.finRange_succ, List.map_cons, List.map_map]
        rfl
      · intro cFinal hcf r
        refine Fin.cases ?_ ?_ r
        · simp only [uVals, uSeeds, Fin.cons_zero]
          refine hfa1 cFinal fun q d hqd => hcf q d ?_
          have hpres := ratchetTrackEval_cache_births_preserved firstLabels tape
            (withForkLog (romReplayIPARounds trOps side ls rs (j + 1)
              ⟨transcriptRatchetDomainTag.toUTF8 ++ seed0.toByteArray⟩ (usIn.push r1.1.1.1)))
            r1.2 q (by dsimp only [r1]; rw [hqd]; simp)
          exact hpres.1.trans hqd
        · intro r'
          simp only [uVals, uSeeds, Fin.cons_succ]
          exact hfa2 cFinal hcf r'

end IPAAux

/-- Complete execution witness for any accepting run `runView (ipaProgDet ...) ω = some v`,
exposing decoded Stage-4 slots, challenges, ratchet queries, seeds, `ipaAcceptsAtChallenges`,
`firstAcceptedDigest` characterization, and `forbHit = false` strict monotonicity. -/
structure IPAAcceptTrace
    {F Comm Jac CK StdInst RelInst G : Type}
    [FieldModel F] [TranscriptField F] [AddCommGroup G]
    [C : LawfulCommitmentCurve F Comm Jac CK StdInst RelInst G]
    {trOps : ROTranscriptOps F Comm}
    (hTrOps : LawfulROTranscriptOps F Comm C.ipaOps.affineIsOnCurve trOps)
    (side : String) (uIpa : Comm) (ck : CK) (k : Nat)
    (detProver : OracleComp Sha256ROSpec (ROTranscript × Comm × Array F × F × IPAProof Comm F))
    (ω : List Digest32) (v : Stage4View (Array F × F × IPAProof Unit F)) where
  tr0 : ROTranscript
  comm : Comm
  rPoint : Array F
  vEval : F
  prf : IPAProof Comm F
  sp : DecodedStage4 F k
  qW : ByteArray
  qU : Fin k → ByteArray
  qC : ByteArray
  seedW : Digest32
  seedU : Fin k → Digest32
  seedC : Digest32
  prover_eq : (detEval (fun _ d => d) default ω detProver ∅ (fun _ => none) #[]).1 =
    (tr0, comm, rPoint, vEval, prf)
  full_eq : (evalDetPure (fun _ d => d) default
    (ipaProgDet (C := C) trOps side (some uIpa) ck k detProver) ω).1 =
    some ((comm, rPoint, vEval), v.1, v.2.1)
  proj_eq : v.1 = (rPoint, vEval, ipaEraseProof prf)
  decode_eq : ipaDecodeStage4 k hTrOps.modLimbs hTrOps.ofCanonical
    hTrOps.fallbackZero hTrOps.fallbackOne v = some sp
  rPoint_size : rPoint.size = k
  L_size : prf.L.size = k
  R_size : prf.R.size = k
  sp_fields : sp.prefixSlots = [] ∧ sp.hasAlpha = false ∧ sp.alpha = 0 ∧
    sp.rU = rPoint ∧ sp.wU = vEval ∧ sp.eU = 0 ∧ sp.z1 = prf.z1 ∧ sp.z2 = prf.z2
  uIpa_on : C.ipaOps.affineIsOnCurve uIpa = true
  ckH_on : C.ipaOps.affineIsOnCurve (C.ckH ck) = true
  comm_on : C.ipaOps.affineIsOnCurve comm = true
  rS_on : C.ipaOps.affineIsOnCurve prf.rSchnorr = true
  L_on : ∀ j : Fin k, C.ipaOps.affineIsOnCurve (prf.L[j.val]'(L_size.symm ▸ j.isLt)) = true
  R_on : ∀ j : Fin k, C.ipaOps.affineIsOnCurve (prf.R[j.val]'(R_size.symm ▸ j.isLt)) = true
  w_ne : sp.w ≠ 0
  us_ne : ∀ j : Fin k, sp.us j ≠ 0
  wSlot_lt : sp.wSlot < v.2.2.length
  uSlots_lt : ∀ j : Fin k, sp.uSlots j < v.2.2.length
  cSlot_lt : sp.cSlot < v.2.2.length
  qW_eq : qW = (trOps.absorbScalar (trOps.absorbScalarArray
    (trOps.absorbPoint (trOps.absorbPoint tr0 "ipa_U" uIpa) "ipa_C" comm) "ipa_r" rPoint)
    "ipa_v" vEval).buf ++ encodeFramedHeaderBytes transcriptTagRatchet "ipa_u_scale"
  qU_eq : ∀ j : Fin k,
    let prevS := if _hj : j.val = 0 then seedW else seedU ⟨j.val - 1, by omega⟩
    qU j = (trOps.absorbPoint (trOps.absorbPoint
      ⟨transcriptRatchetDomainTag.toUTF8 ++ prevS.toByteArray⟩
      "ipa_L" (prf.L[j.val]'(L_size.symm ▸ j.isLt)))
      "ipa_R" (prf.R[j.val]'(R_size.symm ▸ j.isLt))).buf ++
      encodeFramedHeaderBytes transcriptTagRatchet "ipa_round"
  qC_eq : ∀ (hk : 1 ≤ k),
    qC = (trOps.absorbPoint
      ⟨transcriptRatchetDomainTag.toUTF8 ++ (seedU ⟨k - 1, by omega⟩).toByteArray⟩
      "ipa_schnorr" prf.rSchnorr).buf ++
      encodeFramedHeaderBytes transcriptTagRatchet "ipa_schnorr"
  qW_not_exp : !isExpandQuery qW = true
  qU_not_exp : ∀ j : Fin k, !isExpandQuery (qU j) = true
  qC_not_exp : !isExpandQuery qC = true
  qW_first : isFirstRatchetQuery ["ipa_u_scale"] qW = true
  qU_not_first : ∀ j : Fin k, !isFirstRatchetQuery ["ipa_u_scale"] (qU j) = true
  qC_not_first : !isFirstRatchetQuery ["ipa_u_scale"] qC = true
  qU_ratchetSeed : ∀ j : Fin k,
    ratchetSeedOf (qU j) = some (if _hj : j.val = 0 then seedW else seedU ⟨j.val - 1, by omega⟩)
  qC_ratchetSeed : ∀ (hk : 1 ≤ k),
    ratchetSeedOf qC = some (seedU ⟨k - 1, by omega⟩)
  qW_birth : (detEval (fun _ d => d) default ω
    (ipaProgDet (C := C) trOps side (some uIpa) ck k detProver) ∅ (fun _ => none) #[]).2.2.1 qW =
    some sp.wSlot
  qU_birth : ∀ j : Fin k, (detEval (fun _ d => d) default ω
    (ipaProgDet (C := C) trOps side (some uIpa) ck k detProver) ∅ (fun _ => none) #[]).2.2.1 (qU j) =
    some (sp.uSlots j)
  qC_birth : (detEval (fun _ d => d) default ω
    (ipaProgDet (C := C) trOps side (some uIpa) ck k detProver) ∅ (fun _ => none) #[]).2.2.1 qC =
    some sp.cSlot
  seedW_eq : ω.getD sp.wSlot default = seedW
  seedU_eq : ∀ j : Fin k, ω.getD (sp.uSlots j) default = seedU j
  seedC_eq : ω.getD sp.cSlot default = seedC
  accepts : ipaAcceptsAtChallenges C.ipaOps uIpa (C.ckH ck) comm (C.commitChecked ck)
    rPoint vEval prf.L prf.R sp.w (Array.ofFn sp.us) prf.rSchnorr sp.c prf.z1 prf.z2 = true
  w_firstAcc :
    let cFinal := (detEval (fun _ d => d) default ω
      (ipaProgDet (C := C) trOps side (some uIpa) ck k detProver) ∅ (fun _ => none) #[]).2.1
    let qs := (List.range transcriptSqueezeMaxAttempts).map fun i =>
      encodeExpandQueryBytes transcriptExpandDomainTag (ω.getD sp.wSlot default) i.toUInt64
    sp.w = (match firstAcceptedDigest hTrOps.modLimbs true (qs.map fun q => (cFinal q).getD default) with
      | some d => digestToField hTrOps.ofCanonical d
      | none => hTrOps.fallbackOne) ∧
    (firstAcceptedDigest hTrOps.modLimbs true (qs.map fun q => (cFinal q).getD default) = none →
      ∀ t < 1024, ∃ d,
        cFinal (encodeExpandQueryBytes transcriptExpandDomainTag (ω.getD sp.wSlot default) (UInt64.ofNat t)) = some d ∧
        digestAccepted hTrOps.modLimbs true d = false)
  u_firstAcc : ∀ j : Fin k,
    let cFinal := (detEval (fun _ d => d) default ω
      (ipaProgDet (C := C) trOps side (some uIpa) ck k detProver) ∅ (fun _ => none) #[]).2.1
    let qs := (List.range transcriptSqueezeMaxAttempts).map fun i =>
      encodeExpandQueryBytes transcriptExpandDomainTag (ω.getD (sp.uSlots j) default) i.toUInt64
    sp.us j = (match firstAcceptedDigest hTrOps.modLimbs true (qs.map fun q => (cFinal q).getD default) with
      | some d => digestToField hTrOps.ofCanonical d
      | none => hTrOps.fallbackOne) ∧
    (firstAcceptedDigest hTrOps.modLimbs true (qs.map fun q => (cFinal q).getD default) = none →
      ∀ t < 1024, ∃ d,
        cFinal (encodeExpandQueryBytes transcriptExpandDomainTag (ω.getD (sp.uSlots j) default) (UInt64.ofNat t)) = some d ∧
        digestAccepted hTrOps.modLimbs true d = false)
  c_firstAcc :
    let cFinal := (detEval (fun _ d => d) default ω
      (ipaProgDet (C := C) trOps side (some uIpa) ck k detProver) ∅ (fun _ => none) #[]).2.1
    let qs := (List.range transcriptSqueezeMaxAttempts).map fun i =>
      encodeExpandQueryBytes transcriptExpandDomainTag (ω.getD sp.cSlot default) i.toUInt64
    sp.c = (match firstAcceptedDigest hTrOps.modLimbs false (qs.map fun q => (cFinal q).getD default) with
      | some d => digestToField hTrOps.ofCanonical d
      | none => hTrOps.fallbackZero) ∧
    (firstAcceptedDigest hTrOps.modLimbs false (qs.map fun q => (cFinal q).getD default) = none →
      ∀ t < 1024, ∃ d,
        cFinal (encodeExpandQueryBytes transcriptExpandDomainTag (ω.getD sp.cSlot default) (UInt64.ofNat t)) = some d ∧
        digestAccepted hTrOps.modLimbs false d = false)

/-- Construct the full `IPAAcceptTrace` for any accepting run `runView (ipaProgDet ...) ω = some v`. -/
lemma ipaProgDet_accept_trace
    {F Comm Jac CK StdInst RelInst G : Type}
    [FieldModel F] [TranscriptField F] [AddCommGroup G]
    [C : LawfulCommitmentCurve F Comm Jac CK StdInst RelInst G]
    {trOps : ROTranscriptOps F Comm}
    (hTrOps : LawfulROTranscriptOps F Comm C.ipaOps.affineIsOnCurve trOps)
    (side : String) (uIpa : Comm) (ck : CK) {k : Nat} (hk1 : 1 ≤ k)
    (detProver : OracleComp Sha256ROSpec (ROTranscript × Comm × Array F × F × IPAProof Comm F))
    (ω : List Digest32) (v : Stage4View (Array F × F × IPAProof Unit F))
    (hRun : runView (ipaProgDet (C := C) trOps side (some uIpa) ck k detProver) ω = some v) :
    Nonempty (IPAAcceptTrace hTrOps side uIpa ck k detProver ω v) := by
  set progDet := ipaProgDet (C := C) trOps side (some uIpa) ck k detProver
  have hDetEq := ratchetTrackEval_detEval ["ipa_u_scale"] ω progDet {}
  set resAll := ratchetTrackEval ["ipa_u_scale"] ω progDet {}
  have hOutEq : resAll.1 = (detEval (fun _ d => d) default ω progDet ∅ (fun _ => none) #[]).1 :=
    congrArg Prod.fst hDetEq
  have hCacheEq : resAll.2.cache = (detEval (fun _ d => d) default ω progDet ∅ (fun _ => none) #[]).2.1 :=
    congrArg (fun x => x.2.1) hDetEq
  have hBirthsEq : resAll.2.births = (detEval (fun _ d => d) default ω progDet ∅ (fun _ => none) #[]).2.2.1 :=
    congrArg (fun x => x.2.2.1) hDetEq
  have hRealEq : resAll.2.realized = (detEval (fun _ d => d) default ω progDet ∅ (fun _ => none) #[]).2.2.2 :=
    congrArg (fun x => x.2.2.2) hDetEq
  -- Unpack `runView`
  dsimp only [runView, evalDetPure] at hRun
  cases hDetOut : (detEval (fun _ d => d) default ω progDet ∅ (fun _ => none) #[]).1 with
  | none => simp [hDetOut] at hRun
  | some triple =>
      rcases triple with ⟨full, proj, forkQs⟩
      simp only [hDetOut, Option.map_some, Option.some.injEq] at hRun
      have hResAll1 : resAll.1 = some (full, proj, forkQs) := hOutEq.trans hDetOut
      have hv_eq : v = (proj, forkQs.filterMap resAll.2.births, resAll.2.realized.toList) := by
        rw [← hRun, hBirthsEq, hRealEq]
      -- Split `detProver >>= ipaVerifDet`
      set rP := ratchetTrackEval ["ipa_u_scale"] ω detProver {}
      have hresSplit : resAll =
          ratchetTrackEval ["ipa_u_scale"] ω (ipaVerifDet (C := C) trOps side (some uIpa) ck k rP.1) rP.2 :=
        ratchetTrackEval_bind ["ipa_u_scale"] ω detProver _ {}
      have hcP : RatchetCacheTapeInv ω rP.2 :=
        (ratchetTrackEval_invariants ["ipa_u_scale"] ω detProver {} (ratchetCacheTapeInv_empty ω)
          (fun _ => ratchetForbOrderInv_empty _) (fun _ => ratchetReachInjInv_empty _)).1
      rcases hrP1 : rP.1 with ⟨tr0, comm, rPoint, vEval, prf⟩
      rw [hrP1] at hresSplit
      dsimp only [ipaVerifDet] at hresSplit
      by_cases hrne : (rPoint.size != k) = true
      · simp only [hrne, ↓reduceIte, ratchetTrackEval_pure] at hresSplit
        rw [hresSplit] at hResAll1; cases hResAll1
      · have hrSz : rPoint.size = k := by simpa [bne_iff_ne] using hrne
        simp only [hrne, Bool.false_eq_true, ↓reduceIte] at hresSplit
        rw [ratchetTrackEval_bind] at hresSplit
        set rV := ratchetTrackEval ["ipa_u_scale"] ω
          (withForkLog (romVerifyIPA C.ipaOps trOps side (some uIpa) (C.ckGens ck).size (C.ckH ck)
            (C.commitChecked ck) tr0 comm rPoint vEval prf)) rP.2
        have hresV : resAll.2 = rV.2 := by rw [hresSplit, ratchetTrackEval_pure]
        have hVerOk : rV.1.1.isOk = true ∧ full = (comm, rPoint, vEval) ∧
            proj = (rPoint, vEval, ipaEraseProof prf) ∧ forkQs = rV.1.2 := by
          rw [hresSplit, ratchetTrackEval_pure] at hResAll1
          dsimp only at hResAll1
          cases hok : rV.1.1.isOk with
          | false => simp [hok] at hResAll1
          | true =>
              simp only [hok, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hResAll1
              exact ⟨rfl, hResAll1.1.symm, hResAll1.2.1.symm, hResAll1.2.2.symm⟩
        rcases hVerOk with ⟨hVerOk, rfl, rfl, rfl⟩
        -- Unfold `romVerifyIPA` inside `rV`
        have hrV_unfold : rV = ratchetTrackEval ["ipa_u_scale"] ω
            (withForkLog (romVerifyIPA C.ipaOps trOps side (some uIpa) (C.ckGens ck).size (C.ckH ck)
              (C.commitChecked ck) tr0 comm rPoint vEval prf)) rP.2 := rfl
        unfold romVerifyIPA at hrV_unfold
        dsimp only at hrV_unfold
        split_ifs at hrV_unfold with hbad
        · simp only [withForkLog_pure, ratchetTrackEval_pure] at hrV_unfold
          rw [hrV_unfold] at hVerOk; cases hVerOk
        · simp only [Bool.or_eq_true, Bool.not_eq_true', Bool.not_eq_false, bne_iff_ne, ne_eq,
            decide_eq_true_eq, not_or, not_not, not_lt, Array.all_eq_true] at hbad
          have hLsz : prf.L.size = k := hbad.1.1.1.1.1.1.1.2.trans hrSz
          have hRsz : prf.R.size = k := hbad.1.1.1.1.1.1.2.trans hrSz
          have hU_on : C.ipaOps.affineIsOnCurve uIpa = true := hbad.1.1.1.1.1.2
          have hH_on : C.ipaOps.affineIsOnCurve (C.ckH ck) = true := hbad.1.1.1.1.2
          have hC_on : C.ipaOps.affineIsOnCurve comm = true := hbad.1.1.1.2
          have hrS_on : C.ipaOps.affineIsOnCurve prf.rSchnorr = true := hbad.1.1.2
          have hL_all : ∀ i (hi : i < prf.L.size), C.ipaOps.affineIsOnCurve prf.L[i] = true := hbad.1.2
          have hR_all : ∀ i (hi : i < prf.R.size), C.ipaOps.affineIsOnCurve prf.R[i] = true := hbad.2
          -- Step W
          let tr4 := trOps.absorbScalar (trOps.absorbScalarArray
            (trOps.absorbPoint (trOps.absorbPoint tr0 "ipa_U" uIpa) "ipa_C" comm) "ipa_r" rPoint)
            "ipa_v" vEval
          let qW := tr4.buf ++ encodeFramedHeaderBytes transcriptTagRatchet "ipa_u_scale"
          rw [hTrOps.squeezeNonZero_eq, withForkLog_bind, ratchetTrackEval_bind] at hrV_unfold
          set rW := ratchetTrackEval ["ipa_u_scale"] ω
            (withForkLog (ROTranscript.squeezeWith hTrOps.modLimbs hTrOps.ofCanonical
              hTrOps.fallbackOne true tr4 "ipa_u_scale")) rP.2
          obtain ⟨seedW, wSlot, _, _, hcW_ne, hbW, hcW, htdW, htr5, hparseW, hfaW⟩ :=
            ratchetTrackEval_withForkLog_squeezeWith ["ipa_u_scale"] hTrOps.modLimbs
              hTrOps.ofCanonical hTrOps.fallbackOne true tr4 "ipa_u_scale" ω rP.2 hcP
          have hcW_inv : RatchetCacheTapeInv ω rW.2 :=
            ratchetTrackEval_cacheTapeInv ["ipa_u_scale"] ω _ rP.2 hcP
          dsimp only at hrV_unfold
          by_cases hw0 : (rW.1.1.1 == 0) = true
          · simp only [hw0, ↓reduceIte, withForkLog_pure, ratchetTrackEval_bind, ratchetTrackEval_pure] at hrV_unfold
            simp [hrV_unfold, Except.isOk, Except.toBool] at hVerOk
          · have hw_ne : rW.1.1.1 ≠ 0 := by simpa [beq_iff_eq] using hw0
            have htr5' : rW.1.1.2 = ⟨transcriptRatchetDomainTag.toUTF8 ++ seedW.toByteArray⟩ := htr5
            simp only [hw0, Bool.false_eq_true, ↓reduceIte, htr5', withForkLog_bind,
              ratchetTrackEval_bind] at hrV_unfold
            -- Step U rounds
            set rU := ratchetTrackEval ["ipa_u_scale"] ω
              (withForkLog (romReplayIPARounds trOps side prf.L prf.R 0
                ⟨transcriptRatchetDomainTag.toUTF8 ++ seedW.toByteArray⟩
                (Array.emptyWithCapacity rPoint.size))) rW.2
            have hcU_inv : RatchetCacheTapeInv ω rU.2 :=
              ratchetTrackEval_cacheTapeInv ["ipa_u_scale"] ω _ rW.2 hcW_inv
            cases hrU_ok : rU.1.1 with
            | error _ =>
                simp only [hrU_ok, withForkLog_pure, ratchetTrackEval_pure] at hrV_unfold
                simp [hrV_unfold, Except.isOk, Except.toBool] at hVerOk
            | ok pU =>
                rcases pU with ⟨usArr, tr6⟩
                simp only [hrU_ok, hTrOps.squeeze_eq, withForkLog_bind, ratchetTrackEval_bind] at hrV_unfold
                obtain ⟨uSlots, us, seedU, qU, husSz, _, husVal, hqU_eq, htr6_eq,
                    hcU_ne, hbU, hparseU, hfaU⟩ :=
                  ratchetTrackEval_withForkLog_romReplayIPARounds ["ipa_u_scale"] hTrOps side
                    prf.L prf.R ω k 0 (by omega) (hLsz.trans hRsz.symm) seedW
                    (Array.emptyWithCapacity rPoint.size) rW.2 hcW_inv usArr tr6 hrU_ok
                have htr6_seed : tr6 = ⟨transcriptRatchetDomainTag.toUTF8 ++ (seedU ⟨k - 1, by omega⟩).toByteArray⟩ := by
                  rw [htr6_eq]; simp [show k ≠ 0 by omega]
                -- Step C
                let tr7 := trOps.absorbPoint tr6 "ipa_schnorr" prf.rSchnorr
                let qC := tr7.buf ++ encodeFramedHeaderBytes transcriptTagRatchet "ipa_schnorr"
                set rC := ratchetTrackEval ["ipa_u_scale"] ω
                  (withForkLog (ROTranscript.squeezeWith hTrOps.modLimbs hTrOps.ofCanonical
                    hTrOps.fallbackZero false tr7 "ipa_schnorr")) rU.2
                obtain ⟨seedC, cSlot, _, _, hcC_ne, hbC, hcC, htdC, _, hparseC, hfaC⟩ :=
                  ratchetTrackEval_withForkLog_squeezeWith ["ipa_u_scale"] hTrOps.modLimbs
                    hTrOps.ofCanonical hTrOps.fallbackZero false tr7 "ipa_schnorr" ω rU.2 hcU_inv
                have hcC_inv : RatchetCacheTapeInv ω rC.2 :=
                  ratchetTrackEval_cacheTapeInv ["ipa_u_scale"] ω _ rU.2 hcU_inv
                -- Final Schnorr check
                set uInvs := batchInvert usArr
                set s' := foldGenScalars prf.z1 usArr uInvs
                cases hcc : C.commitChecked ck s' with
                | error _ =>
                    simp only [hcc, withForkLog_pure, ratchetTrackEval_pure] at hrV_unfold
                    simp [hrV_unfold, Except.isOk, Except.toBool] at hVerOk
                | ok gAcc =>
                    simp only [hcc, ratchetTrackEval_pure] at hrV_unfold
                    set uScaled := C.ipaOps.jacToAffine (C.ipaOps.affineScalarMul uIpa rW.1.1.1)
                    set lhsBase := C.ipaOps.jacAdd (C.ipaOps.affineScalarMul comm rC.1.1.1)
                      (C.ipaOps.affineScalarMul uScaled (rC.1.1.1 * vEval))
                    set lhs := C.ipaOps.jacAdd
                      (IPACore.verifyLhsLoop C.ipaOps prf.L prf.R usArr uInvs rC.1.1.1 0 lhsBase)
                      (C.ipaOps.affineToJac prf.rSchnorr)
                    set rhs := C.ipaOps.jacAdd
                      (C.ipaOps.jacAdd gAcc (C.ipaOps.affineScalarMul uScaled
                        (prf.z1 * computeFinalB rPoint usArr uInvs)))
                      (C.ipaOps.affineScalarMul (C.ckH ck) prf.z2)
                    by_cases hjEq : C.ipaOps.jacEq lhs rhs = true
                    · simp only [hjEq, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
                        withForkLog_pure, ratchetTrackEval_pure,
                        List.append_nil] at hrV_unfold
                      -- Now `rV.2 = rC.2` and `rV.1.2 = rW.1.2 ++ (rU.1.2 ++ rC.1.2)`!
                      have hStEq : resAll.2 = rC.2 := by rw [hresV, hrV_unfold]
                      have hQsEq : rV.1.2 = rW.1.2 ++ (rU.1.2 ++ rC.1.2) := by rw [hrV_unfold]
                      -- Cache/birth preservation from rW -> rU -> rC
                      have hPresWU : ∀ q, rW.2.cache q ≠ none →
                          rU.2.cache q = rW.2.cache q ∧ rU.2.births q = rW.2.births q :=
                        fun q hq => ratchetTrackEval_cache_births_preserved _ _ _ _ q hq
                      have hPresUC : ∀ q, rU.2.cache q ≠ none →
                          rC.2.cache q = rU.2.cache q ∧ rC.2.births q = rU.2.births q :=
                        fun q hq => ratchetTrackEval_cache_births_preserved _ _ _ _ q hq
                      have hPresWC : ∀ q, rW.2.cache q ≠ none →
                          rC.2.cache q = rW.2.cache q ∧ rC.2.births q = rW.2.births q := fun q hq =>
                        let h1 := hPresWU q hq
                        let h2 := hPresUC q (h1.1.symm ▸ hq)
                        ⟨h2.1.trans h1.1, h2.2.trans h1.2⟩
                      -- Build `sp` and prove `ipaDecodeStage4 ... v = some sp`
                      let sp : DecodedStage4 F k := {
                        prefixSlots := []
                        hasAlpha := false
                        alphaSlot := 0
                        alpha := 0
                        wSlot := wSlot
                        w := rW.1.1.1
                        uSlots := uSlots
                        us := us
                        cSlot := cSlot
                        c := rC.1.1.1
                        rU := rPoint
                        z1 := prf.z1
                        z2 := prf.z2
                        wU := vEval
                        eU := 0
                      }
                      have hDecode : ipaDecodeStage4 k hTrOps.modLimbs hTrOps.ofCanonical
                          hTrOps.fallbackZero hTrOps.fallbackOne v = some sp := by
                        rw [hv_eq, hStEq, hQsEq]
                        dsimp only [ipaDecodeStage4]
                        have hne_f : (rPoint.size != k) = false := by simp [hrSz]
                        simp only [hne_f, Bool.false_eq_true, ↓reduceIte, List.filterMap_append]
                        have hPW := hparseW rC.2 (rU.1.2.filterMap rC.2.births ++ rC.1.2.filterMap rC.2.births)
                          hcC_inv (fun q hq => (hPresWC q (hcW_ne q hq)).2)
                        have hPU := hparseU rC.2 (rC.1.2.filterMap rC.2.births)
                          hcC_inv (fun q hq => (hPresUC q (hcU_ne q hq)).2)
                        have hPC := hparseC rC.2 [] hcC_inv (fun _ _ => rfl)
                        rw [hPW]
                        dsimp only [bind, Option.bind]
                        rw [hPU]
                        dsimp only [bind, Option.bind]
                        rw [List.append_nil] at hPC
                        rw [hPC]
                        dsimp only [bind, Option.bind]
                        have hLen : ((List.finRange k).map fun r => (uSlots r, us r)).length = k := by simp
                        rw [dite_eq_left hLen]
                        congr 1
                        dsimp only [sp]
                        simp only [DecodedStage4.mk.injEq, true_and, and_true]
                        exact ⟨rfl, funext fun j => by simp, funext fun j => by simp, rfl, rfl, rfl⟩
                      -- Verify `usArr = Array.ofFn us`
                      have husArr_eq : usArr = Array.ofFn us := by
                        have hEmp : (Array.emptyWithCapacity rPoint.size : Array F).size = 0 := by simp
                        refine Array.ext (by simp [husSz]) fun i hi1 hi2 => ?_
                        have hik : i < k := by simpa using hi2
                        have h1 := (husVal ⟨i, hik⟩).1
                        simp only [hEmp, Nat.zero_add] at h1
                        simpa [Array.getElem_ofFn] using h1
                      -- Verify `ipaAcceptsAtChallenges = true`
                      have hAcc : ipaAcceptsAtChallenges C.ipaOps uIpa (C.ckH ck) comm
                          (C.commitChecked ck) rPoint vEval prf.L prf.R sp.w (Array.ofFn sp.us)
                          prf.rSchnorr sp.c prf.z1 prf.z2 = true := by
                        have hzero_f : (Array.ofFn us).any (· == 0) = false := by
                          rw [Array.any_eq_false]
                          intro i hi
                          have hik : i < k := by simpa using hi
                          simpa [Array.getElem_ofFn] using (husVal ⟨i, hik⟩).2
                        have hAllL : prf.L.all C.ipaOps.affineIsOnCurve = true :=
                          Array.all_eq_true.mpr hL_all
                        have hAllR : prf.R.all C.ipaOps.affineIsOnCurve = true :=
                          Array.all_eq_true.mpr hR_all
                        have hguard : (rPoint.size == 0 || decide (rPoint.size > 62) ||
                            prf.L.size != rPoint.size || prf.R.size != rPoint.size ||
                            (Array.ofFn us).size != rPoint.size || rW.1.1.1 == 0 ||
                            (Array.ofFn us).any (· == 0) || !C.ipaOps.affineIsOnCurve uIpa ||
                            !C.ipaOps.affineIsOnCurve (C.ckH ck) || !C.ipaOps.affineIsOnCurve comm ||
                            !C.ipaOps.affineIsOnCurve prf.rSchnorr ||
                            !prf.L.all C.ipaOps.affineIsOnCurve ||
                            !prf.R.all C.ipaOps.affineIsOnCurve) = false := by
                          have hk0 : (rPoint.size == 0) = false := by simp [hrSz]; omega
                          have hk62' : decide (rPoint.size > 62) = false := by
                            simp only [decide_eq_false_iff_not, not_lt]
                            exact hbad.1.1.1.1.1.1.1.1.1.2
                          have hszL : (prf.L.size != rPoint.size) = false := by simp [hLsz, hrSz]
                          have hszR : (prf.R.size != rPoint.size) = false := by simp [hRsz, hrSz]
                          have hszU : ((Array.ofFn us).size != rPoint.size) = false := by simp [hrSz]
                          have hw0_f : (rW.1.1.1 == 0) = false := Bool.eq_false_iff.mpr hw0
                          simp only [hk0, hk62', hszL, hszR, hszU, hw0_f, hzero_f,
                            hU_on, hH_on, hC_on, hrS_on, hAllL, hAllR,
                            Bool.or_false, Bool.not_true]
                        dsimp only [ipaAcceptsAtChallenges, sp]
                        rw [hguard]
                        simp only [Bool.false_eq_true, ↓reduceIte, ← husArr_eq]
                        change (match C.commitChecked ck s' with | .error _ => false | .ok _ => _) = true
                        rw [hcc]
                        exact hjEq
                      -- Framing & non-expand / first-ratchet properties
                      have hqW_sz : 68 < qW.size := by
                        dsimp only [qW, tr4]
                        rw [ByteArray.size_append, hTrOps.absorbScalar_eq, hTrOps.absorbScalarArray_eq,
                          hTrOps.absorbPoint_eq, ByteArray.size_append, ByteArray.size_append,
                          ByteArray.size_append, hTrOps.pointEnc_size]
                        omega
                      have hqW_ne : !isExpandQuery qW = true := by
                        rw [isExpandQuery_false_of_size_lt hqW_sz]; rfl
                      have hqW_first : isFirstRatchetQuery ["ipa_u_scale"] qW = true :=
                        isFirstRatchetQuery_of_mem (by simp) (isExpandQuery_false_of_size_lt hqW_sz)
                      have hqU_ne : ∀ j : Fin k, !isExpandQuery (qU j) = true := fun j => by
                        have hsz : 68 < (qU j).size := by
                          rw [hqU_eq j, ByteArray.size_append, hTrOps.absorbPoint_eq,
                            ByteArray.size_append, hTrOps.pointEnc_size]; omega
                        rw [isExpandQuery_false_of_size_lt hsz]; rfl
                      have hqC_sz : 68 < qC.size := by
                        dsimp only [qC, tr7]
                        rw [ByteArray.size_append, hTrOps.absorbPoint_eq, ByteArray.size_append,
                          hTrOps.pointEnc_size]; omega
                      have hqC_ne : !isExpandQuery qC = true := by
                        rw [isExpandQuery_false_of_size_lt hqC_sz]; rfl
                      have hqU_nf : ∀ j : Fin k, !isFirstRatchetQuery ["ipa_u_scale"] (qU j) = true := fun j => by
                        rw [hqU_eq j, isFirstRatchetQuery_false_of_lastByte_ne (by decide) (fun s hs => by
                          simp only [List.mem_singleton] at hs; subst hs
                          exact ⟨by decide, by decide⟩)]
                        rfl
                      have hqC_nf : !isFirstRatchetQuery ["ipa_u_scale"] qC = true := by
                        dsimp only [qC]
                        rw [isFirstRatchetQuery_false_of_lastByte_ne (by decide) (fun s hs => by
                          simp only [List.mem_singleton] at hs; subst hs
                          exact ⟨by decide, by decide⟩)]
                        rfl
                      have hqU_rs : ∀ j : Fin k, ratchetSeedOf (qU j) =
                          some (if hj : j.val = 0 then seedW else seedU ⟨j.val - 1, by omega⟩) := fun j => by
                        rw [hqU_eq j, hTrOps.absorbPoint_eq, hTrOps.absorbPoint_eq]
                        rw [ByteArray.append_assoc (a := transcriptRatchetDomainTag.toUTF8 ++ _)]
                        exact ratchetSeedOf_append_ratchet _ _ "ipa_round"
                      have hqC_rs : ratchetSeedOf qC = some (seedU ⟨k - 1, by omega⟩) := by
                        dsimp only [qC, tr7]; rw [htr6_seed, hTrOps.absorbPoint_eq]
                        exact ratchetSeedOf_append_ratchet _ _ "ipa_schnorr"
                      -- Births in final detEval state
                      have hcW' : rW.2.cache qW = some seedW := hcW
                      have hcU' : ∀ j : Fin k, rU.2.cache (qU j) = some (seedU j) := fun j => (hbU j).2.1
                      have hqW_b : (detEval (fun _ d => d) default ω progDet ∅ (fun _ => none) #[]).2.2.1 qW =
                          some sp.wSlot := by
                        rw [← hBirthsEq, hStEq]; exact (hPresWC qW (by simp [hcW'])).2.trans hbW
                      have hqU_b : ∀ j : Fin k, (detEval (fun _ d => d) default ω progDet ∅ (fun _ => none) #[]).2.2.1 (qU j) =
                          some (sp.uSlots j) := fun j => by
                        rw [← hBirthsEq, hStEq]
                        exact (hPresUC (qU j) (by simp [hcU' j])).2.trans (hbU j).1
                      have hqC_b : (detEval (fun _ d => d) default ω progDet ∅ (fun _ => none) #[]).2.2.1 qC =
                          some sp.cSlot := by
                        rw [← hBirthsEq, hStEq]; exact hbC
                      -- Slot bounds `< v.2.2.length`
                      have hvLen : v.2.2.length = rC.2.realized.size := by rw [hv_eq, hStEq]; simp
                      have hwLt : sp.wSlot < v.2.2.length := by
                        rw [hvLen]; exact (hcC_inv.births_ok qW sp.wSlot ((hPresWC qW (by simp [hcW'])).2.trans hbW)).1
                      have huLt : ∀ j : Fin k, sp.uSlots j < v.2.2.length := fun j => by
                        rw [hvLen]; exact (hcC_inv.births_ok (qU j) (sp.uSlots j) ((hPresUC (qU j) (by simp [hcU' j])).2.trans (hbU j).1)).1
                      have hcLt : sp.cSlot < v.2.2.length := by
                        rw [hvLen]; exact (hcC_inv.births_ok qC sp.cSlot hbC).1
                      -- First-accepted characterizations
                      have hcfW : ∀ q d, rW.2.cache q = some d →
                          (detEval (fun _ d => d) default ω
                            (ipaProgDet (C := C) trOps side (some uIpa) ck k detProver)
                            ∅ (fun _ => none) #[]).2.1 q = some d := fun q d hqd => by
                        change (detEval (fun _ d => d) default ω progDet ∅ (fun _ => none) #[]).2.1 q = some d
                        rw [← hCacheEq, hStEq]; exact (hPresWC q (by simp [hqd])).1.trans hqd
                      have hcfU : ∀ q d, rU.2.cache q = some d →
                          (detEval (fun _ d => d) default ω
                            (ipaProgDet (C := C) trOps side (some uIpa) ck k detProver)
                            ∅ (fun _ => none) #[]).2.1 q = some d := fun q d hqd => by
                        change (detEval (fun _ d => d) default ω progDet ∅ (fun _ => none) #[]).2.1 q = some d
                        rw [← hCacheEq, hStEq]; exact (hPresUC q (by simp [hqd])).1.trans hqd
                      have hcfC : ∀ q d, rC.2.cache q = some d →
                          (detEval (fun _ d => d) default ω
                            (ipaProgDet (C := C) trOps side (some uIpa) ck k detProver)
                            ∅ (fun _ => none) #[]).2.1 q = some d := fun q d hqd => by
                        change (detEval (fun _ d => d) default ω progDet ∅ (fun _ => none) #[]).2.1 q = some d
                        rw [← hCacheEq, hStEq]; exact hqd
                      have hw_fa := hfaW (detEval (fun _ d => d) default ω
                          (ipaProgDet (C := C) trOps side (some uIpa) ck k detProver)
                          ∅ (fun _ => none) #[]).2.1 hcfW
                      have hu_fa := hfaU (detEval (fun _ d => d) default ω
                          (ipaProgDet (C := C) trOps side (some uIpa) ck k detProver)
                          ∅ (fun _ => none) #[]).2.1 hcfU
                      have hc_fa := hfaC (detEval (fun _ d => d) default ω
                          (ipaProgDet (C := C) trOps side (some uIpa) ck k detProver)
                          ∅ (fun _ => none) #[]).2.1 hcfC
                      refine ⟨{
                        tr0 := tr0
                        comm := comm
                        rPoint := rPoint
                        vEval := vEval
                        prf := prf
                        sp := sp
                        qW := qW
                        qU := qU
                        qC := qC
                        seedW := seedW
                        seedU := seedU
                        seedC := seedC
                        prover_eq := by
                          have hDP := ratchetTrackEval_detEval ["ipa_u_scale"] ω detProver {}
                          have h1 : rP.1 = (detEval (fun _ d => d) default ω detProver ∅ (fun _ => none) #[]).1 :=
                            congrArg Prod.fst hDP
                          exact h1.symm.trans hrP1
                        full_eq := by
                          dsimp only [evalDetPure]
                          rw [hDetOut, Option.map_some, hv_eq, hBirthsEq]
                        proj_eq := by rw [hv_eq]
                        decode_eq := hDecode
                        rPoint_size := hrSz
                        L_size := hLsz
                        R_size := hRsz
                        sp_fields := ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
                        uIpa_on := hU_on
                        ckH_on := hH_on
                        comm_on := hC_on
                        rS_on := hrS_on
                        L_on := fun j => hL_all j.val (hLsz.symm ▸ j.isLt)
                        R_on := fun j => hR_all j.val (hRsz.symm ▸ j.isLt)
                        w_ne := hw_ne
                        us_ne := fun j => (husVal j).2
                        wSlot_lt := hwLt
                        uSlots_lt := huLt
                        cSlot_lt := hcLt
                        qW_eq := rfl
                        qU_eq := fun j => by simpa using hqU_eq j
                        qC_eq := fun _ => by dsimp only [qC, tr7]; rw [htr6_seed]
                        qW_not_exp := hqW_ne
                        qU_not_exp := hqU_ne
                        qC_not_exp := hqC_ne
                        qW_first := hqW_first
                        qU_not_first := hqU_nf
                        qC_not_first := hqC_nf
                        qU_ratchetSeed := hqU_rs
                        qC_ratchetSeed := fun _ => hqC_rs
                        qW_birth := hqW_b
                        qU_birth := hqU_b
                        qC_birth := hqC_b
                        seedW_eq := htdW
                        seedU_eq := fun j => (hbU j).2.2
                        seedC_eq := htdC
                        accepts := hAcc
                        w_firstAcc := by
                          dsimp only [sp]
                          dsimp only at hw_fa
                          rw [htdW]
                          convert hw_fa using 1
                        u_firstAcc := fun j => by
                          dsimp only [sp]
                          have huj := hu_fa j
                          dsimp only at huj
                          rw [(hbU j).2.2]
                          convert huj using 1
                        c_firstAcc := by
                          dsimp only [sp]
                          dsimp only at hc_fa
                          rw [htdC]
                          convert hc_fa using 1
                      }⟩
                    · have hjEq_f : C.ipaOps.jacEq lhs rhs = false := Bool.eq_false_iff.mpr hjEq
                      simp only [hjEq_f, Bool.not_false, ↓reduceIte, withForkLog_pure,
                        ratchetTrackEval_pure] at hrV_unfold
                      simp only [hrV_unfold, Except.isOk, Except.toBool, Bool.false_eq_true] at hVerOk

/-- On any accepting run with `forbHit = false`, `sp.slotsThroughC` is strictly increasing! -/
lemma ipa_slotsThroughC_strictlyInc_of_not_forbHit
    {F Comm Jac CK StdInst RelInst G : Type}
    [FieldModel F] [TranscriptField F] [AddCommGroup G]
    [C : LawfulCommitmentCurve F Comm Jac CK StdInst RelInst G]
    {trOps : ROTranscriptOps F Comm}
    {hTrOps : LawfulROTranscriptOps F Comm C.ipaOps.affineIsOnCurve trOps}
    {side : String} {uIpa : Comm} {ck : CK} {k : Nat} (hk1 : 1 ≤ k)
    {detProver : OracleComp Sha256ROSpec (ROTranscript × Comm × Array F × F × IPAProof Comm F)}
    {ω : List Digest32} {v : Stage4View (Array F × F × IPAProof Unit F)}
    (tr : IPAAcceptTrace hTrOps side uIpa ck k detProver ω v)
    (hfh : (ratchetTrackEval ["ipa_u_scale"] ω
      (ipaProgDet (C := C) trOps side (some uIpa) ck k detProver) {}).2.forbHit = false) :
    listStrictlyInc tr.sp.slotsThroughC = true := by
  set progDet := ipaProgDet (C := C) trOps side (some uIpa) ck k detProver
  set st := (ratchetTrackEval ["ipa_u_scale"] ω progDet {}).2
  have hDetEq := ratchetTrackEval_detEval ["ipa_u_scale"] ω progDet {}
  have hBirthsEq : st.births = (detEval (fun _ d => d) default ω progDet ∅ (fun _ => none) #[]).2.2.1 :=
    congrArg (fun x => x.2.2.1) hDetEq
  obtain ⟨hc, hfo_fn, _⟩ := ratchetTrackEval_invariants ["ipa_u_scale"] ω progDet {}
    (ratchetCacheTapeInv_empty ω) (fun _ => ratchetForbOrderInv_empty _)
    (fun _ => ratchetReachInjInv_empty _)
  have hfo := hfo_fn hfh
  have hbW : st.births tr.qW = some tr.sp.wSlot := hBirthsEq ▸ tr.qW_birth
  have hbU : ∀ j : Fin k, st.births (tr.qU j) = some (tr.sp.uSlots j) := fun j =>
    hBirthsEq ▸ tr.qU_birth j
  have hbC : st.births tr.qC = some tr.sp.cSlot := hBirthsEq ▸ tr.qC_birth
  have hcW : st.cache tr.qW = some tr.seedW := by
    rw [← tr.seedW_eq]; exact (hc.births_ok _ _ hbW).2.1
  have hcU : ∀ j : Fin k, st.cache (tr.qU j) = some (tr.seedU j) := fun j => by
    rw [← tr.seedU_eq j]; exact (hc.births_ok _ _ (hbU j)).2.1
  have hcC : st.cache tr.qC = some tr.seedC := by
    rw [← tr.seedC_eq]; exact (hc.births_ok _ _ hbC).2.1
  have hReachW : tr.seedW ∈ st.reachable :=
    hfo.reach_mem tr.qW tr.seedW hcW tr.qW_not_exp (Or.inl tr.qW_first)
  have hReachU : ∀ (i : Nat) (hi : i < k), tr.seedU ⟨i, hi⟩ ∈ st.reachable := by
    intro i
    induction i with
    | zero =>
        intro hi
        refine hfo.reach_mem (tr.qU ⟨0, hi⟩) (tr.seedU ⟨0, hi⟩) (hcU ⟨0, hi⟩) (tr.qU_not_exp ⟨0, hi⟩)
          (Or.inr ⟨tr.seedW, ?_, hReachW⟩)
        simpa using tr.qU_ratchetSeed ⟨0, hi⟩
    | succ i ih =>
        intro hi
        refine hfo.reach_mem (tr.qU ⟨i + 1, hi⟩) (tr.seedU ⟨i + 1, hi⟩) (hcU ⟨i + 1, hi⟩)
          (tr.qU_not_exp ⟨i + 1, hi⟩) (Or.inr ⟨tr.seedU ⟨i, by omega⟩, ?_, ih (by omega)⟩)
        simpa using tr.qU_ratchetSeed ⟨i + 1, hi⟩
  have hW_lt_U0 : tr.sp.wSlot < tr.sp.uSlots ⟨0, by omega⟩ := by
    obtain ⟨b1, b2, h1, h2, hlt⟩ := hfo.order_lt tr.qW tr.seedW hcW tr.qW_not_exp (Or.inl tr.qW_first)
      (tr.qU ⟨0, by omega⟩) (by change st.cache _ ≠ none; simp [hcU ⟨0, by omega⟩])
      (Or.inr ⟨tr.qU_not_exp _, tr.qU_not_first _, by simpa using tr.qU_ratchetSeed ⟨0, by omega⟩⟩)
    have hb1 : b1 = tr.sp.wSlot := Option.some.inj (h1.symm.trans hbW)
    have hb2 : b2 = tr.sp.uSlots ⟨0, by omega⟩ := Option.some.inj (h2.symm.trans (hbU ⟨0, by omega⟩))
    exact hb1 ▸ hb2 ▸ hlt
  have hU_lt_U : ∀ (i : Nat) (hi : i + 1 < k),
      tr.sp.uSlots ⟨i, by omega⟩ < tr.sp.uSlots ⟨i + 1, hi⟩ := by
    intro i hi
    have hreach_i : isFirstRatchetQuery ["ipa_u_scale"] (tr.qU ⟨i, by omega⟩) = true ∨
        ∃ s, ratchetSeedOf (tr.qU ⟨i, by omega⟩) = some s ∧ s ∈ st.reachable := by
      right
      refine ⟨if h0 : i = 0 then tr.seedW else tr.seedU ⟨i - 1, by omega⟩,
        tr.qU_ratchetSeed ⟨i, by omega⟩, ?_⟩
      split_ifs with h0
      · exact hReachW
      · exact hReachU (i - 1) (by omega)
    obtain ⟨b1, b2, h1, h2, hlt⟩ := hfo.order_lt (tr.qU ⟨i, by omega⟩) (tr.seedU ⟨i, by omega⟩)
      (hcU ⟨i, by omega⟩) (tr.qU_not_exp _) hreach_i
      (tr.qU ⟨i + 1, hi⟩) (by change st.cache _ ≠ none; simp [hcU ⟨i + 1, hi⟩])
      (Or.inr ⟨tr.qU_not_exp _, tr.qU_not_first _, by simpa using tr.qU_ratchetSeed ⟨i + 1, hi⟩⟩)
    have hb1 : b1 = tr.sp.uSlots ⟨i, by omega⟩ := Option.some.inj (h1.symm.trans (hbU ⟨i, by omega⟩))
    have hb2 : b2 = tr.sp.uSlots ⟨i + 1, hi⟩ := Option.some.inj (h2.symm.trans (hbU ⟨i + 1, hi⟩))
    exact hb1 ▸ hb2 ▸ hlt
  have hUk_lt_C : tr.sp.uSlots ⟨k - 1, by omega⟩ < tr.sp.cSlot := by
    have hreach_last : isFirstRatchetQuery ["ipa_u_scale"] (tr.qU ⟨k - 1, by omega⟩) = true ∨
        ∃ s, ratchetSeedOf (tr.qU ⟨k - 1, by omega⟩) = some s ∧ s ∈ st.reachable := by
      right
      refine ⟨if h0 : k - 1 = 0 then tr.seedW else tr.seedU ⟨k - 1 - 1, by omega⟩,
        tr.qU_ratchetSeed ⟨k - 1, by omega⟩, ?_⟩
      split_ifs with h0
      · exact hReachW
      · exact hReachU (k - 1 - 1) (by omega)
    obtain ⟨b1, b2, h1, h2, hlt⟩ := hfo.order_lt (tr.qU ⟨k - 1, by omega⟩) (tr.seedU ⟨k - 1, by omega⟩)
      (hcU ⟨k - 1, by omega⟩) (tr.qU_not_exp _) hreach_last
      tr.qC (by change st.cache _ ≠ none; simp [hcC])
      (Or.inr ⟨tr.qC_not_exp, tr.qC_not_first, tr.qC_ratchetSeed hk1⟩)
    have hb1 : b1 = tr.sp.uSlots ⟨k - 1, by omega⟩ := Option.some.inj (h1.symm.trans (hbU ⟨k - 1, by omega⟩))
    have hb2 : b2 = tr.sp.cSlot := Option.some.inj (h2.symm.trans hbC)
    exact hb1 ▸ hb2 ▸ hlt
  have hSlotsEq : tr.sp.slotsThroughC = tr.sp.wSlot :: (List.finRange k).map tr.sp.uSlots ++ [tr.sp.cSlot] := by
    simp [DecodedStage4.slotsThroughC, DecodedStage4.slotsThroughW, DecodedStage4.slotsThroughAlpha,
      tr.sp_fields.1, tr.sp_fields.2.1]
  rw [hSlotsEq]
  refine listStrictlyInc_of_lt _ fun i hi => ?_
  have hlen : (tr.sp.wSlot :: (List.finRange k).map tr.sp.uSlots ++ [tr.sp.cSlot]).length = k + 2 := by
    simp
  have hget : ∀ (t : Nat) (ht : t < (tr.sp.wSlot :: (List.finRange k).map tr.sp.uSlots ++ [tr.sp.cSlot]).length),
      (tr.sp.wSlot :: (List.finRange k).map tr.sp.uSlots ++ [tr.sp.cSlot])[t]'ht =
        if h0 : t = 0 then tr.sp.wSlot
        else if hk' : t ≤ k then tr.sp.uSlots ⟨t - 1, by omega⟩
        else tr.sp.cSlot := by
    intro t ht
    cases t with
    | zero => simp
    | succ t' =>
        simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceDIte, List.cons_append,
          List.getElem_cons_succ]
        by_cases htk : t' + 1 ≤ k
        · rw [dite_eq_left htk, List.getElem_append_left (by simp; omega)]
          simp
        · rw [dite_eq_right htk, List.getElem_append_right (by simp; omega)]
          have ht' : t' = k := by omega
          simp [ht']
  rw [hget i (by omega), hget (i + 1) hi]
  cases i with
  | zero =>
      simp only [↓reduceDIte, Nat.add_eq_zero_iff, one_ne_zero, and_false,
        show (1 : Nat) ≤ k by omega, Nat.sub_self]
      exact hW_lt_U0
  | succ i' =>
      simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceDIte, Nat.add_sub_cancel]
      by_cases hlt : i' + 1 < k
      · have h1 : i' + 1 ≤ k := by omega
        have h2 : i' + 1 + 1 ≤ k := by omega
        rw [dite_eq_left h1, dite_eq_left h2]
        exact hU_lt_U i' hlt
      · have h1 : i' + 1 ≤ k := by omega
        have h2 : ¬ (i' + 1 + 1 ≤ k) := by omega
        rw [dite_eq_left h1, dite_eq_right h2]
        have heq : i' = k - 1 := by omega
        subst heq
        exact hUk_lt_C

/-- Any query `q` born at `s < ω.length` during `detEval` is the exact query at which
`runPrefix (ω.take s)` pauses. -/
lemma ipa_runPrefix_query_eq_of_birth {α : Type}
    (oa : OracleComp Sha256ROSpec α) (ω : List Digest32)
    (q : ByteArray) (s : Nat) (hs : s < ω.length)
    (hb : (detEval (fun _ d => d) default ω oa ∅ (fun _ => none) #[]).2.2.1 q = some s) :
    ∃ (k : Digest32 → OracleComp Sha256ROSpec α) (c' : Sha256ROSpec.QueryCache)
      (b' : ByteArray → Option Nat) (r' : Array Digest32),
      runPrefix (ω.take s) oa ∅ (fun _ => none) #[] = Sum.inr ⟨q, k, c', b', r'⟩ := by
  have hTakeLen : (ω.take s).length = s := List.length_take_of_le (Nat.le_of_lt hs)
  have hSplit : ω = ω.take s ++ ω.drop s := (List.take_append_drop s ω).symm
  have hRP := detEval_eq_runPrefix (ω.take s) (ω.drop s) oa ∅ (fun _ => none) #[] (Nat.zero_le _)
  rw [← hSplit] at hRP
  cases hrun : runPrefix (ω.take s) oa ∅ (fun _ => none) #[] with
  | inl res =>
      exfalso
      rw [hrun] at hRP
      -- `runPrefix` returning `inl` means `res.2.2.2.size ≤ s`, contradicting `births q = some s`
      have hle : ∀ (ob : OracleComp Sha256ROSpec α) (c : Sha256ROSpec.QueryCache)
          (b : ByteArray → Option Nat) (r : Array Digest32) (res0),
          r.size ≤ (ω.take s).length →
          runPrefix (ω.take s) ob c b r = Sum.inl res0 →
          res0.2.2.2.size ≤ (ω.take s).length := by
        intro ob
        induction ob using OracleComp.inductionOn with
        | pure x => intro _ _ r _ hle h; simp [runPrefix] at h; subst h; exact hle
        | query_bind q0 k0 ih =>
            intro c b r res0 hle h
            change (match c q0 with
              | some v => runPrefix (ω.take s) (k0 v) c b r
              | none => if r.size < (ω.take s).length then
                  runPrefix (ω.take s) (k0 ((ω.take s).getD r.size default))
                    (c.cacheQuery q0 _) (Function.update b q0 (some r.size)) (r.push _)
                else Sum.inr _) = Sum.inl res0 at h
            cases hc0 : c q0 with
            | some v => rw [hc0] at h; exact ih v c b r res0 hle h
            | none =>
                rw [hc0] at h
                by_cases hlt : r.size < (ω.take s).length
                · simp only [hlt, ↓reduceIte] at h
                  exact ih _ _ _ _ res0 (by rw [Array.size_push]; omega) h
                · simp only [hlt, ↓reduceIte] at h; cases h
      have hres_le : res.2.2.2.size ≤ s := hTakeLen ▸ hle oa ∅ (fun _ => none) #[] res (Nat.zero_le _) hrun
      have hDet := ratchetTrackEval_detEval [] ω oa {}
      have hcInv := (ratchetTrackEval_invariants [] ω oa {} (ratchetCacheTapeInv_empty ω)
        (fun _ => ratchetForbOrderInv_empty []) (fun _ => ratchetReachInjInv_empty [])).1
      have hbq : (ratchetTrackEval [] ω oa {}).2.births q = some s := by
        rw [show (ratchetTrackEval [] ω oa {}).2.births =
          (detEval (fun _ d => d) default ω oa ∅ (fun _ => none) #[]).2.2.1 from
          congrArg (fun x => x.2.2.1) hDet]
        exact hb
      have hlt := (hcInv.births_ok q s hbq).1
      have hszEq : (ratchetTrackEval [] ω oa {}).2.realized.size = res.2.2.2.size := by
        rw [← hRP]; exact congrArg (fun x => x.2.2.2.size) hDet
      omega
  | inr stP =>
      rcases stP with ⟨q', k', c', b', r'⟩
      rw [hrun] at hRP
      rcases hRP with ⟨hcq', hr'sz, hdetEq⟩
      have hbq' : (detEval (fun _ d => d) default ω oa ∅ (fun _ => none) #[]).2.2.1 q' = some s := by
        rw [hdetEq, detEval_query_bind, hcq']
        dsimp only
        have hcb : ∀ q0 b0, Function.update b' q' (some r'.size) q0 = some b0 →
            (c'.cacheQuery q' (ω.getD r'.size default)) q0 ≠ none := by
          -- Derive `c' q0 ≠ none` from `DetCacheBirthInv` via `runPrefix`
          intro q0 b0 hb0
          by_cases hqq : q0 = q'
          · subst hqq; simp [OracleSpec.QueryCache.cacheQuery]
          · simp only [Function.update_of_ne hqq] at hb0
            have hinv : ∀ (ob : OracleComp Sha256ROSpec α) (c : Sha256ROSpec.QueryCache)
                (b : ByteArray → Option Nat) (r : Array Digest32),
                (∀ q1 b1, b q1 = some b1 → c q1 ≠ none) →
                match runPrefix (ω.take s) ob c b r with
                | Sum.inl _ => True
                | Sum.inr ⟨_, _, c1, b1, _⟩ => ∀ q1 b1', b1 q1 = some b1' → c1 q1 ≠ none := by
              intro ob
              induction ob using OracleComp.inductionOn with
              | pure _ => intro _ _ _ _; trivial
              | query_bind q1 k1 ih1 =>
                  intro c b r hcb0
                  change match (match c q1 with
                    | some v => runPrefix (ω.take s) (k1 v) c b r
                    | none => if r.size < (ω.take s).length then
                        runPrefix (ω.take s) (k1 ((ω.take s).getD r.size default))
                          (c.cacheQuery q1 _) (Function.update b q1 (some r.size)) (r.push _)
                      else Sum.inr ⟨q1, k1, c, b, r⟩) with
                    | Sum.inl _ => True
                    | Sum.inr ⟨_, _, c1, b1, _⟩ => ∀ q2 b2, b1 q2 = some b2 → c1 q2 ≠ none
                  cases hc1 : c q1 with
                  | some v => exact ih1 v c b r hcb0
                  | none =>
                      dsimp only
                      split_ifs
                      · refine ih1 _ _ _ _ fun q2 b2 hb2 => ?_
                        by_cases h2 : q2 = q1
                        · subst h2; simp [OracleSpec.QueryCache.cacheQuery]
                        · simp only [Function.update_of_ne h2] at hb2
                          simp [OracleSpec.QueryCache.cacheQuery, h2, hcb0 q2 b2 hb2]
                      · exact hcb0
            have hinv' := hinv oa ∅ (fun _ => none) #[] (fun _ _ h => by cases h)
            rw [hrun] at hinv'
            simp [OracleSpec.QueryCache.cacheQuery, hqq, hinv' q0 b0 hb0]
        have hpres := (detEval_birth_pres_and_stay (fun _ d => d) default ω
          (k' (ω.getD r'.size default)) (c'.cacheQuery q' (ω.getD r'.size default))
          (Function.update b' q' (some r'.size)) (r'.push (ω.getD r'.size default)) hcb).1
          q' r'.size (by simp)
        rw [← hTakeLen, ← hr'sz]
        exact hpres
      have hqEq : q' = q := detEval_birth_unique_agree (fun _ d => d) default ω ω s
        (fun _ _ => rfl) oa ∅ (fun _ => none) #[] (Nat.zero_le _) (fun _ _ h => by cases h)
        q' q hbq' hb
      subst hqEq
      exact ⟨k', c', b', r', rfl⟩

/-- Statement framing injectivity at `wSlot` (ZERO `forbHit` needed!): if two accepting IPA runs
agree on `< b` and both have `wSlot = b`, then their `(comm, rPoint, vEval)` statements are
identical. -/
lemma ipa_wSlot_agree_statement
    {F Comm Jac CK StdInst RelInst G : Type}
    [FieldModel F] [TranscriptField F] [AddCommGroup G]
    [C : LawfulCommitmentCurve F Comm Jac CK StdInst RelInst G]
    {trOps : ROTranscriptOps F Comm}
    {hTrOps : LawfulROTranscriptOps F Comm C.ipaOps.affineIsOnCurve trOps}
    {side : String} {uIpa : Comm} {ck : CK} {k : Nat}
    {detProver : OracleComp Sha256ROSpec (ROTranscript × Comm × Array F × F × IPAProof Comm F)}
    {ω0 ω1 : List Digest32} {v0 v1 : Stage4View (Array F × F × IPAProof Unit F)}
    (tr0 : IPAAcceptTrace hTrOps side uIpa ck k detProver ω0 v0)
    (tr1 : IPAAcceptTrace hTrOps side uIpa ck k detProver ω1 v1)
    {b : Nat} (hagree : ∀ t < b, ω0.getD t default = ω1.getD t default)
    (hb0 : tr0.sp.wSlot = b) (hb1 : tr1.sp.wSlot = b) :
    tr0.comm = tr1.comm ∧ tr0.rPoint = tr1.rPoint ∧ tr0.vEval = tr1.vEval := by
  have hqW : tr0.qW = tr1.qW := detEval_birth_unique_agree (fun _ d => d) default ω0 ω1 b hagree
    (ipaProgDet (C := C) trOps side (some uIpa) ck k detProver) ∅ (fun _ => none) #[]
    (Nat.zero_le _) (fun _ _ h => by cases h) tr0.qW tr1.qW
    (hb0 ▸ tr0.qW_birth) (hb1 ▸ tr1.qW_birth)
  rw [tr0.qW_eq, tr1.qW_eq] at hqW
  have htr4 := (byteArray_append_right_inj_of_size_eq rfl hqW).1
  obtain ⟨htr3, hvEq⟩ := lawfulROTranscriptOps_absorbScalar_inj hTrOps "ipa_v" htr4
  obtain ⟨htr2, hrEq⟩ := lawfulROTranscriptOps_absorbScalarArray_inj hTrOps "ipa_r"
    (tr0.rPoint_size.trans tr1.rPoint_size.symm) (congrArg ROTranscript.buf htr3)
  obtain ⟨_, hcEq⟩ := lawfulROTranscriptOps_absorbPoint_inj hTrOps "ipa_C"
    tr0.comm_on tr1.comm_on (congrArg ROTranscript.buf htr2)
  exact ⟨hcEq, hrEq, hvEq⟩

/-- Framing injectivity from equal round query `qU j` -> equal `(L[j], R[j])`. -/
lemma ipa_qU_eq_imp_LR_eq
    {F Comm Jac CK StdInst RelInst G : Type}
    [FieldModel F] [TranscriptField F] [AddCommGroup G]
    [C : LawfulCommitmentCurve F Comm Jac CK StdInst RelInst G]
    {trOps : ROTranscriptOps F Comm}
    {hTrOps : LawfulROTranscriptOps F Comm C.ipaOps.affineIsOnCurve trOps}
    {side : String} {uIpa : Comm} {ck : CK} {k : Nat}
    {detProver : OracleComp Sha256ROSpec (ROTranscript × Comm × Array F × F × IPAProof Comm F)}
    {ω0 ω1 : List Digest32} {v0 v1 : Stage4View (Array F × F × IPAProof Unit F)}
    (tr0 : IPAAcceptTrace hTrOps side uIpa ck k detProver ω0 v0)
    (tr1 : IPAAcceptTrace hTrOps side uIpa ck k detProver ω1 v1)
    (j : Fin k) (hqU : tr0.qU j = tr1.qU j) :
    tr0.prf.L[j.val]'(tr0.L_size.symm ▸ j.isLt) = tr1.prf.L[j.val]'(tr1.L_size.symm ▸ j.isLt) ∧
    tr0.prf.R[j.val]'(tr0.R_size.symm ▸ j.isLt) = tr1.prf.R[j.val]'(tr1.R_size.symm ▸ j.isLt) := by
  rw [tr0.qU_eq j, tr1.qU_eq j] at hqU
  have htr2 := (byteArray_append_right_inj_of_size_eq rfl hqU).1
  obtain ⟨htr1, hREq⟩ := lawfulROTranscriptOps_absorbPoint_inj hTrOps "ipa_R"
    (tr0.R_on j) (tr1.R_on j) htr2
  obtain ⟨_, hLEq⟩ := lawfulROTranscriptOps_absorbPoint_inj hTrOps "ipa_L"
    (tr0.L_on j) (tr1.L_on j) (congrArg ROTranscript.buf htr1)
  exact ⟨hLEq, hREq⟩

/-- Framing injectivity from equal Schnorr query `qC` -> equal `rSchnorr`. -/
lemma ipa_qC_eq_imp_rS_eq
    {F Comm Jac CK StdInst RelInst G : Type}
    [FieldModel F] [TranscriptField F] [AddCommGroup G]
    [C : LawfulCommitmentCurve F Comm Jac CK StdInst RelInst G]
    {trOps : ROTranscriptOps F Comm}
    {hTrOps : LawfulROTranscriptOps F Comm C.ipaOps.affineIsOnCurve trOps}
    {side : String} {uIpa : Comm} {ck : CK} {k : Nat} (hk1 : 1 ≤ k)
    {detProver : OracleComp Sha256ROSpec (ROTranscript × Comm × Array F × F × IPAProof Comm F)}
    {ω0 ω1 : List Digest32} {v0 v1 : Stage4View (Array F × F × IPAProof Unit F)}
    (tr0 : IPAAcceptTrace hTrOps side uIpa ck k detProver ω0 v0)
    (tr1 : IPAAcceptTrace hTrOps side uIpa ck k detProver ω1 v1)
    (hqC : tr0.qC = tr1.qC) :
    tr0.prf.rSchnorr = tr1.prf.rSchnorr := by
  rw [tr0.qC_eq hk1, tr1.qC_eq hk1] at hqC
  have htr7 := (byteArray_append_right_inj_of_size_eq rfl hqC).1
  exact (lawfulROTranscriptOps_absorbPoint_inj hTrOps "ipa_schnorr" tr0.rS_on tr1.rS_on htr7).2

/-! ## Section 4: `SlotUniqueAfterProver` and `KeyMultiplicityBound` -/

namespace IPAAux

/-- Helper: if `qTarget` is not in `c0` and is born at `j1` during `oa >>= k`, and every query
logged by `oa` either is an expand query (`!isExpandQuery qTarget`) or has final birth `< j1`,
then `oa` stops with `realized.size ≤ j1` and `c_after qTarget = none`, so any `tape2` agreeing
with `tape1` on `< j1` runs `oa` identically! -/
lemma detEval_prefix_agree_before_target {α β : Type}
    (tape1 tape2 : List Digest32) (j1 : Nat)
    (hagree : ∀ t < j1, tape1.getD t default = tape2.getD t default)
    (oa : OracleComp Sha256ROSpec α) (k : α → OracleComp Sha256ROSpec β)
    (c0 : Sha256ROSpec.QueryCache) (b0 : ByteArray → Option Nat) (r0 : Array Digest32)
    (hinv0 : ∀ q b, b0 q = some b → b < r0.size ∧ c0 q ≠ none)
    (qTarget : ByteArray)
    (hFinalBirth : (detEval (fun _ d => d) default tape1 (oa >>= k) c0 b0 r0).2.2.1 qTarget = some j1)
    (hNotBefore : (detEval (fun _ d => d) default tape1 oa c0 b0 r0).2.1 qTarget = none) :
    let res1 := detEval (fun _ d => d) default tape1 oa c0 b0 r0
    res1.2.2.2.size ≤ j1 ∧
    detEval (fun _ d => d) default tape2 oa c0 b0 r0 = res1 := by
  set res1 := detEval (fun _ d => d) default tape1 oa c0 b0 r0
  have hInvAll : ∀ (ob : OracleComp Sha256ROSpec α) (c : Sha256ROSpec.QueryCache)
      (b : ByteArray → Option Nat) (r : Array Digest32),
      (∀ q n, b q = some n → n < r.size ∧ c q ≠ none) →
      let r' := detEval (fun _ d => d) default tape1 ob c b r
      ∀ q n, r'.2.2.1 q = some n → n < r'.2.2.2.size ∧ r'.2.1 q ≠ none := by
    intro ob
    induction ob using OracleComp.inductionOn with
    | pure _ => intro _ _ _ h; exact h
    | query_bind q0 k0 ih =>
        intro c b r h
        rw [detEval_query_bind]
        cases hc0 : c q0 with
        | some v => exact ih v c b r h
        | none =>
            refine ih _ _ _ _ fun q n hn => ?_
            by_cases hqq : q = q0
            · subst hqq; simp only [Function.update_self, Option.some.injEq] at hn
              subst hn; rw [Array.size_push]; exact ⟨by omega, by simp [OracleSpec.QueryCache.cacheQuery]⟩
            · simp only [Function.update_of_ne hqq] at hn
              obtain ⟨h1, h2⟩ := h q n hn
              rw [Array.size_push]
              exact ⟨by omega, by simp [OracleSpec.QueryCache.cacheQuery, hqq, h2]⟩
  have hInv1 := hInvAll oa c0 b0 r0 hinv0
  have hsz_le : res1.2.2.2.size ≤ j1 := by
    by_contra hgt
    have hlt : j1 < res1.2.2.2.size := Nat.lt_of_not_ge hgt
    have hbNone : res1.2.2.1 qTarget ≠ some j1 := by
      intro hb; exact (hInv1 qTarget j1 hb).2 hNotBefore
    have hstay := (detEval_birth_pres_and_stay (fun _ d => d) default tape1 (k res1.1)
      res1.2.1 res1.2.2.1 res1.2.2.2 (fun q n hn => (hInv1 q n hn).2)).2 qTarget j1 hlt hbNone
    rw [detEval_bind] at hFinalBirth
    exact hstay hFinalBirth
  refine ⟨hsz_le, detEval_eq_of_agree_lt_realized (fun _ d => d) default tape1 tape2 oa c0 b0 r0
    fun i hi => hagree i (lt_of_lt_of_le hi hsz_le)⟩

lemma detEval_cache_none_after_squeezeWith
    {F : Type} (modLimbs : Limbs4) (ofCanonical : Limbs4 → F) (fallback : F)
    (nonZero : Bool) (tr : ROTranscript) (lbl : String) (tape : List Digest32)
    (c0 : Sha256ROSpec.QueryCache) (b0 : ByteArray → Option Nat) (r0 : Array Digest32)
    (qTarget : ByteArray) (hNot0 : c0 qTarget = none)
    (hNeExp : !isExpandQuery qTarget = true)
    (hNeQr : qTarget ≠ tr.buf ++ encodeFramedHeaderBytes transcriptTagRatchet lbl) :
    (detEval (fun _ d => d) default tape
      (ROTranscript.squeezeWith modLimbs ofCanonical fallback nonZero tr lbl) c0 b0 r0).2.1 qTarget = none := by
  have hSample : ∀ (seed : Digest32) (ctr : UInt64) (m : Nat)
      (c : Sha256ROSpec.QueryCache) (b : ByteArray → Option Nat) (r : Array Digest32),
      c qTarget = none →
      (detEval (fun _ d => d) default tape
        (romSampleFromBase modLimbs ofCanonical fallback nonZero
          transcriptExpandDomainTag seed ctr m) c b r).2.1 qTarget = none := by
    intro seed ctr m
    induction m generalizing ctr with
    | zero => intro c _ _ hc; exact hc
    | succ m' ih =>
        intro c b r hc
        dsimp only [romSampleFromBase]
        rw [detEval_query_bind]
        cases hq : c (encodeExpandQueryBytes transcriptExpandDomainTag seed ctr) with
        | some d =>
            dsimp only
            split_ifs
            · exact hc
            · exact ih (ctr + 1) c b r hc
        | none =>
            have hne : qTarget ≠ encodeExpandQueryBytes transcriptExpandDomainTag seed ctr := by
              intro heq; subst heq
              simp [isExpandQuery_encodeExpandQueryBytes] at hNeExp
            have hc1 : (c.cacheQuery (encodeExpandQueryBytes transcriptExpandDomainTag seed ctr)
                (tape.getD r.size default)) qTarget = none := by
              simp [OracleSpec.QueryCache.cacheQuery, hne, hc]
            dsimp only
            split_ifs
            · exact hc1
            · exact ih (ctr + 1) _ _ _ hc1
  dsimp only [ROTranscript.squeezeWith, ROTranscript.ratchet]
  rw [bind_assoc, detEval_query_bind]
  cases hq : c0 (tr.buf ++ encodeFramedHeaderBytes transcriptTagRatchet lbl) with
  | some seed =>
      simp only [pure_bind, detEval_bind, detEval_pure]
      exact hSample seed 0 transcriptSqueezeMaxAttempts c0 b0 r0 hNot0
  | none =>
      have hc1 : (c0.cacheQuery (tr.buf ++ encodeFramedHeaderBytes transcriptTagRatchet lbl)
          (tape.getD r0.size default)) qTarget = none := by
        simp [OracleSpec.QueryCache.cacheQuery, hNeQr, hNot0]
      simp only [pure_bind, detEval_bind, detEval_pure]
      exact hSample _ 0 transcriptSqueezeMaxAttempts _ _ _ hc1

lemma detEval_withForkLog_eq (tape : List Digest32) {α : Type} (oa : OracleComp Sha256ROSpec α) :
    ∀ (c : Sha256ROSpec.QueryCache) (b : ByteArray → Option Nat) (r : Array Digest32),
      let res := detEval (fun _ d => d) default tape (withForkLog oa) c b r
      (res.1.1, res.2.1, res.2.2.1, res.2.2.2) = detEval (fun _ d => d) default tape oa c b r := by
  induction oa using OracleComp.inductionOn with
  | pure x => intro _ _ _; simp [withForkLog_pure, detEval_pure]
  | query_bind q k ih =>
      intro c b r
      rw [withForkLog_query_bind, detEval_query_bind, detEval_query_bind]
      cases hq : c q with
      | some v =>
          dsimp only
          rw [detEval_bind]
          have h1 := ih v c b r
          dsimp only at h1 ⊢
          rw [detEval_pure]; exact h1
      | none =>
          dsimp only
          rw [detEval_bind]
          have h1 := ih (tape.getD r.size default)
            (c.cacheQuery q (tape.getD r.size default))
            (Function.update b q (some r.size)) (r.push (tape.getD r.size default))
          dsimp only at h1 ⊢
          rw [detEval_pure]; exact h1

lemma detEval_cache_preserved (tape : List Digest32) {α : Type} (oa : OracleComp Sha256ROSpec α) :
    ∀ (c : Sha256ROSpec.QueryCache) (b : ByteArray → Option Nat) (r : Array Digest32) (q : ByteArray),
      c q ≠ none → (detEval (fun _ d => d) default tape oa c b r).2.1 q = c q := by
  induction oa using OracleComp.inductionOn with
  | pure _ => intro _ _ _ _ _; rfl
  | query_bind q0 k ih =>
      intro c b r q hne
      rw [detEval_query_bind]
      cases hq0 : c q0 with
      | some v => exact ih v c b r q hne
      | none =>
          have hqne : q ≠ q0 := fun heq => by subst heq; exact hne hq0
          have hc1 : (c.cacheQuery q0 (tape.getD r.size default)) q = c q := by
            simp [OracleSpec.QueryCache.cacheQuery, hqne]
          exact (ih _ _ _ _ q (hc1.symm ▸ hne)).trans hc1

lemma detEval_inv_preserved (tape : List Digest32) {α : Type} (oa : OracleComp Sha256ROSpec α) :
    ∀ (c : Sha256ROSpec.QueryCache) (b : ByteArray → Option Nat) (r : Array Digest32),
      (∀ q n, b q = some n → n < r.size ∧ c q ≠ none) →
      let res := detEval (fun _ d => d) default tape oa c b r
      ∀ q n, res.2.2.1 q = some n → n < res.2.2.2.size ∧ res.2.1 q ≠ none := by
  induction oa using OracleComp.inductionOn with
  | pure _ => intro _ _ _ h; exact h
  | query_bind q0 k ih =>
      intro c b r h
      rw [detEval_query_bind]
      cases hc0 : c q0 with
      | some v => exact ih v c b r h
      | none =>
          refine ih _ _ _ _ fun q n hn => ?_
          by_cases hqq : q = q0
          · subst hqq; simp only [Function.update_self, Option.some.injEq] at hn
            subst hn; rw [Array.size_push]; exact ⟨by omega, by simp [OracleSpec.QueryCache.cacheQuery]⟩
          · simp only [Function.update_of_ne hqq] at hn
            obtain ⟨h1, h2⟩ := h q n hn
            rw [Array.size_push]
            exact ⟨by omega, by simp [OracleSpec.QueryCache.cacheQuery, hqq, h2]⟩

lemma detEval_squeezeWith_seed {F : Type}
    (modLimbs : Limbs4) (ofCanonical : Limbs4 → F) (fallback : F)
    (nonZero : Bool) (tr : ROTranscript) (lbl : String) (tape : List Digest32)
    (c0 : Sha256ROSpec.QueryCache) (b0 : ByteArray → Option Nat) (r0 : Array Digest32) :
    let q_r := tr.buf ++ encodeFramedHeaderBytes transcriptTagRatchet lbl
    let res := detEval (fun _ d => d) default tape
      (ROTranscript.squeezeWith modLimbs ofCanonical fallback nonZero tr lbl) c0 b0 r0
    ∃ seed : Digest32,
      res.2.1 q_r = some seed ∧
      res.1.2 = ⟨transcriptRatchetDomainTag.toUTF8 ++ seed.toByteArray⟩ := by
  intro q_r res
  dsimp only [res, ROTranscript.squeezeWith, ROTranscript.ratchet]
  rw [bind_assoc, detEval_query_bind]
  cases hq : c0 q_r with
  | some seed =>
      simp only [pure_bind, detEval_bind, detEval_pure]
      refine ⟨seed, ?_, rfl⟩
      exact (detEval_cache_preserved tape _ c0 b0 r0 q_r (by simp [hq])).trans hq
  | none =>
      set seed := tape.getD r0.size default
      simp only [pure_bind, detEval_bind, detEval_pure]
      refine ⟨seed, ?_, rfl⟩
      have hc1 : (c0.cacheQuery q_r seed) q_r = some seed := by
        simp [OracleSpec.QueryCache.cacheQuery]
      exact (detEval_cache_preserved tape _ _ _ _ q_r (by dsimp only [q_r] at hc1 ⊢; rw [hc1]; simp)).trans hc1

lemma ipa_trace_caches
    {F Comm Jac CK StdInst RelInst G : Type}
    [FieldModel F] [TranscriptField F] [AddCommGroup G]
    [C : LawfulCommitmentCurve F Comm Jac CK StdInst RelInst G]
    {trOps : ROTranscriptOps F Comm}
    {hTrOps : LawfulROTranscriptOps F Comm C.ipaOps.affineIsOnCurve trOps}
    {side : String} {uIpa : Comm} {ck : CK} {k : Nat}
    {detProver : OracleComp Sha256ROSpec (ROTranscript × Comm × Array F × F × IPAProof Comm F)}
    {ω : List Digest32} {v : Stage4View (Array F × F × IPAProof Unit F)}
    (tr : IPAAcceptTrace hTrOps side uIpa ck k detProver ω v) :
    let cFinal := (detEval (fun _ d => d) default ω
      (ipaProgDet (C := C) trOps side (some uIpa) ck k detProver) ∅ (fun _ => none) #[]).2.1
    cFinal tr.qW = some tr.seedW ∧
    (∀ j : Fin k, cFinal (tr.qU j) = some (tr.seedU j)) ∧
    cFinal tr.qC = some tr.seedC := by
  set progDet := ipaProgDet (C := C) trOps side (some uIpa) ck k detProver
  have hDet := ratchetTrackEval_detEval [] ω progDet {}
  have hcInv := ratchetTrackEval_cacheTapeInv [] ω progDet {} (ratchetCacheTapeInv_empty ω)
  have hCacheEq : (ratchetTrackEval [] ω progDet {}).2.cache =
      (detEval (fun _ d => d) default ω progDet ∅ (fun _ => none) #[]).2.1 := congrArg (fun x => x.2.1) hDet
  have hBirthsEq : (ratchetTrackEval [] ω progDet {}).2.births =
      (detEval (fun _ d => d) default ω progDet ∅ (fun _ => none) #[]).2.2.1 := congrArg (fun x => x.2.2.1) hDet
  refine ⟨?_, fun j => ?_, ?_⟩
  · rw [← hCacheEq, ← tr.seedW_eq]; exact (hcInv.births_ok _ _ (hBirthsEq.symm ▸ tr.qW_birth)).2.1
  · rw [← hCacheEq, ← tr.seedU_eq j]; exact (hcInv.births_ok _ _ (hBirthsEq.symm ▸ tr.qU_birth j)).2.1
  · rw [← hCacheEq, ← tr.seedC_eq]; exact (hcInv.births_ok _ _ (hBirthsEq.symm ▸ tr.qC_birth)).2.1

def ipaPostRounds
    {F Comm Jac CK StdInst RelInst G : Type}
    [FieldModel F] [TranscriptField F] [AddCommGroup G]
    [C : LawfulCommitmentCurve F Comm Jac CK StdInst RelInst G]
    (trOps : ROTranscriptOps F Comm) (side : String) (uIpa : Comm) (ck : CK)
    (comm : Comm) (rPoint : Array F) (vEval : F) (prf : IPAProof Comm F) (wVal : F)
    (roundsRes : Except String (Array F × ROTranscript)) :
    OracleComp Sha256ROSpec (Except String ROTranscript) := do
  let .ok (us, tr6) := roundsRes | return .error s!"{side}.IPA.verify: round replay failed"
  let tr7 := trOps.absorbPoint tr6 "ipa_schnorr" prf.rSchnorr
  let (c, tr8) ← trOps.squeeze tr7 "ipa_schnorr"
  let uInvs := batchInvert us
  let b0 := computeFinalB rPoint us uInvs
  let s' := foldGenScalars prf.z1 us uInvs
  let .ok gAcc := C.commitChecked ck s' | return .error s!"{side}.IPA.verify: commitChecked failed"
  let uScaled := C.ipaOps.jacToAffine (C.ipaOps.affineScalarMul uIpa wVal)
  let lhsBase := C.ipaOps.jacAdd (C.ipaOps.affineScalarMul comm c)
    (C.ipaOps.affineScalarMul uScaled (c * vEval))
  let lhs := C.ipaOps.jacAdd (IPACore.verifyLhsLoop C.ipaOps prf.L prf.R us uInvs c 0 lhsBase)
    (C.ipaOps.affineToJac prf.rSchnorr)
  let rhs := C.ipaOps.jacAdd (C.ipaOps.jacAdd gAcc (C.ipaOps.affineScalarMul uScaled (prf.z1 * b0)))
    (C.ipaOps.affineScalarMul (C.ckH ck) prf.z2)
  if !C.ipaOps.jacEq lhs rhs then return .error s!"{side}.IPA.verify: Schnorr check failed"
  return .ok tr8

end IPAAux

/-- Prefix-decided property for `seed` under `cache`: every expand query of `seed` up to and
including the first accepted one (or all `transcriptSqueezeMaxAttempts` if none accepted) is
present in `cache`. Equivalent to `stage4SeedDecided modLimbs nonZero cache seed = true`. -/
def ipaSeedDecidedProp (modLimbs : Limbs4) (nonZero : Bool)
    (cache : Sha256ROSpec.QueryCache) (seed : Digest32) : Prop :=
  ∀ t < transcriptSqueezeMaxAttempts,
    (∀ i < t, ∃ d,
      cache (encodeExpandQueryBytes transcriptExpandDomainTag seed i.toUInt64) = some d ∧
      digestAccepted modLimbs nonZero d = false) →
    (cache (encodeExpandQueryBytes transcriptExpandDomainTag seed t.toUInt64)).isSome = true

namespace IPAAux

lemma ipaSeedDecidedProp_mono (modLimbs : Limbs4) (nonZero : Bool)
    (c1 c2 : Sha256ROSpec.QueryCache) (seed : Digest32)
    (hDec : ipaSeedDecidedProp modLimbs nonZero c1 seed)
    (hExt : ∀ q, c1 q ≠ none → c2 q = c1 q) :
    ipaSeedDecidedProp modLimbs nonZero c2 seed := by
  intro t ht hPrev2
  have hPrev1 : ∀ i, i < t → ∃ d,
      c1 (encodeExpandQueryBytes transcriptExpandDomainTag seed i.toUInt64) = some d ∧
      digestAccepted modLimbs nonZero d = false := by
    intro i
    induction i using Nat.strongRecOn with
    | ind i ih =>
        intro hit
        have hsome1 := hDec i (lt_trans hit ht) fun j hj => ih j hj (lt_trans hj hit)
        have hne1 : c1 (encodeExpandQueryBytes transcriptExpandDomainTag seed i.toUInt64) ≠ none :=
          Option.isSome_iff_ne_none.mp hsome1
        obtain ⟨d, hd2, hacc⟩ := hPrev2 i hit
        exact ⟨d, (hExt _ hne1).symm.trans hd2, hacc⟩
  have hsome1 := hDec t ht hPrev1
  have hne1 : c1 (encodeExpandQueryBytes transcriptExpandDomainTag seed t.toUInt64) ≠ none :=
    Option.isSome_iff_ne_none.mp hsome1
  rw [hExt _ hne1]
  exact hsome1

lemma detEval_romSampleFromBase_decided {F : Type}
    (modLimbs : Limbs4) (ofCanonical : Limbs4 → F) (fallback : F) (nonZero : Bool)
    (seed : Digest32) (tape : List Digest32) :
    ∀ (m k : Nat), k + m = transcriptSqueezeMaxAttempts →
      ∀ (c0 : Sha256ROSpec.QueryCache) (b0 : ByteArray → Option Nat) (r0 : Array Digest32),
        let c1 := (detEval (fun _ d => d) default tape
          (romSampleFromBase modLimbs ofCanonical fallback nonZero
            transcriptExpandDomainTag seed k.toUInt64 m) c0 b0 r0).2.1
        ∀ t, k ≤ t → t < transcriptSqueezeMaxAttempts →
          (∀ i, k ≤ i → i < t → ∃ d,
            c1 (encodeExpandQueryBytes transcriptExpandDomainTag seed i.toUInt64) = some d ∧
            digestAccepted modLimbs nonZero d = false) →
          (c1 (encodeExpandQueryBytes transcriptExpandDomainTag seed t.toUInt64)).isSome = true
  | 0, k, hm, _, _, _, t, hkt, ht, _ => by omega
  | m + 1, k, hm, c0, b0, r0, t, hkt, ht, hPrev => by
      have hadd1 : k.toUInt64 + 1 = (k + 1).toUInt64 := by
        apply UInt64.toNat_inj.mp
        have h264 : UInt64.size = 18446744073709551616 := rfl
        have h1024 : transcriptSqueezeMaxAttempts = 1024 := rfl
        simp only [UInt64.toNat_add, UInt64.toNat_one, Nat.toUInt64, UInt64.toNat_ofNat']
        rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
      dsimp only [romSampleFromBase] at hPrev ⊢
      rw [detEval_query_bind] at hPrev ⊢
      let qk := encodeExpandQueryBytes transcriptExpandDomainTag seed k.toUInt64
      cases hq : c0 qk with
      | some d =>
          have hq' : c0 (encodeExpandQueryBytes transcriptExpandDomainTag seed k.toUInt64) = some d := hq
          rw [hq'] at hPrev
          dsimp only at hPrev ⊢
          have hpres : ∀ {α : Type} (oa : OracleComp Sha256ROSpec α),
              (detEval (fun _ d => d) default tape oa c0 b0 r0).2.1 qk = some d :=
            fun oa => (detEval_cache_preserved tape oa c0 b0 r0 qk (by simp [hq])).trans hq
          by_cases htk : t = k
          · subst htk
            change ((detEval (fun _ d => d) default tape _ c0 b0 r0).2.1 qk).isSome = true
            rw [hpres]; rfl
          · have hklt : k < t := by omega
            obtain ⟨d', hd', hacc'⟩ := hPrev k le_rfl hklt
            have hdeq : d' = d := Option.some.inj (hd'.symm.trans (hpres _))
            subst hdeq
            have hcond : (Limbs4.lt (bytesTo255BitLimbs4 d'.toByteArray) modLimbs &&
                (!nonZero || !limbs4IsZero (bytesTo255BitLimbs4 d'.toByteArray))) = false := by
              simpa [digestAccepted] using hacc'
            simp only [hcond, Bool.false_eq_true, ↓reduceIte, hadd1] at hPrev ⊢
            exact detEval_romSampleFromBase_decided modLimbs ofCanonical fallback nonZero seed tape
              m (k + 1) (by omega) c0 b0 r0 t (by omega) ht (fun i hi1 hi2 => hPrev i (by omega) hi2)
      | none =>
          have hq' : c0 (encodeExpandQueryBytes transcriptExpandDomainTag seed k.toUInt64) = none := hq
          rw [hq'] at hPrev
          dsimp only at hPrev ⊢
          let d := tape.getD r0.size default
          let c0' := c0.cacheQuery qk d
          have hq'' : c0' qk = some d := by simp [c0', OracleSpec.QueryCache.cacheQuery]
          have hpres : ∀ {α : Type} (oa : OracleComp Sha256ROSpec α) b' r',
              (detEval (fun _ d => d) default tape oa c0' b' r').2.1 qk = some d :=
            fun oa b' r' => (detEval_cache_preserved tape oa c0' b' r' qk (by simp [hq''])).trans hq''
          by_cases htk : t = k
          · subst htk
            change ((detEval (fun _ d => d) default tape _ c0' _ _).2.1 qk).isSome = true
            rw [hpres]; rfl
          · have hklt : k < t := by omega
            obtain ⟨d', hd', hacc'⟩ := hPrev k le_rfl hklt
            have hdeq : d' = d := Option.some.inj (hd'.symm.trans (hpres _ _ _))
            have hcond : (Limbs4.lt (bytesTo255BitLimbs4 d.toByteArray) modLimbs &&
                (!nonZero || !limbs4IsZero (bytesTo255BitLimbs4 d.toByteArray))) = false := by
              rw [← hdeq]; simpa [digestAccepted] using hacc'
            simp only [d, hcond, Bool.false_eq_true, ↓reduceIte, hadd1] at hPrev ⊢
            exact detEval_romSampleFromBase_decided modLimbs ofCanonical fallback nonZero seed tape
              m (k + 1) (by omega) c0' (Function.update b0 qk (some r0.size)) (r0.push d)
              t (by omega) ht (fun i hi1 hi2 => hPrev i (by omega) hi2)

lemma detEval_squeezeWith_decided {F : Type}
    (modLimbs : Limbs4) (ofCanonical : Limbs4 → F) (fallback : F)
    (nonZero : Bool) (tr : ROTranscript) (lbl : String) (tape : List Digest32)
    (c0 : Sha256ROSpec.QueryCache) (b0 : ByteArray → Option Nat) (r0 : Array Digest32) :
    let q_r := tr.buf ++ encodeFramedHeaderBytes transcriptTagRatchet lbl
    let res := detEval (fun _ d => d) default tape
      (ROTranscript.squeezeWith modLimbs ofCanonical fallback nonZero tr lbl) c0 b0 r0
    ∀ seed, res.2.1 q_r = some seed →
      ipaSeedDecidedProp modLimbs nonZero res.2.1 seed := by
  intro q_r res seed hSeed
  dsimp only [res, ROTranscript.squeezeWith, ROTranscript.ratchet] at hSeed ⊢
  rw [bind_assoc, detEval_query_bind] at hSeed ⊢
  cases hq : c0 q_r with
  | some s0 =>
      have hq' : c0 (tr.buf ++ encodeFramedHeaderBytes transcriptTagRatchet lbl) = some s0 := hq
      rw [hq'] at hSeed
      dsimp only at hSeed ⊢
      simp only [pure_bind, detEval_bind, detEval_pure] at hSeed ⊢
      have hpres := (detEval_cache_preserved tape
        (romSampleFromBase modLimbs ofCanonical fallback nonZero transcriptExpandDomainTag s0 0
          transcriptSqueezeMaxAttempts) c0 b0 r0 q_r (by simp [hq])).trans hq
      have hseq : s0 = seed := Option.some.inj (hpres.symm.trans hSeed)
      subst hseq
      intro t ht hPrev
      exact detEval_romSampleFromBase_decided modLimbs ofCanonical fallback nonZero s0 tape
        transcriptSqueezeMaxAttempts 0 (Nat.zero_add _) c0 b0 r0 t (Nat.zero_le _) ht
        (fun i _ hi => hPrev i hi)
  | none =>
      have hq' : c0 (tr.buf ++ encodeFramedHeaderBytes transcriptTagRatchet lbl) = none := hq
      rw [hq'] at hSeed
      dsimp only at hSeed ⊢
      simp only [pure_bind, detEval_bind, detEval_pure] at hSeed ⊢
      let s0 := tape.getD r0.size default
      have hq'' : (c0.cacheQuery q_r s0) q_r = some s0 := by simp [OracleSpec.QueryCache.cacheQuery]
      have hpres := (detEval_cache_preserved tape
        (romSampleFromBase modLimbs ofCanonical fallback nonZero transcriptExpandDomainTag s0 0
          transcriptSqueezeMaxAttempts) (c0.cacheQuery q_r s0)
        (Function.update b0 q_r (some r0.size)) (r0.push s0) q_r (by simp)).trans hq''
      have hseq : s0 = seed := Option.some.inj (hpres.symm.trans hSeed)
      subst hseq
      intro t ht hPrev
      exact detEval_romSampleFromBase_decided modLimbs ofCanonical fallback nonZero s0 tape
        transcriptSqueezeMaxAttempts 0 (Nat.zero_add _) (c0.cacheQuery q_r s0)
        (Function.update b0 q_r (some r0.size)) (r0.push s0) t (Nat.zero_le _) ht
        (fun i _ hi => hPrev i hi)

lemma detEval_dom_preserved (tape : List Digest32) {α : Type} (oa : OracleComp Sha256ROSpec α) :
    ∀ (c : Sha256ROSpec.QueryCache) (b : ByteArray → Option Nat) (r : Array Digest32),
      (∀ q, c q ≠ none → ∃ n, b q = some n) →
      let res := detEval (fun _ d => d) default tape oa c b r
      ∀ q, res.2.1 q ≠ none → ∃ n, res.2.2.1 q = some n := by
  induction oa using OracleComp.inductionOn with
  | pure _ => intro _ _ _ h; exact h
  | query_bind q0 k ih =>
      intro c b r h
      rw [detEval_query_bind]
      cases hc0 : c q0 with
      | some v => exact ih v c b r h
      | none =>
          refine ih _ _ _ _ fun q hne => ?_
          by_cases hqq : q = q0
          · subst hqq; exact ⟨r.size, by simp⟩
          · have hne' : c q ≠ none := by simpa [OracleSpec.QueryCache.cacheQuery, hqq] using hne
            obtain ⟨n, hn⟩ := h q hne'
            exact ⟨n, by simp [Function.update, hqq, hn]⟩

lemma detEval_birth_ge_of_cache_none (tape : List Digest32) {α : Type} (oa : OracleComp Sha256ROSpec α) :
    ∀ (c : Sha256ROSpec.QueryCache) (b : ByteArray → Option Nat) (r : Array Digest32),
      (∀ q' m, b q' = some m → c q' ≠ none) →
      ∀ (q : ByteArray), c q = none →
      ∀ n, (detEval (fun _ d => d) default tape oa c b r).2.2.1 q = some n → r.size ≤ n := by
  induction oa using OracleComp.inductionOn with
  | pure _ =>
      intro c b _ hInv q hcn n hn
      exact False.elim (hInv q n hn hcn)
  | query_bind q0 k ih =>
      intro c b r hInv q hcn n hn
      rw [detEval_query_bind] at hn
      cases hc0 : c q0 with
      | some v =>
          rw [hc0] at hn
          exact ih v c b r hInv q hcn n hn
      | none =>
          rw [hc0] at hn
          dsimp only at hn
          have hInv1 : ∀ q' m, Function.update b q0 (some r.size) q' = some m →
              (c.cacheQuery q0 (tape.getD r.size default)) q' ≠ none := fun q' m hm => by
            by_cases hq' : q' = q0
            · subst hq'; simp [OracleSpec.QueryCache.cacheQuery]
            · simp only [Function.update_of_ne hq'] at hm
              simp [OracleSpec.QueryCache.cacheQuery, hq', hInv q' m hm]
          by_cases hqq : q = q0
          · subst hqq
            have hstay := (detEval_birth_pres_and_stay (fun _ d => d) default tape (k (tape.getD r.size default))
              (c.cacheQuery q (tape.getD r.size default)) (Function.update b q (some r.size))
              (r.push (tape.getD r.size default)) hInv1).1 q r.size (by simp)
            rw [hstay] at hn
            have hne := Option.some.inj hn
            omega
          · have hcn' : (c.cacheQuery q0 (tape.getD r.size default)) q = none := by
              simp [OracleSpec.QueryCache.cacheQuery, hqq, hcn]
            have hge := ih _ _ _ _ hInv1 q hcn' n hn
            rw [Array.size_push] at hge
            omega

lemma runPrefix_cache_of_birth_lt {α : Type} (pref tail : List Digest32)
    (oa : OracleComp Sha256ROSpec α)
    (q' : ByteArray) (k' : Digest32 → OracleComp Sha256ROSpec α)
    (cPre : Sha256ROSpec.QueryCache) (bPre : ByteArray → Option Nat) (rPre : Array Digest32)
    (hRP : runPrefix pref oa ∅ (fun _ => none) #[] = Sum.inr ⟨q', k', cPre, bPre, rPre⟩) :
    let res := detEval (fun _ d => d) default (pref ++ tail) oa ∅ (fun _ => none) #[]
    ∀ q n, res.2.2.1 q = some n → n < pref.length → cPre q = res.2.1 q := by
  have hInvPre : ∀ q0 m, bPre q0 = some m → cPre q0 ≠ none := by
    have hGen : ∀ (oa0 : OracleComp Sha256ROSpec α) (c : Sha256ROSpec.QueryCache)
        (b : ByteArray → Option Nat) (r : Array Digest32),
        (∀ q0 m, b q0 = some m → c q0 ≠ none) →
        ∀ q1 k1 c1 b1 r1, runPrefix pref oa0 c b r = Sum.inr ⟨q1, k1, c1, b1, r1⟩ →
        ∀ q0 m, b1 q0 = some m → c1 q0 ≠ none := by
      intro oa0
      induction oa0 using OracleComp.inductionOn with
      | pure _ => intro _ _ _ _ _ _ _ _ _ h; cases h
      | query_bind qa ka ih =>
          intro c b r hInv q1 k1 c1 b1 r1 hR
          change (match c qa with
            | some v => runPrefix pref (ka v) c b r
            | none => if r.size < pref.length then
                runPrefix pref (ka (pref.getD r.size default))
                  (c.cacheQuery qa (pref.getD r.size default))
                  (Function.update b qa (some r.size)) (r.push (pref.getD r.size default))
              else Sum.inr ⟨qa, ka, c, b, r⟩) = Sum.inr ⟨q1, k1, c1, b1, r1⟩ at hR
          cases hca : c qa with
          | some v => rw [hca] at hR; exact ih v c b r hInv q1 k1 c1 b1 r1 hR
          | none =>
              rw [hca] at hR
              by_cases hlt : r.size < pref.length
              · simp only [hlt, ↓reduceIte] at hR
                refine ih _ _ _ _ (fun q0 m hm => ?_) q1 k1 c1 b1 r1 hR
                by_cases hqq : q0 = qa
                · subst hqq; simp [OracleSpec.QueryCache.cacheQuery]
                · simp only [Function.update_of_ne hqq] at hm
                  simp [OracleSpec.QueryCache.cacheQuery, hqq, hInv q0 m hm]
              · simp only [hlt, ↓reduceIte, Sum.inr.injEq, Sigma.mk.injEq] at hR
                rcases hR with ⟨_, hRest⟩
                have hEq := eq_of_heq hRest
                simp only [Prod.mk.injEq] at hEq
                rcases hEq with ⟨_, rfl, rfl, _⟩
                exact hInv
    exact hGen oa ∅ (fun _ => none) #[] (fun _ _ h => by cases h) q' k' cPre bPre rPre hRP
  intro res q n hn hlt
  have hStep := detEval_eq_runPrefix pref tail oa ∅ (fun _ => none) #[] (Nat.zero_le _)
  rw [hRP] at hStep
  rcases hStep with ⟨_, hrPreLen, hResEq⟩
  dsimp only [res] at hn ⊢
  have hNeNone : cPre q ≠ none := by
    intro hNone
    rw [hResEq] at hn
    have hGe := detEval_birth_ge_of_cache_none (pref ++ tail) (liftM (Sha256ROSpec.query q') >>= k')
      cPre bPre rPre hInvPre q hNone n hn
    omega
  rw [hResEq]
  exact (detEval_cache_preserved (pref ++ tail) (liftM (Sha256ROSpec.query q') >>= k')
    cPre bPre rPre q hNeNone).symm

/-- Shared prefix-agreement engine for `ipa_slotUniqueAfterProver_u` and `ipa_slotUniqueAfterProver_c`:
if `tr1` (on `tape1`) and `tr2` (on `tape2`) share prover state `rP`, `tape1` and `tape2` agree on
`< j1`, `qTarget` is born at `j1` on `tape1` with `rP.2.2.2.size ≤ j1`, `!isExpandQuery qTarget`,
`tr1.sp.wSlot < j1`, and `∀ i < idx, tr1.sp.uSlots i < j1`, then `tape1` and `tape2` execute
identically through `w` and rounds `0..idx-1`, with matching seeds and `c_idx qTarget = none`. -/
lemma detEval_ipa_agree_through_rounds
    {F Comm Jac CK StdInst RelInst G : Type}
    [FieldModel F] [TranscriptField F] [AddCommGroup G]
    [C : LawfulCommitmentCurve F Comm Jac CK StdInst RelInst G]
    {trOps : ROTranscriptOps F Comm}
    {hTrOps : LawfulROTranscriptOps F Comm C.ipaOps.affineIsOnCurve trOps}
    {side : String} {uIpa : Comm} {ck : CK} {k : Nat} (hk1 : 1 ≤ k)
    {detProver : OracleComp Sha256ROSpec (ROTranscript × Comm × Array F × F × IPAProof Comm F)}
    {ω tape1 tape2 : List Digest32}
    {v1 v2 : Stage4View (Array F × F × IPAProof Unit F)}
    (tr1 : IPAAcceptTrace hTrOps side uIpa ck k detProver tape1 v1)
    (tr2 : IPAAcceptTrace hTrOps side uIpa ck k detProver tape2 v2)
    (hP1 : detEval (fun _ d => d) default tape1 detProver ∅ (fun _ => none) #[] =
      detEval (fun _ d => d) default ω detProver ∅ (fun _ => none) #[])
    (hP2 : detEval (fun _ d => d) default tape2 detProver ∅ (fun _ => none) #[] =
      detEval (fun _ d => d) default ω detProver ∅ (fun _ => none) #[])
    (j1 : Nat) (hqp : (detEval (fun _ d => d) default ω detProver ∅ (fun _ => none) #[]).2.2.2.size ≤ j1)
    (hagree : ∀ t < j1, tape1.getD t default = tape2.getD t default)
    (qTarget : ByteArray) (hNeExp : !isExpandQuery qTarget = true)
    (hBirth1 : (detEval (fun _ d => d) default tape1
      (ipaProgDet (C := C) trOps side (some uIpa) ck k detProver) ∅ (fun _ => none) #[]).2.2.1 qTarget = some j1)
    (hW_lt : tr1.sp.wSlot < j1)
    (idx : Nat) (hidx : idx ≤ k)
    (hU_lt : ∀ i (hi : i < idx), tr1.sp.uSlots ⟨i, by omega⟩ < j1) :
    let progDet := ipaProgDet (C := C) trOps side (some uIpa) ck k detProver
    tr2.tr0 = tr1.tr0 ∧ tr2.comm = tr1.comm ∧ tr2.rPoint = tr1.rPoint ∧
    tr2.vEval = tr1.vEval ∧ tr2.prf = tr1.prf ∧ tr2.seedW = tr1.seedW ∧
    (∀ i (hi : i < idx), tr2.seedU ⟨i, by omega⟩ = tr1.seedU ⟨i, by omega⟩) ∧
    ∃ (usIdx : Array F) (cIdx : Sha256ROSpec.QueryCache)
      (bIdx : ByteArray → Option Nat) (rIdx : Array Digest32) (w0 : F),
      let trIdx : ROTranscript := ⟨transcriptRatchetDomainTag.toUTF8 ++
        (if _h0 : idx = 0 then tr1.seedW else tr1.seedU ⟨idx - 1, by omega⟩).toByteArray⟩
      let tailComp :=
        romReplayIPARounds trOps side tr1.prf.L tr1.prf.R idx trIdx usIdx >>=
          ipaPostRounds (C := C) trOps side uIpa ck tr1.comm tr1.rPoint tr1.vEval tr1.prf w0
      cIdx qTarget = none ∧
      (∀ q n, bIdx q = some n → n < rIdx.size ∧ cIdx q ≠ none) ∧
      (∀ q, cIdx q ≠ none → ∃ n, bIdx q = some n) ∧
      (∀ i (hi : i < idx), ipaSeedDecidedProp hTrOps.modLimbs true cIdx (tr1.seedU ⟨i, by omega⟩)) ∧
      (detEval (fun _ d => d) default tape1 progDet ∅ (fun _ => none) #[]).2.2.1 =
        (detEval (fun _ d => d) default tape1 tailComp cIdx bIdx rIdx).2.2.1 ∧
      (detEval (fun _ d => d) default tape2 progDet ∅ (fun _ => none) #[]).2.2.1 =
        (detEval (fun _ d => d) default tape2 tailComp cIdx bIdx rIdx).2.2.1 ∧
      (detEval (fun _ d => d) default tape1 progDet ∅ (fun _ => none) #[]).2.1 =
        (detEval (fun _ d => d) default tape1 tailComp cIdx bIdx rIdx).2.1 := by
  intro progDet
  set rP := detEval (fun _ d => d) default ω detProver ∅ (fun _ => none) #[]
  -- 1. Prover outputs coincide
  have hOut1 : rP.1 = (tr1.tr0, tr1.comm, tr1.rPoint, tr1.vEval, tr1.prf) := by
    rw [← hP1]; exact tr1.prover_eq
  have hOut2 : rP.1 = (tr2.tr0, tr2.comm, tr2.rPoint, tr2.vEval, tr2.prf) := by
    rw [← hP2]; exact tr2.prover_eq
  have hOutEq : (tr2.tr0, tr2.comm, tr2.rPoint, tr2.vEval, tr2.prf) =
      (tr1.tr0, tr1.comm, tr1.rPoint, tr1.vEval, tr1.prf) := hOut2.symm.trans hOut1
  have htr0_eq : tr2.tr0 = tr1.tr0 := congrArg Prod.fst hOutEq
  have hcomm_eq : tr2.comm = tr1.comm := congrArg (fun x => x.2.1) hOutEq
  have hrPt_eq : tr2.rPoint = tr1.rPoint := congrArg (fun x => x.2.2.1) hOutEq
  have hvEv_eq : tr2.vEval = tr1.vEval := congrArg (fun x => x.2.2.2.1) hOutEq
  have hprf_eq : tr2.prf = tr1.prf := congrArg (fun x => x.2.2.2.2) hOutEq
  -- 2. Invariant on `rP` and `rP.2.1 qTarget = none`
  have hDetP := ratchetTrackEval_detEval [] ω detProver {}
  have hcP := ratchetTrackEval_cacheTapeInv [] ω detProver {} (ratchetCacheTapeInv_empty ω)
  have hCacheP : (ratchetTrackEval [] ω detProver {}).2.cache = rP.2.1 := congrArg (fun x => x.2.1) hDetP
  have hBirthsP : (ratchetTrackEval [] ω detProver {}).2.births = rP.2.2.1 := congrArg (fun x => x.2.2.1) hDetP
  have hRealP : (ratchetTrackEval [] ω detProver {}).2.realized = rP.2.2.2 := congrArg (fun x => x.2.2.2) hDetP
  have hInvP : ∀ q n, rP.2.2.1 q = some n → n < rP.2.2.2.size ∧ rP.2.1 q ≠ none := fun q n hn => by
    rw [← hBirthsP] at hn
    obtain ⟨hlt, hcq, _⟩ := hcP.births_ok q n hn
    exact ⟨hRealP ▸ hlt, by rw [← hCacheP, hcq]; simp⟩
  have hDomP : ∀ q, rP.2.1 q ≠ none → ∃ n, rP.2.2.1 q = some n :=
    detEval_dom_preserved ω detProver ∅ (fun _ => none) #[] (fun _ h => False.elim (h rfl))
  have hNotInP : rP.2.1 qTarget = none := by
    cases hq : rP.2.1 qTarget with
    | none => rfl
    | some d =>
        exfalso
        have hneB : (ratchetTrackEval [] ω detProver {}).2.births qTarget ≠ none := by
          intro hn; rw [← hCacheP] at hq; rw [(hcP.none_iff qTarget).mpr hn] at hq; cases hq
        obtain ⟨b0, hb0⟩ := Option.ne_none_iff_exists'.mp hneB
        have hb0_lt : b0 < rP.2.2.2.size := hRealP ▸ (hcP.births_ok qTarget b0 hb0).1
        have hpres := (detEval_birth_pres_and_stay (fun _ d => d) default tape1
          (ipaVerifDet (C := C) trOps side (some uIpa) ck k rP.1) rP.2.1 rP.2.2.1 rP.2.2.2
          (fun q n hn => (hInvP q n hn).2)).1 qTarget b0 (hBirthsP ▸ hb0)
        dsimp only [progDet, ipaProgDet] at hBirth1
        rw [detEval_bind, hP1] at hBirth1
        rw [hpres] at hBirth1
        have := Option.some.inj hBirth1
        omega
  -- 3. Strip `ipaProgDet` down to `romVerifyIPA` for both `tape1` and `tape2`
  set verComp := romVerifyIPA C.ipaOps trOps side (some uIpa) (C.ckGens ck).size (C.ckH ck)
    (C.commitChecked ck) tr1.tr0 tr1.comm tr1.rPoint tr1.vEval tr1.prf
  have hStrip : ∀ (tp : List Digest32) (v : Stage4View (Array F × F × IPAProof Unit F))
      (tr : IPAAcceptTrace hTrOps side uIpa ck k detProver tp v),
      detEval (fun _ d => d) default tp detProver ∅ (fun _ => none) #[] = rP →
      let resV := detEval (fun _ d => d) default tp verComp rP.2.1 rP.2.2.1 rP.2.2.2
      (detEval (fun _ d => d) default tp progDet ∅ (fun _ => none) #[]).2.1 = resV.2.1 ∧
      (detEval (fun _ d => d) default tp progDet ∅ (fun _ => none) #[]).2.2.1 = resV.2.2.1 ∧
      resV.1.isOk = true := by
    intro tp v tr hPtp
    have hFull := tr.full_eq
    dsimp only [evalDetPure, progDet, ipaProgDet] at hFull ⊢
    rw [detEval_bind, hPtp] at hFull ⊢
    dsimp only at hFull ⊢
    rw [hOut1] at hFull ⊢
    dsimp only [ipaVerifDet] at hFull ⊢
    have hne_f : (tr1.rPoint.size != k) = false := by simp [tr1.rPoint_size]
    simp only [hne_f, Bool.false_eq_true, ↓reduceIte, detEval_bind, detEval_pure] at hFull ⊢
    have hWF := detEval_withForkLog_eq tp verComp rP.2.1 rP.2.2.1 rP.2.2.2
    dsimp only at hWF
    have h1 : (detEval (fun _ d => d) default tp (withForkLog verComp) rP.2.1 rP.2.2.1 rP.2.2.2).1.1 =
        (detEval (fun _ d => d) default tp verComp rP.2.1 rP.2.2.1 rP.2.2.2).1 := congrArg Prod.fst hWF
    have h2 : (detEval (fun _ d => d) default tp (withForkLog verComp) rP.2.1 rP.2.2.1 rP.2.2.2).2.1 =
        (detEval (fun _ d => d) default tp verComp rP.2.1 rP.2.2.1 rP.2.2.2).2.1 := congrArg (fun x => x.2.1) hWF
    have h3 : (detEval (fun _ d => d) default tp (withForkLog verComp) rP.2.1 rP.2.2.1 rP.2.2.2).2.2.1 =
        (detEval (fun _ d => d) default tp verComp rP.2.1 rP.2.2.1 rP.2.2.2).2.2.1 := congrArg (fun x => x.2.2.1) hWF
    refine ⟨h2, h3, ?_⟩
    rw [← h1]
    cases hok : (detEval (fun _ d => d) default tp (withForkLog verComp) rP.2.1 rP.2.2.1 rP.2.2.2).1.1.isOk with
    | true => rfl
    | false =>
        change Option.map _ (if (detEval _ _ tp (withForkLog verComp) _ _ _).1.1.isOk = true then _ else none) = some _ at hFull
        simp [hok] at hFull
  obtain ⟨hC1_v, hB1_v, hOk1_v⟩ := hStrip tape1 v1 tr1 hP1
  obtain ⟨hC2_v, hB2_v, hOk2_v⟩ := hStrip tape2 v2 tr2 hP2
  -- 4. Unfold `romVerifyIPA` guard (known false because `hOk1_v : isOk = true`)
  have hbad_f : (tr1.rPoint.size == 0 || decide (tr1.rPoint.size > 62) ||
      decide (2 ^ tr1.rPoint.size > (C.ckGens ck).size) ||
      tr1.prf.L.size != tr1.rPoint.size || tr1.prf.R.size != tr1.rPoint.size ||
      !C.ipaOps.affineIsOnCurve uIpa || !C.ipaOps.affineIsOnCurve (C.ckH ck) ||
      !C.ipaOps.affineIsOnCurve tr1.comm || !C.ipaOps.affineIsOnCurve tr1.prf.rSchnorr ||
      !tr1.prf.L.all C.ipaOps.affineIsOnCurve || !tr1.prf.R.all C.ipaOps.affineIsOnCurve) = false := by
    cases h : (tr1.rPoint.size == 0 || decide (tr1.rPoint.size > 62) ||
        decide (2 ^ tr1.rPoint.size > (C.ckGens ck).size) ||
        tr1.prf.L.size != tr1.rPoint.size || tr1.prf.R.size != tr1.rPoint.size ||
        !C.ipaOps.affineIsOnCurve uIpa || !C.ipaOps.affineIsOnCurve (C.ckH ck) ||
        !C.ipaOps.affineIsOnCurve tr1.comm || !C.ipaOps.affineIsOnCurve tr1.prf.rSchnorr ||
        !tr1.prf.L.all C.ipaOps.affineIsOnCurve || !tr1.prf.R.all C.ipaOps.affineIsOnCurve) with
    | false => rfl
    | true =>
        dsimp only [verComp] at hOk1_v
        unfold romVerifyIPA at hOk1_v
        simp [h, detEval_pure, Except.isOk, Except.toBool] at hOk1_v
  let tr4 := trOps.absorbScalar (trOps.absorbScalarArray
    (trOps.absorbPoint (trOps.absorbPoint tr1.tr0 "ipa_U" uIpa) "ipa_C" tr1.comm) "ipa_r" tr1.rPoint)
    "ipa_v" tr1.vEval
  let sqW := ROTranscript.squeezeWith hTrOps.modLimbs hTrOps.ofCanonical hTrOps.fallbackOne true tr4 "ipa_u_scale"
  let afterW : F × ROTranscript → OracleComp Sha256ROSpec (Except String ROTranscript) := fun pW =>
    if pW.1 == 0 then pure (Except.error s!"{side}.IPA.verify: zero w")
    else
      romReplayIPARounds trOps side tr1.prf.L tr1.prf.R 0 pW.2 (Array.emptyWithCapacity tr1.rPoint.size) >>=
        ipaPostRounds (C := C) trOps side uIpa ck tr1.comm tr1.rPoint tr1.vEval tr1.prf pW.1
  have hVerUnf : verComp = sqW >>= afterW := by
    dsimp only [verComp]
    unfold romVerifyIPA
    simp only [hbad_f, Bool.false_eq_true, ↓reduceIte, hTrOps.squeezeNonZero_eq]; rfl
  rw [hVerUnf] at hC1_v hB1_v hOk1_v hC2_v hB2_v hOk2_v
  -- 5. Step W agrees identically on `tape1` and `tape2`
  have hNeQW : qTarget ≠ tr4.buf ++ encodeFramedHeaderBytes transcriptTagRatchet "ipa_u_scale" := by
    intro heq
    rw [← tr1.qW_eq] at heq
    subst heq
    have := Option.some.inj (tr1.qW_birth.symm.trans hBirth1)
    omega
  have hNotAfterW : (detEval (fun _ d => d) default tape1 sqW rP.2.1 rP.2.2.1 rP.2.2.2).2.1 qTarget = none :=
    detEval_cache_none_after_squeezeWith _ _ _ _ tr4 "ipa_u_scale" tape1 rP.2.1 rP.2.2.1 rP.2.2.2
      qTarget hNotInP hNeExp hNeQW
  have hBirthW1 : (detEval (fun _ d => d) default tape1 (sqW >>= afterW) rP.2.1 rP.2.2.1 rP.2.2.2).2.2.1 qTarget =
      some j1 := by rw [← hB1_v]; exact hBirth1
  obtain ⟨_, hWEq⟩ := detEval_prefix_agree_before_target tape1 tape2 j1 hagree sqW afterW
    rP.2.1 rP.2.2.1 rP.2.2.2 hInvP qTarget hBirthW1 hNotAfterW
  set rW := detEval (fun _ d => d) default tape1 sqW rP.2.1 rP.2.2.1 rP.2.2.2
  have hInvW : ∀ q n, rW.2.2.1 q = some n → n < rW.2.2.2.size ∧ rW.2.1 q ≠ none :=
    detEval_inv_preserved tape1 sqW rP.2.1 rP.2.2.1 rP.2.2.2 hInvP
  -- Identify `rW.1.2` as `⟨ratchet ++ tr1.seedW⟩` and prove `tr2.seedW = tr1.seedW`
  obtain ⟨seedW', hSeedW'_c, hSeedW'_tr⟩ :=
    detEval_squeezeWith_seed hTrOps.modLimbs hTrOps.ofCanonical hTrOps.fallbackOne true tr4 "ipa_u_scale"
      tape1 rP.2.1 rP.2.2.1 rP.2.2.2
  have hSeedW'_c' : rW.2.1 tr1.qW = some seedW' := by rw [tr1.qW_eq]; exact hSeedW'_c
  have hCache1 := ipa_trace_caches tr1
  have hCache2 := ipa_trace_caches tr2
  have hSeedW_eq : seedW' = tr1.seedW := by
    have h1 := detEval_cache_preserved tape1 (afterW rW.1) rW.2.1 rW.2.2.1 rW.2.2.2 tr1.qW
      (by simp [hSeedW'_c'])
    have h2 : (detEval (fun _ d => d) default tape1 progDet ∅ (fun _ => none) #[]).2.1 tr1.qW = some seedW' := by
      rw [hC1_v, detEval_bind]; exact h1.trans hSeedW'_c'
    exact Option.some.inj (h2.symm.trans hCache1.1)
  have htr2_qW : tr2.qW = tr1.qW := by
    rw [tr2.qW_eq, tr1.qW_eq, htr0_eq, hcomm_eq, hrPt_eq, hvEv_eq]
  have hseedW2_eq : tr2.seedW = tr1.seedW := by
    have h1 := detEval_cache_preserved tape2 (afterW rW.1) rW.2.1 rW.2.2.1 rW.2.2.2 tr1.qW
      (by simp [hSeedW'_c'])
    have h2 : (detEval (fun _ d => d) default tape2 progDet ∅ (fun _ => none) #[]).2.1 tr1.qW = some seedW' := by
      rw [hC2_v, detEval_bind, hWEq]; exact h1.trans hSeedW'_c'
    have h3 : some tr2.seedW = some seedW' := by rw [← hCache2.1, htr2_qW, h2]
    exact (Option.some.inj h3).trans hSeedW_eq
  have hrW_tr : rW.1.2 = ⟨transcriptRatchetDomainTag.toUTF8 ++ tr1.seedW.toByteArray⟩ :=
    hSeedW'_tr.trans (by rw [hSeedW_eq])
  have hw0_f : (rW.1.1 == 0) = false := by
    cases h0 : (rW.1.1 == 0) with
    | false => rfl
    | true =>
        rw [detEval_bind] at hOk1_v
        dsimp only [afterW] at hOk1_v
        simp [rW, h0, detEval_pure, Except.isOk, Except.toBool] at hOk1_v
  -- 6. Induct over rounds `0 .. idx`
  let postRounds := ipaPostRounds (C := C) trOps side uIpa ck tr1.comm tr1.rPoint tr1.vEval tr1.prf rW.1.1
  have hAfterW_eq : afterW rW.1 =
      romReplayIPARounds trOps side tr1.prf.L tr1.prf.R 0
        ⟨transcriptRatchetDomainTag.toUTF8 ++ tr1.seedW.toByteArray⟩
        (Array.emptyWithCapacity tr1.rPoint.size) >>= postRounds := by
    dsimp only [afterW]; simp only [hw0_f, Bool.false_eq_true, ↓reduceIte, hrW_tr]; rfl
  have hInd : ∀ (r : Nat) (hr : r ≤ idx),
      (∀ i (hi : i < r), tr2.seedU ⟨i, by omega⟩ = tr1.seedU ⟨i, by omega⟩) ∧
      ∃ (usR : Array F) (cR : Sha256ROSpec.QueryCache)
        (bR : ByteArray → Option Nat) (rR : Array Digest32),
        let trR : ROTranscript := ⟨transcriptRatchetDomainTag.toUTF8 ++
          (if h0 : r = 0 then tr1.seedW else tr1.seedU ⟨r - 1, by omega⟩).toByteArray⟩
        cR qTarget = none ∧
        (∀ q n, bR q = some n → n < rR.size ∧ cR q ≠ none) ∧
        (∀ q, cR q ≠ none → ∃ n, bR q = some n) ∧
        (∀ i (hi : i < r), ipaSeedDecidedProp hTrOps.modLimbs true cR (tr1.seedU ⟨i, by omega⟩)) ∧
        (detEval (fun _ d => d) default tape1 progDet ∅ (fun _ => none) #[]).2.2.1 =
          (detEval (fun _ d => d) default tape1
            (romReplayIPARounds trOps side tr1.prf.L tr1.prf.R r trR usR >>= postRounds) cR bR rR).2.2.1 ∧
        (detEval (fun _ d => d) default tape2 progDet ∅ (fun _ => none) #[]).2.2.1 =
          (detEval (fun _ d => d) default tape2
            (romReplayIPARounds trOps side tr1.prf.L tr1.prf.R r trR usR >>= postRounds) cR bR rR).2.2.1 ∧
        (detEval (fun _ d => d) default tape1 progDet ∅ (fun _ => none) #[]).2.1 =
          (detEval (fun _ d => d) default tape1
            (romReplayIPARounds trOps side tr1.prf.L tr1.prf.R r trR usR >>= postRounds) cR bR rR).2.1 ∧
        (detEval (fun _ d => d) default tape2 progDet ∅ (fun _ => none) #[]).2.1 =
          (detEval (fun _ d => d) default tape2
            (romReplayIPARounds trOps side tr1.prf.L tr1.prf.R r trR usR >>= postRounds) cR bR rR).2.1 ∧
        (detEval (fun _ d => d) default tape1
          (romReplayIPARounds trOps side tr1.prf.L tr1.prf.R r trR usR >>= postRounds) cR bR rR).1.isOk = true := by
    intro r
    induction r with
    | zero =>
        intro _
        have hDomW : ∀ q, rW.2.1 q ≠ none → ∃ n, rW.2.2.1 q = some n :=
          detEval_dom_preserved tape1 sqW rP.2.1 rP.2.2.1 rP.2.2.2 hDomP
        refine ⟨fun i hi => by omega, Array.emptyWithCapacity tr1.rPoint.size,
          rW.2.1, rW.2.2.1, rW.2.2.2, hNotAfterW, hInvW, hDomW, fun i hi => by omega, ?_, ?_, ?_, ?_, ?_⟩
        · rw [hB1_v, detEval_bind]
          change (detEval (fun _ d => d) default tape1 (afterW rW.1) rW.2.1 rW.2.2.1 rW.2.2.2).2.2.1 = _
          rw [hAfterW_eq]; simp
        · rw [hB2_v, detEval_bind, hWEq]
          change (detEval (fun _ d => d) default tape2 (afterW rW.1) rW.2.1 rW.2.2.1 rW.2.2.2).2.2.1 = _
          rw [hAfterW_eq]; simp
        · rw [hC1_v, detEval_bind]
          change (detEval (fun _ d => d) default tape1 (afterW rW.1) rW.2.1 rW.2.2.1 rW.2.2.2).2.1 = _
          rw [hAfterW_eq]; simp
        · rw [hC2_v, detEval_bind, hWEq]
          change (detEval (fun _ d => d) default tape2 (afterW rW.1) rW.2.1 rW.2.2.1 rW.2.2.2).2.1 = _
          rw [hAfterW_eq]; simp
        · rw [detEval_bind] at hOk1_v; dsimp only at hOk1_v; rw [hAfterW_eq] at hOk1_v; simpa using hOk1_v
    | succ r' ih =>
        intro hr
        obtain ⟨hSeeds_prev, usR, cR, bR, rR, hNotR, hInvR, hDomR, hDecR, hB1R, hB2R, hC1R, hC2R, hOkR⟩ :=
          ih (by omega)
        have hr_ltL : r' < tr1.prf.L.size := by rw [tr1.L_size]; omega
        have hr_ltR : r' < tr1.prf.R.size := by rw [tr1.R_size]; omega
        let prevS := if h0 : r' = 0 then tr1.seedW else tr1.seedU ⟨r' - 1, by omega⟩
        let trR : ROTranscript := ⟨transcriptRatchetDomainTag.toUTF8 ++ prevS.toByteArray⟩
        let tr2R := trOps.absorbPoint (trOps.absorbPoint trR "ipa_L" tr1.prf.L[r']) "ipa_R" tr1.prf.R[r']
        let sqR := ROTranscript.squeezeWith hTrOps.modLimbs hTrOps.ofCanonical hTrOps.fallbackOne true tr2R "ipa_round"
        let contR : F × ROTranscript → OracleComp Sha256ROSpec (Except String ROTranscript) := fun p =>
          (if p.1 == 0 then pure (Except.error s!"{side}.IPA.verify: squeezed zero challenge")
           else romReplayIPARounds trOps side tr1.prf.L tr1.prf.R (r' + 1) p.2 (usR.push p.1)) >>= postRounds
        have hUnfR : romReplayIPARounds trOps side tr1.prf.L tr1.prf.R r' trR usR >>= postRounds =
            sqR >>= contR := by
          conv_lhs => unfold romReplayIPARounds
          simp only [hr_ltL, hr_ltR, ↓reduceDIte, hTrOps.squeezeNonZero_eq, bind_assoc]; rfl
        rw [hUnfR] at hB1R hB2R hC1R hC2R hOkR
        have hqR_eq : tr1.qU ⟨r', by omega⟩ = tr2R.buf ++ encodeFramedHeaderBytes transcriptTagRatchet "ipa_round" :=
          tr1.qU_eq ⟨r', by omega⟩
        have hNeQR : qTarget ≠ tr2R.buf ++ encodeFramedHeaderBytes transcriptTagRatchet "ipa_round" := by
          intro heq
          rw [← hqR_eq] at heq; subst heq
          have h1 := Option.some.inj ((tr1.qU_birth ⟨r', by omega⟩).symm.trans hBirth1)
          have h2 := hU_lt r' (by omega)
          omega
        have hNotAfterR : (detEval (fun _ d => d) default tape1 sqR cR bR rR).2.1 qTarget = none :=
          detEval_cache_none_after_squeezeWith _ _ _ _ tr2R "ipa_round" tape1 cR bR rR qTarget hNotR hNeExp hNeQR
        have hBirthR1 : (detEval (fun _ d => d) default tape1 (sqR >>= contR) cR bR rR).2.2.1 qTarget = some j1 := by
          rw [← hB1R]; exact hBirth1
        obtain ⟨_, hSqREq⟩ := detEval_prefix_agree_before_target tape1 tape2 j1 hagree sqR contR
          cR bR rR hInvR qTarget hBirthR1 hNotAfterR
        set rSq := detEval (fun _ d => d) default tape1 sqR cR bR rR
        have hInvSq : ∀ q n, rSq.2.2.1 q = some n → n < rSq.2.2.2.size ∧ rSq.2.1 q ≠ none :=
          detEval_inv_preserved tape1 sqR cR bR rR hInvR
        obtain ⟨seedR', hSeedR'_c, hSeedR'_tr⟩ :=
          detEval_squeezeWith_seed hTrOps.modLimbs hTrOps.ofCanonical hTrOps.fallbackOne true tr2R "ipa_round"
            tape1 cR bR rR
        have hSeedR'_c' : rSq.2.1 (tr1.qU ⟨r', by omega⟩) = some seedR' := by rw [hqR_eq]; exact hSeedR'_c
        have hSeedR_eq : seedR' = tr1.seedU ⟨r', by omega⟩ := by
          have h1 := detEval_cache_preserved tape1 (contR rSq.1) rSq.2.1 rSq.2.2.1 rSq.2.2.2 (tr1.qU ⟨r', by omega⟩)
            (by simp [hSeedR'_c'])
          have h2 : (detEval (fun _ d => d) default tape1 progDet ∅ (fun _ => none) #[]).2.1
              (tr1.qU ⟨r', by omega⟩) = some seedR' := by
            rw [hC1R, detEval_bind]; exact h1.trans hSeedR'_c'
          exact Option.some.inj (h2.symm.trans (hCache1.2.1 ⟨r', by omega⟩))
        have htr2_qU : tr2.qU ⟨r', by omega⟩ = tr1.qU ⟨r', by omega⟩ := by
          rw [tr2.qU_eq ⟨r', by omega⟩, tr1.qU_eq ⟨r', by omega⟩]
          have hps : (if hr0 : r' = 0 then tr2.seedW else tr2.seedU ⟨r' - 1, by omega⟩) = prevS := by
            dsimp only [prevS]
            split_ifs with hr0
            · exact hseedW2_eq
            · exact hSeeds_prev (r' - 1) (by omega)
          have hLel : tr2.prf.L[r']'(tr2.L_size.symm ▸ by omega) = tr1.prf.L[r']'hr_ltL := by
            simp [hprf_eq]
          have hRel : tr2.prf.R[r']'(tr2.R_size.symm ▸ by omega) = tr1.prf.R[r']'hr_ltR := by
            simp [hprf_eq]
          dsimp only at hps ⊢
          rw [hps, hLel, hRel]
        have hseedU2_eq : tr2.seedU ⟨r', by omega⟩ = tr1.seedU ⟨r', by omega⟩ := by
          have h1 := detEval_cache_preserved tape2 (contR rSq.1) rSq.2.1 rSq.2.2.1 rSq.2.2.2 (tr1.qU ⟨r', by omega⟩)
            (by simp [hSeedR'_c'])
          have h2 : (detEval (fun _ d => d) default tape2 progDet ∅ (fun _ => none) #[]).2.1
              (tr1.qU ⟨r', by omega⟩) = some seedR' := by
            rw [hC2R, detEval_bind, hSqREq]; exact h1.trans hSeedR'_c'
          have h3 : some (tr2.seedU ⟨r', by omega⟩) = some seedR' := by
            rw [← hCache2.2.1 ⟨r', by omega⟩, htr2_qU, h2]
          exact (Option.some.inj h3).trans hSeedR_eq
        have hrSq_tr : rSq.1.2 = ⟨transcriptRatchetDomainTag.toUTF8 ++ (tr1.seedU ⟨r', by omega⟩).toByteArray⟩ :=
          hSeedR'_tr.trans (by rw [hSeedR_eq])
        have hu0_f : (rSq.1.1 == 0) = false := by
          cases h0 : (rSq.1.1 == 0) with
          | false => rfl
          | true =>
              rw [detEval_bind] at hOkR
              dsimp only [contR] at hOkR
              simp [rSq, h0, pure_bind, postRounds, ipaPostRounds, detEval_pure, Except.isOk, Except.toBool] at hOkR
        have hContEq : contR rSq.1 =
            romReplayIPARounds trOps side tr1.prf.L tr1.prf.R (r' + 1)
              ⟨transcriptRatchetDomainTag.toUTF8 ++ (tr1.seedU ⟨r', by omega⟩).toByteArray⟩
              (usR.push rSq.1.1) >>= postRounds := by
          dsimp only [contR]; simp only [hu0_f, Bool.false_eq_true, ↓reduceIte, hrSq_tr]
        have hDomSq : ∀ q, rSq.2.1 q ≠ none → ∃ n, rSq.2.2.1 q = some n :=
          detEval_dom_preserved tape1 sqR cR bR rR hDomR
        have hDecCur : ipaSeedDecidedProp hTrOps.modLimbs true rSq.2.1 (tr1.seedU ⟨r', by omega⟩) :=
          detEval_squeezeWith_decided hTrOps.modLimbs hTrOps.ofCanonical hTrOps.fallbackOne true tr2R "ipa_round"
            tape1 cR bR rR (tr1.seedU ⟨r', by omega⟩) (hSeedR_eq ▸ hSeedR'_c)
        have hDecSq : ∀ i (hi : i < r' + 1), ipaSeedDecidedProp hTrOps.modLimbs true rSq.2.1 (tr1.seedU ⟨i, by omega⟩) := by
          intro i hi
          by_cases hi' : i < r'
          · exact ipaSeedDecidedProp_mono hTrOps.modLimbs true cR rSq.2.1 _ (hDecR i hi')
              (fun q hne => detEval_cache_preserved tape1 sqR cR bR rR q hne)
          · have hieq : i = r' := by omega
            subst hieq; exact hDecCur
        refine ⟨fun i hi => ?_, usR.push rSq.1.1, rSq.2.1, rSq.2.2.1, rSq.2.2.2,
          hNotAfterR, hInvSq, hDomSq, hDecSq, ?_, ?_, ?_, ?_, ?_⟩
        · by_cases hi' : i < r'
          · exact hSeeds_prev i hi'
          · have hieq : i = r' := by omega
            subst hieq; exact hseedU2_eq
        · rw [hB1R, detEval_bind]
          change (detEval (fun _ d => d) default tape1 (contR rSq.1) rSq.2.1 rSq.2.2.1 rSq.2.2.2).2.2.1 = _
          rw [hContEq]; simp
        · rw [hB2R, detEval_bind, hSqREq]; dsimp only; rw [hContEq]; simp
        · rw [hC1R, detEval_bind]
          change (detEval (fun _ d => d) default tape1 (contR rSq.1) rSq.2.1 rSq.2.2.1 rSq.2.2.2).2.1 = _
          rw [hContEq]; simp
        · rw [hC2R, detEval_bind, hSqREq]; dsimp only; rw [hContEq]; simp
        · rw [detEval_bind] at hOkR; dsimp only at hOkR; rw [hContEq] at hOkR; simpa using hOkR
  obtain ⟨hSeeds_idx, usIdx, cIdx, bIdx, rIdx, hNotIdx, hInvIdx, hDomIdx, hDecIdx, hB1Idx, hB2Idx, hC1Idx, _, _⟩ :=
    hInd idx le_rfl
  exact ⟨htr0_eq, hcomm_eq, hrPt_eq, hvEv_eq, hprf_eq, hseedW2_eq, hSeeds_idx,
    usIdx, cIdx, bIdx, rIdx, rW.1.1, hNotIdx, hInvIdx, hDomIdx, hDecIdx, hB1Idx, hB2Idx, hC1Idx⟩

end IPAAux

/-- `SlotUniqueAfterProver` for `stage4SlotW` on `ipaVerifDet`. -/
lemma ipa_slotUniqueAfterProver_w
    {F Comm Jac CK StdInst RelInst G : Type}
    [FieldModel F] [TranscriptField F] [AddCommGroup G]
    [C : LawfulCommitmentCurve F Comm Jac CK StdInst RelInst G]
    {trOps : ROTranscriptOps F Comm}
    (hTrOps : LawfulROTranscriptOps F Comm C.ipaOps.affineIsOnCurve trOps)
    (side : String) (uIpa : Comm) (ck : CK) {k : Nat} (hk1 : 1 ≤ k)
    (detProver : OracleComp Sha256ROSpec (ROTranscript × Comm × Array F × F × IPAProof Comm F)) :
    SlotUniqueAfterProver detProver
      (ipaVerifDet (C := C) trOps side (some uIpa) ck k)
      (stage4SlotW (ipaDecodeStage4 k hTrOps.modLimbs hTrOps.ofCanonical
        hTrOps.fallbackZero hTrOps.fallbackOne)) := by
  intro ω j1 j2 tail1 tail2 v1 v2 qp hqp1 hqp2 hj1 hj2 hr1 hs1 hr2 hs2
  set rP := detEval (fun _ d => d) default ω detProver ∅ (fun _ => none) #[]
  have hAtQp : ∀ (j : Nat) (tail : List Digest32) (v : Stage4View (Array F × F × IPAProof Unit F)),
      rP.2.2.2.size ≤ j → j < ω.length →
      runView (ipaProgDet (C := C) trOps side (some uIpa) ck k detProver) (ω.take j ++ tail) = some v →
      stage4SlotW (ipaDecodeStage4 k hTrOps.modLimbs hTrOps.ofCanonical
        hTrOps.fallbackZero hTrOps.fallbackOne) v = some j →
      j = rP.2.2.2.size := by
    intro j tail v hqp hj hr hs
    obtain ⟨tr⟩ := ipaProgDet_accept_trace hTrOps side uIpa ck hk1 detProver (ω.take j ++ tail) v hr
    have hsp_j : tr.sp.wSlot = j := by
      dsimp only [stage4SlotW] at hs
      rw [tr.decode_eq] at hs
      dsimp only [Option.bind] at hs
      by_cases hinc : listStrictlyInc tr.sp.slotsThroughW = true
      · simp only [hinc, ↓reduceIte, Option.some.injEq] at hs; exact hs
      · simp only [hinc] at hs; cases hs
    have hAgreeP : ∀ i < rP.2.2.2.size, ω.getD i default = (ω.take j ++ tail).getD i default := fun i hi => by
      have hi' : i < j := lt_of_lt_of_le hi hqp
      have hiLen : i < (ω.take j).length := by rw [List.length_take_of_le (Nat.le_of_lt hj)]; exact hi'
      rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_append_left hiLen,
        List.getElem?_take_of_lt hi']
    have hrP_eq : detEval (fun _ d => d) default (ω.take j ++ tail) detProver ∅ (fun _ => none) #[] = rP :=
      detEval_eq_of_agree_lt_realized (fun _ d => d) default ω (ω.take j ++ tail) detProver
        ∅ (fun _ => none) #[] hAgreeP
    -- Check `rP.2.1 tr.qW`
    have hDet := ratchetTrackEval_detEval [] ω detProver {}
    have hcP := (ratchetTrackEval_invariants [] ω detProver {} (ratchetCacheTapeInv_empty ω)
      (fun _ => ratchetForbOrderInv_empty []) (fun _ => ratchetReachInjInv_empty [])).1
    have hCacheP : (ratchetTrackEval [] ω detProver {}).2.cache = rP.2.1 := congrArg (fun x => x.2.1) hDet
    have hBirthsP : (ratchetTrackEval [] ω detProver {}).2.births = rP.2.2.1 := congrArg (fun x => x.2.2.1) hDet
    have hRealP : (ratchetTrackEval [] ω detProver {}).2.realized = rP.2.2.2 := congrArg (fun x => x.2.2.2) hDet
    have hNotInP : rP.2.1 tr.qW = none := by
      cases hq : rP.2.1 tr.qW with
      | none => rfl
      | some d =>
          exfalso
          have hneB : (ratchetTrackEval [] ω detProver {}).2.births tr.qW ≠ none := by
            intro hn; rw [← hCacheP] at hq; rw [(hcP.none_iff tr.qW).mpr hn] at hq; cases hq
          obtain ⟨b0, hb0⟩ := Option.ne_none_iff_exists'.mp hneB
          have hb0_lt : b0 < rP.2.2.2.size := hRealP ▸ (hcP.births_ok tr.qW b0 hb0).1
          have hInvP : ∀ q n, rP.2.2.1 q = some n → rP.2.1 q ≠ none := fun q n hn => by
            rw [← hCacheP]; intro h0; rw [← hBirthsP] at hn; rw [(hcP.none_iff q).mp h0] at hn; cases hn
          have hpres := (detEval_birth_pres_and_stay (fun _ d => d) default (ω.take j ++ tail)
            (ipaVerifDet (C := C) trOps side (some uIpa) ck k rP.1) rP.2.1 rP.2.2.1 rP.2.2.2 hInvP).1
            tr.qW b0 (hBirthsP ▸ hb0)
          have hFinal := tr.qW_birth
          dsimp only [ipaProgDet] at hFinal
          rw [detEval_bind, hrP_eq] at hFinal
          rw [hpres] at hFinal
          have := Option.some.inj hFinal
          omega
    -- `tr.qW` is the VERY FIRST query of `ipaVerifDet rP.1`, so its birth IS `rP.2.2.2.size`!
    have hP1 : rP.1 = (tr.tr0, tr.comm, tr.rPoint, tr.vEval, tr.prf) := by
      rw [← hrP_eq]; exact tr.prover_eq
    have hInvP : ∀ q n, rP.2.2.1 q = some n → rP.2.1 q ≠ none := fun q n hn => by
      rw [← hCacheP]; intro h0; rw [← hBirthsP] at hn; rw [(hcP.none_iff q).mp h0] at hn; cases hn
    have hBirth_eq : (detEval (fun _ d => d) default (ω.take j ++ tail)
        (ipaProgDet (C := C) trOps side (some uIpa) ck k detProver) ∅ (fun _ => none) #[]).2.2.1 tr.qW =
        some rP.2.2.2.size := by
      have hDetFull := tr.full_eq
      dsimp only [evalDetPure, ipaProgDet] at hDetFull ⊢
      rw [detEval_bind, hrP_eq] at hDetFull ⊢
      dsimp only at hDetFull ⊢
      rw [hP1] at hDetFull ⊢
      dsimp only [ipaVerifDet] at hDetFull ⊢
      have hne_f : (tr.rPoint.size != k) = false := by simp [tr.rPoint_size]
      simp only [hne_f, Bool.false_eq_true, ↓reduceIte] at hDetFull ⊢
      rw [detEval_bind] at hDetFull ⊢
      dsimp only at hDetFull ⊢
      simp only [detEval_pure] at hDetFull ⊢
      unfold romVerifyIPA at hDetFull ⊢
      dsimp only at hDetFull ⊢
      have hbad_f : (tr.rPoint.size == 0 || decide (tr.rPoint.size > 62) ||
          decide (2 ^ tr.rPoint.size > (C.ckGens ck).size) ||
          tr.prf.L.size != tr.rPoint.size || tr.prf.R.size != tr.rPoint.size ||
          !C.ipaOps.affineIsOnCurve uIpa || !C.ipaOps.affineIsOnCurve (C.ckH ck) ||
          !C.ipaOps.affineIsOnCurve tr.comm || !C.ipaOps.affineIsOnCurve tr.prf.rSchnorr ||
          !tr.prf.L.all C.ipaOps.affineIsOnCurve || !tr.prf.R.all C.ipaOps.affineIsOnCurve) = false := by
        cases h : (tr.rPoint.size == 0 || decide (tr.rPoint.size > 62) ||
            decide (2 ^ tr.rPoint.size > (C.ckGens ck).size) ||
            tr.prf.L.size != tr.rPoint.size || tr.prf.R.size != tr.rPoint.size ||
            !C.ipaOps.affineIsOnCurve uIpa || !C.ipaOps.affineIsOnCurve (C.ckH ck) ||
            !C.ipaOps.affineIsOnCurve tr.comm || !C.ipaOps.affineIsOnCurve tr.prf.rSchnorr ||
            !tr.prf.L.all C.ipaOps.affineIsOnCurve || !tr.prf.R.all C.ipaOps.affineIsOnCurve) with
        | false => rfl
        | true =>
            simp only [h, ↓reduceIte, withForkLog_pure, detEval_pure, Except.isOk, Except.toBool,
              Bool.false_eq_true, Option.map_none, reduceCtorEq] at hDetFull
      simp only [hbad_f, Bool.false_eq_true, ↓reduceIte, hTrOps.squeezeNonZero_eq,
          ROTranscript.squeezeWith, ROTranscript.ratchet, bind_assoc, pure_bind,
          withForkLog_query_bind, detEval_query_bind]
      rw [← tr.qW_eq, hNotInP]
      dsimp only
      have hInv1 : ∀ q n, Function.update rP.2.2.1 tr.qW (some rP.2.2.2.size) q = some n →
          (rP.2.1.cacheQuery tr.qW ((ω.take j ++ tail).getD rP.2.2.2.size default)) q ≠ none := by
        intro q n hn
        by_cases hqq : q = tr.qW
        · subst hqq; simp [OracleSpec.QueryCache.cacheQuery]
        · simp only [Function.update_of_ne hqq] at hn
          simp [OracleSpec.QueryCache.cacheQuery, hqq, hInvP q n hn]
      set d0 := (ω.take j ++ tail).getD rP.2.2.2.size default
      exact (detEval_birth_pres_and_stay (fun _ d => d) default (ω.take j ++ tail) _
        (rP.2.1.cacheQuery tr.qW d0) (Function.update rP.2.2.1 tr.qW (some rP.2.2.2.size))
        (rP.2.2.2.push d0) hInv1).1 tr.qW rP.2.2.2.size (by simp)
    have hFinal := tr.qW_birth
    rw [hBirth_eq, hsp_j] at hFinal
    exact (Option.some.inj hFinal).symm
  exact (hAtQp j1 tail1 v1 hqp1 hj1 hr1 hs1).trans (hAtQp j2 tail2 v2 hqp2 hj2 hr2 hs2).symm

/-- `SlotUniqueAfterProver` for `stage4SlotU j` on `ipaVerifDet`. -/
lemma ipa_slotUniqueAfterProver_u
    {F Comm Jac CK StdInst RelInst G : Type}
    [FieldModel F] [TranscriptField F] [AddCommGroup G]
    [C : LawfulCommitmentCurve F Comm Jac CK StdInst RelInst G]
    {trOps : ROTranscriptOps F Comm}
    (hTrOps : LawfulROTranscriptOps F Comm C.ipaOps.affineIsOnCurve trOps)
    (side : String) (uIpa : Comm) (ck : CK) {k : Nat} (hk1 : 1 ≤ k)
    (detProver : OracleComp Sha256ROSpec (ROTranscript × Comm × Array F × F × IPAProof Comm F))
    (j : Fin k) :
    SlotUniqueAfterProver detProver
      (ipaVerifDet (C := C) trOps side (some uIpa) ck k)
      (stage4SlotU (ipaDecodeStage4 k hTrOps.modLimbs hTrOps.ofCanonical
        hTrOps.fallbackZero hTrOps.fallbackOne) j) := by
  intro ω j1 j2 tail1 tail2 v1 v2 qp hqp1 hqp2 hj1 hj2 hr1 hs1 hr2 hs2
  have hNotLt : ∀ (a b : Nat) (ta tb : List Digest32)
      (va vb : Stage4View (Array F × F × IPAProof Unit F)),
      qp ≤ a → qp ≤ b → a < ω.length → b < ω.length → a < b →
      runView (ipaProgDet (C := C) trOps side (some uIpa) ck k detProver) (ω.take a ++ ta) = some va →
      stage4SlotU (ipaDecodeStage4 k hTrOps.modLimbs hTrOps.ofCanonical
        hTrOps.fallbackZero hTrOps.fallbackOne) j va = some a →
      runView (ipaProgDet (C := C) trOps side (some uIpa) ck k detProver) (ω.take b ++ tb) = some vb →
      stage4SlotU (ipaDecodeStage4 k hTrOps.modLimbs hTrOps.ofCanonical
        hTrOps.fallbackZero hTrOps.fallbackOne) j vb = some b → False := by
    intro a b ta tb va vb hqa hqb ha hb hab hra hsa hrb hsb
    set tape1 := ω.take a ++ ta
    set tape2 := ω.take b ++ tb
    obtain ⟨tr1⟩ := ipaProgDet_accept_trace hTrOps side uIpa ck hk1 detProver tape1 va hra
    obtain ⟨tr2⟩ := ipaProgDet_accept_trace hTrOps side uIpa ck hk1 detProver tape2 vb hrb
    have hsp1 : tr1.sp.uSlots j = a ∧ listStrictlyInc (tr1.sp.slotsThroughU j) = true := by
      dsimp only [stage4SlotU] at hsa
      rw [tr1.decode_eq] at hsa; dsimp only [Option.bind] at hsa
      by_cases hinc : listStrictlyInc (tr1.sp.slotsThroughU j) = true
      · simp only [hinc, ↓reduceIte, Option.some.injEq] at hsa; exact ⟨hsa, hinc⟩
      · simp only [hinc] at hsa; cases hsa
    have hsp2 : tr2.sp.uSlots j = b := by
      dsimp only [stage4SlotU] at hsb
      rw [tr2.decode_eq] at hsb; dsimp only [Option.bind] at hsb
      by_cases hinc : listStrictlyInc (tr2.sp.slotsThroughU j) = true
      · simp only [hinc, ↓reduceIte, Option.some.injEq] at hsb; exact hsb
      · simp only [hinc] at hsb; cases hsb
    have hP1 : detEval (fun _ d => d) default tape1 detProver ∅ (fun _ => none) #[] =
        detEval (fun _ d => d) default ω detProver ∅ (fun _ => none) #[] :=
      detEval_eq_of_agree_lt_realized (fun _ d => d) default ω tape1 detProver ∅ (fun _ => none) #[] fun i hi => by
        have hi' : i < a := lt_of_lt_of_le hi hqa
        have hiLen : i < (ω.take a).length := by rw [List.length_take_of_le (Nat.le_of_lt ha)]; exact hi'
        rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_append_left hiLen,
          List.getElem?_take_of_lt hi']
    have hP2 : detEval (fun _ d => d) default tape2 detProver ∅ (fun _ => none) #[] =
        detEval (fun _ d => d) default ω detProver ∅ (fun _ => none) #[] :=
      detEval_eq_of_agree_lt_realized (fun _ d => d) default ω tape2 detProver ∅ (fun _ => none) #[] fun i hi => by
        have hi' : i < b := lt_of_lt_of_le hi hqb
        have hiLen : i < (ω.take b).length := by rw [List.length_take_of_le (Nat.le_of_lt hb)]; exact hi'
        rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_append_left hiLen,
          List.getElem?_take_of_lt hi']
    have hagree : ∀ t < a, tape1.getD t default = tape2.getD t default := fun t ht => by
      have ht1 : t < (ω.take a).length := by rw [List.length_take_of_le (Nat.le_of_lt ha)]; exact ht
      have ht2 : t < (ω.take b).length := by rw [List.length_take_of_le (Nat.le_of_lt hb)]; omega
      rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_append_left ht1,
        List.getElem?_append_left ht2, List.getElem?_take_of_lt ht, List.getElem?_take_of_lt (by omega)]
    have hSlotsU : tr1.sp.slotsThroughU j =
        tr1.sp.wSlot :: (List.finRange (j.val + 1)).map (fun i => tr1.sp.uSlots ⟨i.val, by omega⟩) := by
      simp [DecodedStage4.slotsThroughU, DecodedStage4.slotsThroughW, DecodedStage4.slotsThroughAlpha,
        tr1.sp_fields.1, tr1.sp_fields.2.1]
    have hIncU := hsp1.2
    rw [hSlotsU] at hIncU
    have hW_lt : tr1.sp.wSlot < a := by
      have h0 := listStrictlyInc_getElem_lt _ hIncU (i := 0) (j := j.val + 1) (by simp) (by simp) (by omega)
      simp only [List.getElem_cons_zero, List.getElem_cons_succ, List.getElem_map,
        List.getElem_finRange, Fin.val_cast, Fin.eta] at h0
      rw [hsp1.1] at h0; exact h0
    have hU_lt : ∀ i (hi : i < j.val), tr1.sp.uSlots ⟨i, by omega⟩ < a := fun i hi => by
      have h0 := listStrictlyInc_getElem_lt _ hIncU (i := i + 1) (j := j.val + 1) (by simp; omega) (by simp) (by omega)
      simp only [List.getElem_cons_succ, List.getElem_map, List.getElem_finRange,
        Fin.val_cast, Fin.eta] at h0
      rw [hsp1.1] at h0; exact h0
    obtain ⟨_, _, _, _, hprf_eq, hseedW_eq, hSeeds_eq, usIdx, cIdx, bIdx, rIdx, w0,
        hNotIdx, hInvIdx, _, _, hB1Idx, hB2Idx, _⟩ :=
      IPAAux.detEval_ipa_agree_through_rounds hk1 tr1 tr2 hP1 hP2 a hqa hagree
        (tr1.qU j) (tr1.qU_not_exp j) (hsp1.1 ▸ tr1.qU_birth j) hW_lt j.val (Nat.le_of_lt j.isLt) hU_lt
    -- `tr2.qU j = tr1.qU j`
    have hqU_eq2 : tr2.qU j = tr1.qU j := by
      rw [tr2.qU_eq j, tr1.qU_eq j]
      have hps : (if hj0 : j.val = 0 then tr2.seedW else tr2.seedU ⟨j.val - 1, by omega⟩) =
          (if hj0 : j.val = 0 then tr1.seedW else tr1.seedU ⟨j.val - 1, by omega⟩) := by
        split_ifs with hj0
        · exact hseedW_eq
        · exact hSeeds_eq (j.val - 1) (by omega)
      have hLel : tr2.prf.L[j.val]'(tr2.L_size.symm ▸ j.isLt) = tr1.prf.L[j.val]'(tr1.L_size.symm ▸ j.isLt) := by
        simp [hprf_eq]
      have hRel : tr2.prf.R[j.val]'(tr2.R_size.symm ▸ j.isLt) = tr1.prf.R[j.val]'(tr1.R_size.symm ▸ j.isLt) := by
        simp [hprf_eq]
      rw [hps, hLel, hRel]
    -- On both `tape1` and `tape2`, round `j`'s VERY FIRST query is `tr1.qU j` with `cIdx (tr1.qU j) = none`!
    have hBirth_at : ∀ (tp : List Digest32) (hBtp :
        (detEval (fun _ d => d) default tp
          (ipaProgDet (C := C) trOps side (some uIpa) ck k detProver) ∅ (fun _ => none) #[]).2.2.1 =
        (detEval (fun _ d => d) default tp
          (romReplayIPARounds trOps side tr1.prf.L tr1.prf.R j.val
            ⟨transcriptRatchetDomainTag.toUTF8 ++
              (if h0 : j.val = 0 then tr1.seedW else tr1.seedU ⟨j.val - 1, by omega⟩).toByteArray⟩ usIdx >>=
            IPAAux.ipaPostRounds (C := C) trOps side uIpa ck tr1.comm tr1.rPoint tr1.vEval tr1.prf w0)
          cIdx bIdx rIdx).2.2.1),
        (detEval (fun _ d => d) default tp
          (ipaProgDet (C := C) trOps side (some uIpa) ck k detProver) ∅ (fun _ => none) #[]).2.2.1 (tr1.qU j) =
          some rIdx.size := by
      intro tp hBtp
      rw [hBtp]
      have hjL : j.val < tr1.prf.L.size := by rw [tr1.L_size]; exact j.isLt
      have hjR : j.val < tr1.prf.R.size := by rw [tr1.R_size]; exact j.isLt
      conv_lhs => unfold romReplayIPARounds
      simp only [hjL, hjR, ↓reduceDIte, hTrOps.squeezeNonZero_eq, ROTranscript.squeezeWith,
        ROTranscript.ratchet, bind_assoc, pure_bind, detEval_query_bind]
      rw [← tr1.qU_eq j, hNotIdx]
      dsimp only
      have hInv1 : ∀ q n, Function.update bIdx (tr1.qU j) (some rIdx.size) q = some n →
          (cIdx.cacheQuery (tr1.qU j) (tp.getD rIdx.size default)) q ≠ none := fun q n hn => by
        by_cases hqq : q = tr1.qU j
        · subst hqq; simp [OracleSpec.QueryCache.cacheQuery]
        · simp only [Function.update_of_ne hqq] at hn
          simp [OracleSpec.QueryCache.cacheQuery, hqq, (hInvIdx q n hn).2]
      exact (detEval_birth_pres_and_stay (fun _ d => d) default tp _
        (cIdx.cacheQuery (tr1.qU j) (tp.getD rIdx.size default))
        (Function.update bIdx (tr1.qU j) (some rIdx.size))
        (rIdx.push (tp.getD rIdx.size default)) hInv1).1 (tr1.qU j) rIdx.size (by simp)
    have h1 := (tr1.qU_birth j).symm.trans (hBirth_at tape1 hB1Idx)
    have h2 := (hqU_eq2 ▸ tr2.qU_birth j).symm.trans (hBirth_at tape2 hB2Idx)
    have ha_eq : a = rIdx.size := hsp1.1 ▸ Option.some.inj h1
    have hb_eq : b = rIdx.size := hsp2 ▸ Option.some.inj h2
    omega
  rcases lt_trichotomy j1 j2 with hlt | heq | hgt
  · exact False.elim (hNotLt j1 j2 tail1 tail2 v1 v2 hqp1 hqp2 hj1 hj2 hlt hr1 hs1 hr2 hs2)
  · exact heq
  · exact False.elim (hNotLt j2 j1 tail2 tail1 v2 v1 hqp2 hqp1 hj2 hj1 hgt hr2 hs2 hr1 hs1)

/-- `SlotUniqueAfterProver` for `stage4SlotC` on `ipaVerifDet`. -/
lemma ipa_slotUniqueAfterProver_c
    {F Comm Jac CK StdInst RelInst G : Type}
    [FieldModel F] [TranscriptField F] [AddCommGroup G]
    [C : LawfulCommitmentCurve F Comm Jac CK StdInst RelInst G]
    {trOps : ROTranscriptOps F Comm}
    (hTrOps : LawfulROTranscriptOps F Comm C.ipaOps.affineIsOnCurve trOps)
    (side : String) (uIpa : Comm) (ck : CK) {k : Nat} (hk1 : 1 ≤ k)
    (detProver : OracleComp Sha256ROSpec (ROTranscript × Comm × Array F × F × IPAProof Comm F)) :
    SlotUniqueAfterProver detProver
      (ipaVerifDet (C := C) trOps side (some uIpa) ck k)
      (stage4SlotC (ipaDecodeStage4 k hTrOps.modLimbs hTrOps.ofCanonical
        hTrOps.fallbackZero hTrOps.fallbackOne)) := by
  intro ω j1 j2 tail1 tail2 v1 v2 qp hqp1 hqp2 hj1 hj2 hr1 hs1 hr2 hs2
  have hNotLt : ∀ (a b : Nat) (ta tb : List Digest32)
      (va vb : Stage4View (Array F × F × IPAProof Unit F)),
      qp ≤ a → qp ≤ b → a < ω.length → b < ω.length → a < b →
      runView (ipaProgDet (C := C) trOps side (some uIpa) ck k detProver) (ω.take a ++ ta) = some va →
      stage4SlotC (ipaDecodeStage4 k hTrOps.modLimbs hTrOps.ofCanonical
        hTrOps.fallbackZero hTrOps.fallbackOne) va = some a →
      runView (ipaProgDet (C := C) trOps side (some uIpa) ck k detProver) (ω.take b ++ tb) = some vb →
      stage4SlotC (ipaDecodeStage4 k hTrOps.modLimbs hTrOps.ofCanonical
        hTrOps.fallbackZero hTrOps.fallbackOne) vb = some b → False := by
    intro a b ta tb va vb hqa hqb ha hb hab hra hsa hrb hsb
    set tape1 := ω.take a ++ ta
    set tape2 := ω.take b ++ tb
    obtain ⟨tr1⟩ := ipaProgDet_accept_trace hTrOps side uIpa ck hk1 detProver tape1 va hra
    obtain ⟨tr2⟩ := ipaProgDet_accept_trace hTrOps side uIpa ck hk1 detProver tape2 vb hrb
    have hsp1 : tr1.sp.cSlot = a ∧ listStrictlyInc tr1.sp.slotsThroughC = true := by
      dsimp only [stage4SlotC] at hsa
      rw [tr1.decode_eq] at hsa; dsimp only [Option.bind] at hsa
      by_cases hinc : listStrictlyInc tr1.sp.slotsThroughC = true
      · simp only [hinc, ↓reduceIte, Option.some.injEq] at hsa; exact ⟨hsa, hinc⟩
      · simp only [hinc] at hsa; cases hsa
    have hsp2 : tr2.sp.cSlot = b := by
      dsimp only [stage4SlotC] at hsb
      rw [tr2.decode_eq] at hsb; dsimp only [Option.bind] at hsb
      by_cases hinc : listStrictlyInc tr2.sp.slotsThroughC = true
      · simp only [hinc, ↓reduceIte, Option.some.injEq] at hsb; exact hsb
      · simp only [hinc] at hsb; cases hsb
    have hP1 : detEval (fun _ d => d) default tape1 detProver ∅ (fun _ => none) #[] =
        detEval (fun _ d => d) default ω detProver ∅ (fun _ => none) #[] :=
      detEval_eq_of_agree_lt_realized (fun _ d => d) default ω tape1 detProver ∅ (fun _ => none) #[] fun i hi => by
        have hi' : i < a := lt_of_lt_of_le hi hqa
        have hiLen : i < (ω.take a).length := by rw [List.length_take_of_le (Nat.le_of_lt ha)]; exact hi'
        rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_append_left hiLen,
          List.getElem?_take_of_lt hi']
    have hP2 : detEval (fun _ d => d) default tape2 detProver ∅ (fun _ => none) #[] =
        detEval (fun _ d => d) default ω detProver ∅ (fun _ => none) #[] :=
      detEval_eq_of_agree_lt_realized (fun _ d => d) default ω tape2 detProver ∅ (fun _ => none) #[] fun i hi => by
        have hi' : i < b := lt_of_lt_of_le hi hqb
        have hiLen : i < (ω.take b).length := by rw [List.length_take_of_le (Nat.le_of_lt hb)]; exact hi'
        rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_append_left hiLen,
          List.getElem?_take_of_lt hi']
    have hagree : ∀ t < a, tape1.getD t default = tape2.getD t default := fun t ht => by
      have ht1 : t < (ω.take a).length := by rw [List.length_take_of_le (Nat.le_of_lt ha)]; exact ht
      have ht2 : t < (ω.take b).length := by rw [List.length_take_of_le (Nat.le_of_lt hb)]; omega
      rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_append_left ht1,
        List.getElem?_append_left ht2, List.getElem?_take_of_lt ht, List.getElem?_take_of_lt (by omega)]
    have hSlotsC : tr1.sp.slotsThroughC =
        tr1.sp.wSlot :: (List.finRange k).map tr1.sp.uSlots ++ [tr1.sp.cSlot] := by
      simp [DecodedStage4.slotsThroughC, DecodedStage4.slotsThroughW, DecodedStage4.slotsThroughAlpha,
        tr1.sp_fields.1, tr1.sp_fields.2.1]
    have hIncC := hsp1.2
    rw [hSlotsC] at hIncC
    have hW_lt : tr1.sp.wSlot < a := by
      rw [← hsp1.1]
      have h0 := listStrictlyInc_getElem_lt _ hIncC (i := 0) (j := k + 1) (by simp) (by simp) (by omega)
      have hGetEnd : (tr1.sp.wSlot :: (List.finRange k).map tr1.sp.uSlots ++ [tr1.sp.cSlot])[k + 1]'(by simp) =
          tr1.sp.cSlot := by
        simp [List.getElem_append_right]
      simpa [hGetEnd] using h0
    have hU_lt : ∀ i (hi : i < k), tr1.sp.uSlots ⟨i, hi⟩ < a := fun i hi => by
      rw [← hsp1.1]
      have h0 := listStrictlyInc_getElem_lt _ hIncC (i := i + 1) (j := k + 1) (by simp; omega) (by simp) (by omega)
      have hGetI : (tr1.sp.wSlot :: (List.finRange k).map tr1.sp.uSlots ++ [tr1.sp.cSlot])[i + 1]'(by simp; omega) =
          tr1.sp.uSlots ⟨i, hi⟩ := by
        simp [List.getElem_append_left (by simp; omega : i < ((List.finRange k).map tr1.sp.uSlots).length)]
      have hGetEnd : (tr1.sp.wSlot :: (List.finRange k).map tr1.sp.uSlots ++ [tr1.sp.cSlot])[k + 1]'(by simp) =
          tr1.sp.cSlot := by
        simp [List.getElem_append_right]
      rw [hGetI, hGetEnd] at h0; exact h0
    obtain ⟨_, _, _, _, hprf_eq, _, hSeeds_eq, usIdx, cIdx, bIdx, rIdx, w0,
        hNotIdx, hInvIdx, _, _, hB1Idx, hB2Idx, _⟩ :=
      IPAAux.detEval_ipa_agree_through_rounds hk1 tr1 tr2 hP1 hP2 a hqa hagree
        tr1.qC tr1.qC_not_exp (hsp1.1 ▸ tr1.qC_birth) hW_lt k le_rfl hU_lt
    have hqC_eq2 : tr2.qC = tr1.qC := by
      rw [tr2.qC_eq hk1, tr1.qC_eq hk1, hSeeds_eq (k - 1) (by omega), hprf_eq]
    -- At `idx = k`, `romReplayIPARounds` terminates immediately and step C's first query is `tr1.qC`!
    have hBirth_at : ∀ (tp : List Digest32) (hBtp :
        (detEval (fun _ d => d) default tp
          (ipaProgDet (C := C) trOps side (some uIpa) ck k detProver) ∅ (fun _ => none) #[]).2.2.1 =
        (detEval (fun _ d => d) default tp
          (romReplayIPARounds trOps side tr1.prf.L tr1.prf.R k
            ⟨transcriptRatchetDomainTag.toUTF8 ++
              (if h0 : k = 0 then tr1.seedW else tr1.seedU ⟨k - 1, by omega⟩).toByteArray⟩ usIdx >>=
            IPAAux.ipaPostRounds (C := C) trOps side uIpa ck tr1.comm tr1.rPoint tr1.vEval tr1.prf w0)
          cIdx bIdx rIdx).2.2.1),
        (detEval (fun _ d => d) default tp
          (ipaProgDet (C := C) trOps side (some uIpa) ck k detProver) ∅ (fun _ => none) #[]).2.2.1 tr1.qC =
          some rIdx.size := by
      intro tp hBtp
      rw [hBtp]
      have hnotL : ¬ (k < tr1.prf.L.size) := by rw [tr1.L_size]; omega
      have hk0 : k ≠ 0 := by omega
      conv_lhs => unfold romReplayIPARounds
      simp only [hnotL, ↓reduceDIte, hk0, pure_bind, IPAAux.ipaPostRounds, hTrOps.squeeze_eq,
        ROTranscript.squeezeWith, ROTranscript.ratchet, bind_assoc, detEval_query_bind]
      rw [← tr1.qC_eq hk1, hNotIdx]
      dsimp only
      have hInv1 : ∀ q n, Function.update bIdx tr1.qC (some rIdx.size) q = some n →
          (cIdx.cacheQuery tr1.qC (tp.getD rIdx.size default)) q ≠ none := fun q n hn => by
        by_cases hqq : q = tr1.qC
        · subst hqq; simp [OracleSpec.QueryCache.cacheQuery]
        · simp only [Function.update_of_ne hqq] at hn
          simp [OracleSpec.QueryCache.cacheQuery, hqq, (hInvIdx q n hn).2]
      exact (detEval_birth_pres_and_stay (fun _ d => d) default tp _
        (cIdx.cacheQuery tr1.qC (tp.getD rIdx.size default))
        (Function.update bIdx tr1.qC (some rIdx.size))
        (rIdx.push (tp.getD rIdx.size default)) hInv1).1 tr1.qC rIdx.size (by simp)
    have h1 := tr1.qC_birth.symm.trans (hBirth_at tape1 hB1Idx)
    have h2 := (hqC_eq2 ▸ tr2.qC_birth).symm.trans (hBirth_at tape2 hB2Idx)
    have ha_eq : a = rIdx.size := hsp1.1 ▸ Option.some.inj h1
    have hb_eq : b = rIdx.size := hsp2 ▸ Option.some.inj h2
    omega
  rcases lt_trichotomy j1 j2 with hlt | heq | hgt
  · exact False.elim (hNotLt j1 j2 tail1 tail2 v1 v2 hqp1 hqp2 hj1 hj2 hlt hr1 hs1 hr2 hs2)
  · exact heq
  · exact False.elim (hNotLt j2 j1 tail2 tail1 v2 v1 hqp2 hqp1 hj2 hj1 hgt hr2 hs2 hr1 hs1)

/-- Backward ratchet-chain `KeyMultiplicityBound` for `stage4OkC` on `ipaProgDet`. -/
lemma ipa_keyMultiplicityBound_c
    {F Comm Jac CK StdInst RelInst G : Type}
    [FieldModel F] [TranscriptField F] [AddCommGroup G]
    [C : LawfulCommitmentCurve F Comm Jac CK StdInst RelInst G]
    {trOps : ROTranscriptOps F Comm}
    (hTrOps : LawfulROTranscriptOps F Comm C.ipaOps.affineIsOnCurve trOps)
    (side : String) (uIpa : Comm) (ck : CK) {k : Nat} (hk1 : 1 ≤ k)
    (detProver : OracleComp Sha256ROSpec (ROTranscript × Comm × Array F × F × IPAProof Comm F)) :
    KeyMultiplicityBound (ipaProgDet (C := C) trOps side (some uIpa) ck k detProver)
      (fun ch v => stage4OkC (ipaDecodeStage4 k hTrOps.modLimbs hTrOps.ofCanonical
        hTrOps.fallbackZero hTrOps.fallbackOne) (ch.getLastD 0) ch v)
      (fun ch => ch.getLastD 0) (fun pref => 2 ^ listDupCount pref) := by
  refine keyMultiplicityBound_of_backwardRatchetChain _ _ k fun ω ch v hrun hok => ?_
  obtain ⟨tr⟩ := ipaProgDet_accept_trace hTrOps side uIpa ck hk1 detProver ω v hrun
  dsimp only [stage4OkC] at hok
  rw [tr.decode_eq] at hok
  simp only [Bool.and_eq_true, beq_iff_eq] at hok
  obtain ⟨⟨_, hInc⟩, hChEq⟩ := hok
  subst hChEq
  have hSlotsEq : tr.sp.slotsThroughC = tr.sp.chainThroughC := by
    simp [DecodedStage4.slotsThroughC, DecodedStage4.slotsThroughW, DecodedStage4.slotsThroughAlpha,
      DecodedStage4.chainThroughC, tr.sp_fields.1, tr.sp_fields.2.1]
  rw [hSlotsEq] at hInc
  have hLen : tr.sp.chainThroughC.length = k + 2 := by
    simp [DecodedStage4.chainThroughC]
  have hGet : ∀ (i : Nat) (hi : i < k + 2),
      tr.sp.chainThroughC[i]'(hLen.symm ▸ hi) =
        if h0 : i = 0 then tr.sp.wSlot
        else if hk' : i ≤ k then tr.sp.uSlots ⟨i - 1, by omega⟩
        else tr.sp.cSlot := by
    intro i hi
    dsimp only [DecodedStage4.chainThroughC]
    cases i with
    | zero => simp
    | succ i' =>
        simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceDIte, List.cons_append,
          List.getElem_cons_succ]
        by_cases htk : i' + 1 ≤ k
        · rw [dite_eq_left htk, List.getElem_append_left (by simp; omega)]
          simp
        · rw [dite_eq_right htk, List.getElem_append_right (by simp; omega)]
          have hi' : i' = k := by omega
          simp [hi']
  let qs : Fin (k + 2) → ByteArray := fun i =>
    if h0 : i.val = 0 then tr.qW
    else if hk' : i.val ≤ k then tr.qU ⟨i.val - 1, by omega⟩
    else tr.qC
  refine ⟨hLen, fun i hi => listStrictlyInc_getElem_lt _ hInc (i := i) (j := i + 1) (by omega) hi (by omega), qs, ?_, ?_⟩
  · intro i
    rw [hGet i.val i.isLt]
    dsimp only [qs]
    split_ifs with h0 hk'
    · exact tr.qW_birth
    · exact tr.qU_birth ⟨i.val - 1, by omega⟩
    · exact tr.qC_birth
  · intro i hi
    rw [hGet i (by omega)]
    dsimp only [qs]
    simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceDIte, Nat.add_sub_cancel]
    by_cases hk' : i + 1 ≤ k
    · rw [dite_eq_left hk']
      rw [tr.qU_ratchetSeed ⟨i, by omega⟩]
      by_cases h0 : i = 0
      · rw [dite_eq_left h0, dite_eq_left h0, tr.seedW_eq]
      · rw [dite_eq_right h0, dite_eq_right h0, dite_eq_left (by omega : i ≤ k), tr.seedU_eq]
    · rw [dite_eq_right hk', tr.qC_ratchetSeed hk1]
      have hik : i = k := by omega
      subst i
      have hk0 : k ≠ 0 := by omega
      rw [dite_eq_right hk0, dite_eq_left le_rfl, tr.seedU_eq]

/-- Backward ratchet-chain `KeyMultiplicityBound` for `stage4OkU j` on `ipaProgDet`. -/
lemma ipa_keyMultiplicityBound_u
    {F Comm Jac CK StdInst RelInst G : Type}
    [FieldModel F] [TranscriptField F] [AddCommGroup G]
    [C : LawfulCommitmentCurve F Comm Jac CK StdInst RelInst G]
    {trOps : ROTranscriptOps F Comm}
    (hTrOps : LawfulROTranscriptOps F Comm C.ipaOps.affineIsOnCurve trOps)
    (side : String) (uIpa : Comm) (ck : CK) {k : Nat} (hk1 : 1 ≤ k)
    (detProver : OracleComp Sha256ROSpec (ROTranscript × Comm × Array F × F × IPAProof Comm F))
    (j : Fin k) :
    KeyMultiplicityBound (ipaProgDet (C := C) trOps side (some uIpa) ck k detProver)
      (fun ch v => stage4OkU (ipaDecodeStage4 k hTrOps.modLimbs hTrOps.ofCanonical
        hTrOps.fallbackZero hTrOps.fallbackOne) j (ch.getLastD 0) ch v)
      (fun ch => ch.getLastD 0) (fun pref => 2 ^ listDupCount pref) := by
  refine keyMultiplicityBound_of_backwardRatchetChain _ _ j.val fun ω ch v hrun hok => ?_
  obtain ⟨tr⟩ := ipaProgDet_accept_trace hTrOps side uIpa ck hk1 detProver ω v hrun
  dsimp only [stage4OkU] at hok
  rw [tr.decode_eq] at hok
  simp only [Bool.and_eq_true, beq_iff_eq] at hok
  obtain ⟨⟨_, hInc⟩, hChEq⟩ := hok
  subst hChEq
  have hSlotsEq : tr.sp.slotsThroughU j = tr.sp.chainThroughU j := by
    simp [DecodedStage4.slotsThroughU, DecodedStage4.slotsThroughW, DecodedStage4.slotsThroughAlpha,
      DecodedStage4.chainThroughU, tr.sp_fields.1, tr.sp_fields.2.1]
  rw [hSlotsEq] at hInc
  have hLen : (tr.sp.chainThroughU j).length = j.val + 2 := by
    simp [DecodedStage4.chainThroughU]
  have hGet : ∀ (i : Nat) (hi : i < j.val + 2),
      (tr.sp.chainThroughU j)[i]'(hLen.symm ▸ hi) =
        if h0 : i = 0 then tr.sp.wSlot
        else tr.sp.uSlots ⟨i - 1, by omega⟩ := by
    intro i hi
    cases i with
    | zero => simp [DecodedStage4.chainThroughU]
    | succ i' => simp [DecodedStage4.chainThroughU]
  let qs : Fin (j.val + 2) → ByteArray := fun i =>
    if h0 : i.val = 0 then tr.qW
    else tr.qU ⟨i.val - 1, by omega⟩
  refine ⟨hLen, fun i hi => listStrictlyInc_getElem_lt _ hInc (i := i) (j := i + 1) (by omega) hi (by omega), qs, ?_, ?_⟩
  · intro i
    rw [hGet i.val i.isLt]
    dsimp only [qs]
    split_ifs with h0
    · exact tr.qW_birth
    · exact tr.qU_birth ⟨i.val - 1, by omega⟩
  · intro i hi
    rw [hGet i (by omega)]
    dsimp only [qs]
    simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceDIte, Nat.add_sub_cancel]
    rw [tr.qU_ratchetSeed ⟨i, by omega⟩]
    by_cases h0 : i = 0
    · rw [dite_eq_left h0, dite_eq_left h0, tr.seedW_eq]
    · rw [dite_eq_right h0, dite_eq_right h0, tr.seedU_eq]

/-- Convenience corollary for `Stage4TraceHyp`: any accepting `ipaProgDet` run decodes cleanly
with valid slot bounds and non-zero challenges. -/
lemma ipa_decode_some_of_accept
    {F Comm Jac CK StdInst RelInst G : Type}
    [FieldModel F] [TranscriptField F] [AddCommGroup G]
    [C : LawfulCommitmentCurve F Comm Jac CK StdInst RelInst G]
    {trOps : ROTranscriptOps F Comm}
    (hTrOps : LawfulROTranscriptOps F Comm C.ipaOps.affineIsOnCurve trOps)
    (side : String) (uIpa : Comm) (ck : CK) {k : Nat} (hk1 : 1 ≤ k)
    (detProver : OracleComp Sha256ROSpec (ROTranscript × Comm × Array F × F × IPAProof Comm F))
    (ω : List Digest32) (v : Stage4View (Array F × F × IPAProof Unit F))
    (hRun : runView (ipaProgDet (C := C) trOps side (some uIpa) ck k detProver) ω = some v) :
    ∃ sp : DecodedStage4 F k,
      ipaDecodeStage4 k hTrOps.modLimbs hTrOps.ofCanonical hTrOps.fallbackZero hTrOps.fallbackOne v = some sp ∧
      sp.rU.size = k ∧
      sp.wSlot < v.2.2.length ∧ (∀ j : Fin k, sp.uSlots j < v.2.2.length) ∧ sp.cSlot < v.2.2.length ∧
      sp.w ≠ 0 ∧ (∀ j : Fin k, sp.us j ≠ 0) ∧
      ((ratchetTrackEval ["ipa_u_scale"] ω
        (ipaProgDet (C := C) trOps side (some uIpa) ck k detProver) {}).2.forbHit = false →
        listStrictlyInc sp.slotsThroughC = true) := by
  obtain ⟨tr⟩ := ipaProgDet_accept_trace hTrOps side uIpa ck hk1 detProver ω v hRun
  exact ⟨tr.sp, tr.decode_eq, tr.sp_fields.2.2.2.1 ▸ tr.rPoint_size, tr.wSlot_lt, tr.uSlots_lt,
    tr.cSlot_lt, tr.w_ne, tr.us_ne,
    ipa_slotsThroughC_strictlyInc_of_not_forbHit hk1 tr⟩

/-- Convenience corollary for `Stage4TraceHyp`: on any accepting `ipaProgDet` run, `runPrefix (ω.take s)`
at `s = wSlot`, `uSlots j`, or `cSlot` pauses at a non-expand query. -/
lemma ipa_runPrefix_not_expand_of_accept
    {F Comm Jac CK StdInst RelInst G : Type}
    [FieldModel F] [TranscriptField F] [AddCommGroup G]
    [C : LawfulCommitmentCurve F Comm Jac CK StdInst RelInst G]
    {trOps : ROTranscriptOps F Comm}
    (hTrOps : LawfulROTranscriptOps F Comm C.ipaOps.affineIsOnCurve trOps)
    (side : String) (uIpa : Comm) (ck : CK) {k : Nat} (hk1 : 1 ≤ k)
    (detProver : OracleComp Sha256ROSpec (ROTranscript × Comm × Array F × F × IPAProof Comm F))
    (ω : List Digest32) (v : Stage4View (Array F × F × IPAProof Unit F))
    (hRun : runView (ipaProgDet (C := C) trOps side (some uIpa) ck k detProver) ω = some v)
    (sp : DecodedStage4 F k)
    (hDec : ipaDecodeStage4 k hTrOps.modLimbs hTrOps.ofCanonical hTrOps.fallbackZero hTrOps.fallbackOne v = some sp) :
    let progDet := ipaProgDet (C := C) trOps side (some uIpa) ck k detProver
    (sp.wSlot < ω.length → ∃ q k' c' b' r',
      runPrefix (ω.take sp.wSlot) progDet ∅ (fun _ => none) #[] = Sum.inr ⟨q, k', c', b', r'⟩ ∧
      !isExpandQuery q = true) ∧
    (∀ j : Fin k, sp.uSlots j < ω.length → ∃ q k' c' b' r',
      runPrefix (ω.take (sp.uSlots j)) progDet ∅ (fun _ => none) #[] = Sum.inr ⟨q, k', c', b', r'⟩ ∧
      !isExpandQuery q = true) ∧
    (sp.cSlot < ω.length → ∃ q k' c' b' r',
      runPrefix (ω.take sp.cSlot) progDet ∅ (fun _ => none) #[] = Sum.inr ⟨q, k', c', b', r'⟩ ∧
      !isExpandQuery q = true) := by
  obtain ⟨tr⟩ := ipaProgDet_accept_trace hTrOps side uIpa ck hk1 detProver ω v hRun
  have hspEq : sp = tr.sp := Option.some.inj (hDec.symm.trans tr.decode_eq)
  subst hspEq
  refine ⟨fun hlt => ?_, fun j hlt => ?_, fun hlt => ?_⟩
  · obtain ⟨k', c', b', r', hrun⟩ := ipa_runPrefix_query_eq_of_birth _ ω tr.qW tr.sp.wSlot hlt tr.qW_birth
    exact ⟨tr.qW, k', c', b', r', hrun, tr.qW_not_exp⟩
  · obtain ⟨k', c', b', r', hrun⟩ := ipa_runPrefix_query_eq_of_birth _ ω (tr.qU j) (tr.sp.uSlots j) hlt (tr.qU_birth j)
    exact ⟨tr.qU j, k', c', b', r', hrun, tr.qU_not_exp j⟩
  · obtain ⟨k', c', b', r', hrun⟩ := ipa_runPrefix_query_eq_of_birth _ ω tr.qC tr.sp.cSlot hlt tr.qC_birth
    exact ⟨tr.qC, k', c', b', r', hrun, tr.qC_not_exp⟩

namespace IPAAux

/-- Variable-length descending backward ratchet chain that stops iff `nextDigest x = none`. -/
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

lemma detEval_romReplayIPARounds_decided
    {F Affine : Type} [FieldModel F]
    {isOn : Affine → Bool} {trOps : ROTranscriptOps F Affine}
    (hTrOps : LawfulROTranscriptOps F Affine isOn trOps)
    (side : String) (ls rs : Array Affine) (tape : List Digest32) :
    ∀ (m j : Nat) (_hm : ls.size - j = m) (_hLR : ls.size = rs.size)
      (tr : ROTranscript) (usIn : Array F)
      (c0 : Sha256ROSpec.QueryCache) (b0 : ByteArray → Option Nat) (r0 : Array Digest32)
      (usOut : Array F) (trOut : ROTranscript),
        let res := detEval (fun _ d => d) default tape (romReplayIPARounds trOps side ls rs j tr usIn) c0 b0 r0
        res.1 = .ok (usOut, trOut) →
        ∃ seeds : Fin m → Digest32,
          (trOut = if hm0 : m = 0 then tr
            else ⟨transcriptRatchetDomainTag.toUTF8 ++ (seeds ⟨m - 1, by omega⟩).toByteArray⟩) ∧
          (∀ r : Fin m,
            let prevTr := if _hr0 : r.val = 0 then tr
              else ⟨transcriptRatchetDomainTag.toUTF8 ++ (seeds ⟨r.val - 1, by omega⟩).toByteArray⟩
            let qR := (trOps.absorbPoint (trOps.absorbPoint prevTr "ipa_L" (ls[j + r.val]'(by omega)))
              "ipa_R" (rs[j + r.val]'(by omega))).buf ++ encodeFramedHeaderBytes transcriptTagRatchet "ipa_round"
            res.2.1 qR = some (seeds r) ∧
            ipaSeedDecidedProp hTrOps.modLimbs true res.2.1 (seeds r))
  | 0, j, hm, _, tr, usIn, c0, b0, r0, usOut, trOut, hOk => by
      unfold romReplayIPARounds at hOk
      have hnot : ¬ (j < ls.size) := by omega
      simp only [hnot, ↓reduceDIte, detEval_pure, Except.ok.injEq, Prod.mk.injEq] at hOk
      exact ⟨fun r => Fin.elim0 r, by simp [hOk.2], fun r => Fin.elim0 r⟩
  | m + 1, j, hm, hLR, tr, usIn, c0, b0, r0, usOut, trOut, hOk => by
      have hjL : j < ls.size := by omega
      have hjR : j < rs.size := by omega
      have hUnf : romReplayIPARounds trOps side ls rs j tr usIn =
          (ROTranscript.squeezeWith hTrOps.modLimbs hTrOps.ofCanonical hTrOps.fallbackOne true
            (trOps.absorbPoint (trOps.absorbPoint tr "ipa_L" ls[j]) "ipa_R" rs[j]) "ipa_round" >>=
            fun p => if p.1 == 0 then pure (Except.error s!"{side}.IPA.verify: squeezed zero challenge")
              else romReplayIPARounds trOps side ls rs (j + 1) p.2 (usIn.push p.1)) := by
        conv_lhs => unfold romReplayIPARounds
        simp only [hjL, hjR, ↓reduceDIte, hTrOps.squeezeNonZero_eq]
      set tr2 := trOps.absorbPoint (trOps.absorbPoint tr "ipa_L" ls[j]) "ipa_R" rs[j]
      set sq := ROTranscript.squeezeWith hTrOps.modLimbs hTrOps.ofCanonical hTrOps.fallbackOne true tr2 "ipa_round"
      set r1 := detEval (fun _ d => d) default tape sq c0 b0 r0
      obtain ⟨s0, hs0_c, hs0_tr⟩ := detEval_squeezeWith_seed hTrOps.modLimbs hTrOps.ofCanonical
        hTrOps.fallbackOne true tr2 "ipa_round" tape c0 b0 r0
      have hDec0 := detEval_squeezeWith_decided hTrOps.modLimbs hTrOps.ofCanonical hTrOps.fallbackOne true
        tr2 "ipa_round" tape c0 b0 r0 s0 hs0_c
      have hs0_tr' : r1.1.2 = ⟨transcriptRatchetDomainTag.toUTF8 ++ s0.toByteArray⟩ := hs0_tr
      have hs0_c' : r1.2.1 ((trOps.absorbPoint (trOps.absorbPoint tr "ipa_L" ls[j])
          "ipa_R" rs[j]).buf ++ encodeFramedHeaderBytes transcriptTagRatchet "ipa_round") = some s0 := hs0_c
      rw [hUnf, detEval_bind] at hOk
      by_cases hu0 : (r1.1.1 == 0) = true
      · change (detEval (fun _ d => d) default tape
            (if r1.1.1 == 0 then pure (Except.error s!"{side}.IPA.verify: squeezed zero challenge")
              else romReplayIPARounds trOps side ls rs (j + 1) r1.1.2 (usIn.push r1.1.1))
            r1.2.1 r1.2.2.1 r1.2.2.2).1 = .ok (usOut, trOut) at hOk
        simp [hu0, detEval_pure] at hOk
      · have hu0_f : (r1.1.1 == 0) = false := Bool.eq_false_iff.mpr hu0
        have hOk2 : (detEval (fun _ d => d) default tape
            (romReplayIPARounds trOps side ls rs (j + 1)
              ⟨transcriptRatchetDomainTag.toUTF8 ++ s0.toByteArray⟩ (usIn.push r1.1.1))
            r1.2.1 r1.2.2.1 r1.2.2.2).1 = .ok (usOut, trOut) := by
          change (detEval (fun _ d => d) default tape
              (if r1.1.1 == 0 then pure (Except.error s!"{side}.IPA.verify: squeezed zero challenge")
                else romReplayIPARounds trOps side ls rs (j + 1) r1.1.2 (usIn.push r1.1.1))
              r1.2.1 r1.2.2.1 r1.2.2.2).1 = .ok (usOut, trOut) at hOk
          simpa only [hu0_f, Bool.false_eq_true, ↓reduceIte, hs0_tr'] using hOk
        obtain ⟨seedsRest, hTrRest, hRest⟩ := detEval_romReplayIPARounds_decided hTrOps side ls rs tape
          m (j + 1) (by omega) hLR ⟨transcriptRatchetDomainTag.toUTF8 ++ s0.toByteArray⟩
          (usIn.push r1.1.1) r1.2.1 r1.2.2.1 r1.2.2.2 usOut trOut hOk2
        let seeds : Fin (m + 1) → Digest32 := Fin.cons s0 seedsRest
        have hResC : (detEval (fun _ d => d) default tape (romReplayIPARounds trOps side ls rs j tr usIn) c0 b0 r0).2.1 =
            (detEval (fun _ d => d) default tape
              (romReplayIPARounds trOps side ls rs (j + 1)
                ⟨transcriptRatchetDomainTag.toUTF8 ++ s0.toByteArray⟩ (usIn.push r1.1.1))
              r1.2.1 r1.2.2.1 r1.2.2.2).2.1 := by
          rw [hUnf, detEval_bind]
          change (detEval (fun _ d => d) default tape
              (if r1.1.1 == 0 then pure (Except.error s!"{side}.IPA.verify: squeezed zero challenge")
                else romReplayIPARounds trOps side ls rs (j + 1) r1.1.2 (usIn.push r1.1.1))
              r1.2.1 r1.2.2.1 r1.2.2.2).2.1 = _
          simp only [hu0_f, Bool.false_eq_true, ↓reduceIte, hs0_tr']
        refine ⟨seeds, ?_, fun r => ?_⟩
        · simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceDIte]
          cases m with
          | zero => simpa [seeds] using hTrRest
          | succ m' =>
              have hne : m' + 1 ≠ 0 := by omega
              rw [dite_eq_right hne] at hTrRest
              have hLast : seeds ⟨m' + 1 + 1 - 1, by omega⟩ = seedsRest ⟨m' + 1 - 1, by omega⟩ := rfl
              rw [hLast]
              exact hTrRest
        · rw [hResC]
          refine Fin.cases ?_ (fun r' => ?_) r
          · dsimp only
            rw [dite_eq_left (Fin.val_zero (m + 1))]
            have hq0 : (trOps.absorbPoint (trOps.absorbPoint tr "ipa_L" (ls[j + (0 : Fin (m + 1)).val]'(by omega)))
                "ipa_R" (rs[j + (0 : Fin (m + 1)).val]'(by omega))).buf ++
                encodeFramedHeaderBytes transcriptTagRatchet "ipa_round" =
                (trOps.absorbPoint (trOps.absorbPoint tr "ipa_L" ls[j]) "ipa_R" rs[j]).buf ++
                encodeFramedHeaderBytes transcriptTagRatchet "ipa_round" := rfl
            rw [hq0]
            refine ⟨?_, ?_⟩
            · exact (detEval_cache_preserved tape _ r1.2.1 r1.2.2.1 r1.2.2.2 _ (by rw [hs0_c']; simp)).trans hs0_c'
            · exact ipaSeedDecidedProp_mono hTrOps.modLimbs true r1.2.1 _ s0 hDec0
                (fun q hne => detEval_cache_preserved tape _ r1.2.1 r1.2.2.1 r1.2.2.2 q hne)
          · rcases r' with ⟨rv, hrv⟩
            have hR := hRest ⟨rv, hrv⟩
            have hCons : seeds (Fin.succ ⟨rv, hrv⟩) = seedsRest ⟨rv, hrv⟩ := rfl
            cases rv with
            | zero =>
                have hPrev : (if hr0 : (Fin.succ (⟨0, hrv⟩ : Fin m)).val = 0 then tr
                    else ⟨transcriptRatchetDomainTag.toUTF8 ++
                      (seeds ⟨(Fin.succ (⟨0, hrv⟩ : Fin m)).val - 1, by omega⟩).toByteArray⟩) =
                    ⟨transcriptRatchetDomainTag.toUTF8 ++ s0.toByteArray⟩ := rfl
                dsimp only at hR ⊢
                rw [hPrev, hCons]
                simp only [Fin.val_succ, Nat.add_zero] at hR ⊢
                exact hR
            | succ rv' =>
                have hPrev : (if hr0 : (Fin.succ (⟨rv' + 1, hrv⟩ : Fin m)).val = 0 then tr
                    else ⟨transcriptRatchetDomainTag.toUTF8 ++
                      (seeds ⟨(Fin.succ (⟨rv' + 1, hrv⟩ : Fin m)).val - 1, by omega⟩).toByteArray⟩) =
                    ⟨transcriptRatchetDomainTag.toUTF8 ++ (seedsRest ⟨rv', by omega⟩).toByteArray⟩ := rfl
                dsimp only at hR ⊢
                rw [hPrev, hCons]
                have hneR : rv' + 1 ≠ 0 := by omega
                rw [dite_eq_right hneR] at hR
                have hEqL : ls[j + (Fin.succ (⟨rv' + 1, hrv⟩ : Fin m)).val]'(by omega) =
                    ls[j + 1 + (rv' + 1)]'(by omega) :=
                  congrArg (fun idx : Fin ls.size => ls[idx.val])
                    (show (⟨j + (Fin.succ (⟨rv' + 1, hrv⟩ : Fin m)).val, by omega⟩ : Fin ls.size) =
                        ⟨j + 1 + (rv' + 1), by omega⟩ from Fin.ext (by simp only [Fin.val_succ]; omega))
                have hEqR : rs[j + (Fin.succ (⟨rv' + 1, hrv⟩ : Fin m)).val]'(by omega) =
                    rs[j + 1 + (rv' + 1)]'(by omega) :=
                  congrArg (fun idx : Fin rs.size => rs[idx.val])
                    (show (⟨j + (Fin.succ (⟨rv' + 1, hrv⟩ : Fin m)).val, by omega⟩ : Fin rs.size) =
                        ⟨j + 1 + (rv' + 1), by omega⟩ from Fin.ext (by simp only [Fin.val_succ]; omega))
                rw [hEqL, hEqR]
                exact hR

end IPAAux

/-- Combined backward ratchet-chain `KeyMultiplicityBound` across ALL `u`-round depths `j : Fin k`
on `ipaProgDet` (matches `Stage4TraceHyp.hKeyAllU` verbatim with exact bound `2 ^ listDupCount pref`). -/
lemma ipa_keyMultiplicityBound_allU
    {F Comm Jac CK StdInst RelInst G : Type}
    [FieldModel F] [TranscriptField F] [AddCommGroup G]
    [C : LawfulCommitmentCurve F Comm Jac CK StdInst RelInst G]
    {trOps : ROTranscriptOps F Comm}
    (hTrOps : LawfulROTranscriptOps F Comm C.ipaOps.affineIsOnCurve trOps)
    (side : String) (uIpa : Comm) (ck : CK) {k : Nat} (hk1 : 1 ≤ k)
    (detProver : OracleComp Sha256ROSpec (ROTranscript × Comm × Array F × F × IPAProof Comm F)) :
    KeyMultiplicityBound (ipaProgDet (C := C) trOps side (some uIpa) ck k detProver)
      (fun ch v =>
        if h : 2 ≤ ch.length ∧ ch.length - 2 < k then
          stage4OkU (ipaDecodeStage4 k hTrOps.modLimbs hTrOps.ofCanonical
            hTrOps.fallbackZero hTrOps.fallbackOne) ⟨ch.length - 2, h.2⟩ (ch.getLastD 0) ch v
        else false)
      (fun ch => ch.getLastD 0) (fun pref => 2 ^ listDupCount pref) := by
  classical
  set progDet := ipaProgDet (C := C) trOps side (some uIpa) ck k detProver
  set okAll : List Nat → Stage4View (Array F × F × IPAProof Unit F) → Bool := fun ch v =>
    if h : 2 ≤ ch.length ∧ ch.length - 2 < k then
      stage4OkU (ipaDecodeStage4 k hTrOps.modLimbs hTrOps.ofCanonical
        hTrOps.fallbackZero hTrOps.fallbackOne) ⟨ch.length - 2, h.2⟩ (ch.getLastD 0) ch v
    else false
  intro b pref hPrefLen
  by_cases hEx : ∃ (ch : List Nat) (tail : List Digest32) (v : Stage4View (Array F × F × IPAProof Unit F)),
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
    have hExtract : ∀ (tail : List Digest32) (ch : List Nat) (v : Stage4View (Array F × F × IPAProof Unit F)),
        runView progDet (pref ++ tail) = some v → okAll ch v = true → ch.getLastD 0 = b →
        ∃ (j : Fin k) (hLen : ch.length = j.val + 2),
          (∀ (i : Nat) (hi : i + 1 < ch.length), ch[i] < ch[i + 1]) ∧
          ch[j.val + 1]'(by omega) = b ∧
          nextDigest b = some ((pref ++ tail).getD (ch[j.val]'(by omega)) default) ∧
          IPAAux.IsVarDescChain pref nextDigest ch.reverse.tail ∧
          ch.reverse.tail.headD 0 < b ∧
          pref[ch.reverse.tail.headD 0]? = nextDigest b := by
      intro tail ch v hr hok hlast
      dsimp only [okAll] at hok
      split_ifs at hok with hLenCond
      · let j : Fin k := ⟨ch.length - 2, hLenCond.2⟩
        obtain ⟨tr⟩ := ipaProgDet_accept_trace hTrOps side uIpa ck hk1 detProver (pref ++ tail) v hr
        dsimp only [stage4OkU] at hok
        rw [tr.decode_eq] at hok
        simp only [Bool.and_eq_true, beq_iff_eq] at hok
        obtain ⟨⟨_, hInc⟩, hChEq⟩ := hok
        have hChLen : ch.length = j.val + 2 := by dsimp only [j]; omega
        have hSlotsEq : tr.sp.slotsThroughU j = tr.sp.chainThroughU j := by
          simp [DecodedStage4.slotsThroughU, DecodedStage4.slotsThroughW, DecodedStage4.slotsThroughAlpha,
            DecodedStage4.chainThroughU, tr.sp_fields.1, tr.sp_fields.2.1]
        rw [hSlotsEq, hChEq] at hInc
        have hStrict : ∀ (i1 i2 : Nat) (h1 : i1 < ch.length) (h2 : i2 < ch.length), i1 < i2 → ch[i1] < ch[i2] :=
          fun i1 i2 h1 h2 hlt => listStrictlyInc_getElem_lt ch hInc h1 h2 hlt
        have hLastIdx : ch[j.val + 1]'(by omega) = b := by
          have hgl := list_getLastD_eq_getElem ch 0 (by omega)
          simpa [hChLen] using hgl.symm.trans hlast
        have hGet : ∀ (i : Nat) (hi : i < j.val + 2),
            ch[i]'(by omega) = if h0 : i = 0 then tr.sp.wSlot else tr.sp.uSlots ⟨i - 1, by omega⟩ := by
          intro i hi
          have hhiC : i < (tr.sp.chainThroughU j).length := by simp [DecodedStage4.chainThroughU]; omega
          have hEqEl : ch[i]'(by omega) = (tr.sp.chainThroughU j)[i]'hhiC := by
            have hopt : ch[i]? = (tr.sp.chainThroughU j)[i]? := congrArg (·[i]?) hChEq.symm
            rw [List.getElem?_eq_getElem (by omega), List.getElem?_eq_getElem hhiC] at hopt
            exact Option.some.inj hopt
          rw [hEqEl]
          cases i with
          | zero => simp [DecodedStage4.chainThroughU]
          | succ i' => simp [DecodedStage4.chainThroughU]
        have hndB : nextDigest b = some ((pref ++ tail).getD (ch[j.val]'(by omega)) default) := by
          have hbJ : (detEval (fun _ d => d) default (pref ++ tail) progDet ∅ (fun _ => none) #[]).2.2.1
              (tr.qU j) = some b := by
            rw [tr.qU_birth j, ← hLastIdx, hGet (j.val + 1) (by omega)]
            simp
          rw [hNextEq b tail (tr.qU j) le_rfl hbJ]
          have hnf : isFirstRatchetQuery ["ipa_u_scale"] (tr.qU j) = false := by
            simpa using tr.qU_not_first j
          simp only [hnf, Bool.false_eq_true, ↓reduceIte]
          rw [tr.qU_ratchetSeed j, hGet j.val (by omega)]
          by_cases h0 : j.val = 0
          · rw [dite_eq_left h0, dite_eq_left h0, tr.seedW_eq]
          · rw [dite_eq_right h0, dite_eq_right h0, tr.seedU_eq]
        have hRevTailLen : ch.reverse.tail.length = j.val + 1 := by simp [hChLen]
        have hRevTailGet : ∀ (r : Nat) (hr' : r < j.val + 1),
            ch.reverse.tail[r]'(by rw [hRevTailLen]; exact hr') = ch[j.val - r]'(by omega) := fun r hr' => by
          have h1 : ch.reverse.tail[r]'(by rw [hRevTailLen]; exact hr') =
              ch.reverse[r + 1]'(by simp [hChLen]; omega) :=
            List.getElem_tail (l := ch.reverse) (i := r) (h := by simp [hChLen]; omega)
          rw [h1, List.getElem_reverse]; congr 1; omega
        have hHeadEq : ch.reverse.tail.headD 0 = ch[j.val]'(by omega) := by
          cases hrt : ch.reverse.tail with
          | nil =>
              have hLen0 : ch.reverse.tail.length = j.val + 1 := hRevTailLen
              rw [hrt] at hLen0; simp at hLen0
          | cons hd rest =>
              simp only [List.headD_cons]
              have hget0 := hRevTailGet 0 (by omega)
              simp only [hrt, List.getElem_cons_zero, Nat.sub_zero] at hget0
              exact hget0
        have hHeadLt : ch.reverse.tail.headD 0 < b := by
          rw [hHeadEq, ← hLastIdx]
          exact hStrict j.val (j.val + 1) (by omega) (by omega) (by omega)
        have hHeadGet : pref[ch.reverse.tail.headD 0]? = nextDigest b := by
          rw [hndB, hHeadEq]
          have hltP : ch[j.val]'(by omega) < pref.length := by
            rw [hPrefLen, ← hLastIdx]; exact hStrict j.val (j.val + 1) (by omega) (by omega) (by omega)
          rw [List.getElem?_eq_getElem hltP, List.getD_eq_getElem?_getD,
            List.getElem?_append_left hltP, List.getElem?_eq_getElem hltP]; rfl
        have hVarDesc : ∀ (r : Nat) (hr' : r ≤ j.val),
            IPAAux.IsVarDescChain pref nextDigest (ch.reverse.tail.drop (j.val - r)) := by
          intro r
          induction r with
          | zero =>
              intro _
              have hdrop : ch.reverse.tail.drop (j.val - 0) = [ch[0]'(by omega)] := by
                apply List.ext_getElem
                · simp [List.length_drop]; omega
                · intro i hi1 hi2
                  simp only [List.length_singleton] at hi2
                  have hi0 : i = 0 := by omega
                  subst hi0
                  simp only [Nat.sub_zero, List.getElem_drop, List.getElem_singleton, Nat.add_zero]
                  simpa using hRevTailGet j.val (by omega)
              rw [hdrop]
              dsimp only [IPAAux.IsVarDescChain]
              have h0Le : ch[0]'(by omega) ≤ b :=
                Nat.le_of_lt (hLastIdx ▸ hStrict 0 (j.val + 1) (by omega) (by omega) (by omega))
              have hbW : (detEval (fun _ d => d) default (pref ++ tail) progDet ∅ (fun _ => none) #[]).2.2.1
                  tr.qW = some (ch[0]'(by omega)) := by
                rw [tr.qW_birth, hGet 0 (by omega)]; simp
              rw [hNextEq (ch[0]'(by omega)) tail tr.qW h0Le hbW, tr.qW_first]
              simp
          | succ r' ihr =>
              intro hr'
              have hdrop : ch.reverse.tail.drop (j.val - (r' + 1)) =
                  (ch[r' + 1]'(by omega)) :: (ch[r']'(by omega)) :: (ch.reverse.tail.drop (j.val - r' + 1)) := by
                have h1 : j.val - (r' + 1) < ch.reverse.tail.length := by rw [hRevTailLen]; omega
                have h2 : j.val - (r' + 1) + 1 < ch.reverse.tail.length := by rw [hRevTailLen]; omega
                rw [List.drop_eq_getElem_cons h1]
                have hstep2 : j.val - (r' + 1) + 1 = j.val - r' := by omega
                rw [hstep2, List.drop_eq_getElem_cons (by rw [hRevTailLen]; omega)]
                have he1 := hRevTailGet (j.val - (r' + 1)) (by omega)
                have he2 := hRevTailGet (j.val - r') (by omega)
                have hk1' : j.val - (j.val - (r' + 1)) = r' + 1 := by omega
                have hk2' : j.val - (j.val - r') = r' := by omega
                rw [he1, he2]; simp only [hk1', hk2']
              have hdropRest : (ch[r']'(by omega)) :: (ch.reverse.tail.drop (j.val - r' + 1)) =
                  ch.reverse.tail.drop (j.val - r') := by
                conv_rhs => rw [List.drop_eq_getElem_cons (by rw [hRevTailLen]; omega)]
                have he2 := hRevTailGet (j.val - r') (by omega)
                have hk2' : j.val - (j.val - r') = r' := by omega
                rw [he2]; simp only [hk2']
              rw [hdrop]
              dsimp only [IPAAux.IsVarDescChain]
              refine ⟨hStrict r' (r' + 1) (by omega) (by omega) (by omega), ?_, ?_⟩
              · have hHiLe : ch[r' + 1]'(by omega) ≤ b :=
                  Nat.le_of_lt (hLastIdx ▸ hStrict (r' + 1) (j.val + 1) (by omega) (by omega) (by omega))
                have hLoLt : ch[r']'(by omega) < pref.length := by
                  rw [hPrefLen, ← hLastIdx]
                  exact hStrict r' (j.val + 1) (by omega) (by omega) (by omega)
                have hbU : (detEval (fun _ d => d) default (pref ++ tail) progDet ∅ (fun _ => none) #[]).2.2.1
                    (tr.qU ⟨r', by omega⟩) = some (ch[r' + 1]'(by omega)) := by
                  rw [tr.qU_birth ⟨r', by omega⟩, hGet (r' + 1) (by omega)]; simp
                rw [hNextEq (ch[r' + 1]'(by omega)) tail (tr.qU ⟨r', by omega⟩) hHiLe hbU]
                have hnf : isFirstRatchetQuery ["ipa_u_scale"] (tr.qU ⟨r', by omega⟩) = false := by
                  simpa using tr.qU_not_first ⟨r', by omega⟩
                simp only [hnf, Bool.false_eq_true, ↓reduceIte]
                rw [tr.qU_ratchetSeed ⟨r', by omega⟩, List.getElem?_eq_getElem hLoLt]
                congr 1
                have hgetLo : (pref ++ tail).getD (ch[r']'(by omega)) default = pref[ch[r']'(by omega)]'hLoLt := by
                  rw [List.getD_eq_getElem?_getD, List.getElem?_append_left hLoLt, List.getElem?_eq_getElem hLoLt]; rfl
                rw [← hgetLo, hGet r' (by omega)]
                by_cases hr0 : r' = 0
                · rw [dite_eq_left hr0, dite_eq_left hr0, tr.seedW_eq]
                · rw [dite_eq_right hr0, dite_eq_right hr0, tr.seedU_eq]
              · rw [hdropRest]; exact ihr (by omega)
        have hDescAll := hVarDesc j.val le_rfl
        rw [Nat.sub_self, List.drop_zero] at hDescAll
        exact ⟨j, hChLen, fun i hi => hStrict i (i + 1) (by omega) hi (by omega),
          hLastIdx, hndB, hDescAll, hHeadLt, hHeadGet⟩
    obtain ⟨j0, hLen0, _, _, hndB0, _, _, _⟩ := hExtract tail0 ch0 v0 hr0 hok0 hlast0
    let d_top : Digest32 := (pref ++ tail0).getD (ch0[j0.val]'(by omega)) default
    let allCand : Finset (List Nat) :=
      (Finset.range k).biUnion fun m =>
        Finset.univ.image (fun f : Fin (m + 2) → Fin (b + 1) => (List.finRange (m + 2)).map (fun i => (f i).val))
    let S : Finset (List Nat) := allCand.filter (fun ch =>
      ∃ (tail : List Digest32) (v : Stage4View (Array F × F × IPAProof Unit F)),
        runView progDet (pref ++ tail) = some v ∧ okAll ch v = true ∧ ch.getLastD 0 = b)
    have hMemS : ∀ (ch : List Nat) (tail : List Digest32) (v : Stage4View (Array F × F × IPAProof Unit F)),
        runView progDet (pref ++ tail) = some v → okAll ch v = true → ch.getLastD 0 = b → ch ∈ S := by
      intro ch tail v hr hok hlast
      obtain ⟨j, hLen, hInc, hLast, _, _, _, _⟩ := hExtract tail ch v hr hok hlast
      have hStrict : ∀ (i1 i2 : Nat) (h1 : i1 < ch.length) (h2 : i2 < ch.length), i1 < i2 → ch[i1] < ch[i2] := by
        intro i1 i2 h1 h2 hlt
        obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_lt hlt
        induction d with
        | zero => exact hInc i1 h2
        | succ d ihd => exact lt_trans (ihd (by omega) (by omega)) (hInc (i1 + d + 1) h2)
      have hLeB : ∀ i : Fin (j.val + 2), ch[i.val]'(by omega) ≤ b := fun i => by
        by_cases hlt : i.val < j.val + 1
        · exact Nat.le_of_lt (hLast ▸ hStrict i.val (j.val + 1) (by omega) (by omega) hlt)
        · have heq : i.val = j.val + 1 := by omega
          simpa [heq] using le_of_eq hLast
      refine Finset.mem_filter.mpr ⟨Finset.mem_biUnion.mpr ⟨j.val, Finset.mem_range.mpr j.isLt,
        Finset.mem_image.mpr ⟨fun i => ⟨ch[i.val]'(by omega), by have := hLeB i; omega⟩,
          Finset.mem_univ _, List.ext_getElem (by simp [hLen]) fun i hi1 hi2 => by simp⟩⟩,
        tail, v, hr, hok, hlast⟩
    refine ⟨S, ?_, hMemS⟩
    let revTail : List Nat → List Nat := fun ch => ch.reverse.tail
    have hInj : Set.InjOn revTail (S : Set (List Nat)) := by
      intro ch1 h1 ch2 h2 hEq
      rcases (Finset.mem_filter.mp h1).2 with ⟨tl1, v1, hr1, hok1, hlast1⟩
      rcases (Finset.mem_filter.mp h2).2 with ⟨tl2, v2, hr2, hok2, hlast2⟩
      obtain ⟨_, hL1, _, _, _, _, _, _⟩ := hExtract tl1 ch1 v1 hr1 hok1 hlast1
      obtain ⟨_, hL2, _, _, _, _, _, _⟩ := hExtract tl2 ch2 v2 hr2 hok2 hlast2
      have hHeadEq : ∀ (ch : List Nat), ch.length ≠ 0 → ch.getLastD 0 = b →
          ch.reverse = b :: ch.reverse.tail := fun ch hL hlast => by
        cases hrev : ch.reverse with
        | nil => have := congrArg List.length hrev; simp [hL] at this
        | cons hd rest =>
            simp only [List.tail_cons]
            congr 1
            exact (list_getLastD_eq_head_reverse ch 0 hd rest hrev).symm.trans hlast
      exact List.reverse_injective (by
        rw [hHeadEq ch1 (by omega) hlast1, hHeadEq ch2 (by omega) hlast2]
        exact congrArg (b :: ·) hEq)
    rw [← Finset.card_image_of_injOn hInj]
    refine IPAAux.descChain_varLen_card_le b pref hPrefLen nextDigest d_top (S.image revTail) ?_
    intro lr hlr
    rcases Finset.mem_image.mp hlr with ⟨ch, hch, rfl⟩
    rcases (Finset.mem_filter.mp hch).2 with ⟨tail, v, hr, hok, hlast⟩
    obtain ⟨_, _, _, _, _, hDesc, hHdLt, hHdGet⟩ := hExtract tail ch v hr hok hlast
    exact ⟨hHdLt, hHdGet.trans hndB0, hDesc⟩
  · refine ⟨∅, by simp, fun key tail v hr hok hlast => False.elim (hEx ⟨key, tail, v, hr, hok, hlast⟩)⟩

/-- On any accepting `ipaProgDet` run, `cFinal` decides every Stage-4 challenge seed (`w`, every
`u_j`, and `c`) up to its first accepted expand query (matching `Stage4TraceHyp.hTrace`). -/
lemma ipa_trace_seed_decided
    {F Comm Jac CK StdInst RelInst G : Type}
    [FieldModel F] [TranscriptField F] [AddCommGroup G]
    [C : LawfulCommitmentCurve F Comm Jac CK StdInst RelInst G]
    {trOps : ROTranscriptOps F Comm}
    {hTrOps : LawfulROTranscriptOps F Comm C.ipaOps.affineIsOnCurve trOps}
    {side : String} {uIpa : Comm} {ck : CK} {k : Nat} (hk1 : 1 ≤ k)
    {detProver : OracleComp Sha256ROSpec (ROTranscript × Comm × Array F × F × IPAProof Comm F)}
    {ω : List Digest32} {v : Stage4View (Array F × F × IPAProof Unit F)}
    (tr : IPAAcceptTrace hTrOps side uIpa ck k detProver ω v) :
    let cFinal := (detEval (fun _ d => d) default ω
      (ipaProgDet (C := C) trOps side (some uIpa) ck k detProver) ∅ (fun _ => none) #[]).2.1
    ipaSeedDecidedProp hTrOps.modLimbs true cFinal (ω.getD tr.sp.wSlot default) ∧
    (∀ j : Fin k, ipaSeedDecidedProp hTrOps.modLimbs true cFinal (ω.getD (tr.sp.uSlots j) default)) ∧
    ipaSeedDecidedProp hTrOps.modLimbs false cFinal (ω.getD tr.sp.cSlot default) := by
  set progDet := ipaProgDet (C := C) trOps side (some uIpa) ck k detProver
  have hCacheFinal := IPAAux.ipa_trace_caches tr
  set rP := detEval (fun _ d => d) default ω detProver ∅ (fun _ => none) #[]
  have hFull := tr.full_eq
  dsimp only [evalDetPure, progDet, ipaProgDet] at hFull
  rw [detEval_bind] at hFull
  rcases Option.map_eq_some_iff.mp hFull with ⟨_, hFullV, _⟩
  change (detEval (fun _ d => d) default ω (ipaVerifDet (C := C) trOps side (some uIpa) ck k rP.1)
    rP.2.1 rP.2.2.1 rP.2.2.2).1 = some _ at hFullV
  rw [tr.prover_eq] at hFullV
  dsimp only [ipaVerifDet] at hFullV
  have hrne : (tr.rPoint.size != k) = false := by simp [tr.rPoint_size]
  simp only [hrne, Bool.false_eq_true, ↓reduceIte, detEval_bind, detEval_pure] at hFullV
  set verComp := romVerifyIPA C.ipaOps trOps side (some uIpa) (C.ckGens ck).size (C.ckH ck)
    (C.commitChecked ck) tr.tr0 tr.comm tr.rPoint tr.vEval tr.prf
  have hWF := IPAAux.detEval_withForkLog_eq ω verComp rP.2.1 rP.2.2.1 rP.2.2.2
  have hVerOk : (detEval (fun _ d => d) default ω verComp rP.2.1 rP.2.2.1 rP.2.2.2).1.isOk = true := by
    have h1 : (detEval (fun _ d => d) default ω (withForkLog verComp) rP.2.1 rP.2.2.1 rP.2.2.2).1.1 =
        (detEval (fun _ d => d) default ω verComp rP.2.1 rP.2.2.1 rP.2.2.2).1 := congrArg Prod.fst hWF
    rw [← h1]
    cases hok : (detEval (fun _ d => d) default ω (withForkLog verComp) rP.2.1 rP.2.2.1 rP.2.2.2).1.1.isOk with
    | true => rfl
    | false => simp [hok] at hFullV
  have hCFinalEq : (detEval (fun _ d => d) default ω progDet ∅ (fun _ => none) #[]).2.1 =
      (detEval (fun _ d => d) default ω verComp rP.2.1 rP.2.2.1 rP.2.2.2).2.1 := by
    dsimp only [progDet, ipaProgDet]
    rw [detEval_bind]
    change (detEval (fun _ d => d) default ω (ipaVerifDet (C := C) trOps side (some uIpa) ck k rP.1)
      rP.2.1 rP.2.2.1 rP.2.2.2).2.1 = _
    rw [tr.prover_eq]
    dsimp only [ipaVerifDet]
    simp only [hrne, Bool.false_eq_true, ↓reduceIte, detEval_bind, detEval_pure]
    exact congrArg (fun x => x.2.1) hWF
  -- Unfold `verComp`
  have hVerUnf : verComp =
      (ROTranscript.squeezeWith hTrOps.modLimbs hTrOps.ofCanonical hTrOps.fallbackOne true
        (trOps.absorbScalar (trOps.absorbScalarArray
          (trOps.absorbPoint (trOps.absorbPoint tr.tr0 "ipa_U" uIpa) "ipa_C" tr.comm) "ipa_r" tr.rPoint)
          "ipa_v" tr.vEval) "ipa_u_scale" >>= fun p =>
        if p.1 == 0 then pure (Except.error s!"{side}.IPA.verify: zero w")
        else romReplayIPARounds trOps side tr.prf.L tr.prf.R 0 p.2 (Array.emptyWithCapacity tr.rPoint.size) >>=
          IPAAux.ipaPostRounds (C := C) trOps side uIpa ck tr.comm tr.rPoint tr.vEval tr.prf p.1) := by
    dsimp only [verComp]; unfold romVerifyIPA; dsimp only
    have hbad : (tr.rPoint.size == 0 || tr.rPoint.size > 62 || 2 ^ tr.rPoint.size > (C.ckGens ck).size ||
        tr.prf.L.size != tr.rPoint.size || tr.prf.R.size != tr.rPoint.size ||
        !C.ipaOps.affineIsOnCurve uIpa || !C.ipaOps.affineIsOnCurve (C.ckH ck) ||
        !C.ipaOps.affineIsOnCurve tr.comm || !C.ipaOps.affineIsOnCurve tr.prf.rSchnorr ||
        !tr.prf.L.all C.ipaOps.affineIsOnCurve || !tr.prf.R.all C.ipaOps.affineIsOnCurve) = false := by
      cases h : (tr.rPoint.size == 0 || tr.rPoint.size > 62 || 2 ^ tr.rPoint.size > (C.ckGens ck).size ||
          tr.prf.L.size != tr.rPoint.size || tr.prf.R.size != tr.rPoint.size ||
          !C.ipaOps.affineIsOnCurve uIpa || !C.ipaOps.affineIsOnCurve (C.ckH ck) ||
          !C.ipaOps.affineIsOnCurve tr.comm || !C.ipaOps.affineIsOnCurve tr.prf.rSchnorr ||
          !tr.prf.L.all C.ipaOps.affineIsOnCurve || !tr.prf.R.all C.ipaOps.affineIsOnCurve) with
      | false => rfl
      | true =>
          dsimp only [verComp] at hVerOk; unfold romVerifyIPA at hVerOk; dsimp only at hVerOk
          simp [h, detEval_pure, Except.isOk, Except.toBool] at hVerOk
    simp only [hbad, Bool.false_eq_true, ↓reduceIte, hTrOps.squeezeNonZero_eq]
    rfl
  set tr4 := trOps.absorbScalar (trOps.absorbScalarArray
    (trOps.absorbPoint (trOps.absorbPoint tr.tr0 "ipa_U" uIpa) "ipa_C" tr.comm) "ipa_r" tr.rPoint)
    "ipa_v" tr.vEval
  set sqW := ROTranscript.squeezeWith hTrOps.modLimbs hTrOps.ofCanonical hTrOps.fallbackOne true tr4 "ipa_u_scale"
  set rW := detEval (fun _ d => d) default ω sqW rP.2.1 rP.2.2.1 rP.2.2.2
  obtain ⟨sW', hsW'_c, hsW'_tr⟩ := IPAAux.detEval_squeezeWith_seed hTrOps.modLimbs hTrOps.ofCanonical
    hTrOps.fallbackOne true tr4 "ipa_u_scale" ω rP.2.1 rP.2.2.1 rP.2.2.2
  have hsW'_c' : rW.2.1 tr.qW = some sW' := by rw [tr.qW_eq]; exact hsW'_c
  have hsW_eq : sW' = tr.seedW := by
    have h2 : (detEval (fun _ d => d) default ω progDet ∅ (fun _ => none) #[]).2.1 tr.qW = some sW' := by
      rw [hCFinalEq, hVerUnf, detEval_bind]
      exact (IPAAux.detEval_cache_preserved ω _ rW.2.1 rW.2.2.1 rW.2.2.2 tr.qW
        (by simp [hsW'_c'])).trans hsW'_c'
    exact Option.some.inj (h2.symm.trans hCacheFinal.1)
  have hsW'_tr' : rW.1.2 = ⟨transcriptRatchetDomainTag.toUTF8 ++ tr.seedW.toByteArray⟩ :=
    hsW'_tr.trans (by rw [hsW_eq])
  have hDecW_rW := IPAAux.detEval_squeezeWith_decided hTrOps.modLimbs hTrOps.ofCanonical
    hTrOps.fallbackOne true tr4 "ipa_u_scale" ω rP.2.1 rP.2.2.1 rP.2.2.2 tr.seedW (hsW_eq ▸ hsW'_c)
  have hDecW : ipaSeedDecidedProp hTrOps.modLimbs true
      (detEval (fun _ d => d) default ω progDet ∅ (fun _ => none) #[]).2.1 (ω.getD tr.sp.wSlot default) := by
    rw [tr.seedW_eq, hCFinalEq, hVerUnf, detEval_bind]
    exact IPAAux.ipaSeedDecidedProp_mono hTrOps.modLimbs true rW.2.1 _ tr.seedW hDecW_rW
      (fun q hne => IPAAux.detEval_cache_preserved ω _ rW.2.1 rW.2.2.1 rW.2.2.2 q hne)
  have hw0_f : (rW.1.1 == 0) = false := by
    cases h0 : (rW.1.1 == 0) with
    | false => rfl
    | true =>
        rw [hVerUnf, detEval_bind] at hVerOk
        change (detEval (fun _ d => d) default ω
          (if rW.1.1 == 0 then pure (Except.error s!"{side}.IPA.verify: zero w")
            else romReplayIPARounds trOps side tr.prf.L tr.prf.R 0 rW.1.2 (Array.emptyWithCapacity tr.rPoint.size) >>=
              IPAAux.ipaPostRounds (C := C) trOps side uIpa ck tr.comm tr.rPoint tr.vEval tr.prf rW.1.1)
          rW.2.1 rW.2.2.1 rW.2.2.2).1.isOk = true at hVerOk
        simp [h0, detEval_pure, Except.isOk, Except.toBool] at hVerOk
  set rU := detEval (fun _ d => d) default ω
    (romReplayIPARounds trOps side tr.prf.L tr.prf.R 0
      ⟨transcriptRatchetDomainTag.toUTF8 ++ tr.seedW.toByteArray⟩
      (Array.emptyWithCapacity tr.rPoint.size)) rW.2.1 rW.2.2.1 rW.2.2.2
  have hCFinalU : (detEval (fun _ d => d) default ω progDet ∅ (fun _ => none) #[]).2.1 =
      (detEval (fun _ d => d) default ω
        (IPAAux.ipaPostRounds (C := C) trOps side uIpa ck tr.comm tr.rPoint tr.vEval tr.prf rW.1.1 rU.1)
        rU.2.1 rU.2.2.1 rU.2.2.2).2.1 := by
    rw [hCFinalEq, hVerUnf, detEval_bind]
    change (detEval (fun _ d => d) default ω
      (if rW.1.1 == 0 then pure (Except.error s!"{side}.IPA.verify: zero w")
        else romReplayIPARounds trOps side tr.prf.L tr.prf.R 0 rW.1.2 (Array.emptyWithCapacity tr.rPoint.size) >>=
          IPAAux.ipaPostRounds (C := C) trOps side uIpa ck tr.comm tr.rPoint tr.vEval tr.prf rW.1.1)
      rW.2.1 rW.2.2.1 rW.2.2.2).2.1 = _
    simp only [hw0_f, Bool.false_eq_true, ↓reduceIte, hsW'_tr', detEval_bind]
    rfl
  cases hrU_ok : rU.1 with
  | error e =>
      rw [hVerUnf, detEval_bind] at hVerOk
      change (detEval (fun _ d => d) default ω
        (if rW.1.1 == 0 then pure (Except.error s!"{side}.IPA.verify: zero w")
          else romReplayIPARounds trOps side tr.prf.L tr.prf.R 0 rW.1.2 (Array.emptyWithCapacity tr.rPoint.size) >>=
            IPAAux.ipaPostRounds (C := C) trOps side uIpa ck tr.comm tr.rPoint tr.vEval tr.prf rW.1.1)
        rW.2.1 rW.2.2.1 rW.2.2.2).1.isOk = true at hVerOk
      simp only [hw0_f, Bool.false_eq_true, ↓reduceIte, hsW'_tr', detEval_bind] at hVerOk
      change (detEval (fun _ d => d) default ω
        (IPAAux.ipaPostRounds (C := C) trOps side uIpa ck tr.comm tr.rPoint tr.vEval tr.prf rW.1.1 rU.1)
        rU.2.1 rU.2.2.1 rU.2.2.2).1.isOk = true at hVerOk
      rw [hrU_ok] at hVerOk
      simp [IPAAux.ipaPostRounds, detEval_pure, Except.isOk, Except.toBool] at hVerOk
  | ok pU =>
      rcases pU with ⟨usOut, tr6⟩
      obtain ⟨seedsU, hTr6, hSeedsU⟩ := IPAAux.detEval_romReplayIPARounds_decided hTrOps side
        tr.prf.L tr.prf.R ω k 0 (by rw [tr.L_size]; omega) (tr.L_size.trans tr.R_size.symm)
        ⟨transcriptRatchetDomainTag.toUTF8 ++ tr.seedW.toByteArray⟩
        (Array.emptyWithCapacity tr.rPoint.size) rW.2.1 rW.2.2.1 rW.2.2.2 usOut tr6 hrU_ok
      have hSeedsEq : ∀ r : Fin k, seedsU r = tr.seedU r := by
        intro r
        induction hrV : r.val using Nat.strongRecOn generalizing r with
        | ind rv ih =>
            have hR := hSeedsU r
            have hqEq : (trOps.absorbPoint (trOps.absorbPoint
                (if hr0 : r.val = 0 then ⟨transcriptRatchetDomainTag.toUTF8 ++ tr.seedW.toByteArray⟩
                  else ⟨transcriptRatchetDomainTag.toUTF8 ++ (seedsU ⟨r.val - 1, by omega⟩).toByteArray⟩)
                "ipa_L" (tr.prf.L[0 + r.val]'(by rw [tr.L_size]; omega)))
                "ipa_R" (tr.prf.R[0 + r.val]'(by rw [tr.R_size]; omega))).buf ++
                encodeFramedHeaderBytes transcriptTagRatchet "ipa_round" = tr.qU r := by
              rw [tr.qU_eq r]
              have hps : (if hr0 : r.val = 0 then ⟨transcriptRatchetDomainTag.toUTF8 ++ tr.seedW.toByteArray⟩
                  else ⟨transcriptRatchetDomainTag.toUTF8 ++ (seedsU ⟨r.val - 1, by omega⟩).toByteArray⟩) =
                  (⟨transcriptRatchetDomainTag.toUTF8 ++
                    (if hr0 : r.val = 0 then tr.seedW else tr.seedU ⟨r.val - 1, by omega⟩).toByteArray⟩ : ROTranscript) := by
                split_ifs with hr0
                · rfl
                · rw [ih (r.val - 1) (by omega) ⟨r.val - 1, by omega⟩ rfl]
              simp only [Nat.zero_add, hps]
            have hcU : rU.2.1 (tr.qU r) = some (seedsU r) := hqEq ▸ hR.1
            have hcF : (detEval (fun _ d => d) default ω progDet ∅ (fun _ => none) #[]).2.1 (tr.qU r) = some (seedsU r) := by
              rw [hCFinalU]
              exact (IPAAux.detEval_cache_preserved ω _ rU.2.1 rU.2.2.1 rU.2.2.2 _ (by simp [hcU])).trans hcU
            exact Option.some.inj (hcF.symm.trans (hCacheFinal.2.1 r))
      have hDecU : ∀ j : Fin k, ipaSeedDecidedProp hTrOps.modLimbs true
          (detEval (fun _ d => d) default ω progDet ∅ (fun _ => none) #[]).2.1 (ω.getD (tr.sp.uSlots j) default) := by
        intro j
        rw [tr.seedU_eq j, hCFinalU]
        exact IPAAux.ipaSeedDecidedProp_mono hTrOps.modLimbs true rU.2.1 _ (tr.seedU j)
          (hSeedsEq j ▸ (hSeedsU j).2)
          (fun q hne => IPAAux.detEval_cache_preserved ω _ rU.2.1 rU.2.2.1 rU.2.2.2 q hne)
      have hTr6_eq : tr6 = ⟨transcriptRatchetDomainTag.toUTF8 ++ (tr.seedU ⟨k - 1, by omega⟩).toByteArray⟩ := by
        rw [hTr6, dite_eq_right (by omega), hSeedsEq ⟨k - 1, by omega⟩]
      let tr7 := trOps.absorbPoint tr6 "ipa_schnorr" tr.prf.rSchnorr
      let sqC := ROTranscript.squeezeWith hTrOps.modLimbs hTrOps.ofCanonical hTrOps.fallbackZero false tr7 "ipa_schnorr"
      set rC := detEval (fun _ d => d) default ω sqC rU.2.1 rU.2.2.1 rU.2.2.2
      obtain ⟨sC', hsC'_c, _⟩ := IPAAux.detEval_squeezeWith_seed hTrOps.modLimbs hTrOps.ofCanonical
        hTrOps.fallbackZero false tr7 "ipa_schnorr" ω rU.2.1 rU.2.2.1 rU.2.2.2
      have hqC_eq : tr.qC = tr7.buf ++ encodeFramedHeaderBytes transcriptTagRatchet "ipa_schnorr" := by
        rw [tr.qC_eq hk1]; dsimp only [tr7]; rw [hTr6_eq]
      have hCFinalC : (detEval (fun _ d => d) default ω progDet ∅ (fun _ => none) #[]).2.1 = rC.2.1 := by
        rw [hCFinalU, hrU_ok]
        dsimp only [IPAAux.ipaPostRounds]
        rw [hTrOps.squeeze_eq, detEval_bind]
        dsimp only
        cases C.commitChecked ck (foldGenScalars tr.prf.z1 usOut (batchInvert usOut)) with
        | error _ => rw [detEval_pure]
        | ok _ => dsimp only; split_ifs <;> rw [detEval_pure]
      have hsC_eq : sC' = tr.seedC := by
        have h1 : (detEval (fun _ d => d) default ω progDet ∅ (fun _ => none) #[]).2.1 tr.qC = some sC' := by
          rw [hCFinalC, hqC_eq]; exact hsC'_c
        exact Option.some.inj (h1.symm.trans hCacheFinal.2.2)
      have hDecC : ipaSeedDecidedProp hTrOps.modLimbs false
          (detEval (fun _ d => d) default ω progDet ∅ (fun _ => none) #[]).2.1 (ω.getD tr.sp.cSlot default) := by
        rw [tr.seedC_eq, hCFinalC]
        exact IPAAux.detEval_squeezeWith_decided hTrOps.modLimbs hTrOps.ofCanonical hTrOps.fallbackZero
          false tr7 "ipa_schnorr" ω rU.2.1 rU.2.2.1 rU.2.2.2 tr.seedC (hsC_eq ▸ hsC'_c)
      exact ⟨hDecW, hDecU, hDecC⟩

/-- Verifier-order prefix-decidedness for `Stage4TraceHyp.hVerifOrderU`:
when `uSlots (j + 1)` is realized after `detProver` and `slotsThroughU (j + 1)` is strictly
increasing, the prefix cache `cPre0` before slot `uSlots (j + 1)` already decides round `j`'s
challenge seed `ω.getD (sp.uSlots j) default`. -/
lemma ipa_verifOrderU_decided
    {F Comm Jac CK StdInst RelInst G : Type}
    [FieldModel F] [TranscriptField F] [AddCommGroup G]
    [C : LawfulCommitmentCurve F Comm Jac CK StdInst RelInst G]
    {trOps : ROTranscriptOps F Comm}
    {hTrOps : LawfulROTranscriptOps F Comm C.ipaOps.affineIsOnCurve trOps}
    {side : String} {uIpa : Comm} {ck : CK} {k : Nat} (hk1 : 1 ≤ k)
    {detProver : OracleComp Sha256ROSpec (ROTranscript × Comm × Array F × F × IPAProof Comm F)}
    {ω : List Digest32} {v : Stage4View (Array F × F × IPAProof Unit F)}
    (tr : IPAAcceptTrace hTrOps side uIpa ck k detProver ω v)
    (j : Fin k) (hj : j.val + 1 < k)
    (hInc : listStrictlyInc (tr.sp.slotsThroughU ⟨j.val + 1, hj⟩) = true)
    (hqp : (detEval (fun _ d => d) default ω detProver ∅ (fun _ => none) #[]).2.2.2.size ≤
      tr.sp.uSlots ⟨j.val + 1, hj⟩)
    (hltLen : tr.sp.uSlots ⟨j.val + 1, hj⟩ < ω.length)
    {q : ByteArray} {k' : Digest32 → OracleComp Sha256ROSpec _}
    {cPre0 : Sha256ROSpec.QueryCache} {bPre0 : ByteArray → Option Nat} {rPre0 : Array Digest32}
    (hRP : runPrefix (ω.take (tr.sp.uSlots ⟨j.val + 1, hj⟩))
      (ipaProgDet (C := C) trOps side (some uIpa) ck k detProver) ∅ (fun _ => none) #[] =
      Sum.inr ⟨q, k', cPre0, bPre0, rPre0⟩) :
    ipaSeedDecidedProp hTrOps.modLimbs true cPre0 (ω.getD (tr.sp.uSlots j) default) := by
  set progDet := ipaProgDet (C := C) trOps side (some uIpa) ck k detProver
  set j1 : Fin k := ⟨j.val + 1, hj⟩
  set b_next := tr.sp.uSlots j1
  have hSlotsU : tr.sp.slotsThroughU j1 =
      tr.sp.wSlot :: (List.finRange (j.val + 2)).map (fun i => tr.sp.uSlots ⟨i.val, by omega⟩) := by
    simp [DecodedStage4.slotsThroughU, DecodedStage4.slotsThroughW, DecodedStage4.slotsThroughAlpha,
      tr.sp_fields.1, tr.sp_fields.2.1, j1]
  rw [hSlotsU] at hInc
  have hW_lt : tr.sp.wSlot < b_next := by
    have h0 := listStrictlyInc_getElem_lt _ hInc (i := 0) (j := j.val + 2) (by simp) (by simp) (by omega)
    simp only [List.getElem_cons_zero, List.getElem_cons_succ, List.getElem_map,
      List.getElem_finRange, Fin.val_cast] at h0
    exact h0
  have hU_lt : ∀ i (hi : i < j.val + 1), tr.sp.uSlots ⟨i, by omega⟩ < b_next := fun i hi => by
    have h0 := listStrictlyInc_getElem_lt _ hInc (i := i + 1) (j := j.val + 2) (by simp; omega) (by simp) (by omega)
    simp only [List.getElem_cons_succ, List.getElem_map, List.getElem_finRange,
      Fin.val_cast] at h0
    exact h0
  obtain ⟨_, _, _, _, _, _, _, usIdx, cIdx, bIdx, rIdx, w0,
      hNotIdx, hInvIdx, hDomIdx, hDecIdx, hB1Idx, _, hC1Idx⟩ :=
    IPAAux.detEval_ipa_agree_through_rounds hk1 tr tr rfl rfl b_next hqp (fun _ _ => rfl)
      (tr.qU j1) (tr.qU_not_exp j1) (tr.qU_birth j1) hW_lt (j.val + 1) (by omega) hU_lt
  -- Determine `rIdx.size = b_next` from `qU j1` being the first fresh query of round `j + 1`
  have hrIdxSz : rIdx.size = b_next := by
    have hB : (detEval (fun _ d => d) default ω progDet ∅ (fun _ => none) #[]).2.2.1 (tr.qU j1) = some rIdx.size := by
      rw [hB1Idx]
      have hjL : j.val + 1 < tr.prf.L.size := by rw [tr.L_size]; exact hj
      have hjR : j.val + 1 < tr.prf.R.size := by rw [tr.R_size]; exact hj
      conv_lhs => unfold romReplayIPARounds
      simp only [hjL, hjR, ↓reduceDIte, hTrOps.squeezeNonZero_eq, ROTranscript.squeezeWith,
        ROTranscript.ratchet, bind_assoc, pure_bind, detEval_query_bind]
      have hqEq : (trOps.absorbPoint (trOps.absorbPoint
          ⟨transcriptRatchetDomainTag.toUTF8 ++
            (if h0 : j.val + 1 = 0 then tr.seedW else tr.seedU ⟨j.val + 1 - 1, by omega⟩).toByteArray⟩
          "ipa_L" tr.prf.L[j.val + 1]) "ipa_R" tr.prf.R[j.val + 1]).buf ++
          encodeFramedHeaderBytes transcriptTagRatchet "ipa_round" = tr.qU j1 := by
        rw [tr.qU_eq j1]
      rw [hqEq, hNotIdx]
      dsimp only
      have hInv1 : ∀ q0 n, Function.update bIdx (tr.qU j1) (some rIdx.size) q0 = some n →
          (cIdx.cacheQuery (tr.qU j1) (ω.getD rIdx.size default)) q0 ≠ none := fun q0 n hn => by
        by_cases hqq : q0 = tr.qU j1
        · subst hqq; simp [OracleSpec.QueryCache.cacheQuery]
        · simp only [Function.update_of_ne hqq] at hn
          simp [OracleSpec.QueryCache.cacheQuery, hqq, (hInvIdx q0 n hn).2]
      exact (detEval_birth_pres_and_stay (fun _ d => d) default ω _
        (cIdx.cacheQuery (tr.qU j1) (ω.getD rIdx.size default))
        (Function.update bIdx (tr.qU j1) (some rIdx.size))
        (rIdx.push (ω.getD rIdx.size default)) hInv1).1 (tr.qU j1) rIdx.size (by simp)
    exact Option.some.inj (hB.symm.trans (tr.qU_birth j1))
  -- Every query cached in `cIdx` has birth `< b_next`, hence agrees with `cPre0`
  have hTakeLen : (ω.take b_next).length = b_next := by
    rw [List.length_take]; exact Nat.min_eq_left (Nat.le_of_lt hltLen)
  have hExt : ∀ q0, cIdx q0 ≠ none → cPre0 q0 = cIdx q0 := by
    intro q0 hne
    obtain ⟨n, hnIdx⟩ := hDomIdx q0 hne
    have hnLt : n < (ω.take b_next).length := by rw [hTakeLen, ← hrIdxSz]; exact (hInvIdx q0 n hnIdx).1
    have hnFinal : (detEval (fun _ d => d) default (ω.take b_next ++ ω.drop b_next) progDet
        ∅ (fun _ => none) #[]).2.2.1 q0 = some n := by
      rw [List.take_append_drop, hB1Idx]
      exact (detEval_birth_pres_and_stay (fun _ d => d) default ω _ cIdx bIdx rIdx
        (fun q' m hm => (hInvIdx q' m hm).2)).1 q0 n hnIdx
    have hcPre := IPAAux.runPrefix_cache_of_birth_lt (ω.take b_next) (ω.drop b_next) progDet
      q k' cPre0 bPre0 rPre0 hRP q0 n hnFinal hnLt
    rw [List.take_append_drop, hC1Idx] at hcPre
    exact hcPre.trans (IPAAux.detEval_cache_preserved ω _ cIdx bIdx rIdx q0 hne)
  rw [tr.seedU_eq j]
  exact IPAAux.ipaSeedDecidedProp_mono hTrOps.modLimbs true cIdx cPre0 (tr.seedU j)
    (hDecIdx j.val (by omega)) hExt


/-! ## Section 5: Deterministic Soundness (`ipa_stage4SolveW_sound`) -/

namespace IPAAux

lemma support_evalPureRew_firstSuccess {Full Proj α : Type}
    (progDet : OracleComp Sha256ROSpec (Option (Full × Proj × List ByteArray)))
    (N_max : Nat)
    (trial : OracleComp (unifSpec + InternalSeededRerunSpec Digest32 Proj) (Option α))
    (B : Nat) {a : α} {cnt : Nat}
    (hmem : (some a, cnt) ∈ support (evalPureRew progDet N_max (firstSuccessRun trial B))) :
    ∃ cnt', (some a, cnt') ∈ support (evalPureRew progDet N_max trial) := by
  induction B generalizing cnt with
  | zero =>
      dsimp only [firstSuccessRun] at hmem
      rw [evalPureRew_pure] at hmem
      simp at hmem
  | succ B ih =>
      dsimp only [firstSuccessRun] at hmem
      rw [evalPureRew_bind] at hmem
      simp only [support_bind, Set.mem_iUnion] at hmem
      rcases hmem with ⟨⟨opt, c1⟩, h1, h2⟩
      cases opt with
      | some a' =>
          rw [evalPureRew_pure] at h2
          simp only [support_pure, Set.mem_singleton_iff] at h2
          rcases h2 with ⟨_, rfl, heq⟩
          simp only [Prod.mk.injEq, Option.some.injEq] at heq
          rcases heq with ⟨rfl, _⟩
          exact ⟨c1, h1⟩
      | none =>
          simp only [] at h2
          rcases h2 with ⟨⟨opt2, c2⟩, h2mem, heq⟩
          simp only [support_pure, Set.mem_singleton_iff, Prod.mk.injEq] at heq
          rcases heq with ⟨rfl, _⟩
          exact ih h2mem

lemma support_evalPureRew_firstSuccess_rerun {Full Proj α : Type}
    (progDet : OracleComp Sha256ROSpec (Option (Full × Proj × List ByteArray)))
    {N_max : Nat} (hQG : OracleComp.IsTotalQueryBound progDet N_max)
    {ω0 : List Digest32} (hLen0 : ω0.length = N_max)
    {v0 : Stage4View Proj} (hRun0 : runView progDet ω0 = some v0)
    {b : Nat} (hb : b < v0.2.2.length)
    (ok : Stage4View Proj → Bool)
    (cont : Stage4View Proj → OracleComp (unifSpec + InternalSeededRerunSpec Digest32 Proj) (Option α))
    (B : Nat) {a : α} {cnt : Nat}
    (hmem : (some a, cnt) ∈ support (evalPureRew progDet N_max
      (firstSuccessRun (stage4RerunAt (v0.2.2.take b) ok cont) B))) :
    ∃ (ω1 : List Digest32) (v1 : Stage4View Proj) (cnt1 : Nat),
      ω1.length = N_max ∧
      (∀ t < b, ω0.getD t default = ω1.getD t default) ∧
      runView progDet ω1 = some v1 ∧
      ok v1 = true ∧
      (some a, cnt1) ∈ support (evalPureRew progDet N_max (cont v1)) := by
  obtain ⟨cnt', hTrial⟩ := support_evalPureRew_firstSuccess progDet N_max _ B hmem
  have hTake := runView_ans_take_eq progDet hQG hLen0 hRun0
  have hbLe : b ≤ N_max := le_trans (Nat.le_of_lt hb) hTake.1
  have hPrefEq : v0.2.2.take b = ω0.take b := hTake.2 b (Nat.le_of_lt hb)
  have hPrefLen : (v0.2.2.take b).length = b := by
    rw [hPrefEq, List.length_take_of_le (hLen0.symm ▸ hbLe)]
  have hDist := evalPureRew_stage4RerunAt progDet hQG hPrefLen hbLe ok cont
  have hmem' : (some a, cnt') ∈ support (do
      let tail ← sampleList (Ans := Digest32) (N_max - b)
      match runView progDet (v0.2.2.take b ++ tail) with
      | none => pure (none, 1)
      | some v' =>
          if ok v' = true then
            (fun q : Option α × Nat => (q.1, q.2 + 1)) <$> evalPureRew progDet N_max (cont v')
          else pure (none, 1)) := by
    rw [support_eq_of_evalDistEq hDist] at hTrial; exact hTrial
  simp only [support_bind, Set.mem_iUnion] at hmem'
  rcases hmem' with ⟨tail, hTailSupp, hBody⟩
  have hTailLen : tail.length = N_max - b := length_of_mem_support_sampleList (N_max - b) tail hTailSupp
  set ω1 := v0.2.2.take b ++ tail
  have hLen1 : ω1.length = N_max := by
    dsimp only [ω1]; rw [List.length_append, hPrefLen, hTailLen]; omega
  have hAgree : ∀ t < b, ω0.getD t default = ω1.getD t default := fun t ht => by
    dsimp only [ω1]; rw [hPrefEq]
    have htLen : t < (ω0.take b).length := by rw [List.length_take_of_le (hLen0.symm ▸ hbLe)]; exact ht
    rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_append_left htLen,
      List.getElem?_take_of_lt ht]
  cases hR1 : runView progDet ω1 with
  | none =>
      rw [hR1] at hBody; simp at hBody
  | some v1 =>
      rw [hR1] at hBody
      dsimp only at hBody
      by_cases hok1 : ok v1 = true
      · simp only [hok1, ↓reduceIte, support_map, Set.mem_image] at hBody
        rcases hBody with ⟨⟨opt1, cnt1⟩, hContMem, heq⟩
        simp only [Prod.mk.injEq] at heq
        rcases heq with ⟨rfl, _⟩
        exact ⟨ω1, v1, cnt1, hLen1, hAgree, hR1, hok1, hContMem⟩
      · simp only [hok1, ↓reduceIte, support_pure, Set.mem_singleton_iff, Prod.mk.injEq,
          reduceCtorEq, false_and] at hBody

/-- Unconditional `chainThroughC` agreement (ZERO `forbHit` needed!): if `tr0` and `tr1` agree on
`< tr0.sp.cSlot`, `tr0.sp.slotsThroughC` is strictly increasing, and `tr1` passes `stage4OkC` with
`tr0.sp.chainThroughC`, then `comm`, all `L[j]`, `R[j]`, and `rSchnorr` are identical. -/
lemma ipa_chainThroughC_agree
    {F Comm Jac CK StdInst RelInst G : Type}
    [FieldModel F] [TranscriptField F] [AddCommGroup G]
    [C : LawfulCommitmentCurve F Comm Jac CK StdInst RelInst G]
    {trOps : ROTranscriptOps F Comm}
    {hTrOps : LawfulROTranscriptOps F Comm C.ipaOps.affineIsOnCurve trOps}
    {side : String} {uIpa : Comm} {ck : CK} {k : Nat} (hk1 : 1 ≤ k)
    {detProver : OracleComp Sha256ROSpec (ROTranscript × Comm × Array F × F × IPAProof Comm F)}
    {ω0 ω1 : List Digest32} {v0 v1 : Stage4View (Array F × F × IPAProof Unit F)}
    (tr0 : IPAAcceptTrace hTrOps side uIpa ck k detProver ω0 v0)
    (tr1 : IPAAcceptTrace hTrOps side uIpa ck k detProver ω1 v1)
    (hagree : ∀ t < tr0.sp.cSlot, ω0.getD t default = ω1.getD t default)
    (hInc0 : listStrictlyInc tr0.sp.slotsThroughC = true)
    (hOk1 : stage4OkC (ipaDecodeStage4 k hTrOps.modLimbs hTrOps.ofCanonical
      hTrOps.fallbackZero hTrOps.fallbackOne) tr0.sp.cSlot tr0.sp.chainThroughC v1 = true) :
    tr0.comm = tr1.comm ∧
    (∀ j : Fin k, tr0.prf.L[j.val]'(tr0.L_size.symm ▸ j.isLt) = tr1.prf.L[j.val]'(tr1.L_size.symm ▸ j.isLt) ∧
      tr0.prf.R[j.val]'(tr0.R_size.symm ▸ j.isLt) = tr1.prf.R[j.val]'(tr1.R_size.symm ▸ j.isLt)) ∧
    tr0.prf.rSchnorr = tr1.prf.rSchnorr := by
  dsimp only [stage4OkC] at hOk1
  rw [tr1.decode_eq] at hOk1
  simp only [Bool.and_eq_true, beq_iff_eq] at hOk1
  obtain ⟨⟨hcEq, _⟩, hChEq⟩ := hOk1
  have hSlotsEq : tr0.sp.slotsThroughC = tr0.sp.chainThroughC := by
    simp [DecodedStage4.slotsThroughC, DecodedStage4.slotsThroughW, DecodedStage4.slotsThroughAlpha,
      DecodedStage4.chainThroughC, tr0.sp_fields.1, tr0.sp_fields.2.1]
  rw [hSlotsEq] at hInc0
  have hwEq : tr1.sp.wSlot = tr0.sp.wSlot := by
    have h := congrArg (fun l => l[0]?.getD 0) hChEq
    simpa [DecodedStage4.chainThroughC] using h
  have huEq : ∀ j : Fin k, tr1.sp.uSlots j = tr0.sp.uSlots j := fun j => by
    have h := congrArg (fun l => l[j.val + 1]?.getD 0) hChEq
    dsimp only [DecodedStage4.chainThroughC] at h
    have hfin : (List.finRange k)[j.val]? = some j := by
      rw [List.getElem?_eq_getElem (by simp), List.getElem_finRange]; simp
    simp only [List.cons_append, List.getElem?_cons_succ,
      List.getElem?_append_left (by simp : j.val < ((List.finRange k).map tr1.sp.uSlots).length),
      List.getElem?_append_left (by simp : j.val < ((List.finRange k).map tr0.sp.uSlots).length),
      List.getElem?_map, hfin, Option.map_some, Option.getD_some] at h
    exact h
  have hGetEnd : tr0.sp.chainThroughC[k + 1]'(by simp [DecodedStage4.chainThroughC]) = tr0.sp.cSlot := by
    simp [DecodedStage4.chainThroughC, List.getElem_append_right]
  have hwLt : tr0.sp.wSlot < tr0.sp.cSlot := by
    have h := listStrictlyInc_getElem_lt _ hInc0 (i := 0) (j := k + 1)
      (by simp [DecodedStage4.chainThroughC]) (by simp [DecodedStage4.chainThroughC]) (by omega)
    rw [hGetEnd] at h
    simpa [DecodedStage4.chainThroughC] using h
  have huLt : ∀ j : Fin k, tr0.sp.uSlots j < tr0.sp.cSlot := fun j => by
    have h := listStrictlyInc_getElem_lt _ hInc0 (i := j.val + 1) (j := k + 1)
      (by simp [DecodedStage4.chainThroughC]) (by simp [DecodedStage4.chainThroughC]) (by omega)
    have hGetJ : tr0.sp.chainThroughC[j.val + 1]'(by simp [DecodedStage4.chainThroughC]) =
        tr0.sp.uSlots j := by
      simp [DecodedStage4.chainThroughC,
        List.getElem_append_left (by simp : j.val < ((List.finRange k).map tr0.sp.uSlots).length)]
    rw [hGetJ, hGetEnd] at h; exact h
  have hComm : tr0.comm = tr1.comm :=
    (ipa_wSlot_agree_statement tr0 tr1 (fun t ht => hagree t (lt_trans ht hwLt)) rfl hwEq).1
  have hLR : ∀ j : Fin k, tr0.prf.L[j.val]'(tr0.L_size.symm ▸ j.isLt) = tr1.prf.L[j.val]'(tr1.L_size.symm ▸ j.isLt) ∧
      tr0.prf.R[j.val]'(tr0.R_size.symm ▸ j.isLt) = tr1.prf.R[j.val]'(tr1.R_size.symm ▸ j.isLt) := fun j => by
    have hqU : tr0.qU j = tr1.qU j := detEval_birth_unique_agree (fun _ d => d) default ω0 ω1
      (tr0.sp.uSlots j) (fun t ht => hagree t (lt_trans ht (huLt j)))
      (ipaProgDet (C := C) trOps side (some uIpa) ck k detProver) ∅ (fun _ => none) #[]
      (Nat.zero_le _) (fun _ _ h => by cases h) (tr0.qU j) (tr1.qU j)
      (tr0.qU_birth j) (huEq j ▸ tr1.qU_birth j)
    exact ipa_qU_eq_imp_LR_eq tr0 tr1 j hqU
  have hqC : tr0.qC = tr1.qC := detEval_birth_unique_agree (fun _ d => d) default ω0 ω1
    tr0.sp.cSlot hagree
    (ipaProgDet (C := C) trOps side (some uIpa) ck k detProver) ∅ (fun _ => none) #[]
    (Nat.zero_le _) (fun _ _ h => by cases h) tr0.qC tr1.qC
    tr0.qC_birth (hcEq ▸ tr1.qC_birth)
  exact ⟨hComm, hLR, ipa_qC_eq_imp_rS_eq hk1 tr0 tr1 hqC⟩

/-- Unconditional `chainThroughU j` agreement (ZERO `forbHit` needed!): if `tr0` and `tr1` agree on
`< tr0.sp.uSlots j`, `tr0.sp.slotsThroughU j` is strictly increasing, and `tr1` passes `stage4OkU j`
with `tr0.sp.chainThroughU j`, then `comm` and all `(L[i], R[i])` for `i ≤ j` are identical. -/
lemma ipa_chainThroughU_agree
    {F Comm Jac CK StdInst RelInst G : Type}
    [FieldModel F] [TranscriptField F] [AddCommGroup G]
    [C : LawfulCommitmentCurve F Comm Jac CK StdInst RelInst G]
    {trOps : ROTranscriptOps F Comm}
    {hTrOps : LawfulROTranscriptOps F Comm C.ipaOps.affineIsOnCurve trOps}
    {side : String} {uIpa : Comm} {ck : CK} {k : Nat}
    {detProver : OracleComp Sha256ROSpec (ROTranscript × Comm × Array F × F × IPAProof Comm F)}
    {ω0 ω1 : List Digest32} {v0 v1 : Stage4View (Array F × F × IPAProof Unit F)}
    (tr0 : IPAAcceptTrace hTrOps side uIpa ck k detProver ω0 v0)
    (tr1 : IPAAcceptTrace hTrOps side uIpa ck k detProver ω1 v1)
    (j : Fin k)
    (hagree : ∀ t < tr0.sp.uSlots j, ω0.getD t default = ω1.getD t default)
    (hInc0 : listStrictlyInc (tr0.sp.slotsThroughU j) = true)
    (hOk1 : stage4OkU (ipaDecodeStage4 k hTrOps.modLimbs hTrOps.ofCanonical
      hTrOps.fallbackZero hTrOps.fallbackOne) j (tr0.sp.uSlots j) (tr0.sp.chainThroughU j) v1 = true) :
    tr0.comm = tr1.comm ∧
    ∀ i : Fin k, i ≤ j →
      tr0.prf.L[i.val]'(tr0.L_size.symm ▸ i.isLt) = tr1.prf.L[i.val]'(tr1.L_size.symm ▸ i.isLt) ∧
      tr0.prf.R[i.val]'(tr0.R_size.symm ▸ i.isLt) = tr1.prf.R[i.val]'(tr1.R_size.symm ▸ i.isLt) := by
  dsimp only [stage4OkU] at hOk1
  rw [tr1.decode_eq] at hOk1
  simp only [Bool.and_eq_true, beq_iff_eq] at hOk1
  obtain ⟨⟨_, _⟩, hChEq⟩ := hOk1
  have hSlotsEq : tr0.sp.slotsThroughU j = tr0.sp.chainThroughU j := by
    simp [DecodedStage4.slotsThroughU, DecodedStage4.slotsThroughW, DecodedStage4.slotsThroughAlpha,
      DecodedStage4.chainThroughU, tr0.sp_fields.1, tr0.sp_fields.2.1]
  rw [hSlotsEq] at hInc0
  have hwEq : tr1.sp.wSlot = tr0.sp.wSlot := by
    have h := congrArg (fun l => l[0]?.getD 0) hChEq
    simpa [DecodedStage4.chainThroughU] using h
  have huEq : ∀ i : Fin k, i ≤ j → tr1.sp.uSlots i = tr0.sp.uSlots i := fun i hij => by
    have h := congrArg (fun l => l[i.val + 1]?.getD 0) hChEq
    dsimp only [DecodedStage4.chainThroughU] at h
    have hiLt : i.val < j.val + 1 := Nat.lt_succ_of_le hij
    have hfin : (List.finRange (j.val + 1))[i.val]? = some ⟨i.val, hiLt⟩ := by
      rw [List.getElem?_eq_getElem (by simp [hiLt]), List.getElem_finRange]; simp
    simp only [List.getElem?_cons_succ, List.getElem?_map,
      hfin, Option.map_some, Option.getD_some, Fin.eta] at h
    exact h
  have hwLt : tr0.sp.wSlot < tr0.sp.uSlots j := by
    have h := listStrictlyInc_getElem_lt _ hInc0 (i := 0) (j := j.val + 1)
      (by simp [DecodedStage4.chainThroughU]) (by simp [DecodedStage4.chainThroughU]) (by omega)
    simpa [DecodedStage4.chainThroughU] using h
  have huLe : ∀ i : Fin k, i ≤ j → tr0.sp.uSlots i ≤ tr0.sp.uSlots j := fun i hij => by
    by_cases heq : i = j
    · subst heq; exact le_rfl
    · have hlt : i.val < j.val := lt_of_le_of_ne hij (fun h => heq (Fin.ext h))
      have h := listStrictlyInc_getElem_lt _ hInc0 (i := i.val + 1) (j := j.val + 1)
        (by simp [DecodedStage4.chainThroughU]; omega) (by simp [DecodedStage4.chainThroughU]) (by omega)
      simp only [DecodedStage4.chainThroughU, List.getElem_cons_succ, List.getElem_map,
        List.getElem_finRange, Fin.val_cast, Fin.eta] at h
      exact Nat.le_of_lt h
  have hComm : tr0.comm = tr1.comm :=
    (ipa_wSlot_agree_statement tr0 tr1 (fun t ht => hagree t (lt_trans ht hwLt)) rfl hwEq).1
  refine ⟨hComm, fun i hij => ?_⟩
  have hqU : tr0.qU i = tr1.qU i := detEval_birth_unique_agree (fun _ d => d) default ω0 ω1
    (tr0.sp.uSlots i) (fun t ht => hagree t (lt_of_lt_of_le ht (huLe i hij)))
    (ipaProgDet (C := C) trOps side (some uIpa) ck k detProver) ∅ (fun _ => none) #[]
    (Nat.zero_le _) (fun _ _ h => by cases h) (tr0.qU i) (tr1.qU i)
    (tr0.qU_birth i) (huEq i hij ▸ tr1.qU_birth i)
  exact ipa_qU_eq_imp_LR_eq tr0 tr1 i hqU

lemma validStage4LinOut_congr_le
    {F Comm Jac CK StdInst RelInst G : Type}
    [FieldModel F] [TranscriptField F] [AddCommGroup G]
    [C : LawfulCommitmentCurve F Comm Jac CK StdInst RelInst G]
    [Module F G]
    (ck : CK) (uIpa : Comm) {k : Nat} (hlen : 2 ^ k ≤ (C.ckGens ck).size)
    (comm0 comm1 rS0 rS1 : G) (L0 L1 R0 R1 : Fin k → G) (j : Fin k)
    (o : Stage4LinOut F k)
    (hV : ValidStage4LinOut ck uIpa hlen comm1 rS1 L1 R1 o)
    (hc0 : o.cInv = 0)
    (hgt0 : ∀ i : Fin k, j < i → o.uL i = 0 ∧ o.uR i = 0)
    (hComm : comm1 = comm0)
    (hLe : ∀ i : Fin k, i ≤ j → L1 i = L0 i ∧ R1 i = R0 i) :
    ValidStage4LinOut ck uIpa hlen comm0 rS0 L0 R0 o := by
  refine ⟨hV.1, ?_⟩
  rw [hV.2, hComm, hc0, zero_smul, zero_smul]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases hij : i ≤ j
  · rw [(hLe i hij).1, (hLe i hij).2]
  · have hlt : j < i := lt_of_not_ge hij
    rw [(hgt0 i hlt).1, (hgt0 i hlt).2]; simp

lemma ipa_stage4SolveBase_sound
    {F Comm Jac CK StdInst RelInst G : Type}
    [FieldModel F] [TranscriptField F] [AddCommGroup G]
    [C : LawfulCommitmentCurve F Comm Jac CK StdInst RelInst G]
    {trOps : ROTranscriptOps F Comm}
    {hTrOps : LawfulROTranscriptOps F Comm C.ipaOps.affineIsOnCurve trOps}
    {side : String} {uIpa : Comm} {ck : CK}
    (hKey : LawfulCommitmentKey (C := C) ck)
    {k : Nat} (hk1 : 1 ≤ k) (hk62 : k ≤ 62) (hlen : 2 ^ k ≤ (C.ckGens ck).size)
    {detProver : OracleComp Sha256ROSpec (ROTranscript × Comm × Array F × F × IPAProof Comm F)}
    {ω : List Digest32} {v : Stage4View (Array F × F × IPAProof Unit F)}
    (tr : IPAAcceptTrace hTrOps side uIpa ck k detProver ω v)
    {o : Stage4LinOut F k}
    (hBase : stage4SolveBase (ipaDecodeStage4 k hTrOps.modLimbs hTrOps.ofCanonical
      hTrOps.fallbackZero hTrOps.fallbackOne) v = some o) :
    letI : Module F G := FieldModel.moduleOfOrderDvd hKey.order_dvd
    ValidStage4LinOut ck uIpa hlen (C.toG tr.comm) (C.toG tr.prf.rSchnorr)
      (fun j => C.toG (tr.prf.L[j.val]'(tr.L_size.symm ▸ j.isLt)))
      (fun j => C.toG (tr.prf.R[j.val]'(tr.R_size.symm ▸ j.isLt))) o := by
  let : Module F G := FieldModel.moduleOfOrderDvd hKey.order_dvd
  dsimp only [stage4SolveBase] at hBase
  rw [tr.decode_eq] at hBase
  dsimp only [bind, Option.bind] at hBase
  by_cases hbad : (tr.sp.c == 0 || tr.sp.rU.size != k || !listStrictlyInc tr.sp.slotsThroughC) = true
  · simp [hbad] at hBase
  · simp only [hbad] at hBase
    simp only [Bool.or_eq_true, beq_iff_eq, bne_iff_ne, Bool.not_eq_true', not_or] at hbad
    have hc0 : tr.sp.c ≠ 0 := hbad.1.1
    have hrU : tr.sp.rU.size = k := by
      have := hbad.1.2; simpa using this
    have hL_ofFn : Array.ofFn (fun j : Fin k => tr.prf.L[j.val]'(tr.L_size.symm ▸ j.isLt)) = tr.prf.L := by
      refine Array.ext (by simp [tr.L_size]) fun i hi1 hi2 => by simp
    have hR_ofFn : Array.ofFn (fun j : Fin k => tr.prf.R[j.val]'(tr.R_size.symm ▸ j.isLt)) = tr.prf.R := by
      refine Array.ext (by simp [tr.R_size]) fun i hi1 hi2 => by simp
    have hGrp := ipaAcceptsAtChallenges_group_eq hKey (FieldModel.moduleOfOrderDvd hKey.order_dvd) rfl
      uIpa tr.comm tr.rPoint tr.vEval hk1 hk62 tr.rPoint_size hlen
      (fun j : Fin k => tr.prf.L[j.val]'(tr.L_size.symm ▸ j.isLt))
      (fun j : Fin k => tr.prf.R[j.val]'(tr.R_size.symm ▸ j.isLt))
      tr.prf.rSchnorr tr.sp.w tr.sp.c tr.prf.z1 tr.prf.z2 tr.sp.us
      tr.uIpa_on tr.comm_on tr.ckH_on tr.L_on tr.R_on tr.rS_on tr.us_ne
      (by rw [hL_ofFn, hR_ofFn]; exact tr.accepts)
    have hHeq :
        let usArr := Array.ofFn tr.sp.us
        let rawA := foldGenScalars tr.sp.z1 usArr (batchInvert usArr)
        tr.sp.c • C.toG tr.comm +
          tr.sp.c • (∑ j : Fin k, ((tr.sp.us j * tr.sp.us j) • C.toG (tr.prf.L[j.val]'(tr.L_size.symm ▸ j.isLt)) +
            ((tr.sp.us j)⁻¹ * (tr.sp.us j)⁻¹) • C.toG (tr.prf.R[j.val]'(tr.R_size.symm ▸ j.isLt)))) +
          C.toG tr.prf.rSchnorr =
        (∑ i : Fin (2 ^ k), (rawA.getD i.val 0) • C.toG ((C.ckGens ck)[i.val]'(lt_of_lt_of_le i.isLt hlen))) +
          tr.sp.z2 • C.toG (C.ckH ck) +
          ((MLE.innerProd rawA (EqPoly.evals tr.sp.rU) - tr.sp.c * (tr.sp.wU + tr.sp.alpha * tr.sp.eU)) * tr.sp.w) •
            C.toG uIpa := by
      rw [tr.sp_fields.2.2.1, tr.sp_fields.2.2.2.1, tr.sp_fields.2.2.2.2.1, tr.sp_fields.2.2.2.2.2.1,
        tr.sp_fields.2.2.2.2.2.2.1, tr.sp_fields.2.2.2.2.2.2.2]
      simpa using hGrp.symm
    have hSnd := stage4SolveBase_sound ck uIpa hlen (C.toG tr.comm) (C.toG tr.prf.rSchnorr)
      (fun j => C.toG (tr.prf.L[j.val]'(tr.L_size.symm ▸ j.isLt)))
      (fun j => C.toG (tr.prf.R[j.val]'(tr.R_size.symm ▸ j.isLt)))
      tr.sp hc0 hrU hHeq
    simp only [Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at hBase
    subst hBase
    exact hSnd

lemma ipa_stage4SolveC_sound
    {F Comm Jac CK StdInst RelInst G : Type}
    [FieldModel F] [TranscriptField F] [AddCommGroup G]
    [C : LawfulCommitmentCurve F Comm Jac CK StdInst RelInst G]
    {trOps : ROTranscriptOps F Comm}
    {hTrOps : LawfulROTranscriptOps F Comm C.ipaOps.affineIsOnCurve trOps}
    {side : String} {uIpa : Comm} {ck : CK}
    (hKey : LawfulCommitmentKey (C := C) ck)
    {k N_max B : Nat} (hk1 : 1 ≤ k) (hk62 : k ≤ 62) (hlen : 2 ^ k ≤ (C.ckGens ck).size)
    {detProver : OracleComp Sha256ROSpec (ROTranscript × Comm × Array F × F × IPAProof Comm F)}
    (hQG : (ipaProgDet (C := C) trOps side (some uIpa) ck k detProver).IsTotalQueryBound N_max)
    {ω0 : List Digest32} (hLen0 : ω0.length = N_max)
    {v0 : Stage4View (Array F × F × IPAProof Unit F)}
    (hRun0 : runView (ipaProgDet (C := C) trOps side (some uIpa) ck k detProver) ω0 = some v0)
    (tr0 : IPAAcceptTrace hTrOps side uIpa ck k detProver ω0 v0)
    {o : Stage4LinOut F k} {cnt : Nat}
    (hmem : (some o, cnt) ∈ support (evalPureRew
      (ipaProgDet (C := C) trOps side (some uIpa) ck k detProver) N_max
      (stage4SolveC (ipaDecodeStage4 k hTrOps.modLimbs hTrOps.ofCanonical
        hTrOps.fallbackZero hTrOps.fallbackOne) B v0))) :
    letI : Module F G := FieldModel.moduleOfOrderDvd hKey.order_dvd
    ValidStage4LinOut ck uIpa hlen (C.toG tr0.comm) (C.toG tr0.prf.rSchnorr)
      (fun j => C.toG (tr0.prf.L[j.val]'(tr0.L_size.symm ▸ j.isLt)))
      (fun j => C.toG (tr0.prf.R[j.val]'(tr0.R_size.symm ▸ j.isLt))) o ∧
    o.cInv = 0 := by
  let : Module F G := FieldModel.moduleOfOrderDvd hKey.order_dvd
  set decode := ipaDecodeStage4 k hTrOps.modLimbs hTrOps.ofCanonical hTrOps.fallbackZero hTrOps.fallbackOne
  set progDet := ipaProgDet (C := C) trOps side (some uIpa) ck k detProver
  have hDec0 : decode v0 = some tr0.sp := tr0.decode_eq
  dsimp only [stage4SolveC] at hmem
  rw [hDec0] at hmem
  dsimp only at hmem
  by_cases hguard : (tr0.sp.cSlot < v0.2.2.length && listStrictlyInc tr0.sp.slotsThroughC) = true
  · simp only [hguard, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hmem
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hguard
    cases hB0 : stage4SolveBase decode v0 with
    | none => simp [hB0, evalPureRew_pure] at hmem
    | some o0 =>
        rw [hB0] at hmem
        dsimp only at hmem
        rw [evalPureRew_bind] at hmem
        simp only [support_bind, Set.mem_iUnion] at hmem
        rcases hmem with ⟨⟨opt1, c1⟩, h1, h2⟩
        cases opt1 with
        | none =>
            rw [evalPureRew_pure] at h2
            simp at h2
        | some o1 =>
            by_cases heqC : (o0.cInv == o1.cInv) = true
            · simp [heqC, evalPureRew_pure] at h2
            · simp only [heqC, Bool.false_eq_true, ↓reduceIte, evalPureRew_pure,
                support_pure, Set.mem_singleton_iff] at h2
              rcases h2 with ⟨_, rfl, heq⟩
              simp only [Prod.mk.injEq, Option.some.injEq] at heq
              rcases heq with ⟨hoEq, _⟩
              obtain ⟨ω1, v1, _, _, hAgree, hRun1, hOk1, hCont1⟩ :=
                support_evalPureRew_firstSuccess_rerun progDet hQG hLen0 hRun0 hguard.1 _ _ B h1
              rw [evalPureRew_pure, support_pure, Set.mem_singleton_iff, Prod.mk.injEq] at hCont1
              obtain ⟨tr1⟩ := ipaProgDet_accept_trace hTrOps side uIpa ck hk1 detProver ω1 v1 hRun1
              have hV0 := ipa_stage4SolveBase_sound hKey hk1 hk62 hlen tr0 hB0
              have hV1' := ipa_stage4SolveBase_sound hKey hk1 hk62 hlen tr1 hCont1.1.symm
              obtain ⟨hComm, hLR, hrS⟩ := ipa_chainThroughC_agree hk1 tr0 tr1 hAgree hguard.2 hOk1
              have hV1 : ValidStage4LinOut ck uIpa hlen (C.toG tr0.comm) (C.toG tr0.prf.rSchnorr)
                  (fun j => C.toG (tr0.prf.L[j.val]'(tr0.L_size.symm ▸ j.isLt)))
                  (fun j => C.toG (tr0.prf.R[j.val]'(tr0.R_size.symm ▸ j.isLt))) o1 := by
                have hLfun : (fun j : Fin k => C.toG (tr1.prf.L[j.val]'(tr1.L_size.symm ▸ j.isLt))) =
                    (fun j : Fin k => C.toG (tr0.prf.L[j.val]'(tr0.L_size.symm ▸ j.isLt))) :=
                  funext fun j => congrArg C.toG (hLR j).1.symm
                have hRfun : (fun j : Fin k => C.toG (tr1.prf.R[j.val]'(tr1.R_size.symm ▸ j.isLt))) =
                    (fun j : Fin k => C.toG (tr0.prf.R[j.val]'(tr0.R_size.symm ▸ j.isLt))) :=
                  funext fun j => congrArg C.toG (hLR j).2.symm
                rw [hComm, hrS, ← hLfun, ← hRfun]; exact hV1'
              have hneC : o0.cInv ≠ o1.cInv := by simpa [beq_iff_eq] using heqC
              exact hoEq ▸ stage4SolveC_comb_sound ck uIpa hlen _ _ _ _ o0 o1 hV0 hV1 hneC
  · have hgF : (tr0.sp.cSlot < v0.2.2.length && listStrictlyInc tr0.sp.slotsThroughC) = false :=
      Bool.eq_false_iff.mpr hguard
    simp [hgF, evalPureRew_pure] at hmem

lemma ipa_stage4SolveU_sound
    {F Comm Jac CK StdInst RelInst G : Type}
    [FieldModel F] [TranscriptField F] [AddCommGroup G]
    [C : LawfulCommitmentCurve F Comm Jac CK StdInst RelInst G]
    {trOps : ROTranscriptOps F Comm}
    {hTrOps : LawfulROTranscriptOps F Comm C.ipaOps.affineIsOnCurve trOps}
    {side : String} {uIpa : Comm} {ck : CK}
    (hKey : LawfulCommitmentKey (C := C) ck)
    {k N_max B : Nat} (hk1 : 1 ≤ k) (hk62 : k ≤ 62) (hlen : 2 ^ k ≤ (C.ckGens ck).size)
    {detProver : OracleComp Sha256ROSpec (ROTranscript × Comm × Array F × F × IPAProof Comm F)}
    (hQG : (ipaProgDet (C := C) trOps side (some uIpa) ck k detProver).IsTotalQueryBound N_max) :
    ∀ (rem : Nat), rem ≤ k →
      ∀ {ω0 : List Digest32}, ω0.length = N_max →
      ∀ {v0 : Stage4View (Array F × F × IPAProof Unit F)},
        runView (ipaProgDet (C := C) trOps side (some uIpa) ck k detProver) ω0 = some v0 →
        ∀ (tr0 : IPAAcceptTrace hTrOps side uIpa ck k detProver ω0 v0)
          {o : Stage4LinOut F k} {cnt : Nat},
          (some o, cnt) ∈ support (evalPureRew
            (ipaProgDet (C := C) trOps side (some uIpa) ck k detProver) N_max
            (stage4SolveU (ipaDecodeStage4 k hTrOps.modLimbs hTrOps.ofCanonical
              hTrOps.fallbackZero hTrOps.fallbackOne) B rem v0)) →
          letI : Module F G := FieldModel.moduleOfOrderDvd hKey.order_dvd
          ValidStage4LinOut ck uIpa hlen (C.toG tr0.comm) (C.toG tr0.prf.rSchnorr)
            (fun j => C.toG (tr0.prf.L[j.val]'(tr0.L_size.symm ▸ j.isLt)))
            (fun j => C.toG (tr0.prf.R[j.val]'(tr0.R_size.symm ▸ j.isLt))) o ∧
          o.cInv = 0 ∧
          (∀ i : Fin k, k - rem ≤ i.val → o.uL i = 0 ∧ o.uR i = 0) := by
  let : Module F G := FieldModel.moduleOfOrderDvd hKey.order_dvd
  set decode := ipaDecodeStage4 k hTrOps.modLimbs hTrOps.ofCanonical hTrOps.fallbackZero hTrOps.fallbackOne
  set progDet := ipaProgDet (C := C) trOps side (some uIpa) ck k detProver
  intro rem
  induction rem with
  | zero =>
      intro _ ω0 hLen0 v0 hRun0 tr0 o cnt hmem
      obtain ⟨hV, hc0⟩ := ipa_stage4SolveC_sound hKey hk1 hk62 hlen hQG hLen0 hRun0 tr0 hmem
      exact ⟨hV, hc0, fun i hi => by omega⟩
  | succ rem' ih =>
      intro hrem ω0 hLen0 v0 hRun0 tr0 o cnt hmem
      have hlt : rem' < k := by omega
      let j : Fin k := ⟨k - 1 - rem', by omega⟩
      have hDec0 : decode v0 = some tr0.sp := tr0.decode_eq
      dsimp only [stage4SolveU] at hmem
      simp only [hlt, ↓reduceDIte] at hmem
      rw [hDec0] at hmem
      dsimp only at hmem
      by_cases hguard : (tr0.sp.uSlots ⟨k - 1 - rem', by omega⟩ < v0.2.2.length &&
          listStrictlyInc (tr0.sp.slotsThroughU ⟨k - 1 - rem', by omega⟩)) = true
      · simp only [hguard, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hmem
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hguard
        rw [evalPureRew_bind] at hmem
        simp only [support_bind, Set.mem_iUnion] at hmem
        rcases hmem with ⟨⟨opt0, c0⟩, h0mem, h0cont⟩
        cases opt0 with
        | none =>
            rw [evalPureRew_pure] at h0cont
            simp at h0cont
        | some o0 =>
            simp only [] at h0cont
            rcases h0cont with ⟨⟨optOut, cntOut⟩, h1run, heq0⟩
            simp only [support_pure, Set.mem_singleton_iff, Prod.mk.injEq] at heq0
            rcases heq0 with ⟨rfl, _⟩
            rw [evalPureRew_bind] at h1run
            simp only [support_bind, Set.mem_iUnion] at h1run
            rcases h1run with ⟨⟨opt1, c1⟩, h1mem, h1cont⟩
            cases opt1 with
            | none =>
                rw [evalPureRew_pure] at h1cont
                simp at h1cont
            | some o1 =>
                simp only [] at h1cont
                rcases h1cont with ⟨⟨optOut1, cntOut1⟩, h2run, heq1⟩
                simp only [support_pure, Set.mem_singleton_iff, Prod.mk.injEq] at heq1
                rcases heq1 with ⟨rfl, _⟩
                by_cases hdet01 : (o0.uL j * o1.uR j - o1.uL j * o0.uR j == 0) = true
                · have hdet01' : (o0.uL ⟨k - 1 - rem', by omega⟩ * o1.uR ⟨k - 1 - rem', by omega⟩ -
                      o1.uL ⟨k - 1 - rem', by omega⟩ * o0.uR ⟨k - 1 - rem', by omega⟩ == 0) = true := hdet01
                  simp only [hdet01', ↓reduceIte, evalPureRew_pure, support_pure,
                    Set.mem_singleton_iff, Prod.mk.injEq] at h2run
                  cases h2run.1
                · have hdet01' : (o0.uL ⟨k - 1 - rem', by omega⟩ * o1.uR ⟨k - 1 - rem', by omega⟩ -
                      o1.uL ⟨k - 1 - rem', by omega⟩ * o0.uR ⟨k - 1 - rem', by omega⟩ == 0) = false :=
                    Bool.eq_false_iff.mpr hdet01
                  simp only [hdet01', Bool.false_eq_true, ↓reduceIte, evalPureRew_bind,
                    support_bind, Set.mem_iUnion] at h2run
                  rcases h2run with ⟨⟨opt2, c2⟩, h2mem, h2cont⟩
                  cases opt2 with
                  | none =>
                      rw [evalPureRew_pure] at h2cont
                      simp at h2cont
                  | some o2 =>
                      let det01 := o0.uL j * o1.uR j - o1.uL j * o0.uR j
                      let det12 := o1.uL j * o2.uR j - o2.uL j * o1.uR j
                      let det20 := o2.uL j * o0.uR j - o0.uL j * o2.uR j
                      let det := det12 + det20 + det01
                      by_cases hdet0 : (det == 0) = true
                      · dsimp only at h2cont
                        have hdet0' : (o1.uL ⟨k - 1 - rem', by omega⟩ * o2.uR ⟨k - 1 - rem', by omega⟩ -
                            o2.uL ⟨k - 1 - rem', by omega⟩ * o1.uR ⟨k - 1 - rem', by omega⟩ +
                            (o2.uL ⟨k - 1 - rem', by omega⟩ * o0.uR ⟨k - 1 - rem', by omega⟩ -
                              o0.uL ⟨k - 1 - rem', by omega⟩ * o2.uR ⟨k - 1 - rem', by omega⟩) +
                            (o0.uL ⟨k - 1 - rem', by omega⟩ * o1.uR ⟨k - 1 - rem', by omega⟩ -
                              o1.uL ⟨k - 1 - rem', by omega⟩ * o0.uR ⟨k - 1 - rem', by omega⟩) == 0) = true := hdet0
                        simp only [hdet0', ↓reduceIte, evalPureRew_pure, 
                          support_pure, Set.mem_singleton_iff, Prod.mk.injEq] at h2cont
                        rcases h2cont with ⟨_, rfl, hoEq, _⟩
                        cases hoEq
                      · have hdet_ne : det ≠ 0 := by simpa [beq_iff_eq] using hdet0
                        dsimp only at h2cont
                        have hdet0' : (o1.uL ⟨k - 1 - rem', by omega⟩ * o2.uR ⟨k - 1 - rem', by omega⟩ -
                            o2.uL ⟨k - 1 - rem', by omega⟩ * o1.uR ⟨k - 1 - rem', by omega⟩ +
                            (o2.uL ⟨k - 1 - rem', by omega⟩ * o0.uR ⟨k - 1 - rem', by omega⟩ -
                              o0.uL ⟨k - 1 - rem', by omega⟩ * o2.uR ⟨k - 1 - rem', by omega⟩) +
                            (o0.uL ⟨k - 1 - rem', by omega⟩ * o1.uR ⟨k - 1 - rem', by omega⟩ -
                              o1.uL ⟨k - 1 - rem', by omega⟩ * o0.uR ⟨k - 1 - rem', by omega⟩) == 0) = false :=
                          Bool.eq_false_iff.mpr hdet0
                        simp only [hdet0', Bool.false_eq_true, ↓reduceIte, evalPureRew_pure,
                          support_pure, Set.mem_singleton_iff, Prod.mk.injEq] at h2cont
                        rcases h2cont with ⟨_, rfl, hoEq, _⟩
                        simp only [Option.some.injEq] at hoEq
                        -- Soundness of `o0`, `o1`, `o2` via IH + `ipa_chainThroughU_agree`
                        obtain ⟨hV0, hc0, hgt0⟩ := ih (by omega) hLen0 hRun0 tr0 h0mem
                        obtain ⟨ω1, v1, cnt1, hLen1, hAgree1, hRun1, hOk1, hCont1⟩ :=
                          support_evalPureRew_firstSuccess_rerun progDet hQG hLen0 hRun0 hguard.1 _ _ B h1mem
                        obtain ⟨tr1⟩ := ipaProgDet_accept_trace hTrOps side uIpa ck hk1 detProver ω1 v1 hRun1
                        obtain ⟨hV1', hc1, hgt1⟩ := ih (by omega) hLen1 hRun1 tr1 hCont1
                        obtain ⟨hComm1, hLR1⟩ := ipa_chainThroughU_agree tr0 tr1 j hAgree1 hguard.2 hOk1
                        have hV1 := validStage4LinOut_congr_le ck uIpa hlen
                          (C.toG tr0.comm) (C.toG tr1.comm) (C.toG tr0.prf.rSchnorr) (C.toG tr1.prf.rSchnorr)
                          (fun i => C.toG (tr0.prf.L[i.val]'(tr0.L_size.symm ▸ i.isLt)))
                          (fun i => C.toG (tr1.prf.L[i.val]'(tr1.L_size.symm ▸ i.isLt)))
                          (fun i => C.toG (tr0.prf.R[i.val]'(tr0.R_size.symm ▸ i.isLt)))
                          (fun i => C.toG (tr1.prf.R[i.val]'(tr1.R_size.symm ▸ i.isLt)))
                          j o1 hV1' hc1 (fun i hi => hgt1 i (by have hi' : j.val < i.val := hi; dsimp only [j] at hi'; omega))
                          (congrArg C.toG hComm1.symm)
                          (fun i hij => ⟨congrArg C.toG (hLR1 i hij).1.symm, congrArg C.toG (hLR1 i hij).2.symm⟩)
                        obtain ⟨ω2, v2, cnt2, hLen2, hAgree2, hRun2, hOk2, hCont2⟩ :=
                          support_evalPureRew_firstSuccess_rerun progDet hQG hLen0 hRun0 hguard.1 _ _ B h2mem
                        obtain ⟨tr2⟩ := ipaProgDet_accept_trace hTrOps side uIpa ck hk1 detProver ω2 v2 hRun2
                        obtain ⟨hV2', hc2, hgt2⟩ := ih (by omega) hLen2 hRun2 tr2 hCont2
                        obtain ⟨hComm2, hLR2⟩ := ipa_chainThroughU_agree tr0 tr2 j hAgree2 hguard.2 hOk2
                        have hV2 := validStage4LinOut_congr_le ck uIpa hlen
                          (C.toG tr0.comm) (C.toG tr2.comm) (C.toG tr0.prf.rSchnorr) (C.toG tr2.prf.rSchnorr)
                          (fun i => C.toG (tr0.prf.L[i.val]'(tr0.L_size.symm ▸ i.isLt)))
                          (fun i => C.toG (tr2.prf.L[i.val]'(tr2.L_size.symm ▸ i.isLt)))
                          (fun i => C.toG (tr0.prf.R[i.val]'(tr0.R_size.symm ▸ i.isLt)))
                          (fun i => C.toG (tr2.prf.R[i.val]'(tr2.R_size.symm ▸ i.isLt)))
                          j o2 hV2' hc2 (fun i hi => hgt2 i (by have hi' : j.val < i.val := hi; dsimp only [j] at hi'; omega))
                          (congrArg C.toG hComm2.symm)
                          (fun i hij => ⟨congrArg C.toG (hLR2 i hij).1.symm, congrArg C.toG (hLR2 i hij).2.symm⟩)
                        obtain ⟨hVout, hcOut, hGeOut⟩ := stage4SolveU_comb_sound ck uIpa hlen _ _ _ _ j o0 o1 o2
                          hV0 hV1 hV2 hc0 hc1 hc2
                          (fun i hi => hgt0 i (by have hi' : j.val < i.val := hi; dsimp only [j] at hi'; omega))
                          (fun i hi => hgt1 i (by have hi' : j.val < i.val := hi; dsimp only [j] at hi'; omega))
                          (fun i hi => hgt2 i (by have hi' : j.val < i.val := hi; dsimp only [j] at hi'; omega))
                          hdet_ne
                        rw [hoEq]
                        exact ⟨hVout, hcOut, fun i hi => hGeOut i (by dsimp only [j]; exact Fin.mk_le_mk.mpr (by omega))⟩
      · have hgF : (tr0.sp.uSlots ⟨k - 1 - rem', by omega⟩ < v0.2.2.length &&
            listStrictlyInc (tr0.sp.slotsThroughU ⟨k - 1 - rem', by omega⟩)) = false :=
          Bool.eq_false_iff.mpr hguard
        simp [hgF, evalPureRew_pure] at hmem

end IPAAux

/-- Unconditional deterministic soundness of `stage4SolveW` on `ipaProgDet` (ZERO `forbHit` needed
on `ω0` or any rerun!): every `some res` in the support of `evalPureRew` is either a valid
commitment + MLE opening (`.single a r`) or a non-zero discrete-log relation on `ipaBasis`
(`.dlr coeffs`). -/
lemma ipa_stage4SolveW_sound
    {F Comm Jac CK StdInst RelInst G : Type}
    [FieldModel F] [TranscriptField F] [AddCommGroup G]
    [C : LawfulCommitmentCurve F Comm Jac CK StdInst RelInst G]
    {trOps : ROTranscriptOps F Comm}
    {hTrOps : LawfulROTranscriptOps F Comm C.ipaOps.affineIsOnCurve trOps}
    {side : String} {uIpa : Comm} {ck : CK}
    (hKey : LawfulCommitmentKey (C := C) ck)
    {k N_max B : Nat} (hk1 : 1 ≤ k) (hk62 : k ≤ 62) (hlen : 2 ^ k ≤ (C.ckGens ck).size)
    {detProver : OracleComp Sha256ROSpec (ROTranscript × Comm × Array F × F × IPAProof Comm F)}
    (hQG : (ipaProgDet (C := C) trOps side (some uIpa) ck k detProver).IsTotalQueryBound N_max)
    {ω0 : List Digest32} (hLen0 : ω0.length = N_max)
    {v0 : Stage4View (Array F × F × IPAProof Unit F)}
    (hRun0 : runView (ipaProgDet (C := C) trOps side (some uIpa) ck k detProver) ω0 = some v0)
    (tr0 : IPAAcceptTrace hTrOps side uIpa ck k detProver ω0 v0)
    {out : Stage4Out F (2 ^ k)} {cnt : Nat}
    (hmem : (some out, cnt) ∈ support (evalPureRew
      (ipaProgDet (C := C) trOps side (some uIpa) ck k detProver) N_max
      (stage4SolveW (ipaDecodeStage4 k hTrOps.modLimbs hTrOps.ofCanonical
        hTrOps.fallbackZero hTrOps.fallbackOne) B v0))) :
    letI : Module F G := FieldModel.moduleOfOrderDvd hKey.order_dvd
    match out with
    | .single a r =>
        a.size = 2 ^ k ∧
        tr0.comm = C.commitBlindedAffine ck a r ∧
        tr0.vEval = MLE.innerProd a (EqPoly.evals tr0.rPoint)
    | .dlr coeffs =>
        coeffs ≠ 0 ∧
        DiscreteLogRelation.representationEval (ipaBasis (F := F) (G := G) (C := C) ck uIpa (2 ^ k) hlen) coeffs = 0
    | .splitWE _ _ _ _ => False := by
  let : Module F G := FieldModel.moduleOfOrderDvd hKey.order_dvd
  set decode := ipaDecodeStage4 k hTrOps.modLimbs hTrOps.ofCanonical hTrOps.fallbackZero hTrOps.fallbackOne
  set progDet := ipaProgDet (C := C) trOps side (some uIpa) ck k detProver
  have hDec0 : decode v0 = some tr0.sp := tr0.decode_eq
  dsimp only [stage4SolveW] at hmem
  rw [hDec0] at hmem
  dsimp only at hmem
  by_cases hguard : (tr0.sp.wSlot < v0.2.2.length && tr0.sp.rU.size == k &&
      listStrictlyInc tr0.sp.slotsThroughW) = true
  · simp only [hguard, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hmem
    simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hguard
    rw [evalPureRew_bind] at hmem
    simp only [support_bind, Set.mem_iUnion] at hmem
    rcases hmem with ⟨⟨opt0, c0⟩, h0mem, h0cont⟩
    cases opt0 with
    | none =>
        rw [evalPureRew_pure] at h0cont
        simp at h0cont
    | some o0 =>
        obtain ⟨hV0, hc0, hu0⟩ := IPAAux.ipa_stage4SolveU_sound hKey hk1 hk62 hlen hQG k le_rfl hLen0 hRun0 tr0 h0mem
        have hOpen0 : openTripleEval ck uIpa (2 ^ k) hlen (o0.a, o0.r, o0.y) = C.toG tr0.comm :=
          validStage4LinOut_zero_eq_comm ck uIpa hlen _ _ _ _ o0 hV0 hc0 (fun i => hu0 i (by omega))
        have hvComb_eq : tr0.sp.wU + tr0.sp.alpha * tr0.sp.eU = tr0.vEval := by
          rw [tr0.sp_fields.2.2.1, tr0.sp_fields.2.2.2.2.1, tr0.sp_fields.2.2.2.2.2.1]; simp
        by_cases hSingle : (o0.y == 0 &&
            MLE.innerProd o0.a (EqPoly.evals tr0.sp.rU) == (tr0.sp.wU + tr0.sp.alpha * tr0.sp.eU)) = true
        · simp only [hSingle, ↓reduceIte, evalPureRew_pure, 
            support_pure, Set.mem_singleton_iff] at h0cont
          rcases h0cont with ⟨_, rfl, heq⟩
          dsimp only at heq
          simp only [Prod.mk.injEq, Option.some.injEq] at heq
          rcases heq with ⟨hout, _⟩; subst hout
          simp only [Bool.and_eq_true, beq_iff_eq] at hSingle
          have hy0 : o0.y = 0 := hSingle.1
          have hMLE : tr0.vEval = MLE.innerProd o0.a (EqPoly.evals tr0.rPoint) := by
            rw [← hvComb_eq, ← tr0.sp_fields.2.2.2.1]; exact hSingle.2.symm
          have hCommG : C.toG tr0.comm = C.toG (C.commitBlindedAffine ck o0.a o0.r) := by
            rw [← hOpen0, hy0]
            exact openTripleEval_zero_eq_commitBlinded hKey uIpa hlen o0.a hV0.1 o0.r
          exact ⟨hV0.1, C.toG_injective tr0.comm_on (hKey.commitBlindedAffine_isOnCurve o0.a o0.r (hV0.1 ▸ hlen)) hCommG, hMLE⟩
        · simp only [hSingle, Bool.false_eq_true, ↓reduceIte] at h0cont
          rcases h0cont with ⟨⟨optOut, cntOut⟩, h1run, heq0⟩
          simp only [support_pure, Set.mem_singleton_iff, Prod.mk.injEq] at heq0
          rcases heq0 with ⟨rfl, _⟩
          rw [evalPureRew_bind] at h1run
          simp only [support_bind, Set.mem_iUnion] at h1run
          rcases h1run with ⟨⟨opt1, c1⟩, h1mem, h1cont⟩
          cases opt1 with
          | none =>
              rw [evalPureRew_pure] at h1cont
              simp at h1cont
          | some o1 =>
              by_cases hDiff : ((List.finRange (2 ^ k)).any (fun i => o0.a.getD i.val 0 != o1.a.getD i.val 0) ||
                  o0.r != o1.r || o0.y != o1.y) = true
              · simp only [hDiff, ↓reduceIte, evalPureRew_pure, 
                  support_pure, Set.mem_singleton_iff] at h1cont
                rcases h1cont with ⟨_, rfl, heq1⟩
                simp only [Prod.mk.injEq, Option.some.injEq] at heq1
                rcases heq1 with ⟨rfl, _⟩
                obtain ⟨ω1, v1, cnt1, hLen1, hAgree1, hRun1, hOk1, hCont1⟩ :=
                  IPAAux.support_evalPureRew_firstSuccess_rerun progDet hQG hLen0 hRun0 hguard.1.1 _ _ B h1mem
                obtain ⟨tr1⟩ := ipaProgDet_accept_trace hTrOps side uIpa ck hk1 detProver ω1 v1 hRun1
                obtain ⟨hV1, hc1, hu1⟩ := IPAAux.ipa_stage4SolveU_sound hKey hk1 hk62 hlen hQG k le_rfl hLen1 hRun1 tr1 hCont1
                have hOpen1' : openTripleEval ck uIpa (2 ^ k) hlen (o1.a, o1.r, o1.y) = C.toG tr1.comm :=
                  validStage4LinOut_zero_eq_comm ck uIpa hlen _ _ _ _ o1 hV1 hc1 (fun i => hu1 i (by omega))
                have hw1 : tr1.sp.wSlot = tr0.sp.wSlot := by
                  dsimp only [stage4OkW, decode] at hOk1
                  rw [tr1.decode_eq] at hOk1
                  simp only [Bool.and_eq_true, beq_iff_eq] at hOk1
                  exact hOk1.1
                have hCommEq : tr0.comm = tr1.comm :=
                  (ipa_wSlot_agree_statement tr0 tr1 hAgree1 rfl hw1).1
                exact stage4DiffDLR_sound ck uIpa (2 ^ k) hlen o0.a o0.r o0.y o1.a o1.r o1.y
                  (C.toG tr0.comm) hOpen0 (hCommEq ▸ hOpen1') hDiff
              · have hDiffF : ((List.finRange (2 ^ k)).any (fun i => o0.a.getD i.val 0 != o1.a.getD i.val 0) ||
                    o0.r != o1.r || o0.y != o1.y) = false := Bool.eq_false_iff.mpr hDiff
                simp only [hDiffF, Bool.false_eq_true, ↓reduceIte, evalPureRew_pure,
                  support_pure, Set.mem_singleton_iff] at h1cont
                rcases h1cont with ⟨_, rfl, heq1⟩
                simp only [Prod.mk.injEq] at heq1
                cases heq1.1
  · have hgF : (tr0.sp.wSlot < v0.2.2.length && tr0.sp.rU.size == k &&
        listStrictlyInc tr0.sp.slotsThroughW) = false := Bool.eq_false_iff.mpr hguard
    simp [hgF, evalPureRew_pure] at hmem

/-- Corollary for `ipaRewinder`: every `some res` in its support is either a valid opening
(`Sum.inl (a, r)`) or a non-zero discrete-log relation on `ipaBasis` (`Sum.inr coeffs`). -/
lemma ipa_rewinder_sound
    {F Comm Jac CK StdInst RelInst G : Type}
    [FieldModel F] [TranscriptField F] [AddCommGroup G]
    [C : LawfulCommitmentCurve F Comm Jac CK StdInst RelInst G]
    {trOps : ROTranscriptOps F Comm}
    {hTrOps : LawfulROTranscriptOps F Comm C.ipaOps.affineIsOnCurve trOps}
    {side : String} {uIpa : Comm} {ck : CK}
    (hKey : LawfulCommitmentKey (C := C) ck)
    {k Q nMod N_max : Nat} (hk1 : 1 ≤ k) (hk62 : k ≤ 62) (hlen : 2 ^ k ≤ (C.ckGens ck).size)
    {detProver : OracleComp Sha256ROSpec (ROTranscript × Comm × Array F × F × IPAProof Comm F)}
    (hQG : (ipaProgDet (C := C) trOps side (some uIpa) ck k detProver).IsTotalQueryBound N_max)
    {ω0 : List Digest32} (hLen0 : ω0.length = N_max)
    {v0 : Stage4View (Array F × F × IPAProof Unit F)}
    (hRun0 : runView (ipaProgDet (C := C) trOps side (some uIpa) ck k detProver) ω0 = some v0)
    (tr0 : IPAAcceptTrace hTrOps side uIpa ck k detProver ω0 v0)
    {res : (Array F × F) ⊕ (Option (Fin (2 ^ k)) ⊕ Unit → F)} {cnt : Nat}
    (hmem : (some res, cnt) ∈ support (evalPureRew
      (ipaProgDet (C := C) trOps side (some uIpa) ck k detProver) N_max
      (ipaRewinder k Q nMod hTrOps.modLimbs hTrOps.ofCanonical hTrOps.fallbackZero hTrOps.fallbackOne v0))) :
    letI : Module F G := FieldModel.moduleOfOrderDvd hKey.order_dvd
    match res with
    | .inl (a, r) =>
        a.size = 2 ^ k ∧
        tr0.comm = C.commitBlindedAffine ck a r ∧
        tr0.vEval = MLE.innerProd a (EqPoly.evals tr0.rPoint)
    | .inr coeffs =>
        coeffs ≠ 0 ∧
        DiscreteLogRelation.representationEval (ipaBasis (F := F) (G := G) (C := C) ck uIpa (2 ^ k) hlen) coeffs = 0 := by
  let : Module F G := FieldModel.moduleOfOrderDvd hKey.order_dvd
  dsimp only [ipaRewinder] at hmem
  by_cases hCut : 182 * 2 ^ 121 ≤ Q + (k + 3) * (1 + transcriptSqueezeMaxAttempts)
  · simp only [hCut, ↓reduceIte, evalPureRew_pure, support_pure, Set.mem_singleton_iff,
      Prod.mk.injEq, reduceCtorEq, false_and] at hmem
  · simp only [hCut, ↓reduceIte, evalPureRew_bind, support_bind, Set.mem_iUnion] at hmem
    rcases hmem with ⟨⟨optW, cW⟩, hWmem, hWcont⟩
    cases optW with
    | none => simp [evalPureRew_pure] at hWcont
    | some out =>
        have hSnd := ipa_stage4SolveW_sound hKey hk1 hk62 hlen hQG hLen0 hRun0 tr0 hWmem
        cases out with
        | dlr coeffs =>
            simp only [evalPureRew_pure, support_pure,
              Set.mem_singleton_iff] at hWcont
            rcases hWcont with ⟨_, rfl, heq⟩
            dsimp only at heq
            simp only [Prod.mk.injEq, Option.some.injEq] at heq
            rcases heq with ⟨hres, _⟩; subst hres
            exact hSnd
        | single a r =>
            simp only [evalPureRew_pure, support_pure,
              Set.mem_singleton_iff] at hWcont
            rcases hWcont with ⟨_, rfl, heq⟩
            dsimp only at heq
            simp only [Prod.mk.injEq, Option.some.injEq] at heq
            rcases heq with ⟨hres, _⟩; subst hres
            exact hSnd
        | splitWE _ _ _ _ => exact False.elim hSnd


/-! ## Section 6 (Part A): `forbHit` Bound -/

/-- Ratchet-only `forbHit` probability bound for `ipaProgDet`:
`Pr[forbHit = true] ≤ ((Q + k + 2) * (Q + k + 1) / 2) / 2^256`. -/
lemma ipa_forbHit_le
    {F Comm Jac CK StdInst RelInst G : Type}
    [FieldModel F] [TranscriptField F] [AddCommGroup G]
    [C : LawfulCommitmentCurve F Comm Jac CK StdInst RelInst G]
    {trOps : ROTranscriptOps F Comm}
    (hTrOps : LawfulROTranscriptOps F Comm C.ipaOps.affineIsOnCurve trOps)
    (side : String) (deriveU? : Option Comm) (ck : CK)
    {k Q : Nat}
    (detProver : OracleComp Sha256ROSpec (ROTranscript × Comm × Array F × F × IPAProof Comm F))
    (hQ : detProver.IsTotalQueryBound Q) :
    Pr{let ω ← sampleList (Ans := Digest32) (Q + (k + 2) * (1 + transcriptSqueezeMaxAttempts))}[
        (ratchetTrackEval ["ipa_u_scale"] ω
          (ipaProgDet (C := C) trOps side deriveU? ck k detProver) {}).2.forbHit = true] ≤
      (((Q + (k + 2)) * (Q + (k + 2) - 1) / 2 : Nat) : ℝ≥0∞) / (2 ^ 256 : ℝ≥0∞) :=
  prEvent_ratchetTrackEval_proverVerif_forbHit_le ["ipa_u_scale"] detProver
    (ipaVerifDet (C := C) trOps side deriveU? ck k)
    Q ((k + 2) * (1 + transcriptSqueezeMaxAttempts)) (k + 2) hQ
    (isTotalQueryBound_ipaVerifDet hTrOps side deriveU? ck k)
    (isReachableVerifierBound_ipaVerifDet hTrOps side deriveU? ck k)

/-! ## Section 6 (Part B): Squeeze-Fallback Bound (`ipa_squeezeFallback_le`) -/

namespace IPAAux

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
      | none =>
          exact ih _ _ (wellFormedWBlock_step B modLimbs firstLabels q _ st hq hwf)

/-- Universal composition lemma for `wBlock 1024` integrals across `oa >>= k`:
any sharp `wBlock 1024` bound on `oa` plus a uniform increment `C2` on `k` composes additively
without charging `rem1 * (1/2)^1024` for `oa`. -/
lemma lintegral_detTrackedEval_bind_comp_wBlock1024_le
    (modLimbs : Limbs4) (firstLabels : List String) {α β : Type}
    (oa : OracleComp Sha256ROSpec α) (k : α → OracleComp Sha256ROSpec β)
    (rem2 : Nat) (h2 : ∀ a, OracleComp.IsTotalQueryBound (k a) rem2) (C2 : ℝ≥0∞)
    (hkC : ∀ a (pref : List Digest32) (st : ROTrackState),
      st.realized.size = pref.length → WellFormedWBlock 1024 modLimbs st →
      let : MeasurableSpace (List Digest32) := ⊤
      (∫⁻ suff : List Digest32,
          wBlock 1024 (detTrackedEval 1024 modLimbs firstLabels (pref ++ suff) (k a) st).2
        ∂𝒟[sampleList (Ans := Digest32) rem2]) ≤ wBlock 1024 st + C2) :
    ∀ (rem1 : Nat), OracleComp.IsTotalQueryBound oa rem1 →
    ∀ (pref : List Digest32) (st : ROTrackState),
      st.realized.size = pref.length → WellFormedWBlock 1024 modLimbs st →
      let : MeasurableSpace (List Digest32) := ⊤
      (∫⁻ suff : List Digest32,
          wBlock 1024 (detTrackedEval 1024 modLimbs firstLabels (pref ++ suff) (oa >>= k) st).2
        ∂𝒟[sampleList (Ans := Digest32) (rem1 + rem2)]) ≤
        (∫⁻ suff1 : List Digest32,
            wBlock 1024 (detTrackedEval 1024 modLimbs firstLabels (pref ++ suff1) oa st).2
          ∂𝒟[sampleList (Ans := Digest32) rem1]) + C2 := by
  let : MeasurableSpace Digest32 := ⊤
  induction oa using OracleComp.inductionOn with
  | pure x =>
      intro rem1 _ pref st hlen hwf _
      simp only [pure_bind, detTrackedEval_pure, MeasureTheory.lintegral_const,
        evalDist_apply_univ_eq_one, mul_one]
      have heqv := evalDistEq_sampleList_add (Ans := Digest32) rem2 rem1
      rw [Nat.add_comm rem1 rem2, heqv.evalDist_eq,
        lintegral_evalDist_bind_of_discrete _ _ Measurable.of_discrete]
      have hcongr : ∀ s1 ∈ support (sampleList (Ans := Digest32) rem2),
          (∫⁻ y : List Digest32,
            wBlock 1024 (detTrackedEval 1024 modLimbs firstLabels (pref ++ y) (k x) st).2
            ∂𝒟[(do let s2 ← sampleList (Ans := Digest32) rem1; pure (s1 ++ s2))]) =
          wBlock 1024 (detTrackedEval 1024 modLimbs firstLabels (pref ++ s1) (k x) st).2 := by
        intro s1 hs1
        have hs1_len := length_of_mem_support_sampleList rem2 s1 hs1
        rw [lintegral_evalDist_bind_of_discrete _ _ Measurable.of_discrete]
        have hc : ∀ s2 ∈ support (sampleList (Ans := Digest32) rem1),
            (∫⁻ y : List Digest32,
              wBlock 1024 (detTrackedEval 1024 modLimbs firstLabels (pref ++ y) (k x) st).2
              ∂𝒟[(pure (s1 ++ s2) : ProbComp (List Digest32))]) =
            wBlock 1024 (detTrackedEval 1024 modLimbs firstLabels (pref ++ s1) (k x) st).2 := by
          intro s2 _
          rw [evalDist_pure, MeasureTheory.lintegral_dirac, ← List.append_assoc,
            detTrackedEval_append_extra 1024 modLimbs firstLabels (k x) rem2 (h2 x)
              (pref ++ s1) s2 st (by simp [hlen, hs1_len])]
        rw [MeasureTheory.lintegral_congr_ae (evalDist.ae_of_forall_mem_support _ _
          MeasurableSet.of_discrete hc), MeasureTheory.lintegral_const,
          evalDist_apply_univ_eq_one, mul_one]
      rw [MeasureTheory.lintegral_congr_ae (evalDist.ae_of_forall_mem_support _ _
        MeasurableSet.of_discrete hcongr)]
      exact hkC x pref st hlen hwf
  | query_bind q cont ih =>
      intro rem1 hrem1 pref st hlen hwf _
      rw [isTotalQueryBound_query_bind_iff] at hrem1
      have hpos : 0 < rem1 := hrem1.1
      obtain ⟨rem1', rfl⟩ : ∃ rem1', rem1 = rem1' + 1 := ⟨rem1 - 1, by omega⟩
      have hrem1_q : ∀ v, OracleComp.IsTotalQueryBound (cont v) rem1' := fun v => by
        simpa using hrem1.2 v
      rw [bind_assoc]
      cases hq : st.cache.toFn q with
      | some v =>
          have hq' : st.cache q = some v := hq
          have hdrop_lhs :
              (∫⁻ suff : List Digest32,
                wBlock 1024 (detTrackedEval 1024 modLimbs firstLabels (pref ++ suff)
                  (liftM (Sha256ROSpec.query q) >>= fun v => cont v >>= k) st).2
                ∂𝒟[sampleList (Ans := Digest32) (rem1' + 1 + rem2)]) =
              (∫⁻ suff : List Digest32,
                wBlock 1024 (detTrackedEval 1024 modLimbs firstLabels (pref ++ suff)
                  (cont v >>= k) st).2
                ∂𝒟[sampleList (Ans := Digest32) (rem1' + rem2)]) := by
            have heqv := evalDistEq_sampleList_add (Ans := Digest32) (rem1' + rem2) 1
            rw [show rem1' + 1 + rem2 = (rem1' + rem2) + 1 by omega, heqv.evalDist_eq,
              lintegral_evalDist_bind_of_discrete _ _ Measurable.of_discrete]
            refine MeasureTheory.lintegral_congr_ae (evalDist.ae_of_forall_mem_support _ _
              MeasurableSet.of_discrete fun s1 hs1 => ?_)
            have hs1_len := length_of_mem_support_sampleList (rem1' + rem2) s1 hs1
            dsimp only
            rw [lintegral_evalDist_bind_of_discrete _ _ Measurable.of_discrete]
            have hc : ∀ s2 ∈ support (sampleList (Ans := Digest32) 1),
                (∫⁻ s3 : List Digest32,
                  wBlock 1024 (detTrackedEval 1024 modLimbs firstLabels (pref ++ s3)
                    (liftM (Sha256ROSpec.query q) >>= fun v => cont v >>= k) st).2
                  ∂𝒟[(pure (s1 ++ s2) : ProbComp (List Digest32))]) =
                wBlock 1024 (detTrackedEval 1024 modLimbs firstLabels (pref ++ s1)
                  (cont v >>= k) st).2 := by
              intro s2 _
              rw [evalDist_pure, MeasureTheory.lintegral_dirac, detTrackedEval_query_bind, hq']
              dsimp only
              rw [← List.append_assoc,
                detTrackedEval_append_extra 1024 modLimbs firstLabels (cont v >>= k) (rem1' + rem2)
                  (isTotalQueryBound_bind (hrem1_q v) h2) (pref ++ s1) s2 st (by simp [hlen, hs1_len])]
            rw [MeasureTheory.lintegral_congr_ae (evalDist.ae_of_forall_mem_support _ _
              MeasurableSet.of_discrete hc), MeasureTheory.lintegral_const,
              evalDist_apply_univ_eq_one, mul_one]
          have hdrop_rhs :
              (∫⁻ suff1 : List Digest32,
                wBlock 1024 (detTrackedEval 1024 modLimbs firstLabels (pref ++ suff1)
                  (liftM (Sha256ROSpec.query q) >>= cont) st).2
                ∂𝒟[sampleList (Ans := Digest32) (rem1' + 1)]) =
              (∫⁻ suff1 : List Digest32,
                wBlock 1024 (detTrackedEval 1024 modLimbs firstLabels (pref ++ suff1)
                  (cont v) st).2
                ∂𝒟[sampleList (Ans := Digest32) rem1']) := by
            have heqv := evalDistEq_sampleList_add (Ans := Digest32) rem1' 1
            rw [heqv.evalDist_eq, lintegral_evalDist_bind_of_discrete _ _ Measurable.of_discrete]
            refine MeasureTheory.lintegral_congr_ae (evalDist.ae_of_forall_mem_support _ _
              MeasurableSet.of_discrete fun s1 hs1 => ?_)
            have hs1_len := length_of_mem_support_sampleList rem1' s1 hs1
            dsimp only
            rw [lintegral_evalDist_bind_of_discrete _ _ Measurable.of_discrete]
            have hc : ∀ s2 ∈ support (sampleList (Ans := Digest32) 1),
                (∫⁻ s3 : List Digest32,
                  wBlock 1024 (detTrackedEval 1024 modLimbs firstLabels (pref ++ s3)
                    (liftM (Sha256ROSpec.query q) >>= cont) st).2
                  ∂𝒟[(pure (s1 ++ s2) : ProbComp (List Digest32))]) =
                wBlock 1024 (detTrackedEval 1024 modLimbs firstLabels (pref ++ s1)
                  (cont v) st).2 := by
              intro s2 _
              rw [evalDist_pure, MeasureTheory.lintegral_dirac, detTrackedEval_query_bind, hq']
              dsimp only
              rw [← List.append_assoc,
                detTrackedEval_append_extra 1024 modLimbs firstLabels (cont v) rem1'
                  (hrem1_q v) (pref ++ s1) s2 st (by simp [hlen, hs1_len])]
            rw [MeasureTheory.lintegral_congr_ae (evalDist.ae_of_forall_mem_support _ _
              MeasurableSet.of_discrete hc), MeasureTheory.lintegral_const,
              evalDist_apply_univ_eq_one, mul_one]
          rw [hdrop_lhs, hdrop_rhs]
          exact ih v rem1' (hrem1_q v) pref st hlen hwf
      | none =>
          have hq' : st.cache q = none := hq
          have hpeel_lhs :
              (∫⁻ suff : List Digest32,
                wBlock 1024 (detTrackedEval 1024 modLimbs firstLabels (pref ++ suff)
                  (liftM (Sha256ROSpec.query q) >>= fun v => cont v >>= k) st).2
                ∂𝒟[sampleList (Ans := Digest32) (rem1' + 1 + rem2)]) =
              ∫⁻ d : Digest32,
                (∫⁻ suff : List Digest32,
                  wBlock 1024 (detTrackedEval 1024 modLimbs firstLabels ((pref ++ [d]) ++ suff)
                    (cont d >>= k) (roTrackStep 1024 modLimbs firstLabels q d st)).2
                  ∂𝒟[sampleList (Ans := Digest32) (rem1' + rem2)])
                ∂𝒟[($ᵗ Digest32 : ProbComp Digest32)] := by
            rw [show rem1' + 1 + rem2 = (rem1' + rem2) + 1 by omega]
            have hsmp : (sampleList (Ans := Digest32) ((rem1' + rem2) + 1)) =
                (do let d ← $ᵗ Digest32; let suff ← sampleList (rem1' + rem2); pure (d :: suff)) := rfl
            rw [hsmp, lintegral_evalDist_bind_of_discrete _ _ Measurable.of_discrete]
            refine MeasureTheory.lintegral_congr fun d => ?_
            rw [lintegral_evalDist_bind_of_discrete _ _ Measurable.of_discrete]
            refine MeasureTheory.lintegral_congr_ae (evalDist.ae_of_forall_mem_support _ _
              MeasurableSet.of_discrete fun suff _ => ?_)
            dsimp only
            rw [evalDist_pure, MeasureTheory.lintegral_dirac, detTrackedEval_query_bind, hq']
            dsimp only
            have hget : (pref ++ d :: suff).getD st.realized.size default = d := by
              rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by omega), hlen,
                Nat.sub_self, List.getElem?_cons_zero]; rfl
            rw [hget, List.append_assoc, List.singleton_append]
          have hpeel_rhs :
              (∫⁻ suff1 : List Digest32,
                wBlock 1024 (detTrackedEval 1024 modLimbs firstLabels (pref ++ suff1)
                  (liftM (Sha256ROSpec.query q) >>= cont) st).2
                ∂𝒟[sampleList (Ans := Digest32) (rem1' + 1)]) =
              ∫⁻ d : Digest32,
                (∫⁻ suff1 : List Digest32,
                  wBlock 1024 (detTrackedEval 1024 modLimbs firstLabels ((pref ++ [d]) ++ suff1)
                    (cont d) (roTrackStep 1024 modLimbs firstLabels q d st)).2
                  ∂𝒟[sampleList (Ans := Digest32) rem1'])
                ∂𝒟[($ᵗ Digest32 : ProbComp Digest32)] := by
            have hsmp : (sampleList (Ans := Digest32) (rem1' + 1)) =
                (do let d ← $ᵗ Digest32; let suff1 ← sampleList rem1'; pure (d :: suff1)) := rfl
            rw [hsmp, lintegral_evalDist_bind_of_discrete _ _ Measurable.of_discrete]
            refine MeasureTheory.lintegral_congr fun d => ?_
            rw [lintegral_evalDist_bind_of_discrete _ _ Measurable.of_discrete]
            refine MeasureTheory.lintegral_congr_ae (evalDist.ae_of_forall_mem_support _ _
              MeasurableSet.of_discrete fun suff1 _ => ?_)
            dsimp only
            rw [evalDist_pure, MeasureTheory.lintegral_dirac, detTrackedEval_query_bind, hq']
            dsimp only
            have hget : (pref ++ d :: suff1).getD st.realized.size default = d := by
              rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by omega), hlen,
                Nat.sub_self, List.getElem?_cons_zero]; rfl
            rw [hget, List.append_assoc, List.singleton_append]
          rw [hpeel_lhs, hpeel_rhs]
          have hstep : ∀ d : Digest32,
              (∫⁻ suff : List Digest32,
                wBlock 1024 (detTrackedEval 1024 modLimbs firstLabels ((pref ++ [d]) ++ suff)
                  (cont d >>= k) (roTrackStep 1024 modLimbs firstLabels q d st)).2
                ∂𝒟[sampleList (Ans := Digest32) (rem1' + rem2)]) ≤
              (∫⁻ suff1 : List Digest32,
                wBlock 1024 (detTrackedEval 1024 modLimbs firstLabels ((pref ++ [d]) ++ suff1)
                  (cont d) (roTrackStep 1024 modLimbs firstLabels q d st)).2
                ∂𝒟[sampleList (Ans := Digest32) rem1']) + C2 := fun d =>
            ih d rem1' (hrem1_q d) (pref ++ [d]) (roTrackStep 1024 modLimbs firstLabels q d st)
              (by rw [roTrackStep_realized, Array.size_push, List.length_append, List.length_singleton, hlen])
              (wellFormedWBlock_step 1024 modLimbs firstLabels q d st hq' hwf)
          refine (MeasureTheory.lintegral_mono hstep).trans ?_
          rw [MeasureTheory.lintegral_add_right _ Measurable.of_discrete,
            MeasureTheory.lintegral_const, evalDist_apply_univ_eq_one, mul_one]

lemma lintegral_detTrackedEval_romReplayIPARounds_wBlock1024_le
    {F Affine : Type} [FieldModel F]
    {isOn : Affine → Bool} {trOps : ROTranscriptOps F Affine}
    (hTrOps : LawfulROTranscriptOps F Affine isOn trOps)
    (firstLabels : List String) (side : String) (ls rs : Array Affine) :
    ∀ (m j : Nat), ls.size - j = m → ∀ (tr : ROTranscript) (us : Array F)
      (pref : List Digest32) (st : ROTrackState),
      st.realized.size = pref.length → WellFormedWBlock 1024 hTrOps.modLimbs st →
      let : MeasurableSpace (List Digest32) := ⊤
      (∫⁻ suff : List Digest32,
          wBlock 1024 (detTrackedEval 1024 hTrOps.modLimbs firstLabels (pref ++ suff)
            (romReplayIPARounds trOps side ls rs j tr us) st).2
        ∂𝒟[sampleList (Ans := Digest32) (m * (1 + transcriptSqueezeMaxAttempts))]) ≤
        wBlock 1024 st + (m : ℝ≥0∞) * squeezeTailBound
  | 0, j, hm, tr, us, pref, st, _, _ => by
      intro _
      unfold romReplayIPARounds
      have hnot : ¬ (j < ls.size) := by omega
      simp only [hnot, ↓reduceDIte, detTrackedEval_pure, MeasureTheory.lintegral_const,
        evalDist_apply_univ_eq_one, mul_one, Nat.cast_zero, zero_mul, add_zero]
      exact le_rfl
  | m + 1, j, hm, tr, us, pref, st, hlen, hwf => by
      intro _
      unfold romReplayIPARounds
      have hj : j < ls.size := by omega
      simp only [hj, ↓reduceDIte]
      by_cases hrj : j < rs.size
      · simp only [hrj, ↓reduceDIte, hTrOps.squeezeNonZero_eq]
        have hmul : (m + 1) * (1 + transcriptSqueezeMaxAttempts) =
            (1 + transcriptSqueezeMaxAttempts) + m * (1 + transcriptSqueezeMaxAttempts) := by ring
        rw [hmul]
        let tr2 := trOps.absorbPoint (trOps.absorbPoint tr "ipa_L" ls[j]) "ipa_R" rs[j]
        have htr2_sz : 68 < tr2.buf.size := by
          dsimp only [tr2]
          rw [hTrOps.absorbPoint_eq, ByteArray.size_append, hTrOps.pointEnc_size]
          omega
        have hstep1 := lintegral_detTrackedEval_bind_comp_wBlock1024_le
          hTrOps.modLimbs firstLabels
          (ROTranscript.squeezeWith hTrOps.modLimbs hTrOps.ofCanonical hTrOps.fallbackOne true tr2 "ipa_round")
          (fun p => if p.1 == 0 then pure (.error s!"{side}.IPA.verify: squeezed zero challenge")
            else romReplayIPARounds trOps side ls rs (j + 1) p.2 (us.push p.1))
          (m * (1 + transcriptSqueezeMaxAttempts))
          (fun p => by
            split_ifs
            · dsimp only [OracleComp.IsTotalQueryBound, OracleComp.IsQueryBound]; trivial
            · exact isTotalQueryBound_romReplayIPARounds hTrOps side ls rs m (j + 1) (by omega) p.2 _)
          ((m : ℝ≥0∞) * squeezeTailBound)
          (fun p pref' st' hlen' hwf' => by
            intro _
            split_ifs
            · simp only [detTrackedEval_pure, MeasureTheory.lintegral_const,
                evalDist_apply_univ_eq_one, mul_one]
              exact le_self_add
            · exact lintegral_detTrackedEval_romReplayIPARounds_wBlock1024_le hTrOps firstLabels
                side ls rs m (j + 1) (by omega) p.2 (us.push p.1) pref' st' hlen' hwf')
          (1 + transcriptSqueezeMaxAttempts)
          (isTotalQueryBound_squeezeWith _ _ _ _ _ _)
          pref st hlen hwf
        have hsq := lintegral_detTrackedEval_squeezeWith_wBlock1024_le
          hTrOps.modLimbs (FieldModel.modulus F) hTrOps.modLimbs_toNat
          (hTrOps.modLimbs_toNat ▸ hTrOps.modLimbs_lt) hTrOps.two_pow_254_lt_mod
          hTrOps.ofCanonical hTrOps.fallbackOne true firstLabels tr2 "ipa_round" htr2_sz
          pref st hlen hwf
        refine hstep1.trans ?_
        calc _ ≤ (wBlock 1024 st + squeezeTailBound) + (m : ℝ≥0∞) * squeezeTailBound :=
              add_le_add hsq le_rfl
          _ = wBlock 1024 st + ((m + 1 : Nat) : ℝ≥0∞) * squeezeTailBound := by push_cast; ring
      · simp only [hrj, ↓reduceDIte, detTrackedEval_pure, MeasureTheory.lintegral_const,
          evalDist_apply_univ_eq_one, mul_one]
        exact le_self_add

lemma lintegral_detTrackedEval_romVerifyIPA_wBlock1024_le
    {F Comm Jac CK StdInst RelInst G : Type}
    [FieldModel F] [TranscriptField F] [AddCommGroup G]
    [C : LawfulCommitmentCurve F Comm Jac CK StdInst RelInst G]
    {trOps : ROTranscriptOps F Comm}
    (hTrOps : LawfulROTranscriptOps F Comm C.ipaOps.affineIsOnCurve trOps)
    (firstLabels : List String) (side : String) (deriveU? : Option Comm) (ck : CK)
    (tr : ROTranscript) (comm : Comm) (rPoint : Array F) (vEval : F) (prf : IPAProof Comm F)
    {k : Nat} (hr : rPoint.size = k) (pref : List Digest32) (st : ROTrackState)
    (hlen : st.realized.size = pref.length) (hwf : WellFormedWBlock 1024 hTrOps.modLimbs st) :
    let : MeasurableSpace (List Digest32) := ⊤
    (∫⁻ suff : List Digest32,
        wBlock 1024 (detTrackedEval 1024 hTrOps.modLimbs firstLabels (pref ++ suff)
          (romVerifyIPA C.ipaOps trOps side deriveU? (C.ckGens ck).size (C.ckH ck) (C.commitChecked ck)
            tr comm rPoint vEval prf) st).2
      ∂𝒟[sampleList (Ans := Digest32) ((k + 2) * (1 + transcriptSqueezeMaxAttempts))]) ≤
      wBlock 1024 st + ((k + 2 : Nat) : ℝ≥0∞) * squeezeTailBound := by
  intro _
  unfold romVerifyIPA
  dsimp only
  cases deriveU? with
  | none =>
      simp only [detTrackedEval_pure, MeasureTheory.lintegral_const,
        evalDist_apply_univ_eq_one, mul_one]
      exact le_self_add
  | some uIpa =>
      dsimp only
      split_ifs with hbad
      · simp only [detTrackedEval_pure, MeasureTheory.lintegral_const,
          evalDist_apply_univ_eq_one, mul_one]
        exact le_self_add
      · simp only [Bool.or_eq_true, Bool.not_eq_true', Bool.not_eq_false, bne_iff_ne, ne_eq,
          decide_eq_true_eq, not_or, not_not, not_lt] at hbad
        have hLsz : prf.L.size = k := hbad.1.1.1.1.1.1.1.2.trans hr
        rw [hTrOps.squeezeNonZero_eq, hTrOps.squeeze_eq]
        let tr4 := trOps.absorbScalar (trOps.absorbScalarArray
          (trOps.absorbPoint (trOps.absorbPoint tr "ipa_U" uIpa) "ipa_C" comm) "ipa_r" rPoint)
          "ipa_v" vEval
        have htr4_sz : 68 < tr4.buf.size := by
          dsimp only [tr4]
          rw [hTrOps.absorbScalar_eq, hTrOps.absorbScalarArray_eq, hTrOps.absorbPoint_eq,
            ByteArray.size_append, ByteArray.size_append, ByteArray.size_append,
            hTrOps.pointEnc_size]
          omega
        have hmul1 : (k + 2) * (1 + transcriptSqueezeMaxAttempts) =
            (1 + transcriptSqueezeMaxAttempts) +
              (k * (1 + transcriptSqueezeMaxAttempts) + (1 + transcriptSqueezeMaxAttempts)) := by ring
        rw [hmul1]
        have hstepW := lintegral_detTrackedEval_bind_comp_wBlock1024_le
          hTrOps.modLimbs firstLabels
          (ROTranscript.squeezeWith hTrOps.modLimbs hTrOps.ofCanonical hTrOps.fallbackOne true tr4 "ipa_u_scale")
          (fun p => if p.1 == 0 then pure (Except.error s!"{side}.IPA.verify: zero w")
            else romReplayIPARounds trOps side prf.L prf.R 0 p.2 (Array.emptyWithCapacity rPoint.size) >>=
              ipaPostRounds (C := C) trOps side uIpa ck comm rPoint vEval prf p.1)
          (k * (1 + transcriptSqueezeMaxAttempts) + (1 + transcriptSqueezeMaxAttempts))
          (fun p => by
            split_ifs
            · dsimp only [OracleComp.IsTotalQueryBound, OracleComp.IsQueryBound]; trivial
            · refine isTotalQueryBound_bind
                (isTotalQueryBound_romReplayIPARounds hTrOps side prf.L prf.R k 0 (by omega) p.2 _) fun rr => ?_
              cases rr with
              | error _ => dsimp only [ipaPostRounds, OracleComp.IsTotalQueryBound, OracleComp.IsQueryBound]; trivial
              | ok ur =>
                  dsimp only [ipaPostRounds]
                  rw [hTrOps.squeeze_eq, ← Nat.add_zero (1 + transcriptSqueezeMaxAttempts)]
                  exact isTotalQueryBound_bind (isTotalQueryBound_squeezeWith _ _ _ _ _ _) fun _ => by
                    cases C.commitChecked ck _ with
                    | error _ => dsimp only [OracleComp.IsTotalQueryBound, OracleComp.IsQueryBound]; trivial
                    | ok _ =>
                        dsimp only
                        split_ifs <;> (dsimp only [OracleComp.IsTotalQueryBound, OracleComp.IsQueryBound]; trivial))
          (((k + 1 : Nat) : ℝ≥0∞) * squeezeTailBound)
          (fun p pref1 st1 hlen1 hwf1 => by
            intro _
            split_ifs
            · simp only [detTrackedEval_pure, MeasureTheory.lintegral_const,
                evalDist_apply_univ_eq_one, mul_one]
              exact le_self_add
            · have hstepU := lintegral_detTrackedEval_bind_comp_wBlock1024_le
                hTrOps.modLimbs firstLabels
                (romReplayIPARounds trOps side prf.L prf.R 0 p.2 (Array.emptyWithCapacity rPoint.size))
                (ipaPostRounds (C := C) trOps side uIpa ck comm rPoint vEval prf p.1)
                (1 + transcriptSqueezeMaxAttempts)
                (fun rr => by
                  cases rr with
                  | error _ => dsimp only [ipaPostRounds, OracleComp.IsTotalQueryBound, OracleComp.IsQueryBound]; trivial
                  | ok ur =>
                      dsimp only [ipaPostRounds]
                      rw [hTrOps.squeeze_eq, ← Nat.add_zero (1 + transcriptSqueezeMaxAttempts)]
                      exact isTotalQueryBound_bind (isTotalQueryBound_squeezeWith _ _ _ _ _ _) fun _ => by
                        cases C.commitChecked ck _ with
                        | error _ => dsimp only [OracleComp.IsTotalQueryBound, OracleComp.IsQueryBound]; trivial
                        | ok _ =>
                            dsimp only
                            split_ifs <;> (dsimp only [OracleComp.IsTotalQueryBound, OracleComp.IsQueryBound]; trivial))
                squeezeTailBound
                (fun rr pref2 st2 hlen2 hwf2 => by
                  intro _
                  cases rr with
                  | error _ =>
                      dsimp only [ipaPostRounds]
                      simp only [detTrackedEval_pure, MeasureTheory.lintegral_const,
                        evalDist_apply_univ_eq_one, mul_one]
                      exact le_self_add
                  | ok ur =>
                      rcases ur with ⟨us, tr6⟩
                      let tr7 := trOps.absorbPoint tr6 "ipa_schnorr" prf.rSchnorr
                      have htr7_sz : 68 < tr7.buf.size := by
                        dsimp only [tr7]
                        rw [hTrOps.absorbPoint_eq, ByteArray.size_append, hTrOps.pointEnc_size]
                        omega
                      have hdropPost : ∀ suff : List Digest32,
                          (detTrackedEval 1024 hTrOps.modLimbs firstLabels (pref2 ++ suff)
                            (ipaPostRounds (C := C) trOps side uIpa ck comm rPoint vEval prf p.1 (.ok (us, tr6))) st2).2 =
                          (detTrackedEval 1024 hTrOps.modLimbs firstLabels (pref2 ++ suff)
                            (ROTranscript.squeezeWith hTrOps.modLimbs hTrOps.ofCanonical hTrOps.fallbackZero
                              false tr7 "ipa_schnorr") st2).2 := fun suff => by
                        dsimp only [ipaPostRounds]
                        rw [hTrOps.squeeze_eq, detTrackedEval_bind]
                        dsimp only
                        cases C.commitChecked ck (foldGenScalars prf.z1 us (batchInvert us)) with
                        | error _ => rw [detTrackedEval_pure]
                        | ok gAcc =>
                            dsimp only
                            split_ifs <;> rw [detTrackedEval_pure]
                      simp_rw [hdropPost]
                      exact lintegral_detTrackedEval_squeezeWith_wBlock1024_le
                        hTrOps.modLimbs (FieldModel.modulus F) hTrOps.modLimbs_toNat
                        (hTrOps.modLimbs_toNat ▸ hTrOps.modLimbs_lt) hTrOps.two_pow_254_lt_mod
                        hTrOps.ofCanonical hTrOps.fallbackZero false firstLabels tr7 "ipa_schnorr" htr7_sz
                        pref2 st2 hlen2 hwf2)
                (k * (1 + transcriptSqueezeMaxAttempts))
                (isTotalQueryBound_romReplayIPARounds hTrOps side prf.L prf.R k 0 (by omega) p.2 _)
                pref1 st1 hlen1 hwf1
              have hU := lintegral_detTrackedEval_romReplayIPARounds_wBlock1024_le hTrOps firstLabels
                side prf.L prf.R k 0 (by omega) p.2 (Array.emptyWithCapacity rPoint.size)
                pref1 st1 hlen1 hwf1
              refine hstepU.trans ?_
              calc _ ≤ (wBlock 1024 st1 + (k : ℝ≥0∞) * squeezeTailBound) + squeezeTailBound :=
                    add_le_add hU le_rfl
                _ = wBlock 1024 st1 + ((k + 1 : Nat) : ℝ≥0∞) * squeezeTailBound := by push_cast; ring)
          (1 + transcriptSqueezeMaxAttempts)
          (isTotalQueryBound_squeezeWith _ _ _ _ _ _)
          pref st hlen hwf
        have hW := lintegral_detTrackedEval_squeezeWith_wBlock1024_le
          hTrOps.modLimbs (FieldModel.modulus F) hTrOps.modLimbs_toNat
          (hTrOps.modLimbs_toNat ▸ hTrOps.modLimbs_lt) hTrOps.two_pow_254_lt_mod
          hTrOps.ofCanonical hTrOps.fallbackOne true firstLabels tr4 "ipa_u_scale" htr4_sz
          pref st hlen hwf
        have hProgEq :
            (do
              let (w, tr5) ← ROTranscript.squeezeWith hTrOps.modLimbs hTrOps.ofCanonical hTrOps.fallbackOne true tr4 "ipa_u_scale"
              if w == 0 then pure (Except.error s!"{side}.IPA.verify: zero w")
              else do
                let roundsRes ← romReplayIPARounds trOps side prf.L prf.R 0 tr5 (Array.emptyWithCapacity rPoint.size)
                let .ok (us, tr6) := roundsRes | pure (Except.error s!"{side}.IPA.verify: round replay failed")
                let tr7 := trOps.absorbPoint tr6 "ipa_schnorr" prf.rSchnorr
                let (c, tr8) ← ROTranscript.squeezeWith hTrOps.modLimbs hTrOps.ofCanonical hTrOps.fallbackZero false tr7 "ipa_schnorr"
                let uInvs := batchInvert us
                let b0 := computeFinalB rPoint us uInvs
                let s' := foldGenScalars prf.z1 us uInvs
                let .ok gAcc := C.commitChecked ck s' | pure (Except.error s!"{side}.IPA.verify: commitChecked failed")
                let uScaled := C.ipaOps.jacToAffine (C.ipaOps.affineScalarMul uIpa w)
                let lhsBase := C.ipaOps.jacAdd (C.ipaOps.affineScalarMul comm c)
                  (C.ipaOps.affineScalarMul uScaled (c * vEval))
                let lhs := C.ipaOps.jacAdd
                  (IPACore.verifyLhsLoop C.ipaOps prf.L prf.R us uInvs c 0 lhsBase)
                  (C.ipaOps.affineToJac prf.rSchnorr)
                let rhs := C.ipaOps.jacAdd
                  (C.ipaOps.jacAdd gAcc (C.ipaOps.affineScalarMul uScaled (prf.z1 * b0)))
                  (C.ipaOps.affineScalarMul (C.ckH ck) prf.z2)
                if !C.ipaOps.jacEq lhs rhs then
                  pure (Except.error s!"{side}.IPA.verify: Schnorr check failed")
                else pure (Except.ok tr8)) =
            (ROTranscript.squeezeWith hTrOps.modLimbs hTrOps.ofCanonical hTrOps.fallbackOne true tr4 "ipa_u_scale" >>=
              fun p => if p.1 == 0 then pure (Except.error s!"{side}.IPA.verify: zero w")
                else romReplayIPARounds trOps side prf.L prf.R 0 p.2 (Array.emptyWithCapacity rPoint.size) >>=
                  ipaPostRounds (C := C) trOps side uIpa ck comm rPoint vEval prf p.1) := by
          congr 1; funext ⟨w, tr5⟩; dsimp only; split_ifs
          · rfl
          · congr 1; funext rr; cases rr with
            | error _ => rfl
            | ok ur => rcases ur with ⟨us, tr6⟩; dsimp only [ipaPostRounds]; rw [hTrOps.squeeze_eq]; rfl
        have hStepW' :
            (∫⁻ suff : List Digest32,
                wBlock 1024 (detTrackedEval 1024 hTrOps.modLimbs firstLabels (pref ++ suff)
                  (do
                    let (w, tr5) ← ROTranscript.squeezeWith hTrOps.modLimbs hTrOps.ofCanonical hTrOps.fallbackOne true tr4 "ipa_u_scale"
                    if w == 0 then pure (Except.error s!"{side}.IPA.verify: zero w")
                    else do
                      let roundsRes ← romReplayIPARounds trOps side prf.L prf.R 0 tr5 (Array.emptyWithCapacity rPoint.size)
                      let .ok (us, tr6) := roundsRes | pure (Except.error s!"{side}.IPA.verify: round replay failed")
                      let tr7 := trOps.absorbPoint tr6 "ipa_schnorr" prf.rSchnorr
                      let (c, tr8) ← ROTranscript.squeezeWith hTrOps.modLimbs hTrOps.ofCanonical hTrOps.fallbackZero false tr7 "ipa_schnorr"
                      let uInvs := batchInvert us
                      let b0 := computeFinalB rPoint us uInvs
                      let s' := foldGenScalars prf.z1 us uInvs
                      let .ok gAcc := C.commitChecked ck s' | pure (Except.error s!"{side}.IPA.verify: commitChecked failed")
                      let uScaled := C.ipaOps.jacToAffine (C.ipaOps.affineScalarMul uIpa w)
                      let lhsBase := C.ipaOps.jacAdd (C.ipaOps.affineScalarMul comm c)
                        (C.ipaOps.affineScalarMul uScaled (c * vEval))
                      let lhs := C.ipaOps.jacAdd
                        (IPACore.verifyLhsLoop C.ipaOps prf.L prf.R us uInvs c 0 lhsBase)
                        (C.ipaOps.affineToJac prf.rSchnorr)
                      let rhs := C.ipaOps.jacAdd
                        (C.ipaOps.jacAdd gAcc (C.ipaOps.affineScalarMul uScaled (prf.z1 * b0)))
                        (C.ipaOps.affineScalarMul (C.ckH ck) prf.z2)
                      if !C.ipaOps.jacEq lhs rhs then
                        pure (Except.error s!"{side}.IPA.verify: Schnorr check failed")
                      else pure (Except.ok tr8)) st).2
              ∂𝒟[sampleList (Ans := Digest32)
                ((1 + transcriptSqueezeMaxAttempts) +
                  (k * (1 + transcriptSqueezeMaxAttempts) + (1 + transcriptSqueezeMaxAttempts)))]) ≤
            (∫⁻ suff1 : List Digest32,
                wBlock 1024 (detTrackedEval 1024 hTrOps.modLimbs firstLabels (pref ++ suff1)
                  (ROTranscript.squeezeWith hTrOps.modLimbs hTrOps.ofCanonical hTrOps.fallbackOne true tr4 "ipa_u_scale") st).2
              ∂𝒟[sampleList (Ans := Digest32) (1 + transcriptSqueezeMaxAttempts)]) +
              ((k + 1 : Nat) : ℝ≥0∞) * squeezeTailBound := by
          rw [hProgEq]; exact hstepW
        refine hStepW'.trans ?_
        calc _ ≤ (wBlock 1024 st + squeezeTailBound) + ((k + 1 : Nat) : ℝ≥0∞) * squeezeTailBound :=
              add_le_add hW le_rfl
          _ = wBlock 1024 st + ((k + 2 : Nat) : ℝ≥0∞) * squeezeTailBound := by push_cast; ring

lemma lintegral_detTrackedEval_ipaVerifDet_wBlock1024_le
    {F Comm Jac CK StdInst RelInst G : Type}
    [FieldModel F] [TranscriptField F] [AddCommGroup G]
    [C : LawfulCommitmentCurve F Comm Jac CK StdInst RelInst G]
    {trOps : ROTranscriptOps F Comm}
    (hTrOps : LawfulROTranscriptOps F Comm C.ipaOps.affineIsOnCurve trOps)
    (firstLabels : List String) (side : String) (deriveU? : Option Comm) (ck : CK) (k : Nat)
    (pOut : ROTranscript × Comm × Array F × F × IPAProof Comm F)
    (pref : List Digest32) (st : ROTrackState)
    (hlen : st.realized.size = pref.length) (hwf : WellFormedWBlock 1024 hTrOps.modLimbs st) :
    let : MeasurableSpace (List Digest32) := ⊤
    (∫⁻ suff : List Digest32,
        wBlock 1024 (detTrackedEval 1024 hTrOps.modLimbs firstLabels (pref ++ suff)
          (ipaVerifDet (C := C) trOps side deriveU? ck k pOut) st).2
      ∂𝒟[sampleList (Ans := Digest32) ((k + 2) * (1 + transcriptSqueezeMaxAttempts))]) ≤
      wBlock 1024 st + ((k + 2 : Nat) : ℝ≥0∞) * squeezeTailBound := by
  intro _
  rcases pOut with ⟨tr0, comm, rPoint, vEval, prf⟩
  dsimp only [ipaVerifDet]
  by_cases hrne : (rPoint.size != k) = true
  · simp only [hrne, ↓reduceIte, detTrackedEval_pure, MeasureTheory.lintegral_const,
      evalDist_apply_univ_eq_one, mul_one]
    exact le_self_add
  · have hrSz : rPoint.size = k := by simpa [bne_iff_ne] using hrne
    simp only [hrne, Bool.false_eq_true, ↓reduceIte]
    have hdrop : ∀ suff : List Digest32,
        (detTrackedEval 1024 hTrOps.modLimbs firstLabels (pref ++ suff)
          (withForkLog (romVerifyIPA C.ipaOps trOps side deriveU? (C.ckGens ck).size (C.ckH ck)
            (C.commitChecked ck) tr0 comm rPoint vEval prf) >>= fun p =>
              pure (if p.1.isOk then some ((comm, rPoint, vEval), (rPoint, vEval, ipaEraseProof prf), p.2)
                else none)) st).2 =
        (detTrackedEval 1024 hTrOps.modLimbs firstLabels (pref ++ suff)
          (romVerifyIPA C.ipaOps trOps side deriveU? (C.ckGens ck).size (C.ckH ck)
            (C.commitChecked ck) tr0 comm rPoint vEval prf) st).2 := fun suff => by
      rw [detTrackedEval_bind, detTrackedEval_pure]
      exact congrArg Prod.snd (detTrackedEval_withForkLog_eq 1024 hTrOps.modLimbs firstLabels
        (pref ++ suff) _ st)
    simp_rw [hdrop]
    exact lintegral_detTrackedEval_romVerifyIPA_wBlock1024_le hTrOps firstLabels side deriveU? ck
      tr0 comm rPoint vEval prf hrSz pref st hlen hwf

end IPAAux

/-- `wBlock 1024` expectation bound for `ipaProgDet`:
`E[wBlock 1024 (detTrackedEval ... ipaProgDet {})] ≤ (Q + k + 2) * squeezeTailBound`. -/
lemma ipa_wBlock1024_lintegral_le
    {F Comm Jac CK StdInst RelInst G : Type}
    [FieldModel F] [TranscriptField F] [AddCommGroup G]
    [C : LawfulCommitmentCurve F Comm Jac CK StdInst RelInst G]
    {trOps : ROTranscriptOps F Comm}
    (hTrOps : LawfulROTranscriptOps F Comm C.ipaOps.affineIsOnCurve trOps)
    (side : String) (deriveU? : Option Comm) (ck : CK) {k Q : Nat}
    (detProver : OracleComp Sha256ROSpec (ROTranscript × Comm × Array F × F × IPAProof Comm F))
    (hQ : detProver.IsTotalQueryBound Q) :
    let : MeasurableSpace (List Digest32) := ⊤
    (∫⁻ ω : List Digest32,
        wBlock 1024 (detTrackedEval 1024 hTrOps.modLimbs ["ipa_u_scale"] ω
          (ipaProgDet (C := C) trOps side deriveU? ck k detProver) {}).2
      ∂𝒟[sampleList (Ans := Digest32) (Q + (k + 2) * (1 + transcriptSqueezeMaxAttempts))]) ≤
      ((Q + k + 2 : Nat) : ℝ≥0∞) * squeezeTailBound := by
  intro _
  have hBnd := lintegral_detTrackedEval_bind_wBlock1024_le
    hTrOps.modLimbs (FieldModel.modulus F) hTrOps.modLimbs_toNat
    (hTrOps.modLimbs_toNat ▸ hTrOps.modLimbs_lt) hTrOps.two_pow_254_lt_mod
    ["ipa_u_scale"] detProver (ipaVerifDet (C := C) trOps side deriveU? ck k)
    ((k + 2) * (1 + transcriptSqueezeMaxAttempts))
    (isTotalQueryBound_ipaVerifDet hTrOps side deriveU? ck k)
    (((k + 2 : Nat) : ℝ≥0∞) * squeezeTailBound)
    (fun pOut pref st hlen hwf =>
      IPAAux.lintegral_detTrackedEval_ipaVerifDet_wBlock1024_le hTrOps ["ipa_u_scale"]
        side deriveU? ck k pOut pref st hlen hwf)
    Q hQ [] {} rfl (wellFormedWBlock_empty 1024 hTrOps.modLimbs)
  simp only [List.nil_append] at hBnd
  refine hBnd.trans ?_
  have hw0 : wBlock 1024 ({} : ROTrackState) = 0 := by simp [wBlock]
  rw [hw0, zero_add]
  have hsq : ((1 / 2 : ℝ≥0∞) ^ 1024) = squeezeTailBound := rfl
  rw [hsq]
  push_cast
  ring_nf
  exact le_rfl

/-- Squeeze-fallback probability bound for `ipaProgDet`:
the probability that an accepting IPA run hits the 1024-attempt rejection fallback at `w`, any
round challenge `u_j`, or `c` is at most `(Q + k + 2) * squeezeTailBound`. -/
lemma ipa_squeezeFallback_le
    {F Comm Jac CK StdInst RelInst G : Type}
    [FieldModel F] [TranscriptField F] [AddCommGroup G]
    [C : LawfulCommitmentCurve F Comm Jac CK StdInst RelInst G]
    {trOps : ROTranscriptOps F Comm}
    (hTrOps : LawfulROTranscriptOps F Comm C.ipaOps.affineIsOnCurve trOps)
    (side : String) (uIpa : Comm) (ck : CK) {k Q : Nat} (hk1 : 1 ≤ k)
    (detProver : OracleComp Sha256ROSpec (ROTranscript × Comm × Array F × F × IPAProof Comm F))
    (hQ : detProver.IsTotalQueryBound Q) :
    let progDet := ipaProgDet (C := C) trOps side (some uIpa) ck k detProver
    Pr{let ω ← sampleList (Ans := Digest32) (Q + (k + 2) * (1 + transcriptSqueezeMaxAttempts))}[
        ∃ v sp, runView progDet ω = some v ∧
          ipaDecodeStage4 k hTrOps.modLimbs hTrOps.ofCanonical
            hTrOps.fallbackZero hTrOps.fallbackOne v = some sp ∧
          let cFinal := (detEval (fun _ d => d) default ω progDet ∅ (fun _ => none) #[]).2.1
          let expandAns := fun (slot : Nat) =>
            ((List.range transcriptSqueezeMaxAttempts).map fun i =>
              encodeExpandQueryBytes transcriptExpandDomainTag (ω.getD slot default) i.toUInt64).map
              fun q => (cFinal q).getD default
          firstAcceptedDigest hTrOps.modLimbs true (expandAns sp.wSlot) = none ∨
            (∃ j : Fin k, firstAcceptedDigest hTrOps.modLimbs true (expandAns (sp.uSlots j)) = none) ∨
            firstAcceptedDigest hTrOps.modLimbs false (expandAns sp.cSlot) = none] ≤
      ((Q + k + 2 : Nat) : ℝ≥0∞) * squeezeTailBound := by
  set progDet := ipaProgDet (C := C) trOps side (some uIpa) ck k detProver
  set N_max := Q + (k + 2) * (1 + transcriptSqueezeMaxAttempts)
  let : MeasurableSpace (List Digest32) := ⊤
  dsimp only
  rw [prEvent_eq_evalDist_of_discrete]
  let E : Set (List Digest32) := {ω | ∃ v sp, runView progDet ω = some v ∧
    ipaDecodeStage4 k hTrOps.modLimbs hTrOps.ofCanonical
      hTrOps.fallbackZero hTrOps.fallbackOne v = some sp ∧
    let cFinal := (detEval (fun _ d => d) default ω progDet ∅ (fun _ => none) #[]).2.1
    let expandAns := fun (slot : Nat) =>
      ((List.range transcriptSqueezeMaxAttempts).map fun i =>
        encodeExpandQueryBytes transcriptExpandDomainTag (ω.getD slot default) i.toUInt64).map
        fun q => (cFinal q).getD default
    firstAcceptedDigest hTrOps.modLimbs true (expandAns sp.wSlot) = none ∨
      (∃ j : Fin k, firstAcceptedDigest hTrOps.modLimbs true (expandAns (sp.uSlots j)) = none) ∨
      firstAcceptedDigest hTrOps.modLimbs false (expandAns sp.cSlot) = none}
  have hInd : 𝒟[sampleList (Ans := Digest32) N_max] E =
      ∫⁻ ω, Set.indicator E (fun _ => (1 : ℝ≥0∞)) ω ∂𝒟[sampleList (Ans := Digest32) N_max] := by
    rw [MeasureTheory.lintegral_indicator_const MeasurableSet.of_discrete, one_mul]
  change 𝒟[sampleList (Ans := Digest32) N_max] E ≤ _
  rw [hInd]
  refine (MeasureTheory.lintegral_mono fun ω => ?_).trans
    (ipa_wBlock1024_lintegral_le hTrOps side (some uIpa) ck detProver hQ)
  by_cases hE : ω ∈ E
  · simp only [Set.indicator_of_mem hE]
    rcases hE with ⟨v, sp, hRun, hDec, hMiss⟩
    obtain ⟨tr⟩ := ipaProgDet_accept_trace hTrOps side uIpa ck hk1 detProver ω v hRun
    have hsp : sp = tr.sp := Option.some.inj (hDec.symm.trans tr.decode_eq)
    subst hsp
    set st := (detTrackedEval 1024 hTrOps.modLimbs ["ipa_u_scale"] ω progDet {}).2
    have hwf : WellFormedWBlock 1024 hTrOps.modLimbs st :=
      IPAAux.detTrackedEval_wellFormedWBlock 1024 hTrOps.modLimbs ["ipa_u_scale"] ω progDet {}
        (wellFormedWBlock_empty 1024 hTrOps.modLimbs)
    have hCacheEq : st.cache = (detEval (fun _ d => d) default ω progDet ∅ (fun _ => none) #[]).2.1 :=
      congrArg (fun x => x.2.1) (detTrackedEval_detEval 1024 hTrOps.modLimbs ["ipa_u_scale"] ω progDet {})
    rcases hMiss with hw | ⟨j, hu⟩ | hc
    · have hfa := tr.w_firstAcc.2 (by convert hw using 1)
      refine one_le_wBlock1024_of_missed_1024 hTrOps.modLimbs true st hwf
        (ω.getD tr.sp.wSlot default) fun t ht => ?_
      simpa [hCacheEq] using hfa t ht
    · have hfa := (tr.u_firstAcc j).2 (by convert hu using 1)
      refine one_le_wBlock1024_of_missed_1024 hTrOps.modLimbs true st hwf
        (ω.getD (tr.sp.uSlots j) default) fun t ht => ?_
      simpa [hCacheEq] using hfa t ht
    · have hfa := tr.c_firstAcc.2 (by convert hc using 1)
      refine one_le_wBlock1024_of_missed_1024 hTrOps.modLimbs false st hwf
        (ω.getD tr.sp.cSlot default) fun t ht => ?_
      simpa [hCacheEq] using hfa t ht
  · simp [Set.indicator_of_notMem hE]

/-! ## Section 7: Expected-Call Bound (`ipa_expectedCalls_le`) -/

/-- Expected rewinder query bound for `ipaRewinder` on `ipaProgDet` for ALL `Q` and `1 ≤ k ≤ 62`:
`Rewinding.expectedCalls (runDetROMExtractionExperiment _ ipaProgDet ipaRewinder) ≤ 5 * (Q + 1) * 5 ^ k`. -/
lemma ipa_expectedCalls_le
    {F Comm Jac CK StdInst RelInst G : Type}
    [FieldModel F] [TranscriptField F] [AddCommGroup G]
    [C : LawfulCommitmentCurve F Comm Jac CK StdInst RelInst G]
    {trOps : ROTranscriptOps F Comm}
    (hTrOps : LawfulROTranscriptOps F Comm C.ipaOps.affineIsOnCurve trOps)
    (side : String) (uIpa : Comm) (ck : CK)
    {k Q nMod : Nat} (hk1 : 1 ≤ k) (hk62 : k ≤ 62)
    (detProver : OracleComp Sha256ROSpec (ROTranscript × Comm × Array F × F × IPAProof Comm F))
    (hQ : detProver.IsTotalQueryBound Q) :
    Rewinding.expectedCalls (runDetROMExtractionExperiment (fun _ d => d)
      (ipaProgDet (C := C) trOps side (some uIpa) ck k detProver)
      (ipaRewinder k Q nMod hTrOps.modLimbs hTrOps.ofCanonical
        hTrOps.fallbackZero hTrOps.fallbackOne)) ≤
      (5 * (Q + 1) * 5 ^ k : ℝ≥0∞) := by
  set progDet := ipaProgDet (C := C) trOps side (some uIpa) ck k detProver
  set N_max := Q + (k + 2) * (1 + transcriptSqueezeMaxAttempts)
  have hQG : progDet.IsTotalQueryBound N_max :=
    isTotalQueryBound_ipaProgDet hTrOps side (some uIpa) ck detProver hQ
  by_cases hLarge : 182 * 2 ^ 121 ≤ Q + (k + 3) * (1 + transcriptSqueezeMaxAttempts)
  · have hRew : ipaRewinder k Q nMod hTrOps.modLimbs hTrOps.ofCanonical
        hTrOps.fallbackZero hTrOps.fallbackOne = fun _ => pure none := by
      dsimp only [ipaRewinder]; simp only [hLarge, ↓reduceIte]
    rw [hRew]
    refine (expectedCalls_runDetROM_le_one_add progDet hQG (fun _ => pure none) 0 ?_).trans ?_
    · refine (MeasureTheory.lintegral_mono (g := fun _ => (0 : ℝ≥0∞)) fun ω => ?_).trans (by simp)
      cases runView progDet ω <;> simp [evalPureRew_pure, Rewinding.expectedCalls_pure]
    · rw [add_zero]
      have hNat : 1 ≤ 5 * (Q + 1) * 5 ^ k := by
        have h5 : 1 ≤ 5 ^ k := Nat.one_le_pow k 5 (by norm_num)
        nlinarith
      exact_mod_cast hNat
  · have hQle : Q ≤ N_max := by omega
    have hNmax : N_max < 182 * 2 ^ 121 := by
      dsimp only [N_max, transcriptSqueezeMaxAttempts] at hLarge ⊢
      omega
    have hGap : N_max ≤ Q + 2 ^ 121 := by
      have hpow : 64 * 1025 ≤ 2 ^ 121 := by norm_num
      dsimp only [N_max, transcriptSqueezeMaxAttempts]
      nlinarith
    refine (expectedCalls_runDetROM_le_one_add progDet hQG _
      (((8 * 3 ^ k - 3 : Nat) : ℝ≥0∞) * (Q + 1 : ℝ≥0∞)) ?_).trans
      (expectedCalls_stage4_ipa_arith Q k hk1)
    have hPt : ∀ v0,
        Rewinding.expectedCalls (evalPureRew progDet N_max
          (ipaRewinder k Q nMod hTrOps.modLimbs hTrOps.ofCanonical
            hTrOps.fallbackZero hTrOps.fallbackOne v0)) ≤
        Rewinding.expectedCalls (evalPureRew progDet N_max
          (stage4SolveW (ipaDecodeStage4 k hTrOps.modLimbs hTrOps.ofCanonical
            hTrOps.fallbackZero hTrOps.fallbackOne) (nMod - 1) v0)) := by
      intro v0
      dsimp only [ipaRewinder]
      simp only [hLarge, ↓reduceIte]
      let : MeasurableSpace (Option (Stage4Out F (2 ^ k)) × Nat) := ⊤
      rw [evalPureRew_bind, Rewinding.expectedCalls_bind, expectedCalls_eq_lintegral_snd]
      refine MeasureTheory.lintegral_mono fun ⟨opt, c⟩ => ?_
      cases opt with
      | none => simp [evalPureRew_pure, Rewinding.expectedCalls_pure]
      | some out =>
          cases out <;> simp [evalPureRew_pure, Rewinding.expectedCalls_pure]
    have hW := expectedCalls_stage4SolveW_le hQ hQG
      (ipaDecodeStage4 k hTrOps.modLimbs hTrOps.ofCanonical hTrOps.fallbackZero hTrOps.fallbackOne)
      (ipa_slotUniqueAfterProver_w hTrOps side uIpa ck hk1 detProver)
      (ipa_slotUniqueAfterProver_c hTrOps side uIpa ck hk1 detProver)
      (ipa_slotUniqueAfterProver_u hTrOps side uIpa ck hk1 detProver)
      (ipa_keyMultiplicityBound_c hTrOps side uIpa ck hk1 detProver)
      (ipa_keyMultiplicityBound_u hTrOps side uIpa ck hk1 detProver)
      hQle hNmax hGap (nMod - 1)
    dsimp only [progDet, ipaProgDet] at hPt ⊢
    refine (MeasureTheory.lintegral_mono fun ω => ?_).trans hW
    cases runView (detProver >>= ipaVerifDet (C := C) trOps side (some uIpa) ck k) ω with
    | none => exact le_rfl
    | some v0 => exact hPt v0

/-! ## Section 8: Arithmetic Error Slack (`ipa_error_arith`) -/

lemma three_mul_pasta_q_sub_one_le : 3 * (Pasta.q - 1) ≤ 2 ^ 256 := by
  unfold Pasta.q; norm_num

lemma three_mul_pasta_p_sub_one_le : 3 * (Pasta.p - 1) ≤ 2 ^ 256 := by
  unfold Pasta.p; norm_num

/-- Arithmetic slack folding the IPA `forbHit`, squeeze-fallback, and Stage-4 failure bounds into
`ipaROMError nMod k Q` (`= (Q + 1) * ipaInteractiveError nMod k + (Q + k + 3) * squeezeTailBound +
sha256BirthdayBound (Q + (k + 3) * (1 + transcriptSqueezeMaxAttempts))`). -/
lemma ipa_error_arith {nMod k Q : Nat}
    (h254 : 2 ^ 254 < nMod) (_h3 : 3 * (nMod - 1) ≤ 2 ^ 256)
    (hk1 : 1 ≤ k) (hk62 : k ≤ 62) :
    (((Q + (k + 2)) * (Q + (k + 2) - 1) / 2 : Nat) : ℝ≥0∞) / (2 ^ 256 : ℝ≥0∞) +
      ((Q + k + 2 : Nat) : ℝ≥0∞) * squeezeTailBound +
      ((2 * k * (40 + k) + 6 * k + 220 : Nat) : ℝ≥0∞) * (Q + 1 : ℝ≥0∞) /
        ((nMod - 1 : Nat) : ℝ≥0∞) ≤
    (Q + 1 : ℝ≥0∞) * ipaInteractiveError nMod k +
      (Q + k + 3 : ℝ≥0∞) * squeezeTailBound +
      sha256BirthdayBound (Q + (k + 3) * (1 + transcriptSqueezeMaxAttempts)) := by
  have hSlack := sha256BirthdayBound_ratchet_slack (Q := Q) (R := k + 2) h254 (by omega)
  have hPolyNat :
      (2 * k * (40 + k) + 6 * k + 220) * (Q + 1) ≤
        (256 * (k + 2) + 256) * Q + 131072 * (k + 2) * (k + 2) := by
    have hQcoeff : 2 * k * (40 + k) + 6 * k + 220 ≤ 256 * (k + 2) + 256 := by nlinarith
    have h1coeff : 2 * k * (40 + k) + 6 * k + 220 ≤ 131072 * (k + 2) * (k + 2) := by nlinarith
    nlinarith
  have hTermMod :
      ((2 * k * (40 + k) + 6 * k + 220 : Nat) : ℝ≥0∞) * (Q + 1 : ℝ≥0∞) /
          ((nMod - 1 : Nat) : ℝ≥0∞) ≤
        (((256 * (k + 2) + 256) * Q + 131072 * (k + 2) * (k + 2) : Nat) : ℝ≥0∞) /
          ((nMod - 1 : Nat) : ℝ≥0∞) := by
    refine ENNReal.div_le_div_right ?_ _
    have hCast : ((2 * k * (40 + k) + 6 * k + 220 : Nat) : ℝ≥0∞) * (Q + 1 : ℝ≥0∞) =
        (((2 * k * (40 + k) + 6 * k + 220) * (Q + 1) : Nat) : ℝ≥0∞) := by
      push_cast; rfl
    rw [hCast]
    exact_mod_cast hPolyNat
  have hSqLe : ((Q + k + 2 : Nat) : ℝ≥0∞) * squeezeTailBound ≤
      (Q + k + 3 : ℝ≥0∞) * squeezeTailBound := by
    have hNat : ((Q + k + 2 : Nat) : ℝ≥0∞) ≤ (Q + k + 3 : ℝ≥0∞) := by
      push_cast
      have h23 : (2 : ℝ≥0∞) ≤ 3 := by norm_num
      gcongr
    gcongr
  have hSlackDrop :
      (((Q + (k + 2)) * (Q + (k + 2) - 1) / 2 : Nat) : ℝ≥0∞) / (2 ^ 256 : ℝ≥0∞) +
        (((256 * (k + 2) + 256) * Q + 131072 * (k + 2) * (k + 2) : Nat) : ℝ≥0∞) /
          ((nMod - 1 : Nat) : ℝ≥0∞) ≤
      sha256BirthdayBound (Q + (k + 3) * (1 + transcriptSqueezeMaxAttempts)) := by
    refine le_trans ?_ hSlack
    have h1 : (((Q + (k + 2)) * (Q + (k + 2) - 1) / 2 : Nat) : ℝ≥0∞) / (2 ^ 256 : ℝ≥0∞) ≤
        (((Q + (k + 2)) * (Q + (k + 2) - 1) / 2 : Nat) : ℝ≥0∞) / (2 ^ 256 : ℝ≥0∞) +
          ((1024 * (k + 2) * (k + 2) : Nat) : ℝ≥0∞) / (2 ^ 256 : ℝ≥0∞) := le_self_add
    exact add_le_add h1 le_rfl
  calc
    (((Q + (k + 2)) * (Q + (k + 2) - 1) / 2 : Nat) : ℝ≥0∞) / (2 ^ 256 : ℝ≥0∞) +
        ((Q + k + 2 : Nat) : ℝ≥0∞) * squeezeTailBound +
        ((2 * k * (40 + k) + 6 * k + 220 : Nat) : ℝ≥0∞) * (Q + 1 : ℝ≥0∞) /
          ((nMod - 1 : Nat) : ℝ≥0∞)
      = ((Q + k + 2 : Nat) : ℝ≥0∞) * squeezeTailBound +
          ((((Q + (k + 2)) * (Q + (k + 2) - 1) / 2 : Nat) : ℝ≥0∞) / (2 ^ 256 : ℝ≥0∞) +
            ((2 * k * (40 + k) + 6 * k + 220 : Nat) : ℝ≥0∞) * (Q + 1 : ℝ≥0∞) /
              ((nMod - 1 : Nat) : ℝ≥0∞)) := by ring
    _ ≤ (Q + k + 3 : ℝ≥0∞) * squeezeTailBound +
          ((((Q + (k + 2)) * (Q + (k + 2) - 1) / 2 : Nat) : ℝ≥0∞) / (2 ^ 256 : ℝ≥0∞) +
            (((256 * (k + 2) + 256) * Q + 131072 * (k + 2) * (k + 2) : Nat) : ℝ≥0∞) /
              ((nMod - 1 : Nat) : ℝ≥0∞)) := add_le_add hSqLe (add_le_add le_rfl hTermMod)
    _ ≤ (Q + k + 3 : ℝ≥0∞) * squeezeTailBound +
          sha256BirthdayBound (Q + (k + 3) * (1 + transcriptSqueezeMaxAttempts)) :=
        add_le_add le_rfl hSlackDrop
    _ ≤ (Q + 1 : ℝ≥0∞) * ipaInteractiveError nMod k +
          (Q + k + 3 : ℝ≥0∞) * squeezeTailBound +
          sha256BirthdayBound (Q + (k + 3) * (1 + transcriptSqueezeMaxAttempts)) := by
        rw [add_assoc ((Q + 1 : ℝ≥0∞) * ipaInteractiveError nMod k)]
        exact le_add_self

end BellaNova.Nova.Protocol
