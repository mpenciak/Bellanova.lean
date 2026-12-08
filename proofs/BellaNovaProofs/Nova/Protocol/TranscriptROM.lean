module

public import BellaNovaProofs.Nova.Protocol.Defs
import BellaNovaProofs.Field.Sqrt

/-!
# Transcript Framing Injectivity, RNG Refinement, Runtime Anchors, & Wire Codec (`I3a`)

Wave `I3a` specification and proofs: `ByteTranscript` & SAFE `IOPattern` domain separation and
duplex-sponge injectivity modulo reachable capacity-lane collision, `< (1 / 2) ^ 1024`
rejection-sampling TV bounds, state-preserving `SeededRNG` refinement, concrete SHA-256
prover/verifier refinement anchors, and `"BNVACS01"` succinct byte-size and canonical wire codec.
-/

@[expose] public section

namespace BellaNova.Nova.Protocol

open BellaNova BellaNova.Nova OracleComp OracleSpec
open scoped ENNReal


/-! ### Top-Level Theorems — Pillar 4: Transcript & RNG Oracle Refinement (`D20`) -/

/-- **Domain-tag disjointness & prefix-freeness (`D20` item 1)**: all SHA-256 domain separation
tags in `novaSha256DomainTags` are pairwise distinct, strictly non-empty, and prefix-free as UTF-8
byte arrays, and Primary/Secondary branch forks (`absorbU64 "curve_branch" 0` vs. `1`) are distinct. -/
theorem novaSha256DomainTags_prefixFree_disjoint :
    novaSha256DomainTags.Nodup ∧
    (∀ t ∈ novaSha256DomainTags, 0 < t.toUTF8.size) ∧
    (∀ t₁ ∈ novaSha256DomainTags, ∀ t₂ ∈ novaSha256DomainTags,
      t₁.toUTF8.data.toList <+: t₂.toUTF8.data.toList → t₁ = t₂) ∧
    (TranscriptItem.u64 "curve_branch" 0).encodeBytes ≠
      (TranscriptItem.u64 "curve_branch" 1).encodeBytes := by
  refine ⟨by decide, by decide, by decide, fun h => by
    have h' := congrArg ByteArray.data h
    revert h'
    decide⟩

private theorem forIn'_id_pure {α β : Type} (l : List α) (acc : β) (f : β → α → β) :
    (forIn' l acc (fun x _ s => pure (ForInStep.yield (f s x))) : Id β) =
      pure (l.foldl f acc) := by
  induction l generalizing acc with
  | nil => rfl
  | cons a t ih =>
      simp only [List.forIn'_cons, pure_bind]
      exact ih (f acc a)

private theorem forIn_arr_id_foldl {α β : Type} (arr : Array α) (acc : β) (f : β → α → β) :
    (do let __s ← forIn arr acc (fun x s => pure (ForInStep.yield (f s x))); pure __s : Id β) =
      arr.foldl f acc := by
  rw [← Array.foldl_toList, ← Array.forIn_toList]
  change (do let __s ← forIn' arr.toList acc (fun x _ s => pure (ForInStep.yield (f s x)))
             pure __s : Id β) = _
  rw [forIn'_id_pure]
  rfl

private theorem byteArray_data_append (a b : ByteArray) :
    (a ++ b).data.toList = a.data.toList ++ b.data.toList := by
  rw [ByteArray.data_append, Array.toList_append]

private theorem byteArray_append_assoc (a b c : ByteArray) :
    (a ++ b) ++ c = a ++ (b ++ c) := by
  apply ByteArray.ext
  rw [ByteArray.data_append, ByteArray.data_append, ByteArray.data_append, ByteArray.data_append,
    Array.append_assoc]

private theorem byteArray_empty_append (a : ByteArray) :
    ByteArray.empty ++ a = a := by
  apply ByteArray.ext
  rw [ByteArray.data_append]
  have h0 : ByteArray.empty.data = #[] := rfl
  rw [h0, Array.empty_append]

private theorem byteArray_append_empty (a : ByteArray) :
    a ++ ByteArray.empty = a := by
  apply ByteArray.ext
  rw [ByteArray.data_append]
  have h0 : ByteArray.empty.data = #[] := rfl
  rw [h0, Array.append_empty]

private theorem byteArray_push_eq_append (ba : ByteArray) (b : UInt8) :
    ba.push b = ba ++ ByteArray.mk #[b] := by
  apply ByteArray.ext
  rw [ByteArray.data_push, ByteArray.data_append]
  rfl

private theorem encodeUInt64LE_eq (x : UInt64) :
    encodeUInt64LE x = ByteArray.mk #[
      x.toUInt8, (x >>> 8).toUInt8, (x >>> 16).toUInt8, (x >>> 24).toUInt8,
      (x >>> 32).toUInt8, (x >>> 40).toUInt8, (x >>> 48).toUInt8, (x >>> 56).toUInt8] := by
  dsimp only [encodeUInt64LE]
  have hb : ∀ (k : Nat), k < 64 →
      UInt8.ofNat ((x.toNat >>> k) &&& 0xff) = (x >>> UInt64.ofNat k).toUInt8 := by
    intro k hk
    apply UInt8.toNat_inj.mp
    have hff : (0xff : Nat) = 2 ^ 8 - 1 := rfl
    rw [hff, Nat.and_two_pow_sub_one_eq_mod]
    dsimp only [UInt64.toUInt8]
    rw [UInt8.toNat_ofNat', UInt8.toNat_ofNat', UInt64.toNat_shiftRight]
    have hkn : (UInt64.ofNat k).toNat = k := by
      rw [UInt64.toNat_ofNat']
      exact Nat.mod_eq_of_lt (lt_trans hk (by decide : 64 < 2 ^ 64))
    rw [hkn, Nat.mod_eq_of_lt hk]
    change _ % 2 ^ 8 = _ % 2 ^ 8
    rw [Nat.mod_mod]
  have h0 : UInt8.ofNat (x.toNat &&& 0xff) = x.toUInt8 := by
    simpa using hb 0 (by omega)
  rw [h0, hb 8 (by omega), hb 16 (by omega), hb 24 (by omega),
    hb 32 (by omega), hb 40 (by omega), hb 48 (by omega), hb 56 (by omega)]
  rfl

private theorem sha256_updateBytes_eq_foldl (s : Sha256.State) (data : ByteArray) :
    Sha256.updateBytes s data = data.data.toList.foldl Sha256.updateByte s := by
  dsimp only [Sha256.updateBytes, Id.run]
  rw [Std.Legacy.Range.forIn_eq_forIn_range']
  simp only [Std.Legacy.Range.size, Nat.sub_zero, Nat.add_sub_cancel, Nat.div_one]
  change (do let __s ← forIn' (List.range' 0 data.size) s
               (fun i _ __s => pure (ForInStep.yield (Sha256.updateByte __s (data.get! i))))
             pure __s : Id Sha256.State) = _
  rw [forIn'_id_pure]
  dsimp only [bind, pure, Id.instMonad]
  have hgen : ∀ (k n : Nat) (hk : k + n ≤ data.size) (acc : Sha256.State),
      (List.range' k n).foldl (fun acc' i => Sha256.updateByte acc' (data.get! i)) acc =
        ((data.data.toList.drop k).take n).foldl Sha256.updateByte acc := by
    intro k n hk acc
    induction n generalizing k acc with
    | zero => simp
    | succ n ih =>
        rw [List.range'_succ, List.foldl_cons]
        have hlt : k < data.data.toList.length := by
          rw [Array.length_toList]; exact lt_of_lt_of_le (by omega) hk
        have hget : data.get! k = data.data.toList[k] := by
          change data.data[k]! = data.data.toList[k]
          rw [getElem!_pos data.data k (by rw [← Array.length_toList]; exact hlt)]
          rfl
        have hdrop : data.data.toList.drop k = data.data.toList[k] :: data.data.toList.drop (k + 1) :=
          List.drop_eq_getElem_cons hlt
        rw [hdrop, List.take_succ_cons, List.foldl_cons, ← hget]
        exact ih (k + 1) (by omega) _
  have h0 := hgen 0 data.size (by omega) s
  rw [List.drop_zero, List.take_of_length_le (by rw [Array.length_toList]; rfl)] at h0
  exact h0

private theorem sha256_updateBytes_append (s : Sha256.State) (a b : ByteArray) :
    Sha256.updateBytes (Sha256.updateBytes s a) b = Sha256.updateBytes s (a ++ b) := by
  rw [sha256_updateBytes_eq_foldl, sha256_updateBytes_eq_foldl, sha256_updateBytes_eq_foldl,
    byteArray_data_append, List.foldl_append]

private theorem sha256_updateByte_eq_updateBytes (s : Sha256.State) (b : UInt8) :
    Sha256.updateByte s b = Sha256.updateBytes s (ByteArray.mk #[b]) := by
  rw [sha256_updateBytes_eq_foldl]
  rfl

private theorem sha256_updateByte_lt (s : Sha256.State) (b : UInt8) (hlt : s.bufLen < 63) :
    Sha256.updateByte s b =
      { s with buf := s.buf.set! s.bufLen b, bufLen := s.bufLen + 1, totalBytes := s.totalBytes + 1 } := by
  dsimp only [Sha256.updateByte]
  have hne : (s.bufLen + 1 == 64) = false := beq_false_of_ne (by omega)
  rw [hne]
  rfl

private theorem sha256_updateUInt64LE_eq_updateBytes (s : Sha256.State) (x : UInt64) :
    Sha256.updateUInt64LE s x = Sha256.updateBytes s (encodeUInt64LE x) := by
  rw [encodeUInt64LE_eq x, sha256_updateBytes_eq_foldl]
  change Sha256.updateUInt64LE s x =
    [x.toUInt8, (x >>> 8).toUInt8, (x >>> 16).toUInt8, (x >>> 24).toUInt8,
      (x >>> 32).toUInt8, (x >>> 40).toUInt8, (x >>> 48).toUInt8, (x >>> 56).toUInt8].foldl
      Sha256.updateByte s
  dsimp only [Sha256.updateUInt64LE]
  by_cases hpos : s.bufLen ≤ 56
  · simp only [hpos, ↓reduceIte, List.foldl_cons, List.foldl_nil]
    rw [sha256_updateByte_lt s x.toUInt8 (by omega)]
    rw [sha256_updateByte_lt { s with buf := s.buf.set! s.bufLen x.toUInt8, bufLen := s.bufLen + 1, totalBytes := s.totalBytes + 1 } (x >>> 8).toUInt8 (by dsimp; omega)]
    rw [sha256_updateByte_lt { s with buf := (s.buf.set! s.bufLen x.toUInt8).set! (s.bufLen + 1) (x >>> 8).toUInt8, bufLen := s.bufLen + 1 + 1, totalBytes := s.totalBytes + 1 + 1 } (x >>> 16).toUInt8 (by dsimp; omega)]
    rw [sha256_updateByte_lt _ (x >>> 24).toUInt8 (by dsimp; omega)]
    rw [sha256_updateByte_lt _ (x >>> 32).toUInt8 (by dsimp; omega)]
    rw [sha256_updateByte_lt _ (x >>> 40).toUInt8 (by dsimp; omega)]
    rw [sha256_updateByte_lt _ (x >>> 48).toUInt8 (by dsimp; omega)]
    dsimp only [Sha256.updateByte]
    have hbl : s.bufLen + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 = s.bufLen + 8 := by omega
    have htb : s.totalBytes + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 = s.totalBytes + 8 := by bv_normalize
    have ha1 : s.bufLen + 1 + 1 = s.bufLen + 2 := by omega
    have ha2 : s.bufLen + 1 + 1 + 1 = s.bufLen + 3 := by omega
    have ha3 : s.bufLen + 1 + 1 + 1 + 1 = s.bufLen + 4 := by omega
    have ha4 : s.bufLen + 1 + 1 + 1 + 1 + 1 = s.bufLen + 5 := by omega
    have ha5 : s.bufLen + 1 + 1 + 1 + 1 + 1 + 1 = s.bufLen + 6 := by omega
    have ha6 : s.bufLen + 1 + 1 + 1 + 1 + 1 + 1 + 1 = s.bufLen + 7 := by omega
    rw [ha1, ha2, ha3, ha4, ha5, ha6, hbl, htb]
  · simp only [hpos, ↓reduceIte, List.foldl_cons, List.foldl_nil]

private theorem pushU64LE_eq_append (ba : ByteArray) (v : UInt64) :
    BellaNova.MSM.pushU64LE ba v = ba ++ encodeUInt64LE v := by
  rw [encodeUInt64LE_eq v]
  dsimp only [BellaNova.MSM.pushU64LE]
  apply ByteArray.ext
  apply Array.toList_inj.mp
  rw [ByteArray.data_append]
  simp only [ByteArray.data_push, Array.toList_push, Array.toList_append, List.append_assoc]
  rfl

private theorem pushLimbs4LE_eq_append (ba : ByteArray) (l : Limbs4) :
    BellaNova.MSM.pushLimbs4LE ba l = ba ++ BellaNova.MSM.pushLimbs4LE ByteArray.empty l := by
  dsimp only [BellaNova.MSM.pushLimbs4LE]
  simp only [pushU64LE_eq_append, byteArray_empty_append, byteArray_append_assoc]

private theorem sha256_updateLimbs4LE_eq_updateBytes (s : Sha256.State) (l : Limbs4) :
    Sha256.updateLimbs4LE s l = Sha256.updateBytes s (BellaNova.MSM.pushLimbs4LE ByteArray.empty l) := by
  have hpush : BellaNova.MSM.pushLimbs4LE ByteArray.empty l =
      ((encodeUInt64LE l.l0 ++ encodeUInt64LE l.l1) ++ encodeUInt64LE l.l2) ++ encodeUInt64LE l.l3 := by
    dsimp only [BellaNova.MSM.pushLimbs4LE]
    rw [pushU64LE_eq_append ByteArray.empty, byteArray_empty_append,
      pushU64LE_eq_append, pushU64LE_eq_append, pushU64LE_eq_append]
  dsimp only [Sha256.updateLimbs4LE]
  rw [sha256_updateUInt64LE_eq_updateBytes, sha256_updateUInt64LE_eq_updateBytes,
    sha256_updateUInt64LE_eq_updateBytes, sha256_updateUInt64LE_eq_updateBytes,
    sha256_updateBytes_append, sha256_updateBytes_append, sha256_updateBytes_append,
    ← byteArray_append_assoc, ← byteArray_append_assoc, hpush]

private theorem absorbFramedHeader_eq_updateBytes (st : Sha256.State) (tag : UInt8) (label : String) :
    absorbFramedHeader st tag label = Sha256.updateBytes st (encodeFramedHeaderBytes tag label) := by
  dsimp only [absorbFramedHeader, encodeFramedHeaderBytes]
  rw [sha256_updateByte_eq_updateBytes, sha256_updateUInt64LE_eq_updateBytes,
    sha256_updateBytes_append, sha256_updateBytes_append, byteArray_append_assoc]

private theorem updateCanonicalPointRaw_eq_updateBytes {F : Type} (toLimbs : F → Limbs4)
    (st : Sha256.State) (isInf : Bool) (x y : F) :
    updateCanonicalPointRaw toLimbs st isInf x y =
      Sha256.updateBytes st (encodeCanonicalPointBytes toLimbs isInf x y) := by
  cases isInf
  · simp only [updateCanonicalPointRaw, encodeCanonicalPointBytes, Bool.false_eq_true, ↓reduceIte]
    rw [sha256_updateByte_eq_updateBytes, sha256_updateLimbs4LE_eq_updateBytes,
      sha256_updateLimbs4LE_eq_updateBytes, sha256_updateBytes_append, sha256_updateBytes_append]
    rw [pushLimbs4LE_eq_append (ByteArray.mk #[0]), pushLimbs4LE_eq_append (ByteArray.mk #[0] ++ _),
      byteArray_append_assoc]
  · simp only [updateCanonicalPointRaw, encodeCanonicalPointBytes, ↓reduceIte]
    rw [sha256_updateByte_eq_updateBytes, sha256_updateLimbs4LE_eq_updateBytes,
      sha256_updateLimbs4LE_eq_updateBytes, sha256_updateBytes_append, sha256_updateBytes_append]
    rw [pushLimbs4LE_eq_append (ByteArray.mk #[1]), pushLimbs4LE_eq_append (ByteArray.mk #[1] ++ _),
      byteArray_append_assoc]

private theorem array_foldl_sha256 {α : Type} (writeElem : Sha256.State → α → Sha256.State)
    (encElem : α → ByteArray)
    (hw : ∀ st x, writeElem st x = Sha256.updateBytes st (encElem x))
    (arr : Array α) (st0 : Sha256.State) (base : ByteArray) :
    arr.foldl writeElem (Sha256.updateBytes st0 base) =
      Sha256.updateBytes st0 (arr.foldl (fun acc x => acc ++ encElem x) base) := by
  rw [← Array.foldl_toList, ← Array.foldl_toList]
  induction arr.toList generalizing base with
  | nil => rfl
  | cons a t ih =>
      simp only [List.foldl_cons, hw, sha256_updateBytes_append]
      exact ih (base ++ encElem a)

private theorem absorbArrayWith_eq_updateBytes {α : Type} (elemTag : UInt8)
    (writeElem : Sha256.State → α → Sha256.State)
    (encElem : α → ByteArray)
    (hw : ∀ st x, writeElem st x = Sha256.updateBytes st (encElem x))
    (tr : ByteTranscript) (label : String) (arr : Array α) :
    (ByteTranscript.absorbArrayWith elemTag writeElem tr label arr).state =
      Sha256.updateBytes tr.state
        (arr.foldl (fun acc x => acc ++ encElem x)
          (encodeFramedHeaderBytes (transcriptTagArrayMask ||| elemTag) label ++
            encodeUInt64LE arr.size.toUInt64)) := by
  dsimp only [ByteTranscript.absorbArrayWith, Id.run]
  rw [forIn_arr_id_foldl, absorbFramedHeader_eq_updateBytes, sha256_updateUInt64LE_eq_updateBytes,
    sha256_updateBytes_append]
  exact array_foldl_sha256 writeElem encElem hw arr tr.state _

private theorem transcriptItem_applyState_eq_updateBytes (st : Sha256.State) (item : TranscriptItem) :
    TranscriptItem.applyState st item = Sha256.updateBytes st item.encodeBytes := by
  cases item with
  | u64 l x =>
      dsimp only [TranscriptItem.applyState, ByteTranscript.absorbU64, TranscriptItem.encodeBytes]
      rw [absorbFramedHeader_eq_updateBytes, sha256_updateUInt64LE_eq_updateBytes, sha256_updateBytes_append]
  | vesta l x =>
      dsimp only [TranscriptItem.applyState, ByteTranscript.absorbVesta, TranscriptItem.encodeBytes]
      rw [absorbFramedHeader_eq_updateBytes, sha256_updateLimbs4LE_eq_updateBytes,
        sha256_updateBytes_append, ← pushLimbs4LE_eq_append]
  | pallas l x =>
      dsimp only [TranscriptItem.applyState, ByteTranscript.absorbPallas, TranscriptItem.encodeBytes]
      rw [absorbFramedHeader_eq_updateBytes, sha256_updateLimbs4LE_eq_updateBytes,
        sha256_updateBytes_append, ← pushLimbs4LE_eq_append]
  | pallasPoint l p =>
      dsimp only [TranscriptItem.applyState, ByteTranscript.absorbPallasPoint, TranscriptItem.encodeBytes]
      rw [absorbFramedHeader_eq_updateBytes, updateCanonicalPointRaw_eq_updateBytes, sha256_updateBytes_append]
  | vestaPoint l p =>
      dsimp only [TranscriptItem.applyState, ByteTranscript.absorbVestaPoint, TranscriptItem.encodeBytes]
      rw [absorbFramedHeader_eq_updateBytes, updateCanonicalPointRaw_eq_updateBytes, sha256_updateBytes_append]
  | vestaArray l xs =>
      dsimp only [TranscriptItem.applyState, ByteTranscript.absorbVestaArray, TranscriptItem.encodeBytes]
      have hfn : (fun acc x => BellaNova.MSM.pushLimbs4LE acc (VestaFp.toLimbs4 x)) =
          (fun acc x => acc ++ BellaNova.MSM.pushLimbs4LE ByteArray.empty (VestaFp.toLimbs4 x)) := by
        funext acc x; exact pushLimbs4LE_eq_append acc x.toLimbs4
      rw [hfn]
      exact absorbArrayWith_eq_updateBytes (α := VestaFp) transcriptTagVesta
        (fun st x => Sha256.updateLimbs4LE st x.toLimbs4)
        (fun x => BellaNova.MSM.pushLimbs4LE ByteArray.empty x.toLimbs4)
        (fun st x => sha256_updateLimbs4LE_eq_updateBytes st x.toLimbs4) ⟨st⟩ l xs
  | pallasArray l xs =>
      dsimp only [TranscriptItem.applyState, ByteTranscript.absorbPallasArray, TranscriptItem.encodeBytes]
      have hfn : (fun acc x => BellaNova.MSM.pushLimbs4LE acc (PallasFp.toLimbs4 x)) =
          (fun acc x => acc ++ BellaNova.MSM.pushLimbs4LE ByteArray.empty (PallasFp.toLimbs4 x)) := by
        funext acc x; exact pushLimbs4LE_eq_append acc x.toLimbs4
      rw [hfn]
      exact absorbArrayWith_eq_updateBytes (α := PallasFp) transcriptTagPallas
        (fun st x => Sha256.updateLimbs4LE st x.toLimbs4)
        (fun x => BellaNova.MSM.pushLimbs4LE ByteArray.empty x.toLimbs4)
        (fun st x => sha256_updateLimbs4LE_eq_updateBytes st x.toLimbs4) ⟨st⟩ l xs
  | pallasPointArray l ps =>
      dsimp only [TranscriptItem.applyState, ByteTranscript.absorbPallasPointArray, TranscriptItem.encodeBytes]
      exact absorbArrayWith_eq_updateBytes transcriptTagPallasPoint
        (fun st p => updateCanonicalPointRaw PallasFp.toLimbs4 st p.isInf p.x p.y)
        (fun p => encodeCanonicalPointBytes PallasFp.toLimbs4 p.isInf p.x p.y)
        (fun st p => updateCanonicalPointRaw_eq_updateBytes PallasFp.toLimbs4 st p.isInf p.x p.y)
        ⟨st⟩ l ps
  | vestaPointArray l ps =>
      dsimp only [TranscriptItem.applyState, ByteTranscript.absorbVestaPointArray, TranscriptItem.encodeBytes]
      exact absorbArrayWith_eq_updateBytes transcriptTagVestaPoint
        (fun st p => updateCanonicalPointRaw VestaFp.toLimbs4 st p.isInf p.x p.y)
        (fun p => encodeCanonicalPointBytes VestaFp.toLimbs4 p.isInf p.x p.y)
        (fun st p => updateCanonicalPointRaw_eq_updateBytes VestaFp.toLimbs4 st p.isInf p.x p.y)
        ⟨st⟩ l ps

private theorem list_prefix_split {α : Type} {a b c d : List α} (hlen : a.length = c.length)
    (h : a ++ b <+: c ++ d) : a = c ∧ b <+: d := by
  induction a generalizing c with
  | nil =>
      cases c with
      | nil => exact ⟨rfl, h⟩
      | cons _ _ => simp at hlen
  | cons x xs ih =>
      cases c with
      | nil => simp at hlen
      | cons y ys =>
          simp only [List.cons_append, List.cons_prefix_cons] at h
          rcases h with ⟨rfl, h'⟩
          have ⟨hxs, hd⟩ := ih (by simp at hlen; exact hlen) h'
          exact ⟨congrArg (x :: ·) hxs, hd⟩

private theorem list_prefix_head {α : Type} {x y : α} {xs ys : List α}
    (h : x :: xs <+: y :: ys) : x = y :=
  ((List.cons_prefix_cons).mp h).1

private theorem encodeUInt64LE_length (x : UInt64) :
    (encodeUInt64LE x).data.toList.length = 8 := by
  rw [encodeUInt64LE_eq]; rfl

private theorem encodeUInt64LE_inj : Function.Injective encodeUInt64LE := by
  intro x y h
  rw [encodeUInt64LE_eq, encodeUInt64LE_eq] at h
  have hd := congrArg (fun b : ByteArray => b.data.toList) h
  dsimp only [ByteArray.data, Array.toList] at hd
  simp only [List.cons.injEq, and_true] at hd
  rcases hd with ⟨h0, h1, h2, h3, h4, h5, h6, h7⟩
  have hbyte : ∀ (a b : UInt64) (k : Nat), k < 64 →
      (a >>> UInt64.ofNat k).toUInt8 = (b >>> UInt64.ofNat k).toUInt8 →
      (a.toNat / 2 ^ k) % 256 = (b.toNat / 2 ^ k) % 256 := by
    intro a b k hk he
    have ht := congrArg UInt8.toNat he
    dsimp only [UInt64.toUInt8] at ht
    rw [UInt8.toNat_ofNat', UInt8.toNat_ofNat', UInt64.toNat_shiftRight, UInt64.toNat_shiftRight] at ht
    have hkn : (UInt64.ofNat k).toNat = k := by
      rw [UInt64.toNat_ofNat']; exact Nat.mod_eq_of_lt (lt_trans hk (by decide : 64 < 2 ^ 64))
    rw [hkn, Nat.mod_eq_of_lt hk, Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow] at ht
    exact ht
  have hrec : ∀ (n : Nat), n < 2 ^ 64 →
      n = n % 256 + 256 * ((n / 2 ^ 8) % 256 + 256 * ((n / 2 ^ 16) % 256 + 256 *
        ((n / 2 ^ 24) % 256 + 256 * ((n / 2 ^ 32) % 256 + 256 * ((n / 2 ^ 40) % 256 + 256 *
          ((n / 2 ^ 48) % 256 + 256 * ((n / 2 ^ 56) % 256))))))) := by
    intro n hn
    have h7lt : n / 2 ^ 56 < 256 :=
      Nat.div_lt_of_lt_mul (lt_of_lt_of_le hn (by decide : 2 ^ 64 ≤ 2 ^ 56 * 256))
    rw [Nat.mod_eq_of_lt h7lt]
    have d8 : n / 2 ^ 8 / 256 = n / 2 ^ 16 := by rw [Nat.div_div_eq_div_mul]; rfl
    have d16 : n / 2 ^ 16 / 256 = n / 2 ^ 24 := by rw [Nat.div_div_eq_div_mul]; rfl
    have d24 : n / 2 ^ 24 / 256 = n / 2 ^ 32 := by rw [Nat.div_div_eq_div_mul]; rfl
    have d32 : n / 2 ^ 32 / 256 = n / 2 ^ 40 := by rw [Nat.div_div_eq_div_mul]; rfl
    have d40 : n / 2 ^ 40 / 256 = n / 2 ^ 48 := by rw [Nat.div_div_eq_div_mul]; rfl
    have d48 : n / 2 ^ 48 / 256 = n / 2 ^ 56 := by rw [Nat.div_div_eq_div_mul]; rfl
    rw [← d48, Nat.mod_add_div (n / 2 ^ 48) 256]
    rw [← d40, Nat.mod_add_div (n / 2 ^ 40) 256]
    rw [← d32, Nat.mod_add_div (n / 2 ^ 32) 256]
    rw [← d24, Nat.mod_add_div (n / 2 ^ 24) 256]
    rw [← d16, Nat.mod_add_div (n / 2 ^ 16) 256]
    rw [← d8, Nat.mod_add_div (n / 2 ^ 8) 256]
    rw [show n / 2 ^ 8 = n / 256 from rfl, Nat.mod_add_div n 256]
  have e0 := hbyte x y 0 (by omega) (by simpa using h0)
  have e1 := hbyte x y 8 (by omega) h1
  have e2 := hbyte x y 16 (by omega) h2
  have e3 := hbyte x y 24 (by omega) h3
  have e4 := hbyte x y 32 (by omega) h4
  have e5 := hbyte x y 40 (by omega) h5
  have e6 := hbyte x y 48 (by omega) h6
  have e7 := hbyte x y 56 (by omega) h7
  simp only [pow_zero, Nat.div_one] at e0
  apply UInt64.toNat_inj.mp
  rw [hrec x.toNat (UInt64.toNat_lt x), hrec y.toNat (UInt64.toNat_lt y)]
  rw [e0, e1, e2, e3, e4, e5, e6, e7]

private theorem encodeFramedHeaderBytes_prefix_split
    {tag₁ tag₂ : UInt8} {l₁ l₂ : String} {r₁ r₂ : List UInt8}
    (hl₁ : l₁.toUTF8.size < UInt64.size) (hl₂ : l₂.toUTF8.size < UInt64.size)
    (hp : (encodeFramedHeaderBytes tag₁ l₁).data.toList ++ r₁ <+:
      (encodeFramedHeaderBytes tag₂ l₂).data.toList ++ r₂) :
    tag₁ = tag₂ ∧ l₁ = l₂ ∧ r₁ <+: r₂ := by
  dsimp only [encodeFramedHeaderBytes] at hp
  simp only [byteArray_data_append, List.append_assoc] at hp
  have hhd : tag₁ :: ((encodeUInt64LE l₁.toUTF8.size.toUInt64).data.toList ++
      (l₁.toUTF8.data.toList ++ r₁)) <+:
      tag₂ :: ((encodeUInt64LE l₂.toUTF8.size.toUInt64).data.toList ++
        (l₂.toUTF8.data.toList ++ r₂)) := hp
  rcases (List.cons_prefix_cons).mp hhd with ⟨rfl, hp1⟩
  have ⟨henc, hp2⟩ := list_prefix_split
    (by rw [encodeUInt64LE_length, encodeUInt64LE_length]) hp1
  have henc_ba : encodeUInt64LE l₁.toUTF8.size.toUInt64 = encodeUInt64LE l₂.toUTF8.size.toUInt64 :=
    ByteArray.ext (Array.toList_inj.mp henc)
  have hu64 : l₁.toUTF8.size.toUInt64 = l₂.toUTF8.size.toUInt64 := encodeUInt64LE_inj henc_ba
  have hsz : l₁.toUTF8.size = l₂.toUTF8.size := by
    have ht := congrArg UInt64.toNat hu64
    dsimp only [Nat.toUInt64] at ht
    rwa [UInt64.toNat_ofNat', UInt64.toNat_ofNat', Nat.mod_eq_of_lt hl₁, Nat.mod_eq_of_lt hl₂] at ht
  have hlen_list : l₁.toUTF8.data.toList.length = l₂.toUTF8.data.toList.length := by
    dsimp only [ByteArray.size] at hsz
    rwa [Array.length_toList, Array.length_toList]
  have ⟨hl_list, hp3⟩ := list_prefix_split hlen_list hp2
  have hl_str : l₁ = l₂ :=
    String.toByteArray_inj.mp (ByteArray.ext (Array.toList_inj.mp hl_list))
  exact ⟨rfl, hl_str, hp3⟩

private theorem pushLimbs4LE_empty_length (l : Limbs4) :
    (BellaNova.MSM.pushLimbs4LE ByteArray.empty l).data.toList.length = 32 := by
  dsimp only [BellaNova.MSM.pushLimbs4LE]
  rw [pushU64LE_eq_append ByteArray.empty, byteArray_empty_append,
    pushU64LE_eq_append, pushU64LE_eq_append, pushU64LE_eq_append]
  simp only [byteArray_data_append, List.length_append, encodeUInt64LE_length]

private theorem pushLimbs4LE_empty_inj :
    Function.Injective (fun l : Limbs4 => BellaNova.MSM.pushLimbs4LE ByteArray.empty l) := by
  intro l₁ l₂ h
  have hd := congrArg (fun b : ByteArray => b.data.toList) h
  dsimp only [BellaNova.MSM.pushLimbs4LE] at hd
  rw [pushU64LE_eq_append ByteArray.empty, byteArray_empty_append,
    pushU64LE_eq_append, pushU64LE_eq_append, pushU64LE_eq_append,
    pushU64LE_eq_append ByteArray.empty, byteArray_empty_append,
    pushU64LE_eq_append, pushU64LE_eq_append, pushU64LE_eq_append] at hd
  simp only [byteArray_data_append] at hd
  have h012_3 := List.append_inj hd (by simp only [List.length_append, encodeUInt64LE_length])
  have h01_2 := List.append_inj h012_3.1 (by simp only [List.length_append, encodeUInt64LE_length])
  have h0_1 := List.append_inj h01_2.1 (by simp only [encodeUInt64LE_length])
  have e0 := encodeUInt64LE_inj (ByteArray.ext (Array.toList_inj.mp h0_1.1))
  have e1 := encodeUInt64LE_inj (ByteArray.ext (Array.toList_inj.mp h0_1.2))
  have e2 := encodeUInt64LE_inj (ByteArray.ext (Array.toList_inj.mp h01_2.2))
  have e3 := encodeUInt64LE_inj (ByteArray.ext (Array.toList_inj.mp h012_3.2))
  cases l₁; cases l₂; congr 1

private theorem pallasFp_toLimbs4_inj : Function.Injective PallasFp.toLimbs4 := by
  intro a b h
  have hn : a.toNat = b.toNat := congrArg Limbs4.toNat h
  rw [← PallasFp.cast_toNat a, ← PallasFp.cast_toNat b]
  exact congrArg (Nat.cast : ℕ → PallasFp) hn

private theorem vestaFp_toLimbs4_inj : Function.Injective VestaFp.toLimbs4 := by
  intro a b h
  have hn : a.toNat = b.toNat := congrArg Limbs4.toNat h
  rw [← VestaFp.cast_toNat a, ← VestaFp.cast_toNat b]
  exact congrArg (Nat.cast : ℕ → VestaFp) hn

private theorem encodeCanonicalPointBytes_length {F : Type} (toLimbs : F → Limbs4)
    (isInf : Bool) (x y : F) :
    (encodeCanonicalPointBytes toLimbs isInf x y).data.toList.length = 65 := by
  cases isInf
  · simp only [encodeCanonicalPointBytes, Bool.false_eq_true, ↓reduceIte]
    rw [pushLimbs4LE_eq_append (ByteArray.mk #[0]), pushLimbs4LE_eq_append (ByteArray.mk #[0] ++ _)]
    simp only [byteArray_data_append, List.length_append, pushLimbs4LE_empty_length]
    rfl
  · simp only [encodeCanonicalPointBytes, ↓reduceIte]
    rw [pushLimbs4LE_eq_append (ByteArray.mk #[1]), pushLimbs4LE_eq_append (ByteArray.mk #[1] ++ _)]
    simp only [byteArray_data_append, List.length_append, pushLimbs4LE_empty_length]
    rfl

private theorem pallas_canonicalPoint_prefix_split {p₁ p₂ : BellaNova.Pallas.Affine}
    {r₁ r₂ : List UInt8}
    (hp₁ : p₁.isOnCurve = true) (hp₂ : p₂.isOnCurve = true)
    (h : (encodeCanonicalPointBytes PallasFp.toLimbs4 p₁.isInf p₁.x p₁.y).data.toList ++ r₁ <+:
      (encodeCanonicalPointBytes PallasFp.toLimbs4 p₂.isInf p₂.x p₂.y).data.toList ++ r₂) :
    p₁ = p₂ ∧ r₁ <+: r₂ := by
  have ⟨hbytes, hr⟩ := list_prefix_split
    (by rw [encodeCanonicalPointBytes_length, encodeCanonicalPointBytes_length]) h
  refine ⟨?_, hr⟩
  cases hinf1 : p₁.isInf <;> cases hinf2 : p₂.isInf
  · simp only [encodeCanonicalPointBytes, hinf1, hinf2, Bool.false_eq_true, ↓reduceIte] at hbytes
    rw [pushLimbs4LE_eq_append (ByteArray.mk #[0]), pushLimbs4LE_eq_append (ByteArray.mk #[0] ++ _),
      pushLimbs4LE_eq_append (ByteArray.mk #[0]), pushLimbs4LE_eq_append (ByteArray.mk #[0] ++ _)] at hbytes
    simp only [byteArray_data_append, List.cons_append, List.nil_append] at hbytes
    change (0 :: _) = (0 :: _) at hbytes
    have h64 : (BellaNova.MSM.pushLimbs4LE ByteArray.empty p₁.x.toLimbs4).data.toList ++
        (BellaNova.MSM.pushLimbs4LE ByteArray.empty p₁.y.toLimbs4).data.toList =
        (BellaNova.MSM.pushLimbs4LE ByteArray.empty p₂.x.toLimbs4).data.toList ++
        (BellaNova.MSM.pushLimbs4LE ByteArray.empty p₂.y.toLimbs4).data.toList :=
      ((List.cons.injEq _ _ _ _).mp hbytes).2
    have hsp := List.append_inj h64
      (by rw [pushLimbs4LE_empty_length, pushLimbs4LE_empty_length])
    have hx := pallasFp_toLimbs4_inj (pushLimbs4LE_empty_inj (ByteArray.ext (Array.toList_inj.mp hsp.1)))
    have hy := pallasFp_toLimbs4_inj (pushLimbs4LE_empty_inj (ByteArray.ext (Array.toList_inj.mp hsp.2)))
    cases p₁; cases p₂; simp only [BellaNova.Pallas.Affine.mk.injEq] at *; exact ⟨hx, hy, hinf1.trans hinf2.symm⟩
  · simp only [encodeCanonicalPointBytes, hinf1, hinf2, Bool.false_eq_true, ↓reduceIte] at hbytes
    rw [pushLimbs4LE_eq_append (ByteArray.mk #[0]), pushLimbs4LE_eq_append (ByteArray.mk #[0] ++ _),
      pushLimbs4LE_eq_append (ByteArray.mk #[1]), pushLimbs4LE_eq_append (ByteArray.mk #[1] ++ _)] at hbytes
    simp only [byteArray_data_append, List.cons_append, List.nil_append] at hbytes
    cases hbytes
  · simp only [encodeCanonicalPointBytes, hinf1, hinf2, Bool.false_eq_true, ↓reduceIte] at hbytes
    rw [pushLimbs4LE_eq_append (ByteArray.mk #[1]), pushLimbs4LE_eq_append (ByteArray.mk #[1] ++ _),
      pushLimbs4LE_eq_append (ByteArray.mk #[0]), pushLimbs4LE_eq_append (ByteArray.mk #[0] ++ _)] at hbytes
    simp only [byteArray_data_append, List.cons_append, List.nil_append] at hbytes
    cases hbytes
  · dsimp only [BellaNova.Pallas.Affine.isOnCurve] at hp₁ hp₂
    simp only [hinf1, hinf2, ↓reduceIte, Bool.and_eq_true, beq_iff_eq] at hp₁ hp₂
    cases p₁; cases p₂
    simp only at hinf1 hinf2 hp₁ hp₂
    subst hinf1; subst hinf2; rw [hp₁.1, hp₁.2, hp₂.1, hp₂.2]

private theorem vesta_canonicalPoint_prefix_split {p₁ p₂ : BellaNova.Vesta.Affine}
    {r₁ r₂ : List UInt8}
    (hp₁ : p₁.isOnCurve = true) (hp₂ : p₂.isOnCurve = true)
    (h : (encodeCanonicalPointBytes VestaFp.toLimbs4 p₁.isInf p₁.x p₁.y).data.toList ++ r₁ <+:
      (encodeCanonicalPointBytes VestaFp.toLimbs4 p₂.isInf p₂.x p₂.y).data.toList ++ r₂) :
    p₁ = p₂ ∧ r₁ <+: r₂ := by
  have ⟨hbytes, hr⟩ := list_prefix_split
    (by rw [encodeCanonicalPointBytes_length, encodeCanonicalPointBytes_length]) h
  refine ⟨?_, hr⟩
  cases hinf1 : p₁.isInf <;> cases hinf2 : p₂.isInf
  · simp only [encodeCanonicalPointBytes, hinf1, hinf2, Bool.false_eq_true, ↓reduceIte] at hbytes
    rw [pushLimbs4LE_eq_append (ByteArray.mk #[0]), pushLimbs4LE_eq_append (ByteArray.mk #[0] ++ _),
      pushLimbs4LE_eq_append (ByteArray.mk #[0]), pushLimbs4LE_eq_append (ByteArray.mk #[0] ++ _)] at hbytes
    simp only [byteArray_data_append, List.cons_append, List.nil_append] at hbytes
    change (0 :: _) = (0 :: _) at hbytes
    have h64 : (BellaNova.MSM.pushLimbs4LE ByteArray.empty p₁.x.toLimbs4).data.toList ++
        (BellaNova.MSM.pushLimbs4LE ByteArray.empty p₁.y.toLimbs4).data.toList =
        (BellaNova.MSM.pushLimbs4LE ByteArray.empty p₂.x.toLimbs4).data.toList ++
        (BellaNova.MSM.pushLimbs4LE ByteArray.empty p₂.y.toLimbs4).data.toList :=
      ((List.cons.injEq _ _ _ _).mp hbytes).2
    have hsp := List.append_inj h64
      (by rw [pushLimbs4LE_empty_length, pushLimbs4LE_empty_length])
    have hx := vestaFp_toLimbs4_inj (pushLimbs4LE_empty_inj (ByteArray.ext (Array.toList_inj.mp hsp.1)))
    have hy := vestaFp_toLimbs4_inj (pushLimbs4LE_empty_inj (ByteArray.ext (Array.toList_inj.mp hsp.2)))
    cases p₁; cases p₂; simp only [BellaNova.Vesta.Affine.mk.injEq] at *; exact ⟨hx, hy, hinf1.trans hinf2.symm⟩
  · simp only [encodeCanonicalPointBytes, hinf1, hinf2, Bool.false_eq_true, ↓reduceIte] at hbytes
    rw [pushLimbs4LE_eq_append (ByteArray.mk #[0]), pushLimbs4LE_eq_append (ByteArray.mk #[0] ++ _),
      pushLimbs4LE_eq_append (ByteArray.mk #[1]), pushLimbs4LE_eq_append (ByteArray.mk #[1] ++ _)] at hbytes
    simp only [byteArray_data_append, List.cons_append, List.nil_append] at hbytes
    cases hbytes
  · simp only [encodeCanonicalPointBytes, hinf1, hinf2, Bool.false_eq_true, ↓reduceIte] at hbytes
    rw [pushLimbs4LE_eq_append (ByteArray.mk #[1]), pushLimbs4LE_eq_append (ByteArray.mk #[1] ++ _),
      pushLimbs4LE_eq_append (ByteArray.mk #[0]), pushLimbs4LE_eq_append (ByteArray.mk #[0] ++ _)] at hbytes
    simp only [byteArray_data_append, List.cons_append, List.nil_append] at hbytes
    cases hbytes
  · dsimp only [BellaNova.Vesta.Affine.isOnCurve] at hp₁ hp₂
    simp only [hinf1, hinf2, ↓reduceIte, Bool.and_eq_true, beq_iff_eq] at hp₁ hp₂
    cases p₁; cases p₂
    simp only at hinf1 hinf2 hp₁ hp₂
    subst hinf1; subst hinf2; rw [hp₁.1, hp₁.2, hp₂.1, hp₂.2]

private theorem array_foldl_append_data {α : Type} (arr : Array α) (enc : α → ByteArray)
    (base : ByteArray) :
    (arr.foldl (fun acc x => acc ++ enc x) base).data.toList =
      base.data.toList ++ arr.toList.flatMap (fun x => (enc x).data.toList) := by
  rw [← Array.foldl_toList]
  induction arr.toList generalizing base with
  | nil => simp
  | cons a t ih =>
      simp only [List.foldl_cons, List.flatMap_cons]
      simpa only [byteArray_data_append, List.append_assoc] using ih (base ++ enc a)

private theorem list_flatMap_prefix_split {α : Type} {P : α → Prop} {enc : α → ByteArray}
    {k : Nat} (_hk : ∀ a, (enc a).data.toList.length = k)
    (hinj : ∀ a b, P a → P b → ∀ r₁ r₂, (enc a).data.toList ++ r₁ <+: (enc b).data.toList ++ r₂ → a = b ∧ r₁ <+: r₂)
    {l₁ l₂ : List α} (hlen : l₁.length = l₂.length)
    (hp₁ : ∀ a ∈ l₁, P a) (hp₂ : ∀ a ∈ l₂, P a)
    {r₁ r₂ : List UInt8}
    (hp : l₁.flatMap (fun x => (enc x).data.toList) ++ r₁ <+:
      l₂.flatMap (fun x => (enc x).data.toList) ++ r₂) :
    l₁ = l₂ ∧ r₁ <+: r₂ := by
  induction l₁ generalizing l₂ with
  | nil =>
      cases l₂ with
      | nil => exact ⟨rfl, hp⟩
      | cons _ _ => simp at hlen
  | cons a₁ t₁ ih =>
      cases l₂ with
      | nil => simp at hlen
      | cons a₂ t₂ =>
          simp only [List.flatMap_cons, List.append_assoc] at hp
          have ⟨ha, hp'⟩ := hinj a₁ a₂ (hp₁ a₁ (by simp)) (hp₂ a₂ (by simp)) _ _ hp
          have ⟨ht, hr⟩ := ih (by simp at hlen; exact hlen)
            (fun x hx => hp₁ x (by simp [hx])) (fun x hx => hp₂ x (by simp [hx])) hp'
          exact ⟨congrArg₂ (· :: ·) ha ht, hr⟩

private theorem array_framed_prefix_split {α : Type} {P : α → Prop} {enc : α → ByteArray}
    {k : Nat} (hk : ∀ a, (enc a).data.toList.length = k)
    (hinj : ∀ a b, P a → P b → ∀ r₁ r₂, (enc a).data.toList ++ r₁ <+: (enc b).data.toList ++ r₂ → a = b ∧ r₁ <+: r₂)
    (tag : UInt8) (l₁ l₂ : String) (xs₁ xs₂ : Array α)
    (hl₁ : l₁.toUTF8.size < UInt64.size) (hl₂ : l₂.toUTF8.size < UInt64.size)
    (hs₁ : xs₁.size < UInt64.size) (hs₂ : xs₂.size < UInt64.size)
    (hp₁ : ∀ a ∈ xs₁, P a) (hp₂ : ∀ a ∈ xs₂, P a)
    {r₁ r₂ : List UInt8}
    (hp : (xs₁.foldl (fun acc x => acc ++ enc x)
          (encodeFramedHeaderBytes tag l₁ ++ encodeUInt64LE xs₁.size.toUInt64)).data.toList ++ r₁ <+:
      (xs₂.foldl (fun acc x => acc ++ enc x)
          (encodeFramedHeaderBytes tag l₂ ++ encodeUInt64LE xs₂.size.toUInt64)).data.toList ++ r₂) :
    l₁ = l₂ ∧ xs₁ = xs₂ ∧ r₁ <+: r₂ := by
  simp only [array_foldl_append_data, byteArray_data_append, List.append_assoc] at hp
  have ⟨_, hl, hp1⟩ := encodeFramedHeaderBytes_prefix_split hl₁ hl₂ hp
  have ⟨henc, hp2⟩ := list_prefix_split
    (by rw [encodeUInt64LE_length, encodeUInt64LE_length]) hp1
  have hu64 := encodeUInt64LE_inj (ByteArray.ext (Array.toList_inj.mp henc))
  have hsz : xs₁.size = xs₂.size := by
    have ht := congrArg UInt64.toNat hu64
    dsimp only [Nat.toUInt64] at ht
    rwa [UInt64.toNat_ofNat', UInt64.toNat_ofNat', Nat.mod_eq_of_lt hs₁, Nat.mod_eq_of_lt hs₂] at ht
  have hlen : xs₁.toList.length = xs₂.toList.length := by
    rw [Array.length_toList, Array.length_toList]
    exact hsz
  have ⟨hl_eq, hr⟩ := list_flatMap_prefix_split hk hinj hlen
    (fun a ha => hp₁ a (Array.mem_toList_iff.mp ha))
    (fun a ha => hp₂ a (Array.mem_toList_iff.mp ha)) hp2
  exact ⟨hl, Array.toList_inj.mp hl_eq, hr⟩

private def transcriptItemTag : TranscriptItem → UInt8
  | .u64 _ _ => transcriptTagU64
  | .vesta _ _ => transcriptTagVesta
  | .pallas _ _ => transcriptTagPallas
  | .pallasPoint _ _ => transcriptTagPallasPoint
  | .vestaPoint _ _ => transcriptTagVestaPoint
  | .vestaArray _ _ => transcriptTagArrayMask ||| transcriptTagVesta
  | .pallasArray _ _ => transcriptTagArrayMask ||| transcriptTagPallas
  | .pallasPointArray _ _ => transcriptTagArrayMask ||| transcriptTagPallasPoint
  | .vestaPointArray _ _ => transcriptTagArrayMask ||| transcriptTagVestaPoint

private theorem transcriptItem_encodeBytes_head (item : TranscriptItem) :
    ∃ rest, item.encodeBytes.data.toList = transcriptItemTag item :: rest := by
  cases item with
  | u64 l x =>
      exact ⟨_, by
        dsimp only [TranscriptItem.encodeBytes, transcriptItemTag, encodeFramedHeaderBytes]
        simp only [byteArray_data_append, List.append_assoc]
        rfl⟩
  | vesta l x =>
      exact ⟨_, by
        dsimp only [TranscriptItem.encodeBytes, transcriptItemTag, encodeFramedHeaderBytes]
        rw [pushLimbs4LE_eq_append, byteArray_data_append, byteArray_data_append, byteArray_data_append]
        simp only [List.append_assoc]
        rfl⟩
  | pallas l x =>
      exact ⟨_, by
        dsimp only [TranscriptItem.encodeBytes, transcriptItemTag, encodeFramedHeaderBytes]
        rw [pushLimbs4LE_eq_append, byteArray_data_append, byteArray_data_append, byteArray_data_append]
        simp only [List.append_assoc]
        rfl⟩
  | pallasPoint l p =>
      exact ⟨_, by
        dsimp only [TranscriptItem.encodeBytes, transcriptItemTag, encodeFramedHeaderBytes]
        simp only [byteArray_data_append, List.append_assoc]
        rfl⟩
  | vestaPoint l p =>
      exact ⟨_, by
        dsimp only [TranscriptItem.encodeBytes, transcriptItemTag, encodeFramedHeaderBytes]
        simp only [byteArray_data_append, List.append_assoc]
        rfl⟩
  | vestaArray l xs =>
      exact ⟨_, by
        dsimp only [TranscriptItem.encodeBytes, transcriptItemTag]
        have hfn : (fun acc (x : VestaFp) => BellaNova.MSM.pushLimbs4LE acc x.toLimbs4) =
            (fun acc x => acc ++ BellaNova.MSM.pushLimbs4LE ByteArray.empty x.toLimbs4) := by
          funext acc x; exact pushLimbs4LE_eq_append acc x.toLimbs4
        rw [hfn, array_foldl_append_data]
        dsimp only [encodeFramedHeaderBytes]
        simp only [byteArray_data_append, List.append_assoc]
        rfl⟩
  | pallasArray l xs =>
      exact ⟨_, by
        dsimp only [TranscriptItem.encodeBytes, transcriptItemTag]
        have hfn : (fun acc (x : PallasFp) => BellaNova.MSM.pushLimbs4LE acc x.toLimbs4) =
            (fun acc x => acc ++ BellaNova.MSM.pushLimbs4LE ByteArray.empty x.toLimbs4) := by
          funext acc x; exact pushLimbs4LE_eq_append acc x.toLimbs4
        rw [hfn, array_foldl_append_data]
        dsimp only [encodeFramedHeaderBytes]
        simp only [byteArray_data_append, List.append_assoc]
        rfl⟩
  | pallasPointArray l ps =>
      exact ⟨_, by
        dsimp only [TranscriptItem.encodeBytes, transcriptItemTag]
        rw [array_foldl_append_data]
        dsimp only [encodeFramedHeaderBytes]
        simp only [byteArray_data_append, List.append_assoc]
        rfl⟩
  | vestaPointArray l ps =>
      exact ⟨_, by
        dsimp only [TranscriptItem.encodeBytes, transcriptItemTag]
        rw [array_foldl_append_data]
        dsimp only [encodeFramedHeaderBytes]
        simp only [byteArray_data_append, List.append_assoc]
        rfl⟩

private theorem pushLimbs4LE_empty_prefix_split {l₁ l₂ : Limbs4} {r₁ r₂ : List UInt8}
    (hp : (BellaNova.MSM.pushLimbs4LE ByteArray.empty l₁).data.toList ++ r₁ <+:
      (BellaNova.MSM.pushLimbs4LE ByteArray.empty l₂).data.toList ++ r₂) :
    l₁ = l₂ ∧ r₁ <+: r₂ := by
  have ⟨henc, hr⟩ := list_prefix_split
    (by rw [pushLimbs4LE_empty_length, pushLimbs4LE_empty_length]) hp
  exact ⟨pushLimbs4LE_empty_inj (ByteArray.ext (Array.toList_inj.mp henc)), hr⟩

private theorem transcriptItem_prefix_split {item₁ item₂ : TranscriptItem} {r₁ r₂ : List UInt8}
    (hwf₁ : item₁.WellFormed) (hwf₂ : item₂.WellFormed)
    (hp : item₁.encodeBytes.data.toList ++ r₁ <+: item₂.encodeBytes.data.toList ++ r₂) :
    item₁ = item₂ ∧ r₁ <+: r₂ := by
  have ⟨t₁, ht₁⟩ := transcriptItem_encodeBytes_head item₁
  have ⟨t₂, ht₂⟩ := transcriptItem_encodeBytes_head item₂
  have hp_head := hp
  rw [ht₁, ht₂] at hp_head
  have hhd := list_prefix_head hp_head
  cases item₁ <;> cases item₂ <;>
    (try (exfalso; dsimp only [transcriptItemTag] at hhd; revert hhd; decide))
  · dsimp only [TranscriptItem.WellFormed] at hwf₁ hwf₂
    dsimp only [TranscriptItem.encodeBytes] at hp
    simp only [byteArray_data_append, List.append_assoc] at hp
    have ⟨_, hl, hp1⟩ := encodeFramedHeaderBytes_prefix_split hwf₁ hwf₂ hp
    have ⟨henc, hr⟩ := list_prefix_split (by rw [encodeUInt64LE_length, encodeUInt64LE_length]) hp1
    have hx := encodeUInt64LE_inj (ByteArray.ext (Array.toList_inj.mp henc))
    subst hl hx; exact ⟨rfl, hr⟩
  · dsimp only [TranscriptItem.WellFormed] at hwf₁ hwf₂
    dsimp only [TranscriptItem.encodeBytes] at hp
    rw [pushLimbs4LE_eq_append (encodeFramedHeaderBytes transcriptTagVesta _),
      pushLimbs4LE_eq_append (encodeFramedHeaderBytes transcriptTagVesta _)] at hp
    simp only [byteArray_data_append, List.append_assoc] at hp
    have ⟨_, hl, hp1⟩ := encodeFramedHeaderBytes_prefix_split hwf₁ hwf₂ hp
    have ⟨hlb, hr⟩ := pushLimbs4LE_empty_prefix_split hp1
    have hx := vestaFp_toLimbs4_inj hlb
    subst hl hx; exact ⟨rfl, hr⟩
  · dsimp only [TranscriptItem.WellFormed] at hwf₁ hwf₂
    dsimp only [TranscriptItem.encodeBytes] at hp
    rw [pushLimbs4LE_eq_append (encodeFramedHeaderBytes transcriptTagPallas _),
      pushLimbs4LE_eq_append (encodeFramedHeaderBytes transcriptTagPallas _)] at hp
    simp only [byteArray_data_append, List.append_assoc] at hp
    have ⟨_, hl, hp1⟩ := encodeFramedHeaderBytes_prefix_split hwf₁ hwf₂ hp
    have ⟨hlb, hr⟩ := pushLimbs4LE_empty_prefix_split hp1
    have hx := pallasFp_toLimbs4_inj hlb
    subst hl hx; exact ⟨rfl, hr⟩
  · dsimp only [TranscriptItem.WellFormed] at hwf₁ hwf₂
    dsimp only [TranscriptItem.encodeBytes] at hp
    simp only [byteArray_data_append, List.append_assoc] at hp
    have ⟨_, hl, hp1⟩ := encodeFramedHeaderBytes_prefix_split hwf₁.1 hwf₂.1 hp
    have ⟨hpt, hr⟩ := pallas_canonicalPoint_prefix_split hwf₁.2 hwf₂.2 hp1
    subst hl hpt; exact ⟨rfl, hr⟩
  · dsimp only [TranscriptItem.WellFormed] at hwf₁ hwf₂
    dsimp only [TranscriptItem.encodeBytes] at hp
    simp only [byteArray_data_append, List.append_assoc] at hp
    have ⟨_, hl, hp1⟩ := encodeFramedHeaderBytes_prefix_split hwf₁.1 hwf₂.1 hp
    have ⟨hpt, hr⟩ := vesta_canonicalPoint_prefix_split hwf₁.2 hwf₂.2 hp1
    subst hl hpt; exact ⟨rfl, hr⟩
  · dsimp only [TranscriptItem.WellFormed] at hwf₁ hwf₂
    dsimp only [TranscriptItem.encodeBytes] at hp
    have hfn : (fun acc (x : VestaFp) => BellaNova.MSM.pushLimbs4LE acc x.toLimbs4) =
        (fun acc x => acc ++ BellaNova.MSM.pushLimbs4LE ByteArray.empty x.toLimbs4) := by
      funext acc x; exact pushLimbs4LE_eq_append acc x.toLimbs4
    rw [hfn] at hp
    have ⟨hl, hxs, hr⟩ := array_framed_prefix_split (P := fun _ : VestaFp => True)
      (fun x => pushLimbs4LE_empty_length x.toLimbs4)
      (fun a b _ _ r₁ r₂ hp' => by
        have ⟨he, hr'⟩ := list_prefix_split
          (by rw [pushLimbs4LE_empty_length, pushLimbs4LE_empty_length]) hp'
        exact ⟨vestaFp_toLimbs4_inj (pushLimbs4LE_empty_inj (ByteArray.ext (Array.toList_inj.mp he))), hr'⟩)
      _ _ _ _ _ hwf₁.1 hwf₂.1 hwf₁.2 hwf₂.2 (fun _ _ => trivial) (fun _ _ => trivial) hp
    subst hl hxs; exact ⟨rfl, hr⟩
  · dsimp only [TranscriptItem.WellFormed] at hwf₁ hwf₂
    dsimp only [TranscriptItem.encodeBytes] at hp
    have hfn : (fun acc (x : PallasFp) => BellaNova.MSM.pushLimbs4LE acc x.toLimbs4) =
        (fun acc x => acc ++ BellaNova.MSM.pushLimbs4LE ByteArray.empty x.toLimbs4) := by
      funext acc x; exact pushLimbs4LE_eq_append acc x.toLimbs4
    rw [hfn] at hp
    have ⟨hl, hxs, hr⟩ := array_framed_prefix_split (P := fun _ : PallasFp => True)
      (fun x => pushLimbs4LE_empty_length x.toLimbs4)
      (fun a b _ _ r₁ r₂ hp' => by
        have ⟨he, hr'⟩ := list_prefix_split
          (by rw [pushLimbs4LE_empty_length, pushLimbs4LE_empty_length]) hp'
        exact ⟨pallasFp_toLimbs4_inj (pushLimbs4LE_empty_inj (ByteArray.ext (Array.toList_inj.mp he))), hr'⟩)
      _ _ _ _ _ hwf₁.1 hwf₂.1 hwf₁.2 hwf₂.2 (fun _ _ => trivial) (fun _ _ => trivial) hp
    subst hl hxs; exact ⟨rfl, hr⟩
  · dsimp only [TranscriptItem.WellFormed] at hwf₁ hwf₂
    dsimp only [TranscriptItem.encodeBytes] at hp
    have ⟨hl, hps, hr⟩ := array_framed_prefix_split
      (P := fun p : BellaNova.Pallas.Affine => p.isOnCurve = true)
      (fun p => encodeCanonicalPointBytes_length PallasFp.toLimbs4 p.isInf p.x p.y)
      (fun a b ha hb r₁ r₂ hp' => pallas_canonicalPoint_prefix_split ha hb hp')
      _ _ _ _ _ hwf₁.1 hwf₂.1 hwf₁.2.1 hwf₂.2.1 hwf₁.2.2 hwf₂.2.2 hp
    subst hl hps; exact ⟨rfl, hr⟩
  · dsimp only [TranscriptItem.WellFormed] at hwf₁ hwf₂
    dsimp only [TranscriptItem.encodeBytes] at hp
    have ⟨hl, hps, hr⟩ := array_framed_prefix_split
      (P := fun p : BellaNova.Vesta.Affine => p.isOnCurve = true)
      (fun p => encodeCanonicalPointBytes_length VestaFp.toLimbs4 p.isInf p.x p.y)
      (fun a b ha hb r₁ r₂ hp' => vesta_canonicalPoint_prefix_split ha hb hp')
      _ _ _ _ _ hwf₁.1 hwf₂.1 hwf₁.2.1 hwf₂.2.1 hwf₁.2.2 hwf₂.2.2 hp
    subst hl hps; exact ⟨rfl, hr⟩

/-- **Prefix-free byte-framing injectivity of `ByteTranscript` segments (`D20` item 1)**:
for any two well-formed `TranscriptSegment`s, if one encoded byte stream is a prefix of the other,
the two segments are identical. -/
theorem byteTranscript_segment_prefixFree_injective
    (seg₁ seg₂ : TranscriptSegment)
    (hwf₁ : seg₁.WellFormed) (hwf₂ : seg₂.WellFormed)
    (hpref : seg₁.encodeBytes.data.toList <+: seg₂.encodeBytes.data.toList) :
    seg₁ = seg₂ := by
  have hfold_bytes : ∀ (items : List TranscriptItem) (base : ByteArray),
      (items.foldl (fun acc item => acc ++ item.encodeBytes) base).data.toList =
        base.data.toList ++ items.flatMap (fun item => item.encodeBytes.data.toList) := by
    intro items base
    induction items generalizing base with
    | nil => simp
    | cons item rest ih =>
        simp only [List.foldl_cons, List.flatMap_cons]
        simpa only [byteArray_data_append, List.append_assoc] using ih (base ++ item.encodeBytes)
  dsimp only [TranscriptSegment.encodeBytes] at hpref
  simp only [byteArray_data_append, hfold_bytes, List.append_assoc] at hpref
  have hhdr : seg₁.header = seg₂.header ∧
      seg₁.items.flatMap (fun item => item.encodeBytes.data.toList) ++
        (encodeFramedHeaderBytes transcriptTagRatchet seg₁.ratchetLabel).data.toList <+:
      seg₂.items.flatMap (fun item => item.encodeBytes.data.toList) ++
        (encodeFramedHeaderBytes transcriptTagRatchet seg₂.ratchetLabel).data.toList := by
    rcases hwf₁ with ⟨hh₁, hi₁, hr₁⟩
    rcases hwf₂ with ⟨hh₂, hi₂, hr₂⟩
    cases h1 : seg₁.header <;> cases h2 : seg₂.header <;>
      simp only [h1, h2] at hh₁ hh₂ hpref
    · have ⟨_, hds, hp'⟩ := encodeFramedHeaderBytes_prefix_split hh₁ hh₂ hpref
      exact ⟨congrArg SegmentHeader.init hds, hp'⟩
    · exfalso
      have hrat0 : ∃ rest, transcriptRatchetDomainTag.toUTF8.data.toList = 0x62 :: rest :=
        ⟨transcriptRatchetDomainTag.toUTF8.data.toList.tail, by decide⟩
      rcases hrat0 with ⟨rest, hrat0⟩
      dsimp only [encodeFramedHeaderBytes] at hpref
      simp only [byteArray_data_append, List.append_assoc, hrat0, List.cons_append] at hpref
      have hc := list_prefix_head hpref
      exact absurd hc (by decide)
    · exfalso
      have hrat0 : ∃ rest, transcriptRatchetDomainTag.toUTF8.data.toList = 0x62 :: rest :=
        ⟨transcriptRatchetDomainTag.toUTF8.data.toList.tail, by decide⟩
      rcases hrat0 with ⟨rest, hrat0⟩
      dsimp only [encodeFramedHeaderBytes] at hpref
      simp only [byteArray_data_append, List.append_assoc, hrat0, List.cons_append] at hpref
      have hc := list_prefix_head hpref
      exact absurd hc (by decide)
    · simp only [byteArray_data_append, List.append_assoc] at hpref
      have ⟨_, hp2⟩ := list_prefix_split
        (a := transcriptRatchetDomainTag.toUTF8.data.toList)
        (c := transcriptRatchetDomainTag.toUTF8.data.toList) rfl hpref
      have hlen32 : ∀ (d : Digest32), d.toByteArray.data.toList.length = 32 := by
        intro d; simp [Digest32.toByteArray]
      have ⟨hs_list, hp3⟩ := list_prefix_split (by rw [hlen32, hlen32]) hp2
      have hs_eq : _ = _ := ByteArray.ext (Array.toList_inj.mp hs_list)
      have hs_dig : ∀ a b : Digest32, a.toByteArray = b.toByteArray → a = b := by
        intro a b hab
        apply Vector.ext
        intro i hi
        have hda := congrArg (fun x : ByteArray => x.data[i]!) hab
        simpa [Digest32.toByteArray, hi] using hda
      exact ⟨congrArg SegmentHeader.ratcheted (hs_dig _ _ hs_eq), hp3⟩
  have htail : ∀ (xs ys : List TranscriptItem),
      (∀ x ∈ xs, x.WellFormed) → (∀ y ∈ ys, y.WellFormed) →
      xs.flatMap (fun item => item.encodeBytes.data.toList) ++
          (encodeFramedHeaderBytes transcriptTagRatchet seg₁.ratchetLabel).data.toList <+:
        ys.flatMap (fun item => item.encodeBytes.data.toList) ++
          (encodeFramedHeaderBytes transcriptTagRatchet seg₂.ratchetLabel).data.toList →
      xs = ys ∧ seg₁.ratchetLabel = seg₂.ratchetLabel := by
    intro xs ys hxs hys hp
    induction xs generalizing ys with
    | nil =>
        cases ys with
        | nil =>
            simp only [List.flatMap_nil, List.nil_append] at hp
            have ⟨_, hl, _⟩ := encodeFramedHeaderBytes_prefix_split
              (tag₁ := transcriptTagRatchet) (tag₂ := transcriptTagRatchet)
              (r₁ := []) (r₂ := []) hwf₁.2.2 hwf₂.2.2
              (by simp only [List.append_nil]; exact hp)
            exact ⟨rfl, hl⟩
        | cons y yt =>
            exfalso
            have ⟨t, ht⟩ := transcriptItem_encodeBytes_head y
            have hne : transcriptTagRatchet ≠ transcriptItemTag y := by
              cases y <;> dsimp only [transcriptItemTag] <;> decide
            dsimp only [encodeFramedHeaderBytes] at hp
            simp only [List.flatMap_nil, List.nil_append, List.flatMap_cons,
              byteArray_data_append, List.append_assoc, ht, List.cons_append] at hp
            exact hne (list_prefix_head hp)
    | cons x xt ih =>
        cases ys with
        | nil =>
            exfalso
            have ⟨t, ht⟩ := transcriptItem_encodeBytes_head x
            have hne : transcriptItemTag x ≠ transcriptTagRatchet := by
              cases x <;> dsimp only [transcriptItemTag] <;> decide
            dsimp only [encodeFramedHeaderBytes] at hp
            simp only [List.flatMap_nil, List.nil_append, List.flatMap_cons,
              byteArray_data_append, List.append_assoc, ht, List.cons_append] at hp
            exact hne (list_prefix_head hp)
        | cons y yt =>
            simp only [List.flatMap_cons, List.append_assoc] at hp
            have ⟨hxy, hp'⟩ := transcriptItem_prefix_split
              (hxs x (by simp)) (hys y (by simp)) hp
            have ⟨hxt, hrl⟩ := ih yt
              (fun a ha => hxs a (by simp [ha])) (fun a ha => hys a (by simp [ha])) hp'
            exact ⟨congrArg₂ (· :: ·) hxy hxt, hrl⟩
  have ⟨hitems, hrl⟩ := htail seg₁.items seg₂.items hwf₁.2.1 hwf₂.2.1 hhdr.2
  cases seg₁; cases seg₂
  simp only [TranscriptSegment.mk.injEq] at *
  exact ⟨hhdr.1, hitems, hrl⟩

/-- **Streaming-to-byte-array refinement of `ByteTranscript.ratchet` (`D20` item 1)**:
for any well-formed `TranscriptSegment` (covering both `.init ds` and post-ratchet
`.ratcheted prevSeed` headers), running `SegmentHeader.initTranscript` + `TranscriptItem.applyState`
+ `ratchet` produces both the exact SHA-256 digest `Sha256.hash seg.encodeBytes` and the exact
post-ratchet continuation state `expandSeedBase transcriptRatchetDomainTag ...` whenever
`seg.encodeBytes.size < 2^61`. -/
theorem byteTranscript_ratchet_eq_hashBytes (seg : TranscriptSegment)
    (hwf : seg.WellFormed)
    (hlen : seg.encodeBytes.size < 2 ^ 61) :
    let tr0 := seg.header.initTranscript
    let st := seg.items.foldl TranscriptItem.applyState tr0.state
    let rOut := ByteTranscript.ratchet ⟨st⟩ seg.ratchetLabel
    rOut.1 = Sha256.hash seg.encodeBytes ∧
      rOut.2.state = expandSeedBase transcriptRatchetDomainTag (Sha256.hash seg.encodeBytes) := by
  have hhdr : seg.header.initTranscript.state =
      Sha256.updateBytes Sha256.init (match seg.header with
        | .init ds => encodeFramedHeaderBytes transcriptTagInit ds
        | .ratcheted seed => transcriptRatchetDomainTag.toUTF8 ++ seed.toByteArray) := by
    cases seg.header with
    | init ds =>
        dsimp only [SegmentHeader.initTranscript, ByteTranscript.init]
        exact absorbFramedHeader_eq_updateBytes Sha256.init transcriptTagInit ds
    | ratcheted seed =>
        dsimp only [SegmentHeader.initTranscript, expandSeedBase, Sha256.updateString]
        exact sha256_updateBytes_append Sha256.init transcriptRatchetDomainTag.toUTF8 seed.toByteArray
  have hfold_items : ∀ (items : List TranscriptItem) (base : ByteArray),
      items.foldl TranscriptItem.applyState (Sha256.updateBytes Sha256.init base) =
        Sha256.updateBytes Sha256.init (items.foldl (fun acc item => acc ++ item.encodeBytes) base) := by
    intro items base
    induction items generalizing base with
    | nil => rfl
    | cons item rest ih =>
        simp only [List.foldl_cons, transcriptItem_applyState_eq_updateBytes, sha256_updateBytes_append]
        exact ih (base ++ item.encodeBytes)
  have hstate :
      absorbFramedHeader (seg.items.foldl TranscriptItem.applyState seg.header.initTranscript.state)
        transcriptTagRatchet seg.ratchetLabel =
        Sha256.updateBytes Sha256.init seg.encodeBytes := by
    rw [hhdr, hfold_items, absorbFramedHeader_eq_updateBytes, sha256_updateBytes_append]
    rfl
  dsimp only [ByteTranscript.ratchet, Sha256.hash]
  rw [hstate]
  have _ := hwf
  have _ := hlen
  exact ⟨rfl, rfl⟩

/-- **SAFE `IOPattern` capacity-tag injectivity across Nova protocols (`D10`, `D20` item 1)**:
across all valid single-round `[.absorb n, .squeeze 1]` patterns (`0 < n < 2^31`) and all registered
protocol separators in `DomainTag.protocolDomainSeps` (`"NIFS"`, `"NCYC"`, `"IVCS"`, `"PPDG"`,
`"SPNG"`), the 128-bit SAFE capacity tag `DomainTag.ioPatternTag [.absorb n, .squeeze 1] sep` is
strictly `< 2^128` and injective in `(n, sep)` (both in `Nat` and when cast into any `[FieldModel F]`
with `2 ^ 128 < FieldModel.modulus F`, including `PallasFp` and `VestaFp`). -/
theorem safe_novaIOPattern_tag_injective
    {F : Type} [FieldModel F] (hMod : 2 ^ 128 < FieldModel.modulus F)
    {n₁ n₂ : Nat} {sep₁ sep₂ : UInt32}
    (hn₁ : 0 < n₁ ∧ n₁ < DomainTag.SpongeOp.countBound)
    (hn₂ : 0 < n₂ ∧ n₂ < DomainTag.SpongeOp.countBound)
    (hsep₁ : sep₁ ∈ DomainTag.protocolDomainSeps.map Prod.snd)
    (hsep₂ : sep₂ ∈ DomainTag.protocolDomainSeps.map Prod.snd)
    (heq : ((DomainTag.ioPatternTag [.absorb n₁, .squeeze 1] sep₁ : Nat) : F) =
           ((DomainTag.ioPatternTag [.absorb n₂, .squeeze 1] sep₂ : Nat) : F)) :
    n₁ = n₂ ∧ sep₁ = sep₂ := by
  have hBval : DomainTag.HASHER_BASE = 2 ^ 128 - 159 := rfl
  have hBlt : DomainTag.HASHER_BASE < 2 ^ 128 := by
    rw [hBval]; exact Nat.sub_lt (by positivity) (by positivity)
  have htag : ∀ (n : ℕ) (sep : UInt32), 0 < n → n < DomainTag.SpongeOp.countBound →
      DomainTag.ioPatternTag [DomainTag.SpongeOp.absorb n, DomainTag.SpongeOp.squeeze 1] sep =
        (DomainTag.HASHER_BASE * (n + 2 ^ 31) + DomainTag.HASHER_BASE ^ 2 +
          DomainTag.HASHER_BASE ^ 3 * sep.toNat) % 2 ^ 128 := by
    intro n sep hn0 _
    have hn0' : (n == 0) = false := beq_false_of_ne hn0.ne'
    have h10 : (1 == 0) = false := rfl
    dsimp only [DomainTag.ioPatternTag, List.foldl]
    rw [show DomainTag.SafeHasher.init.updateOp (DomainTag.SpongeOp.absorb n) =
        { xi := 1, state := 0, currentOp := .absorb n } by
      simp [DomainTag.SafeHasher.init, DomainTag.SafeHasher.updateOp, DomainTag.SpongeOp.matches,
        DomainTag.SpongeOp.combine]]
    rw [show ({ xi := 1, state := 0, currentOp := DomainTag.SpongeOp.absorb n } : DomainTag.SafeHasher).updateOp
        (.squeeze 1) =
        { xi := DomainTag.HASHER_BASE % 2 ^ 128,
          state := (DomainTag.HASHER_BASE % 2 ^ 128 * (n + 2 ^ 31)) % 2 ^ 128,
          currentOp := .squeeze 1 } by
      simp [DomainTag.SafeHasher.updateOp, DomainTag.SafeHasher.finishOp, DomainTag.SafeHasher.update,
        DomainTag.SpongeOp.matches, DomainTag.SpongeOp.count, DomainTag.SpongeOp.encode,
        DomainTag.u128Mod, hn0']]
    simp only [DomainTag.SafeHasher.finishOp, DomainTag.SafeHasher.update, DomainTag.SpongeOp.count,
      DomainTag.SpongeOp.encode, DomainTag.u128Mod, h10, Bool.false_eq_true, ↓reduceIte]
    rw [Nat.mod_eq_of_lt hBlt]
    change (_ : ℕ) ≡ _ [MOD 2 ^ 128]
    have h1 : DomainTag.HASHER_BASE * (n + 2 ^ 31) % 2 ^ 128 ≡
        DomainTag.HASHER_BASE * (n + 2 ^ 31) [MOD 2 ^ 128] := Nat.mod_modEq _ _
    have h2 : DomainTag.HASHER_BASE * DomainTag.HASHER_BASE % 2 ^ 128 ≡
        DomainTag.HASHER_BASE * DomainTag.HASHER_BASE [MOD 2 ^ 128] := Nat.mod_modEq _ _
    have h3 : (DomainTag.HASHER_BASE * DomainTag.HASHER_BASE % 2 ^ 128 *
        DomainTag.HASHER_BASE % 2 ^ 128) ≡
        DomainTag.HASHER_BASE ^ 3 [MOD 2 ^ 128] := by
      calc _ ≡ DomainTag.HASHER_BASE * DomainTag.HASHER_BASE % 2 ^ 128 * DomainTag.HASHER_BASE [MOD 2 ^ 128] := Nat.mod_modEq _ _
        _ ≡ DomainTag.HASHER_BASE * DomainTag.HASHER_BASE * DomainTag.HASHER_BASE [MOD 2 ^ 128] := h2.mul_right _
        _ = DomainTag.HASHER_BASE ^ 3 := by ring
    calc (DomainTag.HASHER_BASE * (n + 2 ^ 31) % 2 ^ 128 +
          DomainTag.HASHER_BASE * DomainTag.HASHER_BASE % 2 ^ 128 * 1 % 2 ^ 128) % 2 ^ 128 +
          DomainTag.HASHER_BASE * DomainTag.HASHER_BASE % 2 ^ 128 *
            DomainTag.HASHER_BASE % 2 ^ 128 * sep.toNat % 2 ^ 128
        ≡ (DomainTag.HASHER_BASE * (n + 2 ^ 31) % 2 ^ 128 +
          DomainTag.HASHER_BASE * DomainTag.HASHER_BASE % 2 ^ 128 * 1 % 2 ^ 128) +
          DomainTag.HASHER_BASE * DomainTag.HASHER_BASE % 2 ^ 128 *
            DomainTag.HASHER_BASE % 2 ^ 128 * sep.toNat [MOD 2 ^ 128] :=
          (Nat.mod_modEq _ _).add (Nat.mod_modEq _ _)
      _ ≡ (DomainTag.HASHER_BASE * (n + 2 ^ 31) +
          DomainTag.HASHER_BASE * DomainTag.HASHER_BASE) +
          DomainTag.HASHER_BASE ^ 3 * sep.toNat [MOD 2 ^ 128] :=
          (h1.add ((Nat.mod_modEq _ _).trans (h2.mul_right 1))).add (h3.mul_right _)
      _ = DomainTag.HASHER_BASE * (n + 2 ^ 31) + DomainTag.HASHER_BASE ^ 2 +
          DomainTag.HASHER_BASE ^ 3 * sep.toNat := by ring
  have hlt1 : DomainTag.ioPatternTag [DomainTag.SpongeOp.absorb n₁, DomainTag.SpongeOp.squeeze 1] sep₁ < 2 ^ 128 := by
    rw [htag n₁ sep₁ hn₁.1 hn₁.2]; exact Nat.mod_lt _ (by positivity)
  have hlt2 : DomainTag.ioPatternTag [DomainTag.SpongeOp.absorb n₂, DomainTag.SpongeOp.squeeze 1] sep₂ < 2 ^ 128 := by
    rw [htag n₂ sep₂ hn₂.1 hn₂.2]; exact Nat.mod_lt _ (by positivity)
  have hnat : DomainTag.ioPatternTag [DomainTag.SpongeOp.absorb n₁, DomainTag.SpongeOp.squeeze 1] sep₁ =
      DomainTag.ioPatternTag [DomainTag.SpongeOp.absorb n₂, DomainTag.SpongeOp.squeeze 1] sep₂ :=
    FieldModel.natCast_injective_of_lt (hlt1.trans hMod) (hlt2.trans hMod) heq
  rw [htag n₁ sep₁ hn₁.1 hn₁.2, htag n₂ sep₂ hn₂.1 hn₂.2] at hnat
  have hdvd : ((2 ^ 128 : ℕ) : ℤ) ∣
      (DomainTag.HASHER_BASE : ℤ) * (((n₁ : ℤ) - n₂) + (DomainTag.HASHER_BASE : ℤ) ^ 2 * ((sep₁.toNat : ℤ) - sep₂.toNat)) := by
    have hd := Nat.modEq_iff_dvd.mp hnat.symm
    have heq_alg :
        ((DomainTag.HASHER_BASE * (n₁ + 2 ^ 31) + DomainTag.HASHER_BASE ^ 2 + DomainTag.HASHER_BASE ^ 3 * sep₁.toNat : ℕ) : ℤ) -
        ((DomainTag.HASHER_BASE * (n₂ + 2 ^ 31) + DomainTag.HASHER_BASE ^ 2 + DomainTag.HASHER_BASE ^ 3 * sep₂.toNat : ℕ) : ℤ) =
        (DomainTag.HASHER_BASE : ℤ) * (((n₁ : ℤ) - n₂) + (DomainTag.HASHER_BASE : ℤ) ^ 2 * ((sep₁.toNat : ℤ) - sep₂.toNat)) := by
      push_cast; ring
    rw [heq_alg] at hd; exact hd
  have hodd : Odd DomainTag.HASHER_BASE := by
    rw [Nat.odd_iff, hBval]
    have hpow : (2 ^ 128 : ℕ) = 2 * 2 ^ 127 := by ring
    have hge : 159 ≤ 2 ^ 128 := by norm_num
    omega
  have hcop : IsCoprime (DomainTag.HASHER_BASE : ℤ) ((2 ^ 128 : ℕ) : ℤ) :=
    ((Nat.coprime_two_right.mpr hodd).pow_right 128).isCoprime
  have hdvd2 : ((2 ^ 128 : ℕ) : ℤ) ∣ ((n₁ : ℤ) - n₂) + (DomainTag.HASHER_BASE : ℤ) ^ 2 * ((sep₁.toNat : ℤ) - sep₂.toNat) :=
    hcop.symm.dvd_of_dvd_mul_left hdvd
  have hdvd3 : ((2 ^ 128 : ℕ) : ℤ) ∣ ((n₁ : ℤ) - n₂) + 25281 * ((sep₁.toNat : ℤ) - sep₂.toNat) := by
    have hb2 : ((2 ^ 128 : ℕ) : ℤ) ∣ ((DomainTag.HASHER_BASE : ℤ) ^ 2 - 25281) := by
      have hb_eq : (DomainTag.HASHER_BASE : ℤ) = 2 ^ 128 - 159 := by
        rw [hBval]
        have : 159 ≤ 2 ^ 128 := by norm_num
        omega
      rw [hb_eq]
      exact ⟨2 ^ 128 - 318, by ring⟩
    have hsub := Int.dvd_sub hdvd2 (dvd_mul_of_dvd_left hb2 ((sep₁.toNat : ℤ) - sep₂.toNat))
    have halg : (((n₁ : ℤ) - n₂) + (DomainTag.HASHER_BASE : ℤ) ^ 2 * ((sep₁.toNat : ℤ) - sep₂.toNat)) -
        ((DomainTag.HASHER_BASE : ℤ) ^ 2 - 25281) * ((sep₁.toNat : ℤ) - sep₂.toNat) =
        ((n₁ : ℤ) - n₂) + 25281 * ((sep₁.toNat : ℤ) - sep₂.toNat) := by ring
    rw [halg] at hsub; exact hsub
  have hzero : ((n₁ : ℤ) - n₂) + 25281 * ((sep₁.toNat : ℤ) - sep₂.toNat) = 0 := by
    have hb1 : n₁ < 2 ^ 31 := hn₁.2
    have hb2 : n₂ < 2 ^ 31 := hn₂.2
    have hs1 : sep₁.toNat < 2 ^ 32 := sep₁.toNat_lt
    have hs2 : sep₂.toNat < 2 ^ 32 := sep₂.toNat_lt
    have hpow : (2 ^ 50 : ℤ) ≤ ((2 ^ 128 : ℕ) : ℤ) :=
      Int.ofNat_le.mpr (Nat.pow_le_pow_right (by decide) (by decide))
    rcases hdvd3 with ⟨k, hk⟩
    generalize ((2 ^ 128 : ℕ) : ℤ) = M at hpow hk
    have hk0 : k = 0 := by
      by_contra hkne
      rcases Int.lt_or_gt_of_ne hkne with hneg | hpos
      · have hle : M * k ≤ M * (-1) := Int.mul_le_mul_of_nonneg_left (by omega) (by linarith)
        linarith
      · have hge : M * 1 ≤ M * k := Int.mul_le_mul_of_nonneg_left (by omega) (by linarith)
        linarith
    rw [hk0, mul_zero] at hk
    exact hk
  have hs_vals : ∀ s ∈ List.map Prod.snd DomainTag.protocolDomainSeps,
      s.toNat ∈ [1313424979, 1313036611, 1230390099, 1347437639, 1397771847] := by
    intro s hs
    simp only [DomainTag.protocolDomainSeps, DomainTag.novaNIFSDomainSep, DomainTag.novaCycleNIFSDomainSep,
      DomainTag.novaIVCStateDomainSep, DomainTag.novaPPDigestDomainSep, DomainTag.poseidonSpongeDomainSep,
      List.map, List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl | rfl | rfl | rfl | rfl <;> decide
  have hnat_gap : ∀ a ∈ [1313424979, 1313036611, 1230390099, 1347437639, 1397771847],
      ∀ b ∈ [1313424979, 1313036611, 1230390099, 1347437639, 1397771847],
      a = b ∨ 388368 ≤ a - b ∨ 388368 ≤ b - a := by decide
  have hsep_toNat : sep₁.toNat = sep₂.toNat := by
    have hb1 : n₁ < 2 ^ 31 := hn₁.2
    have hb2 : n₂ < 2 ^ 31 := hn₂.2
    rcases hnat_gap sep₁.toNat (hs_vals sep₁ hsep₁) sep₂.toNat (hs_vals sep₂ hsep₂) with h | h | h
    · exact h
    · exfalso
      have hsle : sep₂.toNat + 388368 ≤ sep₁.toNat := by omega
      omega
    · exfalso
      have hsle : sep₁.toNat + 388368 ≤ sep₂.toNat := by omega
      omega
  have hsep : sep₁ = sep₂ := by
    have hbv : sep₁.toBitVec = sep₂.toBitVec := BitVec.eq_of_toNat_eq hsep_toNat
    cases sep₁; cases sep₂
    exact congrArg UInt32.ofBitVec hbv
  rw [hsep_toNat] at hzero
  have hn_eq : (n₁ : ℤ) - n₂ = 0 := by linarith
  exact ⟨Int.ofNat.inj (sub_eq_zero.mp hn_eq), hsep⟩

/-- Sponge states fed to `perm` while absorbing `xs` from `st`, in order (one entry per
permutation call made by `BellaNova.Transcript.absorbFieldsWith`). -/
def absorbPermInputs {F : Type} [FieldModel F] {rate : Nat} (hr : 0 < rate)
    (perm : Vector F (rate + 1) → Vector F (rate + 1)) :
    TranscriptState rate F → List F → List (Vector F (rate + 1))
  | _, [] => []
  | st, x :: xs =>
      (if st.squeezing || decide (rate ≤ st.pos) then [st.state] else []) ++
        absorbPermInputs hr perm (BellaNova.Transcript.absorbFieldWith hr perm st x) xs

/-- **Duplex-sponge absorption injectivity modulo a trace-derived capacity-lane collision (`D10`,
`D20` item 1)**: in any width-`(rate + 1)` additive duplex sponge (`0 < rate`), if two equal-length
absorption streams `(pat₁, sep₁, xs)` and `(pat₂, sep₂, ys)` yield equal sponge state vectors after
`absorbFieldsWith`, then either the initial capacity-lane tags AND absorbed field-element lists are
identical, or the two absorptions themselves contain a capacity-lane collision: distinct states
`u ≠ v`, with `u` fed to `nativePerm` while absorbing `xs` and `v` while absorbing `ys`
(`absorbPermInputs`), such that `(nativePerm u)[0] = (nativePerm v)[0]`.

The colliding pair is drawn from the two computations, never from the whole state space: an
arbitrary capacity-lane collision exists for every `nativePerm` by counting (`|F|^(rate+1)` inputs,
`|F|` lane values) and would make the statement vacuous. No injectivity of `nativePerm` is assumed
(a full-state collision is in particular a capacity-lane collision). That reachable-state
collisions are infeasible is the sponge's ideal-permutation security claim (`≈ q² / |F|` for `q`
permutation calls); it is an assumption about Poseidon, not derived here. -/
theorem safe_sponge_absorb_injective_or_capacityCollision
    {F : Type} [FieldModel F] {rate : Nat} (hr : 0 < rate)
    (nativePerm : Vector F (rate + 1) → Vector F (rate + 1))
    (pat₁ pat₂ : DomainTag.IOPattern) (sep₁ sep₂ : UInt32)
    (xs ys : List F) (hlen : xs.length = ys.length)
    (heq : (BellaNova.Transcript.absorbFieldsWith hr nativePerm
              (BellaNova.Transcript.initPattern (F := F) (rate := rate) pat₁ sep₁) xs).state =
           (BellaNova.Transcript.absorbFieldsWith hr nativePerm
              (BellaNova.Transcript.initPattern (F := F) (rate := rate) pat₂ sep₂) ys).state) :
    (((DomainTag.ioPatternTag pat₁ sep₁ : Nat) : F) =
       ((DomainTag.ioPatternTag pat₂ sep₂ : Nat) : F) ∧ xs = ys) ∨
      ∃ u ∈ absorbPermInputs hr nativePerm
          (BellaNova.Transcript.initPattern (F := F) (rate := rate) pat₁ sep₁) xs,
        ∃ v ∈ absorbPermInputs hr nativePerm
            (BellaNova.Transcript.initPattern (F := F) (rate := rate) pat₂ sep₂) ys,
          u ≠ v ∧ (nativePerm u)[0]'(by omega) = (nativePerm v)[0]'(by omega) := by
  have haddLane_eq : ∀ (v : Vector F (rate + 1)) (idx : Nat) (x : F) (i : Fin (rate + 1)),
      (BellaNova.Transcript.addLane v idx x)[i] = if i.val = idx then v[i] + x else v[i] := by
    intro v idx x i
    simp [BellaNova.Transcript.addLane]
  have hgen : ∀ (xs ys : List F) (st₁ st₂ : TranscriptState rate F),
      xs.length = ys.length →
      st₁.pos = st₂.pos → st₁.pos ≤ rate →
      st₁.squeezing = false → st₂.squeezing = false →
      (BellaNova.Transcript.absorbFieldsWith hr nativePerm st₁ xs).state =
        (BellaNova.Transcript.absorbFieldsWith hr nativePerm st₂ ys).state →
      ((∀ i : Fin (rate + 1), i.val ≤ st₁.pos → st₁.state[i] = st₂.state[i]) ∧
        ((∀ i : Fin (rate + 1), st₁.pos < i.val → st₁.state[i] = st₂.state[i]) → xs = ys)) ∨
        ∃ u ∈ absorbPermInputs hr nativePerm st₁ xs,
          ∃ v ∈ absorbPermInputs hr nativePerm st₂ ys,
            u ≠ v ∧ (nativePerm u)[0]'(by omega) = (nativePerm v)[0]'(by omega) := by
    intro xs
    induction xs with
    | nil =>
        intro ys st₁ st₂ hlen _ _ _ _ heq'
        cases ys with
        | nil =>
            left
            dsimp only [BellaNova.Transcript.absorbFieldsWith] at heq'
            refine ⟨fun i _ => by rw [heq'], fun _ => rfl⟩
        | cons _ _ => simp at hlen
    | cons x xs' ih =>
        intro ys st₁ st₂ hlen hpos hle hsq₁ hsq₂ heq'
        cases ys with
        | nil => simp at hlen
        | cons y ys' =>
            have hlen' : xs'.length = ys'.length := by simpa using hlen
            dsimp only [BellaNova.Transcript.absorbFieldsWith] at heq'
            dsimp only [absorbPermInputs]
            by_cases hfull : st₁.pos = rate
            · have hfull2 : st₂.pos = rate := hpos.symm.trans hfull
              let st₁' : TranscriptState rate F :=
                { state := BellaNova.Transcript.addLane (nativePerm st₁.state) 1 x,
                  pos := 1, squeezing := false, remaining := st₁.remaining.stepAbsorb.getD [] }
              let st₂' : TranscriptState rate F :=
                { state := BellaNova.Transcript.addLane (nativePerm st₂.state) 1 y,
                  pos := 1, squeezing := false, remaining := st₂.remaining.stepAbsorb.getD [] }
              have hstep1 : BellaNova.Transcript.absorbFieldWith hr nativePerm st₁ x = st₁' := by
                simp [BellaNova.Transcript.absorbFieldWith, hsq₁, hfull, st₁']
              have hstep2 : BellaNova.Transcript.absorbFieldWith hr nativePerm st₂ y = st₂' := by
                simp [BellaNova.Transcript.absorbFieldWith, hsq₂, hfull2, st₂']
              rw [hstep1, hstep2] at heq'
              rcases ih ys' st₁' st₂' hlen' rfl hr rfl rfl heq' with ⟨hlo, hhi⟩ | ⟨u, hu, v, hv, huv⟩
              · have hcap : (nativePerm st₁.state)[0]'(by omega) = (nativePerm st₂.state)[0]'(by omega) := by
                  have h0 := hlo ⟨0, by omega⟩ (by simp [st₁'])
                  simp only [st₁', st₂', haddLane_eq, Nat.zero_ne_add_one, ↓reduceIte] at h0
                  exact h0
                by_cases hst : st₁.state = st₂.state
                · left
                  refine ⟨fun i _ => by rw [hst], fun _ => ?_⟩
                  have h1 := hlo ⟨1, by omega⟩ (by simp [st₁'])
                  simp only [st₁', st₂', haddLane_eq, ↓reduceIte] at h1
                  rw [hst] at h1
                  have hxy : x = y := add_left_cancel h1
                  have htail : xs' = ys' := hhi fun i hi => by
                    have hne : i.val ≠ 1 := by simp only [st₁'] at hi; omega
                    simp only [st₁', st₂', haddLane_eq, hne, ↓reduceIte, hst]
                  exact congrArg₂ (· :: ·) hxy htail
                · right
                  refine ⟨st₁.state, ?_, st₂.state, ?_, hst, hcap⟩
                  · simp [hsq₁, hfull]
                  · simp [hsq₂, hfull2]
              · right
                refine ⟨u, ?_, v, ?_, huv⟩
                · rw [hstep1]; exact List.mem_append_right _ hu
                · rw [hstep2]; exact List.mem_append_right _ hv
            · have hlt1 : st₁.pos < rate := lt_of_le_of_ne hle hfull
              have hlt2 : st₂.pos < rate := lt_of_le_of_ne (hpos ▸ hle) (by omega)
              have hnle1 : ¬ (rate ≤ st₁.pos) := by omega
              have hnle2 : ¬ (rate ≤ st₂.pos) := by omega
              let st₁' : TranscriptState rate F :=
                { state := BellaNova.Transcript.addLane st₁.state (st₁.pos + 1) x,
                  pos := st₁.pos + 1, squeezing := false, remaining := st₁.remaining.stepAbsorb.getD [] }
              let st₂' : TranscriptState rate F :=
                { state := BellaNova.Transcript.addLane st₂.state (st₂.pos + 1) y,
                  pos := st₂.pos + 1, squeezing := false, remaining := st₂.remaining.stepAbsorb.getD [] }
              have hstep1 : BellaNova.Transcript.absorbFieldWith hr nativePerm st₁ x = st₁' := by
                simp [BellaNova.Transcript.absorbFieldWith, hsq₁, hnle1, st₁']
              have hstep2 : BellaNova.Transcript.absorbFieldWith hr nativePerm st₂ y = st₂' := by
                simp [BellaNova.Transcript.absorbFieldWith, hsq₂, hnle2, st₂']
              rw [hstep1, hstep2] at heq'
              rcases ih ys' st₁' st₂' hlen' (by simp [st₁', st₂', hpos]) (by dsimp [st₁']; omega) rfl rfl heq' with
                ⟨hlo, hhi⟩ | ⟨u, hu, v, hv, huv⟩
              · left
                refine ⟨fun i hi => ?_, fun hrest => ?_⟩
                · have h0 := hlo i (by dsimp [st₁']; omega)
                  have hne : i.val ≠ st₁.pos + 1 := by omega
                  have hne2 : i.val ≠ st₂.pos + 1 := by omega
                  simp only [st₁', st₂', haddLane_eq, hne, hne2, ↓reduceIte] at h0
                  exact h0
                · have h1 := hlo ⟨st₁.pos + 1, by omega⟩ (by simp [st₁'])
                  simp only [st₁', st₂', haddLane_eq, hpos, ↓reduceIte] at h1
                  have heq_pos := hrest ⟨st₂.pos + 1, by omega⟩ (by simp [← hpos])
                  rw [heq_pos] at h1
                  have hxy : x = y := add_left_cancel h1
                  have htail : xs' = ys' := hhi fun i hi => by
                    dsimp only [st₁'] at hi
                    have hne1 : i.val ≠ st₁.pos + 1 := by omega
                    have hne2 : i.val ≠ st₂.pos + 1 := by omega
                    simp only [st₁', st₂', haddLane_eq, hne1, hne2, ↓reduceIte]
                    exact hrest i (by omega)
                  exact congrArg₂ (· :: ·) hxy htail
              · right
                refine ⟨u, ?_, v, ?_, huv⟩
                · rw [hstep1]; exact List.mem_append_right _ hu
                · rw [hstep2]; exact List.mem_append_right _ hv
  rcases hgen xs ys (BellaNova.Transcript.initPattern (F := F) (rate := rate) pat₁ sep₁)
      (BellaNova.Transcript.initPattern (F := F) (rate := rate) pat₂ sep₂)
      hlen rfl (Nat.zero_le _) rfl rfl heq with ⟨hlo, hhi⟩ | hcol
  · left
    have h0 := hlo ⟨0, by omega⟩ (by simp [BellaNova.Transcript.initPattern])
    change (BellaNova.Transcript.initPattern (F := F) (rate := rate) pat₁ sep₁).state[0] =
      (BellaNova.Transcript.initPattern (F := F) (rate := rate) pat₂ sep₂).state[0] at h0
    simp only [BellaNova.Transcript.initPattern, Vector.getElem_ofFn, ↓reduceIte] at h0
    have hxs := hhi fun i hi => by
      dsimp only [BellaNova.Transcript.initPattern] at hi ⊢
      have hne : i.val ≠ 0 := by omega
      have : ∀ (tag : F), (Vector.ofFn fun j : Fin (rate + 1) =>
          if j.val = 0 then tag else 0)[i] = 0 := fun tag => by
        rw [Fin.getElem_fin, Vector.getElem_ofFn]
        simp [hne]
      rw [this _, this _]
    exact ⟨h0, hxs⟩
  · right; exact hcol

/-! ### Group 2 Helpers: Rejection-Sampling Measure & TV Bounds -/

private def u64FromBytes (b0 b1 b2 b3 b4 b5 b6 b7 : UInt8) : UInt64 :=
  b0.toUInt64 ||| (b1.toUInt64 <<< 8) ||| (b2.toUInt64 <<< 16) ||| (b3.toUInt64 <<< 24) |||
  (b4.toUInt64 <<< 32) ||| (b5.toUInt64 <<< 40) ||| (b6.toUInt64 <<< 48) ||| (b7.toUInt64 <<< 56)

private def u64Byte (x : UInt64) (k : Nat) : UInt8 :=
  (x >>> UInt64.ofNat (8 * k)).toUInt8

private theorem toUInt64_shl_testBit (b : UInt8) (s : UInt64) (hs : s.toNat ≤ 56) (j : Nat) :
    (b.toUInt64 <<< s).toNat.testBit j =
      if s.toNat ≤ j ∧ j < s.toNat + 8 then b.toNat.testBit (j - s.toNat) else false := by
  have hs64 : s.toNat % 64 = s.toNat := Nat.mod_eq_of_lt (by omega)
  rw [UInt64.toNat_shiftLeft, hs64, Nat.shiftLeft_eq, Nat.testBit_mod_two_pow,
    Nat.mul_comm, Nat.testBit_two_pow_mul, UInt8.toNat_toUInt64]
  by_cases hj : j < 64
  · simp only [hj, decide_true, Bool.true_and]
    by_cases hlo : s.toNat ≤ j
    · simp only [hlo, decide_true, Bool.true_and]
      by_cases hhi : j < s.toNat + 8
      · simp [hhi]
      · simp only [hhi, and_false, ↓reduceIte]
        exact Nat.testBit_lt_two_pow
          (lt_of_lt_of_le b.toNat_lt (Nat.pow_le_pow_right (by omega) (by omega)))
    · simp [hlo]
  · simp only [hj, decide_false, Bool.false_and]
    rw [ite_eq_right]
    intro h; exfalso; omega

private theorem toUInt64_zero_shl_testBit (b : UInt8) (j : Nat) :
    b.toUInt64.toNat.testBit j =
      if 0 ≤ j ∧ j < 8 then b.toNat.testBit (j - 0) else false := by
  have h0 := toUInt64_shl_testBit b 0 (by decide) j
  have hsz : b.toUInt64 <<< (0 : UInt64) = b.toUInt64 := by
    apply UInt64.toNat_inj.mp
    rw [UInt64.toNat_shiftLeft]
    simp
  rwa [hsz, show (0 : UInt64).toNat = 0 from rfl] at h0

private theorem toUInt64_shl_testBit_of_div (b : UInt8) (k : Nat) (s : UInt64)
    (hs : s.toNat = 8 * k) (hsle : s.toNat ≤ 56) {j : Nat} (_hj : j < 64) :
    (b.toUInt64 <<< s).toNat.testBit j =
      if j / 8 = k then b.toNat.testBit (j % 8) else false := by
  rw [toUInt64_shl_testBit b s hsle j, hs]
  by_cases hdiv : j / 8 = k
  · simp [hdiv, show 8 * k ≤ j ∧ j < 8 * k + 8 by omega, show j - 8 * k = j % 8 by omega]
  · simp [hdiv, show ¬(8 * k ≤ j ∧ j < 8 * k + 8) by omega]

private theorem toUInt64_zero_shl_testBit_of_div (b : UInt8) {j : Nat} (hj : j < 64) :
    b.toUInt64.toNat.testBit j =
      if j / 8 = 0 then b.toNat.testBit (j % 8) else false := by
  have h0 := toUInt64_shl_testBit_of_div b 0 0 rfl (by decide) hj
  have hsz : b.toUInt64 <<< (0 : UInt64) = b.toUInt64 := by
    apply UInt64.toNat_inj.mp; rw [UInt64.toNat_shiftLeft]; simp
  rwa [hsz] at h0

private theorem toUInt64_shl_testBit_ge64 (b : UInt8) (s : UInt64) (hsle : s.toNat ≤ 56)
    {j : Nat} (_hj : ¬ j < 64) : (b.toUInt64 <<< s).toNat.testBit j = false := by
  rw [toUInt64_shl_testBit b s hsle j, ite_eq_right]
  intro; exfalso; omega

private theorem u64Byte_testBit (x : UInt64) (k : Nat) (hk : k < 8) (i : Nat) :
    (u64Byte x k).toNat.testBit i =
      if i < 8 then x.toNat.testBit (8 * k + i) else false := by
  have hs64 : (UInt64.ofNat (8 * k)).toNat % 64 = 8 * k := by
    rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega : 8 * k < 2 ^ 64),
      Nat.mod_eq_of_lt (by omega)]
  dsimp only [u64Byte]
  rw [UInt64.toNat_toUInt8, UInt64.toNat_shiftRight, hs64, Nat.shiftRight_eq_div_pow,
    show (2 ^ 8 : Nat) = 2 ^ 8 from rfl, Nat.testBit_mod_two_pow, Nat.testBit_div_two_pow]
  by_cases hi : i < 8
  · simp only [hi, decide_true, Bool.true_and, ↓reduceIte]
    congr 1; omega
  · simp [hi]

private theorem u64FromBytes_testBit (b0 b1 b2 b3 b4 b5 b6 b7 : UInt8) (j : Nat) :
    (u64FromBytes b0 b1 b2 b3 b4 b5 b6 b7).toNat.testBit j =
      if j < 64 then
        if j / 8 = 0 then b0.toNat.testBit (j % 8)
        else if j / 8 = 1 then b1.toNat.testBit (j % 8)
        else if j / 8 = 2 then b2.toNat.testBit (j % 8)
        else if j / 8 = 3 then b3.toNat.testBit (j % 8)
        else if j / 8 = 4 then b4.toNat.testBit (j % 8)
        else if j / 8 = 5 then b5.toNat.testBit (j % 8)
        else if j / 8 = 6 then b6.toNat.testBit (j % 8)
        else b7.toNat.testBit (j % 8)
      else false := by
  dsimp only [u64FromBytes]
  by_cases hj : j < 64
  · simp only [hj, ↓reduceIte, UInt64.toNat_or, Nat.testBit_or,
      toUInt64_zero_shl_testBit_of_div _ hj,
      toUInt64_shl_testBit_of_div _ 1 8 rfl (by decide) hj,
      toUInt64_shl_testBit_of_div _ 2 16 rfl (by decide) hj,
      toUInt64_shl_testBit_of_div _ 3 24 rfl (by decide) hj,
      toUInt64_shl_testBit_of_div _ 4 32 rfl (by decide) hj,
      toUInt64_shl_testBit_of_div _ 5 40 rfl (by decide) hj,
      toUInt64_shl_testBit_of_div _ 6 48 rfl (by decide) hj,
      toUInt64_shl_testBit_of_div _ 7 56 rfl (by decide) hj]
    have hq : j / 8 < 8 := by omega
    interval_cases hd : j / 8 <;> simp only [Nat.reduceEqDiff, ↓reduceIte, Bool.false_or, Bool.or_false]
  · simp only [hj, ↓reduceIte, UInt64.toNat_or, Nat.testBit_or,
      toUInt64_shl_testBit_ge64 _ 8 (by decide) hj,
      toUInt64_shl_testBit_ge64 _ 16 (by decide) hj,
      toUInt64_shl_testBit_ge64 _ 24 (by decide) hj,
      toUInt64_shl_testBit_ge64 _ 32 (by decide) hj,
      toUInt64_shl_testBit_ge64 _ 40 (by decide) hj,
      toUInt64_shl_testBit_ge64 _ 48 (by decide) hj,
      toUInt64_shl_testBit_ge64 _ 56 (by decide) hj,
      Bool.or_false]
    exact Nat.testBit_lt_two_pow
      (lt_of_lt_of_le b0.toNat_lt (Nat.pow_le_pow_right (by omega) (by omega)))

private theorem u64FromBytes_u64Byte (x : UInt64) :
    u64FromBytes (u64Byte x 0) (u64Byte x 1) (u64Byte x 2) (u64Byte x 3)
      (u64Byte x 4) (u64Byte x 5) (u64Byte x 6) (u64Byte x 7) = x := by
  apply UInt64.toNat_inj.mp
  apply Nat.eq_of_testBit_eq
  intro j
  rw [u64FromBytes_testBit]
  by_cases hj : j < 64
  · simp only [hj, ↓reduceIte]
    have hmod : j % 8 < 8 := Nat.mod_lt j (by omega)
    have hq : j / 8 < 8 := by omega
    interval_cases hd : j / 8 <;>
      simp only [Nat.reduceEqDiff, ↓reduceIte, u64Byte_testBit x _ (by omega) (j % 8), hmod] <;>
      exact congrArg x.toNat.testBit (by omega)
  · simp only [hj, ↓reduceIte]
    exact (Nat.testBit_lt_two_pow
      (lt_of_lt_of_le x.toNat_lt (Nat.pow_le_pow_right (by omega) (by omega)))).symm

private theorem u64Byte_u64FromBytes_mod (b0 b1 b2 b3 b4 b5 b6 b7 : UInt8)
    (r : Nat) (hr : r < 8) :
    u64Byte (u64FromBytes b0 b1 b2 b3 b4 b5 b6 b7) r =
      match r with
      | 0 => b0 | 1 => b1 | 2 => b2 | 3 => b3
      | 4 => b4 | 5 => b5 | 6 => b6 | _ => b7 := by
  apply UInt8.toNat_inj.mp
  apply Nat.eq_of_testBit_eq
  intro i
  rw [u64Byte_testBit _ r hr i]
  by_cases hi : i < 8
  · simp only [hi, ↓reduceIte, u64FromBytes_testBit, (by omega : 8 * r + i < 64)]
    have hd : (8 * r + i) / 8 = r := by omega
    have hm : (8 * r + i) % 8 = i := by omega
    rw [hd, hm]
    interval_cases r <;> simp
  · simp only [hi, ↓reduceIte]
    interval_cases r <;>
      exact (Nat.testBit_lt_two_pow
        (lt_of_lt_of_le (UInt8.toNat_lt _) (Nat.pow_le_pow_right (by omega) (by omega)))).symm

private theorem u64FromBytes_and_mask (b0 b1 b2 b3 b4 b5 b6 b7 : UInt8) :
    u64FromBytes b0 b1 b2 b3 b4 b5 b6 b7 &&& 0x7fffffffffffffff =
      u64FromBytes b0 b1 b2 b3 b4 b5 b6 (b7 &&& 0x7f) := by
  apply UInt64.toNat_inj.mp
  apply Nat.eq_of_testBit_eq
  intro j
  rw [UInt64.toNat_and, Nat.testBit_and, u64FromBytes_testBit, u64FromBytes_testBit]
  have hmask : (0x7fffffffffffffff : UInt64).toNat.testBit j = decide (j < 63) := by
    have : (0x7fffffffffffffff : UInt64).toNat = 2 ^ 63 - 1 := by decide
    rw [this, Nat.testBit_two_pow_sub_one]
  have h127 : (0x7f : UInt8).toNat.testBit (j % 8) = decide (j % 8 < 7) := by
    have : (0x7f : UInt8).toNat = 2 ^ 7 - 1 := by decide
    rw [this, Nat.testBit_two_pow_sub_one]
  rw [hmask]
  by_cases hj : j < 64
  · simp only [hj, ↓reduceIte]
    have hq : j / 8 < 8 := by omega
    interval_cases hd : j / 8
    · simp [(by omega : j < 63)]
    · simp [(by omega : j < 63)]
    · simp [(by omega : j < 63)]
    · simp [(by omega : j < 63)]
    · simp [(by omega : j < 63)]
    · simp [(by omega : j < 63)]
    · simp [(by omega : j < 63)]
    · rw [UInt8.toNat_and, Nat.testBit_and, h127]
      by_cases h63 : j = 63
      · subst h63; simp
      · simp [(by omega : j < 63), (by omega : j % 8 < 7)]
  · simp [hj]

private theorem u64_and_mask_lt (x : UInt64) :
    x &&& 0x7fffffffffffffff < 0x8000000000000000 := by
  rw [UInt64.lt_iff_toNat_lt, UInt64.toNat_and]
  have h1 : (0x7fffffffffffffff : UInt64).toNat = 2 ^ 63 - 1 := by decide
  have h2 : (0x8000000000000000 : UInt64).toNat = 2 ^ 63 := by decide
  rw [h1, h2]
  exact Nat.and_lt_two_pow x.toNat (by decide : 2 ^ 63 - 1 < 2 ^ 63)

private theorem u64_with_topBit_mask (x : UInt64) (topBit : Bool) (hx : x < 0x8000000000000000) :
    (if topBit then x ||| 0x8000000000000000 else x) &&& 0x7fffffffffffffff = x := by
  rw [UInt64.lt_iff_toNat_lt] at hx
  have h2 : (0x8000000000000000 : UInt64).toNat = 2 ^ 63 := by decide
  rw [h2] at hx
  have h1 : (0x7fffffffffffffff : UInt64).toNat = 2 ^ 63 - 1 := by decide
  apply UInt64.toNat_inj.mp
  apply Nat.eq_of_testBit_eq
  intro j
  cases topBit <;> simp only [Bool.false_eq_true, ↓reduceIte, UInt64.toNat_and, UInt64.toNat_or,
    Nat.testBit_and, Nat.testBit_or, h1, h2, Nat.testBit_two_pow_sub_one, Nat.testBit_two_pow]
  · by_cases hj : j < 63
    · simp [hj]
    · simp only [hj, decide_false, Bool.and_false]
      exact (Nat.testBit_lt_two_pow (lt_of_lt_of_le hx (Nat.pow_le_pow_right (by omega) (by omega)))).symm
  · by_cases hj : j < 63
    · have hne : 63 ≠ j := by omega
      simp [hj, hne]
    · simp only [hj, decide_false, Bool.and_false]
      exact (Nat.testBit_lt_two_pow (lt_of_lt_of_le hx (Nat.pow_le_pow_right (by omega) (by omega)))).symm

private theorem u64_with_topBit_byte7 (x : UInt64) (topBit : Bool) (hx : x < 0x8000000000000000) :
    (u64Byte (if topBit then x ||| 0x8000000000000000 else x) 7 &&& 0x80 != 0) = topBit := by
  rw [UInt64.lt_iff_toNat_lt] at hx
  have h2 : (0x8000000000000000 : UInt64).toNat = 2 ^ 63 := by decide
  rw [h2] at hx
  have h80 : (0x80 : UInt8).toNat = 2 ^ 7 := by decide
  cases topBit
  · simp only [Bool.false_eq_true, ↓reduceIte, bne_eq_false_iff_eq]
    apply UInt8.toNat_inj.mp
    apply Nat.eq_of_testBit_eq
    intro i
    rw [UInt8.toNat_and, Nat.testBit_and, h80, Nat.testBit_two_pow,
      u64Byte_testBit _ 7 (by omega) i, show (0 : UInt8).toNat = 0 from rfl, Nat.zero_testBit]
    by_cases hi7 : 7 = i
    · subst hi7; simp [Nat.testBit_lt_two_pow hx]
    · simp [hi7]
  · simp only [↓reduceIte]
    have heq : u64Byte (x ||| 0x8000000000000000) 7 &&& 0x80 = 0x80 := by
      apply UInt8.toNat_inj.mp
      apply Nat.eq_of_testBit_eq
      intro i
      rw [UInt8.toNat_and, Nat.testBit_and, h80, Nat.testBit_two_pow,
        u64Byte_testBit _ 7 (by omega) i]
      by_cases hi7 : 7 = i
      · subst hi7
        simp only [show (7 : Nat) < 8 by omega, ↓reduceIte, UInt64.toNat_or, Nat.testBit_or, h2,
          Nat.testBit_two_pow, Nat.reduceMul, Nat.reduceAdd, decide_true, Bool.or_true,
          Bool.and_true]
      · simp [hi7]
    rw [heq]; decide

private theorem u64_recombine_topBit (b0 b1 b2 b3 b4 b5 b6 b7 : UInt8) :
    (if (b7 &&& 0x80 != 0) then
        u64FromBytes b0 b1 b2 b3 b4 b5 b6 (b7 &&& 0x7f) ||| 0x8000000000000000
      else
        u64FromBytes b0 b1 b2 b3 b4 b5 b6 (b7 &&& 0x7f)) =
      u64FromBytes b0 b1 b2 b3 b4 b5 b6 b7 := by
  have h80 : (0x80 : UInt8).toNat = 2 ^ 7 := by decide
  have h7f : (0x7f : UInt8).toNat = 2 ^ 7 - 1 := by decide
  have h63 : (0x8000000000000000 : UInt64).toNat = 2 ^ 63 := by decide
  have htest7 : (b7 &&& 0x80 != 0) = b7.toNat.testBit 7 := by
    apply Bool.eq_iff_iff.mpr
    simp only [bne_iff_ne, ne_eq, ← UInt8.toNat_inj]
    rw [UInt8.toNat_and, h80, show (0 : UInt8).toNat = 0 from rfl]
    constructor
    · intro hne
      by_contra hfalse
      apply hne
      apply Nat.eq_of_testBit_eq; intro k
      rw [Nat.testBit_and, Nat.testBit_two_pow, Nat.zero_testBit]
      by_cases hk : 7 = k
      · subst hk; simpa using hfalse
      · simp [hk]
    · intro htrue hz
      have h7 := congrArg (fun n : Nat => n.testBit 7) hz
      rw [Nat.testBit_and, Nat.testBit_two_pow, Nat.zero_testBit] at h7
      simp [htrue] at h7
  rw [htest7]
  apply UInt64.toNat_inj.mp
  apply Nat.eq_of_testBit_eq
  intro j
  cases hb7 : b7.toNat.testBit 7
  · simp only [Bool.false_eq_true, ↓reduceIte]
    rw [u64FromBytes_testBit, u64FromBytes_testBit]
    by_cases hj : j < 64
    · simp only [hj, ↓reduceIte]
      have hq : j / 8 < 8 := by omega
      interval_cases hd : j / 8 <;> simp only [Nat.reduceEqDiff, ↓reduceIte]
      rw [UInt8.toNat_and, Nat.testBit_and, h7f, Nat.testBit_two_pow_sub_one]
      by_cases hj7 : j % 8 < 7
      · simp [hj7]
      · have : j % 8 = 7 := by omega
        simp [this, hb7]
    · simp [hj]
  · simp only [↓reduceIte, UInt64.toNat_or, Nat.testBit_or, h63, Nat.testBit_two_pow]
    rw [u64FromBytes_testBit, u64FromBytes_testBit]
    by_cases hj : j < 64
    · simp only [hj, ↓reduceIte]
      have hq : j / 8 < 8 := by omega
      interval_cases hd : j / 8 <;> simp only [Nat.reduceEqDiff, ↓reduceIte] <;>
        try simp [decide_eq_false (by omega : 63 ≠ j)]
      rw [UInt8.toNat_and, Nat.testBit_and, h7f, Nat.testBit_two_pow_sub_one]
      by_cases h63j : 63 = j
      · subst h63j; simp [hb7]
      · have hj7 : j % 8 < 7 := by omega
        simp [hj7, h63j]
    · have hne : 63 ≠ j := by omega
      simp [hj, hne]

private theorem limbs4_toNat_lt_pow255_iff (l : Limbs4) :
    l.toNat < 2 ^ 255 ↔ l.l3 < 0x8000000000000000 := by
  rw [UInt64.lt_iff_toNat_lt]
  have hdef : l.toNat =
      l.l0.toNat + 2 ^ 64 * l.l1.toNat + 2 ^ 128 * l.l2.toNat + 2 ^ 192 * l.l3.toNat := by
    simp [Limbs4.toNat, Nat.add_assoc]
    ring
  have h0 := l.l0.toNat_lt
  have h1 := l.l1.toNat_lt
  have h2 := l.l2.toNat_lt
  have h3 := l.l3.toNat_lt
  change _ ↔ l.l3.toNat < 2 ^ 63
  omega

private theorem digest32_toByteArray_get! (d : Digest32) {i : Nat} (hi : i < 32) :
    d.toByteArray.get! i = d[i] := by
  change (ByteArray.mk d.toArray).get! i = d[i]
  rw [ByteArray.get!]
  have hisz : i < d.toArray.size := by simpa [Vector.size_toArray] using hi
  rw [getElem!_pos d.toArray i hisz]
  rfl

private def digest32ToLimbs255 (d : Digest32) : { l : Limbs4 // l.toNat < 2 ^ 255 } :=
  ⟨bytesTo255BitLimbs4 d.toByteArray, by
    rw [limbs4_toNat_lt_pow255_iff]
    exact u64_and_mask_lt _⟩

private def digest32TopBit (d : Digest32) : Bool :=
  (d[31] &&& 0x80) != 0

private def digest32OfTopBitLimbs255 (topBit : Bool) (l : { l : Limbs4 // l.toNat < 2 ^ 255 }) :
    Digest32 :=
  let w3 := if topBit then l.1.l3 ||| 0x8000000000000000 else l.1.l3
  Vector.ofFn fun i : Fin 32 =>
    let w :=
      if i.val / 8 = 0 then l.1.l0
      else if i.val / 8 = 1 then l.1.l1
      else if i.val / 8 = 2 then l.1.l2
      else w3
    u64Byte w (i.val % 8)

private theorem loadUInt64LE_digest32_off (d : Digest32) (k : Nat) (hk : k + 7 < 32) :
    loadUInt64LE d.toByteArray k =
      u64FromBytes (d[k]) (d[k + 1]) (d[k + 2]) (d[k + 3])
        (d[k + 4]) (d[k + 5]) (d[k + 6]) (d[k + 7]) := by
  simp only [loadUInt64LE, u64FromBytes,
    digest32_toByteArray_get! d (by omega : k < 32),
    digest32_toByteArray_get! d (by omega : k + 1 < 32),
    digest32_toByteArray_get! d (by omega : k + 2 < 32),
    digest32_toByteArray_get! d (by omega : k + 3 < 32),
    digest32_toByteArray_get! d (by omega : k + 4 < 32),
    digest32_toByteArray_get! d (by omega : k + 5 < 32),
    digest32_toByteArray_get! d (by omega : k + 6 < 32),
    digest32_toByteArray_get! d (by omega : k + 7 < 32)]

private theorem getElem_digest32_eq {d : Digest32} {a b : Nat} (ha : a < 32) (hb : b < 32)
    (h : a = b) : d[a] = d[b] := by
  subst h; rfl

private def digest32EquivTopBitLimbs255 :
    Digest32 ≃ Bool × { l : Limbs4 // l.toNat < 2 ^ 255 } where
  toFun d := (digest32TopBit d, digest32ToLimbs255 d)
  invFun p := digest32OfTopBitLimbs255 p.1 p.2
  left_inv d := by
    ext i hi
    simp only [digest32OfTopBitLimbs255, digest32ToLimbs255, digest32TopBit,
      bytesTo255BitLimbs4, loadUInt64LE_digest32_off d 0 (by omega),
      loadUInt64LE_digest32_off d 8 (by omega),
      loadUInt64LE_digest32_off d 16 (by omega),
      loadUInt64LE_digest32_off d 24 (by omega), Vector.getElem_ofFn]
    have hw3 :
        (if (d[31] &&& 0x80) != 0 then
            (u64FromBytes (d[24]) (d[25]) (d[26]) (d[27]) (d[28]) (d[29]) (d[30]) (d[31])) &&&
              0x7fffffffffffffff ||| 0x8000000000000000
          else
            (u64FromBytes (d[24]) (d[25]) (d[26]) (d[27]) (d[28]) (d[29]) (d[30]) (d[31])) &&&
              0x7fffffffffffffff) =
        u64FromBytes (d[24]) (d[25]) (d[26]) (d[27]) (d[28]) (d[29]) (d[30]) (d[31]) := by
      rw [u64FromBytes_and_mask]
      exact u64_recombine_topBit _ _ _ _ _ _ _ _
    have hrem : i % 8 < 8 := Nat.mod_lt i (by omega)
    rcases (by omega : i / 8 = 0 ∨ i / 8 = 1 ∨ i / 8 = 2 ∨ i / 8 = 3) with hq | hq | hq | hq
    · simp only [hq, ↓reduceIte]
      rw [u64Byte_u64FromBytes_mod _ _ _ _ _ _ _ _ _ hrem]
      interval_cases hr : i % 8 <;> exact getElem_digest32_eq (by omega) hi (by omega)
    · simp only [hq, Nat.reduceEqDiff, ↓reduceIte]
      rw [u64Byte_u64FromBytes_mod _ _ _ _ _ _ _ _ _ hrem]
      interval_cases hr : i % 8 <;> exact getElem_digest32_eq (by omega) hi (by omega)
    · simp only [hq, Nat.reduceEqDiff, ↓reduceIte]
      rw [u64Byte_u64FromBytes_mod _ _ _ _ _ _ _ _ _ hrem]
      interval_cases hr : i % 8 <;> exact getElem_digest32_eq (by omega) hi (by omega)
    · simp only [hq, Nat.reduceEqDiff, ↓reduceIte, hw3]
      rw [u64Byte_u64FromBytes_mod _ _ _ _ _ _ _ _ _ hrem]
      interval_cases hr : i % 8 <;> exact getElem_digest32_eq (by omega) hi (by omega)
  right_inv := by
    rintro ⟨topBit, ⟨l, hl⟩⟩
    have hl3 : l.l3 < 0x8000000000000000 := (limbs4_toNat_lt_pow255_iff l).mp hl
    apply Prod.ext
    · simp only [digest32TopBit, digest32OfTopBitLimbs255, Vector.getElem_ofFn,
        Nat.reduceDiv, Nat.reduceMod, OfNat.ofNat_ne_zero, OfNat.ofNat_ne_one, Nat.reduceEqDiff,
        ↓reduceIte]
      exact u64_with_topBit_byte7 l.l3 topBit hl3
    · apply Subtype.ext
      let d := digest32OfTopBitLimbs255 topBit ⟨l, hl⟩
      have hd : ∀ (k : Nat) (hk : k < 32), d[k] =
          u64Byte (if k / 8 = 0 then l.l0
            else if k / 8 = 1 then l.l1
            else if k / 8 = 2 then l.l2
            else if topBit then l.l3 ||| 0x8000000000000000 else l.l3) (k % 8) := by
        intro k hk
        simp only [d, digest32OfTopBitLimbs255, Vector.getElem_ofFn]
      simp only [digest32ToLimbs255, bytesTo255BitLimbs4]
      change Limbs4.mk (loadUInt64LE d.toByteArray 0) (loadUInt64LE d.toByteArray 8)
          (loadUInt64LE d.toByteArray 16) (loadUInt64LE d.toByteArray 24 &&& 0x7fffffffffffffff) = l
      rw [loadUInt64LE_digest32_off d 0 (by omega),
        loadUInt64LE_digest32_off d 8 (by omega),
        loadUInt64LE_digest32_off d 16 (by omega),
        loadUInt64LE_digest32_off d 24 (by omega)]
      have hl0_eq : u64FromBytes d[0] d[1] d[2] d[3] d[4] d[5] d[6] d[7] = l.l0 := by
        simp only [hd 0 (by omega), hd 1 (by omega), hd 2 (by omega), hd 3 (by omega),
          hd 4 (by omega), hd 5 (by omega), hd 6 (by omega), hd 7 (by omega),
          Nat.reduceDiv, Nat.reduceMod, ↓reduceIte]
        exact u64FromBytes_u64Byte l.l0
      have hl1_eq : u64FromBytes d[8] d[9] d[10] d[11] d[12] d[13] d[14] d[15] = l.l1 := by
        simp only [hd 8 (by omega), hd 9 (by omega), hd 10 (by omega), hd 11 (by omega),
          hd 12 (by omega), hd 13 (by omega), hd 14 (by omega), hd 15 (by omega),
          Nat.reduceDiv, Nat.reduceMod, Nat.reduceEqDiff, ↓reduceIte]
        exact u64FromBytes_u64Byte l.l1
      have hl2_eq : u64FromBytes d[16] d[17] d[18] d[19] d[20] d[21] d[22] d[23] = l.l2 := by
        simp only [hd 16 (by omega), hd 17 (by omega), hd 18 (by omega), hd 19 (by omega),
          hd 20 (by omega), hd 21 (by omega), hd 22 (by omega), hd 23 (by omega),
          Nat.reduceDiv, Nat.reduceMod, OfNat.ofNat_ne_zero, OfNat.ofNat_ne_one, ↓reduceIte]
        exact u64FromBytes_u64Byte l.l2
      have hl3_eq : u64FromBytes d[24] d[25] d[26] d[27] d[28] d[29] d[30] d[31] &&&
          0x7fffffffffffffff = l.l3 := by
        simp only [hd 24 (by omega), hd 25 (by omega), hd 26 (by omega), hd 27 (by omega),
          hd 28 (by omega), hd 29 (by omega), hd 30 (by omega), hd 31 (by omega),
          Nat.reduceDiv, Nat.reduceMod, OfNat.ofNat_ne_zero, OfNat.ofNat_ne_one, Nat.reduceEqDiff,
          ↓reduceIte]
        rw [u64FromBytes_u64Byte, u64_with_topBit_mask _ topBit hl3]
      rw [hl0_eq, hl1_eq, hl2_eq, hl3_eq]

private def canon255EquivFin : { l : Limbs4 // l.toNat < 2 ^ 255 } ≃ Fin (2 ^ 255) where
  toFun l := ⟨l.1.toNat, l.2⟩
  invFun i := ⟨Limbs4.ofNat i.val, by
    rw [Limbs4.toNat_ofNat_of_lt (by have := i.isLt; omega)]
    exact i.isLt⟩
  left_inv l := Subtype.ext (Limbs4.toNat_injective
    (Limbs4.toNat_ofNat_of_lt (by have := l.2; omega)))
  right_inv i := Fin.ext (Limbs4.toNat_ofNat_of_lt (by have := i.isLt; omega))

private theorem card_digest32 : Fintype.card Digest32 = 2 ^ 256 := by
  let e : Digest32 ≃ Bool × Fin (2 ^ 255) :=
    digest32EquivTopBitLimbs255.trans (Equiv.prodCongr (Equiv.refl Bool) canon255EquivFin)
  rw [Fintype.card_congr e, Fintype.card_prod, Fintype.card_bool, Fintype.card_fin]
  ring

private theorem limbs4IsZero_iff (l : Limbs4) : limbs4IsZero l = true ↔ l.toNat = 0 := by
  unfold limbs4IsZero
  rw [beq_iff_eq, ← UInt64.toNat_inj, UInt64.toNat_zero,
    UInt64.toNat_or, UInt64.toNat_or, UInt64.toNat_or]
  have h0123 : (l.l0.toNat ||| l.l1.toNat ||| l.l2.toNat ||| l.l3.toNat) = 0 ↔
      l.l0.toNat = 0 ∧ l.l1.toNat = 0 ∧ l.l2.toNat = 0 ∧ l.l3.toNat = 0 := by
    constructor
    · intro h
      refine ⟨Nat.eq_of_testBit_eq fun i => ?_, Nat.eq_of_testBit_eq fun i => ?_,
        Nat.eq_of_testBit_eq fun i => ?_, Nat.eq_of_testBit_eq fun i => ?_⟩
      all_goals
        have hb := congrArg (fun n : Nat => n.testBit i) h
        simp only [Nat.testBit_or, Nat.zero_testBit, Bool.or_eq_false_iff] at hb
        simp [hb, Nat.zero_testBit]
    · rintro ⟨h0, h1, h2, h3⟩; simp [h0, h1, h2, h3]
  rw [h0123]
  have hdef : l.toNat =
      l.l0.toNat + 2 ^ 64 * l.l1.toNat + 2 ^ 128 * l.l2.toNat + 2 ^ 192 * l.l3.toNat := by
    simp [Limbs4.toNat, Nat.add_assoc]
    ring
  omega

private def acceptLimbs (modLimbs : Limbs4) (nonZero : Bool) (l : Limbs4) : Bool :=
  Limbs4.lt l modLimbs && (!nonZero || !limbs4IsZero l)

private theorem acceptLimbs_iff (modLimbs : Limbs4) (nonZero : Bool) (l : Limbs4) :
    acceptLimbs modLimbs nonZero l = true ↔
      (if nonZero then 0 < l.toNat else True) ∧ l.toNat < modLimbs.toNat := by
  unfold acceptLimbs
  rw [Bool.and_eq_true, Limbs4.lt_iff]
  cases nonZero
  · simp [and_comm]
  · simp only [Bool.not_true, Bool.false_or, Bool.not_eq_true', ↓reduceIte]
    have hnz : limbs4IsZero l = false ↔ 0 < l.toNat := by
      have hiff := limbs4IsZero_iff l
      cases h : limbs4IsZero l
      · simp_all; omega
      · simp_all
    rw [hnz, and_comm]

private def acceptedLimbsEquivFinFalse (modLimbs : Limbs4)
    (hmodLt : modLimbs.toNat < 2 ^ 255) :
    { l : { l : Limbs4 // l.toNat < 2 ^ 255 } //
      acceptLimbs modLimbs false l.1 = true } ≃ Fin modLimbs.toNat where
  toFun l := ⟨l.1.1.toNat, ((acceptLimbs_iff modLimbs false l.1.1).mp l.2).2⟩
  invFun i := ⟨⟨Limbs4.ofNat i.val, by
    have hi := i.isLt
    rw [Limbs4.toNat_ofNat_of_lt (by omega)]
    omega⟩, by
    have hi := i.isLt
    rw [acceptLimbs_iff, Limbs4.toNat_ofNat_of_lt (by omega)]
    exact ⟨trivial, hi⟩⟩
  left_inv l := by
    apply Subtype.ext; apply Subtype.ext; apply Limbs4.toNat_injective
    have hl := l.1.2
    exact Limbs4.toNat_ofNat_of_lt (by omega)
  right_inv i := by
    apply Fin.ext
    have hi := i.isLt
    exact Limbs4.toNat_ofNat_of_lt (by omega)

private def acceptedLimbsEquivFinTrue (modLimbs : Limbs4)
    (hmodLt : modLimbs.toNat < 2 ^ 255) (hmodPos : 0 < modLimbs.toNat) :
    { l : { l : Limbs4 // l.toNat < 2 ^ 255 } //
      acceptLimbs modLimbs true l.1 = true } ≃ Fin (modLimbs.toNat - 1) where
  toFun l := ⟨l.1.1.toNat - 1, by
    have h := (acceptLimbs_iff modLimbs true l.1.1).mp l.2
    simp only [ite_true] at h
    omega⟩
  invFun i := ⟨⟨Limbs4.ofNat (i.val + 1), by
    have hi := i.isLt
    rw [Limbs4.toNat_ofNat_of_lt (by omega)]
    omega⟩, by
    have hi := i.isLt
    rw [acceptLimbs_iff, Limbs4.toNat_ofNat_of_lt (by omega)]
    simp only [ite_true]
    omega⟩
  left_inv l := by
    have h := (acceptLimbs_iff modLimbs true l.1.1).mp l.2
    simp only [ite_true] at h
    apply Subtype.ext; apply Subtype.ext; apply Limbs4.toNat_injective
    have hl := l.1.2
    have hsub : l.1.1.toNat - 1 + 1 = l.1.1.toNat := Nat.sub_add_cancel h.1
    change (Limbs4.ofNat (l.1.1.toNat - 1 + 1)).toNat = l.1.1.toNat
    rw [hsub, Limbs4.toNat_ofNat_of_lt (by omega)]
  right_inv i := by
    apply Fin.ext
    have hi := i.isLt
    change (Limbs4.ofNat (i.val + 1)).toNat - 1 = i.val
    rw [Limbs4.toNat_ofNat_of_lt (by omega)]
    omega

private def acceptedDigestEquiv (modLimbs : Limbs4) (nonZero : Bool) :
    { d : Digest32 //
      acceptLimbs modLimbs nonZero (bytesTo255BitLimbs4 d.toByteArray) = true } ≃
      Bool × { l : { l : Limbs4 // l.toNat < 2 ^ 255 } //
        acceptLimbs modLimbs nonZero l.1 = true } where
  toFun d := ⟨(digest32EquivTopBitLimbs255 d.1).1, ⟨(digest32EquivTopBitLimbs255 d.1).2, d.2⟩⟩
  invFun p := ⟨digest32EquivTopBitLimbs255.symm (p.1, p.2.1), by
    have h := congrArg (fun q => acceptLimbs modLimbs nonZero q.2.1)
      (digest32EquivTopBitLimbs255.apply_symm_apply (p.1, p.2.1))
    exact h ▸ p.2.2⟩
  left_inv d := Subtype.ext (digest32EquivTopBitLimbs255.left_inv d.1)
  right_inv p := by
    rcases p with ⟨b, ⟨l, hl⟩⟩
    have happ := digest32EquivTopBitLimbs255.apply_symm_apply (b, l)
    have hf : (digest32EquivTopBitLimbs255 (digest32EquivTopBitLimbs255.symm (b, l))).1 = b :=
      congrArg Prod.fst happ
    have hs : (digest32EquivTopBitLimbs255 (digest32EquivTopBitLimbs255.symm (b, l))).2 = l :=
      congrArg Prod.snd happ
    dsimp only
    exact Prod.ext hf (Subtype.ext hs)

private theorem card_digest32_accepted (modLimbs : Limbs4) (nonZero : Bool)
    (hmodLt : modLimbs.toNat < 2 ^ 255) (hmodPos : 0 < modLimbs.toNat) :
    (Finset.univ.filter (fun d : Digest32 =>
        acceptLimbs modLimbs nonZero (bytesTo255BitLimbs4 d.toByteArray) = true)).card =
      2 * (if nonZero then modLimbs.toNat - 1 else modLimbs.toNat) := by
  cases nonZero with
  | false =>
      let f : Bool × Fin modLimbs.toNat → Digest32 := fun p =>
        digest32EquivTopBitLimbs255.symm
          (p.1, ((acceptedLimbsEquivFinFalse modLimbs hmodLt).symm p.2).1)
      have hfinj : Function.Injective f := fun p₁ p₂ h => by
        have h1 := digest32EquivTopBitLimbs255.symm.injective h
        have hb : p₁.1 = p₂.1 := (Prod.mk.inj h1).1
        have hl : (acceptedLimbsEquivFinFalse modLimbs hmodLt).symm p₁.2 =
            (acceptedLimbsEquivFinFalse modLimbs hmodLt).symm p₂.2 :=
          Subtype.ext (Prod.mk.inj h1).2
        exact Prod.ext hb ((acceptedLimbsEquivFinFalse modLimbs hmodLt).symm.injective hl)
      have himg : Finset.univ.filter (fun d : Digest32 =>
            acceptLimbs modLimbs false (bytesTo255BitLimbs4 d.toByteArray) = true) =
          Finset.univ.image f := by
        ext d
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
        constructor
        · intro hd
          let q := acceptedDigestEquiv modLimbs false ⟨d, hd⟩
          refine ⟨(q.1, acceptedLimbsEquivFinFalse modLimbs hmodLt q.2), ?_⟩
          have hsym := (acceptedLimbsEquivFinFalse modLimbs hmodLt).symm_apply_apply q.2
          change digest32EquivTopBitLimbs255.symm
            (q.1, ((acceptedLimbsEquivFinFalse modLimbs hmodLt).symm
              (acceptedLimbsEquivFinFalse modLimbs hmodLt q.2)).1) = d
          rw [hsym]
          exact digest32EquivTopBitLimbs255.symm_apply_apply d
        · rintro ⟨p, rfl⟩
          have happ := digest32EquivTopBitLimbs255.apply_symm_apply
            (p.1, ((acceptedLimbsEquivFinFalse modLimbs hmodLt).symm p.2).1)
          have hsub : bytesTo255BitLimbs4 (f p).toByteArray =
              ((acceptedLimbsEquivFinFalse modLimbs hmodLt).symm p.2).1.1 :=
            congrArg (fun z : Bool × { l : Limbs4 // l.toNat < 2 ^ 255 } => z.2.1) happ
          rw [hsub]
          exact ((acceptedLimbsEquivFinFalse modLimbs hmodLt).symm p.2).2
      rw [himg, Finset.card_image_of_injective Finset.univ hfinj,
        Finset.card_univ, Fintype.card_prod, Fintype.card_bool, Fintype.card_fin]
      simp only [Bool.false_eq_true, reduceIte]
  | true =>
      let f : Bool × Fin (modLimbs.toNat - 1) → Digest32 := fun p =>
        digest32EquivTopBitLimbs255.symm
          (p.1, ((acceptedLimbsEquivFinTrue modLimbs hmodLt hmodPos).symm p.2).1)
      have hfinj : Function.Injective f := fun p₁ p₂ h => by
        have h1 := digest32EquivTopBitLimbs255.symm.injective h
        have hb : p₁.1 = p₂.1 := (Prod.mk.inj h1).1
        have hl : (acceptedLimbsEquivFinTrue modLimbs hmodLt hmodPos).symm p₁.2 =
            (acceptedLimbsEquivFinTrue modLimbs hmodLt hmodPos).symm p₂.2 :=
          Subtype.ext (Prod.mk.inj h1).2
        exact Prod.ext hb ((acceptedLimbsEquivFinTrue modLimbs hmodLt hmodPos).symm.injective hl)
      have himg : Finset.univ.filter (fun d : Digest32 =>
            acceptLimbs modLimbs true (bytesTo255BitLimbs4 d.toByteArray) = true) =
          Finset.univ.image f := by
        ext d
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
        constructor
        · intro hd
          let q := acceptedDigestEquiv modLimbs true ⟨d, hd⟩
          refine ⟨(q.1, acceptedLimbsEquivFinTrue modLimbs hmodLt hmodPos q.2), ?_⟩
          have hsym := (acceptedLimbsEquivFinTrue modLimbs hmodLt hmodPos).symm_apply_apply q.2
          change digest32EquivTopBitLimbs255.symm
            (q.1, ((acceptedLimbsEquivFinTrue modLimbs hmodLt hmodPos).symm
              (acceptedLimbsEquivFinTrue modLimbs hmodLt hmodPos q.2)).1) = d
          rw [hsym]
          exact digest32EquivTopBitLimbs255.symm_apply_apply d
        · rintro ⟨p, rfl⟩
          have happ := digest32EquivTopBitLimbs255.apply_symm_apply
            (p.1, ((acceptedLimbsEquivFinTrue modLimbs hmodLt hmodPos).symm p.2).1)
          have hsub : bytesTo255BitLimbs4 (f p).toByteArray =
              ((acceptedLimbsEquivFinTrue modLimbs hmodLt hmodPos).symm p.2).1.1 :=
            congrArg (fun z : Bool × { l : Limbs4 // l.toNat < 2 ^ 255 } => z.2.1) happ
          rw [hsub]
          exact ((acceptedLimbsEquivFinTrue modLimbs hmodLt hmodPos).symm p.2).2
      rw [himg, Finset.card_image_of_injective Finset.univ hfinj,
        Finset.card_univ, Fintype.card_prod, Fintype.card_bool, Fintype.card_fin]
      simp only [reduceIte]

private theorem card_digest32_rejected (modLimbs : Limbs4) (nonZero : Bool)
    (hmodLt : modLimbs.toNat < 2 ^ 255) (hmodPos : 0 < modLimbs.toNat) :
    (Finset.univ.filter (fun d : Digest32 =>
        ¬(acceptLimbs modLimbs nonZero (bytesTo255BitLimbs4 d.toByteArray) = true))).card =
      2 * (2 ^ 255 - (if nonZero then modLimbs.toNat - 1 else modLimbs.toNat)) := by
  have hf : Finset.univ.filter (fun d : Digest32 =>
      ¬(acceptLimbs modLimbs nonZero (bytesTo255BitLimbs4 d.toByteArray) = true)) =
      (Finset.univ.filter (fun d : Digest32 =>
        acceptLimbs modLimbs nonZero (bytesTo255BitLimbs4 d.toByteArray) = true))ᶜ := by
    ext d; simp
  rw [hf, Finset.card_compl, card_digest32, card_digest32_accepted modLimbs nonZero hmodLt hmodPos]
  cases nonZero <;> simp only [Bool.false_eq_true, reduceIte] <;> omega

private theorem card_digest32_fiber_of_accepted {F : Type} [DecidableEq F]
    (modLimbs : Limbs4) (ofCanonical : Limbs4 → F) (nonZero : Bool)
    (hofInj : ∀ a b, acceptLimbs modLimbs nonZero a = true →
      acceptLimbs modLimbs nonZero b = true → ofCanonical a = ofCanonical b → a = b)
    (l₀ : Limbs4) (hl₀ : l₀.toNat < 2 ^ 255) (hacc : acceptLimbs modLimbs nonZero l₀ = true) :
    (Finset.univ.filter (fun d : Digest32 =>
        acceptLimbs modLimbs nonZero (bytesTo255BitLimbs4 d.toByteArray) = true ∧
          ofCanonical (bytesTo255BitLimbs4 d.toByteArray) = ofCanonical l₀)).card = 2 := by
  let dF := digest32EquivTopBitLimbs255.symm (false, ⟨l₀, hl₀⟩)
  let dT := digest32EquivTopBitLimbs255.symm (true, ⟨l₀, hl₀⟩)
  have hd_eq : ∀ b : Bool,
      bytesTo255BitLimbs4 (digest32EquivTopBitLimbs255.symm (b, ⟨l₀, hl₀⟩)).toByteArray = l₀ := by
    intro b
    exact congrArg (fun q : Bool × { l : Limbs4 // l.toNat < 2 ^ 255 } => q.2.1)
      (digest32EquivTopBitLimbs255.apply_symm_apply (b, ⟨l₀, hl₀⟩))
  have hset : Finset.univ.filter (fun d : Digest32 =>
      acceptLimbs modLimbs nonZero (bytesTo255BitLimbs4 d.toByteArray) = true ∧
        ofCanonical (bytesTo255BitLimbs4 d.toByteArray) = ofCanonical l₀) = {dF, dT} := by
    ext d
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_singleton]
    constructor
    · rintro ⟨hdacc, hof⟩
      have hl_eq : bytesTo255BitLimbs4 d.toByteArray = l₀ := hofInj _ _ hdacc hacc hof
      have hsub : digest32ToLimbs255 d = ⟨l₀, hl₀⟩ := Subtype.ext hl_eq
      have hpair : digest32EquivTopBitLimbs255 d = (digest32TopBit d, ⟨l₀, hl₀⟩) := by
        change (digest32TopBit d, digest32ToLimbs255 d) = _
        rw [hsub]
      have hd_rec : d = digest32EquivTopBitLimbs255.symm (digest32TopBit d, ⟨l₀, hl₀⟩) := by
        rw [← hpair]
        exact (digest32EquivTopBitLimbs255.symm_apply_apply d).symm
      cases hb : digest32TopBit d
      · left; simpa [hb] using hd_rec
      · right; simpa [hb] using hd_rec
    · rintro (rfl | rfl)
      · exact ⟨(hd_eq false).symm ▸ hacc, congrArg ofCanonical (hd_eq false)⟩
      · exact ⟨(hd_eq true).symm ▸ hacc, congrArg ofCanonical (hd_eq true)⟩
  have hne : dF ≠ dT := fun h => by
    have := digest32EquivTopBitLimbs255.symm.injective h
    simp at this
  rw [hset, Finset.card_pair hne]

private theorem encodeExpandQueryBytes_inj (domainTag : String) (seed : Digest32) :
    Function.Injective (encodeExpandQueryBytes domainTag seed) := by
  intro c₁ c₂ h
  unfold encodeExpandQueryBytes at h
  have hd := congrArg (fun ba : ByteArray => ba.data.toList) h
  simp only [byteArray_data_append] at hd
  have heq : (encodeUInt64LE c₁).data.toList = (encodeUInt64LE c₂).data.toList :=
    List.append_cancel_left hd
  exact encodeUInt64LE_inj (ByteArray.ext (Array.toList_inj.mp heq))

private def FreshCache (domainTag : String) (seed : Digest32) (lo hi : Nat)
    (cache : Sha256ROSpec.QueryCache) : Prop :=
  ∀ j, lo ≤ j → j < hi →
    cache (encodeExpandQueryBytes domainTag seed (UInt64.ofNat j)) = none

private theorem freshCache_empty (domainTag : String) (seed : Digest32) (lo hi : Nat) :
    FreshCache domainTag seed lo hi (∅ : Sha256ROSpec.QueryCache) :=
  fun _ _ _ => rfl

private theorem freshCache_cacheQuery {domainTag : String} {seed : Digest32}
    {lo hi : Nat} {ctr : UInt64} {cache : Sha256ROSpec.QueryCache} (d : Digest32)
    (hctr : ctr.toNat = lo) (hhi : hi ≤ UInt64.size)
    (hf : FreshCache domainTag seed lo hi cache) :
    FreshCache domainTag seed (lo + 1) hi
      (cache.cacheQuery (encodeExpandQueryBytes domainTag seed ctr) d) := by
  intro j hlo hjhi
  have hneU : UInt64.ofNat j ≠ ctr := fun h => by
    have := congrArg UInt64.toNat h
    rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega : j < UInt64.size), hctr] at this
    omega
  have hneQ : encodeExpandQueryBytes domainTag seed (UInt64.ofNat j) ≠
      encodeExpandQueryBytes domainTag seed ctr :=
    fun h => hneU (encodeExpandQueryBytes_inj domainTag seed h)
  rw [QueryCache.cacheQuery_of_ne _ _ hneQ]
  exact hf j (by omega) hjhi

private theorem measure_eq_sum_singletons {α : Type} [DecidableEq α]
    [MeasurableSpace α] [MeasurableSingletonClass α]
    (μ : MeasureTheory.Measure α) (S : Finset α) :
    μ (S : Set α) = ∑ x ∈ S, μ {x} := by
  induction S using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
      rw [Finset.coe_insert, Set.insert_eq, MeasureTheory.measure_union
        (Set.disjoint_singleton_left.mpr ha) s.measurableSet, ih,
        Finset.sum_insert ha]

private theorem measure_le_of_singleton_le {α : Type} [Fintype α] [DecidableEq α]
    [MeasurableSpace α] [MeasurableSingletonClass α]
    {μ ν : MeasureTheory.Measure α} (h : ∀ x : α, μ {x} ≤ ν {x}) : μ ≤ ν := by
  refine MeasureTheory.Measure.le_iff.mpr fun s _ => ?_
  have hs : s = ((s.toFinite.toFinset : Finset α) : Set α) := by simp
  rw [hs, measure_eq_sum_singletons, measure_eq_sum_singletons]
  exact Finset.sum_le_sum fun x _ => h x

private theorem simulateQ_sha256_query_run (q : ByteArray) (cache : Sha256ROSpec.QueryCache)
    (hnone : cache q = none) :
    (simulateQ Sha256ROSpec.randomOracle (Sha256ROSpec.query q)).run cache =
      ($ᵗ Digest32) >>= fun d => pure (d, cache.cacheQuery q d) := by
  rw [simulateQ_spec_query, randomOracle.run_eq, hnone]

private theorem romSampleFromBase_step_run {F : Type}
    (modLimbs : Limbs4) (ofCanonical : Limbs4 → F) (fallback : F)
    (nonZero : Bool) (domainTag : String) (seed : Digest32) (ctr : UInt64) (rem : Nat)
    (cache : Sha256ROSpec.QueryCache)
    (hnone : cache (encodeExpandQueryBytes domainTag seed ctr) = none) :
    (simulateQ Sha256ROSpec.randomOracle
      (romSampleFromBase modLimbs ofCanonical fallback nonZero domainTag seed ctr (rem + 1))).run cache =
      ($ᵗ Digest32) >>= fun d =>
        let cache' := cache.cacheQuery (encodeExpandQueryBytes domainTag seed ctr) d
        let l := bytesTo255BitLimbs4 d.toByteArray
        if acceptLimbs modLimbs nonZero l = true then
          pure ((ofCanonical l, ctr + 1), cache')
        else
          (simulateQ Sha256ROSpec.randomOracle
            (romSampleFromBase modLimbs ofCanonical fallback nonZero domainTag seed (ctr + 1) rem)).run cache' := by
  conv_lhs => unfold romSampleFromBase
  rw [simulateQ_bind, StateT.run_bind, simulateQ_sha256_query_run _ cache hnone, bind_assoc]
  apply bind_congr; intro d
  rw [pure_bind]
  change (simulateQ Sha256ROSpec.randomOracle (if acceptLimbs modLimbs nonZero (bytesTo255BitLimbs4 d.toByteArray) = true
    then pure (ofCanonical (bytesTo255BitLimbs4 d.toByteArray), ctr + 1)
    else romSampleFromBase modLimbs ofCanonical fallback nonZero domainTag seed (ctr + 1) rem)).run
      (cache.cacheQuery (encodeExpandQueryBytes domainTag seed ctr) d) = _
  dsimp only
  split_ifs with h
  · rw [simulateQ_pure, StateT.run_pure]
  · rfl

private theorem u64_add_ofNat_add (ctr : UInt64) (a b : Nat) :
    ctr + UInt64.ofNat a + UInt64.ofNat b = ctr + UInt64.ofNat (a + b) := by
  apply UInt64.toNat_inj.mp
  simp only [UInt64.toNat_add, UInt64.toNat_ofNat', Nat.add_mod_mod, Nat.mod_add_mod, Nat.add_assoc]

private theorem rej_factor_eq (m n t : ℝ≥0∞) :
    (m / n) * t = ((2 : ℝ≥0∞) * m) * (t * ((2 : ℝ≥0∞)⁻¹ * n⁻¹)) := by
  rw [div_eq_mul_inv]
  calc m * n⁻¹ * t
      = ((2 : ℝ≥0∞) * (2 : ℝ≥0∞)⁻¹) * (m * n⁻¹ * t) := by
        rw [ENNReal.mul_inv_cancel (by simp) (by simp), one_mul]
    _ = ((2 : ℝ≥0∞) * m) * (t * ((2 : ℝ≥0∞)⁻¹ * n⁻¹)) := by ring

private theorem step_alg (pAcc r t : ℝ≥0∞) (hpr : pAcc + r = 1) (hr_top : r ≠ ⊤) (n : Nat) :
    (1 - r ^ (n + 1)) * t = pAcc * t + r * ((1 - r ^ n) * t) := by
  have hr_le : r ≤ 1 := by
    calc r ≤ pAcc + r := le_add_self
      _ = 1 := hpr
  have hx_le : r ^ (n + 1) ≤ r := by
    calc r ^ (n + 1) = r ^ n * r := pow_succ r n
      _ ≤ 1 * r := mul_le_mul_of_nonneg_right (pow_le_one₀ bot_le hr_le) bot_le
      _ = r := one_mul r
  have hp : pAcc = 1 - r := ENNReal.eq_sub_of_add_eq hr_top hpr
  rw [hp, ← mul_assoc, ← right_distrib]
  congr 1
  rw [ENNReal.mul_sub (fun _ _ => hr_top), mul_one, ← pow_succ']
  exact (tsub_add_tsub_cancel hr_le hx_le).symm

private theorem romSampleFromBase_support_step {F : Type}
    (modLimbs : Limbs4) (ofCanonical : Limbs4 → F) (fallback : F) (nonZero : Bool)
    (domainTag : String) (seed : Digest32) (rem : Nat)
    (ih : ∀ (ctr : UInt64) (hi : Nat) (cache : Sha256ROSpec.QueryCache),
      ctr.toNat + rem ≤ hi → hi ≤ UInt64.size → FreshCache domainTag seed ctr.toNat hi cache →
      ∀ p ∈ support ((simulateQ Sha256ROSpec.randomOracle
          (romSampleFromBase modLimbs ofCanonical fallback nonZero domainTag seed ctr rem)).run cache),
        ∃ used ≤ rem, p.1.2 = ctr + UInt64.ofNat used ∧
          FreshCache domainTag seed (ctr.toNat + used) hi p.2)
    (ctr : UInt64) (hi : Nat) (cache : Sha256ROSpec.QueryCache)
    (hbound : ctr.toNat + (rem + 1) ≤ hi) (hhi : hi ≤ UInt64.size)
    (hfresh : FreshCache domainTag seed ctr.toNat hi cache) :
    ∀ p ∈ support ((simulateQ Sha256ROSpec.randomOracle
        (romSampleFromBase modLimbs ofCanonical fallback nonZero domainTag seed ctr (rem + 1))).run cache),
      ∃ used ≤ rem + 1, p.1.2 = ctr + UInt64.ofNat used ∧
        FreshCache domainTag seed (ctr.toNat + used) hi p.2 := by
  have hctr_eq : UInt64.ofNat ctr.toNat = ctr :=
    UInt64.toNat_inj.mp (by rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt ctr.toNat_lt])
  have hf0 := hfresh ctr.toNat le_rfl (by omega)
  have hnone : cache (encodeExpandQueryBytes domainTag seed ctr) = none := by
    rwa [hctr_eq] at hf0
  have hrun := romSampleFromBase_step_run modLimbs ofCanonical fallback nonZero domainTag seed ctr rem
    cache hnone
  intro p hp
  rw [hrun, mem_support_bind_iff] at hp
  rcases hp with ⟨d, _, hd⟩
  dsimp only at hd
  have hfc : FreshCache domainTag seed (ctr.toNat + 1) hi
      (cache.cacheQuery (encodeExpandQueryBytes domainTag seed ctr) d) :=
    freshCache_cacheQuery d rfl hhi hfresh
  split_ifs at hd with hacc
  · rw [mem_support_pure_iff] at hd; subst hd
    exact ⟨1, by omega, rfl, hfc⟩
  · cases rem with
    | zero =>
        simp only [romSampleFromBase, simulateQ_pure, StateT.run_pure, mem_support_pure_iff] at hd
        subst hd
        exact ⟨1, by omega, rfl, hfc⟩
    | succ rem' =>
        have hctr1 : (ctr + 1).toNat = ctr.toNat + 1 := by
          rw [UInt64.toNat_add, show (1 : UInt64).toNat = 1 from rfl,
            Nat.mod_eq_of_lt (by omega : ctr.toNat + 1 < UInt64.size)]
        have ih1 := ih (ctr + 1) hi _ (by omega) hhi (hctr1 ▸ hfc) p hd
        rcases ih1 with ⟨used', hule, hctrEq, hf'⟩
        have hused_eq : (ctr + 1).toNat + used' = ctr.toNat + (used' + 1) := by omega
        refine ⟨used' + 1, by omega, ?_, hused_eq ▸ hf'⟩
        rw [hctrEq]
        apply UInt64.toNat_inj.mp
        simp only [UInt64.toNat_add, show (1 : UInt64).toNat = 1 from rfl, UInt64.toNat_ofNat',
          Nat.add_mod_mod, Nat.mod_add_mod]
        congr 1; omega

private noncomputable def romStepTerm {F : Type} [DecidableEq F]
    (modLimbs : Limbs4) (ofCanonical : Limbs4 → F) (fallback : F) (nonZero : Bool)
    (domainTag : String) (seed : Digest32) (ctr : UInt64) (rem : Nat)
    (cache : Sha256ROSpec.QueryCache) (y : F) (d : Digest32) : ℝ≥0∞ :=
  let _ : MeasurableSpace F := ⊤
  (if acceptLimbs modLimbs nonZero (bytesTo255BitLimbs4 d.toByteArray) = true then
    if ofCanonical (bytesTo255BitLimbs4 d.toByteArray) = y then (1 : ℝ≥0∞) else 0
  else
    𝒟[(Prod.fst ∘ Prod.fst) <$> (simulateQ Sha256ROSpec.randomOracle
      (romSampleFromBase modLimbs ofCanonical fallback nonZero domainTag seed (ctr + 1) rem)).run
      (cache.cacheQuery (encodeExpandQueryBytes domainTag seed ctr) d)] {y}) *
  (2 ^ 256 : ℝ≥0∞)⁻¹

private theorem romSampleFromBase_measure_eq_sum_term {F : Type} [DecidableEq F]
    (modLimbs : Limbs4) (ofCanonical : Limbs4 → F) (fallback : F) (nonZero : Bool)
    (domainTag : String) (seed : Digest32) (ctr : UInt64) (rem : Nat)
    (cache : Sha256ROSpec.QueryCache)
    (hnone : cache (encodeExpandQueryBytes domainTag seed ctr) = none) (y : F) :
    (letI : MeasurableSpace F := ⊤;
      𝒟[(Prod.fst ∘ Prod.fst) <$> (simulateQ Sha256ROSpec.randomOracle
        (romSampleFromBase modLimbs ofCanonical fallback nonZero domainTag seed ctr (rem + 1))).run cache] {y}) =
      ∑ d : Digest32, romStepTerm modLimbs ofCanonical fallback nonZero domainTag seed ctr rem cache y d := by
  let _ : MeasurableSpace F := ⊤
  let _ : MeasurableSpace Digest32 := ⊤
  have hrun := romSampleFromBase_step_run modLimbs ofCanonical fallback nonZero domainTag seed ctr rem
    cache hnone
  rw [hrun, map_bind, evalDist_bind_of_discrete,
    MeasureTheory.Measure.bind_apply MeasurableSet.of_discrete Measurable.of_discrete.aemeasurable,
    MeasureTheory.lintegral_fintype]
  refine Finset.sum_congr rfl fun d _ => ?_
  rw [SampleableType.evalDist_uniformSample_singleton d, card_digest32, Nat.cast_pow, Nat.cast_ofNat]
  refine congrArg (· * (2 ^ 256 : ℝ≥0∞)⁻¹) ?_
  dsimp only [romStepTerm]
  by_cases hacc : acceptLimbs modLimbs nonZero (bytesTo255BitLimbs4 d.toByteArray) = true
  · simp only [hacc, reduceIte, map_pure, evalDist_pure,
      MeasureTheory.Measure.dirac_apply' _ MeasurableSet.of_discrete]
    by_cases heq : ofCanonical (bytesTo255BitLimbs4 d.toByteArray) = y
    · simp [Set.indicator, Set.mem_singleton_iff, heq]
    · simp [Set.indicator, Set.mem_singleton_iff, eq_comm]
  · simp only [hacc, Bool.false_eq_true, reduceIte]

private theorem pow256_eq_two_mul_pow255 :
    (2 ^ 256 : ℝ≥0∞) = (2 : ℝ≥0∞) * (2 ^ 255 : ℝ≥0∞) := by
  rw [show (256 : Nat) = 255 + 1 from rfl, pow_succ']

private theorem romSampleFromBase_acc_sum_aux {F : Type} [DecidableEq F]
    (modLimbs : Limbs4) (ofCanonical : Limbs4 → F) (fallback : F) (nonZero : Bool)
    (domainTag : String) (seed : Digest32) (ctr : UInt64) (rem : Nat)
    (cache : Sha256ROSpec.QueryCache)
    (hofInj : ∀ a b, acceptLimbs modLimbs nonZero a = true →
      acceptLimbs modLimbs nonZero b = true → ofCanonical a = ofCanonical b → a = b)
    (l₀ : Limbs4) (_hl₀ : l₀.toNat < 2 ^ 255)
    (hacc₀ : acceptLimbs modLimbs nonZero l₀ = true)
    (dF dT : Digest32)
    (hdF_eq : bytesTo255BitLimbs4 dF.toByteArray = l₀)
    (hdT_eq : bytesTo255BitLimbs4 dT.toByteArray = l₀)
    (hne : dF ≠ dT)
    (hfib : ∀ d : Digest32, bytesTo255BitLimbs4 d.toByteArray = l₀ → d = dF ∨ d = dT) :
    (∑ d ∈ Finset.univ.filter (fun d : Digest32 =>
        acceptLimbs modLimbs nonZero (bytesTo255BitLimbs4 d.toByteArray) = true),
        romStepTerm modLimbs ofCanonical fallback nonZero domainTag seed ctr rem
          cache (ofCanonical l₀) d) =
      (2 ^ 255 : ℝ≥0∞)⁻¹ := by
  have hsub : {dF, dT} ⊆ Finset.univ.filter (fun d : Digest32 =>
      acceptLimbs modLimbs nonZero (bytesTo255BitLimbs4 d.toByteArray) = true) := by
    simp only [Finset.insert_subset_iff, Finset.singleton_subset_iff,
      Finset.mem_filter, Finset.mem_univ, hdF_eq, hdT_eq, hacc₀, and_self]
  have hzero : ∀ d ∈ Finset.univ.filter (fun d : Digest32 =>
      acceptLimbs modLimbs nonZero (bytesTo255BitLimbs4 d.toByteArray) = true),
      d ∉ ({dF, dT} : Finset Digest32) →
      romStepTerm modLimbs ofCanonical fallback nonZero domainTag seed ctr rem
        cache (ofCanonical l₀) d = 0 := by
    intro d
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_singleton,
      not_or]
    intro hd hnot
    dsimp only [romStepTerm]
    simp only [hd, reduceIte]
    by_cases heq : ofCanonical (bytesTo255BitLimbs4 d.toByteArray) = ofCanonical l₀
    · exfalso
      rcases hfib d (hofInj _ _ hd hacc₀ heq) with rfl | rfl
      · exact hnot.1 rfl
      · exact hnot.2 rfl
    · simp only [heq, reduceIte, zero_mul]
  rw [← Finset.sum_subset hsub hzero, Finset.sum_pair hne]
  have hvalF : romStepTerm modLimbs ofCanonical fallback nonZero domainTag seed ctr rem
      cache (ofCanonical l₀) dF = (2 ^ 256 : ℝ≥0∞)⁻¹ := by
    dsimp only [romStepTerm]
    simp only [hdF_eq, hacc₀, reduceIte, one_mul]
  have hvalT : romStepTerm modLimbs ofCanonical fallback nonZero domainTag seed ctr rem
      cache (ofCanonical l₀) dT = (2 ^ 256 : ℝ≥0∞)⁻¹ := by
    dsimp only [romStepTerm]
    simp only [hdT_eq, hacc₀, reduceIte, one_mul]
  rw [hvalF, hvalT, ← two_mul]
  have h2_0 : (2 : ℝ≥0∞) ≠ 0 := by norm_num
  have h2_top : (2 : ℝ≥0∞) ≠ ⊤ := ENNReal.coe_ne_top
  rw [pow256_eq_two_mul_pow255, ENNReal.mul_inv (Or.inl h2_0) (Or.inl h2_top),
    ← mul_assoc, ENNReal.mul_inv_cancel h2_0 h2_top, one_mul]

private theorem romSampleFromBase_acc_sum {F : Type} [DecidableEq F]
    (modLimbs : Limbs4) (ofCanonical : Limbs4 → F) (fallback : F) (nonZero : Bool)
    (domainTag : String) (seed : Digest32) (ctr : UInt64) (rem : Nat)
    (cache : Sha256ROSpec.QueryCache)
    (hofInj : ∀ a b, acceptLimbs modLimbs nonZero a = true →
      acceptLimbs modLimbs nonZero b = true → ofCanonical a = ofCanonical b → a = b)
    (l₀ : Limbs4) (hl₀ : l₀.toNat < 2 ^ 255)
    (hacc₀ : acceptLimbs modLimbs nonZero l₀ = true) :
    (∑ d ∈ Finset.univ.filter (fun d : Digest32 =>
        acceptLimbs modLimbs nonZero (bytesTo255BitLimbs4 d.toByteArray) = true),
        romStepTerm modLimbs ofCanonical fallback nonZero domainTag seed ctr rem
          cache (ofCanonical l₀) d) =
      (2 ^ 255 : ℝ≥0∞)⁻¹ := by
  have hd_eq : ∀ b : Bool,
      bytesTo255BitLimbs4 (digest32EquivTopBitLimbs255.symm (b, ⟨l₀, hl₀⟩)).toByteArray = l₀ :=
    fun b => congrArg (fun q : Bool × { l : Limbs4 // l.toNat < 2 ^ 255 } => q.2.1)
      (digest32EquivTopBitLimbs255.apply_symm_apply (b, ⟨l₀, hl₀⟩))
  refine romSampleFromBase_acc_sum_aux modLimbs ofCanonical fallback nonZero domainTag seed ctr rem
    cache hofInj l₀ hl₀ hacc₀
    (digest32EquivTopBitLimbs255.symm (false, ⟨l₀, hl₀⟩))
    (digest32EquivTopBitLimbs255.symm (true, ⟨l₀, hl₀⟩))
    (hd_eq false) (hd_eq true)
    (fun h => by have := digest32EquivTopBitLimbs255.symm.injective h; simp at this)
    (fun d hl_eq => by
      have hsub : digest32ToLimbs255 d = ⟨l₀, hl₀⟩ := Subtype.ext hl_eq
      have hpair : digest32EquivTopBitLimbs255 d = (digest32TopBit d, ⟨l₀, hl₀⟩) := by
        change (digest32TopBit d, digest32ToLimbs255 d) = _
        rw [hsub]
      have hd_rec : d = digest32EquivTopBitLimbs255.symm (digest32TopBit d, ⟨l₀, hl₀⟩) := by
        rw [← hpair]
        exact (digest32EquivTopBitLimbs255.symm_apply_apply d).symm
      cases hb : digest32TopBit d
      · left; simpa [hb] using hd_rec
      · right; simpa [hb] using hd_rec)

private theorem romSampleFromBase_measure_step {F : Type} [Fintype F] [DecidableEq F]
    (modLimbs : Limbs4) (ofCanonical : Limbs4 → F) (fallback : F) (nonZero : Bool)
    (domainTag : String) (seed : Digest32)
    (hmodLt : modLimbs.toNat < 2 ^ 255)
    (hmodPos : if nonZero then 1 < modLimbs.toNat else 0 < modLimbs.toNat)
    (hofInj : ∀ a b, acceptLimbs modLimbs nonZero a = true →
      acceptLimbs modLimbs nonZero b = true → ofCanonical a = ofCanonical b → a = b)
    (inSupport : F → Prop) [DecidablePred inSupport]
    (hpre : ∀ x, inSupport x →
      ∃ l, l.toNat < 2 ^ 255 ∧ acceptLimbs modLimbs nonZero l = true ∧ ofCanonical l = x)
    (target : ProbComp F)
    (htarget : ∀ x, (letI : MeasurableSpace F := ⊤; 𝒟[target] {x}) =
      if inSupport x then
        ((if nonZero then modLimbs.toNat - 1 else modLimbs.toNat : Nat) : ℝ≥0∞)⁻¹
      else 0)
    (rem : Nat)
    (ih : ∀ (ctr : UInt64) (hi : Nat) (cache : Sha256ROSpec.QueryCache),
      ctr.toNat + rem ≤ hi → hi ≤ UInt64.size → FreshCache domainTag seed ctr.toNat hi cache →
      ∀ x : F,
        (1 - (((2 ^ 255 - (if nonZero then modLimbs.toNat - 1 else modLimbs.toNat) : Nat) : ℝ≥0∞) /
            (2 ^ 255 : ℝ≥0∞)) ^ rem) *
          (letI : MeasurableSpace F := ⊤; 𝒟[target] {x}) ≤
          (letI : MeasurableSpace F := ⊤;
            𝒟[(Prod.fst ∘ Prod.fst) <$> (simulateQ Sha256ROSpec.randomOracle
              (romSampleFromBase modLimbs ofCanonical fallback nonZero domainTag seed ctr rem)).run cache] {x}))
    (ctr : UInt64) (hi : Nat) (cache : Sha256ROSpec.QueryCache)
    (hbound : ctr.toNat + (rem + 1) ≤ hi) (hhi : hi ≤ UInt64.size)
    (hfresh : FreshCache domainTag seed ctr.toNat hi cache) (x : F) :
    (1 - (((2 ^ 255 - (if nonZero then modLimbs.toNat - 1 else modLimbs.toNat) : Nat) : ℝ≥0∞) /
        (2 ^ 255 : ℝ≥0∞)) ^ (rem + 1)) *
      (letI : MeasurableSpace F := ⊤; 𝒟[target] {x}) ≤
      (letI : MeasurableSpace F := ⊤;
        𝒟[(Prod.fst ∘ Prod.fst) <$> (simulateQ Sha256ROSpec.randomOracle
          (romSampleFromBase modLimbs ofCanonical fallback nonZero domainTag seed ctr (rem + 1))).run cache] {x}) := by
  let _ : MeasurableSpace F := ⊤
  have hctr_eq : UInt64.ofNat ctr.toNat = ctr :=
    UInt64.toNat_inj.mp (by rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt ctr.toNat_lt])
  have hf0 := hfresh ctr.toNat le_rfl (by omega)
  have hnone : cache (encodeExpandQueryBytes domainTag seed ctr) = none := by rwa [hctr_eq] at hf0
  by_cases hx : inSupport x
  · obtain ⟨l₀, hl₀, hacc₀, rfl⟩ := hpre x hx
    rw [htarget (ofCanonical l₀)]; simp only [hx, reduceIte]
    let k : Nat := if nonZero then modLimbs.toNat - 1 else modLimbs.toNat
    let pAcc : ℝ≥0∞ := (k : ℝ≥0∞) / (2 ^ 255 : ℝ≥0∞)
    let r : ℝ≥0∞ := ((2 ^ 255 - k : Nat) : ℝ≥0∞) / (2 ^ 255 : ℝ≥0∞)
    have hkpos : 0 < k := by
      dsimp only [k]; cases nonZero <;> simp only [Bool.false_eq_true, reduceIte] at hmodPos ⊢ <;> omega
    have hkle : k ≤ 2 ^ 255 := by
      dsimp only [k]; cases nonZero <;> simp only [Bool.false_eq_true, reduceIte] <;> omega
    have h2_0 : (2 : ℝ≥0∞) ≠ 0 := by norm_num
    have h2_top : (2 : ℝ≥0∞) ≠ ⊤ := ENNReal.coe_ne_top
    have hpow255_ne0 : (2 ^ 255 : ℝ≥0∞) ≠ 0 := pow_ne_zero 255 h2_0
    have hpow255_top : (2 ^ 255 : ℝ≥0∞) ≠ ⊤ := ENNReal.pow_ne_top h2_top
    have hpr : pAcc + r = 1 := by
      have h255 : ((2 ^ 255 : Nat) : ℝ≥0∞) = (2 ^ 255 : ℝ≥0∞) := by rw [Nat.cast_pow, Nat.cast_ofNat]
      rw [ENNReal.div_add_div_same, ← Nat.cast_add, Nat.add_sub_of_le hkle, h255]
      exact ENNReal.div_self hpow255_ne0 hpow255_top
    have hr_ne_top : r ≠ ⊤ := ENNReal.div_ne_top (ENNReal.natCast_ne_top _) hpow255_ne0
    have hpAcc_mul_k : pAcc * (k : ℝ≥0∞)⁻¹ = (2 ^ 255 : ℝ≥0∞)⁻¹ := by
      rw [show pAcc = (k : ℝ≥0∞) / (2 ^ 255 : ℝ≥0∞) from rfl, div_eq_mul_inv, mul_assoc,
        mul_comm ((2 ^ 255 : ℝ≥0∞)⁻¹) _, ← mul_assoc,
        ENNReal.mul_inv_cancel (Nat.cast_ne_zero.mpr hkpos.ne') (ENNReal.natCast_ne_top k), one_mul]
    rw [romSampleFromBase_measure_eq_sum_term modLimbs ofCanonical fallback nonZero domainTag seed
      ctr rem cache hnone (ofCanonical l₀)]
    have hsplit := Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset Digest32)
      (fun d => acceptLimbs modLimbs nonZero (bytesTo255BitLimbs4 d.toByteArray) = true)
      (romStepTerm modLimbs ofCanonical fallback nonZero domainTag seed ctr rem cache (ofCanonical l₀))
    have hacc_sum := romSampleFromBase_acc_sum modLimbs ofCanonical fallback nonZero domainTag seed
      ctr rem cache hofInj l₀ hl₀ hacc₀
    cases rem with
    | zero =>
        have hle : pAcc * (k : ℝ≥0∞)⁻¹ ≤ ∑ d,
            romStepTerm modLimbs ofCanonical fallback nonZero domainTag seed ctr 0 cache (ofCanonical l₀) d := by
          calc pAcc * (k : ℝ≥0∞)⁻¹
              = (2 ^ 255 : ℝ≥0∞)⁻¹ := hpAcc_mul_k
            _ = ∑ d ∈ Finset.univ.filter (fun d : Digest32 =>
                  acceptLimbs modLimbs nonZero (bytesTo255BitLimbs4 d.toByteArray) = true),
                  romStepTerm modLimbs ofCanonical fallback nonZero domainTag seed ctr 0 cache (ofCanonical l₀) d :=
                hacc_sum.symm
            _ ≤ _ + _ := le_self_add
            _ = _ := hsplit
        change (1 - r ^ 1) * (k : ℝ≥0∞)⁻¹ ≤ _
        rwa [pow_one, ← ENNReal.eq_sub_of_add_eq hr_ne_top hpr]
    | succ rem' =>
        have hctr1 : (ctr + 1).toNat = ctr.toNat + 1 := by
          rw [UInt64.toNat_add, show (1 : UInt64).toNat = 1 from rfl,
            Nat.mod_eq_of_lt (by omega : ctr.toNat + 1 < UInt64.size)]
        have hrej_sum : r * ((1 - r ^ (rem' + 1)) * (k : ℝ≥0∞)⁻¹) ≤
            ∑ d ∈ Finset.univ.filter (fun d : Digest32 =>
              ¬ acceptLimbs modLimbs nonZero (bytesTo255BitLimbs4 d.toByteArray) = true),
              romStepTerm modLimbs ofCanonical fallback nonZero domainTag seed ctr (rem' + 1)
                cache (ofCanonical l₀) d := by
          calc r * ((1 - r ^ (rem' + 1)) * (k : ℝ≥0∞)⁻¹)
              = ((Finset.univ.filter (fun d : Digest32 =>
                  ¬ acceptLimbs modLimbs nonZero (bytesTo255BitLimbs4 d.toByteArray) = true)).card : ℝ≥0∞) *
                  (((1 - r ^ (rem' + 1)) * (k : ℝ≥0∞)⁻¹) * (2 ^ 256 : ℝ≥0∞)⁻¹) := by
                  rw [card_digest32_rejected modLimbs nonZero hmodLt
                      (by cases nonZero <;> simp only [Bool.false_eq_true, reduceIte] at hmodPos <;> omega),
                    Nat.cast_mul, Nat.cast_ofNat, pow256_eq_two_mul_pow255,
                    ENNReal.mul_inv (Or.inl h2_0) (Or.inl h2_top)]
                  exact rej_factor_eq _ _ _
            _ = ∑ _d ∈ Finset.univ.filter (fun d : Digest32 =>
                  ¬ acceptLimbs modLimbs nonZero (bytesTo255BitLimbs4 d.toByteArray) = true),
                  ((1 - r ^ (rem' + 1)) * (k : ℝ≥0∞)⁻¹) * (2 ^ 256 : ℝ≥0∞)⁻¹ := by
                  rw [Finset.sum_const, nsmul_eq_mul]
            _ ≤ _ := Finset.sum_le_sum (by
                  intro d
                  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
                  intro hd
                  dsimp only [romStepTerm]; simp only [hd]
                  refine mul_le_mul_of_nonneg_right ?_ bot_le
                  have ihd := ih (ctr + 1) hi _ (by omega) hhi
                    (hctr1 ▸ freshCache_cacheQuery d rfl hhi hfresh) (ofCanonical l₀)
                  rw [htarget (ofCanonical l₀)] at ihd
                  simp only [hx, reduceIte] at ihd
                  exact ihd)
        rw [step_alg pAcc r (k : ℝ≥0∞)⁻¹ hpr hr_ne_top (rem' + 1), ← hsplit, hacc_sum, ← hpAcc_mul_k]
        exact add_le_add le_rfl hrej_sum
  · rw [htarget x]; simp only [hx, reduceIte, mul_zero]; exact bot_le

private theorem romSampleFromBase_measure_and_support {F : Type} [Fintype F] [DecidableEq F]
    (modLimbs : Limbs4) (ofCanonical : Limbs4 → F) (fallback : F) (nonZero : Bool)
    (domainTag : String) (seed : Digest32)
    (hmodLt : modLimbs.toNat < 2 ^ 255)
    (hmodPos : if nonZero then 1 < modLimbs.toNat else 0 < modLimbs.toNat)
    (hofInj : ∀ a b, acceptLimbs modLimbs nonZero a = true →
      acceptLimbs modLimbs nonZero b = true → ofCanonical a = ofCanonical b → a = b)
    (inSupport : F → Prop) [DecidablePred inSupport]
    (hpre : ∀ x, inSupport x →
      ∃ l, l.toNat < 2 ^ 255 ∧ acceptLimbs modLimbs nonZero l = true ∧ ofCanonical l = x)
    (target : ProbComp F)
    (htarget : ∀ x, (letI : MeasurableSpace F := ⊤; 𝒟[target] {x}) =
      if inSupport x then
        ((if nonZero then modLimbs.toNat - 1 else modLimbs.toNat : Nat) : ℝ≥0∞)⁻¹
      else 0) :
    ∀ (rem : Nat) (ctr : UInt64) (hi : Nat) (cache : Sha256ROSpec.QueryCache),
      ctr.toNat + rem ≤ hi → hi ≤ UInt64.size → FreshCache domainTag seed ctr.toNat hi cache →
      (∀ p ∈ support ((simulateQ Sha256ROSpec.randomOracle
          (romSampleFromBase modLimbs ofCanonical fallback nonZero domainTag seed ctr rem)).run cache),
        ∃ used ≤ rem, p.1.2 = ctr + UInt64.ofNat used ∧
          FreshCache domainTag seed (ctr.toNat + used) hi p.2) ∧
      ∀ x : F,
        (1 - (((2 ^ 255 - (if nonZero then modLimbs.toNat - 1 else modLimbs.toNat) : Nat) : ℝ≥0∞) /
            (2 ^ 255 : ℝ≥0∞)) ^ rem) *
          (letI : MeasurableSpace F := ⊤; 𝒟[target] {x}) ≤
          (letI : MeasurableSpace F := ⊤;
            𝒟[(Prod.fst ∘ Prod.fst) <$> (simulateQ Sha256ROSpec.randomOracle
              (romSampleFromBase modLimbs ofCanonical fallback nonZero domainTag seed ctr rem)).run cache] {x}) := by
  intro rem
  induction rem with
  | zero =>
      intro ctr hi cache _ _ hfresh
      refine ⟨fun p hp => ?_, fun x => ?_⟩
      · simp only [romSampleFromBase, simulateQ_pure, StateT.run_pure, mem_support_pure_iff] at hp
        subst hp
        exact ⟨0, le_rfl, (UInt64.add_zero ctr).symm, by simpa using hfresh⟩
      · simp
  | succ rem ih =>
      intro ctr hi cache hbound hhi hfresh
      refine ⟨romSampleFromBase_support_step modLimbs ofCanonical fallback nonZero domainTag seed rem
          (fun c h q hb hh hf => (ih c h q hb hh hf).1) ctr hi cache hbound hhi hfresh,
        fun x => romSampleFromBase_measure_step modLimbs ofCanonical fallback nonZero domainTag seed
          hmodLt hmodPos hofInj inSupport hpre target htarget rem
          (fun c h q hb hh hf => (ih c h q hb hh hf).2) ctr hi cache hbound hhi hfresh x⟩

private theorem romSampleFromBase_tvDist_le {F : Type} [Fintype F] [DecidableEq F]
    (modLimbs : Limbs4) (ofCanonical : Limbs4 → F) (fallback : F) (nonZero : Bool)
    (domainTag : String) (seed : Digest32)
    (hmodLt : modLimbs.toNat < 2 ^ 255)
    (hmodPos : if nonZero then 1 < modLimbs.toNat else 0 < modLimbs.toNat)
    (hofInj : ∀ a b, acceptLimbs modLimbs nonZero a = true →
      acceptLimbs modLimbs nonZero b = true → ofCanonical a = ofCanonical b → a = b)
    (inSupport : F → Prop) [DecidablePred inSupport]
    (hpre : ∀ x, inSupport x →
      ∃ l, l.toNat < 2 ^ 255 ∧ acceptLimbs modLimbs nonZero l = true ∧ ofCanonical l = x)
    (target : ProbComp F)
    (htarget : ∀ x, (letI : MeasurableSpace F := ⊤; 𝒟[target] {x}) =
      if inSupport x then
        ((if nonZero then modLimbs.toNat - 1 else modLimbs.toNat : Nat) : ℝ≥0∞)⁻¹
      else 0)
    (rem : Nat) (ctr : UInt64) (hi : Nat) (cache : Sha256ROSpec.QueryCache)
    (hbound : ctr.toNat + rem ≤ hi) (hhi : hi ≤ UInt64.size)
    (hfresh : FreshCache domainTag seed ctr.toNat hi cache) :
    discreteETVDist
      ((Prod.fst ∘ Prod.fst) <$> (simulateQ Sha256ROSpec.randomOracle
        (romSampleFromBase modLimbs ofCanonical fallback nonZero domainTag seed ctr rem)).run cache)
      target ≤
      (((2 ^ 255 - (if nonZero then modLimbs.toNat - 1 else modLimbs.toNat) : Nat) : ℝ≥0∞) /
        (2 ^ 255 : ℝ≥0∞)) ^ rem := by
  let _ : MeasurableSpace F := ⊤
  let comp := (Prod.fst ∘ Prod.fst) <$> (simulateQ Sha256ROSpec.randomOracle
    (romSampleFromBase modLimbs ofCanonical fallback nonZero domainTag seed ctr rem)).run cache
  have _ : MeasureTheory.IsProbabilityMeasure 𝒟[comp] := ⟨OracleComp.evalDist_apply_univ_eq_one comp⟩
  have _ : MeasureTheory.IsProbabilityMeasure 𝒟[target] := ⟨OracleComp.evalDist_apply_univ_eq_one target⟩
  let r : ℝ≥0∞ := ((2 ^ 255 - (if nonZero then modLimbs.toNat - 1 else modLimbs.toNat) : Nat) : ℝ≥0∞) /
    (2 ^ 255 : ℝ≥0∞)
  have hr_le_one : r ≤ 1 := by
    have hkle : (if nonZero then modLimbs.toNat - 1 else modLimbs.toNat) ≤ 2 ^ 255 := by
      cases nonZero <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> omega
    refine ENNReal.div_le_of_le_mul ?_
    rw [one_mul]
    norm_cast
    exact Nat.sub_le _ _
  have hpow_le_one : r ^ rem ≤ 1 := pow_le_one₀ (bot_le : 0 ≤ r) hr_le_one
  let c : MeasureTheory.Measure F := (1 - r ^ rem) • 𝒟[target]
  have hc1 : c ≤ 𝒟[comp] := measure_le_of_singleton_le fun x => by
    have hm := (romSampleFromBase_measure_and_support modLimbs ofCanonical fallback nonZero
      domainTag seed hmodLt hmodPos hofInj inSupport hpre target htarget rem ctr hi cache
      hbound hhi hfresh).2 x
    exact hm
  have hc2 : c ≤ 𝒟[target] := measure_le_of_singleton_le fun x => by
    change (1 - r ^ rem) * 𝒟[target] {x} ≤ 𝒟[target] {x}
    exact mul_le_of_le_one_left (bot_le) tsub_le_self
  have hstat := MeasureTheory.Measure.statEDist_le_one_sub_of_le hc1 hc2
  have hcuniv : c Set.univ = 1 - r ^ rem := by
    simp [c, MeasureTheory.measure_univ]
  rw [discreteETVDist, measureETVDist]
  refine hstat.trans_eq ?_
  rw [hcuniv]
  exact ENNReal.sub_sub_cancel ENNReal.one_ne_top hpow_le_one

private theorem vestaFp_ext : ∀ {a b : VestaFp}, a.val = b.val → a = b
  | ⟨_, _⟩, ⟨_, _⟩, rfl => rfl

private theorem pallasFp_ext : ∀ {a b : PallasFp}, a.val = b.val → a = b
  | ⟨_, _⟩, ⟨_, _⟩, rfl => rfl

private theorem vestaOfCanonicalLimbs4_eq {l : Limbs4} (hl : l.toNat < Pasta.q) :
    vestaOfCanonicalLimbs4 l = VestaFp.ofNat l.toNat := by
  have hl256 : l.toNat < 2 ^ 256 := l.toNat_lt
  have hl_of : Limbs4.ofNat l.toNat = l :=
    Limbs4.toNat_injective (Limbs4.toNat_ofNat_of_lt hl256)
  apply vestaFp_ext
  dsimp only [vestaOfCanonicalLimbs4, VestaFp.ofNat]
  rw [Nat.mod_eq_of_lt hl, hl_of]

private theorem pallasOfCanonicalLimbs4_eq {l : Limbs4} (hl : l.toNat < Pasta.p) :
    pallasOfCanonicalLimbs4 l = PallasFp.ofNat l.toNat := by
  have hl256 : l.toNat < 2 ^ 256 := l.toNat_lt
  have hl_of : Limbs4.ofNat l.toNat = l :=
    Limbs4.toNat_injective (Limbs4.toNat_ofNat_of_lt hl256)
  apply pallasFp_ext
  dsimp only [pallasOfCanonicalLimbs4, PallasFp.ofNat]
  rw [Nat.mod_eq_of_lt hl, hl_of]

private theorem vesta_accepted_inj : ∀ a b,
    acceptLimbs Pasta.qLimbs false a = true → acceptLimbs Pasta.qLimbs false b = true →
    vestaOfCanonicalLimbs4 a = vestaOfCanonicalLimbs4 b → a = b := by
  intro a b ha hb heq
  rw [acceptLimbs_iff, Pasta.qLimbs_toNat] at ha hb
  rw [vestaOfCanonicalLimbs4_eq ha.2, vestaOfCanonicalLimbs4_eq hb.2] at heq
  have hnat := congrArg VestaFp.toNat heq
  rw [VestaFp.toNat_natCast, VestaFp.toNat_natCast, Nat.mod_eq_of_lt ha.2, Nat.mod_eq_of_lt hb.2] at hnat
  exact Limbs4.toNat_injective hnat

private theorem pallas_accepted_inj : ∀ a b,
    acceptLimbs Pasta.pLimbs false a = true → acceptLimbs Pasta.pLimbs false b = true →
    pallasOfCanonicalLimbs4 a = pallasOfCanonicalLimbs4 b → a = b := by
  intro a b ha hb heq
  rw [acceptLimbs_iff, Pasta.pLimbs_toNat] at ha hb
  rw [pallasOfCanonicalLimbs4_eq ha.2, pallasOfCanonicalLimbs4_eq hb.2] at heq
  have hnat := congrArg PallasFp.toNat heq
  rw [PallasFp.toNat_natCast, PallasFp.toNat_natCast, Nat.mod_eq_of_lt ha.2, Nat.mod_eq_of_lt hb.2] at hnat
  exact Limbs4.toNat_injective hnat

private theorem vesta_accepted_nz_inj : ∀ a b,
    acceptLimbs Pasta.qLimbs true a = true → acceptLimbs Pasta.qLimbs true b = true →
    vestaOfCanonicalLimbs4 a = vestaOfCanonicalLimbs4 b → a = b := by
  intro a b ha hb heq
  rw [acceptLimbs_iff, Pasta.qLimbs_toNat] at ha hb
  rw [vestaOfCanonicalLimbs4_eq ha.2, vestaOfCanonicalLimbs4_eq hb.2] at heq
  have hnat := congrArg VestaFp.toNat heq
  rw [VestaFp.toNat_natCast, VestaFp.toNat_natCast, Nat.mod_eq_of_lt ha.2, Nat.mod_eq_of_lt hb.2] at hnat
  exact Limbs4.toNat_injective hnat

private theorem pallas_accepted_nz_inj : ∀ a b,
    acceptLimbs Pasta.pLimbs true a = true → acceptLimbs Pasta.pLimbs true b = true →
    pallasOfCanonicalLimbs4 a = pallasOfCanonicalLimbs4 b → a = b := by
  intro a b ha hb heq
  rw [acceptLimbs_iff, Pasta.pLimbs_toNat] at ha hb
  rw [pallasOfCanonicalLimbs4_eq ha.2, pallasOfCanonicalLimbs4_eq hb.2] at heq
  have hnat := congrArg PallasFp.toNat heq
  rw [PallasFp.toNat_natCast, PallasFp.toNat_natCast, Nat.mod_eq_of_lt ha.2, Nat.mod_eq_of_lt hb.2] at hnat
  exact Limbs4.toNat_injective hnat

private theorem tailBound_lt_squeeze (k : Nat) (hklo : 2 ^ 254 < k) (hkhi : k ≤ 2 ^ 255) :
    (((2 ^ 255 - k : Nat) : ℝ≥0∞) / (2 ^ 255 : ℝ≥0∞)) ^ transcriptSqueezeMaxAttempts <
      squeezeTailBound := by
  have hlt_half : ((2 ^ 255 - k : Nat) : ℝ≥0∞) / (2 ^ 255 : ℝ≥0∞) < (1 / 2 : ℝ≥0∞) := by
    have hmul : ((2 ^ 255 - k : Nat) : ℝ≥0∞) * 2 < (2 ^ 255 : ℝ≥0∞) := by
      norm_cast
      omega
    have hinv : ((2 ^ 255 - k : Nat) : ℝ≥0∞) < (2 : ℝ≥0∞)⁻¹ * (2 ^ 255 : ℝ≥0∞) := by
      have h2 : (((2 ^ 255 - k : Nat) : ℝ≥0∞) * 2) * (2 : ℝ≥0∞)⁻¹ <
          (2 ^ 255 : ℝ≥0∞) * (2 : ℝ≥0∞)⁻¹ :=
        ENNReal.mul_lt_mul_left (a := (2 : ℝ≥0∞)⁻¹) (by simp) (by simp) hmul
      calc ((2 ^ 255 - k : Nat) : ℝ≥0∞)
          = (((2 ^ 255 - k : Nat) : ℝ≥0∞) * 2) * (2 : ℝ≥0∞)⁻¹ := by
            rw [mul_assoc, ENNReal.mul_inv_cancel (by simp) (by simp), mul_one]
        _ < (2 ^ 255 : ℝ≥0∞) * (2 : ℝ≥0∞)⁻¹ := h2
        _ = (2 : ℝ≥0∞)⁻¹ * (2 ^ 255 : ℝ≥0∞) := mul_comm _ _
    have h255_0 : (2 ^ 255 : ℝ≥0∞) ≠ 0 := by positivity
    have h255_top : (2 ^ 255 : ℝ≥0∞) ≠ ⊤ := by simp
    rw [one_div]
    exact (ENNReal.div_lt_iff (Or.inl h255_0) (Or.inl h255_top)).mpr hinv
  change _ ^ transcriptSqueezeMaxAttempts < (1 / 2 : ℝ≥0∞) ^ transcriptSqueezeMaxAttempts
  exact ENNReal.pow_lt_pow_left (by decide : transcriptSqueezeMaxAttempts ≠ 0) hlt_half

private theorem evalDist_unitsVal_uniformSample {F : Type} [GroupWithZero F]
    [DecidableEq F] [Fintype Fˣ] [SampleableType Fˣ] (x : F) :
    (letI : MeasurableSpace F := ⊤; 𝒟[Units.val <$> ($ᵗ Fˣ)] {x}) =
      if x ≠ 0 then (Fintype.card Fˣ : ℝ≥0∞)⁻¹ else 0 := by
  let _ : MeasurableSpace F := ⊤
  let _ : MeasurableSpace Fˣ := ⊤
  rw [evalDist_map_of_discrete, MeasureTheory.Measure.map_apply Measurable.of_discrete MeasurableSet.of_discrete]
  split_ifs with hx
  · have hpre : (Units.val : Fˣ → F) ⁻¹' {x} = {Units.mk0 x hx} := by
      ext u
      simp [Set.mem_preimage, Set.mem_singleton_iff, Units.ext_iff]
    rw [hpre, SampleableType.evalDist_uniformSample_singleton]
  · have hx0 : x = 0 := not_not.mp hx
    subst hx0
    have hpre : (Units.val : Fˣ → F) ⁻¹' {0} = ∅ := by
      ext u
      simp [Set.mem_preimage, Set.mem_singleton_iff, Units.ne_zero]
    rw [hpre, MeasureTheory.measure_empty]

private theorem pasta_q_bounds :
    2 ^ 254 + 1 < Pasta.q ∧ Pasta.q < 2 ^ 255 := by
  decide

private theorem pasta_p_bounds :
    2 ^ 254 + 1 < Pasta.p ∧ Pasta.p < 2 ^ 255 := by
  decide

private theorem vesta_preimage (x : VestaFp) :
    ∃ l, l.toNat < 2 ^ 255 ∧ acceptLimbs Pasta.qLimbs false l = true ∧
      vestaOfCanonicalLimbs4 l = x := by
  refine ⟨Limbs4.ofNat x.toNat, ?_, ?_, ?_⟩
  · have := x.toNat_lt; rw [Limbs4.toNat_ofNat_of_lt (by have := pasta_q_bounds.2; omega)]
    exact lt_trans this pasta_q_bounds.2
  · rw [acceptLimbs_iff, Pasta.qLimbs_toNat,
      Limbs4.toNat_ofNat_of_lt (by have := x.toNat_lt; have := pasta_q_bounds.2; omega)]
    exact ⟨trivial, x.toNat_lt⟩
  · have hxlt := x.toNat_lt
    have hl := Limbs4.toNat_ofNat_of_lt (by have := pasta_q_bounds.2; omega : x.toNat < 2 ^ 256)
    rw [vestaOfCanonicalLimbs4_eq (hl.trans_lt hxlt), hl]
    exact VestaFp.cast_toNat x

private theorem pallas_preimage (x : PallasFp) :
    ∃ l, l.toNat < 2 ^ 255 ∧ acceptLimbs Pasta.pLimbs false l = true ∧
      pallasOfCanonicalLimbs4 l = x := by
  refine ⟨Limbs4.ofNat x.toNat, ?_, ?_, ?_⟩
  · have := x.toNat_lt; rw [Limbs4.toNat_ofNat_of_lt (by have := pasta_p_bounds.2; omega)]
    exact lt_trans this pasta_p_bounds.2
  · rw [acceptLimbs_iff, Pasta.pLimbs_toNat,
      Limbs4.toNat_ofNat_of_lt (by have := x.toNat_lt; have := pasta_p_bounds.2; omega)]
    exact ⟨trivial, x.toNat_lt⟩
  · have hxlt := x.toNat_lt
    have hl := Limbs4.toNat_ofNat_of_lt (by have := pasta_p_bounds.2; omega : x.toNat < 2 ^ 256)
    rw [pallasOfCanonicalLimbs4_eq (hl.trans_lt hxlt), hl]
    exact PallasFp.cast_toNat x

private theorem vesta_nz_preimage {x : VestaFp} (hx : x ≠ 0) :
    ∃ l, l.toNat < 2 ^ 255 ∧ acceptLimbs Pasta.qLimbs true l = true ∧
      vestaOfCanonicalLimbs4 l = x := by
  have hxpos : 0 < x.toNat := by
    rw [Nat.pos_iff_ne_zero]
    intro h0
    apply hx
    rw [← VestaFp.cast_toNat x, h0]
    exact VestaFp.toZMod_injective (by rw [VestaFp.toZMod_ofNat, VestaFp.toZMod_zero, Nat.cast_zero])
  refine ⟨Limbs4.ofNat x.toNat, ?_, ?_, ?_⟩
  · have := x.toNat_lt; rw [Limbs4.toNat_ofNat_of_lt (by have := pasta_q_bounds.2; omega)]
    exact lt_trans this pasta_q_bounds.2
  · rw [acceptLimbs_iff, Pasta.qLimbs_toNat,
      Limbs4.toNat_ofNat_of_lt (by have := x.toNat_lt; have := pasta_q_bounds.2; omega)]
    simp [hxpos, x.toNat_lt]
  · have hxlt := x.toNat_lt
    have hl := Limbs4.toNat_ofNat_of_lt (by have := pasta_q_bounds.2; omega : x.toNat < 2 ^ 256)
    rw [vestaOfCanonicalLimbs4_eq (hl.trans_lt hxlt), hl]
    exact VestaFp.cast_toNat x

private theorem pallas_nz_preimage {x : PallasFp} (hx : x ≠ 0) :
    ∃ l, l.toNat < 2 ^ 255 ∧ acceptLimbs Pasta.pLimbs true l = true ∧
      pallasOfCanonicalLimbs4 l = x := by
  have hxpos : 0 < x.toNat := by
    rw [Nat.pos_iff_ne_zero]
    intro h0
    apply hx
    rw [← PallasFp.cast_toNat x, h0]
    exact PallasFp.toZMod_injective (by rw [PallasFp.toZMod_ofNat, PallasFp.toZMod_zero, Nat.cast_zero])
  refine ⟨Limbs4.ofNat x.toNat, ?_, ?_, ?_⟩
  · have := x.toNat_lt; rw [Limbs4.toNat_ofNat_of_lt (by have := pasta_p_bounds.2; omega)]
    exact lt_trans this pasta_p_bounds.2
  · rw [acceptLimbs_iff, Pasta.pLimbs_toNat,
      Limbs4.toNat_ofNat_of_lt (by have := x.toNat_lt; have := pasta_p_bounds.2; omega)]
    simp [hxpos, x.toNat_lt]
  · have hxlt := x.toNat_lt
    have hl := Limbs4.toNat_ofNat_of_lt (by have := pasta_p_bounds.2; omega : x.toNat < 2 ^ 256)
    rw [pallasOfCanonicalLimbs4_eq (hl.trans_lt hxlt), hl]
    exact PallasFp.cast_toNat x

private theorem discreteETVDist_map_le {m : Type → Type _} [Monad m] [LawfulMonad m]
    [EvalDistSemantics m] [LawfulEvalDistSemantics m] {α β : Type}
    (mx my : m α) (f : α → β) :
    discreteETVDist (f <$> mx) (f <$> my) ≤ discreteETVDist mx my := by
  let _ : MeasurableSpace α := ⊤
  let _ : MeasurableSpace β := ⊤
  rw [discreteETVDist, discreteETVDist, measureETVDist, measureETVDist,
    evalDist_map_of_discrete, evalDist_map_of_discrete]
  exact MeasureTheory.Measure.statEDist_map_le _ _ f Measurable.of_discrete

private theorem fst_map_run'_eq {σ α β : Type} (m : StateT σ ProbComp (α × β)) (s : σ) :
    (Prod.fst <$> m.run' s) = ((Prod.fst ∘ Prod.fst) <$> m.run s) := by
  change Prod.fst <$> (Prod.fst <$> m.run s) = _
  rw [Functor.map_map]; rfl

private def uniformVec (F : Type) [SampleableType F] : (n : Nat) → ProbComp (Vector F n)
  | 0 => pure #v[]
  | m + 1 => Vector.push <$> uniformVec F m <*> ($ᵗ F)

open ProbabilityTheory in
private theorem evalDist_uniformVec_eq_uniform {F : Type} [SampleableType F] :
    ∀ (n : Nat) [MeasurableSpace (Vector F n)] [MeasurableSingletonClass (Vector F n)],
      𝒟[uniformVec F n] = ProbabilityTheory.uniformOn Set.univ := by
  intro n
  induction n with
  | zero =>
      intro _ _
      let : Unique (Vector F 0) := ⟨⟨#v[]⟩, fun x => by ext i; omega⟩
      let : Fintype (Vector F 0) := Fintype.ofFinite _
      apply MeasureTheory.Measure.ext_of_singleton
      intro x
      simp [uniformVec, Subsingleton.elim x #v[], ProbabilityTheory.uniformOn_univ_apply_singleton]
  | succ m ih =>
      intro _ _
      let : MeasurableSpace (Vector F m) := ⊤
      let : MeasurableSpace F := ⊤
      exact evalDist_seq_map_eq_uniformOn _ ($ᵗ F) Vector.push ih
        SampleableType.evalDist_uniformSample Measurable.of_discrete
        ⟨fun x y h => Prod.ext (Vector.push_eq_push.mp h).2 (Vector.push_eq_push.mp h).1,
          fun x => ⟨(x.pop, x.back), Vector.push_pop_back x⟩⟩

open ProbabilityTheory in
private theorem evalDist_vectorToArray_uniformSample {F : Type} [SampleableType F] (n : Nat) :
    (letI : MeasurableSpace (Array F) := ⊤;
      𝒟[Vector.toArray <$> ($ᵗ (Vector F n))] = 𝒟[Vector.toArray <$> uniformVec F n]) := by
  let _ : MeasurableSpace (Array F) := ⊤
  let _ : MeasurableSpace (Vector F n) := ⊤
  rw [evalDist_map_of_discrete, evalDist_map_of_discrete,
    SampleableType.evalDist_uniformSample, evalDist_uniformVec_eq_uniform]

private theorem romSampleArrayFromBase_measure_and_tvDist
    {F : Type} [Fintype F] [DecidableEq F] [SampleableType F]
    (modLimbs : Limbs4) (ofCanonical : Limbs4 → F) (fallback : F)
    (domainTag : String) (seed : Digest32)
    (hmodLo : 2 ^ 254 < modLimbs.toNat) (hmodLt : modLimbs.toNat < 2 ^ 255)
    (hofInj : ∀ a b, acceptLimbs modLimbs false a = true →
      acceptLimbs modLimbs false b = true → ofCanonical a = ofCanonical b → a = b)
    (hpre : ∀ x : F, ∃ l, l.toNat < 2 ^ 255 ∧ acceptLimbs modLimbs false l = true ∧ ofCanonical l = x)
    (hcard : Fintype.card F = modLimbs.toNat) :
    ∀ (n : Nat) (initCtr : UInt64) (hi : Nat) (cache : Sha256ROSpec.QueryCache),
      initCtr.toNat + n * transcriptSqueezeMaxAttempts ≤ hi →
      hi ≤ UInt64.size →
      FreshCache domainTag seed initCtr.toNat hi cache →
      (∀ p ∈ support ((simulateQ Sha256ROSpec.randomOracle
          (romSampleArrayFromBase modLimbs ofCanonical fallback domainTag seed initCtr n)).run cache),
        ∃ used ≤ n * transcriptSqueezeMaxAttempts,
          p.1.2 = initCtr + UInt64.ofNat used ∧
          FreshCache domainTag seed (initCtr.toNat + used) hi p.2) ∧
      discreteETVDist
        ((Prod.fst ∘ Prod.fst) <$> (simulateQ Sha256ROSpec.randomOracle
          (romSampleArrayFromBase modLimbs ofCanonical fallback domainTag seed initCtr n)).run cache)
        (Vector.toArray <$> ($ᵗ (Vector F n))) ≤ (n : ℝ≥0∞) * squeezeTailBound := by
  have hmodPos : (if false then 1 < modLimbs.toNat else 0 < modLimbs.toNat) := by
    simp only [Bool.false_eq_true, reduceIte]; omega
  have htarget : ∀ x : F, (letI : MeasurableSpace F := ⊤; 𝒟[($ᵗ F : ProbComp F)] {x}) =
      if True then ((if false then modLimbs.toNat - 1 else modLimbs.toNat : Nat) : ℝ≥0∞)⁻¹ else 0 := by
    intro x
    let _ : MeasurableSpace F := ⊤
    rw [SampleableType.evalDist_uniformSample_singleton, hcard]
    simp only [Bool.false_eq_true, reduceIte]
  intro n
  induction n with
  | zero =>
      intro initCtr hi cache _ _ hfresh
      refine ⟨fun p hp => ?_, ?_⟩
      · simp only [romSampleArrayFromBase, simulateQ_pure, StateT.run_pure, mem_support_pure_iff] at hp
        subst hp
        exact ⟨0, by omega, (UInt64.add_zero initCtr).symm, by simpa using hfresh⟩
      · let _ : MeasurableSpace (Array F) := ⊤
        have hL : ((Prod.fst ∘ Prod.fst) <$> (simulateQ Sha256ROSpec.randomOracle
            (romSampleArrayFromBase modLimbs ofCanonical fallback domainTag seed initCtr 0)).run cache) =
            pure #[] := by
          simp [romSampleArrayFromBase, simulateQ_pure, StateT.run_pure]
        have hR : (Vector.toArray <$> uniformVec F 0) = pure #[] := by
          simp [uniformVec]
        rw [discreteETVDist, measureETVDist, evalDist_vectorToArray_uniformSample 0, hL, hR,
          ← measureETVDist, measureETVDist_self]
        exact bot_le
  | succ m ih =>
      intro initCtr hi cache hbound hhi hfresh
      have hmul_le : m * transcriptSqueezeMaxAttempts + transcriptSqueezeMaxAttempts =
          (m + 1) * transcriptSqueezeMaxAttempts := by ring
      have hsub : initCtr.toNat + m * transcriptSqueezeMaxAttempts ≤ hi := by omega
      have ih_m := ih initCtr hi cache hsub hhi hfresh
      have hrun_eq : (simulateQ Sha256ROSpec.randomOracle
          (romSampleArrayFromBase modLimbs ofCanonical fallback domainTag seed initCtr (m + 1))).run cache =
          ((simulateQ Sha256ROSpec.randomOracle
              (romSampleArrayFromBase modLimbs ofCanonical fallback domainTag seed initCtr m)).run cache) >>=
            fun p =>
              ((fun q : (F × UInt64) × Sha256ROSpec.QueryCache => ((p.1.1.push q.1.1, q.1.2), q.2)) <$>
                (simulateQ Sha256ROSpec.randomOracle
                  (romSampleFromBase modLimbs ofCanonical fallback false domainTag seed p.1.2
                    transcriptSqueezeMaxAttempts)).run p.2) := by
        conv_lhs => unfold romSampleArrayFromBase
        simp only [simulateQ_bind, StateT.run_bind, simulateQ_pure, StateT.run_pure]
        apply bind_congr; rintro ⟨⟨xs, ctr⟩, qc⟩
        simp only [bind_pure_comp]
      constructor
      · intro p hp
        rw [hrun_eq, mem_support_bind_iff] at hp
        rcases hp with ⟨⟨⟨xs, ctr⟩, qc⟩, hpm, hps⟩
        rw [support_map, Set.mem_image] at hps
        rcases hps with ⟨⟨⟨x, nextCtr⟩, qc'⟩, hqmem, rfl⟩
        rcases ih_m.1 ⟨⟨xs, ctr⟩, qc⟩ hpm with ⟨used₁, hu1, hctr1, hfc1⟩
        dsimp only at hctr1
        have hused_bound : initCtr.toNat + used₁ + transcriptSqueezeMaxAttempts ≤ hi := by omega
        have hmaxPos : 0 < transcriptSqueezeMaxAttempts := by decide
        have hctr1_nat : ctr.toNat = initCtr.toNat + used₁ := by
          rw [hctr1, UInt64.toNat_add, UInt64.toNat_ofNat',
            Nat.mod_eq_of_lt (by omega : used₁ < UInt64.size),
            Nat.mod_eq_of_lt (by omega : initCtr.toNat + used₁ < UInt64.size)]
        have hs1 := (romSampleFromBase_measure_and_support modLimbs ofCanonical fallback false
          domainTag seed hmodLt hmodPos hofInj (fun _ => True) (fun x _ => hpre x)
          ($ᵗ F) htarget transcriptSqueezeMaxAttempts ctr hi qc
          (by omega) hhi (hctr1_nat ▸ hfc1)).1 ⟨⟨x, nextCtr⟩, qc'⟩ hqmem
        rcases hs1 with ⟨used₂, hu2, hctr2, hfc2⟩
        dsimp only at hctr2
        refine ⟨used₁ + used₂, by omega, ?_, ?_⟩
        · dsimp only
          rw [hctr2, hctr1, u64_add_ofNat_add]
        · simpa [hctr1_nat, Nat.add_assoc] using hfc2
      · let _ : MeasurableSpace (Array F) := ⊤
        let _ : MeasurableSpace ((Array F × UInt64) × Sha256ROSpec.QueryCache) := ⊤
        let prefixComp := (simulateQ Sha256ROSpec.randomOracle
          (romSampleArrayFromBase modLimbs ofCanonical fallback domainTag seed initCtr m)).run cache
        let real := (Prod.fst ∘ Prod.fst) <$> (simulateQ Sha256ROSpec.randomOracle
          (romSampleArrayFromBase modLimbs ofCanonical fallback domainTag seed initCtr (m + 1))).run cache
        let hybrid : ProbComp (Array F) := prefixComp >>= fun p =>
          (fun x : F => p.1.1.push x) <$> ($ᵗ F)
        have hreal_eq : real = prefixComp >>= fun p =>
            (fun q : (F × UInt64) × Sha256ROSpec.QueryCache => p.1.1.push q.1.1) <$>
              (simulateQ Sha256ROSpec.randomOracle
                (romSampleFromBase modLimbs ofCanonical fallback false domainTag seed p.1.2
                  transcriptSqueezeMaxAttempts)).run p.2 := by
          change (Prod.fst ∘ Prod.fst) <$> _ = _
          rw [hrun_eq, map_bind]
          apply bind_congr; intro p
          simp [Functor.map_map, Function.comp]
        have h1 : measureETVDist real hybrid ≤ squeezeTailBound := by
          rw [hreal_eq]
          refine (measureETVDist_bind_bind_le_lintegral prefixComp _ _
            Measurable.of_discrete Measurable.of_discrete (fun _ => squeezeTailBound) ?_).trans ?_
          · refine evalDist.ae_of_forall_mem_support prefixComp _ MeasurableSet.of_discrete ?_
            intro p hp
            rcases ih_m.1 p hp with ⟨used₁, hu1, hctr1, hfc1⟩
            have hused_bound : initCtr.toNat + used₁ + transcriptSqueezeMaxAttempts ≤ hi := by omega
            have hmaxPos : 0 < transcriptSqueezeMaxAttempts := by decide
            have hctr1_nat : p.1.2.toNat = initCtr.toNat + used₁ := by
              rw [hctr1, UInt64.toNat_add, UInt64.toNat_ofNat',
                Nat.mod_eq_of_lt (by omega : used₁ < UInt64.size),
                Nat.mod_eq_of_lt (by omega : initCtr.toNat + used₁ < UInt64.size)]
            have hsingle := romSampleFromBase_tvDist_le modLimbs ofCanonical fallback false
              domainTag seed hmodLt hmodPos hofInj (fun _ => True) (fun x _ => hpre x)
              ($ᵗ F) htarget transcriptSqueezeMaxAttempts p.1.2 hi p.2
              (by omega) hhi (hctr1_nat ▸ hfc1)
            have hle := hsingle.trans_lt (tailBound_lt_squeeze modLimbs.toNat hmodLo (le_of_lt hmodLt))
            have hmap : discreteETVDist
                ((fun q : (F × UInt64) × Sha256ROSpec.QueryCache => p.1.1.push q.1.1) <$>
                  (simulateQ Sha256ROSpec.randomOracle
                    (romSampleFromBase modLimbs ofCanonical fallback false domainTag seed p.1.2
                      transcriptSqueezeMaxAttempts)).run p.2)
                ((fun x : F => p.1.1.push x) <$> ($ᵗ F)) ≤
                discreteETVDist
                  ((Prod.fst ∘ Prod.fst) <$> (simulateQ Sha256ROSpec.randomOracle
                    (romSampleFromBase modLimbs ofCanonical fallback false domainTag seed p.1.2
                      transcriptSqueezeMaxAttempts)).run p.2)
                  ($ᵗ F) := by
              have hl := discreteETVDist_map_le
                ((Prod.fst ∘ Prod.fst) <$> (simulateQ Sha256ROSpec.randomOracle
                  (romSampleFromBase modLimbs ofCanonical fallback false domainTag seed p.1.2
                    transcriptSqueezeMaxAttempts)).run p.2)
                ($ᵗ F) (fun x => p.1.1.push x)
              simpa [Functor.map_map, Function.comp] using hl
            exact hmap.trans hle.le
          · rw [MeasureTheory.lintegral_const, OracleComp.evalDist_apply_univ_eq_one, mul_one]
        have hhybrid_eq : hybrid = ((Prod.fst ∘ Prod.fst) <$> prefixComp) >>= fun xs =>
            (fun x : F => xs.push x) <$> ($ᵗ F) := by
          simp [hybrid, bind_map_left, Function.comp]
        have hideal_eq : (Vector.toArray <$> uniformVec F (m + 1)) =
            (Vector.toArray <$> uniformVec F m) >>= fun xs => (fun x : F => xs.push x) <$> ($ᵗ F) := by
          rw [uniformVec, seq_eq_bind_map, map_bind, bind_map_left]
          conv_rhs => rw [bind_map_left]
          apply bind_congr; intro v
          simp [Functor.map_map, Vector.toArray_push]
        have h2 : measureETVDist hybrid (Vector.toArray <$> uniformVec F (m + 1)) ≤
            (m : ℝ≥0∞) * squeezeTailBound := by
          rw [hhybrid_eq, hideal_eq]
          refine (measureETVDist_bind_le _ _ _ Measurable.of_discrete).trans ?_
          rw [← discreteETVDist]
          calc discreteETVDist ((Prod.fst ∘ Prod.fst) <$> prefixComp)
                (Vector.toArray <$> uniformVec F m)
              = discreteETVDist ((Prod.fst ∘ Prod.fst) <$> prefixComp)
                  (Vector.toArray <$> ($ᵗ (Vector F m))) := by
                rw [discreteETVDist, discreteETVDist, measureETVDist, measureETVDist,
                  evalDist_vectorToArray_uniformSample m]
            _ ≤ (m : ℝ≥0∞) * squeezeTailBound := ih_m.2
        have htri := (measureETVDist_triangle real hybrid (Vector.toArray <$> uniformVec F (m + 1))).trans
          (add_le_add h1 h2)
        rw [discreteETVDist, measureETVDist, evalDist_vectorToArray_uniformSample (m + 1), ← measureETVDist]
        refine htri.trans_eq ?_
        rw [Nat.cast_add, Nat.cast_one, add_mul, one_mul, add_comm]

/-- **Single-squeeze `VestaFp` counter rejection-sampling TV bound (`< 2⁻¹⁰²⁴`, `D20` item 1)**. -/
theorem sampleFromBase_vesta_tvDist_lt (domainTag : String) (seed : Digest32) (initCtr : UInt64)
    (hnoWrap : initCtr.toNat + transcriptSqueezeMaxAttempts ≤ UInt64.size) :
    discreteETVDist
      (Prod.fst <$> (simulateQ Sha256ROSpec.randomOracle
        (romSampleFromBase Pasta.qLimbs vestaOfCanonicalLimbs4 VestaFp.zero
          false domainTag seed initCtr transcriptSqueezeMaxAttempts)).run' ∅)
      ($ᵗ VestaFp) < squeezeTailBound := by
  have hle := romSampleFromBase_tvDist_le Pasta.qLimbs vestaOfCanonicalLimbs4 VestaFp.zero false
    domainTag seed (Pasta.qLimbs_toNat ▸ pasta_q_bounds.2)
    (by simp only [Bool.false_eq_true, reduceIte]; rw [Pasta.qLimbs_toNat]; have := pasta_q_bounds.1; omega)
    vesta_accepted_inj (fun _ => True) (fun x _ => vesta_preimage x) ($ᵗ VestaFp)
    (fun x => by
      let _ : MeasurableSpace VestaFp := ⊤
      rw [SampleableType.evalDist_uniformSample_singleton, card_vestaFp, Pasta.qLimbs_toNat]
      simp only [Bool.false_eq_true, reduceIte])
    transcriptSqueezeMaxAttempts initCtr UInt64.size ∅ hnoWrap le_rfl
    (freshCache_empty domainTag seed _ _)
  have hlt := tailBound_lt_squeeze Pasta.qLimbs.toNat
    (Pasta.qLimbs_toNat ▸ lt_trans (by omega : 2 ^ 254 < 2 ^ 254 + 1) pasta_q_bounds.1)
    (le_of_lt (Pasta.qLimbs_toNat ▸ pasta_q_bounds.2))
  rw [fst_map_run'_eq]
  simp only [Bool.false_eq_true, reduceIte] at hle
  exact hle.trans_lt hlt

/-- **Single-squeeze `PallasFp` counter rejection-sampling TV bound (`< 2⁻¹⁰²⁴`, `D20` item 1)**. -/
theorem sampleFromBase_pallas_tvDist_lt (domainTag : String) (seed : Digest32) (initCtr : UInt64)
    (hnoWrap : initCtr.toNat + transcriptSqueezeMaxAttempts ≤ UInt64.size) :
    discreteETVDist
      (Prod.fst <$> (simulateQ Sha256ROSpec.randomOracle
        (romSampleFromBase Pasta.pLimbs pallasOfCanonicalLimbs4 PallasFp.zero
          false domainTag seed initCtr transcriptSqueezeMaxAttempts)).run' ∅)
      ($ᵗ PallasFp) < squeezeTailBound := by
  have hle := romSampleFromBase_tvDist_le Pasta.pLimbs pallasOfCanonicalLimbs4 PallasFp.zero false
    domainTag seed (Pasta.pLimbs_toNat ▸ pasta_p_bounds.2)
    (by simp only [Bool.false_eq_true, reduceIte]; rw [Pasta.pLimbs_toNat]; have := pasta_p_bounds.1; omega)
    pallas_accepted_inj (fun _ => True) (fun x _ => pallas_preimage x) ($ᵗ PallasFp)
    (fun x => by
      let _ : MeasurableSpace PallasFp := ⊤
      rw [SampleableType.evalDist_uniformSample_singleton, card_pallasFp, Pasta.pLimbs_toNat]
      simp only [Bool.false_eq_true, reduceIte])
    transcriptSqueezeMaxAttempts initCtr UInt64.size ∅ hnoWrap le_rfl
    (freshCache_empty domainTag seed _ _)
  have hlt := tailBound_lt_squeeze Pasta.pLimbs.toNat
    (Pasta.pLimbs_toNat ▸ lt_trans (by omega : 2 ^ 254 < 2 ^ 254 + 1) pasta_p_bounds.1)
    (le_of_lt (Pasta.pLimbs_toNat ▸ pasta_p_bounds.2))
  rw [fst_map_run'_eq]
  simp only [Bool.false_eq_true, reduceIte] at hle
  exact hle.trans_lt hlt

/-- **Non-zero `VestaFpˣ` counter rejection-sampling TV bound (`< 2⁻¹⁰²⁴`, `D20` item 1)**. -/
theorem sampleFromBase_vestaUnits_tvDist_lt (domainTag : String) (seed : Digest32) (initCtr : UInt64)
    (hnoWrap : initCtr.toNat + transcriptSqueezeMaxAttempts ≤ UInt64.size) :
    discreteETVDist
      (Prod.fst <$> (simulateQ Sha256ROSpec.randomOracle
        (romSampleFromBase Pasta.qLimbs vestaOfCanonicalLimbs4 VestaFp.one
          true domainTag seed initCtr transcriptSqueezeMaxAttempts)).run' ∅)
      (Units.val <$> ($ᵗ VestaFpˣ)) < squeezeTailBound := by
  have hle := romSampleFromBase_tvDist_le Pasta.qLimbs vestaOfCanonicalLimbs4 VestaFp.one true
    domainTag seed (Pasta.qLimbs_toNat ▸ pasta_q_bounds.2)
    (by simp only [reduceIte]; rw [Pasta.qLimbs_toNat]; have := pasta_q_bounds.1; omega)
    vesta_accepted_nz_inj (fun x : VestaFp => x ≠ 0) (fun x hx => vesta_nz_preimage hx)
    (Units.val <$> ($ᵗ VestaFpˣ))
    (fun x => by
      rw [evalDist_unitsVal_uniformSample x, card_vestaFpUnits, Pasta.qLimbs_toNat]
      rfl)
    transcriptSqueezeMaxAttempts initCtr UInt64.size ∅ hnoWrap le_rfl
    (freshCache_empty domainTag seed _ _)
  have hlt := tailBound_lt_squeeze (Pasta.qLimbs.toNat - 1)
    (by rw [Pasta.qLimbs_toNat]; have := pasta_q_bounds.1; omega)
    (by rw [Pasta.qLimbs_toNat]; have := pasta_q_bounds.2; omega)
  rw [fst_map_run'_eq]
  simp only [reduceIte] at hle
  exact hle.trans_lt hlt

/-- **Non-zero `PallasFpˣ` counter rejection-sampling TV bound (`< 2⁻¹⁰²⁴`, `D20` item 1)**. -/
theorem sampleFromBase_pallasUnits_tvDist_lt (domainTag : String) (seed : Digest32) (initCtr : UInt64)
    (hnoWrap : initCtr.toNat + transcriptSqueezeMaxAttempts ≤ UInt64.size) :
    discreteETVDist
      (Prod.fst <$> (simulateQ Sha256ROSpec.randomOracle
        (romSampleFromBase Pasta.pLimbs pallasOfCanonicalLimbs4 PallasFp.one
          true domainTag seed initCtr transcriptSqueezeMaxAttempts)).run' ∅)
      (Units.val <$> ($ᵗ PallasFpˣ)) < squeezeTailBound := by
  have hle := romSampleFromBase_tvDist_le Pasta.pLimbs pallasOfCanonicalLimbs4 PallasFp.one true
    domainTag seed (Pasta.pLimbs_toNat ▸ pasta_p_bounds.2)
    (by simp only [reduceIte]; rw [Pasta.pLimbs_toNat]; have := pasta_p_bounds.1; omega)
    pallas_accepted_nz_inj (fun x : PallasFp => x ≠ 0) (fun x hx => pallas_nz_preimage hx)
    (Units.val <$> ($ᵗ PallasFpˣ))
    (fun x => by
      rw [evalDist_unitsVal_uniformSample x, card_pallasFpUnits, Pasta.pLimbs_toNat]
      rfl)
    transcriptSqueezeMaxAttempts initCtr UInt64.size ∅ hnoWrap le_rfl
    (freshCache_empty domainTag seed _ _)
  have hlt := tailBound_lt_squeeze (Pasta.pLimbs.toNat - 1)
    (by rw [Pasta.pLimbs_toNat]; have := pasta_p_bounds.1; omega)
    (by rw [Pasta.pLimbs_toNat]; have := pasta_p_bounds.2; omega)
  rw [fst_map_run'_eq]
  simp only [reduceIte] at hle
  exact hle.trans_lt hlt

/-- **Sequential array rejection-sampling TV bound (`≤ n · 2⁻¹⁰²⁴`, `D20` item 1)**:
`romSampleArrayFromBase` over `n` elements stays within `n * squeezeTailBound` of `$ᵗ (Vector F n)`
whenever `initCtr + n * 1024 ≤ 2^64` (so counter increments never wrap modulo `2^64`). -/
theorem sampleArrayFromBase_vesta_tvDist_le (domainTag : String) (seed : Digest32)
    (initCtr : UInt64) (n : Nat)
    (hnoWrap : initCtr.toNat + n * transcriptSqueezeMaxAttempts ≤ UInt64.size) :
    discreteETVDist
      (Prod.fst <$> (simulateQ Sha256ROSpec.randomOracle
        (romSampleArrayFromBase Pasta.qLimbs vestaOfCanonicalLimbs4 VestaFp.zero
          domainTag seed initCtr n)).run' ∅)
      (Vector.toArray <$> ($ᵗ (Vector VestaFp n))) ≤ (n : ℝ≥0∞) * squeezeTailBound := by
  have h := (romSampleArrayFromBase_measure_and_tvDist Pasta.qLimbs vestaOfCanonicalLimbs4 VestaFp.zero
    domainTag seed (Pasta.qLimbs_toNat ▸ lt_trans (by omega : 2 ^ 254 < 2 ^ 254 + 1) pasta_q_bounds.1)
    (Pasta.qLimbs_toNat ▸ pasta_q_bounds.2) vesta_accepted_inj vesta_preimage
    (card_vestaFp.trans Pasta.qLimbs_toNat.symm) n initCtr UInt64.size ∅ hnoWrap le_rfl
    (freshCache_empty domainTag seed _ _)).2
  rw [fst_map_run'_eq]
  exact h

/-- **Sequential `PallasFp` array rejection-sampling TV bound (`≤ n · 2⁻¹⁰²⁴`, `D20` item 1)**. -/
theorem sampleArrayFromBase_pallas_tvDist_le (domainTag : String) (seed : Digest32)
    (initCtr : UInt64) (n : Nat)
    (hnoWrap : initCtr.toNat + n * transcriptSqueezeMaxAttempts ≤ UInt64.size) :
    discreteETVDist
      (Prod.fst <$> (simulateQ Sha256ROSpec.randomOracle
        (romSampleArrayFromBase Pasta.pLimbs pallasOfCanonicalLimbs4 PallasFp.zero
          domainTag seed initCtr n)).run' ∅)
      (Vector.toArray <$> ($ᵗ (Vector PallasFp n))) ≤ (n : ℝ≥0∞) * squeezeTailBound := by
  have h := (romSampleArrayFromBase_measure_and_tvDist Pasta.pLimbs pallasOfCanonicalLimbs4 PallasFp.zero
    domainTag seed (Pasta.pLimbs_toNat ▸ lt_trans (by omega : 2 ^ 254 < 2 ^ 254 + 1) pasta_p_bounds.1)
    (Pasta.pLimbs_toNat ▸ pasta_p_bounds.2) pallas_accepted_inj pallas_preimage
    (card_pallasFp.trans Pasta.pLimbs_toNat.symm) n initCtr UInt64.size ∅ hnoWrap le_rfl
    (freshCache_empty domainTag seed _ _)).2
  rw [fst_map_run'_eq]
  exact h

private theorem sha256_finalize_size (st : Sha256.State) :
    (Sha256.finalize st).size = 32 := by
  have h0 : (ByteArray.emptyWithCapacity 32).size = 0 := rfl
  unfold Sha256.finalize
  rw [Id.run_bind]; dsimp only
  rw [Id.run_bind]; simp only [Id.run_pure]
  rw [forIn_arr_id_foldl, ← Array.foldl_toList]
  dsimp only [Id.run]
  simp only [ByteArray.size_push, h0, List.foldl_cons, List.foldl_nil]

private theorem sha256_hash_size (b : ByteArray) :
    (Sha256.hash b).size = 32 :=
  sha256_finalize_size _

private theorem digest32_ofByteArray_toByteArray (ba : ByteArray) (h : ba.size = 32) :
    (Digest32.ofByteArray ba).toByteArray = ba := by
  unfold Digest32.ofByteArray Digest32.toByteArray
  apply ByteArray.ext
  apply Array.ext
  · simp [h]
  · intro i hi1 hi2
    simp only [Vector.getElem_toArray, Vector.getElem_ofFn]
    have hi : i < ba.data.size := hi2
    change ba.data.getD i 0 = ba.data[i]
    rw [Array.getD]
    split_ifs
    · rfl

private theorem simulateQ_concreteSha256_ofSeed (rawSeed : ByteArray) :
    (simulateQ concreteSha256Impl (ROSeededRNG.ofSeed rawSeed)).run.toSeededRNG =
      SeededRNG.ofSeed rawSeed := by
  unfold ROSeededRNG.ofSeed ROSeededRNG.toSeededRNG SeededRNG.ofSeed
    concreteSha256Impl Sha256.hash Sha256.updateString
  simp only [simulateQ_bind, simulateQ_query, simulateQ_pure, Id.run_map, Id.run_bind, Id.run_pure,
    OracleSpec.query]
  dsimp only [OracleQuery.cont, OracleQuery.input, PFunctor.Obj.fst, PFunctor.Obj.snd,
    OracleQuery.mk, PFunctor.Obj.mk, id, Id.run]
  rw [digest32_ofByteArray_toByteArray _ (sha256_finalize_size _),
    ← sha256_updateBytes_append]

private theorem simulateQ_concreteSha256_romSampleFromBase {F : Type}
    (modLimbs : Limbs4) (ofCanonical : Limbs4 → F) (fallback : F) (nonZero : Bool)
    (domainTag : String) (seed : Digest32) (ctr : UInt64) (rem : Nat) :
    (simulateQ concreteSha256Impl
        (romSampleFromBase modLimbs ofCanonical fallback nonZero domainTag seed ctr rem)).run =
      sampleFromBase modLimbs ofCanonical fallback nonZero
        (expandSeedBase domainTag seed.toByteArray) ctr rem := by
  induction rem generalizing ctr with
  | zero =>
      simp [romSampleFromBase, sampleFromBase]
  | succ k ih =>
      unfold romSampleFromBase sampleFromBase expandSeedBase
      simp only [simulateQ_bind, simulateQ_query, Id.run_bind, Id.run_map, concreteSha256Impl,
        OracleSpec.query]
      dsimp only [OracleQuery.cont, OracleQuery.input, PFunctor.Obj.fst, PFunctor.Obj.snd,
        OracleQuery.mk, PFunctor.Obj.mk, id, Id.run]
      have hd : (Digest32.ofByteArray (Sha256.hash (encodeExpandQueryBytes domainTag seed ctr))).toByteArray =
          Sha256.finalize (Sha256.updateUInt64LE
            (Sha256.updateBytes (Sha256.updateString Sha256.init domainTag) seed.toByteArray) ctr) := by
        rw [digest32_ofByteArray_toByteArray _ (sha256_hash_size _)]
        unfold Sha256.hash encodeExpandQueryBytes Sha256.updateString
        rw [sha256_updateUInt64LE_eq_updateBytes, ← sha256_updateBytes_append,
          ← sha256_updateBytes_append]
      have hif : ∀ (c : Bool) (a b : OracleComp Sha256ROSpec (F × UInt64)),
          (simulateQ concreteSha256Impl (if c then a else b)).run =
            if c then (simulateQ concreteSha256Impl a).run else
              (simulateQ concreteSha256Impl b).run := fun c a b => by cases c <;> rfl
      change (simulateQ concreteSha256Impl _).run = _
      rw [hif]
      simp only [simulateQ_pure, Id.run_pure, hd]
      split_ifs with hacc
      · rfl
      · exact ih (ctr + 1)

private theorem array_mkEmpty_eq_empty {α : Type} (n : Nat) :
    (Array.mkEmpty n : Array α) = #[] :=
  Array.ext' (by simp)

private theorem simulateQ_concreteSha256_romSampleArrayFromBase {F : Type}
    (modLimbs : Limbs4) (ofCanonical : Limbs4 → F) (fallback : F)
    (domainTag : String) (seed : Digest32) (ctr : UInt64) (n : Nat) :
    (simulateQ concreteSha256Impl
        (romSampleArrayFromBase modLimbs ofCanonical fallback domainTag seed ctr n)).run =
      sampleArrayFromBase modLimbs ofCanonical fallback
        (expandSeedBase domainTag seed.toByteArray) ctr n := by
  unfold sampleArrayFromBase
  let step : Array F × UInt64 → Array F × UInt64 := fun st =>
    let r := sampleFromBase modLimbs ofCanonical fallback false
      (expandSeedBase domainTag seed.toByteArray) st.2 transcriptSqueezeMaxAttempts
    (st.1.push r.1, r.2)
  have hfor : ∀ m : Nat,
      (Id.run do
        let __s ← forIn (m := Id) [:m] (Array.mkEmpty m, ctr) fun _ __s =>
          pure (ForInStep.yield (step __s))
        pure (__s.1, __s.2)) =
        (List.range' 0 m).foldl (fun st _ => step st) (#[], ctr) := by
    intro m
    simp only [Id.run_bind, Id.run_pure]
    change (forIn (m := Id) [:m] (Array.mkEmpty m, ctr) fun _ st =>
      pure (ForInStep.yield (step st))).run = _
    rw [Std.Legacy.Range.forIn_eq_forIn_range']
    simp [Std.Legacy.Range.size, Array.mkEmpty]
  have hgoal : ∀ m : Nat,
      (simulateQ concreteSha256Impl
        (romSampleArrayFromBase modLimbs ofCanonical fallback domainTag seed ctr m)).run =
      (List.range' 0 m).foldl (fun st _ => step st) (#[], ctr) := by
    intro m
    induction m with
    | zero =>
        simp [romSampleArrayFromBase]
    | succ k ih =>
        unfold romSampleArrayFromBase
        simp only [simulateQ_bind, simulateQ_pure, Id.run_bind, Id.run_pure]
        have hrange : List.range' 0 (k + 1) = List.range' 0 k ++ [k] := by
          have := List.range'_append (s := 0) (m := k) (n := 1) (step := 1)
          simp only [Nat.zero_add, one_mul, List.range'_one] at this
          exact this.symm
        rw [ih, simulateQ_concreteSha256_romSampleFromBase, hrange, List.foldl_concat]
  exact (hgoal n).trans (hfor n).symm

private theorem simulateQ_concreteSha256_nextVesta (rng : ROSeededRNG) :
    (simulateQ concreteSha256Impl rng.nextVesta).run.2.toSeededRNG =
      (SeededRNG.nextVesta rng.toSeededRNG).2 ∧
    (simulateQ concreteSha256Impl rng.nextVesta).run.1 =
      (SeededRNG.nextVesta rng.toSeededRNG).1 := by
  unfold ROSeededRNG.nextVesta SeededRNG.nextVesta SeededRNG.nextWith ROSeededRNG.toSeededRNG
  simp only [simulateQ_bind, simulateQ_pure, Id.run_bind, Id.run_pure]
  rw [simulateQ_concreteSha256_romSampleFromBase]
  exact ⟨rfl, rfl⟩

private theorem simulateQ_concreteSha256_nextPallas (rng : ROSeededRNG) :
    (simulateQ concreteSha256Impl rng.nextPallas).run.2.toSeededRNG =
      (SeededRNG.nextPallas rng.toSeededRNG).2 ∧
    (simulateQ concreteSha256Impl rng.nextPallas).run.1 =
      (SeededRNG.nextPallas rng.toSeededRNG).1 := by
  unfold ROSeededRNG.nextPallas SeededRNG.nextPallas SeededRNG.nextWith ROSeededRNG.toSeededRNG
  simp only [simulateQ_bind, simulateQ_pure, Id.run_bind, Id.run_pure]
  rw [simulateQ_concreteSha256_romSampleFromBase]
  exact ⟨rfl, rfl⟩

private theorem simulateQ_concreteSha256_nextVestaArray (rng : ROSeededRNG) (n : Nat) :
    (simulateQ concreteSha256Impl (rng.nextVestaArray n)).run.2.toSeededRNG =
      (SeededRNG.nextVestaArray rng.toSeededRNG n).2 ∧
    (simulateQ concreteSha256Impl (rng.nextVestaArray n)).run.1 =
      (SeededRNG.nextVestaArray rng.toSeededRNG n).1 := by
  unfold ROSeededRNG.nextVestaArray SeededRNG.nextVestaArray SeededRNG.nextArrayWith
    ROSeededRNG.toSeededRNG
  simp only [simulateQ_bind, simulateQ_pure, Id.run_bind, Id.run_pure]
  rw [simulateQ_concreteSha256_romSampleArrayFromBase]
  exact ⟨rfl, rfl⟩

private theorem simulateQ_concreteSha256_nextPallasArray (rng : ROSeededRNG) (n : Nat) :
    (simulateQ concreteSha256Impl (rng.nextPallasArray n)).run.2.toSeededRNG =
      (SeededRNG.nextPallasArray rng.toSeededRNG n).2 ∧
    (simulateQ concreteSha256Impl (rng.nextPallasArray n)).run.1 =
      (SeededRNG.nextPallasArray rng.toSeededRNG n).1 := by
  unfold ROSeededRNG.nextPallasArray SeededRNG.nextPallasArray SeededRNG.nextArrayWith
    ROSeededRNG.toSeededRNG
  simp only [simulateQ_bind, simulateQ_pure, Id.run_bind, Id.run_pure]
  rw [simulateQ_concreteSha256_romSampleArrayFromBase]
  exact ⟨rfl, rfl⟩

private def ROSeededSpec {α : Type}
    (seed : Digest32) (hi k : Nat) (initCtr : UInt64) (cache : Sha256ROSpec.QueryCache)
    (prog : OracleComp Sha256ROSpec (α × ROSeededRNG)) (target : ProbComp α) : Prop :=
  initCtr.toNat + k * transcriptSqueezeMaxAttempts ≤ hi ∧
  hi < UInt64.size ∧
  (∀ p ∈ support ((simulateQ Sha256ROSpec.randomOracle prog).run cache),
    ∃ used ≤ k * transcriptSqueezeMaxAttempts,
      p.1.2.seed = seed ∧
      p.1.2.counter = initCtr + UInt64.ofNat used ∧
      FreshCache seededRngExpandDomainTag seed (initCtr.toNat + used) hi p.2) ∧
  discreteETVDist
    ((Prod.fst ∘ Prod.fst) <$> (simulateQ Sha256ROSpec.randomOracle prog).run cache)
    target ≤ (k : ℝ≥0∞) * squeezeTailBound

private theorem roSeededSpec_pure {α : Type}
    (seed : Digest32) (hi : Nat) (initCtr : UInt64) (cache : Sha256ROSpec.QueryCache)
    (hbound : initCtr.toNat ≤ hi) (hhi : hi < UInt64.size)
    (hfresh : FreshCache seededRngExpandDomainTag seed initCtr.toNat hi cache) (a : α) :
    ROSeededSpec seed hi 0 initCtr cache (pure (a, ⟨seed, initCtr⟩)) (pure a) := by
  refine ⟨by simpa using hbound, hhi, fun p hp => ?_, ?_⟩
  · simp only [simulateQ_pure, StateT.run_pure, mem_support_pure_iff] at hp
    subst hp
    exact ⟨0, by omega, rfl, (UInt64.add_zero initCtr).symm, by simpa using hfresh⟩
  · let _ : MeasurableSpace α := ⊤
    rw [simulateQ_pure, StateT.run_pure, map_pure]
    change measureETVDist (pure a) (pure a) ≤ _
    rw [measureETVDist_self]
    exact bot_le

private theorem bind_match_pair {m : Type _ → Type _} [Monad m] [LawfulMonad m]
    {α β γ : Type _} (x : m (α × β)) (f : α → β → m γ) :
    (x >>= fun __x => match __x with | (a, b) => f a b) = (x >>= fun p => f p.1 p.2) := by
  apply congrArg (x >>= ·)
  funext ⟨a, b⟩
  rfl

private theorem prod_match_eq {α β γ : Type _} (p : α × β) (f : α → β → γ) :
    (match p with | (a, b) => f a b) = f p.1 p.2 := by
  cases p; rfl

private theorem roSeededSpec_bind {α β : Type}
    {seed : Digest32} {hi k₁ k₂ : Nat} {initCtr : UInt64} {cache : Sha256ROSpec.QueryCache}
    {prog₁ : OracleComp Sha256ROSpec (α × ROSeededRNG)}
    {prog₂ : α × ROSeededRNG → OracleComp Sha256ROSpec (β × ROSeededRNG)}
    {target₁ : ProbComp α} {target₂ : α → ProbComp β}
    (hbound : initCtr.toNat + (k₁ + k₂) * transcriptSqueezeMaxAttempts ≤ hi)
    (h1 : ROSeededSpec seed hi k₁ initCtr cache prog₁ target₁)
    (h2 : ∀ (a : α) (ctr₁ : UInt64) (cache₁ : Sha256ROSpec.QueryCache),
      ctr₁.toNat + k₂ * transcriptSqueezeMaxAttempts ≤ hi →
      FreshCache seededRngExpandDomainTag seed ctr₁.toNat hi cache₁ →
      ROSeededSpec seed hi k₂ ctr₁ cache₁ (prog₂ (a, ⟨seed, ctr₁⟩)) (target₂ a)) :
    ROSeededSpec seed hi (k₁ + k₂) initCtr cache
      (prog₁ >>= prog₂) (target₁ >>= target₂) := by
  rcases h1 with ⟨_, hhi, hsup1, htv1⟩
  have hrun : (simulateQ Sha256ROSpec.randomOracle (prog₁ >>= prog₂)).run cache =
      ((simulateQ Sha256ROSpec.randomOracle prog₁).run cache) >>= fun p =>
        (simulateQ Sha256ROSpec.randomOracle (prog₂ p.1)).run p.2 := by
    simp only [simulateQ_bind, StateT.run_bind]
  refine ⟨hbound, hhi, fun q hq => ?_, ?_⟩
  · rw [hrun, mem_support_bind_iff] at hq
    rcases hq with ⟨⟨⟨a, rng₁⟩, qc₁⟩, hp1, hq2⟩
    rcases hsup1 ⟨⟨a, rng₁⟩, qc₁⟩ hp1 with ⟨used₁, hu1, hs1, hctr1, hfc1⟩
    have hrng1 : rng₁ = ⟨seed, rng₁.counter⟩ := by
      cases rng₁; dsimp only at *; rw [hs1]
    have hctr1_nat : rng₁.counter.toNat = initCtr.toNat + used₁ := by
      rw [hctr1, UInt64.toNat_add, UInt64.toNat_ofNat',
        Nat.mod_eq_of_lt (by omega : used₁ < UInt64.size),
        Nat.mod_eq_of_lt (by omega : initCtr.toNat + used₁ < UInt64.size)]
    have hb2 : rng₁.counter.toNat + k₂ * transcriptSqueezeMaxAttempts ≤ hi := by
      have : (k₁ + k₂) * transcriptSqueezeMaxAttempts =
          k₁ * transcriptSqueezeMaxAttempts + k₂ * transcriptSqueezeMaxAttempts := by ring
      omega
    have hspec2 := h2 a rng₁.counter qc₁ hb2 (hctr1_nat ▸ hfc1)
    rw [← hrng1] at hspec2
    rcases hspec2.2.2.1 q hq2 with ⟨used₂, hu2, hs2, hctr2, hfc2⟩
    refine ⟨used₁ + used₂, ?_, hs2, ?_, ?_⟩
    · have : (k₁ + k₂) * transcriptSqueezeMaxAttempts =
          k₁ * transcriptSqueezeMaxAttempts + k₂ * transcriptSqueezeMaxAttempts := by ring
      omega
    · rw [hctr2, hctr1, u64_add_ofNat_add]
    · simpa [hctr1_nat, Nat.add_assoc] using hfc2
  · let _ : MeasurableSpace α := ⊤
    let _ : MeasurableSpace β := ⊤
    let _ : MeasurableSpace ((α × ROSeededRNG) × Sha256ROSpec.QueryCache) := ⊤
    let prefixComp := (simulateQ Sha256ROSpec.randomOracle prog₁).run cache
    let real := (Prod.fst ∘ Prod.fst) <$>
      (simulateQ Sha256ROSpec.randomOracle (prog₁ >>= prog₂)).run cache
    let hybrid : ProbComp β := prefixComp >>= fun p => target₂ p.1.1
    have hreal_eq : real = prefixComp >>= fun p =>
        (Prod.fst ∘ Prod.fst) <$>
          (simulateQ Sha256ROSpec.randomOracle (prog₂ p.1)).run p.2 := by
      change (Prod.fst ∘ Prod.fst) <$> _ = _
      rw [hrun, map_bind]
    have h1 : measureETVDist real hybrid ≤ (k₂ : ℝ≥0∞) * squeezeTailBound := by
      rw [hreal_eq]
      refine (measureETVDist_bind_bind_le_lintegral prefixComp _ _
        Measurable.of_discrete Measurable.of_discrete (fun _ => (k₂ : ℝ≥0∞) * squeezeTailBound) ?_).trans ?_
      · refine evalDist.ae_of_forall_mem_support prefixComp _ MeasurableSet.of_discrete ?_
        intro p hp
        rcases hsup1 p hp with ⟨used₁, hu1, hs1, hctr1, hfc1⟩
        have hp_rng : p.1.2 = ⟨seed, p.1.2.counter⟩ := by
          rcases p with ⟨⟨_, ⟨_, _⟩⟩, _⟩; dsimp only at *; rw [hs1]
        have hctr1_nat : p.1.2.counter.toNat = initCtr.toNat + used₁ := by
          rw [hctr1, UInt64.toNat_add, UInt64.toNat_ofNat',
            Nat.mod_eq_of_lt (by omega : used₁ < UInt64.size),
            Nat.mod_eq_of_lt (by omega : initCtr.toNat + used₁ < UInt64.size)]
        have hb2 : p.1.2.counter.toNat + k₂ * transcriptSqueezeMaxAttempts ≤ hi := by
          have : (k₁ + k₂) * transcriptSqueezeMaxAttempts =
              k₁ * transcriptSqueezeMaxAttempts + k₂ * transcriptSqueezeMaxAttempts := by ring
          omega
        have hspec2 := h2 p.1.1 p.1.2.counter p.2 hb2 (hctr1_nat ▸ hfc1)
        have hp_pair : p.1 = (p.1.1, p.1.2) := rfl
        rw [hp_pair, ← hp_rng] at hspec2
        exact hspec2.2.2.2
      · rw [MeasureTheory.lintegral_const, OracleComp.evalDist_apply_univ_eq_one, mul_one]
    have hhybrid_eq : hybrid = ((Prod.fst ∘ Prod.fst) <$> prefixComp) >>= target₂ := by
      simp [hybrid, bind_map_left, Function.comp]
    have h2' : measureETVDist hybrid (target₁ >>= target₂) ≤ (k₁ : ℝ≥0∞) * squeezeTailBound := by
      rw [hhybrid_eq]
      exact (measureETVDist_bind_le _ _ _ Measurable.of_discrete).trans htv1
    calc discreteETVDist real (target₁ >>= target₂)
        ≤ measureETVDist real hybrid + measureETVDist hybrid (target₁ >>= target₂) :=
          measureETVDist_triangle real hybrid (target₁ >>= target₂)
      _ ≤ (k₂ : ℝ≥0∞) * squeezeTailBound + (k₁ : ℝ≥0∞) * squeezeTailBound := add_le_add h1 h2'
      _ = ((k₁ + k₂ : Nat) : ℝ≥0∞) * squeezeTailBound := by
          rw [Nat.cast_add]; ring

private theorem roSeededSpec_nextScalar {F : Type} [Fintype F] [DecidableEq F] [SampleableType F]
    (modLimbs : Limbs4) (ofCanonical : Limbs4 → F) (fallback : F)
    (seed : Digest32) (hi : Nat) (initCtr : UInt64) (cache : Sha256ROSpec.QueryCache)
    (hmodLo : 2 ^ 254 < modLimbs.toNat) (hmodLt : modLimbs.toNat < 2 ^ 255)
    (hofInj : ∀ a b, acceptLimbs modLimbs false a = true →
      acceptLimbs modLimbs false b = true → ofCanonical a = ofCanonical b → a = b)
    (hpre : ∀ x : F, ∃ l, l.toNat < 2 ^ 255 ∧ acceptLimbs modLimbs false l = true ∧ ofCanonical l = x)
    (hcard : Fintype.card F = modLimbs.toNat)
    (hbound : initCtr.toNat + 1 * transcriptSqueezeMaxAttempts ≤ hi) (hhi : hi < UInt64.size)
    (hfresh : FreshCache seededRngExpandDomainTag seed initCtr.toNat hi cache) :
    ROSeededSpec seed hi 1 initCtr cache
      (do
        let (x, ctr') ← romSampleFromBase modLimbs ofCanonical fallback false
          seededRngExpandDomainTag seed initCtr transcriptSqueezeMaxAttempts
        pure (x, { seed := seed, counter := ctr' }))
      ($ᵗ F) := by
  have hmodPos : (if false then 1 < modLimbs.toNat else 0 < modLimbs.toNat) := by
    simp only [Bool.false_eq_true, reduceIte]; omega
  have htarget : ∀ x : F, (letI : MeasurableSpace F := ⊤; 𝒟[($ᵗ F : ProbComp F)] {x}) =
      if True then ((if false then modLimbs.toNat - 1 else modLimbs.toNat : Nat) : ℝ≥0∞)⁻¹ else 0 := by
    intro x
    let _ : MeasurableSpace F := ⊤
    rw [SampleableType.evalDist_uniformSample_singleton, hcard]
    simp only [Bool.false_eq_true, reduceIte]
  have hbase := romSampleFromBase_measure_and_support modLimbs ofCanonical fallback false
    seededRngExpandDomainTag seed hmodLt hmodPos hofInj (fun _ => True) (fun x _ => hpre x)
    ($ᵗ F) htarget transcriptSqueezeMaxAttempts initCtr hi cache
    (by simpa using hbound) (le_of_lt hhi) hfresh
  have htv := romSampleFromBase_tvDist_le modLimbs ofCanonical fallback false
    seededRngExpandDomainTag seed hmodLt hmodPos hofInj (fun _ => True) (fun x _ => hpre x)
    ($ᵗ F) htarget transcriptSqueezeMaxAttempts initCtr hi cache
    (by simpa using hbound) (le_of_lt hhi) hfresh
  have hlt := tailBound_lt_squeeze modLimbs.toNat hmodLo (le_of_lt hmodLt)
  have hrun_eq : (simulateQ Sha256ROSpec.randomOracle do
        let p ← romSampleFromBase modLimbs ofCanonical fallback false
          seededRngExpandDomainTag seed initCtr transcriptSqueezeMaxAttempts
        pure (p.1, ({ seed := seed, counter := p.2 } : ROSeededRNG))).run cache =
      ((fun q : (F × UInt64) × Sha256ROSpec.QueryCache =>
          ((q.1.1, ({ seed := seed, counter := q.1.2 } : ROSeededRNG)), q.2)) <$>
        (simulateQ Sha256ROSpec.randomOracle
          (romSampleFromBase modLimbs ofCanonical fallback false
            seededRngExpandDomainTag seed initCtr transcriptSqueezeMaxAttempts)).run cache) := by
    simp only [simulateQ_bind, StateT.run_bind, simulateQ_pure, StateT.run_pure, map_eq_pure_bind]
  refine ⟨hbound, hhi, fun p hp => ?_, ?_⟩
  · rw [hrun_eq, support_map, Set.mem_image] at hp
    rcases hp with ⟨⟨⟨x, ctr'⟩, qc⟩, hqmem, rfl⟩
    rcases hbase.1 ⟨⟨x, ctr'⟩, qc⟩ hqmem with ⟨used, hu, hctr, hfc⟩
    exact ⟨used, by simpa using hu, rfl, hctr, hfc⟩
  · rw [hrun_eq, Functor.map_map]
    simp only [Bool.false_eq_true, reduceIte] at htv
    have hcomp : (fun a : (F × UInt64) × Sha256ROSpec.QueryCache =>
        (Prod.fst ∘ Prod.fst) ((a.1.1, ({ seed := seed, counter := a.1.2 } : ROSeededRNG)), a.2)) =
        (Prod.fst ∘ Prod.fst) := rfl
    rw [hcomp]
    have hle : discreteETVDist
        ((Prod.fst ∘ Prod.fst) <$>
          (simulateQ Sha256ROSpec.randomOracle
            (romSampleFromBase modLimbs ofCanonical fallback false
              seededRngExpandDomainTag seed initCtr transcriptSqueezeMaxAttempts)).run cache)
        ($ᵗ F) ≤ squeezeTailBound := (htv.trans_lt hlt).le
    simpa only [Nat.cast_one, one_mul] using hle

private theorem roSeededSpec_nextVesta (seed : Digest32) (hi : Nat) (initCtr : UInt64)
    (cache : Sha256ROSpec.QueryCache)
    (hbound : initCtr.toNat + 1 * transcriptSqueezeMaxAttempts ≤ hi) (hhi : hi < UInt64.size)
    (hfresh : FreshCache seededRngExpandDomainTag seed initCtr.toNat hi cache) :
    ROSeededSpec seed hi 1 initCtr cache
      (ROSeededRNG.nextVesta ⟨seed, initCtr⟩) ($ᵗ VestaFp) :=
  roSeededSpec_nextScalar Pasta.qLimbs vestaOfCanonicalLimbs4 VestaFp.zero seed hi initCtr cache
    (Pasta.qLimbs_toNat ▸ lt_trans (by omega : 2 ^ 254 < 2 ^ 254 + 1) pasta_q_bounds.1)
    (Pasta.qLimbs_toNat ▸ pasta_q_bounds.2) vesta_accepted_inj vesta_preimage
    (card_vestaFp.trans Pasta.qLimbs_toNat.symm) hbound hhi hfresh

private theorem roSeededSpec_nextPallas (seed : Digest32) (hi : Nat) (initCtr : UInt64)
    (cache : Sha256ROSpec.QueryCache)
    (hbound : initCtr.toNat + 1 * transcriptSqueezeMaxAttempts ≤ hi) (hhi : hi < UInt64.size)
    (hfresh : FreshCache seededRngExpandDomainTag seed initCtr.toNat hi cache) :
    ROSeededSpec seed hi 1 initCtr cache
      (ROSeededRNG.nextPallas ⟨seed, initCtr⟩) ($ᵗ PallasFp) :=
  roSeededSpec_nextScalar Pasta.pLimbs pallasOfCanonicalLimbs4 PallasFp.zero seed hi initCtr cache
    (Pasta.pLimbs_toNat ▸ lt_trans (by omega : 2 ^ 254 < 2 ^ 254 + 1) pasta_p_bounds.1)
    (Pasta.pLimbs_toNat ▸ pasta_p_bounds.2) pallas_accepted_inj pallas_preimage
    (card_pallasFp.trans Pasta.pLimbs_toNat.symm) hbound hhi hfresh

private theorem roSeededSpec_nextArray {F : Type} [Fintype F] [DecidableEq F] [SampleableType F]
    (modLimbs : Limbs4) (ofCanonical : Limbs4 → F) (fallback : F)
    (seed : Digest32) (hi n : Nat) (initCtr : UInt64) (cache : Sha256ROSpec.QueryCache)
    (hmodLo : 2 ^ 254 < modLimbs.toNat) (hmodLt : modLimbs.toNat < 2 ^ 255)
    (hofInj : ∀ a b, acceptLimbs modLimbs false a = true →
      acceptLimbs modLimbs false b = true → ofCanonical a = ofCanonical b → a = b)
    (hpre : ∀ x : F, ∃ l, l.toNat < 2 ^ 255 ∧ acceptLimbs modLimbs false l = true ∧ ofCanonical l = x)
    (hcard : Fintype.card F = modLimbs.toNat)
    (hbound : initCtr.toNat + n * transcriptSqueezeMaxAttempts ≤ hi) (hhi : hi < UInt64.size)
    (hfresh : FreshCache seededRngExpandDomainTag seed initCtr.toNat hi cache) :
    ROSeededSpec seed hi n initCtr cache
      (do
        let (xs, ctr') ← romSampleArrayFromBase modLimbs ofCanonical fallback
          seededRngExpandDomainTag seed initCtr n
        pure (xs, { seed := seed, counter := ctr' }))
      (Vector.toArray <$> ($ᵗ (Vector F n))) := by
  have harr := romSampleArrayFromBase_measure_and_tvDist modLimbs ofCanonical fallback
    seededRngExpandDomainTag seed hmodLo hmodLt hofInj hpre hcard n initCtr hi cache
    hbound (le_of_lt hhi) hfresh
  have hrun_eq : (simulateQ Sha256ROSpec.randomOracle do
        let p ← romSampleArrayFromBase modLimbs ofCanonical fallback
          seededRngExpandDomainTag seed initCtr n
        pure (p.1, ({ seed := seed, counter := p.2 } : ROSeededRNG))).run cache =
      ((fun q : (Array F × UInt64) × Sha256ROSpec.QueryCache =>
          ((q.1.1, ({ seed := seed, counter := q.1.2 } : ROSeededRNG)), q.2)) <$>
        (simulateQ Sha256ROSpec.randomOracle
          (romSampleArrayFromBase modLimbs ofCanonical fallback
            seededRngExpandDomainTag seed initCtr n)).run cache) := by
    simp only [simulateQ_bind, StateT.run_bind, simulateQ_pure, StateT.run_pure, map_eq_pure_bind]
  refine ⟨hbound, hhi, fun p hp => ?_, ?_⟩
  · rw [hrun_eq, support_map, Set.mem_image] at hp
    rcases hp with ⟨⟨⟨xs, ctr'⟩, qc⟩, hqmem, rfl⟩
    rcases harr.1 ⟨⟨xs, ctr'⟩, qc⟩ hqmem with ⟨used, hu, hctr, hfc⟩
    exact ⟨used, hu, rfl, hctr, hfc⟩
  · rw [hrun_eq, Functor.map_map]
    exact harr.2

private theorem roSeededSpec_nextVestaArray (seed : Digest32) (hi n : Nat) (initCtr : UInt64)
    (cache : Sha256ROSpec.QueryCache)
    (hbound : initCtr.toNat + n * transcriptSqueezeMaxAttempts ≤ hi) (hhi : hi < UInt64.size)
    (hfresh : FreshCache seededRngExpandDomainTag seed initCtr.toNat hi cache) :
    ROSeededSpec seed hi n initCtr cache
      (ROSeededRNG.nextVestaArray ⟨seed, initCtr⟩ n)
      (Vector.toArray <$> ($ᵗ (Vector VestaFp n))) :=
  roSeededSpec_nextArray Pasta.qLimbs vestaOfCanonicalLimbs4 VestaFp.zero seed hi n initCtr cache
    (Pasta.qLimbs_toNat ▸ lt_trans (by omega : 2 ^ 254 < 2 ^ 254 + 1) pasta_q_bounds.1)
    (Pasta.qLimbs_toNat ▸ pasta_q_bounds.2) vesta_accepted_inj vesta_preimage
    (card_vestaFp.trans Pasta.qLimbs_toNat.symm) hbound hhi hfresh

private theorem roSeededSpec_nextPallasArray (seed : Digest32) (hi n : Nat) (initCtr : UInt64)
    (cache : Sha256ROSpec.QueryCache)
    (hbound : initCtr.toNat + n * transcriptSqueezeMaxAttempts ≤ hi) (hhi : hi < UInt64.size)
    (hfresh : FreshCache seededRngExpandDomainTag seed initCtr.toNat hi cache) :
    ROSeededSpec seed hi n initCtr cache
      (ROSeededRNG.nextPallasArray ⟨seed, initCtr⟩ n)
      (Vector.toArray <$> ($ᵗ (Vector PallasFp n))) :=
  roSeededSpec_nextArray Pasta.pLimbs pallasOfCanonicalLimbs4 PallasFp.zero seed hi n initCtr cache
    (Pasta.pLimbs_toNat ▸ lt_trans (by omega : 2 ^ 254 < 2 ^ 254 + 1) pasta_p_bounds.1)
    (Pasta.pLimbs_toNat ▸ pasta_p_bounds.2) pallas_accepted_inj pallas_preimage
    (card_pallasFp.trans Pasta.pLimbs_toNat.symm) hbound hhi hfresh

private def roRandSeedProg {F : Type} [Zero F]
    (nextS : ROSeededRNG → OracleComp Sha256ROSpec (F × ROSeededRNG))
    (nextA : ROSeededRNG → Nat → OracleComp Sha256ROSpec (Array F × ROSeededRNG))
    (rng : ROSeededRNG) (nAux nPub : Nat) :
    OracleComp Sha256ROSpec (RandomRelaxedSeed F × ROSeededRNG) := do
  let (W, rng) ← nextA rng nAux
  let (u, rng) ← nextS rng
  let (x, rng) ← nextA rng nPub
  let (rW, rng) ← nextS rng
  let (rE, rng) ← nextS rng
  let (rT, rng) ← nextS rng
  pure ({ W := W, u := u, x := x, rW := rW, rE := rE, rT := rT }, rng)

private def roIPAProg {F : Type} [Zero F]
    (nextS : ROSeededRNG → OracleComp Sha256ROSpec (F × ROSeededRNG))
    (nextA : ROSeededRNG → Nat → OracleComp Sha256ROSpec (Array F × ROSeededRNG))
    (rng : ROSeededRNG) (kRounds : Nat) :
    OracleComp Sha256ROSpec (IPARandomness F × ROSeededRNG) := do
  let (rL, rng) ← nextA rng kRounds
  let (rR, rng) ← nextA rng kRounds
  let (schnorrD, rng) ← nextS rng
  let (schnorrS, rng) ← nextS rng
  pure ({ rL := rL, rR := rR, schnorrD := schnorrD, schnorrS := schnorrS }, rng)

private theorem roSeededSpec_randSeed {F : Type} [SampleableType F] [Zero F]
    (seed : Digest32) (hi nAux nPub : Nat) (initCtr : UInt64) (cache : Sha256ROSpec.QueryCache)
    (nextS : ROSeededRNG → OracleComp Sha256ROSpec (F × ROSeededRNG))
    (nextA : ROSeededRNG → Nat → OracleComp Sha256ROSpec (Array F × ROSeededRNG))
    (hS : ∀ (c : UInt64) (qc : Sha256ROSpec.QueryCache),
      c.toNat + 1 * transcriptSqueezeMaxAttempts ≤ hi →
      FreshCache seededRngExpandDomainTag seed c.toNat hi qc →
      ROSeededSpec seed hi 1 c qc (nextS ⟨seed, c⟩) ($ᵗ F))
    (hA : ∀ (n : Nat) (c : UInt64) (qc : Sha256ROSpec.QueryCache),
      c.toNat + n * transcriptSqueezeMaxAttempts ≤ hi →
      FreshCache seededRngExpandDomainTag seed c.toNat hi qc →
      ROSeededSpec seed hi n c qc (nextA ⟨seed, c⟩ n) (Vector.toArray <$> ($ᵗ (Vector F n))))
    (hbound : initCtr.toNat + (nAux + nPub + 4) * transcriptSqueezeMaxAttempts ≤ hi)
    (hhi : hi < UInt64.size)
    (hfresh : FreshCache seededRngExpandDomainTag seed initCtr.toNat hi cache) :
    ROSeededSpec seed hi (nAux + nPub + 4) initCtr cache
      (roRandSeedProg nextS nextA ⟨seed, initCtr⟩ nAux nPub)
      (RandomRelaxedSeed.uniform F nAux nPub) := by
  unfold roRandSeedProg
  have hcount : nAux + nPub + 4 = nAux + (1 + (nPub + (1 + (1 + (1 + 0))))) := by omega
  rw [hcount]
  unfold RandomRelaxedSeed.uniform
  rw [show (do
      let W ← SampleableType.vector F nAux
      let u ← $ᵗ F
      let x ← SampleableType.vector F nPub
      let rW ← $ᵗ F
      let rE ← $ᵗ F
      let rT ← $ᵗ F
      pure ({ W := W.toArray, u := u, x := x.toArray, rW := rW, rE := rE, rT := rT } :
        RandomRelaxedSeed F)) =
      (Vector.toArray <$> ($ᵗ (Vector F nAux))) >>= fun W =>
      ($ᵗ F) >>= fun u =>
      (Vector.toArray <$> ($ᵗ (Vector F nPub))) >>= fun x =>
      ($ᵗ F) >>= fun rW =>
      ($ᵗ F) >>= fun rE =>
      ($ᵗ F) >>= fun rT =>
      pure ({ W := W, u := u, x := x, rW := rW, rE := rE, rT := rT } :
        RandomRelaxedSeed F) by simp [bind_map_left]; rfl]
  have hlin : initCtr.toNat +
      (nAux * transcriptSqueezeMaxAttempts + (1 + (nPub + (1 + (1 + (1 + 0))))) * transcriptSqueezeMaxAttempts) ≤ hi := by
    have : nAux + (1 + (nPub + (1 + (1 + (1 + 0))))) = nAux + nPub + 4 := by omega
    rw [← Nat.add_mul, this]
    exact hbound
  refine @roSeededSpec_bind _ _ seed hi nAux (1 + (nPub + (1 + (1 + (1 + 0)))))
    initCtr cache _ _ _ _ (hcount ▸ hbound)
    (hA nAux initCtr cache (by simp only [Nat.add_mul] at hlin; omega) hfresh) ?_
  intro W c1 qc1 hb1 hf1
  refine @roSeededSpec_bind _ _ seed hi 1 (nPub + (1 + (1 + (1 + 0))))
    c1 qc1 _ _ _ _ hb1 (hS c1 qc1 (by simp only [Nat.add_mul] at hb1; omega) hf1) ?_
  intro u c2 qc2 hb2 hf2
  refine @roSeededSpec_bind _ _ seed hi nPub (1 + (1 + (1 + 0)))
    c2 qc2 _ _ _ _ hb2 (hA nPub c2 qc2 (by simp only [Nat.add_mul] at hb2; omega) hf2) ?_
  intro x c3 qc3 hb3 hf3
  refine @roSeededSpec_bind _ _ seed hi 1 (1 + (1 + 0))
    c3 qc3 _ _ _ _ hb3 (hS c3 qc3 (by simp only [Nat.add_mul] at hb3; omega) hf3) ?_
  intro rW c4 qc4 hb4 hf4
  refine @roSeededSpec_bind _ _ seed hi 1 (1 + 0)
    c4 qc4 _ _ _ _ hb4 (hS c4 qc4 (by simp only [Nat.add_mul] at hb4; omega) hf4) ?_
  intro rE c5 qc5 hb5 hf5
  refine @roSeededSpec_bind _ _ seed hi 1 0
    c5 qc5 _ _ _ _ hb5 (hS c5 qc5 (by omega) hf5) ?_
  intro rT c6 qc6 hb6 hf6
  exact roSeededSpec_pure seed hi c6 qc6 (by simpa using hb6) hhi hf6 _

private theorem roSeededSpec_ipa {F : Type} [SampleableType F] [Zero F]
    (seed : Digest32) (hi kRounds : Nat) (initCtr : UInt64) (cache : Sha256ROSpec.QueryCache)
    (nextS : ROSeededRNG → OracleComp Sha256ROSpec (F × ROSeededRNG))
    (nextA : ROSeededRNG → Nat → OracleComp Sha256ROSpec (Array F × ROSeededRNG))
    (hS : ∀ (c : UInt64) (qc : Sha256ROSpec.QueryCache),
      c.toNat + 1 * transcriptSqueezeMaxAttempts ≤ hi →
      FreshCache seededRngExpandDomainTag seed c.toNat hi qc →
      ROSeededSpec seed hi 1 c qc (nextS ⟨seed, c⟩) ($ᵗ F))
    (hA : ∀ (n : Nat) (c : UInt64) (qc : Sha256ROSpec.QueryCache),
      c.toNat + n * transcriptSqueezeMaxAttempts ≤ hi →
      FreshCache seededRngExpandDomainTag seed c.toNat hi qc →
      ROSeededSpec seed hi n c qc (nextA ⟨seed, c⟩ n) (Vector.toArray <$> ($ᵗ (Vector F n))))
    (hbound : initCtr.toNat + (2 * kRounds + 2) * transcriptSqueezeMaxAttempts ≤ hi)
    (hhi : hi < UInt64.size)
    (hfresh : FreshCache seededRngExpandDomainTag seed initCtr.toNat hi cache) :
    ROSeededSpec seed hi (2 * kRounds + 2) initCtr cache
      (roIPAProg nextS nextA ⟨seed, initCtr⟩ kRounds)
      (IPARandomness.uniform F kRounds) := by
  unfold roIPAProg
  have hcount : 2 * kRounds + 2 = kRounds + (kRounds + (1 + (1 + 0))) := by omega
  rw [hcount]
  unfold IPARandomness.uniform
  rw [show (do
      let rL ← SampleableType.vector F kRounds
      let rR ← SampleableType.vector F kRounds
      let schnorrD ← $ᵗ F
      let schnorrS ← $ᵗ F
      pure ({ rL := rL.toArray, rR := rR.toArray, schnorrD := schnorrD, schnorrS := schnorrS } :
        IPARandomness F)) =
      (Vector.toArray <$> ($ᵗ (Vector F kRounds))) >>= fun rL =>
      (Vector.toArray <$> ($ᵗ (Vector F kRounds))) >>= fun rR =>
      ($ᵗ F) >>= fun schnorrD =>
      ($ᵗ F) >>= fun schnorrS =>
      pure ({ rL := rL, rR := rR, schnorrD := schnorrD, schnorrS := schnorrS } :
        IPARandomness F) by simp [bind_map_left]; rfl]
  have hlin : initCtr.toNat +
      (kRounds * transcriptSqueezeMaxAttempts + (kRounds + (1 + (1 + 0))) * transcriptSqueezeMaxAttempts) ≤ hi := by
    have : kRounds + (kRounds + (1 + (1 + 0))) = 2 * kRounds + 2 := by omega
    rw [← Nat.add_mul, this]
    exact hbound
  refine @roSeededSpec_bind _ _ seed hi kRounds (kRounds + (1 + (1 + 0)))
    initCtr cache _ _ _ _ (hcount ▸ hbound)
    (hA kRounds initCtr cache (by simp only [Nat.add_mul] at hlin; omega) hfresh) ?_
  intro rL c1 qc1 hb1 hf1
  refine @roSeededSpec_bind _ _ seed hi kRounds (1 + (1 + 0))
    c1 qc1 _ _ _ _ hb1 (hA kRounds c1 qc1 (by simp only [Nat.add_mul] at hb1; omega) hf1) ?_
  intro rR c2 qc2 hb2 hf2
  refine @roSeededSpec_bind _ _ seed hi 1 (1 + 0)
    c2 qc2 _ _ _ _ hb2 (hS c2 qc2 (by simp only [Nat.add_mul] at hb2; omega) hf2) ?_
  intro schnorrD c3 qc3 hb3 hf3
  refine @roSeededSpec_bind _ _ seed hi 1 0
    c3 qc3 _ _ _ _ hb3 (hS c3 qc3 (by omega) hf3) ?_
  intro schnorrS c4 qc4 hb4 hf4
  exact roSeededSpec_pure seed hi c4 qc4 (by simpa using hb4) hhi hf4 _

/-- **`SeededRNG` state-preserving ideal-sampling refinement for `BlindingSchedule.sample` (`D20` item 2)**:
1. Instantiating `Sha256ROSpec` with `concreteSha256Impl` refines both the sampled `BlindingSchedule`
   AND the updated `SeededRNG` counter/seed state (`toSeededRNG`), enabling non-overlapping
   multi-step sequential composition;
2. From any `freshSeed` and starting counter `initCtr` with `initCtr + 6 * 1024 < 2^64`,
   `ROSeededRNG.sampleBlindingSchedule` stays within `6 * 2⁻¹⁰²⁴` TV distance of
   `BlindingSchedule.uniform` and advances `counter` within `[initCtr, initCtr + 6 * 1024]`.

The bound on `initCtr` is **strict**: the sampler increments the 64-bit counter after every
attempt, including a rejected one, so at `initCtr + 6 * 1024 = 2^64` the all-rejection run wraps
the successor counter to `0` and the monotonicity claim would be false. (The value-only lemmas
above only read counters `initCtr, …, initCtr + 1023` and may keep `≤`.) -/
theorem seededRNG_blindingSchedule_refinement (rawSeed : ByteArray)
    (hlen : seededRngSeedDomainTag.toUTF8.size + rawSeed.size < 2 ^ 61) :
    ((simulateQ concreteSha256Impl do
        let rng ← ROSeededRNG.ofSeed rawSeed
        let (b, rng') ← rng.sampleBlindingSchedule
        pure (b, rng'.toSeededRNG)) : BlindingSchedule × SeededRNG) =
      BlindingSchedule.sample (SeededRNG.ofSeed rawSeed) ∧
    ∀ (freshSeed : Digest32) (initCtr : UInt64),
      initCtr.toNat + 6 * transcriptSqueezeMaxAttempts < UInt64.size →
      (∀ p ∈ support ((simulateQ Sha256ROSpec.randomOracle
          (ROSeededRNG.sampleBlindingSchedule ⟨freshSeed, initCtr⟩)).run' ∅),
        p.2.seed = freshSeed ∧
        initCtr.toNat ≤ p.2.counter.toNat ∧
        p.2.counter.toNat ≤ initCtr.toNat + 6 * transcriptSqueezeMaxAttempts) ∧
      discreteETVDist
        (Prod.fst <$> (simulateQ Sha256ROSpec.randomOracle
          (ROSeededRNG.sampleBlindingSchedule ⟨freshSeed, initCtr⟩)).run' ∅)
        BlindingSchedule.uniform ≤ 6 * squeezeTailBound := by
  have _ := hlen
  constructor
  · change (Id.run (simulateQ concreteSha256Impl _)) = _
    simp only [simulateQ_bind, simulateQ_pure, Id.run_bind, Id.run_pure]
    have h0 : ∀ (rng : ROSeededRNG),
        let res := (simulateQ concreteSha256Impl rng.sampleBlindingSchedule).run
        (res.1, res.2.toSeededRNG) = BlindingSchedule.sample rng.toSeededRNG := by
      intro rng
      unfold ROSeededRNG.sampleBlindingSchedule BlindingSchedule.sample
      simp only [simulateQ_bind, simulateQ_pure, Id.run_bind, Id.run_pure]
      set p1 := (simulateQ concreteSha256Impl rng.nextVesta).run
      have h1 := simulateQ_concreteSha256_nextVesta rng
      set p2 := (simulateQ concreteSha256Impl p1.2.nextVesta).run
      have h2 := simulateQ_concreteSha256_nextVesta p1.2
      set p3 := (simulateQ concreteSha256Impl p2.2.nextPallas).run
      have h3 := simulateQ_concreteSha256_nextPallas p2.2
      set p4 := (simulateQ concreteSha256Impl p3.2.nextPallas).run
      have h4 := simulateQ_concreteSha256_nextPallas p3.2
      set p5 := (simulateQ concreteSha256Impl p4.2.nextVesta).run
      have h5 := simulateQ_concreteSha256_nextVesta p4.2
      set p6 := (simulateQ concreteSha256Impl p5.2.nextPallas).run
      have h6 := simulateQ_concreteSha256_nextPallas p5.2
      rw [h1.1] at h2
      rw [h2.1] at h3
      rw [h3.1] at h4
      rw [h4.1] at h5
      rw [h5.1] at h6
      dsimp only [p1, p2, p3, p4, p5, p6] at h2 h3 h4 h5 h6 ⊢
      simp only [h6.1, h6.2, h5.2, h4.2, h3.2, h2.2, h1.2]
    have hr := h0 (simulateQ concreteSha256Impl (ROSeededRNG.ofSeed rawSeed)).run
    rw [simulateQ_concreteSha256_ofSeed rawSeed] at hr
    exact hr
  · intro freshSeed initCtr hnoWrap
    let hi := initCtr.toNat + 6 * transcriptSqueezeMaxAttempts
    have hhi : hi < UInt64.size := hnoWrap
    have hspec : ROSeededSpec freshSeed hi 6 initCtr ∅
        (ROSeededRNG.sampleBlindingSchedule ⟨freshSeed, initCtr⟩) BlindingSchedule.uniform := by
      unfold ROSeededRNG.sampleBlindingSchedule BlindingSchedule.uniform
      change ROSeededSpec freshSeed hi (1 + (1 + (1 + (1 + (1 + (1 + 0)))))) initCtr ∅ _ _
      refine @roSeededSpec_bind _ _ freshSeed hi 1 (1 + (1 + (1 + (1 + (1 + 0)))))
        initCtr ∅ _ _ _ _ (by omega)
        (roSeededSpec_nextVesta freshSeed hi initCtr ∅ (by omega) hhi (freshCache_empty _ _ _ _)) ?_
      intro rW1 c1 qc1 hb1 hf1
      refine @roSeededSpec_bind _ _ freshSeed hi 1 (1 + (1 + (1 + (1 + 0))))
        c1 qc1 _ _ _ _ hb1 (roSeededSpec_nextVesta freshSeed hi c1 qc1 (by omega) hhi hf1) ?_
      intro rT1 c2 qc2 hb2 hf2
      refine @roSeededSpec_bind _ _ freshSeed hi 1 (1 + (1 + (1 + 0)))
        c2 qc2 _ _ _ _ hb2 (roSeededSpec_nextPallas freshSeed hi c2 qc2 (by omega) hhi hf2) ?_
      intro rW2 c3 qc3 hb3 hf3
      refine @roSeededSpec_bind _ _ freshSeed hi 1 (1 + (1 + 0))
        c3 qc3 _ _ _ _ hb3 (roSeededSpec_nextPallas freshSeed hi c3 qc3 (by omega) hhi hf3) ?_
      intro rT2 c4 qc4 hb4 hf4
      refine @roSeededSpec_bind _ _ freshSeed hi 1 (1 + 0)
        c4 qc4 _ _ _ _ hb4 (roSeededSpec_nextVesta freshSeed hi c4 qc4 (by omega) hhi hf4) ?_
      intro rNext1 c5 qc5 hb5 hf5
      refine @roSeededSpec_bind _ _ freshSeed hi 1 0
        c5 qc5 _ _ _ _ hb5 (roSeededSpec_nextPallas freshSeed hi c5 qc5 (by omega) hhi hf5) ?_
      intro rNext2 c6 qc6 hb6 hf6
      exact roSeededSpec_pure freshSeed hi c6 qc6 (by simpa using hb6) hhi hf6 _
    refine ⟨fun p hp => ?_, ?_⟩
    · rw [StateT.run', support_map, Set.mem_image] at hp
      rcases hp with ⟨q, hqmem, rfl⟩
      rcases hspec.2.2.1 q hqmem with ⟨used, hu, hs, hctr, _⟩
      have hctr_nat : q.1.2.counter.toNat = initCtr.toNat + used := by
        rw [hctr, UInt64.toNat_add, UInt64.toNat_ofNat',
          Nat.mod_eq_of_lt (by omega : used < UInt64.size),
          Nat.mod_eq_of_lt (by omega : initCtr.toNat + used < UInt64.size)]
      exact ⟨hs, by omega, by omega⟩
    · rw [fst_map_run'_eq]
      simpa using hspec.2.2.2

private theorem roSeededRNG_sampleCompressRandomness_eq (rng : ROSeededRNG)
    (shapePrim : R1CSShape VestaFp) (shapeSec : R1CSShape PallasFp) :
    rng.sampleCompressRandomness shapePrim shapeSec =
      (do
        let (rTnifsU2, rng) ← rng.nextPallas
        let (randPrim, rng) ← roRandSeedProg ROSeededRNG.nextVesta ROSeededRNG.nextVestaArray
          rng shapePrim.numAux shapePrim.numPub
        let (randSec, rng) ← roRandSeedProg ROSeededRNG.nextPallas ROSeededRNG.nextPallasArray
          rng shapeSec.numAux shapeSec.numPub
        let (ipaPrim, rng) ← roIPAProg ROSeededRNG.nextVesta ROSeededRNG.nextVestaArray
          rng shapePrim.numRoundsK
        let (ipaSec, rng) ← roIPAProg ROSeededRNG.nextPallas ROSeededRNG.nextPallasArray
          rng shapeSec.numRoundsK
        pure (
          { rTnifsU2 := rTnifsU2
            randPrim := randPrim
            randSec := randSec
            ipaPrim := ipaPrim
            ipaSec := ipaSec }, rng)) := by
  unfold ROSeededRNG.sampleCompressRandomness roRandSeedProg roIPAProg
  simp only [bind_assoc, pure_bind]

private theorem concrete_randSeed_eq {F : Type} [Zero F]
    (nextS : ROSeededRNG → OracleComp Sha256ROSpec (F × ROSeededRNG))
    (nextA : ROSeededRNG → Nat → OracleComp Sha256ROSpec (Array F × ROSeededRNG))
    (nextSId : SeededRNG → F × SeededRNG)
    (nextAId : SeededRNG → Nat → Array F × SeededRNG)
    (hS : ∀ r : ROSeededRNG,
      (simulateQ concreteSha256Impl (nextS r)).run.2.toSeededRNG = (nextSId r.toSeededRNG).2 ∧
      (simulateQ concreteSha256Impl (nextS r)).run.1 = (nextSId r.toSeededRNG).1)
    (hA : ∀ (r : ROSeededRNG) (n : Nat),
      (simulateQ concreteSha256Impl (nextA r n)).run.2.toSeededRNG = (nextAId r.toSeededRNG n).2 ∧
      (simulateQ concreteSha256Impl (nextA r n)).run.1 = (nextAId r.toSeededRNG n).1)
    (rng : ROSeededRNG) (nAux nPub : Nat) :
    let res := (simulateQ concreteSha256Impl (roRandSeedProg nextS nextA rng nAux nPub)).run
    let q1 := nextAId rng.toSeededRNG nAux
    let q2 := nextSId q1.2
    let q3 := nextAId q2.2 nPub
    let q4 := nextSId q3.2
    let q5 := nextSId q4.2
    let q6 := nextSId q5.2
    res.2.toSeededRNG = q6.2 ∧
      res.1 = { W := q1.1, u := q2.1, x := q3.1, rW := q4.1, rE := q5.1, rT := q6.1 } := by
  unfold roRandSeedProg
  simp only [simulateQ_bind, simulateQ_pure, Id.run_bind, Id.run_pure]
  set p1 := (simulateQ concreteSha256Impl (nextA rng nAux)).run
  have h1 := hA rng nAux
  set p2 := (simulateQ concreteSha256Impl (nextS p1.2)).run
  have h2 := hS p1.2
  set p3 := (simulateQ concreteSha256Impl (nextA p2.2 nPub)).run
  have h3 := hA p2.2 nPub
  set p4 := (simulateQ concreteSha256Impl (nextS p3.2)).run
  have h4 := hS p3.2
  set p5 := (simulateQ concreteSha256Impl (nextS p4.2)).run
  have h5 := hS p4.2
  set p6 := (simulateQ concreteSha256Impl (nextS p5.2)).run
  have h6 := hS p5.2
  rw [h1.1] at h2
  rw [h2.1] at h3
  rw [h3.1] at h4
  rw [h4.1] at h5
  rw [h5.1] at h6
  dsimp only [p1, p2, p3, p4, p5, p6] at h2 h3 h4 h5 h6 ⊢
  simp only [h6.1, h6.2, h5.2, h4.2, h3.2, h2.2, h1.2, and_self]

private theorem concrete_ipa_eq {F : Type} [Zero F]
    (nextS : ROSeededRNG → OracleComp Sha256ROSpec (F × ROSeededRNG))
    (nextA : ROSeededRNG → Nat → OracleComp Sha256ROSpec (Array F × ROSeededRNG))
    (nextSId : SeededRNG → F × SeededRNG)
    (nextAId : SeededRNG → Nat → Array F × SeededRNG)
    (hS : ∀ r : ROSeededRNG,
      (simulateQ concreteSha256Impl (nextS r)).run.2.toSeededRNG = (nextSId r.toSeededRNG).2 ∧
      (simulateQ concreteSha256Impl (nextS r)).run.1 = (nextSId r.toSeededRNG).1)
    (hA : ∀ (r : ROSeededRNG) (n : Nat),
      (simulateQ concreteSha256Impl (nextA r n)).run.2.toSeededRNG = (nextAId r.toSeededRNG n).2 ∧
      (simulateQ concreteSha256Impl (nextA r n)).run.1 = (nextAId r.toSeededRNG n).1)
    (rng : ROSeededRNG) (kRounds : Nat) :
    let res := (simulateQ concreteSha256Impl (roIPAProg nextS nextA rng kRounds)).run
    let q1 := nextAId rng.toSeededRNG kRounds
    let q2 := nextAId q1.2 kRounds
    let q3 := nextSId q2.2
    let q4 := nextSId q3.2
    res.2.toSeededRNG = q4.2 ∧
      res.1 = { rL := q1.1, rR := q2.1, schnorrD := q3.1, schnorrS := q4.1 } := by
  unfold roIPAProg
  simp only [simulateQ_bind, simulateQ_pure, Id.run_bind, Id.run_pure]
  set p1 := (simulateQ concreteSha256Impl (nextA rng kRounds)).run
  have h1 := hA rng kRounds
  set p2 := (simulateQ concreteSha256Impl (nextA p1.2 kRounds)).run
  have h2 := hA p1.2 kRounds
  set p3 := (simulateQ concreteSha256Impl (nextS p2.2)).run
  have h3 := hS p2.2
  set p4 := (simulateQ concreteSha256Impl (nextS p3.2)).run
  have h4 := hS p3.2
  rw [h1.1] at h2
  rw [h2.1] at h3
  rw [h3.1] at h4
  dsimp only [p1, p2, p3, p4] at h2 h3 h4 ⊢
  simp only [h4.1, h4.2, h3.2, h2.2, h1.2, and_self]

private theorem simulateQ_concreteSha256_randVesta (rng : ROSeededRNG) (nAux nPub : Nat) :
    let res := (simulateQ concreteSha256Impl
      (roRandSeedProg ROSeededRNG.nextVesta ROSeededRNG.nextVestaArray rng nAux nPub)).run
    res.2.toSeededRNG = (RandomRelaxedSeed.sampleVesta rng.toSeededRNG nAux nPub).2 ∧
    res.1 = (RandomRelaxedSeed.sampleVesta rng.toSeededRNG nAux nPub).1 := by
  have h := concrete_randSeed_eq ROSeededRNG.nextVesta ROSeededRNG.nextVestaArray
    SeededRNG.nextVesta SeededRNG.nextVestaArray
    simulateQ_concreteSha256_nextVesta simulateQ_concreteSha256_nextVestaArray rng nAux nPub
  unfold RandomRelaxedSeed.sampleVesta
  exact ⟨h.1, h.2⟩

private theorem simulateQ_concreteSha256_randPallas (rng : ROSeededRNG) (nAux nPub : Nat) :
    let res := (simulateQ concreteSha256Impl
      (roRandSeedProg ROSeededRNG.nextPallas ROSeededRNG.nextPallasArray rng nAux nPub)).run
    res.2.toSeededRNG = (RandomRelaxedSeed.samplePallas rng.toSeededRNG nAux nPub).2 ∧
    res.1 = (RandomRelaxedSeed.samplePallas rng.toSeededRNG nAux nPub).1 := by
  have h := concrete_randSeed_eq ROSeededRNG.nextPallas ROSeededRNG.nextPallasArray
    SeededRNG.nextPallas SeededRNG.nextPallasArray
    simulateQ_concreteSha256_nextPallas simulateQ_concreteSha256_nextPallasArray rng nAux nPub
  unfold RandomRelaxedSeed.samplePallas
  exact ⟨h.1, h.2⟩

private theorem simulateQ_concreteSha256_ipaVesta (rng : ROSeededRNG) (kRounds : Nat) :
    let res := (simulateQ concreteSha256Impl
      (roIPAProg ROSeededRNG.nextVesta ROSeededRNG.nextVestaArray rng kRounds)).run
    res.2.toSeededRNG = (IPARandomness.sampleVesta rng.toSeededRNG kRounds).2 ∧
    res.1 = (IPARandomness.sampleVesta rng.toSeededRNG kRounds).1 := by
  have h := concrete_ipa_eq ROSeededRNG.nextVesta ROSeededRNG.nextVestaArray
    SeededRNG.nextVesta SeededRNG.nextVestaArray
    simulateQ_concreteSha256_nextVesta simulateQ_concreteSha256_nextVestaArray rng kRounds
  unfold IPARandomness.sampleVesta
  exact ⟨h.1, h.2⟩

private theorem simulateQ_concreteSha256_ipaPallas (rng : ROSeededRNG) (kRounds : Nat) :
    let res := (simulateQ concreteSha256Impl
      (roIPAProg ROSeededRNG.nextPallas ROSeededRNG.nextPallasArray rng kRounds)).run
    res.2.toSeededRNG = (IPARandomness.samplePallas rng.toSeededRNG kRounds).2 ∧
    res.1 = (IPARandomness.samplePallas rng.toSeededRNG kRounds).1 := by
  have h := concrete_ipa_eq ROSeededRNG.nextPallas ROSeededRNG.nextPallasArray
    SeededRNG.nextPallas SeededRNG.nextPallasArray
    simulateQ_concreteSha256_nextPallas simulateQ_concreteSha256_nextPallasArray rng kRounds
  unfold IPARandomness.samplePallas
  exact ⟨h.1, h.2⟩

/-- **`SeededRNG` state-preserving ideal-sampling refinement for `CompressRandomness.sample` (`D20` item 2)**:
refines both the sampled `CompressRandomness` AND the successor `SeededRNG` state under
`concreteSha256Impl`, and bounds the SHA-256 ROM TV distance from `CompressRandomness.uniform`
from any `initCtr` with `initCtr + compressRandomnessScalarCount * 1024 < 2^64` (strict, so that
the successor counter cannot wrap; see `seededRNG_blindingSchedule_refinement`). -/
theorem seededRNG_compressRandomness_refinement (rawSeed : ByteArray)
    (shapePrim : R1CSShape VestaFp) (shapeSec : R1CSShape PallasFp)
    (hlen : seededRngSeedDomainTag.toUTF8.size + rawSeed.size < 2 ^ 61) :
    ((simulateQ concreteSha256Impl do
        let rng ← ROSeededRNG.ofSeed rawSeed
        let (cr, rng') ← rng.sampleCompressRandomness shapePrim shapeSec
        pure (cr, rng'.toSeededRNG)) : CompressRandomness × SeededRNG) =
      CompressRandomness.sample (SeededRNG.ofSeed rawSeed) shapePrim shapeSec ∧
    ∀ (freshSeed : Digest32) (initCtr : UInt64),
      initCtr.toNat + compressRandomnessScalarCount shapePrim shapeSec *
        transcriptSqueezeMaxAttempts < UInt64.size →
      (∀ p ∈ support ((simulateQ Sha256ROSpec.randomOracle
          (ROSeededRNG.sampleCompressRandomness ⟨freshSeed, initCtr⟩ shapePrim shapeSec)).run' ∅),
        p.2.seed = freshSeed ∧
        initCtr.toNat ≤ p.2.counter.toNat ∧
        p.2.counter.toNat ≤ initCtr.toNat +
          compressRandomnessScalarCount shapePrim shapeSec * transcriptSqueezeMaxAttempts) ∧
      discreteETVDist
        (Prod.fst <$> (simulateQ Sha256ROSpec.randomOracle
          (ROSeededRNG.sampleCompressRandomness ⟨freshSeed, initCtr⟩ shapePrim shapeSec)).run' ∅)
        (CompressRandomness.uniform shapePrim shapeSec) ≤
          (compressRandomnessScalarCount shapePrim shapeSec : ℝ≥0∞) * squeezeTailBound := by
  have _ := hlen
  constructor
  · change (Id.run (simulateQ concreteSha256Impl _)) = _
    simp only [simulateQ_bind, simulateQ_pure, Id.run_bind, Id.run_pure]
    have h0 : ∀ (rng : ROSeededRNG),
        let res := (simulateQ concreteSha256Impl (rng.sampleCompressRandomness shapePrim shapeSec)).run
        (res.1, res.2.toSeededRNG) = CompressRandomness.sample rng.toSeededRNG shapePrim shapeSec := by
      intro rng
      rw [roSeededRNG_sampleCompressRandomness_eq]
      unfold CompressRandomness.sample
      simp only [simulateQ_bind, simulateQ_pure, Id.run_bind, Id.run_pure]
      set p1 := (simulateQ concreteSha256Impl rng.nextPallas).run
      have h1 := simulateQ_concreteSha256_nextPallas rng
      set p2 := (simulateQ concreteSha256Impl
        (roRandSeedProg ROSeededRNG.nextVesta ROSeededRNG.nextVestaArray
          p1.2 shapePrim.numAux shapePrim.numPub)).run
      have h2 := simulateQ_concreteSha256_randVesta p1.2 shapePrim.numAux shapePrim.numPub
      set p3 := (simulateQ concreteSha256Impl
        (roRandSeedProg ROSeededRNG.nextPallas ROSeededRNG.nextPallasArray
          p2.2 shapeSec.numAux shapeSec.numPub)).run
      have h3 := simulateQ_concreteSha256_randPallas p2.2 shapeSec.numAux shapeSec.numPub
      set p4 := (simulateQ concreteSha256Impl
        (roIPAProg ROSeededRNG.nextVesta ROSeededRNG.nextVestaArray
          p3.2 shapePrim.numRoundsK)).run
      have h4 := simulateQ_concreteSha256_ipaVesta p3.2 shapePrim.numRoundsK
      set p5 := (simulateQ concreteSha256Impl
        (roIPAProg ROSeededRNG.nextPallas ROSeededRNG.nextPallasArray
          p4.2 shapeSec.numRoundsK)).run
      have h5 := simulateQ_concreteSha256_ipaPallas p4.2 shapeSec.numRoundsK
      rw [h1.1] at h2
      rw [h2.1] at h3
      rw [h3.1] at h4
      rw [h4.1] at h5
      dsimp only [p1, p2, p3, p4, p5] at h2 h3 h4 h5 ⊢
      simp only [h5.1, h5.2, h4.2, h3.2, h2.2, h1.2]
    have hr := h0 (simulateQ concreteSha256Impl (ROSeededRNG.ofSeed rawSeed)).run
    rw [simulateQ_concreteSha256_ofSeed rawSeed] at hr
    exact hr
  · intro freshSeed initCtr hnoWrap
    let hi := initCtr.toNat + compressRandomnessScalarCount shapePrim shapeSec * transcriptSqueezeMaxAttempts
    have hhi : hi < UInt64.size := hnoWrap
    let n1 := shapePrim.numAux + shapePrim.numPub + 4
    let n2 := shapeSec.numAux + shapeSec.numPub + 4
    let n3 := 2 * shapePrim.numRoundsK + 2
    let n4 := 2 * shapeSec.numRoundsK + 2
    have hcount : compressRandomnessScalarCount shapePrim shapeSec =
        1 + (n1 + (n2 + (n3 + (n4 + 0)))) := by
      unfold compressRandomnessScalarCount
      dsimp only [n1, n2, n3, n4]
      omega
    have hbound : initCtr.toNat + (1 + (n1 + (n2 + (n3 + (n4 + 0))))) * transcriptSqueezeMaxAttempts ≤ hi := by
      rw [← hcount]
    have hspec : ROSeededSpec freshSeed hi (compressRandomnessScalarCount shapePrim shapeSec) initCtr ∅
        (ROSeededRNG.sampleCompressRandomness ⟨freshSeed, initCtr⟩ shapePrim shapeSec)
        (CompressRandomness.uniform shapePrim shapeSec) := by
      rw [roSeededRNG_sampleCompressRandomness_eq, hcount]
      unfold CompressRandomness.uniform
      refine @roSeededSpec_bind _ _ freshSeed hi 1 (n1 + (n2 + (n3 + (n4 + 0))))
        initCtr ∅ _ _ _ _ hbound
        (roSeededSpec_nextPallas freshSeed hi initCtr ∅ (by
          have hlin : initCtr.toNat + (1 * transcriptSqueezeMaxAttempts +
              (n1 + (n2 + (n3 + (n4 + 0)))) * transcriptSqueezeMaxAttempts) ≤ hi := by
            rw [← Nat.add_mul]; exact hbound
          omega) hhi (freshCache_empty _ _ _ _)) ?_
      intro rTnifsU2 c1 qc1 hb1 hf1
      refine @roSeededSpec_bind _ _ freshSeed hi n1 (n2 + (n3 + (n4 + 0)))
        c1 qc1 _ _ _ _ hb1
        (roSeededSpec_randSeed freshSeed hi shapePrim.numAux shapePrim.numPub c1 qc1
          ROSeededRNG.nextVesta ROSeededRNG.nextVestaArray
          (fun c qc hb hf => roSeededSpec_nextVesta freshSeed hi c qc hb hhi hf)
          (fun n c qc hb hf => roSeededSpec_nextVestaArray freshSeed hi n c qc hb hhi hf)
          (by
            have hlin : c1.toNat + (n1 * transcriptSqueezeMaxAttempts +
                (n2 + (n3 + (n4 + 0))) * transcriptSqueezeMaxAttempts) ≤ hi := by
              rw [← Nat.add_mul]; exact hb1
            dsimp only [n1] at hlin; omega)
          hhi hf1) ?_
      intro randPrim c2 qc2 hb2 hf2
      refine @roSeededSpec_bind _ _ freshSeed hi n2 (n3 + (n4 + 0))
        c2 qc2 _ _ _ _ hb2
        (roSeededSpec_randSeed freshSeed hi shapeSec.numAux shapeSec.numPub c2 qc2
          ROSeededRNG.nextPallas ROSeededRNG.nextPallasArray
          (fun c qc hb hf => roSeededSpec_nextPallas freshSeed hi c qc hb hhi hf)
          (fun n c qc hb hf => roSeededSpec_nextPallasArray freshSeed hi n c qc hb hhi hf)
          (by
            have hlin : c2.toNat + (n2 * transcriptSqueezeMaxAttempts +
                (n3 + (n4 + 0)) * transcriptSqueezeMaxAttempts) ≤ hi := by
              rw [← Nat.add_mul]; exact hb2
            dsimp only [n2] at hlin; omega)
          hhi hf2) ?_
      intro randSec c3 qc3 hb3 hf3
      refine @roSeededSpec_bind _ _ freshSeed hi n3 (n4 + 0)
        c3 qc3 _ _ _ _ hb3
        (roSeededSpec_ipa freshSeed hi shapePrim.numRoundsK c3 qc3
          ROSeededRNG.nextVesta ROSeededRNG.nextVestaArray
          (fun c qc hb hf => roSeededSpec_nextVesta freshSeed hi c qc hb hhi hf)
          (fun n c qc hb hf => roSeededSpec_nextVestaArray freshSeed hi n c qc hb hhi hf)
          (by
            have hlin : c3.toNat + (n3 * transcriptSqueezeMaxAttempts +
                (n4 + 0) * transcriptSqueezeMaxAttempts) ≤ hi := by
              rw [← Nat.add_mul]; exact hb3
            dsimp only [n3] at hlin; omega)
          hhi hf3) ?_
      intro ipaPrim c4 qc4 hb4 hf4
      refine @roSeededSpec_bind _ _ freshSeed hi n4 0
        c4 qc4 _ _ _ _ hb4
        (roSeededSpec_ipa freshSeed hi shapeSec.numRoundsK c4 qc4
          ROSeededRNG.nextPallas ROSeededRNG.nextPallasArray
          (fun c qc hb hf => roSeededSpec_nextPallas freshSeed hi c qc hb hhi hf)
          (fun n c qc hb hf => roSeededSpec_nextPallasArray freshSeed hi n c qc hb hhi hf)
          (by
            have hlin : c4.toNat + (n4 * transcriptSqueezeMaxAttempts +
                0 * transcriptSqueezeMaxAttempts) ≤ hi := by
              rw [← Nat.add_mul]; exact hb4
            dsimp only [n4] at hlin; omega)
          hhi hf4) ?_
      intro ipaSec c5 qc5 hb5 hf5
      exact roSeededSpec_pure freshSeed hi c5 qc5 (by simpa using hb5) hhi hf5 _
    refine ⟨fun p hp => ?_, ?_⟩
    · rw [StateT.run', support_map, Set.mem_image] at hp
      rcases hp with ⟨q, hqmem, rfl⟩
      rcases hspec.2.2.1 q hqmem with ⟨used, hu, hs, hctr, _⟩
      have hctr_nat : q.1.2.counter.toNat = initCtr.toNat + used := by
        rw [hctr, UInt64.toNat_add, UInt64.toNat_ofNat',
          Nat.mod_eq_of_lt (by omega : used < UInt64.size),
          Nat.mod_eq_of_lt (by omega : initCtr.toNat + used < UInt64.size)]
      exact ⟨hs, by omega, by omega⟩
    · rw [fst_map_run'_eq]
      simpa using hspec.2.2.2

private theorem except_throw_bind {ε α β : Type} (e : ε) (k : α → Except ε β) :
    ((throw e : Except ε α) >>= k) = .error e := rfl

private theorem except_pure_bind {ε α β : Type} (a : α) (k : α → Except ε β) :
    ((pure a : Except ε α) >>= k) = k a := rfl

private theorem except_ok_bind {ε α β : Type} (a : α) (k : α → Except ε β) :
    ((Except.ok a : Except ε α) >>= k) = k a := rfl

private theorem except_error_bind {ε α β : Type} (e : ε) (k : α → Except ε β) :
    ((Except.error e : Except ε α) >>= k) = .error e := rfl

private theorem except_isOk_error {ε α : Type} (e : ε) :
    (Except.error e : Except ε α).isOk = false := rfl

private theorem except_isOk_ok {ε α : Type} (a : α) :
    (Except.ok a : Except ε α).isOk = true := rfl

private theorem except_toOption_error {ε α : Type} (e : ε) :
    (Except.error e : Except ε α).toOption = none := rfl

private theorem except_toOption_ok {ε α : Type} (a : α) :
    (Except.ok a : Except ε α).toOption = some a := rfl

private theorem except_throw {ε α : Type} (e : ε) :
    (throw e : Except ε α) = .error e := rfl

private theorem except_pure {ε α : Type} (a : α) :
    (pure a : Except ε α) = .ok a := rfl

private theorem except_bind_isOk_false {ε α β : Type} (m : Except ε α) (k : α → Except ε β)
    (hk : ∀ a, (k a).isOk = false) : (m >>= k).isOk = false := by
  cases m with
  | error _ => rfl
  | ok a => exact hk a

private theorem id_pure_eq {α : Type} (x : α) :
    (pure x : Id α) = x := rfl

private theorem id_bind_eq {α β : Type} (x : Id α) (f : α → Id β) :
    (x >>= f : Id β) = f x.run := rfl

private theorem id_bind_val {α β : Type} (x : α) (f : α → Id β) :
    ((x : Id α) >>= f : Id β) = f x := rfl

private theorem except_bind_left_isOk_false {ε α β : Type} (m : Except ε α) (k : α → Except ε β)
    (hm : m.isOk = false) : (m >>= k).isOk = false := by
  cases m with
  | error _ => rfl
  | ok _ => simp [except_isOk_ok] at hm

private theorem except_bind_assoc {ε α β γ : Type} (m : Except ε α) (f : α → Except ε β)
    (g : β → Except ε γ) : (m >>= f) >>= g = m >>= (fun a => f a >>= g) := by
  cases m <;> rfl

private theorem checkArrayLen_ok {F : Type} (fn name : String) (a : Array F) (n : Nat)
    (h : a.size = n) : Sumcheck.checkArrayLen fn name a n = .ok () := by
  unfold Sumcheck.checkArrayLen
  simp [h]

private def ROMatchesByte (rtr : ROTranscript) (btr : ByteTranscript) : Prop :=
  btr.state = Sha256.updateBytes Sha256.init rtr.buf

private theorem roMatchesByte_init (d : String) :
    ROMatchesByte (ROTranscript.init d) (ByteTranscript.init d) := by
  unfold ROMatchesByte ROTranscript.init ByteTranscript.init
  exact absorbFramedHeader_eq_updateBytes Sha256.init transcriptTagInit d

private theorem roMatchesByte_absorbItem {rtr : ROTranscript} {btr : ByteTranscript}
    (h : ROMatchesByte rtr btr) (item : TranscriptItem) :
    ROMatchesByte (rtr.absorbItem item) { state := item.applyState btr.state } := by
  unfold ROMatchesByte ROTranscript.absorbItem
  rw [transcriptItem_applyState_eq_updateBytes, h, sha256_updateBytes_append]

private theorem roMatchesByte_absorbU64 {rtr : ROTranscript} {btr : ByteTranscript}
    (h : ROMatchesByte rtr btr) (l : String) (x : UInt64) :
    ROMatchesByte (rtr.absorbU64 l x) (btr.absorbU64 l x) :=
  roMatchesByte_absorbItem h (.u64 l x)

private theorem roMatchesByte_absorbVesta {rtr : ROTranscript} {btr : ByteTranscript}
    (h : ROMatchesByte rtr btr) (l : String) (x : VestaFp) :
    ROMatchesByte (rtr.absorbVesta l x) (btr.absorbVesta l x) :=
  roMatchesByte_absorbItem h (.vesta l x)

private theorem roMatchesByte_absorbPallas {rtr : ROTranscript} {btr : ByteTranscript}
    (h : ROMatchesByte rtr btr) (l : String) (x : PallasFp) :
    ROMatchesByte (rtr.absorbPallas l x) (btr.absorbPallas l x) :=
  roMatchesByte_absorbItem h (.pallas l x)

private theorem roMatchesByte_absorbPallasPoint {rtr : ROTranscript} {btr : ByteTranscript}
    (h : ROMatchesByte rtr btr) (l : String) (p : BellaNova.Pallas.Affine) :
    ROMatchesByte (rtr.absorbPallasPoint l p) (btr.absorbPallasPoint l p) :=
  roMatchesByte_absorbItem h (.pallasPoint l p)

private theorem roMatchesByte_absorbVestaPoint {rtr : ROTranscript} {btr : ByteTranscript}
    (h : ROMatchesByte rtr btr) (l : String) (p : BellaNova.Vesta.Affine) :
    ROMatchesByte (rtr.absorbVestaPoint l p) (btr.absorbVestaPoint l p) :=
  roMatchesByte_absorbItem h (.vestaPoint l p)

private theorem roMatchesByte_absorbVestaArray {rtr : ROTranscript} {btr : ByteTranscript}
    (h : ROMatchesByte rtr btr) (l : String) (xs : Array VestaFp) :
    ROMatchesByte (rtr.absorbVestaArray l xs) (btr.absorbVestaArray l xs) :=
  roMatchesByte_absorbItem h (.vestaArray l xs)

private theorem roMatchesByte_absorbPallasArray {rtr : ROTranscript} {btr : ByteTranscript}
    (h : ROMatchesByte rtr btr) (l : String) (xs : Array PallasFp) :
    ROMatchesByte (rtr.absorbPallasArray l xs) (btr.absorbPallasArray l xs) :=
  roMatchesByte_absorbItem h (.pallasArray l xs)

private theorem roMatchesByte_ratchet {rtr : ROTranscript} {btr : ByteTranscript}
    (h : ROMatchesByte rtr btr) (l : String) :
    let res := (simulateQ concreteSha256Impl (rtr.ratchet l)).run
    let bres := btr.ratchet l
    res.1.toByteArray = bres.1 ∧ ROMatchesByte res.2 bres.2 := by
  unfold ROTranscript.ratchet ByteTranscript.ratchet
  simp only [simulateQ_bind, simulateQ_query, simulateQ_pure, Id.run_map, Id.run_bind, Id.run_pure,
    OracleSpec.query, concreteSha256Impl]
  dsimp only [OracleQuery.cont, OracleQuery.input, PFunctor.Obj.fst, PFunctor.Obj.snd,
    OracleQuery.mk, PFunctor.Obj.mk, id, Id.run]
  have hseed : (Digest32.ofByteArray
        (Sha256.hash (rtr.buf ++ encodeFramedHeaderBytes transcriptTagRatchet l))).toByteArray =
      Sha256.finalize (absorbFramedHeader btr.state transcriptTagRatchet l) := by
    rw [digest32_ofByteArray_toByteArray _ (sha256_hash_size _),
      absorbFramedHeader_eq_updateBytes, h, sha256_updateBytes_append]
    rfl
  constructor
  · exact hseed
  · unfold ROMatchesByte expandSeedBase Sha256.updateString
    dsimp only
    rw [hseed, sha256_updateBytes_append]

private theorem roMatchesByte_squeezeWith {F : Type}
    (modLimbs : Limbs4) (ofCanonical : Limbs4 → F) (fallback : F) (nonZero : Bool)
    {rtr : ROTranscript} {btr : ByteTranscript} (h : ROMatchesByte rtr btr) (l : String) :
    let res := (simulateQ concreteSha256Impl
      (ROTranscript.squeezeWith modLimbs ofCanonical fallback nonZero rtr l)).run
    let bres := ByteTranscript.squeezeWith modLimbs ofCanonical fallback nonZero btr l
    res.1 = bres.1 ∧ ROMatchesByte res.2 bres.2 := by
  unfold ROTranscript.squeezeWith ByteTranscript.squeezeWith
  simp only [simulateQ_bind, simulateQ_pure, Id.run_bind, Id.run_pure]
  have hr := roMatchesByte_ratchet h l
  dsimp only at hr ⊢
  rw [simulateQ_concreteSha256_romSampleFromBase]
  rw [hr.1]
  exact ⟨rfl, hr.2⟩

private theorem roMatchesByte_squeezeArrayWith {F : Type}
    (modLimbs : Limbs4) (ofCanonical : Limbs4 → F) (fallback : F)
    {rtr : ROTranscript} {btr : ByteTranscript} (h : ROMatchesByte rtr btr) (l : String) (n : Nat) :
    let res := (simulateQ concreteSha256Impl
      (ROTranscript.squeezeArrayWith modLimbs ofCanonical fallback rtr l n)).run
    let bres := ByteTranscript.squeezeArrayWith modLimbs ofCanonical fallback btr l n
    res.1 = bres.1 ∧ ROMatchesByte res.2 bres.2 := by
  unfold ROTranscript.squeezeArrayWith ByteTranscript.squeezeArrayWith
  simp only [simulateQ_bind, simulateQ_pure, Id.run_bind, Id.run_pure]
  have hr := roMatchesByte_ratchet h l
  dsimp only at hr ⊢
  rw [simulateQ_concreteSha256_romSampleArrayFromBase]
  rw [hr.1]
  exact ⟨rfl, hr.2⟩

private structure ROOpsMatchesByte {Scalar Affine : Type} [PrimeField Scalar] [TranscriptField Scalar]
    (trOps : ROTranscriptOps Scalar Affine)
    (absorbPt : ByteTranscript → String → Affine → ByteTranscript)
    (squeezeArr : ByteTranscript → String → Nat → Array Scalar × ByteTranscript) : Prop where
  absorbScalar : ∀ {rtr btr}, ROMatchesByte rtr btr →
    ∀ l x, ROMatchesByte (trOps.absorbScalar rtr l x) (TranscriptField.absorb btr l x)
  absorbScalarArray : ∀ {rtr btr}, ROMatchesByte rtr btr →
    ∀ l xs, ROMatchesByte (trOps.absorbScalarArray rtr l xs) (TranscriptField.absorbArray btr l xs)
  absorbPoint : ∀ {rtr btr}, ROMatchesByte rtr btr →
    ∀ l p, ROMatchesByte (trOps.absorbPoint rtr l p) (absorbPt btr l p)
  squeeze : ∀ {rtr btr}, ROMatchesByte rtr btr →
    ∀ l, let res := (simulateQ concreteSha256Impl (trOps.squeeze rtr l)).run
      let bres := TranscriptField.squeeze btr l
      res.1 = bres.1 ∧ ROMatchesByte res.2 bres.2
  squeezeNonZero : ∀ {rtr btr}, ROMatchesByte rtr btr →
    ∀ l, let res := (simulateQ concreteSha256Impl (trOps.squeezeNonZero rtr l)).run
      let bres := TranscriptField.squeezeNonZero btr l
      res.1 = bres.1 ∧ ROMatchesByte res.2 bres.2
  squeezeArray : ∀ {rtr btr}, ROMatchesByte rtr btr →
    ∀ l n, let res := (simulateQ concreteSha256Impl (trOps.squeezeArray rtr l n)).run
      let bres := squeezeArr btr l n
      res.1 = bres.1 ∧ ROMatchesByte res.2 bres.2

private theorem vestaROOpsMatchesByte :
    ROOpsMatchesByte vestaROTranscriptOps ByteTranscript.absorbPallasPoint
      ByteTranscript.squeezeVestaArray where
  absorbScalar h l x := roMatchesByte_absorbVesta h l x
  absorbScalarArray h l xs := roMatchesByte_absorbVestaArray h l xs
  absorbPoint h l p := roMatchesByte_absorbPallasPoint h l p
  squeeze h l := roMatchesByte_squeezeWith Pasta.qLimbs vestaOfCanonicalLimbs4 VestaFp.zero false h l
  squeezeNonZero h l := roMatchesByte_squeezeWith Pasta.qLimbs vestaOfCanonicalLimbs4 VestaFp.one true h l
  squeezeArray h l n := roMatchesByte_squeezeArrayWith Pasta.qLimbs vestaOfCanonicalLimbs4 VestaFp.zero h l n

private theorem pallasROOpsMatchesByte :
    ROOpsMatchesByte pallasROTranscriptOps ByteTranscript.absorbVestaPoint
      ByteTranscript.squeezePallasArray where
  absorbScalar h l x := roMatchesByte_absorbPallas h l x
  absorbScalarArray h l xs := roMatchesByte_absorbPallasArray h l xs
  absorbPoint h l p := roMatchesByte_absorbVestaPoint h l p
  squeeze h l := roMatchesByte_squeezeWith Pasta.pLimbs pallasOfCanonicalLimbs4 PallasFp.zero false h l
  squeezeNonZero h l := roMatchesByte_squeezeWith Pasta.pLimbs pallasOfCanonicalLimbs4 PallasFp.one true h l
  squeezeArray h l n := roMatchesByte_squeezeArrayWith Pasta.pLimbs pallasOfCanonicalLimbs4 PallasFp.zero h l n

private theorem romInitCompressedTranscript_matches {arity : Nat}
    (ppDigest : PPDigest) (numSteps : Nat)
    (z0 zi : Vector VestaFp arity)
    (rU1 : Pallas.RelaxedR1CSInstance) (rU2 : Vesta.RelaxedR1CSInstance)
    (l_u2 : Vesta.R1CSInstance) (nifsU2 : Vesta.NIFSProof)
    (ri1 : VestaFp) (ri2 : PallasFp) :
    ROMatchesByte
      (romInitCompressedTranscript ppDigest numSteps z0 zi rU1 rU2 l_u2 nifsU2 ri1 ri2)
      (CompressedSNARK.initTranscript ppDigest numSteps z0 zi rU1 rU2 l_u2 nifsU2 ri1 ri2) := by
  unfold romInitCompressedTranscript CompressedSNARK.initTranscript
  refine roMatchesByte_absorbPallas ?_ _ _
  refine roMatchesByte_absorbVesta ?_ _ _
  refine roMatchesByte_absorbVestaPoint ?_ _ _
  refine roMatchesByte_absorbPallasArray ?_ _ _
  refine roMatchesByte_absorbVestaPoint ?_ _ _
  refine roMatchesByte_absorbPallasArray ?_ _ _
  refine roMatchesByte_absorbPallas ?_ _ _
  refine roMatchesByte_absorbVestaPoint ?_ _ _
  refine roMatchesByte_absorbVestaPoint ?_ _ _
  refine roMatchesByte_absorbVestaArray ?_ _ _
  refine roMatchesByte_absorbVesta ?_ _ _
  refine roMatchesByte_absorbPallasPoint ?_ _ _
  refine roMatchesByte_absorbPallasPoint ?_ _ _
  refine roMatchesByte_absorbVestaArray ?_ _ _
  refine roMatchesByte_absorbVestaArray ?_ _ _
  refine roMatchesByte_absorbVesta ?_ _ _
  refine roMatchesByte_absorbPallas ?_ _ _
  refine roMatchesByte_absorbVesta ?_ _ _
  exact roMatchesByte_init _

private theorem spartanInitTranscript_matches {Affine Jacobian Scalar CK Inst : Type}
    [PrimeField Scalar] [TranscriptField Scalar]
    (ops : SpartanOps Affine Jacobian Scalar CK Inst)
    {trOps : ROTranscriptOps Scalar Affine}
    {squeezeArr : ByteTranscript → String → Nat → Array Scalar × ByteTranscript}
    (hOps : ROOpsMatchesByte trOps ops.ipaOps.absorbPoint squeezeArr)
    (shape : R1CSShape Scalar)
    {rtr : ROTranscript} {btr : ByteTranscript} (hTr : ROMatchesByte rtr btr)
    (U : Inst) :
    ROMatchesByte
      (trOps.absorbScalarArray
        (trOps.absorbScalar
          (trOps.absorbPoint
            (trOps.absorbPoint
              (((rtr.absorbU64 "spartan_numCons" shape.numCons.toUInt64).absorbU64
                  "spartan_numAux" shape.numAux.toUInt64).absorbU64
                "spartan_numPub" shape.numPub.toUInt64)
              "spartan_U_commW" (ops.instCommW U))
            "spartan_U_commE" (ops.instCommE U))
          "spartan_U_u" (ops.instU U))
        "spartan_U_x" (ops.instX U))
      (SpartanCore.initTranscript ops shape btr U) := by
  unfold SpartanCore.initTranscript
  exact hOps.absorbScalarArray (hOps.absorbScalar (hOps.absorbPoint (hOps.absorbPoint
    (roMatchesByte_absorbU64 (roMatchesByte_absorbU64 (roMatchesByte_absorbU64 hTr
      "spartan_numCons" shape.numCons.toUInt64)
      "spartan_numAux" shape.numAux.toUInt64)
      "spartan_numPub" shape.numPub.toUInt64)
    "spartan_U_commW" (ops.instCommW U))
    "spartan_U_commE" (ops.instCommE U))
    "spartan_U_u" (ops.instU U))
    "spartan_U_x" (ops.instX U)

private theorem romVerifySumcheckRounds_eq {F Affine P : Type}
    [PrimeField F] [TranscriptField F]
    {trOps : ROTranscriptOps F Affine}
    {absorbPt : ByteTranscript → String → Affine → ByteTranscript}
    {squeezeArr : ByteTranscript → String → Nat → Array F × ByteTranscript}
    (hOps : ROOpsMatchesByte trOps absorbPt squeezeArr)
    (enc : P → Array F) (ev : P → F → F → F) (p : String) (ps : Array P)
    (n : Nat) (c : F) (rs : Array F)
    {rtr : ROTranscript} {btr : ByteTranscript} (hTr : ROMatchesByte rtr btr) :
    let res := (simulateQ concreteSha256Impl
      (romVerifySumcheckRounds trOps enc ev p ps n c rs rtr)).run
    let bres := Sumcheck.verifyRoundsAux enc ev p ps n c rs btr
    res.1 = bres.1 ∧ res.2.1 = bres.2.1 ∧ ROMatchesByte res.2.2 bres.2.2 := by
  generalize hrem : ps.size - n = rem
  induction rem generalizing n c rs rtr btr with
  | zero =>
      have hn : ¬ n < ps.size := by omega
      unfold romVerifySumcheckRounds Sumcheck.verifyRoundsAux
      simp only [hn, ↓reduceDIte, simulateQ_pure, Id.run_pure]
      exact ⟨trivial, trivial, hTr⟩
  | succ k ih =>
      have hn : n < ps.size := by omega
      unfold romVerifySumcheckRounds Sumcheck.verifyRoundsAux
      simp only [hn, ↓reduceDIte, simulateQ_bind, Id.run_bind]
      have hsq := hOps.squeeze (hOps.absorbScalarArray hTr (Sumcheck.roundLabel p n) (enc ps[n]))
        (Sumcheck.roundLabel p n)
      dsimp only at hsq ⊢
      have ihRes := ih (n + 1) (ev ps[n] c (TranscriptField.squeeze
        (TranscriptField.absorbArray btr (Sumcheck.roundLabel p n) (enc ps[n]))
        (Sumcheck.roundLabel p n)).1)
        (rs.push (TranscriptField.squeeze
          (TranscriptField.absorbArray btr (Sumcheck.roundLabel p n) (enc ps[n]))
          (Sumcheck.roundLabel p n)).1) hsq.2 (by omega)
      dsimp only at ihRes
      rw [hsq.1]
      exact ihRes

private theorem romProveSumcheckRounds_eq {F Affine P S : Type}
    [PrimeField F] [TranscriptField F]
    {trOps : ROTranscriptOps F Affine}
    {absorbPt : ByteTranscript → String → Affine → ByteTranscript}
    {squeezeArr : ByteTranscript → String → Nat → Array F × ByteTranscript}
    (hOps : ROOpsMatchesByte trOps absorbPt squeezeArr)
    (fnName : String) (checkSize : S → Nat → Bool) (roundPoly : S → Nat → P)
    (encodePoly : P → Array F) (bindState : S → F → S)
    (validState : S → Nat → Prop)
    (hCheck : ∀ st k, validState st (k + 1) → checkSize st (2 * 2 ^ k) = true)
    (hBind : ∀ st k rj, validState st (k + 1) → validState (bindState st rj) k)
    (label : String) (n m : Nat) (hm : m ≤ n)
    {rtr : ROTranscript} {btr : ByteTranscript} (hTr : ROMatchesByte rtr btr)
    (st : S) (hVal : validState st (n - m)) (ps : Array P) (rs : Array F) :
    let res := (simulateQ concreteSha256Impl
      (romProveSumcheckRounds trOps roundPoly encodePoly bindState label n m rtr st ps rs)).run
    ∃ btr', Sumcheck.proveRoundsAux fnName checkSize roundPoly encodePoly bindState
        label n m btr st ps rs = .ok (res.1, res.2.1, res.2.2.1, btr') ∧
      ROMatchesByte res.2.2.2 btr' ∧
      validState res.2.2.1 0 ∧
      res.1.size = ps.size + (n - m) ∧
      res.2.1.size = rs.size + (n - m) := by
  generalize hrem : n - m = rem
  induction rem generalizing m rtr btr st ps rs with
  | zero =>
      have hmn : ¬ m < n := by omega
      have h0 : n - m = 0 := by omega
      unfold romProveSumcheckRounds Sumcheck.proveRoundsAux
      simp only [hmn, ↓reduceDIte, simulateQ_pure, Id.run_pure]
      exact ⟨btr, rfl, hTr, h0 ▸ hVal, by simp, by simp⟩
  | succ k ih =>
      have hmn : m < n := by omega
      have hkm : n - 1 - m = k := by omega
      have hValS : validState st (k + 1) := by rwa [← hrem]
      have hchk : (!(checkSize st (2 * 2 ^ (n - 1 - m)))) = false := by
        rw [hkm, hCheck st k hValS]; rfl
      unfold romProveSumcheckRounds Sumcheck.proveRoundsAux
      simp only [hmn, ↓reduceDIte, hchk, Bool.false_eq_true, simulateQ_bind, Id.run_bind]
      set poly := roundPoly st (2 ^ (n - 1 - m))
      set lbl := Sumcheck.roundLabel label m
      have hsq := hOps.squeeze (hOps.absorbScalarArray hTr lbl (encodePoly poly)) lbl
      dsimp only at hsq ⊢
      set sqB := TranscriptField.squeeze (F := F) (TranscriptField.absorbArray btr lbl (encodePoly poly)) lbl
      rcases ih (m + 1) (by omega) hsq.2 (bindState st sqB.1)
        (by rw [show n - (m + 1) = k by omega]; exact hBind st k sqB.1 hValS)
        (ps.push poly) (rs.push sqB.1) (by omega) with ⟨btr', hok, htr', hv', hpsz, hrsz⟩
      refine ⟨btr', ?_, ?_, ?_, ?_, ?_⟩
      · rw [hsq.1]; exact hok
      · rw [hsq.1]; exact htr'
      · rw [hsq.1]; exact hv'
      · rw [hsq.1, hpsz]; simp; omega
      · rw [hsq.1, hrsz]; simp; omega

private theorem romVerifyRelaxedNIFS_eq {Scalar Affine Jacobian CK Inst : Type}
    [PrimeField Scalar] [TranscriptField Scalar]
    (pref : String) (ops : RelaxedNIFSOps Scalar Affine Jacobian CK Inst)
    {trOps : ROTranscriptOps Scalar Affine}
    {absorbPt : ByteTranscript → String → Affine → ByteTranscript}
    {squeezeArr : ByteTranscript → String → Nat → Array Scalar × ByteTranscript}
    (hOps : ROOpsMatchesByte trOps absorbPt squeezeArr)
    (hAbsS : ops.absorbScalar = TranscriptField.absorb)
    (hAbsSA : ops.absorbScalarArray = TranscriptField.absorbArray)
    (hAbsP : ops.absorbPoint = absorbPt)
    (hSqNZ : ops.squeezeNonZero = TranscriptField.squeezeNonZero)
    {rtr : ROTranscript} {btr : ByteTranscript} (hTr : ROMatchesByte rtr btr)
    (U1 : Inst) (pf : RelaxedNIFSProof Inst Affine) :
    let res := (simulateQ concreteSha256Impl
      (romVerifyRelaxedNIFS pref ops trOps rtr U1 pf)).run
    match RelaxedNIFSCore.verify pref ops btr U1 pf with
    | .error _ => res.isOk = false
    | .ok (u', btr') => ∃ rtr', res = .ok (u', rtr') ∧ ROMatchesByte rtr' btr' := by
  unfold romVerifyRelaxedNIFS RelaxedNIFSCore.verify RelaxedNIFSCore.challenge
    RelaxedNIFSCore.initTranscript
  simp only [hAbsS, hAbsSA, hAbsP, hSqNZ] at *
  by_cases h1 : ops.affineIsOnCurve (ops.instCommW U1) = false
  · simp [h1, simulateQ_pure, Id.run_pure, except_throw, except_isOk_error]
  by_cases h2 : ops.affineIsOnCurve (ops.instCommE U1) = false
  · simp [h1, h2, simulateQ_pure, Id.run_pure, except_throw, except_isOk_error]
  by_cases h3 : ops.affineIsOnCurve (ops.instCommW pf.U2) = false
  · simp [h1, h2, h3, simulateQ_pure, Id.run_pure, except_throw, except_isOk_error]
  by_cases h4 : ops.affineIsOnCurve (ops.instCommE pf.U2) = false
  · simp [h1, h2, h3, h4, simulateQ_pure, Id.run_pure, except_throw, except_isOk_error]
  by_cases h5 : ops.affineIsOnCurve pf.commT = false
  · simp [h1, h2, h3, h4, h5, simulateQ_pure, Id.run_pure, except_throw, except_isOk_error]
  by_cases h6 : ((ops.instX U1).size != (ops.instX pf.U2).size) = true
  · simp [h1, h2, h3, h4, h5, h6, simulateQ_pure, Id.run_pure, except_throw, except_isOk_error]
  have h1t : ops.affineIsOnCurve (ops.instCommW U1) = true := by revert h1; cases ops.affineIsOnCurve _ <;> simp
  have h2t : ops.affineIsOnCurve (ops.instCommE U1) = true := by revert h2; cases ops.affineIsOnCurve _ <;> simp
  have h3t : ops.affineIsOnCurve (ops.instCommW pf.U2) = true := by revert h3; cases ops.affineIsOnCurve _ <;> simp
  have h4t : ops.affineIsOnCurve (ops.instCommE pf.U2) = true := by revert h4; cases ops.affineIsOnCurve _ <;> simp
  have h5t : ops.affineIsOnCurve pf.commT = true := by revert h5; cases ops.affineIsOnCurve _ <;> simp
  have h6f : ((ops.instX U1).size != (ops.instX pf.U2).size) = false := Bool.eq_false_iff.mpr h6
  simp only [h1t, h2t, h3t, h4t, h5t, h6f, Bool.not_true, Bool.false_or, Bool.false_eq_true,
    ↓reduceIte, simulateQ_bind, Id.run_bind]
  have ht9 : ROMatchesByte
      (trOps.absorbPoint (trOps.absorbScalarArray (trOps.absorbScalar (trOps.absorbPoint
        (trOps.absorbPoint (trOps.absorbScalarArray (trOps.absorbScalar (trOps.absorbPoint
          (trOps.absorbPoint rtr "rnifs_U1_commW" (ops.instCommW U1))
          "rnifs_U1_commE" (ops.instCommE U1))
          "rnifs_U1_u" (ops.instU U1))
          "rnifs_U1_x" (ops.instX U1))
        "rnifs_U2_commW" (ops.instCommW pf.U2))
        "rnifs_U2_commE" (ops.instCommE pf.U2))
        "rnifs_U2_u" (ops.instU pf.U2))
        "rnifs_U2_x" (ops.instX pf.U2))
        "rnifs_commT" pf.commT)
      (absorbPt (TranscriptField.absorbArray (TranscriptField.absorb (absorbPt (absorbPt
        (TranscriptField.absorbArray (TranscriptField.absorb (absorbPt (absorbPt btr
          "rnifs_U1_commW" (ops.instCommW U1))
          "rnifs_U1_commE" (ops.instCommE U1))
          "rnifs_U1_u" (ops.instU U1))
          "rnifs_U1_x" (ops.instX U1))
        "rnifs_U2_commW" (ops.instCommW pf.U2))
        "rnifs_U2_commE" (ops.instCommE pf.U2))
        "rnifs_U2_u" (ops.instU pf.U2))
        "rnifs_U2_x" (ops.instX pf.U2))
        "rnifs_commT" pf.commT) :=
    hOps.absorbPoint (hOps.absorbScalarArray (hOps.absorbScalar (hOps.absorbPoint
      (hOps.absorbPoint (hOps.absorbScalarArray (hOps.absorbScalar (hOps.absorbPoint
        (hOps.absorbPoint hTr _ _) _ _) _ _) _ _) _ _) _ _) _ _) _ _) _ _
  have hsq := hOps.squeezeNonZero ht9 "rnifs_rho"
  dsimp only at hsq ⊢
  rw [hsq.1]
  split_ifs with h0
  · simp [simulateQ_pure, Id.run_pure, except_throw, except_isOk_error]
  · simp only [simulateQ_pure, Id.run_pure, except_pure]
    exact ⟨_, rfl, hsq.2⟩

private theorem romProveRelaxedNIFS_eq {Scalar Affine Jacobian CK Inst : Type}
    [PrimeField Scalar] [TranscriptField Scalar]
    (pref : String) (ops : RelaxedNIFSOps Scalar Affine Jacobian CK Inst)
    {trOps : ROTranscriptOps Scalar Affine}
    {absorbPt : ByteTranscript → String → Affine → ByteTranscript}
    {squeezeArr : ByteTranscript → String → Nat → Array Scalar × ByteTranscript}
    (hOps : ROOpsMatchesByte trOps absorbPt squeezeArr)
    (hAbsS : ops.absorbScalar = TranscriptField.absorb)
    (hAbsSA : ops.absorbScalarArray = TranscriptField.absorbArray)
    (hAbsP : ops.absorbPoint = absorbPt)
    (hSqNZ : ops.squeezeNonZero = TranscriptField.squeezeNonZero)
    (sh : R1CSShape Scalar) (ck : CK)
    {rtr : ROTranscript} {btr : ByteTranscript} (hTr : ROMatchesByte rtr btr)
    (u1 : Inst) (w1 : RelaxedR1CSWitness Scalar)
    (u2 : Inst) (w2 : RelaxedR1CSWitness Scalar) (rT : Scalar) :
    let res := (simulateQ concreteSha256Impl
      (romProveRelaxedNIFS ops trOps sh ck rtr u1 w1 u2 w2 rT)).run
    match RelaxedNIFSCore.prove pref ops sh ck btr u1 w1 u2 w2 rT with
    | .error _ => res.isOk = false
    | .ok (pf, u', w', btr') =>
        ∃ rtr', res = .ok (pf, u', w', rtr') ∧ ROMatchesByte rtr' btr' := by
  unfold romProveRelaxedNIFS RelaxedNIFSCore.prove RelaxedNIFSCore.challenge
    RelaxedNIFSCore.initTranscript
  simp only [hAbsS, hAbsSA, hAbsP, hSqNZ] at *
  by_cases hwf : (!sh.isWellFormed) = true
  · simp [hwf, simulateQ_pure, Id.run_pure, except_throw, except_isOk_error]
  by_cases hck : sh.minGenerators > ops.ckGensSize ck
  · simp [hwf, hck, simulateQ_pure, Id.run_pure, except_throw,
      except_isOk_error]
  by_cases hw1w : (w1.W.size != sh.numAux) = true
  · simp [hwf, hck, hw1w, simulateQ_pure, Id.run_pure, except_throw,
      except_isOk_error]
  by_cases hw1e : (w1.E.size != sh.numCons) = true
  · simp [hwf, hck, hw1w, hw1e, simulateQ_pure, Id.run_pure, except_throw,
      except_isOk_error]
  by_cases hw2w : (w2.W.size != sh.numAux) = true
  · simp [hwf, hck, hw1w, hw1e, hw2w, simulateQ_pure, Id.run_pure, except_throw,
      except_isOk_error]
  by_cases hw2e : (w2.E.size != sh.numCons) = true
  · simp [hwf, hck, hw1w, hw1e, hw2w, hw2e, simulateQ_pure, Id.run_pure,
      except_throw, except_isOk_error]
  by_cases hx1 : ((ops.instX u1).size != sh.numPub) = true
  · simp [hwf, hck, hw1w, hw1e, hw2w, hw2e, hx1, simulateQ_pure, Id.run_pure,
      except_throw, except_isOk_error]
  by_cases hx2 : ((ops.instX u2).size != sh.numPub) = true
  · simp [hwf, hck, hw1w, hw1e, hw2w, hw2e, hx1, hx2, simulateQ_pure, Id.run_pure,
      except_throw, except_isOk_error]
  have hwfF := Bool.eq_false_iff.mpr hwf
  have hckF := decide_eq_false hck
  have hw1wF := Bool.eq_false_iff.mpr hw1w
  have hw1eF := Bool.eq_false_iff.mpr hw1e
  have hw2wF := Bool.eq_false_iff.mpr hw2w
  have hw2eF := Bool.eq_false_iff.mpr hw2e
  have hx1F := Bool.eq_false_iff.mpr hx1
  have hx2F := Bool.eq_false_iff.mpr hx2
  simp only [hckF]
  simp only [hwfF, hck, hw1wF, hw1eF, hw2wF, hw2eF, hx1F, hx2F, Bool.false_or,
    Bool.false_eq_true, ↓reduceIte]
  have htask : ∀ {α : Type} (f : Unit → α), (Task.spawn f).get = f () := fun _ => rfl
  simp only [htask]
  by_cases hz : ((ops.instU u1 == 0 && (ops.instX u1).all (fun x => x == 0) &&
        w1.W.all (fun x => x == 0)) ||
      (ops.instU u2 == 0 && (ops.instX u2).all (fun x => x == 0) &&
        w2.W.all (fun x => x == 0))) = true
  · simp only [hz, ↓reduceIte, except_pure_bind, simulateQ_bind, Id.run_bind]
    have ht9 : ROMatchesByte
        (trOps.absorbPoint (trOps.absorbScalarArray (trOps.absorbScalar (trOps.absorbPoint
          (trOps.absorbPoint (trOps.absorbScalarArray (trOps.absorbScalar (trOps.absorbPoint
            (trOps.absorbPoint rtr "rnifs_U1_commW" (ops.instCommW u1))
            "rnifs_U1_commE" (ops.instCommE u1))
            "rnifs_U1_u" (ops.instU u1))
            "rnifs_U1_x" (ops.instX u1))
          "rnifs_U2_commW" (ops.instCommW u2))
          "rnifs_U2_commE" (ops.instCommE u2))
          "rnifs_U2_u" (ops.instU u2))
          "rnifs_U2_x" (ops.instX u2))
          "rnifs_commT" (if (rT == 0) = true then ops.affineInf else ops.jacToAffine (ops.affineScalarMul (ops.ckH ck) rT)))
        (absorbPt (TranscriptField.absorbArray (TranscriptField.absorb (absorbPt (absorbPt
          (TranscriptField.absorbArray (TranscriptField.absorb (absorbPt (absorbPt btr
            "rnifs_U1_commW" (ops.instCommW u1))
            "rnifs_U1_commE" (ops.instCommE u1))
            "rnifs_U1_u" (ops.instU u1))
            "rnifs_U1_x" (ops.instX u1))
          "rnifs_U2_commW" (ops.instCommW u2))
          "rnifs_U2_commE" (ops.instCommE u2))
          "rnifs_U2_u" (ops.instU u2))
          "rnifs_U2_x" (ops.instX u2))
          "rnifs_commT" (if (rT == 0) = true then ops.affineInf else ops.jacToAffine (ops.affineScalarMul (ops.ckH ck) rT))) :=
      hOps.absorbPoint (hOps.absorbScalarArray (hOps.absorbScalar (hOps.absorbPoint
        (hOps.absorbPoint (hOps.absorbScalarArray (hOps.absorbScalar (hOps.absorbPoint
          (hOps.absorbPoint hTr _ _) _ _) _ _) _ _) _ _) _ _) _ _) _ _) _ _
    have hsq := hOps.squeezeNonZero ht9 "rnifs_rho"
    dsimp only at hsq ⊢
    rw [hsq.1]
    simp only [simulateQ_pure, Id.run_pure, except_pure]
    exact ⟨_, rfl, hsq.2⟩
  · have hzF := Bool.eq_false_iff.mpr hz
    simp only [hzF, Bool.false_eq_true, ↓reduceIte, except_pure_bind]
    cases hct : ops.commitBlindedAffineChecked ck
        (ops.computeCrossTermFast sh (ops.instU u1) (ops.instU u2)
          (R1CSShape.assembleRelaxed w1.W (ops.instU u1) (ops.instX u1))
          (R1CSShape.assembleRelaxed w2.W (ops.instU u2) (ops.instX u2))) rT with
    | error _ => simp [simulateQ_pure, Id.run_pure, except_isOk_error]
    | ok commT =>
        simp only [except_pure, except_ok_bind, simulateQ_bind, Id.run_bind]
        have ht9 : ROMatchesByte
            (trOps.absorbPoint (trOps.absorbScalarArray (trOps.absorbScalar (trOps.absorbPoint
              (trOps.absorbPoint (trOps.absorbScalarArray (trOps.absorbScalar (trOps.absorbPoint
                (trOps.absorbPoint rtr "rnifs_U1_commW" (ops.instCommW u1))
                "rnifs_U1_commE" (ops.instCommE u1))
                "rnifs_U1_u" (ops.instU u1))
                "rnifs_U1_x" (ops.instX u1))
              "rnifs_U2_commW" (ops.instCommW u2))
              "rnifs_U2_commE" (ops.instCommE u2))
              "rnifs_U2_u" (ops.instU u2))
              "rnifs_U2_x" (ops.instX u2))
              "rnifs_commT" commT)
            (absorbPt (TranscriptField.absorbArray (TranscriptField.absorb (absorbPt (absorbPt
              (TranscriptField.absorbArray (TranscriptField.absorb (absorbPt (absorbPt btr
                "rnifs_U1_commW" (ops.instCommW u1))
                "rnifs_U1_commE" (ops.instCommE u1))
                "rnifs_U1_u" (ops.instU u1))
                "rnifs_U1_x" (ops.instX u1))
              "rnifs_U2_commW" (ops.instCommW u2))
              "rnifs_U2_commE" (ops.instCommE u2))
              "rnifs_U2_u" (ops.instU u2))
              "rnifs_U2_x" (ops.instX u2))
              "rnifs_commT" commT) :=
          hOps.absorbPoint (hOps.absorbScalarArray (hOps.absorbScalar (hOps.absorbPoint
            (hOps.absorbPoint (hOps.absorbScalarArray (hOps.absorbScalar (hOps.absorbPoint
              (hOps.absorbPoint hTr _ _) _ _) _ _) _ _) _ _) _ _) _ _) _ _) _ _
        have hsq := hOps.squeezeNonZero ht9 "rnifs_rho"
        dsimp only at hsq ⊢
        rw [hsq.1]
        simp only [simulateQ_pure, Id.run_pure]
        exact ⟨_, rfl, hsq.2⟩

private theorem romReplayIPARounds_eq {Scalar Affine : Type}
    [PrimeField Scalar] [TranscriptField Scalar]
    {trOps : ROTranscriptOps Scalar Affine}
    {absorbPt : ByteTranscript → String → Affine → ByteTranscript}
    {squeezeArr : ByteTranscript → String → Nat → Array Scalar × ByteTranscript}
    (hOps : ROOpsMatchesByte trOps absorbPt squeezeArr)
    (d : String) (ls rs : Array Affine) (j : Nat)
    {rtr : ROTranscript} {btr : ByteTranscript} (hTr : ROMatchesByte rtr btr)
    (acc : Array Scalar) :
    let res := (simulateQ concreteSha256Impl
      (romReplayIPARounds trOps d ls rs j rtr acc)).run
    match IPACore.replayRoundsLoop absorbPt d ls rs j btr acc with
    | .error _ => res.isOk = false
    | .ok (us, btr') => ∃ rtr', res = .ok (us, rtr') ∧ ROMatchesByte rtr' btr' := by
  generalize hrem : ls.size - j = rem
  induction rem generalizing j rtr btr acc with
  | zero =>
      have hj : ¬ j < ls.size := by omega
      unfold romReplayIPARounds IPACore.replayRoundsLoop
      simp only [hj, ↓reduceDIte, simulateQ_pure, Id.run_pure]
      exact ⟨rtr, rfl, hTr⟩
  | succ k ih =>
      have hj : j < ls.size := by omega
      unfold romReplayIPARounds IPACore.replayRoundsLoop
      simp only [hj, ↓reduceDIte]
      by_cases hrj : j < rs.size
      · simp only [hrj, ↓reduceDIte, simulateQ_bind, Id.run_bind]
        have htr2 := hOps.absorbPoint (hOps.absorbPoint hTr "ipa_L" ls[j]) "ipa_R" rs[j]
        have hsq := hOps.squeezeNonZero htr2 "ipa_round"
        dsimp only at hsq ⊢
        rw [hsq.1]
        split_ifs with h0
        · simp [simulateQ_pure, Id.run_pure, except_throw, except_isOk_error]
        · exact ih (j + 1) hsq.2 (acc.push _) (by omega)
      · simp [hrj, simulateQ_pure, Id.run_pure, except_throw, except_isOk_error]

private theorem romVerifyIPA_eq {Affine Jacobian Scalar : Type}
    [PrimeField Scalar] [TranscriptField Scalar]
    (ops : IPACurveOps Affine Jacobian Scalar)
    {trOps : ROTranscriptOps Scalar Affine}
    {squeezeArr : ByteTranscript → String → Nat → Array Scalar × ByteTranscript}
    (hOps : ROOpsMatchesByte trOps ops.absorbPoint squeezeArr)
    (d : String) (deriveU? : Option Affine) (gensSize : Nat) (ckH : Affine)
    (commitChecked : Array Scalar → Except String Jacobian)
    {rtr : ROTranscript} {btr : ByteTranscript} (hTr : ROMatchesByte rtr btr)
    (C : Affine) (rPoint : Array Scalar) (vEval : Scalar) (pf : IPAProof Affine Scalar) :
    let res := (simulateQ concreteSha256Impl
      (romVerifyIPA ops trOps d deriveU? gensSize ckH commitChecked rtr C rPoint vEval pf)).run
    match IPACore.verifyWith ops d deriveU? gensSize ckH commitChecked btr C rPoint vEval pf with
    | .error _ => res.isOk = false
    | .ok btr' => ∃ rtr', res = .ok rtr' ∧ ROMatchesByte rtr' btr' := by
  unfold romVerifyIPA IPACore.verifyWith IPACore.replayVerifyTranscript IPACore.initTranscript
  by_cases h0 : (rPoint.size == 0) = true
  · rcases deriveU? with _ | U <;>
      simp [h0, simulateQ_pure, Id.run_pure, except_throw, except_isOk_error]
  by_cases h62 : rPoint.size > 62
  · rcases deriveU? with _ | U <;>
      simp [h0, h62, simulateQ_pure, Id.run_pure, except_throw,
        except_isOk_error]
  by_cases hgk : 2 ^ rPoint.size > gensSize
  · rcases deriveU? with _ | U <;>
      simp [h0, h62, hgk, simulateQ_pure, Id.run_pure, except_throw,
        except_isOk_error]
  by_cases hL : (pf.L.size != rPoint.size) = true
  · rcases deriveU? with _ | U <;>
      simp [h0, h62, hgk, hL, simulateQ_pure, Id.run_pure, except_throw,
        except_isOk_error]
  by_cases hR : (pf.R.size != rPoint.size) = true
  · rcases deriveU? with _ | U <;>
      simp [h0, h62, hgk, hL, hR, simulateQ_pure, Id.run_pure, except_throw,
        except_isOk_error]
  rcases deriveU? with _ | U
  · simp [h0, h62, hgk, hL, hR, simulateQ_pure, Id.run_pure, except_throw,
      except_isOk_error]
  by_cases hU : (!ops.affineIsOnCurve U) = true
  · simp [h0, h62, hgk, hL, hR, hU, simulateQ_pure, Id.run_pure, except_throw,
      except_isOk_error]
  by_cases hH : (!ops.affineIsOnCurve ckH) = true
  · simp [h0, h62, hgk, hL, hR, hU, hH, simulateQ_pure, Id.run_pure, except_throw,
      except_isOk_error]
  by_cases hC : (!ops.affineIsOnCurve C) = true
  · simp [h0, h62, hgk, hL, hR, hU, hH, hC, simulateQ_pure, Id.run_pure,
      except_throw, except_isOk_error]
  by_cases hS : (!ops.affineIsOnCurve pf.rSchnorr) = true
  · simp [h0, h62, hgk, hL, hR, hU, hH, hC, hS, simulateQ_pure, Id.run_pure,
      except_throw, except_isOk_error]
  by_cases hLa : (!pf.L.all ops.affineIsOnCurve) = true
  · simp [h0, h62, hgk, hL, hR, hU, hH, hC, hS, hLa, simulateQ_pure, Id.run_pure,
      except_throw, except_isOk_error]
  by_cases hRa : (!pf.R.all ops.affineIsOnCurve) = true
  · simp [h0, h62, hgk, hL, hR, hU, hH, hC, hS, hLa, hRa, simulateQ_pure,
      Id.run_pure, except_throw, except_isOk_error]
  have h0F := Bool.eq_false_iff.mpr h0
  have h62F := decide_eq_false h62
  have hgkF := decide_eq_false hgk
  have hLF := Bool.eq_false_iff.mpr hL
  have hRF := Bool.eq_false_iff.mpr hR
  have hUF := Bool.eq_false_iff.mpr hU
  have hHF := Bool.eq_false_iff.mpr hH
  have hCF := Bool.eq_false_iff.mpr hC
  have hSF := Bool.eq_false_iff.mpr hS
  have hLaF := Bool.eq_false_iff.mpr hLa
  have hRaF := Bool.eq_false_iff.mpr hRa
  have hLf : pf.L.size = rPoint.size := by simpa using hLF
  simp only [h0F, h62F, hgkF, hLF, hRF, hUF, hHF, hCF, hSF, hLaF, hRaF,
    Bool.false_or, Bool.false_eq_true, ↓reduceIte, simulateQ_bind, Id.run_bind]
  have htr4 := hOps.absorbScalar (hOps.absorbScalarArray (hOps.absorbPoint
    (hOps.absorbPoint hTr "ipa_U" U) "ipa_C" C) "ipa_r" rPoint) "ipa_v" vEval
  have hsq1 := hOps.squeezeNonZero htr4 "ipa_u_scale"
  dsimp only at hsq1 ⊢
  rw [hsq1.1]
  split_ifs with hw0
  · simp [simulateQ_pure, Id.run_pure, except_throw, except_isOk_error]
  · simp only [simulateQ_bind, Id.run_bind]
    set tr4R := trOps.absorbScalar (trOps.absorbScalarArray (trOps.absorbPoint
      (trOps.absorbPoint rtr "ipa_U" U) "ipa_C" C) "ipa_r" rPoint) "ipa_v" vEval
    set tr5R := (simulateQ concreteSha256Impl (trOps.squeezeNonZero tr4R "ipa_u_scale")).run.2
    set btr4 := TranscriptField.absorb (TranscriptField.absorbArray
      (ops.absorbPoint (ops.absorbPoint btr "ipa_U" U) "ipa_C" C) "ipa_r" rPoint) "ipa_v" vEval
    set sq1 := TranscriptField.squeezeNonZero (F := Scalar) btr4 "ipa_u_scale"
    have hEmp : (Array.emptyWithCapacity rPoint.size : Array Scalar) =
        (Array.emptyWithCapacity pf.L.size : Array Scalar) := by rw [hLf]
    have hrep := romReplayIPARounds_eq hOps d pf.L pf.R 0 hsq1.2
      (Array.emptyWithCapacity pf.L.size : Array Scalar)
    dsimp only at hrep
    rw [hEmp]
    cases hloop : IPACore.replayRoundsLoop ops.absorbPoint d pf.L pf.R 0 sq1.2
        (Array.emptyWithCapacity pf.L.size : Array Scalar) with
    | error e =>
        rw [hloop] at hrep
        simp only [except_error_bind]
        cases hres : (simulateQ concreteSha256Impl
            (romReplayIPARounds trOps d pf.L pf.R 0 tr5R
              (Array.emptyWithCapacity pf.L.size : Array Scalar))).run with
        | error _ => dsimp only; simp [simulateQ_pure, Id.run_pure, except_isOk_error]
        | ok _ => rw [hres] at hrep; contradiction
    | ok p =>
        rcases p with ⟨us, btr6⟩
        rw [hloop] at hrep
        rcases hrep with ⟨rtr6, hres6, htr6⟩
        rw [hres6]
        dsimp only
        simp only [except_ok_bind, except_pure_bind, simulateQ_bind, Id.run_bind]
        have hsq2 := hOps.squeeze (hOps.absorbPoint htr6 "ipa_schnorr" pf.rSchnorr) "ipa_schnorr"
        dsimp only at hsq2 ⊢
        rw [hsq2.1]
        cases commitChecked (foldGenScalars pf.z1 us (batchInvert us)) with
        | error _ => simp [simulateQ_pure, Id.run_pure, except_isOk_error]
        | ok gAcc =>
            simp only [except_ok_bind]
            split_ifs
            · simp [simulateQ_pure, Id.run_pure, except_throw, except_isOk_error]
            · simp only [simulateQ_pure, Id.run_pure, except_pure]
              exact ⟨_, rfl, hsq2.2⟩

private theorem romProveIPARounds_eq {Affine Jacobian Scalar : Type}
    [PrimeField Scalar] [TranscriptField Scalar]
    (ops : IPACurveOps Affine Jacobian Scalar)
    {trOps : ROTranscriptOps Scalar Affine}
    {squeezeArr : ByteTranscript → String → Nat → Array Scalar × ByteTranscript}
    (hOps : ROOpsMatchesByte trOps ops.absorbPoint squeezeArr)
    (uScaled ckH : Affine) (rnd : IPARandomness Scalar) (k j : Nat)
    {rtr : ROTranscript} {btr : ByteTranscript} (hTr : ROMatchesByte rtr btr)
    (a b : Array Scalar) (g : Array Affine) (rA : Scalar) (ls rs : Array Affine) :
    let res := (simulateQ concreteSha256Impl
      (romProveIPARounds ops trOps uScaled ckH rnd k j rtr a b g rA ls rs)).run
    match IPACore.proveRoundsLoop ops uScaled ckH rnd k j btr a b g rA ls rs with
    | .error _ => res.isOk = false
    | .ok (ls', rs', aF, bF, gF, rAF, btr') =>
        ∃ rtr', res = .ok (ls', rs', aF, bF, gF, rAF, rtr') ∧ ROMatchesByte rtr' btr' := by
  generalize hrem : k - j = rem
  induction rem generalizing j rtr btr a b g rA ls rs with
  | zero =>
      have hj : ¬ j < k := by omega
      unfold romProveIPARounds IPACore.proveRoundsLoop
      simp only [hj, ↓reduceDIte, simulateQ_pure, Id.run_pure]
      exact ⟨rtr, rfl, hTr⟩
  | succ m ih =>
      have hj : j < k := by omega
      unfold romProveIPARounds IPACore.proveRoundsLoop
      simp only [hj, ↓reduceDIte]
      by_cases hsz : (a.size / 2 == 0 || a.size != 2 * (a.size / 2) ||
          b.size != 2 * (a.size / 2) || g.size != 2 * (a.size / 2)) = true
      · simp [hsz, simulateQ_pure, Id.run_pure, except_throw, except_isOk_error]
      · have htask : ∀ {α : Type} (f : Unit → α), (Task.spawn f).get = f () := fun _ => rfl
        have hszF := Bool.eq_false_iff.mpr hsz
        simp only [hszF, Bool.false_eq_true, ↓reduceIte, htask, simulateQ_bind, Id.run_bind]
        have hsq : ∀ L R : Affine,
            let res := (simulateQ concreteSha256Impl
              (trOps.squeezeNonZero (trOps.absorbPoint (trOps.absorbPoint rtr "ipa_L" L) "ipa_R" R) "ipa_round")).run
            let bres := TranscriptField.squeezeNonZero
              (ops.absorbPoint (ops.absorbPoint btr "ipa_L" L) "ipa_R" R) "ipa_round"
            res.1 = bres.1 ∧ ROMatchesByte res.2 bres.2 :=
          fun L R => hOps.squeezeNonZero (hOps.absorbPoint (hOps.absorbPoint hTr "ipa_L" L) "ipa_R" R) "ipa_round"
        by_cases h64 : a.size / 2 ≥ 64
        · simp only [h64, ↓reduceIte]
          dsimp only at hsq ⊢
          rw [(hsq _ _).1]
          split_ifs with h0
          · simp [simulateQ_pure, Id.run_pure, except_throw, except_isOk_error]
          · refine ih (j + 1) (hsq _ _).2 _ _ _ _ _ _ (by omega)
        · simp only [h64, ↓reduceIte]
          dsimp only at hsq ⊢
          rw [(hsq _ _).1]
          split_ifs with h0
          · simp [simulateQ_pure, Id.run_pure, except_throw, except_isOk_error]
          · refine ih (j + 1) (hsq _ _).2 _ _ _ _ _ _ (by omega)

private theorem romProveIPA_eq {Affine Jacobian Scalar : Type}
    [PrimeField Scalar] [TranscriptField Scalar]
    (ops : IPACurveOps Affine Jacobian Scalar)
    {trOps : ROTranscriptOps Scalar Affine}
    {squeezeArr : ByteTranscript → String → Nat → Array Scalar × ByteTranscript}
    (hOps : ROOpsMatchesByte trOps ops.absorbPoint squeezeArr)
    (d : String) (deriveU? : Option Affine) (gens : Array Affine) (ckH : Affine)
    {rtr : ROTranscript} {btr : ByteTranscript} (hTr : ROMatchesByte rtr btr)
    (C : Affine) (rPoint : Array Scalar) (vEval : Scalar) (a : Array Scalar)
    (rA : Scalar) (rnd : IPARandomness Scalar) :
    let res := (simulateQ concreteSha256Impl
      (romProveIPA ops trOps deriveU? gens ckH rtr C rPoint vEval a rA rnd)).run
    match IPACore.proveWith ops d deriveU? gens ckH btr C rPoint vEval a rA rnd with
    | .error _ => res.isOk = false
    | .ok (pf, btr') => ∃ rtr', res = .ok (pf, rtr') ∧ ROMatchesByte rtr' btr' := by
  unfold romProveIPA IPACore.proveWith IPACore.initTranscript
  rcases deriveU? with _ | U
  · by_cases h0 : (rPoint.size == 0) = true <;> by_cases h62 : rPoint.size > 62 <;>
      by_cases ha : (a.size != 2 ^ rPoint.size) = true <;> by_cases hg : 2 ^ rPoint.size > gens.size <;>
      simp [h0, h62, ha, hg, simulateQ_pure, Id.run_pure, except_throw,
        except_isOk_error]
  · by_cases h0 : (rPoint.size == 0) = true
    · simp [h0, simulateQ_pure, Id.run_pure, except_throw, except_isOk_error]
    by_cases h62 : rPoint.size > 62
    · simp [h0, h62, simulateQ_pure, Id.run_pure, except_throw,
        except_isOk_error]
    by_cases ha : (a.size != 2 ^ rPoint.size) = true
    · simp [h0, h62, ha, simulateQ_pure, Id.run_pure, except_throw,
        except_isOk_error]
    by_cases hg : 2 ^ rPoint.size > gens.size
    · simp [h0, h62, ha, hg, simulateQ_pure, Id.run_pure, except_throw,
        except_isOk_error]
    by_cases hH : (!ops.affineIsOnCurve ckH) = true
    · simp [h0, h62, ha, hg, hH, simulateQ_pure, Id.run_pure, except_throw,
        except_isOk_error]
    have h0F := Bool.eq_false_iff.mpr h0
    have h62F := decide_eq_false h62
    have haF := Bool.eq_false_iff.mpr ha
    have hgkF := decide_eq_false hg
    have hHF := Bool.eq_false_iff.mpr hH
    simp only [h0F, h62F, haF, hgkF, hHF, Bool.false_or, Bool.false_eq_true,
      ↓reduceIte, simulateQ_bind, Id.run_bind]
    have htr4 := hOps.absorbScalar (hOps.absorbScalarArray (hOps.absorbPoint
      (hOps.absorbPoint hTr "ipa_U" U) "ipa_C" C) "ipa_r" rPoint) "ipa_v" vEval
    have hsq1 := hOps.squeezeNonZero htr4 "ipa_u_scale"
    dsimp only at hsq1 ⊢
    rw [hsq1.1]
    split_ifs with hw0
    · simp [simulateQ_pure, Id.run_pure, except_throw, except_isOk_error]
    · simp only [simulateQ_bind, Id.run_bind]
      set tr4R := trOps.absorbScalar (trOps.absorbScalarArray (trOps.absorbPoint
        (trOps.absorbPoint rtr "ipa_U" U) "ipa_C" C) "ipa_r" rPoint) "ipa_v" vEval
      set tr5R := (simulateQ concreteSha256Impl (trOps.squeezeNonZero tr4R "ipa_u_scale")).run.2
      set btr4 := TranscriptField.absorb (TranscriptField.absorbArray
        (ops.absorbPoint (ops.absorbPoint btr "ipa_U" U) "ipa_C" C) "ipa_r" rPoint) "ipa_v" vEval
      set sq1 := TranscriptField.squeezeNonZero (F := Scalar) btr4 "ipa_u_scale"
      set uScaled := ops.jacToAffine (ops.affineScalarMul U sq1.1)
      have hrep := romProveIPARounds_eq ops hOps uScaled ckH rnd rPoint.size 0 hsq1.2
        a (EqPoly.evals rPoint) (gens.extract 0 (2 ^ rPoint.size)) rA
        (Array.emptyWithCapacity rPoint.size) (Array.emptyWithCapacity rPoint.size)
      dsimp only at hrep
      cases hloop : IPACore.proveRoundsLoop ops uScaled ckH rnd rPoint.size 0 sq1.2
          a (EqPoly.evals rPoint) (gens.extract 0 (2 ^ rPoint.size)) rA
          (Array.emptyWithCapacity rPoint.size) (Array.emptyWithCapacity rPoint.size) with
      | error _ =>
          rw [hloop] at hrep
          simp only [except_error_bind]
          cases hres : (simulateQ concreteSha256Impl (romProveIPARounds ops trOps uScaled ckH rnd rPoint.size 0 tr5R
              a (EqPoly.evals rPoint) (gens.extract 0 (2 ^ rPoint.size)) rA
              (Array.emptyWithCapacity rPoint.size) (Array.emptyWithCapacity rPoint.size))).run with
          | error _ => dsimp only; simp [simulateQ_pure, Id.run_pure, except_isOk_error]
          | ok _ => rw [hres] at hrep; contradiction
      | ok p =>
          rcases p with ⟨ls, rs, aF, bF, gF, rAF, btr6⟩
          rw [hloop] at hrep
          rcases hrep with ⟨rtr6, hres6, htr6⟩
          rw [hres6]
          dsimp only
          simp only [except_ok_bind]
          split_ifs with ha0 hb0 hg0
          · simp only [simulateQ_bind, Id.run_bind]
            set rSchnorr := ops.jacToAffine (ops.jacAdd (ops.affineScalarMul (ops.jacToAffine (ops.jacAdd
              (ops.affineToJac gF[0]) (ops.affineScalarMul uScaled bF[0]))) rnd.schnorrD)
              (ops.affineScalarMul ckH rnd.schnorrS))
            have htr7 := hOps.absorbPoint htr6 "ipa_schnorr" rSchnorr
            have hsq2 := hOps.squeeze htr7 "ipa_schnorr"
            dsimp only at hsq2 ⊢
            rw [hsq2.1]
            simp only [simulateQ_pure, Id.run_pure]
            exact ⟨_, rfl, hsq2.2⟩
          · simp [simulateQ_pure, Id.run_pure, except_throw, except_isOk_error]
          · simp [simulateQ_pure, Id.run_pure, except_throw, except_isOk_error]
          · simp [simulateQ_pure, Id.run_pure, except_throw, except_isOk_error]

private theorem romVerifySpartan_eq {Affine Jacobian Scalar CK Inst : Type}
    [PrimeField Scalar] [TranscriptField Scalar]
    (ops : SpartanOps Affine Jacobian Scalar CK Inst)
    {trOps : ROTranscriptOps Scalar Affine}
    {squeezeArr : ByteTranscript → String → Nat → Array Scalar × ByteTranscript}
    (hOps : ROOpsMatchesByte trOps ops.ipaOps.absorbPoint squeezeArr)
    (hSqArr : ops.squeezeArray = squeezeArr)
    (side : String) (deriveU? : Option Affine)
    (ckH : CK → Affine) (commitChecked : CK → Array Scalar → Except String Jacobian)
    (hIPA : ∀ ck tr C r v pf, ops.ipaVerify ck tr C r v pf =
      IPACore.verifyWith ops.ipaOps side deriveU? (ops.ckGensSize ck) (ckH ck)
        (commitChecked ck) tr C r v pf)
    (shape : R1CSShape Scalar) (ck : CK)
    {rtr : ROTranscript} {btr : ByteTranscript} (hTr : ROMatchesByte rtr btr)
    (U : Inst) (pf : RelaxedR1CSSNARK Affine Scalar) :
    (simulateQ concreteSha256Impl
      (romVerifySpartan ops trOps side deriveU? ckH commitChecked shape ck rtr U pf)).run.isOk =
      (SpartanCore.verifyWith ops side shape ck btr U pf).isOk := by
  unfold romVerifySpartan SpartanCore.verifyWith
    SpartanCore.verifyOuterStage SpartanCore.verifyInnerStage
    SpartanCore.verifyBatchStage SpartanCore.verifyIPAStage
    Sumcheck.verifyDeg3 Sumcheck.verifyDeg2
  simp only [hSqArr, hIPA] at *
  cases hchk : SpartanCore.checkVerifyInputs ops side shape ck U with
  | error _ => simp [simulateQ_pure, Id.run_pure, except_isOk_error]
  | ok _ =>
      simp only [except_ok_bind]
      by_cases hsX : (pf.outerProof.polys.size != shape.numRoundsX) = true
      · simp [hsX, simulateQ_pure, Id.run_pure, except_throw, except_isOk_error]
      have hsXf := Bool.eq_false_iff.mpr hsX
      by_cases hsY : (pf.innerProof.polys.size != shape.numRoundsY) = true
      · simp only [hsXf, hsY, Bool.true_or, Bool.or_true, ↓reduceIte,
          simulateQ_pure, Id.run_pure, except_isOk_error]
        symm
        apply except_bind_isOk_false
        intro _
        simp only [except_bind_assoc]
        apply except_bind_left_isOk_false
        simp [except_throw, except_isOk_error]
      have hsYf := Bool.eq_false_iff.mpr hsY
      by_cases hsk : (pf.batchProof.polys.size != shape.numRoundsK) = true
      · simp only [hsXf, hsYf, hsk, Bool.false_or, Bool.or_true, ↓reduceIte,
          simulateQ_pure, Id.run_pure, except_isOk_error]
        symm
        apply except_bind_isOk_false
        intro _
        simp only [except_bind_assoc]
        apply except_bind_isOk_false
        intro _
        split_ifs <;> simp [except_throw, except_isOk_error]
      have hskf := Bool.eq_false_iff.mpr hsk
      simp only [hsXf, hsYf, hskf, Bool.false_or, Bool.false_eq_true, ↓reduceIte,
        simulateQ_bind, Id.run_bind, except_pure_bind]
      have htr0 := spartanInitTranscript_matches ops hOps shape hTr U
      have htau := hOps.squeezeArray htr0 "outer_tau" shape.numRoundsX
      dsimp only at htau ⊢
      rw [htau.1]
      set tauB := squeezeArr (SpartanCore.initTranscript ops shape btr U) "outer_tau" shape.numRoundsX
      have hOut := romVerifySumcheckRounds_eq hOps (fun p : UniPolyDeg3 Scalar => #[p.c0, p.c2, p.c3])
        UniPolyDeg3.eval "outer" pf.outerProof.polys 0 0
        (Array.emptyWithCapacity shape.numRoundsX) htau.2
      dsimp only at hOut
      rw [hOut.1, hOut.2.1]
      split_ifs with heOut
      · simp [simulateQ_pure, Id.run_pure, except_throw, except_isOk_error]
      · simp only [except_pure_bind, simulateQ_bind, Id.run_bind]
        set outB := Sumcheck.verifyRoundsAux (fun p : UniPolyDeg3 Scalar => #[p.c0, p.c2, p.c3])
          UniPolyDeg3.eval "outer" pf.outerProof.polys 0 0
          (Array.emptyWithCapacity shape.numRoundsX) tauB.2
        have htr2' := hOps.absorbScalarArray hOut.2.2 "outer_evals" #[pf.vA, pf.vB, pf.vC, pf.vE]
        have hIn := hOps.squeeze htr2' "inner_r"
        dsimp only at hIn ⊢
        rw [hIn.1]
        set sqIn := TranscriptField.squeeze (F := Scalar)
          (TranscriptField.absorbArray outB.2.2 "outer_evals" #[pf.vA, pf.vB, pf.vC, pf.vE]) "inner_r"
        have hInn := romVerifySumcheckRounds_eq hOps (fun p : UniPolyDeg2 Scalar => #[p.c0, p.c2])
          UniPolyDeg2.eval "inner" pf.innerProof.polys 0
          (pf.vA + sqIn.1 * pf.vB + sqIn.1 * sqIn.1 * pf.vC)
          (Array.emptyWithCapacity shape.numRoundsY) hIn.2
        dsimp only at hInn
        rw [hInn.1, hInn.2.1]
        split_ifs with hry heIn
        · simp [simulateQ_pure, Id.run_pure, except_throw, except_isOk_error]
        · simp only [except_pure_bind, simulateQ_bind, Id.run_bind]
          set innB := Sumcheck.verifyRoundsAux (fun p : UniPolyDeg2 Scalar => #[p.c0, p.c2])
            UniPolyDeg2.eval "inner" pf.innerProof.polys 0
            (pf.vA + sqIn.1 * pf.vB + sqIn.1 * sqIn.1 * pf.vC)
            (Array.emptyWithCapacity shape.numRoundsY) sqIn.2
          have htr4' := hOps.absorbScalar hInn.2.2 "inner_vW" pf.vW
          have hBat := hOps.squeeze htr4' "batch_beta"
          dsimp only at hBat ⊢
          rw [hBat.1]
          set sqBat := TranscriptField.squeeze (F := Scalar)
            (TranscriptField.absorb innB.2.2 "inner_vW" pf.vW) "batch_beta"
          have hBatR := romVerifySumcheckRounds_eq hOps
            (fun p : UniPolyDeg2 Scalar => #[p.c0, p.c2]) UniPolyDeg2.eval "batch"
            pf.batchProof.polys 0 (pf.vW + sqBat.1 * pf.vE)
            (Array.emptyWithCapacity shape.numRoundsK) hBat.2
          dsimp only at hBatR
          rw [hBatR.1, hBatR.2.1]
          split_ifs with heBat
          · simp [simulateQ_pure, Id.run_pure, except_throw, except_isOk_error]
          · simp only [except_pure_bind, simulateQ_bind, Id.run_bind]
            have htr6' := hOps.absorbScalarArray hBatR.2.2 "batch_evals" #[pf.wU, pf.eU]
            have hAlpha := hOps.squeeze htr6' "ipa_alpha"
            dsimp only at hAlpha ⊢
            rw [hAlpha.1]
            suffices ∀ (rtr7 : ROTranscript) (btr7 : ByteTranscript), ROMatchesByte rtr7 btr7 →
                ∀ (comb : Affine) (rPt : Array Scalar) (vEv : Scalar),
                (simulateQ concreteSha256Impl
                  (romVerifyIPA ops.ipaOps trOps side deriveU? (ops.ckGensSize ck)
                    (ckH ck) (commitChecked ck) rtr7 comb rPt vEv pf.ipaProof)).run.isOk =
                  (IPACore.verifyWith ops.ipaOps side deriveU? (ops.ckGensSize ck)
                    (ckH ck) (commitChecked ck) btr7 comb rPt vEv pf.ipaProof).isOk from
              this _ _ hAlpha.2 _ _ _
            intro rtr7 btr7 h7 comb rPt vEv
            have hIpa := romVerifyIPA_eq ops.ipaOps hOps side deriveU? (ops.ckGensSize ck)
              (ckH ck) (commitChecked ck) h7 comb rPt vEv pf.ipaProof
            dsimp only at hIpa
            cases hresB : IPACore.verifyWith ops.ipaOps side deriveU? (ops.ckGensSize ck)
                (ckH ck) (commitChecked ck) btr7 comb rPt vEv pf.ipaProof with
            | error _ => rw [hresB] at hIpa; simp [hIpa, except_isOk_error]
            | ok btr8 =>
                rw [hresB] at hIpa
                rcases hIpa with ⟨rtr8, hr8, _⟩
                rw [hr8]
                rfl
        · simp [simulateQ_pure, Id.run_pure, except_throw, except_isOk_error]

private theorem checkProveInputs_ok_inv {Affine Jacobian Scalar CK Inst : Type} [Zero Scalar]
    (ops : SpartanOps Affine Jacobian Scalar CK Inst) (side : String)
    (shape : R1CSShape Scalar) (ck : CK) (U : Inst) (W : RelaxedR1CSWitness Scalar)
    (hchk : SpartanCore.checkProveInputs ops side shape ck U W = .ok ()) :
    shape.isWellFormed = true ∧ (ops.instX U).size = shape.numPub ∧
      W.W.size = shape.numAux ∧ W.E.size = shape.numCons := by
  unfold SpartanCore.checkProveInputs at hchk
  simp only [except_throw, except_pure, except_error_bind] at hchk
  split_ifs at hchk
  simp only [Bool.not_eq_false, Bool.not_eq_true', bne_iff_ne, ne_eq, not_not] at *
  exact ⟨‹_›, ‹_›, ‹_›, ‹_›⟩

private theorem romProveSpartanStage4_eq {Affine Jacobian Scalar CK Inst : Type}
    [FieldModel Scalar] [TranscriptField Scalar]
    (ops : SpartanOps Affine Jacobian Scalar CK Inst)
    {trOps : ROTranscriptOps Scalar Affine}
    {squeezeArr : ByteTranscript → String → Nat → Array Scalar × ByteTranscript}
    (hOps : ROOpsMatchesByte trOps ops.ipaOps.absorbPoint squeezeArr)
    (side : String) (deriveU? : Option Affine)
    (ckGens : CK → Array Affine) (ckH : CK → Affine)
    (ck : CK) (U : Inst) (W : RelaxedR1CSWitness Scalar) (rnd : IPARandomness Scalar)
    {tr6R : ROTranscript} {btr6 : ByteTranscript} (h6 : ROMatchesByte tr6R btr6)
    (outerP : SumcheckProofDeg3 Scalar) (innerP batchP : SumcheckProofDeg2 Scalar)
    (vAR vBR vCR vER vW_ wUR eUR vAB vBB vCB vEB wUB eUB : Scalar)
    (hvA : vAR = vAB) (hvB : vBR = vBB) (hvC : vCR = vCB) (hvE : vER = vEB)
    (hwU : wUR = wUB) (heU : eUR = eUB)
    (rU : Array Scalar) (wPadK ePadK : Array Scalar) :
    let res := (simulateQ concreteSha256Impl (do
      let tr6' := trOps.absorbScalarArray tr6R "batch_evals" #[wUR, eUR]
      let (alpha, tr7) ← trOps.squeeze tr6' "ipa_alpha"
      let cComb := SpartanCore.combineCommitments ops.ipaOps (ops.instCommW U) (ops.instCommE U) alpha
      let ipaRes ← romProveIPA ops.ipaOps trOps deriveU? (ckGens ck) (ckH ck) tr7 cComb rU
        (wUR + alpha * eUR) (vecAddScaled wPadK ePadK alpha) (W.rW + alpha * W.rE) rnd
      let .ok (ipaProof, tr8) := ipaRes | return .error "romProveSpartan: IPA failed"
      return .ok ((⟨outerP, vAR, vBR, vCR, vER, innerP, vW_, batchP, wUR, eUR, ipaProof⟩ :
        RelaxedR1CSSNARK Affine Scalar), tr8) :
        OracleComp Sha256ROSpec (Except String (RelaxedR1CSSNARK Affine Scalar × ROTranscript)))).run
    match (do
      let tr6' := TranscriptField.absorbArray btr6 "batch_evals" #[wUB, eUB]
      let (alpha, tr7) := TranscriptField.squeeze tr6' "ipa_alpha"
      let c := SpartanCore.combineCommitments ops.ipaOps (ops.instCommW U) (ops.instCommE U) alpha
      let (ipaProof, tr8) ← IPACore.proveWith ops.ipaOps side deriveU? (ckGens ck) (ckH ck)
        tr7 c rU (wUB + alpha * eUB) (vecAddScaled wPadK ePadK alpha) (W.rW + alpha * W.rE) rnd
      pure (({
        outerProof := outerP, vA := vAB, vB := vBB, vC := vCB, vE := vEB,
        innerProof := innerP, vW := vW_, batchProof := batchP,
        wU := wUB, eU := eUB, ipaProof } : RelaxedR1CSSNARK Affine Scalar), tr8) :
        Except String (RelaxedR1CSSNARK Affine Scalar × ByteTranscript)) with
    | .error _ => res.isOk = false
    | .ok (snark, btr') => ∃ rtr', res = .ok (snark, rtr') ∧ ROMatchesByte rtr' btr' := by
  subst hvA hvB hvC hvE hwU heU
  dsimp only
  simp only [simulateQ_bind, Id.run_bind]
  have hAlpha := hOps.squeeze (hOps.absorbScalarArray h6 "batch_evals" #[wUR, eUR]) "ipa_alpha"
  dsimp only at hAlpha ⊢
  rw [hAlpha.1]
  let sqAlphaB := TranscriptField.squeeze (F := Scalar)
    (TranscriptField.absorbArray btr6 "batch_evals" #[wUR, eUR]) "ipa_alpha"
  let cComb := SpartanCore.combineCommitments ops.ipaOps (ops.instCommW U) (ops.instCommE U) sqAlphaB.1
  have hIpa := romProveIPA_eq ops.ipaOps hOps side deriveU? (ckGens ck) (ckH ck) hAlpha.2
    cComb rU (wUR + sqAlphaB.1 * eUR) (vecAddScaled wPadK ePadK sqAlphaB.1) (W.rW + sqAlphaB.1 * W.rE) rnd
  dsimp only at hIpa
  cases hresB : IPACore.proveWith ops.ipaOps side deriveU? (ckGens ck) (ckH ck)
      sqAlphaB.2 cComb rU (wUR + sqAlphaB.1 * eUR) (vecAddScaled wPadK ePadK sqAlphaB.1)
      (W.rW + sqAlphaB.1 * W.rE) rnd with
  | error _ =>
      rw [hresB] at hIpa
      dsimp only [cComb, sqAlphaB] at hresB hIpa
      simp only [except_error_bind]
      cases hresR : (simulateQ concreteSha256Impl
          (romProveIPA ops.ipaOps trOps deriveU? (ckGens ck) (ckH ck)
            (simulateQ concreteSha256Impl (trOps.squeeze (trOps.absorbScalarArray tr6R "batch_evals" #[wUR, eUR]) "ipa_alpha")).run.2
            (SpartanCore.combineCommitments ops.ipaOps (ops.instCommW U) (ops.instCommE U)
              (TranscriptField.squeeze (F := Scalar) (TranscriptField.absorbArray btr6 "batch_evals" #[wUR, eUR]) "ipa_alpha").1)
            rU
            (wUR + (TranscriptField.squeeze (F := Scalar) (TranscriptField.absorbArray btr6 "batch_evals" #[wUR, eUR]) "ipa_alpha").1 * eUR)
            (vecAddScaled wPadK ePadK
              (TranscriptField.squeeze (F := Scalar) (TranscriptField.absorbArray btr6 "batch_evals" #[wUR, eUR]) "ipa_alpha").1)
            (W.rW + (TranscriptField.squeeze (F := Scalar) (TranscriptField.absorbArray btr6 "batch_evals" #[wUR, eUR]) "ipa_alpha").1 * W.rE)
            rnd)).run with
      | error _ => dsimp only; simp [simulateQ_pure, Id.run_pure, except_isOk_error]
      | ok _ => rw [hresR] at hIpa; contradiction
  | ok p =>
      rcases p with ⟨ipaPf, btr8⟩
      rw [hresB] at hIpa
      rcases hIpa with ⟨rtr8, hresR, htr8⟩
      dsimp only [cComb, sqAlphaB] at hresR
      simp only [except_ok_bind]
      rw [hresR]
      dsimp only
      simp only [simulateQ_pure, Id.run_pure, except_pure]
      exact ⟨_, rfl, htr8⟩

private theorem romProveSpartanStage3_eq {Affine Jacobian Scalar CK Inst : Type}
    [FieldModel Scalar] [TranscriptField Scalar]
    (ops : SpartanOps Affine Jacobian Scalar CK Inst)
    {trOps : ROTranscriptOps Scalar Affine}
    {squeezeArr : ByteTranscript → String → Nat → Array Scalar × ByteTranscript}
    (hOps : ROOpsMatchesByte trOps ops.ipaOps.absorbPoint squeezeArr)
    (side : String) (deriveU? : Option Affine)
    (ckGens : CK → Array Affine) (ckH : CK → Affine)
    (shape : R1CSShape Scalar) (ck : CK) (U : Inst) (W : RelaxedR1CSWitness Scalar)
    (rnd : IPARandomness Scalar)
    (hk : shape.ipaKeySize = 2 ^ shape.numRoundsK ∧ shape.paddedCons ≤ shape.ipaKeySize ∧
      shape.paddedVarsHalf ≤ shape.ipaKeySize ∧ 2 ≤ shape.ipaKeySize ∧
      shape.numRoundsX ≤ shape.numRoundsK ∧ shape.numRoundsW ≤ shape.numRoundsK ∧ 1 ≤ shape.numRoundsK)
    (hWle : W.W.size ≤ shape.paddedVarsHalf) (hEle : W.E.size ≤ shape.paddedCons)
    {tr4R : ROTranscript} {btr4 : ByteTranscript} (h4 : ROMatchesByte tr4R btr4)
    (outerP : SumcheckProofDeg3 Scalar) (rX : Array Scalar) (hrXsz : rX.size = shape.numRoundsX)
    (vAR vBR vCR vER vAB vBB vCB vEB : Scalar)
    (hvA : vAR = vAB) (hvB : vBR = vBB) (hvC : vCR = vCB) (hvE : vER = vEB)
    (innerP : SumcheckProofDeg2 Scalar) (r'Y : Array Scalar) (hr'Ysz : r'Y.size = shape.numRoundsW) :
    let vW := MLE.eval (MLE.padPow2Zero W.W shape.paddedVarsHalf) r'Y
    let res := (simulateQ concreteSha256Impl (do
      let tr4' := trOps.absorbScalar tr4R "inner_vW" vW
      let (beta, tr5) ← trOps.squeeze tr4' "batch_beta"
      let wPadK := MLE.padPow2Zero W.W shape.ipaKeySize
      let ePadK := MLE.padPow2Zero W.E shape.ipaKeySize
      let batchRound := fun (st : Array Scalar × Array Scalar × Array Scalar × Array Scalar) (half : Nat) =>
        let (cw, ce, cbW, cbE) := st
        let (y0, y1, y2) := Sumcheck.batchRoundEvals cw ce cbW cbE beta half 0 0 0 0
        UniPolyDeg2.fromEvals y0 y1 y2
      let batchBind := fun (st : Array Scalar × Array Scalar × Array Scalar × Array Scalar) (rj : Scalar) =>
        let (cw, ce, cbW, cbE) := st
        (MLE.bindFirst cw rj, MLE.bindFirst ce rj, MLE.bindFirst cbW rj, MLE.bindFirst cbE rj)
      let (batchPolys, rU, (wF, eF', _, _), tr6) ← romProveSumcheckRounds trOps
        batchRound (fun p => #[p.c0, p.c2]) batchBind "batch" shape.numRoundsK 0 tr5
        (wPadK, ePadK, EqPoly.evals (MLE.liftPointMSB shape.numRoundsK r'Y),
          EqPoly.evals (MLE.liftPointMSB shape.numRoundsK rX))
        (Array.emptyWithCapacity shape.numRoundsK) (Array.emptyWithCapacity shape.numRoundsK)
      let wU := wF.getD 0 0; let eU := eF'.getD 0 0
      let tr6' := trOps.absorbScalarArray tr6 "batch_evals" #[wU, eU]
      let (alpha, tr7) ← trOps.squeeze tr6' "ipa_alpha"
      let cComb := SpartanCore.combineCommitments ops.ipaOps (ops.instCommW U) (ops.instCommE U) alpha
      let ipaRes ← romProveIPA ops.ipaOps trOps deriveU? (ckGens ck) (ckH ck) tr7 cComb rU
        (wU + alpha * eU) (vecAddScaled wPadK ePadK alpha) (W.rW + alpha * W.rE) rnd
      let .ok (ipaProof, tr8) := ipaRes | return .error "romProveSpartan: IPA failed"
      return .ok ((⟨outerP, vAR, vBR, vCR, vER, innerP, vW, ⟨batchPolys⟩, wU, eU, ipaProof⟩ :
        RelaxedR1CSSNARK Affine Scalar), tr8) :
        OracleComp Sha256ROSpec (Except String (RelaxedR1CSSNARK Affine Scalar × ROTranscript)))).run
    match (do
      let tr4' := TranscriptField.absorb btr4 "inner_vW" vW
      let rHatW := MLE.liftPointMSB shape.numRoundsK r'Y
      let rHatE := MLE.liftPointMSB shape.numRoundsK rX
      let (beta, tr5) := TranscriptField.squeeze tr4' "batch_beta"
      let wPadK := MLE.padPow2Zero W.W shape.ipaKeySize
      let ePadK := MLE.padPow2Zero W.E shape.ipaKeySize
      let bW := EqPoly.evals rHatW
      let bE := EqPoly.evals rHatE
      let (batchProof, rU, wU, eU, tr6) ←
        Sumcheck.proveBatchDeg2 tr5 "batch" shape.numRoundsK wPadK ePadK bW bE beta
      let tr6' := TranscriptField.absorbArray tr6 "batch_evals" #[wU, eU]
      let (alpha, tr7) := TranscriptField.squeeze tr6' "ipa_alpha"
      let c := SpartanCore.combineCommitments ops.ipaOps (ops.instCommW U) (ops.instCommE U) alpha
      let vU := wU + alpha * eU
      let aVec := vecAddScaled wPadK ePadK alpha
      let rA := W.rW + alpha * W.rE
      let (ipaProof, tr8) ← IPACore.proveWith ops.ipaOps side deriveU? (ckGens ck) (ckH ck) tr7 c rU vU aVec rA rnd
      pure (({
        outerProof := outerP, vA := vAB, vB := vBB, vC := vCB, vE := vEB,
        innerProof := innerP, vW, batchProof, wU, eU, ipaProof } : RelaxedR1CSSNARK Affine Scalar), tr8) :
        Except String (RelaxedR1CSSNARK Affine Scalar × ByteTranscript)) with
    | .error _ => res.isOk = false
    | .ok (snark, btr') => ∃ rtr', res = .ok (snark, rtr') ∧ ROMatchesByte rtr' btr' := by
  dsimp only
  unfold Sumcheck.proveBatchDeg2
  simp only [simulateQ_bind, Id.run_bind]
  let vW := MLE.eval (MLE.padPow2Zero W.W shape.paddedVarsHalf) r'Y
  have hBat := hOps.squeeze (hOps.absorbScalar h4 "inner_vW" vW) "batch_beta"
  dsimp only at hBat ⊢
  rw [hBat.1]
  let sqBat := TranscriptField.squeeze (F := Scalar) (TranscriptField.absorb btr4 "inner_vW" vW) "batch_beta"
  have hwK : (MLE.padPow2Zero W.W shape.ipaKeySize).size = 2 ^ shape.numRoundsK := by
    rw [MLE.padPow2Zero_size, max_eq_right (le_trans hWle hk.2.2.1), hk.1]
  have heK : (MLE.padPow2Zero W.E shape.ipaKeySize).size = 2 ^ shape.numRoundsK := by
    rw [MLE.padPow2Zero_size, max_eq_right (le_trans hEle hk.2.1), hk.1]
  have hbW : (EqPoly.evals (MLE.liftPointMSB shape.numRoundsK r'Y)).size = 2 ^ shape.numRoundsK := by
    rw [EqPoly.evals_size, MLE.liftPointMSB_size _ _ (hr'Ysz ▸ hk.2.2.2.2.2.1)]
  have hbE : (EqPoly.evals (MLE.liftPointMSB shape.numRoundsK rX)).size = 2 ^ shape.numRoundsK := by
    rw [EqPoly.evals_size, MLE.liftPointMSB_size _ _ (hrXsz ▸ hk.2.2.2.2.1)]
  simp only [hwK, heK, hbW, hbE, checkArrayLen_ok, except_ok_bind]
  let wPadK := MLE.padPow2Zero W.W shape.ipaKeySize
  let ePadK := MLE.padPow2Zero W.E shape.ipaKeySize
  let stBat := (wPadK, ePadK, EqPoly.evals (MLE.liftPointMSB shape.numRoundsK r'Y),
    EqPoly.evals (MLE.liftPointMSB shape.numRoundsK rX))
  let batchRound := fun (x : Array Scalar × Array Scalar × Array Scalar × Array Scalar) (half : Nat) =>
    UniPolyDeg2.fromEvals
      (Sumcheck.batchRoundEvals x.1 x.2.1 x.2.2.1 x.2.2.2 sqBat.1 half 0 0 0 0).1
      (Sumcheck.batchRoundEvals x.1 x.2.1 x.2.2.1 x.2.2.2 sqBat.1 half 0 0 0 0).2.1
      (Sumcheck.batchRoundEvals x.1 x.2.1 x.2.2.1 x.2.2.2 sqBat.1 half 0 0 0 0).2.2
  let batchBind := fun (x : Array Scalar × Array Scalar × Array Scalar × Array Scalar) (rj : Scalar) =>
    (MLE.bindFirst x.1 rj, MLE.bindFirst x.2.1 rj, MLE.bindFirst x.2.2.1 rj, MLE.bindFirst x.2.2.2 rj)
  have hBatR := romProveSumcheckRounds_eq hOps "Sumcheck.proveBatchDeg2"
    (fun x exp => match x with
      | (cw, ce, cbW, cbE) => cw.size == exp && ce.size == exp && cbW.size == exp && cbE.size == exp)
    batchRound (fun p : UniPolyDeg2 Scalar => #[p.c0, p.c2]) batchBind
    (fun x k => x.1.size = 2 ^ k ∧ x.2.1.size = 2 ^ k ∧ x.2.2.1.size = 2 ^ k ∧ x.2.2.2.size = 2 ^ k)
    (fun ⟨_, _, _, _⟩ k h => by
      have : 2 * 2 ^ k = 2 ^ (k + 1) := by rw [Nat.pow_succ]; omega
      simp [h.1, h.2.1, h.2.2.1, h.2.2.2, this])
    (fun ⟨_, _, _, _⟩ k rj h => by
      have h2 : 2 ^ (k + 1) / 2 = 2 ^ k := by rw [Nat.pow_succ]; omega
      simp [batchBind, MLE.bindFirst_size, h.1, h.2.1, h.2.2.1, h.2.2.2, h2])
    "batch" shape.numRoundsK 0 (Nat.zero_le _) hBat.2 stBat ⟨hwK, heK, hbW, hbE⟩
    (Array.emptyWithCapacity shape.numRoundsK) (Array.emptyWithCapacity shape.numRoundsK)
  rcases hBatR with ⟨btr6, hBatOk, htr6, hvBat, _, _⟩
  rw [hBatOk]
  simp only [except_ok_bind, Nat.pow_zero] at hvBat ⊢
  generalize hBatEq : (simulateQ concreteSha256Impl (romProveSumcheckRounds trOps
    batchRound (fun p : UniPolyDeg2 Scalar => #[p.c0, p.c2]) batchBind
    "batch" shape.numRoundsK 0
    (simulateQ concreteSha256Impl (trOps.squeeze (trOps.absorbScalar tr4R "inner_vW" vW) "batch_beta")).run.2
    stBat (Array.emptyWithCapacity shape.numRoundsK) (Array.emptyWithCapacity shape.numRoundsK))).run =
      batR at htr6 hvBat ⊢
  have haBP := Nat.lt_of_lt_of_eq Nat.zero_lt_one hvBat.1.symm
  have hbBP := Nat.lt_of_lt_of_eq Nat.zero_lt_one hvBat.2.1.symm
  simp only [haBP, hbBP, ↓reduceDIte, except_pure_bind]
  have h := romProveSpartanStage4_eq ops hOps side deriveU? ckGens ckH ck U W rnd htr6
    outerP innerP ⟨batR.1⟩ vAR vBR vCR vER vW
    (batR.2.2.1.1.getD 0 0) (batR.2.2.1.2.1.getD 0 0)
    vAB vBB vCB vEB (batR.2.2.1.1[0]) (batR.2.2.1.2.1[0]) hvA hvB hvC hvE
    (by dsimp only [Array.getD]; exact dite_eq_left haBP)
    (by dsimp only [Array.getD]; exact dite_eq_left hbBP)
    batR.2.1 wPadK ePadK
  dsimp only at h
  simp only [simulateQ_bind, Id.run_bind] at h
  exact h

private theorem romProveSpartanStage2_eq {Affine Jacobian Scalar CK Inst : Type}
    [FieldModel Scalar] [TranscriptField Scalar]
    (ops : SpartanOps Affine Jacobian Scalar CK Inst)
    {trOps : ROTranscriptOps Scalar Affine}
    {squeezeArr : ByteTranscript → String → Nat → Array Scalar × ByteTranscript}
    (hOps : ROOpsMatchesByte trOps ops.ipaOps.absorbPoint squeezeArr)
    (side : String) (deriveU? : Option Affine)
    (ckGens : CK → Array Affine) (ckH : CK → Affine)
    (shape : R1CSShape Scalar) (ck : CK) (U : Inst) (W : RelaxedR1CSWitness Scalar)
    (rnd : IPARandomness Scalar)
    (hx : (ops.instX U).size = shape.numPub) (hW : W.W.size = shape.numAux)
    (hk : shape.ipaKeySize = 2 ^ shape.numRoundsK ∧ shape.paddedCons ≤ shape.ipaKeySize ∧
      shape.paddedVarsHalf ≤ shape.ipaKeySize ∧ 2 ≤ shape.ipaKeySize ∧
      shape.numRoundsX ≤ shape.numRoundsK ∧ shape.numRoundsW ≤ shape.numRoundsK ∧ 1 ≤ shape.numRoundsK)
    (hWle : W.W.size ≤ shape.paddedVarsHalf) (hEle : W.E.size ≤ shape.paddedCons)
    {tr2R : ROTranscript} {btr2 : ByteTranscript} (h2 : ROMatchesByte tr2R btr2)
    (outerP : SumcheckProofDeg3 Scalar) (rX : Array Scalar) (hrXsz : rX.size = shape.numRoundsX)
    (aF bF cF eF : Array Scalar)
    (haP : 0 < aF.size) (hbP : 0 < bF.size) (hcP : 0 < cF.size) (heP : 0 < eF.size) :
    let res := (simulateQ concreteSha256Impl (do
      let tr2' := trOps.absorbScalarArray tr2R "outer_evals"
        #[aF.getD 0 0, bF.getD 0 0, cF.getD 0 0, eF.getD 0 0]
      let (rIn, tr3) ← trOps.squeeze tr2' "inner_r"
      let innerRound := fun (st : Array Scalar × Array Scalar) (half : Nat) =>
        let (y0, y1, y2) := Sumcheck.productRoundEvals st.1 st.2 half 0 0 0 0
        UniPolyDeg2.fromEvals y0 y1 y2
      let innerBind := fun (st : Array Scalar × Array Scalar) (rj : Scalar) =>
        (MLE.bindFirst st.1 rj, MLE.bindFirst st.2 rj)
      let (innerPolys, rY, _, tr4) ← romProveSumcheckRounds trOps
        innerRound (fun p => #[p.c0, p.c2]) innerBind "inner" shape.numRoundsY 0 tr3
        (MLE.buildBoundMatrixRowComb shape (EqPoly.evals rX) rIn,
          MLE.assembleSplitZ shape W.W (ops.instU U) (ops.instX U))
        (Array.emptyWithCapacity shape.numRoundsY) (Array.emptyWithCapacity shape.numRoundsY)
      let r'Y := rY.extract 1 rY.size
      let vW := MLE.eval (MLE.padPow2Zero W.W shape.paddedVarsHalf) r'Y
      let tr4' := trOps.absorbScalar tr4 "inner_vW" vW
      let (beta, tr5) ← trOps.squeeze tr4' "batch_beta"
      let wPadK := MLE.padPow2Zero W.W shape.ipaKeySize
      let ePadK := MLE.padPow2Zero W.E shape.ipaKeySize
      let batchRound := fun (st : Array Scalar × Array Scalar × Array Scalar × Array Scalar) (half : Nat) =>
        let (cw, ce, cbW, cbE) := st
        let (y0, y1, y2) := Sumcheck.batchRoundEvals cw ce cbW cbE beta half 0 0 0 0
        UniPolyDeg2.fromEvals y0 y1 y2
      let batchBind := fun (st : Array Scalar × Array Scalar × Array Scalar × Array Scalar) (rj : Scalar) =>
        let (cw, ce, cbW, cbE) := st
        (MLE.bindFirst cw rj, MLE.bindFirst ce rj, MLE.bindFirst cbW rj, MLE.bindFirst cbE rj)
      let (batchPolys, rU, (wF, eF', _, _), tr6) ← romProveSumcheckRounds trOps
        batchRound (fun p => #[p.c0, p.c2]) batchBind "batch" shape.numRoundsK 0 tr5
        (wPadK, ePadK, EqPoly.evals (MLE.liftPointMSB shape.numRoundsK r'Y),
          EqPoly.evals (MLE.liftPointMSB shape.numRoundsK rX))
        (Array.emptyWithCapacity shape.numRoundsK) (Array.emptyWithCapacity shape.numRoundsK)
      let wU := wF.getD 0 0; let eU := eF'.getD 0 0
      let tr6' := trOps.absorbScalarArray tr6 "batch_evals" #[wU, eU]
      let (alpha, tr7) ← trOps.squeeze tr6' "ipa_alpha"
      let cComb := SpartanCore.combineCommitments ops.ipaOps (ops.instCommW U) (ops.instCommE U) alpha
      let ipaRes ← romProveIPA ops.ipaOps trOps deriveU? (ckGens ck) (ckH ck) tr7 cComb rU
        (wU + alpha * eU) (vecAddScaled wPadK ePadK alpha) (W.rW + alpha * W.rE) rnd
      let .ok (ipaProof, tr8) := ipaRes | return .error "romProveSpartan: IPA failed"
      return .ok ((⟨outerP, aF.getD 0 0, bF.getD 0 0, cF.getD 0 0, eF.getD 0 0,
        ⟨innerPolys⟩, vW, ⟨batchPolys⟩, wU, eU, ipaProof⟩ :
        RelaxedR1CSSNARK Affine Scalar), tr8) :
        OracleComp Sha256ROSpec (Except String (RelaxedR1CSSNARK Affine Scalar × ROTranscript)))).run
    match (do
      let tr2' := TranscriptField.absorbArray btr2 "outer_evals" #[aF[0], bF[0], cF[0], eF[0]]
      let (rIn, tr3) := TranscriptField.squeeze tr2' "inner_r"
      let eqRx := EqPoly.evals rX
      let mRx := MLE.buildBoundMatrixRowComb shape eqRx rIn
      let zPad := MLE.assembleSplitZ shape W.W (ops.instU U) (ops.instX U)
      let (innerProof, rY, _, _, tr4) ← Sumcheck.proveProductDeg2 tr3 "inner" shape.numRoundsY mRx zPad
      let r'Y := rY.extract 1 rY.size
      let wPadNW := MLE.padPow2Zero W.W shape.paddedVarsHalf
      let vW := MLE.eval wPadNW r'Y
      let tr4' := TranscriptField.absorb tr4 "inner_vW" vW
      let rHatW := MLE.liftPointMSB shape.numRoundsK r'Y
      let rHatE := MLE.liftPointMSB shape.numRoundsK rX
      let (beta, tr5) := TranscriptField.squeeze tr4' "batch_beta"
      let wPadK := MLE.padPow2Zero W.W shape.ipaKeySize
      let ePadK := MLE.padPow2Zero W.E shape.ipaKeySize
      let bW := EqPoly.evals rHatW
      let bE := EqPoly.evals rHatE
      let (batchProof, rU, wU, eU, tr6) ←
        Sumcheck.proveBatchDeg2 tr5 "batch" shape.numRoundsK wPadK ePadK bW bE beta
      let tr6' := TranscriptField.absorbArray tr6 "batch_evals" #[wU, eU]
      let (alpha, tr7) := TranscriptField.squeeze tr6' "ipa_alpha"
      let c := SpartanCore.combineCommitments ops.ipaOps (ops.instCommW U) (ops.instCommE U) alpha
      let vU := wU + alpha * eU
      let aVec := vecAddScaled wPadK ePadK alpha
      let rA := W.rW + alpha * W.rE
      let (ipaProof, tr8) ← IPACore.proveWith ops.ipaOps side deriveU? (ckGens ck) (ckH ck) tr7 c rU vU aVec rA rnd
      pure (({
        outerProof := outerP, vA := aF[0], vB := bF[0], vC := cF[0], vE := eF[0],
        innerProof, vW, batchProof, wU, eU, ipaProof } : RelaxedR1CSSNARK Affine Scalar), tr8) :
        Except String (RelaxedR1CSSNARK Affine Scalar × ByteTranscript)) with
    | .error _ => res.isOk = false
    | .ok (snark, btr') => ∃ rtr', res = .ok (snark, rtr') ∧ ROMatchesByte rtr' btr' := by
  have hvA : aF.getD 0 0 = aF[0] := by dsimp only [Array.getD]; exact dite_eq_left haP
  have hvB : bF.getD 0 0 = bF[0] := by dsimp only [Array.getD]; exact dite_eq_left hbP
  have hvC : cF.getD 0 0 = cF[0] := by dsimp only [Array.getD]; exact dite_eq_left hcP
  have hvE : eF.getD 0 0 = eF[0] := by dsimp only [Array.getD]; exact dite_eq_left heP
  dsimp only
  simp only [hvA, hvB, hvC, hvE]
  unfold Sumcheck.proveProductDeg2
  simp only [simulateQ_bind, Id.run_bind]
  have hIn := hOps.squeeze (hOps.absorbScalarArray h2 "outer_evals" #[aF[0], bF[0], cF[0], eF[0]]) "inner_r"
  dsimp only at hIn ⊢
  rw [hIn.1]
  set sqIn := TranscriptField.squeeze (F := Scalar)
    (TranscriptField.absorbArray btr2 "outer_evals" #[aF[0], bF[0], cF[0], eF[0]]) "inner_r"
  have hmRx : (MLE.buildBoundMatrixRowComb shape (EqPoly.evals rX) sqIn.1).size =
      2 ^ shape.numRoundsY := by
    rw [MLE.buildBoundMatrixRowComb_size, shape.two_paddedVarsHalf_eq_pow2]
  have hzPad : (MLE.assembleSplitZ shape W.W (ops.instU U) (ops.instX U)).size =
      2 ^ shape.numRoundsY := by
    unfold MLE.assembleSplitZ
    have hp := shape.paddedVarsHalf_eq_pow2; have h2 := shape.two_paddedVarsHalf_eq_pow2
    simp only [Array.size_append, MLE.padPow2Zero_size, hW, hx, List.size_toArray,
      List.length_cons, List.length_nil, zero_add]; omega
  simp only [hmRx, hzPad, checkArrayLen_ok, except_ok_bind]
  let stIn := (MLE.buildBoundMatrixRowComb shape (EqPoly.evals rX) sqIn.1,
    MLE.assembleSplitZ shape W.W (ops.instU U) (ops.instX U))
  let innerRound := fun (x : Array Scalar × Array Scalar) (half : Nat) =>
    UniPolyDeg2.fromEvals
      (Sumcheck.productRoundEvals x.1 x.2 half 0 0 0 0).1
      (Sumcheck.productRoundEvals x.1 x.2 half 0 0 0 0).2.1
      (Sumcheck.productRoundEvals x.1 x.2 half 0 0 0 0).2.2
  let innerBind := fun (x : Array Scalar × Array Scalar) (rj : Scalar) =>
    (MLE.bindFirst x.1 rj, MLE.bindFirst x.2 rj)
  have hInn := romProveSumcheckRounds_eq hOps "Sumcheck.proveProductDeg2"
    (fun x exp => match x with | (curA, curB) => curA.size == exp && curB.size == exp)
    innerRound (fun p : UniPolyDeg2 Scalar => #[p.c0, p.c2]) innerBind
    (fun x k => x.1.size = 2 ^ k ∧ x.2.size = 2 ^ k)
    (fun ⟨_, _⟩ k h => by
      have : 2 * 2 ^ k = 2 ^ (k + 1) := by rw [Nat.pow_succ]; omega
      simp [h.1, h.2, this])
    (fun ⟨_, _⟩ k rj h => by
      have h2 : 2 ^ (k + 1) / 2 = 2 ^ k := by rw [Nat.pow_succ]; omega
      simp [innerBind, MLE.bindFirst_size, h.1, h.2, h2])
    "inner" shape.numRoundsY 0 (Nat.zero_le _) hIn.2 stIn ⟨hmRx, hzPad⟩
    (Array.emptyWithCapacity shape.numRoundsY) (Array.emptyWithCapacity shape.numRoundsY)
  rcases hInn with ⟨btr4, hInOk, htr4, hvInn, _, hrYsz⟩
  rw [hInOk]
  simp only [except_ok_bind, Nat.pow_zero] at hvInn ⊢
  generalize hInEq : (simulateQ concreteSha256Impl (romProveSumcheckRounds trOps
    innerRound (fun p : UniPolyDeg2 Scalar => #[p.c0, p.c2]) innerBind
    "inner" shape.numRoundsY 0
    (simulateQ concreteSha256Impl (trOps.squeeze (trOps.absorbScalarArray tr2R "outer_evals" #[aF[0], bF[0], cF[0], eF[0]]) "inner_r")).run.2
    stIn (Array.emptyWithCapacity shape.numRoundsY) (Array.emptyWithCapacity shape.numRoundsY))).run =
      inR at htr4 hvInn hrYsz ⊢
  have haInP := Nat.lt_of_lt_of_eq Nat.zero_lt_one hvInn.1.symm
  have hbInP := Nat.lt_of_lt_of_eq Nat.zero_lt_one hvInn.2.symm
  simp only [haInP, hbInP, ↓reduceDIte, except_pure_bind]
  have hrYsz' : (inR.2.1.extract 1 inR.2.1.size).size = shape.numRoundsW := by
    have hs : inR.2.1.size = shape.numRoundsY := by simpa using hrYsz
    simp [hs, R1CSShape.numRoundsY]
  have h := romProveSpartanStage3_eq ops hOps side deriveU? ckGens ckH shape ck U W rnd hk hWle hEle
    htr4 outerP rX hrXsz (aF[0]) (bF[0]) (cF[0]) (eF[0]) (aF[0]) (bF[0]) (cF[0]) (eF[0]) rfl rfl rfl rfl
    ⟨inR.1⟩ (inR.2.1.extract 1 inR.2.1.size) hrYsz'
  dsimp only at h
  simp only [simulateQ_bind, Id.run_bind] at h
  exact h

private theorem romProveSpartanStage1_eq {Affine Jacobian Scalar CK Inst : Type}
    [FieldModel Scalar] [TranscriptField Scalar]
    (ops : SpartanOps Affine Jacobian Scalar CK Inst)
    {trOps : ROTranscriptOps Scalar Affine}
    {squeezeArr : ByteTranscript → String → Nat → Array Scalar × ByteTranscript}
    (hOps : ROOpsMatchesByte trOps ops.ipaOps.absorbPoint squeezeArr)
    (side : String) (deriveU? : Option Affine)
    (ckGens : CK → Array Affine) (ckH : CK → Affine)
    (shape : R1CSShape Scalar) (ck : CK) (U : Inst) (W : RelaxedR1CSWitness Scalar)
    (rnd : IPARandomness Scalar)
    (hx : (ops.instX U).size = shape.numPub) (hW : W.W.size = shape.numAux)
    (hab : shape.r1cs.a.size = shape.r1cs.b.size)
    (hac : shape.r1cs.a.size = shape.r1cs.c.size)
    (hk : shape.ipaKeySize = 2 ^ shape.numRoundsK ∧ shape.paddedCons ≤ shape.ipaKeySize ∧
      shape.paddedVarsHalf ≤ shape.ipaKeySize ∧ 2 ≤ shape.ipaKeySize ∧
      shape.numRoundsX ≤ shape.numRoundsK ∧ shape.numRoundsW ≤ shape.numRoundsK ∧ 1 ≤ shape.numRoundsK)
    (hcons : shape.paddedCons = 2 ^ shape.numRoundsX ∧ shape.numCons ≤ shape.paddedCons ∧ 2 ≤ shape.paddedCons)
    (hWle : W.W.size ≤ shape.paddedVarsHalf) (hEle : W.E.size ≤ shape.paddedCons)
    {tr1R : ROTranscript} {btr1 : ByteTranscript} (h1 : ROMatchesByte tr1R btr1)
    {tauR : Array Scalar} (tauB : Array Scalar)
    (htauEq : tauR = tauB) (htauSz : tauB.size = shape.numRoundsX) :
    let res := (simulateQ concreteSha256Impl (do
      let q := EqPoly.evals tauR
      let z := R1CSShape.assembleRelaxed W.W (ops.instU U) (ops.instX U)
      let (az, bz, cz) := shape.mulVecABC z
      let azP := MLE.padPow2Zero az shape.paddedCons
      let bzP := MLE.padPow2Zero bz shape.paddedCons
      let czP := MLE.padPow2Zero cz shape.paddedCons
      let eP := MLE.padPow2Zero W.E shape.paddedCons
      let outerRound := fun (st : Array Scalar × Array Scalar × Array Scalar × Array Scalar × Array Scalar) (half : Nat) =>
        let (cq, ca, cb, cc, ce) := st
        let (y0, y1, y2, y3) := Sumcheck.outerRoundEvals cq ca cb cc ce (ops.instU U) half 0 0 0 0 0
        UniPolyDeg3.fromEvals y0 y1 y2 y3
      let outerBind := fun (st : Array Scalar × Array Scalar × Array Scalar × Array Scalar × Array Scalar) (rj : Scalar) =>
        let (cq, ca, cb, cc, ce) := st
        (MLE.bindFirst cq rj, MLE.bindFirst ca rj, MLE.bindFirst cb rj, MLE.bindFirst cc rj, MLE.bindFirst ce rj)
      let (outerPolys, rX, (_, aF, bF, cF, eF), tr2) ← romProveSumcheckRounds trOps
        outerRound (fun p => #[p.c0, p.c2, p.c3]) outerBind "outer" shape.numRoundsX 0 tr1R
        (q, azP, bzP, czP, eP)
        (Array.emptyWithCapacity shape.numRoundsX) (Array.emptyWithCapacity shape.numRoundsX)
      let vA := aF.getD 0 0; let vB := bF.getD 0 0; let vC := cF.getD 0 0; let vE := eF.getD 0 0
      let outerProof : SumcheckProofDeg3 Scalar := ⟨outerPolys⟩
      let tr2' := trOps.absorbScalarArray tr2 "outer_evals" #[vA, vB, vC, vE]
      let (rIn, tr3) ← trOps.squeeze tr2' "inner_r"
      let innerRound := fun (st : Array Scalar × Array Scalar) (half : Nat) =>
        let (y0, y1, y2) := Sumcheck.productRoundEvals st.1 st.2 half 0 0 0 0
        UniPolyDeg2.fromEvals y0 y1 y2
      let innerBind := fun (st : Array Scalar × Array Scalar) (rj : Scalar) =>
        (MLE.bindFirst st.1 rj, MLE.bindFirst st.2 rj)
      let (innerPolys, rY, _, tr4) ← romProveSumcheckRounds trOps
        innerRound (fun p => #[p.c0, p.c2]) innerBind "inner" shape.numRoundsY 0 tr3
        (MLE.buildBoundMatrixRowComb shape (EqPoly.evals rX) rIn,
          MLE.assembleSplitZ shape W.W (ops.instU U) (ops.instX U))
        (Array.emptyWithCapacity shape.numRoundsY) (Array.emptyWithCapacity shape.numRoundsY)
      let r'Y := rY.extract 1 rY.size
      let vW := MLE.eval (MLE.padPow2Zero W.W shape.paddedVarsHalf) r'Y
      let tr4' := trOps.absorbScalar tr4 "inner_vW" vW
      let (beta, tr5) ← trOps.squeeze tr4' "batch_beta"
      let wPadK := MLE.padPow2Zero W.W shape.ipaKeySize
      let ePadK := MLE.padPow2Zero W.E shape.ipaKeySize
      let batchRound := fun (st : Array Scalar × Array Scalar × Array Scalar × Array Scalar) (half : Nat) =>
        let (cw, ce, cbW, cbE) := st
        let (y0, y1, y2) := Sumcheck.batchRoundEvals cw ce cbW cbE beta half 0 0 0 0
        UniPolyDeg2.fromEvals y0 y1 y2
      let batchBind := fun (st : Array Scalar × Array Scalar × Array Scalar × Array Scalar) (rj : Scalar) =>
        let (cw, ce, cbW, cbE) := st
        (MLE.bindFirst cw rj, MLE.bindFirst ce rj, MLE.bindFirst cbW rj, MLE.bindFirst cbE rj)
      let (batchPolys, rU, (wF, eF', _, _), tr6) ← romProveSumcheckRounds trOps
        batchRound (fun p => #[p.c0, p.c2]) batchBind "batch" shape.numRoundsK 0 tr5
        (wPadK, ePadK, EqPoly.evals (MLE.liftPointMSB shape.numRoundsK r'Y),
          EqPoly.evals (MLE.liftPointMSB shape.numRoundsK rX))
        (Array.emptyWithCapacity shape.numRoundsK) (Array.emptyWithCapacity shape.numRoundsK)
      let wU := wF.getD 0 0; let eU := eF'.getD 0 0
      let tr6' := trOps.absorbScalarArray tr6 "batch_evals" #[wU, eU]
      let (alpha, tr7) ← trOps.squeeze tr6' "ipa_alpha"
      let cComb := SpartanCore.combineCommitments ops.ipaOps (ops.instCommW U) (ops.instCommE U) alpha
      let ipaRes ← romProveIPA ops.ipaOps trOps deriveU? (ckGens ck) (ckH ck) tr7 cComb rU
        (wU + alpha * eU) (vecAddScaled wPadK ePadK alpha) (W.rW + alpha * W.rE) rnd
      let .ok (ipaProof, tr8) := ipaRes | return .error "romProveSpartan: IPA failed"
      return .ok ((⟨outerProof, vA, vB, vC, vE, ⟨innerPolys⟩, vW, ⟨batchPolys⟩, wU, eU, ipaProof⟩ :
        RelaxedR1CSSNARK Affine Scalar), tr8) :
        OracleComp Sha256ROSpec (Except String (RelaxedR1CSSNARK Affine Scalar × ROTranscript)))).run
    match (do
      let q := EqPoly.evals tauB
      let z := R1CSShape.assembleRelaxed W.W (ops.instU U) (ops.instX U)
      let (az, bz, cz) := shape.mulVecABC z
      let azP := MLE.padPow2Zero az shape.paddedCons
      let bzP := MLE.padPow2Zero bz shape.paddedCons
      let czP := MLE.padPow2Zero cz shape.paddedCons
      let eP := MLE.padPow2Zero W.E shape.paddedCons
      let (outerProof, rX, vA, vB, vC, vE, tr2) ←
        Sumcheck.proveOuterDeg3 btr1 "outer" shape.numRoundsX q azP bzP czP eP (ops.instU U)
      let tr2' := TranscriptField.absorbArray tr2 "outer_evals" #[vA, vB, vC, vE]
      let (rIn, tr3) := TranscriptField.squeeze tr2' "inner_r"
      let eqRx := EqPoly.evals rX
      let mRx := MLE.buildBoundMatrixRowComb shape eqRx rIn
      let zPad := MLE.assembleSplitZ shape W.W (ops.instU U) (ops.instX U)
      let (innerProof, rY, _, _, tr4) ← Sumcheck.proveProductDeg2 tr3 "inner" shape.numRoundsY mRx zPad
      let r'Y := rY.extract 1 rY.size
      let wPadNW := MLE.padPow2Zero W.W shape.paddedVarsHalf
      let vW := MLE.eval wPadNW r'Y
      let tr4' := TranscriptField.absorb tr4 "inner_vW" vW
      let rHatW := MLE.liftPointMSB shape.numRoundsK r'Y
      let rHatE := MLE.liftPointMSB shape.numRoundsK rX
      let (beta, tr5) := TranscriptField.squeeze tr4' "batch_beta"
      let wPadK := MLE.padPow2Zero W.W shape.ipaKeySize
      let ePadK := MLE.padPow2Zero W.E shape.ipaKeySize
      let bW := EqPoly.evals rHatW
      let bE := EqPoly.evals rHatE
      let (batchProof, rU, wU, eU, tr6) ←
        Sumcheck.proveBatchDeg2 tr5 "batch" shape.numRoundsK wPadK ePadK bW bE beta
      let tr6' := TranscriptField.absorbArray tr6 "batch_evals" #[wU, eU]
      let (alpha, tr7) := TranscriptField.squeeze tr6' "ipa_alpha"
      let c := SpartanCore.combineCommitments ops.ipaOps (ops.instCommW U) (ops.instCommE U) alpha
      let vU := wU + alpha * eU
      let aVec := vecAddScaled wPadK ePadK alpha
      let rA := W.rW + alpha * W.rE
      let (ipaProof, tr8) ← IPACore.proveWith ops.ipaOps side deriveU? (ckGens ck) (ckH ck) tr7 c rU vU aVec rA rnd
      pure (({
        outerProof, vA, vB, vC, vE,
        innerProof, vW, batchProof, wU, eU, ipaProof } : RelaxedR1CSSNARK Affine Scalar), tr8) :
        Except String (RelaxedR1CSSNARK Affine Scalar × ByteTranscript)) with
    | .error _ => res.isOk = false
    | .ok (snark, btr') => ∃ rtr', res = .ok (snark, rtr') ∧ ROMatchesByte rtr' btr' := by
  subst htauEq
  dsimp only
  unfold Sumcheck.proveOuterDeg3
  simp only [simulateQ_bind, Id.run_bind]
  have hq : (EqPoly.evals tauR).size = 2 ^ shape.numRoundsX := by
    rw [EqPoly.evals_size, htauSz]
  have haz : (MLE.padPow2Zero (shape.mulVecABC (R1CSShape.assembleRelaxed W.W (ops.instU U)
    (ops.instX U))).1 shape.paddedCons).size = 2 ^ shape.numRoundsX := by
    rw [MLE.padPow2Zero_size, max_eq_right (by dsimp only [R1CSShape.mulVecABC]; rw [R1CSShape.mulVec_size]; exact hcons.2.1), hcons.1]
  have hbz : (MLE.padPow2Zero (shape.mulVecABC (R1CSShape.assembleRelaxed W.W (ops.instU U)
    (ops.instX U))).2.1 shape.paddedCons).size = 2 ^ shape.numRoundsX := by
    rw [MLE.padPow2Zero_size, max_eq_right (by dsimp only [R1CSShape.mulVecABC]; rw [R1CSShape.mulVec_size, ← hab]; exact hcons.2.1), hcons.1]
  have hcz : (MLE.padPow2Zero (shape.mulVecABC (R1CSShape.assembleRelaxed W.W (ops.instU U)
    (ops.instX U))).2.2 shape.paddedCons).size = 2 ^ shape.numRoundsX := by
    rw [MLE.padPow2Zero_size, max_eq_right (by dsimp only [R1CSShape.mulVecABC]; rw [R1CSShape.mulVec_size, ← hac]; exact hcons.2.1), hcons.1]
  have heM : (MLE.padPow2Zero W.E shape.paddedCons).size = 2 ^ shape.numRoundsX := by
    rw [MLE.padPow2Zero_size, max_eq_right hEle, hcons.1]
  simp only [hq, haz, hbz, hcz, heM, checkArrayLen_ok, except_ok_bind]
  let stOut := (EqPoly.evals tauR,
    MLE.padPow2Zero (shape.mulVecABC (R1CSShape.assembleRelaxed W.W (ops.instU U) (ops.instX U))).1
      shape.paddedCons,
    MLE.padPow2Zero (shape.mulVecABC (R1CSShape.assembleRelaxed W.W (ops.instU U) (ops.instX U))).2.1
      shape.paddedCons,
    MLE.padPow2Zero (shape.mulVecABC (R1CSShape.assembleRelaxed W.W (ops.instU U) (ops.instX U))).2.2
      shape.paddedCons,
    MLE.padPow2Zero W.E shape.paddedCons)
  let outerRound := fun (x : Array Scalar × Array Scalar × Array Scalar × Array Scalar × Array Scalar)
      (half : Nat) =>
    UniPolyDeg3.fromEvals
      (Sumcheck.outerRoundEvals x.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2 (ops.instU U) half 0 0 0 0 0).1
      (Sumcheck.outerRoundEvals x.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2 (ops.instU U) half 0 0 0 0 0).2.1
      (Sumcheck.outerRoundEvals x.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2 (ops.instU U) half 0 0 0 0 0).2.2.1
      (Sumcheck.outerRoundEvals x.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2 (ops.instU U) half 0 0 0 0 0).2.2.2
  let outerBind := fun (x : Array Scalar × Array Scalar × Array Scalar × Array Scalar × Array Scalar)
      (rj : Scalar) =>
    (MLE.bindFirst x.1 rj, MLE.bindFirst x.2.1 rj, MLE.bindFirst x.2.2.1 rj,
      MLE.bindFirst x.2.2.2.1 rj, MLE.bindFirst x.2.2.2.2 rj)
  have hOut := romProveSumcheckRounds_eq hOps "Sumcheck.proveOuterDeg3"
    (fun x exp => match x with
      | (cq, ca, cb, cc, ce) =>
        cq.size == exp && ca.size == exp && cb.size == exp && cc.size == exp && ce.size == exp)
    outerRound (fun p : UniPolyDeg3 Scalar => #[p.c0, p.c2, p.c3]) outerBind
    (fun x k => x.1.size = 2 ^ k ∧ x.2.1.size = 2 ^ k ∧ x.2.2.1.size = 2 ^ k ∧
      x.2.2.2.1.size = 2 ^ k ∧ x.2.2.2.2.size = 2 ^ k)
    (fun ⟨_, _, _, _, _⟩ k h => by
      have : 2 * 2 ^ k = 2 ^ (k + 1) := by rw [Nat.pow_succ]; omega
      simp [h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2, this])
    (fun ⟨_, _, _, _, _⟩ k rj h => by
      have h2 : 2 ^ (k + 1) / 2 = 2 ^ k := by rw [Nat.pow_succ]; omega
      simp [outerBind, MLE.bindFirst_size, h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2, h2])
    "outer" shape.numRoundsX 0 (Nat.zero_le _) h1 stOut ⟨hq, haz, hbz, hcz, heM⟩
    (Array.emptyWithCapacity shape.numRoundsX) (Array.emptyWithCapacity shape.numRoundsX)
  rcases hOut with ⟨btr2, hOutOk, htr2, hvOut, _, hrXsz⟩
  rw [hOutOk]
  simp only [except_ok_bind, Nat.pow_zero] at hvOut ⊢
  generalize hOutEq : (simulateQ concreteSha256Impl (romProveSumcheckRounds trOps
    outerRound (fun p : UniPolyDeg3 Scalar => #[p.c0, p.c2, p.c3]) outerBind
    "outer" shape.numRoundsX 0 tr1R
    stOut (Array.emptyWithCapacity shape.numRoundsX)
    (Array.emptyWithCapacity shape.numRoundsX))).run = outR at htr2 hvOut hrXsz ⊢
  have haP := Nat.lt_of_lt_of_eq Nat.zero_lt_one hvOut.2.1.symm
  have hbP := Nat.lt_of_lt_of_eq Nat.zero_lt_one hvOut.2.2.1.symm
  have hcP := Nat.lt_of_lt_of_eq Nat.zero_lt_one hvOut.2.2.2.1.symm
  have heP := Nat.lt_of_lt_of_eq Nat.zero_lt_one hvOut.2.2.2.2.symm
  simp only [haP, hbP, hcP, heP, ↓reduceDIte, except_pure_bind]
  have h := romProveSpartanStage2_eq ops hOps side deriveU? ckGens ckH shape ck U W rnd hx hW hk
    hWle hEle htr2 ⟨outR.1⟩ outR.2.1 (by simpa using hrXsz)
    outR.2.2.1.2.1 outR.2.2.1.2.2.1 outR.2.2.1.2.2.2.1 outR.2.2.1.2.2.2.2 haP hbP hcP heP
  dsimp only at h
  simp only [simulateQ_bind, Id.run_bind] at h
  exact h

private theorem romProveSpartan_eq {Affine Jacobian Scalar CK Inst : Type}
    [FieldModel Scalar] [TranscriptField Scalar]
    (ops : SpartanOps Affine Jacobian Scalar CK Inst)
    {trOps : ROTranscriptOps Scalar Affine}
    {squeezeArr : ByteTranscript → String → Nat → Array Scalar × ByteTranscript}
    (hOps : ROOpsMatchesByte trOps ops.ipaOps.absorbPoint squeezeArr)
    (hSqArr : ops.squeezeArray = squeezeArr)
    (hSqSz : ∀ tr l n, (squeezeArr tr l n).1.size = n)
    (side : String) (deriveU? : Option Affine)
    (ckGens : CK → Array Affine) (ckH : CK → Affine)
    (hIPA : ∀ ck tr c r v a rA rnd, ops.ipaProve ck tr c r v a rA rnd =
      IPACore.proveWith ops.ipaOps side deriveU? (ckGens ck) (ckH ck) tr c r v a rA rnd)
    (shape : R1CSShape Scalar) (ck : CK)
    {rtr : ROTranscript} {btr : ByteTranscript} (hTr : ROMatchesByte rtr btr)
    (U : Inst) (W : RelaxedR1CSWitness Scalar) (rnd : IPARandomness Scalar) :
    let res := (simulateQ concreteSha256Impl
      (romProveSpartan ops trOps side deriveU? ckGens ckH shape ck rtr U W rnd)).run
    match SpartanCore.proveWith ops side shape ck btr U W rnd with
    | .error _ => res.isOk = false
    | .ok (snark, btr') => ∃ rtr', res = .ok (snark, rtr') ∧ ROMatchesByte rtr' btr' := by
  unfold romProveSpartan SpartanCore.proveWith
  simp only [hSqArr, hIPA] at *
  cases hchk : SpartanCore.checkProveInputs ops side shape ck U W with
  | error _ => simp [simulateQ_pure, Id.run_pure, except_isOk_error]
  | ok _ =>
      rcases checkProveInputs_ok_inv ops side shape ck U W hchk with ⟨hwf, hx, hW, hE⟩
      rcases (R1CSShape.isWellFormed_eq_true_iff shape).mp hwf with ⟨_, _, _, _, hab, hac, _⟩
      have hk := shape.ipaKeySize_eq_pow2
      have hcons := shape.paddedCons_eq_pow2
      have hvars := shape.paddedVarsHalf_eq_pow2
      have hWle : W.W.size ≤ shape.paddedVarsHalf := hW ▸ hvars.2.1
      have hEle : W.E.size ≤ shape.paddedCons := hE ▸ hcons.2.1
      simp only [except_ok_bind, simulateQ_bind, Id.run_bind]
      have htr0 := spartanInitTranscript_matches ops hOps shape hTr U
      have htau := hOps.squeezeArray htr0 "outer_tau" shape.numRoundsX
      dsimp only at htau ⊢
      set tauB := squeezeArr (SpartanCore.initTranscript ops shape btr U) "outer_tau" shape.numRoundsX
      have htau_sz : tauB.1.size = shape.numRoundsX := hSqSz _ "outer_tau" shape.numRoundsX
      have h := romProveSpartanStage1_eq ops hOps side deriveU? ckGens ckH shape ck U W rnd
        hx hW hab hac hk hcons hWle hEle htau.2 tauB.1 htau.1 htau_sz
      dsimp only at h
      simp only [simulateQ_bind, Id.run_bind] at h
      exact h

private theorem simulateQ_concreteNovaROImpl_liftM {α : Type} (c : OracleComp Sha256ROSpec α) :
    simulateQ concreteNovaROImpl (liftM c : OracleComp NovaROSpec α) =
      simulateQ concreteSha256Impl c := by
  rw [← OracleComp.liftComp_eq_liftM, OracleComp.liftComp_def]
  apply QueryImpl.simulateQ_simulateQ_eq_of_apply
  intro q; cases q; rfl

private theorem simulateQ_concreteNovaROImpl_vestaQuery (inp : CycleNovaNIFSInput 2 4 VestaFp) :
    (simulateQ concreteNovaROImpl
      (liftM (liftM (OracleSpec.query inp : OracleQuery VestaNIFSROSpec VestaFp) :
        OracleComp (PallasNIFSROSpec + VestaNIFSROSpec) VestaFp) :
        OracleComp NovaROSpec VestaFp) : Id VestaFp) =
      cycleNovaNIFSChallengeWith (by decide)
        (poseidonPerm BellaNova.Vesta.poseidonT3Params) inp := rfl

private theorem simulateQ_concreteNovaROImpl_vestaQuery_run (inp : CycleNovaNIFSInput 2 4 VestaFp) :
    (simulateQ concreteNovaROImpl
      (liftM (liftM (OracleSpec.query inp : OracleQuery VestaNIFSROSpec VestaFp) :
        OracleComp (PallasNIFSROSpec + VestaNIFSROSpec) VestaFp) :
        OracleComp NovaROSpec VestaFp)).run =
      cycleNovaNIFSChallengeWith (by decide)
        (poseidonPerm BellaNova.Vesta.poseidonT3Params) inp := rfl

private theorem vestaNIFS_challenge_eq (d : VestaFp) (u : Vesta.RelaxedR1CSInstance)
    (l : Vesta.R1CSInstance) (c : BellaNova.Vesta.Affine) (hx : u.x.size = 2) :
    Vesta.NIFS.challenge d u l c =
      PallasFp.ofNat (VestaFp.toNat
        (cycleNovaNIFSChallengeWith (by decide)
          (poseidonPerm BellaNova.Vesta.poseidonT3Params)
          (Vesta.toCycleNIFSInput d u l c)) % 2 ^ nifsChallBits) := by
  have aux : ∀ (n : Nat) (hn : n = 2),
      PallasFp.ofNat (VestaFp.toNat
        (cycleNovaNIFSChallengeWith (by decide)
          (poseidonPerm BellaNova.Vesta.poseidonT3Params)
          (Vesta.toCycleNIFSInputWith n d u l c)) % 2 ^ nifsChallBits) =
      PallasFp.ofNat (VestaFp.toNat
        (cycleNovaNIFSChallengeWith (by decide)
          (poseidonPerm BellaNova.Vesta.poseidonT3Params)
          (Vesta.toCycleNIFSInput d u l c)) % 2 ^ nifsChallBits) := by
    intro n hn; subst hn; rfl
  unfold Vesta.NIFS.challenge Vesta.NIFS.challengeFull
  exact aux u.x.size hx

private theorem romVerifyBranches_eq {arity : Nat} {UserH : Type}
    (pp : PublicParams arity UserH) (proof : CompressedSNARK arity)
    (rU2' : Vesta.RelaxedR1CSInstance)
    {rtrBase : ROTranscript} {btrBase : ByteTranscript}
    (hBase : ROMatchesByte rtrBase btrBase) :
    (simulateQ concreteSha256Impl (do
      let rn1 ← romVerifyRelaxedNIFS "Pallas" Pallas.relaxedNIFSOps vestaROTranscriptOps
        (rtrBase.absorbU64 "curve_branch" 0) proof.rU1 proof.zkFoldPrimary
      let .ok (u1Star, trP1) := rn1 | return false
      let sp1 ← romVerifySpartan Pallas.RelaxedR1CSSNARK.ops vestaROTranscriptOps "Pallas"
        Pallas.IPA.deriveU? (fun x => x.h) Pallas.commitChecked pp.shapePrimary pp.ckPrimary
        trP1 u1Star proof.snarkPrimary
      let .ok _ := sp1 | return false
      let rn2 ← romVerifyRelaxedNIFS "Vesta" Vesta.relaxedNIFSOps pallasROTranscriptOps
        (rtrBase.absorbU64 "curve_branch" 1) rU2' proof.zkFoldSecondary
      let .ok (u2Star, trS1) := rn2 | return false
      let sp2 ← romVerifySpartan Vesta.RelaxedR1CSSNARK.ops pallasROTranscriptOps
        "Vesta" Vesta.IPA.deriveU? (fun x => x.h) Vesta.commitChecked pp.shapeSecondary
        pp.ckSecondary trS1 u2Star proof.snarkSecondary
      return sp2.isOk)) =
      ((do
          let (u1Star, trP1) ← Pallas.RelaxedNIFS.verify
            (btrBase.absorbU64 "curve_branch" 0) proof.rU1 proof.zkFoldPrimary
          let _ ← Pallas.RelaxedR1CSSNARK.verify
            pp.shapePrimary pp.ckPrimary trP1 u1Star proof.snarkPrimary
          pure () : Except String Unit).isOk &&
        (do
          let (u2Star, trS1) ← Vesta.RelaxedNIFS.verify
            (btrBase.absorbU64 "curve_branch" 1) rU2' proof.zkFoldSecondary
          let _ ← Vesta.RelaxedR1CSSNARK.verify
            pp.shapeSecondary pp.ckSecondary trS1 u2Star proof.snarkSecondary
          pure () : Except String Unit).isOk) := by
  change (simulateQ concreteSha256Impl _).run = _
  simp only [simulateQ_bind, Id.run_bind]
  have hrn1 := romVerifyRelaxedNIFS_eq "Pallas" Pallas.relaxedNIFSOps vestaROOpsMatchesByte
    rfl rfl rfl rfl (roMatchesByte_absorbU64 hBase "curve_branch" 0) proof.rU1 proof.zkFoldPrimary
  have hrn2 := romVerifyRelaxedNIFS_eq "Vesta" Vesta.relaxedNIFSOps pallasROOpsMatchesByte
    rfl rfl rfl rfl (roMatchesByte_absorbU64 hBase "curve_branch" 1) rU2' proof.zkFoldSecondary
  dsimp only at hrn1 hrn2
  unfold Pallas.RelaxedNIFS.verify Pallas.RelaxedR1CSSNARK.verify
    Vesta.RelaxedNIFS.verify Vesta.RelaxedR1CSSNARK.verify
  cases hn1B : RelaxedNIFSCore.verify "Pallas" Pallas.relaxedNIFSOps
      (btrBase.absorbU64 "curve_branch" 0) proof.rU1 proof.zkFoldPrimary with
  | error _ =>
      rw [hn1B] at hrn1
      cases hn1R : (simulateQ concreteSha256Impl
          (romVerifyRelaxedNIFS "Pallas" Pallas.relaxedNIFSOps vestaROTranscriptOps
            (rtrBase.absorbU64 "curve_branch" 0) proof.rU1 proof.zkFoldPrimary)).run with
      | ok _ => rw [hn1R] at hrn1; contradiction
      | error _ =>
          dsimp only
          simp [simulateQ_pure, Id.run_pure, except_isOk_error]
  | ok p1 =>
      rcases p1 with ⟨u1Star, trP1B⟩
      rw [hn1B] at hrn1
      rcases hrn1 with ⟨trP1R, hn1R, htrP1⟩
      rw [hn1R]; dsimp only
      simp only [simulateQ_bind, Id.run_bind, except_ok_bind]
      have hsp1 := romVerifySpartan_eq Pallas.RelaxedR1CSSNARK.ops vestaROOpsMatchesByte
        rfl "Pallas" Pallas.IPA.deriveU? (fun x => x.h) Pallas.commitChecked
        (fun _ _ _ _ _ _ => rfl) pp.shapePrimary pp.ckPrimary htrP1 u1Star proof.snarkPrimary
      cases hs1B : SpartanCore.verifyWith Pallas.RelaxedR1CSSNARK.ops "Pallas"
          pp.shapePrimary pp.ckPrimary trP1B u1Star proof.snarkPrimary with
      | error _ =>
          rw [hs1B] at hsp1
          cases hs1R : (simulateQ concreteSha256Impl
              (romVerifySpartan Pallas.RelaxedR1CSSNARK.ops vestaROTranscriptOps "Pallas"
                Pallas.IPA.deriveU? (fun x => x.h) Pallas.commitChecked pp.shapePrimary
                pp.ckPrimary trP1R u1Star proof.snarkPrimary)).run with
          | ok _ => rw [hs1R] at hsp1; contradiction
          | error _ =>
              dsimp only
              simp [simulateQ_pure, Id.run_pure, except_isOk_error]
      | ok _ =>
          rw [hs1B] at hsp1
          cases hs1R : (simulateQ concreteSha256Impl
              (romVerifySpartan Pallas.RelaxedR1CSSNARK.ops vestaROTranscriptOps "Pallas"
                Pallas.IPA.deriveU? (fun x => x.h) Pallas.commitChecked pp.shapePrimary
                pp.ckPrimary trP1R u1Star proof.snarkPrimary)).run with
          | error _ => rw [hs1R] at hsp1; contradiction
          | ok _ =>
              dsimp only
              simp only [except_ok_bind, simulateQ_bind, Id.run_bind]
              cases hn2B : RelaxedNIFSCore.verify "Vesta" Vesta.relaxedNIFSOps
                  (btrBase.absorbU64 "curve_branch" 1) rU2' proof.zkFoldSecondary with
              | error _ =>
                  rw [hn2B] at hrn2
                  cases hn2R : (simulateQ concreteSha256Impl
                      (romVerifyRelaxedNIFS "Vesta" Vesta.relaxedNIFSOps pallasROTranscriptOps
                        (rtrBase.absorbU64 "curve_branch" 1) rU2' proof.zkFoldSecondary)).run with
                  | ok _ => rw [hn2R] at hrn2; contradiction
                  | error _ =>
                      dsimp only
                      simp [simulateQ_pure, Id.run_pure, except_isOk_error]
              | ok p2 =>
                  rcases p2 with ⟨u2Star, trS1B⟩
                  rw [hn2B] at hrn2
                  rcases hrn2 with ⟨trS1R, hn2R, htrS1⟩
                  rw [hn2R]; dsimp only
                  simp only [simulateQ_bind, simulateQ_pure, Id.run_bind, Id.run_pure, except_ok_bind]
                  have hsp2 := romVerifySpartan_eq Vesta.RelaxedR1CSSNARK.ops pallasROOpsMatchesByte
                    rfl "Vesta" Vesta.IPA.deriveU? (fun x => x.h) Vesta.commitChecked
                    (fun _ _ _ _ _ _ => rfl) pp.shapeSecondary pp.ckSecondary htrS1 u2Star proof.snarkSecondary
                  cases hs2B : SpartanCore.verifyWith Vesta.RelaxedR1CSSNARK.ops "Vesta"
                      pp.shapeSecondary pp.ckSecondary trS1B u2Star proof.snarkSecondary with
                  | error _ =>
                      rw [hs2B] at hsp2
                      cases hs2R : (simulateQ concreteSha256Impl
                          (romVerifySpartan Vesta.RelaxedR1CSSNARK.ops pallasROTranscriptOps "Vesta"
                            Vesta.IPA.deriveU? (fun x => x.h) Vesta.commitChecked pp.shapeSecondary
                            pp.ckSecondary trS1R u2Star proof.snarkSecondary)).run with
                      | ok _ => rw [hs2R] at hsp2; contradiction
                      | error _ =>
                          simp [except_isOk_error]
                  | ok _ =>
                      rw [hs2B] at hsp2
                      cases hs2R : (simulateQ concreteSha256Impl
                          (romVerifySpartan Vesta.RelaxedR1CSSNARK.ops pallasROTranscriptOps "Vesta"
                            Vesta.IPA.deriveU? (fun x => x.h) Vesta.commitChecked pp.shapeSecondary
                            pp.ckSecondary trS1R u2Star proof.snarkSecondary)).run with
                      | error _ => rw [hs2R] at hsp2; contradiction
                      | ok _ =>
                          simp [except_isOk_ok]

private theorem romProveBranches_eq {arity : Nat} {UserH : Type}
    (pp : PublicParams arity UserH) (recSnark : RecursiveSNARK arity) (rand : CompressRandomness)
    (nifsU2 : Vesta.NIFSProof) (rU2' : Vesta.RelaxedR1CSInstance)
    (rW2' : RelaxedR1CSWitness PallasFp)
    {rtrBase : ROTranscript} {btrBase : ByteTranscript}
    (hBase : ROMatchesByte rtrBase btrBase) (e1 e2 e3 e4 e5 e6 : String) :
    (simulateQ concreteSha256Impl (do
      let .ok (uRand1, wRand1) := Pallas.sampleRandomSatisfyingRelaxed pp.shapePrimary pp.ckPrimary rand.randPrim
        | return .error e1
      let rn1 ← romProveRelaxedNIFS Pallas.relaxedNIFSOps vestaROTranscriptOps
        pp.shapePrimary pp.ckPrimary (rtrBase.absorbU64 "curve_branch" 0)
        recSnark.rU1 recSnark.rW1 uRand1 wRand1 rand.randPrim.rT
      let .ok (zkFoldPrimary, u1Star, w1Star, trP1) := rn1
        | return .error e2
      let sp1 ← romProveSpartan Pallas.RelaxedR1CSSNARK.ops vestaROTranscriptOps "Pallas"
        Pallas.IPA.deriveU? (fun x => x.gens) (fun x => x.h) pp.shapePrimary pp.ckPrimary
        trP1 u1Star w1Star rand.ipaPrim
      let .ok (snarkPrimary, _) := sp1
        | return .error e3
      let .ok (uRand2, wRand2) := Vesta.sampleRandomSatisfyingRelaxed pp.shapeSecondary pp.ckSecondary rand.randSec
        | return .error e4
      let rn2 ← romProveRelaxedNIFS Vesta.relaxedNIFSOps pallasROTranscriptOps
        pp.shapeSecondary pp.ckSecondary (rtrBase.absorbU64 "curve_branch" 1)
        rU2' rW2' uRand2 wRand2 rand.randSec.rT
      let .ok (zkFoldSecondary, u2Star, w2Star, trS1) := rn2
        | return .error e5
      let sp2 ← romProveSpartan Vesta.RelaxedR1CSSNARK.ops pallasROTranscriptOps
        "Vesta" Vesta.IPA.deriveU? (fun x => x.gens) (fun x => x.h)
        pp.shapeSecondary pp.ckSecondary trS1 u2Star w2Star rand.ipaSec
      let .ok (snarkSecondary, _) := sp2
        | return .error e6
      return .ok ({
        rU1 := recSnark.rU1
        rU2 := recSnark.rU2
        l_u2 := recSnark.l_u2
        nifsU2 := nifsU2
        zkFoldPrimary := zkFoldPrimary
        zkFoldSecondary := zkFoldSecondary
        snarkPrimary := snarkPrimary
        snarkSecondary := snarkSecondary
        zi := recSnark.zi
        ri1 := recSnark.ri1
        ri2 := recSnark.ri2 } : CompressedSNARK arity)) :
        Id (Except String (CompressedSNARK arity))).toOption =
      (do
        let (zkFoldPrimary, snarkPrimary) ← (do
          let (uRand1, wRand1) ← Pallas.sampleRandomSatisfyingRelaxed pp.shapePrimary pp.ckPrimary rand.randPrim
          let (zkFoldPrimary, u1Star, w1Star, trP1) ←
            Pallas.RelaxedNIFS.prove pp.shapePrimary pp.ckPrimary
              (btrBase.absorbU64 "curve_branch" 0)
              recSnark.rU1 recSnark.rW1 uRand1 wRand1 rand.randPrim.rT
          let (snarkPrimary, _) ←
            Pallas.RelaxedR1CSSNARK.prove pp.shapePrimary pp.ckPrimary trP1 u1Star w1Star rand.ipaPrim
          pure (zkFoldPrimary, snarkPrimary) : Except String _)
        let (zkFoldSecondary, snarkSecondary) ← (do
          let (uRand2, wRand2) ← Vesta.sampleRandomSatisfyingRelaxed pp.shapeSecondary pp.ckSecondary rand.randSec
          let (zkFoldSecondary, u2Star, w2Star, trS1) ←
            Vesta.RelaxedNIFS.prove pp.shapeSecondary pp.ckSecondary
              (btrBase.absorbU64 "curve_branch" 1)
              rU2' rW2' uRand2 wRand2 rand.randSec.rT
          let (snarkSecondary, _) ←
            Vesta.RelaxedR1CSSNARK.prove pp.shapeSecondary pp.ckSecondary trS1 u2Star w2Star rand.ipaSec
          pure (zkFoldSecondary, snarkSecondary) : Except String _)
        pure ({
          rU1 := recSnark.rU1
          rU2 := recSnark.rU2
          l_u2 := recSnark.l_u2
          nifsU2 := nifsU2
          zkFoldPrimary := zkFoldPrimary
          zkFoldSecondary := zkFoldSecondary
          snarkPrimary := snarkPrimary
          snarkSecondary := snarkSecondary
          zi := recSnark.zi
          ri1 := recSnark.ri1
          ri2 := recSnark.ri2 } : CompressedSNARK arity)).toOption := by
  change Except.toOption (simulateQ concreteSha256Impl _).run = _
  cases hs1 : Pallas.sampleRandomSatisfyingRelaxed pp.shapePrimary pp.ckPrimary rand.randPrim with
  | error _ => dsimp only; simp [simulateQ_pure, Id.run_pure, except_toOption_error]
  | ok uw1 =>
      rcases uw1 with ⟨uRand1, wRand1⟩
      dsimp only
      simp only [except_ok_bind, simulateQ_bind, Id.run_bind]
      unfold Pallas.RelaxedNIFS.prove Pallas.RelaxedR1CSSNARK.prove
        Vesta.RelaxedNIFS.prove Vesta.RelaxedR1CSSNARK.prove
      have hrn1 := romProveRelaxedNIFS_eq "Pallas" Pallas.relaxedNIFSOps vestaROOpsMatchesByte
        rfl rfl rfl rfl pp.shapePrimary pp.ckPrimary (roMatchesByte_absorbU64 hBase "curve_branch" 0)
        recSnark.rU1 recSnark.rW1 uRand1 wRand1 rand.randPrim.rT
      dsimp only at hrn1
      cases hn1B : RelaxedNIFSCore.prove "Pallas" Pallas.relaxedNIFSOps pp.shapePrimary pp.ckPrimary
          (btrBase.absorbU64 "curve_branch" 0) recSnark.rU1 recSnark.rW1 uRand1 wRand1 rand.randPrim.rT with
      | error _ =>
          rw [hn1B] at hrn1
          cases hn1R : (simulateQ concreteSha256Impl
              (romProveRelaxedNIFS Pallas.relaxedNIFSOps vestaROTranscriptOps pp.shapePrimary
                pp.ckPrimary (rtrBase.absorbU64 "curve_branch" 0)
                recSnark.rU1 recSnark.rW1 uRand1 wRand1 rand.randPrim.rT)).run with
          | ok _ => rw [hn1R] at hrn1; contradiction
          | error _ =>
              dsimp only
              simp [simulateQ_pure, Id.run_pure, except_toOption_error]
      | ok p1 =>
          rcases p1 with ⟨zkFoldPrimary, u1Star, w1Star, trP1B⟩
          rw [hn1B] at hrn1
          rcases hrn1 with ⟨trP1R, hn1R, htrP1⟩
          rw [hn1R]; dsimp only
          simp only [simulateQ_bind, Id.run_bind, except_ok_bind]
          have hsp1 := romProveSpartan_eq Pallas.RelaxedR1CSSNARK.ops vestaROOpsMatchesByte
            rfl (fun tr l n => ByteTranscript.squeezeArrayWith_size _ _ _ tr l n)
            "Pallas" Pallas.IPA.deriveU? (fun x => x.gens) (fun x => x.h)
            (fun _ _ _ _ _ _ _ _ => rfl) pp.shapePrimary pp.ckPrimary htrP1
            u1Star w1Star rand.ipaPrim
          dsimp only at hsp1
          cases hs1B : SpartanCore.proveWith Pallas.RelaxedR1CSSNARK.ops "Pallas"
              pp.shapePrimary pp.ckPrimary trP1B u1Star w1Star rand.ipaPrim with
          | error _ =>
              rw [hs1B] at hsp1
              cases hs1R : (simulateQ concreteSha256Impl
                  (romProveSpartan Pallas.RelaxedR1CSSNARK.ops vestaROTranscriptOps "Pallas"
                    Pallas.IPA.deriveU? (fun x => x.gens) (fun x => x.h) pp.shapePrimary
                    pp.ckPrimary trP1R u1Star w1Star rand.ipaPrim)).run with
              | ok _ => rw [hs1R] at hsp1; contradiction
              | error _ =>
                  dsimp only
                  simp [simulateQ_pure, Id.run_pure, except_toOption_error]
          | ok q1 =>
              rcases q1 with ⟨snarkPrimary, _⟩
              rw [hs1B] at hsp1
              rcases hsp1 with ⟨trP2R, hs1R, _⟩
              rw [hs1R]; dsimp only
              simp only [except_ok_bind]
              cases hs2 : Vesta.sampleRandomSatisfyingRelaxed pp.shapeSecondary pp.ckSecondary rand.randSec with
              | error _ => dsimp only; simp [simulateQ_pure, Id.run_pure, except_toOption_error]
              | ok uw2 =>
                  rcases uw2 with ⟨uRand2, wRand2⟩
                  dsimp only
                  simp only [simulateQ_bind, Id.run_bind]
                  have hrn2 := romProveRelaxedNIFS_eq "Vesta" Vesta.relaxedNIFSOps pallasROOpsMatchesByte
                    rfl rfl rfl rfl pp.shapeSecondary pp.ckSecondary (roMatchesByte_absorbU64 hBase "curve_branch" 1)
                    rU2' rW2' uRand2 wRand2 rand.randSec.rT
                  dsimp only at hrn2
                  cases hn2B : RelaxedNIFSCore.prove "Vesta" Vesta.relaxedNIFSOps pp.shapeSecondary
                      pp.ckSecondary (btrBase.absorbU64 "curve_branch" 1)
                      rU2' rW2' uRand2 wRand2 rand.randSec.rT with
                  | error _ =>
                      rw [hn2B] at hrn2
                      cases hn2R : (simulateQ concreteSha256Impl
                          (romProveRelaxedNIFS Vesta.relaxedNIFSOps pallasROTranscriptOps pp.shapeSecondary
                            pp.ckSecondary (rtrBase.absorbU64 "curve_branch" 1)
                            rU2' rW2' uRand2 wRand2 rand.randSec.rT)).run with
                      | ok _ => rw [hn2R] at hrn2; contradiction
                      | error _ =>
                          dsimp only
                          simp [hn2B, simulateQ_pure, Id.run_pure, except_toOption_error]
                  | ok p2 =>
                      rcases p2 with ⟨zkFoldSecondary, u2Star, w2Star, trS1B⟩
                      rw [hn2B] at hrn2
                      rcases hrn2 with ⟨trS1R, hn2R, htrS1⟩
                      rw [hn2R]; dsimp only
                      simp only [simulateQ_bind, Id.run_bind, except_ok_bind]
                      have hsp2 := romProveSpartan_eq Vesta.RelaxedR1CSSNARK.ops pallasROOpsMatchesByte
                        rfl (fun tr l n => ByteTranscript.squeezeArrayWith_size _ _ _ tr l n)
                        "Vesta" Vesta.IPA.deriveU? (fun x => x.gens) (fun x => x.h)
                        (fun _ _ _ _ _ _ _ _ => rfl) pp.shapeSecondary pp.ckSecondary htrS1
                        u2Star w2Star rand.ipaSec
                      dsimp only at hsp2
                      cases hs2B : SpartanCore.proveWith Vesta.RelaxedR1CSSNARK.ops "Vesta"
                          pp.shapeSecondary pp.ckSecondary trS1B u2Star w2Star rand.ipaSec with
                      | error _ =>
                          rw [hs2B] at hsp2
                          cases hs2R : (simulateQ concreteSha256Impl
                              (romProveSpartan Vesta.RelaxedR1CSSNARK.ops pallasROTranscriptOps "Vesta"
                                Vesta.IPA.deriveU? (fun x => x.gens) (fun x => x.h) pp.shapeSecondary
                                pp.ckSecondary trS1R u2Star w2Star rand.ipaSec)).run with
                          | ok _ => rw [hs2R] at hsp2; contradiction
                          | error _ =>
                              dsimp only
                              simp [hn2B, hs2B, simulateQ_pure, Id.run_pure, except_toOption_error]
                      | ok q2 =>
                          rcases q2 with ⟨snarkSecondary, _⟩
                          rw [hs2B] at hsp2
                          rcases hsp2 with ⟨trS2R, hs2R, _⟩
                          rw [hs2R]; dsimp only
                          simp [hn2B, hs2B, simulateQ_pure, Id.run_pure]

/-- **Exact executable output refinement of `romVerifyCompressedSNARKOut` (`D20` item 1)**:
instantiating `Sha256ROSpec` with `concreteSha256Impl` (and `NovaROSpec` with `concreteNovaROImpl`)
agrees identically with `(BellaNova.Nova.CompressedSNARK.verify pp proof numSteps z0).toOption`
(preserving both acceptance/rejection AND the verified output state `Vector VestaFp arity`). -/
theorem romVerifyCompressedSNARK_eq_runtime {arity : Nat} {UserH : Type}
    (pp : PublicParams arity UserH) (proof : CompressedSNARK arity)
    (numSteps : Nat) (z0 : Vector VestaFp arity)
    (harity : arity < 2 ^ 32) :
    ((simulateQ concreteSha256Impl (romVerifyCompressedSNARKOut pp proof numSteps z0) :
        Id (Option (Vector VestaFp arity))) =
      (CompressedSNARK.verify pp proof numSteps z0).toOption) ∧
    ((simulateQ concreteNovaROImpl (romVerifyCompressedSNARKFullOut pp proof numSteps z0) :
        Id (Option (Vector VestaFp arity))) =
      (CompressedSNARK.verify pp proof numSteps z0).toOption) := by
  have _ := harity
  have htask : ∀ {α : Type} (f : Unit → α), (Task.spawn f).get = f () := fun _ => rfl
  constructor
  · unfold romVerifyCompressedSNARKOut romVerifyCompressedSNARK CompressedSNARK.verify
    simp only [simulateQ_bind, simulateQ_pure, id_bind_val, id_pure_eq, htask]
    cases hv : CompressedSNARK.validateIVCHeader pp.digest numSteps z0 proof.zi
        proof.rU1 proof.rU2 proof.l_u2 proof.ri1 proof.ri2 with
    | error _ => simp [simulateQ_pure, id_pure_eq, except_toOption_error]
    | ok _ =>
        simp only [except_ok_bind]
        by_cases hct : (!proof.nifsU2.commT.isOnCurve) = true
        · simp [hct, simulateQ_pure, id_pure_eq, except_throw_bind, except_toOption_error]
        · have hctF := Bool.eq_false_iff.mpr hct
          simp only [hctF, Bool.false_eq_true, ↓reduceIte]
          cases hn : Vesta.NIFS.verify pp.digest.primary proof.rU2 proof.l_u2 proof.nifsU2 with
          | error _ => simp [simulateQ_pure, id_pure_eq, except_toOption_error]
          | ok rU2' =>
              dsimp only
              refine Eq.trans (congrArg (fun b : Bool => if b = true then some proof.zi else none)
                (romVerifyBranches_eq pp proof rU2'
                  (romInitCompressedTranscript_matches pp.digest numSteps z0 proof.zi proof.rU1
                    proof.rU2 proof.l_u2 proof.nifsU2 proof.ri1 proof.ri2))) ?_
              cases hn1 : Pallas.RelaxedNIFS.verify
                  ((CompressedSNARK.initTranscript pp.digest numSteps z0 proof.zi proof.rU1
                    proof.rU2 proof.l_u2 proof.nifsU2 proof.ri1 proof.ri2).absorbU64 "curve_branch" 0)
                  proof.rU1 proof.zkFoldPrimary with
              | error _ => simp [except_isOk_error, except_toOption_error]
              | ok p1 =>
                  cases hs1 : Pallas.RelaxedR1CSSNARK.verify pp.shapePrimary pp.ckPrimary p1.2 p1.1
                      proof.snarkPrimary with
                  | error _ =>
                      simp [hs1, except_isOk_error,
                        except_toOption_error]
                  | ok _ =>
                      cases hn2 : Vesta.RelaxedNIFS.verify
                          ((CompressedSNARK.initTranscript pp.digest numSteps z0 proof.zi proof.rU1
                            proof.rU2 proof.l_u2 proof.nifsU2 proof.ri1 proof.ri2).absorbU64 "curve_branch" 1)
                          rU2' proof.zkFoldSecondary with
                      | error _ =>
                          simp [hs1, hn2, except_isOk_error, except_toOption_error]
                      | ok p2 =>
                          cases hs2 : Vesta.RelaxedR1CSSNARK.verify pp.shapeSecondary pp.ckSecondary
                              p2.2 p2.1 proof.snarkSecondary <;>
                            simp [hs1, hn2, hs2, except_isOk_ok, except_isOk_error, except_toOption_ok, except_toOption_error]
  · unfold romVerifyCompressedSNARKFullOut romVerifyCompressedSNARKFull CompressedSNARK.verify
    simp only [simulateQ_bind, simulateQ_pure, id_bind_val, id_pure_eq, htask]
    cases hv : CompressedSNARK.validateIVCHeader pp.digest numSteps z0 proof.zi
        proof.rU1 proof.rU2 proof.l_u2 proof.ri1 proof.ri2 with
    | error _ => simp [simulateQ_pure, id_pure_eq, except_toOption_error]
    | ok _ =>
        have hhdr := (CompressedSNARK.validateIVCHeader_eq_ok_iff _ _ _ _ _ _ _ _ _).mp hv
        have hcw2 : proof.rU2.commW.isOnCurve = true := hhdr.rU2_commW_onCurve
        have hce2 : proof.rU2.commE.isOnCurve = true := hhdr.rU2_commE_onCurve
        have hclw2 : proof.l_u2.commW.isOnCurve = true := hhdr.l_u2_commW_onCurve
        have hrx2 : proof.rU2.x.size = 2 := hhdr.rU2_x_size
        have hlx2 : proof.l_u2.x.size = 2 := hhdr.l_u2_x_size
        have hnu2 : proof.rU2.u.toNat + 2 ^ nifsChallBits < min Pasta.p Pasta.q :=
          hhdr.rU2_u_noWrap
        simp only [except_ok_bind]
        by_cases hct : (!proof.nifsU2.commT.isOnCurve) = true
        · have hctF : proof.nifsU2.commT.isOnCurve = false := by
            revert hct; cases proof.nifsU2.commT.isOnCurve <;> simp
          have hnErr : (Vesta.NIFS.verify pp.digest.primary proof.rU2 proof.l_u2 proof.nifsU2).isOk = false := by
            unfold Vesta.NIFS.verify
            simp [hcw2, hce2, hclw2, hctF, except_throw, except_isOk_error]
          cases hvn : Vesta.NIFS.verify pp.digest.primary proof.rU2 proof.l_u2 proof.nifsU2 with
          | ok _ => simp [hvn, except_isOk_ok] at hnErr
          | error _ =>
              simp [hct, simulateQ_pure, id_pure_eq, except_throw_bind, except_toOption_error]
        · have hctF := Bool.eq_false_iff.mpr hct
          have hctT : proof.nifsU2.commT.isOnCurve = true := by
            revert hct; cases proof.nifsU2.commT.isOnCurve <;> simp
          simp only [hctF, hrx2, hlx2, Bool.false_or, bne_self_eq_false,
            Bool.false_eq_true, ↓reduceIte, simulateQ_bind, id_bind_val]
          have hvn : Vesta.NIFS.verify pp.digest.primary proof.rU2 proof.l_u2 proof.nifsU2 =
              .ok (proof.rU2.fold proof.l_u2 proof.nifsU2.commT
                (PallasFp.ofNat (VestaFp.toNat
                  (cycleNovaNIFSChallengeWith (by decide)
                    (poseidonPerm BellaNova.Vesta.poseidonT3Params)
                    (Vesta.toCycleNIFSInput pp.digest.primary proof.rU2 proof.l_u2 proof.nifsU2.commT)) %
                  2 ^ nifsChallBits))) := by
            unfold Vesta.NIFS.verify
            have hnu2' : ¬ (proof.rU2.u.toNat + 2 ^ nifsChallBits ≥ min Pasta.p Pasta.q) := by omega
            simp only [hcw2, hce2, hclw2, hctT, hrx2, hlx2, hnu2', Bool.not_true, bne_self_eq_false,
              Bool.false_eq_true, ↓reduceIte, except_pure]
            rw [vestaNIFS_challenge_eq pp.digest.primary proof.rU2 proof.l_u2 proof.nifsU2.commT hrx2]
          rw [simulateQ_concreteNovaROImpl_vestaQuery, simulateQ_concreteNovaROImpl_liftM,
            hvn, except_ok_bind]
          refine Eq.trans (congrArg (fun b : Bool => if b = true then some proof.zi else none)
            (romVerifyBranches_eq pp proof
              (proof.rU2.fold proof.l_u2 proof.nifsU2.commT
                (PallasFp.ofNat (VestaFp.toNat
                  (cycleNovaNIFSChallengeWith (by decide)
                    (poseidonPerm BellaNova.Vesta.poseidonT3Params)
                    (Vesta.toCycleNIFSInput pp.digest.primary proof.rU2 proof.l_u2 proof.nifsU2.commT)) %
                  2 ^ nifsChallBits)))
              (romInitCompressedTranscript_matches pp.digest numSteps z0 proof.zi proof.rU1
                proof.rU2 proof.l_u2 proof.nifsU2 proof.ri1 proof.ri2))) ?_
          cases hn1 : Pallas.RelaxedNIFS.verify
              ((CompressedSNARK.initTranscript pp.digest numSteps z0 proof.zi proof.rU1
                proof.rU2 proof.l_u2 proof.nifsU2 proof.ri1 proof.ri2).absorbU64 "curve_branch" 0)
              proof.rU1 proof.zkFoldPrimary with
          | error _ => simp [except_isOk_error, except_toOption_error]
          | ok p1 =>
              cases hs1 : Pallas.RelaxedR1CSSNARK.verify pp.shapePrimary pp.ckPrimary p1.2 p1.1
                  proof.snarkPrimary with
              | error _ =>
                  simp [hs1, except_isOk_error,
                    except_toOption_error]
              | ok _ =>
                  cases hn2 : Vesta.RelaxedNIFS.verify
                      ((CompressedSNARK.initTranscript pp.digest numSteps z0 proof.zi proof.rU1
                        proof.rU2 proof.l_u2 proof.nifsU2 proof.ri1 proof.ri2).absorbU64 "curve_branch" 1)
                      (proof.rU2.fold proof.l_u2 proof.nifsU2.commT _) proof.zkFoldSecondary with
                  | error _ =>
                      simp [hs1, except_isOk_error, except_toOption_error]
                  | ok p2 =>
                      cases hs2 : Vesta.RelaxedR1CSSNARK.verify pp.shapeSecondary pp.ckSecondary
                          p2.2 p2.1 proof.snarkSecondary <;>
                        simp [hs1, hs2, except_isOk_ok, except_isOk_error, except_toOption_ok, except_toOption_error]

/-- **Executable `.toOption` refinement of `romProveCompressedSNARK` & `romProveCompressedSNARKFull`
(`D20` item 1, `D28`, `Finding 14`)**: instantiating `Sha256ROSpec` with `concreteSha256Impl` (and
`NovaROSpec` with `concreteNovaROImpl`) produces the exact same `Option (CompressedSNARK arity)`
result (succeeding with the identical proof or failing on the exact same inputs) as
`BellaNova.Nova.CompressedSNARK.prove` whenever `arity < 2 ^ 32`. -/
theorem romProveCompressedSNARK_eq_runtime {arity : Nat} {UserH : Type}
    (pp : PublicParams arity UserH) (recSnark : RecursiveSNARK arity) (rand : CompressRandomness)
    (harity : arity < 2 ^ 32) :
    ((simulateQ concreteSha256Impl (romProveCompressedSNARK pp recSnark rand) :
        Id (Except String (CompressedSNARK arity))).toOption =
      (CompressedSNARK.prove pp recSnark rand).toOption) ∧
    ((simulateQ concreteNovaROImpl (romProveCompressedSNARKFull pp recSnark rand) :
        Id (Except String (CompressedSNARK arity))).toOption =
      (CompressedSNARK.prove pp recSnark rand).toOption) := by
  have _ := harity
  have htask : ∀ {α : Type} (f : Unit → α), (Task.spawn f).get = f () := fun _ => rfl
  constructor
  · unfold romProveCompressedSNARK CompressedSNARK.prove
    simp only [htask]
    by_cases hpp : (!pp.isValidForCompression) = true
    · simp [hpp, simulateQ_pure, id_pure_eq, except_throw_bind, except_toOption_error]
    · have hppF := Bool.eq_false_iff.mpr hpp
      simp only [hppF, Bool.false_eq_true, ↓reduceIte]
      cases hv : CompressedSNARK.validateIVCHeader pp.digest recSnark.i recSnark.z0 recSnark.zi
          recSnark.rU1 recSnark.rU2 recSnark.l_u2 recSnark.ri1 recSnark.ri2 with
      | error _ => simp [simulateQ_pure, id_pure_eq, except_toOption_error]
      | ok _ =>
          simp only [except_ok_bind]
          cases hn : Vesta.NIFS.proveChecked pp.digest.primary pp.shapeSecondary pp.ckSecondary
              recSnark.rU2 recSnark.rW2 recSnark.l_u2 recSnark.l_w2 rand.rTnifsU2 with
          | error _ => simp [simulateQ_pure, id_pure_eq, except_toOption_error]
          | ok p =>
              rcases p with ⟨nifsU2, rU2', rW2'⟩
              simp only [except_ok_bind]
              exact (romProveBranches_eq pp recSnark rand nifsU2 rU2' rW2'
                (romInitCompressedTranscript_matches pp.digest recSnark.i recSnark.z0 recSnark.zi
                  recSnark.rU1 recSnark.rU2 recSnark.l_u2 nifsU2 recSnark.ri1 recSnark.ri2)
                _ _ _ _ _ _ : _)
  · unfold romProveCompressedSNARKFull CompressedSNARK.prove
    simp only [htask]
    by_cases hpp : (!pp.isValidForCompression) = true
    · simp [hpp, simulateQ_pure, id_pure_eq, except_throw_bind, except_toOption_error]
    · have hppF := Bool.eq_false_iff.mpr hpp
      simp only [hppF, Bool.false_eq_true, ↓reduceIte]
      cases hv : CompressedSNARK.validateIVCHeader pp.digest recSnark.i recSnark.z0 recSnark.zi
          recSnark.rU1 recSnark.rU2 recSnark.l_u2 recSnark.ri1 recSnark.ri2 with
      | error _ => simp [simulateQ_pure, id_pure_eq, except_toOption_error]
      | ok _ =>
          have hhdr := (CompressedSNARK.validateIVCHeader_eq_ok_iff _ _ _ _ _ _ _ _ _).mp hv
          have hrx2 : recSnark.rU2.x.size = 2 := hhdr.rU2_x_size
          have hlx2 : recSnark.l_u2.x.size = 2 := hhdr.l_u2_x_size
          simp only [except_ok_bind]
          unfold Vesta.NIFS.proveChecked
          by_cases hpre : (!pp.shapeSecondary.isWellFormed ||
              decide (pp.shapeSecondary.minGenerators > pp.ckSecondary.gens.size) ||
              recSnark.rW2.W.size != pp.shapeSecondary.numAux ||
              recSnark.rW2.E.size != pp.shapeSecondary.numCons ||
              recSnark.l_w2.W.size != pp.shapeSecondary.numAux ||
              recSnark.rU2.x.size != pp.shapeSecondary.numPub ||
              recSnark.l_u2.x.size != pp.shapeSecondary.numPub) = true
          · have hpreF : (!pp.shapeSecondary.isWellFormed ||
                decide (pp.shapeSecondary.minGenerators > pp.ckSecondary.gens.size) ||
                recSnark.rW2.W.size != pp.shapeSecondary.numAux ||
                recSnark.rW2.E.size != pp.shapeSecondary.numCons ||
                recSnark.l_w2.W.size != pp.shapeSecondary.numAux ||
                recSnark.rU2.x.size != pp.shapeSecondary.numPub ||
                recSnark.l_u2.x.size != pp.shapeSecondary.numPub ||
                recSnark.rU2.x.size != 2 || recSnark.l_u2.x.size != 2) = true := by
              simp [hpre]
            rw [hpreF]
            simp only [↓reduceIte, simulateQ_pure, id_pure_eq, except_toOption_error]
            revert hpre
            simp only [Bool.or_eq_true, decide_eq_true_eq]
            intro hpre
            rcases hpre with ((((((h1 | h2) | h3) | h4) | h5) | h6) | h7)
            · simp [h1, except_throw_bind, except_toOption_error]
            · simp [h2, except_throw_bind]; split_ifs <;> rfl
            · simp [h3, except_throw_bind]; split_ifs <;> rfl
            · simp [h4, except_throw_bind]; split_ifs <;> rfl
            · simp [h5, except_throw_bind]; split_ifs <;> rfl
            · simp [h6, except_throw_bind]; split_ifs <;> rfl
            · simp [h7, except_throw_bind]; split_ifs <;> rfl
          · have hpreB : (!pp.shapeSecondary.isWellFormed) = false ∧
                ¬(pp.shapeSecondary.minGenerators > pp.ckSecondary.gens.size) ∧
                (recSnark.rW2.W.size != pp.shapeSecondary.numAux) = false ∧
                (recSnark.rW2.E.size != pp.shapeSecondary.numCons) = false ∧
                (recSnark.l_w2.W.size != pp.shapeSecondary.numAux) = false ∧
                (recSnark.rU2.x.size != pp.shapeSecondary.numPub) = false ∧
                (recSnark.l_u2.x.size != pp.shapeSecondary.numPub) = false := by
              revert hpre
              simp only [Bool.or_eq_true, decide_eq_true_eq, not_or]
              intro h
              exact ⟨Bool.eq_false_iff.mpr h.1.1.1.1.1.1, h.1.1.1.1.1.2,
                Bool.eq_false_iff.mpr h.1.1.1.1.2, Bool.eq_false_iff.mpr h.1.1.1.2,
                Bool.eq_false_iff.mpr h.1.1.2, Bool.eq_false_iff.mpr h.1.2,
                Bool.eq_false_iff.mpr h.2⟩
            have hpreB2 : decide (pp.shapeSecondary.minGenerators > pp.ckSecondary.gens.size) = false :=
              decide_eq_false hpreB.2.1
            have hrxF : (recSnark.rU2.x.size != 2) = false := by simp [hrx2]
            have hlxF : (recSnark.l_u2.x.size != 2) = false := by simp [hlx2]
            simp only [hpreB2]
            simp only [hpreB.1, hpreB.2.1, hpreB.2.2.1, hpreB.2.2.2.1, hpreB.2.2.2.2.1,
              hpreB.2.2.2.2.2.1, hpreB.2.2.2.2.2.2, hrxF, hlxF, Bool.false_or, Bool.false_eq_true,
              ↓reduceIte]
            cases hct : Vesta.commitTChecked pp.shapeSecondary pp.ckSecondary recSnark.rU2 recSnark.rW2
                recSnark.l_u2 recSnark.l_w2 rand.rTnifsU2 with
            | error _ =>
                simp [simulateQ_pure, id_pure_eq, except_toOption_error]
            | ok p =>
                rcases p with ⟨T, commT⟩
                simp only [except_ok_bind, simulateQ_bind, simulateQ_concreteNovaROImpl_vestaQuery,
                  id_bind_val]
                rw [vestaNIFS_challenge_eq pp.digest.primary recSnark.rU2 recSnark.l_u2 commT hrx2]
                set r2 := PallasFp.ofNat (VestaFp.toNat
                  (cycleNovaNIFSChallengeWith (by decide)
                    (poseidonPerm BellaNova.Vesta.poseidonT3Params)
                    (Vesta.toCycleNIFSInput pp.digest.primary recSnark.rU2 recSnark.l_u2 commT)) %
                  2 ^ nifsChallBits)
                cases hu : recSnark.rU2.foldChecked recSnark.l_u2 commT r2 with
                | error _ =>
                    cases hw : recSnark.rW2.foldChecked recSnark.l_w2 T rand.rTnifsU2 r2 <;>
                      simp [simulateQ_pure, id_pure_eq, except_toOption_error]
                | ok rU2' =>
                    cases hw : recSnark.rW2.foldChecked recSnark.l_w2 T rand.rTnifsU2 r2 with
                    | error _ =>
                        simp [simulateQ_pure, id_pure_eq, except_toOption_error]
                    | ok rW2' =>
                        simp only [except_ok_bind, simulateQ_concreteNovaROImpl_liftM]
                        exact (romProveBranches_eq pp recSnark rand { commT := commT } rU2' rW2'
                          (romInitCompressedTranscript_matches pp.digest recSnark.i recSnark.z0 recSnark.zi
                            recSnark.rU1 recSnark.rU2 recSnark.l_u2 { commT := commT } recSnark.ri1 recSnark.ri2)
                          _ _ _ _ _ _ : _)

private theorem pushLimbs4LE_size (ba : ByteArray) (l : Limbs4) :
    (BellaNova.MSM.pushLimbs4LE ba l).size = ba.size + 32 := by
  rw [pushLimbs4LE_eq_append, ByteArray.size_append]
  show ba.size + (BellaNova.MSM.pushLimbs4LE ByteArray.empty l).data.toList.length = ba.size + 32
  rw [pushLimbs4LE_empty_length]

private theorem pushUInt32LE_size (ba : ByteArray) (v : UInt32) :
    (CompressedCodec.pushUInt32LE ba v).size = ba.size + 4 := by
  unfold CompressedCodec.pushUInt32LE; simp [ByteArray.size_push]

private theorem pushVestaFp32_size (ba : ByteArray) (x : VestaFp) :
    (CompressedCodec.pushVestaFp32 ba x).size = ba.size + 32 := by
  unfold CompressedCodec.pushVestaFp32; exact pushLimbs4LE_size ba x.toLimbs4

private theorem pushPallasFp32_size (ba : ByteArray) (x : PallasFp) :
    (CompressedCodec.pushPallasFp32 ba x).size = ba.size + 32 := by
  unfold CompressedCodec.pushPallasFp32; exact pushLimbs4LE_size ba x.toLimbs4

private theorem pushPallasAffine33_size (ba : ByteArray) (p : BellaNova.Pallas.Affine) :
    (CompressedCodec.pushPallasAffine33 ba p).size = ba.size + 33 := by
  unfold CompressedCodec.pushPallasAffine33 CompressedCodec.pushAffine33With
  split_ifs <;> simp [pushLimbs4LE_size, ByteArray.size_push]

private theorem pushVestaAffine33_size (ba : ByteArray) (p : BellaNova.Vesta.Affine) :
    (CompressedCodec.pushVestaAffine33 ba p).size = ba.size + 33 := by
  unfold CompressedCodec.pushVestaAffine33 CompressedCodec.pushAffine33With
  split_ifs <;> simp [pushLimbs4LE_size, ByteArray.size_push]

private theorem pushArrayWith_size {α : Type} (f : ByteArray → α → ByteArray) (k : Nat)
    (hk : ∀ ba a, (f ba a).size = ba.size + k) (ba : ByteArray) (arr : Array α) :
    (CompressedCodec.pushArrayWith f ba arr).size = ba.size + 4 + k * arr.size := by
  unfold CompressedCodec.pushArrayWith CompressedCodec.pushUInt32LE
  dsimp only [Id.run]
  rw [forIn_arr_id_foldl, ← Array.foldl_toList]
  have hfold : ∀ (l : List α) (acc : ByteArray), (l.foldl f acc).size = acc.size + k * l.length := by
    intro l; induction l with
    | nil => intro acc; simp
    | cons x xs ih => intro acc; simp only [List.foldl_cons, ih, hk, List.length_cons]; ring
  dsimp only [bind, pure]
  rw [hfold]
  simp [ByteArray.size_push]

private theorem forIn_arr_push_size {α : Type} (f : ByteArray → α → ByteArray) (k : Nat)
    (hk : ∀ ba a, (f ba a).size = ba.size + k) (ba : ByteArray) (arr : Array α) :
    (forIn arr ba (fun v acc => pure (ForInStep.yield (f acc v))) : Id ByteArray).run.size =
      ba.size + k * arr.size := by
  have hdo : (forIn arr ba (fun v acc => pure (ForInStep.yield (f acc v))) : Id ByteArray) =
      (do let __s ← forIn arr ba (fun v acc => pure (ForInStep.yield (f acc v))); pure __s) := by
    rfl
  rw [hdo, forIn_arr_id_foldl, ← Array.foldl_toList]
  have hfold : ∀ (l : List α) (acc : ByteArray), (l.foldl f acc).size = acc.size + k * l.length := by
    intro l; induction l with
    | nil => intro acc; simp
    | cons x xs ih => intro acc; simp only [List.foldl_cons, ih, hk, List.length_cons]; ring
  dsimp only [Id.run]
  rw [hfold, Array.size_eq_length_toList]

private theorem pushPallasRelaxedInst_size (ba : ByteArray) (u : Pallas.RelaxedR1CSInstance)
    (hx : u.x.size = 2) :
    (CompressedCodec.pushPallasRelaxedInst ba u).size = ba.size + 166 := by
  unfold CompressedCodec.pushPallasRelaxedInst
  rw [pushArrayWith_size _ 32 pushVestaFp32_size, pushVestaFp32_size,
    pushPallasAffine33_size, pushPallasAffine33_size, hx]

private theorem pushVestaRelaxedInst_size (ba : ByteArray) (u : Vesta.RelaxedR1CSInstance)
    (hx : u.x.size = 2) :
    (CompressedCodec.pushVestaRelaxedInst ba u).size = ba.size + 166 := by
  unfold CompressedCodec.pushVestaRelaxedInst
  rw [pushArrayWith_size _ 32 pushPallasFp32_size, pushPallasFp32_size,
    pushVestaAffine33_size, pushVestaAffine33_size, hx]

private theorem pushVestaFreshInst_size (ba : ByteArray) (u : Vesta.R1CSInstance)
    (hx : u.x.size = 2) :
    (CompressedCodec.pushVestaFreshInst ba u).size = ba.size + 101 := by
  unfold CompressedCodec.pushVestaFreshInst
  rw [pushArrayWith_size _ 32 pushPallasFp32_size, pushVestaAffine33_size, hx]

private theorem pushUniPolyDeg2_size {F : Type} (pushF : ByteArray → F → ByteArray)
    (hF : ∀ ba x, (pushF ba x).size = ba.size + 32) (ba : ByteArray) (p : UniPolyDeg2 F) :
    (CompressedCodec.pushUniPolyDeg2 pushF ba p).size = ba.size + 64 := by
  unfold CompressedCodec.pushUniPolyDeg2
  rw [hF, hF]

private theorem pushUniPolyDeg3_size {F : Type} (pushF : ByteArray → F → ByteArray)
    (hF : ∀ ba x, (pushF ba x).size = ba.size + 32) (ba : ByteArray) (p : UniPolyDeg3 F) :
    (CompressedCodec.pushUniPolyDeg3 pushF ba p).size = ba.size + 96 := by
  unfold CompressedCodec.pushUniPolyDeg3
  rw [hF, hF, hF]

private theorem pushIPAProof_size {Pt F : Type} (pushPt : ByteArray → Pt → ByteArray)
    (pushF : ByteArray → F → ByteArray)
    (hPt : ∀ ba p, (pushPt ba p).size = ba.size + 33)
    (hF : ∀ ba x, (pushF ba x).size = ba.size + 32)
    (ba : ByteArray) (pf : IPAProof Pt F) :
    (CompressedCodec.pushIPAProof pushPt pushF ba pf).size =
      ba.size + 105 + 33 * pf.L.size + 33 * pf.R.size := by
  unfold CompressedCodec.pushIPAProof
  rw [hF, hF, hPt, pushArrayWith_size _ 33 hPt, pushArrayWith_size _ 33 hPt]
  omega

private theorem pushRelaxedR1CSSNARK_size {Pt F : Type} (pushPt : ByteArray → Pt → ByteArray)
    (pushF : ByteArray → F → ByteArray)
    (hPt : ∀ ba p, (pushPt ba p).size = ba.size + 33)
    (hF : ∀ ba x, (pushF ba x).size = ba.size + 32)
    (ba : ByteArray) (s : RelaxedR1CSSNARK Pt F) :
    (CompressedCodec.pushRelaxedR1CSSNARK pushPt pushF ba s).size =
      ba.size + 341 + 96 * s.outerProof.polys.size + 64 * s.innerProof.polys.size +
        64 * s.batchProof.polys.size + 33 * s.ipaProof.L.size + 33 * s.ipaProof.R.size := by
  unfold CompressedCodec.pushRelaxedR1CSSNARK
  rw [pushIPAProof_size pushPt pushF hPt hF, hF, hF,
    pushArrayWith_size _ 64 (pushUniPolyDeg2_size pushF hF), hF,
    pushArrayWith_size _ 64 (pushUniPolyDeg2_size pushF hF),
    hF, hF, hF, hF,
    pushArrayWith_size _ 96 (pushUniPolyDeg3_size pushF hF)]
  ring

private theorem ipacore_verifyWith_ok_inv {Affine Jacobian Scalar : Type}
    [PrimeField Scalar] [TranscriptField Scalar]
    (ops : IPACurveOps Affine Jacobian Scalar) (side : String) (deriveU? : Option Affine)
    (gensCount : Nat) (ckH : Affine) (commitChecked : Array Scalar → Except String Jacobian)
    (tr : ByteTranscript) (comm : Affine) (rPoint : Array Scalar) (vEval : Scalar)
    (proof : IPAProof Affine Scalar) (trOut : ByteTranscript)
    (hOk : IPACore.verifyWith ops side deriveU? gensCount ckH commitChecked tr comm rPoint vEval proof =
      Except.ok trOut) :
    1 ≤ rPoint.size ∧ rPoint.size ≤ 62 ∧
    proof.L.size = rPoint.size ∧ proof.R.size = rPoint.size ∧
    ops.affineIsOnCurve proof.rSchnorr = true ∧
    (∀ i (_hi : i < proof.L.size), ops.affineIsOnCurve proof.L[i] = true) ∧
    (∀ i (_hi : i < proof.R.size), ops.affineIsOnCurve proof.R[i] = true) := by
  unfold IPACore.verifyWith at hOk
  dsimp only at hOk
  have peel : ∀ {P : Prop} [Decidable P] (e : String) (k : Except String ByteTranscript),
      (if P then match (throw e : Except String Unit) with
        | Except.error err => Except.error err | Except.ok _ => k else k) = Except.ok trOut →
      ¬ P ∧ k = Except.ok trOut := by
    intro P _ e k hk
    by_cases hP : P
    · rw [ite_eq_left hP] at hk; cases hk
    · rw [ite_eq_right hP] at hk; exact ⟨hP, hk⟩
  obtain ⟨hc1, hOk⟩ := peel _ _ hOk
  obtain ⟨hc2, hOk⟩ := peel _ _ hOk
  obtain ⟨_, hOk⟩ := peel _ _ hOk
  obtain ⟨hc4, hOk⟩ := peel _ _ hOk
  obtain ⟨hc5, hOk⟩ := peel _ _ hOk
  cases deriveU? with
  | none => cases hOk
  | some U =>
      dsimp only at hOk
      obtain ⟨_, hOk⟩ := peel _ _ hOk
      obtain ⟨_, hOk⟩ := peel _ _ hOk
      obtain ⟨_, hOk⟩ := peel _ _ hOk
      obtain ⟨hc7, hOk⟩ := peel _ _ hOk
      obtain ⟨hc8, hOk⟩ := peel _ _ hOk
      obtain ⟨hc9, _⟩ := peel _ _ hOk
      clear hOk peel
      simp only [bne_iff_ne, ne_eq, not_lt, Bool.not_eq_true, beq_iff_eq, Bool.not_eq_false'] at hc1 hc2 hc4 hc5 hc7 hc8 hc9
      refine ⟨by omega, by omega, by omega, by omega, hc7, ?_, ?_⟩
      · intro i hi; exact (Array.all_eq_true.mp hc8) i hi
      · intro i hi; exact (Array.all_eq_true.mp hc9) i hi

private theorem relaxedNIFS_verify_ok_inv {Scalar Affine Jacobian GP Inst : Type}
    [PrimeField Scalar] (prefix_ : String)
    (ops : RelaxedNIFSOps Scalar Affine Jacobian GP Inst)
    (tr : ByteTranscript) (U1 : Inst) (proof : RelaxedNIFSProof Inst Affine)
    (uStar : Inst) (tr' : ByteTranscript)
    (hOk : RelaxedNIFSCore.verify prefix_ ops tr U1 proof = Except.ok (uStar, tr')) :
    ops.affineIsOnCurve (ops.instCommW U1) = true ∧
    ops.affineIsOnCurve (ops.instCommE U1) = true ∧
    ops.affineIsOnCurve (ops.instCommW proof.U2) = true ∧
    ops.affineIsOnCurve (ops.instCommE proof.U2) = true ∧
    ops.affineIsOnCurve proof.commT = true ∧
    (ops.instX proof.U2).size = (ops.instX U1).size := by
  unfold RelaxedNIFSCore.verify at hOk
  dsimp only at hOk
  have peel : ∀ {P : Prop} [Decidable P] (e : String) (k : Except String (Inst × ByteTranscript)),
      (if P then match (throw e : Except String Unit) with
        | Except.error err => Except.error err | Except.ok _ => k else k) = Except.ok (uStar, tr') →
      ¬ P ∧ k = Except.ok (uStar, tr') := by
    intro P _ e k hk
    by_cases hP : P
    · rw [ite_eq_left hP] at hk; cases hk
    · rw [ite_eq_right hP] at hk; exact ⟨hP, hk⟩
  obtain ⟨hc1, hOk⟩ := peel _ _ hOk
  obtain ⟨hc2, hOk⟩ := peel _ _ hOk
  obtain ⟨hc3, hOk⟩ := peel _ _ hOk
  obtain ⟨hc4, hOk⟩ := peel _ _ hOk
  obtain ⟨hc5, hOk⟩ := peel _ _ hOk
  obtain ⟨hc6, _⟩ := peel _ _ hOk
  clear hOk peel
  simp only [Bool.not_eq_true, Bool.not_eq_false', bne_iff_ne, ne_eq, not_not] at hc1 hc2 hc3 hc4 hc5 hc6
  exact ⟨hc1, hc2, hc3, hc4, hc5, hc6.symm⟩

private theorem vesta_nifs_verify_ok_inv (d : VestaFp)
    (U1 : Vesta.RelaxedR1CSInstance) (u2 : Vesta.R1CSInstance) (pf : Vesta.NIFSProof)
    (uStar : Vesta.RelaxedR1CSInstance)
    (hOk : Vesta.NIFS.verify d U1 u2 pf = Except.ok uStar) :
    uStar.x.size = U1.x.size ∧ U1.commW.isOnCurve = true ∧ U1.commE.isOnCurve = true ∧
    u2.commW.isOnCurve = true ∧ pf.commT.isOnCurve = true := by
  unfold Vesta.NIFS.verify at hOk
  dsimp only at hOk
  have peel : ∀ {P : Prop} [Decidable P] (e : String) (k : Except String Vesta.RelaxedR1CSInstance),
      (if P then match (throw e : Except String Unit) with
        | Except.error err => Except.error err | Except.ok _ => k else k) = Except.ok uStar →
      ¬ P ∧ k = Except.ok uStar := by
    intro P _ e k hk
    by_cases hP : P
    · rw [ite_eq_left hP] at hk; cases hk
    · rw [ite_eq_right hP] at hk; exact ⟨hP, hk⟩
  obtain ⟨hc1, hOk⟩ := peel _ _ hOk
  obtain ⟨hc2, hOk⟩ := peel _ _ hOk
  obtain ⟨hc3, hOk⟩ := peel _ _ hOk
  obtain ⟨hc4, hOk⟩ := peel _ _ hOk
  obtain ⟨hc5, hOk⟩ := peel _ _ hOk
  obtain ⟨_, hOk⟩ := peel _ _ hOk
  dsimp only [pure, Except.pure] at hOk
  cases hOk
  simp only [Bool.not_eq_true, Bool.not_eq_false', bne_iff_ne, ne_eq, not_not] at hc1 hc2 hc3 hc4 hc5
  refine ⟨?_, hc1, hc2, hc3, hc4⟩
  unfold Vesta.RelaxedR1CSInstance.fold
  simp [hc5]

private theorem spartan_verify_sizes {Affine Jacobian Scalar CK Inst : Type}
    [PrimeField Scalar] [TranscriptField Scalar]
    (ops : SpartanOps Affine Jacobian Scalar CK Inst) (side : String)
    (shape : R1CSShape Scalar) (ck : CK) (tr : ByteTranscript) (U : Inst)
    (proof : RelaxedR1CSSNARK Affine Scalar) (trOut : ByteTranscript)
    (hVerify : SpartanCore.verifyWith ops side shape ck tr U proof = Except.ok trOut)
    (hIPAInv : ∀ (ck : CK) (tr7 : ByteTranscript) (c : Affine) (rU : Array Scalar) (vU : Scalar)
        (ipaPf : IPAProof Affine Scalar) (out : ByteTranscript),
        ops.ipaVerify ck tr7 c rU vU ipaPf = Except.ok out →
        1 ≤ rU.size ∧ rU.size ≤ 62 ∧
        ipaPf.L.size = rU.size ∧ ipaPf.R.size = rU.size ∧
        ops.ipaOps.affineIsOnCurve ipaPf.rSchnorr = true ∧
        (∀ i (_hi : i < ipaPf.L.size), ops.ipaOps.affineIsOnCurve ipaPf.L[i] = true) ∧
        (∀ i (_hi : i < ipaPf.R.size), ops.ipaOps.affineIsOnCurve ipaPf.R[i] = true)) :
    proof.outerProof.polys.size = shape.numRoundsX ∧
    proof.innerProof.polys.size = shape.numRoundsY ∧
    proof.batchProof.polys.size = shape.numRoundsK ∧
    proof.ipaProof.L.size = shape.numRoundsK ∧
    proof.ipaProof.R.size = shape.numRoundsK ∧
    1 ≤ shape.numRoundsK ∧ shape.numRoundsK ≤ 62 ∧
    ops.ipaOps.affineIsOnCurve proof.ipaProof.rSchnorr = true ∧
    (∀ i (_hi : i < proof.ipaProof.L.size), ops.ipaOps.affineIsOnCurve proof.ipaProof.L[i] = true) ∧
    (∀ i (_hi : i < proof.ipaProof.R.size), ops.ipaOps.affineIsOnCurve proof.ipaProof.R[i] = true) := by
  rw [SpartanCore.verifyWith_spec_iff] at hVerify
  rcases hVerify with ⟨_, _, _, _, _, rX, tr2', r'Y, tr4', rU, tr6', hOut, hIn, hBat, hIPA⟩
  have hOutSz : proof.outerProof.polys.size = shape.numRoundsX := by
    unfold SpartanCore.verifyOuterStage at hOut
    dsimp only at hOut
    cases hd : Sumcheck.verifyDeg3
        (ops.squeezeArray (SpartanCore.initTranscript ops shape tr U) "outer_tau" shape.numRoundsX).2
        "outer" shape.numRoundsX 0 proof.outerProof with
    | error _ => simp [hd, bind, Except.bind] at hOut
    | ok v => exact (Sumcheck.verifyDeg3_eq_ok_iff ..).mp hd |>.1
  have hInSz : proof.innerProof.polys.size = shape.numRoundsY := by
    unfold SpartanCore.verifyInnerStage at hIn
    dsimp only at hIn
    cases hd : Sumcheck.verifyDeg2
        (TranscriptField.squeeze (F := Scalar) tr2' "inner_r").2 "inner" shape.numRoundsY
        (proof.vA + (TranscriptField.squeeze (F := Scalar) tr2' "inner_r").1 * proof.vB +
          (TranscriptField.squeeze (F := Scalar) tr2' "inner_r").1 *
            (TranscriptField.squeeze (F := Scalar) tr2' "inner_r").1 * proof.vC)
        proof.innerProof with
    | error _ => rw [hd] at hIn; cases hIn
    | ok v => exact (Sumcheck.verifyDeg2_eq_ok_iff ..).mp hd |>.1
  have hBatRes : proof.batchProof.polys.size = shape.numRoundsK ∧ rU.size = shape.numRoundsK := by
    unfold SpartanCore.verifyBatchStage at hBat
    dsimp only at hBat
    cases hd : Sumcheck.verifyDeg2
        (TranscriptField.squeeze (F := Scalar) tr4' "batch_beta").2 "batch" shape.numRoundsK
        (proof.vW + (TranscriptField.squeeze (F := Scalar) tr4' "batch_beta").1 * proof.vE)
        proof.batchProof with
    | error _ => rw [hd] at hBat; cases hBat
    | ok v =>
        rcases v with ⟨rU', eB, tr6⟩
        have hok := (Sumcheck.verifyDeg2_eq_ok_iff ..).mp hd |>.1
        have hrs := Sumcheck.verifyDeg2_rs_size _ _ _ _ _ _ _ _ hd
        rw [hd] at hBat
        dsimp only [bind, Except.bind] at hBat
        split_ifs at hBat; simp at hBat
        rcases hBat with ⟨rfl, _⟩
        exact ⟨hok, hrs⟩
  unfold SpartanCore.verifyIPAStage at hIPA
  dsimp only at hIPA
  have hIPARes := hIPAInv ck _ _ rU _ proof.ipaProof trOut hIPA
  rw [hBatRes.2] at hIPARes
  exact ⟨hOutSz, hInSz, hBatRes.1, hIPARes.2.2.1, hIPARes.2.2.2.1,
    hIPARes.1, hIPARes.2.1, hIPARes.2.2.2.2.1, hIPARes.2.2.2.2.2.1, hIPARes.2.2.2.2.2.2⟩

/-- **Succinctness of `CompressedSNARK.toBytes` (`D83`)**:
every `proof` accepted by `CompressedSNARK.verify pp proof numSteps z0` serializes to
**exact** byte length `compressedSNARKByteSize pp = O(arity + log |circuit|)`, with **zero**
growth in the IVC step count `numSteps`. -/
theorem compressedSNARK_succinct_byteSize {arity : Nat} {UserH : Type}
    (pp : PublicParams arity UserH) (proof : CompressedSNARK arity)
    (numSteps : Nat) (z0 : Vector VestaFp arity)
    (hVer : (CompressedSNARK.verify pp proof numSteps z0).isOk = true) :
    proof.toBytes.size = compressedSNARKByteSize pp := by
  cases hOk : CompressedSNARK.verify pp proof numSteps z0 with
  | error _ => rw [hOk] at hVer; cases hVer
  | ok out =>
      have hV := ((BellaNova.Nova.CompressedSNARK.verify_eq_ok_iff pp proof numSteps z0 out).mp hOk).1
      rcases hV with ⟨hH, _, u2Star, hnifs, ⟨u1Star, trP1, trP2, hFoldP, hSnarkP⟩,
        u2S, ⟨trS1, trS2, hFoldS, hSnarkS⟩⟩
      rcases hH with ⟨_, _, hl_x, hr1_x, hr2_x, _, _, _, _, _, _, _, _, _⟩
      have hFoldP' := relaxedNIFS_verify_ok_inv "Pallas" _ _ _ _ _ _ hFoldP
      have hnifs' := vesta_nifs_verify_ok_inv _ _ _ _ _ hnifs
      have hFoldS' := relaxedNIFS_verify_ok_inv "Vesta" _ _ _ _ _ _ hFoldS
      have hPrim := spartan_verify_sizes Pallas.RelaxedR1CSSNARK.ops "Pallas" pp.shapePrimary
        pp.ckPrimary trP1 u1Star proof.snarkPrimary trP2 hSnarkP (fun ck tr7 c rU vU ipaPf trO hI => by
          unfold Pallas.RelaxedR1CSSNARK.ops Pallas.IPA.verify at hI
          exact ipacore_verifyWith_ok_inv _ _ _ _ _ _ _ _ _ _ _ _ hI)
      have hSec := spartan_verify_sizes Vesta.RelaxedR1CSSNARK.ops "Vesta" pp.shapeSecondary
        pp.ckSecondary trS1 u2S proof.snarkSecondary trS2 hSnarkS (fun ck tr7 c rU vU ipaPf trO hI => by
          unfold Vesta.RelaxedR1CSSNARK.ops Vesta.IPA.verify at hI
          exact ipacore_verifyWith_ok_inv _ _ _ _ _ _ _ _ _ _ _ _ hI)
      unfold Pallas.relaxedNIFSOps at hFoldP'
      unfold Vesta.relaxedNIFSOps at hFoldS'
      have hzkP_x : proof.zkFoldPrimary.U2.x.size = 2 := hFoldP'.2.2.2.2.2.trans hr1_x
      have hzkS_x : proof.zkFoldSecondary.U2.x.size = 2 := hFoldS'.2.2.2.2.2.trans hnifs'.1 |>.trans hr2_x
      unfold CompressedSNARK.toBytes compressedSNARKByteSize snarkBranchByteSize
      simp only [Id.run_bind, Id.run_pure]
      rw [pushPallasFp32_size, pushVestaFp32_size,
        forIn_arr_push_size CompressedCodec.pushVestaFp32 32 pushVestaFp32_size]
      rw [pushRelaxedR1CSSNARK_size CompressedCodec.pushVestaAffine33 CompressedCodec.pushPallasFp32
        pushVestaAffine33_size pushPallasFp32_size]
      rw [pushRelaxedR1CSSNARK_size CompressedCodec.pushPallasAffine33 CompressedCodec.pushVestaFp32
        pushPallasAffine33_size pushVestaFp32_size]
      rw [pushVestaAffine33_size, pushVestaRelaxedInst_size _ _ hzkS_x,
        pushPallasAffine33_size, pushPallasRelaxedInst_size _ _ hzkP_x,
        pushVestaAffine33_size, pushVestaFreshInst_size _ _ hl_x,
        pushVestaRelaxedInst_size _ _ hr2_x, pushPallasRelaxedInst_size _ _ hr1_x,
        pushUInt32LE_size]
      have hMag : ((ByteArray.emptyWithCapacity 12288).append CompressedCodec.compressedMagic).size = 8 := by
        have he : (ByteArray.emptyWithCapacity 12288).size = 0 := rfl
        have hm : CompressedCodec.compressedMagic.size = 8 := by decide
        change (ByteArray.emptyWithCapacity 12288 ++ CompressedCodec.compressedMagic).size = 8
        rw [ByteArray.size_append, he, hm]
      have hzi : proof.zi.toArray.size = arity := proof.zi.size_toArray
      rw [hMag, hzi, hPrim.1, hPrim.2.1, hPrim.2.2.1, hPrim.2.2.2.1, hPrim.2.2.2.2.1,
        hSec.1, hSec.2.1, hSec.2.2.1, hSec.2.2.2.1, hSec.2.2.2.2.1]
      ring

private theorem byte_append_assoc (a b c : ByteArray) : (a ++ b) ++ c = a ++ (b ++ c) := by
  apply ByteArray.ext
  rw [ByteArray.data_append, ByteArray.data_append, ByteArray.data_append, ByteArray.data_append,
    Array.append_assoc]

private theorem byte_extract_zero_size (b : ByteArray) : b.extract 0 b.size = b := by
  apply ByteArray.ext; simp

private theorem byte_extract_zero_zero (b : ByteArray) : b.extract 0 0 = ByteArray.empty := by
  apply ByteArray.ext; simp

private theorem byte_extract_push (b : ByteArray) (pos : Nat) (hp : pos < b.size) :
    b.extract 0 (pos + 1) = (b.extract 0 pos).push (b.get! pos) := by
  dsimp only [ByteArray.size] at hp
  apply ByteArray.ext
  rw [ByteArray.data_extract, ByteArray.data_push, ByteArray.data_extract]
  apply Array.ext_getElem?
  intro j
  rw [Array.getElem?_extract, Array.getElem?_push, Array.getElem?_extract]
  simp only [Nat.sub_zero, Array.size_extract]
  have hlt : pos ≤ b.data.size := Nat.le_of_lt hp
  rw [Nat.min_eq_left hlt]
  by_cases hj : j < pos
  · rw [ite_eq_left (by omega : j < min (pos + 1) b.data.size),
      ite_eq_right (by omega : j ≠ pos), ite_eq_left hj]
  · by_cases hje : j = pos
    · rw [hje, ite_eq_left (by omega : pos < min (pos + 1) b.data.size), ite_eq_left rfl]
      simp only [Nat.zero_add, ByteArray.get!]
      cases b with | mk bs =>
      dsimp only at hp ⊢
      rw [getElem!_pos bs pos hp, Array.getElem?_eq_getElem hp]
    · rw [ite_eq_right (by omega : ¬ j < min (pos + 1) b.data.size),
        ite_eq_right hje, ite_eq_right hj]

private theorem byte_get_append_left (a b : ByteArray) {i : Nat} (hi : i < a.size) :
    (a ++ b).get! i = a.get! i := by
  unfold ByteArray.get!; dsimp only
  rw [ByteArray.data_append]
  have h1 : i < (a.data ++ b.data).size := by
    rw [Array.size_append]; change i < a.data.size at hi; omega
  rw [getElem!_pos (a.data ++ b.data) i h1, getElem!_pos a.data i hi,
    Array.getElem_append_left hi]

private theorem byte_get_append_right (a b : ByteArray) (i : Nat) :
    (a ++ b).get! (a.size + i) = b.get! i := by
  unfold ByteArray.get!; dsimp only
  rw [ByteArray.data_append]
  by_cases hi : i < b.size
  · have h1 : a.size + i < (a.data ++ b.data).size := by
      rw [Array.size_append]; change a.data.size + i < a.data.size + b.data.size
      exact Nat.add_lt_add_left hi _
    rw [getElem!_pos (a.data ++ b.data) (a.size + i) h1, getElem!_pos b.data i hi]
    change (a.data ++ b.data)[a.data.size + i] = b.data[i]
    rw [Array.getElem_append_right (Nat.le_add_right a.data.size i)]
    congr 1; exact Nat.add_sub_cancel_left a.data.size i
  · have h1 : ¬ a.size + i < (a.data ++ b.data).size := by
      rw [Array.size_append]; change ¬ i < b.data.size at hi
      change ¬ a.data.size + i < a.data.size + b.data.size; omega
    rw [getElem!_neg (a.data ++ b.data) (a.size + i) h1, getElem!_neg b.data i hi]

private theorem byte_get_append_mid (a b c : ByteArray) {i : Nat} (hi : i < b.size) :
    (a ++ b ++ c).get! (a.size + i) = b.get! i := by
  rw [byte_append_assoc, byte_get_append_right, byte_get_append_left _ _ hi]

private theorem nat_and_255 (x : Nat) : x &&& 255 = x % 256 := by
  simpa using Nat.and_two_pow_sub_one_eq_mod x 8

private theorem u64FromBytes_4_toNat (b0 b1 b2 b3 : UInt8) :
    (u64FromBytes b0 b1 b2 b3 0 0 0 0).toNat =
      b0.toNat ||| b1.toNat <<< 8 ||| b2.toNat <<< 16 ||| b3.toNat <<< 24 := by
  unfold u64FromBytes
  have hz32 : (0 : UInt8).toUInt64 <<< 32 = 0 := rfl
  have hz40 : (0 : UInt8).toUInt64 <<< 40 = 0 := rfl
  have hz48 : (0 : UInt8).toUInt64 <<< 48 = 0 := rfl
  have hz56 : (0 : UInt8).toUInt64 <<< 56 = 0 := rfl
  have hb0 : b0.toNat < 256 := b0.toBitVec.isLt
  have hb1 : b1.toNat < 256 := b1.toBitVec.isLt
  have hb2 : b2.toNat < 256 := b2.toBitVec.isLt
  have hb3 : b3.toNat < 256 := b3.toBitVec.isLt
  simp only [hz32, hz40, hz48, hz56, UInt64.or_zero]
  rw [UInt64.toNat_or, UInt64.toNat_or, UInt64.toNat_or,
    UInt64.toNat_shiftLeft, UInt64.toNat_shiftLeft, UInt64.toNat_shiftLeft,
    UInt8.toNat_toUInt64, UInt8.toNat_toUInt64, UInt8.toNat_toUInt64, UInt8.toNat_toUInt64]
  have h8 : (8 : UInt64).toNat % 64 = 8 := rfl
  have h16 : (16 : UInt64).toNat % 64 = 16 := rfl
  have h24 : (24 : UInt64).toNat % 64 = 24 := rfl
  rw [h8, h16, h24,
    Nat.mod_eq_of_lt (by simp only [Nat.shiftLeft_eq]; omega : b1.toNat <<< 8 < 2 ^ 64),
    Nat.mod_eq_of_lt (by simp only [Nat.shiftLeft_eq]; omega : b2.toNat <<< 16 < 2 ^ 64),
    Nat.mod_eq_of_lt (by simp only [Nat.shiftLeft_eq]; omega : b3.toNat <<< 24 < 2 ^ 64)]

private theorem u32_toNat_recombine (v : UInt32) :
    (UInt8.ofNat (v.toNat &&& 255)).toNat ||| (UInt8.ofNat (v.toNat >>> 8 &&& 255)).toNat <<< 8 |||
      (UInt8.ofNat (v.toNat >>> 16 &&& 255)).toNat <<< 16 |||
      (UInt8.ofNat (v.toNat >>> 24 &&& 255)).toNat <<< 24 = v.toNat := by
  have hvt : v.toNat < 2 ^ 32 := v.toBitVec.isLt
  have h64n : ∀ n, n < 64 → (UInt64.ofNat n).toNat % 64 = n := fun n hn => by
    change (n % 2 ^ 64) % 64 = n; rw [Nat.mod_eq_of_lt (by omega : n < 2 ^ 64), Nat.mod_eq_of_lt hn]
  have hu := congrArg UInt64.toNat (u64FromBytes_u64Byte (UInt64.ofNat v.toNat))
  have hv : (UInt64.ofNat v.toNat).toNat = v.toNat := by
    change v.toNat % 2 ^ 64 = v.toNat; rw [Nat.mod_eq_of_lt (by omega)]
  have hkb : ∀ k, k < 8 → (u64Byte (UInt64.ofNat v.toNat) k).toNat = (v.toNat >>> (8 * k)) % 256 := fun k hk => by
    unfold u64Byte
    rw [UInt64.toNat_toUInt8, UInt64.toNat_shiftRight, hv, h64n (8 * k) (by omega)]
  have hz : ∀ k, 4 ≤ k → k < 8 → u64Byte (UInt64.ofNat v.toNat) k = 0 := fun k hk1 hk2 => by
    apply UInt8.eq_of_toBitVec_eq; apply BitVec.eq_of_toNat_eq
    change (u64Byte (UInt64.ofNat v.toNat) k).toNat = 0
    rw [hkb k hk2, Nat.shiftRight_eq_div_pow]
    have hdiv : v.toNat / 2 ^ (8 * k) = 0 := Nat.div_eq_of_lt (by
      have : 2 ^ 32 ≤ 2 ^ (8 * k) := Nat.pow_le_pow_right (by decide) (by omega); omega)
    simp [hdiv]
  rw [hz 4 (by omega) (by omega), hz 5 (by omega) (by omega), hz 6 (by omega) (by omega),
    hz 7 (by omega) (by omega), hv, u64FromBytes_4_toNat] at hu
  have hkm : ∀ k, k < 4 → (u64Byte (UInt64.ofNat v.toNat) k).toNat = (UInt8.ofNat (v.toNat >>> (8 * k) &&& 255)).toNat := fun k hk => by
    rw [hkb k (by omega)]
    change _ = ((v.toNat >>> (8 * k) &&& 255) % 256)
    rw [nat_and_255, Nat.mod_mod_of_dvd _ (dvd_refl 256)]
  have hk0 : (UInt8.ofNat (v.toNat &&& 255)).toNat = (u64Byte (UInt64.ofNat v.toNat) 0).toNat := by
    simpa using (hkm 0 (by omega)).symm
  rw [hk0, ← hkm 1 (by omega), ← hkm 2 (by omega), ← hkm 3 (by omega)]
  exact hu

private theorem u32_bytes_recombine (b0 b1 b2 b3 : UInt8) :
    let n := b0.toNat ||| b1.toNat <<< 8 ||| b2.toNat <<< 16 ||| b3.toNat <<< 24
    n < 2 ^ 32 ∧
    UInt8.ofNat (n &&& 255) = b0 ∧ UInt8.ofNat (n >>> 8 &&& 255) = b1 ∧
    UInt8.ofNat (n >>> 16 &&& 255) = b2 ∧ UInt8.ofNat (n >>> 24 &&& 255) = b3 := by
  have hb0 : b0.toNat < 256 := b0.toBitVec.isLt
  have hb1 : b1.toNat < 256 := b1.toBitVec.isLt
  have hb2 : b2.toNat < 256 := b2.toBitVec.isLt
  have hb3 : b3.toNat < 256 := b3.toBitVec.isLt
  have hlt : (b0.toNat ||| b1.toNat <<< 8 ||| b2.toNat <<< 16 ||| b3.toNat <<< 24) < 2 ^ 32 := by
    simp only [Nat.shiftLeft_eq]
    exact Nat.or_lt_two_pow (Nat.or_lt_two_pow (Nat.or_lt_two_pow
      (by omega) (by omega)) (by omega)) (by omega)
  have h64 : (u64FromBytes b0 b1 b2 b3 0 0 0 0).toNat =
      b0.toNat ||| b1.toNat <<< 8 ||| b2.toNat <<< 16 ||| b3.toNat <<< 24 :=
    u64FromBytes_4_toNat b0 b1 b2 b3
  have h64n : ∀ n, n < 64 → (UInt64.ofNat n).toNat % 64 = n := fun n hn => by
    change (n % 2 ^ 64) % 64 = n; rw [Nat.mod_eq_of_lt (by omega : n < 2 ^ 64), Nat.mod_eq_of_lt hn]
  have hb : ∀ k, k < 4 → u64Byte (u64FromBytes b0 b1 b2 b3 0 0 0 0) k =
      UInt8.ofNat ((b0.toNat ||| b1.toNat <<< 8 ||| b2.toNat <<< 16 ||| b3.toNat <<< 24) >>> (8 * k) &&& 255) := fun k hk => by
    apply UInt8.eq_of_toBitVec_eq; apply BitVec.eq_of_toNat_eq
    unfold u64Byte
    change (UInt64.toUInt8 (u64FromBytes b0 b1 b2 b3 0 0 0 0 >>> UInt64.ofNat (8 * k))).toNat =
      (((b0.toNat ||| b1.toNat <<< 8 ||| b2.toNat <<< 16 ||| b3.toNat <<< 24) >>> (8 * k) &&& 255) % 256)
    rw [UInt64.toNat_toUInt8, UInt64.toNat_shiftRight, h64, h64n (8 * k) (by omega),
      nat_and_255, Nat.mod_mod_of_dvd _ (dvd_refl 256)]
  have h0 := (hb 0 (by omega)).symm.trans (u64Byte_u64FromBytes_mod b0 b1 b2 b3 0 0 0 0 0 (by omega))
  have h1 := (hb 1 (by omega)).symm.trans (u64Byte_u64FromBytes_mod b0 b1 b2 b3 0 0 0 0 1 (by omega))
  have h2 := (hb 2 (by omega)).symm.trans (u64Byte_u64FromBytes_mod b0 b1 b2 b3 0 0 0 0 2 (by omega))
  have h3 := (hb 3 (by omega)).symm.trans (u64Byte_u64FromBytes_mod b0 b1 b2 b3 0 0 0 0 3 (by omega))
  exact ⟨hlt, by simpa using h0, by simpa using h1, by simpa using h2, by simpa using h3⟩

private theorem pushUInt32LE_eq_append (ba : ByteArray) (v : UInt32) :
    CompressedCodec.pushUInt32LE ba v = ba ++ CompressedCodec.pushUInt32LE ByteArray.empty v := by
  unfold CompressedCodec.pushUInt32LE
  rw [byteArray_push_eq_append, byteArray_push_eq_append, byteArray_push_eq_append, byteArray_push_eq_append]
  conv_rhs =>
    rw [byteArray_push_eq_append, byteArray_push_eq_append, byteArray_push_eq_append, byteArray_push_eq_append]
  simp only [byteArray_append_assoc, byteArray_empty_append]

private theorem readUInt32LEAt_roundTrip (pref suff : ByteArray) (v : UInt32) :
    CompressedCodec.readUInt32LEAt (pref ++ CompressedCodec.pushUInt32LE ByteArray.empty v ++ suff) pref.size =
      Except.ok (v.toNat, pref.size + 4) := by
  have hsz : (CompressedCodec.pushUInt32LE ByteArray.empty v).size = 4 := by
    rw [pushUInt32LE_size]; rfl
  unfold CompressedCodec.readUInt32LEAt
  dsimp only
  have hlen : ¬ (pref.size + 4 > (pref ++ CompressedCodec.pushUInt32LE ByteArray.empty v ++ suff).size) := by
    rw [ByteArray.size_append, ByteArray.size_append, hsz]; omega
  rw [ite_eq_right hlen]
  dsimp only [bind, Except.bind, pure, Except.pure]
  have h0 := byte_get_append_mid pref (CompressedCodec.pushUInt32LE ByteArray.empty v) suff (i := 0) (by omega)
  have h1 := byte_get_append_mid pref (CompressedCodec.pushUInt32LE ByteArray.empty v) suff (i := 1) (by omega)
  have h2 := byte_get_append_mid pref (CompressedCodec.pushUInt32LE ByteArray.empty v) suff (i := 2) (by omega)
  have h3 := byte_get_append_mid pref (CompressedCodec.pushUInt32LE ByteArray.empty v) suff (i := 3) (by omega)
  simp only [Nat.add_zero] at h0
  rw [h0, h1, h2, h3]
  have hpu : ∀ i (hi : i < 4), (CompressedCodec.pushUInt32LE ByteArray.empty v).get! i =
      match i with
      | 0 => UInt8.ofNat (v.toNat &&& 255)
      | 1 => UInt8.ofNat (v.toNat >>> 8 &&& 255)
      | 2 => UInt8.ofNat (v.toNat >>> 16 &&& 255)
      | _ => UInt8.ofNat (v.toNat >>> 24 &&& 255) := fun i hi => by
    unfold CompressedCodec.pushUInt32LE ByteArray.get!
    simp only [ByteArray.push, ByteArray.empty]
    interval_cases i <;> rfl
  rw [hpu 0 (by omega), hpu 1 (by omega), hpu 2 (by omega), hpu 3 (by omega)]
  simp only [u32_toNat_recombine]

private theorem readUInt32LEAt_canon (bytes : ByteArray) (pos v nextPos : Nat)
    (hOk : CompressedCodec.readUInt32LEAt bytes pos = Except.ok (v, nextPos)) :
    nextPos = pos + 4 ∧ pos + 4 ≤ bytes.size ∧ v < 2 ^ 32 ∧
      CompressedCodec.pushUInt32LE (bytes.extract 0 pos) v.toUInt32 = bytes.extract 0 (pos + 4) := by
  unfold CompressedCodec.readUInt32LEAt at hOk
  dsimp only at hOk
  by_cases hgt : pos + 4 > bytes.size
  · rw [ite_eq_left hgt] at hOk; cases hOk
  · rw [ite_eq_right hgt] at hOk
    dsimp only [bind, Except.bind, pure, Except.pure] at hOk
    cases hOk
    have hrec := u32_bytes_recombine (bytes.get! pos) (bytes.get! (pos + 1)) (bytes.get! (pos + 2)) (bytes.get! (pos + 3))
    have hto : ((bytes.get! pos).toNat ||| (bytes.get! (pos + 1)).toNat <<< 8 |||
        (bytes.get! (pos + 2)).toNat <<< 16 ||| (bytes.get! (pos + 3)).toNat <<< 24).toUInt32.toNat =
        ((bytes.get! pos).toNat ||| (bytes.get! (pos + 1)).toNat <<< 8 |||
        (bytes.get! (pos + 2)).toNat <<< 16 ||| (bytes.get! (pos + 3)).toNat <<< 24) := by
      change _ % 2 ^ 32 = _; exact Nat.mod_eq_of_lt hrec.1
    refine ⟨rfl, by omega, hrec.1, ?_⟩
    unfold CompressedCodec.pushUInt32LE
    rw [hto, hrec.2.1, hrec.2.2.1, hrec.2.2.2.1, hrec.2.2.2.2]
    dsimp only
    rw [← byte_extract_push bytes pos (by omega), ← byte_extract_push bytes (pos + 1) (by omega),
      ← byte_extract_push bytes (pos + 2) (by omega), ← byte_extract_push bytes (pos + 3) (by omega)]

private theorem loadUInt64LE_eq_u64FromBytes (b : ByteArray) (off : Nat) :
    loadUInt64LE b off = u64FromBytes (b.get! off) (b.get! (off + 1)) (b.get! (off + 2))
      (b.get! (off + 3)) (b.get! (off + 4)) (b.get! (off + 5)) (b.get! (off + 6)) (b.get! (off + 7)) := by
  unfold loadUInt64LE u64FromBytes; simp [ByteArray.get!]

private theorem pushU64LE_eq_u64Bytes (ba : ByteArray) (v : UInt64) :
    MSM.pushU64LE ba v =
      ((((((((ba.push (u64Byte v 0)).push (u64Byte v 1)).push (u64Byte v 2)).push
        (u64Byte v 3)).push (u64Byte v 4)).push (u64Byte v 5)).push (u64Byte v 6)).push (u64Byte v 7)) := by
  unfold MSM.pushU64LE u64Byte
  have h0 : v.toUInt8 = (v >>> UInt64.ofNat (8 * 0)).toUInt8 := by
    apply UInt8.eq_of_toBitVec_eq; apply BitVec.eq_of_toNat_eq
    change (UInt64.toUInt8 v).toNat = (UInt64.toUInt8 (v >>> 0)).toNat
    rw [UInt64.toNat_toUInt8, UInt64.toNat_toUInt8, UInt64.toNat_shiftRight]; simp
  rw [h0]; rfl

private theorem pushU64LE_canon (bytes : ByteArray) (pos : Nat) (hp : pos + 8 ≤ bytes.size) :
    MSM.pushU64LE (bytes.extract 0 pos) (loadUInt64LE bytes pos) = bytes.extract 0 (pos + 8) := by
  rw [pushU64LE_eq_u64Bytes, loadUInt64LE_eq_u64FromBytes]
  have hm : ∀ k (hk : k < 8),
      u64Byte (u64FromBytes (bytes.get! pos) (bytes.get! (pos + 1)) (bytes.get! (pos + 2))
        (bytes.get! (pos + 3)) (bytes.get! (pos + 4)) (bytes.get! (pos + 5))
        (bytes.get! (pos + 6)) (bytes.get! (pos + 7))) k = bytes.get! (pos + k) := fun k hk => by
    rw [u64Byte_u64FromBytes_mod _ _ _ _ _ _ _ _ k hk]
    interval_cases k <;> rfl
  rw [hm 0 (by omega), hm 1 (by omega), hm 2 (by omega), hm 3 (by omega),
    hm 4 (by omega), hm 5 (by omega), hm 6 (by omega), hm 7 (by omega), Nat.add_zero]
  rw [← byte_extract_push bytes pos (by omega), ← byte_extract_push bytes (pos + 1) (by omega),
    ← byte_extract_push bytes (pos + 2) (by omega), ← byte_extract_push bytes (pos + 3) (by omega),
    ← byte_extract_push bytes (pos + 4) (by omega), ← byte_extract_push bytes (pos + 5) (by omega),
    ← byte_extract_push bytes (pos + 6) (by omega), ← byte_extract_push bytes (pos + 7) (by omega)]

private theorem readLimbs4LEAt_roundTrip (pref suff : ByteArray) (l : Limbs4) :
    CompressedCodec.readLimbs4LEAt (pref ++ MSM.pushLimbs4LE ByteArray.empty l ++ suff) pref.size =
      Except.ok (l, pref.size + 32) := by
  have hsz : (MSM.pushLimbs4LE ByteArray.empty l).size = 32 := by rw [pushLimbs4LE_size]; rfl
  unfold CompressedCodec.readLimbs4LEAt
  dsimp only
  have hlen : ¬ (pref.size + 32 > (pref ++ MSM.pushLimbs4LE ByteArray.empty l ++ suff).size) := by
    rw [ByteArray.size_append, ByteArray.size_append, hsz]; omega
  rw [ite_eq_right hlen]
  dsimp only [bind, Except.bind, pure, Except.pure]
  have hget : ∀ k, k < 32 →
      (pref ++ MSM.pushLimbs4LE ByteArray.empty l ++ suff).get! (pref.size + k) =
        (MSM.pushLimbs4LE ByteArray.empty l).get! k := fun k hk =>
    byte_get_append_mid pref (MSM.pushLimbs4LE ByteArray.empty l) suff (hi := by rw [hsz]; exact hk)
  have hpushLimbs : ∀ k, k < 8 →
      (MSM.pushLimbs4LE ByteArray.empty l).get! k = u64Byte l.l0 k ∧
      (MSM.pushLimbs4LE ByteArray.empty l).get! (8 + k) = u64Byte l.l1 k ∧
      (MSM.pushLimbs4LE ByteArray.empty l).get! (16 + k) = u64Byte l.l2 k ∧
      (MSM.pushLimbs4LE ByteArray.empty l).get! (24 + k) = u64Byte l.l3 k := by
    intro k hk
    unfold MSM.pushLimbs4LE
    rw [pushU64LE_eq_u64Bytes, pushU64LE_eq_u64Bytes, pushU64LE_eq_u64Bytes, pushU64LE_eq_u64Bytes]
    unfold ByteArray.get!
    simp only [ByteArray.push, Array.push, ByteArray.empty]
    interval_cases k <;> simp_all
  have hload0 : loadUInt64LE (pref ++ MSM.pushLimbs4LE ByteArray.empty l ++ suff) pref.size = l.l0 := by
    rw [loadUInt64LE_eq_u64FromBytes]
    rw [show pref.size = pref.size + 0 from rfl,
      hget 0 (by omega), hget 1 (by omega), hget 2 (by omega), hget 3 (by omega),
      hget 4 (by omega), hget 5 (by omega), hget 6 (by omega), hget 7 (by omega),
      (hpushLimbs 0 (by omega)).1, (hpushLimbs 1 (by omega)).1, (hpushLimbs 2 (by omega)).1,
      (hpushLimbs 3 (by omega)).1, (hpushLimbs 4 (by omega)).1, (hpushLimbs 5 (by omega)).1,
      (hpushLimbs 6 (by omega)).1, (hpushLimbs 7 (by omega)).1]
    exact u64FromBytes_u64Byte l.l0
  have hload1 : loadUInt64LE (pref ++ MSM.pushLimbs4LE ByteArray.empty l ++ suff) (pref.size + 8) = l.l1 := by
    rw [loadUInt64LE_eq_u64FromBytes]
    simp only [Nat.add_assoc]
    rw [hget 8 (by omega), hget 9 (by omega), hget 10 (by omega), hget 11 (by omega),
      hget 12 (by omega), hget 13 (by omega), hget 14 (by omega), hget 15 (by omega),
      (hpushLimbs 0 (by omega)).2.1, (hpushLimbs 1 (by omega)).2.1, (hpushLimbs 2 (by omega)).2.1,
      (hpushLimbs 3 (by omega)).2.1, (hpushLimbs 4 (by omega)).2.1, (hpushLimbs 5 (by omega)).2.1,
      (hpushLimbs 6 (by omega)).2.1, (hpushLimbs 7 (by omega)).2.1]
    exact u64FromBytes_u64Byte l.l1
  have hload2 : loadUInt64LE (pref ++ MSM.pushLimbs4LE ByteArray.empty l ++ suff) (pref.size + 16) = l.l2 := by
    rw [loadUInt64LE_eq_u64FromBytes]
    simp only [Nat.add_assoc]
    rw [hget 16 (by omega), hget 17 (by omega), hget 18 (by omega), hget 19 (by omega),
      hget 20 (by omega), hget 21 (by omega), hget 22 (by omega), hget 23 (by omega),
      (hpushLimbs 0 (by omega)).2.2.1, (hpushLimbs 1 (by omega)).2.2.1, (hpushLimbs 2 (by omega)).2.2.1,
      (hpushLimbs 3 (by omega)).2.2.1, (hpushLimbs 4 (by omega)).2.2.1, (hpushLimbs 5 (by omega)).2.2.1,
      (hpushLimbs 6 (by omega)).2.2.1, (hpushLimbs 7 (by omega)).2.2.1]
    exact u64FromBytes_u64Byte l.l2
  have hload3 : loadUInt64LE (pref ++ MSM.pushLimbs4LE ByteArray.empty l ++ suff) (pref.size + 24) = l.l3 := by
    rw [loadUInt64LE_eq_u64FromBytes]
    simp only [Nat.add_assoc]
    rw [hget 24 (by omega), hget 25 (by omega), hget 26 (by omega), hget 27 (by omega),
      hget 28 (by omega), hget 29 (by omega), hget 30 (by omega), hget 31 (by omega),
      (hpushLimbs 0 (by omega)).2.2.2, (hpushLimbs 1 (by omega)).2.2.2, (hpushLimbs 2 (by omega)).2.2.2,
      (hpushLimbs 3 (by omega)).2.2.2, (hpushLimbs 4 (by omega)).2.2.2, (hpushLimbs 5 (by omega)).2.2.2,
      (hpushLimbs 6 (by omega)).2.2.2, (hpushLimbs 7 (by omega)).2.2.2]
    exact u64FromBytes_u64Byte l.l3
  rw [hload0, hload1, hload2, hload3]

private theorem readLimbs4LEAt_canon (bytes : ByteArray) (pos nextPos : Nat) (l : Limbs4)
    (hOk : CompressedCodec.readLimbs4LEAt bytes pos = Except.ok (l, nextPos)) :
    nextPos = pos + 32 ∧ pos + 32 ≤ bytes.size ∧
      MSM.pushLimbs4LE (bytes.extract 0 pos) l = bytes.extract 0 (pos + 32) := by
  unfold CompressedCodec.readLimbs4LEAt at hOk
  dsimp only at hOk
  by_cases hgt : pos + 32 > bytes.size
  · rw [ite_eq_left hgt] at hOk; cases hOk
  · rw [ite_eq_right hgt] at hOk
    dsimp only [bind, Except.bind, pure, Except.pure] at hOk
    cases hOk
    refine ⟨rfl, by omega, ?_⟩
    unfold MSM.pushLimbs4LE
    dsimp only
    rw [pushU64LE_canon bytes pos (by omega),
      pushU64LE_canon bytes (pos + 8) (by omega),
      pushU64LE_canon bytes (pos + 16) (by omega),
      pushU64LE_canon bytes (pos + 24) (by omega)]

private theorem vesta_toLimbs4_lt (x : VestaFp) : Limbs4.lt x.toLimbs4 Pasta.qLimbs = true :=
  (Limbs4.lt_iff _ _).mpr (Pasta.qLimbs_toNat.symm ▸ x.toNat_lt)

private theorem vesta_ofCanonical_toLimbs4 (x : VestaFp) :
    vestaOfCanonicalLimbs4 x.toLimbs4 = x := by
  rw [@vestaOfCanonicalLimbs4_eq x.toLimbs4 x.toNat_lt]
  exact VestaFp.cast_toNat x

private theorem vesta_toLimbs4_ofCanonical {l : Limbs4} (hl : Limbs4.lt l Pasta.qLimbs = true) :
    (vestaOfCanonicalLimbs4 l).toLimbs4 = l := by
  have hlt : l.toNat < Pasta.q := Pasta.qLimbs_toNat ▸ (Limbs4.lt_iff l Pasta.qLimbs).mp hl
  rw [vestaOfCanonicalLimbs4_eq hlt]
  apply Limbs4.toNat_injective
  change (VestaFp.ofNat l.toNat).toNat = l.toNat
  rw [VestaFp.toNat_natCast, Nat.mod_eq_of_lt hlt]

private theorem pallas_toLimbs4_lt (x : PallasFp) : Limbs4.lt x.toLimbs4 Pasta.pLimbs = true :=
  (Limbs4.lt_iff _ _).mpr (Pasta.pLimbs_toNat.symm ▸ x.toNat_lt)

private theorem pallas_ofCanonical_toLimbs4 (x : PallasFp) :
    pallasOfCanonicalLimbs4 x.toLimbs4 = x := by
  rw [@pallasOfCanonicalLimbs4_eq x.toLimbs4 x.toNat_lt]
  exact PallasFp.cast_toNat x

private theorem pallas_toLimbs4_ofCanonical {l : Limbs4} (hl : Limbs4.lt l Pasta.pLimbs = true) :
    (pallasOfCanonicalLimbs4 l).toLimbs4 = l := by
  have hlt : l.toNat < Pasta.p := Pasta.pLimbs_toNat ▸ (Limbs4.lt_iff l Pasta.pLimbs).mp hl
  rw [pallasOfCanonicalLimbs4_eq hlt]
  apply Limbs4.toNat_injective
  change (PallasFp.ofNat l.toNat).toNat = l.toNat
  rw [PallasFp.toNat_natCast, Nat.mod_eq_of_lt hlt]

private theorem decodeFp32With_roundTrip {F : Type}
    (modLimbs : Limbs4) (ofCanonical : Limbs4 → F) (toLimbs : F → Limbs4)
    (hlt : ∀ x : F, Limbs4.lt (toLimbs x) modLimbs = true)
    (hof : ∀ x : F, ofCanonical (toLimbs x) = x)
    (label : String) (pref suff : ByteArray) (x : F) :
    CompressedCodec.decodeFp32With modLimbs ofCanonical label
        (pref ++ MSM.pushLimbs4LE ByteArray.empty (toLimbs x) ++ suff) pref.size =
      Except.ok (x, pref.size + 32) := by
  unfold CompressedCodec.decodeFp32With
  dsimp only [bind, Except.bind]
  rw [readLimbs4LEAt_roundTrip]
  dsimp only [pure, Except.pure]
  rw [ite_eq_right (by simp [hlt x]), hof x]

private theorem decodeFp32With_canon {F : Type}
    (modLimbs : Limbs4) (ofCanonical : Limbs4 → F) (toLimbs : F → Limbs4)
    (hcan : ∀ l : Limbs4, Limbs4.lt l modLimbs = true → toLimbs (ofCanonical l) = l)
    (label : String) (bytes : ByteArray) (pos nextPos : Nat) (x : F)
    (hOk : CompressedCodec.decodeFp32With modLimbs ofCanonical label bytes pos = Except.ok (x, nextPos)) :
    nextPos = pos + 32 ∧ pos + 32 ≤ bytes.size ∧
      MSM.pushLimbs4LE (bytes.extract 0 pos) (toLimbs x) = bytes.extract 0 (pos + 32) := by
  unfold CompressedCodec.decodeFp32With at hOk
  dsimp only [bind, Except.bind] at hOk
  cases hr : CompressedCodec.readLimbs4LEAt bytes pos with
  | error _ => rw [hr] at hOk; cases hOk
  | ok p =>
      rcases p with ⟨l, np⟩
      rw [hr] at hOk
      dsimp only at hOk
      by_cases hbad : (!Limbs4.lt l modLimbs) = true
      · rw [ite_eq_left hbad] at hOk; cases hOk
      · rw [ite_eq_right hbad] at hOk
        dsimp only [pure, Except.pure] at hOk
        cases hOk
        simp only [Bool.not_eq_true, Bool.not_eq_false'] at hbad
        have hc := readLimbs4LEAt_canon bytes pos nextPos l hr
        rw [hcan l hbad]
        exact hc

private theorem decodeVestaFp32At_roundTrip (pref suff : ByteArray) (x : VestaFp) :
    decodeVestaFp32At (pref ++ CompressedCodec.pushVestaFp32 ByteArray.empty x ++ suff) pref.size =
      Except.ok (x, pref.size + 32) :=
  decodeFp32With_roundTrip Pasta.qLimbs vestaOfCanonicalLimbs4 VestaFp.toLimbs4
    vesta_toLimbs4_lt vesta_ofCanonical_toLimbs4 "VestaFp" pref suff x

private theorem decodeVestaFp32At_canon (bytes : ByteArray) (pos nextPos : Nat) (x : VestaFp)
    (hOk : decodeVestaFp32At bytes pos = Except.ok (x, nextPos)) :
    nextPos = pos + 32 ∧ pos + 32 ≤ bytes.size ∧
      CompressedCodec.pushVestaFp32 (bytes.extract 0 pos) x = bytes.extract 0 (pos + 32) :=
  decodeFp32With_canon Pasta.qLimbs vestaOfCanonicalLimbs4 VestaFp.toLimbs4
    (fun _ => vesta_toLimbs4_ofCanonical) "VestaFp" bytes pos nextPos x hOk

private theorem decodePallasFp32At_roundTrip (pref suff : ByteArray) (x : PallasFp) :
    decodePallasFp32At (pref ++ CompressedCodec.pushPallasFp32 ByteArray.empty x ++ suff) pref.size =
      Except.ok (x, pref.size + 32) :=
  decodeFp32With_roundTrip Pasta.pLimbs pallasOfCanonicalLimbs4 PallasFp.toLimbs4
    pallas_toLimbs4_lt pallas_ofCanonical_toLimbs4 "PallasFp" pref suff x

private theorem decodePallasFp32At_canon (bytes : ByteArray) (pos nextPos : Nat) (x : PallasFp)
    (hOk : decodePallasFp32At bytes pos = Except.ok (x, nextPos)) :
    nextPos = pos + 32 ∧ pos + 32 ≤ bytes.size ∧
      CompressedCodec.pushPallasFp32 (bytes.extract 0 pos) x = bytes.extract 0 (pos + 32) :=
  decodeFp32With_canon Pasta.pLimbs pallasOfCanonicalLimbs4 PallasFp.toLimbs4
    (fun _ => pallas_toLimbs4_ofCanonical) "PallasFp" bytes pos nextPos x hOk

private theorem pallas_isEven_neg_false {x : PallasFp} (hx : x.isEven = true) (hne : x ≠ 0) :
    (-x).isEven = false := by
  by_contra hnt
  simp only [Bool.not_eq_false] at hnt
  rw [PallasFp.isEven_iff] at hx hnt
  have hpos : 0 < x.toNat := Nat.pos_of_ne_zero (fun h0 => hne (by rw [← PallasFp.cast_toNat x, h0]; rfl))
  have hxlt : x.toNat < Pasta.p := x.toNat_lt
  have hnxlt : (-x).toNat < Pasta.p := (-x).toNat_lt
  have hsum : (x.toNat + (-x).toNat) % Pasta.p = 0 := by
    have ha := FieldModel.toNat_add x (-x)
    rw [add_neg_cancel, FieldModel.toNat_zero] at ha
    exact ha.symm
  have hn0 : (-x).toNat ≠ 0 := fun h0 => by
    have : (-x) = 0 := by rw [← PallasFp.cast_toNat (-x), h0]; rfl
    exact hne (by simpa using congrArg Neg.neg this)
  have heq : x.toNat + (-x).toNat = Pasta.p := by
    rcases Nat.lt_trichotomy (x.toNat + (-x).toNat) Pasta.p with hlt | he | hgt
    · rw [Nat.mod_eq_of_lt hlt] at hsum; omega
    · exact he
    · have h2 : x.toNat + (-x).toNat - Pasta.p < Pasta.p := by omega
      have hmod : (x.toNat + (-x).toNat) % Pasta.p = x.toNat + (-x).toNat - Pasta.p := by
        rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt h2]
      rw [hmod] at hsum; omega
  have hodd : Pasta.p % 2 = 1 := by decide
  omega

private theorem vesta_isEven_neg_false {x : VestaFp} (hx : x.isEven = true) (hne : x ≠ 0) :
    (-x).isEven = false := by
  by_contra hnt
  simp only [Bool.not_eq_false] at hnt
  rw [VestaFp.isEven_iff] at hx hnt
  have hpos : 0 < x.toNat := Nat.pos_of_ne_zero (fun h0 => hne (by rw [← VestaFp.cast_toNat x, h0]; rfl))
  have hxlt : x.toNat < Pasta.q := x.toNat_lt
  have hnxlt : (-x).toNat < Pasta.q := (-x).toNat_lt
  have hsum : (x.toNat + (-x).toNat) % Pasta.q = 0 := by
    have ha := FieldModel.toNat_add x (-x)
    rw [add_neg_cancel, FieldModel.toNat_zero] at ha
    exact ha.symm
  have hn0 : (-x).toNat ≠ 0 := fun h0 => by
    have : (-x) = 0 := by rw [← VestaFp.cast_toNat (-x), h0]; rfl
    exact hne (by simpa using congrArg Neg.neg this)
  have heq : x.toNat + (-x).toNat = Pasta.q := by
    rcases Nat.lt_trichotomy (x.toNat + (-x).toNat) Pasta.q with hlt | he | hgt
    · rw [Nat.mod_eq_of_lt hlt] at hsum; omega
    · exact he
    · have h2 : x.toNat + (-x).toNat - Pasta.q < Pasta.q := by omega
      have hmod : (x.toNat + (-x).toNat) % Pasta.q = x.toNat + (-x).toNat - Pasta.q := by
        rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt h2]
      rw [hmod] at hsum; omega
  have hodd : Pasta.q % 2 = 1 := by decide
  omega

private theorem pushAffine33With_eq_append {F : Type} (toLimbs : F → Limbs4) (isEven : F → Bool)
    (ba : ByteArray) (isInf : Bool) (x y : F) :
    CompressedCodec.pushAffine33With toLimbs isEven ba isInf x y =
      ba ++ CompressedCodec.pushAffine33With toLimbs isEven ByteArray.empty isInf x y := by
  unfold CompressedCodec.pushAffine33With
  cases isInf <;> simp only [Bool.false_eq_true, ite_false, ite_true] <;>
  · rw [pushLimbs4LE_eq_append]
    conv_rhs => rw [pushLimbs4LE_eq_append]
    rw [byteArray_push_eq_append]
    conv_rhs => rw [byteArray_push_eq_append, byteArray_empty_append]
    rw [byteArray_append_assoc]

private theorem decodeAffine33With_roundTrip {F Pt : Type} [BEq F] [Zero F] [Neg F] [LawfulBEq F]
    (toLimbs : F → Limbs4) (isEven : F → Bool) (isInf : Pt → Bool) (ptX ptY : Pt → F)
    (modLimbs : Limbs4) (ofCanonical : Limbs4 → F) (curveRhs : F → F) (sqrtCan : F → Option F)
    (infPt : Pt) (mkPt : F → F → Pt) (isOnCurve : Pt → Bool) (label : String)
    (hZeroLt : Limbs4.lt Limbs4.zero modLimbs = true)
    (hFpLt : ∀ x : F, Limbs4.lt (toLimbs x) modLimbs = true)
    (hFpOf : ∀ x : F, ofCanonical (toLimbs x) = x)
    (hInfEq : ∀ p : Pt, isOnCurve p = true → isInf p = true → p = infPt)
    (hMkEq : ∀ p : Pt, isInf p = false → mkPt (ptX p) (ptY p) = p)
    (hSqrtEven : ∀ p : Pt, isOnCurve p = true → isInf p = false → isEven (ptY p) = true →
      sqrtCan (curveRhs (ptX p)) = some (ptY p))
    (hSqrtOdd : ∀ p : Pt, isOnCurve p = true → isInf p = false → isEven (ptY p) = false →
      sqrtCan (curveRhs (ptX p)) = some (-ptY p) ∧ (-ptY p ≠ 0))
    (hNegNeg : ∀ y : F, -(-y) = y)
    (pref suff : ByteArray) (p : Pt) (hon : isOnCurve p = true) :
    CompressedCodec.decodeAffine33With modLimbs ofCanonical curveRhs sqrtCan infPt mkPt isOnCurve label
        (pref ++ CompressedCodec.pushAffine33With toLimbs isEven ByteArray.empty (isInf p) (ptX p) (ptY p) ++ suff)
        pref.size =
      Except.ok (p, pref.size + 33) := by
  have h33 : (CompressedCodec.pushAffine33With toLimbs isEven ByteArray.empty (isInf p) (ptX p) (ptY p)).size = 33 := by
    unfold CompressedCodec.pushAffine33With
    split_ifs <;> simp [pushLimbs4LE_size, ByteArray.size_push]
  have hlt : ¬ (pref.size + 33 >
      (pref ++ CompressedCodec.pushAffine33With toLimbs isEven ByteArray.empty (isInf p) (ptX p) (ptY p) ++ suff).size) := by
    rw [ByteArray.size_append, ByteArray.size_append, h33]; omega
  unfold CompressedCodec.decodeAffine33With
  rw [ite_eq_right hlt]
  dsimp only [bind, Except.bind]
  have hflag : (pref ++ CompressedCodec.pushAffine33With toLimbs isEven ByteArray.empty (isInf p) (ptX p) (ptY p) ++ suff).get!
      pref.size = (CompressedCodec.pushAffine33With toLimbs isEven ByteArray.empty (isInf p) (ptX p) (ptY p)).get! 0 := by
    simpa [Nat.add_zero] using byte_get_append_mid pref
      (CompressedCodec.pushAffine33With toLimbs isEven ByteArray.empty (isInf p) (ptX p) (ptY p)) suff (i := 0) (by omega)
  cases hinf : isInf p with
  | true =>
      have hp : p = infPt := hInfEq p hon hinf
      rw [hinf] at hflag
      have hbody : CompressedCodec.pushAffine33With toLimbs isEven ByteArray.empty true (ptX p) (ptY p) =
          (ByteArray.empty.push 0x80) ++ MSM.pushLimbs4LE ByteArray.empty Limbs4.zero := by
        unfold CompressedCodec.pushAffine33With
        rw [ite_eq_left rfl, pushLimbs4LE_eq_append]
      rw [hbody]
      have hfl0 : (pref ++ ((ByteArray.empty.push 0x80) ++ MSM.pushLimbs4LE ByteArray.empty Limbs4.zero) ++ suff).get!
          pref.size = 0x80 := by
        rw [hbody] at hflag; rw [hflag, byte_get_append_left _ _ (by decide)]
        rfl
      have hread : CompressedCodec.readLimbs4LEAt
          (pref ++ ((ByteArray.empty.push 0x80) ++ MSM.pushLimbs4LE ByteArray.empty Limbs4.zero) ++ suff)
          (pref.size + 1) = Except.ok (Limbs4.zero, pref.size + 33) := by
        have hpa : (pref ++ ByteArray.empty.push 0x80).size = pref.size + 1 := by
          rw [ByteArray.size_append]; rfl
        have hass : pref ++ ((ByteArray.empty.push 0x80) ++ MSM.pushLimbs4LE ByteArray.empty Limbs4.zero) ++ suff =
            (pref ++ ByteArray.empty.push 0x80) ++ MSM.pushLimbs4LE ByteArray.empty Limbs4.zero ++ suff := by
          simp only [byte_append_assoc]
        rw [hass, ← hpa, readLimbs4LEAt_roundTrip, hpa]
      rw [hfl0]
      have hbad : (0x80 != (0 : UInt8) && 0x80 != 1 && 0x80 != 0x80) = false := by decide
      rw [ite_eq_right (by simp)]
      rw [hread]
      dsimp only [bind, Except.bind]
      rw [ite_eq_right (by simp [hZeroLt])]
      rw [ite_eq_left (by decide : (0x80 == (0x80 : UInt8)) = true)]
      have hz : (Limbs4.zero.l0 != 0 || Limbs4.zero.l1 != 0 || Limbs4.zero.l2 != 0 || Limbs4.zero.l3 != 0) = false := by decide
      rw [ite_eq_right (by simp [hz]), hp]
      rfl
  | false =>
      rw [hinf] at hflag
      have hbody : CompressedCodec.pushAffine33With toLimbs isEven ByteArray.empty false (ptX p) (ptY p) =
          (ByteArray.empty.push (if isEven (ptY p) = true then 0 else 1)) ++
            MSM.pushLimbs4LE ByteArray.empty (toLimbs (ptX p)) := by
        unfold CompressedCodec.pushAffine33With
        rw [ite_eq_right (by decide), pushLimbs4LE_eq_append]
      rw [hbody]
      have hfl0 : (pref ++ ((ByteArray.empty.push (if isEven (ptY p) = true then 0 else 1)) ++
            MSM.pushLimbs4LE ByteArray.empty (toLimbs (ptX p))) ++ suff).get! pref.size =
          (if isEven (ptY p) = true then 0 else 1) := by
        rw [hbody] at hflag
        rw [hflag, byte_get_append_left _ _ (by rw [ByteArray.size_push]; omega)]
        rfl
      have hread : CompressedCodec.readLimbs4LEAt
          (pref ++ ((ByteArray.empty.push (if isEven (ptY p) = true then 0 else 1)) ++
            MSM.pushLimbs4LE ByteArray.empty (toLimbs (ptX p))) ++ suff)
          (pref.size + 1) = Except.ok (toLimbs (ptX p), pref.size + 33) := by
        have hpa : (pref ++ ByteArray.empty.push (if isEven (ptY p) = true then 0 else 1)).size = pref.size + 1 := by
          rw [ByteArray.size_append]; rfl
        have hass : pref ++ ((ByteArray.empty.push (if isEven (ptY p) = true then 0 else 1)) ++
              MSM.pushLimbs4LE ByteArray.empty (toLimbs (ptX p))) ++ suff =
            (pref ++ ByteArray.empty.push (if isEven (ptY p) = true then 0 else 1)) ++
              MSM.pushLimbs4LE ByteArray.empty (toLimbs (ptX p)) ++ suff := by
          simp only [byte_append_assoc]
        rw [hass, ← hpa, readLimbs4LEAt_roundTrip, hpa]
      rw [hfl0]
      cases hev : isEven (ptY p) with
      | true =>
          rw [hev] at hread
          simp only [ite_true] at hread
          rw [ite_eq_left rfl]
          simp only [bne_self_eq_false, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
          rw [hread]
          dsimp only [bind, Except.bind]
          rw [ite_eq_right (by simp [hFpLt (ptX p)])]
          rw [ite_eq_right (by decide : ¬ ((0 : UInt8) == 0x80) = true)]
          rw [hFpOf (ptX p), hSqrtEven p hon hinf hev]
          dsimp only
          have h01 : ((0 : UInt8) == 1) = false := by decide
          simp only [h01, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
          rw [hMkEq p hinf, ite_eq_right (by simp [hon])]
          rfl
      | false =>
          rw [hev] at hread
          simp only [Bool.false_eq_true, ite_false] at hread
          rw [ite_eq_right (by decide : ¬ false = true)]
          simp only [bne_self_eq_false, Bool.false_and, Bool.and_false, Bool.false_eq_true, ↓reduceIte]
          rw [hread]
          dsimp only [bind, Except.bind]
          rw [ite_eq_right (by simp [hFpLt (ptX p)])]
          rw [ite_eq_right (by decide : ¬ ((1 : UInt8) == 0x80) = true)]
          have hod := hSqrtOdd p hon hinf hev
          rw [hFpOf (ptX p), hod.1]
          dsimp only
          have hne0 : (-ptY p == 0) = false := beq_false_of_ne hod.2
          rw [ite_eq_right (by simp [hne0])]
          rw [ite_eq_left (by decide : ((1 : UInt8) == 1) = true), hNegNeg, hMkEq p hinf,
            ite_eq_right (by simp [hon])]
          rfl

private theorem decodeAffine33With_canon {F Pt : Type} [BEq F] [Zero F] [Neg F] [LawfulBEq F]
    (toLimbs : F → Limbs4) (isEven : F → Bool) (isInf : Pt → Bool) (ptX ptY : Pt → F)
    (modLimbs : Limbs4) (ofCanonical : Limbs4 → F) (curveRhs : F → F) (sqrtCan : F → Option F)
    (infPt : Pt) (mkPt : F → F → Pt) (isOnCurve : Pt → Bool) (label : String)
    (hFpCan : ∀ l : Limbs4, Limbs4.lt l modLimbs = true → toLimbs (ofCanonical l) = l)
    (hInfFields : isInf infPt = true)
    (hMkFields : ∀ x y : F, isInf (mkPt x y) = false ∧ ptX (mkPt x y) = x ∧ ptY (mkPt x y) = y)
    (hSqrtEven : ∀ a y : F, sqrtCan a = some y → isEven y = true)
    (hIsEvenNeg : ∀ y : F, isEven y = true → y ≠ 0 → isEven (-y) = false)
    (bytes : ByteArray) (pos nextPos : Nat) (p : Pt)
    (hOk : CompressedCodec.decodeAffine33With modLimbs ofCanonical curveRhs sqrtCan infPt mkPt isOnCurve
      label bytes pos = Except.ok (p, nextPos)) :
    nextPos = pos + 33 ∧ pos + 33 ≤ bytes.size ∧
      CompressedCodec.pushAffine33With toLimbs isEven (bytes.extract 0 pos) (isInf p) (ptX p) (ptY p) =
        bytes.extract 0 (pos + 33) := by
  unfold CompressedCodec.decodeAffine33With at hOk
  dsimp only at hOk
  by_cases hlt : pos + 33 > bytes.size
  · rw [ite_eq_left hlt] at hOk; cases hOk
  · rw [ite_eq_right hlt] at hOk
    by_cases hfl : (bytes.get! pos != 0 && bytes.get! pos != 1 && bytes.get! pos != 0x80) = true
    · rw [ite_eq_left hfl] at hOk; cases hOk
    · rw [ite_eq_right hfl] at hOk
      dsimp only [bind, Except.bind] at hOk
      cases hr : CompressedCodec.readLimbs4LEAt bytes (pos + 1) with
      | error _ => rw [hr] at hOk; cases hOk
      | ok rp =>
          rcases rp with ⟨xLimbs, np⟩
          rw [hr] at hOk; dsimp only at hOk
          have hrc := readLimbs4LEAt_canon bytes (pos + 1) np xLimbs hr
          by_cases hmod : (!xLimbs.lt modLimbs) = true
          · rw [ite_eq_left hmod] at hOk; cases hOk
          · rw [ite_eq_right hmod] at hOk
            simp only [Bool.not_eq_true, Bool.not_eq_false'] at hmod
            by_cases h128 : (bytes.get! pos == 0x80) = true
            · rw [ite_eq_left h128] at hOk
              by_cases hnz : (xLimbs.l0 != 0 || xLimbs.l1 != 0 || xLimbs.l2 != 0 || xLimbs.l3 != 0) = true
              · rw [ite_eq_left hnz] at hOk; cases hOk
              · rw [ite_eq_right hnz] at hOk
                dsimp only [pure, Except.pure] at hOk; cases hOk
                have hx0 : xLimbs = Limbs4.zero := by
                  cases xLimbs with
                  | mk l0 l1 l2 l3 =>
                      have hl0 : l0 = 0 := by by_contra h; simp [h] at hnz
                      have hl1 : l1 = 0 := by by_contra h; simp [h] at hnz
                      have hl2 : l2 = 0 := by by_contra h; simp [h] at hnz
                      have hl3 : l3 = 0 := by by_contra h; simp [h] at hnz
                      subst hl0; subst hl1; subst hl2; subst hl3; rfl
                have hbg : bytes.get! pos = 0x80 := beq_iff_eq.mp h128
                refine ⟨by omega, by omega, ?_⟩
                unfold CompressedCodec.pushAffine33With
                rw [ite_eq_left hInfFields, ← hx0, ← hbg, ← byte_extract_push bytes pos (by omega)]
                exact hrc.2.2
            · rw [ite_eq_right h128] at hOk
              cases hsq : sqrtCan (curveRhs (ofCanonical xLimbs)) with
              | none => rw [hsq] at hOk; cases hOk
              | some yEven =>
                  rw [hsq] at hOk; dsimp only at hOk
                  by_cases h0y : (bytes.get! pos == 1 && yEven == 0) = true
                  · rw [ite_eq_left h0y] at hOk; cases hOk
                  · rw [ite_eq_right h0y] at hOk
                    by_cases hon : (!isOnCurve (mkPt (ofCanonical xLimbs) (if (bytes.get! pos == 1) = true then -yEven else yEven))) = true
                    · rw [ite_eq_left hon] at hOk; cases hOk
                    · rw [ite_eq_right hon] at hOk
                      dsimp only [pure, Except.pure] at hOk; cases hOk
                      have hf01 : bytes.get! pos = 0 ∨ bytes.get! pos = 1 := by
                        simp only [Bool.and_eq_true, bne_iff_ne, ne_eq, not_and, not_not] at hfl
                        cases hgb : bytes.get! pos == 0
                        · right
                          have hne0 : bytes.get! pos ≠ 0 := by simp at hgb; exact hgb
                          have hne128 : bytes.get! pos ≠ 0x80 := by
                            intro heq; simp [heq] at h128
                          by_contra hne1
                          exact hne128 (hfl ⟨hne0, hne1⟩)
                        · left; exact beq_iff_eq.mp hgb
                      have hmk := hMkFields (ofCanonical xLimbs) (if (bytes.get! pos == 1) = true then -yEven else yEven)
                      refine ⟨by omega, by omega, ?_⟩
                      unfold CompressedCodec.pushAffine33With
                      rw [ite_eq_right (by rw [hmk.1]; decide), hmk.2.1, hmk.2.2, hFpCan xLimbs hmod]
                      rcases hf01 with hf0 | hf1
                      · rw [hf0]
                        rw [ite_eq_right (by decide : ¬ ((0 : UInt8) == 1) = true)]
                        rw [ite_eq_left (hSqrtEven _ _ hsq)]
                        dsimp only
                        rw [← hf0, ← byte_extract_push bytes pos (by omega)]
                        exact hrc.2.2
                      · have hne0 : yEven ≠ 0 := by
                          intro hy0; simp [hf1, hy0] at h0y
                        rw [hf1, ite_eq_left (by decide : ((1 : UInt8) == 1) = true)]
                        rw [ite_eq_right (by simp [hIsEvenNeg yEven (hSqrtEven _ _ hsq) hne0])]
                        dsimp only
                        rw [← hf1, ← byte_extract_push bytes pos (by omega)]
                        exact hrc.2.2

private theorem decodePallasAffine33At_roundTrip (pref suff : ByteArray) (p : BellaNova.Pallas.Affine)
    (hp : p.isOnCurve = true) :
    decodePallasAffine33At (pref ++ CompressedCodec.pushPallasAffine33 ByteArray.empty p ++ suff) pref.size =
      Except.ok (p, pref.size + 33) := by
  unfold decodePallasAffine33At CompressedCodec.pushPallasAffine33
  refine decodeAffine33With_roundTrip PallasFp.toLimbs4 PallasFp.isEven BellaNova.Pallas.Affine.isInf
    BellaNova.Pallas.Affine.x BellaNova.Pallas.Affine.y Pasta.pLimbs pallasOfCanonicalLimbs4
    (fun x => x.sqr * x + Pallas.b) PallasFp.sqrtCanonical BellaNova.Pallas.Affine.inf
    (fun x y => { x := x, y := y }) BellaNova.Pallas.Affine.isOnCurve "Pallas"
    (by decide) pallas_toLimbs4_lt pallas_ofCanonical_toLimbs4
    (fun q hq hi => (BellaNova.Pallas.Affine.isOnCurve_iff_onCurve q).mp hq |>.1 hi)
    (fun q hq => by cases q; dsimp only at hq; subst hq; rfl)
    (fun q hq hi hev => by
      have hsq : q.y * q.y = q.x.sqr * q.x + Pallas.b := by
        have h := (BellaNova.Pallas.Affine.isOnCurve_iff q).mp hq |>.2 hi
        have hs : q.x.sqr = q.x * q.x := by
          apply PallasFp.toZMod_injective; rw [PallasFp.toZMod_sqr, PallasFp.toZMod_mul]; ring
        rw [hs]; exact h
      exact PallasFp.sqrtCanonical_eq_some_of_sq hsq
        ((PallasFp.isEven_iff q.y).mp hev))
    (fun q hq hi hev => by
      have hne : q.y ≠ 0 := fun h0 => by
        have : q.y.isEven = true := by rw [h0]; decide
        rw [this] at hev; cases hev
      have hsq : (-q.y) * (-q.y) = q.x.sqr * q.x + Pallas.b := by
        have h := (BellaNova.Pallas.Affine.isOnCurve_iff q).mp hq |>.2 hi
        have hs : q.x.sqr = q.x * q.x := by
          apply PallasFp.toZMod_injective; rw [PallasFp.toZMod_sqr, PallasFp.toZMod_mul]; ring
        rw [hs, neg_mul_neg]; exact h
      have hevn : (-q.y).isEven = true := PallasFp.isEven_neg_of_isEven_false hev
      exact ⟨PallasFp.sqrtCanonical_eq_some_of_sq hsq
          ((PallasFp.isEven_iff (-q.y)).mp hevn),
        neg_ne_zero.mpr hne⟩)
    neg_neg pref suff p hp

private theorem decodePallasAffine33At_canon (bytes : ByteArray) (pos nextPos : Nat)
    (p : BellaNova.Pallas.Affine)
    (hOk : decodePallasAffine33At bytes pos = Except.ok (p, nextPos)) :
    nextPos = pos + 33 ∧ pos + 33 ≤ bytes.size ∧
      CompressedCodec.pushPallasAffine33 (bytes.extract 0 pos) p = bytes.extract 0 (pos + 33) := by
  unfold decodePallasAffine33At at hOk
  unfold CompressedCodec.pushPallasAffine33
  exact decodeAffine33With_canon PallasFp.toLimbs4 PallasFp.isEven BellaNova.Pallas.Affine.isInf
    BellaNova.Pallas.Affine.x BellaNova.Pallas.Affine.y Pasta.pLimbs pallasOfCanonicalLimbs4
    (fun x => x.sqr * x + Pallas.b) PallasFp.sqrtCanonical BellaNova.Pallas.Affine.inf
    (fun x y => { x := x, y := y }) BellaNova.Pallas.Affine.isOnCurve "Pallas"
    (fun _ => pallas_toLimbs4_ofCanonical) rfl (fun x y => ⟨rfl, rfl, rfl⟩)
    (fun _ _ hsq => (PallasFp.isEven_iff _).mpr (PallasFp.sqrtCanonical_sound hsq).2)
    (fun _ hy hne => pallas_isEven_neg_false hy hne) bytes pos nextPos p hOk

private theorem decodeVestaAffine33At_roundTrip (pref suff : ByteArray) (p : BellaNova.Vesta.Affine)
    (hp : p.isOnCurve = true) :
    decodeVestaAffine33At (pref ++ CompressedCodec.pushVestaAffine33 ByteArray.empty p ++ suff) pref.size =
      Except.ok (p, pref.size + 33) := by
  unfold decodeVestaAffine33At CompressedCodec.pushVestaAffine33
  refine decodeAffine33With_roundTrip VestaFp.toLimbs4 VestaFp.isEven BellaNova.Vesta.Affine.isInf
    BellaNova.Vesta.Affine.x BellaNova.Vesta.Affine.y Pasta.qLimbs vestaOfCanonicalLimbs4
    (fun x => x.sqr * x + Vesta.b) VestaFp.sqrtCanonical BellaNova.Vesta.Affine.inf
    (fun x y => { x := x, y := y }) BellaNova.Vesta.Affine.isOnCurve "Vesta"
    (by decide) vesta_toLimbs4_lt vesta_ofCanonical_toLimbs4
    (fun q hq hi => (BellaNova.Vesta.Affine.isOnCurve_iff_onCurve q).mp hq |>.1 hi)
    (fun q hq => by cases q; dsimp only at hq; subst hq; rfl)
    (fun q hq hi hev => by
      have hsq : q.y * q.y = q.x.sqr * q.x + Vesta.b := by
        have h := (BellaNova.Vesta.Affine.isOnCurve_iff q).mp hq |>.2 hi
        have hs : q.x.sqr = q.x * q.x := by
          apply VestaFp.toZMod_injective; rw [VestaFp.toZMod_sqr, VestaFp.toZMod_mul]; ring
        rw [hs]; exact h
      exact VestaFp.sqrtCanonical_eq_some_of_sq hsq
        ((VestaFp.isEven_iff q.y).mp hev))
    (fun q hq hi hev => by
      have hne : q.y ≠ 0 := fun h0 => by
        have : q.y.isEven = true := by rw [h0]; decide
        rw [this] at hev; cases hev
      have hsq : (-q.y) * (-q.y) = q.x.sqr * q.x + Vesta.b := by
        have h := (BellaNova.Vesta.Affine.isOnCurve_iff q).mp hq |>.2 hi
        have hs : q.x.sqr = q.x * q.x := by
          apply VestaFp.toZMod_injective; rw [VestaFp.toZMod_sqr, VestaFp.toZMod_mul]; ring
        rw [hs, neg_mul_neg]; exact h
      have hevn : (-q.y).isEven = true := VestaFp.isEven_neg_of_isEven_false hev
      exact ⟨VestaFp.sqrtCanonical_eq_some_of_sq hsq
          ((VestaFp.isEven_iff (-q.y)).mp hevn),
        neg_ne_zero.mpr hne⟩)
    neg_neg pref suff p hp

private theorem decodeVestaAffine33At_canon (bytes : ByteArray) (pos nextPos : Nat)
    (p : BellaNova.Vesta.Affine)
    (hOk : decodeVestaAffine33At bytes pos = Except.ok (p, nextPos)) :
    nextPos = pos + 33 ∧ pos + 33 ≤ bytes.size ∧
      CompressedCodec.pushVestaAffine33 (bytes.extract 0 pos) p = bytes.extract 0 (pos + 33) := by
  unfold decodeVestaAffine33At at hOk
  unfold CompressedCodec.pushVestaAffine33
  exact decodeAffine33With_canon VestaFp.toLimbs4 VestaFp.isEven BellaNova.Vesta.Affine.isInf
    BellaNova.Vesta.Affine.x BellaNova.Vesta.Affine.y Pasta.qLimbs vestaOfCanonicalLimbs4
    (fun x => x.sqr * x + Vesta.b) VestaFp.sqrtCanonical BellaNova.Vesta.Affine.inf
    (fun x y => { x := x, y := y }) BellaNova.Vesta.Affine.isOnCurve "Vesta"
    (fun _ => vesta_toLimbs4_ofCanonical) rfl (fun x y => ⟨rfl, rfl, rfl⟩)
    (fun _ _ hsq => (VestaFp.isEven_iff _).mpr (VestaFp.sqrtCanonical_sound hsq).2)
    (fun _ hy hne => vesta_isEven_neg_false hy hne) bytes pos nextPos p hOk

private def foldPushEnc {α : Type} (encElem : α → ByteArray) (l : List α) (ba : ByteArray) : ByteArray :=
  l.foldl (fun acc a => acc ++ encElem a) ba

private theorem foldPushEnc_append {α : Type} (encElem : α → ByteArray) (l : List α) (a b : ByteArray) :
    foldPushEnc encElem l (a ++ b) = a ++ foldPushEnc encElem l b := by
  induction l generalizing a b with
  | nil => rfl
  | cons x xs ih =>
      unfold foldPushEnc
      simp only [List.foldl_cons, byte_append_assoc]
      exact ih a (b ++ encElem x)

private theorem foldPushEnc_cons_empty {α : Type} (encElem : α → ByteArray) (x : α) (xs : List α) :
    foldPushEnc encElem (x :: xs) ByteArray.empty = encElem x ++ foldPushEnc encElem xs ByteArray.empty := by
  unfold foldPushEnc
  simp only [List.foldl_cons, ByteArray.empty_append]
  conv_lhs => rw [show encElem x = encElem x ++ ByteArray.empty from (byteArray_append_empty _).symm]
  exact foldPushEnc_append encElem xs (encElem x) ByteArray.empty

private theorem foldPushEnc_concat {α : Type} (encElem : α → ByteArray) (xs ys : List α) (ba : ByteArray) :
    foldPushEnc encElem (xs ++ ys) ba = foldPushEnc encElem ys (foldPushEnc encElem xs ba) := by
  unfold foldPushEnc; exact List.foldl_append

private theorem pushArrayWith_eq_append {α : Type} (pushElem : ByteArray → α → ByteArray)
    (encElem : α → ByteArray) (hPush : ∀ ba a, pushElem ba a = ba ++ encElem a)
    (ba : ByteArray) (arr : Array α) :
    CompressedCodec.pushArrayWith pushElem ba arr =
      ba ++ CompressedCodec.pushArrayWith pushElem ByteArray.empty arr := by
  unfold CompressedCodec.pushArrayWith
  dsimp only [Id.run]
  rw [forIn_arr_id_foldl, forIn_arr_id_foldl, ← Array.foldl_toList, ← Array.foldl_toList]
  have hfn : (fun acc a => pushElem acc a) = (fun acc a => acc ++ encElem a) := by
    funext acc a; exact hPush acc a
  simp only [hfn]
  have h1 : ∀ (l : List α) (x y : ByteArray),
      l.foldl (fun acc a => acc ++ encElem a) (x ++ y) = x ++ l.foldl (fun acc a => acc ++ encElem a) y :=
    fun l x y => foldPushEnc_append encElem l x y
  rw [pushUInt32LE_eq_append ba, pushUInt32LE_eq_append ByteArray.empty, ByteArray.empty_append]
  exact h1 arr.toList ba (CompressedCodec.pushUInt32LE ByteArray.empty arr.size.toUInt32)

private theorem forIn_range'_except_roundTrip {α : Type}
    (decElem : ByteArray → Nat → Except String (α × Nat))
    (encElem : α → ByteArray) (arr : Array α) (pref0 suff : ByteArray)
    (step : Nat → Nat × Array α → Except String (ForInStep (Nat × Array α)))
    (hStep : ∀ i p acc,
      step i (p, acc) = do
        let __x ← decElem (pref0 ++ foldPushEnc encElem arr.toList ByteArray.empty ++ suff) p
        pure (ForInStep.yield (__x.2, acc.push __x.1)))
    (hDec : ∀ (i : Nat) (hi : i < arr.size) (p s : ByteArray),
      decElem (p ++ encElem arr[i] ++ s) p.size = Except.ok (arr[i], p.size + (encElem arr[i]).size)) :
    ∀ (n idx : Nat) (_hidx : idx + n = arr.size),
      let cur0 := (pref0 ++ foldPushEnc encElem (arr.extract 0 idx).toList ByteArray.empty).size
      forIn (m := Except String) (List.range' idx n) (cur0, arr.extract 0 idx) step =
        Except.ok ((pref0 ++ foldPushEnc encElem arr.toList ByteArray.empty).size, arr) := by
  intro n
  induction n with
  | zero =>
      intro idx hidx
      have hEq : idx = arr.size := by omega
      subst hEq
      have hExt : arr.extract 0 arr.size = arr := by
        apply Array.ext_getElem?; intro j; rw [Array.getElem?_extract]
        by_cases hj : j < arr.size <;> simp [hj]
      rw [List.range'_zero]
      dsimp only [forIn, instForInOfForIn', forIn', List.forIn']
      rw [hExt]; rfl
  | succ m ih =>
      intro idx hidx
      have hi : idx < arr.size := by omega
      rw [List.range'_succ]
      change (forIn' (idx :: List.range' (idx + 1) m) _ _ : Except String _) = _
      rw [List.forIn'_cons, hStep]
      dsimp only [bind, Except.bind]
      have hSplit : arr.toList =
          (arr.extract 0 idx).toList ++ arr[idx] :: (arr.extract (idx + 1) arr.size).toList := by
        have h1 : arr.toList = (arr.extract 0 idx).toList ++ (arr.extract idx arr.size).toList := by
          rw [← Array.toList_append]; congr 1
          apply Array.ext_getElem?; intro j
          by_cases hj : j < idx
          · rw [Array.getElem?_append_left (by simp [Array.size_extract]; omega), Array.getElem?_extract]
            simp [hj, show j < arr.size by omega]
          · rw [Array.getElem?_append_right (by simp only [Array.size_extract]; omega)]
            simp only [Array.size_extract, Nat.sub_zero, Nat.min_eq_left (Nat.le_of_lt hi)]
            rw [Array.getElem?_extract]
            have hEqj : idx + (j - idx) = j := by omega
            rw [hEqj]
            by_cases hlt : j < arr.size
            · simp [hlt, show j - idx < arr.size - idx by omega]
            · simp [hlt, show ¬ j - idx < arr.size - idx by omega]
        rw [h1]; congr 1
        apply List.ext_getElem?
        intro j
        rw [Array.getElem?_toList, Array.getElem?_extract]
        rcases j with _ | j'
        · simp [hi]
        · rw [List.getElem?_cons_succ, Array.getElem?_toList, Array.getElem?_extract]
          by_cases hlt : idx + 1 + j' < arr.size
          · simp [show j' + 1 < arr.size - idx by omega, show j' < arr.size - (idx + 1) by omega,
              show idx + (j' + 1) = idx + 1 + j' by omega]
          · simp [show ¬ j' + 1 < arr.size - idx by omega, show ¬ j' < arr.size - (idx + 1) by omega]
      let pAcc := pref0 ++ foldPushEnc encElem (arr.extract 0 idx).toList ByteArray.empty
      let sRest := foldPushEnc encElem (arr.extract (idx + 1) arr.size).toList ByteArray.empty ++ suff
      have hfa : ∀ l ba, foldPushEnc encElem l ba = ba ++ foldPushEnc encElem l ByteArray.empty := fun l ba => by
        conv_lhs => rw [← byteArray_append_empty ba]
        exact foldPushEnc_append encElem l ba ByteArray.empty
      have hBytesEq : pref0 ++ foldPushEnc encElem arr.toList ByteArray.empty ++ suff =
          pAcc ++ encElem arr[idx] ++ sRest := by
        rw [hSplit, foldPushEnc_concat, hfa, foldPushEnc_cons_empty]
        simp only [pAcc, sRest, byte_append_assoc]
      rw [hBytesEq, hDec idx hi pAcc sRest]
      dsimp only [pure, Except.pure]
      have hExtSucc : (arr.extract 0 idx).push arr[idx] = arr.extract 0 (idx + 1) := by
        apply Array.ext_getElem?; intro j
        rw [Array.getElem?_push, Array.getElem?_extract, Array.getElem?_extract]
        simp only [Array.size_extract, Nat.sub_zero, Nat.min_eq_left (Nat.le_of_lt hi)]
        by_cases hj : j < idx
        · simp [hj, show j ≠ idx by omega, show j < idx + 1 by omega, show j < arr.size by omega]
        · by_cases hje : j = idx
          · subst hje; simp [hi]
          · simp [hj, hje, show ¬ j < min (idx + 1) arr.size by omega]
      have hCurSucc : pAcc.size + (encElem arr[idx]).size =
          (pref0 ++ foldPushEnc encElem (arr.extract 0 (idx + 1)).toList ByteArray.empty).size := by
        have hTo : (arr.extract 0 (idx + 1)).toList = (arr.extract 0 idx).toList ++ [arr[idx]] := by
          rw [← hExtSucc, Array.toList_push]
        rw [hTo, foldPushEnc_concat, hfa [arr[idx]]]
        simp only [foldPushEnc, List.foldl_cons, List.foldl_nil, byteArray_empty_append]
        rw [← byte_append_assoc, ByteArray.size_append, ByteArray.size_append, ByteArray.size_append]
        rfl
      rw [hExtSucc, hCurSucc]
      change (forIn (m := Except String) (List.range' (idx + 1) m) _ step : Except String _) = _
      exact ih (idx + 1) (by omega)

private theorem decodeArrayWith_roundTrip {α : Type}
    (maxLen : Nat) (label : String)
    (decElem : ByteArray → Nat → Except String (α × Nat))
    (pushElem : ByteArray → α → ByteArray) (encElem : α → ByteArray)
    (arr : Array α) (hLen : arr.size ≤ maxLen) (hMax : maxLen < 2 ^ 32)
    (hPush : ∀ ba a, pushElem ba a = ba ++ encElem a)
    (hDec : ∀ (i : Nat) (hi : i < arr.size) (p s : ByteArray),
      decElem (p ++ encElem arr[i] ++ s) p.size = Except.ok (arr[i], p.size + (encElem arr[i]).size))
    (pref suff : ByteArray) :
    CompressedCodec.decodeArrayWith maxLen label decElem
        (pref ++ CompressedCodec.pushArrayWith pushElem ByteArray.empty arr ++ suff) pref.size =
      Except.ok (arr, (pref ++ CompressedCodec.pushArrayWith pushElem ByteArray.empty arr).size) := by
  have hPushBody : CompressedCodec.pushArrayWith pushElem ByteArray.empty arr =
      CompressedCodec.pushUInt32LE ByteArray.empty arr.size.toUInt32 ++
        foldPushEnc encElem arr.toList ByteArray.empty := by
    unfold CompressedCodec.pushArrayWith
    dsimp only [Id.run]
    rw [forIn_arr_id_foldl, ← Array.foldl_toList]
    have hfn : (fun acc a => pushElem acc a) = (fun acc a => acc ++ encElem a) := by
      funext acc a; exact hPush acc a
    simp only [hfn]
    rw [pushUInt32LE_eq_append ByteArray.empty, ByteArray.empty_append]
    exact foldPushEnc_append encElem arr.toList (CompressedCodec.pushUInt32LE ByteArray.empty arr.size.toUInt32) ByteArray.empty
  rw [hPushBody]
  unfold CompressedCodec.decodeArrayWith
  dsimp only [bind, Except.bind]
  have hass : pref ++ (CompressedCodec.pushUInt32LE ByteArray.empty arr.size.toUInt32 ++
      foldPushEnc encElem arr.toList ByteArray.empty) ++ suff =
      pref ++ CompressedCodec.pushUInt32LE ByteArray.empty arr.size.toUInt32 ++
      (foldPushEnc encElem arr.toList ByteArray.empty ++ suff) := by
    simp only [byte_append_assoc]
  rw [hass, readUInt32LEAt_roundTrip]
  have har : arr.size.toUInt32.toNat = arr.size := by
    change arr.size % 2 ^ 32 = arr.size; exact Nat.mod_eq_of_lt (by omega)
  dsimp only
  rw [har, ite_eq_right (by omega : ¬ arr.size > maxLen)]
  rw [Std.Legacy.Range.forIn_eq_forIn_range' (m := Except String)]
  rw [show [:arr.size].size = arr.size from by simp [Std.Legacy.Range.size],
    show [:arr.size].start = 0 from rfl, show [:arr.size].step = 1 from rfl]
  have hsz4 : (pref ++ CompressedCodec.pushUInt32LE ByteArray.empty arr.size.toUInt32 ++
      foldPushEnc encElem (arr.extract 0 0).toList ByteArray.empty).size = pref.size + 4 := by
    have h0 : arr.extract 0 0 = #[] := Array.ext_getElem? (fun j => by simp)
    rw [h0]; simp [foldPushEnc, ByteArray.size_append, pushUInt32LE_size]
  have he0 : Array.emptyWithCapacity arr.size = arr.extract 0 0 := by
    apply Array.ext_getElem?; intro j; simp
  rw [← hsz4, he0]
  rw [forIn_range'_except_roundTrip decElem encElem arr
    (pref ++ CompressedCodec.pushUInt32LE ByteArray.empty arr.size.toUInt32) suff _
    (fun _ _ _ => by simp only [byte_append_assoc]; rfl) hDec arr.size 0 (by omega)]
  dsimp only [bind, Except.bind, pure, Except.pure]
  simp only [byte_append_assoc]

private theorem forIn_range'_except_canon_gen {α : Type}
    (decElem : ByteArray → Nat → Except String (α × Nat))
    (pushElem : ByteArray → α → ByteArray) (bytes : ByteArray)
    (step : Nat → Nat × Array α → Except String (ForInStep (Nat × Array α)))
    (hStep : ∀ i p acc,
      step i (p, acc) = do
        let __x ← decElem bytes p
        pure (ForInStep.yield (__x.2, acc.push __x.1)))
    (hDecCan : ∀ (p np : Nat) (a : α), decElem bytes p = Except.ok (a, np) →
      p ≤ np ∧ np ≤ bytes.size ∧ pushElem (bytes.extract 0 p) a = bytes.extract 0 np) :
    ∀ (len k cur0 cur : Nat) (out : Array α) (cur' : Nat) (out' : Array α),
      cur ≤ bytes.size →
      out.toList.foldl pushElem (bytes.extract 0 cur0) = bytes.extract 0 cur →
      forIn (m := Except String) (List.range' k len) (cur, out) step = Except.ok (cur', out') →
      cur ≤ cur' ∧ cur' ≤ bytes.size ∧ out'.size = out.size + len ∧
        out'.toList.foldl pushElem (bytes.extract 0 cur0) = bytes.extract 0 cur' := by
  intro len
  induction len with
  | zero =>
      intro k cur0 cur out cur' out' hcur hInv hOk
      rw [List.range'_zero] at hOk
      dsimp only [forIn, instForInOfForIn', forIn', List.forIn', pure, Except.pure] at hOk
      cases hOk
      exact ⟨le_rfl, hcur, rfl, hInv⟩
  | succ m ih =>
      intro k cur0 cur out cur' out' hcur hInv hOk
      rw [List.range'_succ] at hOk
      change (forIn' (k :: List.range' (k + 1) m) _ _ : Except String _) = _ at hOk
      rw [List.forIn'_cons, hStep] at hOk
      dsimp only [bind, Except.bind] at hOk
      cases hd : decElem bytes cur with
      | error _ => rw [hd] at hOk; cases hOk
      | ok p =>
          rcases p with ⟨v, nextCur⟩
          rw [hd] at hOk
          dsimp only [pure, Except.pure] at hOk
          change (forIn (m := Except String) (List.range' (k + 1) m) _ step : Except String _) = _ at hOk
          have hc := hDecCan cur nextCur v hd
          have hInvNext : (out.push v).toList.foldl pushElem (bytes.extract 0 cur0) = bytes.extract 0 nextCur := by
            rw [Array.toList_push, List.foldl_append]; simp only [List.foldl_cons, List.foldl_nil, hInv]
            exact hc.2.2
          have hrest := ih (k + 1) cur0 nextCur (out.push v) cur' out' hc.2.1 hInvNext hOk
          exact ⟨le_trans hc.1 hrest.1, hrest.2.1, by simp [hrest.2.2.1]; omega, hrest.2.2.2⟩

private theorem decodeArrayWith_canon {α : Type}
    (maxLen : Nat) (label : String)
    (decElem : ByteArray → Nat → Except String (α × Nat))
    (pushElem : ByteArray → α → ByteArray) (bytes : ByteArray) (pos nextPos : Nat)
    (arr : Array α) (_hMax : maxLen < 2 ^ 32)
    (hDecCan : ∀ (p np : Nat) (a : α), decElem bytes p = Except.ok (a, np) →
      p ≤ np ∧ np ≤ bytes.size ∧ pushElem (bytes.extract 0 p) a = bytes.extract 0 np)
    (hOk : CompressedCodec.decodeArrayWith maxLen label decElem bytes pos = Except.ok (arr, nextPos)) :
    pos ≤ nextPos ∧ nextPos ≤ bytes.size ∧
      CompressedCodec.pushArrayWith pushElem (bytes.extract 0 pos) arr = bytes.extract 0 nextPos := by
  unfold CompressedCodec.decodeArrayWith at hOk
  dsimp only [bind, Except.bind] at hOk
  cases hr : CompressedCodec.readUInt32LEAt bytes pos with
  | error _ => rw [hr] at hOk; cases hOk
  | ok rp =>
      rcases rp with ⟨len, cur0⟩
      rw [hr] at hOk
      dsimp only at hOk
      have hrc := readUInt32LEAt_canon bytes pos len cur0 hr
      by_cases hgt : len > maxLen
      · rw [ite_eq_left hgt] at hOk; cases hOk
      · rw [ite_eq_right hgt] at hOk
        rw [Std.Legacy.Range.forIn_eq_forIn_range' (m := Except String)] at hOk
        rw [show [:len].size = len from by simp [Std.Legacy.Range.size],
          show [:len].start = 0 from rfl, show [:len].step = 1 from rfl] at hOk
        split at hOk
        · cases hOk
        · rename_i res hl
          rcases res with ⟨cur', out'⟩
          dsimp only [pure, Except.pure] at hOk
          cases hOk
          have hloop := forIn_range'_except_canon_gen decElem pushElem bytes _
            (fun _ _ _ => rfl) hDecCan len 0 cur0 cur0 (Array.emptyWithCapacity len) nextPos arr
            (by omega) (by simp) hl
          have hsz : arr.size = len := by simpa using hloop.2.2.1
          have har : arr.size.toUInt32 = len.toUInt32 := by rw [hsz]
          refine ⟨by omega, hloop.2.1, ?_⟩
          unfold CompressedCodec.pushArrayWith
          dsimp only [Id.run]
          rw [forIn_arr_id_foldl, ← Array.foldl_toList, har, hrc.2.2.2, ← hrc.1]
          exact hloop.2.2.2

private theorem pushVestaFp32_eq_append (ba : ByteArray) (x : VestaFp) :
    CompressedCodec.pushVestaFp32 ba x = ba ++ CompressedCodec.pushVestaFp32 ByteArray.empty x :=
  pushLimbs4LE_eq_append ba x.toLimbs4

private theorem pushPallasFp32_eq_append (ba : ByteArray) (x : PallasFp) :
    CompressedCodec.pushPallasFp32 ba x = ba ++ CompressedCodec.pushPallasFp32 ByteArray.empty x :=
  pushLimbs4LE_eq_append ba x.toLimbs4

private theorem pushPallasAffine33_eq_append (ba : ByteArray) (p : BellaNova.Pallas.Affine) :
    CompressedCodec.pushPallasAffine33 ba p = ba ++ CompressedCodec.pushPallasAffine33 ByteArray.empty p :=
  pushAffine33With_eq_append _ _ ba p.isInf p.x p.y

private theorem pushVestaAffine33_eq_append (ba : ByteArray) (p : BellaNova.Vesta.Affine) :
    CompressedCodec.pushVestaAffine33 ba p = ba ++ CompressedCodec.pushVestaAffine33 ByteArray.empty p :=
  pushAffine33With_eq_append _ _ ba p.isInf p.x p.y

private theorem pushPallasAffine33_empty_size (p : BellaNova.Pallas.Affine) :
    (CompressedCodec.pushPallasAffine33 ByteArray.empty p).size = 33 := by
  rw [pushPallasAffine33_size]; rfl

private theorem pushVestaAffine33_empty_size (p : BellaNova.Vesta.Affine) :
    (CompressedCodec.pushVestaAffine33 ByteArray.empty p).size = 33 := by
  rw [pushVestaAffine33_size]; rfl

private theorem pushVestaFp32_empty_size (x : VestaFp) :
    (CompressedCodec.pushVestaFp32 ByteArray.empty x).size = 32 := by
  rw [pushVestaFp32_size]; rfl

private theorem pushPallasFp32_empty_size (x : PallasFp) :
    (CompressedCodec.pushPallasFp32 ByteArray.empty x).size = 32 := by
  rw [pushPallasFp32_size]; rfl

private theorem pushUniPolyDeg2_eq_append {F : Type} (pushF : ByteArray → F → ByteArray)
    (hPush : ∀ ba x, pushF ba x = ba ++ pushF ByteArray.empty x)
    (ba : ByteArray) (p : UniPolyDeg2 F) :
    CompressedCodec.pushUniPolyDeg2 pushF ba p =
      ba ++ CompressedCodec.pushUniPolyDeg2 pushF ByteArray.empty p := by
  unfold CompressedCodec.pushUniPolyDeg2
  rw [hPush, hPush]
  conv_rhs => rw [hPush, hPush, byteArray_empty_append]
  rw [byteArray_append_assoc]

private theorem decodeUniPolyDeg2_roundTrip {F : Type}
    (decF : ByteArray → Nat → Except String (F × Nat))
    (pushF : ByteArray → F → ByteArray)
    (hPush : ∀ ba x, pushF ba x = ba ++ pushF ByteArray.empty x)
    (hDec : ∀ pref suff x,
      decF (pref ++ pushF ByteArray.empty x ++ suff) pref.size =
        Except.ok (x, pref.size + (pushF ByteArray.empty x).size))
    (pref suff : ByteArray) (p : UniPolyDeg2 F) :
    CompressedCodec.decodeUniPolyDeg2 decF
        (pref ++ CompressedCodec.pushUniPolyDeg2 pushF ByteArray.empty p ++ suff) pref.size =
      Except.ok (p, (pref ++ CompressedCodec.pushUniPolyDeg2 pushF ByteArray.empty p).size) := by
  have hB : CompressedCodec.pushUniPolyDeg2 pushF ByteArray.empty p =
      pushF ByteArray.empty p.c0 ++ pushF ByteArray.empty p.c2 := by
    unfold CompressedCodec.pushUniPolyDeg2
    rw [hPush, hPush, byteArray_empty_append]
  rw [hB]
  unfold CompressedCodec.decodeUniPolyDeg2
  dsimp only [bind, Except.bind]
  rw [show pref ++ (pushF ByteArray.empty p.c0 ++ pushF ByteArray.empty p.c2) ++ suff =
      pref ++ pushF ByteArray.empty p.c0 ++ (pushF ByteArray.empty p.c2 ++ suff) by
    simp only [byte_append_assoc]]
  rw [hDec]
  dsimp only
  rw [show pref.size + (pushF ByteArray.empty p.c0).size = (pref ++ pushF ByteArray.empty p.c0).size from
    ByteArray.size_append.symm]
  rw [show pref ++ pushF ByteArray.empty p.c0 ++ (pushF ByteArray.empty p.c2 ++ suff) =
      (pref ++ pushF ByteArray.empty p.c0) ++ pushF ByteArray.empty p.c2 ++ suff by
    simp only [byte_append_assoc]]
  rw [hDec]
  dsimp only [pure, Except.pure]
  cases p
  congr 2
  simp only [ByteArray.size_append, Nat.add_assoc]

private theorem decodeUniPolyDeg2_canon {F : Type}
    (decF : ByteArray → Nat → Except String (F × Nat))
    (pushF : ByteArray → F → ByteArray) (bytes : ByteArray) (pos nextPos : Nat)
    (p : UniPolyDeg2 F)
    (hCan : ∀ a np x, decF bytes a = Except.ok (x, np) →
      a ≤ np ∧ np ≤ bytes.size ∧ pushF (bytes.extract 0 a) x = bytes.extract 0 np)
    (hOk : CompressedCodec.decodeUniPolyDeg2 decF bytes pos = Except.ok (p, nextPos)) :
    pos ≤ nextPos ∧ nextPos ≤ bytes.size ∧
      CompressedCodec.pushUniPolyDeg2 pushF (bytes.extract 0 pos) p = bytes.extract 0 nextPos := by
  unfold CompressedCodec.decodeUniPolyDeg2 at hOk
  dsimp only [bind, Except.bind] at hOk
  cases h1 : decF bytes pos with
  | error _ => rw [h1] at hOk; cases hOk
  | ok r1 =>
      rcases r1 with ⟨c0, pos1⟩
      rw [h1] at hOk; dsimp only at hOk
      cases h2 : decF bytes pos1 with
      | error _ => rw [h2] at hOk; cases hOk
      | ok r2 =>
          rcases r2 with ⟨c2, pos2⟩
          rw [h2] at hOk; dsimp only [pure, Except.pure] at hOk
          cases hOk
          have hc1 := hCan pos pos1 c0 h1
          have hc2 := hCan pos1 nextPos c2 h2
          refine ⟨le_trans hc1.1 hc2.1, hc2.2.1, ?_⟩
          unfold CompressedCodec.pushUniPolyDeg2
          dsimp only
          rw [hc1.2.2, hc2.2.2]

private theorem pushUniPolyDeg3_eq_append {F : Type} (pushF : ByteArray → F → ByteArray)
    (hPush : ∀ ba x, pushF ba x = ba ++ pushF ByteArray.empty x)
    (ba : ByteArray) (p : UniPolyDeg3 F) :
    CompressedCodec.pushUniPolyDeg3 pushF ba p =
      ba ++ CompressedCodec.pushUniPolyDeg3 pushF ByteArray.empty p := by
  unfold CompressedCodec.pushUniPolyDeg3
  rw [hPush, hPush, hPush]
  conv_rhs => rw [hPush, hPush, hPush, byteArray_empty_append]
  simp only [byte_append_assoc]

private theorem decodeUniPolyDeg3_roundTrip {F : Type}
    (decF : ByteArray → Nat → Except String (F × Nat))
    (pushF : ByteArray → F → ByteArray)
    (hPush : ∀ ba x, pushF ba x = ba ++ pushF ByteArray.empty x)
    (hDec : ∀ pref suff x,
      decF (pref ++ pushF ByteArray.empty x ++ suff) pref.size =
        Except.ok (x, pref.size + (pushF ByteArray.empty x).size))
    (pref suff : ByteArray) (p : UniPolyDeg3 F) :
    CompressedCodec.decodeUniPolyDeg3 decF
        (pref ++ CompressedCodec.pushUniPolyDeg3 pushF ByteArray.empty p ++ suff) pref.size =
      Except.ok (p, (pref ++ CompressedCodec.pushUniPolyDeg3 pushF ByteArray.empty p).size) := by
  have hB : CompressedCodec.pushUniPolyDeg3 pushF ByteArray.empty p =
      pushF ByteArray.empty p.c0 ++ pushF ByteArray.empty p.c2 ++ pushF ByteArray.empty p.c3 := by
    unfold CompressedCodec.pushUniPolyDeg3
    rw [hPush, hPush, hPush, byteArray_empty_append]
  rw [hB]
  unfold CompressedCodec.decodeUniPolyDeg3
  dsimp only [bind, Except.bind]
  rw [show pref ++ (pushF ByteArray.empty p.c0 ++ pushF ByteArray.empty p.c2 ++ pushF ByteArray.empty p.c3) ++ suff =
      pref ++ pushF ByteArray.empty p.c0 ++ (pushF ByteArray.empty p.c2 ++ pushF ByteArray.empty p.c3 ++ suff) by
    simp only [byte_append_assoc]]
  rw [hDec]
  dsimp only
  rw [show pref.size + (pushF ByteArray.empty p.c0).size = (pref ++ pushF ByteArray.empty p.c0).size from
    ByteArray.size_append.symm]
  rw [show pref ++ pushF ByteArray.empty p.c0 ++ (pushF ByteArray.empty p.c2 ++ pushF ByteArray.empty p.c3 ++ suff) =
      (pref ++ pushF ByteArray.empty p.c0) ++ pushF ByteArray.empty p.c2 ++ (pushF ByteArray.empty p.c3 ++ suff) by
    simp only [byte_append_assoc]]
  rw [hDec]
  dsimp only
  rw [show (pref ++ pushF ByteArray.empty p.c0).size + (pushF ByteArray.empty p.c2).size =
      (pref ++ pushF ByteArray.empty p.c0 ++ pushF ByteArray.empty p.c2).size from
    ByteArray.size_append.symm]
  rw [show (pref ++ pushF ByteArray.empty p.c0) ++ pushF ByteArray.empty p.c2 ++ (pushF ByteArray.empty p.c3 ++ suff) =
      (pref ++ pushF ByteArray.empty p.c0 ++ pushF ByteArray.empty p.c2) ++ pushF ByteArray.empty p.c3 ++ suff by
    simp only [byte_append_assoc]]
  rw [hDec]
  dsimp only [pure, Except.pure]
  cases p
  congr 2
  simp only [ByteArray.size_append, Nat.add_assoc]

private theorem decodeUniPolyDeg3_canon {F : Type}
    (decF : ByteArray → Nat → Except String (F × Nat))
    (pushF : ByteArray → F → ByteArray) (bytes : ByteArray) (pos nextPos : Nat)
    (p : UniPolyDeg3 F)
    (hCan : ∀ a np x, decF bytes a = Except.ok (x, np) →
      a ≤ np ∧ np ≤ bytes.size ∧ pushF (bytes.extract 0 a) x = bytes.extract 0 np)
    (hOk : CompressedCodec.decodeUniPolyDeg3 decF bytes pos = Except.ok (p, nextPos)) :
    pos ≤ nextPos ∧ nextPos ≤ bytes.size ∧
      CompressedCodec.pushUniPolyDeg3 pushF (bytes.extract 0 pos) p = bytes.extract 0 nextPos := by
  unfold CompressedCodec.decodeUniPolyDeg3 at hOk
  dsimp only [bind, Except.bind] at hOk
  cases h1 : decF bytes pos with
  | error _ => rw [h1] at hOk; cases hOk
  | ok r1 =>
      rcases r1 with ⟨c0, pos1⟩
      rw [h1] at hOk; dsimp only at hOk
      cases h2 : decF bytes pos1 with
      | error _ => rw [h2] at hOk; cases hOk
      | ok r2 =>
          rcases r2 with ⟨c2, pos2⟩
          rw [h2] at hOk; dsimp only at hOk
          cases h3 : decF bytes pos2 with
          | error _ => rw [h3] at hOk; cases hOk
          | ok r3 =>
              rcases r3 with ⟨c3, pos3⟩
              rw [h3] at hOk; dsimp only [pure, Except.pure] at hOk
              cases hOk
              have hc1 := hCan pos pos1 c0 h1
              have hc2 := hCan pos1 pos2 c2 h2
              have hc3 := hCan pos2 nextPos c3 h3
              refine ⟨le_trans hc1.1 (le_trans hc2.1 hc3.1), hc3.2.1, ?_⟩
              unfold CompressedCodec.pushUniPolyDeg3
              dsimp only
              rw [hc1.2.2, hc2.2.2, hc3.2.2]

private theorem pushIPAProof_eq_append {Point F : Type}
    (pushPt : ByteArray → Point → ByteArray) (pushF : ByteArray → F → ByteArray)
    (hPushPt : ∀ ba x, pushPt ba x = ba ++ pushPt ByteArray.empty x)
    (hPushF : ∀ ba x, pushF ba x = ba ++ pushF ByteArray.empty x)
    (ba : ByteArray) (p : IPAProof Point F) :
    CompressedCodec.pushIPAProof pushPt pushF ba p =
      ba ++ CompressedCodec.pushIPAProof pushPt pushF ByteArray.empty p := by
  unfold CompressedCodec.pushIPAProof
  dsimp only
  rw [hPushF, hPushF, hPushPt,
    pushArrayWith_eq_append pushPt (pushPt ByteArray.empty) hPushPt,
    pushArrayWith_eq_append pushPt (pushPt ByteArray.empty) hPushPt]
  conv_rhs =>
    rw [hPushF, hPushF, hPushPt,
      pushArrayWith_eq_append pushPt (pushPt ByteArray.empty) hPushPt,
      pushArrayWith_eq_append pushPt (pushPt ByteArray.empty) hPushPt,
      byteArray_empty_append]
  simp only [byte_append_assoc]

private theorem decodeIPAProof_roundTrip {Point F : Type}
    (decPt : ByteArray → Nat → Except String (Point × Nat))
    (pushPt : ByteArray → Point → ByteArray)
    (decF : ByteArray → Nat → Except String (F × Nat))
    (pushF : ByteArray → F → ByteArray)
    (invPt : Point → Prop)
    (hPushPt : ∀ ba x, pushPt ba x = ba ++ pushPt ByteArray.empty x)
    (hPushF : ∀ ba x, pushF ba x = ba ++ pushF ByteArray.empty x)
    (hDecPt : ∀ pref suff x, invPt x →
      decPt (pref ++ pushPt ByteArray.empty x ++ suff) pref.size =
        Except.ok (x, pref.size + (pushPt ByteArray.empty x).size))
    (hDecF : ∀ pref suff x,
      decF (pref ++ pushF ByteArray.empty x ++ suff) pref.size =
        Except.ok (x, pref.size + (pushF ByteArray.empty x).size))
    (pref suff : ByteArray) (p : IPAProof Point F)
    (hL : p.L.size ≤ CompressedCodec.maxRoundArrayLen)
    (hR : p.R.size ≤ CompressedCodec.maxRoundArrayLen)
    (hOnS : invPt p.rSchnorr)
    (hOnL : ∀ i (_hi : i < p.L.size), invPt p.L[i])
    (hOnR : ∀ i (_hi : i < p.R.size), invPt p.R[i]) :
    CompressedCodec.decodeIPAProof decPt decF
        (pref ++ CompressedCodec.pushIPAProof pushPt pushF ByteArray.empty p ++ suff) pref.size =
      Except.ok (p, (pref ++ CompressedCodec.pushIPAProof pushPt pushF ByteArray.empty p).size) := by
  have hMax : CompressedCodec.maxRoundArrayLen < 2 ^ 32 := by decide
  have hB : CompressedCodec.pushIPAProof pushPt pushF ByteArray.empty p =
      CompressedCodec.pushArrayWith pushPt ByteArray.empty p.L ++
      CompressedCodec.pushArrayWith pushPt ByteArray.empty p.R ++
      pushPt ByteArray.empty p.rSchnorr ++
      pushF ByteArray.empty p.z1 ++
      pushF ByteArray.empty p.z2 := by
    unfold CompressedCodec.pushIPAProof
    dsimp only
    rw [hPushF, hPushF, hPushPt,
      pushArrayWith_eq_append pushPt (pushPt ByteArray.empty) hPushPt]
  rw [hB]
  unfold CompressedCodec.decodeIPAProof
  dsimp only [bind, Except.bind]
  rw [show pref ++ (CompressedCodec.pushArrayWith pushPt ByteArray.empty p.L ++
        CompressedCodec.pushArrayWith pushPt ByteArray.empty p.R ++
        pushPt ByteArray.empty p.rSchnorr ++ pushF ByteArray.empty p.z1 ++
        pushF ByteArray.empty p.z2) ++ suff =
      pref ++ CompressedCodec.pushArrayWith pushPt ByteArray.empty p.L ++
        (CompressedCodec.pushArrayWith pushPt ByteArray.empty p.R ++
        pushPt ByteArray.empty p.rSchnorr ++ pushF ByteArray.empty p.z1 ++
        pushF ByteArray.empty p.z2 ++ suff) by simp only [byte_append_assoc]]
  rw [decodeArrayWith_roundTrip CompressedCodec.maxRoundArrayLen "IPA.L" decPt pushPt (pushPt ByteArray.empty)
    p.L hL hMax hPushPt (fun i hi q s => hDecPt q s p.L[i] (hOnL i hi))]
  dsimp only
  rw [show pref ++ CompressedCodec.pushArrayWith pushPt ByteArray.empty p.L ++
        (CompressedCodec.pushArrayWith pushPt ByteArray.empty p.R ++
        pushPt ByteArray.empty p.rSchnorr ++ pushF ByteArray.empty p.z1 ++
        pushF ByteArray.empty p.z2 ++ suff) =
      (pref ++ CompressedCodec.pushArrayWith pushPt ByteArray.empty p.L) ++
        CompressedCodec.pushArrayWith pushPt ByteArray.empty p.R ++
        (pushPt ByteArray.empty p.rSchnorr ++ pushF ByteArray.empty p.z1 ++
        pushF ByteArray.empty p.z2 ++ suff) by simp only [byte_append_assoc]]
  rw [decodeArrayWith_roundTrip CompressedCodec.maxRoundArrayLen "IPA.R" decPt pushPt (pushPt ByteArray.empty)
    p.R hR hMax hPushPt (fun i hi q s => hDecPt q s p.R[i] (hOnR i hi))]
  dsimp only
  rw [show (pref ++ CompressedCodec.pushArrayWith pushPt ByteArray.empty p.L) ++
        CompressedCodec.pushArrayWith pushPt ByteArray.empty p.R ++
        (pushPt ByteArray.empty p.rSchnorr ++ pushF ByteArray.empty p.z1 ++
        pushF ByteArray.empty p.z2 ++ suff) =
      (pref ++ CompressedCodec.pushArrayWith pushPt ByteArray.empty p.L ++
        CompressedCodec.pushArrayWith pushPt ByteArray.empty p.R) ++
        pushPt ByteArray.empty p.rSchnorr ++
        (pushF ByteArray.empty p.z1 ++ pushF ByteArray.empty p.z2 ++ suff) by
    simp only [byte_append_assoc]]
  rw [hDecPt _ _ _ hOnS]
  dsimp only
  rw [show (pref ++ CompressedCodec.pushArrayWith pushPt ByteArray.empty p.L ++
          CompressedCodec.pushArrayWith pushPt ByteArray.empty p.R).size +
        (pushPt ByteArray.empty p.rSchnorr).size =
      (pref ++ CompressedCodec.pushArrayWith pushPt ByteArray.empty p.L ++
        CompressedCodec.pushArrayWith pushPt ByteArray.empty p.R ++
        pushPt ByteArray.empty p.rSchnorr).size from ByteArray.size_append.symm]
  rw [show (pref ++ CompressedCodec.pushArrayWith pushPt ByteArray.empty p.L ++
        CompressedCodec.pushArrayWith pushPt ByteArray.empty p.R) ++
        pushPt ByteArray.empty p.rSchnorr ++
        (pushF ByteArray.empty p.z1 ++ pushF ByteArray.empty p.z2 ++ suff) =
      (pref ++ CompressedCodec.pushArrayWith pushPt ByteArray.empty p.L ++
        CompressedCodec.pushArrayWith pushPt ByteArray.empty p.R ++
        pushPt ByteArray.empty p.rSchnorr) ++ pushF ByteArray.empty p.z1 ++
        (pushF ByteArray.empty p.z2 ++ suff) by simp only [byte_append_assoc]]
  rw [hDecF]
  dsimp only
  rw [show (pref ++ CompressedCodec.pushArrayWith pushPt ByteArray.empty p.L ++
          CompressedCodec.pushArrayWith pushPt ByteArray.empty p.R ++
          pushPt ByteArray.empty p.rSchnorr).size + (pushF ByteArray.empty p.z1).size =
      (pref ++ CompressedCodec.pushArrayWith pushPt ByteArray.empty p.L ++
        CompressedCodec.pushArrayWith pushPt ByteArray.empty p.R ++
        pushPt ByteArray.empty p.rSchnorr ++ pushF ByteArray.empty p.z1).size from
    ByteArray.size_append.symm]
  rw [show (pref ++ CompressedCodec.pushArrayWith pushPt ByteArray.empty p.L ++
        CompressedCodec.pushArrayWith pushPt ByteArray.empty p.R ++
        pushPt ByteArray.empty p.rSchnorr) ++ pushF ByteArray.empty p.z1 ++
        (pushF ByteArray.empty p.z2 ++ suff) =
      (pref ++ CompressedCodec.pushArrayWith pushPt ByteArray.empty p.L ++
        CompressedCodec.pushArrayWith pushPt ByteArray.empty p.R ++
        pushPt ByteArray.empty p.rSchnorr ++ pushF ByteArray.empty p.z1) ++
        pushF ByteArray.empty p.z2 ++ suff by simp only [byte_append_assoc]]
  rw [hDecF]
  dsimp only [pure, Except.pure]
  cases p
  congr 2
  simp only [ByteArray.size_append, Nat.add_assoc]

private theorem decodeIPAProof_canon {Point F : Type}
    (decPt : ByteArray → Nat → Except String (Point × Nat))
    (pushPt : ByteArray → Point → ByteArray)
    (decF : ByteArray → Nat → Except String (F × Nat))
    (pushF : ByteArray → F → ByteArray) (bytes : ByteArray) (pos nextPos : Nat)
    (p : IPAProof Point F)
    (hCanPt : ∀ a np x, decPt bytes a = Except.ok (x, np) →
      a ≤ np ∧ np ≤ bytes.size ∧ pushPt (bytes.extract 0 a) x = bytes.extract 0 np)
    (hCanF : ∀ a np x, decF bytes a = Except.ok (x, np) →
      a ≤ np ∧ np ≤ bytes.size ∧ pushF (bytes.extract 0 a) x = bytes.extract 0 np)
    (hOk : CompressedCodec.decodeIPAProof decPt decF bytes pos = Except.ok (p, nextPos)) :
    pos ≤ nextPos ∧ nextPos ≤ bytes.size ∧
      CompressedCodec.pushIPAProof pushPt pushF (bytes.extract 0 pos) p = bytes.extract 0 nextPos := by
  have hMax : CompressedCodec.maxRoundArrayLen < 2 ^ 32 := by decide
  unfold CompressedCodec.decodeIPAProof at hOk
  dsimp only [bind, Except.bind] at hOk
  cases h1 : CompressedCodec.decodeArrayWith CompressedCodec.maxRoundArrayLen "IPA.L" decPt bytes pos with
  | error _ => rw [h1] at hOk; cases hOk
  | ok r1 =>
      rcases r1 with ⟨L, pos1⟩; rw [h1] at hOk; dsimp only at hOk
      cases h2 : CompressedCodec.decodeArrayWith CompressedCodec.maxRoundArrayLen "IPA.R" decPt bytes pos1 with
      | error _ => rw [h2] at hOk; cases hOk
      | ok r2 =>
          rcases r2 with ⟨R, pos2⟩; rw [h2] at hOk; dsimp only at hOk
          cases h3 : decPt bytes pos2 with
          | error _ => rw [h3] at hOk; cases hOk
          | ok r3 =>
              rcases r3 with ⟨rSchnorr, pos3⟩; rw [h3] at hOk; dsimp only at hOk
              cases h4 : decF bytes pos3 with
              | error _ => rw [h4] at hOk; cases hOk
              | ok r4 =>
                  rcases r4 with ⟨z1, pos4⟩; rw [h4] at hOk; dsimp only at hOk
                  cases h5 : decF bytes pos4 with
                  | error _ => rw [h5] at hOk; cases hOk
                  | ok r5 =>
                      rcases r5 with ⟨z2, pos5⟩; rw [h5] at hOk; dsimp only [pure, Except.pure] at hOk
                      cases hOk
                      have hc1 := decodeArrayWith_canon CompressedCodec.maxRoundArrayLen "IPA.L" decPt pushPt bytes pos pos1 L hMax hCanPt h1
                      have hc2 := decodeArrayWith_canon CompressedCodec.maxRoundArrayLen "IPA.R" decPt pushPt bytes pos1 pos2 R hMax hCanPt h2
                      have hc3 := hCanPt pos2 pos3 rSchnorr h3
                      have hc4 := hCanF pos3 pos4 z1 h4
                      have hc5 := hCanF pos4 nextPos z2 h5
                      refine ⟨le_trans hc1.1 (le_trans hc2.1 (le_trans hc3.1 (le_trans hc4.1 hc5.1))), hc5.2.1, ?_⟩
                      unfold CompressedCodec.pushIPAProof; dsimp only
                      rw [hc1.2.2, hc2.2.2, hc3.2.2, hc4.2.2, hc5.2.2]

private theorem pushRelaxedR1CSSNARK_eq_append {Point F : Type}
    (pushPt : ByteArray → Point → ByteArray) (pushF : ByteArray → F → ByteArray)
    (hPushPt : ∀ ba x, pushPt ba x = ba ++ pushPt ByteArray.empty x)
    (hPushF : ∀ ba x, pushF ba x = ba ++ pushF ByteArray.empty x)
    (ba : ByteArray) (s : RelaxedR1CSSNARK Point F) :
    CompressedCodec.pushRelaxedR1CSSNARK pushPt pushF ba s =
      ba ++ CompressedCodec.pushRelaxedR1CSSNARK pushPt pushF ByteArray.empty s := by
  have hp2 := pushUniPolyDeg2_eq_append pushF hPushF
  have hp3 := pushUniPolyDeg3_eq_append pushF hPushF
  unfold CompressedCodec.pushRelaxedR1CSSNARK; dsimp only
  rw [pushIPAProof_eq_append pushPt pushF hPushPt hPushF, hPushF, hPushF,
    pushArrayWith_eq_append _ _ hp2, hPushF, pushArrayWith_eq_append _ _ hp2,
    hPushF, hPushF, hPushF, hPushF, pushArrayWith_eq_append _ _ hp3]
  conv_rhs =>
    rw [pushIPAProof_eq_append pushPt pushF hPushPt hPushF, hPushF, hPushF,
      pushArrayWith_eq_append _ _ hp2, hPushF, pushArrayWith_eq_append _ _ hp2,
      hPushF, hPushF, hPushF, hPushF, pushArrayWith_eq_append _ _ hp3,
      byteArray_empty_append]
  simp only [byte_append_assoc]

private theorem decodeRelaxedR1CSSNARK_roundTrip {Point F : Type}
    (decPt : ByteArray → Nat → Except String (Point × Nat))
    (pushPt : ByteArray → Point → ByteArray)
    (decF : ByteArray → Nat → Except String (F × Nat))
    (pushF : ByteArray → F → ByteArray)
    (invPt : Point → Prop)
    (hPushPt : ∀ ba x, pushPt ba x = ba ++ pushPt ByteArray.empty x)
    (hPushF : ∀ ba x, pushF ba x = ba ++ pushF ByteArray.empty x)
    (hDecPt : ∀ pref suff x, invPt x →
      decPt (pref ++ pushPt ByteArray.empty x ++ suff) pref.size =
        Except.ok (x, pref.size + (pushPt ByteArray.empty x).size))
    (hDecF : ∀ pref suff x,
      decF (pref ++ pushF ByteArray.empty x ++ suff) pref.size =
        Except.ok (x, pref.size + (pushF ByteArray.empty x).size))
    (pref suff : ByteArray) (s : RelaxedR1CSSNARK Point F)
    (hOut : s.outerProof.polys.size ≤ CompressedCodec.maxRoundArrayLen)
    (hIn : s.innerProof.polys.size ≤ CompressedCodec.maxRoundArrayLen)
    (hBat : s.batchProof.polys.size ≤ CompressedCodec.maxRoundArrayLen)
    (hL : s.ipaProof.L.size ≤ CompressedCodec.maxRoundArrayLen)
    (hR : s.ipaProof.R.size ≤ CompressedCodec.maxRoundArrayLen)
    (hOnS : invPt s.ipaProof.rSchnorr)
    (hOnL : ∀ i (_hi : i < s.ipaProof.L.size), invPt s.ipaProof.L[i])
    (hOnR : ∀ i (_hi : i < s.ipaProof.R.size), invPt s.ipaProof.R[i]) :
    CompressedCodec.decodeRelaxedR1CSSNARK decPt decF
        (pref ++ CompressedCodec.pushRelaxedR1CSSNARK pushPt pushF ByteArray.empty s ++ suff) pref.size =
      Except.ok (s, (pref ++ CompressedCodec.pushRelaxedR1CSSNARK pushPt pushF ByteArray.empty s).size) := by
  have hMax : CompressedCodec.maxRoundArrayLen < 2 ^ 32 := by decide
  have hp2 := pushUniPolyDeg2_eq_append pushF hPushF
  have hp3 := pushUniPolyDeg3_eq_append pushF hPushF
  have hd2 := decodeUniPolyDeg2_roundTrip decF pushF hPushF hDecF
  have hd3 := decodeUniPolyDeg3_roundTrip decF pushF hPushF hDecF
  have hB : CompressedCodec.pushRelaxedR1CSSNARK pushPt pushF ByteArray.empty s =
      CompressedCodec.pushArrayWith (CompressedCodec.pushUniPolyDeg3 pushF) ByteArray.empty s.outerProof.polys ++
      pushF ByteArray.empty s.vA ++ pushF ByteArray.empty s.vB ++
      pushF ByteArray.empty s.vC ++ pushF ByteArray.empty s.vE ++
      CompressedCodec.pushArrayWith (CompressedCodec.pushUniPolyDeg2 pushF) ByteArray.empty s.innerProof.polys ++
      pushF ByteArray.empty s.vW ++
      CompressedCodec.pushArrayWith (CompressedCodec.pushUniPolyDeg2 pushF) ByteArray.empty s.batchProof.polys ++
      pushF ByteArray.empty s.wU ++ pushF ByteArray.empty s.eU ++
      CompressedCodec.pushIPAProof pushPt pushF ByteArray.empty s.ipaProof := by
    unfold CompressedCodec.pushRelaxedR1CSSNARK; dsimp only
    rw [pushIPAProof_eq_append pushPt pushF hPushPt hPushF, hPushF, hPushF,
      pushArrayWith_eq_append _ _ hp2, hPushF, pushArrayWith_eq_append _ _ hp2,
      hPushF, hPushF, hPushF, hPushF]
  rw [hB]
  unfold CompressedCodec.decodeRelaxedR1CSSNARK
  dsimp only [bind, Except.bind]
  -- 1. outerProof.polys
  rw [show pref ++ _ ++ suff =
      pref ++ CompressedCodec.pushArrayWith (CompressedCodec.pushUniPolyDeg3 pushF) ByteArray.empty s.outerProof.polys ++
        (pushF ByteArray.empty s.vA ++ pushF ByteArray.empty s.vB ++ pushF ByteArray.empty s.vC ++
        pushF ByteArray.empty s.vE ++
        CompressedCodec.pushArrayWith (CompressedCodec.pushUniPolyDeg2 pushF) ByteArray.empty s.innerProof.polys ++
        pushF ByteArray.empty s.vW ++
        CompressedCodec.pushArrayWith (CompressedCodec.pushUniPolyDeg2 pushF) ByteArray.empty s.batchProof.polys ++
        pushF ByteArray.empty s.wU ++ pushF ByteArray.empty s.eU ++
        CompressedCodec.pushIPAProof pushPt pushF ByteArray.empty s.ipaProof ++ suff) by
    simp only [byte_append_assoc]]
  rw [decodeArrayWith_roundTrip CompressedCodec.maxRoundArrayLen "outerProof.polys"
    (CompressedCodec.decodeUniPolyDeg3 decF) (CompressedCodec.pushUniPolyDeg3 pushF)
    (CompressedCodec.pushUniPolyDeg3 pushF ByteArray.empty) s.outerProof.polys hOut hMax hp3
    (fun i _ p0 s0 => by rw [← ByteArray.size_append]; exact hd3 p0 s0 s.outerProof.polys[i])]
  dsimp only
  -- 2. vA
  let p1 := pref ++ CompressedCodec.pushArrayWith (CompressedCodec.pushUniPolyDeg3 pushF) ByteArray.empty s.outerProof.polys
  rw [show pref ++ CompressedCodec.pushArrayWith (CompressedCodec.pushUniPolyDeg3 pushF) ByteArray.empty s.outerProof.polys ++
        (pushF ByteArray.empty s.vA ++ pushF ByteArray.empty s.vB ++ pushF ByteArray.empty s.vC ++
        pushF ByteArray.empty s.vE ++
        CompressedCodec.pushArrayWith (CompressedCodec.pushUniPolyDeg2 pushF) ByteArray.empty s.innerProof.polys ++
        pushF ByteArray.empty s.vW ++
        CompressedCodec.pushArrayWith (CompressedCodec.pushUniPolyDeg2 pushF) ByteArray.empty s.batchProof.polys ++
        pushF ByteArray.empty s.wU ++ pushF ByteArray.empty s.eU ++
        CompressedCodec.pushIPAProof pushPt pushF ByteArray.empty s.ipaProof ++ suff) =
      p1 ++ pushF ByteArray.empty s.vA ++
        (pushF ByteArray.empty s.vB ++ pushF ByteArray.empty s.vC ++ pushF ByteArray.empty s.vE ++
        CompressedCodec.pushArrayWith (CompressedCodec.pushUniPolyDeg2 pushF) ByteArray.empty s.innerProof.polys ++
        pushF ByteArray.empty s.vW ++
        CompressedCodec.pushArrayWith (CompressedCodec.pushUniPolyDeg2 pushF) ByteArray.empty s.batchProof.polys ++
        pushF ByteArray.empty s.wU ++ pushF ByteArray.empty s.eU ++
        CompressedCodec.pushIPAProof pushPt pushF ByteArray.empty s.ipaProof ++ suff) by
    simp only [p1, byte_append_assoc]]
  rw [hDecF]; dsimp only
  -- 3. vB
  let p2 := p1 ++ pushF ByteArray.empty s.vA
  rw [show p1.size + (pushF ByteArray.empty s.vA).size = p2.size from ByteArray.size_append.symm]
  rw [show p1 ++ pushF ByteArray.empty s.vA ++ _ = p2 ++ pushF ByteArray.empty s.vB ++
      (pushF ByteArray.empty s.vC ++ pushF ByteArray.empty s.vE ++
      CompressedCodec.pushArrayWith (CompressedCodec.pushUniPolyDeg2 pushF) ByteArray.empty s.innerProof.polys ++
      pushF ByteArray.empty s.vW ++
      CompressedCodec.pushArrayWith (CompressedCodec.pushUniPolyDeg2 pushF) ByteArray.empty s.batchProof.polys ++
      pushF ByteArray.empty s.wU ++ pushF ByteArray.empty s.eU ++
      CompressedCodec.pushIPAProof pushPt pushF ByteArray.empty s.ipaProof ++ suff) by
    simp only [p2, byte_append_assoc]]
  rw [hDecF]; dsimp only
  -- 4. vC
  let p3 := p2 ++ pushF ByteArray.empty s.vB
  rw [show p2.size + (pushF ByteArray.empty s.vB).size = p3.size from ByteArray.size_append.symm]
  rw [show p2 ++ pushF ByteArray.empty s.vB ++ _ = p3 ++ pushF ByteArray.empty s.vC ++
      (pushF ByteArray.empty s.vE ++
      CompressedCodec.pushArrayWith (CompressedCodec.pushUniPolyDeg2 pushF) ByteArray.empty s.innerProof.polys ++
      pushF ByteArray.empty s.vW ++
      CompressedCodec.pushArrayWith (CompressedCodec.pushUniPolyDeg2 pushF) ByteArray.empty s.batchProof.polys ++
      pushF ByteArray.empty s.wU ++ pushF ByteArray.empty s.eU ++
      CompressedCodec.pushIPAProof pushPt pushF ByteArray.empty s.ipaProof ++ suff) by
    simp only [p3, byte_append_assoc]]
  rw [hDecF]; dsimp only
  -- 5. vE
  let p4 := p3 ++ pushF ByteArray.empty s.vC
  rw [show p3.size + (pushF ByteArray.empty s.vC).size = p4.size from ByteArray.size_append.symm]
  rw [show p3 ++ pushF ByteArray.empty s.vC ++ _ = p4 ++ pushF ByteArray.empty s.vE ++
      (CompressedCodec.pushArrayWith (CompressedCodec.pushUniPolyDeg2 pushF) ByteArray.empty s.innerProof.polys ++
      pushF ByteArray.empty s.vW ++
      CompressedCodec.pushArrayWith (CompressedCodec.pushUniPolyDeg2 pushF) ByteArray.empty s.batchProof.polys ++
      pushF ByteArray.empty s.wU ++ pushF ByteArray.empty s.eU ++
      CompressedCodec.pushIPAProof pushPt pushF ByteArray.empty s.ipaProof ++ suff) by
    simp only [p4, byte_append_assoc]]
  rw [hDecF]; dsimp only
  -- 6. innerProof.polys
  let p5 := p4 ++ pushF ByteArray.empty s.vE
  rw [show p4.size + (pushF ByteArray.empty s.vE).size = p5.size from ByteArray.size_append.symm]
  rw [show p4 ++ pushF ByteArray.empty s.vE ++ _ =
      p5 ++ CompressedCodec.pushArrayWith (CompressedCodec.pushUniPolyDeg2 pushF) ByteArray.empty s.innerProof.polys ++
      (pushF ByteArray.empty s.vW ++
      CompressedCodec.pushArrayWith (CompressedCodec.pushUniPolyDeg2 pushF) ByteArray.empty s.batchProof.polys ++
      pushF ByteArray.empty s.wU ++ pushF ByteArray.empty s.eU ++
      CompressedCodec.pushIPAProof pushPt pushF ByteArray.empty s.ipaProof ++ suff) by
    simp only [p5, byte_append_assoc]]
  rw [decodeArrayWith_roundTrip CompressedCodec.maxRoundArrayLen "innerProof.polys"
    (CompressedCodec.decodeUniPolyDeg2 decF) (CompressedCodec.pushUniPolyDeg2 pushF)
    (CompressedCodec.pushUniPolyDeg2 pushF ByteArray.empty) s.innerProof.polys hIn hMax hp2
    (fun i _ p0 s0 => by rw [← ByteArray.size_append]; exact hd2 p0 s0 s.innerProof.polys[i])]
  dsimp only
  -- 7. vW
  let p6 := p5 ++ CompressedCodec.pushArrayWith (CompressedCodec.pushUniPolyDeg2 pushF) ByteArray.empty s.innerProof.polys
  rw [show p5 ++ CompressedCodec.pushArrayWith (CompressedCodec.pushUniPolyDeg2 pushF) ByteArray.empty s.innerProof.polys ++ _ =
      p6 ++ pushF ByteArray.empty s.vW ++
      (CompressedCodec.pushArrayWith (CompressedCodec.pushUniPolyDeg2 pushF) ByteArray.empty s.batchProof.polys ++
      pushF ByteArray.empty s.wU ++ pushF ByteArray.empty s.eU ++
      CompressedCodec.pushIPAProof pushPt pushF ByteArray.empty s.ipaProof ++ suff) by
    simp only [p6, byte_append_assoc]]
  rw [hDecF]; dsimp only
  -- 8. batchProof.polys
  let p7 := p6 ++ pushF ByteArray.empty s.vW
  rw [show p6.size + (pushF ByteArray.empty s.vW).size = p7.size from ByteArray.size_append.symm]
  rw [show p6 ++ pushF ByteArray.empty s.vW ++ _ =
      p7 ++ CompressedCodec.pushArrayWith (CompressedCodec.pushUniPolyDeg2 pushF) ByteArray.empty s.batchProof.polys ++
      (pushF ByteArray.empty s.wU ++ pushF ByteArray.empty s.eU ++
      CompressedCodec.pushIPAProof pushPt pushF ByteArray.empty s.ipaProof ++ suff) by
    simp only [p7, byte_append_assoc]]
  rw [decodeArrayWith_roundTrip CompressedCodec.maxRoundArrayLen "batchProof.polys"
    (CompressedCodec.decodeUniPolyDeg2 decF) (CompressedCodec.pushUniPolyDeg2 pushF)
    (CompressedCodec.pushUniPolyDeg2 pushF ByteArray.empty) s.batchProof.polys hBat hMax hp2
    (fun i _ p0 s0 => by rw [← ByteArray.size_append]; exact hd2 p0 s0 s.batchProof.polys[i])]
  dsimp only
  -- 9. wU
  let p8 := p7 ++ CompressedCodec.pushArrayWith (CompressedCodec.pushUniPolyDeg2 pushF) ByteArray.empty s.batchProof.polys
  rw [show p7 ++ CompressedCodec.pushArrayWith (CompressedCodec.pushUniPolyDeg2 pushF) ByteArray.empty s.batchProof.polys ++ _ =
      p8 ++ pushF ByteArray.empty s.wU ++
      (pushF ByteArray.empty s.eU ++ CompressedCodec.pushIPAProof pushPt pushF ByteArray.empty s.ipaProof ++ suff) by
    simp only [p8, byte_append_assoc]]
  rw [hDecF]; dsimp only
  -- 10. eU
  let p9 := p8 ++ pushF ByteArray.empty s.wU
  rw [show p8.size + (pushF ByteArray.empty s.wU).size = p9.size from ByteArray.size_append.symm]
  rw [show p8 ++ pushF ByteArray.empty s.wU ++ _ =
      p9 ++ pushF ByteArray.empty s.eU ++
      (CompressedCodec.pushIPAProof pushPt pushF ByteArray.empty s.ipaProof ++ suff) by
    simp only [p9, byte_append_assoc]]
  rw [hDecF]; dsimp only
  -- 11. ipaProof
  let p10 := p9 ++ pushF ByteArray.empty s.eU
  rw [show p9.size + (pushF ByteArray.empty s.eU).size = p10.size from ByteArray.size_append.symm]
  rw [show p9 ++ pushF ByteArray.empty s.eU ++ _ =
      p10 ++ CompressedCodec.pushIPAProof pushPt pushF ByteArray.empty s.ipaProof ++ suff by
    simp only [p10, byte_append_assoc]]
  rw [decodeIPAProof_roundTrip decPt pushPt decF pushF invPt hPushPt hPushF hDecPt hDecF p10 suff s.ipaProof
    hL hR hOnS hOnL hOnR]
  dsimp only [pure, Except.pure]
  cases s with
  | mk outerP _ _ _ _ innerP _ batchP _ _ _ =>
    cases outerP; cases innerP; cases batchP
    congr 2; congr 1; simp only [p1, p2, p3, p4, p5, p6, p7, p8, p9, p10, byte_append_assoc]

private theorem decodeRelaxedR1CSSNARK_canon {Point F : Type}
    (decPt : ByteArray → Nat → Except String (Point × Nat))
    (pushPt : ByteArray → Point → ByteArray)
    (decF : ByteArray → Nat → Except String (F × Nat))
    (pushF : ByteArray → F → ByteArray) (bytes : ByteArray) (pos nextPos : Nat)
    (s : RelaxedR1CSSNARK Point F)
    (hCanPt : ∀ a np x, decPt bytes a = Except.ok (x, np) →
      a ≤ np ∧ np ≤ bytes.size ∧ pushPt (bytes.extract 0 a) x = bytes.extract 0 np)
    (hCanF : ∀ a np x, decF bytes a = Except.ok (x, np) →
      a ≤ np ∧ np ≤ bytes.size ∧ pushF (bytes.extract 0 a) x = bytes.extract 0 np)
    (hOk : CompressedCodec.decodeRelaxedR1CSSNARK decPt decF bytes pos = Except.ok (s, nextPos)) :
    pos ≤ nextPos ∧ nextPos ≤ bytes.size ∧
      CompressedCodec.pushRelaxedR1CSSNARK pushPt pushF (bytes.extract 0 pos) s =
        bytes.extract 0 nextPos := by
  have hMax : CompressedCodec.maxRoundArrayLen < 2 ^ 32 := by decide
  unfold CompressedCodec.decodeRelaxedR1CSSNARK at hOk
  dsimp only [bind, Except.bind] at hOk
  cases h1 : (CompressedCodec.decodeArrayWith CompressedCodec.maxRoundArrayLen "outerProof.polys"
      (CompressedCodec.decodeUniPolyDeg3 decF) bytes pos) with
  | error _ => rw [h1] at hOk; cases hOk
  | ok r1 => rcases r1 with ⟨outerPolys, pos1⟩; rw [h1] at hOk; dsimp only at hOk; cases h2 : decF bytes pos1 with
  | error _ => rw [h2] at hOk; cases hOk
  | ok r2 => rcases r2 with ⟨vA, pos2⟩; rw [h2] at hOk; dsimp only at hOk; cases h3 : decF bytes pos2 with
  | error _ => rw [h3] at hOk; cases hOk
  | ok r3 => rcases r3 with ⟨vB, pos3⟩; rw [h3] at hOk; dsimp only at hOk; cases h4 : decF bytes pos3 with
  | error _ => rw [h4] at hOk; cases hOk
  | ok r4 => rcases r4 with ⟨vC, pos4⟩; rw [h4] at hOk; dsimp only at hOk; cases h5 : decF bytes pos4 with
  | error _ => rw [h5] at hOk; cases hOk
  | ok r5 => rcases r5 with ⟨vE, pos5⟩; rw [h5] at hOk; dsimp only at hOk; cases h6 : (CompressedCodec.decodeArrayWith
      CompressedCodec.maxRoundArrayLen "innerProof.polys" (CompressedCodec.decodeUniPolyDeg2 decF) bytes pos5) with
  | error _ => rw [h6] at hOk; cases hOk
  | ok r6 => rcases r6 with ⟨innerPolys, pos6⟩; rw [h6] at hOk; dsimp only at hOk; cases h7 : decF bytes pos6 with
  | error _ => rw [h7] at hOk; cases hOk
  | ok r7 => rcases r7 with ⟨vW, pos7⟩; rw [h7] at hOk; dsimp only at hOk; cases h8 : (CompressedCodec.decodeArrayWith
      CompressedCodec.maxRoundArrayLen "batchProof.polys" (CompressedCodec.decodeUniPolyDeg2 decF) bytes pos7) with
  | error _ => rw [h8] at hOk; cases hOk
  | ok r8 => rcases r8 with ⟨batchPolys, pos8⟩; rw [h8] at hOk; dsimp only at hOk; cases h9 : decF bytes pos8 with
  | error _ => rw [h9] at hOk; cases hOk
  | ok r9 => rcases r9 with ⟨wU, pos9⟩; rw [h9] at hOk; dsimp only at hOk; cases h10 : decF bytes pos9 with
  | error _ => rw [h10] at hOk; cases hOk
  | ok r10 => rcases r10 with ⟨eU, pos10⟩; rw [h10] at hOk; dsimp only at hOk; cases h11 : CompressedCodec.decodeIPAProof decPt decF bytes pos10 with
  | error _ => rw [h11] at hOk; cases hOk
  | ok r11 =>
      rcases r11 with ⟨ipaProof, pos11⟩; rw [h11] at hOk; dsimp only [pure, Except.pure] at hOk; cases hOk
      have hc1 := decodeArrayWith_canon CompressedCodec.maxRoundArrayLen "outerProof.polys"
        (CompressedCodec.decodeUniPolyDeg3 decF) (CompressedCodec.pushUniPolyDeg3 pushF) bytes pos pos1
        outerPolys hMax (fun a np x hx => decodeUniPolyDeg3_canon decF pushF bytes a np x hCanF hx) h1
      have hc2 := hCanF pos1 pos2 vA h2
      have hc3 := hCanF pos2 pos3 vB h3
      have hc4 := hCanF pos3 pos4 vC h4
      have hc5 := hCanF pos4 pos5 vE h5
      have hc6 := decodeArrayWith_canon CompressedCodec.maxRoundArrayLen "innerProof.polys"
        (CompressedCodec.decodeUniPolyDeg2 decF) (CompressedCodec.pushUniPolyDeg2 pushF) bytes pos5 pos6
        innerPolys hMax (fun a np x hx => decodeUniPolyDeg2_canon decF pushF bytes a np x hCanF hx) h6
      have hc7 := hCanF pos6 pos7 vW h7
      have hc8 := decodeArrayWith_canon CompressedCodec.maxRoundArrayLen "batchProof.polys"
        (CompressedCodec.decodeUniPolyDeg2 decF) (CompressedCodec.pushUniPolyDeg2 pushF) bytes pos7 pos8
        batchPolys hMax (fun a np x hx => decodeUniPolyDeg2_canon decF pushF bytes a np x hCanF hx) h8
      have hc9 := hCanF pos8 pos9 wU h9
      have hc10 := hCanF pos9 pos10 eU h10
      have hc11 := decodeIPAProof_canon decPt pushPt decF pushF bytes pos10 nextPos ipaProof hCanPt hCanF h11
      refine ⟨le_trans hc1.1 (le_trans hc2.1 (le_trans hc3.1 (le_trans hc4.1 (le_trans hc5.1
        (le_trans hc6.1 (le_trans hc7.1 (le_trans hc8.1 (le_trans hc9.1 (le_trans hc10.1 hc11.1))))))))),
        hc11.2.1, ?_⟩
      unfold CompressedCodec.pushRelaxedR1CSSNARK; dsimp only
      rw [hc1.2.2, hc2.2.2, hc3.2.2, hc4.2.2, hc5.2.2, hc6.2.2, hc7.2.2, hc8.2.2, hc9.2.2, hc10.2.2, hc11.2.2]

private theorem pushPallasRelaxedInst_eq_append (ba : ByteArray) (u : Pallas.RelaxedR1CSInstance) :
    CompressedCodec.pushPallasRelaxedInst ba u =
      ba ++ CompressedCodec.pushPallasRelaxedInst ByteArray.empty u := by
  unfold CompressedCodec.pushPallasRelaxedInst; dsimp only
  rw [pushArrayWith_eq_append CompressedCodec.pushVestaFp32 (CompressedCodec.pushVestaFp32 ByteArray.empty)
      pushVestaFp32_eq_append, pushVestaFp32_eq_append, pushPallasAffine33_eq_append, pushPallasAffine33_eq_append]
  conv_rhs =>
    rw [pushArrayWith_eq_append CompressedCodec.pushVestaFp32 (CompressedCodec.pushVestaFp32 ByteArray.empty)
        pushVestaFp32_eq_append, pushVestaFp32_eq_append, pushPallasAffine33_eq_append, pushPallasAffine33_eq_append,
        byteArray_empty_append]
  simp only [byte_append_assoc]

private theorem decodePallasRelaxedInst_roundTrip (pref suff : ByteArray) (u : Pallas.RelaxedR1CSInstance)
    (hW : u.commW.isOnCurve = true) (hE : u.commE.isOnCurve = true)
    (hX : u.x.size ≤ CompressedCodec.maxPublicIOLen) :
    CompressedCodec.decodePallasRelaxedInst
        (pref ++ CompressedCodec.pushPallasRelaxedInst ByteArray.empty u ++ suff) pref.size =
      Except.ok (u, (pref ++ CompressedCodec.pushPallasRelaxedInst ByteArray.empty u).size) := by
  have hMax : CompressedCodec.maxPublicIOLen < 2 ^ 32 := by decide
  have hB : CompressedCodec.pushPallasRelaxedInst ByteArray.empty u =
      CompressedCodec.pushPallasAffine33 ByteArray.empty u.commW ++
      CompressedCodec.pushPallasAffine33 ByteArray.empty u.commE ++
      CompressedCodec.pushVestaFp32 ByteArray.empty u.u ++
      CompressedCodec.pushArrayWith CompressedCodec.pushVestaFp32 ByteArray.empty u.x := by
    unfold CompressedCodec.pushPallasRelaxedInst; dsimp only
    rw [pushArrayWith_eq_append CompressedCodec.pushVestaFp32 (CompressedCodec.pushVestaFp32 ByteArray.empty)
        pushVestaFp32_eq_append, pushVestaFp32_eq_append, pushPallasAffine33_eq_append,
        pushPallasAffine33_eq_append ByteArray.empty, byteArray_empty_append]
  rw [hB]
  unfold CompressedCodec.decodePallasRelaxedInst; dsimp only [bind, Except.bind]
  rw [show pref ++ _ ++ suff = pref ++ CompressedCodec.pushPallasAffine33 ByteArray.empty u.commW ++
      (CompressedCodec.pushPallasAffine33 ByteArray.empty u.commE ++ CompressedCodec.pushVestaFp32 ByteArray.empty u.u ++
      CompressedCodec.pushArrayWith CompressedCodec.pushVestaFp32 ByteArray.empty u.x ++ suff) by
    simp only [byte_append_assoc]]
  rw [decodePallasAffine33At_roundTrip _ _ _ hW]; dsimp only
  let p1 := pref ++ CompressedCodec.pushPallasAffine33 ByteArray.empty u.commW
  rw [show pref.size + 33 = p1.size from by
    simp only [p1, ByteArray.size_append, pushPallasAffine33_empty_size]]
  rw [show pref ++ CompressedCodec.pushPallasAffine33 ByteArray.empty u.commW ++ _ =
      p1 ++ CompressedCodec.pushPallasAffine33 ByteArray.empty u.commE ++
      (CompressedCodec.pushVestaFp32 ByteArray.empty u.u ++
      CompressedCodec.pushArrayWith CompressedCodec.pushVestaFp32 ByteArray.empty u.x ++ suff) by
    simp only [p1, byte_append_assoc]]
  rw [decodePallasAffine33At_roundTrip _ _ _ hE]; dsimp only
  let p2 := p1 ++ CompressedCodec.pushPallasAffine33 ByteArray.empty u.commE
  rw [show p1.size + 33 = p2.size from by
    simp only [p2, ByteArray.size_append, pushPallasAffine33_empty_size]]
  rw [show p1 ++ CompressedCodec.pushPallasAffine33 ByteArray.empty u.commE ++ _ =
      p2 ++ CompressedCodec.pushVestaFp32 ByteArray.empty u.u ++
      (CompressedCodec.pushArrayWith CompressedCodec.pushVestaFp32 ByteArray.empty u.x ++ suff) by
    simp only [p2, byte_append_assoc]]
  rw [decodeVestaFp32At_roundTrip]; dsimp only
  let p3 := p2 ++ CompressedCodec.pushVestaFp32 ByteArray.empty u.u
  rw [show p2.size + 32 = p3.size from by
    simp only [p3, ByteArray.size_append, pushVestaFp32_empty_size]]
  rw [show p2 ++ CompressedCodec.pushVestaFp32 ByteArray.empty u.u ++ _ =
      p3 ++ CompressedCodec.pushArrayWith CompressedCodec.pushVestaFp32 ByteArray.empty u.x ++ suff by
    simp only [p3, byte_append_assoc]]
  rw [decodeArrayWith_roundTrip CompressedCodec.maxPublicIOLen "Pallas.RelaxedR1CSInstance.x"
    decodeVestaFp32At CompressedCodec.pushVestaFp32 (CompressedCodec.pushVestaFp32 ByteArray.empty)
    u.x hX hMax pushVestaFp32_eq_append (fun i _ p s => by rw [pushVestaFp32_empty_size]; exact decodeVestaFp32At_roundTrip p s u.x[i])]
  dsimp only [pure, Except.pure]; cases u; congr 2; congr 1; simp only [p1, p2, p3, byte_append_assoc]

private theorem decodePallasRelaxedInst_canon (bytes : ByteArray) (pos nextPos : Nat)
    (u : Pallas.RelaxedR1CSInstance)
    (hOk : CompressedCodec.decodePallasRelaxedInst bytes pos = Except.ok (u, nextPos)) :
    pos ≤ nextPos ∧ nextPos ≤ bytes.size ∧
      CompressedCodec.pushPallasRelaxedInst (bytes.extract 0 pos) u = bytes.extract 0 nextPos := by
  have hMax : CompressedCodec.maxPublicIOLen < 2 ^ 32 := by decide
  unfold CompressedCodec.decodePallasRelaxedInst at hOk; dsimp only [bind, Except.bind] at hOk
  cases h1 : decodePallasAffine33At bytes pos with
  | error _ => rw [h1] at hOk; cases hOk
  | ok r1 => rcases r1 with ⟨commW, pos1⟩; rw [h1] at hOk; dsimp only at hOk; cases h2 : decodePallasAffine33At bytes pos1 with
  | error _ => rw [h2] at hOk; cases hOk
  | ok r2 => rcases r2 with ⟨commE, pos2⟩; rw [h2] at hOk; dsimp only at hOk; cases h3 : decodeVestaFp32At bytes pos2 with
  | error _ => rw [h3] at hOk; cases hOk
  | ok r3 => rcases r3 with ⟨uu, pos3⟩; rw [h3] at hOk; dsimp only at hOk; cases h4 : (CompressedCodec.decodeArrayWith
      CompressedCodec.maxPublicIOLen "Pallas.RelaxedR1CSInstance.x" decodeVestaFp32At bytes pos3) with
  | error _ => rw [h4] at hOk; cases hOk
  | ok r4 =>
      rcases r4 with ⟨x, pos4⟩; rw [h4] at hOk; dsimp only [pure, Except.pure] at hOk; cases hOk
      have hc1 := decodePallasAffine33At_canon bytes pos pos1 commW h1
      have hc2 := decodePallasAffine33At_canon bytes pos1 pos2 commE h2
      have hc3 := decodeVestaFp32At_canon bytes pos2 pos3 uu h3
      have hc4 := decodeArrayWith_canon CompressedCodec.maxPublicIOLen "Pallas.RelaxedR1CSInstance.x"
        decodeVestaFp32At CompressedCodec.pushVestaFp32 bytes pos3 nextPos x hMax
        (fun a np v hv => have hc := decodeVestaFp32At_canon bytes a np v hv; ⟨by omega, by omega, by rw [← hc.1] at hc; exact hc.2.2⟩) h4
      refine ⟨by omega, hc4.2.1, ?_⟩
      unfold CompressedCodec.pushPallasRelaxedInst; dsimp only
      rw [hc1.2.2, ← hc1.1, hc2.2.2, ← hc2.1, hc3.2.2, ← hc3.1, hc4.2.2]

private theorem pushVestaRelaxedInst_eq_append (ba : ByteArray) (u : Vesta.RelaxedR1CSInstance) :
    CompressedCodec.pushVestaRelaxedInst ba u =
      ba ++ CompressedCodec.pushVestaRelaxedInst ByteArray.empty u := by
  unfold CompressedCodec.pushVestaRelaxedInst; dsimp only
  rw [pushArrayWith_eq_append CompressedCodec.pushPallasFp32 (CompressedCodec.pushPallasFp32 ByteArray.empty)
      pushPallasFp32_eq_append, pushPallasFp32_eq_append, pushVestaAffine33_eq_append, pushVestaAffine33_eq_append]
  conv_rhs =>
    rw [pushArrayWith_eq_append CompressedCodec.pushPallasFp32 (CompressedCodec.pushPallasFp32 ByteArray.empty)
        pushPallasFp32_eq_append, pushPallasFp32_eq_append, pushVestaAffine33_eq_append, pushVestaAffine33_eq_append,
        byteArray_empty_append]
  simp only [byte_append_assoc]

private theorem decodeVestaRelaxedInst_roundTrip (pref suff : ByteArray) (u : Vesta.RelaxedR1CSInstance)
    (hW : u.commW.isOnCurve = true) (hE : u.commE.isOnCurve = true)
    (hX : u.x.size ≤ CompressedCodec.maxPublicIOLen) :
    CompressedCodec.decodeVestaRelaxedInst
        (pref ++ CompressedCodec.pushVestaRelaxedInst ByteArray.empty u ++ suff) pref.size =
      Except.ok (u, (pref ++ CompressedCodec.pushVestaRelaxedInst ByteArray.empty u).size) := by
  have hMax : CompressedCodec.maxPublicIOLen < 2 ^ 32 := by decide
  have hB : CompressedCodec.pushVestaRelaxedInst ByteArray.empty u =
      CompressedCodec.pushVestaAffine33 ByteArray.empty u.commW ++
      CompressedCodec.pushVestaAffine33 ByteArray.empty u.commE ++
      CompressedCodec.pushPallasFp32 ByteArray.empty u.u ++
      CompressedCodec.pushArrayWith CompressedCodec.pushPallasFp32 ByteArray.empty u.x := by
    unfold CompressedCodec.pushVestaRelaxedInst; dsimp only
    rw [pushArrayWith_eq_append CompressedCodec.pushPallasFp32 (CompressedCodec.pushPallasFp32 ByteArray.empty)
        pushPallasFp32_eq_append, pushPallasFp32_eq_append, pushVestaAffine33_eq_append,
        pushVestaAffine33_eq_append ByteArray.empty, byteArray_empty_append]
  rw [hB]
  unfold CompressedCodec.decodeVestaRelaxedInst; dsimp only [bind, Except.bind]
  rw [show pref ++ _ ++ suff = pref ++ CompressedCodec.pushVestaAffine33 ByteArray.empty u.commW ++
      (CompressedCodec.pushVestaAffine33 ByteArray.empty u.commE ++ CompressedCodec.pushPallasFp32 ByteArray.empty u.u ++
      CompressedCodec.pushArrayWith CompressedCodec.pushPallasFp32 ByteArray.empty u.x ++ suff) by
    simp only [byte_append_assoc]]
  rw [decodeVestaAffine33At_roundTrip _ _ _ hW]; dsimp only
  let p1 := pref ++ CompressedCodec.pushVestaAffine33 ByteArray.empty u.commW
  rw [show pref.size + 33 = p1.size from by
    simp only [p1, ByteArray.size_append, pushVestaAffine33_empty_size]]
  rw [show pref ++ CompressedCodec.pushVestaAffine33 ByteArray.empty u.commW ++ _ =
      p1 ++ CompressedCodec.pushVestaAffine33 ByteArray.empty u.commE ++
      (CompressedCodec.pushPallasFp32 ByteArray.empty u.u ++
      CompressedCodec.pushArrayWith CompressedCodec.pushPallasFp32 ByteArray.empty u.x ++ suff) by
    simp only [p1, byte_append_assoc]]
  rw [decodeVestaAffine33At_roundTrip _ _ _ hE]; dsimp only
  let p2 := p1 ++ CompressedCodec.pushVestaAffine33 ByteArray.empty u.commE
  rw [show p1.size + 33 = p2.size from by
    simp only [p2, ByteArray.size_append, pushVestaAffine33_empty_size]]
  rw [show p1 ++ CompressedCodec.pushVestaAffine33 ByteArray.empty u.commE ++ _ =
      p2 ++ CompressedCodec.pushPallasFp32 ByteArray.empty u.u ++
      (CompressedCodec.pushArrayWith CompressedCodec.pushPallasFp32 ByteArray.empty u.x ++ suff) by
    simp only [p2, byte_append_assoc]]
  rw [decodePallasFp32At_roundTrip]; dsimp only
  let p3 := p2 ++ CompressedCodec.pushPallasFp32 ByteArray.empty u.u
  rw [show p2.size + 32 = p3.size from by
    simp only [p3, ByteArray.size_append, pushPallasFp32_empty_size]]
  rw [show p2 ++ CompressedCodec.pushPallasFp32 ByteArray.empty u.u ++ _ =
      p3 ++ CompressedCodec.pushArrayWith CompressedCodec.pushPallasFp32 ByteArray.empty u.x ++ suff by
    simp only [p3, byte_append_assoc]]
  rw [decodeArrayWith_roundTrip CompressedCodec.maxPublicIOLen "Vesta.RelaxedR1CSInstance.x"
    decodePallasFp32At CompressedCodec.pushPallasFp32 (CompressedCodec.pushPallasFp32 ByteArray.empty)
    u.x hX hMax pushPallasFp32_eq_append (fun i _ p s => by rw [pushPallasFp32_empty_size]; exact decodePallasFp32At_roundTrip p s u.x[i])]
  dsimp only [pure, Except.pure]; cases u; congr 2; congr 1; simp only [p1, p2, p3, byte_append_assoc]

private theorem decodeVestaRelaxedInst_canon (bytes : ByteArray) (pos nextPos : Nat)
    (u : Vesta.RelaxedR1CSInstance)
    (hOk : CompressedCodec.decodeVestaRelaxedInst bytes pos = Except.ok (u, nextPos)) :
    pos ≤ nextPos ∧ nextPos ≤ bytes.size ∧
      CompressedCodec.pushVestaRelaxedInst (bytes.extract 0 pos) u = bytes.extract 0 nextPos := by
  have hMax : CompressedCodec.maxPublicIOLen < 2 ^ 32 := by decide
  unfold CompressedCodec.decodeVestaRelaxedInst at hOk; dsimp only [bind, Except.bind] at hOk
  cases h1 : decodeVestaAffine33At bytes pos with
  | error _ => rw [h1] at hOk; cases hOk
  | ok r1 => rcases r1 with ⟨commW, pos1⟩; rw [h1] at hOk; dsimp only at hOk; cases h2 : decodeVestaAffine33At bytes pos1 with
  | error _ => rw [h2] at hOk; cases hOk
  | ok r2 => rcases r2 with ⟨commE, pos2⟩; rw [h2] at hOk; dsimp only at hOk; cases h3 : decodePallasFp32At bytes pos2 with
  | error _ => rw [h3] at hOk; cases hOk
  | ok r3 => rcases r3 with ⟨uu, pos3⟩; rw [h3] at hOk; dsimp only at hOk; cases h4 : (CompressedCodec.decodeArrayWith
      CompressedCodec.maxPublicIOLen "Vesta.RelaxedR1CSInstance.x" decodePallasFp32At bytes pos3) with
  | error _ => rw [h4] at hOk; cases hOk
  | ok r4 =>
      rcases r4 with ⟨x, pos4⟩; rw [h4] at hOk; dsimp only [pure, Except.pure] at hOk; cases hOk
      have hc1 := decodeVestaAffine33At_canon bytes pos pos1 commW h1
      have hc2 := decodeVestaAffine33At_canon bytes pos1 pos2 commE h2
      have hc3 := decodePallasFp32At_canon bytes pos2 pos3 uu h3
      have hc4 := decodeArrayWith_canon CompressedCodec.maxPublicIOLen "Vesta.RelaxedR1CSInstance.x"
        decodePallasFp32At CompressedCodec.pushPallasFp32 bytes pos3 nextPos x hMax
        (fun a np v hv => have hc := decodePallasFp32At_canon bytes a np v hv; ⟨by omega, by omega, by rw [← hc.1] at hc; exact hc.2.2⟩) h4
      refine ⟨by omega, hc4.2.1, ?_⟩
      unfold CompressedCodec.pushVestaRelaxedInst; dsimp only
      rw [hc1.2.2, ← hc1.1, hc2.2.2, ← hc2.1, hc3.2.2, ← hc3.1, hc4.2.2]

private theorem pushVestaFreshInst_eq_append (ba : ByteArray) (u : Vesta.R1CSInstance) :
    CompressedCodec.pushVestaFreshInst ba u =
      ba ++ CompressedCodec.pushVestaFreshInst ByteArray.empty u := by
  unfold CompressedCodec.pushVestaFreshInst; dsimp only
  rw [pushArrayWith_eq_append CompressedCodec.pushPallasFp32 (CompressedCodec.pushPallasFp32 ByteArray.empty)
      pushPallasFp32_eq_append, pushVestaAffine33_eq_append]
  conv_rhs =>
    rw [pushArrayWith_eq_append CompressedCodec.pushPallasFp32 (CompressedCodec.pushPallasFp32 ByteArray.empty)
        pushPallasFp32_eq_append, pushVestaAffine33_eq_append, byteArray_empty_append]
  rw [byteArray_append_assoc]

private theorem decodeVestaFreshInst_roundTrip (pref suff : ByteArray) (u : Vesta.R1CSInstance)
    (hW : u.commW.isOnCurve = true) (hX : u.x.size ≤ CompressedCodec.maxPublicIOLen) :
    CompressedCodec.decodeVestaFreshInst
        (pref ++ CompressedCodec.pushVestaFreshInst ByteArray.empty u ++ suff) pref.size =
      Except.ok (u, (pref ++ CompressedCodec.pushVestaFreshInst ByteArray.empty u).size) := by
  have hMax : CompressedCodec.maxPublicIOLen < 2 ^ 32 := by decide
  have hB : CompressedCodec.pushVestaFreshInst ByteArray.empty u =
      CompressedCodec.pushVestaAffine33 ByteArray.empty u.commW ++
      CompressedCodec.pushArrayWith CompressedCodec.pushPallasFp32 ByteArray.empty u.x := by
    unfold CompressedCodec.pushVestaFreshInst; dsimp only
    rw [pushArrayWith_eq_append CompressedCodec.pushPallasFp32 (CompressedCodec.pushPallasFp32 ByteArray.empty)
        pushPallasFp32_eq_append, pushVestaAffine33_eq_append ByteArray.empty, byteArray_empty_append]
  rw [hB]
  unfold CompressedCodec.decodeVestaFreshInst; dsimp only [bind, Except.bind]
  rw [show pref ++ _ ++ suff = pref ++ CompressedCodec.pushVestaAffine33 ByteArray.empty u.commW ++
      (CompressedCodec.pushArrayWith CompressedCodec.pushPallasFp32 ByteArray.empty u.x ++ suff) by
    simp only [byte_append_assoc]]
  rw [decodeVestaAffine33At_roundTrip _ _ _ hW]; dsimp only
  let p1 := pref ++ CompressedCodec.pushVestaAffine33 ByteArray.empty u.commW
  rw [show pref.size + 33 = p1.size from by
    simp only [p1, ByteArray.size_append, pushVestaAffine33_empty_size]]
  rw [show pref ++ CompressedCodec.pushVestaAffine33 ByteArray.empty u.commW ++ _ =
      p1 ++ CompressedCodec.pushArrayWith CompressedCodec.pushPallasFp32 ByteArray.empty u.x ++ suff by
    simp only [p1, byte_append_assoc]]
  rw [decodeArrayWith_roundTrip CompressedCodec.maxPublicIOLen "Vesta.R1CSInstance.x"
    decodePallasFp32At CompressedCodec.pushPallasFp32 (CompressedCodec.pushPallasFp32 ByteArray.empty)
    u.x hX hMax pushPallasFp32_eq_append (fun i _ p s => by rw [pushPallasFp32_empty_size]; exact decodePallasFp32At_roundTrip p s u.x[i])]
  dsimp only [pure, Except.pure]; cases u; congr 2; congr 1; simp only [p1, byte_append_assoc]

private theorem decodeVestaFreshInst_canon (bytes : ByteArray) (pos nextPos : Nat)
    (u : Vesta.R1CSInstance)
    (hOk : CompressedCodec.decodeVestaFreshInst bytes pos = Except.ok (u, nextPos)) :
    pos ≤ nextPos ∧ nextPos ≤ bytes.size ∧
      CompressedCodec.pushVestaFreshInst (bytes.extract 0 pos) u = bytes.extract 0 nextPos := by
  have hMax : CompressedCodec.maxPublicIOLen < 2 ^ 32 := by decide
  unfold CompressedCodec.decodeVestaFreshInst at hOk; dsimp only [bind, Except.bind] at hOk
  cases h1 : decodeVestaAffine33At bytes pos with
  | error _ => rw [h1] at hOk; cases hOk
  | ok r1 => rcases r1 with ⟨commW, pos1⟩; rw [h1] at hOk; dsimp only at hOk; cases h2 : (CompressedCodec.decodeArrayWith
      CompressedCodec.maxPublicIOLen "Vesta.R1CSInstance.x" decodePallasFp32At bytes pos1) with
  | error _ => rw [h2] at hOk; cases hOk
  | ok r2 =>
      rcases r2 with ⟨x, pos2⟩; rw [h2] at hOk; dsimp only [pure, Except.pure] at hOk; cases hOk
      have hc1 := decodeVestaAffine33At_canon bytes pos pos1 commW h1
      have hc2 := decodeArrayWith_canon CompressedCodec.maxPublicIOLen "Vesta.R1CSInstance.x"
        decodePallasFp32At CompressedCodec.pushPallasFp32 bytes pos1 nextPos x hMax
        (fun a np v hv => have hc := decodePallasFp32At_canon bytes a np v hv; ⟨by omega, by omega, by rw [← hc.1] at hc; exact hc.2.2⟩) h2
      refine ⟨by omega, hc2.2.1, ?_⟩
      unfold CompressedCodec.pushVestaFreshInst; dsimp only
      rw [hc1.2.2, ← hc1.1, hc2.2.2]

private theorem foldPushEnc_size_const {α : Type} (encElem : α → ByteArray) (sz : Nat)
    (hSz : ∀ a, (encElem a).size = sz) (l : List α) :
    (foldPushEnc encElem l ByteArray.empty).size = l.length * sz := by
  induction l with
  | nil => simp [foldPushEnc]
  | cons x xs ih =>
      rw [foldPushEnc_cons_empty, ByteArray.size_append, ih, hSz x, List.length_cons, Nat.succ_mul]
      omega

private theorem decodeVestaVectorAt_roundTrip {arity : Nat} (pref suff : ByteArray)
    (v : Vector VestaFp arity) :
    CompressedCodec.decodeVestaVectorAt arity
        (pref ++ foldPushEnc (CompressedCodec.pushVestaFp32 ByteArray.empty) v.toArray.toList ByteArray.empty ++ suff)
        pref.size =
      Except.ok (v, (pref ++ foldPushEnc (CompressedCodec.pushVestaFp32 ByteArray.empty) v.toArray.toList ByteArray.empty).size) := by
  have hArrSz : v.toArray.size = arity := v.size_toArray
  have hFsz : (foldPushEnc (CompressedCodec.pushVestaFp32 ByteArray.empty) v.toArray.toList ByteArray.empty).size =
      arity * 32 := by
    rw [foldPushEnc_size_const _ 32 (fun _ => pushVestaFp32_empty_size _), Array.length_toList, hArrSz]
  unfold CompressedCodec.decodeVestaVectorAt
  have hlt : ¬ (pref.size + arity * 32 >
      (pref ++ foldPushEnc (CompressedCodec.pushVestaFp32 ByteArray.empty) v.toArray.toList ByteArray.empty ++ suff).size) := by
    rw [ByteArray.size_append, ByteArray.size_append, hFsz]; omega
  rw [ite_eq_right hlt]; dsimp only
  rw [Std.Legacy.Range.forIn_eq_forIn_range' (m := Except String)]
  rw [show [:arity].size = arity from by simp [Std.Legacy.Range.size],
    show [:arity].start = 0 from rfl, show [:arity].step = 1 from rfl]
  have he0 : Array.emptyWithCapacity arity = v.toArray.extract 0 0 := by
    apply Array.ext_getElem?; intro j; simp
  have hsz0 : (pref ++ foldPushEnc (CompressedCodec.pushVestaFp32 ByteArray.empty)
      (v.toArray.extract 0 0).toList ByteArray.empty).size = pref.size := by
    have h0 : v.toArray.extract 0 0 = #[] := Array.ext_getElem? (fun j => by simp)
    rw [h0]; simp [foldPushEnc]
  rw [← hsz0, he0]
  rw [forIn_range'_except_roundTrip decodeVestaFp32At (CompressedCodec.pushVestaFp32 ByteArray.empty) v.toArray
    pref suff _ (fun _ _ _ => rfl)
    (fun i _ p s => by rw [pushVestaFp32_empty_size]; exact decodeVestaFp32At_roundTrip p s v.toArray[i])
    arity 0 (by rw [hArrSz, Nat.zero_add])]
  dsimp only [bind, Except.bind]
  rw [dite_eq_left hArrSz]
  cases v; rfl

private theorem decodeVestaVectorAt_canon (arity : Nat) (bytes : ByteArray) (pos nextPos : Nat)
    (v : Vector VestaFp arity)
    (hOk : CompressedCodec.decodeVestaVectorAt arity bytes pos = Except.ok (v, nextPos)) :
    pos ≤ nextPos ∧ nextPos ≤ bytes.size ∧
      v.toArray.toList.foldl CompressedCodec.pushVestaFp32 (bytes.extract 0 pos) = bytes.extract 0 nextPos := by
  unfold CompressedCodec.decodeVestaVectorAt at hOk
  by_cases hgt : pos + arity * 32 > bytes.size
  · rw [ite_eq_left hgt] at hOk; cases hOk
  · rw [ite_eq_right hgt] at hOk
    dsimp only [bind, Except.bind] at hOk
    rw [Std.Legacy.Range.forIn_eq_forIn_range' (m := Except String)] at hOk
    rw [show [:arity].size = arity from by simp [Std.Legacy.Range.size],
      show [:arity].start = 0 from rfl, show [:arity].step = 1 from rfl] at hOk
    split at hOk
    · cases hOk
    · rename_i res hl
      rcases res with ⟨cur', out'⟩
      dsimp only at hOk
      by_cases hsz : out'.size = arity
      · rw [dite_eq_left hsz] at hOk; dsimp only [pure, Except.pure] at hOk; cases hOk
        have hloop := forIn_range'_except_canon_gen decodeVestaFp32At CompressedCodec.pushVestaFp32 bytes _
          (fun _ _ _ => rfl)
          (fun p np x hx => have hc := decodeVestaFp32At_canon bytes p np x hx; ⟨by omega, by omega, by rw [← hc.1] at hc; exact hc.2.2⟩)
          arity 0 pos pos (Array.emptyWithCapacity arity) nextPos out' (by omega) (by simp) hl
        exact ⟨hloop.1, hloop.2.1, hloop.2.2.2⟩
      · rw [dite_eq_right hsz] at hOk; cases hOk

private theorem forIn_range'_ok_of_yield :
    ∀ (n k : Nat) (step : Nat → PUnit → Except String (ForInStep PUnit))
      (_hStep : ∀ idx, k ≤ idx → idx < k + n → step idx PUnit.unit = Except.ok (ForInStep.yield PUnit.unit)),
    forIn (m := Except String) (List.range' k n) PUnit.unit step = Except.ok PUnit.unit := by
  intro n
  induction n with
  | zero =>
      intro k step _
      rw [List.range'_zero]
      dsimp only [forIn, instForInOfForIn', forIn', List.forIn']; rfl
  | succ m ih =>
      intro k step hStep
      rw [List.range'_succ]
      change (forIn' (k :: List.range' (k + 1) m) PUnit.unit _ : Except String PUnit) = Except.ok PUnit.unit
      rw [List.forIn'_cons, hStep k (by omega) (by omega)]
      dsimp only [bind, Except.bind]
      change (forIn (m := Except String) (List.range' (k + 1) m) PUnit.unit step : Except String PUnit) = Except.ok PUnit.unit
      exact ih (k + 1) step (fun idx h1 h2 => hStep idx (by omega) (by omega))

private theorem magic_loop_canon (bytes : ByteArray) :
    ∀ (n k : Nat) (_hkn : k + n ≤ 8)
      (step : Nat → Unit → Except String (ForInStep Unit))
      (_hStep : ∀ idx, step idx () =
        if bytes.get! idx != CompressedCodec.compressedMagic.get! idx then
          throw "CompressedSNARK.ofBytes: invalid magic header (expected BNVACS01)"
        else pure (ForInStep.yield ())),
    forIn (m := Except String) (List.range' k n) () step = Except.ok () →
    ∀ j, k ≤ j → j < k + n → bytes.get! j = CompressedCodec.compressedMagic.get! j := by
  intro n
  induction n with
  | zero => intro k _ step _ _ j hj1 hj2; omega
  | succ m ih =>
      intro k hkn step hStep hOk j hj1 hj2
      rw [List.range'_succ] at hOk
      change (forIn' (k :: List.range' (k + 1) m) () _ : Except String Unit) = Except.ok () at hOk
      rw [List.forIn'_cons, hStep k] at hOk
      by_cases hne : (bytes.get! k != CompressedCodec.compressedMagic.get! k) = true
      · rw [ite_eq_left hne] at hOk; cases hOk
      · rw [ite_eq_right hne] at hOk
        simp only [pure_bind] at hOk
        change (forIn (m := Except String) (List.range' (k + 1) m) () step : Except String Unit) = Except.ok () at hOk
        by_cases hjk : j = k
        · subst hjk; simpa [bne_iff_ne, ne_eq] using hne
        · exact ih (k + 1) (by omega) step hStep hOk j (by omega) (by omega)

private theorem magic_extract8 (bytes : ByteArray) (hsz : 8 ≤ bytes.size)
    (hEq : ∀ j, j < 8 → bytes.get! j = CompressedCodec.compressedMagic.get! j) :
    bytes.extract 0 8 = CompressedCodec.compressedMagic := by
  have hMagLit : CompressedCodec.compressedMagic =
      ((((((((ByteArray.empty.push (CompressedCodec.compressedMagic.get! 0)).push
        (CompressedCodec.compressedMagic.get! 1)).push
        (CompressedCodec.compressedMagic.get! 2)).push
        (CompressedCodec.compressedMagic.get! 3)).push
        (CompressedCodec.compressedMagic.get! 4)).push
        (CompressedCodec.compressedMagic.get! 5)).push
        (CompressedCodec.compressedMagic.get! 6)).push
        (CompressedCodec.compressedMagic.get! 7)) := by decide
  rw [show (8 : Nat) = 7 + 1 from rfl, byte_extract_push bytes 7 (by omega),
    show (7 : Nat) = 6 + 1 from rfl, byte_extract_push bytes 6 (by omega),
    show (6 : Nat) = 5 + 1 from rfl, byte_extract_push bytes 5 (by omega),
    show (5 : Nat) = 4 + 1 from rfl, byte_extract_push bytes 4 (by omega),
    show (4 : Nat) = 3 + 1 from rfl, byte_extract_push bytes 3 (by omega),
    show (3 : Nat) = 2 + 1 from rfl, byte_extract_push bytes 2 (by omega),
    show (2 : Nat) = 1 + 1 from rfl, byte_extract_push bytes 1 (by omega),
    show (1 : Nat) = 0 + 1 from rfl, byte_extract_push bytes 0 (by omega),
    byte_extract_zero_zero bytes,
    hEq 0 (by omega), hEq 1 (by omega), hEq 2 (by omega), hEq 3 (by omega),
    hEq 4 (by omega), hEq 5 (by omega), hEq 6 (by omega), hEq 7 (by omega), ← hMagLit]

private theorem toBytes_eq_concat {arity : Nat} (proof : CompressedSNARK arity) :
    proof.toBytes =
      CompressedCodec.compressedMagic ++
      CompressedCodec.pushUInt32LE ByteArray.empty arity.toUInt32 ++
      CompressedCodec.pushPallasRelaxedInst ByteArray.empty proof.rU1 ++
      CompressedCodec.pushVestaRelaxedInst ByteArray.empty proof.rU2 ++
      CompressedCodec.pushVestaFreshInst ByteArray.empty proof.l_u2 ++
      CompressedCodec.pushVestaAffine33 ByteArray.empty proof.nifsU2.commT ++
      CompressedCodec.pushPallasRelaxedInst ByteArray.empty proof.zkFoldPrimary.U2 ++
      CompressedCodec.pushPallasAffine33 ByteArray.empty proof.zkFoldPrimary.commT ++
      CompressedCodec.pushVestaRelaxedInst ByteArray.empty proof.zkFoldSecondary.U2 ++
      CompressedCodec.pushVestaAffine33 ByteArray.empty proof.zkFoldSecondary.commT ++
      CompressedCodec.pushRelaxedR1CSSNARK CompressedCodec.pushPallasAffine33 CompressedCodec.pushVestaFp32 ByteArray.empty proof.snarkPrimary ++
      CompressedCodec.pushRelaxedR1CSSNARK CompressedCodec.pushVestaAffine33 CompressedCodec.pushPallasFp32 ByteArray.empty proof.snarkSecondary ++
      foldPushEnc (CompressedCodec.pushVestaFp32 ByteArray.empty) proof.zi.toArray.toList ByteArray.empty ++
      CompressedCodec.pushVestaFp32 ByteArray.empty proof.ri1 ++
      CompressedCodec.pushPallasFp32 ByteArray.empty proof.ri2 := by
  have hew : (ByteArray.emptyWithCapacity 12288).append CompressedCodec.compressedMagic =
      CompressedCodec.compressedMagic := by
    apply ByteArray.ext
    rw [show (ByteArray.emptyWithCapacity 12288).append CompressedCodec.compressedMagic =
        ByteArray.emptyWithCapacity 12288 ++ CompressedCodec.compressedMagic from rfl,
      ByteArray.data_append,
      show (ByteArray.emptyWithCapacity 12288).data = #[] from rfl,
      Array.empty_append]
  unfold CompressedSNARK.toBytes
  dsimp only [Id.run]
  rw [forIn_arr_id_foldl]
  dsimp only [bind, pure]
  rw [← Array.foldl_toList, hew,
    pushUInt32LE_eq_append CompressedCodec.compressedMagic,
    pushPallasRelaxedInst_eq_append _ proof.rU1,
    pushVestaRelaxedInst_eq_append _ proof.rU2,
    pushVestaFreshInst_eq_append _ proof.l_u2,
    pushVestaAffine33_eq_append _ proof.nifsU2.commT,
    pushPallasRelaxedInst_eq_append _ proof.zkFoldPrimary.U2,
    pushPallasAffine33_eq_append _ proof.zkFoldPrimary.commT,
    pushVestaRelaxedInst_eq_append _ proof.zkFoldSecondary.U2,
    pushVestaAffine33_eq_append _ proof.zkFoldSecondary.commT,
    pushRelaxedR1CSSNARK_eq_append _ _ pushPallasAffine33_eq_append pushVestaFp32_eq_append _ proof.snarkPrimary,
    pushRelaxedR1CSSNARK_eq_append _ _ pushVestaAffine33_eq_append pushPallasFp32_eq_append _ proof.snarkSecondary]
  have hFoldL : ∀ (xs : List VestaFp) (init : ByteArray),
      xs.foldl CompressedCodec.pushVestaFp32 init =
        foldPushEnc (CompressedCodec.pushVestaFp32 ByteArray.empty) xs init := by
    intro xs init; unfold foldPushEnc
    exact congrArg (fun fn => xs.foldl fn init)
      (funext fun acc => funext fun v => pushVestaFp32_eq_append acc v)
  rw [hFoldL]
  have hFold := foldPushEnc_append (CompressedCodec.pushVestaFp32 ByteArray.empty) proof.zi.toArray.toList
    (CompressedCodec.compressedMagic ++
      CompressedCodec.pushUInt32LE ByteArray.empty arity.toUInt32 ++
      CompressedCodec.pushPallasRelaxedInst ByteArray.empty proof.rU1 ++
      CompressedCodec.pushVestaRelaxedInst ByteArray.empty proof.rU2 ++
      CompressedCodec.pushVestaFreshInst ByteArray.empty proof.l_u2 ++
      CompressedCodec.pushVestaAffine33 ByteArray.empty proof.nifsU2.commT ++
      CompressedCodec.pushPallasRelaxedInst ByteArray.empty proof.zkFoldPrimary.U2 ++
      CompressedCodec.pushPallasAffine33 ByteArray.empty proof.zkFoldPrimary.commT ++
      CompressedCodec.pushVestaRelaxedInst ByteArray.empty proof.zkFoldSecondary.U2 ++
      CompressedCodec.pushVestaAffine33 ByteArray.empty proof.zkFoldSecondary.commT ++
      CompressedCodec.pushRelaxedR1CSSNARK CompressedCodec.pushPallasAffine33 CompressedCodec.pushVestaFp32 ByteArray.empty proof.snarkPrimary ++
      CompressedCodec.pushRelaxedR1CSSNARK CompressedCodec.pushVestaAffine33 CompressedCodec.pushPallasFp32 ByteArray.empty proof.snarkSecondary)
    ByteArray.empty
  rw [byteArray_append_empty] at hFold
  rw [pushPallasFp32_eq_append, pushVestaFp32_eq_append, hFold]

/-- **Canonical Round-Trip & Unique Encoding of the `"BNVACS01"` Wire Codec (`D83`)**:
whenever `arity < 2 ^ 32`:
1. Every `proof` accepted by `CompressedSNARK.verifyChecked` (and hence every honestly generated
   `CompressedSNARK.prove` output under `ValidNovaCompressionGenerators`) round-trips losslessly
   through `CompressedSNARK.ofBytes arity proof.toBytes = .ok proof`;
2. `CompressedSNARK.ofBytes` is **strictly canonical**: any byte buffer `bytes` accepted by
   `ofBytes` re-encodes to the **exact** same byte sequence (`proof.toBytes = bytes`), so a proof
   has exactly one accepted encoding.

This is encoding malleability only. It is not proof non-malleability (simulation extractability):
nothing here prevents an adversary who sees a proof from deriving a *different* valid proof, for
the same or a related statement. -/
theorem compressedSNARK_wireCodec_roundTrip_and_canonical {arity : Nat} {UserH : Type}
    (harity : arity < 2 ^ 32) :
    (∀ (pp : PublicParams arity UserH) (proof : CompressedSNARK arity)
       (numSteps : Nat) (z0 : Vector VestaFp arity),
      (CompressedSNARK.verifyChecked pp proof numSteps z0).isOk = true →
      CompressedSNARK.ofBytes arity proof.toBytes = .ok proof) ∧
    (∀ (bytes : ByteArray) (proof : CompressedSNARK arity),
      CompressedSNARK.ofBytes arity bytes = .ok proof →
      proof.toBytes = bytes) := by
  constructor
  · intro pp proof numSteps z0 hVer
    cases hOk : CompressedSNARK.verifyChecked pp proof numSteps z0 with
    | error _ => rw [hOk] at hVer; cases hVer
    | ok out =>
        rcases (BellaNova.Nova.CompressedSNARK.verifyChecked_eq_ok_iff pp proof numSteps z0 out).mp hOk with
          ⟨_, hV_orig, _⟩
        have hV := hV_orig
        rcases hV_orig with ⟨hH, hNT, u2Star, hnifs, ⟨u1Star, trP1, trP2, hFoldP, hSnarkP⟩,
          u2S, ⟨trS1, trS2, hFoldS, hSnarkS⟩⟩
        have hFoldP' := relaxedNIFS_verify_ok_inv "Pallas" _ _ _ _ _ _ hFoldP
        have hnifs' := vesta_nifs_verify_ok_inv _ _ _ _ _ hnifs
        have hFoldS' := relaxedNIFS_verify_ok_inv "Vesta" _ _ _ _ _ _ hFoldS
        have hPrim := spartan_verify_sizes Pallas.RelaxedR1CSSNARK.ops "Pallas" pp.shapePrimary
          pp.ckPrimary trP1 u1Star proof.snarkPrimary trP2 hSnarkP (fun ck tr7 c rU vU ipaPf trO hI => by
            unfold Pallas.RelaxedR1CSSNARK.ops Pallas.IPA.verify at hI
            exact ipacore_verifyWith_ok_inv _ _ _ _ _ _ _ _ _ _ _ _ hI)
        have hSec := spartan_verify_sizes Vesta.RelaxedR1CSSNARK.ops "Vesta" pp.shapeSecondary
          pp.ckSecondary trS1 u2S proof.snarkSecondary trS2 hSnarkS (fun ck tr7 c rU vU ipaPf trO hI => by
            unfold Vesta.RelaxedR1CSSNARK.ops Vesta.IPA.verify at hI
            exact ipacore_verifyWith_ok_inv _ _ _ _ _ _ _ _ _ _ _ _ hI)
        have hkP := pp.shapePrimary.ipaKeySize_eq_pow2
        have hkS := pp.shapeSecondary.ipaKeySize_eq_pow2
        have hr1X : proof.rU1.x.size ≤ CompressedCodec.maxPublicIOLen := by rw [hH.rU1_x_size]; decide
        have hr2X : proof.rU2.x.size ≤ CompressedCodec.maxPublicIOLen := by rw [hH.rU2_x_size]; decide
        have hluX : proof.l_u2.x.size ≤ CompressedCodec.maxPublicIOLen := by rw [hH.l_u2_x_size]; decide
        have hzkPX : proof.zkFoldPrimary.U2.x.size ≤ CompressedCodec.maxPublicIOLen := by
          unfold Pallas.relaxedNIFSOps at hFoldP'
          have : proof.zkFoldPrimary.U2.x.size = 2 := hFoldP'.2.2.2.2.2.trans hH.rU1_x_size
          rw [this]; decide
        have hzkSX : proof.zkFoldSecondary.U2.x.size ≤ CompressedCodec.maxPublicIOLen := by
          unfold Vesta.relaxedNIFSOps at hFoldS'
          have : proof.zkFoldSecondary.U2.x.size = 2 := (hFoldS'.2.2.2.2.2.trans hnifs'.1).trans hH.rU2_x_size
          rw [this]; decide
        have hPOut : proof.snarkPrimary.outerProof.polys.size ≤ CompressedCodec.maxRoundArrayLen := by
          have := hPrim.1; have := hkP.2.2.2.2.1; have := hPrim.2.2.2.2.2.2.1; simp [CompressedCodec.maxRoundArrayLen]; omega
        have hPIn : proof.snarkPrimary.innerProof.polys.size ≤ CompressedCodec.maxRoundArrayLen := by
          have := hPrim.2.1; have := hkP.2.2.2.2.2.1; have := hPrim.2.2.2.2.2.2.1
          simp [CompressedCodec.maxRoundArrayLen, R1CSShape.numRoundsY] at *; omega
        have hPBat : proof.snarkPrimary.batchProof.polys.size ≤ CompressedCodec.maxRoundArrayLen := by
          have := hPrim.2.2.1; have := hPrim.2.2.2.2.2.2.1; simp [CompressedCodec.maxRoundArrayLen]; omega
        have hPL : proof.snarkPrimary.ipaProof.L.size ≤ CompressedCodec.maxRoundArrayLen := by
          have := hPrim.2.2.2.1; have := hPrim.2.2.2.2.2.2.1; simp [CompressedCodec.maxRoundArrayLen]; omega
        have hPR : proof.snarkPrimary.ipaProof.R.size ≤ CompressedCodec.maxRoundArrayLen := by
          have := hPrim.2.2.2.2.1; have := hPrim.2.2.2.2.2.2.1; simp [CompressedCodec.maxRoundArrayLen]; omega
        have hSOut : proof.snarkSecondary.outerProof.polys.size ≤ CompressedCodec.maxRoundArrayLen := by
          have := hSec.1; have := hkS.2.2.2.2.1; have := hSec.2.2.2.2.2.2.1; simp [CompressedCodec.maxRoundArrayLen]; omega
        have hSIn : proof.snarkSecondary.innerProof.polys.size ≤ CompressedCodec.maxRoundArrayLen := by
          have := hSec.2.1; have := hkS.2.2.2.2.2.1; have := hSec.2.2.2.2.2.2.1
          simp [CompressedCodec.maxRoundArrayLen, R1CSShape.numRoundsY] at *; omega
        have hSBat : proof.snarkSecondary.batchProof.polys.size ≤ CompressedCodec.maxRoundArrayLen := by
          have := hSec.2.2.1; have := hSec.2.2.2.2.2.2.1; simp [CompressedCodec.maxRoundArrayLen]; omega
        have hSL : proof.snarkSecondary.ipaProof.L.size ≤ CompressedCodec.maxRoundArrayLen := by
          have := hSec.2.2.2.1; have := hSec.2.2.2.2.2.2.1; simp [CompressedCodec.maxRoundArrayLen]; omega
        have hSR : proof.snarkSecondary.ipaProof.R.size ≤ CompressedCodec.maxRoundArrayLen := by
          have := hSec.2.2.2.2.1; have := hSec.2.2.2.2.2.2.1; simp [CompressedCodec.maxRoundArrayLen]; omega
        rw [toBytes_eq_concat]
        unfold CompressedSNARK.ofBytes
        dsimp only [bind, Except.bind]
        have hMagSz : CompressedCodec.compressedMagic.size = 8 := by decide
        have hArSz : (CompressedCodec.pushUInt32LE ByteArray.empty arity.toUInt32).size = 4 := by
          rw [pushUInt32LE_size]; rfl
        have h12 : ¬ (proof.toBytes.size < 12) := by
          have hVerV : (CompressedSNARK.verify pp proof numSteps z0).isOk = true := by
            rw [(BellaNova.Nova.CompressedSNARK.verify_eq_ok_iff pp proof numSteps z0 proof.zi).mpr ⟨hV, rfl⟩]; rfl
          rw [compressedSNARK_succinct_byteSize pp proof numSteps z0 hVerV]
          unfold compressedSNARKByteSize; omega
        rw [toBytes_eq_concat] at h12
        rw [ite_eq_right h12]
        rw [Std.Legacy.Range.forIn_eq_forIn_range' (m := Except String)]
        rw [show [:8].size = 8 from by simp [Std.Legacy.Range.size],
          show [:8].start = 0 from rfl, show [:8].step = 1 from rfl]
        rw [forIn_range'_ok_of_yield 8 0]
        case _hStep =>
          intro idx _ hidx
          simp only [byte_append_assoc]
          rw [byte_get_append_left CompressedCodec.compressedMagic _ (by rw [hMagSz]; omega)]
          simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
          rfl
        dsimp only
        have hBytesU32 :
            CompressedCodec.compressedMagic ++
              CompressedCodec.pushUInt32LE ByteArray.empty arity.toUInt32 ++
              CompressedCodec.pushPallasRelaxedInst ByteArray.empty proof.rU1 ++
              CompressedCodec.pushVestaRelaxedInst ByteArray.empty proof.rU2 ++
              CompressedCodec.pushVestaFreshInst ByteArray.empty proof.l_u2 ++
              CompressedCodec.pushVestaAffine33 ByteArray.empty proof.nifsU2.commT ++
              CompressedCodec.pushPallasRelaxedInst ByteArray.empty proof.zkFoldPrimary.U2 ++
              CompressedCodec.pushPallasAffine33 ByteArray.empty proof.zkFoldPrimary.commT ++
              CompressedCodec.pushVestaRelaxedInst ByteArray.empty proof.zkFoldSecondary.U2 ++
              CompressedCodec.pushVestaAffine33 ByteArray.empty proof.zkFoldSecondary.commT ++
              CompressedCodec.pushRelaxedR1CSSNARK CompressedCodec.pushPallasAffine33 CompressedCodec.pushVestaFp32 ByteArray.empty proof.snarkPrimary ++
              CompressedCodec.pushRelaxedR1CSSNARK CompressedCodec.pushVestaAffine33 CompressedCodec.pushPallasFp32 ByteArray.empty proof.snarkSecondary ++
              foldPushEnc (CompressedCodec.pushVestaFp32 ByteArray.empty) proof.zi.toArray.toList ByteArray.empty ++
              CompressedCodec.pushVestaFp32 ByteArray.empty proof.ri1 ++
              CompressedCodec.pushPallasFp32 ByteArray.empty proof.ri2 =
            CompressedCodec.compressedMagic ++ CompressedCodec.pushUInt32LE ByteArray.empty arity.toUInt32 ++
            (CompressedCodec.pushPallasRelaxedInst ByteArray.empty proof.rU1 ++
             (CompressedCodec.pushVestaRelaxedInst ByteArray.empty proof.rU2 ++
              (CompressedCodec.pushVestaFreshInst ByteArray.empty proof.l_u2 ++
               (CompressedCodec.pushVestaAffine33 ByteArray.empty proof.nifsU2.commT ++
                (CompressedCodec.pushPallasRelaxedInst ByteArray.empty proof.zkFoldPrimary.U2 ++
                 (CompressedCodec.pushPallasAffine33 ByteArray.empty proof.zkFoldPrimary.commT ++
                  (CompressedCodec.pushVestaRelaxedInst ByteArray.empty proof.zkFoldSecondary.U2 ++
                   (CompressedCodec.pushVestaAffine33 ByteArray.empty proof.zkFoldSecondary.commT ++
                    (CompressedCodec.pushRelaxedR1CSSNARK CompressedCodec.pushPallasAffine33 CompressedCodec.pushVestaFp32 ByteArray.empty proof.snarkPrimary ++
                     (CompressedCodec.pushRelaxedR1CSSNARK CompressedCodec.pushVestaAffine33 CompressedCodec.pushPallasFp32 ByteArray.empty proof.snarkSecondary ++
                      (foldPushEnc (CompressedCodec.pushVestaFp32 ByteArray.empty) proof.zi.toArray.toList ByteArray.empty ++
                       (CompressedCodec.pushVestaFp32 ByteArray.empty proof.ri1 ++
                        CompressedCodec.pushPallasFp32 ByteArray.empty proof.ri2)))))))))))) := by
          simp only [byte_append_assoc]
        rw [hBytesU32]
        rw [← hMagSz, readUInt32LEAt_roundTrip]
        have har : arity.toUInt32.toNat = arity := by
          change arity % 2 ^ 32 = arity; exact Nat.mod_eq_of_lt harity
        dsimp only
        rw [har, bne_self_eq_false, ite_eq_right (by decide : ¬ false = true)]
        let p0 := CompressedCodec.compressedMagic ++ CompressedCodec.pushUInt32LE ByteArray.empty arity.toUInt32
        have hp0sz : CompressedCodec.compressedMagic.size + 4 = p0.size := by
          simp only [p0, ByteArray.size_append, hArSz]
        rw [hp0sz]
        -- 1. rU1
        rw [← byte_append_assoc p0]
        rw [decodePallasRelaxedInst_roundTrip _ _ proof.rU1 hH.rU1_commW_onCurve hH.rU1_commE_onCurve hr1X]; dsimp only
        -- 2. rU2
        let p1 := p0 ++ CompressedCodec.pushPallasRelaxedInst ByteArray.empty proof.rU1
        rw [← byte_append_assoc p1]
        rw [decodeVestaRelaxedInst_roundTrip _ _ proof.rU2 hH.rU2_commW_onCurve hH.rU2_commE_onCurve hr2X]; dsimp only
        -- 3. l_u2
        let p2 := p1 ++ CompressedCodec.pushVestaRelaxedInst ByteArray.empty proof.rU2
        rw [← byte_append_assoc p2]
        rw [decodeVestaFreshInst_roundTrip _ _ proof.l_u2 hH.l_u2_commW_onCurve hluX]; dsimp only
        -- 4. nifsU2.commT
        let p3 := p2 ++ CompressedCodec.pushVestaFreshInst ByteArray.empty proof.l_u2
        rw [← byte_append_assoc p3]
        rw [decodeVestaAffine33At_roundTrip _ _ _ hNT]; dsimp only
        -- 5. zkFoldPrimary.U2
        let p4 := p3 ++ CompressedCodec.pushVestaAffine33 ByteArray.empty proof.nifsU2.commT
        rw [show p3.size + 33 = p4.size from by simp only [p4, ByteArray.size_append, pushVestaAffine33_empty_size]]
        rw [← byte_append_assoc p4]
        rw [decodePallasRelaxedInst_roundTrip _ _ proof.zkFoldPrimary.U2 hFoldP'.2.2.1 hFoldP'.2.2.2.1 hzkPX]; dsimp only
        -- 6. zkFoldPrimary.commT
        let p5 := p4 ++ CompressedCodec.pushPallasRelaxedInst ByteArray.empty proof.zkFoldPrimary.U2
        rw [← byte_append_assoc p5]
        rw [decodePallasAffine33At_roundTrip _ _ _ hFoldP'.2.2.2.2.1]; dsimp only
        -- 7. zkFoldSecondary.U2
        let p6 := p5 ++ CompressedCodec.pushPallasAffine33 ByteArray.empty proof.zkFoldPrimary.commT
        rw [show p5.size + 33 = p6.size from by simp only [p6, ByteArray.size_append, pushPallasAffine33_empty_size]]
        rw [← byte_append_assoc p6]
        rw [decodeVestaRelaxedInst_roundTrip _ _ proof.zkFoldSecondary.U2 hFoldS'.2.2.1 hFoldS'.2.2.2.1 hzkSX]; dsimp only
        -- 8. zkFoldSecondary.commT
        let p7 := p6 ++ CompressedCodec.pushVestaRelaxedInst ByteArray.empty proof.zkFoldSecondary.U2
        rw [← byte_append_assoc p7]
        rw [decodeVestaAffine33At_roundTrip _ _ _ hFoldS'.2.2.2.2.1]; dsimp only
        -- 9. snarkPrimary
        let p8 := p7 ++ CompressedCodec.pushVestaAffine33 ByteArray.empty proof.zkFoldSecondary.commT
        rw [show p7.size + 33 = p8.size from by simp only [p8, ByteArray.size_append, pushVestaAffine33_empty_size]]
        rw [← byte_append_assoc p8]
        rw [decodeRelaxedR1CSSNARK_roundTrip decodePallasAffine33At CompressedCodec.pushPallasAffine33
          decodeVestaFp32At CompressedCodec.pushVestaFp32 (fun x => x.isOnCurve = true)
          pushPallasAffine33_eq_append pushVestaFp32_eq_append
          (fun p s x hx => by rw [pushPallasAffine33_empty_size]; exact decodePallasAffine33At_roundTrip p s x hx)
          (fun p s x => by rw [pushVestaFp32_empty_size]; exact decodeVestaFp32At_roundTrip p s x)
          p8 _ proof.snarkPrimary
          hPOut hPIn hPBat hPL hPR hPrim.2.2.2.2.2.2.2.1 hPrim.2.2.2.2.2.2.2.2.1 hPrim.2.2.2.2.2.2.2.2.2]
        dsimp only
        -- 10. snarkSecondary
        let p9 := p8 ++ CompressedCodec.pushRelaxedR1CSSNARK CompressedCodec.pushPallasAffine33 CompressedCodec.pushVestaFp32
          ByteArray.empty proof.snarkPrimary
        rw [← byte_append_assoc p9]
        rw [decodeRelaxedR1CSSNARK_roundTrip decodeVestaAffine33At CompressedCodec.pushVestaAffine33
          decodePallasFp32At CompressedCodec.pushPallasFp32 (fun x => x.isOnCurve = true)
          pushVestaAffine33_eq_append pushPallasFp32_eq_append
          (fun p s x hx => by rw [pushVestaAffine33_empty_size]; exact decodeVestaAffine33At_roundTrip p s x hx)
          (fun p s x => by rw [pushPallasFp32_empty_size]; exact decodePallasFp32At_roundTrip p s x)
          p9 _ proof.snarkSecondary
          hSOut hSIn hSBat hSL hSR hSec.2.2.2.2.2.2.2.1 hSec.2.2.2.2.2.2.2.2.1 hSec.2.2.2.2.2.2.2.2.2]
        dsimp only
        -- 11. zi
        let p10 := p9 ++ CompressedCodec.pushRelaxedR1CSSNARK CompressedCodec.pushVestaAffine33 CompressedCodec.pushPallasFp32
          ByteArray.empty proof.snarkSecondary
        rw [← byte_append_assoc p10]
        rw [decodeVestaVectorAt_roundTrip]; dsimp only
        -- 12. ri1
        let p11 := p10 ++ foldPushEnc (CompressedCodec.pushVestaFp32 ByteArray.empty) proof.zi.toArray.toList ByteArray.empty
        rw [← byte_append_assoc p11]
        rw [decodeVestaFp32At_roundTrip]; dsimp only
        -- 13. ri2
        let p12 := p11 ++ CompressedCodec.pushVestaFp32 ByteArray.empty proof.ri1
        rw [show p11.size + 32 = p12.size from by simp only [p12, ByteArray.size_append, pushVestaFp32_empty_size]]
        rw [← byteArray_append_empty (p12 ++ CompressedCodec.pushPallasFp32 ByteArray.empty proof.ri2)]
        rw [decodePallasFp32At_roundTrip]; dsimp only
        have hEndSz : p12.size + 32 = (p12 ++ CompressedCodec.pushPallasFp32 ByteArray.empty proof.ri2 ++ ByteArray.empty).size := by
          simp only [byteArray_append_empty, ByteArray.size_append, pushPallasFp32_empty_size]
        rw [hEndSz, bne_self_eq_false, ite_eq_right (by decide : ¬ false = true)]
        dsimp only [pure, Except.pure]
  · intro bytes proof hOk
    unfold CompressedSNARK.ofBytes at hOk
    dsimp only [bind, Except.bind] at hOk
    by_cases h12 : bytes.size < 12
    · rw [ite_eq_left h12] at hOk; cases hOk
    · rw [ite_eq_right h12] at hOk
      rw [Std.Legacy.Range.forIn_eq_forIn_range' (m := Except String)] at hOk
      rw [show [:8].size = 8 from by simp [Std.Legacy.Range.size],
        show [:8].start = 0 from rfl, show [:8].step = 1 from rfl] at hOk
      split at hOk
      · cases hOk
      · rename_i unitRes hMagLoop
        have hMagEq : bytes.extract 0 8 = CompressedCodec.compressedMagic := by
          have hAll := magic_loop_canon bytes 8 0 (by omega) _ (fun _ => rfl)
            (by cases unitRes; exact hMagLoop)
          exact magic_extract8 bytes (by omega) (fun j hj => hAll j (Nat.zero_le _) hj)
        cases hAr : CompressedCodec.readUInt32LEAt bytes 8 with
        | error _ => rw [hAr] at hOk; cases hOk
        | ok rAr =>
            rcases rAr with ⟨decAr, pos0⟩; rw [hAr] at hOk; dsimp only at hOk
            by_cases hArNe : (decAr != arity) = true
            · rw [ite_eq_left hArNe] at hOk; cases hOk
            · rw [ite_eq_right hArNe] at hOk
              have hDecArEq : decAr = arity := by simpa [bne_iff_ne] using hArNe
              subst hDecArEq
              have hc0 := readUInt32LEAt_canon bytes 8 decAr pos0 hAr
              cases h1 : CompressedCodec.decodePallasRelaxedInst bytes pos0 with
              | error _ => rw [h1] at hOk; cases hOk
              | ok v1 => rcases v1 with ⟨rU1, pos1⟩; rw [h1] at hOk; dsimp only at hOk; cases h2 : CompressedCodec.decodeVestaRelaxedInst bytes pos1 with
              | error _ => rw [h2] at hOk; cases hOk
              | ok v2 => rcases v2 with ⟨rU2, pos2⟩; rw [h2] at hOk; dsimp only at hOk; cases h3 : CompressedCodec.decodeVestaFreshInst bytes pos2 with
              | error _ => rw [h3] at hOk; cases hOk
              | ok v3 => rcases v3 with ⟨l_u2, pos3⟩; rw [h3] at hOk; dsimp only at hOk; cases h4 : decodeVestaAffine33At bytes pos3 with
              | error _ => rw [h4] at hOk; cases hOk
              | ok v4 => rcases v4 with ⟨nifsCommT, pos4⟩; rw [h4] at hOk; dsimp only at hOk; cases h5 : CompressedCodec.decodePallasRelaxedInst bytes pos4 with
              | error _ => rw [h5] at hOk; cases hOk
              | ok v5 => rcases v5 with ⟨zkPrimU2, pos5⟩; rw [h5] at hOk; dsimp only at hOk; cases h6 : decodePallasAffine33At bytes pos5 with
              | error _ => rw [h6] at hOk; cases hOk
              | ok v6 => rcases v6 with ⟨zkPrimCommT, pos6⟩; rw [h6] at hOk; dsimp only at hOk; cases h7 : CompressedCodec.decodeVestaRelaxedInst bytes pos6 with
              | error _ => rw [h7] at hOk; cases hOk
              | ok v7 => rcases v7 with ⟨zkSecU2, pos7⟩; rw [h7] at hOk; dsimp only at hOk; cases h8 : decodeVestaAffine33At bytes pos7 with
              | error _ => rw [h8] at hOk; cases hOk
              | ok v8 => rcases v8 with ⟨zkSecCommT, pos8⟩; rw [h8] at hOk; dsimp only at hOk; cases h9 : (CompressedCodec.decodeRelaxedR1CSSNARK
                  decodePallasAffine33At decodeVestaFp32At bytes pos8) with
              | error _ => rw [h9] at hOk; cases hOk
              | ok v9 => rcases v9 with ⟨snarkPrimary, pos9⟩; rw [h9] at hOk; dsimp only at hOk; cases h10 : (CompressedCodec.decodeRelaxedR1CSSNARK
                  decodeVestaAffine33At decodePallasFp32At bytes pos9) with
              | error _ => rw [h10] at hOk; cases hOk
              | ok v10 => rcases v10 with ⟨snarkSecondary, pos10⟩; rw [h10] at hOk; dsimp only at hOk; cases h11 : CompressedCodec.decodeVestaVectorAt decAr bytes pos10 with
              | error _ => rw [h11] at hOk; cases hOk
              | ok v11 => rcases v11 with ⟨zi, pos11⟩; rw [h11] at hOk; dsimp only at hOk; cases h12d : decodeVestaFp32At bytes pos11 with
              | error _ => rw [h12d] at hOk; cases hOk
              | ok v12 => rcases v12 with ⟨ri1, pos12⟩; rw [h12d] at hOk; dsimp only at hOk; cases h13 : decodePallasFp32At bytes pos12 with
              | error _ => rw [h13] at hOk; cases hOk
              | ok v13 =>
                  rcases v13 with ⟨ri2, pos13⟩; rw [h13] at hOk; dsimp only at hOk
                  by_cases hTrail : (pos13 != bytes.size) = true
                  · rw [ite_eq_left hTrail] at hOk; cases hOk
                  · rw [ite_eq_right hTrail] at hOk
                    dsimp only [pure, Except.pure] at hOk; cases hOk
                    have hEnd : pos13 = bytes.size := by simpa [bne_iff_ne] using hTrail
                    have hc1 := decodePallasRelaxedInst_canon bytes pos0 pos1 rU1 h1
                    have hc2 := decodeVestaRelaxedInst_canon bytes pos1 pos2 rU2 h2
                    have hc3 := decodeVestaFreshInst_canon bytes pos2 pos3 l_u2 h3
                    have hc4 := decodeVestaAffine33At_canon bytes pos3 pos4 nifsCommT h4
                    have hc5 := decodePallasRelaxedInst_canon bytes pos4 pos5 zkPrimU2 h5
                    have hc6 := decodePallasAffine33At_canon bytes pos5 pos6 zkPrimCommT h6
                    have hc7 := decodeVestaRelaxedInst_canon bytes pos6 pos7 zkSecU2 h7
                    have hc8 := decodeVestaAffine33At_canon bytes pos7 pos8 zkSecCommT h8
                    have hc9 := decodeRelaxedR1CSSNARK_canon decodePallasAffine33At CompressedCodec.pushPallasAffine33
                      decodeVestaFp32At CompressedCodec.pushVestaFp32 bytes pos8 pos9 snarkPrimary
                      (fun a np x hx => have h := decodePallasAffine33At_canon bytes a np x hx; ⟨by omega, by omega, by rw [← h.1] at h; exact h.2.2⟩)
                      (fun a np x hx => have h := decodeVestaFp32At_canon bytes a np x hx; ⟨by omega, by omega, by rw [← h.1] at h; exact h.2.2⟩) h9
                    have hc10 := decodeRelaxedR1CSSNARK_canon decodeVestaAffine33At CompressedCodec.pushVestaAffine33
                      decodePallasFp32At CompressedCodec.pushPallasFp32 bytes pos9 pos10 snarkSecondary
                      (fun a np x hx => have h := decodeVestaAffine33At_canon bytes a np x hx; ⟨by omega, by omega, by rw [← h.1] at h; exact h.2.2⟩)
                      (fun a np x hx => have h := decodePallasFp32At_canon bytes a np x hx; ⟨by omega, by omega, by rw [← h.1] at h; exact h.2.2⟩) h10
                    have hc11 := decodeVestaVectorAt_canon decAr bytes pos10 pos11 zi h11
                    have hc12 := decodeVestaFp32At_canon bytes pos11 pos12 ri1 h12d
                    have hc13 := decodePallasFp32At_canon bytes pos12 pos13 ri2 h13
                    have hew : (ByteArray.emptyWithCapacity 12288).append CompressedCodec.compressedMagic =
                        CompressedCodec.compressedMagic := by
                      apply ByteArray.ext
                      rw [show (ByteArray.emptyWithCapacity 12288).append CompressedCodec.compressedMagic =
                          ByteArray.emptyWithCapacity 12288 ++ CompressedCodec.compressedMagic from rfl,
                        ByteArray.data_append,
                        show (ByteArray.emptyWithCapacity 12288).data = #[] from rfl,
                        Array.empty_append]
                    unfold CompressedSNARK.toBytes
                    dsimp only [Id.run]
                    rw [forIn_arr_id_foldl]
                    dsimp only [bind, pure]
                    rw [← Array.foldl_toList, hew, ← hMagEq,
                      hc0.2.2.2, ← hc0.1, hc1.2.2, hc2.2.2, hc3.2.2, hc4.2.2, ← hc4.1,
                      hc5.2.2, hc6.2.2, ← hc6.1, hc7.2.2, hc8.2.2, ← hc8.1, hc9.2.2, hc10.2.2,
                      hc11.2.2, hc12.2.2, ← hc12.1, hc13.2.2, ← hc13.1, hEnd, byte_extract_zero_size]

end BellaNova.Nova.Protocol

end
