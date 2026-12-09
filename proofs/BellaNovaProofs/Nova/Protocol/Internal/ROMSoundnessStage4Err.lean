module

public import BellaNovaProofs.Nova.Protocol.Internal.ROMSoundnessStage4

/-!
# Stage-4 Error Descent & Zero-`forbHit` 3-Case Pre-Sample Engine (`ROMSoundnessStage4Err`)

Proves the five reusable Stage-4 failure-probability theorems (`stage4SolveC_fail_le`,
`stage4SolveU_fail_le`, `stage4SolveW_fail_le`, `stage4SolveAlpha_fail_le`,
`stage4DoubleCheck_fail_le`) under `Stage4TraceHyp` (plus `Stage4AlphaHyp` for `Alpha`/
`DoubleCheck`) with ZERO `forbHit` or `Q^2 / 2^256` loss inside Stage-4 error descent.
-/

@[expose] public section

namespace BellaNova.Nova.Protocol

open BellaNova BellaNova.Nova OracleComp OracleSpec
open scoped ENNReal

/-! ### Section 1: Public Stage-4 Seed Decoding & Trace Hypotheses -/

/-- The `transcriptSqueezeMaxAttempts` (`1024`) expand query keys associated with `seed`. -/
def stage4ExpandKeys (seed : Digest32) : List ByteArray :=
  (List.range transcriptSqueezeMaxAttempts).map fun i =>
    encodeExpandQueryBytes transcriptExpandDomainTag seed i.toUInt64

/-- Field value decoded from `seed` under a random-oracle cache `cache`. -/
def stage4DecodeSeed {F : Type} (modLimbs : Limbs4) (ofCanonical : Limbs4 → F)
    (fallback : F) (nonZero : Bool) (cache : Sha256ROSpec.QueryCache) (seed : Digest32) : F :=
  match firstAcceptedDigest modLimbs nonZero
      ((stage4ExpandKeys seed).map fun q => (cache q).getD default) with
  | some d => digestToField ofCanonical d
  | none => fallback

/-- Auxiliary prefix-decided check on a list of expand queries. -/
def stage4KeysDecided (modLimbs : Limbs4) (nonZero : Bool)
    (cache : Sha256ROSpec.QueryCache) : List ByteArray → Bool
  | [] => true
  | q :: rest =>
      match cache q with
      | none => false
      | some d => if digestAccepted modLimbs nonZero d then true else stage4KeysDecided modLimbs nonZero cache rest

/-- Whether `cache` already fixes `firstAcceptedDigest` on `stage4ExpandKeys seed`
(every query up to the first accepted one, or all 1024 queries, is cached). -/
def stage4SeedDecided (modLimbs : Limbs4) (nonZero : Bool)
    (cache : Sha256ROSpec.QueryCache) (seed : Digest32) : Bool :=
  stage4KeysDecided modLimbs nonZero cache (stage4ExpandKeys seed)

/-- Generic Stage-4 trace hypotheses shared by IPA and Spartan ROM knowledge soundness. -/
structure Stage4TraceHyp {F POut Full Proj : Type} [FieldModel F] [Fintype F] [DecidableEq F]
    {k : Nat}
    (modLimbs : Limbs4) (ofCanonical : Limbs4 → F) (fallbackZero fallbackOne : F)
    (detProver : OracleComp Sha256ROSpec POut)
    (verif : POut → OracleComp Sha256ROSpec (Option (Full × Proj × List ByteArray)))
    (decode : Stage4View Proj → Option (DecodedStage4 F k))
    (Q N_max : Nat) : Prop where
  hMod : modLimbs.toNat = FieldModel.modulus F
  hof : ∀ l : Limbs4, l.toNat < FieldModel.modulus F → ofCanonical l = (l.toNat : F)
  hBound : FieldModel.modulus F < 2 ^ 255
  h254 : 2 ^ 254 < FieldModel.modulus F
  h3 : 3 * (FieldModel.modulus F - 1) ≤ 2 ^ 256
  hk1 : 1 ≤ k
  hk62 : k ≤ 62
  hQ : OracleComp.IsTotalQueryBound detProver Q
  hQG : OracleComp.IsTotalQueryBound (detProver >>= verif) N_max
  hQle : Q ≤ N_max
  hNmax : N_max < 182 * 2 ^ 121
  hGap : N_max ≤ Q + 2 ^ 121
  hUniqW : SlotUniqueAfterProver detProver verif (stage4SlotW decode)
  hUniqC : SlotUniqueAfterProver detProver verif (stage4SlotC decode)
  hUniqU : ∀ j : Fin k, SlotUniqueAfterProver detProver verif (stage4SlotU decode j)
  hKeyC : KeyMultiplicityBound (detProver >>= verif)
    (fun ch v => stage4OkC decode (ch.getLastD 0) ch v)
    (fun ch => ch.getLastD 0) (fun pref => 2 ^ listDupCount pref)
  hKeyU : ∀ j : Fin k, KeyMultiplicityBound (detProver >>= verif)
    (fun ch v => stage4OkU decode j (ch.getLastD 0) ch v)
    (fun ch => ch.getLastD 0) (fun pref => 2 ^ listDupCount pref)
  hKeyAllU : KeyMultiplicityBound (detProver >>= verif)
    (fun ch v =>
      if h : 2 ≤ ch.length ∧ ch.length - 2 < k then
        stage4OkU decode ⟨ch.length - 2, h.2⟩ (ch.getLastD 0) ch v
      else false)
    (fun ch => ch.getLastD 0) (fun pref => 2 ^ listDupCount pref)
  hTrace : ∀ (ω : List Digest32) (v : Stage4View Proj),
    ω.length = N_max →
    runView (detProver >>= verif) ω = some v →
    let cFinal := (detEval (fun _ d => d) default ω (detProver >>= verif) ∅ (fun _ => none) #[]).2.1
    ∃ sp, decode v = some sp ∧
      sp.rU.size = k ∧ sp.w ≠ 0 ∧ (∀ j : Fin k, sp.us j ≠ 0) ∧
      sp.wSlot < v.2.2.length ∧ (∀ j : Fin k, sp.uSlots j < v.2.2.length) ∧ sp.cSlot < v.2.2.length ∧
      (listStrictlyInc sp.slotsThroughW = true →
        sp.w = stage4DecodeSeed modLimbs ofCanonical fallbackOne true cFinal (ω.getD sp.wSlot default) ∧
        stage4SeedDecided modLimbs true cFinal (ω.getD sp.wSlot default) = true ∧
        ∀ q k' c' b' r',
          runPrefix (ω.take sp.wSlot) (detProver >>= verif) ∅ (fun _ => none) #[] = Sum.inr ⟨q, k', c', b', r'⟩ →
          !isExpandQuery q = true) ∧
      (∀ j : Fin k, listStrictlyInc (sp.slotsThroughU j) = true →
        sp.us j = stage4DecodeSeed modLimbs ofCanonical fallbackOne true cFinal (ω.getD (sp.uSlots j) default) ∧
        stage4SeedDecided modLimbs true cFinal (ω.getD (sp.uSlots j) default) = true ∧
        ∀ q k' c' b' r',
          runPrefix (ω.take (sp.uSlots j)) (detProver >>= verif) ∅ (fun _ => none) #[] = Sum.inr ⟨q, k', c', b', r'⟩ →
          !isExpandQuery q = true) ∧
      (listStrictlyInc sp.slotsThroughC = true →
        sp.c = stage4DecodeSeed modLimbs ofCanonical fallbackZero false cFinal (ω.getD sp.cSlot default) ∧
        stage4SeedDecided modLimbs false cFinal (ω.getD sp.cSlot default) = true ∧
        ∀ q k' c' b' r',
          runPrefix (ω.take sp.cSlot) (detProver >>= verif) ∅ (fun _ => none) #[] = Sum.inr ⟨q, k', c', b', r'⟩ →
          !isExpandQuery q = true)
  hWFixed : ∀ (b : Nat) (pref tail1 tail2 : List Digest32) (v1 v2 : Stage4View Proj) (sp1 sp2 : DecodedStage4 F k),
    pref.length = b →
    runView (detProver >>= verif) (pref ++ tail1) = some v1 → stage4OkW decode b v1 = true → decode v1 = some sp1 →
    runView (detProver >>= verif) (pref ++ tail2) = some v2 → stage4OkW decode b v2 = true → decode v2 = some sp2 →
    sp1.rU = sp2.rU ∧ sp1.wU + sp1.alpha * sp1.eU = sp2.wU + sp2.alpha * sp2.eU
  hVerifOrderU : ∀ (ω : List Digest32) (v : Stage4View Proj) (sp : DecodedStage4 F k)
    (j : Fin k) (hj : j.val + 1 < k),
    ω.length = N_max →
    runView (detProver >>= verif) ω = some v →
    decode v = some sp →
    listStrictlyInc (sp.slotsThroughU ⟨j.val + 1, hj⟩) = true →
    (detEval (fun _ d => d) default ω detProver ∅ (fun _ => none) #[]).2.2.2.size ≤ sp.uSlots ⟨j.val + 1, hj⟩ →
    ∀ q k' cPre0 bPre0 rPre0,
      runPrefix (ω.take (sp.uSlots ⟨j.val + 1, hj⟩)) (detProver >>= verif) ∅ (fun _ => none) #[] =
        Sum.inr ⟨q, k', cPre0, bPre0, rPre0⟩ →
      stage4SeedDecided modLimbs true cPre0 (ω.getD (sp.uSlots j) default) = true

/-- Additional `alpha`-slot trace hypotheses for Spartan (`stage4SolveAlpha` / `stage4DoubleCheck`). -/
structure Stage4AlphaHyp {F POut Full Proj : Type} [FieldModel F] [Fintype F] [DecidableEq F]
    {k : Nat}
    (modLimbs : Limbs4) (ofCanonical : Limbs4 → F) (fallbackZero : F)
    (detProver : OracleComp Sha256ROSpec POut)
    (verif : POut → OracleComp Sha256ROSpec (Option (Full × Proj × List ByteArray)))
    (decode : Stage4View Proj → Option (DecodedStage4 F k))
    (N_max : Nat) : Prop where
  hUniqA : SlotUniqueAfterProver detProver verif (stage4SlotAlpha decode)
  hKeyA : KeyMultiplicityBound (detProver >>= verif)
    (fun ch v => stage4OkAlpha decode (ch.getLastD 0) ch v)
    (fun ch => ch.getLastD 0) (fun pref => 2 ^ listDupCount pref)
  hTraceA : ∀ (ω : List Digest32) (v : Stage4View Proj) (sp : DecodedStage4 F k),
    ω.length = N_max →
    runView (detProver >>= verif) ω = some v →
    decode v = some sp →
    sp.hasAlpha = true →
    let cFinal := (detEval (fun _ d => d) default ω (detProver >>= verif) ∅ (fun _ => none) #[]).2.1
    sp.alphaSlot < v.2.2.length ∧
    (listStrictlyInc sp.slotsThroughAlpha = true →
      sp.alpha = stage4DecodeSeed modLimbs ofCanonical fallbackZero false cFinal (ω.getD sp.alphaSlot default) ∧
      stage4SeedDecided modLimbs false cFinal (ω.getD sp.alphaSlot default) = true ∧
      ∀ q k' c' b' r',
        runPrefix (ω.take sp.alphaSlot) (detProver >>= verif) ∅ (fun _ => none) #[] = Sum.inr ⟨q, k', c', b', r'⟩ →
        !isExpandQuery q = true)

namespace Stage4ErrAux

/-! ### Section 1B: Basic Properties of `stage4ExpandKeys`, `stage4DecodeSeed`, & `AllU` Multiplicity -/

lemma stage4ExpandKeys_length (seed : Digest32) :
    (stage4ExpandKeys seed).length = transcriptSqueezeMaxAttempts := by
  simp [stage4ExpandKeys]

lemma stage4ExpandKeys_nodup (seed : Digest32) : (stage4ExpandKeys seed).Nodup := by
  dsimp only [stage4ExpandKeys]
  refine List.Nodup.map_on ?_ List.nodup_range
  intro i hi j hj heq
  simp only [List.mem_range, transcriptSqueezeMaxAttempts] at hi hj
  have h1 := congrArg expandSeedOf heq
  rw [expandSeedOf_encodeExpandQueryBytes, expandSeedOf_encodeExpandQueryBytes] at h1
  have h2 : i.toUInt64 = j.toUInt64 := (Prod.mk.inj (Option.some.inj h1)).2
  have h3 := congrArg UInt64.toNat h2
  have hsz : UInt64.size = 2 ^ 64 := rfl
  rw [UInt64.toNat_ofNat', UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega),
    Nat.mod_eq_of_lt (by omega)] at h3
  exact h3

lemma mem_stage4ExpandKeys_expandSeedOf {seed : Digest32} {q : ByteArray}
    (hq : q ∈ stage4ExpandKeys seed) :
    ∃ i < transcriptSqueezeMaxAttempts,
      q = encodeExpandQueryBytes transcriptExpandDomainTag seed i.toUInt64 ∧
      expandSeedOf q = some (seed, i.toUInt64) := by
  simp only [stage4ExpandKeys, List.mem_map, List.mem_range] at hq
  rcases hq with ⟨i, hi, rfl⟩
  exact ⟨i, hi, rfl, expandSeedOf_encodeExpandQueryBytes seed i.toUInt64⟩

lemma isExpandQuery_of_mem_stage4ExpandKeys {seed : Digest32} {q : ByteArray}
    (hq : q ∈ stage4ExpandKeys seed) : isExpandQuery q = true := by
  obtain ⟨_, _, _, hex⟩ := mem_stage4ExpandKeys_expandSeedOf hq
  simp [isExpandQuery, hex]

lemma stage4ExpandKeys_disjoint_of_ne {s1 s2 : Digest32} (hne : s1 ≠ s2) :
    List.Disjoint (stage4ExpandKeys s1) (stage4ExpandKeys s2) := by
  intro q h1 h2
  obtain ⟨_, _, _, he1⟩ := mem_stage4ExpandKeys_expandSeedOf h1
  obtain ⟨_, _, _, he2⟩ := mem_stage4ExpandKeys_expandSeedOf h2
  rw [he1] at he2
  exact hne (Prod.mk.inj (Option.some.inj he2)).1

lemma firstAcceptedDigest_eq_of_decided (modLimbs : Limbs4) (nonZero : Bool)
    (c1 c2 : Sha256ROSpec.QueryCache) (hext : ∀ q v, c1 q = some v → c2 q = some v) :
    ∀ qs : List ByteArray,
      stage4KeysDecided modLimbs nonZero c1 qs = true →
      firstAcceptedDigest modLimbs nonZero (qs.map fun q => (c2 q).getD default) =
        firstAcceptedDigest modLimbs nonZero (qs.map fun q => (c1 q).getD default)
  | [], _ => rfl
  | q :: rest, hdec => by
      dsimp only [stage4KeysDecided] at hdec
      cases hq1 : c1 q with
      | none => simp [hq1] at hdec
      | some d =>
          rw [hq1] at hdec
          have hq2 : c2 q = some d := hext q d hq1
          simp only [List.map_cons, hq1, hq2, Option.getD_some, firstAcceptedDigest]
          by_cases hacc : digestAccepted modLimbs nonZero d = true
          · simp [hacc]
          · simp only [hacc, Bool.false_eq_true, ↓reduceIte] at hdec ⊢
            exact firstAcceptedDigest_eq_of_decided modLimbs nonZero c1 c2 hext rest hdec

lemma stage4DecodeSeed_eq_of_decided {F : Type} (modLimbs : Limbs4) (ofCanonical : Limbs4 → F)
    (fallback : F) (nonZero : Bool)
    (c1 c2 : Sha256ROSpec.QueryCache) (hext : ∀ q v, c1 q = some v → c2 q = some v)
    (seed : Digest32) (hdec : stage4SeedDecided modLimbs nonZero c1 seed = true) :
    stage4DecodeSeed modLimbs ofCanonical fallback nonZero c2 seed =
      stage4DecodeSeed modLimbs ofCanonical fallback nonZero c1 seed := by
  dsimp only [stage4DecodeSeed]
  rw [firstAcceptedDigest_eq_of_decided modLimbs nonZero c1 c2 hext (stage4ExpandKeys seed) hdec]

lemma stage4DecodeSeed_eq_of_agree {F : Type} (modLimbs : Limbs4) (ofCanonical : Limbs4 → F)
    (fallback : F) (nonZero : Bool)
    (c1 c2 : Sha256ROSpec.QueryCache) (seed : Digest32)
    (hagree : ∀ q ∈ stage4ExpandKeys seed, c1 q = c2 q) :
    stage4DecodeSeed modLimbs ofCanonical fallback nonZero c1 seed =
      stage4DecodeSeed modLimbs ofCanonical fallback nonZero c2 seed := by
  dsimp only [stage4DecodeSeed]
  have hmap : ((stage4ExpandKeys seed).map fun q => (c1 q).getD default) =
      ((stage4ExpandKeys seed).map fun q => (c2 q).getD default) :=
    List.map_congr_left fun q hq => by rw [hagree q hq]
  rw [hmap]

lemma digestAccepted_true_false_of_false (modLimbs : Limbs4) (nonZero : Bool) (d : Digest32)
    (h : digestAccepted modLimbs nonZero d = false) :
    digestAccepted modLimbs true d = false := by
  cases nonZero with
  | true => exact h
  | false =>
      simp only [digestAccepted, Bool.not_false, Bool.true_or, Bool.and_true] at h
      simp [digestAccepted, h]

/-- Variable-length prefix-free descending-chain branching bound: if `isStart` marks the unique
stopping vertices (no chain continues past a start vertex, and every non-start vertex must step
backward via `nextDigest`), then at most `2 ^ listDupCount pref` chains can start at `d_top`. -/
lemma descChainPrefixFree_card_le :
    ∀ (n : Nat) (pref : List Digest32), pref.length = n →
      ∀ (isStart : Nat → Bool) (nextDigest : Nat → Option Digest32)
        (d_top : Digest32) (S : Finset (List Nat)),
        (∀ l ∈ S, 0 < l.length ∧ l.headD 0 < n ∧ pref[l.headD 0]? = some d_top ∧
          IsDescChain pref nextDigest l ∧
          (∀ t ∈ l, isStart t = true ↔ t = l.getLastD 0)) →
        S.card ≤ 2 ^ listDupCount pref := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
      intro pref hLen isStart nextDigest d_top S hS
      let I : Finset Nat := (Finset.range n).filter (fun t => pref[t]? = some d_top)
      by_cases hIne : I.Nonempty
      · let t_max := I.max' hIne
        have ht_mem : t_max ∈ I := Finset.max'_mem I hIne
        have ht_lt : t_max < n := Finset.mem_range.mp (Finset.mem_filter.mp ht_mem).1
        have ht_get : pref[t_max]? = some d_top := (Finset.mem_filter.mp ht_mem).2
        have ht_ge : ∀ l ∈ S, l.headD 0 ≤ t_max := fun l hl => by
          have h := hS l hl
          exact Finset.le_max' I (l.headD 0) (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr h.2.1, h.2.2.1⟩)
        let S_eq := S.filter (fun l => l.headD 0 = t_max)
        let S_lt := S.filter (fun l => l.headD 0 ≠ t_max)
        have hSplit : S.card = S_eq.card + S_lt.card :=
          (Finset.card_filter_add_card_filter_not (s := S) (p := fun l => l.headD 0 = t_max)).symm
        have hTakeLen : (pref.take t_max).length = t_max := by
          rw [List.length_take, hLen]; exact Nat.min_eq_left (Nat.le_of_lt ht_lt)
        have hEqLe : S_eq.card ≤ 2 ^ listDupCount (pref.take t_max) := by
          by_cases hSt : isStart t_max = true
          · have hSub : S_eq ⊆ {[t_max]} := by
              intro l hl
              have hlS := (Finset.mem_filter.mp hl).1
              have hlH := (Finset.mem_filter.mp hl).2
              have hinfo := hS l hlS
              cases l with
              | nil => simp at hinfo
              | cons a rest =>
                  simp only [List.headD_cons] at hlH
                  subst hlH
                  cases rest with
                  | nil => simp
                  | cons b rest2 =>
                      exfalso
                      have hlastEq : t_max = (t_max :: b :: rest2).getLastD 0 :=
                        (hinfo.2.2.2.2 t_max (by simp)).mp hSt
                      have hdesc := hinfo.2.2.2.1
                      have hle := isDescChain_lt_head hdesc.2.2 ((t_max :: b :: rest2).getLastD 0) (by
                        have hgl : (t_max :: b :: rest2).getLastD 0 = (b :: rest2).getLastD 0 := by
                          simp [List.getLastD]
                        rw [hgl, list_getLastD_eq_getElem (b :: rest2) 0 (by simp)]
                        exact List.getElem_mem _)
                      simp only [List.headD_cons] at hle
                      have hlt := hdesc.1
                      omega
            exact (Finset.card_le_card hSub).trans (by
              simpa using Nat.one_le_pow (listDupCount (pref.take t_max)) 2 (by norm_num))
          · cases hnd : nextDigest t_max with
            | none =>
                have hEmpty : S_eq = ∅ := by
                  ext l; simp only [Finset.notMem_empty, iff_false]
                  intro hl
                  have hlS := (Finset.mem_filter.mp hl).1
                  have hlH := (Finset.mem_filter.mp hl).2
                  have hinfo := hS l hlS
                  cases l with
                  | nil => simp at hinfo
                  | cons hi rest =>
                      simp only [List.headD_cons] at hlH
                      subst hlH
                      cases rest with
                      | nil =>
                          have hstart := (hinfo.2.2.2.2 t_max (by simp)).mpr (by simp [List.getLastD])
                          exact hSt hstart
                      | cons lo rest2 =>
                          rcases hinfo.2.2.2.1 with ⟨hlo, hget, _⟩
                          rw [hnd] at hget
                          have hltN : lo < pref.length := by omega
                          rw [List.getElem?_eq_getElem hltN] at hget
                          cases hget
                rw [hEmpty]; simp
            | some d' =>
                have hInj : Set.InjOn List.tail (S_eq : Set (List Nat)) := by
                  intro l1 hl1 l2 hl2 htail
                  have h1 := Finset.mem_filter.mp hl1
                  have h2 := Finset.mem_filter.mp hl2
                  have hL1 := (hS l1 h1.1).1
                  have hL2 := (hS l2 h2.1).1
                  cases l1 with
                  | nil => simp at hL1
                  | cons a1 r1 =>
                      cases l2 with
                      | nil => simp at hL2
                      | cons a2 r2 =>
                          simp only [List.headD_cons] at h1 h2
                          simp only [List.tail_cons] at htail
                          rw [h1.2, h2.2, htail]
                rw [← Finset.card_image_of_injOn hInj]
                refine ih t_max ht_lt (pref.take t_max) hTakeLen isStart nextDigest d' (S_eq.image List.tail) ?_
                intro lt hlt
                rcases Finset.mem_image.mp hlt with ⟨l, hl, rfl⟩
                have hlS := (Finset.mem_filter.mp hl).1
                have hlH := (Finset.mem_filter.mp hl).2
                have hinfo := hS l hlS
                cases l with
                | nil => simp at hinfo
                | cons hi rest =>
                    simp only [List.headD_cons] at hlH
                    subst hlH
                    cases rest with
                    | nil =>
                        exfalso
                        exact hSt ((hinfo.2.2.2.2 t_max (by simp)).mpr (by simp [List.getLastD]))
                    | cons lo rest2 =>
                        rcases hinfo.2.2.2.1 with ⟨hlo, hget, hrest⟩
                        simp only [List.tail_cons, List.length_cons, List.headD_cons]
                        refine ⟨by omega, hlo, ?_, ?_, ?_⟩
                        · rw [List.getElem?_take_of_lt hlo, hget, hnd]
                        · refine isDescChain_take (fun x hx => ?_) hrest
                          have hle := isDescChain_lt_head hrest x hx
                          simp only [List.headD_cons] at hle
                          omega
                        · intro t ht
                          have hlast : (t_max :: lo :: rest2).getLastD 0 = (lo :: rest2).getLastD 0 := by
                            simp [List.getLastD]
                          rw [← hlast]
                          exact hinfo.2.2.2.2 t (List.mem_cons_of_mem t_max ht)
        by_cases hLtNe : S_lt.Nonempty
        · rcases hLtNe with ⟨l0, hl0⟩
          have hl0S := (Finset.mem_filter.mp hl0).1
          have hl0Ne := (Finset.mem_filter.mp hl0).2
          have hl0Le := ht_ge l0 hl0S
          have hl0Lt : l0.headD 0 < t_max := lt_of_le_of_ne hl0Le hl0Ne
          have hDup : listDupCount (pref.take t_max) + 1 ≤ listDupCount pref := by
            have hget0 := (hS l0 hl0S).2.2.1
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
            refine ih t_max ht_lt (pref.take t_max) hTakeLen isStart nextDigest d_top S_lt ?_
            intro l hl
            have hlS := (Finset.mem_filter.mp hl).1
            have hlNe := (Finset.mem_filter.mp hl).2
            have hlLt : l.headD 0 < t_max := lt_of_le_of_ne (ht_ge l hlS) hlNe
            have hinfo := hS l hlS
            refine ⟨hinfo.1, hlLt, ?_, ?_, hinfo.2.2.2.2⟩
            · rw [List.getElem?_take_of_lt hlLt]; exact hinfo.2.2.1
            · refine isDescChain_take (fun x hx => ?_) hinfo.2.2.2.1
              have hle := isDescChain_lt_head hinfo.2.2.2.1 x hx
              omega
          calc S.card = S_eq.card + S_lt.card := hSplit
            _ ≤ 2 ^ listDupCount (pref.take t_max) + 2 ^ listDupCount (pref.take t_max) :=
                Nat.add_le_add hEqLe hLtLe
            _ = 2 ^ (listDupCount (pref.take t_max) + 1) := by rw [pow_succ]; ring
            _ ≤ 2 ^ listDupCount pref := Nat.pow_le_pow_right (by norm_num) hDup
        · rw [Finset.not_nonempty_iff_eq_empty] at hLtNe
          rw [hSplit, hLtNe, Finset.card_empty, add_zero]
          exact hEqLe.trans (Nat.pow_le_pow_right (by norm_num) (listDupCount_take_le pref t_max))
      · have hEmpty : S = ∅ := by
          ext l; simp only [Finset.notMem_empty, iff_false]
          intro hl
          have h := hS l hl
          exact hIne ⟨l.headD 0, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr h.2.1, h.2.2.1⟩⟩
        rw [hEmpty]; simp

end Stage4ErrAux

/-- Generic helper to discharge `Stage4TraceHyp.hKeyAllU` from backward ratchet chain structure
where `isStartQ` distinguishes the `wSlot` query (`"ipa_u_scale"`) from `uSlots j` (`"ipa_round"`). -/
lemma keyMultiplicityBound_allU_of_backwardRatchetChain {Full Proj : Type}
    (progDet : OracleComp Sha256ROSpec (Option (Full × Proj × List ByteArray)))
    (ok : List Nat → Stage4View Proj → Bool)
    (maxLen : Nat) (isStartQ : ByteArray → Bool)
    (hChain : ∀ (ω : List Digest32) (ch : List Nat) (v : Stage4View Proj),
      runView progDet ω = some v → ok ch v = true →
      2 ≤ ch.length ∧ ch.length ≤ maxLen ∧
      (∀ (i : Nat) (hi : i + 1 < ch.length), ch[i] < ch[i + 1]) ∧
      ∃ qs : Fin ch.length → ByteArray,
        (∀ i : Fin ch.length,
          (detEval (fun _ d => d) default ω progDet ∅ (fun _ => none) #[]).2.2.1 (qs i) =
            some (ch[i.val]'i.isLt)) ∧
        (∀ i : Fin ch.length, isStartQ (qs i) = decide (i.val = 0)) ∧
        (∀ (i : Nat) (hi : i + 1 < ch.length),
          ratchetSeedOf (qs ⟨i + 1, hi⟩) =
            some (ω.getD (ch[i]'(by omega)) default))) :
    KeyMultiplicityBound progDet ok (fun l => l.getLastD 0) (fun pref => 2 ^ listDupCount pref) := by
  classical
  intro b pref hPrefLen
  by_cases hEx : ∃ (ch : List Nat) (tail : List Digest32) (v : Stage4View Proj),
      runView progDet (pref ++ tail) = some v ∧ ok ch v = true ∧ ch.getLastD 0 = b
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
        ratchetSeedOf (Classical.choose (Classical.choose_spec h))
      else none
    let isStart : Nat → Bool := fun t =>
      if h : ∃ (tail : List Digest32) (q : ByteArray),
          (detEval (fun _ d => d) default (pref ++ tail) progDet ∅ (fun _ => none) #[]).2.2.1 q = some t then
        isStartQ (Classical.choose (Classical.choose_spec h))
      else false
    have hNextEq : ∀ (t : Nat) (tail : List Digest32) (q : ByteArray),
        t ≤ b →
        (detEval (fun _ d => d) default (pref ++ tail) progDet ∅ (fun _ => none) #[]).2.2.1 q = some t →
        nextDigest t = ratchetSeedOf q := fun t tail q ht hb => by
      have hex : ∃ (tl : List Digest32) (q' : ByteArray),
          (detEval (fun _ d => d) default (pref ++ tl) progDet ∅ (fun _ => none) #[]).2.2.1 q' = some t :=
        ⟨tail, q, hb⟩
      dsimp only [nextDigest]
      rw [dite_eq_left hex]
      have hspec := Classical.choose_spec (Classical.choose_spec hex)
      rw [hq_unique t _ tail _ q ht hspec hb]
    have hStartEq : ∀ (t : Nat) (tail : List Digest32) (q : ByteArray),
        t ≤ b →
        (detEval (fun _ d => d) default (pref ++ tail) progDet ∅ (fun _ => none) #[]).2.2.1 q = some t →
        isStart t = isStartQ q := fun t tail q ht hb => by
      have hex : ∃ (tl : List Digest32) (q' : ByteArray),
          (detEval (fun _ d => d) default (pref ++ tl) progDet ∅ (fun _ => none) #[]).2.2.1 q' = some t :=
        ⟨tail, q, hb⟩
      dsimp only [isStart]
      rw [dite_eq_left hex]
      have hspec := Classical.choose_spec (Classical.choose_spec hex)
      rw [hq_unique t _ tail _ q ht hspec hb]
    rcases hChain (pref ++ tail0) ch0 v0 hr0 hok0 with ⟨hGe20, _, hInc0, qs0, hB0, _, hStep0⟩
    have hLastIdx0 : ch0[ch0.length - 1]'(by omega) = b := by
      have hgl := list_getLastD_eq_getElem ch0 0 (by omega)
      exact hgl.symm.trans hlast0
    have hndB : nextDigest b = some ((pref ++ tail0).getD (ch0[ch0.length - 2]'(by omega)) default) := by
      have hEqQ : qs0 ⟨ch0.length - 2 + 1, by omega⟩ = qs0 ⟨ch0.length - 1, by omega⟩ :=
        congrArg qs0 (Fin.ext (by dsimp only; omega))
      rw [hNextEq b tail0 (qs0 ⟨ch0.length - 1, by omega⟩) le_rfl (hLastIdx0 ▸ hB0 ⟨ch0.length - 1, by omega⟩),
        ← hEqQ]
      exact hStep0 (ch0.length - 2) (by omega)
    let d_top : Digest32 := (pref ++ tail0).getD (ch0[ch0.length - 2]'(by omega)) default
    let allCand : Finset (List Nat) :=
      (Finset.range (maxLen + 1)).biUnion fun L =>
        Finset.univ.image (fun f : Fin L → Fin (b + 1) => (List.finRange L).map (fun i => (f i).val))
    let S : Finset (List Nat) := allCand.filter (fun ch =>
      ∃ tail v, runView progDet (pref ++ tail) = some v ∧ ok ch v = true ∧ ch.getLastD 0 = b)
    have hMemS : ∀ (ch : List Nat) (tail : List Digest32) (v : Stage4View Proj),
        runView progDet (pref ++ tail) = some v → ok ch v = true → ch.getLastD 0 = b → ch ∈ S := by
      intro ch tail v hr hok hlast
      rcases hChain (pref ++ tail) ch v hr hok with ⟨hGe2, hLeMax, hInc, _⟩
      have hStrict : ∀ (i j : Nat) (hi : i < ch.length) (hj : j < ch.length), i < j → ch[i]'hi < ch[j]'hj := by
        intro i j hi hj hij
        exact listStrictlyInc_getElem_lt ch (listStrictlyInc_of_lt ch hInc) hi hj hij
      have hLastIdx : ch[ch.length - 1]'(by omega) = b := (list_getLastD_eq_getElem ch 0 (by omega)).symm.trans hlast
      have hAllLe : ∀ i : Fin ch.length, ch[i.val]'i.isLt ≤ b := fun i => by
        by_cases hEq : i.val = ch.length - 1
        · simp [hEq, hLastIdx]
        · exact Nat.le_of_lt (hLastIdx ▸ hStrict i.val (ch.length - 1) i.isLt (by omega) (by omega))
      refine Finset.mem_filter.mpr ⟨Finset.mem_biUnion.mpr ⟨ch.length, Finset.mem_range.mpr (by omega),
        Finset.mem_image.mpr ⟨fun i => ⟨ch[i.val]'i.isLt, by have := hAllLe i; omega⟩, Finset.mem_univ _, ?_⟩⟩,
        tail, v, hr, hok, hlast⟩
      apply List.ext_getElem
      · simp
      · intro i hi1 hi2; simp
    refine ⟨S, ?_, hMemS⟩
    let revTail : List Nat → List Nat := fun ch => ch.reverse.tail
    have hInj : Set.InjOn revTail (S : Set (List Nat)) := by
      intro ch1 h1 ch2 h2 heq
      rcases (Finset.mem_filter.mp h1).2 with ⟨t1, v1, hr1, hok1, hlast1⟩
      rcases (Finset.mem_filter.mp h2).2 with ⟨t2, v2, hr2, hok2, hlast2⟩
      have hL1 := (hChain (pref ++ t1) ch1 v1 hr1 hok1).1
      have hL2 := (hChain (pref ++ t2) ch2 v2 hr2 hok2).1
      have hne1 : ch1.reverse ≠ [] := by
        intro h; have := congrArg List.length h; rw [List.length_reverse, List.length_nil] at this; omega
      have hne2 : ch2.reverse ≠ [] := by
        intro h; have := congrArg List.length h; rw [List.length_reverse, List.length_nil] at this; omega
      have hHd1 : ch1.reverse.head hne1 = b := by
        match hr : ch1.reverse, hne1 with
        | [], h => exact absurd rfl h
        | a :: tl, _ => exact (list_getLastD_eq_head_reverse ch1 0 a tl hr).symm.trans hlast1
      have hHd2 : ch2.reverse.head hne2 = b := by
        match hr : ch2.reverse, hne2 with
        | [], h => exact absurd rfl h
        | a :: tl, _ => exact (list_getLastD_eq_head_reverse ch2 0 a tl hr).symm.trans hlast2
      have hRevEq : ch1.reverse = ch2.reverse := by
        rw [← List.cons_head_tail hne1, ← List.cons_head_tail hne2, hHd1, hHd2]
        exact congrArg (b :: ·) heq
      exact List.reverse_injective hRevEq
    rw [← Finset.card_image_of_injOn hInj]
    refine Stage4ErrAux.descChainPrefixFree_card_le b pref hPrefLen isStart nextDigest d_top (S.image revTail) ?_
    intro lt hlt
    rcases Finset.mem_image.mp hlt with ⟨ch, hch, rfl⟩
    rcases (Finset.mem_filter.mp hch).2 with ⟨tail, v, hr, hok, hlast⟩
    rcases hChain (pref ++ tail) ch v hr hok with ⟨hGe2, _, hInc, qs, hB, hStAll, hStep⟩
    have hStrict : ∀ (i j : Nat) (hi : i < ch.length) (hj : j < ch.length), i < j → ch[i]'hi < ch[j]'hj := by
      intro i j hi hj hij
      exact listStrictlyInc_getElem_lt ch (listStrictlyInc_of_lt ch hInc) hi hj hij
    have hLastIdx : ch[ch.length - 1]'(by omega) = b :=
      (list_getLastD_eq_getElem ch 0 (by omega)).symm.trans hlast
    have hRevTailLen : (revTail ch).length = ch.length - 1 := by
      dsimp only [revTail]; rw [List.length_tail, List.length_reverse]
    have hRevTailGet : ∀ (r : Nat) (hr : r < ch.length - 1),
        (revTail ch)[r]'(by rw [hRevTailLen]; exact hr) = ch[ch.length - 2 - r]'(by omega) := fun r hr => by
      dsimp only [revTail]
      rw [List.getElem_tail, List.getElem_reverse]
      congr 1; omega
    have hHead : (revTail ch).headD 0 = ch[ch.length - 2]'(by omega) := by
      have hne : 0 < (revTail ch).length := by rw [hRevTailLen]; omega
      have hHd0 : (revTail ch).headD 0 = (revTail ch)[0]'hne := by
        match revTail ch, hne with
        | a :: _, _ => rfl
      rw [hHd0, hRevTailGet 0 (by omega)]
      simp
    have hHeadLt : ch[ch.length - 2]'(by omega) < b :=
      hLastIdx ▸ hStrict (ch.length - 2) (ch.length - 1) (by omega) (by omega) (by omega)
    have hHeadGet : pref[ch[ch.length - 2]'(by omega)]? = some d_top := by
      have hEqQ : qs ⟨ch.length - 2 + 1, by omega⟩ = qs ⟨ch.length - 1, by omega⟩ :=
        congrArg qs (Fin.ext (by dsimp only; omega))
      have hnd := hNextEq b tail (qs ⟨ch.length - 1, by omega⟩) le_rfl
        (hLastIdx ▸ hB ⟨ch.length - 1, by omega⟩)
      rw [← hEqQ, hStep (ch.length - 2) (by omega)] at hnd
      have hltP : ch[ch.length - 2]'(by omega) < pref.length := by omega
      have hD : some ((pref ++ tail).getD (ch[ch.length - 2]'(by omega)) default) = some d_top :=
        hnd.symm.trans hndB
      rw [List.getD_eq_getElem?_getD, List.getElem?_append_left hltP, List.getElem?_eq_getElem hltP] at hD
      simpa [List.getElem?_eq_getElem hltP] using hD
    have hDesc : ∀ (r : Nat) (hr : r ≤ ch.length - 1), IsDescChain pref nextDigest ((revTail ch).drop r) := by
      intro r hr
      induction hrem : (ch.length - 1 - r) generalizing r with
      | zero =>
          have hEmpty : (revTail ch).drop r = [] := List.drop_eq_nil_of_le (by rw [hRevTailLen]; omega)
          rw [hEmpty]; trivial
      | succ d ihr =>
          cases d with
          | zero =>
              have hr1 : r < (revTail ch).length := by rw [hRevTailLen]; omega
              have hDrop : (revTail ch).drop r = [(revTail ch)[r]'hr1] := by
                rw [List.drop_eq_getElem_cons hr1, List.drop_eq_nil_of_le (by rw [hRevTailLen]; omega)]
              rw [hDrop]; trivial
          | succ d' =>
              have hr1 : r < (revTail ch).length := by rw [hRevTailLen]; omega
              have hr2 : r + 1 < (revTail ch).length := by rw [hRevTailLen]; omega
              have hDrop1 : (revTail ch).drop r = (revTail ch)[r]'hr1 :: (revTail ch).drop (r + 1) :=
                List.drop_eq_getElem_cons hr1
              have hDrop2 : (revTail ch).drop (r + 1) = (revTail ch)[r + 1]'hr2 :: (revTail ch).drop (r + 2) :=
                List.drop_eq_getElem_cons hr2
              rw [hDrop1, hDrop2]
              refine ⟨?_, ?_, ?_⟩
              · rw [hRevTailGet r (by omega), hRevTailGet (r + 1) (by omega)]
                have hidx : ch.length - 2 - (r + 1) + 1 = ch.length - 2 - r := by omega
                simpa [hidx] using hInc (ch.length - 2 - (r + 1)) (by omega)
              · rw [hRevTailGet r (by omega), hRevTailGet (r + 1) (by omega)]
                have hHiLt : ch[ch.length - 2 - r]'(by omega) < b :=
                  hLastIdx ▸ hStrict (ch.length - 2 - r) (ch.length - 1) (by omega) (by omega) (by omega)
                have hLoLt : ch[ch.length - 2 - (r + 1)]'(by omega) < pref.length := by
                  have := hStrict (ch.length - 2 - (r + 1)) (ch.length - 1) (by omega) (by omega) (by omega)
                  omega
                have hEqNd := hNextEq (ch[ch.length - 2 - r]'(by omega)) tail (qs ⟨ch.length - 2 - r, by omega⟩)
                  (Nat.le_of_lt hHiLt) (hB ⟨ch.length - 2 - r, by omega⟩)
                rw [hEqNd]
                have hSt := hStep (ch.length - 2 - (r + 1)) (by omega)
                have hEqQ : qs ⟨ch.length - 2 - r, by omega⟩ = qs ⟨ch.length - 2 - (r + 1) + 1, by omega⟩ :=
                  congrArg qs (Fin.ext (by dsimp only; omega))
                rw [hEqQ, hSt]
                rw [List.getD_eq_getElem?_getD, List.getElem?_append_left hLoLt, List.getElem?_eq_getElem hLoLt]
                rfl
              · rw [← hDrop2]
                exact ihr (r + 1) (by omega) (by omega)
    have hLastRevTail : (revTail ch).getLastD 0 = ch[0]'(by omega) := by
      rw [list_getLastD_eq_getElem (revTail ch) 0 (by rw [hRevTailLen]; omega)]
      have := hRevTailGet (ch.length - 2) (by omega)
      have hidx : ch.length - 2 - (ch.length - 2) = 0 := by omega
      have hlen1 : (revTail ch).length - 1 = ch.length - 2 := by omega
      simpa [hlen1, hidx] using this
    refine ⟨by rw [hRevTailLen]; omega, hHead ▸ hHeadLt, hHead ▸ hHeadGet, by simpa using hDesc 0 (Nat.zero_le _), ?_⟩
    intro t ht
    rw [hLastRevTail]
    obtain ⟨r, hr, rfl⟩ := List.getElem_of_mem ht
    have hrLt : r < ch.length - 1 := by omega
    rw [hRevTailGet r hrLt]
    have hLeB : ch[ch.length - 2 - r]'(by omega) ≤ b :=
      Nat.le_of_lt (hLastIdx ▸ hStrict (ch.length - 2 - r) (ch.length - 1) (by omega) (by omega) (by omega))
    rw [hStartEq (ch[ch.length - 2 - r]'(by omega)) tail (qs ⟨ch.length - 2 - r, by omega⟩) hLeB
      (hB ⟨ch.length - 2 - r, by omega⟩), hStAll ⟨ch.length - 2 - r, by omega⟩]
    by_cases hr0 : ch.length - 2 - r = 0
    · simp [hr0]
    · have hne : ch[ch.length - 2 - r]'(by omega) ≠ ch[0]'(by omega) :=
        Ne.symm (ne_of_lt (hStrict 0 (ch.length - 2 - r) (by omega) (by omega) (by omega)))
      simp [hr0, hne]
  · refine ⟨∅, by simp, fun key tail v hr hok hlast => False.elim (hEx ⟨key, tail, v, hr, hok, hlast⟩)⟩

/-! ### Section 2: `Bad512` Weighted Martingale & `S_hit` Field-Pair Bounds -/

namespace Stage4ErrAux

lemma digestAccepted_of_true (modLimbs : Limbs4) (nonZero : Bool) (d : Digest32)
    (h : digestAccepted modLimbs true d = true) :
    digestAccepted modLimbs nonZero d = true := by
  rw [digestAccepted_iff] at h ⊢
  exact ⟨h.1, fun _ => h.2 rfl⟩

lemma digestAccepted_false_of_any (modLimbs : Limbs4) (nonZero : Bool) (d : Digest32)
    (h : digestAccepted modLimbs nonZero d = true) :
    digestAccepted modLimbs false d = true := by
  rw [digestAccepted_iff] at h ⊢
  exact ⟨h.1, fun h0 => by cases h0⟩

def stage4ExpandSeedOf (q : ByteArray) : Option Digest32 :=
  match expandSeedOf q with
  | some (s, ctr) => if ctr.toNat < transcriptSqueezeMaxAttempts then some s else none
  | none => none

lemma stage4ExpandSeedOf_eq_some_iff (q : ByteArray) (s : Digest32) :
    stage4ExpandSeedOf q = some s ↔ q ∈ stage4ExpandKeys s := by
  constructor
  · intro h
    dsimp only [stage4ExpandSeedOf] at h
    cases hexp : expandSeedOf q with
    | none => simp [hexp] at h
    | some p =>
        rcases p with ⟨s', ctr⟩
        simp only [hexp] at h
        split_ifs at h with hlt
        · injection h with hs
          subst hs
          have hq := (expandSeedOf_eq_some_iff q s' ctr).mp hexp
          simp only [stage4ExpandKeys, List.mem_map, List.mem_range]
          refine ⟨ctr.toNat, hlt, ?_⟩
          have hctr : ctr.toNat.toUInt64 = ctr := by
            apply UInt64.toNat_inj.mp
            rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt ctr.toNat_lt_size]
          rw [hctr, hq]
  · intro hq
    obtain ⟨i, hi, _, hexp⟩ := mem_stage4ExpandKeys_expandSeedOf hq
    dsimp only [stage4ExpandSeedOf]
    rw [hexp]
    dsimp only
    have hiNat : i.toUInt64.toNat = i := by
      have hsz : UInt64.size = 2 ^ 64 := rfl
      simp only [transcriptSqueezeMaxAttempts] at hi
      rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
    rw [hiNat, ite_eq_left hi]

/-- Lightweight prefix-monotone tracker for `Bad512` seeds and prefix query-birth keys. -/
structure Bad512State where
  cache : Sha256ROSpec.QueryCache := ∅
  seenExpand : Finset ByteArray := ∅
  active : Finset Digest32 := ∅
  killed : Finset Digest32 := ∅
  counts : Digest32 → Nat := fun _ => 0
  seenKeys : Array ByteArray := #[]
  realized : Array Digest32 := #[]

def bad512Step (modLimbs : Limbs4) (q : ByteArray) (d : Digest32) (st : Bad512State) : Bad512State :=
  let cache' := st.cache.cacheQuery q d
  let seenKeys' := st.seenKeys.push q
  let realized' := st.realized.push d
  match stage4ExpandSeedOf q with
  | none => { st with cache := cache', seenKeys := seenKeys', realized := realized' }
  | some s =>
      let seen' := insert q st.seenExpand
      let frozen := decide (s ∈ st.active ∧ s ∉ st.killed ∧ 512 ≤ st.counts s)
      if frozen then
        { st with cache := cache', seenExpand := seen', seenKeys := seenKeys', realized := realized' }
      else if digestAccepted modLimbs true d then
        { st with
            cache := cache', seenExpand := seen',
            killed := insert s st.killed,
            counts := Function.update st.counts s (st.counts s + 1),
            seenKeys := seenKeys', realized := realized' }
      else
        { st with
            cache := cache', seenExpand := seen',
            active := insert s st.active,
            counts := Function.update st.counts s (st.counts s + 1),
            seenKeys := seenKeys', realized := realized' }

def bad512Eval {α : Type} (modLimbs : Limbs4) (tape : List Digest32)
    (oa : OracleComp Sha256ROSpec α) (st : Bad512State) : α × Bad512State :=
  OracleComp.construct
    (fun x st => (x, st))
    (fun q _ ih st =>
      match st.cache q with
      | some v => ih v st
      | none =>
          let d := tape.getD st.realized.size default
          ih d (bad512Step modLimbs q d st))
    oa st

def runPrefixBad512 {α : Type} (modLimbs : Limbs4) (pref : List Digest32)
    (oa : OracleComp Sha256ROSpec α) (st : Bad512State) :
    (α × Bad512State) ⊕ ((_q : ByteArray) × (Digest32 → OracleComp Sha256ROSpec α) × Bad512State) :=
  OracleComp.construct
    (fun x st => Sum.inl (x, st))
    (fun q k ih st =>
      match st.cache q with
      | some v => ih v st
      | none =>
          if st.realized.size < pref.length then
            let d := pref.getD st.realized.size default
            ih d (bad512Step modLimbs q d st)
          else
            Sum.inr ⟨q, k, st⟩)
    oa st

def frozenSet (st : Bad512State) : Finset Digest32 :=
  (st.active \ st.killed).filter fun s => 512 ≤ st.counts s

noncomputable def w512 (st : Bad512State) : ℝ≥0∞ :=
  ∑ s ∈ st.active \ st.killed, (3 / 4 : ℝ≥0∞) ^ (512 - st.counts s)

lemma frozenSet_card_le_w512 (st : Bad512State) :
    ((frozenSet st).card : ℝ≥0∞) ≤ w512 st := by
  have h1 : ((frozenSet st).card : ℝ≥0∞) =
      ∑ s ∈ frozenSet st, (3 / 4 : ℝ≥0∞) ^ (512 - st.counts s) := by
    rw [Finset.card_eq_sum_ones, Nat.cast_sum]
    refine Finset.sum_congr rfl fun s hs => ?_
    have hge : 512 ≤ st.counts s := (Finset.mem_filter.mp hs).2
    have hsub : 512 - st.counts s = 0 := by omega
    simp [hsub]
  rw [h1]
  exact Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)

lemma frozenSet_subset_bad512Step (modLimbs : Limbs4) (q : ByteArray) (d : Digest32) (st : Bad512State) :
    frozenSet st ⊆ frozenSet (bad512Step modLimbs q d st) := by
  intro s hs
  rcases Finset.mem_filter.mp hs with ⟨hdiff, hge⟩
  rcases Finset.mem_sdiff.mp hdiff with ⟨hact, hkil⟩
  dsimp only [bad512Step]
  cases hseed : stage4ExpandSeedOf q with
  | none =>
      exact Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨hact, hkil⟩, hge⟩
  | some s0 =>
      by_cases hEq : s = s0
      · subst hEq
        have hfr : decide (s ∈ st.active ∧ s ∉ st.killed ∧ 512 ≤ st.counts s) = true := by
          simp [hact, hkil, hge]
        simp only [hfr, ↓reduceIte, frozenSet, Finset.mem_filter, Finset.mem_sdiff]
        exact ⟨⟨hact, hkil⟩, hge⟩
      · dsimp only
        split_ifs
        · exact Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨hact, hkil⟩, hge⟩
        · refine Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨hact, ?_⟩, ?_⟩
          · simp [Finset.mem_insert, hEq, hkil]
          · simpa [Function.update_of_ne hEq] using hge
        · refine Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨?_, hkil⟩, ?_⟩
          · exact Finset.mem_insert_of_mem hact
          · simpa [Function.update_of_ne hEq] using hge

lemma frozenSet_subset_bad512Eval {α : Type} (modLimbs : Limbs4) (tape : List Digest32)
    (oa : OracleComp Sha256ROSpec α) :
    ∀ st : Bad512State, frozenSet st ⊆ frozenSet (bad512Eval modLimbs tape oa st).2 := by
  induction oa using OracleComp.inductionOn with
  | pure x => intro st; exact Finset.Subset.refl _
  | query_bind q k ih =>
      intro st
      change frozenSet st ⊆ frozenSet (match st.cache q with
        | some v => bad512Eval modLimbs tape (k v) st
        | none =>
            let d := tape.getD st.realized.size default
            bad512Eval modLimbs tape (k d) (bad512Step modLimbs q d st)).2
      cases hq : st.cache q with
      | some v => exact ih v st
      | none =>
          exact (frozenSet_subset_bad512Step modLimbs q _ st).trans (ih _ _)

lemma bad512Step_cache (modLimbs : Limbs4) (q : ByteArray) (d : Digest32) (st : Bad512State) :
    (bad512Step modLimbs q d st).cache = st.cache.cacheQuery q d := by
  dsimp only [bad512Step]
  cases stage4ExpandSeedOf q with
  | none => rfl
  | some _ => dsimp only; split_ifs <;> rfl

lemma bad512Step_realized (modLimbs : Limbs4) (q : ByteArray) (d : Digest32) (st : Bad512State) :
    (bad512Step modLimbs q d st).realized = st.realized.push d := by
  dsimp only [bad512Step]
  cases stage4ExpandSeedOf q with
  | none => rfl
  | some _ => dsimp only; split_ifs <;> rfl

lemma bad512Step_seenKeys (modLimbs : Limbs4) (q : ByteArray) (d : Digest32) (st : Bad512State) :
    (bad512Step modLimbs q d st).seenKeys = st.seenKeys.push q := by
  dsimp only [bad512Step]
  cases stage4ExpandSeedOf q with
  | none => rfl
  | some _ => dsimp only; split_ifs <;> rfl

lemma bad512Eval_eq_runPrefixBad512 {α : Type} (modLimbs : Limbs4) (pref tail : List Digest32)
    (oa : OracleComp Sha256ROSpec α) :
    ∀ st : Bad512State, st.realized.size ≤ pref.length →
      match runPrefixBad512 modLimbs pref oa st with
      | Sum.inl res => bad512Eval modLimbs (pref ++ tail) oa st = res
      | Sum.inr ⟨q, k, st'⟩ =>
          st'.cache q = none ∧ st'.realized.size = pref.length ∧
          bad512Eval modLimbs (pref ++ tail) oa st =
            bad512Eval modLimbs (pref ++ tail) (liftM (Sha256ROSpec.query q) >>= k) st' := by
  induction oa using OracleComp.inductionOn with
  | pure x => intro st _; rfl
  | query_bind q k ih =>
      intro st hsz
      change match (match st.cache q with
          | some v => runPrefixBad512 modLimbs pref (k v) st
          | none =>
              if st.realized.size < pref.length then
                let d := pref.getD st.realized.size default
                runPrefixBad512 modLimbs pref (k d) (bad512Step modLimbs q d st)
              else Sum.inr ⟨q, k, st⟩) with
        | Sum.inl res => bad512Eval modLimbs (pref ++ tail) (liftM (Sha256ROSpec.query q) >>= k) st = res
        | Sum.inr ⟨q', k', st'⟩ =>
            st'.cache q' = none ∧ st'.realized.size = pref.length ∧
            bad512Eval modLimbs (pref ++ tail) (liftM (Sha256ROSpec.query q) >>= k) st =
              bad512Eval modLimbs (pref ++ tail) (liftM (Sha256ROSpec.query q') >>= k') st'
      have hEv : bad512Eval modLimbs (pref ++ tail) (liftM (Sha256ROSpec.query q) >>= k) st =
          match st.cache q with
          | some v => bad512Eval modLimbs (pref ++ tail) (k v) st
          | none =>
              let d := (pref ++ tail).getD st.realized.size default
              bad512Eval modLimbs (pref ++ tail) (k d) (bad512Step modLimbs q d st) := rfl
      cases hq : st.cache q with
      | some v =>
          rw [hEv, hq]
          exact ih v st hsz
      | none =>
          by_cases hlt : st.realized.size < pref.length
          · simp only [hlt, ↓reduceIte]
            have hdEq : (pref ++ tail).getD st.realized.size default = pref.getD st.realized.size default := by
              simp [List.getD_eq_getElem?_getD, List.getElem?_append_left hlt]
            rw [hEv, hq, hdEq]
            exact ih _ (bad512Step modLimbs q _ st) (by rw [bad512Step_realized, Array.size_push]; omega)
          · simp only [hlt, ↓reduceIte]
            exact ⟨hq, by omega, trivial⟩

lemma runPrefixBad512_matches_runPrefix {α : Type} (modLimbs : Limbs4) (pref : List Digest32)
    (oa : OracleComp Sha256ROSpec α) :
    ∀ (st : Bad512State) (births : ByteArray → Option Nat),
      match runPrefix pref oa st.cache births st.realized, runPrefixBad512 modLimbs pref oa st with
      | Sum.inl res1, Sum.inl res2 => res1.1 = res2.1 ∧ res1.2.1 = res2.2.cache ∧ res1.2.2.2 = res2.2.realized
      | Sum.inr ⟨q1, k1, c1, _b1, r1⟩, Sum.inr ⟨q2, k2, st2⟩ =>
          q1 = q2 ∧ k1 = k2 ∧ c1 = st2.cache ∧ r1 = st2.realized
      | _, _ => False := by
  induction oa using OracleComp.inductionOn with
  | pure x =>
      intro st births
      exact ⟨rfl, rfl, rfl⟩
  | query_bind q k ih =>
      intro st births
      change match (match st.cache q with
          | some v => runPrefix pref (k v) st.cache births st.realized
          | none =>
              if st.realized.size < pref.length then
                let d := pref.getD st.realized.size default
                runPrefix pref (k d) (st.cache.cacheQuery q d)
                  (Function.update births q (some st.realized.size)) (st.realized.push d)
              else Sum.inr ⟨q, k, st.cache, births, st.realized⟩),
        (match st.cache q with
          | some v => runPrefixBad512 modLimbs pref (k v) st
          | none =>
              if st.realized.size < pref.length then
                let d := pref.getD st.realized.size default
                runPrefixBad512 modLimbs pref (k d) (bad512Step modLimbs q d st)
              else Sum.inr ⟨q, k, st⟩) with
        | Sum.inl res1, Sum.inl res2 => res1.1 = res2.1 ∧ res1.2.1 = res2.2.cache ∧ res1.2.2.2 = res2.2.realized
        | Sum.inr ⟨q1, k1, c1, _, r1⟩, Sum.inr ⟨q2, k2, st2⟩ =>
            q1 = q2 ∧ k1 = k2 ∧ c1 = st2.cache ∧ r1 = st2.realized
        | _, _ => False
      cases hq : st.cache q with
      | some v => exact ih v st births
      | none =>
          by_cases hlt : st.realized.size < pref.length
          · simp only [hlt, ↓reduceIte]
            have hstep := ih (pref.getD st.realized.size default)
              (bad512Step modLimbs q (pref.getD st.realized.size default) st)
              (Function.update births q (some st.realized.size))
            rwa [bad512Step_cache, bad512Step_realized] at hstep
          · simp only [hlt, ↓reduceIte]
            exact ⟨trivial, trivial, trivial, trivial⟩

structure WellFormedBad512 (modLimbs : Limbs4) (tape : List Digest32) (st : Bad512State) : Prop where
  keys_size : st.seenKeys.size = st.realized.size
  realized_eq : ∀ (i : Nat) (hi : i < st.realized.size), st.realized[i]'hi = tape.getD i default
  cache_of_seenKey : ∀ (i : Nat) (hi : i < st.seenKeys.size),
    st.cache (st.seenKeys[i]'hi) = some (st.realized[i]'(keys_size ▸ hi))
  seenKey_of_cache : ∀ q d, st.cache q = some d →
    ∃ (i : Nat) (hi : i < st.seenKeys.size), st.seenKeys[i]'hi = q ∧ st.realized[i]'(keys_size ▸ hi) = d
  zero_of_not_ak : ∀ s, s ∉ st.active → s ∉ st.killed → st.counts s = 0
  active_of_count_pos : ∀ s, 0 < st.counts s → s ∉ st.killed → s ∈ st.active
  seenExpand_iff : ∀ q, q ∈ st.seenExpand ↔ st.cache q ≠ none ∧ (stage4ExpandSeedOf q).isSome = true
  killed_sound : ∀ s, s ∈ st.killed →
    ∃ q ∈ st.seenExpand, ∃ d, st.cache q = some d ∧ stage4ExpandSeedOf q = some s ∧
      digestAccepted modLimbs true d = true
  counts_inv : ∀ s, s ∉ st.killed →
    (512 ≤ st.counts s ∧ s ∈ st.active) ∨
      st.counts s = (st.seenExpand.filter fun q => stage4ExpandSeedOf q == some s).card

lemma wellFormedBad512_empty (modLimbs : Limbs4) (tape : List Digest32) :
    WellFormedBad512 modLimbs tape {} where
  keys_size := rfl
  realized_eq _ hi := by simp at hi
  cache_of_seenKey _ hi := by simp at hi
  seenKey_of_cache _ _ h := by cases h
  zero_of_not_ak _ _ _ := rfl
  active_of_count_pos _ h _ := by simp at h
  seenExpand_iff _ := by simp
  killed_sound _ h := by simp at h
  counts_inv _ _ := Or.inr (by simp)

lemma wellFormedBad512_step (modLimbs : Limbs4) (tape : List Digest32)
    (q : ByteArray) (st : Bad512State)
    (hq : st.cache q = none) (hwf : WellFormedBad512 modLimbs tape st) :
    let d := tape.getD st.realized.size default
    WellFormedBad512 modLimbs tape (bad512Step modLimbs q d st) := by
  intro d
  set st' := bad512Step modLimbs q d st
  have hcache' : st'.cache = st.cache.cacheQuery q d := bad512Step_cache modLimbs q d st
  have hreal' : st'.realized = st.realized.push d := bad512Step_realized modLimbs q d st
  have hkeys' : st'.seenKeys = st.seenKeys.push q := bad512Step_seenKeys modLimbs q d st
  have hseen_not : q ∉ st.seenExpand := fun hm => ((hwf.seenExpand_iff q).mp hm).1 hq
  have hcache_eq : ∀ q', st'.cache q' = if q' = q then some d else st.cache q' := fun q' => by
    rw [hcache']
    by_cases hqq : q' = q
    · subst hqq; simp [QueryCache.cacheQuery]
    · simp [QueryCache.cacheQuery, Function.update, hqq]
  have hks : st'.seenKeys.size = st'.realized.size := by
    rw [hkeys', hreal', Array.size_push, Array.size_push, hwf.keys_size]
  have hreq : ∀ (i : Nat) (hi : i < st'.realized.size), st'.realized[i]'hi = tape.getD i default := by
    intro i hi
    have hi' : i < st.realized.size + 1 := by simpa [hreal', Array.size_push] using hi
    by_cases hlt : i < st.realized.size
    · simp only [hreal', Array.getElem_push_lt hlt]
      exact hwf.realized_eq i hlt
    · have heq : i = st.realized.size := by omega
      subst heq
      simp only [hreal', Array.getElem_push_eq]; rfl
  have hcos : ∀ (i : Nat) (hi : i < st'.seenKeys.size),
      st'.cache (st'.seenKeys[i]'hi) = some (st'.realized[i]'(hks ▸ hi)) := by
    intro i hi
    have hi' : i < st.seenKeys.size + 1 := by simpa [hkeys', Array.size_push] using hi
    by_cases hlt : i < st.seenKeys.size
    · have hltR : i < st.realized.size := hwf.keys_size ▸ hlt
      have hne : st.seenKeys[i]'hlt ≠ q := by
        intro heq
        have hc := hwf.cache_of_seenKey i hlt
        rw [heq, hq] at hc; cases hc
      have h1 : st'.seenKeys[i]'hi = st.seenKeys[i]'hlt := by
        simp [hkeys', Array.getElem_push_lt hlt]
      have h2 : st'.realized[i]'(hks ▸ hi) = st.realized[i]'hltR := by
        simp [hreal', Array.getElem_push_lt hltR]
      rw [h1, h2, hcache_eq, ite_eq_right hne]
      exact hwf.cache_of_seenKey i hlt
    · have heq : i = st.seenKeys.size := by omega
      have heqR : i = st.realized.size := by rw [heq, hwf.keys_size]
      have h1 : st'.seenKeys[i]'hi = q := by subst heq; simp [hkeys']
      have h2 : st'.realized[i]'(hks ▸ hi) = d := by subst heqR; simp [hreal']
      rw [h1, h2, hcache_eq]; simp
  have hsoc : ∀ q' d', st'.cache q' = some d' →
      ∃ (i : Nat) (hi : i < st'.seenKeys.size), st'.seenKeys[i]'hi = q' ∧ st'.realized[i]'(hks ▸ hi) = d' := by
    intro q' d' hc'
    rw [hcache_eq] at hc'
    by_cases hqq : q' = q
    · subst hqq
      simp only [↓reduceIte, Option.some.injEq] at hc'
      subst hc'
      refine ⟨st.seenKeys.size, by rw [hkeys', Array.size_push]; omega, ?_, ?_⟩
      · simp only [hkeys']; rw [Array.getElem_push_eq]
      · simp only [hreal']
        have hidx : st.seenKeys.size = st.realized.size := hwf.keys_size
        simp [hidx, Array.getElem_push_eq]
    · simp only [hqq, ↓reduceIte] at hc'
      obtain ⟨i, hi, h1, h2⟩ := hwf.seenKey_of_cache q' d' hc'
      have hiR : i < st.realized.size := hwf.keys_size ▸ hi
      refine ⟨i, by rw [hkeys', Array.size_push]; omega, ?_, ?_⟩
      · simp only [hkeys', Array.getElem_push_lt hi]; exact h1
      · simp only [hreal', Array.getElem_push_lt hiR]; exact h2
  cases hexp : stage4ExpandSeedOf q with
  | none =>
      have hst'_eq : st' = ({ st with cache := st.cache.cacheQuery q d, seenKeys := st.seenKeys.push q, realized := st.realized.push d } : Bad512State) := by
        simp [st', bad512Step, hexp]
      refine ⟨hks, hreq, hcos, hsoc, ?_, ?_, ?_, ?_, ?_⟩
      · rw [hst'_eq]; exact hwf.zero_of_not_ak
      · rw [hst'_eq]; exact hwf.active_of_count_pos
      · intro q'
        rw [hst'_eq]; dsimp only
        rw [hwf.seenExpand_iff]
        by_cases hqq : q' = q
        · subst hqq; simp [hq, hexp]
        · have hne : st.cache.cacheQuery q d q' = st.cache q' := by
            simp [QueryCache.cacheQuery, Function.update, hqq]
          rw [hne]
      · intro s hs
        rw [hst'_eq] at hs ⊢; dsimp only at hs ⊢
        obtain ⟨q', hq'm, d', hq'c, hq's, hq'a⟩ := hwf.killed_sound s hs
        have hne : q' ≠ q := fun h => hseen_not (h ▸ hq'm)
        exact ⟨q', hq'm, d', by simp [QueryCache.cacheQuery, Function.update, hne, hq'c], hq's, hq'a⟩
      · intro s hs
        rw [hst'_eq] at hs ⊢; exact hwf.counts_inv s hs
  | some s0 =>
      have hseen' : st'.seenExpand = insert q st.seenExpand := by
        dsimp only [st', bad512Step]; rw [hexp]; dsimp only; split_ifs <;> rfl
      have hseenIff : ∀ q', q' ∈ st'.seenExpand ↔ st'.cache q' ≠ none ∧ (stage4ExpandSeedOf q').isSome = true := by
        intro q'
        rw [hseen', Finset.mem_insert, hcache_eq]
        by_cases hqq : q' = q
        · subst hqq; simp [hexp]
        · simp [hqq, hwf.seenExpand_iff q']
      by_cases hfr : s0 ∈ st.active ∧ s0 ∉ st.killed ∧ 512 ≤ st.counts s0
      · have hfrB : decide (s0 ∈ st.active ∧ s0 ∉ st.killed ∧ 512 ≤ st.counts s0) = true := by
          simp [hfr]
        have hst'_eq : st' = { st with
            cache := st.cache.cacheQuery q d,
            seenExpand := insert q st.seenExpand,
            seenKeys := st.seenKeys.push q, realized := st.realized.push d } := by
          dsimp only [st', bad512Step]; rw [hexp]; simp [hfrB]
        refine ⟨hks, hreq, hcos, hsoc, ?_, ?_, hseenIff, ?_, ?_⟩
        · rw [hst'_eq]; exact hwf.zero_of_not_ak
        · rw [hst'_eq]; exact hwf.active_of_count_pos
        · intro s hs
          rw [hst'_eq] at hs; dsimp only at hs
          obtain ⟨q', hq'm, d', hq'c, hq's, hq'a⟩ := hwf.killed_sound s hs
          have hne : q' ≠ q := fun h => hseen_not (h ▸ hq'm)
          exact ⟨q', hseen' ▸ Finset.mem_insert_of_mem hq'm, d', by rw [hcache_eq, ite_eq_right hne]; exact hq'c, hq's, hq'a⟩
        · intro s hs
          have hs0 : s ∉ st.killed := by rw [hst'_eq] at hs; exact hs
          have hactEq : st'.active = st.active := by rw [hst'_eq]
          have hcntEq : st'.counts = st.counts := by rw [hst'_eq]
          rw [hactEq, hcntEq]
          by_cases hEq : s = s0
          · subst hEq; exact Or.inl ⟨hfr.2.2, hfr.1⟩
          · have hflt : (st'.seenExpand.filter fun q' => stage4ExpandSeedOf q' == some s) =
                (st.seenExpand.filter fun q' => stage4ExpandSeedOf q' == some s) := by
              rw [hseen', Finset.filter_insert]
              have : (stage4ExpandSeedOf q == some s) = false := by simp [hexp, Ne.symm hEq]
              simp [this]
            rw [hflt]; exact hwf.counts_inv s hs0
      · have hfrB : decide (s0 ∈ st.active ∧ s0 ∉ st.killed ∧ 512 ≤ st.counts s0) = false := by
          simp [hfr]
        cases hacc : digestAccepted modLimbs true d with
        | true =>
            have hst'_eq : st' = { st with
                cache := st.cache.cacheQuery q d,
                seenExpand := insert q st.seenExpand,
                killed := insert s0 st.killed,
                counts := Function.update st.counts s0 (st.counts s0 + 1),
                seenKeys := st.seenKeys.push q, realized := st.realized.push d } := by
              dsimp only [st', bad512Step]; rw [hexp]; simp [hfrB, hacc]
            refine ⟨hks, hreq, hcos, hsoc, ?_, ?_, hseenIff, ?_, ?_⟩
            · intro s ha hk
              rw [hst'_eq] at ha hk ⊢; dsimp only at ha hk ⊢
              have hne : s ≠ s0 := fun h => hk (h ▸ Finset.mem_insert_self _ _)
              have hnk : s ∉ st.killed := fun h => hk (Finset.mem_insert_of_mem h)
              rw [Function.update_of_ne hne]; exact hwf.zero_of_not_ak s ha hnk
            · intro s hpos hk
              rw [hst'_eq] at hpos hk ⊢; dsimp only at hpos hk ⊢
              have hne : s ≠ s0 := fun h => hk (h ▸ Finset.mem_insert_self _ _)
              have hnk : s ∉ st.killed := fun h => hk (Finset.mem_insert_of_mem h)
              rw [Function.update_of_ne hne] at hpos
              exact hwf.active_of_count_pos s hpos hnk
            · intro s hs
              rw [hst'_eq] at hs; dsimp only at hs
              rcases Finset.mem_insert.mp hs with rfl | hsOld
              · exact ⟨q, hseen' ▸ Finset.mem_insert_self _ _, d, by rw [hcache_eq]; simp, hexp, hacc⟩
              · obtain ⟨q', hq'm, d', hq'c, hq's, hq'a⟩ := hwf.killed_sound s hsOld
                have hne : q' ≠ q := fun h => hseen_not (h ▸ hq'm)
                exact ⟨q', hseen' ▸ Finset.mem_insert_of_mem hq'm, d', by rw [hcache_eq, ite_eq_right hne]; exact hq'c, hq's, hq'a⟩
            · intro s hk
              have hne : s ≠ s0 := fun h => hk (by rw [hst'_eq]; exact h ▸ Finset.mem_insert_self _ _)
              have hnk : s ∉ st.killed := fun h => hk (by rw [hst'_eq]; exact Finset.mem_insert_of_mem h)
              have hactEq : st'.active = st.active := by rw [hst'_eq]
              have hcntEq : st'.counts s = st.counts s := by rw [hst'_eq]; exact Function.update_of_ne hne _ _
              have hflt : (st'.seenExpand.filter fun q' => stage4ExpandSeedOf q' == some s) =
                  (st.seenExpand.filter fun q' => stage4ExpandSeedOf q' == some s) := by
                rw [hseen', Finset.filter_insert]
                have : (stage4ExpandSeedOf q == some s) = false := by simp [hexp, Ne.symm hne]
                simp [this]
              rw [hactEq, hcntEq, hflt]
              exact hwf.counts_inv s hnk
        | false =>
            have hst'_eq : st' = { st with
                cache := st.cache.cacheQuery q d,
                seenExpand := insert q st.seenExpand,
                active := insert s0 st.active,
                counts := Function.update st.counts s0 (st.counts s0 + 1),
                seenKeys := st.seenKeys.push q, realized := st.realized.push d } := by
              dsimp only [st', bad512Step]; rw [hexp]; simp [hfrB, hacc]
            refine ⟨hks, hreq, hcos, hsoc, ?_, ?_, hseenIff, ?_, ?_⟩
            · intro s ha hk
              rw [hst'_eq] at ha hk ⊢; dsimp only at ha hk ⊢
              have hne : s ≠ s0 := fun h => ha (h ▸ Finset.mem_insert_self _ _)
              have hna : s ∉ st.active := fun h => ha (Finset.mem_insert_of_mem h)
              rw [Function.update_of_ne hne]; exact hwf.zero_of_not_ak s hna hk
            · intro s hpos hk
              rw [hst'_eq] at hpos hk ⊢; dsimp only at hpos hk ⊢
              by_cases hEq : s = s0
              · subst hEq; exact Finset.mem_insert_self _ _
              · rw [Function.update_of_ne hEq] at hpos
                exact Finset.mem_insert_of_mem (hwf.active_of_count_pos s hpos hk)
            · intro s hs
              rw [hst'_eq] at hs; dsimp only at hs
              obtain ⟨q', hq'm, d', hq'c, hq's, hq'a⟩ := hwf.killed_sound s hs
              have hne : q' ≠ q := fun h => hseen_not (h ▸ hq'm)
              exact ⟨q', hseen' ▸ Finset.mem_insert_of_mem hq'm, d', by rw [hcache_eq, ite_eq_right hne]; exact hq'c, hq's, hq'a⟩
            · intro s hk
              have hnk : s ∉ st.killed := by rw [hst'_eq] at hk; exact hk
              by_cases hEq : s = s0
              · subst hEq
                have hcntEq : st'.counts s = st.counts s + 1 := by rw [hst'_eq]; exact Function.update_self _ _ _
                have hflt : (st'.seenExpand.filter fun q' => stage4ExpandSeedOf q' == some s) =
                    insert q (st.seenExpand.filter fun q' => stage4ExpandSeedOf q' == some s) := by
                  rw [hseen', Finset.filter_insert]; simp [hexp]
                have hnotMem : q ∉ st.seenExpand.filter fun q' => stage4ExpandSeedOf q' == some s :=
                  fun h => hseen_not (Finset.mem_filter.mp h).1
                rcases hwf.counts_inv s hnk with ⟨h512, hact⟩ | hcard
                · exact False.elim (hfr ⟨hact, hnk, h512⟩)
                · right
                  rw [hcntEq, hflt, Finset.card_insert_of_notMem hnotMem, hcard]
              · have hcntEq : st'.counts s = st.counts s := by rw [hst'_eq]; exact Function.update_of_ne hEq _ _
                have hflt : (st'.seenExpand.filter fun q' => stage4ExpandSeedOf q' == some s) =
                    (st.seenExpand.filter fun q' => stage4ExpandSeedOf q' == some s) := by
                  rw [hseen', Finset.filter_insert]
                  have : (stage4ExpandSeedOf q == some s) = false := by simp [hexp, Ne.symm hEq]
                  simp [this]
                rw [hcntEq, hflt]
                rcases hwf.counts_inv s hnk with ⟨h512, hact⟩ | hcard
                · exact Or.inl ⟨h512, by rw [hst'_eq]; exact Finset.mem_insert_of_mem hact⟩
                · exact Or.inr hcard

lemma wellFormedBad512_runPrefixBad512 {α : Type} (modLimbs : Limbs4) (pref : List Digest32)
    (oa : OracleComp Sha256ROSpec α) :
    ∀ st : Bad512State, WellFormedBad512 modLimbs pref st →
      match runPrefixBad512 modLimbs pref oa st with
      | Sum.inl (_, st') => WellFormedBad512 modLimbs pref st'
      | Sum.inr ⟨_, _, st'⟩ => WellFormedBad512 modLimbs pref st' := by
  induction oa using OracleComp.inductionOn with
  | pure x => intro st hwf; exact hwf
  | query_bind q k ih =>
      intro st hwf
      change match (match st.cache q with
          | some v => runPrefixBad512 modLimbs pref (k v) st
          | none =>
              if st.realized.size < pref.length then
                let d := pref.getD st.realized.size default
                runPrefixBad512 modLimbs pref (k d) (bad512Step modLimbs q d st)
              else Sum.inr ⟨q, k, st⟩) with
        | Sum.inl (_, st') => WellFormedBad512 modLimbs pref st'
        | Sum.inr ⟨_, _, st'⟩ => WellFormedBad512 modLimbs pref st'
      cases hq : st.cache q with
      | some v => exact ih v st hwf
      | none =>
          by_cases hlt : st.realized.size < pref.length
          · simp only [hlt, ↓reduceIte]
            exact ih _ _ (wellFormedBad512_step modLimbs pref q st hq hwf)
          · simp only [hlt, ↓reduceIte]; exact hwf

lemma bad512_mem_frozenSet_of_512_rejected (modLimbs : Limbs4) (tape : List Digest32)
    (st : Bad512State) (hwf : WellFormedBad512 modLimbs tape st) (s : Digest32)
    (hNoAcc : ∀ q ∈ stage4ExpandKeys s, ∀ d, st.cache q = some d → digestAccepted modLimbs true d = false)
    (h512 : 512 ≤ ((stage4ExpandKeys s).toFinset.filter fun q => decide (st.cache q ≠ none)).card) :
    s ∈ frozenSet st := by
  have hNotKil : s ∉ st.killed := by
    intro hkil
    obtain ⟨q, _, d, hqc, hqs, hacc⟩ := hwf.killed_sound s hkil
    have hmem : q ∈ stage4ExpandKeys s := (stage4ExpandSeedOf_eq_some_iff q s).mp hqs
    have hfal := hNoAcc q hmem d hqc
    rw [hacc] at hfal; cases hfal
  have hSub : ((stage4ExpandKeys s).toFinset.filter fun q => decide (st.cache q ≠ none)) ⊆
      st.seenExpand.filter fun q => stage4ExpandSeedOf q == some s := by
    intro q hq
    rcases Finset.mem_filter.mp hq with ⟨hIn, hNe⟩
    have hMem : q ∈ stage4ExpandKeys s := List.mem_toFinset.mp hIn
    have hSeed : stage4ExpandSeedOf q = some s := (stage4ExpandSeedOf_eq_some_iff q s).mpr hMem
    refine Finset.mem_filter.mpr ⟨(hwf.seenExpand_iff q).mpr ⟨of_decide_eq_true hNe, by simp [hSeed]⟩, by simp [hSeed]⟩
  have hCard512 : 512 ≤ (st.seenExpand.filter fun q => stage4ExpandSeedOf q == some s).card :=
    h512.trans (Finset.card_le_card hSub)
  rcases hwf.counts_inv s hNotKil with ⟨hge, hact⟩ | hEq
  · exact Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨hact, hNotKil⟩, hge⟩
  · have hge : 512 ≤ st.counts s := hEq ▸ hCard512
    have hact : s ∈ st.active := hwf.active_of_count_pos s (by omega) hNotKil
    exact Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨hact, hNotKil⟩, hge⟩

lemma lintegral_dupMult_le (pref : List Digest32) :
    letI : MeasurableSpace Digest32 := ⊤
    (∫⁻ d : Digest32, (if d ∈ pref then (2 : ℝ≥0∞) else 1) ∂𝒟[($ᵗ Digest32 : ProbComp Digest32)]) ≤
      1 + (pref.length : ℝ≥0∞) / (2 ^ 256 : ℝ≥0∞) := by
  let : MeasurableSpace Digest32 := ⊤
  have hpt : ∀ d : Digest32, (if d ∈ pref then (2 : ℝ≥0∞) else 1) =
      1 + (if d ∈ pref.toFinset then (1 : ℝ≥0∞) else 0) := fun d => by
    by_cases h : d ∈ pref
    · have h' : d ∈ pref.toFinset := List.mem_toFinset.mpr h
      simp [h, h', one_add_one_eq_two]
    · have h' : d ∉ pref.toFinset := fun hm => h (List.mem_toFinset.mp hm)
      simp [h, h']
  simp_rw [hpt]
  rw [MeasureTheory.lintegral_add_left Measurable.of_discrete,
    MeasureTheory.lintegral_const, evalDist_apply_univ_eq_one, mul_one,
    lintegral_uniformDigest32_mem_finset pref.toFinset]
  gcongr
  exact_mod_cast List.toFinset_card_le pref

lemma lintegral_dupMult_mul_w512_step_le (modLimbs : Limbs4) (nMod : Nat)
    (hMod : modLimbs.toNat = nMod) (hBound : nMod < 2 ^ 255) (h254 : 2 ^ 254 < nMod)
    (pref : List Digest32) (hPrefLt : pref.length < 2 ^ 254)
    (q : ByteArray) (st : Bad512State) (hwf : WellFormedBad512 modLimbs pref st) :
    letI : MeasurableSpace Digest32 := ⊤
    (∫⁻ d : Digest32,
        (if d ∈ pref then (2 : ℝ≥0∞) else 1) * w512 (bad512Step modLimbs q d st)
        ∂𝒟[($ᵗ Digest32 : ProbComp Digest32)]) ≤
      (1 + (pref.length : ℝ≥0∞) / (2 ^ 256 : ℝ≥0∞)) * w512 st + (3 / 4 : ℝ≥0∞) ^ 512 := by
  let : MeasurableSpace Digest32 := ⊤
  have hMult := lintegral_dupMult_le pref
  cases hexp : stage4ExpandSeedOf q with
  | none =>
      have hcon : ∀ d, w512 (bad512Step modLimbs q d st) = w512 st := fun d => by
        dsimp only [w512, bad512Step]; rw [hexp]
      simp_rw [hcon]
      rw [MeasureTheory.lintegral_mul_const _ Measurable.of_discrete]
      exact (mul_le_mul_of_nonneg_right hMult bot_le).trans le_self_add
  | some s0 =>
      by_cases hfr : s0 ∈ st.active ∧ s0 ∉ st.killed ∧ 512 ≤ st.counts s0
      · have hfrB : decide (s0 ∈ st.active ∧ s0 ∉ st.killed ∧ 512 ≤ st.counts s0) = true := by simp [hfr]
        have hcon : ∀ d, w512 (bad512Step modLimbs q d st) = w512 st := fun d => by
          dsimp only [w512, bad512Step]; rw [hexp]; simp [hfrB]
        simp_rw [hcon]
        rw [MeasureTheory.lintegral_mul_const _ Measurable.of_discrete]
        exact (mul_le_mul_of_nonneg_right hMult bot_le).trans le_self_add
      · have hfrB : decide (s0 ∈ st.active ∧ s0 ∉ st.killed ∧ 512 ≤ st.counts s0) = false := by simp [hfr]
        let restSum : ℝ≥0∞ :=
          ((st.active \ st.killed) \ {s0}).sum fun s => (3 / 4 : ℝ≥0∞) ^ (512 - st.counts s)
        have hsplitSt : restSum +
            (if s0 ∈ st.active \ st.killed then (3 / 4 : ℝ≥0∞) ^ (512 - st.counts s0) else 0) = w512 st := by
          dsimp only [restSum, w512]
          by_cases hs0 : s0 ∈ st.active \ st.killed
          · rw [ite_eq_left hs0, ← Finset.erase_eq, Finset.sum_erase_add _ _ hs0]
          · rw [ite_eq_right hs0, add_zero, ← Finset.erase_eq, Finset.erase_eq_self.mpr hs0]
        have hdiff : ∀ d : Digest32, w512 (bad512Step modLimbs q d st) ≤
            restSum +
            (if s0 ∈ st.killed then 0
             else if digestAccepted modLimbs true d = false then
               (3 / 4 : ℝ≥0∞) ^ (512 - (st.counts s0 + 1))
             else 0) := by
          intro d
          set st' := bad512Step modLimbs q d st
          have hSplit' : w512 st' =
              ((st'.active \ st'.killed) \ {s0}).sum (fun s => (3 / 4 : ℝ≥0∞) ^ (512 - st'.counts s)) +
              (if s0 ∈ st'.active \ st'.killed then (3 / 4 : ℝ≥0∞) ^ (512 - st'.counts s0) else 0) := by
            dsimp only [w512]
            by_cases hs0 : s0 ∈ st'.active \ st'.killed
            · rw [ite_eq_left hs0, ← Finset.erase_eq, Finset.sum_erase_add _ _ hs0]
            · rw [ite_eq_right hs0, add_zero, ← Finset.erase_eq, Finset.erase_eq_self.mpr hs0]
          rw [hSplit']
          have hst'_act : st'.active = if digestAccepted modLimbs true d then st.active else insert s0 st.active := by
            dsimp only [st', bad512Step]; rw [hexp]; simp only [hfrB, Bool.false_eq_true, ↓reduceIte]
            split_ifs <;> rfl
          have hst'_kil : st'.killed = if digestAccepted modLimbs true d then insert s0 st.killed else st.killed := by
            dsimp only [st', bad512Step]; rw [hexp]; simp only [hfrB, Bool.false_eq_true, ↓reduceIte]
            split_ifs <;> rfl
          have hst'_cnt : st'.counts = Function.update st.counts s0 (st.counts s0 + 1) := by
            dsimp only [st', bad512Step]; rw [hexp]; simp only [hfrB, Bool.false_eq_true, ↓reduceIte]
            split_ifs <;> rfl
          refine add_le_add ?_ ?_
          · have hother : ∀ s ∈ (st'.active \ st'.killed) \ {s0},
                (3 / 4 : ℝ≥0∞) ^ (512 - st'.counts s) = (3 / 4 : ℝ≥0∞) ^ (512 - st.counts s) := fun s hs => by
              have hne : s ≠ s0 := Finset.mem_singleton.not.mp (Finset.mem_sdiff.mp hs).2
              rw [hst'_cnt, Function.update_of_ne hne]
            have hsub : (st'.active \ st'.killed) \ {s0} ⊆ (st.active \ st.killed) \ {s0} := by
              intro s hs
              rcases Finset.mem_sdiff.mp hs with ⟨h1, h2⟩
              rcases Finset.mem_sdiff.mp h1 with ⟨ha', hk'⟩
              have hne : s ≠ s0 := by simpa using h2
              refine Finset.mem_sdiff.mpr ⟨Finset.mem_sdiff.mpr ⟨?_, ?_⟩, h2⟩
              · rw [hst'_act] at ha'
                cases hd : digestAccepted modLimbs true d
                · simp only [hd, Bool.false_eq_true, ↓reduceIte, Finset.mem_insert] at ha'
                  exact ha'.resolve_left hne
                · simp only [hd, ↓reduceIte] at ha'; exact ha'
              · intro hk; apply hk'; rw [hst'_kil]
                cases digestAccepted modLimbs true d <;> simp [hk]
            rw [Finset.sum_congr rfl hother]
            exact Finset.sum_le_sum_of_subset hsub
          · by_cases hkil : s0 ∈ st.killed
            · have hk' : s0 ∈ st'.killed := by rw [hst'_kil]; cases digestAccepted modLimbs true d <;> simp [hkil]
              have hnot : s0 ∉ st'.active \ st'.killed := fun h => (Finset.mem_sdiff.mp h).2 hk'
              simp [hkil, hnot]
            · simp only [hkil, ↓reduceIte]
              cases hacc : digestAccepted modLimbs true d
              · have hcnt0 : st'.counts s0 = st.counts s0 + 1 := by rw [hst'_cnt, Function.update_self]
                have ha' : s0 ∈ st'.active \ st'.killed := by
                  refine Finset.mem_sdiff.mpr ⟨?_, ?_⟩
                  · rw [hst'_act, hacc]; exact Finset.mem_insert_self _ _
                  · rw [hst'_kil, hacc]; exact hkil
                simp [ha', hcnt0]
              · have hk' : s0 ∈ st'.killed := by rw [hst'_kil, hacc]; exact Finset.mem_insert_self _ _
                have hnot : s0 ∉ st'.active \ st'.killed := fun h => (Finset.mem_sdiff.mp h).2 hk'
                simp [hnot]
        have hRejMult :
            (∫⁻ d : Digest32,
              (if d ∈ pref then (2 : ℝ≥0∞) else 1) *
                (if digestAccepted modLimbs true d = false then (1 : ℝ≥0∞) else 0)
              ∂𝒟[($ᵗ Digest32 : ProbComp Digest32)]) ≤ (3 / 4 : ℝ≥0∞) := by
          have hpt : ∀ d : Digest32,
              (if d ∈ pref then (2 : ℝ≥0∞) else 1) *
                (if digestAccepted modLimbs true d = false then (1 : ℝ≥0∞) else 0) ≤
              (if digestAccepted modLimbs true d = false then (1 : ℝ≥0∞) else 0) +
              (if d ∈ pref.toFinset then (1 : ℝ≥0∞) else 0) := fun d => by
            by_cases h1 : d ∈ pref <;> by_cases h2 : digestAccepted modLimbs true d = false
            · have h1' : d ∈ pref.toFinset := List.mem_toFinset.mpr h1
              simp [h1, h1', h2, one_add_one_eq_two]
            · simp [h1, h2]
            · have h1' : d ∉ pref.toFinset := fun hm => h1 (List.mem_toFinset.mp hm)
              simp [h1, h1', h2]
            · simp [h1, h2]
          refine (MeasureTheory.lintegral_mono hpt).trans ?_
          rw [MeasureTheory.lintegral_add_left Measurable.of_discrete,
            lintegral_uniformDigest32_mem_finset pref.toFinset]
          have h1 : (∫⁻ d : Digest32,
              (if digestAccepted modLimbs true d = false then (1 : ℝ≥0∞) else 0)
              ∂𝒟[($ᵗ Digest32 : ProbComp Digest32)]) ≤ (1 / 2 : ℝ≥0∞) := by
            have hInd : (fun d : Digest32 => if digestAccepted modLimbs true d = false then (1 : ℝ≥0∞) else 0) =
                Set.indicator {d : Digest32 | digestAccepted modLimbs true d = false} (fun _ => 1) := by
              ext d; simp [Set.indicator]
            rw [hInd, MeasureTheory.lintegral_indicator_const MeasurableSet.of_discrete, one_mul,
              ← prEvent_eq_evalDist_of_discrete]
            exact prEvent_digestAccepted_false_le_half modLimbs nMod hMod (by omega) hBound true
          have h2 : ((pref.toFinset.card : ℝ≥0∞) / (2 ^ 256 : ℝ≥0∞)) ≤ (1 / 4 : ℝ≥0∞) := by
            have hcard : pref.toFinset.card * 4 ≤ 2 ^ 256 := by
              have hc : pref.toFinset.card ≤ 2 ^ 254 := (List.toFinset_card_le pref).trans (Nat.le_of_lt hPrefLt)
              have h4 : 2 ^ 254 * 4 = 2 ^ 256 := by norm_num
              omega
            rw [ENNReal.div_le_iff (by positivity) (by finiteness)]
            calc (pref.toFinset.card : ℝ≥0∞)
                = ((pref.toFinset.card * 4 : Nat) : ℝ≥0∞) / 4 := by
                    push_cast; rw [ENNReal.mul_div_cancel_right (by norm_num) (by norm_num)]
              _ ≤ ((2 ^ 256 : Nat) : ℝ≥0∞) / 4 := by gcongr
              _ = (1 / 4 : ℝ≥0∞) * (2 ^ 256 : ℝ≥0∞) := by
                    rw [Nat.cast_pow, Nat.cast_ofNat, one_div, div_eq_mul_inv, mul_comm]
          calc _ ≤ (1 / 2 : ℝ≥0∞) + (1 / 4 : ℝ≥0∞) := add_le_add h1 h2
            _ = (3 / 4 : ℝ≥0∞) := by
                have h12 : (1 / 2 : ℝ≥0∞) = (2 : ℝ≥0∞) / 4 := by
                  rw [ENNReal.eq_div_iff (by norm_num) (by norm_num),
                    show (4 : ℝ≥0∞) = 2 * 2 by norm_num, one_div, mul_assoc,
                    ENNReal.mul_inv_cancel (by norm_num) (by norm_num), mul_one]
                rw [h12, ← ENNReal.add_div, show (2 : ℝ≥0∞) + 1 = 3 by norm_num]
        have hstepPt : ∀ d : Digest32,
            (if d ∈ pref then (2 : ℝ≥0∞) else 1) * w512 (bad512Step modLimbs q d st) ≤
            (if d ∈ pref then (2 : ℝ≥0∞) else 1) * restSum +
            (if d ∈ pref then (2 : ℝ≥0∞) else 1) *
              (if s0 ∈ st.killed then 0
               else if digestAccepted modLimbs true d = false then
                 (3 / 4 : ℝ≥0∞) ^ (512 - (st.counts s0 + 1))
               else 0) := fun d => by
          rw [← mul_add]; exact mul_le_mul_of_nonneg_left (hdiff d) bot_le
        refine (MeasureTheory.lintegral_mono hstepPt).trans ?_
        rw [MeasureTheory.lintegral_add_left Measurable.of_discrete,
          MeasureTheory.lintegral_mul_const _ Measurable.of_discrete]
        have hPart1 : (∫⁻ d : Digest32, (if d ∈ pref then (2 : ℝ≥0∞) else 1) ∂𝒟[($ᵗ Digest32 : ProbComp Digest32)]) * restSum ≤
            (1 + (pref.length : ℝ≥0∞) / (2 ^ 256 : ℝ≥0∞)) * restSum :=
          mul_le_mul_of_nonneg_right hMult bot_le
        have hPart2 :
            (∫⁻ d : Digest32, (if d ∈ pref then (2 : ℝ≥0∞) else 1) *
              (if s0 ∈ st.killed then 0
               else if digestAccepted modLimbs true d = false then
                 (3 / 4 : ℝ≥0∞) ^ (512 - (st.counts s0 + 1))
               else 0) ∂𝒟[($ᵗ Digest32 : ProbComp Digest32)]) ≤
            (if s0 ∈ st.killed then 0
             else (3 / 4 : ℝ≥0∞) * (3 / 4 : ℝ≥0∞) ^ (512 - (st.counts s0 + 1))) := by
          by_cases hkil : s0 ∈ st.killed
          · simp [hkil]
          · simp only [hkil, ↓reduceIte]
            have hEqFn : ∀ d : Digest32,
                (if d ∈ pref then (2 : ℝ≥0∞) else 1) *
                  (if digestAccepted modLimbs true d = false then (3 / 4 : ℝ≥0∞) ^ (512 - (st.counts s0 + 1)) else 0) =
                ((if d ∈ pref then (2 : ℝ≥0∞) else 1) *
                  (if digestAccepted modLimbs true d = false then (1 : ℝ≥0∞) else 0)) *
                  (3 / 4 : ℝ≥0∞) ^ (512 - (st.counts s0 + 1)) := fun d => by
              split_ifs <;> simp
            simp_rw [hEqFn]
            rw [MeasureTheory.lintegral_mul_const _ Measurable.of_discrete]
            exact mul_le_mul_of_nonneg_right hRejMult bot_le
        refine (add_le_add hPart1 hPart2).trans ?_
        rw [← hsplitSt, mul_add]
        by_cases hkil : s0 ∈ st.killed
        · have hnot : s0 ∉ st.active \ st.killed := fun h => (Finset.mem_sdiff.mp h).2 hkil
          simp only [hkil, ↓reduceIte, hnot, mul_zero, add_zero]
          exact le_self_add
        · simp only [hkil, ↓reduceIte]
          by_cases hact : s0 ∈ st.active
          · have hlt512 : st.counts s0 < 512 := by
              by_contra hge; exact hfr ⟨hact, hkil, Nat.le_of_not_lt hge⟩
            have hpow : (3 / 4 : ℝ≥0∞) * (3 / 4 : ℝ≥0∞) ^ (512 - (st.counts s0 + 1)) =
                (3 / 4 : ℝ≥0∞) ^ (512 - st.counts s0) := by
              have hsub : 512 - st.counts s0 = (512 - (st.counts s0 + 1)) + 1 := by omega
              rw [hsub, pow_succ']
            have hIn : s0 ∈ st.active \ st.killed := Finset.mem_sdiff.mpr ⟨hact, hkil⟩
            rw [ite_eq_left hIn, hpow]
            have hge1 : (1 : ℝ≥0∞) ≤ 1 + (pref.length : ℝ≥0∞) / (2 ^ 256 : ℝ≥0∞) := le_self_add
            have hle : (3 / 4 : ℝ≥0∞) ^ (512 - st.counts s0) ≤
                (1 + (pref.length : ℝ≥0∞) / (2 ^ 256 : ℝ≥0∞)) * (3 / 4 : ℝ≥0∞) ^ (512 - st.counts s0) := by
              simpa using mul_le_mul_of_nonneg_right hge1 (bot_le (a := (3 / 4 : ℝ≥0∞) ^ (512 - st.counts s0)))
            exact (add_le_add le_rfl hle).trans le_self_add
          · have hnot : s0 ∉ st.active \ st.killed := fun h => hact (Finset.mem_sdiff.mp h).1
            have hcz : st.counts s0 = 0 := hwf.zero_of_not_ak s0 hact hkil
            rw [ite_eq_right hnot, mul_zero, add_zero, hcz, Nat.zero_add, ← pow_succ']

lemma lintegral_two_pow_listDupCount_mul_w512_aux (modLimbs : Limbs4) (nMod : Nat)
    (hMod : modLimbs.toNat = nMod) (hBound : nMod < 2 ^ 255) (h254 : 2 ^ 254 < nMod)
    {α : Type} (oa : OracleComp Sha256ROSpec α) :
    ∀ (rem : Nat), oa.IsTotalQueryBound rem →
    ∀ (pref : List Digest32) (st : Bad512State),
      pref.length + rem < 2 ^ 254 →
      st.realized.size = pref.length →
      WellFormedBad512 modLimbs pref st →
      letI : MeasurableSpace (List Digest32) := ⊤
      (∫⁻ suff : List Digest32,
          (2 : ℝ≥0∞) ^ listDupCount (pref ++ suff) *
            w512 (bad512Eval modLimbs (pref ++ suff) oa st).2
          ∂𝒟[sampleList (Ans := Digest32) rem]) ≤
        (2 : ℝ≥0∞) ^ listDupCount pref *
          (∏ i ∈ Finset.range rem, (1 + ((pref.length + i : Nat) : ℝ≥0∞) / (2 ^ 256 : ℝ≥0∞))) *
          (w512 st + (rem : ℝ≥0∞) * (3 / 4 : ℝ≥0∞) ^ 512) := by
  let : MeasurableSpace (List Digest32) := ⊤
  let : MeasurableSpace Digest32 := ⊤
  induction oa using OracleComp.inductionOn with
  | pure x =>
      intro rem _ pref st _ _ _
      have hEval : ∀ suff, (bad512Eval modLimbs (pref ++ suff) (pure x) st).2 = st := fun _ => rfl
      simp_rw [hEval]
      rw [MeasureTheory.lintegral_mul_const _ Measurable.of_discrete]
      have hTail := lintegral_two_pow_listDupCount_tail_le pref rem
      exact (mul_le_mul_of_nonneg_right hTail bot_le).trans
        (mul_le_mul_of_nonneg_left le_self_add bot_le)
  | query_bind q k ih =>
      intro rem hrem pref st hLt hSz hwf
      rw [isTotalQueryBound_query_bind_iff] at hrem
      cases rem with
      | zero => exact absurd hrem.1 (Nat.not_lt_zero 0)
      | succ rem' =>
          cases hq : st.cache q with
          | some v =>
              have hEq : ∀ suff : List Digest32,
                  (bad512Eval modLimbs (pref ++ suff) (liftM (Sha256ROSpec.query q) >>= k) st).2 =
                  (bad512Eval modLimbs (pref ++ suff) (k v) st).2 := fun suff => by
                change (match st.cache q with
                  | some v' => bad512Eval modLimbs (pref ++ suff) (k v') st
                  | none => _).2 = _
                rw [hq]
              simp_rw [hEq]
              exact ih v (rem' + 1) ((hrem.2 v).mono (Nat.le_succ rem')) pref st hLt hSz hwf
          | none =>
              dsimp only [sampleList]
              rw [lintegral_evalDist_bind_of_discrete _ _ Measurable.of_discrete]
              have hInner : ∀ d : Digest32,
                  (∫⁻ rest : List Digest32,
                    (2 : ℝ≥0∞) ^ listDupCount (pref ++ (d :: rest)) *
                      w512 (bad512Eval modLimbs (pref ++ (d :: rest))
                        (liftM (Sha256ROSpec.query q) >>= k) st).2
                    ∂𝒟[sampleList (Ans := Digest32) rem']) ≤
                  (2 : ℝ≥0∞) ^ listDupCount pref *
                    (∏ i ∈ Finset.range rem',
                      (1 + ((pref.length + 1 + i : Nat) : ℝ≥0∞) / (2 ^ 256 : ℝ≥0∞))) *
                    ((if d ∈ pref then (2 : ℝ≥0∞) else 1) *
                      (w512 (bad512Step modLimbs q d st) + (rem' : ℝ≥0∞) * (3 / 4 : ℝ≥0∞) ^ 512)) := by
                intro d
                have hwfD : WellFormedBad512 modLimbs (pref ++ [d]) (bad512Step modLimbs q d st) := by
                  have hwfExt : WellFormedBad512 modLimbs (pref ++ [d]) st := by
                    refine ⟨hwf.keys_size, ?_, hwf.cache_of_seenKey, hwf.seenKey_of_cache,
                      hwf.zero_of_not_ak, hwf.active_of_count_pos, hwf.seenExpand_iff,
                      hwf.killed_sound, hwf.counts_inv⟩
                    intro i hi
                    have hiP : i < pref.length := hSz ▸ hi
                    rw [hwf.realized_eq i hi]
                    simp [List.getD_eq_getElem?_getD, List.getElem?_append_left hiP]
                  have hdGet : (pref ++ [d]).getD st.realized.size default = d := by
                    simp [List.getD_eq_getElem?_getD, hSz]
                  have hstW := wellFormedBad512_step modLimbs (pref ++ [d]) q st hq hwfExt
                  dsimp only at hstW
                  rwa [hdGet] at hstW
                have hCon : ∀ rest : List Digest32,
                    (2 : ℝ≥0∞) ^ listDupCount (pref ++ (d :: rest)) *
                      w512 (bad512Eval modLimbs (pref ++ (d :: rest))
                        (liftM (Sha256ROSpec.query q) >>= k) st).2 =
                    (2 : ℝ≥0∞) ^ listDupCount ((pref ++ [d]) ++ rest) *
                      w512 (bad512Eval modLimbs ((pref ++ [d]) ++ rest) (k d)
                        (bad512Step modLimbs q d st)).2 := fun rest => by
                  have happ : pref ++ (d :: rest) = (pref ++ [d]) ++ rest := by simp
                  have hdGet : (pref ++ (d :: rest)).getD st.realized.size default = d := by
                    rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by omega), hSz, Nat.sub_self]; simp
                  rw [happ]
                  congr 2
                  change (match st.cache q with
                    | some v' => bad512Eval modLimbs ((pref ++ [d]) ++ rest) (k v') st
                    | none =>
                        let d' := ((pref ++ [d]) ++ rest).getD st.realized.size default
                        bad512Eval modLimbs ((pref ++ [d]) ++ rest) (k d') (bad512Step modLimbs q d' st)).2 = _
                  rw [hq, ← happ, hdGet, happ]
                simp_rw [hCon]
                have hRec := ih d rem' (hrem.2 d) (pref ++ [d]) (bad512Step modLimbs q d st)
                  (by simp; omega) (by rw [bad512Step_realized, Array.size_push, hSz]; simp) hwfD
                refine hRec.trans_eq ?_
                have hLen1 : (pref ++ [d]).length = pref.length + 1 := by simp
                have hDup : (2 : ℝ≥0∞) ^ listDupCount (pref ++ [d]) =
                    (2 : ℝ≥0∞) ^ listDupCount pref * (if d ∈ pref then (2 : ℝ≥0∞) else 1) := by
                  rw [listDupCount_snoc]
                  split_ifs <;> simp [pow_succ]
                rw [hLen1, hDup]; ring
              have hStep : (∫⁻ d : Digest32,
                  (∫⁻ res : List Digest32,
                    (2 : ℝ≥0∞) ^ listDupCount (pref ++ res) *
                      w512 (bad512Eval modLimbs (pref ++ res) (liftM (Sha256ROSpec.query q) >>= k) st).2
                    ∂𝒟[sampleList (Ans := Digest32) rem' >>= fun rest => pure (d :: rest)])
                  ∂𝒟[($ᵗ Digest32 : ProbComp Digest32)]) ≤
                  (2 : ℝ≥0∞) ^ listDupCount pref *
                    (∏ i ∈ Finset.range rem',
                      (1 + ((pref.length + 1 + i : Nat) : ℝ≥0∞) / (2 ^ 256 : ℝ≥0∞))) *
                    (((1 + (pref.length : ℝ≥0∞) / (2 ^ 256 : ℝ≥0∞)) * w512 st + (3 / 4 : ℝ≥0∞) ^ 512) +
                     (1 + (pref.length : ℝ≥0∞) / (2 ^ 256 : ℝ≥0∞)) * ((rem' : ℝ≥0∞) * (3 / 4 : ℝ≥0∞) ^ 512)) := by
                have hBindEq : ∀ d : Digest32,
                    (∫⁻ res : List Digest32,
                      (2 : ℝ≥0∞) ^ listDupCount (pref ++ res) *
                        w512 (bad512Eval modLimbs (pref ++ res) (liftM (Sha256ROSpec.query q) >>= k) st).2
                      ∂𝒟[sampleList (Ans := Digest32) rem' >>= fun rest => pure (d :: rest)]) =
                    ∫⁻ rest : List Digest32,
                      (2 : ℝ≥0∞) ^ listDupCount (pref ++ (d :: rest)) *
                        w512 (bad512Eval modLimbs (pref ++ (d :: rest))
                          (liftM (Sha256ROSpec.query q) >>= k) st).2
                      ∂𝒟[sampleList (Ans := Digest32) rem'] := fun d => by
                  rw [lintegral_evalDist_bind_of_discrete _ _ Measurable.of_discrete]
                  simp [evalDist_pure]
                simp_rw [hBindEq]
                refine (MeasureTheory.lintegral_mono hInner).trans ?_
                rw [MeasureTheory.lintegral_const_mul _ Measurable.of_discrete]
                gcongr
                simp_rw [mul_add]
                rw [MeasureTheory.lintegral_add_left Measurable.of_discrete,
                  MeasureTheory.lintegral_mul_const _ Measurable.of_discrete]
                exact add_le_add
                  (lintegral_dupMult_mul_w512_step_le modLimbs nMod hMod hBound h254 pref (by omega) q st hwf)
                  (mul_le_mul_of_nonneg_right (lintegral_dupMult_le pref) bot_le)
              refine hStep.trans ?_
              have hProd :
                  (1 + (pref.length : ℝ≥0∞) / (2 ^ 256 : ℝ≥0∞)) *
                    (∏ i ∈ Finset.range rem', (1 + ((pref.length + 1 + i : Nat) : ℝ≥0∞) / (2 ^ 256 : ℝ≥0∞))) =
                  ∏ i ∈ Finset.range (rem' + 1), (1 + ((pref.length + i : Nat) : ℝ≥0∞) / (2 ^ 256 : ℝ≥0∞)) := by
                rw [Finset.prod_range_succ']
                simp only [Nat.add_zero]
                rw [mul_comm]
                congr 1
                refine Finset.prod_congr rfl fun i _ => ?_
                have hidx : pref.length + 1 + i = pref.length + (i + 1) := by omega
                rw [hidx]
              have hGe1 : (1 : ℝ≥0∞) ≤ 1 + (pref.length : ℝ≥0∞) / (2 ^ 256 : ℝ≥0∞) := le_self_add
              have hInnerLe :
                  ((1 + (pref.length : ℝ≥0∞) / (2 ^ 256 : ℝ≥0∞)) * w512 st + (3 / 4 : ℝ≥0∞) ^ 512) +
                    (1 + (pref.length : ℝ≥0∞) / (2 ^ 256 : ℝ≥0∞)) * ((rem' : ℝ≥0∞) * (3 / 4 : ℝ≥0∞) ^ 512) ≤
                  (1 + (pref.length : ℝ≥0∞) / (2 ^ 256 : ℝ≥0∞)) *
                    (w512 st + ((rem' + 1 : Nat) : ℝ≥0∞) * (3 / 4 : ℝ≥0∞) ^ 512) := by
                have h1 : (3 / 4 : ℝ≥0∞) ^ 512 ≤
                    (1 + (pref.length : ℝ≥0∞) / (2 ^ 256 : ℝ≥0∞)) * (3 / 4 : ℝ≥0∞) ^ 512 := by
                  simpa using mul_le_mul_of_nonneg_right hGe1 (bot_le (a := (3 / 4 : ℝ≥0∞) ^ 512))
                calc _ ≤ ((1 + (pref.length : ℝ≥0∞) / (2 ^ 256 : ℝ≥0∞)) * w512 st +
                          (1 + (pref.length : ℝ≥0∞) / (2 ^ 256 : ℝ≥0∞)) * (3 / 4 : ℝ≥0∞) ^ 512) +
                          (1 + (pref.length : ℝ≥0∞) / (2 ^ 256 : ℝ≥0∞)) * ((rem' : ℝ≥0∞) * (3 / 4 : ℝ≥0∞) ^ 512) := by
                        gcongr
                  _ = (1 + (pref.length : ℝ≥0∞) / (2 ^ 256 : ℝ≥0∞)) *
                        (w512 st + ((rem' + 1 : Nat) : ℝ≥0∞) * (3 / 4 : ℝ≥0∞) ^ 512) := by
                        push_cast; ring
              calc _ ≤ (2 : ℝ≥0∞) ^ listDupCount pref *
                    (∏ i ∈ Finset.range rem', (1 + ((pref.length + 1 + i : Nat) : ℝ≥0∞) / (2 ^ 256 : ℝ≥0∞))) *
                    ((1 + (pref.length : ℝ≥0∞) / (2 ^ 256 : ℝ≥0∞)) *
                      (w512 st + ((rem' + 1 : Nat) : ℝ≥0∞) * (3 / 4 : ℝ≥0∞) ^ 512)) := by
                    gcongr
                _ = (2 : ℝ≥0∞) ^ listDupCount pref *
                    ((1 + (pref.length : ℝ≥0∞) / (2 ^ 256 : ℝ≥0∞)) *
                      (∏ i ∈ Finset.range rem', (1 + ((pref.length + 1 + i : Nat) : ℝ≥0∞) / (2 ^ 256 : ℝ≥0∞)))) *
                    (w512 st + ((rem' + 1 : Nat) : ℝ≥0∞) * (3 / 4 : ℝ≥0∞) ^ 512) := by ring
                _ = _ := by rw [hProd]

lemma three_mul_nmax_mul_three_fourths_512_le_one {N_max : Nat} (hN : N_max < 182 * 2 ^ 121) :
    3 * (N_max : ℝ≥0∞) * (3 / 4 : ℝ≥0∞) ^ 512 ≤ 1 := by
  have h1 : 3 * N_max ≤ 2 ^ 131 := by
    have : 3 * (182 * 2 ^ 121) ≤ 2 ^ 131 := by norm_num
    omega
  have h34 : (3 / 4 : ℝ≥0∞) ^ 3 ≤ (1 / 2 : ℝ≥0∞) := by
    rw [div_eq_mul_inv, mul_pow, ← ENNReal.inv_pow, ← div_eq_mul_inv]
    have h43 : (4 : ℝ≥0∞) ^ 3 = 64 := by norm_num
    have h33 : (3 : ℝ≥0∞) ^ 3 = 27 := by norm_num
    rw [h43, h33, ENNReal.div_le_iff (by norm_num) (by norm_num)]
    calc (27 : ℝ≥0∞) ≤ 32 := by norm_num
      _ = (1 / 2 : ℝ≥0∞) * 64 := by
          rw [show (64 : ℝ≥0∞) = 2 * 32 by norm_num, one_div, ← mul_assoc,
            ENNReal.inv_mul_cancel (by norm_num) (by norm_num), one_mul]
  have hPow512 : (3 / 4 : ℝ≥0∞) ^ 512 ≤ (1 / 2 : ℝ≥0∞) ^ 170 := by
    have h512 : (512 : Nat) = 3 * 170 + 2 := by norm_num
    rw [h512, pow_add, pow_mul]
    have hle1 : (3 / 4 : ℝ≥0∞) ^ 2 ≤ 1 := by
      have h0 : (3 / 4 : ℝ≥0∞) ≤ 1 := ENNReal.div_le_of_le_mul (by norm_num)
      calc (3 / 4 : ℝ≥0∞) ^ 2 = (3 / 4 : ℝ≥0∞) * (3 / 4 : ℝ≥0∞) := by ring
        _ ≤ 1 * 1 := mul_le_mul' h0 h0
        _ = 1 := one_mul 1
    calc ((3 / 4 : ℝ≥0∞) ^ 3) ^ 170 * (3 / 4 : ℝ≥0∞) ^ 2
        ≤ (1 / 2 : ℝ≥0∞) ^ 170 * 1 := mul_le_mul' (pow_le_pow_left' h34 170) hle1
      _ = (1 / 2 : ℝ≥0∞) ^ 170 := mul_one _
  calc 3 * (N_max : ℝ≥0∞) * (3 / 4 : ℝ≥0∞) ^ 512
      = ((3 * N_max : Nat) : ℝ≥0∞) * (3 / 4 : ℝ≥0∞) ^ 512 := by push_cast; rfl
    _ ≤ ((2 ^ 131 : Nat) : ℝ≥0∞) * (1 / 2 : ℝ≥0∞) ^ 170 := mul_le_mul' (by exact_mod_cast h1) hPow512
    _ = (2 : ℝ≥0∞) ^ 131 * ((2 : ℝ≥0∞) ^ 170)⁻¹ := by
        rw [Nat.cast_pow, Nat.cast_ofNat, one_div, ENNReal.inv_pow]
    _ ≤ 1 := by
        rw [← div_eq_mul_inv]
        exact ENNReal.div_le_of_le_mul (by rw [one_mul]; exact pow_le_pow_right₀ (by norm_num) (by norm_num))

lemma lintegral_two_pow_listDupCount_mul_w512_le (modLimbs : Limbs4) (nMod : Nat)
    (hMod : modLimbs.toNat = nMod) (hBound : nMod < 2 ^ 255) (h254 : 2 ^ 254 < nMod)
    {α : Type} (oa : OracleComp Sha256ROSpec α) {N_max : Nat}
    (hQG : oa.IsTotalQueryBound N_max) (hN : N_max < 182 * 2 ^ 121) :
    letI : MeasurableSpace (List Digest32) := ⊤
    (∫⁻ ω : List Digest32,
        (2 : ℝ≥0∞) ^ listDupCount ω * w512 (bad512Eval modLimbs ω oa {}).2
        ∂𝒟[sampleList (Ans := Digest32) N_max]) ≤ 1 := by
  let : MeasurableSpace (List Digest32) := ⊤
  have hLt254 : ([] : List Digest32).length + N_max < 2 ^ 254 := by
    have : 182 * 2 ^ 121 ≤ 2 ^ 254 := by norm_num
    simp; omega
  have hMain := lintegral_two_pow_listDupCount_mul_w512_aux modLimbs nMod hMod hBound h254
    oa N_max hQG [] {} hLt254 rfl (wellFormedBad512_empty modLimbs [])
  simp only [List.nil_append, List.length_nil, listDupCount, pow_zero, one_mul,
    w512, Finset.empty_sdiff, Finset.sum_empty, zero_add] at hMain
  refine hMain.trans ?_
  calc (∏ i ∈ Finset.range N_max, (1 + (i : ℝ≥0∞) / (2 ^ 256 : ℝ≥0∞))) *
        ((N_max : ℝ≥0∞) * (3 / 4 : ℝ≥0∞) ^ 512)
      ≤ 3 * ((N_max : ℝ≥0∞) * (3 / 4 : ℝ≥0∞) ^ 512) := by
        gcongr; exact prod_one_add_div_two_pow_256_le_three hN
    _ = 3 * (N_max : ℝ≥0∞) * (3 / 4 : ℝ≥0∞) ^ 512 := by ring
    _ ≤ 1 := three_mul_nmax_mul_three_fourths_512_le_one hN

lemma lintegral_w512_le (modLimbs : Limbs4) (nMod : Nat)
    (hMod : modLimbs.toNat = nMod) (hBound : nMod < 2 ^ 255) (h254 : 2 ^ 254 < nMod)
    {α : Type} (oa : OracleComp Sha256ROSpec α) {N_max : Nat}
    (hQG : oa.IsTotalQueryBound N_max) (hN : N_max < 182 * 2 ^ 121) :
    letI : MeasurableSpace (List Digest32) := ⊤
    (∫⁻ ω : List Digest32, w512 (bad512Eval modLimbs ω oa {}).2
        ∂𝒟[sampleList (Ans := Digest32) N_max]) ≤ 1 := by
  let : MeasurableSpace (List Digest32) := ⊤
  refine (MeasureTheory.lintegral_mono fun ω => ?_).trans
    (lintegral_two_pow_listDupCount_mul_w512_le modLimbs nMod hMod hBound h254 oa hQG hN)
  exact le_mul_of_one_le_left' (one_le_pow₀ (by norm_num))

/-! ### Section 2B: `hitSeeds` & `fieldPairs` Bounds (Subcase 3b) -/

def hitSeeds {F : Type} [DecidableEq F] (modLimbs : Limbs4) (ofCanonical : Limbs4 → F)
    (nonZero : Bool) (pref : List Digest32) (seenKeys : Array ByteArray)
    (T : Finset F) : Finset Digest32 :=
  (Finset.univ : Finset (Fin pref.length)).biUnion fun e =>
    match stage4ExpandSeedOf (seenKeys.getD e.val ByteArray.empty) with
    | some s =>
        let d := pref[e.val]'e.isLt
        if digestAccepted modLimbs nonZero d && (digestToField ofCanonical d ∈ T) then {s} else ∅
    | none => ∅

def fieldPairs {F : Type} [DecidableEq F] (modLimbs : Limbs4) (ofCanonical : Limbs4 → F)
    (ω : List Digest32) : Nat :=
  ∑ e1 : Fin ω.length, ∑ e2 : Fin ω.length,
    if e1.val < e2.val ∧
       digestAccepted modLimbs false (ω[e1.val]'e1.isLt) = true ∧
       digestAccepted modLimbs false (ω[e2.val]'e2.isLt) = true ∧
       digestToField ofCanonical (ω[e1.val]'e1.isLt) = digestToField ofCanonical (ω[e2.val]'e2.isLt)
    then 1 else 0

lemma fieldPairs_take_le {F : Type} [DecidableEq F] (modLimbs : Limbs4) (ofCanonical : Limbs4 → F)
    (ω : List Digest32) (b : Nat) :
    fieldPairs modLimbs ofCanonical (ω.take b) ≤ fieldPairs modLimbs ofCanonical ω := by
  dsimp only [fieldPairs]
  have hlen : (ω.take b).length ≤ ω.length := by simp
  let f : Fin (ω.take b).length → Fin ω.length := fun i => ⟨i.val, lt_of_lt_of_le i.isLt hlen⟩
  have hfInj : Function.Injective f := fun i j h => Fin.ext (by simpa [f] using congrArg Fin.val h)
  let g : Fin ω.length → Fin ω.length → Nat := fun e1 e2 =>
    if e1.val < e2.val ∧
       digestAccepted modLimbs false (ω[e1.val]'e1.isLt) = true ∧
       digestAccepted modLimbs false (ω[e2.val]'e2.isLt) = true ∧
       digestToField ofCanonical (ω[e1.val]'e1.isLt) =
         digestToField ofCanonical (ω[e2.val]'e2.isLt)
    then 1 else 0
  have hterm : ∀ (e1 e2 : Fin (ω.take b).length),
      (if e1.val < e2.val ∧
          digestAccepted modLimbs false ((ω.take b)[e1.val]'e1.isLt) = true ∧
          digestAccepted modLimbs false ((ω.take b)[e2.val]'e2.isLt) = true ∧
          digestToField ofCanonical ((ω.take b)[e1.val]'e1.isLt) =
            digestToField ofCanonical ((ω.take b)[e2.val]'e2.isLt)
       then 1 else 0) = g (f e1) (f e2) := fun e1 e2 => by
    simp only [g, f, List.getElem_take]
  simp_rw [hterm]
  calc ∑ e1 : Fin (ω.take b).length, ∑ e2 : Fin (ω.take b).length, g (f e1) (f e2)
      ≤ ∑ e1 : Fin (ω.take b).length, ∑ e2 : Fin ω.length, g (f e1) e2 := by
        refine Finset.sum_le_sum fun e1 _ => ?_
        rw [← Finset.sum_image (f := fun e2 : Fin ω.length => g (f e1) e2) (g := f) (fun a _ b _ h => hfInj h)]
        exact Finset.sum_le_sum_of_subset (Finset.subset_univ _)
    _ ≤ ∑ e1 : Fin ω.length, ∑ e2 : Fin ω.length, g e1 e2 := by
        rw [← Finset.sum_image (f := fun e1 : Fin ω.length => ∑ e2 : Fin ω.length, g e1 e2) (g := f) (fun a _ b _ h => hfInj h)]
        exact Finset.sum_le_sum_of_subset (Finset.subset_univ _)

lemma not_mem_hitSeeds_spec {F : Type} [DecidableEq F] (modLimbs : Limbs4) (ofCanonical : Limbs4 → F)
    (nonZero : Bool) (pref : List Digest32) (st : Bad512State)
    (hwf : WellFormedBad512 modLimbs pref st) (hSz : st.realized.size = pref.length)
    (T : Finset F) (s : Digest32)
    (hNot : s ∉ hitSeeds modLimbs ofCanonical nonZero pref st.seenKeys T) :
    ∀ q ∈ stage4ExpandKeys s, ∀ d,
      st.cache q = some d → digestAccepted modLimbs nonZero d = true →
      digestToField ofCanonical d ∉ T := by
  intro q hq d hqc hacc hMemT
  apply hNot
  obtain ⟨i, hi, hkey, hreal⟩ := hwf.seenKey_of_cache q d hqc
  have hiP : i < pref.length := by rw [← hSz, ← hwf.keys_size]; exact hi
  have hdEq : d = pref[i]'hiP := by
    rw [← hreal, hwf.realized_eq i (hwf.keys_size ▸ hi), List.getD_eq_getElem?_getD,
      List.getElem?_eq_getElem hiP, Option.getD_some]
  refine Finset.mem_biUnion.mpr ⟨⟨i, hiP⟩, Finset.mem_univ _, ?_⟩
  have hgetK : st.seenKeys.getD i ByteArray.empty = q := by
    rw [ArrayLemmas.array_getD_eq_getElem _ i ByteArray.empty hi, hkey]
  rw [hgetK, (stage4ExpandSeedOf_eq_some_iff q s).mpr hq, ← hdEq]
  simp [hacc, hMemT]

lemma card_hitSeeds_le_card_add_fieldPairs {F : Type} [DecidableEq F]
    (modLimbs : Limbs4) (ofCanonical : Limbs4 → F) (nonZero : Bool)
    (pref : List Digest32) (seenKeys : Array ByteArray) (T : Finset F) :
    (hitSeeds modLimbs ofCanonical nonZero pref seenKeys T).card ≤
      T.card + fieldPairs modLimbs ofCanonical pref := by
  classical
  let E : Finset (Fin pref.length) := Finset.univ.filter fun e =>
    digestAccepted modLimbs nonZero (pref[e.val]'e.isLt) = true ∧
      digestToField ofCanonical (pref[e.val]'e.isLt) ∈ T
  have h1 : (hitSeeds modLimbs ofCanonical nonZero pref seenKeys T).card ≤ E.card := by
    dsimp only [hitSeeds]
    refine Finset.card_biUnion_le.trans ?_
    calc ∑ e : Fin pref.length,
          (match stage4ExpandSeedOf (seenKeys.getD e.val ByteArray.empty) with
           | some s =>
               if digestAccepted modLimbs nonZero (pref[e.val]'e.isLt) &&
                  (digestToField ofCanonical (pref[e.val]'e.isLt) ∈ T)
               then ({s} : Finset Digest32) else ∅
           | none => ∅).card
        ≤ ∑ e : Fin pref.length, if e ∈ E then 1 else 0 := by
          refine Finset.sum_le_sum fun e _ => ?_
          cases stage4ExpandSeedOf (seenKeys.getD e.val ByteArray.empty) with
          | none => simp
          | some s =>
              dsimp only
              by_cases hE : e ∈ E
              · have hcond := (Finset.mem_filter.mp hE).2
                simp [hE, hcond.1, hcond.2]
              · have hnot : ¬ (digestAccepted modLimbs nonZero (pref[e.val]'e.isLt) = true ∧
                    digestToField ofCanonical (pref[e.val]'e.isLt) ∈ T) := by
                  simpa [E] using hE
                have hf : (digestAccepted modLimbs nonZero (pref[e.val]'e.isLt) &&
                    decide (digestToField ofCanonical (pref[e.val]'e.isLt) ∈ T)) = false := by
                  cases ha : digestAccepted modLimbs nonZero (pref[e.val]'e.isLt) <;> simp_all
                simp [hE, hf]
      _ = E.card := by simp
  refine h1.trans ?_
  let Ex : F → Finset (Fin pref.length) := fun x =>
    E.filter fun e => digestToField ofCanonical (pref[e.val]'e.isLt) = x
  have hPart : E.card = ∑ x ∈ T, (Ex x).card := by
    rw [← Finset.card_biUnion]
    · congr 1; ext e
      simp only [Finset.mem_biUnion, Ex, Finset.mem_filter]
      constructor
      · intro he
        exact ⟨digestToField ofCanonical (pref[e.val]'e.isLt), (Finset.mem_filter.mp he).2.2, he, rfl⟩
      · rintro ⟨_, _, he, _⟩; exact he
    · intro x _ y _ hxy
      refine Finset.disjoint_left.mpr fun e hx hy => hxy ?_
      exact ((Finset.mem_filter.mp hx).2).symm.trans (Finset.mem_filter.mp hy).2
  have hEach : ∀ x ∈ T, (Ex x).card ≤ 1 +
      ∑ e1 ∈ Ex x, ∑ e2 ∈ Ex x, if e1.val < e2.val then 1 else 0 := by
    intro x _
    let m := (Ex x).card
    have hOrd : 2 * (∑ e1 ∈ Ex x, ∑ e2 ∈ Ex x, if e1.val < e2.val then 1 else 0) =
        ∑ e1 ∈ Ex x, ∑ e2 ∈ Ex x, if e1 ≠ e2 then 1 else 0 := by
      have hSplit : ∀ e1 e2 : Fin pref.length,
          (if e1 ≠ e2 then (1 : Nat) else 0) =
          (if e1.val < e2.val then 1 else 0) + (if e2.val < e1.val then 1 else 0) := fun e1 e2 => by
        rcases lt_trichotomy e1.val e2.val with h | h | h
        · have hne : e1 ≠ e2 := fun he => by subst he; omega
          simp [hne, h, Nat.not_lt_of_gt h]
        · have heq : e1 = e2 := Fin.ext h
          simp [heq]
        · have hne : e1 ≠ e2 := fun he => by subst he; omega
          simp [hne, h, Nat.not_lt_of_gt h]
      simp_rw [hSplit, Finset.sum_add_distrib]
      have hSwap : (∑ e1 ∈ Ex x, ∑ e2 ∈ Ex x, if e2.val < e1.val then (1 : Nat) else 0) =
          ∑ e1 ∈ Ex x, ∑ e2 ∈ Ex x, if e1.val < e2.val then 1 else 0 := by
        rw [Finset.sum_comm]
      rw [hSwap, two_mul]
    have hProd : (∑ e1 ∈ Ex x, ∑ e2 ∈ Ex x, if e1 ≠ e2 then 1 else 0) = m * (m - 1) := by
      have hin : ∀ e1 ∈ Ex x, (∑ e2 ∈ Ex x, if e1 ≠ e2 then 1 else 0) = m - 1 := fun e1 he1 => by
        have hflt : (Ex x).filter (fun e2 => e1 ≠ e2) = (Ex x).erase e1 := by
          ext e2; simp only [Finset.mem_filter, Finset.mem_erase, ne_comm]; tauto
        rw [← Finset.sum_filter, hflt, Finset.sum_const, smul_eq_mul, mul_one,
          Finset.card_erase_of_mem he1]
      rw [Finset.sum_congr rfl hin, Finset.sum_const, smul_eq_mul]
    have h2m : 2 * m ≤ 2 + m * (m - 1) := by
      rcases Nat.lt_trichotomy m 2 with hc | hc | hc
      · omega
      · rw [hc]
      · have := Nat.mul_le_mul_left m (by omega : 2 ≤ m - 1)
        omega
    change m ≤ 1 + ∑ e1 ∈ Ex x, ∑ e2 ∈ Ex x, if e1.val < e2.val then 1 else 0
    omega
  rw [hPart]
  refine (Finset.sum_le_sum hEach).trans ?_
  rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, mul_one]
  refine Nat.add_le_add_left ?_ T.card
  let Pset : Finset (Fin pref.length × Fin pref.length) := Finset.univ.filter fun p =>
    p.1.val < p.2.val ∧
    digestAccepted modLimbs false (pref[p.1.val]'p.1.isLt) = true ∧
    digestAccepted modLimbs false (pref[p.2.val]'p.2.isLt) = true ∧
    digestToField ofCanonical (pref[p.1.val]'p.1.isLt) = digestToField ofCanonical (pref[p.2.val]'p.2.isLt)
  let Px : F → Finset (Fin pref.length × Fin pref.length) := fun x =>
    (Ex x ×ˢ Ex x).filter fun p => p.1.val < p.2.val
  have hSumPx : ∀ x ∈ T, (∑ e1 ∈ Ex x, ∑ e2 ∈ Ex x, if e1.val < e2.val then 1 else 0) = (Px x).card := by
    intro x _
    rw [← Finset.sum_product']
    simp [Px]
  have hFP : fieldPairs modLimbs ofCanonical pref = Pset.card := by
    dsimp only [fieldPairs, Pset]
    rw [← Finset.sum_product', Finset.univ_product_univ]
    simp
  rw [Finset.sum_congr rfl hSumPx, hFP, ← Finset.card_biUnion]
  · refine Finset.card_le_card fun p hp => ?_
    rcases Finset.mem_biUnion.mp hp with ⟨x, _, hpx⟩
    rcases Finset.mem_filter.mp hpx with ⟨hprod, hlt⟩
    rcases Finset.mem_product.mp hprod with ⟨h1, h2⟩
    have ha1 := digestAccepted_false_of_any modLimbs nonZero _ (Finset.mem_filter.mp (Finset.mem_filter.mp h1).1).2.1
    have ha2 := digestAccepted_false_of_any modLimbs nonZero _ (Finset.mem_filter.mp (Finset.mem_filter.mp h2).1).2.1
    have hf1 := (Finset.mem_filter.mp h1).2
    have hf2 := (Finset.mem_filter.mp h2).2
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt, ha1, ha2, hf1.trans hf2.symm⟩
  · intro x _ y _ hxy
    refine Finset.disjoint_left.mpr fun p hpx hpy => hxy ?_
    have h1 := (Finset.mem_filter.mp (Finset.mem_product.mp (Finset.mem_filter.mp hpx).1).1).2
    have h2 := (Finset.mem_filter.mp (Finset.mem_product.mp (Finset.mem_filter.mp hpy).1).1).2
    exact h1.symm.trans h2

lemma prEvent_digest_fieldEq_le {F : Type} [FieldModel F] [DecidableEq F]
    (modLimbs : Limbs4) (ofCanonical : Limbs4 → F)
    (hMod : modLimbs.toNat = FieldModel.modulus F)
    (hof : ∀ l : Limbs4, l.toNat < FieldModel.modulus F → ofCanonical l = (l.toNat : F))
    (hBound : FieldModel.modulus F < 2 ^ 255) (d1 : Digest32) :
    Pr{let d2 ← ($ᵗ Digest32 : ProbComp Digest32)}[
      (digestAccepted modLimbs false d1 && digestAccepted modLimbs false d2 &&
        (digestToField ofCanonical d1 == digestToField ofCanonical d2)) = true] ≤
      (2 : ℝ≥0∞) / (2 ^ 256 : ℝ≥0∞) := by
  let : MeasurableSpace Digest32 := ⊤
  let : MeasurableSpace (Fin 2) := ⊤
  by_cases ha1 : digestAccepted modLimbs false d1 = true
  · let x1 := digestToField ofCanonical d1
    rw [prEvent_eq_evalDist_of_discrete, ← MeasureTheory.lintegral_indicator_one MeasurableSet.of_discrete]
    have hcongr : (∫⁻ d2 : Digest32,
        Set.indicator {d2 : Digest32 | (digestAccepted modLimbs false d1 && digestAccepted modLimbs false d2 &&
          (digestToField ofCanonical d1 == digestToField ofCanonical d2)) = true} 1 d2
        ∂𝒟[($ᵗ Digest32 : ProbComp Digest32)]) =
        ∫⁻ d2 : Digest32,
          (if digestAccepted modLimbs false d2 = true then
            (if digestToField ofCanonical d2 = x1 then (1 : ℝ≥0∞) else 0) else 0)
        ∂𝒟[($ᵗ Digest32 : ProbComp Digest32)] := by
      refine MeasureTheory.lintegral_congr fun d2 => ?_
      by_cases ha2 : digestAccepted modLimbs false d2 = true
      · by_cases hx : digestToField ofCanonical d2 = x1
        · have hx' : digestToField ofCanonical d1 = digestToField ofCanonical d2 := hx.symm
          simp [Set.indicator, ha1, ha2, hx, hx']
        · have hx' : digestToField ofCanonical d1 ≠ digestToField ofCanonical d2 := fun h => hx h.symm
          simp [Set.indicator, ha1, ha2, hx, hx']
      · simp [Set.indicator, ha1, ha2]
    rw [hcongr, lintegral_uniformDigest32_accepted_fibers modLimbs (FieldModel.modulus F) hMod hBound false]
    have hEach : ∀ c : Fin (FieldModel.modulus F),
        (∫⁻ d2 : Digest32, (if digestToField ofCanonical d2 = x1 then (1 : ℝ≥0∞) else 0)
          ∂𝒟[sampleDigestFiber false (FieldModel.modulus F) c]) =
        (if (c.val : F) = x1 then (1 : ℝ≥0∞) else 0) := by
      intro c
      dsimp only [sampleDigestFiber]
      rw [lintegral_evalDist_bind_of_discrete _ _ Measurable.of_discrete,
        show ($[0..1] : ProbComp (Fin 2)) = ProbComp.uniformFin 1 from rfl,
        ProbComp.lintegral_evalDist_uniformFin]
      have hval : ∀ b : Fin 2, digestToField ofCanonical (digestWithIdx false c.val b) = (c.val : F) := fun b => by
        dsimp only [digestToField]
        have hb := (bytesTo255BitLimbs4_digestWithIdx false hBound c.isLt b).2.2
        have hlt : (bytesTo255BitLimbs4 (digestWithIdx false c.val b).toByteArray).toNat < FieldModel.modulus F := by
          rw [hb]; exact c.isLt
        rw [hof _ hlt, hb]; simp
      simp only [evalDist_pure, MeasureTheory.lintegral_dirac, Fin.eta, hval]
      rw [Fin.sum_univ_two, show ((1 : Nat) + 1 : ℝ≥0∞) = 2 by norm_num]
      by_cases hcx : (c.val : F) = x1 <;> simp [hcx]
      rw [one_add_one_eq_two]
      exact ENNReal.div_self (by norm_num) (by norm_num)
    have hSumEq : (∑ c : Fin (if false = true then FieldModel.modulus F - 1 else FieldModel.modulus F),
        ((2 : ℝ≥0∞) / (2 ^ 256 : ℝ≥0∞)) *
          ∫⁻ d2 : Digest32, (if digestToField ofCanonical d2 = x1 then (1 : ℝ≥0∞) else 0)
            ∂𝒟[sampleDigestFiber false (if false = true then FieldModel.modulus F - 1 else FieldModel.modulus F) c]) =
        ∑ c : Fin (FieldModel.modulus F),
          ((2 : ℝ≥0∞) / (2 ^ 256 : ℝ≥0∞)) * (if (c.val : F) = x1 then 1 else 0) := by
      change (∑ c : Fin (FieldModel.modulus F),
        ((2 : ℝ≥0∞) / (2 ^ 256 : ℝ≥0∞)) *
          ∫⁻ d2 : Digest32, (if digestToField ofCanonical d2 = x1 then (1 : ℝ≥0∞) else 0)
            ∂𝒟[sampleDigestFiber false (FieldModel.modulus F) c]) = _
      exact Finset.sum_congr rfl fun c _ => by rw [hEach c]
    rw [hSumEq]
    have hSub : (Finset.univ.filter fun c : Fin (FieldModel.modulus F) => (c.val : F) = x1).card ≤ 1 := by
      refine Finset.card_le_one.mpr fun c1 h1 c2 h2 => ?_
      have heq : (c1.val : F) = (c2.val : F) :=
        ((Finset.mem_filter.mp h1).2).trans ((Finset.mem_filter.mp h2).2).symm
      exact Fin.ext (FieldModel.natCast_injective_of_lt (F := F) c1.isLt c2.isLt heq)
    calc ∑ c : Fin (FieldModel.modulus F),
            ((2 : ℝ≥0∞) / (2 ^ 256 : ℝ≥0∞)) * (if (c.val : F) = x1 then 1 else 0)
        = ((2 : ℝ≥0∞) / (2 ^ 256 : ℝ≥0∞)) *
            ∑ c : Fin (FieldModel.modulus F), if (c.val : F) = x1 then (1 : ℝ≥0∞) else 0 := by
          rw [Finset.mul_sum]
      _ = ((2 : ℝ≥0∞) / (2 ^ 256 : ℝ≥0∞)) *
            ((Finset.univ.filter fun c : Fin (FieldModel.modulus F) => (c.val : F) = x1).card : ℝ≥0∞) := by
          simp
      _ ≤ ((2 : ℝ≥0∞) / (2 ^ 256 : ℝ≥0∞)) * 1 := by gcongr; exact_mod_cast hSub
      _ = (2 : ℝ≥0∞) / (2 ^ 256 : ℝ≥0∞) := mul_one _
  · have hf : digestAccepted modLimbs false d1 = false := Bool.eq_false_iff.mpr ha1
    rw [prEvent_eq_evalDist_of_discrete]
    have hEmpty : {d2 : Digest32 | (digestAccepted modLimbs false d1 && digestAccepted modLimbs false d2 &&
        (digestToField ofCanonical d1 == digestToField ofCanonical d2)) = true} = ∅ := by
      ext d2; simp [hf]
    rw [hEmpty, MeasureTheory.measure_empty]; exact bot_le

lemma lintegral_two_pow_listDupCount_mul_fieldPairs_le_of_mul {F : Type} [FieldModel F] [DecidableEq F]
    (modLimbs : Limbs4) (ofCanonical : Limbs4 → F)
    (hMod : modLimbs.toNat = FieldModel.modulus F)
    (hof : ∀ l : Limbs4, l.toNat < FieldModel.modulus F → ofCanonical l = (l.toNat : F))
    (hBound : FieldModel.modulus F < 2 ^ 255)
    {N_max B_fp : Nat} (hN : N_max < 182 * 2 ^ 121)
    (hMul : 6 * (N_max * N_max) ≤ B_fp * 2 ^ 256) :
    letI : MeasurableSpace (List Digest32) := ⊤
    (∫⁻ ω : List Digest32,
        (2 : ℝ≥0∞) ^ listDupCount ω * (fieldPairs modLimbs ofCanonical ω : ℝ≥0∞)
        ∂𝒟[sampleList (Ans := Digest32) N_max]) ≤ (B_fp : ℝ≥0∞) := by
  let : MeasurableSpace (List Digest32) := ⊤
  let P : Digest32 → Digest32 → Bool := fun d1 d2 =>
    digestAccepted modLimbs false d1 && digestAccepted modLimbs false d2 &&
      (digestToField ofCanonical d1 == digestToField ofCanonical d2)
  have hP : ∀ d1, Pr{let d2 ← ($ᵗ Digest32 : ProbComp Digest32)}[P d1 d2 = true] ≤
      (2 : ℝ≥0∞) / (2 ^ 256 : ℝ≥0∞) :=
    prEvent_digest_fieldEq_le modLimbs ofCanonical hMod hof hBound
  have hEq : ∀ ω ∈ support (sampleList (Ans := Digest32) N_max),
      (2 : ℝ≥0∞) ^ listDupCount ω * (fieldPairs modLimbs ofCanonical ω : ℝ≥0∞) =
      ∑ e1 : Fin N_max, ∑ e2 : Fin N_max,
        if e1.val < e2.val then
          (2 : ℝ≥0∞) ^ listDupCount ω *
            (if P (ω.getD e1.val default) (ω.getD e2.val default) = true then 1 else 0)
        else 0 := by
    intro ω hω
    have hLen : ω.length = N_max := length_of_mem_support_sampleList N_max ω hω
    dsimp only [fieldPairs]
    have hSumEq : (∑ e1 : Fin ω.length, ∑ e2 : Fin ω.length,
        if e1.val < e2.val ∧
           digestAccepted modLimbs false (ω[e1.val]'e1.isLt) = true ∧
           digestAccepted modLimbs false (ω[e2.val]'e2.isLt) = true ∧
           digestToField ofCanonical (ω[e1.val]'e1.isLt) = digestToField ofCanonical (ω[e2.val]'e2.isLt)
        then (1 : Nat) else 0) =
        ∑ e1 : Fin N_max, ∑ e2 : Fin N_max,
          if e1.val < e2.val then
            if P (ω.getD e1.val default) (ω.getD e2.val default) = true then 1 else 0
          else 0 := by
      subst hLen
      refine Finset.sum_congr rfl fun e1 _ => Finset.sum_congr rfl fun e2 _ => ?_
      have hg1 : ω.getD e1.val default = ω[e1.val]'e1.isLt := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem e1.isLt]; rfl
      have hg2 : ω.getD e2.val default = ω[e2.val]'e2.isLt := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem e2.isLt]; rfl
      rw [hg1, hg2]
      by_cases hlt : e1.val < e2.val
      · simp only [hlt, true_and, ↓reduceIte, P, Bool.and_eq_true, beq_iff_eq, and_assoc]
      · simp [hlt]
    rw [hSumEq]
    push_cast
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun e1 _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun e2 _ => ?_
    split_ifs <;> simp
  rw [MeasureTheory.lintegral_congr_ae
    (evalDist.ae_of_forall_mem_support _ _ MeasurableSet.of_discrete hEq),
    MeasureTheory.lintegral_finsetSum _ fun _ _ => Measurable.of_discrete]
  have hEach : ∀ e1 : Fin N_max,
      (∫⁻ ω : List Digest32,
        (∑ e2 : Fin N_max,
          if e1.val < e2.val then
            (2 : ℝ≥0∞) ^ listDupCount ω *
              (if P (ω.getD e1.val default) (ω.getD e2.val default) = true then 1 else 0)
          else 0)
        ∂𝒟[sampleList (Ans := Digest32) N_max]) ≤
      ∑ e2 : Fin N_max, if e1.val < e2.val then (12 : ℝ≥0∞) / (2 ^ 256 : ℝ≥0∞) else 0 := by
    intro e1
    rw [MeasureTheory.lintegral_finsetSum _ fun _ _ => Measurable.of_discrete]
    refine Finset.sum_le_sum fun e2 _ => ?_
    by_cases hlt : e1.val < e2.val
    · simp only [hlt, ↓reduceIte]
      have hPair := lintegral_two_pow_listDupCount_mul_pair_le hN P ((2 : ℝ≥0∞) / (2 ^ 256 : ℝ≥0∞))
        hP e1.val e2.val hlt e2.isLt
      refine hPair.trans_eq ?_
      rw [← mul_div_assoc]; congr 1; norm_num
    · simp [hlt]
  refine (Finset.sum_le_sum fun e1 _ => hEach e1).trans ?_
  have hCount : (∑ e1 : Fin N_max, ∑ e2 : Fin N_max,
      if e1.val < e2.val then (12 : ℝ≥0∞) / (2 ^ 256 : ℝ≥0∞) else 0) =
      ((∑ e1 : Fin N_max, ∑ e2 : Fin N_max, if e1.val < e2.val then (1 : Nat) else 0 : Nat) : ℝ≥0∞) *
        ((12 : ℝ≥0∞) / (2 ^ 256 : ℝ≥0∞)) := by
    push_cast
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun e1 _ => ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun e2 _ => by split_ifs <;> simp
  rw [hCount]
  have hPairsNat : 2 * (∑ e1 : Fin N_max, ∑ e2 : Fin N_max, if e1.val < e2.val then (1 : Nat) else 0) ≤
      N_max * N_max := by
    have h2 : 2 * (∑ e1 : Fin N_max, ∑ e2 : Fin N_max, if e1.val < e2.val then (1 : Nat) else 0) =
        ∑ e1 : Fin N_max, ∑ e2 : Fin N_max, if e1 ≠ e2 then 1 else 0 := by
      have hSp : ∀ e1 e2 : Fin N_max,
          (if e1 ≠ e2 then (1 : Nat) else 0) =
          (if e1.val < e2.val then 1 else 0) + (if e2.val < e1.val then 1 else 0) := fun e1 e2 => by
        rcases lt_trichotomy e1.val e2.val with h | h | h
        · have hne : e1 ≠ e2 := fun he => by subst he; omega
          simp [hne, h, Nat.not_lt_of_gt h]
        · have heq : e1 = e2 := Fin.ext h
          simp [heq]
        · have hne : e1 ≠ e2 := fun he => by subst he; omega
          simp [hne, h, Nat.not_lt_of_gt h]
      simp_rw [hSp, Finset.sum_add_distrib]
      have hSwap : (∑ e1 : Fin N_max, ∑ e2 : Fin N_max, if e2.val < e1.val then (1 : Nat) else 0) =
          ∑ e1 : Fin N_max, ∑ e2 : Fin N_max, if e1.val < e2.val then 1 else 0 := Finset.sum_comm
      rw [hSwap, two_mul]
    rw [h2]
    calc ∑ e1 : Fin N_max, ∑ e2 : Fin N_max, (if e1 ≠ e2 then (1 : Nat) else 0)
        ≤ ∑ _e1 : Fin N_max, ∑ _e2 : Fin N_max, (1 : Nat) :=
          Finset.sum_le_sum fun _ _ => Finset.sum_le_sum fun _ _ => by split_ifs <;> omega
      _ = N_max * N_max := by simp
  have hNum : (∑ e1 : Fin N_max, ∑ e2 : Fin N_max, if e1.val < e2.val then (1 : Nat) else 0) * 12 ≤
      B_fp * 2 ^ 256 := by omega
  rw [← mul_div_assoc, ENNReal.div_le_iff (by positivity) (by finiteness)]
  exact_mod_cast hNum

lemma lintegral_two_pow_listDupCount_mul_fieldPairs_le {F : Type} [FieldModel F] [DecidableEq F]
    (modLimbs : Limbs4) (ofCanonical : Limbs4 → F)
    (hMod : modLimbs.toNat = FieldModel.modulus F)
    (hof : ∀ l : Limbs4, l.toNat < FieldModel.modulus F → ofCanonical l = (l.toNat : F))
    (hBound : FieldModel.modulus F < 2 ^ 255)
    {N_max : Nat} (hN : N_max < 182 * 2 ^ 121) :
    letI : MeasurableSpace (List Digest32) := ⊤
    (∫⁻ ω : List Digest32,
        (2 : ℝ≥0∞) ^ listDupCount ω * (fieldPairs modLimbs ofCanonical ω : ℝ≥0∞)
        ∂𝒟[sampleList (Ans := Digest32) N_max]) ≤ 13 := by
  refine (lintegral_two_pow_listDupCount_mul_fieldPairs_le_of_mul (B_fp := 13)
    modLimbs ofCanonical hMod hof hBound hN ?_).trans_eq (by norm_num)
  have hsq : N_max * N_max ≤ (182 * 2 ^ 121) * (182 * 2 ^ 121) :=
    Nat.mul_le_mul (Nat.le_of_lt hN) (Nat.le_of_lt hN)
  have hconst : 6 * ((182 * 2 ^ 121) * (182 * 2 ^ 121)) ≤ 13 * 2 ^ 256 := by norm_num
  omega

lemma lintegral_two_pow_listDupCount_mul_fieldPairs_le_one {F : Type} [FieldModel F] [DecidableEq F]
    (modLimbs : Limbs4) (ofCanonical : Limbs4 → F)
    (hMod : modLimbs.toNat = FieldModel.modulus F)
    (hof : ∀ l : Limbs4, l.toNat < FieldModel.modulus F → ofCanonical l = (l.toNat : F))
    (hBound : FieldModel.modulus F < 2 ^ 255)
    {N_max : Nat} (hSmall : N_max ≤ 13 * 2 ^ 121) :
    letI : MeasurableSpace (List Digest32) := ⊤
    (∫⁻ ω : List Digest32,
        (2 : ℝ≥0∞) ^ listDupCount ω * (fieldPairs modLimbs ofCanonical ω : ℝ≥0∞)
        ∂𝒟[sampleList (Ans := Digest32) N_max]) ≤ 1 := by
  have hN : N_max < 182 * 2 ^ 121 := by
    have : 13 * 2 ^ 121 < 182 * 2 ^ 121 := by norm_num
    omega
  refine (lintegral_two_pow_listDupCount_mul_fieldPairs_le_of_mul (B_fp := 1)
    modLimbs ofCanonical hMod hof hBound hN ?_).trans_eq (by simp)
  have hsq : N_max * N_max ≤ (13 * 2 ^ 121) * (13 * 2 ^ 121) := Nat.mul_le_mul hSmall hSmall
  have hconst : 6 * ((13 * 2 ^ 121) * (13 * 2 ^ 121)) ≤ 1 * 2 ^ 256 := by norm_num
  omega

lemma lintegral_fieldPairs_le {F : Type} [FieldModel F] [DecidableEq F]
    (modLimbs : Limbs4) (ofCanonical : Limbs4 → F)
    (hMod : modLimbs.toNat = FieldModel.modulus F)
    (hof : ∀ l : Limbs4, l.toNat < FieldModel.modulus F → ofCanonical l = (l.toNat : F))
    (hBound : FieldModel.modulus F < 2 ^ 255)
    {N_max : Nat} (hN : N_max < 182 * 2 ^ 121) :
    letI : MeasurableSpace (List Digest32) := ⊤
    (∫⁻ ω : List Digest32, (fieldPairs modLimbs ofCanonical ω : ℝ≥0∞)
        ∂𝒟[sampleList (Ans := Digest32) N_max]) ≤ 3 := by
  let : MeasurableSpace (List Digest32) := ⊤
  let : MeasurableSpace Digest32 := ⊤
  let P : Digest32 → Digest32 → Bool := fun d1 d2 =>
    digestAccepted modLimbs false d1 && digestAccepted modLimbs false d2 &&
      (digestToField ofCanonical d1 == digestToField ofCanonical d2)
  have hP : ∀ d1, Pr{let d2 ← ($ᵗ Digest32 : ProbComp Digest32)}[P d1 d2 = true] ≤
      (2 : ℝ≥0∞) / (2 ^ 256 : ℝ≥0∞) :=
    prEvent_digest_fieldEq_le modLimbs ofCanonical hMod hof hBound
  have hEq : ∀ ω ∈ support (sampleList (Ans := Digest32) N_max),
      (fieldPairs modLimbs ofCanonical ω : ℝ≥0∞) =
      ∑ e1 : Fin N_max, ∑ e2 : Fin N_max,
        if e1.val < e2.val then
          if P (ω.getD e1.val default) (ω.getD e2.val default) = true then (1 : ℝ≥0∞) else 0
        else 0 := by
    intro ω hω
    have hLen : ω.length = N_max := length_of_mem_support_sampleList N_max ω hω
    dsimp only [fieldPairs]
    subst hLen
    push_cast
    refine Finset.sum_congr rfl fun e1 _ => Finset.sum_congr rfl fun e2 _ => ?_
    have hg1 : ω.getD e1.val default = ω[e1.val]'e1.isLt := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem e1.isLt]; rfl
    have hg2 : ω.getD e2.val default = ω[e2.val]'e2.isLt := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem e2.isLt]; rfl
    rw [hg1, hg2]
    by_cases hlt : e1.val < e2.val
    · simp only [hlt, true_and, ↓reduceIte, P, Bool.and_eq_true, beq_iff_eq, and_assoc]
    · simp [hlt]
  rw [MeasureTheory.lintegral_congr_ae
    (evalDist.ae_of_forall_mem_support _ _ MeasurableSet.of_discrete hEq),
    MeasureTheory.lintegral_finsetSum _ fun _ _ => Measurable.of_discrete]
  have hPair : ∀ (e1 e2 : Fin N_max), e1.val < e2.val →
      (∫⁻ ω : List Digest32,
        (if P (ω.getD e1.val default) (ω.getD e2.val default) = true then (1 : ℝ≥0∞) else 0)
        ∂𝒟[sampleList (Ans := Digest32) N_max]) ≤ (2 : ℝ≥0∞) / (2 ^ 256 : ℝ≥0∞) := by
    intro e1 e2 h12
    rw [lintegral_sampleList_split e2.val (Nat.le_of_lt e2.isLt)]
    have hInner : ∀ pref ∈ support (sampleList (Ans := Digest32) e2.val),
        (∫⁻ tail : List Digest32,
          (if P ((pref ++ tail).getD e1.val default) ((pref ++ tail).getD e2.val default) = true
           then (1 : ℝ≥0∞) else 0)
          ∂𝒟[sampleList (Ans := Digest32) (N_max - e2.val)]) ≤ (2 : ℝ≥0∞) / (2 ^ 256 : ℝ≥0∞) := by
      intro pref hpref
      have hPLen : pref.length = e2.val := length_of_mem_support_sampleList e2.val pref hpref
      have hPos : 1 ≤ N_max - e2.val := by omega
      rw [lintegral_sampleList_split 1 hPos]
      have h1 : sampleList (Ans := Digest32) 1 = ((fun d : Digest32 => [d]) <$> ($ᵗ Digest32 : ProbComp Digest32)) := by
        simp [sampleList, map_eq_bind_pure_comp]
      rw [h1, lintegral_evalDist_map_of_discrete]
      have hConst : ∀ d2 : Digest32,
          (∫⁻ rest : List Digest32,
            (if P ((pref ++ ([d2] ++ rest)).getD e1.val default) ((pref ++ ([d2] ++ rest)).getD e2.val default) = true
             then (1 : ℝ≥0∞) else 0)
            ∂𝒟[sampleList (Ans := Digest32) (N_max - e2.val - 1)]) =
          if P (pref.getD e1.val default) d2 = true then 1 else 0 := fun d2 => by
        have hg : ∀ rest : List Digest32,
            (pref ++ ([d2] ++ rest)).getD e1.val default = pref.getD e1.val default ∧
            (pref ++ ([d2] ++ rest)).getD e2.val default = d2 := fun rest =>
          ⟨by simp [List.getD_eq_getElem?_getD, List.getElem?_append_left (hPLen.symm ▸ h12)],
           by simp [List.getD_eq_getElem?_getD, hPLen]⟩
        simp_rw [fun rest => (hg rest).1, fun rest => (hg rest).2]
        rw [MeasureTheory.lintegral_const, evalDist_apply_univ_eq_one, mul_one]
      simp_rw [hConst]
      have hInd : (fun d2 : Digest32 => if P (pref.getD e1.val default) d2 = true then (1 : ℝ≥0∞) else 0) =
          Set.indicator {d2 | P (pref.getD e1.val default) d2 = true} (fun _ => 1) := by
        ext d2; simp [Set.indicator]
      rw [hInd, MeasureTheory.lintegral_indicator_const MeasurableSet.of_discrete, one_mul,
        ← prEvent_eq_evalDist_of_discrete]
      exact hP (pref.getD e1.val default)
    refine (MeasureTheory.lintegral_mono_ae
      (evalDist.ae_of_forall_mem_support _ _ MeasurableSet.of_discrete hInner)).trans ?_
    rw [MeasureTheory.lintegral_const, evalDist_apply_univ_eq_one, mul_one]
  have hEach : ∀ e1 : Fin N_max,
      (∫⁻ ω : List Digest32,
        (∑ e2 : Fin N_max,
          if e1.val < e2.val then
            if P (ω.getD e1.val default) (ω.getD e2.val default) = true then (1 : ℝ≥0∞) else 0
          else 0)
        ∂𝒟[sampleList (Ans := Digest32) N_max]) ≤
      ∑ e2 : Fin N_max, if e1.val < e2.val then (2 : ℝ≥0∞) / (2 ^ 256 : ℝ≥0∞) else 0 := by
    intro e1
    rw [MeasureTheory.lintegral_finsetSum _ fun _ _ => Measurable.of_discrete]
    refine Finset.sum_le_sum fun e2 _ => ?_
    by_cases hlt : e1.val < e2.val
    · simp only [hlt, ↓reduceIte]; exact hPair e1 e2 hlt
    · simp [hlt]
  refine (Finset.sum_le_sum fun e1 _ => hEach e1).trans ?_
  have hCount : (∑ e1 : Fin N_max, ∑ e2 : Fin N_max,
      if e1.val < e2.val then (2 : ℝ≥0∞) / (2 ^ 256 : ℝ≥0∞) else 0) =
      ((∑ e1 : Fin N_max, ∑ e2 : Fin N_max, if e1.val < e2.val then (1 : Nat) else 0 : Nat) : ℝ≥0∞) *
        ((2 : ℝ≥0∞) / (2 ^ 256 : ℝ≥0∞)) := by
    push_cast
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun e1 _ => ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun e2 _ => by split_ifs <;> simp
  rw [hCount]
  have hPairsNat : 2 * (∑ e1 : Fin N_max, ∑ e2 : Fin N_max, if e1.val < e2.val then (1 : Nat) else 0) ≤
      N_max * N_max := by
    have h2 : 2 * (∑ e1 : Fin N_max, ∑ e2 : Fin N_max, if e1.val < e2.val then (1 : Nat) else 0) =
        ∑ e1 : Fin N_max, ∑ e2 : Fin N_max, if e1 ≠ e2 then 1 else 0 := by
      have hSp : ∀ e1 e2 : Fin N_max,
          (if e1 ≠ e2 then (1 : Nat) else 0) =
          (if e1.val < e2.val then 1 else 0) + (if e2.val < e1.val then 1 else 0) := fun e1 e2 => by
        rcases lt_trichotomy e1.val e2.val with h | h | h
        · have hne : e1 ≠ e2 := fun he => by subst he; omega
          simp [hne, h, Nat.not_lt_of_gt h]
        · have heq : e1 = e2 := Fin.ext h
          simp [heq]
        · have hne : e1 ≠ e2 := fun he => by subst he; omega
          simp [hne, h, Nat.not_lt_of_gt h]
      simp_rw [hSp, Finset.sum_add_distrib]
      have hSwap : (∑ e1 : Fin N_max, ∑ e2 : Fin N_max, if e2.val < e1.val then (1 : Nat) else 0) =
          ∑ e1 : Fin N_max, ∑ e2 : Fin N_max, if e1.val < e2.val then 1 else 0 := Finset.sum_comm
      rw [hSwap, two_mul]
    rw [h2]
    calc ∑ e1 : Fin N_max, ∑ e2 : Fin N_max, (if e1 ≠ e2 then (1 : Nat) else 0)
        ≤ ∑ _e1 : Fin N_max, ∑ _e2 : Fin N_max, (1 : Nat) :=
          Finset.sum_le_sum fun _ _ => Finset.sum_le_sum fun _ _ => by split_ifs <;> omega
      _ = N_max * N_max := by simp
  have hNum : (∑ e1 : Fin N_max, ∑ e2 : Fin N_max, if e1.val < e2.val then (1 : Nat) else 0) * 2 ≤
      3 * 2 ^ 256 := by
    have hsq : N_max * N_max ≤ (182 * 2 ^ 121) * (182 * 2 ^ 121) :=
      Nat.mul_le_mul (Nat.le_of_lt hN) (Nat.le_of_lt hN)
    have hconst : (182 * 2 ^ 121) * (182 * 2 ^ 121) ≤ 3 * 2 ^ 256 := by norm_num
    omega
  rw [← mul_div_assoc, ENNReal.div_le_iff (by positivity) (by finiteness)]
  exact_mod_cast hNum

/-! ### Section 3: Master Two-Stage Adaptive 3-Case Pre-Sample Engine -/

lemma nat_div_two_pow_256_le_div_three {nMod c : Nat}
    (h254 : 2 ^ 254 < nMod) (h3 : 3 * (nMod - 1) ≤ 2 ^ 256) :
    (c : ℝ≥0∞) / (2 ^ 256 : ℝ≥0∞) ≤
      (c : ℝ≥0∞) / ((3 : ℝ≥0∞) * ((nMod - 1 : Nat) : ℝ≥0∞)) := by
  have hpos : 0 < nMod - 1 := by
    have : 2 ≤ 2 ^ 254 := by
      calc 2 = 2 ^ 1 := by norm_num
        _ ≤ 2 ^ 254 := Nat.pow_le_pow_right (by norm_num) (by omega)
    omega
  refine ENNReal.div_le_div_left ?_ _
  have h3cast : ((3 * (nMod - 1) : Nat) : ℝ≥0∞) ≤ ((2 ^ 256 : Nat) : ℝ≥0∞) := Nat.cast_le.mpr h3
  simpa only [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] using h3cast

lemma one_div_two_pow_256_le_div_three {nMod : Nat}
    (h254 : 2 ^ 254 < nMod) (h3 : 3 * (nMod - 1) ≤ 2 ^ 256) :
    (1 : ℝ≥0∞) / (2 ^ 256 : ℝ≥0∞) ≤
      (1 : ℝ≥0∞) / ((3 : ℝ≥0∞) * ((nMod - 1 : Nat) : ℝ≥0∞)) := by
  simpa using nat_div_two_pow_256_le_div_three (c := 1) h254 h3

private lemma prod_one_add_le_inv_one_sub_sum_rat {ι : Type} [DecidableEq ι] (s : Finset ι) (a : ι → ℚ)
    (ha : ∀ i ∈ s, 0 ≤ a i) (hsum : ∑ i ∈ s, a i < 1) :
    (∏ i ∈ s, (1 + a i)) ≤ (1 - ∑ i ∈ s, a i)⁻¹ := by
  have hW : 1 - ∑ i ∈ s, a i ≤ ∏ i ∈ s, (1 - a i) := by
    have ha1 : ∀ i ∈ s, a i ≤ 1 := fun i hi =>
      le_of_lt (lt_of_le_of_lt (Finset.single_le_sum ha hi) hsum)
    clear hsum
    induction s using Finset.induction_on with
    | empty => simp
    | insert x s hx ih =>
        rw [Finset.sum_insert hx, Finset.prod_insert hx]
        have hx0 : 0 ≤ a x := ha x (Finset.mem_insert_self x s)
        have hx1 : a x ≤ 1 := ha1 x (Finset.mem_insert_self x s)
        have hs0 : ∀ i ∈ s, 0 ≤ a i := fun i hi => ha i (Finset.mem_insert_of_mem hi)
        have hs1 : ∀ i ∈ s, a i ≤ 1 := fun i hi => ha1 i (Finset.mem_insert_of_mem hi)
        have hih := ih hs0 hs1
        have hsum0 : 0 ≤ ∑ i ∈ s, a i := Finset.sum_nonneg hs0
        nlinarith
  have hden : 0 < 1 - ∑ i ∈ s, a i := sub_pos.mpr hsum
  have hMul1 : (∏ i ∈ s, (1 + a i)) * (∏ i ∈ s, (1 - a i)) ≤ 1 := by
    rw [← Finset.prod_mul_distrib]
    have hEach : ∀ i ∈ s, 0 ≤ (1 + a i) * (1 - a i) ∧ (1 + a i) * (1 - a i) ≤ 1 := fun i hi => by
      have hai := ha i hi
      have hle : a i ≤ ∑ j ∈ s, a j := Finset.single_le_sum ha hi
      exact ⟨mul_nonneg (by linarith) (by linarith), by nlinarith⟩
    clear hW hden hsum ha
    induction s using Finset.induction_on with
    | empty => simp
    | insert x s hx ih =>
        rw [Finset.prod_insert hx]
        have hx1 := hEach x (Finset.mem_insert_self x s)
        have ih1 := ih (fun i hi => hEach i (Finset.mem_insert_of_mem hi))
        have hnonneg : 0 ≤ ∏ i ∈ s, (1 + a i) * (1 - a i) :=
          Finset.prod_nonneg fun i hi => (hEach i (Finset.mem_insert_of_mem hi)).1
        calc ((1 + a x) * (1 - a x)) * (∏ i ∈ s, (1 + a i) * (1 - a i))
            ≤ 1 * 1 := mul_le_mul hx1.2 ih1 hnonneg (by norm_num)
          _ = 1 := by norm_num
  have h1 : (∏ i ∈ s, (1 + a i)) * (1 - ∑ i ∈ s, a i) ≤ 1 := by
    have hP0 : 0 ≤ ∏ i ∈ s, (1 + a i) := Finset.prod_nonneg fun i hi => by have := ha i hi; linarith
    exact (mul_le_mul_of_nonneg_left hW hP0).trans hMul1
  rw [← one_div, le_div_iff₀ hden]
  exact h1

lemma lintegral_two_pow_listDupCount_le_11_10 {N : Nat} (hN : N ≤ 13 * 2 ^ 121) :
    letI : MeasurableSpace (List Digest32) := ⊤
    (∫⁻ ω : List Digest32, (2 : ℝ≥0∞) ^ listDupCount ω ∂𝒟[sampleList (Ans := Digest32) N]) ≤
      (11 : ℝ≥0∞) / (10 : ℝ≥0∞) := by
  let : MeasurableSpace (List Digest32) := ⊤
  refine (lintegral_two_pow_listDupCount_le_prod N).trans ?_
  let a : Nat → ℚ := fun t => (t : ℚ) / (2 ^ 256 : ℚ)
  have ha0 : ∀ t ∈ Finset.range N, 0 ≤ a t := fun t _ => by dsimp only [a]; positivity
  have hSumLe : ∑ t ∈ Finset.range N, a t ≤ (1 : ℚ) / 11 := by
    have hSumNat : 2 * (∑ t ∈ Finset.range N, t) ≤ N * N := by
      have h2 := Finset.sum_range_id_mul_two N
      have hsub : N * (N - 1) ≤ N * N := Nat.mul_le_mul_left N (Nat.sub_le N 1)
      omega
    have hN2 : N * N ≤ (13 * 2 ^ 121) * (13 * 2 ^ 121) := Nat.mul_le_mul hN hN
    have hC : 11 * ((13 * 2 ^ 121) * (13 * 2 ^ 121)) ≤ 2 * 2 ^ 256 := by norm_num
    have hNat : (∑ t ∈ Finset.range N, t) * 11 ≤ 2 ^ 256 := by omega
    dsimp only [a]
    rw [← Finset.sum_div]
    have hCast : (∑ t ∈ Finset.range N, (t : ℚ)) = ((∑ t ∈ Finset.range N, t : Nat) : ℚ) := by push_cast; rfl
    rw [hCast, div_le_div_iff₀ (by positivity) (by norm_num : (0 : ℚ) < 11), one_mul]
    exact_mod_cast hNat
  have hSumLt1 : ∑ t ∈ Finset.range N, a t < 1 := lt_of_le_of_lt hSumLe (by norm_num)
  have hProdQ : ∏ t ∈ Finset.range N, (1 + a t) ≤ (11 : ℚ) / 10 := by
    refine (prod_one_add_le_inv_one_sub_sum_rat (Finset.range N) a ha0 hSumLt1).trans ?_
    have hden : (0 : ℚ) < 1 - (1 : ℚ) / 11 := by norm_num
    refine (inv_anti₀ hden (sub_le_sub_left hSumLe 1)).trans ?_
    norm_num
  have hEqENN : (∏ t ∈ Finset.range N, (1 + (t : ℝ≥0∞) / (2 ^ 256 : ℝ≥0∞))) =
      ENNReal.ofReal ((∏ t ∈ Finset.range N, (1 + a t) : ℚ) : ℝ) := by
    rw [Rat.cast_prod, ENNReal.ofReal_prod_of_nonneg (fun t ht => by
      have := ha0 t ht; exact_mod_cast (by linarith : (0 : ℚ) ≤ 1 + a t))]
    refine Finset.prod_congr rfl fun t _ => ?_
    dsimp only [a]
    rw [Rat.cast_add, Rat.cast_one, Rat.cast_div, Rat.cast_natCast, Rat.cast_pow, Rat.cast_ofNat,
      ENNReal.ofReal_add (by norm_num) (by positivity), ENNReal.ofReal_one,
      ENNReal.ofReal_div_of_pos (by positivity), ENNReal.ofReal_natCast,
      ENNReal.ofReal_pow (by norm_num), ENNReal.ofReal_ofNat]
  rw [hEqENN]
  refine (ENNReal.ofReal_le_ofReal (Rat.cast_le.mpr hProdQ)).trans_eq ?_
  rw [Rat.cast_div, Rat.cast_ofNat, Rat.cast_ofNat, ENNReal.ofReal_div_of_pos (by norm_num),
    ENNReal.ofReal_ofNat, ENNReal.ofReal_ofNat]

lemma sum_lintegral_two_pow_listDupCount_range_le_11_10 {Q N_max : Nat}
    (hQle : Q ≤ N_max) (hSmall : N_max ≤ 13 * 2 ^ 121) :
    letI : MeasurableSpace (List Digest32) := ⊤
    (∑ t ∈ Finset.range Q,
      ∫⁻ ω : List Digest32, (2 : ℝ≥0∞) ^ listDupCount (ω.take t)
        ∂𝒟[sampleList (Ans := Digest32) N_max]) ≤
      ((11 : ℝ≥0∞) / (10 : ℝ≥0∞)) * (Q : ℝ≥0∞) := by
  let : MeasurableSpace (List Digest32) := ⊤
  have hEach : ∀ t ∈ Finset.range Q,
      (∫⁻ ω : List Digest32, (2 : ℝ≥0∞) ^ listDupCount (ω.take t) ∂𝒟[sampleList (Ans := Digest32) N_max]) ≤
      (11 : ℝ≥0∞) / (10 : ℝ≥0∞) := fun t ht => by
    have htLe : t ≤ N_max := le_trans (Nat.le_of_lt (Finset.mem_range.mp ht)) hQle
    have hEq := evalDistEq_sampleList_take htLe
    have hMap : (∫⁻ ω : List Digest32, (2 : ℝ≥0∞) ^ listDupCount (ω.take t) ∂𝒟[sampleList (Ans := Digest32) N_max]) =
        ∫⁻ pref : List Digest32, (2 : ℝ≥0∞) ^ listDupCount pref ∂𝒟[sampleList (Ans := Digest32) t] := by
      rw [← hEq.evalDist_eq, lintegral_evalDist_map_of_discrete]
    rw [hMap]
    exact lintegral_two_pow_listDupCount_le_11_10 (le_trans htLe hSmall)
  calc _ ≤ ∑ _t ∈ Finset.range Q, ((11 : ℝ≥0∞) / (10 : ℝ≥0∞)) := Finset.sum_le_sum hEach
    _ = ((11 : ℝ≥0∞) / (10 : ℝ≥0∞)) * (Q : ℝ≥0∞) := by simp [Finset.sum_const, nsmul_eq_mul, mul_comm]

lemma sum_lintegral_two_pow_listDupCount_le_11_10 {Q N_max : Nat}
    (hQle : Q ≤ N_max) (hSmall : N_max ≤ 13 * 2 ^ 121) :
    letI : MeasurableSpace (List Digest32) := ⊤
    (∑ t ∈ Finset.range Q,
      ∫⁻ ω : List Digest32, (2 : ℝ≥0∞) ^ listDupCount (ω.take t)
        ∂𝒟[sampleList (Ans := Digest32) N_max]) +
    (∫⁻ ω : List Digest32, (2 : ℝ≥0∞) ^ listDupCount ω ∂𝒟[sampleList (Ans := Digest32) N_max]) ≤
      ((11 : ℝ≥0∞) / (10 : ℝ≥0∞)) * (Q + 1 : ℝ≥0∞) := by
  let : MeasurableSpace (List Digest32) := ⊤
  refine (add_le_add (sum_lintegral_two_pow_listDupCount_range_le_11_10 hQle hSmall)
    (lintegral_two_pow_listDupCount_le_11_10 hSmall)).trans_eq ?_
  ring

lemma nat_div_two_pow_256_le_ceil_div_three {nMod c : Nat}
    (h254 : 2 ^ 254 < nMod) (h3 : 3 * (nMod - 1) ≤ 2 ^ 256) :
    (c : ℝ≥0∞) / (2 ^ 256 : ℝ≥0∞) ≤
      (((c + 2) / 3 : Nat) : ℝ≥0∞) / ((nMod - 1 : Nat) : ℝ≥0∞) := by
  have hpos : 0 < nMod - 1 := by
    have : 2 ≤ 2 ^ 254 := by
      calc 2 = 2 ^ 1 := by norm_num
        _ ≤ 2 ^ 254 := Nat.pow_le_pow_right (by norm_num) (by omega)
    omega
  have hMne0 : ((nMod - 1 : Nat) : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr hpos.ne'
  have hMtop : ((nMod - 1 : Nat) : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top _
  have hceil : c ≤ 3 * ((c + 2) / 3) := by omega
  have hmul : c * (nMod - 1) ≤ ((c + 2) / 3) * 2 ^ 256 := by
    calc c * (nMod - 1) ≤ (3 * ((c + 2) / 3)) * (nMod - 1) := Nat.mul_le_mul_right _ hceil
      _ = ((c + 2) / 3) * (3 * (nMod - 1)) := by ring
      _ ≤ ((c + 2) / 3) * 2 ^ 256 := Nat.mul_le_mul_left _ h3
  rw [ENNReal.div_le_iff (by positivity) (by finiteness),
    div_eq_mul_inv, mul_right_comm, ← div_eq_mul_inv, ENNReal.le_div_iff_mul_le (Or.inl hMne0) (Or.inl hMtop)]
  exact_mod_cast hmul

lemma half_pow_512_le_one_div_two_pow_256 :
    (1 / 2 : ℝ≥0∞) ^ 512 ≤ (1 : ℝ≥0∞) / (2 ^ 256 : ℝ≥0∞) := by
  rw [one_div, one_div, ← ENNReal.inv_pow]
  exact ENNReal.inv_le_inv.mpr (pow_le_pow_right₀ (by norm_num : (1 : ℝ≥0∞) ≤ 2) (by norm_num : 256 ≤ 512))

lemma prEvent_congr_pred {α : Type} (mx : ProbComp α) {P Q : α → Prop}
    (h : ∀ x, P x ↔ Q x) :
    Pr{let x ← mx}[P x] = Pr{let x ← mx}[Q x] := by
  let : MeasurableSpace α := ⊤
  rw [prEvent_eq_evalDist_of_discrete, prEvent_eq_evalDist_of_discrete]
  congr 1; ext x; exact h x

lemma prEvent_mono_pred {α : Type} (mx : ProbComp α) {P Q : α → Prop}
    (h : ∀ x, P x → Q x) :
    Pr{let x ← mx}[P x] ≤ Pr{let x ← mx}[Q x] := by
  let : MeasurableSpace α := ⊤
  rw [prEvent_eq_evalDist_of_discrete, prEvent_eq_evalDist_of_discrete]
  exact MeasureTheory.measure_mono fun x hx => h x hx

lemma prEvent_mono_support {α : Type} (mx : ProbComp α) {P Q : α → Prop}
    (h : ∀ x ∈ support mx, P x → Q x) :
    Pr{let x ← mx}[P x] ≤ Pr{let x ← mx}[Q x] := by
  let : MeasurableSpace α := ⊤
  rw [prEvent_eq_evalDist_of_discrete, prEvent_eq_evalDist_of_discrete,
    ← MeasureTheory.lintegral_indicator_one MeasurableSet.of_discrete,
    ← MeasureTheory.lintegral_indicator_one MeasurableSet.of_discrete]
  refine MeasureTheory.lintegral_mono_ae
    (evalDist.ae_of_forall_mem_support _ _ MeasurableSet.of_discrete fun x hx => ?_)
  by_cases hP : P x
  · have hQ : Q x := h x hx hP
    rw [Set.indicator_of_mem hP, Set.indicator_of_mem hQ]
  · rw [Set.indicator_of_notMem hP]; exact bot_le

lemma prEvent_or_le {α : Type} (mx : ProbComp α) (P Q : α → Prop) :
    Pr{let x ← mx}[P x ∨ Q x] ≤ Pr{let x ← mx}[P x] + Pr{let x ← mx}[Q x] := by
  let : MeasurableSpace α := ⊤
  rw [prEvent_eq_evalDist_of_discrete, prEvent_eq_evalDist_of_discrete, prEvent_eq_evalDist_of_discrete]
  exact MeasureTheory.measure_union_le _ _

lemma sum_lintegral_two_pow_listDupCount_range_le_two_mul {Q N_max : Nat}
    (hQle : Q ≤ N_max) (hN : N_max < 182 * 2 ^ 121) (hGap : N_max ≤ Q + 2 ^ 121) :
    letI : MeasurableSpace (List Digest32) := ⊤
    (∑ t ∈ Finset.range Q,
      ∫⁻ ω : List Digest32, (2 : ℝ≥0∞) ^ listDupCount (ω.take t)
        ∂𝒟[sampleList (Ans := Digest32) N_max]) ≤ 2 * (Q : ℝ≥0∞) := by
  let : MeasurableSpace (List Digest32) := ⊤
  set S := ∑ t ∈ Finset.range Q,
    ∫⁻ ω : List Digest32, (2 : ℝ≥0∞) ^ listDupCount (ω.take t) ∂𝒟[sampleList (Ans := Digest32) N_max]
  set E := ∫⁻ ω : List Digest32, (2 : ℝ≥0∞) ^ listDupCount ω ∂𝒟[sampleList (Ans := Digest32) N_max]
  have hSE : S + E ≤ 2 * (Q + 1 : ℝ≥0∞) := sum_lintegral_two_pow_listDupCount_le_two hQle hN hGap
  have hSLeQE : S ≤ (Q : ℝ≥0∞) * E := by
    calc S ≤ ∑ _t ∈ Finset.range Q, E := Finset.sum_le_sum fun t _ =>
            MeasureTheory.lintegral_mono fun ω =>
              pow_le_pow_right₀ (by norm_num) (listDupCount_take_le ω t)
      _ = (Q : ℝ≥0∞) * E := by simp [Finset.sum_const, nsmul_eq_mul]
  have hQ1ne0 : ((Q + 1 : Nat) : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero Q)
  have hQ1top : ((Q + 1 : Nat) : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top _
  have hMul : ((Q + 1 : Nat) : ℝ≥0∞) * S ≤ ((Q + 1 : Nat) : ℝ≥0∞) * (2 * (Q : ℝ≥0∞)) := by
    calc ((Q + 1 : Nat) : ℝ≥0∞) * S
        = (Q : ℝ≥0∞) * S + S := by push_cast; ring
      _ ≤ (Q : ℝ≥0∞) * S + (Q : ℝ≥0∞) * E := add_le_add le_rfl hSLeQE
      _ = (Q : ℝ≥0∞) * (S + E) := by ring
      _ ≤ (Q : ℝ≥0∞) * (2 * (Q + 1 : ℝ≥0∞)) := mul_le_mul_of_nonneg_left hSE bot_le
      _ = ((Q + 1 : Nat) : ℝ≥0∞) * (2 * (Q : ℝ≥0∞)) := by push_cast; ring
  exact (ENNReal.mul_le_mul_iff_right hQ1ne0 hQ1top).mp hMul

lemma detEval_cache_mono {α : Type} (tape : List Digest32)
    (oa : OracleComp Sha256ROSpec α) :
    ∀ (cache : Sha256ROSpec.QueryCache) (births : ByteArray → Option Nat) (realized : Array Digest32)
      (q : ByteArray) (v : Digest32),
      cache q = some v →
      (detEval (fun _ d => d) default tape oa cache births realized).2.1 q = some v := by
  induction oa using OracleComp.inductionOn with
  | pure x => intro cache _ _ _ _ hq; exact hq
  | query_bind q0 k ih =>
      intro cache births realized q v hq
      rw [detEval_query_bind]
      cases h0 : cache q0 with
      | some v0 => exact ih v0 cache births realized q v hq
      | none =>
          have hne : q ≠ q0 := fun he => by subst he; rw [hq] at h0; cases h0
          exact ih _ (cache.cacheQuery q0 _) _ _ q v (by rw [QueryCache.cacheQuery_of_ne _ _ hne]; exact hq)

lemma runPrefix_inl_realized_size_le {α : Type} (pref : List Digest32)
    (oa : OracleComp Sha256ROSpec α) :
    ∀ (cache : Sha256ROSpec.QueryCache) (births : ByteArray → Option Nat) (realized : Array Digest32),
      realized.size ≤ pref.length →
      match runPrefix pref oa cache births realized with
      | Sum.inl res => res.2.2.2.size ≤ pref.length
      | Sum.inr _ => True := by
  induction oa using OracleComp.inductionOn with
  | pure x => intro _ _ realized hsz; exact hsz
  | query_bind q k ih =>
      intro cache births realized hsz
      change match (match cache q with
          | some v => runPrefix pref (k v) cache births realized
          | none =>
              if realized.size < pref.length then
                let d := pref.getD realized.size default
                runPrefix pref (k d) (cache.cacheQuery q d)
                  (Function.update births q (some realized.size)) (realized.push d)
              else Sum.inr ⟨q, k, cache, births, realized⟩) with
        | Sum.inl res => res.2.2.2.size ≤ pref.length
        | Sum.inr _ => True
      cases hq : cache q with
      | some v => exact ih v cache births realized hsz
      | none =>
          by_cases hlt : realized.size < pref.length
          · simp only [hlt, ↓reduceIte]
            exact ih _ _ _ _ (by rw [Array.size_push]; omega)
          · simp only [hlt, ↓reduceIte]

lemma runPrefix_isInr_of_lt_ans_length {Full Proj : Type}
    (progDet : OracleComp Sha256ROSpec (Option (Full × Proj × List ByteArray)))
    (pref tail : List Digest32) (v : Stage4View Proj)
    (hrun : runView progDet (pref ++ tail) = some v) (hlt : pref.length < v.2.2.length) :
    ∃ q k c' b' r', runPrefix pref progDet ∅ (fun _ => none) #[] = Sum.inr ⟨q, k, c', b', r'⟩ := by
  have heq := detEval_eq_runPrefix pref tail progDet ∅ (fun _ => none) #[] (Nat.zero_le _)
  have hle := runPrefix_inl_realized_size_le pref progDet ∅ (fun _ => none) #[] (Nat.zero_le _)
  cases hrp : runPrefix pref progDet ∅ (fun _ => none) #[] with
  | inl res =>
      rw [hrp] at heq hle
      dsimp only [runView, evalDetPure] at hrun
      rw [heq] at hrun
      cases h1 : res.1 with
      | none => simp [h1] at hrun
      | some t =>
          rcases t with ⟨full, proj, slots⟩
          simp only [h1] at hrun
          injection hrun with hv
          subst hv
          dsimp only at hlt hle
          have hsz : res.2.2.2.toList.length = res.2.2.2.size := Array.length_toList
          rw [hsz] at hlt
          exact absurd hlt (Nat.not_lt.mpr hle)
  | inr p =>
      rcases p with ⟨q, k, c', b', r'⟩
      exact ⟨q, k, c', b', r', rfl⟩

def uncachedKeys (c : Sha256ROSpec.QueryCache) (keys : List ByteArray) : List ByteArray :=
  keys.filter fun q => (c q).isNone

lemma uncachedKeys_nodup (c : Sha256ROSpec.QueryCache) {keys : List ByteArray} (hnd : keys.Nodup) :
    (uncachedKeys c keys).Nodup :=
  List.Nodup.filter _ hnd

lemma uncachedKeys_none (c : Sha256ROSpec.QueryCache) (keys : List ByteArray) :
    ∀ q ∈ uncachedKeys c keys, c q = none := by
  intro q hq
  have h := (List.mem_filter.mp hq).2
  exact Option.isNone_iff_eq_none.mp h

lemma presampleCache_eq_of_not_mem :
    ∀ (keys : List ByteArray) (c0 c1 : Sha256ROSpec.QueryCache),
      c1 ∈ support (presampleCache keys c0) →
      ∀ q, q ∉ keys → c1 q = c0 q
  | [], c0, c1, hmem, q, _ => by
      simp only [presampleCache, support_pure, Set.mem_singleton_iff] at hmem
      subst hmem; rfl
  | k :: ks, c0, c1, hmem, q, hnot => by
      dsimp only [presampleCache] at hmem
      rw [mem_support_bind_iff] at hmem
      obtain ⟨d, _, hmem'⟩ := hmem
      have hne : q ≠ k := fun he => hnot (he ▸ List.mem_cons_self ..)
      have hnotKs : q ∉ ks := fun hm => hnot (List.mem_cons_of_mem k hm)
      rw [presampleCache_eq_of_not_mem ks (c0.cacheQuery k d) c1 hmem' q hnotKs,
        QueryCache.cacheQuery_of_ne _ _ hne]

lemma presampleCache_preserves_cached (keys : List ByteArray) (c0 c1 : Sha256ROSpec.QueryCache)
    (hmem : c1 ∈ support (presampleCache keys c0)) (hnone : ∀ q ∈ keys, c0 q = none) :
    ∀ q v, c0 q = some v → c1 q = some v := fun q v hq => by
  have hnot : q ∉ keys := fun hm => by rw [hnone q hm] at hq; cases hq
  rw [presampleCache_eq_of_not_mem keys c0 c1 hmem q hnot, hq]

lemma presampleCache_mem_ne_none :
    ∀ (keys : List ByteArray) (c0 c1 : Sha256ROSpec.QueryCache),
      c1 ∈ support (presampleCache keys c0) →
      ∀ q ∈ keys, c1 q ≠ none
  | [], _, _, _, _, hq => by cases hq
  | k :: ks, c0, c1, hmem, q, hq => by
      dsimp only [presampleCache] at hmem
      rw [mem_support_bind_iff] at hmem
      obtain ⟨d, _, hmem'⟩ := hmem
      rcases List.mem_cons.mp hq with rfl | hqKs
      · by_cases hInKs : q ∈ ks
        · exact presampleCache_mem_ne_none ks (c0.cacheQuery q d) c1 hmem' q hInKs
        · rw [presampleCache_eq_of_not_mem ks (c0.cacheQuery q d) c1 hmem' q hInKs,
            QueryCache.cacheQuery_self]
          simp
      · exact presampleCache_mem_ne_none ks (c0.cacheQuery k d) c1 hmem' q hqKs

lemma stage4KeysDecided_of_all_cached (modLimbs : Limbs4) (nonZero : Bool)
    (c : Sha256ROSpec.QueryCache) :
    ∀ qs : List ByteArray, (∀ q ∈ qs, c q ≠ none) → stage4KeysDecided modLimbs nonZero c qs = true
  | [], _ => rfl
  | q :: rest, hall => by
      dsimp only [stage4KeysDecided]
      cases hq : c q with
      | none => exact False.elim (hall q (List.mem_cons_self ..) hq)
      | some d =>
          dsimp only
          split_ifs
          · rfl
          · exact stage4KeysDecided_of_all_cached modLimbs nonZero c rest
              (fun q' hq' => hall q' (List.mem_cons_of_mem q hq'))

lemma stage4KeysDecided_mono (modLimbs : Limbs4) (nonZero : Bool)
    (c1 c2 : Sha256ROSpec.QueryCache) (hext : ∀ q v, c1 q = some v → c2 q = some v) :
    ∀ qs : List ByteArray,
      stage4KeysDecided modLimbs nonZero c1 qs = true →
      stage4KeysDecided modLimbs nonZero c2 qs = true
  | [], _ => rfl
  | q :: rest, hdec => by
      dsimp only [stage4KeysDecided] at hdec ⊢
      cases hq1 : c1 q with
      | none => simp [hq1] at hdec
      | some d =>
          rw [hq1] at hdec
          rw [hext q d hq1]
          by_cases hacc : digestAccepted modLimbs nonZero d = true
          · simp [hacc]
          · simp only [hacc] at hdec ⊢
            exact stage4KeysDecided_mono modLimbs nonZero c1 c2 hext rest hdec

lemma stage4SeedDecided_mono (modLimbs : Limbs4) (nonZero : Bool)
    (c1 c2 : Sha256ROSpec.QueryCache) (hext : ∀ q v, c1 q = some v → c2 q = some v) (s : Digest32) :
    stage4SeedDecided modLimbs nonZero c1 s = true →
    stage4SeedDecided modLimbs nonZero c2 s = true :=
  stage4KeysDecided_mono modLimbs nonZero c1 c2 hext (stage4ExpandKeys s)

lemma prEvent_firstAcceptedDigest_none_le_pow_half (modLimbs : Limbs4) (nMod : Nat)
    (hMod : modLimbs.toNat = nMod) (hLow : 2 ^ 254 + 1 ≤ nMod) (hBound : nMod < 2 ^ 255)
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
      have hInner : ∀ d : Digest32,
          Pr{let xs ← (sampleList (Ans := Digest32) L >>= fun rest => pure (d :: rest))}[
            firstAcceptedDigest modLimbs nonZero xs = none] ≤
          (if digestAccepted modLimbs nonZero d = false then (1 : ℝ≥0∞) else 0) * (1 / 2 : ℝ≥0∞) ^ L := by
        intro d
        rw [prEvent_bind_eq_lintegral_of_discrete]
        have hEach : ∀ rest : List Digest32,
            Pr{let x ← (pure (d :: rest) : ProbComp (List Digest32))}[
              firstAcceptedDigest modLimbs nonZero x = none] =
            if digestAccepted modLimbs nonZero d = false then
              if firstAcceptedDigest modLimbs nonZero rest = none then 1 else 0
            else 0 := fun rest => by
          rw [prEvent_pure]
          dsimp only [firstAcceptedDigest]
          by_cases hacc : digestAccepted modLimbs nonZero d = true
          · simp [hacc]
          · have hf : digestAccepted modLimbs nonZero d = false := Bool.eq_false_iff.mpr hacc
            simp [hf]
        simp_rw [hEach]
        by_cases hrej : digestAccepted modLimbs nonZero d = false
        · simp only [hrej, ↓reduceIte, one_mul]
          have hInd : (fun rest : List Digest32 => if firstAcceptedDigest modLimbs nonZero rest = none then (1 : ℝ≥0∞) else 0) =
              Set.indicator {rest | firstAcceptedDigest modLimbs nonZero rest = none} (fun _ => 1) := by
            ext rest; simp [Set.indicator]
          rw [hInd, MeasureTheory.lintegral_indicator_const MeasurableSet.of_discrete, one_mul,
            ← prEvent_eq_evalDist_of_discrete]
          exact prEvent_firstAcceptedDigest_none_le_pow_half modLimbs nMod hMod hLow hBound nonZero L
        · simp [hrej]
      refine (MeasureTheory.lintegral_mono hInner).trans ?_
      rw [MeasureTheory.lintegral_mul_const _ Measurable.of_discrete]
      have hInd : (fun d : Digest32 => if digestAccepted modLimbs nonZero d = false then (1 : ℝ≥0∞) else 0) =
          Set.indicator {d | digestAccepted modLimbs nonZero d = false} (fun _ => 1) := by
        ext d; simp [Set.indicator]
      rw [hInd, MeasureTheory.lintegral_indicator_const MeasurableSet.of_discrete, one_mul,
        ← prEvent_eq_evalDist_of_discrete, pow_succ']
      exact mul_le_mul_of_nonneg_right
        (prEvent_digestAccepted_false_le_half modLimbs nMod hMod hLow hBound nonZero) bot_le

lemma prEvent_firstAcceptedDigest_in_finset_le {F : Type} [FieldModel F] [Fintype F] [DecidableEq F]
    (modLimbs : Limbs4) (ofCanonical : Limbs4 → F)
    (hMod : modLimbs.toNat = FieldModel.modulus F)
    (hof : ∀ l : Limbs4, l.toNat < FieldModel.modulus F → ofCanonical l = (l.toNat : F))
    (hBound : FieldModel.modulus F < 2 ^ 255) (h254 : 2 ^ 254 < FieldModel.modulus F)
    (nonZero : Bool) (T : Finset F) (L : Nat) :
    let N_eff := if nonZero then FieldModel.modulus F - 1 else FieldModel.modulus F
    Pr{let xs ← sampleList (Ans := Digest32) L}[
      ∃ d, firstAcceptedDigest modLimbs nonZero xs = some d ∧ digestToField ofCanonical d ∈ T] ≤
      (T.card : ℝ≥0∞) / (N_eff : ℝ≥0∞) := by
  intro N_eff
  have hPos : 1 < FieldModel.modulus F := by
    have : 2 ≤ 2 ^ 254 := by
      calc 2 = 2 ^ 1 := by norm_num
        _ ≤ 2 ^ 254 := Nat.pow_le_pow_right (by norm_num) (by omega)
    omega
  let P : Digest32 → Bool := fun d => decide (digestToField ofCanonical d ∈ T)
  have hVal : ∀ (c : Fin N_eff) (b : Fin 2),
      digestToField ofCanonical (digestWithIdx nonZero c.val b) =
        if nonZero then ((c.val + 1 : Nat) : F) else (c.val : F) := fun c b => by
    dsimp only [digestToField]
    have hb := (bytesTo255BitLimbs4_digestWithIdx nonZero hBound c.isLt b).2.2
    have hlt : (bytesTo255BitLimbs4 (digestWithIdx nonZero c.val b).toByteArray).toNat < FieldModel.modulus F := by
      rw [hb]
      have hcLt := c.isLt
      cases nonZero with
      | false => dsimp only [N_eff] at hcLt; simp only [Bool.false_eq_true, ↓reduceIte] at hcLt ⊢; exact hcLt
      | true => dsimp only [N_eff] at hcLt; simp only [↓reduceIte] at hcLt ⊢; omega
    rw [hof _ hlt, hb]
    cases nonZero <;> simp
  have hP : ∀ c : Fin N_eff, ∀ b1 b2 : Fin 2,
      P (digestWithIdx nonZero c.val b1) = P (digestWithIdx nonZero c.val b2) := fun c b1 b2 => by
    simp only [P, hVal c b1, hVal c b2]
  have hCard : (Finset.univ.filter fun c : Fin N_eff => P (digestWithIdx nonZero c.val 0) = true).card ≤ T.card := by
    let valOf : Fin N_eff → F := fun c => if nonZero then ((c.val + 1 : Nat) : F) else (c.val : F)
    have hInj : Function.Injective valOf := by
      intro c1 c2 heq
      dsimp only [valOf] at heq
      have h1Lt := c1.isLt; have h2Lt := c2.isLt
      cases nonZero with
      | false =>
          simp only [Bool.false_eq_true, ↓reduceIte] at heq
          have h1 : c1.val < FieldModel.modulus F := by simp [N_eff]
          have h2 : c2.val < FieldModel.modulus F := by simp [N_eff]
          exact Fin.ext (FieldModel.natCast_injective_of_lt (F := F) h1 h2 heq)
      | true =>
          simp only [↓reduceIte] at heq
          dsimp only [N_eff] at h1Lt h2Lt; simp only [↓reduceIte] at h1Lt h2Lt
          have hval := FieldModel.natCast_injective_of_lt (F := F) (by omega) (by omega) heq
          exact Fin.ext (by omega)
    rw [← Finset.card_image_of_injective _ hInj]
    refine Finset.card_le_card fun x hx => ?_
    rcases Finset.mem_image.mp hx with ⟨c, hc, rfl⟩
    have hp := (Finset.mem_filter.mp hc).2
    simpa [P, hVal c 0, valOf] using hp
  have hMain := prEvent_firstAcceptedDigest_pred_le modLimbs (FieldModel.modulus F) hMod hBound hPos
    nonZero P T.card hP hCard L
  refine (le_of_eq ?_).trans (hMain.trans ?_)
  · refine prEvent_congr_pred _ fun xs => ?_
    simp [P]
  · calc ((T.card : ℝ≥0∞) / (N_eff : ℝ≥0∞)) *
          Pr{let xs ← sampleList (Ans := Digest32) L}[(firstAcceptedDigest modLimbs nonZero xs).isSome]
        ≤ ((T.card : ℝ≥0∞) / (N_eff : ℝ≥0∞)) * 1 := by gcongr; exact prEvent_le_one _
      _ = (T.card : ℝ≥0∞) / (N_eff : ℝ≥0∞) := mul_one _

/-- Auxiliary: `firstAcceptedDigest` on a list of queries with a cached prefix/cache `c0`
and freshly filled uncached keys `U = uncachedKeys c0 qs`. -/
lemma firstAcceptedDigest_applyKeyVals_filter (modLimbs : Limbs4) (nonZero : Bool)
    (c0 : Sha256ROSpec.QueryCache) :
    ∀ (qs : List ByteArray) (vals : List Digest32),
      qs.Nodup → vals.length = (uncachedKeys c0 qs).length →
      (∀ q ∈ qs, ∀ d, c0 q = some d → digestAccepted modLimbs nonZero d = false) →
      firstAcceptedDigest modLimbs nonZero
        (qs.map fun q => (applyKeyVals (uncachedKeys c0 qs) vals c0 q).getD default) =
      firstAcceptedDigest modLimbs nonZero vals
  | [], vals, _, hLen, _ => by
      have hv : vals = [] := List.eq_nil_of_length_eq_zero (by simpa [uncachedKeys] using hLen)
      subst hv; rfl
  | q :: rest, vals, hnd, hLen, hRej => by
      rw [List.nodup_cons] at hnd
      rcases hnd with ⟨hqNot, hndRest⟩
      cases hq : c0 q with
      | some d =>
          have hU : uncachedKeys c0 (q :: rest) = uncachedKeys c0 rest := by
            simp [uncachedKeys, hq]
          have hNotU : q ∉ uncachedKeys c0 rest := fun hm => hqNot (List.mem_filter.mp hm).1
          have hAccF : digestAccepted modLimbs nonZero d = false := hRej q (List.mem_cons_self ..) d hq
          rw [hU] at hLen ⊢
          simp only [List.map_cons, firstAcceptedDigest,
            applyKeyVals_lookup_of_not_mem (uncachedKeys c0 rest) vals c0 hNotU,
            hq, Option.getD_some, hAccF, Bool.false_eq_true, ↓reduceIte]
          exact firstAcceptedDigest_applyKeyVals_filter modLimbs nonZero c0 rest vals hndRest hLen
            (fun q' hq' d' hqc' => hRej q' (List.mem_cons_of_mem q hq') d' hqc')
      | none =>
          have hU : uncachedKeys c0 (q :: rest) = q :: uncachedKeys c0 rest := by
            simp [uncachedKeys, hq]
          rw [hU] at hLen ⊢
          cases vals with
          | nil => simp at hLen
          | cons v vs =>
              simp only [List.length_cons, Nat.add_right_cancel_iff] at hLen
              have hUrestEq : uncachedKeys (c0.cacheQuery q v) rest = uncachedKeys c0 rest := by
                dsimp only [uncachedKeys]
                refine List.filter_congr fun q' hq' => ?_
                have hne : q' ≠ q := fun he => hqNot (he ▸ hq')
                rw [QueryCache.cacheQuery_of_ne _ _ hne]
              have hRej' : ∀ q' ∈ rest, ∀ d', c0.cacheQuery q v q' = some d' →
                  digestAccepted modLimbs nonZero d' = false := fun q' hq' d' hqc' => by
                have hne : q' ≠ q := fun he => hqNot (he ▸ hq')
                rw [QueryCache.cacheQuery_of_ne _ _ hne] at hqc'
                exact hRej q' (List.mem_cons_of_mem q hq') d' hqc'
              have hNotURest : q ∉ uncachedKeys c0 rest := fun hm => hqNot (List.mem_filter.mp hm).1
              have hLookQ : applyKeyVals (q :: uncachedKeys c0 rest) (v :: vs) c0 q = some v := by
                dsimp only [applyKeyVals]
                rw [applyKeyVals_lookup_of_not_mem (uncachedKeys c0 rest) vs (c0.cacheQuery q v) hNotURest,
                  QueryCache.cacheQuery_self]
              simp only [List.map_cons, firstAcceptedDigest, hLookQ, Option.getD_some]
              by_cases hacc : digestAccepted modLimbs nonZero v = true
              · simp [hacc]
              · simp only [hacc]
                have hMapEq : (rest.map fun q' => (applyKeyVals (q :: uncachedKeys c0 rest) (v :: vs) c0 q').getD default) =
                    rest.map fun q' => (applyKeyVals (uncachedKeys (c0.cacheQuery q v) rest) vs (c0.cacheQuery q v) q').getD default := by
                  rw [hUrestEq]; rfl
                rw [hMapEq]
                exact firstAcceptedDigest_applyKeyVals_filter modLimbs nonZero (c0.cacheQuery q v) rest vs
                  hndRest (hUrestEq ▸ hLen) hRej'

lemma firstAcceptedDigest_append (modLimbs : Limbs4) (nonZero : Bool) :
    ∀ (l1 l2 : List Digest32),
      firstAcceptedDigest modLimbs nonZero (l1 ++ l2) =
        match firstAcceptedDigest modLimbs nonZero l1 with
        | some d => some d
        | none => firstAcceptedDigest modLimbs nonZero l2
  | [], l2 => rfl
  | d :: rest, l2 => by
      simp only [List.cons_append, firstAcceptedDigest]
      by_cases hacc : digestAccepted modLimbs nonZero d = true
      · simp [hacc]
      · simp only [hacc]
        exact firstAcceptedDigest_append modLimbs nonZero rest l2

lemma prEvent_goodKeys_decode_in_finset_le {F : Type} [FieldModel F] [Fintype F] [DecidableEq F]
    (modLimbs : Limbs4) (ofCanonical : Limbs4 → F) (fallback : F) (nonZero : Bool)
    (hMod : modLimbs.toNat = FieldModel.modulus F)
    (hof : ∀ l : Limbs4, l.toNat < FieldModel.modulus F → ofCanonical l = (l.toNat : F))
    (hBound : FieldModel.modulus F < 2 ^ 255) (h254 : 2 ^ 254 < FieldModel.modulus F)
    (cBase : Sha256ROSpec.QueryCache) (qs : List ByteArray) (hqsNd : qs.Nodup) (T : Finset F)
    (hNoHit : ∀ q ∈ qs, ∀ d,
      cBase q = some d → digestAccepted modLimbs nonZero d = true → digestToField ofCanonical d ∉ T)
    (hNotBad512 :
      (∃ q ∈ qs, ∃ d, cBase q = some d ∧ digestAccepted modLimbs nonZero d = true) ∨
      512 ≤ (uncachedKeys cBase qs).length) :
    let N_eff := if nonZero then FieldModel.modulus F - 1 else FieldModel.modulus F
    Pr{let cB ← presampleCache (uncachedKeys cBase qs) cBase}[
      (match firstAcceptedDigest modLimbs nonZero (qs.map fun q => (cB q).getD default) with
       | some d => digestToField ofCanonical d
       | none => fallback) ∈ T] ≤
      (T.card : ℝ≥0∞) / (N_eff : ℝ≥0∞) + (1 / 2 : ℝ≥0∞) ^ 512 := by
  classical
  intro N_eff
  have hLow : 2 ^ 254 + 1 ≤ FieldModel.modulus F := by omega
  let U := uncachedKeys cBase qs
  have hPres : presampleCache U cBase = (fun vals => applyKeyVals U vals cBase) <$> sampleList (Ans := Digest32) U.length := by
    rw [presampleCache_eq_sampleList U cBase, map_eq_bind_pure_comp]; rfl
  rw [hPres, prEvent_map_eq]
  by_cases hExAcc : ∃ q ∈ qs, ∃ d, cBase q = some d ∧ digestAccepted modLimbs nonZero d = true
  · -- Subcase (i): there is a pre-cached accepted query in `qs`, and its decoded value is `∉ T`.
    have hExIdx : ∃ i : Nat, ∃ hi : i < qs.length, ∃ d,
        cBase (qs[i]'hi) = some d ∧ digestAccepted modLimbs nonZero d = true := by
      rcases hExAcc with ⟨q, hq, d, hqc, hacc⟩
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hq
      exact ⟨i, hi, d, hqc, hacc⟩
    let i0 := Nat.find hExIdx
    have hi0Spec := Nat.find_spec hExIdx
    rcases hi0Spec with ⟨hi0Lt, d0, hq0C, hq0Acc⟩
    have hMin : ∀ j < i0, ∀ hj : j < qs.length, ∀ d,
        cBase (qs[j]'hj) = some d → digestAccepted modLimbs nonZero d = false := fun j hjLt hj d hjc => by
      by_contra hNotF
      have hT : digestAccepted modLimbs nonZero d = true := Bool.eq_true_of_not_eq_false hNotF
      exact Nat.find_min hExIdx hjLt ⟨hj, d, hjc, hT⟩
    have hd0NotT : digestToField ofCanonical d0 ∉ T :=
      hNoHit (qs[i0]'hi0Lt) (List.getElem_mem hi0Lt) d0 hq0C hq0Acc
    let qs1 := qs.take i0
    let qs2 := qs.drop i0
    have hSplitQs : qs = qs1 ++ qs2 := (List.take_append_drop i0 qs).symm
    have hSplitU : U = uncachedKeys cBase qs1 ++ uncachedKeys cBase qs2 := by
      dsimp only [U, uncachedKeys]; rw [← List.filter_append, ← hSplitQs]
    have hLenU : U.length = (uncachedKeys cBase qs1).length + (uncachedKeys cBase qs2).length := by
      rw [hSplitU, List.length_append]
    have hImp : ∀ vals ∈ support (sampleList (Ans := Digest32) U.length),
        (match firstAcceptedDigest modLimbs nonZero
            (qs.map fun q => (applyKeyVals U vals cBase q).getD default) with
         | some d => digestToField ofCanonical d
         | none => fallback) ∈ T →
        ∃ d, firstAcceptedDigest modLimbs nonZero (vals.take (uncachedKeys cBase qs1).length) = some d ∧
          digestToField ofCanonical d ∈ T := by
      intro vals hvals hMemT
      have hVLen : vals.length = U.length := length_of_mem_support_sampleList U.length vals hvals
      set L1 := (uncachedKeys cBase qs1).length
      let v1 := vals.take L1
      let v2 := vals.drop L1
      have hv1Len : v1.length = L1 := List.length_take_of_le (by omega)
      have hSplitV : vals = v1 ++ v2 := (List.take_append_drop L1 vals).symm
      have hqs1Nd : qs1.Nodup := List.Nodup.sublist (List.take_sublist i0 qs) hqsNd
      have hDisj12 : List.Disjoint qs1 qs2 := by
        intro x hx1 hx2
        have hndApp : (qs1 ++ qs2).Nodup := hSplitQs ▸ hqsNd
        exact ((List.nodup_append.mp hndApp).2.2 x hx1 x hx2) rfl
      have hApp1 : ∀ q ∈ qs1, applyKeyVals U vals cBase q = applyKeyVals (uncachedKeys cBase qs1) v1 cBase q := by
        intro q hq1
        have hNotU2 : q ∉ uncachedKeys cBase qs2 := fun hm =>
          hDisj12 hq1 (List.mem_filter.mp hm).1
        have hAppSplit : ∀ (k1 k2 : List ByteArray) (w1 w2 : List Digest32) (c : Sha256ROSpec.QueryCache),
            w1.length = k1.length →
            applyKeyVals (k1 ++ k2) (w1 ++ w2) c = applyKeyVals k2 w2 (applyKeyVals k1 w1 c) := by
          intro k1
          induction k1 with
          | nil =>
              intro k2 w1 w2 c hw1
              have : w1 = [] := List.eq_nil_of_length_eq_zero hw1
              subst this; rfl
          | cons a ks' ih =>
              intro k2 w1 w2 c hw1
              cases w1 with
              | nil => simp at hw1
              | cons b bs =>
                  simp only [List.cons_append, applyKeyVals]
                  exact ih k2 bs w2 (c.cacheQuery a b) (by simpa using hw1)
        rw [hSplitU, hSplitV, hAppSplit _ _ _ _ _ hv1Len,
          applyKeyVals_lookup_of_not_mem _ _ _ hNotU2]
      have hLook0 : applyKeyVals U vals cBase (qs[i0]'hi0Lt) = some d0 := by
        have hNotU : qs[i0]'hi0Lt ∉ U := fun hm => by
          have := uncachedKeys_none cBase qs _ hm
          rw [hq0C] at this; cases this
        rw [applyKeyVals_lookup_of_not_mem U vals cBase hNotU, hq0C]
      have hqs2Cons : qs2 = (qs[i0]'hi0Lt) :: qs.drop (i0 + 1) := List.drop_eq_getElem_cons hi0Lt
      have hFirstEq : firstAcceptedDigest modLimbs nonZero
            (qs.map fun q => (applyKeyVals U vals cBase q).getD default) =
          match firstAcceptedDigest modLimbs nonZero v1 with
          | some d => some d
          | none => some d0 := by
        conv_lhs => rw [hSplitQs, List.map_append]
        rw [firstAcceptedDigest_append]
        have hMap1 : (qs1.map fun q => (applyKeyVals U vals cBase q).getD default) =
            qs1.map fun q => (applyKeyVals (uncachedKeys cBase qs1) v1 cBase q).getD default :=
          List.map_congr_left fun q hq1 => by rw [hApp1 q hq1]
        have hRej1 : ∀ q ∈ qs1, ∀ d, cBase q = some d → digestAccepted modLimbs nonZero d = false := by
          intro q hq1 d hqc
          obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hq1
          have hjLt : j < i0 := by
            have htk : qs1.length ≤ i0 := List.length_take_le i0 qs
            omega
          have hjQs : j < qs.length := by omega
          have hget : qs1[j]'hj = qs[j]'hjQs := List.getElem_take
          rw [hget] at hqc
          exact hMin j hjLt hjQs d hqc
        rw [hMap1, firstAcceptedDigest_applyKeyVals_filter modLimbs nonZero cBase qs1 v1 hqs1Nd hv1Len hRej1]
        cases firstAcceptedDigest modLimbs nonZero v1 with
        | some d => rfl
        | none =>
            rw [hqs2Cons, List.map_cons, firstAcceptedDigest, hLook0, Option.getD_some, hq0Acc]
            rfl
      rw [hFirstEq] at hMemT
      cases hf : firstAcceptedDigest modLimbs nonZero v1 with
      | some d =>
          rw [hf] at hMemT
          exact ⟨d, rfl, hMemT⟩
      | none =>
          rw [hf] at hMemT
          exact False.elim (hd0NotT hMemT)
    have hPrLe : Pr{let vals ← sampleList (Ans := Digest32) U.length}[
          (match firstAcceptedDigest modLimbs nonZero
              (qs.map fun q => (applyKeyVals U vals cBase q).getD default) with
           | some d => digestToField ofCanonical d
           | none => fallback) ∈ T] ≤
        Pr{let vals ← sampleList (Ans := Digest32) U.length}[
          ∃ d, firstAcceptedDigest modLimbs nonZero (vals.take (uncachedKeys cBase qs1).length) = some d ∧
            digestToField ofCanonical d ∈ T] :=
      prEvent_mono_support _ hImp
    refine hPrLe.trans ?_
    have hTakeEq := evalDistEq_sampleList_take (k := (uncachedKeys cBase qs1).length) (n := U.length) (by omega)
    have hMapP : Pr{let vals ← sampleList (Ans := Digest32) U.length}[
          ∃ d, firstAcceptedDigest modLimbs nonZero (vals.take (uncachedKeys cBase qs1).length) = some d ∧
            digestToField ofCanonical d ∈ T] =
        Pr{let v1 ← sampleList (Ans := Digest32) (uncachedKeys cBase qs1).length}[
          ∃ d, firstAcceptedDigest modLimbs nonZero v1 = some d ∧ digestToField ofCanonical d ∈ T] := by
      rw [← prEvent_congr hTakeEq, prEvent_map_eq]
    rw [hMapP]
    exact (prEvent_firstAcceptedDigest_in_finset_le modLimbs ofCanonical hMod hof hBound h254 nonZero T _).trans le_self_add
  · -- Subcase (ii): no pre-cached accepted query -> `512 ≤ U.length`
    have hGe512 : 512 ≤ U.length := hNotBad512.resolve_left hExAcc
    have hRejAll : ∀ q ∈ qs, ∀ d, cBase q = some d → digestAccepted modLimbs nonZero d = false := by
      intro q hq d hqc
      by_contra hne
      exact hExAcc ⟨q, hq, d, hqc, Bool.eq_true_of_not_eq_false hne⟩
    have hImp : ∀ vals ∈ support (sampleList (Ans := Digest32) U.length),
        (match firstAcceptedDigest modLimbs nonZero
            (qs.map fun q => (applyKeyVals U vals cBase q).getD default) with
         | some d => digestToField ofCanonical d
         | none => fallback) ∈ T →
        (∃ d, firstAcceptedDigest modLimbs nonZero vals = some d ∧ digestToField ofCanonical d ∈ T) ∨
        firstAcceptedDigest modLimbs nonZero vals = none := by
      intro vals hvals hMemT
      have hVLen : vals.length = U.length := length_of_mem_support_sampleList U.length vals hvals
      rw [firstAcceptedDigest_applyKeyVals_filter modLimbs nonZero cBase qs vals hqsNd hVLen hRejAll] at hMemT
      cases hf : firstAcceptedDigest modLimbs nonZero vals with
      | some d => rw [hf] at hMemT; exact Or.inl ⟨d, rfl, hMemT⟩
      | none => exact Or.inr rfl
    refine (prEvent_mono_support _ hImp).trans ((prEvent_or_le _ _ _).trans (add_le_add ?_ ?_))
    · exact prEvent_firstAcceptedDigest_in_finset_le modLimbs ofCanonical hMod hof hBound h254 nonZero T U.length
    · exact (prEvent_firstAcceptedDigest_none_le_pow_half modLimbs (FieldModel.modulus F) hMod hLow hBound nonZero U.length).trans
        (pow_le_pow_of_le_one bot_le (ENNReal.div_le_of_le_mul (by norm_num)) hGe512)

lemma prEvent_goodSeed_decode_in_finset_le {F : Type} [FieldModel F] [Fintype F] [DecidableEq F]
    (modLimbs : Limbs4) (ofCanonical : Limbs4 → F) (fallback : F) (nonZero : Bool)
    (hMod : modLimbs.toNat = FieldModel.modulus F)
    (hof : ∀ l : Limbs4, l.toNat < FieldModel.modulus F → ofCanonical l = (l.toNat : F))
    (hBound : FieldModel.modulus F < 2 ^ 255) (h254 : 2 ^ 254 < FieldModel.modulus F)
    (cBase : Sha256ROSpec.QueryCache) (s : Digest32) (T : Finset F)
    (hNoHit : ∀ q ∈ stage4ExpandKeys s, ∀ d,
      cBase q = some d → digestAccepted modLimbs nonZero d = true → digestToField ofCanonical d ∉ T)
    (hNotBad512 :
      (∃ q ∈ stage4ExpandKeys s, ∃ d, cBase q = some d ∧ digestAccepted modLimbs nonZero d = true) ∨
      512 ≤ (uncachedKeys cBase (stage4ExpandKeys s)).length) :
    let N_eff := if nonZero then FieldModel.modulus F - 1 else FieldModel.modulus F
    Pr{let cB ← presampleCache (uncachedKeys cBase (stage4ExpandKeys s)) cBase}[
      stage4DecodeSeed modLimbs ofCanonical fallback nonZero cB s ∈ T] ≤
      (T.card : ℝ≥0∞) / (N_eff : ℝ≥0∞) + (1 / 2 : ℝ≥0∞) ^ 512 := by
  dsimp only [stage4DecodeSeed]
  have hnd := stage4ExpandKeys_nodup s
  generalize stage4ExpandKeys s = qs at hnd hNoHit hNotBad512 ⊢
  exact prEvent_goodKeys_decode_in_finset_le modLimbs ofCanonical fallback nonZero hMod hof hBound h254
    cBase qs hnd T hNoHit hNotBad512

/-- Master Two-Stage Adaptive 3-Case Pre-Sample Lemma (pointwise at a single prefix `pref`). -/
lemma prEvent_detEval_cache_twoStage_le {F α : Type} [FieldModel F] [Fintype F] [DecidableEq F]
    (modLimbs : Limbs4) (ofCanonical : Limbs4 → F) (fallback : F) (nonZero : Bool)
    (hMod : modLimbs.toNat = FieldModel.modulus F)
    (hof : ∀ l : Limbs4, l.toNat < FieldModel.modulus F → ofCanonical l = (l.toNat : F))
    (hBound : FieldModel.modulus F < 2 ^ 255) (h254 : 2 ^ 254 < FieldModel.modulus F)
    (prog : OracleComp Sha256ROSpec α) {Q_full : Nat} (hQ : prog.IsTotalQueryBound Q_full)
    (pref : List Digest32)
    (q_b : ByteArray) (k_b : Digest32 → OracleComp Sha256ROSpec α)
    (cPre0 : Sha256ROSpec.QueryCache) (bPre0 : ByteArray → Option Nat) (rPre0 : Array Digest32)
    (hrun : runPrefix pref prog ∅ (fun _ => none) #[] = Sum.inr ⟨q_b, k_b, cPre0, bPre0, rPre0⟩)
    (hNotExp : !isExpandQuery q_b = true)
    (stPre0 : Bad512State) (hstPre0 : runPrefixBad512 modLimbs pref prog {} = Sum.inr ⟨q_b, k_b, stPre0⟩)
    (ancSeeds : Finset Digest32)
    (targetOf : Sha256ROSpec.QueryCache → Finset F) (R_max : Nat)
    (hCardT : ∀ cA, (targetOf cA).card ≤ R_max)
    (hTargetExt : ∀ c1 c2,
      (∀ s ∈ ancSeeds, stage4SeedDecided modLimbs true c1 s = true) →
      (∀ q v, c1 q = some v → c2 q = some v) →
      targetOf c2 = targetOf c1) :
    let N_eff := if nonZero then FieldModel.modulus F - 1 else FieldModel.modulus F
    Pr{let tail ← sampleList (Ans := Digest32) (Q_full - pref.length)}[
      let cFinal := (detEval (fun _ d => d) default (pref ++ tail) prog ∅ (fun _ => none) #[]).2.1
      let d_b := (pref ++ tail).getD pref.length default
      (∀ s ∈ ancSeeds, stage4SeedDecided modLimbs true cFinal s = true) ∧
        stage4SeedDecided modLimbs nonZero cFinal d_b = true ∧
        stage4DecodeSeed modLimbs ofCanonical fallback nonZero cFinal d_b ∈ targetOf cFinal] ≤
    (R_max : ℝ≥0∞) / (N_eff : ℝ≥0∞) + (1 / 2 : ℝ≥0∞) ^ 512 +
      ((ancSeeds.card + R_max + fieldPairs modLimbs ofCanonical pref + (frozenSet stPre0).card : Nat) : ℝ≥0∞) /
        (2 ^ 256 : ℝ≥0∞) := by
  classical
  intro N_eff
  let : MeasurableSpace (α × Sha256ROSpec.QueryCache) := ⊤
  let : MeasurableSpace Sha256ROSpec.QueryCache := ⊤
  let : MeasurableSpace Digest32 := ⊤
  have hmatch := runPrefixBad512_matches_runPrefix modLimbs pref prog {} (fun _ => none)
  rw [hrun, hstPre0] at hmatch
  rcases hmatch with ⟨_, _, hcPreEq, hrPreEq⟩
  have hwfPre0 : WellFormedBad512 modLimbs pref stPre0 := by
    have h := wellFormedBad512_runPrefixBad512 modLimbs pref prog {} (wellFormedBad512_empty modLimbs pref)
    rwa [hstPre0] at h
  have hrb := runPrefix_bound pref prog Q_full hQ ∅ (fun _ => none) #[]
  rw [hrun] at hrb
  have hpre_eq := detEval_eq_runPrefix pref [] prog ∅ (fun _ => none) #[] (Nat.zero_le _)
  rw [hrun] at hpre_eq
  have hqNone : cPre0 q_b = none := hpre_eq.1
  have hrSz : rPre0.size = pref.length := hpre_eq.2.1
  have hstSz : stPre0.realized.size = pref.length := hrPreEq ▸ hrSz
  have hrem : (liftM (Sha256ROSpec.query q_b) >>= k_b).IsTotalQueryBound (Q_full - pref.length) := by
    have := hrb.1
    simp only [Array.size_empty, Nat.sub_zero, hrSz] at this
    exact this
  let oaRest := liftM (Sha256ROSpec.query q_b) >>= k_b
  let E_cache : Sha256ROSpec.QueryCache → Prop := fun cFinal =>
    ∃ d_b, cFinal q_b = some d_b ∧
      (∀ s ∈ ancSeeds, stage4SeedDecided modLimbs true cFinal s = true) ∧
      stage4SeedDecided modLimbs nonZero cFinal d_b = true ∧
      stage4DecodeSeed modLimbs ofCanonical fallback nonZero cFinal d_b ∈ targetOf cFinal
  have hE_mono : ∀ c1 c2, (∀ q v, c1 q = some v → c2 q = some v) → E_cache c1 → E_cache c2 := by
    rintro c1 c2 hext ⟨d_b, hqb, hanc, hdec, hmem⟩
    refine ⟨d_b, hext q_b d_b hqb,
      fun s hs => stage4SeedDecided_mono modLimbs true c1 c2 hext s (hanc s hs),
      stage4SeedDecided_mono modLimbs nonZero c1 c2 hext d_b hdec, ?_⟩
    rw [hTargetExt c1 c2 hanc hext,
      stage4DecodeSeed_eq_of_decided modLimbs ofCanonical fallback nonZero c1 c2 hext d_b hdec]
    exact hmem
  -- Step 1: reduce `sampleList` on `detEval` to `randomOracle oaRest` starting from `cPre0`.
  have hStep1 : Pr{let tail ← sampleList (Ans := Digest32) (Q_full - pref.length)}[
        let cFinal := (detEval (fun _ d => d) default (pref ++ tail) prog ∅ (fun _ => none) #[]).2.1
        let d_b := (pref ++ tail).getD pref.length default
        (∀ s ∈ ancSeeds, stage4SeedDecided modLimbs true cFinal s = true) ∧
          stage4SeedDecided modLimbs nonZero cFinal d_b = true ∧
          stage4DecodeSeed modLimbs ofCanonical fallback nonZero cFinal d_b ∈ targetOf cFinal] ≤
      Pr{let p ← (simulateQ Sha256ROSpec.randomOracle oaRest).run cPre0}[E_cache p.2] := by
    have hDetImp : ∀ tail : List Digest32,
        let res := detEval (fun _ d => d) default (pref ++ tail) prog ∅ (fun _ => none) #[]
        let res' := detEval (fun _ d => d) default (pref ++ tail) oaRest cPre0 bPre0 rPre0
        res = res' ∧ res'.2.1 q_b = some ((pref ++ tail).getD pref.length default) := fun tail => by
      have heq := detEval_eq_runPrefix pref tail prog ∅ (fun _ => none) #[] (Nat.zero_le _)
      rw [hrun] at heq
      refine ⟨heq.2.2, ?_⟩
      dsimp only [oaRest]
      rw [detEval_query_bind, hqNone, hrSz]
      exact detEval_cache_mono (pref ++ tail) (k_b _)
        (cPre0.cacheQuery q_b ((pref ++ tail).getD pref.length default)) _ _ q_b _
        (QueryCache.cacheQuery_self _ _ _)
    have hMap : Pr{let tail ← sampleList (Ans := Digest32) (Q_full - pref.length)}[
          let cFinal := (detEval (fun _ d => d) default (pref ++ tail) prog ∅ (fun _ => none) #[]).2.1
          let d_b := (pref ++ tail).getD pref.length default
          (∀ s ∈ ancSeeds, stage4SeedDecided modLimbs true cFinal s = true) ∧
            stage4SeedDecided modLimbs nonZero cFinal d_b = true ∧
            stage4DecodeSeed modLimbs ofCanonical fallback nonZero cFinal d_b ∈ targetOf cFinal] ≤
        Pr{let p ← ((fun tail =>
            let res' := detEval (fun _ d => d) default (pref ++ tail) oaRest cPre0 bPre0 rPre0
            (res'.1, res'.2.1)) <$> sampleList (Ans := Digest32) (Q_full - pref.length))}[E_cache p.2] := by
      rw [prEvent_map_eq]
      refine prEvent_mono_pred _ fun tail h => ?_
      rcases hDetImp tail with ⟨hEq, hqb⟩
      rw [hEq] at h
      exact ⟨(pref ++ tail).getD pref.length default, hqb, h.1, h.2.1, h.2.2⟩
    refine hMap.trans_eq ?_
    exact prEvent_congr (detEval_sampleList_evalDistEq_randomOracle oaRest
      (Q_full - pref.length) hrem pref cPre0 bPre0 rPre0 hrSz) (fun p => E_cache p.2)
  refine hStep1.trans ?_
  -- Step 2: Stage A pre-sampling of all uncached expand keys of `ancSeeds`.
  let allAncKeys : List ByteArray := (ancSeeds.toList.flatMap stage4ExpandKeys).dedup
  let A_keys : List ByteArray := uncachedKeys cPre0 allAncKeys
  have hAnd : A_keys.Nodup := uncachedKeys_nodup cPre0 (List.nodup_dedup _)
  have hAnone : ∀ q ∈ A_keys, cPre0 q = none := uncachedKeys_none cPre0 allAncKeys
  have hAIsExp : ∀ q ∈ A_keys, ∃ s ∈ ancSeeds, q ∈ stage4ExpandKeys s := by
    intro q hq
    have hmem := List.mem_dedup.mp (List.mem_filter.mp hq).1
    rcases List.mem_flatMap.mp hmem with ⟨s, hsL, hqs⟩
    exact ⟨s, Finset.mem_toList.mp hsL, hqs⟩
  have hqbNotA : q_b ∉ A_keys := by
    intro hm
    obtain ⟨s, _, hqs⟩ := hAIsExp q_b hm
    have hexp := isExpandQuery_of_mem_stage4ExpandKeys hqs
    simp [hexp] at hNotExp
  have hStep2 : Pr{let p ← (simulateQ Sha256ROSpec.randomOracle oaRest).run cPre0}[E_cache p.2] ≤
      Pr{let p ← (presampleCache A_keys cPre0 >>= fun cA =>
        (simulateQ Sha256ROSpec.randomOracle oaRest).run cA)}[E_cache p.2] := by
    have hFill : Pr{let p ← (simulateQ Sha256ROSpec.randomOracle oaRest).run cPre0}[E_cache p.2] ≤
        Pr{let p ← ((simulateQ Sha256ROSpec.randomOracle oaRest).run cPre0 >>= fun p =>
          fillMissingCache A_keys p.2 >>= fun cFull => pure (p.1, cFull))}[E_cache p.2] := by
      rw [prEvent_bind_eq_lintegral_of_discrete, prEvent_eq_evalDist_of_discrete,
        ← MeasureTheory.lintegral_indicator_one MeasurableSet.of_discrete]
      refine MeasureTheory.lintegral_mono fun p => ?_
      by_cases hE : E_cache p.2
      · rw [Set.indicator_of_mem hE, Pi.one_apply]
        have hOne : Pr{let x ← (fillMissingCache A_keys p.2 >>= fun cFull => pure (p.1, cFull))}[E_cache x.2] = 1 := by
          rw [prEvent_eq_one_iff]
          intro x hx
          rw [mem_support_bind_iff] at hx
          obtain ⟨cFull, hcFull, hxEq⟩ := hx
          rw [support_pure, Set.mem_singleton_iff] at hxEq
          subst hxEq
          exact hE_mono p.2 cFull (fillMissingCache_preserves_cached A_keys p.2 cFull hcFull) hE
        exact le_of_eq hOne.symm
      · rw [Set.indicator_of_notMem hE]; exact bot_le
    refine hFill.trans_eq ?_
    exact prEvent_congr (presampleCache_evalDistEq oaRest A_keys cPre0 hAnd hAnone).symm (fun p => E_cache p.2)
  refine hStep2.trans ?_
  -- Step 3: Condition on `cA ← presampleCache A_keys cPre0`, then sample `d_b ← $ᵗ Digest32`,
  -- then adaptively pre-sample `B_keys(d_b)` when `d_b ∉ BadSeeds`.
  rw [prEvent_bind_eq_lintegral_of_discrete]
  have hPerCA : ∀ cA ∈ support (presampleCache A_keys cPre0),
      Pr{let p ← (simulateQ Sha256ROSpec.randomOracle oaRest).run cA}[E_cache p.2] ≤
      (R_max : ℝ≥0∞) / (N_eff : ℝ≥0∞) + (1 / 2 : ℝ≥0∞) ^ 512 +
        ((ancSeeds.card + R_max + fieldPairs modLimbs ofCanonical pref + (frozenSet stPre0).card : Nat) : ℝ≥0∞) /
          (2 ^ 256 : ℝ≥0∞) := by
    intro cA hcA
    have hqbNoneA : cA q_b = none := by
      rw [presampleCache_eq_of_not_mem A_keys cPre0 cA hcA q_b hqbNotA, hqNone]
    have hAncDecA : ∀ s ∈ ancSeeds, stage4SeedDecided modLimbs true cA s = true := by
      intro s hs
      refine stage4KeysDecided_of_all_cached modLimbs true cA (stage4ExpandKeys s) fun q hq => ?_
      cases hq0 : cPre0 q with
      | some d =>
          rw [presampleCache_preserves_cached A_keys cPre0 cA hcA hAnone q d hq0]; simp
      | none =>
          have hInA : q ∈ A_keys := by
            refine List.mem_filter.mpr ⟨List.mem_dedup.mpr (List.mem_flatMap.mpr ⟨s, Finset.mem_toList.mpr hs, hq⟩), ?_⟩
            simp [hq0]
          exact presampleCache_mem_ne_none A_keys cPre0 cA hcA q hInA
    have hStepQ : (simulateQ Sha256ROSpec.randomOracle oaRest).run cA =
        (($ᵗ Digest32 : ProbComp Digest32) >>= fun d_b =>
          (simulateQ Sha256ROSpec.randomOracle (k_b d_b)).run (cA.cacheQuery q_b d_b)) := by
      dsimp only [oaRest]
      rw [simulateQ_bind, simulateQ_spec_query, StateT.run_bind, randomOracle.run_eq, hqbNoneA]
      simp only [bind_assoc, pure_bind]
    rw [hStepQ, prEvent_bind_eq_lintegral_of_discrete]
    let T := targetOf cA
    have hCardT' : T.card ≤ R_max := hCardT cA
    let BadSeeds : Finset Digest32 :=
      ancSeeds ∪ hitSeeds modLimbs ofCanonical nonZero pref stPre0.seenKeys T ∪ frozenSet stPre0
    have hBadCard : BadSeeds.card ≤
        ancSeeds.card + R_max + fieldPairs modLimbs ofCanonical pref + (frozenSet stPre0).card := by
      have h1 : BadSeeds.card ≤ ancSeeds.card +
          (hitSeeds modLimbs ofCanonical nonZero pref stPre0.seenKeys T).card + (frozenSet stPre0).card := by
        calc BadSeeds.card
            ≤ (ancSeeds ∪ hitSeeds modLimbs ofCanonical nonZero pref stPre0.seenKeys T).card +
                (frozenSet stPre0).card := Finset.card_union_le _ _
          _ ≤ ancSeeds.card + (hitSeeds modLimbs ofCanonical nonZero pref stPre0.seenKeys T).card +
                (frozenSet stPre0).card := Nat.add_le_add_right (Finset.card_union_le _ _) _
      have hHit := card_hitSeeds_le_card_add_fieldPairs modLimbs ofCanonical nonZero pref stPre0.seenKeys T
      omega
    have hPerDb : ∀ d_b : Digest32,
        Pr{let p ← (simulateQ Sha256ROSpec.randomOracle (k_b d_b)).run (cA.cacheQuery q_b d_b)}[E_cache p.2] ≤
        ((R_max : ℝ≥0∞) / (N_eff : ℝ≥0∞) + (1 / 2 : ℝ≥0∞) ^ 512) +
          (if d_b ∈ BadSeeds then (1 : ℝ≥0∞) else 0) := by
      intro d_b
      by_cases hBad : d_b ∈ BadSeeds
      · rw [ite_eq_left hBad]
        exact (prEvent_le_one _).trans le_add_self
      · rw [ite_eq_right hBad, add_zero]
        have hNotAnc : d_b ∉ ancSeeds := fun h =>
          hBad (Finset.mem_union_left _ (Finset.mem_union_left _ h))
        have hNotHit : d_b ∉ hitSeeds modLimbs ofCanonical nonZero pref stPre0.seenKeys T := fun h =>
          hBad (Finset.mem_union_left _ (Finset.mem_union_right _ h))
        have hNotFro : d_b ∉ frozenSet stPre0 := fun h =>
          hBad (Finset.mem_union_right _ h)
        let cA1 := cA.cacheQuery q_b d_b
        have hcA1_eq : ∀ q ∈ stage4ExpandKeys d_b, cA1 q = cPre0 q := by
          intro q hq
          have hneQb : q ≠ q_b := by
            intro he; subst he
            have hexp := isExpandQuery_of_mem_stage4ExpandKeys hq
            simp [hexp] at hNotExp
          have hnotA : q ∉ A_keys := by
            intro hm
            obtain ⟨s, hs, hqs⟩ := hAIsExp q hm
            have hne : d_b ≠ s := fun he => hNotAnc (he ▸ hs)
            exact stage4ExpandKeys_disjoint_of_ne hne hq hqs
          dsimp only [cA1]
          rw [QueryCache.cacheQuery_of_ne _ _ hneQb,
            presampleCache_eq_of_not_mem A_keys cPre0 cA hcA q hnotA]
        let B_keys := uncachedKeys cA1 (stage4ExpandKeys d_b)
        have hBnd : B_keys.Nodup := uncachedKeys_nodup cA1 (stage4ExpandKeys_nodup d_b)
        have hBnone : ∀ q ∈ B_keys, cA1 q = none := uncachedKeys_none cA1 _
        have hStageB :
            Pr{let p ← (simulateQ Sha256ROSpec.randomOracle (k_b d_b)).run cA1}[E_cache p.2] ≤
            Pr{let cB ← presampleCache B_keys cA1}[
              stage4DecodeSeed modLimbs ofCanonical fallback nonZero cB d_b ∈ T] := by
          have hFillB :
              Pr{let p ← (simulateQ Sha256ROSpec.randomOracle (k_b d_b)).run cA1}[E_cache p.2] ≤
              Pr{let p ← ((simulateQ Sha256ROSpec.randomOracle (k_b d_b)).run cA1 >>= fun p =>
                fillMissingCache B_keys p.2 >>= fun cFull => pure (p.1, cFull))}[E_cache p.2] := by
            rw [prEvent_bind_eq_lintegral_of_discrete, prEvent_eq_evalDist_of_discrete,
              ← MeasureTheory.lintegral_indicator_one MeasurableSet.of_discrete]
            refine MeasureTheory.lintegral_mono fun p => ?_
            by_cases hE : E_cache p.2
            · rw [Set.indicator_of_mem hE, Pi.one_apply]
              have hOne : Pr{let x ← (fillMissingCache B_keys p.2 >>= fun cFull => pure (p.1, cFull))}[E_cache x.2] = 1 := by
                rw [prEvent_eq_one_iff]
                intro x hx
                rw [mem_support_bind_iff] at hx
                obtain ⟨cFull, hcFull, hxEq⟩ := hx
                rw [support_pure, Set.mem_singleton_iff] at hxEq
                subst hxEq
                exact hE_mono p.2 cFull (fillMissingCache_preserves_cached B_keys p.2 cFull hcFull) hE
              exact le_of_eq hOne.symm
            · rw [Set.indicator_of_notMem hE]; exact bot_le
          refine hFillB.trans ?_
          rw [prEvent_congr (presampleCache_evalDistEq (k_b d_b) B_keys cA1 hBnd hBnone).symm (fun p => E_cache p.2),
            prEvent_bind_eq_lintegral_of_discrete, prEvent_eq_evalDist_of_discrete,
            ← MeasureTheory.lintegral_indicator_one MeasurableSet.of_discrete]
          refine MeasureTheory.lintegral_mono_ae
            (evalDist.ae_of_forall_mem_support _ _ MeasurableSet.of_discrete fun cB hcB => ?_)
          by_cases hHit : stage4DecodeSeed modLimbs ofCanonical fallback nonZero cB d_b ∈ T
          · have hHitM : cB ∈ {cB | stage4DecodeSeed modLimbs ofCanonical fallback nonZero cB d_b ∈ T} := hHit
            rw [Set.indicator_of_mem hHitM, Pi.one_apply]; exact prEvent_le_one _
          · have hHitM : cB ∉ {cB | stage4DecodeSeed modLimbs ofCanonical fallback nonZero cB d_b ∈ T} := hHit
            rw [Set.indicator_of_notMem hHitM]
            suffices hZero : Pr{let p ← (simulateQ Sha256ROSpec.randomOracle (k_b d_b)).run cB}[E_cache p.2] = 0 by
              exact le_of_eq hZero
            rw [prEvent_eq_zero_iff]
            intro p hp hE
            have hextCB : ∀ q v, cB q = some v → p.2 q = some v :=
              fun q v hq => randomOracle_preserves_cached (k_b d_b) cB q v hq p hp
            have hextA1B : ∀ q v, cA1 q = some v → cB q = some v :=
              presampleCache_preserves_cached B_keys cA1 cB hcB hBnone
            have hextAA1 : ∀ q v, cA q = some v → cA1 q = some v := fun q v hqv => by
              have hne : q ≠ q_b := fun he => by subst he; rw [hqbNoneA] at hqv; cases hqv
              dsimp only [cA1]; rw [QueryCache.cacheQuery_of_ne _ _ hne]; exact hqv
            have hextAF : ∀ q v, cA q = some v → p.2 q = some v :=
              fun q v hqv => hextCB q v (hextA1B q v (hextAA1 q v hqv))
            have hqbB : cB q_b = some d_b := hextA1B q_b d_b (QueryCache.cacheQuery_self _ _ _)
            have hqbF : p.2 q_b = some d_b := hextCB q_b d_b hqbB
            have hDecB : stage4SeedDecided modLimbs nonZero cB d_b = true := by
              refine stage4KeysDecided_of_all_cached modLimbs nonZero cB (stage4ExpandKeys d_b) fun q hq => ?_
              cases hq1 : cA1 q with
              | some v => rw [hextA1B q v hq1]; simp
              | none =>
                  have hInB : q ∈ B_keys := List.mem_filter.mpr ⟨hq, by simp [hq1]⟩
                  exact presampleCache_mem_ne_none B_keys cA1 cB hcB q hInB
            rcases hE with ⟨d_b', hqb', _, _, hmem'⟩
            have hdEq : d_b' = d_b := Option.some.inj (hqb'.symm.trans hqbF)
            rw [hdEq, hTargetExt cA p.2 hAncDecA hextAF,
              stage4DecodeSeed_eq_of_decided modLimbs ofCanonical fallback nonZero cB p.2 hextCB d_b hDecB] at hmem'
            exact hHit hmem'
        refine hStageB.trans ?_
        -- Now invoke `prEvent_goodSeed_decode_in_finset_le` on `cA1` and `d_b`!
        have hNoHitA1 : ∀ q ∈ stage4ExpandKeys d_b, ∀ d,
            cA1 q = some d → digestAccepted modLimbs nonZero d = true → digestToField ofCanonical d ∉ T := by
          intro q hq d hqc hacc
          rw [hcA1_eq q hq, hcPreEq] at hqc
          exact not_mem_hitSeeds_spec modLimbs ofCanonical nonZero pref stPre0 hwfPre0 hstSz T d_b hNotHit q hq d hqc hacc
        have hNotBad512A1 :
            (∃ q ∈ stage4ExpandKeys d_b, ∃ d, cA1 q = some d ∧ digestAccepted modLimbs nonZero d = true) ∨
            512 ≤ B_keys.length := by
          by_cases hEx : ∃ q ∈ stage4ExpandKeys d_b, ∃ d, cA1 q = some d ∧ digestAccepted modLimbs nonZero d = true
          · exact Or.inl hEx
          · right
            have hNoTrue : ∀ q ∈ stage4ExpandKeys d_b, ∀ d,
                stPre0.cache q = some d → digestAccepted modLimbs true d = false := by
              intro q hq d hqc
              by_contra hnf
              have ht := Bool.eq_true_of_not_eq_false hnf
              have ha := digestAccepted_of_true modLimbs nonZero d ht
              exact hEx ⟨q, hq, d, by rw [hcA1_eq q hq, hcPreEq]; exact hqc, ha⟩
            have hLt512 : ((stage4ExpandKeys d_b).toFinset.filter fun q => decide (stPre0.cache q ≠ none)).card < 512 := by
              by_contra hge
              exact hNotFro (bad512_mem_frozenSet_of_512_rejected modLimbs pref stPre0 hwfPre0 d_b hNoTrue
                (Nat.le_of_not_lt hge))
            have hPart : ((stage4ExpandKeys d_b).toFinset.filter fun q => decide (stPre0.cache q ≠ none)).card +
                B_keys.length = 1024 := by
              have hBU : B_keys.length = ((stage4ExpandKeys d_b).toFinset.filter fun q => decide (stPre0.cache q = none)).card := by
                have hSetEq : B_keys.toFinset = (stage4ExpandKeys d_b).toFinset.filter fun q => decide (stPre0.cache q = none) := by
                  ext q
                  simp only [B_keys, uncachedKeys, List.mem_toFinset, List.mem_filter, Finset.mem_filter,
                    Option.isNone_iff_eq_none, decide_eq_true_eq]
                  constructor
                  · intro ⟨hq, hqn⟩
                    exact ⟨hq, by rw [← hcPreEq, ← hcA1_eq q hq]; exact hqn⟩
                  · intro ⟨hq, hqn⟩
                    exact ⟨hq, by rw [hcA1_eq q hq, hcPreEq]; exact hqn⟩
                rw [← List.toFinset_card_of_nodup hBnd, hSetEq]
              rw [hBU]
              have hdisj : Disjoint
                  ((stage4ExpandKeys d_b).toFinset.filter fun q => decide (stPre0.cache q ≠ none))
                  ((stage4ExpandKeys d_b).toFinset.filter fun q => decide (stPre0.cache q = none)) := by
                rw [Finset.disjoint_filter]; intro q _ h1 h2; simp at h1 h2; exact h1 h2
              rw [← Finset.card_union_of_disjoint hdisj]
              have hunion :
                  ((stage4ExpandKeys d_b).toFinset.filter fun q => decide (stPre0.cache q ≠ none)) ∪
                  ((stage4ExpandKeys d_b).toFinset.filter fun q => decide (stPre0.cache q = none)) =
                  (stage4ExpandKeys d_b).toFinset := by
                ext q; simp only [Finset.mem_union, Finset.mem_filter, decide_eq_true_eq]
                by_cases hq : stPre0.cache q = none <;> simp [hq]
              rw [hunion, List.toFinset_card_of_nodup (stage4ExpandKeys_nodup d_b), stage4ExpandKeys_length]
              rfl
            omega
        have hGood := prEvent_goodSeed_decode_in_finset_le modLimbs ofCanonical fallback nonZero
          hMod hof hBound h254 cA1 d_b T hNoHitA1 hNotBad512A1
        refine hGood.trans ?_
        gcongr
    refine (MeasureTheory.lintegral_mono hPerDb).trans ?_
    rw [MeasureTheory.lintegral_add_left Measurable.of_discrete,
      MeasureTheory.lintegral_const, evalDist_apply_univ_eq_one, mul_one,
      lintegral_uniformDigest32_mem_finset BadSeeds]
    gcongr
  refine (MeasureTheory.lintegral_mono_ae
    (evalDist.ae_of_forall_mem_support _ _ MeasurableSet.of_discrete hPerCA)).trans ?_
  rw [MeasureTheory.lintegral_const, evalDist_apply_univ_eq_one, mul_one]

/-! ### Section 3B: Integrated Sum Theorems (`Nat`, `Chain`, and `AllU`) -/

/-- Integrated 3-case pre-sample bound for a `Nat`-slot (`M = 1, C_mult = 1`, e.g. `wSlot`). -/
lemma sum_nat_threeCase_le {F POut Full Proj : Type} [FieldModel F] [Fintype F] [DecidableEq F]
    (modLimbs : Limbs4) (ofCanonical : Limbs4 → F) (fallback : F) (nonZero : Bool)
    (hMod : modLimbs.toNat = FieldModel.modulus F)
    (hof : ∀ l : Limbs4, l.toNat < FieldModel.modulus F → ofCanonical l = (l.toNat : F))
    (hBound : FieldModel.modulus F < 2 ^ 255) (h254 : 2 ^ 254 < FieldModel.modulus F)
    (h3 : 3 * (FieldModel.modulus F - 1) ≤ 2 ^ 256)
    {detProver : OracleComp Sha256ROSpec POut}
    {verif : POut → OracleComp Sha256ROSpec (Option (Full × Proj × List ByteArray))}
    {Q N_max : Nat}
    (hQ : OracleComp.IsTotalQueryBound detProver Q)
    (hQG : OracleComp.IsTotalQueryBound (detProver >>= verif) N_max)
    (hNmax : N_max < 182 * 2 ^ 121)
    {slotOf : Stage4View Proj → Option Nat}
    (hUniq : SlotUniqueAfterProver detProver verif slotOf)
    (ok : Nat → Stage4View Proj → Bool)
    (hOkSlot : ∀ b v, ok b v = true → slotOf v = some b)
    (ancSeedsOf : Nat → List Digest32 → Finset Digest32) (A_max : Nat)
    (hCardA : ∀ b pref, (ancSeedsOf b pref).card ≤ A_max)
    (targetOf : Nat → List Digest32 → Sha256ROSpec.QueryCache → Finset F) (R_max : Nat)
    (hCardT : ∀ b pref cA, (targetOf b pref cA).card ≤ R_max)
    (hTargetExt : ∀ b pref c1 c2,
      (∀ s ∈ ancSeedsOf b pref, stage4SeedDecided modLimbs true c1 s = true) →
      (∀ q v, c1 q = some v → c2 q = some v) →
      targetOf b pref c2 = targetOf b pref c1)
    (E_run : Nat → List Digest32 → Stage4View Proj → Prop)
    (hEventImp : ∀ (ω : List Digest32) (b : Nat) (v : Stage4View Proj),
      ω.length = N_max → b < v.2.2.length →
      runView (detProver >>= verif) ω = some v → ok b v = true → E_run b ω v →
      let cFinal := (detEval (fun _ d => d) default ω (detProver >>= verif) ∅ (fun _ => none) #[]).2.1
      (∀ q k' c' b' r',
        runPrefix (ω.take b) (detProver >>= verif) ∅ (fun _ => none) #[] = Sum.inr ⟨q, k', c', b', r'⟩ →
        !isExpandQuery q = true) ∧
      (∀ s ∈ ancSeedsOf b (ω.take b), stage4SeedDecided modLimbs true cFinal s = true) ∧
      stage4SeedDecided modLimbs nonZero cFinal (ω.getD b default) = true ∧
      stage4DecodeSeed modLimbs ofCanonical fallback nonZero cFinal (ω.getD b default) ∈
        targetOf b (ω.take b) cFinal) :
    Pr{let ω ← sampleList (Ans := Digest32) N_max}[
      ∃ (b : Nat) (v : Stage4View Proj),
        b < v.2.2.length ∧ runView (detProver >>= verif) ω = some v ∧ ok b v = true ∧ E_run b ω v] ≤
    ((3 * R_max + (1 + A_max + R_max) + 4 : Nat) : ℝ≥0∞) * (Q + 1 : ℝ≥0∞) /
      ((3 : ℝ≥0∞) * ((FieldModel.modulus F - 1 : Nat) : ℝ≥0∞)) := by
  classical
  let : MeasurableSpace (List Digest32) := ⊤
  set progDet := detProver >>= verif
  let N_eff := if nonZero then FieldModel.modulus F - 1 else FieldModel.modulus F
  have hNeffGe : FieldModel.modulus F - 1 ≤ N_eff := by dsimp only [N_eff]; split_ifs <;> omega
  let W : Fin N_max → List Digest32 → ℝ≥0∞ := fun j pref =>
    Pr{let tail ← sampleList (Ans := Digest32) (N_max - j.val)}[
      ∃ v, j.val < v.2.2.length ∧ runView progDet (pref ++ tail) = some v ∧
        ok j.val v = true ∧ E_run j.val (pref ++ tail) v]
  -- Step 1: union bound over `j : Fin N_max` and split each `j` at `pref = ω.take j`.
  have hUnion :
      Pr{let ω ← sampleList (Ans := Digest32) N_max}[
        ∃ (b : Nat) (v : Stage4View Proj),
          b < v.2.2.length ∧ runView progDet ω = some v ∧ ok b v = true ∧ E_run b ω v] ≤
      ∑ j : Fin N_max, ∫⁻ pref : List Digest32, W j pref ∂𝒟[sampleList (Ans := Digest32) j.val] := by
    rw [prEvent_eq_evalDist_of_discrete, ← MeasureTheory.lintegral_indicator_one MeasurableSet.of_discrete]
    have hPt : ∀ ω ∈ support (sampleList (Ans := Digest32) N_max),
        Set.indicator {ω | ∃ (b : Nat) (v : Stage4View Proj),
          b < v.2.2.length ∧ runView progDet ω = some v ∧ ok b v = true ∧ E_run b ω v} 1 ω ≤
        ∑ j : Fin N_max,
          if ∃ v, j.val < v.2.2.length ∧ runView progDet ω = some v ∧ ok j.val v = true ∧ E_run j.val ω v
          then (1 : ℝ≥0∞) else 0 := by
      intro ω hω
      have hLen : ω.length = N_max := length_of_mem_support_sampleList N_max ω hω
      by_cases hEx : ∃ (b : Nat) (v : Stage4View Proj),
          b < v.2.2.length ∧ runView progDet ω = some v ∧ ok b v = true ∧ E_run b ω v
      · rcases hEx with ⟨b, v, hbLt, hr, hok, hE⟩
        have hbN : b < N_max := lt_of_lt_of_le hbLt (runView_ans_take_eq progDet hQG hLen hr).1
        have hmem : ω ∈ {ω | ∃ (b : Nat) (v : Stage4View Proj),
            b < v.2.2.length ∧ runView progDet ω = some v ∧ ok b v = true ∧ E_run b ω v} :=
          ⟨b, v, hbLt, hr, hok, hE⟩
        rw [Set.indicator_of_mem hmem, Pi.one_apply]
        refine le_trans ?_ (Finset.single_le_sum (fun _ _ => bot_le) (Finset.mem_univ (⟨b, hbN⟩ : Fin N_max)))
        rw [ite_eq_left ⟨v, hbLt, hr, hok, hE⟩]
      · rw [Set.indicator_of_notMem hEx]; exact bot_le
    refine (MeasureTheory.lintegral_mono_ae
      (evalDist.ae_of_forall_mem_support _ _ MeasurableSet.of_discrete hPt)).trans ?_
    rw [MeasureTheory.lintegral_finsetSum _ fun _ _ => Measurable.of_discrete]
    refine Finset.sum_le_sum fun j _ => ?_
    rw [lintegral_sampleList_split j.val (Nat.le_of_lt j.isLt)]
    refine le_of_eq (MeasureTheory.lintegral_congr_ae (Filter.Eventually.of_forall fun pref => ?_))
    dsimp only [W]
    rw [prEvent_eq_evalDist_of_discrete, ← MeasureTheory.lintegral_indicator_one MeasurableSet.of_discrete]
    refine MeasureTheory.lintegral_congr fun tail => ?_
    by_cases h : ∃ v, j.val < v.2.2.length ∧ runView progDet (pref ++ tail) = some v ∧
        ok j.val v = true ∧ E_run j.val (pref ++ tail) v
    · rw [ite_eq_left h, Set.indicator_of_mem h, Pi.one_apply]
    · rw [ite_eq_right h, Set.indicator_of_notMem h]
  refine hUnion.trans ?_
  -- Step 2: rewrite each integral back to `ω ← sampleList N_max` via `ω.take j`, apply 3-case bound!
  have hTakeBack : ∀ j : Fin N_max,
      (∫⁻ pref : List Digest32, W j pref ∂𝒟[sampleList (Ans := Digest32) j.val]) =
      ∫⁻ ω : List Digest32, W j (ω.take j.val) ∂𝒟[sampleList (Ans := Digest32) N_max] := fun j => by
    have hEq := evalDistEq_sampleList_take (Nat.le_of_lt j.isLt)
    rw [← hEq.evalDist_eq, lintegral_evalDist_map_of_discrete]
  simp_rw [hTakeBack]
  rw [← MeasureTheory.lintegral_finsetSum _ fun _ _ => Measurable.of_discrete]
  let cConst : ℝ≥0∞ :=
    (R_max : ℝ≥0∞) / ((FieldModel.modulus F - 1 : Nat) : ℝ≥0∞) +
    ((1 + A_max + R_max : Nat) : ℝ≥0∞) / (2 ^ 256 : ℝ≥0∞)
  have hPtSum : ∀ ω ∈ support (sampleList (Ans := Digest32) N_max),
      (∑ j : Fin N_max, W j (ω.take j.val)) ≤
      (Q + 1 : ℝ≥0∞) * (cConst +
        ((fieldPairs modLimbs ofCanonical ω : ℝ≥0∞) + w512 (bad512Eval modLimbs ω progDet {}).2) /
          (2 ^ 256 : ℝ≥0∞)) := by
    intro ω hω
    have hLen : ω.length = N_max := length_of_mem_support_sampleList N_max ω hω
    set qp := (detEval (fun _ d => d) default ω detProver ∅ (fun _ => none) #[]).2.2.2.size
    have hqpLe : qp ≤ Q := by
      simpa [qp] using detEval_realized_size_le_of_isTotalQueryBound (fun _ d => d) default ω detProver Q hQ ∅ (fun _ => none) #[]
    let S_act : Finset (Fin N_max) := Finset.univ.filter fun j =>
      ∃ tail v, j.val < v.2.2.length ∧ runView progDet (ω.take j.val ++ tail) = some v ∧
        ok j.val v = true ∧ E_run j.val (ω.take j.val ++ tail) v ∧ tail.length = N_max - j.val
    have hActCard : S_act.card ≤ Q + 1 := by
      let Slt := S_act.filter fun j : Fin N_max => j.val < qp
      let Sge := S_act.filter fun j : Fin N_max => ¬ j.val < qp
      have hSplit : S_act.card = Slt.card + Sge.card := by
        simpa [Slt, Sge] using (Finset.card_filter_add_card_filter_not (s := S_act) (p := fun j : Fin N_max => j.val < qp)).symm
      have hLtLe : Slt.card ≤ Q := by
        have hSub : Slt.image Fin.val ⊆ Finset.range Q := by
          intro t ht
          rcases Finset.mem_image.mp ht with ⟨j, hj, rfl⟩
          exact Finset.mem_range.mpr (lt_of_lt_of_le (Finset.mem_filter.mp hj).2 hqpLe)
        rw [← Finset.card_image_of_injective Slt Fin.val_injective]
        exact (Finset.card_le_card hSub).trans (by simp)
      have hGeLe : Sge.card ≤ 1 := by
        refine Finset.card_le_one.mpr fun a ha b hb => ?_
        rcases Finset.mem_filter.mp ha with ⟨haA, haGe⟩
        rcases Finset.mem_filter.mp hb with ⟨hbA, hbGe⟩
        rcases (Finset.mem_filter.mp haA).2 with ⟨t1, v1, _, hr1, hok1, _, _⟩
        rcases (Finset.mem_filter.mp hbA).2 with ⟨t2, v2, _, hr2, hok2, _, _⟩
        exact Fin.ext (hUniq ω a.val b.val t1 t2 v1 v2 (Nat.le_of_not_lt haGe) (Nat.le_of_not_lt hbGe)
          (hLen.symm ▸ a.isLt) (hLen.symm ▸ b.isLt) hr1 (hOkSlot a.val v1 hok1) hr2 (hOkSlot b.val v2 hok2))
      omega
    have hZero : ∀ j : Fin N_max, j ∉ S_act → W j (ω.take j.val) = 0 := by
      intro j hj
      dsimp only [W]
      rw [prEvent_eq_zero_iff]
      intro tail htail ⟨v, hlt, hr, hok, hE⟩
      have hTLen : tail.length = N_max - j.val := length_of_mem_support_sampleList _ tail htail
      exact hj (Finset.mem_filter.mpr ⟨Finset.mem_univ _, tail, v, hlt, hr, hok, hE, hTLen⟩)
    have hEqAct : (∑ j : Fin N_max, W j (ω.take j.val)) = ∑ j ∈ S_act, W j (ω.take j.val) := by
      symm; exact Finset.sum_subset (Finset.subset_univ _) fun j _ hj => hZero j hj
    rw [hEqAct]
    have hEach : ∀ j ∈ S_act, W j (ω.take j.val) ≤
        cConst + ((fieldPairs modLimbs ofCanonical ω : ℝ≥0∞) +
          w512 (bad512Eval modLimbs ω progDet {}).2) / (2 ^ 256 : ℝ≥0∞) := by
      intro j hj
      rcases (Finset.mem_filter.mp hj).2 with ⟨tail0, v0, hlt0, hr0, hok0, hE0, hTLen0⟩
      set pref := ω.take j.val
      have hPrefLen : pref.length = j.val := List.length_take_of_le (by omega)
      have hLen0 : (pref ++ tail0).length = N_max := by rw [List.length_append, hPrefLen, hTLen0]; omega
      obtain ⟨q_b, k_b, cPre0, bPre0, rPre0, hrun⟩ :=
        runPrefix_isInr_of_lt_ans_length progDet pref tail0 v0 hr0 (by omega)
      have hNotExp : !isExpandQuery q_b = true := by
        have hImp0 := hEventImp (pref ++ tail0) j.val v0 hLen0 hlt0 hr0 hok0 hE0
        have hTake0 : (pref ++ tail0).take j.val = pref := List.take_left' hPrefLen
        exact hImp0.1 q_b k_b cPre0 bPre0 rPre0 (hTake0.symm ▸ hrun)
      have hmatch := runPrefixBad512_matches_runPrefix modLimbs pref progDet {} (fun _ => none)
      cases hrpB : runPrefixBad512 modLimbs pref progDet {} with
      | inl _ => rw [hrun, hrpB] at hmatch; exact False.elim hmatch
      | inr pB =>
          rcases pB with ⟨qB, kB, stPre0⟩
          rw [hrun, hrpB] at hmatch
          rcases hmatch with ⟨rfl, rfl, _, _⟩
          have hWLe : W j pref ≤
              Pr{let tail ← sampleList (Ans := Digest32) (N_max - pref.length)}[
                let cFinal := (detEval (fun _ d => d) default (pref ++ tail) progDet ∅ (fun _ => none) #[]).2.1
                let d_b := (pref ++ tail).getD pref.length default
                (∀ s ∈ ancSeedsOf j.val pref, stage4SeedDecided modLimbs true cFinal s = true) ∧
                  stage4SeedDecided modLimbs nonZero cFinal d_b = true ∧
                  stage4DecodeSeed modLimbs ofCanonical fallback nonZero cFinal d_b ∈ targetOf j.val pref cFinal] := by
            dsimp only [W]
            rw [hPrefLen]
            refine prEvent_mono_support _ fun tail htail ⟨v, hlt, hr, hok, hE⟩ => ?_
            have hTLen : tail.length = N_max - j.val := length_of_mem_support_sampleList _ tail htail
            have hLenT : (pref ++ tail).length = N_max := by rw [List.length_append, hPrefLen, hTLen]; omega
            have hTakeT : (pref ++ tail).take j.val = pref := List.take_left' hPrefLen
            have hI := hEventImp (pref ++ tail) j.val v hLenT hlt hr hok hE
            rw [hTakeT] at hI
            exact ⟨hI.2.1, hI.2.2.1, hI.2.2.2⟩
          refine hWLe.trans ?_
          have hTwo := prEvent_detEval_cache_twoStage_le modLimbs ofCanonical fallback nonZero
            hMod hof hBound h254 progDet hQG pref q_b k_b cPre0 bPre0 rPre0 hrun hNotExp
            stPre0 hrpB (ancSeedsOf j.val pref) (targetOf j.val pref) R_max
            (hCardT j.val pref) (hTargetExt j.val pref)
          refine hTwo.trans ?_
          have hFroLe : ((frozenSet stPre0).card : ℝ≥0∞) ≤ w512 (bad512Eval modLimbs ω progDet {}).2 := by
            have hSub : frozenSet stPre0 ⊆ frozenSet (bad512Eval modLimbs ω progDet {}).2 := by
              have hEqB := bad512Eval_eq_runPrefixBad512 modLimbs pref (ω.drop j.val) progDet {} (Nat.zero_le _)
              rw [hrpB, List.take_append_drop] at hEqB
              rw [hEqB.2.2]
              exact frozenSet_subset_bad512Eval modLimbs ω _ stPre0
            exact (Nat.cast_le.mpr (Finset.card_le_card hSub)).trans (frozenSet_card_le_w512 _)
          have hFPLe : fieldPairs modLimbs ofCanonical pref ≤ fieldPairs modLimbs ofCanonical ω :=
            fieldPairs_take_le modLimbs ofCanonical ω j.val
          have hAncLe : (ancSeedsOf j.val pref).card ≤ A_max := hCardA j.val pref
          calc (R_max : ℝ≥0∞) / (N_eff : ℝ≥0∞) + (1 / 2 : ℝ≥0∞) ^ 512 +
                (((ancSeedsOf j.val pref).card + R_max + fieldPairs modLimbs ofCanonical pref +
                  (frozenSet stPre0).card : Nat) : ℝ≥0∞) / (2 ^ 256 : ℝ≥0∞)
              ≤ (R_max : ℝ≥0∞) / ((FieldModel.modulus F - 1 : Nat) : ℝ≥0∞) +
                (1 : ℝ≥0∞) / (2 ^ 256 : ℝ≥0∞) +
                (((A_max + R_max : Nat) : ℝ≥0∞) + (fieldPairs modLimbs ofCanonical ω : ℝ≥0∞) +
                  w512 (bad512Eval modLimbs ω progDet {}).2) / (2 ^ 256 : ℝ≥0∞) := by
                  refine add_le_add (add_le_add ?_ half_pow_512_le_one_div_two_pow_256) ?_
                  · gcongr
                  · gcongr
                    push_cast
                    refine add_le_add (add_le_add (add_le_add ?_ le_rfl) ?_) hFroLe
                    · exact_mod_cast hAncLe
                    · exact_mod_cast hFPLe
            _ = cConst + ((fieldPairs modLimbs ofCanonical ω : ℝ≥0∞) +
                  w512 (bad512Eval modLimbs ω progDet {}).2) / (2 ^ 256 : ℝ≥0∞) := by
                  dsimp only [cConst]
                  simp only [Nat.cast_add, Nat.cast_one, ENNReal.add_div]
                  ring
    calc ∑ j ∈ S_act, W j (ω.take j.val)
        ≤ ∑ _j ∈ S_act, (cConst + ((fieldPairs modLimbs ofCanonical ω : ℝ≥0∞) +
            w512 (bad512Eval modLimbs ω progDet {}).2) / (2 ^ 256 : ℝ≥0∞)) := Finset.sum_le_sum hEach
      _ = (S_act.card : ℝ≥0∞) * (cConst + ((fieldPairs modLimbs ofCanonical ω : ℝ≥0∞) +
            w512 (bad512Eval modLimbs ω progDet {}).2) / (2 ^ 256 : ℝ≥0∞)) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ((Q + 1 : Nat) : ℝ≥0∞) * (cConst + ((fieldPairs modLimbs ofCanonical ω : ℝ≥0∞) +
            w512 (bad512Eval modLimbs ω progDet {}).2) / (2 ^ 256 : ℝ≥0∞)) := by gcongr
      _ = (Q + 1 : ℝ≥0∞) * (cConst + ((fieldPairs modLimbs ofCanonical ω : ℝ≥0∞) +
            w512 (bad512Eval modLimbs ω progDet {}).2) / (2 ^ 256 : ℝ≥0∞)) := by push_cast; rfl
  refine (MeasureTheory.lintegral_mono_ae
    (evalDist.ae_of_forall_mem_support _ _ MeasurableSet.of_discrete hPtSum)).trans ?_
  rw [MeasureTheory.lintegral_const_mul _ Measurable.of_discrete,
    MeasureTheory.lintegral_add_left Measurable.of_discrete,
    MeasureTheory.lintegral_const, evalDist_apply_univ_eq_one, mul_one]
  have hTailInt :
      (∫⁻ ω : List Digest32,
        ((fieldPairs modLimbs ofCanonical ω : ℝ≥0∞) + w512 (bad512Eval modLimbs ω progDet {}).2) /
          (2 ^ 256 : ℝ≥0∞)
        ∂𝒟[sampleList (Ans := Digest32) N_max]) ≤
      (4 : ℝ≥0∞) / ((3 : ℝ≥0∞) * ((FieldModel.modulus F - 1 : Nat) : ℝ≥0∞)) := by
    simp_rw [ENNReal.add_div, div_eq_mul_inv]
    rw [MeasureTheory.lintegral_add_left Measurable.of_discrete,
      MeasureTheory.lintegral_mul_const _ Measurable.of_discrete,
      MeasureTheory.lintegral_mul_const _ Measurable.of_discrete]
    have hFP := lintegral_fieldPairs_le modLimbs ofCanonical hMod hof hBound hNmax
    have hW5 := lintegral_w512_le modLimbs (FieldModel.modulus F) hMod hBound h254 progDet hQG hNmax
    calc (∫⁻ ω, (fieldPairs modLimbs ofCanonical ω : ℝ≥0∞) ∂𝒟[sampleList N_max]) * (2 ^ 256 : ℝ≥0∞)⁻¹ +
          (∫⁻ ω, w512 (bad512Eval modLimbs ω progDet {}).2 ∂𝒟[sampleList N_max]) * (2 ^ 256 : ℝ≥0∞)⁻¹
        ≤ 3 * (2 ^ 256 : ℝ≥0∞)⁻¹ + 1 * (2 ^ 256 : ℝ≥0∞)⁻¹ := by gcongr
      _ = ((4 : Nat) : ℝ≥0∞) / (2 ^ 256 : ℝ≥0∞) := by
          rw [div_eq_mul_inv]; push_cast; ring
      _ ≤ ((4 : Nat) : ℝ≥0∞) / ((3 : ℝ≥0∞) * ((FieldModel.modulus F - 1 : Nat) : ℝ≥0∞)) :=
          nat_div_two_pow_256_le_div_three h254 h3
      _ = (4 : ℝ≥0∞) / ((3 : ℝ≥0∞) * ((FieldModel.modulus F - 1 : Nat) : ℝ≥0∞)) := by norm_num
  have hConstLe : cConst ≤
      ((3 * R_max + (1 + A_max + R_max) : Nat) : ℝ≥0∞) /
        ((3 : ℝ≥0∞) * ((FieldModel.modulus F - 1 : Nat) : ℝ≥0∞)) := by
    dsimp only [cConst]
    have hR : (R_max : ℝ≥0∞) / ((FieldModel.modulus F - 1 : Nat) : ℝ≥0∞) =
        ((3 * R_max : Nat) : ℝ≥0∞) / ((3 : ℝ≥0∞) * ((FieldModel.modulus F - 1 : Nat) : ℝ≥0∞)) := by
      rw [Nat.cast_mul, Nat.cast_ofNat, ENNReal.mul_div_mul_left _ _ (by norm_num) (by norm_num)]
    rw [hR]
    refine (add_le_add le_rfl (nat_div_two_pow_256_le_div_three h254 h3)).trans_eq ?_
    rw [← ENNReal.add_div]; push_cast; rfl
  calc (Q + 1 : ℝ≥0∞) * (cConst + _)
      ≤ (Q + 1 : ℝ≥0∞) * ((((3 * R_max + (1 + A_max + R_max) : Nat) : ℝ≥0∞) /
            ((3 : ℝ≥0∞) * ((FieldModel.modulus F - 1 : Nat) : ℝ≥0∞))) +
          (4 : ℝ≥0∞) / ((3 : ℝ≥0∞) * ((FieldModel.modulus F - 1 : Nat) : ℝ≥0∞))) :=
        mul_le_mul_of_nonneg_left (add_le_add hConstLe hTailInt) bot_le
    _ = ((3 * R_max + (1 + A_max + R_max) + 4 : Nat) : ℝ≥0∞) * (Q + 1 : ℝ≥0∞) /
          ((3 : ℝ≥0∞) * ((FieldModel.modulus F - 1 : Nat) : ℝ≥0∞)) := by
        rw [← ENNReal.add_div, ← mul_div_assoc, mul_comm (Q + 1 : ℝ≥0∞)]; push_cast; rfl

/-- Integrated 3-case pre-sample bound for a chain-keyed slot (`M = 2 ^ listDupCount, C_mult = 2`,
e.g. `cSlot`, `alphaSlot`, or a single `uSlots j`). -/
lemma sum_chain_threeCase_le {F POut Full Proj Key : Type} [FieldModel F] [Fintype F] [DecidableEq F]
    [DecidableEq Key]
    (modLimbs : Limbs4) (ofCanonical : Limbs4 → F) (fallback : F) (nonZero : Bool)
    (hMod : modLimbs.toNat = FieldModel.modulus F)
    (hof : ∀ l : Limbs4, l.toNat < FieldModel.modulus F → ofCanonical l = (l.toNat : F))
    (hBound : FieldModel.modulus F < 2 ^ 255) (h254 : 2 ^ 254 < FieldModel.modulus F)
    (h3 : 3 * (FieldModel.modulus F - 1) ≤ 2 ^ 256)
    {detProver : OracleComp Sha256ROSpec POut}
    {verif : POut → OracleComp Sha256ROSpec (Option (Full × Proj × List ByteArray))}
    {Q N_max : Nat}
    (hQ : OracleComp.IsTotalQueryBound detProver Q)
    (hQG : OracleComp.IsTotalQueryBound (detProver >>= verif) N_max)
    (hNmax : N_max < 182 * 2 ^ 121)
    (cNum cDen cFP : Nat) (hcDen : 0 < cDen)
    (hSumDup : letI : MeasurableSpace (List Digest32) := ⊤
      (∑ t ∈ Finset.range Q,
        ∫⁻ ω : List Digest32, (2 : ℝ≥0∞) ^ listDupCount (ω.take t) ∂𝒟[sampleList (Ans := Digest32) N_max]) +
      (∫⁻ ω : List Digest32, (2 : ℝ≥0∞) ^ listDupCount ω ∂𝒟[sampleList (Ans := Digest32) N_max]) ≤
        ((cNum : ℝ≥0∞) / (cDen : ℝ≥0∞)) * (Q + 1 : ℝ≥0∞))
    (hFPInt : letI : MeasurableSpace (List Digest32) := ⊤
      (∫⁻ ω : List Digest32, (2 : ℝ≥0∞) ^ listDupCount ω * (fieldPairs modLimbs ofCanonical ω : ℝ≥0∞)
        ∂𝒟[sampleList (Ans := Digest32) N_max]) ≤ (cFP : ℝ≥0∞))
    {slotOf : Stage4View Proj → Option Nat}
    (hUniq : SlotUniqueAfterProver detProver verif slotOf)
    (slotOfKey : Key → Nat)
    (ok : Key → Stage4View Proj → Bool)
    (hOkSlot : ∀ key v, ok key v = true → slotOf v = some (slotOfKey key))
    (hKeyMult : KeyMultiplicityBound (detProver >>= verif) ok slotOfKey (fun pref => 2 ^ listDupCount pref))
    (ancSeedsOf : Key → List Digest32 → Finset Digest32) (A_max : Nat)
    (hCardA : ∀ key pref, (ancSeedsOf key pref).card ≤ A_max)
    (targetOf : Key → List Digest32 → Sha256ROSpec.QueryCache → Finset F) (R_max : Nat)
    (hCardT : ∀ key pref cA, (targetOf key pref cA).card ≤ R_max)
    (hTargetExt : ∀ key pref c1 c2,
      (∀ s ∈ ancSeedsOf key pref, stage4SeedDecided modLimbs true c1 s = true) →
      (∀ q v, c1 q = some v → c2 q = some v) →
      targetOf key pref c2 = targetOf key pref c1)
    (E_run : Key → List Digest32 → Stage4View Proj → Prop)
    (hEventImp : ∀ (ω : List Digest32) (key : Key) (v : Stage4View Proj),
      ω.length = N_max → slotOfKey key < v.2.2.length →
      runView (detProver >>= verif) ω = some v → ok key v = true → E_run key ω v →
      let b := slotOfKey key
      let cFinal := (detEval (fun _ d => d) default ω (detProver >>= verif) ∅ (fun _ => none) #[]).2.1
      (∀ q k' c' b' r',
        runPrefix (ω.take b) (detProver >>= verif) ∅ (fun _ => none) #[] = Sum.inr ⟨q, k', c', b', r'⟩ →
        !isExpandQuery q = true) ∧
      (∀ s ∈ ancSeedsOf key (ω.take b), stage4SeedDecided modLimbs true cFinal s = true) ∧
      stage4SeedDecided modLimbs nonZero cFinal (ω.getD b default) = true ∧
      stage4DecodeSeed modLimbs ofCanonical fallback nonZero cFinal (ω.getD b default) ∈
        targetOf key (ω.take b) cFinal) :
    Pr{let ω ← sampleList (Ans := Digest32) N_max}[
      ∃ (key : Key) (v : Stage4View Proj),
        slotOfKey key < v.2.2.length ∧ runView (detProver >>= verif) ω = some v ∧
        ok key v = true ∧ E_run key ω v] ≤
    ((3 * cNum * R_max + cNum * (1 + A_max + R_max) + cDen * (cFP + 1) : Nat) : ℝ≥0∞) * (Q + 1 : ℝ≥0∞) /
      (((3 * cDen : Nat) : ℝ≥0∞) * ((FieldModel.modulus F - 1 : Nat) : ℝ≥0∞)) := by
  classical
  let : MeasurableSpace (List Digest32) := ⊤
  set progDet := detProver >>= verif
  let N_eff := if nonZero then FieldModel.modulus F - 1 else FieldModel.modulus F
  have hNeffGe : FieldModel.modulus F - 1 ≤ N_eff := by dsimp only [N_eff]; split_ifs <;> omega
  -- Collect the finite set `AllKeys` of all keys that can ever occur on `support (sampleList N_max)`.
  let KeysAt : List Digest32 → Finset Key := fun ω =>
    (Finset.univ : Finset (Fin N_max)).biUnion fun j =>
      if hLen : ω.length = N_max then
        (hKeyMult j.val (ω.take j.val) (List.length_take_of_le (by omega))).choose.filter
          (fun key => slotOfKey key = j.val)
      else ∅
  let AllKeys : Finset Key := (sampleList_finite_support N_max).toFinset.biUnion KeysAt
  have hAllLt : ∀ key ∈ AllKeys, slotOfKey key < N_max := by
    intro key hkey
    rcases Finset.mem_biUnion.mp hkey with ⟨ω, _, hK⟩
    rcases Finset.mem_biUnion.mp hK with ⟨j, _, hJ⟩
    split_ifs at hJ with hLen
    · have hEq := (Finset.mem_filter.mp hJ).2
      rw [hEq]; exact j.isLt
    · simp at hJ
  have hMemAll : ∀ ω ∈ support (sampleList (Ans := Digest32) N_max), ∀ key v,
      slotOfKey key < v.2.2.length → runView progDet ω = some v → ok key v = true → key ∈ AllKeys := by
    intro ω hω key v hlt hr hok
    have hLen : ω.length = N_max := length_of_mem_support_sampleList N_max ω hω
    have hbN : slotOfKey key < N_max := lt_of_lt_of_le hlt (runView_ans_take_eq progDet hQG hLen hr).1
    refine Finset.mem_biUnion.mpr ⟨ω, (Set.Finite.mem_toFinset _).mpr hω, ?_⟩
    refine Finset.mem_biUnion.mpr ⟨⟨slotOfKey key, hbN⟩, Finset.mem_univ _, ?_⟩
    rw [dite_eq_left hLen]
    have hspec := (hKeyMult (slotOfKey key) (ω.take (slotOfKey key)) (List.length_take_of_le (by omega))).choose_spec
    have hEq := List.take_append_drop (slotOfKey key) ω
    refine Finset.mem_filter.mpr ⟨hspec.2 key (ω.drop (slotOfKey key)) v (by rwa [hEq]) hok rfl, rfl⟩
  let W : Key → List Digest32 → ℝ≥0∞ := fun key pref =>
    Pr{let tail ← sampleList (Ans := Digest32) (N_max - slotOfKey key)}[
      ∃ v, slotOfKey key < v.2.2.length ∧ runView progDet (pref ++ tail) = some v ∧
        ok key v = true ∧ E_run key (pref ++ tail) v]
  have hUnion :
      Pr{let ω ← sampleList (Ans := Digest32) N_max}[
        ∃ (key : Key) (v : Stage4View Proj),
          slotOfKey key < v.2.2.length ∧ runView progDet ω = some v ∧ ok key v = true ∧ E_run key ω v] ≤
      ∑ key ∈ AllKeys,
        ∫⁻ ω : List Digest32, W key (ω.take (slotOfKey key)) ∂𝒟[sampleList (Ans := Digest32) N_max] := by
    rw [prEvent_eq_evalDist_of_discrete, ← MeasureTheory.lintegral_indicator_one MeasurableSet.of_discrete]
    have hPt : ∀ ω ∈ support (sampleList (Ans := Digest32) N_max),
        Set.indicator {ω | ∃ (key : Key) (v : Stage4View Proj),
          slotOfKey key < v.2.2.length ∧ runView progDet ω = some v ∧ ok key v = true ∧ E_run key ω v} 1 ω ≤
        ∑ key ∈ AllKeys,
          if ∃ v, slotOfKey key < v.2.2.length ∧ runView progDet ω = some v ∧ ok key v = true ∧ E_run key ω v
          then (1 : ℝ≥0∞) else 0 := by
      intro ω hω
      by_cases hEx : ∃ (key : Key) (v : Stage4View Proj),
          slotOfKey key < v.2.2.length ∧ runView progDet ω = some v ∧ ok key v = true ∧ E_run key ω v
      · rcases hEx with ⟨key, v, hlt, hr, hok, hE⟩
        have hIn := hMemAll ω hω key v hlt hr hok
        have hmem : ω ∈ {ω | ∃ (key : Key) (v : Stage4View Proj),
            slotOfKey key < v.2.2.length ∧ runView progDet ω = some v ∧ ok key v = true ∧ E_run key ω v} :=
          ⟨key, v, hlt, hr, hok, hE⟩
        rw [Set.indicator_of_mem hmem, Pi.one_apply]
        refine le_trans ?_ (Finset.single_le_sum (fun _ _ => bot_le) hIn)
        rw [ite_eq_left ⟨v, hlt, hr, hok, hE⟩]
      · rw [Set.indicator_of_notMem hEx]; exact bot_le
    refine (MeasureTheory.lintegral_mono_ae
      (evalDist.ae_of_forall_mem_support _ _ MeasurableSet.of_discrete hPt)).trans ?_
    rw [MeasureTheory.lintegral_finsetSum _ fun _ _ => Measurable.of_discrete]
    refine Finset.sum_le_sum fun key hkey => ?_
    have hbN := hAllLt key hkey
    have hTakeEq := evalDistEq_sampleList_take (Nat.le_of_lt hbN)
    have hTakeBack : (∫⁻ ω : List Digest32, W key (ω.take (slotOfKey key)) ∂𝒟[sampleList (Ans := Digest32) N_max]) =
        ∫⁻ pref : List Digest32, W key pref ∂𝒟[sampleList (Ans := Digest32) (slotOfKey key)] := by
      rw [← hTakeEq.evalDist_eq, lintegral_evalDist_map_of_discrete]
    rw [hTakeBack, lintegral_sampleList_split (slotOfKey key) (Nat.le_of_lt hbN)]
    refine le_of_eq (MeasureTheory.lintegral_congr_ae (Filter.Eventually.of_forall fun pref => ?_))
    dsimp only [W]
    rw [prEvent_eq_evalDist_of_discrete, ← MeasureTheory.lintegral_indicator_one MeasurableSet.of_discrete]
    refine MeasureTheory.lintegral_congr fun tail => ?_
    by_cases h : ∃ v, slotOfKey key < v.2.2.length ∧ runView progDet (pref ++ tail) = some v ∧
        ok key v = true ∧ E_run key (pref ++ tail) v
    · rw [ite_eq_left h, Set.indicator_of_mem h, Pi.one_apply]
    · rw [ite_eq_right h, Set.indicator_of_notMem h]
  refine hUnion.trans ?_
  rw [← MeasureTheory.lintegral_finsetSum _ fun _ _ => Measurable.of_discrete]
  let cConst : ℝ≥0∞ :=
    (R_max : ℝ≥0∞) / ((FieldModel.modulus F - 1 : Nat) : ℝ≥0∞) +
    ((1 + A_max + R_max : Nat) : ℝ≥0∞) / (2 ^ 256 : ℝ≥0∞)
  have hPtSum : ∀ ω ∈ support (sampleList (Ans := Digest32) N_max),
      (∑ key ∈ AllKeys, W key (ω.take (slotOfKey key))) ≤
      ((∑ t ∈ Finset.range Q, (2 : ℝ≥0∞) ^ listDupCount (ω.take t)) + (2 : ℝ≥0∞) ^ listDupCount ω) * cConst +
      (Q + 1 : ℝ≥0∞) * ((2 : ℝ≥0∞) ^ listDupCount ω *
        ((fieldPairs modLimbs ofCanonical ω : ℝ≥0∞) + w512 (bad512Eval modLimbs ω progDet {}).2) /
          (2 ^ 256 : ℝ≥0∞)) := by
    intro ω hω
    have hLen : ω.length = N_max := length_of_mem_support_sampleList N_max ω hω
    set qp := (detEval (fun _ d => d) default ω detProver ∅ (fun _ => none) #[]).2.2.2.size
    have hqpLe : qp ≤ Q := by
      simpa [qp] using detEval_realized_size_le_of_isTotalQueryBound (fun _ d => d) default ω detProver Q hQ ∅ (fun _ => none) #[]
    let S_act : Finset Key := AllKeys.filter fun key =>
      ∃ tail v, slotOfKey key < v.2.2.length ∧ runView progDet (ω.take (slotOfKey key) ++ tail) = some v ∧
        ok key v = true ∧ E_run key (ω.take (slotOfKey key) ++ tail) v ∧ tail.length = N_max - slotOfKey key
    have hActCard : S_act.card ≤ (∑ t ∈ Finset.range Q, 2 ^ listDupCount (ω.take t)) + 2 ^ listDupCount ω := by
      let Slots : Finset (Fin N_max) := Finset.univ.filter fun j : Fin N_max =>
        ∃ tail v, runView progDet (ω.take j.val ++ tail) = some v ∧ slotOf v = some j.val
      let Slt := Slots.filter fun j : Fin N_max => j.val < qp
      let Sge := Slots.filter fun j : Fin N_max => ¬ j.val < qp
      have hGeC : Sge.card ≤ 1 := by
        refine Finset.card_le_one.mpr fun a ha b hb => ?_
        rcases Finset.mem_filter.mp ha with ⟨haS, haGe⟩
        rcases Finset.mem_filter.mp hb with ⟨hbS, hbGe⟩
        rcases (Finset.mem_filter.mp haS).2 with ⟨t1, v1, hr1, hs1⟩
        rcases (Finset.mem_filter.mp hbS).2 with ⟨t2, v2, hr2, hs2⟩
        exact Fin.ext (hUniq ω a.val b.val t1 t2 v1 v2 (Nat.le_of_not_lt haGe) (Nat.le_of_not_lt hbGe)
          (hLen.symm ▸ a.isLt) (hLen.symm ▸ b.isLt) hr1 hs1 hr2 hs2)
      have hFiber : S_act.card = ∑ j ∈ Slots, (S_act.filter fun key => slotOfKey key = j.val).card := by
        rw [← Finset.card_biUnion]
        · congr 1; ext key
          simp only [Finset.mem_biUnion, Finset.mem_filter, Slots, S_act, Finset.mem_univ, true_and]
          constructor
          · intro ⟨hIn, tail, v, hlt, hr, hok, hE, hTL⟩
            exact ⟨⟨slotOfKey key, hAllLt key hIn⟩, ⟨tail, v, hr, hOkSlot key v hok⟩,
              ⟨hIn, tail, v, hlt, hr, hok, hE, hTL⟩, rfl⟩
          · rintro ⟨_, _, hk, _⟩; exact hk
        · intro a _ b _ hab
          refine Finset.disjoint_left.mpr fun key ha hb => hab (Fin.ext ?_)
          exact ((Finset.mem_filter.mp ha).2).symm.trans (Finset.mem_filter.mp hb).2
      have hEach : ∀ j ∈ Slots, (S_act.filter fun key => slotOfKey key = j.val).card ≤ 2 ^ listDupCount (ω.take j.val) := by
        intro j _
        rcases hKeyMult j.val (ω.take j.val) (List.length_take_of_le (by omega)) with ⟨Sj, hSjC, hSjM⟩
        refine (Finset.card_le_card fun key hkey => ?_).trans hSjC
        rcases Finset.mem_filter.mp hkey with ⟨hkAct, hSl⟩
        rcases (Finset.mem_filter.mp hkAct).2 with ⟨tail, v, _, hr, hok, _, _⟩
        rw [hSl] at hr
        exact hSjM key tail v hr hok hSl
      have hSplit : (∑ j ∈ Slots, 2 ^ listDupCount (ω.take j.val)) =
          (∑ j ∈ Slt, 2 ^ listDupCount (ω.take j.val)) + (∑ j ∈ Sge, 2 ^ listDupCount (ω.take j.val)) :=
        (Finset.sum_filter_add_sum_filter_not Slots (fun j : Fin N_max => j.val < qp) _).symm
      have hSltLe : (∑ j ∈ Slt, 2 ^ listDupCount (ω.take j.val)) ≤ ∑ t ∈ Finset.range Q, 2 ^ listDupCount (ω.take t) := by
        rw [← Finset.sum_image (f := fun t => 2 ^ listDupCount (ω.take t)) (g := Fin.val)
          (fun a _ b _ h => Fin.ext h)]
        refine Finset.sum_le_sum_of_subset fun t ht => ?_
        rcases Finset.mem_image.mp ht with ⟨j, hj, rfl⟩
        exact Finset.mem_range.mpr (lt_of_lt_of_le (Finset.mem_filter.mp hj).2 hqpLe)
      have hSgeLe : (∑ j ∈ Sge, 2 ^ listDupCount (ω.take j.val)) ≤ 2 ^ listDupCount ω := by
        calc _ ≤ ∑ _j ∈ Sge, 2 ^ listDupCount ω := Finset.sum_le_sum fun j _ =>
                Nat.pow_le_pow_right (by norm_num) (listDupCount_take_le ω j.val)
          _ = Sge.card * 2 ^ listDupCount ω := by simp [Finset.sum_const, smul_eq_mul]
          _ ≤ 1 * 2 ^ listDupCount ω := Nat.mul_le_mul_right _ hGeC
          _ = 2 ^ listDupCount ω := Nat.one_mul _
      rw [hFiber]
      exact (Finset.sum_le_sum hEach).trans (hSplit ▸ Nat.add_le_add hSltLe hSgeLe)
    have hActCardUnif : S_act.card ≤ (Q + 1) * 2 ^ listDupCount ω := by
      refine hActCard.trans ?_
      have h1 : (∑ t ∈ Finset.range Q, 2 ^ listDupCount (ω.take t)) ≤ Q * 2 ^ listDupCount ω := by
        calc _ ≤ ∑ _t ∈ Finset.range Q, 2 ^ listDupCount ω := Finset.sum_le_sum fun t _ =>
                Nat.pow_le_pow_right (by norm_num) (listDupCount_take_le ω t)
          _ = Q * 2 ^ listDupCount ω := by simp [Finset.sum_const, smul_eq_mul]
      calc _ ≤ Q * 2 ^ listDupCount ω + 2 ^ listDupCount ω := Nat.add_le_add_right h1 _
        _ = (Q + 1) * 2 ^ listDupCount ω := by ring
    have hZero : ∀ key ∈ AllKeys, key ∉ S_act → W key (ω.take (slotOfKey key)) = 0 := by
      intro key hIn hNot
      dsimp only [W]
      rw [prEvent_eq_zero_iff]
      intro tail htail ⟨v, hlt, hr, hok, hE⟩
      have hTLen : tail.length = N_max - slotOfKey key := length_of_mem_support_sampleList _ tail htail
      exact hNot (Finset.mem_filter.mpr ⟨hIn, tail, v, hlt, hr, hok, hE, hTLen⟩)
    have hEqAct : (∑ key ∈ AllKeys, W key (ω.take (slotOfKey key))) =
        ∑ key ∈ S_act, W key (ω.take (slotOfKey key)) := by
      symm; exact Finset.sum_subset (Finset.filter_subset _ _) hZero
    rw [hEqAct]
    have hEachW : ∀ key ∈ S_act, W key (ω.take (slotOfKey key)) ≤
        cConst + ((fieldPairs modLimbs ofCanonical ω : ℝ≥0∞) +
          w512 (bad512Eval modLimbs ω progDet {}).2) / (2 ^ 256 : ℝ≥0∞) := by
      intro key hkey
      rcases Finset.mem_filter.mp hkey with ⟨hIn, tail0, v0, hlt0, hr0, hok0, hE0, hTLen0⟩
      have hbN := hAllLt key hIn
      set b := slotOfKey key
      set pref := ω.take b
      have hPrefLen : pref.length = b := List.length_take_of_le (by omega)
      have hLen0 : (pref ++ tail0).length = N_max := by rw [List.length_append, hPrefLen, hTLen0]; omega
      obtain ⟨q_b, k_b, cPre0, bPre0, rPre0, hrun⟩ :=
        runPrefix_isInr_of_lt_ans_length progDet pref tail0 v0 hr0 (by omega)
      have hNotExp : !isExpandQuery q_b = true := by
        have hImp0 := hEventImp (pref ++ tail0) key v0 hLen0 hlt0 hr0 hok0 hE0
        have hTake0 : (pref ++ tail0).take b = pref := List.take_left' hPrefLen
        exact hImp0.1 q_b k_b cPre0 bPre0 rPre0 (hTake0.symm ▸ hrun)
      have hmatch := runPrefixBad512_matches_runPrefix modLimbs pref progDet {} (fun _ => none)
      cases hrpB : runPrefixBad512 modLimbs pref progDet {} with
      | inl _ => rw [hrun, hrpB] at hmatch; exact False.elim hmatch
      | inr pB =>
          rcases pB with ⟨qB, kB, stPre0⟩
          rw [hrun, hrpB] at hmatch
          rcases hmatch with ⟨rfl, rfl, _, _⟩
          have hWLe : W key pref ≤
              Pr{let tail ← sampleList (Ans := Digest32) (N_max - pref.length)}[
                let cFinal := (detEval (fun _ d => d) default (pref ++ tail) progDet ∅ (fun _ => none) #[]).2.1
                let d_b := (pref ++ tail).getD pref.length default
                (∀ s ∈ ancSeedsOf key pref, stage4SeedDecided modLimbs true cFinal s = true) ∧
                  stage4SeedDecided modLimbs nonZero cFinal d_b = true ∧
                  stage4DecodeSeed modLimbs ofCanonical fallback nonZero cFinal d_b ∈ targetOf key pref cFinal] := by
            dsimp only [W]
            rw [hPrefLen]
            refine prEvent_mono_support _ fun tail htail ⟨v, hlt, hr, hok, hE⟩ => ?_
            have hTLen : tail.length = N_max - b := length_of_mem_support_sampleList _ tail htail
            have hLenT : (pref ++ tail).length = N_max := by rw [List.length_append, hPrefLen, hTLen]; omega
            have hTakeT : (pref ++ tail).take b = pref := List.take_left' hPrefLen
            have hI := hEventImp (pref ++ tail) key v hLenT hlt hr hok hE
            dsimp only at hI
            rw [hTakeT] at hI
            exact ⟨hI.2.1, hI.2.2.1, hI.2.2.2⟩
          refine hWLe.trans ?_
          have hTwo := prEvent_detEval_cache_twoStage_le modLimbs ofCanonical fallback nonZero
            hMod hof hBound h254 progDet hQG pref q_b k_b cPre0 bPre0 rPre0 hrun hNotExp
            stPre0 hrpB (ancSeedsOf key pref) (targetOf key pref) R_max
            (hCardT key pref) (hTargetExt key pref)
          refine hTwo.trans ?_
          have hFroLe : ((frozenSet stPre0).card : ℝ≥0∞) ≤ w512 (bad512Eval modLimbs ω progDet {}).2 := by
            have hSub : frozenSet stPre0 ⊆ frozenSet (bad512Eval modLimbs ω progDet {}).2 := by
              have hEqB := bad512Eval_eq_runPrefixBad512 modLimbs pref (ω.drop b) progDet {} (Nat.zero_le _)
              rw [hrpB, List.take_append_drop] at hEqB
              rw [hEqB.2.2]
              exact frozenSet_subset_bad512Eval modLimbs ω _ stPre0
            exact (Nat.cast_le.mpr (Finset.card_le_card hSub)).trans (frozenSet_card_le_w512 _)
          have hFPLe : fieldPairs modLimbs ofCanonical pref ≤ fieldPairs modLimbs ofCanonical ω :=
            fieldPairs_take_le modLimbs ofCanonical ω b
          have hAncLe : (ancSeedsOf key pref).card ≤ A_max := hCardA key pref
          calc (R_max : ℝ≥0∞) / (N_eff : ℝ≥0∞) + (1 / 2 : ℝ≥0∞) ^ 512 +
                (((ancSeedsOf key pref).card + R_max + fieldPairs modLimbs ofCanonical pref +
                  (frozenSet stPre0).card : Nat) : ℝ≥0∞) / (2 ^ 256 : ℝ≥0∞)
              ≤ (R_max : ℝ≥0∞) / ((FieldModel.modulus F - 1 : Nat) : ℝ≥0∞) +
                (1 : ℝ≥0∞) / (2 ^ 256 : ℝ≥0∞) +
                (((A_max + R_max : Nat) : ℝ≥0∞) + (fieldPairs modLimbs ofCanonical ω : ℝ≥0∞) +
                  w512 (bad512Eval modLimbs ω progDet {}).2) / (2 ^ 256 : ℝ≥0∞) := by
                  refine add_le_add (add_le_add ?_ half_pow_512_le_one_div_two_pow_256) ?_
                  · gcongr
                  · gcongr
                    push_cast
                    refine add_le_add (add_le_add (add_le_add ?_ le_rfl) ?_) hFroLe
                    · exact_mod_cast hAncLe
                    · exact_mod_cast hFPLe
            _ = cConst + ((fieldPairs modLimbs ofCanonical ω : ℝ≥0∞) +
                  w512 (bad512Eval modLimbs ω progDet {}).2) / (2 ^ 256 : ℝ≥0∞) := by
                  dsimp only [cConst]
                  simp only [Nat.cast_add, Nat.cast_one, ENNReal.add_div]
                  ring
    calc ∑ key ∈ S_act, W key (ω.take (slotOfKey key))
        ≤ ∑ _key ∈ S_act, (cConst + ((fieldPairs modLimbs ofCanonical ω : ℝ≥0∞) +
            w512 (bad512Eval modLimbs ω progDet {}).2) / (2 ^ 256 : ℝ≥0∞)) := Finset.sum_le_sum hEachW
      _ = (S_act.card : ℝ≥0∞) * cConst +
          (S_act.card : ℝ≥0∞) * (((fieldPairs modLimbs ofCanonical ω : ℝ≥0∞) +
            w512 (bad512Eval modLimbs ω progDet {}).2) / (2 ^ 256 : ℝ≥0∞)) := by
          simp [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ((∑ t ∈ Finset.range Q, (2 : ℝ≥0∞) ^ listDupCount (ω.take t)) + (2 : ℝ≥0∞) ^ listDupCount ω) * cConst +
          ((Q + 1 : ℝ≥0∞) * (2 : ℝ≥0∞) ^ listDupCount ω) *
            (((fieldPairs modLimbs ofCanonical ω : ℝ≥0∞) +
              w512 (bad512Eval modLimbs ω progDet {}).2) / (2 ^ 256 : ℝ≥0∞)) := by
          refine add_le_add ?_ ?_
          · gcongr; exact_mod_cast hActCard
          · gcongr; exact_mod_cast hActCardUnif
      _ = _ := by rw [mul_assoc, mul_div_assoc]
  refine (MeasureTheory.lintegral_mono_ae
    (evalDist.ae_of_forall_mem_support _ _ MeasurableSet.of_discrete hPtSum)).trans ?_
  rw [MeasureTheory.lintegral_add_left Measurable.of_discrete,
    MeasureTheory.lintegral_mul_const _ Measurable.of_discrete,
    MeasureTheory.lintegral_add_left Measurable.of_discrete,
    MeasureTheory.lintegral_finsetSum _ fun _ _ => Measurable.of_discrete,
    MeasureTheory.lintegral_const_mul _ Measurable.of_discrete]
  have hcDenNe0 : (cDen : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr hcDen.ne'
  have hcDenTop : (cDen : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top _
  have hDenEq : (cDen : ℝ≥0∞) * ((3 : ℝ≥0∞) * ((FieldModel.modulus F - 1 : Nat) : ℝ≥0∞)) =
      ((3 * cDen : Nat) : ℝ≥0∞) * ((FieldModel.modulus F - 1 : Nat) : ℝ≥0∞) := by
    push_cast; ring
  have hConstLe : cConst ≤
      ((3 * R_max + (1 + A_max + R_max) : Nat) : ℝ≥0∞) /
        ((3 : ℝ≥0∞) * ((FieldModel.modulus F - 1 : Nat) : ℝ≥0∞)) := by
    dsimp only [cConst]
    have hR : (R_max : ℝ≥0∞) / ((FieldModel.modulus F - 1 : Nat) : ℝ≥0∞) =
        ((3 * R_max : Nat) : ℝ≥0∞) / ((3 : ℝ≥0∞) * ((FieldModel.modulus F - 1 : Nat) : ℝ≥0∞)) := by
      rw [Nat.cast_mul, Nat.cast_ofNat, ENNReal.mul_div_mul_left _ _ (by norm_num) (by norm_num)]
    rw [hR]
    refine (add_le_add le_rfl (nat_div_two_pow_256_le_div_three h254 h3)).trans_eq ?_
    rw [← ENNReal.add_div]; push_cast; rfl
  have hPart1 :
      ((∑ t ∈ Finset.range Q, ∫⁻ ω : List Digest32, (2 : ℝ≥0∞) ^ listDupCount (ω.take t) ∂𝒟[sampleList N_max]) +
        ∫⁻ ω : List Digest32, (2 : ℝ≥0∞) ^ listDupCount ω ∂𝒟[sampleList N_max]) * cConst ≤
      ((3 * cNum * R_max + cNum * (1 + A_max + R_max) : Nat) : ℝ≥0∞) * (Q + 1 : ℝ≥0∞) /
        (((3 * cDen : Nat) : ℝ≥0∞) * ((FieldModel.modulus F - 1 : Nat) : ℝ≥0∞)) := by
    calc _ ≤ (((cNum : ℝ≥0∞) / (cDen : ℝ≥0∞)) * (Q + 1 : ℝ≥0∞)) *
            (((3 * R_max + (1 + A_max + R_max) : Nat) : ℝ≥0∞) /
              ((3 : ℝ≥0∞) * ((FieldModel.modulus F - 1 : Nat) : ℝ≥0∞))) :=
          mul_le_mul' hSumDup hConstLe
      _ = ((cNum : ℝ≥0∞) * ((3 * R_max + (1 + A_max + R_max) : Nat) : ℝ≥0∞) * (Q + 1 : ℝ≥0∞)) /
            ((cDen : ℝ≥0∞) * ((3 : ℝ≥0∞) * ((FieldModel.modulus F - 1 : Nat) : ℝ≥0∞))) := by
          simp only [div_eq_mul_inv, ENNReal.mul_inv (Or.inl hcDenNe0) (Or.inl hcDenTop)]; ring
      _ = _ := by rw [hDenEq]; congr 1; push_cast; ring
  have hPart2 :
      (Q + 1 : ℝ≥0∞) *
        (∫⁻ ω : List Digest32, (2 : ℝ≥0∞) ^ listDupCount ω *
          ((fieldPairs modLimbs ofCanonical ω : ℝ≥0∞) + w512 (bad512Eval modLimbs ω progDet {}).2) /
          (2 ^ 256 : ℝ≥0∞) ∂𝒟[sampleList N_max]) ≤
      ((cDen * (cFP + 1) : Nat) : ℝ≥0∞) * (Q + 1 : ℝ≥0∞) /
        (((3 * cDen : Nat) : ℝ≥0∞) * ((FieldModel.modulus F - 1 : Nat) : ℝ≥0∞)) := by
    have hInt :
        (∫⁻ ω : List Digest32, (2 : ℝ≥0∞) ^ listDupCount ω *
          ((fieldPairs modLimbs ofCanonical ω : ℝ≥0∞) + w512 (bad512Eval modLimbs ω progDet {}).2) /
          (2 ^ 256 : ℝ≥0∞) ∂𝒟[sampleList N_max]) ≤
        ((cDen * (cFP + 1) : Nat) : ℝ≥0∞) /
          (((3 * cDen : Nat) : ℝ≥0∞) * ((FieldModel.modulus F - 1 : Nat) : ℝ≥0∞)) := by
      have hSplit : ∀ ω : List Digest32,
          (2 : ℝ≥0∞) ^ listDupCount ω *
            ((fieldPairs modLimbs ofCanonical ω : ℝ≥0∞) + w512 (bad512Eval modLimbs ω progDet {}).2) /
            (2 ^ 256 : ℝ≥0∞) =
          ((2 : ℝ≥0∞) ^ listDupCount ω * (fieldPairs modLimbs ofCanonical ω : ℝ≥0∞)) * (2 ^ 256 : ℝ≥0∞)⁻¹ +
          ((2 : ℝ≥0∞) ^ listDupCount ω * w512 (bad512Eval modLimbs ω progDet {}).2) * (2 ^ 256 : ℝ≥0∞)⁻¹ := fun ω => by
        rw [mul_add, ENNReal.add_div, div_eq_mul_inv, div_eq_mul_inv]
      simp_rw [hSplit]
      rw [MeasureTheory.lintegral_add_left Measurable.of_discrete,
        MeasureTheory.lintegral_mul_const _ Measurable.of_discrete,
        MeasureTheory.lintegral_mul_const _ Measurable.of_discrete]
      have hW5 := lintegral_two_pow_listDupCount_mul_w512_le modLimbs (FieldModel.modulus F) hMod hBound h254 progDet hQG hNmax
      calc _ ≤ (cFP : ℝ≥0∞) * (2 ^ 256 : ℝ≥0∞)⁻¹ + 1 * (2 ^ 256 : ℝ≥0∞)⁻¹ := by gcongr
        _ = ((cFP + 1 : Nat) : ℝ≥0∞) / (2 ^ 256 : ℝ≥0∞) := by rw [div_eq_mul_inv]; push_cast; ring
        _ ≤ ((cFP + 1 : Nat) : ℝ≥0∞) / ((3 : ℝ≥0∞) * ((FieldModel.modulus F - 1 : Nat) : ℝ≥0∞)) :=
            nat_div_two_pow_256_le_div_three h254 h3
        _ = ((cDen * (cFP + 1) : Nat) : ℝ≥0∞) /
              (((3 * cDen : Nat) : ℝ≥0∞) * ((FieldModel.modulus F - 1 : Nat) : ℝ≥0∞)) := by
            rw [← hDenEq, Nat.cast_mul, ENNReal.mul_div_mul_left _ _ hcDenNe0 hcDenTop]
    calc _ ≤ (Q + 1 : ℝ≥0∞) * (((cDen * (cFP + 1) : Nat) : ℝ≥0∞) /
            (((3 * cDen : Nat) : ℝ≥0∞) * ((FieldModel.modulus F - 1 : Nat) : ℝ≥0∞))) :=
          mul_le_mul_of_nonneg_left hInt bot_le
      _ = ((cDen * (cFP + 1) : Nat) : ℝ≥0∞) * (Q + 1 : ℝ≥0∞) /
            (((3 * cDen : Nat) : ℝ≥0∞) * ((FieldModel.modulus F - 1 : Nat) : ℝ≥0∞)) := by
          rw [← mul_div_assoc, mul_comm (Q + 1 : ℝ≥0∞)]
  refine (add_le_add hPart1 hPart2).trans_eq ?_
  rw [← ENNReal.add_div, ← add_mul]; push_cast; rfl

/-- Integrated 3-case pre-sample bound for the SUM over all `r : Fin k` of `u`-round chain events
(`AllChainsU`), exploiting disjointness by `ch.length = r.val + 2` so prover slots (`b < qp`, bounded
globally via `hKeyAllU`) and verifier slots (`qp ≤ b`, bounded per `r : Fin k` via `hUniqU r`) are
shared across all `r : Fin k` without a factor-of-`k` loss on prover slots. -/
lemma sum_allU_disjoint_threeCase_le {F POut Full Proj : Type} [FieldModel F] [Fintype F] [DecidableEq F]
    {k : Nat}
    (modLimbs : Limbs4) (ofCanonical : Limbs4 → F) (fallback : F) (nonZero : Bool)
    (hMod : modLimbs.toNat = FieldModel.modulus F)
    (hof : ∀ l : Limbs4, l.toNat < FieldModel.modulus F → ofCanonical l = (l.toNat : F))
    (hBound : FieldModel.modulus F < 2 ^ 255) (h254 : 2 ^ 254 < FieldModel.modulus F)
    (h3 : 3 * (FieldModel.modulus F - 1) ≤ 2 ^ 256)
    {detProver : OracleComp Sha256ROSpec POut}
    {verif : POut → OracleComp Sha256ROSpec (Option (Full × Proj × List ByteArray))}
    (decode : Stage4View Proj → Option (DecodedStage4 F k))
    {Q N_max : Nat}
    (hQ : OracleComp.IsTotalQueryBound detProver Q)
    (hQG : OracleComp.IsTotalQueryBound (detProver >>= verif) N_max)
    (hQle : Q ≤ N_max) (hNmax : N_max < 182 * 2 ^ 121)
    (cNum cEnd cDen cFP : Nat) (hcDen : 0 < cDen)
    (hRangeDup : letI : MeasurableSpace (List Digest32) := ⊤
      (∑ t ∈ Finset.range Q,
        ∫⁻ ω : List Digest32, (2 : ℝ≥0∞) ^ listDupCount (ω.take t) ∂𝒟[sampleList (Ans := Digest32) N_max]) ≤
        ((cNum : ℝ≥0∞) / (cDen : ℝ≥0∞)) * (Q : ℝ≥0∞))
    (hEndDup : letI : MeasurableSpace (List Digest32) := ⊤
      (∫⁻ ω : List Digest32, (2 : ℝ≥0∞) ^ listDupCount ω ∂𝒟[sampleList (Ans := Digest32) N_max]) ≤
        (cEnd : ℝ≥0∞) / (cDen : ℝ≥0∞))
    (hFPInt : letI : MeasurableSpace (List Digest32) := ⊤
      (∫⁻ ω : List Digest32, (2 : ℝ≥0∞) ^ listDupCount ω * (fieldPairs modLimbs ofCanonical ω : ℝ≥0∞)
        ∂𝒟[sampleList (Ans := Digest32) N_max]) ≤ (cFP : ℝ≥0∞))
    (hUniqU : ∀ r : Fin k, SlotUniqueAfterProver detProver verif (stage4SlotU decode r))
    (hKeyAllU : KeyMultiplicityBound (detProver >>= verif)
      (fun ch v =>
        if h : 2 ≤ ch.length ∧ ch.length - 2 < k then
          stage4OkU decode ⟨ch.length - 2, h.2⟩ (ch.getLastD 0) ch v
        else false)
      (fun ch => ch.getLastD 0) (fun pref => 2 ^ listDupCount pref))
    (ancSeedsOf : List Nat → List Digest32 → Finset Digest32) (A_max : Nat)
    (hCardA : ∀ ch pref, (ancSeedsOf ch pref).card ≤ A_max)
    (targetOf : List Nat → List Digest32 → Sha256ROSpec.QueryCache → Finset F)
    (R_prover R_verif : Nat)
    (hCardProver : ∀ ch pref cA, (targetOf ch pref cA).card ≤ R_prover)
    (hCardVerif : ∀ (ω : List Digest32) (ch : List Nat) (r : Fin k) (tail : List Digest32) (v : Stage4View Proj),
      ω.length = N_max → ch.length = r.val + 2 → ch.getLastD 0 < N_max →
      (detEval (fun _ d => d) default ω detProver ∅ (fun _ => none) #[]).2.2.2.size ≤ ch.getLastD 0 →
      runView (detProver >>= verif) (ω.take (ch.getLastD 0) ++ tail) = some v →
      stage4OkU decode r (ch.getLastD 0) ch v = true →
      ∀ cA, (targetOf ch (ω.take (ch.getLastD 0)) cA).card ≤ R_verif)
    (hTargetExt : ∀ ch pref c1 c2,
      (∀ s ∈ ancSeedsOf ch pref, stage4SeedDecided modLimbs true c1 s = true) →
      (∀ q v, c1 q = some v → c2 q = some v) →
      targetOf ch pref c2 = targetOf ch pref c1)
    (E_run : Fin k → List Nat → List Digest32 → Stage4View Proj → Prop)
    (hEventImp : ∀ (ω : List Digest32) (r : Fin k) (ch : List Nat) (v : Stage4View Proj),
      ω.length = N_max → ch.getLastD 0 < v.2.2.length →
      runView (detProver >>= verif) ω = some v →
      stage4OkU decode r (ch.getLastD 0) ch v = true → E_run r ch ω v →
      let b := ch.getLastD 0
      let cFinal := (detEval (fun _ d => d) default ω (detProver >>= verif) ∅ (fun _ => none) #[]).2.1
      ch.length = r.val + 2 ∧
      (∀ q k' c' b' r',
        runPrefix (ω.take b) (detProver >>= verif) ∅ (fun _ => none) #[] = Sum.inr ⟨q, k', c', b', r'⟩ →
        !isExpandQuery q = true) ∧
      (∀ s ∈ ancSeedsOf ch (ω.take b), stage4SeedDecided modLimbs true cFinal s = true) ∧
      stage4SeedDecided modLimbs nonZero cFinal (ω.getD b default) = true ∧
      stage4DecodeSeed modLimbs ofCanonical fallback nonZero cFinal (ω.getD b default) ∈
        targetOf ch (ω.take b) cFinal) :
    (∑ r : Fin k,
      Pr{let ω ← sampleList (Ans := Digest32) N_max}[
        ∃ (ch : List Nat) (v : Stage4View Proj),
          ch.getLastD 0 < v.2.2.length ∧ runView (detProver >>= verif) ω = some v ∧
          stage4OkU decode r (ch.getLastD 0) ch v = true ∧ E_run r ch ω v]) ≤
    (((3 * cNum * R_prover + cNum * (1 + A_max + R_prover) + cDen * (cFP + 1)) * Q +
      (3 * cEnd * R_verif + cEnd * (1 + A_max + R_verif) + cDen * (cFP + 1)) * k : Nat) : ℝ≥0∞) /
      (((3 * cDen : Nat) : ℝ≥0∞) * ((FieldModel.modulus F - 1 : Nat) : ℝ≥0∞)) := by
  classical
  let : MeasurableSpace (List Digest32) := ⊤
  set progDet := detProver >>= verif
  let N_eff := if nonZero then FieldModel.modulus F - 1 else FieldModel.modulus F
  have hNeffGe : FieldModel.modulus F - 1 ≤ N_eff := by dsimp only [N_eff]; split_ifs <;> omega
  let okAllU : List Nat → Stage4View Proj → Bool := fun ch v =>
    if h : 2 ≤ ch.length ∧ ch.length - 2 < k then
      stage4OkU decode ⟨ch.length - 2, h.2⟩ (ch.getLastD 0) ch v
    else false
  let KeysAt : List Digest32 → Finset (List Nat) := fun ω =>
    (Finset.univ : Finset (Fin N_max)).biUnion fun j =>
      if hLen : ω.length = N_max then
        (hKeyAllU j.val (ω.take j.val) (List.length_take_of_le (by omega))).choose.filter
          (fun ch => ch.getLastD 0 = j.val)
      else ∅
  let AllKeys : Finset (List Nat) := (sampleList_finite_support N_max).toFinset.biUnion KeysAt
  have hAllLt : ∀ ch ∈ AllKeys, ch.getLastD 0 < N_max := by
    intro ch hch
    rcases Finset.mem_biUnion.mp hch with ⟨ω, _, hK⟩
    rcases Finset.mem_biUnion.mp hK with ⟨j, _, hJ⟩
    split_ifs at hJ with hLen
    · rw [(Finset.mem_filter.mp hJ).2]; exact j.isLt
    · simp at hJ
  have hMemAll : ∀ ω ∈ support (sampleList (Ans := Digest32) N_max), ∀ (r : Fin k) ch v,
      ch.getLastD 0 < v.2.2.length → ch.length = r.val + 2 →
      runView progDet ω = some v → stage4OkU decode r (ch.getLastD 0) ch v = true → ch ∈ AllKeys := by
    intro ω hω r ch v hlt hcl hr hok
    have hLen : ω.length = N_max := length_of_mem_support_sampleList N_max ω hω
    have hbN : ch.getLastD 0 < N_max := lt_of_lt_of_le hlt (runView_ans_take_eq progDet hQG hLen hr).1
    refine Finset.mem_biUnion.mpr ⟨ω, (Set.Finite.mem_toFinset _).mpr hω, ?_⟩
    refine Finset.mem_biUnion.mpr ⟨⟨ch.getLastD 0, hbN⟩, Finset.mem_univ _, ?_⟩
    rw [dite_eq_left hLen]
    have hspec := (hKeyAllU (ch.getLastD 0) (ω.take (ch.getLastD 0)) (List.length_take_of_le (by omega))).choose_spec
    have hokAll : okAllU ch v = true := by
      dsimp only [okAllU]
      have hcond : 2 ≤ ch.length ∧ ch.length - 2 < k := ⟨by omega, by omega⟩
      rw [dite_eq_left hcond]
      have hfin : (⟨ch.length - 2, hcond.2⟩ : Fin k) = r := Fin.ext (by dsimp only; omega)
      rwa [hfin]
    refine Finset.mem_filter.mpr ⟨hspec.2 ch (ω.drop (ch.getLastD 0)) v
      (by rwa [List.take_append_drop]) hokAll rfl, rfl⟩
  let W : List Nat → List Digest32 → ℝ≥0∞ := fun ch pref =>
    Pr{let tail ← sampleList (Ans := Digest32) (N_max - ch.getLastD 0)}[
      ∃ (r : Fin k) (v : Stage4View Proj),
        ch.getLastD 0 < v.2.2.length ∧ runView progDet (pref ++ tail) = some v ∧
        stage4OkU decode r (ch.getLastD 0) ch v = true ∧ E_run r ch (pref ++ tail) v]
  have hUnion :
      (∑ r : Fin k,
        Pr{let ω ← sampleList (Ans := Digest32) N_max}[
          ∃ (ch : List Nat) (v : Stage4View Proj),
            ch.getLastD 0 < v.2.2.length ∧ runView progDet ω = some v ∧
            stage4OkU decode r (ch.getLastD 0) ch v = true ∧ E_run r ch ω v]) ≤
      ∑ ch ∈ AllKeys,
        ∫⁻ ω : List Digest32, W ch (ω.take (ch.getLastD 0)) ∂𝒟[sampleList (Ans := Digest32) N_max] := by
    have hPerR : ∀ r : Fin k,
        Pr{let ω ← sampleList (Ans := Digest32) N_max}[
          ∃ (ch : List Nat) (v : Stage4View Proj),
            ch.getLastD 0 < v.2.2.length ∧ runView progDet ω = some v ∧
            stage4OkU decode r (ch.getLastD 0) ch v = true ∧ E_run r ch ω v] ≤
        ∑ ch ∈ AllKeys.filter (fun ch => ch.length = r.val + 2),
          ∫⁻ ω : List Digest32, W ch (ω.take (ch.getLastD 0)) ∂𝒟[sampleList (Ans := Digest32) N_max] := by
      intro r
      rw [prEvent_eq_evalDist_of_discrete, ← MeasureTheory.lintegral_indicator_one MeasurableSet.of_discrete]
      have hPt : ∀ ω ∈ support (sampleList (Ans := Digest32) N_max),
          Set.indicator {ω | ∃ (ch : List Nat) (v : Stage4View Proj),
            ch.getLastD 0 < v.2.2.length ∧ runView progDet ω = some v ∧
            stage4OkU decode r (ch.getLastD 0) ch v = true ∧ E_run r ch ω v} 1 ω ≤
          ∑ ch ∈ AllKeys.filter (fun ch => ch.length = r.val + 2),
            if ∃ (r' : Fin k) (v : Stage4View Proj),
              ch.getLastD 0 < v.2.2.length ∧ runView progDet ω = some v ∧
              stage4OkU decode r' (ch.getLastD 0) ch v = true ∧ E_run r' ch ω v
            then (1 : ℝ≥0∞) else 0 := by
        intro ω hω
        have hLen : ω.length = N_max := length_of_mem_support_sampleList N_max ω hω
        by_cases hEx : ∃ (ch : List Nat) (v : Stage4View Proj),
            ch.getLastD 0 < v.2.2.length ∧ runView progDet ω = some v ∧
            stage4OkU decode r (ch.getLastD 0) ch v = true ∧ E_run r ch ω v
        · rcases hEx with ⟨ch, v, hlt, hr, hok, hE⟩
          have hcl := (hEventImp ω r ch v hLen hlt hr hok hE).1
          have hIn : ch ∈ AllKeys.filter (fun ch => ch.length = r.val + 2) :=
            Finset.mem_filter.mpr ⟨hMemAll ω hω r ch v hlt hcl hr hok, hcl⟩
          have hmem : ω ∈ {ω | ∃ (ch : List Nat) (v : Stage4View Proj),
              ch.getLastD 0 < v.2.2.length ∧ runView progDet ω = some v ∧
              stage4OkU decode r (ch.getLastD 0) ch v = true ∧ E_run r ch ω v} :=
            ⟨ch, v, hlt, hr, hok, hE⟩
          rw [Set.indicator_of_mem hmem, Pi.one_apply]
          refine le_trans ?_ (Finset.single_le_sum (fun _ _ => bot_le) hIn)
          rw [ite_eq_left ⟨r, v, hlt, hr, hok, hE⟩]
        · rw [Set.indicator_of_notMem hEx]; exact bot_le
      refine (MeasureTheory.lintegral_mono_ae
        (evalDist.ae_of_forall_mem_support _ _ MeasurableSet.of_discrete hPt)).trans ?_
      rw [MeasureTheory.lintegral_finsetSum _ fun _ _ => Measurable.of_discrete]
      refine Finset.sum_le_sum fun ch hch => ?_
      have hbN := hAllLt ch (Finset.mem_filter.mp hch).1
      have hTakeEq := evalDistEq_sampleList_take (Nat.le_of_lt hbN)
      have hTakeBack : (∫⁻ ω : List Digest32, W ch (ω.take (ch.getLastD 0)) ∂𝒟[sampleList (Ans := Digest32) N_max]) =
          ∫⁻ pref : List Digest32, W ch pref ∂𝒟[sampleList (Ans := Digest32) (ch.getLastD 0)] := by
        rw [← hTakeEq.evalDist_eq, lintegral_evalDist_map_of_discrete]
      rw [hTakeBack, lintegral_sampleList_split (ch.getLastD 0) (Nat.le_of_lt hbN)]
      refine le_of_eq (MeasureTheory.lintegral_congr_ae (Filter.Eventually.of_forall fun pref => ?_))
      dsimp only [W]
      rw [prEvent_eq_evalDist_of_discrete, ← MeasureTheory.lintegral_indicator_one MeasurableSet.of_discrete]
      refine MeasureTheory.lintegral_congr fun tail => ?_
      by_cases h : ∃ (r' : Fin k) (v : Stage4View Proj),
          ch.getLastD 0 < v.2.2.length ∧ runView progDet (pref ++ tail) = some v ∧
          stage4OkU decode r' (ch.getLastD 0) ch v = true ∧ E_run r' ch (pref ++ tail) v <;>
        simp [Set.indicator]
    refine (Finset.sum_le_sum fun r _ => hPerR r).trans ?_
    rw [← Finset.sum_biUnion]
    · exact Finset.sum_le_sum_of_subset (by
        intro ch hch
        rcases Finset.mem_biUnion.mp hch with ⟨_, _, hF⟩
        exact (Finset.mem_filter.mp hF).1)
    · intro r1 _ r2 _ hne
      refine Finset.disjoint_left.mpr fun ch h1 h2 => hne (Fin.ext ?_)
      have he1 := (Finset.mem_filter.mp h1).2
      have he2 := (Finset.mem_filter.mp h2).2
      omega
  refine hUnion.trans ?_
  rw [← MeasureTheory.lintegral_finsetSum _ fun _ _ => Measurable.of_discrete]
  let cProv : ℝ≥0∞ :=
    (R_prover : ℝ≥0∞) / ((FieldModel.modulus F - 1 : Nat) : ℝ≥0∞) +
    ((1 + A_max + R_prover : Nat) : ℝ≥0∞) / (2 ^ 256 : ℝ≥0∞)
  let cVer : ℝ≥0∞ :=
    (R_verif : ℝ≥0∞) / ((FieldModel.modulus F - 1 : Nat) : ℝ≥0∞) +
    ((1 + A_max + R_verif : Nat) : ℝ≥0∞) / (2 ^ 256 : ℝ≥0∞)
  have hPtSum : ∀ ω ∈ support (sampleList (Ans := Digest32) N_max),
      (∑ ch ∈ AllKeys, W ch (ω.take (ch.getLastD 0))) ≤
      (∑ t ∈ Finset.range Q, (2 : ℝ≥0∞) ^ listDupCount (ω.take t)) * cProv +
      ((k : ℝ≥0∞) * (2 : ℝ≥0∞) ^ listDupCount ω) * cVer +
      ((Q : ℝ≥0∞) + (k : ℝ≥0∞)) * ((2 : ℝ≥0∞) ^ listDupCount ω *
        ((fieldPairs modLimbs ofCanonical ω : ℝ≥0∞) + w512 (bad512Eval modLimbs ω progDet {}).2) /
          (2 ^ 256 : ℝ≥0∞)) := by
    intro ω hω
    have hLen : ω.length = N_max := length_of_mem_support_sampleList N_max ω hω
    set qp := (detEval (fun _ d => d) default ω detProver ∅ (fun _ => none) #[]).2.2.2.size
    have hqpLe : qp ≤ Q := by
      simpa [qp] using detEval_realized_size_le_of_isTotalQueryBound (fun _ d => d) default ω detProver Q hQ ∅ (fun _ => none) #[]
    let S_act : Finset (List Nat) := AllKeys.filter fun ch =>
      ∃ (r : Fin k), ∃ tail v, ch.getLastD 0 < v.2.2.length ∧
        runView progDet (ω.take (ch.getLastD 0) ++ tail) = some v ∧
        stage4OkU decode r (ch.getLastD 0) ch v = true ∧ E_run r ch (ω.take (ch.getLastD 0) ++ tail) v ∧
        tail.length = N_max - ch.getLastD 0
    let S_prov := S_act.filter fun ch => ch.getLastD 0 < qp
    let S_ver := S_act.filter fun ch => ¬ ch.getLastD 0 < qp
    have hProvCard : S_prov.card ≤ ∑ t ∈ Finset.range Q, 2 ^ listDupCount (ω.take t) := by
      have hFib : S_prov.card = ∑ t ∈ Finset.range Q, (S_prov.filter fun ch => ch.getLastD 0 = t).card := by
        rw [← Finset.card_biUnion]
        · congr 1; ext ch
          simp only [Finset.mem_biUnion, Finset.mem_range, Finset.mem_filter]
          constructor
          · intro hP
            have hlt : ch.getLastD 0 < qp := (Finset.mem_filter.mp hP).2
            exact ⟨ch.getLastD 0, lt_of_lt_of_le hlt hqpLe, hP, rfl⟩
          · rintro ⟨_, _, hP, _⟩; exact hP
        · intro a _ b _ hab
          refine Finset.disjoint_left.mpr fun ch ha hb => hab ?_
          exact ((Finset.mem_filter.mp ha).2).symm.trans (Finset.mem_filter.mp hb).2
      rw [hFib]
      refine Finset.sum_le_sum fun t ht => ?_
      have htN : t < N_max := lt_of_lt_of_le (Finset.mem_range.mp ht) hQle
      rcases hKeyAllU t (ω.take t) (List.length_take_of_le (by omega)) with ⟨St, hStC, hStM⟩
      refine (Finset.card_le_card fun ch hch => ?_).trans hStC
      rcases Finset.mem_filter.mp hch with ⟨hP, hLast⟩
      rcases (Finset.mem_filter.mp (Finset.mem_filter.mp hP).1).2 with ⟨r, tail, v, hlt, hr, hok, hE, hTL⟩
      have hPrefLen : (ω.take t).length = t := List.length_take_of_le (by omega)
      have hLenT : (ω.take t ++ tail).length = N_max := by rw [List.length_append, hPrefLen, ← hLast, hTL]; omega
      rw [hLast] at hr hlt hok hE
      have hcl := (hEventImp (ω.take t ++ tail) r ch v hLenT (hLast.symm ▸ hlt) hr (hLast.symm ▸ hok) hE).1
      have hokAll : okAllU ch v = true := by
        dsimp only [okAllU]
        have hcond : 2 ≤ ch.length ∧ ch.length - 2 < k := ⟨by omega, by omega⟩
        rw [dite_eq_left hcond]
        have hfin : (⟨ch.length - 2, hcond.2⟩ : Fin k) = r := Fin.ext (by dsimp only; omega)
        rw [hfin, hLast]; exact hok
      exact hStM ch tail v hr hokAll hLast
    have hProvUnif : S_prov.card ≤ Q * 2 ^ listDupCount ω := by
      refine hProvCard.trans ?_
      calc _ ≤ ∑ _t ∈ Finset.range Q, 2 ^ listDupCount ω := Finset.sum_le_sum fun t _ =>
              Nat.pow_le_pow_right (by norm_num) (listDupCount_take_le ω t)
        _ = Q * 2 ^ listDupCount ω := by simp [Finset.sum_const, smul_eq_mul]
    have hVerCard : S_ver.card ≤ k * 2 ^ listDupCount ω := by
      have hFib : S_ver.card ≤ ∑ r : Fin k, (S_ver.filter fun ch => ch.length = r.val + 2).card := by
        have hSub : S_ver ⊆ (Finset.univ : Finset (Fin k)).biUnion fun r => S_ver.filter fun ch => ch.length = r.val + 2 := by
          intro ch hV
          have hAct := (Finset.mem_filter.mp hV).1
          have hIn := (Finset.mem_filter.mp hAct).1
          rcases (Finset.mem_filter.mp hAct).2 with ⟨r, tail, v, hlt, hr, hok, hE, hTL⟩
          have hbN := hAllLt ch hIn
          have hLenT : (ω.take (ch.getLastD 0) ++ tail).length = N_max := by
            rw [List.length_append, List.length_take_of_le (by omega), hTL]; omega
          have hcl := (hEventImp _ r ch v hLenT hlt hr hok hE).1
          exact Finset.mem_biUnion.mpr ⟨r, Finset.mem_univ _, Finset.mem_filter.mpr ⟨hV, hcl⟩⟩
        exact (Finset.card_le_card hSub).trans Finset.card_biUnion_le
      refine hFib.trans ?_
      have hEachR : ∀ r : Fin k, (S_ver.filter fun ch => ch.length = r.val + 2).card ≤ 2 ^ listDupCount ω := by
        intro r
        by_cases hNe : (S_ver.filter fun ch => ch.length = r.val + 2).Nonempty
        · rcases hNe with ⟨ch0, hch0⟩
          have hV0 := (Finset.mem_filter.mp hch0).1
          have hGe0 : qp ≤ ch0.getLastD 0 := Nat.le_of_not_lt (Finset.mem_filter.mp hV0).2
          have hAct0 := (Finset.mem_filter.mp hV0).1
          have hb0N := hAllLt ch0 (Finset.mem_filter.mp hAct0).1
          rcases (Finset.mem_filter.mp hAct0).2 with ⟨r0, t0, v0, hlt0, hr0, hok0, hE0, hTL0⟩
          have hLen0 : (ω.take (ch0.getLastD 0) ++ t0).length = N_max := by
            rw [List.length_append, List.length_take_of_le (by omega), hTL0]; omega
          have hr0Eq : r0 = r := by
            have hcl0 := (hEventImp _ r0 ch0 v0 hLen0 hlt0 hr0 hok0 hE0).1
            have hcl := (Finset.mem_filter.mp hch0).2
            exact Fin.ext (by omega)
          subst hr0Eq
          set b0 := ch0.getLastD 0
          have hSlot0 : stage4SlotU decode r0 v0 = some b0 := by
            dsimp only [stage4OkU] at hok0
            cases hdv : decode v0 with
            | none => simp [hdv] at hok0
            | some sp0 =>
                simp only [hdv, Bool.and_eq_true, beq_iff_eq] at hok0
                simp [stage4SlotU, hdv, hok0.1.2, hok0.1.1]
          rcases hKeyAllU b0 (ω.take b0) (List.length_take_of_le (by omega)) with ⟨Sb, hSbC, hSbM⟩
          have hSub : S_ver.filter (fun ch => ch.length = r0.val + 2) ⊆ Sb := by
            intro ch hch
            rcases Finset.mem_filter.mp hch with ⟨hV, hcl⟩
            have hGe : qp ≤ ch.getLastD 0 := Nat.le_of_not_lt (Finset.mem_filter.mp hV).2
            have hAct := (Finset.mem_filter.mp hV).1
            have hbN := hAllLt ch (Finset.mem_filter.mp hAct).1
            rcases (Finset.mem_filter.mp hAct).2 with ⟨r', t', v', hlt', hr', hok', hE', hTL'⟩
            have hLen' : (ω.take (ch.getLastD 0) ++ t').length = N_max := by
              rw [List.length_append, List.length_take_of_le (by omega), hTL']; omega
            have hr'Eq : r' = r0 := by
              have := (hEventImp _ r' ch v' hLen' hlt' hr' hok' hE').1
              exact Fin.ext (by omega)
            subst hr'Eq
            have hSlot' : stage4SlotU decode r' v' = some (ch.getLastD 0) := by
              dsimp only [stage4OkU] at hok'
              cases hdv : decode v' with
              | none => simp [hdv] at hok'
              | some sp' =>
                  simp only [hdv, Bool.and_eq_true, beq_iff_eq] at hok'
                  simp [stage4SlotU, hdv, hok'.1.2, hok'.1.1]
            have hbEq : ch.getLastD 0 = b0 :=
              hUniqU r' ω (ch.getLastD 0) b0 t' t0 v' v0 hGe hGe0 (by omega) (by omega) hr' hSlot' hr0 hSlot0
            have hokAll : okAllU ch v' = true := by
              dsimp only [okAllU]
              have hcond : 2 ≤ ch.length ∧ ch.length - 2 < k := ⟨by omega, by omega⟩
              rw [dite_eq_left hcond]
              have hfin : (⟨ch.length - 2, hcond.2⟩ : Fin k) = r' := Fin.ext (by dsimp only; omega)
              rwa [hfin]
            exact hSbM ch t' v' (hbEq ▸ hr') hokAll hbEq
          exact (Finset.card_le_card hSub).trans
            (hSbC.trans (Nat.pow_le_pow_right (by norm_num) (listDupCount_take_le ω b0)))
        · rw [Finset.not_nonempty_iff_eq_empty.mp hNe, Finset.card_empty]; exact Nat.zero_le _
      calc ∑ r : Fin k, (S_ver.filter fun ch => ch.length = r.val + 2).card
          ≤ ∑ _r : Fin k, 2 ^ listDupCount ω := Finset.sum_le_sum fun r _ => hEachR r
        _ = k * 2 ^ listDupCount ω := by simp [Finset.sum_const, smul_eq_mul]
    have hZero : ∀ ch ∈ AllKeys, ch ∉ S_act → W ch (ω.take (ch.getLastD 0)) = 0 := by
      intro ch hIn hNot
      dsimp only [W]
      rw [prEvent_eq_zero_iff]
      intro tail htail ⟨r, v, hlt, hr, hok, hE⟩
      have hTLen : tail.length = N_max - ch.getLastD 0 := length_of_mem_support_sampleList _ tail htail
      exact hNot (Finset.mem_filter.mpr ⟨hIn, r, tail, v, hlt, hr, hok, hE, hTLen⟩)
    have hEqAct : (∑ ch ∈ AllKeys, W ch (ω.take (ch.getLastD 0))) =
        (∑ ch ∈ S_prov, W ch (ω.take (ch.getLastD 0))) + (∑ ch ∈ S_ver, W ch (ω.take (ch.getLastD 0))) := by
      have h1 : (∑ ch ∈ AllKeys, W ch (ω.take (ch.getLastD 0))) =
          ∑ ch ∈ S_act, W ch (ω.take (ch.getLastD 0)) := by
        symm; exact Finset.sum_subset (Finset.filter_subset _ _) hZero
      rw [h1, ← Finset.sum_filter_add_sum_filter_not S_act (fun ch => ch.getLastD 0 < qp)]
    have hBoundAt : ∀ (ch : List Nat) (R_cap : Nat),
        ch ∈ S_act →
        (∀ cA, (targetOf ch (ω.take (ch.getLastD 0)) cA).card ≤ R_cap) →
        W ch (ω.take (ch.getLastD 0)) ≤
        ((R_cap : ℝ≥0∞) / ((FieldModel.modulus F - 1 : Nat) : ℝ≥0∞) +
          ((1 + A_max + R_cap : Nat) : ℝ≥0∞) / (2 ^ 256 : ℝ≥0∞)) +
        ((fieldPairs modLimbs ofCanonical ω : ℝ≥0∞) +
          w512 (bad512Eval modLimbs ω progDet {}).2) / (2 ^ 256 : ℝ≥0∞) := by
      intro ch R_cap hch hCap
      rcases Finset.mem_filter.mp hch with ⟨hIn, r0, tail0, v0, hlt0, hr0, hok0, hE0, hTLen0⟩
      have hbN := hAllLt ch hIn
      set b := ch.getLastD 0
      set pref := ω.take b
      have hPrefLen : pref.length = b := List.length_take_of_le (by omega)
      have hLen0 : (pref ++ tail0).length = N_max := by rw [List.length_append, hPrefLen, hTLen0]; omega
      obtain ⟨q_b, k_b, cPre0, bPre0, rPre0, hrun⟩ :=
        runPrefix_isInr_of_lt_ans_length progDet pref tail0 v0 hr0 (by omega)
      have hNotExp : !isExpandQuery q_b = true := by
        have hImp0 := hEventImp (pref ++ tail0) r0 ch v0 hLen0 hlt0 hr0 hok0 hE0
        have hTake0 : (pref ++ tail0).take b = pref := List.take_left' hPrefLen
        exact hImp0.2.1 q_b k_b cPre0 bPre0 rPre0 (hTake0.symm ▸ hrun)
      have hmatch := runPrefixBad512_matches_runPrefix modLimbs pref progDet {} (fun _ => none)
      cases hrpB : runPrefixBad512 modLimbs pref progDet {} with
      | inl _ => rw [hrun, hrpB] at hmatch; exact False.elim hmatch
      | inr pB =>
          rcases pB with ⟨qB, kB, stPre0⟩
          rw [hrun, hrpB] at hmatch
          rcases hmatch with ⟨rfl, rfl, _, _⟩
          have hWLe : W ch pref ≤
              Pr{let tail ← sampleList (Ans := Digest32) (N_max - pref.length)}[
                let cFinal := (detEval (fun _ d => d) default (pref ++ tail) progDet ∅ (fun _ => none) #[]).2.1
                let d_b := (pref ++ tail).getD pref.length default
                (∀ s ∈ ancSeedsOf ch pref, stage4SeedDecided modLimbs true cFinal s = true) ∧
                  stage4SeedDecided modLimbs nonZero cFinal d_b = true ∧
                  stage4DecodeSeed modLimbs ofCanonical fallback nonZero cFinal d_b ∈ targetOf ch pref cFinal] := by
            dsimp only [W]
            rw [hPrefLen]
            refine prEvent_mono_support _ fun tail htail ⟨r, v, hlt, hr, hok, hE⟩ => ?_
            have hTLen : tail.length = N_max - b := length_of_mem_support_sampleList _ tail htail
            have hLenT : (pref ++ tail).length = N_max := by rw [List.length_append, hPrefLen, hTLen]; omega
            have hTakeT : (pref ++ tail).take b = pref := List.take_left' hPrefLen
            have hI := hEventImp (pref ++ tail) r ch v hLenT hlt hr hok hE
            dsimp only at hI
            rw [hTakeT] at hI
            exact ⟨hI.2.2.1, hI.2.2.2.1, hI.2.2.2.2⟩
          refine hWLe.trans ?_
          have hTwo := prEvent_detEval_cache_twoStage_le modLimbs ofCanonical fallback nonZero
            hMod hof hBound h254 progDet hQG pref q_b k_b cPre0 bPre0 rPre0 hrun hNotExp
            stPre0 hrpB (ancSeedsOf ch pref) (targetOf ch pref) R_cap hCap (hTargetExt ch pref)
          refine hTwo.trans ?_
          have hFroLe : ((frozenSet stPre0).card : ℝ≥0∞) ≤ w512 (bad512Eval modLimbs ω progDet {}).2 := by
            have hSub : frozenSet stPre0 ⊆ frozenSet (bad512Eval modLimbs ω progDet {}).2 := by
              have hEqB := bad512Eval_eq_runPrefixBad512 modLimbs pref (ω.drop b) progDet {} (Nat.zero_le _)
              rw [hrpB, List.take_append_drop] at hEqB
              rw [hEqB.2.2]
              exact frozenSet_subset_bad512Eval modLimbs ω _ stPre0
            exact (Nat.cast_le.mpr (Finset.card_le_card hSub)).trans (frozenSet_card_le_w512 _)
          have hFPLe : fieldPairs modLimbs ofCanonical pref ≤ fieldPairs modLimbs ofCanonical ω :=
            fieldPairs_take_le modLimbs ofCanonical ω b
          have hAncLe : (ancSeedsOf ch pref).card ≤ A_max := hCardA ch pref
          calc (R_cap : ℝ≥0∞) / (N_eff : ℝ≥0∞) + (1 / 2 : ℝ≥0∞) ^ 512 +
                (((ancSeedsOf ch pref).card + R_cap + fieldPairs modLimbs ofCanonical pref +
                  (frozenSet stPre0).card : Nat) : ℝ≥0∞) / (2 ^ 256 : ℝ≥0∞)
              ≤ (R_cap : ℝ≥0∞) / ((FieldModel.modulus F - 1 : Nat) : ℝ≥0∞) +
                (1 : ℝ≥0∞) / (2 ^ 256 : ℝ≥0∞) +
                (((A_max + R_cap : Nat) : ℝ≥0∞) + (fieldPairs modLimbs ofCanonical ω : ℝ≥0∞) +
                  w512 (bad512Eval modLimbs ω progDet {}).2) / (2 ^ 256 : ℝ≥0∞) := by
                  refine add_le_add (add_le_add ?_ half_pow_512_le_one_div_two_pow_256) ?_
                  · gcongr
                  · gcongr
                    push_cast
                    refine add_le_add (add_le_add (add_le_add ?_ le_rfl) ?_) hFroLe
                    · exact_mod_cast hAncLe
                    · exact_mod_cast hFPLe
            _ = _ := by
                  simp only [Nat.cast_add, Nat.cast_one, ENNReal.add_div]
                  ring
    rw [hEqAct]
    let tailTerm : ℝ≥0∞ :=
      ((fieldPairs modLimbs ofCanonical ω : ℝ≥0∞) + w512 (bad512Eval modLimbs ω progDet {}).2) / (2 ^ 256 : ℝ≥0∞)
    have hProvSum : (∑ ch ∈ S_prov, W ch (ω.take (ch.getLastD 0))) ≤
        (∑ t ∈ Finset.range Q, (2 : ℝ≥0∞) ^ listDupCount (ω.take t)) * cProv +
        ((Q : ℝ≥0∞) * (2 : ℝ≥0∞) ^ listDupCount ω) * tailTerm := by
      calc ∑ ch ∈ S_prov, W ch (ω.take (ch.getLastD 0))
          ≤ ∑ _ch ∈ S_prov, (cProv + tailTerm) := Finset.sum_le_sum fun ch hch =>
              hBoundAt ch R_prover (Finset.mem_filter.mp hch).1 (hCardProver ch _)
        _ = (S_prov.card : ℝ≥0∞) * cProv + (S_prov.card : ℝ≥0∞) * tailTerm := by
              simp [Finset.sum_const, nsmul_eq_mul]
        _ ≤ (∑ t ∈ Finset.range Q, (2 : ℝ≥0∞) ^ listDupCount (ω.take t)) * cProv +
            ((Q : ℝ≥0∞) * (2 : ℝ≥0∞) ^ listDupCount ω) * tailTerm := by
              refine add_le_add ?_ ?_
              · gcongr; exact_mod_cast hProvCard
              · gcongr; exact_mod_cast hProvUnif
    have hVerSum : (∑ ch ∈ S_ver, W ch (ω.take (ch.getLastD 0))) ≤
        ((k : ℝ≥0∞) * (2 : ℝ≥0∞) ^ listDupCount ω) * cVer +
        ((k : ℝ≥0∞) * (2 : ℝ≥0∞) ^ listDupCount ω) * tailTerm := by
      calc ∑ ch ∈ S_ver, W ch (ω.take (ch.getLastD 0))
          ≤ ∑ _ch ∈ S_ver, (cVer + tailTerm) := Finset.sum_le_sum fun ch hch => by
              have hAct := (Finset.mem_filter.mp hch).1
              have hGe : qp ≤ ch.getLastD 0 := Nat.le_of_not_lt (Finset.mem_filter.mp hch).2
              have hbN := hAllLt ch (Finset.mem_filter.mp hAct).1
              rcases (Finset.mem_filter.mp hAct).2 with ⟨r, tail, v, hlt, hr, hok, hE, hTL⟩
              have hLenT : (ω.take (ch.getLastD 0) ++ tail).length = N_max := by
                rw [List.length_append, List.length_take_of_le (by omega), hTL]; omega
              have hcl := (hEventImp _ r ch v hLenT hlt hr hok hE).1
              exact hBoundAt ch R_verif hAct (hCardVerif ω ch r tail v hLen hcl hbN hGe hr hok)
        _ = (S_ver.card : ℝ≥0∞) * cVer + (S_ver.card : ℝ≥0∞) * tailTerm := by
              simp [Finset.sum_const, nsmul_eq_mul]
        _ ≤ ((k : ℝ≥0∞) * (2 : ℝ≥0∞) ^ listDupCount ω) * cVer +
            ((k : ℝ≥0∞) * (2 : ℝ≥0∞) ^ listDupCount ω) * tailTerm := by
              refine add_le_add ?_ ?_
              · gcongr; exact_mod_cast hVerCard
              · gcongr; exact_mod_cast hVerCard
    calc _ ≤ _ := add_le_add hProvSum hVerSum
      _ = _ := by dsimp only [tailTerm]; rw [mul_div_assoc]; ring
  refine (MeasureTheory.lintegral_mono_ae
    (evalDist.ae_of_forall_mem_support _ _ MeasurableSet.of_discrete hPtSum)).trans ?_
  rw [MeasureTheory.lintegral_add_left Measurable.of_discrete,
    MeasureTheory.lintegral_add_left Measurable.of_discrete,
    MeasureTheory.lintegral_mul_const _ Measurable.of_discrete,
    MeasureTheory.lintegral_finsetSum _ fun _ _ => Measurable.of_discrete,
    MeasureTheory.lintegral_mul_const _ Measurable.of_discrete,
    MeasureTheory.lintegral_const_mul _ Measurable.of_discrete,
    MeasureTheory.lintegral_const_mul _ Measurable.of_discrete]
  have hcDenNe0 : (cDen : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr hcDen.ne'
  have hcDenTop : (cDen : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top _
  have hDenEq : (cDen : ℝ≥0∞) * ((3 : ℝ≥0∞) * ((FieldModel.modulus F - 1 : Nat) : ℝ≥0∞)) =
      ((3 * cDen : Nat) : ℝ≥0∞) * ((FieldModel.modulus F - 1 : Nat) : ℝ≥0∞) := by
    push_cast; ring
  have hProvLe : cProv ≤
      ((3 * R_prover + (1 + A_max + R_prover) : Nat) : ℝ≥0∞) /
        ((3 : ℝ≥0∞) * ((FieldModel.modulus F - 1 : Nat) : ℝ≥0∞)) := by
    dsimp only [cProv]
    have hR : (R_prover : ℝ≥0∞) / ((FieldModel.modulus F - 1 : Nat) : ℝ≥0∞) =
        ((3 * R_prover : Nat) : ℝ≥0∞) / ((3 : ℝ≥0∞) * ((FieldModel.modulus F - 1 : Nat) : ℝ≥0∞)) := by
      rw [Nat.cast_mul, Nat.cast_ofNat, ENNReal.mul_div_mul_left _ _ (by norm_num) (by norm_num)]
    rw [hR]
    refine (add_le_add le_rfl (nat_div_two_pow_256_le_div_three h254 h3)).trans_eq ?_
    rw [← ENNReal.add_div]; push_cast; rfl
  have hVerLe : cVer ≤
      ((3 * R_verif + (1 + A_max + R_verif) : Nat) : ℝ≥0∞) /
        ((3 : ℝ≥0∞) * ((FieldModel.modulus F - 1 : Nat) : ℝ≥0∞)) := by
    dsimp only [cVer]
    have hR : (R_verif : ℝ≥0∞) / ((FieldModel.modulus F - 1 : Nat) : ℝ≥0∞) =
        ((3 * R_verif : Nat) : ℝ≥0∞) / ((3 : ℝ≥0∞) * ((FieldModel.modulus F - 1 : Nat) : ℝ≥0∞)) := by
      rw [Nat.cast_mul, Nat.cast_ofNat, ENNReal.mul_div_mul_left _ _ (by norm_num) (by norm_num)]
    rw [hR]
    refine (add_le_add le_rfl (nat_div_two_pow_256_le_div_three h254 h3)).trans_eq ?_
    rw [← ENNReal.add_div]; push_cast; rfl
  have hP1 :
      (∑ t ∈ Finset.range Q, ∫⁻ ω : List Digest32, (2 : ℝ≥0∞) ^ listDupCount (ω.take t) ∂𝒟[sampleList N_max]) * cProv ≤
      (((3 * cNum * R_prover + cNum * (1 + A_max + R_prover)) * Q : Nat) : ℝ≥0∞) /
        (((3 * cDen : Nat) : ℝ≥0∞) * ((FieldModel.modulus F - 1 : Nat) : ℝ≥0∞)) := by
    calc _ ≤ (((cNum : ℝ≥0∞) / (cDen : ℝ≥0∞)) * (Q : ℝ≥0∞)) *
            (((3 * R_prover + (1 + A_max + R_prover) : Nat) : ℝ≥0∞) /
              ((3 : ℝ≥0∞) * ((FieldModel.modulus F - 1 : Nat) : ℝ≥0∞))) :=
          mul_le_mul' hRangeDup hProvLe
      _ = ((cNum : ℝ≥0∞) * ((3 * R_prover + (1 + A_max + R_prover) : Nat) : ℝ≥0∞) * (Q : ℝ≥0∞)) /
            ((cDen : ℝ≥0∞) * ((3 : ℝ≥0∞) * ((FieldModel.modulus F - 1 : Nat) : ℝ≥0∞))) := by
          simp only [div_eq_mul_inv, ENNReal.mul_inv (Or.inl hcDenNe0) (Or.inl hcDenTop)]; ring
      _ = _ := by rw [hDenEq]; congr 1; push_cast; ring
  have hP2 :
      ((k : ℝ≥0∞) * ∫⁻ ω : List Digest32, (2 : ℝ≥0∞) ^ listDupCount ω ∂𝒟[sampleList N_max]) * cVer ≤
      (((3 * cEnd * R_verif + cEnd * (1 + A_max + R_verif)) * k : Nat) : ℝ≥0∞) /
        (((3 * cDen : Nat) : ℝ≥0∞) * ((FieldModel.modulus F - 1 : Nat) : ℝ≥0∞)) := by
    calc _ ≤ ((k : ℝ≥0∞) * ((cEnd : ℝ≥0∞) / (cDen : ℝ≥0∞))) *
            (((3 * R_verif + (1 + A_max + R_verif) : Nat) : ℝ≥0∞) /
              ((3 : ℝ≥0∞) * ((FieldModel.modulus F - 1 : Nat) : ℝ≥0∞))) :=
          mul_le_mul' (mul_le_mul_of_nonneg_left hEndDup bot_le) hVerLe
      _ = ((cEnd : ℝ≥0∞) * ((3 * R_verif + (1 + A_max + R_verif) : Nat) : ℝ≥0∞) * (k : ℝ≥0∞)) /
            ((cDen : ℝ≥0∞) * ((3 : ℝ≥0∞) * ((FieldModel.modulus F - 1 : Nat) : ℝ≥0∞))) := by
          simp only [div_eq_mul_inv, ENNReal.mul_inv (Or.inl hcDenNe0) (Or.inl hcDenTop)]; ring
      _ = _ := by rw [hDenEq]; congr 1; push_cast; ring
  have hP3 :
      ((Q : ℝ≥0∞) + (k : ℝ≥0∞)) *
        (∫⁻ ω : List Digest32, (2 : ℝ≥0∞) ^ listDupCount ω *
          ((fieldPairs modLimbs ofCanonical ω : ℝ≥0∞) + w512 (bad512Eval modLimbs ω progDet {}).2) /
          (2 ^ 256 : ℝ≥0∞) ∂𝒟[sampleList N_max]) ≤
      (((cDen * (cFP + 1) * Q + cDen * (cFP + 1) * k : Nat) : ℝ≥0∞)) /
        (((3 * cDen : Nat) : ℝ≥0∞) * ((FieldModel.modulus F - 1 : Nat) : ℝ≥0∞)) := by
    have hInt :
        (∫⁻ ω : List Digest32, (2 : ℝ≥0∞) ^ listDupCount ω *
          ((fieldPairs modLimbs ofCanonical ω : ℝ≥0∞) + w512 (bad512Eval modLimbs ω progDet {}).2) /
          (2 ^ 256 : ℝ≥0∞) ∂𝒟[sampleList N_max]) ≤
        ((cDen * (cFP + 1) : Nat) : ℝ≥0∞) /
          (((3 * cDen : Nat) : ℝ≥0∞) * ((FieldModel.modulus F - 1 : Nat) : ℝ≥0∞)) := by
      have hSplit : ∀ ω : List Digest32,
          (2 : ℝ≥0∞) ^ listDupCount ω *
            ((fieldPairs modLimbs ofCanonical ω : ℝ≥0∞) + w512 (bad512Eval modLimbs ω progDet {}).2) /
            (2 ^ 256 : ℝ≥0∞) =
          ((2 : ℝ≥0∞) ^ listDupCount ω * (fieldPairs modLimbs ofCanonical ω : ℝ≥0∞)) * (2 ^ 256 : ℝ≥0∞)⁻¹ +
          ((2 : ℝ≥0∞) ^ listDupCount ω * w512 (bad512Eval modLimbs ω progDet {}).2) * (2 ^ 256 : ℝ≥0∞)⁻¹ := fun ω => by
        rw [mul_add, ENNReal.add_div, div_eq_mul_inv, div_eq_mul_inv]
      simp_rw [hSplit]
      rw [MeasureTheory.lintegral_add_left Measurable.of_discrete,
        MeasureTheory.lintegral_mul_const _ Measurable.of_discrete,
        MeasureTheory.lintegral_mul_const _ Measurable.of_discrete]
      have hW5 := lintegral_two_pow_listDupCount_mul_w512_le modLimbs (FieldModel.modulus F) hMod hBound h254 progDet hQG hNmax
      calc _ ≤ (cFP : ℝ≥0∞) * (2 ^ 256 : ℝ≥0∞)⁻¹ + 1 * (2 ^ 256 : ℝ≥0∞)⁻¹ := by gcongr
        _ = ((cFP + 1 : Nat) : ℝ≥0∞) / (2 ^ 256 : ℝ≥0∞) := by rw [div_eq_mul_inv]; push_cast; ring
        _ ≤ ((cFP + 1 : Nat) : ℝ≥0∞) / ((3 : ℝ≥0∞) * ((FieldModel.modulus F - 1 : Nat) : ℝ≥0∞)) :=
            nat_div_two_pow_256_le_div_three h254 h3
        _ = ((cDen * (cFP + 1) : Nat) : ℝ≥0∞) /
              (((3 * cDen : Nat) : ℝ≥0∞) * ((FieldModel.modulus F - 1 : Nat) : ℝ≥0∞)) := by
            rw [← hDenEq, Nat.cast_mul, ENNReal.mul_div_mul_left _ _ hcDenNe0 hcDenTop]
    calc _ ≤ ((Q : ℝ≥0∞) + (k : ℝ≥0∞)) * (((cDen * (cFP + 1) : Nat) : ℝ≥0∞) /
            (((3 * cDen : Nat) : ℝ≥0∞) * ((FieldModel.modulus F - 1 : Nat) : ℝ≥0∞))) :=
          mul_le_mul_of_nonneg_left hInt bot_le
      _ = (((cDen * (cFP + 1) * Q + cDen * (cFP + 1) * k : Nat) : ℝ≥0∞)) /
            (((3 * cDen : Nat) : ℝ≥0∞) * ((FieldModel.modulus F - 1 : Nat) : ℝ≥0∞)) := by
          rw [← mul_div_assoc]; push_cast; congr 1; ring
  refine (add_le_add (add_le_add hP1 hP2) hP3).trans_eq ?_
  rw [← ENNReal.add_div, ← ENNReal.add_div]
  congr 1; push_cast; ring

/-- `∃ r : Fin k` corollary of `sum_allU_disjoint_threeCase_le`. -/
lemma sum_allU_threeCase_le {F POut Full Proj : Type} [FieldModel F] [Fintype F] [DecidableEq F]
    {k : Nat}
    (modLimbs : Limbs4) (ofCanonical : Limbs4 → F) (fallback : F) (nonZero : Bool)
    (hMod : modLimbs.toNat = FieldModel.modulus F)
    (hof : ∀ l : Limbs4, l.toNat < FieldModel.modulus F → ofCanonical l = (l.toNat : F))
    (hBound : FieldModel.modulus F < 2 ^ 255) (h254 : 2 ^ 254 < FieldModel.modulus F)
    (h3 : 3 * (FieldModel.modulus F - 1) ≤ 2 ^ 256)
    {detProver : OracleComp Sha256ROSpec POut}
    {verif : POut → OracleComp Sha256ROSpec (Option (Full × Proj × List ByteArray))}
    (decode : Stage4View Proj → Option (DecodedStage4 F k))
    {Q N_max : Nat}
    (hQ : OracleComp.IsTotalQueryBound detProver Q)
    (hQG : OracleComp.IsTotalQueryBound (detProver >>= verif) N_max)
    (hQle : Q ≤ N_max) (hNmax : N_max < 182 * 2 ^ 121)
    (cNum cEnd cDen cFP : Nat) (hcDen : 0 < cDen)
    (hRangeDup : letI : MeasurableSpace (List Digest32) := ⊤
      (∑ t ∈ Finset.range Q,
        ∫⁻ ω : List Digest32, (2 : ℝ≥0∞) ^ listDupCount (ω.take t) ∂𝒟[sampleList (Ans := Digest32) N_max]) ≤
        ((cNum : ℝ≥0∞) / (cDen : ℝ≥0∞)) * (Q : ℝ≥0∞))
    (hEndDup : letI : MeasurableSpace (List Digest32) := ⊤
      (∫⁻ ω : List Digest32, (2 : ℝ≥0∞) ^ listDupCount ω ∂𝒟[sampleList (Ans := Digest32) N_max]) ≤
        (cEnd : ℝ≥0∞) / (cDen : ℝ≥0∞))
    (hFPInt : letI : MeasurableSpace (List Digest32) := ⊤
      (∫⁻ ω : List Digest32, (2 : ℝ≥0∞) ^ listDupCount ω * (fieldPairs modLimbs ofCanonical ω : ℝ≥0∞)
        ∂𝒟[sampleList (Ans := Digest32) N_max]) ≤ (cFP : ℝ≥0∞))
    (hUniqU : ∀ r : Fin k, SlotUniqueAfterProver detProver verif (stage4SlotU decode r))
    (hKeyAllU : KeyMultiplicityBound (detProver >>= verif)
      (fun ch v =>
        if h : 2 ≤ ch.length ∧ ch.length - 2 < k then
          stage4OkU decode ⟨ch.length - 2, h.2⟩ (ch.getLastD 0) ch v
        else false)
      (fun ch => ch.getLastD 0) (fun pref => 2 ^ listDupCount pref))
    (ancSeedsOf : List Nat → List Digest32 → Finset Digest32) (A_max : Nat)
    (hCardA : ∀ ch pref, (ancSeedsOf ch pref).card ≤ A_max)
    (targetOf : List Nat → List Digest32 → Sha256ROSpec.QueryCache → Finset F)
    (R_prover R_verif : Nat)
    (hCardProver : ∀ ch pref cA, (targetOf ch pref cA).card ≤ R_prover)
    (hCardVerif : ∀ (ω : List Digest32) (ch : List Nat) (r : Fin k) (tail : List Digest32) (v : Stage4View Proj),
      ω.length = N_max → ch.length = r.val + 2 → ch.getLastD 0 < N_max →
      (detEval (fun _ d => d) default ω detProver ∅ (fun _ => none) #[]).2.2.2.size ≤ ch.getLastD 0 →
      runView (detProver >>= verif) (ω.take (ch.getLastD 0) ++ tail) = some v →
      stage4OkU decode r (ch.getLastD 0) ch v = true →
      ∀ cA, (targetOf ch (ω.take (ch.getLastD 0)) cA).card ≤ R_verif)
    (hTargetExt : ∀ ch pref c1 c2,
      (∀ s ∈ ancSeedsOf ch pref, stage4SeedDecided modLimbs true c1 s = true) →
      (∀ q v, c1 q = some v → c2 q = some v) →
      targetOf ch pref c2 = targetOf ch pref c1)
    (E_run : Fin k → List Nat → List Digest32 → Stage4View Proj → Prop)
    (hEventImp : ∀ (ω : List Digest32) (r : Fin k) (ch : List Nat) (v : Stage4View Proj),
      ω.length = N_max → ch.getLastD 0 < v.2.2.length →
      runView (detProver >>= verif) ω = some v →
      stage4OkU decode r (ch.getLastD 0) ch v = true → E_run r ch ω v →
      let b := ch.getLastD 0
      let cFinal := (detEval (fun _ d => d) default ω (detProver >>= verif) ∅ (fun _ => none) #[]).2.1
      ch.length = r.val + 2 ∧
      (∀ q k' c' b' r',
        runPrefix (ω.take b) (detProver >>= verif) ∅ (fun _ => none) #[] = Sum.inr ⟨q, k', c', b', r'⟩ →
        !isExpandQuery q = true) ∧
      (∀ s ∈ ancSeedsOf ch (ω.take b), stage4SeedDecided modLimbs true cFinal s = true) ∧
      stage4SeedDecided modLimbs nonZero cFinal (ω.getD b default) = true ∧
      stage4DecodeSeed modLimbs ofCanonical fallback nonZero cFinal (ω.getD b default) ∈
        targetOf ch (ω.take b) cFinal) :
    Pr{let ω ← sampleList (Ans := Digest32) N_max}[
      ∃ (r : Fin k) (ch : List Nat) (v : Stage4View Proj),
        ch.getLastD 0 < v.2.2.length ∧ runView (detProver >>= verif) ω = some v ∧
        stage4OkU decode r (ch.getLastD 0) ch v = true ∧ E_run r ch ω v] ≤
    (((3 * cNum * R_prover + cNum * (1 + A_max + R_prover) + cDen * (cFP + 1)) * Q +
      (3 * cEnd * R_verif + cEnd * (1 + A_max + R_verif) + cDen * (cFP + 1)) * k : Nat) : ℝ≥0∞) /
      (((3 * cDen : Nat) : ℝ≥0∞) * ((FieldModel.modulus F - 1 : Nat) : ℝ≥0∞)) := by
  let : MeasurableSpace (List Digest32) := ⊤
  have hSub :
      Pr{let ω ← sampleList (Ans := Digest32) N_max}[
        ∃ (r : Fin k) (ch : List Nat) (v : Stage4View Proj),
          ch.getLastD 0 < v.2.2.length ∧ runView (detProver >>= verif) ω = some v ∧
          stage4OkU decode r (ch.getLastD 0) ch v = true ∧ E_run r ch ω v] ≤
      ∑ r : Fin k,
        Pr{let ω ← sampleList (Ans := Digest32) N_max}[
          ∃ (ch : List Nat) (v : Stage4View Proj),
            ch.getLastD 0 < v.2.2.length ∧ runView (detProver >>= verif) ω = some v ∧
            stage4OkU decode r (ch.getLastD 0) ch v = true ∧ E_run r ch ω v] := by
    simp_rw [prEvent_eq_evalDist_of_discrete, ← MeasureTheory.lintegral_indicator_one MeasurableSet.of_discrete]
    rw [← MeasureTheory.lintegral_finsetSum _ fun _ _ => Measurable.of_discrete]
    refine MeasureTheory.lintegral_mono fun ω => ?_
    by_cases hEx : ∃ (r : Fin k) (ch : List Nat) (v : Stage4View Proj),
        ch.getLastD 0 < v.2.2.length ∧ runView (detProver >>= verif) ω = some v ∧
        stage4OkU decode r (ch.getLastD 0) ch v = true ∧ E_run r ch ω v
    · rcases hEx with ⟨r0, ch, v, hlt, hr, hok, hE⟩
      have hmem1 : ω ∈ {ω | ∃ (r : Fin k) (ch : List Nat) (v : Stage4View Proj),
          ch.getLastD 0 < v.2.2.length ∧ runView (detProver >>= verif) ω = some v ∧
          stage4OkU decode r (ch.getLastD 0) ch v = true ∧ E_run r ch ω v} := ⟨r0, ch, v, hlt, hr, hok, hE⟩
      have hmem2 : ω ∈ {ω | ∃ (ch : List Nat) (v : Stage4View Proj),
          ch.getLastD 0 < v.2.2.length ∧ runView (detProver >>= verif) ω = some v ∧
          stage4OkU decode r0 (ch.getLastD 0) ch v = true ∧ E_run r0 ch ω v} := ⟨ch, v, hlt, hr, hok, hE⟩
      rw [Set.indicator_of_mem hmem1, Pi.one_apply]
      refine le_trans ?_ (Finset.single_le_sum (fun _ _ => bot_le) (Finset.mem_univ r0))
      rw [Set.indicator_of_mem hmem2, Pi.one_apply]
    · rw [Set.indicator_of_notMem hEx]; exact bot_le
  exact hSub.trans (sum_allU_disjoint_threeCase_le modLimbs ofCanonical fallback nonZero hMod hof hBound h254 h3
    decode hQ hQG hQle hNmax cNum cEnd cDen cFP hcDen hRangeDup hEndDup hFPInt hUniqU hKeyAllU
    ancSeedsOf A_max hCardA targetOf R_prover R_verif hCardProver hCardVerif hTargetExt E_run hEventImp)

/-! ### Section 4: Affine-Vector Descent, Support Invariants & Root-Set Extractors -/

/-- A functional on `Stage4LinOut F k` that preserves 2-way and 3-way affine combinations
on outputs of vector size `2 ^ k`. -/
structure IsAffineOnLinOut {F : Type} [FieldModel F] {k : Nat} (f : Stage4LinOut F k → F) : Prop where
  comb2 : ∀ (c0 c1 : F) (o0 o1 : Stage4LinOut F k),
    c0 + c1 = 1 → o0.a.size = 2 ^ k → o1.a.size = 2 ^ k →
    f (stage4LinComb2Out c0 o0 c1 o1) = c0 * f o0 + c1 * f o1
  comb3 : ∀ (c0 c1 c2 : F) (o0 o1 o2 : Stage4LinOut F k),
    c0 + c1 + c2 = 1 → o0.a.size = 2 ^ k → o1.a.size = 2 ^ k → o2.a.size = 2 ^ k →
    f (stage4LinComb3Out c0 o0 c1 o1 c2 o2) = c0 * f o0 + c1 * f o1 + c2 * f o2

lemma isAffine_sub_uLR {F : Type} [FieldModel F] {k : Nat} {f : Stage4LinOut F k → F}
    (hf : IsAffineOnLinOut f) (j : Fin k) (α β : F) :
    IsAffineOnLinOut (fun o => f o - α * o.uL j - β * o.uR j) where
  comb2 c0 c1 o0 o1 hsum h0 h1 := by
    rw [hf.comb2 c0 c1 o0 o1 hsum h0 h1]
    dsimp only [stage4LinComb2Out]; ring
  comb3 c0 c1 c2 o0 o1 o2 hsum h0 h1 h2 := by
    rw [hf.comb3 c0 c1 c2 o0 o1 o2 hsum h0 h1 h2]
    dsimp only [stage4LinComb3Out]; ring

lemma isAffine_uLR_const {F : Type} [FieldModel F] {k : Nat} (j : Fin k) (a b c : F) :
    IsAffineOnLinOut (fun o : Stage4LinOut F k => a * o.uL j + b * o.uR j + c) where
  comb2 c0 c1 o0 o1 hsum _ _ := by
    dsimp only [stage4LinComb2Out]
    calc a * (c0 * o0.uL j + c1 * o1.uL j) + b * (c0 * o0.uR j + c1 * o1.uR j) + c
        = a * (c0 * o0.uL j + c1 * o1.uL j) + b * (c0 * o0.uR j + c1 * o1.uR j) + (c0 + c1) * c := by
            rw [hsum, one_mul]
      _ = _ := by ring
  comb3 c0 c1 c2 o0 o1 o2 hsum _ _ _ := by
    dsimp only [stage4LinComb3Out]
    calc a * (c0 * o0.uL j + c1 * o1.uL j + c2 * o2.uL j) +
          b * (c0 * o0.uR j + c1 * o1.uR j + c2 * o2.uR j) + c
        = a * (c0 * o0.uL j + c1 * o1.uL j + c2 * o2.uL j) +
          b * (c0 * o0.uR j + c1 * o1.uR j + c2 * o2.uR j) + (c0 + c1 + c2) * c := by
            rw [hsum, one_mul]
      _ = _ := by ring

lemma innerProd_stage4LinComb2Arr {F : Type} [FieldModel F] (n : Nat)
    (c0 c1 : F) (a0 a1 eqR : Array F)
    (h0 : a0.size = n) (h1 : a1.size = n) (heq : eqR.size = n) :
    MLE.innerProd (stage4LinComb2Arr n c0 a0 c1 a1) eqR =
      c0 * MLE.innerProd a0 eqR + c1 * MLE.innerProd a1 eqR := by
  have hlc : stage4LinComb2Arr n c0 a0 c1 a1 =
      vecLinComb n (fun t : Fin 2 => if t.val = 0 then c0 else c1)
        (fun t => if t.val = 0 then a0 else a1) := by
    apply Array.ext
    · simp [stage4LinComb2Arr, vecLinComb]
    · intro i hi1 hi2
      simp [stage4LinComb2Arr, vecLinComb, Fin.sum_univ_two]
  rw [hlc, openTripleLinComb_innerProd n _ _ eqR
    (fun t => by fin_cases t <;> first | exact h0 | exact h1) heq]
  simp [Fin.sum_univ_two]

lemma innerProd_stage4LinComb3Arr {F : Type} [FieldModel F] (n : Nat)
    (c0 c1 c2 : F) (a0 a1 a2 eqR : Array F)
    (h0 : a0.size = n) (h1 : a1.size = n) (h2 : a2.size = n) (heq : eqR.size = n) :
    MLE.innerProd (stage4LinComb3Arr n c0 a0 c1 a1 c2 a2) eqR =
      c0 * MLE.innerProd a0 eqR + c1 * MLE.innerProd a1 eqR + c2 * MLE.innerProd a2 eqR := by
  have hlc : stage4LinComb3Arr n c0 a0 c1 a1 c2 a2 =
      vecLinComb n (fun t : Fin 3 => if t.val = 0 then c0 else if t.val = 1 then c1 else c2)
        (fun t => if t.val = 0 then a0 else if t.val = 1 then a1 else a2) := by
    apply Array.ext
    · simp [stage4LinComb3Arr, vecLinComb]
    · intro i hi1 hi2
      simp [stage4LinComb3Arr, vecLinComb, Fin.sum_univ_three]
  rw [hlc, openTripleLinComb_innerProd n _ _ eqR
    (fun t => by fin_cases t <;> first | exact h0 | exact h1 | exact h2) heq]
  simp [Fin.sum_univ_three]

lemma isAffine_innerProd_sub {F : Type} [FieldModel F] {k : Nat}
    (eqR : Array F) (heq : eqR.size = 2 ^ k) (vComb s0 : F) :
    IsAffineOnLinOut (fun o : Stage4LinOut F k => (MLE.innerProd o.a eqR - vComb) - s0) where
  comb2 c0 c1 o0 o1 hsum h0 h1 := by
    dsimp only [stage4LinComb2Out]
    rw [innerProd_stage4LinComb2Arr (2 ^ k) c0 c1 o0.a o1.a eqR h0 h1 heq]
    calc (c0 * MLE.innerProd o0.a eqR + c1 * MLE.innerProd o1.a eqR - vComb) - s0
        = (c0 * MLE.innerProd o0.a eqR + c1 * MLE.innerProd o1.a eqR - (c0 + c1) * vComb) - (c0 + c1) * s0 := by
            rw [hsum, one_mul, one_mul]
      _ = _ := by ring
  comb3 c0 c1 c2 o0 o1 o2 hsum h0 h1 h2 := by
    dsimp only [stage4LinComb3Out]
    rw [innerProd_stage4LinComb3Arr (2 ^ k) c0 c1 c2 o0.a o1.a o2.a eqR h0 h1 h2 heq]
    calc (c0 * MLE.innerProd o0.a eqR + c1 * MLE.innerProd o1.a eqR + c2 * MLE.innerProd o2.a eqR - vComb) - s0
        = (c0 * MLE.innerProd o0.a eqR + c1 * MLE.innerProd o1.a eqR + c2 * MLE.innerProd o2.a eqR -
            (c0 + c1 + c2) * vComb) - (c0 + c1 + c2) * s0 := by
            rw [hsum, one_mul, one_mul]
      _ = _ := by ring

lemma isAffine_y_sub {F : Type} [FieldModel F] {k : Nat} (y0 : F) :
    IsAffineOnLinOut (fun o : Stage4LinOut F k => o.y - y0) where
  comb2 c0 c1 o0 o1 hsum _ _ := by
    dsimp only [stage4LinComb2Out]
    calc c0 * o0.y + c1 * o1.y - y0 = c0 * o0.y + c1 * o1.y - (c0 + c1) * y0 := by rw [hsum, one_mul]
      _ = _ := by ring
  comb3 c0 c1 c2 o0 o1 o2 hsum _ _ _ := by
    dsimp only [stage4LinComb3Out]
    calc c0 * o0.y + c1 * o1.y + c2 * o2.y - y0 = c0 * o0.y + c1 * o1.y + c2 * o2.y - (c0 + c1 + c2) * y0 := by
            rw [hsum, one_mul]
      _ = _ := by ring

lemma stage4LinComb2Out_affine_zero_iff {F : Type} [FieldModel F] {k : Nat}
    {f : Stage4LinOut F k → F} (hf : IsAffineOnLinOut f)
    (o0 o1 : Stage4LinOut F k) (h0 : o0.a.size = 2 ^ k) (h1 : o1.a.size = 2 ^ k)
    (hc0 : o0.cInv ≠ 0) (hne : o0.cInv ≠ o1.cInv) :
    let invD := (o1.cInv - o0.cInv)⁻¹
    let o := stage4LinComb2Out (o1.cInv * invD) o0 (-(o0.cInv * invD)) o1
    f o = 0 ↔ f o1 - (f o0 / o0.cInv) * o1.cInv = 0 := by
  intro invD o
  have hdiff : o1.cInv - o0.cInv ≠ 0 := sub_ne_zero.mpr hne.symm
  have hsum : o1.cInv * invD + -(o0.cInv * invD) = 1 := by
    dsimp only [invD]
    calc o1.cInv * (o1.cInv - o0.cInv)⁻¹ + -(o0.cInv * (o1.cInv - o0.cInv)⁻¹)
        = (o1.cInv - o0.cInv) * (o1.cInv - o0.cInv)⁻¹ := by ring
      _ = 1 := mul_inv_cancel₀ hdiff
  rw [hf.comb2 _ _ o0 o1 hsum h0 h1]
  have hinvNe : invD ≠ 0 := inv_ne_zero hdiff
  have hEq : o1.cInv * invD * f o0 + -(o0.cInv * invD) * f o1 =
      -(o0.cInv * invD) * (f o1 - (f o0 / o0.cInv) * o1.cInv) := by
    have hmul : o0.cInv * (f o0 / o0.cInv) = f o0 := mul_div_cancel₀ _ hc0
    calc o1.cInv * invD * f o0 + -(o0.cInv * invD) * f o1
        = o1.cInv * invD * (o0.cInv * (f o0 / o0.cInv)) + -(o0.cInv * invD) * f o1 := by rw [hmul]
      _ = -(o0.cInv * invD) * (f o1 - (f o0 / o0.cInv) * o1.cInv) := by ring
  rw [hEq, mul_eq_zero]
  have hneF : -(o0.cInv * invD) ≠ 0 := neg_ne_zero.mpr (mul_ne_zero hc0 hinvNe)
  simp [hneF]

lemma stage4LinComb3Out_affine_zero_iff {F : Type} [FieldModel F] {k : Nat}
    {f : Stage4LinOut F k → F} (hf : IsAffineOnLinOut f)
    (j : Fin k) (o0 o1 o2 : Stage4LinOut F k)
    (h0 : o0.a.size = 2 ^ k) (h1 : o1.a.size = 2 ^ k) (h2 : o2.a.size = 2 ^ k)
    (hdet01 : o0.uL j * o1.uR j - o1.uL j * o0.uR j ≠ 0)
    (hdet : (o1.uL j * o2.uR j - o2.uL j * o1.uR j) +
            (o2.uL j * o0.uR j - o0.uL j * o2.uR j) +
            (o0.uL j * o1.uR j - o1.uL j * o0.uR j) ≠ 0) :
    let x0 := o0.uL j; let y0 := o0.uR j
    let x1 := o1.uL j; let y1 := o1.uR j
    let x2 := o2.uL j; let y2 := o2.uR j
    let det01 := x0 * y1 - x1 * y0
    let det12 := x1 * y2 - x2 * y1
    let det20 := x2 * y0 - x0 * y2
    let invDet := (det12 + det20 + det01)⁻¹
    let o := stage4LinComb3Out (det12 * invDet) o0 (det20 * invDet) o1 (det01 * invDet) o2
    f o = 0 ↔
      f o2 - ((y1 * f o0 - y0 * f o1) / det01) * o2.uL j -
        ((x0 * f o1 - x1 * f o0) / det01) * o2.uR j = 0 := by
  intro x0 y0 x1 y1 x2 y2 det01 det12 det20 invDet o
  have hsum : det12 * invDet + det20 * invDet + det01 * invDet = 1 := by
    dsimp only [invDet]
    calc det12 * (det12 + det20 + det01)⁻¹ + det20 * (det12 + det20 + det01)⁻¹ +
          det01 * (det12 + det20 + det01)⁻¹
        = (det12 + det20 + det01) * (det12 + det20 + det01)⁻¹ := by ring
      _ = 1 := mul_inv_cancel₀ hdet
  rw [hf.comb3 _ _ _ o0 o1 o2 hsum h0 h1 h2]
  have hinvNe : invDet ≠ 0 := inv_ne_zero hdet
  have hEq : det12 * invDet * f o0 + det20 * invDet * f o1 + det01 * invDet * f o2 =
      (det01 * invDet) * (f o2 - ((y1 * f o0 - y0 * f o1) / det01) * x2 -
        ((x0 * f o1 - x1 * f o0) / det01) * y2) := by
    have hm1 : det01 * ((y1 * f o0 - y0 * f o1) / det01) = y1 * f o0 - y0 * f o1 := mul_div_cancel₀ _ hdet01
    have hm2 : det01 * ((x0 * f o1 - x1 * f o0) / det01) = x0 * f o1 - x1 * f o0 := mul_div_cancel₀ _ hdet01
    calc det12 * invDet * f o0 + det20 * invDet * f o1 + det01 * invDet * f o2
        = invDet * (det01 * f o2 - (y1 * f o0 - y0 * f o1) * x2 - (x0 * f o1 - x1 * f o0) * y2) := by
            dsimp only [det12, det20]; ring
      _ = invDet * (det01 * f o2 - (det01 * ((y1 * f o0 - y0 * f o1) / det01)) * x2 -
            (det01 * ((x0 * f o1 - x1 * f o0) / det01)) * y2) := by rw [hm1, hm2]
      _ = (det01 * invDet) * (f o2 - ((y1 * f o0 - y0 * f o1) / det01) * x2 -
            ((x0 * f o1 - x1 * f o0) / det01) * y2) := by ring
  rw [hEq, mul_eq_zero]
  have hneF : det01 * invDet ≠ 0 := mul_ne_zero hdet01 hinvNe
  simp [hneF, x2, y2]

/-! ### Section 4B: Support Invariants & Verifier-Order Cutoff -/

lemma support_eq_of_evalDistEq {α : Type} {oa ob : ProbComp α} (h : oa =ᵈ ob) :
    support oa = support ob := by
  ext x
  have h1 : Pr{let y ← oa}[y = x] = Pr{let y ← ob}[y = x] := prEvent_congr h (fun y => y = x)
  constructor <;> intro hx
  · by_contra hnot
    have h0 : Pr{let y ← ob}[y = x] = 0 := (prEvent_eq_zero_iff ob (fun y => y = x)).mpr fun y hy heq => hnot (heq ▸ hy)
    rw [h0] at h1
    exact ((prEvent_eq_zero_iff oa (fun y => y = x)).mp h1) x hx rfl
  · by_contra hnot
    have h0 : Pr{let y ← oa}[y = x] = 0 := (prEvent_eq_zero_iff oa (fun y => y = x)).mpr fun y hy heq => hnot (heq ▸ hy)
    rw [h0] at h1
    exact ((prEvent_eq_zero_iff ob (fun y => y = x)).mp h1.symm) x hx rfl

lemma support_firstSuccessRun_subset {α : Type} (trial : ProbComp (Option α × Nat)) :
    ∀ B x, x ∈ support (attemptRun trial B) →
      x.1 = none ∨ ∃ y ∈ support trial, y.1 = x.1 := by
  intro B
  induction B with
  | zero =>
      intro x hx
      simp only [attemptRun, support_pure, Set.mem_singleton_iff] at hx
      subst hx; exact Or.inl rfl
  | succ B ih =>
      intro x hx
      dsimp only [attemptRun] at hx
      rw [mem_support_bind_iff] at hx
      obtain ⟨y, hy, hx'⟩ := hx
      cases hy1 : y.1 with
      | some a =>
          simp only [hy1, support_pure, Set.mem_singleton_iff] at hx'
          subst hx'
          exact Or.inr ⟨y, hy, hy1⟩
      | none =>
          simp only [hy1, mem_support_bind_iff] at hx'
          obtain ⟨z, hz, hxEq⟩ := hx'
          rw [support_pure, Set.mem_singleton_iff] at hxEq
          subst hxEq
          rcases ih z hz with hzN | ⟨w, hw, hwEq⟩
          · exact Or.inl hzN
          · exact Or.inr ⟨w, hw, hwEq⟩

lemma stage4SolveBase_size {F Proj : Type} [FieldModel F] {k : Nat}
    (decode : Stage4View Proj → Option (DecodedStage4 F k))
    (v : Stage4View Proj) (o : Stage4LinOut F k)
    (h : stage4SolveBase decode v = some o) :
    o.a.size = 2 ^ k ∧ o.cInv ≠ 0 ∧
    ∃ sp, decode v = some sp ∧ sp.c ≠ 0 ∧ sp.rU.size = k ∧ listStrictlyInc sp.slotsThroughC = true ∧
      o.cInv = sp.c⁻¹ ∧
      (∀ j : Fin k, o.uL j = sp.us j * sp.us j ∧ o.uR j = (sp.us j)⁻¹ * (sp.us j)⁻¹) ∧
      o.y = (MLE.innerProd o.a (EqPoly.evals sp.rU) - (sp.wU + sp.alpha * sp.eU)) * sp.w := by
  dsimp only [stage4SolveBase] at h
  cases hd : decode v with
  | none => simp [hd] at h
  | some sp =>
      simp only [hd, bind, Option.bind] at h
      by_cases hbad : (sp.c == 0 || sp.rU.size != k || !listStrictlyInc sp.slotsThroughC) = true
      · rw [ite_eq_left hbad] at h; cases h
      · rw [ite_eq_right hbad] at h
        injection h with ho
        subst ho
        simp only [Bool.or_eq_true, beq_iff_eq, bne_iff_ne, ne_eq, Bool.not_eq_true',
          not_or, not_not, Bool.not_eq_false] at hbad
        refine ⟨by simp, inv_ne_zero hbad.1.1, sp, rfl, hbad.1.1, hbad.1.2, hbad.2, rfl,
          fun j => ⟨rfl, rfl⟩, rfl⟩

lemma stage4SolveC_support_spec {F Full Proj : Type} [FieldModel F] {k : Nat}
    {progDet : OracleComp Sha256ROSpec (Option (Full × Proj × List ByteArray))}
    (decode : Stage4View Proj → Option (DecodedStage4 F k))
    (N_max B : Nat) (v0 : Stage4View Proj) (x : Option (Stage4LinOut F k) × Nat) (o : Stage4LinOut F k)
    (hx : x ∈ support (evalPureRew progDet N_max (stage4SolveC decode B v0))) (ho : x.1 = some o) :
    o.a.size = 2 ^ k ∧
    ∃ sp0, decode v0 = some sp0 ∧ sp0.cSlot < v0.2.2.length ∧ listStrictlyInc sp0.slotsThroughC = true := by
  dsimp only [stage4SolveC] at hx
  cases hd : decode v0 with
  | none =>
      simp only [hd, evalPureRew_pure, support_pure, Set.mem_singleton_iff] at hx
      subst hx; simp at ho
  | some sp0 =>
      simp only [hd] at hx
      split_ifs at hx with hbad
      · simp only [evalPureRew_pure, support_pure, Set.mem_singleton_iff] at hx
        subst hx; simp at ho
      · simp only [Bool.not_eq_true', Bool.and_eq_false_iff, decide_eq_false_iff_not, not_or, not_not,
          Bool.not_eq_false] at hbad
        cases hb0 : stage4SolveBase decode v0 with
        | none =>
            simp only [hb0, evalPureRew_pure, support_pure, Set.mem_singleton_iff] at hx
            subst hx; simp at ho
        | some o0 =>
            simp only [hb0, evalPureRew_bind, evalPureRew_firstSuccess, mem_support_bind_iff] at hx
            obtain ⟨y, _, hx'⟩ := hx
            cases hy1 : y.1 with
            | none =>
                simp only [hy1, evalPureRew_pure, support_pure, Set.mem_singleton_iff] at hx'
                rcases hx' with ⟨_, rfl, hxEq⟩; subst hxEq; simp at ho
            | some o1 =>
                simp only [hy1] at hx'
                split_ifs at hx' with heq
                · simp only [evalPureRew_pure, support_pure, Set.mem_singleton_iff] at hx'
                  rcases hx' with ⟨_, rfl, hxEq⟩; subst hxEq; simp at ho
                · simp only [evalPureRew_pure, support_pure, Set.mem_singleton_iff] at hx'
                  rcases hx' with ⟨_, rfl, hxEq⟩; subst hxEq
                  simp only [Option.some.injEq] at ho
                  subst ho
                  exact ⟨by simp [stage4LinComb2Out, stage4LinComb2Arr], sp0, rfl, hbad.1, hbad.2⟩

lemma stage4SolveU_support_size {F Full Proj : Type} [FieldModel F] {k : Nat}
    {progDet : OracleComp Sha256ROSpec (Option (Full × Proj × List ByteArray))}
    (decode : Stage4View Proj → Option (DecodedStage4 F k))
    (N_max B : Nat) :
    ∀ (rem : Nat) (v0 : Stage4View Proj) (x : Option (Stage4LinOut F k) × Nat) (o : Stage4LinOut F k),
      x ∈ support (evalPureRew progDet N_max (stage4SolveU decode B rem v0)) → x.1 = some o →
      o.a.size = 2 ^ k ∧
      ∃ sp0, decode v0 = some sp0 ∧ listStrictlyInc sp0.slotsThroughC = true ∧
        (rem = 0 → sp0.cSlot < v0.2.2.length) ∧
        (∀ hlt : 0 < rem ∧ rem ≤ k, sp0.uSlots ⟨k - rem, by omega⟩ < v0.2.2.length) := by
  intro rem
  induction rem with
  | zero =>
      intro v0 x o hx ho
      obtain ⟨hsz, sp0, hd, hlt, hinc⟩ := stage4SolveC_support_spec decode N_max B v0 x o hx ho
      exact ⟨hsz, sp0, hd, hinc, fun _ => hlt, fun h => by omega⟩
  | succ rem' ih =>
      intro v0 x o hx ho
      dsimp only [stage4SolveU] at hx
      split_ifs at hx with hltK
      · cases hd : decode v0 with
        | none =>
            simp only [hd, evalPureRew_pure, support_pure, Set.mem_singleton_iff] at hx
            subst hx; simp at ho
        | some sp0 =>
            simp only [hd] at hx
            split_ifs at hx with hbad
            · simp only [evalPureRew_pure, support_pure, Set.mem_singleton_iff] at hx
              subst hx; simp at ho
            · simp only [Bool.not_eq_true', Bool.and_eq_false_iff, decide_eq_false_iff_not, not_or, not_not,
                Bool.not_eq_false] at hbad
              rw [evalPureRew_bind, mem_support_bind_iff] at hx
              obtain ⟨x0, hx0, hx'⟩ := hx
              cases hx01 : x0.1 with
              | none =>
                  simp only [hx01, evalPureRew_pure, pure_bind, support_pure, Set.mem_singleton_iff] at hx'
                  rw [hx'] at ho; simp at ho
              | some o0 =>
                  have hIH0 := ih v0 x0 o0 hx0 hx01
                  rcases hIH0 with ⟨_, sp0', hd', hincC, _, _⟩
                  have hspEq : sp0' = sp0 := Option.some.inj (hd'.symm.trans hd)
                  rcases hspEq with rfl
                  simp only [hx01] at hx'
                  rw [mem_support_bind_iff] at hx'
                  obtain ⟨x12, hx12, hxEq⟩ := hx'
                  rw [support_pure, Set.mem_singleton_iff] at hxEq
                  have ho12 : x12.1 = some o := by simpa [hxEq] using ho
                  rw [evalPureRew_bind, evalPureRew_firstSuccess, mem_support_bind_iff] at hx12
                  obtain ⟨y1, _, hx2⟩ := hx12
                  cases hy11 : y1.1 with
                  | none =>
                      simp only [hy11, evalPureRew_pure, pure_bind, support_pure, Set.mem_singleton_iff] at hx2
                      rw [hx2] at ho12; simp at ho12
                  | some o1 =>
                      simp only [hy11] at hx2
                      split_ifs at hx2 with hdet01
                      · simp only [evalPureRew_pure, pure_bind, support_pure, Set.mem_singleton_iff] at hx2
                        rw [hx2] at ho12; simp at ho12
                      · rw [mem_support_bind_iff] at hx2
                        obtain ⟨x3, hx3, hxEq2⟩ := hx2
                        rw [support_pure, Set.mem_singleton_iff] at hxEq2
                        have ho3 : x3.1 = some o := by simpa [hxEq2] using ho12
                        rw [evalPureRew_bind, evalPureRew_firstSuccess, mem_support_bind_iff] at hx3
                        obtain ⟨y2, _, hx4⟩ := hx3
                        cases hy21 : y2.1 with
                        | none =>
                            simp only [hy21, evalPureRew_pure, pure_bind, support_pure, Set.mem_singleton_iff] at hx4
                            rw [hx4] at ho3; simp at ho3
                        | some o2 =>
                            simp only [hy21] at hx4
                            split_ifs at hx4 with hdet
                            · simp only [evalPureRew_pure, pure_bind, support_pure, Set.mem_singleton_iff] at hx4
                              rw [hx4] at ho3; simp at ho3
                            · simp only [evalPureRew_pure, pure_bind, support_pure, Set.mem_singleton_iff] at hx4
                              rw [hx4] at ho3
                              simp only [Option.some.injEq] at ho3
                              subst ho3
                              refine ⟨by simp [stage4LinComb3Out, stage4LinComb3Arr], sp0', rfl, hincC,
                                fun h => by omega, fun h => ?_⟩
                              have hfin : (⟨k - (rem' + 1), by omega⟩ : Fin k) = ⟨k - 1 - rem', by omega⟩ :=
                                Fin.ext (by dsimp only; omega)
                              rw [hfin]; exact hbad.1
      · simp only [evalPureRew_pure, support_pure, Set.mem_singleton_iff] at hx
        subst hx; simp at ho

lemma stage4SolveW_support_spec {F Full Proj : Type} [FieldModel F] {k : Nat}
    {progDet : OracleComp Sha256ROSpec (Option (Full × Proj × List ByteArray))}
    (decode : Stage4View Proj → Option (DecodedStage4 F k))
    (N_max B : Nat) (v0 : Stage4View Proj) (x : Option (Stage4Out F (2 ^ k)) × Nat)
    (hx : x ∈ support (evalPureRew progDet N_max (stage4SolveW decode B v0))) :
    (∀ w rW e rE, x.1 ≠ some (.splitWE w rW e rE)) ∧
    (∀ a r, x.1 = some (.single a r) →
      ∃ sp0, decode v0 = some sp0 ∧ a.size = 2 ^ k ∧ sp0.rU.size = k ∧
        listStrictlyInc sp0.slotsThroughC = true ∧
        MLE.innerProd a (EqPoly.evals sp0.rU) = sp0.wU + sp0.alpha * sp0.eU) := by
  dsimp only [stage4SolveW] at hx
  cases hd : decode v0 with
  | none =>
      simp only [hd, evalPureRew_pure, support_pure, Set.mem_singleton_iff] at hx
      subst hx; simp
  | some sp0 =>
      simp only [hd] at hx
      split_ifs at hx with hbad
      · simp only [evalPureRew_pure, support_pure, Set.mem_singleton_iff] at hx
        subst hx; simp
      · simp only [Bool.not_eq_true', Bool.and_eq_false_iff, decide_eq_false_iff_not, beq_iff_eq, not_or, not_not,
          Bool.not_eq_false] at hbad
        rw [evalPureRew_bind, mem_support_bind_iff] at hx
        obtain ⟨x0, hx0, hx'⟩ := hx
        cases hx01 : x0.1 with
        | none =>
            simp only [hx01, evalPureRew_pure, pure_bind, support_pure, Set.mem_singleton_iff] at hx'
            rw [hx']; simp
        | some o0 =>
            have hSz0 := stage4SolveU_support_size decode N_max B k v0 x0 o0 hx0 hx01
            rcases hSz0 with ⟨ha0Sz, sp0', hd', hincC, _, _⟩
            have hspEq : sp0' = sp0 := Option.some.inj (hd'.symm.trans hd)
            rcases hspEq with rfl
            simp only [hx01] at hx'
            rw [mem_support_bind_iff] at hx'
            obtain ⟨z, hz, hxEq⟩ := hx'
            rw [support_pure, Set.mem_singleton_iff] at hxEq
            rw [hxEq]; dsimp only
            split_ifs at hz with hok0
            · simp only [evalPureRew_pure, support_pure, Set.mem_singleton_iff] at hz
              subst hz
              simp only [Bool.and_eq_true, beq_iff_eq] at hok0
              refine ⟨(fun _ _ _ _ h => by cases h), fun a r h => ?_⟩
              injection h with hs; injection hs with ha hr; subst ha hr
              exact ⟨sp0', rfl, ha0Sz, hbad.1.2, hincC, hok0.2⟩
            · rw [evalPureRew_bind, evalPureRew_firstSuccess, mem_support_bind_iff] at hz
              obtain ⟨y1, _, hz'⟩ := hz
              cases hy1 : y1.1 with
              | none =>
                  simp only [hy1, evalPureRew_pure, pure_bind, support_pure, Set.mem_singleton_iff] at hz'
                  rw [hz']; simp
              | some o1 =>
                  simp only [hy1] at hz'
                  split_ifs at hz'
                  · simp only [evalPureRew_pure, pure_bind, support_pure, Set.mem_singleton_iff] at hz'
                    rw [hz']; simp
                  · simp only [evalPureRew_pure, pure_bind, support_pure, Set.mem_singleton_iff] at hz'
                    rw [hz']; simp

lemma stage4SolveAlpha_support_spec {F Full Proj : Type} [FieldModel F] {k : Nat}
    {progDet : OracleComp Sha256ROSpec (Option (Full × Proj × List ByteArray))}
    (decode : Stage4View Proj → Option (DecodedStage4 F k))
    (N_max B : Nat) (v0 : Stage4View Proj) (x : Option (Stage4Out F (2 ^ k)) × Nat)
    (hx : x ∈ support (evalPureRew progDet N_max (stage4SolveAlpha decode B v0))) :
    (∀ a r, x.1 ≠ some (.single a r)) ∧
    (∀ w rW e rE, x.1 = some (.splitWE w rW e rE) → w.size = 2 ^ k ∧ e.size = 2 ^ k) := by
  dsimp only [stage4SolveAlpha] at hx
  cases hd : decode v0 with
  | none =>
      simp only [hd, evalPureRew_pure, support_pure, Set.mem_singleton_iff] at hx
      subst hx; simp
  | some sp0 =>
      simp only [hd] at hx
      split_ifs at hx
      · simp only [evalPureRew_pure, support_pure, Set.mem_singleton_iff] at hx
        subst hx; simp
      · rw [evalPureRew_bind, mem_support_bind_iff] at hx
        obtain ⟨x0, _, hx'⟩ := hx
        cases hx01 : x0.1 with
        | none =>
            simp only [hx01, evalPureRew_pure, pure_bind, support_pure, Set.mem_singleton_iff] at hx'
            rw [hx']; simp
        | some out0 =>
            cases out0 with
            | dlr d =>
                simp only [hx01, evalPureRew_pure, pure_bind, support_pure, Set.mem_singleton_iff] at hx'
                rw [hx']; simp
            | splitWE _ _ _ _ =>
                simp only [hx01, evalPureRew_pure, pure_bind, support_pure, Set.mem_singleton_iff] at hx'
                rw [hx']; simp
            | single a0 r0 =>
                simp only [hx01] at hx'
                rw [mem_support_bind_iff] at hx'
                obtain ⟨z, hz, hxEq⟩ := hx'
                rw [support_pure, Set.mem_singleton_iff] at hxEq
                rw [hxEq]; dsimp only
                rw [evalPureRew_bind, evalPureRew_firstSuccess, mem_support_bind_iff] at hz
                obtain ⟨y1, _, hz'⟩ := hz
                cases hy1 : y1.1 with
                | none =>
                    simp only [hy1, evalPureRew_pure, pure_bind, support_pure, Set.mem_singleton_iff] at hz'
                    rw [hz']; simp
                | some p1 =>
                    rcases p1 with ⟨alpha1, out1⟩
                    cases out1 with
                    | dlr d =>
                        simp only [hy1, evalPureRew_pure, pure_bind, support_pure, Set.mem_singleton_iff] at hz'
                        rw [hz']; simp
                    | splitWE _ _ _ _ =>
                        simp only [hy1, evalPureRew_pure, pure_bind, support_pure, Set.mem_singleton_iff] at hz'
                        rw [hz']; simp
                    | single a1 r1 =>
                        simp only [hy1] at hz'
                        split_ifs at hz'
                        · simp only [evalPureRew_pure, pure_bind, support_pure, Set.mem_singleton_iff] at hz'
                          rw [hz']; simp
                        · simp only [evalPureRew_pure, pure_bind, support_pure, Set.mem_singleton_iff] at hz'
                          rw [hz']
                          refine ⟨(fun _ _ h => by cases h), fun w rW e rE h => ?_⟩
                          injection h with hs; injection hs with hw _ he _
                          subst hw he; simp

/-! ### Section 4C: Chain Helpers, Verifier-Order Cutoff & Universal Affine-Vector Descent -/

lemma chainThroughU_length {F : Type} {k : Nat} (sp : DecodedStage4 F k) (j : Fin k) :
    (sp.chainThroughU j).length = j.val + 2 := by
  simp [DecodedStage4.chainThroughU]

lemma chainThroughC_length {F : Type} {k : Nat} (sp : DecodedStage4 F k) :
    sp.chainThroughC.length = k + 2 := by
  simp [DecodedStage4.chainThroughC]

lemma chainThroughU_getElem_zero {F : Type} {k : Nat} (sp : DecodedStage4 F k) (j : Fin k) :
    (sp.chainThroughU j)[0]'(by rw [chainThroughU_length]; omega) = sp.wSlot := rfl

lemma chainThroughU_getElem_succ {F : Type} {k : Nat} (sp : DecodedStage4 F k) (j : Fin k)
    (i : Nat) (hi : i ≤ j.val) :
    (sp.chainThroughU j)[i + 1]'(by rw [chainThroughU_length]; omega) = sp.uSlots ⟨i, by omega⟩ := by
  simp [DecodedStage4.chainThroughU]

lemma chainThroughC_getElem_zero {F : Type} {k : Nat} (sp : DecodedStage4 F k) :
    sp.chainThroughC[0]'(by rw [chainThroughC_length]; omega) = sp.wSlot := rfl

lemma chainThroughC_getElem_u {F : Type} {k : Nat} (sp : DecodedStage4 F k) (i : Fin k) :
    sp.chainThroughC[i.val + 1]'(by rw [chainThroughC_length]; omega) = sp.uSlots i := by
  simp [DecodedStage4.chainThroughC, List.getElem_append_left, i.isLt]

lemma chainThroughC_getElem_last {F : Type} {k : Nat} (sp : DecodedStage4 F k) :
    sp.chainThroughC[k + 1]'(by rw [chainThroughC_length]; omega) = sp.cSlot := by
  simp [DecodedStage4.chainThroughC, List.getElem_append_right]

lemma chainThroughU_dropLast_of_succ {F : Type} {k : Nat} (sp : DecodedStage4 F k)
    (j : Nat) (hj : j + 1 < k) :
    (sp.chainThroughU ⟨j + 1, hj⟩).dropLast = sp.chainThroughU ⟨j, by omega⟩ := by
  apply List.ext_getElem
  · simp [chainThroughU_length]
  · intro i hi1 hi2
    rw [List.getElem_dropLast]
    cases i with
    | zero => rfl
    | succ i' =>
        simp only [chainThroughU_length] at hi2
        have hi' : i' ≤ j := by omega
        have hi'1 : i' ≤ j + 1 := by omega
        rw [chainThroughU_getElem_succ sp ⟨j + 1, hj⟩ i' hi'1,
          chainThroughU_getElem_succ sp ⟨j, by omega⟩ i' hi']

lemma chainThroughC_dropLast {F : Type} {k : Nat} (sp : DecodedStage4 F k) (hk : 1 ≤ k) :
    sp.chainThroughC.dropLast = sp.chainThroughU ⟨k - 1, by omega⟩ := by
  apply List.ext_getElem
  · simp [chainThroughC_length, chainThroughU_length]; omega
  · intro i hi1 hi2
    rw [List.getElem_dropLast]
    cases i with
    | zero => rfl
    | succ i' =>
        simp only [chainThroughU_length] at hi2
        have hi' : i' < k := by omega
        have hi'le : i' ≤ k - 1 := by omega
        rw [chainThroughC_getElem_u sp ⟨i', hi'⟩,
          chainThroughU_getElem_succ sp ⟨k - 1, by omega⟩ i' hi'le]

lemma listStrictlyInc_slotsThroughC_imp_uSlots_lt {F : Type} {k : Nat} (sp : DecodedStage4 F k)
    (h : listStrictlyInc sp.slotsThroughC = true) :
    (∀ i : Fin k, sp.wSlot < sp.uSlots i) ∧
    (∀ i j : Fin k, i.val < j.val → sp.uSlots i < sp.uSlots j) ∧
    (∀ i : Fin k, sp.uSlots i < sp.cSlot) ∧
    (∀ j : Fin k, listStrictlyInc (sp.slotsThroughU j) = true) ∧
    listStrictlyInc sp.slotsThroughW = true := by
  have hW : listStrictlyInc sp.slotsThroughW = true := by
    have h1 := listStrictlyInc_append_left (sp.slotsThroughW ++ (List.finRange k).map sp.uSlots) [sp.cSlot] h
    exact listStrictlyInc_append_left _ _ h1
  have hU : ∀ j : Fin k, listStrictlyInc (sp.slotsThroughU j) = true := fun j => by
    have h1 := listStrictlyInc_append_left (sp.slotsThroughW ++ (List.finRange k).map sp.uSlots) [sp.cSlot] h
    have hMapEq : (List.finRange k).map sp.uSlots =
        (List.finRange (j.val + 1)).map (fun i => sp.uSlots ⟨i.val, by omega⟩) ++
        ((List.finRange k).drop (j.val + 1)).map sp.uSlots := by
      apply List.ext_getElem
      · simp [Nat.add_sub_of_le (Nat.succ_le_of_lt j.isLt)]
      · intro t ht1 ht2
        by_cases hlt : t < j.val + 1
        · rw [List.getElem_append_left (by simp; omega)]
          simp
        · rw [List.getElem_append_right (by simp; omega)]
          simp only [List.length_map, List.length_finRange, List.getElem_map, List.getElem_finRange, List.getElem_drop]
          apply congrArg sp.uSlots
          exact Fin.ext (by simp; omega)
    have hPre : sp.slotsThroughW ++ (List.finRange k).map sp.uSlots =
        sp.slotsThroughU j ++ ((List.finRange k).drop (j.val + 1)).map sp.uSlots := by
      rw [hMapEq, ← List.append_assoc]; rfl
    rw [hPre] at h1
    exact listStrictlyInc_append_left _ _ h1
  set pLen := sp.slotsThroughAlpha.length
  have hWLen : sp.slotsThroughW.length = pLen + 1 := by simp [DecodedStage4.slotsThroughW, pLen]
  have hCLen : sp.slotsThroughC.length = pLen + 1 + k + 1 := by
    simp only [DecodedStage4.slotsThroughC, List.length_append, List.length_map, List.length_finRange,
      List.length_singleton, hWLen]
  have hGetW : sp.slotsThroughC[pLen]'(by rw [hCLen]; omega) = sp.wSlot := by
    change (sp.slotsThroughW ++ (List.finRange k).map sp.uSlots ++ [sp.cSlot])[pLen]'(by simp [hWLen]; omega) = sp.wSlot
    rw [List.getElem_append_left (by simp [hWLen]; omega), List.getElem_append_left (by rw [hWLen]; omega)]
    change (sp.slotsThroughAlpha ++ [sp.wSlot])[pLen]'(by simp [pLen]) = sp.wSlot
    rw [List.getElem_append_right (by simp [pLen])]
    simp [pLen]
  have hGetU : ∀ i : Fin k, sp.slotsThroughC[pLen + 1 + i.val]'(by rw [hCLen]; omega) = sp.uSlots i := fun i => by
    change (sp.slotsThroughW ++ (List.finRange k).map sp.uSlots ++ [sp.cSlot])[pLen + 1 + i.val]'(by simp [hWLen]) = sp.uSlots i
    rw [List.getElem_append_left (by simp [hWLen, i.isLt]), List.getElem_append_right (by rw [hWLen]; omega)]
    simp [hWLen]
  have hGetC : sp.slotsThroughC[pLen + 1 + k]'(by rw [hCLen]; omega) = sp.cSlot := by
    change (sp.slotsThroughW ++ (List.finRange k).map sp.uSlots ++ [sp.cSlot])[pLen + 1 + k]'(by simp [hWLen]) = sp.cSlot
    rw [List.getElem_append_right (by simp [hWLen])]
    have hidx : pLen + 1 + k - (sp.slotsThroughW ++ List.map sp.uSlots (List.finRange k)).length = 0 := by
      simp [hWLen]
    simp
  refine ⟨fun i => ?_, fun i j hij => ?_, fun i => ?_, hU, hW⟩
  · rw [← hGetW, ← hGetU i]
    exact listStrictlyInc_getElem_lt _ h (by rw [hCLen]; omega) (by rw [hCLen]; omega) (by omega)
  · rw [← hGetU i, ← hGetU j]
    exact listStrictlyInc_getElem_lt _ h (by rw [hCLen]; omega) (by rw [hCLen]; omega) (by omega)
  · rw [← hGetU i, ← hGetC]
    exact listStrictlyInc_getElem_lt _ h (by rw [hCLen]; omega) (by rw [hCLen]; omega) (by omega)

lemma listStrictlyInc_slotsThroughU_imp_lt {F : Type} {k : Nat} (sp : DecodedStage4 F k)
    (j : Fin k) (h : listStrictlyInc (sp.slotsThroughU j) = true) :
    (∀ i : Fin k, i.val ≤ j.val → sp.wSlot < sp.uSlots i) ∧
    (∀ i1 i2 : Fin k, i1.val < i2.val → i2.val ≤ j.val → sp.uSlots i1 < sp.uSlots i2) := by
  set pLen := sp.slotsThroughAlpha.length
  have hWLen : sp.slotsThroughW.length = pLen + 1 := by simp [DecodedStage4.slotsThroughW, pLen]
  have hULen : (sp.slotsThroughU j).length = pLen + 1 + (j.val + 1) := by
    simp only [DecodedStage4.slotsThroughU, List.length_append, List.length_map, List.length_finRange, hWLen]
  have hGetW : (sp.slotsThroughU j)[pLen]'(by rw [hULen]; omega) = sp.wSlot := by
    change (sp.slotsThroughW ++ (List.finRange (j.val + 1)).map (fun i => sp.uSlots ⟨i.val, by omega⟩))[pLen]'(by simp [hWLen]; omega) = sp.wSlot
    rw [List.getElem_append_left (by rw [hWLen]; omega)]
    change (sp.slotsThroughAlpha ++ [sp.wSlot])[pLen]'(by simp [pLen]) = sp.wSlot
    rw [List.getElem_append_right (by simp [pLen])]
    simp [pLen]
  have hGetU : ∀ (i : Fin k) (hi : i.val ≤ j.val),
      (sp.slotsThroughU j)[pLen + 1 + i.val]'(by rw [hULen]; omega) = sp.uSlots i := fun i hi => by
    change (sp.slotsThroughW ++ (List.finRange (j.val + 1)).map (fun t => sp.uSlots ⟨t.val, by omega⟩))[pLen + 1 + i.val]'(by simp [hWLen]; omega) = sp.uSlots i
    rw [List.getElem_append_right (by rw [hWLen]; omega)]
    simp [hWLen]
  refine ⟨fun i hi => ?_, fun i1 i2 h12 h2 => ?_⟩
  · rw [← hGetW, ← hGetU i hi]
    exact listStrictlyInc_getElem_lt _ h (by rw [hULen]; omega) (by rw [hULen]; omega) (by omega)
  · rw [← hGetU i1 (by omega), ← hGetU i2 h2]
    exact listStrictlyInc_getElem_lt _ h (by rw [hULen]; omega) (by rw [hULen]; omega) (by omega)

/-- Predicate on `(ch, pref)` testing whether `runPrefix` at slot `ch[j + 2]` has NOT yet
decided the expand seed at slot `ch[j + 1]`. -/
def isUndecidedStep {Full Proj : Type}
    (modLimbs : Limbs4)
    (progDet : OracleComp Sha256ROSpec (Option (Full × Proj × List ByteArray)))
    (ch : List Nat) (pref : List Digest32) (j : Nat) : Bool :=
  let bNext := ch.getD (j + 2) 0
  let bCur := ch.getD (j + 1) 0
  match runPrefix (pref.take bNext) progDet ∅ (fun _ => none) #[] with
  | Sum.inr ⟨_, _, cPre0, _, _⟩ => !stage4SeedDecided modLimbs true cPre0 (pref.getD bCur default)
  | Sum.inl _ => false

/-- Verifier-order cutoff: if `runPrefix (ω.take b_{j+1})` ALREADY decides `ω[b_j]`, then every
output `o` of `stage4SolveU (k - 1 - j) v0` has constant `o.uL j = (sp0.us j)^2` and
`o.uR j = (sp0.us j)⁻¹^2`. -/
lemma stage4SolveU_const_u_of_decided {F POut Full Proj : Type} [FieldModel F] [Fintype F] [DecidableEq F]
    {k Q N_max : Nat}
    {modLimbs : Limbs4} {ofCanonical : Limbs4 → F} {fallbackZero fallbackOne : F}
    {detProver : OracleComp Sha256ROSpec POut}
    {verif : POut → OracleComp Sha256ROSpec (Option (Full × Proj × List ByteArray))}
    {decode : Stage4View Proj → Option (DecodedStage4 F k)}
    (H : Stage4TraceHyp modLimbs ofCanonical fallbackZero fallbackOne detProver verif decode Q N_max)
    (B : Nat) (j : Fin k) (hj : j.val + 1 < k)
    (pref0 : List Digest32) (_hPref0Len : pref0.length ≤ N_max)
    (cPre0 : Sha256ROSpec.QueryCache) (q0 : ByteArray) (k0 : Digest32 → _) (b0 : ByteArray → Option Nat) (r0 : Array Digest32)
    (hrun0 : runPrefix pref0 (detProver >>= verif) ∅ (fun _ => none) #[] = Sum.inr ⟨q0, k0, cPre0, b0, r0⟩)
    (b_j : Nat) (hbjLt : b_j < pref0.length)
    (hDec0 : stage4SeedDecided modLimbs true cPre0 (pref0.getD b_j default) = true) :
    let uFix := stage4DecodeSeed modLimbs ofCanonical fallbackOne true cPre0 (pref0.getD b_j default)
    ∀ (rem : Nat), rem < k - j.val →
    ∀ (v : Stage4View Proj) (sp : DecodedStage4 F k),
      decode v = some sp →
      (∃ ω, ω.length = N_max ∧ runView (detProver >>= verif) ω = some v) →
      v.2.2.take pref0.length = pref0 →
      sp.uSlots j = b_j →
      (rem = 0 → pref0.length ≤ sp.cSlot) →
      (∀ hpos : 0 < rem, pref0.length ≤ sp.uSlots ⟨k - rem, by omega⟩) →
      ∀ x ∈ support (evalPureRew (detProver >>= verif) N_max (stage4SolveU decode B rem v)),
        ∀ o, x.1 = some o →
          o.uL j = uFix * uFix ∧ o.uR j = uFix⁻¹ * uFix⁻¹ := by
  intro uFix rem
  induction rem with
  | zero =>
      intro _ v sp hd ⟨ω, hωLen, hωRun⟩ hTakeP hbjEq hLeC _ x hx o ho
      have hBaseEq : ∀ (v' : Stage4View Proj) (sp' : DecodedStage4 F k) (o' : Stage4LinOut F k),
          (∃ ω', ω'.length = N_max ∧ runView (detProver >>= verif) ω' = some v') →
          v'.2.2.take pref0.length = pref0 → sp'.uSlots j = b_j →
          decode v' = some sp' → stage4SolveBase decode v' = some o' →
          o'.uL j = uFix * uFix ∧ o'.uR j = uFix⁻¹ * uFix⁻¹ := by
        intro v' sp' o' ⟨ω', hω'Len, hω'Run⟩ hT' hbj' hd' hbase'
        obtain ⟨_, _, sp'', hd'', _, _, hincC', _, huLR', _⟩ := stage4SolveBase_size decode v' o' hbase'
        have hspEq : sp'' = sp' := Option.some.inj (hd''.symm.trans hd')
        rcases hspEq with rfl
        obtain ⟨spT, hdT, _, _, _, _, _, _, _, hTraceU, _⟩ := H.hTrace ω' v' hω'Len hω'Run
        have hspEq2 : spT = sp'' := Option.some.inj (hdT.symm.trans hd')
        rcases hspEq2 with rfl
        have hIncUj := (listStrictlyInc_slotsThroughC_imp_uSlots_lt spT hincC').2.2.2.1 j
        have husEq := (hTraceU j hIncUj).1
        have hTakeAns := runView_ans_take_eq (detProver >>= verif) H.hQG hω'Len hω'Run
        have hPreLenV : pref0.length ≤ v'.2.2.length := by
          have : (v'.2.2.take pref0.length).length = pref0.length := by rw [hT']
          have hle := List.length_take_le' pref0.length v'.2.2
          omega
        have hωTake : ω'.take pref0.length = pref0 := by
          rw [← hTakeAns.2 pref0.length hPreLenV, hT']
        have hGetSeed : ω'.getD (spT.uSlots j) default = pref0.getD b_j default := by
          rw [hbj', ← hωTake]
          simp [List.getD_eq_getElem?_getD, List.getElem?_take_of_lt hbjLt]
        have hext : ∀ q val, cPre0 q = some val →
            (detEval (fun _ d => d) default ω' (detProver >>= verif) ∅ (fun _ => none) #[]).2.1 q = some val := by
          intro q val hqv
          have heq := detEval_eq_runPrefix pref0 (ω'.drop pref0.length) (detProver >>= verif)
            ∅ (fun _ => none) #[] (Nat.zero_le _)
          rw [hrun0] at heq
          dsimp only at heq
          have hApp : pref0 ++ ω'.drop pref0.length = ω' := by
            simpa [hωTake] using List.take_append_drop pref0.length ω'
          rw [hApp] at heq
          rw [heq.2.2]
          exact detEval_cache_mono ω' _ cPre0 b0 r0 q val hqv
        have huEq : spT.us j = uFix := by
          rw [husEq, hGetSeed]
          exact stage4DecodeSeed_eq_of_decided modLimbs ofCanonical fallbackOne true cPre0 _ hext _ hDec0
        rw [(huLR' j).1, (huLR' j).2, huEq]
        exact ⟨rfl, rfl⟩
      dsimp only [stage4SolveU, stage4SolveC] at hx
      rw [hd] at hx; dsimp only at hx
      split_ifs at hx with hbad
      · simp only [evalPureRew_pure, support_pure, Set.mem_singleton_iff] at hx
        subst hx; simp at ho
      · simp only [Bool.not_eq_true', Bool.and_eq_false_iff, decide_eq_false_iff_not, not_or, not_not,
          Bool.not_eq_false] at hbad
        cases hb0 : stage4SolveBase decode v with
        | none =>
            simp only [hb0, evalPureRew_pure, support_pure, Set.mem_singleton_iff] at hx
            subst hx; simp at ho
        | some o0 =>
            have ho0 := hBaseEq v sp o0 ⟨ω, hωLen, hωRun⟩ hTakeP hbjEq hd hb0
            simp only [hb0, evalPureRew_bind, evalPureRew_firstSuccess, mem_support_bind_iff] at hx
            obtain ⟨y, hy, hx'⟩ := hx
            cases hy1 : y.1 with
            | none =>
                simp only [hy1, evalPureRew_pure, support_pure, Set.mem_singleton_iff] at hx'
                rcases hx' with ⟨_, rfl, hxEq⟩; subst hxEq; simp at ho
            | some o1 =>
                simp only [hy1] at hx'
                split_ifs at hx' with heq
                · simp only [evalPureRew_pure, support_pure, Set.mem_singleton_iff] at hx'
                  rcases hx' with ⟨_, rfl, hxEq⟩; subst hxEq; simp at ho
                · simp only [evalPureRew_pure, support_pure, Set.mem_singleton_iff] at hx'
                  rcases hx' with ⟨_, rfl, hxEq⟩; subst hxEq
                  simp only [Option.some.injEq] at ho
                  subst ho
                  rcases support_firstSuccessRun_subset _ B y hy with hN | ⟨w, hw, hwEq⟩
                  · rw [hy1] at hN; cases hN
                  · have hTakeAns := runView_ans_take_eq (detProver >>= verif) H.hQG hωLen hωRun
                    have hbcLtN : sp.cSlot < N_max := lt_of_lt_of_le hbad.1 hTakeAns.1
                    have hPrefCLen : (v.2.2.take sp.cSlot).length = sp.cSlot :=
                      List.length_take_of_le (Nat.le_of_lt hbad.1)
                    have hRerun := evalPureRew_stage4RerunAt (detProver >>= verif) H.hQG hPrefCLen
                      (Nat.le_of_lt hbcLtN) (stage4OkC decode sp.cSlot sp.chainThroughC)
                      (fun v' => pure (stage4SolveBase decode v'))
                    rw [support_eq_of_evalDistEq hRerun] at hw
                    rw [mem_support_bind_iff] at hw
                    obtain ⟨tail, htail, hw''⟩ := hw
                    have hTLen := length_of_mem_support_sampleList _ tail htail
                    cases hr1 : runView (detProver >>= verif) (v.2.2.take sp.cSlot ++ tail) with
                    | none =>
                        simp only [hr1, support_pure, Set.mem_singleton_iff] at hw''
                        subst hw''; rw [hy1] at hwEq; cases hwEq
                    | some v1 =>
                        simp only [hr1] at hw''
                        split_ifs at hw'' with hok1
                        · simp only [evalPureRew_pure, support_map, support_pure, Set.mem_image, Set.mem_singleton_iff] at hw''
                          rcases hw'' with ⟨_, rfl, hwEq'⟩; subst hwEq'
                          have hbase1 : stage4SolveBase decode v1 = some o1 := by
                            simpa [hy1] using hwEq
                          have hLen1 : (v.2.2.take sp.cSlot ++ tail).length = N_max := by
                            rw [List.length_append, hPrefCLen, hTLen]; omega
                          dsimp only [stage4OkC] at hok1
                          cases hd1 : decode v1 with
                          | none => simp [hd1] at hok1
                          | some sp1 =>
                              simp only [hd1, Bool.and_eq_true, beq_iff_eq] at hok1
                              have hchEq : sp1.chainThroughC = sp.chainThroughC := hok1.2
                              have hbj1 : sp1.uSlots j = b_j := by
                                have h1 := congrArg (fun l : List Nat => l.getD (j.val + 1) 0) hchEq
                                have hg1 : sp1.chainThroughC.getD (j.val + 1) 0 = sp1.uSlots j := by
                                  rw [List.getD_eq_getElem?_getD,
                                    List.getElem?_eq_getElem (by rw [chainThroughC_length]; omega),
                                    Option.getD_some, chainThroughC_getElem_u]
                                have hg0 : sp.chainThroughC.getD (j.val + 1) 0 = sp.uSlots j := by
                                  rw [List.getD_eq_getElem?_getD,
                                    List.getElem?_eq_getElem (by rw [chainThroughC_length]; omega),
                                    Option.getD_some, chainThroughC_getElem_u]
                                rw [hg1, hg0] at h1; exact h1.trans hbjEq
                              have hTake1 := runView_ans_take_eq (detProver >>= verif) H.hQG hLen1 hr1
                              have hbc1 : sp.cSlot < v1.2.2.length := by
                                obtain ⟨spT1, hdT1, _, _, _, _, _, hbcT1, _, _, _⟩ := H.hTrace _ v1 hLen1 hr1
                                have : spT1 = sp1 := Option.some.inj (hdT1.symm.trans hd1)
                                subst this; rw [← hok1.1.1]; exact hbcT1
                              have hTakeP1 : v1.2.2.take pref0.length = pref0 := by
                                have hle := hLeC rfl
                                rw [hTake1.2 pref0.length (by omega), List.take_append_of_le_length (by omega),
                                  List.take_take, Nat.min_eq_left hle, hTakeP]
                              have ho1 := hBaseEq v1 sp1 o1 ⟨_, hLen1, hr1⟩ hTakeP1 hbj1 hd1 hbase1
                              have hne : o0.cInv ≠ o1.cInv := by simpa using heq
                              have hdiff : o1.cInv - o0.cInv ≠ 0 := sub_ne_zero.mpr hne.symm
                              have hsum : o1.cInv * (o1.cInv - o0.cInv)⁻¹ + -(o0.cInv * (o1.cInv - o0.cInv)⁻¹) = 1 := by
                                calc _ = (o1.cInv - o0.cInv) * (o1.cInv - o0.cInv)⁻¹ := by ring
                                  _ = 1 := mul_inv_cancel₀ hdiff
                              dsimp only [stage4LinComb2Out]
                              rw [ho0.1, ho0.2, ho1.1, ho1.2]
                              constructor
                              · calc _ = (o1.cInv * (o1.cInv - o0.cInv)⁻¹ + -(o0.cInv * (o1.cInv - o0.cInv)⁻¹)) * (uFix * uFix) := by ring
                                  _ = uFix * uFix := by rw [hsum, one_mul]
                              · calc _ = (o1.cInv * (o1.cInv - o0.cInv)⁻¹ + -(o0.cInv * (o1.cInv - o0.cInv)⁻¹)) * (uFix⁻¹ * uFix⁻¹) := by ring
                                  _ = uFix⁻¹ * uFix⁻¹ := by rw [hsum, one_mul]
                        · simp only [support_pure, Set.mem_singleton_iff] at hw''
                          subst hw''; rw [hy1] at hwEq; cases hwEq
  | succ rem' ih =>
      intro hremLt v sp hd ⟨ω, hωLen, hωRun⟩ hTakeP hbjEq _ hLeU x hx o ho
      have hremK : rem' < k := by omega
      let jCur : Fin k := ⟨k - 1 - rem', by omega⟩
      have hjLtCur : j.val < jCur.val := by dsimp only [jCur]; omega
      have hLeCur : pref0.length ≤ sp.uSlots jCur := by
        have hfin : (⟨k - (rem' + 1), by omega⟩ : Fin k) = jCur := Fin.ext (by dsimp only [jCur]; omega)
        rw [← hfin]; exact hLeU (Nat.succ_pos _)
      have hSubStep : ∀ (v' : Stage4View Proj) (sp' : DecodedStage4 F k) (x' : Option (Stage4LinOut F k) × Nat) (o' : Stage4LinOut F k),
          (∃ ω', ω'.length = N_max ∧ runView (detProver >>= verif) ω' = some v') →
          v'.2.2.take pref0.length = pref0 → sp'.uSlots j = b_j →
          pref0.length ≤ sp'.uSlots jCur →
          decode v' = some sp' →
          x' ∈ support (evalPureRew (detProver >>= verif) N_max (stage4SolveU decode B rem' v')) →
          x'.1 = some o' →
          o'.uL j = uFix * uFix ∧ o'.uR j = uFix⁻¹ * uFix⁻¹ := by
        intro v' sp' x' o' hEx' hT' hbj' hLeCur' hd' hx' ho'
        obtain ⟨_, sp'', hd'', hincC', _, _⟩ := stage4SolveU_support_size decode N_max B rem' v' x' o' hx' ho'
        have hspEq : sp'' = sp' := Option.some.inj (hd''.symm.trans hd')
        rcases hspEq with rfl
        have hOrd := listStrictlyInc_slotsThroughC_imp_uSlots_lt sp'' hincC'
        refine ih (by omega) v' sp'' hd' hEx' hT' hbj' ?_ ?_ x' hx' o' ho'
        · intro _; exact hLeCur'.trans (Nat.le_of_lt (hOrd.2.2.1 jCur))
        · intro hpos
          exact hLeCur'.trans (Nat.le_of_lt (hOrd.2.1 jCur ⟨k - rem', by omega⟩ (by dsimp only [jCur]; omega)))
      dsimp only [stage4SolveU] at hx
      rw [dite_eq_left hremK, hd] at hx; dsimp only at hx
      split_ifs at hx with hbad
      · simp only [evalPureRew_pure, support_pure, Set.mem_singleton_iff] at hx
        subst hx; simp at ho
      · simp only [Bool.not_eq_true', Bool.and_eq_false_iff, decide_eq_false_iff_not, not_or, not_not,
          Bool.not_eq_false] at hbad
        rw [evalPureRew_bind, mem_support_bind_iff] at hx
        obtain ⟨x0, hx0, hx'⟩ := hx
        cases hx01 : x0.1 with
        | none =>
            simp only [hx01, evalPureRew_pure, pure_bind, support_pure, Set.mem_singleton_iff] at hx'
            rw [hx'] at ho; simp at ho
        | some o0 =>
            have ho0 := hSubStep v sp x0 o0 ⟨ω, hωLen, hωRun⟩ hTakeP hbjEq hLeCur hd hx0 hx01
            simp only [hx01] at hx'
            rw [mem_support_bind_iff] at hx'
            obtain ⟨z1, hz1, hxEq⟩ := hx'
            rw [support_pure, Set.mem_singleton_iff] at hxEq
            have ho1' : z1.1 = some o := by simpa [hxEq] using ho
            rw [evalPureRew_bind, evalPureRew_firstSuccess, mem_support_bind_iff] at hz1
            obtain ⟨y1, hy1, hz2⟩ := hz1
            cases hy11 : y1.1 with
            | none =>
                simp only [hy11, evalPureRew_pure, pure_bind, support_pure, Set.mem_singleton_iff] at hz2
                rw [hz2] at ho1'; simp at ho1'
            | some o1 =>
                simp only [hy11] at hz2
                split_ifs at hz2 with hdet01
                · simp only [evalPureRew_pure, pure_bind, support_pure, Set.mem_singleton_iff] at hz2
                  rw [hz2] at ho1'; simp at ho1'
                · rw [mem_support_bind_iff] at hz2
                  obtain ⟨z2, hz2', hzEq⟩ := hz2
                  rw [support_pure, Set.mem_singleton_iff] at hzEq
                  have ho2' : z2.1 = some o := by simpa [hzEq] using ho1'
                  rw [evalPureRew_bind, evalPureRew_firstSuccess, mem_support_bind_iff] at hz2'
                  obtain ⟨y2, hy2, hz3⟩ := hz2'
                  cases hy21 : y2.1 with
                  | none =>
                      simp only [hy21, evalPureRew_pure, pure_bind, support_pure, Set.mem_singleton_iff] at hz3
                      rw [hz3] at ho2'; simp at ho2'
                  | some o2 =>
                      simp only [hy21] at hz3
                      split_ifs at hz3 with hdet
                      · simp only [evalPureRew_pure, pure_bind, support_pure, Set.mem_singleton_iff] at hz3
                        rw [hz3] at ho2'; simp at ho2'
                      · simp only [evalPureRew_pure, pure_bind, support_pure, Set.mem_singleton_iff] at hz3
                        rw [hz3] at ho2'
                        simp only [Option.some.injEq] at ho2'
                        subst ho2'
                        have hRerunO : ∀ (y : Option (Stage4LinOut F k) × Nat) (oy : Stage4LinOut F k),
                            y ∈ support (attemptRun (evalPureRew (detProver >>= verif) N_max
                              (stage4RerunAt (v.2.2.take (sp.uSlots jCur))
                                (stage4OkU decode jCur (sp.uSlots jCur) (sp.chainThroughU jCur))
                                (stage4SolveU decode B rem'))) B) →
                            y.1 = some oy → oy.uL j = uFix * uFix ∧ oy.uR j = uFix⁻¹ * uFix⁻¹ := by
                          intro y oy hy hoy
                          rcases support_firstSuccessRun_subset _ B y hy with hN | ⟨w, hw, hwEq⟩
                          · rw [hoy] at hN; cases hN
                          · have hTakeAns := runView_ans_take_eq (detProver >>= verif) H.hQG hωLen hωRun
                            have hbLtN : sp.uSlots jCur < N_max := lt_of_lt_of_le hbad.1 hTakeAns.1
                            have hPrefLen : (v.2.2.take (sp.uSlots jCur)).length = sp.uSlots jCur :=
                              List.length_take_of_le (Nat.le_of_lt hbad.1)
                            have hRerun := evalPureRew_stage4RerunAt (detProver >>= verif) H.hQG hPrefLen
                              (Nat.le_of_lt hbLtN) (stage4OkU decode jCur (sp.uSlots jCur) (sp.chainThroughU jCur))
                              (stage4SolveU decode B rem')
                            rw [support_eq_of_evalDistEq hRerun] at hw
                            rw [mem_support_bind_iff] at hw
                            obtain ⟨tail, htail, hw''⟩ := hw
                            have hTLen := length_of_mem_support_sampleList _ tail htail
                            cases hr1 : runView (detProver >>= verif) (v.2.2.take (sp.uSlots jCur) ++ tail) with
                            | none =>
                                simp only [hr1, support_pure, Set.mem_singleton_iff] at hw''
                                subst hw''; rw [hoy] at hwEq; cases hwEq
                            | some v1 =>
                                simp only [hr1] at hw''
                                split_ifs at hw'' with hok1
                                · simp only [support_map, Set.mem_image] at hw''
                                  obtain ⟨q, hq, hwEq'⟩ := hw''
                                  subst hwEq'
                                  have hq1 : q.1 = some oy := by simpa [hoy] using hwEq
                                  have hLen1 : (v.2.2.take (sp.uSlots jCur) ++ tail).length = N_max := by
                                    rw [List.length_append, hPrefLen, hTLen]; omega
                                  dsimp only [stage4OkU] at hok1
                                  cases hd1 : decode v1 with
                                  | none => simp [hd1] at hok1
                                  | some sp1 =>
                                      simp only [hd1, Bool.and_eq_true, beq_iff_eq] at hok1
                                      have hchEq : sp1.chainThroughU jCur = sp.chainThroughU jCur := hok1.2
                                      have hbj1 : sp1.uSlots j = b_j := by
                                        have h1 := congrArg (fun l : List Nat => l.getD (j.val + 1) 0) hchEq
                                        have hg1 : (sp1.chainThroughU jCur).getD (j.val + 1) 0 = sp1.uSlots j := by
                                          rw [List.getD_eq_getElem?_getD,
                                            List.getElem?_eq_getElem (by rw [chainThroughU_length]; omega),
                                            Option.getD_some, chainThroughU_getElem_succ sp1 jCur j.val (by omega)]
                                        have hg0 : (sp.chainThroughU jCur).getD (j.val + 1) 0 = sp.uSlots j := by
                                          rw [List.getD_eq_getElem?_getD,
                                            List.getElem?_eq_getElem (by rw [chainThroughU_length]; omega),
                                            Option.getD_some, chainThroughU_getElem_succ sp jCur j.val (by omega)]
                                        rw [hg1, hg0] at h1; exact h1.trans hbjEq
                                      have hTake1 := runView_ans_take_eq (detProver >>= verif) H.hQG hLen1 hr1
                                      have hb1Lt : sp.uSlots jCur < v1.2.2.length := by
                                        obtain ⟨spT1, hdT1, _, _, _, _, huLt1, _, _, _, _⟩ := H.hTrace _ v1 hLen1 hr1
                                        have : spT1 = sp1 := Option.some.inj (hdT1.symm.trans hd1)
                                        subst this; rw [← hok1.1.1]; exact huLt1 jCur
                                      have hTakeP1 : v1.2.2.take pref0.length = pref0 := by
                                        rw [hTake1.2 pref0.length (by omega), List.take_append_of_le_length (by omega),
                                          List.take_take, Nat.min_eq_left hLeCur, hTakeP]
                                      exact hSubStep v1 sp1 q oy ⟨_, hLen1, hr1⟩ hTakeP1 hbj1
                                        (hok1.1.1 ▸ hLeCur) hd1 hq hq1
                                · simp only [support_pure, Set.mem_singleton_iff] at hw''
                                  subst hw''; rw [hoy] at hwEq; cases hwEq
                        have ho1 := hRerunO y1 o1 hy1 hy11
                        have ho2 := hRerunO y2 o2 hy2 hy21
                        set det01 := o0.uL jCur * o1.uR jCur - o1.uL jCur * o0.uR jCur
                        set det12 := o1.uL jCur * o2.uR jCur - o2.uL jCur * o1.uR jCur
                        set det20 := o2.uL jCur * o0.uR jCur - o0.uL jCur * o2.uR jCur
                        have hdetNe : det12 + det20 + det01 ≠ 0 := by simpa [det01, det12, det20] using hdet
                        have hsum : det12 * (det12 + det20 + det01)⁻¹ +
                            det20 * (det12 + det20 + det01)⁻¹ + det01 * (det12 + det20 + det01)⁻¹ = 1 := by
                          calc _ = (det12 + det20 + det01) * (det12 + det20 + det01)⁻¹ := by ring
                            _ = 1 := mul_inv_cancel₀ hdetNe
                        dsimp only [stage4LinComb3Out]
                        rw [ho0.1, ho0.2, ho1.1, ho1.2, ho2.1, ho2.2]
                        constructor
                        · calc _ = (det12 * (det12 + det20 + det01)⁻¹ + det20 * (det12 + det20 + det01)⁻¹ +
                                det01 * (det12 + det20 + det01)⁻¹) * (uFix * uFix) := by ring
                            _ = uFix * uFix := by rw [hsum, one_mul]
                        · calc _ = (det12 * (det12 + det20 + det01)⁻¹ + det20 * (det12 + det20 + det01)⁻¹ +
                                det01 * (det12 + det20 + det01)⁻¹) * (uFix⁻¹ * uFix⁻¹) := by ring
                            _ = uFix⁻¹ * uFix⁻¹ := by rw [hsum, one_mul]

/-- Helper slot & chain selectors for `stage4SolveU` level `rem` (`0` = `cSlot`, `rem > 0` = `uSlots (k - rem)`). -/
def stage4ChainAt {F : Type} {k : Nat} (rem : Nat) (hrem : rem ≤ k) (sp : DecodedStage4 F k) : List Nat :=
  if h : rem = 0 then sp.chainThroughC else sp.chainThroughU ⟨k - rem, by omega⟩

def stage4SlotAt {F : Type} {k : Nat} (rem : Nat) (hrem : rem ≤ k) (sp : DecodedStage4 F k) : Nat :=
  if h : rem = 0 then sp.cSlot else sp.uSlots ⟨k - rem, by omega⟩

def stage4OkAt {F Proj : Type} {k : Nat}
    (decode : Stage4View Proj → Option (DecodedStage4 F k))
    (rem : Nat) (hrem : rem ≤ k) (ch : List Nat) (v : Stage4View Proj) : Bool :=
  if h : rem = 0 then stage4OkC decode (ch.getLastD 0) ch v
  else stage4OkU decode ⟨k - rem, by omega⟩ (ch.getLastD 0) ch v

lemma stage4ChainAt_getLastD {F : Type} {k : Nat} (rem : Nat) (hrem : rem ≤ k) (sp : DecodedStage4 F k) :
    (stage4ChainAt rem hrem sp).getLastD 0 = stage4SlotAt rem hrem sp := by
  dsimp only [stage4ChainAt, stage4SlotAt]
  split_ifs
  · exact sp.chainThroughC_getLastD
  · exact sp.chainThroughU_getLastD ⟨k - rem, by omega⟩

lemma stage4ChainAt_dropLast {F : Type} {k : Nat} (rem : Nat) (hrem : rem + 1 ≤ k) (sp : DecodedStage4 F k) :
    (stage4ChainAt rem (by omega) sp).dropLast = stage4ChainAt (rem + 1) hrem sp := by
  dsimp only [stage4ChainAt]
  by_cases hr0 : rem = 0
  · subst hr0
    simp only [↓reduceDIte, one_ne_zero, Nat.zero_add]
    exact chainThroughC_dropLast sp (by omega)
  · simp only [hr0, ↓reduceDIte, Nat.add_eq_zero_iff, one_ne_zero, and_false]
    have hfin1 : (⟨k - rem, by omega⟩ : Fin k) = ⟨k - (rem + 1) + 1, by omega⟩ := Fin.ext (by dsimp only; omega)
    rw [hfin1]
    exact chainThroughU_dropLast_of_succ sp (k - (rem + 1)) (by omega)

lemma stage4SolveU_firstSuccess_size {F Full Proj : Type} [FieldModel F] {k N_max : Nat}
    {progDet : OracleComp Sha256ROSpec (Option (Full × Proj × List ByteArray))}
    (hQG : OracleComp.IsTotalQueryBound progDet N_max)
    (decode : Stage4View Proj → Option (DecodedStage4 F k)) (B rem : Nat)
    (pref : List Digest32) (hPrefLt : pref.length < N_max)
    (ok : Stage4View Proj → Bool)
    (p : Option (Stage4LinOut F k) × Nat) (o : Stage4LinOut F k)
    (hp : p ∈ support (attemptRun (evalPureRew progDet N_max
      (stage4RerunAt pref ok (stage4SolveU decode B rem))) B))
    (ho : p.1 = some o) :
    o.a.size = 2 ^ k := by
  rcases support_firstSuccessRun_subset _ B p hp with hN | ⟨w, hw, hwEq⟩
  · rw [ho] at hN; cases hN
  · have hRerun := evalPureRew_stage4RerunAt progDet hQG rfl (Nat.le_of_lt hPrefLt) ok (stage4SolveU decode B rem)
    rw [support_eq_of_evalDistEq hRerun] at hw
    rw [mem_support_bind_iff] at hw
    obtain ⟨tl, _, hw''⟩ := hw
    cases hr1 : runView progDet (pref ++ tl) with
    | none =>
        simp only [hr1, support_pure, Set.mem_singleton_iff] at hw''
        subst hw''; rw [ho] at hwEq; cases hwEq
    | some v1 =>
        simp only [hr1] at hw''
        split_ifs at hw'' with hok1
        · simp only [support_map, Set.mem_image] at hw''
          obtain ⟨q, hq, hwEq'⟩ := hw''
          subst hwEq'
          exact (stage4SolveU_support_size decode N_max B rem v1 q o hq (by simpa [ho] using hwEq)).1
        · simp only [support_pure, Set.mem_singleton_iff] at hw''
          subst hw''; rw [ho] at hwEq; cases hwEq

/-- Universal Affine-Vector Descent through `stage4SolveU`: reduces ANY prefix-determined
`nEq`-vector of affine equations on `stage4SolveU decode B rem v0` down to a single non-rewinding
probability over `ω ← sampleList N_max` on `stage4SolveBase decode v` (exact constant `1`!). -/
lemma stage4SolveU_affineVec_descent_le {F Full Proj : Type} [FieldModel F]
    {k N_max nEq : Nat}
    {progDet : OracleComp Sha256ROSpec (Option (Full × Proj × List ByteArray))}
    (hQG : OracleComp.IsTotalQueryBound progDet N_max)
    (decode : Stage4View Proj → Option (DecodedStage4 F k)) (B : Nat) :
    ∀ (rem : Nat) (hrem : rem ≤ k)
      (Φ : List Nat → List Digest32 → Option (Fin nEq → Stage4LinOut F k → F))
      (_hAff : ∀ ch pref f, Φ ch pref = some f → ∀ idx, IsAffineOnLinOut (f idx)),
      ∃ (uCoeff : ∀ (r : Fin k), k - rem ≤ r.val → List Nat → List Digest32 → Fin nEq → F × F)
        (cCoeff : List Nat → List Digest32 → Fin nEq → F),
        letI : MeasurableSpace (List Digest32) := ⊤
        (∫⁻ ω : List Digest32,
          (match runView progDet ω with
           | none => 0
           | some v0 =>
               match decode v0 with
               | none => 0
               | some sp0 =>
                   if stage4OkAt decode rem hrem (stage4ChainAt rem hrem sp0) v0 = true ∧
                      stage4SlotAt rem hrem sp0 < N_max then
                     match Φ (stage4ChainAt rem hrem sp0) (ω.take (stage4SlotAt rem hrem sp0)) with
                     | none => 0
                     | some f =>
                         Pr{let x ← evalPureRew progDet N_max (stage4SolveU decode B rem v0)}[
                           match x.1 with
                           | none => false
                           | some o => decide (∀ idx : Fin nEq, f idx o = 0)]
                   else 0)
          ∂𝒟[sampleList (Ans := Digest32) N_max]) ≤
        Pr{let ω ← sampleList (Ans := Digest32) N_max}[
          ∃ v sp o f,
            runView progDet ω = some v ∧ decode v = some sp ∧
            stage4SolveBase decode v = some o ∧
            listStrictlyInc sp.slotsThroughC = true ∧
            Φ (stage4ChainAt rem hrem sp) (ω.take (stage4SlotAt rem hrem sp)) = some f ∧
            ∀ idx : Fin nEq,
              f idx o -
                (∑ r : Fin k,
                  if hr : k - rem ≤ r.val then
                    let ab := uCoeff r hr (sp.chainThroughU r) (ω.take (sp.uSlots r)) idx
                    ab.1 * o.uL r + ab.2 * o.uR r
                  else 0) -
                cCoeff sp.chainThroughC (ω.take sp.cSlot) idx * o.cInv = 0] := by
  classical
  let : MeasurableSpace (List Digest32) := ⊤
  intro rem
  induction rem with
  | zero =>
      intro hrem Φ hAff
      let keyOf : Stage4View Proj → List Nat := fun v =>
        match decode v with | some sp => sp.chainThroughC | none => []
      let slotOfKey : List Nat → Nat := fun ch => ch.getLastD 0
      let okC : List Nat → Stage4View Proj → Bool := fun ch v => stage4OkC decode (ch.getLastD 0) ch v
      have hOkKey : ∀ ch v, okC ch v = true → keyOf v = ch := by
        intro ch v hok
        dsimp only [okC, stage4OkC, keyOf] at hok ⊢
        cases hd : decode v with
        | none => simp [hd] at hok
        | some sp =>
            simp only [hd, Bool.and_eq_true, beq_iff_eq] at hok
            exact hok.2
      let cont : Stage4View Proj → OracleComp (unifSpec + InternalSeededRerunSpec Digest32 Proj) (Option (Stage4LinOut F k)) :=
        fun v' => pure (stage4SolveBase decode v')
      let outerDist : Stage4View Proj → ProbComp (Option (Fin nEq → F)) := fun v0 =>
        pure (match decode v0, stage4SolveBase decode v0 with
          | some sp0, some o0 =>
              match Φ sp0.chainThroughC (v0.2.2.take sp0.cSlot) with
              | some f => some (fun idx => f idx o0 / o0.cInv)
              | none => none
          | _, _ => none)
      have hOuterLe : ∀ v0, okC (keyOf v0) v0 = true →
          Pr{let y ← outerDist v0}[y.isSome] ≤ Pr{let x ← evalPureRew progDet N_max (cont v0)}[x.1.isSome] := by
        intro v0 _
        dsimp only [outerDist, cont]
        rw [evalPureRew_pure, prEvent_pure, prEvent_pure]
        cases decode v0 <;> cases stage4SolveBase decode v0 <;> simp
        split_ifs <;> simp
      let bad : List Nat → List Digest32 → (Fin nEq → F) → Stage4LinOut F k → Bool := fun ch pref γ o1 =>
        match Φ ch pref with
        | some f => decide (∀ idx : Fin nEq, f idx o1 - γ idx * o1.cInv = 0)
        | none => false
      obtain ⟨yStar, _, hSup⟩ :=
        ack_firstSuccess_sup_key_le hQG keyOf slotOfKey okC hOkKey cont outerDist hOuterLe
          (fun _ _ _ => True) bad B
      let : MeasurableSpace (Option (Fin nEq → F)) := ⊤
      refine ⟨fun r hr => False.elim (by omega), fun ch pref => (yStar ch pref).getD (fun _ => 0), ?_⟩
      refine (MeasureTheory.lintegral_mono_ae
        (evalDist.ae_of_forall_mem_support _ _ MeasurableSet.of_discrete fun ω hω => ?_)).trans (hSup.trans ?_)
      · have hLen : ω.length = N_max := length_of_mem_support_sampleList N_max ω hω
        cases hRun : runView progDet ω with
        | none => exact le_rfl
        | some v0 =>
            dsimp only
            cases hd0 : decode v0 with
            | none => exact bot_le
            | some sp0 =>
                dsimp only
                simp only [stage4OkAt, stage4ChainAt, stage4SlotAt, ↓reduceDIte]
                have hLastC : sp0.chainThroughC.getLastD 0 = sp0.cSlot := sp0.chainThroughC_getLastD
                have hKeyV : keyOf v0 = sp0.chainThroughC := by simp [keyOf, hd0]
                have hSlotV : slotOfKey (keyOf v0) = sp0.cSlot := by rw [hKeyV]; exact hLastC
                by_cases hCond : stage4OkC decode (sp0.chainThroughC.getLastD 0) sp0.chainThroughC v0 = true ∧ sp0.cSlot < N_max
                · rw [ite_eq_left hCond]
                  rcases hCond with ⟨hOk0, hLtN⟩
                  by_cases hCondR : okC (keyOf v0) v0 = true ∧ slotOfKey (keyOf v0) < v0.2.2.length
                  · rw [ite_eq_left hCondR]
                    cases hPhi : Φ sp0.chainThroughC (ω.take sp0.cSlot) with
                    | none => exact bot_le
                    | some f =>
                        have hTakeAns := runView_ans_take_eq progDet hQG hLen hRun
                        have hTakeEq : v0.2.2.take sp0.cSlot = ω.take sp0.cSlot :=
                          hTakeAns.2 sp0.cSlot (Nat.le_of_lt (hSlotV ▸ hCondR.2))
                        dsimp only [stage4SolveU, stage4SolveC]
                        simp only [hd0]
                        have hOk0' : stage4OkC decode sp0.cSlot sp0.chainThroughC v0 = true := by
                          rw [← hLastC]; exact hOk0
                        have hInc0 : listStrictlyInc sp0.slotsThroughC = true := by
                          dsimp only [stage4OkC] at hOk0'
                          simp only [hd0, Bool.and_eq_true, beq_iff_eq] at hOk0'
                          exact hOk0'.1.2
                        have hNotBad : (!(decide (sp0.cSlot < v0.2.2.length) && listStrictlyInc sp0.slotsThroughC)) = false := by
                          simp [hSlotV ▸ hCondR.2, hInc0]
                        simp only [hNotBad, Bool.false_eq_true, ↓reduceIte]
                        cases hb0 : stage4SolveBase decode v0 with
                        | none =>
                            rw [evalPureRew_pure, prEvent_pure]; simp
                        | some o0 =>
                            obtain ⟨ho0Sz, ho0c, _, _, _, _, _, _, _, _⟩ := stage4SolveBase_size decode v0 o0 hb0
                            dsimp only [outerDist]
                            simp only [hd0, hb0, hTakeEq, hPhi, evalDist_pure, MeasureTheory.lintegral_dirac,
                              hKeyV, slotOfKey, hLastC, okC, evalPureRew_bind, evalPureRew_firstSuccess]
                            let : MeasurableSpace (Option (Stage4LinOut F k) × Nat) := ⊤
                            rw [prEvent_bind_eq_lintegral_of_discrete, prEvent_eq_evalDist_of_discrete,
                              ← MeasureTheory.lintegral_indicator_one MeasurableSet.of_discrete]
                            refine MeasureTheory.lintegral_mono_ae
                              (evalDist.ae_of_forall_mem_support _ _ MeasurableSet.of_discrete fun p hp => ?_)
                            cases hp1 : p.1 with
                            | none =>
                                simp only [evalPureRew_pure, pure_bind, prEvent_pure]; simp
                            | some o1 =>
                                dsimp only
                                split_ifs with heq
                                · simp only [evalPureRew_pure, pure_bind, prEvent_pure]; simp
                                · simp only [evalPureRew_pure, pure_bind, prEvent_pure]
                                  have ho1Sz : o1.a.size = 2 ^ k := by
                                    rcases support_firstSuccessRun_subset _ B p hp with hN | ⟨w, hw, hwEq⟩
                                    · rw [hp1] at hN; cases hN
                                    · have hPrefLen : (ω.take sp0.cSlot).length = sp0.cSlot := List.length_take_of_le (by omega)
                                      have hRerun := evalPureRew_stage4RerunAt progDet hQG hPrefLen
                                        (Nat.le_of_lt hLtN) (stage4OkC decode sp0.cSlot sp0.chainThroughC) cont
                                      rw [support_eq_of_evalDistEq hRerun] at hw
                                      rw [mem_support_bind_iff] at hw
                                      obtain ⟨tl, _, hw''⟩ := hw
                                      cases hr1 : runView progDet (ω.take sp0.cSlot ++ tl) with
                                      | none =>
                                          simp only [hr1, support_pure, Set.mem_singleton_iff] at hw''
                                          subst hw''; rw [hp1] at hwEq; cases hwEq
                                      | some v1 =>
                                          simp only [hr1] at hw''
                                          split_ifs at hw''
                                          · simp only [cont, evalPureRew_pure, map_pure, support_pure, Set.mem_singleton_iff] at hw''
                                            rw [hw''] at hwEq
                                            exact (stage4SolveBase_size decode v1 o1 (by simpa [hp1] using hwEq)).1
                                          · simp only [support_pure, Set.mem_singleton_iff] at hw''
                                            subst hw''; rw [hp1] at hwEq; cases hwEq
                                  have hne : o0.cInv ≠ o1.cInv := by simpa using heq
                                  have hIff : (∀ idx, f idx (stage4LinComb2Out (o1.cInv * (o1.cInv - o0.cInv)⁻¹) o0
                                      (-(o0.cInv * (o1.cInv - o0.cInv)⁻¹)) o1) = 0) ↔
                                      (∀ idx, f idx o1 - (f idx o0 / o0.cInv) * o1.cInv = 0) :=
                                    forall_congr' fun idx =>
                                      stage4LinComb2Out_affine_zero_iff (hAff _ _ f hPhi idx) o0 o1 ho0Sz ho1Sz ho0c hne
                                  by_cases hAll : ∀ idx, f idx (stage4LinComb2Out (o1.cInv * (o1.cInv - o0.cInv)⁻¹) o0
                                      (-(o0.cInv * (o1.cInv - o0.cInv)⁻¹)) o1) = 0
                                  · rw [Set.indicator_of_mem, Pi.one_apply]
                                    · simp [hAll]
                                    · simp only [Set.mem_ofPred_eq, hp1, bad, hPhi, decide_eq_true_eq]
                                      exact hIff.mp hAll
                                  · simp [hAll]
                  · rw [ite_eq_right hCondR]
                    have hNotLt : ¬ sp0.cSlot < v0.2.2.length := fun hlt =>
                      hCondR ⟨by simpa [hKeyV, okC] using hOk0, hSlotV.symm ▸ hlt⟩
                    cases hPhi : Φ sp0.chainThroughC (ω.take sp0.cSlot) with
                    | none => exact bot_le
                    | some f =>
                        dsimp only [stage4SolveU, stage4SolveC]
                        simp only [hd0]
                        have hNotBad : (!(decide (sp0.cSlot < v0.2.2.length) && listStrictlyInc sp0.slotsThroughC)) = true := by
                          simp [hNotLt]
                        simp only [hNotBad, ↓reduceIte, evalPureRew_pure, prEvent_pure]; simp
                · rw [ite_eq_right hCond]; exact bot_le
      · rw [prEvent_eq_evalDist_of_discrete, ← MeasureTheory.lintegral_indicator_one MeasurableSet.of_discrete]
        refine MeasureTheory.lintegral_mono_ae
          (evalDist.ae_of_forall_mem_support _ _ MeasurableSet.of_discrete fun ω _ => ?_)
        cases hRun : runView progDet ω with
        | none => exact bot_le
        | some v0 =>
            dsimp only
            split_ifs with hCond
            · rcases hCond with ⟨hOk0, _⟩
              dsimp only [okC, stage4OkC, keyOf] at hOk0
              cases hd0 : decode v0 with
              | none => simp [hd0] at hOk0
              | some sp0 =>
                  simp only [hd0, Bool.and_eq_true, beq_iff_eq] at hOk0
                  have hLastC : sp0.chainThroughC.getLastD 0 = sp0.cSlot := sp0.chainThroughC_getLastD
                  have hKeyV : keyOf v0 = sp0.chainThroughC := by simp [keyOf, hd0]
                  have hSlotV : slotOfKey (keyOf v0) = sp0.cSlot := by rw [hKeyV]; exact hLastC
                  rw [hSlotV, hKeyV]
                  cases hyS : yStar sp0.chainThroughC (ω.take sp0.cSlot) with
                  | none => exact bot_le
                  | some γ =>
                      dsimp only [cont, bad]
                      rw [evalPureRew_pure, prEvent_pure]
                      cases hb0 : stage4SolveBase decode v0 with
                      | none => simp
                      | some o0 =>
                          cases hPhi : Φ sp0.chainThroughC (ω.take sp0.cSlot) with
                          | none => simp
                          | some f =>
                              by_cases hAll : ∀ idx, f idx o0 - γ idx * o0.cInv = 0
                              · have hMem : ω ∈ {ω : List Digest32 |
                                    ∃ v sp o f,
                                      runView progDet ω = some v ∧ decode v = some sp ∧
                                      stage4SolveBase decode v = some o ∧
                                      listStrictlyInc sp.slotsThroughC = true ∧
                                      Φ (stage4ChainAt 0 hrem sp) (ω.take (stage4SlotAt 0 hrem sp)) = some f ∧
                                      ∀ idx : Fin nEq,
                                        f idx o -
                                          (∑ r : Fin k,
                                            if hr : k - 0 ≤ r.val then
                                              let ab := (False.elim (by omega) : List Nat → List Digest32 → Fin nEq → F × F)
                                                (sp.chainThroughU r) (ω.take (sp.uSlots r)) idx
                                              ab.1 * o.uL r + ab.2 * o.uR r
                                            else 0) -
                                          ((yStar sp.chainThroughC (ω.take sp.cSlot)).getD (fun _ => 0)) idx * o.cInv = 0} := by
                                  refine ⟨v0, sp0, o0, f, hRun, hd0, hb0, hOk0.1.2, hPhi, fun idx => ?_⟩
                                  have hSum0 : (∑ r : Fin k,
                                      if hr : k - 0 ≤ r.val then
                                        let ab := (False.elim (by omega) : List Nat → List Digest32 → Fin nEq → F × F)
                                          (sp0.chainThroughU r) (ω.take (sp0.uSlots r)) idx
                                        ab.1 * o0.uL r + ab.2 * o0.uR r
                                      else 0) = 0 := by
                                    refine Finset.sum_eq_zero fun r _ => ?_
                                    have hnot : ¬ (k - 0 ≤ r.val) := by have := r.isLt; omega
                                    rw [dite_eq_right hnot]
                                  rw [hSum0, sub_zero, hyS, Option.getD_some]
                                  exact hAll idx
                                rw [Set.indicator_of_mem hMem, Pi.one_apply]; simp [hAll]
                              · simp [hAll]
            · exact bot_le
  | succ rem' ih =>
      intro hrem Φ hAff
      have hremK : rem' < k := by omega
      let jCur : Fin k := ⟨k - 1 - rem', by omega⟩
      have hjEq : (⟨k - (rem' + 1), by omega⟩ : Fin k) = jCur := Fin.ext (by dsimp only [jCur]; omega)
      let keyOf : Stage4View Proj → List Nat := fun v =>
        match decode v with | some sp => sp.chainThroughU jCur | none => []
      let slotOfKey : List Nat → Nat := fun ch => ch.getLastD 0
      let okU : List Nat → Stage4View Proj → Bool := fun ch v => stage4OkU decode jCur (ch.getLastD 0) ch v
      have hOkKey : ∀ ch v, okU ch v = true → keyOf v = ch := by
        intro ch v hok
        dsimp only [okU, stage4OkU, keyOf] at hok ⊢
        cases hd : decode v with
        | none => simp [hd] at hok
        | some sp =>
            simp only [hd, Bool.and_eq_true, beq_iff_eq] at hok
            exact hok.2
      let cont : Stage4View Proj → OracleComp (unifSpec + InternalSeededRerunSpec Digest32 Proj) (Option (Stage4LinOut F k)) :=
        stage4SolveU decode B rem'
      let outerDist : Stage4View Proj → ProbComp (Option (Fin nEq → F × F)) := fun v0 => do
        let p0 ← evalPureRew progDet N_max (cont v0)
        match p0.1, decode v0 with
        | some o0, some sp0 =>
            let b_r := sp0.uSlots jCur
            if b_r < v0.2.2.length && listStrictlyInc (sp0.slotsThroughU jCur) then
              match Φ (sp0.chainThroughU jCur) (v0.2.2.take b_r) with
              | none => pure none
              | some f =>
                  let p1 ← evalPureRew progDet N_max (firstSuccessRun
                    (stage4RerunAt (v0.2.2.take b_r) (stage4OkU decode jCur b_r (sp0.chainThroughU jCur)) cont) B)
                  match p1.1 with
                  | none => pure none
                  | some o1 =>
                      let det01 := o0.uL jCur * o1.uR jCur - o1.uL jCur * o0.uR jCur
                      if det01 == 0 then pure none
                      else
                        let invD := det01⁻¹
                        pure (some fun idx =>
                          ((f idx o0 * o1.uR jCur - f idx o1 * o0.uR jCur) * invD,
                           (o0.uL jCur * f idx o1 - o1.uL jCur * f idx o0) * invD))
            else pure none
        | _, _ => pure none
      have hOuterLe : ∀ v0, okU (keyOf v0) v0 = true →
          Pr{let y ← outerDist v0}[y.isSome] ≤ Pr{let x ← evalPureRew progDet N_max (cont v0)}[x.1.isSome] := by
        intro v0 _
        let : MeasurableSpace (Option (Stage4LinOut F k) × Nat) := ⊤
        dsimp only [outerDist]
        rw [prEvent_bind_eq_lintegral_of_discrete, prEvent_eq_evalDist_of_discrete,
          ← MeasureTheory.lintegral_indicator_one MeasurableSet.of_discrete]
        refine MeasureTheory.lintegral_mono_ae (Filter.Eventually.of_forall fun p0 => ?_)
        cases hp0 : p0.1 with
        | none =>
            simp only [prEvent_pure]; exact bot_le
        | some o0 =>
            have hMem : p0 ∈ {x : Option (Stage4LinOut F k) × Nat | x.1.isSome = true} := by simp [hp0]
            rw [Set.indicator_of_mem hMem, Pi.one_apply]
            exact prEvent_le_one _
      let bad : List Nat → List Digest32 → (Fin nEq → F × F) → Stage4LinOut F k → Bool := fun ch pref ab o2 =>
        match Φ ch pref with
        | some f => decide (∀ idx : Fin nEq, f idx o2 - (ab idx).1 * o2.uL jCur - (ab idx).2 * o2.uR jCur = 0)
        | none => false
      obtain ⟨abStar, _, hSup⟩ :=
        ack_firstSuccess_sup_key_le hQG keyOf slotOfKey okU hOkKey cont outerDist hOuterLe
          (fun _ _ _ => True) bad B
      let : MeasurableSpace (Option (Fin nEq → F × F)) := ⊤
      -- Step 2: define shifted affine functional `Φ'` at level `rem'` and invoke `ih`.
      let Φ' : List Nat → List Digest32 → Option (Fin nEq → Stage4LinOut F k → F) := fun chNext prefNext =>
        let chCur := chNext.dropLast
        let bCur := chCur.getLastD 0
        let prefCur := prefNext.take bCur
        match Φ chCur prefCur, abStar chCur prefCur with
        | some f, some ab =>
            some fun idx o => f idx o - (ab idx).1 * o.uL jCur - (ab idx).2 * o.uR jCur
        | _, _ => none
      have hAff' : ∀ ch pref f', Φ' ch pref = some f' → ∀ idx, IsAffineOnLinOut (f' idx) := by
        intro ch pref f' hf' idx
        dsimp only [Φ'] at hf'
        generalize h1 : Φ ch.dropLast (pref.take (ch.dropLast.getLastD 0)) = r1 at hf'
        cases r1 with
        | none => cases hf'
        | some f =>
            generalize h2 : abStar ch.dropLast (pref.take (ch.dropLast.getLastD 0)) = r2 at hf'
            cases r2 with
            | none => cases hf'
            | some ab =>
                injection hf' with hfEq
                subst hfEq
                exact isAffine_sub_uLR (hAff _ _ f h1 idx) jCur (ab idx).1 (ab idx).2
      obtain ⟨uCoeff', cCoeff', hIH⟩ := ih (by omega) Φ' hAff'
      let uCoeff : ∀ (r : Fin k), k - (rem' + 1) ≤ r.val → List Nat → List Digest32 → Fin nEq → F × F :=
        fun r hr ch pref =>
          if heq : r.val = k - 1 - rem' then
            (abStar ch pref).getD (fun _ => (0, 0))
          else
            uCoeff' r (by omega) ch pref
      refine ⟨uCoeff, cCoeff', ?_⟩
      -- Step 1 + Step 3 + Step 4 chained cleanly against `hSup` and `hIH`.
      refine (MeasureTheory.lintegral_mono_ae
        (evalDist.ae_of_forall_mem_support _ _ MeasurableSet.of_discrete fun ω hω => ?_)).trans
        (hSup.trans ((MeasureTheory.lintegral_mono_ae
          (evalDist.ae_of_forall_mem_support _ _ MeasurableSet.of_discrete fun ω hω => ?_)).trans (hIH.trans ?_)))
      · have hLen : ω.length = N_max := length_of_mem_support_sampleList N_max ω hω
        cases hRun : runView progDet ω with
        | none => exact le_rfl
        | some v0 =>
            dsimp only
            cases hd0 : decode v0 with
            | none => exact bot_le
            | some sp0 =>
                dsimp only
                have hChEq : stage4ChainAt (rem' + 1) hrem sp0 = sp0.chainThroughU jCur := by
                  dsimp only [stage4ChainAt]; rw [dite_eq_right (Nat.succ_ne_zero _), hjEq]
                have hSlEq : stage4SlotAt (rem' + 1) hrem sp0 = sp0.uSlots jCur := by
                  dsimp only [stage4SlotAt]; rw [dite_eq_right (Nat.succ_ne_zero _), hjEq]
                have hLastU : (sp0.chainThroughU jCur).getLastD 0 = sp0.uSlots jCur :=
                  sp0.chainThroughU_getLastD jCur
                have hKeyV : keyOf v0 = sp0.chainThroughU jCur := by simp [keyOf, hd0]
                have hSlotV : slotOfKey (keyOf v0) = sp0.uSlots jCur := by rw [hKeyV]; exact hLastU
                have hOkEq : stage4OkAt decode (rem' + 1) hrem (stage4ChainAt (rem' + 1) hrem sp0) v0 =
                    okU (keyOf v0) v0 := by
                  dsimp only [stage4OkAt, okU]
                  rw [dite_eq_right (Nat.succ_ne_zero _), hjEq, hChEq, hKeyV]
                rw [hOkEq, hChEq, hSlEq]
                split_ifs with hCond hCondR
                · rcases hCond with ⟨hOk0, hLtN⟩
                  cases hPhi : Φ (sp0.chainThroughU jCur) (ω.take (sp0.uSlots jCur)) with
                  | none => exact bot_le
                  | some f =>
                      have hTakeAns := runView_ans_take_eq progDet hQG hLen hRun
                      have hbLtV : sp0.uSlots jCur < v0.2.2.length := hSlotV ▸ hCondR.2
                      have hTakeEq : v0.2.2.take (sp0.uSlots jCur) = ω.take (sp0.uSlots jCur) :=
                        hTakeAns.2 (sp0.uSlots jCur) (Nat.le_of_lt hbLtV)
                      have hOk0' : stage4OkU decode jCur (sp0.uSlots jCur) (sp0.chainThroughU jCur) v0 = true := by
                        dsimp only [okU] at hOk0
                        rw [hKeyV, hLastU] at hOk0
                        exact hOk0
                      have hInc0 : listStrictlyInc (sp0.slotsThroughU jCur) = true := by
                        dsimp only [stage4OkU] at hOk0'
                        simp only [hd0, Bool.and_eq_true, beq_iff_eq] at hOk0'
                        exact hOk0'.1.2
                      have hGood0 : (decide (sp0.uSlots jCur < v0.2.2.length) && listStrictlyInc (sp0.slotsThroughU jCur)) = true := by
                        simp [hbLtV, hInc0]
                      have hNotBad : (!(decide (sp0.uSlots jCur < v0.2.2.length) && listStrictlyInc (sp0.slotsThroughU jCur))) = false := by
                        simp [hGood0]
                      dsimp only [stage4SolveU]
                      rw [dite_eq_left hremK, hd0]
                      change Pr{let x ← evalPureRew progDet N_max (if (!(decide (sp0.uSlots jCur < v0.2.2.length) && listStrictlyInc (sp0.slotsThroughU jCur))) = true then pure none else _)}[_] ≤ _
                      simp only [hNotBad, Bool.false_eq_true, ↓reduceIte]
                      have hOuterUnf : outerDist v0 =
                          (evalPureRew progDet N_max (cont v0) >>= fun p0 =>
                            match p0.1 with
                            | none => pure none
                            | some o0 =>
                                evalPureRew progDet N_max (firstSuccessRun
                                  (stage4RerunAt (v0.2.2.take (sp0.uSlots jCur))
                                    (stage4OkU decode jCur (sp0.uSlots jCur) (sp0.chainThroughU jCur)) cont) B) >>= fun p1 =>
                                match p1.1 with
                                | none => pure none
                                | some o1 =>
                                    let det01 := o0.uL jCur * o1.uR jCur - o1.uL jCur * o0.uR jCur
                                    if det01 == 0 then pure none
                                    else pure (some fun idx =>
                                      ((f idx o0 * o1.uR jCur - f idx o1 * o0.uR jCur) * det01⁻¹,
                                       (o0.uL jCur * f idx o1 - o1.uL jCur * f idx o0) * det01⁻¹))) := by
                        dsimp only [outerDist]
                        congr 1; funext p0
                        cases p0.1 with
                        | none => simp
                        | some o0 => simp [hd0, hGood0, hTakeEq, hPhi]
                      let : MeasurableSpace (Option (Stage4LinOut F k) × Nat) := ⊤
                      rw [evalPureRew_bind, prEvent_bind_eq_lintegral_of_discrete,
                        hOuterUnf, lintegral_evalDist_bind_of_discrete _ _ Measurable.of_discrete]
                      refine MeasureTheory.lintegral_mono_ae
                        (evalDist.ae_of_forall_mem_support _ _ MeasurableSet.of_discrete fun p0 hp0 => ?_)
                      cases hp01 : p0.1 with
                      | none =>
                          simp only [hp01, evalPureRew_pure, pure_bind, prEvent_pure, evalDist_pure,
                            MeasureTheory.lintegral_dirac]; simp
                      | some o0 =>
                          have ho0Sz : o0.a.size = 2 ^ k :=
                            (stage4SolveU_support_size decode N_max B rem' v0 p0 o0 hp0 hp01).1
                          simp only [hp01, evalPureRew_bind, prEvent_bind_eq_lintegral_of_discrete,
                            lintegral_evalDist_bind_of_discrete _ _ Measurable.of_discrete]
                          refine MeasureTheory.lintegral_mono_ae
                            (evalDist.ae_of_forall_mem_support _ _ MeasurableSet.of_discrete fun p1 hp1 => ?_)
                          cases hp11 : p1.1 with
                          | none =>
                              simp only [evalPureRew_pure, prEvent_pure, evalDist_pure,
                                MeasureTheory.lintegral_dirac]; simp
                          | some o1 =>
                              have hp1' : p1 ∈ support (attemptRun (evalPureRew progDet N_max
                                  (stage4RerunAt (v0.2.2.take (sp0.uSlots jCur))
                                    (stage4OkU decode jCur (sp0.uSlots jCur) (sp0.chainThroughU jCur)) cont)) B) := by
                                rwa [evalPureRew_firstSuccess] at hp1
                              have ho1Sz : o1.a.size = 2 ^ k :=
                                stage4SolveU_firstSuccess_size hQG decode B rem' (v0.2.2.take (sp0.uSlots jCur))
                                  (by rw [hTakeEq, List.length_take_of_le (by omega)]; exact hLtN) _ p1 o1 hp1' hp11
                              dsimp only
                              split_ifs with hdet01
                              · simp only [evalPureRew_pure, prEvent_pure, evalDist_pure,
                                  MeasureTheory.lintegral_dirac]; simp
                              · have hdet01Ne : o0.uL jCur * o1.uR jCur - o1.uL jCur * o0.uR jCur ≠ 0 := by
                                  simpa using hdet01
                                simp only [evalDist_pure, MeasureTheory.lintegral_dirac,
                                  hKeyV, slotOfKey, hLastU, evalPureRew_bind]
                                rw [lintegral_evalDist_bind_of_discrete _ _ Measurable.of_discrete,
                                  prEvent_eq_evalDist_of_discrete,
                                  ← MeasureTheory.lintegral_indicator_one MeasurableSet.of_discrete]
                                have hOkEq' : okU (sp0.chainThroughU jCur) =
                                    stage4OkU decode jCur (sp0.uSlots jCur) (sp0.chainThroughU jCur) := by
                                  dsimp only [okU]; rw [hLastU]
                                rw [hOkEq']
                                refine MeasureTheory.lintegral_mono_ae
                                  (evalDist.ae_of_forall_mem_support _ _ MeasurableSet.of_discrete fun p2 hp2 => ?_)
                                cases hp21 : p2.1 with
                                | none =>
                                    simp only [evalPureRew_pure, pure_bind, evalDist_pure,
                                      MeasureTheory.lintegral_dirac, prEvent_pure]; simp
                                | some o2 =>
                                    have hp2' : p2 ∈ support (attemptRun (evalPureRew progDet N_max
                                        (stage4RerunAt (v0.2.2.take (sp0.uSlots jCur))
                                          (stage4OkU decode jCur (sp0.uSlots jCur) (sp0.chainThroughU jCur)) cont)) B) := by
                                      rwa [evalPureRew_firstSuccess] at hp2
                                    have ho2Sz : o2.a.size = 2 ^ k :=
                                      stage4SolveU_firstSuccess_size hQG decode B rem' (v0.2.2.take (sp0.uSlots jCur))
                                        (by rw [hTakeEq, List.length_take_of_le (by omega)]; exact hLtN) _ p2 o2 hp2' hp21
                                    dsimp only
                                    split_ifs with hdet
                                    · simp only [evalPureRew_pure, pure_bind, evalDist_pure,
                                        MeasureTheory.lintegral_dirac, prEvent_pure]; simp
                                    · have hdetNe :
                                          (o1.uL jCur * o2.uR jCur - o2.uL jCur * o1.uR jCur) +
                                          (o2.uL jCur * o0.uR jCur - o0.uL jCur * o2.uR jCur) +
                                          (o0.uL jCur * o1.uR jCur - o1.uL jCur * o0.uR jCur) ≠ 0 := by
                                        simpa using hdet
                                      simp only [evalPureRew_pure, pure_bind, evalDist_pure,
                                        MeasureTheory.lintegral_dirac, prEvent_pure]
                                      have hIff := forall_congr' fun idx =>
                                        stage4LinComb3Out_affine_zero_iff (hAff _ _ f hPhi idx) jCur
                                          o0 o1 o2 ho0Sz ho1Sz ho2Sz hdet01Ne hdetNe
                                      by_cases hAll : ∀ idx, f idx (stage4LinComb3Out
                                          ((o1.uL jCur * o2.uR jCur - o2.uL jCur * o1.uR jCur) *
                                            ((o1.uL jCur * o2.uR jCur - o2.uL jCur * o1.uR jCur) +
                                              (o2.uL jCur * o0.uR jCur - o0.uL jCur * o2.uR jCur) +
                                              (o0.uL jCur * o1.uR jCur - o1.uL jCur * o0.uR jCur))⁻¹) o0
                                          ((o2.uL jCur * o0.uR jCur - o0.uL jCur * o2.uR jCur) *
                                            ((o1.uL jCur * o2.uR jCur - o2.uL jCur * o1.uR jCur) +
                                              (o2.uL jCur * o0.uR jCur - o0.uL jCur * o2.uR jCur) +
                                              (o0.uL jCur * o1.uR jCur - o1.uL jCur * o0.uR jCur))⁻¹) o1
                                          ((o0.uL jCur * o1.uR jCur - o1.uL jCur * o0.uR jCur) *
                                            ((o1.uL jCur * o2.uR jCur - o2.uL jCur * o1.uR jCur) +
                                              (o2.uL jCur * o0.uR jCur - o0.uL jCur * o2.uR jCur) +
                                              (o0.uL jCur * o1.uR jCur - o1.uL jCur * o0.uR jCur))⁻¹) o2) = 0
                                      · rw [Set.indicator_of_mem, Pi.one_apply]
                                        · simp [jCur, hAll]
                                        · simp only [Set.mem_ofPred_eq, hp21, bad, hTakeEq, hPhi, decide_eq_true_eq]
                                          intro idx
                                          have hi := hIff.mp hAll idx
                                          rw [div_eq_mul_inv, div_eq_mul_inv] at hi
                                          linear_combination hi
                                      · simp [jCur, hAll]
                · rcases hCond with ⟨hOk0, _⟩
                  have hNotLt : ¬ sp0.uSlots jCur < v0.2.2.length := fun hlt =>
                    hCondR ⟨hOk0, hSlotV.symm ▸ hlt⟩
                  cases hPhi : Φ (sp0.chainThroughU jCur) (ω.take (sp0.uSlots jCur)) with
                  | none => exact bot_le
                  | some f =>
                      dsimp only [stage4SolveU]
                      rw [dite_eq_left hremK, hd0]
                      have hNotBad : (!(decide (sp0.uSlots jCur < v0.2.2.length) && listStrictlyInc (sp0.slotsThroughU jCur))) = true := by
                        simp [hNotLt]
                      change Pr{let x ← evalPureRew progDet N_max (if (!(decide (sp0.uSlots jCur < v0.2.2.length) && listStrictlyInc (sp0.slotsThroughU jCur))) = true then pure none else _)}[_] ≤ _
                      simp only [hNotBad, ↓reduceIte, evalPureRew_pure, prEvent_pure]; simp
                · exact bot_le
                · exact bot_le
      · have hLen : ω.length = N_max := length_of_mem_support_sampleList N_max ω hω
        cases hRun : runView progDet ω with
        | none => exact le_rfl
        | some v0 =>
            dsimp only
            split_ifs with hCond
            · rcases hCond with ⟨hOk0, _⟩
              dsimp only [okU, stage4OkU, keyOf] at hOk0
              cases hd0 : decode v0 with
              | none => simp [hd0] at hOk0
              | some sp0 =>
                  dsimp only
                  have hKeyV : keyOf v0 = sp0.chainThroughU jCur := by simp [keyOf, hd0]
                  have hLastU : (sp0.chainThroughU jCur).getLastD 0 = sp0.uSlots jCur :=
                    sp0.chainThroughU_getLastD jCur
                  have hSlotV : slotOfKey (keyOf v0) = sp0.uSlots jCur := by rw [hKeyV]; exact hLastU
                  rw [hSlotV, hKeyV]
                  cases hab : abStar (sp0.chainThroughU jCur) (ω.take (sp0.uSlots jCur)) with
                  | none => exact bot_le
                  | some ab =>
                      dsimp only
                      cases hPhi : Φ (sp0.chainThroughU jCur) (ω.take (sp0.uSlots jCur)) with
                      | none =>
                          refine le_trans (le_of_eq ((prEvent_eq_zero_iff _ _).mpr fun x _ hhit => ?_)) bot_le
                          cases hx1 : x.1 <;> simp [hx1, bad, hPhi] at hhit
                      | some f =>
                          by_cases hEx : ∃ x ∈ support (evalPureRew progDet N_max (cont v0)), x.1.isSome
                          · obtain ⟨x0, hx0, hSome0⟩ := hEx
                            obtain ⟨o0, ho0⟩ := Option.isSome_iff_exists.mp hSome0
                            obtain ⟨_, sp', hd', hIncC, hcLtV, huLtV⟩ :=
                              stage4SolveU_support_size decode N_max B rem' v0 x0 o0 hx0 ho0
                            have hspEq : sp' = sp0 := Option.some.inj (hd'.symm.trans hd0)
                            rcases hspEq with rfl
                            have hOrd := listStrictlyInc_slotsThroughC_imp_uSlots_lt sp' hIncC
                            have hTakeAns := runView_ans_take_eq progDet hQG hLen hRun
                            have hDrop : (stage4ChainAt rem' (by omega) sp').dropLast = sp'.chainThroughU jCur := by
                              have hd' := stage4ChainAt_dropLast rem' hrem sp'
                              dsimp only [stage4ChainAt] at hd'
                              rw [dite_eq_right (Nat.succ_ne_zero _), hjEq] at hd'
                              exact hd'
                            have hCurLtNext : sp'.uSlots jCur < stage4SlotAt rem' (by omega) sp' := by
                              dsimp only [stage4SlotAt]
                              split_ifs with hr0
                              · exact hOrd.2.2.1 jCur
                              · exact hOrd.2.1 jCur ⟨k - rem', by omega⟩ (by dsimp only [jCur]; omega)
                            have hNextLtV : stage4SlotAt rem' (by omega) sp' < v0.2.2.length := by
                              dsimp only [stage4SlotAt]
                              split_ifs with hr0
                              · exact hcLtV hr0
                              · exact huLtV ⟨by omega, by omega⟩
                            have hNextLtN : stage4SlotAt rem' (by omega) sp' < N_max :=
                              lt_of_lt_of_le hNextLtV hTakeAns.1
                            have hOkNext : stage4OkAt decode rem' (by omega) (stage4ChainAt rem' (by omega) sp') v0 = true := by
                              by_cases hr0 : rem' = 0
                              · subst hr0
                                dsimp only [stage4OkAt, stage4ChainAt]
                                rw [dite_eq_left rfl, dite_eq_left rfl, sp'.chainThroughC_getLastD]
                                simp [stage4OkC, hd0, hIncC]
                              · dsimp only [stage4OkAt, stage4ChainAt]
                                rw [dite_eq_right hr0, dite_eq_right hr0, sp'.chainThroughU_getLastD]
                                simp [stage4OkU, hd0, hOrd.2.2.2.1]
                            have hTakeNest : (ω.take (stage4SlotAt rem' (by omega) sp')).take (sp'.uSlots jCur) =
                                ω.take (sp'.uSlots jCur) := by
                              rw [List.take_take, Nat.min_eq_left (Nat.le_of_lt hCurLtNext)]
                            have hPhi' : Φ' (stage4ChainAt rem' (by omega) sp')
                                (ω.take (stage4SlotAt rem' (by omega) sp')) =
                                some fun idx o => f idx o - (ab idx).1 * o.uL jCur - (ab idx).2 * o.uR jCur := by
                              dsimp only [Φ']
                              rw [hDrop, hLastU, hTakeNest, hPhi, hab]
                            rw [ite_eq_left ⟨hOkNext, hNextLtN⟩, hPhi']
                            refine le_of_eq (prEvent_congr_pred _ fun x => ?_)
                            cases x.1 with
                            | none => simp
                            | some o => simp [bad, hPhi]
                          · refine le_trans (le_of_eq ((prEvent_eq_zero_iff _ _).mpr fun x hx hhit => ?_)) bot_le
                            cases hx1 : x.1 with
                            | none => simp [hx1] at hhit
                            | some a => exact hEx ⟨x, hx, by simp [hx1]⟩
            · exact bot_le
      · refine prEvent_mono_pred _ fun ω ⟨v, sp, o, f', hRun, hd, hb, hIncC, hPhi', hEq⟩ => ?_
        have hDrop : (stage4ChainAt rem' (by omega) sp).dropLast = sp.chainThroughU jCur := by
          have hd' := stage4ChainAt_dropLast rem' hrem sp
          dsimp only [stage4ChainAt] at hd'
          rw [dite_eq_right (Nat.succ_ne_zero _), hjEq] at hd'
          exact hd'
        have hLastU : (sp.chainThroughU jCur).getLastD 0 = sp.uSlots jCur :=
          sp.chainThroughU_getLastD jCur
        have hOrd := listStrictlyInc_slotsThroughC_imp_uSlots_lt sp hIncC
        have hCurLtNext : sp.uSlots jCur < stage4SlotAt rem' (by omega) sp := by
          dsimp only [stage4SlotAt]
          split_ifs with hr0
          · exact hOrd.2.2.1 jCur
          · exact hOrd.2.1 jCur ⟨k - rem', by omega⟩ (by dsimp only [jCur]; omega)
        have hTakeNest : (ω.take (stage4SlotAt rem' (by omega) sp)).take (sp.uSlots jCur) =
            ω.take (sp.uSlots jCur) := by
          rw [List.take_take, Nat.min_eq_left (Nat.le_of_lt hCurLtNext)]
        dsimp only [Φ'] at hPhi'
        rw [hDrop, hLastU, hTakeNest] at hPhi'
        cases hPhi : Φ (sp.chainThroughU jCur) (ω.take (sp.uSlots jCur)) with
        | none => simp [hPhi] at hPhi'
        | some f =>
            cases hab : abStar (sp.chainThroughU jCur) (ω.take (sp.uSlots jCur)) with
            | none => simp [hPhi, hab] at hPhi'
            | some ab =>
                simp only [hPhi, hab, Option.some.injEq] at hPhi'
                subst hPhi'
                have hChEq : stage4ChainAt (rem' + 1) hrem sp = sp.chainThroughU jCur := by
                  dsimp only [stage4ChainAt]; rw [dite_eq_right (Nat.succ_ne_zero _), hjEq]
                have hSlEq : stage4SlotAt (rem' + 1) hrem sp = sp.uSlots jCur := by
                  dsimp only [stage4SlotAt]; rw [dite_eq_right (Nat.succ_ne_zero _), hjEq]
                refine ⟨v, sp, o, f, hRun, hd, hb, hIncC, by rw [hChEq, hSlEq]; exact hPhi, fun idx => ?_⟩
                have hEqIdx := hEq idx
                have hSumEq :
                    (∑ r : Fin k,
                      if hr : k - (rem' + 1) ≤ r.val then
                        let p := uCoeff r hr (sp.chainThroughU r) (ω.take (sp.uSlots r)) idx
                        p.1 * o.uL r + p.2 * o.uR r
                      else 0) =
                    ((ab idx).1 * o.uL jCur + (ab idx).2 * o.uR jCur) +
                    (∑ r : Fin k,
                      if hr : k - rem' ≤ r.val then
                        let p := uCoeff' r hr (sp.chainThroughU r) (ω.take (sp.uSlots r)) idx
                        p.1 * o.uL r + p.2 * o.uR r
                      else 0) := by
                  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ jCur),
                    ← Finset.add_sum_erase _ _ (Finset.mem_univ jCur)]
                  have hCurTerm :
                      (if hr : k - (rem' + 1) ≤ jCur.val then
                        let p := uCoeff jCur hr (sp.chainThroughU jCur) (ω.take (sp.uSlots jCur)) idx
                        p.1 * o.uL jCur + p.2 * o.uR jCur
                      else 0) = (ab idx).1 * o.uL jCur + (ab idx).2 * o.uR jCur := by
                    have hge : k - (rem' + 1) ≤ jCur.val := by dsimp only [jCur]; omega
                    rw [dite_eq_left hge]
                    dsimp only [uCoeff]
                    rw [dite_eq_left (by dsimp only [jCur]), hab, Option.getD_some]
                  have hCurTerm' :
                      (if hr : k - rem' ≤ jCur.val then
                        let p := uCoeff' jCur hr (sp.chainThroughU jCur) (ω.take (sp.uSlots jCur)) idx
                        p.1 * o.uL jCur + p.2 * o.uR jCur
                      else 0) = 0 := by
                    rw [dite_eq_right (by dsimp only [jCur]; omega)]
                  rw [hCurTerm, hCurTerm', zero_add]
                  congr 1
                  refine Finset.sum_congr rfl fun r hr => ?_
                  have hne : r.val ≠ k - 1 - rem' := fun h =>
                    (Finset.mem_erase.mp hr).1 (Fin.ext (by dsimp only [jCur]; omega))
                  by_cases hge' : k - rem' ≤ r.val
                  · have hge : k - (rem' + 1) ≤ r.val := by omega
                    rw [dite_eq_left hge, dite_eq_left hge']
                    dsimp only [uCoeff]; rw [dite_eq_right hne]
                  · have hnot : ¬ (k - (rem' + 1) ≤ r.val) := by omega
                    rw [dite_eq_right hnot, dite_eq_right hge']
                rw [hSumEq]
                linear_combination hEqIdx

/-! ### Section 4B: Root-Set Finsets & Verifier-Order Undecided Count -/

/-- Root set of `a * u^2 + b * u^{-2} + c = 0` over nonzero `u : F`. -/
def laurentRoots {F : Type} [FieldModel F] [Fintype F] [DecidableEq F]
    (a b c : F) : Finset F :=
  Finset.univ.filter fun u : F => u ≠ 0 ∧ a * (u * u) + b * (u⁻¹ * u⁻¹) + c = 0

lemma mem_laurentRoots {F : Type} [FieldModel F] [Fintype F] [DecidableEq F]
    {a b c u : F} (hu : u ≠ 0) (heq : a * (u * u) + b * (u⁻¹ * u⁻¹) + c = 0) :
    u ∈ laurentRoots a b c :=
  Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu, heq⟩

lemma card_laurentRoots_le_four {F : Type} [FieldModel F] [Fintype F] [DecidableEq F]
    (a b c : F) (hnc : a ≠ 0 ∨ b ≠ 0 ∨ c ≠ 0) :
    (laurentRoots a b c).card ≤ 4 := by
  have hEq : laurentRoots a b c =
      Finset.univ.filter fun u : F => u ≠ 0 ∧ a * (u * u) + b * (u * u)⁻¹ + c = 0 := by
    ext u
    simp only [laurentRoots, Finset.mem_filter, Finset.mem_univ, true_and, mul_inv]
  rw [hEq]
  exact card_filter_laurent_eq_zero_le_four a b c hnc

/-- Root set of `a * c⁻¹ + b = 0` over nonzero `c : F` (`a ≠ 0` gives at most 1 root `-a / b`). -/
def invLinearRoots {F : Type} [FieldModel F] [Fintype F] [DecidableEq F]
    (a b : F) : Finset F :=
  if a ≠ 0 ∧ b ≠ 0 then {-(a * b⁻¹)} else ∅

lemma mem_invLinearRoots {F : Type} [FieldModel F] [Fintype F] [DecidableEq F]
    {a b c : F} (ha : a ≠ 0) (hc : c ≠ 0) (heq : a * c⁻¹ + b = 0) :
    c ∈ invLinearRoots a b := by
  have hb : b ≠ 0 := by
    intro hb0; subst hb0
    rw [add_zero] at heq
    exact mul_ne_zero ha (inv_ne_zero hc) heq
  dsimp only [invLinearRoots]
  rw [ite_eq_left ⟨ha, hb⟩, Finset.mem_singleton]
  have h1 : a + b * c = 0 := by
    have := congrArg (· * c) heq
    simp only [zero_mul, add_mul, mul_assoc, inv_mul_cancel₀ hc, mul_one] at this
    exact this
  have h2 : b * c = -a := eq_neg_of_add_eq_zero_right h1
  calc c = b⁻¹ * (b * c) := by rw [← mul_assoc, inv_mul_cancel₀ hb, one_mul]
    _ = b⁻¹ * (-a) := by rw [h2]
    _ = -(a * b⁻¹) := by ring

lemma card_invLinearRoots_le_one {F : Type} [FieldModel F] [Fintype F] [DecidableEq F]
    (a b : F) : (invLinearRoots a b).card ≤ 1 := by
  dsimp only [invLinearRoots]
  split_ifs <;> simp

/-- Root set of `a * x + b = 0` (`a ≠ 0` gives at most 1 root `-b / a`). -/
def linearRoots {F : Type} [FieldModel F] [Fintype F] [DecidableEq F]
    (a b : F) : Finset F :=
  if a ≠ 0 then {-(b * a⁻¹)} else ∅

lemma mem_linearRoots {F : Type} [FieldModel F] [Fintype F] [DecidableEq F]
    {a b x : F} (ha : a ≠ 0) (heq : a * x + b = 0) :
    x ∈ linearRoots a b := by
  dsimp only [linearRoots]
  rw [ite_eq_left ha, Finset.mem_singleton]
  have h1 : a * x = -b := eq_neg_of_add_eq_zero_left heq
  calc x = a⁻¹ * (a * x) := by rw [← mul_assoc, inv_mul_cancel₀ ha, one_mul]
    _ = a⁻¹ * (-b) := by rw [h1]
    _ = -(b * a⁻¹) := by ring

lemma card_linearRoots_le_one {F : Type} [FieldModel F] [Fintype F] [DecidableEq F]
    (a b : F) : (linearRoots a b).card ≤ 1 := by
  dsimp only [linearRoots]
  split_ifs <;> simp

lemma detEval_congr_getD {ι Ans α : Type} [DecidableEq ι] {roSpec : OracleSpec ι}
    (projAns : (i : ι) → Ans → roSpec.Range i) (aDef : Ans) (tape1 tape2 : List Ans)
    (oa : OracleComp roSpec α) :
    ∀ (rem : Nat), oa.IsTotalQueryBound rem →
    ∀ (cache : roSpec.QueryCache) (births : ι → Option Nat) (realized : Array Ans),
      (∀ t, realized.size ≤ t → t < realized.size + rem → tape1.getD t aDef = tape2.getD t aDef) →
      detEval projAns aDef tape1 oa cache births realized =
        detEval projAns aDef tape2 oa cache births realized := by
  induction oa using OracleComp.inductionOn with
  | pure x => intro _ _ _ _ _ _; rfl
  | query_bind q k ih =>
      intro rem hrem cache births realized hagree
      rw [isTotalQueryBound_query_bind_iff] at hrem
      rw [detEval_query_bind, detEval_query_bind]
      cases hq : cache q with
      | some v =>
          exact ih v (rem - 1) (hrem.2 v) cache births realized fun t h1 h2 => hagree t h1 (by omega)
      | none =>
          have h0 : tape1.getD realized.size aDef = tape2.getD realized.size aDef :=
            hagree realized.size le_rfl (by omega)
          rw [h0]
          exact ih _ (rem - 1) (hrem.2 _) _ _ (realized.push (tape2.getD realized.size aDef)) fun t h1 h2 =>
            hagree t (by rw [Array.size_push] at h1; omega) (by rw [Array.size_push] at h2; omega)

lemma detEval_realized_size_mono {ι Ans α : Type} [DecidableEq ι] {roSpec : OracleSpec ι}
    (projAns : (i : ι) → Ans → roSpec.Range i) (aDef : Ans) (tape : List Ans)
    (oa : OracleComp roSpec α) :
    ∀ (cache : roSpec.QueryCache) (births : ι → Option Nat) (realized : Array Ans),
      realized.size ≤ (detEval projAns aDef tape oa cache births realized).2.2.2.size := by
  induction oa using OracleComp.inductionOn with
  | pure x => intro _ _ _; exact le_rfl
  | query_bind q k ih =>
      intro cache births realized
      rw [detEval_query_bind]
      cases hq : cache q with
      | some v => exact ih v cache births realized
      | none =>
          dsimp only
          have hrec := ih (projAns q (tape.getD realized.size aDef))
            (cache.cacheQuery q (projAns q (tape.getD realized.size aDef)))
            (Function.update births q (some realized.size))
            (realized.push (tape.getD realized.size aDef))
          rw [Array.size_push] at hrec; omega

/-- At any verifier-phase `u`-slot `b_r ≥ qp(ω)`, at most `Q` earlier indices `j < r` can have
`isUndecidedStep modLimbs (detProver >>= verif) ch (ω.take b_r) j = true`. -/
lemma card_filter_undecided_le_Q {F POut Full Proj : Type} [FieldModel F] [Fintype F] [DecidableEq F]
    {k Q N_max : Nat}
    {modLimbs : Limbs4} {ofCanonical : Limbs4 → F} {fallbackZero fallbackOne : F}
    {detProver : OracleComp Sha256ROSpec POut}
    {verif : POut → OracleComp Sha256ROSpec (Option (Full × Proj × List ByteArray))}
    {decode : Stage4View Proj → Option (DecodedStage4 F k)}
    (H : Stage4TraceHyp modLimbs ofCanonical fallbackZero fallbackOne detProver verif decode Q N_max)
    (ω : List Digest32) (ch : List Nat) (r : Fin k) (tail : List Digest32) (v : Stage4View Proj)
    (hLen : ω.length = N_max) (_hCl : ch.length = r.val + 2) (hbN : ch.getLastD 0 < N_max)
    (hRun : runView (detProver >>= verif) (ω.take (ch.getLastD 0) ++ tail) = some v)
    (hOk : stage4OkU decode r (ch.getLastD 0) ch v = true) :
    ((Finset.univ : Finset (Fin k)).filter fun j : Fin k =>
      j.val < r.val ∧ isUndecidedStep modLimbs (detProver >>= verif) ch (ω.take (ch.getLastD 0)) j.val = true).card ≤ Q := by
  dsimp only [stage4OkU] at hOk
  cases hd : decode v with
  | none => simp [hd] at hOk
  | some sp =>
      simp only [hd, Bool.and_eq_true, beq_iff_eq] at hOk
      rcases hOk with ⟨⟨hSlotEq, hIncU⟩, hChEq⟩
      have hOrd := listStrictlyInc_slotsThroughU_imp_lt sp r hIncU
      have hbEq : ch.getLastD 0 = sp.uSlots r := by rw [← hChEq]; exact sp.chainThroughU_getLastD r
      -- Map each undecided `j < r` injectively to `sp.uSlots (j + 1) < qp(ω) ≤ Q`.
      set qp := (detEval (fun _ d => d) default ω detProver ∅ (fun _ => none) #[]).2.2.2.size
      have hqpLe : qp ≤ Q := by
        simpa [qp] using
          detEval_realized_size_le_of_isTotalQueryBound (fun _ d => d) default ω detProver Q H.hQ ∅ (fun _ => none) #[]
      let S := (Finset.univ : Finset (Fin k)).filter fun j : Fin k =>
        j.val < r.val ∧ isUndecidedStep modLimbs (detProver >>= verif) ch (ω.take (ch.getLastD 0)) j.val = true
      let g : Fin k → Nat := fun j => ch.getD (j.val + 2) 0
      have hgEq : ∀ j : Fin k, (hj : j.val < r.val) → g j = sp.uSlots ⟨j.val + 1, by omega⟩ := fun j hj => by
        dsimp only [g]
        rw [← hChEq, List.getD_eq_getElem?_getD,
          List.getElem?_eq_getElem (by rw [chainThroughU_length]; omega),
          Option.getD_some, chainThroughU_getElem_succ sp r (j.val + 1) (by omega)]
      have hgInj : Set.InjOn g ↑S := by
        intro j1 hj1 j2 hj2 heq
        have hj1Lt : j1.val < r.val := (Finset.mem_filter.mp hj1).2.1
        have hj2Lt : j2.val < r.val := (Finset.mem_filter.mp hj2).2.1
        rw [hgEq j1 hj1Lt, hgEq j2 hj2Lt] at heq
        by_contra hne
        rcases lt_or_gt_of_ne (fun h => hne (Fin.ext h)) with hlt | hgt
        · exact Nat.ne_of_lt (hOrd.2 ⟨j1.val + 1, by omega⟩ ⟨j2.val + 1, by omega⟩ (by dsimp; omega) (by dsimp; omega)) heq
        · exact Nat.ne_of_lt (hOrd.2 ⟨j2.val + 1, by omega⟩ ⟨j1.val + 1, by omega⟩ (by dsimp; omega) (by dsimp; omega)) heq.symm
      have hgImg : S.image g ⊆ Finset.range Q := by
        intro t ht
        rcases Finset.mem_image.mp ht with ⟨j, hj, rfl⟩
        rcases (Finset.mem_filter.mp hj).2 with ⟨hjLt, hUndec⟩
        have hj1 : j.val + 1 < k := by omega
        have hNextEq : ch.getD (j.val + 2) 0 = sp.uSlots ⟨j.val + 1, hj1⟩ := hgEq j hjLt
        have hCurEq : ch.getD (j.val + 1) 0 = sp.uSlots j := by
          rw [← hChEq, List.getD_eq_getElem?_getD,
            List.getElem?_eq_getElem (by rw [chainThroughU_length]; omega),
            Option.getD_some, chainThroughU_getElem_succ sp r j.val (by omega)]
        have hNextLeR : sp.uSlots ⟨j.val + 1, hj1⟩ ≤ sp.uSlots r := by
          by_cases he : j.val + 1 = r.val
          · have hfin : (⟨j.val + 1, hj1⟩ : Fin k) = r := Fin.ext he
            rw [hfin]
          · exact Nat.le_of_lt (hOrd.2 ⟨j.val + 1, hj1⟩ r (by dsimp; omega) le_rfl)
        have hCurLtNext : sp.uSlots j < sp.uSlots ⟨j.val + 1, hj1⟩ :=
          hOrd.2 j ⟨j.val + 1, hj1⟩ (by dsimp; omega) (by dsimp; omega)
        -- Build an `N_max`-length tape `ω'` agreeing with `ω` on `0..b_r` and producing `v`!
        let ω' : List Digest32 := (ω.take (ch.getLastD 0) ++ tail).take N_max ++
          List.replicate (N_max - (ω.take (ch.getLastD 0) ++ tail).length) default
        have hω'Len : ω'.length = N_max := by
          dsimp only [ω']
          rw [List.length_append, List.length_take, List.length_replicate]
          omega
        have hTakePref : ω'.take (ch.getLastD 0) = ω.take (ch.getLastD 0) := by
          dsimp only [ω']
          have hPrefLen : (ω.take (ch.getLastD 0)).length = ch.getLastD 0 :=
            List.length_take_of_le (by omega)
          rw [List.take_append_of_le_length (by rw [List.length_take, List.length_append, hPrefLen]; omega),
            List.take_take, Nat.min_eq_left (Nat.le_of_lt hbN), List.take_append_of_le_length (by omega),
            List.take_take, Nat.min_self]
        have hRun' : runView (detProver >>= verif) ω' = some v := by
          have hDetEq : detEval (fun _ d => d) default ω' (detProver >>= verif) ∅ (fun _ => none) #[] =
              detEval (fun _ d => d) default (ω.take (ch.getLastD 0) ++ tail) (detProver >>= verif) ∅ (fun _ => none) #[] := by
            refine detEval_congr_getD (fun _ d => d) default ω' (ω.take (ch.getLastD 0) ++ tail)
              (detProver >>= verif) N_max H.hQG ∅ (fun _ => none) #[] fun t _ ht => ?_
            simp only [Array.size_empty, Nat.zero_add] at ht
            dsimp only [ω']
            by_cases hlt : t < (ω.take (ch.getLastD 0) ++ tail).length
            · rw [List.getD_eq_getElem?_getD, List.getElem?_append_left (by rw [List.length_take]; omega),
                List.getElem?_take_of_lt ht, List.getD_eq_getElem?_getD]
            · rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by rw [List.length_take]; omega),
                List.getElem?_replicate, ite_eq_left (by rw [List.length_take]; omega), Option.getD_some,
                List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega), Option.getD_none]
          dsimp only [runView, evalDetPure] at hRun ⊢
          rw [hDetEq]; exact hRun
        -- Show `sp.uSlots (j+1) < qp`, for otherwise `H.hVerifOrderU` contradicts `hUndec`!
        refine Finset.mem_range.mpr (lt_of_lt_of_le ?_ hqpLe)
        by_contra hNotLt
        rw [hgEq j hjLt] at hNotLt
        have hGeQp : qp ≤ sp.uSlots ⟨j.val + 1, hj1⟩ := Nat.le_of_not_lt hNotLt
        have hQpEq : (detEval (fun _ d => d) default ω' detProver ∅ (fun _ => none) #[]).2.2.2.size = qp := by
          have h1 := detEval_eq_runPrefix (ω.take (ch.getLastD 0)) (ω.drop (ch.getLastD 0)) detProver
            ∅ (fun _ => none) #[] (Nat.zero_le _)
          have h2 := detEval_eq_runPrefix (ω'.take (ch.getLastD 0)) (ω'.drop (ch.getLastD 0)) detProver
            ∅ (fun _ => none) #[] (Nat.zero_le _)
          rw [List.take_append_drop] at h1 h2
          rw [hTakePref] at h2
          cases hrp : runPrefix (ω.take (ch.getLastD 0)) detProver ∅ (fun _ => none) #[] with
          | inl res =>
              rw [hrp] at h1 h2
              rw [h2, ← h1]
          | inr st =>
              rcases st with ⟨qP, kP, cP, bP, rP⟩
              rw [hrp] at h1
              dsimp only at h1
              have hLenP : (ω.take (ch.getLastD 0)).length = ch.getLastD 0 := List.length_take_of_le (by omega)
              have hge1 : rP.size < qp := by
                dsimp only [qp]
                rw [h1.2.2, detEval_query_bind, h1.1]; dsimp only
                have hmono := detEval_realized_size_mono (fun _ d => d) default ω (kP (ω.getD rP.size default))
                  (cP.cacheQuery qP (ω.getD rP.size default)) (Function.update bP qP (some rP.size))
                  (rP.push (ω.getD rP.size default))
                rw [Array.size_push] at hmono; omega
              have hszEq : rP.size = ch.getLastD 0 := h1.2.1.trans hLenP
              omega
        dsimp only [isUndecidedStep] at hUndec
        rw [hNextEq, hCurEq] at hUndec
        have hTakeNextEq : (ω.take (ch.getLastD 0)).take (sp.uSlots ⟨j.val + 1, hj1⟩) =
            ω'.take (sp.uSlots ⟨j.val + 1, hj1⟩) := by
          rw [← hTakePref, List.take_take, Nat.min_eq_left (hbEq ▸ hNextLeR)]
        rw [hTakeNextEq] at hUndec
        cases hrpN : runPrefix (ω'.take (sp.uSlots ⟨j.val + 1, hj1⟩)) (detProver >>= verif) ∅ (fun _ => none) #[] with
        | inl _ => simp [hrpN] at hUndec
        | inr stN =>
            rcases stN with ⟨qN, kN, cN, bN, rN⟩
            rw [hrpN] at hUndec
            dsimp only at hUndec
            have hIncJ1 : listStrictlyInc (sp.slotsThroughU ⟨j.val + 1, hj1⟩) = true := by
              have hMapEq : (List.finRange (r.val + 1)).map (fun i => sp.uSlots ⟨i.val, by omega⟩) =
                  (List.finRange (j.val + 1 + 1)).map (fun i => sp.uSlots ⟨i.val, by omega⟩) ++
                  ((List.finRange (r.val + 1)).drop (j.val + 1 + 1)).map (fun i => sp.uSlots ⟨i.val, by omega⟩) := by
                apply List.ext_getElem
                · simp; omega
                · intro idx h1 h2
                  by_cases hlt : idx < j.val + 1 + 1
                  · rw [List.getElem_append_left (by simp; omega)]
                    simp
                  · rw [List.getElem_append_right (by simp; omega)]
                    simp only [List.length_map, List.length_finRange, List.getElem_map, List.getElem_finRange, List.getElem_drop]
                    apply congrArg sp.uSlots
                    exact Fin.ext (by simp; omega)
              have hSplit : sp.slotsThroughU r =
                  sp.slotsThroughU ⟨j.val + 1, hj1⟩ ++
                  ((List.finRange (r.val + 1)).drop (j.val + 1 + 1)).map (fun i => sp.uSlots ⟨i.val, by omega⟩) := by
                dsimp only [DecodedStage4.slotsThroughU]
                rw [hMapEq, List.append_assoc]
              rw [hSplit] at hIncU
              exact listStrictlyInc_append_left _ _ hIncU
            have hDecTrue := H.hVerifOrderU ω' v sp j hj1 hω'Len hRun' hd hIncJ1
              (by rw [hQpEq]; exact hGeQp) qN kN cN bN rN hrpN
            have hSeedEq : (ω.take (ch.getLastD 0)).getD (sp.uSlots j) default = ω'.getD (sp.uSlots j) default := by
              have hltR : sp.uSlots j < ch.getLastD 0 := lt_of_lt_of_le hCurLtNext (hbEq ▸ hNextLeR)
              rw [← hTakePref, List.getD_eq_getElem?_getD, List.getElem?_take_of_lt hltR, List.getD_eq_getElem?_getD]
            rw [hSeedEq, hDecTrue] at hUndec
            exact Bool.false_ne_true hUndec
      calc S.card = (S.image g).card := (Finset.card_image_of_injOn hgInj).symm
        _ ≤ (Finset.range Q).card := Finset.card_le_card hgImg
        _ = Q := Finset.card_range Q

/-- Integrated 3-case pre-sample bound for the SUM over `j : Fin k` of strictly-later `u`-round
events (`j < r` with `isUndecidedStep ... j = true`). Swapping `∑ j` inside `∫⁻ ω` bounds prover
slots globally via `hKeyAllU` and bounds undecided pairs `(j, r)` at verifier slots via
`card_filter_undecided_le_Q` (`≤ min (k * (k - 1) / 2) (k * Q)`). -/
lemma sum_allU_pairs_threeCase_le {F POut Full Proj : Type} [FieldModel F] [Fintype F] [DecidableEq F]
    {k Q N_max : Nat}
    {modLimbs : Limbs4} {ofCanonical : Limbs4 → F} {fallbackZero fallbackOne : F}
    {detProver : OracleComp Sha256ROSpec POut}
    {verif : POut → OracleComp Sha256ROSpec (Option (Full × Proj × List ByteArray))}
    {decode : Stage4View Proj → Option (DecodedStage4 F k)}
    (H : Stage4TraceHyp modLimbs ofCanonical fallbackZero fallbackOne detProver verif decode Q N_max)
    (cNum cEnd cDen cFP : Nat) (hcDen : 0 < cDen)
    (hRangeDup : letI : MeasurableSpace (List Digest32) := ⊤
      (∑ t ∈ Finset.range Q,
        ∫⁻ ω : List Digest32, (2 : ℝ≥0∞) ^ listDupCount (ω.take t) ∂𝒟[sampleList (Ans := Digest32) N_max]) ≤
        ((cNum : ℝ≥0∞) / (cDen : ℝ≥0∞)) * (Q : ℝ≥0∞))
    (hEndDup : letI : MeasurableSpace (List Digest32) := ⊤
      (∫⁻ ω : List Digest32, (2 : ℝ≥0∞) ^ listDupCount ω ∂𝒟[sampleList (Ans := Digest32) N_max]) ≤
        (cEnd : ℝ≥0∞) / (cDen : ℝ≥0∞))
    (hFPInt : letI : MeasurableSpace (List Digest32) := ⊤
      (∫⁻ ω : List Digest32, (2 : ℝ≥0∞) ^ listDupCount ω * (fieldPairs modLimbs ofCanonical ω : ℝ≥0∞)
        ∂𝒟[sampleList (Ans := Digest32) N_max]) ≤ (cFP : ℝ≥0∞))
    (ancSeedsOf : Fin k → List Nat → List Digest32 → Finset Digest32)
    (hCardA : ∀ j ch pref, (ancSeedsOf j ch pref).card ≤ k - 1 - j.val)
    (targetOf : Fin k → List Nat → List Digest32 → Sha256ROSpec.QueryCache → Finset F) (R : Nat)
    (hCardT : ∀ j ch pref cA, (targetOf j ch pref cA).card ≤ R)
    (hTargetExt : ∀ j ch pref c1 c2,
      (∀ s ∈ ancSeedsOf j ch pref, stage4SeedDecided modLimbs true c1 s = true) →
      (∀ q v, c1 q = some v → c2 q = some v) →
      targetOf j ch pref c2 = targetOf j ch pref c1)
    (E_run : Fin k → Fin k → List Nat → List Digest32 → Stage4View Proj → Prop)
    (hEventImp : ∀ (ω : List Digest32) (j r : Fin k) (ch : List Nat) (v : Stage4View Proj),
      ω.length = N_max → ch.getLastD 0 < v.2.2.length →
      runView (detProver >>= verif) ω = some v →
      stage4OkU decode r (ch.getLastD 0) ch v = true → E_run j r ch ω v →
      let b := ch.getLastD 0
      let cFinal := (detEval (fun _ d => d) default ω (detProver >>= verif) ∅ (fun _ => none) #[]).2.1
      j.val < r.val ∧ ch.length = r.val + 2 ∧
      isUndecidedStep modLimbs (detProver >>= verif) ch (ω.take b) j.val = true ∧
      (∀ q k' c' b' r',
        runPrefix (ω.take b) (detProver >>= verif) ∅ (fun _ => none) #[] = Sum.inr ⟨q, k', c', b', r'⟩ →
        !isExpandQuery q = true) ∧
      (∀ s ∈ ancSeedsOf j ch (ω.take b), stage4SeedDecided modLimbs true cFinal s = true) ∧
      stage4SeedDecided modLimbs true cFinal (ω.getD b default) = true ∧
      stage4DecodeSeed modLimbs ofCanonical fallbackOne true cFinal (ω.getD b default) ∈
        targetOf j ch (ω.take b) cFinal) :
    (∑ j : Fin k,
      Pr{let ω ← sampleList (Ans := Digest32) N_max}[
        ∃ (r : Fin k) (ch : List Nat) (v : Stage4View Proj),
          ch.getLastD 0 < v.2.2.length ∧ runView (detProver >>= verif) ω = some v ∧
          stage4OkU decode r (ch.getLastD 0) ch v = true ∧ E_run j r ch ω v]) ≤
    (((3 * cNum * R * (k - 1) + cNum * (k * (k - 1) / 2 + (1 + R) * (k - 1)) + cDen * (cFP + 1) * (k - 1)) * Q +
      (3 * cEnd * R + cEnd * (1 + k + R) + cDen * (cFP + 1)) * min (k * (k - 1) / 2) (k * Q) : Nat) : ℝ≥0∞) /
      (((3 * cDen : Nat) : ℝ≥0∞) * ((FieldModel.modulus F - 1 : Nat) : ℝ≥0∞)) := by
  classical
  let : MeasurableSpace (List Digest32) := ⊤
  set progDet := detProver >>= verif
  let okAllU : List Nat → Stage4View Proj → Bool := fun ch v =>
    if h : 2 ≤ ch.length ∧ ch.length - 2 < k then
      stage4OkU decode ⟨ch.length - 2, h.2⟩ (ch.getLastD 0) ch v
    else false
  let KeysAt : List Digest32 → Finset (List Nat) := fun ω =>
    (Finset.univ : Finset (Fin N_max)).biUnion fun j =>
      if hLen : ω.length = N_max then
        (H.hKeyAllU j.val (ω.take j.val) (List.length_take_of_le (by omega))).choose.filter
          (fun ch => ch.getLastD 0 = j.val)
      else ∅
  let AllKeys : Finset (List Nat) := (sampleList_finite_support N_max).toFinset.biUnion KeysAt
  have hAllLt : ∀ ch ∈ AllKeys, ch.getLastD 0 < N_max := by
    intro ch hch
    rcases Finset.mem_biUnion.mp hch with ⟨ω, _, hK⟩
    rcases Finset.mem_biUnion.mp hK with ⟨j, _, hJ⟩
    split_ifs at hJ with hLen
    · rw [(Finset.mem_filter.mp hJ).2]; exact j.isLt
    · simp at hJ
  have hMemAll : ∀ ω ∈ support (sampleList (Ans := Digest32) N_max), ∀ (r : Fin k) ch v,
      ch.getLastD 0 < v.2.2.length → ch.length = r.val + 2 →
      runView progDet ω = some v → stage4OkU decode r (ch.getLastD 0) ch v = true → ch ∈ AllKeys := by
    intro ω hω r ch v hlt hcl hr hok
    have hLen : ω.length = N_max := length_of_mem_support_sampleList N_max ω hω
    have hbN : ch.getLastD 0 < N_max := lt_of_lt_of_le hlt (runView_ans_take_eq progDet H.hQG hLen hr).1
    refine Finset.mem_biUnion.mpr ⟨ω, (Set.Finite.mem_toFinset _).mpr hω, ?_⟩
    refine Finset.mem_biUnion.mpr ⟨⟨ch.getLastD 0, hbN⟩, Finset.mem_univ _, ?_⟩
    rw [dite_eq_left hLen]
    have hspec := (H.hKeyAllU (ch.getLastD 0) (ω.take (ch.getLastD 0)) (List.length_take_of_le (by omega))).choose_spec
    have hokAll : okAllU ch v = true := by
      dsimp only [okAllU]
      have hcond : 2 ≤ ch.length ∧ ch.length - 2 < k := ⟨by omega, by omega⟩
      rw [dite_eq_left hcond]
      have hfin : (⟨ch.length - 2, hcond.2⟩ : Fin k) = r := Fin.ext (by dsimp only; omega)
      rwa [hfin]
    refine Finset.mem_filter.mpr ⟨hspec.2 ch (ω.drop (ch.getLastD 0)) v
      (by rwa [List.take_append_drop]) hokAll rfl, rfl⟩
  let W : Fin k → List Nat → List Digest32 → ℝ≥0∞ := fun j ch pref =>
    Pr{let tail ← sampleList (Ans := Digest32) (N_max - ch.getLastD 0)}[
      ∃ (r : Fin k) (v : Stage4View Proj),
        ch.getLastD 0 < v.2.2.length ∧ runView progDet (pref ++ tail) = some v ∧
        stage4OkU decode r (ch.getLastD 0) ch v = true ∧ E_run j r ch (pref ++ tail) v]
  have hUnion :
      (∑ j : Fin k,
        Pr{let ω ← sampleList (Ans := Digest32) N_max}[
          ∃ (r : Fin k) (ch : List Nat) (v : Stage4View Proj),
            ch.getLastD 0 < v.2.2.length ∧ runView progDet ω = some v ∧
            stage4OkU decode r (ch.getLastD 0) ch v = true ∧ E_run j r ch ω v]) ≤
      ∫⁻ ω : List Digest32,
        (∑ ch ∈ AllKeys, ∑ j : Fin k, W j ch (ω.take (ch.getLastD 0)))
        ∂𝒟[sampleList (Ans := Digest32) N_max] := by
    have hPerJ : ∀ j : Fin k,
        Pr{let ω ← sampleList (Ans := Digest32) N_max}[
          ∃ (r : Fin k) (ch : List Nat) (v : Stage4View Proj),
            ch.getLastD 0 < v.2.2.length ∧ runView progDet ω = some v ∧
            stage4OkU decode r (ch.getLastD 0) ch v = true ∧ E_run j r ch ω v] ≤
        ∑ ch ∈ AllKeys,
          ∫⁻ ω : List Digest32, W j ch (ω.take (ch.getLastD 0)) ∂𝒟[sampleList (Ans := Digest32) N_max] := by
      intro j
      rw [prEvent_eq_evalDist_of_discrete, ← MeasureTheory.lintegral_indicator_one MeasurableSet.of_discrete]
      have hPt : ∀ ω ∈ support (sampleList (Ans := Digest32) N_max),
          Set.indicator {ω | ∃ (r : Fin k) (ch : List Nat) (v : Stage4View Proj),
            ch.getLastD 0 < v.2.2.length ∧ runView progDet ω = some v ∧
            stage4OkU decode r (ch.getLastD 0) ch v = true ∧ E_run j r ch ω v} 1 ω ≤
          ∑ ch ∈ AllKeys,
            if ∃ (r : Fin k) (v : Stage4View Proj),
              ch.getLastD 0 < v.2.2.length ∧ runView progDet ω = some v ∧
              stage4OkU decode r (ch.getLastD 0) ch v = true ∧ E_run j r ch ω v
            then (1 : ℝ≥0∞) else 0 := by
        intro ω hω
        have hLen : ω.length = N_max := length_of_mem_support_sampleList N_max ω hω
        by_cases hEx : ∃ (r : Fin k) (ch : List Nat) (v : Stage4View Proj),
            ch.getLastD 0 < v.2.2.length ∧ runView progDet ω = some v ∧
            stage4OkU decode r (ch.getLastD 0) ch v = true ∧ E_run j r ch ω v
        · rcases hEx with ⟨r, ch, v, hlt, hr, hok, hE⟩
          have hcl := (hEventImp ω j r ch v hLen hlt hr hok hE).2.1
          have hIn := hMemAll ω hω r ch v hlt hcl hr hok
          have hmem : ω ∈ {ω | ∃ (r : Fin k) (ch : List Nat) (v : Stage4View Proj),
              ch.getLastD 0 < v.2.2.length ∧ runView progDet ω = some v ∧
              stage4OkU decode r (ch.getLastD 0) ch v = true ∧ E_run j r ch ω v} :=
            ⟨r, ch, v, hlt, hr, hok, hE⟩
          rw [Set.indicator_of_mem hmem, Pi.one_apply]
          refine le_trans ?_ (Finset.single_le_sum (fun _ _ => bot_le) hIn)
          rw [ite_eq_left ⟨r, v, hlt, hr, hok, hE⟩]
        · rw [Set.indicator_of_notMem hEx]; exact bot_le
      refine (MeasureTheory.lintegral_mono_ae
        (evalDist.ae_of_forall_mem_support _ _ MeasurableSet.of_discrete hPt)).trans ?_
      rw [MeasureTheory.lintegral_finsetSum _ fun _ _ => Measurable.of_discrete]
      refine Finset.sum_le_sum fun ch hch => ?_
      have hbN := hAllLt ch hch
      have hTakeEq := evalDistEq_sampleList_take (Nat.le_of_lt hbN)
      have hTakeBack : (∫⁻ ω : List Digest32, W j ch (ω.take (ch.getLastD 0)) ∂𝒟[sampleList (Ans := Digest32) N_max]) =
          ∫⁻ pref : List Digest32, W j ch pref ∂𝒟[sampleList (Ans := Digest32) (ch.getLastD 0)] := by
        rw [← hTakeEq.evalDist_eq, lintegral_evalDist_map_of_discrete]
      rw [hTakeBack, lintegral_sampleList_split (ch.getLastD 0) (Nat.le_of_lt hbN)]
      refine le_of_eq (MeasureTheory.lintegral_congr_ae (Filter.Eventually.of_forall fun pref => ?_))
      dsimp only [W]
      rw [prEvent_eq_evalDist_of_discrete, ← MeasureTheory.lintegral_indicator_one MeasurableSet.of_discrete]
      refine MeasureTheory.lintegral_congr fun tail => ?_
      by_cases h : ∃ (r : Fin k) (v : Stage4View Proj),
          ch.getLastD 0 < v.2.2.length ∧ runView progDet (pref ++ tail) = some v ∧
          stage4OkU decode r (ch.getLastD 0) ch v = true ∧ E_run j r ch (pref ++ tail) v <;>
        simp [Set.indicator]
    refine (Finset.sum_le_sum fun j _ => hPerJ j).trans_eq ?_
    rw [Finset.sum_comm]
    simp_rw [← MeasureTheory.lintegral_finsetSum _ fun _ _ => Measurable.of_discrete]
  refine hUnion.trans ?_
  set V_cap := min (k * (k - 1) / 2) (k * Q)
  let cProvTot : ℝ≥0∞ :=
    (((k - 1) * R : Nat) : ℝ≥0∞) / ((FieldModel.modulus F - 1 : Nat) : ℝ≥0∞) +
    ((k * (k - 1) / 2 + (1 + R) * (k - 1) : Nat) : ℝ≥0∞) / (2 ^ 256 : ℝ≥0∞)
  let cVerEach : ℝ≥0∞ :=
    (R : ℝ≥0∞) / ((FieldModel.modulus F - 1 : Nat) : ℝ≥0∞) +
    ((1 + k + R : Nat) : ℝ≥0∞) / (2 ^ 256 : ℝ≥0∞)
  have hPtSum : ∀ ω ∈ support (sampleList (Ans := Digest32) N_max),
      (∑ ch ∈ AllKeys, ∑ j : Fin k, W j ch (ω.take (ch.getLastD 0))) ≤
      (∑ t ∈ Finset.range Q, (2 : ℝ≥0∞) ^ listDupCount (ω.take t)) * cProvTot +
      ((V_cap : ℝ≥0∞) * (2 : ℝ≥0∞) ^ listDupCount ω) * cVerEach +
      (((k - 1 : Nat) : ℝ≥0∞) * (Q : ℝ≥0∞) + (V_cap : ℝ≥0∞)) * ((2 : ℝ≥0∞) ^ listDupCount ω *
        ((fieldPairs modLimbs ofCanonical ω : ℝ≥0∞) + w512 (bad512Eval modLimbs ω progDet {}).2) /
          (2 ^ 256 : ℝ≥0∞)) := by
    intro ω hω
    have hLen : ω.length = N_max := length_of_mem_support_sampleList N_max ω hω
    set qp := (detEval (fun _ d => d) default ω detProver ∅ (fun _ => none) #[]).2.2.2.size
    have hqpLe : qp ≤ Q := by
      simpa [qp] using detEval_realized_size_le_of_isTotalQueryBound (fun _ d => d) default ω detProver Q H.hQ ∅ (fun _ => none) #[]
    let S_act : Finset (List Nat) := AllKeys.filter fun ch =>
      ∃ (j r : Fin k) (tail : List Digest32) (v : Stage4View Proj),
        ch.getLastD 0 < v.2.2.length ∧ runView progDet (ω.take (ch.getLastD 0) ++ tail) = some v ∧
        stage4OkU decode r (ch.getLastD 0) ch v = true ∧ E_run j r ch (ω.take (ch.getLastD 0) ++ tail) v ∧
        tail.length = N_max - ch.getLastD 0
    let S_prov := S_act.filter fun ch => ch.getLastD 0 < qp
    let S_ver := S_act.filter fun ch => ¬ ch.getLastD 0 < qp
    have hProvCard : S_prov.card ≤ ∑ t ∈ Finset.range Q, 2 ^ listDupCount (ω.take t) := by
      have hFib : S_prov.card = ∑ t ∈ Finset.range Q, (S_prov.filter fun ch => ch.getLastD 0 = t).card := by
        rw [← Finset.card_biUnion]
        · congr 1; ext ch
          simp only [Finset.mem_biUnion, Finset.mem_range, Finset.mem_filter]
          constructor
          · intro hP
            exact ⟨ch.getLastD 0, lt_of_lt_of_le (Finset.mem_filter.mp hP).2 hqpLe, hP, rfl⟩
          · rintro ⟨_, _, hP, _⟩; exact hP
        · intro a _ b _ hab
          refine Finset.disjoint_left.mpr fun ch ha hb => hab ?_
          exact ((Finset.mem_filter.mp ha).2).symm.trans (Finset.mem_filter.mp hb).2
      rw [hFib]
      refine Finset.sum_le_sum fun t ht => ?_
      have htN : t < N_max := lt_of_lt_of_le (Finset.mem_range.mp ht) H.hQle
      rcases H.hKeyAllU t (ω.take t) (List.length_take_of_le (by omega)) with ⟨St, hStC, hStM⟩
      refine (Finset.card_le_card fun ch hch => ?_).trans hStC
      rcases Finset.mem_filter.mp hch with ⟨hP, hLast⟩
      rcases (Finset.mem_filter.mp (Finset.mem_filter.mp hP).1).2 with ⟨j, r, tail, v, hlt, hr, hok, hE, hTL⟩
      have hPrefLen : (ω.take t).length = t := List.length_take_of_le (by omega)
      have hLenT : (ω.take t ++ tail).length = N_max := by rw [List.length_append, hPrefLen, ← hLast, hTL]; omega
      rw [hLast] at hr hlt hok hE
      have hcl := (hEventImp (ω.take t ++ tail) j r ch v hLenT (hLast.symm ▸ hlt) hr (hLast.symm ▸ hok) hE).2.1
      have hokAll : okAllU ch v = true := by
        dsimp only [okAllU]
        have hcond : 2 ≤ ch.length ∧ ch.length - 2 < k := ⟨by omega, by omega⟩
        rw [dite_eq_left hcond]
        have hfin : (⟨ch.length - 2, hcond.2⟩ : Fin k) = r := Fin.ext (by dsimp only; omega)
        rw [hfin, hLast]; exact hok
      exact hStM ch tail v hr hokAll hLast
    have hProvUnif : S_prov.card ≤ Q * 2 ^ listDupCount ω := by
      refine hProvCard.trans ?_
      calc _ ≤ ∑ _t ∈ Finset.range Q, 2 ^ listDupCount ω := Finset.sum_le_sum fun t _ =>
              Nat.pow_le_pow_right (by norm_num) (listDupCount_take_le ω t)
        _ = Q * 2 ^ listDupCount ω := by simp [Finset.sum_const, smul_eq_mul]
    have hEachR : ∀ r : Fin k, (S_ver.filter fun ch => ch.length = r.val + 2).card ≤ 2 ^ listDupCount ω := by
      intro r
      by_cases hNe : (S_ver.filter fun ch => ch.length = r.val + 2).Nonempty
      · rcases hNe with ⟨ch0, hch0⟩
        have hV0 := (Finset.mem_filter.mp hch0).1
        have hGe0 : qp ≤ ch0.getLastD 0 := Nat.le_of_not_lt (Finset.mem_filter.mp hV0).2
        have hAct0 := (Finset.mem_filter.mp hV0).1
        have hb0N := hAllLt ch0 (Finset.mem_filter.mp hAct0).1
        rcases (Finset.mem_filter.mp hAct0).2 with ⟨j0, r0, t0, v0, hlt0, hr0, hok0, hE0, hTL0⟩
        have hLen0 : (ω.take (ch0.getLastD 0) ++ t0).length = N_max := by
          rw [List.length_append, List.length_take_of_le (by omega), hTL0]; omega
        have hr0Eq : r0 = r := by
          have hcl0 := (hEventImp _ j0 r0 ch0 v0 hLen0 hlt0 hr0 hok0 hE0).2.1
          have hcl := (Finset.mem_filter.mp hch0).2
          exact Fin.ext (by omega)
        subst hr0Eq
        set b0 := ch0.getLastD 0
        have hSlot0 : stage4SlotU decode r0 v0 = some b0 := by
          dsimp only [stage4OkU] at hok0
          cases hdv : decode v0 with
          | none => simp [hdv] at hok0
          | some sp0 =>
              simp only [hdv, Bool.and_eq_true, beq_iff_eq] at hok0
              simp [stage4SlotU, hdv, hok0.1.2, hok0.1.1]
        rcases H.hKeyAllU b0 (ω.take b0) (List.length_take_of_le (by omega)) with ⟨Sb, hSbC, hSbM⟩
        have hSub : S_ver.filter (fun ch => ch.length = r0.val + 2) ⊆ Sb := by
          intro ch hch
          rcases Finset.mem_filter.mp hch with ⟨hV, hcl⟩
          have hGe : qp ≤ ch.getLastD 0 := Nat.le_of_not_lt (Finset.mem_filter.mp hV).2
          have hAct := (Finset.mem_filter.mp hV).1
          have hbN := hAllLt ch (Finset.mem_filter.mp hAct).1
          rcases (Finset.mem_filter.mp hAct).2 with ⟨j', r', t', v', hlt', hr', hok', hE', hTL'⟩
          have hLen' : (ω.take (ch.getLastD 0) ++ t').length = N_max := by
            rw [List.length_append, List.length_take_of_le (by omega), hTL']; omega
          have hr'Eq : r' = r0 := by
            have := (hEventImp _ j' r' ch v' hLen' hlt' hr' hok' hE').2.1
            exact Fin.ext (by omega)
          subst hr'Eq
          have hSlot' : stage4SlotU decode r' v' = some (ch.getLastD 0) := by
            dsimp only [stage4OkU] at hok'
            cases hdv : decode v' with
            | none => simp [hdv] at hok'
            | some sp' =>
                simp only [hdv, Bool.and_eq_true, beq_iff_eq] at hok'
                simp [stage4SlotU, hdv, hok'.1.2, hok'.1.1]
          have hbEq : ch.getLastD 0 = b0 :=
            H.hUniqU r' ω (ch.getLastD 0) b0 t' t0 v' v0 hGe hGe0 (by omega) (by omega) hr' hSlot' hr0 hSlot0
          have hokAll : okAllU ch v' = true := by
            dsimp only [okAllU]
            have hcond : 2 ≤ ch.length ∧ ch.length - 2 < k := ⟨by omega, by omega⟩
            rw [dite_eq_left hcond]
            have hfin : (⟨ch.length - 2, hcond.2⟩ : Fin k) = r' := Fin.ext (by dsimp only; omega)
            rwa [hfin]
          exact hSbM ch t' v' (hbEq ▸ hr') hokAll hbEq
        exact (Finset.card_le_card hSub).trans
          (hSbC.trans (Nat.pow_le_pow_right (by norm_num) (listDupCount_take_le ω b0)))
      · rw [Finset.not_nonempty_iff_eq_empty.mp hNe, Finset.card_empty]; exact Nat.zero_le _
    let tailTerm : ℝ≥0∞ :=
      ((fieldPairs modLimbs ofCanonical ω : ℝ≥0∞) + w512 (bad512Eval modLimbs ω progDet {}).2) / (2 ^ 256 : ℝ≥0∞)
    have hBoundAt : ∀ (j : Fin k) (ch : List Nat), ch ∈ AllKeys →
        (∃ (r : Fin k) (tail : List Digest32) (v : Stage4View Proj),
          ch.getLastD 0 < v.2.2.length ∧ runView progDet (ω.take (ch.getLastD 0) ++ tail) = some v ∧
          stage4OkU decode r (ch.getLastD 0) ch v = true ∧ E_run j r ch (ω.take (ch.getLastD 0) ++ tail) v ∧
          tail.length = N_max - ch.getLastD 0) →
        W j ch (ω.take (ch.getLastD 0)) ≤
        ((R : ℝ≥0∞) / ((FieldModel.modulus F - 1 : Nat) : ℝ≥0∞) +
          ((1 + (k - 1 - j.val) + R : Nat) : ℝ≥0∞) / (2 ^ 256 : ℝ≥0∞)) + tailTerm := by
      intro j ch hIn ⟨r0, tail0, v0, hlt0, hr0, hok0, hE0, hTLen0⟩
      have hbN := hAllLt ch hIn
      set b := ch.getLastD 0
      set pref := ω.take b
      have hPrefLen : pref.length = b := List.length_take_of_le (by omega)
      have hLen0 : (pref ++ tail0).length = N_max := by rw [List.length_append, hPrefLen, hTLen0]; omega
      obtain ⟨q_b, k_b, cPre0, bPre0, rPre0, hrun⟩ :=
        runPrefix_isInr_of_lt_ans_length progDet pref tail0 v0 hr0 (by omega)
      have hNotExp : !isExpandQuery q_b = true := by
        have hImp0 := hEventImp (pref ++ tail0) j r0 ch v0 hLen0 hlt0 hr0 hok0 hE0
        have hTake0 : (pref ++ tail0).take b = pref := List.take_left' hPrefLen
        exact hImp0.2.2.2.1 q_b k_b cPre0 bPre0 rPre0 (hTake0.symm ▸ hrun)
      have hmatch := runPrefixBad512_matches_runPrefix modLimbs pref progDet {} (fun _ => none)
      cases hrpB : runPrefixBad512 modLimbs pref progDet {} with
      | inl _ => rw [hrun, hrpB] at hmatch; exact False.elim hmatch
      | inr pB =>
          rcases pB with ⟨qB, kB, stPre0⟩
          rw [hrun, hrpB] at hmatch
          rcases hmatch with ⟨rfl, rfl, _, _⟩
          have hWLe : W j ch pref ≤
              Pr{let tail ← sampleList (Ans := Digest32) (N_max - pref.length)}[
                let cFinal := (detEval (fun _ d => d) default (pref ++ tail) progDet ∅ (fun _ => none) #[]).2.1
                let d_b := (pref ++ tail).getD pref.length default
                (∀ s ∈ ancSeedsOf j ch pref, stage4SeedDecided modLimbs true cFinal s = true) ∧
                  stage4SeedDecided modLimbs true cFinal d_b = true ∧
                  stage4DecodeSeed modLimbs ofCanonical fallbackOne true cFinal d_b ∈ targetOf j ch pref cFinal] := by
            dsimp only [W]
            rw [hPrefLen]
            refine prEvent_mono_support _ fun tail htail ⟨r, v, hlt, hr, hok, hE⟩ => ?_
            have hTLen : tail.length = N_max - b := length_of_mem_support_sampleList _ tail htail
            have hLenT : (pref ++ tail).length = N_max := by rw [List.length_append, hPrefLen, hTLen]; omega
            have hTakeT : (pref ++ tail).take b = pref := List.take_left' hPrefLen
            have hI := hEventImp (pref ++ tail) j r ch v hLenT hlt hr hok hE
            dsimp only at hI
            rw [hTakeT] at hI
            exact ⟨hI.2.2.2.2.1, hI.2.2.2.2.2.1, hI.2.2.2.2.2.2⟩
          refine hWLe.trans ?_
          have hTwo := prEvent_detEval_cache_twoStage_le modLimbs ofCanonical fallbackOne true
            H.hMod H.hof H.hBound H.h254 progDet H.hQG pref q_b k_b cPre0 bPre0 rPre0 hrun hNotExp
            stPre0 hrpB (ancSeedsOf j ch pref) (targetOf j ch pref) R (hCardT j ch pref) (hTargetExt j ch pref)
          refine hTwo.trans ?_
          have hFroLe : ((frozenSet stPre0).card : ℝ≥0∞) ≤ w512 (bad512Eval modLimbs ω progDet {}).2 := by
            have hSub : frozenSet stPre0 ⊆ frozenSet (bad512Eval modLimbs ω progDet {}).2 := by
              have hEqB := bad512Eval_eq_runPrefixBad512 modLimbs pref (ω.drop b) progDet {} (Nat.zero_le _)
              rw [hrpB, List.take_append_drop] at hEqB
              rw [hEqB.2.2]
              exact frozenSet_subset_bad512Eval modLimbs ω _ stPre0
            exact (Nat.cast_le.mpr (Finset.card_le_card hSub)).trans (frozenSet_card_le_w512 _)
          have hFPLe : fieldPairs modLimbs ofCanonical pref ≤ fieldPairs modLimbs ofCanonical ω :=
            fieldPairs_take_le modLimbs ofCanonical ω b
          have hAncLe : (ancSeedsOf j ch pref).card ≤ k - 1 - j.val := hCardA j ch pref
          dsimp only [tailTerm]
          calc (R : ℝ≥0∞) / (((if true then FieldModel.modulus F - 1 else FieldModel.modulus F : Nat) : ℝ≥0∞)) +
                (1 / 2 : ℝ≥0∞) ^ 512 +
                (((ancSeedsOf j ch pref).card + R + fieldPairs modLimbs ofCanonical pref +
                  (frozenSet stPre0).card : Nat) : ℝ≥0∞) / (2 ^ 256 : ℝ≥0∞)
              ≤ (R : ℝ≥0∞) / ((FieldModel.modulus F - 1 : Nat) : ℝ≥0∞) +
                (1 : ℝ≥0∞) / (2 ^ 256 : ℝ≥0∞) +
                ((((k - 1 - j.val) + R : Nat) : ℝ≥0∞) + (fieldPairs modLimbs ofCanonical ω : ℝ≥0∞) +
                  w512 (bad512Eval modLimbs ω progDet {}).2) / (2 ^ 256 : ℝ≥0∞) := by
                  refine add_le_add (add_le_add (by simp) half_pow_512_le_one_div_two_pow_256) ?_
                  gcongr
                  push_cast
                  refine add_le_add (add_le_add (add_le_add ?_ le_rfl) ?_) hFroLe
                  · exact_mod_cast hAncLe
                  · exact_mod_cast hFPLe
            _ = _ := by simp only [Nat.cast_add, Nat.cast_one, ENNReal.add_div]; ring
    have hZeroCh : ∀ ch ∈ AllKeys, ch ∉ S_act → (∑ j : Fin k, W j ch (ω.take (ch.getLastD 0))) = 0 := by
      intro ch hIn hNot
      refine Finset.sum_eq_zero fun j _ => ?_
      dsimp only [W]
      rw [prEvent_eq_zero_iff]
      intro tail htail ⟨r, v, hlt, hr, hok, hE⟩
      have hTLen : tail.length = N_max - ch.getLastD 0 := length_of_mem_support_sampleList _ tail htail
      exact hNot (Finset.mem_filter.mpr ⟨hIn, j, r, tail, v, hlt, hr, hok, hE, hTLen⟩)
    have hEqAct : (∑ ch ∈ AllKeys, ∑ j : Fin k, W j ch (ω.take (ch.getLastD 0))) =
        (∑ ch ∈ S_prov, ∑ j : Fin k, W j ch (ω.take (ch.getLastD 0))) +
        (∑ ch ∈ S_ver, ∑ j : Fin k, W j ch (ω.take (ch.getLastD 0))) := by
      have h1 : (∑ ch ∈ AllKeys, ∑ j : Fin k, W j ch (ω.take (ch.getLastD 0))) =
          ∑ ch ∈ S_act, ∑ j : Fin k, W j ch (ω.take (ch.getLastD 0)) := by
        symm; exact Finset.sum_subset (Finset.filter_subset _ _) hZeroCh
      rw [h1, ← Finset.sum_filter_add_sum_filter_not S_act (fun ch => ch.getLastD 0 < qp)]
    rw [hEqAct]
    -- Prover chains: at most `k - 1` active `j < k - 1`, with `∑ (k - 1 - j) = k * (k - 1) / 2`.
    have hProvInner : ∀ ch ∈ S_prov,
        (∑ j : Fin k, W j ch (ω.take (ch.getLastD 0))) ≤
        cProvTot + ((k - 1 : Nat) : ℝ≥0∞) * tailTerm := by
      intro ch hch
      have hIn := (Finset.mem_filter.mp (Finset.mem_filter.mp hch).1).1
      let Jlt : Finset (Fin k) := Finset.univ.filter fun j : Fin k => j.val < k - 1
      have hJltCard : Jlt.card = k - 1 := by
        have hk1 := H.hk1
        have hEq : Jlt = Finset.univ.erase ⟨k - 1, by omega⟩ := by
          ext j
          simp only [Jlt, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase, ne_eq, Fin.ext_iff, and_true]
          have hj : j.val < k := j.isLt
          omega
        rw [hEq, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_fin]
      have hJltSum : ∑ j ∈ Jlt, (k - 1 - j.val) = k * (k - 1) / 2 := by
        have hAll : ∑ j : Fin k, (k - 1 - j.val) = ∑ j ∈ Jlt, (k - 1 - j.val) := by
          symm
          refine Finset.sum_subset (Finset.filter_subset _ _) fun j _ hnot => ?_
          simp only [Jlt, Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hnot
          omega
        rw [← hAll]
        have hBij : ∑ j : Fin k, (k - 1 - j.val) = ∑ j : Fin k, j.val := by
          refine Finset.sum_bij (fun j _ => (⟨k - 1 - j.val, by omega⟩ : Fin k))
            (fun _ _ => Finset.mem_univ _) (fun a _ b _ h => Fin.ext (by simp at h; omega))
            (fun y _ => ⟨⟨k - 1 - y.val, by omega⟩, Finset.mem_univ _, Fin.ext (by simp; omega)⟩)
            (fun _ _ => rfl)
        rw [hBij, Fin.sum_univ_eq_sum_range (fun n => n) k]
        have h2 := Finset.sum_range_id_mul_two k
        omega
      have hSubZero : ∀ j : Fin k, j ∉ Jlt → W j ch (ω.take (ch.getLastD 0)) = 0 := by
        intro j hj
        simp only [Jlt, Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hj
        dsimp only [W]
        rw [prEvent_eq_zero_iff]
        intro tail htail ⟨r, v, hlt, hr, hok, hE⟩
        have hbN := hAllLt ch hIn
        have hTLen : tail.length = N_max - ch.getLastD 0 := length_of_mem_support_sampleList _ tail htail
        have hLenT : (ω.take (ch.getLastD 0) ++ tail).length = N_max := by
          rw [List.length_append, List.length_take_of_le (by omega), hTLen]; omega
        have hltR := (hEventImp _ j r ch v hLenT hlt hr hok hE).1
        omega
      rw [← Finset.sum_subset (Finset.subset_univ Jlt) (fun j _ hj => hSubZero j hj)]
      have hEachJ : ∀ j ∈ Jlt, W j ch (ω.take (ch.getLastD 0)) ≤
          ((R : ℝ≥0∞) / ((FieldModel.modulus F - 1 : Nat) : ℝ≥0∞) +
            ((1 + (k - 1 - j.val) + R : Nat) : ℝ≥0∞) / (2 ^ 256 : ℝ≥0∞)) + tailTerm := by
        intro j _
        by_cases hEx : ∃ (r : Fin k) (tail : List Digest32) (v : Stage4View Proj),
            ch.getLastD 0 < v.2.2.length ∧ runView progDet (ω.take (ch.getLastD 0) ++ tail) = some v ∧
            stage4OkU decode r (ch.getLastD 0) ch v = true ∧ E_run j r ch (ω.take (ch.getLastD 0) ++ tail) v ∧
            tail.length = N_max - ch.getLastD 0
        · exact hBoundAt j ch hIn hEx
        · have hZ : W j ch (ω.take (ch.getLastD 0)) = 0 := by
            dsimp only [W]
            rw [prEvent_eq_zero_iff]
            intro tail htail ⟨r, v, hlt, hr, hok, hE⟩
            exact hEx ⟨r, tail, v, hlt, hr, hok, hE, length_of_mem_support_sampleList _ tail htail⟩
          rw [hZ]; exact bot_le
      refine (Finset.sum_le_sum hEachJ).trans_eq ?_
      rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_const, Finset.sum_const,
        hJltCard, nsmul_eq_mul, nsmul_eq_mul]
      have hDivSum : (∑ j ∈ Jlt, ((1 + (k - 1 - j.val) + R : Nat) : ℝ≥0∞) / (2 ^ 256 : ℝ≥0∞)) =
          (∑ j ∈ Jlt, ((1 + (k - 1 - j.val) + R : Nat) : ℝ≥0∞)) / (2 ^ 256 : ℝ≥0∞) := by
        simp_rw [div_eq_mul_inv]; rw [← Finset.sum_mul]
      rw [hDivSum]
      have hNumEq : (∑ j ∈ Jlt, ((1 + (k - 1 - j.val) + R : Nat) : ℝ≥0∞)) =
          ((k * (k - 1) / 2 + (1 + R) * (k - 1) : Nat) : ℝ≥0∞) := by
        have hNat : (∑ j ∈ Jlt, (1 + (k - 1 - j.val) + R)) = k * (k - 1) / 2 + (1 + R) * (k - 1) := by
          have h1 : (∑ j ∈ Jlt, (1 + (k - 1 - j.val) + R)) =
              (∑ j ∈ Jlt, (k - 1 - j.val)) + (∑ _j ∈ Jlt, (1 + R)) := by
            rw [← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun j _ => by omega
          rw [h1, hJltSum, Finset.sum_const, hJltCard, smul_eq_mul, Nat.mul_comm (k - 1)]
        rw [← Nat.cast_sum, hNat]
      rw [hNumEq]
      dsimp only [cProvTot]
      rw [← mul_div_assoc]; push_cast; ring
    have hProvSum : (∑ ch ∈ S_prov, ∑ j : Fin k, W j ch (ω.take (ch.getLastD 0))) ≤
        (∑ t ∈ Finset.range Q, (2 : ℝ≥0∞) ^ listDupCount (ω.take t)) * cProvTot +
        (((k - 1 : Nat) : ℝ≥0∞) * (Q : ℝ≥0∞) * (2 : ℝ≥0∞) ^ listDupCount ω) * tailTerm := by
      calc _ ≤ ∑ _ch ∈ S_prov, (cProvTot + ((k - 1 : Nat) : ℝ≥0∞) * tailTerm) := Finset.sum_le_sum hProvInner
        _ = (S_prov.card : ℝ≥0∞) * cProvTot + ((k - 1 : Nat) : ℝ≥0∞) * (S_prov.card : ℝ≥0∞) * tailTerm := by
            simp [Finset.sum_const, nsmul_eq_mul]; ring
        _ ≤ (∑ t ∈ Finset.range Q, (2 : ℝ≥0∞) ^ listDupCount (ω.take t)) * cProvTot +
            (((k - 1 : Nat) : ℝ≥0∞) * ((Q : ℝ≥0∞) * (2 : ℝ≥0∞) ^ listDupCount ω)) * tailTerm := by
            refine add_le_add ?_ ?_
            · gcongr; exact_mod_cast hProvCard
            · gcongr; exact_mod_cast hProvUnif
        _ = _ := by ring
    -- Verifier chains: partition `S_ver` by `r : Fin k`; each `ch ∈ S_ver(r)` has `≤ min r.val Q` undecided `j < r`!
    have hVerSub : S_ver ⊆ (Finset.univ : Finset (Fin k)).biUnion fun r => S_ver.filter fun ch => ch.length = r.val + 2 := by
      intro ch hV
      have hAct := (Finset.mem_filter.mp hV).1
      have hIn := (Finset.mem_filter.mp hAct).1
      rcases (Finset.mem_filter.mp hAct).2 with ⟨j, r, tail, v, hlt, hr, hok, hE, hTL⟩
      have hbN := hAllLt ch hIn
      have hLenT : (ω.take (ch.getLastD 0) ++ tail).length = N_max := by
        rw [List.length_append, List.length_take_of_le (by omega), hTL]; omega
      have hcl := (hEventImp _ j r ch v hLenT hlt hr hok hE).2.1
      exact Finset.mem_biUnion.mpr ⟨r, Finset.mem_univ _, Finset.mem_filter.mpr ⟨hV, hcl⟩⟩
    have hVerInner : ∀ (r : Fin k), ∀ ch ∈ S_ver.filter (fun ch => ch.length = r.val + 2),
        (∑ j : Fin k, W j ch (ω.take (ch.getLastD 0))) ≤
        ((min r.val Q : Nat) : ℝ≥0∞) * (cVerEach + tailTerm) := by
      intro r ch hch
      rcases Finset.mem_filter.mp hch with ⟨hV, hcl⟩
      have hAct := (Finset.mem_filter.mp hV).1
      have hIn := (Finset.mem_filter.mp hAct).1
      have hbN := hAllLt ch hIn
      rcases (Finset.mem_filter.mp hAct).2 with ⟨j0, r0, t0, v0, hlt0, hr0, hok0, hE0, hTL0⟩
      have hLen0 : (ω.take (ch.getLastD 0) ++ t0).length = N_max := by
        rw [List.length_append, List.length_take_of_le (by omega), hTL0]; omega
      have hr0Eq : r0 = r := by
        have hcl0 := (hEventImp _ j0 r0 ch v0 hLen0 hlt0 hr0 hok0 hE0).2.1
        exact Fin.ext (by omega)
      subst hr0Eq
      let Uset : Finset (Fin k) := (Finset.univ : Finset (Fin k)).filter fun j : Fin k =>
        j.val < r0.val ∧ isUndecidedStep modLimbs progDet ch (ω.take (ch.getLastD 0)) j.val = true
      have hUCard : Uset.card ≤ min r0.val Q := by
        refine le_min ?_ (card_filter_undecided_le_Q H ω ch r0 t0 v0 hLen hcl hbN hr0 hok0)
        have hSubR : Uset.image Fin.val ⊆ Finset.range r0.val := by
          intro x hx
          rcases Finset.mem_image.mp hx with ⟨j, hj, rfl⟩
          exact Finset.mem_range.mpr (Finset.mem_filter.mp hj).2.1
        rw [← Finset.card_image_of_injective Uset Fin.val_injective]
        exact (Finset.card_le_card hSubR).trans (by simp)
      have hZeroU : ∀ j : Fin k, j ∉ Uset → W j ch (ω.take (ch.getLastD 0)) = 0 := by
        intro j hj
        dsimp only [W]
        rw [prEvent_eq_zero_iff]
        intro tail htail ⟨r', v', hlt', hr', hok', hE'⟩
        have hTL' : tail.length = N_max - ch.getLastD 0 := length_of_mem_support_sampleList _ tail htail
        have hLen' : (ω.take (ch.getLastD 0) ++ tail).length = N_max := by
          rw [List.length_append, List.length_take_of_le (by omega), hTL']; omega
        have hI := hEventImp _ j r' ch v' hLen' hlt' hr' hok' hE'
        dsimp only at hI
        have hr'Eq : r' = r0 := Fin.ext (by omega)
        subst hr'Eq
        have hTakeEq : (ω.take (ch.getLastD 0) ++ tail).take (ch.getLastD 0) = ω.take (ch.getLastD 0) :=
          List.take_left' (List.length_take_of_le (by omega))
        have hUnd : isUndecidedStep modLimbs progDet ch (ω.take (ch.getLastD 0)) j.val = true := by
          rw [hTakeEq] at hI; exact hI.2.2.1
        exact hj (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hI.1, hUnd⟩)
      rw [← Finset.sum_subset (Finset.subset_univ Uset) (fun j _ hj => hZeroU j hj)]
      calc ∑ j ∈ Uset, W j ch (ω.take (ch.getLastD 0))
          ≤ ∑ _j ∈ Uset, (cVerEach + tailTerm) := Finset.sum_le_sum fun j _ => by
              by_cases hEx : ∃ (r' : Fin k) (tail : List Digest32) (v' : Stage4View Proj),
                  ch.getLastD 0 < v'.2.2.length ∧ runView progDet (ω.take (ch.getLastD 0) ++ tail) = some v' ∧
                  stage4OkU decode r' (ch.getLastD 0) ch v' = true ∧ E_run j r' ch (ω.take (ch.getLastD 0) ++ tail) v' ∧
                  tail.length = N_max - ch.getLastD 0
              · refine (hBoundAt j ch hIn hEx).trans ?_
                dsimp only [cVerEach]
                have hle : 1 + (k - 1 - j.val) + R ≤ 1 + k + R := by omega
                gcongr
              · have hZ : W j ch (ω.take (ch.getLastD 0)) = 0 := by
                  dsimp only [W]
                  rw [prEvent_eq_zero_iff]
                  intro tail htail ⟨r', v', hlt', hr', hok', hE'⟩
                  exact hEx ⟨r', tail, v', hlt', hr', hok', hE', length_of_mem_support_sampleList _ tail htail⟩
                rw [hZ]; exact bot_le
        _ = (Uset.card : ℝ≥0∞) * (cVerEach + tailTerm) := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ ((min r0.val Q : Nat) : ℝ≥0∞) * (cVerEach + tailTerm) := by gcongr
    have hSumMin : (∑ r : Fin k, min r.val Q) ≤ V_cap := by
      refine le_min ?_ ?_
      · calc ∑ r : Fin k, min r.val Q ≤ ∑ r : Fin k, r.val := Finset.sum_le_sum fun r _ => Nat.min_le_left _ _
          _ = ∑ r ∈ Finset.range k, r := Fin.sum_univ_eq_sum_range (fun n => n) k
          _ = k * (k - 1) / 2 := by have := Finset.sum_range_id_mul_two k; omega
      · calc ∑ r : Fin k, min r.val Q ≤ ∑ _r : Fin k, Q := Finset.sum_le_sum fun r _ => Nat.min_le_right _ _
          _ = k * Q := by simp [Finset.sum_const, smul_eq_mul]
    have hVerSum : (∑ ch ∈ S_ver, ∑ j : Fin k, W j ch (ω.take (ch.getLastD 0))) ≤
        ((V_cap : ℝ≥0∞) * (2 : ℝ≥0∞) ^ listDupCount ω) * cVerEach +
        ((V_cap : ℝ≥0∞) * (2 : ℝ≥0∞) ^ listDupCount ω) * tailTerm := by
      calc ∑ ch ∈ S_ver, ∑ j : Fin k, W j ch (ω.take (ch.getLastD 0))
          ≤ ∑ ch ∈ (Finset.univ : Finset (Fin k)).biUnion (fun r => S_ver.filter fun ch => ch.length = r.val + 2),
              ∑ j : Fin k, W j ch (ω.take (ch.getLastD 0)) := Finset.sum_le_sum_of_subset hVerSub
        _ = ∑ r : Fin k, ∑ ch ∈ S_ver.filter (fun ch => ch.length = r.val + 2),
              ∑ j : Fin k, W j ch (ω.take (ch.getLastD 0)) := by
            rw [Finset.sum_biUnion]
            intro r1 _ r2 _ hne
            refine Finset.disjoint_left.mpr fun ch h1 h2 => hne (Fin.ext ?_)
            have e1 := (Finset.mem_filter.mp h1).2
            have e2 := (Finset.mem_filter.mp h2).2
            omega
        _ ≤ ∑ r : Fin k, ((S_ver.filter (fun ch => ch.length = r.val + 2)).card : ℝ≥0∞) *
              (((min r.val Q : Nat) : ℝ≥0∞) * (cVerEach + tailTerm)) := by
            refine Finset.sum_le_sum fun r _ => ?_
            calc _ ≤ ∑ _ch ∈ S_ver.filter (fun ch => ch.length = r.val + 2),
                      (((min r.val Q : Nat) : ℝ≥0∞) * (cVerEach + tailTerm)) :=
                    Finset.sum_le_sum fun ch hch => hVerInner r ch hch
              _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ ∑ r : Fin k, ((2 : ℝ≥0∞) ^ listDupCount ω) *
              (((min r.val Q : Nat) : ℝ≥0∞) * (cVerEach + tailTerm)) := by
            refine Finset.sum_le_sum fun r _ => by gcongr; exact_mod_cast hEachR r
        _ = ((∑ r : Fin k, min r.val Q : Nat) : ℝ≥0∞) * ((2 : ℝ≥0∞) ^ listDupCount ω * (cVerEach + tailTerm)) := by
            rw [Nat.cast_sum, Finset.sum_mul]
            refine Finset.sum_congr rfl fun r _ => by ring
        _ ≤ (V_cap : ℝ≥0∞) * ((2 : ℝ≥0∞) ^ listDupCount ω * (cVerEach + tailTerm)) := by
            gcongr
        _ = _ := by ring
    calc _ ≤ _ := add_le_add hProvSum hVerSum
      _ = _ := by dsimp only [tailTerm]; rw [mul_div_assoc]; ring
  refine (MeasureTheory.lintegral_mono_ae
    (evalDist.ae_of_forall_mem_support _ _ MeasurableSet.of_discrete hPtSum)).trans ?_
  rw [MeasureTheory.lintegral_add_left Measurable.of_discrete,
    MeasureTheory.lintegral_add_left Measurable.of_discrete,
    MeasureTheory.lintegral_mul_const _ Measurable.of_discrete,
    MeasureTheory.lintegral_finsetSum _ fun _ _ => Measurable.of_discrete,
    MeasureTheory.lintegral_mul_const _ Measurable.of_discrete,
    MeasureTheory.lintegral_const_mul _ Measurable.of_discrete,
    MeasureTheory.lintegral_const_mul _ Measurable.of_discrete]
  have hcDenNe0 : (cDen : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr hcDen.ne'
  have hcDenTop : (cDen : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top _
  have hDenEq : (cDen : ℝ≥0∞) * ((3 : ℝ≥0∞) * ((FieldModel.modulus F - 1 : Nat) : ℝ≥0∞)) =
      ((3 * cDen : Nat) : ℝ≥0∞) * ((FieldModel.modulus F - 1 : Nat) : ℝ≥0∞) := by
    push_cast; ring
  have hProvLe : cProvTot ≤
      ((3 * ((k - 1) * R) + (k * (k - 1) / 2 + (1 + R) * (k - 1)) : Nat) : ℝ≥0∞) /
        ((3 : ℝ≥0∞) * ((FieldModel.modulus F - 1 : Nat) : ℝ≥0∞)) := by
    dsimp only [cProvTot]
    have hR : (((k - 1) * R : Nat) : ℝ≥0∞) / ((FieldModel.modulus F - 1 : Nat) : ℝ≥0∞) =
        ((3 * ((k - 1) * R) : Nat) : ℝ≥0∞) / ((3 : ℝ≥0∞) * ((FieldModel.modulus F - 1 : Nat) : ℝ≥0∞)) := by
      rw [Nat.cast_mul 3 ((k - 1) * R), Nat.cast_ofNat, ENNReal.mul_div_mul_left _ _ (by norm_num) (by norm_num)]
    rw [hR]
    refine (add_le_add le_rfl (nat_div_two_pow_256_le_div_three H.h254 H.h3)).trans_eq ?_
    rw [← ENNReal.add_div]; push_cast; rfl
  have hVerLe : cVerEach ≤
      ((3 * R + (1 + k + R) : Nat) : ℝ≥0∞) /
        ((3 : ℝ≥0∞) * ((FieldModel.modulus F - 1 : Nat) : ℝ≥0∞)) := by
    dsimp only [cVerEach]
    have hR : (R : ℝ≥0∞) / ((FieldModel.modulus F - 1 : Nat) : ℝ≥0∞) =
        ((3 * R : Nat) : ℝ≥0∞) / ((3 : ℝ≥0∞) * ((FieldModel.modulus F - 1 : Nat) : ℝ≥0∞)) := by
      rw [Nat.cast_mul, Nat.cast_ofNat, ENNReal.mul_div_mul_left _ _ (by norm_num) (by norm_num)]
    rw [hR]
    refine (add_le_add le_rfl (nat_div_two_pow_256_le_div_three H.h254 H.h3)).trans_eq ?_
    rw [← ENNReal.add_div]; push_cast; rfl
  have hP1 :
      (∑ t ∈ Finset.range Q, ∫⁻ ω : List Digest32, (2 : ℝ≥0∞) ^ listDupCount (ω.take t) ∂𝒟[sampleList N_max]) * cProvTot ≤
      (((3 * cNum * R * (k - 1) + cNum * (k * (k - 1) / 2 + (1 + R) * (k - 1))) * Q : Nat) : ℝ≥0∞) /
        (((3 * cDen : Nat) : ℝ≥0∞) * ((FieldModel.modulus F - 1 : Nat) : ℝ≥0∞)) := by
    calc _ ≤ (((cNum : ℝ≥0∞) / (cDen : ℝ≥0∞)) * (Q : ℝ≥0∞)) *
            (((3 * ((k - 1) * R) + (k * (k - 1) / 2 + (1 + R) * (k - 1)) : Nat) : ℝ≥0∞) /
              ((3 : ℝ≥0∞) * ((FieldModel.modulus F - 1 : Nat) : ℝ≥0∞))) :=
          mul_le_mul' hRangeDup hProvLe
      _ = ((cNum : ℝ≥0∞) * ((3 * ((k - 1) * R) + (k * (k - 1) / 2 + (1 + R) * (k - 1)) : Nat) : ℝ≥0∞) * (Q : ℝ≥0∞)) /
            ((cDen : ℝ≥0∞) * ((3 : ℝ≥0∞) * ((FieldModel.modulus F - 1 : Nat) : ℝ≥0∞))) := by
          simp only [div_eq_mul_inv, ENNReal.mul_inv (Or.inl hcDenNe0) (Or.inl hcDenTop)]; ring
      _ = _ := by rw [hDenEq]; congr 1; push_cast; ring
  have hP2 :
      ((V_cap : ℝ≥0∞) * ∫⁻ ω : List Digest32, (2 : ℝ≥0∞) ^ listDupCount ω ∂𝒟[sampleList N_max]) * cVerEach ≤
      (((3 * cEnd * R + cEnd * (1 + k + R)) * V_cap : Nat) : ℝ≥0∞) /
        (((3 * cDen : Nat) : ℝ≥0∞) * ((FieldModel.modulus F - 1 : Nat) : ℝ≥0∞)) := by
    calc _ ≤ ((V_cap : ℝ≥0∞) * ((cEnd : ℝ≥0∞) / (cDen : ℝ≥0∞))) *
            (((3 * R + (1 + k + R) : Nat) : ℝ≥0∞) /
              ((3 : ℝ≥0∞) * ((FieldModel.modulus F - 1 : Nat) : ℝ≥0∞))) :=
          mul_le_mul' (mul_le_mul_of_nonneg_left hEndDup bot_le) hVerLe
      _ = ((cEnd : ℝ≥0∞) * ((3 * R + (1 + k + R) : Nat) : ℝ≥0∞) * (V_cap : ℝ≥0∞)) /
            ((cDen : ℝ≥0∞) * ((3 : ℝ≥0∞) * ((FieldModel.modulus F - 1 : Nat) : ℝ≥0∞))) := by
          simp only [div_eq_mul_inv, ENNReal.mul_inv (Or.inl hcDenNe0) (Or.inl hcDenTop)]; ring
      _ = _ := by rw [hDenEq]; congr 1; push_cast; ring
  have hP3 :
      (((k - 1 : Nat) : ℝ≥0∞) * (Q : ℝ≥0∞) + (V_cap : ℝ≥0∞)) *
        (∫⁻ ω : List Digest32, (2 : ℝ≥0∞) ^ listDupCount ω *
          ((fieldPairs modLimbs ofCanonical ω : ℝ≥0∞) + w512 (bad512Eval modLimbs ω progDet {}).2) /
          (2 ^ 256 : ℝ≥0∞) ∂𝒟[sampleList N_max]) ≤
      (((cDen * (cFP + 1) * (k - 1) * Q + cDen * (cFP + 1) * V_cap : Nat) : ℝ≥0∞)) /
        (((3 * cDen : Nat) : ℝ≥0∞) * ((FieldModel.modulus F - 1 : Nat) : ℝ≥0∞)) := by
    have hInt :
        (∫⁻ ω : List Digest32, (2 : ℝ≥0∞) ^ listDupCount ω *
          ((fieldPairs modLimbs ofCanonical ω : ℝ≥0∞) + w512 (bad512Eval modLimbs ω progDet {}).2) /
          (2 ^ 256 : ℝ≥0∞) ∂𝒟[sampleList N_max]) ≤
        ((cDen * (cFP + 1) : Nat) : ℝ≥0∞) /
          (((3 * cDen : Nat) : ℝ≥0∞) * ((FieldModel.modulus F - 1 : Nat) : ℝ≥0∞)) := by
      have hSplit : ∀ ω : List Digest32,
          (2 : ℝ≥0∞) ^ listDupCount ω *
            ((fieldPairs modLimbs ofCanonical ω : ℝ≥0∞) + w512 (bad512Eval modLimbs ω progDet {}).2) /
            (2 ^ 256 : ℝ≥0∞) =
          ((2 : ℝ≥0∞) ^ listDupCount ω * (fieldPairs modLimbs ofCanonical ω : ℝ≥0∞)) * (2 ^ 256 : ℝ≥0∞)⁻¹ +
          ((2 : ℝ≥0∞) ^ listDupCount ω * w512 (bad512Eval modLimbs ω progDet {}).2) * (2 ^ 256 : ℝ≥0∞)⁻¹ := fun ω => by
        rw [mul_add, ENNReal.add_div, div_eq_mul_inv, div_eq_mul_inv]
      simp_rw [hSplit]
      rw [MeasureTheory.lintegral_add_left Measurable.of_discrete,
        MeasureTheory.lintegral_mul_const _ Measurable.of_discrete,
        MeasureTheory.lintegral_mul_const _ Measurable.of_discrete]
      have hW5 := lintegral_two_pow_listDupCount_mul_w512_le modLimbs (FieldModel.modulus F)
        H.hMod H.hBound H.h254 progDet H.hQG H.hNmax
      calc _ ≤ (cFP : ℝ≥0∞) * (2 ^ 256 : ℝ≥0∞)⁻¹ + 1 * (2 ^ 256 : ℝ≥0∞)⁻¹ := by gcongr
        _ = ((cFP + 1 : Nat) : ℝ≥0∞) / (2 ^ 256 : ℝ≥0∞) := by rw [div_eq_mul_inv]; push_cast; ring
        _ ≤ ((cFP + 1 : Nat) : ℝ≥0∞) / ((3 : ℝ≥0∞) * ((FieldModel.modulus F - 1 : Nat) : ℝ≥0∞)) :=
            nat_div_two_pow_256_le_div_three H.h254 H.h3
        _ = ((cDen * (cFP + 1) : Nat) : ℝ≥0∞) /
              (((3 * cDen : Nat) : ℝ≥0∞) * ((FieldModel.modulus F - 1 : Nat) : ℝ≥0∞)) := by
            rw [← hDenEq, Nat.cast_mul, ENNReal.mul_div_mul_left _ _ hcDenNe0 hcDenTop]
    calc _ ≤ (((k - 1 : Nat) : ℝ≥0∞) * (Q : ℝ≥0∞) + (V_cap : ℝ≥0∞)) * (((cDen * (cFP + 1) : Nat) : ℝ≥0∞) /
            (((3 * cDen : Nat) : ℝ≥0∞) * ((FieldModel.modulus F - 1 : Nat) : ℝ≥0∞))) :=
          mul_le_mul_of_nonneg_left hInt bot_le
      _ = (((cDen * (cFP + 1) * (k - 1) * Q + cDen * (cFP + 1) * V_cap : Nat) : ℝ≥0∞)) /
            (((3 * cDen : Nat) : ℝ≥0∞) * ((FieldModel.modulus F - 1 : Nat) : ℝ≥0∞)) := by
          rw [← mul_div_assoc]; push_cast; congr 1; ring
  refine (add_le_add (add_le_add hP1 hP2) hP3).trans_eq ?_
  rw [← ENNReal.add_div, ← ENNReal.add_div]
  congr 1; push_cast; ring

/-! ### Section 5A: Sharp `stage4SolveC` Failure Bound -/

lemma stage4SolveC_fail_sharp_le {F POut Full Proj : Type} [FieldModel F] [Fintype F] [DecidableEq F]
    {k Q N_max : Nat}
    {modLimbs : Limbs4} {ofCanonical : Limbs4 → F} {fallbackZero fallbackOne : F}
    {detProver : OracleComp Sha256ROSpec POut}
    {verif : POut → OracleComp Sha256ROSpec (Option (Full × Proj × List ByteArray))}
    {decode : Stage4View Proj → Option (DecodedStage4 F k)}
    (H : Stage4TraceHyp modLimbs ofCanonical fallbackZero fallbackOne detProver verif decode Q N_max)
    (cNum cDen cFP : Nat) (hcDen : 0 < cDen)
    (hSumDup : letI : MeasurableSpace (List Digest32) := ⊤
      (∑ t ∈ Finset.range Q,
        ∫⁻ ω : List Digest32, (2 : ℝ≥0∞) ^ listDupCount (ω.take t) ∂𝒟[sampleList (Ans := Digest32) N_max]) +
      (∫⁻ ω : List Digest32, (2 : ℝ≥0∞) ^ listDupCount ω ∂𝒟[sampleList (Ans := Digest32) N_max]) ≤
        ((cNum : ℝ≥0∞) / (cDen : ℝ≥0∞)) * (Q + 1 : ℝ≥0∞))
    (hFPInt : letI : MeasurableSpace (List Digest32) := ⊤
      (∫⁻ ω : List Digest32, (2 : ℝ≥0∞) ^ listDupCount ω * (fieldPairs modLimbs ofCanonical ω : ℝ≥0∞)
        ∂𝒟[sampleList (Ans := Digest32) N_max]) ≤ (cFP : ℝ≥0∞))
    (B : Nat) (hB : FieldModel.modulus F - 1 ≤ B) :
    letI : MeasurableSpace (List Digest32) := ⊤
    (∫⁻ ω : List Digest32,
      (match runView (detProver >>= verif) ω with
       | none => 0
       | some v0 =>
           match decode v0 with
           | none => 0
           | some sp0 =>
               if listStrictlyInc sp0.slotsThroughC = true then
                 Pr{let x ← evalPureRew (detProver >>= verif) N_max (stage4SolveC decode B v0)}[x.1 = none]
               else 0)
      ∂𝒟[sampleList (Ans := Digest32) N_max]) ≤
    ((3 * cNum * 2 + cNum * 3 + cDen * (cFP + 1) + 3 * cNum : Nat) : ℝ≥0∞) * (Q + 1 : ℝ≥0∞) /
      (((3 * cDen : Nat) : ℝ≥0∞) * ((FieldModel.modulus F - 1 : Nat) : ℝ≥0∞)) := by
  classical
  let : MeasurableSpace (List Digest32) := ⊤
  let : MeasurableSpace (Option (Stage4LinOut F k) × Nat) := ⊤
  let : MeasurableSpace (Option F) := ⊤
  set progDet := detProver >>= verif
  have hModPos : 0 < FieldModel.modulus F - 1 := by
    have : 2 ≤ 2 ^ 254 := by
      calc 2 = 2 ^ 1 := by norm_num
        _ ≤ 2 ^ 254 := Nat.pow_le_pow_right (by norm_num) (by omega)
    have := H.h254; omega
  have hBpos : 0 < B := lt_of_lt_of_le hModPos hB
  let keyOf : Stage4View Proj → List Nat := fun v =>
    match decode v with | some sp => sp.chainThroughC | none => []
  let slotOfKey : List Nat → Nat := fun ch => ch.getLastD 0
  let okC : List Nat → Stage4View Proj → Bool := fun ch v => stage4OkC decode (ch.getLastD 0) ch v
  have hOkKey : ∀ ch v, okC ch v = true → keyOf v = ch := fun ch v hok => by
    dsimp only [okC, stage4OkC, keyOf] at hok ⊢
    cases hd : decode v with
    | none => simp [hd] at hok
    | some sp => simp only [hd, Bool.and_eq_true, beq_iff_eq] at hok; exact hok.2
  have hOkSlot : ∀ ch v, okC ch v = true → stage4SlotC decode v = some (slotOfKey ch) := fun ch v hok => by
    dsimp only [okC, stage4OkC, stage4SlotC, slotOfKey] at hok ⊢
    cases hd : decode v with
    | none => simp [hd] at hok
    | some sp => simp only [hd, Bool.and_eq_true, beq_iff_eq] at hok; simp [hok.1.2, hok.1.1]
  let cont : Stage4View Proj → OracleComp (unifSpec + InternalSeededRerunSpec Digest32 Proj) (Option (Stage4LinOut F k)) :=
    fun v => pure (stage4SolveBase decode v)
  have hExhRaw := ack_firstSuccess_exhaust_key_le H.hQ H.hQG H.hUniqC keyOf slotOfKey okC hOkSlot
    (fun pref => 2 ^ listDupCount pref) H.hKeyC (fun ω b => Nat.pow_le_pow_right (by norm_num) (listDupCount_take_le ω b))
    ((cNum : ℝ≥0∞) / (cDen : ℝ≥0∞)) (by simpa only [Nat.cast_pow, Nat.cast_ofNat] using hSumDup) cont B hBpos
  have hcDenNe0 : (cDen : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr hcDen.ne'
  have hcDenTop : (cDen : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top _
  have hExhLe :
      (((cNum : ℝ≥0∞) / (cDen : ℝ≥0∞)) * (Q + 1 : ℝ≥0∞) / (B : ℝ≥0∞)) ≤
      ((3 * cNum : Nat) : ℝ≥0∞) * (Q + 1 : ℝ≥0∞) /
        (((3 * cDen : Nat) : ℝ≥0∞) * ((FieldModel.modulus F - 1 : Nat) : ℝ≥0∞)) := by
    calc _ ≤ ((cNum : ℝ≥0∞) / (cDen : ℝ≥0∞)) * (Q + 1 : ℝ≥0∞) / ((FieldModel.modulus F - 1 : Nat) : ℝ≥0∞) :=
            ENNReal.div_le_div_left (Nat.cast_le.mpr hB) _
      _ = ((cNum : ℝ≥0∞) * (Q + 1 : ℝ≥0∞)) / ((cDen : ℝ≥0∞) * ((FieldModel.modulus F - 1 : Nat) : ℝ≥0∞)) := by
            simp only [div_eq_mul_inv, ENNReal.mul_inv (Or.inl hcDenNe0) (Or.inl hcDenTop)]; ring
      _ = ((3 : ℝ≥0∞) * ((cNum : ℝ≥0∞) * (Q + 1 : ℝ≥0∞))) /
            ((3 : ℝ≥0∞) * ((cDen : ℝ≥0∞) * ((FieldModel.modulus F - 1 : Nat) : ℝ≥0∞))) :=
            (ENNReal.mul_div_mul_left _ _ (by norm_num) (by norm_num)).symm
      _ = _ := by push_cast; congr 1 <;> ring
  have hExh := hExhRaw.trans hExhLe
  let outerDist : Stage4View Proj → ProbComp (Option F) := fun v0 =>
    match stage4SolveBase decode v0 with
    | some o0 => pure (some o0.cInv)
    | none => pure none
  have hOuterLe : ∀ v0, okC (keyOf v0) v0 = true →
      Pr{let y ← outerDist v0}[y.isSome] ≤ Pr{let x ← evalPureRew progDet N_max (cont v0)}[x.1.isSome] := by
    intro v0 _
    dsimp only [outerDist, cont]
    rw [evalPureRew_pure]
    cases hBase : stage4SolveBase decode v0 <;> simp
  let bad : List Nat → List Digest32 → F → Stage4LinOut F k → Bool := fun _ _ cInv0 o1 => o1.cInv == cInv0
  let validC : List Nat → List Digest32 → F → Prop := fun _ _ _ => True
  obtain ⟨cStar, _, hSup⟩ :=
    ack_firstSuccess_sup_key_le H.hQG keyOf slotOfKey okC hOkKey cont outerDist hOuterLe validC bad B
  -- Combine `sp0.c = 0` and `o0.cInv = cStar` into one `sum_chain_threeCase_le` at `cSlot` (`R_max = 2, A_max = 0`).
  let targetOf : List Nat → List Digest32 → Sha256ROSpec.QueryCache → Finset F := fun ch pref _ =>
    match cStar ch pref with
    | some c0 => ({0, c0⁻¹} : Finset F)
    | none => {0}
  have hCardT : ∀ ch pref cA, (targetOf ch pref cA).card ≤ 2 := fun ch pref _ => by
    dsimp only [targetOf]
    cases cStar ch pref with
    | none => simp
    | some c0 => exact (Finset.card_insert_le _ _).trans (by simp)
  let E_c : List Nat → List Digest32 → Stage4View Proj → Prop := fun ch ω v =>
    ∃ sp, decode v = some sp ∧
      (sp.c = 0 ∨ ∃ c0, cStar ch (ω.take (ch.getLastD 0)) = some c0 ∧ sp.c ≠ 0 ∧ sp.c⁻¹ = c0)
  have hChain := sum_chain_threeCase_le modLimbs ofCanonical fallbackZero false
    H.hMod H.hof H.hBound H.h254 H.h3 H.hQ H.hQG H.hNmax cNum cDen cFP hcDen hSumDup hFPInt
    H.hUniqC slotOfKey okC hOkSlot H.hKeyC (fun _ _ => ∅) 0 (fun _ _ => by simp)
    targetOf 2 hCardT (fun _ _ _ _ _ _ => rfl) E_c (by
      intro ω ch v hLen hlt hRun hok ⟨sp, hd, hBad⟩
      have hT := H.hTrace ω v hLen hRun
      rcases hT with ⟨sp', hd', _, _, _, _, _, _, _, _, hC⟩
      have hspEq : sp' = sp := Option.some.inj (hd'.symm.trans hd)
      rcases hspEq with rfl
      dsimp only [okC, stage4OkC] at hok
      simp only [hd, Bool.and_eq_true, beq_iff_eq] at hok
      have hbEq : ch.getLastD 0 = sp'.cSlot := hok.1.1.symm
      rcases hC hok.1.2 with ⟨hcEq, hcDec, hcNotExp⟩
      dsimp only [slotOfKey]
      refine ⟨?_, fun _ hs => (Finset.notMem_empty _ hs).elim, hbEq.symm ▸ hcDec, ?_⟩
      · rw [hbEq]; exact hcNotExp
      · rw [hbEq, ← hcEq]
        dsimp only [targetOf]
        rcases hBad with hc0 | ⟨c0, hcs, hne, hinv⟩
        · cases cStar ch (ω.take sp'.cSlot) with
          | none => simp [hc0]
          | some _ => simp [hc0]
        · rw [hbEq] at hcs
          rw [hcs, Finset.mem_insert, Finset.mem_singleton]
          right
          rw [← hinv, inv_inv])
  have hPtSharp : ∀ ω ∈ support (sampleList (Ans := Digest32) N_max),
      (match runView progDet ω with
       | none => 0
       | some v0 =>
           match decode v0 with
           | none => 0
           | some sp0 =>
               if listStrictlyInc sp0.slotsThroughC = true then
                 Pr{let x ← evalPureRew progDet N_max (stage4SolveC decode B v0)}[x.1 = none]
               else 0) ≤
      (match runView progDet ω with
       | none => 0
       | some v0 =>
           match decode v0 with
           | none => 0
           | some sp0 => if listStrictlyInc sp0.slotsThroughC = true ∧ sp0.c = 0 then (1 : ℝ≥0∞) else 0) +
      ((match runView progDet ω with
        | none => 0
        | some v0 =>
            if okC (keyOf v0) v0 = true ∧ slotOfKey (keyOf v0) < v0.2.2.length then
              Pr{let x ← evalPureRew progDet N_max (cont v0)}[x.1.isSome] *
                Pr{let x ← (evalPureRew progDet N_max
                  (firstSuccessRun (stage4RerunAt (v0.2.2.take (slotOfKey (keyOf v0))) (okC (keyOf v0)) cont) B))}[¬ x.1.isSome]
            else 0) +
       (match runView progDet ω with
        | none => 0
        | some v0 =>
            if okC (keyOf v0) v0 = true ∧ slotOfKey (keyOf v0) < v0.2.2.length then
              ∫⁻ oy : Option F,
                (match oy with
                 | none => 0
                 | some y =>
                     if validC (keyOf v0) (v0.2.2.take (slotOfKey (keyOf v0))) y then
                       Pr{let x ← (evalPureRew progDet N_max
                         (firstSuccessRun (stage4RerunAt (v0.2.2.take (slotOfKey (keyOf v0))) (okC (keyOf v0)) cont) B))}[
                         (match x.1 with | some a => bad (keyOf v0) (v0.2.2.take (slotOfKey (keyOf v0))) y a | none => false) = true]
                     else 0)
                ∂𝒟[outerDist v0]
            else 0)) := by
    intro ω hω
    have hLen : ω.length = N_max := length_of_mem_support_sampleList N_max ω hω
    cases hRun : runView progDet ω with
    | none => simp
    | some v0 =>
        dsimp only
        obtain ⟨sp0, hd0, hrU, _, _, _, _, hcLtV, _, _, _⟩ := H.hTrace ω v0 hLen hRun
        rw [hd0]; dsimp only
        by_cases hInc : listStrictlyInc sp0.slotsThroughC = true
        · rw [ite_eq_left hInc]
          have hKeyV : keyOf v0 = sp0.chainThroughC := by simp [keyOf, hd0]
          have hLastC : sp0.chainThroughC.getLastD 0 = sp0.cSlot := sp0.chainThroughC_getLastD
          have hSlotV : slotOfKey (keyOf v0) = sp0.cSlot := by rw [hKeyV]; exact hLastC
          have hOk0 : okC (keyOf v0) v0 = true := by
            dsimp only [okC, stage4OkC]; rw [hKeyV, hLastC, hd0]; simp [hInc]
          have hGuard : okC (keyOf v0) v0 = true ∧ slotOfKey (keyOf v0) < v0.2.2.length :=
            ⟨hOk0, hSlotV.symm ▸ hcLtV⟩
          rw [ite_eq_left hGuard, ite_eq_left hGuard]
          dsimp only [stage4SolveC]
          rw [hd0]
          have hNotGuard : (!(decide (sp0.cSlot < v0.2.2.length) && listStrictlyInc sp0.slotsThroughC)) = false := by
            simp [hcLtV, hInc]
          change Pr{let x ← evalPureRew progDet N_max (if (!(decide (sp0.cSlot < v0.2.2.length) && listStrictlyInc sp0.slotsThroughC)) = true then pure none else _)}[_] ≤ _
          rw [ite_eq_right (by simp [hNotGuard])]
          cases hBase : stage4SolveBase decode v0 with
          | none =>
              have hc0 : sp0.c = 0 := by
                dsimp only [stage4SolveBase] at hBase
                simp only [hd0, bind, Option.bind] at hBase
                split_ifs at hBase with hcond
                simp only [Bool.or_eq_true, beq_iff_eq, bne_iff_ne, ne_eq, hrU, not_true_eq_false,
                  Bool.not_eq_true', hInc, Bool.true_eq_false, or_false] at hcond
                exact hcond
              rw [evalPureRew_pure, prEvent_pure]
              simp only [↓reduceIte]
              rw [ite_eq_left ⟨hInc, hc0⟩]
              exact le_self_add
          | some o0 =>
              have hCont1 : Pr{let x ← evalPureRew progDet N_max (cont v0)}[x.1.isSome] = 1 := by
                dsimp only [cont]; rw [evalPureRew_pure, hBase, prEvent_pure]; simp
              have hOutEq : outerDist v0 = pure (some o0.cInv) := by dsimp only [outerDist]; rw [hBase]
              rw [hCont1, one_mul, hOutEq, evalDist_pure, MeasureTheory.lintegral_dirac' _ Measurable.of_discrete]
              dsimp only [validC]
              rw [ite_eq_left trivial]
              have hOkEq : stage4OkC decode sp0.cSlot sp0.chainThroughC = okC (keyOf v0) := by
                funext v'; dsimp only [okC]; rw [hKeyV, hLastC]
              rw [hSlotV, hOkEq]
              refine le_trans ?_ le_add_self
              rw [evalPureRew_bind, prEvent_bind_eq_lintegral_of_discrete,
                prEvent_eq_evalDist_of_discrete, ← MeasureTheory.lintegral_indicator_one MeasurableSet.of_discrete,
                prEvent_eq_evalDist_of_discrete, ← MeasureTheory.lintegral_indicator_one MeasurableSet.of_discrete,
                ← MeasureTheory.lintegral_add_left Measurable.of_discrete]
              refine MeasureTheory.lintegral_mono fun x1 => ?_
              cases hx1 : x1.1 with
              | none =>
                  have hmem : x1 ∈ {x : Option (Stage4LinOut F k) × Nat | ¬ x.1.isSome = true} := by simp [hx1]
                  simp only [hx1, evalPureRew_pure, pure_bind, prEvent_pure, ↓reduceIte]
                  rw [Set.indicator_of_mem hmem, Pi.one_apply]
                  exact le_self_add
              | some o1 =>
                  simp only [hx1]
                  split_ifs with heq
                  · have hmem : x1 ∈ {x : Option (Stage4LinOut F k) × Nat |
                        (match x.1 with | some a => bad (keyOf v0) (v0.2.2.take sp0.cSlot) o0.cInv a | none => false) = true} := by
                      simp only [Set.mem_ofPred_eq, hx1, bad, beq_iff_eq] at heq ⊢; exact heq.symm
                    simp only [evalPureRew_pure, pure_bind, prEvent_pure, ↓reduceIte]
                    rw [Set.indicator_of_mem hmem, Pi.one_apply]
                    exact le_add_self
                  · simp only [evalPureRew_pure, pure_bind, prEvent_pure]; simp
        · rw [ite_eq_right hInc]; exact bot_le
  have hDisjEc :
      (∫⁻ ω : List Digest32,
        (match runView progDet ω with
         | none => 0
         | some v0 =>
             match decode v0 with
             | none => 0
             | some sp0 => if listStrictlyInc sp0.slotsThroughC = true ∧ sp0.c = 0 then (1 : ℝ≥0∞) else 0)
        ∂𝒟[sampleList (Ans := Digest32) N_max]) +
      (∫⁻ ω : List Digest32,
        (match runView progDet ω with
         | none => 0
         | some v0 =>
             if okC (keyOf v0) v0 = true ∧ slotOfKey (keyOf v0) < N_max then
               match cStar (keyOf v0) (ω.take (slotOfKey (keyOf v0))) with
               | none => 0
               | some y =>
                   Pr{let x ← evalPureRew progDet N_max (cont v0)}[
                     (match x.1 with | some a => bad (keyOf v0) (ω.take (slotOfKey (keyOf v0))) y a | none => false) = true]
             else 0)
        ∂𝒟[sampleList (Ans := Digest32) N_max]) ≤
      Pr{let ω ← sampleList (Ans := Digest32) N_max}[
        ∃ (ch : List Nat) (v : Stage4View Proj),
          ch.getLastD 0 < v.2.2.length ∧ runView progDet ω = some v ∧ okC ch v = true ∧ E_c ch ω v] := by
    rw [← MeasureTheory.lintegral_add_left Measurable.of_discrete,
      prEvent_eq_evalDist_of_discrete, ← MeasureTheory.lintegral_indicator_one MeasurableSet.of_discrete]
    refine MeasureTheory.lintegral_mono_ae
      (evalDist.ae_of_forall_mem_support _ _ MeasurableSet.of_discrete fun ω hω => ?_)
    have hLen : ω.length = N_max := length_of_mem_support_sampleList N_max ω hω
    cases hRun : runView progDet ω with
    | none => simp
    | some v0 =>
        dsimp only
        obtain ⟨sp0, hd0, hrU, _, _, _, _, hcLtV, _, _, _⟩ := H.hTrace ω v0 hLen hRun
        rw [hd0]; dsimp only
        have hKeyV : keyOf v0 = sp0.chainThroughC := by simp [keyOf, hd0]
        have hLastC : sp0.chainThroughC.getLastD 0 = sp0.cSlot := sp0.chainThroughC_getLastD
        have hSlotV : slotOfKey (keyOf v0) = sp0.cSlot := by rw [hKeyV]; exact hLastC
        by_cases hc0 : sp0.c = 0
        · have hBaseNone : stage4SolveBase decode v0 = none := by
            dsimp only [stage4SolveBase]; simp [hd0, hc0]
          have hSecond0 :
              (if okC (keyOf v0) v0 = true ∧ slotOfKey (keyOf v0) < N_max then
                match cStar (keyOf v0) (ω.take (slotOfKey (keyOf v0))) with
                | none => (0 : ℝ≥0∞)
                | some y =>
                    Pr{let x ← evalPureRew progDet N_max (cont v0)}[
                      (match x.1 with | some a => bad (keyOf v0) (ω.take (slotOfKey (keyOf v0))) y a | none => false) = true]
              else 0) = 0 := by
            split_ifs with hG
            · cases cStar (keyOf v0) (ω.take (slotOfKey (keyOf v0))) with
              | none => rfl
              | some _ => dsimp only [cont]; rw [evalPureRew_pure, hBaseNone, prEvent_pure]; simp
            · rfl
          rw [hSecond0, add_zero]
          by_cases hInc : listStrictlyInc sp0.slotsThroughC = true
          · rw [ite_eq_left ⟨hInc, hc0⟩]
            have hOk0 : okC (keyOf v0) v0 = true := by
              dsimp only [okC, stage4OkC]; rw [hKeyV, hLastC, hd0]; simp [hInc]
            have hmem : ω ∈ {ω | ∃ (ch : List Nat) (v : Stage4View Proj),
                ch.getLastD 0 < v.2.2.length ∧ runView progDet ω = some v ∧ okC ch v = true ∧ E_c ch ω v} :=
              ⟨keyOf v0, v0, by rw [hKeyV, hLastC]; exact hcLtV, hRun, hOk0, sp0, hd0, Or.inl hc0⟩
            rw [Set.indicator_of_mem hmem, Pi.one_apply]
          · rw [ite_eq_right (by simp [hInc])]; exact bot_le
        · rw [ite_eq_right (by simp [hc0]), zero_add]
          split_ifs with hG
          · cases hcs : cStar (keyOf v0) (ω.take (slotOfKey (keyOf v0))) with
            | none => exact bot_le
            | some c0 =>
                dsimp only [cont]
                rw [evalPureRew_pure, prEvent_pure]
                cases hBase : stage4SolveBase decode v0 with
                | none => simp
                | some o0 =>
                    by_cases hbad : bad (keyOf v0) (ω.take (slotOfKey (keyOf v0))) c0 o0 = true
                    · rw [ite_eq_left hbad]
                      have hInv : o0.cInv = sp0.c⁻¹ := by
                        dsimp only [stage4SolveBase] at hBase
                        simp only [hd0, bind, Option.bind] at hBase
                        split_ifs at hBase with hcond
                        cases hBase; rfl
                      have hInvEq : sp0.c⁻¹ = c0 := by
                        dsimp only [bad] at hbad; rw [← hInv]; exact beq_iff_eq.mp hbad
                      have hmem : ω ∈ {ω | ∃ (ch : List Nat) (v : Stage4View Proj),
                          ch.getLastD 0 < v.2.2.length ∧ runView progDet ω = some v ∧ okC ch v = true ∧ E_c ch ω v} :=
                        ⟨keyOf v0, v0, by rw [hKeyV, hLastC]; exact hcLtV, hRun, hG.1, sp0, hd0, Or.inr ⟨c0, hcs, hc0, hInvEq⟩⟩
                      rw [Set.indicator_of_mem hmem, Pi.one_apply]
                    · rw [ite_eq_right hbad]; exact bot_le
          · exact bot_le
  dsimp only [progDet] at hExh hSup hPtSharp hDisjEc
  refine (MeasureTheory.lintegral_mono_ae
    (evalDist.ae_of_forall_mem_support _ _ MeasurableSet.of_discrete hPtSharp)).trans ?_
  rw [MeasureTheory.lintegral_add_left Measurable.of_discrete,
    MeasureTheory.lintegral_add_left Measurable.of_discrete]
  calc _ ≤ (∫⁻ ω : List Digest32,
            (match runView (detProver >>= verif) ω with
             | none => 0
             | some v0 =>
                 match decode v0 with
                 | none => 0
                 | some sp0 => if listStrictlyInc sp0.slotsThroughC = true ∧ sp0.c = 0 then (1 : ℝ≥0∞) else 0)
            ∂𝒟[sampleList N_max]) +
          (((3 * cNum : Nat) : ℝ≥0∞) * (Q + 1 : ℝ≥0∞) /
              (((3 * cDen : Nat) : ℝ≥0∞) * ((FieldModel.modulus F - 1 : Nat) : ℝ≥0∞)) +
            (∫⁻ ω : List Digest32,
              (match runView (detProver >>= verif) ω with
               | none => 0
               | some v0 =>
                   if okC (keyOf v0) v0 = true ∧ slotOfKey (keyOf v0) < N_max then
                     match cStar (keyOf v0) (ω.take (slotOfKey (keyOf v0))) with
                     | none => 0
                     | some y =>
                         Pr{let x ← evalPureRew (detProver >>= verif) N_max (cont v0)}[
                           (match x.1 with | some a => bad (keyOf v0) (ω.take (slotOfKey (keyOf v0))) y a | none => false) = true]
                   else 0)
              ∂𝒟[sampleList N_max])) := add_le_add le_rfl (add_le_add hExh
                (le_trans (le_of_eq (MeasureTheory.lintegral_congr fun ω => by
                  cases runView (detProver >>= verif) ω with
                  | none => rfl
                  | some v0 =>
                      dsimp only
                      split_ifs
                      · refine MeasureTheory.lintegral_congr fun y => ?_
                        cases y with
                        | none => rfl
                        | some yv =>
                            simp only [validC, ↓reduceIte]
                            exact prEvent_congr_pred _ fun x => by cases x.1 <;> rfl
                      · rfl))
                  (hSup.trans (le_of_eq (MeasureTheory.lintegral_congr fun ω => by
                    cases runView (detProver >>= verif) ω with
                    | none => rfl
                    | some v0 =>
                        dsimp only
                        split_ifs
                        · cases cStar (keyOf v0) (ω.take (slotOfKey (keyOf v0))) with
                          | none => rfl
                          | some yv => exact prEvent_congr_pred _ fun x => by cases x.1 <;> rfl
                        · rfl)))))
    _ = ((∫⁻ ω : List Digest32,
            (match runView (detProver >>= verif) ω with
             | none => 0
             | some v0 =>
                 match decode v0 with
                 | none => 0
                 | some sp0 => if listStrictlyInc sp0.slotsThroughC = true ∧ sp0.c = 0 then (1 : ℝ≥0∞) else 0)
            ∂𝒟[sampleList N_max]) +
          (∫⁻ ω : List Digest32,
            (match runView (detProver >>= verif) ω with
             | none => 0
             | some v0 =>
                 if okC (keyOf v0) v0 = true ∧ slotOfKey (keyOf v0) < N_max then
                   match cStar (keyOf v0) (ω.take (slotOfKey (keyOf v0))) with
                   | none => 0
                   | some y =>
                       Pr{let x ← evalPureRew (detProver >>= verif) N_max (cont v0)}[
                         (match x.1 with | some a => bad (keyOf v0) (ω.take (slotOfKey (keyOf v0))) y a | none => false) = true]
                 else 0)
            ∂𝒟[sampleList N_max])) +
          (((3 * cNum : Nat) : ℝ≥0∞) * (Q + 1 : ℝ≥0∞) /
            (((3 * cDen : Nat) : ℝ≥0∞) * ((FieldModel.modulus F - 1 : Nat) : ℝ≥0∞))) := by ring
    _ ≤ (((3 * cNum * 2 + cNum * (1 + 0 + 2) + cDen * (cFP + 1) : Nat) : ℝ≥0∞) * (Q + 1 : ℝ≥0∞) /
            (((3 * cDen : Nat) : ℝ≥0∞) * ((FieldModel.modulus F - 1 : Nat) : ℝ≥0∞))) +
          (((3 * cNum : Nat) : ℝ≥0∞) * (Q + 1 : ℝ≥0∞) /
            (((3 * cDen : Nat) : ℝ≥0∞) * ((FieldModel.modulus F - 1 : Nat) : ℝ≥0∞))) :=
          add_le_add (hDisjEc.trans hChain) le_rfl
    _ = _ := by rw [← ENNReal.add_div, ← add_mul]; push_cast; rfl

end Stage4ErrAux

/-- Stage-4 `c`-round failure-probability bound under `Stage4TraceHyp` (zero `forbHit` loss). -/
theorem stage4SolveC_fail_le {F POut Full Proj : Type} [FieldModel F] [Fintype F] [DecidableEq F]
    {k Q N_max : Nat}
    {modLimbs : Limbs4} {ofCanonical : Limbs4 → F} {fallbackZero fallbackOne : F}
    {detProver : OracleComp Sha256ROSpec POut}
    {verif : POut → OracleComp Sha256ROSpec (Option (Full × Proj × List ByteArray))}
    {decode : Stage4View Proj → Option (DecodedStage4 F k)}
    (H : Stage4TraceHyp modLimbs ofCanonical fallbackZero fallbackOne detProver verif decode Q N_max)
    (B : Nat) (hB : FieldModel.modulus F - 1 ≤ B) :
    letI : MeasurableSpace (List Digest32) := ⊤
    (∫⁻ ω : List Digest32,
      (match runView (detProver >>= verif) ω with
       | none => 0
       | some v0 =>
           match decode v0 with
           | none => 0
           | some sp0 =>
               if listStrictlyInc sp0.slotsThroughC = true then
                 Pr{let x ← evalPureRew (detProver >>= verif) N_max (stage4SolveC decode B v0)}[x.1 = none]
               else 0)
      ∂𝒟[sampleList (Ans := Digest32) N_max]) ≤
    (22 : ℝ≥0∞) * (Q + 1 : ℝ≥0∞) / ((FieldModel.modulus F - 1 : Nat) : ℝ≥0∞) := by
  have hSharp := Stage4ErrAux.stage4SolveC_fail_sharp_le H 2 1 13 (by norm_num)
    (by
      simpa only [Nat.cast_ofNat, Nat.cast_one, div_one] using
        sum_lintegral_two_pow_listDupCount_le_two H.hQle H.hNmax H.hGap)
    (by
      simpa using Stage4ErrAux.lintegral_two_pow_listDupCount_mul_fieldPairs_le
        modLimbs ofCanonical H.hMod H.hof H.hBound H.hNmax)
    B hB
  refine hSharp.trans ?_
  have hNum : ((3 * 2 * 2 + 2 * 3 + 1 * (13 + 1) + 3 * 2 : Nat) : ℝ≥0∞) ≤ (3 * 22 : ℝ≥0∞) := by
    norm_num
  calc _ ≤ (3 * 22 : ℝ≥0∞) * (Q + 1 : ℝ≥0∞) /
          (((3 * 1 : Nat) : ℝ≥0∞) * ((FieldModel.modulus F - 1 : Nat) : ℝ≥0∞)) := by gcongr
    _ = ((3 : ℝ≥0∞) * ((22 : ℝ≥0∞) * (Q + 1 : ℝ≥0∞))) /
          ((3 : ℝ≥0∞) * ((FieldModel.modulus F - 1 : Nat) : ℝ≥0∞)) := by
        simp only [Nat.mul_one, Nat.cast_ofNat]; congr 1; ring
    _ = (22 : ℝ≥0∞) * (Q + 1 : ℝ≥0∞) / ((FieldModel.modulus F - 1 : Nat) : ℝ≥0∞) :=
        ENNReal.mul_div_mul_left _ _ (by norm_num) (by norm_num)

namespace Stage4ErrAux

/-! ### Section 5B: Sharp `stage4SolveU` Failure Bound -/

lemma chainThroughC_take_u {F : Type} {k : Nat} (sp : DecodedStage4 F k) (i : Fin k) :
    sp.chainThroughC.take (i.val + 2) = sp.chainThroughU i := by
  apply List.ext_getElem
  · rw [List.length_take, chainThroughC_length, chainThroughU_length]
    exact Nat.min_eq_left (by omega)
  · intro t ht1 ht2
    rw [List.getElem_take]
    cases t with
    | zero => rfl
    | succ t' =>
        simp only [chainThroughU_length] at ht2
        have ht' : t' ≤ i.val := by omega
        rw [chainThroughC_getElem_u sp ⟨t', by omega⟩, chainThroughU_getElem_succ sp i t' ht']

lemma chainThroughU_take_u {F : Type} {k : Nat} (sp : DecodedStage4 F k) (r i : Fin k)
    (hi : i.val ≤ r.val) :
    (sp.chainThroughU r).take (i.val + 2) = sp.chainThroughU i := by
  apply List.ext_getElem
  · rw [List.length_take, chainThroughU_length, chainThroughU_length]
    exact Nat.min_eq_left (by omega)
  · intro t ht1 ht2
    rw [List.getElem_take]
    cases t with
    | zero => rfl
    | succ t' =>
        simp only [chainThroughU_length] at ht2
        have ht' : t' ≤ i.val := by omega
        rw [chainThroughU_getElem_succ sp r t' (by omega), chainThroughU_getElem_succ sp i t' ht']

lemma isUndecidedStep_chainThroughU_eq {F Full Proj : Type} {k : Nat}
    (modLimbs : Limbs4)
    (progDet : OracleComp Sha256ROSpec (Option (Full × Proj × List ByteArray)))
    (sp : DecodedStage4 F k) (hIncC : listStrictlyInc sp.slotsThroughC = true)
    (ω : List Digest32) (j r : Fin k) (hjr : j.val < r.val) :
    isUndecidedStep modLimbs progDet (sp.chainThroughU r) (ω.take (sp.uSlots r)) j.val =
      isUndecidedStep modLimbs progDet (sp.chainThroughU ⟨j.val + 1, by omega⟩)
        (ω.take (sp.uSlots ⟨j.val + 1, by omega⟩)) j.val := by
  have hOrd := listStrictlyInc_slotsThroughC_imp_uSlots_lt sp hIncC
  have hCurLtNext : sp.uSlots j < sp.uSlots ⟨j.val + 1, by omega⟩ :=
    hOrd.2.1 j ⟨j.val + 1, by omega⟩ (by dsimp; omega)
  have hNextLeR : sp.uSlots ⟨j.val + 1, by omega⟩ ≤ sp.uSlots r := by
    by_cases he : j.val + 1 = r.val
    · have hfin : (⟨j.val + 1, by omega⟩ : Fin k) = r := Fin.ext he
      rw [hfin]
    · exact Nat.le_of_lt (hOrd.2.1 ⟨j.val + 1, by omega⟩ r (by dsimp; omega))
  have hCurLtR : sp.uSlots j < sp.uSlots r := lt_of_lt_of_le hCurLtNext hNextLeR
  have hgetN1 : (sp.chainThroughU r).getD (j.val + 2) 0 = sp.uSlots ⟨j.val + 1, by omega⟩ := by
    rw [List.getD_eq_getElem?_getD,
      List.getElem?_eq_getElem (by rw [chainThroughU_length]; omega),
      Option.getD_some, chainThroughU_getElem_succ sp r (j.val + 1) (by omega)]
  have hgetN2 : (sp.chainThroughU ⟨j.val + 1, by omega⟩).getD (j.val + 2) 0 =
      sp.uSlots ⟨j.val + 1, by omega⟩ := by
    rw [List.getD_eq_getElem?_getD,
      List.getElem?_eq_getElem (by rw [chainThroughU_length]; dsimp; omega),
      Option.getD_some, chainThroughU_getElem_succ sp ⟨j.val + 1, by omega⟩ (j.val + 1) (by dsimp; omega)]
  have hgetC1 : (sp.chainThroughU r).getD (j.val + 1) 0 = sp.uSlots j := by
    rw [List.getD_eq_getElem?_getD,
      List.getElem?_eq_getElem (by rw [chainThroughU_length]; omega),
      Option.getD_some, chainThroughU_getElem_succ sp r j.val (by omega)]
  have hgetC2 : (sp.chainThroughU ⟨j.val + 1, by omega⟩).getD (j.val + 1) 0 = sp.uSlots j := by
    rw [List.getD_eq_getElem?_getD,
      List.getElem?_eq_getElem (by rw [chainThroughU_length]; dsimp; omega),
      Option.getD_some, chainThroughU_getElem_succ sp ⟨j.val + 1, by omega⟩ j.val (by dsimp; omega)]
  dsimp only [isUndecidedStep]
  rw [hgetN1, hgetN2, hgetC1, hgetC2, List.take_take, Nat.min_eq_left hNextLeR,
    List.take_take, Nat.min_self]
  have hSeedEq : (ω.take (sp.uSlots r)).getD (sp.uSlots j) default =
      (ω.take (sp.uSlots ⟨j.val + 1, by omega⟩)).getD (sp.uSlots j) default := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_take_of_lt hCurLtR,
      List.getD_eq_getElem?_getD, List.getElem?_take_of_lt hCurLtNext]
  rw [hSeedEq]

lemma sum_sub_fin (k : Nat) : ∑ j : Fin k, (k - j.val) = k * (k + 1) / 2 := by
  induction k with
  | zero => simp
  | succ k ih =>
      rw [Fin.sum_univ_succ]
      simp only [Fin.val_zero, Nat.sub_zero, Fin.val_succ, Nat.succ_sub_succ_eq_sub, ih]
      have hEven : 2 ∣ k * (k + 1) := by
        rcases Nat.even_or_odd k with ⟨t, ht⟩ | ⟨t, ht⟩
        · exact ⟨t * (k + 1), by rw [ht]; ring⟩
        · exact ⟨k * (t + 1), by rw [ht]; ring⟩
      have hEven2 : 2 ∣ (k + 1) * (k + 1 + 1) := by
        rcases Nat.even_or_odd (k + 1) with ⟨t, ht⟩ | ⟨t, ht⟩
        · exact ⟨t * (k + 1 + 1), by rw [ht]; ring⟩
        · exact ⟨(k + 1) * (t + 1), by have h2 : k + 1 + 1 = 2 * (t + 1) := (by omega); rw [h2]; ring⟩
      have h1 := Nat.mul_div_cancel' hEven
      have h2 := Nat.mul_div_cancel' hEven2
      have hId : 2 * (k + 1) + k * (k + 1) = (k + 1) * (k + 1 + 1) := by ring
      omega

/-- Reduces a single affine equation `α * o.uL j + β * o.uR j + γ = 0` on
`stage4SolveU decode B (k - 1 - j) v0` into 3 mutually exhaustive base events:
Case A (`r* = j`, including the verifier-order decided shortcut with ZERO factor-of-2 loss),
Case B (`r* = cSlot` with `cCoeff ≠ 0`), and Case C (`r* = r > j` with `isUndecidedStep j = true`). -/
lemma stage4SolveU_singleEq_threeWay_le {F POut Full Proj : Type} [FieldModel F] [Fintype F] [DecidableEq F]
    {k Q N_max : Nat}
    {modLimbs : Limbs4} {ofCanonical : Limbs4 → F} {fallbackZero fallbackOne : F}
    {detProver : OracleComp Sha256ROSpec POut}
    {verif : POut → OracleComp Sha256ROSpec (Option (Full × Proj × List ByteArray))}
    {decode : Stage4View Proj → Option (DecodedStage4 F k)}
    (H : Stage4TraceHyp modLimbs ofCanonical fallbackZero fallbackOne detProver verif decode Q N_max)
    (B : Nat) (j : Fin k)
    (coeff : List Nat → List Digest32 → Option (F × F × F)) :
    ∃ (uCoeff : ∀ (r : Fin k), j.val < r.val → List Nat → List Digest32 → F × F)
      (cCoeff : List Nat → List Digest32 → F),
      letI : MeasurableSpace (List Digest32) := ⊤
      (∫⁻ ω : List Digest32,
        (match runView (detProver >>= verif) ω with
         | none => 0
         | some v0 =>
             match decode v0 with
             | none => 0
             | some sp0 =>
                 if stage4OkU decode j (sp0.uSlots j) (sp0.chainThroughU j) v0 = true ∧ sp0.uSlots j < N_max then
                   match coeff (sp0.chainThroughU j) (ω.take (sp0.uSlots j)) with
                   | none => 0
                   | some (α, β, γ) =>
                       Pr{let x ← evalPureRew (detProver >>= verif) N_max (stage4SolveU decode B (k - 1 - j.val) v0)}[
                         match x.1 with
                         | none => false
                         | some o => decide (α * o.uL j + β * o.uR j + γ = 0)]
                 else 0)
        ∂𝒟[sampleList (Ans := Digest32) N_max]) ≤
      Pr{let ω ← sampleList (Ans := Digest32) N_max}[
        ∃ (ch : List Nat) (v : Stage4View Proj),
          ch.getLastD 0 < v.2.2.length ∧ runView (detProver >>= verif) ω = some v ∧
          stage4OkU decode j (ch.getLastD 0) ch v = true ∧
          ∃ sp α β γ, decode v = some sp ∧
            coeff ch (ω.take (ch.getLastD 0)) = some (α, β, γ) ∧
            α * (sp.us j * sp.us j) + β * ((sp.us j)⁻¹ * (sp.us j)⁻¹) + γ = 0] +
      Pr{let ω ← sampleList (Ans := Digest32) N_max}[
        ∃ (ch : List Nat) (v : Stage4View Proj),
          ch.getLastD 0 < v.2.2.length ∧ runView (detProver >>= verif) ω = some v ∧
          stage4OkC decode (ch.getLastD 0) ch v = true ∧
          ∃ sp α β γ, decode v = some sp ∧
            coeff (sp.chainThroughU j) (ω.take (sp.uSlots j)) = some (α, β, γ) ∧
            sp.c ≠ 0 ∧ cCoeff ch (ω.take (ch.getLastD 0)) ≠ 0 ∧
            α * (sp.us j * sp.us j) + β * ((sp.us j)⁻¹ * (sp.us j)⁻¹) + γ -
              (∑ r : Fin k, if hr : j.val < r.val then
                let ab := uCoeff r hr (sp.chainThroughU r) (ω.take (sp.uSlots r))
                ab.1 * (sp.us r * sp.us r) + ab.2 * ((sp.us r)⁻¹ * (sp.us r)⁻¹)
               else 0) -
              cCoeff ch (ω.take (ch.getLastD 0)) * sp.c⁻¹ = 0] +
      Pr{let ω ← sampleList (Ans := Digest32) N_max}[
        ∃ (r : Fin k) (ch : List Nat) (v : Stage4View Proj),
          ch.getLastD 0 < v.2.2.length ∧ runView (detProver >>= verif) ω = some v ∧
          stage4OkU decode r (ch.getLastD 0) ch v = true ∧
          ∃ (hr : j.val < r.val) (sp : DecodedStage4 F k) (α β γ : F),
            decode v = some sp ∧
            isUndecidedStep modLimbs (detProver >>= verif) ch (ω.take (ch.getLastD 0)) j.val = true ∧
            coeff (sp.chainThroughU j) (ω.take (sp.uSlots j)) = some (α, β, γ) ∧
            (let ab := uCoeff r hr ch (ω.take (ch.getLastD 0))
             (ab.1 ≠ 0 ∨ ab.2 ≠ 0) ∧
             ab.1 * (sp.us r * sp.us r) + ab.2 * ((sp.us r)⁻¹ * (sp.us r)⁻¹) +
               ((∑ i : Fin k, if hi : j.val < i.val ∧ i.val < r.val then
                   let abi := uCoeff i hi.1 (sp.chainThroughU i) (ω.take (sp.uSlots i))
                   abi.1 * (sp.us i * sp.us i) + abi.2 * ((sp.us i)⁻¹ * (sp.us i)⁻¹)
                 else 0) -
                (α * (sp.us j * sp.us j) + β * ((sp.us j)⁻¹ * (sp.us j)⁻¹) + γ)) = 0)] := by
  classical
  let : MeasurableSpace (List Digest32) := ⊤
  set progDet := detProver >>= verif
  set rem := k - 1 - j.val
  have hremLe : rem ≤ k := by dsimp only [rem]; omega
  -- Level-`rem` affine map `Φ`, active only when `rem = 0` or `isUndecidedStep j = true`.
  let Φ : List Nat → List Digest32 → Option (Fin 1 → Stage4LinOut F k → F) := fun ch pref =>
    if rem > 0 ∧ isUndecidedStep modLimbs progDet ch pref j.val = false then none
    else
      let chJ := ch.dropLast
      match coeff chJ (pref.take (chJ.getLastD 0)) with
      | none => none
      | some (α, β, γ) => some (fun _ o => α * o.uL j + β * o.uR j + γ)
  have hAff : ∀ ch pref f, Φ ch pref = some f → ∀ idx, IsAffineOnLinOut (f idx) := by
    intro ch pref f hf _
    dsimp only [Φ] at hf
    split_ifs at hf with hskip
    cases hc : coeff ch.dropLast (pref.take (ch.dropLast.getLastD 0)) with
    | none => rw [hc] at hf; cases hf
    | some t =>
        rcases t with ⟨α, β, γ⟩
        rw [hc] at hf
        simp only [Option.some.injEq] at hf
        subst hf
        refine ⟨fun l0 l1 o0 o1 hsum _ _ => ?_, fun l0 l1 l2 o0 o1 o2 hsum _ _ _ => ?_⟩
        · dsimp only [stage4LinComb2Out]
          calc α * (l0 * o0.uL j + l1 * o1.uL j) + β * (l0 * o0.uR j + l1 * o1.uR j) + γ
              = l0 * (α * o0.uL j + β * o0.uR j) + l1 * (α * o1.uL j + β * o1.uR j) + (l0 + l1) * γ := by
                  rw [hsum, one_mul]; ring
            _ = _ := by ring
        · dsimp only [stage4LinComb3Out]
          calc α * (l0 * o0.uL j + l1 * o1.uL j + l2 * o2.uL j) +
                β * (l0 * o0.uR j + l1 * o1.uR j + l2 * o2.uR j) + γ
              = l0 * (α * o0.uL j + β * o0.uR j) + l1 * (α * o1.uL j + β * o1.uR j) +
                l2 * (α * o2.uL j + β * o2.uR j) + (l0 + l1 + l2) * γ := by
                  rw [hsum, one_mul]; ring
            _ = _ := by ring
  obtain ⟨uCoeffRaw, cCoeffRaw, hDesc⟩ :=
    stage4SolveU_affineVec_descent_le H.hQG decode B rem hremLe Φ hAff
  let uCoeff : ∀ (r : Fin k), j.val < r.val → List Nat → List Digest32 → F × F :=
    fun r hr ch pref => uCoeffRaw r (by dsimp only [rem]; omega) ch pref ⟨0, by omega⟩
  let cCoeff : List Nat → List Digest32 → F := fun ch pref => cCoeffRaw ch pref ⟨0, by omega⟩
  refine ⟨uCoeff, cCoeff, ?_⟩
  let decidedAt : List Digest32 → Prop := fun ω =>
    ∃ (h1 : j.val + 1 < k) (v0 : Stage4View Proj) (sp0 : DecodedStage4 F k),
      runView progDet ω = some v0 ∧ decode v0 = some sp0 ∧
      listStrictlyInc sp0.slotsThroughC = true ∧
      isUndecidedStep modLimbs progDet (sp0.chainThroughU ⟨j.val + 1, h1⟩)
        (ω.take (sp0.uSlots ⟨j.val + 1, h1⟩)) j.val = false
  let EA : List Digest32 → Prop := fun ω =>
    ∃ (ch : List Nat) (v : Stage4View Proj),
      ch.getLastD 0 < v.2.2.length ∧ runView progDet ω = some v ∧
      stage4OkU decode j (ch.getLastD 0) ch v = true ∧
      ∃ sp α β γ, decode v = some sp ∧
        coeff ch (ω.take (ch.getLastD 0)) = some (α, β, γ) ∧
        α * (sp.us j * sp.us j) + β * ((sp.us j)⁻¹ * (sp.us j)⁻¹) + γ = 0
  let EB : List Digest32 → Prop := fun ω =>
    ∃ (ch : List Nat) (v : Stage4View Proj),
      ch.getLastD 0 < v.2.2.length ∧ runView progDet ω = some v ∧
      stage4OkC decode (ch.getLastD 0) ch v = true ∧
      ∃ sp α β γ, decode v = some sp ∧
        coeff (sp.chainThroughU j) (ω.take (sp.uSlots j)) = some (α, β, γ) ∧
        sp.c ≠ 0 ∧ cCoeff ch (ω.take (ch.getLastD 0)) ≠ 0 ∧
        α * (sp.us j * sp.us j) + β * ((sp.us j)⁻¹ * (sp.us j)⁻¹) + γ -
          (∑ r : Fin k, if hr : j.val < r.val then
            let ab := uCoeff r hr (sp.chainThroughU r) (ω.take (sp.uSlots r))
            ab.1 * (sp.us r * sp.us r) + ab.2 * ((sp.us r)⁻¹ * (sp.us r)⁻¹)
           else 0) -
          cCoeff ch (ω.take (ch.getLastD 0)) * sp.c⁻¹ = 0
  let EC : List Digest32 → Prop := fun ω =>
    ∃ (r : Fin k) (ch : List Nat) (v : Stage4View Proj),
      ch.getLastD 0 < v.2.2.length ∧ runView progDet ω = some v ∧
      stage4OkU decode r (ch.getLastD 0) ch v = true ∧
      ∃ (hr : j.val < r.val) (sp : DecodedStage4 F k) (α β γ : F),
        decode v = some sp ∧
        isUndecidedStep modLimbs progDet ch (ω.take (ch.getLastD 0)) j.val = true ∧
        coeff (sp.chainThroughU j) (ω.take (sp.uSlots j)) = some (α, β, γ) ∧
        (let ab := uCoeff r hr ch (ω.take (ch.getLastD 0))
         (ab.1 ≠ 0 ∨ ab.2 ≠ 0) ∧
         ab.1 * (sp.us r * sp.us r) + ab.2 * ((sp.us r)⁻¹ * (sp.us r)⁻¹) +
           ((∑ i : Fin k, if hi : j.val < i.val ∧ i.val < r.val then
               let abi := uCoeff i hi.1 (sp.chainThroughU i) (ω.take (sp.uSlots i))
               abi.1 * (sp.us i * sp.us i) + abi.2 * ((sp.us i)⁻¹ * (sp.us i)⁻¹)
             else 0) -
            (α * (sp.us j * sp.us j) + β * ((sp.us j)⁻¹ * (sp.us j)⁻¹) + γ)) = 0)
  have hDropSp : ∀ sp : DecodedStage4 F k, (stage4ChainAt rem hremLe sp).dropLast = sp.chainThroughU j := fun sp => by
    have h1 := stage4ChainAt_dropLast rem (by dsimp only [rem]; omega) sp
    dsimp only [stage4ChainAt] at h1
    rw [dite_eq_right (Nat.succ_ne_zero _)] at h1
    have hfin : (⟨k - (rem + 1), by omega⟩ : Fin k) = j := Fin.ext (by dsimp only [rem]; omega)
    rwa [hfin] at h1
  have hSlotLtSp : ∀ sp : DecodedStage4 F k, listStrictlyInc sp.slotsThroughC = true →
      sp.uSlots j < stage4SlotAt rem hremLe sp := fun sp hIncC => by
    have hOrd := listStrictlyInc_slotsThroughC_imp_uSlots_lt sp hIncC
    dsimp only [stage4SlotAt]
    split_ifs with hr0
    · exact hOrd.2.2.1 j
    · exact hOrd.2.1 j ⟨k - rem, by omega⟩ (by dsimp only [rem]; omega)
  -- Pointwise split of the integrand into `(EA ∧ decidedAt)` plus the `Φ`-descent integrand.
  have hSplitPt : ∀ ω ∈ support (sampleList (Ans := Digest32) N_max),
      (match runView progDet ω with
       | none => (0 : ℝ≥0∞)
       | some v0 =>
           match decode v0 with
           | none => 0
           | some sp0 =>
               if stage4OkU decode j (sp0.uSlots j) (sp0.chainThroughU j) v0 = true ∧ sp0.uSlots j < N_max then
                 match coeff (sp0.chainThroughU j) (ω.take (sp0.uSlots j)) with
                 | none => 0
                 | some (α, β, γ) =>
                     Pr{let x ← evalPureRew progDet N_max (stage4SolveU decode B rem v0)}[
                       match x.1 with
                       | none => false
                       | some o => decide (α * o.uL j + β * o.uR j + γ = 0)]
               else 0) ≤
      Set.indicator {ω | EA ω ∧ decidedAt ω} 1 ω +
      (match runView progDet ω with
       | none => (0 : ℝ≥0∞)
       | some v0 =>
           match decode v0 with
           | none => 0
           | some sp0 =>
               if stage4OkAt decode rem hremLe (stage4ChainAt rem hremLe sp0) v0 = true ∧
                  stage4SlotAt rem hremLe sp0 < N_max then
                 match Φ (stage4ChainAt rem hremLe sp0) (ω.take (stage4SlotAt rem hremLe sp0)) with
                 | none => 0
                 | some f =>
                     Pr{let x ← evalPureRew progDet N_max (stage4SolveU decode B rem v0)}[
                       match x.1 with
                       | none => false
                       | some o => decide (∀ idx : Fin 1, f idx o = 0)]
               else 0) := by
    intro ω hω
    have hLen : ω.length = N_max := length_of_mem_support_sampleList N_max ω hω
    cases hRun : runView progDet ω with
    | none => simp
    | some v0 =>
        dsimp only
        cases hd0 : decode v0 with
        | none => simp
        | some sp0 =>
            dsimp only
            by_cases hOk0 : stage4OkU decode j (sp0.uSlots j) (sp0.chainThroughU j) v0 = true ∧ sp0.uSlots j < N_max
            · rw [ite_eq_left hOk0]
              cases hcf : coeff (sp0.chainThroughU j) (ω.take (sp0.uSlots j)) with
              | none => exact bot_le
              | some t =>
                  rcases t with ⟨α, β, γ⟩
                  by_cases hEx : ∃ x ∈ support (evalPureRew progDet N_max (stage4SolveU decode B rem v0)),
                      match x.1 with
                      | none => False
                      | some o => α * o.uL j + β * o.uR j + γ = 0
                  · obtain ⟨x0, hx0Sup, hx0Hit⟩ := hEx
                    cases hx01 : x0.1 with
                    | none => simp [hx01] at hx0Hit
                    | some o0 =>
                        simp only [hx01] at hx0Hit
                        obtain ⟨_, sp0', hd0', hIncC, _, _⟩ :=
                          stage4SolveU_support_size decode N_max B rem v0 x0 o0 hx0Sup hx01
                        have hspEq : sp0' = sp0 := Option.some.inj (hd0'.symm.trans hd0)
                        rcases hspEq with rfl
                        obtain ⟨spT, hdT, _, _, _, _, huLtV, hcLtV, _, hTraceU, _⟩ :=
                          H.hTrace ω v0 hLen hRun
                        have hspEq2 : spT = sp0' := Option.some.inj (hdT.symm.trans hd0)
                        rcases hspEq2 with rfl
                        have hOrd := listStrictlyInc_slotsThroughC_imp_uSlots_lt spT hIncC
                        have hTakeAns := runView_ans_take_eq progDet H.hQG hLen hRun
                        by_cases hDec : rem > 0 ∧
                            isUndecidedStep modLimbs progDet
                              (stage4ChainAt rem hremLe spT) (ω.take (stage4SlotAt rem hremLe spT)) j.val = false
                        · have hj1 : j.val + 1 < k := by dsimp only [rem] at hDec; omega
                          have hfin : (⟨k - rem, by omega⟩ : Fin k) = ⟨j.val + 1, hj1⟩ :=
                            Fin.ext (by dsimp only [rem]; omega)
                          have hChNext : stage4ChainAt rem hremLe spT = spT.chainThroughU ⟨j.val + 1, hj1⟩ := by
                            dsimp only [stage4ChainAt]; rw [dite_eq_right (by omega), hfin]
                          have hSlNext : stage4SlotAt rem hremLe spT = spT.uSlots ⟨j.val + 1, hj1⟩ := by
                            dsimp only [stage4SlotAt]; rw [dite_eq_right (by omega), hfin]
                          have hUndecF : isUndecidedStep modLimbs progDet (spT.chainThroughU ⟨j.val + 1, hj1⟩)
                              (ω.take (spT.uSlots ⟨j.val + 1, hj1⟩)) j.val = false := by
                            rw [← hChNext, ← hSlNext]; exact hDec.2
                          set bNext := spT.uSlots ⟨j.val + 1, hj1⟩
                          set pref0 := ω.take bNext
                          have hbNextLtV : bNext < v0.2.2.length := huLtV ⟨j.val + 1, hj1⟩
                          have hbNextLeN : bNext ≤ N_max := le_trans (Nat.le_of_lt hbNextLtV) hTakeAns.1
                          have hPref0Len : pref0.length = bNext := List.length_take_of_le (by omega)
                          have hRunApp : runView progDet (pref0 ++ ω.drop bNext) = some v0 := by
                            simpa [pref0, List.take_append_drop] using hRun
                          obtain ⟨q0, k0, cPre0, b0, r0, hrp0⟩ :=
                            runPrefix_isInr_of_lt_ans_length progDet pref0 (ω.drop bNext) v0 hRunApp
                              (by rw [hPref0Len]; exact hbNextLtV)
                          have hbjLtNext : spT.uSlots j < bNext := hOrd.2.1 j ⟨j.val + 1, hj1⟩ (by dsimp; omega)
                          have hDec0 : stage4SeedDecided modLimbs true cPre0 (pref0.getD (spT.uSlots j) default) = true := by
                            dsimp only [isUndecidedStep] at hUndecF
                            have hgetN : (spT.chainThroughU ⟨j.val + 1, hj1⟩).getD (j.val + 2) 0 = bNext := by
                              rw [List.getD_eq_getElem?_getD,
                                List.getElem?_eq_getElem (by rw [chainThroughU_length]; dsimp; omega),
                                Option.getD_some, chainThroughU_getElem_succ spT ⟨j.val + 1, hj1⟩ (j.val + 1) (by dsimp; omega)]
                            have hgetC : (spT.chainThroughU ⟨j.val + 1, hj1⟩).getD (j.val + 1) 0 = spT.uSlots j := by
                              rw [List.getD_eq_getElem?_getD,
                                List.getElem?_eq_getElem (by rw [chainThroughU_length]; dsimp; omega),
                                Option.getD_some, chainThroughU_getElem_succ spT ⟨j.val + 1, hj1⟩ j.val (by dsimp; omega)]
                            rw [hgetN, hgetC, List.take_take, Nat.min_self] at hUndecF
                            change (match runPrefix pref0 progDet ∅ (fun _ => none) #[] with
                              | Sum.inr ⟨_, _, cPre0, _, _⟩ => !stage4SeedDecided modLimbs true cPre0 (pref0.getD (spT.uSlots j) default)
                              | Sum.inl _ => false) = false at hUndecF
                            rw [hrp0] at hUndecF
                            simpa using hUndecF
                          have hConst := stage4SolveU_const_u_of_decided H B j hj1 pref0 (by omega)
                            cPre0 q0 k0 b0 r0 hrp0 (spT.uSlots j) (by rw [hPref0Len]; exact hbjLtNext) hDec0
                            rem (by dsimp only [rem]; omega) v0 spT hd0 ⟨ω, hLen, hRun⟩
                            (by rw [hPref0Len, hTakeAns.2 bNext (Nat.le_of_lt hbNextLtV)]) rfl
                            (fun h => by omega)
                            (fun _ => by rw [hPref0Len, hfin]) x0 hx0Sup o0 hx01
                          have hUFixEq : stage4DecodeSeed modLimbs ofCanonical fallbackOne true cPre0 (pref0.getD (spT.uSlots j) default) =
                              spT.us j := by
                            have husEq := (hTraceU j (hOrd.2.2.2.1 j)).1
                            have hext : ∀ q val, cPre0 q = some val →
                                (detEval (fun _ d => d) default ω progDet ∅ (fun _ => none) #[]).2.1 q = some val := by
                              intro q val hqv
                              have heq := detEval_eq_runPrefix pref0 (ω.drop bNext) progDet
                                ∅ (fun _ => none) #[] (Nat.zero_le _)
                              rw [hrp0] at heq; dsimp only at heq
                              have hApp : pref0 ++ ω.drop bNext = ω := List.take_append_drop bNext ω
                              rw [hApp] at heq; rw [heq.2.2]
                              exact detEval_cache_mono ω _ cPre0 b0 r0 q val hqv
                            have hSeedEq : ω.getD (spT.uSlots j) default = pref0.getD (spT.uSlots j) default := by
                              dsimp only [pref0]
                              rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_take_of_lt hbjLtNext]
                            rw [husEq, hSeedEq]
                            exact (stage4DecodeSeed_eq_of_decided modLimbs ofCanonical fallbackOne true cPre0 _ hext _ hDec0).symm
                          rw [hUFixEq] at hConst
                          have hEA : EA ω := by
                            refine ⟨spT.chainThroughU j, v0, ?_, hRun, ?_, spT, α, β, γ, hd0, ?_, ?_⟩
                            · rw [spT.chainThroughU_getLastD]; exact huLtV j
                            · rw [spT.chainThroughU_getLastD]; exact hOk0.1
                            · rw [spT.chainThroughU_getLastD]; exact hcf
                            · rw [← hConst.1, ← hConst.2]; exact hx0Hit
                          have hDecAt : decidedAt ω := ⟨hj1, v0, spT, hRun, hd0, hIncC, hUndecF⟩
                          refine le_trans (prEvent_le_one _) ?_
                          rw [Set.indicator_of_mem (⟨hEA, hDecAt⟩ : ω ∈ {ω | EA ω ∧ decidedAt ω}), Pi.one_apply]
                          exact le_self_add
                        · -- Undecided (or `rem = 0`): goes directly into `Φ`!
                          have hOkRem : stage4OkAt decode rem hremLe (stage4ChainAt rem hremLe spT) v0 = true := by
                            dsimp only [stage4OkAt, stage4ChainAt]
                            by_cases hr0 : rem = 0
                            · rw [dite_eq_left hr0, dite_eq_left hr0, spT.chainThroughC_getLastD]
                              simp [stage4OkC, hd0, hIncC]
                            · rw [dite_eq_right hr0, dite_eq_right hr0, spT.chainThroughU_getLastD]
                              simp [stage4OkU, hd0, hOrd.2.2.2.1]
                          have hSlLtV : stage4SlotAt rem hremLe spT < v0.2.2.length := by
                            dsimp only [stage4SlotAt]
                            split_ifs
                            · exact hcLtV
                            · exact huLtV _
                          have hSlLtN : stage4SlotAt rem hremLe spT < N_max := lt_of_lt_of_le hSlLtV hTakeAns.1
                          have hCondRem : stage4OkAt decode rem hremLe (stage4ChainAt rem hremLe spT) v0 = true ∧
                              stage4SlotAt rem hremLe spT < N_max := ⟨hOkRem, hSlLtN⟩
                          have hPhiEq : Φ (stage4ChainAt rem hremLe spT) (ω.take (stage4SlotAt rem hremLe spT)) =
                              some (fun _ o => α * o.uL j + β * o.uR j + γ) := by
                            dsimp only [Φ]
                            rw [ite_eq_right hDec, hDropSp spT, spT.chainThroughU_getLastD, List.take_take,
                              Nat.min_eq_left (Nat.le_of_lt (hSlotLtSp spT hIncC)), hcf]
                          rw [ite_eq_left hCondRem, hPhiEq]
                          refine le_trans ?_ le_add_self
                          refine le_of_eq (prEvent_congr_pred _ fun x => ?_)
                          cases x.1 with
                          | none => simp
                          | some o => simp
                  · have hZero : Pr{let x ← evalPureRew progDet N_max (stage4SolveU decode B rem v0)}[
                        match x.1 with
                        | none => false
                        | some o => decide (α * o.uL j + β * o.uR j + γ = 0)] = 0 :=
                      (prEvent_eq_zero_iff _ _).mpr fun x hx hhit => by
                        refine hEx ⟨x, hx, ?_⟩
                        cases hx1 : x.1 with
                        | none => simp [hx1] at hhit
                        | some o => simpa [hx1] using hhit
                    dsimp only; rw [hZero]; exact bot_le
            · rw [ite_eq_right hOk0]; exact bot_le
  -- Integrate `hSplitPt`, apply `hDesc`, and combine the disjoint `(EA ∧ decidedAt)` and `E_desc` events.
  dsimp only [progDet] at hSplitPt
  have hDescBridge :
      (∫⁻ ω : List Digest32,
        (match runView (detProver >>= verif) ω with
         | none => (0 : ℝ≥0∞)
         | some v0 =>
             match decode v0 with
             | none => 0
             | some sp0 =>
                 if stage4OkAt decode rem hremLe (stage4ChainAt rem hremLe sp0) v0 = true ∧
                    stage4SlotAt rem hremLe sp0 < N_max then
                   match Φ (stage4ChainAt rem hremLe sp0) (ω.take (stage4SlotAt rem hremLe sp0)) with
                   | none => 0
                   | some f =>
                       Pr{let x ← evalPureRew (detProver >>= verif) N_max (stage4SolveU decode B rem v0)}[
                         match x.1 with
                         | none => false
                         | some o => decide (∀ idx : Fin 1, f idx o = 0)]
                 else 0)
        ∂𝒟[sampleList (Ans := Digest32) N_max]) ≤
      Pr{let ω ← sampleList (Ans := Digest32) N_max}[
        ∃ v sp o f,
          runView (detProver >>= verif) ω = some v ∧ decode v = some sp ∧
          stage4SolveBase decode v = some o ∧
          listStrictlyInc sp.slotsThroughC = true ∧
          Φ (stage4ChainAt rem hremLe sp) (ω.take (stage4SlotAt rem hremLe sp)) = some f ∧
          ∀ idx : Fin 1,
            f idx o -
              (∑ r : Fin k,
                if hr : k - rem ≤ r.val then
                  let ab := uCoeffRaw r hr (sp.chainThroughU r) (ω.take (sp.uSlots r)) idx
                  ab.1 * o.uL r + ab.2 * o.uR r
                else 0) -
              cCoeffRaw sp.chainThroughC (ω.take sp.cSlot) idx * o.cInv = 0] := by
    refine le_trans (le_of_eq (MeasureTheory.lintegral_congr fun ω => ?_)) hDesc
    cases runView (detProver >>= verif) ω with
    | none => rfl
    | some v0 =>
        dsimp only
        cases decode v0 with
        | none => rfl
        | some sp0 =>
            dsimp only
            split_ifs
            · cases Φ (stage4ChainAt rem hremLe sp0) (ω.take (stage4SlotAt rem hremLe sp0)) with
              | none => rfl
              | some f =>
                  refine prEvent_congr_pred _ fun x => ?_
                  cases x.1 <;> simp
            · rfl
  refine (MeasureTheory.lintegral_mono_ae
    (evalDist.ae_of_forall_mem_support _ _ MeasurableSet.of_discrete hSplitPt)).trans ?_
  rw [MeasureTheory.lintegral_add_left Measurable.of_discrete,
    MeasureTheory.lintegral_indicator_one MeasurableSet.of_discrete, ← prEvent_eq_evalDist_of_discrete]
  refine (add_le_add le_rfl hDescBridge).trans ?_
  rw [prEvent_eq_evalDist_of_discrete, prEvent_eq_evalDist_of_discrete,
    prEvent_eq_evalDist_of_discrete, prEvent_eq_evalDist_of_discrete, prEvent_eq_evalDist_of_discrete,
    ← MeasureTheory.lintegral_indicator_one MeasurableSet.of_discrete,
    ← MeasureTheory.lintegral_indicator_one MeasurableSet.of_discrete,
    ← MeasureTheory.lintegral_indicator_one MeasurableSet.of_discrete,
    ← MeasureTheory.lintegral_indicator_one MeasurableSet.of_discrete,
    ← MeasureTheory.lintegral_indicator_one MeasurableSet.of_discrete,
    ← MeasureTheory.lintegral_add_left Measurable.of_discrete,
    ← MeasureTheory.lintegral_add_left Measurable.of_discrete,
    ← MeasureTheory.lintegral_add_left Measurable.of_discrete]
  refine MeasureTheory.lintegral_mono_ae
    (evalDist.ae_of_forall_mem_support _ _ MeasurableSet.of_discrete fun ω hω => ?_)
  have hLen : ω.length = N_max := length_of_mem_support_sampleList N_max ω hω
  set Edesc : Set (List Digest32) := {ω |
    ∃ v sp o f,
      runView progDet ω = some v ∧ decode v = some sp ∧
      stage4SolveBase decode v = some o ∧
      listStrictlyInc sp.slotsThroughC = true ∧
      Φ (stage4ChainAt rem hremLe sp) (ω.take (stage4SlotAt rem hremLe sp)) = some f ∧
      ∀ idx : Fin 1,
        f idx o -
          (∑ r : Fin k,
            if hr : k - rem ≤ r.val then
              let ab := uCoeffRaw r hr (sp.chainThroughU r) (ω.take (sp.uSlots r)) idx
              ab.1 * o.uL r + ab.2 * o.uR r
            else 0) -
          cCoeffRaw sp.chainThroughC (ω.take sp.cSlot) idx * o.cInv = 0}
  by_cases hDecAt : decidedAt ω
  · have hNotDesc : ω ∉ Edesc := by
      intro ⟨v, sp, _, f, hRun, hd, _, _, hPhi, _⟩
      rcases hDecAt with ⟨h1, v0, sp0, hRun0, hd0, _, hUndecF⟩
      have hvEq : v0 = v := Option.some.inj (hRun0.symm.trans hRun)
      subst hvEq
      have hspEq : sp0 = sp := Option.some.inj (hd0.symm.trans hd)
      subst hspEq
      have hremPos : 0 < rem := by dsimp only [rem]; omega
      have hfin : (⟨k - rem, by omega⟩ : Fin k) = ⟨j.val + 1, h1⟩ := Fin.ext (by dsimp only [rem]; omega)
      have hChNext : stage4ChainAt rem hremLe sp0 = sp0.chainThroughU ⟨j.val + 1, h1⟩ := by
        dsimp only [stage4ChainAt]; rw [dite_eq_right (by omega), hfin]
      have hSlNext : stage4SlotAt rem hremLe sp0 = sp0.uSlots ⟨j.val + 1, h1⟩ := by
        dsimp only [stage4SlotAt]; rw [dite_eq_right (by omega), hfin]
      dsimp only [Φ] at hPhi
      rw [hChNext, hSlNext, ite_eq_left ⟨hremPos, hUndecF⟩] at hPhi
      cases hPhi
    rw [Set.indicator_of_notMem hNotDesc, add_zero]
    by_cases hEA : EA ω
    · rw [Set.indicator_of_mem (⟨hEA, hDecAt⟩ : ω ∈ {ω | EA ω ∧ decidedAt ω}),
        Set.indicator_of_mem (hEA : ω ∈ {ω | EA ω})]
      exact le_trans le_self_add le_self_add
    · rw [Set.indicator_of_notMem (fun h => hEA h.1 : ω ∉ {ω | EA ω ∧ decidedAt ω})]; exact bot_le
  · rw [Set.indicator_of_notMem (fun h => hDecAt h.2 : ω ∉ {ω | EA ω ∧ decidedAt ω}), zero_add]
    by_cases hIn : ω ∈ Edesc
    · rw [Set.indicator_of_mem hIn, Pi.one_apply]
      obtain ⟨v, sp, o, f, hRun, hd, hBase, hIncC, hPhi, hEqAll⟩ := hIn
      have hEq0 := hEqAll ⟨0, by omega⟩
      dsimp only [Φ] at hPhi
      split_ifs at hPhi with hskip
      · rw [hDropSp sp, sp.chainThroughU_getLastD, List.take_take,
          Nat.min_eq_left (Nat.le_of_lt (hSlotLtSp sp hIncC))] at hPhi
        cases hcf : coeff (sp.chainThroughU j) (ω.take (sp.uSlots j)) with
        | none => simp [hcf] at hPhi
        | some t =>
            rcases t with ⟨α, β, γ⟩
            simp only [hcf, Option.some.injEq] at hPhi
            subst hPhi
            obtain ⟨_, _, sp', hd', hcNe0, _, _, hcInv, huLR, _⟩ :=
              stage4SolveBase_size decode v o hBase
            have hspEq : sp' = sp := Option.some.inj (hd'.symm.trans hd)
            rcases hspEq with rfl
            obtain ⟨spT, hdT, _, _, _, _, huLtV, hcLtV, _, _, _⟩ := H.hTrace ω v hLen hRun
            have hspEq2 : spT = sp' := Option.some.inj (hdT.symm.trans hd)
            rcases hspEq2 with rfl
            have hOrd := listStrictlyInc_slotsThroughC_imp_uSlots_lt spT hIncC
            have hSumRewrite :
                (∑ r : Fin k,
                  if hr : k - rem ≤ r.val then
                    let ab := uCoeffRaw r hr (spT.chainThroughU r) (ω.take (spT.uSlots r)) ⟨0, by omega⟩
                    ab.1 * o.uL r + ab.2 * o.uR r
                  else 0) =
                (∑ r : Fin k,
                  if hr : j.val < r.val then
                    let ab := uCoeff r hr (spT.chainThroughU r) (ω.take (spT.uSlots r))
                    ab.1 * (spT.us r * spT.us r) + ab.2 * ((spT.us r)⁻¹ * (spT.us r)⁻¹)
                  else 0) := by
              refine Finset.sum_congr rfl fun r _ => ?_
              by_cases hjr : j.val < r.val
              · have hge : k - rem ≤ r.val := by dsimp only [rem]; omega
                rw [dite_eq_left hge, dite_eq_left hjr, (huLR r).1, (huLR r).2]
              · have hnot : ¬ (k - rem ≤ r.val) := by dsimp only [rem]; omega
                rw [dite_eq_right hnot, dite_eq_right hjr]
            dsimp only at hEq0
            rw [(huLR j).1, (huLR j).2, hcInv, hSumRewrite] at hEq0
            by_cases hcNz : cCoeff spT.chainThroughC (ω.take spT.cSlot) ≠ 0
            · have hEB : EB ω := by
                refine ⟨spT.chainThroughC, v, ?_, hRun, ?_, spT, α, β, γ, hd, hcf, hcNe0, ?_, ?_⟩
                · rw [spT.chainThroughC_getLastD]; exact hcLtV
                · rw [spT.chainThroughC_getLastD]; simp [stage4OkC, hd, hIncC]
                · rw [spT.chainThroughC_getLastD]; exact hcNz
                · rw [spT.chainThroughC_getLastD]; exact hEq0
              rw [Set.indicator_of_mem (s := {ω | EB ω}) hEB, Pi.one_apply]
              exact le_trans le_add_self le_self_add
            · push Not at hcNz
              have hEqNoC :
                  α * (spT.us j * spT.us j) + β * ((spT.us j)⁻¹ * (spT.us j)⁻¹) + γ -
                    (∑ r : Fin k, if hr : j.val < r.val then
                      let ab := uCoeff r hr (spT.chainThroughU r) (ω.take (spT.uSlots r))
                      ab.1 * (spT.us r * spT.us r) + ab.2 * ((spT.us r)⁻¹ * (spT.us r)⁻¹)
                     else 0) = 0 := by
                have h0 : cCoeffRaw spT.chainThroughC (ω.take spT.cSlot) ⟨0, by omega⟩ = 0 := hcNz
                rw [h0, zero_mul, sub_zero] at hEq0
                exact hEq0
              let S := (Finset.univ : Finset (Fin k)).filter fun r : Fin k =>
                ∃ hr : j.val < r.val,
                  let ab := uCoeff r hr (spT.chainThroughU r) (ω.take (spT.uSlots r))
                  ab.1 ≠ 0 ∨ ab.2 ≠ 0
              by_cases hSne : S.Nonempty
              · let rStar := S.max' hSne
                have hrMem : rStar ∈ S := Finset.max'_mem S hSne
                rcases (Finset.mem_filter.mp hrMem).2 with ⟨hrGt, hrNz⟩
                have hrMax : ∀ r : Fin k, (hr : j.val < r.val) → rStar.val < r.val →
                    (uCoeff r hr (spT.chainThroughU r) (ω.take (spT.uSlots r))).1 = 0 ∧
                    (uCoeff r hr (spT.chainThroughU r) (ω.take (spT.uSlots r))).2 = 0 := by
                  intro r hr hgt
                  by_contra hnot
                  have hor : (uCoeff r hr (spT.chainThroughU r) (ω.take (spT.uSlots r))).1 ≠ 0 ∨
                      (uCoeff r hr (spT.chainThroughU r) (ω.take (spT.uSlots r))).2 ≠ 0 := by
                    by_cases h1 : (uCoeff r hr (spT.chainThroughU r) (ω.take (spT.uSlots r))).1 = 0
                    · exact Or.inr fun h2 => hnot ⟨h1, h2⟩
                    · exact Or.inl h1
                  have hle : r ≤ rStar := Finset.le_max' S r (Finset.mem_filter.mpr ⟨Finset.mem_univ r, hr, hor⟩)
                  have : r.val ≤ rStar.val := hle
                  omega
                have hSumSplit :
                    (∑ r : Fin k, if hr : j.val < r.val then
                      let ab := uCoeff r hr (spT.chainThroughU r) (ω.take (spT.uSlots r))
                      ab.1 * (spT.us r * spT.us r) + ab.2 * ((spT.us r)⁻¹ * (spT.us r)⁻¹)
                     else 0) =
                    (let ab := uCoeff rStar hrGt (spT.chainThroughU rStar) (ω.take (spT.uSlots rStar))
                     ab.1 * (spT.us rStar * spT.us rStar) + ab.2 * ((spT.us rStar)⁻¹ * (spT.us rStar)⁻¹)) +
                    (∑ i : Fin k, if hi : j.val < i.val ∧ i.val < rStar.val then
                      let abi := uCoeff i hi.1 (spT.chainThroughU i) (ω.take (spT.uSlots i))
                      abi.1 * (spT.us i * spT.us i) + abi.2 * ((spT.us i)⁻¹ * (spT.us i)⁻¹)
                     else 0) := by
                  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ rStar),
                    ← Finset.add_sum_erase _ _ (Finset.mem_univ rStar)]
                  rw [dite_eq_left hrGt, dite_eq_right (by omega), zero_add]
                  congr 1
                  refine Finset.sum_congr rfl fun i hi => ?_
                  have hine : i.val ≠ rStar.val := fun h => (Finset.mem_erase.mp hi).1 (Fin.ext h)
                  by_cases hjLt : j.val < i.val
                  · by_cases hiLt : i.val < rStar.val
                    · rw [dite_eq_left hjLt, dite_eq_left ⟨hjLt, hiLt⟩]
                    · rw [dite_eq_left hjLt, dite_eq_right (by omega)]
                      have h0 := hrMax i hjLt (by omega)
                      simp [h0.1, h0.2]
                  · rw [dite_eq_right hjLt, dite_eq_right (by omega)]
                have hj1 : j.val + 1 < k := by have := rStar.isLt; omega
                have hremPos : 0 < rem := by dsimp only [rem]; omega
                have hUndecNext : isUndecidedStep modLimbs progDet (spT.chainThroughU ⟨j.val + 1, hj1⟩)
                    (ω.take (spT.uSlots ⟨j.val + 1, hj1⟩)) j.val = true := by
                  have hfin : (⟨k - rem, by omega⟩ : Fin k) = ⟨j.val + 1, hj1⟩ :=
                    Fin.ext (by dsimp only [rem]; omega)
                  have hChNext : stage4ChainAt rem hremLe spT = spT.chainThroughU ⟨j.val + 1, hj1⟩ := by
                    dsimp only [stage4ChainAt]; rw [dite_eq_right (by omega), hfin]
                  have hSlNext : stage4SlotAt rem hremLe spT = spT.uSlots ⟨j.val + 1, hj1⟩ := by
                    dsimp only [stage4SlotAt]; rw [dite_eq_right (by omega), hfin]
                  rw [hChNext, hSlNext] at hskip
                  cases hu : isUndecidedStep modLimbs progDet (spT.chainThroughU ⟨j.val + 1, hj1⟩)
                      (ω.take (spT.uSlots ⟨j.val + 1, hj1⟩)) j.val with
                  | true => rfl
                  | false => exact absurd ⟨hremPos, hu⟩ hskip
                have hUndecR : isUndecidedStep modLimbs progDet (spT.chainThroughU rStar)
                    (ω.take (spT.uSlots rStar)) j.val = true := by
                  rw [isUndecidedStep_chainThroughU_eq modLimbs progDet spT hIncC ω j rStar hrGt]
                  exact hUndecNext
                have hEC : EC ω := by
                  refine ⟨rStar, spT.chainThroughU rStar, v, ?_, hRun, ?_, hrGt, spT, α, β, γ, hd, ?_, hcf, ?_, ?_⟩
                  · rw [spT.chainThroughU_getLastD]; exact huLtV rStar
                  · rw [spT.chainThroughU_getLastD]; simp [stage4OkU, hd, hOrd.2.2.2.1 rStar]
                  · rw [spT.chainThroughU_getLastD]; exact hUndecR
                  · rw [spT.chainThroughU_getLastD]; exact hrNz
                  · rw [spT.chainThroughU_getLastD]
                    rw [hSumSplit] at hEqNoC
                    linear_combination -hEqNoC
                rw [Set.indicator_of_mem (s := {ω | EC ω}) hEC, Pi.one_apply]
                exact le_add_self
              · have hAll0 : (∑ r : Fin k, if hr : j.val < r.val then
                    let ab := uCoeff r hr (spT.chainThroughU r) (ω.take (spT.uSlots r))
                    ab.1 * (spT.us r * spT.us r) + ab.2 * ((spT.us r)⁻¹ * (spT.us r)⁻¹)
                   else 0) = 0 := by
                  refine Finset.sum_eq_zero fun r _ => ?_
                  split_ifs with hr
                  · have hnot : ¬ ((uCoeff r hr (spT.chainThroughU r) (ω.take (spT.uSlots r))).1 ≠ 0 ∨
                        (uCoeff r hr (spT.chainThroughU r) (ω.take (spT.uSlots r))).2 ≠ 0) := by
                      intro hor
                      exact hSne ⟨r, Finset.mem_filter.mpr ⟨Finset.mem_univ r, hr, hor⟩⟩
                    have h1 : (uCoeff r hr (spT.chainThroughU r) (ω.take (spT.uSlots r))).1 = 0 :=
                      Classical.byContradiction fun h => hnot (Or.inl h)
                    have h2 : (uCoeff r hr (spT.chainThroughU r) (ω.take (spT.uSlots r))).2 = 0 :=
                      Classical.byContradiction fun h => hnot (Or.inr h)
                    simp [h1, h2]
                  · rfl
                rw [hAll0, sub_zero] at hEqNoC
                have hEA : EA ω := by
                  refine ⟨spT.chainThroughU j, v, ?_, hRun, ?_, spT, α, β, γ, hd, ?_, hEqNoC⟩
                  · rw [spT.chainThroughU_getLastD]; exact huLtV j
                  · rw [spT.chainThroughU_getLastD]; simp [stage4OkU, hd, hOrd.2.2.2.1 j]
                  · rw [spT.chainThroughU_getLastD]; exact hcf
                rw [Set.indicator_of_mem (hEA : ω ∈ {ω | EA ω}), Pi.one_apply]
                exact le_trans le_self_add le_self_add
    · rw [Set.indicator_of_notMem hIn]; exact bot_le

/-- Unified 3-case pre-sample bound for a `Fin k`-indexed family of level-`j` affine equations
`α * o.uL j + β * o.uR j + γ = 0` on `stage4SolveU decode B (k - 1 - j) v0`. -/
lemma stage4SolveU_familyEq_bound_le {F POut Full Proj : Type} [FieldModel F] [Fintype F] [DecidableEq F]
    {k Q N_max : Nat}
    {modLimbs : Limbs4} {ofCanonical : Limbs4 → F} {fallbackZero fallbackOne : F}
    {detProver : OracleComp Sha256ROSpec POut}
    {verif : POut → OracleComp Sha256ROSpec (Option (Full × Proj × List ByteArray))}
    {decode : Stage4View Proj → Option (DecodedStage4 F k)}
    (H : Stage4TraceHyp modLimbs ofCanonical fallbackZero fallbackOne detProver verif decode Q N_max)
    (cNum cEnd cDen cFP : Nat) (hcDen : 0 < cDen)
    (hSumDup : letI : MeasurableSpace (List Digest32) := ⊤
      (∑ t ∈ Finset.range Q,
        ∫⁻ ω : List Digest32, (2 : ℝ≥0∞) ^ listDupCount (ω.take t) ∂𝒟[sampleList (Ans := Digest32) N_max]) +
      (∫⁻ ω : List Digest32, (2 : ℝ≥0∞) ^ listDupCount ω ∂𝒟[sampleList (Ans := Digest32) N_max]) ≤
        ((cNum : ℝ≥0∞) / (cDen : ℝ≥0∞)) * (Q + 1 : ℝ≥0∞))
    (hRangeDup : letI : MeasurableSpace (List Digest32) := ⊤
      (∑ t ∈ Finset.range Q,
        ∫⁻ ω : List Digest32, (2 : ℝ≥0∞) ^ listDupCount (ω.take t) ∂𝒟[sampleList (Ans := Digest32) N_max]) ≤
        ((cNum : ℝ≥0∞) / (cDen : ℝ≥0∞)) * (Q : ℝ≥0∞))
    (hEndDup : letI : MeasurableSpace (List Digest32) := ⊤
      (∫⁻ ω : List Digest32, (2 : ℝ≥0∞) ^ listDupCount ω ∂𝒟[sampleList (Ans := Digest32) N_max]) ≤
        (cEnd : ℝ≥0∞) / (cDen : ℝ≥0∞))
    (hFPInt : letI : MeasurableSpace (List Digest32) := ⊤
      (∫⁻ ω : List Digest32, (2 : ℝ≥0∞) ^ listDupCount ω * (fieldPairs modLimbs ofCanonical ω : ℝ≥0∞)
        ∂𝒟[sampleList (Ans := Digest32) N_max]) ≤ (cFP : ℝ≥0∞))
    (B : Nat)
    (coeff : Fin k → List Nat → List Digest32 → Option (F × F × F))
    (hNonTriv : ∀ j ch pref α β γ, coeff j ch pref = some (α, β, γ) → α ≠ 0 ∨ β ≠ 0)
    (skipA : Bool)
    (hSkipA : skipA = true → ∀ j ch pref α β γ, coeff j ch pref = some (α, β, γ) →
      ∀ u : F, u ≠ 0 → α * (u * u) + β * (u⁻¹ * u⁻¹) + γ ≠ 0) :
    letI : MeasurableSpace (List Digest32) := ⊤
    (∑ j : Fin k,
      ∫⁻ ω : List Digest32,
        (match runView (detProver >>= verif) ω with
         | none => 0
         | some v0 =>
             match decode v0 with
             | none => 0
             | some sp0 =>
                 if stage4OkU decode j (sp0.uSlots j) (sp0.chainThroughU j) v0 = true ∧ sp0.uSlots j < N_max then
                   match coeff j (sp0.chainThroughU j) (ω.take (sp0.uSlots j)) with
                   | none => 0
                   | some (α, β, γ) =>
                       Pr{let x ← evalPureRew (detProver >>= verif) N_max (stage4SolveU decode B (k - 1 - j.val) v0)}[
                         match x.1 with
                         | none => false
                         | some o => decide (α * o.uL j + β * o.uR j + γ = 0)]
                 else 0)
        ∂𝒟[sampleList (Ans := Digest32) N_max]) ≤
    (if skipA then 0 else
      (((3 * cNum * 4 + cNum * 5 + cDen * (cFP + 1)) * Q +
        (3 * cEnd * 4 + cEnd * 5 + cDen * (cFP + 1)) * k : Nat) : ℝ≥0∞) /
        (((3 * cDen : Nat) : ℝ≥0∞) * ((FieldModel.modulus F - 1 : Nat) : ℝ≥0∞))) +
    (((3 * cNum * k + cNum * (k * (k + 1) / 2 + 2 * k) + cDen * (cFP + 1) * k : Nat) : ℝ≥0∞) * (Q + 1 : ℝ≥0∞) /
      (((3 * cDen : Nat) : ℝ≥0∞) * ((FieldModel.modulus F - 1 : Nat) : ℝ≥0∞))) +
    (((3 * cNum * 4 * (k - 1) + cNum * (k * (k - 1) / 2 + 5 * (k - 1)) + cDen * (cFP + 1) * (k - 1)) * Q +
      (3 * cEnd * 4 + cEnd * (1 + k + 4) + cDen * (cFP + 1)) * min (k * (k - 1) / 2) (k * Q) : Nat) : ℝ≥0∞) /
      (((3 * cDen : Nat) : ℝ≥0∞) * ((FieldModel.modulus F - 1 : Nat) : ℝ≥0∞)) := by
  classical
  let : MeasurableSpace (List Digest32) := ⊤
  set progDet := detProver >>= verif
  have hEach := fun j : Fin k => stage4SolveU_singleEq_threeWay_le H B j (coeff j)
  let uCoeff : ∀ (j r : Fin k), j.val < r.val → List Nat → List Digest32 → F × F :=
    fun j => (hEach j).choose
  let cCoeff : Fin k → List Nat → List Digest32 → F :=
    fun j => (hEach j).choose_spec.choose
  have hEachSpec : ∀ j : Fin k, _ := fun j => (hEach j).choose_spec.choose_spec
  refine (Finset.sum_le_sum fun j _ => hEachSpec j).trans ?_
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
  refine add_le_add (add_le_add ?_ ?_) ?_
  · -- Case A: `∑ j, Pr[EA j]`
    cases hSkip : skipA with
    | true =>
        simp only [↓reduceIte]
        refine le_of_eq (Finset.sum_eq_zero fun j _ => (prEvent_eq_zero_iff _ _).mpr fun ω hω hHit => ?_)
        have hLen : ω.length = N_max := length_of_mem_support_sampleList N_max ω hω
        rcases hHit with ⟨ch, v, _, hRun, _, sp, α, β, γ, hd, hcf, heq⟩
        obtain ⟨spT, hdT, _, _, husNe, _, _, _, _, _, _⟩ := H.hTrace ω v hLen hRun
        have hspEq : spT = sp := Option.some.inj (hdT.symm.trans hd)
        rcases hspEq with rfl
        exact hSkipA hSkip j ch (ω.take (ch.getLastD 0)) α β γ hcf (spT.us j) (husNe j) heq
    | false =>
        simp only [Bool.false_eq_true, ↓reduceIte]
        let targetA : List Nat → List Digest32 → Sha256ROSpec.QueryCache → Finset F := fun ch pref _ =>
          if h : 2 ≤ ch.length ∧ ch.length - 2 < k then
            match coeff ⟨ch.length - 2, h.2⟩ ch pref with
            | some (α, β, γ) => laurentRoots α β γ
            | none => ∅
          else ∅
        have hCardA : ∀ ch pref cA, (targetA ch pref cA).card ≤ 4 := fun ch pref _ => by
          dsimp only [targetA]
          split_ifs with h
          · cases hcf : coeff ⟨ch.length - 2, h.2⟩ ch pref with
            | none => simp
            | some t =>
                rcases t with ⟨α, β, γ⟩
                have hnt := hNonTriv ⟨ch.length - 2, h.2⟩ ch pref α β γ hcf
                exact card_laurentRoots_le_four α β γ (by tauto)
          · simp
        exact sum_allU_disjoint_threeCase_le modLimbs ofCanonical fallbackOne true
          H.hMod H.hof H.hBound H.h254 H.h3 decode H.hQ H.hQG H.hQle H.hNmax
          cNum cEnd cDen cFP hcDen hRangeDup hEndDup hFPInt H.hUniqU H.hKeyAllU
          (fun _ _ => ∅) 0 (fun _ _ => by simp) targetA 4 4 hCardA
          (fun _ _ _ _ _ _ _ _ _ _ _ cA => hCardA _ _ cA)
          (fun _ _ _ _ _ _ => rfl)
          (fun j ch ω v => ∃ sp α β γ, decode v = some sp ∧
            coeff j ch (ω.take (ch.getLastD 0)) = some (α, β, γ) ∧
            α * (sp.us j * sp.us j) + β * ((sp.us j)⁻¹ * (sp.us j)⁻¹) + γ = 0)
          (by
            intro ω j ch v hLen hlt hRun hok ⟨sp, α, β, γ, hd, hcf, heq⟩
            obtain ⟨spT, hdT, _, _, husNe, _, _, _, _, hTraceU, _⟩ := H.hTrace ω v hLen hRun
            have hspEq : spT = sp := Option.some.inj (hdT.symm.trans hd)
            rcases hspEq with rfl
            dsimp only [stage4OkU] at hok
            simp only [hd, Bool.and_eq_true, beq_iff_eq] at hok
            have hChEq : spT.chainThroughU j = ch := hok.2
            have hCl : ch.length = j.val + 2 := by rw [← hChEq, chainThroughU_length]
            have hbEq : ch.getLastD 0 = spT.uSlots j := hok.1.1.symm
            obtain ⟨huEq, huDec, huNotExp⟩ := hTraceU j hok.1.2
            refine ⟨hCl, ?_, fun _ hs => (Finset.notMem_empty _ hs).elim, hbEq.symm ▸ huDec, ?_⟩
            · rw [hbEq]; exact huNotExp
            · rw [hbEq, ← huEq]
              dsimp only [targetA]
              have hcond : 2 ≤ ch.length ∧ ch.length - 2 < k := ⟨by omega, by omega⟩
              rw [dite_eq_left hcond]
              have hfin : (⟨ch.length - 2, hcond.2⟩ : Fin k) = j := Fin.ext (by dsimp; omega)
              rw [hfin, ← hbEq, hcf]
              exact mem_laurentRoots (husNe j) heq)
  · -- Case B: `∑ j, Pr[EB j]` via `sum_chain_threeCase_le` at `cSlot` with `A_max = k - j.val, R_max = 1`.
    have hEachB : ∀ j : Fin k,
        Pr{let ω ← sampleList (Ans := Digest32) N_max}[
          ∃ (ch : List Nat) (v : Stage4View Proj),
            ch.getLastD 0 < v.2.2.length ∧ runView progDet ω = some v ∧
            stage4OkC decode (ch.getLastD 0) ch v = true ∧
            ∃ sp α β γ, decode v = some sp ∧
              coeff j (sp.chainThroughU j) (ω.take (sp.uSlots j)) = some (α, β, γ) ∧
              sp.c ≠ 0 ∧ cCoeff j ch (ω.take (ch.getLastD 0)) ≠ 0 ∧
              α * (sp.us j * sp.us j) + β * ((sp.us j)⁻¹ * (sp.us j)⁻¹) + γ -
                (∑ r : Fin k, if hr : j.val < r.val then
                  let ab := uCoeff j r hr (sp.chainThroughU r) (ω.take (sp.uSlots r))
                  ab.1 * (sp.us r * sp.us r) + ab.2 * ((sp.us r)⁻¹ * (sp.us r)⁻¹)
                 else 0) -
                cCoeff j ch (ω.take (ch.getLastD 0)) * sp.c⁻¹ = 0] ≤
        ((3 * cNum * 1 + cNum * (1 + (k - j.val) + 1) + cDen * (cFP + 1) : Nat) : ℝ≥0∞) * (Q + 1 : ℝ≥0∞) /
          (((3 * cDen : Nat) : ℝ≥0∞) * ((FieldModel.modulus F - 1 : Nat) : ℝ≥0∞)) := by
      intro j
      let ancB : List Nat → List Digest32 → Finset Digest32 := fun ch pref =>
        (Finset.univ : Finset (Fin (k - j.val))).image fun t =>
          pref.getD (ch.getD (j.val + t.val + 1) 0) default
      have hCardAncB : ∀ ch pref, (ancB ch pref).card ≤ k - j.val := fun ch pref =>
        (Finset.card_image_le).trans (by simp)
      let targetB : List Nat → List Digest32 → Sha256ROSpec.QueryCache → Finset F := fun ch pref cA =>
        match coeff j (ch.take (j.val + 2)) (pref.take (ch.getD (j.val + 1) 0)) with
        | none => ∅
        | some (α, β, γ) =>
            let uOf : Fin k → F := fun i =>
              stage4DecodeSeed modLimbs ofCanonical fallbackOne true cA (pref.getD (ch.getD (i.val + 1) 0) default)
            let constTerm : F :=
              (∑ r : Fin k, if hr : j.val < r.val then
                let ab := uCoeff j r hr (ch.take (r.val + 2)) (pref.take (ch.getD (r.val + 1) 0))
                ab.1 * (uOf r * uOf r) + ab.2 * ((uOf r)⁻¹ * (uOf r)⁻¹)
               else 0) -
              (α * (uOf j * uOf j) + β * ((uOf j)⁻¹ * (uOf j)⁻¹) + γ)
            invLinearRoots (cCoeff j ch pref) constTerm
      have hCardTB : ∀ ch pref cA, (targetB ch pref cA).card ≤ 1 := fun ch pref cA => by
        dsimp only [targetB]
        cases coeff j (ch.take (j.val + 2)) (pref.take (ch.getD (j.val + 1) 0)) with
        | none => simp
        | some t => rcases t with ⟨α, β, γ⟩; exact card_invLinearRoots_le_one _ _
      have hExtB : ∀ ch pref c1 c2,
          (∀ s ∈ ancB ch pref, stage4SeedDecided modLimbs true c1 s = true) →
          (∀ q v, c1 q = some v → c2 q = some v) →
          targetB ch pref c2 = targetB ch pref c1 := by
        intro ch pref c1 c2 hdec hext
        have huEq : ∀ i : Fin k, j.val ≤ i.val →
            stage4DecodeSeed modLimbs ofCanonical fallbackOne true c2 (pref.getD (ch.getD (i.val + 1) 0) default) =
            stage4DecodeSeed modLimbs ofCanonical fallbackOne true c1 (pref.getD (ch.getD (i.val + 1) 0) default) := by
          intro i hi
          refine stage4DecodeSeed_eq_of_decided modLimbs ofCanonical fallbackOne true c1 c2 hext _ (hdec _ ?_)
          refine Finset.mem_image.mpr ⟨⟨i.val - j.val, by omega⟩, Finset.mem_univ _, ?_⟩
          congr 2; dsimp; omega
        dsimp only [targetB]
        cases coeff j (ch.take (j.val + 2)) (pref.take (ch.getD (j.val + 1) 0)) with
        | none => rfl
        | some t =>
            rcases t with ⟨α, β, γ⟩
            apply congrArg (invLinearRoots (cCoeff j ch pref))
            have hSumEq :
                (∑ r : Fin k, if hr : j.val < r.val then
                  let ab := uCoeff j r hr (ch.take (r.val + 2)) (pref.take (ch.getD (r.val + 1) 0))
                  ab.1 * (stage4DecodeSeed modLimbs ofCanonical fallbackOne true c2 (pref.getD (ch.getD (r.val + 1) 0) default) *
                          stage4DecodeSeed modLimbs ofCanonical fallbackOne true c2 (pref.getD (ch.getD (r.val + 1) 0) default)) +
                  ab.2 * ((stage4DecodeSeed modLimbs ofCanonical fallbackOne true c2 (pref.getD (ch.getD (r.val + 1) 0) default))⁻¹ *
                          (stage4DecodeSeed modLimbs ofCanonical fallbackOne true c2 (pref.getD (ch.getD (r.val + 1) 0) default))⁻¹)
                 else 0) =
                (∑ r : Fin k, if hr : j.val < r.val then
                  let ab := uCoeff j r hr (ch.take (r.val + 2)) (pref.take (ch.getD (r.val + 1) 0))
                  ab.1 * (stage4DecodeSeed modLimbs ofCanonical fallbackOne true c1 (pref.getD (ch.getD (r.val + 1) 0) default) *
                          stage4DecodeSeed modLimbs ofCanonical fallbackOne true c1 (pref.getD (ch.getD (r.val + 1) 0) default)) +
                  ab.2 * ((stage4DecodeSeed modLimbs ofCanonical fallbackOne true c1 (pref.getD (ch.getD (r.val + 1) 0) default))⁻¹ *
                          (stage4DecodeSeed modLimbs ofCanonical fallbackOne true c1 (pref.getD (ch.getD (r.val + 1) 0) default))⁻¹)
                 else 0) := by
              refine Finset.sum_congr rfl fun r _ => ?_
              split_ifs with hr
              · rw [huEq r (Nat.le_of_lt hr)]
              · rfl
            rw [hSumEq, huEq j le_rfl]
      exact sum_chain_threeCase_le modLimbs ofCanonical fallbackZero false
        H.hMod H.hof H.hBound H.h254 H.h3 H.hQ H.hQG H.hNmax cNum cDen cFP hcDen hSumDup hFPInt
        H.hUniqC (fun ch => ch.getLastD 0) (fun ch v => stage4OkC decode (ch.getLastD 0) ch v)
        (fun ch v hok => by
          dsimp only [stage4OkC, stage4SlotC] at hok ⊢
          cases hd : decode v with
          | none => simp [hd] at hok
          | some sp => simp only [hd, Bool.and_eq_true, beq_iff_eq] at hok; simp [hok.1.2, hok.1.1])
        H.hKeyC ancB (k - j.val) hCardAncB targetB 1 hCardTB hExtB _
        (by
          intro ω ch v hLen hlt hRun hok ⟨sp, α, β, γ, hd, hcf, hcNe0, hccNe, heq⟩
          obtain ⟨spT, hdT, _, _, _, _, _, _, _, hTraceU, hTraceC⟩ := H.hTrace ω v hLen hRun
          have hspEq : spT = sp := Option.some.inj (hdT.symm.trans hd)
          rcases hspEq with rfl
          dsimp only [stage4OkC] at hok
          simp only [hd, Bool.and_eq_true, beq_iff_eq] at hok
          have hChEq : spT.chainThroughC = ch := hok.2
          have hbEq : ch.getLastD 0 = spT.cSlot := hok.1.1.symm
          have hOrd := listStrictlyInc_slotsThroughC_imp_uSlots_lt spT hok.1.2
          obtain ⟨hcEq, hcDec, hcNotExp⟩ := hTraceC hok.1.2
          have hgetU : ∀ i : Fin k, ch.getD (i.val + 1) 0 = spT.uSlots i := fun i => by
            rw [← hChEq, List.getD_eq_getElem?_getD,
              List.getElem?_eq_getElem (by rw [chainThroughC_length]; omega),
              Option.getD_some, chainThroughC_getElem_u]
          have hTakeU : ∀ i : Fin k, (ω.take (ch.getLastD 0)).take (ch.getD (i.val + 1) 0) = ω.take (spT.uSlots i) :=
            fun i => by rw [hbEq, hgetU i, List.take_take, Nat.min_eq_left (Nat.le_of_lt (hOrd.2.2.1 i))]
          have hSeedU : ∀ i : Fin k, (ω.take (ch.getLastD 0)).getD (ch.getD (i.val + 1) 0) default =
              ω.getD (spT.uSlots i) default := fun i => by
            rw [hbEq, hgetU i, List.getD_eq_getElem?_getD, List.getElem?_take_of_lt (hOrd.2.2.1 i),
              List.getD_eq_getElem?_getD]
          refine ⟨?_, ?_, hbEq.symm ▸ hcDec, ?_⟩
          · rw [hbEq]; exact hcNotExp
          · intro s hs
            rcases Finset.mem_image.mp hs with ⟨t, _, rfl⟩
            let idx : Fin k := ⟨j.val + t.val, by omega⟩
            have hidx : j.val + t.val + 1 = idx.val + 1 := rfl
            rw [hidx, hSeedU idx]
            exact (hTraceU idx (hOrd.2.2.2.1 idx)).2.1
          · dsimp only [targetB]
            have hTakeChJ : ch.take (j.val + 2) = spT.chainThroughU j := by
              rw [← hChEq]; exact chainThroughC_take_u spT j
            rw [hTakeChJ, hTakeU j, hcf, hbEq, ← hcEq]
            have huDecEq : ∀ i : Fin k,
                stage4DecodeSeed modLimbs ofCanonical fallbackOne true
                  (detEval (fun _ d => d) default ω progDet ∅ (fun _ => none) #[]).2.1
                  ((ω.take spT.cSlot).getD (ch.getD (i.val + 1) 0) default) = spT.us i := fun i => by
              rw [← hbEq, hSeedU i]; exact (hTraceU i (hOrd.2.2.2.1 i)).1.symm
            have hSumEq :
                (∑ r : Fin k, if hr : j.val < r.val then
                  let ab := uCoeff j r hr (ch.take (r.val + 2)) ((ω.take spT.cSlot).take (ch.getD (r.val + 1) 0))
                  ab.1 * (stage4DecodeSeed modLimbs ofCanonical fallbackOne true
                    (detEval (fun _ d => d) default ω progDet ∅ (fun _ => none) #[]).2.1
                    ((ω.take spT.cSlot).getD (ch.getD (r.val + 1) 0) default) *
                    stage4DecodeSeed modLimbs ofCanonical fallbackOne true
                    (detEval (fun _ d => d) default ω progDet ∅ (fun _ => none) #[]).2.1
                    ((ω.take spT.cSlot).getD (ch.getD (r.val + 1) 0) default)) +
                  ab.2 * ((stage4DecodeSeed modLimbs ofCanonical fallbackOne true
                    (detEval (fun _ d => d) default ω progDet ∅ (fun _ => none) #[]).2.1
                    ((ω.take spT.cSlot).getD (ch.getD (r.val + 1) 0) default))⁻¹ *
                    (stage4DecodeSeed modLimbs ofCanonical fallbackOne true
                    (detEval (fun _ d => d) default ω progDet ∅ (fun _ => none) #[]).2.1
                    ((ω.take spT.cSlot).getD (ch.getD (r.val + 1) 0) default))⁻¹)
                 else 0) =
                (∑ r : Fin k, if hr : j.val < r.val then
                  let ab := uCoeff j r hr (spT.chainThroughU r) (ω.take (spT.uSlots r))
                  ab.1 * (spT.us r * spT.us r) + ab.2 * ((spT.us r)⁻¹ * (spT.us r)⁻¹)
                 else 0) := by
              refine Finset.sum_congr rfl fun r _ => ?_
              split_ifs with hr
              · have hTakeChR : ch.take (r.val + 2) = spT.chainThroughU r := by
                  rw [← hChEq]; exact chainThroughC_take_u spT r
                rw [← hbEq, hTakeU r, hbEq, huDecEq r, hTakeChR]
              · rfl
            rw [← hbEq]
            refine mem_invLinearRoots hccNe hcNe0 ?_
            rw [hbEq, hSumEq, huDecEq j, ← hbEq]
            linear_combination -heq)
    refine (Finset.sum_le_sum fun j _ => hEachB j).trans_eq ?_
    simp_rw [div_eq_mul_inv]
    rw [← Finset.sum_mul, ← Finset.sum_mul]
    congr 1; congr 1
    have hNatSum :
        (∑ j : Fin k, (3 * cNum * 1 + cNum * (1 + (k - j.val) + 1) + cDen * (cFP + 1))) =
        3 * cNum * k + cNum * (k * (k + 1) / 2 + 2 * k) + cDen * (cFP + 1) * k := by
      have hEachNat : ∀ j : Fin k,
          3 * cNum * 1 + cNum * (1 + (k - j.val) + 1) + cDen * (cFP + 1) =
          (3 * cNum + cNum * 2 + cDen * (cFP + 1)) + cNum * (k - j.val) := fun j => by ring
      simp_rw [hEachNat, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        smul_eq_mul, ← Finset.mul_sum, sum_sub_fin]
      ring
    calc (∑ j : Fin k, ((3 * cNum * 1 + cNum * (1 + (k - j.val) + 1) + cDen * (cFP + 1) : Nat) : ℝ≥0∞))
        = ((∑ j : Fin k, (3 * cNum * 1 + cNum * (1 + (k - j.val) + 1) + cDen * (cFP + 1)) : Nat) : ℝ≥0∞) := by
            push_cast; rfl
      _ = ((3 * cNum * k + cNum * (k * (k + 1) / 2 + 2 * k) + cDen * (cFP + 1) * k : Nat) : ℝ≥0∞) := by
            rw [hNatSum]
  · -- Case C: `∑ j, Pr[EC j]` via `sum_allU_pairs_threeCase_le` (`R = 4`).
    let ancC : Fin k → List Nat → List Digest32 → Finset Digest32 := fun j ch pref =>
      (Finset.range (min (ch.length - 2 - j.val) (k - 1 - j.val))).image fun t =>
        pref.getD (ch.getD (j.val + t + 1) 0) default
    have hCardAncC : ∀ j ch pref, (ancC j ch pref).card ≤ k - 1 - j.val := fun j ch pref =>
      (Finset.card_image_le).trans (by rw [Finset.card_range]; exact Nat.min_le_right _ _)
    let targetC : Fin k → List Nat → List Digest32 → Sha256ROSpec.QueryCache → Finset F := fun j ch pref cA =>
      if h : 2 ≤ ch.length ∧ ch.length - 2 < k ∧ j.val < ch.length - 2 then
        let r : Fin k := ⟨ch.length - 2, h.2.1⟩
        let hr : j.val < r.val := h.2.2
        match coeff j (ch.take (j.val + 2)) (pref.take (ch.getD (j.val + 1) 0)) with
        | none => ∅
        | some (α, β, γ) =>
            let ab := uCoeff j r hr ch pref
            if ab.1 ≠ 0 ∨ ab.2 ≠ 0 then
              let uOf : Fin k → F := fun i =>
                stage4DecodeSeed modLimbs ofCanonical fallbackOne true cA (pref.getD (ch.getD (i.val + 1) 0) default)
              let constTerm : F :=
                (∑ i : Fin k, if hi : j.val < i.val ∧ i.val < r.val then
                  let abi := uCoeff j i hi.1 (ch.take (i.val + 2)) (pref.take (ch.getD (i.val + 1) 0))
                  abi.1 * (uOf i * uOf i) + abi.2 * ((uOf i)⁻¹ * (uOf i)⁻¹)
                 else 0) -
                (α * (uOf j * uOf j) + β * ((uOf j)⁻¹ * (uOf j)⁻¹) + γ)
              laurentRoots ab.1 ab.2 constTerm
            else ∅
      else ∅
    have hCardTC : ∀ j ch pref cA, (targetC j ch pref cA).card ≤ 4 := fun j ch pref cA => by
      dsimp only [targetC]
      by_cases h : 2 ≤ ch.length ∧ ch.length - 2 < k ∧ j.val < ch.length - 2
      · rw [dite_eq_left h]
        cases coeff j (ch.take (j.val + 2)) (pref.take (ch.getD (j.val + 1) 0)) with
        | none => simp
        | some t =>
            rcases t with ⟨α, β, γ⟩
            dsimp only
            by_cases hnz : (uCoeff j ⟨ch.length - 2, h.2.1⟩ h.2.2 ch pref).1 ≠ 0 ∨
                (uCoeff j ⟨ch.length - 2, h.2.1⟩ h.2.2 ch pref).2 ≠ 0
            · rw [ite_eq_left hnz]
              exact card_laurentRoots_le_four _ _ _ (by tauto)
            · rw [ite_eq_right hnz]; simp
      · rw [dite_eq_right h]; simp
    have hExtC : ∀ j ch pref c1 c2,
        (∀ s ∈ ancC j ch pref, stage4SeedDecided modLimbs true c1 s = true) →
        (∀ q v, c1 q = some v → c2 q = some v) →
        targetC j ch pref c2 = targetC j ch pref c1 := by
      intro j ch pref c1 c2 hdec hext
      dsimp only [targetC]
      by_cases h : 2 ≤ ch.length ∧ ch.length - 2 < k ∧ j.val < ch.length - 2
      · rw [dite_eq_left h, dite_eq_left h]
        have hMinEq : min (ch.length - 2 - j.val) (k - 1 - j.val) = ch.length - 2 - j.val :=
          Nat.min_eq_left (by omega)
        have huEq : ∀ i : Fin k, j.val ≤ i.val → i.val < ch.length - 2 →
            stage4DecodeSeed modLimbs ofCanonical fallbackOne true c2 (pref.getD (ch.getD (i.val + 1) 0) default) =
            stage4DecodeSeed modLimbs ofCanonical fallbackOne true c1 (pref.getD (ch.getD (i.val + 1) 0) default) := by
          intro i hlo hhi
          refine stage4DecodeSeed_eq_of_decided modLimbs ofCanonical fallbackOne true c1 c2 hext _ (hdec _ ?_)
          refine Finset.mem_image.mpr ⟨i.val - j.val, Finset.mem_range.mpr (by rw [hMinEq]; omega), ?_⟩
          congr 2; omega
        cases coeff j (ch.take (j.val + 2)) (pref.take (ch.getD (j.val + 1) 0)) with
        | none => rfl
        | some t =>
            rcases t with ⟨α, β, γ⟩
            dsimp only
            by_cases hnz : (uCoeff j ⟨ch.length - 2, h.2.1⟩ h.2.2 ch pref).1 ≠ 0 ∨
                (uCoeff j ⟨ch.length - 2, h.2.1⟩ h.2.2 ch pref).2 ≠ 0
            · rw [ite_eq_left hnz, ite_eq_left hnz]
              apply congrArg (laurentRoots _ _)
              have hSumEq :
                  (∑ i : Fin k, if hi : j.val < i.val ∧ i.val < ch.length - 2 then
                    let abi := uCoeff j i hi.1 (ch.take (i.val + 2)) (pref.take (ch.getD (i.val + 1) 0))
                    abi.1 * (stage4DecodeSeed modLimbs ofCanonical fallbackOne true c2 (pref.getD (ch.getD (i.val + 1) 0) default) *
                             stage4DecodeSeed modLimbs ofCanonical fallbackOne true c2 (pref.getD (ch.getD (i.val + 1) 0) default)) +
                    abi.2 * ((stage4DecodeSeed modLimbs ofCanonical fallbackOne true c2 (pref.getD (ch.getD (i.val + 1) 0) default))⁻¹ *
                             (stage4DecodeSeed modLimbs ofCanonical fallbackOne true c2 (pref.getD (ch.getD (i.val + 1) 0) default))⁻¹)
                   else 0) =
                  (∑ i : Fin k, if hi : j.val < i.val ∧ i.val < ch.length - 2 then
                    let abi := uCoeff j i hi.1 (ch.take (i.val + 2)) (pref.take (ch.getD (i.val + 1) 0))
                    abi.1 * (stage4DecodeSeed modLimbs ofCanonical fallbackOne true c1 (pref.getD (ch.getD (i.val + 1) 0) default) *
                             stage4DecodeSeed modLimbs ofCanonical fallbackOne true c1 (pref.getD (ch.getD (i.val + 1) 0) default)) +
                    abi.2 * ((stage4DecodeSeed modLimbs ofCanonical fallbackOne true c1 (pref.getD (ch.getD (i.val + 1) 0) default))⁻¹ *
                             (stage4DecodeSeed modLimbs ofCanonical fallbackOne true c1 (pref.getD (ch.getD (i.val + 1) 0) default))⁻¹)
                   else 0) := by
                refine Finset.sum_congr rfl fun i _ => ?_
                split_ifs with hi
                · rw [huEq i (Nat.le_of_lt hi.1) hi.2]
                · rfl
              rw [hSumEq, huEq j le_rfl h.2.2]
            · rw [ite_eq_right hnz, ite_eq_right hnz]
      · rw [dite_eq_right h, dite_eq_right h]
    exact sum_allU_pairs_threeCase_le H cNum cEnd cDen cFP hcDen hRangeDup hEndDup hFPInt
      ancC hCardAncC targetC 4 hCardTC hExtC _
      (by
        intro ω j r ch v hLen hlt hRun hok ⟨hrGt, sp, α, β, γ, hd, hUndec, hcf, hnz, heq⟩
        obtain ⟨spT, hdT, _, _, husNe, _, _, _, _, hTraceU, _⟩ := H.hTrace ω v hLen hRun
        have hspEq : spT = sp := Option.some.inj (hdT.symm.trans hd)
        rcases hspEq with rfl
        dsimp only [stage4OkU] at hok
        simp only [hd, Bool.and_eq_true, beq_iff_eq] at hok
        have hChEq : spT.chainThroughU r = ch := hok.2
        have hCl : ch.length = r.val + 2 := by rw [← hChEq, chainThroughU_length]
        have hbEq : ch.getLastD 0 = spT.uSlots r := hok.1.1.symm
        have hOrd := listStrictlyInc_slotsThroughU_imp_lt spT r hok.1.2
        have hIncULe : ∀ i : Fin k, i.val ≤ r.val → listStrictlyInc (spT.slotsThroughU i) = true := fun i hi => by
          have hMapEq : (List.finRange (r.val + 1)).map (fun t => spT.uSlots ⟨t.val, by omega⟩) =
              (List.finRange (i.val + 1)).map (fun t => spT.uSlots ⟨t.val, by omega⟩) ++
              ((List.finRange (r.val + 1)).drop (i.val + 1)).map (fun t => spT.uSlots ⟨t.val, by omega⟩) := by
            apply List.ext_getElem
            · simp; omega
            · intro idx h1 h2
              by_cases hlt' : idx < i.val + 1
              · rw [List.getElem_append_left (by simp; omega)]; simp
              · rw [List.getElem_append_right (by simp; omega)]
                simp only [List.length_map, List.length_finRange, List.getElem_map, List.getElem_finRange, List.getElem_drop]
                exact congrArg spT.uSlots (Fin.ext (by simp; omega))
          have hSplit : spT.slotsThroughU r =
              spT.slotsThroughU i ++ ((List.finRange (r.val + 1)).drop (i.val + 1)).map (fun t => spT.uSlots ⟨t.val, by omega⟩) := by
            dsimp only [DecodedStage4.slotsThroughU]; rw [hMapEq, List.append_assoc]
          rw [hSplit] at hok
          exact listStrictlyInc_append_left _ _ hok.1.2
        have hgetU : ∀ i : Fin k, i.val ≤ r.val → ch.getD (i.val + 1) 0 = spT.uSlots i := fun i hi => by
          rw [← hChEq, List.getD_eq_getElem?_getD,
            List.getElem?_eq_getElem (by rw [chainThroughU_length]; omega),
            Option.getD_some, chainThroughU_getElem_succ spT r i.val hi]
        have hTakeU : ∀ i : Fin k, i.val < r.val →
            (ω.take (ch.getLastD 0)).take (ch.getD (i.val + 1) 0) = ω.take (spT.uSlots i) := fun i hi => by
          rw [hbEq, hgetU i (Nat.le_of_lt hi), List.take_take,
            Nat.min_eq_left (Nat.le_of_lt (hOrd.2 i r hi le_rfl))]
        have hSeedU : ∀ i : Fin k, i.val < r.val →
            (ω.take (ch.getLastD 0)).getD (ch.getD (i.val + 1) 0) default = ω.getD (spT.uSlots i) default := fun i hi => by
          rw [hbEq, hgetU i (Nat.le_of_lt hi), List.getD_eq_getElem?_getD,
            List.getElem?_take_of_lt (hOrd.2 i r hi le_rfl), List.getD_eq_getElem?_getD]
        obtain ⟨huEqR, huDecR, huNotExpR⟩ := hTraceU r hok.1.2
        refine ⟨hrGt, hCl, hUndec, ?_, ?_, hbEq.symm ▸ huDecR, ?_⟩
        · rw [hbEq]; exact huNotExpR
        · intro s hs
          rcases Finset.mem_image.mp hs with ⟨t, ht, rfl⟩
          have htLt : t < r.val - j.val := by
            have := Finset.mem_range.mp ht
            have hmin := Nat.min_le_left (ch.length - 2 - j.val) (k - 1 - j.val)
            omega
          let idx : Fin k := ⟨j.val + t, by omega⟩
          have hidxLt : idx.val < r.val := by dsimp only [idx]; omega
          have hidxEq : j.val + t + 1 = idx.val + 1 := rfl
          rw [hidxEq, hSeedU idx hidxLt]
          exact (hTraceU idx (hIncULe idx (Nat.le_of_lt hidxLt))).2.1
        · dsimp only [targetC]
          have hcond : 2 ≤ ch.length ∧ ch.length - 2 < k ∧ j.val < ch.length - 2 :=
            ⟨by omega, by omega, by omega⟩
          rw [dite_eq_left hcond]
          have hrFin : (⟨ch.length - 2, hcond.2.1⟩ : Fin k) = r := Fin.ext (by dsimp; omega)
          have huCoeffEq : uCoeff j ⟨ch.length - 2, hcond.2.1⟩ hcond.2.2 ch (ω.take (ch.getLastD 0)) =
              uCoeff j r hrGt ch (ω.take (ch.getLastD 0)) := by
            cases hrFin; rfl
          have hTakeChJ : ch.take (j.val + 2) = spT.chainThroughU j := by
            rw [← hChEq]; exact chainThroughU_take_u spT r j (Nat.le_of_lt hrGt)
          rw [hTakeChJ, hTakeU j hrGt, hcf]
          dsimp only
          rw [huCoeffEq, ite_eq_left hnz, hbEq, ← huEqR]
          have huDecEq : ∀ i : Fin k, i.val < r.val →
              stage4DecodeSeed modLimbs ofCanonical fallbackOne true
                (detEval (fun _ d => d) default ω progDet ∅ (fun _ => none) #[]).2.1
                ((ω.take (spT.uSlots r)).getD (ch.getD (i.val + 1) 0) default) = spT.us i := fun i hi => by
            rw [← hbEq, hSeedU i hi]; exact (hTraceU i (hIncULe i (Nat.le_of_lt hi))).1.symm
          have hSumEq :
              (∑ i : Fin k, if hi : j.val < i.val ∧ i.val < ch.length - 2 then
                let abi := uCoeff j i hi.1 (ch.take (i.val + 2)) ((ω.take (spT.uSlots r)).take (ch.getD (i.val + 1) 0))
                abi.1 * (stage4DecodeSeed modLimbs ofCanonical fallbackOne true
                  (detEval (fun _ d => d) default ω progDet ∅ (fun _ => none) #[]).2.1
                  ((ω.take (spT.uSlots r)).getD (ch.getD (i.val + 1) 0) default) *
                  stage4DecodeSeed modLimbs ofCanonical fallbackOne true
                  (detEval (fun _ d => d) default ω progDet ∅ (fun _ => none) #[]).2.1
                  ((ω.take (spT.uSlots r)).getD (ch.getD (i.val + 1) 0) default)) +
                abi.2 * ((stage4DecodeSeed modLimbs ofCanonical fallbackOne true
                  (detEval (fun _ d => d) default ω progDet ∅ (fun _ => none) #[]).2.1
                  ((ω.take (spT.uSlots r)).getD (ch.getD (i.val + 1) 0) default))⁻¹ *
                  (stage4DecodeSeed modLimbs ofCanonical fallbackOne true
                  (detEval (fun _ d => d) default ω progDet ∅ (fun _ => none) #[]).2.1
                  ((ω.take (spT.uSlots r)).getD (ch.getD (i.val + 1) 0) default))⁻¹)
               else 0) =
              (∑ i : Fin k, if hi : j.val < i.val ∧ i.val < r.val then
                let abi := uCoeff j i hi.1 (spT.chainThroughU i) (ω.take (spT.uSlots i))
                abi.1 * (spT.us i * spT.us i) + abi.2 * ((spT.us i)⁻¹ * (spT.us i)⁻¹)
               else 0) := by
            refine Finset.sum_congr rfl fun i _ => ?_
            have hiff : (j.val < i.val ∧ i.val < ch.length - 2) ↔ (j.val < i.val ∧ i.val < r.val) := by omega
            by_cases hi : j.val < i.val ∧ i.val < r.val
            · have hTakeChI : ch.take (i.val + 2) = spT.chainThroughU i := by
                rw [← hChEq]; exact chainThroughU_take_u spT r i (Nat.le_of_lt hi.2)
              rw [dite_eq_left (hiff.mpr hi), dite_eq_left hi, ← hbEq, hTakeU i hi.2, hbEq, huDecEq i hi.2, hTakeChI]
            · rw [dite_eq_right (fun h' => hi (hiff.mp h')), dite_eq_right hi]
          refine mem_laurentRoots (husNe r) ?_
          rw [hSumEq, huDecEq j hrGt, ← hbEq]
          exact heq)

/-- One telescoping level step for `stage4SolveU`: reduces `stage4SolveU decode B (rem + 1)`
failure probability to `stage4SolveU decode B rem` plus two `uSlots j` exhaustions and three
prefix-determined affine equations `E1(j), E2(j), E3(j)`. -/
lemma stage4SolveU_fail_level_step_le {F POut Full Proj : Type} [FieldModel F] [Fintype F] [DecidableEq F]
    {k Q N_max : Nat}
    {modLimbs : Limbs4} {ofCanonical : Limbs4 → F} {fallbackZero fallbackOne : F}
    {detProver : OracleComp Sha256ROSpec POut}
    {verif : POut → OracleComp Sha256ROSpec (Option (Full × Proj × List ByteArray))}
    {decode : Stage4View Proj → Option (DecodedStage4 F k)}
    (H : Stage4TraceHyp modLimbs ofCanonical fallbackZero fallbackOne detProver verif decode Q N_max)
    (cNum cDen : Nat) (hcDen : 0 < cDen)
    (hSumDup : letI : MeasurableSpace (List Digest32) := ⊤
      (∑ t ∈ Finset.range Q,
        ∫⁻ ω : List Digest32, (2 : ℝ≥0∞) ^ listDupCount (ω.take t) ∂𝒟[sampleList (Ans := Digest32) N_max]) +
      (∫⁻ ω : List Digest32, (2 : ℝ≥0∞) ^ listDupCount ω ∂𝒟[sampleList (Ans := Digest32) N_max]) ≤
        ((cNum : ℝ≥0∞) / (cDen : ℝ≥0∞)) * (Q + 1 : ℝ≥0∞))
    (B : Nat) (hB : FieldModel.modulus F - 1 ≤ B) (rem : Nat) (hrem : rem < k) :
    let j : Fin k := ⟨k - 1 - rem, by omega⟩
    ∃ (coeff2 coeff3 : List Nat → List Digest32 → Option (F × F × F)),
      (∀ ch pref α β γ, coeff2 ch pref = some (α, β, γ) → α ≠ 0 ∨ β ≠ 0) ∧
      (∀ ch pref α β γ, coeff3 ch pref = some (α, β, γ) → α ≠ 0 ∨ β ≠ 0) ∧
      letI : MeasurableSpace (List Digest32) := ⊤
      (∫⁻ ω : List Digest32,
        (match runView (detProver >>= verif) ω with
         | none => 0
         | some v0 =>
             match decode v0 with
             | none => 0
             | some sp0 =>
                 if listStrictlyInc sp0.slotsThroughC = true then
                   Pr{let x ← evalPureRew (detProver >>= verif) N_max (stage4SolveU decode B (rem + 1) v0)}[x.1 = none]
                 else 0)
        ∂𝒟[sampleList (Ans := Digest32) N_max]) ≤
      (∫⁻ ω : List Digest32,
        (match runView (detProver >>= verif) ω with
         | none => 0
         | some v0 =>
             match decode v0 with
             | none => 0
             | some sp0 =>
                 if listStrictlyInc sp0.slotsThroughC = true then
                   Pr{let x ← evalPureRew (detProver >>= verif) N_max (stage4SolveU decode B rem v0)}[x.1 = none]
                 else 0)
        ∂𝒟[sampleList (Ans := Digest32) N_max]) +
      ((6 * cNum : Nat) : ℝ≥0∞) * (Q + 1 : ℝ≥0∞) /
        (((3 * cDen : Nat) : ℝ≥0∞) * ((FieldModel.modulus F - 1 : Nat) : ℝ≥0∞)) +
      (∫⁻ ω : List Digest32,
        (match runView (detProver >>= verif) ω with
         | none => 0
         | some v0 =>
             match decode v0 with
             | none => 0
             | some sp0 =>
                 if stage4OkU decode j (sp0.uSlots j) (sp0.chainThroughU j) v0 = true ∧ sp0.uSlots j < N_max then
                   Pr{let x ← evalPureRew (detProver >>= verif) N_max (stage4SolveU decode B rem v0)}[
                     match x.1 with
                     | none => false
                     | some o => decide (1 * o.uL j + 0 * o.uR j + 0 = 0)]
                 else 0)
        ∂𝒟[sampleList (Ans := Digest32) N_max]) +
      (∫⁻ ω : List Digest32,
        (match runView (detProver >>= verif) ω with
         | none => 0
         | some v0 =>
             match decode v0 with
             | none => 0
             | some sp0 =>
                 if stage4OkU decode j (sp0.uSlots j) (sp0.chainThroughU j) v0 = true ∧ sp0.uSlots j < N_max then
                   match coeff2 (sp0.chainThroughU j) (ω.take (sp0.uSlots j)) with
                   | none => 0
                   | some (α, β, γ) =>
                       Pr{let x ← evalPureRew (detProver >>= verif) N_max (stage4SolveU decode B rem v0)}[
                         match x.1 with
                         | none => false
                         | some o => decide (α * o.uL j + β * o.uR j + γ = 0)]
                 else 0)
        ∂𝒟[sampleList (Ans := Digest32) N_max]) +
      (∫⁻ ω : List Digest32,
        (match runView (detProver >>= verif) ω with
         | none => 0
         | some v0 =>
             match decode v0 with
             | none => 0
             | some sp0 =>
                 if stage4OkU decode j (sp0.uSlots j) (sp0.chainThroughU j) v0 = true ∧ sp0.uSlots j < N_max then
                   match coeff3 (sp0.chainThroughU j) (ω.take (sp0.uSlots j)) with
                   | none => 0
                   | some (α, β, γ) =>
                       Pr{let x ← evalPureRew (detProver >>= verif) N_max (stage4SolveU decode B rem v0)}[
                         match x.1 with
                         | none => false
                         | some o => decide (α * o.uL j + β * o.uR j + γ = 0)]
                 else 0)
        ∂𝒟[sampleList (Ans := Digest32) N_max]) := by
  classical
  let : MeasurableSpace (List Digest32) := ⊤
  let : MeasurableSpace (Option (Stage4LinOut F k) × Nat) := ⊤
  let : MeasurableSpace (Option (F × F)) := ⊤
  let : MeasurableSpace (Option ((F × F) × (F × F))) := ⊤
  set progDet := detProver >>= verif
  let j : Fin k := ⟨k - 1 - rem, by omega⟩
  have hModPos : 0 < FieldModel.modulus F - 1 := by
    have : 2 ≤ 2 ^ 254 := by
      calc 2 = 2 ^ 1 := by norm_num
        _ ≤ 2 ^ 254 := Nat.pow_le_pow_right (by norm_num) (by omega)
    have := H.h254; omega
  have hBpos : 0 < B := lt_of_lt_of_le hModPos hB
  let keyOf : Stage4View Proj → List Nat := fun v =>
    match decode v with | some sp => sp.chainThroughU j | none => []
  let slotOfKey : List Nat → Nat := fun ch => ch.getLastD 0
  let okU : List Nat → Stage4View Proj → Bool := fun ch v => stage4OkU decode j (ch.getLastD 0) ch v
  have hOkKey : ∀ ch v, okU ch v = true → keyOf v = ch := fun ch v hok => by
    dsimp only [okU, stage4OkU, keyOf] at hok ⊢
    cases hd : decode v with
    | none => simp [hd] at hok
    | some sp => simp only [hd, Bool.and_eq_true, beq_iff_eq] at hok; exact hok.2
  have hOkSlot : ∀ ch v, okU ch v = true → stage4SlotU decode j v = some (slotOfKey ch) := fun ch v hok => by
    dsimp only [okU, stage4OkU, stage4SlotU, slotOfKey] at hok ⊢
    cases hd : decode v with
    | none => simp [hd] at hok
    | some sp => simp only [hd, Bool.and_eq_true, beq_iff_eq] at hok; simp [hok.1.2, hok.1.1]
  let cont : Stage4View Proj → OracleComp (unifSpec + InternalSeededRerunSpec Digest32 Proj) (Option (Stage4LinOut F k)) :=
    stage4SolveU decode B rem
  have hExhRaw := ack_firstSuccess_exhaust_key_le H.hQ H.hQG (H.hUniqU j) keyOf slotOfKey okU hOkSlot
    (fun pref => 2 ^ listDupCount pref) (H.hKeyU j)
    (fun ω b => Nat.pow_le_pow_right (by norm_num) (listDupCount_take_le ω b))
    ((cNum : ℝ≥0∞) / (cDen : ℝ≥0∞)) (by simpa only [Nat.cast_pow, Nat.cast_ofNat] using hSumDup) cont B hBpos
  have hcDenNe0 : (cDen : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr hcDen.ne'
  have hcDenTop : (cDen : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top _
  have hExhLe :
      (((cNum : ℝ≥0∞) / (cDen : ℝ≥0∞)) * (Q + 1 : ℝ≥0∞) / (B : ℝ≥0∞)) ≤
      ((3 * cNum : Nat) : ℝ≥0∞) * (Q + 1 : ℝ≥0∞) /
        (((3 * cDen : Nat) : ℝ≥0∞) * ((FieldModel.modulus F - 1 : Nat) : ℝ≥0∞)) := by
    calc _ ≤ ((cNum : ℝ≥0∞) / (cDen : ℝ≥0∞)) * (Q + 1 : ℝ≥0∞) / ((FieldModel.modulus F - 1 : Nat) : ℝ≥0∞) :=
            ENNReal.div_le_div_left (Nat.cast_le.mpr hB) _
      _ = ((cNum : ℝ≥0∞) * (Q + 1 : ℝ≥0∞)) / ((cDen : ℝ≥0∞) * ((FieldModel.modulus F - 1 : Nat) : ℝ≥0∞)) := by
            simp only [div_eq_mul_inv, ENNReal.mul_inv (Or.inl hcDenNe0) (Or.inl hcDenTop)]; ring
      _ = ((3 : ℝ≥0∞) * ((cNum : ℝ≥0∞) * (Q + 1 : ℝ≥0∞))) /
            ((3 : ℝ≥0∞) * ((cDen : ℝ≥0∞) * ((FieldModel.modulus F - 1 : Nat) : ℝ≥0∞))) :=
            (ENNReal.mul_div_mul_left _ _ (by norm_num) (by norm_num)).symm
      _ = _ := by push_cast; congr 1 <;> ring
  have hExh := hExhRaw.trans hExhLe
  -- `outerDist2` for `det01 = 0` (`x0 ≠ 0`).
  let outerDist2 : Stage4View Proj → ProbComp (Option (F × F)) := fun v0 => do
    let x0 ← evalPureRew progDet N_max (cont v0)
    match x0.1 with
    | none => pure none
    | some o0 => pure (some (o0.uL j, o0.uR j))
  have hOuter2Le : ∀ v0, okU (keyOf v0) v0 = true →
      Pr{let y ← outerDist2 v0}[y.isSome] ≤ Pr{let x ← evalPureRew progDet N_max (cont v0)}[x.1.isSome] := by
    intro v0 _
    dsimp only [outerDist2]
    rw [prEvent_bind_eq_lintegral_of_discrete, prEvent_eq_evalDist_of_discrete,
      ← MeasureTheory.lintegral_indicator_one MeasurableSet.of_discrete]
    refine MeasureTheory.lintegral_mono fun x0 => ?_
    cases hx : x0.1 with
    | none => simp [hx]
    | some o0 =>
        have hmem : x0 ∈ {x : Option (Stage4LinOut F k) × Nat | x.1.isSome = true} := by simp [hx]
        simp only [prEvent_pure, Option.isSome_some, ↓reduceIte]
        rw [Set.indicator_of_mem hmem, Pi.one_apply]
  let valid2 : List Nat → List Digest32 → F × F → Prop := fun _ _ p => p.1 ≠ 0
  let bad2 : List Nat → List Digest32 → F × F → Stage4LinOut F k → Bool := fun _ _ p o1 =>
    decide ((-p.2) * o1.uL j + p.1 * o1.uR j + 0 = 0)
  obtain ⟨xy2Star, hVal2, hSup2⟩ :=
    ack_firstSuccess_sup_key_le H.hQG keyOf slotOfKey okU hOkKey cont outerDist2 hOuter2Le valid2 bad2 B
  -- `outerDist3` for `det = 0` (`det01 ≠ 0`).
  let outerDist3 : Stage4View Proj → ProbComp (Option ((F × F) × (F × F))) := fun v0 => do
    let x0 ← evalPureRew progDet N_max (cont v0)
    match x0.1 with
    | none => pure none
    | some o0 =>
        let trial := stage4RerunAt (v0.2.2.take (slotOfKey (keyOf v0))) (okU (keyOf v0)) cont
        let y1 ← evalPureRew progDet N_max (firstSuccessRun trial B)
        match y1.1 with
        | none => pure none
        | some o1 =>
            if o0.uL j * o1.uR j - o1.uL j * o0.uR j == 0 then pure none
            else pure (some ((o0.uL j, o0.uR j), (o1.uL j, o1.uR j)))
  have hOuter3Le : ∀ v0, okU (keyOf v0) v0 = true →
      Pr{let y ← outerDist3 v0}[y.isSome] ≤ Pr{let x ← evalPureRew progDet N_max (cont v0)}[x.1.isSome] := by
    intro v0 _
    dsimp only [outerDist3]
    rw [prEvent_bind_eq_lintegral_of_discrete, prEvent_eq_evalDist_of_discrete,
      ← MeasureTheory.lintegral_indicator_one MeasurableSet.of_discrete]
    refine MeasureTheory.lintegral_mono fun x0 => ?_
    cases hx : x0.1 with
    | none => simp [hx]
    | some o0 =>
        have hmem : x0 ∈ {x : Option (Stage4LinOut F k) × Nat | x.1.isSome = true} := by simp [hx]
        rw [Set.indicator_of_mem hmem, Pi.one_apply]
        exact prEvent_le_one _
  let valid3 : List Nat → List Digest32 → (F × F) × (F × F) → Prop := fun _ _ q =>
    q.1.1 * q.2.2 - q.2.1 * q.1.2 ≠ 0
  let bad3 : List Nat → List Digest32 → (F × F) × (F × F) → Stage4LinOut F k → Bool := fun _ _ q o2 =>
    decide ((q.1.2 - q.2.2) * o2.uL j + (q.2.1 - q.1.1) * o2.uR j + (q.1.1 * q.2.2 - q.2.1 * q.1.2) = 0)
  obtain ⟨xy3Star, hVal3, hSup3⟩ :=
    ack_firstSuccess_sup_key_le H.hQG keyOf slotOfKey okU hOkKey cont outerDist3 hOuter3Le valid3 bad3 B
  let coeff2 : List Nat → List Digest32 → Option (F × F × F) := fun ch pref =>
    match xy2Star ch pref with
    | none => none
    | some p => some (-p.2, p.1, 0)
  let coeff3 : List Nat → List Digest32 → Option (F × F × F) := fun ch pref =>
    match xy3Star ch pref with
    | none => none
    | some q => some (q.1.2 - q.2.2, q.2.1 - q.1.1, q.1.1 * q.2.2 - q.2.1 * q.1.2)
  refine ⟨coeff2, coeff3, ?_, ?_, ?_⟩
  · intro ch pref α β γ hcf
    dsimp only [coeff2] at hcf
    cases hst : xy2Star ch pref with
    | none => simp [hst] at hcf
    | some p =>
        simp only [hst, Option.some.injEq, Prod.mk.injEq] at hcf
        rcases hcf with ⟨_, rfl, _⟩
        exact Or.inr (hVal2 ch pref p hst)
  · intro ch pref α β γ hcf
    dsimp only [coeff3] at hcf
    cases hst : xy3Star ch pref with
    | none => simp [hst] at hcf
    | some q =>
        simp only [hst, Option.some.injEq, Prod.mk.injEq] at hcf
        rcases hcf with ⟨rfl, rfl, _⟩
        have hdet := hVal3 ch pref q hst
        by_contra hboth
        push Not at hboth
        have hy : q.1.2 = q.2.2 := sub_eq_zero.mp hboth.1
        have hx : q.2.1 = q.1.1 := sub_eq_zero.mp hboth.2
        apply hdet
        rw [hy, hx]; ring
  · -- Pointwise decomposition of `stage4SolveU decode B (rem + 1) v0 = none`.
    have hPt : ∀ ω ∈ support (sampleList (Ans := Digest32) N_max),
        (match runView progDet ω with
         | none => 0
         | some v0 =>
             match decode v0 with
             | none => 0
             | some sp0 =>
                 if listStrictlyInc sp0.slotsThroughC = true then
                   Pr{let x ← evalPureRew progDet N_max (stage4SolveU decode B (rem + 1) v0)}[x.1 = none]
                 else 0) ≤
        (match runView progDet ω with
         | none => 0
         | some v0 =>
             match decode v0 with
             | none => 0
             | some sp0 =>
                 if listStrictlyInc sp0.slotsThroughC = true then
                   Pr{let x ← evalPureRew progDet N_max (stage4SolveU decode B rem v0)}[x.1 = none]
                 else 0) +
        (match runView progDet ω with
         | none => (0 : ℝ≥0∞)
         | some v0 =>
             if okU (keyOf v0) v0 = true ∧ slotOfKey (keyOf v0) < v0.2.2.length then
               Pr{let x ← evalPureRew progDet N_max (cont v0)}[x.1.isSome] *
                 Pr{let x ← (evalPureRew progDet N_max
                   (firstSuccessRun (stage4RerunAt (v0.2.2.take (slotOfKey (keyOf v0))) (okU (keyOf v0)) cont) B))}[¬ x.1.isSome]
             else 0) +
        (match runView progDet ω with
         | none => (0 : ℝ≥0∞)
         | some v0 =>
             if okU (keyOf v0) v0 = true ∧ slotOfKey (keyOf v0) < v0.2.2.length then
               Pr{let x ← evalPureRew progDet N_max (cont v0)}[x.1.isSome] *
                 Pr{let x ← (evalPureRew progDet N_max
                   (firstSuccessRun (stage4RerunAt (v0.2.2.take (slotOfKey (keyOf v0))) (okU (keyOf v0)) cont) B))}[¬ x.1.isSome]
             else 0) +
        (match runView progDet ω with
         | none => (0 : ℝ≥0∞)
         | some v0 =>
             match decode v0 with
             | none => 0
             | some sp0 =>
                 if stage4OkU decode j (sp0.uSlots j) (sp0.chainThroughU j) v0 = true ∧ sp0.uSlots j < N_max then
                   Pr{let x ← evalPureRew progDet N_max (stage4SolveU decode B rem v0)}[
                     match x.1 with
                     | none => false
                     | some o => decide (1 * o.uL j + 0 * o.uR j + 0 = 0)]
                 else 0) +
        (match runView progDet ω with
         | none => (0 : ℝ≥0∞)
         | some v0 =>
             if okU (keyOf v0) v0 = true ∧ slotOfKey (keyOf v0) < v0.2.2.length then
               ∫⁻ oy : Option (F × F),
                 (match oy with
                  | none => 0
                  | some y =>
                      if valid2 (keyOf v0) (v0.2.2.take (slotOfKey (keyOf v0))) y then
                        Pr{let x ← (evalPureRew progDet N_max
                          (firstSuccessRun (stage4RerunAt (v0.2.2.take (slotOfKey (keyOf v0))) (okU (keyOf v0)) cont) B))}[
                          (match x.1 with | some a => bad2 (keyOf v0) (v0.2.2.take (slotOfKey (keyOf v0))) y a | none => false) = true]
                      else 0)
                 ∂𝒟[outerDist2 v0]
             else 0) +
        (match runView progDet ω with
         | none => (0 : ℝ≥0∞)
         | some v0 =>
             if okU (keyOf v0) v0 = true ∧ slotOfKey (keyOf v0) < v0.2.2.length then
               ∫⁻ oy : Option ((F × F) × (F × F)),
                 (match oy with
                  | none => 0
                  | some y =>
                      if valid3 (keyOf v0) (v0.2.2.take (slotOfKey (keyOf v0))) y then
                        Pr{let x ← (evalPureRew progDet N_max
                          (firstSuccessRun (stage4RerunAt (v0.2.2.take (slotOfKey (keyOf v0))) (okU (keyOf v0)) cont) B))}[
                          (match x.1 with | some a => bad3 (keyOf v0) (v0.2.2.take (slotOfKey (keyOf v0))) y a | none => false) = true]
                      else 0)
                 ∂𝒟[outerDist3 v0]
             else 0) := by
      intro ω hω
      have hLen : ω.length = N_max := length_of_mem_support_sampleList N_max ω hω
      cases hRun : runView progDet ω with
      | none => simp
      | some v0 =>
          dsimp only
          obtain ⟨sp0, hd0, _, _, _, _, huLtV, _, _, _, _⟩ := H.hTrace ω v0 hLen hRun
          rw [hd0]; dsimp only
          by_cases hInc : listStrictlyInc sp0.slotsThroughC = true
          · rw [ite_eq_left hInc, ite_eq_left hInc]
            have hOrd := listStrictlyInc_slotsThroughC_imp_uSlots_lt sp0 hInc
            have hIncUj : listStrictlyInc (sp0.slotsThroughU j) = true := hOrd.2.2.2.1 j
            have hTakeAns := runView_ans_take_eq progDet H.hQG hLen hRun
            have hKeyV : keyOf v0 = sp0.chainThroughU j := by simp [keyOf, hd0]
            have hLastU : (sp0.chainThroughU j).getLastD 0 = sp0.uSlots j := sp0.chainThroughU_getLastD j
            have hSlotV : slotOfKey (keyOf v0) = sp0.uSlots j := by rw [hKeyV]; exact hLastU
            have hOk0 : okU (keyOf v0) v0 = true := by
              dsimp only [okU, stage4OkU]; rw [hKeyV, hLastU, hd0]; simp [hIncUj]
            have hGuard : okU (keyOf v0) v0 = true ∧ slotOfKey (keyOf v0) < v0.2.2.length :=
              ⟨hOk0, hSlotV.symm ▸ huLtV j⟩
            have hGuardN : stage4OkU decode j (sp0.uSlots j) (sp0.chainThroughU j) v0 = true ∧ sp0.uSlots j < N_max := by
              refine ⟨?_, lt_of_lt_of_le (huLtV j) hTakeAns.1⟩
              dsimp only [okU] at hOk0; rw [hKeyV, hLastU] at hOk0; exact hOk0
            simp only [hGuard, hGuardN, and_self, ↓reduceIte]
            have hOkEq : stage4OkU decode j (sp0.uSlots j) (sp0.chainThroughU j) = okU (keyOf v0) := by
              funext v'; dsimp only [okU]; rw [hKeyV, hLastU]
            set P0 := evalPureRew progDet N_max (cont v0)
            set trial := stage4RerunAt (v0.2.2.take (sp0.uSlots j)) (okU (keyOf v0)) cont
            set T := evalPureRew progDet N_max (firstSuccessRun trial B)
            have hLhsEq : evalPureRew progDet N_max (stage4SolveU decode B (rem + 1) v0) =
                (do
                  let x0 ← P0
                  match x0.1 with
                  | none =>
                      let r ← evalPureRew progDet N_max (pure none)
                      pure (r.1, x0.2 + r.2)
                  | some o0 =>
                      let r ← evalPureRew progDet N_max (do
                        match ← firstSuccessRun trial B with
                        | none => pure none
                        | some o1 =>
                            if o0.uL j * o1.uR j - o1.uL j * o0.uR j == 0 then pure none
                            else
                              match ← firstSuccessRun trial B with
                              | none => pure none
                              | some o2 =>
                                  let det12 := o1.uL j * o2.uR j - o2.uL j * o1.uR j
                                  let det20 := o2.uL j * o0.uR j - o0.uL j * o2.uR j
                                  let det01 := o0.uL j * o1.uR j - o1.uL j * o0.uR j
                                  if det12 + det20 + det01 == 0 then pure none
                                  else
                                    let invDet := (det12 + det20 + det01)⁻¹
                                    pure (some (stage4LinComb3Out (det12 * invDet) o0 (det20 * invDet) o1 (det01 * invDet) o2)))
                      pure (r.1, x0.2 + r.2)) := by
              dsimp only [stage4SolveU]
              rw [dite_eq_left hrem, hd0]
              have hNotBad : (!(decide (sp0.uSlots j < v0.2.2.length) && listStrictlyInc (sp0.slotsThroughU j))) = false := by
                simp [huLtV j, hIncUj]
              change evalPureRew progDet N_max
                (if (!(decide (sp0.uSlots j < v0.2.2.length) && listStrictlyInc (sp0.slotsThroughU j))) = true then pure none else _) = _
              rw [ite_eq_right (by simp [hNotBad]), evalPureRew_bind, hOkEq]
              have hBeq : ∀ x y : F,
                  @BEq.beq F (@instBEqOfDecidableEq F fun a b => PrimeField.decEq a b) x y = (x == y) := fun x y => by
                by_cases h : x = y <;> simp [BEq.beq, h]
              congr 1; funext ⟨a, n1⟩
              cases a with
              | none => rfl
              | some o0 =>
                  dsimp only [j, trial, cont]
                  congr 1; congr 1; congr 1; funext o1
                  cases o1 with
                  | none => rfl
                  | some o1 =>
                      dsimp only
                      rw [hBeq]
                      split_ifs
                      · rfl
                      · congr 1; funext o2
                        cases o2 with
                        | none => rfl
                        | some o2 => dsimp only; rw [hBeq]
            rw [hLhsEq, prEvent_bind_eq_lintegral_of_discrete]
            -- Express every RHS term as `∫⁻ x0, ... ∂𝒟[P0]`.
            have hR1 : Pr{let x ← P0}[x.1 = none] =
                ∫⁻ x0, (if x0.1 = none then (1 : ℝ≥0∞) else 0) ∂𝒟[P0] := by
              rw [prEvent_eq_evalDist_of_discrete, ← MeasureTheory.lintegral_indicator_one MeasurableSet.of_discrete]
              exact MeasureTheory.lintegral_congr fun x0 => by
                by_cases h : x0.1 = none <;> simp [Set.indicator, h]
            have hR2 : Pr{let x ← P0}[x.1.isSome] * Pr{let x ← T}[¬ x.1.isSome] =
                ∫⁻ x0, (if x0.1.isSome then Pr{let x ← T}[¬ x.1.isSome] else 0) ∂𝒟[P0] := by
              rw [prEvent_eq_evalDist_of_discrete, ← MeasureTheory.lintegral_indicator_one MeasurableSet.of_discrete,
                ← MeasureTheory.lintegral_mul_const _ Measurable.of_discrete]
              exact MeasureTheory.lintegral_congr fun x0 => by
                by_cases h : x0.1.isSome = true <;> simp [Set.indicator, h]
            have hR4 : Pr{let x ← P0}[match x.1 with | none => false | some o => decide (1 * o.uL j + 0 * o.uR j + 0 = 0)] =
                ∫⁻ x0, (match x0.1 with | none => 0 | some o0 => if o0.uL j = 0 then (1 : ℝ≥0∞) else 0) ∂𝒟[P0] := by
              rw [prEvent_eq_evalDist_of_discrete, ← MeasureTheory.lintegral_indicator_one MeasurableSet.of_discrete]
              refine MeasureTheory.lintegral_congr fun x0 => ?_
              cases hx : x0.1 with
              | none => simp [Set.indicator, hx]
              | some o0 =>
                  by_cases h0 : o0.uL j = 0
                  · simp [Set.indicator, hx, h0]
                  · simp [Set.indicator, hx, h0]
            have hR5 :
                (∫⁻ oy : Option (F × F),
                  (match oy with
                   | none => 0
                   | some y =>
                       if valid2 (keyOf v0) (v0.2.2.take (slotOfKey (keyOf v0))) y then
                         Pr{let x ← (evalPureRew progDet N_max
                           (firstSuccessRun (stage4RerunAt (v0.2.2.take (slotOfKey (keyOf v0))) (okU (keyOf v0)) cont) B))}[
                           (match x.1 with | some a => bad2 (keyOf v0) (v0.2.2.take (slotOfKey (keyOf v0))) y a | none => false) = true]
                       else 0)
                  ∂𝒟[outerDist2 v0]) =
                ∫⁻ x0, (match x0.1 with
                  | none => 0
                  | some o0 =>
                      if o0.uL j ≠ 0 then
                        Pr{let y1 ← T}[
                          (match y1.1 with
                           | some o1 => decide ((-o0.uR j) * o1.uL j + o0.uL j * o1.uR j + 0 = 0)
                           | none => false) = true]
                      else 0) ∂𝒟[P0] := by
              dsimp only [outerDist2]
              rw [lintegral_evalDist_bind_of_discrete _ _ Measurable.of_discrete]
              refine MeasureTheory.lintegral_congr fun x0 => ?_
              cases hx : x0.1 with
              | none => simp [evalDist_pure]
              | some o0 =>
                  simp only [evalDist_pure, MeasureTheory.lintegral_dirac' _ Measurable.of_discrete,
                    hSlotV, valid2, bad2]
                  rfl
            have hR6 :
                (∫⁻ oy : Option ((F × F) × (F × F)),
                  (match oy with
                   | none => 0
                   | some y =>
                       if valid3 (keyOf v0) (v0.2.2.take (slotOfKey (keyOf v0))) y then
                         Pr{let x ← (evalPureRew progDet N_max
                           (firstSuccessRun (stage4RerunAt (v0.2.2.take (slotOfKey (keyOf v0))) (okU (keyOf v0)) cont) B))}[
                           (match x.1 with | some a => bad3 (keyOf v0) (v0.2.2.take (slotOfKey (keyOf v0))) y a | none => false) = true]
                       else 0)
                  ∂𝒟[outerDist3 v0]) =
                ∫⁻ x0, (match x0.1 with
                  | none => 0
                  | some o0 =>
                      ∫⁻ y1, (match y1.1 with
                        | none => 0
                        | some o1 =>
                            if o0.uL j * o1.uR j - o1.uL j * o0.uR j ≠ 0 then
                              Pr{let y2 ← T}[
                                (match y2.1 with
                                 | some o2 => decide ((o0.uR j - o1.uR j) * o2.uL j + (o1.uL j - o0.uL j) * o2.uR j +
                                     (o0.uL j * o1.uR j - o1.uL j * o0.uR j) = 0)
                                 | none => false) = true]
                            else 0) ∂𝒟[T]) ∂𝒟[P0] := by
              dsimp only [outerDist3]
              rw [lintegral_evalDist_bind_of_discrete _ _ Measurable.of_discrete]
              refine MeasureTheory.lintegral_congr fun x0 => ?_
              cases hx : x0.1 with
              | none => simp [evalDist_pure]
              | some o0 =>
                  simp only [hSlotV]
                  rw [lintegral_evalDist_bind_of_discrete _ _ Measurable.of_discrete]
                  refine MeasureTheory.lintegral_congr fun y1 => ?_
                  cases hy1 : y1.1 with
                  | none => simp [evalDist_pure]
                  | some o1 =>
                      by_cases hdet01 : o0.uL j * o1.uR j - o1.uL j * o0.uR j = 0
                      · simp [hdet01, evalDist_pure]
                      · simp only [beq_iff_eq, hdet01, ↓reduceIte, evalDist_pure,
                          MeasureTheory.lintegral_dirac' _ Measurable.of_discrete, valid3, bad3, ne_eq, not_false_eq_true]
                        rfl
            have hTsl : evalPureRew progDet N_max
                (firstSuccessRun (stage4RerunAt (v0.2.2.take (slotOfKey (keyOf v0))) (okU (keyOf v0)) cont) B) = T := by
              rw [hSlotV]
            rw [hR5, hR6, hTsl]
            change _ ≤ Pr{let x ← P0}[x.1 = none] +
              Pr{let x ← P0}[x.1.isSome] * Pr{let x ← T}[¬ x.1.isSome] +
              Pr{let x ← P0}[x.1.isSome] * Pr{let x ← T}[¬ x.1.isSome] +
              Pr{let x ← P0}[match x.1 with | none => false | some o => decide (1 * o.uL j + 0 * o.uR j + 0 = 0)] + _ + _
            rw [hR1, hR2, hR4]
            rw [← MeasureTheory.lintegral_add_left Measurable.of_discrete,
              ← MeasureTheory.lintegral_add_left Measurable.of_discrete,
              ← MeasureTheory.lintegral_add_left Measurable.of_discrete,
              ← MeasureTheory.lintegral_add_left Measurable.of_discrete,
              ← MeasureTheory.lintegral_add_left Measurable.of_discrete]
            refine MeasureTheory.lintegral_mono fun ⟨a0, n0⟩ => ?_
            cases a0 with
            | none =>
                simp only [evalPureRew_pure, pure_bind, prEvent_pure, ↓reduceIte, Option.isSome_none,
                  Bool.false_eq_true, add_zero]
                exact le_rfl
            | some o0 =>
                simp only [Option.isSome_some, ↓reduceIte, reduceCtorEq, zero_add]
                rw [evalPureRew_bind, bind_assoc, prEvent_bind_eq_lintegral_of_discrete]
                have hT1 : Pr{let x ← T}[¬ x.1.isSome] =
                    ∫⁻ y1, (if y1.1 = none then (1 : ℝ≥0∞) else 0) ∂𝒟[T] := by
                  rw [prEvent_eq_evalDist_of_discrete, ← MeasureTheory.lintegral_indicator_one MeasurableSet.of_discrete]
                  refine MeasureTheory.lintegral_congr fun ⟨a1, m1⟩ => ?_
                  cases a1 <;> simp [Set.indicator]
                have hT2 : Pr{let x ← T}[¬ x.1.isSome] =
                    ∫⁻ _y1, Pr{let y2 ← T}[¬ y2.1.isSome] ∂𝒟[T] := by
                  rw [MeasureTheory.lintegral_const, MeasureTheory.measure_univ, mul_one]
                have hC4 : (if o0.uL j = 0 then (1 : ℝ≥0∞) else 0) =
                    ∫⁻ _y1, (if o0.uL j = 0 then (1 : ℝ≥0∞) else 0) ∂𝒟[T] := by
                  rw [MeasureTheory.lintegral_const, MeasureTheory.measure_univ, mul_one]
                have hC5 : (if o0.uL j ≠ 0 then
                    Pr{let y1 ← T}[
                      (match y1.1 with
                       | some o1 => decide ((-o0.uR j) * o1.uL j + o0.uL j * o1.uR j + 0 = 0)
                       | none => false) = true]
                    else 0) =
                    ∫⁻ y1, (if o0.uL j ≠ 0 then
                      match y1.1 with
                      | none => 0
                      | some o1 => if o0.uL j * o1.uR j - o1.uL j * o0.uR j = 0 then (1 : ℝ≥0∞) else 0
                      else 0) ∂𝒟[T] := by
                  by_cases h0 : o0.uL j = 0
                  · simp [h0]
                  · rw [ite_eq_left h0]
                    rw [prEvent_eq_evalDist_of_discrete, ← MeasureTheory.lintegral_indicator_one MeasurableSet.of_discrete]
                    refine MeasureTheory.lintegral_congr fun ⟨a1, m1⟩ => ?_
                    rw [ite_eq_left h0]
                    cases a1 with
                    | none => simp [Set.indicator]
                    | some o1 =>
                        have heq : ((-o0.uR j) * o1.uL j + o0.uL j * o1.uR j + 0 = 0) ↔
                            (o0.uL j * o1.uR j - o1.uL j * o0.uR j = 0) := by
                          constructor <;> intro h <;> linear_combination h
                        by_cases hdet : o0.uL j * o1.uR j - o1.uL j * o0.uR j = 0
                        · simp only [Set.indicator, Set.mem_ofPred_eq, decide_eq_true_eq, heq, hdet, ↓reduceIte, Pi.one_apply]
                        · simp only [Set.indicator, Set.mem_ofPred_eq, decide_eq_true_eq, heq, hdet, ↓reduceIte]
                conv_rhs => lhs; lhs; lhs; lhs; rw [hT1]
                rw [hT2, hC4, hC5]
                rw [← MeasureTheory.lintegral_add_left Measurable.of_discrete,
                  ← MeasureTheory.lintegral_add_left Measurable.of_discrete,
                  ← MeasureTheory.lintegral_add_left Measurable.of_discrete,
                  ← MeasureTheory.lintegral_add_left Measurable.of_discrete]
                refine MeasureTheory.lintegral_mono fun ⟨a1, m1⟩ => ?_
                cases a1 with
                | none =>
                    dsimp only
                    simp only [evalPureRew_pure, pure_bind, prEvent_pure, ↓reduceIte]
                    exact le_trans le_self_add (le_trans le_self_add (le_trans le_self_add le_self_add))
                | some o1 =>
                    dsimp only
                    simp only [reduceCtorEq, ↓reduceIte, zero_add]
                    by_cases hdet01 : o0.uL j * o1.uR j - o1.uL j * o0.uR j = 0
                    · simp only [beq_iff_eq, hdet01, ↓reduceIte, evalPureRew_pure, pure_bind, prEvent_pure]
                      by_cases h0 : o0.uL j = 0
                      · rw [ite_eq_left h0]
                        exact le_trans le_add_self (le_trans le_self_add le_self_add)
                      · rw [ite_eq_right h0, ite_eq_left h0]
                        exact le_trans le_add_self le_self_add
                    · simp only [beq_iff_eq, hdet01, ↓reduceIte, ne_eq, not_false_eq_true]
                      rw [evalPureRew_bind, bind_assoc, bind_assoc, prEvent_bind_eq_lintegral_of_discrete]
                      have hT2' : Pr{let y2 ← T}[¬ y2.1.isSome] =
                          ∫⁻ y2, (if y2.1 = none then (1 : ℝ≥0∞) else 0) ∂𝒟[T] := by
                        rw [prEvent_eq_evalDist_of_discrete, ← MeasureTheory.lintegral_indicator_one MeasurableSet.of_discrete]
                        refine MeasureTheory.lintegral_congr fun ⟨a2, m2⟩ => ?_
                        cases a2 <;> simp [Set.indicator]
                      have hD3' :
                          Pr{let y2 ← T}[
                            (match y2.1 with
                             | some o2 => decide ((o0.uR j - o1.uR j) * o2.uL j + (o1.uL j - o0.uL j) * o2.uR j +
                                 (o0.uL j * o1.uR j - o1.uL j * o0.uR j) = 0)
                             | none => false) = true] =
                          ∫⁻ y2, (match y2.1 with
                            | none => 0
                            | some o2 =>
                                if (o1.uL j * o2.uR j - o2.uL j * o1.uR j) +
                                    (o2.uL j * o0.uR j - o0.uL j * o2.uR j) +
                                    (o0.uL j * o1.uR j - o1.uL j * o0.uR j) = 0 then (1 : ℝ≥0∞) else 0) ∂𝒟[T] := by
                        rw [prEvent_eq_evalDist_of_discrete, ← MeasureTheory.lintegral_indicator_one MeasurableSet.of_discrete]
                        refine MeasureTheory.lintegral_congr fun ⟨a2, m2⟩ => ?_
                        cases a2 with
                        | none => simp [Set.indicator]
                        | some o2 =>
                            have heq :
                                ((o0.uR j - o1.uR j) * o2.uL j + (o1.uL j - o0.uL j) * o2.uR j +
                                    (o0.uL j * o1.uR j - o1.uL j * o0.uR j) = 0) ↔
                                ((o1.uL j * o2.uR j - o2.uL j * o1.uR j) +
                                    (o2.uL j * o0.uR j - o0.uL j * o2.uR j) +
                                    (o0.uL j * o1.uR j - o1.uL j * o0.uR j) = 0) := by
                              constructor <;> intro h <;> linear_combination h
                            by_cases hdet :
                                (o1.uL j * o2.uR j - o2.uL j * o1.uR j) +
                                (o2.uL j * o0.uR j - o0.uL j * o2.uR j) +
                                (o0.uL j * o1.uR j - o1.uL j * o0.uR j) = 0
                            · simp only [Set.indicator, Set.mem_ofPred_eq, decide_eq_true_eq, heq, hdet, ↓reduceIte, Pi.one_apply]
                            · simp only [Set.indicator, Set.mem_ofPred_eq, decide_eq_true_eq, heq, hdet, ↓reduceIte]
                      refine le_trans ?_ (add_le_add
                        (le_trans le_self_add (le_self_add)) le_rfl)
                      rw [hT2', hD3', ← MeasureTheory.lintegral_add_left Measurable.of_discrete]
                      refine MeasureTheory.lintegral_mono fun ⟨a2, m2⟩ => ?_
                      cases a2 with
                      | none =>
                          dsimp only
                          simp only [evalPureRew_pure, pure_bind, prEvent_pure, ↓reduceIte, add_zero]
                          exact le_rfl
                      | some o2 =>
                          dsimp only
                          simp only [reduceCtorEq, ↓reduceIte, zero_add]
                          by_cases hdet : (o1.uL j * o2.uR j - o2.uL j * o1.uR j) +
                              (o2.uL j * o0.uR j - o0.uL j * o2.uR j) +
                              (o0.uL j * o1.uR j - o1.uL j * o0.uR j) = 0
                          · simp only [hdet, ↓reduceIte, evalPureRew_pure, pure_bind, prEvent_pure]
                            exact le_rfl
                          · simp only [hdet, ↓reduceIte, evalPureRew_pure, pure_bind, prEvent_pure, reduceCtorEq]
                            exact bot_le
          · rw [ite_eq_right hInc]; exact bot_le
    dsimp only [progDet] at hExh hSup2 hSup3 hPt
    refine (MeasureTheory.lintegral_mono_ae
      (evalDist.ae_of_forall_mem_support _ _ MeasurableSet.of_discrete hPt)).trans ?_
    rw [MeasureTheory.lintegral_add_left Measurable.of_discrete,
      MeasureTheory.lintegral_add_left Measurable.of_discrete,
      MeasureTheory.lintegral_add_left Measurable.of_discrete,
      MeasureTheory.lintegral_add_left Measurable.of_discrete,
      MeasureTheory.lintegral_add_left Measurable.of_discrete]
    have hBridge2 :
        (∫⁻ ω : List Digest32,
          (match runView (detProver >>= verif) ω with
           | none => 0
           | some v0 =>
               if okU (keyOf v0) v0 = true ∧ slotOfKey (keyOf v0) < v0.2.2.length then
                 ∫⁻ oy : Option (F × F),
                   (match oy with
                    | none => 0
                    | some y =>
                        if valid2 (keyOf v0) (v0.2.2.take (slotOfKey (keyOf v0))) y then
                          Pr{let x ← (evalPureRew (detProver >>= verif) N_max
                            (firstSuccessRun (stage4RerunAt (v0.2.2.take (slotOfKey (keyOf v0))) (okU (keyOf v0)) cont) B))}[
                            (match x.1 with | some a => bad2 (keyOf v0) (v0.2.2.take (slotOfKey (keyOf v0))) y a | none => false) = true]
                        else 0)
                   ∂𝒟[outerDist2 v0]
               else 0)
          ∂𝒟[sampleList (Ans := Digest32) N_max]) ≤
        (∫⁻ ω : List Digest32,
          (match runView (detProver >>= verif) ω with
           | none => 0
           | some v0 =>
               match decode v0 with
               | none => 0
               | some sp0 =>
                   if stage4OkU decode j (sp0.uSlots j) (sp0.chainThroughU j) v0 = true ∧ sp0.uSlots j < N_max then
                     match coeff2 (sp0.chainThroughU j) (ω.take (sp0.uSlots j)) with
                     | none => 0
                     | some (α, β, γ) =>
                         Pr{let x ← evalPureRew (detProver >>= verif) N_max (stage4SolveU decode B rem v0)}[
                           match x.1 with
                           | none => false
                           | some o => decide (α * o.uL j + β * o.uR j + γ = 0)]
                   else 0)
          ∂𝒟[sampleList (Ans := Digest32) N_max]) := by
      refine le_trans (le_of_eq (MeasureTheory.lintegral_congr fun ω => by
        cases runView (detProver >>= verif) ω with
        | none => rfl
        | some v0 =>
            dsimp only; split_ifs
            · refine MeasureTheory.lintegral_congr fun oy => ?_
              cases oy with
              | none => rfl
              | some y =>
                  by_cases hv : valid2 (keyOf v0) (v0.2.2.take (slotOfKey (keyOf v0))) y
                  · simp only [hv, ↓reduceIte]
                    exact prEvent_congr_pred _ fun x => by cases x.1 <;> rfl
                  · simp only [hv, ↓reduceIte]
            · rfl)) (hSup2.trans (MeasureTheory.lintegral_mono fun ω => by
        cases runView (detProver >>= verif) ω with
        | none => exact le_rfl
        | some v0 =>
            dsimp only
            cases hd0 : decode v0 with
            | none =>
                have hNotOk : okU (keyOf v0) v0 = false := by simp [okU, stage4OkU, hd0]
                simp [hNotOk]
            | some sp0 =>
                dsimp only
                have hKeyV : keyOf v0 = sp0.chainThroughU j := by simp [keyOf, hd0]
                have hLastU : (sp0.chainThroughU j).getLastD 0 = sp0.uSlots j := sp0.chainThroughU_getLastD j
                have hSlotV : slotOfKey (keyOf v0) = sp0.uSlots j := by rw [hKeyV]; exact hLastU
                have hOkEq : okU (keyOf v0) v0 = stage4OkU decode j (sp0.uSlots j) (sp0.chainThroughU j) v0 := by
                  dsimp only [okU]; rw [hKeyV, hLastU]
                rw [hOkEq, hSlotV, hKeyV]
                split_ifs
                · dsimp only [coeff2]
                  cases xy2Star (sp0.chainThroughU j) (ω.take (sp0.uSlots j)) with
                  | none => exact le_rfl
                  | some p =>
                      refine le_of_eq (prEvent_congr_pred _ fun x => ?_)
                      cases x.1 <;> simp [bad2]
                · exact le_rfl))
    have hBridge3 :
        (∫⁻ ω : List Digest32,
          (match runView (detProver >>= verif) ω with
           | none => 0
           | some v0 =>
               if okU (keyOf v0) v0 = true ∧ slotOfKey (keyOf v0) < v0.2.2.length then
                 ∫⁻ oy : Option ((F × F) × (F × F)),
                   (match oy with
                    | none => 0
                    | some y =>
                        if valid3 (keyOf v0) (v0.2.2.take (slotOfKey (keyOf v0))) y then
                          Pr{let x ← (evalPureRew (detProver >>= verif) N_max
                            (firstSuccessRun (stage4RerunAt (v0.2.2.take (slotOfKey (keyOf v0))) (okU (keyOf v0)) cont) B))}[
                            (match x.1 with | some a => bad3 (keyOf v0) (v0.2.2.take (slotOfKey (keyOf v0))) y a | none => false) = true]
                        else 0)
                   ∂𝒟[outerDist3 v0]
               else 0)
          ∂𝒟[sampleList (Ans := Digest32) N_max]) ≤
        (∫⁻ ω : List Digest32,
          (match runView (detProver >>= verif) ω with
           | none => 0
           | some v0 =>
               match decode v0 with
               | none => 0
               | some sp0 =>
                   if stage4OkU decode j (sp0.uSlots j) (sp0.chainThroughU j) v0 = true ∧ sp0.uSlots j < N_max then
                     match coeff3 (sp0.chainThroughU j) (ω.take (sp0.uSlots j)) with
                     | none => 0
                     | some (α, β, γ) =>
                         Pr{let x ← evalPureRew (detProver >>= verif) N_max (stage4SolveU decode B rem v0)}[
                           match x.1 with
                           | none => false
                           | some o => decide (α * o.uL j + β * o.uR j + γ = 0)]
                   else 0)
          ∂𝒟[sampleList (Ans := Digest32) N_max]) := by
      refine le_trans (le_of_eq (MeasureTheory.lintegral_congr fun ω => by
        cases runView (detProver >>= verif) ω with
        | none => rfl
        | some v0 =>
            dsimp only; split_ifs
            · refine MeasureTheory.lintegral_congr fun oy => ?_
              cases oy with
              | none => rfl
              | some y =>
                  by_cases hv : valid3 (keyOf v0) (v0.2.2.take (slotOfKey (keyOf v0))) y
                  · simp only [hv, ↓reduceIte]
                    exact prEvent_congr_pred _ fun x => by cases x.1 <;> rfl
                  · simp only [hv, ↓reduceIte]
            · rfl)) (hSup3.trans (MeasureTheory.lintegral_mono fun ω => by
        cases runView (detProver >>= verif) ω with
        | none => exact le_rfl
        | some v0 =>
            dsimp only
            cases hd0 : decode v0 with
            | none =>
                have hNotOk : okU (keyOf v0) v0 = false := by simp [okU, stage4OkU, hd0]
                simp [hNotOk]
            | some sp0 =>
                dsimp only
                have hKeyV : keyOf v0 = sp0.chainThroughU j := by simp [keyOf, hd0]
                have hLastU : (sp0.chainThroughU j).getLastD 0 = sp0.uSlots j := sp0.chainThroughU_getLastD j
                have hSlotV : slotOfKey (keyOf v0) = sp0.uSlots j := by rw [hKeyV]; exact hLastU
                have hOkEq : okU (keyOf v0) v0 = stage4OkU decode j (sp0.uSlots j) (sp0.chainThroughU j) v0 := by
                  dsimp only [okU]; rw [hKeyV, hLastU]
                rw [hOkEq, hSlotV, hKeyV]
                split_ifs
                · dsimp only [coeff3]
                  cases xy3Star (sp0.chainThroughU j) (ω.take (sp0.uSlots j)) with
                  | none => exact le_rfl
                  | some q =>
                      refine le_of_eq (prEvent_congr_pred _ fun x => ?_)
                      cases x.1 <;> simp [bad3]
                · exact le_rfl))
    have hExh2 :
        ((3 * cNum : Nat) : ℝ≥0∞) * (Q + 1 : ℝ≥0∞) /
          (((3 * cDen : Nat) : ℝ≥0∞) * ((FieldModel.modulus F - 1 : Nat) : ℝ≥0∞)) +
        ((3 * cNum : Nat) : ℝ≥0∞) * (Q + 1 : ℝ≥0∞) /
          (((3 * cDen : Nat) : ℝ≥0∞) * ((FieldModel.modulus F - 1 : Nat) : ℝ≥0∞)) =
        ((6 * cNum : Nat) : ℝ≥0∞) * (Q + 1 : ℝ≥0∞) /
          (((3 * cDen : Nat) : ℝ≥0∞) * ((FieldModel.modulus F - 1 : Nat) : ℝ≥0∞)) := by
      rw [← ENNReal.add_div, ← add_mul]; congr 1; push_cast; ring
    refine (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add le_rfl hExh) hExh) le_rfl) hBridge2) hBridge3).trans_eq ?_
    rw [← hExh2]; ring

/-- Parameterized sharp `stage4SolveU` failure bound with common denominator
`(3 * cDen) * (nMod - 1)`. Shared by both `stage4SolveU_fail_le` and `stage4SolveW_fail_le`. -/
lemma stage4SolveU_fail_sharp_le {F POut Full Proj : Type} [FieldModel F] [Fintype F] [DecidableEq F]
    {k Q N_max : Nat}
    {modLimbs : Limbs4} {ofCanonical : Limbs4 → F} {fallbackZero fallbackOne : F}
    {detProver : OracleComp Sha256ROSpec POut}
    {verif : POut → OracleComp Sha256ROSpec (Option (Full × Proj × List ByteArray))}
    {decode : Stage4View Proj → Option (DecodedStage4 F k)}
    (H : Stage4TraceHyp modLimbs ofCanonical fallbackZero fallbackOne detProver verif decode Q N_max)
    (cNum cEnd cDen cFP : Nat) (hcDen : 0 < cDen)
    (hSumDup : letI : MeasurableSpace (List Digest32) := ⊤
      (∑ t ∈ Finset.range Q,
        ∫⁻ ω : List Digest32, (2 : ℝ≥0∞) ^ listDupCount (ω.take t) ∂𝒟[sampleList (Ans := Digest32) N_max]) +
      (∫⁻ ω : List Digest32, (2 : ℝ≥0∞) ^ listDupCount ω ∂𝒟[sampleList (Ans := Digest32) N_max]) ≤
        ((cNum : ℝ≥0∞) / (cDen : ℝ≥0∞)) * (Q + 1 : ℝ≥0∞))
    (hRangeDup : letI : MeasurableSpace (List Digest32) := ⊤
      (∑ t ∈ Finset.range Q,
        ∫⁻ ω : List Digest32, (2 : ℝ≥0∞) ^ listDupCount (ω.take t) ∂𝒟[sampleList (Ans := Digest32) N_max]) ≤
        ((cNum : ℝ≥0∞) / (cDen : ℝ≥0∞)) * (Q : ℝ≥0∞))
    (hEndDup : letI : MeasurableSpace (List Digest32) := ⊤
      (∫⁻ ω : List Digest32, (2 : ℝ≥0∞) ^ listDupCount ω ∂𝒟[sampleList (Ans := Digest32) N_max]) ≤
        (cEnd : ℝ≥0∞) / (cDen : ℝ≥0∞))
    (hFPInt : letI : MeasurableSpace (List Digest32) := ⊤
      (∫⁻ ω : List Digest32, (2 : ℝ≥0∞) ^ listDupCount ω * (fieldPairs modLimbs ofCanonical ω : ℝ≥0∞)
        ∂𝒟[sampleList (Ans := Digest32) N_max]) ≤ (cFP : ℝ≥0∞))
    (B : Nat) (hB : FieldModel.modulus F - 1 ≤ B) :
    letI : MeasurableSpace (List Digest32) := ⊤
    (∫⁻ ω : List Digest32,
      (match runView (detProver >>= verif) ω with
       | none => 0
       | some v0 =>
           match decode v0 with
           | none => 0
           | some sp0 =>
               if listStrictlyInc sp0.slotsThroughC = true then
                 Pr{let x ← evalPureRew (detProver >>= verif) N_max (stage4SolveU decode B k v0)}[x.1 = none]
               else 0)
      ∂𝒟[sampleList (Ans := Digest32) N_max]) ≤
    (((12 * cNum + cDen * (cFP + 1) + 6 * cNum * k +
        3 * (5 * cNum * k + cNum * (k * (k + 1) / 2) + cDen * (cFP + 1) * k)) * (Q + 1) +
      2 * ((17 * cNum + cDen * (cFP + 1)) * Q + (17 * cEnd + cDen * (cFP + 1)) * k) +
      3 * ((17 * cNum * (k - 1) + cNum * (k * (k - 1) / 2) + cDen * (cFP + 1) * (k - 1)) * Q +
           (17 * cEnd + cEnd * k + cDen * (cFP + 1)) * min (k * (k - 1) / 2) (k * Q)) : Nat) : ℝ≥0∞) /
      (((3 * cDen : Nat) : ℝ≥0∞) * ((FieldModel.modulus F - 1 : Nat) : ℝ≥0∞)) := by
  classical
  let : MeasurableSpace (List Digest32) := ⊤
  set progDet := detProver >>= verif
  have hStep := fun (j : Fin k) =>
    stage4SolveU_fail_level_step_le H cNum cDen hcDen hSumDup B hB (k - 1 - j.val) (by omega)
  let coeff1 : Fin k → List Nat → List Digest32 → Option (F × F × F) := fun _ _ _ => some (1, 0, 0)
  let coeff2 : Fin k → List Nat → List Digest32 → Option (F × F × F) := fun j => (hStep j).choose
  let coeff3 : Fin k → List Nat → List Digest32 → Option (F × F × F) := fun j => (hStep j).choose_spec.choose
  have hNT2 : ∀ j ch pref α β γ, coeff2 j ch pref = some (α, β, γ) → α ≠ 0 ∨ β ≠ 0 :=
    fun j => (hStep j).choose_spec.choose_spec.1
  have hNT3 : ∀ j ch pref α β γ, coeff3 j ch pref = some (α, β, γ) → α ≠ 0 ∨ β ≠ 0 :=
    fun j => (hStep j).choose_spec.choose_spec.2.1
  have hStepBound : ∀ j : Fin k, _ := fun j => (hStep j).choose_spec.choose_spec.2.2
  -- Helper term for level `j : Fin k`.
  let levelErr : Fin k → ℝ≥0∞ := fun j =>
    ((6 * cNum : Nat) : ℝ≥0∞) * (Q + 1 : ℝ≥0∞) /
      (((3 * cDen : Nat) : ℝ≥0∞) * ((FieldModel.modulus F - 1 : Nat) : ℝ≥0∞)) +
    (∫⁻ ω : List Digest32,
      (match runView progDet ω with
       | none => 0
       | some v0 =>
           match decode v0 with
           | none => 0
           | some sp0 =>
               if stage4OkU decode j (sp0.uSlots j) (sp0.chainThroughU j) v0 = true ∧ sp0.uSlots j < N_max then
                 match coeff1 j (sp0.chainThroughU j) (ω.take (sp0.uSlots j)) with
                 | none => 0
                 | some (α, β, γ) =>
                     Pr{let x ← evalPureRew progDet N_max (stage4SolveU decode B (k - 1 - j.val) v0)}[
                       match x.1 with
                       | none => false
                       | some o => decide (α * o.uL j + β * o.uR j + γ = 0)]
               else 0)
      ∂𝒟[sampleList (Ans := Digest32) N_max]) +
    (∫⁻ ω : List Digest32,
      (match runView progDet ω with
       | none => 0
       | some v0 =>
           match decode v0 with
           | none => 0
           | some sp0 =>
               if stage4OkU decode j (sp0.uSlots j) (sp0.chainThroughU j) v0 = true ∧ sp0.uSlots j < N_max then
                 match coeff2 j (sp0.chainThroughU j) (ω.take (sp0.uSlots j)) with
                 | none => 0
                 | some (α, β, γ) =>
                     Pr{let x ← evalPureRew progDet N_max (stage4SolveU decode B (k - 1 - j.val) v0)}[
                       match x.1 with
                       | none => false
                       | some o => decide (α * o.uL j + β * o.uR j + γ = 0)]
               else 0)
      ∂𝒟[sampleList (Ans := Digest32) N_max]) +
    (∫⁻ ω : List Digest32,
      (match runView progDet ω with
       | none => 0
       | some v0 =>
           match decode v0 with
           | none => 0
           | some sp0 =>
               if stage4OkU decode j (sp0.uSlots j) (sp0.chainThroughU j) v0 = true ∧ sp0.uSlots j < N_max then
                 match coeff3 j (sp0.chainThroughU j) (ω.take (sp0.uSlots j)) with
                 | none => 0
                 | some (α, β, γ) =>
                     Pr{let x ← evalPureRew progDet N_max (stage4SolveU decode B (k - 1 - j.val) v0)}[
                       match x.1 with
                       | none => false
                       | some o => decide (α * o.uL j + β * o.uR j + γ = 0)]
               else 0)
      ∂𝒟[sampleList (Ans := Digest32) N_max])
  -- Telescope induction `rem = 0 .. k`.
  have hTele : ∀ rem : Nat, rem ≤ k →
      (∫⁻ ω : List Digest32,
        (match runView progDet ω with
         | none => 0
         | some v0 =>
             match decode v0 with
             | none => 0
             | some sp0 =>
                 if listStrictlyInc sp0.slotsThroughC = true then
                   Pr{let x ← evalPureRew progDet N_max (stage4SolveU decode B rem v0)}[x.1 = none]
                 else 0)
        ∂𝒟[sampleList (Ans := Digest32) N_max]) ≤
      (∫⁻ ω : List Digest32,
        (match runView progDet ω with
         | none => 0
         | some v0 =>
             match decode v0 with
             | none => 0
             | some sp0 =>
                 if listStrictlyInc sp0.slotsThroughC = true then
                   Pr{let x ← evalPureRew progDet N_max (stage4SolveC decode B v0)}[x.1 = none]
                 else 0)
        ∂𝒟[sampleList (Ans := Digest32) N_max]) +
      ∑ t ∈ Finset.range rem, if ht : t < k then levelErr ⟨k - 1 - t, by omega⟩ else 0 := by
    intro rem
    induction rem with
    | zero => intro _; simp [stage4SolveU]
    | succ rem' ih =>
        intro hle
        have hremLt : rem' < k := by omega
        let j : Fin k := ⟨k - 1 - rem', by omega⟩
        have hremEq : k - 1 - j.val = rem' := by dsimp only [j]; omega
        have hjEq : (⟨k - 1 - (k - 1 - j.val), by omega⟩ : Fin k) = j := Fin.ext (by dsimp only [j]; omega)
        have hSt := hStepBound j
        have hSt' :
            (∫⁻ ω : List Digest32,
              (match runView progDet ω with
               | none => 0
               | some v0 =>
                   match decode v0 with
                   | none => 0
                   | some sp0 =>
                       if listStrictlyInc sp0.slotsThroughC = true then
                         Pr{let x ← evalPureRew progDet N_max (stage4SolveU decode B (rem' + 1) v0)}[x.1 = none]
                       else 0)
              ∂𝒟[sampleList (Ans := Digest32) N_max]) ≤
            (∫⁻ ω : List Digest32,
              (match runView progDet ω with
               | none => 0
               | some v0 =>
                   match decode v0 with
                   | none => 0
                   | some sp0 =>
                       if listStrictlyInc sp0.slotsThroughC = true then
                         Pr{let x ← evalPureRew progDet N_max (stage4SolveU decode B rem' v0)}[x.1 = none]
                       else 0)
              ∂𝒟[sampleList (Ans := Digest32) N_max]) + levelErr j := by
          have hLhsEq :
              (∫⁻ ω : List Digest32,
                (match runView progDet ω with
                 | none => 0
                 | some v0 =>
                     match decode v0 with
                     | none => 0
                     | some sp0 =>
                         if listStrictlyInc sp0.slotsThroughC = true then
                           Pr{let x ← evalPureRew progDet N_max (stage4SolveU decode B (rem' + 1) v0)}[x.1 = none]
                         else 0)
                ∂𝒟[sampleList (Ans := Digest32) N_max]) =
              (∫⁻ ω : List Digest32,
                (match runView progDet ω with
                 | none => 0
                 | some v0 =>
                     match decode v0 with
                     | none => 0
                     | some sp0 =>
                         if listStrictlyInc sp0.slotsThroughC = true then
                           Pr{let x ← evalPureRew progDet N_max (stage4SolveU decode B (k - 1 - j.val + 1) v0)}[x.1 = none]
                         else 0)
                ∂𝒟[sampleList (Ans := Digest32) N_max]) := by rw [hremEq]
          rw [hLhsEq]
          refine hSt.trans_eq ?_
          dsimp only [levelErr, coeff1]
          simp only [hjEq]
          rw [add_assoc, add_assoc, add_assoc]
          congr 1
          · rw [hremEq]
          · ring
        refine hSt'.trans ?_
        rw [Finset.sum_range_succ, dite_eq_left hremLt]
        calc _ ≤ ((∫⁻ ω : List Digest32,
                  (match runView progDet ω with
                   | none => 0
                   | some v0 =>
                       match decode v0 with
                       | none => 0
                       | some sp0 =>
                           if listStrictlyInc sp0.slotsThroughC = true then
                             Pr{let x ← evalPureRew progDet N_max (stage4SolveC decode B v0)}[x.1 = none]
                           else 0)
                  ∂𝒟[sampleList (Ans := Digest32) N_max]) +
                ∑ t ∈ Finset.range rem', if ht : t < k then levelErr ⟨k - 1 - t, by omega⟩ else 0) +
                levelErr j := add_le_add (ih (by omega)) le_rfl
          _ = _ := by rw [add_assoc]
  have hSumReindex :
      (∑ t ∈ Finset.range k, if ht : t < k then levelErr ⟨k - 1 - t, by omega⟩ else 0) =
      ∑ j : Fin k, levelErr j := by
    rw [← Fin.sum_univ_eq_sum_range (fun t => if ht : t < k then levelErr ⟨k - 1 - t, by omega⟩ else 0)]
    have hEq : (∑ t : Fin k, if ht : t.val < k then levelErr ⟨k - 1 - t.val, by omega⟩ else 0) =
        ∑ t : Fin k, levelErr ⟨k - 1 - t.val, by omega⟩ :=
      Finset.sum_congr rfl fun t _ => dite_eq_left t.isLt
    rw [hEq]
    refine Finset.sum_bij (fun (t : Fin k) _ => (⟨k - 1 - t.val, by omega⟩ : Fin k))
      (fun _ _ => Finset.mem_univ _)
      (fun t1 _ t2 _ h => Fin.ext (by
        have := congrArg Fin.val h; dsimp only at this; have := t1.isLt; have := t2.isLt; omega))
      (fun j _ => ⟨⟨k - 1 - j.val, by omega⟩, Finset.mem_univ _, Fin.ext (by dsimp only; have := j.isLt; omega)⟩)
      (fun _ _ => rfl)
  have hBase := stage4SolveC_fail_sharp_le H cNum cDen cFP hcDen hSumDup hFPInt B hB
  have hFam1 := stage4SolveU_familyEq_bound_le H cNum cEnd cDen cFP hcDen hSumDup hRangeDup hEndDup hFPInt
    B coeff1 (fun _ _ _ _ _ _ h => by simp [coeff1] at h; rcases h with ⟨rfl, _, _⟩; exact Or.inl one_ne_zero)
    true (fun _ _ _ _ _ _ _ h u hu => by
      simp [coeff1] at h; rcases h with ⟨rfl, rfl, rfl⟩
      simp only [one_mul, zero_mul, add_zero]
      exact mul_ne_zero hu hu)
  have hFam2 := stage4SolveU_familyEq_bound_le H cNum cEnd cDen cFP hcDen hSumDup hRangeDup hEndDup hFPInt
    B coeff2 hNT2 false (fun h => by cases h)
  have hFam3 := stage4SolveU_familyEq_bound_le H cNum cEnd cDen cFP hcDen hSumDup hRangeDup hEndDup hFPInt
    B coeff3 hNT3 false (fun h => by cases h)
  refine (hTele k le_rfl).trans ?_
  rw [hSumReindex]
  dsimp only [levelErr]
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  refine (add_le_add hBase (add_le_add (add_le_add (add_le_add le_rfl hFam1) hFam2) hFam3)).trans_eq ?_
  simp only [↓reduceIte, Bool.false_eq_true, zero_add]
  rw [← mul_div_assoc]
  simp_rw [← ENNReal.add_div]
  congr 1; push_cast; ring

end Stage4ErrAux

/-- Stage-4 `u`-rounds failure-probability bound under `Stage4TraceHyp` (zero `forbHit` loss). -/
theorem stage4SolveU_fail_le {F POut Full Proj : Type} [FieldModel F] [Fintype F] [DecidableEq F]
    {k Q N_max : Nat}
    {modLimbs : Limbs4} {ofCanonical : Limbs4 → F} {fallbackZero fallbackOne : F}
    {detProver : OracleComp Sha256ROSpec POut}
    {verif : POut → OracleComp Sha256ROSpec (Option (Full × Proj × List ByteArray))}
    {decode : Stage4View Proj → Option (DecodedStage4 F k)}
    (H : Stage4TraceHyp modLimbs ofCanonical fallbackZero fallbackOne detProver verif decode Q N_max)
    (B : Nat) (hB : FieldModel.modulus F - 1 ≤ B) :
    letI : MeasurableSpace (List Digest32) := ⊤
    (∫⁻ ω : List Digest32,
      (match runView (detProver >>= verif) ω with
       | none => 0
       | some v0 =>
           match decode v0 with
           | none => 0
           | some sp0 =>
               if listStrictlyInc sp0.slotsThroughC = true then
                 Pr{let x ← evalPureRew (detProver >>= verif) N_max (stage4SolveU decode B k v0)}[x.1 = none]
               else 0)
      ∂𝒟[sampleList (Ans := Digest32) N_max]) ≤
    ((2 * k * (40 + k) + 6 * k + 120 : Nat) : ℝ≥0∞) * (Q + 1 : ℝ≥0∞) /
      ((FieldModel.modulus F - 1 : Nat) : ℝ≥0∞) := by
  have hk1 : 1 ≤ k := H.hk1
  have hk62 : k ≤ 62 := H.hk62
  have hEven1 : 2 ∣ k * (k + 1) := by
    rcases Nat.even_or_odd k with ⟨t, ht⟩ | ⟨t, ht⟩
    · exact ⟨t * (k + 1), by rw [ht]; ring⟩
    · exact ⟨k * (t + 1), by rw [ht]; ring⟩
  have hEven2 : 2 ∣ k * (k - 1) := by
    rcases Nat.even_or_odd k with ⟨t, ht⟩ | ⟨t, ht⟩
    · exact ⟨t * (k - 1), by rw [ht]; ring⟩
    · exact ⟨k * t, by have hsub : k - 1 = 2 * t := (by omega); rw [hsub]; ring⟩
  by_cases hSmall : N_max ≤ 13 * 2 ^ 121
  · -- Branch 1: `N_max ≤ 13 * 2^121` (`cNum = cEnd = 11, cDen = 10, cFP = 1`).
    have hSharp := Stage4ErrAux.stage4SolveU_fail_sharp_le H 11 11 10 1 (by norm_num)
      (by simpa using Stage4ErrAux.sum_lintegral_two_pow_listDupCount_le_11_10 H.hQle hSmall)
      (by simpa using Stage4ErrAux.sum_lintegral_two_pow_listDupCount_range_le_11_10 H.hQle hSmall)
      (by simpa using Stage4ErrAux.lintegral_two_pow_listDupCount_le_11_10 hSmall)
      (by
        simpa using Stage4ErrAux.lintegral_two_pow_listDupCount_mul_fieldPairs_le_one
          modLimbs ofCanonical H.hMod H.hof H.hBound hSmall)
      B hB
    refine hSharp.trans ?_
    have hNumNat :
        ((12 * 11 + 10 * (1 + 1) + 6 * 11 * k +
          3 * (5 * 11 * k + 11 * (k * (k + 1) / 2) + 10 * (1 + 1) * k)) * (Q + 1) +
        2 * ((17 * 11 + 10 * (1 + 1)) * Q + (17 * 11 + 10 * (1 + 1)) * k) +
        3 * ((17 * 11 * (k - 1) + 11 * (k * (k - 1) / 2) + 10 * (1 + 1) * (k - 1)) * Q +
             (17 * 11 + 11 * k + 10 * (1 + 1)) * min (k * (k - 1) / 2) (k * Q))) ≤
        (3 * 10) * (2 * k * (40 + k) + 6 * k + 120) * (Q + 1) := by
      have hMinLe : min (k * (k - 1) / 2) (k * Q) ≤ k * Q := Nat.min_le_right _ _
      have h2Div1 : 2 * (k * (k + 1) / 2) = k * (k + 1) := Nat.mul_div_cancel' hEven1
      have h2Div2 : 2 * (k * (k - 1) / 2) = k * (k - 1) := Nat.mul_div_cancel' hEven2
      have h2Le :
          2 * ((12 * 11 + 10 * (1 + 1) + 6 * 11 * k +
            3 * (5 * 11 * k + 11 * (k * (k + 1) / 2) + 10 * (1 + 1) * k)) * (Q + 1) +
          2 * ((17 * 11 + 10 * (1 + 1)) * Q + (17 * 11 + 10 * (1 + 1)) * k) +
          3 * ((17 * 11 * (k - 1) + 11 * (k * (k - 1) / 2) + 10 * (1 + 1) * (k - 1)) * Q +
               (17 * 11 + 11 * k + 10 * (1 + 1)) * (k * Q))) ≤
          2 * ((3 * 10) * (2 * k * (40 + k) + 6 * k + 120) * (Q + 1)) := by
        have hQcoeff : 132 * k * k + 3066 * k + 1132 ≤ 120 * k * k + 5160 * k + 7200 := by nlinarith
        have hCcoeff : 33 * k * k + 1443 * k + 304 ≤ 120 * k * k + 5160 * k + 7200 := by nlinarith
        have hLhsLe :
            2 * ((12 * 11 + 10 * (1 + 1) + 6 * 11 * k +
              3 * (5 * 11 * k + 11 * (k * (k + 1) / 2) + 10 * (1 + 1) * k)) * (Q + 1) +
            2 * ((17 * 11 + 10 * (1 + 1)) * Q + (17 * 11 + 10 * (1 + 1)) * k) +
            3 * ((17 * 11 * (k - 1) + 11 * (k * (k - 1) / 2) + 10 * (1 + 1) * (k - 1)) * Q +
                 (17 * 11 + 11 * k + 10 * (1 + 1)) * (k * Q))) ≤
            (132 * k * k + 3066 * k + 1132) * Q + (33 * k * k + 1443 * k + 304) := by
          zify [hk1] at h2Div1 h2Div2 ⊢
          nlinarith
        calc _ ≤ (132 * k * k + 3066 * k + 1132) * Q + (33 * k * k + 1443 * k + 304) := hLhsLe
          _ ≤ (120 * k * k + 5160 * k + 7200) * Q + (120 * k * k + 5160 * k + 7200) := by nlinarith
          _ = 2 * ((3 * 10) * (2 * k * (40 + k) + 6 * k + 120) * (Q + 1)) := by ring
      have hStepMin :
          ((12 * 11 + 10 * (1 + 1) + 6 * 11 * k +
            3 * (5 * 11 * k + 11 * (k * (k + 1) / 2) + 10 * (1 + 1) * k)) * (Q + 1) +
          2 * ((17 * 11 + 10 * (1 + 1)) * Q + (17 * 11 + 10 * (1 + 1)) * k) +
          3 * ((17 * 11 * (k - 1) + 11 * (k * (k - 1) / 2) + 10 * (1 + 1) * (k - 1)) * Q +
               (17 * 11 + 11 * k + 10 * (1 + 1)) * min (k * (k - 1) / 2) (k * Q))) ≤
          ((12 * 11 + 10 * (1 + 1) + 6 * 11 * k +
            3 * (5 * 11 * k + 11 * (k * (k + 1) / 2) + 10 * (1 + 1) * k)) * (Q + 1) +
          2 * ((17 * 11 + 10 * (1 + 1)) * Q + (17 * 11 + 10 * (1 + 1)) * k) +
          3 * ((17 * 11 * (k - 1) + 11 * (k * (k - 1) / 2) + 10 * (1 + 1) * (k - 1)) * Q +
               (17 * 11 + 11 * k + 10 * (1 + 1)) * (k * Q))) := by gcongr
      omega
    calc _ ≤ (((3 * 10) * (2 * k * (40 + k) + 6 * k + 120) * (Q + 1) : Nat) : ℝ≥0∞) /
              (((3 * 10 : Nat) : ℝ≥0∞) * ((FieldModel.modulus F - 1 : Nat) : ℝ≥0∞)) :=
            ENNReal.div_le_div_right (by exact_mod_cast hNumNat) _
      _ = (((3 * 10 : Nat) : ℝ≥0∞) * (((2 * k * (40 + k) + 6 * k + 120 : Nat) : ℝ≥0∞) * (Q + 1 : ℝ≥0∞))) /
            (((3 * 10 : Nat) : ℝ≥0∞) * ((FieldModel.modulus F - 1 : Nat) : ℝ≥0∞)) := by
            push_cast; congr 1; ring
      _ = ((2 * k * (40 + k) + 6 * k + 120 : Nat) : ℝ≥0∞) * (Q + 1 : ℝ≥0∞) /
            ((FieldModel.modulus F - 1 : Nat) : ℝ≥0∞) :=
            ENNReal.mul_div_mul_left _ _ (by norm_num) (by norm_num)
  · -- Branch 2: `13 * 2^121 < N_max` (`Q ≥ 12 * 2^121` by `H.hGap`; `cNum = 2, cEnd = 3, cDen = 1, cFP = 13`).
    have hQbig : 12 * 2 ^ 121 ≤ Q := by have := H.hGap; omega
    have hSharp := Stage4ErrAux.stage4SolveU_fail_sharp_le H 2 3 1 13 (by norm_num)
      (by
        simpa only [Nat.cast_ofNat, Nat.cast_one, div_one] using
          sum_lintegral_two_pow_listDupCount_le_two H.hQle H.hNmax H.hGap)
      (by
        simpa only [Nat.cast_ofNat, Nat.cast_one, div_one] using
          Stage4ErrAux.sum_lintegral_two_pow_listDupCount_range_le_two_mul H.hQle H.hNmax H.hGap)
      (by
        simpa only [Nat.cast_ofNat, Nat.cast_one, div_one] using
          lintegral_two_pow_listDupCount_le_three H.hNmax)
      (by
        simpa using Stage4ErrAux.lintegral_two_pow_listDupCount_mul_fieldPairs_le
          modLimbs ofCanonical H.hMod H.hof H.hBound H.hNmax)
      B hB
    refine hSharp.trans ?_
    have hNumNat :
        ((12 * 2 + 1 * (13 + 1) + 6 * 2 * k +
          3 * (5 * 2 * k + 2 * (k * (k + 1) / 2) + 1 * (13 + 1) * k)) * (Q + 1) +
        2 * ((17 * 2 + 1 * (13 + 1)) * Q + (17 * 3 + 1 * (13 + 1)) * k) +
        3 * ((17 * 2 * (k - 1) + 2 * (k * (k - 1) / 2) + 1 * (13 + 1) * (k - 1)) * Q +
             (17 * 3 + 3 * k + 1 * (13 + 1)) * min (k * (k - 1) / 2) (k * Q))) ≤
        (3 * 1) * (2 * k * (40 + k) + 6 * k + 120) * (Q + 1) := by
      have hMinLe : min (k * (k - 1) / 2) (k * Q) ≤ k * (k - 1) / 2 := Nat.min_le_left _ _
      have h2Div1 : 2 * (k * (k + 1) / 2) = k * (k + 1) := Nat.mul_div_cancel' hEven1
      have h2Div2 : 2 * (k * (k - 1) / 2) = k * (k - 1) := Nat.mul_div_cancel' hEven2
      have hQgt : 10000000 ≤ Q := by
        have : 10000000 ≤ 12 * 2 ^ 121 := by norm_num
        omega
      have hStepMin :
          ((12 * 2 + 1 * (13 + 1) + 6 * 2 * k +
            3 * (5 * 2 * k + 2 * (k * (k + 1) / 2) + 1 * (13 + 1) * k)) * (Q + 1) +
          2 * ((17 * 2 + 1 * (13 + 1)) * Q + (17 * 3 + 1 * (13 + 1)) * k) +
          3 * ((17 * 2 * (k - 1) + 2 * (k * (k - 1) / 2) + 1 * (13 + 1) * (k - 1)) * Q +
               (17 * 3 + 3 * k + 1 * (13 + 1)) * min (k * (k - 1) / 2) (k * Q))) ≤
          ((12 * 2 + 1 * (13 + 1) + 6 * 2 * k +
            3 * (5 * 2 * k + 2 * (k * (k + 1) / 2) + 1 * (13 + 1) * k)) * (Q + 1) +
          2 * ((17 * 2 + 1 * (13 + 1)) * Q + (17 * 3 + 1 * (13 + 1)) * k) +
          3 * ((17 * 2 * (k - 1) + 2 * (k * (k - 1) / 2) + 1 * (13 + 1) * (k - 1)) * Q +
               (17 * 3 + 3 * k + 1 * (13 + 1)) * (k * (k - 1) / 2))) := by gcongr
      have h2Le :
          2 * ((12 * 2 + 1 * (13 + 1) + 6 * 2 * k +
            3 * (5 * 2 * k + 2 * (k * (k + 1) / 2) + 1 * (13 + 1) * k)) * (Q + 1) +
          2 * ((17 * 2 + 1 * (13 + 1)) * Q + (17 * 3 + 1 * (13 + 1)) * k) +
          3 * ((17 * 2 * (k - 1) + 2 * (k * (k - 1) / 2) + 1 * (13 + 1) * (k - 1)) * Q +
               (17 * 3 + 3 * k + 1 * (13 + 1)) * (k * (k - 1) / 2))) ≤
          2 * ((3 * 1) * (2 * k * (40 + k) + 6 * k + 120) * (Q + 1)) := by
        have hVerifSmall : 3 * (65 + 3 * k) * (k * (k - 1)) + (6 * k * k + 434 * k + 76) ≤ 5000000 := by
          have hk2 : k * (k - 1) ≤ 62 * 62 := Nat.mul_le_mul hk62 (by omega)
          have h1 : 65 + 3 * k ≤ 251 := by omega
          have h2 : 3 * (65 + 3 * k) * (k * (k - 1)) ≤ 3 * 251 * (62 * 62) := by
            have := Nat.mul_le_mul (Nat.mul_le_mul_left 3 h1) hk2; exact this
          nlinarith
        zify [hk1] at h2Div1 h2Div2 hVerifSmall hQgt ⊢
        nlinarith
      omega
    calc _ ≤ (((3 * 1) * (2 * k * (40 + k) + 6 * k + 120) * (Q + 1) : Nat) : ℝ≥0∞) /
              (((3 * 1 : Nat) : ℝ≥0∞) * ((FieldModel.modulus F - 1 : Nat) : ℝ≥0∞)) :=
            ENNReal.div_le_div_right (by exact_mod_cast hNumNat) _
      _ = (((3 * 1 : Nat) : ℝ≥0∞) * (((2 * k * (40 + k) + 6 * k + 120 : Nat) : ℝ≥0∞) * (Q + 1 : ℝ≥0∞))) /
            (((3 * 1 : Nat) : ℝ≥0∞) * ((FieldModel.modulus F - 1 : Nat) : ℝ≥0∞)) := by
            push_cast; congr 1; ring
      _ = ((2 * k * (40 + k) + 6 * k + 120 : Nat) : ℝ≥0∞) * (Q + 1 : ℝ≥0∞) /
            ((FieldModel.modulus F - 1 : Nat) : ℝ≥0∞) :=
            ENNReal.mul_div_mul_left _ _ (by norm_num) (by norm_num)

namespace Stage4ErrAux

/-! ### Section 5C: Sharp `stage4SolveW`, `stage4SolveAlpha`, & `stage4DoubleCheck` Failure Bounds -/

lemma array_eq_of_getD_eq {F : Type} [FieldModel F] {n : Nat} (a b : Array F)
    (ha : a.size = n) (hb : b.size = n)
    (hget : ∀ i : Fin n, a.getD i.val 0 = b.getD i.val 0) : a = b := by
  apply Array.ext
  · rw [ha, hb]
  · intro i hi1 hi2
    have h := hget ⟨i, by omega⟩
    simpa [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem hi1,
      Array.getElem?_eq_getElem hi2] using h

/-- Parameterized extra failure bound of `stage4SolveW` over `stage4SolveU`, with common denominator
`(3 * cDen) * (nMod - 1)`. -/
lemma stage4SolveW_extra_sharp_le {F POut Full Proj : Type} [FieldModel F] [Fintype F] [DecidableEq F]
    {k Q N_max : Nat}
    {modLimbs : Limbs4} {ofCanonical : Limbs4 → F} {fallbackZero fallbackOne : F}
    {detProver : OracleComp Sha256ROSpec POut}
    {verif : POut → OracleComp Sha256ROSpec (Option (Full × Proj × List ByteArray))}
    {decode : Stage4View Proj → Option (DecodedStage4 F k)}
    (H : Stage4TraceHyp modLimbs ofCanonical fallbackZero fallbackOne detProver verif decode Q N_max)
    (cNum cEnd cDen cFP : Nat) (hcDen : 0 < cDen)
    (hSumDup : letI : MeasurableSpace (List Digest32) := ⊤
      (∑ t ∈ Finset.range Q,
        ∫⁻ ω : List Digest32, (2 : ℝ≥0∞) ^ listDupCount (ω.take t) ∂𝒟[sampleList (Ans := Digest32) N_max]) +
      (∫⁻ ω : List Digest32, (2 : ℝ≥0∞) ^ listDupCount ω ∂𝒟[sampleList (Ans := Digest32) N_max]) ≤
        ((cNum : ℝ≥0∞) / (cDen : ℝ≥0∞)) * (Q + 1 : ℝ≥0∞))
    (hRangeDup : letI : MeasurableSpace (List Digest32) := ⊤
      (∑ t ∈ Finset.range Q,
        ∫⁻ ω : List Digest32, (2 : ℝ≥0∞) ^ listDupCount (ω.take t) ∂𝒟[sampleList (Ans := Digest32) N_max]) ≤
        ((cNum : ℝ≥0∞) / (cDen : ℝ≥0∞)) * (Q : ℝ≥0∞))
    (hEndDup : letI : MeasurableSpace (List Digest32) := ⊤
      (∫⁻ ω : List Digest32, (2 : ℝ≥0∞) ^ listDupCount ω ∂𝒟[sampleList (Ans := Digest32) N_max]) ≤
        (cEnd : ℝ≥0∞) / (cDen : ℝ≥0∞))
    (hFPInt : letI : MeasurableSpace (List Digest32) := ⊤
      (∫⁻ ω : List Digest32, (2 : ℝ≥0∞) ^ listDupCount ω * (fieldPairs modLimbs ofCanonical ω : ℝ≥0∞)
        ∂𝒟[sampleList (Ans := Digest32) N_max]) ≤ (cFP : ℝ≥0∞))
    (B : Nat) (hB : FieldModel.modulus F - 1 ≤ B) :
    letI : MeasurableSpace (List Digest32) := ⊤
    (∫⁻ ω : List Digest32,
      (match runView (detProver >>= verif) ω with
       | none => 0
       | some v0 =>
           match decode v0 with
           | none => 0
           | some sp0 =>
               if listStrictlyInc sp0.slotsThroughC = true then
                 Pr{let x ← evalPureRew (detProver >>= verif) N_max (stage4SolveW decode B v0)}[x.1 = none]
               else 0)
      ∂𝒟[sampleList (Ans := Digest32) N_max]) ≤
    (∫⁻ ω : List Digest32,
      (match runView (detProver >>= verif) ω with
       | none => 0
       | some v0 =>
           match decode v0 with
           | none => 0
           | some sp0 =>
               if listStrictlyInc sp0.slotsThroughC = true then
                 Pr{let x ← evalPureRew (detProver >>= verif) N_max (stage4SolveU decode B k v0)}[x.1 = none]
               else 0)
      ∂𝒟[sampleList (Ans := Digest32) N_max]) +
    (((3 * cDen + 9 * cDen + (6 * cNum + cNum * k + cDen * (cFP + 1))) * (Q + 1) +
      (17 * cNum + cNum * k + cDen * (cFP + 1)) * Q +
      (17 * cEnd + cEnd * k + cDen * (cFP + 1)) * k : Nat) : ℝ≥0∞) /
      (((3 * cDen : Nat) : ℝ≥0∞) * ((FieldModel.modulus F - 1 : Nat) : ℝ≥0∞)) := by
  classical
  let : MeasurableSpace (List Digest32) := ⊤
  let : MeasurableSpace (Option (Stage4LinOut F k) × Nat) := ⊤
  let : MeasurableSpace (Option (Array F × F × F × F)) := ⊤
  set progDet := detProver >>= verif
  have hk1 : 1 ≤ k := H.hk1
  have hModPos : 0 < FieldModel.modulus F - 1 := by
    have : 2 ≤ 2 ^ 254 := by
      calc 2 = 2 ^ 1 := by norm_num
        _ ≤ 2 ^ 254 := Nat.pow_le_pow_right (by norm_num) (by omega)
    have := H.h254; omega
  have hBpos : 0 < B := lt_of_lt_of_le hModPos hB
  have hcDenNe0 : (cDen : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr hcDen.ne'
  have hcDenTop : (cDen : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top _
  let slotW : Stage4View Proj → Nat := fun v =>
    match decode v with | some sp => sp.wSlot | none => 0
  let okW : Nat → Stage4View Proj → Bool := fun b v => stage4OkW decode b v
  have hOkW : ∀ b v, okW b v = true → slotW v = b := fun b v hok => by
    dsimp only [okW, stage4OkW, slotW] at hok ⊢
    cases hd : decode v with
    | none => simp [hd] at hok
    | some sp => simp only [hd, Bool.and_eq_true, beq_iff_eq] at hok; exact hok.1
  have hOkWOpt : ∀ b v, okW b v = true → stage4SlotW decode v = some b := fun b v hok => by
    dsimp only [okW, stage4OkW, stage4SlotW] at hok ⊢
    cases hd : decode v with
    | none => simp [hd] at hok
    | some sp => simp only [hd, Bool.and_eq_true, beq_iff_eq] at hok; simp [hok.2, hok.1]
  let cont : Stage4View Proj → OracleComp (unifSpec + InternalSeededRerunSpec Digest32 Proj) (Option (Stage4LinOut F k)) :=
    stage4SolveU decode B k
  -- Exhaustion bound at `wSlot` (`≤ (3 * cDen) * (Q + 1) / ((3 * cDen) * (nMod - 1))`).
  have hExhRaw := ack_firstSuccess_exhaust_le H.hQ H.hQG H.hUniqW slotW okW hOkWOpt cont B hBpos
  have hExhLe :
      ((Q + 1 : ℝ≥0∞) / (B : ℝ≥0∞)) ≤
      ((3 * cDen : Nat) : ℝ≥0∞) * (Q + 1 : ℝ≥0∞) /
        (((3 * cDen : Nat) : ℝ≥0∞) * ((FieldModel.modulus F - 1 : Nat) : ℝ≥0∞)) := by
    calc _ ≤ (Q + 1 : ℝ≥0∞) / ((FieldModel.modulus F - 1 : Nat) : ℝ≥0∞) :=
            ENNReal.div_le_div_left (Nat.cast_le.mpr hB) _
      _ = ((3 * cDen : Nat) : ℝ≥0∞) * (Q + 1 : ℝ≥0∞) /
            (((3 * cDen : Nat) : ℝ≥0∞) * ((FieldModel.modulus F - 1 : Nat) : ℝ≥0∞)) :=
            (ENNReal.mul_div_mul_left _ _ (Nat.cast_ne_zero.mpr (by omega)) (ENNReal.natCast_ne_top _)).symm
  have hExh := hExhRaw.trans hExhLe
  -- Outer distribution & prefix-sup bound at `wSlot`.
  let outerDistW : Stage4View Proj → ProbComp (Option (Array F × F × F × F)) := fun v0 => do
    match decode v0 with
    | none => pure none
    | some sp0 =>
        let x0 ← evalPureRew progDet N_max (cont v0)
        match x0.1 with
        | none => pure none
        | some o0 =>
            let vComb := sp0.wU + sp0.alpha * sp0.eU
            if o0.y == 0 && MLE.innerProd o0.a (EqPoly.evals sp0.rU) == vComb then
              pure none
            else
              pure (some (sp0.rU, vComb, MLE.innerProd o0.a (EqPoly.evals sp0.rU) - vComb, o0.y))
  have hOuterLe : ∀ v0, okW (slotW v0) v0 = true →
      Pr{let y ← outerDistW v0}[y.isSome] ≤ Pr{let x ← evalPureRew progDet N_max (cont v0)}[x.1.isSome] := by
    intro v0 _
    dsimp only [outerDistW]
    cases hd0 : decode v0 with
    | none => simp
    | some sp0 =>
        rw [prEvent_bind_eq_lintegral_of_discrete, prEvent_eq_evalDist_of_discrete,
          ← MeasureTheory.lintegral_indicator_one MeasurableSet.of_discrete]
        refine MeasureTheory.lintegral_mono fun ⟨a0, n0⟩ => ?_
        cases a0 with
        | none => simp
        | some o0 =>
            have hmem : (some o0, n0) ∈ {x : Option (Stage4LinOut F k) × Nat | x.1.isSome = true} := by simp
            rw [Set.indicator_of_mem hmem, Pi.one_apply]
            exact prEvent_le_one _
  let validW : Nat → List Digest32 → Array F × F × F × F → Prop := fun b pref q =>
    q.1.size = k ∧ (q.2.2.1 ≠ 0 ∨ q.2.2.2 ≠ 0) ∧
    ∀ tail v1 sp1, runView progDet (pref ++ tail) = some v1 →
      stage4OkW decode b v1 = true → decode v1 = some sp1 →
      sp1.rU = q.1 ∧ sp1.wU + sp1.alpha * sp1.eU = q.2.1
  let badW : Array F × F × F × F → Stage4LinOut F k → Bool := fun q o1 =>
    decide ((MLE.innerProd o1.a (EqPoly.evals q.1) - q.2.1) - q.2.2.1 = 0 ∧ o1.y - q.2.2.2 = 0)
  obtain ⟨yStar, hValW, hSupW⟩ :=
    ack_firstSuccess_sup_le H.hQG slotW okW hOkW cont outerDistW hOuterLe validW badW B
  -- Pointwise decomposition of `stage4SolveW decode B v0 = none`.
  have hPt : ∀ ω ∈ support (sampleList (Ans := Digest32) N_max),
      (match runView progDet ω with
       | none => (0 : ℝ≥0∞)
       | some v0 =>
           match decode v0 with
           | none => 0
           | some sp0 =>
               if listStrictlyInc sp0.slotsThroughC = true then
                 Pr{let x ← evalPureRew progDet N_max (stage4SolveW decode B v0)}[x.1 = none]
               else 0) ≤
      (match runView progDet ω with
       | none => (0 : ℝ≥0∞)
       | some v0 =>
           match decode v0 with
           | none => 0
           | some sp0 =>
               if listStrictlyInc sp0.slotsThroughC = true then
                 Pr{let x ← evalPureRew progDet N_max (stage4SolveU decode B k v0)}[x.1 = none]
               else 0) +
      (match runView progDet ω with
       | none => (0 : ℝ≥0∞)
       | some v0 =>
           if okW (slotW v0) v0 = true ∧ slotW v0 < v0.2.2.length then
             Pr{let x ← evalPureRew progDet N_max (cont v0)}[x.1.isSome] *
               Pr{let x ← (evalPureRew progDet N_max
                 (firstSuccessRun (stage4RerunAt (v0.2.2.take (slotW v0)) (okW (slotW v0)) cont) B))}[¬ x.1.isSome]
           else 0) +
      (match runView progDet ω with
       | none => (0 : ℝ≥0∞)
       | some v0 =>
           if okW (slotW v0) v0 = true ∧ slotW v0 < v0.2.2.length then
             ∫⁻ oy : Option (Array F × F × F × F),
               (match oy with
                | none => 0
                | some yv =>
                    if validW (slotW v0) (v0.2.2.take (slotW v0)) yv then
                      Pr{let x ← (evalPureRew progDet N_max
                        (firstSuccessRun (stage4RerunAt (v0.2.2.take (slotW v0)) (okW (slotW v0)) cont) B))}[
                        (match x.1 with | some a => badW yv a | none => false) = true]
                    else 0)
               ∂𝒟[outerDistW v0]
           else 0) := by
    intro ω hω
    have hLen : ω.length = N_max := length_of_mem_support_sampleList N_max ω hω
    cases hRun : runView progDet ω with
    | none => simp
    | some v0 =>
        dsimp only
        obtain ⟨sp0, hd0, hrU0, _, _, hwLtV, _, _, _, _, _⟩ := H.hTrace ω v0 hLen hRun
        rw [hd0]; dsimp only
        by_cases hInc : listStrictlyInc sp0.slotsThroughC = true
        · rw [ite_eq_left hInc, ite_eq_left hInc]
          have hOrd := listStrictlyInc_slotsThroughC_imp_uSlots_lt sp0 hInc
          have hIncW : listStrictlyInc sp0.slotsThroughW = true := hOrd.2.2.2.2
          have hTakeAns := runView_ans_take_eq progDet H.hQG hLen hRun
          have hSlotV : slotW v0 = sp0.wSlot := by simp [slotW, hd0]
          have hOk0 : okW (slotW v0) v0 = true := by
            dsimp only [okW, stage4OkW]; rw [hSlotV, hd0]; simp [hIncW]
          have hGuard : okW (slotW v0) v0 = true ∧ slotW v0 < v0.2.2.length := ⟨hOk0, hSlotV.symm ▸ hwLtV⟩
          simp only [hGuard, and_self, ↓reduceIte]
          set P0 := evalPureRew progDet N_max (cont v0)
          set trial := stage4RerunAt (v0.2.2.take sp0.wSlot) (okW sp0.wSlot) cont
          set T := evalPureRew progDet N_max (firstSuccessRun trial B)
          have hBeq : ∀ x y : F,
              @BEq.beq F (@instBEqOfDecidableEq F fun a b => PrimeField.decEq a b) x y = (x == y) := fun x y => by
            by_cases h : x = y <;> simp [BEq.beq, h]
          have hBne : ∀ x y : F,
              @bne F (@instBEqOfDecidableEq F fun a b => PrimeField.decEq a b) x y = (x != y) := fun x y => by
            simp [bne, hBeq]
          have hLhsEq : evalPureRew progDet N_max (stage4SolveW decode B v0) =
              (do
                let x0 ← P0
                match x0.1 with
                | none =>
                    let r ← evalPureRew progDet N_max (pure none)
                    pure (r.1, x0.2 + r.2)
                | some o0 =>
                    let r ← evalPureRew progDet N_max (
                      let vComb := sp0.wU + sp0.alpha * sp0.eU
                      if o0.y == 0 && MLE.innerProd o0.a (EqPoly.evals sp0.rU) == vComb then
                        pure (some (.single o0.a o0.r))
                      else
                        do
                          match ← firstSuccessRun trial B with
                          | none => pure none
                          | some o1 =>
                              if (List.finRange (2 ^ k)).any (fun i => o0.a.getD i.val 0 != o1.a.getD i.val 0) ||
                                  o0.r != o1.r || o0.y != o1.y then
                                pure (some (.dlr (stage4DiffDLR (2 ^ k) o0.a o0.r o0.y o1.a o1.r o1.y)))
                              else pure none)
                    pure (r.1, x0.2 + r.2)) := by
            dsimp only [stage4SolveW]
            rw [hd0]
            have hNotBad : (!(decide (sp0.wSlot < v0.2.2.length) && sp0.rU.size == k &&
                listStrictlyInc sp0.slotsThroughW)) = false := by
              simp [hwLtV, hrU0, hIncW]
            change evalPureRew progDet N_max
              (if (!(decide (sp0.wSlot < v0.2.2.length) && sp0.rU.size == k &&
                listStrictlyInc sp0.slotsThroughW)) = true then pure none else _) = _
            rw [ite_eq_right (by simp [hNotBad]), evalPureRew_bind]
            congr 1; funext ⟨a, n1⟩
            cases a with
            | none => rfl
            | some o0 =>
                dsimp only [trial, okW, cont]
                congr 1; congr 1
                rw [hBeq, hBeq]
                split_ifs
                · rfl
                · congr 1; funext o1
                  cases o1 with
                  | none => rfl
                  | some o1 =>
                      dsimp only
                      simp_rw [hBne]
          rw [hLhsEq, prEvent_bind_eq_lintegral_of_discrete]
          have hTsl : evalPureRew progDet N_max
              (firstSuccessRun (stage4RerunAt (v0.2.2.take (slotW v0)) (okW (slotW v0)) cont) B) = T := by
            rw [hSlotV]
          rw [hTsl]
          have hR1 : Pr{let x ← P0}[x.1 = none] =
              ∫⁻ x0, (if x0.1 = none then (1 : ℝ≥0∞) else 0) ∂𝒟[P0] := by
            rw [prEvent_eq_evalDist_of_discrete, ← MeasureTheory.lintegral_indicator_one MeasurableSet.of_discrete]
            exact MeasureTheory.lintegral_congr fun x0 => by
              by_cases h : x0.1 = none <;> simp [Set.indicator, h]
          have hR2 : Pr{let x ← P0}[x.1.isSome] * Pr{let x ← T}[¬ x.1.isSome] =
              ∫⁻ x0, (if x0.1.isSome then Pr{let x ← T}[¬ x.1.isSome] else 0) ∂𝒟[P0] := by
            rw [prEvent_eq_evalDist_of_discrete, ← MeasureTheory.lintegral_indicator_one MeasurableSet.of_discrete,
              ← MeasureTheory.lintegral_mul_const _ Measurable.of_discrete]
            exact MeasureTheory.lintegral_congr fun x0 => by
              by_cases h : x0.1.isSome = true <;> simp [Set.indicator, h]
          have hWFix0 : ∀ tail v1 sp1, runView progDet (v0.2.2.take sp0.wSlot ++ tail) = some v1 →
              stage4OkW decode sp0.wSlot v1 = true → decode v1 = some sp1 →
              sp1.rU = sp0.rU ∧ sp1.wU + sp1.alpha * sp1.eU = sp0.wU + sp0.alpha * sp0.eU := by
            intro tail v1 sp1 hrun1 hok1 hd1
            have hPrefLen : (v0.2.2.take sp0.wSlot).length = sp0.wSlot := List.length_take_of_le (Nat.le_of_lt hwLtV)
            have hRun0 : runView progDet (v0.2.2.take sp0.wSlot ++ ω.drop sp0.wSlot) = some v0 := by
              rw [hTakeAns.2 sp0.wSlot (Nat.le_of_lt hwLtV), List.take_append_drop]; exact hRun
            have hOk0' : stage4OkW decode sp0.wSlot v0 = true := by
              dsimp only [okW] at hOk0; rwa [hSlotV] at hOk0
            exact (H.hWFixed sp0.wSlot (v0.2.2.take sp0.wSlot) (ω.drop sp0.wSlot) tail v0 v1 sp0 sp1
              hPrefLen hRun0 hOk0' hd0 hrun1 hok1 hd1).imp Eq.symm Eq.symm
          have hR3 :
              (∫⁻ oy : Option (Array F × F × F × F),
                (match oy with
                 | none => 0
                 | some yv =>
                     if validW (slotW v0) (v0.2.2.take (slotW v0)) yv then
                       Pr{let x ← T}[(match x.1 with | some a => badW yv a | none => false) = true]
                     else 0)
                ∂𝒟[outerDistW v0]) =
              ∫⁻ x0, (match x0.1 with
                | none => 0
                | some o0 =>
                    let vComb := sp0.wU + sp0.alpha * sp0.eU
                    if o0.y == 0 && MLE.innerProd o0.a (EqPoly.evals sp0.rU) == vComb then 0
                    else Pr{let y1 ← T}[(match y1.1 with
                      | some a => badW (sp0.rU, vComb, MLE.innerProd o0.a (EqPoly.evals sp0.rU) - vComb, o0.y) a
                      | none => false) = true]) ∂𝒟[P0] := by
            dsimp only [outerDistW]
            rw [hd0, lintegral_evalDist_bind_of_discrete _ _ Measurable.of_discrete]
            refine MeasureTheory.lintegral_congr fun ⟨a0, n0⟩ => ?_
            cases a0 with
            | none => simp [evalDist_pure]
            | some o0 =>
                dsimp only
                by_cases hgood : (o0.y == 0 && MLE.innerProd o0.a (EqPoly.evals sp0.rU) == sp0.wU + sp0.alpha * sp0.eU) = true
                · simp [hgood, evalDist_pure]
                · rw [ite_eq_right hgood, ite_eq_right hgood, evalDist_pure, MeasureTheory.lintegral_dirac' _ Measurable.of_discrete]
                  have hnz : MLE.innerProd o0.a (EqPoly.evals sp0.rU) - (sp0.wU + sp0.alpha * sp0.eU) ≠ 0 ∨ o0.y ≠ 0 := by
                    simp only [Bool.and_eq_true, beq_iff_eq, not_and] at hgood
                    by_cases hy : o0.y = 0
                    · exact Or.inl (sub_ne_zero.mpr (hgood hy))
                    · exact Or.inr hy
                  have hval : validW (slotW v0) (v0.2.2.take (slotW v0))
                      (sp0.rU, sp0.wU + sp0.alpha * sp0.eU,
                        MLE.innerProd o0.a (EqPoly.evals sp0.rU) - (sp0.wU + sp0.alpha * sp0.eU), o0.y) := by
                    dsimp only [validW]
                    rw [hSlotV]
                    exact ⟨hrU0, hnz, hWFix0⟩
                  dsimp only
                  rw [ite_eq_left hval]
          rw [hR3]
          change _ ≤ Pr{let x ← P0}[x.1 = none] + Pr{let x ← P0}[x.1.isSome] * Pr{let x ← T}[¬ x.1.isSome] + _
          rw [hR1, hR2, ← MeasureTheory.lintegral_add_left Measurable.of_discrete,
            ← MeasureTheory.lintegral_add_left Measurable.of_discrete]
          refine MeasureTheory.lintegral_mono_ae
            (evalDist.ae_of_forall_mem_support _ _ MeasurableSet.of_discrete fun ⟨a0, n0⟩ hx0Sup => ?_)
          cases a0 with
          | none =>
              dsimp only
              simp only [evalPureRew_pure, pure_bind, prEvent_pure, ↓reduceIte, Option.isSome_none,
                Bool.false_eq_true, add_zero]
              exact le_rfl
          | some o0 =>
              dsimp only
              have ho0Sz : o0.a.size = 2 ^ k := (stage4SolveU_support_size decode N_max B k v0 (some o0, n0) o0 hx0Sup rfl).1
              simp only [Option.isSome_some, ↓reduceIte, reduceCtorEq, zero_add]
              by_cases hgood : (o0.y == 0 && MLE.innerProd o0.a (EqPoly.evals sp0.rU) == sp0.wU + sp0.alpha * sp0.eU) = true
              · simp only [hgood, ↓reduceIte, evalPureRew_pure, pure_bind, prEvent_pure, reduceCtorEq]
                exact bot_le
              · rw [ite_eq_right hgood, ite_eq_right hgood]
                rw [evalPureRew_bind, bind_assoc, prEvent_bind_eq_lintegral_of_discrete]
                have hT1 : Pr{let x ← T}[¬ x.1.isSome] =
                    ∫⁻ y1, (if y1.1 = none then (1 : ℝ≥0∞) else 0) ∂𝒟[T] := by
                  rw [prEvent_eq_evalDist_of_discrete, ← MeasureTheory.lintegral_indicator_one MeasurableSet.of_discrete]
                  refine MeasureTheory.lintegral_congr fun ⟨a1, m1⟩ => ?_
                  cases a1 <;> simp [Set.indicator]
                have hT2 : Pr{let y1 ← T}[(match y1.1 with
                      | some a => badW (sp0.rU, sp0.wU + sp0.alpha * sp0.eU,
                          MLE.innerProd o0.a (EqPoly.evals sp0.rU) - (sp0.wU + sp0.alpha * sp0.eU), o0.y) a
                      | none => false) = true] =
                    ∫⁻ y1, (match y1.1 with
                      | none => 0
                      | some o1 =>
                          if (MLE.innerProd o1.a (EqPoly.evals sp0.rU) - (sp0.wU + sp0.alpha * sp0.eU)) -
                              (MLE.innerProd o0.a (EqPoly.evals sp0.rU) - (sp0.wU + sp0.alpha * sp0.eU)) = 0 ∧
                              o1.y - o0.y = 0 then (1 : ℝ≥0∞) else 0) ∂𝒟[T] := by
                  rw [prEvent_eq_evalDist_of_discrete, ← MeasureTheory.lintegral_indicator_one MeasurableSet.of_discrete]
                  refine MeasureTheory.lintegral_congr fun ⟨a1, m1⟩ => ?_
                  cases a1 with
                  | none => simp [Set.indicator]
                  | some o1 =>
                      by_cases hc :
                          (MLE.innerProd o1.a (EqPoly.evals sp0.rU) - (sp0.wU + sp0.alpha * sp0.eU)) -
                            (MLE.innerProd o0.a (EqPoly.evals sp0.rU) - (sp0.wU + sp0.alpha * sp0.eU)) = 0 ∧
                            o1.y - o0.y = 0
                      · simp only [Set.indicator, Set.mem_ofPred_eq, badW, decide_eq_true_eq, hc, Pi.one_apply]
                      · simp only [Set.indicator, Set.mem_ofPred_eq, badW, decide_eq_true_eq, hc, ↓reduceIte]
                rw [hT1, hT2, ← MeasureTheory.lintegral_add_left Measurable.of_discrete]
                refine MeasureTheory.lintegral_mono_ae
                  (evalDist.ae_of_forall_mem_support _ _ MeasurableSet.of_discrete fun ⟨a1, m1⟩ hy1Sup => ?_)
                cases a1 with
                | none =>
                    dsimp only
                    simp only [evalPureRew_pure, pure_bind, prEvent_pure, ↓reduceIte, add_zero]
                    exact le_rfl
                | some o1 =>
                    dsimp only
                    simp only [reduceCtorEq, ↓reduceIte, zero_add]
                    by_cases hdiff : ((List.finRange (2 ^ k)).any (fun i => o0.a.getD i.val 0 != o1.a.getD i.val 0) ||
                        o0.r != o1.r || o0.y != o1.y) = true
                    · simp only [hdiff, ↓reduceIte, evalPureRew_pure, pure_bind, prEvent_pure, reduceCtorEq]
                      exact bot_le
                    · simp only [hdiff, Bool.false_eq_true, ↓reduceIte, evalPureRew_pure, pure_bind, prEvent_pure]
                      have hPrefLt : (v0.2.2.take sp0.wSlot).length < N_max := by
                        rw [List.length_take_of_le (Nat.le_of_lt hwLtV)]
                        exact lt_of_lt_of_le hwLtV hTakeAns.1
                      have hy1Att : (some o1, m1) ∈ support (attemptRun (evalPureRew progDet N_max trial) B) := by
                        simpa [T, evalPureRew_firstSuccess] using hy1Sup
                      have ho1Sz : o1.a.size = 2 ^ k :=
                        stage4SolveU_firstSuccess_size H.hQG decode B k (v0.2.2.take sp0.wSlot) hPrefLt
                          (okW sp0.wSlot) (some o1, m1) o1 hy1Att rfl
                      simp only [Bool.or_eq_true, List.any_eq_true, List.mem_finRange, bne_iff_ne, ne_eq,
                        true_and, not_or, not_exists, not_not] at hdiff
                      have haEq : o0.a = o1.a := array_eq_of_getD_eq o0.a o1.a ho0Sz ho1Sz hdiff.1.1
                      have hyEq : o0.y = o1.y := hdiff.2
                      rw [ite_eq_left ⟨by rw [haEq, sub_self], by rw [hyEq, sub_self]⟩]
        · rw [ite_eq_right hInc]; exact bot_le
  -- Now descend the `yStar` collision integral through `stage4SolveU decode B k` (`rem = k, nEq = 2`).
  let ΦW : List Nat → List Digest32 → Option (Fin 2 → Stage4LinOut F k → F) := fun ch pref =>
    let bw := ch.getD 0 0
    match yStar bw (pref.take bw) with
    | none => none
    | some (rU, vComb, s0, y0) =>
        some fun idx o =>
          if idx.val = 0 then (MLE.innerProd o.a (EqPoly.evals rU) - vComb) - s0
          else o.y - y0
  have hAffW : ∀ ch pref f, ΦW ch pref = some f → ∀ idx, IsAffineOnLinOut (f idx) := by
    intro ch pref f hf idx
    dsimp only [ΦW] at hf
    cases hy : yStar (ch.getD 0 0) (pref.take (ch.getD 0 0)) with
    | none => rw [hy] at hf; cases hf
    | some q =>
        rcases q with ⟨rU, vComb, s0, y0⟩
        rw [hy] at hf
        simp only [Option.some.injEq] at hf
        subst hf
        have hval := hValW (ch.getD 0 0) (pref.take (ch.getD 0 0)) (rU, vComb, s0, y0) hy
        by_cases h0 : idx.val = 0
        · simp only [h0, ↓reduceIte]
          exact isAffine_innerProd_sub (EqPoly.evals rU) (by simp [hval.1]) vComb s0
        · simp only [h0, ↓reduceIte]
          exact isAffine_y_sub y0
  obtain ⟨uCoeffW, cCoeffW, hDescW⟩ :=
    stage4SolveU_affineVec_descent_le H.hQG decode B k le_rfl ΦW hAffW
  let uCoeffW0 : Fin k → List Nat → List Digest32 → Fin 2 → F × F :=
    fun r ch pref idx => uCoeffW r (by omega) ch pref idx
  -- Bridge `hSupW` into the LHS of `hDescW`.
  have hSupToDesc :
      (∫⁻ ω : List Digest32,
        (match runView progDet ω with
         | none => (0 : ℝ≥0∞)
         | some v0 =>
             if okW (slotW v0) v0 = true ∧ slotW v0 < v0.2.2.length then
               ∫⁻ oy : Option (Array F × F × F × F),
                 (match oy with
                  | none => 0
                  | some yv =>
                      if validW (slotW v0) (v0.2.2.take (slotW v0)) yv then
                        Pr{let x ← (evalPureRew progDet N_max
                          (firstSuccessRun (stage4RerunAt (v0.2.2.take (slotW v0)) (okW (slotW v0)) cont) B))}[
                          (match x.1 with | some a => badW yv a | none => false) = true]
                      else 0)
                 ∂𝒟[outerDistW v0]
             else 0)
        ∂𝒟[sampleList (Ans := Digest32) N_max]) ≤
      Pr{let ω ← sampleList (Ans := Digest32) N_max}[
        ∃ v sp o f,
          runView progDet ω = some v ∧ decode v = some sp ∧
          stage4SolveBase decode v = some o ∧
          listStrictlyInc sp.slotsThroughC = true ∧
          ΦW (stage4ChainAt k le_rfl sp) (ω.take (stage4SlotAt k le_rfl sp)) = some f ∧
          ∀ idx : Fin 2,
            f idx o -
              (∑ r : Fin k,
                if hr : k - k ≤ r.val then
                  let ab := uCoeffW r hr (sp.chainThroughU r) (ω.take (sp.uSlots r)) idx
                  ab.1 * o.uL r + ab.2 * o.uR r
                else 0) -
              cCoeffW sp.chainThroughC (ω.take sp.cSlot) idx * o.cInv = 0] := by
    refine le_trans (le_of_eq (MeasureTheory.lintegral_congr fun ω => by
      cases runView progDet ω with
      | none => rfl
      | some v0 =>
          dsimp only; split_ifs
          · refine MeasureTheory.lintegral_congr fun oy => ?_
            cases oy with
            | none => rfl
            | some yv =>
                by_cases hv : validW (slotW v0) (v0.2.2.take (slotW v0)) yv
                · simp only [hv, ↓reduceIte]
                  exact prEvent_congr_pred _ fun x => by cases x.1 <;> rfl
                · simp only [hv, ↓reduceIte]
          · rfl)) (hSupW.trans (le_trans (MeasureTheory.lintegral_mono_ae
      (evalDist.ae_of_forall_mem_support _ _ MeasurableSet.of_discrete fun ω hω => ?_)) hDescW))
    have hLen : ω.length = N_max := length_of_mem_support_sampleList N_max ω hω
    cases hRun : runView progDet ω with
    | none => exact le_rfl
    | some v0 =>
        dsimp only
        cases hd0 : decode v0 with
        | none =>
            have hNotOk : okW (slotW v0) v0 = false := by simp [okW, stage4OkW, hd0]
            simp [hNotOk]
        | some sp0 =>
            dsimp only
            have hSlotV : slotW v0 = sp0.wSlot := by simp [slotW, hd0]
            by_cases hG : okW (slotW v0) v0 = true ∧ slotW v0 < N_max
            · rw [ite_eq_left hG]
              cases hy : yStar (slotW v0) (ω.take (slotW v0)) with
              | none => exact bot_le
              | some q =>
                  rcases q with ⟨rU, vComb, s0, y0⟩
                  by_cases hEx : ∃ x ∈ support (evalPureRew progDet N_max (cont v0)),
                      (match x.1 with | some a => badW (rU, vComb, s0, y0) a | none => false) = true
                  · obtain ⟨x0, hx0Sup, hx0Hit⟩ := hEx
                    cases hx01 : x0.1 with
                    | none => simp [hx01] at hx0Hit
                    | some o0 =>
                        obtain ⟨_, sp0', hd0', hIncC, _, _⟩ :=
                          stage4SolveU_support_size decode N_max B k v0 x0 o0 hx0Sup hx01
                        have hspEq : sp0' = sp0 := Option.some.inj (hd0'.symm.trans hd0)
                        rcases hspEq with rfl
                        obtain ⟨spT, hdT, _, _, _, _, huLtV, _, _, _, _⟩ := H.hTrace ω v0 hLen hRun
                        have hspEq2 : spT = sp0' := Option.some.inj (hdT.symm.trans hd0)
                        rcases hspEq2 with rfl
                        have hOrd := listStrictlyInc_slotsThroughC_imp_uSlots_lt spT hIncC
                        have hTakeAns := runView_ans_take_eq progDet H.hQG hLen hRun
                        have hkNe0 : k ≠ 0 := by omega
                        have h0fin : (⟨k - k, by omega⟩ : Fin k) = ⟨0, hk1⟩ := Fin.ext (by dsimp; omega)
                        have hChK : stage4ChainAt k le_rfl spT = spT.chainThroughU ⟨0, hk1⟩ := by
                          dsimp only [stage4ChainAt]; rw [dite_eq_right hkNe0, h0fin]
                        have hSlK : stage4SlotAt k le_rfl spT = spT.uSlots ⟨0, hk1⟩ := by
                          dsimp only [stage4SlotAt]; rw [dite_eq_right hkNe0, h0fin]
                        have hOkK : stage4OkAt decode k le_rfl (stage4ChainAt k le_rfl spT) v0 = true := by
                          dsimp only [stage4OkAt]; rw [dite_eq_right hkNe0, hChK, h0fin, spT.chainThroughU_getLastD]
                          simp [stage4OkU, hd0, hOrd.2.2.2.1]
                        have hSlLtN : stage4SlotAt k le_rfl spT < N_max := by
                          rw [hSlK]; exact lt_of_lt_of_le (huLtV ⟨0, hk1⟩) hTakeAns.1
                        have hCondK : stage4OkAt decode k le_rfl (stage4ChainAt k le_rfl spT) v0 = true ∧
                            stage4SlotAt k le_rfl spT < N_max := ⟨hOkK, hSlLtN⟩
                        have hGet0 : (spT.chainThroughU ⟨0, hk1⟩).getD 0 0 = spT.wSlot := rfl
                        have hPhiEq : ΦW (stage4ChainAt k le_rfl spT) (ω.take (stage4SlotAt k le_rfl spT)) =
                            some fun idx o =>
                              if idx.val = 0 then (MLE.innerProd o.a (EqPoly.evals rU) - vComb) - s0
                              else o.y - y0 := by
                          dsimp only [ΦW]
                          rw [hChK, hSlK, hGet0, List.take_take, Nat.min_eq_left (Nat.le_of_lt (hOrd.1 ⟨0, hk1⟩)),
                            ← hSlotV, hy]
                        rw [ite_eq_left hCondK, hPhiEq]
                        refine le_of_eq (prEvent_congr_pred _ fun x => ?_)
                        cases x.1 with
                        | none => simp
                        | some o =>
                            simp only [badW, decide_eq_true_eq]
                            constructor
                            · intro ⟨h0, h1⟩ idx; fin_cases idx <;> simp [h0, h1]
                            · intro hall
                              exact ⟨by simpa using hall ⟨0, by omega⟩, by simpa using hall ⟨1, by omega⟩⟩
                  · exact le_trans (le_of_eq ((prEvent_eq_zero_iff _ _).mpr fun x hx hhit =>
                      hEx ⟨x, hx, by cases hx1 : x.1 with | none => simp [hx1] at hhit | some _ => simpa [hx1] using hhit⟩)) bot_le
            · rw [ite_eq_right hG]; exact bot_le
  -- Split the descended base event into 3 mutually exhaustive cases: Case W, Case C, Case U.
  let EW : List Digest32 → Prop := fun ω =>
    ∃ (b : Nat) (v : Stage4View Proj),
      b < v.2.2.length ∧ runView progDet ω = some v ∧ stage4OkW decode b v = true ∧
      ∃ sp rU vComb s0 y0, decode v = some sp ∧
        yStar b (ω.take b) = some (rU, vComb, s0, y0) ∧ s0 ≠ 0 ∧ s0 * sp.w - y0 = 0
  let EC_W : List Digest32 → Prop := fun ω =>
    ∃ (ch : List Nat) (v : Stage4View Proj),
      ch.getLastD 0 < v.2.2.length ∧ runView progDet ω = some v ∧ stage4OkC decode (ch.getLastD 0) ch v = true ∧
      ∃ sp rU vComb s0 y0, decode v = some sp ∧
        yStar sp.wSlot (ω.take sp.wSlot) = some (rU, vComb, s0, y0) ∧ sp.c ≠ 0 ∧
        (let cEff := cCoeffW ch (ω.take (ch.getLastD 0)) ⟨1, by omega⟩ -
            sp.w * cCoeffW ch (ω.take (ch.getLastD 0)) ⟨0, by omega⟩
         cEff ≠ 0 ∧
         cEff * sp.c⁻¹ +
           ((∑ r : Fin k,
              let a0 := (uCoeffW0 r (sp.chainThroughU r) (ω.take (sp.uSlots r)) ⟨0, by omega⟩).1
              let b0 := (uCoeffW0 r (sp.chainThroughU r) (ω.take (sp.uSlots r)) ⟨0, by omega⟩).2
              let a1 := (uCoeffW0 r (sp.chainThroughU r) (ω.take (sp.uSlots r)) ⟨1, by omega⟩).1
              let b1 := (uCoeffW0 r (sp.chainThroughU r) (ω.take (sp.uSlots r)) ⟨1, by omega⟩).2
              (a1 - sp.w * a0) * (sp.us r * sp.us r) + (b1 - sp.w * b0) * ((sp.us r)⁻¹ * (sp.us r)⁻¹)) -
            (s0 * sp.w - y0)) = 0)
  let EU_W : List Digest32 → Prop := fun ω =>
    ∃ (r : Fin k) (ch : List Nat) (v : Stage4View Proj),
      ch.getLastD 0 < v.2.2.length ∧ runView progDet ω = some v ∧ stage4OkU decode r (ch.getLastD 0) ch v = true ∧
      ∃ sp rU vComb s0 y0, decode v = some sp ∧
        yStar sp.wSlot (ω.take sp.wSlot) = some (rU, vComb, s0, y0) ∧
        (let a0 := (uCoeffW0 r ch (ω.take (ch.getLastD 0)) ⟨0, by omega⟩).1
         let b0 := (uCoeffW0 r ch (ω.take (ch.getLastD 0)) ⟨0, by omega⟩).2
         let a1 := (uCoeffW0 r ch (ω.take (ch.getLastD 0)) ⟨1, by omega⟩).1
         let b1 := (uCoeffW0 r ch (ω.take (ch.getLastD 0)) ⟨1, by omega⟩).2
         ((a1 - sp.w * a0) ≠ 0 ∨ (b1 - sp.w * b0) ≠ 0) ∧
         (a1 - sp.w * a0) * (sp.us r * sp.us r) + (b1 - sp.w * b0) * ((sp.us r)⁻¹ * (sp.us r)⁻¹) +
           ((∑ i : Fin k, if i.val < r.val then
               let ai0 := (uCoeffW0 i (sp.chainThroughU i) (ω.take (sp.uSlots i)) ⟨0, by omega⟩).1
               let bi0 := (uCoeffW0 i (sp.chainThroughU i) (ω.take (sp.uSlots i)) ⟨0, by omega⟩).2
               let ai1 := (uCoeffW0 i (sp.chainThroughU i) (ω.take (sp.uSlots i)) ⟨1, by omega⟩).1
               let bi1 := (uCoeffW0 i (sp.chainThroughU i) (ω.take (sp.uSlots i)) ⟨1, by omega⟩).2
               (ai1 - sp.w * ai0) * (sp.us i * sp.us i) + (bi1 - sp.w * bi0) * ((sp.us i)⁻¹ * (sp.us i)⁻¹)
             else 0) -
            (s0 * sp.w - y0)) = 0)
  have hDescSplit :
      Pr{let ω ← sampleList (Ans := Digest32) N_max}[
        ∃ v sp o f,
          runView progDet ω = some v ∧ decode v = some sp ∧
          stage4SolveBase decode v = some o ∧
          listStrictlyInc sp.slotsThroughC = true ∧
          ΦW (stage4ChainAt k le_rfl sp) (ω.take (stage4SlotAt k le_rfl sp)) = some f ∧
          ∀ idx : Fin 2,
            f idx o -
              (∑ r : Fin k,
                if hr : k - k ≤ r.val then
                  let ab := uCoeffW r hr (sp.chainThroughU r) (ω.take (sp.uSlots r)) idx
                  ab.1 * o.uL r + ab.2 * o.uR r
                else 0) -
              cCoeffW sp.chainThroughC (ω.take sp.cSlot) idx * o.cInv = 0] ≤
      Pr{let ω ← sampleList (Ans := Digest32) N_max}[EW ω] +
      Pr{let ω ← sampleList (Ans := Digest32) N_max}[EC_W ω] +
      Pr{let ω ← sampleList (Ans := Digest32) N_max}[EU_W ω] := by
    refine le_trans (prEvent_mono_support _ fun ω hω hHit => ?_)
      ((prEvent_or_le _ _ _).trans (add_le_add (prEvent_or_le _ _ _) le_rfl))
    have hLen : ω.length = N_max := length_of_mem_support_sampleList N_max ω hω
    obtain ⟨v, sp, o, f, hRun, hd, hBase, hIncC, hPhi, hEqAll⟩ := hHit
    obtain ⟨_, _, sp', hd', hcNe0, _, _, hcInv, huLR, hyBase⟩ := stage4SolveBase_size decode v o hBase
    have hspEq : sp' = sp := Option.some.inj (hd'.symm.trans hd)
    rcases hspEq with rfl
    obtain ⟨spT, hdT, _, _, _, hwLtV, huLtV, hcLtV, _, _, _⟩ := H.hTrace ω v hLen hRun
    have hspEq2 : spT = sp' := Option.some.inj (hdT.symm.trans hd)
    rcases hspEq2 with rfl
    have hOrd := listStrictlyInc_slotsThroughC_imp_uSlots_lt spT hIncC
    have hkNe0 : k ≠ 0 := by omega
    have h0fin : (⟨k - k, by omega⟩ : Fin k) = ⟨0, hk1⟩ := Fin.ext (by dsimp; omega)
    have hChK : stage4ChainAt k le_rfl spT = spT.chainThroughU ⟨0, hk1⟩ := by
      dsimp only [stage4ChainAt]; rw [dite_eq_right hkNe0, h0fin]
    have hSlK : stage4SlotAt k le_rfl spT = spT.uSlots ⟨0, hk1⟩ := by
      dsimp only [stage4SlotAt]; rw [dite_eq_right hkNe0, h0fin]
    have hGet0 : (spT.chainThroughU ⟨0, hk1⟩).getD 0 0 = spT.wSlot := rfl
    dsimp only [ΦW] at hPhi
    rw [hChK, hSlK, hGet0, List.take_take, Nat.min_eq_left (Nat.le_of_lt (hOrd.1 ⟨0, hk1⟩))] at hPhi
    cases hy : yStar spT.wSlot (ω.take spT.wSlot) with
    | none => rw [hy] at hPhi; cases hPhi
    | some q =>
        rcases q with ⟨rU, vComb, s0, y0⟩
        rw [hy] at hPhi
        simp only [Option.some.injEq] at hPhi
        subst hPhi
        have hval := hValW spT.wSlot (ω.take spT.wSlot) (rU, vComb, s0, y0) hy
        have hOkW0 : stage4OkW decode spT.wSlot v = true := by simp [stage4OkW, hd, hOrd.2.2.2.2]
        have hFixed := hval.2.2 (ω.drop spT.wSlot) v spT (by rw [List.take_append_drop]; exact hRun) hOkW0 hd
        dsimp only at hFixed
        have hEq0 := hEqAll ⟨0, by omega⟩
        have hEq1 := hEqAll ⟨1, by omega⟩
        dsimp only at hEq0 hEq1
        simp only [↓reduceIte, one_ne_zero] at hEq0 hEq1
        have hSumRew : ∀ idx : Fin 2,
            (∑ r : Fin k, if hr : k - k ≤ r.val then
              (uCoeffW r hr (spT.chainThroughU r) (ω.take (spT.uSlots r)) idx).1 * o.uL r +
              (uCoeffW r hr (spT.chainThroughU r) (ω.take (spT.uSlots r)) idx).2 * o.uR r else 0) =
            (∑ r : Fin k,
              ((uCoeffW0 r (spT.chainThroughU r) (ω.take (spT.uSlots r)) idx).1 * (spT.us r * spT.us r) +
               (uCoeffW0 r (spT.chainThroughU r) (ω.take (spT.uSlots r)) idx).2 * ((spT.us r)⁻¹ * (spT.us r)⁻¹))) := fun idx => by
          refine Finset.sum_congr rfl fun r _ => ?_
          rw [dite_eq_left (by omega), (huLR r).1, (huLR r).2]
        rw [hSumRew ⟨0, by omega⟩, hcInv, ← hFixed.1, ← hFixed.2] at hEq0
        rw [hSumRew ⟨1, by omega⟩, hcInv, hyBase] at hEq1
        -- Eliminate `S_base := MLE.innerProd o.a (EqPoly.evals spT.rU) - (spT.wU + spT.alpha * spT.eU)`!
        have hComb :
            (s0 * spT.w - y0) -
              (∑ r : Fin k,
                let a0 := (uCoeffW0 r (spT.chainThroughU r) (ω.take (spT.uSlots r)) ⟨0, by omega⟩).1
                let b0 := (uCoeffW0 r (spT.chainThroughU r) (ω.take (spT.uSlots r)) ⟨0, by omega⟩).2
                let a1 := (uCoeffW0 r (spT.chainThroughU r) (ω.take (spT.uSlots r)) ⟨1, by omega⟩).1
                let b1 := (uCoeffW0 r (spT.chainThroughU r) (ω.take (spT.uSlots r)) ⟨1, by omega⟩).2
                (a1 - spT.w * a0) * (spT.us r * spT.us r) + (b1 - spT.w * b0) * ((spT.us r)⁻¹ * (spT.us r)⁻¹)) -
              (cCoeffW spT.chainThroughC (ω.take spT.cSlot) ⟨1, by omega⟩ -
                spT.w * cCoeffW spT.chainThroughC (ω.take spT.cSlot) ⟨0, by omega⟩) * spT.c⁻¹ = 0 := by
          have hSumDiff :
              (∑ r : Fin k,
                let a0 := (uCoeffW0 r (spT.chainThroughU r) (ω.take (spT.uSlots r)) ⟨0, by omega⟩).1
                let b0 := (uCoeffW0 r (spT.chainThroughU r) (ω.take (spT.uSlots r)) ⟨0, by omega⟩).2
                let a1 := (uCoeffW0 r (spT.chainThroughU r) (ω.take (spT.uSlots r)) ⟨1, by omega⟩).1
                let b1 := (uCoeffW0 r (spT.chainThroughU r) (ω.take (spT.uSlots r)) ⟨1, by omega⟩).2
                (a1 - spT.w * a0) * (spT.us r * spT.us r) + (b1 - spT.w * b0) * ((spT.us r)⁻¹ * (spT.us r)⁻¹)) =
              (∑ r : Fin k,
                let ab := uCoeffW0 r (spT.chainThroughU r) (ω.take (spT.uSlots r)) ⟨1, by omega⟩
                ab.1 * (spT.us r * spT.us r) + ab.2 * ((spT.us r)⁻¹ * (spT.us r)⁻¹)) -
              spT.w * (∑ r : Fin k,
                let ab := uCoeffW0 r (spT.chainThroughU r) (ω.take (spT.uSlots r)) ⟨0, by omega⟩
                ab.1 * (spT.us r * spT.us r) + ab.2 * ((spT.us r)⁻¹ * (spT.us r)⁻¹)) := by
            rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
            refine Finset.sum_congr rfl fun r _ => ?_; ring
          rw [hSumDiff]
          linear_combination hEq1 - spT.w * hEq0
        set cEff := cCoeffW spT.chainThroughC (ω.take spT.cSlot) ⟨1, by omega⟩ -
          spT.w * cCoeffW spT.chainThroughC (ω.take spT.cSlot) ⟨0, by omega⟩
        by_cases hcNz : cEff ≠ 0
        · left; right
          refine ⟨spT.chainThroughC, v, ?_, hRun, ?_, spT, rU, vComb, s0, y0, hd, hy, hcNe0, ?_, ?_⟩
          · rw [spT.chainThroughC_getLastD]; exact hcLtV
          · rw [spT.chainThroughC_getLastD]; simp [stage4OkC, hd, hIncC]
          · rw [spT.chainThroughC_getLastD]; exact hcNz
          · rw [spT.chainThroughC_getLastD]; linear_combination -hComb
        · push Not at hcNz
          rw [hcNz, zero_mul, sub_zero] at hComb
          let S := (Finset.univ : Finset (Fin k)).filter fun r : Fin k =>
            let a0 := (uCoeffW0 r (spT.chainThroughU r) (ω.take (spT.uSlots r)) ⟨0, by omega⟩).1
            let b0 := (uCoeffW0 r (spT.chainThroughU r) (ω.take (spT.uSlots r)) ⟨0, by omega⟩).2
            let a1 := (uCoeffW0 r (spT.chainThroughU r) (ω.take (spT.uSlots r)) ⟨1, by omega⟩).1
            let b1 := (uCoeffW0 r (spT.chainThroughU r) (ω.take (spT.uSlots r)) ⟨1, by omega⟩).2
            (a1 - spT.w * a0) ≠ 0 ∨ (b1 - spT.w * b0) ≠ 0
          by_cases hSne : S.Nonempty
          · right
            let rStar := S.max' hSne
            have hrMem := Finset.max'_mem S hSne
            have hrNz := (Finset.mem_filter.mp hrMem).2
            have hrMax : ∀ r : Fin k, rStar.val < r.val →
                (uCoeffW0 r (spT.chainThroughU r) (ω.take (spT.uSlots r)) ⟨1, by omega⟩).1 -
                  spT.w * (uCoeffW0 r (spT.chainThroughU r) (ω.take (spT.uSlots r)) ⟨0, by omega⟩).1 = 0 ∧
                (uCoeffW0 r (spT.chainThroughU r) (ω.take (spT.uSlots r)) ⟨1, by omega⟩).2 -
                  spT.w * (uCoeffW0 r (spT.chainThroughU r) (ω.take (spT.uSlots r)) ⟨0, by omega⟩).2 = 0 := by
              intro r hgt
              by_contra hnot
              have hor :
                  (uCoeffW0 r (spT.chainThroughU r) (ω.take (spT.uSlots r)) ⟨1, by omega⟩).1 -
                    spT.w * (uCoeffW0 r (spT.chainThroughU r) (ω.take (spT.uSlots r)) ⟨0, by omega⟩).1 ≠ 0 ∨
                  (uCoeffW0 r (spT.chainThroughU r) (ω.take (spT.uSlots r)) ⟨1, by omega⟩).2 -
                    spT.w * (uCoeffW0 r (spT.chainThroughU r) (ω.take (spT.uSlots r)) ⟨0, by omega⟩).2 ≠ 0 := by
                by_cases h1 : (uCoeffW0 r (spT.chainThroughU r) (ω.take (spT.uSlots r)) ⟨1, by omega⟩).1 -
                    spT.w * (uCoeffW0 r (spT.chainThroughU r) (ω.take (spT.uSlots r)) ⟨0, by omega⟩).1 = 0
                · exact Or.inr fun h2 => hnot ⟨h1, h2⟩
                · exact Or.inl h1
              have hle : r ≤ rStar := Finset.le_max' S r (Finset.mem_filter.mpr ⟨Finset.mem_univ r, hor⟩)
              have : r.val ≤ rStar.val := hle
              omega
            have hSumSplit :
                (∑ r : Fin k,
                  let a0 := (uCoeffW0 r (spT.chainThroughU r) (ω.take (spT.uSlots r)) ⟨0, by omega⟩).1
                  let b0 := (uCoeffW0 r (spT.chainThroughU r) (ω.take (spT.uSlots r)) ⟨0, by omega⟩).2
                  let a1 := (uCoeffW0 r (spT.chainThroughU r) (ω.take (spT.uSlots r)) ⟨1, by omega⟩).1
                  let b1 := (uCoeffW0 r (spT.chainThroughU r) (ω.take (spT.uSlots r)) ⟨1, by omega⟩).2
                  (a1 - spT.w * a0) * (spT.us r * spT.us r) + (b1 - spT.w * b0) * ((spT.us r)⁻¹ * (spT.us r)⁻¹)) =
                ((let a0 := (uCoeffW0 rStar (spT.chainThroughU rStar) (ω.take (spT.uSlots rStar)) ⟨0, by omega⟩).1
                  let b0 := (uCoeffW0 rStar (spT.chainThroughU rStar) (ω.take (spT.uSlots rStar)) ⟨0, by omega⟩).2
                  let a1 := (uCoeffW0 rStar (spT.chainThroughU rStar) (ω.take (spT.uSlots rStar)) ⟨1, by omega⟩).1
                  let b1 := (uCoeffW0 rStar (spT.chainThroughU rStar) (ω.take (spT.uSlots rStar)) ⟨1, by omega⟩).2
                  (a1 - spT.w * a0) * (spT.us rStar * spT.us rStar) + (b1 - spT.w * b0) * ((spT.us rStar)⁻¹ * (spT.us rStar)⁻¹))) +
                (∑ i : Fin k, if i.val < rStar.val then
                  let ai0 := (uCoeffW0 i (spT.chainThroughU i) (ω.take (spT.uSlots i)) ⟨0, by omega⟩).1
                  let bi0 := (uCoeffW0 i (spT.chainThroughU i) (ω.take (spT.uSlots i)) ⟨0, by omega⟩).2
                  let ai1 := (uCoeffW0 i (spT.chainThroughU i) (ω.take (spT.uSlots i)) ⟨1, by omega⟩).1
                  let bi1 := (uCoeffW0 i (spT.chainThroughU i) (ω.take (spT.uSlots i)) ⟨1, by omega⟩).2
                  (ai1 - spT.w * ai0) * (spT.us i * spT.us i) + (bi1 - spT.w * bi0) * ((spT.us i)⁻¹ * (spT.us i)⁻¹)
                 else 0) := by
              rw [← Finset.add_sum_erase _ _ (Finset.mem_univ rStar),
                ← Finset.add_sum_erase _ _ (Finset.mem_univ rStar)]
              rw [ite_eq_right (by omega), zero_add]
              congr 1
              refine Finset.sum_congr rfl fun i hi => ?_
              have hine : i.val ≠ rStar.val := fun h => (Finset.mem_erase.mp hi).1 (Fin.ext h)
              by_cases hilt : i.val < rStar.val
              · rw [ite_eq_left hilt]
              · rw [ite_eq_right hilt]
                have h0 := hrMax i (by omega)
                dsimp only
                rw [h0.1, h0.2, zero_mul, zero_mul, add_zero]
            refine ⟨rStar, spT.chainThroughU rStar, v, ?_, hRun, ?_, spT, rU, vComb, s0, y0, hd, hy, ?_, ?_⟩
            · rw [spT.chainThroughU_getLastD]; exact huLtV rStar
            · rw [spT.chainThroughU_getLastD]; simp [stage4OkU, hd, hOrd.2.2.2.1 rStar]
            · rw [spT.chainThroughU_getLastD]; exact hrNz
            · rw [spT.chainThroughU_getLastD]
              rw [hSumSplit] at hComb
              linear_combination -hComb
          · left; left
            have hAll0 :
                (∑ r : Fin k,
                  let a0 := (uCoeffW0 r (spT.chainThroughU r) (ω.take (spT.uSlots r)) ⟨0, by omega⟩).1
                  let b0 := (uCoeffW0 r (spT.chainThroughU r) (ω.take (spT.uSlots r)) ⟨0, by omega⟩).2
                  let a1 := (uCoeffW0 r (spT.chainThroughU r) (ω.take (spT.uSlots r)) ⟨1, by omega⟩).1
                  let b1 := (uCoeffW0 r (spT.chainThroughU r) (ω.take (spT.uSlots r)) ⟨1, by omega⟩).2
                  (a1 - spT.w * a0) * (spT.us r * spT.us r) + (b1 - spT.w * b0) * ((spT.us r)⁻¹ * (spT.us r)⁻¹)) = 0 := by
              refine Finset.sum_eq_zero fun r _ => ?_
              have hnot : ¬ (_ ∨ _) := fun hor => hSne ⟨r, Finset.mem_filter.mpr ⟨Finset.mem_univ r, hor⟩⟩
              have h1 := Classical.byContradiction fun h => hnot (Or.inl h)
              have h2 := Classical.byContradiction fun h => hnot (Or.inr h)
              dsimp only
              rw [h1, h2, zero_mul, zero_mul, add_zero]
            rw [hAll0, sub_zero] at hComb
            have hs0Ne : s0 ≠ 0 := by
              intro hs0; subst hs0
              rw [zero_mul, zero_sub, neg_eq_zero] at hComb
              exact hval.2.1.elim (fun h => h rfl) (fun h => h hComb)
            exact ⟨spT.wSlot, v, hwLtV, hRun, hOkW0, spT, rU, vComb, s0, y0, hd, hy, hs0Ne, hComb⟩
  -- Bound the 3 events: `EW` (`sum_nat_threeCase_le`), `EC_W` (`sum_chain_threeCase_le`), `EU_W` (`sum_allU_threeCase_le`).
  have hBoundW :
      Pr{let ω ← sampleList (Ans := Digest32) N_max}[EW ω] ≤
      ((9 * cDen : Nat) : ℝ≥0∞) * (Q + 1 : ℝ≥0∞) /
        (((3 * cDen : Nat) : ℝ≥0∞) * ((FieldModel.modulus F - 1 : Nat) : ℝ≥0∞)) := by
    let targetW : Nat → List Digest32 → Sha256ROSpec.QueryCache → Finset F := fun b pref _ =>
      match yStar b pref with
      | none => ∅
      | some (_, _, s0, y0) => linearRoots s0 (-y0)
    have hNat := sum_nat_threeCase_le modLimbs ofCanonical fallbackOne true
      H.hMod H.hof H.hBound H.h254 H.h3 H.hQ H.hQG H.hNmax H.hUniqW okW hOkWOpt
      (fun _ _ => ∅) 0 (fun _ _ => by simp) targetW 1
      (fun b pref _ => by
        dsimp only [targetW]
        cases yStar b pref with
        | none => simp
        | some q => rcases q with ⟨_, _, s0, y0⟩; exact card_linearRoots_le_one s0 (-y0))
      (fun _ _ _ _ _ _ => rfl)
      (fun b ω v => ∃ sp rU vComb s0 y0, decode v = some sp ∧
        yStar b (ω.take b) = some (rU, vComb, s0, y0) ∧ s0 ≠ 0 ∧ s0 * sp.w - y0 = 0)
      (by
        intro ω b v hLen hlt hRun hok ⟨sp, rU, vComb, s0, y0, hd, hy, hs0, heq⟩
        obtain ⟨spT, hdT, _, _, _, _, _, _, hTraceW, _, _⟩ := H.hTrace ω v hLen hRun
        have hspEq : spT = sp := Option.some.inj (hdT.symm.trans hd)
        rcases hspEq with rfl
        dsimp only [okW, stage4OkW] at hok
        simp only [hd, Bool.and_eq_true, beq_iff_eq] at hok
        have hbEq : b = spT.wSlot := hok.1.symm
        obtain ⟨hwEq, hwDec, hwNotExp⟩ := hTraceW hok.2
        refine ⟨hbEq.symm ▸ hwNotExp, fun _ hs => (Finset.notMem_empty _ hs).elim, hbEq.symm ▸ hwDec, ?_⟩
        rw [hbEq, ← hwEq]
        dsimp only [targetW]
        rw [← hbEq, hy]
        exact mem_linearRoots hs0 (by linear_combination heq))
    refine hNat.trans_eq ?_
    have hDenEq : ((3 * cDen : Nat) : ℝ≥0∞) * ((FieldModel.modulus F - 1 : Nat) : ℝ≥0∞) =
        (cDen : ℝ≥0∞) * ((3 : ℝ≥0∞) * ((FieldModel.modulus F - 1 : Nat) : ℝ≥0∞)) := by push_cast; ring
    rw [hDenEq, ← ENNReal.mul_div_mul_left _ _ hcDenNe0 hcDenTop]
    congr 1; push_cast; ring
  have hBoundC :
      Pr{let ω ← sampleList (Ans := Digest32) N_max}[EC_W ω] ≤
      ((6 * cNum + cNum * k + cDen * (cFP + 1) : Nat) : ℝ≥0∞) * (Q + 1 : ℝ≥0∞) /
        (((3 * cDen : Nat) : ℝ≥0∞) * ((FieldModel.modulus F - 1 : Nat) : ℝ≥0∞)) := by
    let ancC : List Nat → List Digest32 → Finset Digest32 := fun ch pref =>
      (Finset.range (k + 1)).image fun t => pref.getD (ch.getD t 0) default
    have hCardAncC : ∀ ch pref, (ancC ch pref).card ≤ k + 1 := fun ch pref =>
      (Finset.card_image_le).trans (by rw [Finset.card_range])
    let targetC : List Nat → List Digest32 → Sha256ROSpec.QueryCache → Finset F := fun ch pref cA =>
      let bw := ch.getD 0 0
      match yStar bw (pref.take bw) with
      | none => ∅
      | some (_, _, s0, y0) =>
          let w := stage4DecodeSeed modLimbs ofCanonical fallbackOne true cA (pref.getD bw default)
          let uOf : Fin k → F := fun r =>
            stage4DecodeSeed modLimbs ofCanonical fallbackOne true cA (pref.getD (ch.getD (r.val + 1) 0) default)
          let cEff := cCoeffW ch pref ⟨1, by omega⟩ - w * cCoeffW ch pref ⟨0, by omega⟩
          let constTerm : F :=
            (∑ r : Fin k,
              let a0 := (uCoeffW0 r (ch.take (r.val + 2)) (pref.take (ch.getD (r.val + 1) 0)) ⟨0, by omega⟩).1
              let b0 := (uCoeffW0 r (ch.take (r.val + 2)) (pref.take (ch.getD (r.val + 1) 0)) ⟨0, by omega⟩).2
              let a1 := (uCoeffW0 r (ch.take (r.val + 2)) (pref.take (ch.getD (r.val + 1) 0)) ⟨1, by omega⟩).1
              let b1 := (uCoeffW0 r (ch.take (r.val + 2)) (pref.take (ch.getD (r.val + 1) 0)) ⟨1, by omega⟩).2
              (a1 - w * a0) * (uOf r * uOf r) + (b1 - w * b0) * ((uOf r)⁻¹ * (uOf r)⁻¹)) -
            (s0 * w - y0)
          invLinearRoots cEff constTerm
    have hExtC : ∀ ch pref c1 c2,
        (∀ s ∈ ancC ch pref, stage4SeedDecided modLimbs true c1 s = true) →
        (∀ q v, c1 q = some v → c2 q = some v) →
        targetC ch pref c2 = targetC ch pref c1 := by
      intro ch pref c1 c2 hdec hext
      have hwEq : stage4DecodeSeed modLimbs ofCanonical fallbackOne true c2 (pref.getD (ch.getD 0 0) default) =
          stage4DecodeSeed modLimbs ofCanonical fallbackOne true c1 (pref.getD (ch.getD 0 0) default) :=
        stage4DecodeSeed_eq_of_decided modLimbs ofCanonical fallbackOne true c1 c2 hext _
          (hdec _ (Finset.mem_image.mpr ⟨0, Finset.mem_range.mpr (by omega), rfl⟩))
      have huEq : ∀ r : Fin k,
          stage4DecodeSeed modLimbs ofCanonical fallbackOne true c2 (pref.getD (ch.getD (r.val + 1) 0) default) =
          stage4DecodeSeed modLimbs ofCanonical fallbackOne true c1 (pref.getD (ch.getD (r.val + 1) 0) default) := fun r =>
        stage4DecodeSeed_eq_of_decided modLimbs ofCanonical fallbackOne true c1 c2 hext _
          (hdec _ (Finset.mem_image.mpr ⟨r.val + 1, Finset.mem_range.mpr (by omega), rfl⟩))
      dsimp only [targetC]
      cases yStar (ch.getD 0 0) (pref.take (ch.getD 0 0)) with
      | none => rfl
      | some q =>
          rcases q with ⟨_, _, s0, y0⟩
          dsimp only
          have hSumEq :
              (∑ r : Fin k,
                let a0 := (uCoeffW0 r (ch.take (r.val + 2)) (pref.take (ch.getD (r.val + 1) 0)) ⟨0, by omega⟩).1
                let b0 := (uCoeffW0 r (ch.take (r.val + 2)) (pref.take (ch.getD (r.val + 1) 0)) ⟨0, by omega⟩).2
                let a1 := (uCoeffW0 r (ch.take (r.val + 2)) (pref.take (ch.getD (r.val + 1) 0)) ⟨1, by omega⟩).1
                let b1 := (uCoeffW0 r (ch.take (r.val + 2)) (pref.take (ch.getD (r.val + 1) 0)) ⟨1, by omega⟩).2
                (a1 - stage4DecodeSeed modLimbs ofCanonical fallbackOne true c2 (pref.getD (ch.getD 0 0) default) * a0) *
                  (stage4DecodeSeed modLimbs ofCanonical fallbackOne true c2 (pref.getD (ch.getD (r.val + 1) 0) default) *
                   stage4DecodeSeed modLimbs ofCanonical fallbackOne true c2 (pref.getD (ch.getD (r.val + 1) 0) default)) +
                (b1 - stage4DecodeSeed modLimbs ofCanonical fallbackOne true c2 (pref.getD (ch.getD 0 0) default) * b0) *
                  ((stage4DecodeSeed modLimbs ofCanonical fallbackOne true c2 (pref.getD (ch.getD (r.val + 1) 0) default))⁻¹ *
                   (stage4DecodeSeed modLimbs ofCanonical fallbackOne true c2 (pref.getD (ch.getD (r.val + 1) 0) default))⁻¹)) =
              (∑ r : Fin k,
                let a0 := (uCoeffW0 r (ch.take (r.val + 2)) (pref.take (ch.getD (r.val + 1) 0)) ⟨0, by omega⟩).1
                let b0 := (uCoeffW0 r (ch.take (r.val + 2)) (pref.take (ch.getD (r.val + 1) 0)) ⟨0, by omega⟩).2
                let a1 := (uCoeffW0 r (ch.take (r.val + 2)) (pref.take (ch.getD (r.val + 1) 0)) ⟨1, by omega⟩).1
                let b1 := (uCoeffW0 r (ch.take (r.val + 2)) (pref.take (ch.getD (r.val + 1) 0)) ⟨1, by omega⟩).2
                (a1 - stage4DecodeSeed modLimbs ofCanonical fallbackOne true c1 (pref.getD (ch.getD 0 0) default) * a0) *
                  (stage4DecodeSeed modLimbs ofCanonical fallbackOne true c1 (pref.getD (ch.getD (r.val + 1) 0) default) *
                   stage4DecodeSeed modLimbs ofCanonical fallbackOne true c1 (pref.getD (ch.getD (r.val + 1) 0) default)) +
                (b1 - stage4DecodeSeed modLimbs ofCanonical fallbackOne true c1 (pref.getD (ch.getD 0 0) default) * b0) *
                  ((stage4DecodeSeed modLimbs ofCanonical fallbackOne true c1 (pref.getD (ch.getD (r.val + 1) 0) default))⁻¹ *
                   (stage4DecodeSeed modLimbs ofCanonical fallbackOne true c1 (pref.getD (ch.getD (r.val + 1) 0) default))⁻¹)) := by
            refine Finset.sum_congr rfl fun r _ => ?_; rw [hwEq, huEq r]
          rw [hSumEq, hwEq]
    have hCh := sum_chain_threeCase_le modLimbs ofCanonical fallbackZero false
      H.hMod H.hof H.hBound H.h254 H.h3 H.hQ H.hQG H.hNmax cNum cDen cFP hcDen hSumDup hFPInt
      H.hUniqC (fun ch => ch.getLastD 0) (fun ch v => stage4OkC decode (ch.getLastD 0) ch v)
      (fun ch v hok => by
        dsimp only [stage4OkC, stage4SlotC] at hok ⊢
        cases hd : decode v with
        | none => simp [hd] at hok
        | some sp => simp only [hd, Bool.and_eq_true, beq_iff_eq] at hok; simp [hok.1.2, hok.1.1])
      H.hKeyC ancC (k + 1) hCardAncC targetC 1
      (fun ch pref cA => by
        dsimp only [targetC]
        cases yStar (ch.getD 0 0) (pref.take (ch.getD 0 0)) with
        | none => simp
        | some q => rcases q with ⟨_, _, s0, y0⟩; exact card_invLinearRoots_le_one _ _)
      hExtC
      (fun ch ω v => ∃ sp rU vComb s0 y0, decode v = some sp ∧
        yStar sp.wSlot (ω.take sp.wSlot) = some (rU, vComb, s0, y0) ∧ sp.c ≠ 0 ∧
        (let cEff := cCoeffW ch (ω.take (ch.getLastD 0)) ⟨1, by omega⟩ -
            sp.w * cCoeffW ch (ω.take (ch.getLastD 0)) ⟨0, by omega⟩
         cEff ≠ 0 ∧
         cEff * sp.c⁻¹ +
           ((∑ r : Fin k,
              let a0 := (uCoeffW0 r (sp.chainThroughU r) (ω.take (sp.uSlots r)) ⟨0, by omega⟩).1
              let b0 := (uCoeffW0 r (sp.chainThroughU r) (ω.take (sp.uSlots r)) ⟨0, by omega⟩).2
              let a1 := (uCoeffW0 r (sp.chainThroughU r) (ω.take (sp.uSlots r)) ⟨1, by omega⟩).1
              let b1 := (uCoeffW0 r (sp.chainThroughU r) (ω.take (sp.uSlots r)) ⟨1, by omega⟩).2
              (a1 - sp.w * a0) * (sp.us r * sp.us r) + (b1 - sp.w * b0) * ((sp.us r)⁻¹ * (sp.us r)⁻¹)) -
            (s0 * sp.w - y0)) = 0))
      (by
        intro ω ch v hLen hlt hRun hok ⟨sp, rU, vComb, s0, y0, hd, hy, hcNe0, hcEffNe, heq⟩
        obtain ⟨spT, hdT, _, _, _, _, _, _, hTraceW, hTraceU, hTraceC⟩ := H.hTrace ω v hLen hRun
        have hspEq : spT = sp := Option.some.inj (hdT.symm.trans hd)
        rcases hspEq with rfl
        dsimp only [stage4OkC] at hok
        simp only [hd, Bool.and_eq_true, beq_iff_eq] at hok
        have hChEq : spT.chainThroughC = ch := hok.2
        have hbEq : ch.getLastD 0 = spT.cSlot := hok.1.1.symm
        have hOrd := listStrictlyInc_slotsThroughC_imp_uSlots_lt spT hok.1.2
        obtain ⟨hcEq, hcDec, hcNotExp⟩ := hTraceC hok.1.2
        have hget0 : ch.getD 0 0 = spT.wSlot := by
          rw [← hChEq, List.getD_eq_getElem?_getD,
            List.getElem?_eq_getElem (by rw [chainThroughC_length]; omega), Option.getD_some]
          rfl
        have hgetU : ∀ r : Fin k, ch.getD (r.val + 1) 0 = spT.uSlots r := fun r => by
          rw [← hChEq, List.getD_eq_getElem?_getD,
            List.getElem?_eq_getElem (by rw [chainThroughC_length]; omega),
            Option.getD_some, chainThroughC_getElem_u]
        have hwLtC : spT.wSlot < spT.cSlot := lt_trans (hOrd.1 ⟨0, hk1⟩) (hOrd.2.2.1 ⟨0, hk1⟩)
        have hTakeW : (ω.take (ch.getLastD 0)).take (ch.getD 0 0) = ω.take spT.wSlot := by
          rw [hbEq, hget0, List.take_take, Nat.min_eq_left (Nat.le_of_lt hwLtC)]
        have hSeedW : (ω.take (ch.getLastD 0)).getD (ch.getD 0 0) default = ω.getD spT.wSlot default := by
          rw [hbEq, hget0, List.getD_eq_getElem?_getD, List.getElem?_take_of_lt hwLtC, List.getD_eq_getElem?_getD]
        have hTakeU : ∀ r : Fin k, (ω.take (ch.getLastD 0)).take (ch.getD (r.val + 1) 0) = ω.take (spT.uSlots r) := fun r => by
          rw [hbEq, hgetU r, List.take_take, Nat.min_eq_left (Nat.le_of_lt (hOrd.2.2.1 r))]
        have hSeedU : ∀ r : Fin k, (ω.take (ch.getLastD 0)).getD (ch.getD (r.val + 1) 0) default = ω.getD (spT.uSlots r) default := fun r => by
          rw [hbEq, hgetU r, List.getD_eq_getElem?_getD, List.getElem?_take_of_lt (hOrd.2.2.1 r), List.getD_eq_getElem?_getD]
        refine ⟨hbEq.symm ▸ hcNotExp, ?_, hbEq.symm ▸ hcDec, ?_⟩
        · intro s hs
          rcases Finset.mem_image.mp hs with ⟨t, ht, rfl⟩
          have htLt : t < k + 1 := Finset.mem_range.mp ht
          cases t with
          | zero => rw [hSeedW]; exact (hTraceW hOrd.2.2.2.2).2.1
          | succ t' =>
              let r : Fin k := ⟨t', by omega⟩
              have hrEq : t' + 1 = r.val + 1 := rfl
              rw [hrEq, hSeedU r]; exact (hTraceU r (hOrd.2.2.2.1 r)).2.1
        · dsimp only [targetC]
          rw [hTakeW, hget0, hy]
          dsimp only
          have hwDecEq : stage4DecodeSeed modLimbs ofCanonical fallbackOne true
              (detEval (fun _ d => d) default ω progDet ∅ (fun _ => none) #[]).2.1
              ((ω.take (ch.getLastD 0)).getD spT.wSlot default) = spT.w := by
            rw [← hget0, hSeedW]; exact (hTraceW hOrd.2.2.2.2).1.symm
          have huDecEq : ∀ r : Fin k, stage4DecodeSeed modLimbs ofCanonical fallbackOne true
              (detEval (fun _ d => d) default ω progDet ∅ (fun _ => none) #[]).2.1
              ((ω.take (ch.getLastD 0)).getD (ch.getD (r.val + 1) 0) default) = spT.us r := fun r => by
            rw [hSeedU r]; exact (hTraceU r (hOrd.2.2.2.1 r)).1.symm
          rw [hwDecEq]
          have hSumEq :
              (∑ r : Fin k,
                let a0 := (uCoeffW0 r (ch.take (r.val + 2)) ((ω.take (ch.getLastD 0)).take (ch.getD (r.val + 1) 0)) ⟨0, by omega⟩).1
                let b0 := (uCoeffW0 r (ch.take (r.val + 2)) ((ω.take (ch.getLastD 0)).take (ch.getD (r.val + 1) 0)) ⟨0, by omega⟩).2
                let a1 := (uCoeffW0 r (ch.take (r.val + 2)) ((ω.take (ch.getLastD 0)).take (ch.getD (r.val + 1) 0)) ⟨1, by omega⟩).1
                let b1 := (uCoeffW0 r (ch.take (r.val + 2)) ((ω.take (ch.getLastD 0)).take (ch.getD (r.val + 1) 0)) ⟨1, by omega⟩).2
                (a1 - spT.w * a0) *
                  (stage4DecodeSeed modLimbs ofCanonical fallbackOne true
                    (detEval (fun _ d => d) default ω progDet ∅ (fun _ => none) #[]).2.1
                    ((ω.take (ch.getLastD 0)).getD (ch.getD (r.val + 1) 0) default) *
                   stage4DecodeSeed modLimbs ofCanonical fallbackOne true
                    (detEval (fun _ d => d) default ω progDet ∅ (fun _ => none) #[]).2.1
                    ((ω.take (ch.getLastD 0)).getD (ch.getD (r.val + 1) 0) default)) +
                (b1 - spT.w * b0) *
                  ((stage4DecodeSeed modLimbs ofCanonical fallbackOne true
                    (detEval (fun _ d => d) default ω progDet ∅ (fun _ => none) #[]).2.1
                    ((ω.take (ch.getLastD 0)).getD (ch.getD (r.val + 1) 0) default))⁻¹ *
                   (stage4DecodeSeed modLimbs ofCanonical fallbackOne true
                    (detEval (fun _ d => d) default ω progDet ∅ (fun _ => none) #[]).2.1
                    ((ω.take (ch.getLastD 0)).getD (ch.getD (r.val + 1) 0) default))⁻¹)) =
              (∑ r : Fin k,
                let a0 := (uCoeffW0 r (spT.chainThroughU r) (ω.take (spT.uSlots r)) ⟨0, by omega⟩).1
                let b0 := (uCoeffW0 r (spT.chainThroughU r) (ω.take (spT.uSlots r)) ⟨0, by omega⟩).2
                let a1 := (uCoeffW0 r (spT.chainThroughU r) (ω.take (spT.uSlots r)) ⟨1, by omega⟩).1
                let b1 := (uCoeffW0 r (spT.chainThroughU r) (ω.take (spT.uSlots r)) ⟨1, by omega⟩).2
                (a1 - spT.w * a0) * (spT.us r * spT.us r) + (b1 - spT.w * b0) * ((spT.us r)⁻¹ * (spT.us r)⁻¹)) := by
            refine Finset.sum_congr rfl fun r _ => ?_
            have hTakeChR : ch.take (r.val + 2) = spT.chainThroughU r := by
              rw [← hChEq]; exact chainThroughC_take_u spT r
            rw [hTakeChR, hTakeU r, huDecEq r]
          rw [hSumEq, hbEq, ← hcEq, ← hbEq]
          exact mem_invLinearRoots hcEffNe hcNe0 heq)
    refine hCh.trans_eq ?_
    congr 1; congr 1; push_cast; ring
  have hBoundU :
      Pr{let ω ← sampleList (Ans := Digest32) N_max}[EU_W ω] ≤
      (((17 * cNum + cNum * k + cDen * (cFP + 1)) * Q +
        (17 * cEnd + cEnd * k + cDen * (cFP + 1)) * k : Nat) : ℝ≥0∞) /
        (((3 * cDen : Nat) : ℝ≥0∞) * ((FieldModel.modulus F - 1 : Nat) : ℝ≥0∞)) := by
    let ancU : List Nat → List Digest32 → Finset Digest32 := fun ch pref =>
      (Finset.range (min (ch.length - 1) k)).image fun t => pref.getD (ch.getD t 0) default
    have hCardAncU : ∀ ch pref, (ancU ch pref).card ≤ k := fun ch pref =>
      (Finset.card_image_le).trans (by rw [Finset.card_range]; exact Nat.min_le_right _ _)
    let targetU : List Nat → List Digest32 → Sha256ROSpec.QueryCache → Finset F := fun ch pref cA =>
      if h : 2 ≤ ch.length ∧ ch.length - 2 < k then
        let r : Fin k := ⟨ch.length - 2, h.2⟩
        let bw := ch.getD 0 0
        match yStar bw (pref.take bw) with
        | none => ∅
        | some (_, _, s0, y0) =>
            let w := stage4DecodeSeed modLimbs ofCanonical fallbackOne true cA (pref.getD bw default)
            let a0 := (uCoeffW0 r ch pref ⟨0, by omega⟩).1
            let b0 := (uCoeffW0 r ch pref ⟨0, by omega⟩).2
            let a1 := (uCoeffW0 r ch pref ⟨1, by omega⟩).1
            let b1 := (uCoeffW0 r ch pref ⟨1, by omega⟩).2
            if (a1 - w * a0) ≠ 0 ∨ (b1 - w * b0) ≠ 0 then
              let uOf : Fin k → F := fun i =>
                stage4DecodeSeed modLimbs ofCanonical fallbackOne true cA (pref.getD (ch.getD (i.val + 1) 0) default)
              let constTerm : F :=
                (∑ i : Fin k, if i.val < r.val then
                  let ai0 := (uCoeffW0 i (ch.take (i.val + 2)) (pref.take (ch.getD (i.val + 1) 0)) ⟨0, by omega⟩).1
                  let bi0 := (uCoeffW0 i (ch.take (i.val + 2)) (pref.take (ch.getD (i.val + 1) 0)) ⟨0, by omega⟩).2
                  let ai1 := (uCoeffW0 i (ch.take (i.val + 2)) (pref.take (ch.getD (i.val + 1) 0)) ⟨1, by omega⟩).1
                  let bi1 := (uCoeffW0 i (ch.take (i.val + 2)) (pref.take (ch.getD (i.val + 1) 0)) ⟨1, by omega⟩).2
                  (ai1 - w * ai0) * (uOf i * uOf i) + (bi1 - w * bi0) * ((uOf i)⁻¹ * (uOf i)⁻¹)
                 else 0) -
                (s0 * w - y0)
              laurentRoots (a1 - w * a0) (b1 - w * b0) constTerm
            else ∅
      else ∅
    have hCardTU : ∀ ch pref cA, (targetU ch pref cA).card ≤ 4 := fun ch pref cA => by
      dsimp only [targetU]
      by_cases h : 2 ≤ ch.length ∧ ch.length - 2 < k
      · rw [dite_eq_left h]
        cases yStar (ch.getD 0 0) (pref.take (ch.getD 0 0)) with
        | none => simp
        | some q =>
            rcases q with ⟨_, _, s0, y0⟩
            dsimp only
            split_ifs with hnz
            · exact card_laurentRoots_le_four _ _ _ (by tauto)
            · simp
      · rw [dite_eq_right h]; simp
    have hExtU : ∀ ch pref c1 c2,
        (∀ s ∈ ancU ch pref, stage4SeedDecided modLimbs true c1 s = true) →
        (∀ q v, c1 q = some v → c2 q = some v) →
        targetU ch pref c2 = targetU ch pref c1 := by
      intro ch pref c1 c2 hdec hext
      dsimp only [targetU]
      by_cases h : 2 ≤ ch.length ∧ ch.length - 2 < k
      · rw [dite_eq_left h, dite_eq_left h]
        have hMinEq : min (ch.length - 1) k = ch.length - 1 := Nat.min_eq_left (by omega)
        have hwEq : stage4DecodeSeed modLimbs ofCanonical fallbackOne true c2 (pref.getD (ch.getD 0 0) default) =
            stage4DecodeSeed modLimbs ofCanonical fallbackOne true c1 (pref.getD (ch.getD 0 0) default) :=
          stage4DecodeSeed_eq_of_decided modLimbs ofCanonical fallbackOne true c1 c2 hext _
            (hdec _ (Finset.mem_image.mpr ⟨0, Finset.mem_range.mpr (by rw [hMinEq]; omega), rfl⟩))
        have huEq : ∀ i : Fin k, i.val < ch.length - 2 →
            stage4DecodeSeed modLimbs ofCanonical fallbackOne true c2 (pref.getD (ch.getD (i.val + 1) 0) default) =
            stage4DecodeSeed modLimbs ofCanonical fallbackOne true c1 (pref.getD (ch.getD (i.val + 1) 0) default) := fun i hi =>
          stage4DecodeSeed_eq_of_decided modLimbs ofCanonical fallbackOne true c1 c2 hext _
            (hdec _ (Finset.mem_image.mpr ⟨i.val + 1, Finset.mem_range.mpr (by rw [hMinEq]; omega), rfl⟩))
        cases yStar (ch.getD 0 0) (pref.take (ch.getD 0 0)) with
        | none => rfl
        | some q =>
            rcases q with ⟨_, _, s0, y0⟩
            dsimp only
            rw [hwEq]
            by_cases hnz :
                (uCoeffW0 ⟨ch.length - 2, h.2⟩ ch pref ⟨1, by omega⟩).1 -
                  stage4DecodeSeed modLimbs ofCanonical fallbackOne true c1 (pref.getD (ch.getD 0 0) default) *
                    (uCoeffW0 ⟨ch.length - 2, h.2⟩ ch pref ⟨0, by omega⟩).1 ≠ 0 ∨
                (uCoeffW0 ⟨ch.length - 2, h.2⟩ ch pref ⟨1, by omega⟩).2 -
                  stage4DecodeSeed modLimbs ofCanonical fallbackOne true c1 (pref.getD (ch.getD 0 0) default) *
                    (uCoeffW0 ⟨ch.length - 2, h.2⟩ ch pref ⟨0, by omega⟩).2 ≠ 0
            · rw [ite_eq_left hnz, ite_eq_left hnz]
              apply congrArg (laurentRoots _ _)
              have hSumEq :
                  (∑ i : Fin k, if i.val < ch.length - 2 then
                    let ai0 := (uCoeffW0 i (ch.take (i.val + 2)) (pref.take (ch.getD (i.val + 1) 0)) ⟨0, by omega⟩).1
                    let bi0 := (uCoeffW0 i (ch.take (i.val + 2)) (pref.take (ch.getD (i.val + 1) 0)) ⟨0, by omega⟩).2
                    let ai1 := (uCoeffW0 i (ch.take (i.val + 2)) (pref.take (ch.getD (i.val + 1) 0)) ⟨1, by omega⟩).1
                    let bi1 := (uCoeffW0 i (ch.take (i.val + 2)) (pref.take (ch.getD (i.val + 1) 0)) ⟨1, by omega⟩).2
                    (ai1 - stage4DecodeSeed modLimbs ofCanonical fallbackOne true c1 (pref.getD (ch.getD 0 0) default) * ai0) *
                      (stage4DecodeSeed modLimbs ofCanonical fallbackOne true c2 (pref.getD (ch.getD (i.val + 1) 0) default) *
                       stage4DecodeSeed modLimbs ofCanonical fallbackOne true c2 (pref.getD (ch.getD (i.val + 1) 0) default)) +
                    (bi1 - stage4DecodeSeed modLimbs ofCanonical fallbackOne true c1 (pref.getD (ch.getD 0 0) default) * bi0) *
                      ((stage4DecodeSeed modLimbs ofCanonical fallbackOne true c2 (pref.getD (ch.getD (i.val + 1) 0) default))⁻¹ *
                       (stage4DecodeSeed modLimbs ofCanonical fallbackOne true c2 (pref.getD (ch.getD (i.val + 1) 0) default))⁻¹)
                   else 0) =
                  (∑ i : Fin k, if i.val < ch.length - 2 then
                    let ai0 := (uCoeffW0 i (ch.take (i.val + 2)) (pref.take (ch.getD (i.val + 1) 0)) ⟨0, by omega⟩).1
                    let bi0 := (uCoeffW0 i (ch.take (i.val + 2)) (pref.take (ch.getD (i.val + 1) 0)) ⟨0, by omega⟩).2
                    let ai1 := (uCoeffW0 i (ch.take (i.val + 2)) (pref.take (ch.getD (i.val + 1) 0)) ⟨1, by omega⟩).1
                    let bi1 := (uCoeffW0 i (ch.take (i.val + 2)) (pref.take (ch.getD (i.val + 1) 0)) ⟨1, by omega⟩).2
                    (ai1 - stage4DecodeSeed modLimbs ofCanonical fallbackOne true c1 (pref.getD (ch.getD 0 0) default) * ai0) *
                      (stage4DecodeSeed modLimbs ofCanonical fallbackOne true c1 (pref.getD (ch.getD (i.val + 1) 0) default) *
                       stage4DecodeSeed modLimbs ofCanonical fallbackOne true c1 (pref.getD (ch.getD (i.val + 1) 0) default)) +
                    (bi1 - stage4DecodeSeed modLimbs ofCanonical fallbackOne true c1 (pref.getD (ch.getD 0 0) default) * bi0) *
                      ((stage4DecodeSeed modLimbs ofCanonical fallbackOne true c1 (pref.getD (ch.getD (i.val + 1) 0) default))⁻¹ *
                       (stage4DecodeSeed modLimbs ofCanonical fallbackOne true c1 (pref.getD (ch.getD (i.val + 1) 0) default))⁻¹)
                   else 0) := by
                refine Finset.sum_congr rfl fun i _ => ?_
                split_ifs with hi
                · rw [huEq i hi]
                · rfl
              rw [hSumEq]
            · rw [ite_eq_right hnz, ite_eq_right hnz]
      · rw [dite_eq_right h, dite_eq_right h]
    have hAllU := sum_allU_threeCase_le modLimbs ofCanonical fallbackOne true
      H.hMod H.hof H.hBound H.h254 H.h3 decode H.hQ H.hQG H.hQle H.hNmax
      cNum cEnd cDen cFP hcDen hRangeDup hEndDup hFPInt H.hUniqU H.hKeyAllU
      ancU k hCardAncU targetU 4 4 hCardTU
      (fun _ _ _ _ _ _ _ _ _ _ _ cA => hCardTU _ _ cA) hExtU
      (fun r ch ω v => ∃ sp rU vComb s0 y0, decode v = some sp ∧
        yStar sp.wSlot (ω.take sp.wSlot) = some (rU, vComb, s0, y0) ∧
        (let a0 := (uCoeffW0 r ch (ω.take (ch.getLastD 0)) ⟨0, by omega⟩).1
         let b0 := (uCoeffW0 r ch (ω.take (ch.getLastD 0)) ⟨0, by omega⟩).2
         let a1 := (uCoeffW0 r ch (ω.take (ch.getLastD 0)) ⟨1, by omega⟩).1
         let b1 := (uCoeffW0 r ch (ω.take (ch.getLastD 0)) ⟨1, by omega⟩).2
         ((a1 - sp.w * a0) ≠ 0 ∨ (b1 - sp.w * b0) ≠ 0) ∧
         (a1 - sp.w * a0) * (sp.us r * sp.us r) + (b1 - sp.w * b0) * ((sp.us r)⁻¹ * (sp.us r)⁻¹) +
           ((∑ i : Fin k, if i.val < r.val then
               let ai0 := (uCoeffW0 i (sp.chainThroughU i) (ω.take (sp.uSlots i)) ⟨0, by omega⟩).1
               let bi0 := (uCoeffW0 i (sp.chainThroughU i) (ω.take (sp.uSlots i)) ⟨0, by omega⟩).2
               let ai1 := (uCoeffW0 i (sp.chainThroughU i) (ω.take (sp.uSlots i)) ⟨1, by omega⟩).1
               let bi1 := (uCoeffW0 i (sp.chainThroughU i) (ω.take (sp.uSlots i)) ⟨1, by omega⟩).2
               (ai1 - sp.w * ai0) * (sp.us i * sp.us i) + (bi1 - sp.w * bi0) * ((sp.us i)⁻¹ * (sp.us i)⁻¹)
             else 0) -
            (s0 * sp.w - y0)) = 0))
      (by
        intro ω r ch v hLen hlt hRun hok ⟨sp, rU, vComb, s0, y0, hd, hy, hnz, heq⟩
        obtain ⟨spT, hdT, _, _, husNe, _, _, _, hTraceW, hTraceU, _⟩ := H.hTrace ω v hLen hRun
        have hspEq : spT = sp := Option.some.inj (hdT.symm.trans hd)
        rcases hspEq with rfl
        dsimp only [stage4OkU] at hok
        simp only [hd, Bool.and_eq_true, beq_iff_eq] at hok
        have hChEq : spT.chainThroughU r = ch := hok.2
        have hCl : ch.length = r.val + 2 := by rw [← hChEq, chainThroughU_length]
        have hbEq : ch.getLastD 0 = spT.uSlots r := hok.1.1.symm
        have hOrd := listStrictlyInc_slotsThroughU_imp_lt spT r hok.1.2
        have hIncW : listStrictlyInc spT.slotsThroughW = true :=
          listStrictlyInc_append_left _ _ hok.1.2
        have hIncULe : ∀ i : Fin k, i.val ≤ r.val → listStrictlyInc (spT.slotsThroughU i) = true := fun i hi => by
          have hMapEq : (List.finRange (r.val + 1)).map (fun t => spT.uSlots ⟨t.val, by omega⟩) =
              (List.finRange (i.val + 1)).map (fun t => spT.uSlots ⟨t.val, by omega⟩) ++
              ((List.finRange (r.val + 1)).drop (i.val + 1)).map (fun t => spT.uSlots ⟨t.val, by omega⟩) := by
            apply List.ext_getElem
            · simp; omega
            · intro idx h1 h2
              by_cases hlt' : idx < i.val + 1
              · rw [List.getElem_append_left (by simp; omega)]; simp
              · rw [List.getElem_append_right (by simp; omega)]
                simp only [List.length_map, List.length_finRange, List.getElem_map, List.getElem_finRange, List.getElem_drop]
                exact congrArg spT.uSlots (Fin.ext (by simp; omega))
          have hSplit : spT.slotsThroughU r =
              spT.slotsThroughU i ++ ((List.finRange (r.val + 1)).drop (i.val + 1)).map (fun t => spT.uSlots ⟨t.val, by omega⟩) := by
            dsimp only [DecodedStage4.slotsThroughU]; rw [hMapEq, List.append_assoc]
          rw [hSplit] at hok
          exact listStrictlyInc_append_left _ _ hok.1.2
        have hget0 : ch.getD 0 0 = spT.wSlot := by
          rw [← hChEq, List.getD_eq_getElem?_getD,
            List.getElem?_eq_getElem (by rw [chainThroughU_length]; omega), Option.getD_some]
          rfl
        have hgetU : ∀ i : Fin k, i.val ≤ r.val → ch.getD (i.val + 1) 0 = spT.uSlots i := fun i hi => by
          rw [← hChEq, List.getD_eq_getElem?_getD,
            List.getElem?_eq_getElem (by rw [chainThroughU_length]; omega),
            Option.getD_some, chainThroughU_getElem_succ spT r i.val hi]
        have hTakeW : (ω.take (ch.getLastD 0)).take (ch.getD 0 0) = ω.take spT.wSlot := by
          rw [hbEq, hget0, List.take_take, Nat.min_eq_left (Nat.le_of_lt (hOrd.1 r le_rfl))]
        have hSeedW : (ω.take (ch.getLastD 0)).getD (ch.getD 0 0) default = ω.getD spT.wSlot default := by
          rw [hbEq, hget0, List.getD_eq_getElem?_getD, List.getElem?_take_of_lt (hOrd.1 r le_rfl), List.getD_eq_getElem?_getD]
        have hTakeU : ∀ i : Fin k, i.val < r.val →
            (ω.take (ch.getLastD 0)).take (ch.getD (i.val + 1) 0) = ω.take (spT.uSlots i) := fun i hi => by
          rw [hbEq, hgetU i (Nat.le_of_lt hi), List.take_take, Nat.min_eq_left (Nat.le_of_lt (hOrd.2 i r hi le_rfl))]
        have hSeedU : ∀ i : Fin k, i.val < r.val →
            (ω.take (ch.getLastD 0)).getD (ch.getD (i.val + 1) 0) default = ω.getD (spT.uSlots i) default := fun i hi => by
          rw [hbEq, hgetU i (Nat.le_of_lt hi), List.getD_eq_getElem?_getD,
            List.getElem?_take_of_lt (hOrd.2 i r hi le_rfl), List.getD_eq_getElem?_getD]
        obtain ⟨huEqR, huDecR, huNotExpR⟩ := hTraceU r hok.1.2
        refine ⟨hCl, hbEq.symm ▸ huNotExpR, ?_, hbEq.symm ▸ huDecR, ?_⟩
        · intro s hs
          rcases Finset.mem_image.mp hs with ⟨t, ht, rfl⟩
          have htLt : t < r.val + 1 := by
            have := Finset.mem_range.mp ht
            have hmin := Nat.min_le_left (ch.length - 1) k
            omega
          cases t with
          | zero => rw [hSeedW]; exact (hTraceW hIncW).2.1
          | succ t' =>
              let i : Fin k := ⟨t', by omega⟩
              have hiEq : t' + 1 = i.val + 1 := rfl
              rw [hiEq, hSeedU i (by dsimp only [i]; omega)]
              exact (hTraceU i (hIncULe i (by dsimp only [i]; omega))).2.1
        · dsimp only [targetU]
          have hcond : 2 ≤ ch.length ∧ ch.length - 2 < k := ⟨by omega, by omega⟩
          rw [dite_eq_left hcond]
          have hrFin : (⟨ch.length - 2, hcond.2⟩ : Fin k) = r := Fin.ext (by dsimp; omega)
          have hTakeW' : (ω.take (ch.getLastD 0)).take (ch.getD 0 0) = ω.take spT.wSlot := hTakeW
          rw [hTakeW', hget0, hy]
          dsimp only
          have hwDecEq : stage4DecodeSeed modLimbs ofCanonical fallbackOne true
              (detEval (fun _ d => d) default ω progDet ∅ (fun _ => none) #[]).2.1
              ((ω.take (ch.getLastD 0)).getD spT.wSlot default) = spT.w := by
            rw [← hget0, hSeedW]; exact (hTraceW hIncW).1.symm
          have huDecEq : ∀ i : Fin k, i.val < r.val → stage4DecodeSeed modLimbs ofCanonical fallbackOne true
              (detEval (fun _ d => d) default ω progDet ∅ (fun _ => none) #[]).2.1
              ((ω.take (ch.getLastD 0)).getD (ch.getD (i.val + 1) 0) default) = spT.us i := fun i hi => by
            rw [hSeedU i hi]; exact (hTraceU i (hIncULe i (Nat.le_of_lt hi))).1.symm
          rw [hwDecEq]
          have hCoeffsEq : ∀ idx, uCoeffW0 ⟨ch.length - 2, hcond.2⟩ ch (ω.take (ch.getLastD 0)) idx =
              uCoeffW0 r ch (ω.take (ch.getLastD 0)) idx := fun idx => by cases hrFin; rfl
          rw [hCoeffsEq ⟨0, by omega⟩, hCoeffsEq ⟨1, by omega⟩, ite_eq_left hnz]
          have hSumEq :
              (∑ i : Fin k, if i.val < ch.length - 2 then
                let ai0 := (uCoeffW0 i (ch.take (i.val + 2)) ((ω.take (ch.getLastD 0)).take (ch.getD (i.val + 1) 0)) ⟨0, by omega⟩).1
                let bi0 := (uCoeffW0 i (ch.take (i.val + 2)) ((ω.take (ch.getLastD 0)).take (ch.getD (i.val + 1) 0)) ⟨0, by omega⟩).2
                let ai1 := (uCoeffW0 i (ch.take (i.val + 2)) ((ω.take (ch.getLastD 0)).take (ch.getD (i.val + 1) 0)) ⟨1, by omega⟩).1
                let bi1 := (uCoeffW0 i (ch.take (i.val + 2)) ((ω.take (ch.getLastD 0)).take (ch.getD (i.val + 1) 0)) ⟨1, by omega⟩).2
                (ai1 - spT.w * ai0) *
                  (stage4DecodeSeed modLimbs ofCanonical fallbackOne true
                    (detEval (fun _ d => d) default ω progDet ∅ (fun _ => none) #[]).2.1
                    ((ω.take (ch.getLastD 0)).getD (ch.getD (i.val + 1) 0) default) *
                   stage4DecodeSeed modLimbs ofCanonical fallbackOne true
                    (detEval (fun _ d => d) default ω progDet ∅ (fun _ => none) #[]).2.1
                    ((ω.take (ch.getLastD 0)).getD (ch.getD (i.val + 1) 0) default)) +
                (bi1 - spT.w * bi0) *
                  ((stage4DecodeSeed modLimbs ofCanonical fallbackOne true
                    (detEval (fun _ d => d) default ω progDet ∅ (fun _ => none) #[]).2.1
                    ((ω.take (ch.getLastD 0)).getD (ch.getD (i.val + 1) 0) default))⁻¹ *
                   (stage4DecodeSeed modLimbs ofCanonical fallbackOne true
                    (detEval (fun _ d => d) default ω progDet ∅ (fun _ => none) #[]).2.1
                    ((ω.take (ch.getLastD 0)).getD (ch.getD (i.val + 1) 0) default))⁻¹)
               else 0) =
              (∑ i : Fin k, if i.val < r.val then
                let ai0 := (uCoeffW0 i (spT.chainThroughU i) (ω.take (spT.uSlots i)) ⟨0, by omega⟩).1
                let bi0 := (uCoeffW0 i (spT.chainThroughU i) (ω.take (spT.uSlots i)) ⟨0, by omega⟩).2
                let ai1 := (uCoeffW0 i (spT.chainThroughU i) (ω.take (spT.uSlots i)) ⟨1, by omega⟩).1
                let bi1 := (uCoeffW0 i (spT.chainThroughU i) (ω.take (spT.uSlots i)) ⟨1, by omega⟩).2
                (ai1 - spT.w * ai0) * (spT.us i * spT.us i) + (bi1 - spT.w * bi0) * ((spT.us i)⁻¹ * (spT.us i)⁻¹)
               else 0) := by
            refine Finset.sum_congr rfl fun i _ => ?_
            have hiff : i.val < ch.length - 2 ↔ i.val < r.val := by omega
            by_cases hi : i.val < r.val
            · have hTakeChI : ch.take (i.val + 2) = spT.chainThroughU i := by
                rw [← hChEq]; exact chainThroughU_take_u spT r i (Nat.le_of_lt hi)
              rw [ite_eq_left (hiff.mpr hi), ite_eq_left hi, hTakeChI, hTakeU i hi, huDecEq i hi]
            · rw [ite_eq_right (fun h' => hi (hiff.mp h')), ite_eq_right hi]
          rw [hSumEq, hbEq, ← huEqR, ← hbEq]
          exact mem_laurentRoots (husNe r) heq)
    refine hAllU.trans_eq ?_
    congr 1; push_cast; ring
  -- Combine `hPt`, `hExh`, `hSupToDesc`, `hDescSplit`, `hBoundW`, `hBoundC`, `hBoundU`.
  dsimp only [progDet] at hPt hExh hSupToDesc hDescSplit hBoundW hBoundC hBoundU
  refine (MeasureTheory.lintegral_mono_ae
    (evalDist.ae_of_forall_mem_support _ _ MeasurableSet.of_discrete hPt)).trans ?_
  rw [MeasureTheory.lintegral_add_left Measurable.of_discrete,
    MeasureTheory.lintegral_add_left Measurable.of_discrete]
  have hColl := hSupToDesc.trans (hDescSplit.trans (add_le_add (add_le_add hBoundW hBoundC) hBoundU))
  refine (add_le_add (add_le_add le_rfl hExh) hColl).trans_eq ?_
  rw [add_assoc]
  congr 1
  simp_rw [← ENNReal.add_div]
  congr 1; push_cast; ring

end Stage4ErrAux

/-- Stage-4 `w`-round failure-probability bound under `Stage4TraceHyp` (zero `forbHit` loss). -/
theorem stage4SolveW_fail_le {F POut Full Proj : Type} [FieldModel F] [Fintype F] [DecidableEq F]
    {k Q N_max : Nat}
    {modLimbs : Limbs4} {ofCanonical : Limbs4 → F} {fallbackZero fallbackOne : F}
    {detProver : OracleComp Sha256ROSpec POut}
    {verif : POut → OracleComp Sha256ROSpec (Option (Full × Proj × List ByteArray))}
    {decode : Stage4View Proj → Option (DecodedStage4 F k)}
    (H : Stage4TraceHyp modLimbs ofCanonical fallbackZero fallbackOne detProver verif decode Q N_max)
    (B : Nat) (hB : FieldModel.modulus F - 1 ≤ B) :
    letI : MeasurableSpace (List Digest32) := ⊤
    (∫⁻ ω : List Digest32,
      (match runView (detProver >>= verif) ω with
       | none => 0
       | some v0 =>
           match decode v0 with
           | none => 0
           | some sp0 =>
               if listStrictlyInc sp0.slotsThroughC = true then
                 Pr{let x ← evalPureRew (detProver >>= verif) N_max (stage4SolveW decode B v0)}[x.1 = none]
               else 0)
      ∂𝒟[sampleList (Ans := Digest32) N_max]) ≤
    ((2 * k * (40 + k) + 6 * k + 180 : Nat) : ℝ≥0∞) * (Q + 1 : ℝ≥0∞) /
      ((FieldModel.modulus F - 1 : Nat) : ℝ≥0∞) := by
  have hk1 : 1 ≤ k := H.hk1
  have hk62 : k ≤ 62 := H.hk62
  have hEven1 : 2 ∣ k * (k + 1) := by
    rcases Nat.even_or_odd k with ⟨t, ht⟩ | ⟨t, ht⟩
    · exact ⟨t * (k + 1), by rw [ht]; ring⟩
    · exact ⟨k * (t + 1), by rw [ht]; ring⟩
  have hEven2 : 2 ∣ k * (k - 1) := by
    rcases Nat.even_or_odd k with ⟨t, ht⟩ | ⟨t, ht⟩
    · exact ⟨t * (k - 1), by rw [ht]; ring⟩
    · exact ⟨k * t, by have hsub : k - 1 = 2 * t := (by omega); rw [hsub]; ring⟩
  by_cases hSmall : N_max ≤ 13 * 2 ^ 121
  · -- Branch 1: `N_max ≤ 13 * 2^121` (`cNum = cEnd = 11, cDen = 10, cFP = 1`).
    have hU := Stage4ErrAux.stage4SolveU_fail_sharp_le H 11 11 10 1 (by norm_num)
      (by simpa using Stage4ErrAux.sum_lintegral_two_pow_listDupCount_le_11_10 H.hQle hSmall)
      (by simpa using Stage4ErrAux.sum_lintegral_two_pow_listDupCount_range_le_11_10 H.hQle hSmall)
      (by simpa using Stage4ErrAux.lintegral_two_pow_listDupCount_le_11_10 hSmall)
      (by
        simpa using Stage4ErrAux.lintegral_two_pow_listDupCount_mul_fieldPairs_le_one
          modLimbs ofCanonical H.hMod H.hof H.hBound hSmall)
      B hB
    have hW := Stage4ErrAux.stage4SolveW_extra_sharp_le H 11 11 10 1 (by norm_num)
      (by simpa using Stage4ErrAux.sum_lintegral_two_pow_listDupCount_le_11_10 H.hQle hSmall)
      (by simpa using Stage4ErrAux.sum_lintegral_two_pow_listDupCount_range_le_11_10 H.hQle hSmall)
      (by simpa using Stage4ErrAux.lintegral_two_pow_listDupCount_le_11_10 hSmall)
      (by
        simpa using Stage4ErrAux.lintegral_two_pow_listDupCount_mul_fieldPairs_le_one
          modLimbs ofCanonical H.hMod H.hof H.hBound hSmall)
      B hB
    refine (hW.trans (add_le_add hU le_rfl)).trans ?_
    rw [← ENNReal.add_div]
    have hNumNat :
        ((12 * 11 + 10 * (1 + 1) + 6 * 11 * k +
          3 * (5 * 11 * k + 11 * (k * (k + 1) / 2) + 10 * (1 + 1) * k)) * (Q + 1) +
        2 * ((17 * 11 + 10 * (1 + 1)) * Q + (17 * 11 + 10 * (1 + 1)) * k) +
        3 * ((17 * 11 * (k - 1) + 11 * (k * (k - 1) / 2) + 10 * (1 + 1) * (k - 1)) * Q +
             (17 * 11 + 11 * k + 10 * (1 + 1)) * min (k * (k - 1) / 2) (k * Q))) +
        ((3 * 10 + 9 * 10 + (6 * 11 + 11 * k + 10 * (1 + 1))) * (Q + 1) +
         (17 * 11 + 11 * k + 10 * (1 + 1)) * Q +
         (17 * 11 + 11 * k + 10 * (1 + 1)) * k) ≤
        (3 * 10) * (2 * k * (40 + k) + 6 * k + 180) * (Q + 1) := by
      have hMinLe : min (k * (k - 1) / 2) (k * Q) ≤ k * Q := Nat.min_le_right _ _
      have h2Div1 : 2 * (k * (k + 1) / 2) = k * (k + 1) := Nat.mul_div_cancel' hEven1
      have h2Div2 : 2 * (k * (k - 1) / 2) = k * (k - 1) := Nat.mul_div_cancel' hEven2
      have hStepMin :
          ((12 * 11 + 10 * (1 + 1) + 6 * 11 * k +
            3 * (5 * 11 * k + 11 * (k * (k + 1) / 2) + 10 * (1 + 1) * k)) * (Q + 1) +
          2 * ((17 * 11 + 10 * (1 + 1)) * Q + (17 * 11 + 10 * (1 + 1)) * k) +
          3 * ((17 * 11 * (k - 1) + 11 * (k * (k - 1) / 2) + 10 * (1 + 1) * (k - 1)) * Q +
               (17 * 11 + 11 * k + 10 * (1 + 1)) * min (k * (k - 1) / 2) (k * Q))) +
          ((3 * 10 + 9 * 10 + (6 * 11 + 11 * k + 10 * (1 + 1))) * (Q + 1) +
           (17 * 11 + 11 * k + 10 * (1 + 1)) * Q +
           (17 * 11 + 11 * k + 10 * (1 + 1)) * k) ≤
          ((12 * 11 + 10 * (1 + 1) + 6 * 11 * k +
            3 * (5 * 11 * k + 11 * (k * (k + 1) / 2) + 10 * (1 + 1) * k)) * (Q + 1) +
          2 * ((17 * 11 + 10 * (1 + 1)) * Q + (17 * 11 + 10 * (1 + 1)) * k) +
          3 * ((17 * 11 * (k - 1) + 11 * (k * (k - 1) / 2) + 10 * (1 + 1) * (k - 1)) * Q +
               (17 * 11 + 11 * k + 10 * (1 + 1)) * (k * Q))) +
          ((3 * 10 + 9 * 10 + (6 * 11 + 11 * k + 10 * (1 + 1))) * (Q + 1) +
           (17 * 11 + 11 * k + 10 * (1 + 1)) * Q +
           (17 * 11 + 11 * k + 10 * (1 + 1)) * k) := by gcongr
      have h2Le :
          2 * (((12 * 11 + 10 * (1 + 1) + 6 * 11 * k +
            3 * (5 * 11 * k + 11 * (k * (k + 1) / 2) + 10 * (1 + 1) * k)) * (Q + 1) +
          2 * ((17 * 11 + 10 * (1 + 1)) * Q + (17 * 11 + 10 * (1 + 1)) * k) +
          3 * ((17 * 11 * (k - 1) + 11 * (k * (k - 1) / 2) + 10 * (1 + 1) * (k - 1)) * Q +
               (17 * 11 + 11 * k + 10 * (1 + 1)) * (k * Q))) +
          ((3 * 10 + 9 * 10 + (6 * 11 + 11 * k + 10 * (1 + 1))) * (Q + 1) +
           (17 * 11 + 11 * k + 10 * (1 + 1)) * Q +
           (17 * 11 + 11 * k + 10 * (1 + 1)) * k)) ≤
          2 * ((3 * 10) * (2 * k * (40 + k) + 6 * k + 180) * (Q + 1)) := by
        have hQcoeff : 132 * k * k + 3110 * k + 1958 ≤ 120 * k * k + 5160 * k + 10800 := by nlinarith
        have hCcoeff : 55 * k * k + 1879 * k + 716 ≤ 120 * k * k + 5160 * k + 10800 := by nlinarith
        have hLhsLe :
            2 * (((12 * 11 + 10 * (1 + 1) + 6 * 11 * k +
              3 * (5 * 11 * k + 11 * (k * (k + 1) / 2) + 10 * (1 + 1) * k)) * (Q + 1) +
            2 * ((17 * 11 + 10 * (1 + 1)) * Q + (17 * 11 + 10 * (1 + 1)) * k) +
            3 * ((17 * 11 * (k - 1) + 11 * (k * (k - 1) / 2) + 10 * (1 + 1) * (k - 1)) * Q +
                 (17 * 11 + 11 * k + 10 * (1 + 1)) * (k * Q))) +
            ((3 * 10 + 9 * 10 + (6 * 11 + 11 * k + 10 * (1 + 1))) * (Q + 1) +
             (17 * 11 + 11 * k + 10 * (1 + 1)) * Q +
             (17 * 11 + 11 * k + 10 * (1 + 1)) * k)) ≤
            (132 * k * k + 3110 * k + 1958) * Q + (55 * k * k + 1879 * k + 716) := by
          zify [hk1] at h2Div1 h2Div2 ⊢
          nlinarith
        calc _ ≤ (132 * k * k + 3110 * k + 1958) * Q + (55 * k * k + 1879 * k + 716) := hLhsLe
          _ ≤ (120 * k * k + 5160 * k + 10800) * Q + (120 * k * k + 5160 * k + 10800) := by nlinarith
          _ = 2 * ((3 * 10) * (2 * k * (40 + k) + 6 * k + 180) * (Q + 1)) := by ring
      omega
    calc _ ≤ (((3 * 10) * (2 * k * (40 + k) + 6 * k + 180) * (Q + 1) : Nat) : ℝ≥0∞) /
              (((3 * 10 : Nat) : ℝ≥0∞) * ((FieldModel.modulus F - 1 : Nat) : ℝ≥0∞)) := by
            refine ENNReal.div_le_div_right ?_ _; exact_mod_cast hNumNat
      _ = (((3 * 10 : Nat) : ℝ≥0∞) * (((2 * k * (40 + k) + 6 * k + 180 : Nat) : ℝ≥0∞) * (Q + 1 : ℝ≥0∞))) /
            (((3 * 10 : Nat) : ℝ≥0∞) * ((FieldModel.modulus F - 1 : Nat) : ℝ≥0∞)) := by
            push_cast; congr 1; ring
      _ = ((2 * k * (40 + k) + 6 * k + 180 : Nat) : ℝ≥0∞) * (Q + 1 : ℝ≥0∞) /
            ((FieldModel.modulus F - 1 : Nat) : ℝ≥0∞) :=
            ENNReal.mul_div_mul_left _ _ (by norm_num) (by norm_num)
  · -- Branch 2: `13 * 2^121 < N_max` (`Q ≥ 12 * 2^121` by `H.hGap`; `cNum = 2, cEnd = 3, cDen = 1, cFP = 13`).
    have hQbig : 12 * 2 ^ 121 ≤ Q := by have := H.hGap; omega
    have hU := Stage4ErrAux.stage4SolveU_fail_sharp_le H 2 3 1 13 (by norm_num)
      (by
        simpa only [Nat.cast_ofNat, Nat.cast_one, div_one] using
          sum_lintegral_two_pow_listDupCount_le_two H.hQle H.hNmax H.hGap)
      (by
        simpa only [Nat.cast_ofNat, Nat.cast_one, div_one] using
          Stage4ErrAux.sum_lintegral_two_pow_listDupCount_range_le_two_mul H.hQle H.hNmax H.hGap)
      (by
        simpa only [Nat.cast_ofNat, Nat.cast_one, div_one] using
          lintegral_two_pow_listDupCount_le_three H.hNmax)
      (by
        simpa using Stage4ErrAux.lintegral_two_pow_listDupCount_mul_fieldPairs_le
          modLimbs ofCanonical H.hMod H.hof H.hBound H.hNmax)
      B hB
    have hW := Stage4ErrAux.stage4SolveW_extra_sharp_le H 2 3 1 13 (by norm_num)
      (by
        simpa only [Nat.cast_ofNat, Nat.cast_one, div_one] using
          sum_lintegral_two_pow_listDupCount_le_two H.hQle H.hNmax H.hGap)
      (by
        simpa only [Nat.cast_ofNat, Nat.cast_one, div_one] using
          Stage4ErrAux.sum_lintegral_two_pow_listDupCount_range_le_two_mul H.hQle H.hNmax H.hGap)
      (by
        simpa only [Nat.cast_ofNat, Nat.cast_one, div_one] using
          lintegral_two_pow_listDupCount_le_three H.hNmax)
      (by
        simpa using Stage4ErrAux.lintegral_two_pow_listDupCount_mul_fieldPairs_le
          modLimbs ofCanonical H.hMod H.hof H.hBound H.hNmax)
      B hB
    refine (hW.trans (add_le_add hU le_rfl)).trans ?_
    rw [← ENNReal.add_div]
    have hNumNat :
        ((12 * 2 + 1 * (13 + 1) + 6 * 2 * k +
          3 * (5 * 2 * k + 2 * (k * (k + 1) / 2) + 1 * (13 + 1) * k)) * (Q + 1) +
        2 * ((17 * 2 + 1 * (13 + 1)) * Q + (17 * 3 + 1 * (13 + 1)) * k) +
        3 * ((17 * 2 * (k - 1) + 2 * (k * (k - 1) / 2) + 1 * (13 + 1) * (k - 1)) * Q +
             (17 * 3 + 3 * k + 1 * (13 + 1)) * min (k * (k - 1) / 2) (k * Q))) +
        ((3 * 1 + 9 * 1 + (6 * 2 + 2 * k + 1 * (13 + 1))) * (Q + 1) +
         (17 * 2 + 2 * k + 1 * (13 + 1)) * Q +
         (17 * 3 + 3 * k + 1 * (13 + 1)) * k) ≤
        (3 * 1) * (2 * k * (40 + k) + 6 * k + 180) * (Q + 1) := by
      have hMinLe : min (k * (k - 1) / 2) (k * Q) ≤ k * (k - 1) / 2 := Nat.min_le_left _ _
      have h2Div1 : 2 * (k * (k + 1) / 2) = k * (k + 1) := Nat.mul_div_cancel' hEven1
      have h2Div2 : 2 * (k * (k - 1) / 2) = k * (k - 1) := Nat.mul_div_cancel' hEven2
      have hQgt : 10000000 ≤ Q := by
        have : 10000000 ≤ 12 * 2 ^ 121 := by norm_num
        omega
      have hStepMin :
          ((12 * 2 + 1 * (13 + 1) + 6 * 2 * k +
            3 * (5 * 2 * k + 2 * (k * (k + 1) / 2) + 1 * (13 + 1) * k)) * (Q + 1) +
          2 * ((17 * 2 + 1 * (13 + 1)) * Q + (17 * 3 + 1 * (13 + 1)) * k) +
          3 * ((17 * 2 * (k - 1) + 2 * (k * (k - 1) / 2) + 1 * (13 + 1) * (k - 1)) * Q +
               (17 * 3 + 3 * k + 1 * (13 + 1)) * min (k * (k - 1) / 2) (k * Q))) +
          ((3 * 1 + 9 * 1 + (6 * 2 + 2 * k + 1 * (13 + 1))) * (Q + 1) +
           (17 * 2 + 2 * k + 1 * (13 + 1)) * Q +
           (17 * 3 + 3 * k + 1 * (13 + 1)) * k) ≤
          ((12 * 2 + 1 * (13 + 1) + 6 * 2 * k +
            3 * (5 * 2 * k + 2 * (k * (k + 1) / 2) + 1 * (13 + 1) * k)) * (Q + 1) +
          2 * ((17 * 2 + 1 * (13 + 1)) * Q + (17 * 3 + 1 * (13 + 1)) * k) +
          3 * ((17 * 2 * (k - 1) + 2 * (k * (k - 1) / 2) + 1 * (13 + 1) * (k - 1)) * Q +
               (17 * 3 + 3 * k + 1 * (13 + 1)) * (k * (k - 1) / 2))) +
          ((3 * 1 + 9 * 1 + (6 * 2 + 2 * k + 1 * (13 + 1))) * (Q + 1) +
           (17 * 2 + 2 * k + 1 * (13 + 1)) * Q +
           (17 * 3 + 3 * k + 1 * (13 + 1)) * k) := by gcongr
      have h2Le :
          2 * (((12 * 2 + 1 * (13 + 1) + 6 * 2 * k +
            3 * (5 * 2 * k + 2 * (k * (k + 1) / 2) + 1 * (13 + 1) * k)) * (Q + 1) +
          2 * ((17 * 2 + 1 * (13 + 1)) * Q + (17 * 3 + 1 * (13 + 1)) * k) +
          3 * ((17 * 2 * (k - 1) + 2 * (k * (k - 1) / 2) + 1 * (13 + 1) * (k - 1)) * Q +
               (17 * 3 + 3 * k + 1 * (13 + 1)) * (k * (k - 1) / 2))) +
          ((3 * 1 + 9 * 1 + (6 * 2 + 2 * k + 1 * (13 + 1))) * (Q + 1) +
           (17 * 2 + 2 * k + 1 * (13 + 1)) * Q +
           (17 * 3 + 3 * k + 1 * (13 + 1)) * k)) ≤
          2 * ((3 * 1) * (2 * k * (40 + k) + 6 * k + 180) * (Q + 1)) := by
        have hVerifSmall :
            3 * (65 + 3 * k) * (k * (k - 1)) + (12 * k * k + 568 * k + 152) ≤ 5000000 := by
          have hk2 : k * (k - 1) ≤ 62 * 62 := Nat.mul_le_mul hk62 (by omega)
          have h1 : 65 + 3 * k ≤ 251 := by omega
          have h2 : 3 * (65 + 3 * k) * (k * (k - 1)) ≤ 3 * 251 * (62 * 62) :=
            Nat.mul_le_mul (Nat.mul_le_mul_left 3 h1) hk2
          nlinarith
        zify [hk1] at h2Div1 h2Div2 hVerifSmall hQgt ⊢
        nlinarith
      omega
    calc _ ≤ (((3 * 1) * (2 * k * (40 + k) + 6 * k + 180) * (Q + 1) : Nat) : ℝ≥0∞) /
              (((3 * 1 : Nat) : ℝ≥0∞) * ((FieldModel.modulus F - 1 : Nat) : ℝ≥0∞)) := by
            refine ENNReal.div_le_div_right ?_ _; exact_mod_cast hNumNat
      _ = (((3 * 1 : Nat) : ℝ≥0∞) * (((2 * k * (40 + k) + 6 * k + 180 : Nat) : ℝ≥0∞) * (Q + 1 : ℝ≥0∞))) /
            (((3 * 1 : Nat) : ℝ≥0∞) * ((FieldModel.modulus F - 1 : Nat) : ℝ≥0∞)) := by
            push_cast; congr 1; ring
      _ = ((2 * k * (40 + k) + 6 * k + 180 : Nat) : ℝ≥0∞) * (Q + 1 : ℝ≥0∞) /
            ((FieldModel.modulus F - 1 : Nat) : ℝ≥0∞) :=
            ENNReal.mul_div_mul_left _ _ (by norm_num) (by norm_num)

namespace Stage4ErrAux

/-- Continuation run inside `stage4SolveAlpha` and `stage4DoubleCheck` retries. -/
def stage4ContW {F Proj : Type} [FieldModel F] {k : Nat}
    (decode : Stage4View Proj → Option (DecodedStage4 F k))
    (B : Nat) (v' : Stage4View Proj) :
    OracleComp (unifSpec + InternalSeededRerunSpec Digest32 Proj)
      (Option (F × Stage4Out F (2 ^ k))) := do
  match decode v' with
  | none => pure none
  | some sp' =>
      match ← stage4SolveW decode B v' with
      | none => pure none
      | some out1 => pure (some (sp'.alpha, out1))

lemma stage4ContW_support_spec {F Full Proj : Type} [FieldModel F] {k : Nat}
    {progDet : OracleComp Sha256ROSpec (Option (Full × Proj × List ByteArray))}
    (decode : Stage4View Proj → Option (DecodedStage4 F k))
    (N_max B : Nat) (v' : Stage4View Proj) (x : Option (F × Stage4Out F (2 ^ k)) × Nat)
    (hx : x ∈ support (evalPureRew progDet N_max (stage4ContW decode B v'))) :
    (∀ alpha1 w rW e rE, x.1 ≠ some (alpha1, .splitWE w rW e rE)) ∧
    (∀ alpha1 out1, x.1 = some (alpha1, out1) →
      ∃ sp', decode v' = some sp' ∧ sp'.alpha = alpha1 ∧
        (∀ a r, out1 = .single a r →
          a.size = 2 ^ k ∧ sp'.rU.size = k ∧
          listStrictlyInc sp'.slotsThroughC = true ∧
          MLE.innerProd a (EqPoly.evals sp'.rU) = sp'.wU + sp'.alpha * sp'.eU)) := by
  dsimp only [stage4ContW] at hx
  cases hd : decode v' with
  | none =>
      simp only [hd, evalPureRew_pure, support_pure, Set.mem_singleton_iff] at hx
      subst hx; simp
  | some sp' =>
      simp only [hd] at hx
      rw [evalPureRew_bind, mem_support_bind_iff] at hx
      obtain ⟨y, hy, hx'⟩ := hx
      cases hy1 : y.1 with
      | none =>
          simp only [hy1, evalPureRew_pure, pure_bind, support_pure, Set.mem_singleton_iff] at hx'
          rw [hx']; simp
      | some out1 =>
          simp only [hy1, evalPureRew_pure, pure_bind, support_pure, Set.mem_singleton_iff] at hx'
          rw [hx']
          obtain ⟨hNoSplit, hSingle⟩ := stage4SolveW_support_spec decode N_max B v' y hy
          refine ⟨fun alpha1 w rW e rE h => ?_, fun alpha1 out1' h => ?_⟩
          · injection h with hs; injection hs with _ hout
            exact hNoSplit w rW e rE (by rw [hy1, hout])
          · injection h with hs; injection hs with ha hout
            refine ⟨sp', rfl, ha, fun a r hsr => ?_⟩
            obtain ⟨sp'', hd'', haSz, hrU, hInc, hip⟩ := hSingle a r (by rw [hy1, hout, hsr])
            have hspEq : sp'' = sp' := Option.some.inj (hd''.symm.trans hd)
            rcases hspEq with rfl
            exact ⟨haSz, hrU, hInc, hip⟩

lemma stage4ContW_firstSuccess_no_splitWE {F Full Proj : Type} [FieldModel F] {k N_max : Nat}
    {progDet : OracleComp Sha256ROSpec (Option (Full × Proj × List ByteArray))}
    (hQG : OracleComp.IsTotalQueryBound progDet N_max)
    (decode : Stage4View Proj → Option (DecodedStage4 F k)) (B : Nat)
    (pref : List Digest32) (hPrefLe : pref.length ≤ N_max) (ok : Stage4View Proj → Bool)
    (p : Option (F × Stage4Out F (2 ^ k)) × Nat)
    (hp : p ∈ support (evalPureRew progDet N_max
      (firstSuccessRun (stage4RerunAt pref ok (stage4ContW decode B)) B))) :
    ∀ alpha1 w rW e rE, p.1 ≠ some (alpha1, .splitWE w rW e rE) := by
  intro alpha1 w rW e rE hpEq
  rw [evalPureRew_firstSuccess] at hp
  rcases support_firstSuccessRun_subset _ B p hp with hN | ⟨w0, hw0, hw0Eq⟩
  · rw [hpEq] at hN; cases hN
  · have hRerun := evalPureRew_stage4RerunAt progDet hQG rfl hPrefLe ok (stage4ContW decode B)
    rw [support_eq_of_evalDistEq hRerun] at hw0
    rw [mem_support_bind_iff] at hw0
    obtain ⟨tl, _, hw''⟩ := hw0
    cases hr1 : runView progDet (pref ++ tl) with
    | none =>
        simp only [hr1, support_pure, Set.mem_singleton_iff] at hw''
        subst hw''; rw [hpEq] at hw0Eq; cases hw0Eq
    | some v1 =>
        simp only [hr1] at hw''
        split_ifs at hw'' with hok1
        · simp only [support_map, Set.mem_image] at hw''
          obtain ⟨q, hq, hqEq⟩ := hw''
          subst hqEq
          exact (stage4ContW_support_spec decode N_max B v1 q hq).1 alpha1 w rW e rE (by simpa [hpEq] using hw0Eq)
        · simp only [support_pure, Set.mem_singleton_iff] at hw''
          subst hw''; rw [hpEq] at hw0Eq; cases hw0Eq

lemma stage4ContW_isSome_eq {F Full Proj : Type} [FieldModel F] {k : Nat}
    {progDet : OracleComp Sha256ROSpec (Option (Full × Proj × List ByteArray))}
    (decode : Stage4View Proj → Option (DecodedStage4 F k))
    (N_max B : Nat) (v0 : Stage4View Proj) (sp0 : DecodedStage4 F k) (hd0 : decode v0 = some sp0) :
    Pr{let x ← evalPureRew progDet N_max (stage4ContW decode B v0)}[x.1.isSome] =
    Pr{let x ← evalPureRew progDet N_max (stage4SolveW decode B v0)}[x.1.isSome] := by
  let : MeasurableSpace (Option (Stage4Out F (2 ^ k)) × Nat) := ⊤
  dsimp only [stage4ContW]
  rw [hd0, evalPureRew_bind, prEvent_bind_eq_lintegral_of_discrete,
    prEvent_eq_evalDist_of_discrete, ← MeasureTheory.lintegral_indicator_one MeasurableSet.of_discrete]
  refine MeasureTheory.lintegral_congr fun ⟨a, n⟩ => ?_
  cases a <;> simp [evalPureRew_pure, Set.indicator]

lemma stage4SolveAlpha_isSome_le_contW {F Full Proj : Type} [FieldModel F] {k : Nat}
    {progDet : OracleComp Sha256ROSpec (Option (Full × Proj × List ByteArray))}
    (decode : Stage4View Proj → Option (DecodedStage4 F k))
    (N_max B : Nat) (v0 : Stage4View Proj) :
    Pr{let x ← evalPureRew progDet N_max (stage4SolveAlpha decode B v0)}[x.1.isSome] ≤
    Pr{let x ← evalPureRew progDet N_max (stage4ContW decode B v0)}[x.1.isSome] := by
  let : MeasurableSpace (Option (Stage4Out F (2 ^ k)) × Nat) := ⊤
  dsimp only [stage4SolveAlpha]
  cases hd0 : decode v0 with
  | none =>
      simp only [evalPureRew_pure, prEvent_pure, Option.isSome_none, Bool.false_eq_true, ↓reduceIte]
      exact bot_le
  | some sp0 =>
      rw [stage4ContW_isSome_eq decode N_max B v0 sp0 hd0]
      dsimp only
      split_ifs with hguard
      · simp only [evalPureRew_pure, prEvent_pure, Option.isSome_none, Bool.false_eq_true, ↓reduceIte]
        exact bot_le
      · rw [evalPureRew_bind, prEvent_bind_eq_lintegral_of_discrete,
          prEvent_eq_evalDist_of_discrete, ← MeasureTheory.lintegral_indicator_one MeasurableSet.of_discrete]
        refine MeasureTheory.lintegral_mono fun ⟨a0, n0⟩ => ?_
        cases a0 with
        | none =>
            simp only [evalPureRew_pure, pure_bind, prEvent_pure, Option.isSome_none,
              Bool.false_eq_true, ↓reduceIte]
            exact bot_le
        | some out0 =>
            have hmem : (some out0, n0) ∈ {x : Option (Stage4Out F (2 ^ k)) × Nat | x.1.isSome = true} := by simp
            rw [Set.indicator_of_mem hmem, Pi.one_apply]
            exact prEvent_le_one _

lemma prEvent_evalPureRew_ite_none_some {Full Proj α : Type}
    (progDet : OracleComp Sha256ROSpec (Option (Full × Proj × List ByteArray)))
    (N_max n0 m1 : Nat) (b : Bool) (d : α) :
    Pr{let x ← ((evalPureRew progDet N_max (if b then pure none else pure (some d))) >>=
      fun z => pure (z.1, m1 + z.2)) >>= fun z => pure (z.1, n0 + z.2)}[x.1 = none] =
    if b = true then (1 : ℝ≥0∞) else 0 := by
  cases b <;> simp [evalPureRew_pure]

lemma prEvent_evalPureRew_ite_some_none {Full Proj α : Type}
    (progDet : OracleComp Sha256ROSpec (Option (Full × Proj × List ByteArray)))
    (N_max n0 m2 : Nat) (b : Bool) (d : α) :
    Pr{let x ← (evalPureRew progDet N_max (if b then pure (some d) else pure none) >>=
      fun z => pure (z.1, m2 + z.2) >>= fun w => pure (w.1, n0 + w.2))}[x.1 = none] =
    if b = true then (0 : ℝ≥0∞) else 1 := by
  cases b <;> simp [evalPureRew_pure]

lemma ite_bool_zero_one_le (b : Bool) (P : Prop) [Decidable P] (h : b = false → P) :
    (if b = true then (0 : ℝ≥0∞) else 1) ≤ (if P then 1 else 0) := by
  cases b with
  | true => simp
  | false => simp [h rfl]

lemma stage4DoubleCheck_cond_false_imp {F : Type} [FieldModel F] {k : Nat}
    (w1 e1 a2 : Array F) (rW1 rE1 r2 alpha2 : F)
    (h : (((List.finRange (2 ^ k)).any fun i =>
      a2.getD i.val 0 != (Array.ofFn (n := 2 ^ k) fun j => w1.getD j.val 0 + alpha2 * e1.getD j.val 0).getD i.val 0) ||
      r2 != rW1 + alpha2 * rE1) = false) :
    ∀ i : Fin (2 ^ k), a2.getD i.val 0 = w1.getD i.val 0 + alpha2 * e1.getD i.val 0 := by
  simp only [Bool.or_eq_false_iff, List.any_eq_false, List.mem_finRange, true_implies] at h
  intro i
  have hi : (a2.getD i.val 0 !=
      (Array.ofFn (n := 2 ^ k) fun j => w1.getD j.val 0 + alpha2 * e1.getD j.val 0).getD i.val 0) = false :=
    Bool.eq_false_iff.mpr (h.1 i)
  rw [ArrayLemmas.array_getD_eq_getElem (Array.ofFn _) i.val 0
    (by rw [Array.size_ofFn]; exact i.isLt), Array.getElem_ofFn] at hi
  exact bne_eq_false_iff_eq.mp hi

def stage4DCOuterDist {F Full Proj : Type} [FieldModel F] {k : Nat}
    (progDet : OracleComp Sha256ROSpec (Option (Full × Proj × List ByteArray)))
    (decode : Stage4View Proj → Option (DecodedStage4 F k))
    (isSat : Stage4View Proj → Array F → F → Array F → F → Bool)
    (N_max B : Nat) (v0 : Stage4View Proj) : ProbComp (Option (Array F × F × Array F × F)) :=
  match decode v0 with
  | none => pure none
  | some sp0 =>
      if listStrictlyInc sp0.slotsThroughC = true ∧ sp0.hasAlpha = true then do
        let x0 ← evalPureRew progDet N_max (stage4SolveAlpha decode B v0)
        match x0.1 with
        | some (.splitWE w1 rW1 e1 rE1) =>
            if isSat v0 w1 rW1 e1 rE1 then pure none
            else pure (some (w1, rW1, e1, rE1))
        | _ => pure none
      else pure none

def stage4DCValid {F Full Proj : Type} [FieldModel F] {k : Nat}
    (progDet : OracleComp Sha256ROSpec (Option (Full × Proj × List ByteArray)))
    (decode : Stage4View Proj → Option (DecodedStage4 F k))
    (rootSlotOf : Stage4View Proj → Option Nat)
    (isSat : Stage4View Proj → Array F → F → Array F → F → Bool)
    (N_max B : Nat) (b : Nat) (pref : List Digest32) (q : Array F × F × Array F × F) : Prop :=
  pref.length = b ∧ q.1.size = 2 ^ k ∧ q.2.2.1.size = 2 ^ k ∧
  ∃ tail v0 sp0 m0, (pref ++ tail).length = N_max ∧
    runView progDet (pref ++ tail) = some v0 ∧
    rootSlotOf v0 = some b ∧ decode v0 = some sp0 ∧
    listStrictlyInc sp0.slotsThroughC = true ∧ sp0.hasAlpha = true ∧
    (some (.splitWE q.1 q.2.1 q.2.2.1 q.2.2.2), m0) ∈
      support (evalPureRew progDet N_max (stage4SolveAlpha decode B v0)) ∧
    isSat v0 q.1 q.2.1 q.2.2.1 q.2.2.2 = false

def stage4DCBad {F : Type} [FieldModel F] [DecidableEq F] {k : Nat}
    (q : Array F × F × Array F × F) (p2 : F × Stage4Out F (2 ^ k)) : Bool :=
  match p2 with
  | (alpha2, .single a2 _) =>
      decide (∀ i : Fin (2 ^ k), a2.getD i.val 0 = q.1.getD i.val 0 + alpha2 * q.2.2.1.getD i.val 0)
  | _ => false

lemma stage4DoubleCheck_pt_le {F Full Proj : Type} [FieldModel F] [DecidableEq F] {k N_max : Nat}
    {progDet : OracleComp Sha256ROSpec (Option (Full × Proj × List ByteArray))}
    (hQG : OracleComp.IsTotalQueryBound progDet N_max)
    (decode : Stage4View Proj → Option (DecodedStage4 F k))
    (rootSlotOf : Stage4View Proj → Option Nat)
    (isSat : Stage4View Proj → Array F → F → Array F → F → Bool)
    (hRootSlot : ∀ ω v sp, ω.length = N_max → runView progDet ω = some v →
      decode v = some sp → listStrictlyInc sp.slotsThroughC = true → sp.hasAlpha = true →
      ∃ b_root, rootSlotOf v = some b_root ∧ b_root < v.2.2.length)
    (B : Nat) (ω : List Digest32) (hω : ω ∈ support (sampleList (Ans := Digest32) N_max)) :
    letI : MeasurableSpace (Option (Array F × F × Array F × F)) := ⊤
    let contW := stage4ContW decode B
    let slotRoot : Stage4View Proj → Nat := fun v => (rootSlotOf v).getD 0
    let okRoot : Nat → Stage4View Proj → Bool := stage4OkRoot rootSlotOf
    (match runView progDet ω with
     | none => (0 : ℝ≥0∞)
     | some v0 =>
         match decode v0 with
         | none => 0
         | some sp0 =>
             if listStrictlyInc sp0.slotsThroughC = true ∧ sp0.hasAlpha = true then
               Pr{let x ← evalPureRew progDet N_max (stage4DoubleCheck decode rootSlotOf isSat B v0)}[x.1 = none]
             else 0) ≤
    (match runView progDet ω with
     | none => 0
     | some v0 =>
         match decode v0 with
         | none => 0
         | some sp0 =>
             if listStrictlyInc sp0.slotsThroughC = true ∧ sp0.hasAlpha = true then
               Pr{let x ← evalPureRew progDet N_max (stage4SolveAlpha decode B v0)}[x.1 = none]
             else 0) +
    (match runView progDet ω with
     | none => 0
     | some v0 =>
         if okRoot (slotRoot v0) v0 = true ∧ slotRoot v0 < v0.2.2.length then
           Pr{let x ← evalPureRew progDet N_max (contW v0)}[x.1.isSome] *
             Pr{let x ← (evalPureRew progDet N_max
               (firstSuccessRun (stage4RerunAt (v0.2.2.take (slotRoot v0)) (okRoot (slotRoot v0)) contW) B))}[¬ x.1.isSome]
         else 0) +
    (match runView progDet ω with
     | none => 0
     | some v0 =>
         if okRoot (slotRoot v0) v0 = true ∧ slotRoot v0 < v0.2.2.length then
           ∫⁻ y : Option (Array F × F × Array F × F),
             (match y with
              | none => 0
              | some yv =>
                  letI : Decidable (stage4DCValid progDet decode rootSlotOf isSat N_max B (slotRoot v0) (v0.2.2.take (slotRoot v0)) yv) :=
                    Classical.propDecidable _
                  if stage4DCValid progDet decode rootSlotOf isSat N_max B (slotRoot v0) (v0.2.2.take (slotRoot v0)) yv then
                    Pr{let x ← (evalPureRew progDet N_max
                      (firstSuccessRun (stage4RerunAt (v0.2.2.take (slotRoot v0)) (okRoot (slotRoot v0)) contW) B))}[
                      (match x.1 with | some a => stage4DCBad (k := k) yv a | none => false) = true]
                  else 0)
             ∂𝒟[stage4DCOuterDist progDet decode isSat N_max B v0]
         else 0) := by
  classical
  let : MeasurableSpace (Option (Stage4Out F (2 ^ k)) × Nat) := ⊤
  let : MeasurableSpace (Option (F × Stage4Out F (2 ^ k)) × Nat) := ⊤
  let : MeasurableSpace (Option (Array F × F × Array F × F)) := ⊤
  dsimp only
  have hLen : ω.length = N_max := length_of_mem_support_sampleList N_max ω hω
  cases hRun : runView progDet ω with
  | none => simp
  | some v0 =>
      dsimp only
      cases hd0 : decode v0 with
      | none => dsimp only; exact bot_le
      | some sp0 =>
          dsimp only
          by_cases hCond : listStrictlyInc sp0.slotsThroughC = true ∧ sp0.hasAlpha = true
          · rcases hCond with ⟨hIncC, hHasA⟩
            obtain ⟨b_root, hRootEq, hbLtV⟩ := hRootSlot ω v0 sp0 hLen hRun hd0 hIncC hHasA
            have hTakeAns := runView_ans_take_eq progDet hQG hLen hRun
            have hPrefEq : v0.2.2.take b_root = ω.take b_root :=
              hTakeAns.2 b_root (Nat.le_of_lt hbLtV)
            have hPrefLen : (v0.2.2.take b_root).length = b_root :=
              List.length_take_of_le (Nat.le_of_lt hbLtV)
            have hPrefLe : (v0.2.2.take b_root).length ≤ N_max := by
              rw [hPrefLen]; exact Nat.le_trans (Nat.le_of_lt hbLtV) hTakeAns.1
            have hSlotV : (rootSlotOf v0).getD 0 = b_root := by simp [hRootEq]
            have hOkV : stage4OkRoot rootSlotOf ((rootSlotOf v0).getD 0) v0 = true := by
              simp [stage4OkRoot, hRootEq]
            have hOkCond : stage4OkRoot rootSlotOf ((rootSlotOf v0).getD 0) v0 = true ∧
                (rootSlotOf v0).getD 0 < v0.2.2.length :=
              ⟨hOkV, by rw [hSlotV]; exact hbLtV⟩
            rw [ite_eq_left ⟨hIncC, hHasA⟩, ite_eq_left ⟨hIncC, hHasA⟩, ite_eq_left hOkCond, ite_eq_left hOkCond]
            simp only [hSlotV]
            set P0 := evalPureRew progDet N_max (stage4SolveAlpha decode B v0)
            set trial := stage4RerunAt (v0.2.2.take b_root) (stage4OkRoot rootSlotOf b_root) (stage4ContW decode B)
            set T := evalPureRew progDet N_max (firstSuccessRun trial B)
            refine le_trans ?_ (add_le_add
              (add_le_add le_rfl (mul_le_mul_of_nonneg_right
                (stage4SolveAlpha_isSome_le_contW decode N_max B v0) zero_le)) le_rfl)
            dsimp only [stage4DoubleCheck]
            rw [evalPureRew_bind, prEvent_bind_eq_lintegral_of_discrete]
            have hR1 : Pr{let x ← P0}[x.1 = none] =
                ∫⁻ x0, (if x0.1 = none then (1 : ℝ≥0∞) else 0) ∂𝒟[P0] := by
              rw [prEvent_eq_evalDist_of_discrete, ← MeasureTheory.lintegral_indicator_one MeasurableSet.of_discrete]
              refine MeasureTheory.lintegral_congr fun ⟨a0, n0⟩ => ?_
              cases a0 <;> simp [Set.indicator]
            have hR2 : Pr{let x ← P0}[x.1.isSome] * Pr{let x ← T}[¬ x.1.isSome] =
                ∫⁻ x0, (if x0.1.isSome then Pr{let x ← T}[¬ x.1.isSome] else 0) ∂𝒟[P0] := by
              rw [prEvent_eq_evalDist_of_discrete, ← MeasureTheory.lintegral_indicator_one MeasurableSet.of_discrete,
                ← MeasureTheory.lintegral_mul_const _ Measurable.of_discrete]
              refine MeasureTheory.lintegral_congr fun ⟨a0, n0⟩ => ?_
              cases a0 <;> simp [Set.indicator]
            have hR3 :
                (∫⁻ y : Option (Array F × F × Array F × F),
                  (match y with
                   | none => 0
                   | some yv =>
                       letI : Decidable (stage4DCValid progDet decode rootSlotOf isSat N_max B b_root (v0.2.2.take b_root) yv) :=
                         Classical.propDecidable _
                       if stage4DCValid progDet decode rootSlotOf isSat N_max B b_root (v0.2.2.take b_root) yv then
                         Pr{let x ← T}[(match x.1 with | some a => stage4DCBad (k := k) yv a | none => false) = true]
                       else 0)
                  ∂𝒟[stage4DCOuterDist progDet decode isSat N_max B v0]) =
                ∫⁻ x0,
                  (match x0.1 with
                   | some (.splitWE w1 rW1 e1 rE1) =>
                       if isSat v0 w1 rW1 e1 rE1 = true then 0
                       else
                         letI : Decidable (stage4DCValid progDet decode rootSlotOf isSat N_max B b_root (v0.2.2.take b_root) (w1, rW1, e1, rE1)) :=
                           Classical.propDecidable _
                         if stage4DCValid progDet decode rootSlotOf isSat N_max B b_root (v0.2.2.take b_root) (w1, rW1, e1, rE1) then
                           Pr{let x ← T}[(match x.1 with | some a => stage4DCBad (k := k) (w1, rW1, e1, rE1) a | none => false) = true]
                         else 0
                   | _ => 0) ∂𝒟[P0] := by
              dsimp only [stage4DCOuterDist]
              rw [hd0]
              dsimp only
              rw [ite_eq_left ⟨hIncC, hHasA⟩, lintegral_evalDist_bind_of_discrete _ _ Measurable.of_discrete]
              refine MeasureTheory.lintegral_congr fun ⟨a0, n0⟩ => ?_
              cases a0 with
              | none => simp [evalDist_pure]
              | some out0 =>
                  cases out0 with
                  | dlr _ => simp [evalDist_pure]
                  | single _ _ => simp [evalDist_pure]
                  | splitWE w1 rW1 e1 rE1 =>
                      by_cases hsat : isSat v0 w1 rW1 e1 rE1 = true
                      · simp [hsat, evalDist_pure]
                      · dsimp only
                        rw [ite_eq_right hsat, ite_eq_right hsat, evalDist_pure,
                          MeasureTheory.lintegral_dirac' _ Measurable.of_discrete]
            rw [hR3]
            change _ ≤ Pr{let x ← P0}[x.1 = none] + Pr{let x ← P0}[x.1.isSome] * Pr{let x ← T}[¬ x.1.isSome] + _
            rw [hR1, hR2, ← MeasureTheory.lintegral_add_left Measurable.of_discrete,
              ← MeasureTheory.lintegral_add_left Measurable.of_discrete]
            refine MeasureTheory.lintegral_mono_ae
              (evalDist.ae_of_forall_mem_support _ _ MeasurableSet.of_discrete fun ⟨a0, n0⟩ hx0Sup => ?_)
            cases a0 with
            | none =>
                dsimp only
                simp only [evalPureRew_pure, pure_bind, prEvent_pure, ↓reduceIte, Option.isSome_none,
                  Bool.false_eq_true, add_zero]
                exact le_rfl
            | some out0 =>
                cases out0 with
                | dlr d =>
                    dsimp only
                    simp only [evalPureRew_pure, pure_bind, prEvent_pure, reduceCtorEq, ↓reduceIte]
                    exact bot_le
                | single a r =>
                    exact False.elim ((stage4SolveAlpha_support_spec decode N_max B v0
                      (some (.single a r), n0) hx0Sup).1 a r rfl)
                | splitWE w1 rW1 e1 rE1 =>
                    dsimp only
                    simp only [Option.isSome_some, ↓reduceIte, reduceCtorEq, zero_add]
                    by_cases hsat : isSat v0 w1 rW1 e1 rE1 = true
                    · rw [ite_eq_left hsat, ite_eq_left hsat]
                      simp only [evalPureRew_pure, pure_bind, prEvent_pure, reduceCtorEq, ↓reduceIte]
                      exact bot_le
                    · rw [ite_eq_right hsat, ite_eq_right hsat]
                      have hsatF : isSat v0 w1 rW1 e1 rE1 = false := by
                        cases h : isSat v0 w1 rW1 e1 rE1 <;> simp_all
                      have hSzWE := (stage4SolveAlpha_support_spec decode N_max B v0
                        (some (.splitWE w1 rW1 e1 rE1), n0) hx0Sup).2 w1 rW1 e1 rE1 rfl
                      have hVal0 : stage4DCValid progDet decode rootSlotOf isSat N_max B b_root (v0.2.2.take b_root)
                          (w1, rW1, e1, rE1) := by
                        refine ⟨hPrefLen, hSzWE.1, hSzWE.2, ω.drop b_root, v0, sp0, n0, ?_, ?_,
                          hRootEq, hd0, hIncC, hHasA, hx0Sup, hsatF⟩
                        · rw [hPrefEq, List.take_append_drop]; exact hLen
                        · rw [hPrefEq, List.take_append_drop]; exact hRun
                      rw [ite_eq_left hVal0, hRootEq]
                      dsimp only
                      have hNotLt : (!(b_root < v0.2.2.length)) = false := by simp [hbLtV]
                      rw [hNotLt]
                      simp only [Bool.false_eq_true, ↓reduceIte, evalPureRew_bind, bind_assoc]
                      rw [prEvent_bind_eq_lintegral_of_discrete]
                      have hT1 : Pr{let x ← T}[¬ x.1.isSome] =
                          ∫⁻ y2, (if y2.1 = none then (1 : ℝ≥0∞) else 0) ∂𝒟[T] := by
                        rw [prEvent_eq_evalDist_of_discrete, ← MeasureTheory.lintegral_indicator_one MeasurableSet.of_discrete]
                        refine MeasureTheory.lintegral_congr fun ⟨a2, m2⟩ => ?_
                        cases a2 <;> simp [Set.indicator]
                      have hT2 :
                          Pr{let x ← T}[(match x.1 with | some a => stage4DCBad (k := k) (w1, rW1, e1, rE1) a | none => false) = true] =
                          ∫⁻ y2,
                            (match y2.1 with
                             | some (alpha2, .single a2 _) =>
                                 if ∀ i : Fin (2 ^ k), a2.getD i.val 0 = w1.getD i.val 0 + alpha2 * e1.getD i.val 0
                                 then (1 : ℝ≥0∞) else 0
                             | _ => 0) ∂𝒟[T] := by
                        rw [prEvent_eq_evalDist_of_discrete, ← MeasureTheory.lintegral_indicator_one MeasurableSet.of_discrete]
                        refine MeasureTheory.lintegral_congr fun ⟨a2, m2⟩ => ?_
                        cases a2 with
                        | none => simp [Set.indicator]
                        | some p2 =>
                            rcases p2 with ⟨alpha2, out2⟩
                            cases out2 with
                            | dlr _ => simp [Set.indicator, stage4DCBad]
                            | splitWE _ _ _ _ => simp [Set.indicator, stage4DCBad]
                            | single a2 r2 =>
                                by_cases hAll : ∀ i : Fin (2 ^ k), a2.getD i.val 0 = w1.getD i.val 0 + alpha2 * e1.getD i.val 0
                                · simp only [Set.indicator, Set.mem_ofPred_eq, stage4DCBad, decide_eq_true_eq, hAll, Pi.one_apply]
                                · simp only [Set.indicator, Set.mem_ofPred_eq, stage4DCBad, decide_eq_true_eq, hAll, ↓reduceIte]
                      rw [hT1, hT2, ← MeasureTheory.lintegral_add_left Measurable.of_discrete]
                      refine MeasureTheory.lintegral_mono_ae
                        (evalDist.ae_of_forall_mem_support _ _ MeasurableSet.of_discrete fun ⟨a2, m2⟩ hy2Sup => ?_)
                      cases a2 with
                      | none =>
                          dsimp only
                          simp only [evalPureRew_pure, pure_bind, prEvent_pure, ↓reduceIte, add_zero]
                          exact le_rfl
                      | some p2 =>
                          rcases p2 with ⟨alpha2, out2⟩
                          cases out2 with
                          | dlr d =>
                              dsimp only
                              simp only [evalPureRew_pure, pure_bind, prEvent_pure, reduceCtorEq, ↓reduceIte]
                              exact bot_le
                          | splitWE w' rW' e' rE' =>
                              exact False.elim (stage4ContW_firstSuccess_no_splitWE hQG decode B
                                (v0.2.2.take b_root) hPrefLe (stage4OkRoot rootSlotOf b_root)
                                (some (alpha2, .splitWE w' rW' e' rE'), m2) hy2Sup alpha2 w' rW' e' rE' rfl)
                          | single a2 r2 =>
                              dsimp only
                              simp only [reduceCtorEq, ↓reduceIte, zero_add]
                              rw [prEvent_evalPureRew_ite_some_none]
                              exact ite_bool_zero_one_le _ _
                                (stage4DoubleCheck_cond_false_imp w1 e1 a2 rW1 rE1 r2 alpha2)
          · rw [ite_eq_right hCond]; exact bot_le

end Stage4ErrAux

/-- Stage-4 `alpha`-round failure-probability bound under `Stage4TraceHyp` + `Stage4AlphaHyp`
(zero `forbHit` loss). -/
theorem stage4SolveAlpha_fail_le {F POut Full Proj : Type} [FieldModel F] [Fintype F] [DecidableEq F]
    {k Q N_max : Nat}
    {modLimbs : Limbs4} {ofCanonical : Limbs4 → F} {fallbackZero fallbackOne : F}
    {detProver : OracleComp Sha256ROSpec POut}
    {verif : POut → OracleComp Sha256ROSpec (Option (Full × Proj × List ByteArray))}
    {decode : Stage4View Proj → Option (DecodedStage4 F k)}
    (H : Stage4TraceHyp modLimbs ofCanonical fallbackZero fallbackOne detProver verif decode Q N_max)
    (HA : Stage4AlphaHyp modLimbs ofCanonical fallbackZero detProver verif decode N_max)
    (B : Nat) (hB : FieldModel.modulus F - 1 ≤ B) :
    letI : MeasurableSpace (List Digest32) := ⊤
    (∫⁻ ω : List Digest32,
      (match runView (detProver >>= verif) ω with
       | none => 0
       | some v0 =>
           match decode v0 with
           | none => 0
           | some sp0 =>
               if listStrictlyInc sp0.slotsThroughC = true ∧ sp0.hasAlpha = true then
                 Pr{let x ← evalPureRew (detProver >>= verif) N_max (stage4SolveAlpha decode B v0)}[x.1 = none]
               else 0)
      ∂𝒟[sampleList (Ans := Digest32) N_max]) ≤
    ((2 * k * (40 + k) + 6 * k + 200 : Nat) : ℝ≥0∞) * (Q + 1 : ℝ≥0∞) /
      ((FieldModel.modulus F - 1 : Nat) : ℝ≥0∞) := by
  classical
  let : MeasurableSpace (List Digest32) := ⊤
  let : MeasurableSpace (Option (Stage4Out F (2 ^ k)) × Nat) := ⊤
  let : MeasurableSpace (Option (F × Stage4Out F (2 ^ k)) × Nat) := ⊤
  let : MeasurableSpace (Option F) := ⊤
  set progDet := detProver >>= verif
  have hModPos : 0 < FieldModel.modulus F - 1 := by have := H.h254; omega
  have hBpos : 0 < B := lt_of_lt_of_le hModPos hB
  let contW := Stage4ErrAux.stage4ContW decode B
  let keyA : Stage4View Proj → List Nat := fun v =>
    match decode v with | some sp => sp.slotsThroughAlpha | none => []
  let slotOfKey : List Nat → Nat := fun ch => ch.getLastD 0
  let okA : List Nat → Stage4View Proj → Bool := fun ch v =>
    stage4OkAlpha decode (ch.getLastD 0) ch v
  have hOkA : ∀ ch v, okA ch v = true → keyA v = ch := by
    intro ch v hok
    dsimp only [okA, stage4OkAlpha, keyA] at hok ⊢
    cases hd : decode v with
    | none => simp [hd] at hok
    | some sp => simp only [hd, Bool.and_eq_true, beq_iff_eq] at hok; exact hok.2
  have hOkASlot : ∀ ch v, okA ch v = true → stage4SlotAlpha decode v = some (ch.getLastD 0) := by
    intro ch v hok
    dsimp only [okA, stage4OkAlpha, stage4SlotAlpha] at hok ⊢
    cases hd : decode v with
    | none => simp [hd] at hok
    | some sp =>
        simp only [hd, Bool.and_eq_true, beq_iff_eq] at hok
        simp [hok.1.2, hok.1.1.2]
  -- 1. Exhaustion bound at `alphaSlot` (`≤ 2 * (Q + 1) / (nMod - 1)`).
  have hExhRaw := ack_firstSuccess_exhaust_key_le H.hQ H.hQG HA.hUniqA keyA slotOfKey okA hOkASlot
    (fun pref => 2 ^ listDupCount pref) HA.hKeyA
    (fun ω b => Nat.pow_le_pow_right (by omega) (listDupCount_take_le ω b))
    2 (by
      simpa only [Nat.cast_pow, Nat.cast_ofNat] using
        sum_lintegral_two_pow_listDupCount_le_two H.hQle H.hNmax H.hGap)
    contW B hBpos
  have hExh :
      (∫⁻ ω : List Digest32,
        (match runView progDet ω with
         | none => 0
         | some v0 =>
             let key := keyA v0
             let b := slotOfKey key
             if okA key v0 = true ∧ b < v0.2.2.length then
               Pr{let x ← evalPureRew progDet N_max (contW v0)}[x.1.isSome] *
                 Pr{let x ← (evalPureRew progDet N_max
                   (firstSuccessRun (stage4RerunAt (v0.2.2.take b) (okA key) contW) B))}[¬ x.1.isSome]
             else 0)
        ∂𝒟[sampleList (Ans := Digest32) N_max]) ≤
      (2 : ℝ≥0∞) * (Q + 1 : ℝ≥0∞) / ((FieldModel.modulus F - 1 : Nat) : ℝ≥0∞) := by
    refine hExhRaw.trans ?_
    exact ENNReal.div_le_div_left (by exact_mod_cast hB) _
  -- 2. Collision bound (`sp0.alpha == alpha1`) via `ack_firstSuccess_sup_key_le` + `sum_chain_threeCase_le`.
  let outerDistA : Stage4View Proj → ProbComp (Option F) := fun v0 =>
    match decode v0 with
    | none => pure none
    | some sp0 => do
        let x0 ← evalPureRew progDet N_max (stage4SolveW decode B v0)
        match x0.1 with
        | some (.single _ _) => pure (some sp0.alpha)
        | _ => pure none
  have hOuterLeA : ∀ v0, okA (keyA v0) v0 = true →
      Pr{let y ← outerDistA v0}[y.isSome] ≤ Pr{let x ← evalPureRew progDet N_max (contW v0)}[x.1.isSome] := by
    intro v0 hok
    dsimp only [okA, stage4OkAlpha] at hok
    cases hd0 : decode v0 with
    | none => simp [hd0] at hok
    | some sp0 =>
        rw [Stage4ErrAux.stage4ContW_isSome_eq decode N_max B v0 sp0 hd0]
        dsimp only [outerDistA]
        rw [hd0, prEvent_bind_eq_lintegral_of_discrete, prEvent_eq_evalDist_of_discrete,
          ← MeasureTheory.lintegral_indicator_one MeasurableSet.of_discrete]
        refine MeasureTheory.lintegral_mono fun ⟨a0, n0⟩ => ?_
        cases a0 with
        | none => simp [Set.indicator]
        | some out0 =>
            have hmem : (some out0, n0) ∈ {x : Option (Stage4Out F (2 ^ k)) × Nat | x.1.isSome = true} := by simp
            rw [Set.indicator_of_mem hmem, Pi.one_apply]
            cases out0 <;> simp
  let badA : List Nat → List Digest32 → F → F × Stage4Out F (2 ^ k) → Bool :=
    fun _ _ a0 p1 => decide (a0 = p1.1)
  obtain ⟨yStar, _, hSupA⟩ := ack_firstSuccess_sup_key_le H.hQG keyA slotOfKey okA hOkA
    contW outerDistA hOuterLeA (fun _ _ _ => True) badA B
  -- 3. Pointwise decomposition on `ω ∈ support (sampleList N_max)`.
  have hPt : ∀ ω ∈ support (sampleList (Ans := Digest32) N_max),
      (match runView progDet ω with
       | none => (0 : ℝ≥0∞)
       | some v0 =>
           match decode v0 with
           | none => 0
           | some sp0 =>
               if listStrictlyInc sp0.slotsThroughC = true ∧ sp0.hasAlpha = true then
                 Pr{let x ← evalPureRew progDet N_max (stage4SolveAlpha decode B v0)}[x.1 = none]
               else 0) ≤
      (match runView progDet ω with
       | none => 0
       | some v0 =>
           match decode v0 with
           | none => 0
           | some sp0 =>
               if listStrictlyInc sp0.slotsThroughC = true then
                 Pr{let x ← evalPureRew progDet N_max (stage4SolveW decode B v0)}[x.1 = none]
               else 0) +
      (match runView progDet ω with
       | none => 0
       | some v0 =>
           let key := keyA v0
           let b := slotOfKey key
           if okA key v0 = true ∧ b < v0.2.2.length then
             Pr{let x ← evalPureRew progDet N_max (contW v0)}[x.1.isSome] *
               Pr{let x ← (evalPureRew progDet N_max
                 (firstSuccessRun (stage4RerunAt (v0.2.2.take b) (okA key) contW) B))}[¬ x.1.isSome]
           else 0) +
      (match runView progDet ω with
       | none => 0
       | some v0 =>
           let key := keyA v0
           let b := slotOfKey key
           if okA key v0 = true ∧ b < v0.2.2.length then
             ∫⁻ y : Option F,
               (match y with
                | none => 0
                | some yv =>
                    letI : Decidable True := Classical.propDecidable _
                    if True then
                      Pr{let x ← (evalPureRew progDet N_max
                        (firstSuccessRun (stage4RerunAt (v0.2.2.take b) (okA key) contW) B))}[
                        (match x.1 with | some a => badA key (v0.2.2.take b) yv a | none => false) = true]
                    else 0)
               ∂𝒟[outerDistA v0]
           else 0) := by
    intro ω hω
    have hLen : ω.length = N_max := length_of_mem_support_sampleList N_max ω hω
    cases hRun : runView progDet ω with
    | none => simp
    | some v0 =>
        dsimp only
        cases hd0 : decode v0 with
        | none => dsimp only; exact bot_le
        | some sp0 =>
            dsimp only
            by_cases hCond : listStrictlyInc sp0.slotsThroughC = true ∧ sp0.hasAlpha = true
            · rcases hCond with ⟨hIncC, hHasA⟩
              have hIncW : listStrictlyInc sp0.slotsThroughW = true :=
                (Stage4ErrAux.listStrictlyInc_slotsThroughC_imp_uSlots_lt sp0 hIncC).2.2.2.2
              have hIncA : listStrictlyInc sp0.slotsThroughAlpha = true :=
                listStrictlyInc_append_left _ _ hIncW
              have haLtV : sp0.alphaSlot < v0.2.2.length :=
                (HA.hTraceA ω v0 sp0 hLen hRun hd0 hHasA).1
              have hTakeAns := runView_ans_take_eq progDet H.hQG hLen hRun
              have hPrefLe : (v0.2.2.take sp0.alphaSlot).length ≤ N_max := by
                rw [List.length_take_of_le (Nat.le_of_lt haLtV)]
                exact Nat.le_trans (Nat.le_of_lt haLtV) hTakeAns.1
              have hKeyV : keyA v0 = sp0.slotsThroughAlpha := by simp [keyA, hd0]
              have hSlotV : slotOfKey (keyA v0) = sp0.alphaSlot := by
                rw [hKeyV]; exact sp0.slotsThroughAlpha_getLastD hHasA
              have hOkV : okA (keyA v0) v0 = true := by
                dsimp only [okA, stage4OkAlpha]
                rw [hKeyV, sp0.slotsThroughAlpha_getLastD hHasA]
                simp [hd0, hHasA, hIncA]
              have hOkCond : okA (keyA v0) v0 = true ∧ slotOfKey (keyA v0) < v0.2.2.length :=
                ⟨hOkV, by rw [hSlotV]; exact haLtV⟩
              have hGuardFalse : (!(sp0.alphaSlot < v0.2.2.length && sp0.hasAlpha &&
                  listStrictlyInc sp0.slotsThroughAlpha)) = false := by
                simp [haLtV, hHasA, hIncA]
              rw [ite_eq_left ⟨hIncC, hHasA⟩, ite_eq_left hIncC, ite_eq_left hOkCond, ite_eq_left hOkCond]
              rw [Stage4ErrAux.stage4ContW_isSome_eq decode N_max B v0 sp0 hd0]
              have hOkEq : okA (keyA v0) = stage4OkAlpha decode sp0.alphaSlot sp0.slotsThroughAlpha := by
                funext v'
                dsimp only [okA]
                rw [hKeyV, sp0.slotsThroughAlpha_getLastD hHasA]
              set P0 := evalPureRew progDet N_max (stage4SolveW decode B v0)
              set trial := stage4RerunAt (v0.2.2.take sp0.alphaSlot)
                (stage4OkAlpha decode sp0.alphaSlot sp0.slotsThroughAlpha) contW
              set T := evalPureRew progDet N_max (firstSuccessRun trial B)
              rw [hSlotV, hOkEq]
              dsimp only [stage4SolveAlpha]
              rw [hd0]
              dsimp only
              rw [hGuardFalse]
              simp only [Bool.false_eq_true, ↓reduceIte, evalPureRew_bind]
              rw [prEvent_bind_eq_lintegral_of_discrete]
              have hR1 : Pr{let x ← P0}[x.1 = none] =
                  ∫⁻ x0, (if x0.1 = none then (1 : ℝ≥0∞) else 0) ∂𝒟[P0] := by
                rw [prEvent_eq_evalDist_of_discrete, ← MeasureTheory.lintegral_indicator_one MeasurableSet.of_discrete]
                refine MeasureTheory.lintegral_congr fun ⟨a0, n0⟩ => ?_
                cases a0 <;> simp [Set.indicator]
              have hR2 : Pr{let x ← P0}[x.1.isSome] * Pr{let x ← T}[¬ x.1.isSome] =
                  ∫⁻ x0, (if x0.1.isSome then Pr{let x ← T}[¬ x.1.isSome] else 0) ∂𝒟[P0] := by
                rw [prEvent_eq_evalDist_of_discrete, ← MeasureTheory.lintegral_indicator_one MeasurableSet.of_discrete,
                  ← MeasureTheory.lintegral_mul_const _ Measurable.of_discrete]
                refine MeasureTheory.lintegral_congr fun ⟨a0, n0⟩ => ?_
                cases a0 <;> simp [Set.indicator]
              have hR3 :
                  (∫⁻ y : Option F,
                    (match y with
                     | none => 0
                     | some yv =>
                         Pr{let x ← T}[
                           (match x.1 with | some a => badA (keyA v0) (v0.2.2.take sp0.alphaSlot) yv a | none => false) = true])
                    ∂𝒟[outerDistA v0]) =
                  ∫⁻ x0,
                    (match x0.1 with
                     | some (.single _ _) =>
                         Pr{let x ← T}[
                           (match x.1 with | some a => badA (keyA v0) (v0.2.2.take sp0.alphaSlot) sp0.alpha a | none => false) = true]
                     | _ => 0) ∂𝒟[P0] := by
                dsimp only [outerDistA]
                rw [hd0, lintegral_evalDist_bind_of_discrete _ _ Measurable.of_discrete]
                refine MeasureTheory.lintegral_congr fun ⟨a0, n0⟩ => ?_
                cases a0 with
                | none => simp [evalDist_pure]
                | some out0 =>
                    cases out0 with
                    | dlr _ => simp [evalDist_pure]
                    | splitWE _ _ _ _ => simp [evalDist_pure]
                    | single _ _ =>
                        dsimp only
                        rw [evalDist_pure, MeasureTheory.lintegral_dirac' _ Measurable.of_discrete]
              rw [hR3]
              change _ ≤ Pr{let x ← P0}[x.1 = none] + Pr{let x ← P0}[x.1.isSome] * Pr{let x ← T}[¬ x.1.isSome] + _
              rw [hR1, hR2, ← MeasureTheory.lintegral_add_left Measurable.of_discrete,
                ← MeasureTheory.lintegral_add_left Measurable.of_discrete]
              refine MeasureTheory.lintegral_mono_ae
                (evalDist.ae_of_forall_mem_support _ _ MeasurableSet.of_discrete fun ⟨a0, n0⟩ hx0Sup => ?_)
              cases a0 with
              | none =>
                  dsimp only
                  simp only [evalPureRew_pure, pure_bind, prEvent_pure, ↓reduceIte, Option.isSome_none,
                    Bool.false_eq_true, add_zero]
                  exact le_rfl
              | some out0 =>
                  cases out0 with
                  | dlr d =>
                      dsimp only
                      simp only [evalPureRew_pure, pure_bind, prEvent_pure, reduceCtorEq, ↓reduceIte]
                      exact bot_le
                  | splitWE w rW e rE =>
                      exact False.elim ((Stage4ErrAux.stage4SolveW_support_spec decode N_max B v0
                        (some (.splitWE w rW e rE), n0) hx0Sup).1 w rW e rE rfl)
                  | single a0 r0 =>
                      dsimp only
                      simp only [Option.isSome_some, ↓reduceIte, reduceCtorEq, zero_add]
                      rw [evalPureRew_bind, bind_assoc, prEvent_bind_eq_lintegral_of_discrete]
                      have hT1 : Pr{let x ← T}[¬ x.1.isSome] =
                          ∫⁻ y1, (if y1.1 = none then (1 : ℝ≥0∞) else 0) ∂𝒟[T] := by
                        rw [prEvent_eq_evalDist_of_discrete, ← MeasureTheory.lintegral_indicator_one MeasurableSet.of_discrete]
                        refine MeasureTheory.lintegral_congr fun ⟨a1, m1⟩ => ?_
                        cases a1 <;> simp [Set.indicator]
                      have hT2 :
                          Pr{let x ← T}[
                            (match x.1 with | some a => badA (keyA v0) (v0.2.2.take sp0.alphaSlot) sp0.alpha a | none => false) = true] =
                          ∫⁻ y1,
                            (match y1.1 with
                             | none => (0 : ℝ≥0∞)
                             | some (alpha1, _) => if sp0.alpha = alpha1 then 1 else 0) ∂𝒟[T] := by
                        rw [prEvent_eq_evalDist_of_discrete, ← MeasureTheory.lintegral_indicator_one MeasurableSet.of_discrete]
                        refine MeasureTheory.lintegral_congr fun ⟨a1, m1⟩ => ?_
                        cases a1 with
                        | none => simp [Set.indicator]
                        | some p1 =>
                            rcases p1 with ⟨alpha1, out1⟩
                            by_cases hEq : sp0.alpha = alpha1
                            · simp only [Set.indicator, Set.mem_ofPred_eq, badA, decide_eq_true_eq, hEq, ↓reduceIte, Pi.one_apply]
                            · simp only [Set.indicator, Set.mem_ofPred_eq, badA, decide_eq_true_eq, hEq, ↓reduceIte]
                      rw [hT1, hT2, ← MeasureTheory.lintegral_add_left Measurable.of_discrete]
                      refine MeasureTheory.lintegral_mono_ae
                        (evalDist.ae_of_forall_mem_support _ _ MeasurableSet.of_discrete fun ⟨a1, m1⟩ hy1Sup => ?_)
                      cases a1 with
                      | none =>
                          dsimp only
                          simp only [evalPureRew_pure, pure_bind, prEvent_pure, ↓reduceIte, add_zero]
                          exact le_rfl
                      | some p1 =>
                          rcases p1 with ⟨alpha1, out1⟩
                          cases out1 with
                          | dlr d =>
                              dsimp only
                              simp only [evalPureRew_pure, pure_bind, prEvent_pure, reduceCtorEq, ↓reduceIte]
                              exact bot_le
                          | splitWE w rW e rE =>
                              exact False.elim (Stage4ErrAux.stage4ContW_firstSuccess_no_splitWE H.hQG decode B
                                (v0.2.2.take sp0.alphaSlot) hPrefLe
                                (stage4OkAlpha decode sp0.alphaSlot sp0.slotsThroughAlpha)
                                (some (alpha1, .splitWE w rW e rE), m1) hy1Sup alpha1 w rW e rE rfl)
                          | single a1 r1 =>
                              dsimp only
                              simp only [reduceCtorEq, ↓reduceIte, zero_add]
                              rw [Stage4ErrAux.prEvent_evalPureRew_ite_none_some]
                              split_ifs with hbeq hEq
                              · exact le_rfl
                              · exact False.elim (hEq (@of_decide_eq_true _ (PrimeField.decEq _ _) hbeq))
                              · exact bot_le
                              · exact bot_le
            · rw [ite_eq_right hCond]; exact bot_le
  -- 4. Reduce `hSupA` RHS to `sum_chain_threeCase_le` at `alphaSlot` (`≤ 8 * (Q + 1) / (nMod - 1)`).
  have hSupToEvent :
      (∫⁻ ω : List Digest32,
        (match runView progDet ω with
         | none => (0 : ℝ≥0∞)
         | some v0 =>
             let key := keyA v0
             let b := slotOfKey key
             if okA key v0 = true ∧ b < N_max then
               match yStar key (ω.take b) with
               | none => 0
               | some a0 =>
                   Pr{let x ← evalPureRew progDet N_max (contW v0)}[
                     (match x.1 with | some a => badA key (ω.take b) a0 a | none => false) = true]
             else 0)
        ∂𝒟[sampleList (Ans := Digest32) N_max]) ≤
      Pr{let ω ← sampleList (Ans := Digest32) N_max}[
        ∃ (ch : List Nat) (v : Stage4View Proj),
          ch.getLastD 0 < v.2.2.length ∧ runView progDet ω = some v ∧ okA ch v = true ∧
          ∃ sp a0, decode v = some sp ∧ yStar ch (ω.take (ch.getLastD 0)) = some a0 ∧ sp.alpha = a0] := by
    rw [prEvent_eq_evalDist_of_discrete, ← MeasureTheory.lintegral_indicator_one MeasurableSet.of_discrete]
    refine MeasureTheory.lintegral_mono_ae
      (evalDist.ae_of_forall_mem_support _ _ MeasurableSet.of_discrete fun ω hω => ?_)
    have hLen : ω.length = N_max := length_of_mem_support_sampleList N_max ω hω
    cases hRun : runView progDet ω with
    | none => exact bot_le
    | some v0 =>
        dsimp only
        by_cases hG : okA (keyA v0) v0 = true ∧ slotOfKey (keyA v0) < N_max
        · rw [ite_eq_left hG]
          cases hy : yStar (keyA v0) (ω.take (slotOfKey (keyA v0))) with
          | none => exact bot_le
          | some a0 =>
              dsimp only
              have hok := hG.1
              dsimp only [okA, stage4OkAlpha] at hok
              cases hd0 : decode v0 with
              | none => simp [hd0] at hok
              | some sp0 =>
                  simp only [hd0, Bool.and_eq_true, beq_iff_eq] at hok
                  have hHasA : sp0.hasAlpha = true := hok.1.1.1
                  have hSlotEq : slotOfKey (keyA v0) = sp0.alphaSlot := hok.1.1.2.symm
                  by_cases hEq : sp0.alpha = a0
                  · have hltV : slotOfKey (keyA v0) < v0.2.2.length := by
                      rw [hSlotEq]; exact (HA.hTraceA ω v0 sp0 hLen hRun hd0 hHasA).1
                    have hmem : ω ∈ {ω' : List Digest32 |
                        ∃ (ch : List Nat) (v : Stage4View Proj),
                          ch.getLastD 0 < v.2.2.length ∧ runView progDet ω' = some v ∧ okA ch v = true ∧
                          ∃ sp a0', decode v = some sp ∧ yStar ch (ω'.take (ch.getLastD 0)) = some a0' ∧ sp.alpha = a0'} :=
                      ⟨keyA v0, v0, hltV, hRun, hG.1, sp0, a0, hd0, hy, hEq⟩
                    rw [Set.indicator_of_mem hmem, Pi.one_apply]
                    exact prEvent_le_one _
                  · have hZero : Pr{let x ← evalPureRew progDet N_max (contW v0)}[
                        (match x.1 with | some a => badA (keyA v0) (ω.take (slotOfKey (keyA v0))) a0 a | none => false) = true] = 0 := by
                      refine (prEvent_eq_zero_iff _ _).mpr fun x hx hhit => ?_
                      cases hx1 : x.1 with
                      | none => simp [hx1] at hhit
                      | some p1 =>
                          rcases p1 with ⟨alpha1, out1⟩
                          simp only [hx1, badA, decide_eq_true_eq] at hhit
                          obtain ⟨sp', hd', halpha'⟩ :=
                            (Stage4ErrAux.stage4ContW_support_spec decode N_max B v0 x hx).2 alpha1 out1 hx1
                          have hspEq : sp' = sp0 := Option.some.inj (hd'.symm.trans hd0)
                          rw [hspEq] at halpha'
                          exact hEq (halpha'.1.trans hhit.symm)
                    rw [hZero]; exact bot_le
        · rw [ite_eq_right hG]; exact bot_le
  have hBoundA :
      Pr{let ω ← sampleList (Ans := Digest32) N_max}[
        ∃ (ch : List Nat) (v : Stage4View Proj),
          ch.getLastD 0 < v.2.2.length ∧ runView progDet ω = some v ∧ okA ch v = true ∧
          ∃ sp a0, decode v = some sp ∧ yStar ch (ω.take (ch.getLastD 0)) = some a0 ∧ sp.alpha = a0] ≤
      (8 : ℝ≥0∞) * (Q + 1 : ℝ≥0∞) / ((FieldModel.modulus F - 1 : Nat) : ℝ≥0∞) := by
    let targetA : List Nat → List Digest32 → Sha256ROSpec.QueryCache → Finset F := fun ch pref _ =>
      match yStar ch pref with
      | none => ∅
      | some a0 => {a0}
    have hCh := Stage4ErrAux.sum_chain_threeCase_le modLimbs ofCanonical fallbackZero false
      H.hMod H.hof H.hBound H.h254 H.h3 H.hQ H.hQG H.hNmax 2 1 13 (by norm_num)
      (by
        simpa only [Nat.cast_ofNat, Nat.cast_one, div_one] using
          sum_lintegral_two_pow_listDupCount_le_two H.hQle H.hNmax H.hGap)
      (by
        simpa using Stage4ErrAux.lintegral_two_pow_listDupCount_mul_fieldPairs_le
          modLimbs ofCanonical H.hMod H.hof H.hBound H.hNmax)
      HA.hUniqA slotOfKey okA hOkASlot HA.hKeyA
      (fun _ _ => ∅) 0 (fun _ _ => by simp)
      targetA 1
      (fun ch pref _ => by dsimp only [targetA]; cases yStar ch pref <;> simp)
      (fun _ _ _ _ _ _ => rfl)
      (fun ch ω v => ∃ sp a0, decode v = some sp ∧ yStar ch (ω.take (ch.getLastD 0)) = some a0 ∧ sp.alpha = a0)
      (by
        intro ω ch v hLen _ hRun hok ⟨sp, a0, hd, hy, hEq⟩
        dsimp only [okA, stage4OkAlpha] at hok
        simp only [hd, Bool.and_eq_true, beq_iff_eq] at hok
        have hHasA : sp.hasAlpha = true := hok.1.1.1
        have hbEq : ch.getLastD 0 = sp.alphaSlot := hok.1.1.2.symm
        obtain ⟨_, hTrA⟩ := HA.hTraceA ω v sp hLen hRun hd hHasA
        obtain ⟨hAlpEq, hDec, hNotExp⟩ := hTrA hok.1.2
        dsimp only [slotOfKey]
        refine ⟨hbEq.symm ▸ hNotExp, fun _ hs => (Finset.notMem_empty _ hs).elim, hbEq.symm ▸ hDec, ?_⟩
        dsimp only [targetA]
        rw [hy, Finset.mem_singleton, hbEq, ← hAlpEq]
        exact hEq)
    refine hCh.trans_eq ?_
    have hEq24 : (3 * 2 * 1 + 2 * (1 + 0 + 1) + 1 * (13 + 1) : Nat) = 3 * 8 := by norm_num
    rw [hEq24]
    have hL : (((3 * 8 : Nat) : ℝ≥0∞) * (Q + 1 : ℝ≥0∞)) =
        (3 : ℝ≥0∞) * ((8 : ℝ≥0∞) * (Q + 1 : ℝ≥0∞)) := by push_cast; ring
    have hR : (((3 * 1 : Nat) : ℝ≥0∞) * ((FieldModel.modulus F - 1 : Nat) : ℝ≥0∞)) =
        (3 : ℝ≥0∞) * ((FieldModel.modulus F - 1 : Nat) : ℝ≥0∞) := by push_cast; ring
    rw [hL, hR]
    exact ENNReal.mul_div_mul_left _ _ (by norm_num) (by norm_num)
  -- 5. Combine `stage4SolveW_fail_le` (`180`) + `hExh` (`2`) + `hBoundA` (`8`) `= 190 ≤ 200`.
  have hW := stage4SolveW_fail_le H B hB
  dsimp only [progDet] at hPt hExh hSupToEvent hBoundA
  have hSupBridge :
      (∫⁻ ω : List Digest32,
        (match runView (detProver >>= verif) ω with
         | none => (0 : ℝ≥0∞)
         | some v0 =>
             let key := keyA v0
             let b := slotOfKey key
             if okA key v0 = true ∧ b < v0.2.2.length then
               ∫⁻ y : Option F,
                 (match y with
                  | none => 0
                  | some yv =>
                      letI : Decidable True := Classical.propDecidable _
                      if True then
                        Pr{let x ← (evalPureRew (detProver >>= verif) N_max
                          (firstSuccessRun (stage4RerunAt (v0.2.2.take b) (okA key) contW) B))}[
                          (match x.1 with | some a => badA key (v0.2.2.take b) yv a | none => false) = true]
                      else 0)
                 ∂𝒟[outerDistA v0]
             else 0)
        ∂𝒟[sampleList (Ans := Digest32) N_max]) ≤
      (∫⁻ ω : List Digest32,
        (match runView (detProver >>= verif) ω with
         | none => (0 : ℝ≥0∞)
         | some v0 =>
             let key := keyA v0
             let b := slotOfKey key
             if okA key v0 = true ∧ b < N_max then
               match yStar key (ω.take b) with
               | none => 0
               | some a0 =>
                   Pr{let x ← evalPureRew (detProver >>= verif) N_max (contW v0)}[
                     (match x.1 with | some a => badA key (ω.take b) a0 a | none => false) = true]
             else 0)
        ∂𝒟[sampleList (Ans := Digest32) N_max]) := by
    refine (le_of_eq (MeasureTheory.lintegral_congr fun ω => ?_)).trans
      (hSupA.trans (le_of_eq (MeasureTheory.lintegral_congr fun ω => ?_)))
    · cases runView (detProver >>= verif) ω with
      | none => rfl
      | some v0 =>
          dsimp only; split_ifs
          · refine MeasureTheory.lintegral_congr fun oy => ?_
            cases oy with
            | none => rfl
            | some yv =>
                dsimp only
                exact Stage4ErrAux.prEvent_congr_pred _ fun x => by cases x.1 <;> rfl
          · rfl
    · cases runView (detProver >>= verif) ω with
      | none => rfl
      | some v0 =>
          dsimp only; split_ifs
          · cases yStar (keyA v0) (ω.take (slotOfKey (keyA v0))) with
            | none => rfl
            | some a0 => exact Stage4ErrAux.prEvent_congr_pred _ fun x => by cases x.1 <;> rfl
          · rfl
  have hColl := hSupBridge.trans (hSupToEvent.trans hBoundA)
  refine (MeasureTheory.lintegral_mono_ae
    (evalDist.ae_of_forall_mem_support _ _ MeasurableSet.of_discrete hPt)).trans ?_
  rw [MeasureTheory.lintegral_add_left Measurable.of_discrete,
    MeasureTheory.lintegral_add_left Measurable.of_discrete]
  refine (add_le_add (add_le_add hW hExh) hColl).trans ?_
  rw [← ENNReal.add_div, ← ENNReal.add_div]
  refine ENNReal.div_le_div_right ?_ _
  have hSumEq :
      ((2 * k * (40 + k) + 6 * k + 180 : Nat) : ℝ≥0∞) * (Q + 1 : ℝ≥0∞) +
        (2 : ℝ≥0∞) * (Q + 1 : ℝ≥0∞) + (8 : ℝ≥0∞) * (Q + 1 : ℝ≥0∞) =
      ((2 * k * (40 + k) + 6 * k + 190 : Nat) : ℝ≥0∞) * (Q + 1 : ℝ≥0∞) := by
    push_cast; ring
  rw [hSumEq]
  gcongr
  omega

/-- Stage-4 Spartan double-check failure-probability bound under `Stage4TraceHyp` + `Stage4AlphaHyp`
+ `rootSlotOf` uniqueness + Stages 1–3 failure bound `stages123Err` (zero `forbHit` loss). -/
theorem stage4DoubleCheck_fail_le {F POut Full Proj : Type} [FieldModel F] [Fintype F] [DecidableEq F]
    {k Q N_max : Nat}
    {modLimbs : Limbs4} {ofCanonical : Limbs4 → F} {fallbackZero fallbackOne : F}
    {detProver : OracleComp Sha256ROSpec POut}
    {verif : POut → OracleComp Sha256ROSpec (Option (Full × Proj × List ByteArray))}
    {decode : Stage4View Proj → Option (DecodedStage4 F k)}
    (H : Stage4TraceHyp modLimbs ofCanonical fallbackZero fallbackOne detProver verif decode Q N_max)
    (HA : Stage4AlphaHyp modLimbs ofCanonical fallbackZero detProver verif decode N_max)
    (rootSlotOf : Stage4View Proj → Option Nat)
    (isSat : Stage4View Proj → Array F → F → Array F → F → Bool)
    (hUniqRoot : SlotUniqueAfterProver detProver verif rootSlotOf)
    (hRootSlot : ∀ ω v sp, ω.length = N_max → runView (detProver >>= verif) ω = some v →
      decode v = some sp → listStrictlyInc sp.slotsThroughC = true → sp.hasAlpha = true →
      ∃ b_root, rootSlotOf v = some b_root ∧ b_root < v.2.2.length)
    (B : Nat) (hB : FieldModel.modulus F - 1 ≤ B)
    (stages123Err : ℝ≥0∞)
    (hStages123 :
      ∀ (candOf : Nat → List Digest32 → Option (Array F × F × Array F × F)),
        (∀ b pref w1 rW1 e1 rE1, candOf b pref = some (w1, rW1, e1, rE1) →
          pref.length = b ∧ w1.size = 2 ^ k ∧ e1.size = 2 ^ k ∧
          ∃ tail v0 sp0 m0, (pref ++ tail).length = N_max ∧
            runView (detProver >>= verif) (pref ++ tail) = some v0 ∧
            rootSlotOf v0 = some b ∧ decode v0 = some sp0 ∧
            listStrictlyInc sp0.slotsThroughC = true ∧ sp0.hasAlpha = true ∧
            (some (.splitWE w1 rW1 e1 rE1), m0) ∈
              support (evalPureRew (detProver >>= verif) N_max (stage4SolveAlpha decode B v0)) ∧
            isSat v0 w1 rW1 e1 rE1 = false) →
        Pr{let ω ← sampleList (Ans := Digest32) N_max}[
          ∃ b v sp w1 rW1 e1 rE1,
            b < N_max ∧ runView (detProver >>= verif) ω = some v ∧
            rootSlotOf v = some b ∧ decode v = some sp ∧
            listStrictlyInc sp.slotsThroughC = true ∧ sp.rU.size = k ∧
            candOf b (ω.take b) = some (w1, rW1, e1, rE1) ∧
            MLE.innerProd w1 (EqPoly.evals sp.rU) + sp.alpha * MLE.innerProd e1 (EqPoly.evals sp.rU) =
              sp.wU + sp.alpha * sp.eU] ≤ stages123Err) :
    letI : MeasurableSpace (List Digest32) := ⊤
    (∫⁻ ω : List Digest32,
      (match runView (detProver >>= verif) ω with
       | none => 0
       | some v0 =>
           match decode v0 with
           | none => 0
           | some sp0 =>
               if listStrictlyInc sp0.slotsThroughC = true ∧ sp0.hasAlpha = true then
                 Pr{let x ← evalPureRew (detProver >>= verif) N_max (stage4DoubleCheck decode rootSlotOf isSat B v0)}[x.1 = none]
               else 0)
      ∂𝒟[sampleList (Ans := Digest32) N_max]) ≤
    ((2 * k * (40 + k) + 6 * k + 201 : Nat) : ℝ≥0∞) * (Q + 1 : ℝ≥0∞) /
      ((FieldModel.modulus F - 1 : Nat) : ℝ≥0∞) + stages123Err := by
  classical
  let : MeasurableSpace (List Digest32) := ⊤
  let : MeasurableSpace (Option (Stage4Out F (2 ^ k)) × Nat) := ⊤
  let : MeasurableSpace (Option (F × Stage4Out F (2 ^ k)) × Nat) := ⊤
  let : MeasurableSpace (Option (Array F × F × Array F × F)) := ⊤
  set progDet := detProver >>= verif
  have hModPos : 0 < FieldModel.modulus F - 1 := by have := H.h254; omega
  have hBpos : 0 < B := lt_of_lt_of_le hModPos hB
  let contW := Stage4ErrAux.stage4ContW decode B
  let slotRoot : Stage4View Proj → Nat := fun v => (rootSlotOf v).getD 0
  let okRoot : Nat → Stage4View Proj → Bool := stage4OkRoot rootSlotOf
  have hOkRootOpt : ∀ b v, okRoot b v = true → rootSlotOf v = some b := by
    intro b v hok; simpa [okRoot, stage4OkRoot] using hok
  have hOkRoot : ∀ b v, okRoot b v = true → slotRoot v = b := by
    intro b v hok; simp [slotRoot, hOkRootOpt b v hok]
  -- 1. Exhaustion bound at `rootSlot` (`≤ 1 * (Q + 1) / (nMod - 1)`).
  have hExhRaw := ack_firstSuccess_exhaust_le H.hQ H.hQG hUniqRoot slotRoot okRoot hOkRootOpt contW B hBpos
  have hExh :
      (∫⁻ ω : List Digest32,
        (match runView progDet ω with
         | none => 0
         | some v0 =>
             if okRoot (slotRoot v0) v0 = true ∧ slotRoot v0 < v0.2.2.length then
               Pr{let x ← evalPureRew progDet N_max (contW v0)}[x.1.isSome] *
                 Pr{let x ← (evalPureRew progDet N_max
                   (firstSuccessRun (stage4RerunAt (v0.2.2.take (slotRoot v0)) (okRoot (slotRoot v0)) contW) B))}[¬ x.1.isSome]
             else 0)
        ∂𝒟[sampleList (Ans := Digest32) N_max]) ≤
      (1 : ℝ≥0∞) * (Q + 1 : ℝ≥0∞) / ((FieldModel.modulus F - 1 : Nat) : ℝ≥0∞) := by
    refine hExhRaw.trans ?_
    rw [one_mul]
    exact ENNReal.div_le_div_left (by exact_mod_cast hB) _
  -- 2. Double-check agreement bound via `ack_firstSuccess_sup_le` + `hStages123`.
  let outerDistDC := Stage4ErrAux.stage4DCOuterDist progDet decode isSat N_max B
  have hOuterLeDC : ∀ v0, okRoot (slotRoot v0) v0 = true →
      Pr{let y ← outerDistDC v0}[y.isSome] ≤ Pr{let x ← evalPureRew progDet N_max (contW v0)}[x.1.isSome] := by
    intro v0 _
    refine le_trans ?_ (Stage4ErrAux.stage4SolveAlpha_isSome_le_contW decode N_max B v0)
    dsimp only [outerDistDC, Stage4ErrAux.stage4DCOuterDist]
    cases hd0 : decode v0 with
    | none => simp
    | some sp0 =>
        dsimp only
        split_ifs with hcond
        · rw [prEvent_bind_eq_lintegral_of_discrete, prEvent_eq_evalDist_of_discrete,
            ← MeasureTheory.lintegral_indicator_one MeasurableSet.of_discrete]
          refine MeasureTheory.lintegral_mono fun ⟨a0, n0⟩ => ?_
          cases a0 with
          | none => simp [Set.indicator]
          | some out0 =>
              have hmem : (some out0, n0) ∈ {x : Option (Stage4Out F (2 ^ k)) × Nat | x.1.isSome = true} := by simp
              rw [Set.indicator_of_mem hmem, Pi.one_apply]
              cases out0 with
              | dlr _ => simp
              | single _ _ => simp
              | splitWE w1 rW1 e1 rE1 => dsimp only; split_ifs <;> simp
        · simp
  let validDC := Stage4ErrAux.stage4DCValid progDet decode rootSlotOf isSat N_max B
  let badDC := Stage4ErrAux.stage4DCBad (F := F) (k := k)
  obtain ⟨yStar, hValYStar, hSupDC⟩ := ack_firstSuccess_sup_le H.hQG slotRoot okRoot hOkRoot
    contW outerDistDC hOuterLeDC validDC badDC B
  -- 3. Pointwise decomposition via `Stage4ErrAux.stage4DoubleCheck_pt_le`.
  have hPt := Stage4ErrAux.stage4DoubleCheck_pt_le H.hQG decode rootSlotOf isSat hRootSlot B
  -- 4. Reduce `hSupDC` RHS directly to `hStages123 yStar`.
  have hSupToS123 :
      (∫⁻ ω : List Digest32,
        (match runView progDet ω with
         | none => (0 : ℝ≥0∞)
         | some v0 =>
             if okRoot (slotRoot v0) v0 = true ∧ slotRoot v0 < N_max then
               match yStar (slotRoot v0) (ω.take (slotRoot v0)) with
               | none => 0
               | some yv =>
                   Pr{let x ← evalPureRew progDet N_max (contW v0)}[
                     (match x.1 with | some a => badDC yv a | none => false) = true]
             else 0)
        ∂𝒟[sampleList (Ans := Digest32) N_max]) ≤ stages123Err := by
    refine le_trans ?_ (hStages123 yStar fun b pref w1 rW1 e1 rE1 hy =>
      hValYStar b pref (w1, rW1, e1, rE1) hy)
    rw [prEvent_eq_evalDist_of_discrete, ← MeasureTheory.lintegral_indicator_one MeasurableSet.of_discrete]
    refine MeasureTheory.lintegral_mono_ae
      (evalDist.ae_of_forall_mem_support _ _ MeasurableSet.of_discrete fun ω hω => ?_)
    cases hRun : runView progDet ω with
    | none => exact bot_le
    | some v0 =>
        dsimp only
        by_cases hG : okRoot (slotRoot v0) v0 = true ∧ slotRoot v0 < N_max
        · rw [ite_eq_left hG]
          cases hy : yStar (slotRoot v0) (ω.take (slotRoot v0)) with
          | none => exact bot_le
          | some q =>
              rcases q with ⟨w1, rW1, e1, rE1⟩
              dsimp only
              by_cases hEx : ∃ x ∈ support (evalPureRew progDet N_max (contW v0)),
                  (match x.1 with | some a => badDC (w1, rW1, e1, rE1) a | none => false) = true
              · obtain ⟨x2, hx2Sup, hx2Hit⟩ := hEx
                cases hx21 : x2.1 with
                | none => simp [hx21] at hx2Hit
                | some p2 =>
                    rcases p2 with ⟨alpha2, out2⟩
                    cases out2 with
                    | dlr _ => simp [hx21, badDC, Stage4ErrAux.stage4DCBad] at hx2Hit
                    | splitWE _ _ _ _ => simp [hx21, badDC, Stage4ErrAux.stage4DCBad] at hx2Hit
                    | single a2 r2 =>
                        simp only [hx21, badDC, Stage4ErrAux.stage4DCBad, decide_eq_true_eq] at hx2Hit
                        obtain ⟨sp, hd, halpha, hsingle⟩ :=
                          (Stage4ErrAux.stage4ContW_support_spec decode N_max B v0 x2 hx2Sup).2 alpha2 (.single a2 r2) hx21
                        obtain ⟨ha2Sz, hrU, hIncC, hipA2⟩ := hsingle a2 r2 rfl
                        obtain ⟨_, hw1Sz, he1Sz, _⟩ := hValYStar (slotRoot v0) (ω.take (slotRoot v0)) (w1, rW1, e1, rE1) hy
                        have ha2Eq : a2 = stage4LinComb2Arr (2 ^ k) 1 w1 alpha2 e1 := by
                          refine Stage4ErrAux.array_eq_of_getD_eq a2 _ ha2Sz
                            (by dsimp only [stage4LinComb2Arr]; rw [Array.size_ofFn]) fun i => ?_
                          rw [hx2Hit i]
                          dsimp only [stage4LinComb2Arr]
                          rw [ArrayLemmas.array_getD_eq_getElem (Array.ofFn _) i.val 0
                            (by rw [Array.size_ofFn]; exact i.isLt),
                            Array.getElem_ofFn, one_mul]
                        have hipComb : MLE.innerProd w1 (EqPoly.evals sp.rU) +
                            sp.alpha * MLE.innerProd e1 (EqPoly.evals sp.rU) = sp.wU + sp.alpha * sp.eU := by
                          have h1 := Stage4ErrAux.innerProd_stage4LinComb2Arr (2 ^ k) 1 alpha2 w1 e1
                            (EqPoly.evals sp.rU) hw1Sz he1Sz (by rw [EqPoly.evals_size, hrU])
                          rw [← ha2Eq, hipA2, one_mul, ← halpha] at h1
                          exact h1.symm
                        have hmem : ω ∈ {ω' : List Digest32 |
                            ∃ b v sp' w1' rW1' e1' rE1',
                              b < N_max ∧ runView (detProver >>= verif) ω' = some v ∧
                              rootSlotOf v = some b ∧ decode v = some sp' ∧
                              listStrictlyInc sp'.slotsThroughC = true ∧ sp'.rU.size = k ∧
                              yStar b (ω'.take b) = some (w1', rW1', e1', rE1') ∧
                              MLE.innerProd w1' (EqPoly.evals sp'.rU) + sp'.alpha * MLE.innerProd e1' (EqPoly.evals sp'.rU) =
                                sp'.wU + sp'.alpha * sp'.eU} :=
                          ⟨slotRoot v0, v0, sp, w1, rW1, e1, rE1, hG.2, hRun,
                            hOkRootOpt (slotRoot v0) v0 hG.1, hd, hIncC, hrU, hy, hipComb⟩
                        rw [Set.indicator_of_mem hmem, Pi.one_apply]
                        exact prEvent_le_one _
              · exact le_trans (le_of_eq ((prEvent_eq_zero_iff _ _).mpr fun x hx hhit =>
                  hEx ⟨x, hx, by cases hx1 : x.1 with | none => simp [hx1] at hhit | some _ => simpa [hx1] using hhit⟩)) bot_le
        · rw [ite_eq_right hG]; exact bot_le
  -- 5. Combine `stage4SolveAlpha_fail_le` (`200`) + `hExh` (`1`) + `hSupDC.trans hSupToS123` (`stages123Err`).
  have hAlpha := stage4SolveAlpha_fail_le H HA B hB
  dsimp only [progDet] at hPt hExh hSupToS123
  have hSupBridge :
      (∫⁻ ω : List Digest32,
        (match runView (detProver >>= verif) ω with
         | none => (0 : ℝ≥0∞)
         | some v0 =>
             if okRoot (slotRoot v0) v0 = true ∧ slotRoot v0 < v0.2.2.length then
               ∫⁻ y : Option (Array F × F × Array F × F),
                 (match y with
                  | none => 0
                  | some yv =>
                      letI : Decidable (validDC (slotRoot v0) (v0.2.2.take (slotRoot v0)) yv) :=
                        Classical.propDecidable _
                      if validDC (slotRoot v0) (v0.2.2.take (slotRoot v0)) yv then
                        Pr{let x ← (evalPureRew (detProver >>= verif) N_max
                          (firstSuccessRun (stage4RerunAt (v0.2.2.take (slotRoot v0)) (okRoot (slotRoot v0)) contW) B))}[
                          (match x.1 with | some a => badDC yv a | none => false) = true]
                      else 0)
                 ∂𝒟[outerDistDC v0]
             else 0)
        ∂𝒟[sampleList (Ans := Digest32) N_max]) ≤
      (∫⁻ ω : List Digest32,
        (match runView (detProver >>= verif) ω with
         | none => (0 : ℝ≥0∞)
         | some v0 =>
             if okRoot (slotRoot v0) v0 = true ∧ slotRoot v0 < N_max then
               match yStar (slotRoot v0) (ω.take (slotRoot v0)) with
               | none => 0
               | some yv =>
                   Pr{let x ← evalPureRew (detProver >>= verif) N_max (contW v0)}[
                     (match x.1 with | some a => badDC yv a | none => false) = true]
             else 0)
        ∂𝒟[sampleList (Ans := Digest32) N_max]) := by
    refine (le_of_eq (MeasureTheory.lintegral_congr fun ω => ?_)).trans
      (hSupDC.trans (le_of_eq (MeasureTheory.lintegral_congr fun ω => ?_)))
    · cases runView (detProver >>= verif) ω with
      | none => rfl
      | some v0 =>
          dsimp only; split_ifs
          · refine MeasureTheory.lintegral_congr fun oy => ?_
            cases oy with
            | none => rfl
            | some yv =>
                by_cases hv : validDC (slotRoot v0) (v0.2.2.take (slotRoot v0)) yv
                · dsimp only; rw [ite_eq_left hv, ite_eq_left hv]
                  exact Stage4ErrAux.prEvent_congr_pred _ fun x => by cases x.1 <;> rfl
                · dsimp only; rw [ite_eq_right hv, ite_eq_right hv]
          · rfl
    · cases runView (detProver >>= verif) ω with
      | none => rfl
      | some v0 =>
          dsimp only; split_ifs
          · cases yStar (slotRoot v0) (ω.take (slotRoot v0)) with
            | none => rfl
            | some yv => exact Stage4ErrAux.prEvent_congr_pred _ fun x => by cases x.1 <;> rfl
          · rfl
  have hS123 := hSupBridge.trans hSupToS123
  refine (MeasureTheory.lintegral_mono_ae
    (evalDist.ae_of_forall_mem_support _ _ MeasurableSet.of_discrete hPt)).trans ?_
  rw [MeasureTheory.lintegral_add_left Measurable.of_discrete,
    MeasureTheory.lintegral_add_left Measurable.of_discrete]
  refine (add_le_add (add_le_add hAlpha hExh) hS123).trans_eq ?_
  congr 1
  rw [← ENNReal.add_div]
  congr 1; push_cast; ring

end BellaNova.Nova.Protocol
