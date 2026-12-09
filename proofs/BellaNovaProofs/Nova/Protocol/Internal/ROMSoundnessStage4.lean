module

public import BellaNovaProofs.Nova.Protocol.Internal.ROMSoundnessCore

/-!
# Generic Stage-4 Affine-Tracked Ratchet Rewinder & Probabilistic Engine (`ROMSoundnessStage4`)

Shared across both `IPA` (`ROMSoundnessIPA`) and `Spartan` (`ROMSoundnessSpartan`):
1. `sha256BirthdayBound_ratchet_slack` & ratchet/expand collision decomposition (`randomOracle_prefix_marginal`).
2. Generic affine-tracked Stage-4 ratchet rewinder (`stage4SolveBase`, `stage4SolveC`, `stage4SolveU`,
   `stage4SolveW`, `stage4SolveAlpha`, `stage4DoubleCheck`) and algebraic extraction soundness.
3. Pure-tape `evalPureRew`, `SlotUniqueAfterProver`, `ack_firstSuccess_{cost,exhaust,sup,hit}_le`,
   `sampleList_martingale_weighted_bound`, and exact expected-call bounds (`4 * 3^k * (Q + 1)` /
   `16 * 3^k * (Q + 1)`).
-/

@[expose] public section

namespace BellaNova.Nova.Protocol

open BellaNova BellaNova.Nova OracleComp OracleSpec
open scoped ENNReal

/-! ### Section 1: Ratchet-Only `sha256BirthdayBound` Slack & Prefix-Marginal Coupling -/

/-- Exact slack inside `sha256BirthdayBound (Q + (R + 1) * (1 + transcriptSqueezeMaxAttempts))`
over the ratchet-only collision bound `((Q + R) * (Q + R - 1) / 2) / 2^256 + (1024 * R^2) / 2^256`.
For any field modulus `2^254 < nMod`, `8 * (nMod - 1) ≥ 2^257`, leaving at least
`((256 * R + 256) * Q + 131072 * R^2) / (nMod - 1)` of slack. -/
lemma sha256BirthdayBound_ratchet_slack {nMod Q R : Nat}
    (h254 : 2 ^ 254 < nMod) (hR : 1 ≤ R) :
    (((Q + R) * (Q + R - 1) / 2 : Nat) : ℝ≥0∞) / (2 ^ 256 : ℝ≥0∞) +
      ((1024 * R * R : Nat) : ℝ≥0∞) / (2 ^ 256 : ℝ≥0∞) +
      (((256 * R + 256) * Q + 131072 * R * R : Nat) : ℝ≥0∞) / ((nMod - 1 : Nat) : ℝ≥0∞) ≤
    sha256BirthdayBound (Q + (R + 1) * (1 + transcriptSqueezeMaxAttempts)) := by
  have hModGe : 2 ^ 254 ≤ nMod - 1 := by omega
  have hModPos : (0 : Nat) < nMod - 1 := by omega
  have hDivMod : ∀ A : Nat,
      (A : ℝ≥0∞) / ((nMod - 1 : Nat) : ℝ≥0∞) ≤ ((4 * A : Nat) : ℝ≥0∞) / (2 ^ 256 : ℝ≥0∞) := by
    intro A
    have hne1 : ((nMod - 1 : Nat) : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr hModPos.ne'
    have htop1 : ((nMod - 1 : Nat) : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top _
    have hne2 : (2 ^ 256 : ℝ≥0∞) ≠ 0 := by norm_num
    have htop2 : (2 ^ 256 : ℝ≥0∞) ≠ ⊤ := by norm_num
    rw [ENNReal.div_le_iff hne1 htop1, div_eq_mul_inv, mul_right_comm, ← div_eq_mul_inv,
      ENNReal.le_div_iff_mul_le (Or.inl hne2) (Or.inl htop2)]
    have hnat : A * 2 ^ 256 ≤ 4 * A * (nMod - 1) := by
      have h4 : 2 ^ 256 ≤ 4 * (nMod - 1) := by
        have hpow : 2 ^ 256 = 4 * 2 ^ 254 := by
          change 2 ^ (2 + 254) = 2 ^ 2 * 2 ^ 254
          exact Nat.pow_add 2 2 254
        rw [hpow]; exact Nat.mul_le_mul_left 4 hModGe
      calc A * 2 ^ 256 ≤ A * (4 * (nMod - 1)) := Nat.mul_le_mul_left A h4
        _ = 4 * A * (nMod - 1) := by ring
    exact_mod_cast hnat
  let M := Q + (R + 1) * (1 + transcriptSqueezeMaxAttempts)
  have hM : M = Q + 1025 * R + 1025 := by
    dsimp only [M, transcriptSqueezeMaxAttempts]; ring
  have hEven1 : 2 ∣ (Q + R) * (Q + R - 1) := by
    rcases Nat.even_or_odd (Q + R) with ⟨t, ht⟩ | ⟨t, ht⟩
    · refine ⟨t * (Q + R - 1), ?_⟩; rw [ht]; ring
    · have hsub : Q + R - 1 = 2 * t := by omega
      refine ⟨(Q + R) * t, ?_⟩; rw [hsub]; ring
  have hEven2 : 2 ∣ M * (M - 1) := by
    rcases Nat.even_or_odd M with ⟨t, ht⟩ | ⟨t, ht⟩
    · refine ⟨t * (M - 1), ?_⟩; rw [ht]; ring
    · have hsub : M - 1 = 2 * t := by omega
      refine ⟨M * t, ?_⟩; rw [hsub]; ring
  have hNat :
      (Q + R) * (Q + R - 1) / 2 + 1024 * R * R + 4 * ((256 * R + 256) * Q + 131072 * R * R) ≤
        M * (M - 1) / 2 := by
    have h2 :
        2 * ((Q + R) * (Q + R - 1) / 2 + 1024 * R * R + 4 * ((256 * R + 256) * Q + 131072 * R * R)) ≤
          2 * (M * (M - 1) / 2) := by
      rw [Nat.mul_add, Nat.mul_add, Nat.mul_div_cancel' hEven1, Nat.mul_div_cancel' hEven2]
      have hM1 : M - 1 = Q + 1025 * R + 1024 := by omega
      rw [hM1, hM]
      have hQR1 : Q + R - 1 ≤ Q + R := Nat.sub_le _ _
      have hQR : (Q + R) * (Q + R - 1) ≤ (Q + R) * (Q + R) := Nat.mul_le_mul_left _ hQR1
      nlinarith
    omega
  calc (((Q + R) * (Q + R - 1) / 2 : Nat) : ℝ≥0∞) / (2 ^ 256 : ℝ≥0∞) +
        ((1024 * R * R : Nat) : ℝ≥0∞) / (2 ^ 256 : ℝ≥0∞) +
        (((256 * R + 256) * Q + 131072 * R * R : Nat) : ℝ≥0∞) / ((nMod - 1 : Nat) : ℝ≥0∞)
      ≤ (((Q + R) * (Q + R - 1) / 2 : Nat) : ℝ≥0∞) / (2 ^ 256 : ℝ≥0∞) +
        ((1024 * R * R : Nat) : ℝ≥0∞) / (2 ^ 256 : ℝ≥0∞) +
        ((4 * ((256 * R + 256) * Q + 131072 * R * R) : Nat) : ℝ≥0∞) / (2 ^ 256 : ℝ≥0∞) :=
        add_le_add le_rfl (hDivMod _)
    _ = (((Q + R) * (Q + R - 1) / 2 + 1024 * R * R +
          4 * ((256 * R + 256) * Q + 131072 * R * R) : Nat) : ℝ≥0∞) / (2 ^ 256 : ℝ≥0∞) := by
        rw [← ENNReal.add_div, ← ENNReal.add_div]; push_cast; rfl
    _ ≤ ((M * (M - 1) / 2 : Nat) : ℝ≥0∞) / (2 ^ 256 : ℝ≥0∞) :=
        ENNReal.div_le_div_right (by exact_mod_cast hNat) _
    _ = ((M * (M - 1) : Nat) : ℝ≥0∞) / (2 * 2 ^ 256 : ℝ≥0∞) := by
        obtain ⟨t, ht⟩ := hEven2
        have hdiv : M * (M - 1) / 2 = t := by omega
        rw [hdiv, ht]
        push_cast
        rw [ENNReal.mul_div_mul_left _ _ (by norm_num) (by norm_num)]
    _ ≤ sha256BirthdayBound M := by
        dsimp only [sha256BirthdayBound]
        refine ENNReal.div_le_div_right ?_ _
        exact_mod_cast Nat.mul_le_mul (by omega : M ≤ M + 2) (by omega : M - 1 ≤ M + 1)

/-- Once `t ≥ 182 * 2^121`, `sha256BirthdayBound t ≥ 1` (`182^2 = 33124 > 32768 = 2^15`),
so any ROM knowledge soundness bound containing `sha256BirthdayBound t` holds trivially for the
0-rerun rewinder `fun _ => pure none`. -/
lemma sha256BirthdayBound_ge_one_of_ge {t : Nat} (ht : 182 * 2 ^ 121 ≤ t) :
    (1 : ℝ≥0∞) ≤ sha256BirthdayBound t := by
  dsimp only [sha256BirthdayBound]
  rw [ENNReal.le_div_iff_mul_le (Or.inl (by norm_num)) (Or.inl (by norm_num)), one_mul]
  have hNat : 2 * 2 ^ 256 ≤ (t + 2) * (t + 1) := by
    have h1 : 182 * 2 ^ 121 ≤ t + 2 := by omega
    have h2 : 182 * 2 ^ 121 ≤ t + 1 := by omega
    have hsq : 2 * 2 ^ 256 ≤ (182 * 2 ^ 121) * (182 * 2 ^ 121) := by norm_num
    exact le_trans hsq (Nat.mul_le_mul h1 h2)
  exact_mod_cast hNat

/-- Pre-running an arbitrary `OracleComp Sha256ROSpec α` before `oa2` on `Sha256ROSpec.randomOracle`
does not change the marginal distribution of `oa2`'s return value and final cache restriction
(actually the return value of `oa2`, and by extension any pure function of `oa2`'s trace!). -/
lemma randomOracle_prefix_marginal {α β : Type}
    (oa1 : OracleComp Sha256ROSpec α) (oa2 : OracleComp Sha256ROSpec β) :
    ∀ cache : Sha256ROSpec.QueryCache,
      (Prod.fst <$> (simulateQ Sha256ROSpec.randomOracle (oa1 *> oa2)).run cache) =ᵈ
      (Prod.fst <$> (simulateQ Sha256ROSpec.randomOracle oa2).run cache) := by
  induction oa1 using OracleComp.inductionOn with
  | pure x =>
      intro cache
      simp only [SeqRight.seqRight, pure_bind]
      exact EvalDistEq.rfl
  | query_bind q k ih =>
      intro cache
      have hbind : ((liftM (Sha256ROSpec.query q) >>= k) *> oa2) =
          (liftM (Sha256ROSpec.query q) >>= fun d => k d *> oa2) := by
        simp only [SeqRight.seqRight, bind_assoc]
      rw [hbind, simulateQ_bind, simulateQ_spec_query, StateT.run_bind, randomOracle.run_eq]
      cases hq : cache q with
      | some v =>
          simp only [pure_bind]
          exact ih v cache
      | none =>
          simp only [bind_assoc, pure_bind, map_bind]
          have h1 : (do
              let d ← ($ᵗ Digest32 : ProbComp Digest32)
              Prod.fst <$> (simulateQ Sha256ROSpec.randomOracle (k d *> oa2)).run (cache.cacheQuery q d)) =ᵈ
            (do
              let d ← ($ᵗ Digest32 : ProbComp Digest32)
              Prod.fst <$> (simulateQ Sha256ROSpec.randomOracle oa2).run (cache.cacheQuery q d)) :=
            EvalDistEq.bind_right _ fun d => ih d (cache.cacheQuery q d)
          refine h1.trans ?_
          have hpre := presampleCache_single_evalDistEq oa2 cache q hq
          have hmap := hpre.map Prod.fst
          have hmap' : (do
              let d ← ($ᵗ Digest32 : ProbComp Digest32)
              Prod.fst <$> (simulateQ Sha256ROSpec.randomOracle oa2).run (cache.cacheQuery q d)) =ᵈ
            (do
              let p ← (simulateQ Sha256ROSpec.randomOracle oa2).run cache
              let _ ← fillMissingCache [q] p.2
              pure p.1) := by
            simpa only [map_bind, Functor.map_map, bind_assoc, pure_bind, map_pure] using hmap
          refine hmap'.trans ?_
          have hdrop : (do
              let p ← (simulateQ Sha256ROSpec.randomOracle oa2).run cache
              let _ ← fillMissingCache [q] p.2
              pure p.1) =ᵈ
            (do
              let p ← (simulateQ Sha256ROSpec.randomOracle oa2).run cache
              pure p.1) := by
            refine EvalDistEq.bind_right _ fun p =>
              OracleComp.EvalDistEq.bind_const (fillMissingCache [q] p.2) (pure p.1)
          exact hdrop.trans (by rw [map_eq_bind_pure_comp]; rfl)

/-! ### Section 1B: Ratchet-Only Collision & Ordering Tracker (`RatchetTrackState`) -/

structure RatchetTrackState where
  cache : Sha256ROSpec.QueryCache := ∅
  births : ByteArray → Option Nat := fun _ => none
  realized : Array Digest32 := #[]
  forbHit : Bool := false
  forbidden : Finset Digest32 := ∅
  reachable : Finset Digest32 := ∅

def ratchetTrackStep (firstLabels : List String) (q : ByteArray) (d : Digest32)
    (st : RatchetTrackState) : RatchetTrackState :=
  let isReach : Bool :=
    !isExpandQuery q &&
      (isFirstRatchetQuery firstLabels q ||
        match ratchetSeedOf q with
        | some s => decide (s ∈ st.reachable)
        | none => false)
  let forbHit' : Bool := st.forbHit || (!isExpandQuery q && decide (d ∈ st.forbidden))
  let forbidden' : Finset Digest32 :=
    if isReach then insert d st.forbidden
    else match expandSeedOf q with
      | some (s, _) => insert s st.forbidden
      | none => match ratchetSeedOf q with
        | some s => insert s st.forbidden
        | none => insert d st.forbidden
  let reachable' : Finset Digest32 := if isReach then insert d st.reachable else st.reachable
  { cache := st.cache.cacheQuery q d
    births := Function.update st.births q (some st.realized.size)
    realized := st.realized.push d
    forbHit := forbHit'
    forbidden := forbidden'
    reachable := reachable' }

def ratchetTrackEval (firstLabels : List String) (tape : List Digest32) :
    ∀ {α : Type}, OracleComp Sha256ROSpec α → RatchetTrackState → α × RatchetTrackState
  | _, oa, st =>
      OracleComp.construct
        (fun x st => (x, st))
        (fun q _ ih st =>
          match st.cache q with
          | some v => ih v st
          | none =>
              let d := tape.getD st.realized.size default
              ih d (ratchetTrackStep firstLabels q d st))
        oa st

lemma ratchetTrackEval_pure (firstLabels : List String) (tape : List Digest32)
    {α : Type} (x : α) (st : RatchetTrackState) :
    ratchetTrackEval firstLabels tape (pure x) st = (x, st) := rfl

lemma ratchetTrackEval_query_bind (firstLabels : List String) (tape : List Digest32)
    {α : Type} (q : ByteArray) (k : Digest32 → OracleComp Sha256ROSpec α) (st : RatchetTrackState) :
    ratchetTrackEval firstLabels tape (liftM (Sha256ROSpec.query q) >>= k) st =
      match st.cache q with
      | some v => ratchetTrackEval firstLabels tape (k v) st
      | none =>
          let d := tape.getD st.realized.size default
          ratchetTrackEval firstLabels tape (k d) (ratchetTrackStep firstLabels q d st) := rfl

lemma ratchetTrackEval_bind (firstLabels : List String) (tape : List Digest32)
    {α β : Type} (oa : OracleComp Sha256ROSpec α) (k : α → OracleComp Sha256ROSpec β)
    (st : RatchetTrackState) :
    ratchetTrackEval firstLabels tape (oa >>= k) st =
      let res := ratchetTrackEval firstLabels tape oa st
      ratchetTrackEval firstLabels tape (k res.1) res.2 := by
  induction oa using OracleComp.inductionOn generalizing st with
  | pure x => rfl
  | query_bind q k0 ih =>
      rw [bind_assoc, ratchetTrackEval_query_bind, ratchetTrackEval_query_bind]
      cases hq : st.cache q with
      | some v => exact ih v st
      | none => exact ih _ _

lemma ratchetTrackEval_detEval (firstLabels : List String) (tape : List Digest32)
    {α : Type} (oa : OracleComp Sha256ROSpec α) (st : RatchetTrackState) :
    let res := ratchetTrackEval firstLabels tape oa st
    (res.1, res.2.cache, res.2.births, res.2.realized) =
      detEval (fun _ d => d) default tape oa st.cache st.births st.realized := by
  induction oa using OracleComp.inductionOn generalizing st with
  | pure x => rfl
  | query_bind q k ih =>
      rw [ratchetTrackEval_query_bind, detEval_query_bind]
      cases hq : st.cache q with
      | some v => exact ih v st
      | none => exact ih _ _

lemma ratchetTrackEval_append_extra (firstLabels : List String)
    {α : Type} (oa : OracleComp Sha256ROSpec α) :
    ∀ (rem : Nat), OracleComp.IsTotalQueryBound oa rem →
    ∀ (pref extra : List Digest32) (st : RatchetTrackState),
      st.realized.size + rem ≤ pref.length →
      ratchetTrackEval firstLabels (pref ++ extra) oa st =
        ratchetTrackEval firstLabels pref oa st := by
  induction oa using OracleComp.inductionOn with
  | pure x => intro _ _ _ _ _ _; rfl
  | query_bind q k ih =>
      intro rem hrem pref extra st hlen
      rw [isTotalQueryBound_query_bind_iff] at hrem
      have hpos : 0 < rem := hrem.1
      rw [ratchetTrackEval_query_bind, ratchetTrackEval_query_bind]
      cases hq : st.cache q with
      | some v => exact ih v (rem - 1) (hrem.2 v) pref extra st (by omega)
      | none =>
          have hlt : st.realized.size < pref.length := by omega
          have hget : (pref ++ extra).getD st.realized.size default =
              pref.getD st.realized.size default := by
            rw [List.getD_eq_getElem?_getD, List.getElem?_append_left hlt, List.getD_eq_getElem?_getD]
          rw [hget]
          exact ih _ (rem - 1) (hrem.2 _) pref extra _
            (by dsimp only [ratchetTrackStep]; rw [Array.size_push]; omega)

lemma ratchetTrackStep_forbidden_card_le (firstLabels : List String) (q : ByteArray)
    (d : Digest32) (st : RatchetTrackState) :
    (ratchetTrackStep firstLabels q d st).forbidden.card ≤ st.forbidden.card + 1 := by
  dsimp only [ratchetTrackStep]
  split_ifs
  · exact Finset.card_insert_le _ _
  · cases expandSeedOf q with
    | some _ => exact Finset.card_insert_le _ _
    | none =>
        cases ratchetSeedOf q with
        | some _ => exact Finset.card_insert_le _ _
        | none => exact Finset.card_insert_le _ _

lemma ratchetTrackEval_forbHit_mono (firstLabels : List String) (tape : List Digest32)
    {α : Type} (oa : OracleComp Sha256ROSpec α) (st : RatchetTrackState)
    (h : st.forbHit = true) :
    (ratchetTrackEval firstLabels tape oa st).2.forbHit = true := by
  induction oa using OracleComp.inductionOn generalizing st with
  | pure x => exact h
  | query_bind q k ih =>
      rw [ratchetTrackEval_query_bind]
      cases hq : st.cache q with
      | some v => exact ih v st h
      | none => exact ih _ _ (by simp [ratchetTrackStep, h])

structure RatchetCacheTapeInv (tape : List Digest32) (st : RatchetTrackState) : Prop where
  none_iff : ∀ q, st.cache q = none ↔ st.births q = none
  births_ok : ∀ q b, st.births q = some b →
    b < st.realized.size ∧ st.cache q = some (tape.getD b default) ∧
      st.realized[b]? = some (tape.getD b default)

lemma ratchetCacheTapeInv_empty (tape : List Digest32) : RatchetCacheTapeInv tape {} where
  none_iff _ := ⟨fun _ => rfl, fun _ => rfl⟩
  births_ok _ _ h := by cases h

lemma ratchetCacheTapeInv_step (firstLabels : List String) (tape : List Digest32)
    (q : ByteArray) (st : RatchetTrackState) (hq : st.cache q = none)
    (hinv : RatchetCacheTapeInv tape st) :
    RatchetCacheTapeInv tape (ratchetTrackStep firstLabels q (tape.getD st.realized.size default) st) := by
  let d := tape.getD st.realized.size default
  have hcache_eq : ∀ q', (ratchetTrackStep firstLabels q d st).cache q' =
      if q' = q then some d else st.cache q' := fun q' => by
    dsimp only [ratchetTrackStep, OracleSpec.QueryCache.cacheQuery]
    by_cases hqq : q' = q <;> simp [Function.update, hqq]
  have hbirths_eq : ∀ q', (ratchetTrackStep firstLabels q d st).births q' =
      if q' = q then some st.realized.size else st.births q' := fun q' => by
    dsimp only [ratchetTrackStep]
    by_cases hqq : q' = q <;> simp [Function.update, hqq]
  refine ⟨?_, ?_⟩
  · intro q'
    rw [hcache_eq, hbirths_eq]
    by_cases hqq : q' = q
    · simp [hqq]
    · simp [hqq, hinv.none_iff q']
  · intro q' b hb
    rw [hbirths_eq] at hb
    by_cases hqq : q' = q
    · subst hqq
      simp only [↓reduceIte, Option.some.injEq] at hb
      subst hb
      refine ⟨by dsimp only [ratchetTrackStep]; rw [Array.size_push]; omega, ?_, ?_⟩
      · rw [hcache_eq, ite_eq_left rfl]
      · dsimp only [ratchetTrackStep]; rw [Array.getElem?_push_size]
    · simp only [hqq, ↓reduceIte] at hb
      obtain ⟨hlt, hcq, hreal⟩ := hinv.births_ok q' b hb
      refine ⟨by dsimp only [ratchetTrackStep]; rw [Array.size_push]; omega, ?_, ?_⟩
      · rwa [hcache_eq, ite_eq_right hqq]
      · dsimp only [ratchetTrackStep]
        rw [Array.getElem?_push_lt hlt, ← Array.getElem?_eq_getElem hlt]
        exact hreal

structure RatchetForbOrderInv (firstLabels : List String) (st : RatchetTrackState) : Prop where
  reach_sub : st.reachable ⊆ st.forbidden
  expand_in_forb : ∀ q, st.cache q ≠ none → ∀ s ctr, expandSeedOf q = some (s, ctr) →
    s ∈ st.forbidden
  ratchet_in_forb : ∀ q d, st.cache q = some d → !isExpandQuery q = true →
    !isFirstRatchetQuery firstLabels q = true → ∀ s, ratchetSeedOf q = some s → s ∈ st.forbidden
  reach_mem : ∀ q d, st.cache q = some d → !isExpandQuery q = true →
    (isFirstRatchetQuery firstLabels q = true ∨ ∃ s, ratchetSeedOf q = some s ∧ s ∈ st.reachable) →
    d ∈ st.reachable
  order_lt : ∀ q1 d1, st.cache q1 = some d1 → !isExpandQuery q1 = true →
    (isFirstRatchetQuery firstLabels q1 = true ∨ ∃ s, ratchetSeedOf q1 = some s ∧ s ∈ st.reachable) →
    ∀ q2, st.cache q2 ≠ none →
      ((∃ ctr, expandSeedOf q2 = some (d1, ctr)) ∨
        (!isExpandQuery q2 = true ∧ !isFirstRatchetQuery firstLabels q2 = true ∧
          ratchetSeedOf q2 = some d1)) →
      ∃ b1 b2, st.births q1 = some b1 ∧ st.births q2 = some b2 ∧ b1 < b2

lemma ratchetForbOrderInv_empty (firstLabels : List String) : RatchetForbOrderInv firstLabels {} where
  reach_sub _ h := by simp at h
  expand_in_forb _ h := by simp at h
  ratchet_in_forb _ _ h := by simp at h
  reach_mem _ _ h := by simp at h
  order_lt _ _ h := by simp at h

lemma ratchetForbOrderInv_step (firstLabels : List String) (tape : List Digest32)
    (q : ByteArray) (st : RatchetTrackState) (hq : st.cache q = none)
    (hc : RatchetCacheTapeInv tape st) (hfo : RatchetForbOrderInv firstLabels st)
    (hfh : (ratchetTrackStep firstLabels q (tape.getD st.realized.size default) st).forbHit = false) :
    RatchetForbOrderInv firstLabels
      (ratchetTrackStep firstLabels q (tape.getD st.realized.size default) st) := by
  let d := tape.getD st.realized.size default
  let st' := ratchetTrackStep firstLabels q d st
  have hnot_hit : (!isExpandQuery q) = true → d ∉ st.forbidden := by
    intro hne hd
    have : st'.forbHit = true := by
      dsimp only [st', ratchetTrackStep]
      simp [hne, hd]
    rw [hfh] at this
    exact Bool.false_ne_true this
  have hforb_sub : st.forbidden ⊆ st'.forbidden := by
    intro x hx
    dsimp only [st', ratchetTrackStep]
    split_ifs
    · exact Finset.mem_insert_of_mem hx
    · cases expandSeedOf q with
      | some _ => exact Finset.mem_insert_of_mem hx
      | none =>
          cases ratchetSeedOf q with
          | some _ => exact Finset.mem_insert_of_mem hx
          | none => exact Finset.mem_insert_of_mem hx
  have hreach_sub_old : st.reachable ⊆ st'.reachable := by
    intro x hx
    dsimp only [st', ratchetTrackStep]
    split_ifs
    · exact Finset.mem_insert_of_mem hx
    · exact hx
  have hcache_eq : ∀ q', st'.cache q' = if q' = q then some d else st.cache q' := fun q' => by
    dsimp only [st', ratchetTrackStep, OracleSpec.QueryCache.cacheQuery]
    by_cases hqq : q' = q <;> simp [Function.update, hqq]
  have hbirths_eq : ∀ q', st'.births q' = if q' = q then some st.realized.size else st.births q' :=
    fun q' => by
      dsimp only [st', ratchetTrackStep]
      by_cases hqq : q' = q <;> simp [Function.update, hqq]
  have hreach_sub : st'.reachable ⊆ st'.forbidden := by
    intro x hx
    dsimp only [st', ratchetTrackStep] at hx
    split_ifs at hx with hr
    · rcases Finset.mem_insert.mp hx with rfl | hx'
      · dsimp only [st', ratchetTrackStep]; rw [ite_eq_left hr]; exact Finset.mem_insert_self _ _
      · exact hforb_sub (hfo.reach_sub hx')
    · exact hforb_sub (hfo.reach_sub hx)
  have hexp_forb : ∀ q', st'.cache q' ≠ none → ∀ s ctr, expandSeedOf q' = some (s, ctr) →
      s ∈ st'.forbidden := by
    intro q' hne s ctr hex
    rw [hcache_eq] at hne
    by_cases hqq : q' = q
    · subst hqq
      have hexq : isExpandQuery q' = true := by simp [isExpandQuery, hex]
      dsimp only [st', ratchetTrackStep]
      simp [hexq, hex]
    · simp only [hqq, ↓reduceIte] at hne
      exact hforb_sub (hfo.expand_in_forb q' hne s ctr hex)
  have hrat_forb : ∀ q' d', st'.cache q' = some d' → !isExpandQuery q' = true →
      !isFirstRatchetQuery firstLabels q' = true → ∀ s, ratchetSeedOf q' = some s →
      s ∈ st'.forbidden := by
    intro q' d' hcq' hneq' hnf' s hrs
    rw [hcache_eq] at hcq'
    by_cases hqq : q' = q
    · subst hqq
      dsimp only [st', ratchetTrackStep]
      have hnot_exp : expandSeedOf q' = none := by
        have hne_f : isExpandQuery q' = false := by simpa using hneq'
        exact Option.not_isSome_iff_eq_none.mp (by simpa [isExpandQuery] using hne_f)
      split_ifs with hr
      · simp only [Bool.and_eq_true, Bool.or_eq_true] at hr
        rcases hr.2 with hf | hsr
        · simp [hf] at hnf'
        · rw [hrs] at hsr
          exact Finset.mem_insert_of_mem (hfo.reach_sub (of_decide_eq_true hsr))
      · simp [hnot_exp, hrs]
    · simp only [hqq, ↓reduceIte] at hcq'
      exact hforb_sub (hfo.ratchet_in_forb q' d' hcq' hneq' hnf' s hrs)
  have hreach_old_of_new : ∀ q' d', st.cache q' = some d' → !isExpandQuery q' = true →
      (isFirstRatchetQuery firstLabels q' = true ∨
        ∃ s, ratchetSeedOf q' = some s ∧ s ∈ st'.reachable) →
      isFirstRatchetQuery firstLabels q' = true ∨
        ∃ s, ratchetSeedOf q' = some s ∧ s ∈ st.reachable := by
    intro q' d' hcq' hneq' h
    rcases h with h1 | ⟨s, hrs, hsr⟩
    · exact Or.inl h1
    · dsimp only [st', ratchetTrackStep] at hsr
      split_ifs at hsr with hr
      · rcases Finset.mem_insert.mp hsr with rfl | hsr_old
        · by_cases hf : isFirstRatchetQuery firstLabels q' = true
          · exact Or.inl hf
          · exfalso
            have hnf' : !isFirstRatchetQuery firstLabels q' = true := by
              cases h : isFirstRatchetQuery firstLabels q' <;> simp_all
            have hneq_q : (!isExpandQuery q) = true := by
              simp only [Bool.and_eq_true] at hr; exact hr.1
            exact hnot_hit hneq_q (hfo.ratchet_in_forb q' d' hcq' hneq' hnf' d hrs)
        · exact Or.inr ⟨s, hrs, hsr_old⟩
      · exact Or.inr ⟨s, hrs, hsr⟩
  have hreach_mem : ∀ q' d', st'.cache q' = some d' → !isExpandQuery q' = true →
      (isFirstRatchetQuery firstLabels q' = true ∨
        ∃ s, ratchetSeedOf q' = some s ∧ s ∈ st'.reachable) →
      d' ∈ st'.reachable := by
    intro q' d' hcq' hneq' h
    rw [hcache_eq] at hcq'
    by_cases hqq : q' = q
    · subst hqq
      simp only [↓reduceIte, Option.some.injEq] at hcq'
      subst hcq'
      have hcond : (!isExpandQuery q' && (isFirstRatchetQuery firstLabels q' ||
          match ratchetSeedOf q' with | some s => decide (s ∈ st.reachable) | none => false)) = true := by
        simp only [Bool.and_eq_true, Bool.or_eq_true]
        refine ⟨hneq', ?_⟩
        by_cases hf : isFirstRatchetQuery firstLabels q' = true
        · exact Or.inl hf
        · right
          rcases h with hf' | ⟨s, hrs, hsr⟩
          · exact absurd hf' hf
          · rw [hrs]
            dsimp only [st', ratchetTrackStep] at hsr
            split_ifs at hsr with hr
            · rcases Finset.mem_insert.mp hsr with rfl | hsr_old
              · simp only [Bool.and_eq_true, Bool.or_eq_true, hf, hrs] at hr
                exact hr.2.resolve_left (by decide)
              · exact decide_eq_true hsr_old
            · exact decide_eq_true hsr
      dsimp only [st', ratchetTrackStep]
      rw [ite_eq_left hcond]
      exact Finset.mem_insert_self _ _
    · simp only [hqq, ↓reduceIte] at hcq'
      exact hreach_sub_old (hfo.reach_mem q' d' hcq' hneq' (hreach_old_of_new q' d' hcq' hneq' h))
  refine ⟨hreach_sub, hexp_forb, hrat_forb, hreach_mem, ?_⟩
  intro q1 d1 hc1 hne1 hr1 q2 hc2 hdep
  rw [hcache_eq] at hc1 hc2
  by_cases hq1 : q1 = q
  · subst hq1
    simp only [↓reduceIte, Option.some.injEq] at hc1
    subst hc1
    by_cases hq2 : q2 = q1
    · subst hq2
      exfalso
      rcases hdep with ⟨ctr, hex⟩ | ⟨_, hnf2, hrs⟩
      · have htrue : isExpandQuery q2 = true := by simp [isExpandQuery, hex]
        have hfalse : isExpandQuery q2 = false := by simpa using hne1
        rw [htrue] at hfalse; cases hfalse
      · rcases hr1 with hf | ⟨s, hrs', hsr⟩
        · simp [hf] at hnf2
        · rw [hrs] at hrs'
          injection hrs' with hs
          subst hs
          have hdin : d ∈ st.forbidden := by
            dsimp only [st', ratchetTrackStep] at hsr
            split_ifs at hsr with hr
            · rcases Finset.mem_insert.mp hsr with _ | hsr_old
              · simp only [Bool.and_eq_true, Bool.or_eq_true, hrs] at hr
                rcases hr.2 with hf | hsr_old
                · simp [hf] at hnf2
                · exact hfo.reach_sub (of_decide_eq_true hsr_old)
              · exact hfo.reach_sub hsr_old
            · exact hfo.reach_sub hsr
          exact hnot_hit hne1 hdin
    · simp only [hq2, ↓reduceIte] at hc2
      exfalso
      rcases hdep with ⟨ctr, hex⟩ | ⟨hne2, hnf2, hrs⟩
      · exact hnot_hit hne1 (hfo.expand_in_forb q2 hc2 d ctr hex)
      · obtain ⟨d2, hd2⟩ := Option.ne_none_iff_exists'.mp hc2
        exact hnot_hit hne1 (hfo.ratchet_in_forb q2 d2 hd2 hne2 hnf2 d hrs)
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
      obtain ⟨b1, b2, hb1, hb2, hlt⟩ := hfo.order_lt q1 d1 hc1 hne1 hr1_old q2 hc2 hdep
      exact ⟨b1, b2, by rw [hbirths_eq, ite_eq_right hq1]; exact hb1,
        by rw [hbirths_eq, ite_eq_right hq2]; exact hb2, hlt⟩

def RatchetReachInjInv (firstLabels : List String) (st : RatchetTrackState) : Prop :=
  ∀ q1 q2 d, st.cache q1 = some d → st.cache q2 = some d →
    !isExpandQuery q1 = true → !isExpandQuery q2 = true →
    (isFirstRatchetQuery firstLabels q1 = true ∨ ∃ s, ratchetSeedOf q1 = some s ∧ s ∈ st.reachable) →
    (isFirstRatchetQuery firstLabels q2 = true ∨ ∃ s, ratchetSeedOf q2 = some s ∧ s ∈ st.reachable) →
    q1 = q2

lemma ratchetReachInjInv_empty (firstLabels : List String) : RatchetReachInjInv firstLabels {} := by
  intro q1 _ _ h1; simp at h1

lemma ratchetReachInjInv_step (firstLabels : List String) (q : ByteArray) (d : Digest32)
    (st : RatchetTrackState) (hfo : RatchetForbOrderInv firstLabels st)
    (hinv : RatchetReachInjInv firstLabels st)
    (hfh : (ratchetTrackStep firstLabels q d st).forbHit = false) :
    RatchetReachInjInv firstLabels (ratchetTrackStep firstLabels q d st) := by
  let st' := ratchetTrackStep firstLabels q d st
  have hnot_hit : (!isExpandQuery q) = true → d ∉ st.forbidden := by
    intro hne hd
    have : st'.forbHit = true := by dsimp only [st', ratchetTrackStep]; simp [hne, hd]
    rw [hfh] at this; exact Bool.false_ne_true this
  have hreach_old : ∀ q' s', st.cache q' = some s' → !isExpandQuery q' = true →
      (isFirstRatchetQuery firstLabels q' = true ∨ ∃ s, ratchetSeedOf q' = some s ∧ s ∈ st'.reachable) →
      isFirstRatchetQuery firstLabels q' = true ∨ ∃ s, ratchetSeedOf q' = some s ∧ s ∈ st.reachable := by
    intro q' s' hcq' hneq' h
    rcases h with h1 | ⟨s, hrs, hsr⟩
    · exact Or.inl h1
    · dsimp only [st', ratchetTrackStep] at hsr
      split_ifs at hsr with hr
      · rcases Finset.mem_insert.mp hsr with rfl | hsr_old
        · by_cases hf : isFirstRatchetQuery firstLabels q' = true
          · exact Or.inl hf
          · exfalso
            have hnf' : !isFirstRatchetQuery firstLabels q' = true := by
              cases h : isFirstRatchetQuery firstLabels q' <;> simp_all
            have hneq_q : (!isExpandQuery q) = true := by
              simp only [Bool.and_eq_true] at hr; exact hr.1
            exact hnot_hit hneq_q (hfo.ratchet_in_forb q' s' hcq' hneq' hnf' s hrs)
        · exact Or.inr ⟨s, hrs, hsr_old⟩
      · exact Or.inr ⟨s, hrs, hsr⟩
  intro q1 q2 d' h1 h2 he1 he2 hf1 hf2
  have hcache_eq : ∀ q', st'.cache q' = if q' = q then some d else st.cache q' := fun q' => by
    dsimp only [st', ratchetTrackStep, OracleSpec.QueryCache.cacheQuery]
    by_cases hqq : q' = q <;> simp [Function.update, hqq]
  rw [hcache_eq] at h1 h2
  by_cases hq1 : q1 = q
  · subst hq1
    simp only [↓reduceIte, Option.some.injEq] at h1
    subst h1
    by_cases hq2 : q2 = q1
    · exact hq2.symm
    · simp only [hq2, ↓reduceIte] at h2
      have hreach : d ∈ st.reachable := hfo.reach_mem q2 d h2 he2 (hreach_old q2 d h2 he2 hf2)
      exact False.elim (hnot_hit he1 (hfo.reach_sub hreach))
  · simp only [hq1, ↓reduceIte] at h1
    by_cases hq2 : q2 = q
    · subst hq2
      simp only [↓reduceIte, Option.some.injEq] at h2
      subst h2
      have hreach : d ∈ st.reachable := hfo.reach_mem q1 d h1 he1 (hreach_old q1 d h1 he1 hf1)
      exact False.elim (hnot_hit he2 (hfo.reach_sub hreach))
    · simp only [hq2, ↓reduceIte] at h2
      exact hinv q1 q2 d' h1 h2 he1 he2 (hreach_old q1 d' h1 he1 hf1) (hreach_old q2 d' h2 he2 hf2)

lemma ratchetTrackEval_invariants (firstLabels : List String) (tape : List Digest32)
    {α : Type} (oa : OracleComp Sha256ROSpec α) (st : RatchetTrackState)
    (hc : RatchetCacheTapeInv tape st)
    (hfo : st.forbHit = false → RatchetForbOrderInv firstLabels st)
    (hinj : st.forbHit = false → RatchetReachInjInv firstLabels st) :
    let st' := (ratchetTrackEval firstLabels tape oa st).2
    RatchetCacheTapeInv tape st' ∧
    (st'.forbHit = false → RatchetForbOrderInv firstLabels st') ∧
    (st'.forbHit = false → RatchetReachInjInv firstLabels st') := by
  induction oa using OracleComp.inductionOn generalizing st with
  | pure x => exact ⟨hc, hfo, hinj⟩
  | query_bind q k ih =>
      rw [ratchetTrackEval_query_bind]
      cases hq : st.cache q with
      | some v => exact ih v st hc hfo hinj
      | none =>
          let d := tape.getD st.realized.size default
          let st1 := ratchetTrackStep firstLabels q d st
          have hst0_nf : st1.forbHit = false → st.forbHit = false := fun h => by
            dsimp only [st1, ratchetTrackStep] at h
            rw [Bool.or_eq_false_iff] at h; exact h.1
          exact ih d st1
            (ratchetCacheTapeInv_step firstLabels tape q st hq hc)
            (fun h => ratchetForbOrderInv_step firstLabels tape q st hq hc (hfo (hst0_nf h)) h)
            (fun h => ratchetReachInjInv_step firstLabels q d st (hfo (hst0_nf h)) (hinj (hst0_nf h)) h)

/-- Prefix agreement for `detEval` births: if `tape1` and `tape2` agree on all indices `< j`,
`j < realized1.size`, and `q` is born at `j` under `tape2`, then `q` is also born at `j` under
`tape1`. -/
lemma detEval_birth_pres_and_stay {ι Ans α : Type} [DecidableEq ι] {roSpec : OracleSpec ι}
    (projAns : (i : ι) → Ans → roSpec.Range i) (aDef : Ans) (tape : List Ans)
    (oa : OracleComp roSpec α) :
    ∀ (cache : roSpec.QueryCache) (births : ι → Option Nat) (realized : Array Ans),
      (∀ q b, births q = some b → cache q ≠ none) →
      (∀ q b, births q = some b →
        (detEval projAns aDef tape oa cache births realized).2.2.1 q = some b) ∧
      (∀ q j, j < realized.size → births q ≠ some j →
        (detEval projAns aDef tape oa cache births realized).2.2.1 q ≠ some j) := by
  induction oa using OracleComp.inductionOn with
  | pure x =>
      intro cache births realized _
      exact ⟨fun _ _ h => h, fun _ _ _ h => h⟩
  | query_bind q0 k ih =>
      intro cache births realized hcb
      rw [detEval_query_bind]
      cases hq0 : cache q0 with
      | some v => exact ih v cache births realized hcb
      | none =>
          dsimp only
          have hcb' : ∀ q b, Function.update births q0 (some realized.size) q = some b →
              (cache.cacheQuery q0 (projAns q0 (tape.getD realized.size aDef))) q ≠ none := by
            intro q b hb
            dsimp only [OracleSpec.QueryCache.cacheQuery]
            by_cases hqq : q = q0
            · subst hqq; simp
            · simp [Function.update, hqq] at hb ⊢; exact hcb q b hb
          have hrec := ih (projAns q0 (tape.getD realized.size aDef))
            (cache.cacheQuery q0 (projAns q0 (tape.getD realized.size aDef)))
            (Function.update births q0 (some realized.size))
            (realized.push (tape.getD realized.size aDef)) hcb'
          refine ⟨fun q b hb => ?_, fun q j hlt hne => ?_⟩
          · have hqne : q ≠ q0 := fun heq => by subst heq; exact hcb q b hb hq0
            exact hrec.1 q b (by rw [Function.update_of_ne hqne]; exact hb)
          · refine hrec.2 q j (by rw [Array.size_push]; omega) ?_
            by_cases hqq : q = q0
            · subst hqq; simp; omega
            · rw [Function.update_of_ne hqq]; exact hne

lemma detEval_birth_of_agree_lt {ι Ans α : Type} [DecidableEq ι] {roSpec : OracleSpec ι}
    (projAns : (i : ι) → Ans → roSpec.Range i) (aDef : Ans)
    (tape1 tape2 : List Ans) (j : Nat)
    (hagree : ∀ t < j, tape1.getD t aDef = tape2.getD t aDef)
    (oa : OracleComp roSpec α) :
    ∀ (cache : roSpec.QueryCache) (births : ι → Option Nat) (realized : Array Ans),
      realized.size ≤ j →
      (∀ q' b, births q' = some b → b < realized.size ∧ cache q' ≠ none) →
      j < (detEval projAns aDef tape1 oa cache births realized).2.2.2.size →
      ∀ q, (detEval projAns aDef tape2 oa cache births realized).2.2.1 q = some j →
      (detEval projAns aDef tape1 oa cache births realized).2.2.1 q = some j := by
  induction oa using OracleComp.inductionOn with
  | pure x =>
      intro cache births realized hle _ hlt _ _
      simp only [detEval_pure] at hlt; omega
  | query_bind q0 k ih =>
      intro cache births realized hle hblt hlt q hbq
      rw [detEval_query_bind] at hlt hbq ⊢
      cases hq0 : cache q0 with
      | some v =>
          rw [hq0] at hlt hbq
          exact ih v cache births realized hle hblt hlt q hbq
      | none =>
          rw [hq0] at hlt hbq
          dsimp only at hlt hbq ⊢
          have hcb' : ∀ (t : List Ans) q' b,
              Function.update births q0 (some realized.size) q' = some b →
              b < (realized.push (t.getD realized.size aDef)).size ∧
              (cache.cacheQuery q0 (projAns q0 (t.getD realized.size aDef))) q' ≠ none := by
            intro t q' b hb
            dsimp only [OracleSpec.QueryCache.cacheQuery]
            by_cases h' : q' = q0
            · subst h'; simp at hb; subst hb; rw [Array.size_push]; exact ⟨by omega, by simp⟩
            · simp [Function.update, h'] at hb ⊢
              obtain ⟨h1, h2⟩ := hblt q' b hb
              exact ⟨by omega, h2⟩
          by_cases hlt_eq : realized.size = j
          · subst hlt_eq
            have hqeq : q = q0 := by
              by_contra hne
              have hstay := (detEval_birth_pres_and_stay projAns aDef tape2
                (k (projAns q0 (tape2.getD realized.size aDef)))
                (cache.cacheQuery q0 (projAns q0 (tape2.getD realized.size aDef)))
                (Function.update births q0 (some realized.size))
                (realized.push (tape2.getD realized.size aDef))
                (fun q' b hb => (hcb' tape2 q' b hb).2)).2 q realized.size
                (by rw [Array.size_push]; omega)
                (by rw [Function.update_of_ne hne]; intro hs; have := (hblt q realized.size hs).1; omega)
              exact hstay hbq
            subst hqeq
            exact (detEval_birth_pres_and_stay projAns aDef tape1
              (k (projAns q (tape1.getD realized.size aDef)))
              (cache.cacheQuery q (projAns q (tape1.getD realized.size aDef)))
              (Function.update births q (some realized.size))
              (realized.push (tape1.getD realized.size aDef))
              (fun q' b hb => (hcb' tape1 q' b hb).2)).1 q realized.size (by simp)
          · have hlt_j : realized.size < j := by omega
            have hget : tape1.getD realized.size aDef = tape2.getD realized.size aDef := hagree _ hlt_j
            rw [← hget] at hbq
            exact ih (projAns q0 (tape1.getD realized.size aDef))
              (cache.cacheQuery q0 (projAns q0 (tape1.getD realized.size aDef)))
              (Function.update births q0 (some realized.size))
              (realized.push (tape1.getD realized.size aDef))
              (by rw [Array.size_push]; omega)
              (hcb' tape1)
              hlt q hbq

/-- Deterministic prefix-chain equality: if `tape1` has `forbHit = false`, `tape2` agrees with
`tape1` on `0..b_last`, and two equal-length ratchet chains end at the same birth `b_last` with the
second chain having all births `≤ b_last`, then both query chains and birth lists are identical!
Requires ZERO `forbHit = false` assumption on `tape2`. -/
lemma ratchetTrackEval_chain_eq_of_le_last (firstLabels : List String)
    {α : Type} (oa : OracleComp Sha256ROSpec α)
    (tape1 tape2 : List Digest32) (b_last : Nat)
    (hagree : ∀ t < b_last, tape1.getD t default = tape2.getD t default)
    (hfh1 : (ratchetTrackEval firstLabels tape1 oa {}).2.forbHit = false)
    {m : Nat} (hm : 0 < m)
    (qs1 qs2 : Fin m → ByteArray) (bs1 bs2 : Fin m → Nat)
    (hb1 : ∀ i, (ratchetTrackEval firstLabels tape1 oa {}).2.births (qs1 i) = some (bs1 i))
    (hb2 : ∀ i, (ratchetTrackEval firstLabels tape2 oa {}).2.births (qs2 i) = some (bs2 i))
    (hlast1 : bs1 ⟨m - 1, by omega⟩ = b_last)
    (hlast2 : bs2 ⟨m - 1, by omega⟩ = b_last)
    (hlt2 : ∀ i : Fin m, i.val + 1 < m → bs2 i < b_last)
    (hne1 : ∀ i, !isExpandQuery (qs1 i) = true)
    (hne2 : ∀ i, !isExpandQuery (qs2 i) = true)
    (hfirst1 : isFirstRatchetQuery firstLabels (qs1 ⟨0, hm⟩) = true)
    (hfirst2 : isFirstRatchetQuery firstLabels (qs2 ⟨0, hm⟩) = true)
    (hstep1 : ∀ (i : Nat) (hi : i + 1 < m),
      ratchetSeedOf (qs1 ⟨i + 1, hi⟩) = some (tape1.getD (bs1 ⟨i, by omega⟩) default))
    (hstep2 : ∀ (i : Nat) (hi : i + 1 < m),
      ratchetSeedOf (qs2 ⟨i + 1, hi⟩) = some (tape2.getD (bs2 ⟨i, by omega⟩) default)) :
    (∀ i, qs2 i = qs1 i) ∧ (∀ i, bs2 i = bs1 i) := by
  have hle2 : ∀ i : Fin m, bs2 i ≤ b_last := fun i => by
    by_cases h : i.val + 1 < m
    · exact Nat.le_of_lt (hlt2 i h)
    · have hi : i = ⟨m - 1, by omega⟩ := Fin.ext (by dsimp only; have := i.isLt; omega)
      rw [hi, hlast2]
  set st1 := (ratchetTrackEval firstLabels tape1 oa {}).2
  obtain ⟨hc1, hfo1_fn, hinj1_fn⟩ := ratchetTrackEval_invariants firstLabels tape1 oa {}
    (ratchetCacheTapeInv_empty tape1)
    (fun _ => ratchetForbOrderInv_empty firstLabels)
    (fun _ => ratchetReachInjInv_empty firstLabels)
  have hfo1 : RatchetForbOrderInv firstLabels st1 := hfo1_fn hfh1
  have hinj1 : RatchetReachInjInv firstLabels st1 := hinj1_fn hfh1
  have hb_last_lt : b_last < st1.realized.size := by
    have := (hc1.births_ok (qs1 ⟨m - 1, by omega⟩) b_last (hlast1 ▸ hb1 ⟨m - 1, by omega⟩)).1
    exact this
  have hdet1 := ratchetTrackEval_detEval firstLabels tape1 oa {}
  have hdet2 := ratchetTrackEval_detEval firstLabels tape2 oa {}
  have hb2_in_st1 : ∀ i, st1.births (qs2 i) = some (bs2 i) := fun i => by
    have hlt1 : bs2 i < (detEval (fun _ d => d) default tape1 oa ∅ (fun _ => none) #[]).2.2.2.size := by
      have hr1 : st1.realized = (detEval (fun _ d => d) default tape1 oa ∅ (fun _ => none) #[]).2.2.2 := by
        simpa using congrArg (fun x => x.2.2.2) hdet1
      rw [← hr1]; exact lt_of_le_of_lt (hle2 i) hb_last_lt
    have hq2_det : (detEval (fun _ d => d) default tape2 oa ∅ (fun _ => none) #[]).2.2.1 (qs2 i) = some (bs2 i) := by
      have hb2_eq : (ratchetTrackEval firstLabels tape2 oa {}).2.births =
          (detEval (fun _ d => d) default tape2 oa ∅ (fun _ => none) #[]).2.2.1 := by
        simpa using congrArg (fun x => x.2.2.1) hdet2
      rw [← hb2_eq]; exact hb2 i
    have hres := detEval_birth_of_agree_lt (fun _ d => d) default tape1 tape2 (bs2 i)
      (fun t ht => hagree t (lt_of_lt_of_le ht (hle2 i))) oa ∅ (fun _ => none) #[]
      (Nat.zero_le _) (fun _ _ h => by cases h) hlt1 (qs2 i) hq2_det
    have hb1_eq : st1.births = (detEval (fun _ d => d) default tape1 oa ∅ (fun _ => none) #[]).2.2.1 := by
      simpa using congrArg (fun x => x.2.2.1) hdet1
    rw [hb1_eq]; exact hres
  have hreach1 : ∀ i : Fin m,
      isFirstRatchetQuery firstLabels (qs1 i) = true ∨
        ∃ s, ratchetSeedOf (qs1 i) = some s ∧ s ∈ st1.reachable := by
    intro ⟨i, hi⟩
    induction i with
    | zero => exact Or.inl hfirst1
    | succ i ih =>
        right
        refine ⟨tape1.getD (bs1 ⟨i, by omega⟩) default, hstep1 i hi, ?_⟩
        exact hfo1.reach_mem (qs1 ⟨i, by omega⟩) _ (hc1.births_ok _ _ (hb1 ⟨i, by omega⟩)).2.1
          (hne1 ⟨i, by omega⟩) (ih (by omega))
  have hreach2 : ∀ i : Fin m,
      isFirstRatchetQuery firstLabels (qs2 i) = true ∨
        ∃ s, ratchetSeedOf (qs2 i) = some s ∧ s ∈ st1.reachable := by
    intro ⟨i, hi⟩
    induction i with
    | zero => exact Or.inl hfirst2
    | succ i ih =>
        right
        refine ⟨tape1.getD (bs2 ⟨i, by omega⟩) default, ?_, ?_⟩
        · rw [hagree (bs2 ⟨i, by omega⟩) (hlt2 ⟨i, by omega⟩ hi)]; exact hstep2 i hi
        · exact hfo1.reach_mem (qs2 ⟨i, by omega⟩) _ (hc1.births_ok _ _ (hb2_in_st1 ⟨i, by omega⟩)).2.1
            (hne2 ⟨i, by omega⟩) (ih (by omega))
  have hq_eq_from_top : ∀ d : Nat, d < m → qs2 ⟨m - 1 - d, by omega⟩ = qs1 ⟨m - 1 - d, by omega⟩ := by
    intro d
    induction d with
    | zero =>
        intro _
        have h1 : (detEval (fun _ d => d) default tape1 oa ∅ (fun _ => none) #[]).2.2.1
            (qs1 ⟨m - 1, by omega⟩) = some b_last := by
          have hb1_eq : st1.births = (detEval (fun _ d => d) default tape1 oa ∅ (fun _ => none) #[]).2.2.1 := by
            simpa using congrArg (fun x => x.2.2.1) hdet1
          rw [← hb1_eq, ← hlast1]; exact hb1 ⟨m - 1, by omega⟩
        have h2 : (detEval (fun _ d => d) default tape1 oa ∅ (fun _ => none) #[]).2.2.1
            (qs2 ⟨m - 1, by omega⟩) = some b_last := by
          have hb1_eq : st1.births = (detEval (fun _ d => d) default tape1 oa ∅ (fun _ => none) #[]).2.2.1 := by
            simpa using congrArg (fun x => x.2.2.1) hdet1
          rw [← hb1_eq, ← hlast2]; exact hb2_in_st1 ⟨m - 1, by omega⟩
        exact (detEval_birth_unique_agree (fun _ d => d) default tape1 tape1 b_last
          (fun _ _ => rfl) oa ∅ (fun _ => none) #[] (Nat.zero_le _) (fun _ _ h => by cases h)
          (qs2 ⟨m - 1, by omega⟩) (qs1 ⟨m - 1, by omega⟩) h2 h1)
    | succ d ih =>
        intro hd
        have hnext := ih (by omega)
        have hidx : m - 1 - (d + 1) + 1 = m - 1 - d := by omega
        have hs1 := hstep1 (m - 1 - (d + 1)) (by omega)
        have hs2 := hstep2 (m - 1 - (d + 1)) (by omega)
        have hs_eq : some (tape2.getD (bs2 ⟨m - 1 - (d + 1), by omega⟩) default) =
            some (tape1.getD (bs1 ⟨m - 1 - (d + 1), by omega⟩) default) := by
          rw [← hs2, ← hs1]
          congr 1
          simpa [hidx] using hnext
        have hd_eq : tape1.getD (bs2 ⟨m - 1 - (d + 1), by omega⟩) default =
            tape1.getD (bs1 ⟨m - 1 - (d + 1), by omega⟩) default := by
          rw [hagree _ (hlt2 ⟨m - 1 - (d + 1), by omega⟩ (by dsimp only; omega))]
          exact Option.some.inj hs_eq
        have hc_q2 := (hc1.births_ok _ _ (hb2_in_st1 ⟨m - 1 - (d + 1), by omega⟩)).2.1
        have hc_q1 := (hc1.births_ok _ _ (hb1 ⟨m - 1 - (d + 1), by omega⟩)).2.1
        rw [hd_eq] at hc_q2
        exact hinj1 _ _ _ hc_q2 hc_q1 (hne2 _) (hne1 _) (hreach2 _) (hreach1 _)
  have hq_all : ∀ i : Fin m, qs2 i = qs1 i := fun i => by
    have hi := i.isLt
    have hlt_d : m - 1 - i.val < m := by omega
    have := hq_eq_from_top (m - 1 - i.val) hlt_d
    have hfin : (⟨m - 1 - (m - 1 - i.val), by omega⟩ : Fin m) = i := Fin.ext (by dsimp only; omega)
    simpa [hfin] using this
  refine ⟨hq_all, fun i => ?_⟩
  have h1 := hb1 i
  have h2 := hb2_in_st1 i
  rw [hq_all i, h1] at h2
  exact Option.some.inj h2.symm

/-- Inductive bound for verifier computations: at most `r` reachable non-expand (ratchet) queries,
and every expand query uses a seed already in `knownReach`. -/
def IsReachableVerifierBound (firstLabels : List String) {α : Type}
    (oa : OracleComp Sha256ROSpec α) : Nat → Finset Digest32 → Prop :=
  OracleComp.construct
    (fun _ _ _ => True)
    (fun q _ ih r knownReach =>
      (∃ s ctr, expandSeedOf q = some (s, ctr) ∧ s ∈ knownReach ∧
        ∀ d, ih d r knownReach) ∨
      (!isExpandQuery q = true ∧ 0 < r ∧
        (isFirstRatchetQuery firstLabels q = true ∨
          ∃ s, ratchetSeedOf q = some s ∧ s ∈ knownReach) ∧
        ∀ d, ih d (r - 1) (insert d knownReach)))
    oa

lemma isReachableVerifierBound_pure (firstLabels : List String) {α : Type} (x : α)
    (r : Nat) (S : Finset Digest32) :
    IsReachableVerifierBound firstLabels (pure x) r S := trivial

lemma isReachableVerifierBound_query_bind (firstLabels : List String) {α : Type}
    (q : ByteArray) (k : Digest32 → OracleComp Sha256ROSpec α) (r : Nat) (S : Finset Digest32) :
    IsReachableVerifierBound firstLabels (liftM (Sha256ROSpec.query q) >>= k) r S ↔
      (∃ s ctr, expandSeedOf q = some (s, ctr) ∧ s ∈ S ∧
        ∀ d, IsReachableVerifierBound firstLabels (k d) r S) ∨
      (!isExpandQuery q = true ∧ 0 < r ∧
        (isFirstRatchetQuery firstLabels q = true ∨
          ∃ s, ratchetSeedOf q = some s ∧ s ∈ S) ∧
        ∀ d, IsReachableVerifierBound firstLabels (k d) (r - 1) (insert d S)) := Iff.rfl

lemma isReachableVerifierBound_mono (firstLabels : List String) {α : Type}
    (oa : OracleComp Sha256ROSpec α) :
    ∀ {r1 r2 : Nat} {S1 S2 : Finset Digest32}, r1 ≤ r2 → S1 ⊆ S2 →
      IsReachableVerifierBound firstLabels oa r1 S1 →
      IsReachableVerifierBound firstLabels oa r2 S2 := by
  induction oa using OracleComp.inductionOn with
  | pure x => intro _ _ _ _ _ _ _; exact isReachableVerifierBound_pure firstLabels x _ _
  | query_bind q k ih =>
      intro r1 r2 S1 S2 hr hS h
      rw [isReachableVerifierBound_query_bind] at h ⊢
      rcases h with ⟨s, ctr, hex, hs, hk⟩ | ⟨hne, hpos, hreach, hk⟩
      · exact Or.inl ⟨s, ctr, hex, hS hs, fun d => ih d hr hS (hk d)⟩
      · refine Or.inr ⟨hne, by omega, ?_, fun d => ih d (by omega) (Finset.insert_subset_insert d hS) (hk d)⟩
        rcases hreach with hf | ⟨s, hrs, hs⟩
        · exact Or.inl hf
        · exact Or.inr ⟨s, hrs, hS hs⟩

lemma isReachableVerifierBound_bind (firstLabels : List String) {α β : Type}
    (oa : OracleComp Sha256ROSpec α) (k : α → OracleComp Sha256ROSpec β) :
    ∀ (r1 r2 : Nat) (S : Finset Digest32),
      IsReachableVerifierBound firstLabels oa r1 S →
      (∀ (x : α) (S' : Finset Digest32), S ⊆ S' →
        IsReachableVerifierBound firstLabels (k x) r2 S') →
      IsReachableVerifierBound firstLabels (oa >>= k) (r1 + r2) S := by
  induction oa using OracleComp.inductionOn with
  | pure x =>
      intro r1 r2 S _ hk
      simp only [pure_bind]
      exact isReachableVerifierBound_mono firstLabels (k x) (Nat.le_add_left r2 r1) subset_rfl (hk x S subset_rfl)
  | query_bind q k0 ih =>
      intro r1 r2 S h1 hk
      rw [bind_assoc, isReachableVerifierBound_query_bind]
      rw [isReachableVerifierBound_query_bind] at h1
      rcases h1 with ⟨s, ctr, hex, hs, hk0⟩ | ⟨hne, hpos, hreach, hk0⟩
      · exact Or.inl ⟨s, ctr, hex, hs, fun d => ih d r1 r2 S (hk0 d) hk⟩
      · refine Or.inr ⟨hne, by omega, hreach, fun d => ?_⟩
        have hsub : r1 + r2 - 1 = (r1 - 1) + r2 := by omega
        rw [hsub]
        exact ih d (r1 - 1) r2 (insert d S) (hk0 d)
          (fun x S' hS' => hk x S' ((Finset.subset_insert d S).trans hS'))

lemma lintegral_uniformDigest32_mem_finset (S : Finset Digest32) :
    letI : MeasurableSpace Digest32 := ⊤
    (∫⁻ d : Digest32, (if d ∈ S then (1 : ℝ≥0∞) else 0)
      ∂𝒟[($ᵗ Digest32 : ProbComp Digest32)]) =
      (S.card : ℝ≥0∞) / (2 ^ 256 : ℝ≥0∞) := by
  let : MeasurableSpace Digest32 := ⊤
  rw [MeasureTheory.lintegral_fintype]
  simp_rw [SampleableType.evalDist_uniformSample, ProbabilityTheory.uniformOn_univ_apply_singleton,
    digest32_card, Nat.cast_pow, Nat.cast_ofNat]
  rw [← Finset.sum_mul, ← Finset.sum_filter]
  have hfilt : Finset.univ.filter (fun d : Digest32 => d ∈ S) = S := by ext d; simp
  rw [hfilt, Finset.sum_const, nsmul_eq_mul, mul_one, div_eq_mul_inv]

/-- Ratchet-only `forbHit` bound for an arbitrary `Q`-query prover. -/
lemma prEvent_ratchetTrackEval_forbHit_le (firstLabels : List String)
    {α : Type} (oa : OracleComp Sha256ROSpec α) :
    ∀ (rem : Nat), OracleComp.IsTotalQueryBound oa rem →
    ∀ (pref : List Digest32) (st : RatchetTrackState),
      st.realized.size = pref.length →
      Pr{let suff ← sampleList (Ans := Digest32) rem}[
          (ratchetTrackEval firstLabels (pref ++ suff) oa st).2.forbHit = true] ≤
        if st.forbHit then 1
        else ((st.forbidden.card * rem + rem * (rem - 1) / 2 : Nat) : ℝ≥0∞) / (2 ^ 256 : ℝ≥0∞) := by
  induction oa using OracleComp.inductionOn with
  | pure x =>
      intro rem _ pref st _
      let : MeasurableSpace (List Digest32) := ⊤
      simp only [ratchetTrackEval_pure, prEvent_eq_evalDist_of_discrete]
      cases hfh : st.forbHit <;> simp
  | query_bind q k ih =>
      intro rem hrem pref st hlen
      rw [isTotalQueryBound_query_bind_iff] at hrem
      have hpos : 0 < rem := hrem.1
      have hrem_eq : rem = 1 + (rem - 1) := by omega
      cases hq : st.cache q with
      | some v =>
          have hStep : ∀ suff,
              ratchetTrackEval firstLabels (pref ++ suff) (liftM (Sha256ROSpec.query q) >>= k) st =
                ratchetTrackEval firstLabels (pref ++ suff) (k v) st := fun suff => by
            rw [ratchetTrackEval_query_bind, hq]
          simp_rw [hStep]
          have heq : sampleList (Ans := Digest32) rem =ᵈ
              (do let suff1 ← sampleList (Ans := Digest32) (rem - 1)
                  let a ← ($ᵗ Digest32 : ProbComp Digest32)
                  pure (suff1 ++ [a])) := by
            conv_lhs => rw [show rem = (rem - 1) + 1 by omega]
            refine (evalDistEq_sampleList_add (rem - 1) 1).trans ?_
            exact EvalDistEq.bind_right _ fun _ => by simp [sampleList]
          let : MeasurableSpace (List Digest32) := ⊤
          let : MeasurableSpace Digest32 := ⊤
          rw [prEvent_eq_evalDist_of_discrete, heq.evalDist_eq, ← prEvent_eq_evalDist_of_discrete,
            prEvent_bind_eq_lintegral_of_discrete]
          have hInner : ∀ suff1 ∈ support (sampleList (Ans := Digest32) (rem - 1)),
              Pr{let x ← (($ᵗ Digest32 : ProbComp Digest32) >>= fun a => pure (suff1 ++ [a]))}[
                (ratchetTrackEval firstLabels (pref ++ x) (k v) st).2.forbHit = true] =
              if (ratchetTrackEval firstLabels (pref ++ suff1) (k v) st).2.forbHit = true then 1 else 0 := by
            intro suff1 hs1
            have hsl : suff1.length = rem - 1 := length_of_mem_support_sampleList _ _ hs1
            rw [prEvent_bind_eq_lintegral_of_discrete]
            have hcon : ∀ a : Digest32,
                Pr{let x ← (pure (suff1 ++ [a]) : ProbComp (List Digest32))}[
                  (ratchetTrackEval firstLabels (pref ++ x) (k v) st).2.forbHit = true] =
                if (ratchetTrackEval firstLabels (pref ++ suff1) (k v) st).2.forbHit = true then 1 else 0 := by
              intro a
              rw [prEvent_pure, show pref ++ (suff1 ++ [a]) = (pref ++ suff1) ++ [a] by simp [List.append_assoc],
                ratchetTrackEval_append_extra firstLabels (k v) (rem - 1) (hrem.2 v) (pref ++ suff1) [a] st
                  (by rw [List.length_append, ← hlen, hsl])]
            simp_rw [hcon]
            rw [MeasureTheory.lintegral_const, evalDist_apply_univ_eq_one, mul_one]
          have hIntEq :
              (∫⁻ suff1 : List Digest32,
                Pr{let x ← (($ᵗ Digest32 : ProbComp Digest32) >>= fun a => pure (suff1 ++ [a]))}[
                  (ratchetTrackEval firstLabels (pref ++ x) (k v) st).2.forbHit = true]
                ∂𝒟[sampleList (Ans := Digest32) (rem - 1)]) =
              Pr{let suff1 ← sampleList (Ans := Digest32) (rem - 1)}[
                (ratchetTrackEval firstLabels (pref ++ suff1) (k v) st).2.forbHit = true] := by
            rw [MeasureTheory.lintegral_congr_ae
              (evalDist.ae_of_forall_mem_support _ _ MeasurableSet.of_discrete hInner)]
            rw [prEvent_eq_evalDist_of_discrete]
            have hind : (fun suff1 : List Digest32 =>
                if (ratchetTrackEval firstLabels (pref ++ suff1) (k v) st).2.forbHit = true then (1 : ℝ≥0∞) else 0) =
                Set.indicator {suff1 | (ratchetTrackEval firstLabels (pref ++ suff1) (k v) st).2.forbHit = true} (fun _ => 1) := by
              ext s; simp [Set.indicator]
            rw [hind, MeasureTheory.lintegral_indicator_const MeasurableSet.of_discrete, one_mul]
          rw [hIntEq]
          refine (ih v (rem - 1) (hrem.2 v) pref st hlen).trans ?_
          split_ifs
          · exact le_rfl
          · refine ENNReal.div_le_div_right ?_ _
            have hle1 : st.forbidden.card * (rem - 1) ≤ st.forbidden.card * rem :=
              Nat.mul_le_mul_left _ (Nat.sub_le _ _)
            have hle2 : (rem - 1) * (rem - 1 - 1) / 2 ≤ rem * (rem - 1) / 2 :=
              Nat.div_le_div_right (Nat.mul_le_mul (Nat.sub_le _ _) (by omega))
            exact_mod_cast Nat.add_le_add hle1 hle2
      | none =>
          have heq : sampleList (Ans := Digest32) rem =ᵈ
              (do let d ← ($ᵗ Digest32 : ProbComp Digest32)
                  let suff' ← sampleList (Ans := Digest32) (rem - 1)
                  pure (d :: suff')) := by
            conv_lhs => rw [hrem_eq]
            refine (evalDistEq_sampleList_add 1 (rem - 1)).trans ?_
            simp only [sampleList, bind_assoc, pure_bind, List.singleton_append]
            exact EvalDistEq.rfl
          let : MeasurableSpace (List Digest32) := ⊤
          let : MeasurableSpace Digest32 := ⊤
          rw [prEvent_eq_evalDist_of_discrete, heq.evalDist_eq, ← prEvent_eq_evalDist_of_discrete,
            prEvent_bind_eq_lintegral_of_discrete]
          have hPerD : ∀ d : Digest32,
              Pr{let x ← (sampleList (Ans := Digest32) (rem - 1) >>= fun suff' => pure (d :: suff'))}[
                (ratchetTrackEval firstLabels (pref ++ x) (liftM (Sha256ROSpec.query q) >>= k) st).2.forbHit = true] ≤
              if (ratchetTrackStep firstLabels q d st).forbHit then 1
              else (((st.forbidden.card + 1) * (rem - 1) + (rem - 1) * (rem - 1 - 1) / 2 : Nat) : ℝ≥0∞) /
                (2 ^ 256 : ℝ≥0∞) := by
            intro d
            have hEqD :
                Pr{let x ← (sampleList (Ans := Digest32) (rem - 1) >>= fun suff' => pure (d :: suff'))}[
                  (ratchetTrackEval firstLabels (pref ++ x) (liftM (Sha256ROSpec.query q) >>= k) st).2.forbHit = true] =
                Pr{let suff' ← sampleList (Ans := Digest32) (rem - 1)}[
                  (ratchetTrackEval firstLabels ((pref ++ [d]) ++ suff') (k d)
                    (ratchetTrackStep firstLabels q d st)).2.forbHit = true] := by
              rw [prEvent_bind_eq_lintegral_of_discrete, prEvent_eq_evalDist_of_discrete]
              have hStepD : ∀ suff' : List Digest32,
                  Pr{let x ← (pure (d :: suff') : ProbComp (List Digest32))}[
                    (ratchetTrackEval firstLabels (pref ++ x) (liftM (Sha256ROSpec.query q) >>= k) st).2.forbHit = true] =
                  Set.indicator {suff' | (ratchetTrackEval firstLabels ((pref ++ [d]) ++ suff') (k d)
                    (ratchetTrackStep firstLabels q d st)).2.forbHit = true} (fun _ => (1 : ℝ≥0∞)) suff' := by
                intro suff'
                have hget : (pref ++ d :: suff').getD st.realized.size default = d := by
                  rw [hlen, List.getD_eq_getElem?_getD, List.getElem?_append_right le_rfl, Nat.sub_self]; rfl
                have hstep : ratchetTrackEval firstLabels (pref ++ d :: suff')
                    (liftM (Sha256ROSpec.query q) >>= k) st =
                    ratchetTrackEval firstLabels ((pref ++ [d]) ++ suff') (k d)
                      (ratchetTrackStep firstLabels q d st) := by
                  rw [ratchetTrackEval_query_bind, hq]
                  dsimp only
                  rw [hget]
                  simp only [List.append_assoc, List.singleton_append]
                rw [prEvent_pure, hstep]
                by_cases h : (ratchetTrackEval firstLabels ((pref ++ [d]) ++ suff') (k d)
                    (ratchetTrackStep firstLabels q d st)).2.forbHit = true <;> simp [Set.indicator]
              simp_rw [hStepD]
              rw [MeasureTheory.lintegral_indicator_const MeasurableSet.of_discrete, one_mul]
            rw [hEqD]
            refine (ih d (rem - 1) (hrem.2 d) (pref ++ [d]) (ratchetTrackStep firstLabels q d st)
              (by dsimp only [ratchetTrackStep]; rw [Array.size_push, List.length_append, hlen]; rfl)).trans ?_
            split_ifs
            · exact le_rfl
            · refine ENNReal.div_le_div_right ?_ _
              exact_mod_cast Nat.add_le_add_right
                (Nat.mul_le_mul_right (rem - 1) (ratchetTrackStep_forbidden_card_le firstLabels q d st)) _
          refine (MeasureTheory.lintegral_mono hPerD).trans ?_
          cases hfh : st.forbHit with
          | true =>
              have h1 : ∀ d, (ratchetTrackStep firstLabels q d st).forbHit = true := fun d => by
                simp [ratchetTrackStep, hfh]
              simp_rw [h1, ite_true]
              rw [MeasureTheory.lintegral_const, evalDist_apply_univ_eq_one, mul_one]
          | false =>
              simp only [Bool.false_eq_true, ↓reduceIte]
              set tailB : ℝ≥0∞ :=
                (((st.forbidden.card + 1) * (rem - 1) + (rem - 1) * (rem - 1 - 1) / 2 : Nat) : ℝ≥0∞) /
                  (2 ^ 256 : ℝ≥0∞)
              have hLeInd : ∀ d : Digest32,
                  (if (ratchetTrackStep firstLabels q d st).forbHit = true then (1 : ℝ≥0∞) else tailB) ≤
                  (if d ∈ st.forbidden then (1 : ℝ≥0∞) else 0) + tailB := by
                intro d
                simp only [ratchetTrackStep, hfh, Bool.false_or]
                by_cases hd : d ∈ st.forbidden
                · simp only [hd, decide_true, Bool.and_true, ↓reduceIte]
                  cases isExpandQuery q <;> simp
                · simp only [hd, decide_false, Bool.and_false, Bool.false_eq_true, ↓reduceIte, zero_add, le_rfl]
              refine (MeasureTheory.lintegral_mono hLeInd).trans ?_
              rw [MeasureTheory.lintegral_add_right _ measurable_const, MeasureTheory.lintegral_const,
                evalDist_apply_univ_eq_one, mul_one, lintegral_uniformDigest32_mem_finset]
              dsimp only [tailB]
              rw [← ENNReal.add_div, ← Nat.cast_add]
              refine ENNReal.div_le_div_right ?_ _
              have hnat : st.forbidden.card +
                  ((st.forbidden.card + 1) * (rem - 1) + (rem - 1) * (rem - 1 - 1) / 2) =
                  st.forbidden.card * rem + rem * (rem - 1) / 2 := by
                have htri : (rem - 1) + (rem - 1) * (rem - 1 - 1) / 2 = rem * (rem - 1) / 2 := by
                  rcases rem with _ | m
                  · omega
                  · simp only [Nat.add_sub_cancel]
                    have hmul : (m + 1) * m = 2 * m + m * (m - 1) := by
                      cases m with
                      | zero => simp
                      | succ n => simp only [Nat.add_sub_cancel]; ring
                    rw [hmul, Nat.add_comm (2 * m), Nat.add_mul_div_left _ _ (by norm_num), Nat.add_comm]
                calc st.forbidden.card + ((st.forbidden.card + 1) * (rem - 1) + (rem - 1) * (rem - 1 - 1) / 2)
                    = st.forbidden.card * (1 + (rem - 1)) + ((rem - 1) + (rem - 1) * (rem - 1 - 1) / 2) := by ring
                  _ = st.forbidden.card * rem + rem * (rem - 1) / 2 := by rw [← hrem_eq, htri]
              rw [hnat]

/-- Ratchet-only `forbHit` bound for a verifier with `IsReachableVerifierBound firstLabels oa r`:
expand queries incur ZERO `forbHit` probability and ZERO `forbidden` growth! -/
lemma prEvent_ratchetTrackEval_verifier_forbHit_le (firstLabels : List String)
    {α : Type} (oa : OracleComp Sha256ROSpec α) :
    ∀ (rem r : Nat), OracleComp.IsTotalQueryBound oa rem →
    ∀ (pref : List Digest32) (st : RatchetTrackState) (knownReach : Finset Digest32),
      st.realized.size = pref.length →
      RatchetCacheTapeInv pref st →
      (st.forbHit = false → RatchetForbOrderInv firstLabels st) →
      (st.forbHit = false → knownReach ⊆ st.reachable) →
      IsReachableVerifierBound firstLabels oa r knownReach →
      Pr{let suff ← sampleList (Ans := Digest32) rem}[
          (ratchetTrackEval firstLabels (pref ++ suff) oa st).2.forbHit = true] ≤
        if st.forbHit then 1
        else ((st.forbidden.card * r + r * (r - 1) / 2 : Nat) : ℝ≥0∞) / (2 ^ 256 : ℝ≥0∞) := by
  induction oa using OracleComp.inductionOn with
  | pure x =>
      intro rem r _ pref st _ _ _ _ _ _
      let : MeasurableSpace (List Digest32) := ⊤
      simp only [ratchetTrackEval_pure, prEvent_eq_evalDist_of_discrete]
      cases hfh : st.forbHit <;> simp
  | query_bind q k ih =>
      intro rem r hrem pref st knownReach hlen hc hfo hsub hrv
      rw [isTotalQueryBound_query_bind_iff] at hrem
      have hpos : 0 < rem := hrem.1
      have hrem_eq : rem = 1 + (rem - 1) := by omega
      cases hfh0 : st.forbHit with
      | true =>
          simp only [↓reduceIte]; exact prEvent_le_one _
      | false =>
          simp only [Bool.false_eq_true, ↓reduceIte]
          have hfo0 := hfo hfh0
          have hsub0 := hsub hfh0
          cases hq : st.cache q with
          | some v =>
              have hStep : ∀ suff,
                  ratchetTrackEval firstLabels (pref ++ suff) (liftM (Sha256ROSpec.query q) >>= k) st =
                    ratchetTrackEval firstLabels (pref ++ suff) (k v) st := fun suff => by
                rw [ratchetTrackEval_query_bind, hq]
              simp_rw [hStep]
              have heq : sampleList (Ans := Digest32) rem =ᵈ
                  (do let suff1 ← sampleList (Ans := Digest32) (rem - 1)
                      let a ← ($ᵗ Digest32 : ProbComp Digest32)
                      pure (suff1 ++ [a])) := by
                conv_lhs => rw [show rem = (rem - 1) + 1 by omega]
                refine (evalDistEq_sampleList_add (rem - 1) 1).trans ?_
                exact EvalDistEq.bind_right _ fun _ => by simp [sampleList]
              let : MeasurableSpace (List Digest32) := ⊤
              let : MeasurableSpace Digest32 := ⊤
              rw [prEvent_eq_evalDist_of_discrete, heq.evalDist_eq, ← prEvent_eq_evalDist_of_discrete,
                prEvent_bind_eq_lintegral_of_discrete]
              have hIntEq :
                  (∫⁻ suff1 : List Digest32,
                    Pr{let x ← (($ᵗ Digest32 : ProbComp Digest32) >>= fun a => pure (suff1 ++ [a]))}[
                      (ratchetTrackEval firstLabels (pref ++ x) (k v) st).2.forbHit = true]
                    ∂𝒟[sampleList (Ans := Digest32) (rem - 1)]) =
                  Pr{let suff1 ← sampleList (Ans := Digest32) (rem - 1)}[
                    (ratchetTrackEval firstLabels (pref ++ suff1) (k v) st).2.forbHit = true] := by
                have hInner : ∀ suff1 ∈ support (sampleList (Ans := Digest32) (rem - 1)),
                    Pr{let x ← (($ᵗ Digest32 : ProbComp Digest32) >>= fun a => pure (suff1 ++ [a]))}[
                      (ratchetTrackEval firstLabels (pref ++ x) (k v) st).2.forbHit = true] =
                    if (ratchetTrackEval firstLabels (pref ++ suff1) (k v) st).2.forbHit = true then 1 else 0 := by
                  intro suff1 hs1
                  have hsl : suff1.length = rem - 1 := length_of_mem_support_sampleList _ _ hs1
                  rw [prEvent_bind_eq_lintegral_of_discrete]
                  have hcon : ∀ a : Digest32,
                      Pr{let x ← (pure (suff1 ++ [a]) : ProbComp (List Digest32))}[
                        (ratchetTrackEval firstLabels (pref ++ x) (k v) st).2.forbHit = true] =
                      if (ratchetTrackEval firstLabels (pref ++ suff1) (k v) st).2.forbHit = true then 1 else 0 := by
                    intro a
                    rw [prEvent_pure, show pref ++ (suff1 ++ [a]) = (pref ++ suff1) ++ [a] by simp [List.append_assoc],
                      ratchetTrackEval_append_extra firstLabels (k v) (rem - 1) (hrem.2 v) (pref ++ suff1) [a] st
                        (by rw [List.length_append, ← hlen, hsl])]
                  simp_rw [hcon]
                  rw [MeasureTheory.lintegral_const, evalDist_apply_univ_eq_one, mul_one]
                rw [MeasureTheory.lintegral_congr_ae
                  (evalDist.ae_of_forall_mem_support _ _ MeasurableSet.of_discrete hInner)]
                rw [prEvent_eq_evalDist_of_discrete]
                have hind : (fun suff1 : List Digest32 =>
                    if (ratchetTrackEval firstLabels (pref ++ suff1) (k v) st).2.forbHit = true then (1 : ℝ≥0∞) else 0) =
                    Set.indicator {suff1 | (ratchetTrackEval firstLabels (pref ++ suff1) (k v) st).2.forbHit = true} (fun _ => 1) := by
                  ext s; simp [Set.indicator]
                rw [hind, MeasureTheory.lintegral_indicator_const MeasurableSet.of_discrete, one_mul]
              rw [hIntEq]
              rw [isReachableVerifierBound_query_bind] at hrv
              rcases hrv with ⟨s, ctr, _, _, hk⟩ | ⟨hne, hrpos, hreach, hk⟩
              · have h := ih v (rem - 1) r (hrem.2 v) pref st knownReach hlen hc hfo hsub (hk v)
                simpa [hfh0] using h
              · have hv_reach : v ∈ st.reachable := by
                  apply hfo0.reach_mem q v hq hne
                  rcases hreach with hf | ⟨s, hrs, hs⟩
                  · exact Or.inl hf
                  · exact Or.inr ⟨s, hrs, hsub0 hs⟩
                have h := ih v (rem - 1) (r - 1) (hrem.2 v) pref st (insert v knownReach) hlen hc hfo
                  (fun _ => Finset.insert_subset_iff.mpr ⟨hv_reach, hsub0⟩) (hk v)
                simp only [hfh0, Bool.false_eq_true, ↓reduceIte] at h
                refine h.trans (ENNReal.div_le_div_right ?_ _)
                have hle1 : st.forbidden.card * (r - 1) ≤ st.forbidden.card * r :=
                  Nat.mul_le_mul_left _ (Nat.sub_le _ _)
                have hle2 : (r - 1) * (r - 1 - 1) / 2 ≤ r * (r - 1) / 2 :=
                  Nat.div_le_div_right (Nat.mul_le_mul (Nat.sub_le _ _) (by omega))
                exact_mod_cast Nat.add_le_add hle1 hle2
          | none =>
              have heq : sampleList (Ans := Digest32) rem =ᵈ
                  (do let d ← ($ᵗ Digest32 : ProbComp Digest32)
                      let suff' ← sampleList (Ans := Digest32) (rem - 1)
                      pure (d :: suff')) := by
                conv_lhs => rw [hrem_eq]
                refine (evalDistEq_sampleList_add 1 (rem - 1)).trans ?_
                simp only [sampleList, bind_assoc, pure_bind, List.singleton_append]
                exact EvalDistEq.rfl
              let : MeasurableSpace (List Digest32) := ⊤
              let : MeasurableSpace Digest32 := ⊤
              rw [prEvent_eq_evalDist_of_discrete, heq.evalDist_eq, ← prEvent_eq_evalDist_of_discrete,
                prEvent_bind_eq_lintegral_of_discrete]
              have hEqD : ∀ d : Digest32,
                  Pr{let x ← (sampleList (Ans := Digest32) (rem - 1) >>= fun suff' => pure (d :: suff'))}[
                    (ratchetTrackEval firstLabels (pref ++ x) (liftM (Sha256ROSpec.query q) >>= k) st).2.forbHit = true] =
                  Pr{let suff' ← sampleList (Ans := Digest32) (rem - 1)}[
                    (ratchetTrackEval firstLabels ((pref ++ [d]) ++ suff') (k d)
                      (ratchetTrackStep firstLabels q d st)).2.forbHit = true] := fun d => by
                rw [prEvent_bind_eq_lintegral_of_discrete, prEvent_eq_evalDist_of_discrete]
                have hStepD : ∀ suff' : List Digest32,
                    Pr{let x ← (pure (d :: suff') : ProbComp (List Digest32))}[
                      (ratchetTrackEval firstLabels (pref ++ x) (liftM (Sha256ROSpec.query q) >>= k) st).2.forbHit = true] =
                    Set.indicator {suff' | (ratchetTrackEval firstLabels ((pref ++ [d]) ++ suff') (k d)
                      (ratchetTrackStep firstLabels q d st)).2.forbHit = true} (fun _ => (1 : ℝ≥0∞)) suff' := by
                  intro suff'
                  have hget : (pref ++ d :: suff').getD st.realized.size default = d := by
                    rw [hlen, List.getD_eq_getElem?_getD, List.getElem?_append_right le_rfl, Nat.sub_self]; rfl
                  have hstep : ratchetTrackEval firstLabels (pref ++ d :: suff')
                      (liftM (Sha256ROSpec.query q) >>= k) st =
                      ratchetTrackEval firstLabels ((pref ++ [d]) ++ suff') (k d)
                        (ratchetTrackStep firstLabels q d st) := by
                    rw [ratchetTrackEval_query_bind, hq]
                    dsimp only
                    rw [hget]
                    simp only [List.append_assoc, List.singleton_append]
                  rw [prEvent_pure, hstep]
                  by_cases h : (ratchetTrackEval firstLabels ((pref ++ [d]) ++ suff') (k d)
                      (ratchetTrackStep firstLabels q d st)).2.forbHit = true <;> simp [Set.indicator]
                simp_rw [hStepD]
                rw [MeasureTheory.lintegral_indicator_const MeasurableSet.of_discrete, one_mul]
              simp_rw [hEqD]
              have hc_ext : ∀ d : Digest32, RatchetCacheTapeInv (pref ++ [d]) st := fun d =>
                ⟨hc.none_iff, fun q' b hb => by
                  obtain ⟨hlt, hcq', hreal⟩ := hc.births_ok q' b hb
                  have hget : (pref ++ [d]).getD b default = pref.getD b default := by
                    rw [List.getD_eq_getElem?_getD, List.getElem?_append_left (by omega), List.getD_eq_getElem?_getD]
                  exact ⟨hlt, hget.symm ▸ hcq', hget.symm ▸ hreal⟩⟩
              have hget_end : ∀ d : Digest32, (pref ++ [d]).getD st.realized.size default = d := fun d => by
                rw [hlen, List.getD_eq_getElem?_getD, List.getElem?_append_right le_rfl, Nat.sub_self]; rfl
              rw [isReachableVerifierBound_query_bind] at hrv
              rcases hrv with ⟨s, ctr, hex, hs, hk⟩ | ⟨hne, hrpos, hreach, hk⟩
              · -- Expand query with `s ∈ knownReach ⊆ st.reachable ⊆ st.forbidden`: ZERO cost, ZERO growth!
                have hexq : isExpandQuery q = true := by simp [isExpandQuery, hex]
                have hs_forb : s ∈ st.forbidden := hfo0.reach_sub (hsub0 hs)
                have hPerD : ∀ d : Digest32,
                    Pr{let suff' ← sampleList (Ans := Digest32) (rem - 1)}[
                      (ratchetTrackEval firstLabels ((pref ++ [d]) ++ suff') (k d)
                        (ratchetTrackStep firstLabels q d st)).2.forbHit = true] ≤
                    ((st.forbidden.card * r + r * (r - 1) / 2 : Nat) : ℝ≥0∞) / (2 ^ 256 : ℝ≥0∞) := by
                  intro d
                  have hfh_step : (ratchetTrackStep firstLabels q d st).forbHit = false := by
                    simp [ratchetTrackStep, hfh0, hexq]
                  have hforb_step : (ratchetTrackStep firstLabels q d st).forbidden = st.forbidden := by
                    dsimp only [ratchetTrackStep]
                    simp [hexq, hex, Finset.insert_eq_of_mem hs_forb]
                  have hreach_step : (ratchetTrackStep firstLabels q d st).reachable = st.reachable := by
                    dsimp only [ratchetTrackStep]; simp [hexq]
                  have hc1 := hget_end d ▸ ratchetCacheTapeInv_step firstLabels (pref ++ [d]) q st hq (hc_ext d)
                  have hfo1 : (ratchetTrackStep firstLabels q d st).forbHit = false →
                      RatchetForbOrderInv firstLabels (ratchetTrackStep firstLabels q d st) := fun hf => by
                    have hstep_fo := ratchetForbOrderInv_step firstLabels (pref ++ [d]) q st hq (hc_ext d) hfo0
                    rw [hget_end d] at hstep_fo
                    exact hstep_fo hf
                  have h := ih d (rem - 1) r (hrem.2 d) (pref ++ [d]) (ratchetTrackStep firstLabels q d st) knownReach
                    (by dsimp only [ratchetTrackStep]; rw [Array.size_push, List.length_append, hlen]; rfl)
                    hc1 hfo1 (fun _ => hreach_step.symm ▸ hsub0) (hk d)
                  simpa [hfh_step, hforb_step] using h
                refine (MeasureTheory.lintegral_mono hPerD).trans ?_
                rw [MeasureTheory.lintegral_const, evalDist_apply_univ_eq_one, mul_one]
              · -- Reachable non-expand (ratchet) query: `r` drops by 1!
                have hr_eq : r = 1 + (r - 1) := by omega
                have hReachCond : (!isExpandQuery q && (isFirstRatchetQuery firstLabels q ||
                    match ratchetSeedOf q with | some s => decide (s ∈ st.reachable) | none => false)) = true := by
                  simp only [Bool.and_eq_true, Bool.or_eq_true]
                  refine ⟨hne, ?_⟩
                  rcases hreach with hf | ⟨s, hrs, hs⟩
                  · exact Or.inl hf
                  · right; rw [hrs]; exact decide_eq_true (hsub0 hs)
                set tailB : ℝ≥0∞ :=
                  (((st.forbidden.card + 1) * (r - 1) + (r - 1) * (r - 1 - 1) / 2 : Nat) : ℝ≥0∞) /
                    (2 ^ 256 : ℝ≥0∞)
                have hPerD : ∀ d : Digest32,
                    Pr{let suff' ← sampleList (Ans := Digest32) (rem - 1)}[
                      (ratchetTrackEval firstLabels ((pref ++ [d]) ++ suff') (k d)
                        (ratchetTrackStep firstLabels q d st)).2.forbHit = true] ≤
                    (if d ∈ st.forbidden then (1 : ℝ≥0∞) else 0) + tailB := by
                  intro d
                  by_cases hd : d ∈ st.forbidden
                  · simp only [hd, ↓reduceIte]
                    exact (prEvent_le_one _).trans le_self_add
                  · simp only [hd, ↓reduceIte, zero_add]
                    have hfh_step : (ratchetTrackStep firstLabels q d st).forbHit = false := by
                      simp [ratchetTrackStep, hfh0, hd]
                    have hreach_step : (ratchetTrackStep firstLabels q d st).reachable = insert d st.reachable := by
                      dsimp only [ratchetTrackStep]; rw [ite_eq_left hReachCond]
                    have hc1 := hget_end d ▸ ratchetCacheTapeInv_step firstLabels (pref ++ [d]) q st hq (hc_ext d)
                    have hfo1 : (ratchetTrackStep firstLabels q d st).forbHit = false →
                        RatchetForbOrderInv firstLabels (ratchetTrackStep firstLabels q d st) := fun hf => by
                      have hstep_fo := ratchetForbOrderInv_step firstLabels (pref ++ [d]) q st hq (hc_ext d) hfo0
                      rw [hget_end d] at hstep_fo
                      exact hstep_fo hf
                    have h := ih d (rem - 1) (r - 1) (hrem.2 d) (pref ++ [d]) (ratchetTrackStep firstLabels q d st)
                      (insert d knownReach)
                      (by dsimp only [ratchetTrackStep]; rw [Array.size_push, List.length_append, hlen]; rfl)
                      hc1 hfo1 (fun _ => hreach_step.symm ▸ Finset.insert_subset_insert d hsub0) (hk d)
                    simp only [hfh_step, Bool.false_eq_true, ↓reduceIte] at h
                    refine h.trans (ENNReal.div_le_div_right ?_ _)
                    exact_mod_cast Nat.add_le_add_right
                      (Nat.mul_le_mul_right (r - 1) (ratchetTrackStep_forbidden_card_le firstLabels q d st)) _
                refine (MeasureTheory.lintegral_mono hPerD).trans ?_
                rw [MeasureTheory.lintegral_add_right _ measurable_const, MeasureTheory.lintegral_const,
                  evalDist_apply_univ_eq_one, mul_one, lintegral_uniformDigest32_mem_finset]
                dsimp only [tailB]
                rw [← ENNReal.add_div, ← Nat.cast_add]
                refine ENNReal.div_le_div_right ?_ _
                have hnat : st.forbidden.card +
                    ((st.forbidden.card + 1) * (r - 1) + (r - 1) * (r - 1 - 1) / 2) =
                    st.forbidden.card * r + r * (r - 1) / 2 := by
                  have htri : (r - 1) + (r - 1) * (r - 1 - 1) / 2 = r * (r - 1) / 2 := by
                    rcases r with _ | m
                    · omega
                    · simp only [Nat.add_sub_cancel]
                      have hmul : (m + 1) * m = 2 * m + m * (m - 1) := by
                        cases m with
                        | zero => simp
                        | succ n => simp only [Nat.add_sub_cancel]; ring
                      rw [hmul, Nat.add_comm (2 * m), Nat.add_mul_div_left _ _ (by norm_num), Nat.add_comm]
                  calc st.forbidden.card + ((st.forbidden.card + 1) * (r - 1) + (r - 1) * (r - 1 - 1) / 2)
                      = st.forbidden.card * (1 + (r - 1)) + ((r - 1) + (r - 1) * (r - 1 - 1) / 2) := by ring
                    _ = st.forbidden.card * r + r * (r - 1) / 2 := by rw [← hr_eq, htri]
                rw [hnat]

lemma ratchetTrackEval_forbidden_card_le (firstLabels : List String) (tape : List Digest32)
    {α : Type} (oa : OracleComp Sha256ROSpec α) :
    ∀ (rem : Nat), OracleComp.IsTotalQueryBound oa rem →
    ∀ (st : RatchetTrackState),
      (ratchetTrackEval firstLabels tape oa st).2.forbidden.card ≤ st.forbidden.card + rem := by
  induction oa using OracleComp.inductionOn with
  | pure x => intro _ _ st; exact Nat.le_add_right _ _
  | query_bind q k ih =>
      intro rem hrem st
      rw [isTotalQueryBound_query_bind_iff] at hrem
      have hpos : 0 < rem := hrem.1
      rw [ratchetTrackEval_query_bind]
      cases hq : st.cache q with
      | some v => exact (ih v (rem - 1) (hrem.2 v) st).trans (by omega)
      | none =>
          refine (ih _ (rem - 1) (hrem.2 _) _).trans ?_
          have hstep := ratchetTrackStep_forbidden_card_le firstLabels q (tape.getD st.realized.size default) st
          omega

lemma ratchetTrackEval_realized_size_le (firstLabels : List String) (tape : List Digest32)
    {α : Type} (oa : OracleComp Sha256ROSpec α) :
    ∀ (rem : Nat), OracleComp.IsTotalQueryBound oa rem →
    ∀ (st : RatchetTrackState),
      (ratchetTrackEval firstLabels tape oa st).2.realized.size ≤ st.realized.size + rem := by
  induction oa using OracleComp.inductionOn with
  | pure x => intro _ _ st; exact Nat.le_add_right _ _
  | query_bind q k ih =>
      intro rem hrem st
      rw [isTotalQueryBound_query_bind_iff] at hrem
      have hpos : 0 < rem := hrem.1
      rw [ratchetTrackEval_query_bind]
      cases hq : st.cache q with
      | some v => exact (ih v (rem - 1) (hrem.2 v) st).trans (by omega)
      | none =>
          refine (ih _ (rem - 1) (hrem.2 _) _).trans ?_
          dsimp only [ratchetTrackStep]; rw [Array.size_push]; omega

/-- Auxiliary induction on `prover` for the combined ratchet-only `forbHit` bound of
`prover >>= verif`: cleanly handles `stP.realized.size < Q` without splitting unused tape entries. -/
lemma prEvent_ratchetTrackEval_proverVerif_forbHit_aux (firstLabels : List String)
    {α β : Type} (prover : OracleComp Sha256ROSpec α) (verif : α → OracleComp Sha256ROSpec β)
    (remV R : Nat)
    (hV : ∀ x, OracleComp.IsTotalQueryBound (verif x) remV)
    (hRV : ∀ x, IsReachableVerifierBound firstLabels (verif x) R ∅) :
    ∀ (Q : Nat), OracleComp.IsTotalQueryBound prover Q →
    ∀ (pref : List Digest32) (st : RatchetTrackState),
      st.realized.size = pref.length →
      RatchetCacheTapeInv pref st →
      (st.forbHit = false → RatchetForbOrderInv firstLabels st) →
      Pr{let suff ← sampleList (Ans := Digest32) (Q + remV)}[
          (ratchetTrackEval firstLabels (pref ++ suff) (prover >>= verif) st).2.forbHit = true] ≤
        if st.forbHit then 1
        else ((st.forbidden.card * (Q + R) + (Q + R) * (Q + R - 1) / 2 : Nat) : ℝ≥0∞) /
          (2 ^ 256 : ℝ≥0∞) := by
  induction prover using OracleComp.inductionOn with
  | pure x =>
      intro Q _ pref st hlen hc hfo
      simp only [pure_bind]
      have heq : sampleList (Ans := Digest32) (Q + remV) =ᵈ
          (do let suff1 ← sampleList (Ans := Digest32) remV
              let suff2 ← sampleList (Ans := Digest32) Q
              pure (suff1 ++ suff2)) := by
        rw [Nat.add_comm]; exact evalDistEq_sampleList_add remV Q
      let : MeasurableSpace (List Digest32) := ⊤
      rw [prEvent_eq_evalDist_of_discrete, heq.evalDist_eq, ← prEvent_eq_evalDist_of_discrete,
        prEvent_bind_eq_lintegral_of_discrete]
      have hDrop :
          (∫⁻ suff1 : List Digest32,
            Pr{let x' ← (sampleList (Ans := Digest32) Q >>= fun suff2 => pure (suff1 ++ suff2))}[
              (ratchetTrackEval firstLabels (pref ++ x') (verif x) st).2.forbHit = true]
            ∂𝒟[sampleList (Ans := Digest32) remV]) =
          Pr{let suff1 ← sampleList (Ans := Digest32) remV}[
            (ratchetTrackEval firstLabels (pref ++ suff1) (verif x) st).2.forbHit = true] := by
        have hInner : ∀ suff1 ∈ support (sampleList (Ans := Digest32) remV),
            Pr{let x' ← (sampleList (Ans := Digest32) Q >>= fun suff2 => pure (suff1 ++ suff2))}[
              (ratchetTrackEval firstLabels (pref ++ x') (verif x) st).2.forbHit = true] =
            if (ratchetTrackEval firstLabels (pref ++ suff1) (verif x) st).2.forbHit = true then 1 else 0 := by
          intro suff1 hs1
          have hsl : suff1.length = remV := length_of_mem_support_sampleList _ _ hs1
          rw [prEvent_bind_eq_lintegral_of_discrete]
          have hcon : ∀ suff2 : List Digest32,
              Pr{let x' ← (pure (suff1 ++ suff2) : ProbComp (List Digest32))}[
                (ratchetTrackEval firstLabels (pref ++ x') (verif x) st).2.forbHit = true] =
              if (ratchetTrackEval firstLabels (pref ++ suff1) (verif x) st).2.forbHit = true then 1 else 0 := by
            intro suff2
            rw [prEvent_pure, show pref ++ (suff1 ++ suff2) = (pref ++ suff1) ++ suff2 by simp [List.append_assoc],
              ratchetTrackEval_append_extra firstLabels (verif x) remV (hV x) (pref ++ suff1) suff2 st
                (by rw [List.length_append, ← hlen, hsl])]
          simp_rw [hcon]
          rw [MeasureTheory.lintegral_const, evalDist_apply_univ_eq_one, mul_one]
        rw [MeasureTheory.lintegral_congr_ae
          (evalDist.ae_of_forall_mem_support _ _ MeasurableSet.of_discrete hInner)]
        rw [prEvent_eq_evalDist_of_discrete]
        have hind : (fun suff1 : List Digest32 =>
            if (ratchetTrackEval firstLabels (pref ++ suff1) (verif x) st).2.forbHit = true then (1 : ℝ≥0∞) else 0) =
            Set.indicator {suff1 | (ratchetTrackEval firstLabels (pref ++ suff1) (verif x) st).2.forbHit = true} (fun _ => 1) := by
          ext s; simp [Set.indicator]
        rw [hind, MeasureTheory.lintegral_indicator_const MeasurableSet.of_discrete, one_mul]
      rw [hDrop]
      refine (prEvent_ratchetTrackEval_verifier_forbHit_le firstLabels (verif x) remV R (hV x)
        pref st ∅ hlen hc hfo (fun _ => Finset.empty_subset _) (hRV x)).trans ?_
      split_ifs
      · exact le_rfl
      · refine ENNReal.div_le_div_right ?_ _
        have h1 : st.forbidden.card * R ≤ st.forbidden.card * (Q + R) :=
          Nat.mul_le_mul_left _ (Nat.le_add_left R Q)
        have h2 : R * (R - 1) / 2 ≤ (Q + R) * (Q + R - 1) / 2 :=
          Nat.div_le_div_right (Nat.mul_le_mul (Nat.le_add_left R Q) (by omega))
        exact_mod_cast Nat.add_le_add h1 h2
  | query_bind q k ih =>
      intro Q hQ pref st hlen hc hfo
      rw [isTotalQueryBound_query_bind_iff] at hQ
      have hpos : 0 < Q := hQ.1
      have hQ_eq : Q = 1 + (Q - 1) := by omega
      have hQR_eq : Q + R = 1 + ((Q - 1) + R) := by omega
      rw [bind_assoc]
      cases hq : st.cache q with
      | some v =>
          have hStep : ∀ suff,
              ratchetTrackEval firstLabels (pref ++ suff)
                (liftM (Sha256ROSpec.query q) >>= fun d => k d >>= verif) st =
              ratchetTrackEval firstLabels (pref ++ suff) (k v >>= verif) st := fun suff => by
            rw [ratchetTrackEval_query_bind, hq]
          simp_rw [hStep]
          have heq : sampleList (Ans := Digest32) (Q + remV) =ᵈ
              (do let suff1 ← sampleList (Ans := Digest32) ((Q - 1) + remV)
                  let a ← ($ᵗ Digest32 : ProbComp Digest32)
                  pure (suff1 ++ [a])) := by
            conv_lhs => rw [show Q + remV = ((Q - 1) + remV) + 1 by omega]
            refine (evalDistEq_sampleList_add ((Q - 1) + remV) 1).trans ?_
            exact EvalDistEq.bind_right _ fun _ => by simp [sampleList]
          let : MeasurableSpace (List Digest32) := ⊤
          let : MeasurableSpace Digest32 := ⊤
          rw [prEvent_eq_evalDist_of_discrete, heq.evalDist_eq, ← prEvent_eq_evalDist_of_discrete,
            prEvent_bind_eq_lintegral_of_discrete]
          have hKV_bound : OracleComp.IsTotalQueryBound (k v >>= verif) ((Q - 1) + remV) :=
            isTotalQueryBound_bind (hQ.2 v) hV
          have hIntEq :
              (∫⁻ suff1 : List Digest32,
                Pr{let x' ← (($ᵗ Digest32 : ProbComp Digest32) >>= fun a => pure (suff1 ++ [a]))}[
                  (ratchetTrackEval firstLabels (pref ++ x') (k v >>= verif) st).2.forbHit = true]
                ∂𝒟[sampleList (Ans := Digest32) ((Q - 1) + remV)]) =
              Pr{let suff1 ← sampleList (Ans := Digest32) ((Q - 1) + remV)}[
                (ratchetTrackEval firstLabels (pref ++ suff1) (k v >>= verif) st).2.forbHit = true] := by
            have hInner : ∀ suff1 ∈ support (sampleList (Ans := Digest32) ((Q - 1) + remV)),
                Pr{let x' ← (($ᵗ Digest32 : ProbComp Digest32) >>= fun a => pure (suff1 ++ [a]))}[
                  (ratchetTrackEval firstLabels (pref ++ x') (k v >>= verif) st).2.forbHit = true] =
                if (ratchetTrackEval firstLabels (pref ++ suff1) (k v >>= verif) st).2.forbHit = true then 1 else 0 := by
              intro suff1 hs1
              have hsl : suff1.length = (Q - 1) + remV := length_of_mem_support_sampleList _ _ hs1
              rw [prEvent_bind_eq_lintegral_of_discrete]
              have hcon : ∀ a : Digest32,
                  Pr{let x' ← (pure (suff1 ++ [a]) : ProbComp (List Digest32))}[
                    (ratchetTrackEval firstLabels (pref ++ x') (k v >>= verif) st).2.forbHit = true] =
                  if (ratchetTrackEval firstLabels (pref ++ suff1) (k v >>= verif) st).2.forbHit = true then 1 else 0 := by
                intro a
                rw [prEvent_pure, show pref ++ (suff1 ++ [a]) = (pref ++ suff1) ++ [a] by simp [List.append_assoc],
                  ratchetTrackEval_append_extra firstLabels (k v >>= verif) ((Q - 1) + remV) hKV_bound
                    (pref ++ suff1) [a] st (by rw [List.length_append, ← hlen, hsl])]
              simp_rw [hcon]
              rw [MeasureTheory.lintegral_const, evalDist_apply_univ_eq_one, mul_one]
            rw [MeasureTheory.lintegral_congr_ae
              (evalDist.ae_of_forall_mem_support _ _ MeasurableSet.of_discrete hInner)]
            rw [prEvent_eq_evalDist_of_discrete]
            have hind : (fun suff1 : List Digest32 =>
                if (ratchetTrackEval firstLabels (pref ++ suff1) (k v >>= verif) st).2.forbHit = true then (1 : ℝ≥0∞) else 0) =
                Set.indicator {suff1 | (ratchetTrackEval firstLabels (pref ++ suff1) (k v >>= verif) st).2.forbHit = true} (fun _ => 1) := by
              ext s; simp [Set.indicator]
            rw [hind, MeasureTheory.lintegral_indicator_const MeasurableSet.of_discrete, one_mul]
          rw [hIntEq]
          refine (ih v (Q - 1) (hQ.2 v) pref st hlen hc hfo).trans ?_
          split_ifs
          · exact le_rfl
          · refine ENNReal.div_le_div_right ?_ _
            have h1 : st.forbidden.card * ((Q - 1) + R) ≤ st.forbidden.card * (Q + R) :=
              Nat.mul_le_mul_left _ (by omega)
            have h2 : ((Q - 1) + R) * ((Q - 1) + R - 1) / 2 ≤ (Q + R) * (Q + R - 1) / 2 :=
              Nat.div_le_div_right (Nat.mul_le_mul (by omega) (by omega))
            exact_mod_cast Nat.add_le_add h1 h2
      | none =>
          have heq : sampleList (Ans := Digest32) (Q + remV) =ᵈ
              (do let d ← ($ᵗ Digest32 : ProbComp Digest32)
                  let suff' ← sampleList (Ans := Digest32) ((Q - 1) + remV)
                  pure (d :: suff')) := by
            conv_lhs => rw [show Q + remV = 1 + ((Q - 1) + remV) by omega]
            refine (evalDistEq_sampleList_add 1 ((Q - 1) + remV)).trans ?_
            simp only [sampleList, bind_assoc, pure_bind, List.singleton_append]
            exact EvalDistEq.rfl
          let : MeasurableSpace (List Digest32) := ⊤
          let : MeasurableSpace Digest32 := ⊤
          rw [prEvent_eq_evalDist_of_discrete, heq.evalDist_eq, ← prEvent_eq_evalDist_of_discrete,
            prEvent_bind_eq_lintegral_of_discrete]
          have hc_ext : ∀ d : Digest32, RatchetCacheTapeInv (pref ++ [d]) st := fun d =>
            ⟨hc.none_iff, fun q' b hb => by
              obtain ⟨hlt, hcq', hreal⟩ := hc.births_ok q' b hb
              have hget : (pref ++ [d]).getD b default = pref.getD b default := by
                rw [List.getD_eq_getElem?_getD, List.getElem?_append_left (by omega), List.getD_eq_getElem?_getD]
              exact ⟨hlt, hget.symm ▸ hcq', hget.symm ▸ hreal⟩⟩
          have hget_end : ∀ d : Digest32, (pref ++ [d]).getD st.realized.size default = d := fun d => by
            rw [hlen, List.getD_eq_getElem?_getD, List.getElem?_append_right le_rfl, Nat.sub_self]; rfl
          have hPerD : ∀ d : Digest32,
              Pr{let x' ← (sampleList (Ans := Digest32) ((Q - 1) + remV) >>= fun suff' => pure (d :: suff'))}[
                (ratchetTrackEval firstLabels (pref ++ x')
                  (liftM (Sha256ROSpec.query q) >>= fun d' => k d' >>= verif) st).2.forbHit = true] ≤
              if (ratchetTrackStep firstLabels q d st).forbHit then 1
              else (((st.forbidden.card + 1) * ((Q - 1) + R) +
                    ((Q - 1) + R) * ((Q - 1) + R - 1) / 2 : Nat) : ℝ≥0∞) / (2 ^ 256 : ℝ≥0∞) := by
            intro d
            have hEqD :
                Pr{let x' ← (sampleList (Ans := Digest32) ((Q - 1) + remV) >>= fun suff' => pure (d :: suff'))}[
                  (ratchetTrackEval firstLabels (pref ++ x')
                    (liftM (Sha256ROSpec.query q) >>= fun d' => k d' >>= verif) st).2.forbHit = true] =
                Pr{let suff' ← sampleList (Ans := Digest32) ((Q - 1) + remV)}[
                  (ratchetTrackEval firstLabels ((pref ++ [d]) ++ suff') (k d >>= verif)
                    (ratchetTrackStep firstLabels q d st)).2.forbHit = true] := by
              rw [prEvent_bind_eq_lintegral_of_discrete, prEvent_eq_evalDist_of_discrete]
              have hStepD : ∀ suff' : List Digest32,
                  Pr{let x' ← (pure (d :: suff') : ProbComp (List Digest32))}[
                    (ratchetTrackEval firstLabels (pref ++ x')
                      (liftM (Sha256ROSpec.query q) >>= fun d' => k d' >>= verif) st).2.forbHit = true] =
                  Set.indicator {suff' | (ratchetTrackEval firstLabels ((pref ++ [d]) ++ suff') (k d >>= verif)
                    (ratchetTrackStep firstLabels q d st)).2.forbHit = true} (fun _ => (1 : ℝ≥0∞)) suff' := by
                intro suff'
                have hget : (pref ++ d :: suff').getD st.realized.size default = d := by
                  rw [hlen, List.getD_eq_getElem?_getD, List.getElem?_append_right le_rfl, Nat.sub_self]; rfl
                have hstep : ratchetTrackEval firstLabels (pref ++ d :: suff')
                    (liftM (Sha256ROSpec.query q) >>= fun d' => k d' >>= verif) st =
                    ratchetTrackEval firstLabels ((pref ++ [d]) ++ suff') (k d >>= verif)
                      (ratchetTrackStep firstLabels q d st) := by
                  rw [ratchetTrackEval_query_bind, hq]; dsimp only; rw [hget]
                  simp only [List.append_assoc, List.singleton_append]
                rw [prEvent_pure, hstep]
                by_cases h : (ratchetTrackEval firstLabels ((pref ++ [d]) ++ suff') (k d >>= verif)
                    (ratchetTrackStep firstLabels q d st)).2.forbHit = true <;> simp [Set.indicator]
              simp_rw [hStepD]
              rw [MeasureTheory.lintegral_indicator_const MeasurableSet.of_discrete, one_mul]
            rw [hEqD]
            have hc1 := hget_end d ▸ ratchetCacheTapeInv_step firstLabels (pref ++ [d]) q st hq (hc_ext d)
            have hfo1 : (ratchetTrackStep firstLabels q d st).forbHit = false →
                RatchetForbOrderInv firstLabels (ratchetTrackStep firstLabels q d st) := fun hf => by
              have hst0_nf : st.forbHit = false := by
                dsimp only [ratchetTrackStep] at hf; rw [Bool.or_eq_false_iff] at hf; exact hf.1
              have hstep_fo := ratchetForbOrderInv_step firstLabels (pref ++ [d]) q st hq (hc_ext d) (hfo hst0_nf)
              rw [hget_end d] at hstep_fo
              exact hstep_fo hf
            refine (ih d (Q - 1) (hQ.2 d) (pref ++ [d]) (ratchetTrackStep firstLabels q d st)
              (by dsimp only [ratchetTrackStep]; rw [Array.size_push, List.length_append, hlen]; rfl)
              hc1 hfo1).trans ?_
            split_ifs
            · exact le_rfl
            · refine ENNReal.div_le_div_right ?_ _
              exact_mod_cast Nat.add_le_add_right
                (Nat.mul_le_mul_right ((Q - 1) + R) (ratchetTrackStep_forbidden_card_le firstLabels q d st)) _
          refine (MeasureTheory.lintegral_mono hPerD).trans ?_
          cases hfh : st.forbHit with
          | true =>
              have h1 : ∀ d, (ratchetTrackStep firstLabels q d st).forbHit = true := fun d => by
                simp [ratchetTrackStep, hfh]
              simp_rw [h1, ite_true]
              rw [MeasureTheory.lintegral_const, evalDist_apply_univ_eq_one, mul_one]
          | false =>
              simp only [Bool.false_eq_true, ↓reduceIte]
              set tailB : ℝ≥0∞ :=
                (((st.forbidden.card + 1) * ((Q - 1) + R) +
                  ((Q - 1) + R) * ((Q - 1) + R - 1) / 2 : Nat) : ℝ≥0∞) / (2 ^ 256 : ℝ≥0∞)
              have hLeInd : ∀ d : Digest32,
                  (if (ratchetTrackStep firstLabels q d st).forbHit = true then (1 : ℝ≥0∞) else tailB) ≤
                  (if d ∈ st.forbidden then (1 : ℝ≥0∞) else 0) + tailB := by
                intro d
                simp only [ratchetTrackStep, hfh, Bool.false_or]
                by_cases hd : d ∈ st.forbidden
                · simp only [hd, decide_true, Bool.and_true, ↓reduceIte]
                  cases isExpandQuery q <;> simp
                · simp only [hd, decide_false, Bool.and_false, Bool.false_eq_true, ↓reduceIte, zero_add, le_rfl]
              refine (MeasureTheory.lintegral_mono hLeInd).trans ?_
              rw [MeasureTheory.lintegral_add_right _ measurable_const, MeasureTheory.lintegral_const,
                evalDist_apply_univ_eq_one, mul_one, lintegral_uniformDigest32_mem_finset]
              dsimp only [tailB]
              rw [← ENNReal.add_div, ← Nat.cast_add]
              refine ENNReal.div_le_div_right ?_ _
              have hnat : st.forbidden.card +
                  ((st.forbidden.card + 1) * ((Q - 1) + R) + ((Q - 1) + R) * ((Q - 1) + R - 1) / 2) =
                  st.forbidden.card * (Q + R) + (Q + R) * (Q + R - 1) / 2 := by
                set m := (Q - 1) + R
                have hm1 : Q + R = m + 1 := by omega
                have htri : m + m * (m - 1) / 2 = (m + 1) * m / 2 := by
                  have hmul : (m + 1) * m = 2 * m + m * (m - 1) := by
                    cases m with
                    | zero => simp
                    | succ n => simp only [Nat.add_sub_cancel]; ring
                  rw [hmul, Nat.add_comm (2 * m), Nat.add_mul_div_left _ _ (by norm_num), Nat.add_comm]
                rw [hm1, Nat.add_sub_cancel]
                calc st.forbidden.card + ((st.forbidden.card + 1) * m + m * (m - 1) / 2)
                    = st.forbidden.card * (m + 1) + (m + m * (m - 1) / 2) := by ring
                  _ = st.forbidden.card * (m + 1) + (m + 1) * m / 2 := by rw [htri]
              rw [hnat]

/-- Combined ratchet-only `forbHit` bound for `prover >>= verif`:
`Pr[forbHit = true] ≤ ((Q + R) * (Q + R - 1) / 2) / 2^256`! -/
lemma prEvent_ratchetTrackEval_proverVerif_forbHit_le (firstLabels : List String)
    {α β : Type} (prover : OracleComp Sha256ROSpec α) (verif : α → OracleComp Sha256ROSpec β)
    (Q remV R : Nat)
    (hQ : OracleComp.IsTotalQueryBound prover Q)
    (hV : ∀ x, OracleComp.IsTotalQueryBound (verif x) remV)
    (hRV : ∀ x, IsReachableVerifierBound firstLabels (verif x) R ∅) :
    Pr{let ω ← sampleList (Ans := Digest32) (Q + remV)}[
        (ratchetTrackEval firstLabels ω (prover >>= verif) {}).2.forbHit = true] ≤
      (((Q + R) * (Q + R - 1) / 2 : Nat) : ℝ≥0∞) / (2 ^ 256 : ℝ≥0∞) := by
  have h := prEvent_ratchetTrackEval_proverVerif_forbHit_aux firstLabels prover verif remV R hV hRV Q hQ
    [] {} rfl (ratchetCacheTapeInv_empty []) (fun _ => ratchetForbOrderInv_empty firstLabels)
  simpa only [List.nil_append, Finset.card_empty, Nat.zero_mul, Nat.zero_add,
    Bool.false_eq_true, ↓reduceIte] using h

/-! ### Section 2: Generic Stage-4 Affine-Tracked Ratchet Rewinder -/

/-- Group-erased rerun view received by the Stage-4 rewinder:
`(proj, forkSlots, realizedAnswers)`. -/
abbrev Stage4View (Proj : Type) : Type := Proj × List Nat × List Digest32

/-- Decoded Stage-4 scalar transcript data for `k` IPA rounds (with optional `alpha` for Spartan).
`prefixSlots` lists all ratchet slots strictly preceding `alphaSlot` (empty for IPA; Stages 1–3
ratchet slots for Spartan, starting with `rootSlot`). -/
structure DecodedStage4 (F : Type) (k : Nat) where
  prefixSlots : List Nat
  hasAlpha : Bool
  alphaSlot : Nat
  alpha : F
  wSlot : Nat
  w : F
  uSlots : Fin k → Nat
  us : Fin k → F
  cSlot : Nat
  c : F
  rU : Array F
  z1 : F
  z2 : F
  wU : F
  eU : F

def listStrictlyInc : List Nat → Bool
  | [] => true
  | [_] => true
  | a :: b :: rest => decide (a < b) && listStrictlyInc (b :: rest)

def DecodedStage4.slotsThroughAlpha {F : Type} {k : Nat} (sp : DecodedStage4 F k) : List Nat :=
  sp.prefixSlots ++ (if sp.hasAlpha then [sp.alphaSlot] else [])

def DecodedStage4.slotsThroughW {F : Type} {k : Nat} (sp : DecodedStage4 F k) : List Nat :=
  sp.slotsThroughAlpha ++ [sp.wSlot]

def DecodedStage4.slotsThroughU {F : Type} {k : Nat} (sp : DecodedStage4 F k) (j : Fin k) : List Nat :=
  sp.slotsThroughW ++ (List.finRange (j.val + 1)).map (fun i => sp.uSlots ⟨i.val, by omega⟩)

def DecodedStage4.slotsThroughC {F : Type} {k : Nat} (sp : DecodedStage4 F k) : List Nat :=
  sp.slotsThroughW ++ (List.finRange k).map sp.uSlots ++ [sp.cSlot]

/-- Stage-4 ratchet slot chain `[wSlot, uSlots 0, ..., uSlots j]` (length `j.val + 2`). -/
def DecodedStage4.chainThroughU {F : Type} {k : Nat} (sp : DecodedStage4 F k) (j : Fin k) : List Nat :=
  sp.wSlot :: (List.finRange (j.val + 1)).map (fun i => sp.uSlots ⟨i.val, by omega⟩)

/-- Stage-4 ratchet slot chain `[wSlot, uSlots 0, ..., uSlots (k-1), cSlot]` (length `k + 2`). -/
def DecodedStage4.chainThroughC {F : Type} {k : Nat} (sp : DecodedStage4 F k) : List Nat :=
  sp.wSlot :: (List.finRange k).map sp.uSlots ++ [sp.cSlot]

lemma list_getLastD_eq_getElem {α : Type} (l : List α) (d : α) (hne : 0 < l.length) :
    l.getLastD d = l[l.length - 1]'(by omega) := by
  induction l generalizing d with
  | nil => simp at hne
  | cons a rest ih =>
      cases rest with
      | nil => simp [List.getLastD]
      | cons b rest' =>
          have h1 : (a :: b :: rest').getLastD d = (b :: rest').getLastD a := rfl
          rw [h1, ih a (by simp)]
          simp

lemma list_getLastD_eq_head_reverse {α : Type} (l : List α) (d : α) (hd : α) (tl : List α)
    (hrev : l.reverse = hd :: tl) :
    l.getLastD d = hd := by
  have hne : 0 < l.length := by
    have := congrArg List.length hrev
    simp at this; omega
  rw [list_getLastD_eq_getElem l d hne]
  have h0 : l.reverse[0]'(by rw [hrev]; simp) = hd := by simp [hrev]
  rw [← h0, List.getElem_reverse]
  simp

lemma DecodedStage4.chainThroughU_getLastD {F : Type} {k : Nat} (sp : DecodedStage4 F k) (j : Fin k) :
    (sp.chainThroughU j).getLastD 0 = sp.uSlots j := by
  dsimp only [DecodedStage4.chainThroughU]
  rw [list_getLastD_eq_getElem _ 0 (by simp)]
  simp [List.length_map, List.length_finRange]

lemma DecodedStage4.chainThroughC_getLastD {F : Type} {k : Nat} (sp : DecodedStage4 F k) :
    sp.chainThroughC.getLastD 0 = sp.cSlot := by
  dsimp only [DecodedStage4.chainThroughC]
  rw [show sp.wSlot :: (List.finRange k).map sp.uSlots ++ [sp.cSlot] =
      (sp.wSlot :: (List.finRange k).map sp.uSlots) ++ [sp.cSlot] from rfl]
  simp [List.getLastD]

lemma DecodedStage4.slotsThroughAlpha_getLastD {F : Type} {k : Nat} (sp : DecodedStage4 F k)
    (hA : sp.hasAlpha = true) :
    sp.slotsThroughAlpha.getLastD 0 = sp.alphaSlot := by
  simp [DecodedStage4.slotsThroughAlpha, hA]

def stage4OkAlpha {F Proj : Type} {k : Nat}
    (decode : Stage4View Proj → Option (DecodedStage4 F k))
    (b : Nat) (targetChain : List Nat) (v : Stage4View Proj) : Bool :=
  match decode v with
  | some sp =>
      sp.hasAlpha && sp.alphaSlot == b && listStrictlyInc sp.slotsThroughAlpha &&
        sp.slotsThroughAlpha == targetChain
  | none => false

def stage4OkW {F Proj : Type} {k : Nat}
    (decode : Stage4View Proj → Option (DecodedStage4 F k)) (b : Nat) (v : Stage4View Proj) : Bool :=
  match decode v with
  | some sp => sp.wSlot == b && listStrictlyInc sp.slotsThroughW
  | none => false

def stage4OkU {F Proj : Type} {k : Nat}
    (decode : Stage4View Proj → Option (DecodedStage4 F k))
    (j : Fin k) (b : Nat) (targetChain : List Nat) (v : Stage4View Proj) : Bool :=
  match decode v with
  | some sp =>
      sp.uSlots j == b && listStrictlyInc (sp.slotsThroughU j) &&
        sp.chainThroughU j == targetChain
  | none => false

def stage4OkC {F Proj : Type} {k : Nat}
    (decode : Stage4View Proj → Option (DecodedStage4 F k))
    (b : Nat) (targetChain : List Nat) (v : Stage4View Proj) : Bool :=
  match decode v with
  | some sp =>
      sp.cSlot == b && listStrictlyInc sp.slotsThroughC &&
        sp.chainThroughC == targetChain
  | none => false

def stage4OkRoot {Proj : Type}
    (rootSlotOf : Stage4View Proj → Option Nat) (b : Nat) (v : Stage4View Proj) : Bool :=
  rootSlotOf v == some b

def stage4SlotAlpha {F Proj : Type} {k : Nat}
    (decode : Stage4View Proj → Option (DecodedStage4 F k)) (v : Stage4View Proj) : Option Nat :=
  (decode v).bind fun sp => if listStrictlyInc sp.slotsThroughAlpha then some sp.alphaSlot else none

def stage4SlotW {F Proj : Type} {k : Nat}
    (decode : Stage4View Proj → Option (DecodedStage4 F k)) (v : Stage4View Proj) : Option Nat :=
  (decode v).bind fun sp => if listStrictlyInc sp.slotsThroughW then some sp.wSlot else none

def stage4SlotU {F Proj : Type} {k : Nat}
    (decode : Stage4View Proj → Option (DecodedStage4 F k)) (j : Fin k) (v : Stage4View Proj) : Option Nat :=
  (decode v).bind fun sp => if listStrictlyInc (sp.slotsThroughU j) then some (sp.uSlots j) else none

def stage4SlotC {F Proj : Type} {k : Nat}
    (decode : Stage4View Proj → Option (DecodedStage4 F k)) (v : Stage4View Proj) : Option Nat :=
  (decode v).bind fun sp => if listStrictlyInc sp.slotsThroughC then some sp.cSlot else none

/-- Affine-tracked IPA opening state:
`openTripleEval (a, r, y) = comm + cInv • rS + ∑ j, (uL j • L j + uR j • R j)`. -/
structure Stage4LinOut (F : Type) (k : Nat) where
  a : Array F
  r : F
  y : F
  uL : Fin k → F
  uR : Fin k → F
  cInv : F

/-- Stage-4 extraction output: either a non-zero DLR on `ipaBasis`, a single clean opening
`(a, r)` (for IPA or combined Spartan commitment), or split `(wVec, rW, eVec, rE)` (for Spartan). -/
inductive Stage4Out (F : Type) (bigK : Nat) where
  | dlr (coeffs : Option (Fin bigK) ⊕ Unit → F)
  | single (vec : Array F) (rH : F)
  | splitWE (wVec : Array F) (rW : F) (eVec : Array F) (rE : F)

def stage4DiffDLR {F : Type} [FieldModel F] (bigK : Nat)
    (a0 : Array F) (r0 y0 : F) (a1 : Array F) (r1 y1 : F) :
    Option (Fin bigK) ⊕ Unit → F
  | .inl none => r0 - r1
  | .inl (some idx) => a0.getD idx.val 0 - a1.getD idx.val 0
  | .inr () => y0 - y1

def stage4LinComb2Arr {F : Type} [FieldModel F] (n : Nat)
    (c0 : F) (a0 : Array F) (c1 : F) (a1 : Array F) : Array F :=
  Array.ofFn (n := n) fun i => c0 * a0.getD i.val 0 + c1 * a1.getD i.val 0

def stage4LinComb3Arr {F : Type} [FieldModel F] (n : Nat)
    (c0 : F) (a0 : Array F) (c1 : F) (a1 : Array F) (c2 : F) (a2 : Array F) : Array F :=
  Array.ofFn (n := n) fun i =>
    c0 * a0.getD i.val 0 + c1 * a1.getD i.val 0 + c2 * a2.getD i.val 0

def stage4LinComb2Out {F : Type} [FieldModel F] {k : Nat}
    (c0 : F) (o0 : Stage4LinOut F k) (c1 : F) (o1 : Stage4LinOut F k) : Stage4LinOut F k where
  a := stage4LinComb2Arr (2 ^ k) c0 o0.a c1 o1.a
  r := c0 * o0.r + c1 * o1.r
  y := c0 * o0.y + c1 * o1.y
  uL := fun j => c0 * o0.uL j + c1 * o1.uL j
  uR := fun j => c0 * o0.uR j + c1 * o1.uR j
  cInv := c0 * o0.cInv + c1 * o1.cInv

def stage4LinComb3Out {F : Type} [FieldModel F] {k : Nat}
    (c0 : F) (o0 : Stage4LinOut F k) (c1 : F) (o1 : Stage4LinOut F k)
    (c2 : F) (o2 : Stage4LinOut F k) : Stage4LinOut F k where
  a := stage4LinComb3Arr (2 ^ k) c0 o0.a c1 o1.a c2 o2.a
  r := c0 * o0.r + c1 * o1.r + c2 * o2.r
  y := c0 * o0.y + c1 * o1.y + c2 * o2.y
  uL := fun j => c0 * o0.uL j + c1 * o1.uL j + c2 * o2.uL j
  uR := fun j => c0 * o0.uR j + c1 * o1.uR j + c2 * o2.uR j
  cInv := c0 * o0.cInv + c1 * o1.cInv + c2 * o2.cInv

/-- Bounded retry loop returning the first `some` outcome (zero `unifSpec` queries). -/
def firstSuccessRun {ι : Type} {Spec : OracleSpec ι} {α : Type}
    (trial : OracleComp Spec (Option α)) : Nat → OracleComp Spec (Option α)
  | 0 => pure none
  | B + 1 => do
      match ← trial with
      | some a => pure (some a)
      | none => firstSuccessRun trial B

/-- Single seeded rerun at prefix `pref`, filtering on `ok` and invoking continuation `cont`. -/
def stage4RerunAt {Proj α : Type}
    (pref : List Digest32) (ok : Stage4View Proj → Bool)
    (cont : Stage4View Proj → OracleComp (unifSpec + InternalSeededRerunSpec Digest32 Proj) (Option α)) :
    OracleComp (unifSpec + InternalSeededRerunSpec Digest32 Proj) (Option α) := do
  let (optPS, ans') ← liftM ((InternalSeededRerunSpec Digest32 Proj).query pref)
  match optPS with
  | none => pure none
  | some (proj', slots') =>
      let v' : Stage4View Proj := (proj', slots', ans')
      if ok v' then cont v' else pure none

def stage4SolveBase {F Proj : Type} [FieldModel F] {k : Nat}
    (decode : Stage4View Proj → Option (DecodedStage4 F k))
    (v : Stage4View Proj) : Option (Stage4LinOut F k) := do
  let sp ← decode v
  if sp.c == 0 || sp.rU.size != k || !listStrictlyInc sp.slotsThroughC then none
  else
    let invC := sp.c⁻¹
    let usArr := Array.ofFn sp.us
    let rawA := foldGenScalars sp.z1 usArr (batchInvert usArr)
    let a := Array.ofFn (n := 2 ^ k) fun i => rawA.getD i.val 0 * invC
    let r := sp.z2 * invC
    let y := (MLE.innerProd a (EqPoly.evals sp.rU) - (sp.wU + sp.alpha * sp.eU)) * sp.w
    let uL : Fin k → F := fun j => sp.us j * sp.us j
    let uR : Fin k → F := fun j => (sp.us j)⁻¹ * (sp.us j)⁻¹
    some { a, r, y, uL, uR, cInv := invC }

def stage4SolveC {F Proj : Type} [FieldModel F] {k : Nat}
    (decode : Stage4View Proj → Option (DecodedStage4 F k))
    (B : Nat) (v0 : Stage4View Proj) :
    OracleComp (unifSpec + InternalSeededRerunSpec Digest32 Proj) (Option (Stage4LinOut F k)) := do
  match decode v0 with
  | none => pure none
  | some sp0 =>
      let b_r := sp0.cSlot
      if !(b_r < v0.2.2.length && listStrictlyInc sp0.slotsThroughC) then pure none
      else
        match stage4SolveBase decode v0 with
        | none => pure none
        | some o0 =>
            let trial := stage4RerunAt (v0.2.2.take b_r) (stage4OkC decode b_r sp0.chainThroughC)
              (fun v' => pure (stage4SolveBase decode v'))
            match ← firstSuccessRun trial B with
            | none => pure none
            | some o1 =>
                if o0.cInv == o1.cInv then pure none
                else
                  let invD := (o1.cInv - o0.cInv)⁻¹
                  let l0 := o1.cInv * invD
                  let l1 := -(o0.cInv * invD)
                  pure (some (stage4LinComb2Out l0 o0 l1 o1))

def stage4SolveU {F Proj : Type} [FieldModel F] {k : Nat}
    (decode : Stage4View Proj → Option (DecodedStage4 F k))
    (B : Nat) : Nat → Stage4View Proj →
    OracleComp (unifSpec + InternalSeededRerunSpec Digest32 Proj) (Option (Stage4LinOut F k))
  | 0, v0 => stage4SolveC decode B v0
  | rem + 1, v0 => do
      if hlt : rem < k then
        let j : Fin k := ⟨k - 1 - rem, by omega⟩
        match decode v0 with
        | none => pure none
        | some sp0 =>
            let b_r := sp0.uSlots j
            if !(b_r < v0.2.2.length && listStrictlyInc (sp0.slotsThroughU j)) then pure none
            else
              match ← stage4SolveU decode B rem v0 with
              | none => pure none
              | some o0 =>
                  let trial := stage4RerunAt (v0.2.2.take b_r) (stage4OkU decode j b_r (sp0.chainThroughU j))
                    (stage4SolveU decode B rem)
                  match ← firstSuccessRun trial B with
                  | none => pure none
                  | some o1 =>
                      let x0 := o0.uL j; let y0 := o0.uR j
                      let x1 := o1.uL j; let y1 := o1.uR j
                      let det01 := x0 * y1 - x1 * y0
                      if det01 == 0 then pure none
                      else
                        match ← firstSuccessRun trial B with
                        | none => pure none
                        | some o2 =>
                            let x2 := o2.uL j; let y2 := o2.uR j
                            let det12 := x1 * y2 - x2 * y1
                            let det20 := x2 * y0 - x0 * y2
                            let det := det12 + det20 + det01
                            if det == 0 then pure none
                            else
                              let invDet := det⁻¹
                              pure (some (stage4LinComb3Out (det12 * invDet) o0 (det20 * invDet) o1 (det01 * invDet) o2))
      else pure none

def stage4SolveW {F Proj : Type} [FieldModel F] {k : Nat}
    (decode : Stage4View Proj → Option (DecodedStage4 F k))
    (B : Nat) (v0 : Stage4View Proj) :
    OracleComp (unifSpec + InternalSeededRerunSpec Digest32 Proj) (Option (Stage4Out F (2 ^ k))) := do
  match decode v0 with
  | none => pure none
  | some sp0 =>
      let b_r := sp0.wSlot
      if !(b_r < v0.2.2.length && sp0.rU.size == k && listStrictlyInc sp0.slotsThroughW) then pure none
      else
        match ← stage4SolveU decode B k v0 with
        | none => pure none
        | some o0 =>
            let vComb := sp0.wU + sp0.alpha * sp0.eU
            if o0.y == 0 && MLE.innerProd o0.a (EqPoly.evals sp0.rU) == vComb then
              pure (some (.single o0.a o0.r))
            else
              let trial := stage4RerunAt (v0.2.2.take b_r) (stage4OkW decode b_r)
                (stage4SolveU decode B k)
              match ← firstSuccessRun trial B with
              | none => pure none
              | some o1 =>
                  if (List.finRange (2 ^ k)).any (fun i => o0.a.getD i.val 0 != o1.a.getD i.val 0) ||
                      o0.r != o1.r || o0.y != o1.y then
                    pure (some (.dlr (stage4DiffDLR (2 ^ k) o0.a o0.r o0.y o1.a o1.r o1.y)))
                  else
                    pure none

def stage4SolveAlpha {F Proj : Type} [FieldModel F] {k : Nat}
    (decode : Stage4View Proj → Option (DecodedStage4 F k))
    (B : Nat) (v0 : Stage4View Proj) :
    OracleComp (unifSpec + InternalSeededRerunSpec Digest32 Proj) (Option (Stage4Out F (2 ^ k))) := do
  match decode v0 with
  | none => pure none
  | some sp0 =>
      let b_r := sp0.alphaSlot
      if !(b_r < v0.2.2.length && sp0.hasAlpha && listStrictlyInc sp0.slotsThroughAlpha) then pure none
      else
        match ← stage4SolveW decode B v0 with
        | none => pure none
        | some (.dlr d) => pure (some (.dlr d))
        | some (.splitWE _ _ _ _) => pure none
        | some (.single a0 r0) =>
            let trial := stage4RerunAt (v0.2.2.take b_r) (stage4OkAlpha decode b_r sp0.slotsThroughAlpha) fun v' => do
              match decode v' with
              | none => pure none
              | some sp' =>
                  match ← stage4SolveW decode B v' with
                  | none => pure none
                  | some out1 => pure (some (sp'.alpha, out1))
            match ← firstSuccessRun trial B with
            | none => pure none
            | some (_, .dlr d) => pure (some (.dlr d))
            | some (_, .splitWE _ _ _ _) => pure none
            | some (alpha1, .single a1 r1) =>
                if sp0.alpha == alpha1 then pure none
                else
                  let invDa := (alpha1 - sp0.alpha)⁻¹
                  let eVec := Array.ofFn (n := 2 ^ k) fun i => (a1.getD i.val 0 - a0.getD i.val 0) * invDa
                  let rE := (r1 - r0) * invDa
                  let wVec := Array.ofFn (n := 2 ^ k) fun i => a0.getD i.val 0 - sp0.alpha * eVec.getD i.val 0
                  let rW := r0 - sp0.alpha * rE
                  pure (some (.splitWE wVec rW eVec rE))

/-- Generic Spartan double-check wrapper: runs `stage4SolveAlpha`, and if `isSat` fails on the
extracted `.splitWE w1 rW1 e1 rE1`, performs one `firstSuccessRun` retry of `stage4SolveW` at
`rootSlot` (single `alpha2`, no `alpha` fork on the retry) to extract an unconditional Pedersen
collision DLR whenever `(a2, r2) ≠ (w1 + alpha2 • e1, rW1 + alpha2 * rE1)`. -/
def stage4DoubleCheck {F Proj : Type} [FieldModel F] {k : Nat}
    (decode : Stage4View Proj → Option (DecodedStage4 F k))
    (rootSlotOf : Stage4View Proj → Option Nat)
    (isSat : Stage4View Proj → Array F → F → Array F → F → Bool)
    (B : Nat) (v0 : Stage4View Proj) :
    OracleComp (unifSpec + InternalSeededRerunSpec Digest32 Proj) (Option (Stage4Out F (2 ^ k))) := do
  match ← stage4SolveAlpha decode B v0 with
  | none => pure none
  | some (.dlr d) => pure (some (.dlr d))
  | some (.single _ _) => pure none
  | some (.splitWE w1 rW1 e1 rE1) =>
      if isSat v0 w1 rW1 e1 rE1 then
        pure (some (.splitWE w1 rW1 e1 rE1))
      else
        match rootSlotOf v0 with
        | none => pure none
        | some b_root =>
            if !(b_root < v0.2.2.length) then pure none
            else
              let trial := stage4RerunAt (v0.2.2.take b_root) (stage4OkRoot rootSlotOf b_root) fun v' => do
                match decode v' with
                | none => pure none
                | some sp' =>
                    match ← stage4SolveW decode B v' with
                    | none => pure none
                    | some out2 => pure (some (sp'.alpha, out2))
              match ← firstSuccessRun trial B with
              | none => pure none
              | some (_, .dlr d) => pure (some (.dlr d))
              | some (_, .splitWE _ _ _ _) => pure none
              | some (alpha2, .single a2 r2) =>
                  let wComb := Array.ofFn (n := 2 ^ k) fun i => w1.getD i.val 0 + alpha2 * e1.getD i.val 0
                  let rComb := rW1 + alpha2 * rE1
                  if (List.finRange (2 ^ k)).any (fun i => a2.getD i.val 0 != wComb.getD i.val 0) || r2 != rComb then
                    pure (some (.dlr (stage4DiffDLR (2 ^ k) a2 r2 0 wComb rComb 0)))
                  else
                    pure none

/-! ### Section 3: Deterministic Algebraic Soundness of Stage-4 Combiners -/

def ValidStage4LinOut
    {F Comm Jac CK StdInst RelInst G : Type}
    [FieldModel F] [TranscriptField F] [AddCommGroup G]
    [C : LawfulCommitmentCurve F Comm Jac CK StdInst RelInst G]
    [Module F G]
    (ck : CK) (uIpa : Comm) {k : Nat} (hlen : 2 ^ k ≤ (C.ckGens ck).size)
    (comm rS : G) (L R : Fin k → G) (o : Stage4LinOut F k) : Prop :=
  o.a.size = 2 ^ k ∧
  openTripleEval ck uIpa (2 ^ k) hlen (o.a, o.r, o.y) =
    comm + o.cInv • rS + ∑ j : Fin k, (o.uL j • L j + o.uR j • R j)

lemma stage4DiffDLR_sound
    {F Comm Jac CK StdInst RelInst G : Type}
    [FieldModel F] [TranscriptField F] [AddCommGroup G]
    [C : LawfulCommitmentCurve F Comm Jac CK StdInst RelInst G]
    [Module F G]
    (ck : CK) (uIpa : Comm) (n : Nat) (hlen : n ≤ (C.ckGens ck).size)
    (a0 : Array F) (r0 y0 : F) (a1 : Array F) (r1 y1 : F) (target : G)
    (h0 : openTripleEval ck uIpa n hlen (a0, r0, y0) = target)
    (h1 : openTripleEval ck uIpa n hlen (a1, r1, y1) = target)
    (hne : ((List.finRange n).any (fun i => a0.getD i.val 0 != a1.getD i.val 0) ||
            r0 != r1 || y0 != y1) = true) :
    let d := stage4DiffDLR n a0 r0 y0 a1 r1 y1
    d ≠ 0 ∧ DiscreteLogRelation.representationEval (ipaBasis (F := F) (G := G) (C := C) ck uIpa n hlen) d = 0 := by
  intro d
  refine ⟨?_, ?_⟩
  · intro h0d
    simp only [Bool.or_eq_true, List.any_eq_true, bne_iff_ne, ne_eq] at hne
    rcases hne with (⟨i, _, hi⟩ | hr) | hy
    · have := congrFun h0d (.inl (some i)); exact hi (sub_eq_zero.mp this)
    · have := congrFun h0d (.inl none); exact hr (sub_eq_zero.mp this)
    · have := congrFun h0d (.inr ()); exact hy (sub_eq_zero.mp this)
  · rw [ipaBasis_representationEval_eq]
    dsimp only [d, stage4DiffDLR]
    simp_rw [sub_smul, Finset.sum_sub_distrib]
    have hdiff : openTripleEval ck uIpa n hlen (a0, r0, y0) - openTripleEval ck uIpa n hlen (a1, r1, y1) = 0 := by
      rw [h0, h1, sub_self]
    rw [← hdiff]
    dsimp only [openTripleEval]
    abel

lemma stage4LinComb2Arr_getD {F : Type} [FieldModel F] (n : Nat)
    (c0 : F) (a0 : Array F) (c1 : F) (a1 : Array F) (i : Fin n) :
    (stage4LinComb2Arr n c0 a0 c1 a1).getD i.val 0 =
      c0 * a0.getD i.val 0 + c1 * a1.getD i.val 0 := by
  simp [stage4LinComb2Arr, Array.getD, i.isLt]

lemma stage4LinComb3Arr_getD {F : Type} [FieldModel F] (n : Nat)
    (c0 : F) (a0 : Array F) (c1 : F) (a1 : Array F) (c2 : F) (a2 : Array F) (i : Fin n) :
    (stage4LinComb3Arr n c0 a0 c1 a1 c2 a2).getD i.val 0 =
      c0 * a0.getD i.val 0 + c1 * a1.getD i.val 0 + c2 * a2.getD i.val 0 := by
  simp [stage4LinComb3Arr, Array.getD, i.isLt]

lemma stage4LinComb2Out_sound
    {F Comm Jac CK StdInst RelInst G : Type}
    [FieldModel F] [TranscriptField F] [AddCommGroup G]
    [C : LawfulCommitmentCurve F Comm Jac CK StdInst RelInst G]
    [Module F G]
    (ck : CK) (uIpa : Comm) {k : Nat} (hlen : 2 ^ k ≤ (C.ckGens ck).size)
    (comm rS : G) (L R : Fin k → G)
    (c0 c1 : F) (hsum : c0 + c1 = 1) (o0 o1 : Stage4LinOut F k)
    (h0 : ValidStage4LinOut ck uIpa hlen comm rS L R o0)
    (h1 : ValidStage4LinOut ck uIpa hlen comm rS L R o1) :
    ValidStage4LinOut ck uIpa hlen comm rS L R (stage4LinComb2Out c0 o0 c1 o1) := by
  refine ⟨by simp [stage4LinComb2Out, stage4LinComb2Arr], ?_⟩
  have hlin : openTripleEval ck uIpa (2 ^ k) hlen
        ((stage4LinComb2Out c0 o0 c1 o1).a, (stage4LinComb2Out c0 o0 c1 o1).r, (stage4LinComb2Out c0 o0 c1 o1).y) =
      c0 • openTripleEval ck uIpa (2 ^ k) hlen (o0.a, o0.r, o0.y) +
      c1 • openTripleEval ck uIpa (2 ^ k) hlen (o1.a, o1.r, o1.y) := by
    dsimp only [openTripleEval, stage4LinComb2Out]
    simp_rw [stage4LinComb2Arr_getD, add_smul, mul_smul, Finset.sum_add_distrib, ← Finset.smul_sum, smul_add]
    abel
  rw [hlin, h0.2, h1.2]
  simp only [stage4LinComb2Out, smul_add, Finset.smul_sum, add_smul, mul_smul]
  have hcomm : c0 • comm + c1 • comm = comm := by rw [← add_smul, hsum, one_smul]
  have hLR : (∑ j : Fin k, (c0 • o0.uL j • L j + c0 • o0.uR j • R j + (c1 • o1.uL j • L j + c1 • o1.uR j • R j))) =
      ∑ j : Fin k, (c0 • o0.uL j • L j + c1 • o1.uL j • L j + (c0 • o0.uR j • R j + c1 • o1.uR j • R j)) :=
    Finset.sum_congr rfl fun j _ => by abel
  have hsumAdd :
      (∑ j : Fin k, (c0 • o0.uL j • L j + c0 • o0.uR j • R j)) +
      (∑ j : Fin k, (c1 • o1.uL j • L j + c1 • o1.uR j • R j)) =
      ∑ j : Fin k, (c0 • o0.uL j • L j + c0 • o0.uR j • R j + (c1 • o1.uL j • L j + c1 • o1.uR j • R j)) :=
    (Finset.sum_add_distrib).symm
  calc c0 • comm + c0 • o0.cInv • rS + ∑ j : Fin k, (c0 • o0.uL j • L j + c0 • o0.uR j • R j) +
        (c1 • comm + c1 • o1.cInv • rS + ∑ j : Fin k, (c1 • o1.uL j • L j + c1 • o1.uR j • R j))
      = (c0 • comm + c1 • comm) + (c0 • o0.cInv • rS + c1 • o1.cInv • rS) +
        ((∑ j : Fin k, (c0 • o0.uL j • L j + c0 • o0.uR j • R j)) +
         (∑ j : Fin k, (c1 • o1.uL j • L j + c1 • o1.uR j • R j))) := by abel
    _ = comm + (c0 • o0.cInv • rS + c1 • o1.cInv • rS) +
        ∑ j : Fin k, (c0 • o0.uL j • L j + c1 • o1.uL j • L j + (c0 • o0.uR j • R j + c1 • o1.uR j • R j)) := by
        rw [hcomm, hsumAdd, hLR]

lemma stage4LinComb3Out_sound
    {F Comm Jac CK StdInst RelInst G : Type}
    [FieldModel F] [TranscriptField F] [AddCommGroup G]
    [C : LawfulCommitmentCurve F Comm Jac CK StdInst RelInst G]
    [Module F G]
    (ck : CK) (uIpa : Comm) {k : Nat} (hlen : 2 ^ k ≤ (C.ckGens ck).size)
    (comm rS : G) (L R : Fin k → G)
    (c0 c1 c2 : F) (hsum : c0 + c1 + c2 = 1) (o0 o1 o2 : Stage4LinOut F k)
    (h0 : ValidStage4LinOut ck uIpa hlen comm rS L R o0)
    (h1 : ValidStage4LinOut ck uIpa hlen comm rS L R o1)
    (h2 : ValidStage4LinOut ck uIpa hlen comm rS L R o2) :
    ValidStage4LinOut ck uIpa hlen comm rS L R (stage4LinComb3Out c0 o0 c1 o1 c2 o2) := by
  refine ⟨by simp [stage4LinComb3Out, stage4LinComb3Arr], ?_⟩
  have hlin : openTripleEval ck uIpa (2 ^ k) hlen
        ((stage4LinComb3Out c0 o0 c1 o1 c2 o2).a, (stage4LinComb3Out c0 o0 c1 o1 c2 o2).r,
         (stage4LinComb3Out c0 o0 c1 o1 c2 o2).y) =
      c0 • openTripleEval ck uIpa (2 ^ k) hlen (o0.a, o0.r, o0.y) +
      c1 • openTripleEval ck uIpa (2 ^ k) hlen (o1.a, o1.r, o1.y) +
      c2 • openTripleEval ck uIpa (2 ^ k) hlen (o2.a, o2.r, o2.y) := by
    dsimp only [openTripleEval, stage4LinComb3Out]
    simp_rw [stage4LinComb3Arr_getD, add_smul, mul_smul, Finset.sum_add_distrib, ← Finset.smul_sum, smul_add]
    abel
  rw [hlin, h0.2, h1.2, h2.2]
  simp only [stage4LinComb3Out, smul_add, Finset.smul_sum, add_smul, mul_smul]
  have hcomm : c0 • comm + c1 • comm + c2 • comm = comm := by
    rw [← add_smul, ← add_smul, hsum, one_smul]
  have hLR : (∑ j : Fin k, (c0 • o0.uL j • L j + c0 • o0.uR j • R j +
        (c1 • o1.uL j • L j + c1 • o1.uR j • R j) + (c2 • o2.uL j • L j + c2 • o2.uR j • R j))) =
      ∑ j : Fin k, (c0 • o0.uL j • L j + c1 • o1.uL j • L j + c2 • o2.uL j • L j +
        (c0 • o0.uR j • R j + c1 • o1.uR j • R j + c2 • o2.uR j • R j)) :=
    Finset.sum_congr rfl fun j _ => by abel
  have hsumAdd3 :
      (∑ j : Fin k, (c0 • o0.uL j • L j + c0 • o0.uR j • R j)) +
      (∑ j : Fin k, (c1 • o1.uL j • L j + c1 • o1.uR j • R j)) +
      (∑ j : Fin k, (c2 • o2.uL j • L j + c2 • o2.uR j • R j)) =
      ∑ j : Fin k, (c0 • o0.uL j • L j + c0 • o0.uR j • R j +
        (c1 • o1.uL j • L j + c1 • o1.uR j • R j) + (c2 • o2.uL j • L j + c2 • o2.uR j • R j)) := by
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  calc c0 • comm + c0 • o0.cInv • rS + ∑ j : Fin k, (c0 • o0.uL j • L j + c0 • o0.uR j • R j) +
        (c1 • comm + c1 • o1.cInv • rS + ∑ j : Fin k, (c1 • o1.uL j • L j + c1 • o1.uR j • R j)) +
        (c2 • comm + c2 • o2.cInv • rS + ∑ j : Fin k, (c2 • o2.uL j • L j + c2 • o2.uR j • R j))
      = (c0 • comm + c1 • comm + c2 • comm) +
        (c0 • o0.cInv • rS + c1 • o1.cInv • rS + c2 • o2.cInv • rS) +
        ((∑ j : Fin k, (c0 • o0.uL j • L j + c0 • o0.uR j • R j)) +
         (∑ j : Fin k, (c1 • o1.uL j • L j + c1 • o1.uR j • R j)) +
         (∑ j : Fin k, (c2 • o2.uL j • L j + c2 • o2.uR j • R j))) := by abel
    _ = comm + (c0 • o0.cInv • rS + c1 • o1.cInv • rS + c2 • o2.cInv • rS) +
        ∑ j : Fin k, (c0 • o0.uL j • L j + c1 • o1.uL j • L j + c2 • o2.uL j • L j +
          (c0 • o0.uR j • R j + c1 • o1.uR j • R j + c2 • o2.uR j • R j)) := by
        rw [hcomm, hsumAdd3, hLR]

/-- Base-level soundness: when `ipaAcceptsAtChallenges_group_eq` holds on a run, `stage4SolveBase`
produces a `ValidStage4LinOut` with `o.cInv = c⁻¹`, `o.uL j = (us j)^2`, `o.uR j = (us j)⁻²`. -/
lemma stage4SolveBase_sound
    {F Comm Jac CK StdInst RelInst G : Type}
    [FieldModel F] [TranscriptField F] [AddCommGroup G]
    [C : LawfulCommitmentCurve F Comm Jac CK StdInst RelInst G]
    [Module F G]
    (ck : CK) (uIpa : Comm) {k : Nat} (hlen : 2 ^ k ≤ (C.ckGens ck).size)
    (comm rS : G) (L R : Fin k → G)
    (sp : DecodedStage4 F k) (hc0 : sp.c ≠ 0) (hrU : sp.rU.size = k)
    (heq : let usArr := Array.ofFn sp.us
           let rawA := foldGenScalars sp.z1 usArr (batchInvert usArr)
           sp.c • comm + sp.c • (∑ j : Fin k, ((sp.us j * sp.us j) • L j + ((sp.us j)⁻¹ * (sp.us j)⁻¹) • R j)) + rS =
           (∑ i : Fin (2 ^ k), (rawA.getD i.val 0) • C.toG ((C.ckGens ck)[i.val]'(lt_of_lt_of_le i.isLt hlen))) +
             sp.z2 • C.toG (C.ckH ck) +
             ((MLE.innerProd rawA (EqPoly.evals sp.rU) - sp.c * (sp.wU + sp.alpha * sp.eU)) * sp.w) • C.toG uIpa) :
    let invC := sp.c⁻¹
    let usArr := Array.ofFn sp.us
    let rawA := foldGenScalars sp.z1 usArr (batchInvert usArr)
    let a := Array.ofFn (n := 2 ^ k) fun i => rawA.getD i.val 0 * invC
    let r := sp.z2 * invC
    let y := (MLE.innerProd a (EqPoly.evals sp.rU) - (sp.wU + sp.alpha * sp.eU)) * sp.w
    let o : Stage4LinOut F k := { a, r, y, uL := fun j => sp.us j * sp.us j, uR := fun j => (sp.us j)⁻¹ * (sp.us j)⁻¹, cInv := invC }
    ValidStage4LinOut ck uIpa hlen comm rS L R o := by
  intro invC usArr rawA a r y o
  refine ⟨by simp [o, a], ?_⟩
  have heqR_sz : (EqPoly.evals sp.rU).size = 2 ^ k := by rw [EqPoly.evals_size, hrU]
  have hip : MLE.innerProd a (EqPoly.evals sp.rU) = invC * MLE.innerProd rawA (EqPoly.evals sp.rU) := by
    have h1 : a = vecLinComb (2 ^ k) (fun _ : Fin 1 => invC) (fun _ => rawA) := by
      apply Array.ext
      · simp [a, vecLinComb]
      · intro i hi1 hi2
        simp [a, vecLinComb, mul_comm]
    rw [h1]
    have hraw_sz : rawA.size = 2 ^ k := by
      dsimp only [rawA, usArr]
      rw [foldGenScalars_size, batchInvert_size, Array.size_ofFn, min_self]
    have hlin := openTripleLinComb_innerProd (2 ^ k) (fun _ : Fin 1 => invC) (fun _ => rawA)
      (EqPoly.evals sp.rU) (fun _ => hraw_sz) heqR_sz
    simpa [Fin.sum_univ_one] using hlin
  have hy_eq : y = invC * ((MLE.innerProd rawA (EqPoly.evals sp.rU) - sp.c * (sp.wU + sp.alpha * sp.eU)) * sp.w) := by
    dsimp only [y]
    rw [hip]
    have hinv : invC * sp.c = 1 := inv_mul_cancel₀ hc0
    calc (invC * MLE.innerProd rawA (EqPoly.evals sp.rU) - (sp.wU + sp.alpha * sp.eU)) * sp.w
        = (invC * MLE.innerProd rawA (EqPoly.evals sp.rU) - (invC * sp.c) * (sp.wU + sp.alpha * sp.eU)) * sp.w := by
          rw [hinv, one_mul]
      _ = invC * ((MLE.innerProd rawA (EqPoly.evals sp.rU) - sp.c * (sp.wU + sp.alpha * sp.eU)) * sp.w) := by ring
  have hlhs : openTripleEval ck uIpa (2 ^ k) hlen (o.a, o.r, o.y) =
      invC • ((∑ i : Fin (2 ^ k), (rawA.getD i.val 0) • C.toG ((C.ckGens ck)[i.val]'(lt_of_lt_of_le i.isLt hlen))) +
        sp.z2 • C.toG (C.ckH ck) +
        ((MLE.innerProd rawA (EqPoly.evals sp.rU) - sp.c * (sp.wU + sp.alpha * sp.eU)) * sp.w) • C.toG uIpa) := by
    dsimp only [openTripleEval, o]
    rw [hy_eq]
    have ha_get : ∀ i : Fin (2 ^ k), a.getD i.val 0 = invC * rawA.getD i.val 0 := fun i => by
      simp [a, Array.getD, i.isLt, mul_comm]
    simp_rw [ha_get, smul_add, Finset.smul_sum, mul_smul]
    congr 1; congr 1
    dsimp only [r]; rw [mul_comm, mul_smul]
  rw [hlhs, ← heq, smul_add, smul_add, smul_smul, smul_smul, inv_mul_cancel₀ hc0, one_smul, one_smul]
  dsimp only [o]
  abel

/-! ### Section 3B: `listStrictlyInc` Helpers & Stage-4 Combiner Soundness -/

lemma listStrictlyInc_append_left : ∀ (l1 l2 : List Nat),
    listStrictlyInc (l1 ++ l2) = true → listStrictlyInc l1 = true
  | [], _, _ => rfl
  | [_], _, _ => rfl
  | a :: b :: rest, l2, h => by
      simp only [List.cons_append, listStrictlyInc, Bool.and_eq_true, decide_eq_true_eq] at h ⊢
      exact ⟨h.1, listStrictlyInc_append_left (b :: rest) l2 h.2⟩

lemma listStrictlyInc_getElem_lt : ∀ (l : List Nat), listStrictlyInc l = true →
    ∀ {i j : Nat} (hi : i < l.length) (hj : j < l.length), i < j → l[i]'hi < l[j]'hj
  | [], _, _, _, hi, _, _ => absurd hi (Nat.not_lt_zero _)
  | [_], _, _, _, hi, hj, hij => by simp only [List.length_cons, List.length_nil] at hi hj; omega
  | a :: b :: rest, h, i, j, hi, hj, hij => by
      simp only [listStrictlyInc, Bool.and_eq_true, decide_eq_true_eq] at h
      simp only [List.length_cons] at hi hj
      cases i with
      | zero =>
          cases j with
          | zero => omega
          | succ j' =>
              cases j' with
              | zero => exact h.1
              | succ j'' =>
                  have hrec := listStrictlyInc_getElem_lt (b :: rest) h.2 (i := 0) (j := j'' + 1)
                    (by simp) (by simp only [List.length_cons]; omega) (by omega)
                  exact lt_trans h.1 hrec
      | succ i' =>
          cases j with
          | zero => omega
          | succ j' =>
              exact listStrictlyInc_getElem_lt (b :: rest) h.2
                (by simp only [List.length_cons]; omega) (by simp only [List.length_cons]; omega) (by omega)

lemma listStrictlyInc_le_last (l : List Nat) (h : listStrictlyInc l = true)
    (hne : l ≠ []) (i : Nat) (hi : i < l.length) :
    l[i]'hi ≤ l.getLast hne := by
  rw [List.getLast_eq_getElem]
  by_cases hEq : i = l.length - 1
  · subst hEq; exact le_rfl
  · exact Nat.le_of_lt (listStrictlyInc_getElem_lt l h hi (by omega) (by omega))

lemma listStrictlyInc_of_lt : ∀ (l : List Nat),
    (∀ (i : Nat) (h : i + 1 < l.length), l[i]'(by omega) < l[i + 1]'h) →
    listStrictlyInc l = true
  | [], _ => rfl
  | [_], _ => rfl
  | a :: b :: rest, h => by
      simp only [listStrictlyInc, Bool.and_eq_true, decide_eq_true_eq]
      refine ⟨h 0 (by simp), listStrictlyInc_of_lt (b :: rest) fun i hi => ?_⟩
      have hi' : (i + 1) + 1 < (a :: b :: rest).length := by simp only [List.length_cons] at hi ⊢; omega
      simpa only [List.getElem_cons_succ] using h (i + 1) hi'

lemma stage4SolveC_comb_sound
    {F Comm Jac CK StdInst RelInst G : Type}
    [FieldModel F] [TranscriptField F] [AddCommGroup G]
    [C : LawfulCommitmentCurve F Comm Jac CK StdInst RelInst G]
    [Module F G]
    (ck : CK) (uIpa : Comm) {k : Nat} (hlen : 2 ^ k ≤ (C.ckGens ck).size)
    (comm rS : G) (L R : Fin k → G)
    (o0 o1 : Stage4LinOut F k)
    (h0 : ValidStage4LinOut ck uIpa hlen comm rS L R o0)
    (h1 : ValidStage4LinOut ck uIpa hlen comm rS L R o1)
    (hne : o0.cInv ≠ o1.cInv) :
    let invD := (o1.cInv - o0.cInv)⁻¹
    let o := stage4LinComb2Out (o1.cInv * invD) o0 (-(o0.cInv * invD)) o1
    ValidStage4LinOut ck uIpa hlen comm rS L R o ∧ o.cInv = 0 := by
  intro invD o
  have hdiff : o1.cInv - o0.cInv ≠ 0 := sub_ne_zero.mpr hne.symm
  have hsum : o1.cInv * invD + -(o0.cInv * invD) = 1 := by
    dsimp only [invD]
    calc o1.cInv * (o1.cInv - o0.cInv)⁻¹ + -(o0.cInv * (o1.cInv - o0.cInv)⁻¹)
        = (o1.cInv - o0.cInv) * (o1.cInv - o0.cInv)⁻¹ := by ring
      _ = 1 := mul_inv_cancel₀ hdiff
  refine ⟨stage4LinComb2Out_sound ck uIpa hlen comm rS L R _ _ hsum o0 o1 h0 h1, ?_⟩
  dsimp only [o, stage4LinComb2Out]; ring

lemma stage4SolveU_comb_sound
    {F Comm Jac CK StdInst RelInst G : Type}
    [FieldModel F] [TranscriptField F] [AddCommGroup G]
    [C : LawfulCommitmentCurve F Comm Jac CK StdInst RelInst G]
    [Module F G]
    (ck : CK) (uIpa : Comm) {k : Nat} (hlen : 2 ^ k ≤ (C.ckGens ck).size)
    (comm rS : G) (L R : Fin k → G)
    (j : Fin k) (o0 o1 o2 : Stage4LinOut F k)
    (h0 : ValidStage4LinOut ck uIpa hlen comm rS L R o0)
    (h1 : ValidStage4LinOut ck uIpa hlen comm rS L R o1)
    (h2 : ValidStage4LinOut ck uIpa hlen comm rS L R o2)
    (hc0 : o0.cInv = 0) (hc1 : o1.cInv = 0) (hc2 : o2.cInv = 0)
    (hgt0 : ∀ r : Fin k, j < r → o0.uL r = 0 ∧ o0.uR r = 0)
    (hgt1 : ∀ r : Fin k, j < r → o1.uL r = 0 ∧ o1.uR r = 0)
    (hgt2 : ∀ r : Fin k, j < r → o2.uL r = 0 ∧ o2.uR r = 0)
    (hdet :
      let det01 := o0.uL j * o1.uR j - o1.uL j * o0.uR j
      let det12 := o1.uL j * o2.uR j - o2.uL j * o1.uR j
      let det20 := o2.uL j * o0.uR j - o0.uL j * o2.uR j
      det12 + det20 + det01 ≠ 0) :
    let det01 := o0.uL j * o1.uR j - o1.uL j * o0.uR j
    let det12 := o1.uL j * o2.uR j - o2.uL j * o1.uR j
    let det20 := o2.uL j * o0.uR j - o0.uL j * o2.uR j
    let invDet := (det12 + det20 + det01)⁻¹
    let o := stage4LinComb3Out (det12 * invDet) o0 (det20 * invDet) o1 (det01 * invDet) o2
    ValidStage4LinOut ck uIpa hlen comm rS L R o ∧
      o.cInv = 0 ∧ (∀ r : Fin k, j ≤ r → o.uL r = 0 ∧ o.uR r = 0) := by
  intro det01 det12 det20 invDet o
  have hsum : det12 * invDet + det20 * invDet + det01 * invDet = 1 := by
    dsimp only [invDet]
    calc det12 * (det12 + det20 + det01)⁻¹ + det20 * (det12 + det20 + det01)⁻¹ +
          det01 * (det12 + det20 + det01)⁻¹
        = (det12 + det20 + det01) * (det12 + det20 + det01)⁻¹ := by ring
      _ = 1 := mul_inv_cancel₀ hdet
  refine ⟨stage4LinComb3Out_sound ck uIpa hlen comm rS L R _ _ _ hsum o0 o1 o2 h0 h1 h2, ?_, ?_⟩
  · dsimp only [o, stage4LinComb3Out]; rw [hc0, hc1, hc2]; ring
  · intro r hr
    by_cases hEq : r = j
    · subst hEq
      dsimp only [o, stage4LinComb3Out, det01, det12, det20]
      constructor <;> ring
    · have hgt : j < r := lt_of_le_of_ne hr (Ne.symm hEq)
      dsimp only [o, stage4LinComb3Out]
      rw [(hgt0 r hgt).1, (hgt1 r hgt).1, (hgt2 r hgt).1,
        (hgt0 r hgt).2, (hgt1 r hgt).2, (hgt2 r hgt).2]
      constructor <;> ring

lemma validStage4LinOut_zero_eq_comm
    {F Comm Jac CK StdInst RelInst G : Type}
    [FieldModel F] [TranscriptField F] [AddCommGroup G]
    [C : LawfulCommitmentCurve F Comm Jac CK StdInst RelInst G]
    [Module F G]
    (ck : CK) (uIpa : Comm) {k : Nat} (hlen : 2 ^ k ≤ (C.ckGens ck).size)
    (comm rS : G) (L R : Fin k → G) (o : Stage4LinOut F k)
    (hV : ValidStage4LinOut ck uIpa hlen comm rS L R o)
    (hc : o.cInv = 0) (hu : ∀ j : Fin k, o.uL j = 0 ∧ o.uR j = 0) :
    openTripleEval ck uIpa (2 ^ k) hlen (o.a, o.r, o.y) = comm := by
  rw [hV.2, hc, zero_smul, add_zero]
  have hz : ∑ j : Fin k, (o.uL j • L j + o.uR j • R j) = 0 :=
    Finset.sum_eq_zero fun j _ => by rw [(hu j).1, (hu j).2, zero_smul, zero_smul, add_zero]
  rw [hz, add_zero]

lemma stage4SolveAlpha_splitWE_sound
    {F Comm Jac CK StdInst RelInst G : Type}
    [FieldModel F] [TranscriptField F] [AddCommGroup G]
    [C : LawfulCommitmentCurve F Comm Jac CK StdInst RelInst G]
    {ck : CK} (hKey : LawfulCommitmentKey (C := C) ck)
    (uIpa : Comm) {k : Nat} (hlen : 2 ^ k ≤ (C.ckGens ck).size)
    (commW commE : G) (rU : Array F) (hrU : rU.size = k) (wU eU : F)
    (alpha0 alpha1 : F) (hne : alpha0 ≠ alpha1)
    (a0 a1 : Array F) (r0 r1 : F)
    (ha0_sz : a0.size = 2 ^ k) (ha1_sz : a1.size = 2 ^ k)
    (hopen0 : letI : Module F G := FieldModel.moduleOfOrderDvd hKey.order_dvd
              openTripleEval ck uIpa (2 ^ k) hlen (a0, r0, 0) = commW + alpha0 • commE)
    (hopen1 : letI : Module F G := FieldModel.moduleOfOrderDvd hKey.order_dvd
              openTripleEval ck uIpa (2 ^ k) hlen (a1, r1, 0) = commW + alpha1 • commE)
    (hip0 : MLE.innerProd a0 (EqPoly.evals rU) = wU + alpha0 * eU)
    (hip1 : MLE.innerProd a1 (EqPoly.evals rU) = wU + alpha1 * eU) :
    letI : Module F G := FieldModel.moduleOfOrderDvd hKey.order_dvd
    let invDa := (alpha1 - alpha0)⁻¹
    let eVec := Array.ofFn (n := 2 ^ k) fun i => (a1.getD i.val 0 - a0.getD i.val 0) * invDa
    let rE := (r1 - r0) * invDa
    let wVec := Array.ofFn (n := 2 ^ k) fun i => a0.getD i.val 0 - alpha0 * eVec.getD i.val 0
    let rW := r0 - alpha0 * rE
    wVec.size = 2 ^ k ∧ eVec.size = 2 ^ k ∧
    openTripleEval ck uIpa (2 ^ k) hlen (wVec, rW, 0) = commW ∧
    openTripleEval ck uIpa (2 ^ k) hlen (eVec, rE, 0) = commE ∧
    MLE.innerProd wVec (EqPoly.evals rU) = wU ∧
    MLE.innerProd eVec (EqPoly.evals rU) = eU := by
  let : Module F G := FieldModel.moduleOfOrderDvd hKey.order_dvd
  intro invDa eVec rE wVec rW
  have hdiff : alpha1 - alpha0 ≠ 0 := sub_ne_zero.mpr hne.symm
  have hmul : invDa * (alpha1 - alpha0) = 1 := inv_mul_cancel₀ hdiff
  have heqR_sz : (EqPoly.evals rU).size = 2 ^ k := by rw [EqPoly.evals_size, hrU]
  have heVec_get : ∀ i : Fin (2 ^ k), eVec.getD i.val 0 = invDa * a1.getD i.val 0 + (-invDa) * a0.getD i.val 0 :=
    fun i => by
      dsimp only [eVec]
      rw [ArrayLemmas.array_getD_eq_getElem _ i.val 0 (by simp [i.isLt]), Array.getElem_ofFn]
      ring
  have hwVec_get : ∀ i : Fin (2 ^ k),
      wVec.getD i.val 0 = (1 : F) * a0.getD i.val 0 + (-alpha0) * eVec.getD i.val 0 :=
    fun i => by
      dsimp only [wVec]
      rw [ArrayLemmas.array_getD_eq_getElem _ i.val 0 (by simp [i.isLt]), Array.getElem_ofFn]
      ring
  have hopenE : openTripleEval ck uIpa (2 ^ k) hlen (eVec, rE, 0) = commE := by
    have hlin : openTripleEval ck uIpa (2 ^ k) hlen (eVec, rE, 0) =
        invDa • openTripleEval ck uIpa (2 ^ k) hlen (a1, r1, 0) +
        (-invDa) • openTripleEval ck uIpa (2 ^ k) hlen (a0, r0, 0) := by
      dsimp only [openTripleEval]
      simp_rw [heVec_get, add_smul, mul_smul, Finset.sum_add_distrib, ← Finset.smul_sum, smul_add, zero_smul, smul_zero, add_zero]
      have hrE_eq : rE • C.toG (C.ckH ck) = invDa • r1 • C.toG (C.ckH ck) + (-invDa) • r0 • C.toG (C.ckH ck) := by
        dsimp only [rE]; rw [← mul_smul, ← mul_smul, ← add_smul]; congr 1; ring
      rw [hrE_eq]; abel
    rw [hlin, hopen1, hopen0, smul_add, smul_add, neg_smul, neg_smul, smul_smul, smul_smul]
    have hcoeff : invDa * alpha1 - invDa * alpha0 = 1 := by
      calc invDa * alpha1 - invDa * alpha0 = invDa * (alpha1 - alpha0) := by ring
        _ = 1 := hmul
    calc invDa • commW + (invDa * alpha1) • commE + (-(invDa • commW) + -((invDa * alpha0) • commE))
        = (invDa * alpha1 - invDa * alpha0) • commE := by rw [sub_smul]; abel
      _ = commE := by rw [hcoeff, one_smul]
  have hopenW : openTripleEval ck uIpa (2 ^ k) hlen (wVec, rW, 0) = commW := by
    have hlin : openTripleEval ck uIpa (2 ^ k) hlen (wVec, rW, 0) =
        openTripleEval ck uIpa (2 ^ k) hlen (a0, r0, 0) +
        (-alpha0) • openTripleEval ck uIpa (2 ^ k) hlen (eVec, rE, 0) := by
      dsimp only [openTripleEval]
      simp_rw [hwVec_get, add_smul, one_mul, mul_smul, Finset.sum_add_distrib, ← Finset.smul_sum, smul_add, zero_smul, smul_zero, add_zero]
      have hrW_eq : rW • C.toG (C.ckH ck) = r0 • C.toG (C.ckH ck) + (-alpha0) • rE • C.toG (C.ckH ck) := by
        dsimp only [rW]; rw [← mul_smul, ← add_smul]; congr 1; ring
      rw [hrW_eq]; abel
    rw [hlin, hopen0, hopenE, neg_smul]; abel
  have hipE : MLE.innerProd eVec (EqPoly.evals rU) = eU := by
    have heVec_lc : eVec = vecLinComb (2 ^ k) (fun t : Fin 2 => if t.val = 0 then invDa else -invDa)
        (fun t => if t.val = 0 then a1 else a0) := by
      apply Array.ext
      · simp [eVec, vecLinComb]
      · intro i hi1 hi2
        simp only [eVec, vecLinComb, Array.getElem_ofFn, Fin.sum_univ_two, Fin.val_zero, ↓reduceIte,
          Fin.val_one, Nat.one_ne_zero]
        ring
    rw [heVec_lc, openTripleLinComb_innerProd (2 ^ k) _ _ (EqPoly.evals rU)
      (fun t => by fin_cases t <;> first | exact ha1_sz | exact ha0_sz) heqR_sz]
    simp only [Fin.sum_univ_two, Fin.val_zero, ↓reduceIte, Fin.val_one, Nat.one_ne_zero, hip1, hip0]
    calc invDa * (wU + alpha1 * eU) + -invDa * (wU + alpha0 * eU)
        = (invDa * (alpha1 - alpha0)) * eU := by ring
      _ = eU := by rw [hmul, one_mul]
  have hipW : MLE.innerProd wVec (EqPoly.evals rU) = wU := by
    have hwVec_lc : wVec = vecLinComb (2 ^ k) (fun t : Fin 2 => if t.val = 0 then 1 else -alpha0)
        (fun t => if t.val = 0 then a0 else eVec) := by
      apply Array.ext
      · simp [wVec, vecLinComb]
      · intro i hi1 hi2
        simp only [wVec, vecLinComb, Array.getElem_ofFn, Fin.sum_univ_two, Fin.val_zero, ↓reduceIte,
          Fin.val_one, Nat.one_ne_zero, one_mul]
        ring
    rw [hwVec_lc, openTripleLinComb_innerProd (2 ^ k) _ _ (EqPoly.evals rU)
      (fun t => by fin_cases t <;> first | exact ha0_sz | simp [eVec]) heqR_sz]
    simp only [Fin.sum_univ_two, Fin.val_zero, ↓reduceIte, Fin.val_one, Nat.one_ne_zero, hip0, hipE]
    ring
  exact ⟨by simp [wVec], by simp [eVec], hopenW, hopenE, hipW, hipE⟩

lemma openTripleEval_zero_eq_commitBlinded
    {F Comm Jac CK StdInst RelInst G : Type}
    [FieldModel F] [TranscriptField F] [AddCommGroup G]
    [C : LawfulCommitmentCurve F Comm Jac CK StdInst RelInst G]
    {ck : CK} (hKey : LawfulCommitmentKey (C := C) ck)
    (uIpa : Comm) {n : Nat} (hlen : n ≤ (C.ckGens ck).size)
    (v : Array F) (hv : v.size = n) (r : F) :
    letI : Module F G := FieldModel.moduleOfOrderDvd hKey.order_dvd
    openTripleEval ck uIpa n hlen (v, r, 0) = C.toG (C.commitBlindedAffine ck v r) := by
  let : Module F G := FieldModel.moduleOfOrderDvd hKey.order_dvd
  dsimp only [openTripleEval]
  rw [zero_smul, add_zero, CommitmentModel.commitBlindedAffine_toG_fin hKey v hv r hlen]
  have hsmul : ∀ (a : F) (x : G), (FieldModel.toNat a) • x = a • x := fun a x =>
    (FieldModel.moduleOfOrderDvd_smul hKey.order_dvd a x).symm
  rw [← hsmul]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [ArrayLemmas.array_getD_eq_getElem v i.val 0 (hv.symm ▸ i.isLt), ← hsmul]

/-! ### Section 4: Generic Pure-Tape Engine, `ack_firstSuccess_*`, & Martingale Bound -/

/-- Group-erased view extracted from a pure-tape `detEval` run of `progDet`. -/
def runView {Full Proj : Type}
    (progDet : OracleComp Sha256ROSpec (Option (Full × Proj × List ByteArray)))
    (ω : List Digest32) : Option (Stage4View Proj) :=
  let (mapped, ans) := evalDetPure (fun _ d => d) default progDet ω
  mapped.map fun (_, proj, slots) => (proj, slots, ans)

lemma runView_ans_take_eq {Full Proj : Type}
    (progDet : OracleComp Sha256ROSpec (Option (Full × Proj × List ByteArray)))
    {N_max : Nat} (hQG : OracleComp.IsTotalQueryBound progDet N_max)
    {ω : List Digest32} (hLen : ω.length = N_max)
    {v : Stage4View Proj} (hRun : runView progDet ω = some v) :
    v.2.2.length ≤ N_max ∧ ∀ m ≤ v.2.2.length, v.2.2.take m = ω.take m := by
  dsimp only [runView, evalDetPure] at hRun
  have hinv := detEval_invariants (fun _ d => d) default ω progDet N_max hQG ∅ (fun _ => none) #[]
    (by simp [hLen]) rfl (fun _ _ h => by cases h)
  cases hOut : (detEval (fun _ d => d) default ω progDet ∅ (fun _ => none) #[]).1 with
  | none => simp [hOut] at hRun
  | some triple =>
      simp only [hOut, Option.map_some, Option.some.injEq] at hRun
      subst hRun
      have hToList : (detEval (fun _ d => d) default ω progDet ∅ (fun _ => none) #[]).2.2.2.toList =
          ω.take (detEval (fun _ d => d) default ω progDet ∅ (fun _ => none) #[]).2.2.2.size :=
        hinv.2.2.1
      refine ⟨by simpa using hinv.2.1, fun m hm => ?_⟩
      rw [hToList, List.take_take, Nat.min_eq_left]
      simpa using hm

/-- Pure `ProbComp` trial-retry loop matching `firstSuccessRun`. -/
def attemptRun {α : Type} (trial : ProbComp (Option α × Nat)) : Nat → ProbComp (Option α × Nat)
  | 0 => pure (none, 0)
  | B + 1 => do
      let (opt, c1) ← trial
      match opt with
      | some a => pure (some a, c1)
      | none =>
          let (opt2, c2) ← attemptRun trial B
          pure (opt2, c1 + c2)

lemma mul_geom_sum_one_sub_le_one {p : ℝ≥0∞} (hp : p ≤ 1) (B : Nat) :
    p * ∑ t ∈ Finset.range B, (1 - p) ^ t ≤ 1 := by
  induction B with
  | zero => simp
  | succ B ih =>
      rw [Finset.sum_range_succ']
      simp only [pow_zero, mul_add, mul_one]
      have hpow : ∀ t, (1 - p) ^ (t + 1) = (1 - p) * (1 - p) ^ t := fun t => pow_succ' _ _
      simp_rw [hpow, ← Finset.mul_sum]
      calc p * ((1 - p) * ∑ t ∈ Finset.range B, (1 - p) ^ t) + p
          = (1 - p) * (p * ∑ t ∈ Finset.range B, (1 - p) ^ t) + p := by ring
        _ ≤ (1 - p) * 1 + p := by gcongr
        _ = 1 := by rw [mul_one, tsub_add_cancel_of_le hp]

lemma one_sub_pow_mul_le_div {p : ℝ≥0∞} (hp : p ≤ 1) (B : Nat) (hB : 0 < B) :
    p * (1 - p) ^ B ≤ 1 / (B : ℝ≥0∞) := by
  have h1 : (B : ℝ≥0∞) * (p * (1 - p) ^ B) ≤ p * ∑ t ∈ Finset.range B, (1 - p) ^ t := by
    have hsum : (B : ℝ≥0∞) * (1 - p) ^ B ≤ ∑ t ∈ Finset.range B, (1 - p) ^ t := by
      have hpow_anti : ∀ {a b : Nat}, a ≤ b → (1 - p) ^ b ≤ (1 - p) ^ a := by
        intro a b hab
        obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hab
        induction d with
        | zero => simp
        | succ d ih =>
            rw [← Nat.add_assoc, pow_succ]
            exact (mul_le_of_le_one_right' tsub_le_self).trans (ih (Nat.le_add_right a d))
      have hle : ∀ t ∈ Finset.range B, (1 - p) ^ B ≤ (1 - p) ^ t := fun t ht =>
        hpow_anti (Nat.le_of_lt (Finset.mem_range.mp ht))
      calc (B : ℝ≥0∞) * (1 - p) ^ B = ∑ _t ∈ Finset.range B, (1 - p) ^ B := by
            simp [Finset.sum_const, nsmul_eq_mul]
        _ ≤ ∑ t ∈ Finset.range B, (1 - p) ^ t := Finset.sum_le_sum hle
    calc (B : ℝ≥0∞) * (p * (1 - p) ^ B) = p * ((B : ℝ≥0∞) * (1 - p) ^ B) := by ring
      _ ≤ p * ∑ t ∈ Finset.range B, (1 - p) ^ t := by gcongr
  have hle1 : (B : ℝ≥0∞) * (p * (1 - p) ^ B) ≤ 1 := h1.trans (mul_geom_sum_one_sub_le_one hp B)
  have hne : (B : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr hB.ne'
  have htop : (B : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top B
  rw [ENNReal.le_div_iff_mul_le (Or.inl hne) (Or.inl htop), mul_comm]
  exact hle1

lemma expectedCalls_congr {α : Type} {mx my : ProbComp (α × Nat)} (h : mx =ᵈ my) :
    Rewinding.expectedCalls mx = Rewinding.expectedCalls my := by
  let : MeasurableSpace Nat := ⊤
  simp only [Rewinding.expectedCalls_eq_lintegral_counter, (h.map Prod.snd).evalDist_eq]

lemma expectedCalls_eq_lintegral_snd {α : Type} (mx : ProbComp (α × Nat)) :
    letI : MeasurableSpace (α × Nat) := ⊤
    Rewinding.expectedCalls mx = ∫⁻ x : α × Nat, (x.2 : ℝ≥0∞) ∂𝒟[mx] := by
  let : MeasurableSpace (α × Nat) := ⊤
  let : MeasurableSpace Nat := ⊤
  rw [Rewinding.expectedCalls_eq_lintegral_counter, lintegral_evalDist_map_of_discrete]

lemma expectedCalls_bind_le {α β : Type} (mx : ProbComp α) (f : α → ProbComp (β × Nat))
    (C : ℝ≥0∞) (h : ∀ x ∈ support mx, Rewinding.expectedCalls (f x) ≤ C) :
    Rewinding.expectedCalls (mx >>= f) ≤ C := by
  let : MeasurableSpace α := ⊤
  rw [Rewinding.expectedCalls_bind]
  calc (∫⁻ x : α, Rewinding.expectedCalls (f x) ∂𝒟[mx])
      ≤ ∫⁻ _x : α, C ∂𝒟[mx] :=
        MeasureTheory.lintegral_mono_ae (evalDist.ae_of_forall_mem_support _ _ MeasurableSet.of_discrete h)
    _ = C := by rw [MeasureTheory.lintegral_const, evalDist_apply_univ_eq_one, mul_one]

lemma prEvent_congr {α : Type} {mx my : ProbComp α} (h : mx =ᵈ my) (P : α → Prop) :
    Pr{let x ← mx}[P x] = Pr{let x ← my}[P x] := by
  let : MeasurableSpace α := ⊤
  rw [prEvent_eq_evalDist_of_discrete, h.evalDist_eq, ← prEvent_eq_evalDist_of_discrete]

lemma prEvent_map_eq {α β : Type} (mx : ProbComp α) (f : α → β) (P : β → Prop) :
    Pr{let y ← f <$> mx}[P y] = Pr{let x ← mx}[P (f x)] := by
  classical
  let : MeasurableSpace α := ⊤
  let : MeasurableSpace β := ⊤
  have hMap : (f <$> mx) = (mx >>= fun x => pure (f x)) := by rw [map_eq_bind_pure_comp]; rfl
  rw [hMap, prEvent_bind_eq_lintegral_of_discrete, prEvent_eq_evalDist_of_discrete]
  have h1 : ∀ x : α, Pr{let y ← (pure (f x) : ProbComp β)}[P y] =
      Set.indicator {x : α | P (f x)} (fun _ => (1 : ℝ≥0∞)) x := fun x => by
    by_cases hx : P (f x) <;> simp [Set.indicator, hx]
  simp_rw [h1]
  rw [MeasureTheory.lintegral_indicator_const MeasurableSet.of_discrete, one_mul]

lemma expectedCalls_attemptRun_le {α : Type} (trial : ProbComp (Option α × Nat)) (B : Nat) :
    Rewinding.expectedCalls (attemptRun trial B) ≤
      Rewinding.expectedCalls trial *
        ∑ t ∈ Finset.range B, (1 - Pr{let x ← trial}[x.1.isSome]) ^ t := by
  induction B with
  | zero => simp [attemptRun, Rewinding.expectedCalls_pure]
  | succ B ih =>
      let : MeasurableSpace (Option α × Nat) := ⊤
      dsimp only [attemptRun]
      rw [Rewinding.expectedCalls_bind]
      have hInner : ∀ x : Option α × Nat,
          Rewinding.expectedCalls (match x.1 with
            | some a => pure (some a, x.2)
            | none => attemptRun trial B >>= fun q => pure (q.1, x.2 + q.2)) =
          (x.2 : ℝ≥0∞) + if x.1.isSome then 0 else Rewinding.expectedCalls (attemptRun trial B) := by
        intro ⟨opt, c1⟩
        cases opt with
        | some a => simp [Rewinding.expectedCalls_pure]
        | none =>
            simp only [Option.isSome_none, Bool.false_eq_true, ↓reduceIte]
            have hMap : (attemptRun trial B >>= fun q => pure (q.1, c1 + q.2)) =
                ((fun q : Option α × Nat => (q.1, q.2 + c1)) <$> attemptRun trial B) := by
              rw [map_eq_bind_pure_comp]; congr 1; funext ⟨o, c2⟩; simp [Nat.add_comm]
            rw [hMap, expectedCalls_map_add_const, add_comm]
      simp_rw [hInner]
      rw [MeasureTheory.lintegral_add_left Measurable.of_discrete,
        ← expectedCalls_eq_lintegral_snd]
      have hNone : (∫⁻ x : Option α × Nat,
            (if x.1.isSome then (0 : ℝ≥0∞) else Rewinding.expectedCalls (attemptRun trial B)) ∂𝒟[trial]) =
          (1 - Pr{let x ← trial}[x.1.isSome]) * Rewinding.expectedCalls (attemptRun trial B) := by
        have hind : (fun x : Option α × Nat =>
            if x.1.isSome then (0 : ℝ≥0∞) else Rewinding.expectedCalls (attemptRun trial B)) =
            Set.indicator {x : Option α × Nat | ¬ x.1.isSome = true}
              (fun _ => Rewinding.expectedCalls (attemptRun trial B)) := by
          ext ⟨opt, c⟩; cases opt <;> simp [Set.indicator]
        rw [hind, MeasureTheory.lintegral_indicator_const MeasurableSet.of_discrete,
          ← prEvent_eq_evalDist_of_discrete, mul_comm]
        congr 1
        have hcomp : Pr{let x ← trial}[¬ x.1.isSome = true] = 1 - Pr{let x ← trial}[x.1.isSome = true] := by
          simpa using prEvent_not_eq_one_sub trial (fun x => x.1.isSome)
        exact hcomp
      rw [hNone, Finset.sum_range_succ']
      simp only [pow_zero, mul_add, mul_one]
      have hpow : ∀ t, (1 - Pr{let x ← trial}[x.1.isSome]) ^ (t + 1) =
          (1 - Pr{let x ← trial}[x.1.isSome]) * (1 - Pr{let x ← trial}[x.1.isSome]) ^ t :=
        fun t => pow_succ' _ _
      simp_rw [hpow, ← Finset.mul_sum]
      calc Rewinding.expectedCalls trial +
            (1 - Pr{let x ← trial}[x.1.isSome]) * Rewinding.expectedCalls (attemptRun trial B)
          ≤ Rewinding.expectedCalls trial +
            (1 - Pr{let x ← trial}[x.1.isSome]) *
              (Rewinding.expectedCalls trial *
                ∑ t ∈ Finset.range B, (1 - Pr{let x ← trial}[x.1.isSome]) ^ t) := by gcongr
        _ = Rewinding.expectedCalls trial *
              ((1 - Pr{let x ← trial}[x.1.isSome]) *
                ∑ t ∈ Finset.range B, (1 - Pr{let x ← trial}[x.1.isSome]) ^ t) +
            Rewinding.expectedCalls trial := by ring

lemma prEvent_attemptRun_exhaust {α : Type} (trial : ProbComp (Option α × Nat)) (B : Nat) :
    Pr{let x ← attemptRun trial B}[¬ x.1.isSome] ≤
      (1 - Pr{let x ← trial}[x.1.isSome]) ^ B := by
  induction B with
  | zero => simp [attemptRun]
  | succ B ih =>
      let : MeasurableSpace (Option α × Nat) := ⊤
      dsimp only [attemptRun]
      rw [prEvent_bind_eq_lintegral_of_discrete]
      have hInner : ∀ x : Option α × Nat,
          Pr{let y ← (match x.1 with
            | some a => pure (some a, x.2)
            | none => attemptRun trial B >>= fun q => pure (q.1, x.2 + q.2))}[¬ y.1.isSome] =
          if x.1.isSome then 0 else Pr{let q ← attemptRun trial B}[¬ q.1.isSome] := by
        intro ⟨opt, c1⟩
        cases opt with
        | some a => simp
        | none =>
            simp only [Option.isSome_none, Bool.false_eq_true, ↓reduceIte]
            have hMap : (attemptRun trial B >>= fun q => pure (q.1, c1 + q.2)) =
                ((fun q : Option α × Nat => (q.1, c1 + q.2)) <$> attemptRun trial B) := by
              rw [map_eq_bind_pure_comp]; rfl
            rw [hMap, prEvent_map_eq]
      simp_rw [hInner]
      have hind : (fun x : Option α × Nat =>
          if x.1.isSome then (0 : ℝ≥0∞) else Pr{let q ← attemptRun trial B}[¬ q.1.isSome]) =
          Set.indicator {x : Option α × Nat | ¬ x.1.isSome = true}
            (fun _ => Pr{let q ← attemptRun trial B}[¬ q.1.isSome]) := by
        ext ⟨opt, c⟩; cases opt <;> simp [Set.indicator]
      rw [hind, MeasureTheory.lintegral_indicator_const MeasurableSet.of_discrete,
        ← prEvent_eq_evalDist_of_discrete, mul_comm, pow_succ']
      have hcomp : Pr{let x ← trial}[¬ x.1.isSome = true] = 1 - Pr{let x ← trial}[x.1.isSome = true] := by
        simpa using prEvent_not_eq_one_sub trial (fun x => x.1.isSome)
      rw [hcomp]
      gcongr

lemma prEvent_attemptRun_hit {α : Type} (trial : ProbComp (Option α × Nat))
    (bad : α → Bool) (B : Nat) :
    Pr{let x ← attemptRun trial B}[(match x.1 with | some a => bad a | none => false) = true] ≤
      Pr{let x ← trial}[(match x.1 with | some a => bad a | none => false) = true] *
        ∑ t ∈ Finset.range B, (1 - Pr{let x ← trial}[x.1.isSome]) ^ t := by
  induction B with
  | zero => simp [attemptRun]
  | succ B ih =>
      let : MeasurableSpace (Option α × Nat) := ⊤
      dsimp only [attemptRun]
      rw [prEvent_bind_eq_lintegral_of_discrete]
      have hInner : ∀ x : Option α × Nat,
          Pr{let y ← (match x.1 with
            | some a => pure (some a, x.2)
            | none => attemptRun trial B >>= fun q => pure (q.1, x.2 + q.2))}[
              (match y.1 with | some a => bad a | none => false) = true] =
          (if (match x.1 with | some a => bad a | none => false) = true then (1 : ℝ≥0∞) else 0) +
          (if x.1.isSome then 0 else Pr{let q ← attemptRun trial B}[
              (match q.1 with | some a => bad a | none => false) = true]) := by
        intro ⟨opt, c1⟩
        cases opt with
        | some a =>
            simp only [Option.isSome_some, ↓reduceIte, add_zero, prEvent_pure]
        | none =>
            simp only [Bool.false_eq_true, ↓reduceIte, Option.isSome_none, zero_add]
            have hMap : (attemptRun trial B >>= fun q => pure (q.1, c1 + q.2)) =
                ((fun q : Option α × Nat => (q.1, c1 + q.2)) <$> attemptRun trial B) := by
              rw [map_eq_bind_pure_comp]; rfl
            rw [hMap, prEvent_map_eq]
      simp_rw [hInner]
      rw [MeasureTheory.lintegral_add_left Measurable.of_discrete]
      have h1 : (∫⁻ x : Option α × Nat,
            (if (match x.1 with | some a => bad a | none => false) = true then (1 : ℝ≥0∞) else 0) ∂𝒟[trial]) =
          Pr{let x ← trial}[(match x.1 with | some a => bad a | none => false) = true] := by
        have hind : (fun x : Option α × Nat =>
            if (match x.1 with | some a => bad a | none => false) = true then (1 : ℝ≥0∞) else 0) =
            Set.indicator {x | (match x.1 with | some a => bad a | none => false) = true} (fun _ => 1) := by
          ext x; simp [Set.indicator]
        rw [hind, MeasureTheory.lintegral_indicator_const MeasurableSet.of_discrete, one_mul,
          ← prEvent_eq_evalDist_of_discrete]
      have h2 : (∫⁻ x : Option α × Nat,
            (if x.1.isSome then (0 : ℝ≥0∞) else Pr{let q ← attemptRun trial B}[
              (match q.1 with | some a => bad a | none => false) = true]) ∂𝒟[trial]) =
          (1 - Pr{let x ← trial}[x.1.isSome]) *
            Pr{let q ← attemptRun trial B}[(match q.1 with | some a => bad a | none => false) = true] := by
        have hind : (fun x : Option α × Nat =>
            if x.1.isSome then (0 : ℝ≥0∞) else Pr{let q ← attemptRun trial B}[
              (match q.1 with | some a => bad a | none => false) = true]) =
            Set.indicator {x : Option α × Nat | ¬ x.1.isSome = true}
              (fun _ => Pr{let q ← attemptRun trial B}[
                (match q.1 with | some a => bad a | none => false) = true]) := by
          ext ⟨opt, c⟩; cases opt <;> simp [Set.indicator]
        rw [hind, MeasureTheory.lintegral_indicator_const MeasurableSet.of_discrete,
          ← prEvent_eq_evalDist_of_discrete, mul_comm]
        congr 1
        simpa using prEvent_not_eq_one_sub trial (fun x => x.1.isSome)
      rw [h1, h2, Finset.sum_range_succ']
      simp only [pow_zero, mul_add, mul_one]
      have hpow : ∀ t, (1 - Pr{let x ← trial}[x.1.isSome]) ^ (t + 1) =
          (1 - Pr{let x ← trial}[x.1.isSome]) * (1 - Pr{let x ← trial}[x.1.isSome]) ^ t :=
        fun t => pow_succ' _ _
      simp_rw [hpow, ← Finset.mul_sum]
      calc Pr{let x ← trial}[(match x.1 with | some a => bad a | none => false) = true] +
            (1 - Pr{let x ← trial}[x.1.isSome]) *
              Pr{let q ← attemptRun trial B}[(match q.1 with | some a => bad a | none => false) = true]
          ≤ Pr{let x ← trial}[(match x.1 with | some a => bad a | none => false) = true] +
            (1 - Pr{let x ← trial}[x.1.isSome]) *
              (Pr{let x ← trial}[(match x.1 with | some a => bad a | none => false) = true] *
                ∑ t ∈ Finset.range B, (1 - Pr{let x ← trial}[x.1.isSome]) ^ t) := by gcongr
        _ = Pr{let x ← trial}[(match x.1 with | some a => bad a | none => false) = true] *
              ((1 - Pr{let x ← trial}[x.1.isSome]) *
                ∑ t ∈ Finset.range B, (1 - Pr{let x ← trial}[x.1.isSome]) ^ t) +
            Pr{let x ← trial}[(match x.1 with | some a => bad a | none => false) = true] := by ring

def rewLiftCoinsPure : QueryImpl unifSpec (StateT Nat ProbComp) :=
  ⟨fun n => StateT.lift ($[0..n])⟩

def rewRunHandlerPure {Full Proj : Type}
    (progDet : OracleComp Sha256ROSpec (Option (Full × Proj × List ByteArray)))
    (N_max : Nat) :
    QueryImpl (InternalSeededRerunSpec Digest32 Proj) (StateT Nat ProbComp) :=
  ⟨fun ansSeed => do
    modify (· + 1)
    let tail ← StateT.lift (sampleList (Ans := Digest32) N_max)
    let (mapped, ans) := evalDetPure (fun _ d => d) default progDet (ansSeed ++ tail)
    pure (mapped.map fun (_, proj, slots) => (proj, slots), ans)⟩

/-- Pure eager-tape execution of a group-blind rewinder computation, tracking total rerun calls. -/
def evalPureRew {Full Proj α : Type}
    (progDet : OracleComp Sha256ROSpec (Option (Full × Proj × List ByteArray)))
    (N_max : Nat)
    (comp : OracleComp (unifSpec + InternalSeededRerunSpec Digest32 Proj) α) :
    ProbComp (α × Nat) :=
  (simulateQ (rewLiftCoinsPure + rewRunHandlerPure progDet N_max) comp).run 0

lemma simulateQ_add_query_bind_inl {ι₁ ι₂ α : Type} {S₁ : OracleSpec ι₁} {S₂ : OracleSpec ι₂}
    {m : Type → Type} [Monad m] [LawfulMonad m]
    (h1 : QueryImpl S₁ m) (h2 : QueryImpl S₂ m)
    (q : ι₁) (k : S₁.Range q → OracleComp (S₁ + S₂) α) :
    simulateQ (h1 + h2) (liftM (OracleSpec.query (spec := S₁ + S₂) (Sum.inl q)) >>= k) =
      h1 q >>= fun r => simulateQ (h1 + h2) (k r) := by
  rw [simulateQ_bind, simulateQ_spec_query]; rfl

lemma simulateQ_add_query_bind_inr {ι₁ ι₂ α : Type} {S₁ : OracleSpec ι₁} {S₂ : OracleSpec ι₂}
    {m : Type → Type} [Monad m] [LawfulMonad m]
    (h1 : QueryImpl S₁ m) (h2 : QueryImpl S₂ m)
    (q : ι₂) (k : S₂.Range q → OracleComp (S₁ + S₂) α) :
    simulateQ (h1 + h2) (liftM (OracleSpec.query (spec := S₁ + S₂) (Sum.inr q)) >>= k) =
      h2 q >>= fun r => simulateQ (h1 + h2) (k r) := by
  rw [simulateQ_bind, simulateQ_spec_query]; rfl

lemma simulateQ_evalPureRew_shift {Full Proj α : Type}
    (progDet : OracleComp Sha256ROSpec (Option (Full × Proj × List ByteArray)))
    (N_max : Nat)
    (comp : OracleComp (unifSpec + InternalSeededRerunSpec Digest32 Proj) α) (n : Nat) :
    (simulateQ (rewLiftCoinsPure + rewRunHandlerPure progDet N_max) comp).run n =
      (fun p : α × Nat => (p.1, p.2 + n)) <$> evalPureRew progDet N_max comp := by
  induction comp using OracleComp.inductionOn generalizing n with
  | pure x => simp [evalPureRew]
  | query_bind q k ih =>
      rcases q with m | ansSeed
      · dsimp only [evalPureRew]
        rw [simulateQ_add_query_bind_inl, StateT.run_bind, StateT.run_bind]
        simp only [rewLiftCoinsPure, StateT.run_lift, bind_assoc, pure_bind, map_bind]
        congr 1; funext u
        exact ih u n
      · dsimp only [evalPureRew]
        rw [simulateQ_add_query_bind_inr, StateT.run_bind, StateT.run_bind]
        have hs : ∀ m : Nat, (rewRunHandlerPure progDet N_max ansSeed).run m =
            (do let tail ← sampleList (Ans := Digest32) N_max
                let (mapped, ans) := evalDetPure (fun _ d => d) default progDet (ansSeed ++ tail)
                pure ((mapped.map fun (_, proj, slots) => (proj, slots), ans), m + 1)) := fun m => by
          simp [rewRunHandlerPure, StateT.run_lift]
        rw [hs n, hs 0]
        simp only [bind_assoc, pure_bind, map_bind]
        congr 1; funext tail
        rw [ih _ (n + 1), ih _ 1, Functor.map_map]
        congr 1; funext ⟨a, c⟩
        congr 1; omega

lemma evalPureRew_pure {Full Proj α : Type}
    (progDet : OracleComp Sha256ROSpec (Option (Full × Proj × List ByteArray)))
    (N_max : Nat) (x : α) :
    evalPureRew progDet N_max (pure x) = pure (x, 0) := rfl

lemma evalPureRew_bind {Full Proj α β : Type}
    (progDet : OracleComp Sha256ROSpec (Option (Full × Proj × List ByteArray)))
    (N_max : Nat)
    (c1 : OracleComp (unifSpec + InternalSeededRerunSpec Digest32 Proj) α)
    (c2 : α → OracleComp (unifSpec + InternalSeededRerunSpec Digest32 Proj) β) :
    evalPureRew progDet N_max (c1 >>= c2) =
      (do let (a, n1) ← evalPureRew progDet N_max c1
          let (b, n2) ← evalPureRew progDet N_max (c2 a)
          pure (b, n1 + n2)) := by
  dsimp only [evalPureRew]
  rw [simulateQ_bind, StateT.run_bind]
  congr 1; funext ⟨a, n1⟩
  rw [simulateQ_evalPureRew_shift, map_eq_bind_pure_comp]
  congr 1; funext ⟨b, n2⟩
  simp [Nat.add_comm]

lemma evalPureRew_firstSuccess {Full Proj α : Type}
    (progDet : OracleComp Sha256ROSpec (Option (Full × Proj × List ByteArray)))
    (N_max : Nat)
    (trial : OracleComp (unifSpec + InternalSeededRerunSpec Digest32 Proj) (Option α)) (B : Nat) :
    evalPureRew progDet N_max (firstSuccessRun trial B) =
      attemptRun (evalPureRew progDet N_max trial) B := by
  induction B with
  | zero => rfl
  | succ B ih =>
      dsimp only [firstSuccessRun, attemptRun]
      rw [evalPureRew_bind]
      congr 1; funext ⟨opt, c1⟩
      cases opt with
      | some a => simp [evalPureRew_pure]
      | none => dsimp only; rw [ih]

lemma evalPureRew_stage4RerunAt {Full Proj α : Type}
    (progDet : OracleComp Sha256ROSpec (Option (Full × Proj × List ByteArray)))
    {N_max : Nat} (hQG : OracleComp.IsTotalQueryBound progDet N_max)
    {pref : List Digest32} {s : Nat} (hPrefLen : pref.length = s) (hs : s ≤ N_max)
    (ok : Stage4View Proj → Bool)
    (cont : Stage4View Proj → OracleComp (unifSpec + InternalSeededRerunSpec Digest32 Proj) (Option α)) :
    evalPureRew progDet N_max (stage4RerunAt pref ok cont) =ᵈ
      (do
        let tail ← sampleList (Ans := Digest32) (N_max - s)
        match runView progDet (pref ++ tail) with
        | none => pure (none, 1)
        | some v' =>
            if ok v' = true then
              (fun q : Option α × Nat => (q.1, q.2 + 1)) <$> evalPureRew progDet N_max (cont v')
            else pure (none, 1)) := by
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
  rw [hUnfold]
  have hSplit : sampleList (Ans := Digest32) N_max =ᵈ
      (do let tail1 ← sampleList (Ans := Digest32) (N_max - s)
          let tail2 ← sampleList (Ans := Digest32) s
          pure (tail1 ++ tail2)) := by
    have hEq : (N_max - s) + s = N_max := Nat.sub_add_cancel hs
    conv_lhs => rw [← hEq]
    exact evalDistEq_sampleList_add (N_max - s) s
  refine (hSplit.bind_left _).trans ?_
  simp only [bind_assoc, pure_bind]
  refine EvalDistEq.bind_congr_of_support (sampleList (Ans := Digest32) (N_max - s)) fun tail1 htail1 => ?_
  have hLen1 : tail1.length = N_max - s := length_of_mem_support_sampleList _ _ htail1
  have hDrop : ∀ tail2 : List Digest32,
      runView progDet (pref ++ (tail1 ++ tail2)) = runView progDet (pref ++ tail1) := fun tail2 => by
    dsimp only [runView, evalDetPure]
    rw [← List.append_assoc, detEval_append_extra (fun _ d => d) default progDet N_max hQG
      (pref ++ tail1) tail2 ∅ (fun _ => none) #[] (by rw [List.length_append, hPrefLen, hLen1]; simp; omega)]
  simp_rw [hDrop]
  exact OracleComp.EvalDistEq.bind_const (sampleList (Ans := Digest32) s) _

/-- Bridge `runDetROMExtractionExperiment` (with `Sha256ROSpec`) to eager-tape `sampleList N_max` + `evalPureRew`. -/
lemma runDetROMExtractionExperiment_evalDistEq_evalPureRew {Full Proj Out : Type}
    (progDet : OracleComp Sha256ROSpec (Option (Full × Proj × List ByteArray)))
    {N_max : Nat} (hQG : OracleComp.IsTotalQueryBound progDet N_max)
    (rewinder : InternalROMRewinder Digest32 Proj Out) :
    runDetROMExtractionExperiment (fun _ d => d) progDet rewinder =ᵈ
      (do
        let ω ← sampleList (Ans := Digest32) N_max
        let (initOpt, ans0) := evalDetPure (fun _ d => d) default progDet ω
        match initOpt with
        | none => pure ((none, none), 1)
        | some (full0, proj0, slots0) =>
            let (out?, extraCalls) ← evalPureRew progDet N_max (rewinder (proj0, slots0, ans0))
            pure ((some full0, out?), 1 + extraCalls)) := by
  let liftCoins : QueryImpl unifSpec (StateT Nat ProbComp) := ⟨fun n => StateT.lift ($[0..n])⟩
  let runHandler : QueryImpl (InternalSeededRerunSpec Digest32 Proj) (StateT Nat ProbComp) :=
    ⟨fun ansSeed => do
      modify (· + 1)
      let (optTriple, ansList) ← StateT.lift (evalDetSeededRerunSpec (fun _ d => d) progDet ansSeed)
      pure (optTriple.map fun (_, proj, slots) => (proj, slots), ansList)⟩
  have hSim : ∀ {α : Type}
      (c : OracleComp (unifSpec + InternalSeededRerunSpec Digest32 Proj) α) (n : Nat),
      (simulateQ (liftCoins + runHandler) c).run n =ᵈ
        (simulateQ (rewLiftCoinsPure + rewRunHandlerPure progDet N_max) c).run n := by
    intro α c
    induction c using OracleComp.inductionOn with
    | pure x => intro n; exact EvalDistEq.rfl
    | query_bind q k ih =>
        intro n
        rcases q with m | ansSeed
        · rw [simulateQ_add_query_bind_inl, simulateQ_add_query_bind_inl, StateT.run_bind, StateT.run_bind]
          simp only [liftCoins, rewLiftCoinsPure, StateT.run_lift, bind_assoc, pure_bind]
          exact EvalDistEq.bind_right _ fun u => ih u n
        · rw [simulateQ_add_query_bind_inr, simulateQ_add_query_bind_inr, StateT.run_bind, StateT.run_bind]
          simp only [runHandler, rewRunHandlerPure, StateT.run_bind, StateT.run_modify,
            StateT.run_lift, StateT.run_pure, bind_assoc, pure_bind]
          have hStep := evalDetSeededRerunSpec_evalDistEq_evalDetPure (fun _ d => d) default progDet N_max hQG ansSeed
          refine (hStep.bind_left _).trans ?_
          rw [bind_map_left]
          exact EvalDistEq.bind_right _ fun tail => ih _ (n + 1)
  unfold runDetROMExtractionExperiment
  have hInit := evalDetSeededRerunSpec_evalDistEq_evalDetPure (fun _ d => d) default progDet N_max hQG []
  refine (hInit.bind_left _).trans ?_
  rw [bind_map_left]
  refine EvalDistEq.bind_right _ fun ω => ?_
  simp only [List.nil_append]
  cases hOut : (evalDetPure (fun _ d => d) default progDet ω).1 with
  | none => exact EvalDistEq.rfl
  | some triple =>
      rcases triple with ⟨full0, proj0, slots0⟩
      dsimp only [evalPureRew]
      exact (hSim (rewinder (proj0, slots0, (evalDetPure (fun _ d => d) default progDet ω).2)) 0).bind_left _

lemma sampleList_finite_support (n : Nat) :
    (support (sampleList (Ans := Digest32) n)).Finite := by
  induction n with
  | zero => simp [sampleList]
  | succ n ih =>
      dsimp only [sampleList]
      have h1 : (support ($ᵗ Digest32 : ProbComp Digest32)).Finite := Set.toFinite _
      have h2 : support (($ᵗ Digest32 : ProbComp Digest32) >>= fun a =>
          sampleList (Ans := Digest32) n >>= fun rest => pure (a :: rest)) ⊆
          (fun p : Digest32 × List Digest32 => p.1 :: p.2) ''
            (support ($ᵗ Digest32 : ProbComp Digest32) ×ˢ support (sampleList (Ans := Digest32) n)) := by
        intro xs hxs
        rw [mem_support_bind_iff] at hxs
        rcases hxs with ⟨a, ha, hxs⟩
        rw [mem_support_bind_iff] at hxs
        rcases hxs with ⟨rest, hrest, hxs⟩
        simp only [support_pure, Set.mem_singleton_iff] at hxs
        exact ⟨(a, rest), ⟨ha, hrest⟩, hxs.symm⟩
      exact ((h1.prod ih).image _).subset h2

lemma probComp_finite_support {α : Type} (mx : ProbComp α) :
    (support mx).Finite := by
  induction mx using OracleComp.inductionOn with
  | pure x => simp
  | query_bind q k ih =>
      have hSub : support (liftM (OracleSpec.query q) >>= k) ⊆ ⋃ u : Fin (q + 1), support (k u) := by
        intro x hx
        rw [mem_support_bind_iff] at hx
        rcases hx with ⟨u, _, hku⟩
        exact Set.mem_iUnion.mpr ⟨u, hku⟩
      exact (Set.finite_iUnion ih).subset hSub

lemma lintegral_sampleList_split {N_max : Nat} (s : Nat) (hs : s ≤ N_max)
    (f : List Digest32 → ℝ≥0∞) :
    letI : MeasurableSpace (List Digest32) := ⊤
    (∫⁻ ω : List Digest32, f ω ∂𝒟[sampleList (Ans := Digest32) N_max]) =
      ∫⁻ pref : List Digest32,
        (∫⁻ tail : List Digest32, f (pref ++ tail) ∂𝒟[sampleList (Ans := Digest32) (N_max - s)])
        ∂𝒟[sampleList (Ans := Digest32) s] := by
  let : MeasurableSpace (List Digest32) := ⊤
  have hSplit : sampleList (Ans := Digest32) N_max =ᵈ
      (do let pref ← sampleList (Ans := Digest32) s
          let tail ← sampleList (Ans := Digest32) (N_max - s)
          pure (pref ++ tail)) := by
    have hEq : s + (N_max - s) = N_max := Nat.add_sub_of_le hs
    conv_lhs => rw [← hEq]
    exact evalDistEq_sampleList_add s (N_max - s)
  rw [hSplit.evalDist_eq, lintegral_evalDist_bind_of_discrete _ _ Measurable.of_discrete]
  refine MeasureTheory.lintegral_congr_ae (Filter.Eventually.of_forall fun pref => ?_)
  dsimp only
  rw [lintegral_evalDist_bind_of_discrete _ _ Measurable.of_discrete]
  simp [evalDist_pure]

lemma evalDistEq_sampleList_take {k n : Nat} (h : k ≤ n) :
    (List.take k <$> sampleList (Ans := Digest32) n) =ᵈ sampleList (Ans := Digest32) k := by
  have hSplit : sampleList (Ans := Digest32) n =ᵈ
      (do let pref ← sampleList (Ans := Digest32) k
          let tail ← sampleList (Ans := Digest32) (n - k)
          pure (pref ++ tail)) := by
    have hEq : k + (n - k) = n := Nat.add_sub_of_le h
    conv_lhs => rw [← hEq]
    exact evalDistEq_sampleList_add k (n - k)
  refine (hSplit.map (List.take k)).trans ?_
  rw [map_bind]
  refine (EvalDistEq.bind_congr_of_support (sampleList (Ans := Digest32) k) fun pref hpref => ?_).trans
    (by rw [bind_pure])
  have hLen : pref.length = k := length_of_mem_support_sampleList k pref hpref
  simp only [map_bind, map_pure, List.take_left' hLen]
  exact OracleComp.EvalDistEq.bind_const (sampleList (Ans := Digest32) (n - k)) (pure pref)

/-! ### Section 4B: Duplicate-Count Chain Multiplicity & Key-Indexed Rewinding Engine -/

/-- Number of duplicate entries in `l` (`l.length - l.eraseDups.length`). -/
def listDupCount {α : Type} [DecidableEq α] : List α → Nat
  | [] => 0
  | a :: l => listDupCount l + if a ∈ l then 1 else 0

lemma listDupCount_snoc {α : Type} [DecidableEq α] (l : List α) (d : α) :
    listDupCount (l ++ [d]) = listDupCount l + if d ∈ l then 1 else 0 := by
  induction l with
  | nil => simp [listDupCount]
  | cons a rest ih =>
      simp only [List.cons_append, listDupCount, ih, List.mem_append, List.mem_cons]
      by_cases had : a = d
      · subst had; by_cases hmem : a ∈ rest <;> simp [hmem]
      · have hda : d ≠ a := Ne.symm had
        by_cases ha : a ∈ rest <;> by_cases hd : d ∈ rest <;> simp [had, hda, ha, hd]

lemma listDupCount_append_le {α : Type} [DecidableEq α] (l1 l2 : List α) :
    listDupCount l1 ≤ listDupCount (l1 ++ l2) := by
  induction l2 using List.reverseRecOn with
  | nil => simp
  | append_singleton rest d ih =>
      rw [← List.append_assoc, listDupCount_snoc]
      omega

lemma listDupCount_take_le {α : Type} [DecidableEq α] (l : List α) (n : Nat) :
    listDupCount (l.take n) ≤ listDupCount l := by
  conv_rhs => rw [← List.take_append_drop n l]
  exact listDupCount_append_le (l.take n) (l.drop n)

lemma listDupCount_take_lt_of_dup {α : Type} [DecidableEq α] (l : List α)
    {t1 t2 : Nat} (h12 : t1 < t2) (h2 : t2 < l.length)
    (heq : l[t1]'(lt_trans h12 h2) = l[t2]'h2) :
    listDupCount (l.take t2) + 1 ≤ listDupCount l := by
  have h1 : l.take (t2 + 1) = l.take t2 ++ [l[t2]'h2] := List.take_succ_eq_append_getElem h2
  have hmem : l[t2]'h2 ∈ l.take t2 := by
    rw [← heq]
    have hget : (l.take t2)[t1]'(by rw [List.length_take]; omega) = l[t1]'(lt_trans h12 h2) := by
      simp [List.getElem_take]
    rw [← hget]
    exact List.getElem_mem _
  have hstep : listDupCount (l.take (t2 + 1)) = listDupCount (l.take t2) + 1 := by
    rw [h1, listDupCount_snoc, ite_eq_left hmem]
  rw [← hstep]
  exact listDupCount_take_le l (t2 + 1)

/-- Strictly decreasing backward chain predicate on `pref` guided by `nextDigest`. -/
def IsDescChain (pref : List Digest32) (nextDigest : Nat → Option Digest32) : List Nat → Prop
  | [] => True
  | [_] => True
  | hi :: lo :: rest =>
      lo < hi ∧ pref[lo]? = nextDigest hi ∧ IsDescChain pref nextDigest (lo :: rest)

lemma isDescChain_take {pref : List Digest32} {nextDigest : Nat → Option Digest32}
    {t_max : Nat} :
    ∀ {l : List Nat},
      (∀ x ∈ l, x < t_max) →
      IsDescChain pref nextDigest l →
      IsDescChain (pref.take t_max) nextDigest l
  | [], _, _ => trivial
  | [_], _, _ => trivial
  | hi :: lo :: rest, hlt, ⟨hlo, hget, hrest⟩ => by
      have hlo_lt : lo < t_max := hlt lo (by simp)
      refine ⟨hlo, ?_, isDescChain_take (fun x hx => hlt x (by simp [hx])) hrest⟩
      rw [List.getElem?_take_of_lt hlo_lt]
      exact hget

lemma isDescChain_lt_head {pref : List Digest32} {nextDigest : Nat → Option Digest32} :
    ∀ {l : List Nat}, IsDescChain pref nextDigest l →
      ∀ x ∈ l, x ≤ l.headD 0
  | [], _, x, hx => by cases hx
  | [a], _, x, hx => by simp at hx; subst hx; simp
  | hi :: lo :: rest, ⟨hlo, _, hrest⟩, x, hx => by
      simp only [List.mem_cons] at hx
      rcases hx with rfl | hx'
      · simp
      · have hle := isDescChain_lt_head hrest x (List.mem_cons.mpr hx')
        simp only [List.headD_cons] at hle ⊢
        omega

/-- Combinatorial branching bound: for any prefix `pref` and deterministic backward step
`nextDigest`, at most `2 ^ listDupCount pref` strictly decreasing chains of fixed length `m + 1`
starting at any index matching `d_top` can exist inside `pref`. -/
lemma descChain_card_le :
    ∀ (n : Nat) (pref : List Digest32), pref.length = n →
      ∀ (nextDigest : Nat → Option Digest32) (m : Nat) (d_top : Digest32) (S : Finset (List Nat)),
        (∀ l ∈ S, l.length = m + 1 ∧ l.headD 0 < n ∧ pref[l.headD 0]? = some d_top ∧
          IsDescChain pref nextDigest l) →
        S.card ≤ 2 ^ listDupCount pref := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
      intro pref hLen nextDigest m d_top S hS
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
          cases m with
          | zero =>
              have hSub : S_eq ⊆ {[t_max]} := by
                intro l hl
                have hlS := (Finset.mem_filter.mp hl).1
                have hlH := (Finset.mem_filter.mp hl).2
                have hlL := (hS l hlS).1
                cases l with
                | nil => simp at hlL
                | cons a rest =>
                    cases rest with
                    | nil =>
                        simp only [List.headD_cons] at hlH
                        subst hlH; simp
                    | cons _ _ => simp at hlL
              exact (Finset.card_le_card hSub).trans (by
                simpa using Nat.one_le_pow (listDupCount (pref.take t_max)) 2 (by norm_num))
          | succ m' =>
              cases hnd : nextDigest t_max with
              | none =>
                  have hEmpty : S_eq = ∅ := by
                    ext l; simp only [Finset.notMem_empty, iff_false]
                    intro hl
                    have hlS := (Finset.mem_filter.mp hl).1
                    have hlH := (Finset.mem_filter.mp hl).2
                    have hlL := (hS l hlS).1
                    have hlC := (hS l hlS).2.2.2
                    cases l with
                    | nil => simp at hlL
                    | cons hi rest =>
                        cases rest with
                        | nil => simp at hlL
                        | cons lo rest2 =>
                            simp only [List.headD_cons] at hlH
                            subst hlH
                            rcases hlC with ⟨hlo, hget, _⟩
                            rw [hnd] at hget
                            have hltN : lo < pref.length := by omega
                            rw [List.getElem?_eq_getElem hltN] at hget
                            cases hget
                  rw [hEmpty]; simp
              | some d' =>
                  have hInj : Set.InjOn List.tail (S_eq : Set (List Nat)) := by
                    intro l1 hl1 l2 hl2 htail
                    have h1 := (Finset.mem_filter.mp hl1)
                    have h2 := (Finset.mem_filter.mp hl2)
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
                  refine ih t_max ht_lt (pref.take t_max) hTakeLen nextDigest m' d' (S_eq.image List.tail) ?_
                  intro lt hlt
                  rcases Finset.mem_image.mp hlt with ⟨l, hl, rfl⟩
                  have hlS := (Finset.mem_filter.mp hl).1
                  have hlH := (Finset.mem_filter.mp hl).2
                  have hinfo := hS l hlS
                  cases l with
                  | nil => simp at hinfo
                  | cons hi rest =>
                      cases rest with
                      | nil => simp at hinfo
                      | cons lo rest2 =>
                          simp only [List.headD_cons] at hlH
                          subst hlH
                          rcases hinfo.2.2.2 with ⟨hlo, hget, hrest⟩
                          simp only [List.tail_cons, List.length_cons, List.headD_cons] at hinfo ⊢
                          refine ⟨by omega, hlo, ?_, ?_⟩
                          · rw [List.getElem?_take_of_lt hlo, hget, hnd]
                          · refine isDescChain_take (fun x hx => ?_) hrest
                            have hle := isDescChain_lt_head hrest x hx
                            simp only [List.headD_cons] at hle
                            omega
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
            refine ih t_max ht_lt (pref.take t_max) hTakeLen nextDigest m d_top S_lt ?_
            intro l hl
            have hlS := (Finset.mem_filter.mp hl).1
            have hlNe := (Finset.mem_filter.mp hl).2
            have hlLt : l.headD 0 < t_max := lt_of_le_of_ne (ht_ge l hlS) hlNe
            have hinfo := hS l hlS
            refine ⟨hinfo.1, hlLt, ?_, ?_⟩
            · rw [List.getElem?_take_of_lt hlLt]; exact hinfo.2.2.1
            · refine isDescChain_take (fun x hx => ?_) hinfo.2.2.2
              have hle := isDescChain_lt_head hinfo.2.2.2 x hx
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

lemma lintegral_two_pow_listDupCount_le_prod (N : Nat) :
    letI : MeasurableSpace (List Digest32) := ⊤
    (∫⁻ ω : List Digest32, (2 : ℝ≥0∞) ^ listDupCount ω ∂𝒟[sampleList (Ans := Digest32) N]) ≤
      ∏ t ∈ Finset.range N, (1 + (t : ℝ≥0∞) / (2 ^ 256 : ℝ≥0∞)) := by
  let : MeasurableSpace (List Digest32) := ⊤
  let : MeasurableSpace Digest32 := ⊤
  induction N with
  | zero =>
      simp [sampleList, listDupCount, evalDist_pure]
  | succ N ih =>
      rw [Finset.prod_range_succ]
      have hSplit := evalDistEq_sampleList_add (Ans := Digest32) N 1
      rw [hSplit.evalDist_eq, lintegral_evalDist_bind_of_discrete _ _ Measurable.of_discrete]
      have hStep : ∀ pref ∈ support (sampleList (Ans := Digest32) N),
          (∫⁻ tl : List Digest32, (∫⁻ z : List Digest32, (2 : ℝ≥0∞) ^ listDupCount z ∂𝒟[(pure (pref ++ tl) : ProbComp (List Digest32))])
            ∂𝒟[sampleList (Ans := Digest32) 1]) ≤
          (2 : ℝ≥0∞) ^ listDupCount pref * (1 + (N : ℝ≥0∞) / (2 ^ 256 : ℝ≥0∞)) := by
        intro pref hpref
        have hPLen : pref.length = N := length_of_mem_support_sampleList N pref hpref
        have h1 : sampleList (Ans := Digest32) 1 = ((fun d : Digest32 => [d]) <$> ($ᵗ Digest32 : ProbComp Digest32)) := by
          simp [sampleList, map_eq_bind_pure_comp]
        rw [h1, lintegral_evalDist_map_of_discrete]
        have hPt : ∀ d : Digest32,
            (∫⁻ z : List Digest32, (2 : ℝ≥0∞) ^ listDupCount z ∂𝒟[(pure (pref ++ [d]) : ProbComp (List Digest32))]) =
            (2 : ℝ≥0∞) ^ listDupCount pref * (1 + if d ∈ pref.toFinset then (1 : ℝ≥0∞) else 0) := fun d => by
          rw [evalDist_pure, MeasureTheory.lintegral_dirac' _ Measurable.of_discrete, listDupCount_snoc]
          simp only [List.mem_toFinset]
          split_ifs
          · rw [pow_succ]; ring
          · simp
        simp_rw [hPt]
        rw [MeasureTheory.lintegral_const_mul _ Measurable.of_discrete,
          MeasureTheory.lintegral_add_left measurable_const, MeasureTheory.lintegral_const,
          evalDist_apply_univ_eq_one, mul_one, lintegral_uniformDigest32_mem_finset]
        gcongr
        exact_mod_cast (List.toFinset_card_le pref).trans (le_of_eq hPLen)
      have hInner :
          (∫⁻ pref : List Digest32,
            (∫⁻ tl : List Digest32,
              (∫⁻ z : List Digest32, (2 : ℝ≥0∞) ^ listDupCount z ∂𝒟[(pure (pref ++ tl) : ProbComp (List Digest32))])
              ∂𝒟[sampleList (Ans := Digest32) 1])
            ∂𝒟[sampleList (Ans := Digest32) N]) ≤
          (∫⁻ pref : List Digest32,
            (2 : ℝ≥0∞) ^ listDupCount pref * (1 + (N : ℝ≥0∞) / (2 ^ 256 : ℝ≥0∞))
            ∂𝒟[sampleList (Ans := Digest32) N]) :=
        MeasureTheory.lintegral_mono_ae
          (evalDist.ae_of_forall_mem_support _ _ MeasurableSet.of_discrete hStep)
      have hRewrite :
          (∫⁻ pref : List Digest32,
            (∫⁻ z : List Digest32, (2 : ℝ≥0∞) ^ listDupCount z
              ∂𝒟[(sampleList (Ans := Digest32) 1 >>= fun tl => pure (pref ++ tl))])
            ∂𝒟[sampleList (Ans := Digest32) N]) =
          (∫⁻ pref : List Digest32,
            (∫⁻ tl : List Digest32,
              (∫⁻ z : List Digest32, (2 : ℝ≥0∞) ^ listDupCount z ∂𝒟[(pure (pref ++ tl) : ProbComp (List Digest32))])
              ∂𝒟[sampleList (Ans := Digest32) 1])
            ∂𝒟[sampleList (Ans := Digest32) N]) := by
        refine MeasureTheory.lintegral_congr fun pref => ?_
        rw [lintegral_evalDist_bind_of_discrete _ _ Measurable.of_discrete]
      rw [hRewrite]
      refine hInner.trans ?_
      rw [MeasureTheory.lintegral_mul_const _ Measurable.of_discrete]
      gcongr

private lemma weierstrass_prod_one_sub_ge {ι : Type} [DecidableEq ι] (s : Finset ι) (a : ι → ℚ)
    (ha : ∀ i ∈ s, 0 ≤ a i) (hsum : ∑ i ∈ s, a i ≤ 1) :
    1 - ∑ i ∈ s, a i ≤ ∏ i ∈ s, (1 - a i) := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert x s hx ih =>
      rw [Finset.sum_insert hx, Finset.prod_insert hx]
      have hx0 : 0 ≤ a x := ha x (Finset.mem_insert_self x s)
      have ha' : ∀ i ∈ s, 0 ≤ a i := fun i hi => ha i (Finset.mem_insert_of_mem hi)
      have hs0 : 0 ≤ ∑ i ∈ s, a i := Finset.sum_nonneg ha'
      have hsum' : ∑ i ∈ s, a i ≤ 1 := by
        rw [Finset.sum_insert hx] at hsum; linarith
      have h1 := ih ha' hsum'
      have h1x : 0 ≤ 1 - a x := by
        rw [Finset.sum_insert hx] at hsum; linarith
      have hmul : (1 - a x) * (1 - ∑ i ∈ s, a i) ≤ (1 - a x) * ∏ i ∈ s, (1 - a i) :=
        mul_le_mul_of_nonneg_left h1 h1x
      have hexp : 1 - (a x + ∑ i ∈ s, a i) ≤ (1 - a x) * (1 - ∑ i ∈ s, a i) := by
        have hprod : 0 ≤ a x * ∑ i ∈ s, a i := mul_nonneg hx0 hs0
        linarith
      exact hexp.trans hmul

private lemma prod_one_add_le_inv_one_sub_sum {ι : Type} [DecidableEq ι] (s : Finset ι) (a : ι → ℚ)
    (ha : ∀ i ∈ s, 0 ≤ a i) (hsum : ∑ i ∈ s, a i < 1) :
    ∏ i ∈ s, (1 + a i) ≤ (1 - ∑ i ∈ s, a i)⁻¹ := by
  have hden : 0 < 1 - ∑ i ∈ s, a i := by linarith
  have hW := weierstrass_prod_one_sub_ge s a ha (le_of_lt hsum)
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

private lemma prod_one_add_chunk_sum_le {B D c : Nat}
    (hDpos : 0 < D) (hBD : B * B * 16384 = 169 * D) :
    (∑ r ∈ Finset.range B, ((c * B + r : Nat) : ℚ) / (D : ℚ)) ≤ ((2 * c + 1) * 169 : ℚ) / 32768 := by
  have hDposQ : (0 : ℚ) < (D : ℚ) := by exact_mod_cast hDpos
  have hSumNat : ∑ r ∈ Finset.range B, (c * B + r) = c * B * B + B * (B - 1) / 2 := by
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, smul_eq_mul]
    have h2 := Finset.sum_range_id_mul_two B
    have hmul : B * (c * B) = c * B * B := by ring
    omega
  rw [← Finset.sum_div]
  have hCast : (∑ r ∈ Finset.range B, ((c * B + r : Nat) : ℚ)) =
      ((∑ r ∈ Finset.range B, (c * B + r) : Nat) : ℚ) := by push_cast; rfl
  rw [hCast, hSumNat, div_le_div_iff₀ hDposQ (by norm_num : (0 : ℚ) < 32768)]
  have hNat : (c * B * B + B * (B - 1) / 2) * 32768 ≤ (2 * c + 1) * 169 * D := by
    have hHalf : 2 * (B * (B - 1) / 2) ≤ B * B := by
      have : B * (B - 1) ≤ B * B := Nat.mul_le_mul_left B (Nat.sub_le B 1)
      omega
    have h32 : (32768 : Nat) = 2 * 16384 := by norm_num
    rw [h32, Nat.add_mul, ← Nat.mul_assoc, ← Nat.mul_assoc]
    have h1 : c * B * B * 2 * 16384 = 2 * c * (B * B * 16384) := by ring
    have h2 : B * (B - 1) / 2 * 2 * 16384 ≤ B * B * 16384 := by
      rw [Nat.mul_comm (B * (B - 1) / 2) 2]
      exact Nat.mul_le_mul_right 16384 hHalf
    calc c * B * B * 2 * 16384 + B * (B - 1) / 2 * 2 * 16384
        ≤ 2 * c * (B * B * 16384) + B * B * 16384 := by rw [h1]; exact Nat.add_le_add_left h2 _
      _ = (2 * c + 1) * (B * B * 16384) := by rw [Nat.add_mul, Nat.one_mul]
      _ = (2 * c + 1) * 169 * D := by rw [hBD, Nat.mul_assoc]
  have hNatQ : (((c * B * B + B * (B - 1) / 2) * 32768 : Nat) : ℚ) ≤ (((2 * c + 1) * 169 * D : Nat) : ℚ) :=
    Nat.cast_le.mpr hNat
  simpa [Nat.cast_mul, Nat.cast_add, Nat.cast_ofNat] using hNatQ

private lemma prod_one_add_chunk_le {B D c : Nat} (hc14 : c < 14)
    (hDpos : 0 < D) (hBD : B * B * 16384 = 169 * D) :
    (∏ r ∈ Finset.range B, (1 + ((c * B + r : Nat) : ℝ≥0∞) / (D : ℝ≥0∞))) ≤
    ENNReal.ofReal (((32768 : ℚ) / (32768 - (2 * c + 1) * 169 : ℚ) : ℚ) : ℝ) := by
  let a : Nat → ℚ := fun r => ((c * B + r : Nat) : ℚ) / (D : ℚ)
  have ha0 : ∀ r ∈ Finset.range B, 0 ≤ a r := fun r _ => by dsimp only [a]; positivity
  have hSumLe : ∑ r ∈ Finset.range B, a r ≤ ((2 * c + 1) * 169 : ℚ) / 32768 :=
    prod_one_add_chunk_sum_le hDpos hBD
  have hNumLtNat : (2 * c + 1) * 169 < 32768 := by omega
  have hNumLtQ : ((2 * (c : ℚ) + 1) * 169) < 32768 := by
    have h := (Nat.cast_lt (α := ℚ)).mpr hNumLtNat
    simpa [Nat.cast_mul, Nat.cast_add, Nat.cast_ofNat] using h
  have hFracLt1 : ((2 * (c : ℚ) + 1) * 169) / 32768 < 1 :=
    (div_lt_one (by norm_num : (0 : ℚ) < 32768)).mpr hNumLtQ
  have hSumLt1 : ∑ r ∈ Finset.range B, a r < 1 := lt_of_le_of_lt hSumLe hFracLt1
  have hQ := prod_one_add_le_inv_one_sub_sum (Finset.range B) a ha0 hSumLt1
  have hInvLe : (1 - ∑ r ∈ Finset.range B, a r)⁻¹ ≤ (32768 : ℚ) / (32768 - (2 * c + 1) * 169 : ℚ) := by
    have hdenPos : (0 : ℚ) < 1 - ((2 * (c : ℚ) + 1) * 169) / 32768 := sub_pos.mpr hFracLt1
    have hle : (1 - ∑ r ∈ Finset.range B, a r)⁻¹ ≤ (1 - ((2 * c + 1) * 169 : ℚ) / 32768)⁻¹ :=
      inv_anti₀ hdenPos (sub_le_sub_left hSumLe 1)
    refine hle.trans (le_of_eq ?_)
    have h32768 : (32768 : ℚ) ≠ 0 := by norm_num
    rw [one_sub_div h32768, inv_div]
  have hProdQ : ∏ r ∈ Finset.range B, (1 + a r) ≤ (32768 : ℚ) / (32768 - (2 * c + 1) * 169 : ℚ) :=
    hQ.trans hInvLe
  have hDposR : (0 : ℝ) < (D : ℝ) := by exact_mod_cast hDpos
  have hEqENN :
      (∏ r ∈ Finset.range B, (1 + ((c * B + r : Nat) : ℝ≥0∞) / (D : ℝ≥0∞))) =
      ENNReal.ofReal ((∏ r ∈ Finset.range B, (1 + a r) : ℚ) : ℝ) := by
    rw [Rat.cast_prod, ENNReal.ofReal_prod_of_nonneg (fun r hr => by
      have := ha0 r hr; exact_mod_cast (by linarith : (0 : ℚ) ≤ 1 + a r))]
    refine Finset.prod_congr rfl fun r _ => ?_
    dsimp only [a]
    rw [Rat.cast_add, Rat.cast_one, Rat.cast_div, Rat.cast_natCast, Rat.cast_natCast,
      ENNReal.ofReal_add (by norm_num) (by positivity), ENNReal.ofReal_one,
      ENNReal.ofReal_div_of_pos hDposR, ENNReal.ofReal_natCast, ENNReal.ofReal_natCast]
  rw [hEqENN]
  exact ENNReal.ofReal_le_ofReal (Rat.cast_le.mpr hProdQ)

private def chunkUpper (m : Nat) : ℚ :=
  match m with
  | 0 => 1
  | 1 => 1006 / 1000
  | 2 => 1022 / 1000
  | 3 => 1050 / 1000
  | 4 => 1090 / 1000
  | 5 => 1144 / 1000
  | 6 => 1213 / 1000
  | 7 => 1301 / 1000
  | 8 => 1411 / 1000
  | 9 => 1547 / 1000
  | 10 => 1716 / 1000
  | 11 => 1925 / 1000
  | 12 => 2185 / 1000
  | 13 => 2509 / 1000
  | _ => 3

private lemma prod_chunk_rat_le (m : Nat) (hm : m ≤ 14) :
    (∏ c ∈ Finset.range m, ((32768 : ℚ) / (32768 - (2 * c + 1) * 169 : ℚ))) ≤ chunkUpper m := by
  let f : Nat → ℚ := fun c => (32768 : ℚ) / (32768 - (2 * c + 1) * 169 : ℚ)
  have hstep : ∀ (n : Nat) (a b : ℚ),
      (∏ c ∈ Finset.range n, f c) ≤ a → a * f n ≤ b → 0 ≤ f n →
      (∏ c ∈ Finset.range (n + 1), f c) ≤ b := fun n a b ha hab hf => by
    rw [Finset.prod_range_succ]
    exact (mul_le_mul_of_nonneg_right ha hf).trans hab
  have h0 : (∏ c ∈ Finset.range 0, f c) ≤ 1 := by simp
  have h1 := hstep 0 1 (1006 / 1000) h0 (by dsimp only [f]; norm_num) (by dsimp only [f]; norm_num)
  have h2 := hstep 1 (1006 / 1000) (1022 / 1000) h1 (by dsimp only [f]; norm_num) (by dsimp only [f]; norm_num)
  have h3 := hstep 2 (1022 / 1000) (1050 / 1000) h2 (by dsimp only [f]; norm_num) (by dsimp only [f]; norm_num)
  have h4 := hstep 3 (1050 / 1000) (1090 / 1000) h3 (by dsimp only [f]; norm_num) (by dsimp only [f]; norm_num)
  have h5 := hstep 4 (1090 / 1000) (1144 / 1000) h4 (by dsimp only [f]; norm_num) (by dsimp only [f]; norm_num)
  have h6 := hstep 5 (1144 / 1000) (1213 / 1000) h5 (by dsimp only [f]; norm_num) (by dsimp only [f]; norm_num)
  have h7 := hstep 6 (1213 / 1000) (1301 / 1000) h6 (by dsimp only [f]; norm_num) (by dsimp only [f]; norm_num)
  have h8 := hstep 7 (1301 / 1000) (1411 / 1000) h7 (by dsimp only [f]; norm_num) (by dsimp only [f]; norm_num)
  have h9 := hstep 8 (1411 / 1000) (1547 / 1000) h8 (by dsimp only [f]; norm_num) (by dsimp only [f]; norm_num)
  have h10 := hstep 9 (1547 / 1000) (1716 / 1000) h9 (by dsimp only [f]; norm_num) (by dsimp only [f]; norm_num)
  have h11 := hstep 10 (1716 / 1000) (1925 / 1000) h10 (by dsimp only [f]; norm_num) (by dsimp only [f]; norm_num)
  have h12 := hstep 11 (1925 / 1000) (2185 / 1000) h11 (by dsimp only [f]; norm_num) (by dsimp only [f]; norm_num)
  have h13 := hstep 12 (2185 / 1000) (2509 / 1000) h12 (by dsimp only [f]; norm_num) (by dsimp only [f]; norm_num)
  have h14 := hstep 13 (2509 / 1000) 3 h13 (by dsimp only [f]; norm_num) (by dsimp only [f]; norm_num)
  match m with
  | 0 => exact h0 | 1 => exact h1 | 2 => exact h2 | 3 => exact h3 | 4 => exact h4
  | 5 => exact h5 | 6 => exact h6 | 7 => exact h7 | 8 => exact h8 | 9 => exact h9
  | 10 => exact h10 | 11 => exact h11 | 12 => exact h12 | 13 => exact h13 | 14 => exact h14
  | m + 15 => omega

private lemma prod_one_add_div_le_chunk_aux {N B D m : Nat}
    (hm : m ≤ 14) (hNle : N ≤ m * B) (hDpos : 0 < D) (hBD : B * B * 16384 = 169 * D) :
    (∏ t ∈ Finset.range N, (1 + (t : ℝ≥0∞) / (D : ℝ≥0∞))) ≤ ENNReal.ofReal ((chunkUpper m : ℚ) : ℝ) := by
  have hMono' :
      (∏ t ∈ Finset.range N, (1 + (t : ℝ≥0∞) / (D : ℝ≥0∞))) ≤
      ∏ t ∈ Finset.range (m * B), (1 + (t : ℝ≥0∞) / (D : ℝ≥0∞)) :=
    Finset.prod_le_prod_of_subset_of_one_le (Finset.range_mono hNle) (fun _ _ _ => le_self_add)
  refine hMono'.trans ?_
  have hSplit :
      (∏ t ∈ Finset.range (m * B), (1 + (t : ℝ≥0∞) / (D : ℝ≥0∞))) =
      ∏ c ∈ Finset.range m, ∏ r ∈ Finset.range B, (1 + ((c * B + r : Nat) : ℝ≥0∞) / (D : ℝ≥0∞)) := by
    have hGen : ∀ n : Nat,
        (∏ t ∈ Finset.range (n * B), (1 + (t : ℝ≥0∞) / (D : ℝ≥0∞))) =
        ∏ c ∈ Finset.range n, ∏ r ∈ Finset.range B, (1 + ((c * B + r : Nat) : ℝ≥0∞) / (D : ℝ≥0∞)) := by
      intro n
      induction n with
      | zero => simp
      | succ n ihn => rw [Nat.succ_mul, Finset.prod_range_add, Finset.prod_range_succ, ihn]
    exact hGen m
  rw [hSplit]
  refine (Finset.prod_le_prod fun c hc => prod_one_add_chunk_le (by have := Finset.mem_range.mp hc; omega) hDpos hBD).trans ?_
  rw [← ENNReal.ofReal_prod_of_nonneg (fun c hc => by
    have hc14 : c < 14 := by have := Finset.mem_range.mp hc; omega
    have hcQ : (c : ℚ) ≤ 13 := by exact_mod_cast (by omega : c ≤ 13)
    exact_mod_cast (div_nonneg (by norm_num : (0 : ℚ) ≤ 32768) (by linarith : (0 : ℚ) ≤ 32768 - (2 * c + 1) * 169)))]
  have hRealProd :
      (∏ c ∈ Finset.range m, (((32768 : ℚ) / (32768 - (2 * c + 1) * 169 : ℚ) : ℚ) : ℝ)) ≤ ((chunkUpper m : ℚ) : ℝ) := by
    rw [← Rat.cast_prod]; exact Rat.cast_le.mpr (prod_chunk_rat_le m hm)
  exact ENNReal.ofReal_le_ofReal hRealProd

private lemma prod_one_add_div_two_pow_256_chunk_le {N m : Nat} (hm : m ≤ 14)
    (hN : N ≤ m * (13 * 2 ^ 121)) :
    (∏ t ∈ Finset.range N, (1 + (t : ℝ≥0∞) / (2 ^ 256 : ℝ≥0∞))) ≤ ENNReal.ofReal ((chunkUpper m : ℚ) : ℝ) := by
  have hcast : ((2 ^ 256 : Nat) : ℝ≥0∞) = (2 ^ 256 : ℝ≥0∞) := by
    rw [Nat.cast_pow, Nat.cast_ofNat]
  simp_rw [← hcast]
  refine prod_one_add_div_le_chunk_aux (B := 13 * 2 ^ 121) (D := 2 ^ 256) hm hN (by positivity) ?_
  calc (13 * 2 ^ 121) * (13 * 2 ^ 121) * 16384
      = 169 * (2 ^ 121 * 2 ^ 121 * 2 ^ 14) := by ring
    _ = 169 * 2 ^ 256 := by rw [← pow_add, ← pow_add]

lemma prod_one_add_div_two_pow_256_le_three {N : Nat} (hN : N < 182 * 2 ^ 121) :
    (∏ t ∈ Finset.range N, (1 + (t : ℝ≥0∞) / (2 ^ 256 : ℝ≥0∞))) ≤ 3 := by
  have h := prod_one_add_div_two_pow_256_chunk_le (N := N) (m := 14) (le_refl 14) (by omega)
  refine h.trans ?_
  simp [chunkUpper]

lemma lintegral_two_pow_listDupCount_le_three {N : Nat} (hN : N < 182 * 2 ^ 121) :
    letI : MeasurableSpace (List Digest32) := ⊤
    (∫⁻ ω : List Digest32, (2 : ℝ≥0∞) ^ listDupCount ω ∂𝒟[sampleList (Ans := Digest32) N]) ≤ 3 :=
  (lintegral_two_pow_listDupCount_le_prod N).trans (prod_one_add_div_two_pow_256_le_three hN)

lemma sum_lintegral_two_pow_listDupCount_le_two {Q N_max : Nat}
    (hQle : Q ≤ N_max) (hN : N_max < 182 * 2 ^ 121) (hGap : N_max ≤ Q + 2 ^ 121) :
    letI : MeasurableSpace (List Digest32) := ⊤
    (∑ t ∈ Finset.range Q,
      ∫⁻ ω : List Digest32, (2 : ℝ≥0∞) ^ listDupCount (ω.take t) ∂𝒟[sampleList (Ans := Digest32) N_max]) +
    (∫⁻ ω : List Digest32, (2 : ℝ≥0∞) ^ listDupCount ω ∂𝒟[sampleList (Ans := Digest32) N_max]) ≤
      2 * (Q + 1 : ℝ≥0∞) := by
  let : MeasurableSpace (List Digest32) := ⊤
  have hTake : ∀ t ∈ Finset.range Q,
      (∫⁻ ω : List Digest32, (2 : ℝ≥0∞) ^ listDupCount (ω.take t) ∂𝒟[sampleList (Ans := Digest32) N_max]) ≤
      ∏ s ∈ Finset.range t, (1 + (s : ℝ≥0∞) / (2 ^ 256 : ℝ≥0∞)) := fun t ht => by
    have htLe : t ≤ N_max := le_trans (Nat.le_of_lt (Finset.mem_range.mp ht)) hQle
    have hEq := evalDistEq_sampleList_take htLe
    have hMapEq : (∫⁻ ω : List Digest32, (2 : ℝ≥0∞) ^ listDupCount (ω.take t) ∂𝒟[sampleList (Ans := Digest32) N_max]) =
        ∫⁻ pref : List Digest32, (2 : ℝ≥0∞) ^ listDupCount pref ∂𝒟[sampleList (Ans := Digest32) t] := by
      rw [← hEq.evalDist_eq, lintegral_evalDist_map_of_discrete]
    rw [hMapEq]
    exact lintegral_two_pow_listDupCount_le_prod t
  let B : Nat := 13 * 2 ^ 121
  by_cases hSmall : N_max ≤ B
  · have hLe2 : ∀ t : Nat, t ≤ B →
        (∏ s ∈ Finset.range t, (1 + (s : ℝ≥0∞) / (2 ^ 256 : ℝ≥0∞))) ≤ 2 := fun t ht => by
      refine (prod_one_add_div_two_pow_256_chunk_le (m := 1) (by omega) (by dsimp only [B] at ht; omega)).trans ?_
      have hq : ((chunkUpper 1 : ℚ) : ℝ) ≤ 2 := by dsimp only [chunkUpper]; norm_num
      exact (ENNReal.ofReal_le_ofReal hq).trans (by norm_num)
    have hS : (∑ t ∈ Finset.range Q,
        ∫⁻ ω : List Digest32, (2 : ℝ≥0∞) ^ listDupCount (ω.take t) ∂𝒟[sampleList (Ans := Digest32) N_max]) ≤
        ∑ _t ∈ Finset.range Q, (2 : ℝ≥0∞) :=
      Finset.sum_le_sum fun t ht => (hTake t ht).trans (hLe2 t (by have := Finset.mem_range.mp ht; omega))
    have hEnd : (∫⁻ ω : List Digest32, (2 : ℝ≥0∞) ^ listDupCount ω ∂𝒟[sampleList (Ans := Digest32) N_max]) ≤ 2 :=
      (lintegral_two_pow_listDupCount_le_prod N_max).trans (hLe2 N_max hSmall)
    calc _ ≤ (∑ _t ∈ Finset.range Q, (2 : ℝ≥0∞)) + 2 := add_le_add hS hEnd
      _ = 2 * (Q + 1 : ℝ≥0∞) := by simp [Finset.sum_const, nsmul_eq_mul]; ring
  · have hQge14 : 14 ≤ Q := by
      have : 12 * 2 ^ 121 < Q := by dsimp only [B] at hSmall; omega
      have h12 : 14 ≤ 12 * 2 ^ 121 := by
        have : 1 ≤ 2 ^ 121 := Nat.one_le_pow 121 2 (by norm_num)
        have : 2 ≤ 2 ^ 121 := by calc 2 = 2 ^ 1 := by norm_num
          _ ≤ 2 ^ 121 := Nat.pow_le_pow_right (by norm_num) (by omega)
        omega
      omega
    have hEnd3 := lintegral_two_pow_listDupCount_le_three hN
    by_cases hMid : Q ≤ 11 * B
    · have hS : (∑ t ∈ Finset.range Q,
          ∫⁻ ω : List Digest32, (2 : ℝ≥0∞) ^ listDupCount (ω.take t) ∂𝒟[sampleList (Ans := Digest32) N_max]) ≤
          (Q : ℝ≥0∞) * ENNReal.ofReal (((1925 / 1000 : ℚ) : ℝ)) := by
        have hEach : ∀ t ∈ Finset.range Q,
            (∫⁻ ω : List Digest32, (2 : ℝ≥0∞) ^ listDupCount (ω.take t) ∂𝒟[sampleList (Ans := Digest32) N_max]) ≤
            ENNReal.ofReal (((1925 / 1000 : ℚ) : ℝ)) := fun t ht =>
          (hTake t ht).trans (by
            have hlt := Finset.mem_range.mp ht
            simpa [chunkUpper] using prod_one_add_div_two_pow_256_chunk_le (N := t) (m := 11) (by omega)
              (by dsimp only [B] at hMid; omega))
        calc _ ≤ ∑ _t ∈ Finset.range Q, ENNReal.ofReal (((1925 / 1000 : ℚ) : ℝ)) := Finset.sum_le_sum hEach
          _ = (Q : ℝ≥0∞) * ENNReal.ofReal (((1925 / 1000 : ℚ) : ℝ)) := by simp [Finset.sum_const, nsmul_eq_mul]
      refine (add_le_add hS hEnd3).trans ?_
      have hReal : ((Q : ℝ) * ((1925 / 1000 : ℚ) : ℝ) + 3) ≤ 2 * ((Q : ℝ) + 1) := by
        have hQ14 : (14 : ℝ) ≤ (Q : ℝ) := by exact_mod_cast hQge14
        norm_num; linarith
      have hOf : (Q : ℝ≥0∞) * ENNReal.ofReal (((1925 / 1000 : ℚ) : ℝ)) + 3 =
          ENNReal.ofReal ((Q : ℝ) * ((1925 / 1000 : ℚ) : ℝ) + 3) := by
        rw [ENNReal.ofReal_add (by positivity) (by norm_num), ENNReal.ofReal_mul (by positivity),
          ENNReal.ofReal_natCast, ENNReal.ofReal_ofNat]
      rw [hOf]
      refine (ENNReal.ofReal_le_ofReal hReal).trans (le_of_eq ?_)
      rw [ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_add (by positivity) (by norm_num),
        ENNReal.ofReal_natCast, ENNReal.ofReal_ofNat, ENNReal.ofReal_one]
    · have hSplitQ : (∑ t ∈ Finset.range Q,
          ∫⁻ ω : List Digest32, (2 : ℝ≥0∞) ^ listDupCount (ω.take t) ∂𝒟[sampleList (Ans := Digest32) N_max]) =
          (∑ t ∈ Finset.range (11 * B),
            ∫⁻ ω : List Digest32, (2 : ℝ≥0∞) ^ listDupCount (ω.take t) ∂𝒟[sampleList (Ans := Digest32) N_max]) +
          (∑ r ∈ Finset.range (Q - 11 * B),
            ∫⁻ ω : List Digest32, (2 : ℝ≥0∞) ^ listDupCount (ω.take (11 * B + r)) ∂𝒟[sampleList (Ans := Digest32) N_max]) := by
        have hEqQ : Q = 11 * B + (Q - 11 * B) := by omega
        conv_lhs => rw [hEqQ, Finset.sum_range_add]
      have hFirst11 : (∑ t ∈ Finset.range (11 * B),
          ∫⁻ ω : List Digest32, (2 : ℝ≥0∞) ^ listDupCount (ω.take t) ∂𝒟[sampleList (Ans := Digest32) N_max]) ≤
          15 * (B : ℝ≥0∞) := by
        have hGen : ∀ m : Nat,
            (∑ t ∈ Finset.range (m * B),
              ∫⁻ ω : List Digest32, (2 : ℝ≥0∞) ^ listDupCount (ω.take t) ∂𝒟[sampleList (Ans := Digest32) N_max]) =
            ∑ c ∈ Finset.range m, ∑ r ∈ Finset.range B,
              ∫⁻ ω : List Digest32, (2 : ℝ≥0∞) ^ listDupCount (ω.take (c * B + r)) ∂𝒟[sampleList (Ans := Digest32) N_max] := by
          intro m; induction m with
          | zero => simp
          | succ m ihm => rw [Nat.succ_mul, Finset.sum_range_add, Finset.sum_range_succ, ihm]
        rw [hGen 11]
        have hEachC : ∀ c ∈ Finset.range 11,
            (∑ r ∈ Finset.range B,
              ∫⁻ ω : List Digest32, (2 : ℝ≥0∞) ^ listDupCount (ω.take (c * B + r)) ∂𝒟[sampleList (Ans := Digest32) N_max]) ≤
            (B : ℝ≥0∞) * ENNReal.ofReal ((chunkUpper (c + 1) : ℚ) : ℝ) := fun c hc => by
          have hc11 : c < 11 := Finset.mem_range.mp hc
          calc _ ≤ ∑ _r ∈ Finset.range B, ENNReal.ofReal ((chunkUpper (c + 1) : ℚ) : ℝ) := by
                refine Finset.sum_le_sum fun r hr => ?_
                have hrB := Finset.mem_range.mp hr
                have hltQ : c * B + r < Q := by
                  have : (c + 1) * B ≤ 11 * B := Nat.mul_le_mul_right B (by omega)
                  rw [Nat.succ_mul] at this; omega
                exact (hTake (c * B + r) (Finset.mem_range.mpr hltQ)).trans
                  (prod_one_add_div_two_pow_256_chunk_le (m := c + 1) (by omega)
                    (by dsimp only [B] at hrB ⊢; rw [Nat.succ_mul]; omega))
            _ = (B : ℝ≥0∞) * ENNReal.ofReal ((chunkUpper (c + 1) : ℚ) : ℝ) := by simp [Finset.sum_const, nsmul_eq_mul]
        refine (Finset.sum_le_sum hEachC).trans ?_
        rw [← Finset.mul_sum, mul_comm]
        gcongr
        have hSumNonneg : ∀ c ∈ Finset.range 11, (0 : ℝ) ≤ ((chunkUpper (c + 1) : ℚ) : ℝ) := fun c hc => by
          have := Finset.mem_range.mp hc
          interval_cases c <;> dsimp only [chunkUpper] <;> norm_num
        rw [← ENNReal.ofReal_sum_of_nonneg hSumNonneg]
        have hSum11 : (∑ c ∈ Finset.range 11, ((chunkUpper (c + 1) : ℚ) : ℝ)) ≤ 15 := by
          norm_num [Finset.sum_range_succ, chunkUpper]
        exact (ENNReal.ofReal_le_ofReal hSum11).trans (by norm_num)
      have hRest : (∑ r ∈ Finset.range (Q - 11 * B),
          ∫⁻ ω : List Digest32, (2 : ℝ≥0∞) ^ listDupCount (ω.take (11 * B + r)) ∂𝒟[sampleList (Ans := Digest32) N_max]) ≤
          3 * ((Q - 11 * B : Nat) : ℝ≥0∞) := by
        calc _ ≤ ∑ _r ∈ Finset.range (Q - 11 * B), (3 : ℝ≥0∞) := by
              refine Finset.sum_le_sum fun r hr => ?_
              have hltQ : 11 * B + r < Q := by have := Finset.mem_range.mp hr; omega
              exact (hTake _ (Finset.mem_range.mpr hltQ)).trans
                (prod_one_add_div_two_pow_256_le_three (by omega))
          _ = 3 * ((Q - 11 * B : Nat) : ℝ≥0∞) := by
              rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_comm]
      rw [hSplitQ]
      refine (add_le_add (add_le_add hFirst11 hRest) hEnd3).trans ?_
      have hNat : 15 * B + 3 * (Q - 11 * B) + 3 ≤ 2 * (Q + 1) := by
        have hQB : Q < 14 * B := by dsimp only [B]; omega
        have h11B : 11 * B < Q := by omega
        have hB1 : 1 ≤ B := by
          dsimp only [B]; have := Nat.one_le_pow 121 2 (by norm_num); omega
        omega
      calc 15 * (B : ℝ≥0∞) + 3 * ((Q - 11 * B : Nat) : ℝ≥0∞) + 3
          = ((15 * B + 3 * (Q - 11 * B) + 3 : Nat) : ℝ≥0∞) := by push_cast; ring
        _ ≤ ((2 * (Q + 1) : Nat) : ℝ≥0∞) := by exact_mod_cast hNat
        _ = 2 * (Q + 1 : ℝ≥0∞) := by push_cast; ring

lemma lintegral_two_pow_listDupCount_tail_le (pref : List Digest32) (m : Nat) :
    letI : MeasurableSpace (List Digest32) := ⊤
    (∫⁻ tail : List Digest32, (2 : ℝ≥0∞) ^ listDupCount (pref ++ tail)
      ∂𝒟[sampleList (Ans := Digest32) m]) ≤
    (2 : ℝ≥0∞) ^ listDupCount pref *
      ∏ t ∈ Finset.range m, (1 + ((pref.length + t : Nat) : ℝ≥0∞) / (2 ^ 256 : ℝ≥0∞)) := by
  let : MeasurableSpace (List Digest32) := ⊤
  let : MeasurableSpace Digest32 := ⊤
  induction m with
  | zero =>
      simp [sampleList, evalDist_pure]
  | succ m ih =>
      rw [Finset.prod_range_succ]
      have hSplit := evalDistEq_sampleList_add (Ans := Digest32) m 1
      rw [hSplit.evalDist_eq, lintegral_evalDist_bind_of_discrete _ _ Measurable.of_discrete]
      have hStep : ∀ tl ∈ support (sampleList (Ans := Digest32) m),
          (∫⁻ z : List Digest32, (2 : ℝ≥0∞) ^ listDupCount (pref ++ z)
            ∂𝒟[(sampleList (Ans := Digest32) 1 >>= fun d1 => pure (tl ++ d1))]) ≤
          (2 : ℝ≥0∞) ^ listDupCount (pref ++ tl) *
            (1 + ((pref.length + m : Nat) : ℝ≥0∞) / (2 ^ 256 : ℝ≥0∞)) := by
        intro tl htl
        have hTLen : tl.length = m := length_of_mem_support_sampleList m tl htl
        rw [lintegral_evalDist_bind_of_discrete _ _ Measurable.of_discrete]
        have h1 : sampleList (Ans := Digest32) 1 = ((fun d : Digest32 => [d]) <$> ($ᵗ Digest32 : ProbComp Digest32)) := by
          simp [sampleList, map_eq_bind_pure_comp]
        rw [h1, lintegral_evalDist_map_of_discrete]
        have hPt : ∀ d : Digest32,
            (∫⁻ z : List Digest32, (2 : ℝ≥0∞) ^ listDupCount (pref ++ z)
              ∂𝒟[(pure (tl ++ [d]) : ProbComp (List Digest32))]) =
            (2 : ℝ≥0∞) ^ listDupCount (pref ++ tl) * (1 + if d ∈ (pref ++ tl).toFinset then (1 : ℝ≥0∞) else 0) := fun d => by
          rw [evalDist_pure, MeasureTheory.lintegral_dirac' _ Measurable.of_discrete,
            ← List.append_assoc, listDupCount_snoc]
          simp only [List.mem_toFinset]
          split_ifs
          · rw [pow_succ]; ring
          · simp
        simp_rw [hPt]
        rw [MeasureTheory.lintegral_const_mul _ Measurable.of_discrete,
          MeasureTheory.lintegral_add_left measurable_const, MeasureTheory.lintegral_const,
          evalDist_apply_univ_eq_one, mul_one, lintegral_uniformDigest32_mem_finset]
        gcongr
        have hLe : (pref ++ tl).toFinset.card ≤ pref.length + m :=
          (List.toFinset_card_le (pref ++ tl)).trans (by simp [hTLen])
        exact_mod_cast hLe
      refine (MeasureTheory.lintegral_mono_ae
        (evalDist.ae_of_forall_mem_support _ _ MeasurableSet.of_discrete hStep)).trans ?_
      rw [MeasureTheory.lintegral_mul_const _ Measurable.of_discrete]
      calc (∫⁻ tl : List Digest32, (2 : ℝ≥0∞) ^ listDupCount (pref ++ tl) ∂𝒟[sampleList (Ans := Digest32) m]) *
            (1 + ((pref.length + m : Nat) : ℝ≥0∞) / (2 ^ 256 : ℝ≥0∞))
          ≤ ((2 : ℝ≥0∞) ^ listDupCount pref *
              ∏ t ∈ Finset.range m, (1 + ((pref.length + t : Nat) : ℝ≥0∞) / (2 ^ 256 : ℝ≥0∞))) *
            (1 + ((pref.length + m : Nat) : ℝ≥0∞) / (2 ^ 256 : ℝ≥0∞)) := by gcongr
        _ = _ := by ring

/-- Pair-weighted `2 ^ listDupCount` expectation bound for pre-sample Case 3b (`S_hit`). -/
lemma lintegral_two_pow_listDupCount_mul_pair_le {N : Nat} (hN : N < 182 * 2 ^ 121)
    (P : Digest32 → Digest32 → Bool) (p : ℝ≥0∞)
    (hP : ∀ d1 : Digest32, Pr{let d2 ← ($ᵗ Digest32 : ProbComp Digest32)}[P d1 d2 = true] ≤ p)
    (e1 e2 : Nat) (h12 : e1 < e2) (h2 : e2 < N) :
    letI : MeasurableSpace (List Digest32) := ⊤
    (∫⁻ ω : List Digest32,
      (2 : ℝ≥0∞) ^ listDupCount ω *
        (if P (ω.getD e1 default) (ω.getD e2 default) = true then 1 else 0)
      ∂𝒟[sampleList (Ans := Digest32) N]) ≤ 6 * p := by
  let : MeasurableSpace (List Digest32) := ⊤
  let : MeasurableSpace Digest32 := ⊤
  rw [lintegral_sampleList_split e2 (Nat.le_of_lt h2)]
  have hTailSplit : ∀ pref ∈ support (sampleList (Ans := Digest32) e2),
      (∫⁻ tail : List Digest32,
        (2 : ℝ≥0∞) ^ listDupCount (pref ++ tail) *
          (if P ((pref ++ tail).getD e1 default) ((pref ++ tail).getD e2 default) = true then 1 else 0)
        ∂𝒟[sampleList (Ans := Digest32) (N - e2)]) ≤
      (2 : ℝ≥0∞) ^ listDupCount pref * (2 * p *
        ∏ t ∈ Finset.range (N - (e2 + 1)), (1 + ((e2 + 1 + t : Nat) : ℝ≥0∞) / (2 ^ 256 : ℝ≥0∞))) := by
    intro pref hpref
    have hPLen : pref.length = e2 := length_of_mem_support_sampleList e2 pref hpref
    have hPos : 1 ≤ N - e2 := by omega
    rw [lintegral_sampleList_split 1 hPos]
    have h1 : sampleList (Ans := Digest32) 1 = ((fun d : Digest32 => [d]) <$> ($ᵗ Digest32 : ProbComp Digest32)) := by
      simp [sampleList, map_eq_bind_pure_comp]
    rw [h1, lintegral_evalDist_map_of_discrete]
    have hD2 : ∀ d2 : Digest32,
        (∫⁻ rest : List Digest32,
          (2 : ℝ≥0∞) ^ listDupCount (pref ++ ([d2] ++ rest)) *
            (if P ((pref ++ ([d2] ++ rest)).getD e1 default) ((pref ++ ([d2] ++ rest)).getD e2 default) = true then 1 else 0)
          ∂𝒟[sampleList (Ans := Digest32) (N - e2 - 1)]) ≤
        (if P (pref.getD e1 default) d2 = true then 1 else 0) *
          (2 * (2 : ℝ≥0∞) ^ listDupCount pref *
            ∏ t ∈ Finset.range (N - (e2 + 1)), (1 + ((e2 + 1 + t : Nat) : ℝ≥0∞) / (2 ^ 256 : ℝ≥0∞))) := by
      intro d2
      have hSubEq : N - e2 - 1 = N - (e2 + 1) := by omega
      rw [hSubEq]
      have hPt : ∀ rest : List Digest32,
          (2 : ℝ≥0∞) ^ listDupCount (pref ++ ([d2] ++ rest)) *
            (if P ((pref ++ ([d2] ++ rest)).getD e1 default) ((pref ++ ([d2] ++ rest)).getD e2 default) = true then 1 else 0) =
          (if P (pref.getD e1 default) d2 = true then 1 else 0) *
            (2 : ℝ≥0∞) ^ listDupCount ((pref ++ [d2]) ++ rest) := fun rest => by
        have hg1 : (pref ++ ([d2] ++ rest)).getD e1 default = pref.getD e1 default := by
          simp [List.getD_eq_getElem?_getD, List.getElem?_append_left (hPLen.symm ▸ h12)]
        have hg2 : (pref ++ ([d2] ++ rest)).getD e2 default = d2 := by
          simp [List.getD_eq_getElem?_getD, hPLen]
        rw [hg1, hg2, List.append_assoc, mul_comm]
      simp_rw [hPt]
      rw [MeasureTheory.lintegral_const_mul _ Measurable.of_discrete]
      gcongr
      have hT := lintegral_two_pow_listDupCount_tail_le (pref ++ [d2]) (N - (e2 + 1))
      have hLen1 : (pref ++ [d2]).length = e2 + 1 := by simp [hPLen]
      rw [hLen1] at hT
      refine hT.trans ?_
      have hDup2 : (2 : ℝ≥0∞) ^ listDupCount (pref ++ [d2]) ≤ 2 * (2 : ℝ≥0∞) ^ listDupCount pref := by
        rw [listDupCount_snoc]
        split_ifs
        · rw [pow_succ, mul_comm]
        · rw [add_zero]; exact le_mul_of_one_le_left' (by norm_num)
      gcongr
    refine (MeasureTheory.lintegral_mono hD2).trans ?_
    rw [MeasureTheory.lintegral_mul_const _ Measurable.of_discrete]
    have hInd : (fun d2 : Digest32 => if P (pref.getD e1 default) d2 = true then (1 : ℝ≥0∞) else 0) =
        Set.indicator {d2 : Digest32 | P (pref.getD e1 default) d2 = true} (fun _ => (1 : ℝ≥0∞)) := by
      ext d2; simp [Set.indicator]
    rw [hInd, MeasureTheory.lintegral_indicator_const MeasurableSet.of_discrete, one_mul,
      ← prEvent_eq_evalDist_of_discrete]
    calc Pr{let d2 ← ($ᵗ Digest32 : ProbComp Digest32)}[P (pref.getD e1 default) d2 = true] *
          (2 * (2 : ℝ≥0∞) ^ listDupCount pref *
            ∏ t ∈ Finset.range (N - (e2 + 1)), (1 + ((e2 + 1 + t : Nat) : ℝ≥0∞) / (2 ^ 256 : ℝ≥0∞)))
        ≤ p * (2 * (2 : ℝ≥0∞) ^ listDupCount pref *
            ∏ t ∈ Finset.range (N - (e2 + 1)), (1 + ((e2 + 1 + t : Nat) : ℝ≥0∞) / (2 ^ 256 : ℝ≥0∞))) := by
          gcongr; exact hP (pref.getD e1 default)
      _ = _ := by ring
  refine (MeasureTheory.lintegral_mono_ae
    (evalDist.ae_of_forall_mem_support _ _ MeasurableSet.of_discrete hTailSplit)).trans ?_
  rw [MeasureTheory.lintegral_mul_const _ Measurable.of_discrete]
  have hPref := lintegral_two_pow_listDupCount_le_prod e2
  have hProdSplit :
      (∏ t ∈ Finset.range e2, (1 + (t : ℝ≥0∞) / (2 ^ 256 : ℝ≥0∞))) *
      (∏ t ∈ Finset.range (N - (e2 + 1)), (1 + ((e2 + 1 + t : Nat) : ℝ≥0∞) / (2 ^ 256 : ℝ≥0∞))) ≤
      ∏ t ∈ Finset.range N, (1 + (t : ℝ≥0∞) / (2 ^ 256 : ℝ≥0∞)) := by
    have hAdd : N = e2 + 1 + (N - (e2 + 1)) := by omega
    conv_rhs => rw [hAdd, Finset.prod_range_add, Finset.prod_range_succ]
    have hGe1 : (1 : ℝ≥0∞) ≤ 1 + (e2 : ℝ≥0∞) / (2 ^ 256 : ℝ≥0∞) := le_self_add
    calc (∏ t ∈ Finset.range e2, (1 + (t : ℝ≥0∞) / (2 ^ 256 : ℝ≥0∞))) *
          (∏ t ∈ Finset.range (N - (e2 + 1)), (1 + ((e2 + 1 + t : Nat) : ℝ≥0∞) / (2 ^ 256 : ℝ≥0∞)))
        = ((∏ t ∈ Finset.range e2, (1 + (t : ℝ≥0∞) / (2 ^ 256 : ℝ≥0∞))) * 1) *
          (∏ t ∈ Finset.range (N - (e2 + 1)), (1 + ((e2 + 1 + t : Nat) : ℝ≥0∞) / (2 ^ 256 : ℝ≥0∞))) := by simp
      _ ≤ ((∏ t ∈ Finset.range e2, (1 + (t : ℝ≥0∞) / (2 ^ 256 : ℝ≥0∞))) *
            (1 + (e2 : ℝ≥0∞) / (2 ^ 256 : ℝ≥0∞))) *
          (∏ t ∈ Finset.range (N - (e2 + 1)), (1 + ((e2 + 1 + t : Nat) : ℝ≥0∞) / (2 ^ 256 : ℝ≥0∞))) := by gcongr
  calc (∫⁻ pref : List Digest32, (2 : ℝ≥0∞) ^ listDupCount pref ∂𝒟[sampleList (Ans := Digest32) e2]) *
        (2 * p * ∏ t ∈ Finset.range (N - (e2 + 1)), (1 + ((e2 + 1 + t : Nat) : ℝ≥0∞) / (2 ^ 256 : ℝ≥0∞)))
      ≤ (∏ t ∈ Finset.range e2, (1 + (t : ℝ≥0∞) / (2 ^ 256 : ℝ≥0∞))) *
        (2 * p * ∏ t ∈ Finset.range (N - (e2 + 1)), (1 + ((e2 + 1 + t : Nat) : ℝ≥0∞) / (2 ^ 256 : ℝ≥0∞))) := by gcongr
    _ = 2 * p * ((∏ t ∈ Finset.range e2, (1 + (t : ℝ≥0∞) / (2 ^ 256 : ℝ≥0∞))) *
        (∏ t ∈ Finset.range (N - (e2 + 1)), (1 + ((e2 + 1 + t : Nat) : ℝ≥0∞) / (2 ^ 256 : ℝ≥0∞)))) := by ring
    _ ≤ 2 * p * (∏ t ∈ Finset.range N, (1 + (t : ℝ≥0∞) / (2 ^ 256 : ℝ≥0∞))) := by gcongr
    _ ≤ 2 * p * 3 := by gcongr; exact prod_one_add_div_two_pow_256_le_three hN
    _ = 6 * p := by ring

/-- A slot extractor `slotOf : Stage4View Proj → Option Nat` is unique after the prover's queries
if for every tape `ω`, at most one index `j ≥ qp(ω)` can appear as `slotOf v = some j` for any
continuation `ω.take j ++ tail`. -/
def SlotUniqueAfterProver {POut Full Proj : Type}
    (detProver : OracleComp Sha256ROSpec POut)
    (verif : POut → OracleComp Sha256ROSpec (Option (Full × Proj × List ByteArray)))
    (slotOf : Stage4View Proj → Option Nat) : Prop :=
  ∀ (ω : List Digest32) (j1 j2 : Nat) (tail1 tail2 : List Digest32) (v1 v2 : Stage4View Proj),
    let qp := (detEval (fun _ d => d) default ω detProver ∅ (fun _ => none) #[]).2.2.2.size
    qp ≤ j1 → qp ≤ j2 → j1 < ω.length → j2 < ω.length →
    runView (detProver >>= verif) (ω.take j1 ++ tail1) = some v1 → slotOf v1 = some j1 →
    runView (detProver >>= verif) (ω.take j2 ++ tail2) = some v2 → slotOf v2 = some j2 →
    j1 = j2

/-- At every `(b, pref)` (`pref.length = b`), at most `M pref` distinct keys with `slotOfKey key = b`
can appear on extensions `pref ++ tail` satisfying `ok key v = true`. -/
def KeyMultiplicityBound {Full Proj Key : Type}
    (progDet : OracleComp Sha256ROSpec (Option (Full × Proj × List ByteArray)))
    (ok : Key → Stage4View Proj → Bool)
    (slotOfKey : Key → Nat)
    (M : List Digest32 → Nat) : Prop :=
  ∀ (b : Nat) (pref : List Digest32), pref.length = b →
    ∃ S : Finset Key, S.card ≤ M pref ∧
      ∀ (key : Key) (tail : List Digest32) (v : Stage4View Proj),
        runView progDet (pref ++ tail) = some v → ok key v = true →
        slotOfKey key = b → key ∈ S

lemma keyMultiplicityBound_nat {Full Proj : Type}
    (progDet : OracleComp Sha256ROSpec (Option (Full × Proj × List ByteArray)))
    (ok : Nat → Stage4View Proj → Bool) :
    KeyMultiplicityBound progDet ok id (fun _ => 1) := by
  intro b _ _
  refine ⟨{b}, by simp, fun key _ _ _ _ hSlot => ?_⟩
  simpa using hSlot

/-- Generic backward-ratchet-chain multiplicity bound: whenever `ok ch v = true` implies `ch` has
fixed length `m + 2`, ends at `b`, is strictly increasing, and each consecutive pair `(ch[i], ch[i+1])`
is a ratchet edge `(q_i, q_{i+1})` with `ratchetSeedOf q_{i+1} = some (ω.getD ch[i] default)`,
at most `2 ^ listDupCount pref` distinct chains `ch` can end at `(b, pref)`. -/
lemma keyMultiplicityBound_of_backwardRatchetChain {Full Proj : Type}
    (progDet : OracleComp Sha256ROSpec (Option (Full × Proj × List ByteArray)))
    (ok : List Nat → Stage4View Proj → Bool) (m : Nat)
    (hChain : ∀ (ω : List Digest32) (ch : List Nat) (v : Stage4View Proj),
      runView progDet ω = some v → ok ch v = true →
      ∃ hLen : ch.length = m + 2,
      (∀ (i : Nat) (hi : i + 1 < ch.length), ch[i] < ch[i + 1]) ∧
      ∃ qs : Fin (m + 2) → ByteArray,
        (∀ i : Fin (m + 2),
          (detEval (fun _ d => d) default ω progDet ∅ (fun _ => none) #[]).2.2.1 (qs i) =
            some (ch[i.val]'(by rw [hLen]; exact i.isLt))) ∧
        (∀ (i : Nat) (hi : i + 1 < m + 2),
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
    have hC0 := hChain (pref ++ tail0) ch0 v0 hr0 hok0
    rcases hC0 with ⟨hLen0, hInc0, qs0, hB0, hStep0⟩
    have hLastIdx0 : ch0[m + 1]'(by omega) = b := by
      have hgl := list_getLastD_eq_getElem ch0 0 (by omega)
      simpa [hLen0] using hgl.symm.trans hlast0
    have hndB : nextDigest b = some ((pref ++ tail0).getD (ch0[m]'(by omega)) default) := by
      rw [hNextEq b tail0 (qs0 ⟨m + 1, by omega⟩) le_rfl (hLastIdx0 ▸ hB0 ⟨m + 1, by omega⟩)]
      exact hStep0 m (by omega)
    let d_top : Digest32 := (pref ++ tail0).getD (ch0[m]'(by omega)) default
    let allCand : Finset (List Nat) :=
      Finset.univ.image (fun f : Fin (m + 2) → Fin (b + 1) => (List.finRange (m + 2)).map (fun i => (f i).val))
    let S : Finset (List Nat) := allCand.filter (fun ch =>
      ∃ (tail : List Digest32) (v : Stage4View Proj),
        runView progDet (pref ++ tail) = some v ∧ ok ch v = true ∧ ch.getLastD 0 = b)
    have hMemS : ∀ (ch : List Nat) (tail : List Digest32) (v : Stage4View Proj),
        runView progDet (pref ++ tail) = some v → ok ch v = true → ch.getLastD 0 = b → ch ∈ S := by
      intro ch tail v hr hok hlast
      rcases hChain (pref ++ tail) ch v hr hok with ⟨hLen, hInc, _, _, _⟩
      have hStrict : ∀ (i j : Nat) (hi : i < ch.length) (hj : j < ch.length), i < j → ch[i] < ch[j] := by
        intro i j hi hj hij
        obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_lt hij
        induction d with
        | zero => exact hInc i hj
        | succ d ihd => exact lt_trans (ihd (by omega) (by omega)) (hInc (i + d + 1) hj)
      have hLastIdx : ch[m + 1]'(by omega) = b := by
        have hgl := list_getLastD_eq_getElem ch 0 (by omega)
        simpa [hLen] using hgl.symm.trans hlast
      have hLeB : ∀ i : Fin (m + 2), ch[i.val]'(by rw [hLen]; exact i.isLt) ≤ b := fun i => by
        by_cases hlt : i.val < m + 1
        · exact Nat.le_of_lt (hLastIdx ▸ hStrict i.val (m + 1) (by rw [hLen]; exact i.isLt) (by omega) hlt)
        · have heq : i.val = m + 1 := by have := i.isLt; omega
          simpa [heq] using le_of_eq hLastIdx
      refine Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨fun i => ⟨ch[i.val]'(by rw [hLen]; exact i.isLt), by have := hLeB i; omega⟩,
        Finset.mem_univ _, ?_⟩, tail, v, hr, hok, hlast⟩
      refine List.ext_getElem (by simp [hLen]) fun i hi1 hi2 => by simp
    refine ⟨S, ?_, hMemS⟩
    let revTail : List Nat → List Nat := fun ch => ch.reverse.tail
    have hInj : Set.InjOn revTail (S : Set (List Nat)) := by
      intro ch1 h1 ch2 h2 hEq
      rcases (Finset.mem_filter.mp h1).2 with ⟨tl1, v1, hr1, hok1, hlast1⟩
      rcases (Finset.mem_filter.mp h2).2 with ⟨tl2, v2, hr2, hok2, hlast2⟩
      have hL1 := (hChain _ _ _ hr1 hok1).1
      have hL2 := (hChain _ _ _ hr2 hok2).1
      have hHeadEq : ∀ (ch : List Nat), ch.length = m + 2 → ch.getLastD 0 = b →
          ch.reverse = b :: ch.reverse.tail := fun ch hL hlast => by
        cases hrev : ch.reverse with
        | nil => have := congrArg List.length hrev; simp [hL] at this
        | cons hd rest =>
            simp only [List.tail_cons]
            congr 1
            exact (list_getLastD_eq_head_reverse ch 0 hd rest hrev).symm.trans hlast
      have hRevEq : ch1.reverse = ch2.reverse := by
        rw [hHeadEq ch1 hL1 hlast1, hHeadEq ch2 hL2 hlast2]
        exact congrArg (b :: ·) hEq
      exact List.reverse_injective hRevEq
    rw [← Finset.card_image_of_injOn hInj]
    refine descChain_card_le b pref hPrefLen nextDigest m d_top (S.image revTail) ?_
    intro lr hlr
    rcases Finset.mem_image.mp hlr with ⟨ch, hch, rfl⟩
    rcases (Finset.mem_filter.mp hch).2 with ⟨tail, v, hr, hok, hlast⟩
    rcases hChain (pref ++ tail) ch v hr hok with ⟨hLen, hInc, qs, hB, hStep⟩
    have hLastIdx : ch[m + 1]'(by omega) = b := by
      have hgl := list_getLastD_eq_getElem ch 0 (by omega)
      simpa [hLen] using hgl.symm.trans hlast
    have hStrict : ∀ (i j : Nat) (hi : i < ch.length) (hj : j < ch.length), i < j → ch[i] < ch[j] := by
      intro i j hi hj hij
      obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_lt hij
      induction d with
      | zero => exact hInc i hj
      | succ d ihd => exact lt_trans (ihd (by omega) (by omega)) (hInc (i + d + 1) hj)
    have hRevTailLen : (revTail ch).length = m + 1 := by simp [revTail, hLen]
    have hRevTailGet : ∀ (r : Nat) (hr' : r < m + 1),
        (revTail ch)[r]'(by rw [hRevTailLen]; exact hr') = ch[m - r]'(by omega) := fun r hr' => by
      have h1 : (revTail ch)[r]'(by rw [hRevTailLen]; exact hr') =
          ch.reverse[r + 1]'(by simp [hLen]; omega) := by
        dsimp only [revTail]
        exact List.getElem_tail (l := ch.reverse) (i := r) (h := by simp [hLen]; omega)
      rw [h1, List.getElem_reverse]
      congr 1; omega
    have hHead : (revTail ch).headD 0 = ch[m]'(by omega) := by
      cases hrt : revTail ch with
      | nil => have := congrArg List.length hrt; simp [hRevTailLen] at this
      | cons a rest =>
          have h0 := hRevTailGet 0 (by omega)
          simp only [hrt, List.getElem_cons_zero, Nat.sub_zero] at h0
          simpa [List.headD_cons] using h0
    have hHeadLt : ch[m]'(by omega) < b := hLastIdx ▸ hInc m (by omega)
    have hHeadGet : pref[ch[m]'(by omega)]? = some d_top := by
      have h1 : nextDigest b = some ((pref ++ tail).getD (ch[m]'(by omega)) default) := by
        rw [hNextEq b tail (qs ⟨m + 1, by omega⟩) le_rfl (hLastIdx ▸ hB ⟨m + 1, by omega⟩)]
        exact hStep m (by omega)
      have h2 : (pref ++ tail).getD (ch[m]'(by omega)) default = d_top := Option.some.inj (h1.symm.trans hndB)
      have h3 : pref[ch[m]'(by omega)]? = some ((pref ++ tail).getD (ch[m]'(by omega)) default) := by
        have hltP : ch[m]'(by omega) < pref.length := by omega
        rw [List.getD_eq_getElem?_getD, List.getElem?_append_left hltP, List.getElem?_eq_getElem hltP]
        rfl
      exact h3.trans (congrArg some h2)
    have hDesc : ∀ (r : Nat) (hr' : r ≤ m + 1),
        IsDescChain pref nextDigest ((revTail ch).drop r) := by
      intro r hr'
      have hsub : m + 1 - r ≤ m + 1 := Nat.sub_le _ _
      generalize hrem : m + 1 - r = rem
      induction rem generalizing r with
      | zero =>
          have hEmpty : (revTail ch).drop r = [] := List.drop_eq_nil_of_le (by omega)
          rw [hEmpty]; trivial
      | succ rem ihr =>
          cases rem with
          | zero =>
              have hLen1 : ((revTail ch).drop r).length = 1 := by simp [hRevTailLen]; omega
              cases hdp : (revTail ch).drop r with
              | nil => simp [hdp] at hLen1
              | cons a tl =>
                  cases tl with
                  | nil => trivial
                  | cons _ _ => simp [hdp] at hLen1
          | succ rem' =>
              have hr1 : r < (revTail ch).length := by omega
              have hr2 : r + 1 < (revTail ch).length := by omega
              have hDrop1 : (revTail ch).drop r = (revTail ch)[r]'hr1 :: (revTail ch).drop (r + 1) :=
                List.drop_eq_getElem_cons hr1
              have hDrop2 : (revTail ch).drop (r + 1) = (revTail ch)[r + 1]'hr2 :: (revTail ch).drop (r + 2) :=
                List.drop_eq_getElem_cons hr2
              rw [hDrop1, hDrop2]
              refine ⟨?_, ?_, ?_⟩
              · rw [hRevTailGet r (by omega), hRevTailGet (r + 1) (by omega)]
                have hidx : m - (r + 1) + 1 = m - r := by omega
                simpa [hidx] using hInc (m - (r + 1)) (by omega)
              · rw [hRevTailGet r (by omega), hRevTailGet (r + 1) (by omega)]
                have hHiLt : ch[m - r]'(by omega) < b :=
                  hLastIdx ▸ hStrict (m - r) (m + 1) (by omega) (by omega) (by omega)
                have hLoLt : ch[m - (r + 1)]'(by omega) < pref.length := by
                  have := hStrict (m - (r + 1)) (m + 1) (by omega) (by omega) (by omega)
                  omega
                have hidx : m - (r + 1) + 1 = m - r := by omega
                have hEqNd := hNextEq (ch[m - r]'(by omega)) tail (qs ⟨m - r, by omega⟩) (Nat.le_of_lt hHiLt)
                  (hB ⟨m - r, by omega⟩)
                rw [hEqNd]
                have hSt := hStep (m - (r + 1)) (by omega)
                have hEqQ : qs ⟨m - r, by omega⟩ = qs ⟨m - (r + 1) + 1, by omega⟩ :=
                  congrArg qs (Fin.ext (by dsimp only; omega))
                rw [hEqQ, hSt]
                rw [List.getD_eq_getElem?_getD, List.getElem?_append_left hLoLt, List.getElem?_eq_getElem hLoLt]
                rfl
              · rw [← hDrop2]
                exact ihr (r + 1) (by omega) (by omega) (by omega)
    refine ⟨hRevTailLen, hHead ▸ hHeadLt, hHead ▸ hHeadGet, ?_⟩
    simpa using hDesc 0 (Nat.zero_le _)
  · refine ⟨∅, by simp, fun key tail v hr hok hlast => False.elim (hEx ⟨key, tail, v, hr, hok, hlast⟩)⟩

lemma detEval_realized_size_le_of_isTotalQueryBound {ι Ans α : Type} [DecidableEq ι]
    {roSpec : OracleSpec ι} (projAns : (i : ι) → Ans → roSpec.Range i) (aDef : Ans)
    (tape : List Ans) (oa : OracleComp roSpec α) :
    ∀ (Q : Nat), OracleComp.IsTotalQueryBound oa Q →
    ∀ (cache : roSpec.QueryCache) (births : ι → Option Nat) (realized : Array Ans),
      (detEval projAns aDef tape oa cache births realized).2.2.2.size ≤ realized.size + Q := by
  induction oa using OracleComp.inductionOn with
  | pure x => intro Q _ _ _ realized; simp [detEval_pure]
  | query_bind q k ih =>
      intro Q hQ cache births realized
      rw [isTotalQueryBound_query_bind_iff] at hQ
      have hpos : 0 < Q := hQ.1
      rw [detEval_query_bind]
      cases hq : cache q with
      | some v => exact (ih v (Q - 1) (hQ.2 v) cache births realized).trans (by omega)
      | none =>
          refine (ih _ (Q - 1) (hQ.2 _) _ _ _).trans ?_
          rw [Array.size_push]; omega

/-- Key-indexed prefix sum bound under `SlotUniqueAfterProver` + `KeyMultiplicityBound`. -/
lemma sum_prefix_key_le_of_uniqueAfterProver {POut Full Proj Key : Type} [DecidableEq Key]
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
    (W : Key → List Digest32 → ℝ≥0∞) (C : ℝ≥0∞)
    (hBound : ∀ (key : Key) (pref : List Digest32),
      pref.length = slotOfKey key →
      (∃ tail v, runView (detProver >>= verif) (pref ++ tail) = some v ∧ ok key v = true) →
      W key pref ≤ C)
    (hZero : ∀ (key : Key) (pref : List Digest32),
      pref.length = slotOfKey key →
      ¬ (∃ tail v, runView (detProver >>= verif) (pref ++ tail) = some v ∧ ok key v = true) →
      W key pref = 0) :
    letI : MeasurableSpace (List Digest32) := ⊤
    ∑ key ∈ AllKeys,
      ∫⁻ pref : List Digest32, W key pref ∂𝒟[sampleList (Ans := Digest32) (slotOfKey key)] ≤
      C_mult * (Q + 1 : ℝ≥0∞) * C := by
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
      (((∑ t ∈ Finset.range Q, (M (ω.take t) : ℝ≥0∞)) + (M ω : ℝ≥0∞)) * C) := by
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
            have hlt := hAllLt key hIn
            exact ⟨⟨slotOfKey key, hlt⟩, ⟨tail, v, hr, hOkSlot key v hok⟩, ⟨hIn, tail, v, hr, hok⟩, rfl⟩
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
        have hlt := (Finset.mem_filter.mp hj).2
        exact Finset.mem_range.mpr (lt_of_lt_of_le hlt hqpLe)
      have hSgeLe : (∑ j ∈ Sge, M (ω.take j.val)) ≤ M ω := by
        calc (∑ j ∈ Sge, M (ω.take j.val))
            ≤ ∑ _j ∈ Sge, M ω := Finset.sum_le_sum fun j _ => hM_mono ω j.val
          _ = Sge.card * M ω := by simp [Finset.sum_const, smul_eq_mul]
          _ ≤ 1 * M ω := Nat.mul_le_mul_right _ hGeC
          _ = M ω := Nat.one_mul _
      rw [hFiber]
      exact (Finset.sum_le_sum hEach).trans (hSplit ▸ Nat.add_le_add hSltLe hSgeLe)
    have hEqSum : ∑ key ∈ AllKeys, W key (ω.take (slotOfKey key)) =
        ∑ key ∈ S_act, W key (ω.take (slotOfKey key)) := by
      symm
      refine Finset.sum_subset (Finset.filter_subset _ _) fun key hIn hNot => ?_
      have hlt := hAllLt key hIn
      exact hZero key _ (List.length_take_of_le (by omega)) (by simpa [S_act, hIn] using hNot)
    rw [hEqSum]
    calc ∑ key ∈ S_act, W key (ω.take (slotOfKey key))
        ≤ ∑ _key ∈ S_act, C := Finset.sum_le_sum fun key hkey => by
            have hIn := (Finset.mem_filter.mp hkey).1
            have hlt := hAllLt key hIn
            exact hBound key _ (List.length_take_of_le (by omega)) (Finset.mem_filter.mp hkey).2
      _ = (S_act.card : ℝ≥0∞) * C := by simp [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ((((∑ t ∈ Finset.range Q, M (ω.take t)) + M ω : Nat) : ℝ≥0∞)) * C := by gcongr
      _ = (((∑ t ∈ Finset.range Q, (M (ω.take t) : ℝ≥0∞)) + (M ω : ℝ≥0∞)) * C) := by push_cast; rfl
  calc (∫⁻ ω : List Digest32, ∑ key ∈ AllKeys, W key (ω.take (slotOfKey key))
          ∂𝒟[sampleList (Ans := Digest32) N_max])
      ≤ ∫⁻ ω : List Digest32, (((∑ t ∈ Finset.range Q, (M (ω.take t) : ℝ≥0∞)) + (M ω : ℝ≥0∞)) * C)
          ∂𝒟[sampleList (Ans := Digest32) N_max] :=
        MeasureTheory.lintegral_mono_ae
          (evalDist.ae_of_forall_mem_support _ _ MeasurableSet.of_discrete hPt)
    _ = ((∑ t ∈ Finset.range Q, ∫⁻ ω : List Digest32, (M (ω.take t) : ℝ≥0∞) ∂𝒟[sampleList (Ans := Digest32) N_max]) +
          (∫⁻ ω : List Digest32, (M ω : ℝ≥0∞) ∂𝒟[sampleList (Ans := Digest32) N_max])) * C := by
        rw [MeasureTheory.lintegral_mul_const _ Measurable.of_discrete,
          MeasureTheory.lintegral_add_left Measurable.of_discrete,
          MeasureTheory.lintegral_finsetSum _ fun _ _ => Measurable.of_discrete]
    _ ≤ C_mult * (Q + 1 : ℝ≥0∞) * C := mul_le_mul_of_nonneg_right hM_int bot_le

lemma sum_prefix_le_of_uniqueAfterProver {POut Full Proj : Type}
    {detProver : OracleComp Sha256ROSpec POut}
    {verif : POut → OracleComp Sha256ROSpec (Option (Full × Proj × List ByteArray))}
    {Q N_max : Nat}
    (hQ : OracleComp.IsTotalQueryBound detProver Q)
    {slotOf : Stage4View Proj → Option Nat}
    (hUniq : SlotUniqueAfterProver detProver verif slotOf)
    (W : Fin N_max → List Digest32 → ℝ≥0∞) (C : ℝ≥0∞)
    (hBound : ∀ (j : Fin N_max) (pref : List Digest32),
      pref.length = j.val →
      (∃ tail v, runView (detProver >>= verif) (pref ++ tail) = some v ∧ slotOf v = some j.val) →
      W j pref ≤ C)
    (hZero : ∀ (j : Fin N_max) (pref : List Digest32),
      pref.length = j.val →
      ¬ (∃ tail v, runView (detProver >>= verif) (pref ++ tail) = some v ∧ slotOf v = some j.val) →
      W j pref = 0) :
    letI : MeasurableSpace (List Digest32) := ⊤
    ∑ j : Fin N_max, ∫⁻ pref : List Digest32, W j pref ∂𝒟[sampleList (Ans := Digest32) j.val] ≤
      (Q + 1 : ℝ≥0∞) * C := by
  classical
  let : MeasurableSpace (List Digest32) := ⊤
  let okN : Nat → Stage4View Proj → Bool := fun b v => decide (slotOf v = some b)
  have hOkS : ∀ b v, okN b v = true → slotOf v = some b := fun b v h => by simpa [okN] using h
  let W' : Nat → List Digest32 → ℝ≥0∞ := fun b pref =>
    if h : b < N_max then W ⟨b, h⟩ pref else 0
  have hMain := sum_prefix_key_le_of_uniqueAfterProver hQ hUniq id okN hOkS (fun _ => 1)
    (keyMultiplicityBound_nat (detProver >>= verif) okN) (fun _ _ => le_rfl) 1
    (by simp [MeasureTheory.lintegral_const, Finset.sum_const])
    (Finset.range N_max) (fun _ h => Finset.mem_range.mp h) W' C
    (fun b pref hLen ⟨tail, v, hr, hok⟩ => by
      dsimp only [W']; split_ifs with hlt
      · exact hBound ⟨b, hlt⟩ pref hLen ⟨tail, v, hr, hOkS b v hok⟩
      · exact bot_le)
    (fun b pref hLen hNo => by
      dsimp only [W']; split_ifs with hlt
      · exact hZero ⟨b, hlt⟩ pref hLen (fun ⟨tail, v, hr, hs⟩ => hNo ⟨tail, v, hr, by simp [okN, hs]⟩)
      · rfl)
  rw [one_mul] at hMain
  refine le_trans (le_of_eq ?_) hMain
  dsimp only [id]
  rw [← Fin.sum_univ_eq_sum_range (fun b => ∫⁻ pref : List Digest32, W' b pref ∂𝒟[sampleList (Ans := Digest32) b]) N_max]
  refine Finset.sum_congr rfl fun j _ => by simp [W', j.isLt]

lemma ack_firstSuccess_cost_key_le {POut Full Proj Key α : Type} [DecidableEq Key]
    {detProver : OracleComp Sha256ROSpec POut}
    {verif : POut → OracleComp Sha256ROSpec (Option (Full × Proj × List ByteArray))}
    {Q N_max : Nat}
    (hQ : OracleComp.IsTotalQueryBound detProver Q)
    (hQG : OracleComp.IsTotalQueryBound (detProver >>= verif) N_max)
    {slotOf : Stage4View Proj → Option Nat}
    (hUniq : SlotUniqueAfterProver detProver verif slotOf)
    (keyOf : Stage4View Proj → Key)
    (slotOfKey : Key → Nat)
    (ok : Key → Stage4View Proj → Bool)
    (hOkKey : ∀ key v, ok key v = true → keyOf v = key)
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
    (cont : Stage4View Proj → OracleComp (unifSpec + InternalSeededRerunSpec Digest32 Proj) (Option α))
    (B : Nat) :
    letI : MeasurableSpace (List Digest32) := ⊤
    let progDet := detProver >>= verif
    (∫⁻ ω : List Digest32,
      (match runView progDet ω with
       | none => 0
       | some v0 =>
           let key := keyOf v0
           let b := slotOfKey key
           if ok key v0 = true ∧ b < v0.2.2.length then
             Pr{let x ← evalPureRew progDet N_max (cont v0)}[x.1.isSome] *
               Rewinding.expectedCalls (evalPureRew progDet N_max
                 (firstSuccessRun (stage4RerunAt (v0.2.2.take b) (ok key) cont) B))
           else 0)
      ∂𝒟[sampleList (Ans := Digest32) N_max]) ≤
      C_mult * (Q + 1 : ℝ≥0∞) +
        ∫⁻ ω : List Digest32,
          (match runView progDet ω with
           | none => 0
           | some v0 => Rewinding.expectedCalls (evalPureRew progDet N_max (cont v0)))
          ∂𝒟[sampleList (Ans := Digest32) N_max] := by
  classical
  let : MeasurableSpace (List Digest32) := ⊤
  let : MeasurableSpace (Option α × Nat) := ⊤
  set progDet := detProver >>= verif
  let AllKeys : Finset Key :=
    ((sampleList_finite_support N_max).toFinset.biUnion fun ω =>
      match runView progDet ω with
      | none => ∅
      | some v0 => if slotOfKey (keyOf v0) < N_max then {keyOf v0} else ∅)
  have hAllLt : ∀ key ∈ AllKeys, slotOfKey key < N_max := fun key hkey => by
    rcases Finset.mem_biUnion.mp hkey with ⟨ω, _, hmem⟩
    cases hR : runView progDet ω with
    | none => simp [hR] at hmem
    | some v0 =>
        simp only [hR] at hmem
        split_ifs at hmem with hlt
        · simp only [Finset.mem_singleton] at hmem; subst hmem; exact hlt
        · simp at hmem
  let trialAt : Key → List Digest32 → ProbComp (Option α × Nat) := fun key pref =>
    evalPureRew progDet N_max (stage4RerunAt pref (ok key) cont)
  let I_cont : Key → List Digest32 → ℝ≥0∞ := fun key pref =>
    ∫⁻ tail : List Digest32,
      (match runView progDet (pref ++ tail) with
       | none => 0
       | some v' => if ok key v' = true then Rewinding.expectedCalls (evalPureRew progDet N_max (cont v')) else 0)
      ∂𝒟[sampleList (Ans := Digest32) (N_max - slotOfKey key)]
  let W_one : Key → List Digest32 → ℝ≥0∞ := fun key pref =>
    if ∃ tail v, runView progDet (pref ++ tail) = some v ∧ ok key v = true then 1 else 0
  have hPtSplit : ∀ ω ∈ support (sampleList (Ans := Digest32) N_max),
      (match runView progDet ω with
       | none => 0
       | some v0 =>
           let key := keyOf v0
           let b := slotOfKey key
           if ok key v0 = true ∧ b < v0.2.2.length then
             Pr{let x ← evalPureRew progDet N_max (cont v0)}[x.1.isSome] *
               Rewinding.expectedCalls (evalPureRew progDet N_max
                 (firstSuccessRun (stage4RerunAt (v0.2.2.take b) (ok key) cont) B))
           else 0) ≤
      ∑ key ∈ AllKeys,
        (match runView progDet ω with
         | none => 0
         | some v0 =>
             if ok key v0 = true then
               Pr{let x ← evalPureRew progDet N_max (cont v0)}[x.1.isSome] *
                 Rewinding.expectedCalls (attemptRun (trialAt key (ω.take (slotOfKey key))) B)
             else 0) := by
    intro ω hω
    have hLen : ω.length = N_max := length_of_mem_support_sampleList N_max ω hω
    cases hRun : runView progDet ω with
    | none => simp
    | some v0 =>
        dsimp only
        split_ifs with hCond
        · rcases hCond with ⟨hOk0, hLtV⟩
          have hTake := runView_ans_take_eq progDet hQG hLen hRun
          have hLtN : slotOfKey (keyOf v0) < N_max := lt_of_lt_of_le hLtV hTake.1
          have hInAll : keyOf v0 ∈ AllKeys := by
            refine Finset.mem_biUnion.mpr ⟨ω, (Set.Finite.mem_toFinset _).mpr hω, ?_⟩
            simp [hRun, hLtN]
          refine le_trans ?_ (Finset.single_le_sum (fun _ _ => bot_le) hInAll)
          rw [ite_eq_left hOk0, hTake.2 (slotOfKey (keyOf v0)) (Nat.le_of_lt hLtV), evalPureRew_firstSuccess]
        · exact bot_le
  have hPerPref : ∀ key ∈ AllKeys, ∀ (pref : List Digest32),
      pref ∈ support (sampleList (Ans := Digest32) (slotOfKey key)) →
      (∫⁻ tail : List Digest32,
        (match runView progDet (pref ++ tail) with
         | none => 0
         | some v0 =>
             if ok key v0 = true then
               Pr{let x ← evalPureRew progDet N_max (cont v0)}[x.1.isSome] *
                 Rewinding.expectedCalls (attemptRun (trialAt key ((pref ++ tail).take (slotOfKey key))) B)
             else 0)
        ∂𝒟[sampleList (Ans := Digest32) (N_max - slotOfKey key)]) ≤
      W_one key pref + I_cont key pref := by
    intro key hkey pref hPref
    have hPrefLen : pref.length = slotOfKey key := length_of_mem_support_sampleList (slotOfKey key) pref hPref
    simp_rw [List.take_left' hPrefLen]
    have hPull :
        (∫⁻ tail : List Digest32,
          (match runView progDet (pref ++ tail) with
           | none => 0
           | some v0 =>
               if ok key v0 = true then
                 Pr{let x ← evalPureRew progDet N_max (cont v0)}[x.1.isSome] *
                   Rewinding.expectedCalls (attemptRun (trialAt key pref) B)
               else 0)
          ∂𝒟[sampleList (Ans := Digest32) (N_max - slotOfKey key)]) =
        (∫⁻ tail : List Digest32,
          (match runView progDet (pref ++ tail) with
           | none => 0
           | some v0 =>
               if ok key v0 = true then Pr{let x ← evalPureRew progDet N_max (cont v0)}[x.1.isSome] else 0)
          ∂𝒟[sampleList (Ans := Digest32) (N_max - slotOfKey key)]) *
        Rewinding.expectedCalls (attemptRun (trialAt key pref) B) := by
      rw [← MeasureTheory.lintegral_mul_const _ Measurable.of_discrete]
      refine MeasureTheory.lintegral_congr_ae (Filter.Eventually.of_forall fun tail => ?_)
      dsimp only
      cases runView progDet (pref ++ tail) with
      | none => simp
      | some v0 => dsimp only; split_ifs <;> simp
    rw [hPull]
    have hTrialEq := evalPureRew_stage4RerunAt progDet hQG hPrefLen (Nat.le_of_lt (hAllLt key hkey)) (ok key) cont
    have hProbEq :
        (∫⁻ tail : List Digest32,
          (match runView progDet (pref ++ tail) with
           | none => 0
           | some v0 =>
               if ok key v0 = true then Pr{let x ← evalPureRew progDet N_max (cont v0)}[x.1.isSome] else 0)
          ∂𝒟[sampleList (Ans := Digest32) (N_max - slotOfKey key)]) =
        Pr{let x ← trialAt key pref}[x.1.isSome] := by
      dsimp only [trialAt]
      rw [prEvent_congr hTrialEq, prEvent_bind_eq_lintegral_of_discrete]
      refine MeasureTheory.lintegral_congr_ae (Filter.Eventually.of_forall fun tail => ?_)
      dsimp only
      cases runView progDet (pref ++ tail) with
      | none => simp
      | some v0 =>
          dsimp only
          split_ifs
          · rw [prEvent_map_eq]
          · simp
    rw [hProbEq]
    by_cases hHit : ∃ tail v, runView progDet (pref ++ tail) = some v ∧ ok key v = true
    · have hW1 : W_one key pref = 1 := by dsimp only [W_one]; rw [ite_eq_left hHit]
      rw [hW1]
      have hCostTrial : Rewinding.expectedCalls (trialAt key pref) = 1 + I_cont key pref := by
        dsimp only [trialAt]
        rw [expectedCalls_congr hTrialEq, Rewinding.expectedCalls_bind]
        have hInner : ∀ tail : List Digest32,
            Rewinding.expectedCalls (match runView progDet (pref ++ tail) with
              | none => pure (none, 1)
              | some v' => if ok key v' = true then
                  (fun q : Option α × Nat => (q.1, q.2 + 1)) <$> evalPureRew progDet N_max (cont v')
                else pure (none, 1)) =
            1 + (match runView progDet (pref ++ tail) with
              | none => 0
              | some v' => if ok key v' = true then
                  Rewinding.expectedCalls (evalPureRew progDet N_max (cont v')) else 0) := by
          intro tail
          cases runView progDet (pref ++ tail) with
          | none => simp [Rewinding.expectedCalls_pure]
          | some v' =>
              dsimp only
              split_ifs
              · rw [expectedCalls_map_add_const, Nat.cast_one, add_comm]
              · simp [Rewinding.expectedCalls_pure]
        simp_rw [hInner]
        rw [MeasureTheory.lintegral_add_left measurable_const, MeasureTheory.lintegral_const,
          evalDist_apply_univ_eq_one, mul_one]
      calc Pr{let x ← trialAt key pref}[x.1.isSome] * Rewinding.expectedCalls (attemptRun (trialAt key pref) B)
          ≤ Pr{let x ← trialAt key pref}[x.1.isSome] *
              (Rewinding.expectedCalls (trialAt key pref) *
                ∑ t ∈ Finset.range B, (1 - Pr{let x ← trialAt key pref}[x.1.isSome]) ^ t) := by
            gcongr; exact expectedCalls_attemptRun_le _ B
        _ = (Pr{let x ← trialAt key pref}[x.1.isSome] *
              ∑ t ∈ Finset.range B, (1 - Pr{let x ← trialAt key pref}[x.1.isSome]) ^ t) *
              Rewinding.expectedCalls (trialAt key pref) := by ring
        _ ≤ 1 * Rewinding.expectedCalls (trialAt key pref) := by
            gcongr; exact mul_geom_sum_one_sub_le_one (prEvent_le_one _) B
        _ = 1 + I_cont key pref := by rw [one_mul, hCostTrial]
    · have hP0 : Pr{let x ← trialAt key pref}[x.1.isSome] = 0 := by
        rw [← hProbEq]
        refine (MeasureTheory.lintegral_eq_zero_iff Measurable.of_discrete).mpr
          (Filter.Eventually.of_forall fun tail => ?_)
        dsimp only
        cases hR : runView progDet (pref ++ tail) with
        | none => rfl
        | some v0 =>
            dsimp only
            split_ifs with hOkv
            · exact False.elim (hHit ⟨tail, v0, hR, hOkv⟩)
            · rfl
      rw [hP0, zero_mul]; exact bot_le
  calc (∫⁻ ω : List Digest32, _ ∂𝒟[sampleList (Ans := Digest32) N_max])
      ≤ ∫⁻ ω : List Digest32,
          ∑ key ∈ AllKeys,
            (match runView progDet ω with
             | none => 0
             | some v0 =>
                 if ok key v0 = true then
                   Pr{let x ← evalPureRew progDet N_max (cont v0)}[x.1.isSome] *
                     Rewinding.expectedCalls (attemptRun (trialAt key (ω.take (slotOfKey key))) B)
                 else 0)
          ∂𝒟[sampleList (Ans := Digest32) N_max] :=
        MeasureTheory.lintegral_mono_ae
          (evalDist.ae_of_forall_mem_support _ _ MeasurableSet.of_discrete hPtSplit)
    _ = ∑ key ∈ AllKeys,
          ∫⁻ pref : List Digest32,
            (∫⁻ tail : List Digest32, _ ∂𝒟[sampleList (Ans := Digest32) (N_max - slotOfKey key)])
            ∂𝒟[sampleList (Ans := Digest32) (slotOfKey key)] := by
          rw [MeasureTheory.lintegral_finsetSum _ fun _ _ => Measurable.of_discrete]
          refine Finset.sum_congr rfl fun key hkey => ?_
          exact lintegral_sampleList_split (slotOfKey key) (Nat.le_of_lt (hAllLt key hkey)) _
    _ ≤ ∑ key ∈ AllKeys,
          ∫⁻ pref : List Digest32, (W_one key pref + I_cont key pref)
            ∂𝒟[sampleList (Ans := Digest32) (slotOfKey key)] :=
        Finset.sum_le_sum fun key hkey => MeasureTheory.lintegral_mono_ae
          (evalDist.ae_of_forall_mem_support _ _ MeasurableSet.of_discrete (hPerPref key hkey))
    _ = (∑ key ∈ AllKeys, ∫⁻ pref : List Digest32, W_one key pref ∂𝒟[sampleList (Ans := Digest32) (slotOfKey key)]) +
        (∑ key ∈ AllKeys, ∫⁻ pref : List Digest32, I_cont key pref ∂𝒟[sampleList (Ans := Digest32) (slotOfKey key)]) := by
          simp_rw [MeasureTheory.lintegral_add_left Measurable.of_discrete, Finset.sum_add_distrib]
    _ ≤ C_mult * (Q + 1 : ℝ≥0∞) +
          ∫⁻ ω : List Digest32,
            (match runView progDet ω with
             | none => 0
             | some v0 => Rewinding.expectedCalls (evalPureRew progDet N_max (cont v0)))
            ∂𝒟[sampleList (Ans := Digest32) N_max] := by
          refine add_le_add ?_ ?_
          · have hS := sum_prefix_key_le_of_uniqueAfterProver hQ hUniq slotOfKey ok hOkSlot
              M hKeyMult hM_mono C_mult hM_int AllKeys hAllLt W_one 1
              (fun key pref _ h => by dsimp only [W_one]; rw [ite_eq_left h])
              (fun key pref _ h => by dsimp only [W_one]; rw [ite_eq_right h])
            simpa using hS
          · have hRecomb :
                (∑ key ∈ AllKeys, ∫⁻ pref : List Digest32, I_cont key pref ∂𝒟[sampleList (Ans := Digest32) (slotOfKey key)]) =
                ∫⁻ ω : List Digest32,
                  (∑ key ∈ AllKeys,
                    match runView progDet ω with
                    | none => 0
                    | some v' => if ok key v' = true then
                        Rewinding.expectedCalls (evalPureRew progDet N_max (cont v')) else 0)
                  ∂𝒟[sampleList (Ans := Digest32) N_max] := by
              rw [MeasureTheory.lintegral_finsetSum _ fun _ _ => Measurable.of_discrete]
              refine Finset.sum_congr rfl fun key hkey => ?_
              exact (lintegral_sampleList_split (slotOfKey key) (Nat.le_of_lt (hAllLt key hkey))
                (fun ω => match runView progDet ω with
                  | none => 0
                  | some v' => if ok key v' = true then
                      Rewinding.expectedCalls (evalPureRew progDet N_max (cont v')) else 0)).symm
            rw [hRecomb]
            refine MeasureTheory.lintegral_mono fun ω => ?_
            cases runView progDet ω with
            | none => simp
            | some v' =>
                dsimp only
                by_cases hMem : keyOf v' ∈ AllKeys
                · calc ∑ key ∈ AllKeys, (if ok key v' = true then
                          Rewinding.expectedCalls (evalPureRew progDet N_max (cont v')) else 0)
                      = (if ok (keyOf v') v' = true then
                          Rewinding.expectedCalls (evalPureRew progDet N_max (cont v')) else 0) := by
                          refine Finset.sum_eq_single (keyOf v') ?_ (fun h => absurd hMem h)
                          intro key _ hNe
                          split_ifs with hOkj
                          · exact False.elim (hNe (hOkKey key v' hOkj).symm)
                          · rfl
                    _ ≤ Rewinding.expectedCalls (evalPureRew progDet N_max (cont v')) := by
                          split_ifs <;> simp
                · have h0 : ∑ key ∈ AllKeys, (if ok key v' = true then
                        Rewinding.expectedCalls (evalPureRew progDet N_max (cont v')) else 0) = 0 :=
                    Finset.sum_eq_zero fun key hkey => by
                      split_ifs with hOkj
                      · exact False.elim (hMem ((hOkKey key v' hOkj) ▸ hkey))
                      · rfl
                  rw [h0]; exact bot_le

lemma ack_firstSuccess_cost_le {POut Full Proj α : Type}
    {detProver : OracleComp Sha256ROSpec POut}
    {verif : POut → OracleComp Sha256ROSpec (Option (Full × Proj × List ByteArray))}
    {Q N_max : Nat}
    (hQ : OracleComp.IsTotalQueryBound detProver Q)
    (hQG : OracleComp.IsTotalQueryBound (detProver >>= verif) N_max)
    {slotOpt : Stage4View Proj → Option Nat}
    (hUniq : SlotUniqueAfterProver detProver verif slotOpt)
    (slotOf : Stage4View Proj → Nat)
    (ok : Nat → Stage4View Proj → Bool)
    (hOk : ∀ b v, ok b v = true → slotOf v = b)
    (hOkOpt : ∀ b v, ok b v = true → slotOpt v = some b)
    (cont : Stage4View Proj → OracleComp (unifSpec + InternalSeededRerunSpec Digest32 Proj) (Option α))
    (B : Nat) :
    letI : MeasurableSpace (List Digest32) := ⊤
    let progDet := detProver >>= verif
    (∫⁻ ω : List Digest32,
      (match runView progDet ω with
       | none => 0
       | some v0 =>
           if ok (slotOf v0) v0 = true ∧ slotOf v0 < v0.2.2.length then
             Pr{let x ← evalPureRew progDet N_max (cont v0)}[x.1.isSome] *
               Rewinding.expectedCalls (evalPureRew progDet N_max
                 (firstSuccessRun (stage4RerunAt (v0.2.2.take (slotOf v0)) (ok (slotOf v0)) cont) B))
           else 0)
      ∂𝒟[sampleList (Ans := Digest32) N_max]) ≤
      (Q + 1 : ℝ≥0∞) +
        ∫⁻ ω : List Digest32,
          (match runView progDet ω with
           | none => 0
           | some v0 => Rewinding.expectedCalls (evalPureRew progDet N_max (cont v0)))
          ∂𝒟[sampleList (Ans := Digest32) N_max] := by
  simpa using ack_firstSuccess_cost_key_le hQ hQG hUniq slotOf id ok hOk hOkOpt (fun _ => 1)
    (keyMultiplicityBound_nat (detProver >>= verif) ok) (fun _ _ => le_rfl) 1
    (by simp [MeasureTheory.lintegral_const, Finset.sum_const]) cont B

lemma ack_firstSuccess_exhaust_key_le {POut Full Proj Key α : Type} [DecidableEq Key]
    {detProver : OracleComp Sha256ROSpec POut}
    {verif : POut → OracleComp Sha256ROSpec (Option (Full × Proj × List ByteArray))}
    {Q N_max : Nat}
    (hQ : OracleComp.IsTotalQueryBound detProver Q)
    (hQG : OracleComp.IsTotalQueryBound (detProver >>= verif) N_max)
    {slotOf : Stage4View Proj → Option Nat}
    (hUniq : SlotUniqueAfterProver detProver verif slotOf)
    (keyOf : Stage4View Proj → Key)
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
    (cont : Stage4View Proj → OracleComp (unifSpec + InternalSeededRerunSpec Digest32 Proj) (Option α))
    (B : Nat) (hB : 0 < B) :
    letI : MeasurableSpace (List Digest32) := ⊤
    let progDet := detProver >>= verif
    (∫⁻ ω : List Digest32,
      (match runView progDet ω with
       | none => 0
       | some v0 =>
           let key := keyOf v0
           let b := slotOfKey key
           if ok key v0 = true ∧ b < v0.2.2.length then
             Pr{let x ← evalPureRew progDet N_max (cont v0)}[x.1.isSome] *
               Pr{let x ← (evalPureRew progDet N_max
                 (firstSuccessRun (stage4RerunAt (v0.2.2.take b) (ok key) cont) B))}[¬ x.1.isSome]
           else 0)
      ∂𝒟[sampleList (Ans := Digest32) N_max]) ≤
      C_mult * (Q + 1 : ℝ≥0∞) / (B : ℝ≥0∞) := by
  classical
  let : MeasurableSpace (List Digest32) := ⊤
  set progDet := detProver >>= verif
  let AllKeys : Finset Key :=
    ((sampleList_finite_support N_max).toFinset.biUnion fun ω =>
      match runView progDet ω with
      | none => ∅
      | some v0 => if slotOfKey (keyOf v0) < N_max then {keyOf v0} else ∅)
  have hAllLt : ∀ key ∈ AllKeys, slotOfKey key < N_max := fun key hkey => by
    rcases Finset.mem_biUnion.mp hkey with ⟨ω, _, hmem⟩
    cases hR : runView progDet ω with
    | none => simp [hR] at hmem
    | some v0 =>
        simp only [hR] at hmem
        split_ifs at hmem with hlt
        · simp only [Finset.mem_singleton] at hmem; subst hmem; exact hlt
        · simp at hmem
  let trialAt : Key → List Digest32 → ProbComp (Option α × Nat) := fun key pref =>
    evalPureRew progDet N_max (stage4RerunAt pref (ok key) cont)
  let W_exh : Key → List Digest32 → ℝ≥0∞ := fun key pref =>
    Pr{let x ← trialAt key pref}[x.1.isSome] * Pr{let x ← attemptRun (trialAt key pref) B}[¬ x.1.isSome]
  have hPtSplit : ∀ ω ∈ support (sampleList (Ans := Digest32) N_max),
      (match runView progDet ω with
       | none => 0
       | some v0 =>
           let key := keyOf v0
           let b := slotOfKey key
           if ok key v0 = true ∧ b < v0.2.2.length then
             Pr{let x ← evalPureRew progDet N_max (cont v0)}[x.1.isSome] *
               Pr{let x ← (evalPureRew progDet N_max
                 (firstSuccessRun (stage4RerunAt (v0.2.2.take b) (ok key) cont) B))}[¬ x.1.isSome]
           else 0) ≤
      ∑ key ∈ AllKeys,
        (match runView progDet ω with
         | none => 0
         | some v0 =>
             if ok key v0 = true then
               Pr{let x ← evalPureRew progDet N_max (cont v0)}[x.1.isSome] *
                 Pr{let x ← attemptRun (trialAt key (ω.take (slotOfKey key))) B}[¬ x.1.isSome]
             else 0) := by
    intro ω hω
    have hLen : ω.length = N_max := length_of_mem_support_sampleList N_max ω hω
    cases hRun : runView progDet ω with
    | none => simp
    | some v0 =>
        dsimp only
        split_ifs with hCond
        · rcases hCond with ⟨hOk0, hLtV⟩
          have hTake := runView_ans_take_eq progDet hQG hLen hRun
          have hLtN : slotOfKey (keyOf v0) < N_max := lt_of_lt_of_le hLtV hTake.1
          have hInAll : keyOf v0 ∈ AllKeys := by
            refine Finset.mem_biUnion.mpr ⟨ω, (Set.Finite.mem_toFinset _).mpr hω, ?_⟩
            simp [hRun, hLtN]
          refine le_trans ?_ (Finset.single_le_sum (fun _ _ => bot_le) hInAll)
          rw [ite_eq_left hOk0, hTake.2 (slotOfKey (keyOf v0)) (Nat.le_of_lt hLtV), evalPureRew_firstSuccess]
        · exact bot_le
  have hInnerEq : ∀ key ∈ AllKeys, ∀ (pref : List Digest32),
      pref ∈ support (sampleList (Ans := Digest32) (slotOfKey key)) →
      (∫⁻ tail : List Digest32,
        (match runView progDet (pref ++ tail) with
         | none => 0
         | some v0 =>
             if ok key v0 = true then
               Pr{let x ← evalPureRew progDet N_max (cont v0)}[x.1.isSome] *
                 Pr{let x ← attemptRun (trialAt key ((pref ++ tail).take (slotOfKey key))) B}[¬ x.1.isSome]
             else 0)
        ∂𝒟[sampleList (Ans := Digest32) (N_max - slotOfKey key)]) = W_exh key pref := by
    intro key hkey pref hPref
    have hPrefLen : pref.length = slotOfKey key := length_of_mem_support_sampleList (slotOfKey key) pref hPref
    simp_rw [List.take_left' hPrefLen]
    rw [show (∫⁻ tail : List Digest32,
          (match runView progDet (pref ++ tail) with
           | none => 0
           | some v0 =>
               if ok key v0 = true then
                 Pr{let x ← evalPureRew progDet N_max (cont v0)}[x.1.isSome] *
                   Pr{let x ← attemptRun (trialAt key pref) B}[¬ x.1.isSome]
               else 0)
          ∂𝒟[sampleList (Ans := Digest32) (N_max - slotOfKey key)]) =
        (∫⁻ tail : List Digest32,
          (match runView progDet (pref ++ tail) with
           | none => 0
           | some v0 =>
               if ok key v0 = true then
                 Pr{let x ← evalPureRew progDet N_max (cont v0)}[x.1.isSome]
               else 0)
          ∂𝒟[sampleList (Ans := Digest32) (N_max - slotOfKey key)]) *
        Pr{let x ← attemptRun (trialAt key pref) B}[¬ x.1.isSome] by
          rw [← MeasureTheory.lintegral_mul_const _ Measurable.of_discrete]
          refine MeasureTheory.lintegral_congr_ae (Filter.Eventually.of_forall fun tail => ?_)
          dsimp only
          cases runView progDet (pref ++ tail) with
          | none => simp
          | some v0 => dsimp only; split_ifs <;> simp]
    congr 1
    have hTrialEq := evalPureRew_stage4RerunAt progDet hQG hPrefLen (Nat.le_of_lt (hAllLt key hkey)) (ok key) cont
    dsimp only [trialAt]
    rw [prEvent_congr hTrialEq, prEvent_bind_eq_lintegral_of_discrete]
    refine MeasureTheory.lintegral_congr_ae (Filter.Eventually.of_forall fun tail => ?_)
    dsimp only
    cases runView progDet (pref ++ tail) with
    | none => simp
    | some v0 =>
        dsimp only
        split_ifs
        · rw [prEvent_map_eq]
        · simp
  calc (∫⁻ ω : List Digest32, _ ∂𝒟[sampleList (Ans := Digest32) N_max])
      ≤ ∫⁻ ω : List Digest32,
          ∑ key ∈ AllKeys,
            (match runView progDet ω with
             | none => 0
             | some v0 =>
                 if ok key v0 = true then
                   Pr{let x ← evalPureRew progDet N_max (cont v0)}[x.1.isSome] *
                     Pr{let x ← attemptRun (trialAt key (ω.take (slotOfKey key))) B}[¬ x.1.isSome]
                 else 0)
          ∂𝒟[sampleList (Ans := Digest32) N_max] :=
        MeasureTheory.lintegral_mono_ae
          (evalDist.ae_of_forall_mem_support _ _ MeasurableSet.of_discrete hPtSplit)
    _ = ∑ key ∈ AllKeys,
          ∫⁻ pref : List Digest32, W_exh key pref ∂𝒟[sampleList (Ans := Digest32) (slotOfKey key)] := by
          rw [MeasureTheory.lintegral_finsetSum _ fun _ _ => Measurable.of_discrete]
          refine Finset.sum_congr rfl fun key hkey => ?_
          rw [lintegral_sampleList_split (slotOfKey key) (Nat.le_of_lt (hAllLt key hkey))]
          exact MeasureTheory.lintegral_congr_ae
            (evalDist.ae_of_forall_mem_support _ _ MeasurableSet.of_discrete (hInnerEq key hkey))
    _ ≤ C_mult * (Q + 1 : ℝ≥0∞) * (1 / (B : ℝ≥0∞)) := by
          refine sum_prefix_key_le_of_uniqueAfterProver hQ hUniq slotOfKey ok hOkSlot
            M hKeyMult hM_mono C_mult hM_int AllKeys hAllLt W_exh (1 / (B : ℝ≥0∞)) ?_ ?_
          · intro key pref _ _
            dsimp only [W_exh]
            calc Pr{let x ← trialAt key pref}[x.1.isSome] * Pr{let x ← attemptRun (trialAt key pref) B}[¬ x.1.isSome]
                ≤ Pr{let x ← trialAt key pref}[x.1.isSome] * (1 - Pr{let x ← trialAt key pref}[x.1.isSome]) ^ B := by
                    gcongr; exact prEvent_attemptRun_exhaust (trialAt key pref) B
              _ ≤ 1 / (B : ℝ≥0∞) := one_sub_pow_mul_le_div (prEvent_le_one _) B hB
          · intro key pref hLen hNoHit
            dsimp only [W_exh]
            by_cases hLt : slotOfKey key < N_max
            · have hTrialEq := evalPureRew_stage4RerunAt progDet hQG hLen (Nat.le_of_lt hLt) (ok key) cont
              have hP0 : Pr{let x ← trialAt key pref}[x.1.isSome] = 0 := by
                dsimp only [trialAt]
                rw [prEvent_congr hTrialEq, prEvent_bind_eq_lintegral_of_discrete]
                refine (MeasureTheory.lintegral_eq_zero_iff Measurable.of_discrete).mpr
                  (Filter.Eventually.of_forall fun tail => ?_)
                dsimp only
                cases hR : runView progDet (pref ++ tail) with
                | none => simp
                | some v0 =>
                    dsimp only
                    split_ifs with hOkv
                    · exact False.elim (hNoHit ⟨tail, v0, hR, hOkv⟩)
                    · simp
              rw [hP0, zero_mul]
            · -- When `slotOfKey key ≥ N_max`, `runView progDet (pref ++ tail)` only reads `≤ N_max` entries;
              -- still `trialAt` runs `evalPureRew` which calls `runView progDet (pref ++ tail)` directly.
              have hP0 : Pr{let x ← trialAt key pref}[x.1.isSome] = 0 := by
                dsimp only [trialAt]
                have hUnf : evalPureRew progDet N_max (stage4RerunAt pref (ok key) cont) =
                    (do let tail ← sampleList (Ans := Digest32) N_max
                        match runView progDet (pref ++ tail) with
                        | none => pure (none, 1)
                        | some v' =>
                            if ok key v' = true then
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
                  rw [hs]; simp only [bind_assoc, pure_bind]
                  congr 1; funext tail
                  dsimp only [runView]
                  cases (evalDetPure (fun _ d => d) default progDet (pref ++ tail)).1 with
                  | none => simp
                  | some triple =>
                      rcases triple with ⟨full, proj, slots⟩
                      simp only [Option.map_some]
                      split_ifs
                      · exact simulateQ_evalPureRew_shift progDet N_max _ 1
                      · simp [StateT.run_pure]
                rw [hUnf, prEvent_bind_eq_lintegral_of_discrete]
                refine (MeasureTheory.lintegral_eq_zero_iff Measurable.of_discrete).mpr
                  (Filter.Eventually.of_forall fun tail => ?_)
                dsimp only
                cases hR : runView progDet (pref ++ tail) with
                | none => simp
                | some v0 =>
                    dsimp only
                    split_ifs with hOkv
                    · exact False.elim (hNoHit ⟨tail, v0, hR, hOkv⟩)
                    · simp
              rw [hP0, zero_mul]
    _ = C_mult * (Q + 1 : ℝ≥0∞) / (B : ℝ≥0∞) := by rw [mul_one_div]

lemma ack_firstSuccess_exhaust_le {POut Full Proj α : Type}
    {detProver : OracleComp Sha256ROSpec POut}
    {verif : POut → OracleComp Sha256ROSpec (Option (Full × Proj × List ByteArray))}
    {Q N_max : Nat}
    (hQ : OracleComp.IsTotalQueryBound detProver Q)
    (hQG : OracleComp.IsTotalQueryBound (detProver >>= verif) N_max)
    {slotOpt : Stage4View Proj → Option Nat}
    (hUniq : SlotUniqueAfterProver detProver verif slotOpt)
    (slotOf : Stage4View Proj → Nat)
    (ok : Nat → Stage4View Proj → Bool)
    (hOkOpt : ∀ b v, ok b v = true → slotOpt v = some b)
    (cont : Stage4View Proj → OracleComp (unifSpec + InternalSeededRerunSpec Digest32 Proj) (Option α))
    (B : Nat) (hB : 0 < B) :
    letI : MeasurableSpace (List Digest32) := ⊤
    let progDet := detProver >>= verif
    (∫⁻ ω : List Digest32,
      (match runView progDet ω with
       | none => 0
       | some v0 =>
           if ok (slotOf v0) v0 = true ∧ slotOf v0 < v0.2.2.length then
             Pr{let x ← evalPureRew progDet N_max (cont v0)}[x.1.isSome] *
               Pr{let x ← (evalPureRew progDet N_max
                 (firstSuccessRun (stage4RerunAt (v0.2.2.take (slotOf v0)) (ok (slotOf v0)) cont) B))}[¬ x.1.isSome]
           else 0)
      ∂𝒟[sampleList (Ans := Digest32) N_max]) ≤
      (Q + 1 : ℝ≥0∞) / (B : ℝ≥0∞) := by
  simpa using ack_firstSuccess_exhaust_key_le hQ hQG hUniq slotOf id ok hOkOpt (fun _ => 1)
    (keyMultiplicityBound_nat (detProver >>= verif) ok) (fun _ _ => le_rfl) 1
    (by simp [MeasureTheory.lintegral_const, Finset.sum_const]) cont B hB

lemma exists_max_prEvent_on_valid {α γ : Type}
    (T : ProbComp (Option α × Nat)) (valid : γ → Prop) (bad : γ → α → Bool) :
    ∃ yStar : Option γ,
      (∀ y, yStar = some y → valid y) ∧
      ∀ y, valid y →
        Pr{let x ← T}[(match x.1 with | some a => bad y a | none => false) = true] ≤
        match yStar with
        | none => 0
        | some ys => Pr{let x ← T}[(match x.1 with | some a => bad ys a | none => false) = true] := by
  classical
  let : MeasurableSpace (Option α × Nat) := ⊤
  by_cases hEx : ∃ y : γ, valid y
  · let S : Finset (Option α × Nat) := (probComp_finite_support T).toFinset
    let hit : γ → Option α × Nat → Bool := fun y x => match x.1 with | some a => bad y a | none => false
    let fSub : γ → Finset (Option α × Nat) := fun y => S.filter (fun x => hit y x = true)
    let evalSub : Finset (Option α × Nat) → ℝ≥0∞ := fun A => ∑ x ∈ A, evalDist T {x}
    have hPrEq : ∀ y : γ, Pr{let x ← T}[hit y x = true] = evalSub (fSub y) := by
      intro y
      rw [prEvent_eq_evalDist_of_discrete]
      have hSet : {x : Option α × Nat | hit y x = true} ∩ support T = ↑(fSub y) := by
        ext x; simp [fSub, S, Set.Finite.mem_toFinset, and_comm]
      have hMeas : evalDist T {x : Option α × Nat | hit y x = true} =
          evalDist T ({x : Option α × Nat | hit y x = true} ∩ support T) := by
        have hSup : evalDist T (support T)ᶜ = 0 := by
          have hAe := evalDist.ae_of_forall_mem_support T (fun x => x ∈ support T) MeasurableSet.of_discrete (fun _ h => h)
          rw [MeasureTheory.ae_iff] at hAe
          exact hAe
        have hUnion : {x : Option α × Nat | hit y x = true} =
            ({x : Option α × Nat | hit y x = true} ∩ support T) ∪
            ({x : Option α × Nat | hit y x = true} ∩ (support T)ᶜ) := by
          ext x; by_cases hx : x ∈ support T <;> simp
        have hDisj : Disjoint ({x : Option α × Nat | hit y x = true} ∩ support T)
            ({x : Option α × Nat | hit y x = true} ∩ (support T)ᶜ) :=
          Set.disjoint_left.mpr fun _ h1 h2 => h2.2 h1.2
        conv_lhs => rw [hUnion]
        rw [MeasureTheory.measure_union hDisj MeasurableSet.of_discrete,
          MeasureTheory.measure_mono_null Set.inter_subset_right hSup, add_zero]
      rw [hMeas, hSet]
      have hFin : (↑(fSub y) : Set (Option α × Nat)) = ⋃ x ∈ fSub y, {x} := by ext x; simp
      rw [hFin, MeasureTheory.measure_biUnion_finset (fun a _ b _ hab => Set.disjoint_singleton.mpr hab)
        (fun _ _ => MeasurableSet.of_discrete)]
    let Img : Finset (Finset (Option α × Nat)) := S.powerset.filter (fun A => ∃ y : γ, valid y ∧ fSub y = A)
    have hImgNe : Img.Nonempty := by
      rcases hEx with ⟨y0, hy0⟩
      exact ⟨fSub y0, Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.filter_subset _ _), y0, hy0, rfl⟩⟩
    obtain ⟨Amax, hAmaxMem, hAmaxGe⟩ := Finset.exists_max_image Img evalSub hImgNe
    rcases (Finset.mem_filter.mp hAmaxMem).2 with ⟨ys, hysValid, hysEq⟩
    refine ⟨some ys, fun y hy => by injection hy with h; subst h; exact hysValid, fun y hy => ?_⟩
    dsimp only
    change Pr{let x ← T}[hit y x = true] ≤ Pr{let x ← T}[hit ys x = true]
    rw [hPrEq y, hPrEq ys, hysEq]
    exact hAmaxGe (fSub y) (Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.filter_subset _ _), y, hy, rfl⟩)
  · refine ⟨none, (fun y hy => by cases hy), fun y hy => False.elim (hEx ⟨y, hy⟩)⟩

/-- Key-indexed, prefix-dependent `FirstSuccess` supremum descent lemma (exact constant `1`,
zero multiplicity loss at intermediate levels). -/
lemma ack_firstSuccess_sup_key_le {Full Proj Key α γ : Type} [DecidableEq Key]
    {progDet : OracleComp Sha256ROSpec (Option (Full × Proj × List ByteArray))}
    {N_max : Nat}
    (hQG : OracleComp.IsTotalQueryBound progDet N_max)
    (keyOf : Stage4View Proj → Key)
    (slotOfKey : Key → Nat)
    (ok : Key → Stage4View Proj → Bool)
    (hOk : ∀ key v, ok key v = true → keyOf v = key)
    (cont : Stage4View Proj → OracleComp (unifSpec + InternalSeededRerunSpec Digest32 Proj) (Option α))
    (outerDist : Stage4View Proj → ProbComp (Option γ))
    (hOuterLe : ∀ v0, ok (keyOf v0) v0 = true →
      Pr{let y ← outerDist v0}[y.isSome] ≤ Pr{let x ← evalPureRew progDet N_max (cont v0)}[x.1.isSome])
    (valid : Key → List Digest32 → γ → Prop)
    (bad : Key → List Digest32 → γ → α → Bool) (B : Nat) :
    letI : MeasurableSpace (List Digest32) := ⊤
    letI : MeasurableSpace (Option γ) := ⊤
    ∃ yStar : Key → List Digest32 → Option γ,
      (∀ key pref y, yStar key pref = some y → valid key pref y) ∧
      (∫⁻ ω : List Digest32,
        (match runView progDet ω with
         | none => 0
         | some v0 =>
             let key := keyOf v0
             let b := slotOfKey key
             if ok key v0 = true ∧ b < v0.2.2.length then
               ∫⁻ y : Option γ,
                 (match y with
                  | none => 0
                  | some yv =>
                      letI : Decidable (valid key (v0.2.2.take b) yv) :=
                        Classical.propDecidable _
                      if valid key (v0.2.2.take b) yv then
                        Pr{let x ← (evalPureRew progDet N_max
                          (firstSuccessRun (stage4RerunAt (v0.2.2.take b) (ok key) cont) B))}[
                            (match x.1 with | some a => bad key (v0.2.2.take b) yv a | none => false) = true]
                      else 0)
                 ∂𝒟[outerDist v0]
             else 0)
        ∂𝒟[sampleList (Ans := Digest32) N_max]) ≤
      ∫⁻ ω : List Digest32,
        (match runView progDet ω with
         | none => 0
         | some v0 =>
             let key := keyOf v0
             let b := slotOfKey key
             if ok key v0 = true ∧ b < N_max then
               match yStar key (ω.take b) with
               | none => 0
               | some yv =>
                   Pr{let x ← evalPureRew progDet N_max (cont v0)}[
                     (match x.1 with | some a => bad key (ω.take b) yv a | none => false) = true]
             else 0)
        ∂𝒟[sampleList (Ans := Digest32) N_max] := by
  classical
  let : MeasurableSpace (List Digest32) := ⊤
  let : MeasurableSpace (Option γ) := ⊤
  let AllKeys : Finset Key :=
    ((sampleList_finite_support N_max).toFinset.biUnion fun ω =>
      match runView progDet ω with
      | none => ∅
      | some v0 => if slotOfKey (keyOf v0) < N_max then {keyOf v0} else ∅)
  have hAllLt : ∀ key ∈ AllKeys, slotOfKey key < N_max := fun key hkey => by
    rcases Finset.mem_biUnion.mp hkey with ⟨ω, _, hmem⟩
    cases hR : runView progDet ω with
    | none => simp [hR] at hmem
    | some v0 =>
        simp only [hR] at hmem
        split_ifs at hmem with hlt
        · simp only [Finset.mem_singleton] at hmem; subst hmem; exact hlt
        · simp at hmem
  let trialAt : Key → List Digest32 → ProbComp (Option α × Nat) := fun key pref =>
    evalPureRew progDet N_max (stage4RerunAt pref (ok key) cont)
  have hChoice : ∀ key pref, ∃ ys : Option γ,
      (∀ y, ys = some y → valid key pref y) ∧
      ∀ y, valid key pref y →
        Pr{let x ← trialAt key pref}[(match x.1 with | some a => bad key pref y a | none => false) = true] ≤
        match ys with
        | none => 0
        | some yv => Pr{let x ← trialAt key pref}[(match x.1 with | some a => bad key pref yv a | none => false) = true] :=
    fun key pref => exists_max_prEvent_on_valid (trialAt key pref) (valid key pref) (bad key pref)
  choose yStar hyValid hyMax using hChoice
  refine ⟨yStar, hyValid, ?_⟩
  have hPtSplit : ∀ ω ∈ support (sampleList (Ans := Digest32) N_max),
      (match runView progDet ω with
       | none => (0 : ℝ≥0∞)
       | some v0 =>
           let key := keyOf v0
           let b := slotOfKey key
           if ok key v0 = true ∧ b < v0.2.2.length then
             ∫⁻ y : Option γ,
               (match y with
                | none => (0 : ℝ≥0∞)
                | some yv =>
                    if valid key (v0.2.2.take b) yv then
                      Pr{let x ← (evalPureRew progDet N_max
                        (firstSuccessRun (stage4RerunAt (v0.2.2.take b) (ok key) cont) B))}[
                          (match x.1 with | some a => bad key (v0.2.2.take b) yv a | none => false) = true]
                    else 0)
               ∂𝒟[outerDist v0]
           else 0) ≤
      ∑ key ∈ AllKeys,
        (match runView progDet ω with
         | none => (0 : ℝ≥0∞)
         | some v0 =>
             if ok key v0 = true then
               Pr{let y ← outerDist v0}[y.isSome] *
                 ((match yStar key (ω.take (slotOfKey key)) with
                   | none => (0 : ℝ≥0∞)
                   | some yv => Pr{let x ← trialAt key (ω.take (slotOfKey key))}[
                       (match x.1 with | some a => bad key (ω.take (slotOfKey key)) yv a | none => false) = true]) *
                  ∑ t ∈ Finset.range B, (1 - Pr{let x ← trialAt key (ω.take (slotOfKey key))}[x.1.isSome]) ^ t)
             else 0) := by
    intro ω hω
    have hLen : ω.length = N_max := length_of_mem_support_sampleList N_max ω hω
    cases hRun : runView progDet ω with
    | none => simp
    | some v0 =>
        dsimp only
        split_ifs with hCond
        · rcases hCond with ⟨hOk0, hLtV⟩
          have hTake := runView_ans_take_eq progDet hQG hLen hRun
          have hLtN : slotOfKey (keyOf v0) < N_max := lt_of_lt_of_le hLtV hTake.1
          have hInAll : keyOf v0 ∈ AllKeys := by
            refine Finset.mem_biUnion.mpr ⟨ω, (Set.Finite.mem_toFinset _).mpr hω, ?_⟩
            simp [hRun, hLtN]
          refine le_trans ?_ (Finset.single_le_sum (fun _ _ => bot_le) hInAll)
          rw [ite_eq_left hOk0, hTake.2 (slotOfKey (keyOf v0)) (Nat.le_of_lt hLtV)]
          set pref := ω.take (slotOfKey (keyOf v0))
          set M := (match yStar (keyOf v0) pref with
            | none => 0
            | some yv => Pr{let x ← trialAt (keyOf v0) pref}[
                (match x.1 with | some a => bad (keyOf v0) pref yv a | none => false) = true]) *
            ∑ t ∈ Finset.range B, (1 - Pr{let x ← trialAt (keyOf v0) pref}[x.1.isSome]) ^ t
          calc (∫⁻ y : Option γ, _ ∂𝒟[outerDist v0])
              ≤ ∫⁻ y : Option γ, (if y.isSome then M else 0) ∂𝒟[outerDist v0] := by
                  refine MeasureTheory.lintegral_mono fun y => ?_
                  cases y with
                  | none => simp
                  | some yv =>
                      simp only [Option.isSome_some, ↓reduceIte]
                      split_ifs with hV
                      · rw [evalPureRew_firstSuccess]
                        have hHit := prEvent_attemptRun_hit (trialAt (keyOf v0) pref) (bad (keyOf v0) pref yv) B
                        refine hHit.trans ?_
                        dsimp only [M]; gcongr
                        exact hyMax (keyOf v0) pref yv hV
                      · exact bot_le
            _ = Pr{let y ← outerDist v0}[y.isSome] * M := by
                  have hind : (fun y : Option γ => if y.isSome then M else 0) =
                      Set.indicator {y : Option γ | y.isSome} (fun _ => M) := by ext y; simp [Set.indicator]
                  rw [hind, MeasureTheory.lintegral_indicator_const MeasurableSet.of_discrete,
                    ← prEvent_eq_evalDist_of_discrete, mul_comm]
        · exact bot_le
  have hPerPref : ∀ key ∈ AllKeys, ∀ (pref : List Digest32),
      pref ∈ support (sampleList (Ans := Digest32) (slotOfKey key)) →
      (∫⁻ tail : List Digest32,
        (match runView progDet (pref ++ tail) with
         | none => 0
         | some v0 =>
             if ok key v0 = true then
               Pr{let y ← outerDist v0}[y.isSome] *
                 ((match yStar key ((pref ++ tail).take (slotOfKey key)) with
                   | none => 0
                   | some yv => Pr{let x ← trialAt key ((pref ++ tail).take (slotOfKey key))}[
                       (match x.1 with | some a => bad key ((pref ++ tail).take (slotOfKey key)) yv a | none => false) = true]) *
                  ∑ t ∈ Finset.range B, (1 - Pr{let x ← trialAt key ((pref ++ tail).take (slotOfKey key))}[x.1.isSome]) ^ t)
             else 0)
        ∂𝒟[sampleList (Ans := Digest32) (N_max - slotOfKey key)]) ≤
      ∫⁻ tail : List Digest32,
        (match runView progDet (pref ++ tail) with
         | none => 0
         | some v0 =>
             if ok key v0 = true then
               match yStar key pref with
               | none => 0
               | some yv =>
                   Pr{let x ← evalPureRew progDet N_max (cont v0)}[
                     (match x.1 with | some a => bad key pref yv a | none => false) = true]
             else 0)
        ∂𝒟[sampleList (Ans := Digest32) (N_max - slotOfKey key)] := by
    intro key hkey pref hPref
    have hPrefLen : pref.length = slotOfKey key := length_of_mem_support_sampleList (slotOfKey key) pref hPref
    simp_rw [List.take_left' hPrefLen]
    have hTrialEq := evalPureRew_stage4RerunAt progDet hQG hPrefLen (Nat.le_of_lt (hAllLt key hkey)) (ok key) cont
    set M := (match yStar key pref with
      | none => 0
      | some yv => Pr{let x ← trialAt key pref}[
          (match x.1 with | some a => bad key pref yv a | none => false) = true]) *
      ∑ t ∈ Finset.range B, (1 - Pr{let x ← trialAt key pref}[x.1.isSome]) ^ t
    have hPull :
        (∫⁻ tail : List Digest32,
          (match runView progDet (pref ++ tail) with
           | none => 0
           | some v0 => if ok key v0 = true then Pr{let y ← outerDist v0}[y.isSome] * M else 0)
          ∂𝒟[sampleList (Ans := Digest32) (N_max - slotOfKey key)]) ≤
        Pr{let x ← trialAt key pref}[x.1.isSome] * M := by
      have hOuterPt : ∀ tail : List Digest32,
          (match runView progDet (pref ++ tail) with
           | none => 0
           | some v0 => if ok key v0 = true then Pr{let y ← outerDist v0}[y.isSome] * M else 0) ≤
          (match runView progDet (pref ++ tail) with
           | none => 0
           | some v0 => if ok key v0 = true then
               Pr{let x ← evalPureRew progDet N_max (cont v0)}[x.1.isSome] else 0) * M := by
        intro tail
        cases runView progDet (pref ++ tail) with
        | none => simp
        | some v0 =>
            dsimp only
            split_ifs with hOkv
            · gcongr
              have hEqK := hOk key v0 hOkv
              exact hOuterLe v0 (hEqK.symm ▸ hOkv)
            · simp
      refine (MeasureTheory.lintegral_mono hOuterPt).trans ?_
      rw [MeasureTheory.lintegral_mul_const _ Measurable.of_discrete]
      refine le_of_eq (congrArg (· * M) ?_)
      dsimp only [trialAt]
      rw [prEvent_congr hTrialEq, prEvent_bind_eq_lintegral_of_discrete]
      refine MeasureTheory.lintegral_congr_ae (Filter.Eventually.of_forall fun tail => ?_)
      dsimp only
      cases runView progDet (pref ++ tail) with
      | none => simp
      | some v0 =>
          dsimp only
          split_ifs
          · rw [prEvent_map_eq]
          · simp
    refine hPull.trans ?_
    dsimp only [M]
    calc Pr{let x ← trialAt key pref}[x.1.isSome] *
          ((match yStar key pref with
            | none => 0
            | some yv => Pr{let x ← trialAt key pref}[
                (match x.1 with | some a => bad key pref yv a | none => false) = true]) *
           ∑ t ∈ Finset.range B, (1 - Pr{let x ← trialAt key pref}[x.1.isSome]) ^ t)
        = (Pr{let x ← trialAt key pref}[x.1.isSome] *
            ∑ t ∈ Finset.range B, (1 - Pr{let x ← trialAt key pref}[x.1.isSome]) ^ t) *
          (match yStar key pref with
           | none => 0
           | some yv => Pr{let x ← trialAt key pref}[
               (match x.1 with | some a => bad key pref yv a | none => false) = true]) := by ring
      _ ≤ 1 * (match yStar key pref with
           | none => 0
           | some yv => Pr{let x ← trialAt key pref}[
               (match x.1 with | some a => bad key pref yv a | none => false) = true]) := by
            gcongr; exact mul_geom_sum_one_sub_le_one (prEvent_le_one _) B
      _ = _ := by
            rw [one_mul]
            cases hy : yStar key pref with
            | none =>
                symm
                refine (MeasureTheory.lintegral_eq_zero_iff Measurable.of_discrete).mpr
                  (Filter.Eventually.of_forall fun tail => ?_)
                dsimp only
                cases runView progDet (pref ++ tail) <;> simp
            | some yv =>
                dsimp only [trialAt]
                rw [prEvent_congr hTrialEq, prEvent_bind_eq_lintegral_of_discrete]
                refine MeasureTheory.lintegral_congr_ae (Filter.Eventually.of_forall fun tail => ?_)
                dsimp only
                cases runView progDet (pref ++ tail) with
                | none => simp
                | some v0 =>
                    dsimp only
                    split_ifs
                    · rw [prEvent_map_eq]
                    · simp
  calc (∫⁻ ω : List Digest32, _ ∂𝒟[sampleList (Ans := Digest32) N_max])
      ≤ ∫⁻ ω : List Digest32,
          ∑ key ∈ AllKeys,
            (match runView progDet ω with
             | none => 0
             | some v0 =>
                 if ok key v0 = true then
                   Pr{let y ← outerDist v0}[y.isSome] *
                     ((match yStar key (ω.take (slotOfKey key)) with
                       | none => 0
                       | some yv => Pr{let x ← trialAt key (ω.take (slotOfKey key))}[
                           (match x.1 with | some a => bad key (ω.take (slotOfKey key)) yv a | none => false) = true]) *
                      ∑ t ∈ Finset.range B, (1 - Pr{let x ← trialAt key (ω.take (slotOfKey key))}[x.1.isSome]) ^ t)
                 else 0)
          ∂𝒟[sampleList (Ans := Digest32) N_max] :=
        MeasureTheory.lintegral_mono_ae
          (evalDist.ae_of_forall_mem_support _ _ MeasurableSet.of_discrete hPtSplit)
    _ = ∑ key ∈ AllKeys,
          ∫⁻ pref : List Digest32,
            (∫⁻ tail : List Digest32, _ ∂𝒟[sampleList (Ans := Digest32) (N_max - slotOfKey key)])
            ∂𝒟[sampleList (Ans := Digest32) (slotOfKey key)] := by
          rw [MeasureTheory.lintegral_finsetSum _ fun _ _ => Measurable.of_discrete]
          refine Finset.sum_congr rfl fun key hkey => ?_
          exact lintegral_sampleList_split (slotOfKey key) (Nat.le_of_lt (hAllLt key hkey)) _
    _ ≤ ∑ key ∈ AllKeys,
          ∫⁻ pref : List Digest32,
            (∫⁻ tail : List Digest32,
              (match runView progDet (pref ++ tail) with
               | none => 0
               | some v0 =>
                   if ok key v0 = true then
                     match yStar key pref with
                     | none => 0
                     | some yv =>
                         Pr{let x ← evalPureRew progDet N_max (cont v0)}[
                           (match x.1 with | some a => bad key pref yv a | none => false) = true]
                   else 0)
              ∂𝒟[sampleList (Ans := Digest32) (N_max - slotOfKey key)])
            ∂𝒟[sampleList (Ans := Digest32) (slotOfKey key)] :=
          Finset.sum_le_sum fun key hkey => MeasureTheory.lintegral_mono_ae
            (evalDist.ae_of_forall_mem_support _ _ MeasurableSet.of_discrete (hPerPref key hkey))
    _ = ∫⁻ ω : List Digest32,
          (∑ key ∈ AllKeys,
            match runView progDet ω with
            | none => 0
            | some v0 =>
                if ok key v0 = true then
                  match yStar key (ω.take (slotOfKey key)) with
                  | none => 0
                  | some yv =>
                      Pr{let x ← evalPureRew progDet N_max (cont v0)}[
                        (match x.1 with | some a => bad key (ω.take (slotOfKey key)) yv a | none => false) = true]
                else 0)
          ∂𝒟[sampleList (Ans := Digest32) N_max] := by
          rw [MeasureTheory.lintegral_finsetSum _ fun _ _ => Measurable.of_discrete]
          refine Finset.sum_congr rfl fun key hkey => ?_
          rw [lintegral_sampleList_split (slotOfKey key) (Nat.le_of_lt (hAllLt key hkey))]
          refine MeasureTheory.lintegral_congr_ae
            (evalDist.ae_of_forall_mem_support _ _ MeasurableSet.of_discrete fun pref hPref => ?_)
          have hPrefLen : pref.length = slotOfKey key := length_of_mem_support_sampleList (slotOfKey key) pref hPref
          dsimp only
          refine MeasureTheory.lintegral_congr_ae (Filter.Eventually.of_forall fun tail => ?_)
          dsimp only
          rw [List.take_left' hPrefLen]
    _ ≤ ∫⁻ ω : List Digest32,
          (match runView progDet ω with
           | none => 0
           | some v0 =>
               let key := keyOf v0
               let b := slotOfKey key
               if ok key v0 = true ∧ b < N_max then
                 match yStar key (ω.take b) with
                 | none => 0
                 | some yv =>
                     Pr{let x ← evalPureRew progDet N_max (cont v0)}[
                       (match x.1 with | some a => bad key (ω.take b) yv a | none => false) = true]
               else 0)
          ∂𝒟[sampleList (Ans := Digest32) N_max] := by
          refine MeasureTheory.lintegral_mono fun ω => ?_
          cases runView progDet ω with
          | none => simp
          | some v0 =>
              dsimp only
              by_cases hCond : ok (keyOf v0) v0 = true ∧ slotOfKey (keyOf v0) < N_max
              · rw [ite_eq_left hCond]
                by_cases hMem : keyOf v0 ∈ AllKeys
                · rw [Finset.sum_eq_single (keyOf v0)]
                  · rw [ite_eq_left hCond.1]
                  · intro key _ hNe
                    split_ifs with hOkj
                    · exact False.elim (hNe (hOk key v0 hOkj).symm)
                    · rfl
                  · intro hAbs; exact absurd hMem hAbs
                · have hZero :
                      (∑ key ∈ AllKeys,
                        if ok key v0 = true then
                          match yStar key (ω.take (slotOfKey key)) with
                          | none => 0
                          | some yv =>
                              Pr{let x ← evalPureRew progDet N_max (cont v0)}[
                                (match x.1 with | some a => bad key (ω.take (slotOfKey key)) yv a | none => false) = true]
                        else 0) = 0 :=
                    Finset.sum_eq_zero fun key hkey => by
                      split_ifs with hOkj
                      · exact False.elim (hMem ((hOk key v0 hOkj) ▸ hkey))
                      · rfl
                  rw [hZero]; exact bot_le
              · rw [ite_eq_right hCond]
                have hZero :
                    (∑ key ∈ AllKeys,
                      if ok key v0 = true then
                        match yStar key (ω.take (slotOfKey key)) with
                        | none => 0
                        | some yv =>
                            Pr{let x ← evalPureRew progDet N_max (cont v0)}[
                              (match x.1 with | some a => bad key (ω.take (slotOfKey key)) yv a | none => false) = true]
                      else 0) = 0 :=
                  Finset.sum_eq_zero fun key hkey => by
                    split_ifs with hOkj
                    · exfalso; have hEqK := hOk key v0 hOkj
                      exact hCond ⟨hEqK.symm ▸ hOkj, hEqK.symm ▸ hAllLt key hkey⟩
                    · rfl
                rw [hZero]

lemma ack_firstSuccess_sup_le {Full Proj α γ : Type}
    {progDet : OracleComp Sha256ROSpec (Option (Full × Proj × List ByteArray))}
    {N_max : Nat}
    (hQG : OracleComp.IsTotalQueryBound progDet N_max)
    (slotOf : Stage4View Proj → Nat)
    (ok : Nat → Stage4View Proj → Bool)
    (hOk : ∀ b v, ok b v = true → slotOf v = b)
    (cont : Stage4View Proj → OracleComp (unifSpec + InternalSeededRerunSpec Digest32 Proj) (Option α))
    (outerDist : Stage4View Proj → ProbComp (Option γ))
    (hOuterLe : ∀ v0, ok (slotOf v0) v0 = true →
      Pr{let y ← outerDist v0}[y.isSome] ≤ Pr{let x ← evalPureRew progDet N_max (cont v0)}[x.1.isSome])
    (valid : Nat → List Digest32 → γ → Prop)
    (bad : γ → α → Bool) (B : Nat) :
    letI : MeasurableSpace (List Digest32) := ⊤
    letI : MeasurableSpace (Option γ) := ⊤
    ∃ yStar : Nat → List Digest32 → Option γ,
      (∀ b pref y, yStar b pref = some y → valid b pref y) ∧
      (∫⁻ ω : List Digest32,
        (match runView progDet ω with
         | none => 0
         | some v0 =>
             if ok (slotOf v0) v0 = true ∧ slotOf v0 < v0.2.2.length then
               ∫⁻ y : Option γ,
                 (match y with
                  | none => 0
                  | some yv =>
                      letI : Decidable (valid (slotOf v0) (v0.2.2.take (slotOf v0)) yv) :=
                        Classical.propDecidable _
                      if valid (slotOf v0) (v0.2.2.take (slotOf v0)) yv then
                        Pr{let x ← (evalPureRew progDet N_max
                          (firstSuccessRun (stage4RerunAt (v0.2.2.take (slotOf v0)) (ok (slotOf v0)) cont) B))}[
                            (match x.1 with | some a => bad yv a | none => false) = true]
                      else 0)
                 ∂𝒟[outerDist v0]
             else 0)
        ∂𝒟[sampleList (Ans := Digest32) N_max]) ≤
      ∫⁻ ω : List Digest32,
        (match runView progDet ω with
         | none => 0
         | some v0 =>
             if ok (slotOf v0) v0 = true ∧ slotOf v0 < N_max then
               match yStar (slotOf v0) (ω.take (slotOf v0)) with
               | none => 0
               | some yv =>
                   Pr{let x ← evalPureRew progDet N_max (cont v0)}[
                     (match x.1 with | some a => bad yv a | none => false) = true]
             else 0)
        ∂𝒟[sampleList (Ans := Digest32) N_max] :=
  ack_firstSuccess_sup_key_le hQG slotOf id ok hOk cont outerDist hOuterLe valid (fun _ _ => bad) B

lemma ack_firstSuccess_hit_le {POut Full Proj α γ : Type}
    {detProver : OracleComp Sha256ROSpec POut}
    {verif : POut → OracleComp Sha256ROSpec (Option (Full × Proj × List ByteArray))}
    {Q N_max : Nat}
    (hQ : OracleComp.IsTotalQueryBound detProver Q)
    (hQG : OracleComp.IsTotalQueryBound (detProver >>= verif) N_max)
    {slotOpt : Stage4View Proj → Option Nat}
    (hUniq : SlotUniqueAfterProver detProver verif slotOpt)
    (slotOf : Stage4View Proj → Nat)
    (ok : Nat → Stage4View Proj → Bool)
    (hOk : ∀ b v, ok b v = true → slotOf v = b)
    (hOkOpt : ∀ b v, ok b v = true → slotOpt v = some b)
    (cont : Stage4View Proj → OracleComp (unifSpec + InternalSeededRerunSpec Digest32 Proj) (Option α))
    (outerDist : Stage4View Proj → ProbComp (Option γ))
    (hOuterLe : ∀ v0, ok (slotOf v0) v0 = true →
      Pr{let y ← outerDist v0}[y.isSome] ≤ Pr{let x ← evalPureRew (detProver >>= verif) N_max (cont v0)}[x.1.isSome])
    (valid : Nat → List Digest32 → γ → Prop)
    (bad : γ → α → Bool) (B : Nat) (C : ℝ≥0∞)
    (hHitLe : ∀ (j : Fin N_max) (pref : List Digest32) (y : γ),
      pref.length = j.val → valid j.val pref y →
      Pr{let x ← evalPureRew (detProver >>= verif) N_max (stage4RerunAt pref (ok j.val) cont)}[
        (match x.1 with | some a => bad y a | none => false) = true] ≤ C) :
    letI : MeasurableSpace (List Digest32) := ⊤
    letI : MeasurableSpace (Option γ) := ⊤
    let progDet := detProver >>= verif
    (∫⁻ ω : List Digest32,
      (match runView progDet ω with
       | none => 0
       | some v0 =>
           if ok (slotOf v0) v0 = true ∧ slotOf v0 < v0.2.2.length then
             ∫⁻ y : Option γ,
               (match y with
                | none => 0
                | some yv =>
                    letI : Decidable (valid (slotOf v0) (v0.2.2.take (slotOf v0)) yv) :=
                      Classical.propDecidable _
                    if valid (slotOf v0) (v0.2.2.take (slotOf v0)) yv then
                      Pr{let x ← (evalPureRew progDet N_max
                        (firstSuccessRun (stage4RerunAt (v0.2.2.take (slotOf v0)) (ok (slotOf v0)) cont) B))}[
                          (match x.1 with | some a => bad yv a | none => false) = true]
                    else 0)
               ∂𝒟[outerDist v0]
           else 0)
      ∂𝒟[sampleList (Ans := Digest32) N_max]) ≤ (Q + 1 : ℝ≥0∞) * C := by
  let : MeasurableSpace (List Digest32) := ⊤
  let : MeasurableSpace (Option γ) := ⊤
  set progDet := detProver >>= verif
  obtain ⟨yStar, hyValid, hSup⟩ :=
    ack_firstSuccess_sup_le hQG slotOf ok hOk cont outerDist hOuterLe valid bad B
  refine hSup.trans ?_
  let W : Fin N_max → List Digest32 → ℝ≥0∞ := fun j pref =>
    ∫⁻ tail : List Digest32,
      (match runView progDet (pref ++ tail) with
       | none => 0
       | some v0 =>
           if ok j.val v0 = true then
             match yStar j.val pref with
             | none => 0
             | some yv =>
                 Pr{let x ← evalPureRew progDet N_max (cont v0)}[
                   (match x.1 with | some a => bad yv a | none => false) = true]
           else 0)
      ∂𝒟[sampleList (Ans := Digest32) (N_max - j.val)]
  have hSplit :
      (∫⁻ ω : List Digest32,
        (match runView progDet ω with
         | none => 0
         | some v0 =>
             if ok (slotOf v0) v0 = true ∧ slotOf v0 < N_max then
               match yStar (slotOf v0) (ω.take (slotOf v0)) with
               | none => 0
               | some yv =>
                   Pr{let x ← evalPureRew progDet N_max (cont v0)}[
                     (match x.1 with | some a => bad yv a | none => false) = true]
             else 0)
        ∂𝒟[sampleList (Ans := Digest32) N_max]) ≤
      ∑ j : Fin N_max, ∫⁻ pref : List Digest32, W j pref ∂𝒟[sampleList (Ans := Digest32) j.val] := by
    have hEqSum :
        (∑ j : Fin N_max, ∫⁻ pref : List Digest32, W j pref ∂𝒟[sampleList (Ans := Digest32) j.val]) =
        ∫⁻ ω : List Digest32,
          (∑ j : Fin N_max,
            match runView progDet ω with
            | none => 0
            | some v0 =>
                if ok j.val v0 = true then
                  match yStar j.val (ω.take j.val) with
                  | none => 0
                  | some yv =>
                      Pr{let x ← evalPureRew progDet N_max (cont v0)}[
                        (match x.1 with | some a => bad yv a | none => false) = true]
                else 0)
          ∂𝒟[sampleList (Ans := Digest32) N_max] := by
      rw [MeasureTheory.lintegral_finsetSum _ fun _ _ => Measurable.of_discrete]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [lintegral_sampleList_split j.val (Nat.le_of_lt j.isLt)]
      refine MeasureTheory.lintegral_congr_ae
        (evalDist.ae_of_forall_mem_support _ _ MeasurableSet.of_discrete fun pref hPref => ?_)
      have hPrefLen : pref.length = j.val := length_of_mem_support_sampleList j.val pref hPref
      dsimp only [W]
      refine MeasureTheory.lintegral_congr_ae (Filter.Eventually.of_forall fun tail => ?_)
      dsimp only
      rw [List.take_left' hPrefLen]
    rw [hEqSum]
    refine MeasureTheory.lintegral_mono fun ω => ?_
    cases runView progDet ω with
    | none => simp
    | some v0 =>
        dsimp only
        split_ifs with hCond
        · let j0 : Fin N_max := ⟨slotOf v0, hCond.2⟩
          refine le_trans ?_ (Finset.single_le_sum (fun _ _ => bot_le) (Finset.mem_univ j0))
          dsimp only [j0]; rw [ite_eq_left hCond.1]
        · exact bot_le
  refine hSplit.trans (sum_prefix_le_of_uniqueAfterProver hQ hUniq W C ?_ ?_)
  · intro j pref hLen _
    dsimp only [W]
    cases hy : yStar j.val pref with
    | none =>
        have hZ : (∫⁻ tail : List Digest32,
            (match runView progDet (pref ++ tail) with
             | none => 0
             | some v0 => if ok j.val v0 = true then 0 else 0)
            ∂𝒟[sampleList (Ans := Digest32) (N_max - j.val)]) = 0 :=
          (MeasureTheory.lintegral_eq_zero_iff Measurable.of_discrete).mpr
            (Filter.Eventually.of_forall fun tail => by dsimp only; cases runView progDet (pref ++ tail) <;> simp)
        rw [hZ]; exact bot_le
    | some yv =>
        have hTrialEq := evalPureRew_stage4RerunAt progDet hQG hLen (Nat.le_of_lt j.isLt) (ok j.val) cont
        have hEqTr :
            (∫⁻ tail : List Digest32,
              (match runView progDet (pref ++ tail) with
               | none => 0
               | some v0 =>
                   if ok j.val v0 = true then
                     Pr{let x ← evalPureRew progDet N_max (cont v0)}[
                       (match x.1 with | some a => bad yv a | none => false) = true]
                   else 0)
              ∂𝒟[sampleList (Ans := Digest32) (N_max - j.val)]) =
            Pr{let x ← evalPureRew progDet N_max (stage4RerunAt pref (ok j.val) cont)}[
              (match x.1 with | some a => bad yv a | none => false) = true] := by
          rw [prEvent_congr hTrialEq, prEvent_bind_eq_lintegral_of_discrete]
          refine MeasureTheory.lintegral_congr_ae (Filter.Eventually.of_forall fun tail => ?_)
          dsimp only
          cases runView progDet (pref ++ tail) with
          | none => simp
          | some v0 =>
              dsimp only
              split_ifs
              · rw [prEvent_map_eq]
              · simp
        rw [hEqTr]
        exact hHitLe j pref yv hLen (hyValid j.val pref yv hy)
  · intro j pref _ hNoHit
    dsimp only [W]
    refine (MeasureTheory.lintegral_eq_zero_iff Measurable.of_discrete).mpr
      (Filter.Eventually.of_forall fun tail => ?_)
    dsimp only
    cases hR : runView progDet (pref ++ tail) with
    | none => rfl
    | some v0 =>
        dsimp only
        split_ifs with hOkj
        · exact False.elim (hNoHit ⟨tail, v0, hR, hOkOpt j.val v0 hOkj⟩)
        · rfl

lemma sampleList_martingale_weighted_bound {N : Nat}
    (X Y : Fin N → List Digest32 → Digest32 → Bool)
    (w : Fin N → List Digest32 → ℝ≥0∞) (W_max : ℝ≥0∞)
    (hCond : ∀ (t : Fin N) (pref : List Digest32), pref.length = t.val →
      Pr{let a ← ($ᵗ Digest32 : ProbComp Digest32)}[Y t pref a = true] ≤
        w t pref * Pr{let a ← ($ᵗ Digest32 : ProbComp Digest32)}[X t pref a = true])
    (hSum : ∀ (ω : List Digest32) (hLen : ω.length = N),
      (∑ t : Fin N, if X t (ω.take t.val) (ω[t.val]'(hLen.symm ▸ t.isLt)) = true then
        w t (ω.take t.val) else 0) ≤ W_max) :
    Pr{let ω ← sampleList (Ans := Digest32) N}[∃ t : Fin N,
      Y t (ω.take t.val) (ω[t.val]?.getD default) = true] ≤ W_max := by
  classical
  let : MeasurableSpace (List Digest32) := ⊤
  let : MeasurableSpace Digest32 := ⊤
  have hStep : ∀ (t : Fin N) (g : List Digest32 → Digest32 → ℝ≥0∞),
      (∫⁻ ω : List Digest32, g (ω.take t.val) (ω[t.val]?.getD default) ∂𝒟[sampleList (Ans := Digest32) N]) =
      ∫⁻ pref : List Digest32,
        (∫⁻ a : Digest32, g pref a ∂𝒟[($ᵗ Digest32 : ProbComp Digest32)])
        ∂𝒟[sampleList (Ans := Digest32) t.val] := by
    intro t g
    rw [lintegral_sampleList_split t.val (Nat.le_of_lt t.isLt)]
    refine MeasureTheory.lintegral_congr_ae
      (evalDist.ae_of_forall_mem_support _ _ MeasurableSet.of_discrete fun pref hPref => ?_)
    have hPrefLen : pref.length = t.val := length_of_mem_support_sampleList t.val pref hPref
    have hSplit1 : sampleList (Ans := Digest32) (N - t.val) =ᵈ
        (do let a ← ($ᵗ Digest32 : ProbComp Digest32)
            let rest ← sampleList (Ans := Digest32) (N - (t.val + 1))
            pure (a :: rest)) := by
      have h1 : N - t.val = 1 + (N - (t.val + 1)) := by omega
      rw [h1]
      refine (evalDistEq_sampleList_add 1 (N - (t.val + 1))).trans ?_
      simp only [sampleList, bind_assoc, pure_bind, List.cons_append, List.nil_append]
      exact EvalDistEq.rfl
    dsimp only
    rw [hSplit1.evalDist_eq, lintegral_evalDist_bind_of_discrete _ _ Measurable.of_discrete]
    refine MeasureTheory.lintegral_congr_ae (Filter.Eventually.of_forall fun a => ?_)
    dsimp only
    rw [lintegral_evalDist_bind_of_discrete _ _ Measurable.of_discrete]
    have hConst : ∀ rest : List Digest32,
        (∫⁻ tl : List Digest32, g ((pref ++ tl).take t.val) ((pref ++ tl)[t.val]?.getD default)
          ∂𝒟[(pure (a :: rest) : ProbComp (List Digest32))]) = g pref a := fun rest => by
      rw [evalDist_pure, MeasureTheory.lintegral_dirac, List.take_left' hPrefLen,
        List.getElem?_append_right (by omega), hPrefLen, Nat.sub_self]
      rfl
    simp_rw [hConst]
    rw [MeasureTheory.lintegral_const, evalDist_apply_univ_eq_one, mul_one]
  have hUnion :
      Pr{let ω ← sampleList (Ans := Digest32) N}[∃ t : Fin N, Y t (ω.take t.val) (ω[t.val]?.getD default) = true] ≤
      ∫⁻ ω : List Digest32,
        (∑ t : Fin N, if Y t (ω.take t.val) (ω[t.val]?.getD default) = true then (1 : ℝ≥0∞) else 0)
        ∂𝒟[sampleList (Ans := Digest32) N] := by
    rw [prEvent_eq_evalDist_of_discrete]
    have hInd : evalDist (sampleList (Ans := Digest32) N)
          {ω | ∃ t : Fin N, Y t (ω.take t.val) (ω[t.val]?.getD default) = true} =
        ∫⁻ ω : List Digest32,
          Set.indicator {ω | ∃ t : Fin N, Y t (ω.take t.val) (ω[t.val]?.getD default) = true} (fun _ => (1 : ℝ≥0∞)) ω
          ∂𝒟[sampleList (Ans := Digest32) N] := by
      rw [MeasureTheory.lintegral_indicator_const MeasurableSet.of_discrete, one_mul]
    rw [hInd]
    refine MeasureTheory.lintegral_mono fun ω => ?_
    by_cases hEx : ∃ t : Fin N, Y t (ω.take t.val) (ω[t.val]?.getD default) = true
    · rcases hEx with ⟨t0, ht0⟩
      rw [Set.indicator_of_mem (show ω ∈ {ω | ∃ t : Fin N, Y t (ω.take t.val) (ω[t.val]?.getD default) = true} from ⟨t0, ht0⟩)]
      refine le_trans ?_ (Finset.single_le_sum (fun _ _ => bot_le) (Finset.mem_univ t0))
      rw [ite_eq_left ht0]
    · rw [Set.indicator_of_notMem hEx]; exact bot_le
  refine hUnion.trans ?_
  calc (∫⁻ ω : List Digest32,
          (∑ t : Fin N, if Y t (ω.take t.val) (ω[t.val]?.getD default) = true then (1 : ℝ≥0∞) else 0)
          ∂𝒟[sampleList (Ans := Digest32) N])
      = ∑ t : Fin N, ∫⁻ ω : List Digest32,
          (if Y t (ω.take t.val) (ω[t.val]?.getD default) = true then (1 : ℝ≥0∞) else 0)
          ∂𝒟[sampleList (Ans := Digest32) N] :=
        MeasureTheory.lintegral_finsetSum _ fun _ _ => Measurable.of_discrete
    _ = ∑ t : Fin N, ∫⁻ pref : List Digest32,
          Pr{let a ← ($ᵗ Digest32 : ProbComp Digest32)}[Y t pref a = true]
          ∂𝒟[sampleList (Ans := Digest32) t.val] := by
        refine Finset.sum_congr rfl fun t _ => ?_
        rw [hStep t (fun pref a => if Y t pref a = true then 1 else 0)]
        refine MeasureTheory.lintegral_congr_ae (Filter.Eventually.of_forall fun pref => ?_)
        dsimp only
        rw [prEvent_eq_evalDist_of_discrete]
        have hind : (fun a : Digest32 => if Y t pref a = true then (1 : ℝ≥0∞) else 0) =
            Set.indicator {a : Digest32 | Y t pref a = true} (fun _ => 1) := by ext a; simp [Set.indicator]
        rw [hind, MeasureTheory.lintegral_indicator_const MeasurableSet.of_discrete, one_mul]
    _ ≤ ∑ t : Fin N, ∫⁻ pref : List Digest32,
          w t pref * Pr{let a ← ($ᵗ Digest32 : ProbComp Digest32)}[X t pref a = true]
          ∂𝒟[sampleList (Ans := Digest32) t.val] :=
        Finset.sum_le_sum fun t _ => MeasureTheory.lintegral_mono_ae
          (evalDist.ae_of_forall_mem_support _ _ MeasurableSet.of_discrete fun pref hPref =>
            hCond t pref (length_of_mem_support_sampleList t.val pref hPref))
    _ = ∑ t : Fin N, ∫⁻ ω : List Digest32,
          (if X t (ω.take t.val) (ω[t.val]?.getD default) = true then w t (ω.take t.val) else 0)
          ∂𝒟[sampleList (Ans := Digest32) N] := by
        refine Finset.sum_congr rfl fun t _ => ?_
        rw [hStep t (fun pref a => if X t pref a = true then w t pref else 0)]
        refine MeasureTheory.lintegral_congr_ae (Filter.Eventually.of_forall fun pref => ?_)
        dsimp only
        rw [prEvent_eq_evalDist_of_discrete]
        have hind : (fun a : Digest32 => if X t pref a = true then w t pref else 0) =
            Set.indicator {a : Digest32 | X t pref a = true} (fun _ => w t pref) := by ext a; simp [Set.indicator]
        rw [hind, MeasureTheory.lintegral_indicator_const MeasurableSet.of_discrete]
    _ = ∫⁻ ω : List Digest32,
          (∑ t : Fin N, if X t (ω.take t.val) (ω[t.val]?.getD default) = true then w t (ω.take t.val) else 0)
          ∂𝒟[sampleList (Ans := Digest32) N] :=
        (MeasureTheory.lintegral_finsetSum _ fun _ _ => Measurable.of_discrete).symm
    _ ≤ ∫⁻ _ω : List Digest32, W_max ∂𝒟[sampleList (Ans := Digest32) N] := by
        refine MeasureTheory.lintegral_mono_ae
          (evalDist.ae_of_forall_mem_support _ _ MeasurableSet.of_discrete fun ω hω => ?_)
        have hLen : ω.length = N := length_of_mem_support_sampleList N ω hω
        have hEq : (∑ t : Fin N, if X t (ω.take t.val) (ω[t.val]?.getD default) = true then w t (ω.take t.val) else 0) =
            ∑ t : Fin N, if X t (ω.take t.val) (ω[t.val]'(hLen.symm ▸ t.isLt)) = true then w t (ω.take t.val) else 0 :=
          Finset.sum_congr rfl fun t _ => by rw [List.getElem?_eq_getElem (hLen.symm ▸ t.isLt)]; rfl
        rw [hEq]; exact hSum ω hLen
    _ = W_max := by rw [MeasureTheory.lintegral_const, evalDist_apply_univ_eq_one, mul_one]

/-! ### Section 5: Generic Expected-Call Bounds for Stage-4 & Double-Check Rewinders -/

lemma expectedCalls_stage4SolveC_le {F POut Full Proj : Type} [FieldModel F] {k : Nat}
    {detProver : OracleComp Sha256ROSpec POut}
    {verif : POut → OracleComp Sha256ROSpec (Option (Full × Proj × List ByteArray))}
    {Q N_max : Nat}
    (hQ : OracleComp.IsTotalQueryBound detProver Q)
    (hQG : OracleComp.IsTotalQueryBound (detProver >>= verif) N_max)
    (decode : Stage4View Proj → Option (DecodedStage4 F k))
    (hUniqC : SlotUniqueAfterProver detProver verif (stage4SlotC decode))
    (hKeyC : KeyMultiplicityBound (detProver >>= verif)
      (fun ch v => stage4OkC decode (ch.getLastD 0) ch v)
      (fun ch => ch.getLastD 0) (fun pref => 2 ^ listDupCount pref))
    (hQle : Q ≤ N_max) (hNmax : N_max < 182 * 2 ^ 121) (hGap : N_max ≤ Q + 2 ^ 121)
    (B : Nat) :
    letI : MeasurableSpace (List Digest32) := ⊤
    let progDet := detProver >>= verif
    (∫⁻ ω : List Digest32,
      (match runView progDet ω with
       | none => 0
       | some v0 => Rewinding.expectedCalls (evalPureRew progDet N_max (stage4SolveC decode B v0)))
      ∂𝒟[sampleList (Ans := Digest32) N_max]) ≤
      (2 : ℝ≥0∞) * (Q + 1 : ℝ≥0∞) := by
  let : MeasurableSpace (List Digest32) := ⊤
  set progDet := detProver >>= verif
  let cont : Stage4View Proj → OracleComp (unifSpec + InternalSeededRerunSpec Digest32 Proj) (Option (Stage4LinOut F k)) :=
    fun v' => pure (stage4SolveBase decode v')
  have hZero : (∫⁻ ω : List Digest32,
      (match runView progDet ω with
       | none => 0
       | some v0 => Rewinding.expectedCalls (evalPureRew progDet N_max (cont v0)))
      ∂𝒟[sampleList (Ans := Digest32) N_max]) = 0 := by
    refine (MeasureTheory.lintegral_eq_zero_iff Measurable.of_discrete).mpr
      (Filter.Eventually.of_forall fun ω => ?_)
    dsimp only
    cases runView progDet ω with
    | none => rfl
    | some v0 => simp [cont, evalPureRew_pure, Rewinding.expectedCalls_pure]
  let keyOf : Stage4View Proj → List Nat := fun v => (decode v).map (·.chainThroughC) |>.getD []
  let slotOfKey : List Nat → Nat := fun ch => ch.getLastD 0
  let okKey : List Nat → Stage4View Proj → Bool := fun ch v => stage4OkC decode (ch.getLastD 0) ch v
  have hOkKey : ∀ ch v, okKey ch v = true → keyOf v = ch := fun ch v h => by
    dsimp only [okKey, stage4OkC, keyOf] at h ⊢
    cases hd : decode v with
    | none => simp [hd] at h
    | some sp =>
        simp only [hd, Bool.and_eq_true, beq_iff_eq, Option.map_some, Option.getD_some] at h ⊢
        exact h.2
  have hOkSlot : ∀ ch v, okKey ch v = true → stage4SlotC decode v = some (slotOfKey ch) := fun ch v h => by
    dsimp only [okKey, stage4OkC, stage4SlotC, slotOfKey] at h ⊢
    cases hd : decode v with
    | none => simp [hd] at h
    | some sp =>
        simp only [hd, Bool.and_eq_true, beq_iff_eq, Option.bind_some] at h ⊢
        simp [h.1.1, h.1.2]
  have hPt : ∀ ω : List Digest32,
      (match runView progDet ω with
       | none => 0
       | some v0 => Rewinding.expectedCalls (evalPureRew progDet N_max (stage4SolveC decode B v0))) ≤
      (match runView progDet ω with
       | none => 0
       | some v0 =>
           let key := keyOf v0
           let b := slotOfKey key
           if okKey key v0 = true ∧ b < v0.2.2.length then
             Pr{let x ← evalPureRew progDet N_max (cont v0)}[x.1.isSome] *
               Rewinding.expectedCalls (evalPureRew progDet N_max
                 (firstSuccessRun (stage4RerunAt (v0.2.2.take b) (okKey key) cont) B))
           else 0) := by
    intro ω
    cases runView progDet ω with
    | none => exact le_rfl
    | some v0 =>
        dsimp only [stage4SolveC]
        cases hd : decode v0 with
        | none => simp [evalPureRew_pure, Rewinding.expectedCalls_pure]
        | some sp0 =>
            dsimp only
            have hKey0 : keyOf v0 = sp0.chainThroughC := by simp [keyOf, hd]
            have hSlot0 : slotOfKey (keyOf v0) = sp0.cSlot := by
              rw [hKey0]; exact sp0.chainThroughC_getLastD
            by_cases hCond : sp0.cSlot < v0.2.2.length ∧ listStrictlyInc sp0.slotsThroughC = true
            · have hGuard : (!(decide (sp0.cSlot < v0.2.2.length) && listStrictlyInc sp0.slotsThroughC)) = false := by
                simp [hCond.1, hCond.2]
              have hOk0 : okKey (keyOf v0) v0 = true := by
                dsimp only [okKey, stage4OkC]
                rw [hd, hKey0, sp0.chainThroughC_getLastD]
                simp [hCond.2]
              have hOkEq : okKey (keyOf v0) = stage4OkC decode sp0.cSlot sp0.chainThroughC := by
                funext v'; dsimp only [okKey]; rw [hKey0, sp0.chainThroughC_getLastD]
              rw [hGuard]
              simp only [Bool.false_eq_true, ↓reduceIte, hSlot0, hCond.1, hOk0, and_self, hOkEq]
              cases hb : stage4SolveBase decode v0 with
              | none => simp [evalPureRew_pure, Rewinding.expectedCalls_pure]
              | some o0 =>
                  have hP1 : Pr{let x ← evalPureRew progDet N_max (cont v0)}[x.1.isSome] = 1 := by
                    simp [cont, evalPureRew_pure, hb]
                  let : MeasurableSpace (Option (Stage4LinOut F k) × Nat) := ⊤
                  rw [hP1, one_mul, evalPureRew_bind, Rewinding.expectedCalls_bind]
                  refine le_of_eq ?_
                  rw [expectedCalls_eq_lintegral_snd]
                  refine MeasureTheory.lintegral_congr_ae (Filter.Eventually.of_forall fun ⟨opt1, c1⟩ => ?_)
                  cases opt1 with
                  | none => simp [evalPureRew_pure, Rewinding.expectedCalls_pure]
                  | some o1 =>
                      dsimp only
                      split_ifs <;> simp [evalPureRew_pure, Rewinding.expectedCalls_pure]
            · have hGuard : (!(decide (sp0.cSlot < v0.2.2.length) && listStrictlyInc sp0.slotsThroughC)) = true := by
                by_cases h1 : sp0.cSlot < v0.2.2.length <;> by_cases h2 : listStrictlyInc sp0.slotsThroughC = true <;> simp_all
              rw [hGuard]
              simp [evalPureRew_pure, Rewinding.expectedCalls_pure]
  refine (MeasureTheory.lintegral_mono hPt).trans ?_
  have hM_int :
      (∑ t ∈ Finset.range Q,
        ∫⁻ ω : List Digest32, ((2 ^ listDupCount (ω.take t) : Nat) : ℝ≥0∞) ∂𝒟[sampleList (Ans := Digest32) N_max]) +
      (∫⁻ ω : List Digest32, ((2 ^ listDupCount ω : Nat) : ℝ≥0∞) ∂𝒟[sampleList (Ans := Digest32) N_max]) ≤
        2 * (Q + 1 : ℝ≥0∞) := by
    simpa using sum_lintegral_two_pow_listDupCount_le_two hQle hNmax hGap
  have hCost := ack_firstSuccess_cost_key_le hQ hQG hUniqC keyOf slotOfKey okKey hOkKey hOkSlot
    (fun pref => 2 ^ listDupCount pref) hKeyC
    (fun ω b => Nat.pow_le_pow_right (by norm_num) (listDupCount_take_le ω b))
    2 hM_int cont B
  refine hCost.trans ?_
  rw [hZero, add_zero]

private lemma expectedCalls_stage4SolveU_step_le {F Full Proj : Type} [FieldModel F] {k : Nat}
    (progDet : OracleComp Sha256ROSpec (Option (Full × Proj × List ByteArray)))
    (N_max B : Nat) (j : Fin k)
    (cont : Stage4View Proj → OracleComp (unifSpec + InternalSeededRerunSpec Digest32 Proj) (Option (Stage4LinOut F k)))
    (v0 : Stage4View Proj) (okV : Stage4View Proj → Bool) (b_r : Nat) :
    let fs := firstSuccessRun (stage4RerunAt (v0.2.2.take b_r) okV cont) B
    Rewinding.expectedCalls (evalPureRew progDet N_max (do
      match ← cont v0 with
      | none => pure none
      | some o0 => do
          match ← fs with
          | none => pure none
          | some o1 =>
              let x0 := o0.uL j; let y0 := o0.uR j
              let x1 := o1.uL j; let y1 := o1.uR j
              let det01 := x0 * y1 - x1 * y0
              if det01 == 0 then pure none
              else do
                match ← fs with
                | none => pure none
                | some o2 =>
                    let x2 := o2.uL j; let y2 := o2.uR j
                    let det12 := x1 * y2 - x2 * y1
                    let det20 := x2 * y0 - x0 * y2
                    let det := det12 + det20 + det01
                    if det == 0 then pure none
                    else
                      let invDet := det⁻¹
                      pure (some (stage4LinComb3Out (det12 * invDet) o0 (det20 * invDet) o1 (det01 * invDet) o2)))) ≤
    Rewinding.expectedCalls (evalPureRew progDet N_max (cont v0)) +
      2 * (Pr{let x ← evalPureRew progDet N_max (cont v0)}[x.1.isSome] *
        Rewinding.expectedCalls (evalPureRew progDet N_max fs)) := by
  intro fs
  let : MeasurableSpace (Option (Stage4LinOut F k) × Nat) := ⊤
  rw [evalPureRew_bind, Rewinding.expectedCalls_bind]
  have hInner : ∀ x : Option (Stage4LinOut F k) × Nat,
      Rewinding.expectedCalls
        (evalPureRew progDet N_max (match x.1 with
          | none => pure none
          | some o0 => do
              match ← fs with
              | none => pure none
              | some o1 =>
                  let x0 := o0.uL j; let y0 := o0.uR j
                  let x1 := o1.uL j; let y1 := o1.uR j
                  let det01 := x0 * y1 - x1 * y0
                  if det01 == 0 then pure none
                  else do
                    match ← fs with
                    | none => pure none
                    | some o2 =>
                        let x2 := o2.uL j; let y2 := o2.uR j
                        let det12 := x1 * y2 - x2 * y1
                        let det20 := x2 * y0 - x0 * y2
                        let det := det12 + det20 + det01
                        if det == 0 then pure none
                        else
                          let invDet := det⁻¹
                          pure (some (stage4LinComb3Out (det12 * invDet) o0 (det20 * invDet) o1 (det01 * invDet) o2))) >>=
          fun q => pure (q.1, x.2 + q.2)) ≤
      (x.2 : ℝ≥0∞) + if x.1.isSome then 2 * Rewinding.expectedCalls (evalPureRew progDet N_max fs) else 0 := by
    intro ⟨opt0, c0⟩
    have hShift : ∀ (m : ProbComp (Option (Stage4LinOut F k) × Nat)),
        Rewinding.expectedCalls (m >>= fun q => pure (q.1, c0 + q.2)) =
        (c0 : ℝ≥0∞) + Rewinding.expectedCalls m := fun m => by
      have hMap : (m >>= fun q => pure (q.1, c0 + q.2)) =
          ((fun q : Option (Stage4LinOut F k) × Nat => (q.1, q.2 + c0)) <$> m) := by
        rw [map_eq_bind_pure_comp]; congr 1; funext ⟨a, c⟩; simp [Nat.add_comm]
      rw [hMap, expectedCalls_map_add_const, add_comm]
    rw [hShift]
    cases opt0 with
    | none => simp [evalPureRew_pure, Rewinding.expectedCalls_pure]
    | some o0 =>
        simp only [Option.isSome_some, ↓reduceIte]
        gcongr
        rw [evalPureRew_bind, Rewinding.expectedCalls_bind]
        have hInner1 : ∀ y : Option (Stage4LinOut F k) × Nat,
            Rewinding.expectedCalls
              (evalPureRew progDet N_max (match y.1 with
                | none => pure none
                | some o1 =>
                    let det01 := o0.uL j * o1.uR j - o1.uL j * o0.uR j
                    if det01 == 0 then pure none
                    else do
                      match ← fs with
                      | none => pure none
                      | some o2 =>
                          let det12 := o1.uL j * o2.uR j - o2.uL j * o1.uR j
                          let det20 := o2.uL j * o0.uR j - o0.uL j * o2.uR j
                          let det := det12 + det20 + det01
                          if det == 0 then pure none
                          else
                            let invDet := det⁻¹
                            pure (some (stage4LinComb3Out (det12 * invDet) o0 (det20 * invDet) o1 (det01 * invDet) o2))) >>=
                fun q => pure (q.1, y.2 + q.2)) ≤
            (y.2 : ℝ≥0∞) + Rewinding.expectedCalls (evalPureRew progDet N_max fs) := by
          intro ⟨opt1, c1⟩
          have hShift1 : ∀ (m : ProbComp (Option (Stage4LinOut F k) × Nat)),
              Rewinding.expectedCalls (m >>= fun q => pure (q.1, c1 + q.2)) =
              (c1 : ℝ≥0∞) + Rewinding.expectedCalls m := fun m => by
            have hMap : (m >>= fun q => pure (q.1, c1 + q.2)) =
                ((fun q : Option (Stage4LinOut F k) × Nat => (q.1, q.2 + c1)) <$> m) := by
              rw [map_eq_bind_pure_comp]; congr 1; funext ⟨a, c⟩; simp [Nat.add_comm]
            rw [hMap, expectedCalls_map_add_const, add_comm]
          rw [hShift1]
          cases opt1 with
          | none => simp [evalPureRew_pure, Rewinding.expectedCalls_pure]
          | some o1 =>
              dsimp only
              split_ifs
              · simp [evalPureRew_pure, Rewinding.expectedCalls_pure]
              · gcongr
                rw [evalPureRew_bind, Rewinding.expectedCalls_bind, expectedCalls_eq_lintegral_snd]
                refine MeasureTheory.lintegral_mono fun ⟨opt2, c2⟩ => ?_
                cases opt2 with
                | none => simp [evalPureRew_pure, Rewinding.expectedCalls_pure]
                | some o2 =>
                    dsimp only
                    split_ifs <;> simp [evalPureRew_pure, Rewinding.expectedCalls_pure]
        refine (MeasureTheory.lintegral_mono hInner1).trans ?_
        rw [MeasureTheory.lintegral_add_right _ measurable_const,
          ← expectedCalls_eq_lintegral_snd,
          MeasureTheory.lintegral_const, evalDist_apply_univ_eq_one, mul_one, two_mul]
  refine (MeasureTheory.lintegral_mono hInner).trans ?_
  rw [MeasureTheory.lintegral_add_left Measurable.of_discrete, ← expectedCalls_eq_lintegral_snd]
  have hInd : (∫⁻ x : Option (Stage4LinOut F k) × Nat,
        (if x.1.isSome then 2 * Rewinding.expectedCalls (evalPureRew progDet N_max fs) else 0)
        ∂𝒟[evalPureRew progDet N_max (cont v0)]) =
      2 * (Pr{let x ← evalPureRew progDet N_max (cont v0)}[x.1.isSome] *
        Rewinding.expectedCalls (evalPureRew progDet N_max fs)) := by
    have hind : (fun x : Option (Stage4LinOut F k) × Nat =>
        if x.1.isSome then 2 * Rewinding.expectedCalls (evalPureRew progDet N_max fs) else 0) =
        Set.indicator {x | x.1.isSome} (fun _ => 2 * Rewinding.expectedCalls (evalPureRew progDet N_max fs)) := by
      ext x; simp [Set.indicator]
    rw [hind, MeasureTheory.lintegral_indicator_const MeasurableSet.of_discrete,
      ← prEvent_eq_evalDist_of_discrete]; ring
  rw [hInd]

lemma expectedCalls_stage4SolveU_le {F POut Full Proj : Type} [FieldModel F] {k : Nat}
    {detProver : OracleComp Sha256ROSpec POut}
    {verif : POut → OracleComp Sha256ROSpec (Option (Full × Proj × List ByteArray))}
    {Q N_max : Nat}
    (hQ : OracleComp.IsTotalQueryBound detProver Q)
    (hQG : OracleComp.IsTotalQueryBound (detProver >>= verif) N_max)
    (decode : Stage4View Proj → Option (DecodedStage4 F k))
    (hUniqC : SlotUniqueAfterProver detProver verif (stage4SlotC decode))
    (hUniqU : ∀ j : Fin k, SlotUniqueAfterProver detProver verif (stage4SlotU decode j))
    (hKeyC : KeyMultiplicityBound (detProver >>= verif)
      (fun ch v => stage4OkC decode (ch.getLastD 0) ch v)
      (fun ch => ch.getLastD 0) (fun pref => 2 ^ listDupCount pref))
    (hKeyU : ∀ j : Fin k, KeyMultiplicityBound (detProver >>= verif)
      (fun ch v => stage4OkU decode j (ch.getLastD 0) ch v)
      (fun ch => ch.getLastD 0) (fun pref => 2 ^ listDupCount pref))
    (hQle : Q ≤ N_max) (hNmax : N_max < 182 * 2 ^ 121) (hGap : N_max ≤ Q + 2 ^ 121)
    (B : Nat) :
    ∀ rem : Nat,
      letI : MeasurableSpace (List Digest32) := ⊤
      let progDet := detProver >>= verif
      (∫⁻ ω : List Digest32,
        (match runView progDet ω with
         | none => 0
         | some v0 => Rewinding.expectedCalls (evalPureRew progDet N_max (stage4SolveU decode B rem v0)))
        ∂𝒟[sampleList (Ans := Digest32) N_max]) ≤
        ((2 : ℝ≥0∞) * ((2 * 3 ^ rem - 1 : Nat) : ℝ≥0∞)) * (Q + 1 : ℝ≥0∞) := by
  intro rem
  induction rem with
  | zero =>
      have hC := expectedCalls_stage4SolveC_le hQ hQG decode hUniqC hKeyC hQle hNmax hGap B
      simpa [stage4SolveU] using hC
  | succ rem ih =>
      let : MeasurableSpace (List Digest32) := ⊤
      set progDet := detProver >>= verif
      by_cases hlt : rem < k
      · let j : Fin k := ⟨k - 1 - rem, by omega⟩
        let cont := stage4SolveU decode B rem
        let keyOf : Stage4View Proj → List Nat := fun v => (decode v).map (·.chainThroughU j) |>.getD []
        let slotOfKey : List Nat → Nat := fun ch => ch.getLastD 0
        let okKey : List Nat → Stage4View Proj → Bool := fun ch v => stage4OkU decode j (ch.getLastD 0) ch v
        have hOkKey : ∀ ch v, okKey ch v = true → keyOf v = ch := fun ch v h => by
          dsimp only [okKey, stage4OkU, keyOf] at h ⊢
          cases hd : decode v with
          | none => simp [hd] at h
          | some sp =>
              simp only [hd, Bool.and_eq_true, beq_iff_eq, Option.map_some, Option.getD_some] at h ⊢
              exact h.2
        have hOkSlot : ∀ ch v, okKey ch v = true → stage4SlotU decode j v = some (slotOfKey ch) := fun ch v h => by
          dsimp only [okKey, stage4OkU, stage4SlotU, slotOfKey] at h ⊢
          cases hd : decode v with
          | none => simp [hd] at h
          | some sp =>
              simp only [hd, Bool.and_eq_true, beq_iff_eq, Option.bind_some] at h ⊢
              simp [h.1.1, h.1.2]
        have hPt : ∀ ω : List Digest32,
            (match runView progDet ω with
             | none => 0
             | some v0 => Rewinding.expectedCalls (evalPureRew progDet N_max (stage4SolveU decode B (rem + 1) v0))) ≤
            (match runView progDet ω with
             | none => 0
             | some v0 => Rewinding.expectedCalls (evalPureRew progDet N_max (cont v0))) +
            2 * (match runView progDet ω with
             | none => 0
             | some v0 =>
                 let key := keyOf v0
                 let b := slotOfKey key
                 if okKey key v0 = true ∧ b < v0.2.2.length then
                   Pr{let x ← evalPureRew progDet N_max (cont v0)}[x.1.isSome] *
                     Rewinding.expectedCalls (evalPureRew progDet N_max
                       (firstSuccessRun (stage4RerunAt (v0.2.2.take b) (okKey key) cont) B))
                 else 0) := by
          intro ω
          cases runView progDet ω with
          | none => simp
          | some v0 =>
              dsimp only [stage4SolveU]
              rw [dite_eq_left hlt]
              cases hd : decode v0 with
              | none => simp [evalPureRew_pure, Rewinding.expectedCalls_pure]
              | some sp0 =>
                  dsimp only
                  have hKey0 : keyOf v0 = sp0.chainThroughU j := by simp [keyOf, hd]
                  have hSlot0 : slotOfKey (keyOf v0) = sp0.uSlots j := by
                    rw [hKey0]; exact sp0.chainThroughU_getLastD j
                  by_cases hCond : sp0.uSlots j < v0.2.2.length ∧ listStrictlyInc (sp0.slotsThroughU j) = true
                  · have hGuard : (!(decide (sp0.uSlots j < v0.2.2.length) && listStrictlyInc (sp0.slotsThroughU j))) = false := by
                      simp [hCond.1, hCond.2]
                    have hOk0 : okKey (keyOf v0) v0 = true := by
                      dsimp only [okKey, stage4OkU]
                      rw [hd, hKey0, sp0.chainThroughU_getLastD j]
                      simp [hCond.2]
                    have hOkEq : okKey (keyOf v0) = stage4OkU decode j (sp0.uSlots j) (sp0.chainThroughU j) := by
                      funext v'; dsimp only [okKey]; rw [hKey0, sp0.chainThroughU_getLastD j]
                    rw [hGuard]
                    simp only [Bool.false_eq_true, ↓reduceIte, hSlot0, hCond.1, hOk0, and_self, hOkEq]
                    exact expectedCalls_stage4SolveU_step_le progDet N_max B j cont v0
                      (stage4OkU decode j (sp0.uSlots j) (sp0.chainThroughU j)) (sp0.uSlots j)
                  · have hGuard : (!(decide (sp0.uSlots j < v0.2.2.length) && listStrictlyInc (sp0.slotsThroughU j))) = true := by
                      by_cases h1 : sp0.uSlots j < v0.2.2.length <;> by_cases h2 : listStrictlyInc (sp0.slotsThroughU j) = true <;> simp_all
                    rw [hGuard]
                    simp [evalPureRew_pure, Rewinding.expectedCalls_pure]
        refine (MeasureTheory.lintegral_mono hPt).trans ?_
        rw [MeasureTheory.lintegral_add_left Measurable.of_discrete,
          MeasureTheory.lintegral_const_mul _ Measurable.of_discrete]
        have hM_int :
            (∑ t ∈ Finset.range Q,
              ∫⁻ ω : List Digest32, ((2 ^ listDupCount (ω.take t) : Nat) : ℝ≥0∞) ∂𝒟[sampleList (Ans := Digest32) N_max]) +
            (∫⁻ ω : List Digest32, ((2 ^ listDupCount ω : Nat) : ℝ≥0∞) ∂𝒟[sampleList (Ans := Digest32) N_max]) ≤
              2 * (Q + 1 : ℝ≥0∞) := by
          simpa using sum_lintegral_two_pow_listDupCount_le_two hQle hNmax hGap
        have hCost := ack_firstSuccess_cost_key_le hQ hQG (hUniqU j) keyOf slotOfKey okKey hOkKey hOkSlot
          (fun pref => 2 ^ listDupCount pref) (hKeyU j)
          (fun ω b => Nat.pow_le_pow_right (by norm_num) (listDupCount_take_le ω b))
          2 hM_int cont B
        have hPow : 1 ≤ 2 * 3 ^ rem := by have := Nat.one_le_pow rem 3 (by norm_num); omega
        have hNat : 3 * (2 * 3 ^ rem - 1) + 2 = 2 * 3 ^ (rem + 1) - 1 := by rw [pow_succ]; omega
        calc _ ≤ (∫⁻ ω : List Digest32, (match runView progDet ω with | none => 0 | some v0 => Rewinding.expectedCalls (evalPureRew progDet N_max (cont v0))) ∂𝒟[sampleList (Ans := Digest32) N_max]) +
              2 * (2 * (Q + 1 : ℝ≥0∞) + ∫⁻ ω : List Digest32, (match runView progDet ω with | none => 0 | some v0 => Rewinding.expectedCalls (evalPureRew progDet N_max (cont v0))) ∂𝒟[sampleList (Ans := Digest32) N_max]) :=
              add_le_add le_rfl (mul_le_mul_of_nonneg_left hCost (by positivity))
          _ = 3 * (∫⁻ ω : List Digest32, (match runView progDet ω with | none => 0 | some v0 => Rewinding.expectedCalls (evalPureRew progDet N_max (cont v0))) ∂𝒟[sampleList (Ans := Digest32) N_max]) +
              2 * (2 * (Q + 1 : ℝ≥0∞)) := by ring
          _ ≤ 3 * (((2 : ℝ≥0∞) * ((2 * 3 ^ rem - 1 : Nat) : ℝ≥0∞)) * (Q + 1 : ℝ≥0∞)) + 2 * ((2 : ℝ≥0∞) * (Q + 1 : ℝ≥0∞)) :=
              add_le_add (mul_le_mul_of_nonneg_left ih (by positivity)) le_rfl
          _ = ((2 : ℝ≥0∞) * (((3 * (2 * 3 ^ rem - 1) + 2 : Nat) : ℝ≥0∞))) * (Q + 1 : ℝ≥0∞) := by push_cast; ring
          _ = ((2 : ℝ≥0∞) * ((2 * 3 ^ (rem + 1) - 1 : Nat) : ℝ≥0∞)) * (Q + 1 : ℝ≥0∞) := by rw [hNat]
      · have hZero : (∫⁻ ω : List Digest32,
            (match runView progDet ω with
             | none => 0
             | some v0 => Rewinding.expectedCalls (evalPureRew progDet N_max (stage4SolveU decode B (rem + 1) v0)))
            ∂𝒟[sampleList (Ans := Digest32) N_max]) = 0 :=
          (MeasureTheory.lintegral_eq_zero_iff Measurable.of_discrete).mpr
            (Filter.Eventually.of_forall fun ω => by
              dsimp only
              cases runView progDet ω with
              | none => rfl
              | some v0 => simp [stage4SolveU, hlt, evalPureRew_pure, Rewinding.expectedCalls_pure])
        dsimp only; rw [hZero]; exact bot_le

lemma expectedCalls_stage4SolveW_le {F POut Full Proj : Type} [FieldModel F] {k : Nat}
    {detProver : OracleComp Sha256ROSpec POut}
    {verif : POut → OracleComp Sha256ROSpec (Option (Full × Proj × List ByteArray))}
    {Q N_max : Nat}
    (hQ : OracleComp.IsTotalQueryBound detProver Q)
    (hQG : OracleComp.IsTotalQueryBound (detProver >>= verif) N_max)
    (decode : Stage4View Proj → Option (DecodedStage4 F k))
    (hUniqW : SlotUniqueAfterProver detProver verif (stage4SlotW decode))
    (hUniqC : SlotUniqueAfterProver detProver verif (stage4SlotC decode))
    (hUniqU : ∀ j : Fin k, SlotUniqueAfterProver detProver verif (stage4SlotU decode j))
    (hKeyC : KeyMultiplicityBound (detProver >>= verif)
      (fun ch v => stage4OkC decode (ch.getLastD 0) ch v)
      (fun ch => ch.getLastD 0) (fun pref => 2 ^ listDupCount pref))
    (hKeyU : ∀ j : Fin k, KeyMultiplicityBound (detProver >>= verif)
      (fun ch v => stage4OkU decode j (ch.getLastD 0) ch v)
      (fun ch => ch.getLastD 0) (fun pref => 2 ^ listDupCount pref))
    (hQle : Q ≤ N_max) (hNmax : N_max < 182 * 2 ^ 121) (hGap : N_max ≤ Q + 2 ^ 121)
    (B : Nat) :
    letI : MeasurableSpace (List Digest32) := ⊤
    let progDet := detProver >>= verif
    (∫⁻ ω : List Digest32,
      (match runView progDet ω with
       | none => 0
       | some v0 => Rewinding.expectedCalls (evalPureRew progDet N_max (stage4SolveW decode B v0)))
      ∂𝒟[sampleList (Ans := Digest32) N_max]) ≤
      (((8 * 3 ^ k - 3 : Nat) : ℝ≥0∞) * (Q + 1 : ℝ≥0∞)) := by
  let : MeasurableSpace (List Digest32) := ⊤
  set progDet := detProver >>= verif
  let slotOf : Stage4View Proj → Nat := fun v => (decode v).map (·.wSlot) |>.getD 0
  have hOk : ∀ b v, stage4OkW decode b v = true → slotOf v = b := fun b v h => by
    dsimp only [stage4OkW, slotOf] at h ⊢
    cases hd : decode v with
    | none => simp [hd] at h
    | some sp => simp [hd, Bool.and_eq_true, beq_iff_eq] at h ⊢; exact h.1
  have hOkOpt : ∀ b v, stage4OkW decode b v = true → stage4SlotW decode v = some b := fun b v h => by
    dsimp only [stage4OkW, stage4SlotW] at h ⊢
    cases hd : decode v with
    | none => simp [hd] at h
    | some sp => simp [hd, Bool.and_eq_true, beq_iff_eq] at h ⊢; simp [h.1, h.2]
  let cont := stage4SolveU decode B k
  have hPt : ∀ ω : List Digest32,
      (match runView progDet ω with
       | none => 0
       | some v0 => Rewinding.expectedCalls (evalPureRew progDet N_max (stage4SolveW decode B v0))) ≤
      (match runView progDet ω with
       | none => 0
       | some v0 => Rewinding.expectedCalls (evalPureRew progDet N_max (cont v0))) +
      (match runView progDet ω with
       | none => 0
       | some v0 =>
           if stage4OkW decode (slotOf v0) v0 = true ∧ slotOf v0 < v0.2.2.length then
             Pr{let x ← evalPureRew progDet N_max (cont v0)}[x.1.isSome] *
               Rewinding.expectedCalls (evalPureRew progDet N_max
                 (firstSuccessRun (stage4RerunAt (v0.2.2.take (slotOf v0)) (stage4OkW decode (slotOf v0)) cont) B))
           else 0) := by
    intro ω
    cases runView progDet ω with
    | none => simp
    | some v0 =>
        dsimp only [stage4SolveW]
        cases hd : decode v0 with
        | none => simp [evalPureRew_pure, Rewinding.expectedCalls_pure]
        | some sp0 =>
            dsimp only
            have hSlot : slotOf v0 = sp0.wSlot := by simp [slotOf, hd]
            by_cases hCond : sp0.wSlot < v0.2.2.length ∧ sp0.rU.size = k ∧ listStrictlyInc sp0.slotsThroughW = true
            · have hGuard : (!(decide (sp0.wSlot < v0.2.2.length) && (sp0.rU.size == k) &&
                  listStrictlyInc sp0.slotsThroughW)) = false := by
                simp [hCond.1, hCond.2.1, hCond.2.2]
              have hOk0 : stage4OkW decode (slotOf v0) v0 = true := by
                simp [stage4OkW, hd, hSlot, hCond.2.2]
              rw [hGuard]
              simp only [Bool.false_eq_true, ↓reduceIte, hSlot, hCond.1]
              have hOkSp : stage4OkW decode sp0.wSlot v0 = true := hSlot ▸ hOk0
              simp only [hOkSp, and_self, ↓reduceIte]
              set fs := firstSuccessRun (stage4RerunAt (v0.2.2.take sp0.wSlot) (stage4OkW decode sp0.wSlot) cont) B
              let : MeasurableSpace (Option (Stage4LinOut F k) × Nat) := ⊤
              rw [evalPureRew_bind, Rewinding.expectedCalls_bind]
              have hInner : ∀ x : Option (Stage4LinOut F k) × Nat,
                  Rewinding.expectedCalls
                    (evalPureRew progDet N_max (match x.1 with
                      | none => pure none
                      | some o0 =>
                          let vComb := sp0.wU + sp0.alpha * sp0.eU
                          if o0.y == 0 && MLE.innerProd o0.a (EqPoly.evals sp0.rU) == vComb then
                            pure (some (Stage4Out.single o0.a o0.r))
                          else do
                            match ← fs with
                            | none => pure none
                            | some o1 =>
                                if (List.finRange (2 ^ k)).any (fun i => o0.a.getD i.val 0 != o1.a.getD i.val 0) ||
                                    o0.r != o1.r || o0.y != o1.y then
                                  pure (some (Stage4Out.dlr (stage4DiffDLR (2 ^ k) o0.a o0.r o0.y o1.a o1.r o1.y)))
                                else pure none) >>= fun q => pure (q.1, x.2 + q.2)) ≤
                  (x.2 : ℝ≥0∞) + if x.1.isSome then Rewinding.expectedCalls (evalPureRew progDet N_max fs) else 0 := by
                intro ⟨opt0, c0⟩
                have hShift : ∀ (m : ProbComp (Option (Stage4Out F (2 ^ k)) × Nat)),
                    Rewinding.expectedCalls (m >>= fun q => pure (q.1, c0 + q.2)) =
                    (c0 : ℝ≥0∞) + Rewinding.expectedCalls m := fun m => by
                  have hMap : (m >>= fun q => pure (q.1, c0 + q.2)) =
                      ((fun q : Option (Stage4Out F (2 ^ k)) × Nat => (q.1, q.2 + c0)) <$> m) := by
                    rw [map_eq_bind_pure_comp]; congr 1; funext ⟨a, c⟩; simp [Nat.add_comm]
                  rw [hMap, expectedCalls_map_add_const, add_comm]
                rw [hShift]
                cases opt0 with
                | none => simp [evalPureRew_pure, Rewinding.expectedCalls_pure]
                | some o0 =>
                    simp only [Option.isSome_some, ↓reduceIte]
                    split_ifs
                    · simp [evalPureRew_pure, Rewinding.expectedCalls_pure]
                    · gcongr
                      rw [evalPureRew_bind, Rewinding.expectedCalls_bind, expectedCalls_eq_lintegral_snd]
                      refine MeasureTheory.lintegral_mono fun ⟨opt1, c1⟩ => ?_
                      cases opt1 with
                      | none => simp [evalPureRew_pure, Rewinding.expectedCalls_pure]
                      | some o1 => dsimp only; split_ifs <;> simp [evalPureRew_pure, Rewinding.expectedCalls_pure]
              refine (MeasureTheory.lintegral_mono hInner).trans ?_
              rw [MeasureTheory.lintegral_add_left Measurable.of_discrete,
                ← expectedCalls_eq_lintegral_snd]
              have hInd : (∫⁻ x : Option (Stage4LinOut F k) × Nat,
                    (if x.1.isSome then Rewinding.expectedCalls (evalPureRew progDet N_max fs) else 0)
                    ∂𝒟[evalPureRew progDet N_max (cont v0)]) =
                  Pr{let x ← evalPureRew progDet N_max (cont v0)}[x.1.isSome] *
                    Rewinding.expectedCalls (evalPureRew progDet N_max fs) := by
                have hind : (fun x : Option (Stage4LinOut F k) × Nat =>
                    if x.1.isSome then Rewinding.expectedCalls (evalPureRew progDet N_max fs) else 0) =
                    Set.indicator {x | x.1.isSome} (fun _ => Rewinding.expectedCalls (evalPureRew progDet N_max fs)) := by
                  ext x; simp [Set.indicator]
                rw [hind, MeasureTheory.lintegral_indicator_const MeasurableSet.of_discrete,
                  ← prEvent_eq_evalDist_of_discrete, mul_comm]
              rw [hInd]
            · have hGuard : (!(decide (sp0.wSlot < v0.2.2.length) && (sp0.rU.size == k) &&
                  listStrictlyInc sp0.slotsThroughW)) = true := by
                by_cases h1 : sp0.wSlot < v0.2.2.length <;>
                by_cases h2 : sp0.rU.size = k <;>
                by_cases h3 : listStrictlyInc sp0.slotsThroughW = true <;> simp_all
              rw [hGuard]
              simp [evalPureRew_pure, Rewinding.expectedCalls_pure]
  refine (MeasureTheory.lintegral_mono hPt).trans ?_
  rw [MeasureTheory.lintegral_add_left Measurable.of_discrete]
  have hCost := ack_firstSuccess_cost_le hQ hQG hUniqW slotOf (stage4OkW decode) hOk hOkOpt cont B
  have hU := expectedCalls_stage4SolveU_le hQ hQG decode hUniqC hUniqU hKeyC hKeyU hQle hNmax hGap B k
  have hPow : 1 ≤ 2 * 3 ^ k := by have := Nat.one_le_pow k 3 (by norm_num); omega
  have hNat : 2 * (2 * (2 * 3 ^ k - 1)) + 1 = 8 * 3 ^ k - 3 := by omega
  calc (∫⁻ ω : List Digest32, (match runView progDet ω with | none => 0 | some v0 => Rewinding.expectedCalls (evalPureRew progDet N_max (cont v0))) ∂𝒟[sampleList (Ans := Digest32) N_max]) +
        (∫⁻ ω : List Digest32, _ ∂𝒟[sampleList (Ans := Digest32) N_max])
      ≤ (∫⁻ ω : List Digest32, (match runView progDet ω with | none => 0 | some v0 => Rewinding.expectedCalls (evalPureRew progDet N_max (cont v0))) ∂𝒟[sampleList (Ans := Digest32) N_max]) +
        ((Q + 1 : ℝ≥0∞) + ∫⁻ ω : List Digest32, (match runView progDet ω with | none => 0 | some v0 => Rewinding.expectedCalls (evalPureRew progDet N_max (cont v0))) ∂𝒟[sampleList (Ans := Digest32) N_max]) :=
        add_le_add le_rfl hCost
    _ = 2 * (∫⁻ ω : List Digest32, (match runView progDet ω with | none => 0 | some v0 => Rewinding.expectedCalls (evalPureRew progDet N_max (cont v0))) ∂𝒟[sampleList (Ans := Digest32) N_max]) +
        (Q + 1 : ℝ≥0∞) := by ring
    _ ≤ 2 * (((2 : ℝ≥0∞) * ((2 * 3 ^ k - 1 : Nat) : ℝ≥0∞)) * (Q + 1 : ℝ≥0∞)) + (Q + 1 : ℝ≥0∞) :=
        add_le_add (mul_le_mul_of_nonneg_left hU (by positivity)) le_rfl
    _ = (((2 * (2 * (2 * 3 ^ k - 1)) + 1 : Nat) : ℝ≥0∞)) * (Q + 1 : ℝ≥0∞) := by push_cast; ring
    _ = ((8 * 3 ^ k - 3 : Nat) : ℝ≥0∞) * (Q + 1 : ℝ≥0∞) := by rw [hNat]

lemma expectedCalls_stage4SolveAlpha_le {F POut Full Proj : Type} [FieldModel F] {k : Nat}
    {detProver : OracleComp Sha256ROSpec POut}
    {verif : POut → OracleComp Sha256ROSpec (Option (Full × Proj × List ByteArray))}
    {Q N_max : Nat}
    (hQ : OracleComp.IsTotalQueryBound detProver Q)
    (hQG : OracleComp.IsTotalQueryBound (detProver >>= verif) N_max)
    (decode : Stage4View Proj → Option (DecodedStage4 F k))
    (hUniqA : SlotUniqueAfterProver detProver verif (stage4SlotAlpha decode))
    (hUniqW : SlotUniqueAfterProver detProver verif (stage4SlotW decode))
    (hUniqC : SlotUniqueAfterProver detProver verif (stage4SlotC decode))
    (hUniqU : ∀ j : Fin k, SlotUniqueAfterProver detProver verif (stage4SlotU decode j))
    (hKeyA : KeyMultiplicityBound (detProver >>= verif)
      (fun ch v => stage4OkAlpha decode (ch.getLastD 0) ch v)
      (fun ch => ch.getLastD 0) (fun pref => 2 ^ listDupCount pref))
    (hKeyC : KeyMultiplicityBound (detProver >>= verif)
      (fun ch v => stage4OkC decode (ch.getLastD 0) ch v)
      (fun ch => ch.getLastD 0) (fun pref => 2 ^ listDupCount pref))
    (hKeyU : ∀ j : Fin k, KeyMultiplicityBound (detProver >>= verif)
      (fun ch v => stage4OkU decode j (ch.getLastD 0) ch v)
      (fun ch => ch.getLastD 0) (fun pref => 2 ^ listDupCount pref))
    (hQle : Q ≤ N_max) (hNmax : N_max < 182 * 2 ^ 121) (hGap : N_max ≤ Q + 2 ^ 121)
    (B : Nat) :
    letI : MeasurableSpace (List Digest32) := ⊤
    let progDet := detProver >>= verif
    (∫⁻ ω : List Digest32,
      (match runView progDet ω with
       | none => 0
       | some v0 => Rewinding.expectedCalls (evalPureRew progDet N_max (stage4SolveAlpha decode B v0)))
      ∂𝒟[sampleList (Ans := Digest32) N_max]) ≤
      (((16 * 3 ^ k - 4 : Nat) : ℝ≥0∞) * (Q + 1 : ℝ≥0∞)) := by
  let : MeasurableSpace (List Digest32) := ⊤
  set progDet := detProver >>= verif
  let keyOf : Stage4View Proj → List Nat := fun v => (decode v).map (·.slotsThroughAlpha) |>.getD []
  let slotOfKey : List Nat → Nat := fun ch => ch.getLastD 0
  let okKey : List Nat → Stage4View Proj → Bool := fun ch v => stage4OkAlpha decode (ch.getLastD 0) ch v
  have hOkKey : ∀ ch v, okKey ch v = true → keyOf v = ch := fun ch v h => by
    dsimp only [okKey, stage4OkAlpha, keyOf] at h ⊢
    cases hd : decode v with
    | none => simp [hd] at h
    | some sp =>
        simp only [hd, Bool.and_eq_true, beq_iff_eq, Option.map_some, Option.getD_some] at h ⊢
        exact h.2
  have hOkSlot : ∀ ch v, okKey ch v = true → stage4SlotAlpha decode v = some (slotOfKey ch) := fun ch v h => by
    dsimp only [okKey, stage4OkAlpha, stage4SlotAlpha, slotOfKey] at h ⊢
    cases hd : decode v with
    | none => simp [hd] at h
    | some sp =>
        simp only [hd, Bool.and_eq_true, beq_iff_eq, Option.bind_some] at h ⊢
        simp [h.1.1.2, h.1.2]
  let contA : Stage4View Proj → OracleComp (unifSpec + InternalSeededRerunSpec Digest32 Proj) (Option (F × Stage4Out F (2 ^ k))) :=
    fun v' => match decode v' with
      | none => pure none
      | some sp' => do
          match ← stage4SolveW decode B v' with
          | none => pure none
          | some out1 => pure (some (sp'.alpha, out1))
  have hContA_cost : ∀ v', Rewinding.expectedCalls (evalPureRew progDet N_max (contA v')) ≤
      Rewinding.expectedCalls (evalPureRew progDet N_max (stage4SolveW decode B v')) := fun v' => by
    dsimp only [contA]
    cases decode v' with
    | none => simp [evalPureRew_pure, Rewinding.expectedCalls_pure]
    | some sp' =>
        let : MeasurableSpace (Option (Stage4Out F (2 ^ k)) × Nat) := ⊤
        rw [evalPureRew_bind, Rewinding.expectedCalls_bind, expectedCalls_eq_lintegral_snd]
        refine MeasureTheory.lintegral_mono fun ⟨opt, c⟩ => ?_
        cases opt <;> simp [evalPureRew_pure, Rewinding.expectedCalls_pure]
  have hContA_prob : ∀ v' sp0, decode v' = some sp0 →
      Pr{let x ← evalPureRew progDet N_max (stage4SolveW decode B v')}[x.1.isSome] =
      Pr{let x ← evalPureRew progDet N_max (contA v')}[x.1.isSome] := fun v' sp0 hdv => by
    dsimp only [contA]
    rw [hdv, evalPureRew_bind]
    let : MeasurableSpace (Option (Stage4Out F (2 ^ k)) × Nat) := ⊤
    rw [prEvent_bind_eq_lintegral_of_discrete, prEvent_eq_evalDist_of_discrete]
    have hpt : ∀ x : Option (Stage4Out F (2 ^ k)) × Nat,
        Pr{let y ← (evalPureRew progDet N_max (match x.1 with | none => pure none | some out1 => pure (some (sp0.alpha, out1))) >>=
          fun q => pure (q.1, x.2 + q.2))}[y.1.isSome] =
        Set.indicator {x | x.1.isSome} (fun _ => (1 : ℝ≥0∞)) x := fun ⟨opt, c⟩ => by
      cases opt <;> simp [evalPureRew_pure, Set.indicator]
    simp_rw [hpt]
    rw [MeasureTheory.lintegral_indicator_const MeasurableSet.of_discrete, one_mul]
  have hPt : ∀ ω : List Digest32,
      (match runView progDet ω with
       | none => 0
       | some v0 => Rewinding.expectedCalls (evalPureRew progDet N_max (stage4SolveAlpha decode B v0))) ≤
      (match runView progDet ω with
       | none => 0
       | some v0 => Rewinding.expectedCalls (evalPureRew progDet N_max (stage4SolveW decode B v0))) +
      (match runView progDet ω with
       | none => 0
       | some v0 =>
           let key := keyOf v0
           let b := slotOfKey key
           if okKey key v0 = true ∧ b < v0.2.2.length then
             Pr{let x ← evalPureRew progDet N_max (contA v0)}[x.1.isSome] *
               Rewinding.expectedCalls (evalPureRew progDet N_max
                 (firstSuccessRun (stage4RerunAt (v0.2.2.take b) (okKey key) contA) B))
           else 0) := by
    intro ω
    cases runView progDet ω with
    | none => simp
    | some v0 =>
        dsimp only [stage4SolveAlpha]
        cases hd : decode v0 with
        | none => simp [evalPureRew_pure, Rewinding.expectedCalls_pure]
        | some sp0 =>
            dsimp only
            by_cases hCond : sp0.alphaSlot < v0.2.2.length ∧ sp0.hasAlpha = true ∧ listStrictlyInc sp0.slotsThroughAlpha = true
            · have hGuard : (!(decide (sp0.alphaSlot < v0.2.2.length) && sp0.hasAlpha && listStrictlyInc sp0.slotsThroughAlpha)) = false := by
                simp [hCond.1, hCond.2.1, hCond.2.2]
              have hKey0 : keyOf v0 = sp0.slotsThroughAlpha := by simp [keyOf, hd]
              have hSlot0 : slotOfKey (keyOf v0) = sp0.alphaSlot := by
                rw [hKey0]; exact sp0.slotsThroughAlpha_getLastD hCond.2.1
              have hOk0 : okKey (keyOf v0) v0 = true := by
                dsimp only [okKey, stage4OkAlpha]
                rw [hd, hKey0, sp0.slotsThroughAlpha_getLastD hCond.2.1]
                simp [hCond.2.1, hCond.2.2]
              have hOkEq : okKey (keyOf v0) = stage4OkAlpha decode sp0.alphaSlot sp0.slotsThroughAlpha := by
                funext v'; dsimp only [okKey]; rw [hKey0, sp0.slotsThroughAlpha_getLastD hCond.2.1]
              rw [hGuard]
              simp only [Bool.false_eq_true, ↓reduceIte, hSlot0, hCond.1, hOk0, and_self, hOkEq]
              set fs := firstSuccessRun (stage4RerunAt (v0.2.2.take sp0.alphaSlot) (stage4OkAlpha decode sp0.alphaSlot sp0.slotsThroughAlpha) contA) B
              let : MeasurableSpace (Option (Stage4Out F (2 ^ k)) × Nat) := ⊤
              rw [← hContA_prob v0 sp0 hd, evalPureRew_bind, Rewinding.expectedCalls_bind]
              have hInner : ∀ x : Option (Stage4Out F (2 ^ k)) × Nat,
                  Rewinding.expectedCalls
                    (evalPureRew progDet N_max (match x.1 with
                      | none => pure none
                      | some (Stage4Out.dlr d) => pure (some (Stage4Out.dlr d))
                      | some (Stage4Out.splitWE _ _ _ _) => pure none
                      | some (Stage4Out.single a0 r0) => do
                          match ← fs with
                          | none => pure none
                          | some (_, Stage4Out.dlr d) => pure (some (Stage4Out.dlr d))
                          | some (_, Stage4Out.splitWE _ _ _ _) => pure none
                          | some (alpha1, Stage4Out.single a1 r1) =>
                              if sp0.alpha == alpha1 then pure none
                              else
                                let invDa := (alpha1 - sp0.alpha)⁻¹
                                let eVec := Array.ofFn (n := 2 ^ k) fun i => (a1.getD i.val 0 - a0.getD i.val 0) * invDa
                                let rE := (r1 - r0) * invDa
                                let wVec := Array.ofFn (n := 2 ^ k) fun i => a0.getD i.val 0 - sp0.alpha * eVec.getD i.val 0
                                let rW := r0 - sp0.alpha * rE
                                pure (some (Stage4Out.splitWE wVec rW eVec rE))) >>= fun q => pure (q.1, x.2 + q.2)) ≤
                  (x.2 : ℝ≥0∞) + if x.1.isSome then Rewinding.expectedCalls (evalPureRew progDet N_max fs) else 0 := by
                intro ⟨opt0, c0⟩
                have hShift : ∀ (m : ProbComp (Option (Stage4Out F (2 ^ k)) × Nat)),
                    Rewinding.expectedCalls (m >>= fun q => pure (q.1, c0 + q.2)) =
                    (c0 : ℝ≥0∞) + Rewinding.expectedCalls m := fun m => by
                  have hMap : (m >>= fun q => pure (q.1, c0 + q.2)) =
                      ((fun q : Option (Stage4Out F (2 ^ k)) × Nat => (q.1, q.2 + c0)) <$> m) := by
                    rw [map_eq_bind_pure_comp]; congr 1; funext ⟨a, c⟩; simp [Nat.add_comm]
                  rw [hMap, expectedCalls_map_add_const, add_comm]
                rw [hShift]
                cases opt0 with
                | none => simp [evalPureRew_pure, Rewinding.expectedCalls_pure]
                | some out0 =>
                    simp only [Option.isSome_some, ↓reduceIte]
                    cases out0 with
                    | dlr d => simp [evalPureRew_pure, Rewinding.expectedCalls_pure]
                    | splitWE _ _ _ _ => simp [evalPureRew_pure, Rewinding.expectedCalls_pure]
                    | single a0 r0 =>
                        gcongr
                        let : MeasurableSpace (Option (F × Stage4Out F (2 ^ k)) × Nat) := ⊤
                        rw [evalPureRew_bind, Rewinding.expectedCalls_bind, expectedCalls_eq_lintegral_snd]
                        refine MeasureTheory.lintegral_mono fun ⟨opt1, c1⟩ => ?_
                        cases opt1 with
                        | none => simp [evalPureRew_pure, Rewinding.expectedCalls_pure]
                        | some p1 =>
                            rcases p1 with ⟨alpha1, out1⟩
                            cases out1 with
                            | dlr _ => simp [evalPureRew_pure, Rewinding.expectedCalls_pure]
                            | splitWE _ _ _ _ => simp [evalPureRew_pure, Rewinding.expectedCalls_pure]
                            | single _ _ => dsimp only; split_ifs <;> simp [evalPureRew_pure, Rewinding.expectedCalls_pure]
              refine (MeasureTheory.lintegral_mono hInner).trans ?_
              rw [MeasureTheory.lintegral_add_left Measurable.of_discrete,
                ← expectedCalls_eq_lintegral_snd]
              have hInd : (∫⁻ x : Option (Stage4Out F (2 ^ k)) × Nat,
                    (if x.1.isSome then Rewinding.expectedCalls (evalPureRew progDet N_max fs) else 0)
                    ∂𝒟[evalPureRew progDet N_max (stage4SolveW decode B v0)]) =
                  Pr{let x ← evalPureRew progDet N_max (stage4SolveW decode B v0)}[x.1.isSome] *
                    Rewinding.expectedCalls (evalPureRew progDet N_max fs) := by
                have hind : (fun x : Option (Stage4Out F (2 ^ k)) × Nat =>
                    if x.1.isSome then Rewinding.expectedCalls (evalPureRew progDet N_max fs) else 0) =
                    Set.indicator {x | x.1.isSome} (fun _ => Rewinding.expectedCalls (evalPureRew progDet N_max fs)) := by
                  ext x; simp [Set.indicator]
                rw [hind, MeasureTheory.lintegral_indicator_const MeasurableSet.of_discrete,
                  ← prEvent_eq_evalDist_of_discrete, mul_comm]
              rw [hInd]
            · have hGuard : (!(decide (sp0.alphaSlot < v0.2.2.length) && sp0.hasAlpha && listStrictlyInc sp0.slotsThroughAlpha)) = true := by
                by_cases h1 : sp0.alphaSlot < v0.2.2.length <;>
                by_cases h2 : sp0.hasAlpha = true <;>
                by_cases h3 : listStrictlyInc sp0.slotsThroughAlpha = true <;> simp_all
              rw [hGuard]
              simp [evalPureRew_pure, Rewinding.expectedCalls_pure]
  refine (MeasureTheory.lintegral_mono hPt).trans ?_
  rw [MeasureTheory.lintegral_add_left Measurable.of_discrete]
  have hM_int :
      (∑ t ∈ Finset.range Q,
        ∫⁻ ω : List Digest32, ((2 ^ listDupCount (ω.take t) : Nat) : ℝ≥0∞) ∂𝒟[sampleList (Ans := Digest32) N_max]) +
      (∫⁻ ω : List Digest32, ((2 ^ listDupCount ω : Nat) : ℝ≥0∞) ∂𝒟[sampleList (Ans := Digest32) N_max]) ≤
        2 * (Q + 1 : ℝ≥0∞) := by
    simpa using sum_lintegral_two_pow_listDupCount_le_two hQle hNmax hGap
  have hCost := ack_firstSuccess_cost_key_le hQ hQG hUniqA keyOf slotOfKey okKey hOkKey hOkSlot
    (fun pref => 2 ^ listDupCount pref) hKeyA
    (fun ω b => Nat.pow_le_pow_right (by norm_num) (listDupCount_take_le ω b))
    2 hM_int contA B
  have hContLe : (∫⁻ ω : List Digest32,
        (match runView progDet ω with | none => 0 | some v0 => Rewinding.expectedCalls (evalPureRew progDet N_max (contA v0)))
        ∂𝒟[sampleList (Ans := Digest32) N_max]) ≤
      (∫⁻ ω : List Digest32,
        (match runView progDet ω with | none => 0 | some v0 => Rewinding.expectedCalls (evalPureRew progDet N_max (stage4SolveW decode B v0)))
        ∂𝒟[sampleList (Ans := Digest32) N_max]) :=
    MeasureTheory.lintegral_mono fun ω => by cases runView progDet ω with | none => exact le_rfl | some v0 => exact hContA_cost v0
  have hW := expectedCalls_stage4SolveW_le hQ hQG decode hUniqW hUniqC hUniqU hKeyC hKeyU hQle hNmax hGap B
  have hPow : 1 ≤ 3 ^ k := Nat.one_le_pow k 3 (by norm_num)
  have hNat : 2 * (8 * 3 ^ k - 3) + 2 = 16 * 3 ^ k - 4 := by omega
  calc (∫⁻ ω : List Digest32, (match runView progDet ω with | none => 0 | some v0 => Rewinding.expectedCalls (evalPureRew progDet N_max (stage4SolveW decode B v0))) ∂𝒟[sampleList (Ans := Digest32) N_max]) +
        (∫⁻ ω : List Digest32, _ ∂𝒟[sampleList (Ans := Digest32) N_max])
      ≤ (∫⁻ ω : List Digest32, (match runView progDet ω with | none => 0 | some v0 => Rewinding.expectedCalls (evalPureRew progDet N_max (stage4SolveW decode B v0))) ∂𝒟[sampleList (Ans := Digest32) N_max]) +
        (2 * (Q + 1 : ℝ≥0∞) + ∫⁻ ω : List Digest32, (match runView progDet ω with | none => 0 | some v0 => Rewinding.expectedCalls (evalPureRew progDet N_max (contA v0))) ∂𝒟[sampleList (Ans := Digest32) N_max]) :=
        add_le_add le_rfl hCost
    _ ≤ 2 * (∫⁻ ω : List Digest32, (match runView progDet ω with | none => 0 | some v0 => Rewinding.expectedCalls (evalPureRew progDet N_max (stage4SolveW decode B v0))) ∂𝒟[sampleList (Ans := Digest32) N_max]) +
        2 * (Q + 1 : ℝ≥0∞) := by
        calc _ ≤ (∫⁻ ω : List Digest32, (match runView progDet ω with | none => 0 | some v0 => Rewinding.expectedCalls (evalPureRew progDet N_max (stage4SolveW decode B v0))) ∂𝒟[sampleList (Ans := Digest32) N_max]) +
              (2 * (Q + 1 : ℝ≥0∞) + ∫⁻ ω : List Digest32, (match runView progDet ω with | none => 0 | some v0 => Rewinding.expectedCalls (evalPureRew progDet N_max (stage4SolveW decode B v0))) ∂𝒟[sampleList (Ans := Digest32) N_max]) := by
              gcongr
          _ = _ := by ring
    _ ≤ 2 * (((8 * 3 ^ k - 3 : Nat) : ℝ≥0∞) * (Q + 1 : ℝ≥0∞)) + 2 * (Q + 1 : ℝ≥0∞) :=
        add_le_add (mul_le_mul_of_nonneg_left hW (by positivity)) le_rfl
    _ = (((2 * (8 * 3 ^ k - 3) + 2 : Nat) : ℝ≥0∞)) * (Q + 1 : ℝ≥0∞) := by push_cast; ring
    _ = ((16 * 3 ^ k - 4 : Nat) : ℝ≥0∞) * (Q + 1 : ℝ≥0∞) := by rw [hNat]

lemma expectedCalls_stage4DoubleCheck_le {F POut Full Proj : Type} [FieldModel F] {k : Nat}
    {detProver : OracleComp Sha256ROSpec POut}
    {verif : POut → OracleComp Sha256ROSpec (Option (Full × Proj × List ByteArray))}
    {Q N_max : Nat}
    (hQ : OracleComp.IsTotalQueryBound detProver Q)
    (hQG : OracleComp.IsTotalQueryBound (detProver >>= verif) N_max)
    (decode : Stage4View Proj → Option (DecodedStage4 F k))
    (rootSlotOf : Stage4View Proj → Option Nat)
    (isSat : Stage4View Proj → Array F → F → Array F → F → Bool)
    (hUniqRoot : SlotUniqueAfterProver detProver verif rootSlotOf)
    (hUniqA : SlotUniqueAfterProver detProver verif (stage4SlotAlpha decode))
    (hUniqW : SlotUniqueAfterProver detProver verif (stage4SlotW decode))
    (hUniqC : SlotUniqueAfterProver detProver verif (stage4SlotC decode))
    (hUniqU : ∀ j : Fin k, SlotUniqueAfterProver detProver verif (stage4SlotU decode j))
    (hKeyA : KeyMultiplicityBound (detProver >>= verif)
      (fun ch v => stage4OkAlpha decode (ch.getLastD 0) ch v)
      (fun ch => ch.getLastD 0) (fun pref => 2 ^ listDupCount pref))
    (hKeyC : KeyMultiplicityBound (detProver >>= verif)
      (fun ch v => stage4OkC decode (ch.getLastD 0) ch v)
      (fun ch => ch.getLastD 0) (fun pref => 2 ^ listDupCount pref))
    (hKeyU : ∀ j : Fin k, KeyMultiplicityBound (detProver >>= verif)
      (fun ch v => stage4OkU decode j (ch.getLastD 0) ch v)
      (fun ch => ch.getLastD 0) (fun pref => 2 ^ listDupCount pref))
    (hQle : Q ≤ N_max) (hNmax : N_max < 182 * 2 ^ 121) (hGap : N_max ≤ Q + 2 ^ 121)
    (B : Nat) :
    letI : MeasurableSpace (List Digest32) := ⊤
    let progDet := detProver >>= verif
    (∫⁻ ω : List Digest32,
      (match runView progDet ω with
       | none => 0
       | some v0 => Rewinding.expectedCalls (evalPureRew progDet N_max (stage4DoubleCheck decode rootSlotOf isSat B v0)))
      ∂𝒟[sampleList (Ans := Digest32) N_max]) ≤
      (((24 * 3 ^ k - 6 : Nat) : ℝ≥0∞) * (Q + 1 : ℝ≥0∞)) := by
  let : MeasurableSpace (List Digest32) := ⊤
  set progDet := detProver >>= verif
  let slotOf : Stage4View Proj → Nat := fun v => (rootSlotOf v).getD 0
  have hOk : ∀ b v, stage4OkRoot rootSlotOf b v = true → slotOf v = b := fun b v h => by
    dsimp only [stage4OkRoot, slotOf] at h ⊢
    rw [beq_iff_eq] at h; rw [h]; rfl
  have hOkOpt : ∀ b v, stage4OkRoot rootSlotOf b v = true → rootSlotOf v = some b := fun b v h => by
    simpa [stage4OkRoot] using h
  let contW : Stage4View Proj → OracleComp (unifSpec + InternalSeededRerunSpec Digest32 Proj) (Option (F × Stage4Out F (2 ^ k))) :=
    fun v' => match decode v' with
      | none => pure none
      | some sp' => do
          match ← stage4SolveW decode B v' with
          | none => pure none
          | some out2 => pure (some (sp'.alpha, out2))
  have hContW_cost : ∀ v', Rewinding.expectedCalls (evalPureRew progDet N_max (contW v')) ≤
      Rewinding.expectedCalls (evalPureRew progDet N_max (stage4SolveW decode B v')) := fun v' => by
    dsimp only [contW]
    cases decode v' with
    | none => simp [evalPureRew_pure, Rewinding.expectedCalls_pure]
    | some sp' =>
        let : MeasurableSpace (Option (Stage4Out F (2 ^ k)) × Nat) := ⊤
        rw [evalPureRew_bind, Rewinding.expectedCalls_bind, expectedCalls_eq_lintegral_snd]
        refine MeasureTheory.lintegral_mono fun ⟨opt, c⟩ => ?_
        cases opt <;> simp [evalPureRew_pure, Rewinding.expectedCalls_pure]
  have hAlphaProbLe : ∀ v0,
      Pr{let x ← evalPureRew progDet N_max (stage4SolveAlpha decode B v0)}[x.1.isSome] ≤
      Pr{let x ← evalPureRew progDet N_max (contW v0)}[x.1.isSome] := fun v0 => by
    dsimp only [stage4SolveAlpha, contW]
    cases hd : decode v0 with
    | none => simp [evalPureRew_pure]
    | some sp0 =>
        dsimp only
        split_ifs
        · simp [evalPureRew_pure]
        · let : MeasurableSpace (Option (Stage4Out F (2 ^ k)) × Nat) := ⊤
          rw [evalPureRew_bind, evalPureRew_bind,
            prEvent_bind_eq_lintegral_of_discrete, prEvent_bind_eq_lintegral_of_discrete]
          refine MeasureTheory.lintegral_mono fun ⟨opt, c⟩ => ?_
          cases opt with
          | none => simp [evalPureRew_pure]
          | some out0 =>
              have hR1 : Pr{let y ← (evalPureRew progDet N_max (pure (some (sp0.alpha, out0))) >>=
                  fun q => pure (q.1, c + q.2))}[y.1.isSome] = 1 := by
                simp [evalPureRew_pure]
              rw [hR1]; exact prEvent_le_one _
  have hPt : ∀ ω : List Digest32,
      (match runView progDet ω with
       | none => 0
       | some v0 => Rewinding.expectedCalls (evalPureRew progDet N_max (stage4DoubleCheck decode rootSlotOf isSat B v0))) ≤
      (match runView progDet ω with
       | none => 0
       | some v0 => Rewinding.expectedCalls (evalPureRew progDet N_max (stage4SolveAlpha decode B v0))) +
      (match runView progDet ω with
       | none => 0
       | some v0 =>
           if stage4OkRoot rootSlotOf (slotOf v0) v0 = true ∧ slotOf v0 < v0.2.2.length then
             Pr{let x ← evalPureRew progDet N_max (contW v0)}[x.1.isSome] *
               Rewinding.expectedCalls (evalPureRew progDet N_max
                 (firstSuccessRun (stage4RerunAt (v0.2.2.take (slotOf v0)) (stage4OkRoot rootSlotOf (slotOf v0)) contW) B))
           else 0) := by
    intro ω
    cases runView progDet ω with
    | none => simp
    | some v0 =>
        dsimp only [stage4DoubleCheck]
        let : MeasurableSpace (Option (Stage4Out F (2 ^ k)) × Nat) := ⊤
        rw [evalPureRew_bind, Rewinding.expectedCalls_bind]
        by_cases hRoot : ∃ b_root, rootSlotOf v0 = some b_root ∧ b_root < v0.2.2.length
        · rcases hRoot with ⟨b_root, hrb, hlt⟩
          have hSlot : slotOf v0 = b_root := by simp [slotOf, hrb]
          have hOk0 : stage4OkRoot rootSlotOf (slotOf v0) v0 = true := by simp [stage4OkRoot, hrb, hSlot]
          have hOkSp : stage4OkRoot rootSlotOf b_root v0 = true := hSlot ▸ hOk0
          simp only [hSlot, hOkSp, hlt, and_self, ↓reduceIte]
          set fs := firstSuccessRun (stage4RerunAt (v0.2.2.take b_root) (stage4OkRoot rootSlotOf b_root) contW) B
          have hInner : ∀ x : Option (Stage4Out F (2 ^ k)) × Nat,
              Rewinding.expectedCalls
                (evalPureRew progDet N_max (match x.1 with
                  | none => pure none
                  | some (Stage4Out.dlr d) => pure (some (Stage4Out.dlr d))
                  | some (Stage4Out.single _ _) => pure none
                  | some (Stage4Out.splitWE w1 rW1 e1 rE1) =>
                      if isSat v0 w1 rW1 e1 rE1 then pure (some (Stage4Out.splitWE w1 rW1 e1 rE1))
                      else match rootSlotOf v0 with
                        | none => pure none
                        | some b_root' =>
                            if !(b_root' < v0.2.2.length) then pure none
                            else do
                              match ← firstSuccessRun (stage4RerunAt (v0.2.2.take b_root') (stage4OkRoot rootSlotOf b_root') contW) B with
                              | none => pure none
                              | some (_, Stage4Out.dlr d) => pure (some (Stage4Out.dlr d))
                              | some (_, Stage4Out.splitWE _ _ _ _) => pure none
                              | some (alpha2, Stage4Out.single a2 r2) =>
                                  let wComb := Array.ofFn (n := 2 ^ k) fun i => w1.getD i.val 0 + alpha2 * e1.getD i.val 0
                                  let rComb := rW1 + alpha2 * rE1
                                  if (List.finRange (2 ^ k)).any (fun i => a2.getD i.val 0 != wComb.getD i.val 0) || r2 != rComb then
                                    pure (some (Stage4Out.dlr (stage4DiffDLR (2 ^ k) a2 r2 0 wComb rComb 0)))
                                  else pure none) >>= fun q => pure (q.1, x.2 + q.2)) ≤
              (x.2 : ℝ≥0∞) + if x.1.isSome then Rewinding.expectedCalls (evalPureRew progDet N_max fs) else 0 := by
            intro ⟨opt0, c0⟩
            have hShift : ∀ (m : ProbComp (Option (Stage4Out F (2 ^ k)) × Nat)),
                Rewinding.expectedCalls (m >>= fun q => pure (q.1, c0 + q.2)) =
                (c0 : ℝ≥0∞) + Rewinding.expectedCalls m := fun m => by
              have hMap : (m >>= fun q => pure (q.1, c0 + q.2)) =
                  ((fun q : Option (Stage4Out F (2 ^ k)) × Nat => (q.1, q.2 + c0)) <$> m) := by
                rw [map_eq_bind_pure_comp]; congr 1; funext ⟨a, c⟩; simp [Nat.add_comm]
              rw [hMap, expectedCalls_map_add_const, add_comm]
            rw [hShift]
            cases opt0 with
            | none => simp [evalPureRew_pure, Rewinding.expectedCalls_pure]
            | some out0 =>
                simp only [Option.isSome_some, ↓reduceIte]
                cases out0 with
                | dlr _ => simp [evalPureRew_pure, Rewinding.expectedCalls_pure]
                | single _ _ => simp [evalPureRew_pure, Rewinding.expectedCalls_pure]
                | splitWE w1 rW1 e1 rE1 =>
                    dsimp only
                    split_ifs
                    · simp [evalPureRew_pure, Rewinding.expectedCalls_pure]
                    · simp only [hrb, hlt, decide_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
                      gcongr
                      let : MeasurableSpace (Option (F × Stage4Out F (2 ^ k)) × Nat) := ⊤
                      rw [evalPureRew_bind, Rewinding.expectedCalls_bind, expectedCalls_eq_lintegral_snd]
                      refine MeasureTheory.lintegral_mono fun ⟨opt2, c2⟩ => ?_
                      cases opt2 with
                      | none => simp [evalPureRew_pure, Rewinding.expectedCalls_pure]
                      | some p2 =>
                          rcases p2 with ⟨alpha2, out2⟩
                          cases out2 with
                          | dlr _ => simp [evalPureRew_pure, Rewinding.expectedCalls_pure]
                          | splitWE _ _ _ _ => simp [evalPureRew_pure, Rewinding.expectedCalls_pure]
                          | single _ _ => dsimp only; split_ifs <;> simp [evalPureRew_pure, Rewinding.expectedCalls_pure]
          refine (MeasureTheory.lintegral_mono hInner).trans ?_
          rw [MeasureTheory.lintegral_add_left Measurable.of_discrete,
            ← expectedCalls_eq_lintegral_snd]
          have hInd : (∫⁻ x : Option (Stage4Out F (2 ^ k)) × Nat,
                (if x.1.isSome then Rewinding.expectedCalls (evalPureRew progDet N_max fs) else 0)
                ∂𝒟[evalPureRew progDet N_max (stage4SolveAlpha decode B v0)]) =
              Pr{let x ← evalPureRew progDet N_max (stage4SolveAlpha decode B v0)}[x.1.isSome] *
                Rewinding.expectedCalls (evalPureRew progDet N_max fs) := by
            have hind : (fun x : Option (Stage4Out F (2 ^ k)) × Nat =>
                if x.1.isSome then Rewinding.expectedCalls (evalPureRew progDet N_max fs) else 0) =
                Set.indicator {x | x.1.isSome} (fun _ => Rewinding.expectedCalls (evalPureRew progDet N_max fs)) := by
              ext x; simp [Set.indicator]
            rw [hind, MeasureTheory.lintegral_indicator_const MeasurableSet.of_discrete,
              ← prEvent_eq_evalDist_of_discrete, mul_comm]
          rw [hInd]
          gcongr
          exact hAlphaProbLe v0
        · refine le_trans ?_ le_self_add
          rw [expectedCalls_eq_lintegral_snd]
          refine MeasureTheory.lintegral_mono fun ⟨opt0, c0⟩ => ?_
          have hShift : ∀ (m : ProbComp (Option (Stage4Out F (2 ^ k)) × Nat)),
              Rewinding.expectedCalls (m >>= fun q => pure (q.1, c0 + q.2)) =
              (c0 : ℝ≥0∞) + Rewinding.expectedCalls m := fun m => by
            have hMap : (m >>= fun q => pure (q.1, c0 + q.2)) =
                ((fun q : Option (Stage4Out F (2 ^ k)) × Nat => (q.1, q.2 + c0)) <$> m) := by
              rw [map_eq_bind_pure_comp]; congr 1; funext ⟨a, c⟩; simp [Nat.add_comm]
            rw [hMap, expectedCalls_map_add_const, add_comm]
          rw [hShift]
          cases opt0 with
          | none => simp [evalPureRew_pure, Rewinding.expectedCalls_pure]
          | some out0 =>
              cases out0 with
              | dlr _ => simp [evalPureRew_pure, Rewinding.expectedCalls_pure]
              | single _ _ => simp [evalPureRew_pure, Rewinding.expectedCalls_pure]
              | splitWE w1 rW1 e1 rE1 =>
                  dsimp only
                  split_ifs
                  · simp [evalPureRew_pure, Rewinding.expectedCalls_pure]
                  · cases hrb : rootSlotOf v0 with
                    | none => simp [evalPureRew_pure, Rewinding.expectedCalls_pure]
                    | some b_root =>
                        have hnot : ¬ (b_root < v0.2.2.length) := fun hlt => hRoot ⟨b_root, hrb, hlt⟩
                        simp [hnot, evalPureRew_pure, Rewinding.expectedCalls_pure]
  refine (MeasureTheory.lintegral_mono hPt).trans ?_
  rw [MeasureTheory.lintegral_add_left Measurable.of_discrete]
  have hCost := ack_firstSuccess_cost_le hQ hQG hUniqRoot slotOf (stage4OkRoot rootSlotOf) hOk hOkOpt contW B
  have hContWLe : (∫⁻ ω : List Digest32,
        (match runView progDet ω with | none => 0 | some v0 => Rewinding.expectedCalls (evalPureRew progDet N_max (contW v0)))
        ∂𝒟[sampleList (Ans := Digest32) N_max]) ≤
      (∫⁻ ω : List Digest32,
        (match runView progDet ω with | none => 0 | some v0 => Rewinding.expectedCalls (evalPureRew progDet N_max (stage4SolveW decode B v0)))
        ∂𝒟[sampleList (Ans := Digest32) N_max]) :=
    MeasureTheory.lintegral_mono fun ω => by cases runView progDet ω with | none => exact le_rfl | some v0 => exact hContW_cost v0
  have hA := expectedCalls_stage4SolveAlpha_le hQ hQG decode hUniqA hUniqW hUniqC hUniqU hKeyA hKeyC hKeyU hQle hNmax hGap B
  have hW := expectedCalls_stage4SolveW_le hQ hQG decode hUniqW hUniqC hUniqU hKeyC hKeyU hQle hNmax hGap B
  have hPow : 1 ≤ 3 ^ k := Nat.one_le_pow k 3 (by norm_num)
  have hNat : (16 * 3 ^ k - 4) + (8 * 3 ^ k - 3) + 1 = 24 * 3 ^ k - 6 := by omega
  calc (∫⁻ ω : List Digest32, (match runView progDet ω with | none => 0 | some v0 => Rewinding.expectedCalls (evalPureRew progDet N_max (stage4SolveAlpha decode B v0))) ∂𝒟[sampleList (Ans := Digest32) N_max]) +
        (∫⁻ ω : List Digest32, _ ∂𝒟[sampleList (Ans := Digest32) N_max])
      ≤ (∫⁻ ω : List Digest32, (match runView progDet ω with | none => 0 | some v0 => Rewinding.expectedCalls (evalPureRew progDet N_max (stage4SolveAlpha decode B v0))) ∂𝒟[sampleList (Ans := Digest32) N_max]) +
        ((Q + 1 : ℝ≥0∞) + ∫⁻ ω : List Digest32, (match runView progDet ω with | none => 0 | some v0 => Rewinding.expectedCalls (evalPureRew progDet N_max (contW v0))) ∂𝒟[sampleList (Ans := Digest32) N_max]) :=
        add_le_add le_rfl hCost
    _ ≤ (((16 * 3 ^ k - 4 : Nat) : ℝ≥0∞) * (Q + 1 : ℝ≥0∞)) +
        ((Q + 1 : ℝ≥0∞) + (((8 * 3 ^ k - 3 : Nat) : ℝ≥0∞) * (Q + 1 : ℝ≥0∞))) :=
        add_le_add hA (add_le_add le_rfl (hContWLe.trans hW))
    _ = ((((16 * 3 ^ k - 4) + (8 * 3 ^ k - 3) + 1 : Nat) : ℝ≥0∞)) * (Q + 1 : ℝ≥0∞) := by push_cast; ring
    _ = ((24 * 3 ^ k - 6 : Nat) : ℝ≥0∞) * (Q + 1 : ℝ≥0∞) := by rw [hNat]

/-- Convenience wrapper: converts an `evalPureRew` expected-call bound `C` on `rewinder` into an
expected-call bound `1 + C` on `runDetROMExtractionExperiment`. -/
lemma expectedCalls_runDetROM_le_one_add {Full Proj Out : Type}
    (progDet : OracleComp Sha256ROSpec (Option (Full × Proj × List ByteArray)))
    {N_max : Nat} (hQG : OracleComp.IsTotalQueryBound progDet N_max)
    (rewinder : InternalROMRewinder Digest32 Proj Out) (C : ℝ≥0∞)
    (hC : letI : MeasurableSpace (List Digest32) := ⊤
          (∫⁻ ω : List Digest32,
            (match runView progDet ω with
             | none => 0
             | some v0 => Rewinding.expectedCalls (evalPureRew progDet N_max (rewinder v0)))
            ∂𝒟[sampleList (Ans := Digest32) N_max]) ≤ C) :
    Rewinding.expectedCalls (runDetROMExtractionExperiment (fun _ d => d) progDet rewinder) ≤ 1 + C := by
  let : MeasurableSpace (List Digest32) := ⊤
  rw [expectedCalls_congr (runDetROMExtractionExperiment_evalDistEq_evalPureRew progDet hQG rewinder),
    Rewinding.expectedCalls_bind]
  have hInner : ∀ ω : List Digest32,
      Rewinding.expectedCalls (match (evalDetPure (fun _ d => d) default progDet ω).1 with
        | none => pure ((none, none), 1)
        | some (full0, proj0, slots0) =>
            evalPureRew progDet N_max (rewinder (proj0, slots0, (evalDetPure (fun _ d => d) default progDet ω).2)) >>=
              fun p => pure ((some full0, p.1), 1 + p.2)) =
      1 + (match runView progDet ω with
        | none => 0
        | some v0 => Rewinding.expectedCalls (evalPureRew progDet N_max (rewinder v0))) := by
    intro ω
    dsimp only [runView]
    cases (evalDetPure (fun _ d => d) default progDet ω).1 with
    | none => simp [Rewinding.expectedCalls_pure]
    | some triple =>
        rcases triple with ⟨full0, proj0, slots0⟩
        simp only [Option.map_some]
        have hMap : (evalPureRew progDet N_max (rewinder (proj0, slots0, (evalDetPure (fun _ d => d) default progDet ω).2)) >>=
            fun p => pure ((some full0, p.1), 1 + p.2)) =
            ((fun p : Option Out × Nat => ((some full0, p.1), p.2 + 1)) <$>
              evalPureRew progDet N_max (rewinder (proj0, slots0, (evalDetPure (fun _ d => d) default progDet ω).2))) := by
          rw [map_eq_bind_pure_comp]; congr 1; funext ⟨o, c⟩; simp [Nat.add_comm]
        rw [hMap]
        have hEC : Rewinding.expectedCalls ((fun p : Option Out × Nat => ((some full0, p.1), p.2 + 1)) <$>
              evalPureRew progDet N_max (rewinder (proj0, slots0, (evalDetPure (fun _ d => d) default progDet ω).2))) =
            Rewinding.expectedCalls (evalPureRew progDet N_max (rewinder (proj0, slots0, (evalDetPure (fun _ d => d) default progDet ω).2))) + 1 := by
          let : MeasurableSpace (Option Out × Nat) := ⊤
          let : MeasurableSpace ((Option Full × Option Out) × Nat) := ⊤
          rw [expectedCalls_eq_lintegral_snd, expectedCalls_eq_lintegral_snd,
            lintegral_evalDist_map_of_discrete]
          simp only [Nat.cast_add, Nat.cast_one]
          rw [MeasureTheory.lintegral_add_right _ measurable_const,
            MeasureTheory.lintegral_const, evalDist_apply_univ_eq_one, mul_one]
        rw [hEC, add_comm]
  simp_rw [hInner]
  rw [MeasureTheory.lintegral_add_left measurable_const, MeasureTheory.lintegral_const,
    evalDist_apply_univ_eq_one, mul_one]
  gcongr

lemma expectedCalls_stage4_ipa_arith (Q k : Nat) (hk : 1 ≤ k) :
    1 + ((8 * 3 ^ k - 3 : Nat) : ℝ≥0∞) * (Q + 1 : ℝ≥0∞) ≤
      (5 * (Q + 1) * 5 ^ k : ℝ≥0∞) := by
  have hCoeff : (8 * 3 ^ k - 3) + 1 ≤ 5 * 5 ^ k := by
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hk
    induction d with
    | zero => norm_num
    | succ d ih =>
        have h3 : 3 ^ (1 + (d + 1)) = 3 * 3 ^ (1 + d) := by rw [← Nat.add_assoc, pow_succ]; ring
        have h5 : 5 ^ (1 + (d + 1)) = 5 * 5 ^ (1 + d) := by rw [← Nat.add_assoc, pow_succ]; ring
        have h3ge : 3 ≤ 3 ^ (1 + d) := by
          calc 3 = 3 ^ 1 := by norm_num
            _ ≤ 3 ^ (1 + d) := Nat.pow_le_pow_right (by norm_num) (by omega)
        rw [h3, h5]; omega
  have hNat : 1 + (8 * 3 ^ k - 3) * (Q + 1) ≤ 5 * (Q + 1) * 5 ^ k := by
    calc 1 + (8 * 3 ^ k - 3) * (Q + 1)
        ≤ (Q + 1) + (8 * 3 ^ k - 3) * (Q + 1) := by omega
      _ = ((8 * 3 ^ k - 3) + 1) * (Q + 1) := by ring
      _ ≤ (5 * 5 ^ k) * (Q + 1) := Nat.mul_le_mul_right (Q + 1) hCoeff
      _ = 5 * (Q + 1) * 5 ^ k := by ring
  exact_mod_cast hNat

lemma expectedCalls_stage4_spartan_arith (Q k : Nat) (hk : 1 ≤ k) :
    1 + ((24 * 3 ^ k - 6 : Nat) : ℝ≥0∞) * (Q + 1 : ℝ≥0∞) ≤
      (18 * (Q + 1) * 5 ^ k : ℝ≥0∞) := by
  have hCoeff : (24 * 3 ^ k - 6) + 1 ≤ 18 * 5 ^ k := by
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hk
    induction d with
    | zero => norm_num
    | succ d ih =>
        have h3 : 3 ^ (1 + (d + 1)) = 3 * 3 ^ (1 + d) := by rw [← Nat.add_assoc, pow_succ]; ring
        have h5 : 5 ^ (1 + (d + 1)) = 5 * 5 ^ (1 + d) := by rw [← Nat.add_assoc, pow_succ]; ring
        have h3ge : 3 ≤ 3 ^ (1 + d) := by
          calc 3 = 3 ^ 1 := by norm_num
            _ ≤ 3 ^ (1 + d) := Nat.pow_le_pow_right (by norm_num) (by omega)
        rw [h3, h5]; omega
  have hNat : 1 + (24 * 3 ^ k - 6) * (Q + 1) ≤ 18 * (Q + 1) * 5 ^ k := by
    calc 1 + (24 * 3 ^ k - 6) * (Q + 1)
        ≤ (Q + 1) + (24 * 3 ^ k - 6) * (Q + 1) := by omega
      _ = ((24 * 3 ^ k - 6) + 1) * (Q + 1) := by ring
      _ ≤ (18 * 5 ^ k) * (Q + 1) := Nat.mul_le_mul_right (Q + 1) hCoeff
      _ = 18 * (Q + 1) * 5 ^ k := by ring
  exact_mod_cast hNat

end BellaNova.Nova.Protocol
