import OMAReductions.R_mo_506584_R1

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/mo-506584.lean (author @scott-cmd11)
-- The declarations below are copied verbatim from that merged proof (only those this step uses), followed by this step's proof.

/-! The Kostka dominance inequality from Greene shape and the RSK count.

The proof uses a one-bit coupling obtained by matching parentheses cyclically.
Lifting it to disjoint increasing-subsequence covers handles a unit transfer
between the first two letters. The Bender–Knuth involution on the catalogue
tableaux and the fixed-content RSK count allow any pair of letters to be moved
to those positions. A chain of unit transfers handles dominance.
-/


namespace CoverTransport

private def isCover {n r : ℕ} (word : Fin n → ℕ) (mark : Fin n → Option (Fin r)) : Prop :=
  ∀ i j color, i < j → mark i = some color → mark j = some color → word i ≤ word j

private def selected {n r : ℕ} (mark : Fin n → Option (Fin r)) : Finset (Fin n) :=
  Finset.univ.filter fun i => (mark i).isSome = true

private def intervalLISLE {n : ℕ} (old new : Fin n → ℕ) : Prop :=
  ∀ lower upper : ℕ, ∀ S : Finset (Fin n),
    (∀ i ∈ S, lower ≤ i.val ∧ i.val < upper ∧ old i < 2) → MonotoneOn old ↑S →
      ∃ T : Finset (Fin n),
        (∀ i ∈ T, lower ≤ i.val ∧ i.val < upper ∧ new i < 2) ∧
        MonotoneOn new ↑T ∧ S.card ≤ T.card

set_option maxHeartbeats 1000000 in
theorem replace_at_cuts {n r : ℕ} (old new : Fin n → ℕ)
    (hsame : ∀ i, 2 ≤ old i → new i = old i) (hlow : ∀ i, old i < 2 ↔ new i < 2)
    (hlis : intervalLISLE old new) (mark : Fin n → Option (Fin r)) (hmark : isCover old mark)
    (first second : Fin r) (cut upper : ℕ) (hcut : cut ≤ upper)
    (hdistinct : cut = 0 ∨ first ≠ second)
    (hchosen : ∀ i ∈ selected mark, old i < 2 → cut ≤ i.val →
      mark i = some first ∧ i.val < upper)
    (hfirst : ∀ i, 2 ≤ old i → mark i = some first → upper ≤ i.val)
    (hsecond : ∀ i, 2 ≤ old i → mark i = some second → cut ≤ i.val) :
    ∃ mark' : Fin n → Option (Fin r),
      isCover new mark' ∧ (selected mark).card ≤ (selected mark').card := by
  classical
  let High := (selected mark).filter fun i => 2 ≤ old i
  let Prefix := Finset.univ.filter fun i : Fin n => i.val < cut ∧ old i < 2
  let Slice := (selected mark).filter fun i => cut ≤ i.val ∧ old i < 2
  have slice_mem {i : Fin n} (hi : i ∈ Slice) := Finset.mem_filter.mp hi
  have slice_lim : ∀ i ∈ Slice, cut ≤ i.val ∧ i.val < upper ∧ old i < 2 := by
    intro i hi
    obtain ⟨hm, hc, hl⟩ := slice_mem hi
    exact ⟨hc, (hchosen i hm hl hc).2, hl⟩
  have slice_inc : MonotoneOn old ↑Slice := by
    intro i hi j hj hij
    obtain ⟨him, hic, hil⟩ := slice_mem (Finset.mem_coe.mp hi)
    obtain ⟨hjm, hjc, hjl⟩ := slice_mem (Finset.mem_coe.mp hj)
    rcases eq_or_lt_of_le hij with rfl | hij
    · exact le_rfl
    · exact hmark i j first hij (hchosen i him hil hic).1 (hchosen j hjm hjl hjc).1
  obtain ⟨T, hT, hTinc, hTcard⟩ := hlis cut upper Slice slice_lim slice_inc
  let mark' : Fin n → Option (Fin r) := fun i =>
    if old i < 2 then
      if i.val < cut then some (if new i = 0 then first else second)
      else if i ∈ T then some first else none
    else mark i
  have mkHigh {i : Fin n} (hi : 2 ≤ old i) : mark' i = mark i := by
    dsimp only [mark']
    rw [if_neg (not_lt_of_ge hi)]
  have mkPrefix {i : Fin n} (hi : old i < 2) (hc : i.val < cut) :
      mark' i = some (if new i = 0 then first else second) := by
    dsimp only [mark']
    rw [if_pos hi, if_pos hc]
  have mkT {i : Fin n} (hi : i ∈ T) : mark' i = some first := by
    obtain ⟨hc, _, hl⟩ := hT i hi
    dsimp only [mark']
    rw [if_pos ((hlow i).mpr hl), if_neg (not_lt_of_ge hc), if_pos hi]
  have lowCase {i : Fin n} {color : Fin r} (hi : old i < 2) (hm : mark' i = some color) :
      (i.val < cut ∧ (new i = 0 ∧ color = first ∨ new i = 1 ∧ color = second)) ∨
        (i ∈ T ∧ color = first) := by
    by_cases hc : i.val < cut
    · left
      refine ⟨hc, ?_⟩
      rw [mkPrefix hi hc] at hm
      by_cases hzero : new i = 0
      · exact Or.inl ⟨hzero, (by simpa [hzero] using hm.symm)⟩
      · have hl := (hlow i).mp hi
        exact Or.inr ⟨by omega, (by simpa [hzero] using hm.symm)⟩
    · right
      by_cases ht : i ∈ T
      · exact ⟨ht, Option.some.inj (hm.symm.trans (mkT ht))⟩
      · dsimp only [mark'] at hm
        rw [if_pos hi, if_neg hc, if_neg ht] at hm
        contradiction
  refine ⟨mark', ?_, ?_⟩
  · intro i j color hij hi hj
    by_cases hil : old i < 2 <;> by_cases hjl : old j < 2
    · rcases lowCase hil hi with ⟨ic, ⟨iz, _⟩ | ⟨io, icol⟩⟩ | ⟨iT, icol⟩
      · omega
      · rcases lowCase hjl hj with ⟨jc, ⟨jz, jcol⟩ | ⟨jo, _⟩⟩ | ⟨_, jcol⟩
        · exact False.elim (hdistinct.elim (by omega) (fun hn => hn (jcol.symm.trans icol)))
        · omega
        · exact False.elim (hdistinct.elim (by omega) (fun hn => hn (jcol.symm.trans icol)))
      · rcases lowCase hjl hj with ⟨jc, _⟩ | ⟨jT, _⟩
        · have ic := (hT i iT).1
          have hij' : i.val < j.val := hij
          omega
        · exact hTinc (Finset.mem_coe.mpr iT) (Finset.mem_coe.mpr jT) hij.le
    · have ha := (hlow i).mp hil
      have hb := hsame j (Nat.le_of_not_lt hjl)
      omega
    · have hiHigh := Nat.le_of_not_lt hil
      have hiOld : mark i = some color := (mkHigh hiHigh).symm.trans hi
      have hij' : i.val < j.val := hij
      rcases lowCase hjl hj with ⟨jc, ⟨_, jcol⟩ | ⟨_, jcol⟩⟩ | ⟨jT, jcol⟩
      · have hb := hfirst i hiHigh (hiOld.trans (congrArg some jcol))
        omega
      · have hb := hsecond i hiHigh (hiOld.trans (congrArg some jcol))
        omega
      · have hb := hfirst i hiHigh (hiOld.trans (congrArg some jcol))
        have hl := (hT j jT).2.1
        omega
    · have hiHigh := Nat.le_of_not_lt hil
      have hjHigh := Nat.le_of_not_lt hjl
      rw [hsame i hiHigh, hsame j hjHigh]
      exact hmark i j color hij ((mkHigh hiHigh).symm.trans hi) ((mkHigh hjHigh).symm.trans hj)
  · have selectedOld : selected mark ⊆ High ∪ (Prefix ∪ Slice) := by
      intro i hi
      by_cases hl : old i < 2
      · apply Finset.mem_union.mpr
        right
        by_cases hc : i.val < cut
        · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hc, hl⟩)
        · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hi, Nat.le_of_not_lt hc, hl⟩)
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hi, Nat.le_of_not_lt hl⟩)
    have selectedNew : High ∪ (Prefix ∪ T) ⊆ selected mark' := by
      intro i hi
      rcases Finset.mem_union.mp hi with high | other
      · obtain ⟨hm, hh⟩ := Finset.mem_filter.mp high
        simpa [selected, mkHigh hh] using hm
      · rcases Finset.mem_union.mp other with before | middle
        · obtain ⟨_, hc, hl⟩ := Finset.mem_filter.mp before
          simp [selected, mkPrefix hl hc]
        · simp [selected, mkT middle]
    have hd₁ : Disjoint Prefix Slice := Finset.disjoint_left.mpr fun i hp hs =>
      (not_lt_of_ge (slice_mem hs).2.1) (Finset.mem_filter.mp hp).2.1
    have hd₂ : Disjoint Prefix T := Finset.disjoint_left.mpr fun i hp ht =>
      (not_lt_of_ge (hT i ht).1) (Finset.mem_filter.mp hp).2.1
    have high_disjoint (S : Finset (Fin n)) (hS : ∀ i ∈ S, old i < 2) : Disjoint High S :=
      Finset.disjoint_left.mpr fun i hh hs => (not_lt_of_ge (Finset.mem_filter.mp hh).2) (hS i hs)
    have hd₃ : Disjoint High (Prefix ∪ Slice) := high_disjoint _ fun i hi =>
      (Finset.mem_union.mp hi).elim (fun hp => (Finset.mem_filter.mp hp).2.2) (fun hs => (slice_mem hs).2.2)
    have hd₄ : Disjoint High (Prefix ∪ T) := high_disjoint _ fun i hi =>
      (Finset.mem_union.mp hi).elim (fun hp => (Finset.mem_filter.mp hp).2.2) (fun ht => (hlow i).mpr (hT i ht).2.2)
    calc
      (selected mark).card ≤ (High ∪ (Prefix ∪ Slice)).card := Finset.card_le_card selectedOld
      _ = High.card + (Prefix.card + Slice.card) := by rw [Finset.card_union_of_disjoint hd₃, Finset.card_union_of_disjoint hd₁]
      _ ≤ High.card + (Prefix.card + T.card) := by omega
      _ = (High ∪ (Prefix ∪ T)).card := by rw [Finset.card_union_of_disjoint hd₄, Finset.card_union_of_disjoint hd₂]
      _ ≤ (selected mark').card := Finset.card_le_card selectedNew

set_option maxHeartbeats 1200000 in
/-- Keeping the larger letters fixed, binary substring dominance lifts to all cover sizes. -/
theorem lift {n r : ℕ} (old new : Fin n → ℕ)
    (hsame : ∀ i, 2 ≤ old i → new i = old i) (hlow : ∀ i, old i < 2 ↔ new i < 2)
    (hlis : intervalLISLE old new) (mark : Fin n → Option (Fin r)) (hmark : isCover old mark) :
    ∃ mark' : Fin n → Option (Fin r),
      isCover new mark' ∧ (selected mark).card ≤ (selected mark').card := by
  classical
  let L := (selected mark).filter fun i => old i < 2
  have mark_selected {i : Fin n} (hi : i ∈ selected mark) : ∃ c, mark i = some c := by
    unfold selected at hi
    cases h : mark i with
    | none => simp [h] at hi
    | some c => exact ⟨c, rfl⟩
  have selected_of_mark {i : Fin n} {c : Fin r} (hi : mark i = some c) : i ∈ selected mark := by
    simp [selected, hi]
  by_cases hL : L.Nonempty
  · let j := L.max' hL
    obtain ⟨hjmark, hjlow⟩ := Finset.mem_filter.mp (L.max'_mem hL)
    obtain ⟨first, hjfirst⟩ := mark_selected hjmark
    have upper_bound (i : Fin n) (hi : i ∈ L) : i.val < j.val + 1 := by
      have h : i.val ≤ j.val := L.le_max' i hi
      omega
    have high_after (k : Fin n) {c : Fin r} (hk : old k < 2) (hkc : mark k = some c) :
        ∀ i, 2 ≤ old i → mark i = some c → k.val + 1 ≤ i.val := by
      intro i hi hic
      by_contra! hno
      rcases eq_or_lt_of_le (show i ≤ k from by change i.val ≤ k.val; omega) with rfl | hil
      · omega
      · have h := hmark i k c hil hic hkc
        omega
    let M := L.filter fun i => mark i ≠ some first
    by_cases hM : M.Nonempty
    · let k := M.max' hM
      obtain ⟨hkL, hknot⟩ := Finset.mem_filter.mp (M.max'_mem hM)
      obtain ⟨hkmark, hklow⟩ := Finset.mem_filter.mp hkL
      obtain ⟨second, hksecond⟩ := mark_selected hkmark
      have distinct : first ≠ second := fun e => hknot (hksecond.trans (congrArg some e.symm))
      have cut_le : k.val + 1 ≤ j.val + 1 := by
        have h := upper_bound k hkL
        omega
      refine replace_at_cuts old new hsame hlow hlis mark hmark first second
        (k.val + 1) (j.val + 1) cut_le (Or.inr distinct) ?_
        (high_after j hjlow hjfirst) (high_after k hklow hksecond)
      intro i hi hilow hcut
      have hmem : i ∈ L := Finset.mem_filter.mpr ⟨hi, hilow⟩
      refine ⟨?_, upper_bound i hmem⟩
      by_contra hc
      have hm : i ∈ M := Finset.mem_filter.mpr ⟨hmem, hc⟩
      have hle : i.val ≤ k.val := M.le_max' i hm
      omega
    · refine replace_at_cuts old new hsame hlow hlis mark hmark first first 0 (j.val + 1)
        (Nat.zero_le _) (Or.inl rfl) ?_ (high_after j hjlow hjfirst) (fun i _ _ => Nat.zero_le _)
      intro i hi hilow _
      have hmem : i ∈ L := Finset.mem_filter.mpr ⟨hi, hilow⟩
      refine ⟨?_, upper_bound i hmem⟩
      by_contra hc
      exact hM ⟨i, Finset.mem_filter.mpr ⟨hmem, hc⟩⟩
  · refine ⟨mark, ?_, le_rfl⟩
    intro i j c hij hi hj
    have hasHigh {k : Fin n} (hk : mark k = some c) : 2 ≤ old k := by
      by_contra! hklow
      exact hL ⟨k, Finset.mem_filter.mpr ⟨selected_of_mark hk, hklow⟩⟩
    rw [hsame i (hasHigh hi), hsame j (hasHigh hj)]
    exact hmark i j c hij hi hj

end CoverTransport

namespace SafeBinaryFlip

private def symbols {n : ℕ} (word : Fin n → ℕ) (start stop : ℕ) (symbol : ℕ) : Finset (Fin n) :=
  Finset.univ.filter fun i => start ≤ i.val ∧ i.val < stop ∧ word i = symbol

set_option maxHeartbeats 1000000 in
theorem preserves {n : ℕ} (old : Fin n → ℕ) (j : Fin n)
    (hbinary : ∀ i, old i < 2) (hj : old j = 1)
    (hbalance : ∀ start ≤ j.val,
      (symbols old start j.val 1).card ≤ (symbols old start j.val 0).card) :
    CoverTransport.intervalLISLE old (Function.update old j 0) := by
  classical
  let new := Function.update old j 0
  have hnew (i : Fin n) : new i < 2 := by
    by_cases h : i = j
    · subst i
      simp [new]
    · simpa [new, Function.update_of_ne h] using hbinary i
  intro lower upper S hS hmono
  by_cases hjS : j ∈ S
  · let ones := S.filter (fun i => i ≤ j ∧ old i = 1)
    have hones : ones.Nonempty := ⟨j, Finset.mem_filter.mpr ⟨hjS, le_rfl, hj⟩⟩
    let first := ones.min' hones
    have hfmem : first ∈ ones := ones.min'_mem hones
    obtain ⟨hfS, hfj, hfone⟩ := Finset.mem_filter.mp hfmem
    let kept := S.filter fun i => i < first ∨ j ≤ i
    let removed := S.filter fun i => first ≤ i ∧ i < j
    let zeros := symbols old first.val j.val 0
    have hrsub : removed ⊆ symbols old first.val j.val 1 := by
      intro i hi
      obtain ⟨hiS, hfi, hij⟩ := Finset.mem_filter.mp hi
      have hge := hmono (Finset.mem_coe.mpr hfS) (Finset.mem_coe.mpr hiS) hfi
      have hOne : old i = 1 := by have := hbinary i; omega
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hfi, hij, hOne⟩
    have hpart : S = kept ∪ removed := by
      ext i
      simp only [kept, removed, Finset.mem_union, Finset.mem_filter]
      constructor
      · intro hi
        by_cases hif : i < first
        · exact Or.inl ⟨hi, Or.inl hif⟩
        · by_cases hij : i < j
          · exact Or.inr ⟨hi, le_of_not_gt hif, hij⟩
          · exact Or.inl ⟨hi, Or.inr (le_of_not_gt hij)⟩
      · exact fun h => h.elim And.left And.left
    have disjoint (middle : Finset (Fin n)) (lim : ∀ i ∈ middle, first ≤ i ∧ i < j) :
        Disjoint kept middle := Finset.disjoint_left.mpr fun i hk hm => by
      obtain ⟨hfi, hij⟩ := lim i hm
      exact ((Finset.mem_filter.mp hk).2).elim (not_lt_of_ge hfi) (not_le_of_gt hij)
    have rz : removed.card ≤ zeros.card :=
      (Finset.card_le_card hrsub).trans (hbalance first.val hfj)
    have hranges {i : Fin n} (hz : i ∈ zeros) : first ≤ i ∧ i < j ∧ old i = 0 :=
      (Finset.mem_filter.mp hz).2
    refine ⟨kept ∪ zeros, ?_, ?_, ?_⟩
    · intro i hi
      rcases Finset.mem_union.mp hi with hk | hz
      · exact ⟨(hS _ (Finset.mem_filter.mp hk).1).1, (hS _ (Finset.mem_filter.mp hk).1).2.1, hnew i⟩
      · obtain ⟨hfi, hij, _⟩ := hranges hz
        have hfi' : first.val ≤ i.val := hfi
        have hij' : i.val < j.val := hij
        exact ⟨(hS _ hfS).1.trans hfi', hij'.trans (hS _ hjS).2.1, hnew i⟩
    · have zeroOnLeft {i : Fin n} (hi : i ∈ kept ∪ zeros) (hij : i ≤ j) : new i = 0 := by
        by_cases e : i = j
        · subst i
          simp [new]
        have hlt := lt_of_le_of_ne hij e
        rw [show new i = old i from Function.update_of_ne e _ _]
        rcases Finset.mem_union.mp hi with hk | hz
        · obtain ⟨hiS, hbefore | hafter⟩ := Finset.mem_filter.mp hk
          · by_contra hn
            have hone : old i = 1 := by have := hbinary i; omega
            have hiO : i ∈ ones := Finset.mem_filter.mpr ⟨hiS, hij, hone⟩
            exact (not_le_of_gt hbefore) (ones.min'_le i hiO)
          · exact False.elim ((not_le_of_gt hlt) hafter)
        · exact (hranges hz).2.2
      have oneOnRight {i : Fin n} (hi : i ∈ kept ∪ zeros) (hji : j < i) : new i = 1 := by
        rw [show new i = old i from Function.update_of_ne hji.ne.symm _ _]
        rcases Finset.mem_union.mp hi with hk | hz
        · have hiS := (Finset.mem_filter.mp hk).1
          have hge := hmono (Finset.mem_coe.mpr hjS) (Finset.mem_coe.mpr hiS) hji.le
          have hlt := hbinary i
          omega
        · exact False.elim ((not_lt_of_ge hji.le) (hranges hz).2.1)
      intro i hi k hk hik
      change new i ≤ new k
      by_cases h : i ≤ j
      · rw [zeroOnLeft (Finset.mem_coe.mp hi) h]
        exact Nat.zero_le _
      · have hji := lt_of_not_ge h
        rw [oneOnRight (Finset.mem_coe.mp hi) hji, oneOnRight (Finset.mem_coe.mp hk) (hji.trans_le hik)]
    · rw [hpart, Finset.card_union_of_disjoint (disjoint removed fun _ h => (Finset.mem_filter.mp h).2),
        Finset.card_union_of_disjoint (disjoint zeros fun _ h => ⟨(hranges h).1, (hranges h).2.1⟩)]
      exact Nat.add_le_add_left rz _
  · have unchanged {i : Fin n} (hi : i ∈ S) : new i = old i := by
      have hne : i ≠ j := fun h => hjS (h ▸ hi)
      exact Function.update_of_ne hne _ _
    refine ⟨S, ?_, ?_, le_rfl⟩
    · intro i hi
      change lower ≤ i.val ∧ i.val < upper ∧ new i < 2
      rw [unchanged hi]
      exact hS _ hi
    · intro i hi k hk hik
      change new i ≤ new k
      rw [unchanged (Finset.mem_coe.mp hi), unchanged (Finset.mem_coe.mp hk)]
      exact hmono hi hk hik

end SafeBinaryFlip

namespace CyclicStack

private def step (h : ℕ) (bit : Bool) : ℕ := if bit then h + 1 else h - 1

private def drift (bit : Bool) : ℤ := if bit then 1 else -1

private def run (w : List Bool) (h : ℕ) : ℕ := w.foldl step h

private def total (w : List Bool) : ℤ := (w.map drift).sum

theorem run_append (u v : List Bool) (h : ℕ) : run (u ++ v) h = run v (run u h) := by
  simp [run]

theorem total_append (u v : List Bool) : total (u ++ v) = total u + total v := by
  simp [total]

private theorem step_max (h : ℕ) (bit : Bool) : (step h bit : ℤ) = max 0 ((h : ℤ) + drift bit) := by
  cases bit <;> simp [step, drift] <;> omega

theorem finish (w : List Bool) (h : ℕ) :
    (run w h : ℤ) = max (run w 0 : ℤ) ((h : ℤ) + total w) := by
  induction w using List.reverseRecOn with
  | nil => simp [run, total]
  | append_singleton w bit ih =>
    rw [run_append, run_append, total_append]
    have hs : total [bit] = drift bit := by simp [total]
    rw [hs]
    change (step (run w h) bit : ℤ) = max (step (run w 0) bit : ℤ)
      ((h : ℤ) + (total w + drift bit))
    rw [step_max, step_max, ih]
    omega

theorem monotone_start (w : List Bool) : Monotone (run w) := by
  intro a b hab
  have eq₁ := finish w a
  have eq₂ := finish w b
  omega

theorem from_zero_fixed (w : List Bool) (htotal : total w ≤ 0) :
    run w (run w 0) = run w 0 := by
  have h := finish w (run w 0)
  omega

theorem shift_down (w : List Bool) (h : ℕ)
    (hpos : ∀ k ≤ w.length, 0 < run (w.take k) h) : run w (h - 1) = run w h - 1 := by
  induction w generalizing h with
  | nil => rfl
  | cons bit w ih =>
    have hh : 0 < h := by simpa [run] using hpos 0 (Nat.zero_le _)
    have hs : 0 < step h bit := by simpa [run] using hpos 1 (by simp)
    have hf : step (h - 1) bit = step h bit - 1 := by
      cases bit <;> simp [step] at *
      all_goals omega
    change run w (step (h - 1) bit) = run w (step h bit) - 1
    rw [hf]
    apply ih
    intro k hk
    have hpre := hpos (k + 1) (by simpa using Nat.succ_le_succ hk)
    simpa [List.take_succ_cons, run] using hpre

theorem touches_zero (w : List Bool) (htotal : total w ≤ 0) :
    ∃ k ≤ w.length, run (w.take k) (run w 0) = 0 := by
  by_contra! h
  let a := run w 0
  have shift := shift_down w a (fun k hk => Nat.pos_of_ne_zero (h k hk))
  have hx : 0 < a := Nat.pos_of_ne_zero (by simpa [a, run] using h 0 (Nat.zero_le _))
  have fixed : run w a = a := from_zero_fixed w htotal
  rw [fixed] at shift
  have lower : a ≤ run w (a - 1) := monotone_start w (Nat.zero_le _)
  omega

theorem zero_implies_suffix (w : List Bool) (h : ℕ) (hz : run w h = 0) (k : ℕ) :
    total (w.drop k) ≤ 0 := by
  have hsplit : run (w.drop k) (run (w.take k) h) = 0 := by
    rw [← run_append, List.take_append_drop]
    exact hz
  have hformula := finish (w.drop k) (run (w.take k) h)
  rw [hsplit] at hformula
  omega

theorem at_cut (u v : List Bool) (hnet : total (u ++ v) ≤ 0) :
    run (v ++ u) 0 = run u (run (u ++ v) 0) := by
  simp only [run_append, total_append] at *
  have h₁ := finish u (run v 0)
  have h₂ := finish u (run v (run u 0))
  have h₃ := finish v (run u 0)
  omega

theorem safe_cut (u v : List Bool) (hnet : total (u ++ v) ≤ 0)
    (hz : run (v ++ u) 0 = 0) : run u 0 = 0 := by
  have h := monotone_start u (Nat.zero_le (run (u ++ v) 0))
  rw [← at_cut u v hnet, hz] at h
  exact Nat.eq_zero_of_le_zero h

private def freeCount (w : List Bool) (h : ℕ) : ℕ :=
  match w with
  | [] => 0
  | b :: v => (if !b && h == 0 then 1 else 0) + freeCount v (step h b)

theorem conservation (w : List Bool) (h : ℕ) :
    (run w h : ℤ) = (h : ℤ) + total w + (freeCount w h : ℤ) := by
  induction w generalizing h with
  | nil => simp [run, total, freeCount]
  | cons b w ih =>
    change (run w (step h b) : ℤ) = (h : ℤ) + total (b :: w) + (freeCount (b :: w) h : ℤ)
    rw [ih]
    cases b <;> by_cases hz : h = 0 <;> simp [total, freeCount, step, drift, hz] <;> omega

theorem total_counts (w : List Bool) : total w = (w.count true : ℤ) - (w.count false : ℤ) := by
  induction w with
  | nil => simp [total]
  | cons b w ih =>
    have he : total (b :: w) = drift b + total w := by simp [total]
    rw [he, ih]
    cases b <;> simp [drift] <;> omega

theorem free_append (u v : List Bool) (h : ℕ) :
    freeCount (u ++ v) h = freeCount u h + freeCount v (run u h) := by
  have h₁ := conservation u h
  have h₂ := conservation v (run u h)
  have h₃ := conservation (u ++ v) h
  rw [run_append, total_append] at h₃
  omega

end CyclicStack

namespace PrimitiveExcursions

open CyclicStack

private def dyck (w : List Bool) : Prop := run w 0 = 0 ∧ total w = 0

private theorem no_free_before_zero {w : List Bool} {h : ℕ}
    (hpos : ∀ k ≤ w.length, 0 < run (w.take k) h) : freeCount w h = 0 := by
  induction w generalizing h with
  | nil => rfl
  | cons b w ih =>
    have hh : h ≠ 0 := (show 0 < h by simpa [run] using hpos 0 (Nat.zero_le _)).ne'
    have ht : ∀ k ≤ w.length, 0 < run (w.take k) (step h b) := by
      intro k hk
      simpa [List.take_succ_cons, run] using hpos (k + 1) (by simpa using Nat.succ_le_succ hk)
    simp [freeCount, hh, ih ht]

theorem first_return (w : List Bool) (h : ℕ) (hpos : 0 < h) (hend : run w h = 0) :
    ∃ D tail : List Bool, w = D ++ false :: tail ∧ run D h = 1 ∧
      (∀ k ≤ D.length, 0 < run (D.take k) h) ∧ run tail 0 = 0 := by
  induction w generalizing h with
  | nil => simp [run] at hend; omega
  | cons b w ih =>
    have htail : run w (step h b) = 0 := hend
    by_cases hs : step h b = 0
    · have hb : b = false := by cases b <;> simp [step] at hs ⊢
      subst b
      have hone : h = 1 := by simp [step] at hs; omega
      exact ⟨[], w, rfl, hone, fun k _ => by simpa [run] using hpos, hs ▸ htail⟩
    · obtain ⟨D, tail, hshape, hD, hp, ht⟩ := ih (step h b) (Nat.pos_of_ne_zero hs) htail
      refine ⟨b :: D, tail, by simp [hshape], hD, ?_, ht⟩
      intro k hk
      cases k with
      | zero => exact hpos
      | succ k => exact hp k (by simpa using hk)

theorem opened_excursion {w : List Bool} (h : run (true :: w) 0 = 0) :
    ∃ D tail : List Bool, w = D ++ false :: tail ∧ dyck D ∧ run tail 0 = 0 := by
  have hclosed : run w 1 = 0 := h
  obtain ⟨D, tail, he, hend, hpos, htail⟩ := first_return w 1 (by decide) hclosed
  have h0 : run D 0 = 0 := by simpa [hend] using shift_down D 1 hpos
  have hfree := no_free_before_zero hpos
  have hc := conservation D 1
  rw [hend, hfree] at hc
  exact ⟨D, tail, he, ⟨h0, by omega⟩, htail⟩

theorem first_free (w : List Bool) (h : ℕ) (hfree : 0 < freeCount w h) :
    ∃ D tail : List Bool, w = D ++ false :: tail ∧ run D h = 0 ∧ freeCount D h = 0 := by
  induction w generalizing h with
  | nil => simp [freeCount] at hfree
  | cons b w ih =>
    by_cases hb : b = false ∧ h = 0
    · obtain ⟨rfl, rfl⟩ := hb
      exact ⟨[], w, rfl, rfl, rfl⟩
    · have hfree' : 0 < freeCount w (step h b) := by
        cases b
        · have hne : h ≠ 0 := fun he => hb ⟨rfl, he⟩
          simpa [freeCount, hne] using hfree
        · simpa [freeCount] using hfree
      obtain ⟨D, tail, hshape, hD, ht⟩ := ih _ hfree'
      refine ⟨b :: D, tail, by simp [hshape], hD, ?_⟩
      cases b
      · have hne : h ≠ 0 := fun he => hb ⟨rfl, he⟩
        simp [freeCount, hne, ht]
      · simp [freeCount, ht]

theorem free_prefix_dyck {w : List Bool} (h : 0 < freeCount w 0) :
    ∃ D tail : List Bool, w = D ++ false :: tail ∧ dyck D := by
  obtain ⟨D, tail, he, hz, hf⟩ := first_free w 0 h
  have hc := conservation D 0
  rw [hz, hf] at hc
  exact ⟨D, tail, he, ⟨hz, by omega⟩⟩

theorem primitive_surgery (D : List Bool) (hy : dyck D) :
    run (true :: (D ++ [false])) 0 = 0 ∧ freeCount (true :: (D ++ [false])) 0 = 0 ∧
    run (false :: (D ++ [false])) 0 = 0 ∧ freeCount (false :: (D ++ [false])) 0 = 2 := by
  obtain ⟨hz, ht⟩ := hy
  have h1 : run D 1 = 1 := by have h := finish D 1; rw [hz, ht] at h; omega
  have hf0 : freeCount D 0 = 0 := by have h := conservation D 0; rw [hz, ht] at h; omega
  have hf1 : freeCount D 1 = 0 := by have h := conservation D 1; rw [h1, ht] at h; omega
  have hr (a : ℕ) : run (D ++ [false]) a = run D a - 1 := by
    rw [run_append]
    rfl
  change run (D ++ [false]) 1 = 0 ∧ 0 + freeCount (D ++ [false]) 1 = 0 ∧
      run (D ++ [false]) 0 = 0 ∧ 1 + freeCount (D ++ [false]) 0 = 2
  rw [hr, hr, free_append, free_append, hz, h1, hf0, hf1]
  decide

end PrimitiveExcursions

namespace ExcursionPartitions

open CyclicStack PrimitiveExcursions

private def closedBlock (w : List Bool) : Prop :=
  w = [false] ∨ ∃ D, dyck D ∧ w = true :: (D ++ [false])

theorem closed_decomposition (w : List Bool) (h : run w 0 = 0) :
    ∃ blocks : List (List Bool), w = blocks.flatten ∧ ∀ b ∈ blocks, closedBlock b := by
  generalize hv : w.length = n
  induction n using Nat.strong_induction_on generalizing w with
  | h n ih =>
    cases w with
    | nil => exact ⟨[], rfl, by simp⟩
    | cons b w =>
      cases b
      · have hr : run w 0 = 0 := h
        obtain ⟨blocks, he, hblocks⟩ := ih w.length (by simp at hv; omega) w hr rfl
        refine ⟨[false] :: blocks, by simp [he], ?_⟩
        intro b hb
        rcases List.mem_cons.mp hb with rfl | hm
        · exact Or.inl rfl
        · exact hblocks _ hm
      · obtain ⟨D, tail, he, hD, ht⟩ := opened_excursion h
        have hlength := congrArg List.length he
        simp at hv hlength
        obtain ⟨blocks, htail, hblocks⟩ := ih tail.length (by omega) tail ht rfl
        refine ⟨(true :: (D ++ [false])) :: blocks, ?_, ?_⟩
        · rw [he, htail]
          simp
        · intro b hb
          rcases List.mem_cons.mp hb with rfl | hm
          · exact Or.inr ⟨D, hD, rfl⟩
          · exact hblocks _ hm

theorem gap_decomposition (w : List Bool) (h : run w 0 = 0) :
    ∃ gaps : List (List Bool),
      false :: w = (gaps.map (fun D => false :: D)).flatten ∧ ∀ D ∈ gaps, dyck D := by
  generalize hv : w.length = n
  induction n using Nat.strong_induction_on generalizing w with
  | h n ih =>
    by_cases hfree : freeCount w 0 = 0
    · have hc := conservation w 0
      rw [h, hfree] at hc
      refine ⟨[w], by simp, ?_⟩
      intro D hd
      obtain rfl : D = w := by simpa using hd
      exact ⟨h, by omega⟩
    · obtain ⟨D, tail, he, hD⟩ := free_prefix_dyck (Nat.pos_of_ne_zero hfree)
      have htail : run tail 0 = 0 := by
        rw [he, run_append, hD.1] at h
        exact h
      have hlength := congrArg List.length he
      simp at hlength
      obtain ⟨gaps, hshape, hs⟩ := ih tail.length (by omega) tail htail rfl
      refine ⟨D :: gaps, ?_, ?_⟩
      · simp only [List.map_cons, List.flatten_cons]
        rw [he, ← hshape]
        rfl
      · intro x hx
        rcases List.mem_cons.mp hx with rfl | hm
        · exact hD
        · exact hs _ hm

end ExcursionPartitions

namespace BinaryRotationWeights

open CyclicStack PrimitiveExcursions
open scoped BigOperators

private def beforeReturn (w : List Bool) (h : ℕ) : List Bool :=
  match w with
  | [] => []
  | b :: v => if step h b = 0 then [] else b :: beforeReturn v (step h b)

private def beforeFree (w : List Bool) (h : ℕ) : List Bool :=
  match w with
  | [] => []
  | b :: v => if b = false ∧ h = 0 then [] else b :: beforeFree v (step h b)

theorem beforeReturn_stops (D tail : List Bool) (h : ℕ)
    (hend : run D h = 1) (hpos : ∀ k ≤ D.length, 0 < run (D.take k) h) :
    beforeReturn (D ++ false :: tail) h = D := by
  induction D generalizing h with
  | nil =>
    have he : h = 1 := hend
    simp [beforeReturn, step, he]
  | cons b D ih =>
    have hs : 0 < step h b := by simpa [run] using hpos 1 (by simp)
    have htail : ∀ k ≤ D.length, 0 < run (D.take k) (step h b) := by
      intro k hk
      simpa [run, List.take_succ_cons] using hpos (k+1) (by simpa using Nat.succ_le_succ hk)
    simp [beforeReturn, hs.ne', ih (step h b) hend htail]

theorem beforeFree_stops (D tail : List Bool) (h : ℕ)
    (hend : run D h = 0) (hno : freeCount D h = 0) :
    beforeFree (D ++ false :: tail) h = D := by
  induction D generalizing h with
  | nil =>
    have he : h = 0 := hend
    simp [beforeFree, he]
  | cons b D ih =>
    have hnext : ¬ (b = false ∧ h = 0) := by
      rintro ⟨rfl, rfl⟩
      simp [freeCount] at hno
    have hrest : freeCount D (step h b) = 0 := by
      change (if !b && h == 0 then 1 else 0) + freeCount D (step h b) = 0 at hno
      omega
    simp [beforeFree, hnext, ih (step h b) hend hrest]

theorem dyck_pos {D : List Bool} (hd : dyck D) :
    run D 1 = 1 ∧ (∀ k ≤ D.length, 0 < run (D.take k) 1) ∧ freeCount D 0 = 0 := by
  have h0 : freeCount D 0 = 0 := by
    have h := conservation D 0
    rw [hd.1, hd.2] at h
    omega
  have h1 : run D 1 = 1 := by
    have h := finish D 1
    rw [hd.1, hd.2] at h
    omega
  refine ⟨h1, ?_, h0⟩
  intro k _
  have happ : freeCount (D.take k) 0 + freeCount (D.drop k) (run (D.take k) 0) = 0 := by
    rw [← free_append, List.take_append_drop, h0]
  have hprefix := conservation (D.take k) 0
  have hzero : freeCount (D.take k) 0 = 0 := by omega
  rw [hzero] at hprefix
  have h := finish (D.take k) 1
  omega

private def openerWeight (w : List Bool) : ℕ :=
  match w with
  | true :: v => if run w 0 = 0 then 1 + (beforeReturn v 1).count true else 0
  | _ => 0

private def gapWeight (w : List Bool) : ℕ :=
  match w with
  | false :: v => if run w 0 = 0 then 1 + (beforeFree v 0).count true else 0
  | _ => 0

theorem opener_mark_count (D tail : List Bool) (hd : dyck D) (ht : run tail 0 = 0) :
    openerWeight (true :: (D ++ false :: tail)) = 1 + D.count true := by
  obtain ⟨h1, hp, _⟩ := dyck_pos hd
  have h : run (true :: (D ++ false :: tail)) 0 = 0 := by
    change run (D ++ false :: tail) 1 = 0
    rw [run_append, h1]
    exact ht
  simp [openerWeight, h, beforeReturn_stops D tail 1 h1 hp]

theorem gap_mark_count (D tail : List Bool) (hd : dyck D) (ht : run tail 0 = 0) :
    gapWeight (false :: (D ++ false :: tail)) = 1 + D.count true := by
  have h : run (false :: (D ++ false :: tail)) 0 = 0 := by
    change run (D ++ false :: tail) 0 = 0
    rw [run_append, hd.1]
    exact ht
  simp [gapWeight, h, beforeFree_stops D tail 0 hd.1 (dyck_pos hd).2.2]

theorem same_cut_weight (w : List Bool) (hnet : total (true :: w) ≤ 0) :
    openerWeight (true :: w) = gapWeight (false :: w) := by
  by_cases hold : run (true :: w) 0 = 0
  · obtain ⟨D, tail, he, hD, ht⟩ := opened_excursion hold
    rw [he, opener_mark_count D tail hD ht, gap_mark_count D tail hD ht]
  · have hnew : run (false :: w) 0 ≠ 0 := by
      intro hc
      have htotal : total (false :: w) = total (true :: w) - 2 := by
        simp [total, drift]
        omega
      have hf := conservation (false :: w) 0
      rw [hc, htotal] at hf
      have hfree : 2 ≤ freeCount (false :: w) 0 := by omega
      change 2 ≤ 1 + freeCount w 0 at hfree
      have hrest : run w 0 = 0 := hc
      obtain ⟨D, tail, he, hD⟩ := free_prefix_dyck (show 0 < freeCount w 0 by omega)
      have ht : run tail 0 = 0 := by
        rw [he, run_append, hD.1] at hrest
        exact hrest
      apply hold
      rw [he]
      change run (D ++ false :: tail) 1 = 0
      rw [run_append, (dyck_pos hD).1]
      exact ht
    simp [openerWeight, gapWeight, hold, hnew]

private def totalCuts (w : List Bool) (weight : List Bool → ℕ) : ℕ :=
  ∑ i ∈ Finset.range w.length, weight (w.rotate i)

theorem totalCuts_rotate (w : List Bool) (weight : List Bool → ℕ) (k : ℕ) :
    totalCuts (w.rotate k) weight = totalCuts w weight := by
  have once (v : List Bool) : totalCuts (v.rotate 1) weight = totalCuts v weight := by
    have lhs := Finset.sum_range_succ' (fun i => weight (v.rotate i)) v.length
    have rhs := Finset.sum_range_succ (fun i => weight (v.rotate i)) v.length
    rw [lhs] at rhs
    unfold totalCuts
    simp only [List.length_rotate, List.rotate_rotate, Nat.add_comm 1]
    simpa using rhs
  induction k with
  | zero => simp
  | succ k ih =>
    rw [← List.rotate_rotate w k 1, once, ih]

end BinaryRotationWeights

namespace CyclicWeightSums

open CyclicStack PrimitiveExcursions BinaryRotationWeights ExcursionPartitions
open scoped BigOperators

private theorem word_drift_of_closed {w : List Bool} (h : run w 0 = 0) : total w ≤ 0 := by
  have hbal := conservation w 0
  rw [h] at hbal
  omega

private theorem run_at_split (left right : List Bool) (h : run (left ++ right) 0 = 0) :
    run (right ++ left) 0 = run left 0 := by
  rw [at_cut left right (word_drift_of_closed h), h]

private theorem rotate_inside (pre block tail : List Bool) (i : ℕ) (hi : i ≤ block.length) :
    ((pre ++ block) ++ tail).rotate (pre.length + i) = (block.drop i ++ tail) ++ (pre ++ block.take i) := by
  have hcut : (pre ++ block.take i).length = pre.length + i := by
    rw [List.length_append, List.length_take_of_le hi]
  have hsplit : ((pre ++ block) ++ tail) = (pre ++ block.take i) ++ (block.drop i ++ tail) := by
    simpa only [List.append_assoc] using
      congrArg (fun xs => (pre ++ xs) ++ tail) (List.take_append_drop i block).symm
  rw [hsplit, ← hcut, List.rotate_append_length_eq]

private theorem source_zero {w : List Bool} (h : 0 < run w 0) : openerWeight w = 0 := by
  cases w with
  | nil => rfl
  | cons b w => cases b <;> simp [openerWeight, h.ne']

private theorem closed_run {w : List Bool} (h : closedBlock w) : run w 0 = 0 := by
  rcases h with rfl | ⟨D, hD, rfl⟩
  · rfl
  · exact (primitive_surgery D hD).1

private theorem closed_flatten (blocks : List (List Bool)) (h : ∀ b ∈ blocks, closedBlock b) :
    run blocks.flatten 0 = 0 := by
  induction blocks with
  | nil => rfl
  | cons b rest ih =>
    change run (b ++ rest.flatten) 0 = 0
    rw [run_append, closed_run (h b (List.mem_cons_self ..))]
    exact ih fun c hc => h c (List.mem_cons_of_mem _ hc)

private theorem source_block (pre block tail : List Bool)
    (hp : run pre 0 = 0) (hb : closedBlock block) (ht : run tail 0 = 0) :
    ∑ i ∈ Finset.range block.length, openerWeight (((pre ++ block) ++ tail).rotate (pre.length + i)) =
      block.count true := by
  have hfull : run ((pre ++ block) ++ tail) 0 = 0 := by rw [run_append, run_append, hp, closed_run hb, ht]
  rcases hb with rfl | ⟨D, hD, rfl⟩
  · rw [show ((pre ++ [false]) ++ tail) = pre ++ (false :: tail) by simp [List.append_assoc]]
    simp [List.rotate_append_length_eq, openerWeight]
  · let B := true :: (D ++ [false])
    have h0 : 0 ∈ Finset.range B.length := by simp [B]
    have headValue : openerWeight (((pre ++ B) ++ tail).rotate (pre.length + 0)) = B.count true := by
      rw [Nat.add_zero, List.append_assoc, List.rotate_append_length_eq]
      have ht' : run (tail ++ pre) 0 = 0 := by rw [run_append, ht, hp]
      simpa [B, List.append_assoc, Nat.add_comm] using opener_mark_count D (tail ++ pre) hD ht'
    change ∑ i ∈ Finset.range B.length, openerWeight (((pre ++ B) ++ tail).rotate (pre.length + i)) = _
    rw [Finset.sum_eq_single 0, headValue]
    · intro i himem hinz
      have hi := Finset.mem_range.mp himem
      rw [rotate_inside pre B tail i hi.le]
      apply source_zero
      have hsplit : ((pre ++ B.take i) ++ (B.drop i ++ tail)) = ((pre ++ B) ++ tail) := by
        simpa only [List.append_assoc] using
          congrArg (fun xs => (pre ++ xs) ++ tail) (List.take_append_drop i B)
      have hrun := run_at_split (pre ++ B.take i) (B.drop i ++ tail)
        (show run ((pre ++ B.take i) ++ (B.drop i ++ tail)) 0 = 0 by rw [hsplit]; exact hfull)
      rw [hrun, run_append, hp]
      obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hinz
      have hk : k ≤ D.length := by simp [B] at hi; omega
      change 0 < run ((true :: (D ++ [false])).take (k + 1)) 0
      rw [List.take_succ_cons, List.take_append_of_le_length hk]
      exact (dyck_pos hD).2.1 k hk
    · intro hn
      exact False.elim (hn h0)

private theorem source_blocks (pre : List Bool) (blocks : List (List Bool))
    (hp : run pre 0 = 0) (hclosed : ∀ b ∈ blocks, closedBlock b) :
    ∑ i ∈ Finset.range blocks.flatten.length,
      openerWeight ((pre ++ blocks.flatten).rotate (pre.length + i)) = blocks.flatten.count true := by
  induction blocks generalizing pre with
  | nil => simp
  | cons b tail ih =>
    have hb := hclosed b (List.mem_cons_self ..)
    have ht : ∀ c ∈ tail, closedBlock c := fun c hc => hclosed c (List.mem_cons_of_mem _ hc)
    have hpb : run (pre ++ b) 0 = 0 := by rw [run_append, hp, closed_run hb]
    change ∑ i ∈ Finset.range (b ++ tail.flatten).length,
      openerWeight ((pre ++ (b ++ tail.flatten)).rotate (pre.length + i)) =
        (b ++ tail.flatten).count true
    rw [List.length_append, Finset.sum_range_add, List.count_append]
    congr 1
    · simpa only [List.append_assoc] using source_block pre b tail.flatten hp hb (closed_flatten tail ht)
    · simpa [List.append_assoc, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using ih (pre ++ b) hpb ht

theorem source_total (w : List Bool) (hnet : total w ≤ 0) : totalCuts w openerWeight = w.count true := by
  obtain ⟨k, hk, hzero⟩ := touches_zero w hnet
  let v := w.rotate k
  have hrotate : v = w.drop k ++ w.take k := List.rotate_eq_drop_append_take hk
  have ht : total (w.take k ++ w.drop k) ≤ 0 := by rwa [List.take_append_drop]
  have hcut := at_cut (w.take k) (w.drop k) ht
  rw [List.take_append_drop] at hcut
  have hv : run v 0 = 0 := by rw [hrotate, hcut, hzero]
  obtain ⟨blocks, he, hclosed⟩ := closed_decomposition v hv
  calc
    totalCuts w openerWeight = totalCuts v openerWeight := (totalCuts_rotate w _ k).symm
    _ = v.count true := by
      rw [he]
      simpa [totalCuts] using source_blocks [] blocks rfl hclosed
    _ = w.count true := (w.rotate_perm k).count_eq true

private def freeAtStart (w : List Bool) : Prop := w = [] ∨ ∃ v, w = false :: v

private theorem free_append_start {u v : List Bool} (hu : freeAtStart u) (hv : freeAtStart v) :
    freeAtStart (u ++ v) := by
  rcases hu with rfl | ⟨u, rfl⟩
  · exact hv
  · exact Or.inr ⟨u ++ v, rfl⟩

private theorem beforeFree_exhausts (D : List Bool) (h : ℕ) (hno : freeCount D h = 0) :
    beforeFree D h = D := by
  induction D generalizing h with
  | nil => rfl
  | cons b D ih =>
    have hnext : ¬ (b = false ∧ h = 0) := by
      rintro ⟨rfl, rfl⟩
      simp [freeCount] at hno
    have hrest : freeCount D (step h b) = 0 := by
      change (if !b && h == 0 then 1 else 0) + freeCount D (step h b) = 0 at hno
      omega
    simp [beforeFree, hnext, ih _ hrest]

private theorem gap_head (D ctx : List Bool) (hD : dyck D) (hctx : freeAtStart ctx)
    (hrun : run ctx 0 = 0) : gapWeight (false :: (D ++ ctx)) = (false :: D).count false := by
  have hcounts := total_counts D
  have he : 1 + D.count true = (false :: D).count false := by
    simp
    have h := hD.2
    omega
  rw [← he]
  rcases hctx with rfl | ⟨tail, rfl⟩
  · have hz : run (false :: D) 0 = 0 := hD.1
    simp [gapWeight, hz, beforeFree_exhausts D 0 (dyck_pos hD).2.2]
  · exact gap_mark_count D tail hD hrun

private theorem gap_block (pre D tail : List Bool)
    (hp : run pre 0 = 0) (ht : run tail 0 = 0) (hD : dyck D)
    (hpfree : freeAtStart pre) (htfree : freeAtStart tail) :
    ∑ i ∈ Finset.range (false :: D).length,
      gapWeight (((pre ++ (false :: D)) ++ tail).rotate (pre.length + i)) = (false :: D).count false := by
  let B := false :: D
  have hfull : run ((pre ++ B) ++ tail) 0 = 0 := by
    rw [run_append, run_append, hp, show run B 0 = run D 0 by rfl, hD.1, ht]
  have h0 : 0 ∈ Finset.range B.length := by simp [B]
  have headValue : gapWeight (((pre ++ B) ++ tail).rotate (pre.length + 0)) = B.count false := by
    rw [Nat.add_zero, List.append_assoc, List.rotate_append_length_eq]
    have hctx : run (tail ++ pre) 0 = 0 := by rw [run_append, ht, hp]
    simpa [B, List.append_assoc] using gap_head D (tail ++ pre) hD (free_append_start htfree hpfree) hctx
  change ∑ i ∈ Finset.range B.length, gapWeight (((pre ++ B) ++ tail).rotate (pre.length + i)) = _
  rw [Finset.sum_eq_single 0, headValue]
  · intro i himem hinz
    have hi := Finset.mem_range.mp himem
    rw [rotate_inside pre B tail i hi.le]
    have hsplit : ((pre ++ B.take i) ++ (B.drop i ++ tail)) = ((pre ++ B) ++ tail) := by
      simpa only [List.append_assoc] using
        congrArg (fun xs => (pre ++ xs) ++ tail) (List.take_append_drop i B)
    have hrun := run_at_split (pre ++ B.take i) (B.drop i ++ tail)
      (show run ((pre ++ B.take i) ++ (B.drop i ++ tail)) 0 = 0 by rw [hsplit]; exact hfull)
    rw [run_append pre (B.take i) 0, hp] at hrun
    obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hinz
    have hk : k < D.length := by simpa [B] using hi
    have hfree : freeCount (D.drop k) (run (D.take k) 0) = 0 := by
      have hsum : freeCount (D.take k) 0 + freeCount (D.drop k) (run (D.take k) 0) = 0 := by
        rw [← free_append, List.take_append_drop]
        exact (dyck_pos hD).2.2
      omega
    simp only [B, List.drop_succ_cons, List.take_succ_cons] at hrun ⊢
    rw [show run (false :: D.take k) 0 = run (D.take k) 0 by rfl] at hrun
    have hnonempty : D.drop k ≠ [] := by
      intro he
      have lh := congrArg List.length he
      simp at lh
      omega
    cases hdrop : D.drop k with
    | nil => exact False.elim (hnonempty hdrop)
    | cons b rest =>
      rw [hdrop] at hfree hrun
      cases b
      · have hn : run (D.take k) 0 ≠ 0 := by
          intro h
          simp [freeCount, h] at hfree
        have hnw : run (((false :: rest) ++ tail) ++ (pre ++ false :: D.take k)) 0 ≠ 0 :=
          fun h => hn (hrun.symm.trans h)
        have hnr : run (false :: (rest ++ (tail ++ (pre ++ false :: D.take k)))) 0 ≠ 0 := by
          simpa only [List.append_assoc, List.cons_append] using hnw
        simp only [List.append_assoc, List.cons_append, gapWeight, if_neg hnr]
      · rfl
  · intro hn
    exact False.elim (hn h0)

private def gapWord (gaps : List (List Bool)) : List Bool := (gaps.map (fun D => false :: D)).flatten

private theorem gapWord_closed (gaps : List (List Bool)) (hy : ∀ D ∈ gaps, dyck D) :
    run (gapWord gaps) 0 = 0 := by
  induction gaps with
  | nil => rfl
  | cons b tail ih =>
    change run ((false :: b) ++ gapWord tail) 0 = 0
    rw [run_append, show run (false :: b) 0 = run b 0 by rfl, (hy b (List.mem_cons_self ..)).1]
    exact ih fun D hd => hy D (List.mem_cons_of_mem _ hd)

private theorem gapWord_starts (gaps : List (List Bool)) : freeAtStart (gapWord gaps) := by
  cases gaps with
  | nil => exact Or.inl rfl
  | cons _ _ => exact Or.inr ⟨_, rfl⟩

private theorem target_blocks (pre : List Bool) (gaps : List (List Bool))
    (hp : run pre 0 = 0) (hpstart : freeAtStart pre) (hy : ∀ D ∈ gaps, dyck D) :
    ∑ i ∈ Finset.range (gapWord gaps).length,
      gapWeight ((pre ++ gapWord gaps).rotate (pre.length + i)) = (gapWord gaps).count false := by
  induction gaps generalizing pre with
  | nil => simp [gapWord]
  | cons D tail ih =>
    let B := false :: D
    have hD := hy D (List.mem_cons_self ..)
    have hy' : ∀ E ∈ tail, dyck E := fun E he => hy E (List.mem_cons_of_mem _ he)
    have hpb : run (pre ++ B) 0 = 0 := by
      rw [run_append, hp, show run B 0 = run D 0 by rfl, hD.1]
    have hpB : freeAtStart (pre ++ B) := free_append_start hpstart (Or.inr ⟨D, rfl⟩)
    change ∑ i ∈ Finset.range (B ++ gapWord tail).length,
      gapWeight ((pre ++ (B ++ gapWord tail)).rotate (pre.length + i)) = (B ++ gapWord tail).count false
    rw [List.length_append, Finset.sum_range_add, List.count_append]
    congr 1
    · simpa only [List.append_assoc] using
        gap_block pre D (gapWord tail) hp (gapWord_closed tail hy') hD hpstart (gapWord_starts tail)
    · simpa [List.append_assoc, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using
        ih (pre ++ B) hpb hpB hy'

theorem target_total (w : List Bool) (hnet : total w < 0) : totalCuts w gapWeight = w.count false := by
  let h := run w 0
  have hf : run w h = h := from_zero_fixed w hnet.le
  have hc := conservation w h
  rw [hf] at hc
  have hfree : 0 < freeCount w h := by omega
  obtain ⟨pre, tail, he, hz, _⟩ := first_free w h hfree
  let v := w.rotate pre.length
  have hvfirst : v = false :: tail ++ pre := by
    change w.rotate pre.length = (false :: tail) ++ pre
    rw [he, List.rotate_append_length_eq]
  have hv : run v 0 = 0 := by
    have ht : total (pre ++ false :: tail) ≤ 0 := he ▸ hnet.le
    rw [hvfirst, at_cut pre (false :: tail) ht, ← he]
    exact hz
  obtain ⟨gaps, gshape, hy⟩ := gap_decomposition (tail ++ pre) (show run (tail ++ pre) 0 = 0 by rw [hvfirst] at hv; exact hv)
  have hvshape : v = gapWord gaps := hvfirst.trans gshape
  calc
    totalCuts w gapWeight = totalCuts v gapWeight := (totalCuts_rotate w _ pre.length).symm
    _ = v.count false := by
      rw [hvshape]
      simpa [totalCuts] using target_blocks [] gaps rfl (Or.inl rfl) hy
    _ = w.count false := (w.rotate_perm pre.length).count_eq false

end CyclicWeightSums

namespace CyclicBinaryWords

open CyclicStack BinaryRotationWeights CyclicWeightSums
open scoped BigOperators

private abbrev Word (n : ℕ) := Fin n → Bool

private def size {n : ℕ} (w : Word n) : ℕ := (List.ofFn w).count true

private def cut {n : ℕ} (w : Word n) (i : Fin n) : List Bool := (List.ofFn w).rotate i.val

theorem count_complement (w : List Bool) : w.count true + w.count false = w.length := by
  induction w with
  | nil => decide
  | cons b w ih => cases b <;> simp <;> omega

theorem total_nonpositive {n k : ℕ} {w : Word n} (hk : 2*k ≤ n) (hw : size w = k) :
    total (List.ofFn w) ≤ 0 := by
  have hc := count_complement (List.ofFn w)
  rw [List.length_ofFn] at hc
  unfold size at hw
  rw [total_counts]
  omega

theorem list_update {n : ℕ} (w : Word n) (j : Fin n) (b : Bool) :
    List.ofFn (Function.update w j b) = (List.ofFn w).set j.val b := by
  apply List.ext_getElem (by simp)
  intro i hi hI
  rw [List.getElem_ofFn, List.getElem_set, List.getElem_ofFn]
  by_cases he : i = j.val
  · subst i
    simp
  · have hn : (⟨i, by simpa using hi⟩ : Fin n) ≠ j := fun h => he (congrArg Fin.val h)
    have hn' : j.val ≠ i := Ne.symm he
    rw [if_neg hn', Function.update_of_ne hn]

theorem cut_update {n : ℕ} (w : Word n) (j : Fin n) (b : Bool) :
    ∃ tail, cut w j = w j :: tail ∧ cut (Function.update w j b) j = b :: tail := by
  let l := List.ofFn w
  let suffix := l.drop (j.val + 1)
  let tail := suffix ++ l.take j.val
  have hj : j.val < l.length := by simp [l]
  have hlen : (l.take j.val).length = j.val := List.length_take_of_le hj.le
  have hdrop : l.drop j.val = w j :: suffix := by
    rw [List.drop_eq_getElem_cons hj]
    simp [l, suffix]
  have hsplit : l = l.take j.val ++ w j :: suffix := by
    rw [← hdrop, List.take_append_drop]
  refine ⟨tail, ?_, ?_⟩
  · change l.rotate j.val = w j :: tail
    conv_lhs => rw [hsplit]
    simpa only [hlen, tail, List.cons_append] using List.rotate_append_length_eq (l.take j.val) (w j :: suffix)
  · unfold cut
    rw [list_update]
    change (l.set j.val b).rotate j.val = b :: tail
    rw [List.set_eq_take_cons_drop b hj]
    simpa only [hlen, tail, suffix, List.cons_append] using
      List.rotate_append_length_eq (l.take j.val) (b :: suffix)

theorem update_true_to_false {n : ℕ} {w : Word n} {j : Fin n} (hj : w j = true) :
    size (Function.update w j false) = size w - 1 := by
  have hi : j.val < (List.ofFn w).length := by simp
  simp [size, list_update, List.count_set hi, List.getElem_ofFn, hj]

theorem update_false_to_true {n : ℕ} {w : Word n} {j : Fin n} (hj : w j = false) :
    size (Function.update w j true) = size w + 1 := by
  have hi : j.val < (List.ofFn w).length := by simp
  simp [size, list_update, List.count_set hi, List.getElem_ofFn, hj]

theorem cut_total {n : ℕ} (w : Word n) (j : Fin n) : total (cut w j) = total (List.ofFn w) := by
  simp only [total_counts, cut]
  have hp := (List.ofFn w).rotate_perm j.val
  rw [hp.count_eq true, hp.count_eq false]

theorem opener_zero_of_false {n : ℕ} (w : Word n) (j : Fin n) (hj : w j = false) :
    openerWeight (cut w j) = 0 := by
  obtain ⟨tail, he, _⟩ := cut_update w j false
  simp [he, hj, openerWeight]

theorem gap_zero_of_true {n : ℕ} (w : Word n) (j : Fin n) (hj : w j = true) :
    gapWeight (cut w j) = 0 := by
  obtain ⟨tail, he, _⟩ := cut_update w j true
  simp [he, hj, gapWeight]

theorem change_weight {n : ℕ} {w : Word n} {j : Fin n} (hj : w j = true)
    (hnet : total (List.ofFn w) ≤ 0) :
    openerWeight (cut w j) = gapWeight (cut (Function.update w j false) j) := by
  obtain ⟨tail, he, hf⟩ := cut_update w j false
  rw [hj] at he
  have ht : total (true :: tail) ≤ 0 := by rwa [← he, cut_total]
  rw [he, hf, same_cut_weight tail ht]

theorem sum_openers {n : ℕ} {w : Word n} (hnet : total (List.ofFn w) ≤ 0) :
    ∑ j, openerWeight (cut w j) = size w := by
  have he := source_total (List.ofFn w) hnet
  simpa only [cut, Fin.sum_univ_eq_sum_range (fun j => openerWeight ((List.ofFn w).rotate j)),
    size, totalCuts, List.length_ofFn] using he

theorem sum_gaps {n : ℕ} {w : Word n} (hnet : total (List.ofFn w) < 0) :
    ∑ j, gapWeight (cut w j) = n - size w := by
  have he := target_total (List.ofFn w) hnet
  have hz : (List.ofFn w).count false = n - size w := by
    have h := count_complement (List.ofFn w)
    rw [List.length_ofFn] at h
    unfold size
    omega
  simpa only [cut, Fin.sum_univ_eq_sum_range (fun j => gapWeight ((List.ofFn w).rotate j)),
    totalCuts, List.length_ofFn, hz] using he

theorem safe_opening {n : ℕ} {w : Word n} {j : Fin n} (hnet : total (List.ofFn w) ≤ 0)
    (hweight : 0 < openerWeight (cut w j)) : run ((List.ofFn w).take j.val) 0 = 0 := by
  have hz : run (cut w j) 0 = 0 := by
    obtain ⟨tail, he, _⟩ := cut_update w j false
    rw [he] at hweight ⊢
    cases hw : w j
    · simp [hw, openerWeight] at hweight
    · by_contra h
      simp [openerWeight, hw, h] at hweight
  have hj : j.val ≤ (List.ofFn w).length := by simp [j.isLt.le]
  rw [cut, List.rotate_eq_drop_append_take hj] at hz
  apply safe_cut _ _ _ hz
  rwa [List.take_append_drop]

end CyclicBinaryWords

namespace CircularBinaryCoupling

open CyclicStack CyclicBinaryWords BinaryRotationWeights
open scoped BigOperators

private def legal {n : ℕ} (k : ℕ) (j : Fin n) (u v : Word n) : Prop :=
  size u = k ∧ u j = true ∧ v = Function.update u j false

theorem legal_iff {n k : ℕ} (hk : 1 ≤ k) (j : Fin n) (u v : Word n) :
    legal k j u v ↔ size v = k - 1 ∧ v j = false ∧ u = Function.update v j true := by
  constructor
  · rintro ⟨hcount, hj, rfl⟩
    refine ⟨by rw [update_true_to_false hj, hcount], by simp, ?_⟩
    funext i
    by_cases h : i = j <;> simp [Function.update_of_ne, h, hj]
  · rintro ⟨hcount, hj, rfl⟩
    refine ⟨by rw [update_false_to_true hj, hcount]; omega, by simp, ?_⟩
    funext i
    by_cases h : i = j <;> simp [Function.update_of_ne, h, hj]

private noncomputable def tickets {n : ℕ} (k : ℕ) (u v : Word n) : ℕ := by
  classical
  exact ∑ j, if legal k j u v then openerWeight (cut u j) else 0

theorem row_tickets {n k : ℕ} (hk : 2*k ≤ n) (u : Word n) :
    ∑ v : Word n, tickets k u v = if size u = k then k else 0 := by
  classical
  unfold tickets
  rw [Finset.sum_comm]
  by_cases hu : size u = k
  · rw [if_pos hu]
    calc
      _ = ∑ j, openerWeight (cut u j) := by
        apply Finset.sum_congr rfl
        intro j _
        cases hj : u j
        · simp [legal, hj, opener_zero_of_false u j hj]
        · simp [legal, hu, hj, Finset.sum_ite_eq']
      _ = k := (sum_openers (total_nonpositive hk hu)).trans hu
  · simp [legal, hu]

theorem column_tickets {n k : ℕ} (hk : 1 ≤ k) (hkn : 2*k ≤ n) (v : Word n) :
    ∑ u : Word n, tickets k u v = if size v = k-1 then n-k+1 else 0 := by
  classical
  unfold tickets
  rw [Finset.sum_comm]
  by_cases hv : size v = k-1
  · rw [if_pos hv]
    have hnegative : total (List.ofFn v) < 0 := by
      have hc := count_complement (List.ofFn v)
      rw [List.length_ofFn] at hc
      unfold size at hv
      rw [total_counts]
      omega
    calc
      _ = ∑ j, gapWeight (cut v j) := by
        apply Finset.sum_congr rfl
        intro j _
        cases hj : v j
        · let u := Function.update v j true
          have he : legal k j u v := (legal_iff hk j u v).mpr ⟨hv, hj, rfl⟩
          calc
            _ = openerWeight (cut u j) := by simp [legal_iff hk, hv, hj, u, Finset.sum_ite_eq']
            _ = gapWeight (cut v j) := by
              rw [he.2.2]
              exact change_weight he.2.1 (total_nonpositive hkn he.1)
        · simp [legal_iff hk, hj, gap_zero_of_true v j hj]
      _ = n - size v := sum_gaps hnegative
      _ = n - k + 1 := by omega
  · simp [legal_iff hk, hv]

theorem positive_edge {n k : ℕ} {u v : Word n} (hkn : 2*k ≤ n) (h : 0 < tickets k u v) :
    ∃ j : Fin n, u j = true ∧ v = Function.update u j false ∧
      run ((List.ofFn u).take j.val) 0 = 0 := by
  classical
  have hsome : ∃ j : Fin n, 0 < if legal k j u v then openerWeight (cut u j) else 0 := by
    by_contra! hn
    have hz : tickets k u v = 0 := Finset.sum_eq_zero (fun j _ => Nat.eq_zero_of_le_zero (hn j))
    omega
  obtain ⟨j, hj⟩ := hsome
  by_cases he : legal k j u v
  · rw [if_pos he] at hj
    exact ⟨j, he.2.1, he.2.2, safe_opening (total_nonpositive hkn he.1) hj⟩
  · simp [he] at hj

end CircularBinaryCoupling

namespace BinaryIntervalCoupling

open CyclicStack CyclicBinaryWords CircularBinaryCoupling
open scoped BigOperators

theorem count_word {n : ℕ} (w : Word n) (b : Bool) :
    (List.ofFn w).count b = (Finset.univ.filter fun i => w i = b).card := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.ofFn_succ, List.count_cons, Finset.card_filter, Fin.sum_univ_succ]
    have ht := ih (fun i => w i.succ)
    rw [Finset.card_filter] at ht
    rw [ht]
    by_cases he : w 0 = b <;> simp [he, Nat.add_comm]

private theorem interval_count {n : ℕ} (w : Word n) (start stop : ℕ) (b : Bool)
    (hstart : start ≤ stop) (hstop : stop ≤ n) :
    (((List.ofFn w).take stop).drop start).count b =
      (Finset.univ.filter fun i : Fin n => start ≤ i.val ∧ i.val < stop ∧ w i = b).card := by
  let embed (i : Fin (stop-start)) : Fin n := ⟨start+i.val, by have := i.isLt; omega⟩
  let restricted : Word (stop-start) := fun i => w (embed i)
  have htake : ((List.ofFn w).take stop).length = stop := by simp [Nat.min_eq_left hstop]
  have he : ((List.ofFn w).take stop).drop start = List.ofFn restricted := by
    apply List.ext_getElem (by simp [htake])
    intro i hi hi'
    rw [List.getElem_drop, List.getElem_take, List.getElem_ofFn, List.getElem_ofFn]
  rw [he, count_word]
  apply Finset.card_bij (fun i _ => embed i)
  · intro i hi
    have hc := (Finset.mem_filter.mp hi).2
    have hib := i.isLt
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp [embed]; omega,
      by dsimp [embed]; omega, hc⟩
  · intro i _ j _ h
    apply Fin.ext
    have hembed := congrArg Fin.val h
    dsimp [embed] at hembed
    omega
  · intro i hi
    obtain ⟨_, hlo, hhi, hb⟩ := Finset.mem_filter.mp hi
    let j : Fin (stop-start) := ⟨i.val-start, by omega⟩
    have hj : embed j = i := Fin.ext (by dsimp [embed, j]; omega)
    exact ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by change w (embed j) = b; rwa [hj]⟩, hj⟩

private def asNat {n : ℕ} (w : Word n) (i : Fin n) : ℕ := if w i then 1 else 0

private theorem symbols_count {n : ℕ} (w : Word n) (start stop : ℕ) (b : Bool)
    (hstart : start ≤ stop) (hstop : stop ≤ n) :
    (SafeBinaryFlip.symbols (asNat w) start stop (if b then 1 else 0)).card =
      (((List.ofFn w).take stop).drop start).count b := by
  rw [interval_count w start stop b hstart hstop]
  congr 1
  ext i
  simp only [SafeBinaryFlip.symbols, Finset.mem_filter, Finset.mem_univ, true_and]
  cases b <;> cases h : w i <;> simp [asNat, h]

theorem safe_interval {n : ℕ} {w : Word n} {j : Fin n} (hj : w j = true)
    (hz : run ((List.ofFn w).take j.val) 0 = 0) :
    CoverTransport.intervalLISLE (asNat w) (asNat (Function.update w j false)) := by
  have hd : asNat (Function.update w j false) = Function.update (asNat w) j 0 := by
    funext i
    by_cases hi : i = j <;> simp [asNat, hi, Function.update_of_ne]
  rw [hd]
  apply SafeBinaryFlip.preserves (asNat w) j
  · intro i
    cases h : w i <;> simp [asNat, h]
  · simp [asNat, hj]
  · intro start hs
    have ht := zero_implies_suffix ((List.ofFn w).take j.val) 0 hz start
    rw [total_counts] at ht
    have ha := symbols_count w start j.val true hs j.isLt.le
    have hb := symbols_count w start j.val false hs j.isLt.le
    simp only [if_true, if_false, Bool.false_eq_true] at ha hb
    omega

end BinaryIntervalCoupling

namespace PackedCoverTransport

private theorem cutoff {m : ℕ} (position : Fin m → ℕ) (hmono : Monotone position) (threshold : ℕ) :
    ∃ k : ℕ, ∀ j : Fin m, position j < threshold ↔ j.val < k := by
  let beyond := Finset.univ.filter fun j : Fin m => threshold ≤ position j
  by_cases h : beyond.Nonempty
  · let first := beyond.min' h
    have hf : threshold ≤ position first := (Finset.mem_filter.mp (beyond.min'_mem h)).2
    refine ⟨first.val, fun j => ⟨?_, ?_⟩⟩
    · intro hj
      by_contra! hle
      exact (not_lt_of_ge (hf.trans (hmono (show first ≤ j from hle)))) hj
    · intro hj
      by_contra! hle
      have hm : j ∈ beyond := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hle⟩
      exact (not_le_of_gt (show j < first from hj)) (beyond.min'_le j hm)
  · refine ⟨m, fun j => ⟨fun _ => j.isLt, fun _ => ?_⟩⟩
    by_contra! hle
    exact h ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hle⟩⟩

set_option maxHeartbeats 1000000 in
theorem ambient {n m : ℕ} {old new : Fin n → ℕ} (low : Finset (Fin n))
    (slots : Fin m ≃o ↥low) (hold : ∀ i, old i < 2 ↔ i ∈ low)
    (hcompare : CoverTransport.intervalLISLE (fun j => old (slots j).val) (fun j => new (slots j).val)) :
    CoverTransport.intervalLISLE old new := by
  let embed : Fin m ↪ Fin n := ⟨fun j => (slots j).val, fun _ _ h => slots.injective (Subtype.ext h)⟩
  have order (j k : Fin m) : embed j ≤ embed k ↔ j ≤ k := slots.le_iff_le
  have hpos : Monotone (fun j => (embed j).val) := fun j k hjk => (order j k).mpr hjk
  intro lower upper S hS hmono
  let packed := Finset.univ.filter fun j => embed j ∈ S
  have hmapped : packed.map embed = S := by
    ext i
    constructor
    · intro hi
      obtain ⟨j, hj, rfl⟩ := Finset.mem_map.mp hi
      exact (Finset.mem_filter.mp hj).2
    · intro hi
      let j : Fin m := slots.symm ⟨i, (hold i).mp (hS i hi).2.2⟩
      have he : embed j = i := congrArg Subtype.val (slots.apply_symm_apply _)
      exact Finset.mem_map.mpr ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rwa [he]⟩, he⟩
  obtain ⟨a, ha⟩ := cutoff (fun j => (embed j).val) hpos lower
  obtain ⟨b, hb⟩ := cutoff (fun j => (embed j).val) hpos upper
  have memPacked {j : Fin m} (hj : j ∈ packed) : embed j ∈ S := (Finset.mem_filter.mp hj).2
  have packedBounds : ∀ j ∈ packed, a ≤ j.val ∧ j.val < b ∧ old (slots j).val < 2 := by
    intro j hj
    obtain ⟨hlo, hhi, hbit⟩ := hS (embed j) (memPacked hj)
    exact ⟨Nat.le_of_not_lt (fun h => (not_lt_of_ge hlo) ((ha j).mpr h)), (hb j).mp hhi, hbit⟩
  have packedMono : MonotoneOn (fun j => old (slots j).val) ↑packed := by
    intro j hj k hk hjk
    exact hmono (Finset.mem_coe.mpr (memPacked (Finset.mem_coe.mp hj)))
      (Finset.mem_coe.mpr (memPacked (Finset.mem_coe.mp hk))) ((order j k).mpr hjk)
  obtain ⟨T, hT, hTmono, hcard⟩ := hcompare a b packed packedBounds packedMono
  refine ⟨T.map embed, ?_, ?_, ?_⟩
  · intro i hi
    obtain ⟨j, hj, rfl⟩ := Finset.mem_map.mp hi
    obtain ⟨hlo, hhi, hbit⟩ := hT j hj
    exact ⟨Nat.le_of_not_lt (fun h => (not_lt_of_ge hlo) ((ha j).mp h)), (hb j).mpr hhi, hbit⟩
  · intro i hi k hk hik
    obtain ⟨u, hu, rfl⟩ := Finset.mem_map.mp (Finset.mem_coe.mp hi)
    obtain ⟨v, hv, rfl⟩ := Finset.mem_map.mp (Finset.mem_coe.mp hk)
    exact hTmono (Finset.mem_coe.mpr hu) (Finset.mem_coe.mpr hv) ((order u v).mp hik)
  · have hlen : S.card = packed.card := by rw [← hmapped, Finset.card_map]
    rw [hlen, Finset.card_map]
    exact hcard

theorem improves {n m r : ℕ} {old new : Fin n → ℕ} (low : Finset (Fin n))
    (slots : Fin m ≃o ↥low) (hold : ∀ i, old i < 2 ↔ i ∈ low) (hnew : ∀ i, new i < 2 ↔ i ∈ low)
    (hsame : ∀ i, 2 ≤ old i → new i = old i)
    (hcompare : CoverTransport.intervalLISLE (fun j => old (slots j).val) (fun j => new (slots j).val))
    (mark : Fin n → Option (Fin r)) (hmark : CoverTransport.isCover old mark) :
    ∃ mark' : Fin n → Option (Fin r), CoverTransport.isCover new mark' ∧
      (CoverTransport.selected mark).card ≤ (CoverTransport.selected mark').card :=
  CoverTransport.lift old new hsame (fun i => (hold i).trans (hnew i).symm)
    (ambient low slots hold hcompare) mark hmark

end PackedCoverTransport

namespace FixedLetterSlots

open CyclicBinaryWords (Word)

private abbrev AlphabetWord (n : ℕ) := Fin n → Fin n
private abbrev Pattern (n : ℕ) := Fin n → Option (Fin n)

private def pattern {n : ℕ} (w : AlphabetWord n) : Pattern n := fun i =>
  if (w i).val < 2 then none else some (w i)

private def valid {n : ℕ} (p : Pattern n) : Prop := ∀ i a, p i = some a → 2 ≤ a.val

private def vacancies {n : ℕ} (p : Pattern n) : Finset (Fin n) := Finset.univ.filter fun i => p i = none

private def slots {n : ℕ} (p : Pattern n) : Fin (vacancies p).card ≃o ↥(vacancies p) :=
  (vacancies p).orderIsoOfFin rfl

private def bitValue {n : ℕ} (hn : 2 ≤ n) (b : Bool) : Fin n :=
  ⟨if b then 1 else 0, by cases b <;> simp <;> omega⟩

private def pack {n : ℕ} (p : Pattern n) (w : AlphabetWord n) : Word (vacancies p).card := fun j =>
  decide ((w (slots p j).val).val = 1)

private def fill {n : ℕ} (hn : 2 ≤ n) (p : Pattern n) (w : Word (vacancies p).card) : AlphabetWord n := fun i =>
  if hi : i ∈ vacancies p then bitValue hn (w ((slots p).symm ⟨i, hi⟩))
  else (p i).getD (bitValue hn false)

theorem mem_vacancies {n : ℕ} (p : Pattern n) (i : Fin n) : i ∈ vacancies p ↔ p i = none := by
  simp [vacancies]

theorem slot_value {n : ℕ} (hn : 2 ≤ n) (p : Pattern n) (w : Word (vacancies p).card)
    (j : Fin (vacancies p).card) :
    fill hn p w (slots p j).val = bitValue hn (w j) := by
  dsimp only [fill]
  rw [dif_pos (slots p j).prop]
  exact congrArg (fun i => bitValue hn (w i)) ((slots p).symm_apply_apply j)

theorem pattern_fill {n : ℕ} (hn : 2 ≤ n) (p : Pattern n) (hp : valid p) (w : Word (vacancies p).card) :
    pattern (fill hn p w) = p := by
  funext i
  by_cases hi : i ∈ vacancies p
  · have hz : p i = none := (mem_vacancies p i).mp hi
    unfold pattern fill
    rw [dif_pos hi, hz]
    cases w ((slots p).symm ⟨i, hi⟩) <;> simp [bitValue]
  · cases he : p i with
    | none => exact False.elim (hi ((mem_vacancies p i).mpr he))
    | some a =>
      have ha := hp i a he
      simp [pattern, fill, hi, he, not_lt_of_ge ha]

theorem pack_fill {n : ℕ} (hn : 2 ≤ n) (p : Pattern n) (w : Word (vacancies p).card) :
    pack p (fill hn p w) = w := by
  funext j
  unfold pack
  rw [slot_value]
  cases w j <;> rfl

theorem low_iff {n : ℕ} {p : Pattern n} {w : AlphabetWord n} (hp : pattern w = p) (i : Fin n) :
    (w i).val < 2 ↔ i ∈ vacancies p := by
  have hi := congrFun hp i
  rw [mem_vacancies, ← hi]
  unfold pattern
  split <;> simp_all

theorem same_high {n : ℕ} {p : Pattern n} {u v : AlphabetWord n}
    (hu : pattern u = p) (hv : pattern v = p) (i : Fin n) (hhigh : 2 ≤ (u i).val) : v i = u i := by
  have hvhi : 2 ≤ (v i).val := by
    by_contra! hl
    exact (not_lt_of_ge hhigh) ((low_iff hu i).mpr ((low_iff hv i).mp hl))
  have he := congrFun (hv.trans hu.symm) i
  simpa [pattern, not_lt_of_ge hhigh, not_lt_of_ge hvhi] using he

theorem fill_pack {n : ℕ} (hn : 2 ≤ n) {p : Pattern n} {w : AlphabetWord n} (hp : pattern w = p) :
    fill hn p (pack p w) = w := by
  funext i
  by_cases hi : i ∈ vacancies p
  · have hh := (low_iff hp i).mpr hi
    dsimp only [fill, pack]
    rw [dif_pos hi]
    have he : (slots p ((slots p).symm ⟨i, hi⟩)).val = i :=
      congrArg Subtype.val ((slots p).apply_symm_apply ⟨i, hi⟩)
    rw [he]
    apply Fin.ext
    by_cases hi : (w i).val = 1
    · simp [bitValue, hi]
    · have hz : (w i).val = 0 := by omega
      simp [bitValue, hz]
  · have he : 2 ≤ (w i).val := Nat.le_of_not_lt (fun h => hi ((low_iff hp i).mp h))
    have hpat : p i = some (w i) := by simpa [pattern, not_lt_of_ge he] using (congrFun hp i).symm
    simp [fill, hi, hpat]

theorem improves_filled {n r : ℕ} (hn : 2 ≤ n) {p : Pattern n} (hp : valid p)
    {u v : Word (vacancies p).card}
    (hcompare : CoverTransport.intervalLISLE (BinaryIntervalCoupling.asNat u) (BinaryIntervalCoupling.asNat v))
    (mark : Fin n → Option (Fin r))
    (hm : CoverTransport.isCover (fun i => (fill hn p u i).val) mark) :
    ∃ mark' : Fin n → Option (Fin r),
      CoverTransport.isCover (fun i => (fill hn p v i).val) mark' ∧
        (CoverTransport.selected mark).card ≤ (CoverTransport.selected mark').card := by
  have hu := pattern_fill hn p hp u
  have hv := pattern_fill hn p hp v
  apply PackedCoverTransport.improves (vacancies p) (slots p) (low_iff hu) (low_iff hv)
    (fun i hi => congrArg Fin.val (same_high hu hv i hi)) _ mark hm
  have packed_value (w : Word (vacancies p).card) :
      (fun j => (fill hn p w (slots p j).val).val) = BinaryIntervalCoupling.asNat w := by
    funext j
    rw [slot_value]
    rfl
  rwa [packed_value u, packed_value v]

end FixedLetterSlots

namespace SlotOccurrences

open FixedLetterSlots
open CyclicBinaryWords (Word size count_complement)

private def occurrences {n : ℕ} (w : AlphabetWord n) (a : Fin n) : ℕ :=
  (Finset.univ.filter fun i => w i = a).card

private def assigned {n : ℕ} (p : Pattern n) (a : Fin n) : ℕ :=
  (Finset.univ.filter fun i => p i = some a).card

theorem low_val {n : ℕ} (hn : 2 ≤ n) (b : Bool) : (bitValue hn b).val < 2 := by
  cases b <;> simp [bitValue]

theorem bit_injective {n : ℕ} (hn : 2 ≤ n) : Function.Injective (bitValue hn) := by
  intro a b h
  have he := congrArg Fin.val h
  cases a <;> cases b <;> simp [bitValue] at *

theorem count_low {n : ℕ} (hn : 2 ≤ n) {p : Pattern n} (hp : valid p)
    (w : Word (vacancies p).card) (b : Bool) :
    (List.ofFn w).count b = occurrences (fill hn p w) (bitValue hn b) := by
  rw [BinaryIntervalCoupling.count_word, occurrences]
  apply Finset.card_bij (fun j _ => (slots p j).val)
  · intro j hj
    have he := (Finset.mem_filter.mp hj).2
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [slot_value, he]⟩
  · intro j _ k _ h
    exact (slots p).injective (Subtype.ext h)
  · intro i hi
    have he := (Finset.mem_filter.mp hi).2
    have hl : (fill hn p w i).val < 2 := he ▸ low_val hn b
    have hi' := (low_iff (pattern_fill hn p hp w) i).mp hl
    let j := (slots p).symm ⟨i, hi'⟩
    have hj : (slots p j).val = i := congrArg Subtype.val ((slots p).apply_symm_apply _)
    have hbit : w j = b := bit_injective hn (by rw [← slot_value, hj, he])
    exact ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hbit⟩, hj⟩

theorem count_high {n : ℕ} {w : AlphabetWord n} {p : Pattern n}
    (h : pattern w = p) {a : Fin n} (ha : 2 ≤ a.val) : occurrences w a = assigned p a := by
  unfold occurrences assigned
  congr 1
  ext i
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  have he := congrFun h i
  rw [← he]
  change w i = a ↔ (if (w i).val < 2 then none else some (w i)) = some a
  by_cases hi : (w i).val < 2
  · have hne : w i ≠ a := fun hn => (not_lt_of_ge ha) (hn ▸ hi)
    simp [hi, hne]
  · simp [hi]

theorem count_vacancies {n : ℕ} (hn : 2 ≤ n) {p : Pattern n} (hp : valid p)
    (w : Word (vacancies p).card) :
    occurrences (fill hn p w) (bitValue hn false) + occurrences (fill hn p w) (bitValue hn true) =
      (vacancies p).card := by
  rw [← count_low hn hp w false, ← count_low hn hp w true, Nat.add_comm, count_complement, List.length_ofFn]

theorem valid_pattern {n : ℕ} (w : AlphabetWord n) : valid (pattern w) := by
  intro i a h
  unfold pattern at h
  split at h
  · contradiction
  · rename_i hhigh
    injection h with he
    exact Nat.le_of_not_lt (he ▸ hhigh)

end SlotOccurrences

namespace PatternStrata

open FixedLetterSlots SlotOccurrences
open CyclicBinaryWords (Word size)

private abbrev Contents {n : ℕ} (q : Fin n → ℕ) :=
  {w : AlphabetWord n // ∀ a, occurrences w a = q a}

private abbrev PatternLayer {n : ℕ} (m : ℕ) (x : Fin n → ℕ) :=
  {p : Pattern n // valid p ∧ (vacancies p).card = m ∧ ∀ a, 2 ≤ a.val → assigned p a = x a}

private abbrev Bits (m k : ℕ) := {w : Word m // size w = k}

private def contentPattern {n m : ℕ} {x q : Fin n → ℕ} (hn : 2 ≤ n)
    (hsize : q (bitValue hn false) + q (bitValue hn true) = m)
    (hhigh : ∀ a, 2 ≤ a.val → q a = x a) (w : Contents q) : PatternLayer m x := by
  let p := pattern w.val
  have hp : valid p := valid_pattern w.val
  have hf : fill hn p (pack p w.val) = w.val := fill_pack hn rfl
  refine ⟨p, hp, ?_, ?_⟩
  · have hc := count_vacancies hn hp (pack p w.val)
    rw [hf, w.prop (bitValue hn false), w.prop (bitValue hn true), hsize] at hc
    exact hc.symm
  · intro a ha
    rw [← count_high (show pattern w.val = p from rfl) ha, w.prop a, hhigh a ha]

private theorem filled_content {n m : ℕ} {x q : Fin n → ℕ} (hn : 2 ≤ n)
    (hsize : q (bitValue hn false) + q (bitValue hn true) = m)
    (hhigh : ∀ a, 2 ≤ a.val → q a = x a) (p : PatternLayer m x)
    (w : Bits (vacancies p.val).card (q (bitValue hn true))) :
    ∀ a, occurrences (fill hn p.val w.val) a = q a := by
  obtain ⟨hp, hcard, hassigned⟩ := p.prop
  intro a
  by_cases ha : 2 ≤ a.val
  · rw [count_high (pattern_fill hn p.val hp w.val) ha, hassigned a ha, hhigh a ha]
  · have he : a = bitValue hn false ∨ a = bitValue hn true := by
      have h : a.val = 0 ∨ a.val = 1 := by omega
      exact h.imp Fin.ext Fin.ext
    have hone := (count_low hn hp w.val true).symm.trans w.prop
    rcases he with rfl | rfl
    · have hsum := count_vacancies hn hp w.val
      rw [hone] at hsum
      omega
    · exact hone

private def fiberBits {n m : ℕ} {x q : Fin n → ℕ} (hn : 2 ≤ n)
    (hsize : q (bitValue hn false) + q (bitValue hn true) = m)
    (hhigh : ∀ a, 2 ≤ a.val → q a = x a) (p : PatternLayer m x) :
    {w : Contents q // contentPattern hn hsize hhigh w = p} ≃
      Bits (vacancies p.val).card (q (bitValue hn true)) where
  toFun w := by
    have he : pattern w.val.val = p.val := congrArg Subtype.val w.prop
    refine ⟨pack p.val w.val.val, ?_⟩
    change (List.ofFn (pack p.val w.val.val)).count true = _
    rw [count_low hn p.prop.1, fill_pack hn he, w.val.prop]
  invFun w := by
    refine ⟨⟨fill hn p.val w.val, filled_content hn hsize hhigh p w⟩, ?_⟩
    exact Subtype.ext (pattern_fill hn p.val p.prop.1 w.val)
  left_inv w := by
    apply Subtype.ext
    apply Subtype.ext
    exact fill_pack hn (congrArg Subtype.val w.prop)
  right_inv w := Subtype.ext (pack_fill hn p.val w.val)

private def equiv {n m : ℕ} {x q : Fin n → ℕ} (hn : 2 ≤ n)
    (hsize : q (bitValue hn false) + q (bitValue hn true) = m)
    (hhigh : ∀ a, 2 ≤ a.val → q a = x a) : Contents q ≃
    Σ p : PatternLayer m x, Bits (vacancies p.val).card (q (bitValue hn true)) :=
  (Equiv.sigmaFiberEquiv (contentPattern hn hsize hhigh)).symm.trans
    (Equiv.sigmaCongrRight (fiberBits hn hsize hhigh))

theorem equiv_symm_apply {n m : ℕ} {x q : Fin n → ℕ} (hn : 2 ≤ n)
    (hsize : q (bitValue hn false) + q (bitValue hn true) = m)
    (hhigh : ∀ a, 2 ≤ a.val → q a = x a) (p : PatternLayer m x)
    (w : Bits (vacancies p.val).card (q (bitValue hn true))) :
    ((equiv hn hsize hhigh).symm ⟨p, w⟩).val = fill hn p.val w.val := rfl

end PatternStrata

namespace PatternBlockWeights

open scoped BigOperators

private noncomputable def block {P : Type} {A B : P → Type} (M : ∀ p, A p → B p → ℕ)
    (u : Sigma A) (v : Sigma B) : ℕ := by
  classical
  exact if h : v.1 = u.1 then M u.1 u.2 (cast (congrArg B h) v.2) else 0

theorem row {P : Type} {A B : P → Type} [Fintype P] [∀ p, Fintype (B p)]
    (M : ∀ p, A p → B p → ℕ) (m : ℕ) (hrow : ∀ p a, ∑ b, M p a b = m)
    (u : Sigma A) : ∑ v : Sigma B, block M u v = m := by
  classical
  obtain ⟨p, a⟩ := u
  rw [Fintype.sum_sigma, Finset.sum_eq_single p]
  · simpa [block] using hrow p a
  · intro q _ hq
    simp [block, hq]
  · simp

theorem col {P : Type} {A B : P → Type} [Fintype P] [∀ p, Fintype (A p)]
    (M : ∀ p, A p → B p → ℕ) (m : ℕ) (hcol : ∀ p b, ∑ a, M p a b = m)
    (v : Sigma B) : ∑ u : Sigma A, block M u v = m := by
  classical
  obtain ⟨p, b⟩ := v
  rw [Fintype.sum_sigma, Finset.sum_eq_single p]
  · simpa [block] using hcol p b
  · intro q _ hq
    have hpq : p ≠ q := Ne.symm hq
    simp [block, hpq]
  · simp

theorem positive {P : Type} {A B : P → Type} (M : ∀ p, A p → B p → ℕ)
    (u : Sigma A) (v : Sigma B) (h : 0 < block M u v) :
    ∃ p a b, u = ⟨p, a⟩ ∧ v = ⟨p, b⟩ ∧ 0 < M p a b := by
  classical
  obtain ⟨p, a⟩ := u
  obtain ⟨q, b⟩ := v
  by_cases hq : q = p
  · subst q
    exact ⟨p, a, b, rfl, rfl, by simpa [block] using h⟩
  · simp [block, hq] at h

open CyclicBinaryWords (Word size)
open CircularBinaryCoupling (tickets legal legal_iff row_tickets column_tickets)
open PatternStrata (Bits)

theorem binary_rows {m k : ℕ} (hk : 1 ≤ k) (hm : 2*k ≤ m) (a : Bits m k) :
    ∑ b : Bits m (k-1), tickets k a.val b.val = k := by
  classical
  rw [← Finset.subtype_univ (fun b : Word m => size b = k-1), Finset.sum_subtype_eq_sum_filter]
  calc
    _ = ∑ b : Word m, tickets k a.val b := by
      apply Finset.sum_subset (Finset.filter_subset _ _)
      intro b _ hb
      have hne : size b ≠ k-1 := fun h => hb (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
      simp [tickets, legal_iff hk, hne]
    _ = k := by simp [row_tickets hm, a.prop]

theorem binary_cols {m k : ℕ} (hk : 1 ≤ k) (hm : 2*k ≤ m) (b : Bits m (k-1)) :
    ∑ a : Bits m k, tickets k a.val b.val = m-k+1 := by
  classical
  rw [← Finset.subtype_univ (fun a : Word m => size a = k),
    Finset.sum_subtype_eq_sum_filter (fun a : Word m => tickets k a b.val)]
  calc
    _ = ∑ a : Word m, tickets k a b.val := by
      apply Finset.sum_subset (Finset.filter_subset _ _)
      intro a _ ha
      have hne : size a ≠ k := fun h => ha (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
      simp [tickets, legal, hne]
    _ = _ := by simp [column_tickets hk hm, b.prop]

end PatternBlockWeights

open scoped BigOperators

namespace CouplingComposition

/-- Glue two finite rational couplings, keeping track of positive support through a shared state. -/
theorem glue {α β γ : Type} [Fintype α] [Fintype β] [Fintype γ]
    (p : α → ℚ) (q : β → ℚ) (r : γ → ℚ)
    (A : α → β → ℚ) (B : β → γ → ℚ)
    (hA : ∀ x y, 0 ≤ A x y) (hB : ∀ y z, 0 ≤ B y z)
    (hAr : ∀ x, ∑ y, A x y = p x) (hAc : ∀ y, ∑ x, A x y = q y)
    (hBr : ∀ y, ∑ z, B y z = q y) (hBc : ∀ z, ∑ y, B y z = r z) :
    ∃ C : α → γ → ℚ,
      (∀ x z, 0 ≤ C x z) ∧ (∀ x, ∑ z, C x z = p x) ∧ (∀ z, ∑ x, C x z = r z) ∧
        (∀ x z, 0 < C x z → ∃ y, 0 < A x y ∧ 0 < B y z) := by
  let C (x : α) (z : γ) := ∑ y, A x y * B y z / q y
  have hq (y : β) : 0 ≤ q y := hAc y ▸ Finset.sum_nonneg fun x _ => hA x y
  have hterm (x : α) (y : β) (z : γ) : 0 ≤ A x y * B y z / q y :=
    div_nonneg (mul_nonneg (hA x y) (hB y z)) (hq y)
  refine ⟨C, fun x z => Finset.sum_nonneg fun y _ => hterm x y z, ?_, ?_, ?_⟩
  · intro x
    calc
      (∑ z, C x z) = ∑ y, ∑ z, A x y * B y z / q y := Finset.sum_comm
      _ = ∑ y, A x y := by
        apply Finset.sum_congr rfl
        intro y _
        rw [← Finset.sum_div, ← Finset.mul_sum, hBr y]
        by_cases hzero : q y = 0
        · have hsum := (hAc y).trans hzero
          have hAx := (Finset.sum_eq_zero_iff_of_nonneg (fun x _ => hA x y)).mp hsum x (by simp)
          simp [hzero, hAx]
        · exact mul_div_cancel_right₀ _ hzero
      _ = p x := hAr x
  · intro z
    calc
      (∑ x, C x z) = ∑ y, ∑ x, A x y * B y z / q y := Finset.sum_comm
      _ = ∑ y, B y z := by
        apply Finset.sum_congr rfl
        intro y _
        rw [← Finset.sum_div, ← Finset.sum_mul, hAc y]
        by_cases hzero : q y = 0
        · have hsum := (hBr y).trans hzero
          have hBz := (Finset.sum_eq_zero_iff_of_nonneg (fun z _ => hB y z)).mp hsum z (by simp)
          simp [hzero, hBz]
        · rw [mul_comm, mul_div_cancel_right₀ _ hzero]
      _ = r z := hBc z
  · intro x z hpos
    have hfunction := (Fintype.sum_pos_iff_of_nonneg fun y => hterm x y z).mp hpos
    obtain ⟨y, hy⟩ := (Pi.lt_def.1 hfunction).2
    have hprod : 0 < A x y * B y z := (div_pos_iff.mp hy).elim And.left fun h =>
      False.elim ((not_lt_of_ge (hq y)) h.2)
    rcases mul_pos_iff.mp hprod with h | h
    · exact ⟨y, h⟩
    · exact ((not_lt_of_ge (hA x y)) h.1).elim

end CouplingComposition

namespace IntegerTransfers

open scoped BigOperators

private def initialSegment (n k : ℕ) : Finset (Fin n) :=
  Finset.univ.filter fun i => i.val < k

private def prefixSum {n : ℕ} (x : Fin n → ℕ) (k : ℕ) : ℤ :=
  ∑ i ∈ initialSegment n k, (x i : ℤ)

private def transfer {n : ℕ} (y : Fin n → ℕ) (i j : Fin n) (k : Fin n) : ℕ :=
  if k = i then y k - 1 else if k = j then y k + 1 else y k

private def equalize {n : ℕ} (y z : Fin n → ℕ) : Prop :=
  ∃ i j : Fin n, i < j ∧ y j + 2 ≤ y i ∧ z = transfer y i j

end IntegerTransfers

namespace PartitionTransfers

open scoped BigOperators
open OMA.S_mo_506584 (row Dom)
open IntegerTransfers (prefixSum initialSegment)

private theorem card_le_sum_of_positive (parts : Multiset ℕ)
    (positive : ∀ j ∈ parts, 0 < j) : parts.card ≤ parts.sum := by
  induction parts using Multiset.induction_on with
  | empty => simp
  | cons a parts ih =>
    have ha := positive a (Multiset.mem_cons_self _ _)
    have hp := ih fun j hj => positive j (Multiset.mem_cons_of_mem hj)
    simp only [Multiset.card_cons, Multiset.sum_cons]
    omega

private theorem columns_sum (n : ℕ) (parts : Multiset ℕ)
    (hbound : ∀ j ∈ parts, j ≤ n) :
    ∑ j ∈ Finset.Icc 1 n, (parts.filter (fun a => j ≤ a)).card = parts.sum := by
  induction parts using Multiset.induction_on with
  | empty => simp
  | cons a parts ih =>
    have ha := hbound a (Multiset.mem_cons_self _ _)
    have hp := ih fun j hj => hbound j (Multiset.mem_cons_of_mem hj)
    have hcard (j : ℕ) : ((a ::ₘ parts).filter (fun x => j ≤ x)).card =
        (parts.filter (fun x => j ≤ x)).card + (if j ≤ a then 1 else 0) := by
      by_cases h : j ≤ a <;> simp [h]
    have hfilter : ((Finset.Icc 1 n).filter (fun j => j ≤ a)) = Finset.Icc 1 a := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_Icc]
      omega
    simp_rw [hcard]
    rw [Finset.sum_add_distrib, hp, ← Finset.card_filter, hfilter]
    simp [Nat.card_Icc, Nat.add_comm]

theorem row_total {n : ℕ} (m : Nat.Partition n) : ∑ i ∈ Finset.range n, row m i = n := by
  have hcnt (j : ℕ) : (m.parts.filter (fun a => j ≤ a)).card ≤ n := by
    calc
      _ ≤ m.parts.card := Multiset.card_le_card (Multiset.filter_le _ _)
      _ ≤ m.parts.sum := card_le_sum_of_positive m.parts fun _ h => m.parts_pos h
      _ = n := m.parts_sum
  unfold row
  simp_rw [Finset.card_filter]
  rw [Finset.sum_comm]
  calc
    _ = ∑ j ∈ Finset.Icc 1 n, (m.parts.filter fun a => j ≤ a).card := by
      apply Finset.sum_congr rfl
      intro j _
      let c := (m.parts.filter fun a => j ≤ a).card
      change ∑ i ∈ Finset.range n, ite (i < c) 1 0 = c
      have hc : c ≤ n := hcnt j
      have hfilter : (Finset.range n).filter (fun i => i < c) = Finset.range c := by
        ext i
        simp only [Finset.mem_filter, Finset.mem_range]
        omega
      rw [← Finset.card_filter, hfilter, Finset.card_range]
    _ = n := (columns_sum n m.parts (fun _ h => m.le_of_mem_parts h)).trans m.parts_sum

theorem row_zero {n : ℕ} (m : Nat.Partition n) {i : ℕ} (hi : n ≤ i) : row m i = 0 := by
  unfold row
  apply Finset.card_eq_zero.mpr
  apply Finset.filter_eq_empty_iff.mpr
  intro c _ hc
  have hcard : (m.parts.filter (fun x => c ≤ x)).card ≤ m.parts.card :=
    Multiset.card_le_card (Multiset.filter_le _ _)
  have hsum := card_le_sum_of_positive m.parts (fun _ hm => m.parts_pos hm)
  rw [m.parts_sum] at hsum
  omega

end PartitionTransfers

namespace KostkaCouplingChain

open scoped BigOperators
open OMA.S_mo_506584 (row Dom multinom)

private abbrev Word (n : ℕ) := Fin n → Fin n

private def contentMultinomial {n : ℕ} (content : Fin n → ℕ) : ℚ :=
  (n.factorial : ℚ) / ∏ i, ((content i).factorial : ℚ)

private def mass {n : ℕ} (content : Fin n → ℕ) (w : Word n) : ℚ :=
  if ∀ k, (Finset.univ.filter fun i => w i = k).card = content k then
    (1 : ℚ) / contentMultinomial content else 0

private def improves {n : ℕ} (u v : Word n) : Prop :=
  ∀ r ≤ n, ∀ mark : Fin n → Option (Fin r),
    CoverTransport.isCover (fun i => (u i).val) mark →
    ∃ mark' : Fin n → Option (Fin r), CoverTransport.isCover (fun i => (v i).val) mark' ∧
      (CoverTransport.selected mark).card ≤ (CoverTransport.selected mark').card

private def coupled {n : ℕ} (x y : Fin n → ℕ) : Prop :=
  ∃ C : Word n → Word n → ℚ,
    (∀ u v, 0 ≤ C u v) ∧ (∀ u, ∑ v, C u v = mass x u) ∧ (∀ v, ∑ u, C u v = mass y v) ∧
    (∀ u v, 0 < C u v → improves u v)

theorem compose {n : ℕ} {x y z : Fin n → ℕ} (hxy : coupled x y) (hyz : coupled y z) :
    coupled x z := by
  obtain ⟨A, hA, hAr, hAc, hoA⟩ := hxy
  obtain ⟨B, hB, hBr, hBc, hoB⟩ := hyz
  obtain ⟨C, hC, hCr, hCc, hsupport⟩ :=
    CouplingComposition.glue (mass x) (mass y) (mass z) A B hA hB hAr hAc hBr hBc
  refine ⟨C, hC, hCr, hCc, ?_⟩
  intro u w hw r hr mark hu
  obtain ⟨v, huv, hvw⟩ := hsupport u w hw
  obtain ⟨mark', hv, hsize⟩ := hoA _ _ huv r hr mark hu
  obtain ⟨mark'', hw, hsize'⟩ := hoB _ _ hvw r hr mark' hv
  exact ⟨mark'', hw, hsize.trans hsize'⟩

end KostkaCouplingChain

namespace ContentNormalization

open scoped BigOperators
open FixedLetterSlots (AlphabetWord bitValue)
open SlotOccurrences (occurrences)
open PatternStrata (Contents)
open KostkaCouplingChain (contentMultinomial mass coupled improves)

theorem multinomial_pos {n : ℕ} (q : Fin n → ℕ) : 0 < contentMultinomial q := by
  unfold contentMultinomial
  have hfac : ∀ i : Fin n, (0 : ℚ) < (q i).factorial := fun i => by exact_mod_cast Nat.factorial_pos (q i)
  exact div_pos (by exact_mod_cast Nat.factorial_pos n) (Finset.prod_pos fun i _ => hfac i)

theorem scales {n : ℕ} (hn : 2 ≤ n) (x y : Fin n → ℕ)
    (h0 : y (bitValue hn false) = x (bitValue hn false) + 1)
    (h1 : x (bitValue hn true) = y (bitValue hn true) + 1)
    (hhigh : ∀ a, 2 ≤ a.val → y a = x a) :
    (x (bitValue hn true) : ℚ) * contentMultinomial x =
      (y (bitValue hn false) : ℚ) * contentMultinomial y := by
  classical
  let a := bitValue hn false
  let b := bitValue hn true
  have hab : b ≠ a := by intro e; have t := congrArg Fin.val e; change 1 = 0 at t; omega
  let rest := (Finset.univ.erase a).erase b
  let fact (q : Fin n → ℕ) (i : Fin n) : ℚ := (q i).factorial
  have split (q : Fin n → ℕ) : (∏ i, fact q i) = fact q a * fact q b * ∏ i ∈ rest, fact q i := by
    have ha : a ∈ (Finset.univ : Finset (Fin n)) := Finset.mem_univ _
    have hb : b ∈ (Finset.univ : Finset (Fin n)).erase a := Finset.mem_erase.mpr ⟨hab, Finset.mem_univ _⟩
    rw [← Finset.mul_prod_erase _ (fact q) ha, ← Finset.mul_prod_erase _ (fact q) hb]
    simp [rest, mul_assoc]
  have rest_eq : (∏ i ∈ rest, fact x i) = ∏ i ∈ rest, fact y i := by
    apply Finset.prod_congr rfl
    intro i hi
    have hne₁ := (Finset.mem_erase.mp hi).1
    have hne₀ := (Finset.mem_erase.mp (Finset.mem_erase.mp hi).2).1
    have hi' : 2 ≤ i.val := by
      by_contra! h
      rcases (show i.val = 0 ∨ i.val = 1 by omega) with h | h
      · exact hne₀ (Fin.ext h)
      · exact hne₁ (Fin.ext h)
    simp [fact, hhigh i hi']
  have hXa : (0 : ℚ) < ∏ i, fact x i := Finset.prod_pos fun i _ => by
    change (0 : ℚ) < ((x i).factorial : ℚ)
    exact_mod_cast Nat.factorial_pos (x i)
  have hYa : (0 : ℚ) < ∏ i, fact y i := Finset.prod_pos fun i _ => by
    change (0 : ℚ) < ((y i).factorial : ℚ)
    exact_mod_cast Nat.factorial_pos (y i)
  have hx : fact x b = (x b : ℚ) * fact y b := by
    change ((x b).factorial : ℚ) = (x b : ℚ) * ((y b).factorial : ℚ)
    have hb : x b = y b + 1 := h1
    rw [hb, Nat.factorial_succ, Nat.cast_mul]
  have hy : fact y a = (y a : ℚ) * fact x a := by
    change ((y a).factorial : ℚ) = (y a : ℚ) * ((x a).factorial : ℚ)
    have ha : y a = x a + 1 := h0
    rw [ha, Nat.factorial_succ, Nat.cast_mul]
  have hproducts : (x b : ℚ) * (∏ i, fact y i) = (y a : ℚ) * (∏ i, fact x i) := by
    rw [split x, split y, hx, hy, rest_eq]
    ring
  change (x b : ℚ) * ((n.factorial : ℚ) / ∏ i, fact x i) =
    (y a : ℚ) * ((n.factorial : ℚ) / ∏ i, fact y i)
  rw [← mul_div_assoc, ← mul_div_assoc, div_eq_div_iff hXa.ne' hYa.ne']
  calc
    _ = (n.factorial : ℚ) * ((x b : ℚ) * ∏ i, fact y i) := by ring
    _ = (n.factorial : ℚ) * ((y a : ℚ) * ∏ i, fact x i) := by rw [hproducts]
    _ = _ := by ring

private theorem sum_dite_subtype {T : Type} [Fintype T] (p : T → Prop) [DecidablePred p]
    (f : Subtype p → ℚ) :
    (∑ a, if ha : p a then f ⟨a, ha⟩ else 0) = ∑ a : Subtype p, f a := by
  classical
  let F (a : T) := if ha : p a then f ⟨a, ha⟩ else 0
  change (∑ a, F a) = _
  calc
    _ = ∑ a ∈ Finset.univ.filter p, F a := by
      symm
      apply Finset.sum_subset (Finset.filter_subset _ _)
      intro a _ h
      have hn : ¬ p a := fun ha => h (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ha⟩)
      simp [F, hn]
    _ = ∑ a : Subtype p, F a.val := by
      rw [← Finset.subtype_univ p, Finset.sum_subtype_eq_sum_filter F]
    _ = _ := by apply Finset.sum_congr rfl; intro a _; simp [F, a.prop]

theorem ambient {n : ℕ} {x y : Fin n → ℕ} (C : Contents x → Contents y → ℚ)
    (hnonneg : ∀ u v, 0 ≤ C u v)
    (hrow : ∀ u, ∑ v, C u v = (1 : ℚ) / contentMultinomial x)
    (hcol : ∀ v, ∑ u, C u v = (1 : ℚ) / contentMultinomial y)
    (hpos : ∀ u v, 0 < C u v → improves u.val v.val) : coupled x y := by
  classical
  let D (u v : AlphabetWord n) : ℚ :=
    if hu : ∀ a, occurrences u a = x a then
      if hv : ∀ a, occurrences v a = y a then C ⟨u, hu⟩ ⟨v, hv⟩ else 0
    else 0
  refine ⟨D, ?_, ?_, ?_, ?_⟩
  · intro u v
    dsimp only [D]
    split
    · split
      · apply hnonneg
      · exact le_rfl
    · exact le_rfl
  · intro u
    change (∑ v, D u v) = if ∀ a, occurrences u a = x a then (1 : ℚ) / contentMultinomial x else 0
    by_cases hu : ∀ a, occurrences u a = x a
    · simpa [D, hu] using (sum_dite_subtype _ (C ⟨u, hu⟩)).trans (hrow ⟨u, hu⟩)
    · simp [D, hu]
  · intro v
    change (∑ u, D u v) = if ∀ a, occurrences v a = y a then (1 : ℚ) / contentMultinomial y else 0
    by_cases hv : ∀ a, occurrences v a = y a
    · simpa [D, hv] using (sum_dite_subtype _ (fun u => C u ⟨v, hv⟩)).trans (hcol ⟨v, hv⟩)
    · simp [D, hv]
  · intro u v h
    dsimp only [D] at h
    split at h
    · split at h
      · exact hpos _ _ h
      · simp at h
    · simp at h

end ContentNormalization

namespace FirstTwoTransfer

open scoped BigOperators
open FixedLetterSlots (bitValue vacancies fill improves_filled)
open PatternStrata (Contents PatternLayer Bits)
open KostkaCouplingChain (contentMultinomial coupled improves)

set_option maxHeartbeats 1500000 in
theorem couple {n : ℕ} (hn : 2 ≤ n) (x y : Fin n → ℕ)
    (h0 : y (bitValue hn false) = x (bitValue hn false) + 1)
    (h1 : x (bitValue hn true) = y (bitValue hn true) + 1)
    (hhigh : ∀ a, 2 ≤ a.val → y a = x a)
    (hbalanced : x (bitValue hn true) ≤ x (bitValue hn false)) : coupled x y := by
  classical
  let k := x (bitValue hn true)
  let m := x (bitValue hn false) + k
  have hk : 1 ≤ k := by dsimp [k]; omega
  have hkm : 2*k ≤ m := by dsimp [m, k]; omega
  have hyk : y (bitValue hn true) = k-1 := by dsimp [k]; omega
  have hym : y (bitValue hn false) + y (bitValue hn true) = m := by dsimp [m, k]; omega
  have htarget : m-k+1 = y (bitValue hn false) := by dsimp [m]; omega
  let P := PatternLayer m x
  let slotsIn (p : P) := (vacancies p.val).card
  let A (p : P) := Bits (slotsIn p) k
  let B (p : P) := Bits (slotsIn p) (y (bitValue hn true))
  let ex : Contents x ≃ Sigma A := PatternStrata.equiv hn rfl (fun _ _ => rfl)
  let ey : Contents y ≃ Sigma B := PatternStrata.equiv hn hym hhigh
  let edge (p : P) (u : A p) (v : B p) := CircularBinaryCoupling.tickets k u.val v.val
  let T (u : Contents x) (v : Contents y) := PatternBlockWeights.block edge (ex u) (ey v)
  have hcapacity (p : P) : 2*k ≤ slotsIn p := by
    change 2*k ≤ (vacancies p.val).card
    rwa [p.prop.2.1]
  have row (p : P) (u : A p) : ∑ v : B p, edge p u v = k := by
    change ∑ v : Bits (slotsIn p) (y (bitValue hn true)), CircularBinaryCoupling.tickets k u.val v.val = k
    rw [hyk]
    exact PatternBlockWeights.binary_rows hk (hcapacity p) u
  have col (p : P) (v : B p) : ∑ u : A p, edge p u v = y (bitValue hn false) := by
    let w : Bits (slotsIn p) (k-1) := ⟨v.val, v.prop.trans hyk⟩
    have h := PatternBlockWeights.binary_cols hk (hcapacity p) w
    have hc : slotsIn p = m := p.prop.2.1
    have htot : slotsIn p - k + 1 = y (bitValue hn false) := by omega
    exact h.trans htot
  have hrows (u : Contents x) : ∑ v : Contents y, T u v = k :=
    (Equiv.sum_comp ey (fun v => PatternBlockWeights.block edge (ex u) v)).trans
      (PatternBlockWeights.row edge k row (ex u))
  have hcols (v : Contents y) : ∑ u : Contents x, T u v = y (bitValue hn false) :=
    (Equiv.sum_comp ex (fun u => PatternBlockWeights.block edge u (ey v))).trans
      (PatternBlockWeights.col edge _ col (ey v))
  let denom : ℚ := (k : ℚ) * contentMultinomial x
  let C (u : Contents x) (v : Contents y) : ℚ := (T u v : ℚ) / denom
  have hdenom : denom = (y (bitValue hn false) : ℚ) * contentMultinomial y :=
    ContentNormalization.scales hn x y h0 h1 hhigh
  have hkQ : (0 : ℚ) < k := by exact_mod_cast hk
  have hy0Q : (0 : ℚ) < y (bitValue hn false) := by exact_mod_cast (show 0 < y (bitValue hn false) by omega)
  have mx := ContentNormalization.multinomial_pos x
  have my := ContentNormalization.multinomial_pos y
  apply ContentNormalization.ambient C
  · exact fun u v => div_nonneg (by positivity) (mul_nonneg hkQ.le mx.le)
  · intro u
    dsimp only [C]
    rw [← Finset.sum_div, ← Nat.cast_sum, hrows]
    dsimp [denom]
    field_simp [hkQ.ne', mx.ne']
  · intro v
    dsimp only [C]
    rw [← Finset.sum_div, ← Nat.cast_sum, hcols, hdenom]
    field_simp [hy0Q.ne', my.ne']
  · intro u v h
    have hT : 0 < T u v := by
      by_contra! he
      have hz := Nat.eq_zero_of_le_zero he
      simp [C, hz] at h
    obtain ⟨p, a, b, hu, hv, he⟩ := PatternBlockWeights.positive edge (ex u) (ey v) hT
    have h_u : u.val = fill hn p.val a.val := by
      calc
        u.val = (ex.symm (ex u)).val := by simp
        _ = (ex.symm ⟨p, a⟩).val := by rw [hu]
        _ = _ := PatternStrata.equiv_symm_apply hn rfl (fun _ _ => rfl) p a
    have h_v : v.val = fill hn p.val b.val := by
      calc
        v.val = (ey.symm (ey v)).val := by simp
        _ = (ey.symm ⟨p, b⟩).val := by rw [hv]
        _ = _ := PatternStrata.equiv_symm_apply hn hym hhigh p b
    obtain ⟨j, hj, hflip, hzero⟩ := CircularBinaryCoupling.positive_edge (hcapacity p) he
    have hs : CoverTransport.intervalLISLE (BinaryIntervalCoupling.asNat a.val) (BinaryIntervalCoupling.asNat b.val) := by
      rw [hflip]
      exact BinaryIntervalCoupling.safe_interval hj hzero
    rw [h_u, h_v]
    intro _ _ mark hcover
    exact improves_filled hn p.prop.1 hs mark hcover

end FirstTwoTransfer

namespace KostkaSymmetryBridge

open FixedLetterSlots (bitValue)
open KostkaCouplingChain (coupled compose)
open OMA.S_mo_506584 (Dom row)

private def contentSymmetry : Prop :=
  ∀ (n : ℕ) (q : Fin n → ℕ) (s : Equiv.Perm (Fin n)), coupled q (fun a => q (s a))

private theorem send_two {n : ℕ} (hn : 2 ≤ n) {i j : Fin n} (hij : i ≠ j) :
    ∃ s : Equiv.Perm (Fin n), s (bitValue hn false) = i ∧ s (bitValue hn true) = j := by
  let a := bitValue hn false
  let b := bitValue hn true
  have hab : b ≠ a := by
    intro e
    have h := congrArg Fin.val e
    change 1 = 0 at h
    omega
  let first := Equiv.swap a i
  have hfirst : first a = i := Equiv.swap_apply_left _ _
  have hnext : first b ≠ i := by
    intro e
    exact hab (first.injective (e.trans hfirst.symm))
  let second := Equiv.swap (first b) j
  refine ⟨first.trans second, ?_, ?_⟩
  · change second (first a) = i
    rw [hfirst, show second i = i from Equiv.swap_apply_of_ne_of_ne hnext.symm hij]
  · exact Equiv.swap_apply_left _ _

theorem all_transfers (sym : contentSymmetry) {n : ℕ} {y x : Fin n → ℕ}
    (h : IntegerTransfers.equalize y x) : coupled x y := by
  obtain ⟨i, j, hij, hgap, rfl⟩ := h
  let x := IntegerTransfers.transfer y i j
  have hi : i.val < j.val := hij
  have hn : 2 ≤ n := by have := j.isLt; omega
  obtain ⟨s, hs₀, hs₁⟩ := send_two hn hij.ne
  let u (a : Fin n) := x (s a)
  let v (a : Fin n) := y (s a)
  have h0 : v (bitValue hn false) = u (bitValue hn false) + 1 := by
    simp [u, v, x, hs₀, IntegerTransfers.transfer]
    omega
  have h1 : u (bitValue hn true) = v (bitValue hn true) + 1 := by
    simp [u, v, x, hs₁, IntegerTransfers.transfer, hij.ne.symm]
  have hhigh (a : Fin n) (ha : 2 ≤ a.val) : v a = u a := by
    have hin : s a ≠ i := by
      intro he
      have hc := congrArg Fin.val (s.injective (he.trans hs₀.symm))
      change a.val = 0 at hc
      omega
    have hjn : s a ≠ j := by
      intro he
      have hc := congrArg Fin.val (s.injective (he.trans hs₁.symm))
      change a.val = 1 at hc
      omega
    simp [u, v, x, IntegerTransfers.transfer, hin, hjn]
  have hbal : u (bitValue hn true) ≤ u (bitValue hn false) := by
    simp [u, x, hs₀, hs₁, IntegerTransfers.transfer, hij.ne.symm]
    omega
  have hxu : coupled x u := sym n x s
  have huv : coupled u v := FirstTwoTransfer.couple hn u v h0 h1 hhigh hbal
  have hvy : coupled v y := by simpa [v] using sym n v s.symm
  exact compose (compose hxu huv) hvy

end KostkaSymmetryBridge

namespace OMA.R_mo_506584_R2

open scoped BigOperators
open OMA.S_mo_506584 (Dom g row multinom)

open Classical in
private theorem coupling_event_le {α β : Type} [Fintype α] [Fintype β]
    (A : α → Prop) (B : β → Prop) (s : α → ℚ) (t : β → ℚ) (C : α → β → ℚ)
    (hnonneg : ∀ u v, 0 ≤ C u v)
    (hrow : ∀ u, ∑ v, C u v = s u) (hcol : ∀ v, ∑ u, C u v = t v)
    (hmonotone : ∀ u v, 0 < C u v → A u → B v) :
    (∑ u, if A u then s u else 0) ≤ ∑ v, if B v then t v else 0 := by
  calc
    (∑ u, if A u then s u else 0) = ∑ u, ∑ v, if A u then C u v else 0 := by
      apply Finset.sum_congr rfl
      intro u _
      by_cases hu : A u
      · simpa [hu] using (hrow u).symm
      · simp [hu]
    _ ≤ ∑ u, ∑ v, if B v then C u v else 0 := by
      apply Finset.sum_le_sum
      intro u _
      apply Finset.sum_le_sum
      intro v _
      by_cases hu : A u <;> by_cases hv : B v
      · simp [hu, hv]
      · have hzero := le_of_not_gt fun hpos => hv (hmonotone u v hpos hu)
        simpa [hu, hv] using hzero
      · simpa [hu, hv] using hnonneg u v
      · simp [hu, hv]
    _ = ∑ v, ∑ u, if B v then C u v else 0 := Finset.sum_comm
    _ = ∑ v, if B v then t v else 0 := by
      apply Finset.sum_congr rfl
      intro v _
      by_cases hv : B v
      · simpa [hv] using hcol v
      · simp [hv]

end OMA.R_mo_506584_R2

namespace KostkaExactH2

end KostkaExactH2

namespace BenderKnuthRows

open OMA.S_mo_506584 (row cells)

private abbrev Filling {n : ℕ} (p : Nat.Partition n) := (cells p) → Fin n

private def Rows {n : ℕ} {p : Nat.Partition n} (T : Filling p) : Prop :=
  ∀ c d : cells p, c.val.1 = d.val.1 → c.val.2 ≤ d.val.2 → T c ≤ T d

private def Columns {n : ℕ} {p : Nat.Partition n} (T : Filling p) : Prop :=
  ∀ c d : cells p, c.val.2 = d.val.2 → c.val.1 < d.val.1 → T c < T d

private def pairedLow {n : ℕ} {p : Nat.Partition n} (T : Filling p) (lo hi : Fin n) (c : cells p) : Prop :=
  T c = lo ∧ ∃ d : cells p, c.val.2 = d.val.2 ∧ c.val.1 < d.val.1 ∧ T d = hi

private def pairedHigh {n : ℕ} {p : Nat.Partition n} (T : Filling p) (lo hi : Fin n) (d : cells p) : Prop :=
  T d = hi ∧ ∃ c : cells p, c.val.2 = d.val.2 ∧ c.val.1 < d.val.1 ∧ T c = lo

theorem cells_downward {n : ℕ} {p : Nat.Partition n} {c d : ℕ × ℕ} (hd : d ∈ cells p)
    (hr : c.1 ≤ d.1) (hc : c.2 ≤ d.2) : c ∈ cells p := by
  have hrow : row p d.1 ≤ row p c.1 := by
    apply Finset.card_le_card
    intro i hi
    obtain ⟨hm, hlt⟩ := Finset.mem_filter.mp hi
    exact Finset.mem_filter.mpr ⟨hm, hr.trans_lt hlt⟩
  obtain ⟨hm, hlim⟩ := Finset.mem_filter.mp hd
  obtain ⟨hi, hj⟩ := Finset.mem_product.mp hm
  apply Finset.mem_filter.mpr
  refine ⟨Finset.mem_product.mpr ⟨?_, ?_⟩, hc.trans_lt (hlim.trans_le hrow)⟩
  · exact Finset.mem_range.mpr (hr.trans_lt (Finset.mem_range.mp hi))
  · exact Finset.mem_range.mpr (hc.trans_lt (Finset.mem_range.mp hj))

theorem low_to_left {n : ℕ} {p : Nat.Partition n} {T : Filling p} (hrow : Rows T) (hcol : Columns T)
    {lo hi : Fin n} (hstep : hi.val = lo.val + 1) {c d : cells p}
    (hr : c.val.1 = d.val.1) (hc : c.val.2 ≤ d.val.2) (hlo : T c = lo)
    (hd : pairedLow T lo hi d) : pairedLow T lo hi c := by
  obtain ⟨_, e, hce, hre, hhi⟩ := hd
  have hcols : c.val.2 ≤ e.val.2 := hc.trans_eq hce
  let f : cells p := ⟨(e.val.1, c.val.2), cells_downward e.prop le_rfl hcols⟩
  have hlt : c.val.1 < f.val.1 := hr.trans_lt hre
  have ht : T c < T f := hcol c f rfl hlt
  have hb : T f ≤ T e := hrow f e rfl hcols
  have ht' : lo.val < (T f).val := by rwa [hlo] at ht
  have hb' : (T f).val ≤ hi.val := by rwa [hhi] at hb
  exact ⟨hlo, f, rfl, hlt, Fin.ext (by omega)⟩

theorem high_to_right {n : ℕ} {p : Nat.Partition n} {T : Filling p} (hrow : Rows T) (hcol : Columns T)
    {lo hi : Fin n} (hstep : hi.val = lo.val + 1) {c d : cells p}
    (hr : c.val.1 = d.val.1) (hc : c.val.2 ≤ d.val.2) (hhi : T d = hi)
    (hd : pairedHigh T lo hi c) : pairedHigh T lo hi d := by
  obtain ⟨_, e, hce, hre, hlo⟩ := hd
  have hrows : e.val.1 < d.val.1 := hre.trans_eq hr
  let f : cells p := ⟨(e.val.1, d.val.2), cells_downward d.prop hrows.le le_rfl⟩
  have ht : T e ≤ T f := hrow e f rfl (hce.trans_le hc)
  have hb : T f < T d := hcol f d rfl hrows
  have ht' : lo.val ≤ (T f).val := by rwa [hlo] at ht
  have hb' : (T f).val < hi.val := by rwa [hhi] at hb
  exact ⟨hhi, f, rfl, hrows, Fin.ext (by omega)⟩

end BenderKnuthRows

namespace BenderKnuthPreservation

open OMA.S_mo_506584 (cells)
open BenderKnuthRows

private def band {n : ℕ} (lo hi a : Fin n) : Prop := a = lo ∨ a = hi

private def free {n : ℕ} {p : Nat.Partition n} (T : Filling p) (lo hi : Fin n) (c : cells p) : Prop :=
  band lo hi (T c) ∧ ¬ pairedLow T lo hi c ∧ ¬ pairedHigh T lo hi c

private theorem band_bounds {n : ℕ} {lo hi a : Fin n} (h : lo.val ≤ hi.val) (ha : band lo hi a) :
    lo.val ≤ a.val ∧ a.val ≤ hi.val := by
  rcases ha with rfl | rfl <;> omega

private theorem band_column {n : ℕ} {p : Nat.Partition n} {T : Filling p} (hc : Columns T)
    {lo hi : Fin n} (hn : lo.val < hi.val) {c d : cells p}
    (he : c.val.2 = d.val.2) (hr : c.val.1 < d.val.1)
    (ha : band lo hi (T c)) (hb : band lo hi (T d)) :
    pairedLow T lo hi c ∧ pairedHigh T lo hi d := by
  have ht : (T c).val < (T d).val := hc c d he hr
  obtain ⟨h₁, h₂⟩ : T c = lo ∧ T d = hi := by
    rcases ha with ha | ha <;> rcases hb with hb | hb
    · rw [ha, hb] at ht
      omega
    · exact ⟨ha, hb⟩
    · rw [ha, hb] at ht
      omega
    · rw [ha, hb] at ht
      omega
  exact ⟨⟨h₁, d, he, hr, h₂⟩, ⟨h₂, c, he, hr, h₁⟩⟩

theorem rows_preserved {n : ℕ} {p : Nat.Partition n} {T U : Filling p} (ht : Rows T) (hc : Columns T)
    {lo hi : Fin n} (hstep : hi.val = lo.val + 1)
    (hfix : ∀ c, ¬ free T lo hi c → U c = T c) (hband : ∀ c, free T lo hi c → band lo hi (U c))
    (hfreeRows : ∀ c d : cells p, c.val.1 = d.val.1 → c.val.2 ≤ d.val.2 →
      free T lo hi c → free T lo hi d → U c ≤ U d) : Rows U := by
  intro c d he hp
  have horig : (T c).val ≤ (T d).val := ht c d he hp
  by_cases hf : free T lo hi c <;> by_cases hg : free T lo hi d
  · exact hfreeRows c d he hp hf hg
  · rw [hfix d hg]
    have hval : hi.val ≤ (T d).val := by
      by_contra! hd
      have hmin := (band_bounds (by omega) hf.1).1
      have hdl : T d = lo := Fin.ext (by omega)
      have hcl : T c = lo := Fin.ext (by omega)
      have hpair : pairedLow T lo hi d := by
        by_contra hpD
        have hn : ¬ pairedHigh T lo hi d := by
          intro h
          have hEq := congrArg Fin.val (hdl.symm.trans h.1)
          omega
        exact hg ⟨Or.inl hdl, hpD, hn⟩
      exact hf.2.1 (low_to_left ht hc hstep he hp hcl hpair)
    exact ((band_bounds (by omega) (hband c hf)).2).trans hval
  · rw [hfix c hf]
    have hval : (T c).val ≤ lo.val := by
      by_contra! hd
      have hmax := (band_bounds (by omega) hg.1).2
      have hch : T c = hi := Fin.ext (by omega)
      have hdh : T d = hi := Fin.ext (by omega)
      have hpair : pairedHigh T lo hi c := by
        by_contra hpC
        have hn : ¬ pairedLow T lo hi c := by
          intro h
          have hEq := congrArg Fin.val (hch.symm.trans h.1)
          omega
        exact hf ⟨Or.inr hch, hn, hpC⟩
      exact hg.2.2 (high_to_right ht hc hstep he hp hdh hpair)
    exact hval.trans (band_bounds (by omega) (hband d hg)).1
  · rw [hfix c hf, hfix d hg]
    exact horig

theorem columns_preserved {n : ℕ} {p : Nat.Partition n} {T U : Filling p} (hc : Columns T)
    {lo hi : Fin n} (hstep : hi.val = lo.val + 1)
    (hfix : ∀ c, ¬ free T lo hi c → U c = T c) (hband : ∀ c, free T lo hi c → band lo hi (U c)) :
    Columns U := by
  intro c d he hr
  have horig : (T c).val < (T d).val := hc c d he hr
  by_cases hcfree : free T lo hi c
  · have hnd : ¬ band lo hi (T d) := fun hb =>
      hcfree.2.1 (band_column hc (by omega) he hr hcfree.1 hb).1
    have hgt : hi.val < (T d).val := by
      by_contra! hn
      have hmin := (band_bounds (by omega) hcfree.1).1
      exact hnd (Or.inr (Fin.ext (by omega)))
    rw [hfix d (fun h => hnd h.1)]
    exact (band_bounds (by omega) (hband c hcfree)).2.trans_lt hgt
  · by_cases hdfree : free T lo hi d
    · have hnc : ¬ band lo hi (T c) := fun hb =>
        hdfree.2.2 (band_column hc (by omega) he hr hb hdfree.1).2
      have hlt : (T c).val < lo.val := by
        by_contra! hn
        have hmax := (band_bounds (by omega) hdfree.1).2
        exact hnc (Or.inl (Fin.ext (by omega)))
      rw [hfix c hcfree]
      exact hlt.trans_le (band_bounds (by omega) (hband d hdfree)).1
    · rw [hfix c hcfree, hfix d hdfree]
      exact horig

private theorem band_iff {n : ℕ} {p : Nat.Partition n} {T U : Filling p} {lo hi : Fin n}
    (hfix : ∀ c, ¬ free T lo hi c → U c = T c) (hband : ∀ c, free T lo hi c → band lo hi (U c))
    (c : cells p) : band lo hi (U c) ↔ band lo hi (T c) := by
  by_cases hf : free T lo hi c
  · exact iff_of_true (hband c hf) hf.1
  · rw [hfix c hf]

theorem pairs_preserved {n : ℕ} {p : Nat.Partition n} {T U : Filling p} (hc : Columns T)
    {lo hi : Fin n} (hstep : hi.val = lo.val + 1)
    (hfix : ∀ c, ¬ free T lo hi c → U c = T c) (hband : ∀ c, free T lo hi c → band lo hi (U c))
    (i : cells p) : (pairedLow U lo hi i ↔ pairedLow T lo hi i) ∧
      (pairedHigh U lo hi i ↔ pairedHigh T lo hi i) := by
  have holds {c d : cells p} (he : c.val.2 = d.val.2) (hr : c.val.1 < d.val.1)
      (hlo : U c = lo) (hhi : U d = hi) : pairedLow T lo hi c ∧ pairedHigh T lo hi d :=
    band_column hc (by omega) he hr ((band_iff hfix hband c).mp (Or.inl hlo))
      ((band_iff hfix hband d).mp (Or.inr hhi))
  have keepLow {c : cells p} (h : pairedLow T lo hi c) : U c = lo :=
    (hfix c (fun hf => hf.2.1 h)).trans h.1
  have keepHigh {c : cells p} (h : pairedHigh T lo hi c) : U c = hi :=
    (hfix c (fun hf => hf.2.2 h)).trans h.1
  constructor
  · constructor
    · rintro ⟨hlo, d, hd, hr, hhi⟩
      exact (holds hd hr hlo hhi).1
    · rintro ⟨hlo, d, hd, hr, hhi⟩
      exact ⟨keepLow ⟨hlo, d, hd, hr, hhi⟩, d, hd, hr, keepHigh ⟨hhi, i, hd, hr, hlo⟩⟩
  · constructor
    · rintro ⟨hhi, c, hc, hr, hlo⟩
      exact (holds hc hr hlo hhi).2
    · rintro ⟨hhi, c, hc, hr, hlo⟩
      exact ⟨keepHigh ⟨hhi, c, hc, hr, hlo⟩, c, hc, hr, keepLow ⟨hlo, i, hc, hr, hhi⟩⟩

theorem free_preserved {n : ℕ} {p : Nat.Partition n} {T U : Filling p} (hc : Columns T)
    {lo hi : Fin n} (hstep : hi.val = lo.val + 1)
    (hfix : ∀ c, ¬ free T lo hi c → U c = T c) (hband : ∀ c, free T lo hi c → band lo hi (U c))
    (i : cells p) : free U lo hi i ↔ free T lo hi i := by
  unfold free
  rw [band_iff hfix hband i, (pairs_preserved hc hstep hfix hband i).1,
    (pairs_preserved hc hstep hfix hband i).2]

end BenderKnuthPreservation

namespace MonotoneBitRows

private def zeros {m : ℕ} (w : Fin m → Bool) : ℕ := (Finset.univ.filter fun i => w i = false).card

private def ones {m : ℕ} (w : Fin m → Bool) : ℕ := (Finset.univ.filter fun i => w i = true).card

private def threshold {m : ℕ} (cut : ℕ) (i : Fin m) : Bool := decide (cut ≤ i.val)

private def exchange {m : ℕ} (w : Fin m → Bool) : Fin m → Bool := threshold (ones w)

private theorem prefix_card {m k : ℕ} (hk : k ≤ m) :
    (Finset.univ.filter (fun i : Fin m => i.val < k)).card = k := by
  by_cases hk' : k = m
  · subst k
    simp
  · have hlt := lt_of_le_of_ne hk hk'
    let b : Fin m := ⟨k, hlt⟩
    have he : (Finset.univ.filter (fun i : Fin m => i.val < k)) = Finset.Iio b := by
      ext i
      simp [b, Fin.lt_def]
    rw [he, Fin.card_Iio]

theorem counts {m : ℕ} (w : Fin m → Bool) : zeros w + ones w = m := by
  classical
  let Z : Finset (Fin m) := Finset.univ.filter fun i => w i = false
  let O : Finset (Fin m) := Finset.univ.filter fun i => w i = true
  have he : Z ∪ O = Finset.univ := by
    ext i
    cases h : w i <;> simp [Z, O, h]
  have hd : Disjoint Z O := Finset.disjoint_left.mpr fun i hi hj => by
    have h₁ := (Finset.mem_filter.mp hi).2
    have h₂ := (Finset.mem_filter.mp hj).2
    rw [h₁] at h₂
    contradiction
  change Z.card + O.card = m
  rw [← Finset.card_union_of_disjoint hd, he, Finset.card_univ, Fintype.card_fin]

theorem zeros_threshold {m k : ℕ} (hk : k ≤ m) : zeros (threshold (m := m) k) = k := by
  unfold zeros threshold
  have he : (Finset.univ.filter fun i : Fin m => decide (k ≤ i.val) = false) =
      Finset.univ.filter fun i : Fin m => i.val < k := by
    ext i
    simp
  rw [he, prefix_card hk]

theorem threshold_mono {m : ℕ} (k : ℕ) : Monotone (threshold (m := m) k) := by
  intro i j hij
  change i.val ≤ j.val at hij
  by_cases hi : k ≤ i.val
  · have hj := hi.trans hij
    simp [threshold, hi, hj]
  · simp [threshold, hi]

theorem exchange_counts {m : ℕ} (w : Fin m → Bool) :
    zeros (exchange w) = ones w ∧ ones (exchange w) = zeros w := by
  have hcard := counts w
  have hNew := counts (exchange w)
  have hZero : zeros (exchange w) = ones w := zeros_threshold (by omega)
  exact ⟨hZero, by omega⟩

theorem from_counts {m : ℕ} {w : Fin m → Bool} (hw : Monotone w) : w = threshold (zeros w) := by
  let positive := Finset.univ.filter fun i : Fin m => w i = true
  obtain ⟨k, hk, hkiff⟩ : ∃ k ≤ m, ∀ i : Fin m, w i = false ↔ i.val < k := by
    by_cases hb : positive.Nonempty
    · let j := positive.min' hb
      have hj : w j = true := (Finset.mem_filter.mp (positive.min'_mem hb)).2
      refine ⟨j.val, j.isLt.le, fun i => ⟨?_, ?_⟩⟩
      · intro hfalse
        by_contra! hge
        have hx := hw (show j ≤ i from hge)
        rw [hj, hfalse] at hx
        exact (by decide : ¬ true ≤ false) hx
      · intro hlt
        cases hi : w i
        · rfl
        · exfalso
          exact (not_le_of_gt (show i < j from hlt))
            (positive.min'_le i (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩))
    · refine ⟨m, le_rfl, fun i => ⟨fun _ => i.isLt, ?_⟩⟩
      intro _
      cases hi : w i
      · rfl
      · exact False.elim (hb ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩⟩)
  have hzero : zeros w = k := by
    unfold zeros
    have he : (Finset.univ.filter fun i : Fin m => w i = false) =
        Finset.univ.filter fun i : Fin m => i.val < k := by ext i; simp [hkiff]
    rw [he, prefix_card hk]
  rw [hzero]
  funext i
  have hi := hkiff i
  cases h : w i
  · have hlt := hi.mp h
    simp [threshold, Nat.not_le_of_gt hlt]
  · have hge : k ≤ i.val := Nat.le_of_not_lt (fun hlt => by have := hi.mpr hlt; simp [h] at this)
    simp [threshold, hge]

theorem exchange_twice {m : ℕ} {w : Fin m → Bool} (hw : Monotone w) : exchange (exchange w) = w := by
  change threshold (ones (exchange w)) = w
  rw [(exchange_counts w).2, ← from_counts hw]

end MonotoneBitRows

namespace BenderKnuthSwap

open OMA.S_mo_506584 (cells)
open BenderKnuthRows BenderKnuthPreservation

private abbrev Mask {n : ℕ} (p : Nat.Partition n) := (cells p) → Prop

private noncomputable def rowColumns {n : ℕ} {p : Nat.Partition n} (F : Mask p) (r : ℕ) : Finset ℕ := by
  classical
  exact (Finset.range n).filter fun j => ∃ h : (r, j) ∈ cells p, F ⟨(r, j), h⟩

private noncomputable def rowSlots {n : ℕ} {p : Nat.Partition n} (F : Mask p) (r : ℕ) :
    Fin (rowColumns F r).card ≃o ↥(rowColumns F r) := (rowColumns F r).orderIsoOfFin rfl

theorem column_mem {n : ℕ} {p : Nat.Partition n} (F : Mask p) {r : ℕ} (c : cells p)
    (hr : c.val.1 = r) (hf : F c) : c.val.2 ∈ rowColumns F r := by
  classical
  obtain ⟨⟨i,j⟩, hc⟩ := c
  change i = r at hr
  subst r
  unfold rowColumns
  have hj : j ∈ Finset.range n := (Finset.mem_product.mp (Finset.mem_filter.mp hc).1).2
  exact Finset.mem_filter.mpr ⟨hj, hc, hf⟩

private noncomputable def cellAt {n : ℕ} {p : Nat.Partition n} (F : Mask p) (r : ℕ)
    (j : ↥(rowColumns F r)) : cells p := ⟨(r, j.val), by
  have hj := j.prop
  classical
  unfold rowColumns at hj
  obtain ⟨h, _⟩ := (Finset.mem_filter.mp hj).2
  exact h⟩

theorem cellAt_free {n : ℕ} {p : Nat.Partition n} (F : Mask p) (r : ℕ) (j : ↥(rowColumns F r)) :
    F (cellAt F r j) := by
  have hj := j.prop
  classical
  unfold rowColumns at hj
  obtain ⟨h, hp⟩ := (Finset.mem_filter.mp hj).2
  exact hp

private noncomputable def rank {n : ℕ} {p : Nat.Partition n} (F : Mask p) (r : ℕ) (c : cells p)
    (hr : c.val.1 = r) (hf : F c) : Fin (rowColumns F r).card :=
  (rowSlots F r).symm ⟨c.val.2, column_mem F c hr hf⟩

theorem cellAt_rank {n : ℕ} {p : Nat.Partition n} (F : Mask p) (r : ℕ) (c : cells p)
    (hr : c.val.1 = r) (hf : F c) : cellAt F r (rowSlots F r (rank F r c hr hf)) = c := by
  unfold rank
  rw [OrderIso.apply_symm_apply]
  apply Subtype.ext
  exact Prod.ext hr.symm rfl

private def decode {n : ℕ} (lo hi : Fin n) (b : Bool) : Fin n := if b then hi else lo

private noncomputable def bits {n : ℕ} {p : Nat.Partition n} (F : Mask p) (T : Filling p) (hi : Fin n)
    (r : ℕ) (j : Fin (rowColumns F r).card) : Bool := decide (T (cellAt F r (rowSlots F r j)) = hi)

theorem bits_mono {n : ℕ} {p : Nat.Partition n} (F : Mask p) {T : Filling p} (hr : Rows T)
    {lo hi : Fin n} (hstep : hi.val = lo.val + 1) (hf : ∀ c, F c → band lo hi (T c)) (r : ℕ) :
    Monotone (bits F T hi r) := by
  intro j k hjk
  let c := cellAt F r (rowSlots F r j)
  let d := cellAt F r (rowSlots F r k)
  have hd : band lo hi (T d) := hf _ (cellAt_free F r _)
  have hcd : (T c).val ≤ (T d).val := hr c d rfl ((rowSlots F r).monotone hjk)
  change decide (T c = hi) ≤ decide (T d = hi)
  by_cases hc : T c = hi
  · have he : T d = hi := by
      rcases hd with hd | hd
      · rw [hc, hd] at hcd
        omega
      · exact hd
    simp [hc, he]
  · simp [hc]

private noncomputable def swapWith {n : ℕ} {p : Nat.Partition n} (F : Mask p) (T : Filling p)
    (lo hi : Fin n) : Filling p := by
  classical
  exact fun c => if hf : F c then
    decode lo hi (MonotoneBitRows.exchange (bits F T hi c.val.1) (rank F c.val.1 c rfl hf))
    else T c

theorem swapWith_fixed {n : ℕ} {p : Nat.Partition n} (F : Mask p) (T : Filling p) (lo hi : Fin n)
    (c : cells p) (hf : ¬ F c) : swapWith F T lo hi c = T c := by simp [swapWith, hf]

theorem swapWith_active {n : ℕ} {p : Nat.Partition n} (F : Mask p) (T : Filling p) (lo hi : Fin n)
    (r : ℕ) (c : cells p) (hr : c.val.1 = r) (hf : F c) :
    swapWith F T lo hi c = decode lo hi (MonotoneBitRows.exchange (bits F T hi r) (rank F r c hr hf)) := by
  subst r
  simp [swapWith, hf]

theorem active_band {n : ℕ} {p : Nat.Partition n} (F : Mask p) (T : Filling p) (lo hi : Fin n)
    (c : cells p) (hf : F c) : band lo hi (swapWith F T lo hi c) := by
  rw [swapWith_active F T lo hi c.val.1 c rfl hf]
  generalize MonotoneBitRows.exchange (bits F T hi c.val.1) (rank F c.val.1 c rfl hf) = b
  cases b <;> simp [band, decode]

theorem swapWith_row {n : ℕ} {p : Nat.Partition n} (F : Mask p) (T : Filling p) {lo hi : Fin n}
    (hstep : hi.val = lo.val + 1) (c d : cells p) (he : c.val.1 = d.val.1) (hp : c.val.2 ≤ d.val.2)
    (hc : F c) (hd : F d) : swapWith F T lo hi c ≤ swapWith F T lo hi d := by
  let r := c.val.1
  rw [swapWith_active F T lo hi r c rfl hc, swapWith_active F T lo hi r d he.symm hd]
  have hrank : rank F r c rfl hc ≤ rank F r d he.symm hd := (rowSlots F r).symm.monotone hp
  have h := MonotoneBitRows.threshold_mono (MonotoneBitRows.ones (bits F T hi r)) hrank
  change MonotoneBitRows.exchange (bits F T hi r) (rank F r c rfl hc) ≤
    MonotoneBitRows.exchange (bits F T hi r) (rank F r d he.symm hd) at h
  generalize MonotoneBitRows.exchange (bits F T hi r) (rank F r c rfl hc) = b at h ⊢
  generalize MonotoneBitRows.exchange (bits F T hi r) (rank F r d he.symm hd) = b' at h ⊢
  cases b <;> cases b' <;> simp [decode] at *
  · exact show lo.val ≤ hi.val from by omega
  · exact False.elim ((by decide : ¬ true ≤ false) h)

private noncomputable def swap {n : ℕ} {p : Nat.Partition n} (T : Filling p) (lo hi : Fin n) : Filling p :=
  swapWith (free T lo hi) T lo hi

theorem swap_semistandard {n : ℕ} {p : Nat.Partition n} {T : Filling p} (hr : Rows T) (hc : Columns T)
    {lo hi : Fin n} (hstep : hi.val = lo.val + 1) : Rows (swap T lo hi) ∧ Columns (swap T lo hi) := by
  refine ⟨rows_preserved hr hc hstep (swapWith_fixed _ _ _ _) (active_band _ _ _ _) ?_,
    columns_preserved hc hstep (swapWith_fixed _ _ _ _) (active_band _ _ _ _)⟩
  exact swapWith_row _ _ hstep

theorem swap_free {n : ℕ} {p : Nat.Partition n} {T : Filling p} (hc : Columns T)
    {lo hi : Fin n} (hstep : hi.val = lo.val + 1) : free (swap T lo hi) lo hi = free T lo hi := by
  funext c
  exact propext (free_preserved hc hstep (swapWith_fixed _ _ _ _) (active_band _ _ _ _) c)

theorem bits_swapWith {n : ℕ} {p : Nat.Partition n} (F : Mask p) (T : Filling p)
    {lo hi : Fin n} (hstep : hi.val = lo.val + 1) (r : ℕ) :
    bits F (swapWith F T lo hi) hi r = MonotoneBitRows.exchange (bits F T hi r) := by
  have hne : lo ≠ hi := by
    intro e
    have he := congrArg Fin.val e
    omega
  funext j
  let c := cellAt F r (rowSlots F r j)
  have hf : F c := cellAt_free F r _
  change decide (swapWith F T lo hi c = hi) = MonotoneBitRows.exchange (bits F T hi r) j
  rw [swapWith_active F T lo hi r c rfl hf]
  have he : rank F r c rfl hf = j := (rowSlots F r).symm_apply_apply j
  rw [he]
  cases MonotoneBitRows.exchange (bits F T hi r) j <;> simp [decode, hne]

theorem swapWith_twice {n : ℕ} {p : Nat.Partition n} (F : Mask p) {T : Filling p} (hr : Rows T)
    {lo hi : Fin n} (hstep : hi.val = lo.val + 1) (hf : ∀ c, F c → band lo hi (T c)) :
    swapWith F (swapWith F T lo hi) lo hi = T := by
  have hne : lo ≠ hi := by
    intro e
    have he := congrArg Fin.val e
    omega
  funext c
  by_cases hc : F c
  · let r := c.val.1
    rw [swapWith_active F _ lo hi r c rfl hc, bits_swapWith F T hstep r,
      MonotoneBitRows.exchange_twice (bits_mono F hr hstep hf r)]
    unfold bits
    rw [cellAt_rank F r c rfl hc]
    rcases hf c hc with hb | hb <;> simp [decode, hb, hne]
  · rw [swapWith_fixed _ _ _ _ _ hc, swapWith_fixed _ _ _ _ _ hc]

theorem swap_twice {n : ℕ} {p : Nat.Partition n} {T : Filling p} (hr : Rows T) (hc : Columns T)
    {lo hi : Fin n} (hstep : hi.val = lo.val + 1) : swap (swap T lo hi) lo hi = T := by
  change swapWith (free (swap T lo hi) lo hi) (swap T lo hi) lo hi = T
  rw [swap_free hc hstep]
  exact swapWith_twice _ hr hstep (fun _ h => h.1)

end BenderKnuthSwap

namespace BenderKnuthCounts

open OMA.S_mo_506584 (cells)
open BenderKnuthRows BenderKnuthPreservation BenderKnuthSwap
open scoped BigOperators

private noncomputable def rowCount {n : ℕ} {p : Nat.Partition n} (F : Mask p) (T : Filling p)
    (r : ℕ) (a : Fin n) : ℕ := by
  classical
  exact (Finset.univ.filter fun c : cells p => F c ∧ c.val.1 = r ∧ T c = a).card

private noncomputable def freeCount {n : ℕ} {p : Nat.Partition n} (F : Mask p) (T : Filling p) (a : Fin n) : ℕ := by
  classical
  exact (Finset.univ.filter fun c : cells p => F c ∧ T c = a).card

private theorem bit_spec {n : ℕ} {lo hi a : Fin n} (hne : lo ≠ hi) (ha : band lo hi a) (b : Bool) :
    decide (a = hi) = b ↔ a = decode lo hi b := by
  rcases ha with rfl | rfl <;> cases b <;> simp [decode, hne, Ne.symm hne]

theorem row_bit_count {n : ℕ} {p : Nat.Partition n} (F : Mask p) (T : Filling p)
    {lo hi : Fin n} (hne : lo ≠ hi) (hF : ∀ c, F c → band lo hi (T c)) (r : ℕ) (b : Bool) :
    (Finset.univ.filter fun j => bits F T hi r j = b).card = rowCount F T r (decode lo hi b) := by
  classical
  unfold rowCount
  apply Finset.card_bij (fun j _ => cellAt F r (rowSlots F r j))
  · intro j hj
    have hf := cellAt_free F r (rowSlots F r j)
    have hb := (Finset.mem_filter.mp hj).2
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hf, rfl, (bit_spec hne (hF _ hf) b).mp hb⟩
  · intro i _ j _ he
    apply (rowSlots F r).injective
    apply Subtype.ext
    exact congrArg (fun c : cells p => c.val.2) he
  · intro c hc
    obtain ⟨_, hF', hr, hval⟩ := Finset.mem_filter.mp hc
    let j := rank F r c hr hF'
    have hj : cellAt F r (rowSlots F r j) = c := cellAt_rank F r c hr hF'
    have hb : bits F T hi r j = b := by
      unfold bits
      rw [hj]
      exact (bit_spec hne (hF _ hF') b).mpr hval
    exact ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hb⟩, hj⟩

theorem row_swap_counts {n : ℕ} {p : Nat.Partition n} (F : Mask p) (T : Filling p)
    {lo hi : Fin n} (hstep : hi.val = lo.val + 1) (hF : ∀ c, F c → band lo hi (T c)) (r : ℕ) :
    rowCount F (swapWith F T lo hi) r lo = rowCount F T r hi ∧
    rowCount F (swapWith F T lo hi) r hi = rowCount F T r lo := by
  have hne : lo ≠ hi := by intro h; have t := congrArg Fin.val h; omega
  have beforeLow := row_bit_count F T hne hF r false
  have beforeHigh := row_bit_count F T hne hF r true
  have afterLow := row_bit_count F (swapWith F T lo hi) hne (active_band F T lo hi) r false
  have afterHigh := row_bit_count F (swapWith F T lo hi) hne (active_band F T lo hi) r true
  change MonotoneBitRows.zeros (bits F T hi r) = rowCount F T r lo at beforeLow
  change MonotoneBitRows.ones (bits F T hi r) = rowCount F T r hi at beforeHigh
  change MonotoneBitRows.zeros (bits F (swapWith F T lo hi) hi r) = rowCount F (swapWith F T lo hi) r lo at afterLow
  change MonotoneBitRows.ones (bits F (swapWith F T lo hi) hi r) = rowCount F (swapWith F T lo hi) r hi at afterHigh
  rw [bits_swapWith F T hstep r] at afterLow afterHigh
  exact ⟨afterLow.symm.trans ((MonotoneBitRows.exchange_counts _).1.trans beforeHigh),
    afterHigh.symm.trans ((MonotoneBitRows.exchange_counts _).2.trans beforeLow)⟩

theorem total_rows {n : ℕ} {p : Nat.Partition n} (F : Mask p) (T : Filling p) (a : Fin n) :
    freeCount F T a = ∑ r ∈ Finset.range n, rowCount F T r a := by
  classical
  unfold freeCount rowCount
  let S := Finset.univ.filter fun c : cells p => F c ∧ T c = a
  have into : (S : Set (cells p)).MapsTo (fun c => c.val.1) (Finset.range n : Set ℕ) := by
    intro c _
    exact (Finset.mem_product.mp (Finset.mem_filter.mp c.prop).1).1
  change S.card = _
  rw [Finset.card_eq_sum_card_fiberwise into]
  apply Finset.sum_congr rfl
  intro r _
  congr 1
  ext c
  simp [S, and_left_comm, and_comm]

theorem free_swap_counts {n : ℕ} {p : Nat.Partition n} (F : Mask p) (T : Filling p)
    {lo hi : Fin n} (hstep : hi.val = lo.val + 1) (hF : ∀ c, F c → band lo hi (T c)) :
    freeCount F (swapWith F T lo hi) lo = freeCount F T hi ∧
    freeCount F (swapWith F T lo hi) hi = freeCount F T lo := by
  simp_rw [total_rows]
  exact ⟨Finset.sum_congr rfl (fun r _ => (row_swap_counts F T hstep hF r).1),
    Finset.sum_congr rfl (fun r _ => (row_swap_counts F T hstep hF r).2)⟩

end BenderKnuthCounts

namespace BenderKnuthKostka

open OMA.S_mo_506584 (cells kostka)
open BenderKnuthRows BenderKnuthPreservation BenderKnuthSwap BenderKnuthCounts

private def entryCount {n : ℕ} {p : Nat.Partition n} (T : Filling p) (a : Fin n) : ℕ :=
  (Finset.univ.filter fun c => T c = a).card

private noncomputable def lowPairs {n : ℕ} {p : Nat.Partition n} (T : Filling p) (lo hi : Fin n) : Finset (cells p) := by
  classical
  exact Finset.univ.filter (pairedLow T lo hi)

private noncomputable def highPairs {n : ℕ} {p : Nat.Partition n} (T : Filling p) (lo hi : Fin n) : Finset (cells p) := by
  classical
  exact Finset.univ.filter (pairedHigh T lo hi)

private theorem column_injective_at_value {n : ℕ} {p : Nat.Partition n} {T : Filling p} (hc : Columns T)
    {c d : cells p} (he : c.val.2 = d.val.2) (ht : T c = T d) : c = d := by
  apply Subtype.ext
  refine Prod.ext ?_ he
  by_contra hr
  rcases lt_or_gt_of_ne hr with h | h
  · exact lt_irrefl _ (ht ▸ hc c d he h)
  · exact lt_irrefl _ (ht ▸ hc d c he.symm h)

theorem pair_counts {n : ℕ} {p : Nat.Partition n} {T : Filling p} (hc : Columns T) (lo hi : Fin n) :
    (lowPairs T lo hi).card = (highPairs T lo hi).card := by
  classical
  let col (c : cells p) := c.val.2
  have hl : Set.InjOn col (lowPairs T lo hi) := by
    intro c hc' d hd he
    have h₁ := (Finset.mem_filter.mp (show c ∈ lowPairs T lo hi from hc')).2.1
    have h₂ := (Finset.mem_filter.mp (show d ∈ lowPairs T lo hi from hd)).2.1
    exact column_injective_at_value hc he (h₁.trans h₂.symm)
  have hh : Set.InjOn col (highPairs T lo hi) := by
    intro c hc' d hd he
    have h₁ := (Finset.mem_filter.mp (show c ∈ highPairs T lo hi from hc')).2.1
    have h₂ := (Finset.mem_filter.mp (show d ∈ highPairs T lo hi from hd)).2.1
    exact column_injective_at_value hc he (h₁.trans h₂.symm)
  have himage : (lowPairs T lo hi).image col = (highPairs T lo hi).image col := by
    ext a
    constructor
    · intro h
      obtain ⟨c, hmem, he⟩ := Finset.mem_image.mp h
      obtain ⟨hlo, d, hcol, hr, hhi⟩ := (Finset.mem_filter.mp hmem).2
      exact Finset.mem_image.mpr ⟨d, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hhi, c, hcol, hr, hlo⟩,
        hcol.symm.trans he⟩
    · intro h
      obtain ⟨d, hmem, he⟩ := Finset.mem_image.mp h
      obtain ⟨hhi, c, hcol, hr, hlo⟩ := (Finset.mem_filter.mp hmem).2
      exact Finset.mem_image.mpr ⟨c, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlo, d, hcol, hr, hhi⟩,
        hcol.trans he⟩
  exact (Finset.card_image_of_injOn hl).symm.trans
    ((congrArg Finset.card himage).trans (Finset.card_image_of_injOn hh))

private theorem low_partition {n : ℕ} {p : Nat.Partition n} (T : Filling p) {lo hi : Fin n} (hne : lo ≠ hi) :
    entryCount T lo = (lowPairs T lo hi).card + freeCount (free T lo hi) T lo := by
  classical
  let A := lowPairs T lo hi
  let B := Finset.univ.filter fun c : cells p => free T lo hi c ∧ T c = lo
  have he : Finset.univ.filter (fun c : cells p => T c = lo) = A ∪ B := by
    ext c
    constructor
    · intro hc
      have hlo := (Finset.mem_filter.mp hc).2
      by_cases hp : pairedLow T lo hi c
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp⟩)
      · have hn : ¬ pairedHigh T lo hi c := fun h => hne (hlo.symm.trans h.1)
        exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨Or.inl hlo, hp, hn⟩, hlo⟩)
    · intro hc
      rcases Finset.mem_union.mp hc with h | h
      · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp h).2.1⟩
      · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp h).2.2⟩
  have hd : Disjoint A B := Finset.disjoint_left.mpr (fun _ ha hb =>
    (Finset.mem_filter.mp hb).2.1.2.1 (Finset.mem_filter.mp ha).2)
  unfold entryCount freeCount
  rw [he, Finset.card_union_of_disjoint hd]

private theorem high_partition {n : ℕ} {p : Nat.Partition n} (T : Filling p) {lo hi : Fin n} (hne : lo ≠ hi) :
    entryCount T hi = (highPairs T lo hi).card + freeCount (free T lo hi) T hi := by
  classical
  let A := highPairs T lo hi
  let B := Finset.univ.filter fun c : cells p => free T lo hi c ∧ T c = hi
  have he : Finset.univ.filter (fun c : cells p => T c = hi) = A ∪ B := by
    ext c
    constructor
    · intro hc
      have hhi := (Finset.mem_filter.mp hc).2
      by_cases hp : pairedHigh T lo hi c
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp⟩)
      · have hn : ¬ pairedLow T lo hi c := fun h => hne (h.1.symm.trans hhi)
        exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨Or.inr hhi, hn, hp⟩, hhi⟩)
    · intro hc
      rcases Finset.mem_union.mp hc with h | h
      · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp h).2.1⟩
      · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp h).2.2⟩
  have hd : Disjoint A B := Finset.disjoint_left.mpr (fun _ ha hb =>
    (Finset.mem_filter.mp hb).2.1.2.2 (Finset.mem_filter.mp ha).2)
  unfold entryCount freeCount
  rw [he, Finset.card_union_of_disjoint hd]

theorem entry_swap {n : ℕ} {p : Nat.Partition n} {T : Filling p} (hc : Columns T)
    {lo hi : Fin n} (hstep : hi.val = lo.val + 1) (a : Fin n) :
    entryCount (swap T lo hi) a = entryCount T (Equiv.swap lo hi a) := by
  classical
  let U := swap T lo hi
  let F := free T lo hi
  have hne : lo ≠ hi := by intro h; have t := congrArg Fin.val h; omega
  have hfix : ∀ c, ¬ F c → U c = T c := swapWith_fixed F T lo hi
  have hband : ∀ c, F c → band lo hi (U c) := active_band F T lo hi
  have hcounts : freeCount F U lo = freeCount F T hi ∧ freeCount F U hi = freeCount F T lo :=
    free_swap_counts F T hstep (fun _ h => h.1)
  have hfl : free U lo hi = F := swap_free hc hstep
  have hpl : lowPairs U lo hi = lowPairs T lo hi := by
    ext c
    simpa only [lowPairs, Finset.mem_filter, Finset.mem_univ, true_and] using
      (pairs_preserved (U := U) hc hstep hfix hband c).1
  have hph : highPairs U lo hi = highPairs T lo hi := by
    ext c
    simpa only [highPairs, Finset.mem_filter, Finset.mem_univ, true_and] using
      (pairs_preserved (U := U) hc hstep hfix hband c).2
  have hp := pair_counts hc lo hi
  change entryCount U a = _
  by_cases ha : a = lo
  · subst a
    rw [Equiv.swap_apply_left, low_partition U hne, high_partition T hne, hpl, hfl, hcounts.1, hp]
  · by_cases hb : a = hi
    · subst a
      rw [Equiv.swap_apply_right, high_partition U hne, low_partition T hne, hph, hfl, hcounts.2, hp]
    · rw [Equiv.swap_apply_of_ne_of_ne ha hb]
      unfold entryCount
      congr 1
      ext c
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      by_cases hf : F c
      · have hn₁ : T c ≠ a := fun h => hf.1.elim (fun q => ha (h.symm.trans q)) (fun q => hb (h.symm.trans q))
        have hn₂ : U c ≠ a := fun h => (hband c hf).elim
          (fun q => ha (h.symm.trans q)) (fun q => hb (h.symm.trans q))
        simp [hn₁, hn₂]
      · rw [show U c = T c from hfix c hf]

private noncomputable def counted {n : ℕ} (p : Nat.Partition n) (w : ℕ → ℕ) : Finset (Filling p) := by
  classical
  exact Finset.univ.filter fun T => Rows T ∧ Columns T ∧ ∀ a, entryCount T a = w a.val

theorem counted_card {n : ℕ} (p : Nat.Partition n) (w : ℕ → ℕ) : (counted p w).card = kostka p w := by
  classical
  unfold counted kostka
  apply congrArg Finset.card
  ext T
  simp [Rows, Columns, entryCount]

private theorem maps_counted {n : ℕ} {p : Nat.Partition n} {w w' : ℕ → ℕ}
    {lo hi : Fin n} (hstep : hi.val = lo.val + 1)
    (hw : ∀ a : Fin n, w' a.val = w (Equiv.swap lo hi a).val)
    {T : Filling p} (hT : T ∈ counted p w) : swap T lo hi ∈ counted p w' := by
  classical
  unfold counted at hT ⊢
  obtain ⟨_, hr, hc, hm⟩ := Finset.mem_filter.mp hT
  obtain ⟨hr', hc'⟩ := swap_semistandard hr hc hstep
  refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, hr', hc', ?_⟩
  intro a
  rw [entry_swap hc hstep a, hm, hw]

set_option maxHeartbeats 2500000 in
theorem kostka_adjacent {n : ℕ} (p : Nat.Partition n) {w w' : ℕ → ℕ}
    {lo hi : Fin n} (hstep : hi.val = lo.val + 1)
    (hw : ∀ a : Fin n, w' a.val = w (Equiv.swap lo hi a).val) : kostka p w = kostka p w' := by
  classical
  rw [← counted_card p w, ← counted_card p w']
  apply Finset.card_bij (fun T _ => swap T lo hi)
  · exact fun _ h => maps_counted hstep hw h
  · intro T hT U hU he
    unfold counted at hT hU
    obtain ⟨_, hrT, hcT, _⟩ := Finset.mem_filter.mp hT
    obtain ⟨_, hrU, hcU, _⟩ := Finset.mem_filter.mp hU
    have hs := congrArg (fun S => swap S lo hi) he
    simpa only [swap_twice hrT hcT hstep, swap_twice hrU hcU hstep] using hs
  · intro U hU
    have hw' (a : Fin n) : w a.val = w' (Equiv.swap lo hi a).val := by
      rw [hw, Equiv.swap_apply_self]
    have ht : swap U lo hi ∈ counted p w := maps_counted hstep hw' hU
    unfold counted at hU
    obtain ⟨_, hr, hc, _⟩ := Finset.mem_filter.mp hU
    exact ⟨swap U lo hi, ht, swap_twice hr hc hstep⟩

set_option maxHeartbeats 2500000 in
theorem weights_congr {n : ℕ} (p : Nat.Partition n) {w w' : ℕ → ℕ}
    (h : ∀ a : Fin n, w a.val = w' a.val) : kostka p w = kostka p w' := by
  classical
  rw [← counted_card p w, ← counted_card p w']
  apply congrArg Finset.card
  ext T
  simp only [counted, Finset.mem_filter, Finset.mem_univ, true_and]
  simp_rw [h]

set_option maxHeartbeats 2500000 in
theorem kostka_perm {n : ℕ} (p : Nat.Partition n) (s : Equiv.Perm (Fin n))
    {w w' : ℕ → ℕ} (h : ∀ a : Fin n, w' a.val = w (s a).val) : kostka p w = kostka p w' := by
  cases n with
  | zero => exact weights_congr p (fun a => Fin.elim0 a)
  | succ k =>
    let stable : Submonoid (Equiv.Perm (Fin (k+1))) := {
      carrier := fun t => ∀ q q' : ℕ → ℕ, (∀ a : Fin (k+1), q' a.val = q (t a).val) → kostka p q = kostka p q'
      one_mem' := by
        intro q q' hq
        exact weights_congr p (fun a => (hq a).symm)
      mul_mem' := by
        intro u v hu hv q q' he
        let mid (a : ℕ) := if ha : a < k+1 then q (u ⟨a, ha⟩).val else 0
        have hm (a : Fin (k+1)) : mid a.val = q (u a).val := by
          dsimp only [mid]
          rw [dif_pos a.isLt]
        have hq (a : Fin (k+1)) : q' a.val = mid (v a).val := (he a).trans (hm (v a)).symm
        exact (hu q mid hm).trans (hv mid q' hq)
    }
    have hgens : Set.range (fun i : Fin k => Equiv.swap i.castSucc i.succ) ⊆ stable := by
      rintro _ ⟨i, rfl⟩
      exact fun q q' hq => kostka_adjacent p (lo := i.castSucc) (hi := i.succ) rfl hq
    have hclosure := Submonoid.closure_le.mpr hgens
    rw [Equiv.Perm.mclosure_swap_castSucc_succ] at hclosure
    have hs : s ∈ stable := hclosure (by simp)
    exact hs w w' h

end BenderKnuthKostka

namespace KostkaShapeSymmetry

open scoped BigOperators
open OMA.S_mo_506584 (row kostka numSYT)
open KostkaCouplingChain (Word contentMultinomial mass coupled improves)
open SlotOccurrences (occurrences)

private def extendContent {n : ℕ} (q : Fin n → ℕ) (i : ℕ) : ℕ := if hi : i < n then q ⟨i, hi⟩ else 0

theorem extend_at {n : ℕ} (q : Fin n → ℕ) (i : Fin n) : extendContent q i.val = q i := by
  simp [extendContent, i.isLt]

private def hasContent {n : ℕ} (q : Fin n → ℕ) (w : Word n) : Prop := ∀ i, occurrences w i = q i

private noncomputable def shapeClass {n : ℕ} (shape : Word n → Nat.Partition n)
    (q : Fin n → ℕ) (μ : Nat.Partition n) : Finset (Word n) := by
  classical
  exact Finset.univ.filter fun w => hasContent q w ∧ shape w = μ

theorem mem_class {n : ℕ} (shape : Word n → Nat.Partition n) (q : Fin n → ℕ)
    (μ : Nat.Partition n) (w : Word n) : w ∈ shapeClass shape q μ ↔ hasContent q w ∧ shape w = μ := by
  classical
  simp [shapeClass]

private def rowSum {n : ℕ} (μ : Nat.Partition n) (r : ℕ) : ℕ := ∑ i ∈ Finset.range r, row μ i

private def ShapeCovers {n : ℕ} (shape : Word n → Nat.Partition n) : Prop :=
  ∀ w r, r ≤ n →
    (∀ mark : Fin n → Option (Fin r), CoverTransport.isCover (fun i => (w i).val) mark →
      (CoverTransport.selected mark).card ≤ rowSum (shape w) r) ∧
    ∃ mark : Fin n → Option (Fin r), CoverTransport.isCover (fun i => (w i).val) mark ∧
      (CoverTransport.selected mark).card = rowSum (shape w) r

private def ShapeCounts {n : ℕ} (shape : Word n → Nat.Partition n) : Prop :=
  ∀ q μ, (shapeClass shape q μ).card = numSYT μ * kostka μ (extendContent q)

open Classical in
theorem mass_as_content {n : ℕ} (q : Fin n → ℕ) (w : Word n) :
    mass q w = if hasContent q w then (1 : ℚ) / contentMultinomial q else 0 := by
  by_cases h : hasContent q w <;> simp [mass, hasContent, occurrences] at h ⊢

private theorem sum_on_finset {T : Type} [Fintype T] [DecidableEq T] (s : Finset T) (a : ℚ) :
    (∑ x, if x ∈ s then a else 0) = (s.card : ℚ) * a := by
  classical
  rw [← Finset.sum_filter]
  simp

private theorem reciprocal_cancel {r : ℚ} {a : ℕ} (ha : 0 < a) : (a : ℚ) * (r / a) = r := by
  have hq : (a : ℚ) ≠ 0 := by exact_mod_cast ha.ne'
  field_simp

theorem perm_coupling {n : ℕ} (shape : Word n → Nat.Partition n) (cover : ShapeCovers shape)
    (counts : ShapeCounts shape) (q : Fin n → ℕ) (s : Equiv.Perm (Fin n)) : coupled q (fun i => q (s i)) := by
  classical
  let t (i : Fin n) := q (s i)
  have hcounts (μ : Nat.Partition n) : (shapeClass shape q μ).card = (shapeClass shape t μ).card := by
    have hweights : kostka μ (extendContent q) = kostka μ (extendContent t) :=
      BenderKnuthKostka.kostka_perm μ s (by intro i; rw [extend_at, extend_at])
    rw [counts q μ, counts t μ, hweights]
  have hmasses : contentMultinomial q = contentMultinomial t := by
    unfold contentMultinomial
    rw [show (∏ i, ((t i).factorial : ℚ)) = ∏ i, ((q i).factorial : ℚ) from
      Equiv.prod_comp s (fun i => ((q i).factorial : ℚ))]
  let amount (μ : Nat.Partition n) : ℚ := ((1 : ℚ) / contentMultinomial q) / (shapeClass shape q μ).card
  let C (u v : Word n) : ℚ :=
    if hasContent q u then if v ∈ shapeClass shape t (shape u) then amount (shape u) else 0 else 0
  have hnonneg (μ : Nat.Partition n) : 0 ≤ amount μ :=
    div_nonneg (div_nonneg zero_le_one (ContentNormalization.multinomial_pos q).le) (by positivity)
  refine ⟨C, ?_, ?_, ?_, ?_⟩
  · intro u v
    dsimp only [C]
    split
    · split
      · exact hnonneg _
      · exact le_rfl
    · exact le_rfl
  · intro u
    rw [mass_as_content]
    by_cases hu : hasContent q u
    · rw [if_pos hu]
      have hpos : 0 < (shapeClass shape q (shape u)).card := Finset.card_pos.mpr
        ⟨u, (mem_class shape q _ _).mpr ⟨hu, rfl⟩⟩
      simp only [C, if_pos hu]
      rw [sum_on_finset, ← hcounts]
      exact reciprocal_cancel hpos
    · simp [C, hu]
  · intro v
    rw [mass_as_content]
    by_cases hv : hasContent t v
    · have he (u : Word n) : C u v =
          if u ∈ shapeClass shape q (shape v) then amount (shape v) else 0 := by
        by_cases hu : hasContent q u
        · by_cases hs : shape u = shape v
          · simp [C, hu, mem_class, hv, hs]
          · simp [C, hu, mem_class, hv, hs, Ne.symm hs]
        · simp [C, hu, mem_class]
      simp_rw [he]
      rw [if_pos hv, sum_on_finset, ← hmasses]
      have hpos : 0 < (shapeClass shape q (shape v)).card := by
        rw [hcounts]
        exact Finset.card_pos.mpr ⟨v, (mem_class shape t _ _).mpr ⟨hv, rfl⟩⟩
      exact reciprocal_cancel hpos
    · have ht : ¬ hasContent (fun i => q (s i)) v := hv
      simp [C, mem_class, hv, ht]
  · intro u v hp r hr mark hm
    have hs : shape u = shape v := by
      by_contra hne
      simp [C, mem_class, Ne.symm hne] at hp
    obtain ⟨mark', hv, hsize⟩ := (cover v r hr).2
    refine ⟨mark', hv, ?_⟩
    rw [hsize, ← hs]
    exact (cover u r hr).1 mark hm

end KostkaShapeSymmetry

namespace KostkaShapeMain

open scoped BigOperators
open OMA.S_mo_506584 (row Dom g multinom kostka numSYT)
open KostkaCouplingChain (Word mass contentMultinomial)
open KostkaShapeSymmetry

private def sufficient {n : ℕ} (ν : Nat.Partition n) (w : Word n) : Prop :=
  ∀ r ≤ n, ∃ mark : Fin n → Option (Fin r), CoverTransport.isCover (fun i => (w i).val) mark ∧
    rowSum ν r ≤ (CoverTransport.selected mark).card

private theorem row_large {n : ℕ} (ν : Nat.Partition n) {r : ℕ} (hr : n ≤ r) : rowSum ν r = n := by
  unfold rowSum
  have he : (∑ i ∈ Finset.range n, row ν i) = ∑ i ∈ Finset.range r, row ν i := by
    apply Finset.sum_subset (Finset.range_mono hr)
    intro i _ hi
    exact PartitionTransfers.row_zero ν (Nat.le_of_not_lt (fun hn => hi (Finset.mem_range.mpr hn)))
  rw [← he, PartitionTransfers.row_total]

theorem sufficient_iff {n : ℕ} (shape : Word n → Nat.Partition n) (covers : ShapeCovers shape)
    (ν : Nat.Partition n) (w : Word n) : sufficient ν w ↔ Dom (shape w) ν := by
  constructor
  · intro hs r
    by_cases hr : r ≤ n
    · obtain ⟨mark, hmark, hsize⟩ := hs r hr
      exact hsize.trans ((covers w r hr).1 mark hmark)
    · change rowSum ν r ≤ rowSum (shape w) r
      rw [row_large ν (Nat.le_of_lt (lt_of_not_ge hr)), row_large (shape w) (Nat.le_of_lt (lt_of_not_ge hr))]
  · intro hd r hr
    obtain ⟨mark, hmark, hsize⟩ := (covers w r hr).2
    exact ⟨mark, hmark, hsize ▸ hd r⟩

end KostkaShapeMain

namespace KnuthCover

private def inside {n : ℕ} (a b : ℕ) (i : Fin n) : Prop := a ≤ i.val ∧ i.val < b

private theorem patch_cover {n r a b : ℕ} {old new : Fin n → ℕ}
    {before after : Fin n → Option (Fin r)} {left right : Fin r → Fin r}
    (hbefore : CoverTransport.isCover old before)
    (hvalues : ∀ i, ¬inside a b i → new i = old i)
    (hleft : ∀ i c, i.val < a → after i = some c → before i = some (left c))
    (hright : ∀ i c, b ≤ i.val → after i = some c → before i = some (right c))
    (hlower : ∀ i c, inside a b i → after i = some c →
      ∃ p, inside a b p ∧ before p = some (left c) ∧ old p ≤ new i)
    (hupper : ∀ i c, inside a b i → after i = some c →
      ∃ p, inside a b p ∧ before p = some (right c) ∧ new i ≤ old p)
    (hconnect : ∀ c, left c = right c ∨ ∃ i, inside a b i ∧ after i = some c)
    (hmiddle : ∀ i j c, inside a b i → inside a b j → i < j →
      after i = some c → after j = some c → new i ≤ new j) :
    CoverTransport.isCover new after := by
  intro i j c hij hi hj
  have ho : i.val < j.val := hij
  by_cases hjleft : j.val < a
  · have hileft : i.val < a := by omega
    rw [hvalues i (fun h => by have := h.1; omega), hvalues j (fun h => by have := h.1; omega)]
    exact hbefore i j _ hij (hleft i c hileft hi) (hleft j c hjleft hj)
  by_cases hiright : b ≤ i.val
  · have hjright : b ≤ j.val := by omega
    rw [hvalues i (fun h => by have := h.2; omega), hvalues j (fun h => by have := h.2; omega)]
    exact hbefore i j _ hij (hright i c hiright hi) (hright j c hjright hj)
  by_cases hileft : i.val < a
  · have hiold := hleft i c hileft hi
    rw [hvalues i (fun h => by have := h.1; omega)]
    by_cases hjright : b ≤ j.val
    · have hjold := hright j c hjright hj
      rw [hvalues j (fun h => by have := h.2; omega)]
      rcases hconnect c with hc | ⟨k, hk, hkc⟩
      · exact hbefore i j _ hij hiold (hc.symm ▸ hjold)
      · obtain ⟨p, hp, hpc, hpk⟩ := hlower k c hk hkc
        obtain ⟨q, hq, hqc, hkq⟩ := hupper k c hk hkc
        have hip : i < p := by change i.val < p.val; have := hp.1; omega
        have hqj : q < j := by change q.val < j.val; have := hq.2; omega
        exact (hbefore i p _ hip hiold hpc).trans (hpk.trans (hkq.trans (hbefore q j _ hqj hqc hjold)))
    · have hjmid : inside a b j := ⟨by omega, by omega⟩
      obtain ⟨p, hp, hpc, hpj⟩ := hlower j c hjmid hj
      have hip : i < p := by change i.val < p.val; have := hp.1; omega
      exact (hbefore i p _ hip hiold hpc).trans hpj
  have himid : inside a b i := ⟨by omega, by omega⟩
  by_cases hjright : b ≤ j.val
  · obtain ⟨p, hp, hpc, hip⟩ := hupper i c himid hi
    have hpj : p < j := by change p.val < j.val; have := hp.2; omega
    rw [hvalues j (fun h => by have := h.2; omega)]
    exact hip.trans (hbefore p j _ hpj hpc (hright j c hjright hj))
  exact hmiddle i j c himid ⟨by omega, by omega⟩ hij hi hj

open CoverTransport (isCover selected)

private theorem selected_reindex {n r : ℕ} (before after : Fin n → Option (Fin r))
    (e : Equiv.Perm (Fin n)) (h : ∀ i, (after i).isSome = (before (e i)).isSome) :
    (selected after).card = (selected before).card := by
  apply Finset.card_bij (fun i _ => e i)
  · intro i hi
    simpa only [selected, Finset.mem_filter, Finset.mem_univ, true_and, ← h i] using hi
  · intro i _ j _ hij
    exact e.injective hij
  · intro j hj
    refine ⟨e.symm j, ?_, e.apply_symm_apply j⟩
    simp only [selected, Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
    simpa only [h, e.apply_symm_apply] using hj

private theorem adjacent_swap_inversion {n : ℕ} (a b : Fin n) (hab : b.val = a.val + 1)
    {i j : Fin n} (hij : i < j) :
    Equiv.swap a b i < Equiv.swap a b j ∨ i = a ∧ j = b := by
  change i.val < j.val at hij
  change (Equiv.swap a b i).val < (Equiv.swap a b j).val ∨ i = a ∧ j = b
  by_cases hi₁ : i = a
  · subst i
    by_cases hj₂ : j = b
    · exact Or.inr ⟨rfl, hj₂⟩
    · have hj₁ : j ≠ a := fun h => by subst j; omega
      have hjval : j.val ≠ b.val := fun h => hj₂ (Fin.ext h)
      left
      rw [Equiv.swap_apply_left, Equiv.swap_apply_of_ne_of_ne hj₁ hj₂]
      omega
  by_cases hi₂ : i = b
  · subst i
    have hj₁ : j ≠ a := fun h => by subst j; omega
    have hj₂ : j ≠ b := fun h => by subst j; omega
    left
    rw [Equiv.swap_apply_right, Equiv.swap_apply_of_ne_of_ne hj₁ hj₂]
    omega
  left
  rw [Equiv.swap_apply_of_ne_of_ne hi₁ hi₂]
  by_cases hj₁ : j = a
  · subst j
    rw [Equiv.swap_apply_left]
    omega
  by_cases hj₂ : j = b
  · subst j
    have hival : i.val ≠ a.val := fun h => hi₁ (Fin.ext h)
    rw [Equiv.swap_apply_right]
    omega
  rwa [Equiv.swap_apply_of_ne_of_ne hj₁ hj₂]

private theorem swap_cover {n r : ℕ} {w : Fin n → ℕ} {mark : Fin n → Option (Fin r)}
    (hw : isCover w mark) (a b : Fin n) (hab : b.val = a.val + 1)
    (hcross : ∀ c, mark b = some c → mark a = some c → w b ≤ w a) :
    isCover (fun i => w (Equiv.swap a b i)) (fun i => mark (Equiv.swap a b i)) := by
  intro i j c hij hi hj
  rcases adjacent_swap_inversion a b hab hij with ordered | ⟨rfl, rfl⟩
  · exact hw _ _ c ordered hi hj
  · simp only [Equiv.swap_apply_left, Equiv.swap_apply_right] at hi hj ⊢
    exact hcross c hi hj

structure Triple (n : ℕ) where
  first : Fin n
  second : Fin n
  third : Fin n
  secondNext : second.val = first.val + 1
  thirdNext : third.val = second.val + 1

namespace Triple

variable {n r : ℕ} (T : Triple n)

private theorem first_lt_second : T.first < T.second := by
  change T.first.val < T.second.val
  have := T.secondNext
  omega

private theorem second_lt_third : T.second < T.third := by
  change T.second.val < T.third.val
  have := T.thirdNext
  omega

private def window (i : Fin n) : Prop := inside T.first.val (T.third.val + 1) i

private theorem first_inside : T.window T.first := by
  change T.first.val ≤ T.first.val ∧ T.first.val < T.third.val + 1
  have h₁ := T.secondNext
  have h₂ := T.thirdNext
  omega

private theorem second_inside : T.window T.second := by
  change T.first.val ≤ T.second.val ∧ T.second.val < T.third.val + 1
  have h₁ := T.secondNext
  have h₂ := T.thirdNext
  omega

private theorem third_inside : T.window T.third := by
  change T.first.val ≤ T.third.val ∧ T.third.val < T.third.val + 1
  have h₁ := T.secondNext
  have h₂ := T.thirdNext
  omega

private theorem window_cases {i : Fin n} (hi : T.window i) :
    i = T.first ∨ i = T.second ∨ i = T.third := by
  have h₁ := T.secondNext
  have h₂ := T.thirdNext
  obtain ⟨hl, hu⟩ := hi
  simp only [Fin.ext_iff]
  omega

private def patch (mark : Fin n → Option (Fin r)) (x y z : Option (Fin r))
    (e : Equiv.Perm (Fin r)) (i : Fin n) : Option (Fin r) :=
  if i = T.first then x
  else if i = T.second then y
  else if i = T.third then z
  else if i.val < T.first.val then mark i else (mark i).map e.symm

@[simp] private theorem patch_first (mark : Fin n → Option (Fin r)) (x y z) (e) :
    T.patch mark x y z e T.first = x := by simp [patch]

@[simp] private theorem patch_second (mark : Fin n → Option (Fin r)) (x y z) (e) :
    T.patch mark x y z e T.second = y := by simp [patch, T.first_lt_second.ne']

@[simp] private theorem patch_third (mark : Fin n → Option (Fin r)) (x y z) (e) :
    T.patch mark x y z e T.third = z := by
  simp [patch, T.second_lt_third.ne', (T.first_lt_second.trans T.second_lt_third).ne']

private theorem patch_prefix (mark : Fin n → Option (Fin r)) (x y z) (e) (i : Fin n)
    (hi : i.val < T.first.val) : T.patch mark x y z e i = mark i := by
  have hout : ¬T.window i := fun h => by have := h.1; omega
  have ha : i ≠ T.first := fun h => hout (h.symm ▸ T.first_inside)
  have hb : i ≠ T.second := fun h => hout (h.symm ▸ T.second_inside)
  have hc : i ≠ T.third := fun h => hout (h.symm ▸ T.third_inside)
  simp [patch, hi, ha, hb, hc]

private theorem patch_suffix (mark : Fin n → Option (Fin r)) (x y z) (e) (i : Fin n)
    (hi : T.third.val + 1 ≤ i.val) : T.patch mark x y z e i = (mark i).map e.symm := by
  have hout : ¬T.window i := fun h => by have := h.2; omega
  have ha : i ≠ T.first := fun h => hout (h.symm ▸ T.first_inside)
  have hb : i ≠ T.second := fun h => hout (h.symm ▸ T.second_inside)
  have hc : i ≠ T.third := fun h => hout (h.symm ▸ T.third_inside)
  have hnot : ¬i.val < T.first.val := by
    have h₁ := T.secondNext
    have h₂ := T.thirdNext
    omega
  simp [patch, hnot, ha, hb, hc]

private theorem swap_outside (w : Fin n → ℕ) (i : Fin n) (hi : ¬ T.window i) :
    w (Equiv.swap T.first T.second i) = w i := by
  have ha : i ≠ T.first := fun h => hi (h.symm ▸ T.first_inside)
  have hb : i ≠ T.second := fun h => hi (h.symm ▸ T.second_inside)
  rw [Equiv.swap_apply_of_ne_of_ne ha hb]

@[simp] private theorem swap_third :
    Equiv.swap T.first T.second T.third = T.third :=
  Equiv.swap_apply_of_ne_of_ne (T.first_lt_second.trans T.second_lt_third).ne' T.second_lt_third.ne'

private theorem patch_is_cover {w : Fin n → ℕ} {mark : Fin n → Option (Fin r)}
    (hmark : isCover w mark) (e : Equiv.Perm (Fin r))
    (x y z : Option (Fin r))
    (hlower : ∀ i c, T.window i → T.patch mark x y z e i = some c →
      ∃ p, T.window p ∧ mark p = some c ∧ w p ≤ w (Equiv.swap T.first T.second i))
    (hupper : ∀ i c, T.window i → T.patch mark x y z e i = some c →
      ∃ p, T.window p ∧ mark p = some (e c) ∧ w (Equiv.swap T.first T.second i) ≤ w p)
    (hconnect : ∀ c, c = e c ∨ ∃ i, T.window i ∧ T.patch mark x y z e i = some c)
    (hinside : ∀ i j c, T.window i → T.window j → i < j →
      T.patch mark x y z e i = some c → T.patch mark x y z e j = some c →
      w (Equiv.swap T.first T.second i) ≤ w (Equiv.swap T.first T.second j)) :
    isCover (fun i => w (Equiv.swap T.first T.second i)) (T.patch mark x y z e) := by
  refine patch_cover (a := T.first.val) (b := T.third.val + 1) (left := id) (right := e)
    hmark (T.swap_outside w) ?_ ?_ hlower hupper hconnect hinside
  · intro i c hi hc
    rwa [T.patch_prefix mark _ _ _ _ i hi] at hc
  · intro i c hi hc
    rw [T.patch_suffix mark _ _ _ _ i hi] at hc
    cases hm : mark i with
    | none => simp [hm] at hc
    | some d =>
      have hd : e.symm d = c := by simpa [hm] using hc
      simp [← hd]

private theorem patch_count {mark : Fin n → Option (Fin r)} (e : Equiv.Perm (Fin r))
    (x y z : Option (Fin r)) (f : Equiv.Perm (Fin n))
    (hf : ∀ i, ¬ T.window i → f i = i)
    (hx : x.isSome = (mark (f T.first)).isSome)
    (hy : y.isSome = (mark (f T.second)).isSome)
    (hz : z.isSome = (mark (f T.third)).isSome) :
    (selected (T.patch mark x y z e)).card = (selected mark).card := by
  apply selected_reindex _ _ f
  intro i
  by_cases hi : T.window i
  · rcases T.window_cases hi with rfl | rfl | rfl
    · simpa using hx
    · simpa using hy
    · simpa using hz
  rw [hf i hi]
  by_cases hleft : i.val < T.first.val
  · rw [T.patch_prefix mark _ _ _ _ i hleft]
  have hright : T.third.val + 1 ≤ i.val := by
    by_contra! h
    exact hi ⟨by omega, h⟩
  rw [T.patch_suffix mark _ _ _ _ i hright]
  cases mark i <;> rfl

private def moveThirdToFirst : Equiv.Perm (Fin n) :=
  (Equiv.swap T.first T.second).trans (Equiv.swap T.second T.third)

@[simp] private theorem cycle_first : T.moveThirdToFirst T.first = T.third := by
  simp [moveThirdToFirst]

@[simp] private theorem cycle_second : T.moveThirdToFirst T.second = T.first := by
  simp [moveThirdToFirst, Equiv.swap_apply_of_ne_of_ne T.first_lt_second.ne
    (T.first_lt_second.trans T.second_lt_third).ne]

@[simp] private theorem cycle_third : T.moveThirdToFirst T.third = T.second := by
  simp [moveThirdToFirst]

private theorem cycle_outside (i : Fin n) (hi : ¬ T.window i) : T.moveThirdToFirst i = i := by
  have ha : i ≠ T.first := fun h => hi (h.symm ▸ T.first_inside)
  have hb : i ≠ T.second := fun h => hi (h.symm ▸ T.second_inside)
  have hc : i ≠ T.third := fun h => hi (h.symm ▸ T.third_inside)
  simp [moveThirdToFirst, Equiv.swap_apply_of_ne_of_ne ha hb, Equiv.swap_apply_of_ne_of_ne hb hc]

end Triple

private theorem repair_empty_third {n r : ℕ} (T : Triple n) {w : Fin n → ℕ}
    {mark : Fin n → Option (Fin r)} (hmark : isCover w mark)
    (hx : w T.first ≤ w T.third) (hy : w T.third < w T.second) (color : Fin r)
    (ha : mark T.first = some color) (hb : mark T.second = some color) (hc : mark T.third = none) :
    ∃ next : Fin n → Option (Fin r), isCover (fun i => w (Equiv.swap T.first T.second i)) next ∧
      (selected next).card = (selected mark).card := by
  let e := Equiv.refl (Fin r)
  let next := T.patch mark none (some color) (some color) e
  refine ⟨next, ?_, ?_⟩
  · apply T.patch_is_cover hmark
    · intro i k hi hm
      rcases T.window_cases hi with rfl | rfl | rfl
      · simp at hm
      · simp at hm
        exact ⟨T.first, T.first_inside, ha.trans (congrArg some hm), by simp⟩
      · simp at hm
        exact ⟨T.first, T.first_inside, ha.trans (congrArg some hm), by simpa using hx⟩
    · intro i k hi hm
      rcases T.window_cases hi with rfl | rfl | rfl
      · simp at hm
      · simp at hm
        exact ⟨T.second, T.second_inside, hb.trans (congrArg some hm), by simpa using hx.trans hy.le⟩
      · simp at hm
        exact ⟨T.second, T.second_inside, hb.trans (congrArg some hm), by simpa using hy.le⟩
    · exact fun k => Or.inl rfl
    · intro i j k hi hj hij hki hkj
      rcases T.window_cases hi with rfl | rfl | rfl
      · simp at hki
      · rcases T.window_cases hj with rfl | rfl | rfl
        · exact (T.first_lt_second.asymm hij).elim
        · exact (lt_irrefl _ hij).elim
        · simpa using hx
      · rcases T.window_cases hj with rfl | rfl | rfl
        · exact ((T.first_lt_second.trans T.second_lt_third).asymm hij).elim
        · exact (T.second_lt_third.asymm hij).elim
        · exact (lt_irrefl _ hij).elim
  · apply T.patch_count e _ _ _ T.moveThirdToFirst T.cycle_outside
    · simp [hc]
    · simp [ha]
    · simp [hb]

private theorem repair_used_third {n r : ℕ} (T : Triple n) {w : Fin n → ℕ}
    {mark : Fin n → Option (Fin r)} (hmark : isCover w mark)
    (hx : w T.first ≤ w T.third) (hy : w T.third < w T.second) (color other : Fin r)
    (ha : mark T.first = some color) (hb : mark T.second = some color)
    (hc : mark T.third = some other) :
    ∃ next : Fin n → Option (Fin r), isCover (fun i => w (Equiv.swap T.first T.second i)) next ∧
      (selected next).card = (selected mark).card := by
  have hne : color ≠ other := by
    rintro rfl
    exact hy.not_ge (hmark _ _ _ T.second_lt_third hb hc)
  let e := Equiv.swap color other
  let next := T.patch mark (some other) (some color) (some color) e
  refine ⟨next, ?_, ?_⟩
  · apply T.patch_is_cover hmark
    · intro i k hi hm
      rcases T.window_cases hi with rfl | rfl | rfl
      · simp at hm
        exact ⟨T.third, T.third_inside, hc.trans (congrArg some hm), by simpa using hy.le⟩
      · simp at hm
        exact ⟨T.first, T.first_inside, ha.trans (congrArg some hm), by simp⟩
      · simp at hm
        exact ⟨T.first, T.first_inside, ha.trans (congrArg some hm), by simpa using hx⟩
    · intro i k hi hm
      rcases T.window_cases hi with rfl | rfl | rfl
      · simp at hm
        subst k
        exact ⟨T.second, T.second_inside, by simpa [e] using hb, by simp⟩
      · simp at hm
        subst k
        exact ⟨T.third, T.third_inside, by simpa [e] using hc, by simpa using hx⟩
      · simp at hm
        subst k
        exact ⟨T.third, T.third_inside, by simpa [e] using hc, by simp⟩
    · intro k
      by_cases h₁ : k = color
      · subst k
        exact Or.inr ⟨T.second, T.second_inside, by simp⟩
      by_cases h₂ : k = other
      · subst k
        exact Or.inr ⟨T.first, T.first_inside, by simp⟩
      exact Or.inl (Equiv.swap_apply_of_ne_of_ne h₁ h₂).symm
    · intro i j k hi hj hij hki hkj
      rcases T.window_cases hi with rfl | rfl | rfl <;>
        rcases T.window_cases hj with rfl | rfl | rfl
      · exact (lt_irrefl _ hij).elim
      · simp at hki hkj
        exact (hne (hkj.trans hki.symm)).elim
      · simp at hki hkj
        exact (hne (hkj.trans hki.symm)).elim
      · exact (T.first_lt_second.asymm hij).elim
      · exact (lt_irrefl _ hij).elim
      · simpa using hx
      · exact ((T.first_lt_second.trans T.second_lt_third).asymm hij).elim
      · exact (T.second_lt_third.asymm hij).elim
      · exact (lt_irrefl _ hij).elim
  · apply T.patch_count e _ _ _ (Equiv.refl _) (fun _ _ => rfl)
    · simp [ha]
    · simp [hb]
    · simp [hc]

/-- The Knuth move from `x z y` to `z x y` preserves every cover size when `x ≤ y < z`. -/
theorem first_knuth {n r : ℕ} (T : Triple n) (w : Fin n → ℕ)
    (hx : w T.first ≤ w T.third) (hy : w T.third < w T.second) (k : ℕ) :
    (∃ mark : Fin n → Option (Fin r), isCover w mark ∧ (selected mark).card = k) ↔
    (∃ mark : Fin n → Option (Fin r), isCover (fun i => w (Equiv.swap T.first T.second i)) mark ∧
      (selected mark).card = k) := by
  constructor
  · rintro ⟨mark, good, count⟩
    by_cases collision : ∃ c, mark T.first = some c ∧ mark T.second = some c
    · obtain ⟨c, ha, hb⟩ := collision
      have repair : ∃ next : Fin n → Option (Fin r), isCover (fun i => w (Equiv.swap T.first T.second i)) next ∧
          (selected next).card = (selected mark).card := by
        cases hc : mark T.third with
        | none => exact repair_empty_third T good hx hy c ha hb hc
        | some d => exact repair_used_third T good hx hy c d ha hb hc
      obtain ⟨next, hnext, hnum⟩ := repair
      exact ⟨next, hnext, hnum.trans count⟩
    · let e := Equiv.swap T.first T.second
      refine ⟨fun i => mark (e i), swap_cover good T.first T.second T.secondNext ?_, ?_⟩
      · intro c hb ha
        exact (collision ⟨c, ha, hb⟩).elim
      · exact (selected_reindex mark _ e (fun _ => rfl)).trans count
  · rintro ⟨mark, good, count⟩
    let e := Equiv.swap T.first T.second
    have moved := swap_cover good T.first T.second T.secondNext
      (fun _ _ _ => by simpa using hx.trans hy.le)
    refine ⟨fun i => mark (e i), ?_, (selected_reindex mark _ e (fun _ => rfl)).trans count⟩
    simpa only [Equiv.swap_apply_self] using moved

private def complementReverse {n : ℕ} (M : ℕ) (w : Fin n → ℕ) (i : Fin n) : ℕ := M - w i.rev

private def hasSize {n : ℕ} (r k : ℕ) (w : Fin n → ℕ) : Prop :=
  ∃ mark : Fin n → Option (Fin r), isCover w mark ∧ (selected mark).card = k

private theorem reverse_sizes {n r k M : ℕ} (w : Fin n → ℕ) (hM : ∀ i, w i ≤ M) :
    hasSize r k w ↔ hasSize r k (complementReverse M w) := by
  have flip {v : Fin n → ℕ} : hasSize r k v → hasSize r k (complementReverse M v) := by
    rintro ⟨mark, hmark, hcard⟩
    refine ⟨fun i => mark i.rev, ?_, (selected_reindex mark _ Fin.revPerm (fun _ => rfl)).trans hcard⟩
    intro i j c hij hi hj
    have hrev : j.rev < i.rev := Fin.rev_lt_rev.mpr hij
    have hv := hmark j.rev i.rev c hrev hj hi
    change M - v i.rev ≤ M - v j.rev
    omega
  refine ⟨flip, fun h => ?_⟩
  have ht : complementReverse M (complementReverse M w) = w := by
    funext i
    simp only [complementReverse, Fin.rev_rev]
    have hi := hM i
    omega
  simpa only [ht] using flip h

private def Triple.reverse {n : ℕ} (T : Triple n) : Triple n :=
  ⟨T.third.rev, T.second.rev, T.first.rev, by
    have h := T.thirdNext
    have ht := T.third.isLt
    change n - (T.second.val + 1) = n - (T.third.val + 1) + 1
    omega, by
    have h := T.secondNext
    have ht := T.second.isLt
    change n - (T.first.val + 1) = n - (T.second.val + 1) + 1
    omega⟩

/-- The Knuth move from `y x z` to `y z x` preserves every cover size when `x < y ≤ z`. -/
theorem second_knuth {n r : ℕ} (T : Triple n) (w : Fin n → ℕ)
    (hx : w T.second < w T.first) (hy : w T.first ≤ w T.third) (k : ℕ) :
    (∃ mark : Fin n → Option (Fin r), isCover w mark ∧ (selected mark).card = k) ↔
    (∃ mark : Fin n → Option (Fin r), isCover (fun i => w (Equiv.swap T.second T.third i)) mark ∧
      (selected mark).card = k) := by
  let M := Finset.univ.sup w
  have hM (i : Fin n) : w i ≤ M := Finset.le_sup (Finset.mem_univ i)
  let v := complementReverse M w
  have left : v T.reverse.first ≤ v T.reverse.third := by
    simpa [v, Triple.reverse, complementReverse] using (show M - w T.third ≤ M - w T.first by omega)
  have right : v T.reverse.third < v T.reverse.second := by
    have hbound := hM T.first
    simpa [v, Triple.reverse, complementReverse] using (show M - w T.first < M - w T.second by omega)
  let w' (i : Fin n) := w (Equiv.swap T.second T.third i)
  have hchange : (fun i => v (Equiv.swap T.reverse.first T.reverse.second i)) = complementReverse M w' := by
    funext i
    have conj := congrArg (fun e : Equiv.Perm (Fin n) => e i.rev)
      (Equiv.symm_trans_swap_trans T.third.rev T.second.rev Fin.revPerm)
    simp only [Equiv.trans_apply, Fin.revPerm_symm, Fin.revPerm_apply, Fin.rev_rev] at conj
    rw [Equiv.swap_comm T.third T.second] at conj
    simp only [v, complementReverse, Triple.reverse, w', conj]
  have step : hasSize r k v ↔ hasSize r k (fun i => v (Equiv.swap T.reverse.first T.reverse.second i)) :=
    first_knuth T.reverse v left right k
  rw [hchange] at step
  exact (reverse_sizes w hM).trans (step.trans (reverse_sizes w' (fun i => hM _)).symm)

end KnuthCover

namespace KnuthRows

inductive Move : List ℕ → List ℕ → Prop
  | first (before after : List ℕ) (x y z : ℕ) (hxy : x ≤ y) (hyz : y < z) :
      Move (before ++ [x, z, y] ++ after) (before ++ [z, x, y] ++ after)
  | second (before after : List ℕ) (x y z : ℕ) (hxy : x < y) (hyz : y ≤ z) :
      Move (before ++ [y, x, z] ++ after) (before ++ [y, z, x] ++ after)

abbrev Equivalent : List ℕ → List ℕ → Prop := Relation.EqvGen Move

theorem context (before after : List ℕ) {u v : List ℕ} (h : Equivalent u v) :
    Equivalent (before ++ u ++ after) (before ++ v ++ after) := by
  induction h with
  | rel u v h =>
    cases h with
    | first p s x y z hxy hyz =>
      simpa only [List.append_assoc] using
        Relation.EqvGen.rel _ _ (Move.first (before ++ p) (s ++ after) x y z hxy hyz)
    | second p s x y z hxy hyz =>
      simpa only [List.append_assoc] using
        Relation.EqvGen.rel _ _ (Move.second (before ++ p) (s ++ after) x y z hxy hyz)
  | refl u => exact Relation.EqvGen.refl _
  | symm u v _ ih => exact Relation.EqvGen.symm _ _ ih
  | trans u v w _ _ ih₁ ih₂ => exact Relation.EqvGen.trans _ _ _ ih₁ ih₂

private theorem slide_left_across_tail {x y : ℕ} (tail : List ℕ) (hxy : x < y)
    (hsorted : (y :: tail).Pairwise (· ≤ ·)) :
    Equivalent ((y :: tail) ++ [x]) (y :: x :: tail) := by
  induction tail generalizing y with
  | nil => exact Relation.EqvGen.refl _
  | cons z tail ih =>
    obtain ⟨head_le, htail⟩ := List.pairwise_cons.mp hsorted
    have hyz : y ≤ z := head_le _ (by simp)
    have moveA := context [y] [] (ih (hxy.trans_le hyz) htail)
    have moveB := Relation.EqvGen.symm _ _
      (Relation.EqvGen.rel _ _ (Move.second [] tail x y z hxy hyz))
    exact Relation.EqvGen.trans _ _ _ (by simpa using moveA) (by simpa using moveB)

private theorem slide_right_across_prefix {x y : ℕ} (pre : List ℕ) (hxy : x < y)
    (hsorted : (pre ++ [x]).Pairwise (· ≤ ·)) :
    Equivalent (pre ++ [y, x]) (y :: (pre ++ [x])) := by
  induction pre with
  | nil => exact Relation.EqvGen.refl _
  | cons a pre ih =>
    have hsorted' : (a :: (pre ++ [x])).Pairwise (· ≤ ·) := hsorted
    obtain ⟨ha, hp⟩ := List.pairwise_cons.mp hsorted'
    have moveA := context [a] [] (ih hp)
    have moveB : Equivalent (a :: y :: (pre ++ [x])) (y :: a :: (pre ++ [x])) := by
      cases pre with
      | nil =>
        simpa using Relation.EqvGen.rel _ _ (Move.first [] [] a x y (ha _ (by simp)) hxy)
      | cons b pre =>
        have hab : a ≤ b := ha _ (by simp)
        have hbx : b ≤ x := (List.pairwise_cons.mp hp).1 _ (by simp)
        simpa using Relation.EqvGen.rel _ _ (Move.first [] (pre ++ [x]) a b y hab (hbx.trans_lt hxy))
    exact Relation.EqvGen.trans _ _ _ (by simpa using moveA) moveB

theorem bump {x y : ℕ} (pre tail : List ℕ) (hxy : x < y)
    (hpre : (pre ++ [x]).Pairwise (· ≤ ·)) (htail : (y :: tail).Pairwise (· ≤ ·)) :
    Equivalent ((pre ++ y :: tail) ++ [x]) (y :: (pre ++ x :: tail)) := by
  have left := context pre [] (slide_left_across_tail tail hxy htail)
  have right := context [] tail (slide_right_across_prefix pre hxy hpre)
  exact Relation.EqvGen.trans _ _ _ (by simpa [List.append_assoc] using left)
    (by simpa [List.append_assoc] using right)

end KnuthRows

namespace KnuthWordCover

open KnuthRows (Move Equivalent)
open CoverTransport (isCover selected)

def ofList {n : ℕ} (word : List ℕ) (i : Fin n) : ℕ := word.getD i.val 0

def realizable {n : ℕ} (word : Fin n → ℕ) (r k : ℕ) : Prop :=
  ∃ mark : Fin n → Option (Fin r), isCover word mark ∧ (selected mark).card = k

private def triple (pre tail : List ℕ) : KnuthCover.Triple (pre.length + 3 + tail.length) :=
  ⟨⟨pre.length, by omega⟩, ⟨pre.length + 1, by omega⟩, ⟨pre.length + 2, by omega⟩, rfl, rfl⟩

private theorem middle (pre tail : List ℕ) (x y z j : ℕ) (hj : j < 3) :
    (pre ++ [x,y,z] ++ tail).getD (pre.length + j) 0 = [x,y,z].getD j 0 := by
  rw [List.getD_append _ _ _ _ (by simp; omega), List.getD_append_right _ _ _ _ (by omega)]
  simp

private theorem start_value (pre tail : List ℕ) (x y z : ℕ) :
    ofList (pre ++ [x,y,z] ++ tail) (triple pre tail).first = x := by
  exact (middle pre tail x y z 0 (by decide)).trans rfl

private theorem second_value (pre tail : List ℕ) (x y z : ℕ) :
    ofList (pre ++ [x,y,z] ++ tail) (triple pre tail).second = y := by
  exact (middle pre tail x y z 1 (by decide)).trans rfl

private theorem third_value (pre tail : List ℕ) (x y z : ℕ) :
    ofList (pre ++ [x,y,z] ++ tail) (triple pre tail).third = z := by
  exact (middle pre tail x y z 2 (by decide)).trans rfl

private theorem outside_value (pre tail : List ℕ) (x y z x' y' z' : ℕ)
    (i : Fin (pre.length + 3 + tail.length)) (h : i.val < pre.length ∨ pre.length + 3 ≤ i.val) :
    ofList (pre ++ [x,y,z] ++ tail) i = ofList (pre ++ [x',y',z'] ++ tail) i := by
  unfold ofList
  rcases h with left | right
  · rw [List.getD_append (pre ++ [x,y,z]) _ _ _ (by simp; omega), List.getD_append pre _ _ _ left,
      List.getD_append (pre ++ [x',y',z']) _ _ _ (by simp; omega), List.getD_append pre _ _ _ left]
  · rw [List.getD_append_right (pre ++ [x,y,z]) _ _ _ (by simpa using right),
      List.getD_append_right (pre ++ [x',y',z']) _ _ _ (by simpa using right)]
    simp

private theorem positions (pre tail : List ℕ) (i : Fin (pre.length + 3 + tail.length)) :
    i = (triple pre tail).first ∨ i = (triple pre tail).second ∨ i = (triple pre tail).third ∨
      i.val < pre.length ∨ pre.length + 3 ≤ i.val := by
  simp only [Fin.ext_iff, triple]
  omega

private theorem first_second_ne (pre tail : List ℕ) : (triple pre tail).first ≠ (triple pre tail).second := by
  simp [Fin.ext_iff, triple]

private theorem first_third_ne (pre tail : List ℕ) : (triple pre tail).first ≠ (triple pre tail).third := by
  simp [Fin.ext_iff, triple]

private theorem second_third_ne (pre tail : List ℕ) : (triple pre tail).second ≠ (triple pre tail).third := by
  simp [Fin.ext_iff, triple]

private theorem first_toggle (pre tail : List ℕ) (x y z : ℕ) :
    (ofList (pre ++ [y,x,z] ++ tail) : Fin (pre.length + 3 + tail.length) → ℕ) =
      fun i => ofList (pre ++ [x,y,z] ++ tail) (Equiv.swap (triple pre tail).first (triple pre tail).second i) := by
  funext i
  rcases positions pre tail i with rfl | rfl | rfl | hout
  · simp only [Equiv.swap_apply_left, start_value, second_value]
  · simp only [Equiv.swap_apply_right, start_value, second_value]
  · simp only [Equiv.swap_apply_of_ne_of_ne (first_third_ne pre tail).symm (second_third_ne pre tail).symm,
      third_value]
  · have ha : i ≠ (triple pre tail).first := by
      intro h
      subst i
      change pre.length < pre.length ∨ pre.length + 3 ≤ pre.length at hout
      omega
    have hb : i ≠ (triple pre tail).second := by
      intro h
      subst i
      change pre.length + 1 < pre.length ∨ pre.length + 3 ≤ pre.length + 1 at hout
      omega
    rw [Equiv.swap_apply_of_ne_of_ne ha hb]
    exact outside_value pre tail y x z x y z i hout

private theorem second_toggle (pre tail : List ℕ) (x y z : ℕ) :
    (ofList (pre ++ [x,z,y] ++ tail) : Fin (pre.length + 3 + tail.length) → ℕ) =
      fun i => ofList (pre ++ [x,y,z] ++ tail) (Equiv.swap (triple pre tail).second (triple pre tail).third i) := by
  funext i
  rcases positions pre tail i with rfl | rfl | rfl | hout
  · simp only [Equiv.swap_apply_of_ne_of_ne (first_second_ne pre tail) (first_third_ne pre tail), start_value]
  · simp only [Equiv.swap_apply_left, second_value, third_value]
  · simp only [Equiv.swap_apply_right, second_value, third_value]
  · have hb : i ≠ (triple pre tail).second := by
      intro h
      subst i
      change pre.length + 1 < pre.length ∨ pre.length + 3 ≤ pre.length + 1 at hout
      omega
    have hc : i ≠ (triple pre tail).third := by
      intro h
      subst i
      change pre.length + 2 < pre.length ∨ pre.length + 3 ≤ pre.length + 2 at hout
      omega
    rw [Equiv.swap_apply_of_ne_of_ne hb hc]
    exact outside_value pre tail x z y x y z i hout

theorem length_eq {u v : List ℕ} (h : Equivalent u v) : u.length = v.length := by
  induction h with
  | rel _ _ h => cases h <;> simp
  | refl _ => rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans ih₂

theorem preserves {n : ℕ} {u v : List ℕ} (h : Equivalent u v) (hu : u.length = n) (r k : ℕ) :
    realizable (ofList u : Fin n → ℕ) r k ↔ realizable (ofList v : Fin n → ℕ) r k := by
  induction h with
  | rel u v h =>
    cases h with
    | first pre tail x y z hxy hyz =>
      have hn : n = pre.length + 3 + tail.length := by simp at hu; omega
      clear hu
      subst n
      rw [first_toggle pre tail x z y]
      exact KnuthCover.first_knuth (triple pre tail) _
        (by simpa only [start_value, third_value] using hxy)
        (by simpa only [third_value, second_value] using hyz) k
    | second pre tail x y z hxy hyz =>
      have hn : n = pre.length + 3 + tail.length := by simp at hu; omega
      clear hu
      subst n
      rw [second_toggle pre tail y x z]
      exact KnuthCover.second_knuth (triple pre tail) _
        (by simpa only [second_value, start_value] using hxy)
        (by simpa only [start_value, third_value] using hyz) k
  | refl u => rfl
  | symm u v h ih => exact (ih ((length_eq h).trans hu)).symm
  | trans u v w h₁ _ ih₁ ih₂ => exact (ih₁ hu).trans (ih₂ ((length_eq h₁).symm.trans hu))

end KnuthWordCover

namespace RowInsertion

open KnuthRows (Equivalent context bump)

def insertRow (x : ℕ) : List ℕ → Option ℕ × List ℕ
  | [] => (none, [x])
  | a :: tail => if x < a then (some a, x :: tail) else
      let next := insertRow x tail
      (next.1, a :: next.2)

theorem row_split (x : ℕ) (R : List ℕ) :
    match insertRow x R with
    | (none, new) => new = R ++ [x] ∧ ∀ a ∈ R, a ≤ x
    | (some y, new) => ∃ pre tail, R = pre ++ y :: tail ∧ new = pre ++ x :: tail ∧
        x < y ∧ ∀ a ∈ pre, a ≤ x := by
  induction R with
  | nil => simp [insertRow]
  | cons a R ih =>
    by_cases hx : x < a
    · simp only [insertRow, if_pos hx]
      exact ⟨[], R, rfl, rfl, hx, by simp⟩
    simp only [insertRow, if_neg hx]
    generalize heq : insertRow x R = result at ih ⊢
    obtain ⟨b, new⟩ := result
    cases b with
    | none =>
      obtain ⟨he, hbound⟩ := ih
      refine ⟨congrArg (List.cons a) he, ?_⟩
      intro z hz
      rcases List.mem_cons.mp hz with rfl | hz
      · exact Nat.le_of_not_gt hx
      · exact hbound z hz
    | some y =>
      obtain ⟨pre, tail, hR, hnew, hxy, hbound⟩ := ih
      refine ⟨a :: pre, tail, congrArg (List.cons a) hR, congrArg (List.cons a) hnew, hxy, ?_⟩
      intro z hz
      rcases List.mem_cons.mp hz with rfl | hz
      · exact Nat.le_of_not_gt hx
      · exact hbound z hz

private theorem sorted_append_singleton {R : List ℕ} {x : ℕ}
    (hR : R.Pairwise (· ≤ ·)) (hx : ∀ a ∈ R, a ≤ x) : (R ++ [x]).Pairwise (· ≤ ·) := by
  rw [List.pairwise_append]
  exact ⟨hR, by simp, by simpa using hx⟩

theorem row_sorted {x : ℕ} {R : List ℕ} (hR : R.Pairwise (· ≤ ·)) :
    (insertRow x R).2.Pairwise (· ≤ ·) := by
  have hs := row_split x R
  generalize heq : insertRow x R = result at hs ⊢
  obtain ⟨b, new⟩ := result
  cases b with
  | none =>
    obtain ⟨he, hbound⟩ := hs
    simpa only [he] using sorted_append_singleton hR hbound
  | some y =>
    obtain ⟨pre, tail, hr, hn, hxy, hbound⟩ := hs
    rw [hr, List.pairwise_append] at hR
    have tailSorted := (List.pairwise_cons.mp hR.2.1).2
    have hy := (List.pairwise_cons.mp hR.2.1).1
    change new.Pairwise (· ≤ ·)
    rw [hn, List.pairwise_append, List.pairwise_cons]
    refine ⟨hR.1, ⟨fun a ha => hxy.le.trans (hy a ha), tailSorted⟩, ?_⟩
    intro a ha b hb
    have hax := hbound a ha
    rcases List.mem_cons.mp hb with rfl | hb
    · exact hax
    · exact hax.trans (hxy.le.trans (hy b hb))

theorem row_equiv {x : ℕ} {R : List ℕ} (hR : R.Pairwise (· ≤ ·)) :
    Equivalent (R ++ [x]) ((insertRow x R).1.toList ++ (insertRow x R).2) := by
  have hs := row_split x R
  generalize heq : insertRow x R = result at hs ⊢
  obtain ⟨b, new⟩ := result
  cases b with
  | none =>
    obtain ⟨he, _⟩ := hs
    simpa [he] using (show Equivalent (R ++ [x]) (R ++ [x]) from Relation.EqvGen.refl _)
  | some y =>
    obtain ⟨pre, tail, hr, hn, hxy, hbound⟩ := hs
    have hR' := List.pairwise_append.mp (hr ▸ hR)
    simpa [hr, hn] using bump pre tail hxy (sorted_append_singleton hR'.1 hbound) hR'.2.1

def insert (x : ℕ) : List (List ℕ) → List (List ℕ)
  | [] => [[x]]
  | R :: rest => let next := insertRow x R
      next.2 :: match next.1 with
      | none => rest
      | some y => insert y rest

def reading (rows : List (List ℕ)) : List ℕ := rows.reverse.flatten

@[simp] theorem reading_cons (R : List ℕ) (rest : List (List ℕ)) :
    reading (R :: rest) = reading rest ++ R := by
  simp [reading]

theorem reading_equiv (x : ℕ) (rows : List (List ℕ)) (sorted : ∀ R ∈ rows, R.Pairwise (· ≤ ·)) :
    Equivalent (reading rows ++ [x]) (reading (insert x rows)) := by
  induction rows generalizing x with
  | nil =>
    simpa [reading, insert] using (show Equivalent [x] [x] from Relation.EqvGen.refl _)
  | cons row rest ih =>
    have hsorted := sorted row (by simp)
    have tail_sorted (R) (hR : R ∈ rest) := sorted R (List.mem_cons_of_mem row hR)
    have hmove := context (reading rest) [] (row_equiv (x := x) hsorted)
    cases h : insertRow x row with
    | mk choice new =>
      rw [h] at hmove
      cases choice with
      | none => simpa [insert, h, List.append_assoc] using hmove
      | some y =>
        have next := context [] new (ih y tail_sorted)
        apply Relation.EqvGen.trans _ (reading rest ++ [y] ++ new) _
        · simpa [List.append_assoc] using hmove
        · simpa [insert, h] using next

end RowInsertion

namespace InsertionTableau

open RowInsertion (insertRow row_split row_sorted insert)

def Above (upper lower : List ℕ) : Prop :=
  lower.length ≤ upper.length ∧ ∀ j < lower.length, upper.getD j 0 < lower.getD j 0

private theorem above_nil (row : List ℕ) : Above row [] := by simp [Above]

inductive Semistandard : List (List ℕ) → Prop
  | nil : Semistandard []
  | cons {row : List ℕ} {rest : List (List ℕ)} (hne : row ≠ [])
      (sorted : row.Pairwise (· ≤ ·)) (tail : Semistandard rest)
      (above : Above row (rest.headD [])) : Semistandard (row :: rest)

theorem getD_prefix (pre rest : List ℕ) {j : ℕ} (hj : j < pre.length) :
    (pre ++ rest).getD j 0 = pre.getD j 0 := List.getD_append _ _ _ _ hj

theorem getD_middle (pre rest : List ℕ) (y : ℕ) :
    (pre ++ y :: rest).getD pre.length 0 = y := by
  rw [List.getD_append_right _ _ _ _ le_rfl]
  simp

theorem getD_after (pre rest : List ℕ) (y : ℕ) {j : ℕ} (hj : pre.length < j) :
    (pre ++ y :: rest).getD j 0 = rest.getD (j - pre.length - 1) 0 := by
  rw [List.getD_append_right _ _ _ _ hj.le]
  have hpos : 0 < j - pre.length := by omega
  obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero hpos.ne'
  rw [hk]
  simp

theorem getD_mem {row : List ℕ} {j : ℕ} (hj : j < row.length) : row.getD j 0 ∈ row := by
  rw [List.getD_eq_getElem row 0 hj]
  exact List.getElem_mem _

theorem replace_same (pre rest : List ℕ) (x y : ℕ) {j : ℕ} (hj : j ≠ pre.length) :
    (pre ++ x :: rest).getD j 0 = (pre ++ y :: rest).getD j 0 := by
  rcases lt_or_gt_of_ne hj with hlt | hgt
  · rw [getD_prefix _ _ hlt, getD_prefix _ _ hlt]
  · rw [getD_after _ _ _ hgt, getD_after _ _ _ hgt]

theorem replace_le (pre rest : List ℕ) {x y : ℕ} (hxy : x ≤ y) (j : ℕ) :
    (pre ++ x :: rest).getD j 0 ≤ (pre ++ y :: rest).getD j 0 := by
  by_cases hj : j = pre.length
  · rw [hj, getD_middle, getD_middle]
    exact hxy
  · rw [replace_same pre rest x y hj]

private theorem getD_patch_le (pre rest : List ℕ) {x : ℕ} (hpre : ∀ a ∈ pre, a ≤ x)
    {j : ℕ} (hj : j ≤ pre.length) : (pre ++ x :: rest).getD j 0 ≤ x := by
  rcases lt_or_eq_of_le hj with hlt | heq
  · rw [getD_prefix _ _ hlt]
    exact hpre _ (getD_mem hlt)
  · rw [heq, getD_middle]

private theorem append_above {row lower : List ℕ} {x : ℕ} (left : Above row lower) :
    Above (row ++ [x]) lower := by
  obtain ⟨hlen, hlt⟩ := left
  refine ⟨by simpa using hlen.trans (Nat.le_succ row.length), ?_⟩
  intro j hj
  rw [getD_prefix _ _ (hj.trans_le hlen)]
  exact hlt j hj

theorem bump_above (pre tail lower : List ℕ) {x y : ℕ} (hxy : x < y)
    (hpre : ∀ a ∈ pre, a ≤ x) (old : Above (pre ++ y :: tail) lower) :
    Above (pre ++ x :: tail) (insertRow y lower).2 := by
  have crossing {j : ℕ} (hj : j = pre.length) (hjl : j < lower.length) :
      y < lower.getD j 0 := by
    subst j
    simpa only [getD_middle] using old.2 _ hjl
  have change_le j := replace_le pre tail hxy.le j
  have hsplit := row_split y lower
  generalize heq : insertRow y lower = result at hsplit ⊢
  obtain ⟨choice, new⟩ := result
  cases choice with
  | none =>
    obtain ⟨hnew, hall⟩ := hsplit
    have hlen : lower.length ≤ pre.length := by
      by_contra! above
      exact (crossing rfl above).not_ge (hall _ (getD_mem above))
    change Above (pre ++ x :: tail) new
    rw [hnew]
    refine ⟨by simp only [List.length_append, List.length_cons, List.length_nil]; omega, ?_⟩
    intro j hj
    have hj' : j < lower.length + 1 := by simpa using hj
    rcases lt_or_eq_of_le (show j ≤ lower.length by omega) with hlt | rfl
    · rw [getD_prefix _ _ hlt]
      exact (change_le j).trans_lt (old.2 j hlt)
    · have hpoint : (lower ++ [y]).getD lower.length 0 = y := getD_middle lower [] y
      rw [hpoint]
      exact (getD_patch_le pre tail hpre hlen).trans_lt hxy
  | some z =>
    obtain ⟨loPre, loTail, hold, hnew, _, hlow⟩ := hsplit
    have hloLen : loPre.length ≤ pre.length := by
      by_contra! habove
      have hk : pre.length < lower.length := by
        rw [hold]
        simp only [List.length_append, List.length_cons]
        omega
      have hlarge := crossing rfl hk
      rw [hold, getD_prefix _ _ habove] at hlarge
      exact hlarge.not_ge (hlow _ (getD_mem habove))
    change Above (pre ++ x :: tail) new
    have hsame : new.length = lower.length := by rw [hnew, hold]; simp
    refine ⟨hsame.trans_le (old.1.trans_eq (by simp)), ?_⟩
    intro j hj
    by_cases hj' : j = loPre.length
    · rw [hnew, hj', getD_middle]
      exact (getD_patch_le pre tail hpre hloLen).trans_lt hxy
    · have hget : new.getD j 0 = lower.getD j 0 := by
        rw [hnew, hold, replace_same loPre loTail y z hj']
      rw [hget]
      exact (change_le j).trans_lt (old.2 j (hsame ▸ hj))

private theorem row_nonempty (x : ℕ) (R : List ℕ) : (insertRow x R).2 ≠ [] := by
  have h := row_split x R
  generalize heq : insertRow x R = result at h ⊢
  rcases result with ⟨choice, new⟩
  cases choice with
  | none => obtain ⟨hnew, _⟩ := h; simp [hnew]
  | some y => obtain ⟨pre, tail, _, hnew, _⟩ := h; simp [hnew]

private theorem insert_head (x : ℕ) (rows : List (List ℕ)) :
    (insert x rows).headD [] = (insertRow x (rows.headD [])).2 := by
  cases rows <;> rfl

theorem insertion {rows : List (List ℕ)} (good : Semistandard rows) (x : ℕ) :
    Semistandard (insert x rows) := by
  induction good generalizing x with
  | nil =>
    exact Semistandard.cons (by simp) (by simp) Semistandard.nil (above_nil _)
  | @cons row rest _ sorted tail hAbove ih =>
    have sortedNew := row_sorted (x := x) sorted
    have hnonempty := row_nonempty x row
    have hsplit := row_split x row
    cases heq : insertRow x row with
    | mk choice new =>
      rw [heq] at sortedNew hnonempty hsplit
      cases choice with
      | none =>
        obtain ⟨hnew, _⟩ := hsplit
        have hnewAbove : Above new (rest.headD []) := hnew.symm ▸ append_above hAbove
        simpa only [RowInsertion.insert, heq] using Semistandard.cons hnonempty sortedNew tail hnewAbove
      | some y =>
        obtain ⟨pre, remaining, hrow, hnew, hxy, hpre⟩ := hsplit
        have hnext : Above new ((insert y rest).headD []) := by
          rw [insert_head, hnew]
          exact bump_above pre remaining (rest.headD []) hxy hpre (hrow ▸ hAbove)
        simpa only [RowInsertion.insert, heq] using Semistandard.cons hnonempty sortedNew (ih y) hnext

end InsertionTableau

namespace TableauCover

open scoped BigOperators
open OMA.S_mo_506584 (cells row)
open BenderKnuthRows (cells_downward)
open CoverTransport (isCover selected)

private def top {n : ℕ} (p : Nat.Partition n) (r : ℕ) : Finset (ℕ × ℕ) :=
  (cells p).filter (fun c => c.1 < r)

private theorem row_le {n : ℕ} (p : Nat.Partition n) (i : ℕ) : row p i ≤ n := by
  unfold row
  exact (Finset.card_filter_le _ _).trans_eq (by simp [Nat.card_Icc])

private theorem row_fiber {n r : ℕ} (p : Nat.Partition n) {i : ℕ} (hi : i < r) (hr : r ≤ n) :
    ((top p r).filter (fun c => c.1 = i)).card = row p i := by
  rw [← Finset.card_range (row p i)]
  apply Finset.card_bij (fun c _ => c.2)
  · intro c hc
    have hbound := (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hc).1).1).2
    rw [(Finset.mem_filter.mp hc).2] at hbound
    exact Finset.mem_range.mpr hbound
  · intro c hc d hd h
    exact Prod.ext ((Finset.mem_filter.mp hc).2.trans (Finset.mem_filter.mp hd).2.symm) h
  · intro j hj
    have hjrow := Finset.mem_range.mp hj
    have hc : (i,j) ∈ cells p := Finset.mem_filter.mpr
      ⟨Finset.mem_product.mpr ⟨Finset.mem_range.mpr (hi.trans_le hr),
        Finset.mem_range.mpr (hjrow.trans_le (row_le p i))⟩, hjrow⟩
    exact ⟨(i,j), Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨hc, hi⟩, rfl⟩, rfl⟩

private theorem top_card {n r : ℕ} (p : Nat.Partition n) (hr : r ≤ n) :
    (top p r).card = ∑ i ∈ Finset.range r, row p i := by
  have hm : ((top p r : Finset (ℕ × ℕ)) : Set (ℕ × ℕ)).MapsTo Prod.fst (Finset.range r) := by
    intro x hx
    exact Finset.mem_range.mpr (Finset.mem_filter.mp hx).2
  calc
    _ = ∑ x ∈ top p r, (1 : ℕ) := by simp
    _ = ∑ i ∈ Finset.range r, ∑ x ∈ (top p r).filter (fun c => c.1 = i), (1 : ℕ) :=
      (Finset.sum_fiberwise_of_maps_to hm (fun _ => 1)).symm
    _ = _ := by
      apply Finset.sum_congr rfl
      intro i hi
      simpa using row_fiber p (Finset.mem_range.mp hi) hr

private theorem mark_iff {n r : ℕ} (mark : Fin n → Option (Fin r)) (i : Fin n) :
    i ∈ selected mark ↔ ∃ c : Fin r, mark i = some c := by
  cases h : mark i <;> simp [selected, h]

/-- The bottom-to-top, left-to-right row reading has the expected maximum cover sizes. -/
theorem row_word {n : ℕ} (p : Nat.Partition n) (T : (cells p) → ℕ)
    (hrow : ∀ c d : cells p, c.val.1 = d.val.1 → c.val.2 ≤ d.val.2 → T c ≤ T d)
    (hcol : ∀ c d : cells p, c.val.2 = d.val.2 → c.val.1 < d.val.1 → T c < T d)
    (read : Fin n ≃ (cells p))
    (hread : ∀ i j : Fin n, i < j →
      (read j).val.1 < (read i).val.1 ∨
        (read i).val.1 = (read j).val.1 ∧ (read i).val.2 < (read j).val.2)
    (r : ℕ) (hr : r ≤ n) :
    (∀ mark : Fin n → Option (Fin r), isCover (fun i => T (read i)) mark →
      (selected mark).card ≤ ∑ i ∈ Finset.range r, row p i) ∧
    ∃ mark : Fin n → Option (Fin r), isCover (fun i => T (read i)) mark ∧
      (selected mark).card = ∑ i ∈ Finset.range r, row p i := by
  classical
  let rowOf (i : Fin n) := (read i).val.1
  let colOf (i : Fin n) := (read i).val.2
  have coord_inj {i j : Fin n} (h₁ : rowOf i = rowOf j) (h₂ : colOf i = colOf j) : i = j :=
    read.injective (Subtype.ext (Prod.ext h₁ h₂))
  rw [← top_card p hr]
  constructor
  · intro mark hmark
    let S := selected mark
    let column (i : Fin n) := S.filter (fun j => colOf j = colOf i)
    let earlier (i : Fin n) := (column i).filter (fun j => rowOf j < rowOf i)
    have row_bound i : (earlier i).card ≤ rowOf i := by
      rw [← Finset.card_range (rowOf i)]
      apply Finset.card_le_card_of_injOn rowOf
      · intro j hj
        exact Finset.mem_range.mpr (Finset.mem_filter.mp hj).2
      · intro j hj k hk h
        exact coord_inj h ((Finset.mem_filter.mp (Finset.mem_filter.mp hj).1).2.trans
          (Finset.mem_filter.mp (Finset.mem_filter.mp hk).1).2.symm)
    have color_bound i : (column i).card ≤ r := by
      let colors : Finset (Option (Fin r)) := Finset.univ.image some
      have hc : colors.card = r := by
        simp [colors, Finset.card_image_of_injective _ (Option.some_injective (Fin r))]
      rw [← hc]
      apply Finset.card_le_card_of_injOn mark
      · intro j hj
        obtain ⟨c, hc⟩ := (mark_iff mark j).mp (Finset.mem_filter.mp hj).1
        exact Finset.mem_image.mpr ⟨c, Finset.mem_univ _, hc.symm⟩
      have increasing_conflict {j k : Fin n} (hjk : j < k)
          (hcolEq : colOf j = colOf k) (hsame : mark j = mark k) (hj : j ∈ S) : False := by
        obtain ⟨c, hc⟩ := (mark_iff mark j).mp hj
        have hvalues := hmark j k c hjk hc (hsame.symm.trans hc)
        rcases hread j k hjk with hdown | ⟨_, hle⟩
        · exact (hcol (read k) (read j) hcolEq.symm hdown).not_ge hvalues
        · change colOf j < colOf k at hle
          exact (hle.ne hcolEq).elim
      intro j hj k hk h
      have hcolEq := (Finset.mem_filter.mp hj).2.trans (Finset.mem_filter.mp hk).2.symm
      rcases lt_trichotomy j k with hlt | heq | hgt
      · exact (increasing_conflict hlt hcolEq h (Finset.mem_filter.mp hj).1).elim
      · exact heq
      · exact (increasing_conflict hgt hcolEq.symm h.symm (Finset.mem_filter.mp hk).1).elim
    have earlier_lt {i : Fin n} (hi : i ∈ S) : (earlier i).card < r := by
      apply lt_of_lt_of_le _ (color_bound i)
      apply Finset.card_lt_card
      apply (Finset.ssubset_iff_of_subset (Finset.filter_subset _ _)).mpr
      exact ⟨i, Finset.mem_filter.mpr ⟨hi, rfl⟩, fun hm => (Finset.mem_filter.mp hm).2.false⟩
    have rank_strict {i j : Fin n} (hi : i ∈ S) (hc : colOf i = colOf j)
        (hij : rowOf i < rowOf j) : (earlier i).card < (earlier j).card := by
      have hsubset : earlier i ⊆ earlier j := by
        intro k hk
        have ⟨hkcol, hkrow⟩ := Finset.mem_filter.mp hk
        have ⟨hkS, hkeq⟩ := Finset.mem_filter.mp hkcol
        exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨hkS, hkeq.trans hc⟩, hkrow.trans hij⟩
      apply Finset.card_lt_card ((Finset.ssubset_iff_of_subset hsubset).mpr ?_)
      exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨hi, hc⟩, hij⟩,
        fun hm => (Finset.mem_filter.mp hm).2.false⟩
    apply Finset.card_le_card_of_injOn (fun i => ((earlier i).card, colOf i))
    · intro i hi
      exact Finset.mem_filter.mpr
        ⟨cells_downward (read i).prop (row_bound i) le_rfl, earlier_lt hi⟩
    · intro i hi j hj h
      have he := congrArg Prod.fst h
      have hc := congrArg Prod.snd h
      rcases lt_trichotomy (rowOf i) (rowOf j) with hlt | heq | hgt
      · exact ((rank_strict hi hc hlt).ne he).elim
      · exact coord_inj heq hc
      · exact ((rank_strict hj hc.symm hgt).ne he.symm).elim
  · let mark (i : Fin n) : Option (Fin r) := if hi : rowOf i < r then some ⟨rowOf i, hi⟩ else none
    have marked {i : Fin n} {c : Fin r} (hi : mark i = some c) : rowOf i = c.val := by
      unfold mark at hi
      split at hi
      · exact congrArg Fin.val (Option.some.inj hi)
      · contradiction
    have marked_iff (i : Fin n) : i ∈ selected mark ↔ rowOf i < r := by
      rw [mark_iff]
      by_cases hi : rowOf i < r <;> simp [mark, hi]
    refine ⟨mark, ?_, ?_⟩
    · intro i j c hij hi hj
      have hsame := (marked hi).trans (marked hj).symm
      rcases hread i j hij with hdown | ⟨_, col_lt⟩
      · exact (hdown.ne hsame.symm).elim
      · exact hrow (read i) (read j) hsame col_lt.le
    · apply Finset.card_bij (fun i _ => (read i).val)
      · intro i hi
        exact Finset.mem_filter.mpr ⟨(read i).prop, (marked_iff i).mp hi⟩
      · intro i _ j _ hij
        exact read.injective (Subtype.ext hij)
      · intro c hc
        let d : cells p := ⟨c, (Finset.mem_filter.mp hc).1⟩
        refine ⟨read.symm d, (marked_iff _).mpr ?_, congrArg Subtype.val (read.apply_symm_apply d)⟩
        simp only [rowOf, read.apply_symm_apply]
        exact (Finset.mem_filter.mp hc).2

end TableauCover

namespace TableauLayout

open RowInsertion (reading)
open InsertionTableau (Above Semistandard)
open OMA.S_mo_506584 (row cells)

private theorem above_trans {u v w : List ℕ} (uv : Above u v) (vw : Above v w) : Above u w := by
  refine ⟨vw.1.trans uv.1, fun j hj => ?_⟩
  exact (uv.2 j (hj.trans_le vw.1)).trans (vw.2 j hj)

theorem above_at {rows : List (List ℕ)} (good : Semistandard rows) {i j : ℕ}
    (hij : i < j) (hj : j < rows.length) : Above (rows.getD i []) (rows.getD j []) := by
  induction good generalizing i j with
  | nil => simp at hj
  | @cons R rest _ _ ht habove ih =>
    cases j with
    | zero => simp at hij
    | succ j =>
      have hJ : j < rest.length := by simpa using hj
      cases i with
      | zero =>
        change Above R (rest.getD j [])
        cases j with
        | zero =>
          cases rest <;> exact habove
        | succ j =>
          have htail := ih (i := 0) (j := j + 1) (by omega) hJ
          have head_eq : rest.headD [] = rest.getD 0 [] := by cases rest <;> rfl
          exact above_trans (head_eq ▸ habove) htail
      | succ i =>
        change Above (rest.getD i []) (rest.getD j [])
        exact ih (by omega) hJ

theorem row_nonempty {rows : List (List ℕ)} (good : Semistandard rows) {R : List ℕ}
    (hR : R ∈ rows) : R ≠ [] := by
  induction good with
  | nil => simp at hR
  | @cons row tail hne _ _ _ ih =>
    rcases List.mem_cons.mp hR with rfl | ht
    · exact hne
    · exact ih ht

theorem rows_sorted {rows : List (List ℕ)} (good : Semistandard rows) {R : List ℕ}
    (hR : R ∈ rows) : R.Pairwise (· ≤ ·) := by
  induction good with
  | nil => simp at hR
  | @cons row tail _ hsort _ _ ih =>
    rcases List.mem_cons.mp hR with rfl | ht
    · exact hsort
    · exact ih ht

theorem lengths_sorted {rows : List (List ℕ)} (good : Semistandard rows) :
    (rows.map List.length).Pairwise (· ≥ ·) := by
  rw [List.pairwise_iff_getElem]
  intro i j hi hj hij
  have hj' : j < rows.length := by simpa using hj
  have h := (above_at good hij hj').1
  simpa only [List.getElem_map, List.getD_eq_getElem rows [] (hij.trans hj'),
    List.getD_eq_getElem rows [] hj'] using h

private theorem getD_le_all (L : List ℕ) {a : ℕ} (h : ∀ x ∈ L, x ≤ a) (i : ℕ) : L.getD i 0 ≤ a := by
  by_cases hi : i < L.length
  · rw [List.getD_eq_getElem L 0 hi]
    exact h _ (List.getElem_mem _)
  · rw [List.getD_eq_default L 0 (Nat.le_of_not_gt hi)]
    exact Nat.zero_le _

theorem threshold {L : List ℕ} (sorted : L.Pairwise (· ≥ ·)) {j : ℕ} (hj : 0 < j) (i : ℕ) :
    i < (L.filter (fun a => decide (j ≤ a))).length ↔ j ≤ L.getD i 0 := by
  induction L generalizing i with
  | nil => simp [hj.not_ge]
  | cons a L ih =>
    obtain ⟨hhead, htail⟩ := List.pairwise_cons.mp sorted
    by_cases ha : j ≤ a
    · cases i with
      | zero => simp [ha]
      | succ i => simpa [ha] using ih htail i
    · have hn : L.filter (fun k => decide (j ≤ k)) = [] := by
        apply List.filter_eq_nil_iff.mpr
        intro b hb
        have hlt : b < j := (hhead b hb).trans_lt (Nat.lt_of_not_ge ha)
        simpa using hlt
      have hvalue : (a :: L).getD i 0 ≤ a := getD_le_all _ (by
        intro b hb
        rcases List.mem_cons.mp hb with rfl | hb
        · rfl
        · exact hhead b hb) i
      have hv : ¬ j ≤ (a :: L).getD i 0 := fun h => ha (h.trans hvalue)
      have hfilter : (a :: L).filter (fun k => decide (j ≤ k)) = [] := by simp [ha, hn]
      rw [hfilter]
      simp only [List.length_nil, Nat.not_lt_zero, false_iff]
      exact hv

private theorem reading_length (rows : List (List ℕ)) :
    (reading rows).length = (rows.map List.length).sum := by
  induction rows with
  | nil => rfl
  | cons R rest ih => simp [ih, Nat.add_comm]

def partition {n : ℕ} (rows : List (List ℕ)) (good : Semistandard rows) (size : (reading rows).length = n) :
    Nat.Partition n where
  parts := ↑(rows.map List.length)
  parts_pos := by
    intro j hj
    obtain ⟨R, hR, rfl⟩ := List.mem_map.mp (by simpa using hj)
    exact List.length_pos_iff.mpr (row_nonempty good hR)
  parts_sum := by simpa using (reading_length rows).symm.trans size

theorem row_eq {n : ℕ} (rows : List (List ℕ)) (good : Semistandard rows) (size : (reading rows).length = n)
    (i : ℕ) : row (partition rows good size) i = (rows.map List.length).getD i 0 := by
  let p := partition rows good size
  let a := (rows.map List.length).getD i 0
  have hn : a ≤ n := by
    by_cases hi : i < (rows.map List.length).length
    · have hmem : a ∈ p.parts := by
        change (rows.map List.length).getD i 0 ∈ (↑(rows.map List.length) : Multiset ℕ)
        rw [Multiset.mem_coe, List.getD_eq_getElem _ _ hi]
        exact List.getElem_mem _
      exact p.le_of_mem_parts hmem
    · change (rows.map List.length).getD i 0 ≤ n
      rw [List.getD_eq_default _ _ (Nat.le_of_not_gt hi)]
      exact Nat.zero_le _
  have hshape : ((Finset.Icc 1 n).filter (fun j => i < (p.parts.filter (fun x => j ≤ x)).card)) =
      Finset.Icc 1 a := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_Icc]
    have hcount : (p.parts.filter (fun x => j ≤ x)).card =
        ((rows.map List.length).filter (fun x => decide (j ≤ x))).length := by
      rfl
    rw [hcount]
    constructor
    · rintro ⟨⟨hj, _⟩, h⟩
      exact ⟨hj, (threshold (lengths_sorted good) hj i).mp h⟩
    · rintro ⟨hj, hja⟩
      exact ⟨⟨hj, hja.trans hn⟩, (threshold (lengths_sorted good) hj i).mpr hja⟩
  change (Finset.filter _ _).card = a
  rw [hshape]
  simp [Nat.card_Icc]

def layout : List (List ℕ) → List (ℕ × ℕ)
  | [] => []
  | R :: rest => (layout rest).map (fun c => (c.1 + 1, c.2)) ++ (List.range R.length).map (fun j => (0, j))

theorem layout_length (rows : List (List ℕ)) : (layout rows).length = (reading rows).length := by
  induction rows with
  | nil => rfl
  | cons R rest ih => simp [layout, ih]

theorem mem_layout (rows : List (List ℕ)) (i j : ℕ) :
    (i, j) ∈ layout rows ↔ j < (rows.map List.length).getD i 0 := by
  induction rows generalizing i with
  | nil => simp [layout]
  | cons R rest ih =>
    cases i with
    | zero =>
      simp [layout, List.mem_map]
    | succ i =>
      simp [layout, List.mem_map, ih]

private def ReadsBefore (a b : ℕ × ℕ) : Prop := b.1 < a.1 ∨ a.1 = b.1 ∧ a.2 < b.2

private theorem layout_sorted (rows : List (List ℕ)) : (layout rows).Pairwise ReadsBefore := by
  induction rows with
  | nil => exact List.Pairwise.nil
  | cons R rest ih =>
    rw [layout, List.pairwise_append]
    refine ⟨?_, ?_, ?_⟩
    · rw [List.pairwise_map]
      exact ih.imp (by intro a b h; simpa [ReadsBefore] using h)
    · rw [List.pairwise_map]
      exact List.pairwise_lt_range.imp (fun h => Or.inr ⟨rfl, h⟩)
    · intro a ha b hb
      obtain ⟨c, _, rfl⟩ := List.mem_map.mp ha
      obtain ⟨j, _, rfl⟩ := List.mem_map.mp hb
      exact Or.inl (Nat.succ_pos _)

theorem layout_nodup (rows : List (List ℕ)) : (layout rows).Nodup :=
  (layout_sorted rows).imp (fun h hEq => by subst hEq; simp [ReadsBefore] at h)

theorem layout_before (rows : List (List ℕ)) {i j : Fin (layout rows).length} (h : i < j) :
    ((layout rows).get j).1 < ((layout rows).get i).1 ∨
      ((layout rows).get i).1 = ((layout rows).get j).1 ∧ ((layout rows).get i).2 < ((layout rows).get j).2 :=
  (List.pairwise_iff_get.mp (layout_sorted rows)) i j h

def entry (rows : List (List ℕ)) (c : ℕ × ℕ) : ℕ :=
  (rows.getD c.1 []).getD c.2 0

private theorem all_entries (R : List ℕ) : (List.range R.length).map (fun j => R.getD j 0) = R := by
  apply List.ext_getElem (by simp)
  intro j _ hj
  simp only [List.getElem_map, List.getElem_range]
  exact List.getD_eq_getElem R 0 hj

theorem reading_entries (rows : List (List ℕ)) : (layout rows).map (entry rows) = reading rows := by
  induction rows with
  | nil => rfl
  | cons R rest ih =>
    have hleft : (entry (R :: rest)) ∘ (fun c : ℕ × ℕ => (c.1 + 1, c.2)) = entry rest := rfl
    have hright : (entry (R :: rest)) ∘ (fun j : ℕ => (0, j)) = fun j => R.getD j 0 := rfl
    simp only [layout, List.map_append, List.map_map, hleft, hright, ih, all_entries, RowInsertion.reading_cons]

theorem layout_cells {n : ℕ} (rows : List (List ℕ)) (good : Semistandard rows) (size : (reading rows).length = n)
    (c : ℕ × ℕ) : c ∈ layout rows ↔ c ∈ cells (partition rows good size) := by
  rcases c with ⟨i,j⟩
  rw [mem_layout, ← row_eq rows good size]
  let p := partition rows good size
  refine ⟨fun h => ?_, fun h => (Finset.mem_filter.mp h).2⟩
  have hi : i < n := by
    by_contra! hni
    have hz := PartitionTransfers.row_zero p hni
    change j < row p i at h
    omega
  have hrow : row p i ≤ n := by
    unfold row
    exact (Finset.card_filter_le _ _).trans_eq (by simp [Nat.card_Icc])
  exact Finset.mem_filter.mpr
    ⟨Finset.mem_product.mpr ⟨Finset.mem_range.mpr hi, Finset.mem_range.mpr (h.trans_le hrow)⟩, h⟩

def readOrder {n : ℕ} (rows : List (List ℕ)) (good : Semistandard rows) (size : (reading rows).length = n) :
    Fin n ≃ cells (partition rows good size) :=
  (finCongr ((layout_length rows).trans size).symm).trans
    ((List.Nodup.getEquiv (layout rows) (layout_nodup rows)).trans
      (Equiv.subtypeEquivRight fun c => layout_cells rows good size c))

theorem readOrder_value {n : ℕ} (rows : List (List ℕ)) (good : Semistandard rows) (size : (reading rows).length = n)
    (i : Fin n) :
    (readOrder rows good size i).val = (layout rows).get (finCongr ((layout_length rows).trans size).symm i) := rfl

end TableauLayout

namespace GreeneCover

open scoped BigOperators
open OMA.S_mo_506584 (cells row)
open RowInsertion (reading insert)
open InsertionTableau (Semistandard)
open KnuthRows (Equivalent context)
open KnuthWordCover (ofList realizable)
open TableauLayout (partition entry layout layout_length layout_cells readOrder readOrder_value)
open CoverTransport (isCover selected)

private theorem row_valid {rows : List (List ℕ)} {i j : ℕ} (h : (i,j) ∈ layout rows) :
    i < rows.length ∧ j < (rows.getD i []).length := by
  have hlen := (TableauLayout.mem_layout rows i j).mp h
  have hm : (rows.map List.length).getD i 0 = (rows.getD i []).length := List.getD_map rows [] List.length
  rw [hm] at hlen
  refine ⟨?_, hlen⟩
  by_contra! hnot
  rw [List.getD_eq_default _ _ hnot] at hlen
  simp at hlen

private theorem row_order {n : ℕ} (rows : List (List ℕ)) (good : Semistandard rows) (size : (reading rows).length = n)
    (i j : Fin n) (hij : i < j) :
    (readOrder rows good size j).val.1 < (readOrder rows good size i).val.1 ∨
      (readOrder rows good size i).val.1 = (readOrder rows good size j).val.1 ∧
        (readOrder rows good size i).val.2 < (readOrder rows good size j).val.2 := by
  simp only [readOrder_value]
  exact TableauLayout.layout_before rows hij

theorem read_values {n : ℕ} (rows : List (List ℕ)) (good : Semistandard rows) (size : (reading rows).length = n) :
    (ofList (reading rows) : Fin n → ℕ) = fun i => entry rows (readOrder rows good size i).val := by
  funext i
  rw [readOrder_value]
  unfold ofList
  have h : i.val < ((layout rows).map (entry rows)).length := by
    simpa [TableauLayout.layout_length, size] using i.isLt
  calc
    _ = ((layout rows).map (entry rows)).getD i.val 0 :=
      congrArg (fun word : List ℕ => word.getD i.val 0) (TableauLayout.reading_entries rows).symm
    _ = _ := by
      rw [List.getD_eq_getElem _ _ h, List.getElem_map]
      rfl

theorem entry_mono_rows {n : ℕ} {rows : List (List ℕ)} {good : Semistandard rows}
    {size : (reading rows).length = n} (c d : cells (partition rows good size))
    (hsame : c.val.1 = d.val.1) (hcol : c.val.2 ≤ d.val.2) : entry rows c.val ≤ entry rows d.val := by
  have hd := row_valid ((layout_cells rows good size d.val).mpr d.prop)
  let R := rows.getD d.val.1 []
  have hmem : R ∈ rows := by
    change rows.getD d.val.1 [] ∈ rows
    rw [List.getD_eq_getElem _ _ hd.1]
    exact List.getElem_mem _
  have hsorted := TableauLayout.rows_sorted good hmem
  unfold entry
  rw [hsame]
  change R.getD c.val.2 0 ≤ R.getD d.val.2 0
  have hr : d.val.2 < R.length := hd.2
  rcases lt_or_eq_of_le hcol with hlt | heq
  · rw [List.getD_eq_getElem _ _ (hlt.trans hr), List.getD_eq_getElem _ _ hr]
    exact (List.pairwise_iff_getElem.mp hsorted) _ _ (hlt.trans hr) hr hlt
  · rw [heq]

theorem entry_strict_columns {n : ℕ} {rows : List (List ℕ)} {good : Semistandard rows}
    {size : (reading rows).length = n} (c d : cells (partition rows good size))
    (hsame : c.val.2 = d.val.2) (hrow : c.val.1 < d.val.1) : entry rows c.val < entry rows d.val := by
  have hd := row_valid ((layout_cells rows good size d.val).mpr d.prop)
  unfold entry
  rw [hsame]
  exact (TableauLayout.above_at good hrow hd.1).2 _ hd.2

theorem covers_of_model {n : ℕ} {raw : List ℕ} {rows : List (List ℕ)}
    (good : Semistandard rows) (heq : Equivalent raw (reading rows)) (hraw : raw.length = n)
    (size : (reading rows).length = n) (r : ℕ) (hr : r ≤ n) :
    (∀ mark : Fin n → Option (Fin r), isCover (ofList raw) mark →
      (selected mark).card ≤ ∑ i ∈ Finset.range r, row (partition rows good size) i) ∧
    ∃ mark : Fin n → Option (Fin r), isCover (ofList raw) mark ∧
      (selected mark).card = ∑ i ∈ Finset.range r, row (partition rows good size) i := by
  have shapes := TableauCover.row_word (partition rows good size) (fun c => entry rows c.val)
    entry_mono_rows entry_strict_columns (readOrder rows good size) (row_order rows good size) r hr
  have transfer (k : ℕ) := KnuthWordCover.preserves heq hraw r k
  simp only [read_values rows good size] at transfer
  refine ⟨?_, ?_⟩
  · intro mark hmark
    obtain ⟨next, hn, hc⟩ := (transfer (selected mark).card).mp ⟨mark, hmark, rfl⟩
    exact hc ▸ shapes.1 _ hn
  · obtain ⟨mark, hmark, hc⟩ := shapes.2
    exact (transfer _).mpr ⟨mark, hmark, hc⟩

end GreeneCover

namespace TableauReverse

open RowInsertion (insertRow row_split)

private def scan (y : ℕ) : List ℕ → Option ℕ × List ℕ
  | [] => (none, [])
  | a :: rest => if a < y then (some a, y :: rest) else
      let step := scan y rest
      (step.1, a :: step.2)

def reverseBump (y : ℕ) (R : List ℕ) : Option ℕ × List ℕ :=
  let step := scan y R.reverse
  (step.1, step.2.reverse)

private theorem scan_at {x y : ℕ} (pre tail : List ℕ) (hx : x < y)
    (hpre : ∀ a ∈ pre, y ≤ a) : scan y (pre ++ x :: tail) = (some x, pre ++ y :: tail) := by
  induction pre with
  | nil => simp [scan, hx]
  | cons a pre ih =>
    have ha : y ≤ a := hpre a (by simp)
    have hp (a') (hmem : a' ∈ pre) := hpre a' (List.mem_cons_of_mem a hmem)
    simpa [scan, not_lt_of_ge ha, ih hp]

theorem reverse_of_bump {x y : ℕ} {R R' : List ℕ} (sorted : R.Pairwise (· ≤ ·))
    (h : insertRow x R = (some y, R')) : reverseBump y R' = (some x, R) := by
  have split := row_split x R
  rw [h] at split
  obtain ⟨pre, tail, hR, hR', hxy, hpre⟩ := split
  have ht : ∀ a ∈ tail, y ≤ a := by
    rw [hR, List.pairwise_append] at sorted
    exact (List.pairwise_cons.mp sorted.2.1).1
  have hrev : (pre ++ x :: tail).reverse = tail.reverse ++ x :: pre.reverse := by simp [List.reverse_append]
  have scanned := scan_at tail.reverse pre.reverse hxy (by simpa using ht)
  rw [hR, hR', reverseBump, hrev, scanned]
  simp [List.reverse_append]

theorem reverse_of_append {x : ℕ} {R R' : List ℕ} (h : insertRow x R = (none, R')) :
    R'.getLast? = some x ∧ R'.dropLast = R := by
  have split := row_split x R
  rw [h] at split
  obtain ⟨hnew, _⟩ := split
  simp [hnew]

end TableauReverse

namespace TableauUndo

open RowInsertion (insertRow)
open InsertionTableau (Semistandard)
open TableauReverse (reverseBump reverse_of_bump reverse_of_append)

def insertMarked (x : ℕ) : List (List ℕ) → List (List ℕ) × (ℕ × ℕ)
  | [] => ([[x]], (0,0))
  | R :: rest => let step := insertRow x R
      match step.1 with
      | none => (step.2 :: rest, (0, R.length))
      | some y => let tail := insertMarked y rest
          (step.2 :: tail.1, (tail.2.1 + 1, tail.2.2))

theorem insert_projection (x : ℕ) (rows : List (List ℕ)) :
    (insertMarked x rows).1 = RowInsertion.insert x rows := by
  induction rows generalizing x with
  | nil => rfl
  | cons row rest ih =>
    cases he : insertRow x row with
    | mk out row' => cases out <;> simp [insertMarked, RowInsertion.insert, he, ih]

def undo : List (List ℕ) → ℕ → Option (ℕ × List (List ℕ))
  | [], _ => none
  | row :: rest, 0 => do
      let x ← row.getLast?
      let before := row.dropLast
      return (x, if before.isEmpty then rest else before :: rest)
  | row :: rest, r+1 => do
      let (out, oldRest) ← undo rest r
      let old := reverseBump out row
      let x ← old.1
      return (x, old.2 :: oldRest)

theorem undo_insert {rows : List (List ℕ)} (good : Semistandard rows) (x : ℕ) :
    undo (insertMarked x rows).1 (insertMarked x rows).2.1 = some (x, rows) := by
  induction good generalizing x with
  | nil => rfl
  | @cons row rest hne hsort _ _ ih =>
    cases he : insertRow x row with
    | mk out row' =>
      cases out with
      | none =>
        obtain ⟨last, drop⟩ := reverse_of_append he
        have hrow : row.isEmpty = false := List.isEmpty_eq_false_iff.mpr hne
        simp [insertMarked, he, undo, last, drop, hrow]
      | some y =>
        have hbump := reverse_of_bump hsort he
        have tail := ih y
        simp [insertMarked, he, undo, tail, hbump]

end TableauUndo

namespace RecordingRows

open InsertionTableau (Semistandard)
open TableauUndo (insertMarked undo undo_insert insert_projection)

abbrev Recorded := List (List ℕ) × List ℕ

def step (state : Recorded) (letter : ℕ) : Recorded :=
  let pushed := insertMarked letter state.1
  (pushed.1, pushed.2.1 :: state.2)

def encode (word : List ℕ) : Recorded := word.foldl step ([], [])

def decode (rows : List (List ℕ)) : List ℕ → Option (List ℕ)
  | [] => some []
  | r :: rest => do
    let (letter, prior) ← undo rows r
    let earlier ← decode prior rest
    return earlier ++ [letter]

private theorem encode_append (word : List ℕ) (letter : ℕ) :
    encode (word ++ [letter]) = step (encode word) letter := by
  simp [encode, List.foldl_append]

private theorem standard_append {word : List ℕ} (good : Semistandard (encode word).1) (letter : ℕ) :
    Semistandard (encode (word ++ [letter])).1 := by
  rw [encode_append]
  change Semistandard (insertMarked letter (encode word).1).1
  rw [insert_projection]
  exact InsertionTableau.insertion good letter

theorem recovered (word : List ℕ) : decode (encode word).1 (encode word).2 = some word := by
  have complete (word : List ℕ) : Semistandard (encode word).1 ∧
      decode (encode word).1 (encode word).2 = some word := by
    induction word using List.reverseRecOn with
    | nil => exact ⟨Semistandard.nil, rfl⟩
    | append_singleton word letter ih =>
      refine ⟨standard_append ih.1 letter, ?_⟩
      rw [encode_append]
      simp [step, decode, undo_insert ih.1 letter, ih.2]
  exact (complete word).2

theorem encode_injective : Function.Injective encode := by
  intro u v same
  have h := congrArg (fun recorded : Recorded => decode recorded.1 recorded.2) same
  rw [recovered, recovered] at h
  exact Option.some.inj h

end RecordingRows

namespace GrowthShape

open TableauUndo (insertMarked)
open RowInsertion (insertRow row_split)

def width (rows : List (List ℕ)) (i : ℕ) : ℕ := (rows.getD i []).length

theorem growth (x : ℕ) (rows : List (List ℕ)) :
    let next := insertMarked x rows
    next.2.2 = width rows next.2.1 ∧
      ∀ i, width next.1 i = width rows i + if i = next.2.1 then 1 else 0 := by
  induction rows generalizing x with
  | nil =>
    refine ⟨rfl, fun i => ?_⟩
    cases i <;> simp [width, insertMarked]
  | cons row rest ih =>
    have split := row_split x row
    cases he : insertRow x row with
    | mk bump new =>
      rw [he] at split
      cases bump with
      | none =>
        obtain ⟨hnew, _⟩ := split
        simp only [insertMarked, he]
        refine ⟨rfl, fun i => ?_⟩
        cases i <;> simp [width, hnew]
      | some y =>
        obtain ⟨pre, tail, hrow, hnew, _, _⟩ := split
        have same : new.length = row.length := by rw [hrow, hnew]; simp
        obtain ⟨hc, hr⟩ := ih y
        simp only [insertMarked, he]
        refine ⟨hc, fun i => ?_⟩
        cases i with
        | zero => simpa [width] using same
        | succ i =>
          change width (insertMarked y rest).1 i = width rest i +
            if i + 1 = (insertMarked y rest).2.1 + 1 then 1 else 0
          simpa only [Nat.add_right_cancel_iff] using hr i

theorem is_new_cell (x : ℕ) (rows : List (List ℕ)) (c : ℕ × ℕ) :
    c ∈ TableauLayout.layout (insertMarked x rows).1 ↔
      c ∈ TableauLayout.layout rows ∨ c = (insertMarked x rows).2 := by
  rcases c with ⟨i,j⟩
  have hget (u : List (List ℕ)) : (i,j) ∈ TableauLayout.layout u ↔ j < width u i := by
    rw [TableauLayout.mem_layout]
    have hw : (u.map List.length).getD i 0 = (u.getD i []).length := List.getD_map u [] List.length
    rw [hw]
    rfl
  rw [hget, hget]
  obtain ⟨hc, hw⟩ := growth x rows
  rw [hw]
  have hp : (i,j) = (insertMarked x rows).2 ↔
      i = (insertMarked x rows).2.1 ∧ j = (insertMarked x rows).2.2 := by
    constructor
    · intro h
      exact ⟨congrArg Prod.fst h, congrArg Prod.snd h⟩
    · rintro ⟨ha, hb⟩
      exact Prod.ext ha hb
  rw [hp]
  by_cases hi : i = (insertMarked x rows).2.1
  · have hj : (insertMarked x rows).2.2 = width rows i := hi.symm ▸ hc
    simp only [hi, if_true, true_and, hj, Nat.lt_succ_iff]
    omega
  · simp [hi]

end GrowthShape

namespace ReverseCorner

open RowInsertion (insertRow)
open InsertionTableau (Above Semistandard getD_prefix getD_middle getD_after getD_mem replace_same replace_le)
open TableauUndo (insertMarked)
open GrowthShape (width)

def Corner (rows : List (List ℕ)) (r c : ℕ) : Prop :=
  width rows r = c + 1 ∧ width rows (r + 1) ≤ c

private structure Boundary (current previous : List ℕ) (pulled column : ℕ) : Prop where
  present : column < current.length
  value : current.getD column 0 = pulled
  noGrowth : previous.length ≤ current.length
  increases : ∀ j < previous.length, current.getD j 0 ≤ previous.getD j 0
  rightLarger : ∀ j, column ≤ j → j < previous.length → pulled < previous.getD j 0

private theorem last_below (y : ℕ) (row : List ℕ) (hfound : ∃ a ∈ row, a < y) :
    ∃ pre x tail, row = pre ++ x :: tail ∧ x < y ∧ ∀ a ∈ tail, y ≤ a := by
  induction row with
  | nil => simp at hfound
  | cons a row ih =>
    by_cases htail : ∃ b ∈ row, b < y
    · obtain ⟨pre, x, tail, he, hx, hall⟩ := ih htail
      exact ⟨a :: pre, x, tail, congrArg (List.cons a) he, hx, hall⟩
    · have ha : a < y := by
        obtain ⟨z, hz, hzy⟩ := hfound
        rcases List.mem_cons.mp hz with rfl | hz
        · exact hzy
        · exact (htail ⟨z, hz, hzy⟩).elim
      exact ⟨[], a, row, rfl, ha, fun b hb => Nat.le_of_not_gt fun h => htail ⟨b, hb, h⟩⟩

private theorem forward_bump {x y : ℕ} (pre tail : List ℕ) (hxy : x < y)
    (hpre : ∀ a ∈ pre, a ≤ x) : insertRow x (pre ++ y :: tail) = (some y, pre ++ x :: tail) := by
  induction pre with
  | nil => simp [insertRow, hxy]
  | cons a pre ih =>
    have ha : a ≤ x := hpre a (by simp)
    have hp (a') (h : a' ∈ pre) := hpre a' (List.mem_cons_of_mem a h)
    simp [insertRow, not_lt_of_ge ha, ih hp]

private theorem forward_append {x : ℕ} (row : List ℕ) (hall : ∀ a ∈ row, a ≤ x) :
    insertRow x row = (none, row ++ [x]) := by
  induction row with
  | nil => rfl
  | cons a rest ih =>
    have ha : a ≤ x := hall a (by simp)
    have hp b (h : b ∈ rest) := hall b (List.mem_cons_of_mem a h)
    simp [insertRow, not_lt_of_ge ha, ih hp]

private theorem remove_in_top {top lower prior : List ℕ} {y lowColumn : ℕ}
    (sorted : top.Pairwise (· ≤ ·)) (above : Above top lower)
    (boundary : Boundary lower prior y lowColumn) :
    ∃ old x col, old ≠ [] ∧ old.Pairwise (· ≤ ·) ∧ Above old prior ∧
      insertRow x old = (some y, top) ∧ Boundary top old x col := by
  have lowPresent := boundary.present.trans_le above.1
  have lowBound := above.2 lowColumn boundary.present
  rw [boundary.value] at lowBound
  obtain ⟨pre, x, tail, htop, hxy, htail⟩ :=
    last_below y top ⟨top.getD lowColumn 0, getD_mem lowPresent, lowBound⟩
  let old := pre ++ y :: tail
  have hsorted := List.pairwise_append.mp (htop ▸ sorted)
  obtain ⟨_, tailSorted⟩ := List.pairwise_cons.mp hsorted.2.1
  have hpre (a : ℕ) (ha : a ∈ pre) : a ≤ x := hsorted.2.2 a ha x (by simp)
  have hlen : pre.length + (tail.length + 1) = top.length := by rw [htop]; simp
  have sameWidth : old.length = top.length := by simpa [old] using hlen
  have hreach : lowColumn ≤ pre.length := by
    by_contra! hl
    have hid : lowColumn - pre.length - 1 < tail.length := by omega
    rw [htop, getD_after pre tail x hl] at lowBound
    exact lowBound.not_ge (htail _ (getD_mem hid))
  have newSorted : old.Pairwise (· ≤ ·) := by
    change (pre ++ y :: tail).Pairwise (· ≤ ·)
    rw [List.pairwise_append, List.pairwise_cons]
    refine ⟨hsorted.1, ⟨htail, tailSorted⟩, ?_⟩
    intro a ha b hb
    rcases List.mem_cons.mp hb with rfl | hb
    · exact (hpre a ha).trans hxy.le
    · exact (hpre a ha).trans (hxy.le.trans (htail b hb))
  refine ⟨old, x, pre.length, by simp [old], newSorted, ?_, ?_, ?_⟩
  · refine ⟨boundary.noGrowth.trans (above.1.trans_eq sameWidth.symm), fun j hj => ?_⟩
    by_cases h : j = pre.length
    · subst j
      change (pre ++ y :: tail).getD pre.length 0 < prior.getD pre.length 0
      rw [getD_middle]
      exact boundary.rightLarger _ hreach hj
    · have hsame : old.getD j 0 = top.getD j 0 := by
        rw [htop]
        exact replace_same pre tail y x h
      rw [hsame]
      exact (above.2 j (hj.trans_le boundary.noGrowth)).trans_le (boundary.increases j hj)
  · rw [htop]
    exact forward_bump pre tail hxy hpre
  · refine ⟨by omega, by rw [htop, getD_middle], sameWidth.le, ?_, ?_⟩
    · intro j _
      rw [htop]
      exact replace_le pre tail hxy.le j
    · intro j hj htotal
      rcases lt_or_eq_of_le hj with hlt | rfl
      · have hindex : j - pre.length - 1 < tail.length := by omega
        change x < (pre ++ y :: tail).getD j 0
        rw [getD_after pre tail y hlt]
        exact hxy.trans_le (htail _ (getD_mem hindex))
      · change x < (pre ++ y :: tail).getD pre.length 0
        rw [getD_middle]
        exact hxy

private theorem width_zero (rows : List (List ℕ)) : width rows 0 = (rows.headD []).length := by
  cases rows <;> rfl

private theorem empty_head {rows : List (List ℕ)} (good : Semistandard rows)
    (hzero : (rows.headD []).length = 0) : rows = [] := by
  cases good with
  | nil => rfl
  | cons hne _ _ _ => exact (hne (List.length_eq_zero_iff.mp hzero)).elim

private theorem reverse_at {rows : List (List ℕ)} (good : Semistandard rows) {r c : ℕ}
    (last : Corner rows r c) :
    ∃ before x col, Semistandard before ∧ insertMarked x before = (rows, (r,c)) ∧
      Boundary (rows.headD []) (before.headD []) x col := by
  induction good generalizing r c with
  | nil =>
    have h := last.1
    change ([].getD r ([] : List ℕ)).length = c + 1 at h
    simp at h
  | @cons row rest hne sorted tail above ih =>
    cases r with
    | zero =>
      change row.length = c + 1 ∧ width rest 0 ≤ c at last
      rw [width_zero] at last
      let pre := row.dropLast
      let x := row.getLast hne
      have hrow : row = pre ++ [x] := (List.dropLast_append_getLast hne).symm
      have hc : pre.length = c := by
        have h := last.1
        rw [hrow, List.length_append] at h
        simp at h
        omega
      subst c
      by_cases he : pre = []
      · have hrest : rest = [] := empty_head tail (by simpa [he] using last.2)
        have hsingle : row = [x] := by simpa [he] using hrow
        refine ⟨[], x, 0, Semistandard.nil, ?_, ?_⟩
        · simp [insertMarked, hsingle, hrest, he]
        · have hc : Boundary [x] [] x 0 := ⟨by simp, rfl, by simp,
            (fun _ h => (Nat.not_lt_zero _ h).elim), (fun _ _ h => (Nat.not_lt_zero _ h).elim)⟩
          change Boundary row [] x 0
          simpa only [hsingle] using hc
      · have sortedPre := (List.pairwise_append.mp (hrow ▸ sorted)).1
        have hall (a : ℕ) (ha : a ∈ pre) : a ≤ x :=
          (List.pairwise_append.mp (hrow ▸ sorted)).2.2 a ha x (by simp)
        have hprev : Above pre (rest.headD []) := by
          refine ⟨last.2, fun j hj => ?_⟩
          have hvalue := above.2 j hj
          rw [hrow, getD_prefix pre [x] (hj.trans_le last.2)] at hvalue
          exact hvalue
        have hforward := forward_append pre hall
        refine ⟨pre :: rest, x, pre.length, Semistandard.cons he sortedPre tail hprev, ?_, ?_⟩
        · simp [insertMarked, hforward, hrow]
        · change Boundary row pre x pre.length
          refine ⟨by rw [hrow]; simp, by rw [hrow]; exact getD_middle pre [] x,
            by rw [hrow]; simp, ?_, fun j hlo hhi => (hhi.not_ge hlo).elim⟩
          intro j hj
          rw [hrow, getD_prefix _ _ hj]
    | succ r =>
      have cornerRest : Corner rest r c := last
      obtain ⟨older, y, lowColumn, oldGood, hrest, hbelow⟩ := ih cornerRest
      obtain ⟨top, x, col, ht, hsort, hAbove, htop, hbound⟩ := remove_in_top sorted above hbelow
      refine ⟨top :: older, x, col, Semistandard.cons ht hsort oldGood hAbove, ?_, hbound⟩
      simp [insertMarked, htop, hrest, Nat.succ_eq_add_one]

theorem has_preimage {rows : List (List ℕ)} (good : Semistandard rows) {r c : ℕ}
    (last : Corner rows r c) :
    ∃ before x, Semistandard before ∧ insertMarked x before = (rows, (r,c)) := by
  obtain ⟨before, x, _, hg, he, _⟩ := reverse_at good last
  exact ⟨before, x, hg, he⟩

end ReverseCorner

namespace RecordingCells

open InsertionTableau (Semistandard)
open TableauUndo (insertMarked insert_projection)
open GrowthShape (width)
open ReverseCorner (Corner)

abbrev Cell := ℕ × ℕ
abbrev Recorded := List (List ℕ) × List Cell

def precedes (a b : Cell) : Prop :=
  (a.1 = b.1 ∧ a.2 < b.2) ∨ (a.2 = b.2 ∧ a.1 < b.1)

structure Valid (rows : List (List ℕ)) (history : List Cell) : Prop where
  unique : history.Nodup
  cells : ∀ c, c ∈ history ↔ c ∈ TableauLayout.layout rows
  order : ∀ a b, a ∈ history → b ∈ history → precedes a b → history.idxOf b < history.idxOf a

def step (state : Recorded) (letter : ℕ) : Recorded :=
  let next := insertMarked letter state.1
  (next.1, next.2 :: state.2)

def encode (word : List ℕ) : Recorded := word.foldl step ([], [])

theorem encode_append (word : List ℕ) (letter : ℕ) :
    encode (word ++ [letter]) = step (encode word) letter := by
  simp [encode, List.foldl_append]

theorem cell_width (rows : List (List ℕ)) (c : Cell) :
    c ∈ TableauLayout.layout rows ↔ c.2 < width rows c.1 := by
  rcases c with ⟨i,j⟩
  rw [TableauLayout.mem_layout]
  have hw : (rows.map List.length).getD i 0 = width rows i := List.getD_map rows [] List.length
  rw [hw]

private theorem width_antitone {rows : List (List ℕ)} (good : Semistandard rows) : Antitone (width rows) := by
  intro i j hij
  rcases lt_or_eq_of_le hij with hlt | rfl
  · by_cases hj : j < rows.length
    · exact (TableauLayout.above_at good hlt hj).1
    · unfold width
      rw [List.getD_eq_default _ _ (Nat.le_of_not_gt hj)]
      exact Nat.zero_le _
  · exact le_rfl

theorem forward_corner {rows : List (List ℕ)} (good : Semistandard rows) (letter : ℕ) :
    let after := insertMarked letter rows
    Corner after.1 after.2.1 after.2.2 := by
  obtain ⟨hcol, hw⟩ := GrowthShape.growth letter rows
  change width (insertMarked letter rows).1 (insertMarked letter rows).2.1 = (insertMarked letter rows).2.2 + 1 ∧
    width (insertMarked letter rows).1 ((insertMarked letter rows).2.1 + 1) ≤ (insertMarked letter rows).2.2
  constructor
  · rw [hw, hcol, if_pos rfl]
  · rw [hw, if_neg (by omega), Nat.add_zero, hcol]
    exact width_antitone good (Nat.le_succ _)

private theorem corner_latest {rows : List (List ℕ)} (good : Semistandard rows) {c d : Cell}
    (hc : Corner rows c.1 c.2) (hd : d ∈ TableauLayout.layout rows) (hne : precedes c d) : False := by
  have hdw := (cell_width rows d).mp hd
  rcases hne with ⟨hrow, hcol⟩ | ⟨hcol, hrow⟩
  · rw [← hrow, hc.1] at hdw
    omega
  · have hbound := (width_antitone good (Nat.succ_le_of_lt hrow)).trans hc.2
    omega

private theorem history_head_corner {rows : List (List ℕ)} {c : Cell} {hist : List Cell}
    (valid : Valid rows (c :: hist)) : Corner rows c.1 c.2 := by
  have hc : c ∈ c :: hist := by simp
  have hbound := (cell_width rows c).mp ((valid.cells c).mp hc)
  constructor
  · by_contra! hv
    let d := (c.1, c.2 + 1)
    have hd : d ∈ c :: hist := (valid.cells d).mpr ((cell_width rows d).mpr (by dsimp [d]; omega))
    have impossible := valid.order c d hc hd (Or.inl ⟨rfl, by dsimp [d]; omega⟩)
    simp at impossible
  · by_contra! hv
    let d := (c.1 + 1, c.2)
    have hd : d ∈ c :: hist := (valid.cells d).mpr ((cell_width rows d).mpr hv)
    have impossible := valid.order c d hc hd (Or.inr ⟨rfl, by dsimp [d]; omega⟩)
    simp at impossible

private theorem fresh {rows : List (List ℕ)} (letter : ℕ) :
    (insertMarked letter rows).2 ∉ TableauLayout.layout rows := by
  rw [cell_width, (GrowthShape.growth letter rows).1]
  exact lt_irrefl _

private theorem step_good {state : Recorded} (good : Semistandard state.1) (letter : ℕ) :
    Semistandard (step state letter).1 := by
  change Semistandard (insertMarked letter state.1).1
  rw [insert_projection]
  exact InsertionTableau.insertion good letter

private theorem step_valid {state : Recorded} (good : Semistandard state.1)
    (valid : Valid state.1 state.2) (letter : ℕ) : Valid (step state letter).1 (step state letter).2 := by
  let next := insertMarked letter state.1
  have freshCell : next.2 ∉ state.2 := fun h => fresh letter ((valid.cells next.2).mp h)
  change Valid next.1 (next.2 :: state.2)
  refine ⟨List.nodup_cons.mpr ⟨freshCell, valid.unique⟩, ?_, ?_⟩
  · intro c
    rw [GrowthShape.is_new_cell, List.mem_cons, valid.cells]
    exact or_comm
  · intro a b ha hb hab
    have notEarlier : a ≠ next.2 := by
      rintro rfl
      have hb' : b ∈ TableauLayout.layout next.1 := by
        rw [GrowthShape.is_new_cell]
        exact (List.mem_cons.mp hb).elim Or.inr (fun h => Or.inl ((valid.cells b).mp h))
      exact corner_latest (step_good good letter) (forward_corner good letter) hb' hab
    rw [List.idxOf_cons_ne _ notEarlier.symm]
    by_cases hlast : b = next.2
    · subst b
      simp
    · rw [List.idxOf_cons_ne _ (fun he => hlast he.symm), Nat.succ_lt_succ_iff]
      exact valid.order a b ((List.mem_cons.mp ha).resolve_left notEarlier)
        ((List.mem_cons.mp hb).resolve_left hlast) hab

theorem forward (word : List ℕ) : Semistandard (encode word).1 ∧ Valid (encode word).1 (encode word).2 := by
  induction word using List.reverseRecOn with
  | nil => exact ⟨Semistandard.nil, ⟨List.nodup_nil, by simp [encode, TableauLayout.layout], by simp [encode]⟩⟩
  | append_singleton word letter ih =>
    rw [encode_append]
    exact ⟨step_good ih.1 letter, step_valid ih.1 ih.2 letter⟩

private theorem prior_valid {rows : List (List ℕ)} {letter : ℕ} {history : List Cell}
    (valid : Valid (insertMarked letter rows).1 ((insertMarked letter rows).2 :: history)) : Valid rows history := by
  obtain ⟨hfresh, hnodup⟩ := List.nodup_cons.mp valid.unique
  refine ⟨hnodup, ?_, ?_⟩
  · intro c
    have he := valid.cells c
    rw [List.mem_cons, GrowthShape.is_new_cell] at he
    by_cases hc : c = (insertMarked letter rows).2
    · subst c
      exact iff_of_false hfresh (fresh letter)
    · simpa [hc] using he
  · intro a b ha hb hab
    have ha' : (insertMarked letter rows).2 ≠ a := fun he => hfresh (he.symm ▸ ha)
    have hb' : (insertMarked letter rows).2 ≠ b := fun he => hfresh (he.symm ▸ hb)
    have hlt := valid.order a b (List.mem_cons_of_mem _ ha) (List.mem_cons_of_mem _ hb) hab
    simpa only [List.idxOf_cons_ne _ ha', List.idxOf_cons_ne _ hb', Nat.succ_lt_succ_iff] using hlt

theorem onto {rows : List (List ℕ)} {history : List Cell} (good : Semistandard rows)
    (valid : Valid rows history) : ∃ word, encode word = (rows, history) := by
  induction history generalizing rows with
  | nil =>
    cases good with
    | nil => exact ⟨[], rfl⟩
    | @cons row rest hne _ _ _ =>
      have hwithin : (0,0) ∈ TableauLayout.layout (row :: rest) :=
        (cell_width _ _).mpr (List.length_pos_iff.mpr hne)
      exfalso
      simpa using (valid.cells (0,0)).mpr hwithin
  | cons c history ih =>
    obtain ⟨prior, letter, priorGood, he⟩ := ReverseCorner.has_preimage good (history_head_corner valid)
    have hc : (c.1,c.2) = c := Prod.eta c
    rw [hc] at he
    have hv : Valid (insertMarked letter prior).1 ((insertMarked letter prior).2 :: history) := by simpa [he] using valid
    obtain ⟨word, hword⟩ := ih priorGood (prior_valid hv)
    exact ⟨word ++ [letter], by rw [encode_append, hword]; simp [step, he]⟩

private theorem project (word : List ℕ) :
    ((encode word).1, (encode word).2.map Prod.fst) = RecordingRows.encode word := by
  induction word using List.reverseRecOn with
  | nil => rfl
  | append_singleton word letter ih =>
    have hr : RecordingRows.encode (word ++ [letter]) = RecordingRows.step (RecordingRows.encode word) letter := by
      simp [RecordingRows.encode, List.foldl_append]
    rw [encode_append, hr, ← ih]
    rfl

theorem injective : Function.Injective encode := by
  intro u v h
  have same := congrArg (fun r : Recorded => (r.1, r.2.map Prod.fst)) h
  rw [project, project] at same
  exact RecordingRows.encode_injective same

end RecordingCells

namespace RskContent

open RowInsertion (reading)
open KnuthRows (Equivalent context)
open RecordingCells (encode encode_append step)

theorem count_eq {u v : List ℕ} (hsame : Equivalent u v) (a : ℕ) : u.count a = v.count a := by
  induction hsame with
  | rel u v hm => cases hm <;> simp [List.count_append, List.count_cons, add_assoc, add_left_comm, add_comm]
  | refl => rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans ih₂

theorem reading_equiv (word : List ℕ) : Equivalent word (reading (encode word).1) := by
  induction word using List.reverseRecOn with
  | nil => exact Relation.EqvGen.refl _
  | append_singleton word letter ih =>
    have already := context [] [letter] ih
    have good := (RecordingCells.forward word).1
    have next := RowInsertion.reading_equiv letter (encode word).1
      (fun R h => TableauLayout.rows_sorted good h)
    rw [encode_append]
    change Equivalent _ (reading (TableauUndo.insertMarked letter (encode word).1).1)
    rw [TableauUndo.insert_projection]
    exact Relation.EqvGen.trans _ _ _ (by simpa only [List.nil_append] using already) next

theorem history_length (word : List ℕ) : (encode word).2.length = word.length := by
  induction word using List.reverseRecOn with
  | nil => rfl
  | append_singleton word letter ih =>
    rw [encode_append]
    simp [step, ih]

theorem weights (word : List ℕ) (a : ℕ) : (reading (encode word).1).count a = word.count a :=
  (count_eq (reading_equiv word) a).symm

theorem reading_length (word : List ℕ) : (reading (encode word).1).length = word.length :=
  (KnuthWordCover.length_eq (reading_equiv word)).symm

end RskContent

namespace CatalogueTableaux

open OMA.S_mo_506584 (row cells)
open BenderKnuthRows (Filling Rows Columns)
open InsertionTableau (Above Semistandard getD_mem)
open TableauLayout (partition entry)
open GrowthShape (width)

def partsList {n : ℕ} (p : Nat.Partition n) : List ℕ := p.parts.sort (· ≥ ·)

theorem partsList_parts {n : ℕ} (p : Nat.Partition n) : (↑(partsList p) : Multiset ℕ) = p.parts :=
  Multiset.sort_eq _ _

theorem partsList_sorted {n : ℕ} (p : Nat.Partition n) : (partsList p).Pairwise (· ≥ ·) :=
  Multiset.pairwise_sort _ _

private theorem partsList_mem {n : ℕ} {p : Nat.Partition n} {a : ℕ} (ha : a ∈ partsList p) : a ∈ p.parts := by
  rw [← partsList_parts p, Multiset.mem_coe]
  exact ha

theorem row_partsList {n : ℕ} (p : Nat.Partition n) (i : ℕ) : row p i = (partsList p).getD i 0 := by
  let a := (partsList p).getD i 0
  have hbound : a ≤ n := by
    by_cases hi : i < (partsList p).length
    · exact p.le_of_mem_parts (partsList_mem (getD_mem hi))
    · change (partsList p).getD i 0 ≤ n
      rw [List.getD_eq_default _ _ (Nat.le_of_not_gt hi)]
      exact Nat.zero_le _
  have same : ((Finset.Icc 1 n).filter (fun j => i < (p.parts.filter (fun x => j ≤ x)).card)) =
      Finset.Icc 1 a := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_Icc]
    have hc : (p.parts.filter (fun x => j ≤ x)).card =
        ((partsList p).filter (fun x => decide (j ≤ x))).length := by
      rw [← partsList_parts p]
      rfl
    rw [hc]
    constructor
    · rintro ⟨⟨hj, _⟩, hi⟩
      exact ⟨hj, (TableauLayout.threshold (partsList_sorted p) hj i).mp hi⟩
    · rintro ⟨hj, ha⟩
      exact ⟨⟨hj, ha.trans hbound⟩, (TableauLayout.threshold (partsList_sorted p) hj i).mpr ha⟩
  unfold row
  rw [same]
  change (Finset.Icc 1 a).card = a
  simp [Nat.card_Icc]

private theorem row_le {n : ℕ} (p : Nat.Partition n) (i : ℕ) : row p i ≤ n := by
  unfold row
  exact (Finset.card_filter_le _ _).trans_eq (by simp [Nat.card_Icc])

def cell {n : ℕ} (p : Nat.Partition n) (i j : ℕ) (h : j < row p i) : cells p := by
  refine ⟨(i,j), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨?_, ?_⟩, h⟩⟩
  · apply Finset.mem_range.mpr
    by_contra! hn
    rw [PartitionTransfers.row_zero p hn] at h
    exact (Nat.not_lt_zero _) h
  · exact Finset.mem_range.mpr (h.trans_le (row_le p i))

private theorem get_part_pos {n : ℕ} (p : Nat.Partition n) (i : Fin (partsList p).length) :
    0 < (partsList p).get i := p.parts_pos (partsList_mem (List.get_mem _ _))

private def rowFrom {n : ℕ} (p : Nat.Partition n) (T : Filling p) (i : Fin (partsList p).length) : List ℕ :=
  List.ofFn fun j : Fin ((partsList p).get i) =>
    (T (cell p i.val j.val (by rw [row_partsList, List.getD_eq_get _ 0 i]; exact j.isLt))).val

def fromFilling {n : ℕ} (p : Nat.Partition n) (T : Filling p) : List (List ℕ) :=
  List.ofFn (rowFrom p T)

theorem widths_from {n : ℕ} (p : Nat.Partition n) (T : Filling p) :
    ((fromFilling p T).map List.length) = partsList p := by
  unfold fromFilling
  simp only [List.map_ofFn]
  have h : (fun i => (rowFrom p T i).length) = (partsList p).get := by
    funext i
    exact List.length_ofFn
  change List.ofFn (fun i => (rowFrom p T i).length) = partsList p
  rw [h, List.ofFn_get]

theorem from_length {n : ℕ} (p : Nat.Partition n) (T : Filling p) :
    (RowInsertion.reading (fromFilling p T)).length = n := by
  have size (rows : List (List ℕ)) : (RowInsertion.reading rows).length = (rows.map List.length).sum := by
    induction rows with
    | nil => rfl
    | cons R rest ih => simp [ih, Nat.add_comm]
  rw [size, widths_from]
  have he := congrArg Multiset.sum (partsList_parts p)
  exact he.trans p.parts_sum

theorem from_width {n : ℕ} (p : Nat.Partition n) (T : Filling p) (i : ℕ) :
    width (fromFilling p T) i = row p i := by
  rw [row_partsList, ← widths_from p T]
  have he : ((fromFilling p T).map List.length).getD i 0 = width (fromFilling p T) i :=
    List.getD_map _ [] List.length
  exact he.symm

theorem entry_from {n : ℕ} (p : Nat.Partition n) (T : Filling p) (c : cells p) :
    entry (fromFilling p T) c.val = (T c).val := by
  obtain ⟨⟨i,j⟩, hc⟩ := c
  have hj : j < row p i := (Finset.mem_filter.mp hc).2
  have hi : i < (partsList p).length := by
    by_contra! hnot
    rw [row_partsList, List.getD_eq_default _ _ hnot] at hj
    exact (Nat.not_lt_zero _) hj
  have hm : i < (fromFilling p T).length := by simpa [fromFilling] using hi
  unfold entry
  change ((fromFilling p T).getD i []).getD j 0 = _
  rw [List.getD_eq_getElem _ _ hm]
  have he : (fromFilling p T)[i] = rowFrom p T ⟨i,hi⟩ := by
    simp [fromFilling]
  rw [he]
  have hk : j < (rowFrom p T ⟨i,hi⟩).length := by
    simp only [rowFrom, List.length_ofFn]
    rw [← List.getD_eq_get _ 0 ⟨i,hi⟩, ← row_partsList]
    exact hj
  rw [List.getD_eq_getElem _ _ hk]
  simp only [rowFrom, List.getElem_ofFn]
  congr

private theorem standard_criteria (rows : List (List ℕ))
    (nonempty : ∀ i, i < rows.length → rows.getD i [] ≠ [])
    (sorted : ∀ i, i < rows.length → (rows.getD i []).Pairwise (· ≤ ·))
    (adjacent : ∀ i, i + 1 < rows.length → Above (rows.getD i []) (rows.getD (i+1) [])) :
    Semistandard rows := by
  induction rows with
  | nil => exact Semistandard.nil
  | cons R rest ih =>
    have hp : 0 < (R :: rest).length := by simp
    refine Semistandard.cons (nonempty 0 hp) (sorted 0 hp) ?_ ?_
    · apply ih
      · exact fun i h => nonempty (i+1) (by simpa using h)
      · exact fun i h => sorted (i+1) (by simpa using h)
      · exact fun i h => adjacent (i+1) (by simpa using h)
    · cases rest with
      | nil => simp [Above]
      | cons R' rest => exact adjacent 0 (by simp)

theorem from_standard {n : ℕ} (p : Nat.Partition n) (T : Filling p) (hR : Rows T) (hC : Columns T) :
    Semistandard (fromFilling p T) := by
  let rows := fromFilling p T
  have hget (i j : ℕ) (h : j < width rows i) :
      (rows.getD i []).getD j 0 = (T (cell p i j (by simpa only [rows, from_width] using h))).val := by
    have hj : j < row p i := by simpa only [rows, from_width] using h
    exact entry_from p T (cell p i j hj)
  apply standard_criteria
  · intro i hi hzero
    have hp : i < (partsList p).length := by simpa [rows, fromFilling] using hi
    have hw : width rows i = 0 := congrArg List.length hzero
    rw [from_width, row_partsList, List.getD_eq_get _ 0 ⟨i,hp⟩] at hw
    exact (get_part_pos p ⟨i,hp⟩).ne' hw
  · intro i _
    rw [List.pairwise_iff_getElem]
    intro j k hj hk hjk
    rw [← List.getD_eq_getElem _ 0 hj, ← List.getD_eq_getElem _ 0 hk, hget _ _ hj, hget _ _ hk]
    exact hR _ _ rfl hjk.le
  · intro i hi
    have hbound : width rows (i+1) ≤ width rows i := by
      simp only [rows, from_width]
      unfold row
      apply Finset.card_le_card
      intro a ha
      obtain ⟨hm, hlt⟩ := Finset.mem_filter.mp ha
      exact Finset.mem_filter.mpr ⟨hm, by omega⟩
    refine ⟨hbound, fun j hj => ?_⟩
    rw [hget _ _ (hj.trans_le hbound), hget _ _ hj]
    exact hC _ _ rfl (show i < i + 1 from Nat.lt_succ_self i)

theorem from_shape {n : ℕ} (p : Nat.Partition n) (T : Filling p) (hR : Rows T) (hC : Columns T) :
    partition (fromFilling p T) (from_standard p T hR hC) (from_length p T) = p := by
  apply Nat.Partition.ext
  change (↑((fromFilling p T).map List.length) : Multiset ℕ) = p.parts
  rw [widths_from, partsList_parts]

theorem model_width {n : ℕ} {rows : List (List ℕ)} (good : Semistandard rows)
    (size : (RowInsertion.reading rows).length = n) (i : ℕ) :
    width rows i = row (partition rows good size) i := by
  rw [TableauLayout.row_eq]
  exact (List.getD_map rows [] List.length (n := i)).symm

theorem model_parts {n : ℕ} {rows : List (List ℕ)} (good : Semistandard rows)
    (size : (RowInsertion.reading rows).length = n) :
    rows.map List.length = partsList (partition rows good size) := by
  let p := partition rows good size
  have hm : (↑(rows.map List.length) : Multiset ℕ) = ↑(partsList p) := (partsList_parts p).symm
  have hp : (rows.map List.length).Perm (partsList p) := Multiset.coe_eq_coe.mp hm
  exact hp.eq_of_pairwise' (TableauLayout.lengths_sorted good) (partsList_sorted p)

theorem models_equal {n : ℕ} {p : Nat.Partition n} {u v : List (List ℕ)} (gu : Semistandard u) (gv : Semistandard v)
    (su : (RowInsertion.reading u).length = n) (sv : (RowInsertion.reading v).length = n)
    (pu : partition u gu su = p) (pv : partition v gv sv = p)
    (valueAgree : ∀ c : cells p, entry u c.val = entry v c.val) : u = v := by
  have widths : u.map List.length = v.map List.length := by
    rw [model_parts gu su, model_parts gv sv, pu, pv]
  apply List.ext_getElem (by simpa using congrArg List.length widths)
  intro i hi hu
  have hRow : u[i].length = v[i].length := by
    have hw : width u i = width v i := by rw [model_width gu su, model_width gv sv, pu, pv]
    simpa only [width, List.getD_eq_getElem _ [] hi, List.getD_eq_getElem _ [] hu] using hw
  apply List.ext_getElem hRow
  intro j hj hk
  have hbound : j < row p i := by
    rw [← pu, ← model_width gu su, width, List.getD_eq_getElem _ [] hi]
    exact hj
  have hvalue := valueAgree (cell p i j hbound)
  change (u.getD i []).getD j 0 = (v.getD i []).getD j 0 at hvalue
  simpa only [List.getD_eq_getElem _ [] hi, List.getD_eq_getElem _ [] hu,
    List.getD_eq_getElem _ 0 hj, List.getD_eq_getElem _ 0 hk] using hvalue

end CatalogueTableaux

namespace RskHistory

open OMA.S_mo_506584 (cells)
open BenderKnuthRows (Filling Rows Columns)
open RecordingCells (Cell precedes)

def singleLabels {n : ℕ} {p : Nat.Partition n} (T : Filling p) : Prop :=
  ∀ k, (Finset.univ.filter (fun c => T c = k)).card = 1

abbrev Standard {n : ℕ} (p : Nat.Partition n) :=
  {T : Filling p // Rows T ∧ Columns T ∧ singleLabels T}

private theorem fiber_singleton {n : ℕ} {p : Nat.Partition n} {T : Filling p} (hT : singleLabels T)
    (k : Fin n) : ∃ c : cells p, ∀ d : cells p, T d = k ↔ d = c := by
  classical
  obtain ⟨c, hc⟩ := Finset.card_eq_one.mp (hT k)
  refine ⟨c, fun d => ?_⟩
  constructor
  · intro h
    have hd : d ∈ (Finset.univ.filter fun a => T a = k) := Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩
    rw [hc] at hd
    exact Finset.mem_singleton.mp hd
  · intro h
    have hd : d ∈ (Finset.univ.filter fun a => T a = k) := by
      rw [hc]
      exact Finset.mem_singleton.mpr h
    exact (Finset.mem_filter.mp hd).2

noncomputable def labels {n : ℕ} {p : Nat.Partition n} (T : Standard p) : cells p ≃ Fin n :=
  Equiv.ofBijective T.val ⟨by
    intro a b h
    obtain ⟨c,hc⟩ := fiber_singleton T.prop.2.2 (T.val a)
    exact ((hc a).mp rfl).trans ((hc b).mp h.symm).symm, by
    intro k
    obtain ⟨c,hc⟩ := fiber_singleton T.prop.2.2 k
    exact ⟨c, (hc c).mpr rfl⟩⟩

@[simp] theorem labels_apply {n : ℕ} {p : Nat.Partition n} (T : Standard p) (c : cells p) :
    labels T c = T.val c := rfl

theorem equiv_singleLabels {n : ℕ} {p : Nat.Partition n} (L : cells p ≃ Fin n) : singleLabels L := by
  classical
  intro k
  have h : (Finset.univ.filter (fun c => L c = k)) = {L.symm k} := by
    ext c
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    constructor
    · intro hc
      exact L.injective (hc.trans (L.apply_symm_apply k).symm)
    · rintro rfl
      exact L.apply_symm_apply k
  rw [h, Finset.card_singleton]

def ofLabels {n : ℕ} {p : Nat.Partition n} (L : cells p ≃ Fin n) : List Cell :=
  List.ofFn (fun i : Fin n => (L.symm i.rev).val)

theorem length_ofLabels {n : ℕ} {p : Nat.Partition n} (L : cells p ≃ Fin n) : (ofLabels L).length = n :=
  List.length_ofFn

theorem nodup_ofLabels {n : ℕ} {p : Nat.Partition n} (L : cells p ≃ Fin n) : (ofLabels L).Nodup := by
  apply List.nodup_ofFn.mpr
  intro i j h
  exact Fin.rev_injective (L.symm.injective (Subtype.ext h))

theorem mem_ofLabels {n : ℕ} {p : Nat.Partition n} (L : cells p ≃ Fin n) (c : Cell) :
    c ∈ ofLabels L ↔ c ∈ cells p := by
  unfold ofLabels
  rw [List.mem_ofFn]
  constructor
  · rintro ⟨i, rfl⟩
    exact (L.symm i.rev).prop
  · intro hc
    refine ⟨(L ⟨c,hc⟩).rev, ?_⟩
    simp

theorem idx_ofLabels {n : ℕ} {p : Nat.Partition n} (L : cells p ≃ Fin n) (c : cells p) :
    (ofLabels L).idxOf c.val = (L c).rev.val := by
  have hi : (L c).rev.val < (ofLabels L).length := by rw [length_ofLabels]; exact (L c).rev.isLt
  have hget : (ofLabels L)[(L c).rev.val] = c.val := by
    simp only [ofLabels, List.getElem_ofFn]
    change (L.symm (L c).rev.rev).val = c.val
    simp only [Fin.rev_rev, Equiv.symm_apply_apply]
  simpa only [hget] using (nodup_ofLabels L).idxOf_getElem (L c).rev.val hi

def toLabels {n : ℕ} {p : Nat.Partition n} (history : List Cell) (unique : history.Nodup)
    (hcells : ∀ c, c ∈ history ↔ c ∈ cells p) (size : history.length = n) : cells p ≃ Fin n :=
  (Equiv.subtypeEquivRight (fun c => (hcells c).symm)).trans
    (((List.Nodup.getEquiv history unique).symm.trans (finCongr size)).trans Fin.revPerm)

theorem idx_toLabels {n : ℕ} {p : Nat.Partition n} (history : List Cell) (unique : history.Nodup)
    (hcells : ∀ c, c ∈ history ↔ c ∈ cells p) (size : history.length = n) (c : cells p) :
    ((toLabels history unique hcells size) c).rev.val = history.idxOf c.val := by
  let e := List.Nodup.getEquiv history unique
  let d : {c // c ∈ history} := ⟨c.val, (hcells c.val).mpr c.prop⟩
  let i := e.symm d
  have hget : history.get i = c.val := congrArg Subtype.val (e.apply_symm_apply d)
  change (Fin.rev (Fin.rev ((finCongr size) i))).val = _
  simp only [Fin.rev_rev]
  change i.val = history.idxOf c.val
  have hi := unique.idxOf_getElem i.val i.isLt
  change history.idxOf (history.get i) = i.val at hi
  rw [hget] at hi
  exact hi.symm

theorem labels_order {n : ℕ} {p : Nat.Partition n} (history : List Cell) (unique : history.Nodup)
    (hcells : ∀ c, c ∈ history ↔ c ∈ cells p) (size : history.length = n)
    (order : ∀ a b, a ∈ history → b ∈ history → precedes a b → history.idxOf b < history.idxOf a)
    {a b : cells p} (hab : precedes a.val b.val) : toLabels history unique hcells size a < toLabels history unique hcells size b := by
  have ht := order _ _ ((hcells _).mpr a.prop) ((hcells _).mpr b.prop) hab
  apply Fin.rev_lt_rev.mp
  change ((toLabels history unique hcells size) b).rev.val < ((toLabels history unique hcells size) a).rev.val
  rwa [idx_toLabels, idx_toLabels]

def toStandard {n : ℕ} {p : Nat.Partition n} (history : List Cell) (unique : history.Nodup)
    (hcells : ∀ c, c ∈ history ↔ c ∈ cells p) (size : history.length = n)
    (order : ∀ a b, a ∈ history → b ∈ history → precedes a b → history.idxOf b < history.idxOf a) : Standard p := by
  let L := toLabels history unique hcells size
  refine ⟨L, ?_, ?_, equiv_singleLabels L⟩
  · intro a b hr hc
    rcases lt_or_eq_of_le hc with hlt | heq
    · exact (labels_order history unique hcells size order (Or.inl ⟨hr,hlt⟩)).le
    · have he : a = b := Subtype.ext (Prod.ext hr heq)
      rw [he]
  · intro a b hc hr
    exact labels_order history unique hcells size order (Or.inr ⟨hc,hr⟩)

theorem labels_strict {n : ℕ} {p : Nat.Partition n} (T : Standard p) {a b : cells p}
    (h : precedes a.val b.val) : labels T a < labels T b := by
  rcases h with ⟨hsame, hlt⟩ | ⟨hsame, hlt⟩
  · have hval := T.prop.1 a b hsame hlt.le
    exact lt_of_le_of_ne hval (fun he => hlt.ne (congrArg (fun c : cells p => c.val.2) ((labels T).injective he)))
  · exact T.prop.2.1 a b hsame hlt

theorem order_ofStandard {n : ℕ} {p : Nat.Partition n} (T : Standard p)
    {a b : Cell} (ha : a ∈ ofLabels (labels T)) (hb : b ∈ ofLabels (labels T)) (h : precedes a b) :
    (ofLabels (labels T)).idxOf b < (ofLabels (labels T)).idxOf a := by
  let a' : cells p := ⟨a, (mem_ofLabels _ _).mp ha⟩
  let b' : cells p := ⟨b, (mem_ofLabels _ _).mp hb⟩
  change (ofLabels (labels T)).idxOf b'.val < (ofLabels (labels T)).idxOf a'.val
  rw [idx_ofLabels, idx_ofLabels]
  exact Fin.rev_lt_rev.mpr (labels_strict T (a := a') (b := b') h)

theorem of_toLabels {n : ℕ} {p : Nat.Partition n} (history : List Cell) (unique : history.Nodup)
    (hcells : ∀ c, c ∈ history ↔ c ∈ cells p) (size : history.length = n) :
    ofLabels (toLabels history unique hcells size) = history := by
  apply List.ext_getElem (by rw [length_ofLabels, size])
  intro i hi hj
  simp only [ofLabels, List.getElem_ofFn]
  simp [toLabels, List.Nodup.getEquiv]

theorem distinct_standard {n : ℕ} {p : Nat.Partition n} {T U : Standard p}
    (h : ofLabels (labels T) = ofLabels (labels U)) : T = U := by
  apply Subtype.ext
  funext c
  apply Fin.rev_injective
  apply Fin.ext
  change ((labels T) c).rev.val = ((labels U) c).rev.val
  rw [← idx_ofLabels, h, idx_ofLabels]

end RskHistory

namespace RskWordData

open scoped BigOperators
open OMA.S_mo_506584 (cells)
open BenderKnuthRows (Filling Rows Columns)
open RowInsertion (reading)
open TableauLayout (entry layout partition readOrder layout_cells)
open CatalogueTableaux (fromFilling)

abbrev Word (n : ℕ) := Fin n → Fin n

def letters {n : ℕ} (w : Word n) : List ℕ := List.ofFn (fun i => (w i).val)

theorem length_letters {n : ℕ} (w : Word n) : (letters w).length = n := List.length_ofFn

private theorem list_from_fn {n : ℕ} {xs : List ℕ} (length : xs.length = n) :
    List.ofFn (fun i : Fin n => xs.getD i.val 0) = xs := by
  apply List.ext_getElem (by simpa using length.symm)
  intro j _ hj
  simp only [List.getElem_ofFn]
  exact List.getD_eq_getElem xs 0 hj

def ofLetters {n : ℕ} (xs : List ℕ) (length : xs.length = n) (bounded : ∀ x ∈ xs, x < n) : Word n :=
  fun i => ⟨xs.getD i.val 0, bounded _ (InsertionTableau.getD_mem (by simpa [length] using i.isLt))⟩

theorem letters_ofLetters {n : ℕ} (xs : List ℕ) (length : xs.length = n) (bounded : ∀ x ∈ xs, x < n) :
    letters (ofLetters xs length bounded) = xs := list_from_fn length

theorem letters_at {n : ℕ} (w : Word n) (i : Fin n) : (letters w).getD i.val 0 = (w i).val := by
  rw [List.getD_eq_getElem _ _ (by simpa only [length_letters] using i.isLt)]
  simp [letters]

theorem letters_injective {n : ℕ} : Function.Injective (@letters n) := by
  intro a b he
  funext i
  apply Fin.ext
  rw [← letters_at a i, ← letters_at b i, he]

private theorem letters_bound {n : ℕ} (w : Word n) {x : ℕ} (hx : x ∈ letters w) : x < n := by
  obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hx
  exact (w i).isLt

private theorem count_ofFn_card {n : ℕ} (f : Fin n → ℕ) (a : ℕ) :
    (List.ofFn f).count a = (Finset.univ.filter fun i => f i = a).card := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.ofFn_succ, List.count_cons, Finset.card_filter, Fin.sum_univ_succ, ← Finset.card_filter]
    rw [← ih (fun i => f i.succ)]
    by_cases h : f 0 = a
    · simp [h, Nat.add_comm]
    · have h' : a ≠ f 0 := fun he => h he.symm
      simp [h, h']

theorem letters_weight {n : ℕ} (w : Word n) (a : Fin n) :
    (letters w).count a.val = (Finset.univ.filter fun i => w i = a).card := by
  rw [letters, count_ofFn_card]
  congr 1
  ext i
  simp [Fin.ext_iff]

theorem reading_weight {n : ℕ} {rows : List (List ℕ)} (good : InsertionTableau.Semistandard rows)
    (size : (reading rows).length = n) {p : Nat.Partition n} (same : partition rows good size = p)
    (T : Filling p) (value : ∀ c : cells p, entry rows c.val = (T c).val) (a : Fin n) :
    (reading rows).count a.val = (Finset.univ.filter fun c => T c = a).card := by
  subst p
  let e := readOrder rows good size
  have he (i : Fin n) : (reading rows).getD i.val 0 = entry rows (e i).val := by
    exact congrFun (GreeneCover.read_values rows good size) i
  have counts : (List.ofFn (fun i : Fin n => (reading rows).getD i.val 0)).count a.val =
      (Finset.univ.filter fun c => T c = a).card := by
    rw [count_ofFn_card]
    apply Finset.card_bij (fun i _ => e i)
    · intro i hi
      have hf := (Finset.mem_filter.mp hi).2
      rw [he i, value (e i)] at hf
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, Fin.ext hf⟩
    · intro i _ j _ h
      exact e.injective h
    · intro c hc
      let i := e.symm c
      have ei : e i = c := e.apply_symm_apply c
      have hv := (Finset.mem_filter.mp hc).2
      refine ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ei⟩
      rw [he i, ei, value c, hv]
  exact (congrArg (fun l : List ℕ => l.count a.val) (list_from_fn size).symm).trans counts

def rows {n : ℕ} (w : Word n) : List (List ℕ) := (RecordingCells.encode (letters w)).1

def history {n : ℕ} (w : Word n) : List RecordingCells.Cell := (RecordingCells.encode (letters w)).2

theorem good {n : ℕ} (w : Word n) : InsertionTableau.Semistandard (rows w) := (RecordingCells.forward _).1

theorem valid {n : ℕ} (w : Word n) : RecordingCells.Valid (rows w) (history w) := (RecordingCells.forward _).2

theorem size {n : ℕ} (w : Word n) : (reading (rows w)).length = n :=
  (RskContent.reading_length _).trans (length_letters w)

def shape {n : ℕ} (w : Word n) : Nat.Partition n := partition (rows w) (good w) (size w)

theorem shape_covers (n : ℕ) : KostkaShapeSymmetry.ShapeCovers (@shape n) := by
  intro w r hr
  have he : KnuthWordCover.ofList (letters w) = fun i : Fin n => (w i).val := funext (letters_at w)
  simpa only [he, KostkaShapeSymmetry.rowSum, shape] using GreeneCover.covers_of_model (good w) (RskContent.reading_equiv _)
    (length_letters w) (size w) r hr

theorem entry_mem_reading {rows : List (List ℕ)} {c : RecordingCells.Cell} (hc : c ∈ layout rows) :
    entry rows c ∈ reading rows := by
  rw [← TableauLayout.reading_entries]
  exact List.mem_map.mpr ⟨c,hc,rfl⟩

def positive {n : ℕ} (w : Word n) : Filling (shape w) := fun c => ⟨entry (rows w) c.val, by
  have hc : c.val ∈ layout (rows w) := (layout_cells _ _ _ c.val).mpr c.prop
  have hx := entry_mem_reading hc
  have hcount := List.count_pos_iff.mpr hx
  rw [show (reading (rows w)).count (entry (rows w) c.val) = (letters w).count _ from RskContent.weights _ _] at hcount
  exact letters_bound w (List.count_pos_iff.mp hcount)⟩

theorem positive_rows {n : ℕ} (w : Word n) : Rows (positive w) := by
  intro a b hr hc
  exact GreeneCover.entry_mono_rows a b hr hc

theorem positive_cols {n : ℕ} (w : Word n) : Columns (positive w) := by
  intro a b hc hr
  exact GreeneCover.entry_strict_columns a b hc hr

theorem positive_weight {n : ℕ} (w : Word n) (a : Fin n) :
    (Finset.univ.filter fun c => positive w c = a).card = (Finset.univ.filter fun i => w i = a).card := by
  have hc := reading_weight (good w) (size w) (p := shape w) rfl (positive w) (fun _ => rfl) a
  rw [← hc, show (reading (rows w)).count a.val = (letters w).count a.val from RskContent.weights _ _, letters_weight]

end RskWordData

namespace RskBijection

open OMA.S_mo_506584 (cells)
open BenderKnuthRows (Filling Rows Columns)
open TableauLayout (partition entry layout layout_cells)
open RowInsertion (reading)
open RskWordData (Word letters rows history good valid size shape positive)
open KostkaShapeSymmetry (hasContent)

abbrev Words {n : ℕ} (p : Nat.Partition n) (q : Fin n → ℕ) :=
  {w : Word n // hasContent q w ∧ shape w = p}

abbrev Weighted {n : ℕ} (p : Nat.Partition n) (q : Fin n → ℕ) :=
  {T : Filling p // Rows T ∧ Columns T ∧ ∀ k, (Finset.univ.filter fun c => T c = k).card = q k}

private def positiveAt {n : ℕ} (w : Word n) (p : Nat.Partition n) (hp : shape w = p) : Filling p :=
  fun c => positive w ⟨c.val, by rw [hp]; exact c.prop⟩

private theorem positiveAt_prop {n : ℕ} (w : Word n) (p : Nat.Partition n) (hp : shape w = p)
    (q : Fin n → ℕ) (hq : hasContent q w) :
    Rows (positiveAt w p hp) ∧ Columns (positiveAt w p hp) ∧
      ∀ k, (Finset.univ.filter fun c => positiveAt w p hp c = k).card = q k := by
  subst p
  exact ⟨RskWordData.positive_rows w, RskWordData.positive_cols w,
    fun k => (RskWordData.positive_weight w k).trans (hq k)⟩

private theorem history_mem {n : ℕ} (w : Word n) (p : Nat.Partition n) (hp : shape w = p) (c : RecordingCells.Cell) :
    c ∈ history w ↔ c ∈ cells p := by
  subst p
  exact ((valid w).cells c).trans (layout_cells _ _ _ c)

private theorem history_size {n : ℕ} (w : Word n) : (history w).length = n :=
  (RskContent.history_length _).trans (RskWordData.length_letters w)

private def recordAt {n : ℕ} (w : Word n) (p : Nat.Partition n) (hp : shape w = p) : RskHistory.Standard p :=
  RskHistory.toStandard (history w) (valid w).unique (history_mem w p hp) (history_size w) (valid w).order

private theorem history_of_recordAt {n : ℕ} (w : Word n) (p : Nat.Partition n) (hp : shape w = p) :
    RskHistory.ofLabels (RskHistory.labels (recordAt w p hp)) = history w := by
  have hh : RskHistory.labels (recordAt w p hp) =
      RskHistory.toLabels (history w) (valid w).unique (history_mem w p hp) (history_size w) := by
    apply Equiv.ext
    intro c
    rfl
  rw [hh, RskHistory.of_toLabels]

def pairs {n : ℕ} {p : Nat.Partition n} {q : Fin n → ℕ} (w : Words p q) :
    Weighted p q × RskHistory.Standard p :=
  (⟨positiveAt w.val p w.prop.2, positiveAt_prop w.val p w.prop.2 q w.prop.1⟩,
    recordAt w.val p w.prop.2)

private theorem pairs_injective {n : ℕ} (p : Nat.Partition n) (q : Fin n → ℕ) :
    Function.Injective (@pairs n p q) := by
  intro u v same
  apply Subtype.ext
  apply RskWordData.letters_injective
  apply RecordingCells.injective
  apply Prod.ext
  · exact CatalogueTableaux.models_equal (good u.val) (good v.val) (size u.val) (size v.val) u.prop.2 v.prop.2
      (fun c => congrArg (fun pair : Weighted p q × RskHistory.Standard p => (pair.1.val c).val) same)
  · have hrec := congrArg (fun pair : Weighted p q × RskHistory.Standard p => RskHistory.ofLabels (RskHistory.labels pair.2)) same
    change RskHistory.ofLabels (RskHistory.labels (recordAt u.val p u.prop.2)) =
      RskHistory.ofLabels (RskHistory.labels (recordAt v.val p v.prop.2)) at hrec
    rwa [history_of_recordAt, history_of_recordAt] at hrec

private theorem pairs_surjective {n : ℕ} (p : Nat.Partition n) (q : Fin n → ℕ) :
    Function.Surjective (@pairs n p q) := by
  rintro ⟨T,Q⟩
  let after := CatalogueTableaux.fromFilling p T.val
  let record := RskHistory.ofLabels (RskHistory.labels Q)
  have semistandard : InsertionTableau.Semistandard after := CatalogueTableaux.from_standard p T.val T.prop.1 T.prop.2.1
  have hsize : (reading after).length = n := CatalogueTableaux.from_length p T.val
  have hp : partition after semistandard hsize = p := CatalogueTableaux.from_shape p T.val T.prop.1 T.prop.2.1
  have cellIff (c : RecordingCells.Cell) : c ∈ layout after ↔ c ∈ cells p := by
    rw [layout_cells after semistandard hsize, hp]
  have markValid : RecordingCells.Valid after record := ⟨RskHistory.nodup_ofLabels _,
    fun c => (RskHistory.mem_ofLabels _ c).trans (cellIff c).symm,
    fun a b => RskHistory.order_ofStandard Q (a := a) (b := b)⟩
  obtain ⟨raw, hr⟩ := RecordingCells.onto semistandard markValid
  have afterRaw : (RecordingCells.encode raw).1 = after := congrArg Prod.fst hr
  have recordRaw : (RecordingCells.encode raw).2 = record := congrArg Prod.snd hr
  have rawSize : raw.length = n := by
    have hlen := RskContent.reading_length raw
    rw [afterRaw] at hlen
    exact hlen.symm.trans hsize
  have hweights (a : ℕ) : (reading after).count a = raw.count a := by
    rw [← afterRaw]
    exact RskContent.weights raw a
  have rawBound : ∀ a ∈ raw, a < n := by
    intro a ha
    have hm := List.count_pos_iff.mpr ha
    rw [← hweights] at hm
    have heard : a ∈ reading after := List.count_pos_iff.mp hm
    rw [← TableauLayout.reading_entries] at heard
    obtain ⟨c, hc, rfl⟩ := List.mem_map.mp heard
    let d : cells p := ⟨c, (cellIff c).mp hc⟩
    change entry after d.val < n
    rw [CatalogueTableaux.entry_from p T.val d]
    exact (T.val d).isLt
  let w := RskWordData.ofLetters raw rawSize rawBound
  have lettersW : letters w = raw := RskWordData.letters_ofLetters _ _ _
  have rowsW : rows w = after := by unfold rows; rw [lettersW, afterRaw]
  have historyW : history w = record := by unfold history; rw [lettersW, recordRaw]
  have shapeW : shape w = p := by
    apply Nat.Partition.ext
    change (↑((rows w).map List.length) : Multiset ℕ) = p.parts
    rw [rowsW, CatalogueTableaux.widths_from, CatalogueTableaux.partsList_parts]
  have weightW : hasContent q w := by
    intro k
    change (Finset.univ.filter fun i => w i = k).card = q k
    rw [← RskWordData.letters_weight, lettersW, ← hweights]
    exact (RskWordData.reading_weight semistandard hsize hp T.val (CatalogueTableaux.entry_from p T.val) k).trans (T.prop.2.2 k)
  refine ⟨⟨w, weightW, shapeW⟩, ?_⟩
  apply Prod.ext
  · apply Subtype.ext
    funext c
    apply Fin.ext
    change entry (rows w) c.val = (T.val c).val
    rw [rowsW, CatalogueTableaux.entry_from p T.val c]
  · apply RskHistory.distinct_standard
    change RskHistory.ofLabels (RskHistory.labels (recordAt w p shapeW)) = record
    rw [history_of_recordAt, historyW]

noncomputable def equivalence {n : ℕ} (p : Nat.Partition n) (q : Fin n → ℕ) :
    Words p q ≃ Weighted p q × RskHistory.Standard p :=
  Equiv.ofBijective pairs ⟨pairs_injective p q, pairs_surjective p q⟩

end RskBijection

namespace RskComplete

open OMA.S_mo_506584 (numSYT kostka)
open BenderKnuthRows (Rows Columns)
open KostkaShapeSymmetry (ShapeCounts shapeClass extendContent extend_at)

theorem shape_counts (n : ℕ) : ShapeCounts (@RskWordData.shape n) := by
  classical
  intro q p
  have hw : (shapeClass RskWordData.shape q p).card = Fintype.card (RskBijection.Words p q) := by
    rw [Fintype.card_subtype]
    congr 1
  have ht : Fintype.card (RskBijection.Weighted p q) = kostka p (extendContent q) := by
    rw [Fintype.card_subtype, OMA.S_mo_506584.kostka]
    congr 1
    ext T
    simp [Rows, Columns, extend_at]
  have hs : Fintype.card (RskHistory.Standard p) = numSYT p := by
    rw [Fintype.card_subtype, OMA.S_mo_506584.numSYT, OMA.S_mo_506584.kostka]
    congr 1
    ext T
    simp [Rows, Columns, RskHistory.singleLabels]
  rw [hw, Fintype.card_congr (RskBijection.equivalence p q), Fintype.card_prod, ht, hs, Nat.mul_comm]

end RskComplete


/-! Step proof (proverF2t for @YevhenDiachenko0): the unit shift of one box from letter
`receiver + 1` to letter `receiver` is a single equalizing transfer, so the root's coupling
`KostkaSymmetryBridge.all_transfers` and its event inequality `coupling_event_le` compare the two
word probabilities; the RSK count turns each probability into the Kostka sum divided by the
content multinomial, and the two multinomials differ by the factor `(weight receiver + 1) / weight (receiver + 1)`. -/

namespace StepMo506584H2

open scoped BigOperators
open OMA.S_mo_506584 (row Dom kostka numSYT)
open KostkaCouplingChain (Word mass contentMultinomial coupled)
open KostkaShapeSymmetry
open KostkaShapeMain (sufficient sufficient_iff)

open Classical in
theorem content_identity {n : ℕ} (shape : Word n → Nat.Partition n) (covers : ShapeCovers shape)
    (counts : ShapeCounts shape) (ν : Nat.Partition n) (q : Fin n → ℕ) :
    (∑ w : Word n, if sufficient ν w then mass q w else 0) =
      ((∑ μ ∈ Finset.univ.filter (fun μ : Nat.Partition n => Dom μ ν),
        numSYT μ * kostka μ (extendContent q) : ℕ) : ℚ) / contentMultinomial q := by
  let L := Finset.univ.filter (fun μ : Nat.Partition n => Dom μ ν)
  let S := Finset.univ.filter (fun w : Word n => hasContent q w ∧ Dom (shape w) ν)
  have hmap : (S : Set (Word n)).MapsTo shape L := by
    intro w hw
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hw).2.2⟩
  have hfiber (μ : Nat.Partition n) (hl : μ ∈ L) :
      S.filter (fun w => shape w = μ) = shapeClass shape q μ := by
    ext w
    have hd := (Finset.mem_filter.mp hl).2
    rw [mem_class]
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · exact fun h => ⟨h.1.1, h.2⟩
    · exact fun h => ⟨⟨h.1, h.2.symm ▸ hd⟩, h.2⟩
  calc
    _ = ∑ w ∈ S, (1 : ℚ) / contentMultinomial q := by
      rw [Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro w _
      rw [sufficient_iff shape covers, mass_as_content]
      by_cases h₁ : hasContent q w <;> by_cases h₂ : Dom (shape w) ν <;> simp [h₁, h₂]
    _ = ∑ μ ∈ L, ∑ w ∈ S.filter (fun w => shape w = μ), (1 : ℚ) / contentMultinomial q := by
      rw [Finset.sum_fiberwise_of_maps_to hmap]
    _ = ∑ μ ∈ L, ((numSYT μ * kostka μ (extendContent q) : ℕ) : ℚ) / contentMultinomial q := by
      apply Finset.sum_congr rfl
      intro μ hμ
      rw [hfiber μ hμ]
      simp only [Finset.sum_const, nsmul_eq_mul, counts q μ, mul_one_div]
    _ = _ := by rw [Nat.cast_sum, Finset.sum_div]

open Classical in
theorem coupled_le {n : ℕ} (ν : Nat.Partition n) {x y : Fin n → ℕ} (h : coupled x y) :
    (∑ w : Word n, if sufficient ν w then mass x w else 0) ≤
      ∑ w : Word n, if sufficient ν w then mass y w else 0 := by
  obtain ⟨C, hC, hrow, hcol, himp⟩ := h
  refine OMA.R_mo_506584_R2.coupling_event_le (sufficient ν) (sufficient ν) (mass x) (mass y) C
    hC hrow hcol ?_
  intro u v hp hu r hr
  obtain ⟨mark, hc, hn⟩ := hu r hr
  obtain ⟨mark', hc', hcc⟩ := himp u v hp r hr mark hc
  exact ⟨mark', hc', hn.trans hcc⟩

theorem factorial_shift (a b : ℕ) (hb : 0 < b) :
    (a + 1).factorial * (b - 1).factorial * b = a.factorial * b.factorial * (a + 1) := by
  obtain ⟨c, rfl⟩ : ∃ c, b = c + 1 := ⟨b - 1, by omega⟩
  simp only [Nat.add_sub_cancel, Nat.factorial_succ]
  ring

theorem prod_shift {n : ℕ} (f g : Fin n → ℕ) (i j : Fin n) (hij : i ≠ j)
    (hrest : ∀ k, k ≠ i → k ≠ j → g k = f k) (hb : 0 < f j) (hgi : g i = f i + 1) (hgj : g j = f j - 1) :
    (∏ k, ((g k).factorial : ℚ)) * (f j : ℚ) = (∏ k, ((f k).factorial : ℚ)) * ((f i : ℚ) + 1) := by
  have hj : j ∈ Finset.univ.erase i := Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ j⟩
  have split (h : Fin n → ℕ) : (∏ k, ((h k).factorial : ℚ)) =
      ((h i).factorial : ℚ) * (((h j).factorial : ℚ) *
        ∏ k ∈ (Finset.univ.erase i).erase j, ((h k).factorial : ℚ)) := by
    rw [← Finset.mul_prod_erase Finset.univ (fun k => ((h k).factorial : ℚ)) (Finset.mem_univ i),
      ← Finset.mul_prod_erase (Finset.univ.erase i) (fun k => ((h k).factorial : ℚ)) hj]
  have hrestprod : ∏ k ∈ (Finset.univ.erase i).erase j, ((g k).factorial : ℚ) =
      ∏ k ∈ (Finset.univ.erase i).erase j, ((f k).factorial : ℚ) := by
    apply Finset.prod_congr rfl
    intro k hk
    have hkj := Finset.ne_of_mem_erase hk
    have hki := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hk)
    rw [hrest k hki hkj]
  have hnat := factorial_shift (f i) (f j) hb
  have hq : ((f i + 1).factorial : ℚ) * ((f j - 1).factorial : ℚ) * (f j : ℚ) =
      ((f i).factorial : ℚ) * ((f j).factorial : ℚ) * ((f i : ℚ) + 1) := by
    exact_mod_cast hnat
  rw [split g, split f, hrestprod, hgi, hgj]
  calc _ = (((f i + 1).factorial : ℚ) * ((f j - 1).factorial : ℚ) * (f j : ℚ)) *
        ∏ k ∈ (Finset.univ.erase i).erase j, ((f k).factorial : ℚ) := by ring
    _ = _ := by rw [hq]; ring

end StepMo506584H2

open Classical in
theorem OMA.solution : OMA.R_mo_506584_R1.H2 := by
  intro size threshold weight receiver hlt hpos hle
  intro shifted massOf
  let n := size
  let R : Fin size := ⟨receiver, by omega⟩
  let R1 : Fin size := ⟨receiver + 1, hlt⟩
  have hRR : R ≠ R1 := by
    intro h
    have := congrArg Fin.val h
    simp [R, R1] at this
  let q : Fin size → ℕ := fun i => weight i.val
  let q' : Fin size → ℕ := fun i => shifted i.val
  have hq'R : q' R = weight receiver + 1 := by simp [q', R, shifted]
  have hq'R1 : q' R1 = weight (receiver + 1) - 1 := by simp [q', R1, shifted]
  have hrest : ∀ k, k ≠ R → k ≠ R1 → q' k = q k := by
    intro k h1 h2
    have h1' : k.val ≠ receiver := fun h => h1 (Fin.ext h)
    have h2' : k.val ≠ receiver + 1 := fun h => h2 (Fin.ext h)
    simp [q', q, shifted, h1', h2']
  -- the shift is one equalizing transfer from `q'` back to `q`
  have heq : IntegerTransfers.equalize q' q := by
    refine ⟨R, R1, Fin.mk_lt_mk.mpr (Nat.lt_succ_self _), by rw [hq'R, hq'R1]; omega, ?_⟩
    funext k
    unfold IntegerTransfers.transfer
    by_cases h1 : k = R
    · subst h1; rw [if_pos rfl, hq'R]; show weight receiver = _; omega
    · by_cases h2 : k = R1
      · subst h2; rw [if_neg h1, if_pos rfl, hq'R1]; show weight (receiver + 1) = _; omega
      · rw [if_neg h1, if_neg h2, hrest k h1 h2]
  have sym : KostkaSymmetryBridge.contentSymmetry := fun m c s =>
    KostkaShapeSymmetry.perm_coupling (@RskWordData.shape m) (RskWordData.shape_covers m)
      (RskComplete.shape_counts m) c s
  have hcoup : KostkaCouplingChain.coupled q q' := KostkaSymmetryBridge.all_transfers sym heq
  have hle' := StepMo506584H2.coupled_le threshold hcoup
  rw [StepMo506584H2.content_identity _ (RskWordData.shape_covers size) (RskComplete.shape_counts size),
    StepMo506584H2.content_identity _ (RskWordData.shape_covers size) (RskComplete.shape_counts size)] at hle'
  have hk (c : Fin size → ℕ) (c' : ℕ → ℕ) (hc : ∀ a : Fin size, c a = c' a.val) :
      (∑ μ ∈ Finset.univ.filter (fun μ : Nat.Partition size => OMA.S_mo_506584.Dom μ threshold),
        OMA.S_mo_506584.numSYT μ * OMA.S_mo_506584.kostka μ (KostkaShapeSymmetry.extendContent c)) =
      massOf c' := by
    apply Finset.sum_congr rfl
    intro μ _
    rw [BenderKnuthKostka.weights_congr μ (w' := c') (fun a => (KostkaShapeSymmetry.extend_at c a).trans (hc a))]
  rw [hk q weight (fun _ => rfl), hk q' shifted (fun _ => rfl)] at hle'
  -- clear the multinomials
  have hpq : (0 : ℚ) < ∏ k, ((q k).factorial : ℚ) :=
    Finset.prod_pos fun k _ => by exact_mod_cast Nat.factorial_pos _
  have hpq' : (0 : ℚ) < ∏ k, ((q' k).factorial : ℚ) :=
    Finset.prod_pos fun k _ => by exact_mod_cast Nat.factorial_pos _
  have hnf : (0 : ℚ) < (size.factorial : ℚ) := by exact_mod_cast Nat.factorial_pos _
  unfold KostkaCouplingChain.contentMultinomial at hle'
  rw [div_div_eq_mul_div, div_div_eq_mul_div, div_le_div_iff_of_pos_right hnf] at hle'
  have hrel := StepMo506584H2.prod_shift q q' R R1 hRR (fun k h1 h2 => hrest k h1 h2) hpos hq'R hq'R1
  have hqR : q R = weight receiver := rfl
  have hqR1 : q R1 = weight (receiver + 1) := rfl
  rw [hqR, hqR1] at hrel
  have hb : (0 : ℚ) ≤ (weight (receiver + 1) : ℚ) := by positivity
  have key : (weight (receiver + 1) : ℚ) * (massOf weight : ℚ) * ∏ k, ((q k).factorial : ℚ) ≤
      ((weight receiver : ℚ) + 1) * (massOf shifted : ℚ) * ∏ k, ((q k).factorial : ℚ) := by
    calc _ = (weight (receiver + 1) : ℚ) * ((massOf weight : ℚ) * ∏ k, ((q k).factorial : ℚ)) := by ring
      _ ≤ (weight (receiver + 1) : ℚ) * ((massOf shifted : ℚ) * ∏ k, ((q' k).factorial : ℚ)) :=
        mul_le_mul_of_nonneg_left hle' hb
      _ = (massOf shifted : ℚ) * ((∏ k, ((q' k).factorial : ℚ)) * (weight (receiver + 1) : ℚ)) := by ring
      _ = (massOf shifted : ℚ) * ((∏ k, ((q k).factorial : ℚ)) * ((weight receiver : ℚ) + 1)) := by rw [hrel]
      _ = _ := by ring
  have := le_of_mul_le_mul_right key hpq
  exact_mod_cast this
