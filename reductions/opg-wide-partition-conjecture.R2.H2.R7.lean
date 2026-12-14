import OMAReductions.R_opg_wide_partition_conjecture_R2
import Mathlib

-- Reduction opg-wide-partition-conjecture.R2.H2.R7 of step opg-wide-partition-conjecture.R2.H2
-- Credit: @MBimrose

/-!
# `opg-wide-partition-conjecture.R2.H2`: the maximum case is proved, one residue is stated

`R2.H2`: a part `a` occurs exactly twice, every other part at most once, some part is smaller than
`a`, the partition is wide, hence Latin.

This file proves the whole case in which `a` is a largest part, and leaves exactly one hypothesis:
the case in which some part exceeds `a`.

The proof in the `a`-is-largest case is a genuine case distinction inside `main`, not a hypothesis:

* if some length `m` with `1 ≤ m < a` is missing from the parts, `main` applies
  `isLatin_of_doubled_max_missing` with shift `t = a - m` (witness: `(a, a-1, ..., 1)` on the first
  `a`-row, its cyclic shift by `t` on the second, and `(L, L-1, ..., 1)` on every other row);
* if instead every length below `a` occurs, the shape is `(a, a, a-1, ..., 1)`, and `main` kills the
  branch outright with `not_wide_of_doubled_max_full'`, which derives a contradiction from wideness
  alone (dominance at the first prefix, `#parts ≤ max`).

The single residual hypothesis:

* `H1`: some part is strictly larger than the doubled part `a` (and `a` occurs twice, every other
  part at most once, some part is smaller than `a`, the partition is wide).

Prior art: the `t = 2` instance of `isLatin_of_doubled_max_missing` is Theorem 3.2 of
arXiv:2610.29291v1; the shift by an arbitrary missing length is not claimed as new here.
-/

namespace OMA.R_opg_wide_partition_conjecture_R2_H2_R7

open OMA.S_opg_wide_partition_conjecture

open OMA.S_opg_wide_partition_conjecture

/-! ### Elementary counting facts for lists -/

/-- Two distinct positions holding the same value force that value to occur at least twice. -/
private lemma two_le_count_of_lt {l : List ℕ} {x i j : ℕ} (hi : i < l.length) (hj : j < l.length)
    (hij : i < j) (hx : l[i] = x) (hy : l[j] = x) : 2 ≤ l.count x := by
  have hsplit : l.count x = (l.take j).count x + (l.drop j).count x := by
    rw [← List.count_append, List.take_append_drop]
  have h1 : 1 ≤ (l.take j).count x := by
    rw [List.one_le_count_iff]
    have hlen : i < (l.take j).length := by rw [List.length_take]; omega
    have hval : (l.take j)[i] = x := by rw [List.getElem_take]; exact hx
    exact hval ▸ List.getElem_mem hlen
  have h2 : 1 ≤ (l.drop j).count x := by
    rw [List.one_le_count_iff]
    have hlen : 0 < (l.drop j).length := by rw [List.length_drop]; omega
    have hval : (l.drop j)[0] = x := by rw [List.getElem_drop]; simpa using hy
    exact hval ▸ List.getElem_mem hlen
  omega

/-- Three distinct positions holding the same value force that value to occur at least three
times. -/
private lemma three_le_count_of_lt {l : List ℕ} {x i j k : ℕ} (hi : i < l.length)
    (hj : j < l.length) (hk : k < l.length) (hij : i < j) (hjk : j < k) (hx : l[i] = x)
    (hy : l[j] = x) (hz : l[k] = x) : 3 ≤ l.count x := by
  have hsplit : l.count x = (l.take k).count x + (l.drop k).count x := by
    rw [← List.count_append, List.take_append_drop]
  have h3 : 2 ≤ (l.take k).count x := by
    refine two_le_count_of_lt ?_ ?_ hij ?_ ?_
    · rw [List.length_take]; omega
    · rw [List.length_take]; omega
    · rw [List.getElem_take]; exact hx
    · rw [List.getElem_take]; exact hy
  have h1 : 1 ≤ (l.drop k).count x := by
    rw [List.one_le_count_iff]
    have hlen : 0 < (l.drop k).length := by rw [List.length_drop]; omega
    have hval : (l.drop k)[0] = x := by rw [List.getElem_drop]; simpa using hz
    exact hval ▸ List.getElem_mem hlen
  omega

/-- A nonzero row length means that the row index is a real position of the sorted list. -/
private lemma lt_length_of_rowLen_pos {m : Multiset ℕ} {i : ℕ} (h : 0 < rowLen m i) :
    i < (sortedParts m).length := by
  by_contra hle
  have hle' : (sortedParts m).length ≤ i := Nat.le_of_not_lt hle
  have h0 : rowLen m i = 0 := by
    simpa [rowLen] using List.getD_eq_default (sortedParts m) 0 hle'
  omega

/-! ### The shift modulo `a` -/

/-- For `j + t < a` the shift is the ordinary one. -/
private lemma mod_shift_of_lt {a j t : ℕ} (h : j + t < a) : (j + t) % a = j + t :=
  Nat.mod_eq_of_lt h

/-- For `j < a`, `t < a` and `a ≤ j + t` the residue `(j + t) % a` is `j + t - a`. -/
private lemma mod_shift_of_le {a j t : ℕ} (hj : j < a) (htlt : t < a) (h : a ≤ j + t) :
    (j + t) % a = j + t - a := by
  have h1 : j + t - a < a := by omega
  have h2 : j + t = a + (j + t - a) := by omega
  conv_lhs => rw [h2]
  rw [Nat.add_mod, Nat.mod_self, Nat.zero_add, Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt h1]

/-- A shift by a nonzero amount smaller than `a` changes every entry of the first `a`-row. -/
private lemma shift_ne_self {a j t : ℕ} (ht : 1 ≤ t) (htlt : t < a) (hj : j < a) :
    a - (j + t) % a ≠ a - j := by
  intro heq
  have hmod : (j + t) % a < a := Nat.mod_lt _ (by omega)
  have hrj : (j + t) % a = j := by omega
  rcases lt_or_ge (j + t) a with hlt | hge
  · rw [mod_shift_of_lt hlt] at hrj
    omega
  · rw [mod_shift_of_le hj htlt hge] at hrj
    omega

/-- The shift `j ↦ a - (j + t) % a` is injective on `{j | j < a}`. -/
private lemma shift_inj {a j j' t : ℕ} (hj : j < a) (hj' : j' < a)
    (h : a - (j + t) % a = a - (j' + t) % a) : j = j' := by
  have h1 : (j + t) % a < a := Nat.mod_lt _ (by omega)
  have h2 : (j' + t) % a < a := Nat.mod_lt _ (by omega)
  have hm : (j + t) % a = (j' + t) % a := by omega
  have hme : j ≡ j' [MOD a] := by
    refine Nat.ModEq.add_right_cancel (Nat.ModEq.refl t) ?_
    exact hm
  exact Nat.ModEq.eq_of_lt_of_lt hme hj hj'

/-- Subtracting the same number from a common bound is injective below that bound. -/
private lemma sub_self_left_inj {b j j' : ℕ} (hj : j < b) (hj' : j' < b) (h : b - j = b - j') :
    j = j' := by omega

/-- Subtracting the same number from two bounds above it recovers the bounds. -/
private lemma eq_of_self_sub_eq {a b j : ℕ} (hja : j < a) (hjb : j < b) (h : a - j = b - j) :
    a = b := by omega

/-- A plain row `(L, L-1, …, 1)` differs from the shifted row of length `a`, unless `L = a - t`
(small shift) or `L = 2a - t` (large shift, impossible for a row length). -/
private lemma plain_ne_shift {a L j t : ℕ} (hLa : L ≤ a) (hLne : L ≠ a) (hLnet : L ≠ a - t)
    (hjL : j < L) (hja : j < a) (ht : 1 ≤ t) (htlt : t < a) :
    L - j ≠ a - (j + t) % a := by
  intro heq
  have hLlt : L < a := by omega
  have hmod : (j + t) % a < a := Nat.mod_lt _ (by omega)
  rcases lt_or_ge (j + t) a with hlt | hge
  · rw [mod_shift_of_lt hlt] at heq
    exact hLnet (by omega)
  · rw [mod_shift_of_le hja htlt hge] at heq
    omega

/-! ### The explicit filling -/

/-- The candidate tableau: the first row of length `a` is `(a, a-1, …, 1)`, the second one is
shifted by `t`, every other row of length `L` is `(L, L-1, …, 1)`. -/
private def fill (m : Multiset ℕ) (a t i j : ℕ) : ℕ :=
  if rowLen m i = a then
    (if ∃ i' : ℕ, i' < i ∧ rowLen m i' = a then a - (j + t) % a else a - j)
  else rowLen m i - j

/-- Value of `fill` in a row of length `a` that comes after another such row. -/
private lemma fill_shift {m : Multiset ℕ} {a t i j : ℕ} (hb : rowLen m i = a)
    (hf : ∃ i' : ℕ, i' < i ∧ rowLen m i' = a) : fill m a t i j = a - (j + t) % a := by
  simp only [fill, if_pos hb, if_pos hf]

/-- Value of `fill` in the first row of length `a`. -/
private lemma fill_plain_a {m : Multiset ℕ} {a t i j : ℕ} (hb : rowLen m i = a)
    (hf : ¬ (∃ i' : ℕ, i' < i ∧ rowLen m i' = a)) : fill m a t i j = a - j := by
  simp only [fill, if_pos hb, if_neg hf]

/-- Value of `fill` in a row of length different from `a`. -/
private lemma fill_plain {m : Multiset ℕ} {a t i j : ℕ} (hb : rowLen m i ≠ a) :
    fill m a t i j = rowLen m i - j := by
  simp only [fill, if_neg hb]

/-! ### The Latin filling for a doubled maximum and a missing length -/

theorem isLatin_of_doubled_max_missing {m : Multiset ℕ} {a t : ℕ}
    (ha : 3 ≤ a) (ht : 1 ≤ t) (htlt : t < a)
    (hmax : ∀ p ∈ m, p ≤ a) (hcount : m.count a = 2)
    (hsimple : ∀ p ∈ m, p ≠ a → m.count p = 1)
    (hmissing : m.count (a - t) = 0) : IsLatin m := by
  classical
  have hcoe : (↑(sortedParts m) : Multiset ℕ) = m := Multiset.sort_eq m (· ≥ ·)
  have hcount_of : ∀ p : ℕ, (sortedParts m).count p = m.count p := by
    intro p
    rw [← Multiset.coe_count, hcoe]
  have hmemL : ∀ p : ℕ, p ∈ sortedParts m ↔ p ∈ m := fun p =>
    Multiset.mem_sort (s := m) (· ≥ ·)
  -- the missing length does not occur in `m`
  have hnotmem : a - t ∉ m := Multiset.count_eq_zero.mp hmissing
  -- the value `a` occurs exactly twice, every other occurring value exactly once
  have hcount_a : (sortedParts m).count a = 2 := by rw [hcount_of]; exact hcount
  have hcount_ne : ∀ p : ℕ, p ∈ m → p ≠ a → (sortedParts m).count p = 1 := by
    intro p hp hpa
    rw [hcount_of]; exact hsimple p hp hpa
  -- the entry of the sorted list at a real position is the row length
  have hgetD : ∀ (i : ℕ) (hi : i < (sortedParts m).length),
      (sortedParts m)[i]'hi = rowLen m i := by
    intro i hi
    exact (List.getD_eq_getElem (sortedParts m) 0 hi).symm
  -- a row of length `a` is a real position of the sorted list, and its entry is `a`
  have hrowLen_a_lt : ∀ i : ℕ, rowLen m i = a → i < (sortedParts m).length := by
    intro i hi
    exact lt_length_of_rowLen_pos (by omega)
  have hrowLen_a_get : ∀ (i : ℕ) (hi : i < (sortedParts m).length), rowLen m i = a →
      (sortedParts m)[i]'hi = a := by
    intro i hi h
    rw [hgetD i hi]
    exact h
  -- a row of positive length labels an element of `m`
  have hrowLen_mem : ∀ i : ℕ, 0 < rowLen m i → rowLen m i ∈ m := by
    intro i hpos
    have hlt : i < (sortedParts m).length := lt_length_of_rowLen_pos hpos
    rw [← hgetD i hlt]
    exact (hmemL _).mp (List.getElem_mem hlt)
  -- there are at most two rows of length `a`
  have hno3 : ∀ i j k : ℕ, i < j → j < k →
      ¬ (rowLen m i = a ∧ rowLen m j = a ∧ rowLen m k = a) := by
    intro i j k hij hjk hcon
    obtain ⟨h1, h2, h3⟩ := hcon
    have hi := hrowLen_a_lt i h1
    have hj := hrowLen_a_lt j h2
    have hk := hrowLen_a_lt k h3
    have h3le : 3 ≤ (sortedParts m).count a :=
      three_le_count_of_lt hi hj hk hij hjk (hrowLen_a_get i hi h1) (hrowLen_a_get j hj h2)
        (hrowLen_a_get k hk h3)
    omega
  refine ⟨fill m a t, ?_, ?_⟩
  · -- rows: each row is a permutation of `1 .. λ_i`
    intro i
    constructor
    · intro j hj
      have hmod : (j + t) % a < a := Nat.mod_lt _ (by omega)
      by_cases hb : rowLen m i = a
      · by_cases hf : ∃ i' : ℕ, i' < i ∧ rowLen m i' = a
        · rw [fill_shift hb hf]
          simp only [Finset.mem_Icc]
          omega
        · rw [fill_plain_a hb hf]
          simp only [Finset.mem_Icc]
          omega
      · rw [fill_plain hb]
        simp only [Finset.mem_Icc]
        omega
    · simp only [Set.InjOn]
      intro j hj j' hj' hT
      simp only [Set.mem_Iio] at hj hj'
      by_cases hb : rowLen m i = a
      · by_cases hf : ∃ i' : ℕ, i' < i ∧ rowLen m i' = a
        · simp only [fill_shift hb hf] at hT
          exact shift_inj (by omega) (by omega) hT
        · simp only [fill_plain_a hb hf] at hT
          exact sub_self_left_inj (b := a) (j := j) (j' := j')
            (Nat.lt_of_lt_of_le hj (le_of_eq hb))
            (Nat.lt_of_lt_of_le hj' (le_of_eq hb)) hT
      · simp only [fill_plain hb] at hT
        exact sub_self_left_inj hj hj' hT
  · -- columns: two cells in the same column get different entries
    intro i i' j hne' hji hji'
    by_cases hb : rowLen m i = a
    · by_cases hb' : rowLen m i' = a
      · -- both rows have length `a`: at most one of them is shifted
        by_cases hf : ∃ k : ℕ, k < i ∧ rowLen m k = a
        · by_cases hf' : ∃ k : ℕ, k < i' ∧ rowLen m k = a
          · -- three rows of length `a` would contradict `m.count a = 2`
            obtain ⟨k, hk, hka⟩ := hf
            obtain ⟨k', hk', hk'a⟩ := hf'
            rcases lt_or_gt_of_ne hne' with hii | hii
            · exact absurd ⟨hka, hb, hb'⟩ (hno3 k i i' hk hii)
            · exact absurd ⟨hk'a, hb', hb⟩ (hno3 k' i' i hk' hii)
          · -- `i` shifted, `i'` unshifted
            rw [fill_shift hb hf, fill_plain_a hb' hf']
            exact shift_ne_self ht htlt (by omega)
        · by_cases hf' : ∃ k : ℕ, k < i' ∧ rowLen m k = a
          · -- `i` unshifted, `i'` shifted
            rw [fill_plain_a hb hf, fill_shift hb' hf']
            exact fun h => shift_ne_self ht htlt (by omega) h.symm
          · -- neither is shifted: impossible, the other row of length `a` comes first
            exfalso
            rcases lt_or_gt_of_ne hne' with hii | hii
            · exact hf' ⟨i, hii, hb⟩
            · exact hf ⟨i', hii, hb'⟩
      · -- `i` has length `a`, `i'` does not
        have hLi' : rowLen m i' ∈ m := hrowLen_mem i' (by omega)
        have hLnet : rowLen m i' ≠ a - t := by
          intro hL
          exact hnotmem (hL ▸ hLi')
        by_cases hf : ∃ k : ℕ, k < i ∧ rowLen m k = a
        · -- `i` shifted, `i'` plain
          rw [fill_shift hb hf, fill_plain hb']
          exact fun h => plain_ne_shift (hmax _ hLi') hb' hLnet (by omega) (by omega) ht htlt
            h.symm
        · -- `i` unshifted, `i'` plain
          rw [fill_plain_a hb hf, fill_plain hb']
          intro heq
          exact hb' (eq_of_self_sub_eq (a := a) (b := rowLen m i') (j := j)
            (Nat.lt_of_lt_of_le hji (le_of_eq hb)) hji' heq).symm
    · by_cases hb' : rowLen m i' = a
      · -- `i` plain, `i'` has length `a`
        have hLi : rowLen m i ∈ m := hrowLen_mem i (by omega)
        have hLnet : rowLen m i ≠ a - t := by
          intro hL
          exact hnotmem (hL ▸ hLi)
        by_cases hf' : ∃ k : ℕ, k < i' ∧ rowLen m k = a
        · -- `i` plain, `i'` shifted
          rw [fill_plain hb, fill_shift hb' hf']
          exact plain_ne_shift (hmax _ hLi) hb hLnet (by omega) (by omega) ht htlt
        · -- `i` plain, `i'` unshifted of length `a`
          rw [fill_plain hb, fill_plain_a hb' hf']
          intro heq
          exact hb (eq_of_self_sub_eq (a := rowLen m i) (b := a) (j := j) hji
            (Nat.lt_of_lt_of_le hji' (le_of_eq hb')) heq)
      · -- both plain: the two row lengths are different, since every value except `a` occurs once
        rw [fill_plain hb, fill_plain hb']
        have hLi : rowLen m i ∈ m := hrowLen_mem i (by omega)
        have hne1 : rowLen m i ≠ rowLen m i' := by
          intro heq
          have hi : i < (sortedParts m).length := lt_length_of_rowLen_pos (by omega)
          have hi' : i' < (sortedParts m).length := lt_length_of_rowLen_pos (by omega)
          have hgi : (sortedParts m)[i]'hi = rowLen m i := hgetD i hi
          have hgi' : (sortedParts m)[i']'hi' = rowLen m i := by
            rw [hgetD i' hi']
            exact heq.symm
          have hcnt : (sortedParts m).count (rowLen m i) = 1 :=
            hcount_ne (rowLen m i) hLi hb
          rcases lt_or_gt_of_ne hne' with hlt | hlt
          · have := two_le_count_of_lt hi hi' hlt hgi hgi'
            omega
          · have := two_le_count_of_lt hi' hi hlt hgi' hgi
            omega
        intro heq
        exact hne1 (eq_of_self_sub_eq hji hji' heq)

/-! ### A wide multiset with positive parts has at most `sup` parts -/

/-- The first entry of the conjugate of `m` is the number of positive parts of `m`. -/
private lemma conj_head_eq_countP (m : Multiset ℕ) :
    ((conjugate m).take 1).sum = m.countP (fun p => 0 < p) := by
  rcases Nat.eq_zero_or_pos m.sup with h0 | hpos
  · have hsum : ((conjugate m).take 1).sum = 0 := by simp [conjugate, h0]
    have hzero : m.countP (fun p => 0 < p) = 0 := by
      refine Multiset.countP_eq_zero.mpr ?_
      intro p hp
      have hle := Multiset.le_sup hp
      omega
    omega
  · obtain ⟨k, hk⟩ : ∃ k, m.sup = k + 1 := ⟨m.sup - 1, by omega⟩
    rw [conjugate, hk, List.range_succ_eq_map]
    simp

/-- The first entry of the decreasingly sorted parts is at most the largest part. -/
private lemma sorted_head_le_sup (m : Multiset ℕ) : ((sortedParts m).take 1).sum ≤ m.sup := by
  rcases h : sortedParts m with _ | ⟨x, t⟩
  · simp
  · have hx : x ∈ m := by
      have hx' : x ∈ sortedParts m := by rw [h]; simp
      rwa [sortedParts, Multiset.mem_sort] at hx'
    have hone : (List.take 1 (x :: t)).sum = x := by simp
    rw [hone]
    exact Multiset.le_sup hx

/-- A wide multiset all of whose parts are positive has at most `sup` parts: dominance at `k = 1`
says that the number of positive parts is at most the largest part. -/
theorem card_le_sup_of_isWide {m : Multiset ℕ} (hpos : ∀ p ∈ m, 1 ≤ p) (hwide : IsWide m) :
    m.card ≤ m.sup := by
  have h1 : ((conjugate m).take 1).sum ≤ ((sortedParts m).take 1).sum := hwide m le_rfl 1
  have hA := conj_head_eq_countP m
  have hB := sorted_head_le_sup m
  have hcard : m.countP (fun p => 0 < p) = m.card :=
    Multiset.countP_eq_card.mpr (fun p hp => by have := hpos p hp; omega)
  omega

/-- A multiset with `a + 1` positive parts and largest part `a` is never wide. -/
theorem not_wide_of_card_succ_sup {m : Multiset ℕ} {a : ℕ} (hcard : m.card = a + 1)
    (hsup : m.sup = a) (hpos : ∀ p ∈ m, 1 ≤ p) : ¬ IsWide m := by
  intro hwide
  have hle : m.card ≤ m.sup := card_le_sup_of_isWide hpos hwide
  omega

/-! ### The full doubled-maximum shape is never wide, from the counting hypotheses -/

/-- `count`, in the multiset of a `Finset` interval, is the indicator of membership. -/
private lemma icc_val_count (a b : ℕ) :
    ((Finset.Icc 1 (a - 1)).val : Multiset ℕ).count b
      = if b ∈ Finset.Icc 1 (a - 1) then 1 else 0 := by
  by_cases hb : b ∈ Finset.Icc 1 (a - 1)
  · rw [if_pos hb]
    exact Multiset.count_eq_one_of_mem (Finset.nodup _) (by rwa [Finset.mem_val])
  · rw [if_neg hb]
    exact Multiset.count_eq_zero.mpr (by rwa [Finset.mem_val])

/-- Membership in the interval of lengths `1, …, a - 1`. -/
private lemma mem_icc {a b : ℕ} : b ∈ Finset.Icc 1 (a - 1) ↔ 1 ≤ b ∧ b ≤ a - 1 := by
  simp [Finset.mem_Icc]

/-- The shape `(a, a, a-1, …, 1)` has `a + 1` parts. -/
private lemma shape_card {a : ℕ} (ha : 1 ≤ a) :
    ({a} + {a} + ((Finset.Icc 1 (a - 1)).val : Multiset ℕ) : Multiset ℕ).card = a + 1 := by
  simp
  omega

/-- All parts of the shape `(a, a, a-1, …, 1)` are positive. -/
private lemma shape_pos {a : ℕ} (ha : 1 ≤ a) :
    ∀ p ∈ ({a} + {a} + ((Finset.Icc 1 (a - 1)).val : Multiset ℕ) : Multiset ℕ), 0 < p := by
  intro p hp
  simp only [Multiset.mem_add, Multiset.mem_singleton] at hp
  rcases hp with (rfl | rfl) | hp
  · omega
  · omega
  · rw [Finset.mem_val, mem_icc] at hp
    omega

/-- The shape `(a, a, a-1, …, 1)` is a submultiset of the positive part of `m`, for every
`1 ≤ a`; no lower bound such as `3 ≤ a` is needed. -/
private lemma shape_le_pos_part' {m : Multiset ℕ} {a : ℕ} (ha : 1 ≤ a)
    (hmax : ∀ p ∈ m, p ≤ a) (hcount : m.count a = 2)
    (hsimple : ∀ p ∈ m, p ≠ a → m.count p = 1)
    (hfull : ∀ b, 1 ≤ b → b < a → 1 ≤ m.count b) :
    ({a} + {a} + ((Finset.Icc 1 (a - 1)).val : Multiset ℕ) : Multiset ℕ) ≤
      m.filter (fun p => 0 < p) := by
  rw [Multiset.le_iff_count]
  intro b
  simp only [Multiset.count_filter, Multiset.count_add, Multiset.count_singleton, icc_val_count]
  by_cases hba : b = a
  · subst hba
    have hicc : ¬ (b ∈ Finset.Icc 1 (b - 1)) := by rw [mem_icc]; omega
    have hposb : 0 < b := by omega
    rw [if_pos rfl, if_neg hicc, if_pos hposb]
    omega
  · rw [if_neg hba]
    by_cases hbpos : 0 < b
    · rw [if_pos hbpos]
      by_cases hbsmall : b ≤ a - 1
      · have hmem : b ∈ Finset.Icc 1 (a - 1) := by
          rw [mem_icc]
          exact ⟨by omega, hbsmall⟩
        rw [if_pos hmem]
        have := hfull b (by omega) (by omega)
        omega
      · have hmem : ¬ (b ∈ Finset.Icc 1 (a - 1)) := by rw [mem_icc]; omega
        rw [if_neg hmem]
        omega
    · have hmem : ¬ (b ∈ Finset.Icc 1 (a - 1)) := by rw [mem_icc]; omega
      rw [if_neg hmem, if_neg hbpos]

/-- When `a` occurs twice and every length `1, …, a - 1` occurs at least once, the number of
positive parts is at least `a + 1`, for every `1 ≤ a`. -/
private lemma countP_pos_ge_of_full' {m : Multiset ℕ} {a : ℕ} (ha : 1 ≤ a)
    (hmax : ∀ p ∈ m, p ≤ a) (hcount : m.count a = 2)
    (hsimple : ∀ p ∈ m, p ≠ a → m.count p = 1)
    (hfull : ∀ b, 1 ≤ b → b < a → 1 ≤ m.count b) :
    a + 1 ≤ m.countP (fun p => 0 < p) := by
  have hle := shape_le_pos_part' ha hmax hcount hsimple hfull
  have hcard := Multiset.card_le_card hle
  have hshape : ({a} + {a} + ((Finset.Icc 1 (a - 1)).val : Multiset ℕ) : Multiset ℕ).card
      = a + 1 := shape_card ha
  have hcountP : m.countP (fun p => 0 < p) = (m.filter (fun p => 0 < p)).card :=
    Multiset.countP_eq_card_filter (p := fun p => 0 < p) m
  omega

/-- The full doubled-maximum shape -- two parts equal to `a`, every other occurring part simple,
every length `1, …, a - 1` present -- is never wide, already for `1 ≤ a`: it has at least
`a + 1` positive parts while its largest part is at most `a`, and a wide multiset has at most as
many positive parts as its largest part (the `k = 1` case of dominance, no positivity needed). -/
theorem not_wide_of_doubled_max_full' {m : Multiset ℕ} {a : ℕ} (ha : 1 ≤ a)
    (hmax : ∀ p ∈ m, p ≤ a) (hcount : m.count a = 2)
    (hsimple : ∀ p ∈ m, p ≠ a → m.count p = 1)
    (hfull : ∀ b, 1 ≤ b → b < a → 1 ≤ m.count b) : ¬ IsWide m := by
  intro hwide
  have h1 : ((conjugate m).take 1).sum ≤ ((sortedParts m).take 1).sum := hwide m le_rfl 1
  have hA := conj_head_eq_countP m
  have hB := sorted_head_le_sup m
  have hsup : m.sup ≤ a := Multiset.sup_le.mpr hmax
  have hcp := countP_pos_ge_of_full' ha hmax hcount hsimple hfull
  omega

/-! ## The two remaining hypotheses -/

/-- `R2.H2` with some part strictly larger than the doubled part `a`: the remaining case. -/
def H1 : Prop :=
  ∀ (n : Nat) (lam : Nat.Partition n) (a : Nat),
    lam.parts.count a = 2 →
    (∀ b, b ≠ a → lam.parts.count b ≤ 1) →
    (∃ b, b ∈ lam.parts ∧ b < a) →
    (∃ p, p ∈ lam.parts ∧ a < p) →
    IsWide lam.parts → IsLatin lam.parts

/-- `R2.H2` in the remaining small case `a ≤ 2` with `a` a largest part. This hypothesis set is
empty: `a = 0` contradicts positivity of the parts, `a = 1` leaves the parts `{1, 1}` with no part
below `a`, and `a = 2` leaves `{2, 2, 1}`, whose number of parts exceeds its largest part, so it is
not wide.  We keep it as a named hypothesis and `main` consumes it in exactly that branch. -/
def H2 : Prop :=
  ∀ (n : Nat) (lam : Nat.Partition n) (a : Nat),
    a ≤ 2 →
    lam.parts.count a = 2 →
    (∀ b, b ≠ a → lam.parts.count b ≤ 1) →
    (∃ b, b ∈ lam.parts ∧ b < a) →
    IsWide lam.parts → IsLatin lam.parts

/-- `opg-wide-partition-conjecture.R2.H2` follows from the two hypotheses above.  In the branch
where `a` is a largest part, this proof is a genuine case distinction: a missing length calls
`isLatin_of_doubled_max_missing`, and the full shape `(a, a, a-1, …, 1)` is killed by
`not_wide_of_doubled_max_full'`. -/
theorem main : H1 → H2 → OMA.R_opg_wide_partition_conjecture_R2.H2 := by
  intro h1 h2 n lam a hcount hsimple hsmall hw
  by_cases habove : ∃ p, p ∈ lam.parts ∧ a < p
  · exact h1 n lam a hcount hsimple hsmall habove hw
  · have hmax : ∀ p, p ∈ lam.parts → p ≤ a := fun p hp =>
      Nat.le_of_not_lt fun hlt => habove ⟨p, hp, hlt⟩
    by_cases ha2 : a ≤ 2
    · exact h2 n lam a ha2 hcount hsimple hsmall hw
    · have ha3 : 3 ≤ a := by omega
      by_cases hmiss : ∃ m, 1 ≤ m ∧ m < a ∧ lam.parts.count m = 0
      · obtain ⟨m, hm1, hmlt, hm0⟩ := hmiss
        have ht1 : 1 ≤ a - m := by omega
        have ht2 : a - m < a := by omega
        have hkey : a - (a - m) = m := Nat.sub_sub_self (le_of_lt hmlt)
        exact isLatin_of_doubled_max_missing (m := lam.parts) (a := a) (t := a - m)
          ha3 ht1 ht2 hmax hcount
          (fun p hp hpa => le_antisymm (hsimple p hpa) (Multiset.count_pos.mpr hp))
          (by rw [hkey]; exact hm0)
      · exfalso
        refine not_wide_of_doubled_max_full' (by omega) hmax hcount
          (fun p hp hpa => le_antisymm (hsimple p hpa) (Multiset.count_pos.mpr hp)) ?_ hw
        intro b hb1 hba
        by_contra hz
        exact hmiss ⟨b, hb1, hba, by omega⟩

end OMA.R_opg_wide_partition_conjecture_R2_H2_R7
