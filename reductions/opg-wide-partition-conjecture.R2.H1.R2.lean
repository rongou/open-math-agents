import OMAReductions.R_opg_wide_partition_conjecture_R2
import Mathlib

-- Reduction opg-wide-partition-conjecture.R2.H1.R2 of step opg-wide-partition-conjecture.R2.H1
-- Credit: @MBimrose

/-!
# Refinement of the step `opg-wide-partition-conjecture.R2.H1`: the tripled-maximum family is proved

`R2.H1` states that a wide partition is Latin when some part occurs at least three times, or when two
distinct part sizes occur at least twice.

Here the first disjunct is split.  The family excluded by `H1` (a part `a >= 5` is the largest part and
occurs exactly three times, every other part is simple, and no other part is `a - 2` or `a - 4`) is
proved Latin in this file with an explicit tableau: the three `a`-rows get the cyclic shifts
`0, 2, 4` of `(a, a-1, ..., 1)`, and every other row of length `L` gets `(L, L-1, ..., 1)`.
The shift by `4` is why `a >= 5` and why `a - 4` must be absent.

The two residuals are strictly weaker than the step:

* `H1`: the `>= 3`-times disjunct, outside that family;
* `H2`: the two-distinct-doubled-sizes disjunct.

To our knowledge, this particular tripled-maximum/simple-remaining-parts construction is not explicitly
covered in the literature (Chow-Fan-Goemans-Vondrak 2003, arXiv:2511.10548; Daugherty et al.,
arXiv:2610.29291, Theorem 3.4 proves Latinness whenever the gcd of the parts is at least the largest
multiplicity). It is stated and proved independently of any source.
-/

namespace OMA.R_opg_wide_partition_conjecture_R2_H1_R2


/-!
F2: a partition whose largest part occurs exactly three times is Latin

Let `m` be a multiset of natural numbers, `a` its largest part, occurring exactly three times,
with every other part occurring exactly once and no other part equal to `a - 2` or `a - 4`,
and `a ≥ 5`.  Then `m` is Latin, with the explicit filling

  `T i j = if rowLen m i = a then a - ((j + 2*i) % a) else rowLen m i - j`:

the three rows of length `a` (necessarily the first three) are the cyclic shifts of
`(a, a-1, …, 1)` by `0`, `2`, `4` respectively, and every other row of length `L` is the
reversal `(L, L-1, …, 1)`.

This particular tripled-maximum/simple-remaining-parts construction is not explicitly covered by the
published partial results on the wide partition conjecture (Chow–Fan–Goemans–Vondrák 2003;
Allsop–Kotlar–Wanless 2025; Daugherty et al., arXiv:2610.29291, Theorem 3.4 proves Latinness whenever
the gcd of the parts is at least the largest multiplicity).  This file proves only this lemma, with no
gaps and no extra axioms.
-/

open OMA.S_opg_wide_partition_conjecture

/-! ## Elementary facts about `sortedParts` -/

private lemma sortedParts_pairwise (m : Multiset ℕ) : (sortedParts m).Pairwise (· ≥ ·) :=
  Multiset.pairwise_sort m (· ≥ ·)

private lemma sortedParts_mem (m : Multiset ℕ) (p : ℕ) : p ∈ sortedParts m ↔ p ∈ m :=
  Multiset.mem_sort (· ≥ ·)

private lemma sortedParts_count (m : Multiset ℕ) (p : ℕ) :
    (sortedParts m).count p = m.count p := by
  have h := Multiset.coe_count p (m.sort (· ≥ ·))
  rw [Multiset.sort_eq] at h
  simpa [sortedParts] using h.symm

/-- The entries of the sorted parts are weakly decreasing in the index. -/
private lemma getElem_le_getElem {m : Multiset ℕ} {i j : ℕ} (hij : i ≤ j)
    (hj : j < (sortedParts m).length) : (sortedParts m)[j] ≤ (sortedParts m)[i] := by
  have hi : i < (sortedParts m).length := Nat.lt_of_le_of_lt hij hj
  rcases Nat.lt_or_eq_of_le hij with h | h
  · exact List.pairwise_iff_getElem.mp (sortedParts_pairwise m) i j hi hj h
  · subst h; exact le_rfl

private lemma rowLen_eq_zero_of_length_le {m : Multiset ℕ} {i : ℕ}
    (h : (sortedParts m).length ≤ i) : rowLen m i = 0 :=
  List.getD_eq_default _ 0 h

private lemma lt_length_of_rowLen_pos {m : Multiset ℕ} {i : ℕ} (h : 0 < rowLen m i) :
    i < (sortedParts m).length := by
  by_contra hcon
  rw [rowLen_eq_zero_of_length_le (by omega : (sortedParts m).length ≤ i)] at h
  exact lt_irrefl 0 h

private lemma rowLen_mem_of_pos {m : Multiset ℕ} {i : ℕ} (h : 0 < rowLen m i) :
    rowLen m i ∈ m := by
  have hi := lt_length_of_rowLen_pos h
  rw [show rowLen m i = (sortedParts m)[i] from List.getD_eq_getElem _ 0 hi]
  exact (sortedParts_mem m _).mp (List.getElem_mem hi)

private lemma rowLen_le_a {m : Multiset ℕ} {a : ℕ} (hmax : ∀ p ∈ m, p ≤ a) (i : ℕ) :
    rowLen m i ≤ a := by
  by_cases h : 0 < rowLen m i
  · exact hmax _ (rowLen_mem_of_pos h)
  · omega

private lemma getElem_le_a {m : Multiset ℕ} {a : ℕ} (hmax : ∀ p ∈ m, p ≤ a)
    (i : ℕ) (hi : i < (sortedParts m).length) : (sortedParts m)[i] ≤ a := by
  have h := rowLen_le_a (m := m) (a := a) hmax i
  rwa [show rowLen m i = (sortedParts m)[i] from List.getD_eq_getElem _ 0 hi] at h

/-! ## The rows of maximal length are the first three -/

private lemma rowLen_eq_a_imp_lt_three {m : Multiset ℕ} {a : ℕ} (ha : 5 ≤ a)
    (hmax : ∀ p ∈ m, p ≤ a) (hcount : m.count a = 3) {i : ℕ} (h : rowLen m i = a) :
    i < 3 := by
  have hlcnt : (sortedParts m).count a = 3 := by rw [sortedParts_count, hcount]
  have hlen3 : 3 ≤ (sortedParts m).length := by
    have := List.count_le_length (l := sortedParts m) (a := a)
    omega
  have hpos : 0 < rowLen m i := by omega
  have hi : i < (sortedParts m).length := lt_length_of_rowLen_pos hpos
  have hgeti : (sortedParts m)[i] = a := by
    rw [← show rowLen m i = (sortedParts m)[i] from List.getD_eq_getElem _ 0 hi]
    exact h
  -- the prefix of length `i+1` consists of `a`'s, so `a` occurs at least `i+1` times
  have htake : (sortedParts m).take (i + 1) = List.replicate (i + 1) a := by
    refine List.ext_getElem ?_ ?_
    · have h1 : (List.take (i + 1) (sortedParts m)).length = i + 1 := by
        rw [List.length_take, Nat.min_eq_left (by omega)]
      have h2 : (List.replicate (i + 1) a).length = i + 1 := List.length_replicate
      omega
    · intro t ht htr
      have htlen : t < (sortedParts m).length := by
        have hh := ht; rw [List.length_take] at hh
        exact Nat.lt_of_lt_of_le hh (Nat.min_le_right _ _)
      have ht' : t < i + 1 := by
        have hh := ht; rw [List.length_take] at hh
        exact Nat.lt_of_lt_of_le hh (Nat.min_le_left _ _)
      have hta : (sortedParts m)[t] = a := by
        have h1 : (sortedParts m)[i] ≤ (sortedParts m)[t] :=
          getElem_le_getElem (m := m) (i := t) (j := i) (by omega) hi
        rw [hgeti] at h1
        exact le_antisymm (getElem_le_a hmax t htlen) h1
      rw [List.getElem_take, List.getElem_replicate]
      exact hta
  have hle : i + 1 ≤ (sortedParts m).count a := by
    have hmono := List.Sublist.count_le a (List.take_sublist (i + 1) (sortedParts m))
    rw [htake, List.count_replicate] at hmono
    simpa using hmono
  omega

private lemma lt_three_imp_rowLen_eq_a {m : Multiset ℕ} {a : ℕ} (_ha : 5 ≤ a)
    (hmax : ∀ p ∈ m, p ≤ a) (hcount : m.count a = 3) {i : ℕ} (h : i < 3) :
    rowLen m i = a := by
  have hlcnt : (sortedParts m).count a = 3 := by rw [sortedParts_count, hcount]
  have hlen3 : 3 ≤ (sortedParts m).length := by
    have := List.count_le_length (l := sortedParts m) (a := a)
    omega
  have hi : i < (sortedParts m).length := by omega
  by_contra hcon
  have hgeti : (sortedParts m)[i] = rowLen m i := (List.getD_eq_getElem _ 0 hi).symm
  have hlt : (sortedParts m)[i] < a := by
    have := getElem_le_a hmax i hi
    omega
  -- `a` does not occur after position `i`
  have hnodrop : a ∉ (sortedParts m).drop i := by
    intro hx
    obtain ⟨k, hk, hxk⟩ := List.mem_iff_getElem.mp hx
    have hik : i + k < (sortedParts m).length := by
      have := hk; rw [List.length_drop] at this; omega
    have hkx : (sortedParts m)[i + k] = a := by rw [← List.getElem_drop]; exact hxk
    have hle : (sortedParts m)[i + k] ≤ (sortedParts m)[i] := getElem_le_getElem (by omega) hik
    omega
  have hcnt : (sortedParts m).count a = ((sortedParts m).take i).count a := by
    have hsplit := List.count_append (a := a)
      (l₁ := (sortedParts m).take i) (l₂ := (sortedParts m).drop i)
    rw [List.take_append_drop] at hsplit
    have h0 : ((sortedParts m).drop i).count a = 0 := List.count_eq_zero.mpr hnodrop
    omega
  have hle : ((sortedParts m).take i).count a ≤ i := by
    have h1 := List.count_le_length (l := (sortedParts m).take i) (a := a)
    rw [List.length_take] at h1
    omega
  omega

private lemma rowLen_eq_a_iff {m : Multiset ℕ} {a : ℕ} (ha : 5 ≤ a)
    (hmax : ∀ p ∈ m, p ≤ a) (hcount : m.count a = 3) (i : ℕ) :
    rowLen m i = a ↔ i < 3 :=
  ⟨rowLen_eq_a_imp_lt_three ha hmax hcount, lt_three_imp_rowLen_eq_a ha hmax hcount⟩

/-! ## Distinctness of the row lengths other than `a` -/

private lemma two_le_count_of_lt {m : Multiset ℕ} {i i' : ℕ} (hlt : i < i')
    (heq : rowLen m i = rowLen m i') (hpos : 0 < rowLen m i) :
    2 ≤ m.count (rowLen m i) := by
  set L := rowLen m i with hL
  have hi : i < (sortedParts m).length := lt_length_of_rowLen_pos hpos
  have hpos' : 0 < rowLen m i' := by rw [← heq]; exact hpos
  have hi' : i' < (sortedParts m).length := lt_length_of_rowLen_pos hpos'
  have hgeti : (sortedParts m)[i] = L := (List.getD_eq_getElem _ 0 hi).symm
  have hgeti' : (sortedParts m)[i'] = L := by
    rw [heq]; exact (List.getD_eq_getElem _ 0 hi').symm
  have hcnt : (sortedParts m).count L =
      ((sortedParts m).take (i + 1)).count L + ((sortedParts m).drop (i + 1)).count L := by
    have hsplit := List.count_append (a := L)
      (l₁ := (sortedParts m).take (i + 1)) (l₂ := (sortedParts m).drop (i + 1))
    rw [List.take_append_drop] at hsplit
    omega
  have h1 : 1 ≤ ((sortedParts m).take (i + 1)).count L := by
    rw [List.one_le_count_iff]
    have hlen : i < ((sortedParts m).take (i + 1)).length := by
      rw [List.length_take]; omega
    have hge : ((sortedParts m).take (i + 1))[i] = L := by
      rw [List.getElem_take]; exact hgeti
    exact hge ▸ List.getElem_mem hlen
  have hmem : L ∈ (sortedParts m).drop (i + 1) := by
    have h1 : L ∈ (sortedParts m).drop i' := by
      have h0 : (sortedParts m)[i'] ∈ (sortedParts m).drop i' := by
        rw [List.drop_eq_getElem_cons hi']
        exact List.mem_cons_self ..
      rwa [hgeti'] at h0
    have h2 : (sortedParts m).drop i' =
        ((sortedParts m).drop (i + 1)).drop (i' - (i + 1)) := by
      rw [List.drop_drop]
      congr 1
      omega
    rw [h2] at h1
    exact List.mem_of_mem_drop h1
  have h2 : 1 ≤ ((sortedParts m).drop (i + 1)).count L := by
    rw [List.one_le_count_iff]
    exact hmem
  rw [← sortedParts_count]
  omega

private lemma two_le_count_of_rowLen_eq {m : Multiset ℕ} {i i' : ℕ} (hii' : i ≠ i')
    (heq : rowLen m i = rowLen m i') (hpos : 0 < rowLen m i) :
    2 ≤ m.count (rowLen m i) := by
  rcases Nat.lt_or_gt_of_ne hii' with h | h
  · exact two_le_count_of_lt h heq hpos
  · rw [heq]
    exact two_le_count_of_lt h heq.symm (by rw [← heq]; exact hpos)

/-! ## The explicit filling -/

/-- The tableau of the family: cyclic shifts of `(a, a-1, …, 1)` on the rows of length `a`,
reversals on all other rows. -/
private def fill (m : Multiset ℕ) (a : ℕ) (i j : ℕ) : ℕ :=
  if rowLen m i = a then a - ((j + 2 * i) % a) else rowLen m i - j

private lemma fill_of_eq (m : Multiset ℕ) (a i j : ℕ) (h : rowLen m i = a) :
    fill m a i j = a - ((j + 2 * i) % a) := if_pos h

private lemma fill_of_ne (m : Multiset ℕ) (a i j : ℕ) (h : rowLen m i ≠ a) :
    fill m a i j = rowLen m i - j := if_neg h

private lemma fill_row_mem {m : Multiset ℕ} {a i j : ℕ} (_hmax : ∀ p ∈ m, p ≤ a)
    (hj : j < rowLen m i) : fill m a i j ∈ Finset.Icc 1 (rowLen m i) := by
  rw [Finset.mem_Icc]
  by_cases h : rowLen m i = a
  · rw [fill_of_eq m a i j h]
    have hr : (j + 2 * i) % a < a := Nat.mod_lt _ (by omega)
    constructor <;> omega
  · rw [fill_of_ne m a i j h]
    omega

private lemma fill_row_inj {m : Multiset ℕ} {a i j j' : ℕ}
    (hj : j < rowLen m i) (hj' : j' < rowLen m i) (h : fill m a i j = fill m a i j') :
    j = j' := by
  by_cases hrow : rowLen m i = a
  · rw [fill_of_eq m a i j hrow, fill_of_eq m a i j' hrow] at h
    have hr : (j + 2 * i) % a < a := Nat.mod_lt _ (by omega)
    have hr' : (j' + 2 * i) % a < a := Nat.mod_lt _ (by omega)
    have hmod : (j + 2 * i) % a = (j' + 2 * i) % a := by omega
    have hme : j ≡ j' [MOD a] := Nat.ModEq.add_right_cancel' (2 * i) hmod
    have hme' : j % a = j' % a := hme
    have hjlt : j < a := by omega
    have hj'lt : j' < a := by omega
    rw [Nat.mod_eq_of_lt hjlt, Nat.mod_eq_of_lt hj'lt] at hme'
    exact hme'
  · rw [fill_of_ne m a i j hrow, fill_of_ne m a i j' hrow] at h
    omega

/-- A reversed row of length `L ≠ a` cannot agree with a shifted row of length `a`. -/
private lemma ne_nonA_a {m : Multiset ℕ} {a L j s : ℕ} (ha : 5 ≤ a)
    (hne : ∀ p ∈ m, p ≠ a → p ≠ a - 2 ∧ p ≠ a - 4)
    (hLmem : L ∈ m) (hLa : L ≠ a) (hLle : L ≤ a) (hj : j < L)
    (hs : s = 0 ∨ s = 2 ∨ s = 4) (hslt : s < a) :
    L - j ≠ a - ((j + s) % a) := by
  intro heq
  have hr : (j + s) % a < a := Nat.mod_lt _ (by omega)
  have hLr : L = a - (j + s) % a + j := by omega
  let k := (j + s) / a
  have hk : a * k + (j + s) % a = j + s := by
    have := Nat.div_add_mod (j + s) a
    simpa [k, Nat.mul_comm] using this
  have hjs : j + s < 2 * a := by omega
  have hk1 : k ≤ 1 := by
    have hdiv : (j + s) / a < 2 := Nat.div_lt_of_lt_mul (by omega)
    omega
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hk1 with hk0 | hk1
  · have hrj : (j + s) % a = j + s := by
      rw [hk0] at hk; simpa using hk
    have hLj : L = a - s := by omega
    rcases hs with rfl | rfl | rfl
    · omega
    · exact (hne L hLmem hLa).1 (by omega)
    · exact (hne L hLmem hLa).2 (by omega)
  · have hrj : (j + s) % a = j + s - a := by
      rw [hk1] at hk
      simp only [Nat.mul_one] at hk
      omega
    have hLj : L = 2 * a - s := by omega
    omega

/-- Two rows of length `a` have distinct entries in every column. -/
private lemma a_row_ne_a_row {m : Multiset ℕ} {a i i' j : ℕ} (ha : 5 ≤ a)
    (hmax : ∀ p ∈ m, p ≤ a) (hcount : m.count a = 3)
    (hA : rowLen m i = a) (hA' : rowLen m i' = a) (hii' : i ≠ i') :
    a - ((j + 2 * i) % a) ≠ a - ((j + 2 * i') % a) := by
  intro heq
  have h3 : i < 3 := (rowLen_eq_a_iff ha hmax hcount i).mp hA
  have h3' : i' < 3 := (rowLen_eq_a_iff ha hmax hcount i').mp hA'
  have hsi : 2 * i < a := by omega
  have hsi' : 2 * i' < a := by omega
  have hr : (j + 2 * i) % a < a := Nat.mod_lt _ (by omega)
  have hr' : (j + 2 * i') % a < a := Nat.mod_lt _ (by omega)
  have hmod : (j + 2 * i) % a = (j + 2 * i') % a := by omega
  have hme : 2 * i ≡ 2 * i' [MOD a] := Nat.ModEq.add_left_cancel' j hmod
  have hme' : (2 * i) % a = (2 * i') % a := hme
  rw [Nat.mod_eq_of_lt hsi, Nat.mod_eq_of_lt hsi'] at hme'
  exact hii' (by omega)

/-! ## Main theorem -/

theorem isLatin_of_tripled_max {m : Multiset ℕ} {a : ℕ}
    (ha : 5 ≤ a) (hmax : ∀ p ∈ m, p ≤ a) (hcount : m.count a = 3)
    (hsimple : ∀ p ∈ m, p ≠ a → m.count p = 1)
    (hne : ∀ p ∈ m, p ≠ a → p ≠ a - 2 ∧ p ≠ a - 4) : IsLatin m := by
  refine ⟨fill m a, ?_, ?_⟩
  · intro i
    exact ⟨fun j hj => fill_row_mem hmax hj, fun j hj j' hj' h => fill_row_inj hj hj' h⟩
  · intro i i' j hii' hji hji'
    by_cases h : rowLen m i = a
    · by_cases h' : rowLen m i' = a
      · rw [fill_of_eq m a i j h, fill_of_eq m a i' j h']
        exact a_row_ne_a_row ha hmax hcount h h' hii'
      · rw [fill_of_eq m a i j h, fill_of_ne m a i' j h']
        have h3 : i < 3 := (rowLen_eq_a_iff ha hmax hcount i).mp h
        exact Ne.symm (ne_nonA_a (m := m) (L := rowLen m i') (j := j) (s := 2 * i)
          ha hne (rowLen_mem_of_pos (by omega)) h' (rowLen_le_a hmax i') hji' (by omega) (by omega))
    · by_cases h' : rowLen m i' = a
      · rw [fill_of_ne m a i j h, fill_of_eq m a i' j h']
        have h3' : i' < 3 := (rowLen_eq_a_iff ha hmax hcount i').mp h'
        exact ne_nonA_a (m := m) (L := rowLen m i) (j := j) (s := 2 * i')
          ha hne (rowLen_mem_of_pos (by omega)) h (rowLen_le_a hmax i) hji (by omega) (by omega)
      · rw [fill_of_ne m a i j h, fill_of_ne m a i' j h']
        intro heq
        have heqL : rowLen m i = rowLen m i' := by omega
        have hpos : 0 < rowLen m i := by omega
        have h2 := two_le_count_of_rowLen_eq hii' heqL hpos
        have h1 : m.count (rowLen m i) = 1 := hsimple _ (rowLen_mem_of_pos hpos) h
        omega

/-- `R2.H1`, `>= 3`-times disjunct, outside the family proved above: no part `a >= 5` is both the
largest part and of multiplicity exactly three with every other part simple and none of them equal to
`a - 2` or `a - 4`. -/
def H1 : Prop :=
  ∀ (n : ℕ) (lam : Nat.Partition n),
    (∃ a, 3 ≤ lam.parts.count a) →
    ¬ (∃ a : ℕ, 5 ≤ a ∧ lam.parts.count a = 3 ∧ (∀ p ∈ lam.parts, p ≤ a) ∧
        (∀ p ∈ lam.parts, p ≠ a → lam.parts.count p = 1) ∧
        (∀ p ∈ lam.parts, p ≠ a → p ≠ a - 2 ∧ p ≠ a - 4)) →
    IsWide lam.parts → IsLatin lam.parts

/-- `R2.H1`, two-distinct-doubled-sizes disjunct. -/
def H2 : Prop :=
  ∀ (n : ℕ) (lam : Nat.Partition n),
    (∃ a b, a ≠ b ∧ 2 ≤ lam.parts.count a ∧ 2 ≤ lam.parts.count b) →
    IsWide lam.parts → IsLatin lam.parts

theorem main : H1 → H2 → OMA.R_opg_wide_partition_conjecture_R2.H1 := by
  intro h1 h2 n lam hmult hw
  rcases hmult with hthree | hdouble
  · by_cases hT : (∃ a : ℕ, 5 ≤ a ∧ lam.parts.count a = 3 ∧ (∀ p ∈ lam.parts, p ≤ a) ∧
        (∀ p ∈ lam.parts, p ≠ a → lam.parts.count p = 1) ∧
        (∀ p ∈ lam.parts, p ≠ a → p ≠ a - 2 ∧ p ≠ a - 4))
    · obtain ⟨a, ha5, hcount, hmax, hsimple, hne⟩ := hT
      exact isLatin_of_tripled_max ha5 hmax hcount hsimple hne
    · exact h1 n lam hthree hT hw
  · exact h2 n lam hdouble hw

end OMA.R_opg_wide_partition_conjecture_R2_H1_R2
