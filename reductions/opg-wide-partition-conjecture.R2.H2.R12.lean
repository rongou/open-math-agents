-- Credit: @MBimrose
import OMAReductions.R_opg_wide_partition_conjecture_R2

-- Reduction opg-wide-partition-conjecture.R2.H2.R12 of step opg-wide-partition-conjecture.R2.H2

/-!
# The inner-double family `(d, a, a, c)` of the wide partition conjecture

Step `R2.H2` asks, for a wide partition whose repeated part `a` occurs exactly twice, every other
part at most once, and which has some part below `a`, that the partition be Latin.  This file
removes one more infinite family from that step:

  `(d, a, a, c)` with `0 < c < a < d` and `a >= 4` is Latin,

i.e. the doubled part is *neither* the largest part (there is a part `d` above it) *nor* the
smallest (there is a part `c` below it): the doubled value sits strictly inside the sorted list.
No wideness hypothesis is used, so the statement holds for the shape alone.

## The construction

All four rows are cyclic shifts `T i j = (j + s_i) % L_i + 1` of `1, ..., L_i` on the row lengths
`(d, a, a, c)`, with shifts

  `s_0 = 3 + (d - a)`, `s_1 = 1`, `s_2 = 2`, `s_3 = 0`.

`a >= 4` is exactly what makes these admissible: `3 + (d-a) < d` forces `a >= 4`, and `1, 2 < a`.
Column safety is decided by the collision criterion of `cyclic_collision_iff` (for a longer row `A`
with shift `s` and a shorter row `B <= A` with shift `t`, a common column exists iff `s = t` or
`s = t + (A - B)` with `0 < t`), checked pair by pair in `col_safe`:

* the last row (`c`, shift `0`) against the rows above it: `cyclic_safe_zero`;
* the two equal rows of length `a`: shifts `1 != 2`;
* the top row (`d`) against both middle rows: `3 + (d-a) != 1, 2 + (d-a)`;
* the top row against the bottom row: shifts differ and `3 + (d-a) >= 1`.

The head of the file (sections 1-5) is shared machinery: `cyc`, the collision criterion, the
`sortedParts` API and the assembly lemma `isLatin_of_cyclic_gen`, which turns a shift vector that is
pairwise column safe into a Latin tableau.  It also records two further families, used below only as
documentation: partitions containing the staircase (`latin_of_staircase`, hence every partition
whose smallest part is at least its number of rows) and the decreasing-shift family
(`latin_of_down_shifts`).

## The residual

`H1`/`H2` are step `R2.H2` restricted to the shapes that are **not** of this inner-double form,
split by the number of rows (`5 <= card`, resp. `card <= 4`).  Both are strict weakenings of `R2.H2`.
-/

namespace OMA.R_opg_wide_partition_conjecture_R2_H2_R12

open OMA.S_opg_wide_partition_conjecture

/-! ## 1. Cyclic rows and the collision criterion -/

private def cyc (L s j : ℕ) : ℕ := (j + s) % L + 1

theorem cyc_mem {L s j : ℕ} (hL : 0 < L) : cyc L s j ∈ Finset.Icc 1 L := by
  have h : (j + s) % L < L := Nat.mod_lt _ hL
  simp only [cyc, Finset.mem_Icc]
  omega

theorem cyc_injOn {L s : ℕ} (_hL : 0 < L) : Set.InjOn (cyc L s) (Set.Iio L) := by
  intro j hj j' hj' h
  simp only [Set.mem_Iio] at hj hj'
  simp only [cyc] at h
  have hmod : (j + s) % L = (j' + s) % L := by omega
  have h2 : j ≡ j' [MOD L] := Nat.ModEq.add_right_cancel' s hmod
  exact h2.eq_of_lt_of_lt hj hj'

theorem cyclic_collision_iff {A B s t : ℕ} (hBA : B ≤ A) (hB : 0 < B) (hs : s < A) (ht : t < B) :
    (∃ j, j < B ∧ cyc A s j = cyc B t j) ↔ (s = t ∨ (s = t + (A - B) ∧ 0 < t)) := by
  have hA : 0 < A := lt_of_lt_of_le hB hBA
  constructor
  · rintro ⟨j, hj, heq⟩
    set k := (j + s) / A with hk
    set l := (j + t) / B with hl
    set x := (j + s) % A with hx
    have hxs : x = (j + t) % B := by
      simp only [cyc] at heq
      omega
    have h1 : j + s = k * A + x := by
      have := Nat.div_add_mod (j + s) A
      simp only [hk, hx, Nat.mul_comm]
      omega
    have h2 : j + t = l * B + x := by
      have := Nat.div_add_mod (j + t) B
      simp only [hl, hxs, Nat.mul_comm]
      omega
    have hxlt : x < B := by
      rw [hxs]
      exact Nat.mod_lt _ hB
    have hk2 : k < 2 := by
      rw [hk, Nat.div_lt_iff_lt_mul hA]
      omega
    have hl2 : l < 2 := by
      rw [hl, Nat.div_lt_iff_lt_mul hB]
      omega
    interval_cases k
    · interval_cases l
      · left
        omega
      · omega
    · interval_cases l
      · omega
      · right
        refine ⟨by omega, by omega⟩
  · rintro (hst | ⟨hst, ht0⟩)
    · subst hst
      refine ⟨0, hB, ?_⟩
      simp only [cyc, Nat.zero_add, Nat.mod_eq_of_lt (lt_of_lt_of_le ht hBA),
        Nat.mod_eq_of_lt ht]
    · refine ⟨B - t, by omega, ?_⟩
      have hBt : B - t + t = B := Nat.sub_add_cancel (le_of_lt ht)
      have hA' : B - t + s = A := by omega
      simp only [cyc, hBt, hA', Nat.mod_self, Nat.zero_add]

/-- A longer row whose shift is smaller than a shorter row's shift is column safe. -/
theorem cyclic_safe_lt {A B s t : ℕ} (hBA : B ≤ A) (hB : 0 < B) (hs : s < A) (ht : t < B)
    (hst : s < t) : ∀ j, j < B → cyc A s j ≠ cyc B t j := by
  intro j hj hcon
  rcases (cyclic_collision_iff hBA hB hs ht).mp ⟨j, hj, hcon⟩ with h | ⟨h, _⟩
  · omega
  · omega

/-- Two rows are column safe when the collision condition fails. -/
theorem cyclic_safe_of_no_gap {A B s t : ℕ} (hBA : B ≤ A) (hB : 0 < B) (hs : s < A) (ht : t < B)
    (hne : ¬(s = t ∨ (s = t + (A - B) ∧ 0 < t))) : ∀ j, j < B → cyc A s j ≠ cyc B t j := by
  intro j hj hcon
  exact hne ((cyclic_collision_iff hBA hB hs ht).mp ⟨j, hj, hcon⟩)

/-! ## 2. `sortedParts` API -/

theorem sortedParts_length (m : Multiset ℕ) : (sortedParts m).length = m.card := by
  rw [← Multiset.coe_card]
  simp [sortedParts]

theorem sortedParts_getD_antitone (m : Multiset ℕ) {i i' : ℕ} (h : i ≤ i') :
    (sortedParts m).getD i' 0 ≤ (sortedParts m).getD i 0 := by
  set l := sortedParts m with hl
  have hp : l.Pairwise (· ≥ ·) := Multiset.pairwise_sort ..
  by_cases hi' : i' < l.length
  · have hi : i < l.length := lt_of_le_of_lt h hi'
    rw [List.getD_eq_get l 0 ⟨i', hi'⟩, List.getD_eq_get l 0 ⟨i, hi⟩]
    exact hp.rel_get_of_le (by simpa using h)
  · have h0 : l.getD i' 0 = 0 := List.getD_eq_default l 0 (by omega)
    rw [h0]
    exact Nat.zero_le _

theorem sortedParts_getD_mem (m : Multiset ℕ) {i : ℕ} (hi : i < m.card) :
    (sortedParts m).getD i 0 ∈ m := by
  have hlen : i < (sortedParts m).length := by rw [sortedParts_length]; exact hi
  rw [List.getD_eq_get (sortedParts m) 0 ⟨i, hlen⟩]
  have hmem : (sortedParts m).get ⟨i, hlen⟩ ∈ (sortedParts m : Multiset ℕ) := List.get_mem _ _
  simpa [sortedParts] using hmem

theorem rowLen_eq_zero_of_card_le {m : Multiset ℕ} {i : ℕ} (h : m.card ≤ i) : rowLen m i = 0 := by
  have hlen : (sortedParts m).length ≤ i := by rw [sortedParts_length]; exact h
  simp only [rowLen]
  exact List.getD_eq_default (sortedParts m) 0 hlen

theorem rowLen_lt_card {m : Multiset ℕ} {i : ℕ} (hi : rowLen m i ≠ 0) : i < m.card := by
  by_contra hge
  exact hi (rowLen_eq_zero_of_card_le (by omega))

/-! ## 3. The assembly lemma -/

/-- Rows filled by cyclic shifts, pairwise column safe, give a Latin tableau. -/
theorem isLatin_of_cyclic_gen {m : Multiset ℕ} (s : ℕ → ℕ)
    (hc : ∀ i i' j, i < i' → rowLen m i ≠ 0 → rowLen m i' ≠ 0 → j < rowLen m i' →
      cyc (rowLen m i) (s i) j ≠ cyc (rowLen m i') (s i') j) :
    IsLatin m := by
  refine ⟨fun i j => cyc (rowLen m i) (s i) j, ?_, ?_⟩
  · intro i
    by_cases h0 : rowLen m i = 0
    · rw [h0]
      exact ⟨fun j hj => absurd hj (Nat.not_lt_zero j),
        fun a ha _ _ _ => absurd ha (by simp)⟩
    · exact ⟨fun j _ => cyc_mem (Nat.pos_of_ne_zero h0), cyc_injOn (Nat.pos_of_ne_zero h0)⟩
  · intro i i' j hne hji hji'
    rcases Nat.lt_or_gt_of_ne hne with h | h
    · exact hc i i' j h (by omega) (by omega) hji'
    · exact (hc i' i j h (by omega) (by omega) hji).symm

/-! ## 4. Family 1: increasing shifts, the staircase condition -/

/-- **Every partition containing the staircase `(card, …, 1)` is Latin.**

Row `i` is the cyclic row of length `λᵢ` with shift `i`. The hypothesis `λᵢ ≥ i+1` makes the shift
admissible, and for `i < i'` the longer row has the smaller shift, which is always column safe. -/
theorem latin_of_staircase {m : Multiset ℕ}
    (h : ∀ i, i < m.card → i + 1 ≤ rowLen m i) : IsLatin m := by
  refine isLatin_of_cyclic_gen (fun i => i) ?_
  intro i i' j hii hi hi' hj
  have hicard : i < m.card := rowLen_lt_card hi
  have hi'card : i' < m.card := rowLen_lt_card hi'
  have hs : i < rowLen m i := by have := h i hicard; omega
  have ht : i' < rowLen m i' := by have := h i' hi'card; omega
  have hBpos : 0 < rowLen m i' := by omega
  have hBA : rowLen m i' ≤ rowLen m i := sortedParts_getD_antitone m (le_of_lt hii)
  exact cyclic_safe_lt hBA hBpos hs ht hii j hj

/-- A partition whose smallest part is at least its number of parts contains the staircase. -/
theorem latin_of_min_ge_card {m : Multiset ℕ} (hmin : ∀ p ∈ m, m.card ≤ p) : IsLatin m :=
  latin_of_staircase fun i hi => by
    have hge := hmin _ (sortedParts_getD_mem m hi)
    simp only [rowLen]
    omega

/-! ## 5. Family 2: decreasing shifts -/

/-- **Decreasing shifts `card-1-i`.** If `card ≤ λᵢ + i` (admissibility) and no row drop
`λᵢ - λᵢ'` equals the index gap `i'-i` at positions `i' < card-1` (safety), the partition is
Latin. -/
theorem latin_of_down_shifts {m : Multiset ℕ}
    (hadm : ∀ i, i < m.card → m.card ≤ rowLen m i + i)
    (hdiag : ∀ i i', i < i' → i' < m.card - 1 → rowLen m i - rowLen m i' ≠ i' - i) :
    IsLatin m := by
  refine isLatin_of_cyclic_gen (fun i => m.card - 1 - i) ?_
  intro i i' j hii hi hi' hj
  have hicard : i < m.card := rowLen_lt_card hi
  have hi'card : i' < m.card := rowLen_lt_card hi'
  have hA : m.card ≤ rowLen m i + i := hadm i hicard
  have hB : m.card ≤ rowLen m i' + i' := hadm i' hi'card
  have hs : m.card - 1 - i < rowLen m i := by omega
  have ht : m.card - 1 - i' < rowLen m i' := by omega
  have hBpos : 0 < rowLen m i' := by omega
  have hBA : rowLen m i' ≤ rowLen m i := sortedParts_getD_antitone m (le_of_lt hii)
  refine cyclic_safe_of_no_gap hBA hBpos hs ht ?_ j hj
  rintro (hst | ⟨heq, ht0⟩)
  · omega
  have hi'lt : i' < m.card - 1 := by
    by_contra hge
    rw [Nat.sub_eq_zero_of_le (by omega : m.card - 1 ≤ i')] at ht0
    exact absurd ht0 (lt_irrefl 0)
  have hK : i + 1 ≤ m.card - 1 := by omega
  have hx : m.card - 1 - i' + (i' - i) = m.card - 1 - i := by omega
  have hgap : rowLen m i - rowLen m i' = i' - i := by omega
  exact hdiag i i' hii hi'lt hgap

/-! ## 4. Collision criteria used for the `(d, a, a, c)` shifts -/

/-- Column safety from the collision criterion: a shorter row is safe if both exceptional cases
of `cyclic_collision_iff` fail. -/
theorem cyclic_safe {A B s t : ℕ} (hBA : B ≤ A) (hB : 0 < B) (hs : s < A) (ht : t < B)
    (h1 : s ≠ t) (h2 : ¬ (s = t + (A - B) ∧ 0 < t)) :
    ∀ j, j < B → cyc A s j ≠ cyc B t j := by
  intro j hj hcon
  rcases (cyclic_collision_iff hBA hB hs ht).mp ⟨j, hj, hcon⟩ with h | h
  · exact h1 h
  · exact h2 h

/-- A shorter row with shift `0` is column safe against a longer row with nonzero shift. -/
theorem cyclic_safe_zero {A B s : ℕ} (hBA : B ≤ A) (hB : 0 < B) (hs : s < A) (h0 : s ≠ 0) :
    ∀ j, j < B → cyc A s j ≠ cyc B 0 j := by
  refine cyclic_safe hBA hB hs hB h0 ?_
  rintro ⟨he, hpos⟩
  omega

/-! ## 5. The shape `(d, a, a, c)` and its row lengths -/

/-- The inner-double shape `(d, a, a, c)`; the final `0` is the empty multiset. -/
private def innerShape (d a c : ℕ) : Multiset ℕ := d ::ₘ a ::ₘ a ::ₘ c ::ₘ 0

/-- Sorted parts of `(d, a, a, c)` are `[d, a, a, c]` when `c < a < d`. -/
theorem sortedParts_innerShape {d a c : ℕ} (had : a < d) (hca : c < a) :
    sortedParts (innerShape d a c) = [d, a, a, c] := by
  have hcons : (([d, a, a, c] : List ℕ) : Multiset ℕ)
      = d ::ₘ a ::ₘ a ::ₘ ({c} : Multiset ℕ) := rfl
  have hcoe : (([d, a, a, c] : List ℕ) : Multiset ℕ) = innerShape d a c := by
    rw [hcons]
    simp [innerShape, Multiset.cons_zero]
  rw [sortedParts, ← hcoe, Multiset.coe_sort]
  refine List.mergeSort_eq_self (r := (· ≥ ·)) ?_
  have h1 : a ≤ d := by omega
  have h2 : c ≤ a := by omega
  have h3 : c ≤ d := by omega
  refine List.Pairwise.cons ?_ (List.Pairwise.cons ?_ (List.Pairwise.cons ?_
    (List.Pairwise.cons ?_ List.Pairwise.nil)))
  all_goals simp [h1, h2, h3]

/-- The row-length table of `(d, a, a, c)`: `d, a, a, c, 0, …`. -/
private def lenOf (d a c i : ℕ) : ℕ :=
  if i = 0 then d else if i < 3 then a else if i = 3 then c else 0

/-- The row lengths of `(d, a, a, c)` are `d, a, a, c, 0, …`. -/
theorem rowLen_innerShape {d a c : ℕ} (had : a < d) (hca : c < a) (i : ℕ) :
    rowLen (innerShape d a c) i = lenOf d a c i := by
  rw [rowLen, sortedParts_innerShape had hca]
  rcases i with _ | _ | _ | _ | i
  · simp [lenOf]
  · simp [lenOf]
  · simp [lenOf]
  · simp [lenOf]
  · have h0 : lenOf d a c (i + 4) = 0 := by
      simp only [lenOf]
      rw [if_neg (by omega), if_neg (by omega), if_neg (by omega)]
    rw [h0]
    exact List.getD_eq_default _ _ (by simp)

theorem rowLen_innerShape_zero {d a c : ℕ} (had : a < d) (hca : c < a) : rowLen (innerShape d a c) 0 = d := by
  rw [rowLen_innerShape had hca]; simp [lenOf]

theorem rowLen_innerShape_one {d a c : ℕ} (had : a < d) (hca : c < a) : rowLen (innerShape d a c) 1 = a := by
  rw [rowLen_innerShape had hca]; simp [lenOf]

theorem rowLen_innerShape_two {d a c : ℕ} (had : a < d) (hca : c < a) : rowLen (innerShape d a c) 2 = a := by
  rw [rowLen_innerShape had hca]; simp [lenOf]

theorem rowLen_innerShape_three {d a c : ℕ} (had : a < d) (hca : c < a) : rowLen (innerShape d a c) 3 = c := by
  rw [rowLen_innerShape had hca]; simp [lenOf]

theorem rowLen_innerShape_ge_four {d a c i : ℕ} (had : a < d) (hca : c < a) (hi : 4 ≤ i) :
    rowLen (innerShape d a c) i = 0 := by
  rw [rowLen_innerShape had hca]
  simp only [lenOf]
  rw [if_neg (by omega), if_neg (by omega), if_neg (by omega)]

/-! ## 6. The shifts `s₀ = 3 + (d - a)`, `s₁ = 1`, `s₂ = 2`, `s₃ = 0` -/

/-- Row shifts for the inner-double family. -/
private def sh (d a : ℕ) (i : ℕ) : ℕ :=
  if i = 0 then 3 + (d - a) else if i = 1 then 1 else if i = 2 then 2 else 0

theorem sh_zero (d a : ℕ) : sh d a 0 = 3 + (d - a) := by simp [sh]
theorem sh_one (d a : ℕ) : sh d a 1 = 1 := by simp [sh]
theorem sh_two (d a : ℕ) : sh d a 2 = 2 := by simp [sh]
theorem sh_three (d a : ℕ) : sh d a 3 = 0 := by simp [sh]

/-- Admissibility: every nonempty row's shift is smaller than its length. -/
theorem sh_lt_rowLen {d a c : ℕ} (hc : 0 < c) (hca : c < a) (had : a < d) (ha : 4 ≤ a)
    (i : ℕ) (hi : rowLen (innerShape d a c) i ≠ 0) : sh d a i < rowLen (innerShape d a c) i := by
  have hi4 : i < 4 := by
    by_contra hge
    exact hi (rowLen_innerShape_ge_four had hca (by omega))
  interval_cases i
  · rw [sh_zero, rowLen_innerShape_zero had hca]; omega
  · rw [sh_one, rowLen_innerShape_one had hca]; omega
  · rw [sh_two, rowLen_innerShape_two had hca]; omega
  · rw [sh_three, rowLen_innerShape_three had hca]; omega

/-- Column safety of the six row pairs among rows `0, 1, 2, 3`. -/
theorem col_safe {d a c : ℕ} (hc : 0 < c) (hca : c < a) (had : a < d) (ha : 4 ≤ a) :
    ∀ i i' j : ℕ, i < i' → rowLen (innerShape d a c) i ≠ 0 → rowLen (innerShape d a c) i' ≠ 0 →
      j < rowLen (innerShape d a c) i' →
      cyc (rowLen (innerShape d a c) i) (sh d a i) j ≠ cyc (rowLen (innerShape d a c) i') (sh d a i') j := by
  intro i i' j hii hi hi' hj
  have hi4 : i < 4 := by
    by_contra hge
    exact hi (rowLen_innerShape_ge_four had hca (by omega))
  have hi'4 : i' < 4 := by
    by_contra hge
    exact hi' (rowLen_innerShape_ge_four had hca (by omega))
  rcases i with _ | _ | _ | _ | i4
  · rcases i' with _ | _ | _ | _ | i4
    · exact absurd hii (by omega)
    · rw [rowLen_innerShape_zero had hca, rowLen_innerShape_one had hca, sh_zero, sh_one]
      rw [rowLen_innerShape_one had hca] at hj
      refine cyclic_safe (A := d) (B := a) (s := 3 + (d - a)) (t := 1)
        (by omega) (by omega) (by omega) (by omega) (by omega) ?_ j hj
      rintro ⟨h, _⟩
      omega
    · rw [rowLen_innerShape_zero had hca, rowLen_innerShape_two had hca, sh_zero, sh_two]
      rw [rowLen_innerShape_two had hca] at hj
      refine cyclic_safe (A := d) (B := a) (s := 3 + (d - a)) (t := 2)
        (by omega) (by omega) (by omega) (by omega) (by omega) ?_ j hj
      rintro ⟨h, _⟩
      omega
    · rw [rowLen_innerShape_zero had hca, rowLen_innerShape_three had hca, sh_zero, sh_three]
      rw [rowLen_innerShape_three had hca] at hj
      refine cyclic_safe_zero (A := d) (B := c) (s := 3 + (d - a))
        (by omega) hc (by omega) (by omega) j hj
    · exact absurd hi'4 (by omega)
  · rcases i' with _ | _ | _ | _ | i4
    · exact absurd hii (by omega)
    · exact absurd hii (by omega)
    · rw [rowLen_innerShape_one had hca, rowLen_innerShape_two had hca, sh_one, sh_two]
      rw [rowLen_innerShape_two had hca] at hj
      refine cyclic_safe (A := a) (B := a) (s := 1) (t := 2)
        (by omega) (by omega) (by omega) (by omega) (by omega) ?_ j hj
      rintro ⟨h, _⟩
      omega
    · rw [rowLen_innerShape_one had hca, rowLen_innerShape_three had hca, sh_one, sh_three]
      rw [rowLen_innerShape_three had hca] at hj
      refine cyclic_safe_zero (A := a) (B := c) (s := 1)
        (by omega) hc (by omega) (by omega) j hj
    · exact absurd hi'4 (by omega)
  · rcases i' with _ | _ | _ | _ | i4
    · exact absurd hii (by omega)
    · exact absurd hii (by omega)
    · exact absurd hii (by omega)
    · rw [rowLen_innerShape_two had hca, rowLen_innerShape_three had hca, sh_two, sh_three]
      rw [rowLen_innerShape_three had hca] at hj
      refine cyclic_safe_zero (A := a) (B := c) (s := 2)
        (by omega) hc (by omega) (by omega) j hj
    · exact absurd hi'4 (by omega)
  · rcases i' with _ | _ | _ | _ | i4
    all_goals exact absurd hi'4 (by omega)
  · exact absurd hi4 (by omega)

/-! ## 7. The theorem -/

/-- The inner-double family `(d, a, a, c)` with `a ≥ 4` is Latin. -/
theorem latin_inner {d a c : ℕ} (hc : 0 < c) (hca : c < a) (had : a < d) (ha : 4 ≤ a) :
    IsLatin (d ::ₘ a ::ₘ a ::ₘ c ::ₘ 0) :=
  isLatin_of_cyclic_gen (sh d a)
    (fun i i' j hii hi hi' hj => col_safe hc hca had ha i i' j hii hi hi' hj)

/-! ### The residuals and the assembly -/

/-- `R2.H2` restricted to partitions with at least five rows that are **not** the inner-double
family `(d,a,a,c)` proved in this file. -/
def H1 : Prop :=
  ∀ (n : Nat) (lam : Nat.Partition n) (a : Nat),
    lam.parts.count a = 2 → (∀ b, b ≠ a → lam.parts.count b ≤ 1) →
    (∃ b, b ∈ lam.parts ∧ b < a) → 5 ≤ lam.parts.card →
    (¬ ∃ d c : Nat, 0 < c ∧ c < a ∧ a < d ∧ 4 ≤ a ∧
      lam.parts = d ::ₘ a ::ₘ a ::ₘ c ::ₘ 0) →
    IsWide lam.parts → IsLatin lam.parts

/-- `R2.H2` restricted to partitions with at most four rows that are **not** the inner-double
family `(d,a,a,c)` proved in this file. -/
def H2 : Prop :=
  ∀ (n : Nat) (lam : Nat.Partition n) (a : Nat),
    lam.parts.count a = 2 → (∀ b, b ≠ a → lam.parts.count b ≤ 1) →
    (∃ b, b ∈ lam.parts ∧ b < a) → lam.parts.card ≤ 4 →
    (¬ ∃ d c : Nat, 0 < c ∧ c < a ∧ a < d ∧ 4 ≤ a ∧
      lam.parts = d ::ₘ a ::ₘ a ::ₘ c ::ₘ 0) →
    IsWide lam.parts → IsLatin lam.parts

theorem main : H1 → H2 → OMA.R_opg_wide_partition_conjecture_R2.H2 := by
  intro h1 h2 n lam a hcount huniq hsmall hw
  by_cases hfam : ∃ d c : Nat, 0 < c ∧ c < a ∧ a < d ∧ 4 ≤ a ∧
      lam.parts = d ::ₘ a ::ₘ a ::ₘ c ::ₘ 0
  · obtain ⟨d, c, hc, hca, had, ha, hEq⟩ := hfam
    rw [hEq]
    exact latin_inner hc hca had ha
  by_cases h5 : 5 ≤ lam.parts.card
  · exact h1 n lam a hcount huniq hsmall h5 hfam hw
  · exact h2 n lam a hcount huniq hsmall (by omega) hfam hw

end OMA.R_opg_wide_partition_conjecture_R2_H2_R12
