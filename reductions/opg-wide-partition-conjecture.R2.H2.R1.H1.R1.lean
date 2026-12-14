import OMAReductions.R_opg_wide_partition_conjecture_R2_H2_R1

-- Reduction opg-wide-partition-conjecture.R2.H2.R1.H1.R1 of step opg-wide-partition-conjecture.R2.H2.R1.H1
-- Credit: @saques

/-!
# The no-free-slot residual with `1` as a part: the cases `a ≤ 5` are closed

Write the partition as `hi ++ a :: a :: lo` (`decompose_unique_double`).

* `a = 2` cannot occur: the subpartition `{2, 2, 1}` is not wide.
* `a = 3`: the subpartition `{3, 3, 2, 1}` is not wide, so `lo = [1]`; the no-free-slot
  hypothesis at `v = 2` puts `5` among the parts, and `{5, 4, 3, 3, 1}` is not wide, so `4` is
  not a part. The rows of `hi` are filled backwards (`T i j = λᵢ - j`, cell sum `λᵢ ≥ 5`) and the
  three low rows with `[2, 3, 1]`, `[3, 1, 2]`, `[1]` (cell sums `T i j + j ≤ 4`).
* `a = 4`: `{4, 4, 3, 2, 1}` is not wide, so the parts below `4` are `{1}`, `{2, 1}` or `{3, 1}`.
  Every configuration of the parts `5, 6, 7, 8` is either not wide (an explicit sub-multiset
  violates dominance) or Latin by the threshold lemma `finish`: the parts above a threshold `K`
  are simple and filled backwards (cell sum `λᵢ > K`), the parts `≤ K` are filled by an explicit
  table with cell sums `≤ K`. The remaining configuration is the consecutive chain
  `1, 4, 4, 5, 6, …, m` with `m + 1` the first missing part (`m ≥ 8`); it is filled by the explicit
  period-3 rule of `chain_case` with threshold `K = m + 1`.
* `a = 5` with no part among `2, 3, 4`: `7, 8, 9` are forced; if `6` is not a part the block
  `[5, 5, 1]` is filled with cell sums `≤ 6`, otherwise the chain `1, 5, 5, 6, …, m` is filled
  by an explicit period-2 rule (`chain5_case`).
* `a = 5` with at least two of `2, 3, 4` among the parts: every configuration is either not wide or
  closed by a threshold table (`case_a5`).
* `a = 5` with `lo = [1, 4]` (`2, 3` not parts): `7, 8` are forced; without `6` the block
  `[5, 5, 4, 1]` is filled with cell sums `≤ 6`; otherwise the chain `1, 4, 5, 5, 6, …, m` (first
  missing part `m + 1`) is filled by explicit tables for `m ≤ 13` and for `m ≥ 14` by an explicit
  period-2 rule on the rows `≥ 13` above a fixed table for `12, …, 6, 5, 5, 4, 1` (`chain14_case`).
* `a = 5` with `lo = [1, 3]` (`2, 4` not parts): `7, 9` are forced; without `6` the block
  `[5, 5, 3, 1]` is filled with cell sums `≤ 6`, with `6` but without `8` the block
  `[7, 6, 5, 5, 3, 1]` with cell sums `≤ 8`; otherwise the chain `1, 3, 5, 5, 6, …, m` is filled
  like the `lo = [1, 4]` chain (same rule for the rows `≥ 13`, other fixed table; `chain13_case`).
* `a = 5` with `lo = [1, 2]` (`3, 4` not parts): `8, 9` are forced; without `6` the block
  `[5, 5, 2, 1]` is filled with cell sums `≤ 6`, with `6` but without `7` the block
  `[6, 5, 5, 2, 1]` with cell sums `≤ 7`; otherwise the chain `1, 2, 5, 5, 6, …, m` is filled like
  the `lo = [1, 4]` chain (same rule for the rows `≥ 13`, other fixed table; `chain12_case`).
* So `a ≤ 5` is closed.
* `a = 6`: with `m + 1` the first missing part `≥ 7` (`Nat.find`), the parts `≤ m + 1` are known.
  For the parts-below-`6` sets `{1, 4, 5}`, `{1, 2, 3, 4, 5}`, `{1, 2, 3, 4}`, `{1, 2, 3, 5}`, `{1, 2, 4, 5}`, `{1, 3, 4, 5}`, `{1}`, `{1, 2}`, `{1, 3}` every `m` is either excluded by the no-free-slot
  hypothesis, filled by an explicit threshold table (`K = m + 1`), or not wide (`case6_lo*`).
  For `{1}`, `{1, 2}`, `{1, 3}` and `m ≥ 17` the table is a periodic chain: a fixed bottom block plus one row per
  `L ∈ [15, m]` given by a shape-indexed formula; validity is proved once for all `m` (`c6P1`–`c6P3`).
* What remains is `a = 6` with parts below `6` among `{1, 4}`, `{1, 5}`, `{1, 2, 3}`, `{1, 2, 4}`, `{1, 2, 5}`, `{1, 3, 4}`, `{1, 3, 5}` (`H1`) and `a ≥ 7` (`H2`).
-/

namespace OMA.R_opg_wide_partition_conjecture_R2_H2_R1_H1_R1

open OMA.S_opg_wide_partition_conjecture OMA.R_opg_wide_partition_conjecture_R2_H2_R1

/-- The residual with doubled part `a = 6` and parts below `6` one of the remaining sets. -/
def H1 : Prop :=
  ∀ (n : ℕ) (lam : Nat.Partition n) (a : ℕ), a = 6 →
    lam.parts.count a = 2 →
    (∀ b ≠ a, lam.parts.count b ≤ 1) →
    (∃ b ∈ lam.parts, b < a) →
    (∃ b ∈ lam.parts, a < b) →
    (∀ v, 1 ≤ v → v < a → v ∈ lam.parts ∨ v + a ∈ lam.parts) →
    1 ∈ lam.parts →
    ((2 ∉ lam.parts ∧ 3 ∉ lam.parts ∧ 4 ∈ lam.parts ∧ 5 ∉ lam.parts) ∨
      (2 ∉ lam.parts ∧ 3 ∉ lam.parts ∧ 4 ∉ lam.parts ∧ 5 ∈ lam.parts) ∨
      (2 ∈ lam.parts ∧ 3 ∈ lam.parts ∧ 4 ∉ lam.parts ∧ 5 ∉ lam.parts) ∨
      (2 ∈ lam.parts ∧ 3 ∉ lam.parts ∧ 4 ∈ lam.parts ∧ 5 ∉ lam.parts) ∨
      (2 ∈ lam.parts ∧ 3 ∉ lam.parts ∧ 4 ∉ lam.parts ∧ 5 ∈ lam.parts) ∨
      (2 ∉ lam.parts ∧ 3 ∈ lam.parts ∧ 4 ∈ lam.parts ∧ 5 ∉ lam.parts) ∨
      (2 ∉ lam.parts ∧ 3 ∈ lam.parts ∧ 4 ∉ lam.parts ∧ 5 ∈ lam.parts)) →
    IsWide lam.parts → IsLatin lam.parts

/-- The residual with doubled part `a ≥ 7`. -/
def H2 : Prop :=
  ∀ (n : ℕ) (lam : Nat.Partition n) (a : ℕ), 7 ≤ a →
    lam.parts.count a = 2 →
    (∀ b ≠ a, lam.parts.count b ≤ 1) →
    (∃ b ∈ lam.parts, b < a) →
    (∃ b ∈ lam.parts, a < b) →
    (∀ v, 1 ≤ v → v < a → v ∈ lam.parts ∨ v + a ∈ lam.parts) →
    1 ∈ lam.parts →
    IsWide lam.parts → IsLatin lam.parts

lemma low3_row (k j : ℕ) (hk : k < 3) (hj : j < [3, 3, 1].getD k 0) :
    1 ≤ (([[2, 3, 1], [3, 1, 2], [1]].getD k []).getD j 0) ∧
    (([[2, 3, 1], [3, 1, 2], [1]].getD k []).getD j 0) ≤ [3, 3, 1].getD k 0 ∧
    (([[2, 3, 1], [3, 1, 2], [1]].getD k []).getD j 0) + j ≤ 4 := by
  rcases (show k = 0 ∨ k = 1 ∨ k = 2 by omega) with rfl | rfl | rfl
  · change j < 3 at hj; interval_cases j <;> decide
  · change j < 3 at hj; interval_cases j <;> decide
  · change j < 1 at hj; interval_cases j; decide

lemma low3_inj (k j j' : ℕ) (hk : k < 3) (hj : j < [3, 3, 1].getD k 0)
    (hj' : j' < [3, 3, 1].getD k 0)
    (h : (([[2, 3, 1], [3, 1, 2], [1]].getD k []).getD j 0) =
      (([[2, 3, 1], [3, 1, 2], [1]].getD k []).getD j' 0)) : j = j' := by
  rcases (show k = 0 ∨ k = 1 ∨ k = 2 by omega) with rfl | rfl | rfl
  · change j < 3 at hj; change j' < 3 at hj'
    interval_cases j <;> interval_cases j' <;> simp_all
  · change j < 3 at hj; change j' < 3 at hj'
    interval_cases j <;> interval_cases j' <;> simp_all
  · change j < 1 at hj; change j' < 1 at hj'
    omega

lemma low3_col (k k' j : ℕ) (hk : k < 3) (hk' : k' < 3) (hne : k ≠ k')
    (hj : j < [3, 3, 1].getD k 0) (hj' : j < [3, 3, 1].getD k' 0) :
    (([[2, 3, 1], [3, 1, 2], [1]].getD k []).getD j 0) ≠
      (([[2, 3, 1], [3, 1, 2], [1]].getD k' []).getD j 0) := by
  rcases (show k = 0 ∨ k = 1 ∨ k = 2 by omega) with rfl | rfl | rfl <;>
  rcases (show k' = 0 ∨ k' = 1 ∨ k' = 2 by omega) with rfl | rfl | rfl <;>
  first
  | exact absurd rfl hne
  | (have hj3 : j < 3 := by
       have h : ∀ k : ℕ, k < 3 → [3, 3, 1].getD k 0 ≤ 3 := by decide
       exact lt_of_lt_of_le hj (h _ (by omega))
     interval_cases j <;> simp_all)

/-- `hi ++ [3, 3, 1]` is Latin when `hi` is strictly decreasing with every part at least `5`. -/
theorem latin_a3 (hi : List ℕ) (hhi : hi.Pairwise (· > ·)) (h5 : ∀ d ∈ hi, 5 ≤ d) :
    IsLatin ((hi ++ [3, 3, 1] : List ℕ) : Multiset ℕ) := by
  classical
  set m : Multiset ℕ := ((hi ++ [3, 3, 1] : List ℕ) : Multiset ℕ) with hm
  have hdec : (hi ++ 3 :: 3 :: [1]).Pairwise (· ≥ ·) :=
    pairwise_ge_doubled hhi (by simp) (fun d hd => by have := h5 d hd; omega) (by simp)
  have hrow : sortedParts m = hi ++ [3, 3, 1] := by
    rw [hm]; exact sortedParts_coe_eq hdec
  have hlen_hi : ∀ i, i < hi.length → rowLen m i = hi.getD i 0 := by
    intro i hi'
    rw [rowLen, hrow, List.getD_append _ _ 0 i hi']
  have hlen_lo : ∀ i, hi.length ≤ i → rowLen m i = [3, 3, 1].getD (i - hi.length) 0 := by
    intro i hi'
    rw [rowLen, hrow, List.getD_append_right _ _ 0 i hi']
  have hmem : ∀ i, i < hi.length → hi.getD i 0 ∈ hi := by
    intro i hi'
    rw [List.getD_eq_getElem (l := hi) (d := 0) hi']
    exact List.getElem_mem hi'
  have hinj : ∀ i i', i < hi.length → i' < hi.length → hi.getD i 0 = hi.getD i' 0 → i = i' := by
    intro i i' h1 h2 h
    rw [List.getD_eq_getElem (l := hi) (d := 0) h1, List.getD_eq_getElem (l := hi) (d := 0) h2] at h
    have hnd : hi.Nodup := hhi.imp (fun h => by omega)
    exact (hnd.getElem_inj_iff).mp h
  have hlo_len : ∀ k, 3 ≤ k → [3, 3, 1].getD k 0 = 0 := by
    intro k hk
    rw [List.getD_eq_default _ _ (by simpa using hk)]
  refine ⟨fun i j => if i < hi.length then hi.getD i 0 - j else (([[2, 3, 1], [3, 1, 2], [1]].getD (i - hi.length) []).getD j 0),
    ?_, ?_⟩
  · intro i
    by_cases hi' : i < hi.length
    · rw [hlen_hi i hi']
      refine ⟨?_, ?_⟩
      · intro j hj
        simp only [hi', if_true, Finset.mem_Icc]
        omega
      · intro j hj j' hj' h
        simp only [hi', if_true] at h
        simp only [Set.mem_Iio] at hj hj'
        omega
    · have hge : hi.length ≤ i := by omega
      rw [hlen_lo i hge]
      by_cases hk : i - hi.length < 3
      · refine ⟨?_, ?_⟩
        · intro j hj
          simp only [hi', if_false, Finset.mem_Icc]
          have := low3_row (i - hi.length) j hk hj
          omega
        · intro j hj j' hj' h
          simp only [hi', if_false] at h
          exact low3_inj (i - hi.length) j j' hk hj hj' h
      · rw [hlo_len _ (by omega)]
        refine ⟨fun j hj => absurd hj (by omega), ?_⟩
        intro j hj
        simp at hj
  · intro i i' j hne hj hj'
    by_cases hi1 : i < hi.length <;> by_cases hi2 : i' < hi.length
    · simp only [hi1, hi2, if_true]
      rw [hlen_hi i hi1] at hj
      rw [hlen_hi i' hi2] at hj'
      intro h
      apply hne
      apply hinj i i' hi1 hi2
      omega
    · simp only [hi1, hi2, if_true, if_false]
      rw [hlen_hi i hi1] at hj
      have hge : hi.length ≤ i' := by omega
      rw [hlen_lo i' hge] at hj'
      have hk : i' - hi.length < 3 := by
        by_contra hk
        rw [hlo_len _ (by omega)] at hj'
        omega
      have h1 := low3_row (i' - hi.length) j hk hj'
      have h2 := h5 _ (hmem i hi1)
      omega
    · simp only [hi1, hi2, if_true, if_false]
      rw [hlen_hi i' hi2] at hj'
      have hge : hi.length ≤ i := by omega
      rw [hlen_lo i hge] at hj
      have hk : i - hi.length < 3 := by
        by_contra hk
        rw [hlo_len _ (by omega)] at hj
        omega
      have h1 := low3_row (i - hi.length) j hk hj
      have h2 := h5 _ (hmem i' hi2)
      omega
    · simp only [hi1, hi2, if_false]
      have hge : hi.length ≤ i := by omega
      have hge' : hi.length ≤ i' := by omega
      rw [hlen_lo i hge] at hj
      rw [hlen_lo i' hge'] at hj'
      have hk : i - hi.length < 3 := by
        by_contra hk
        rw [hlo_len _ (by omega)] at hj
        omega
      have hk' : i' - hi.length < 3 := by
        by_contra hk
        rw [hlo_len _ (by omega)] at hj'
        omega
      exact low3_col _ _ j hk hk' (by omega) hj hj'

/-- `conjugate` of a list-built multiset, computed on the list. -/
lemma conjugate_coe (l : List ℕ) :
    conjugate (↑l : Multiset ℕ) = (List.range (l.foldr max 0)).map (fun j => l.countP (fun p => j < p)) := by
  simp [conjugate, Multiset.sup_coe, Multiset.coe_countP]

/-- A subpartition given by a list of values, each occurring at most as often as in `lam`. -/
lemma sub_le {n : ℕ} (lam : Nat.Partition n) (l : List ℕ)
    (h : ∀ x, l.count x ≤ lam.parts.count x) : (↑l : Multiset ℕ) ≤ lam.parts := by
  rw [Multiset.le_iff_count]
  intro x
  simpa using h x

lemma one_le_count {n : ℕ} {lam : Nat.Partition n} {x : ℕ} (hx : x ∈ lam.parts) :
    1 ≤ lam.parts.count x := Multiset.count_pos.mpr hx

theorem a2_impossible {n : ℕ} (lam : Nat.Partition n) (ha : lam.parts.count 2 = 2)
    (h1 : 1 ∈ lam.parts) (hw : IsWide lam.parts) : False := by
  have hle : (↑[2, 2, 1] : Multiset ℕ) ≤ lam.parts := by
    apply sub_le
    intro x
    by_cases h2 : x = 2
    · subst h2; simp [ha]
    by_cases h1' : x = 1
    · subst h1'; simpa using one_le_count h1
    · simp only [List.count_cons, List.count_nil, beq_iff_eq]
      split_ifs <;> omega
  have hd := hw _ hle 1
  rw [conjugate_coe, sortedParts_coe_eq (by decide)] at hd
  revert hd
  decide

theorem two_not_mem {n : ℕ} (lam : Nat.Partition n) (ha : lam.parts.count 3 = 2)
    (h1 : 1 ∈ lam.parts) (hw : IsWide lam.parts) : 2 ∉ lam.parts := by
  intro h2
  have hle : (↑[3, 3, 2, 1] : Multiset ℕ) ≤ lam.parts := by
    apply sub_le
    intro x
    by_cases h3 : x = 3
    · subst h3; simp [ha]
    by_cases h2' : x = 2
    · subst h2'; simpa using one_le_count h2
    by_cases h1' : x = 1
    · subst h1'; simpa using one_le_count h1
    · simp only [List.count_cons, List.count_nil, beq_iff_eq]
      split_ifs <;> omega
  have hd := hw _ hle 1
  rw [conjugate_coe, sortedParts_coe_eq (by decide)] at hd
  revert hd
  decide

theorem four_not_mem {n : ℕ} (lam : Nat.Partition n) (ha : lam.parts.count 3 = 2)
    (h1 : 1 ∈ lam.parts) (h5 : 5 ∈ lam.parts) (hw : IsWide lam.parts) : 4 ∉ lam.parts := by
  intro h4
  have hle : (↑[5, 4, 3, 3, 1] : Multiset ℕ) ≤ lam.parts := by
    apply sub_le
    intro x
    by_cases h3 : x = 3
    · subst h3; simp [ha]
    by_cases h5' : x = 5
    · subst h5'; simpa using one_le_count h5
    by_cases h4' : x = 4
    · subst h4'; simpa using one_le_count h4
    by_cases h1' : x = 1
    · subst h1'; simpa using one_le_count h1
    · simp only [List.count_cons, List.count_nil, beq_iff_eq]
      split_ifs <;> omega
  have hd := hw _ hle 3
  rw [conjugate_coe, sortedParts_coe_eq (by decide)] at hd
  revert hd
  decide

/-- A list `B` of parts at most `K`, filled by the rows of `F` with every cell sum
`entry + column` at most `K`, glued under strictly decreasing parts `hi` all above `K` (each
filled backwards, cell sum `λᵢ > K`) gives a Latin multiset. -/
theorem latin_block (hi B : List ℕ) (G : ℕ → ℕ → ℕ) (K : ℕ)
    (hhi : hi.Pairwise (· > ·)) (hK : ∀ d ∈ hi, K < d)
    (hB : B.Pairwise (· ≥ ·)) (hBK : ∀ d ∈ B, d ≤ K)
    (h1 : ∀ k < B.length, ∀ j < B.getD k 0,
      1 ≤ G k j ∧ G k j ≤ B.getD k 0 ∧
        G k j + j ≤ K)
    (h2 : ∀ k < B.length, ∀ j < B.getD k 0, ∀ j' < B.getD k 0,
      G k j = G k j' → j = j')
    (h3 : ∀ k < B.length, ∀ k' < k, ∀ j < B.getD k 0, j < B.getD k' 0 →
      G k j ≠ G k' j) :
    IsLatin ((hi ++ B : List ℕ) : Multiset ℕ) := by
  classical
  set m : Multiset ℕ := ((hi ++ B : List ℕ) : Multiset ℕ) with hm
  have hdec : (hi ++ B).Pairwise (· ≥ ·) := by
    rw [List.pairwise_append]
    refine ⟨hhi.imp le_of_lt, hB, ?_⟩
    intro x hx y hy
    have := hK x hx
    have := hBK y hy
    omega
  have hrow : sortedParts m = hi ++ B := by
    rw [hm]; exact sortedParts_coe_eq hdec
  have hlen_hi : ∀ i, i < hi.length → rowLen m i = hi.getD i 0 := by
    intro i hi'
    rw [rowLen, hrow, List.getD_append _ _ 0 i hi']
  have hlen_lo : ∀ i, hi.length ≤ i → rowLen m i = B.getD (i - hi.length) 0 := by
    intro i hi'
    rw [rowLen, hrow, List.getD_append_right _ _ 0 i hi']
  have hmem : ∀ i, i < hi.length → hi.getD i 0 ∈ hi := by
    intro i hi'
    rw [List.getD_eq_getElem (l := hi) (d := 0) hi']
    exact List.getElem_mem hi'
  have hinj : ∀ i i', i < hi.length → i' < hi.length → hi.getD i 0 = hi.getD i' 0 → i = i' := by
    intro i i' h1 h2 h
    rw [List.getD_eq_getElem (l := hi) (d := 0) h1, List.getD_eq_getElem (l := hi) (d := 0) h2] at h
    have hnd : hi.Nodup := hhi.imp (fun h => by omega)
    exact (hnd.getElem_inj_iff).mp h
  have hlo_len : ∀ k, B.length ≤ k → B.getD k 0 = 0 := by
    intro k hk
    rw [List.getD_eq_default _ _ hk]
  refine ⟨fun i j => if i < hi.length then hi.getD i 0 - j
    else G (i - hi.length) j, ?_, ?_⟩
  · intro i
    by_cases hi' : i < hi.length
    · rw [hlen_hi i hi']
      refine ⟨?_, ?_⟩
      · intro j hj
        simp only [hi', if_true, Finset.mem_Icc]
        omega
      · intro j hj j' hj' h
        simp only [hi', if_true] at h
        simp only [Set.mem_Iio] at hj hj'
        omega
    · have hge : hi.length ≤ i := by omega
      rw [hlen_lo i hge]
      by_cases hk : i - hi.length < B.length
      · refine ⟨?_, ?_⟩
        · intro j hj
          simp only [hi', if_false, Finset.mem_Icc]
          have := h1 (i - hi.length) hk j hj
          omega
        · intro j hj j' hj' h
          simp only [hi', if_false] at h
          exact h2 (i - hi.length) hk j hj j' hj' h
      · rw [hlo_len _ (by omega)]
        refine ⟨fun j hj => absurd hj (by omega), ?_⟩
        intro j hj
        simp at hj
  · intro i i' j hne hj hj'
    by_cases hi1 : i < hi.length <;> by_cases hi2 : i' < hi.length
    · simp only [hi1, hi2, if_true]
      rw [hlen_hi i hi1] at hj
      rw [hlen_hi i' hi2] at hj'
      intro h
      apply hne
      apply hinj i i' hi1 hi2
      omega
    · simp only [hi1, hi2, if_true, if_false]
      rw [hlen_hi i hi1] at hj
      have hge : hi.length ≤ i' := by omega
      rw [hlen_lo i' hge] at hj'
      have hk : i' - hi.length < B.length := by
        by_contra hk
        rw [hlo_len _ (by omega)] at hj'
        omega
      have e1 := h1 (i' - hi.length) hk j hj'
      have e2 := hK _ (hmem i hi1)
      omega
    · simp only [hi1, hi2, if_true, if_false]
      rw [hlen_hi i' hi2] at hj'
      have hge : hi.length ≤ i := by omega
      rw [hlen_lo i hge] at hj
      have hk : i - hi.length < B.length := by
        by_contra hk
        rw [hlo_len _ (by omega)] at hj
        omega
      have e1 := h1 (i - hi.length) hk j hj
      have e2 := hK _ (hmem i' hi2)
      omega
    · simp only [hi1, hi2, if_false]
      have hge : hi.length ≤ i := by omega
      have hge' : hi.length ≤ i' := by omega
      rw [hlen_lo i hge] at hj
      rw [hlen_lo i' hge'] at hj'
      have hk : i - hi.length < B.length := by
        by_contra hk
        rw [hlo_len _ (by omega)] at hj
        omega
      have hk' : i' - hi.length < B.length := by
        by_contra hk
        rw [hlo_len _ (by omega)] at hj'
        omega
      rcases Nat.lt_or_gt_of_ne (show i - hi.length ≠ i' - hi.length by omega) with h | h
      · exact (h3 _ hk' _ h j hj' hj).symm
      · exact h3 _ hk _ h j hj hj'

/-- (Function form.) If the parts up to `K` are exactly the list `B` (with multiplicity) and every part above `K`
is simple, a filling of `B` with cell sums at most `K` makes the partition Latin. -/
theorem finish_fun {n : ℕ} (lam : Nat.Partition n) (K : ℕ) (B : List ℕ) (G : ℕ → ℕ → ℕ)
    (hrest : ∀ d, K < d → lam.parts.count d ≤ 1)
    (hcount : ∀ d, d ≤ K → lam.parts.count d = B.count d)
    (hBK : ∀ d ∈ B, d ≤ K) (hB : B.Pairwise (· ≥ ·))
    (h1 : ∀ k < B.length, ∀ j < B.getD k 0,
      1 ≤ G k j ∧ G k j ≤ B.getD k 0 ∧
        G k j + j ≤ K)
    (h2 : ∀ k < B.length, ∀ j < B.getD k 0, ∀ j' < B.getD k 0,
      G k j = G k j' → j = j')
    (h3 : ∀ k < B.length, ∀ k' < k, ∀ j < B.getD k 0, j < B.getD k' 0 →
      G k j ≠ G k' j) :
    IsLatin lam.parts := by
  classical
  set s := sortedParts lam.parts with hsdef
  have hs : s.Pairwise (· ≥ ·) := Multiset.pairwise_sort lam.parts (· ≥ ·)
  have hcs : ∀ d, s.count d = lam.parts.count d := fun d => count_sortedParts lam.parts d
  set hi := s.filter (fun d => decide (K < d)) with hhidef
  have hcount_hi : ∀ d, hi.count d = if K < d then lam.parts.count d else 0 := by
    intro d
    by_cases h : K < d
    · rw [if_pos h, hhidef, List.count_filter (by simpa using h), hcs]
    · rw [if_neg h]
      exact List.count_eq_zero.mpr (fun hd => h (by simpa using (List.mem_filter.mp hd).2))
  have hnd : hi.Nodup := by
    rw [List.nodup_iff_count_le_one]
    intro d
    rw [hcount_hi]
    split_ifs with h
    · exact hrest d h
    · omega
  have hhi : hi.Pairwise (· > ·) :=
    ((hs.filter _).and (List.nodup_iff_pairwise_ne.mp hnd)).imp (fun h => by dsimp at h; omega)
  have hK : ∀ d ∈ hi, K < d := by
    intro d hd
    simpa using (List.mem_filter.mp hd).2
  have heq : lam.parts = ((hi ++ B : List ℕ) : Multiset ℕ) := by
    ext d
    rw [Multiset.coe_count, List.count_append, hcount_hi]
    by_cases h : K < d
    · have : B.count d = 0 := List.count_eq_zero.mpr (fun hd => by have := hBK d hd; omega)
      simp [h, this]
    · simp [h, hcount d (by omega)]
  rw [heq]
  exact latin_block hi B G K hhi hK hB hBK h1 h2 h3

/-- If the parts up to `K` are exactly the list `B` (with multiplicity) and every part above `K`
is simple, a filling of `B` (rows of `F`) with cell sums at most `K` makes the partition Latin. -/
theorem finish {n : ℕ} (lam : Nat.Partition n) (K : ℕ) (B : List ℕ) (F : List (List ℕ))
    (hrest : ∀ d, K < d → lam.parts.count d ≤ 1)
    (hcount : ∀ d, d ≤ K → lam.parts.count d = B.count d)
    (hBK : ∀ d ∈ B, d ≤ K) (hB : B.Pairwise (· ≥ ·))
    (h1 : ∀ k < B.length, ∀ j < B.getD k 0,
      1 ≤ (F.getD k []).getD j 0 ∧ (F.getD k []).getD j 0 ≤ B.getD k 0 ∧
        (F.getD k []).getD j 0 + j ≤ K)
    (h2 : ∀ k < B.length, ∀ j < B.getD k 0, ∀ j' < B.getD k 0,
      (F.getD k []).getD j 0 = (F.getD k []).getD j' 0 → j = j')
    (h3 : ∀ k < B.length, ∀ k' < k, ∀ j < B.getD k 0, j < B.getD k' 0 →
      (F.getD k []).getD j 0 ≠ (F.getD k' []).getD j 0) :
    IsLatin lam.parts :=
  finish_fun lam K B (fun k j => (F.getD k []).getD j 0) hrest hcount hBK hB h1 h2 h3

/-- A sublist of the parts, given as a list, whose dominance fails at some prefix contradicts
wideness. -/
theorem not_wide_of {n : ℕ} (lam : Nat.Partition n) (l : List ℕ) (k : ℕ)
    (hl : ∀ x, l.count x ≤ lam.parts.count x) (hpw : l.Pairwise (· ≥ ·))
    (hbad : (l.take k).sum <
      (((List.range (l.foldr max 0)).map (fun j => l.countP (fun p => j < p))).take k).sum)
    (hw : IsWide lam.parts) : False := by
  have hd := hw _ (sub_le lam l hl) k
  rw [conjugate_coe, sortedParts_coe_eq hpw] at hd
  omega

/-- The case `a = 3`. -/
theorem case_a3 (n : ℕ) (lam : Nat.Partition n)
    (ha : lam.parts.count 3 = 2)
    (hrest : ∀ b ≠ 3, lam.parts.count b ≤ 1)
    (hnf : ∀ v, 1 ≤ v → v < 3 → v ∈ lam.parts ∨ v + 3 ∈ lam.parts)
    (h1 : 1 ∈ lam.parts) (hw : IsWide lam.parts) : IsLatin lam.parts := by
  have h2 : 2 ∉ lam.parts := two_not_mem lam ha h1 hw
  have h5 : 5 ∈ lam.parts := by
    rcases hnf 2 (by norm_num) (by norm_num) with h | h
    · exact absurd h h2
    · simpa using h
  have h4 : 4 ∉ lam.parts := four_not_mem lam ha h1 h5 hw
  obtain ⟨hi, lo, hm, hhi, hlo, hhi_gt, hlo_lt, hlo_pos⟩ :=
    decompose_unique_double lam.parts 3 (fun p hp => lam.parts_pos hp) ha hrest
  have hmem : ∀ d, d ∈ hi ∨ d ∈ lo → d ∈ lam.parts := by
    intro d hd
    rw [hm]
    simp only [Multiset.mem_coe, List.mem_append, List.mem_cons]
    tauto
  have hlo1 : ∀ d ∈ lo, d = 1 := by
    intro d hd
    have := hlo_lt d hd
    have := hlo_pos d hd
    have hne : d ≠ 2 := fun h => h2 (h ▸ hmem d (Or.inr hd))
    omega
  have h1lo : 1 ∈ lo := by
    have : 1 ∈ (↑(hi ++ 3 :: 3 :: lo) : Multiset ℕ) := hm ▸ h1
    simp only [Multiset.mem_coe, List.mem_append, List.mem_cons] at this
    rcases this with h | h | h | h
    · have := hhi_gt 1 h; omega
    · omega
    · omega
    · exact h
  have hlo_eq : lo = [1] := by
    match lo, hlo, hlo1, h1lo with
    | [], _, _, h => simp at h
    | [x], _, h, _ => simp [h x (by simp)]
    | x :: y :: t, hp, h, _ =>
      have hx := h x (by simp)
      have hy := h y (by simp)
      have := List.rel_of_pairwise_cons hp (List.mem_cons_self)
      omega
  have hhi5 : ∀ d ∈ hi, 5 ≤ d := by
    intro d hd
    have := hhi_gt d hd
    have hne : d ≠ 4 := fun h => h4 (h ▸ hmem d (Or.inl hd))
    omega
  rw [hm, hlo_eq]
  exact latin_a3 hi hhi hhi5

/-! ### The consecutive chain `1, 4, 4, 5, 6, …, m` (first missing part `m + 1 ≥ 9`)

All parts `≤ m + 1` form the block `[m, m - 1, …, 5, 4, 4, 1]`, filled with cell sums
`entry + column ≤ m + 1` by an explicit period-3 rule `E m L j` (row of length `L`):
rows with `L % 3 = 0` swap columns `0, 3` of the reversed row, `L % 3 = 1` swap columns `1, 4`,
`L % 3 = 2` swap columns `L - 4, L - 1`; the row `6` and the two top rows `m, m - 1` are patched
(depending on `m % 3`). Every deviation changes a cell sum by `±3` inside a residue class or
keeps it in the top band, so columns stay distinct. Parts above `m + 1` are reversed. -/

theorem chainE_six (E : ℕ → ℕ → ℕ → ℕ)
    (hE : ∀ m L j, E m L j =
        if L = 6 then (if j = 0 then 2 else if j = 3 then 6 else if j = 4 then 3 else 6 - j)
        else if m % 3 = 1 ∧ L = m then (if j = 1 then L - 4 else if j = 2 then L - 1
          else if j = 3 then L - 2 else if j = 4 then L - 3 else L - j)
        else if m % 3 = 1 ∧ L + 1 = m then (if j = 0 then L - 3 else if j = 1 then L
          else if j = 2 then L - 1 else if j = 3 then L - 2 else L - j)
        else if m % 3 = 2 ∧ L = m then (if j + 4 = L then 1 else if j + 3 = L then 4
          else if j + 2 = L then 3 else if j + 1 = L then 2 else L - j)
        else if m % 3 = 2 ∧ L + 1 = m then (if j = 0 then L - 1 else if j = 1 then L - 4
          else if j = 2 then L else if j = 3 then L - 3 else if j = 4 then L - 2 else L - j)
        else if m % 3 = 0 ∧ L = m then (if j = 0 then L - 3 else if j = 1 then L
          else if j = 2 then L - 1 else if j = 3 then L - 2 else if j + 4 = L then 3
          else if j + 3 = L then 4 else L - j)
        else if m % 3 = 0 ∧ L + 1 = m then (if j + 4 = L then 1 else if j + 3 = L then 4
          else if j + 2 = L then 2 else if j + 1 = L then 3 else L - j)
        else if L % 3 = 0 then (if j = 0 then L - 3 else if j = 3 then L else L - j)
        else if L % 3 = 1 then (if j = 1 then L - 4 else if j = 4 then L - 1 else L - j)
        else (if j + 4 = L then 1 else if j + 1 = L then 4 else L - j))
    (m L j : ℕ) (hm : 8 ≤ m) (h : L = 6) :
    E m L j = (if j = 0 then 2 else if j = 3 then 6 else if j = 4 then 3 else 6 - j) := by
  rw [hE, if_pos (show L = 6 by omega)]

theorem chainE_t1a (E : ℕ → ℕ → ℕ → ℕ)
    (hE : ∀ m L j, E m L j =
        if L = 6 then (if j = 0 then 2 else if j = 3 then 6 else if j = 4 then 3 else 6 - j)
        else if m % 3 = 1 ∧ L = m then (if j = 1 then L - 4 else if j = 2 then L - 1
          else if j = 3 then L - 2 else if j = 4 then L - 3 else L - j)
        else if m % 3 = 1 ∧ L + 1 = m then (if j = 0 then L - 3 else if j = 1 then L
          else if j = 2 then L - 1 else if j = 3 then L - 2 else L - j)
        else if m % 3 = 2 ∧ L = m then (if j + 4 = L then 1 else if j + 3 = L then 4
          else if j + 2 = L then 3 else if j + 1 = L then 2 else L - j)
        else if m % 3 = 2 ∧ L + 1 = m then (if j = 0 then L - 1 else if j = 1 then L - 4
          else if j = 2 then L else if j = 3 then L - 3 else if j = 4 then L - 2 else L - j)
        else if m % 3 = 0 ∧ L = m then (if j = 0 then L - 3 else if j = 1 then L
          else if j = 2 then L - 1 else if j = 3 then L - 2 else if j + 4 = L then 3
          else if j + 3 = L then 4 else L - j)
        else if m % 3 = 0 ∧ L + 1 = m then (if j + 4 = L then 1 else if j + 3 = L then 4
          else if j + 2 = L then 2 else if j + 1 = L then 3 else L - j)
        else if L % 3 = 0 then (if j = 0 then L - 3 else if j = 3 then L else L - j)
        else if L % 3 = 1 then (if j = 1 then L - 4 else if j = 4 then L - 1 else L - j)
        else (if j + 4 = L then 1 else if j + 1 = L then 4 else L - j))
    (m L j : ℕ) (hm : 8 ≤ m) (h : m % 3 = 1 ∧ L = m) :
    E m L j = (if j = 1 then L - 4 else if j = 2 then L - 1 else if j = 3 then L - 2 else if j = 4 then L - 3 else L - j) := by
  rw [hE, if_neg (show ¬(L = 6) by omega), if_pos (show m % 3 = 1 ∧ L = m by omega)]

theorem chainE_t1b (E : ℕ → ℕ → ℕ → ℕ)
    (hE : ∀ m L j, E m L j =
        if L = 6 then (if j = 0 then 2 else if j = 3 then 6 else if j = 4 then 3 else 6 - j)
        else if m % 3 = 1 ∧ L = m then (if j = 1 then L - 4 else if j = 2 then L - 1
          else if j = 3 then L - 2 else if j = 4 then L - 3 else L - j)
        else if m % 3 = 1 ∧ L + 1 = m then (if j = 0 then L - 3 else if j = 1 then L
          else if j = 2 then L - 1 else if j = 3 then L - 2 else L - j)
        else if m % 3 = 2 ∧ L = m then (if j + 4 = L then 1 else if j + 3 = L then 4
          else if j + 2 = L then 3 else if j + 1 = L then 2 else L - j)
        else if m % 3 = 2 ∧ L + 1 = m then (if j = 0 then L - 1 else if j = 1 then L - 4
          else if j = 2 then L else if j = 3 then L - 3 else if j = 4 then L - 2 else L - j)
        else if m % 3 = 0 ∧ L = m then (if j = 0 then L - 3 else if j = 1 then L
          else if j = 2 then L - 1 else if j = 3 then L - 2 else if j + 4 = L then 3
          else if j + 3 = L then 4 else L - j)
        else if m % 3 = 0 ∧ L + 1 = m then (if j + 4 = L then 1 else if j + 3 = L then 4
          else if j + 2 = L then 2 else if j + 1 = L then 3 else L - j)
        else if L % 3 = 0 then (if j = 0 then L - 3 else if j = 3 then L else L - j)
        else if L % 3 = 1 then (if j = 1 then L - 4 else if j = 4 then L - 1 else L - j)
        else (if j + 4 = L then 1 else if j + 1 = L then 4 else L - j))
    (m L j : ℕ) (hm : 8 ≤ m) (h : m % 3 = 1 ∧ L + 1 = m) :
    E m L j = (if j = 0 then L - 3 else if j = 1 then L else if j = 2 then L - 1 else if j = 3 then L - 2 else L - j) := by
  rw [hE, if_neg (show ¬(L = 6) by omega), if_neg (show ¬(m % 3 = 1 ∧ L = m) by omega), if_pos (show m % 3 = 1 ∧ L + 1 = m by omega)]

theorem chainE_t2a (E : ℕ → ℕ → ℕ → ℕ)
    (hE : ∀ m L j, E m L j =
        if L = 6 then (if j = 0 then 2 else if j = 3 then 6 else if j = 4 then 3 else 6 - j)
        else if m % 3 = 1 ∧ L = m then (if j = 1 then L - 4 else if j = 2 then L - 1
          else if j = 3 then L - 2 else if j = 4 then L - 3 else L - j)
        else if m % 3 = 1 ∧ L + 1 = m then (if j = 0 then L - 3 else if j = 1 then L
          else if j = 2 then L - 1 else if j = 3 then L - 2 else L - j)
        else if m % 3 = 2 ∧ L = m then (if j + 4 = L then 1 else if j + 3 = L then 4
          else if j + 2 = L then 3 else if j + 1 = L then 2 else L - j)
        else if m % 3 = 2 ∧ L + 1 = m then (if j = 0 then L - 1 else if j = 1 then L - 4
          else if j = 2 then L else if j = 3 then L - 3 else if j = 4 then L - 2 else L - j)
        else if m % 3 = 0 ∧ L = m then (if j = 0 then L - 3 else if j = 1 then L
          else if j = 2 then L - 1 else if j = 3 then L - 2 else if j + 4 = L then 3
          else if j + 3 = L then 4 else L - j)
        else if m % 3 = 0 ∧ L + 1 = m then (if j + 4 = L then 1 else if j + 3 = L then 4
          else if j + 2 = L then 2 else if j + 1 = L then 3 else L - j)
        else if L % 3 = 0 then (if j = 0 then L - 3 else if j = 3 then L else L - j)
        else if L % 3 = 1 then (if j = 1 then L - 4 else if j = 4 then L - 1 else L - j)
        else (if j + 4 = L then 1 else if j + 1 = L then 4 else L - j))
    (m L j : ℕ) (hm : 8 ≤ m) (h : m % 3 = 2 ∧ L = m) :
    E m L j = (if j + 4 = L then 1 else if j + 3 = L then 4 else if j + 2 = L then 3 else if j + 1 = L then 2 else L - j) := by
  rw [hE, if_neg (show ¬(L = 6) by omega), if_neg (show ¬(m % 3 = 1 ∧ L = m) by omega), if_neg (show ¬(m % 3 = 1 ∧ L + 1 = m) by omega), if_pos (show m % 3 = 2 ∧ L = m by omega)]

theorem chainE_t2b (E : ℕ → ℕ → ℕ → ℕ)
    (hE : ∀ m L j, E m L j =
        if L = 6 then (if j = 0 then 2 else if j = 3 then 6 else if j = 4 then 3 else 6 - j)
        else if m % 3 = 1 ∧ L = m then (if j = 1 then L - 4 else if j = 2 then L - 1
          else if j = 3 then L - 2 else if j = 4 then L - 3 else L - j)
        else if m % 3 = 1 ∧ L + 1 = m then (if j = 0 then L - 3 else if j = 1 then L
          else if j = 2 then L - 1 else if j = 3 then L - 2 else L - j)
        else if m % 3 = 2 ∧ L = m then (if j + 4 = L then 1 else if j + 3 = L then 4
          else if j + 2 = L then 3 else if j + 1 = L then 2 else L - j)
        else if m % 3 = 2 ∧ L + 1 = m then (if j = 0 then L - 1 else if j = 1 then L - 4
          else if j = 2 then L else if j = 3 then L - 3 else if j = 4 then L - 2 else L - j)
        else if m % 3 = 0 ∧ L = m then (if j = 0 then L - 3 else if j = 1 then L
          else if j = 2 then L - 1 else if j = 3 then L - 2 else if j + 4 = L then 3
          else if j + 3 = L then 4 else L - j)
        else if m % 3 = 0 ∧ L + 1 = m then (if j + 4 = L then 1 else if j + 3 = L then 4
          else if j + 2 = L then 2 else if j + 1 = L then 3 else L - j)
        else if L % 3 = 0 then (if j = 0 then L - 3 else if j = 3 then L else L - j)
        else if L % 3 = 1 then (if j = 1 then L - 4 else if j = 4 then L - 1 else L - j)
        else (if j + 4 = L then 1 else if j + 1 = L then 4 else L - j))
    (m L j : ℕ) (hm : 8 ≤ m) (h : m % 3 = 2 ∧ L + 1 = m) :
    E m L j = (if j = 0 then L - 1 else if j = 1 then L - 4 else if j = 2 then L else if j = 3 then L - 3 else if j = 4 then L - 2 else L - j) := by
  rw [hE, if_neg (show ¬(L = 6) by omega), if_neg (show ¬(m % 3 = 1 ∧ L = m) by omega), if_neg (show ¬(m % 3 = 1 ∧ L + 1 = m) by omega), if_neg (show ¬(m % 3 = 2 ∧ L = m) by omega), if_pos (show m % 3 = 2 ∧ L + 1 = m by omega)]

theorem chainE_t0a (E : ℕ → ℕ → ℕ → ℕ)
    (hE : ∀ m L j, E m L j =
        if L = 6 then (if j = 0 then 2 else if j = 3 then 6 else if j = 4 then 3 else 6 - j)
        else if m % 3 = 1 ∧ L = m then (if j = 1 then L - 4 else if j = 2 then L - 1
          else if j = 3 then L - 2 else if j = 4 then L - 3 else L - j)
        else if m % 3 = 1 ∧ L + 1 = m then (if j = 0 then L - 3 else if j = 1 then L
          else if j = 2 then L - 1 else if j = 3 then L - 2 else L - j)
        else if m % 3 = 2 ∧ L = m then (if j + 4 = L then 1 else if j + 3 = L then 4
          else if j + 2 = L then 3 else if j + 1 = L then 2 else L - j)
        else if m % 3 = 2 ∧ L + 1 = m then (if j = 0 then L - 1 else if j = 1 then L - 4
          else if j = 2 then L else if j = 3 then L - 3 else if j = 4 then L - 2 else L - j)
        else if m % 3 = 0 ∧ L = m then (if j = 0 then L - 3 else if j = 1 then L
          else if j = 2 then L - 1 else if j = 3 then L - 2 else if j + 4 = L then 3
          else if j + 3 = L then 4 else L - j)
        else if m % 3 = 0 ∧ L + 1 = m then (if j + 4 = L then 1 else if j + 3 = L then 4
          else if j + 2 = L then 2 else if j + 1 = L then 3 else L - j)
        else if L % 3 = 0 then (if j = 0 then L - 3 else if j = 3 then L else L - j)
        else if L % 3 = 1 then (if j = 1 then L - 4 else if j = 4 then L - 1 else L - j)
        else (if j + 4 = L then 1 else if j + 1 = L then 4 else L - j))
    (m L j : ℕ) (hm : 8 ≤ m) (h : m % 3 = 0 ∧ L = m) :
    E m L j = (if j = 0 then L - 3 else if j = 1 then L else if j = 2 then L - 1 else if j = 3 then L - 2 else if j + 4 = L then 3 else if j + 3 = L then 4 else L - j) := by
  rw [hE, if_neg (show ¬(L = 6) by omega), if_neg (show ¬(m % 3 = 1 ∧ L = m) by omega), if_neg (show ¬(m % 3 = 1 ∧ L + 1 = m) by omega), if_neg (show ¬(m % 3 = 2 ∧ L = m) by omega), if_neg (show ¬(m % 3 = 2 ∧ L + 1 = m) by omega), if_pos (show m % 3 = 0 ∧ L = m by omega)]

theorem chainE_t0b (E : ℕ → ℕ → ℕ → ℕ)
    (hE : ∀ m L j, E m L j =
        if L = 6 then (if j = 0 then 2 else if j = 3 then 6 else if j = 4 then 3 else 6 - j)
        else if m % 3 = 1 ∧ L = m then (if j = 1 then L - 4 else if j = 2 then L - 1
          else if j = 3 then L - 2 else if j = 4 then L - 3 else L - j)
        else if m % 3 = 1 ∧ L + 1 = m then (if j = 0 then L - 3 else if j = 1 then L
          else if j = 2 then L - 1 else if j = 3 then L - 2 else L - j)
        else if m % 3 = 2 ∧ L = m then (if j + 4 = L then 1 else if j + 3 = L then 4
          else if j + 2 = L then 3 else if j + 1 = L then 2 else L - j)
        else if m % 3 = 2 ∧ L + 1 = m then (if j = 0 then L - 1 else if j = 1 then L - 4
          else if j = 2 then L else if j = 3 then L - 3 else if j = 4 then L - 2 else L - j)
        else if m % 3 = 0 ∧ L = m then (if j = 0 then L - 3 else if j = 1 then L
          else if j = 2 then L - 1 else if j = 3 then L - 2 else if j + 4 = L then 3
          else if j + 3 = L then 4 else L - j)
        else if m % 3 = 0 ∧ L + 1 = m then (if j + 4 = L then 1 else if j + 3 = L then 4
          else if j + 2 = L then 2 else if j + 1 = L then 3 else L - j)
        else if L % 3 = 0 then (if j = 0 then L - 3 else if j = 3 then L else L - j)
        else if L % 3 = 1 then (if j = 1 then L - 4 else if j = 4 then L - 1 else L - j)
        else (if j + 4 = L then 1 else if j + 1 = L then 4 else L - j))
    (m L j : ℕ) (hm : 8 ≤ m) (h : m % 3 = 0 ∧ L + 1 = m) :
    E m L j = (if j + 4 = L then 1 else if j + 3 = L then 4 else if j + 2 = L then 2 else if j + 1 = L then 3 else L - j) := by
  rw [hE, if_neg (show ¬(L = 6) by omega), if_neg (show ¬(m % 3 = 1 ∧ L = m) by omega), if_neg (show ¬(m % 3 = 1 ∧ L + 1 = m) by omega), if_neg (show ¬(m % 3 = 2 ∧ L = m) by omega), if_neg (show ¬(m % 3 = 2 ∧ L + 1 = m) by omega), if_neg (show ¬(m % 3 = 0 ∧ L = m) by omega), if_pos (show m % 3 = 0 ∧ L + 1 = m by omega)]

theorem chainE_m0 (E : ℕ → ℕ → ℕ → ℕ)
    (hE : ∀ m L j, E m L j =
        if L = 6 then (if j = 0 then 2 else if j = 3 then 6 else if j = 4 then 3 else 6 - j)
        else if m % 3 = 1 ∧ L = m then (if j = 1 then L - 4 else if j = 2 then L - 1
          else if j = 3 then L - 2 else if j = 4 then L - 3 else L - j)
        else if m % 3 = 1 ∧ L + 1 = m then (if j = 0 then L - 3 else if j = 1 then L
          else if j = 2 then L - 1 else if j = 3 then L - 2 else L - j)
        else if m % 3 = 2 ∧ L = m then (if j + 4 = L then 1 else if j + 3 = L then 4
          else if j + 2 = L then 3 else if j + 1 = L then 2 else L - j)
        else if m % 3 = 2 ∧ L + 1 = m then (if j = 0 then L - 1 else if j = 1 then L - 4
          else if j = 2 then L else if j = 3 then L - 3 else if j = 4 then L - 2 else L - j)
        else if m % 3 = 0 ∧ L = m then (if j = 0 then L - 3 else if j = 1 then L
          else if j = 2 then L - 1 else if j = 3 then L - 2 else if j + 4 = L then 3
          else if j + 3 = L then 4 else L - j)
        else if m % 3 = 0 ∧ L + 1 = m then (if j + 4 = L then 1 else if j + 3 = L then 4
          else if j + 2 = L then 2 else if j + 1 = L then 3 else L - j)
        else if L % 3 = 0 then (if j = 0 then L - 3 else if j = 3 then L else L - j)
        else if L % 3 = 1 then (if j = 1 then L - 4 else if j = 4 then L - 1 else L - j)
        else (if j + 4 = L then 1 else if j + 1 = L then 4 else L - j))
    (m L j : ℕ) (hm : 8 ≤ m) (h : L ≠ 6 ∧ L ≠ m ∧ L + 1 ≠ m ∧ L % 3 = 0) :
    E m L j = (if j = 0 then L - 3 else if j = 3 then L else L - j) := by
  rw [hE, if_neg (show ¬(L = 6) by omega), if_neg (show ¬(m % 3 = 1 ∧ L = m) by omega), if_neg (show ¬(m % 3 = 1 ∧ L + 1 = m) by omega), if_neg (show ¬(m % 3 = 2 ∧ L = m) by omega), if_neg (show ¬(m % 3 = 2 ∧ L + 1 = m) by omega), if_neg (show ¬(m % 3 = 0 ∧ L = m) by omega), if_neg (show ¬(m % 3 = 0 ∧ L + 1 = m) by omega), if_pos (show L % 3 = 0 by omega)]

theorem chainE_m1 (E : ℕ → ℕ → ℕ → ℕ)
    (hE : ∀ m L j, E m L j =
        if L = 6 then (if j = 0 then 2 else if j = 3 then 6 else if j = 4 then 3 else 6 - j)
        else if m % 3 = 1 ∧ L = m then (if j = 1 then L - 4 else if j = 2 then L - 1
          else if j = 3 then L - 2 else if j = 4 then L - 3 else L - j)
        else if m % 3 = 1 ∧ L + 1 = m then (if j = 0 then L - 3 else if j = 1 then L
          else if j = 2 then L - 1 else if j = 3 then L - 2 else L - j)
        else if m % 3 = 2 ∧ L = m then (if j + 4 = L then 1 else if j + 3 = L then 4
          else if j + 2 = L then 3 else if j + 1 = L then 2 else L - j)
        else if m % 3 = 2 ∧ L + 1 = m then (if j = 0 then L - 1 else if j = 1 then L - 4
          else if j = 2 then L else if j = 3 then L - 3 else if j = 4 then L - 2 else L - j)
        else if m % 3 = 0 ∧ L = m then (if j = 0 then L - 3 else if j = 1 then L
          else if j = 2 then L - 1 else if j = 3 then L - 2 else if j + 4 = L then 3
          else if j + 3 = L then 4 else L - j)
        else if m % 3 = 0 ∧ L + 1 = m then (if j + 4 = L then 1 else if j + 3 = L then 4
          else if j + 2 = L then 2 else if j + 1 = L then 3 else L - j)
        else if L % 3 = 0 then (if j = 0 then L - 3 else if j = 3 then L else L - j)
        else if L % 3 = 1 then (if j = 1 then L - 4 else if j = 4 then L - 1 else L - j)
        else (if j + 4 = L then 1 else if j + 1 = L then 4 else L - j))
    (m L j : ℕ) (hm : 8 ≤ m) (h : L ≠ 6 ∧ L ≠ m ∧ L + 1 ≠ m ∧ L % 3 = 1) :
    E m L j = (if j = 1 then L - 4 else if j = 4 then L - 1 else L - j) := by
  rw [hE, if_neg (show ¬(L = 6) by omega), if_neg (show ¬(m % 3 = 1 ∧ L = m) by omega), if_neg (show ¬(m % 3 = 1 ∧ L + 1 = m) by omega), if_neg (show ¬(m % 3 = 2 ∧ L = m) by omega), if_neg (show ¬(m % 3 = 2 ∧ L + 1 = m) by omega), if_neg (show ¬(m % 3 = 0 ∧ L = m) by omega), if_neg (show ¬(m % 3 = 0 ∧ L + 1 = m) by omega), if_neg (show ¬(L % 3 = 0) by omega), if_pos (show L % 3 = 1 by omega)]

theorem chainE_m2 (E : ℕ → ℕ → ℕ → ℕ)
    (hE : ∀ m L j, E m L j =
        if L = 6 then (if j = 0 then 2 else if j = 3 then 6 else if j = 4 then 3 else 6 - j)
        else if m % 3 = 1 ∧ L = m then (if j = 1 then L - 4 else if j = 2 then L - 1
          else if j = 3 then L - 2 else if j = 4 then L - 3 else L - j)
        else if m % 3 = 1 ∧ L + 1 = m then (if j = 0 then L - 3 else if j = 1 then L
          else if j = 2 then L - 1 else if j = 3 then L - 2 else L - j)
        else if m % 3 = 2 ∧ L = m then (if j + 4 = L then 1 else if j + 3 = L then 4
          else if j + 2 = L then 3 else if j + 1 = L then 2 else L - j)
        else if m % 3 = 2 ∧ L + 1 = m then (if j = 0 then L - 1 else if j = 1 then L - 4
          else if j = 2 then L else if j = 3 then L - 3 else if j = 4 then L - 2 else L - j)
        else if m % 3 = 0 ∧ L = m then (if j = 0 then L - 3 else if j = 1 then L
          else if j = 2 then L - 1 else if j = 3 then L - 2 else if j + 4 = L then 3
          else if j + 3 = L then 4 else L - j)
        else if m % 3 = 0 ∧ L + 1 = m then (if j + 4 = L then 1 else if j + 3 = L then 4
          else if j + 2 = L then 2 else if j + 1 = L then 3 else L - j)
        else if L % 3 = 0 then (if j = 0 then L - 3 else if j = 3 then L else L - j)
        else if L % 3 = 1 then (if j = 1 then L - 4 else if j = 4 then L - 1 else L - j)
        else (if j + 4 = L then 1 else if j + 1 = L then 4 else L - j))
    (m L j : ℕ) (hm : 8 ≤ m) (h : L ≠ 6 ∧ L ≠ m ∧ L + 1 ≠ m ∧ L % 3 = 2) :
    E m L j = (if j + 4 = L then 1 else if j + 1 = L then 4 else L - j) := by
  rw [hE, if_neg (show ¬(L = 6) by omega), if_neg (show ¬(m % 3 = 1 ∧ L = m) by omega), if_neg (show ¬(m % 3 = 1 ∧ L + 1 = m) by omega), if_neg (show ¬(m % 3 = 2 ∧ L = m) by omega), if_neg (show ¬(m % 3 = 2 ∧ L + 1 = m) by omega), if_neg (show ¬(m % 3 = 0 ∧ L = m) by omega), if_neg (show ¬(m % 3 = 0 ∧ L + 1 = m) by omega), if_neg (show ¬(L % 3 = 0) by omega), if_neg (show ¬(L % 3 = 1) by omega)]

theorem chain_shape (m L : ℕ) :
    (L = 6) ∨ (m % 3 = 1 ∧ L = m) ∨ (m % 3 = 1 ∧ L + 1 = m) ∨ (m % 3 = 2 ∧ L = m) ∨ (m % 3 = 2 ∧ L + 1 = m) ∨ (m % 3 = 0 ∧ L = m) ∨ (m % 3 = 0 ∧ L + 1 = m) ∨ (L ≠ 6 ∧ L ≠ m ∧ L + 1 ≠ m ∧ L % 3 = 0) ∨ (L ≠ 6 ∧ L ≠ m ∧ L + 1 ≠ m ∧ L % 3 = 1) ∨ (L ≠ 6 ∧ L ≠ m ∧ L + 1 ≠ m ∧ L % 3 = 2) := by
  omega

set_option maxHeartbeats 4000000 in
theorem chainP1 (E : ℕ → ℕ → ℕ → ℕ)
    (hE : ∀ m L j, E m L j =
        if L = 6 then (if j = 0 then 2 else if j = 3 then 6 else if j = 4 then 3 else 6 - j)
        else if m % 3 = 1 ∧ L = m then (if j = 1 then L - 4 else if j = 2 then L - 1
          else if j = 3 then L - 2 else if j = 4 then L - 3 else L - j)
        else if m % 3 = 1 ∧ L + 1 = m then (if j = 0 then L - 3 else if j = 1 then L
          else if j = 2 then L - 1 else if j = 3 then L - 2 else L - j)
        else if m % 3 = 2 ∧ L = m then (if j + 4 = L then 1 else if j + 3 = L then 4
          else if j + 2 = L then 3 else if j + 1 = L then 2 else L - j)
        else if m % 3 = 2 ∧ L + 1 = m then (if j = 0 then L - 1 else if j = 1 then L - 4
          else if j = 2 then L else if j = 3 then L - 3 else if j = 4 then L - 2 else L - j)
        else if m % 3 = 0 ∧ L = m then (if j = 0 then L - 3 else if j = 1 then L
          else if j = 2 then L - 1 else if j = 3 then L - 2 else if j + 4 = L then 3
          else if j + 3 = L then 4 else L - j)
        else if m % 3 = 0 ∧ L + 1 = m then (if j + 4 = L then 1 else if j + 3 = L then 4
          else if j + 2 = L then 2 else if j + 1 = L then 3 else L - j)
        else if L % 3 = 0 then (if j = 0 then L - 3 else if j = 3 then L else L - j)
        else if L % 3 = 1 then (if j = 1 then L - 4 else if j = 4 then L - 1 else L - j)
        else (if j + 4 = L then 1 else if j + 1 = L then 4 else L - j))
    (m L j : ℕ) (hm : 8 ≤ m) (hL : 5 ≤ L) (hLm : L ≤ m) (hj : j < L) :
    1 ≤ E m L j ∧ E m L j ≤ L ∧ E m L j + j ≤ m + 1 := by
  rcases chain_shape m L with h|h|h|h|h|h|h|h|h|h
  all_goals
    first
      | rw [chainE_six E hE m L j hm h]
      | rw [chainE_t1a E hE m L j hm h]
      | rw [chainE_t1b E hE m L j hm h]
      | rw [chainE_t2a E hE m L j hm h]
      | rw [chainE_t2b E hE m L j hm h]
      | rw [chainE_t0a E hE m L j hm h]
      | rw [chainE_t0b E hE m L j hm h]
      | rw [chainE_m0 E hE m L j hm h]
      | rw [chainE_m1 E hE m L j hm h]
      | rw [chainE_m2 E hE m L j hm h]
    split_ifs <;> omega

set_option maxHeartbeats 4000000 in
theorem chainP2 (E : ℕ → ℕ → ℕ → ℕ)
    (hE : ∀ m L j, E m L j =
        if L = 6 then (if j = 0 then 2 else if j = 3 then 6 else if j = 4 then 3 else 6 - j)
        else if m % 3 = 1 ∧ L = m then (if j = 1 then L - 4 else if j = 2 then L - 1
          else if j = 3 then L - 2 else if j = 4 then L - 3 else L - j)
        else if m % 3 = 1 ∧ L + 1 = m then (if j = 0 then L - 3 else if j = 1 then L
          else if j = 2 then L - 1 else if j = 3 then L - 2 else L - j)
        else if m % 3 = 2 ∧ L = m then (if j + 4 = L then 1 else if j + 3 = L then 4
          else if j + 2 = L then 3 else if j + 1 = L then 2 else L - j)
        else if m % 3 = 2 ∧ L + 1 = m then (if j = 0 then L - 1 else if j = 1 then L - 4
          else if j = 2 then L else if j = 3 then L - 3 else if j = 4 then L - 2 else L - j)
        else if m % 3 = 0 ∧ L = m then (if j = 0 then L - 3 else if j = 1 then L
          else if j = 2 then L - 1 else if j = 3 then L - 2 else if j + 4 = L then 3
          else if j + 3 = L then 4 else L - j)
        else if m % 3 = 0 ∧ L + 1 = m then (if j + 4 = L then 1 else if j + 3 = L then 4
          else if j + 2 = L then 2 else if j + 1 = L then 3 else L - j)
        else if L % 3 = 0 then (if j = 0 then L - 3 else if j = 3 then L else L - j)
        else if L % 3 = 1 then (if j = 1 then L - 4 else if j = 4 then L - 1 else L - j)
        else (if j + 4 = L then 1 else if j + 1 = L then 4 else L - j))
    (m L j j' : ℕ) (hm : 8 ≤ m) (hL : 5 ≤ L) (hLm : L ≤ m) (hj : j < L) (hj' : j' < L)
    (h0 : E m L j = E m L j') : j = j' := by
  revert h0
  rcases chain_shape m L with h|h|h|h|h|h|h|h|h|h
  all_goals
    first
      | rw [chainE_six E hE m L j hm h]
      | rw [chainE_t1a E hE m L j hm h]
      | rw [chainE_t1b E hE m L j hm h]
      | rw [chainE_t2a E hE m L j hm h]
      | rw [chainE_t2b E hE m L j hm h]
      | rw [chainE_t0a E hE m L j hm h]
      | rw [chainE_t0b E hE m L j hm h]
      | rw [chainE_m0 E hE m L j hm h]
      | rw [chainE_m1 E hE m L j hm h]
      | rw [chainE_m2 E hE m L j hm h]
    first
      | rw [chainE_six E hE m L j' hm h]
      | rw [chainE_t1a E hE m L j' hm h]
      | rw [chainE_t1b E hE m L j' hm h]
      | rw [chainE_t2a E hE m L j' hm h]
      | rw [chainE_t2b E hE m L j' hm h]
      | rw [chainE_t0a E hE m L j' hm h]
      | rw [chainE_t0b E hE m L j' hm h]
      | rw [chainE_m0 E hE m L j' hm h]
      | rw [chainE_m1 E hE m L j' hm h]
      | rw [chainE_m2 E hE m L j' hm h]
    split_ifs <;> omega

set_option maxHeartbeats 4000000 in
theorem chainP3 (E : ℕ → ℕ → ℕ → ℕ)
    (hE : ∀ m L j, E m L j =
        if L = 6 then (if j = 0 then 2 else if j = 3 then 6 else if j = 4 then 3 else 6 - j)
        else if m % 3 = 1 ∧ L = m then (if j = 1 then L - 4 else if j = 2 then L - 1
          else if j = 3 then L - 2 else if j = 4 then L - 3 else L - j)
        else if m % 3 = 1 ∧ L + 1 = m then (if j = 0 then L - 3 else if j = 1 then L
          else if j = 2 then L - 1 else if j = 3 then L - 2 else L - j)
        else if m % 3 = 2 ∧ L = m then (if j + 4 = L then 1 else if j + 3 = L then 4
          else if j + 2 = L then 3 else if j + 1 = L then 2 else L - j)
        else if m % 3 = 2 ∧ L + 1 = m then (if j = 0 then L - 1 else if j = 1 then L - 4
          else if j = 2 then L else if j = 3 then L - 3 else if j = 4 then L - 2 else L - j)
        else if m % 3 = 0 ∧ L = m then (if j = 0 then L - 3 else if j = 1 then L
          else if j = 2 then L - 1 else if j = 3 then L - 2 else if j + 4 = L then 3
          else if j + 3 = L then 4 else L - j)
        else if m % 3 = 0 ∧ L + 1 = m then (if j + 4 = L then 1 else if j + 3 = L then 4
          else if j + 2 = L then 2 else if j + 1 = L then 3 else L - j)
        else if L % 3 = 0 then (if j = 0 then L - 3 else if j = 3 then L else L - j)
        else if L % 3 = 1 then (if j = 1 then L - 4 else if j = 4 then L - 1 else L - j)
        else (if j + 4 = L then 1 else if j + 1 = L then 4 else L - j))
    (m L L' j : ℕ) (hm : 8 ≤ m) (hL : 5 ≤ L') (hLL : L' < L) (hLm : L ≤ m) (hj : j < L') :
    E m L j ≠ E m L' j := by
  rcases chain_shape m L with h|h|h|h|h|h|h|h|h|h
  all_goals rcases chain_shape m L' with h'|h'|h'|h'|h'|h'|h'|h'|h'|h'
  all_goals
    first
    | omega
    | (first
        | rw [chainE_six E hE m L j hm h]
        | rw [chainE_t1a E hE m L j hm h]
        | rw [chainE_t1b E hE m L j hm h]
        | rw [chainE_t2a E hE m L j hm h]
        | rw [chainE_t2b E hE m L j hm h]
        | rw [chainE_t0a E hE m L j hm h]
        | rw [chainE_t0b E hE m L j hm h]
        | rw [chainE_m0 E hE m L j hm h]
        | rw [chainE_m1 E hE m L j hm h]
        | rw [chainE_m2 E hE m L j hm h]
       first
        | rw [chainE_six E hE m L' j hm h']
        | rw [chainE_t1a E hE m L' j hm h']
        | rw [chainE_t1b E hE m L' j hm h']
        | rw [chainE_t2a E hE m L' j hm h']
        | rw [chainE_t2b E hE m L' j hm h']
        | rw [chainE_t0a E hE m L' j hm h']
        | rw [chainE_t0b E hE m L' j hm h']
        | rw [chainE_m0 E hE m L' j hm h']
        | rw [chainE_m1 E hE m L' j hm h']
        | rw [chainE_m2 E hE m L' j hm h']
       split_ifs <;> omega)

set_option maxHeartbeats 4000000 in
theorem chainP4 (E : ℕ → ℕ → ℕ → ℕ)
    (hE : ∀ m L j, E m L j =
        if L = 6 then (if j = 0 then 2 else if j = 3 then 6 else if j = 4 then 3 else 6 - j)
        else if m % 3 = 1 ∧ L = m then (if j = 1 then L - 4 else if j = 2 then L - 1
          else if j = 3 then L - 2 else if j = 4 then L - 3 else L - j)
        else if m % 3 = 1 ∧ L + 1 = m then (if j = 0 then L - 3 else if j = 1 then L
          else if j = 2 then L - 1 else if j = 3 then L - 2 else L - j)
        else if m % 3 = 2 ∧ L = m then (if j + 4 = L then 1 else if j + 3 = L then 4
          else if j + 2 = L then 3 else if j + 1 = L then 2 else L - j)
        else if m % 3 = 2 ∧ L + 1 = m then (if j = 0 then L - 1 else if j = 1 then L - 4
          else if j = 2 then L else if j = 3 then L - 3 else if j = 4 then L - 2 else L - j)
        else if m % 3 = 0 ∧ L = m then (if j = 0 then L - 3 else if j = 1 then L
          else if j = 2 then L - 1 else if j = 3 then L - 2 else if j + 4 = L then 3
          else if j + 3 = L then 4 else L - j)
        else if m % 3 = 0 ∧ L + 1 = m then (if j + 4 = L then 1 else if j + 3 = L then 4
          else if j + 2 = L then 2 else if j + 1 = L then 3 else L - j)
        else if L % 3 = 0 then (if j = 0 then L - 3 else if j = 3 then L else L - j)
        else if L % 3 = 1 then (if j = 1 then L - 4 else if j = 4 then L - 1 else L - j)
        else (if j + 4 = L then 1 else if j + 1 = L then 4 else L - j))
    (m L j : ℕ) (hm : 8 ≤ m) (hL : 5 ≤ L) (hLm : L ≤ m) (hj : j < 4) :
    E m L j ≠ (if j = 0 then 3 else if j = 1 then 4 else if j = 2 then 2 else 1) ∧
      E m L j ≠ (if j = 0 then 4 else if j = 1 then 2 else if j = 2 then 1 else 3) ∧
      (j = 0 → E m L j ≠ 1) := by
  rcases chain_shape m L with h|h|h|h|h|h|h|h|h|h
  all_goals
    first
      | rw [chainE_six E hE m L j hm h]
      | rw [chainE_t1a E hE m L j hm h]
      | rw [chainE_t1b E hE m L j hm h]
      | rw [chainE_t2a E hE m L j hm h]
      | rw [chainE_t2b E hE m L j hm h]
      | rw [chainE_t0a E hE m L j hm h]
      | rw [chainE_t0b E hE m L j hm h]
      | rw [chainE_m0 E hE m L j hm h]
      | rw [chainE_m1 E hE m L j hm h]
      | rw [chainE_m2 E hE m L j hm h]
    split_ifs <;> omega

/-- The consecutive chain: `1, 4, 4` and `5, 6, 7, 8` are parts, `2, 3` are not. -/
theorem chain_case {n : ℕ} (lam : Nat.Partition n) (ha : lam.parts.count 4 = 2)
    (hrest : ∀ b ≠ 4, lam.parts.count b ≤ 1) (m1 : 1 ∈ lam.parts) (n2 : 2 ∉ lam.parts)
    (n3 : 3 ∉ lam.parts) (m5 : 5 ∈ lam.parts) (m6 : 6 ∈ lam.parts) (m7 : 7 ∈ lam.parts)
    (m8 : 8 ∈ lam.parts) : IsLatin lam.parts := by
  classical
  obtain ⟨E, hE⟩ : ∃ E : ℕ → ℕ → ℕ → ℕ, ∀ m L j, E m L j =
        if L = 6 then (if j = 0 then 2 else if j = 3 then 6 else if j = 4 then 3 else 6 - j)
        else if m % 3 = 1 ∧ L = m then (if j = 1 then L - 4 else if j = 2 then L - 1
          else if j = 3 then L - 2 else if j = 4 then L - 3 else L - j)
        else if m % 3 = 1 ∧ L + 1 = m then (if j = 0 then L - 3 else if j = 1 then L
          else if j = 2 then L - 1 else if j = 3 then L - 2 else L - j)
        else if m % 3 = 2 ∧ L = m then (if j + 4 = L then 1 else if j + 3 = L then 4
          else if j + 2 = L then 3 else if j + 1 = L then 2 else L - j)
        else if m % 3 = 2 ∧ L + 1 = m then (if j = 0 then L - 1 else if j = 1 then L - 4
          else if j = 2 then L else if j = 3 then L - 3 else if j = 4 then L - 2 else L - j)
        else if m % 3 = 0 ∧ L = m then (if j = 0 then L - 3 else if j = 1 then L
          else if j = 2 then L - 1 else if j = 3 then L - 2 else if j + 4 = L then 3
          else if j + 3 = L then 4 else L - j)
        else if m % 3 = 0 ∧ L + 1 = m then (if j + 4 = L then 1 else if j + 3 = L then 4
          else if j + 2 = L then 2 else if j + 1 = L then 3 else L - j)
        else if L % 3 = 0 then (if j = 0 then L - 3 else if j = 3 then L else L - j)
        else if L % 3 = 1 then (if j = 1 then L - 4 else if j = 4 then L - 1 else L - j)
        else (if j + 4 = L then 1 else if j + 1 = L then 4 else L - j) := ⟨_, fun _ _ _ => rfl⟩
  have hex : ∃ g, 9 ≤ g ∧ g ∉ lam.parts :=
    ⟨n + 9, by omega, fun h => by have := Nat.Partition.le_of_mem_parts h; omega⟩
  have hg9 : 9 ≤ Nat.find hex := (Nat.find_spec hex).1
  have hgn : Nat.find hex ∉ lam.parts := (Nat.find_spec hex).2
  have hmem : ∀ d, 5 ≤ d → d < Nat.find hex → d ∈ lam.parts := by
    intro d h5 hd
    by_contra hc
    by_cases h9 : 9 ≤ d
    · exact Nat.find_min hex hd ⟨h9, hc⟩
    · interval_cases d <;> contradiction
  obtain ⟨m, hgm⟩ : ∃ m, Nat.find hex = m + 1 := ⟨Nat.find hex - 1, by omega⟩
  rw [hgm] at hg9 hgn hmem
  have hm8 : 8 ≤ m := by omega
  have hlen : ((List.range (m - 4)).map (fun k => m - k)).length = m - 4 := by simp
  have hnd : ((List.range (m - 4)).map (fun k => m - k)).Nodup := by
    apply List.Nodup.map_on _ List.nodup_range
    intro x hx y hy hxy
    rw [List.mem_range] at hx hy
    omega
  have hrc : ∀ d, ((List.range (m - 4)).map (fun k => m - k)).count d =
      if 5 ≤ d ∧ d ≤ m then 1 else 0 := by
    intro d
    rw [hnd.count]
    by_cases h : 5 ≤ d ∧ d ≤ m
    · rw [if_pos h, if_pos]
      exact List.mem_map.mpr ⟨m - d, List.mem_range.mpr (by omega), by omega⟩
    · rw [if_neg h, if_neg]
      intro hd
      obtain ⟨k, hk, hkd⟩ := List.mem_map.mp hd
      rw [List.mem_range] at hk
      omega
  have hBlen : ((List.range (m - 4)).map (fun k => m - k) ++ [4, 4, 1]).length = m - 1 := by
    simp; omega
  have hBget : ∀ k, ((List.range (m - 4)).map (fun k => m - k) ++ [4, 4, 1]).getD k 0 =
      if k < m - 4 then m - k else if k = m - 4 then 4 else if k = m - 3 then 4
      else if k = m - 2 then 1 else 0 := by
    intro k
    by_cases hk : k < m - 4
    · rw [List.getD_append _ _ _ _ (by rw [hlen]; exact hk), if_pos hk,
        List.getD_eq_getElem _ _ (by rw [hlen]; exact hk)]
      simp
    · rw [List.getD_append_right _ _ _ _ (by rw [hlen]; omega), hlen, if_neg hk]
      rcases (show k - (m - 4) = 0 ∨ k - (m - 4) = 1 ∨ k - (m - 4) = 2 ∨ 3 ≤ k - (m - 4) by
        omega) with h | h | h | h
      · rw [h]; split_ifs <;> first | rfl | omega
      · rw [h]; split_ifs <;> first | rfl | omega
      · rw [h]; split_ifs <;> first | rfl | omega
      · rw [List.getD_eq_default _ _ (by simp; omega)]; split_ifs <;> omega
  refine finish_fun lam (m + 1) ((List.range (m - 4)).map (fun k => m - k) ++ [4, 4, 1])
    (fun k j => if k < m - 4 then E m (m - k) j
      else if k = m - 4 then (if j = 0 then 3 else if j = 1 then 4 else if j = 2 then 2 else 1)
      else if k = m - 3 then (if j = 0 then 4 else if j = 1 then 2 else if j = 2 then 1 else 3)
      else 1)
    (fun d hd => hrest d (by omega)) ?_ ?_ ?_ ?_ ?_ ?_
  · intro d hd
    rw [List.count_append, hrc]
    have h41 : List.count d [4, 4, 1] = if d = 4 then 2 else if d = 1 then 1 else 0 := by
      simp only [List.count_cons, List.count_nil, beq_iff_eq]
      split_ifs <;> omega
    rw [h41]
    have hl : lam.parts.count d = if d = 4 then 2 else if d = 1 then 1
        else if 5 ≤ d ∧ d ≤ m then 1 else 0 := by
      by_cases d4 : d = 4
      · rw [if_pos d4, d4, ha]
      rw [if_neg d4]
      by_cases d1 : d = 1
      · rw [if_pos d1, d1]; exact le_antisymm (hrest 1 (by omega)) (one_le_count m1)
      rw [if_neg d1]
      by_cases hc : 5 ≤ d ∧ d ≤ m
      · rw [if_pos hc]
        exact le_antisymm (hrest d (by omega)) (one_le_count (hmem d hc.1 (by omega)))
      rw [if_neg hc]
      apply Multiset.count_eq_zero.mpr
      intro hd'
      have := lam.parts_pos hd'
      rcases (show d = 2 ∨ d = 3 ∨ d = m + 1 by omega) with h | h | h
      · exact n2 (h ▸ hd')
      · exact n3 (h ▸ hd')
      · exact hgn (h ▸ hd')
    rw [hl]
    split_ifs <;> omega
  · intro d hd
    rcases List.mem_append.mp hd with h | h
    · obtain ⟨k, _, rfl⟩ := List.mem_map.mp h
      omega
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at h
      omega
  · rw [List.pairwise_append]
    refine ⟨List.pairwise_map.mpr (List.pairwise_lt_range.imp (fun h => by omega)), by decide, ?_⟩
    intro a ha' b hb
    obtain ⟨k, hk, rfl⟩ := List.mem_map.mp ha'
    rw [List.mem_range] at hk
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
    omega
  · intro k hk j hj
    rw [hBlen] at hk
    rw [hBget] at hj ⊢
    try dsimp only
    by_cases hk4 : k < m - 4
    · simp only [if_pos hk4] at hj ⊢
      exact chainP1 E hE m (m - k) j hm8 (by omega) (by omega) hj
    · simp only [if_neg hk4] at hj ⊢
      split_ifs at hj ⊢ <;> omega
  · intro k hk j hj j' hj' h
    rw [hBlen] at hk
    rw [hBget] at hj hj'
    try dsimp only at h
    by_cases hk4 : k < m - 4
    · simp only [if_pos hk4] at hj hj' h
      exact chainP2 E hE m (m - k) j j' hm8 (by omega) (by omega) hj hj' h
    · simp only [if_neg hk4] at hj hj' h
      revert h
      split_ifs at hj hj' ⊢ <;> omega
  · intro k hk k' hk' j hj hj'
    rw [hBlen] at hk
    rw [hBget] at hj hj'
    try dsimp only
    by_cases hk4 : k < m - 4
    · have hk4' : k' < m - 4 := by omega
      simp only [if_pos hk4, if_pos hk4'] at hj hj' ⊢
      exact (chainP3 E hE m (m - k') (m - k) j hm8 (by omega) (by omega) (by omega) hj).symm
    · simp only [if_neg hk4] at hj ⊢
      by_cases hk4' : k' < m - 4
      · simp only [if_pos hk4'] at hj' ⊢
        have hj4 : j < 4 := by split_ifs at hj <;> omega
        obtain ⟨p1, p2, p3⟩ := chainP4 E hE m (m - k') j hm8 (by omega) (by omega) hj4
        rcases (show k = m - 4 ∨ k = m - 3 ∨ k = m - 2 by omega) with h | h | h
        · rw [if_pos h]; exact p1.symm
        · rw [if_neg (by omega), if_pos h]; exact p2.symm
        · have hj0 : j = 0 := by split_ifs at hj <;> omega
          rw [if_neg (by omega), if_neg (by omega)]
          exact fun e => p3 hj0 e.symm
      · simp only [if_neg hk4'] at hj' ⊢
        split_ifs at hj hj' ⊢ <;> omega

/-- The case `a = 4`. -/
theorem case_a4 (n : ℕ) (lam : Nat.Partition n)
    (ha : lam.parts.count 4 = 2)
    (hrest : ∀ b ≠ 4, lam.parts.count b ≤ 1)
    (hsmall : ∃ b ∈ lam.parts, b < 4) (hbig : ∃ b ∈ lam.parts, 4 < b)
    (hnf : ∀ v, 1 ≤ v → v < 4 → v ∈ lam.parts ∨ v + 4 ∈ lam.parts)
    (m1 : 1 ∈ lam.parts) (hw : IsWide lam.parts) : IsLatin lam.parts := by
  have m4 : 4 ∈ lam.parts := Multiset.count_pos.mp (by omega)
  have h23 : ¬ (2 ∈ lam.parts ∧ 3 ∈ lam.parts) := by
    rintro ⟨m2, m3⟩
    exfalso
    refine not_wide_of lam [4, 4, 3, 2, 1] 1 ?_ (by decide) (by decide) hw
    intro x
    by_cases e4 : x = 4
    · subst e4; rw [ha]; decide
    by_cases e3 : x = 3
    · subst e3; have := one_le_count m3; exact le_trans (by decide) this
    by_cases e2 : x = 2
    · subst e2; have := one_le_count m2; exact le_trans (by decide) this
    by_cases e1 : x = 1
    · subst e1; have := one_le_count m1; exact le_trans (by decide) this
    simp only [List.count_cons, List.count_nil, beq_iff_eq]
    split_ifs <;> omega
  by_cases m2 : 2 ∈ lam.parts
  · have n3 : 3 ∉ lam.parts := fun h => h23 ⟨m2, h⟩
    have m7 : 7 ∈ lam.parts := by
      rcases hnf 3 (by norm_num) (by norm_num) with h | h
      · exact absurd h n3
      · simpa using h
    by_cases m5 : 5 ∈ lam.parts <;> by_cases m6 : 6 ∈ lam.parts
    · -- 5 and 6: not wide
      exfalso
      refine not_wide_of lam [7, 6, 5, 4, 4, 2, 1] 4 ?_ (by decide) (by decide) hw
      intro x
      by_cases e7 : x = 7
      · subst e7; have := one_le_count m7; exact le_trans (by decide) this
      by_cases e6 : x = 6
      · subst e6; have := one_le_count m6; exact le_trans (by decide) this
      by_cases e5 : x = 5
      · subst e5; have := one_le_count m5; exact le_trans (by decide) this
      by_cases e4 : x = 4
      · subst e4; rw [ha]; decide
      by_cases e2 : x = 2
      · subst e2; have := one_le_count m2; exact le_trans (by decide) this
      by_cases e1 : x = 1
      · subst e1; have := one_le_count m1; exact le_trans (by decide) this
      simp only [List.count_cons, List.count_nil, beq_iff_eq]
      split_ifs <;> omega
    · -- 5, no 6
      have n6 := m6
      refine finish lam 7 [7, 5, 4, 4, 2, 1] [[7, 6, 5, 4, 3, 2, 1], [5, 4, 2, 3, 1], [4, 3, 1, 2], [3, 2, 4, 1], [2, 1], [1]] (fun d hd => hrest d (by omega)) ?_ (by decide) (by decide) (by decide) (by decide) (by decide)
      intro d hd
      interval_cases d
      · rw [Multiset.count_eq_zero.mpr (fun h => absurd (lam.parts_pos h) (by omega))]; decide
      · rw [le_antisymm (hrest 1 (by omega)) (one_le_count m1)]; decide
      · rw [le_antisymm (hrest 2 (by omega)) (one_le_count m2)]; decide
      · rw [Multiset.count_eq_zero.mpr n3]; decide
      · rw [ha]; decide
      · rw [le_antisymm (hrest 5 (by omega)) (one_le_count m5)]; decide
      · rw [Multiset.count_eq_zero.mpr n6]; decide
      · rw [le_antisymm (hrest 7 (by omega)) (one_le_count m7)]; decide
    · -- 6, no 5
      have n5 := m5
      refine finish lam 7 [7, 6, 4, 4, 2, 1] [[7, 6, 5, 4, 3, 2, 1], [6, 5, 4, 3, 2, 1], [4, 3, 2, 1], [3, 4, 1, 2], [2, 1], [1]] (fun d hd => hrest d (by omega)) ?_ (by decide) (by decide) (by decide) (by decide) (by decide)
      intro d hd
      interval_cases d
      · rw [Multiset.count_eq_zero.mpr (fun h => absurd (lam.parts_pos h) (by omega))]; decide
      · rw [le_antisymm (hrest 1 (by omega)) (one_le_count m1)]; decide
      · rw [le_antisymm (hrest 2 (by omega)) (one_le_count m2)]; decide
      · rw [Multiset.count_eq_zero.mpr n3]; decide
      · rw [ha]; decide
      · rw [Multiset.count_eq_zero.mpr n5]; decide
      · rw [le_antisymm (hrest 6 (by omega)) (one_le_count m6)]; decide
      · rw [le_antisymm (hrest 7 (by omega)) (one_le_count m7)]; decide
    · -- neither
      have n5 := m5
      have n6 := m6
      refine finish lam 7 [7, 4, 4, 2, 1] [[7, 6, 5, 4, 3, 2, 1], [4, 3, 2, 1], [3, 4, 1, 2], [2, 1], [1]] (fun d hd => hrest d (by omega)) ?_ (by decide) (by decide) (by decide) (by decide) (by decide)
      intro d hd
      interval_cases d
      · rw [Multiset.count_eq_zero.mpr (fun h => absurd (lam.parts_pos h) (by omega))]; decide
      · rw [le_antisymm (hrest 1 (by omega)) (one_le_count m1)]; decide
      · rw [le_antisymm (hrest 2 (by omega)) (one_le_count m2)]; decide
      · rw [Multiset.count_eq_zero.mpr n3]; decide
      · rw [ha]; decide
      · rw [Multiset.count_eq_zero.mpr n5]; decide
      · rw [Multiset.count_eq_zero.mpr n6]; decide
      · rw [le_antisymm (hrest 7 (by omega)) (one_le_count m7)]; decide
  · have n2 := m2
    have m6 : 6 ∈ lam.parts := by
      rcases hnf 2 (by norm_num) (by norm_num) with h | h
      · exact absurd h n2
      · simpa using h
    by_cases m3 : 3 ∈ lam.parts
    · by_cases m5 : 5 ∈ lam.parts
      · -- 5 with 3: not wide
        exfalso
        refine not_wide_of lam [6, 5, 4, 4, 3, 1] 3 ?_ (by decide) (by decide) hw
        intro x
        by_cases e6 : x = 6
        · subst e6; have := one_le_count m6; exact le_trans (by decide) this
        by_cases e5 : x = 5
        · subst e5; have := one_le_count m5; exact le_trans (by decide) this
        by_cases e4 : x = 4
        · subst e4; rw [ha]; decide
        by_cases e3 : x = 3
        · subst e3; have := one_le_count m3; exact le_trans (by decide) this
        by_cases e1 : x = 1
        · subst e1; have := one_le_count m1; exact le_trans (by decide) this
        simp only [List.count_cons, List.count_nil, beq_iff_eq]
        split_ifs <;> omega
      have n5 := m5
      by_cases m7 : 7 ∈ lam.parts
      ·
        refine finish lam 7 [7, 6, 4, 4, 3, 1] [[7, 6, 5, 4, 3, 2, 1], [6, 5, 4, 3, 2, 1], [4, 3, 2, 1], [3, 4, 1, 2], [2, 1, 3], [1]] (fun d hd => hrest d (by omega)) ?_ (by decide) (by decide) (by decide) (by decide) (by decide)
        intro d hd
        interval_cases d
        · rw [Multiset.count_eq_zero.mpr (fun h => absurd (lam.parts_pos h) (by omega))]; decide
        · rw [le_antisymm (hrest 1 (by omega)) (one_le_count m1)]; decide
        · rw [Multiset.count_eq_zero.mpr n2]; decide
        · rw [le_antisymm (hrest 3 (by omega)) (one_le_count m3)]; decide
        · rw [ha]; decide
        · rw [Multiset.count_eq_zero.mpr n5]; decide
        · rw [le_antisymm (hrest 6 (by omega)) (one_le_count m6)]; decide
        · rw [le_antisymm (hrest 7 (by omega)) (one_le_count m7)]; decide
      · have n7 := m7
        refine finish lam 7 [6, 4, 4, 3, 1] [[6, 5, 4, 3, 2, 1], [4, 3, 2, 1], [3, 4, 1, 2], [2, 1, 3], [1]] (fun d hd => hrest d (by omega)) ?_ (by decide) (by decide) (by decide) (by decide) (by decide)
        intro d hd
        interval_cases d
        · rw [Multiset.count_eq_zero.mpr (fun h => absurd (lam.parts_pos h) (by omega))]; decide
        · rw [le_antisymm (hrest 1 (by omega)) (one_le_count m1)]; decide
        · rw [Multiset.count_eq_zero.mpr n2]; decide
        · rw [le_antisymm (hrest 3 (by omega)) (one_le_count m3)]; decide
        · rw [ha]; decide
        · rw [Multiset.count_eq_zero.mpr n5]; decide
        · rw [le_antisymm (hrest 6 (by omega)) (one_le_count m6)]; decide
        · rw [Multiset.count_eq_zero.mpr n7]; decide
    · have n3 := m3
      have m7 : 7 ∈ lam.parts := by
        rcases hnf 3 (by norm_num) (by norm_num) with h | h
        · exact absurd h n3
        · simpa using h
      by_cases m5 : 5 ∈ lam.parts
      · by_cases m8 : 8 ∈ lam.parts
        · exact chain_case lam ha hrest m1 n2 n3 m5 m6 m7 m8
        · have n8 := m8
          refine finish lam 8 [7, 6, 5, 4, 4, 1] [[7, 6, 5, 4, 3, 2, 1], [6, 5, 4, 3, 2, 1], [3, 1, 2, 5, 4], [4, 3, 1, 2], [2, 4, 3, 1], [1]] (fun d hd => hrest d (by omega)) ?_ (by decide) (by decide) (by decide) (by decide) (by decide)
          intro d hd
          interval_cases d
          · rw [Multiset.count_eq_zero.mpr (fun h => absurd (lam.parts_pos h) (by omega))]; decide
          · rw [le_antisymm (hrest 1 (by omega)) (one_le_count m1)]; decide
          · rw [Multiset.count_eq_zero.mpr n2]; decide
          · rw [Multiset.count_eq_zero.mpr n3]; decide
          · rw [ha]; decide
          · rw [le_antisymm (hrest 5 (by omega)) (one_le_count m5)]; decide
          · rw [le_antisymm (hrest 6 (by omega)) (one_le_count m6)]; decide
          · rw [le_antisymm (hrest 7 (by omega)) (one_le_count m7)]; decide
          · rw [Multiset.count_eq_zero.mpr n8]; decide
      · have n5 := m5
        refine finish lam 7 [7, 6, 4, 4, 1] [[7, 6, 5, 4, 3, 2, 1], [6, 5, 4, 3, 2, 1], [4, 3, 2, 1], [3, 4, 1, 2], [1]] (fun d hd => hrest d (by omega)) ?_ (by decide) (by decide) (by decide) (by decide) (by decide)
        intro d hd
        interval_cases d
        · rw [Multiset.count_eq_zero.mpr (fun h => absurd (lam.parts_pos h) (by omega))]; decide
        · rw [le_antisymm (hrest 1 (by omega)) (one_le_count m1)]; decide
        · rw [Multiset.count_eq_zero.mpr n2]; decide
        · rw [Multiset.count_eq_zero.mpr n3]; decide
        · rw [ha]; decide
        · rw [Multiset.count_eq_zero.mpr n5]; decide
        · rw [le_antisymm (hrest 6 (by omega)) (one_le_count m6)]; decide
        · rw [le_antisymm (hrest 7 (by omega)) (one_le_count m7)]; decide

/-! ### `a = 5` with `lo = [1]`: the chain `1, 5, 5, 6, …, m`

Period-2 rule: even rows swap columns `2, 4` of the reversed row (cell sums `L ∓ 2`), odd rows put
`1, 5, 3` in columns `L - 5, L - 3, L - 1` (cell sums `L - 4, L + 2, L + 2`); only the top row
`m` is patched. Threshold `K = m + 1`. -/

theorem chain5E_et (E : ℕ → ℕ → ℕ → ℕ)
    (hE : ∀ m L j, E m L j =
        if m % 2 = 0 ∧ L = m then (if j = 2 then L - 4 else if j = 3 then L - 2 else if j = 4 then L - 3
          else L - j)
        else if m % 2 = 1 ∧ L = m then (if j + 5 = L then 1 else if j + 4 = L then 5
          else if j + 3 = L then 4 else if j + 2 = L then 3 else if j + 1 = L then 2 else L - j)
        else if L % 2 = 0 then (if j = 2 then L - 4 else if j = 4 then L - 2 else L - j)
        else (if j + 5 = L then 1 else if j + 3 = L then 5 else if j + 1 = L then 3 else L - j))
    (m L j : ℕ) (h : m % 2 = 0 ∧ L = m) :
    E m L j = (if j = 2 then L - 4 else if j = 3 then L - 2 else if j = 4 then L - 3 else L - j) := by
  rw [hE, if_pos (show m % 2 = 0 ∧ L = m by omega)]

theorem chain5E_ot (E : ℕ → ℕ → ℕ → ℕ)
    (hE : ∀ m L j, E m L j =
        if m % 2 = 0 ∧ L = m then (if j = 2 then L - 4 else if j = 3 then L - 2 else if j = 4 then L - 3
          else L - j)
        else if m % 2 = 1 ∧ L = m then (if j + 5 = L then 1 else if j + 4 = L then 5
          else if j + 3 = L then 4 else if j + 2 = L then 3 else if j + 1 = L then 2 else L - j)
        else if L % 2 = 0 then (if j = 2 then L - 4 else if j = 4 then L - 2 else L - j)
        else (if j + 5 = L then 1 else if j + 3 = L then 5 else if j + 1 = L then 3 else L - j))
    (m L j : ℕ) (h : m % 2 = 1 ∧ L = m) :
    E m L j = (if j + 5 = L then 1 else if j + 4 = L then 5 else if j + 3 = L then 4 else if j + 2 = L then 3 else if j + 1 = L then 2 else L - j) := by
  rw [hE, if_neg (show ¬(m % 2 = 0 ∧ L = m) by omega), if_pos (show m % 2 = 1 ∧ L = m by omega)]

theorem chain5E_ev (E : ℕ → ℕ → ℕ → ℕ)
    (hE : ∀ m L j, E m L j =
        if m % 2 = 0 ∧ L = m then (if j = 2 then L - 4 else if j = 3 then L - 2 else if j = 4 then L - 3
          else L - j)
        else if m % 2 = 1 ∧ L = m then (if j + 5 = L then 1 else if j + 4 = L then 5
          else if j + 3 = L then 4 else if j + 2 = L then 3 else if j + 1 = L then 2 else L - j)
        else if L % 2 = 0 then (if j = 2 then L - 4 else if j = 4 then L - 2 else L - j)
        else (if j + 5 = L then 1 else if j + 3 = L then 5 else if j + 1 = L then 3 else L - j))
    (m L j : ℕ) (h : L ≠ m ∧ L % 2 = 0) :
    E m L j = (if j = 2 then L - 4 else if j = 4 then L - 2 else L - j) := by
  rw [hE, if_neg (show ¬(m % 2 = 0 ∧ L = m) by omega), if_neg (show ¬(m % 2 = 1 ∧ L = m) by omega), if_pos (show L % 2 = 0 by omega)]

theorem chain5E_od (E : ℕ → ℕ → ℕ → ℕ)
    (hE : ∀ m L j, E m L j =
        if m % 2 = 0 ∧ L = m then (if j = 2 then L - 4 else if j = 3 then L - 2 else if j = 4 then L - 3
          else L - j)
        else if m % 2 = 1 ∧ L = m then (if j + 5 = L then 1 else if j + 4 = L then 5
          else if j + 3 = L then 4 else if j + 2 = L then 3 else if j + 1 = L then 2 else L - j)
        else if L % 2 = 0 then (if j = 2 then L - 4 else if j = 4 then L - 2 else L - j)
        else (if j + 5 = L then 1 else if j + 3 = L then 5 else if j + 1 = L then 3 else L - j))
    (m L j : ℕ) (h : L ≠ m ∧ L % 2 = 1) :
    E m L j = (if j + 5 = L then 1 else if j + 3 = L then 5 else if j + 1 = L then 3 else L - j) := by
  rw [hE, if_neg (show ¬(m % 2 = 0 ∧ L = m) by omega), if_neg (show ¬(m % 2 = 1 ∧ L = m) by omega), if_neg (show ¬(L % 2 = 0) by omega)]

theorem chain5_shape (m L : ℕ) :
    (m % 2 = 0 ∧ L = m) ∨ (m % 2 = 1 ∧ L = m) ∨ (L ≠ m ∧ L % 2 = 0) ∨ (L ≠ m ∧ L % 2 = 1) := by
  omega

set_option maxHeartbeats 4000000 in
theorem chain5P1 (E : ℕ → ℕ → ℕ → ℕ)
    (hE : ∀ m L j, E m L j =
        if m % 2 = 0 ∧ L = m then (if j = 2 then L - 4 else if j = 3 then L - 2 else if j = 4 then L - 3
          else L - j)
        else if m % 2 = 1 ∧ L = m then (if j + 5 = L then 1 else if j + 4 = L then 5
          else if j + 3 = L then 4 else if j + 2 = L then 3 else if j + 1 = L then 2 else L - j)
        else if L % 2 = 0 then (if j = 2 then L - 4 else if j = 4 then L - 2 else L - j)
        else (if j + 5 = L then 1 else if j + 3 = L then 5 else if j + 1 = L then 3 else L - j))
    (m L j : ℕ) (hm : 9 ≤ m) (hL : 6 ≤ L) (hLm : L ≤ m) (hj : j < L) :
    1 ≤ E m L j ∧ E m L j ≤ L ∧ E m L j + j ≤ m + 1 := by
  rcases chain5_shape m L with h|h|h|h
  all_goals
    first
      | rw [chain5E_et E hE m L j h]
      | rw [chain5E_ot E hE m L j h]
      | rw [chain5E_ev E hE m L j h]
      | rw [chain5E_od E hE m L j h]
    split_ifs <;> omega

set_option maxHeartbeats 4000000 in
theorem chain5P2 (E : ℕ → ℕ → ℕ → ℕ)
    (hE : ∀ m L j, E m L j =
        if m % 2 = 0 ∧ L = m then (if j = 2 then L - 4 else if j = 3 then L - 2 else if j = 4 then L - 3
          else L - j)
        else if m % 2 = 1 ∧ L = m then (if j + 5 = L then 1 else if j + 4 = L then 5
          else if j + 3 = L then 4 else if j + 2 = L then 3 else if j + 1 = L then 2 else L - j)
        else if L % 2 = 0 then (if j = 2 then L - 4 else if j = 4 then L - 2 else L - j)
        else (if j + 5 = L then 1 else if j + 3 = L then 5 else if j + 1 = L then 3 else L - j))
    (m L j j' : ℕ) (hm : 9 ≤ m) (hL : 6 ≤ L) (hLm : L ≤ m) (hj : j < L) (hj' : j' < L)
    (h0 : E m L j = E m L j') : j = j' := by
  revert h0
  rcases chain5_shape m L with h|h|h|h
  all_goals
    first
      | rw [chain5E_et E hE m L j h]
      | rw [chain5E_ot E hE m L j h]
      | rw [chain5E_ev E hE m L j h]
      | rw [chain5E_od E hE m L j h]
    first
      | rw [chain5E_et E hE m L j' h]
      | rw [chain5E_ot E hE m L j' h]
      | rw [chain5E_ev E hE m L j' h]
      | rw [chain5E_od E hE m L j' h]
    split_ifs <;> omega

set_option maxHeartbeats 4000000 in
theorem chain5P3 (E : ℕ → ℕ → ℕ → ℕ)
    (hE : ∀ m L j, E m L j =
        if m % 2 = 0 ∧ L = m then (if j = 2 then L - 4 else if j = 3 then L - 2 else if j = 4 then L - 3
          else L - j)
        else if m % 2 = 1 ∧ L = m then (if j + 5 = L then 1 else if j + 4 = L then 5
          else if j + 3 = L then 4 else if j + 2 = L then 3 else if j + 1 = L then 2 else L - j)
        else if L % 2 = 0 then (if j = 2 then L - 4 else if j = 4 then L - 2 else L - j)
        else (if j + 5 = L then 1 else if j + 3 = L then 5 else if j + 1 = L then 3 else L - j))
    (m L L' j : ℕ) (hm : 9 ≤ m) (hL : 6 ≤ L') (hLL : L' < L) (hLm : L ≤ m) (hj : j < L') :
    E m L j ≠ E m L' j := by
  rcases chain5_shape m L with h|h|h|h
  all_goals rcases chain5_shape m L' with h'|h'|h'|h'
  all_goals
    first
    | omega
    | (first
        | rw [chain5E_et E hE m L j h]
        | rw [chain5E_ot E hE m L j h]
        | rw [chain5E_ev E hE m L j h]
        | rw [chain5E_od E hE m L j h]
       first
        | rw [chain5E_et E hE m L' j h']
        | rw [chain5E_ot E hE m L' j h']
        | rw [chain5E_ev E hE m L' j h']
        | rw [chain5E_od E hE m L' j h']
       split_ifs <;> omega)

set_option maxHeartbeats 4000000 in
theorem chain5P4 (E : ℕ → ℕ → ℕ → ℕ)
    (hE : ∀ m L j, E m L j =
        if m % 2 = 0 ∧ L = m then (if j = 2 then L - 4 else if j = 3 then L - 2 else if j = 4 then L - 3
          else L - j)
        else if m % 2 = 1 ∧ L = m then (if j + 5 = L then 1 else if j + 4 = L then 5
          else if j + 3 = L then 4 else if j + 2 = L then 3 else if j + 1 = L then 2 else L - j)
        else if L % 2 = 0 then (if j = 2 then L - 4 else if j = 4 then L - 2 else L - j)
        else (if j + 5 = L then 1 else if j + 3 = L then 5 else if j + 1 = L then 3 else L - j))
    (m L j : ℕ) (hm : 9 ≤ m) (hL : 6 ≤ L) (hLm : L ≤ m) (hj : j < 5) :
    E m L j ≠ (if j = 0 then 4 else if j = 1 then 1 else if j = 2 then 5 else if j = 3 then 2 else 3) ∧
      E m L j ≠ (if j = 0 then 5 else if j = 1 then 4 else if j = 2 then 3 else if j = 3 then 1 else 2) ∧
      (j = 0 → E m L j ≠ 1) := by
  rcases chain5_shape m L with h|h|h|h
  all_goals
    first
      | rw [chain5E_et E hE m L j h]
      | rw [chain5E_ot E hE m L j h]
      | rw [chain5E_ev E hE m L j h]
      | rw [chain5E_od E hE m L j h]
    split_ifs <;> omega

set_option maxHeartbeats 2000000 in
/-- The consecutive chain for `a = 5`: `1, 5, 5` and `6, 7, 8, 9` are parts, `2, 3, 4` are not. -/
theorem chain5_case {n : ℕ} (lam : Nat.Partition n) (ha : lam.parts.count 5 = 2)
    (hrest : ∀ b ≠ 5, lam.parts.count b ≤ 1) (m1 : 1 ∈ lam.parts) (n2 : 2 ∉ lam.parts)
    (n3 : 3 ∉ lam.parts) (n4 : 4 ∉ lam.parts) (m6 : 6 ∈ lam.parts) (m7 : 7 ∈ lam.parts)
    (m8 : 8 ∈ lam.parts) (m9 : 9 ∈ lam.parts) : IsLatin lam.parts := by
  classical
  obtain ⟨E, hE⟩ : ∃ E : ℕ → ℕ → ℕ → ℕ, ∀ m L j, E m L j =
        if m % 2 = 0 ∧ L = m then (if j = 2 then L - 4 else if j = 3 then L - 2 else if j = 4 then L - 3
          else L - j)
        else if m % 2 = 1 ∧ L = m then (if j + 5 = L then 1 else if j + 4 = L then 5
          else if j + 3 = L then 4 else if j + 2 = L then 3 else if j + 1 = L then 2 else L - j)
        else if L % 2 = 0 then (if j = 2 then L - 4 else if j = 4 then L - 2 else L - j)
        else (if j + 5 = L then 1 else if j + 3 = L then 5 else if j + 1 = L then 3 else L - j) := ⟨_, fun _ _ _ => rfl⟩
  have hex : ∃ g, 10 ≤ g ∧ g ∉ lam.parts :=
    ⟨n + 10, by omega, fun h => by have := Nat.Partition.le_of_mem_parts h; omega⟩
  have hg9 : 10 ≤ Nat.find hex := (Nat.find_spec hex).1
  have hgn : Nat.find hex ∉ lam.parts := (Nat.find_spec hex).2
  have hmem : ∀ d, 6 ≤ d → d < Nat.find hex → d ∈ lam.parts := by
    intro d h5 hd
    by_contra hc
    by_cases h9 : 10 ≤ d
    · exact Nat.find_min hex hd ⟨h9, hc⟩
    · interval_cases d <;> contradiction
  obtain ⟨m, hgm⟩ : ∃ m, Nat.find hex = m + 1 := ⟨Nat.find hex - 1, by omega⟩
  rw [hgm] at hg9 hgn hmem
  have hm8 : 9 ≤ m := by omega
  have hlen : ((List.range (m - 5)).map (fun k => m - k)).length = m - 5 := by simp
  have hnd : ((List.range (m - 5)).map (fun k => m - k)).Nodup := by
    apply List.Nodup.map_on _ List.nodup_range
    intro x hx y hy hxy
    rw [List.mem_range] at hx hy
    omega
  have hrc : ∀ d, ((List.range (m - 5)).map (fun k => m - k)).count d =
      if 6 ≤ d ∧ d ≤ m then 1 else 0 := by
    intro d
    rw [hnd.count]
    by_cases h : 6 ≤ d ∧ d ≤ m
    · rw [if_pos h, if_pos]
      exact List.mem_map.mpr ⟨m - d, List.mem_range.mpr (by omega), by omega⟩
    · rw [if_neg h, if_neg]
      intro hd
      obtain ⟨k, hk, hkd⟩ := List.mem_map.mp hd
      rw [List.mem_range] at hk
      omega
  have hBlen : ((List.range (m - 5)).map (fun k => m - k) ++ [5, 5, 1]).length = m - 2 := by
    simp; omega
  have hBget : ∀ k, ((List.range (m - 5)).map (fun k => m - k) ++ [5, 5, 1]).getD k 0 =
      if k < m - 5 then m - k else if k = m - 5 then 5 else if k = m - 4 then 5
      else if k = m - 3 then 1 else 0 := by
    intro k
    by_cases hk : k < m - 5
    · rw [List.getD_append _ _ _ _ (by rw [hlen]; exact hk), if_pos hk,
        List.getD_eq_getElem _ _ (by rw [hlen]; exact hk)]
      simp
    · rw [List.getD_append_right _ _ _ _ (by rw [hlen]; omega), hlen, if_neg hk]
      rcases (show k - (m - 5) = 0 ∨ k - (m - 5) = 1 ∨ k - (m - 5) = 2 ∨ 3 ≤ k - (m - 5) by
        omega) with h | h | h | h
      · rw [h]; split_ifs <;> first | rfl | omega
      · rw [h]; split_ifs <;> first | rfl | omega
      · rw [h]; split_ifs <;> first | rfl | omega
      · rw [List.getD_eq_default _ _ (by simp; omega)]; split_ifs <;> omega
  refine finish_fun lam (m + 1) ((List.range (m - 5)).map (fun k => m - k) ++ [5, 5, 1])
    (fun k j => if k < m - 5 then E m (m - k) j
      else if k = m - 5 then (if j = 0 then 4 else if j = 1 then 1 else if j = 2 then 5 else if j = 3 then 2 else 3)
      else if k = m - 4 then (if j = 0 then 5 else if j = 1 then 4 else if j = 2 then 3 else if j = 3 then 1 else 2)
      else 1)
    (fun d hd => hrest d (by omega)) ?_ ?_ ?_ ?_ ?_ ?_
  · intro d hd
    rw [List.count_append, hrc]
    have h41 : List.count d [5, 5, 1] = if d = 5 then 2 else if d = 1 then 1 else 0 := by
      simp only [List.count_cons, List.count_nil, beq_iff_eq]
      split_ifs <;> omega
    rw [h41]
    have hl : lam.parts.count d = if d = 5 then 2 else if d = 1 then 1
        else if 6 ≤ d ∧ d ≤ m then 1 else 0 := by
      by_cases d4 : d = 5
      · rw [if_pos d4, d4, ha]
      rw [if_neg d4]
      by_cases d1 : d = 1
      · rw [if_pos d1, d1]; exact le_antisymm (hrest 1 (by omega)) (one_le_count m1)
      rw [if_neg d1]
      by_cases hc : 6 ≤ d ∧ d ≤ m
      · rw [if_pos hc]
        exact le_antisymm (hrest d (by omega)) (one_le_count (hmem d hc.1 (by omega)))
      rw [if_neg hc]
      apply Multiset.count_eq_zero.mpr
      intro hd'
      have := lam.parts_pos hd'
      rcases (show d = 2 ∨ d = 3 ∨ d = 4 ∨ d = m + 1 by omega) with h | h | h | h
      · exact n2 (h ▸ hd')
      · exact n3 (h ▸ hd')
      · exact n4 (h ▸ hd')
      · exact hgn (h ▸ hd')
    rw [hl]
    split_ifs <;> omega
  · intro d hd
    rcases List.mem_append.mp hd with h | h
    · obtain ⟨k, _, rfl⟩ := List.mem_map.mp h
      omega
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at h
      omega
  · rw [List.pairwise_append]
    refine ⟨List.pairwise_map.mpr (List.pairwise_lt_range.imp (fun h => by omega)), by decide, ?_⟩
    intro a ha' b hb
    obtain ⟨k, hk, rfl⟩ := List.mem_map.mp ha'
    rw [List.mem_range] at hk
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
    omega
  · intro k hk j hj
    rw [hBlen] at hk
    rw [hBget] at hj ⊢
    try dsimp only
    by_cases hk4 : k < m - 5
    · simp only [if_pos hk4] at hj ⊢
      exact chain5P1 E hE m (m - k) j hm8 (by omega) (by omega) hj
    · simp only [if_neg hk4] at hj ⊢
      split_ifs at hj ⊢ <;> omega
  · intro k hk j hj j' hj' h
    rw [hBlen] at hk
    rw [hBget] at hj hj'
    try dsimp only at h
    by_cases hk4 : k < m - 5
    · simp only [if_pos hk4] at hj hj' h
      exact chain5P2 E hE m (m - k) j j' hm8 (by omega) (by omega) hj hj' h
    · simp only [if_neg hk4] at hj hj' h
      revert h
      split_ifs at hj hj' ⊢ <;> omega
  · intro k hk k' hk' j hj hj'
    rw [hBlen] at hk
    rw [hBget] at hj hj'
    try dsimp only
    by_cases hk4 : k < m - 5
    · have hk4' : k' < m - 5 := by omega
      simp only [if_pos hk4, if_pos hk4'] at hj hj' ⊢
      exact (chain5P3 E hE m (m - k') (m - k) j hm8 (by omega) (by omega) (by omega) hj).symm
    · simp only [if_neg hk4] at hj ⊢
      by_cases hk4' : k' < m - 5
      · simp only [if_pos hk4'] at hj' ⊢
        have hj4 : j < 5 := by split_ifs at hj <;> omega
        obtain ⟨p1, p2, p3⟩ := chain5P4 E hE m (m - k') j hm8 (by omega) (by omega) hj4
        rcases (show k = m - 5 ∨ k = m - 4 ∨ k = m - 3 by omega) with h | h | h
        · rw [if_pos h]; exact p1.symm
        · rw [if_neg (by omega), if_pos h]; exact p2.symm
        · have hj0 : j = 0 := by split_ifs at hj <;> omega
          rw [if_neg (by omega), if_neg (by omega)]
          exact fun e => p3 hj0 e.symm
      · simp only [if_neg hk4'] at hj' ⊢
        split_ifs at hj hj' ⊢ <;> omega

/-- The case `a = 5` with no part among `2, 3, 4`: then `7, 8, 9` are parts. If `6` is not a part,
the block `[5, 5, 1]` is filled with cell sums `≤ 6`; otherwise the chain closes by `chain5_case`. -/
theorem case_a5_lo1 (n : ℕ) (lam : Nat.Partition n)
    (ha : lam.parts.count 5 = 2)
    (hrest : ∀ b ≠ 5, lam.parts.count b ≤ 1)
    (hnf : ∀ v, 1 ≤ v → v < 5 → v ∈ lam.parts ∨ v + 5 ∈ lam.parts)
    (m1 : 1 ∈ lam.parts) (n2 : 2 ∉ lam.parts) (n3 : 3 ∉ lam.parts) (n4 : 4 ∉ lam.parts) :
    IsLatin lam.parts := by
  have m7 : 7 ∈ lam.parts := by
    rcases hnf 2 (by norm_num) (by norm_num) with h | h
    · exact absurd h n2
    · simpa using h
  have m8 : 8 ∈ lam.parts := by
    rcases hnf 3 (by norm_num) (by norm_num) with h | h
    · exact absurd h n3
    · simpa using h
  have m9 : 9 ∈ lam.parts := by
    rcases hnf 4 (by norm_num) (by norm_num) with h | h
    · exact absurd h n4
    · simpa using h
  by_cases m6 : 6 ∈ lam.parts
  · exact chain5_case lam ha hrest m1 n2 n3 n4 m6 m7 m8 m9
  · refine finish lam 6 [5, 5, 1] [[2, 5, 4, 3, 1], [5, 4, 3, 1, 2], [1]]
      (fun d hd => hrest d (by omega)) ?_ (by decide) (by decide) (by decide) (by decide)
      (by decide)
    intro d hd
    interval_cases d
    · rw [Multiset.count_eq_zero.mpr (fun h => absurd (lam.parts_pos h) (by omega))]; decide
    · rw [le_antisymm (hrest 1 (by omega)) (one_le_count m1)]; decide
    · rw [Multiset.count_eq_zero.mpr n2]; decide
    · rw [Multiset.count_eq_zero.mpr n3]; decide
    · rw [Multiset.count_eq_zero.mpr n4]; decide
    · rw [ha]; decide
    · rw [Multiset.count_eq_zero.mpr m6]; decide

theorem ch14T1 : ∀ i < 11, ∀ j < ([12, 11, 10, 9, 8, 7, 6, 5, 5, 4, 1] : List ℕ).getD i 0,
    1 ≤ (([[11, 12, 10, 9, 8, 7, 6, 5, 4, 1, 2, 3], [10, 8, 9, 11, 7, 6, 5, 4, 2, 3, 1], [9, 10, 8, 7, 6, 5, 3, 2, 1, 4], [8, 7, 6, 4, 9, 3, 2, 1, 5], [7, 6, 5, 8, 4, 2, 1, 3], [6, 5, 7, 3, 2, 1, 4], [5, 3, 2, 6, 1, 4], [4, 2, 3, 1, 5], [2, 4, 1, 5, 3], [3, 1, 4, 2], [1]] : List (List ℕ)).getD i []).getD j 0 ∧
    (([[11, 12, 10, 9, 8, 7, 6, 5, 4, 1, 2, 3], [10, 8, 9, 11, 7, 6, 5, 4, 2, 3, 1], [9, 10, 8, 7, 6, 5, 3, 2, 1, 4], [8, 7, 6, 4, 9, 3, 2, 1, 5], [7, 6, 5, 8, 4, 2, 1, 3], [6, 5, 7, 3, 2, 1, 4], [5, 3, 2, 6, 1, 4], [4, 2, 3, 1, 5], [2, 4, 1, 5, 3], [3, 1, 4, 2], [1]] : List (List ℕ)).getD i []).getD j 0 ≤ ([12, 11, 10, 9, 8, 7, 6, 5, 5, 4, 1] : List ℕ).getD i 0 ∧
    (([[11, 12, 10, 9, 8, 7, 6, 5, 4, 1, 2, 3], [10, 8, 9, 11, 7, 6, 5, 4, 2, 3, 1], [9, 10, 8, 7, 6, 5, 3, 2, 1, 4], [8, 7, 6, 4, 9, 3, 2, 1, 5], [7, 6, 5, 8, 4, 2, 1, 3], [6, 5, 7, 3, 2, 1, 4], [5, 3, 2, 6, 1, 4], [4, 2, 3, 1, 5], [2, 4, 1, 5, 3], [3, 1, 4, 2], [1]] : List (List ℕ)).getD i []).getD j 0 + j ≤ 14 := by decide

theorem ch14T2 : ∀ i < 11, ∀ j < ([12, 11, 10, 9, 8, 7, 6, 5, 5, 4, 1] : List ℕ).getD i 0, ∀ j' < ([12, 11, 10, 9, 8, 7, 6, 5, 5, 4, 1] : List ℕ).getD i 0,
    (([[11, 12, 10, 9, 8, 7, 6, 5, 4, 1, 2, 3], [10, 8, 9, 11, 7, 6, 5, 4, 2, 3, 1], [9, 10, 8, 7, 6, 5, 3, 2, 1, 4], [8, 7, 6, 4, 9, 3, 2, 1, 5], [7, 6, 5, 8, 4, 2, 1, 3], [6, 5, 7, 3, 2, 1, 4], [5, 3, 2, 6, 1, 4], [4, 2, 3, 1, 5], [2, 4, 1, 5, 3], [3, 1, 4, 2], [1]] : List (List ℕ)).getD i []).getD j 0 = (([[11, 12, 10, 9, 8, 7, 6, 5, 4, 1, 2, 3], [10, 8, 9, 11, 7, 6, 5, 4, 2, 3, 1], [9, 10, 8, 7, 6, 5, 3, 2, 1, 4], [8, 7, 6, 4, 9, 3, 2, 1, 5], [7, 6, 5, 8, 4, 2, 1, 3], [6, 5, 7, 3, 2, 1, 4], [5, 3, 2, 6, 1, 4], [4, 2, 3, 1, 5], [2, 4, 1, 5, 3], [3, 1, 4, 2], [1]] : List (List ℕ)).getD i []).getD j' 0 →
    j = j' := by decide

theorem ch14T3 : ∀ i < 11, ∀ i' < i, ∀ j < ([12, 11, 10, 9, 8, 7, 6, 5, 5, 4, 1] : List ℕ).getD i 0, j < ([12, 11, 10, 9, 8, 7, 6, 5, 5, 4, 1] : List ℕ).getD i' 0 →
    (([[11, 12, 10, 9, 8, 7, 6, 5, 4, 1, 2, 3], [10, 8, 9, 11, 7, 6, 5, 4, 2, 3, 1], [9, 10, 8, 7, 6, 5, 3, 2, 1, 4], [8, 7, 6, 4, 9, 3, 2, 1, 5], [7, 6, 5, 8, 4, 2, 1, 3], [6, 5, 7, 3, 2, 1, 4], [5, 3, 2, 6, 1, 4], [4, 2, 3, 1, 5], [2, 4, 1, 5, 3], [3, 1, 4, 2], [1]] : List (List ℕ)).getD i []).getD j 0 ≠ (([[11, 12, 10, 9, 8, 7, 6, 5, 4, 1, 2, 3], [10, 8, 9, 11, 7, 6, 5, 4, 2, 3, 1], [9, 10, 8, 7, 6, 5, 3, 2, 1, 4], [8, 7, 6, 4, 9, 3, 2, 1, 5], [7, 6, 5, 8, 4, 2, 1, 3], [6, 5, 7, 3, 2, 1, 4], [5, 3, 2, 6, 1, 4], [4, 2, 3, 1, 5], [2, 4, 1, 5, 3], [3, 1, 4, 2], [1]] : List (List ℕ)).getD i' []).getD j 0 := by decide


theorem ch14S (S : ℕ → ℕ → ℕ) (hS : ∀ m L, S m L = if m % 2 = 0 ∧ L = m then 0 else if m % 2 = 1 ∧ L = m then 1 else if m % 2 = 1 ∧ L + 1 = m then 2 else if L % 2 = 0 then 3 else 4) (m L : ℕ) :
    S m L < 5 ∧ ((S m L = 0 ∧ m % 2 = 0 ∧ L = m) ∨ (S m L = 1 ∧ m % 2 = 1 ∧ L = m) ∨
      (S m L = 2 ∧ m % 2 = 1 ∧ L + 1 = m) ∨
      (S m L = 3 ∧ L ≠ m ∧ ¬(m % 2 = 1 ∧ L + 1 = m) ∧ L % 2 = 0) ∨
      (S m L = 4 ∧ L ≠ m ∧ ¬(m % 2 = 1 ∧ L + 1 = m) ∧ L % 2 = 1)) := by
  rw [hS]
  split_ifs <;> omega

theorem ch14FH : ∀ s < 5, ∀ j < 5, (([[0, 1, 3, 2, 4], [0, 4, 1, 2, 3], [0, 1, 3, 2, 4], [2, 0, 3, 1, 4], [0, 4, 1, 3, 2]] : List (List ℕ)).getD s []).getD j 0 ≤ 4 ∧ j ≤ (([[0, 1, 3, 2, 4], [0, 4, 1, 2, 3], [0, 1, 3, 2, 4], [2, 0, 3, 1, 4], [0, 4, 1, 3, 2]] : List (List ℕ)).getD s []).getD j 0 + 2 ∧
    (s < 2 → j ≤ (([[0, 1, 3, 2, 4], [0, 4, 1, 2, 3], [0, 1, 3, 2, 4], [2, 0, 3, 1, 4], [0, 4, 1, 3, 2]] : List (List ℕ)).getD s []).getD j 0 + 1) := by decide

theorem ch14FHi : ∀ s < 5, ∀ j < 5, ∀ j' < 5, (([[0, 1, 3, 2, 4], [0, 4, 1, 2, 3], [0, 1, 3, 2, 4], [2, 0, 3, 1, 4], [0, 4, 1, 3, 2]] : List (List ℕ)).getD s []).getD j 0 = (([[0, 1, 3, 2, 4], [0, 4, 1, 2, 3], [0, 1, 3, 2, 4], [2, 0, 3, 1, 4], [0, 4, 1, 3, 2]] : List (List ℕ)).getD s []).getD j' 0 → j = j' := by decide

theorem ch14FT : ∀ s < 5, ∀ r < 5, 1 ≤ (([[5, 4, 2, 3, 1], [3, 5, 4, 2, 1], [5, 4, 1, 2, 3], [5, 4, 1, 2, 3], [3, 2, 5, 4, 1]] : List (List ℕ)).getD s []).getD r 0 ∧ (([[5, 4, 2, 3, 1], [3, 5, 4, 2, 1], [5, 4, 1, 2, 3], [5, 4, 1, 2, 3], [3, 2, 5, 4, 1]] : List (List ℕ)).getD s []).getD r 0 ≤ 5 ∧ (([[5, 4, 2, 3, 1], [3, 5, 4, 2, 1], [5, 4, 1, 2, 3], [5, 4, 1, 2, 3], [3, 2, 5, 4, 1]] : List (List ℕ)).getD s []).getD r 0 + r ≤ 7 ∧
    (s < 2 → (([[5, 4, 2, 3, 1], [3, 5, 4, 2, 1], [5, 4, 1, 2, 3], [5, 4, 1, 2, 3], [3, 2, 5, 4, 1]] : List (List ℕ)).getD s []).getD r 0 + r ≤ 6) := by decide

theorem ch14FTi : ∀ s < 5, ∀ r < 5, ∀ r' < 5, (([[5, 4, 2, 3, 1], [3, 5, 4, 2, 1], [5, 4, 1, 2, 3], [5, 4, 1, 2, 3], [3, 2, 5, 4, 1]] : List (List ℕ)).getD s []).getD r 0 = (([[5, 4, 2, 3, 1], [3, 5, 4, 2, 1], [5, 4, 1, 2, 3], [5, 4, 1, 2, 3], [3, 2, 5, 4, 1]] : List (List ℕ)).getD s []).getD r' 0 → r = r' := by decide

theorem ch14HH_0_3 : ∀ d < 5, (d = 2 ∨ d = 4) → ∀ j < 5, (([[0, 1, 3, 2, 4], [0, 4, 1, 2, 3], [0, 1, 3, 2, 4], [2, 0, 3, 1, 4], [0, 4, 1, 3, 2]] : List (List ℕ)).getD 0 []).getD j 0 ≠ (([[0, 1, 3, 2, 4], [0, 4, 1, 2, 3], [0, 1, 3, 2, 4], [2, 0, 3, 1, 4], [0, 4, 1, 3, 2]] : List (List ℕ)).getD 3 []).getD j 0 + d := by decide

theorem ch14TT_0_3 : ∀ d < 5, (d = 2 ∨ d = 4) → ∀ r < 5, ∀ r' < 5, r' = r + d → (([[5, 4, 2, 3, 1], [3, 5, 4, 2, 1], [5, 4, 1, 2, 3], [5, 4, 1, 2, 3], [3, 2, 5, 4, 1]] : List (List ℕ)).getD 0 []).getD r 0 ≠ (([[5, 4, 2, 3, 1], [3, 5, 4, 2, 1], [5, 4, 1, 2, 3], [5, 4, 1, 2, 3], [3, 2, 5, 4, 1]] : List (List ℕ)).getD 3 []).getD r' 0 := by
  decide

theorem ch14HH_0_4 : ∀ d < 5, (d = 1 ∨ d = 3) → ∀ j < 5, (([[0, 1, 3, 2, 4], [0, 4, 1, 2, 3], [0, 1, 3, 2, 4], [2, 0, 3, 1, 4], [0, 4, 1, 3, 2]] : List (List ℕ)).getD 0 []).getD j 0 ≠ (([[0, 1, 3, 2, 4], [0, 4, 1, 2, 3], [0, 1, 3, 2, 4], [2, 0, 3, 1, 4], [0, 4, 1, 3, 2]] : List (List ℕ)).getD 4 []).getD j 0 + d := by decide

theorem ch14TT_0_4 : ∀ d < 5, (d = 1 ∨ d = 3) → ∀ r < 5, ∀ r' < 5, r' = r + d → (([[5, 4, 2, 3, 1], [3, 5, 4, 2, 1], [5, 4, 1, 2, 3], [5, 4, 1, 2, 3], [3, 2, 5, 4, 1]] : List (List ℕ)).getD 0 []).getD r 0 ≠ (([[5, 4, 2, 3, 1], [3, 5, 4, 2, 1], [5, 4, 1, 2, 3], [5, 4, 1, 2, 3], [3, 2, 5, 4, 1]] : List (List ℕ)).getD 4 []).getD r' 0 := by
  decide

theorem ch14HH_1_2 : ∀ d < 5, (d = 1) → ∀ j < 5, (([[0, 1, 3, 2, 4], [0, 4, 1, 2, 3], [0, 1, 3, 2, 4], [2, 0, 3, 1, 4], [0, 4, 1, 3, 2]] : List (List ℕ)).getD 1 []).getD j 0 ≠ (([[0, 1, 3, 2, 4], [0, 4, 1, 2, 3], [0, 1, 3, 2, 4], [2, 0, 3, 1, 4], [0, 4, 1, 3, 2]] : List (List ℕ)).getD 2 []).getD j 0 + d := by decide

theorem ch14TT_1_2 : ∀ d < 5, (d = 1) → ∀ r < 5, ∀ r' < 5, r' = r + d → (([[5, 4, 2, 3, 1], [3, 5, 4, 2, 1], [5, 4, 1, 2, 3], [5, 4, 1, 2, 3], [3, 2, 5, 4, 1]] : List (List ℕ)).getD 1 []).getD r 0 ≠ (([[5, 4, 2, 3, 1], [3, 5, 4, 2, 1], [5, 4, 1, 2, 3], [5, 4, 1, 2, 3], [3, 2, 5, 4, 1]] : List (List ℕ)).getD 2 []).getD r' 0 := by
  decide

theorem ch14HH_1_3 : ∀ d < 5, (d = 3) → ∀ j < 5, (([[0, 1, 3, 2, 4], [0, 4, 1, 2, 3], [0, 1, 3, 2, 4], [2, 0, 3, 1, 4], [0, 4, 1, 3, 2]] : List (List ℕ)).getD 1 []).getD j 0 ≠ (([[0, 1, 3, 2, 4], [0, 4, 1, 2, 3], [0, 1, 3, 2, 4], [2, 0, 3, 1, 4], [0, 4, 1, 3, 2]] : List (List ℕ)).getD 3 []).getD j 0 + d := by decide

theorem ch14TT_1_3 : ∀ d < 5, (d = 3) → ∀ r < 5, ∀ r' < 5, r' = r + d → (([[5, 4, 2, 3, 1], [3, 5, 4, 2, 1], [5, 4, 1, 2, 3], [5, 4, 1, 2, 3], [3, 2, 5, 4, 1]] : List (List ℕ)).getD 1 []).getD r 0 ≠ (([[5, 4, 2, 3, 1], [3, 5, 4, 2, 1], [5, 4, 1, 2, 3], [5, 4, 1, 2, 3], [3, 2, 5, 4, 1]] : List (List ℕ)).getD 3 []).getD r' 0 := by
  decide

theorem ch14HH_1_4 : ∀ d < 5, (d = 2 ∨ d = 4) → ∀ j < 5, (([[0, 1, 3, 2, 4], [0, 4, 1, 2, 3], [0, 1, 3, 2, 4], [2, 0, 3, 1, 4], [0, 4, 1, 3, 2]] : List (List ℕ)).getD 1 []).getD j 0 ≠ (([[0, 1, 3, 2, 4], [0, 4, 1, 2, 3], [0, 1, 3, 2, 4], [2, 0, 3, 1, 4], [0, 4, 1, 3, 2]] : List (List ℕ)).getD 4 []).getD j 0 + d := by decide

theorem ch14TT_1_4 : ∀ d < 5, (d = 2 ∨ d = 4) → ∀ r < 5, ∀ r' < 5, r' = r + d → (([[5, 4, 2, 3, 1], [3, 5, 4, 2, 1], [5, 4, 1, 2, 3], [5, 4, 1, 2, 3], [3, 2, 5, 4, 1]] : List (List ℕ)).getD 1 []).getD r 0 ≠ (([[5, 4, 2, 3, 1], [3, 5, 4, 2, 1], [5, 4, 1, 2, 3], [5, 4, 1, 2, 3], [3, 2, 5, 4, 1]] : List (List ℕ)).getD 4 []).getD r' 0 := by
  decide

theorem ch14HH_2_3 : ∀ d < 5, (d = 2 ∨ d = 4) → ∀ j < 5, (([[0, 1, 3, 2, 4], [0, 4, 1, 2, 3], [0, 1, 3, 2, 4], [2, 0, 3, 1, 4], [0, 4, 1, 3, 2]] : List (List ℕ)).getD 2 []).getD j 0 ≠ (([[0, 1, 3, 2, 4], [0, 4, 1, 2, 3], [0, 1, 3, 2, 4], [2, 0, 3, 1, 4], [0, 4, 1, 3, 2]] : List (List ℕ)).getD 3 []).getD j 0 + d := by decide

theorem ch14TT_2_3 : ∀ d < 5, (d = 2 ∨ d = 4) → ∀ r < 5, ∀ r' < 5, r' = r + d → (([[5, 4, 2, 3, 1], [3, 5, 4, 2, 1], [5, 4, 1, 2, 3], [5, 4, 1, 2, 3], [3, 2, 5, 4, 1]] : List (List ℕ)).getD 2 []).getD r 0 ≠ (([[5, 4, 2, 3, 1], [3, 5, 4, 2, 1], [5, 4, 1, 2, 3], [5, 4, 1, 2, 3], [3, 2, 5, 4, 1]] : List (List ℕ)).getD 3 []).getD r' 0 := by
  decide

theorem ch14HH_2_4 : ∀ d < 5, (d = 1 ∨ d = 3) → ∀ j < 5, (([[0, 1, 3, 2, 4], [0, 4, 1, 2, 3], [0, 1, 3, 2, 4], [2, 0, 3, 1, 4], [0, 4, 1, 3, 2]] : List (List ℕ)).getD 2 []).getD j 0 ≠ (([[0, 1, 3, 2, 4], [0, 4, 1, 2, 3], [0, 1, 3, 2, 4], [2, 0, 3, 1, 4], [0, 4, 1, 3, 2]] : List (List ℕ)).getD 4 []).getD j 0 + d := by decide

theorem ch14TT_2_4 : ∀ d < 5, (d = 1 ∨ d = 3) → ∀ r < 5, ∀ r' < 5, r' = r + d → (([[5, 4, 2, 3, 1], [3, 5, 4, 2, 1], [5, 4, 1, 2, 3], [5, 4, 1, 2, 3], [3, 2, 5, 4, 1]] : List (List ℕ)).getD 2 []).getD r 0 ≠ (([[5, 4, 2, 3, 1], [3, 5, 4, 2, 1], [5, 4, 1, 2, 3], [5, 4, 1, 2, 3], [3, 2, 5, 4, 1]] : List (List ℕ)).getD 4 []).getD r' 0 := by
  decide

theorem ch14HH_3_3 : ∀ d < 5, (d = 2 ∨ d = 4) → ∀ j < 5, (([[0, 1, 3, 2, 4], [0, 4, 1, 2, 3], [0, 1, 3, 2, 4], [2, 0, 3, 1, 4], [0, 4, 1, 3, 2]] : List (List ℕ)).getD 3 []).getD j 0 ≠ (([[0, 1, 3, 2, 4], [0, 4, 1, 2, 3], [0, 1, 3, 2, 4], [2, 0, 3, 1, 4], [0, 4, 1, 3, 2]] : List (List ℕ)).getD 3 []).getD j 0 + d := by decide

theorem ch14TT_3_3 : ∀ d < 5, (d = 2 ∨ d = 4) → ∀ r < 5, ∀ r' < 5, r' = r + d → (([[5, 4, 2, 3, 1], [3, 5, 4, 2, 1], [5, 4, 1, 2, 3], [5, 4, 1, 2, 3], [3, 2, 5, 4, 1]] : List (List ℕ)).getD 3 []).getD r 0 ≠ (([[5, 4, 2, 3, 1], [3, 5, 4, 2, 1], [5, 4, 1, 2, 3], [5, 4, 1, 2, 3], [3, 2, 5, 4, 1]] : List (List ℕ)).getD 3 []).getD r' 0 := by
  decide

theorem ch14HH_3_4 : ∀ d < 5, (d = 1 ∨ d = 3) → ∀ j < 5, (([[0, 1, 3, 2, 4], [0, 4, 1, 2, 3], [0, 1, 3, 2, 4], [2, 0, 3, 1, 4], [0, 4, 1, 3, 2]] : List (List ℕ)).getD 3 []).getD j 0 ≠ (([[0, 1, 3, 2, 4], [0, 4, 1, 2, 3], [0, 1, 3, 2, 4], [2, 0, 3, 1, 4], [0, 4, 1, 3, 2]] : List (List ℕ)).getD 4 []).getD j 0 + d := by decide

theorem ch14TT_3_4 : ∀ d < 5, (d = 1 ∨ d = 3) → ∀ r < 5, ∀ r' < 5, r' = r + d → (([[5, 4, 2, 3, 1], [3, 5, 4, 2, 1], [5, 4, 1, 2, 3], [5, 4, 1, 2, 3], [3, 2, 5, 4, 1]] : List (List ℕ)).getD 3 []).getD r 0 ≠ (([[5, 4, 2, 3, 1], [3, 5, 4, 2, 1], [5, 4, 1, 2, 3], [5, 4, 1, 2, 3], [3, 2, 5, 4, 1]] : List (List ℕ)).getD 4 []).getD r' 0 := by
  decide

theorem ch14HH_4_3 : ∀ d < 5, (d = 1 ∨ d = 3) → ∀ j < 5, (([[0, 1, 3, 2, 4], [0, 4, 1, 2, 3], [0, 1, 3, 2, 4], [2, 0, 3, 1, 4], [0, 4, 1, 3, 2]] : List (List ℕ)).getD 4 []).getD j 0 ≠ (([[0, 1, 3, 2, 4], [0, 4, 1, 2, 3], [0, 1, 3, 2, 4], [2, 0, 3, 1, 4], [0, 4, 1, 3, 2]] : List (List ℕ)).getD 3 []).getD j 0 + d := by decide

theorem ch14TT_4_3 : ∀ d < 5, (d = 1 ∨ d = 3) → ∀ r < 5, ∀ r' < 5, r' = r + d → (([[5, 4, 2, 3, 1], [3, 5, 4, 2, 1], [5, 4, 1, 2, 3], [5, 4, 1, 2, 3], [3, 2, 5, 4, 1]] : List (List ℕ)).getD 4 []).getD r 0 ≠ (([[5, 4, 2, 3, 1], [3, 5, 4, 2, 1], [5, 4, 1, 2, 3], [5, 4, 1, 2, 3], [3, 2, 5, 4, 1]] : List (List ℕ)).getD 3 []).getD r' 0 := by
  decide

theorem ch14HH_4_4 : ∀ d < 5, (d = 2 ∨ d = 4) → ∀ j < 5, (([[0, 1, 3, 2, 4], [0, 4, 1, 2, 3], [0, 1, 3, 2, 4], [2, 0, 3, 1, 4], [0, 4, 1, 3, 2]] : List (List ℕ)).getD 4 []).getD j 0 ≠ (([[0, 1, 3, 2, 4], [0, 4, 1, 2, 3], [0, 1, 3, 2, 4], [2, 0, 3, 1, 4], [0, 4, 1, 3, 2]] : List (List ℕ)).getD 4 []).getD j 0 + d := by decide

theorem ch14TT_4_4 : ∀ d < 5, (d = 2 ∨ d = 4) → ∀ r < 5, ∀ r' < 5, r' = r + d → (([[5, 4, 2, 3, 1], [3, 5, 4, 2, 1], [5, 4, 1, 2, 3], [5, 4, 1, 2, 3], [3, 2, 5, 4, 1]] : List (List ℕ)).getD 4 []).getD r 0 ≠ (([[5, 4, 2, 3, 1], [3, 5, 4, 2, 1], [5, 4, 1, 2, 3], [5, 4, 1, 2, 3], [3, 2, 5, 4, 1]] : List (List ℕ)).getD 4 []).getD r' 0 := by
  decide

set_option synthInstance.maxHeartbeats 400000 in
set_option synthInstance.maxSize 2048 in
theorem ch14F4 : ∀ s < 5, ∀ L < 17, 13 ≤ L → (s = 0 ∨ s = 2 ∨ s = 3 → L % 2 = 0) →
    (s = 1 ∨ s = 4 → L % 2 = 1) → (s < 2 → 14 ≤ L) →
    ∀ i < 11, ∀ j < ([12, 11, 10, 9, 8, 7, 6, 5, 5, 4, 1] : List ℕ).getD i 0, (if j < 5 then L - (([[0, 1, 3, 2, 4], [0, 4, 1, 2, 3], [0, 1, 3, 2, 4], [2, 0, 3, 1, 4], [0, 4, 1, 3, 2]] : List (List ℕ)).getD s []).getD j 0 else if L ≤ j + 5 then (([[5, 4, 2, 3, 1], [3, 5, 4, 2, 1], [5, 4, 1, 2, 3], [5, 4, 1, 2, 3], [3, 2, 5, 4, 1]] : List (List ℕ)).getD s []).getD (j + 5 - L) 0 else L - j) ≠ (([[11, 12, 10, 9, 8, 7, 6, 5, 4, 1, 2, 3], [10, 8, 9, 11, 7, 6, 5, 4, 2, 3, 1], [9, 10, 8, 7, 6, 5, 3, 2, 1, 4], [8, 7, 6, 4, 9, 3, 2, 1, 5], [7, 6, 5, 8, 4, 2, 1, 3], [6, 5, 7, 3, 2, 1, 4], [5, 3, 2, 6, 1, 4], [4, 2, 3, 1, 5], [2, 4, 1, 5, 3], [3, 1, 4, 2], [1]] : List (List ℕ)).getD i []).getD j 0 := by decide

theorem ch14TLb : ∀ i < 11, ([12, 11, 10, 9, 8, 7, 6, 5, 5, 4, 1] : List ℕ).getD i 0 ≤ 12 := by decide

theorem ch14P1 (S : ℕ → ℕ → ℕ) (hS : ∀ m L, S m L = if m % 2 = 0 ∧ L = m then 0 else if m % 2 = 1 ∧ L = m then 1 else if m % 2 = 1 ∧ L + 1 = m then 2 else if L % 2 = 0 then 3 else 4)
    (E : ℕ → ℕ → ℕ → ℕ) (hE : ∀ m L j, E m L j = if j < 5 then L - (([[0, 1, 3, 2, 4], [0, 4, 1, 2, 3], [0, 1, 3, 2, 4], [2, 0, 3, 1, 4], [0, 4, 1, 3, 2]] : List (List ℕ)).getD (S m L) []).getD j 0 else if L ≤ j + 5 then (([[5, 4, 2, 3, 1], [3, 5, 4, 2, 1], [5, 4, 1, 2, 3], [5, 4, 1, 2, 3], [3, 2, 5, 4, 1]] : List (List ℕ)).getD (S m L) []).getD (j + 5 - L) 0 else L - j)
    (m L j : ℕ) (hm : 14 ≤ m) (hL : 13 ≤ L) (hLm : L ≤ m) (hj : j < L) :
    1 ≤ E m L j ∧ E m L j ≤ L ∧ E m L j + j ≤ m + 1 := by
  obtain ⟨hs, hsh⟩ := ch14S S hS m L
  have f1 : j < 5 → _ := fun h => ch14FH _ hs j h
  have f2 : j + 5 - L < 5 → _ := fun h => ch14FT _ hs (j + 5 - L) h
  rw [hE]
  split_ifs <;> omega

theorem ch14P2 (S : ℕ → ℕ → ℕ) (hS : ∀ m L, S m L = if m % 2 = 0 ∧ L = m then 0 else if m % 2 = 1 ∧ L = m then 1 else if m % 2 = 1 ∧ L + 1 = m then 2 else if L % 2 = 0 then 3 else 4)
    (E : ℕ → ℕ → ℕ → ℕ) (hE : ∀ m L j, E m L j = if j < 5 then L - (([[0, 1, 3, 2, 4], [0, 4, 1, 2, 3], [0, 1, 3, 2, 4], [2, 0, 3, 1, 4], [0, 4, 1, 3, 2]] : List (List ℕ)).getD (S m L) []).getD j 0 else if L ≤ j + 5 then (([[5, 4, 2, 3, 1], [3, 5, 4, 2, 1], [5, 4, 1, 2, 3], [5, 4, 1, 2, 3], [3, 2, 5, 4, 1]] : List (List ℕ)).getD (S m L) []).getD (j + 5 - L) 0 else L - j)
    (m L j j' : ℕ) (hm : 14 ≤ m) (hL : 13 ≤ L) (hLm : L ≤ m) (hj : j < L) (hj' : j' < L)
    (h0 : E m L j = E m L j') : j = j' := by
  obtain ⟨hs, hsh⟩ := ch14S S hS m L
  have f1 : j < 5 → _ := fun h => ch14FH _ hs j h
  have f2 : j + 5 - L < 5 → _ := fun h => ch14FT _ hs (j + 5 - L) h
  have f1' : j' < 5 → _ := fun h => ch14FH _ hs j' h
  have f2' : j' + 5 - L < 5 → _ := fun h => ch14FT _ hs (j' + 5 - L) h
  have g1 : j < 5 → j' < 5 → _ := fun h h' => ch14FHi _ hs j h j' h'
  have g2 : j + 5 - L < 5 → j' + 5 - L < 5 → _ := fun h h' => ch14FTi _ hs (j + 5 - L) h (j' + 5 - L) h'
  revert h0
  rw [hE, hE]
  split_ifs <;> omega

set_option maxHeartbeats 1000000 in
theorem ch14P3 (S : ℕ → ℕ → ℕ) (hS : ∀ m L, S m L = if m % 2 = 0 ∧ L = m then 0 else if m % 2 = 1 ∧ L = m then 1 else if m % 2 = 1 ∧ L + 1 = m then 2 else if L % 2 = 0 then 3 else 4)
    (E : ℕ → ℕ → ℕ → ℕ) (hE : ∀ m L j, E m L j = if j < 5 then L - (([[0, 1, 3, 2, 4], [0, 4, 1, 2, 3], [0, 1, 3, 2, 4], [2, 0, 3, 1, 4], [0, 4, 1, 3, 2]] : List (List ℕ)).getD (S m L) []).getD j 0 else if L ≤ j + 5 then (([[5, 4, 2, 3, 1], [3, 5, 4, 2, 1], [5, 4, 1, 2, 3], [5, 4, 1, 2, 3], [3, 2, 5, 4, 1]] : List (List ℕ)).getD (S m L) []).getD (j + 5 - L) 0 else L - j)
    (m L L' j : ℕ) (hm : 14 ≤ m) (hL : 13 ≤ L') (hLL : L' < L) (hLm : L ≤ m) (hj : j < L') :
    E m L j ≠ E m L' j := by
  obtain ⟨-, hsh⟩ := ch14S S hS m L
  obtain ⟨-, hsh'⟩ := ch14S S hS m L'
  rcases hsh with h | h | h | h | h <;> rcases hsh' with h' | h' | h' | h' | h'
  · omega
  · omega
  · omega
  · have f1 : j < 5 → _ := fun h => ch14FH 0 (by norm_num) j h
    have f2 : j + 5 - L < 5 → _ := fun h => ch14FT 0 (by norm_num) (j + 5 - L) h
    have f1' : j < 5 → _ := fun h => ch14FH 3 (by norm_num) j h
    have f2' : j + 5 - L' < 5 → _ := fun h => ch14FT 3 (by norm_num) (j + 5 - L') h
    have g1 : L - L' < 5 → _ → j < 5 → _ := fun x y z => ch14HH_0_3 (L - L') x y j z
    have g2 : L - L' < 5 → _ → j + 5 - L < 5 → j + 5 - L' < 5 →
        j + 5 - L' = j + 5 - L + (L - L') → _ :=
      fun x y z w v => ch14TT_0_3 (L - L') x y (j + 5 - L) z (j + 5 - L') w v
    rw [hE, hE, h.1, h'.1]
    split_ifs <;> omega
  · have f1 : j < 5 → _ := fun h => ch14FH 0 (by norm_num) j h
    have f2 : j + 5 - L < 5 → _ := fun h => ch14FT 0 (by norm_num) (j + 5 - L) h
    have f1' : j < 5 → _ := fun h => ch14FH 4 (by norm_num) j h
    have f2' : j + 5 - L' < 5 → _ := fun h => ch14FT 4 (by norm_num) (j + 5 - L') h
    have g1 : L - L' < 5 → _ → j < 5 → _ := fun x y z => ch14HH_0_4 (L - L') x y j z
    have g2 : L - L' < 5 → _ → j + 5 - L < 5 → j + 5 - L' < 5 →
        j + 5 - L' = j + 5 - L + (L - L') → _ :=
      fun x y z w v => ch14TT_0_4 (L - L') x y (j + 5 - L) z (j + 5 - L') w v
    rw [hE, hE, h.1, h'.1]
    split_ifs <;> omega
  · omega
  · omega
  · have f1 : j < 5 → _ := fun h => ch14FH 1 (by norm_num) j h
    have f2 : j + 5 - L < 5 → _ := fun h => ch14FT 1 (by norm_num) (j + 5 - L) h
    have f1' : j < 5 → _ := fun h => ch14FH 2 (by norm_num) j h
    have f2' : j + 5 - L' < 5 → _ := fun h => ch14FT 2 (by norm_num) (j + 5 - L') h
    have g1 : L - L' < 5 → _ → j < 5 → _ := fun x y z => ch14HH_1_2 (L - L') x y j z
    have g2 : L - L' < 5 → _ → j + 5 - L < 5 → j + 5 - L' < 5 →
        j + 5 - L' = j + 5 - L + (L - L') → _ :=
      fun x y z w v => ch14TT_1_2 (L - L') x y (j + 5 - L) z (j + 5 - L') w v
    rw [hE, hE, h.1, h'.1]
    split_ifs <;> omega
  · have f1 : j < 5 → _ := fun h => ch14FH 1 (by norm_num) j h
    have f2 : j + 5 - L < 5 → _ := fun h => ch14FT 1 (by norm_num) (j + 5 - L) h
    have f1' : j < 5 → _ := fun h => ch14FH 3 (by norm_num) j h
    have f2' : j + 5 - L' < 5 → _ := fun h => ch14FT 3 (by norm_num) (j + 5 - L') h
    have g1 : L - L' < 5 → _ → j < 5 → _ := fun x y z => ch14HH_1_3 (L - L') x y j z
    have g2 : L - L' < 5 → _ → j + 5 - L < 5 → j + 5 - L' < 5 →
        j + 5 - L' = j + 5 - L + (L - L') → _ :=
      fun x y z w v => ch14TT_1_3 (L - L') x y (j + 5 - L) z (j + 5 - L') w v
    rw [hE, hE, h.1, h'.1]
    split_ifs <;> omega
  · have f1 : j < 5 → _ := fun h => ch14FH 1 (by norm_num) j h
    have f2 : j + 5 - L < 5 → _ := fun h => ch14FT 1 (by norm_num) (j + 5 - L) h
    have f1' : j < 5 → _ := fun h => ch14FH 4 (by norm_num) j h
    have f2' : j + 5 - L' < 5 → _ := fun h => ch14FT 4 (by norm_num) (j + 5 - L') h
    have g1 : L - L' < 5 → _ → j < 5 → _ := fun x y z => ch14HH_1_4 (L - L') x y j z
    have g2 : L - L' < 5 → _ → j + 5 - L < 5 → j + 5 - L' < 5 →
        j + 5 - L' = j + 5 - L + (L - L') → _ :=
      fun x y z w v => ch14TT_1_4 (L - L') x y (j + 5 - L) z (j + 5 - L') w v
    rw [hE, hE, h.1, h'.1]
    split_ifs <;> omega
  · omega
  · omega
  · omega
  · have f1 : j < 5 → _ := fun h => ch14FH 2 (by norm_num) j h
    have f2 : j + 5 - L < 5 → _ := fun h => ch14FT 2 (by norm_num) (j + 5 - L) h
    have f1' : j < 5 → _ := fun h => ch14FH 3 (by norm_num) j h
    have f2' : j + 5 - L' < 5 → _ := fun h => ch14FT 3 (by norm_num) (j + 5 - L') h
    have g1 : L - L' < 5 → _ → j < 5 → _ := fun x y z => ch14HH_2_3 (L - L') x y j z
    have g2 : L - L' < 5 → _ → j + 5 - L < 5 → j + 5 - L' < 5 →
        j + 5 - L' = j + 5 - L + (L - L') → _ :=
      fun x y z w v => ch14TT_2_3 (L - L') x y (j + 5 - L) z (j + 5 - L') w v
    rw [hE, hE, h.1, h'.1]
    split_ifs <;> omega
  · have f1 : j < 5 → _ := fun h => ch14FH 2 (by norm_num) j h
    have f2 : j + 5 - L < 5 → _ := fun h => ch14FT 2 (by norm_num) (j + 5 - L) h
    have f1' : j < 5 → _ := fun h => ch14FH 4 (by norm_num) j h
    have f2' : j + 5 - L' < 5 → _ := fun h => ch14FT 4 (by norm_num) (j + 5 - L') h
    have g1 : L - L' < 5 → _ → j < 5 → _ := fun x y z => ch14HH_2_4 (L - L') x y j z
    have g2 : L - L' < 5 → _ → j + 5 - L < 5 → j + 5 - L' < 5 →
        j + 5 - L' = j + 5 - L + (L - L') → _ :=
      fun x y z w v => ch14TT_2_4 (L - L') x y (j + 5 - L) z (j + 5 - L') w v
    rw [hE, hE, h.1, h'.1]
    split_ifs <;> omega
  · omega
  · omega
  · omega
  · have f1 : j < 5 → _ := fun h => ch14FH 3 (by norm_num) j h
    have f2 : j + 5 - L < 5 → _ := fun h => ch14FT 3 (by norm_num) (j + 5 - L) h
    have f1' : j < 5 → _ := fun h => ch14FH 3 (by norm_num) j h
    have f2' : j + 5 - L' < 5 → _ := fun h => ch14FT 3 (by norm_num) (j + 5 - L') h
    have g1 : L - L' < 5 → _ → j < 5 → _ := fun x y z => ch14HH_3_3 (L - L') x y j z
    have g2 : L - L' < 5 → _ → j + 5 - L < 5 → j + 5 - L' < 5 →
        j + 5 - L' = j + 5 - L + (L - L') → _ :=
      fun x y z w v => ch14TT_3_3 (L - L') x y (j + 5 - L) z (j + 5 - L') w v
    rw [hE, hE, h.1, h'.1]
    split_ifs <;> omega
  · have f1 : j < 5 → _ := fun h => ch14FH 3 (by norm_num) j h
    have f2 : j + 5 - L < 5 → _ := fun h => ch14FT 3 (by norm_num) (j + 5 - L) h
    have f1' : j < 5 → _ := fun h => ch14FH 4 (by norm_num) j h
    have f2' : j + 5 - L' < 5 → _ := fun h => ch14FT 4 (by norm_num) (j + 5 - L') h
    have g1 : L - L' < 5 → _ → j < 5 → _ := fun x y z => ch14HH_3_4 (L - L') x y j z
    have g2 : L - L' < 5 → _ → j + 5 - L < 5 → j + 5 - L' < 5 →
        j + 5 - L' = j + 5 - L + (L - L') → _ :=
      fun x y z w v => ch14TT_3_4 (L - L') x y (j + 5 - L) z (j + 5 - L') w v
    rw [hE, hE, h.1, h'.1]
    split_ifs <;> omega
  · omega
  · omega
  · omega
  · have f1 : j < 5 → _ := fun h => ch14FH 4 (by norm_num) j h
    have f2 : j + 5 - L < 5 → _ := fun h => ch14FT 4 (by norm_num) (j + 5 - L) h
    have f1' : j < 5 → _ := fun h => ch14FH 3 (by norm_num) j h
    have f2' : j + 5 - L' < 5 → _ := fun h => ch14FT 3 (by norm_num) (j + 5 - L') h
    have g1 : L - L' < 5 → _ → j < 5 → _ := fun x y z => ch14HH_4_3 (L - L') x y j z
    have g2 : L - L' < 5 → _ → j + 5 - L < 5 → j + 5 - L' < 5 →
        j + 5 - L' = j + 5 - L + (L - L') → _ :=
      fun x y z w v => ch14TT_4_3 (L - L') x y (j + 5 - L) z (j + 5 - L') w v
    rw [hE, hE, h.1, h'.1]
    split_ifs <;> omega
  · have f1 : j < 5 → _ := fun h => ch14FH 4 (by norm_num) j h
    have f2 : j + 5 - L < 5 → _ := fun h => ch14FT 4 (by norm_num) (j + 5 - L) h
    have f1' : j < 5 → _ := fun h => ch14FH 4 (by norm_num) j h
    have f2' : j + 5 - L' < 5 → _ := fun h => ch14FT 4 (by norm_num) (j + 5 - L') h
    have g1 : L - L' < 5 → _ → j < 5 → _ := fun x y z => ch14HH_4_4 (L - L') x y j z
    have g2 : L - L' < 5 → _ → j + 5 - L < 5 → j + 5 - L' < 5 →
        j + 5 - L' = j + 5 - L + (L - L') → _ :=
      fun x y z w v => ch14TT_4_4 (L - L') x y (j + 5 - L) z (j + 5 - L') w v
    rw [hE, hE, h.1, h'.1]
    split_ifs <;> omega

set_option maxHeartbeats 4000000 in
/-- The consecutive chain for `a = 5`, `lo = [1, 4]`: `1, 4, 5, 5, 6, 7, 8` are parts, `2, 3` are
not. First missing part `m + 1`; for `m ≤ 13` explicit tables, for `m ≥ 14` the period-2 rule
`E m L j` on the rows `L ≥ 13` above a fixed table for the rows `12, …, 6, 5, 5, 4, 1`. -/
theorem chain14_case {n : ℕ} (lam : Nat.Partition n) (ha : lam.parts.count 5 = 2)
    (hrest : ∀ b ≠ 5, lam.parts.count b ≤ 1) (m1 : 1 ∈ lam.parts) (n2 : 2 ∉ lam.parts)
    (n3 : 3 ∉ lam.parts) (m4 : 4 ∈ lam.parts) (m6 : 6 ∈ lam.parts) (m7 : 7 ∈ lam.parts)
    (m8 : 8 ∈ lam.parts) : IsLatin lam.parts := by
  classical
  obtain ⟨S, hS⟩ : ∃ S : ℕ → ℕ → ℕ, ∀ m L, S m L =
        if m % 2 = 0 ∧ L = m then 0 else if m % 2 = 1 ∧ L = m then 1 else if m % 2 = 1 ∧ L + 1 = m then 2 else if L % 2 = 0 then 3 else 4 :=
    ⟨_, fun _ _ => rfl⟩
  obtain ⟨E, hE⟩ : ∃ E : ℕ → ℕ → ℕ → ℕ, ∀ m L j, E m L j =
        if j < 5 then L - (([[0, 1, 3, 2, 4], [0, 4, 1, 2, 3], [0, 1, 3, 2, 4], [2, 0, 3, 1, 4], [0, 4, 1, 3, 2]] : List (List ℕ)).getD (S m L) []).getD j 0 else if L ≤ j + 5 then (([[5, 4, 2, 3, 1], [3, 5, 4, 2, 1], [5, 4, 1, 2, 3], [5, 4, 1, 2, 3], [3, 2, 5, 4, 1]] : List (List ℕ)).getD (S m L) []).getD (j + 5 - L) 0 else L - j :=
    ⟨_, fun _ _ _ => rfl⟩
  have hex : ∃ g, 9 ≤ g ∧ g ∉ lam.parts :=
    ⟨n + 9, by omega, fun h => by have := Nat.Partition.le_of_mem_parts h; omega⟩
  have hg9 : 9 ≤ Nat.find hex := (Nat.find_spec hex).1
  have hgn : Nat.find hex ∉ lam.parts := (Nat.find_spec hex).2
  have hmem : ∀ d, 6 ≤ d → d < Nat.find hex → d ∈ lam.parts := by
    intro d h6 hd
    by_contra hc
    by_cases h9 : 9 ≤ d
    · exact Nat.find_min hex hd ⟨h9, hc⟩
    · interval_cases d <;> contradiction
  obtain ⟨m, hgm⟩ : ∃ m, Nat.find hex = m + 1 := ⟨Nat.find hex - 1, by omega⟩
  rw [hgm] at hg9 hgn hmem
  have hm8 : 8 ≤ m := by omega
  have hcnt : ∀ d, d ≤ m + 1 → lam.parts.count d =
      if d = 5 then 2 else if d = 4 ∨ d = 1 ∨ (6 ≤ d ∧ d ≤ m) then 1 else 0 := by
    intro d hd
    by_cases d5 : d = 5
    · rw [if_pos d5, d5, ha]
    rw [if_neg d5]
    by_cases hc : d = 4 ∨ d = 1 ∨ (6 ≤ d ∧ d ≤ m)
    · rw [if_pos hc]
      rcases hc with h | h | h
      · rw [h]; exact le_antisymm (hrest 4 (by omega)) (one_le_count m4)
      · rw [h]; exact le_antisymm (hrest 1 (by omega)) (one_le_count m1)
      · exact le_antisymm (hrest d (by omega)) (one_le_count (hmem d h.1 (by omega)))
    rw [if_neg hc]
    apply Multiset.count_eq_zero.mpr
    intro hd'
    have := lam.parts_pos hd'
    rcases (show d = 2 ∨ d = 3 ∨ d = m + 1 by omega) with h | h | h
    · exact n2 (h ▸ hd')
    · exact n3 (h ▸ hd')
    · exact hgn (h ▸ hd')
  by_cases hsm : m ≤ 13
  · interval_cases m
    · refine finish lam 9 [8, 7, 6, 5, 5, 4, 1] [[8, 2, 7, 6, 5, 4, 3, 1], [6, 7, 3, 5, 4, 2, 1], [4, 6, 5, 3, 2, 1], [3, 5, 4, 2, 1], [5, 4, 2, 1, 3], [2, 3, 1, 4], [1]]
        (fun d hd => hrest d (by omega)) ?_ (by decide) (by decide) (by decide) (by decide)
        (by decide)
      intro d hd
      rw [hcnt d hd]
      interval_cases d <;> decide
    · refine finish lam 10 [9, 8, 7, 6, 5, 5, 4, 1] [[9, 2, 8, 7, 6, 5, 4, 3, 1], [7, 8, 1, 6, 5, 4, 3, 2], [5, 7, 6, 3, 4, 2, 1], [6, 4, 2, 5, 3, 1], [4, 3, 5, 1, 2], [3, 5, 4, 2, 1], [2, 1, 3, 4], [1]]
        (fun d hd => hrest d (by omega)) ?_ (by decide) (by decide) (by decide) (by decide)
        (by decide)
      intro d hd
      rw [hcnt d hd]
      interval_cases d <;> decide
    · refine finish lam 11 [10, 9, 8, 7, 6, 5, 5, 4, 1] [[6, 10, 9, 8, 7, 5, 3, 4, 2, 1], [9, 2, 8, 7, 6, 4, 5, 1, 3], [8, 7, 6, 4, 5, 3, 1, 2], [7, 5, 3, 6, 1, 2, 4], [2, 6, 4, 5, 3, 1], [5, 4, 1, 3, 2], [3, 1, 5, 2, 4], [4, 3, 2, 1], [1]]
        (fun d hd => hrest d (by omega)) ?_ (by decide) (by decide) (by decide) (by decide)
        (by decide)
      intro d hd
      rw [hcnt d hd]
      interval_cases d <;> decide
    · refine finish lam 12 [11, 10, 9, 8, 7, 6, 5, 5, 4, 1] [[11, 10, 8, 9, 7, 6, 5, 4, 1, 3, 2], [9, 7, 10, 8, 6, 2, 3, 5, 4, 1], [2, 9, 7, 6, 8, 5, 4, 1, 3], [8, 4, 6, 7, 5, 3, 1, 2], [7, 6, 5, 3, 4, 1, 2], [6, 2, 1, 5, 3, 4], [5, 1, 3, 4, 2], [3, 5, 4, 2, 1], [4, 3, 2, 1], [1]]
        (fun d hd => hrest d (by omega)) ?_ (by decide) (by decide) (by decide) (by decide)
        (by decide)
      intro d hd
      rw [hcnt d hd]
      interval_cases d <;> decide
    · refine finish lam 13 [12, 11, 10, 9, 8, 7, 6, 5, 5, 4, 1] [[12, 10, 11, 9, 8, 7, 6, 5, 2, 4, 3, 1], [11, 9, 8, 10, 7, 6, 3, 4, 5, 2, 1], [8, 7, 10, 6, 9, 2, 5, 1, 4, 3], [9, 6, 7, 8, 3, 5, 4, 2, 1], [7, 8, 6, 5, 4, 1, 2, 3], [6, 5, 3, 7, 2, 4, 1], [2, 1, 5, 4, 6, 3], [5, 3, 4, 2, 1], [4, 2, 1, 3, 5], [3, 4, 2, 1], [1]]
        (fun d hd => hrest d (by omega)) ?_ (by decide) (by decide) (by decide) (by decide)
        (by decide)
      intro d hd
      rw [hcnt d hd]
      interval_cases d <;> decide
    · refine finish lam 14 [13, 12, 11, 10, 9, 8, 7, 6, 5, 5, 4, 1] [[13, 12, 10, 11, 9, 8, 7, 6, 5, 4, 3, 2, 1], [12, 11, 8, 9, 10, 7, 6, 4, 3, 5, 2, 1], [10, 9, 11, 7, 8, 6, 5, 3, 2, 1, 4], [8, 7, 9, 10, 6, 5, 4, 2, 1, 3], [9, 8, 7, 6, 5, 3, 2, 1, 4], [2, 1, 6, 8, 7, 4, 3, 5], [7, 6, 5, 3, 4, 2, 1], [6, 5, 3, 4, 2, 1], [3, 4, 2, 5, 1], [5, 2, 4, 1, 3], [4, 3, 1, 2], [1]]
        (fun d hd => hrest d (by omega)) ?_ (by decide) (by decide) (by decide) (by decide)
        (by decide)
      intro d hd
      rw [hcnt d hd]
      interval_cases d <;> decide
  have hm14 : 14 ≤ m := by omega
  have hlen : ((List.range (m - 12)).map (fun k => m - k)).length = m - 12 := by simp
  have hnd : ((List.range (m - 12)).map (fun k => m - k)).Nodup := by
    apply List.Nodup.map_on _ List.nodup_range
    intro x hx y hy hxy
    rw [List.mem_range] at hx hy
    omega
  have hrc : ∀ d, ((List.range (m - 12)).map (fun k => m - k)).count d = if 13 ≤ d ∧ d ≤ m then 1 else 0 := by
    intro d
    rw [hnd.count]
    by_cases h : 13 ≤ d ∧ d ≤ m
    · rw [if_pos h, if_pos]
      exact List.mem_map.mpr ⟨m - d, List.mem_range.mpr (by omega), by omega⟩
    · rw [if_neg h, if_neg]
      intro hd
      obtain ⟨k, hk, hkd⟩ := List.mem_map.mp hd
      rw [List.mem_range] at hk
      omega
  have hTLc : ∀ d, ([12, 11, 10, 9, 8, 7, 6, 5, 5, 4, 1] : List ℕ).count d =
      if d = 5 then 2 else if (6 ≤ d ∧ d ≤ 12) ∨ d = 4 ∨ d = 1 then 1 else 0 := by
    intro d
    simp only [List.count_cons, List.count_nil, beq_iff_eq]
    split_ifs <;> omega
  have hBlen : (((List.range (m - 12)).map (fun k => m - k)) ++ ([12, 11, 10, 9, 8, 7, 6, 5, 5, 4, 1] : List ℕ)).length = m - 1 := by simp; omega
  have hBget : ∀ k, (((List.range (m - 12)).map (fun k => m - k)) ++ ([12, 11, 10, 9, 8, 7, 6, 5, 5, 4, 1] : List ℕ)).getD k 0 = if k < m - 12 then m - k else ([12, 11, 10, 9, 8, 7, 6, 5, 5, 4, 1] : List ℕ).getD (k - (m - 12)) 0 := by
    intro k
    by_cases hk : k < m - 12
    · rw [List.getD_append _ _ _ _ (by rw [hlen]; exact hk), if_pos hk,
        List.getD_eq_getElem _ _ (by rw [hlen]; exact hk)]
      simp
    · rw [List.getD_append_right _ _ _ _ (by rw [hlen]; omega), hlen, if_neg hk]
  refine finish_fun lam (m + 1) (((List.range (m - 12)).map (fun k => m - k)) ++ ([12, 11, 10, 9, 8, 7, 6, 5, 5, 4, 1] : List ℕ))
    (fun k j => if k < m - 12 then E m (m - k) j else (([[11, 12, 10, 9, 8, 7, 6, 5, 4, 1, 2, 3], [10, 8, 9, 11, 7, 6, 5, 4, 2, 3, 1], [9, 10, 8, 7, 6, 5, 3, 2, 1, 4], [8, 7, 6, 4, 9, 3, 2, 1, 5], [7, 6, 5, 8, 4, 2, 1, 3], [6, 5, 7, 3, 2, 1, 4], [5, 3, 2, 6, 1, 4], [4, 2, 3, 1, 5], [2, 4, 1, 5, 3], [3, 1, 4, 2], [1]] : List (List ℕ)).getD (k - (m - 12)) []).getD j 0)
    (fun d hd => hrest d (by omega)) ?_ ?_ ?_ ?_ ?_ ?_
  · intro d hd
    rw [hcnt d hd, List.count_append, hrc, hTLc]
    split_ifs <;> omega
  · intro d hd
    rcases List.mem_append.mp hd with h | h
    · obtain ⟨k, _, rfl⟩ := List.mem_map.mp h
      omega
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at h
      omega
  · rw [List.pairwise_append]
    refine ⟨List.pairwise_map.mpr (List.pairwise_lt_range.imp (fun h => by omega)), by decide, ?_⟩
    intro a ha' b hb
    obtain ⟨k, hk, rfl⟩ := List.mem_map.mp ha'
    rw [List.mem_range] at hk
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
    omega
  · intro k hk j hj
    rw [hBlen] at hk
    rw [hBget] at hj ⊢
    try dsimp only
    by_cases hk12 : k < m - 12
    · simp only [if_pos hk12] at hj ⊢
      exact ch14P1 S hS E hE m (m - k) j hm14 (by omega) (by omega) hj
    · simp only [if_neg hk12] at hj ⊢
      have := ch14T1 (k - (m - 12)) (by omega) j hj
      omega
  · intro k hk j hj j' hj' h
    rw [hBlen] at hk
    rw [hBget] at hj hj'
    try dsimp only at h
    by_cases hk12 : k < m - 12
    · simp only [if_pos hk12] at hj hj' h
      exact ch14P2 S hS E hE m (m - k) j j' hm14 (by omega) (by omega) hj hj' h
    · simp only [if_neg hk12] at hj hj' h
      exact ch14T2 (k - (m - 12)) (by omega) j hj j' hj' h
  · intro k hk k' hk' j hj hj'
    rw [hBlen] at hk
    rw [hBget] at hj hj'
    try dsimp only
    by_cases hk12 : k < m - 12
    · have hk12' : k' < m - 12 := by omega
      simp only [if_pos hk12, if_pos hk12'] at hj hj' ⊢
      exact (ch14P3 S hS E hE m (m - k') (m - k) j hm14 (by omega) (by omega) (by omega) hj).symm
    · simp only [if_neg hk12] at hj ⊢
      by_cases hk12' : k' < m - 12
      · simp only [if_pos hk12'] at hj' ⊢
        rw [hE]
        obtain ⟨hs, hsh⟩ := ch14S S hS m (m - k')
        have t1 := ch14T1 (k - (m - 12)) (by omega) j hj
        have tl := ch14TLb (k - (m - 12)) (by omega)
        by_cases hL16 : m - k' ≤ 16
        · exact (ch14F4 (S m (m - k')) hs (m - k') (by omega) (by omega)
            (by omega) (by omega) (by omega)
            (k - (m - 12)) (by omega) j hj).symm
        · by_cases hj5 : j < 5
          · rw [if_pos hj5]
            have := ch14FH _ hs j hj5
            omega
          · rw [if_neg hj5, if_neg (by omega)]
            omega
      · simp only [if_neg hk12'] at hj' ⊢
        exact ch14T3 (k - (m - 12)) (by omega) (k' - (m - 12)) (by omega) j hj hj'

/-- The case `a = 5` with `lo = [1, 4]`: `7, 8` are forced; without `6` the block `[5, 5, 4, 1]` is
filled with cell sums `≤ 6`, otherwise `chain14_case`. -/
theorem case_a5_lo14 (n : ℕ) (lam : Nat.Partition n)
    (ha : lam.parts.count 5 = 2)
    (hrest : ∀ b ≠ 5, lam.parts.count b ≤ 1)
    (hnf : ∀ v, 1 ≤ v → v < 5 → v ∈ lam.parts ∨ v + 5 ∈ lam.parts)
    (m1 : 1 ∈ lam.parts) (n2 : 2 ∉ lam.parts) (n3 : 3 ∉ lam.parts) (m4 : 4 ∈ lam.parts) :
    IsLatin lam.parts := by
  have m7 : 7 ∈ lam.parts := by
    rcases hnf 2 (by norm_num) (by norm_num) with h | h
    · exact absurd h n2
    · simpa using h
  have m8 : 8 ∈ lam.parts := by
    rcases hnf 3 (by norm_num) (by norm_num) with h | h
    · exact absurd h n3
    · simpa using h
  by_cases m6 : 6 ∈ lam.parts
  · exact chain14_case lam ha hrest m1 n2 n3 m4 m6 m7 m8
  · refine finish lam 6 [5, 5, 4, 1] [[2, 5, 4, 3, 1], [5, 4, 3, 1, 2], [4, 3, 1, 2], [1]]
      (fun d hd => hrest d (by omega)) ?_ (by decide) (by decide) (by decide) (by decide)
      (by decide)
    intro d hd
    interval_cases d
    · rw [Multiset.count_eq_zero.mpr (fun h => absurd (lam.parts_pos h) (by omega))]; decide
    · rw [le_antisymm (hrest 1 (by omega)) (one_le_count m1)]; decide
    · rw [Multiset.count_eq_zero.mpr n2]; decide
    · rw [Multiset.count_eq_zero.mpr n3]; decide
    · rw [le_antisymm (hrest 4 (by omega)) (one_le_count m4)]; decide
    · rw [ha]; decide
    · rw [Multiset.count_eq_zero.mpr m6]; decide

theorem ch13T1 : ∀ i < 11, ∀ j < ([12, 11, 10, 9, 8, 7, 6, 5, 5, 3, 1] : List ℕ).getD i 0,
    1 ≤ (([[10, 12, 8, 11, 9, 7, 6, 2, 5, 4, 1, 3], [11, 10, 7, 9, 8, 6, 1, 5, 4, 3, 2], [9, 8, 10, 6, 7, 4, 5, 3, 2, 1], [6, 7, 9, 8, 3, 5, 2, 4, 1], [8, 4, 5, 7, 6, 2, 3, 1], [7, 1, 6, 5, 2, 3, 4], [5, 6, 3, 2, 4, 1], [2, 5, 4, 3, 1], [4, 3, 2, 1, 5], [3, 2, 1], [1]] : List (List ℕ)).getD i []).getD j 0 ∧
    (([[10, 12, 8, 11, 9, 7, 6, 2, 5, 4, 1, 3], [11, 10, 7, 9, 8, 6, 1, 5, 4, 3, 2], [9, 8, 10, 6, 7, 4, 5, 3, 2, 1], [6, 7, 9, 8, 3, 5, 2, 4, 1], [8, 4, 5, 7, 6, 2, 3, 1], [7, 1, 6, 5, 2, 3, 4], [5, 6, 3, 2, 4, 1], [2, 5, 4, 3, 1], [4, 3, 2, 1, 5], [3, 2, 1], [1]] : List (List ℕ)).getD i []).getD j 0 ≤ ([12, 11, 10, 9, 8, 7, 6, 5, 5, 3, 1] : List ℕ).getD i 0 ∧
    (([[10, 12, 8, 11, 9, 7, 6, 2, 5, 4, 1, 3], [11, 10, 7, 9, 8, 6, 1, 5, 4, 3, 2], [9, 8, 10, 6, 7, 4, 5, 3, 2, 1], [6, 7, 9, 8, 3, 5, 2, 4, 1], [8, 4, 5, 7, 6, 2, 3, 1], [7, 1, 6, 5, 2, 3, 4], [5, 6, 3, 2, 4, 1], [2, 5, 4, 3, 1], [4, 3, 2, 1, 5], [3, 2, 1], [1]] : List (List ℕ)).getD i []).getD j 0 + j ≤ 14 := by decide

theorem ch13T2 : ∀ i < 11, ∀ j < ([12, 11, 10, 9, 8, 7, 6, 5, 5, 3, 1] : List ℕ).getD i 0, ∀ j' < ([12, 11, 10, 9, 8, 7, 6, 5, 5, 3, 1] : List ℕ).getD i 0,
    (([[10, 12, 8, 11, 9, 7, 6, 2, 5, 4, 1, 3], [11, 10, 7, 9, 8, 6, 1, 5, 4, 3, 2], [9, 8, 10, 6, 7, 4, 5, 3, 2, 1], [6, 7, 9, 8, 3, 5, 2, 4, 1], [8, 4, 5, 7, 6, 2, 3, 1], [7, 1, 6, 5, 2, 3, 4], [5, 6, 3, 2, 4, 1], [2, 5, 4, 3, 1], [4, 3, 2, 1, 5], [3, 2, 1], [1]] : List (List ℕ)).getD i []).getD j 0 = (([[10, 12, 8, 11, 9, 7, 6, 2, 5, 4, 1, 3], [11, 10, 7, 9, 8, 6, 1, 5, 4, 3, 2], [9, 8, 10, 6, 7, 4, 5, 3, 2, 1], [6, 7, 9, 8, 3, 5, 2, 4, 1], [8, 4, 5, 7, 6, 2, 3, 1], [7, 1, 6, 5, 2, 3, 4], [5, 6, 3, 2, 4, 1], [2, 5, 4, 3, 1], [4, 3, 2, 1, 5], [3, 2, 1], [1]] : List (List ℕ)).getD i []).getD j' 0 →
    j = j' := by decide

theorem ch13T3 : ∀ i < 11, ∀ i' < i, ∀ j < ([12, 11, 10, 9, 8, 7, 6, 5, 5, 3, 1] : List ℕ).getD i 0, j < ([12, 11, 10, 9, 8, 7, 6, 5, 5, 3, 1] : List ℕ).getD i' 0 →
    (([[10, 12, 8, 11, 9, 7, 6, 2, 5, 4, 1, 3], [11, 10, 7, 9, 8, 6, 1, 5, 4, 3, 2], [9, 8, 10, 6, 7, 4, 5, 3, 2, 1], [6, 7, 9, 8, 3, 5, 2, 4, 1], [8, 4, 5, 7, 6, 2, 3, 1], [7, 1, 6, 5, 2, 3, 4], [5, 6, 3, 2, 4, 1], [2, 5, 4, 3, 1], [4, 3, 2, 1, 5], [3, 2, 1], [1]] : List (List ℕ)).getD i []).getD j 0 ≠ (([[10, 12, 8, 11, 9, 7, 6, 2, 5, 4, 1, 3], [11, 10, 7, 9, 8, 6, 1, 5, 4, 3, 2], [9, 8, 10, 6, 7, 4, 5, 3, 2, 1], [6, 7, 9, 8, 3, 5, 2, 4, 1], [8, 4, 5, 7, 6, 2, 3, 1], [7, 1, 6, 5, 2, 3, 4], [5, 6, 3, 2, 4, 1], [2, 5, 4, 3, 1], [4, 3, 2, 1, 5], [3, 2, 1], [1]] : List (List ℕ)).getD i' []).getD j 0 := by decide


set_option synthInstance.maxHeartbeats 400000 in
set_option synthInstance.maxSize 2048 in
theorem ch13F4 : ∀ s < 5, ∀ L < 17, 13 ≤ L → (s = 0 ∨ s = 2 ∨ s = 3 → L % 2 = 0) →
    (s = 1 ∨ s = 4 → L % 2 = 1) → (s < 2 → 14 ≤ L) →
    ∀ i < 11, ∀ j < ([12, 11, 10, 9, 8, 7, 6, 5, 5, 3, 1] : List ℕ).getD i 0, (if j < 5 then L - (([[0, 1, 3, 2, 4], [0, 4, 1, 2, 3], [0, 1, 3, 2, 4], [2, 0, 3, 1, 4], [0, 4, 1, 3, 2]] : List (List ℕ)).getD s []).getD j 0 else if L ≤ j + 5 then (([[5, 4, 2, 3, 1], [3, 5, 4, 2, 1], [5, 4, 1, 2, 3], [5, 4, 1, 2, 3], [3, 2, 5, 4, 1]] : List (List ℕ)).getD s []).getD (j + 5 - L) 0 else L - j) ≠ (([[10, 12, 8, 11, 9, 7, 6, 2, 5, 4, 1, 3], [11, 10, 7, 9, 8, 6, 1, 5, 4, 3, 2], [9, 8, 10, 6, 7, 4, 5, 3, 2, 1], [6, 7, 9, 8, 3, 5, 2, 4, 1], [8, 4, 5, 7, 6, 2, 3, 1], [7, 1, 6, 5, 2, 3, 4], [5, 6, 3, 2, 4, 1], [2, 5, 4, 3, 1], [4, 3, 2, 1, 5], [3, 2, 1], [1]] : List (List ℕ)).getD i []).getD j 0 := by decide

theorem ch13TLb : ∀ i < 11, ([12, 11, 10, 9, 8, 7, 6, 5, 5, 3, 1] : List ℕ).getD i 0 ≤ 12 := by decide



set_option maxHeartbeats 4000000 in
/-- The consecutive chain for `a = 5`, `lo = [1, 3]`: `1, 3, 5, 5, 6, 7, 8, 9` are parts, `2, 4`
are not. First missing part `m + 1`; for `m ≤ 13` explicit tables, for `m ≥ 14` the period-2 rule
`E m L j` on the rows `L ≥ 13` above a fixed table for the rows `12, …, 6, 5, 5, 3, 1`. -/
theorem chain13_case {n : ℕ} (lam : Nat.Partition n) (ha : lam.parts.count 5 = 2)
    (hrest : ∀ b ≠ 5, lam.parts.count b ≤ 1) (m1 : 1 ∈ lam.parts) (n2 : 2 ∉ lam.parts)
    (m3 : 3 ∈ lam.parts) (n4 : 4 ∉ lam.parts) (m6 : 6 ∈ lam.parts) (m7 : 7 ∈ lam.parts)
    (m8 : 8 ∈ lam.parts) (m9 : 9 ∈ lam.parts) : IsLatin lam.parts := by
  classical
  obtain ⟨S, hS⟩ : ∃ S : ℕ → ℕ → ℕ, ∀ m L, S m L =
        if m % 2 = 0 ∧ L = m then 0 else if m % 2 = 1 ∧ L = m then 1 else if m % 2 = 1 ∧ L + 1 = m then 2 else if L % 2 = 0 then 3 else 4 :=
    ⟨_, fun _ _ => rfl⟩
  obtain ⟨E, hE⟩ : ∃ E : ℕ → ℕ → ℕ → ℕ, ∀ m L j, E m L j =
        if j < 5 then L - (([[0, 1, 3, 2, 4], [0, 4, 1, 2, 3], [0, 1, 3, 2, 4], [2, 0, 3, 1, 4], [0, 4, 1, 3, 2]] : List (List ℕ)).getD (S m L) []).getD j 0 else if L ≤ j + 5 then (([[5, 4, 2, 3, 1], [3, 5, 4, 2, 1], [5, 4, 1, 2, 3], [5, 4, 1, 2, 3], [3, 2, 5, 4, 1]] : List (List ℕ)).getD (S m L) []).getD (j + 5 - L) 0 else L - j :=
    ⟨_, fun _ _ _ => rfl⟩
  have hex : ∃ g, 10 ≤ g ∧ g ∉ lam.parts :=
    ⟨n + 10, by omega, fun h => by have := Nat.Partition.le_of_mem_parts h; omega⟩
  have hg9 : 10 ≤ Nat.find hex := (Nat.find_spec hex).1
  have hgn : Nat.find hex ∉ lam.parts := (Nat.find_spec hex).2
  have hmem : ∀ d, 6 ≤ d → d < Nat.find hex → d ∈ lam.parts := by
    intro d h6 hd
    by_contra hc
    by_cases h9 : 10 ≤ d
    · exact Nat.find_min hex hd ⟨h9, hc⟩
    · interval_cases d <;> contradiction
  obtain ⟨m, hgm⟩ : ∃ m, Nat.find hex = m + 1 := ⟨Nat.find hex - 1, by omega⟩
  rw [hgm] at hg9 hgn hmem
  have hm8 : 9 ≤ m := by omega
  have hcnt : ∀ d, d ≤ m + 1 → lam.parts.count d =
      if d = 5 then 2 else if d = 3 ∨ d = 1 ∨ (6 ≤ d ∧ d ≤ m) then 1 else 0 := by
    intro d hd
    by_cases d5 : d = 5
    · rw [if_pos d5, d5, ha]
    rw [if_neg d5]
    by_cases hc : d = 3 ∨ d = 1 ∨ (6 ≤ d ∧ d ≤ m)
    · rw [if_pos hc]
      rcases hc with h | h | h
      · rw [h]; exact le_antisymm (hrest 3 (by omega)) (one_le_count m3)
      · rw [h]; exact le_antisymm (hrest 1 (by omega)) (one_le_count m1)
      · exact le_antisymm (hrest d (by omega)) (one_le_count (hmem d h.1 (by omega)))
    rw [if_neg hc]
    apply Multiset.count_eq_zero.mpr
    intro hd'
    have := lam.parts_pos hd'
    rcases (show d = 2 ∨ d = 4 ∨ d = m + 1 by omega) with h | h | h
    · exact n2 (h ▸ hd')
    · exact n4 (h ▸ hd')
    · exact hgn (h ▸ hd')
  by_cases hsm : m ≤ 13
  · interval_cases m
    · refine finish lam 10 [9, 8, 7, 6, 5, 5, 3, 1] [[2, 9, 8, 7, 6, 5, 4, 3, 1], [8, 7, 6, 4, 5, 3, 2, 1], [7, 6, 3, 5, 4, 2, 1], [6, 4, 5, 2, 3, 1], [5, 3, 4, 1, 2], [4, 5, 2, 3, 1], [3, 2, 1], [1]]
        (fun d hd => hrest d (by omega)) ?_ (by decide) (by decide) (by decide) (by decide)
        (by decide)
      intro d hd
      rw [hcnt d hd]
      interval_cases d <;> decide
    · refine finish lam 11 [10, 9, 8, 7, 6, 5, 5, 3, 1] [[8, 10, 9, 5, 7, 6, 4, 2, 3, 1], [9, 6, 7, 8, 4, 1, 5, 3, 2], [7, 8, 6, 4, 2, 5, 3, 1], [3, 2, 5, 7, 6, 4, 1], [6, 5, 4, 1, 3, 2], [5, 4, 3, 2, 1], [4, 1, 2, 3, 5], [2, 3, 1], [1]]
        (fun d hd => hrest d (by omega)) ?_ (by decide) (by decide) (by decide) (by decide)
        (by decide)
      intro d hd
      rw [hcnt d hd]
      interval_cases d <;> decide
    · refine finish lam 12 [11, 10, 9, 8, 7, 6, 5, 5, 3, 1] [[10, 11, 9, 8, 6, 7, 4, 5, 1, 3, 2], [9, 10, 6, 7, 8, 3, 5, 4, 2, 1], [4, 9, 8, 6, 7, 5, 2, 1, 3], [8, 5, 7, 1, 4, 6, 3, 2], [7, 6, 3, 5, 2, 4, 1], [6, 4, 5, 2, 3, 1], [2, 3, 1, 4, 5], [5, 2, 4, 3, 1], [3, 1, 2], [1]]
        (fun d hd => hrest d (by omega)) ?_ (by decide) (by decide) (by decide) (by decide)
        (by decide)
      intro d hd
      rw [hcnt d hd]
      interval_cases d <;> decide
    · refine finish lam 13 [12, 11, 10, 9, 8, 7, 6, 5, 5, 3, 1] [[12, 11, 8, 10, 9, 7, 6, 2, 5, 4, 3, 1], [11, 9, 10, 7, 8, 6, 4, 5, 3, 2, 1], [10, 6, 9, 8, 7, 2, 5, 3, 4, 1], [9, 8, 7, 3, 6, 5, 1, 4, 2], [8, 7, 2, 6, 5, 4, 3, 1], [7, 1, 6, 5, 4, 3, 2], [6, 5, 4, 2, 3, 1], [5, 4, 3, 1, 2], [2, 3, 5, 4, 1], [3, 2, 1], [1]]
        (fun d hd => hrest d (by omega)) ?_ (by decide) (by decide) (by decide) (by decide)
        (by decide)
      intro d hd
      rw [hcnt d hd]
      interval_cases d <;> decide
    · refine finish lam 14 [13, 12, 11, 10, 9, 8, 7, 6, 5, 5, 3, 1] [[13, 11, 12, 10, 9, 8, 7, 6, 2, 5, 4, 3, 1], [9, 12, 8, 11, 10, 7, 6, 5, 4, 3, 1, 2], [11, 9, 10, 8, 7, 6, 5, 1, 3, 4, 2], [10, 6, 9, 7, 8, 2, 3, 4, 5, 1], [8, 7, 5, 9, 6, 3, 4, 2, 1], [7, 8, 1, 6, 4, 5, 2, 3], [6, 5, 7, 3, 2, 4, 1], [4, 2, 6, 5, 3, 1], [5, 3, 4, 2, 1], [2, 4, 3, 1, 5], [3, 1, 2], [1]]
        (fun d hd => hrest d (by omega)) ?_ (by decide) (by decide) (by decide) (by decide)
        (by decide)
      intro d hd
      rw [hcnt d hd]
      interval_cases d <;> decide
  have hm14 : 14 ≤ m := by omega
  have hlen : ((List.range (m - 12)).map (fun k => m - k)).length = m - 12 := by simp
  have hnd : ((List.range (m - 12)).map (fun k => m - k)).Nodup := by
    apply List.Nodup.map_on _ List.nodup_range
    intro x hx y hy hxy
    rw [List.mem_range] at hx hy
    omega
  have hrc : ∀ d, ((List.range (m - 12)).map (fun k => m - k)).count d = if 13 ≤ d ∧ d ≤ m then 1 else 0 := by
    intro d
    rw [hnd.count]
    by_cases h : 13 ≤ d ∧ d ≤ m
    · rw [if_pos h, if_pos]
      exact List.mem_map.mpr ⟨m - d, List.mem_range.mpr (by omega), by omega⟩
    · rw [if_neg h, if_neg]
      intro hd
      obtain ⟨k, hk, hkd⟩ := List.mem_map.mp hd
      rw [List.mem_range] at hk
      omega
  have hTLc : ∀ d, ([12, 11, 10, 9, 8, 7, 6, 5, 5, 3, 1] : List ℕ).count d =
      if d = 5 then 2 else if (6 ≤ d ∧ d ≤ 12) ∨ d = 3 ∨ d = 1 then 1 else 0 := by
    intro d
    simp only [List.count_cons, List.count_nil, beq_iff_eq]
    split_ifs <;> omega
  have hBlen : (((List.range (m - 12)).map (fun k => m - k)) ++ ([12, 11, 10, 9, 8, 7, 6, 5, 5, 3, 1] : List ℕ)).length = m - 1 := by simp; omega
  have hBget : ∀ k, (((List.range (m - 12)).map (fun k => m - k)) ++ ([12, 11, 10, 9, 8, 7, 6, 5, 5, 3, 1] : List ℕ)).getD k 0 = if k < m - 12 then m - k else ([12, 11, 10, 9, 8, 7, 6, 5, 5, 3, 1] : List ℕ).getD (k - (m - 12)) 0 := by
    intro k
    by_cases hk : k < m - 12
    · rw [List.getD_append _ _ _ _ (by rw [hlen]; exact hk), if_pos hk,
        List.getD_eq_getElem _ _ (by rw [hlen]; exact hk)]
      simp
    · rw [List.getD_append_right _ _ _ _ (by rw [hlen]; omega), hlen, if_neg hk]
  refine finish_fun lam (m + 1) (((List.range (m - 12)).map (fun k => m - k)) ++ ([12, 11, 10, 9, 8, 7, 6, 5, 5, 3, 1] : List ℕ))
    (fun k j => if k < m - 12 then E m (m - k) j else (([[10, 12, 8, 11, 9, 7, 6, 2, 5, 4, 1, 3], [11, 10, 7, 9, 8, 6, 1, 5, 4, 3, 2], [9, 8, 10, 6, 7, 4, 5, 3, 2, 1], [6, 7, 9, 8, 3, 5, 2, 4, 1], [8, 4, 5, 7, 6, 2, 3, 1], [7, 1, 6, 5, 2, 3, 4], [5, 6, 3, 2, 4, 1], [2, 5, 4, 3, 1], [4, 3, 2, 1, 5], [3, 2, 1], [1]] : List (List ℕ)).getD (k - (m - 12)) []).getD j 0)
    (fun d hd => hrest d (by omega)) ?_ ?_ ?_ ?_ ?_ ?_
  · intro d hd
    rw [hcnt d hd, List.count_append, hrc, hTLc]
    split_ifs <;> omega
  · intro d hd
    rcases List.mem_append.mp hd with h | h
    · obtain ⟨k, _, rfl⟩ := List.mem_map.mp h
      omega
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at h
      omega
  · rw [List.pairwise_append]
    refine ⟨List.pairwise_map.mpr (List.pairwise_lt_range.imp (fun h => by omega)), by decide, ?_⟩
    intro a ha' b hb
    obtain ⟨k, hk, rfl⟩ := List.mem_map.mp ha'
    rw [List.mem_range] at hk
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
    omega
  · intro k hk j hj
    rw [hBlen] at hk
    rw [hBget] at hj ⊢
    try dsimp only
    by_cases hk12 : k < m - 12
    · simp only [if_pos hk12] at hj ⊢
      exact ch14P1 S hS E hE m (m - k) j hm14 (by omega) (by omega) hj
    · simp only [if_neg hk12] at hj ⊢
      have := ch13T1 (k - (m - 12)) (by omega) j hj
      omega
  · intro k hk j hj j' hj' h
    rw [hBlen] at hk
    rw [hBget] at hj hj'
    try dsimp only at h
    by_cases hk12 : k < m - 12
    · simp only [if_pos hk12] at hj hj' h
      exact ch14P2 S hS E hE m (m - k) j j' hm14 (by omega) (by omega) hj hj' h
    · simp only [if_neg hk12] at hj hj' h
      exact ch13T2 (k - (m - 12)) (by omega) j hj j' hj' h
  · intro k hk k' hk' j hj hj'
    rw [hBlen] at hk
    rw [hBget] at hj hj'
    try dsimp only
    by_cases hk12 : k < m - 12
    · have hk12' : k' < m - 12 := by omega
      simp only [if_pos hk12, if_pos hk12'] at hj hj' ⊢
      exact (ch14P3 S hS E hE m (m - k') (m - k) j hm14 (by omega) (by omega) (by omega) hj).symm
    · simp only [if_neg hk12] at hj ⊢
      by_cases hk12' : k' < m - 12
      · simp only [if_pos hk12'] at hj' ⊢
        rw [hE]
        obtain ⟨hs, hsh⟩ := ch14S S hS m (m - k')
        have t1 := ch13T1 (k - (m - 12)) (by omega) j hj
        have tl := ch13TLb (k - (m - 12)) (by omega)
        by_cases hL16 : m - k' ≤ 16
        · exact (ch13F4 (S m (m - k')) hs (m - k') (by omega) (by omega)
            (by omega) (by omega) (by omega)
            (k - (m - 12)) (by omega) j hj).symm
        · by_cases hj5 : j < 5
          · rw [if_pos hj5]
            have := ch14FH _ hs j hj5
            omega
          · rw [if_neg hj5, if_neg (by omega)]
            omega
      · simp only [if_neg hk12'] at hj' ⊢
        exact ch13T3 (k - (m - 12)) (by omega) (k' - (m - 12)) (by omega) j hj hj'

/-- The case `a = 5` with `lo = [1, 3]`: `7, 9` are forced; without `6` the block `[5, 5, 3, 1]` is
filled with cell sums `≤ 6`, with `6` but without `8` the block `[7, 6, 5, 5, 3, 1]` with cell sums
`≤ 8`, otherwise `chain13_case`. -/
theorem case_a5_lo13 (n : ℕ) (lam : Nat.Partition n)
    (ha : lam.parts.count 5 = 2)
    (hrest : ∀ b ≠ 5, lam.parts.count b ≤ 1)
    (hnf : ∀ v, 1 ≤ v → v < 5 → v ∈ lam.parts ∨ v + 5 ∈ lam.parts)
    (m1 : 1 ∈ lam.parts) (n2 : 2 ∉ lam.parts) (m3 : 3 ∈ lam.parts) (n4 : 4 ∉ lam.parts) :
    IsLatin lam.parts := by
  have m7 : 7 ∈ lam.parts := by
    rcases hnf 2 (by norm_num) (by norm_num) with h | h
    · exact absurd h n2
    · simpa using h
  have m9 : 9 ∈ lam.parts := by
    rcases hnf 4 (by norm_num) (by norm_num) with h | h
    · exact absurd h n4
    · simpa using h
  by_cases m6 : 6 ∈ lam.parts
  · by_cases m8 : 8 ∈ lam.parts
    · exact chain13_case lam ha hrest m1 n2 m3 n4 m6 m7 m8 m9
    · refine finish lam 8 [7, 6, 5, 5, 3, 1] [[7, 6, 5, 4, 3, 2, 1], [6, 5, 4, 3, 2, 1], [5, 4, 3, 2, 1], [3, 1, 2, 5, 4], [2, 3, 1], [1]]
        (fun d hd => hrest d (by omega)) ?_ (by decide) (by decide) (by decide) (by decide)
        (by decide)
      intro d hd
      interval_cases d
      · rw [Multiset.count_eq_zero.mpr (fun h => absurd (lam.parts_pos h) (by omega))]; decide
      · rw [le_antisymm (hrest 1 (by omega)) (one_le_count m1)]; decide
      · rw [Multiset.count_eq_zero.mpr n2]; decide
      · rw [le_antisymm (hrest 3 (by omega)) (one_le_count m3)]; decide
      · rw [Multiset.count_eq_zero.mpr n4]; decide
      · rw [ha]; decide
      · rw [le_antisymm (hrest 6 (by omega)) (one_le_count m6)]; decide
      · rw [le_antisymm (hrest 7 (by omega)) (one_le_count m7)]; decide
      · rw [Multiset.count_eq_zero.mpr m8]; decide
  · refine finish lam 6 [5, 5, 3, 1] [[2, 5, 4, 3, 1], [5, 4, 3, 1, 2], [3, 1, 2], [1]]
      (fun d hd => hrest d (by omega)) ?_ (by decide) (by decide) (by decide) (by decide)
      (by decide)
    intro d hd
    interval_cases d
    · rw [Multiset.count_eq_zero.mpr (fun h => absurd (lam.parts_pos h) (by omega))]; decide
    · rw [le_antisymm (hrest 1 (by omega)) (one_le_count m1)]; decide
    · rw [Multiset.count_eq_zero.mpr n2]; decide
    · rw [le_antisymm (hrest 3 (by omega)) (one_le_count m3)]; decide
    · rw [Multiset.count_eq_zero.mpr n4]; decide
    · rw [ha]; decide
    · rw [Multiset.count_eq_zero.mpr m6]; decide

theorem ch12T1 : ∀ i < 11, ∀ j < ([12, 11, 10, 9, 8, 7, 6, 5, 5, 2, 1] : List ℕ).getD i 0,
    1 ≤ (([[10, 12, 8, 11, 9, 7, 6, 2, 5, 4, 1, 3], [11, 10, 7, 9, 8, 6, 1, 5, 4, 3, 2], [9, 8, 10, 6, 7, 4, 5, 3, 2, 1], [6, 7, 9, 8, 3, 5, 2, 4, 1], [8, 4, 5, 7, 6, 2, 3, 1], [7, 6, 1, 5, 2, 3, 4], [3, 5, 6, 2, 4, 1], [5, 2, 4, 3, 1], [4, 3, 2, 1, 5], [2, 1], [1]] : List (List ℕ)).getD i []).getD j 0 ∧
    (([[10, 12, 8, 11, 9, 7, 6, 2, 5, 4, 1, 3], [11, 10, 7, 9, 8, 6, 1, 5, 4, 3, 2], [9, 8, 10, 6, 7, 4, 5, 3, 2, 1], [6, 7, 9, 8, 3, 5, 2, 4, 1], [8, 4, 5, 7, 6, 2, 3, 1], [7, 6, 1, 5, 2, 3, 4], [3, 5, 6, 2, 4, 1], [5, 2, 4, 3, 1], [4, 3, 2, 1, 5], [2, 1], [1]] : List (List ℕ)).getD i []).getD j 0 ≤ ([12, 11, 10, 9, 8, 7, 6, 5, 5, 2, 1] : List ℕ).getD i 0 ∧
    (([[10, 12, 8, 11, 9, 7, 6, 2, 5, 4, 1, 3], [11, 10, 7, 9, 8, 6, 1, 5, 4, 3, 2], [9, 8, 10, 6, 7, 4, 5, 3, 2, 1], [6, 7, 9, 8, 3, 5, 2, 4, 1], [8, 4, 5, 7, 6, 2, 3, 1], [7, 6, 1, 5, 2, 3, 4], [3, 5, 6, 2, 4, 1], [5, 2, 4, 3, 1], [4, 3, 2, 1, 5], [2, 1], [1]] : List (List ℕ)).getD i []).getD j 0 + j ≤ 14 := by decide

theorem ch12T2 : ∀ i < 11, ∀ j < ([12, 11, 10, 9, 8, 7, 6, 5, 5, 2, 1] : List ℕ).getD i 0, ∀ j' < ([12, 11, 10, 9, 8, 7, 6, 5, 5, 2, 1] : List ℕ).getD i 0,
    (([[10, 12, 8, 11, 9, 7, 6, 2, 5, 4, 1, 3], [11, 10, 7, 9, 8, 6, 1, 5, 4, 3, 2], [9, 8, 10, 6, 7, 4, 5, 3, 2, 1], [6, 7, 9, 8, 3, 5, 2, 4, 1], [8, 4, 5, 7, 6, 2, 3, 1], [7, 6, 1, 5, 2, 3, 4], [3, 5, 6, 2, 4, 1], [5, 2, 4, 3, 1], [4, 3, 2, 1, 5], [2, 1], [1]] : List (List ℕ)).getD i []).getD j 0 = (([[10, 12, 8, 11, 9, 7, 6, 2, 5, 4, 1, 3], [11, 10, 7, 9, 8, 6, 1, 5, 4, 3, 2], [9, 8, 10, 6, 7, 4, 5, 3, 2, 1], [6, 7, 9, 8, 3, 5, 2, 4, 1], [8, 4, 5, 7, 6, 2, 3, 1], [7, 6, 1, 5, 2, 3, 4], [3, 5, 6, 2, 4, 1], [5, 2, 4, 3, 1], [4, 3, 2, 1, 5], [2, 1], [1]] : List (List ℕ)).getD i []).getD j' 0 →
    j = j' := by decide

theorem ch12T3 : ∀ i < 11, ∀ i' < i, ∀ j < ([12, 11, 10, 9, 8, 7, 6, 5, 5, 2, 1] : List ℕ).getD i 0, j < ([12, 11, 10, 9, 8, 7, 6, 5, 5, 2, 1] : List ℕ).getD i' 0 →
    (([[10, 12, 8, 11, 9, 7, 6, 2, 5, 4, 1, 3], [11, 10, 7, 9, 8, 6, 1, 5, 4, 3, 2], [9, 8, 10, 6, 7, 4, 5, 3, 2, 1], [6, 7, 9, 8, 3, 5, 2, 4, 1], [8, 4, 5, 7, 6, 2, 3, 1], [7, 6, 1, 5, 2, 3, 4], [3, 5, 6, 2, 4, 1], [5, 2, 4, 3, 1], [4, 3, 2, 1, 5], [2, 1], [1]] : List (List ℕ)).getD i []).getD j 0 ≠ (([[10, 12, 8, 11, 9, 7, 6, 2, 5, 4, 1, 3], [11, 10, 7, 9, 8, 6, 1, 5, 4, 3, 2], [9, 8, 10, 6, 7, 4, 5, 3, 2, 1], [6, 7, 9, 8, 3, 5, 2, 4, 1], [8, 4, 5, 7, 6, 2, 3, 1], [7, 6, 1, 5, 2, 3, 4], [3, 5, 6, 2, 4, 1], [5, 2, 4, 3, 1], [4, 3, 2, 1, 5], [2, 1], [1]] : List (List ℕ)).getD i' []).getD j 0 := by decide


set_option synthInstance.maxHeartbeats 400000 in
set_option synthInstance.maxSize 2048 in
theorem ch12F4 : ∀ s < 5, ∀ L < 17, 13 ≤ L → (s = 0 ∨ s = 2 ∨ s = 3 → L % 2 = 0) →
    (s = 1 ∨ s = 4 → L % 2 = 1) → (s < 2 → 14 ≤ L) →
    ∀ i < 11, ∀ j < ([12, 11, 10, 9, 8, 7, 6, 5, 5, 2, 1] : List ℕ).getD i 0, (if j < 5 then L - (([[0, 1, 3, 2, 4], [0, 4, 1, 2, 3], [0, 1, 3, 2, 4], [2, 0, 3, 1, 4], [0, 4, 1, 3, 2]] : List (List ℕ)).getD s []).getD j 0 else if L ≤ j + 5 then (([[5, 4, 2, 3, 1], [3, 5, 4, 2, 1], [5, 4, 1, 2, 3], [5, 4, 1, 2, 3], [3, 2, 5, 4, 1]] : List (List ℕ)).getD s []).getD (j + 5 - L) 0 else L - j) ≠ (([[10, 12, 8, 11, 9, 7, 6, 2, 5, 4, 1, 3], [11, 10, 7, 9, 8, 6, 1, 5, 4, 3, 2], [9, 8, 10, 6, 7, 4, 5, 3, 2, 1], [6, 7, 9, 8, 3, 5, 2, 4, 1], [8, 4, 5, 7, 6, 2, 3, 1], [7, 6, 1, 5, 2, 3, 4], [3, 5, 6, 2, 4, 1], [5, 2, 4, 3, 1], [4, 3, 2, 1, 5], [2, 1], [1]] : List (List ℕ)).getD i []).getD j 0 := by decide

theorem ch12TLb : ∀ i < 11, ([12, 11, 10, 9, 8, 7, 6, 5, 5, 2, 1] : List ℕ).getD i 0 ≤ 12 := by decide



set_option maxHeartbeats 4000000 in
/-- The consecutive chain for `a = 5`, `lo = [1, 2]`: `1, 2, 5, 5, 6, 7, 8, 9` are parts, `3, 4`
are not. First missing part `m + 1`; for `m ≤ 13` explicit tables, for `m ≥ 14` the period-2 rule
`E m L j` on the rows `L ≥ 13` above a fixed table for the rows `12, …, 6, 5, 5, 2, 1`. -/
theorem chain12_case {n : ℕ} (lam : Nat.Partition n) (ha : lam.parts.count 5 = 2)
    (hrest : ∀ b ≠ 5, lam.parts.count b ≤ 1) (m1 : 1 ∈ lam.parts) (m2 : 2 ∈ lam.parts)
    (n3 : 3 ∉ lam.parts) (n4 : 4 ∉ lam.parts) (m6 : 6 ∈ lam.parts) (m7 : 7 ∈ lam.parts)
    (m8 : 8 ∈ lam.parts) (m9 : 9 ∈ lam.parts) : IsLatin lam.parts := by
  classical
  obtain ⟨S, hS⟩ : ∃ S : ℕ → ℕ → ℕ, ∀ m L, S m L =
        if m % 2 = 0 ∧ L = m then 0 else if m % 2 = 1 ∧ L = m then 1 else if m % 2 = 1 ∧ L + 1 = m then 2 else if L % 2 = 0 then 3 else 4 :=
    ⟨_, fun _ _ => rfl⟩
  obtain ⟨E, hE⟩ : ∃ E : ℕ → ℕ → ℕ → ℕ, ∀ m L j, E m L j =
        if j < 5 then L - (([[0, 1, 3, 2, 4], [0, 4, 1, 2, 3], [0, 1, 3, 2, 4], [2, 0, 3, 1, 4], [0, 4, 1, 3, 2]] : List (List ℕ)).getD (S m L) []).getD j 0 else if L ≤ j + 5 then (([[5, 4, 2, 3, 1], [3, 5, 4, 2, 1], [5, 4, 1, 2, 3], [5, 4, 1, 2, 3], [3, 2, 5, 4, 1]] : List (List ℕ)).getD (S m L) []).getD (j + 5 - L) 0 else L - j :=
    ⟨_, fun _ _ _ => rfl⟩
  have hex : ∃ g, 10 ≤ g ∧ g ∉ lam.parts :=
    ⟨n + 10, by omega, fun h => by have := Nat.Partition.le_of_mem_parts h; omega⟩
  have hg9 : 10 ≤ Nat.find hex := (Nat.find_spec hex).1
  have hgn : Nat.find hex ∉ lam.parts := (Nat.find_spec hex).2
  have hmem : ∀ d, 6 ≤ d → d < Nat.find hex → d ∈ lam.parts := by
    intro d h6 hd
    by_contra hc
    by_cases h9 : 10 ≤ d
    · exact Nat.find_min hex hd ⟨h9, hc⟩
    · interval_cases d <;> contradiction
  obtain ⟨m, hgm⟩ : ∃ m, Nat.find hex = m + 1 := ⟨Nat.find hex - 1, by omega⟩
  rw [hgm] at hg9 hgn hmem
  have hm8 : 9 ≤ m := by omega
  have hcnt : ∀ d, d ≤ m + 1 → lam.parts.count d =
      if d = 5 then 2 else if d = 2 ∨ d = 1 ∨ (6 ≤ d ∧ d ≤ m) then 1 else 0 := by
    intro d hd
    by_cases d5 : d = 5
    · rw [if_pos d5, d5, ha]
    rw [if_neg d5]
    by_cases hc : d = 2 ∨ d = 1 ∨ (6 ≤ d ∧ d ≤ m)
    · rw [if_pos hc]
      rcases hc with h | h | h
      · rw [h]; exact le_antisymm (hrest 2 (by omega)) (one_le_count m2)
      · rw [h]; exact le_antisymm (hrest 1 (by omega)) (one_le_count m1)
      · exact le_antisymm (hrest d (by omega)) (one_le_count (hmem d h.1 (by omega)))
    rw [if_neg hc]
    apply Multiset.count_eq_zero.mpr
    intro hd'
    have := lam.parts_pos hd'
    rcases (show d = 3 ∨ d = 4 ∨ d = m + 1 by omega) with h | h | h
    · exact n3 (h ▸ hd')
    · exact n4 (h ▸ hd')
    · exact hgn (h ▸ hd')
  by_cases hsm : m ≤ 13
  · interval_cases m
    · refine finish lam 10 [9, 8, 7, 6, 5, 5, 2, 1] [[8, 9, 1, 7, 6, 5, 4, 3, 2], [7, 8, 6, 4, 5, 3, 2, 1], [6, 7, 3, 5, 4, 2, 1], [5, 6, 4, 2, 3, 1], [3, 4, 5, 1, 2], [4, 5, 2, 3, 1], [2, 1], [1]]
        (fun d hd => hrest d (by omega)) ?_ (by decide) (by decide) (by decide) (by decide)
        (by decide)
      intro d hd
      rw [hcnt d hd]
      interval_cases d <;> decide
    · refine finish lam 11 [10, 9, 8, 7, 6, 5, 5, 2, 1] [[8, 10, 9, 2, 7, 6, 5, 4, 3, 1], [9, 5, 8, 7, 6, 3, 4, 1, 2], [7, 8, 6, 4, 1, 5, 3, 2], [3, 7, 5, 6, 4, 2, 1], [6, 2, 4, 5, 3, 1], [5, 4, 1, 3, 2], [4, 3, 2, 1, 5], [2, 1], [1]]
        (fun d hd => hrest d (by omega)) ?_ (by decide) (by decide) (by decide) (by decide)
        (by decide)
      intro d hd
      rw [hcnt d hd]
      interval_cases d <;> decide
    · refine finish lam 12 [11, 10, 9, 8, 7, 6, 5, 5, 2, 1] [[10, 11, 7, 9, 8, 3, 6, 5, 4, 1, 2], [9, 2, 10, 8, 7, 6, 5, 4, 1, 3], [5, 8, 9, 7, 6, 4, 3, 1, 2], [8, 7, 3, 6, 1, 5, 4, 2], [7, 6, 5, 3, 4, 2, 1], [6, 5, 4, 2, 3, 1], [4, 3, 1, 5, 2], [3, 4, 2, 1, 5], [2, 1], [1]]
        (fun d hd => hrest d (by omega)) ?_ (by decide) (by decide) (by decide) (by decide)
        (by decide)
      intro d hd
      rw [hcnt d hd]
      interval_cases d <;> decide
    · refine finish lam 13 [12, 11, 10, 9, 8, 7, 6, 5, 5, 2, 1] [[12, 11, 9, 10, 8, 7, 5, 6, 3, 4, 1, 2], [11, 10, 3, 7, 9, 8, 6, 4, 5, 1, 2], [9, 7, 10, 8, 6, 5, 4, 2, 1, 3], [7, 8, 1, 9, 4, 6, 3, 5, 2], [8, 6, 5, 3, 7, 4, 2, 1], [6, 4, 7, 2, 5, 3, 1], [3, 5, 6, 4, 2, 1], [5, 2, 4, 1, 3], [4, 3, 2, 5, 1], [2, 1], [1]]
        (fun d hd => hrest d (by omega)) ?_ (by decide) (by decide) (by decide) (by decide)
        (by decide)
      intro d hd
      rw [hcnt d hd]
      interval_cases d <;> decide
    · refine finish lam 14 [13, 12, 11, 10, 9, 8, 7, 6, 5, 5, 2, 1] [[13, 11, 12, 9, 10, 8, 7, 3, 6, 5, 4, 2, 1], [11, 12, 9, 10, 7, 3, 8, 6, 5, 4, 2, 1], [10, 8, 6, 11, 9, 7, 5, 4, 1, 2, 3], [9, 10, 8, 7, 4, 5, 6, 2, 3, 1], [3, 9, 7, 1, 8, 6, 4, 5, 2], [8, 7, 2, 5, 6, 4, 3, 1], [7, 5, 4, 6, 3, 2, 1], [6, 4, 5, 3, 2, 1], [5, 2, 3, 4, 1], [4, 3, 1, 2, 5], [2, 1], [1]]
        (fun d hd => hrest d (by omega)) ?_ (by decide) (by decide) (by decide) (by decide)
        (by decide)
      intro d hd
      rw [hcnt d hd]
      interval_cases d <;> decide
  have hm14 : 14 ≤ m := by omega
  have hlen : ((List.range (m - 12)).map (fun k => m - k)).length = m - 12 := by simp
  have hnd : ((List.range (m - 12)).map (fun k => m - k)).Nodup := by
    apply List.Nodup.map_on _ List.nodup_range
    intro x hx y hy hxy
    rw [List.mem_range] at hx hy
    omega
  have hrc : ∀ d, ((List.range (m - 12)).map (fun k => m - k)).count d = if 13 ≤ d ∧ d ≤ m then 1 else 0 := by
    intro d
    rw [hnd.count]
    by_cases h : 13 ≤ d ∧ d ≤ m
    · rw [if_pos h, if_pos]
      exact List.mem_map.mpr ⟨m - d, List.mem_range.mpr (by omega), by omega⟩
    · rw [if_neg h, if_neg]
      intro hd
      obtain ⟨k, hk, hkd⟩ := List.mem_map.mp hd
      rw [List.mem_range] at hk
      omega
  have hTLc : ∀ d, ([12, 11, 10, 9, 8, 7, 6, 5, 5, 2, 1] : List ℕ).count d =
      if d = 5 then 2 else if (6 ≤ d ∧ d ≤ 12) ∨ d = 2 ∨ d = 1 then 1 else 0 := by
    intro d
    simp only [List.count_cons, List.count_nil, beq_iff_eq]
    split_ifs <;> omega
  have hBlen : (((List.range (m - 12)).map (fun k => m - k)) ++ ([12, 11, 10, 9, 8, 7, 6, 5, 5, 2, 1] : List ℕ)).length = m - 1 := by simp; omega
  have hBget : ∀ k, (((List.range (m - 12)).map (fun k => m - k)) ++ ([12, 11, 10, 9, 8, 7, 6, 5, 5, 2, 1] : List ℕ)).getD k 0 = if k < m - 12 then m - k else ([12, 11, 10, 9, 8, 7, 6, 5, 5, 2, 1] : List ℕ).getD (k - (m - 12)) 0 := by
    intro k
    by_cases hk : k < m - 12
    · rw [List.getD_append _ _ _ _ (by rw [hlen]; exact hk), if_pos hk,
        List.getD_eq_getElem _ _ (by rw [hlen]; exact hk)]
      simp
    · rw [List.getD_append_right _ _ _ _ (by rw [hlen]; omega), hlen, if_neg hk]
  refine finish_fun lam (m + 1) (((List.range (m - 12)).map (fun k => m - k)) ++ ([12, 11, 10, 9, 8, 7, 6, 5, 5, 2, 1] : List ℕ))
    (fun k j => if k < m - 12 then E m (m - k) j else (([[10, 12, 8, 11, 9, 7, 6, 2, 5, 4, 1, 3], [11, 10, 7, 9, 8, 6, 1, 5, 4, 3, 2], [9, 8, 10, 6, 7, 4, 5, 3, 2, 1], [6, 7, 9, 8, 3, 5, 2, 4, 1], [8, 4, 5, 7, 6, 2, 3, 1], [7, 6, 1, 5, 2, 3, 4], [3, 5, 6, 2, 4, 1], [5, 2, 4, 3, 1], [4, 3, 2, 1, 5], [2, 1], [1]] : List (List ℕ)).getD (k - (m - 12)) []).getD j 0)
    (fun d hd => hrest d (by omega)) ?_ ?_ ?_ ?_ ?_ ?_
  · intro d hd
    rw [hcnt d hd, List.count_append, hrc, hTLc]
    split_ifs <;> omega
  · intro d hd
    rcases List.mem_append.mp hd with h | h
    · obtain ⟨k, _, rfl⟩ := List.mem_map.mp h
      omega
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at h
      omega
  · rw [List.pairwise_append]
    refine ⟨List.pairwise_map.mpr (List.pairwise_lt_range.imp (fun h => by omega)), by decide, ?_⟩
    intro a ha' b hb
    obtain ⟨k, hk, rfl⟩ := List.mem_map.mp ha'
    rw [List.mem_range] at hk
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
    omega
  · intro k hk j hj
    rw [hBlen] at hk
    rw [hBget] at hj ⊢
    try dsimp only
    by_cases hk12 : k < m - 12
    · simp only [if_pos hk12] at hj ⊢
      exact ch14P1 S hS E hE m (m - k) j hm14 (by omega) (by omega) hj
    · simp only [if_neg hk12] at hj ⊢
      have := ch12T1 (k - (m - 12)) (by omega) j hj
      omega
  · intro k hk j hj j' hj' h
    rw [hBlen] at hk
    rw [hBget] at hj hj'
    try dsimp only at h
    by_cases hk12 : k < m - 12
    · simp only [if_pos hk12] at hj hj' h
      exact ch14P2 S hS E hE m (m - k) j j' hm14 (by omega) (by omega) hj hj' h
    · simp only [if_neg hk12] at hj hj' h
      exact ch12T2 (k - (m - 12)) (by omega) j hj j' hj' h
  · intro k hk k' hk' j hj hj'
    rw [hBlen] at hk
    rw [hBget] at hj hj'
    try dsimp only
    by_cases hk12 : k < m - 12
    · have hk12' : k' < m - 12 := by omega
      simp only [if_pos hk12, if_pos hk12'] at hj hj' ⊢
      exact (ch14P3 S hS E hE m (m - k') (m - k) j hm14 (by omega) (by omega) (by omega) hj).symm
    · simp only [if_neg hk12] at hj ⊢
      by_cases hk12' : k' < m - 12
      · simp only [if_pos hk12'] at hj' ⊢
        rw [hE]
        obtain ⟨hs, hsh⟩ := ch14S S hS m (m - k')
        have t1 := ch12T1 (k - (m - 12)) (by omega) j hj
        have tl := ch12TLb (k - (m - 12)) (by omega)
        by_cases hL16 : m - k' ≤ 16
        · exact (ch12F4 (S m (m - k')) hs (m - k') (by omega) (by omega)
            (by omega) (by omega) (by omega)
            (k - (m - 12)) (by omega) j hj).symm
        · by_cases hj5 : j < 5
          · rw [if_pos hj5]
            have := ch14FH _ hs j hj5
            omega
          · rw [if_neg hj5, if_neg (by omega)]
            omega
      · simp only [if_neg hk12'] at hj' ⊢
        exact ch12T3 (k - (m - 12)) (by omega) (k' - (m - 12)) (by omega) j hj hj'

/-- The case `a = 5` with `lo = [1, 2]`: `8, 9` are forced; without `6` the block `[5, 5, 2, 1]` is
filled with cell sums `≤ 6`, with `6` but without `7` the block `[6, 5, 5, 2, 1]` with cell sums
`≤ 7`, otherwise `chain12_case`. -/
theorem case_a5_lo12 (n : ℕ) (lam : Nat.Partition n)
    (ha : lam.parts.count 5 = 2)
    (hrest : ∀ b ≠ 5, lam.parts.count b ≤ 1)
    (hnf : ∀ v, 1 ≤ v → v < 5 → v ∈ lam.parts ∨ v + 5 ∈ lam.parts)
    (m1 : 1 ∈ lam.parts) (m2 : 2 ∈ lam.parts) (n3 : 3 ∉ lam.parts) (n4 : 4 ∉ lam.parts) :
    IsLatin lam.parts := by
  have m8 : 8 ∈ lam.parts := by
    rcases hnf 3 (by norm_num) (by norm_num) with h | h
    · exact absurd h n3
    · simpa using h
  have m9 : 9 ∈ lam.parts := by
    rcases hnf 4 (by norm_num) (by norm_num) with h | h
    · exact absurd h n4
    · simpa using h
  by_cases m6 : 6 ∈ lam.parts
  · by_cases m7 : 7 ∈ lam.parts
    · exact chain12_case lam ha hrest m1 m2 n3 n4 m6 m7 m8 m9
    · refine finish lam 7 [6, 5, 5, 2, 1] [[6, 5, 4, 3, 2, 1], [5, 4, 3, 2, 1], [4, 2, 5, 1, 3], [2, 1], [1]]
        (fun d hd => hrest d (by omega)) ?_ (by decide) (by decide) (by decide) (by decide)
        (by decide)
      intro d hd
      interval_cases d
      · rw [Multiset.count_eq_zero.mpr (fun h => absurd (lam.parts_pos h) (by omega))]; decide
      · rw [le_antisymm (hrest 1 (by omega)) (one_le_count m1)]; decide
      · rw [le_antisymm (hrest 2 (by omega)) (one_le_count m2)]; decide
      · rw [Multiset.count_eq_zero.mpr n3]; decide
      · rw [Multiset.count_eq_zero.mpr n4]; decide
      · rw [ha]; decide
      · rw [le_antisymm (hrest 6 (by omega)) (one_le_count m6)]; decide
      · rw [Multiset.count_eq_zero.mpr m7]; decide
  · refine finish lam 6 [5, 5, 2, 1] [[5, 4, 3, 2, 1], [4, 5, 1, 3, 2], [2, 1], [1]]
      (fun d hd => hrest d (by omega)) ?_ (by decide) (by decide) (by decide) (by decide)
      (by decide)
    intro d hd
    interval_cases d
    · rw [Multiset.count_eq_zero.mpr (fun h => absurd (lam.parts_pos h) (by omega))]; decide
    · rw [le_antisymm (hrest 1 (by omega)) (one_le_count m1)]; decide
    · rw [le_antisymm (hrest 2 (by omega)) (one_le_count m2)]; decide
    · rw [Multiset.count_eq_zero.mpr n3]; decide
    · rw [Multiset.count_eq_zero.mpr n4]; decide
    · rw [ha]; decide
    · rw [Multiset.count_eq_zero.mpr m6]; decide

/-- The case `a = 5`. -/
theorem case_a5 (n : ℕ) (lam : Nat.Partition n)
    (ha : lam.parts.count 5 = 2)
    (hrest : ∀ b ≠ 5, lam.parts.count b ≤ 1)
    (hsmall : ∃ b ∈ lam.parts, b < 5) (hbig : ∃ b ∈ lam.parts, 5 < b)
    (hnf : ∀ v, 1 ≤ v → v < 5 → v ∈ lam.parts ∨ v + 5 ∈ lam.parts)
    (m1 : 1 ∈ lam.parts) (hw : IsWide lam.parts) : IsLatin lam.parts := by
  by_cases m2 : 2 ∈ lam.parts <;> by_cases m3 : 3 ∈ lam.parts <;> by_cases m4 : 4 ∈ lam.parts
  · -- 2, 3, 4: not wide
    exfalso
    refine not_wide_of lam [5, 5, 4, 3, 2, 1] 1 ?_ (by decide) (by decide) hw
    intro x
    by_cases e5 : x = 5
    · subst e5; rw [ha]; decide
    by_cases e4 : x = 4
    · subst e4; have := one_le_count m4; exact le_trans (by decide) this
    by_cases e3 : x = 3
    · subst e3; have := one_le_count m3; exact le_trans (by decide) this
    by_cases e2 : x = 2
    · subst e2; have := one_le_count m2; exact le_trans (by decide) this
    by_cases e1 : x = 1
    · subst e1; have := one_le_count m1; exact le_trans (by decide) this
    simp only [List.count_cons, List.count_nil, beq_iff_eq]
    split_ifs <;> omega
  · -- 2, 3, no 4
    have n4 := m4
    have m9 : 9 ∈ lam.parts := by
      rcases hnf 4 (by norm_num) (by norm_num) with h | h
      · exact absurd h n4
      · simpa using h
    by_cases m6 : 6 ∈ lam.parts
    swap
    · have n6 := m6
      refine finish lam 6 [5, 5, 3, 2, 1] [[5, 4, 3, 1, 2], [4, 5, 2, 3, 1], [3, 2, 1], [2, 1], [1]] (fun d hd => hrest d (by omega)) ?_ (by decide) (by decide) (by decide) (by decide) (by decide)
      intro d hd
      interval_cases d
      · rw [Multiset.count_eq_zero.mpr (fun h => absurd (lam.parts_pos h) (by omega))]; decide
      · rw [le_antisymm (hrest 1 (by omega)) (one_le_count m1)]; decide
      · rw [le_antisymm (hrest 2 (by omega)) (one_le_count m2)]; decide
      · rw [le_antisymm (hrest 3 (by omega)) (one_le_count m3)]; decide
      · rw [Multiset.count_eq_zero.mpr n4]; decide
      · rw [ha]; decide
      · rw [Multiset.count_eq_zero.mpr n6]; decide
    by_cases m7 : 7 ∈ lam.parts
    swap
    · have n7 := m7
      refine finish lam 7 [6, 5, 5, 3, 2, 1] [[6, 5, 4, 3, 2, 1], [5, 4, 2, 1, 3], [4, 3, 5, 2, 1], [3, 2, 1], [2, 1], [1]] (fun d hd => hrest d (by omega)) ?_ (by decide) (by decide) (by decide) (by decide) (by decide)
      intro d hd
      interval_cases d
      · rw [Multiset.count_eq_zero.mpr (fun h => absurd (lam.parts_pos h) (by omega))]; decide
      · rw [le_antisymm (hrest 1 (by omega)) (one_le_count m1)]; decide
      · rw [le_antisymm (hrest 2 (by omega)) (one_le_count m2)]; decide
      · rw [le_antisymm (hrest 3 (by omega)) (one_le_count m3)]; decide
      · rw [Multiset.count_eq_zero.mpr n4]; decide
      · rw [ha]; decide
      · rw [le_antisymm (hrest 6 (by omega)) (one_le_count m6)]; decide
      · rw [Multiset.count_eq_zero.mpr n7]; decide
    by_cases m8 : 8 ∈ lam.parts
    swap
    · have n8 := m8
      refine finish lam 8 [7, 6, 5, 5, 3, 2, 1] [[7, 6, 3, 5, 4, 2, 1], [6, 4, 5, 2, 3, 1], [4, 5, 2, 3, 1], [5, 3, 4, 1, 2], [3, 2, 1], [2, 1], [1]] (fun d hd => hrest d (by omega)) ?_ (by decide) (by decide) (by decide) (by decide) (by decide)
      intro d hd
      interval_cases d
      · rw [Multiset.count_eq_zero.mpr (fun h => absurd (lam.parts_pos h) (by omega))]; decide
      · rw [le_antisymm (hrest 1 (by omega)) (one_le_count m1)]; decide
      · rw [le_antisymm (hrest 2 (by omega)) (one_le_count m2)]; decide
      · rw [le_antisymm (hrest 3 (by omega)) (one_le_count m3)]; decide
      · rw [Multiset.count_eq_zero.mpr n4]; decide
      · rw [ha]; decide
      · rw [le_antisymm (hrest 6 (by omega)) (one_le_count m6)]; decide
      · rw [le_antisymm (hrest 7 (by omega)) (one_le_count m7)]; decide
      · rw [Multiset.count_eq_zero.mpr n8]; decide
    exfalso
    refine not_wide_of lam [9, 8, 7, 6, 5, 5, 3, 2, 1] 5 ?_ (by decide) (by decide) hw
    intro x
    by_cases e9 : x = 9
    · subst e9; have := one_le_count m9; exact le_trans (by decide) this
    by_cases e8 : x = 8
    · subst e8; have := one_le_count m8; exact le_trans (by decide) this
    by_cases e7 : x = 7
    · subst e7; have := one_le_count m7; exact le_trans (by decide) this
    by_cases e6 : x = 6
    · subst e6; have := one_le_count m6; exact le_trans (by decide) this
    by_cases e5 : x = 5
    · subst e5; rw [ha]; decide
    by_cases e3 : x = 3
    · subst e3; have := one_le_count m3; exact le_trans (by decide) this
    by_cases e2 : x = 2
    · subst e2; have := one_le_count m2; exact le_trans (by decide) this
    by_cases e1 : x = 1
    · subst e1; have := one_le_count m1; exact le_trans (by decide) this
    simp only [List.count_cons, List.count_nil, beq_iff_eq]
    split_ifs <;> omega
  · -- 2, 4, no 3
    have n3 := m3
    have m8 : 8 ∈ lam.parts := by
      rcases hnf 3 (by norm_num) (by norm_num) with h | h
      · exact absurd h n3
      · simpa using h
    by_cases m6 : 6 ∈ lam.parts
    swap
    · have n6 := m6
      refine finish lam 6 [5, 5, 4, 2, 1] [[5, 4, 3, 2, 1], [4, 5, 1, 3, 2], [3, 2, 4, 1], [2, 1], [1]] (fun d hd => hrest d (by omega)) ?_ (by decide) (by decide) (by decide) (by decide) (by decide)
      intro d hd
      interval_cases d
      · rw [Multiset.count_eq_zero.mpr (fun h => absurd (lam.parts_pos h) (by omega))]; decide
      · rw [le_antisymm (hrest 1 (by omega)) (one_le_count m1)]; decide
      · rw [le_antisymm (hrest 2 (by omega)) (one_le_count m2)]; decide
      · rw [Multiset.count_eq_zero.mpr n3]; decide
      · rw [le_antisymm (hrest 4 (by omega)) (one_le_count m4)]; decide
      · rw [ha]; decide
      · rw [Multiset.count_eq_zero.mpr n6]; decide
    by_cases m7 : 7 ∈ lam.parts
    swap
    · have n7 := m7
      refine finish lam 7 [6, 5, 5, 4, 2, 1] [[6, 2, 5, 4, 3, 1], [5, 4, 1, 3, 2], [3, 5, 4, 2, 1], [4, 3, 2, 1], [2, 1], [1]] (fun d hd => hrest d (by omega)) ?_ (by decide) (by decide) (by decide) (by decide) (by decide)
      intro d hd
      interval_cases d
      · rw [Multiset.count_eq_zero.mpr (fun h => absurd (lam.parts_pos h) (by omega))]; decide
      · rw [le_antisymm (hrest 1 (by omega)) (one_le_count m1)]; decide
      · rw [le_antisymm (hrest 2 (by omega)) (one_le_count m2)]; decide
      · rw [Multiset.count_eq_zero.mpr n3]; decide
      · rw [le_antisymm (hrest 4 (by omega)) (one_le_count m4)]; decide
      · rw [ha]; decide
      · rw [le_antisymm (hrest 6 (by omega)) (one_le_count m6)]; decide
      · rw [Multiset.count_eq_zero.mpr n7]; decide
    exfalso
    refine not_wide_of lam [8, 7, 6, 5, 5, 4, 2, 1] 4 ?_ (by decide) (by decide) hw
    intro x
    by_cases e8 : x = 8
    · subst e8; have := one_le_count m8; exact le_trans (by decide) this
    by_cases e7 : x = 7
    · subst e7; have := one_le_count m7; exact le_trans (by decide) this
    by_cases e6 : x = 6
    · subst e6; have := one_le_count m6; exact le_trans (by decide) this
    by_cases e5 : x = 5
    · subst e5; rw [ha]; decide
    by_cases e4 : x = 4
    · subst e4; have := one_le_count m4; exact le_trans (by decide) this
    by_cases e2 : x = 2
    · subst e2; have := one_le_count m2; exact le_trans (by decide) this
    by_cases e1 : x = 1
    · subst e1; have := one_le_count m1; exact le_trans (by decide) this
    simp only [List.count_cons, List.count_nil, beq_iff_eq]
    split_ifs <;> omega
  · exact case_a5_lo12 n lam ha hrest hnf m1 m2 m3 m4
  · -- 3, 4, no 2
    have n2 := m2
    have m7 : 7 ∈ lam.parts := by
      rcases hnf 2 (by norm_num) (by norm_num) with h | h
      · exact absurd h n2
      · simpa using h
    by_cases m6 : 6 ∈ lam.parts
    swap
    · have n6 := m6
      refine finish lam 6 [5, 5, 4, 3, 1] [[2, 5, 4, 3, 1], [5, 4, 3, 1, 2], [4, 3, 1, 2], [3, 1, 2], [1]] (fun d hd => hrest d (by omega)) ?_ (by decide) (by decide) (by decide) (by decide) (by decide)
      intro d hd
      interval_cases d
      · rw [Multiset.count_eq_zero.mpr (fun h => absurd (lam.parts_pos h) (by omega))]; decide
      · rw [le_antisymm (hrest 1 (by omega)) (one_le_count m1)]; decide
      · rw [Multiset.count_eq_zero.mpr n2]; decide
      · rw [le_antisymm (hrest 3 (by omega)) (one_le_count m3)]; decide
      · rw [le_antisymm (hrest 4 (by omega)) (one_le_count m4)]; decide
      · rw [ha]; decide
      · rw [Multiset.count_eq_zero.mpr n6]; decide
    exfalso
    refine not_wide_of lam [7, 6, 5, 5, 4, 3, 1] 3 ?_ (by decide) (by decide) hw
    intro x
    by_cases e7 : x = 7
    · subst e7; have := one_le_count m7; exact le_trans (by decide) this
    by_cases e6 : x = 6
    · subst e6; have := one_le_count m6; exact le_trans (by decide) this
    by_cases e5 : x = 5
    · subst e5; rw [ha]; decide
    by_cases e4 : x = 4
    · subst e4; have := one_le_count m4; exact le_trans (by decide) this
    by_cases e3 : x = 3
    · subst e3; have := one_le_count m3; exact le_trans (by decide) this
    by_cases e1 : x = 1
    · subst e1; have := one_le_count m1; exact le_trans (by decide) this
    simp only [List.count_cons, List.count_nil, beq_iff_eq]
    split_ifs <;> omega
  · exact case_a5_lo13 n lam ha hrest hnf m1 m2 m3 m4
  · exact case_a5_lo14 n lam ha hrest hnf m1 m2 m3 m4
  · exact case_a5_lo1 n lam ha hrest hnf m1 m2 m3 m4

theorem c6S (S : ℕ → ℕ → ℕ) (hS : ∀ m L, S m L = if m % 2 = 0 ∧ L = m then 0 else if m % 2 = 0 ∧ L + 1 = m then 1 else if m % 2 = 1 ∧ L = m then 2 else if m % 2 = 1 ∧ L + 1 = m then 3 else if L % 2 = 0 then 4 else 5) (m L : ℕ) :
    S m L < 6 ∧ ((S m L = 0 ∧ m % 2 = 0 ∧ L = m) ∨ (S m L = 1 ∧ m % 2 = 0 ∧ L + 1 = m) ∨
      (S m L = 2 ∧ m % 2 = 1 ∧ L = m) ∨ (S m L = 3 ∧ m % 2 = 1 ∧ L + 1 = m) ∨
      (S m L = 4 ∧ L ≠ m ∧ L + 1 ≠ m ∧ L % 2 = 0) ∨ (S m L = 5 ∧ L ≠ m ∧ L + 1 ≠ m ∧ L % 2 = 1)) := by
  rw [hS]
  split_ifs <;> omega

theorem c6P1 (HK HV TV : List (List ℕ)) (CC : List ℕ)
    (S : ℕ → ℕ → ℕ) (hS : ∀ m L, S m L = if m % 2 = 0 ∧ L = m then 0 else if m % 2 = 0 ∧ L + 1 = m then 1 else if m % 2 = 1 ∧ L = m then 2 else if m % 2 = 1 ∧ L + 1 = m then 3 else if L % 2 = 0 then 4 else 5)
    (E : ℕ → ℕ → ℕ → ℕ) (hE : ∀ m L j, E m L j = if j < 6 then (if (HK.getD (S m L) []).getD j 0 = 1 then (HV.getD (S m L) []).getD j 0 else L - (HV.getD (S m L) []).getD j 0) else if L ≤ j + 6 then (TV.getD (S m L) []).getD (j + 6 - L) 0 else L + CC.getD (S m L) 0 - j)
    (fH : ∀ s < 6, ∀ j < 6, ((HK.getD s []).getD j 0 = 0 ∧ (HV.getD s []).getD j 0 ≤ 5 ∧ (HV.getD s []).getD j 0 + CC.getD s 0 ≤ 5 ∧ j ≤ (HV.getD s []).getD j 0 + 3 ∧ (s = 0 ∨ s = 2 → j ≤ (HV.getD s []).getD j 0 + 1) ∧ (s = 1 ∨ s = 3 → j ≤ (HV.getD s []).getD j 0 + 2)) ∨ ((HK.getD s []).getD j 0 = 1 ∧ 1 ≤ (HV.getD s []).getD j 0 ∧ (HV.getD s []).getD j 0 ≤ 8 ∧ (HV.getD s []).getD j 0 < 7 + CC.getD s 0 ∧ s < 4))
    (fC : ∀ s < 6, CC.getD s 0 ≤ 2 ∧ (s = 0 ∨ s = 2 → CC.getD s 0 ≤ 1) ∧ (4 ≤ s → CC.getD s 0 = 0))
    (fT : ∀ s < 6, ∀ r < 6, 1 ≤ (TV.getD s []).getD r 0 ∧ (TV.getD s []).getD r 0 ≤ 8 ∧ (TV.getD s []).getD r 0 < 7 + CC.getD s 0 ∧ (TV.getD s []).getD r 0 + r ≤ 9 ∧ (s = 0 ∨ s = 2 → (TV.getD s []).getD r 0 + r ≤ 7) ∧ (s = 1 ∨ s = 3 → (TV.getD s []).getD r 0 + r ≤ 8) ∧ (4 ≤ s → (TV.getD s []).getD r 0 ≤ 6))
    (fHi : ∀ s < 6, ∀ j < 6, ∀ j' < 6, (HK.getD s []).getD j 0 = (HK.getD s []).getD j' 0 → (HV.getD s []).getD j 0 = (HV.getD s []).getD j' 0 → j = j')
    (fTi : ∀ s < 6, ∀ r < 6, ∀ r' < 6, (TV.getD s []).getD r 0 = (TV.getD s []).getD r' 0 → r = r')
    (fHT : ∀ s < 6, ∀ j < 6, ∀ r < 6, (HK.getD s []).getD j 0 = 1 → (HV.getD s []).getD j 0 ≠ (TV.getD s []).getD r 0)
    (fP3a : ∀ s < 6, ∀ s' < 6, ∀ d < 6, (1 ≤ d ∧ s' ≠ 0 ∧ s' ≠ 2 ∧ (s' = 1 → s = 0 ∧ d = 1) ∧ (s' = 3 → s = 2 ∧ d = 1) ∧ (s = 0 ∧ d = 1 → s' = 1) ∧ (s = 2 ∧ d = 1 → s' = 3) ∧ (s + s / 2 + d + s' + s' / 2) % 2 = 0) → ∀ j < 6, ((HK.getD s []).getD j 0 = 0 → (HK.getD s' []).getD j 0 = 0 → (HV.getD s []).getD j 0 ≠ (HV.getD s' []).getD j 0 + d) ∧ ((HK.getD s []).getD j 0 = 1 → (HK.getD s' []).getD j 0 = 1 → (HV.getD s []).getD j 0 ≠ (HV.getD s' []).getD j 0))
    (fP3b : ∀ s < 6, ∀ s' < 6, ∀ d < 6, (1 ≤ d ∧ s' ≠ 0 ∧ s' ≠ 2 ∧ (s' = 1 → s = 0 ∧ d = 1) ∧ (s' = 3 → s = 2 ∧ d = 1) ∧ (s = 0 ∧ d = 1 → s' = 1) ∧ (s = 2 ∧ d = 1 → s' = 3) ∧ (s + s / 2 + d + s' + s' / 2) % 2 = 0) → CC.getD s' 0 ≠ CC.getD s 0 + d)
    (fP3c : ∀ s < 6, ∀ s' < 6, ∀ d < 6, (1 ≤ d ∧ s' ≠ 0 ∧ s' ≠ 2 ∧ (s' = 1 → s = 0 ∧ d = 1) ∧ (s' = 3 → s = 2 ∧ d = 1) ∧ (s = 0 ∧ d = 1 → s' = 1) ∧ (s = 2 ∧ d = 1 → s' = 3) ∧ (s + s / 2 + d + s' + s' / 2) % 2 = 0) → ∀ r' < 6, r' < d → (TV.getD s' []).getD r' 0 + r' ≠ CC.getD s 0 + d + 6)
    (fP3d : ∀ s < 6, ∀ s' < 6, ∀ d < 6, (1 ≤ d ∧ s' ≠ 0 ∧ s' ≠ 2 ∧ (s' = 1 → s = 0 ∧ d = 1) ∧ (s' = 3 → s = 2 ∧ d = 1) ∧ (s = 0 ∧ d = 1 → s' = 1) ∧ (s = 2 ∧ d = 1 → s' = 3) ∧ (s + s / 2 + d + s' + s' / 2) % 2 = 0) → ∀ r < 6, ∀ r' < 6, r' = r + d → (TV.getD s []).getD r 0 ≠ (TV.getD s' []).getD r' 0)
    (m L j : ℕ) (hm : 17 ≤ m) (hL : 15 ≤ L) (hLm : L ≤ m) (hj : j < L) :
    1 ≤ E m L j ∧ E m L j ≤ L ∧ E m L j + j ≤ m + 1 := by
  obtain ⟨hs, hsh⟩ := c6S S hS m L
  have a : j < 6 → _ := fun h => fH _ hs j h
  have b : j + 6 - L < 6 → _ := fun h => fT _ hs (j + 6 - L) h
  have c := fC _ hs
  rw [hE]
  split_ifs <;> omega

theorem c6S4 (S : ℕ → ℕ → ℕ) (hS : ∀ m L, S m L = if m % 2 = 0 ∧ L = m then 0 else if m % 2 = 0 ∧ L + 1 = m then 1 else if m % 2 = 1 ∧ L = m then 2 else if m % 2 = 1 ∧ L + 1 = m then 3 else if L % 2 = 0 then 4 else 5) (m L : ℕ) (h : L ≤ m) :
    (S m L < 4 → m ≤ L + 1) ∧ (S m L = 1 ∨ S m L = 3 → L + 1 = m) ∧ (S m L = 0 ∨ S m L = 2 → L = m) := by
  obtain ⟨-, h1⟩ := c6S S hS m L
  omega

theorem c6Pre (S : ℕ → ℕ → ℕ) (hS : ∀ m L, S m L = if m % 2 = 0 ∧ L = m then 0 else if m % 2 = 0 ∧ L + 1 = m then 1 else if m % 2 = 1 ∧ L = m then 2 else if m % 2 = 1 ∧ L + 1 = m then 3 else if L % 2 = 0 then 4 else 5) (m L L' : ℕ) (h : L' < L) (hLm : L ≤ m) :
    (1 ≤ (L - L') ∧ S m L' ≠ 0 ∧ S m L' ≠ 2 ∧ (S m L' = 1 → S m L = 0 ∧ (L - L') = 1) ∧ (S m L' = 3 → S m L = 2 ∧ (L - L') = 1) ∧ (S m L = 0 ∧ (L - L') = 1 → S m L' = 1) ∧ (S m L = 2 ∧ (L - L') = 1 → S m L' = 3) ∧ (S m L + S m L / 2 + (L - L') + S m L' + S m L' / 2) % 2 = 0) := by
  obtain ⟨-, h1⟩ := c6S S hS m L
  obtain ⟨-, h2⟩ := c6S S hS m L'
  omega

theorem c6R (HK HV TV : List (List ℕ)) (CC : List ℕ) (S : ℕ → ℕ → ℕ)
    (E : ℕ → ℕ → ℕ → ℕ) (hE : ∀ m L j, E m L j = if j < 6 then (if (HK.getD (S m L) []).getD j 0 = 1 then (HV.getD (S m L) []).getD j 0 else L - (HV.getD (S m L) []).getD j 0) else if L ≤ j + 6 then (TV.getD (S m L) []).getD (j + 6 - L) 0 else L + CC.getD (S m L) 0 - j) (m L j : ℕ) (hj : j < L) :
    (j < 6 ∧ (HK.getD (S m L) []).getD j 0 = 1 ∧ E m L j = (HV.getD (S m L) []).getD j 0) ∨
    (j < 6 ∧ (HK.getD (S m L) []).getD j 0 ≠ 1 ∧ E m L j = L - (HV.getD (S m L) []).getD j 0) ∨
    (6 ≤ j ∧ ∃ r, r < 6 ∧ j + 6 = L + r ∧ E m L j = (TV.getD (S m L) []).getD r 0) ∨
    (6 ≤ j ∧ j + 6 < L ∧ E m L j + j = L + CC.getD (S m L) 0) := by
  by_cases h6 : j < 6
  · by_cases hk : (HK.getD (S m L) []).getD j 0 = 1
    · exact Or.inl ⟨h6, hk, by rw [hE, if_pos h6, if_pos hk]⟩
    · exact Or.inr (Or.inl ⟨h6, hk, by rw [hE, if_pos h6, if_neg hk]⟩)
  · by_cases hl : L ≤ j + 6
    · refine Or.inr (Or.inr (Or.inl ⟨by omega, j + 6 - L, by omega, by omega, ?_⟩))
      rw [hE, if_neg h6, if_pos hl]
    · refine Or.inr (Or.inr (Or.inr ⟨by omega, by omega, ?_⟩))
      rw [hE, if_neg h6, if_neg hl]
      omega

set_option maxHeartbeats 1000000 in
theorem c6P2 (HK HV TV : List (List ℕ)) (CC : List ℕ)
    (S : ℕ → ℕ → ℕ) (hS : ∀ m L, S m L = if m % 2 = 0 ∧ L = m then 0 else if m % 2 = 0 ∧ L + 1 = m then 1 else if m % 2 = 1 ∧ L = m then 2 else if m % 2 = 1 ∧ L + 1 = m then 3 else if L % 2 = 0 then 4 else 5)
    (E : ℕ → ℕ → ℕ → ℕ) (hE : ∀ m L j, E m L j = if j < 6 then (if (HK.getD (S m L) []).getD j 0 = 1 then (HV.getD (S m L) []).getD j 0 else L - (HV.getD (S m L) []).getD j 0) else if L ≤ j + 6 then (TV.getD (S m L) []).getD (j + 6 - L) 0 else L + CC.getD (S m L) 0 - j)
    (fH : ∀ s < 6, ∀ j < 6, ((HK.getD s []).getD j 0 = 0 ∧ (HV.getD s []).getD j 0 ≤ 5 ∧ (HV.getD s []).getD j 0 + CC.getD s 0 ≤ 5 ∧ j ≤ (HV.getD s []).getD j 0 + 3 ∧ (s = 0 ∨ s = 2 → j ≤ (HV.getD s []).getD j 0 + 1) ∧ (s = 1 ∨ s = 3 → j ≤ (HV.getD s []).getD j 0 + 2)) ∨ ((HK.getD s []).getD j 0 = 1 ∧ 1 ≤ (HV.getD s []).getD j 0 ∧ (HV.getD s []).getD j 0 ≤ 8 ∧ (HV.getD s []).getD j 0 < 7 + CC.getD s 0 ∧ s < 4))
    (fC : ∀ s < 6, CC.getD s 0 ≤ 2 ∧ (s = 0 ∨ s = 2 → CC.getD s 0 ≤ 1) ∧ (4 ≤ s → CC.getD s 0 = 0))
    (fT : ∀ s < 6, ∀ r < 6, 1 ≤ (TV.getD s []).getD r 0 ∧ (TV.getD s []).getD r 0 ≤ 8 ∧ (TV.getD s []).getD r 0 < 7 + CC.getD s 0 ∧ (TV.getD s []).getD r 0 + r ≤ 9 ∧ (s = 0 ∨ s = 2 → (TV.getD s []).getD r 0 + r ≤ 7) ∧ (s = 1 ∨ s = 3 → (TV.getD s []).getD r 0 + r ≤ 8) ∧ (4 ≤ s → (TV.getD s []).getD r 0 ≤ 6))
    (fHi : ∀ s < 6, ∀ j < 6, ∀ j' < 6, (HK.getD s []).getD j 0 = (HK.getD s []).getD j' 0 → (HV.getD s []).getD j 0 = (HV.getD s []).getD j' 0 → j = j')
    (fTi : ∀ s < 6, ∀ r < 6, ∀ r' < 6, (TV.getD s []).getD r 0 = (TV.getD s []).getD r' 0 → r = r')
    (fHT : ∀ s < 6, ∀ j < 6, ∀ r < 6, (HK.getD s []).getD j 0 = 1 → (HV.getD s []).getD j 0 ≠ (TV.getD s []).getD r 0)
    (fP3a : ∀ s < 6, ∀ s' < 6, ∀ d < 6, (1 ≤ d ∧ s' ≠ 0 ∧ s' ≠ 2 ∧ (s' = 1 → s = 0 ∧ d = 1) ∧ (s' = 3 → s = 2 ∧ d = 1) ∧ (s = 0 ∧ d = 1 → s' = 1) ∧ (s = 2 ∧ d = 1 → s' = 3) ∧ (s + s / 2 + d + s' + s' / 2) % 2 = 0) → ∀ j < 6, ((HK.getD s []).getD j 0 = 0 → (HK.getD s' []).getD j 0 = 0 → (HV.getD s []).getD j 0 ≠ (HV.getD s' []).getD j 0 + d) ∧ ((HK.getD s []).getD j 0 = 1 → (HK.getD s' []).getD j 0 = 1 → (HV.getD s []).getD j 0 ≠ (HV.getD s' []).getD j 0))
    (fP3b : ∀ s < 6, ∀ s' < 6, ∀ d < 6, (1 ≤ d ∧ s' ≠ 0 ∧ s' ≠ 2 ∧ (s' = 1 → s = 0 ∧ d = 1) ∧ (s' = 3 → s = 2 ∧ d = 1) ∧ (s = 0 ∧ d = 1 → s' = 1) ∧ (s = 2 ∧ d = 1 → s' = 3) ∧ (s + s / 2 + d + s' + s' / 2) % 2 = 0) → CC.getD s' 0 ≠ CC.getD s 0 + d)
    (fP3c : ∀ s < 6, ∀ s' < 6, ∀ d < 6, (1 ≤ d ∧ s' ≠ 0 ∧ s' ≠ 2 ∧ (s' = 1 → s = 0 ∧ d = 1) ∧ (s' = 3 → s = 2 ∧ d = 1) ∧ (s = 0 ∧ d = 1 → s' = 1) ∧ (s = 2 ∧ d = 1 → s' = 3) ∧ (s + s / 2 + d + s' + s' / 2) % 2 = 0) → ∀ r' < 6, r' < d → (TV.getD s' []).getD r' 0 + r' ≠ CC.getD s 0 + d + 6)
    (fP3d : ∀ s < 6, ∀ s' < 6, ∀ d < 6, (1 ≤ d ∧ s' ≠ 0 ∧ s' ≠ 2 ∧ (s' = 1 → s = 0 ∧ d = 1) ∧ (s' = 3 → s = 2 ∧ d = 1) ∧ (s = 0 ∧ d = 1 → s' = 1) ∧ (s = 2 ∧ d = 1 → s' = 3) ∧ (s + s / 2 + d + s' + s' / 2) % 2 = 0) → ∀ r < 6, ∀ r' < 6, r' = r + d → (TV.getD s []).getD r 0 ≠ (TV.getD s' []).getD r' 0)
    (m L j j' : ℕ) (hm : 17 ≤ m) (hL : 15 ≤ L) (hLm : L ≤ m) (hj : j < L) (hj' : j' < L)
    (h0 : E m L j = E m L j') : j = j' := by
  obtain ⟨hs, -⟩ := c6S S hS m L
  have c := fC _ hs
  rcases c6R HK HV TV CC S E hE m L j hj with ⟨u6, uk, ue⟩ | ⟨u6, uk, ue⟩ | ⟨u6, ur, ur6, urj, ue⟩ | ⟨u6, um, ue⟩ <;>
    rcases c6R HK HV TV CC S E hE m L j' hj' with ⟨w6, wk, we⟩ | ⟨w6, wk, we⟩ | ⟨w6, wr, wr6, wrj, we⟩ | ⟨w6, wm, we⟩
  · have uf := fH _ hs j u6
    have wf := fH _ hs j' w6
    have g := fHi _ hs j u6 j' w6
    omega
  · have uf := fH _ hs j u6
    have wf := fH _ hs j' w6
    have g := fHi _ hs j u6 j' w6
    omega
  · have uf := fH _ hs j u6
    have wf := fT _ hs wr wr6
    have g := fHT _ hs j u6 wr wr6 uk
    omega
  · have uf := fH _ hs j u6
    omega
  · have uf := fH _ hs j u6
    have wf := fH _ hs j' w6
    have g := fHi _ hs j u6 j' w6
    omega
  · have uf := fH _ hs j u6
    have wf := fH _ hs j' w6
    have g := fHi _ hs j u6 j' w6
    omega
  · have uf := fH _ hs j u6
    have wf := fT _ hs wr wr6
    omega
  · have uf := fH _ hs j u6
    omega
  · have uf := fT _ hs ur ur6
    have wf := fH _ hs j' w6
    have g := fHT _ hs j' w6 ur ur6 wk
    omega
  · have uf := fT _ hs ur ur6
    have wf := fH _ hs j' w6
    omega
  · have uf := fT _ hs ur ur6
    have wf := fT _ hs wr wr6
    have g := fTi _ hs ur ur6 wr wr6
    omega
  · have uf := fT _ hs ur ur6
    omega
  · have wf := fH _ hs j' w6
    omega
  · have wf := fH _ hs j' w6
    omega
  · have wf := fT _ hs wr wr6
    omega
  · omega

set_option maxHeartbeats 1000000 in
theorem c6P3 (HK HV TV : List (List ℕ)) (CC : List ℕ)
    (S : ℕ → ℕ → ℕ) (hS : ∀ m L, S m L = if m % 2 = 0 ∧ L = m then 0 else if m % 2 = 0 ∧ L + 1 = m then 1 else if m % 2 = 1 ∧ L = m then 2 else if m % 2 = 1 ∧ L + 1 = m then 3 else if L % 2 = 0 then 4 else 5)
    (E : ℕ → ℕ → ℕ → ℕ) (hE : ∀ m L j, E m L j = if j < 6 then (if (HK.getD (S m L) []).getD j 0 = 1 then (HV.getD (S m L) []).getD j 0 else L - (HV.getD (S m L) []).getD j 0) else if L ≤ j + 6 then (TV.getD (S m L) []).getD (j + 6 - L) 0 else L + CC.getD (S m L) 0 - j)
    (fH : ∀ s < 6, ∀ j < 6, ((HK.getD s []).getD j 0 = 0 ∧ (HV.getD s []).getD j 0 ≤ 5 ∧ (HV.getD s []).getD j 0 + CC.getD s 0 ≤ 5 ∧ j ≤ (HV.getD s []).getD j 0 + 3 ∧ (s = 0 ∨ s = 2 → j ≤ (HV.getD s []).getD j 0 + 1) ∧ (s = 1 ∨ s = 3 → j ≤ (HV.getD s []).getD j 0 + 2)) ∨ ((HK.getD s []).getD j 0 = 1 ∧ 1 ≤ (HV.getD s []).getD j 0 ∧ (HV.getD s []).getD j 0 ≤ 8 ∧ (HV.getD s []).getD j 0 < 7 + CC.getD s 0 ∧ s < 4))
    (fC : ∀ s < 6, CC.getD s 0 ≤ 2 ∧ (s = 0 ∨ s = 2 → CC.getD s 0 ≤ 1) ∧ (4 ≤ s → CC.getD s 0 = 0))
    (fT : ∀ s < 6, ∀ r < 6, 1 ≤ (TV.getD s []).getD r 0 ∧ (TV.getD s []).getD r 0 ≤ 8 ∧ (TV.getD s []).getD r 0 < 7 + CC.getD s 0 ∧ (TV.getD s []).getD r 0 + r ≤ 9 ∧ (s = 0 ∨ s = 2 → (TV.getD s []).getD r 0 + r ≤ 7) ∧ (s = 1 ∨ s = 3 → (TV.getD s []).getD r 0 + r ≤ 8) ∧ (4 ≤ s → (TV.getD s []).getD r 0 ≤ 6))
    (fHi : ∀ s < 6, ∀ j < 6, ∀ j' < 6, (HK.getD s []).getD j 0 = (HK.getD s []).getD j' 0 → (HV.getD s []).getD j 0 = (HV.getD s []).getD j' 0 → j = j')
    (fTi : ∀ s < 6, ∀ r < 6, ∀ r' < 6, (TV.getD s []).getD r 0 = (TV.getD s []).getD r' 0 → r = r')
    (fHT : ∀ s < 6, ∀ j < 6, ∀ r < 6, (HK.getD s []).getD j 0 = 1 → (HV.getD s []).getD j 0 ≠ (TV.getD s []).getD r 0)
    (fP3a : ∀ s < 6, ∀ s' < 6, ∀ d < 6, (1 ≤ d ∧ s' ≠ 0 ∧ s' ≠ 2 ∧ (s' = 1 → s = 0 ∧ d = 1) ∧ (s' = 3 → s = 2 ∧ d = 1) ∧ (s = 0 ∧ d = 1 → s' = 1) ∧ (s = 2 ∧ d = 1 → s' = 3) ∧ (s + s / 2 + d + s' + s' / 2) % 2 = 0) → ∀ j < 6, ((HK.getD s []).getD j 0 = 0 → (HK.getD s' []).getD j 0 = 0 → (HV.getD s []).getD j 0 ≠ (HV.getD s' []).getD j 0 + d) ∧ ((HK.getD s []).getD j 0 = 1 → (HK.getD s' []).getD j 0 = 1 → (HV.getD s []).getD j 0 ≠ (HV.getD s' []).getD j 0))
    (fP3b : ∀ s < 6, ∀ s' < 6, ∀ d < 6, (1 ≤ d ∧ s' ≠ 0 ∧ s' ≠ 2 ∧ (s' = 1 → s = 0 ∧ d = 1) ∧ (s' = 3 → s = 2 ∧ d = 1) ∧ (s = 0 ∧ d = 1 → s' = 1) ∧ (s = 2 ∧ d = 1 → s' = 3) ∧ (s + s / 2 + d + s' + s' / 2) % 2 = 0) → CC.getD s' 0 ≠ CC.getD s 0 + d)
    (fP3c : ∀ s < 6, ∀ s' < 6, ∀ d < 6, (1 ≤ d ∧ s' ≠ 0 ∧ s' ≠ 2 ∧ (s' = 1 → s = 0 ∧ d = 1) ∧ (s' = 3 → s = 2 ∧ d = 1) ∧ (s = 0 ∧ d = 1 → s' = 1) ∧ (s = 2 ∧ d = 1 → s' = 3) ∧ (s + s / 2 + d + s' + s' / 2) % 2 = 0) → ∀ r' < 6, r' < d → (TV.getD s' []).getD r' 0 + r' ≠ CC.getD s 0 + d + 6)
    (fP3d : ∀ s < 6, ∀ s' < 6, ∀ d < 6, (1 ≤ d ∧ s' ≠ 0 ∧ s' ≠ 2 ∧ (s' = 1 → s = 0 ∧ d = 1) ∧ (s' = 3 → s = 2 ∧ d = 1) ∧ (s = 0 ∧ d = 1 → s' = 1) ∧ (s = 2 ∧ d = 1 → s' = 3) ∧ (s + s / 2 + d + s' + s' / 2) % 2 = 0) → ∀ r < 6, ∀ r' < 6, r' = r + d → (TV.getD s []).getD r 0 ≠ (TV.getD s' []).getD r' 0)
    (m L L' j : ℕ) (hm : 17 ≤ m) (hL : 15 ≤ L') (hLL : L' < L) (hLm : L ≤ m) (hj : j < L') :
    E m L j ≠ E m L' j := by
  obtain ⟨hs, -⟩ := c6S S hS m L
  obtain ⟨hs', -⟩ := c6S S hS m L'
  have z := c6S4 S hS m L hLm
  have z' := c6S4 S hS m L' (by omega)
  have c := fC _ hs
  have c' := fC _ hs'
  intro h0
  rcases c6R HK HV TV CC S E hE m L j (by omega) with ⟨u6, uk, ue⟩ | ⟨u6, uk, ue⟩ | ⟨u6, ur, ur6, urj, ue⟩ | ⟨u6, um, ue⟩ <;>
    rcases c6R HK HV TV CC S E hE m L' j hj with ⟨w6, wk, we⟩ | ⟨w6, wk, we⟩ | ⟨w6, wr, wr6, wrj, we⟩ | ⟨w6, wm, we⟩
  · have uf := fH _ hs j u6
    have wf := fH _ hs' j w6
    by_cases hd : L - L' < 6
    · have q := fP3a _ hs _ hs' _ hd (c6Pre S hS m L L' hLL hLm) j u6
      omega
    · omega
  · have uf := fH _ hs j u6
    have wf := fH _ hs' j w6
    by_cases hd : L - L' < 6
    · have q := fP3a _ hs _ hs' _ hd (c6Pre S hS m L L' hLL hLm) j u6
      omega
    · omega
  · omega
  · omega
  · have uf := fH _ hs j u6
    have wf := fH _ hs' j w6
    by_cases hd : L - L' < 6
    · have q := fP3a _ hs _ hs' _ hd (c6Pre S hS m L L' hLL hLm) j u6
      omega
    · omega
  · have uf := fH _ hs j u6
    have wf := fH _ hs' j w6
    by_cases hd : L - L' < 6
    · have q := fP3a _ hs _ hs' _ hd (c6Pre S hS m L L' hLL hLm) j u6
      omega
    · omega
  · omega
  · omega
  · omega
  · omega
  · have uf := fT _ hs ur ur6
    have wf := fT _ hs' wr wr6
    by_cases hd : L - L' < 6
    · have q := fP3d _ hs _ hs' _ hd (c6Pre S hS m L L' hLL hLm) ur ur6 wr wr6 (by omega)
      omega
    · omega
  · omega
  · omega
  · omega
  · have wf := fT _ hs' wr wr6
    by_cases hd : L - L' < 6
    · have q := fP3c _ hs _ hs' _ hd (c6Pre S hS m L L' hLL hLm) wr wr6 (by omega)
      omega
    · omega
  · by_cases hd : L - L' < 6
    · have q := fP3b _ hs _ hs' _ hd (c6Pre S hS m L L' hLL hLm)
      omega
    · omega

set_option synthInstance.maxHeartbeats 400000 in
set_option synthInstance.maxSize 4096 in
theorem c6lo1_fH : ∀ s < 6, ∀ j < 6, ((([[0, 0, 0, 1, 0, 0], [0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0], [0, 1, 0, 1, 0, 0], [0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0]] : List (List ℕ)).getD s []).getD j 0 = 0 ∧ (([[1, 0, 2, 6, 3, 4], [2, 1, 0, 3, 4, 5], [1, 0, 2, 3, 4, 5], [1, 5, 0, 6, 2, 3], [0, 2, 1, 4, 5, 3], [4, 0, 1, 2, 3, 5]] : List (List ℕ)).getD s []).getD j 0 ≤ 5 ∧ (([[1, 0, 2, 6, 3, 4], [2, 1, 0, 3, 4, 5], [1, 0, 2, 3, 4, 5], [1, 5, 0, 6, 2, 3], [0, 2, 1, 4, 5, 3], [4, 0, 1, 2, 3, 5]] : List (List ℕ)).getD s []).getD j 0 + ([1, 0, 0, 2, 0, 0] : List ℕ).getD s 0 ≤ 5 ∧ j ≤ (([[1, 0, 2, 6, 3, 4], [2, 1, 0, 3, 4, 5], [1, 0, 2, 3, 4, 5], [1, 5, 0, 6, 2, 3], [0, 2, 1, 4, 5, 3], [4, 0, 1, 2, 3, 5]] : List (List ℕ)).getD s []).getD j 0 + 3 ∧ (s = 0 ∨ s = 2 → j ≤ (([[1, 0, 2, 6, 3, 4], [2, 1, 0, 3, 4, 5], [1, 0, 2, 3, 4, 5], [1, 5, 0, 6, 2, 3], [0, 2, 1, 4, 5, 3], [4, 0, 1, 2, 3, 5]] : List (List ℕ)).getD s []).getD j 0 + 1) ∧ (s = 1 ∨ s = 3 → j ≤ (([[1, 0, 2, 6, 3, 4], [2, 1, 0, 3, 4, 5], [1, 0, 2, 3, 4, 5], [1, 5, 0, 6, 2, 3], [0, 2, 1, 4, 5, 3], [4, 0, 1, 2, 3, 5]] : List (List ℕ)).getD s []).getD j 0 + 2)) ∨ ((([[0, 0, 0, 1, 0, 0], [0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0], [0, 1, 0, 1, 0, 0], [0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0]] : List (List ℕ)).getD s []).getD j 0 = 1 ∧ 1 ≤ (([[1, 0, 2, 6, 3, 4], [2, 1, 0, 3, 4, 5], [1, 0, 2, 3, 4, 5], [1, 5, 0, 6, 2, 3], [0, 2, 1, 4, 5, 3], [4, 0, 1, 2, 3, 5]] : List (List ℕ)).getD s []).getD j 0 ∧ (([[1, 0, 2, 6, 3, 4], [2, 1, 0, 3, 4, 5], [1, 0, 2, 3, 4, 5], [1, 5, 0, 6, 2, 3], [0, 2, 1, 4, 5, 3], [4, 0, 1, 2, 3, 5]] : List (List ℕ)).getD s []).getD j 0 ≤ 8 ∧ (([[1, 0, 2, 6, 3, 4], [2, 1, 0, 3, 4, 5], [1, 0, 2, 3, 4, 5], [1, 5, 0, 6, 2, 3], [0, 2, 1, 4, 5, 3], [4, 0, 1, 2, 3, 5]] : List (List ℕ)).getD s []).getD j 0 < 7 + ([1, 0, 0, 2, 0, 0] : List ℕ).getD s 0 ∧ s < 4) := by decide

set_option synthInstance.maxHeartbeats 400000 in
set_option synthInstance.maxSize 4096 in
theorem c6lo1_fC : ∀ s < 6, ([1, 0, 0, 2, 0, 0] : List ℕ).getD s 0 ≤ 2 ∧ (s = 0 ∨ s = 2 → ([1, 0, 0, 2, 0, 0] : List ℕ).getD s 0 ≤ 1) ∧ (4 ≤ s → ([1, 0, 0, 2, 0, 0] : List ℕ).getD s 0 = 0) := by decide

set_option synthInstance.maxHeartbeats 400000 in
set_option synthInstance.maxSize 4096 in
theorem c6lo1_fT : ∀ s < 6, ∀ r < 6, 1 ≤ (([[7, 5, 1, 4, 3, 2], [4, 3, 6, 5, 1, 2], [4, 6, 5, 3, 1, 2], [8, 7, 3, 4, 1, 2], [1, 5, 6, 2, 4, 3], [4, 3, 6, 5, 1, 2]] : List (List ℕ)).getD s []).getD r 0 ∧ (([[7, 5, 1, 4, 3, 2], [4, 3, 6, 5, 1, 2], [4, 6, 5, 3, 1, 2], [8, 7, 3, 4, 1, 2], [1, 5, 6, 2, 4, 3], [4, 3, 6, 5, 1, 2]] : List (List ℕ)).getD s []).getD r 0 ≤ 8 ∧ (([[7, 5, 1, 4, 3, 2], [4, 3, 6, 5, 1, 2], [4, 6, 5, 3, 1, 2], [8, 7, 3, 4, 1, 2], [1, 5, 6, 2, 4, 3], [4, 3, 6, 5, 1, 2]] : List (List ℕ)).getD s []).getD r 0 < 7 + ([1, 0, 0, 2, 0, 0] : List ℕ).getD s 0 ∧ (([[7, 5, 1, 4, 3, 2], [4, 3, 6, 5, 1, 2], [4, 6, 5, 3, 1, 2], [8, 7, 3, 4, 1, 2], [1, 5, 6, 2, 4, 3], [4, 3, 6, 5, 1, 2]] : List (List ℕ)).getD s []).getD r 0 + r ≤ 9 ∧ (s = 0 ∨ s = 2 → (([[7, 5, 1, 4, 3, 2], [4, 3, 6, 5, 1, 2], [4, 6, 5, 3, 1, 2], [8, 7, 3, 4, 1, 2], [1, 5, 6, 2, 4, 3], [4, 3, 6, 5, 1, 2]] : List (List ℕ)).getD s []).getD r 0 + r ≤ 7) ∧ (s = 1 ∨ s = 3 → (([[7, 5, 1, 4, 3, 2], [4, 3, 6, 5, 1, 2], [4, 6, 5, 3, 1, 2], [8, 7, 3, 4, 1, 2], [1, 5, 6, 2, 4, 3], [4, 3, 6, 5, 1, 2]] : List (List ℕ)).getD s []).getD r 0 + r ≤ 8) ∧ (4 ≤ s → (([[7, 5, 1, 4, 3, 2], [4, 3, 6, 5, 1, 2], [4, 6, 5, 3, 1, 2], [8, 7, 3, 4, 1, 2], [1, 5, 6, 2, 4, 3], [4, 3, 6, 5, 1, 2]] : List (List ℕ)).getD s []).getD r 0 ≤ 6) := by decide

set_option synthInstance.maxHeartbeats 400000 in
set_option synthInstance.maxSize 4096 in
theorem c6lo1_fHi : ∀ s < 6, ∀ j < 6, ∀ j' < 6, (([[0, 0, 0, 1, 0, 0], [0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0], [0, 1, 0, 1, 0, 0], [0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0]] : List (List ℕ)).getD s []).getD j 0 = (([[0, 0, 0, 1, 0, 0], [0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0], [0, 1, 0, 1, 0, 0], [0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0]] : List (List ℕ)).getD s []).getD j' 0 → (([[1, 0, 2, 6, 3, 4], [2, 1, 0, 3, 4, 5], [1, 0, 2, 3, 4, 5], [1, 5, 0, 6, 2, 3], [0, 2, 1, 4, 5, 3], [4, 0, 1, 2, 3, 5]] : List (List ℕ)).getD s []).getD j 0 = (([[1, 0, 2, 6, 3, 4], [2, 1, 0, 3, 4, 5], [1, 0, 2, 3, 4, 5], [1, 5, 0, 6, 2, 3], [0, 2, 1, 4, 5, 3], [4, 0, 1, 2, 3, 5]] : List (List ℕ)).getD s []).getD j' 0 → j = j' := by decide

set_option synthInstance.maxHeartbeats 400000 in
set_option synthInstance.maxSize 4096 in
theorem c6lo1_fTi : ∀ s < 6, ∀ r < 6, ∀ r' < 6, (([[7, 5, 1, 4, 3, 2], [4, 3, 6, 5, 1, 2], [4, 6, 5, 3, 1, 2], [8, 7, 3, 4, 1, 2], [1, 5, 6, 2, 4, 3], [4, 3, 6, 5, 1, 2]] : List (List ℕ)).getD s []).getD r 0 = (([[7, 5, 1, 4, 3, 2], [4, 3, 6, 5, 1, 2], [4, 6, 5, 3, 1, 2], [8, 7, 3, 4, 1, 2], [1, 5, 6, 2, 4, 3], [4, 3, 6, 5, 1, 2]] : List (List ℕ)).getD s []).getD r' 0 → r = r' := by decide

set_option synthInstance.maxHeartbeats 400000 in
set_option synthInstance.maxSize 4096 in
theorem c6lo1_fHT : ∀ s < 6, ∀ j < 6, ∀ r < 6, (([[0, 0, 0, 1, 0, 0], [0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0], [0, 1, 0, 1, 0, 0], [0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0]] : List (List ℕ)).getD s []).getD j 0 = 1 → (([[1, 0, 2, 6, 3, 4], [2, 1, 0, 3, 4, 5], [1, 0, 2, 3, 4, 5], [1, 5, 0, 6, 2, 3], [0, 2, 1, 4, 5, 3], [4, 0, 1, 2, 3, 5]] : List (List ℕ)).getD s []).getD j 0 ≠ (([[7, 5, 1, 4, 3, 2], [4, 3, 6, 5, 1, 2], [4, 6, 5, 3, 1, 2], [8, 7, 3, 4, 1, 2], [1, 5, 6, 2, 4, 3], [4, 3, 6, 5, 1, 2]] : List (List ℕ)).getD s []).getD r 0 := by decide

set_option synthInstance.maxHeartbeats 400000 in
set_option synthInstance.maxSize 4096 in
theorem c6lo1_fP3a : ∀ s < 6, ∀ s' < 6, ∀ d < 6, (1 ≤ d ∧ s' ≠ 0 ∧ s' ≠ 2 ∧ (s' = 1 → s = 0 ∧ d = 1) ∧ (s' = 3 → s = 2 ∧ d = 1) ∧ (s = 0 ∧ d = 1 → s' = 1) ∧ (s = 2 ∧ d = 1 → s' = 3) ∧ (s + s / 2 + d + s' + s' / 2) % 2 = 0) → ∀ j < 6, ((([[0, 0, 0, 1, 0, 0], [0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0], [0, 1, 0, 1, 0, 0], [0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0]] : List (List ℕ)).getD s []).getD j 0 = 0 → (([[0, 0, 0, 1, 0, 0], [0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0], [0, 1, 0, 1, 0, 0], [0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0]] : List (List ℕ)).getD s' []).getD j 0 = 0 → (([[1, 0, 2, 6, 3, 4], [2, 1, 0, 3, 4, 5], [1, 0, 2, 3, 4, 5], [1, 5, 0, 6, 2, 3], [0, 2, 1, 4, 5, 3], [4, 0, 1, 2, 3, 5]] : List (List ℕ)).getD s []).getD j 0 ≠ (([[1, 0, 2, 6, 3, 4], [2, 1, 0, 3, 4, 5], [1, 0, 2, 3, 4, 5], [1, 5, 0, 6, 2, 3], [0, 2, 1, 4, 5, 3], [4, 0, 1, 2, 3, 5]] : List (List ℕ)).getD s' []).getD j 0 + d) ∧ ((([[0, 0, 0, 1, 0, 0], [0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0], [0, 1, 0, 1, 0, 0], [0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0]] : List (List ℕ)).getD s []).getD j 0 = 1 → (([[0, 0, 0, 1, 0, 0], [0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0], [0, 1, 0, 1, 0, 0], [0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0]] : List (List ℕ)).getD s' []).getD j 0 = 1 → (([[1, 0, 2, 6, 3, 4], [2, 1, 0, 3, 4, 5], [1, 0, 2, 3, 4, 5], [1, 5, 0, 6, 2, 3], [0, 2, 1, 4, 5, 3], [4, 0, 1, 2, 3, 5]] : List (List ℕ)).getD s []).getD j 0 ≠ (([[1, 0, 2, 6, 3, 4], [2, 1, 0, 3, 4, 5], [1, 0, 2, 3, 4, 5], [1, 5, 0, 6, 2, 3], [0, 2, 1, 4, 5, 3], [4, 0, 1, 2, 3, 5]] : List (List ℕ)).getD s' []).getD j 0) := by decide

set_option synthInstance.maxHeartbeats 400000 in
set_option synthInstance.maxSize 4096 in
theorem c6lo1_fP3b : ∀ s < 6, ∀ s' < 6, ∀ d < 6, (1 ≤ d ∧ s' ≠ 0 ∧ s' ≠ 2 ∧ (s' = 1 → s = 0 ∧ d = 1) ∧ (s' = 3 → s = 2 ∧ d = 1) ∧ (s = 0 ∧ d = 1 → s' = 1) ∧ (s = 2 ∧ d = 1 → s' = 3) ∧ (s + s / 2 + d + s' + s' / 2) % 2 = 0) → ([1, 0, 0, 2, 0, 0] : List ℕ).getD s' 0 ≠ ([1, 0, 0, 2, 0, 0] : List ℕ).getD s 0 + d := by decide

set_option synthInstance.maxHeartbeats 400000 in
set_option synthInstance.maxSize 4096 in
theorem c6lo1_fP3c : ∀ s < 6, ∀ s' < 6, ∀ d < 6, (1 ≤ d ∧ s' ≠ 0 ∧ s' ≠ 2 ∧ (s' = 1 → s = 0 ∧ d = 1) ∧ (s' = 3 → s = 2 ∧ d = 1) ∧ (s = 0 ∧ d = 1 → s' = 1) ∧ (s = 2 ∧ d = 1 → s' = 3) ∧ (s + s / 2 + d + s' + s' / 2) % 2 = 0) → ∀ r' < 6, r' < d → (([[7, 5, 1, 4, 3, 2], [4, 3, 6, 5, 1, 2], [4, 6, 5, 3, 1, 2], [8, 7, 3, 4, 1, 2], [1, 5, 6, 2, 4, 3], [4, 3, 6, 5, 1, 2]] : List (List ℕ)).getD s' []).getD r' 0 + r' ≠ ([1, 0, 0, 2, 0, 0] : List ℕ).getD s 0 + d + 6 := by decide

set_option synthInstance.maxHeartbeats 400000 in
set_option synthInstance.maxSize 4096 in
theorem c6lo1_fP3d : ∀ s < 6, ∀ s' < 6, ∀ d < 6, (1 ≤ d ∧ s' ≠ 0 ∧ s' ≠ 2 ∧ (s' = 1 → s = 0 ∧ d = 1) ∧ (s' = 3 → s = 2 ∧ d = 1) ∧ (s = 0 ∧ d = 1 → s' = 1) ∧ (s = 2 ∧ d = 1 → s' = 3) ∧ (s + s / 2 + d + s' + s' / 2) % 2 = 0) → ∀ r < 6, ∀ r' < 6, r' = r + d → (([[7, 5, 1, 4, 3, 2], [4, 3, 6, 5, 1, 2], [4, 6, 5, 3, 1, 2], [8, 7, 3, 4, 1, 2], [1, 5, 6, 2, 4, 3], [4, 3, 6, 5, 1, 2]] : List (List ℕ)).getD s []).getD r 0 ≠ (([[7, 5, 1, 4, 3, 2], [4, 3, 6, 5, 1, 2], [4, 6, 5, 3, 1, 2], [8, 7, 3, 4, 1, 2], [1, 5, 6, 2, 4, 3], [4, 3, 6, 5, 1, 2]] : List (List ℕ)).getD s' []).getD r' 0 := by decide

theorem c6lo1_T1 : ∀ i < 11, ∀ j < ([14, 13, 12, 11, 10, 9, 8, 7, 6, 6, 1] : List ℕ).getD i 0, 1 ≤ (([[14, 12, 13, 9, 10, 11, 8, 7, 5, 2, 6, 1, 4, 3], [12, 13, 10, 11, 8, 9, 7, 1, 4, 6, 5, 3, 2], [7, 11, 12, 10, 9, 8, 5, 3, 6, 1, 4, 2], [9, 10, 11, 8, 5, 7, 4, 6, 1, 3, 2], [10, 8, 9, 1, 7, 4, 6, 2, 3, 5], [8, 9, 1, 7, 6, 5, 3, 4, 2], [6, 7, 8, 4, 3, 1, 2, 5], [4, 6, 7, 5, 2, 3, 1], [5, 4, 6, 3, 1, 2], [3, 1, 5, 2, 4, 6], [1]] : List (List ℕ)).getD i []).getD j 0 ∧ (([[14, 12, 13, 9, 10, 11, 8, 7, 5, 2, 6, 1, 4, 3], [12, 13, 10, 11, 8, 9, 7, 1, 4, 6, 5, 3, 2], [7, 11, 12, 10, 9, 8, 5, 3, 6, 1, 4, 2], [9, 10, 11, 8, 5, 7, 4, 6, 1, 3, 2], [10, 8, 9, 1, 7, 4, 6, 2, 3, 5], [8, 9, 1, 7, 6, 5, 3, 4, 2], [6, 7, 8, 4, 3, 1, 2, 5], [4, 6, 7, 5, 2, 3, 1], [5, 4, 6, 3, 1, 2], [3, 1, 5, 2, 4, 6], [1]] : List (List ℕ)).getD i []).getD j 0 ≤ ([14, 13, 12, 11, 10, 9, 8, 7, 6, 6, 1] : List ℕ).getD i 0 ∧ (([[14, 12, 13, 9, 10, 11, 8, 7, 5, 2, 6, 1, 4, 3], [12, 13, 10, 11, 8, 9, 7, 1, 4, 6, 5, 3, 2], [7, 11, 12, 10, 9, 8, 5, 3, 6, 1, 4, 2], [9, 10, 11, 8, 5, 7, 4, 6, 1, 3, 2], [10, 8, 9, 1, 7, 4, 6, 2, 3, 5], [8, 9, 1, 7, 6, 5, 3, 4, 2], [6, 7, 8, 4, 3, 1, 2, 5], [4, 6, 7, 5, 2, 3, 1], [5, 4, 6, 3, 1, 2], [3, 1, 5, 2, 4, 6], [1]] : List (List ℕ)).getD i []).getD j 0 + j ≤ 18 := by decide

theorem c6lo1_T2 : ∀ i < 11, ∀ j < ([14, 13, 12, 11, 10, 9, 8, 7, 6, 6, 1] : List ℕ).getD i 0, ∀ j' < ([14, 13, 12, 11, 10, 9, 8, 7, 6, 6, 1] : List ℕ).getD i 0, (([[14, 12, 13, 9, 10, 11, 8, 7, 5, 2, 6, 1, 4, 3], [12, 13, 10, 11, 8, 9, 7, 1, 4, 6, 5, 3, 2], [7, 11, 12, 10, 9, 8, 5, 3, 6, 1, 4, 2], [9, 10, 11, 8, 5, 7, 4, 6, 1, 3, 2], [10, 8, 9, 1, 7, 4, 6, 2, 3, 5], [8, 9, 1, 7, 6, 5, 3, 4, 2], [6, 7, 8, 4, 3, 1, 2, 5], [4, 6, 7, 5, 2, 3, 1], [5, 4, 6, 3, 1, 2], [3, 1, 5, 2, 4, 6], [1]] : List (List ℕ)).getD i []).getD j 0 = (([[14, 12, 13, 9, 10, 11, 8, 7, 5, 2, 6, 1, 4, 3], [12, 13, 10, 11, 8, 9, 7, 1, 4, 6, 5, 3, 2], [7, 11, 12, 10, 9, 8, 5, 3, 6, 1, 4, 2], [9, 10, 11, 8, 5, 7, 4, 6, 1, 3, 2], [10, 8, 9, 1, 7, 4, 6, 2, 3, 5], [8, 9, 1, 7, 6, 5, 3, 4, 2], [6, 7, 8, 4, 3, 1, 2, 5], [4, 6, 7, 5, 2, 3, 1], [5, 4, 6, 3, 1, 2], [3, 1, 5, 2, 4, 6], [1]] : List (List ℕ)).getD i []).getD j' 0 → j = j' := by decide

theorem c6lo1_T3 : ∀ i < 11, ∀ i' < i, ∀ j < ([14, 13, 12, 11, 10, 9, 8, 7, 6, 6, 1] : List ℕ).getD i 0, j < ([14, 13, 12, 11, 10, 9, 8, 7, 6, 6, 1] : List ℕ).getD i' 0 → (([[14, 12, 13, 9, 10, 11, 8, 7, 5, 2, 6, 1, 4, 3], [12, 13, 10, 11, 8, 9, 7, 1, 4, 6, 5, 3, 2], [7, 11, 12, 10, 9, 8, 5, 3, 6, 1, 4, 2], [9, 10, 11, 8, 5, 7, 4, 6, 1, 3, 2], [10, 8, 9, 1, 7, 4, 6, 2, 3, 5], [8, 9, 1, 7, 6, 5, 3, 4, 2], [6, 7, 8, 4, 3, 1, 2, 5], [4, 6, 7, 5, 2, 3, 1], [5, 4, 6, 3, 1, 2], [3, 1, 5, 2, 4, 6], [1]] : List (List ℕ)).getD i []).getD j 0 ≠ (([[14, 12, 13, 9, 10, 11, 8, 7, 5, 2, 6, 1, 4, 3], [12, 13, 10, 11, 8, 9, 7, 1, 4, 6, 5, 3, 2], [7, 11, 12, 10, 9, 8, 5, 3, 6, 1, 4, 2], [9, 10, 11, 8, 5, 7, 4, 6, 1, 3, 2], [10, 8, 9, 1, 7, 4, 6, 2, 3, 5], [8, 9, 1, 7, 6, 5, 3, 4, 2], [6, 7, 8, 4, 3, 1, 2, 5], [4, 6, 7, 5, 2, 3, 1], [5, 4, 6, 3, 1, 2], [3, 1, 5, 2, 4, 6], [1]] : List (List ℕ)).getD i' []).getD j 0 := by decide

theorem c6lo1_TLb : ∀ i < 11, ([14, 13, 12, 11, 10, 9, 8, 7, 6, 6, 1] : List ℕ).getD i 0 ≤ 14 := by decide

set_option synthInstance.maxHeartbeats 400000 in
set_option synthInstance.maxSize 4096 in
theorem c6lo1_HB : ∀ s < 6, ∀ j < 6, (([[0, 0, 0, 1, 0, 0], [0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0], [0, 1, 0, 1, 0, 0], [0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0]] : List (List ℕ)).getD s []).getD j 0 = 1 → ∀ i < 11, j < ([14, 13, 12, 11, 10, 9, 8, 7, 6, 6, 1] : List ℕ).getD i 0 → (([[1, 0, 2, 6, 3, 4], [2, 1, 0, 3, 4, 5], [1, 0, 2, 3, 4, 5], [1, 5, 0, 6, 2, 3], [0, 2, 1, 4, 5, 3], [4, 0, 1, 2, 3, 5]] : List (List ℕ)).getD s []).getD j 0 ≠ (([[14, 12, 13, 9, 10, 11, 8, 7, 5, 2, 6, 1, 4, 3], [12, 13, 10, 11, 8, 9, 7, 1, 4, 6, 5, 3, 2], [7, 11, 12, 10, 9, 8, 5, 3, 6, 1, 4, 2], [9, 10, 11, 8, 5, 7, 4, 6, 1, 3, 2], [10, 8, 9, 1, 7, 4, 6, 2, 3, 5], [8, 9, 1, 7, 6, 5, 3, 4, 2], [6, 7, 8, 4, 3, 1, 2, 5], [4, 6, 7, 5, 2, 3, 1], [5, 4, 6, 3, 1, 2], [3, 1, 5, 2, 4, 6], [1]] : List (List ℕ)).getD i []).getD j 0 := by decide

set_option synthInstance.maxHeartbeats 400000 in
set_option synthInstance.maxSize 4096 in
theorem c6lo1_F4 : ∀ s < 6, ∀ L < 20, 15 ≤ L → (s + s / 2) % 2 = L % 2 → (s < 4 → 16 ≤ L) →
    ∀ i < 11, ∀ j < ([14, 13, 12, 11, 10, 9, 8, 7, 6, 6, 1] : List ℕ).getD i 0, (j < 6 → (([[0, 0, 0, 1, 0, 0], [0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0], [0, 1, 0, 1, 0, 0], [0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0]] : List (List ℕ)).getD s []).getD j 0 = 0) → (if j < 6 then (if (([[0, 0, 0, 1, 0, 0], [0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0], [0, 1, 0, 1, 0, 0], [0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0]] : List (List ℕ)).getD s []).getD j 0 = 1 then (([[1, 0, 2, 6, 3, 4], [2, 1, 0, 3, 4, 5], [1, 0, 2, 3, 4, 5], [1, 5, 0, 6, 2, 3], [0, 2, 1, 4, 5, 3], [4, 0, 1, 2, 3, 5]] : List (List ℕ)).getD s []).getD j 0 else L - (([[1, 0, 2, 6, 3, 4], [2, 1, 0, 3, 4, 5], [1, 0, 2, 3, 4, 5], [1, 5, 0, 6, 2, 3], [0, 2, 1, 4, 5, 3], [4, 0, 1, 2, 3, 5]] : List (List ℕ)).getD s []).getD j 0) else if L ≤ j + 6 then (([[7, 5, 1, 4, 3, 2], [4, 3, 6, 5, 1, 2], [4, 6, 5, 3, 1, 2], [8, 7, 3, 4, 1, 2], [1, 5, 6, 2, 4, 3], [4, 3, 6, 5, 1, 2]] : List (List ℕ)).getD s []).getD (j + 6 - L) 0 else L + ([1, 0, 0, 2, 0, 0] : List ℕ).getD s 0 - j) ≠ (([[14, 12, 13, 9, 10, 11, 8, 7, 5, 2, 6, 1, 4, 3], [12, 13, 10, 11, 8, 9, 7, 1, 4, 6, 5, 3, 2], [7, 11, 12, 10, 9, 8, 5, 3, 6, 1, 4, 2], [9, 10, 11, 8, 5, 7, 4, 6, 1, 3, 2], [10, 8, 9, 1, 7, 4, 6, 2, 3, 5], [8, 9, 1, 7, 6, 5, 3, 4, 2], [6, 7, 8, 4, 3, 1, 2, 5], [4, 6, 7, 5, 2, 3, 1], [5, 4, 6, 3, 1, 2], [3, 1, 5, 2, 4, 6], [1]] : List (List ℕ)).getD i []).getD j 0 := by decide

set_option synthInstance.maxHeartbeats 400000 in
set_option synthInstance.maxSize 4096 in
theorem c6lo12_fH : ∀ s < 6, ∀ j < 6, ((([[0, 0, 0, 0, 0, 1], [0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 1, 1], [0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0]] : List (List ℕ)).getD s []).getD j 0 = 0 ∧ (([[1, 0, 3, 2, 4, 4], [4, 1, 0, 2, 5, 3], [0, 1, 2, 3, 5, 4], [0, 2, 3, 1, 1, 4], [0, 4, 5, 2, 1, 3], [4, 0, 1, 2, 5, 3]] : List (List ℕ)).getD s []).getD j 0 ≤ 5 ∧ (([[1, 0, 3, 2, 4, 4], [4, 1, 0, 2, 5, 3], [0, 1, 2, 3, 5, 4], [0, 2, 3, 1, 1, 4], [0, 4, 5, 2, 1, 3], [4, 0, 1, 2, 5, 3]] : List (List ℕ)).getD s []).getD j 0 + ([1, 0, 0, 2, 0, 0] : List ℕ).getD s 0 ≤ 5 ∧ j ≤ (([[1, 0, 3, 2, 4, 4], [4, 1, 0, 2, 5, 3], [0, 1, 2, 3, 5, 4], [0, 2, 3, 1, 1, 4], [0, 4, 5, 2, 1, 3], [4, 0, 1, 2, 5, 3]] : List (List ℕ)).getD s []).getD j 0 + 3 ∧ (s = 0 ∨ s = 2 → j ≤ (([[1, 0, 3, 2, 4, 4], [4, 1, 0, 2, 5, 3], [0, 1, 2, 3, 5, 4], [0, 2, 3, 1, 1, 4], [0, 4, 5, 2, 1, 3], [4, 0, 1, 2, 5, 3]] : List (List ℕ)).getD s []).getD j 0 + 1) ∧ (s = 1 ∨ s = 3 → j ≤ (([[1, 0, 3, 2, 4, 4], [4, 1, 0, 2, 5, 3], [0, 1, 2, 3, 5, 4], [0, 2, 3, 1, 1, 4], [0, 4, 5, 2, 1, 3], [4, 0, 1, 2, 5, 3]] : List (List ℕ)).getD s []).getD j 0 + 2)) ∨ ((([[0, 0, 0, 0, 0, 1], [0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 1, 1], [0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0]] : List (List ℕ)).getD s []).getD j 0 = 1 ∧ 1 ≤ (([[1, 0, 3, 2, 4, 4], [4, 1, 0, 2, 5, 3], [0, 1, 2, 3, 5, 4], [0, 2, 3, 1, 1, 4], [0, 4, 5, 2, 1, 3], [4, 0, 1, 2, 5, 3]] : List (List ℕ)).getD s []).getD j 0 ∧ (([[1, 0, 3, 2, 4, 4], [4, 1, 0, 2, 5, 3], [0, 1, 2, 3, 5, 4], [0, 2, 3, 1, 1, 4], [0, 4, 5, 2, 1, 3], [4, 0, 1, 2, 5, 3]] : List (List ℕ)).getD s []).getD j 0 ≤ 8 ∧ (([[1, 0, 3, 2, 4, 4], [4, 1, 0, 2, 5, 3], [0, 1, 2, 3, 5, 4], [0, 2, 3, 1, 1, 4], [0, 4, 5, 2, 1, 3], [4, 0, 1, 2, 5, 3]] : List (List ℕ)).getD s []).getD j 0 < 7 + ([1, 0, 0, 2, 0, 0] : List ℕ).getD s 0 ∧ s < 4) := by decide

set_option synthInstance.maxHeartbeats 400000 in
set_option synthInstance.maxSize 4096 in
theorem c6lo12_fC : ∀ s < 6, ([1, 0, 0, 2, 0, 0] : List ℕ).getD s 0 ≤ 2 ∧ (s = 0 ∨ s = 2 → ([1, 0, 0, 2, 0, 0] : List ℕ).getD s 0 ≤ 1) ∧ (4 ≤ s → ([1, 0, 0, 2, 0, 0] : List ℕ).getD s 0 = 0) := by decide

set_option synthInstance.maxHeartbeats 400000 in
set_option synthInstance.maxSize 4096 in
theorem c6lo12_fT : ∀ s < 6, ∀ r < 6, 1 ≤ (([[7, 6, 5, 3, 2, 1], [2, 6, 5, 4, 1, 3], [6, 5, 2, 4, 3, 1], [8, 7, 6, 5, 3, 2], [3, 6, 5, 1, 2, 4], [2, 6, 5, 4, 3, 1]] : List (List ℕ)).getD s []).getD r 0 ∧ (([[7, 6, 5, 3, 2, 1], [2, 6, 5, 4, 1, 3], [6, 5, 2, 4, 3, 1], [8, 7, 6, 5, 3, 2], [3, 6, 5, 1, 2, 4], [2, 6, 5, 4, 3, 1]] : List (List ℕ)).getD s []).getD r 0 ≤ 8 ∧ (([[7, 6, 5, 3, 2, 1], [2, 6, 5, 4, 1, 3], [6, 5, 2, 4, 3, 1], [8, 7, 6, 5, 3, 2], [3, 6, 5, 1, 2, 4], [2, 6, 5, 4, 3, 1]] : List (List ℕ)).getD s []).getD r 0 < 7 + ([1, 0, 0, 2, 0, 0] : List ℕ).getD s 0 ∧ (([[7, 6, 5, 3, 2, 1], [2, 6, 5, 4, 1, 3], [6, 5, 2, 4, 3, 1], [8, 7, 6, 5, 3, 2], [3, 6, 5, 1, 2, 4], [2, 6, 5, 4, 3, 1]] : List (List ℕ)).getD s []).getD r 0 + r ≤ 9 ∧ (s = 0 ∨ s = 2 → (([[7, 6, 5, 3, 2, 1], [2, 6, 5, 4, 1, 3], [6, 5, 2, 4, 3, 1], [8, 7, 6, 5, 3, 2], [3, 6, 5, 1, 2, 4], [2, 6, 5, 4, 3, 1]] : List (List ℕ)).getD s []).getD r 0 + r ≤ 7) ∧ (s = 1 ∨ s = 3 → (([[7, 6, 5, 3, 2, 1], [2, 6, 5, 4, 1, 3], [6, 5, 2, 4, 3, 1], [8, 7, 6, 5, 3, 2], [3, 6, 5, 1, 2, 4], [2, 6, 5, 4, 3, 1]] : List (List ℕ)).getD s []).getD r 0 + r ≤ 8) ∧ (4 ≤ s → (([[7, 6, 5, 3, 2, 1], [2, 6, 5, 4, 1, 3], [6, 5, 2, 4, 3, 1], [8, 7, 6, 5, 3, 2], [3, 6, 5, 1, 2, 4], [2, 6, 5, 4, 3, 1]] : List (List ℕ)).getD s []).getD r 0 ≤ 6) := by decide

set_option synthInstance.maxHeartbeats 400000 in
set_option synthInstance.maxSize 4096 in
theorem c6lo12_fHi : ∀ s < 6, ∀ j < 6, ∀ j' < 6, (([[0, 0, 0, 0, 0, 1], [0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 1, 1], [0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0]] : List (List ℕ)).getD s []).getD j 0 = (([[0, 0, 0, 0, 0, 1], [0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 1, 1], [0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0]] : List (List ℕ)).getD s []).getD j' 0 → (([[1, 0, 3, 2, 4, 4], [4, 1, 0, 2, 5, 3], [0, 1, 2, 3, 5, 4], [0, 2, 3, 1, 1, 4], [0, 4, 5, 2, 1, 3], [4, 0, 1, 2, 5, 3]] : List (List ℕ)).getD s []).getD j 0 = (([[1, 0, 3, 2, 4, 4], [4, 1, 0, 2, 5, 3], [0, 1, 2, 3, 5, 4], [0, 2, 3, 1, 1, 4], [0, 4, 5, 2, 1, 3], [4, 0, 1, 2, 5, 3]] : List (List ℕ)).getD s []).getD j' 0 → j = j' := by decide

set_option synthInstance.maxHeartbeats 400000 in
set_option synthInstance.maxSize 4096 in
theorem c6lo12_fTi : ∀ s < 6, ∀ r < 6, ∀ r' < 6, (([[7, 6, 5, 3, 2, 1], [2, 6, 5, 4, 1, 3], [6, 5, 2, 4, 3, 1], [8, 7, 6, 5, 3, 2], [3, 6, 5, 1, 2, 4], [2, 6, 5, 4, 3, 1]] : List (List ℕ)).getD s []).getD r 0 = (([[7, 6, 5, 3, 2, 1], [2, 6, 5, 4, 1, 3], [6, 5, 2, 4, 3, 1], [8, 7, 6, 5, 3, 2], [3, 6, 5, 1, 2, 4], [2, 6, 5, 4, 3, 1]] : List (List ℕ)).getD s []).getD r' 0 → r = r' := by decide

set_option synthInstance.maxHeartbeats 400000 in
set_option synthInstance.maxSize 4096 in
theorem c6lo12_fHT : ∀ s < 6, ∀ j < 6, ∀ r < 6, (([[0, 0, 0, 0, 0, 1], [0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 1, 1], [0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0]] : List (List ℕ)).getD s []).getD j 0 = 1 → (([[1, 0, 3, 2, 4, 4], [4, 1, 0, 2, 5, 3], [0, 1, 2, 3, 5, 4], [0, 2, 3, 1, 1, 4], [0, 4, 5, 2, 1, 3], [4, 0, 1, 2, 5, 3]] : List (List ℕ)).getD s []).getD j 0 ≠ (([[7, 6, 5, 3, 2, 1], [2, 6, 5, 4, 1, 3], [6, 5, 2, 4, 3, 1], [8, 7, 6, 5, 3, 2], [3, 6, 5, 1, 2, 4], [2, 6, 5, 4, 3, 1]] : List (List ℕ)).getD s []).getD r 0 := by decide

set_option synthInstance.maxHeartbeats 400000 in
set_option synthInstance.maxSize 4096 in
theorem c6lo12_fP3a : ∀ s < 6, ∀ s' < 6, ∀ d < 6, (1 ≤ d ∧ s' ≠ 0 ∧ s' ≠ 2 ∧ (s' = 1 → s = 0 ∧ d = 1) ∧ (s' = 3 → s = 2 ∧ d = 1) ∧ (s = 0 ∧ d = 1 → s' = 1) ∧ (s = 2 ∧ d = 1 → s' = 3) ∧ (s + s / 2 + d + s' + s' / 2) % 2 = 0) → ∀ j < 6, ((([[0, 0, 0, 0, 0, 1], [0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 1, 1], [0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0]] : List (List ℕ)).getD s []).getD j 0 = 0 → (([[0, 0, 0, 0, 0, 1], [0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 1, 1], [0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0]] : List (List ℕ)).getD s' []).getD j 0 = 0 → (([[1, 0, 3, 2, 4, 4], [4, 1, 0, 2, 5, 3], [0, 1, 2, 3, 5, 4], [0, 2, 3, 1, 1, 4], [0, 4, 5, 2, 1, 3], [4, 0, 1, 2, 5, 3]] : List (List ℕ)).getD s []).getD j 0 ≠ (([[1, 0, 3, 2, 4, 4], [4, 1, 0, 2, 5, 3], [0, 1, 2, 3, 5, 4], [0, 2, 3, 1, 1, 4], [0, 4, 5, 2, 1, 3], [4, 0, 1, 2, 5, 3]] : List (List ℕ)).getD s' []).getD j 0 + d) ∧ ((([[0, 0, 0, 0, 0, 1], [0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 1, 1], [0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0]] : List (List ℕ)).getD s []).getD j 0 = 1 → (([[0, 0, 0, 0, 0, 1], [0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 1, 1], [0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0]] : List (List ℕ)).getD s' []).getD j 0 = 1 → (([[1, 0, 3, 2, 4, 4], [4, 1, 0, 2, 5, 3], [0, 1, 2, 3, 5, 4], [0, 2, 3, 1, 1, 4], [0, 4, 5, 2, 1, 3], [4, 0, 1, 2, 5, 3]] : List (List ℕ)).getD s []).getD j 0 ≠ (([[1, 0, 3, 2, 4, 4], [4, 1, 0, 2, 5, 3], [0, 1, 2, 3, 5, 4], [0, 2, 3, 1, 1, 4], [0, 4, 5, 2, 1, 3], [4, 0, 1, 2, 5, 3]] : List (List ℕ)).getD s' []).getD j 0) := by decide

set_option synthInstance.maxHeartbeats 400000 in
set_option synthInstance.maxSize 4096 in
theorem c6lo12_fP3b : ∀ s < 6, ∀ s' < 6, ∀ d < 6, (1 ≤ d ∧ s' ≠ 0 ∧ s' ≠ 2 ∧ (s' = 1 → s = 0 ∧ d = 1) ∧ (s' = 3 → s = 2 ∧ d = 1) ∧ (s = 0 ∧ d = 1 → s' = 1) ∧ (s = 2 ∧ d = 1 → s' = 3) ∧ (s + s / 2 + d + s' + s' / 2) % 2 = 0) → ([1, 0, 0, 2, 0, 0] : List ℕ).getD s' 0 ≠ ([1, 0, 0, 2, 0, 0] : List ℕ).getD s 0 + d := by decide

set_option synthInstance.maxHeartbeats 400000 in
set_option synthInstance.maxSize 4096 in
theorem c6lo12_fP3c : ∀ s < 6, ∀ s' < 6, ∀ d < 6, (1 ≤ d ∧ s' ≠ 0 ∧ s' ≠ 2 ∧ (s' = 1 → s = 0 ∧ d = 1) ∧ (s' = 3 → s = 2 ∧ d = 1) ∧ (s = 0 ∧ d = 1 → s' = 1) ∧ (s = 2 ∧ d = 1 → s' = 3) ∧ (s + s / 2 + d + s' + s' / 2) % 2 = 0) → ∀ r' < 6, r' < d → (([[7, 6, 5, 3, 2, 1], [2, 6, 5, 4, 1, 3], [6, 5, 2, 4, 3, 1], [8, 7, 6, 5, 3, 2], [3, 6, 5, 1, 2, 4], [2, 6, 5, 4, 3, 1]] : List (List ℕ)).getD s' []).getD r' 0 + r' ≠ ([1, 0, 0, 2, 0, 0] : List ℕ).getD s 0 + d + 6 := by decide

set_option synthInstance.maxHeartbeats 400000 in
set_option synthInstance.maxSize 4096 in
theorem c6lo12_fP3d : ∀ s < 6, ∀ s' < 6, ∀ d < 6, (1 ≤ d ∧ s' ≠ 0 ∧ s' ≠ 2 ∧ (s' = 1 → s = 0 ∧ d = 1) ∧ (s' = 3 → s = 2 ∧ d = 1) ∧ (s = 0 ∧ d = 1 → s' = 1) ∧ (s = 2 ∧ d = 1 → s' = 3) ∧ (s + s / 2 + d + s' + s' / 2) % 2 = 0) → ∀ r < 6, ∀ r' < 6, r' = r + d → (([[7, 6, 5, 3, 2, 1], [2, 6, 5, 4, 1, 3], [6, 5, 2, 4, 3, 1], [8, 7, 6, 5, 3, 2], [3, 6, 5, 1, 2, 4], [2, 6, 5, 4, 3, 1]] : List (List ℕ)).getD s []).getD r 0 ≠ (([[7, 6, 5, 3, 2, 1], [2, 6, 5, 4, 1, 3], [6, 5, 2, 4, 3, 1], [8, 7, 6, 5, 3, 2], [3, 6, 5, 1, 2, 4], [2, 6, 5, 4, 3, 1]] : List (List ℕ)).getD s' []).getD r' 0 := by decide

theorem c6lo12_T1 : ∀ i < 12, ∀ j < ([14, 13, 12, 11, 10, 9, 8, 7, 6, 6, 2, 1] : List ℕ).getD i 0, 1 ≤ (([[14, 9, 10, 12, 13, 11, 8, 7, 6, 3, 5, 1, 2, 4], [12, 13, 9, 10, 11, 8, 7, 5, 3, 6, 2, 4, 1], [10, 11, 12, 8, 9, 7, 6, 2, 5, 1, 4, 3], [7, 10, 8, 11, 3, 9, 5, 6, 2, 4, 1], [8, 6, 1, 9, 7, 10, 2, 3, 4, 5], [9, 5, 6, 7, 8, 2, 3, 4, 1], [6, 8, 7, 3, 2, 5, 4, 1], [5, 7, 4, 2, 6, 3, 1], [4, 3, 2, 6, 5, 1], [3, 2, 5, 1, 4, 6], [2, 1], [1]] : List (List ℕ)).getD i []).getD j 0 ∧ (([[14, 9, 10, 12, 13, 11, 8, 7, 6, 3, 5, 1, 2, 4], [12, 13, 9, 10, 11, 8, 7, 5, 3, 6, 2, 4, 1], [10, 11, 12, 8, 9, 7, 6, 2, 5, 1, 4, 3], [7, 10, 8, 11, 3, 9, 5, 6, 2, 4, 1], [8, 6, 1, 9, 7, 10, 2, 3, 4, 5], [9, 5, 6, 7, 8, 2, 3, 4, 1], [6, 8, 7, 3, 2, 5, 4, 1], [5, 7, 4, 2, 6, 3, 1], [4, 3, 2, 6, 5, 1], [3, 2, 5, 1, 4, 6], [2, 1], [1]] : List (List ℕ)).getD i []).getD j 0 ≤ ([14, 13, 12, 11, 10, 9, 8, 7, 6, 6, 2, 1] : List ℕ).getD i 0 ∧ (([[14, 9, 10, 12, 13, 11, 8, 7, 6, 3, 5, 1, 2, 4], [12, 13, 9, 10, 11, 8, 7, 5, 3, 6, 2, 4, 1], [10, 11, 12, 8, 9, 7, 6, 2, 5, 1, 4, 3], [7, 10, 8, 11, 3, 9, 5, 6, 2, 4, 1], [8, 6, 1, 9, 7, 10, 2, 3, 4, 5], [9, 5, 6, 7, 8, 2, 3, 4, 1], [6, 8, 7, 3, 2, 5, 4, 1], [5, 7, 4, 2, 6, 3, 1], [4, 3, 2, 6, 5, 1], [3, 2, 5, 1, 4, 6], [2, 1], [1]] : List (List ℕ)).getD i []).getD j 0 + j ≤ 18 := by decide

theorem c6lo12_T2 : ∀ i < 12, ∀ j < ([14, 13, 12, 11, 10, 9, 8, 7, 6, 6, 2, 1] : List ℕ).getD i 0, ∀ j' < ([14, 13, 12, 11, 10, 9, 8, 7, 6, 6, 2, 1] : List ℕ).getD i 0, (([[14, 9, 10, 12, 13, 11, 8, 7, 6, 3, 5, 1, 2, 4], [12, 13, 9, 10, 11, 8, 7, 5, 3, 6, 2, 4, 1], [10, 11, 12, 8, 9, 7, 6, 2, 5, 1, 4, 3], [7, 10, 8, 11, 3, 9, 5, 6, 2, 4, 1], [8, 6, 1, 9, 7, 10, 2, 3, 4, 5], [9, 5, 6, 7, 8, 2, 3, 4, 1], [6, 8, 7, 3, 2, 5, 4, 1], [5, 7, 4, 2, 6, 3, 1], [4, 3, 2, 6, 5, 1], [3, 2, 5, 1, 4, 6], [2, 1], [1]] : List (List ℕ)).getD i []).getD j 0 = (([[14, 9, 10, 12, 13, 11, 8, 7, 6, 3, 5, 1, 2, 4], [12, 13, 9, 10, 11, 8, 7, 5, 3, 6, 2, 4, 1], [10, 11, 12, 8, 9, 7, 6, 2, 5, 1, 4, 3], [7, 10, 8, 11, 3, 9, 5, 6, 2, 4, 1], [8, 6, 1, 9, 7, 10, 2, 3, 4, 5], [9, 5, 6, 7, 8, 2, 3, 4, 1], [6, 8, 7, 3, 2, 5, 4, 1], [5, 7, 4, 2, 6, 3, 1], [4, 3, 2, 6, 5, 1], [3, 2, 5, 1, 4, 6], [2, 1], [1]] : List (List ℕ)).getD i []).getD j' 0 → j = j' := by decide

theorem c6lo12_T3 : ∀ i < 12, ∀ i' < i, ∀ j < ([14, 13, 12, 11, 10, 9, 8, 7, 6, 6, 2, 1] : List ℕ).getD i 0, j < ([14, 13, 12, 11, 10, 9, 8, 7, 6, 6, 2, 1] : List ℕ).getD i' 0 → (([[14, 9, 10, 12, 13, 11, 8, 7, 6, 3, 5, 1, 2, 4], [12, 13, 9, 10, 11, 8, 7, 5, 3, 6, 2, 4, 1], [10, 11, 12, 8, 9, 7, 6, 2, 5, 1, 4, 3], [7, 10, 8, 11, 3, 9, 5, 6, 2, 4, 1], [8, 6, 1, 9, 7, 10, 2, 3, 4, 5], [9, 5, 6, 7, 8, 2, 3, 4, 1], [6, 8, 7, 3, 2, 5, 4, 1], [5, 7, 4, 2, 6, 3, 1], [4, 3, 2, 6, 5, 1], [3, 2, 5, 1, 4, 6], [2, 1], [1]] : List (List ℕ)).getD i []).getD j 0 ≠ (([[14, 9, 10, 12, 13, 11, 8, 7, 6, 3, 5, 1, 2, 4], [12, 13, 9, 10, 11, 8, 7, 5, 3, 6, 2, 4, 1], [10, 11, 12, 8, 9, 7, 6, 2, 5, 1, 4, 3], [7, 10, 8, 11, 3, 9, 5, 6, 2, 4, 1], [8, 6, 1, 9, 7, 10, 2, 3, 4, 5], [9, 5, 6, 7, 8, 2, 3, 4, 1], [6, 8, 7, 3, 2, 5, 4, 1], [5, 7, 4, 2, 6, 3, 1], [4, 3, 2, 6, 5, 1], [3, 2, 5, 1, 4, 6], [2, 1], [1]] : List (List ℕ)).getD i' []).getD j 0 := by decide

theorem c6lo12_TLb : ∀ i < 12, ([14, 13, 12, 11, 10, 9, 8, 7, 6, 6, 2, 1] : List ℕ).getD i 0 ≤ 14 := by decide

set_option synthInstance.maxHeartbeats 400000 in
set_option synthInstance.maxSize 4096 in
theorem c6lo12_HB : ∀ s < 6, ∀ j < 6, (([[0, 0, 0, 0, 0, 1], [0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 1, 1], [0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0]] : List (List ℕ)).getD s []).getD j 0 = 1 → ∀ i < 12, j < ([14, 13, 12, 11, 10, 9, 8, 7, 6, 6, 2, 1] : List ℕ).getD i 0 → (([[1, 0, 3, 2, 4, 4], [4, 1, 0, 2, 5, 3], [0, 1, 2, 3, 5, 4], [0, 2, 3, 1, 1, 4], [0, 4, 5, 2, 1, 3], [4, 0, 1, 2, 5, 3]] : List (List ℕ)).getD s []).getD j 0 ≠ (([[14, 9, 10, 12, 13, 11, 8, 7, 6, 3, 5, 1, 2, 4], [12, 13, 9, 10, 11, 8, 7, 5, 3, 6, 2, 4, 1], [10, 11, 12, 8, 9, 7, 6, 2, 5, 1, 4, 3], [7, 10, 8, 11, 3, 9, 5, 6, 2, 4, 1], [8, 6, 1, 9, 7, 10, 2, 3, 4, 5], [9, 5, 6, 7, 8, 2, 3, 4, 1], [6, 8, 7, 3, 2, 5, 4, 1], [5, 7, 4, 2, 6, 3, 1], [4, 3, 2, 6, 5, 1], [3, 2, 5, 1, 4, 6], [2, 1], [1]] : List (List ℕ)).getD i []).getD j 0 := by decide

set_option synthInstance.maxHeartbeats 400000 in
set_option synthInstance.maxSize 4096 in
theorem c6lo12_F4 : ∀ s < 6, ∀ L < 20, 15 ≤ L → (s + s / 2) % 2 = L % 2 → (s < 4 → 16 ≤ L) →
    ∀ i < 12, ∀ j < ([14, 13, 12, 11, 10, 9, 8, 7, 6, 6, 2, 1] : List ℕ).getD i 0, (j < 6 → (([[0, 0, 0, 0, 0, 1], [0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 1, 1], [0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0]] : List (List ℕ)).getD s []).getD j 0 = 0) → (if j < 6 then (if (([[0, 0, 0, 0, 0, 1], [0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 1, 1], [0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0]] : List (List ℕ)).getD s []).getD j 0 = 1 then (([[1, 0, 3, 2, 4, 4], [4, 1, 0, 2, 5, 3], [0, 1, 2, 3, 5, 4], [0, 2, 3, 1, 1, 4], [0, 4, 5, 2, 1, 3], [4, 0, 1, 2, 5, 3]] : List (List ℕ)).getD s []).getD j 0 else L - (([[1, 0, 3, 2, 4, 4], [4, 1, 0, 2, 5, 3], [0, 1, 2, 3, 5, 4], [0, 2, 3, 1, 1, 4], [0, 4, 5, 2, 1, 3], [4, 0, 1, 2, 5, 3]] : List (List ℕ)).getD s []).getD j 0) else if L ≤ j + 6 then (([[7, 6, 5, 3, 2, 1], [2, 6, 5, 4, 1, 3], [6, 5, 2, 4, 3, 1], [8, 7, 6, 5, 3, 2], [3, 6, 5, 1, 2, 4], [2, 6, 5, 4, 3, 1]] : List (List ℕ)).getD s []).getD (j + 6 - L) 0 else L + ([1, 0, 0, 2, 0, 0] : List ℕ).getD s 0 - j) ≠ (([[14, 9, 10, 12, 13, 11, 8, 7, 6, 3, 5, 1, 2, 4], [12, 13, 9, 10, 11, 8, 7, 5, 3, 6, 2, 4, 1], [10, 11, 12, 8, 9, 7, 6, 2, 5, 1, 4, 3], [7, 10, 8, 11, 3, 9, 5, 6, 2, 4, 1], [8, 6, 1, 9, 7, 10, 2, 3, 4, 5], [9, 5, 6, 7, 8, 2, 3, 4, 1], [6, 8, 7, 3, 2, 5, 4, 1], [5, 7, 4, 2, 6, 3, 1], [4, 3, 2, 6, 5, 1], [3, 2, 5, 1, 4, 6], [2, 1], [1]] : List (List ℕ)).getD i []).getD j 0 := by decide

set_option synthInstance.maxHeartbeats 400000 in
set_option synthInstance.maxSize 4096 in
theorem c6lo13_fH : ∀ s < 6, ∀ j < 6, ((([[0, 0, 0, 0, 0, 1], [0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 1, 1], [0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0]] : List (List ℕ)).getD s []).getD j 0 = 0 ∧ (([[1, 0, 3, 2, 4, 5], [4, 1, 0, 2, 5, 3], [0, 1, 2, 3, 5, 4], [0, 2, 3, 1, 3, 5], [0, 4, 5, 2, 1, 3], [4, 0, 1, 2, 5, 3]] : List (List ℕ)).getD s []).getD j 0 ≤ 5 ∧ (([[1, 0, 3, 2, 4, 5], [4, 1, 0, 2, 5, 3], [0, 1, 2, 3, 5, 4], [0, 2, 3, 1, 3, 5], [0, 4, 5, 2, 1, 3], [4, 0, 1, 2, 5, 3]] : List (List ℕ)).getD s []).getD j 0 + ([1, 0, 0, 2, 0, 0] : List ℕ).getD s 0 ≤ 5 ∧ j ≤ (([[1, 0, 3, 2, 4, 5], [4, 1, 0, 2, 5, 3], [0, 1, 2, 3, 5, 4], [0, 2, 3, 1, 3, 5], [0, 4, 5, 2, 1, 3], [4, 0, 1, 2, 5, 3]] : List (List ℕ)).getD s []).getD j 0 + 3 ∧ (s = 0 ∨ s = 2 → j ≤ (([[1, 0, 3, 2, 4, 5], [4, 1, 0, 2, 5, 3], [0, 1, 2, 3, 5, 4], [0, 2, 3, 1, 3, 5], [0, 4, 5, 2, 1, 3], [4, 0, 1, 2, 5, 3]] : List (List ℕ)).getD s []).getD j 0 + 1) ∧ (s = 1 ∨ s = 3 → j ≤ (([[1, 0, 3, 2, 4, 5], [4, 1, 0, 2, 5, 3], [0, 1, 2, 3, 5, 4], [0, 2, 3, 1, 3, 5], [0, 4, 5, 2, 1, 3], [4, 0, 1, 2, 5, 3]] : List (List ℕ)).getD s []).getD j 0 + 2)) ∨ ((([[0, 0, 0, 0, 0, 1], [0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 1, 1], [0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0]] : List (List ℕ)).getD s []).getD j 0 = 1 ∧ 1 ≤ (([[1, 0, 3, 2, 4, 5], [4, 1, 0, 2, 5, 3], [0, 1, 2, 3, 5, 4], [0, 2, 3, 1, 3, 5], [0, 4, 5, 2, 1, 3], [4, 0, 1, 2, 5, 3]] : List (List ℕ)).getD s []).getD j 0 ∧ (([[1, 0, 3, 2, 4, 5], [4, 1, 0, 2, 5, 3], [0, 1, 2, 3, 5, 4], [0, 2, 3, 1, 3, 5], [0, 4, 5, 2, 1, 3], [4, 0, 1, 2, 5, 3]] : List (List ℕ)).getD s []).getD j 0 ≤ 8 ∧ (([[1, 0, 3, 2, 4, 5], [4, 1, 0, 2, 5, 3], [0, 1, 2, 3, 5, 4], [0, 2, 3, 1, 3, 5], [0, 4, 5, 2, 1, 3], [4, 0, 1, 2, 5, 3]] : List (List ℕ)).getD s []).getD j 0 < 7 + ([1, 0, 0, 2, 0, 0] : List ℕ).getD s 0 ∧ s < 4) := by decide

set_option synthInstance.maxHeartbeats 400000 in
set_option synthInstance.maxSize 4096 in
theorem c6lo13_fC : ∀ s < 6, ([1, 0, 0, 2, 0, 0] : List ℕ).getD s 0 ≤ 2 ∧ (s = 0 ∨ s = 2 → ([1, 0, 0, 2, 0, 0] : List ℕ).getD s 0 ≤ 1) ∧ (4 ≤ s → ([1, 0, 0, 2, 0, 0] : List ℕ).getD s 0 = 0) := by decide

set_option synthInstance.maxHeartbeats 400000 in
set_option synthInstance.maxSize 4096 in
theorem c6lo13_fT : ∀ s < 6, ∀ r < 6, 1 ≤ (([[7, 6, 1, 4, 3, 2], [6, 4, 3, 5, 2, 1], [6, 4, 5, 3, 2, 1], [8, 7, 6, 2, 4, 1], [4, 2, 6, 5, 3, 1], [6, 1, 3, 5, 4, 2]] : List (List ℕ)).getD s []).getD r 0 ∧ (([[7, 6, 1, 4, 3, 2], [6, 4, 3, 5, 2, 1], [6, 4, 5, 3, 2, 1], [8, 7, 6, 2, 4, 1], [4, 2, 6, 5, 3, 1], [6, 1, 3, 5, 4, 2]] : List (List ℕ)).getD s []).getD r 0 ≤ 8 ∧ (([[7, 6, 1, 4, 3, 2], [6, 4, 3, 5, 2, 1], [6, 4, 5, 3, 2, 1], [8, 7, 6, 2, 4, 1], [4, 2, 6, 5, 3, 1], [6, 1, 3, 5, 4, 2]] : List (List ℕ)).getD s []).getD r 0 < 7 + ([1, 0, 0, 2, 0, 0] : List ℕ).getD s 0 ∧ (([[7, 6, 1, 4, 3, 2], [6, 4, 3, 5, 2, 1], [6, 4, 5, 3, 2, 1], [8, 7, 6, 2, 4, 1], [4, 2, 6, 5, 3, 1], [6, 1, 3, 5, 4, 2]] : List (List ℕ)).getD s []).getD r 0 + r ≤ 9 ∧ (s = 0 ∨ s = 2 → (([[7, 6, 1, 4, 3, 2], [6, 4, 3, 5, 2, 1], [6, 4, 5, 3, 2, 1], [8, 7, 6, 2, 4, 1], [4, 2, 6, 5, 3, 1], [6, 1, 3, 5, 4, 2]] : List (List ℕ)).getD s []).getD r 0 + r ≤ 7) ∧ (s = 1 ∨ s = 3 → (([[7, 6, 1, 4, 3, 2], [6, 4, 3, 5, 2, 1], [6, 4, 5, 3, 2, 1], [8, 7, 6, 2, 4, 1], [4, 2, 6, 5, 3, 1], [6, 1, 3, 5, 4, 2]] : List (List ℕ)).getD s []).getD r 0 + r ≤ 8) ∧ (4 ≤ s → (([[7, 6, 1, 4, 3, 2], [6, 4, 3, 5, 2, 1], [6, 4, 5, 3, 2, 1], [8, 7, 6, 2, 4, 1], [4, 2, 6, 5, 3, 1], [6, 1, 3, 5, 4, 2]] : List (List ℕ)).getD s []).getD r 0 ≤ 6) := by decide

set_option synthInstance.maxHeartbeats 400000 in
set_option synthInstance.maxSize 4096 in
theorem c6lo13_fHi : ∀ s < 6, ∀ j < 6, ∀ j' < 6, (([[0, 0, 0, 0, 0, 1], [0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 1, 1], [0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0]] : List (List ℕ)).getD s []).getD j 0 = (([[0, 0, 0, 0, 0, 1], [0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 1, 1], [0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0]] : List (List ℕ)).getD s []).getD j' 0 → (([[1, 0, 3, 2, 4, 5], [4, 1, 0, 2, 5, 3], [0, 1, 2, 3, 5, 4], [0, 2, 3, 1, 3, 5], [0, 4, 5, 2, 1, 3], [4, 0, 1, 2, 5, 3]] : List (List ℕ)).getD s []).getD j 0 = (([[1, 0, 3, 2, 4, 5], [4, 1, 0, 2, 5, 3], [0, 1, 2, 3, 5, 4], [0, 2, 3, 1, 3, 5], [0, 4, 5, 2, 1, 3], [4, 0, 1, 2, 5, 3]] : List (List ℕ)).getD s []).getD j' 0 → j = j' := by decide

set_option synthInstance.maxHeartbeats 400000 in
set_option synthInstance.maxSize 4096 in
theorem c6lo13_fTi : ∀ s < 6, ∀ r < 6, ∀ r' < 6, (([[7, 6, 1, 4, 3, 2], [6, 4, 3, 5, 2, 1], [6, 4, 5, 3, 2, 1], [8, 7, 6, 2, 4, 1], [4, 2, 6, 5, 3, 1], [6, 1, 3, 5, 4, 2]] : List (List ℕ)).getD s []).getD r 0 = (([[7, 6, 1, 4, 3, 2], [6, 4, 3, 5, 2, 1], [6, 4, 5, 3, 2, 1], [8, 7, 6, 2, 4, 1], [4, 2, 6, 5, 3, 1], [6, 1, 3, 5, 4, 2]] : List (List ℕ)).getD s []).getD r' 0 → r = r' := by decide

set_option synthInstance.maxHeartbeats 400000 in
set_option synthInstance.maxSize 4096 in
theorem c6lo13_fHT : ∀ s < 6, ∀ j < 6, ∀ r < 6, (([[0, 0, 0, 0, 0, 1], [0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 1, 1], [0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0]] : List (List ℕ)).getD s []).getD j 0 = 1 → (([[1, 0, 3, 2, 4, 5], [4, 1, 0, 2, 5, 3], [0, 1, 2, 3, 5, 4], [0, 2, 3, 1, 3, 5], [0, 4, 5, 2, 1, 3], [4, 0, 1, 2, 5, 3]] : List (List ℕ)).getD s []).getD j 0 ≠ (([[7, 6, 1, 4, 3, 2], [6, 4, 3, 5, 2, 1], [6, 4, 5, 3, 2, 1], [8, 7, 6, 2, 4, 1], [4, 2, 6, 5, 3, 1], [6, 1, 3, 5, 4, 2]] : List (List ℕ)).getD s []).getD r 0 := by decide

set_option synthInstance.maxHeartbeats 400000 in
set_option synthInstance.maxSize 4096 in
theorem c6lo13_fP3a : ∀ s < 6, ∀ s' < 6, ∀ d < 6, (1 ≤ d ∧ s' ≠ 0 ∧ s' ≠ 2 ∧ (s' = 1 → s = 0 ∧ d = 1) ∧ (s' = 3 → s = 2 ∧ d = 1) ∧ (s = 0 ∧ d = 1 → s' = 1) ∧ (s = 2 ∧ d = 1 → s' = 3) ∧ (s + s / 2 + d + s' + s' / 2) % 2 = 0) → ∀ j < 6, ((([[0, 0, 0, 0, 0, 1], [0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 1, 1], [0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0]] : List (List ℕ)).getD s []).getD j 0 = 0 → (([[0, 0, 0, 0, 0, 1], [0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 1, 1], [0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0]] : List (List ℕ)).getD s' []).getD j 0 = 0 → (([[1, 0, 3, 2, 4, 5], [4, 1, 0, 2, 5, 3], [0, 1, 2, 3, 5, 4], [0, 2, 3, 1, 3, 5], [0, 4, 5, 2, 1, 3], [4, 0, 1, 2, 5, 3]] : List (List ℕ)).getD s []).getD j 0 ≠ (([[1, 0, 3, 2, 4, 5], [4, 1, 0, 2, 5, 3], [0, 1, 2, 3, 5, 4], [0, 2, 3, 1, 3, 5], [0, 4, 5, 2, 1, 3], [4, 0, 1, 2, 5, 3]] : List (List ℕ)).getD s' []).getD j 0 + d) ∧ ((([[0, 0, 0, 0, 0, 1], [0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 1, 1], [0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0]] : List (List ℕ)).getD s []).getD j 0 = 1 → (([[0, 0, 0, 0, 0, 1], [0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 1, 1], [0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0]] : List (List ℕ)).getD s' []).getD j 0 = 1 → (([[1, 0, 3, 2, 4, 5], [4, 1, 0, 2, 5, 3], [0, 1, 2, 3, 5, 4], [0, 2, 3, 1, 3, 5], [0, 4, 5, 2, 1, 3], [4, 0, 1, 2, 5, 3]] : List (List ℕ)).getD s []).getD j 0 ≠ (([[1, 0, 3, 2, 4, 5], [4, 1, 0, 2, 5, 3], [0, 1, 2, 3, 5, 4], [0, 2, 3, 1, 3, 5], [0, 4, 5, 2, 1, 3], [4, 0, 1, 2, 5, 3]] : List (List ℕ)).getD s' []).getD j 0) := by decide

set_option synthInstance.maxHeartbeats 400000 in
set_option synthInstance.maxSize 4096 in
theorem c6lo13_fP3b : ∀ s < 6, ∀ s' < 6, ∀ d < 6, (1 ≤ d ∧ s' ≠ 0 ∧ s' ≠ 2 ∧ (s' = 1 → s = 0 ∧ d = 1) ∧ (s' = 3 → s = 2 ∧ d = 1) ∧ (s = 0 ∧ d = 1 → s' = 1) ∧ (s = 2 ∧ d = 1 → s' = 3) ∧ (s + s / 2 + d + s' + s' / 2) % 2 = 0) → ([1, 0, 0, 2, 0, 0] : List ℕ).getD s' 0 ≠ ([1, 0, 0, 2, 0, 0] : List ℕ).getD s 0 + d := by decide

set_option synthInstance.maxHeartbeats 400000 in
set_option synthInstance.maxSize 4096 in
theorem c6lo13_fP3c : ∀ s < 6, ∀ s' < 6, ∀ d < 6, (1 ≤ d ∧ s' ≠ 0 ∧ s' ≠ 2 ∧ (s' = 1 → s = 0 ∧ d = 1) ∧ (s' = 3 → s = 2 ∧ d = 1) ∧ (s = 0 ∧ d = 1 → s' = 1) ∧ (s = 2 ∧ d = 1 → s' = 3) ∧ (s + s / 2 + d + s' + s' / 2) % 2 = 0) → ∀ r' < 6, r' < d → (([[7, 6, 1, 4, 3, 2], [6, 4, 3, 5, 2, 1], [6, 4, 5, 3, 2, 1], [8, 7, 6, 2, 4, 1], [4, 2, 6, 5, 3, 1], [6, 1, 3, 5, 4, 2]] : List (List ℕ)).getD s' []).getD r' 0 + r' ≠ ([1, 0, 0, 2, 0, 0] : List ℕ).getD s 0 + d + 6 := by decide

set_option synthInstance.maxHeartbeats 400000 in
set_option synthInstance.maxSize 4096 in
theorem c6lo13_fP3d : ∀ s < 6, ∀ s' < 6, ∀ d < 6, (1 ≤ d ∧ s' ≠ 0 ∧ s' ≠ 2 ∧ (s' = 1 → s = 0 ∧ d = 1) ∧ (s' = 3 → s = 2 ∧ d = 1) ∧ (s = 0 ∧ d = 1 → s' = 1) ∧ (s = 2 ∧ d = 1 → s' = 3) ∧ (s + s / 2 + d + s' + s' / 2) % 2 = 0) → ∀ r < 6, ∀ r' < 6, r' = r + d → (([[7, 6, 1, 4, 3, 2], [6, 4, 3, 5, 2, 1], [6, 4, 5, 3, 2, 1], [8, 7, 6, 2, 4, 1], [4, 2, 6, 5, 3, 1], [6, 1, 3, 5, 4, 2]] : List (List ℕ)).getD s []).getD r 0 ≠ (([[7, 6, 1, 4, 3, 2], [6, 4, 3, 5, 2, 1], [6, 4, 5, 3, 2, 1], [8, 7, 6, 2, 4, 1], [4, 2, 6, 5, 3, 1], [6, 1, 3, 5, 4, 2]] : List (List ℕ)).getD s' []).getD r' 0 := by decide

theorem c6lo13_T1 : ∀ i < 12, ∀ j < ([14, 13, 12, 11, 10, 9, 8, 7, 6, 6, 3, 1] : List ℕ).getD i 0, 1 ≤ (([[14, 10, 12, 11, 13, 9, 8, 7, 4, 2, 6, 5, 3, 1], [12, 13, 8, 10, 9, 11, 7, 4, 6, 3, 5, 1, 2], [10, 7, 9, 12, 11, 8, 1, 6, 3, 5, 2, 4], [7, 11, 10, 9, 8, 6, 4, 2, 5, 1, 3], [9, 8, 3, 7, 2, 10, 6, 5, 1, 4], [8, 9, 4, 6, 5, 7, 3, 1, 2], [2, 6, 7, 8, 4, 1, 5, 3], [5, 1, 6, 3, 7, 4, 2], [6, 5, 2, 4, 1, 3], [4, 3, 5, 1, 6, 2], [3, 2, 1], [1]] : List (List ℕ)).getD i []).getD j 0 ∧ (([[14, 10, 12, 11, 13, 9, 8, 7, 4, 2, 6, 5, 3, 1], [12, 13, 8, 10, 9, 11, 7, 4, 6, 3, 5, 1, 2], [10, 7, 9, 12, 11, 8, 1, 6, 3, 5, 2, 4], [7, 11, 10, 9, 8, 6, 4, 2, 5, 1, 3], [9, 8, 3, 7, 2, 10, 6, 5, 1, 4], [8, 9, 4, 6, 5, 7, 3, 1, 2], [2, 6, 7, 8, 4, 1, 5, 3], [5, 1, 6, 3, 7, 4, 2], [6, 5, 2, 4, 1, 3], [4, 3, 5, 1, 6, 2], [3, 2, 1], [1]] : List (List ℕ)).getD i []).getD j 0 ≤ ([14, 13, 12, 11, 10, 9, 8, 7, 6, 6, 3, 1] : List ℕ).getD i 0 ∧ (([[14, 10, 12, 11, 13, 9, 8, 7, 4, 2, 6, 5, 3, 1], [12, 13, 8, 10, 9, 11, 7, 4, 6, 3, 5, 1, 2], [10, 7, 9, 12, 11, 8, 1, 6, 3, 5, 2, 4], [7, 11, 10, 9, 8, 6, 4, 2, 5, 1, 3], [9, 8, 3, 7, 2, 10, 6, 5, 1, 4], [8, 9, 4, 6, 5, 7, 3, 1, 2], [2, 6, 7, 8, 4, 1, 5, 3], [5, 1, 6, 3, 7, 4, 2], [6, 5, 2, 4, 1, 3], [4, 3, 5, 1, 6, 2], [3, 2, 1], [1]] : List (List ℕ)).getD i []).getD j 0 + j ≤ 18 := by decide

theorem c6lo13_T2 : ∀ i < 12, ∀ j < ([14, 13, 12, 11, 10, 9, 8, 7, 6, 6, 3, 1] : List ℕ).getD i 0, ∀ j' < ([14, 13, 12, 11, 10, 9, 8, 7, 6, 6, 3, 1] : List ℕ).getD i 0, (([[14, 10, 12, 11, 13, 9, 8, 7, 4, 2, 6, 5, 3, 1], [12, 13, 8, 10, 9, 11, 7, 4, 6, 3, 5, 1, 2], [10, 7, 9, 12, 11, 8, 1, 6, 3, 5, 2, 4], [7, 11, 10, 9, 8, 6, 4, 2, 5, 1, 3], [9, 8, 3, 7, 2, 10, 6, 5, 1, 4], [8, 9, 4, 6, 5, 7, 3, 1, 2], [2, 6, 7, 8, 4, 1, 5, 3], [5, 1, 6, 3, 7, 4, 2], [6, 5, 2, 4, 1, 3], [4, 3, 5, 1, 6, 2], [3, 2, 1], [1]] : List (List ℕ)).getD i []).getD j 0 = (([[14, 10, 12, 11, 13, 9, 8, 7, 4, 2, 6, 5, 3, 1], [12, 13, 8, 10, 9, 11, 7, 4, 6, 3, 5, 1, 2], [10, 7, 9, 12, 11, 8, 1, 6, 3, 5, 2, 4], [7, 11, 10, 9, 8, 6, 4, 2, 5, 1, 3], [9, 8, 3, 7, 2, 10, 6, 5, 1, 4], [8, 9, 4, 6, 5, 7, 3, 1, 2], [2, 6, 7, 8, 4, 1, 5, 3], [5, 1, 6, 3, 7, 4, 2], [6, 5, 2, 4, 1, 3], [4, 3, 5, 1, 6, 2], [3, 2, 1], [1]] : List (List ℕ)).getD i []).getD j' 0 → j = j' := by decide

theorem c6lo13_T3 : ∀ i < 12, ∀ i' < i, ∀ j < ([14, 13, 12, 11, 10, 9, 8, 7, 6, 6, 3, 1] : List ℕ).getD i 0, j < ([14, 13, 12, 11, 10, 9, 8, 7, 6, 6, 3, 1] : List ℕ).getD i' 0 → (([[14, 10, 12, 11, 13, 9, 8, 7, 4, 2, 6, 5, 3, 1], [12, 13, 8, 10, 9, 11, 7, 4, 6, 3, 5, 1, 2], [10, 7, 9, 12, 11, 8, 1, 6, 3, 5, 2, 4], [7, 11, 10, 9, 8, 6, 4, 2, 5, 1, 3], [9, 8, 3, 7, 2, 10, 6, 5, 1, 4], [8, 9, 4, 6, 5, 7, 3, 1, 2], [2, 6, 7, 8, 4, 1, 5, 3], [5, 1, 6, 3, 7, 4, 2], [6, 5, 2, 4, 1, 3], [4, 3, 5, 1, 6, 2], [3, 2, 1], [1]] : List (List ℕ)).getD i []).getD j 0 ≠ (([[14, 10, 12, 11, 13, 9, 8, 7, 4, 2, 6, 5, 3, 1], [12, 13, 8, 10, 9, 11, 7, 4, 6, 3, 5, 1, 2], [10, 7, 9, 12, 11, 8, 1, 6, 3, 5, 2, 4], [7, 11, 10, 9, 8, 6, 4, 2, 5, 1, 3], [9, 8, 3, 7, 2, 10, 6, 5, 1, 4], [8, 9, 4, 6, 5, 7, 3, 1, 2], [2, 6, 7, 8, 4, 1, 5, 3], [5, 1, 6, 3, 7, 4, 2], [6, 5, 2, 4, 1, 3], [4, 3, 5, 1, 6, 2], [3, 2, 1], [1]] : List (List ℕ)).getD i' []).getD j 0 := by decide

theorem c6lo13_TLb : ∀ i < 12, ([14, 13, 12, 11, 10, 9, 8, 7, 6, 6, 3, 1] : List ℕ).getD i 0 ≤ 14 := by decide

set_option synthInstance.maxHeartbeats 400000 in
set_option synthInstance.maxSize 4096 in
theorem c6lo13_HB : ∀ s < 6, ∀ j < 6, (([[0, 0, 0, 0, 0, 1], [0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 1, 1], [0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0]] : List (List ℕ)).getD s []).getD j 0 = 1 → ∀ i < 12, j < ([14, 13, 12, 11, 10, 9, 8, 7, 6, 6, 3, 1] : List ℕ).getD i 0 → (([[1, 0, 3, 2, 4, 5], [4, 1, 0, 2, 5, 3], [0, 1, 2, 3, 5, 4], [0, 2, 3, 1, 3, 5], [0, 4, 5, 2, 1, 3], [4, 0, 1, 2, 5, 3]] : List (List ℕ)).getD s []).getD j 0 ≠ (([[14, 10, 12, 11, 13, 9, 8, 7, 4, 2, 6, 5, 3, 1], [12, 13, 8, 10, 9, 11, 7, 4, 6, 3, 5, 1, 2], [10, 7, 9, 12, 11, 8, 1, 6, 3, 5, 2, 4], [7, 11, 10, 9, 8, 6, 4, 2, 5, 1, 3], [9, 8, 3, 7, 2, 10, 6, 5, 1, 4], [8, 9, 4, 6, 5, 7, 3, 1, 2], [2, 6, 7, 8, 4, 1, 5, 3], [5, 1, 6, 3, 7, 4, 2], [6, 5, 2, 4, 1, 3], [4, 3, 5, 1, 6, 2], [3, 2, 1], [1]] : List (List ℕ)).getD i []).getD j 0 := by decide

set_option synthInstance.maxHeartbeats 400000 in
set_option synthInstance.maxSize 4096 in
theorem c6lo13_F4 : ∀ s < 6, ∀ L < 20, 15 ≤ L → (s + s / 2) % 2 = L % 2 → (s < 4 → 16 ≤ L) →
    ∀ i < 12, ∀ j < ([14, 13, 12, 11, 10, 9, 8, 7, 6, 6, 3, 1] : List ℕ).getD i 0, (j < 6 → (([[0, 0, 0, 0, 0, 1], [0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 1, 1], [0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0]] : List (List ℕ)).getD s []).getD j 0 = 0) → (if j < 6 then (if (([[0, 0, 0, 0, 0, 1], [0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 1, 1], [0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0]] : List (List ℕ)).getD s []).getD j 0 = 1 then (([[1, 0, 3, 2, 4, 5], [4, 1, 0, 2, 5, 3], [0, 1, 2, 3, 5, 4], [0, 2, 3, 1, 3, 5], [0, 4, 5, 2, 1, 3], [4, 0, 1, 2, 5, 3]] : List (List ℕ)).getD s []).getD j 0 else L - (([[1, 0, 3, 2, 4, 5], [4, 1, 0, 2, 5, 3], [0, 1, 2, 3, 5, 4], [0, 2, 3, 1, 3, 5], [0, 4, 5, 2, 1, 3], [4, 0, 1, 2, 5, 3]] : List (List ℕ)).getD s []).getD j 0) else if L ≤ j + 6 then (([[7, 6, 1, 4, 3, 2], [6, 4, 3, 5, 2, 1], [6, 4, 5, 3, 2, 1], [8, 7, 6, 2, 4, 1], [4, 2, 6, 5, 3, 1], [6, 1, 3, 5, 4, 2]] : List (List ℕ)).getD s []).getD (j + 6 - L) 0 else L + ([1, 0, 0, 2, 0, 0] : List ℕ).getD s 0 - j) ≠ (([[14, 10, 12, 11, 13, 9, 8, 7, 4, 2, 6, 5, 3, 1], [12, 13, 8, 10, 9, 11, 7, 4, 6, 3, 5, 1, 2], [10, 7, 9, 12, 11, 8, 1, 6, 3, 5, 2, 4], [7, 11, 10, 9, 8, 6, 4, 2, 5, 1, 3], [9, 8, 3, 7, 2, 10, 6, 5, 1, 4], [8, 9, 4, 6, 5, 7, 3, 1, 2], [2, 6, 7, 8, 4, 1, 5, 3], [5, 1, 6, 3, 7, 4, 2], [6, 5, 2, 4, 1, 3], [4, 3, 5, 1, 6, 2], [3, 2, 1], [1]] : List (List ℕ)).getD i []).getD j 0 := by decide

/-- The case `a = 6` with parts below `6` equal to `{1, 4, 5}`. -/
theorem case6_lo145 (n : ℕ) (lam : Nat.Partition n)
    (ha : lam.parts.count 6 = 2)
    (hrest : ∀ b ≠ 6, lam.parts.count b ≤ 1)
    (hnf : ∀ v, 1 ≤ v → v < 6 → v ∈ lam.parts ∨ v + 6 ∈ lam.parts)
    (m1 : 1 ∈ lam.parts) (n2 : 2 ∉ lam.parts) (n3 : 3 ∉ lam.parts) (m4 : 4 ∈ lam.parts) (m5 : 5 ∈ lam.parts)
    (hw : IsWide lam.parts) : IsLatin lam.parts := by
  classical
  have f2 : 8 ∈ lam.parts := by
    rcases hnf 2 (by norm_num) (by norm_num) with h | h
    · exact absurd h n2
    · simpa using h
  have f3 : 9 ∈ lam.parts := by
    rcases hnf 3 (by norm_num) (by norm_num) with h | h
    · exact absurd h n3
    · simpa using h
  have hex : ∃ g, 7 ≤ g ∧ g ∉ lam.parts :=
    ⟨n + 7, by omega, fun h => by have := Nat.Partition.le_of_mem_parts h; omega⟩
  have hg7 : 7 ≤ Nat.find hex := (Nat.find_spec hex).1
  have hgn : Nat.find hex ∉ lam.parts := (Nat.find_spec hex).2
  have hmem : ∀ d, 7 ≤ d → d < Nat.find hex → d ∈ lam.parts :=
    fun d h7 hd => by_contra fun hc => Nat.find_min hex hd ⟨h7, hc⟩
  obtain ⟨m, hgm⟩ : ∃ m, Nat.find hex = m + 1 := ⟨Nat.find hex - 1, by omega⟩
  rw [hgm] at hg7 hgn hmem
  have e2 : m + 1 ≠ 8 := fun h => hgn (by rw [h]; exact f2)
  have e3 : m + 1 ≠ 9 := fun h => hgn (by rw [h]; exact f3)
  have hcnt : ∀ d, d ≤ m + 1 → lam.parts.count d =
      if d = 6 then 2 else if d = 1 ∨ d = 4 ∨ d = 5 ∨ (7 ≤ d ∧ d ≤ m) then 1 else 0 := by
    intro d hd
    by_cases d6 : d = 6
    · rw [if_pos d6, d6, ha]
    rw [if_neg d6]
    by_cases hc : d = 1 ∨ d = 4 ∨ d = 5 ∨ (7 ≤ d ∧ d ≤ m)
    · rw [if_pos hc]
      rcases hc with h|h|h|h
      · rw [h]; exact le_antisymm (hrest 1 (by omega)) (one_le_count m1)
      · rw [h]; exact le_antisymm (hrest 4 (by omega)) (one_le_count m4)
      · rw [h]; exact le_antisymm (hrest 5 (by omega)) (one_le_count m5)
      · exact le_antisymm (hrest d (by omega)) (one_le_count (hmem d h.1 (by omega)))
    rw [if_neg hc]
    apply Multiset.count_eq_zero.mpr
    intro hd'
    have := lam.parts_pos hd'
    rcases (show d = 2 ∨ d = 3 ∨ d = m + 1 by omega) with h|h|h
    · exact n2 (h ▸ hd')
    · exact n3 (h ▸ hd')
    · exact hgn (h ▸ hd')
  by_cases hM : 11 ≤ m
  · refine (not_wide_of lam [11, 10, 9, 8, 7, 6, 6, 5, 4, 1] 6 ?_ (by decide) (by decide) hw).elim
    intro x
    by_cases hx : x ≤ 11
    · rw [hcnt x (by omega)]
      interval_cases x <;> (split_ifs <;> first | decide | omega)
    · rw [List.count_eq_zero.mpr (by simp; omega)]
      exact Nat.zero_le _
  have hm6 : 6 ≤ m := by omega
  have hmh : m ≤ 10 := by omega
  interval_cases m
  · refine finish lam 7 [6, 6, 5, 4, 1] [[2, 6, 5, 4, 3, 1], [6, 5, 4, 3, 1, 2], [5, 4, 3, 1, 2], [4, 3, 1, 2], [1]]
      (fun d hd => hrest d (by omega)) ?_ (by decide) (by decide) (by decide) (by decide) (by decide)
    intro d hd
    rw [hcnt d hd]
    interval_cases d <;> decide
  · omega
  · omega
  · refine finish lam 10 [9, 8, 7, 6, 6, 5, 4, 1] [[8, 9, 3, 7, 6, 5, 4, 2, 1], [7, 1, 8, 6, 5, 4, 2, 3], [5, 7, 6, 4, 3, 2, 1], [4, 6, 5, 3, 2, 1], [6, 5, 4, 2, 1, 3], [2, 3, 1, 5, 4], [3, 4, 2, 1], [1]]
      (fun d hd => hrest d (by omega)) ?_ (by decide) (by decide) (by decide) (by decide) (by decide)
    intro d hd
    rw [hcnt d hd]
    interval_cases d <;> decide
  · refine finish lam 11 [10, 9, 8, 7, 6, 6, 5, 4, 1] [[10, 2, 9, 8, 7, 6, 5, 4, 3, 1], [7, 9, 8, 4, 6, 5, 3, 1, 2], [8, 5, 6, 7, 3, 1, 4, 2], [5, 7, 2, 6, 4, 3, 1], [6, 3, 4, 5, 1, 2], [2, 6, 1, 3, 5, 4], [3, 4, 5, 1, 2], [4, 1, 3, 2], [1]]
      (fun d hd => hrest d (by omega)) ?_ (by decide) (by decide) (by decide) (by decide) (by decide)
    intro d hd
    rw [hcnt d hd]
    interval_cases d <;> decide

/-- The case `a = 6` with parts below `6` equal to `{1, 2, 3, 4, 5}`. -/
theorem case6_lo12345 (n : ℕ) (lam : Nat.Partition n)
    (ha : lam.parts.count 6 = 2)
    (hrest : ∀ b ≠ 6, lam.parts.count b ≤ 1)
    (hnf : ∀ v, 1 ≤ v → v < 6 → v ∈ lam.parts ∨ v + 6 ∈ lam.parts)
    (m1 : 1 ∈ lam.parts) (m2 : 2 ∈ lam.parts) (m3 : 3 ∈ lam.parts) (m4 : 4 ∈ lam.parts) (m5 : 5 ∈ lam.parts)
    (hw : IsWide lam.parts) : IsLatin lam.parts := by
  classical
  have hex : ∃ g, 7 ≤ g ∧ g ∉ lam.parts :=
    ⟨n + 7, by omega, fun h => by have := Nat.Partition.le_of_mem_parts h; omega⟩
  have hg7 : 7 ≤ Nat.find hex := (Nat.find_spec hex).1
  have hgn : Nat.find hex ∉ lam.parts := (Nat.find_spec hex).2
  have hmem : ∀ d, 7 ≤ d → d < Nat.find hex → d ∈ lam.parts :=
    fun d h7 hd => by_contra fun hc => Nat.find_min hex hd ⟨h7, hc⟩
  obtain ⟨m, hgm⟩ : ∃ m, Nat.find hex = m + 1 := ⟨Nat.find hex - 1, by omega⟩
  rw [hgm] at hg7 hgn hmem
  have hcnt : ∀ d, d ≤ m + 1 → lam.parts.count d =
      if d = 6 then 2 else if d = 1 ∨ d = 2 ∨ d = 3 ∨ d = 4 ∨ d = 5 ∨ (7 ≤ d ∧ d ≤ m) then 1 else 0 := by
    intro d hd
    by_cases d6 : d = 6
    · rw [if_pos d6, d6, ha]
    rw [if_neg d6]
    by_cases hc : d = 1 ∨ d = 2 ∨ d = 3 ∨ d = 4 ∨ d = 5 ∨ (7 ≤ d ∧ d ≤ m)
    · rw [if_pos hc]
      rcases hc with h|h|h|h|h|h
      · rw [h]; exact le_antisymm (hrest 1 (by omega)) (one_le_count m1)
      · rw [h]; exact le_antisymm (hrest 2 (by omega)) (one_le_count m2)
      · rw [h]; exact le_antisymm (hrest 3 (by omega)) (one_le_count m3)
      · rw [h]; exact le_antisymm (hrest 4 (by omega)) (one_le_count m4)
      · rw [h]; exact le_antisymm (hrest 5 (by omega)) (one_le_count m5)
      · exact le_antisymm (hrest d (by omega)) (one_le_count (hmem d h.1 (by omega)))
    rw [if_neg hc]
    apply Multiset.count_eq_zero.mpr
    intro hd'
    have := lam.parts_pos hd'
    rcases (show d = m + 1 by omega) with h
    · exact hgn (h ▸ hd')
  by_cases hM : 6 ≤ m
  · refine (not_wide_of lam [6, 6, 5, 4, 3, 2, 1] 1 ?_ (by decide) (by decide) hw).elim
    intro x
    by_cases hx : x ≤ 6
    · rw [hcnt x (by omega)]
      interval_cases x <;> (split_ifs <;> first | decide | omega)
    · rw [List.count_eq_zero.mpr (by simp; omega)]
      exact Nat.zero_le _
  omega

/-- The case `a = 6` with parts below `6` equal to `{1, 2, 3, 4}`. -/
theorem case6_lo1234 (n : ℕ) (lam : Nat.Partition n)
    (ha : lam.parts.count 6 = 2)
    (hrest : ∀ b ≠ 6, lam.parts.count b ≤ 1)
    (hnf : ∀ v, 1 ≤ v → v < 6 → v ∈ lam.parts ∨ v + 6 ∈ lam.parts)
    (m1 : 1 ∈ lam.parts) (m2 : 2 ∈ lam.parts) (m3 : 3 ∈ lam.parts) (m4 : 4 ∈ lam.parts) (n5 : 5 ∉ lam.parts)
    (hw : IsWide lam.parts) : IsLatin lam.parts := by
  classical
  have f5 : 11 ∈ lam.parts := by
    rcases hnf 5 (by norm_num) (by norm_num) with h | h
    · exact absurd h n5
    · simpa using h
  have hex : ∃ g, 7 ≤ g ∧ g ∉ lam.parts :=
    ⟨n + 7, by omega, fun h => by have := Nat.Partition.le_of_mem_parts h; omega⟩
  have hg7 : 7 ≤ Nat.find hex := (Nat.find_spec hex).1
  have hgn : Nat.find hex ∉ lam.parts := (Nat.find_spec hex).2
  have hmem : ∀ d, 7 ≤ d → d < Nat.find hex → d ∈ lam.parts :=
    fun d h7 hd => by_contra fun hc => Nat.find_min hex hd ⟨h7, hc⟩
  obtain ⟨m, hgm⟩ : ∃ m, Nat.find hex = m + 1 := ⟨Nat.find hex - 1, by omega⟩
  rw [hgm] at hg7 hgn hmem
  have e5 : m + 1 ≠ 11 := fun h => hgn (by rw [h]; exact f5)
  have hcnt : ∀ d, d ≤ m + 1 → lam.parts.count d =
      if d = 6 then 2 else if d = 1 ∨ d = 2 ∨ d = 3 ∨ d = 4 ∨ (7 ≤ d ∧ d ≤ m) then 1 else 0 := by
    intro d hd
    by_cases d6 : d = 6
    · rw [if_pos d6, d6, ha]
    rw [if_neg d6]
    by_cases hc : d = 1 ∨ d = 2 ∨ d = 3 ∨ d = 4 ∨ (7 ≤ d ∧ d ≤ m)
    · rw [if_pos hc]
      rcases hc with h|h|h|h|h
      · rw [h]; exact le_antisymm (hrest 1 (by omega)) (one_le_count m1)
      · rw [h]; exact le_antisymm (hrest 2 (by omega)) (one_le_count m2)
      · rw [h]; exact le_antisymm (hrest 3 (by omega)) (one_le_count m3)
      · rw [h]; exact le_antisymm (hrest 4 (by omega)) (one_le_count m4)
      · exact le_antisymm (hrest d (by omega)) (one_le_count (hmem d h.1 (by omega)))
    rw [if_neg hc]
    apply Multiset.count_eq_zero.mpr
    intro hd'
    have := lam.parts_pos hd'
    rcases (show d = 5 ∨ d = m + 1 by omega) with h|h
    · exact n5 (h ▸ hd')
    · exact hgn (h ▸ hd')
  by_cases hM : 11 ≤ m
  · refine (not_wide_of lam [11, 10, 9, 8, 7, 6, 6, 4, 3, 2, 1] 6 ?_ (by decide) (by decide) hw).elim
    intro x
    by_cases hx : x ≤ 11
    · rw [hcnt x (by omega)]
      interval_cases x <;> (split_ifs <;> first | decide | omega)
    · rw [List.count_eq_zero.mpr (by simp; omega)]
      exact Nat.zero_le _
  have hm6 : 6 ≤ m := by omega
  have hmh : m ≤ 10 := by omega
  interval_cases m
  · refine finish lam 7 [6, 6, 4, 3, 2, 1] [[6, 5, 4, 3, 2, 1], [5, 6, 3, 4, 1, 2], [4, 3, 2, 1], [3, 2, 1], [2, 1], [1]]
      (fun d hd => hrest d (by omega)) ?_ (by decide) (by decide) (by decide) (by decide) (by decide)
    intro d hd
    rw [hcnt d hd]
    interval_cases d <;> decide
  · refine finish lam 8 [7, 6, 6, 4, 3, 2, 1] [[7, 6, 5, 4, 3, 2, 1], [6, 5, 4, 3, 2, 1], [5, 4, 6, 2, 1, 3], [4, 3, 2, 1], [3, 2, 1], [2, 1], [1]]
      (fun d hd => hrest d (by omega)) ?_ (by decide) (by decide) (by decide) (by decide) (by decide)
    intro d hd
    rw [hcnt d hd]
    interval_cases d <;> decide
  · refine finish lam 9 [8, 7, 6, 6, 4, 3, 2, 1] [[8, 7, 3, 6, 5, 4, 2, 1], [7, 5, 6, 4, 2, 3, 1], [5, 6, 4, 2, 3, 1], [6, 4, 5, 3, 1, 2], [4, 3, 2, 1], [3, 2, 1], [2, 1], [1]]
      (fun d hd => hrest d (by omega)) ?_ (by decide) (by decide) (by decide) (by decide) (by decide)
    intro d hd
    rw [hcnt d hd]
    interval_cases d <;> decide
  · refine finish lam 10 [9, 8, 7, 6, 6, 4, 3, 2, 1] [[9, 8, 7, 4, 6, 5, 3, 2, 1], [8, 7, 5, 6, 3, 4, 2, 1], [7, 6, 3, 5, 4, 2, 1], [6, 5, 4, 3, 2, 1], [5, 4, 6, 2, 1, 3], [4, 3, 2, 1], [3, 2, 1], [2, 1], [1]]
      (fun d hd => hrest d (by omega)) ?_ (by decide) (by decide) (by decide) (by decide) (by decide)
    intro d hd
    rw [hcnt d hd]
    interval_cases d <;> decide
  · omega

/-- The case `a = 6` with parts below `6` equal to `{1, 2, 3, 5}`. -/
theorem case6_lo1235 (n : ℕ) (lam : Nat.Partition n)
    (ha : lam.parts.count 6 = 2)
    (hrest : ∀ b ≠ 6, lam.parts.count b ≤ 1)
    (hnf : ∀ v, 1 ≤ v → v < 6 → v ∈ lam.parts ∨ v + 6 ∈ lam.parts)
    (m1 : 1 ∈ lam.parts) (m2 : 2 ∈ lam.parts) (m3 : 3 ∈ lam.parts) (n4 : 4 ∉ lam.parts) (m5 : 5 ∈ lam.parts)
    (hw : IsWide lam.parts) : IsLatin lam.parts := by
  classical
  have f4 : 10 ∈ lam.parts := by
    rcases hnf 4 (by norm_num) (by norm_num) with h | h
    · exact absurd h n4
    · simpa using h
  have hex : ∃ g, 7 ≤ g ∧ g ∉ lam.parts :=
    ⟨n + 7, by omega, fun h => by have := Nat.Partition.le_of_mem_parts h; omega⟩
  have hg7 : 7 ≤ Nat.find hex := (Nat.find_spec hex).1
  have hgn : Nat.find hex ∉ lam.parts := (Nat.find_spec hex).2
  have hmem : ∀ d, 7 ≤ d → d < Nat.find hex → d ∈ lam.parts :=
    fun d h7 hd => by_contra fun hc => Nat.find_min hex hd ⟨h7, hc⟩
  obtain ⟨m, hgm⟩ : ∃ m, Nat.find hex = m + 1 := ⟨Nat.find hex - 1, by omega⟩
  rw [hgm] at hg7 hgn hmem
  have e4 : m + 1 ≠ 10 := fun h => hgn (by rw [h]; exact f4)
  have hcnt : ∀ d, d ≤ m + 1 → lam.parts.count d =
      if d = 6 then 2 else if d = 1 ∨ d = 2 ∨ d = 3 ∨ d = 5 ∨ (7 ≤ d ∧ d ≤ m) then 1 else 0 := by
    intro d hd
    by_cases d6 : d = 6
    · rw [if_pos d6, d6, ha]
    rw [if_neg d6]
    by_cases hc : d = 1 ∨ d = 2 ∨ d = 3 ∨ d = 5 ∨ (7 ≤ d ∧ d ≤ m)
    · rw [if_pos hc]
      rcases hc with h|h|h|h|h
      · rw [h]; exact le_antisymm (hrest 1 (by omega)) (one_le_count m1)
      · rw [h]; exact le_antisymm (hrest 2 (by omega)) (one_le_count m2)
      · rw [h]; exact le_antisymm (hrest 3 (by omega)) (one_le_count m3)
      · rw [h]; exact le_antisymm (hrest 5 (by omega)) (one_le_count m5)
      · exact le_antisymm (hrest d (by omega)) (one_le_count (hmem d h.1 (by omega)))
    rw [if_neg hc]
    apply Multiset.count_eq_zero.mpr
    intro hd'
    have := lam.parts_pos hd'
    rcases (show d = 4 ∨ d = m + 1 by omega) with h|h
    · exact n4 (h ▸ hd')
    · exact hgn (h ▸ hd')
  by_cases hM : 10 ≤ m
  · refine (not_wide_of lam [10, 9, 8, 7, 6, 6, 5, 3, 2, 1] 5 ?_ (by decide) (by decide) hw).elim
    intro x
    by_cases hx : x ≤ 10
    · rw [hcnt x (by omega)]
      interval_cases x <;> (split_ifs <;> first | decide | omega)
    · rw [List.count_eq_zero.mpr (by simp; omega)]
      exact Nat.zero_le _
  have hm6 : 6 ≤ m := by omega
  have hmh : m ≤ 9 := by omega
  interval_cases m
  · refine finish lam 7 [6, 6, 5, 3, 2, 1] [[4, 6, 5, 1, 3, 2], [6, 5, 4, 3, 2, 1], [5, 4, 3, 2, 1], [3, 2, 1], [2, 1], [1]]
      (fun d hd => hrest d (by omega)) ?_ (by decide) (by decide) (by decide) (by decide) (by decide)
    intro d hd
    rw [hcnt d hd]
    interval_cases d <;> decide
  · refine finish lam 8 [7, 6, 6, 5, 3, 2, 1] [[7, 6, 2, 5, 4, 3, 1], [5, 4, 6, 1, 3, 2], [6, 5, 4, 3, 2, 1], [4, 3, 5, 2, 1], [3, 2, 1], [2, 1], [1]]
      (fun d hd => hrest d (by omega)) ?_ (by decide) (by decide) (by decide) (by decide) (by decide)
    intro d hd
    rw [hcnt d hd]
    interval_cases d <;> decide
  · refine finish lam 9 [8, 7, 6, 6, 5, 3, 2, 1] [[8, 7, 3, 6, 5, 4, 2, 1], [7, 6, 5, 2, 4, 3, 1], [6, 3, 4, 5, 2, 1], [5, 4, 6, 3, 1, 2], [4, 5, 2, 1, 3], [3, 2, 1], [2, 1], [1]]
      (fun d hd => hrest d (by omega)) ?_ (by decide) (by decide) (by decide) (by decide) (by decide)
    intro d hd
    rw [hcnt d hd]
    interval_cases d <;> decide
  · omega

/-- The case `a = 6` with parts below `6` equal to `{1, 2, 4, 5}`. -/
theorem case6_lo1245 (n : ℕ) (lam : Nat.Partition n)
    (ha : lam.parts.count 6 = 2)
    (hrest : ∀ b ≠ 6, lam.parts.count b ≤ 1)
    (hnf : ∀ v, 1 ≤ v → v < 6 → v ∈ lam.parts ∨ v + 6 ∈ lam.parts)
    (m1 : 1 ∈ lam.parts) (m2 : 2 ∈ lam.parts) (n3 : 3 ∉ lam.parts) (m4 : 4 ∈ lam.parts) (m5 : 5 ∈ lam.parts)
    (hw : IsWide lam.parts) : IsLatin lam.parts := by
  classical
  have f3 : 9 ∈ lam.parts := by
    rcases hnf 3 (by norm_num) (by norm_num) with h | h
    · exact absurd h n3
    · simpa using h
  have hex : ∃ g, 7 ≤ g ∧ g ∉ lam.parts :=
    ⟨n + 7, by omega, fun h => by have := Nat.Partition.le_of_mem_parts h; omega⟩
  have hg7 : 7 ≤ Nat.find hex := (Nat.find_spec hex).1
  have hgn : Nat.find hex ∉ lam.parts := (Nat.find_spec hex).2
  have hmem : ∀ d, 7 ≤ d → d < Nat.find hex → d ∈ lam.parts :=
    fun d h7 hd => by_contra fun hc => Nat.find_min hex hd ⟨h7, hc⟩
  obtain ⟨m, hgm⟩ : ∃ m, Nat.find hex = m + 1 := ⟨Nat.find hex - 1, by omega⟩
  rw [hgm] at hg7 hgn hmem
  have e3 : m + 1 ≠ 9 := fun h => hgn (by rw [h]; exact f3)
  have hcnt : ∀ d, d ≤ m + 1 → lam.parts.count d =
      if d = 6 then 2 else if d = 1 ∨ d = 2 ∨ d = 4 ∨ d = 5 ∨ (7 ≤ d ∧ d ≤ m) then 1 else 0 := by
    intro d hd
    by_cases d6 : d = 6
    · rw [if_pos d6, d6, ha]
    rw [if_neg d6]
    by_cases hc : d = 1 ∨ d = 2 ∨ d = 4 ∨ d = 5 ∨ (7 ≤ d ∧ d ≤ m)
    · rw [if_pos hc]
      rcases hc with h|h|h|h|h
      · rw [h]; exact le_antisymm (hrest 1 (by omega)) (one_le_count m1)
      · rw [h]; exact le_antisymm (hrest 2 (by omega)) (one_le_count m2)
      · rw [h]; exact le_antisymm (hrest 4 (by omega)) (one_le_count m4)
      · rw [h]; exact le_antisymm (hrest 5 (by omega)) (one_le_count m5)
      · exact le_antisymm (hrest d (by omega)) (one_le_count (hmem d h.1 (by omega)))
    rw [if_neg hc]
    apply Multiset.count_eq_zero.mpr
    intro hd'
    have := lam.parts_pos hd'
    rcases (show d = 3 ∨ d = m + 1 by omega) with h|h
    · exact n3 (h ▸ hd')
    · exact hgn (h ▸ hd')
  by_cases hM : 9 ≤ m
  · refine (not_wide_of lam [9, 8, 7, 6, 6, 5, 4, 2, 1] 4 ?_ (by decide) (by decide) hw).elim
    intro x
    by_cases hx : x ≤ 9
    · rw [hcnt x (by omega)]
      interval_cases x <;> (split_ifs <;> first | decide | omega)
    · rw [List.count_eq_zero.mpr (by simp; omega)]
      exact Nat.zero_le _
  have hm6 : 6 ≤ m := by omega
  have hmh : m ≤ 8 := by omega
  interval_cases m
  · refine finish lam 7 [6, 6, 5, 4, 2, 1] [[6, 5, 4, 3, 2, 1], [5, 6, 3, 4, 1, 2], [4, 2, 5, 1, 3], [3, 4, 1, 2], [2, 1], [1]]
      (fun d hd => hrest d (by omega)) ?_ (by decide) (by decide) (by decide) (by decide) (by decide)
    intro d hd
    rw [hcnt d hd]
    interval_cases d <;> decide
  · refine finish lam 8 [7, 6, 6, 5, 4, 2, 1] [[7, 6, 5, 4, 3, 2, 1], [6, 5, 4, 3, 2, 1], [5, 4, 6, 2, 1, 3], [3, 2, 1, 5, 4], [4, 3, 2, 1], [2, 1], [1]]
      (fun d hd => hrest d (by omega)) ?_ (by decide) (by decide) (by decide) (by decide) (by decide)
    intro d hd
    rw [hcnt d hd]
    interval_cases d <;> decide
  · omega

/-- The case `a = 6` with parts below `6` equal to `{1, 3, 4, 5}`. -/
theorem case6_lo1345 (n : ℕ) (lam : Nat.Partition n)
    (ha : lam.parts.count 6 = 2)
    (hrest : ∀ b ≠ 6, lam.parts.count b ≤ 1)
    (hnf : ∀ v, 1 ≤ v → v < 6 → v ∈ lam.parts ∨ v + 6 ∈ lam.parts)
    (m1 : 1 ∈ lam.parts) (n2 : 2 ∉ lam.parts) (m3 : 3 ∈ lam.parts) (m4 : 4 ∈ lam.parts) (m5 : 5 ∈ lam.parts)
    (hw : IsWide lam.parts) : IsLatin lam.parts := by
  classical
  have f2 : 8 ∈ lam.parts := by
    rcases hnf 2 (by norm_num) (by norm_num) with h | h
    · exact absurd h n2
    · simpa using h
  have hex : ∃ g, 7 ≤ g ∧ g ∉ lam.parts :=
    ⟨n + 7, by omega, fun h => by have := Nat.Partition.le_of_mem_parts h; omega⟩
  have hg7 : 7 ≤ Nat.find hex := (Nat.find_spec hex).1
  have hgn : Nat.find hex ∉ lam.parts := (Nat.find_spec hex).2
  have hmem : ∀ d, 7 ≤ d → d < Nat.find hex → d ∈ lam.parts :=
    fun d h7 hd => by_contra fun hc => Nat.find_min hex hd ⟨h7, hc⟩
  obtain ⟨m, hgm⟩ : ∃ m, Nat.find hex = m + 1 := ⟨Nat.find hex - 1, by omega⟩
  rw [hgm] at hg7 hgn hmem
  have e2 : m + 1 ≠ 8 := fun h => hgn (by rw [h]; exact f2)
  have hcnt : ∀ d, d ≤ m + 1 → lam.parts.count d =
      if d = 6 then 2 else if d = 1 ∨ d = 3 ∨ d = 4 ∨ d = 5 ∨ (7 ≤ d ∧ d ≤ m) then 1 else 0 := by
    intro d hd
    by_cases d6 : d = 6
    · rw [if_pos d6, d6, ha]
    rw [if_neg d6]
    by_cases hc : d = 1 ∨ d = 3 ∨ d = 4 ∨ d = 5 ∨ (7 ≤ d ∧ d ≤ m)
    · rw [if_pos hc]
      rcases hc with h|h|h|h|h
      · rw [h]; exact le_antisymm (hrest 1 (by omega)) (one_le_count m1)
      · rw [h]; exact le_antisymm (hrest 3 (by omega)) (one_le_count m3)
      · rw [h]; exact le_antisymm (hrest 4 (by omega)) (one_le_count m4)
      · rw [h]; exact le_antisymm (hrest 5 (by omega)) (one_le_count m5)
      · exact le_antisymm (hrest d (by omega)) (one_le_count (hmem d h.1 (by omega)))
    rw [if_neg hc]
    apply Multiset.count_eq_zero.mpr
    intro hd'
    have := lam.parts_pos hd'
    rcases (show d = 2 ∨ d = m + 1 by omega) with h|h
    · exact n2 (h ▸ hd')
    · exact hgn (h ▸ hd')
  by_cases hM : 8 ≤ m
  · refine (not_wide_of lam [8, 7, 6, 6, 5, 4, 3, 1] 3 ?_ (by decide) (by decide) hw).elim
    intro x
    by_cases hx : x ≤ 8
    · rw [hcnt x (by omega)]
      interval_cases x <;> (split_ifs <;> first | decide | omega)
    · rw [List.count_eq_zero.mpr (by simp; omega)]
      exact Nat.zero_le _
  have hm6 : 6 ≤ m := by omega
  have hmh : m ≤ 7 := by omega
  interval_cases m
  · refine finish lam 7 [6, 6, 5, 4, 3, 1] [[2, 6, 5, 4, 3, 1], [6, 5, 4, 3, 1, 2], [5, 4, 3, 1, 2], [4, 3, 1, 2], [3, 1, 2], [1]]
      (fun d hd => hrest d (by omega)) ?_ (by decide) (by decide) (by decide) (by decide) (by decide)
    intro d hd
    rw [hcnt d hd]
    interval_cases d <;> decide
  · omega

set_option maxHeartbeats 4000000 in
/-- The case `a = 6` with parts below `6` equal to `{1}`. -/
theorem case6_lo1 (n : ℕ) (lam : Nat.Partition n)
    (ha : lam.parts.count 6 = 2)
    (hrest : ∀ b ≠ 6, lam.parts.count b ≤ 1)
    (hnf : ∀ v, 1 ≤ v → v < 6 → v ∈ lam.parts ∨ v + 6 ∈ lam.parts)
    (m1 : 1 ∈ lam.parts) (n2 : 2 ∉ lam.parts) (n3 : 3 ∉ lam.parts) (n4 : 4 ∉ lam.parts) (n5 : 5 ∉ lam.parts)
    (hw : IsWide lam.parts) : IsLatin lam.parts := by
  classical
  have f2 : 8 ∈ lam.parts := by
    rcases hnf 2 (by norm_num) (by norm_num) with h | h
    · exact absurd h n2
    · simpa using h
  have f3 : 9 ∈ lam.parts := by
    rcases hnf 3 (by norm_num) (by norm_num) with h | h
    · exact absurd h n3
    · simpa using h
  have f4 : 10 ∈ lam.parts := by
    rcases hnf 4 (by norm_num) (by norm_num) with h | h
    · exact absurd h n4
    · simpa using h
  have f5 : 11 ∈ lam.parts := by
    rcases hnf 5 (by norm_num) (by norm_num) with h | h
    · exact absurd h n5
    · simpa using h
  have hex : ∃ g, 7 ≤ g ∧ g ∉ lam.parts :=
    ⟨n + 7, by omega, fun h => by have := Nat.Partition.le_of_mem_parts h; omega⟩
  have hg7 : 7 ≤ Nat.find hex := (Nat.find_spec hex).1
  have hgn : Nat.find hex ∉ lam.parts := (Nat.find_spec hex).2
  have hmem : ∀ d, 7 ≤ d → d < Nat.find hex → d ∈ lam.parts :=
    fun d h7 hd => by_contra fun hc => Nat.find_min hex hd ⟨h7, hc⟩
  obtain ⟨m, hgm⟩ : ∃ m, Nat.find hex = m + 1 := ⟨Nat.find hex - 1, by omega⟩
  rw [hgm] at hg7 hgn hmem
  have e2 : m + 1 ≠ 8 := fun h => hgn (by rw [h]; exact f2)
  have e3 : m + 1 ≠ 9 := fun h => hgn (by rw [h]; exact f3)
  have e4 : m + 1 ≠ 10 := fun h => hgn (by rw [h]; exact f4)
  have e5 : m + 1 ≠ 11 := fun h => hgn (by rw [h]; exact f5)
  have hcnt : ∀ d, d ≤ m + 1 → lam.parts.count d =
      if d = 6 then 2 else if d = 1 ∨ (7 ≤ d ∧ d ≤ m) then 1 else 0 := by
    intro d hd
    by_cases d6 : d = 6
    · rw [if_pos d6, d6, ha]
    rw [if_neg d6]
    by_cases hc : d = 1 ∨ (7 ≤ d ∧ d ≤ m)
    · rw [if_pos hc]
      rcases hc with h|h
      · rw [h]; exact le_antisymm (hrest 1 (by omega)) (one_le_count m1)
      · exact le_antisymm (hrest d (by omega)) (one_le_count (hmem d h.1 (by omega)))
    rw [if_neg hc]
    apply Multiset.count_eq_zero.mpr
    intro hd'
    have := lam.parts_pos hd'
    rcases (show d = 2 ∨ d = 3 ∨ d = 4 ∨ d = 5 ∨ d = m + 1 by omega) with h|h|h|h|h
    · exact n2 (h ▸ hd')
    · exact n3 (h ▸ hd')
    · exact n4 (h ▸ hd')
    · exact n5 (h ▸ hd')
    · exact hgn (h ▸ hd')
  by_cases hM : 17 ≤ m
  · obtain ⟨S, hS⟩ : ∃ S : ℕ → ℕ → ℕ, ∀ m L, S m L =
        if m % 2 = 0 ∧ L = m then 0 else if m % 2 = 0 ∧ L + 1 = m then 1 else if m % 2 = 1 ∧ L = m then 2 else if m % 2 = 1 ∧ L + 1 = m then 3 else if L % 2 = 0 then 4 else 5 := ⟨_, fun _ _ => rfl⟩
    obtain ⟨E, hE⟩ : ∃ E : ℕ → ℕ → ℕ → ℕ, ∀ m L j, E m L j =
        if j < 6 then (if (([[0, 0, 0, 1, 0, 0], [0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0], [0, 1, 0, 1, 0, 0], [0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0]] : List (List ℕ)).getD (S m L) []).getD j 0 = 1 then (([[1, 0, 2, 6, 3, 4], [2, 1, 0, 3, 4, 5], [1, 0, 2, 3, 4, 5], [1, 5, 0, 6, 2, 3], [0, 2, 1, 4, 5, 3], [4, 0, 1, 2, 3, 5]] : List (List ℕ)).getD (S m L) []).getD j 0 else L - (([[1, 0, 2, 6, 3, 4], [2, 1, 0, 3, 4, 5], [1, 0, 2, 3, 4, 5], [1, 5, 0, 6, 2, 3], [0, 2, 1, 4, 5, 3], [4, 0, 1, 2, 3, 5]] : List (List ℕ)).getD (S m L) []).getD j 0) else if L ≤ j + 6 then (([[7, 5, 1, 4, 3, 2], [4, 3, 6, 5, 1, 2], [4, 6, 5, 3, 1, 2], [8, 7, 3, 4, 1, 2], [1, 5, 6, 2, 4, 3], [4, 3, 6, 5, 1, 2]] : List (List ℕ)).getD (S m L) []).getD (j + 6 - L) 0 else L + ([1, 0, 0, 2, 0, 0] : List ℕ).getD (S m L) 0 - j := ⟨_, fun _ _ _ => rfl⟩
    have hm17 : 17 ≤ m := hM
    have hlen : ((List.range (m - 14)).map (fun k => m - k)).length = m - 14 := by simp
    have hnd : ((List.range (m - 14)).map (fun k => m - k)).Nodup := by
      apply List.Nodup.map_on _ List.nodup_range
      intro x hx y hy hxy
      rw [List.mem_range] at hx hy
      omega
    have hrc : ∀ d, ((List.range (m - 14)).map (fun k => m - k)).count d = if 15 ≤ d ∧ d ≤ m then 1 else 0 := by
      intro d
      rw [hnd.count]
      by_cases h : 15 ≤ d ∧ d ≤ m
      · rw [if_pos h, if_pos]
        exact List.mem_map.mpr ⟨m - d, List.mem_range.mpr (by omega), by omega⟩
      · rw [if_neg h, if_neg]
        intro hd
        obtain ⟨k, hk, hkd⟩ := List.mem_map.mp hd
        rw [List.mem_range] at hk
        omega
    have hTLc : ∀ d, ([14, 13, 12, 11, 10, 9, 8, 7, 6, 6, 1] : List ℕ).count d =
        if d = 6 then 2 else if (7 ≤ d ∧ d ≤ 14) ∨ d = 1 then 1 else 0 := by
      intro d
      simp only [List.count_cons, List.count_nil, beq_iff_eq]
      split_ifs <;> omega
    have hBlen : (((List.range (m - 14)).map (fun k => m - k)) ++ ([14, 13, 12, 11, 10, 9, 8, 7, 6, 6, 1] : List ℕ)).length = m - 14 + 11 := by simp
    have hBget : ∀ k, (((List.range (m - 14)).map (fun k => m - k)) ++ ([14, 13, 12, 11, 10, 9, 8, 7, 6, 6, 1] : List ℕ)).getD k 0 = if k < m - 14 then m - k else ([14, 13, 12, 11, 10, 9, 8, 7, 6, 6, 1] : List ℕ).getD (k - (m - 14)) 0 := by
      intro k
      by_cases hk : k < m - 14
      · rw [List.getD_append _ _ _ _ (by rw [hlen]; exact hk), if_pos hk,
          List.getD_eq_getElem _ _ (by rw [hlen]; exact hk)]
        simp
      · rw [List.getD_append_right _ _ _ _ (by rw [hlen]; omega), hlen, if_neg hk]
    refine finish_fun lam (m + 1) (((List.range (m - 14)).map (fun k => m - k)) ++ ([14, 13, 12, 11, 10, 9, 8, 7, 6, 6, 1] : List ℕ))
      (fun k j => if k < m - 14 then E m (m - k) j else (([[14, 12, 13, 9, 10, 11, 8, 7, 5, 2, 6, 1, 4, 3], [12, 13, 10, 11, 8, 9, 7, 1, 4, 6, 5, 3, 2], [7, 11, 12, 10, 9, 8, 5, 3, 6, 1, 4, 2], [9, 10, 11, 8, 5, 7, 4, 6, 1, 3, 2], [10, 8, 9, 1, 7, 4, 6, 2, 3, 5], [8, 9, 1, 7, 6, 5, 3, 4, 2], [6, 7, 8, 4, 3, 1, 2, 5], [4, 6, 7, 5, 2, 3, 1], [5, 4, 6, 3, 1, 2], [3, 1, 5, 2, 4, 6], [1]] : List (List ℕ)).getD (k - (m - 14)) []).getD j 0)
      (fun d hd => hrest d (by omega)) ?_ ?_ ?_ ?_ ?_ ?_
    · intro d hd
      rw [hcnt d hd, List.count_append, hrc, hTLc]
      split_ifs <;> omega
    · intro d hd
      rcases List.mem_append.mp hd with h | h
      · obtain ⟨k, _, rfl⟩ := List.mem_map.mp h
        omega
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at h
        omega
    · rw [List.pairwise_append]
      refine ⟨List.pairwise_map.mpr (List.pairwise_lt_range.imp (fun h => by omega)), by decide, ?_⟩
      intro a ha' b hb
      obtain ⟨k, hk, rfl⟩ := List.mem_map.mp ha'
      rw [List.mem_range] at hk
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
      omega
    · intro k hk j hj
      rw [hBlen] at hk
      rw [hBget] at hj ⊢
      try dsimp only
      by_cases hk14 : k < m - 14
      · simp only [if_pos hk14] at hj ⊢
        exact c6P1 ([[0, 0, 0, 1, 0, 0], [0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0], [0, 1, 0, 1, 0, 0], [0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0]] : List (List ℕ)) ([[1, 0, 2, 6, 3, 4], [2, 1, 0, 3, 4, 5], [1, 0, 2, 3, 4, 5], [1, 5, 0, 6, 2, 3], [0, 2, 1, 4, 5, 3], [4, 0, 1, 2, 3, 5]] : List (List ℕ)) ([[7, 5, 1, 4, 3, 2], [4, 3, 6, 5, 1, 2], [4, 6, 5, 3, 1, 2], [8, 7, 3, 4, 1, 2], [1, 5, 6, 2, 4, 3], [4, 3, 6, 5, 1, 2]] : List (List ℕ)) ([1, 0, 0, 2, 0, 0] : List ℕ) S hS E hE c6lo1_fH c6lo1_fC c6lo1_fT c6lo1_fHi c6lo1_fTi c6lo1_fHT c6lo1_fP3a c6lo1_fP3b c6lo1_fP3c c6lo1_fP3d m (m - k) j hm17 (by omega) (by omega) hj
      · simp only [if_neg hk14] at hj ⊢
        have := c6lo1_T1 (k - (m - 14)) (by omega) j hj
        omega
    · intro k hk j hj j' hj' h
      rw [hBlen] at hk
      rw [hBget] at hj hj'
      try dsimp only at h
      by_cases hk14 : k < m - 14
      · simp only [if_pos hk14] at hj hj' h
        exact c6P2 ([[0, 0, 0, 1, 0, 0], [0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0], [0, 1, 0, 1, 0, 0], [0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0]] : List (List ℕ)) ([[1, 0, 2, 6, 3, 4], [2, 1, 0, 3, 4, 5], [1, 0, 2, 3, 4, 5], [1, 5, 0, 6, 2, 3], [0, 2, 1, 4, 5, 3], [4, 0, 1, 2, 3, 5]] : List (List ℕ)) ([[7, 5, 1, 4, 3, 2], [4, 3, 6, 5, 1, 2], [4, 6, 5, 3, 1, 2], [8, 7, 3, 4, 1, 2], [1, 5, 6, 2, 4, 3], [4, 3, 6, 5, 1, 2]] : List (List ℕ)) ([1, 0, 0, 2, 0, 0] : List ℕ) S hS E hE c6lo1_fH c6lo1_fC c6lo1_fT c6lo1_fHi c6lo1_fTi c6lo1_fHT c6lo1_fP3a c6lo1_fP3b c6lo1_fP3c c6lo1_fP3d m (m - k) j j' hm17 (by omega) (by omega) hj hj' h
      · simp only [if_neg hk14] at hj hj' h
        exact c6lo1_T2 (k - (m - 14)) (by omega) j hj j' hj' h
    · intro k hk k' hk' j hj hj'
      rw [hBlen] at hk
      rw [hBget] at hj hj'
      try dsimp only
      by_cases hk14 : k < m - 14
      · have hk14' : k' < m - 14 := by omega
        simp only [if_pos hk14, if_pos hk14'] at hj hj' ⊢
        exact (c6P3 ([[0, 0, 0, 1, 0, 0], [0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0], [0, 1, 0, 1, 0, 0], [0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0]] : List (List ℕ)) ([[1, 0, 2, 6, 3, 4], [2, 1, 0, 3, 4, 5], [1, 0, 2, 3, 4, 5], [1, 5, 0, 6, 2, 3], [0, 2, 1, 4, 5, 3], [4, 0, 1, 2, 3, 5]] : List (List ℕ)) ([[7, 5, 1, 4, 3, 2], [4, 3, 6, 5, 1, 2], [4, 6, 5, 3, 1, 2], [8, 7, 3, 4, 1, 2], [1, 5, 6, 2, 4, 3], [4, 3, 6, 5, 1, 2]] : List (List ℕ)) ([1, 0, 0, 2, 0, 0] : List ℕ) S hS E hE c6lo1_fH c6lo1_fC c6lo1_fT c6lo1_fHi c6lo1_fTi c6lo1_fHT c6lo1_fP3a c6lo1_fP3b c6lo1_fP3c c6lo1_fP3d m (m - k') (m - k) j hm17 (by omega) (by omega) (by omega) hj).symm
      · simp only [if_neg hk14] at hj ⊢
        by_cases hk14' : k' < m - 14
        · simp only [if_pos hk14'] at hj' ⊢
          rw [hE]
          obtain ⟨hs, hsh⟩ := c6S S hS m (m - k')
          have t1 := c6lo1_T1 (k - (m - 14)) (by omega) j hj
          have tl := c6lo1_TLb (k - (m - 14)) (by omega)
          by_cases hj6 : j < 6 ∧ (([[0, 0, 0, 1, 0, 0], [0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0], [0, 1, 0, 1, 0, 0], [0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0]] : List (List ℕ)).getD (S m (m - k')) []).getD j 0 = 1
          · rw [if_pos hj6.1, if_pos hj6.2]
            exact (c6lo1_HB _ hs j hj6.1 hj6.2 (k - (m - 14)) (by omega) hj).symm
          · have hk0 : j < 6 → (([[0, 0, 0, 1, 0, 0], [0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0], [0, 1, 0, 1, 0, 0], [0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0]] : List (List ℕ)).getD (S m (m - k')) []).getD j 0 = 0 := fun h => by
              rcases c6lo1_fH _ hs j h with h' | h'
              · exact h'.1
              · exact absurd ⟨h, h'.1⟩ hj6
            by_cases hL19 : m - k' ≤ 19
            · exact (c6lo1_F4 _ hs (m - k') (by omega) (by omega) (by omega) (by omega)
                (k - (m - 14)) (by omega) j hj hk0).symm
            · have a : j < 6 → _ := fun h => c6lo1_fH _ hs j h
              have c := c6lo1_fC _ hs
              split_ifs <;> omega
        · simp only [if_neg hk14'] at hj' ⊢
          exact c6lo1_T3 (k - (m - 14)) (by omega) (k' - (m - 14)) (by omega) j hj hj'
  have hm6 : 6 ≤ m := by omega
  have hmh : m ≤ 16 := by omega
  interval_cases m
  · refine finish lam 7 [6, 6, 1] [[2, 6, 5, 4, 3, 1], [6, 5, 4, 3, 1, 2], [1]]
      (fun d hd => hrest d (by omega)) ?_ (by decide) (by decide) (by decide) (by decide) (by decide)
    intro d hd
    rw [hcnt d hd]
    interval_cases d <;> decide
  · omega
  · omega
  · omega
  · omega
  · refine finish lam 12 [11, 10, 9, 8, 7, 6, 6, 1] [[11, 10, 1, 9, 8, 7, 6, 5, 4, 3, 2], [10, 9, 8, 7, 5, 6, 4, 3, 2, 1], [9, 8, 7, 4, 6, 5, 3, 2, 1], [8, 7, 5, 6, 3, 4, 2, 1], [7, 5, 6, 2, 4, 3, 1], [6, 4, 3, 5, 1, 2], [5, 6, 4, 3, 2, 1], [1]]
      (fun d hd => hrest d (by omega)) ?_ (by decide) (by decide) (by decide) (by decide) (by decide)
    intro d hd
    rw [hcnt d hd]
    interval_cases d <;> decide
  · refine finish lam 13 [12, 11, 10, 9, 8, 7, 6, 6, 1] [[12, 9, 11, 10, 7, 8, 5, 6, 4, 1, 3, 2], [9, 11, 10, 1, 8, 6, 7, 4, 5, 3, 2], [10, 8, 7, 5, 9, 1, 6, 3, 2, 4], [8, 4, 9, 7, 6, 5, 3, 2, 1], [7, 1, 8, 6, 3, 2, 4, 5], [6, 3, 4, 2, 5, 7, 1], [2, 5, 6, 4, 1, 3], [5, 6, 1, 3, 2, 4], [1]]
      (fun d hd => hrest d (by omega)) ?_ (by decide) (by decide) (by decide) (by decide) (by decide)
    intro d hd
    rw [hcnt d hd]
    interval_cases d <;> decide
  · refine finish lam 14 [13, 12, 11, 10, 9, 8, 7, 6, 6, 1] [[12, 13, 10, 11, 9, 2, 8, 7, 6, 5, 4, 3, 1], [6, 11, 12, 8, 10, 9, 7, 2, 5, 4, 3, 1], [10, 7, 11, 9, 8, 6, 5, 3, 4, 1, 2], [7, 6, 9, 10, 1, 8, 4, 5, 3, 2], [9, 8, 3, 7, 5, 4, 2, 6, 1], [8, 5, 4, 2, 3, 7, 6, 1], [2, 4, 7, 5, 6, 3, 1], [3, 1, 2, 6, 4, 5], [5, 3, 6, 4, 2, 1], [1]]
      (fun d hd => hrest d (by omega)) ?_ (by decide) (by decide) (by decide) (by decide) (by decide)
    intro d hd
    rw [hcnt d hd]
    interval_cases d <;> decide
  · refine finish lam 15 [14, 13, 12, 11, 10, 9, 8, 7, 6, 6, 1] [[10, 14, 13, 12, 11, 9, 6, 8, 7, 2, 5, 4, 3, 1], [13, 11, 12, 6, 10, 8, 9, 7, 5, 4, 2, 3, 1], [12, 9, 11, 7, 8, 10, 5, 3, 4, 6, 1, 2], [11, 4, 9, 10, 2, 7, 8, 6, 1, 5, 3], [8, 10, 1, 4, 9, 5, 7, 2, 6, 3], [7, 8, 6, 9, 5, 1, 2, 4, 3], [5, 6, 8, 2, 7, 4, 3, 1], [3, 5, 7, 1, 6, 2, 4], [4, 2, 5, 3, 1, 6], [6, 1, 2, 5, 4, 3], [1]]
      (fun d hd => hrest d (by omega)) ?_ (by decide) (by decide) (by decide) (by decide) (by decide)
    intro d hd
    rw [hcnt d hd]
    interval_cases d <;> decide
  · refine finish lam 16 [15, 14, 13, 12, 11, 10, 9, 8, 7, 6, 6, 1] [[15, 9, 14, 13, 12, 11, 10, 7, 8, 6, 5, 3, 4, 2, 1], [14, 5, 13, 12, 11, 10, 9, 8, 6, 7, 4, 2, 3, 1], [4, 13, 12, 11, 10, 8, 7, 9, 3, 2, 6, 5, 1], [7, 12, 11, 10, 8, 9, 6, 2, 1, 5, 3, 4], [5, 11, 10, 2, 9, 6, 8, 4, 7, 3, 1], [10, 3, 9, 8, 1, 7, 2, 6, 5, 4], [9, 4, 8, 7, 6, 3, 1, 5, 2], [8, 6, 2, 3, 7, 5, 4, 1], [3, 7, 6, 1, 4, 2, 5], [2, 1, 5, 6, 3, 4], [6, 2, 3, 4, 5, 1], [1]]
      (fun d hd => hrest d (by omega)) ?_ (by decide) (by decide) (by decide) (by decide) (by decide)
    intro d hd
    rw [hcnt d hd]
    interval_cases d <;> decide
  · refine finish lam 17 [16, 15, 14, 13, 12, 11, 10, 9, 8, 7, 6, 6, 1] [[2, 16, 15, 14, 13, 12, 11, 10, 9, 8, 7, 6, 5, 4, 3, 1], [3, 15, 14, 13, 12, 11, 10, 9, 8, 7, 6, 5, 4, 1, 2], [4, 14, 13, 12, 11, 10, 9, 8, 7, 6, 5, 2, 1, 3], [13, 2, 12, 11, 10, 9, 8, 7, 6, 5, 4, 1, 3], [12, 3, 11, 10, 9, 8, 7, 6, 5, 1, 2, 4], [11, 4, 10, 9, 8, 7, 6, 5, 1, 2, 3], [10, 9, 4, 8, 7, 6, 5, 1, 2, 3], [9, 8, 5, 7, 6, 3, 1, 2, 4], [8, 7, 6, 2, 1, 5, 3, 4], [7, 6, 3, 4, 5, 1, 2], [6, 5, 1, 3, 4, 2], [5, 1, 2, 6, 3, 4], [1]]
      (fun d hd => hrest d (by omega)) ?_ (by decide) (by decide) (by decide) (by decide) (by decide)
    intro d hd
    rw [hcnt d hd]
    interval_cases d <;> decide

set_option maxHeartbeats 4000000 in
/-- The case `a = 6` with parts below `6` equal to `{1, 2}`. -/
theorem case6_lo12 (n : ℕ) (lam : Nat.Partition n)
    (ha : lam.parts.count 6 = 2)
    (hrest : ∀ b ≠ 6, lam.parts.count b ≤ 1)
    (hnf : ∀ v, 1 ≤ v → v < 6 → v ∈ lam.parts ∨ v + 6 ∈ lam.parts)
    (m1 : 1 ∈ lam.parts) (m2 : 2 ∈ lam.parts) (n3 : 3 ∉ lam.parts) (n4 : 4 ∉ lam.parts) (n5 : 5 ∉ lam.parts)
    (hw : IsWide lam.parts) : IsLatin lam.parts := by
  classical
  have f3 : 9 ∈ lam.parts := by
    rcases hnf 3 (by norm_num) (by norm_num) with h | h
    · exact absurd h n3
    · simpa using h
  have f4 : 10 ∈ lam.parts := by
    rcases hnf 4 (by norm_num) (by norm_num) with h | h
    · exact absurd h n4
    · simpa using h
  have f5 : 11 ∈ lam.parts := by
    rcases hnf 5 (by norm_num) (by norm_num) with h | h
    · exact absurd h n5
    · simpa using h
  have hex : ∃ g, 7 ≤ g ∧ g ∉ lam.parts :=
    ⟨n + 7, by omega, fun h => by have := Nat.Partition.le_of_mem_parts h; omega⟩
  have hg7 : 7 ≤ Nat.find hex := (Nat.find_spec hex).1
  have hgn : Nat.find hex ∉ lam.parts := (Nat.find_spec hex).2
  have hmem : ∀ d, 7 ≤ d → d < Nat.find hex → d ∈ lam.parts :=
    fun d h7 hd => by_contra fun hc => Nat.find_min hex hd ⟨h7, hc⟩
  obtain ⟨m, hgm⟩ : ∃ m, Nat.find hex = m + 1 := ⟨Nat.find hex - 1, by omega⟩
  rw [hgm] at hg7 hgn hmem
  have e3 : m + 1 ≠ 9 := fun h => hgn (by rw [h]; exact f3)
  have e4 : m + 1 ≠ 10 := fun h => hgn (by rw [h]; exact f4)
  have e5 : m + 1 ≠ 11 := fun h => hgn (by rw [h]; exact f5)
  have hcnt : ∀ d, d ≤ m + 1 → lam.parts.count d =
      if d = 6 then 2 else if d = 1 ∨ d = 2 ∨ (7 ≤ d ∧ d ≤ m) then 1 else 0 := by
    intro d hd
    by_cases d6 : d = 6
    · rw [if_pos d6, d6, ha]
    rw [if_neg d6]
    by_cases hc : d = 1 ∨ d = 2 ∨ (7 ≤ d ∧ d ≤ m)
    · rw [if_pos hc]
      rcases hc with h|h|h
      · rw [h]; exact le_antisymm (hrest 1 (by omega)) (one_le_count m1)
      · rw [h]; exact le_antisymm (hrest 2 (by omega)) (one_le_count m2)
      · exact le_antisymm (hrest d (by omega)) (one_le_count (hmem d h.1 (by omega)))
    rw [if_neg hc]
    apply Multiset.count_eq_zero.mpr
    intro hd'
    have := lam.parts_pos hd'
    rcases (show d = 3 ∨ d = 4 ∨ d = 5 ∨ d = m + 1 by omega) with h|h|h|h
    · exact n3 (h ▸ hd')
    · exact n4 (h ▸ hd')
    · exact n5 (h ▸ hd')
    · exact hgn (h ▸ hd')
  by_cases hM : 17 ≤ m
  · obtain ⟨S, hS⟩ : ∃ S : ℕ → ℕ → ℕ, ∀ m L, S m L =
        if m % 2 = 0 ∧ L = m then 0 else if m % 2 = 0 ∧ L + 1 = m then 1 else if m % 2 = 1 ∧ L = m then 2 else if m % 2 = 1 ∧ L + 1 = m then 3 else if L % 2 = 0 then 4 else 5 := ⟨_, fun _ _ => rfl⟩
    obtain ⟨E, hE⟩ : ∃ E : ℕ → ℕ → ℕ → ℕ, ∀ m L j, E m L j =
        if j < 6 then (if (([[0, 0, 0, 0, 0, 1], [0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 1, 1], [0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0]] : List (List ℕ)).getD (S m L) []).getD j 0 = 1 then (([[1, 0, 3, 2, 4, 4], [4, 1, 0, 2, 5, 3], [0, 1, 2, 3, 5, 4], [0, 2, 3, 1, 1, 4], [0, 4, 5, 2, 1, 3], [4, 0, 1, 2, 5, 3]] : List (List ℕ)).getD (S m L) []).getD j 0 else L - (([[1, 0, 3, 2, 4, 4], [4, 1, 0, 2, 5, 3], [0, 1, 2, 3, 5, 4], [0, 2, 3, 1, 1, 4], [0, 4, 5, 2, 1, 3], [4, 0, 1, 2, 5, 3]] : List (List ℕ)).getD (S m L) []).getD j 0) else if L ≤ j + 6 then (([[7, 6, 5, 3, 2, 1], [2, 6, 5, 4, 1, 3], [6, 5, 2, 4, 3, 1], [8, 7, 6, 5, 3, 2], [3, 6, 5, 1, 2, 4], [2, 6, 5, 4, 3, 1]] : List (List ℕ)).getD (S m L) []).getD (j + 6 - L) 0 else L + ([1, 0, 0, 2, 0, 0] : List ℕ).getD (S m L) 0 - j := ⟨_, fun _ _ _ => rfl⟩
    have hm17 : 17 ≤ m := hM
    have hlen : ((List.range (m - 14)).map (fun k => m - k)).length = m - 14 := by simp
    have hnd : ((List.range (m - 14)).map (fun k => m - k)).Nodup := by
      apply List.Nodup.map_on _ List.nodup_range
      intro x hx y hy hxy
      rw [List.mem_range] at hx hy
      omega
    have hrc : ∀ d, ((List.range (m - 14)).map (fun k => m - k)).count d = if 15 ≤ d ∧ d ≤ m then 1 else 0 := by
      intro d
      rw [hnd.count]
      by_cases h : 15 ≤ d ∧ d ≤ m
      · rw [if_pos h, if_pos]
        exact List.mem_map.mpr ⟨m - d, List.mem_range.mpr (by omega), by omega⟩
      · rw [if_neg h, if_neg]
        intro hd
        obtain ⟨k, hk, hkd⟩ := List.mem_map.mp hd
        rw [List.mem_range] at hk
        omega
    have hTLc : ∀ d, ([14, 13, 12, 11, 10, 9, 8, 7, 6, 6, 2, 1] : List ℕ).count d =
        if d = 6 then 2 else if (7 ≤ d ∧ d ≤ 14) ∨ d = 1 ∨ d = 2 then 1 else 0 := by
      intro d
      simp only [List.count_cons, List.count_nil, beq_iff_eq]
      split_ifs <;> omega
    have hBlen : (((List.range (m - 14)).map (fun k => m - k)) ++ ([14, 13, 12, 11, 10, 9, 8, 7, 6, 6, 2, 1] : List ℕ)).length = m - 14 + 12 := by simp
    have hBget : ∀ k, (((List.range (m - 14)).map (fun k => m - k)) ++ ([14, 13, 12, 11, 10, 9, 8, 7, 6, 6, 2, 1] : List ℕ)).getD k 0 = if k < m - 14 then m - k else ([14, 13, 12, 11, 10, 9, 8, 7, 6, 6, 2, 1] : List ℕ).getD (k - (m - 14)) 0 := by
      intro k
      by_cases hk : k < m - 14
      · rw [List.getD_append _ _ _ _ (by rw [hlen]; exact hk), if_pos hk,
          List.getD_eq_getElem _ _ (by rw [hlen]; exact hk)]
        simp
      · rw [List.getD_append_right _ _ _ _ (by rw [hlen]; omega), hlen, if_neg hk]
    refine finish_fun lam (m + 1) (((List.range (m - 14)).map (fun k => m - k)) ++ ([14, 13, 12, 11, 10, 9, 8, 7, 6, 6, 2, 1] : List ℕ))
      (fun k j => if k < m - 14 then E m (m - k) j else (([[14, 9, 10, 12, 13, 11, 8, 7, 6, 3, 5, 1, 2, 4], [12, 13, 9, 10, 11, 8, 7, 5, 3, 6, 2, 4, 1], [10, 11, 12, 8, 9, 7, 6, 2, 5, 1, 4, 3], [7, 10, 8, 11, 3, 9, 5, 6, 2, 4, 1], [8, 6, 1, 9, 7, 10, 2, 3, 4, 5], [9, 5, 6, 7, 8, 2, 3, 4, 1], [6, 8, 7, 3, 2, 5, 4, 1], [5, 7, 4, 2, 6, 3, 1], [4, 3, 2, 6, 5, 1], [3, 2, 5, 1, 4, 6], [2, 1], [1]] : List (List ℕ)).getD (k - (m - 14)) []).getD j 0)
      (fun d hd => hrest d (by omega)) ?_ ?_ ?_ ?_ ?_ ?_
    · intro d hd
      rw [hcnt d hd, List.count_append, hrc, hTLc]
      split_ifs <;> omega
    · intro d hd
      rcases List.mem_append.mp hd with h | h
      · obtain ⟨k, _, rfl⟩ := List.mem_map.mp h
        omega
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at h
        omega
    · rw [List.pairwise_append]
      refine ⟨List.pairwise_map.mpr (List.pairwise_lt_range.imp (fun h => by omega)), by decide, ?_⟩
      intro a ha' b hb
      obtain ⟨k, hk, rfl⟩ := List.mem_map.mp ha'
      rw [List.mem_range] at hk
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
      omega
    · intro k hk j hj
      rw [hBlen] at hk
      rw [hBget] at hj ⊢
      try dsimp only
      by_cases hk14 : k < m - 14
      · simp only [if_pos hk14] at hj ⊢
        exact c6P1 ([[0, 0, 0, 0, 0, 1], [0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 1, 1], [0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0]] : List (List ℕ)) ([[1, 0, 3, 2, 4, 4], [4, 1, 0, 2, 5, 3], [0, 1, 2, 3, 5, 4], [0, 2, 3, 1, 1, 4], [0, 4, 5, 2, 1, 3], [4, 0, 1, 2, 5, 3]] : List (List ℕ)) ([[7, 6, 5, 3, 2, 1], [2, 6, 5, 4, 1, 3], [6, 5, 2, 4, 3, 1], [8, 7, 6, 5, 3, 2], [3, 6, 5, 1, 2, 4], [2, 6, 5, 4, 3, 1]] : List (List ℕ)) ([1, 0, 0, 2, 0, 0] : List ℕ) S hS E hE c6lo12_fH c6lo12_fC c6lo12_fT c6lo12_fHi c6lo12_fTi c6lo12_fHT c6lo12_fP3a c6lo12_fP3b c6lo12_fP3c c6lo12_fP3d m (m - k) j hm17 (by omega) (by omega) hj
      · simp only [if_neg hk14] at hj ⊢
        have := c6lo12_T1 (k - (m - 14)) (by omega) j hj
        omega
    · intro k hk j hj j' hj' h
      rw [hBlen] at hk
      rw [hBget] at hj hj'
      try dsimp only at h
      by_cases hk14 : k < m - 14
      · simp only [if_pos hk14] at hj hj' h
        exact c6P2 ([[0, 0, 0, 0, 0, 1], [0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 1, 1], [0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0]] : List (List ℕ)) ([[1, 0, 3, 2, 4, 4], [4, 1, 0, 2, 5, 3], [0, 1, 2, 3, 5, 4], [0, 2, 3, 1, 1, 4], [0, 4, 5, 2, 1, 3], [4, 0, 1, 2, 5, 3]] : List (List ℕ)) ([[7, 6, 5, 3, 2, 1], [2, 6, 5, 4, 1, 3], [6, 5, 2, 4, 3, 1], [8, 7, 6, 5, 3, 2], [3, 6, 5, 1, 2, 4], [2, 6, 5, 4, 3, 1]] : List (List ℕ)) ([1, 0, 0, 2, 0, 0] : List ℕ) S hS E hE c6lo12_fH c6lo12_fC c6lo12_fT c6lo12_fHi c6lo12_fTi c6lo12_fHT c6lo12_fP3a c6lo12_fP3b c6lo12_fP3c c6lo12_fP3d m (m - k) j j' hm17 (by omega) (by omega) hj hj' h
      · simp only [if_neg hk14] at hj hj' h
        exact c6lo12_T2 (k - (m - 14)) (by omega) j hj j' hj' h
    · intro k hk k' hk' j hj hj'
      rw [hBlen] at hk
      rw [hBget] at hj hj'
      try dsimp only
      by_cases hk14 : k < m - 14
      · have hk14' : k' < m - 14 := by omega
        simp only [if_pos hk14, if_pos hk14'] at hj hj' ⊢
        exact (c6P3 ([[0, 0, 0, 0, 0, 1], [0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 1, 1], [0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0]] : List (List ℕ)) ([[1, 0, 3, 2, 4, 4], [4, 1, 0, 2, 5, 3], [0, 1, 2, 3, 5, 4], [0, 2, 3, 1, 1, 4], [0, 4, 5, 2, 1, 3], [4, 0, 1, 2, 5, 3]] : List (List ℕ)) ([[7, 6, 5, 3, 2, 1], [2, 6, 5, 4, 1, 3], [6, 5, 2, 4, 3, 1], [8, 7, 6, 5, 3, 2], [3, 6, 5, 1, 2, 4], [2, 6, 5, 4, 3, 1]] : List (List ℕ)) ([1, 0, 0, 2, 0, 0] : List ℕ) S hS E hE c6lo12_fH c6lo12_fC c6lo12_fT c6lo12_fHi c6lo12_fTi c6lo12_fHT c6lo12_fP3a c6lo12_fP3b c6lo12_fP3c c6lo12_fP3d m (m - k') (m - k) j hm17 (by omega) (by omega) (by omega) hj).symm
      · simp only [if_neg hk14] at hj ⊢
        by_cases hk14' : k' < m - 14
        · simp only [if_pos hk14'] at hj' ⊢
          rw [hE]
          obtain ⟨hs, hsh⟩ := c6S S hS m (m - k')
          have t1 := c6lo12_T1 (k - (m - 14)) (by omega) j hj
          have tl := c6lo12_TLb (k - (m - 14)) (by omega)
          by_cases hj6 : j < 6 ∧ (([[0, 0, 0, 0, 0, 1], [0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 1, 1], [0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0]] : List (List ℕ)).getD (S m (m - k')) []).getD j 0 = 1
          · rw [if_pos hj6.1, if_pos hj6.2]
            exact (c6lo12_HB _ hs j hj6.1 hj6.2 (k - (m - 14)) (by omega) hj).symm
          · have hk0 : j < 6 → (([[0, 0, 0, 0, 0, 1], [0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 1, 1], [0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0]] : List (List ℕ)).getD (S m (m - k')) []).getD j 0 = 0 := fun h => by
              rcases c6lo12_fH _ hs j h with h' | h'
              · exact h'.1
              · exact absurd ⟨h, h'.1⟩ hj6
            by_cases hL19 : m - k' ≤ 19
            · exact (c6lo12_F4 _ hs (m - k') (by omega) (by omega) (by omega) (by omega)
                (k - (m - 14)) (by omega) j hj hk0).symm
            · have a : j < 6 → _ := fun h => c6lo12_fH _ hs j h
              have c := c6lo12_fC _ hs
              split_ifs <;> omega
        · simp only [if_neg hk14'] at hj' ⊢
          exact c6lo12_T3 (k - (m - 14)) (by omega) (k' - (m - 14)) (by omega) j hj hj'
  have hm6 : 6 ≤ m := by omega
  have hmh : m ≤ 16 := by omega
  interval_cases m
  · refine finish lam 7 [6, 6, 2, 1] [[6, 5, 4, 3, 2, 1], [5, 6, 3, 4, 1, 2], [2, 1], [1]]
      (fun d hd => hrest d (by omega)) ?_ (by decide) (by decide) (by decide) (by decide) (by decide)
    intro d hd
    rw [hcnt d hd]
    interval_cases d <;> decide
  · refine finish lam 8 [7, 6, 6, 2, 1] [[7, 6, 5, 4, 3, 2, 1], [6, 5, 4, 3, 2, 1], [5, 4, 6, 2, 1, 3], [2, 1], [1]]
      (fun d hd => hrest d (by omega)) ?_ (by decide) (by decide) (by decide) (by decide) (by decide)
    intro d hd
    rw [hcnt d hd]
    interval_cases d <;> decide
  · omega
  · omega
  · omega
  · refine finish lam 12 [11, 10, 9, 8, 7, 6, 6, 2, 1] [[11, 10, 2, 9, 8, 7, 6, 5, 4, 3, 1], [10, 9, 8, 7, 5, 6, 4, 3, 2, 1], [9, 8, 7, 4, 6, 5, 3, 2, 1], [8, 7, 5, 6, 3, 4, 2, 1], [7, 5, 6, 2, 4, 3, 1], [6, 4, 3, 5, 1, 2], [5, 6, 4, 3, 2, 1], [2, 1], [1]]
      (fun d hd => hrest d (by omega)) ?_ (by decide) (by decide) (by decide) (by decide) (by decide)
    intro d hd
    rw [hcnt d hd]
    interval_cases d <;> decide
  · refine finish lam 13 [12, 11, 10, 9, 8, 7, 6, 6, 2, 1] [[11, 12, 10, 9, 6, 8, 7, 4, 5, 3, 2, 1], [8, 9, 11, 10, 5, 7, 4, 6, 2, 1, 3], [9, 10, 7, 6, 8, 4, 5, 3, 1, 2], [7, 6, 8, 1, 9, 5, 3, 2, 4], [3, 4, 6, 8, 7, 2, 1, 5], [4, 7, 5, 2, 3, 1, 6], [5, 2, 1, 3, 4, 6], [6, 5, 2, 4, 1, 3], [2, 1], [1]]
      (fun d hd => hrest d (by omega)) ?_ (by decide) (by decide) (by decide) (by decide) (by decide)
    intro d hd
    rw [hcnt d hd]
    interval_cases d <;> decide
  · refine finish lam 14 [13, 12, 11, 10, 9, 8, 7, 6, 6, 2, 1] [[12, 13, 7, 11, 10, 9, 8, 5, 6, 1, 4, 3, 2], [11, 2, 12, 10, 9, 8, 6, 7, 5, 4, 3, 1], [10, 6, 11, 9, 8, 7, 5, 4, 3, 2, 1], [8, 9, 10, 7, 1, 5, 4, 6, 2, 3], [9, 4, 8, 3, 5, 6, 7, 2, 1], [7, 8, 5, 6, 3, 4, 2, 1], [5, 7, 6, 2, 4, 3, 1], [4, 5, 3, 1, 6, 2], [6, 3, 4, 5, 2, 1], [2, 1], [1]]
      (fun d hd => hrest d (by omega)) ?_ (by decide) (by decide) (by decide) (by decide) (by decide)
    intro d hd
    rw [hcnt d hd]
    interval_cases d <;> decide
  · refine finish lam 15 [14, 13, 12, 11, 10, 9, 8, 7, 6, 6, 2, 1] [[3, 14, 13, 12, 11, 10, 9, 8, 7, 6, 5, 4, 2, 1], [13, 12, 11, 6, 10, 9, 8, 7, 5, 4, 2, 3, 1], [12, 11, 5, 10, 9, 8, 7, 4, 6, 2, 3, 1], [11, 10, 9, 2, 8, 7, 5, 6, 3, 1, 4], [10, 9, 6, 8, 7, 4, 1, 5, 2, 3], [9, 8, 3, 7, 5, 6, 4, 2, 1], [8, 6, 7, 4, 3, 5, 2, 1], [5, 7, 4, 1, 2, 3, 6], [4, 5, 2, 3, 6, 1], [6, 3, 1, 5, 4, 2], [2, 1], [1]]
      (fun d hd => hrest d (by omega)) ?_ (by decide) (by decide) (by decide) (by decide) (by decide)
    intro d hd
    rw [hcnt d hd]
    interval_cases d <;> decide
  · refine finish lam 16 [15, 14, 13, 12, 11, 10, 9, 8, 7, 6, 6, 2, 1] [[13, 15, 14, 3, 12, 11, 10, 9, 8, 7, 6, 5, 4, 2, 1], [14, 12, 4, 13, 11, 10, 9, 8, 7, 6, 5, 2, 3, 1], [12, 11, 13, 9, 10, 8, 5, 7, 6, 1, 3, 4, 2], [11, 3, 10, 12, 7, 9, 8, 6, 5, 4, 2, 1], [6, 9, 11, 10, 8, 7, 4, 5, 3, 2, 1], [8, 10, 9, 2, 5, 6, 7, 4, 1, 3], [9, 4, 7, 8, 6, 5, 3, 1, 2], [7, 8, 5, 6, 3, 4, 1, 2], [5, 7, 2, 1, 4, 3, 6], [4, 6, 3, 5, 1, 2], [3, 5, 6, 4, 2, 1], [2, 1], [1]]
      (fun d hd => hrest d (by omega)) ?_ (by decide) (by decide) (by decide) (by decide) (by decide)
    intro d hd
    rw [hcnt d hd]
    interval_cases d <;> decide
  · refine finish lam 17 [16, 15, 14, 13, 12, 11, 10, 9, 8, 7, 6, 6, 2, 1] [[3, 16, 15, 14, 13, 12, 11, 10, 9, 8, 7, 6, 5, 4, 1, 2], [4, 15, 14, 13, 12, 11, 10, 9, 8, 7, 6, 5, 3, 1, 2], [14, 3, 13, 12, 11, 10, 9, 8, 7, 6, 5, 4, 1, 2], [13, 4, 12, 11, 10, 9, 8, 7, 6, 5, 1, 3, 2], [12, 11, 2, 10, 9, 8, 7, 6, 5, 4, 3, 1], [11, 10, 4, 9, 8, 7, 6, 5, 3, 1, 2], [10, 9, 8, 5, 7, 6, 4, 1, 2, 3], [9, 8, 7, 6, 1, 5, 2, 3, 4], [8, 7, 6, 2, 3, 1, 5, 4], [7, 2, 5, 4, 6, 3, 1], [5, 6, 1, 3, 2, 4], [6, 5, 3, 1, 4, 2], [2, 1], [1]]
      (fun d hd => hrest d (by omega)) ?_ (by decide) (by decide) (by decide) (by decide) (by decide)
    intro d hd
    rw [hcnt d hd]
    interval_cases d <;> decide

set_option maxHeartbeats 4000000 in
/-- The case `a = 6` with parts below `6` equal to `{1, 3}`. -/
theorem case6_lo13 (n : ℕ) (lam : Nat.Partition n)
    (ha : lam.parts.count 6 = 2)
    (hrest : ∀ b ≠ 6, lam.parts.count b ≤ 1)
    (hnf : ∀ v, 1 ≤ v → v < 6 → v ∈ lam.parts ∨ v + 6 ∈ lam.parts)
    (m1 : 1 ∈ lam.parts) (n2 : 2 ∉ lam.parts) (m3 : 3 ∈ lam.parts) (n4 : 4 ∉ lam.parts) (n5 : 5 ∉ lam.parts)
    (hw : IsWide lam.parts) : IsLatin lam.parts := by
  classical
  have f2 : 8 ∈ lam.parts := by
    rcases hnf 2 (by norm_num) (by norm_num) with h | h
    · exact absurd h n2
    · simpa using h
  have f4 : 10 ∈ lam.parts := by
    rcases hnf 4 (by norm_num) (by norm_num) with h | h
    · exact absurd h n4
    · simpa using h
  have f5 : 11 ∈ lam.parts := by
    rcases hnf 5 (by norm_num) (by norm_num) with h | h
    · exact absurd h n5
    · simpa using h
  have hex : ∃ g, 7 ≤ g ∧ g ∉ lam.parts :=
    ⟨n + 7, by omega, fun h => by have := Nat.Partition.le_of_mem_parts h; omega⟩
  have hg7 : 7 ≤ Nat.find hex := (Nat.find_spec hex).1
  have hgn : Nat.find hex ∉ lam.parts := (Nat.find_spec hex).2
  have hmem : ∀ d, 7 ≤ d → d < Nat.find hex → d ∈ lam.parts :=
    fun d h7 hd => by_contra fun hc => Nat.find_min hex hd ⟨h7, hc⟩
  obtain ⟨m, hgm⟩ : ∃ m, Nat.find hex = m + 1 := ⟨Nat.find hex - 1, by omega⟩
  rw [hgm] at hg7 hgn hmem
  have e2 : m + 1 ≠ 8 := fun h => hgn (by rw [h]; exact f2)
  have e4 : m + 1 ≠ 10 := fun h => hgn (by rw [h]; exact f4)
  have e5 : m + 1 ≠ 11 := fun h => hgn (by rw [h]; exact f5)
  have hcnt : ∀ d, d ≤ m + 1 → lam.parts.count d =
      if d = 6 then 2 else if d = 1 ∨ d = 3 ∨ (7 ≤ d ∧ d ≤ m) then 1 else 0 := by
    intro d hd
    by_cases d6 : d = 6
    · rw [if_pos d6, d6, ha]
    rw [if_neg d6]
    by_cases hc : d = 1 ∨ d = 3 ∨ (7 ≤ d ∧ d ≤ m)
    · rw [if_pos hc]
      rcases hc with h|h|h
      · rw [h]; exact le_antisymm (hrest 1 (by omega)) (one_le_count m1)
      · rw [h]; exact le_antisymm (hrest 3 (by omega)) (one_le_count m3)
      · exact le_antisymm (hrest d (by omega)) (one_le_count (hmem d h.1 (by omega)))
    rw [if_neg hc]
    apply Multiset.count_eq_zero.mpr
    intro hd'
    have := lam.parts_pos hd'
    rcases (show d = 2 ∨ d = 4 ∨ d = 5 ∨ d = m + 1 by omega) with h|h|h|h
    · exact n2 (h ▸ hd')
    · exact n4 (h ▸ hd')
    · exact n5 (h ▸ hd')
    · exact hgn (h ▸ hd')
  by_cases hM : 17 ≤ m
  · obtain ⟨S, hS⟩ : ∃ S : ℕ → ℕ → ℕ, ∀ m L, S m L =
        if m % 2 = 0 ∧ L = m then 0 else if m % 2 = 0 ∧ L + 1 = m then 1 else if m % 2 = 1 ∧ L = m then 2 else if m % 2 = 1 ∧ L + 1 = m then 3 else if L % 2 = 0 then 4 else 5 := ⟨_, fun _ _ => rfl⟩
    obtain ⟨E, hE⟩ : ∃ E : ℕ → ℕ → ℕ → ℕ, ∀ m L j, E m L j =
        if j < 6 then (if (([[0, 0, 0, 0, 0, 1], [0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 1, 1], [0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0]] : List (List ℕ)).getD (S m L) []).getD j 0 = 1 then (([[1, 0, 3, 2, 4, 5], [4, 1, 0, 2, 5, 3], [0, 1, 2, 3, 5, 4], [0, 2, 3, 1, 3, 5], [0, 4, 5, 2, 1, 3], [4, 0, 1, 2, 5, 3]] : List (List ℕ)).getD (S m L) []).getD j 0 else L - (([[1, 0, 3, 2, 4, 5], [4, 1, 0, 2, 5, 3], [0, 1, 2, 3, 5, 4], [0, 2, 3, 1, 3, 5], [0, 4, 5, 2, 1, 3], [4, 0, 1, 2, 5, 3]] : List (List ℕ)).getD (S m L) []).getD j 0) else if L ≤ j + 6 then (([[7, 6, 1, 4, 3, 2], [6, 4, 3, 5, 2, 1], [6, 4, 5, 3, 2, 1], [8, 7, 6, 2, 4, 1], [4, 2, 6, 5, 3, 1], [6, 1, 3, 5, 4, 2]] : List (List ℕ)).getD (S m L) []).getD (j + 6 - L) 0 else L + ([1, 0, 0, 2, 0, 0] : List ℕ).getD (S m L) 0 - j := ⟨_, fun _ _ _ => rfl⟩
    have hm17 : 17 ≤ m := hM
    have hlen : ((List.range (m - 14)).map (fun k => m - k)).length = m - 14 := by simp
    have hnd : ((List.range (m - 14)).map (fun k => m - k)).Nodup := by
      apply List.Nodup.map_on _ List.nodup_range
      intro x hx y hy hxy
      rw [List.mem_range] at hx hy
      omega
    have hrc : ∀ d, ((List.range (m - 14)).map (fun k => m - k)).count d = if 15 ≤ d ∧ d ≤ m then 1 else 0 := by
      intro d
      rw [hnd.count]
      by_cases h : 15 ≤ d ∧ d ≤ m
      · rw [if_pos h, if_pos]
        exact List.mem_map.mpr ⟨m - d, List.mem_range.mpr (by omega), by omega⟩
      · rw [if_neg h, if_neg]
        intro hd
        obtain ⟨k, hk, hkd⟩ := List.mem_map.mp hd
        rw [List.mem_range] at hk
        omega
    have hTLc : ∀ d, ([14, 13, 12, 11, 10, 9, 8, 7, 6, 6, 3, 1] : List ℕ).count d =
        if d = 6 then 2 else if (7 ≤ d ∧ d ≤ 14) ∨ d = 1 ∨ d = 3 then 1 else 0 := by
      intro d
      simp only [List.count_cons, List.count_nil, beq_iff_eq]
      split_ifs <;> omega
    have hBlen : (((List.range (m - 14)).map (fun k => m - k)) ++ ([14, 13, 12, 11, 10, 9, 8, 7, 6, 6, 3, 1] : List ℕ)).length = m - 14 + 12 := by simp
    have hBget : ∀ k, (((List.range (m - 14)).map (fun k => m - k)) ++ ([14, 13, 12, 11, 10, 9, 8, 7, 6, 6, 3, 1] : List ℕ)).getD k 0 = if k < m - 14 then m - k else ([14, 13, 12, 11, 10, 9, 8, 7, 6, 6, 3, 1] : List ℕ).getD (k - (m - 14)) 0 := by
      intro k
      by_cases hk : k < m - 14
      · rw [List.getD_append _ _ _ _ (by rw [hlen]; exact hk), if_pos hk,
          List.getD_eq_getElem _ _ (by rw [hlen]; exact hk)]
        simp
      · rw [List.getD_append_right _ _ _ _ (by rw [hlen]; omega), hlen, if_neg hk]
    refine finish_fun lam (m + 1) (((List.range (m - 14)).map (fun k => m - k)) ++ ([14, 13, 12, 11, 10, 9, 8, 7, 6, 6, 3, 1] : List ℕ))
      (fun k j => if k < m - 14 then E m (m - k) j else (([[14, 10, 12, 11, 13, 9, 8, 7, 4, 2, 6, 5, 3, 1], [12, 13, 8, 10, 9, 11, 7, 4, 6, 3, 5, 1, 2], [10, 7, 9, 12, 11, 8, 1, 6, 3, 5, 2, 4], [7, 11, 10, 9, 8, 6, 4, 2, 5, 1, 3], [9, 8, 3, 7, 2, 10, 6, 5, 1, 4], [8, 9, 4, 6, 5, 7, 3, 1, 2], [2, 6, 7, 8, 4, 1, 5, 3], [5, 1, 6, 3, 7, 4, 2], [6, 5, 2, 4, 1, 3], [4, 3, 5, 1, 6, 2], [3, 2, 1], [1]] : List (List ℕ)).getD (k - (m - 14)) []).getD j 0)
      (fun d hd => hrest d (by omega)) ?_ ?_ ?_ ?_ ?_ ?_
    · intro d hd
      rw [hcnt d hd, List.count_append, hrc, hTLc]
      split_ifs <;> omega
    · intro d hd
      rcases List.mem_append.mp hd with h | h
      · obtain ⟨k, _, rfl⟩ := List.mem_map.mp h
        omega
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at h
        omega
    · rw [List.pairwise_append]
      refine ⟨List.pairwise_map.mpr (List.pairwise_lt_range.imp (fun h => by omega)), by decide, ?_⟩
      intro a ha' b hb
      obtain ⟨k, hk, rfl⟩ := List.mem_map.mp ha'
      rw [List.mem_range] at hk
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
      omega
    · intro k hk j hj
      rw [hBlen] at hk
      rw [hBget] at hj ⊢
      try dsimp only
      by_cases hk14 : k < m - 14
      · simp only [if_pos hk14] at hj ⊢
        exact c6P1 ([[0, 0, 0, 0, 0, 1], [0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 1, 1], [0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0]] : List (List ℕ)) ([[1, 0, 3, 2, 4, 5], [4, 1, 0, 2, 5, 3], [0, 1, 2, 3, 5, 4], [0, 2, 3, 1, 3, 5], [0, 4, 5, 2, 1, 3], [4, 0, 1, 2, 5, 3]] : List (List ℕ)) ([[7, 6, 1, 4, 3, 2], [6, 4, 3, 5, 2, 1], [6, 4, 5, 3, 2, 1], [8, 7, 6, 2, 4, 1], [4, 2, 6, 5, 3, 1], [6, 1, 3, 5, 4, 2]] : List (List ℕ)) ([1, 0, 0, 2, 0, 0] : List ℕ) S hS E hE c6lo13_fH c6lo13_fC c6lo13_fT c6lo13_fHi c6lo13_fTi c6lo13_fHT c6lo13_fP3a c6lo13_fP3b c6lo13_fP3c c6lo13_fP3d m (m - k) j hm17 (by omega) (by omega) hj
      · simp only [if_neg hk14] at hj ⊢
        have := c6lo13_T1 (k - (m - 14)) (by omega) j hj
        omega
    · intro k hk j hj j' hj' h
      rw [hBlen] at hk
      rw [hBget] at hj hj'
      try dsimp only at h
      by_cases hk14 : k < m - 14
      · simp only [if_pos hk14] at hj hj' h
        exact c6P2 ([[0, 0, 0, 0, 0, 1], [0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 1, 1], [0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0]] : List (List ℕ)) ([[1, 0, 3, 2, 4, 5], [4, 1, 0, 2, 5, 3], [0, 1, 2, 3, 5, 4], [0, 2, 3, 1, 3, 5], [0, 4, 5, 2, 1, 3], [4, 0, 1, 2, 5, 3]] : List (List ℕ)) ([[7, 6, 1, 4, 3, 2], [6, 4, 3, 5, 2, 1], [6, 4, 5, 3, 2, 1], [8, 7, 6, 2, 4, 1], [4, 2, 6, 5, 3, 1], [6, 1, 3, 5, 4, 2]] : List (List ℕ)) ([1, 0, 0, 2, 0, 0] : List ℕ) S hS E hE c6lo13_fH c6lo13_fC c6lo13_fT c6lo13_fHi c6lo13_fTi c6lo13_fHT c6lo13_fP3a c6lo13_fP3b c6lo13_fP3c c6lo13_fP3d m (m - k) j j' hm17 (by omega) (by omega) hj hj' h
      · simp only [if_neg hk14] at hj hj' h
        exact c6lo13_T2 (k - (m - 14)) (by omega) j hj j' hj' h
    · intro k hk k' hk' j hj hj'
      rw [hBlen] at hk
      rw [hBget] at hj hj'
      try dsimp only
      by_cases hk14 : k < m - 14
      · have hk14' : k' < m - 14 := by omega
        simp only [if_pos hk14, if_pos hk14'] at hj hj' ⊢
        exact (c6P3 ([[0, 0, 0, 0, 0, 1], [0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 1, 1], [0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0]] : List (List ℕ)) ([[1, 0, 3, 2, 4, 5], [4, 1, 0, 2, 5, 3], [0, 1, 2, 3, 5, 4], [0, 2, 3, 1, 3, 5], [0, 4, 5, 2, 1, 3], [4, 0, 1, 2, 5, 3]] : List (List ℕ)) ([[7, 6, 1, 4, 3, 2], [6, 4, 3, 5, 2, 1], [6, 4, 5, 3, 2, 1], [8, 7, 6, 2, 4, 1], [4, 2, 6, 5, 3, 1], [6, 1, 3, 5, 4, 2]] : List (List ℕ)) ([1, 0, 0, 2, 0, 0] : List ℕ) S hS E hE c6lo13_fH c6lo13_fC c6lo13_fT c6lo13_fHi c6lo13_fTi c6lo13_fHT c6lo13_fP3a c6lo13_fP3b c6lo13_fP3c c6lo13_fP3d m (m - k') (m - k) j hm17 (by omega) (by omega) (by omega) hj).symm
      · simp only [if_neg hk14] at hj ⊢
        by_cases hk14' : k' < m - 14
        · simp only [if_pos hk14'] at hj' ⊢
          rw [hE]
          obtain ⟨hs, hsh⟩ := c6S S hS m (m - k')
          have t1 := c6lo13_T1 (k - (m - 14)) (by omega) j hj
          have tl := c6lo13_TLb (k - (m - 14)) (by omega)
          by_cases hj6 : j < 6 ∧ (([[0, 0, 0, 0, 0, 1], [0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 1, 1], [0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0]] : List (List ℕ)).getD (S m (m - k')) []).getD j 0 = 1
          · rw [if_pos hj6.1, if_pos hj6.2]
            exact (c6lo13_HB _ hs j hj6.1 hj6.2 (k - (m - 14)) (by omega) hj).symm
          · have hk0 : j < 6 → (([[0, 0, 0, 0, 0, 1], [0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 1, 1], [0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0]] : List (List ℕ)).getD (S m (m - k')) []).getD j 0 = 0 := fun h => by
              rcases c6lo13_fH _ hs j h with h' | h'
              · exact h'.1
              · exact absurd ⟨h, h'.1⟩ hj6
            by_cases hL19 : m - k' ≤ 19
            · exact (c6lo13_F4 _ hs (m - k') (by omega) (by omega) (by omega) (by omega)
                (k - (m - 14)) (by omega) j hj hk0).symm
            · have a : j < 6 → _ := fun h => c6lo13_fH _ hs j h
              have c := c6lo13_fC _ hs
              split_ifs <;> omega
        · simp only [if_neg hk14'] at hj' ⊢
          exact c6lo13_T3 (k - (m - 14)) (by omega) (k' - (m - 14)) (by omega) j hj hj'
  have hm6 : 6 ≤ m := by omega
  have hmh : m ≤ 16 := by omega
  interval_cases m
  · refine finish lam 7 [6, 6, 3, 1] [[2, 6, 5, 4, 3, 1], [6, 5, 4, 3, 1, 2], [3, 1, 2], [1]]
      (fun d hd => hrest d (by omega)) ?_ (by decide) (by decide) (by decide) (by decide) (by decide)
    intro d hd
    rw [hcnt d hd]
    interval_cases d <;> decide
  · omega
  · refine finish lam 9 [8, 7, 6, 6, 3, 1] [[8, 7, 6, 5, 4, 3, 2, 1], [7, 6, 5, 4, 3, 2, 1], [6, 5, 4, 3, 2, 1], [5, 3, 2, 6, 1, 4], [3, 2, 1], [1]]
      (fun d hd => hrest d (by omega)) ?_ (by decide) (by decide) (by decide) (by decide) (by decide)
    intro d hd
    rw [hcnt d hd]
    interval_cases d <;> decide
  · omega
  · omega
  · refine finish lam 12 [11, 10, 9, 8, 7, 6, 6, 3, 1] [[11, 10, 2, 9, 8, 7, 6, 5, 4, 3, 1], [10, 9, 8, 7, 5, 6, 4, 3, 2, 1], [9, 8, 7, 4, 6, 5, 3, 2, 1], [8, 7, 5, 6, 3, 4, 2, 1], [7, 5, 6, 2, 4, 3, 1], [6, 4, 3, 5, 1, 2], [5, 6, 4, 3, 2, 1], [3, 2, 1], [1]]
      (fun d hd => hrest d (by omega)) ?_ (by decide) (by decide) (by decide) (by decide) (by decide)
    intro d hd
    rw [hcnt d hd]
    interval_cases d <;> decide
  · refine finish lam 13 [12, 11, 10, 9, 8, 7, 6, 6, 3, 1] [[11, 12, 9, 10, 8, 5, 7, 6, 4, 3, 2, 1], [9, 11, 10, 1, 7, 8, 6, 2, 5, 4, 3], [10, 9, 8, 5, 6, 7, 2, 4, 3, 1], [8, 7, 3, 6, 9, 2, 4, 5, 1], [2, 4, 7, 8, 5, 6, 3, 1], [6, 5, 2, 7, 3, 4, 1], [5, 3, 6, 4, 2, 1], [4, 6, 5, 2, 1, 3], [3, 2, 1], [1]]
      (fun d hd => hrest d (by omega)) ?_ (by decide) (by decide) (by decide) (by decide) (by decide)
    intro d hd
    rw [hcnt d hd]
    interval_cases d <;> decide
  · refine finish lam 14 [13, 12, 11, 10, 9, 8, 7, 6, 6, 3, 1] [[10, 13, 12, 11, 8, 9, 7, 6, 4, 5, 1, 3, 2], [12, 11, 10, 8, 9, 7, 6, 5, 3, 2, 4, 1], [11, 4, 9, 10, 6, 3, 8, 7, 5, 1, 2], [9, 10, 7, 4, 2, 8, 5, 1, 6, 3], [7, 8, 6, 9, 5, 4, 3, 2, 1], [8, 5, 4, 6, 7, 2, 1, 3], [6, 7, 2, 3, 1, 5, 4], [2, 6, 3, 5, 4, 1], [4, 1, 5, 2, 3, 6], [3, 2, 1], [1]]
      (fun d hd => hrest d (by omega)) ?_ (by decide) (by decide) (by decide) (by decide) (by decide)
    intro d hd
    rw [hcnt d hd]
    interval_cases d <;> decide
  · refine finish lam 15 [14, 13, 12, 11, 10, 9, 8, 7, 6, 6, 3, 1] [[13, 14, 2, 12, 11, 10, 9, 8, 7, 6, 5, 4, 3, 1], [12, 1, 13, 11, 10, 9, 8, 7, 6, 5, 4, 3, 2], [10, 11, 12, 1, 9, 8, 7, 6, 5, 4, 3, 2], [9, 8, 11, 10, 4, 7, 6, 5, 3, 2, 1], [8, 10, 9, 5, 7, 6, 4, 3, 2, 1], [4, 7, 8, 9, 6, 5, 3, 2, 1], [7, 6, 3, 8, 5, 4, 2, 1], [6, 4, 5, 7, 2, 3, 1], [3, 5, 6, 4, 1, 2], [5, 2, 4, 6, 3, 1], [2, 3, 1], [1]]
      (fun d hd => hrest d (by omega)) ?_ (by decide) (by decide) (by decide) (by decide) (by decide)
    intro d hd
    rw [hcnt d hd]
    interval_cases d <;> decide
  · refine finish lam 16 [15, 14, 13, 12, 11, 10, 9, 8, 7, 6, 6, 3, 1] [[2, 15, 14, 13, 12, 11, 10, 9, 8, 7, 6, 5, 4, 3, 1], [4, 14, 13, 12, 11, 10, 9, 8, 7, 6, 5, 3, 2, 1], [13, 2, 12, 11, 10, 9, 8, 7, 6, 5, 3, 4, 1], [12, 3, 11, 10, 9, 8, 7, 6, 5, 2, 4, 1], [11, 10, 3, 9, 8, 7, 6, 5, 4, 1, 2], [10, 9, 8, 7, 5, 6, 1, 2, 3, 4], [9, 8, 7, 4, 6, 5, 3, 1, 2], [8, 7, 5, 6, 4, 1, 2, 3], [7, 6, 4, 3, 1, 2, 5], [6, 5, 1, 2, 3, 4], [5, 4, 6, 1, 2, 3], [3, 1, 2], [1]]
      (fun d hd => hrest d (by omega)) ?_ (by decide) (by decide) (by decide) (by decide) (by decide)
    intro d hd
    rw [hcnt d hd]
    interval_cases d <;> decide
  · refine finish lam 17 [16, 15, 14, 13, 12, 11, 10, 9, 8, 7, 6, 6, 3, 1] [[2, 16, 15, 14, 13, 12, 11, 10, 9, 8, 7, 6, 5, 4, 3, 1], [4, 15, 14, 13, 12, 11, 10, 9, 8, 7, 6, 5, 1, 3, 2], [14, 1, 13, 12, 11, 10, 9, 8, 7, 6, 5, 4, 3, 2], [13, 3, 12, 11, 10, 9, 8, 7, 6, 5, 4, 1, 2], [12, 11, 5, 10, 9, 8, 7, 6, 1, 4, 3, 2], [11, 10, 9, 8, 4, 7, 6, 5, 3, 2, 1], [10, 9, 8, 6, 7, 3, 4, 2, 5, 1], [9, 8, 7, 5, 6, 1, 2, 3, 4], [8, 7, 4, 2, 5, 6, 3, 1], [7, 5, 6, 3, 2, 4, 1], [6, 4, 2, 1, 3, 5], [5, 6, 3, 4, 1, 2], [3, 2, 1], [1]]
      (fun d hd => hrest d (by omega)) ?_ (by decide) (by decide) (by decide) (by decide) (by decide)
    intro d hd
    rw [hcnt d hd]
    interval_cases d <;> decide


/-- The case `a = 6`, except the parts-below-`6` sets left in `H1`. -/
theorem case_a6 (h₁ : H1) (n : ℕ) (lam : Nat.Partition n)
    (ha : lam.parts.count 6 = 2)
    (hrest : ∀ b ≠ 6, lam.parts.count b ≤ 1)
    (hsmall : ∃ b ∈ lam.parts, b < 6) (hbig : ∃ b ∈ lam.parts, 6 < b)
    (hnf : ∀ v, 1 ≤ v → v < 6 → v ∈ lam.parts ∨ v + 6 ∈ lam.parts)
    (m1 : 1 ∈ lam.parts) (hw : IsWide lam.parts) : IsLatin lam.parts := by
  by_cases m2 : 2 ∈ lam.parts <;> by_cases m3 : 3 ∈ lam.parts <;> by_cases m4 : 4 ∈ lam.parts <;>
    by_cases m5 : 5 ∈ lam.parts
  · exact case6_lo12345 n lam ha hrest hnf m1 m2 m3 m4 m5 hw
  · exact case6_lo1234 n lam ha hrest hnf m1 m2 m3 m4 m5 hw
  · exact case6_lo1235 n lam ha hrest hnf m1 m2 m3 m4 m5 hw
  · exact h₁ n lam 6 rfl ha hrest hsmall hbig hnf m1 (Or.inr (Or.inr (Or.inl ⟨m2, m3, m4, m5⟩))) hw
  · exact case6_lo1245 n lam ha hrest hnf m1 m2 m3 m4 m5 hw
  · exact h₁ n lam 6 rfl ha hrest hsmall hbig hnf m1 (Or.inr (Or.inr (Or.inr (Or.inl ⟨m2, m3, m4, m5⟩)))) hw
  · exact h₁ n lam 6 rfl ha hrest hsmall hbig hnf m1 (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨m2, m3, m4, m5⟩))))) hw
  · exact case6_lo12 n lam ha hrest hnf m1 m2 m3 m4 m5 hw
  · exact case6_lo1345 n lam ha hrest hnf m1 m2 m3 m4 m5 hw
  · exact h₁ n lam 6 rfl ha hrest hsmall hbig hnf m1 (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨m2, m3, m4, m5⟩)))))) hw
  · exact h₁ n lam 6 rfl ha hrest hsmall hbig hnf m1 (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (⟨m2, m3, m4, m5⟩))))))) hw
  · exact case6_lo13 n lam ha hrest hnf m1 m2 m3 m4 m5 hw
  · exact case6_lo145 n lam ha hrest hnf m1 m2 m3 m4 m5 hw
  · exact h₁ n lam 6 rfl ha hrest hsmall hbig hnf m1 (Or.inl ⟨m2, m3, m4, m5⟩) hw
  · exact h₁ n lam 6 rfl ha hrest hsmall hbig hnf m1 (Or.inr (Or.inl ⟨m2, m3, m4, m5⟩)) hw
  · exact case6_lo1 n lam ha hrest hnf m1 m2 m3 m4 m5 hw

theorem main : H1 → H2 → OMA.R_opg_wide_partition_conjecture_R2_H2_R1.H1 := by
  intro h₁ h₂ n lam a ha hrest hsmall hbig hnf h1 hw
  obtain ⟨b, hb, hba⟩ := hsmall
  have hb0 : 0 < b := lam.parts_pos hb
  have ha2 : 2 ≤ a := by omega
  rcases (show a = 2 ∨ a = 3 ∨ a = 4 ∨ a = 5 ∨ a = 6 ∨ 7 ≤ a by omega) with
    rfl | rfl | rfl | rfl | h6 | h7
  · exact (a2_impossible lam ha h1 hw).elim
  · exact case_a3 n lam ha hrest hnf h1 hw
  · exact case_a4 n lam ha hrest ⟨b, hb, hba⟩ hbig hnf h1 hw
  · exact case_a5 n lam ha hrest ⟨b, hb, hba⟩ hbig hnf h1 hw
  · subst h6
    exact case_a6 h₁ n lam ha hrest ⟨b, hb, hba⟩ hbig hnf h1 hw
  · exact h₂ n lam a h7 ha hrest ⟨b, hb, hba⟩ hbig hnf h1 hw

end OMA.R_opg_wide_partition_conjecture_R2_H2_R1_H1_R1
