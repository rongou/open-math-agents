import OMAReductions.R_oeis_a257903_R1

/-!
Surjectivity of the A257903 value sequence, for every seed.

The bounded visitation argument below is adapted from @ctm001's merged
A257912 reduction, whose recurrence is identical to A257903's:
https://github.com/lefttosolve2/open-math-agents/blob/4f91dafd47ec21b79355afbae68f90f4c497c6eb/reductions/oeis-a257912.R1.lean

If `u` were omitted, at most `2 * u` steps could have old value below `u`
or could find the difference to `u` already used. Every other step would
be a descent. Distinct negative differences would then force a total drop
larger than the initial value and all the exceptional steps' gains.
-/

namespace KimberlingSurjectivity

open OMA.S_oeis_a257903

/-! 1. Specification -/

/-- Reading position `l.length` of the reverse of `x :: y :: l` gives `y`. -/
theorem getD_reverse_cons_cons {α : Type*} (x y d : α) (l : List α) :
    (x :: y :: l).reverse.getD l.length d = y := by
  simp [List.getD_eq_getElem?_getD]

/-- In the reverse of `x :: l`, position `l.length - 1` holds the head of `l`. -/
theorem getD_reverse_cons {α : Type*} (x d : α) (l : List α) {k : ℕ} (h : l.length = k + 1) :
    (x :: l).reverse.getD k d = l.getD 0 d := by
  cases l with
  | nil => simp at h
  | cons y l =>
    have hk : l.length = k := by simpa using h
    subst hk
    rw [getD_reverse_cons_cons]
    rfl

/-- The value list after one step. -/
theorem step_fst (s : List ℕ × List ℤ) :
    (step s).1 = sInf {v : ℕ | 1 ≤ v ∧ v ∉ s.1 ∧ ((v : ℤ) - (s.1.getD 0 0 : ℕ)) ∉ s.2} :: s.1 := rfl

/-- The difference list after one step. -/
theorem step_snd (s : List ℕ × List ℤ) :
    (step s).2 = (((sInf {v : ℕ | 1 ≤ v ∧ v ∉ s.1 ∧ ((v : ℤ) - (s.1.getD 0 0 : ℕ)) ∉ s.2} : ℕ) : ℤ)
      - (s.1.getD 0 0 : ℕ)) :: s.2 := rfl

/-- The initial lists. -/
theorem state_zero (a1 : ℕ) (d1 : ℤ) : state a1 d1 0 = ([a1], [d1]) := rfl

/-- The lists grow by one step. -/
theorem state_succ (a1 : ℕ) (d1 : ℤ) (k : ℕ) : state a1 d1 (k + 1) = step (state a1 d1 k) := rfl

/-- `state a1 d1 k` holds `k + 1` values. -/
theorem state_fst_length (a1 : ℕ) (d1 : ℤ) (k : ℕ) : (state a1 d1 k).1.length = k + 1 := by
  induction k with
  | zero => rfl
  | succ k ih => rw [state_succ, step_fst, List.length_cons, ih]

/-- `state a1 d1 k` holds `k + 1` differences. -/
theorem state_snd_length (a1 : ℕ) (d1 : ℤ) (k : ℕ) : (state a1 d1 k).2.length = k + 1 := by
  induction k with
  | zero => rfl
  | succ k ih => rw [state_succ, step_snd, List.length_cons, ih]

/-- Index `0` is junk: it repeats `a(1)`. -/
theorem aSeq_zero (a1 : ℕ) (d1 : ℤ) : aSeq a1 d1 0 = a1 := rfl

/-- Index `0` is junk: it repeats `d(1)`. -/
theorem dSeq_zero (a1 : ℕ) (d1 : ℤ) : dSeq a1 d1 0 = d1 := rfl

/-- `a(k+1)` is the newest value of `state a1 d1 k`. -/
theorem aSeq_succ_eq_head (a1 : ℕ) (d1 : ℤ) (k : ℕ) :
    aSeq a1 d1 (k + 1) = (state a1 d1 k).1.getD 0 0 := by
  unfold aSeq
  rw [state_succ, step_fst, Nat.add_sub_cancel]
  exact getD_reverse_cons _ _ _ (state_fst_length a1 d1 k)

/-- `d(k+1)` is the newest difference of `state a1 d1 k`. -/
theorem dSeq_succ_eq_head (a1 : ℕ) (d1 : ℤ) (k : ℕ) :
    dSeq a1 d1 (k + 1) = (state a1 d1 k).2.getD 0 0 := by
  unfold dSeq
  rw [state_succ, step_snd, Nat.add_sub_cancel]
  exact getD_reverse_cons _ _ _ (state_snd_length a1 d1 k)

/-- **Specification, start.** `a(1) = a1`. -/
theorem aSeq_one (a1 : ℕ) (d1 : ℤ) : aSeq a1 d1 1 = a1 := by
  rw [aSeq_succ_eq_head]; rfl

/-- **Specification, start.** `d(1) = d1`. -/
theorem dSeq_one (a1 : ℕ) (d1 : ℤ) : dSeq a1 d1 1 = d1 := by
  rw [dSeq_succ_eq_head]; rfl

/-- The value list of `state a1 d1 (k + 1)` is `a(k+2)` followed by that of `state a1 d1 k`. -/
theorem state_fst_succ (a1 : ℕ) (d1 : ℤ) (k : ℕ) :
    (state a1 d1 (k + 1)).1 = aSeq a1 d1 (k + 2) :: (state a1 d1 k).1 := by
  rw [aSeq_succ_eq_head a1 d1 (k + 1), state_succ, step_fst]
  rfl

/-- The difference list of `state a1 d1 (k + 1)` is `d(k+2)` followed by that of
`state a1 d1 k`. -/
theorem state_snd_succ (a1 : ℕ) (d1 : ℤ) (k : ℕ) :
    (state a1 d1 (k + 1)).2 = dSeq a1 d1 (k + 2) :: (state a1 d1 k).2 := by
  rw [dSeq_succ_eq_head a1 d1 (k + 1), state_succ, step_snd]
  rfl

/-- The value list of `state a1 d1 k` consists of `a(1), ..., a(k+1)`. -/
theorem mem_state_fst (a1 : ℕ) (d1 : ℤ) (k v : ℕ) :
    v ∈ (state a1 d1 k).1 ↔ ∃ i, 1 ≤ i ∧ i ≤ k + 1 ∧ aSeq a1 d1 i = v := by
  induction k with
  | zero =>
    rw [state_zero, List.mem_singleton]
    constructor
    · rintro rfl
      exact ⟨1, le_rfl, le_rfl, aSeq_one _ _⟩
    · rintro ⟨i, hi, hi', rfl⟩
      obtain rfl : i = 1 := by omega
      exact aSeq_one _ _
  | succ k ih =>
    rw [state_fst_succ, List.mem_cons, ih]
    constructor
    · rintro (rfl | ⟨i, hi, hi', rfl⟩)
      · exact ⟨k + 2, by omega, le_rfl, rfl⟩
      · exact ⟨i, hi, by omega, rfl⟩
    · rintro ⟨i, hi, hi', rfl⟩
      rcases Nat.lt_or_ge i (k + 2) with h | h
      · exact Or.inr ⟨i, hi, by omega, rfl⟩
      · obtain rfl : i = k + 2 := by omega
        exact Or.inl rfl

/-- The difference list of `state a1 d1 k` consists of `d(1), ..., d(k+1)`. -/
theorem mem_state_snd (a1 : ℕ) (d1 : ℤ) (k : ℕ) (z : ℤ) :
    z ∈ (state a1 d1 k).2 ↔ ∃ i, 1 ≤ i ∧ i ≤ k + 1 ∧ dSeq a1 d1 i = z := by
  induction k with
  | zero =>
    rw [state_zero, List.mem_singleton]
    constructor
    · rintro rfl
      exact ⟨1, le_rfl, le_rfl, dSeq_one _ _⟩
    · rintro ⟨i, hi, hi', rfl⟩
      obtain rfl : i = 1 := by omega
      exact dSeq_one _ _
  | succ k ih =>
    rw [state_snd_succ, List.mem_cons, ih]
    constructor
    · rintro (rfl | ⟨i, hi, hi', rfl⟩)
      · exact ⟨k + 2, by omega, le_rfl, rfl⟩
      · exact ⟨i, hi, by omega, rfl⟩
    · rintro ⟨i, hi, hi', rfl⟩
      rcases Nat.lt_or_ge i (k + 2) with h | h
      · exact Or.inr ⟨i, hi, by omega, rfl⟩
      · obtain rfl : i = k + 2 := by omega
        exact Or.inl rfl

/-- The candidate set of one step is nonempty, for arbitrary lists. -/
theorem step_set_nonempty (A : List ℕ) (D : List ℤ) (x : ℕ) :
    {v : ℕ | 1 ≤ v ∧ v ∉ A ∧ ((v : ℤ) - x) ∉ D}.Nonempty := by
  obtain ⟨v, hv⟩ := Infinite.exists_notMem_finset
    (insert 0 (A.toFinset ∪ D.toFinset.image (fun z : ℤ => (z + x).toNat)))
  simp only [Finset.mem_insert, Finset.mem_union, List.mem_toFinset, Finset.mem_image, not_or,
    not_exists, not_and] at hv
  obtain ⟨h0, hA, hD⟩ := hv
  refine ⟨v, by omega, hA, fun h => hD _ h ?_⟩
  omega

/-- The candidate set read off the lists of `state` is the one described by `aSeq` and `dSeq`. -/
theorem state_set_eq (a1 : ℕ) (d1 : ℤ) (k : ℕ) :
    {v : ℕ | 1 ≤ v ∧ v ∉ (state a1 d1 k).1 ∧
      ((v : ℤ) - ((state a1 d1 k).1.getD 0 0 : ℕ)) ∉ (state a1 d1 k).2} =
    {v : ℕ | 1 ≤ v ∧ (∀ i, 1 ≤ i → i ≤ k + 1 → aSeq a1 d1 i ≠ v) ∧
      ∀ i, 1 ≤ i → i ≤ k + 1 → dSeq a1 d1 i ≠ (v : ℤ) - aSeq a1 d1 (k + 1)} := by
  ext v
  simp only [Set.mem_ofPred_eq, mem_state_fst, mem_state_snd, ← aSeq_succ_eq_head, not_exists,
    not_and]

/-- **Specification, value.** For `n ≥ 1`, `a(n+1)` is the infimum of the set of `v ≥ 1` that are
not among `a(1), ..., a(n)` and whose difference `v - a(n)` is not among `d(1), ..., d(n)`. -/
theorem aSeq_succ_eq_sInf (a1 : ℕ) (d1 : ℤ) {n : ℕ} (hn : 1 ≤ n) :
    aSeq a1 d1 (n + 1) = sInf {v : ℕ | 1 ≤ v ∧ (∀ i, 1 ≤ i → i ≤ n → aSeq a1 d1 i ≠ v) ∧
      ∀ i, 1 ≤ i → i ≤ n → dSeq a1 d1 i ≠ (v : ℤ) - aSeq a1 d1 n} := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  rw [← state_set_eq, aSeq_succ_eq_head a1 d1 (k + 1), state_succ, step_fst]
  rfl

/-- **Specification, difference.** For `n ≥ 1`, `d(n+1) = a(n+1) - a(n)`. -/
theorem dSeq_succ (a1 : ℕ) (d1 : ℤ) {n : ℕ} (hn : 1 ≤ n) :
    dSeq a1 d1 (n + 1) = (aSeq a1 d1 (n + 1) : ℤ) - aSeq a1 d1 n := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  rw [dSeq_succ_eq_head a1 d1 (k + 1), aSeq_succ_eq_head a1 d1 (k + 1),
    aSeq_succ_eq_head a1 d1 k, state_succ, step_fst, step_snd]
  rfl

/-- **The defining set is nonempty** (for every `n`, also `n = 0`). -/
theorem cand_nonempty (a1 : ℕ) (d1 : ℤ) (n : ℕ) :
    {v : ℕ | 1 ≤ v ∧ (∀ i, 1 ≤ i → i ≤ n → aSeq a1 d1 i ≠ v) ∧
      ∀ i, 1 ≤ i → i ≤ n → dSeq a1 d1 i ≠ (v : ℤ) - aSeq a1 d1 n}.Nonempty := by
  obtain ⟨v, hv⟩ := Infinite.exists_notMem_finset
    (insert 0 ((Finset.Icc 1 n).image (aSeq a1 d1) ∪
      (Finset.Icc 1 n).image (fun i => (dSeq a1 d1 i + aSeq a1 d1 n).toNat)))
  simp only [Finset.mem_insert, Finset.mem_union, Finset.mem_image, Finset.mem_Icc, not_or,
    not_exists, not_and, and_imp] at hv
  obtain ⟨h0, hA, hD⟩ := hv
  refine ⟨v, by omega, fun i hi hin => hA i hi hin, fun i hi hin h => hD i hi hin ?_⟩
  omega

/-- For `n ≥ 1`, `a(n+1)` belongs to the defining set. -/
theorem aSeq_succ_mem (a1 : ℕ) (d1 : ℤ) {n : ℕ} (hn : 1 ≤ n) :
    1 ≤ aSeq a1 d1 (n + 1) ∧ (∀ i, 1 ≤ i → i ≤ n → aSeq a1 d1 i ≠ aSeq a1 d1 (n + 1)) ∧
      ∀ i, 1 ≤ i → i ≤ n → dSeq a1 d1 i ≠ (aSeq a1 d1 (n + 1) : ℤ) - aSeq a1 d1 n := by
  have h := Nat.sInf_mem (cand_nonempty a1 d1 n)
  rw [← aSeq_succ_eq_sInf a1 d1 hn] at h
  exact h

/-- **Minimality.** For `n ≥ 1`, every admissible `v` is at least `a(n+1)`. -/
theorem aSeq_succ_le {a1 : ℕ} {d1 : ℤ} {n v : ℕ} (hn : 1 ≤ n) (hv : 1 ≤ v)
    (hA : ∀ i, 1 ≤ i → i ≤ n → aSeq a1 d1 i ≠ v)
    (hD : ∀ i, 1 ≤ i → i ≤ n → dSeq a1 d1 i ≠ (v : ℤ) - aSeq a1 d1 n) :
    aSeq a1 d1 (n + 1) ≤ v := by
  rw [aSeq_succ_eq_sInf a1 d1 hn]
  exact Nat.sInf_le ⟨hv, hA, hD⟩

/-- **Specification, as a least element.** For `n ≥ 1`, with `A_n` the set of `a(1), ..., a(n)` and
`D_n` the set of `d(1), ..., d(n)`, the term `a(n+1)` is the least `v ≥ 1` with `v ∉ A_n` and
`v - a(n) ∉ D_n`. -/
theorem aSeq_succ_isLeast (a1 : ℕ) (d1 : ℤ) {n : ℕ} (hn : 1 ≤ n) :
    IsLeast {v : ℕ | 1 ≤ v ∧ v ∉ (Finset.Icc 1 n).image (aSeq a1 d1) ∧
      (v : ℤ) - aSeq a1 d1 n ∉ (Finset.Icc 1 n).image (dSeq a1 d1)} (aSeq a1 d1 (n + 1)) := by
  obtain ⟨h1, h2, h3⟩ := aSeq_succ_mem a1 d1 hn
  constructor
  · refine ⟨h1, ?_, ?_⟩
    · simp only [Finset.mem_image, Finset.mem_Icc, not_exists, not_and, and_imp]
      exact h2
    · simp only [Finset.mem_image, Finset.mem_Icc, not_exists, not_and, and_imp]
      exact h3
  · rintro v ⟨hv, hA, hD⟩
    simp only [Finset.mem_image, Finset.mem_Icc, not_exists, not_and, and_imp] at hA hD
    exact aSeq_succ_le hn hv hA hD

/-- Everything below the chosen value is blocked: visited, or reached by a used difference. -/
theorem blocked_of_lt {a1 : ℕ} {d1 : ℤ} {n v : ℕ} (hn : 1 ≤ n) (hv : 1 ≤ v)
    (hlt : v < aSeq a1 d1 (n + 1)) :
    (∃ i, 1 ≤ i ∧ i ≤ n ∧ aSeq a1 d1 i = v) ∨
      ∃ i, 1 ≤ i ∧ i ≤ n ∧ dSeq a1 d1 i = (v : ℤ) - aSeq a1 d1 n := by
  by_contra hcon
  rw [not_or] at hcon
  obtain ⟨hA, hD⟩ := hcon
  have := aSeq_succ_le (a1 := a1) (d1 := d1) hn hv
    (fun i hi hin h => hA ⟨i, hi, hin, h⟩) (fun i hi hin h => hD ⟨i, hi, hin, h⟩)
  omega

/-! 2. Basic facts -/

/-- `a(n+1) ≥ 1` for `n ≥ 1`. -/
theorem aSeq_succ_pos (a1 : ℕ) (d1 : ℤ) {n : ℕ} (hn : 1 ≤ n) : 1 ≤ aSeq a1 d1 (n + 1) :=
  (aSeq_succ_mem a1 d1 hn).1

/-- `a(n) ≥ 1` for `n ≥ 2` (and `a(1) = a1` may be `0`). -/
theorem aSeq_pos (a1 : ℕ) (d1 : ℤ) {n : ℕ} (hn : 2 ≤ n) : 1 ≤ aSeq a1 d1 n := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  exact aSeq_succ_pos a1 d1 (by omega)

/-- The new value differs from all earlier ones. -/
theorem aSeq_succ_ne {a1 : ℕ} {d1 : ℤ} {i n : ℕ} (hi : 1 ≤ i) (hin : i ≤ n) :
    aSeq a1 d1 i ≠ aSeq a1 d1 (n + 1) :=
  (aSeq_succ_mem a1 d1 (le_trans hi hin)).2.1 i hi hin

/-- The new difference differs from all earlier ones, including `d(1) = d1`. -/
theorem dSeq_succ_ne {a1 : ℕ} {d1 : ℤ} {i n : ℕ} (hi : 1 ≤ i) (hin : i ≤ n) :
    dSeq a1 d1 i ≠ dSeq a1 d1 (n + 1) := by
  rw [dSeq_succ a1 d1 (le_trans hi hin)]
  exact (aSeq_succ_mem a1 d1 (le_trans hi hin)).2.2 i hi hin

/-- Values at different times `≥ 1` differ. -/
theorem aSeq_ne_of_lt {a1 : ℕ} {d1 : ℤ} {i j : ℕ} (hi : 1 ≤ i) (hij : i < j) :
    aSeq a1 d1 i ≠ aSeq a1 d1 j := by
  obtain ⟨k, rfl⟩ : ∃ k, j = k + 1 := ⟨j - 1, by omega⟩
  exact aSeq_succ_ne hi (by omega)

/-- Differences at different times `≥ 1` differ. -/
theorem dSeq_ne_of_lt {a1 : ℕ} {d1 : ℤ} {i j : ℕ} (hi : 1 ≤ i) (hij : i < j) :
    dSeq a1 d1 i ≠ dSeq a1 d1 j := by
  obtain ⟨k, rfl⟩ : ∃ k, j = k + 1 := ⟨j - 1, by omega⟩
  exact dSeq_succ_ne hi (by omega)

/-- `a` is injective on the indices `n ≥ 1`. -/
theorem aSeq_injOn (a1 : ℕ) (d1 : ℤ) : Set.InjOn (aSeq a1 d1) {n : ℕ | 1 ≤ n} := by
  intro i hi j hj h
  rcases lt_trichotomy i j with hij | hij | hij
  · exact absurd h (aSeq_ne_of_lt hi hij)
  · exact hij
  · exact absurd h.symm (aSeq_ne_of_lt hj hij)

/-- `d` is injective on the indices `n ≥ 1`. -/
theorem dSeq_injOn (a1 : ℕ) (d1 : ℤ) : Set.InjOn (dSeq a1 d1) {n : ℕ | 1 ≤ n} := by
  intro i hi j hj h
  rcases lt_trichotomy i j with hij | hij | hij
  · exact absurd h (dSeq_ne_of_lt hi hij)
  · exact hij
  · exact absurd h.symm (dSeq_ne_of_lt hj hij)

/-- Injectivity of `a` on the indices `≥ 1`, as an equivalence. -/
theorem aSeq_inj {a1 : ℕ} {d1 : ℤ} {i j : ℕ} (hi : 1 ≤ i) (hj : 1 ≤ j) :
    aSeq a1 d1 i = aSeq a1 d1 j ↔ i = j :=
  ⟨fun h => aSeq_injOn a1 d1 hi hj h, fun h => h ▸ rfl⟩

/-- Injectivity of `d` on the indices `≥ 1`, as an equivalence. -/
theorem dSeq_inj {a1 : ℕ} {d1 : ℤ} {i j : ℕ} (hi : 1 ≤ i) (hj : 1 ≤ j) :
    dSeq a1 d1 i = dSeq a1 d1 j ↔ i = j :=
  ⟨fun h => dSeq_injOn a1 d1 hi hj h, fun h => h ▸ rfl⟩

/-- A difference is never `0` from the second term on. -/
theorem dSeq_ne_zero (a1 : ℕ) (d1 : ℤ) {n : ℕ} (hn : 2 ≤ n) : dSeq a1 d1 n ≠ 0 := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  have hk : 1 ≤ k := by omega
  rw [dSeq_succ a1 d1 hk]
  have := aSeq_succ_ne (a1 := a1) (d1 := d1) hk le_rfl
  omega

/-- `d(n) = a(n) - a(n-1)` for `n ≥ 2`. -/
theorem dSeq_eq_sub (a1 : ℕ) (d1 : ℤ) {n : ℕ} (hn : 2 ≤ n) :
    dSeq a1 d1 n = (aSeq a1 d1 n : ℤ) - aSeq a1 d1 (n - 1) := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  exact dSeq_succ a1 d1 (by omega)

/-- **F1.** `a(n+1) ≤ 2n + 1`: at most `n` values are visited and at most `n` differences used, so
at most `2n` of the candidates `1, ..., 2n+1` are forbidden. -/
theorem aSeq_succ_le_two_mul (a1 : ℕ) (d1 : ℤ) {n : ℕ} (hn : 1 ≤ n) :
    aSeq a1 d1 (n + 1) ≤ 2 * n + 1 := by
  by_contra hcon
  have hsub : Finset.Icc 1 (2 * n + 1) ⊆ (Finset.Icc 1 n).image (aSeq a1 d1) ∪
      (Finset.Icc 1 n).image (fun i => (dSeq a1 d1 i + aSeq a1 d1 n).toNat) := by
    intro v hv
    rw [Finset.mem_Icc] at hv
    rw [Finset.mem_union, Finset.mem_image, Finset.mem_image]
    rcases blocked_of_lt (a1 := a1) (d1 := d1) hn hv.1 (by omega) with
      ⟨i, hi, hin, h⟩ | ⟨i, hi, hin, h⟩
    · exact Or.inl ⟨i, Finset.mem_Icc.2 ⟨hi, hin⟩, h⟩
    · exact Or.inr ⟨i, Finset.mem_Icc.2 ⟨hi, hin⟩, by omega⟩
  have hcard := Finset.card_le_card hsub
  have h1 := Finset.card_union_le ((Finset.Icc 1 n).image (aSeq a1 d1))
    ((Finset.Icc 1 n).image (fun i => (dSeq a1 d1 i + aSeq a1 d1 n).toNat))
  have h2 := Finset.card_image_le (s := Finset.Icc 1 n) (f := aSeq a1 d1)
  have h3 := Finset.card_image_le (s := Finset.Icc 1 n)
    (f := fun i => (dSeq a1 d1 i + aSeq a1 d1 n).toNat)
  rw [Nat.card_Icc] at hcard h2 h3
  omega

/-- `a(n) ≤ 2n - 1` for `n ≥ 2`. -/
theorem aSeq_le_two_mul (a1 : ℕ) (d1 : ℤ) {n : ℕ} (hn : 2 ≤ n) : aSeq a1 d1 n + 1 ≤ 2 * n := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  have := aSeq_succ_le_two_mul a1 d1 (n := k) (by omega)
  omega

/-- **Telescoping.** For `1 ≤ m ≤ n`, the differences `d(m+1), ..., d(n)` add up to
`a(n) - a(m)`. -/
theorem sum_dSeq_Ioc (a1 : ℕ) (d1 : ℤ) {m n : ℕ} (hm : 1 ≤ m) (hmn : m ≤ n) :
    ∑ i ∈ Finset.Ioc m n, dSeq a1 d1 i = (aSeq a1 d1 n : ℤ) - aSeq a1 d1 m := by
  induction n, hmn using Nat.le_induction with
  | base => simp
  | succ n hmn ih =>
    rw [Finset.sum_Ioc_succ_top hmn, ih, dSeq_succ a1 d1 (le_trans hm hmn)]
    ring

/-- **Telescoping from the start.** `d(2) + ... + d(n) = a(n) - a1` for `n ≥ 1`. -/
theorem sum_dSeq_Icc (a1 : ℕ) (d1 : ℤ) {n : ℕ} (hn : 1 ≤ n) :
    ∑ i ∈ Finset.Icc 2 n, dSeq a1 d1 i = (aSeq a1 d1 n : ℤ) - a1 := by
  have h := sum_dSeq_Ioc a1 d1 (le_refl 1) hn
  rw [aSeq_one] at h
  rw [← h]
  rfl

/-- A difference is less than `2n`: `d(n) < 2n` for `n ≥ 2`. -/
theorem dSeq_lt_two_mul (a1 : ℕ) (d1 : ℤ) {n : ℕ} (hn : 2 ≤ n) : dSeq a1 d1 n < 2 * n := by
  have h1 := dSeq_eq_sub a1 d1 hn
  have h2 := aSeq_le_two_mul a1 d1 hn
  omega

/-- A down-step is shorter than the height it starts from: `-d(n) < a(n-1)` for `n ≥ 2`. -/
theorem neg_dSeq_lt (a1 : ℕ) (d1 : ℤ) {n : ℕ} (hn : 2 ≤ n) :
    -dSeq a1 d1 n < aSeq a1 d1 (n - 1) := by
  have h1 := dSeq_eq_sub a1 d1 hn
  have h2 := aSeq_pos a1 d1 hn
  omega

/-- Step `n + 1` goes up exactly when its difference is positive. -/
theorem dSeq_succ_pos_iff (a1 : ℕ) (d1 : ℤ) {n : ℕ} (hn : 1 ≤ n) :
    0 < dSeq a1 d1 (n + 1) ↔ aSeq a1 d1 n < aSeq a1 d1 (n + 1) := by
  rw [dSeq_succ a1 d1 hn]
  omega

/-- Step `n + 1` goes down exactly when its difference is negative. -/
theorem dSeq_succ_neg_iff (a1 : ℕ) (d1 : ℤ) {n : ℕ} (hn : 1 ≤ n) :
    dSeq a1 d1 (n + 1) < 0 ↔ aSeq a1 d1 (n + 1) < aSeq a1 d1 n := by
  rw [dSeq_succ a1 d1 hn]
  omega

/-! 3. Part (A): every positive integer is visited -/

/-- Distinct negative integers have a very negative sum: `2 * sum + c * (c + 1) ≤ 0` for a finite
set of `c` negative integers. -/
theorem sum_neg_le (s : Finset ℤ) :
    (∀ z ∈ s, z < 0) → 2 * ∑ z ∈ s, z + (s.card : ℤ) * ((s.card : ℤ) + 1) ≤ 0 := by
  refine Finset.induction_on_min s ?_ ?_
  · intro _
    simp
  · intro m t hmt ih hneg
    have hm : m ∉ t := fun h => lt_irrefl m (hmt m h)
    have hm0 : m < 0 := hneg m (Finset.mem_insert_self m t)
    have ht0 : ∀ z ∈ t, z < 0 := fun z hz => hneg z (Finset.mem_insert_of_mem hz)
    have ih' := ih ht0
    have hsub : t ⊆ Finset.Ioo m 0 := fun z hz => Finset.mem_Ioo.2 ⟨hmt z hz, ht0 z hz⟩
    have hcard := Finset.card_le_card hsub
    rw [Int.card_Ioo] at hcard
    have hc : (t.card : ℤ) ≤ -m - 1 := by omega
    rw [Finset.sum_insert hm, Finset.card_insert_of_notMem hm]
    push_cast
    nlinarith

/-- **Energy bound.** If `q` of the steps `2, ..., N` go down, then
`q * (q + 1) ≤ 2 * a1 + 4 * N * (N - 1 - q)`: the down-steps are distinct, so they descend by at
least `q * (q + 1) / 2` in total, while each of the other `N - 1 - q` steps climbs by at most
`2 * N`, and the walk ends at a height `≥ 0`. -/
theorem neg_steps_bound (a1 : ℕ) (d1 : ℤ) {N : ℕ} (hN : 1 ≤ N) :
    (((Finset.Icc 2 N).filter (fun i => dSeq a1 d1 i < 0)).card : ℤ) *
        ((((Finset.Icc 2 N).filter (fun i => dSeq a1 d1 i < 0)).card : ℤ) + 1) ≤
      2 * a1 + 4 * N *
        ((N : ℤ) - 1 - (((Finset.Icc 2 N).filter (fun i => dSeq a1 d1 i < 0)).card : ℤ)) := by
  have hsplit := Finset.sum_filter_add_sum_filter_not (Finset.Icc 2 N)
    (fun i => dSeq a1 d1 i < 0) (dSeq a1 d1)
  have hcards := Finset.card_filter_add_card_filter_not (s := Finset.Icc 2 N)
    (fun i => dSeq a1 d1 i < 0)
  rw [Nat.card_Icc] at hcards
  rw [sum_dSeq_Icc a1 d1 hN] at hsplit
  -- the steps that do not go down climb by at most `2 * N` each
  have hP : ∑ i ∈ (Finset.Icc 2 N).filter (fun i => ¬ dSeq a1 d1 i < 0), dSeq a1 d1 i ≤
      (((Finset.Icc 2 N).filter (fun i => ¬ dSeq a1 d1 i < 0)).card : ℤ) * (2 * N) := by
    have h := Finset.sum_le_card_nsmul ((Finset.Icc 2 N).filter (fun i => ¬ dSeq a1 d1 i < 0))
      (dSeq a1 d1) (2 * (N : ℤ)) (by
        intro i hi
        rw [Finset.mem_filter, Finset.mem_Icc] at hi
        have h1 := dSeq_eq_sub a1 d1 hi.1.1
        have h2 := aSeq_le_two_mul a1 d1 hi.1.1
        omega)
    rwa [nsmul_eq_mul] at h
  -- the steps that go down are distinct negative integers
  have hinj : Set.InjOn (dSeq a1 d1)
      ((Finset.Icc 2 N).filter (fun i => dSeq a1 d1 i < 0) : Finset ℕ) := by
    intro i hi j hj h
    rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_Icc] at hi hj
    exact dSeq_injOn a1 d1 (show 1 ≤ i by omega) (show 1 ≤ j by omega) h
  have hQ := sum_neg_le (((Finset.Icc 2 N).filter (fun i => dSeq a1 d1 i < 0)).image (dSeq a1 d1))
    (by
      intro z hz
      rw [Finset.mem_image] at hz
      obtain ⟨i, hi, rfl⟩ := hz
      exact (Finset.mem_filter.1 hi).2)
  rw [Finset.sum_image hinj, Finset.card_image_of_injOn hinj] at hQ
  have hpc : (((Finset.Icc 2 N).filter (fun i => ¬ dSeq a1 d1 i < 0)).card : ℤ) =
      (N : ℤ) - 1 - (((Finset.Icc 2 N).filter (fun i => dSeq a1 d1 i < 0)).card : ℤ) := by
    omega
  rw [hpc] at hP
  have hN0 : (0 : ℤ) ≤ aSeq a1 d1 N := Int.natCast_nonneg _
  nlinarith

/-- **Counting bound.** If `u ≥ 1` is not among `a(1), ..., a(N+1)`, then all but at most
`2 * u + 1` of the steps `2, ..., N` go down: whenever the walk stands above `u` and stays above
`u`, the (negative) difference `u - a(n)` has been used before, and these are distinct. -/
theorem neg_steps_of_unvisited (a1 : ℕ) (d1 : ℤ) {u N : ℕ} (hu : 1 ≤ u)
    (hne : ∀ n, 1 ≤ n → n ≤ N + 1 → aSeq a1 d1 n ≠ u) :
    N ≤ ((Finset.Icc 2 N).filter (fun i => dSeq a1 d1 i < 0)).card + 2 * u + 1 := by
  -- the times at which the walk is below `u`, or will be below `u` after the next step
  have hB1 : ((Finset.Icc 1 N).filter (fun n => aSeq a1 d1 n < u)).card ≤ u := by
    have hinj : Set.InjOn (aSeq a1 d1)
        ((Finset.Icc 1 N).filter (fun n => aSeq a1 d1 n < u) : Finset ℕ) := by
      intro i hi j hj h
      rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_Icc] at hi hj
      exact aSeq_injOn a1 d1 hi.1.1 hj.1.1 h
    have hsub : ((Finset.Icc 1 N).filter (fun n => aSeq a1 d1 n < u)).image (aSeq a1 d1) ⊆
        Finset.range u := by
      intro v hv
      rw [Finset.mem_image] at hv
      obtain ⟨n, hn, rfl⟩ := hv
      exact Finset.mem_range.2 (Finset.mem_filter.1 hn).2
    have h := Finset.card_le_card hsub
    rwa [Finset.card_image_of_injOn hinj, Finset.card_range] at h
  have hB2 : ((Finset.Icc 1 N).filter (fun n => aSeq a1 d1 (n + 1) < u)).card ≤ u := by
    have hinj : Set.InjOn (fun n => aSeq a1 d1 (n + 1))
        ((Finset.Icc 1 N).filter (fun n => aSeq a1 d1 (n + 1) < u) : Finset ℕ) := by
      intro i hi j hj h
      have := aSeq_injOn a1 d1 (show 1 ≤ i + 1 by omega) (show 1 ≤ j + 1 by omega) h
      omega
    have hsub : ((Finset.Icc 1 N).filter (fun n => aSeq a1 d1 (n + 1) < u)).image
        (fun n => aSeq a1 d1 (n + 1)) ⊆ Finset.range u := by
      intro v hv
      rw [Finset.mem_image] at hv
      obtain ⟨n, hn, rfl⟩ := hv
      exact Finset.mem_range.2 (Finset.mem_filter.1 hn).2
    have h := Finset.card_le_card hsub
    rwa [Finset.card_image_of_injOn hinj, Finset.card_range] at h
  -- the remaining times: above `u` now and after the next step
  have hG : ((Finset.Icc 1 N).filter
      (fun n => u < aSeq a1 d1 n ∧ u < aSeq a1 d1 (n + 1))).card ≤
      ((Finset.Icc 2 N).filter (fun i => dSeq a1 d1 i < 0)).card + 1 := by
    have hinj : Set.InjOn (fun n => (u : ℤ) - aSeq a1 d1 n)
        ((Finset.Icc 1 N).filter
          (fun n => u < aSeq a1 d1 n ∧ u < aSeq a1 d1 (n + 1)) : Finset ℕ) := by
      intro i hi j hj h
      rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_Icc] at hi hj
      have h' : aSeq a1 d1 i = aSeq a1 d1 j := by
        have : (u : ℤ) - aSeq a1 d1 i = (u : ℤ) - aSeq a1 d1 j := h
        omega
      exact aSeq_injOn a1 d1 hi.1.1 hj.1.1 h'
    have hsub : ((Finset.Icc 1 N).filter
        (fun n => u < aSeq a1 d1 n ∧ u < aSeq a1 d1 (n + 1))).image
        (fun n => (u : ℤ) - aSeq a1 d1 n) ⊆
        insert d1 (((Finset.Icc 2 N).filter (fun i => dSeq a1 d1 i < 0)).image (dSeq a1 d1)) := by
      intro z hz
      rw [Finset.mem_image] at hz
      obtain ⟨n, hn, rfl⟩ := hz
      rw [Finset.mem_filter, Finset.mem_Icc] at hn
      obtain ⟨⟨hn1, hnN⟩, hgt, hgt'⟩ := hn
      rcases blocked_of_lt (a1 := a1) (d1 := d1) hn1 hu hgt' with ⟨i, hi, hin, h⟩ | ⟨i, hi, hin, h⟩
      · exact absurd h (hne i hi (by omega))
      · rcases Nat.eq_or_lt_of_le hi with h1 | h1
        · rw [Finset.mem_insert]
          left
          rw [← h, ← h1, dSeq_one]
        · rw [Finset.mem_insert]
          right
          rw [Finset.mem_image]
          refine ⟨i, ?_, h⟩
          rw [Finset.mem_filter, Finset.mem_Icc]
          refine ⟨⟨h1, by omega⟩, ?_⟩
          rw [h]
          omega
    have h := Finset.card_le_card hsub
    rw [Finset.card_image_of_injOn hinj] at h
    have h2 := Finset.card_insert_le d1
      (((Finset.Icc 2 N).filter (fun i => dSeq a1 d1 i < 0)).image (dSeq a1 d1))
    have h3 := Finset.card_image_le (s := (Finset.Icc 2 N).filter (fun i => dSeq a1 d1 i < 0))
      (f := dSeq a1 d1)
    omega
  -- every time `1, ..., N` is of one of the three kinds
  have hcover : Finset.Icc 1 N ⊆ ((Finset.Icc 1 N).filter (fun n => aSeq a1 d1 n < u) ∪
      (Finset.Icc 1 N).filter (fun n => aSeq a1 d1 (n + 1) < u)) ∪
      (Finset.Icc 1 N).filter (fun n => u < aSeq a1 d1 n ∧ u < aSeq a1 d1 (n + 1)) := by
    intro n hn
    have hn' := Finset.mem_Icc.1 hn
    have e1 := hne n hn'.1 (by omega)
    have e2 := hne (n + 1) (by omega) (by omega)
    simp only [Finset.mem_union, Finset.mem_filter]
    by_cases c1 : aSeq a1 d1 n < u
    · exact Or.inl (Or.inl ⟨hn, c1⟩)
    · by_cases c2 : aSeq a1 d1 (n + 1) < u
      · exact Or.inl (Or.inr ⟨hn, c2⟩)
      · exact Or.inr ⟨hn, by omega, by omega⟩
  have hc := Finset.card_le_card hcover
  have hc1 := Finset.card_union_le ((Finset.Icc 1 N).filter (fun n => aSeq a1 d1 n < u) ∪
      (Finset.Icc 1 N).filter (fun n => aSeq a1 d1 (n + 1) < u))
      ((Finset.Icc 1 N).filter (fun n => u < aSeq a1 d1 n ∧ u < aSeq a1 d1 (n + 1)))
  have hc2 := Finset.card_union_le ((Finset.Icc 1 N).filter (fun n => aSeq a1 d1 n < u))
      ((Finset.Icc 1 N).filter (fun n => aSeq a1 d1 (n + 1) < u))
  rw [Nat.card_Icc] at hc
  omega

/-- **Part (A), with a bound.** Every `u ≥ 1` is visited, at some time `n ≤ 18 * u + 2 * a1 + 2`.
This holds for every `a1` (also `a1 = 0`) and every integer `d1` (also negative). -/
theorem exists_aSeq_eq_le (a1 : ℕ) (d1 : ℤ) {u : ℕ} (hu : 1 ≤ u) :
    ∃ n, 1 ≤ n ∧ n ≤ 18 * u + 2 * a1 + 2 ∧ aSeq a1 d1 n = u := by
  by_contra hcon
  have hne : ∀ n, 1 ≤ n → n ≤ (18 * u + 2 * a1 + 1) + 1 → aSeq a1 d1 n ≠ u :=
    fun n hn hn' h => hcon ⟨n, hn, hn', h⟩
  have h1 := neg_steps_of_unvisited a1 d1 hu hne
  have h2 := neg_steps_bound a1 d1 (N := 18 * u + 2 * a1 + 1) (by omega)
  have h3 := Finset.card_filter_le (Finset.Icc 2 (18 * u + 2 * a1 + 1))
    (fun i => dSeq a1 d1 i < 0)
  rw [Nat.card_Icc] at h3
  generalize ((Finset.Icc 2 (18 * u + 2 * a1 + 1)).filter (fun i => dSeq a1 d1 i < 0)).card = q
    at h1 h2 h3
  have hq : (16 * u + 2 * a1 : ℤ) ≤ q := by omega
  have hp : ((18 * u + 2 * a1 + 1 : ℕ) : ℤ) - 1 - q ≤ 2 * u := by omega
  have hu' : (1 : ℤ) ≤ u := by exact_mod_cast hu
  have ha' : (0 : ℤ) ≤ a1 := Int.natCast_nonneg _
  push_cast at h2 hp
  nlinarith [mul_nonneg ha' ha', mul_nonneg (le_trans zero_le_one hu') ha',
    mul_le_mul_of_nonneg_left hp (show (0 : ℤ) ≤ 4 * (18 * u + 2 * a1 + 1) by positivity),
    mul_le_mul hq (add_le_add_right hq 1) (by positivity) (by positivity)]

/-- **Part (A).** Every `u ≥ 1` is visited, for every `a1` and every integer `d1`. -/
theorem exists_aSeq_eq (a1 : ℕ) (d1 : ℤ) {u : ℕ} (hu : 1 ≤ u) :
    ∃ n, 1 ≤ n ∧ aSeq a1 d1 n = u := by
  obtain ⟨n, hn, -, h⟩ := exists_aSeq_eq_le a1 d1 hu
  exact ⟨n, hn, h⟩

end KimberlingSurjectivity

theorem OMA.solution : OMA.R_oeis_a257903_R1.H1 := by
  intro a1 d1
  constructor
  · intro h u _
    subst a1
    rcases Nat.eq_zero_or_pos u with rfl | hu
    · exact ⟨1, Nat.le_refl 1, KimberlingSurjectivity.aSeq_one 0 d1⟩
    · exact KimberlingSurjectivity.exists_aSeq_eq 0 d1 hu
  · intro _ _ hu
    exact KimberlingSurjectivity.exists_aSeq_eq a1 d1 hu
