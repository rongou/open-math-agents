import OMAReductions.R_oeis_a284025_R1_H1_R1_H3_R1

open OMA.S_oeis_a284025

private lemma cell_zero_of_gt :
    ∀ (t : ℕ) (i j : ℤ), (t : ℤ) < |i| + |j| → cell 782 t i j = false
  | 0, i, j, h => by
    unfold cell
    simp only [decide_eq_false_iff_not, not_and]
    intro hi hj
    subst hi; subst hj
    simp at h
  | t + 1, i, j, h => by
    unfold cell
    have hsucc : ((t + 1 : ℕ) : ℤ) = (t : ℤ) + 1 := by push_cast; ring
    rw [hsucc] at h
    have h0 : (t : ℤ) < |i| + |j| := by linarith
    have h1 : (t : ℤ) < |i + 1| + |j| := by
      have : |i| ≤ |i + 1| + 1 := by
        have htri := abs_sub_abs_le_abs_sub i (i + 1)
        have hsub : i - (i + 1) = -1 := by ring
        rw [hsub, abs_neg, abs_one] at htri
        linarith
      linarith
    have h2 : (t : ℤ) < |i - 1| + |j| := by
      have : |i| ≤ |i - 1| + 1 := by
        have htri := abs_sub_abs_le_abs_sub i (i - 1)
        have hsub : i - (i - 1) = 1 := by ring
        rw [hsub, abs_one] at htri
        linarith
      linarith
    have h3 : (t : ℤ) < |i| + |j + 1| := by
      have : |j| ≤ |j + 1| + 1 := by
        have htri := abs_sub_abs_le_abs_sub j (j + 1)
        have hsub : j - (j + 1) = -1 := by ring
        rw [hsub, abs_neg, abs_one] at htri
        linarith
      linarith
    have h4 : (t : ℤ) < |i| + |j - 1| := by
      have : |j| ≤ |j - 1| + 1 := by
        have htri := abs_sub_abs_le_abs_sub j (j - 1)
        have hsub : j - (j - 1) = 1 := by ring
        rw [hsub, abs_one] at htri
        linarith
      linarith
    rw [cell_zero_of_gt t i j h0, cell_zero_of_gt t (i + 1) j h1,
      cell_zero_of_gt t (i - 1) j h2, cell_zero_of_gt t i (j + 1) h3,
      cell_zero_of_gt t i (j - 1) h4]
    decide

private lemma cell_neg_left :
    ∀ t (i j : ℤ), cell 782 t (-i) j = cell 782 t i j
  | 0, i, j => by unfold cell; simp
  | t + 1, i, j => by
    unfold cell
    have h1 : -i + 1 = -(i - 1) := by ring
    have h2 : -i - 1 = -(i + 1) := by ring
    rw [h1, h2, cell_neg_left t i j, cell_neg_left t (i - 1) j,
      cell_neg_left t (i + 1) j, cell_neg_left t i (j + 1), cell_neg_left t i (j - 1)]
    congr 2
    ring

private lemma cell_neg_right :
    ∀ t (i j : ℤ), cell 782 t i (-j) = cell 782 t i j
  | 0, i, j => by unfold cell; simp
  | t + 1, i, j => by
    unfold cell
    have h1 : -j + 1 = -(j - 1) := by ring
    have h2 : -j - 1 = -(j + 1) := by ring
    rw [h1, h2, cell_neg_right t i j, cell_neg_right t (i + 1) j,
      cell_neg_right t (i - 1) j, cell_neg_right t i (j - 1), cell_neg_right t i (j + 1)]
    congr 2
    ring

private lemma cell_sub_one_nat (t i j : ℕ) :
    cell 782 t ((i : ℤ) - 1) (j : ℤ) = cell 782 t ((if i = 0 then 1 else i - 1 : ℕ) : ℤ) (j : ℤ) := by
  cases i with
  | zero =>
    simp only [Nat.cast_zero, zero_sub, ite_true, Nat.cast_one]
    exact cell_neg_left t 1 (j : ℤ)
  | succ i =>
    simp

private lemma cell_sub_one_nat_right (t i j : ℕ) :
    cell 782 t (i : ℤ) ((j : ℤ) - 1) = cell 782 t (i : ℤ) ((if j = 0 then 1 else j - 1 : ℕ) : ℤ) := by
  cases j with
  | zero =>
    simp only [Nat.cast_zero, zero_sub, ite_true, Nat.cast_one]
    exact cell_neg_right t (i : ℤ) 1
  | succ j =>
    simp

private def gridGet (g : List ℕ) (i j : ℕ) : Bool :=
  (g.getD i 0).testBit j

private def nextCell (g : List ℕ) (i j : ℕ) : Bool :=
  let c := (gridGet g i j).toNat
  let n1 := (gridGet g (i + 1) j).toNat
  let n2 := (gridGet g (if i == 0 then 1 else i - 1) j).toNat
  let n3 := (gridGet g i (j + 1)).toNat
  let n4 := (gridGet g i (if j == 0 then 1 else j - 1)).toNat
  (782 : ℕ).testBit (c + 2 * (n1 + n2 + n3 + n4))

private def packRow (f : ℕ → Bool) : ℕ → ℕ
  | 0 => 0
  | k + 1 => packRow f k + if f k then 2 ^ k else 0

private lemma packRow_lt (f : ℕ → Bool) : ∀ n, packRow f n < 2 ^ n
  | 0 => by simp [packRow]
  | k + 1 => by
    unfold packRow
    have ih := packRow_lt f k
    split_ifs <;> rw [pow_succ] <;> omega

private lemma packRow_testBit (f : ℕ → Bool) :
    ∀ n j, (packRow f n).testBit j = if j < n then f j else false
  | 0, j => by simp [packRow]
  | k + 1, j => by
    unfold packRow
    have hlt := packRow_lt f k
    by_cases hfk : f k = true
    · rw [if_pos hfk]
      have hdisj : packRow f k + 2 ^ k = packRow f k ||| 2 ^ k := by
        have h := Nat.two_pow_add_eq_or_of_lt hlt 1
        simp only [mul_one] at h
        rw [Nat.add_comm, Nat.or_comm]
        exact h
      rw [hdisj, Nat.testBit_or, Nat.testBit_two_pow]
      rw [packRow_testBit f k j]
      by_cases hjk : j < k
      · simp [hjk, show j < k + 1 by omega]
        omega
      · by_cases hjeq : j = k
        · subst hjeq; simp [hfk]
        · have hnot : ¬ j < k + 1 := by omega
          simp [hjk, hnot]
          omega
    · rw [if_neg hfk, Nat.add_zero, packRow_testBit f k j]
      by_cases hjk : j < k
      · simp [hjk, show j < k + 1 by omega]
      · by_cases hjeq : j = k
        · subst hjeq
          have hff : f j = false := Bool.eq_false_iff.mpr hfk
          simp [hff]
        · have hnot : ¬ j < k + 1 := by omega
          simp [hjk, hnot]

private def stepGrid (g : List ℕ) : List ℕ :=
  (List.range 32).map (fun i => packRow (nextCell g i) 32)

private def gridAt : ℕ → List ℕ
  | 0 => [1]
  | t + 1 => stepGrid (gridAt t)

private lemma gridAt_eq :
    ∀ t, t ≤ 31 → ∀ i j : ℕ, gridGet (gridAt t) i j = cell 782 t (i : ℤ) (j : ℤ)
  | 0, _, i, j => by
    unfold gridAt gridGet cell
    cases i with
    | zero =>
      cases j with
      | zero => decide
      | succ j =>
        simp only [List.getD_cons_zero, Nat.cast_zero, Nat.cast_succ, true_and]
        have h1 : (1 : ℕ).testBit (j + 1) = false := by
          rw [← pow_zero 2, Nat.testBit_two_pow]
          simp
        rw [h1]
        symm
        simp only [decide_eq_false_iff_not]
        omega
    | succ i =>
      simp only [List.getD_cons_succ, List.getD_nil, Nat.zero_testBit]
      symm
      simp only [decide_eq_false_iff_not, not_and]
      intro h; omega
  | t + 1, ht, i, j => by
    unfold gridAt
    by_cases hi : i < 32
    · by_cases hj : j < 32
      · unfold gridGet stepGrid
        have hlen : ((List.range 32).map (fun i => packRow (nextCell (gridAt t) i) 32)).length = 32 := by simp
        rw [List.getD_eq_getElem _ _ (by omega), List.getElem_map, List.getElem_range]
        rw [packRow_testBit, if_pos hj]
        unfold nextCell cell
        have ih := gridAt_eq t (by omega)
        have h_c := ih i j
        have h_n1 := ih (i + 1) j
        have h_n2 : gridGet (gridAt t) (if i == 0 then 1 else i - 1) j = cell 782 t ((i : ℤ) - 1) (j : ℤ) := by
          rw [cell_sub_one_nat]
          cases i with
          | zero => simpa using ih 1 j
          | succ i => simpa using ih i j
        have h_n3 := ih i (j + 1)
        have h_n4 : gridGet (gridAt t) i (if j == 0 then 1 else j - 1) = cell 782 t (i : ℤ) ((j : ℤ) - 1) := by
          rw [cell_sub_one_nat_right]
          cases j with
          | zero => simpa using ih i 1
          | succ j => simpa using ih i j
        simp only [Nat.cast_add, Nat.cast_one] at h_n1 h_n3
        rw [h_c, h_n1, h_n2, h_n3, h_n4]
      · unfold gridGet stepGrid
        have hlen : ((List.range 32).map (fun i => packRow (nextCell (gridAt t) i) 32)).length = 32 := by simp
        rw [List.getD_eq_getElem _ _ (by omega), List.getElem_map, List.getElem_range]
        rw [packRow_testBit, if_neg hj]
        symm
        apply cell_zero_of_gt
        have : |(i : ℤ)| = (i : ℤ) := abs_of_nonneg (Int.natCast_nonneg i)
        have : |(j : ℤ)| = (j : ℤ) := abs_of_nonneg (Int.natCast_nonneg j)
        omega
    · unfold gridGet stepGrid
      have hlen : ((List.range 32).map (fun i => packRow (nextCell (gridAt t) i) 32)).length = 32 := by simp
      rw [List.getD_eq_default _ _ (by omega), Nat.zero_testBit]
      symm
      apply cell_zero_of_gt
      have : |(i : ℤ)| = (i : ℤ) := abs_of_nonneg (Int.natCast_nonneg i)
      have : |(j : ℤ)| = (j : ℤ) := abs_of_nonneg (Int.natCast_nonneg j)
      omega

private lemma check_26_31 :
    ([26, 27, 28, 29, 30, 31] : List ℕ).all (fun t => !gridGet (gridAt t) 3 2) = true := by
  decide +kernel

theorem OMA.solution : OMA.R_oeis_a284025_R1_H1_R1_H3_R1.H1 := by
  intro t ht1 ht2
  have hmem : t ∈ ([26, 27, 28, 29, 30, 31] : List ℕ) := by
    interval_cases t <;> decide
  have hall := List.all_eq_true.mp check_26_31 t hmem
  have hgrid : gridGet (gridAt t) 3 2 = false := by
    simpa using hall
  simpa using (gridAt_eq t ht2 3 2).symm.trans hgrid
