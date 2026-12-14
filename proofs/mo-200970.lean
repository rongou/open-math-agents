import OMAStatements.S_mo_200970

open OMA.S_mo_200970 Finset

theorem OMA.solution : type_of% @OMA.S_mo_200970.main := by
  classical
  intro ι _ _ w z W A a b
  let P (i j : ι) := if a+z i ≤ b+z j then w i*w j else 0
  have T : (∑ i, ∑ j, (P i j + P j i)) = 2*win w z a b := by
    simp only [sum_add_distrib, two_mul, win, P]
    congr 1
    rw [sum_comm]
  have O : (∑ i, ∑ j, w i*w j) = 1 := by
    simp_rw [← mul_sum, A, mul_one]; exact A
  by_cases h : a ≤ b
  · have B (i j : ι) : w i*w j ≤ P i j + P j i := by
      dsimp [P]
      split_ifs <;> nlinarith [W i, W j]
    have H := sum_le_sum (s := univ) fun i _ =>
      sum_le_sum (s := univ) fun j _ => B i j
    rw [T,O] at H
    exact iff_of_true (by linarith) h
  · have B (i j : ι) : P i j + P j i ≤ w i*w j := by
      dsimp [P]
      split_ifs <;> nlinarith [W i, W j]
    have S (i : ι) : (∑ j, (P i j + P j i)) < ∑ j, w i*w j := by
      apply sum_lt_sum (fun j _ => B i j)
      refine ⟨i, mem_univ _, ?_⟩
      simp [P, h, mul_pos (W i) (W i)]
    have H := sum_lt_sum_of_nonempty univ_nonempty
      (fun i _ => S i)
    rw [T,O] at H
    exact iff_of_false (by linarith) h

