import OMAReductions.R_oeis_a389835_R1

open OMA.S_oeis_a389835 in
theorem OMA.solution : OMA.R_oeis_a389835_R1.H1 := by
  change 0 < (4366 : ℕ) ∧ (4366 : ℝ) < (wt (Nat.fib 4366) : ℝ) * Real.exp 1
  have hweight : wt (Nat.fib 4366) = 1611 := by
    rw [← Nat.fastFib_eq]
    decide +kernel
  rw [hweight]
  refine ⟨by decide, ?_⟩
  norm_num only [Nat.cast_ofNat]
  calc
    (4366 : ℝ) < 1611 * 2.7182818283 := by norm_num
    _ < 1611 * Real.exp 1 := mul_lt_mul_of_pos_left Real.exp_one_gt_d9 (by norm_num)
