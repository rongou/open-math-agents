import OMAReductions.R_oeis_a064097_R1_H2_R1_H2_R1

-- Step oeis-a064097.R1.H2.R1.H2.R1.H2
-- Credit: @shingokmg
-- Method: a(2) = 1 and a(3) = 2 from the recursion; compare with log 2 > 0.69 and log 3 > 1.

open Real in
theorem OMA.solution : OMA.R_oeis_a064097_R1_H2_R1_H2_R1.H2 := by
  intro a h1 hp _ p hpr hp3
  have h2 : a 2 = 1 := by rw [hp 2 Nat.prime_two]; simp [h1]
  have h3 : a 3 = 2 := by rw [hp 3 Nat.prime_three]; simp [h2]
  have hp2 := hpr.two_le
  interval_cases p
  · rw [h2]
    have := Real.log_two_gt_d9
    push_cast; linarith
  · rw [h3]
    have : (1 : ℝ) < Real.log 3 := by
      rw [Real.lt_log_iff_exp_lt (by norm_num)]
      have := Real.exp_one_lt_d9
      linarith
    push_cast; linarith
