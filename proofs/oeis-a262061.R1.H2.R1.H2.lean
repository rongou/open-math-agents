import OMAReductions.R_oeis_a262061_R1_H2_R1

-- Step oeis-a262061.R1.H2.R1.H2: hypothesis H2 of reduction oeis-a262061.R1.H2.R1
-- Credit: @MatEE404
-- H2 := Euler's bound (1 + 1/n)^n < e for every n >= 1.
-- Proof: 1 + x < exp x for x = 1/n > 0, so (1 + 1/n)^n < exp(1/n)^n = exp(n * (1/n)) = exp 1.

theorem OMA.solution : OMA.R_oeis_a262061_R1_H2_R1.H2 := by
  intro n hn
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hx : (1 / (n : ℝ)) ≠ 0 := by positivity
  have h1 : 1 + 1 / (n : ℝ) < Real.exp (1 / n) := by
    have := Real.add_one_lt_exp hx
    linarith
  have h0 : (0 : ℝ) ≤ 1 + 1 / (n : ℝ) := by positivity
  have hne : n ≠ 0 := by omega
  calc (1 + 1 / (n : ℝ)) ^ n < Real.exp (1 / n) ^ n := pow_lt_pow_left₀ h1 h0 hne
    _ = Real.exp 1 := by
      rw [← Real.exp_nat_mul]
      congr 1
      field_simp
