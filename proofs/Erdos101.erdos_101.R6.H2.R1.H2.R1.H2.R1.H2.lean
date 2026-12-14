import OMAReductions.R_Erdos101_erdos_101_R6_H2_R1_H2_R1_H2_R1

-- Step Erdos101.erdos_101.R3.H2.R5.H2.R1.H2.R1.H2.R1.H2: hypothesis H2 of reduction Erdos101.erdos_101.R3.H2.R5.H2.R1.H2.R1.H2.R1
-- Credit: @josusanmartin
-- Once n exceeds K / c ^ 2 the quartic term dominates.

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R6_H2_R1_H2_R1_H2_R1.H2 := by
  intro K c hK hc
  obtain ⟨N, hN⟩ := exists_nat_gt (K / c ^ 2)
  refine ⟨N + 1, fun n hn => ?_⟩
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hnN : (N : ℝ) < n := by exact_mod_cast (by omega : N < n)
  have hc2 : 0 < c ^ 2 := by positivity
  have h1 : K < (n : ℝ) * c ^ 2 := (div_lt_iff₀ hc2).mp (hN.trans hnN)
  have hn3 : (0 : ℝ) < (n : ℝ) ^ 3 := by positivity
  nlinarith [mul_lt_mul_of_pos_right h1 hn3]
