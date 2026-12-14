import OMAStatements.S_mo_486723

open OMA.S_mo_486723

theorem OMA.solution : type_of% @OMA.S_mo_486723.main := by
  rintro ⟨η, hη, h⟩
  have hc : ContinuousOn η (Metric.closedBall (0 : ℂ) 1) := hη.continuousOn
  obtain ⟨C, hC⟩ := (isCompact_closedBall (0 : ℂ) 1).exists_bound_of_continuousOn hc
  set M : ℝ := max C 1 + 1 with hM
  have hM1 : 1 < M := by
    have := le_max_right C 1
    linarith
  have hMpos : 0 < M := by linarith
  set r : ℝ := 1 / M with hr
  have hr0 : 0 < r := by positivity
  have hr1 : r < 1 := by
    rw [hr, div_lt_one hMpos]
    exact hM1
  have key := h r hr0 hr1 1 (by simp)
  have hmem : ((r : ℂ) * 1) ∈ Metric.closedBall (0 : ℂ) 1 := by
    rw [Metric.mem_closedBall, dist_zero_right, mul_one, Complex.norm_real,
      Real.norm_eq_abs, abs_of_pos hr0]
    exact hr1.le
  have hb := hC _ hmem
  rw [key, norm_neg, norm_div, norm_one, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos hr0, hr, one_div_one_div] at hb
  have := le_max_left C 1
  linarith
