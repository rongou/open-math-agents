import OMAReductions.R_RiemannZetaMoments_moment_isEquiv_R1

-- Credit: @longvvy

open Filter

theorem OMA.solution : OMA.R_RiemannZetaMoments_moment_isEquiv_R1.H1 := by
  refine ⟨1, zero_lt_one, Filter.EventuallyEq.isEquivalent ?_⟩
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with T hT
  have hn : T ≠ 0 := by linarith
  simp [RiemannZetaMoments.moment, intervalIntegral.integral_const, div_eq_mul_inv, hn]
