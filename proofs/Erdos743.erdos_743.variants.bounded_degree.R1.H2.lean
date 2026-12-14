import OMAReductions.R_Erdos743_erdos_743_variants_bounded_degree_R1

/-! Scale the little-o estimate for log directly by the degree bound. -/
open Filter in
theorem OMA.solution : OMA.R_Erdos743_erdos_743_variants_bounded_degree_R1.H2 := by
  intro c hc d
  have h := (Real.isLittleO_log_id_atTop.const_mul_left (d : ℝ)).def hc
  filter_upwards [tendsto_natCast_atTop_atTop.eventually h, eventually_gt_atTop 1] with n hn hn₁
  have hl := Real.log_pos (show 1 < (n : ℝ) by exact_mod_cast hn₁)
  apply (le_div_iff₀ hl).2
  simpa [Real.norm_eq_abs, abs_of_pos hl] using hn
