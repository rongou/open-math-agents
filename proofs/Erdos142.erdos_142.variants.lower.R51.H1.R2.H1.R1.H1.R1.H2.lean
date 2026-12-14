import OMAReductions.R_Erdos142_erdos_142_variants_lower_R51_H1_R2_H1_R1_H1_R1

open Filter Real

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R51_H1_R2_H1_R1_H1_R1.H2 := by
  intro c ε hc hε m
  have h1 := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero ((m : ℝ) / ε) c hc).comp
    (tendsto_rpow_atTop hε)
  filter_upwards [h1.eventually (eventually_le_nhds one_pos), eventually_ge_atTop (0 : ℝ)]
    with x hx hx0
  have hx' : (x ^ ε) ^ ((m : ℝ) / ε) * Real.exp (-c * x ^ ε) ≤ 1 := hx
  rw [← Real.rpow_mul hx0, mul_div_cancel₀ _ hε.ne', Real.rpow_natCast] at hx'
  rw [mul_comm]
  exact hx'
