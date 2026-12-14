import OMAReductions.R_Erdos142_erdos_142_variants_lower_R50_H1_R2_H2_R1

open Filter Real

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R50_H1_R2_H2_R1.H2 := by
  intro C
  have hlog : Tendsto (fun N : ℕ => log (N : ℝ)) atTop atTop :=
    tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hiter := tendsto_log_atTop.comp hlog
  have hpoly := ((isLittleO_pow_exp_atTop (n := C)).const_mul_left ((6 : ℝ) ^ C)).bound
    (show (0 : ℝ) < 1 by norm_num)
  filter_upwards [hlog.eventually_gt_atTop 0, hiter.eventually_ge_atTop 1,
    hiter.eventually hpoly] with N hpos hx hbound
  change 0 < log (N : ℝ) at hpos
  change 1 ≤ log (log (N : ℝ)) at hx
  intro m hm hcap
  have hmpos : 0 < (m : ℝ) := by exact_mod_cast hm
  have hmlog := log_le_log hmpos hcap
  rw [log_pow] at hmlog
  have hmnonneg : 0 ≤ log (m : ℝ) := log_nonneg (by exact_mod_cast (show 1 ≤ m by omega))
  calc
    _ ≤ (6 * log (log (N : ℝ))) ^ C := by
      apply pow_le_pow_left₀ (by linarith) _ C
      push_cast at hmlog
      linarith
    _ ≤ log (N : ℝ) := by
      rw [mul_pow]
      change ‖(6 : ℝ) ^ C * log (log (N : ℝ)) ^ C‖ ≤ 1 * ‖exp (log (log (N : ℝ)))‖ at hbound
      simpa [Real.norm_eq_abs, abs_of_nonneg (show 0 ≤ log (log (N : ℝ)) by linarith),
        abs_of_pos hpos, abs_mul, abs_pow, exp_log hpos] using hbound
