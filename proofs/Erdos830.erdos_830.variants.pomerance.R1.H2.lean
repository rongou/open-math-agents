import OMAReductions.R_Erdos830_erdos_830_variants_pomerance_R1

open Real Filter in
theorem OMA.solution : OMA.R_Erdos830_erdos_830_variants_pomerance_R1.H2 := fun o ho => by
  filter_upwards [ho.bound (show (0 : ℝ) < 1 / 4 by norm_num), tendsto_log_atTop.eventually (eventually_ge_atTop 4096), (tendsto_log_atTop.comp (tendsto_log_atTop.comp tendsto_log_atTop)).eventually (eventually_ge_atTop 1), eventually_ge_atTop 0] with x h1 h2 h3 h4
  simp only [Pi.one_apply, norm_one, mul_one, norm_eq_abs, Function.comp] at h1 h3
  have hc : nthRoot 3 (log x) ^ 3 = log x := pow_nthRoot _ (.inr (by decide))
  have : 0 < nthRoot 3 (log x) := by
    by_contra h
    nlinarith [Odd.pow_nonpos (by decide : Odd 3) (not_lt.1 h)]
  have c16 : 16 ≤ nthRoot 3 (log x) := by
    by_contra h
    nlinarith [mul_pos this this]
  have : 4 * nthRoot 3 (log x) ≤ √(log x * log (log (log x))) := le_sqrt_of_sq_le (by nlinarith [mul_le_mul_of_nonneg_left c16 (sq_nonneg (nthRoot 3 (log x))), mul_le_mul_of_nonneg_left h3 (by linarith : 0 ≤ log x)])
  exact mul_le_mul_of_nonneg_left (exp_le_exp.2 (by nlinarith [abs_le.1 h1, mul_nonneg (by linarith [(abs_le.1 h1).1] : 0 ≤ o x + 1 / 4) (sqrt_nonneg (log x * log (log (log x))))])) h4
