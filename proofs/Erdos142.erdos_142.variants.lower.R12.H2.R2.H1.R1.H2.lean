import OMAReductions.R_Erdos142_erdos_142_variants_lower_R12_H2_R2_H1_R1

open Filter Real

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R12_H2_R2_H1_R1.H2 := by
  intro C
  have hlim : Tendsto (fun N : ℕ => log (log (N : ℝ))) atTop atTop :=
    tendsto_log_atTop.comp (tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
  have hbound := ((isLittleO_pow_exp_atTop (n := C)).const_mul_left
    ((C : ℝ) * 5 ^ C)).bound (show (0 : ℝ) < 1 by norm_num)
  filter_upwards [hlim.eventually hbound, hlim.eventually_ge_atTop 1,
    eventually_gt_atTop (1 : ℕ)] with N h hlarge hN
  intro r hr hrmax
  let x := log (log (N : ℝ))
  have hx : 1 ≤ x := hlarge
  have hlog : 0 < log (N : ℝ) := log_pos (by exact_mod_cast hN)
  have hrlog := log_le_log (show 0 < (r : ℝ) by exact_mod_cast hr) hrmax
  rw [log_pow] at hrlog
  have hbase : 1 + log (r : ℝ) ≤ 5 * x := by
    change log (r : ℝ) ≤ (4 : ℝ) * x at hrlog
    linarith
  have hnonneg : 0 ≤ log (r : ℝ) := log_nonneg (by exact_mod_cast hr)
  change ‖((C : ℝ) * 5 ^ C) * x ^ C‖ ≤ 1 * ‖exp x‖ at h
  have hx0 : 0 ≤ x := by linarith
  rw [Real.norm_eq_abs, abs_of_nonneg (by positivity), Real.norm_eq_abs,
    abs_of_pos (exp_pos x), one_mul] at h
  calc
    _ ≤ (C : ℝ) * (5 * x) ^ C := by gcongr
    _ = ((C : ℝ) * 5 ^ C) * x ^ C := by rw [mul_pow, mul_assoc]
    _ ≤ exp x := h
    _ = _ := exp_log hlog
