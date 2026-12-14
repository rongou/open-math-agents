import OMAReductions.R_Erdos142_erdos_142_variants_lower_R50_H2_R1_H1_R2
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

open Filter Real

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R50_H2_R1_H1_R2.H2 := by
  intro C
  have hlog : Tendsto (fun N : ℕ => log (N : ℝ)) atTop atTop :=
    tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hloglog := tendsto_log_atTop.comp hlog
  have hbound := (isLittleO_pow_exp_pos_mul_atTop C (b := 1) one_pos).bound
    (show 0 < ((6 : ℝ) ^ C)⁻¹ by positivity)
  filter_upwards [hloglog.eventually hbound, hloglog.eventually_ge_atTop 1,
    hlog.eventually_gt_atTop 0, eventually_ge_atTop (1 : ℕ)] with N hpow hlarge hlogpos hN
  change 1 ≤ log (log (N : ℝ)) at hlarge
  change 0 < log (N : ℝ) at hlogpos
  change ‖log (log (N : ℝ)) ^ C‖ ≤ _ * ‖exp (1 * log (log (N : ℝ)))‖ at hpow
  rw [one_mul, exp_log hlogpos, Real.norm_eq_abs, abs_of_nonneg (pow_nonneg (by linarith) C),
    Real.norm_eq_abs, abs_of_pos hlogpos, ← div_eq_inv_mul] at hpow
  intro q hq hqle
  have hqpos : 0 < (q : ℝ) := by exact_mod_cast hq
  have hqlog := log_le_log hqpos hqle
  rw [log_pow] at hqlog
  have hqone : 1 ≤ (q : ℝ) := by exact_mod_cast hq
  apply (le_log_iff_exp_le (by exact_mod_cast (show 0 < N by omega))).mp
  calc
    (2 + log q) ^ C ≤ (6 * log (log (N : ℝ))) ^ C :=
      pow_le_pow_left₀ (by linarith [log_nonneg hqone]) (by push_cast at hqlog; linarith) C
    _ ≤ log (N : ℝ) := by
      rw [mul_pow, mul_comm]
      exact (le_div_iff₀ (by positivity)).mp hpow
