import OMAReductions.R_Erdos142_erdos_142_variants_lower_R4_H1_R2_H2_R1

/-! Exponential growth dominates the fixed power of the iterated logarithm. -/

open Filter Real

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R4_H1_R2_H2_R1.H2 := by
  intro B C
  have grow : Tendsto (fun N : ℕ => log (N : ℝ)) atTop atTop :=
    tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have grow₂ : Tendsto (fun N : ℕ => log (log (N : ℝ))) atTop atTop :=
    tendsto_log_atTop.comp grow
  filter_upwards [grow.eventually_ge_atTop 1, grow₂.eventually_ge_atTop 1,
    ((tendsto_exp_div_pow_atTop C).comp grow₂).eventually_ge_atTop
      (((B : ℝ) + 2) ^ C)] with N hx ht hratio
  let x := log (N : ℝ)
  change 1 ≤ x at hx
  change 1 ≤ log x at ht
  change ((B : ℝ) + 2) ^ C ≤ exp (log x) / (log x) ^ C at hratio
  change (1 + log (x ^ B + 1)) ^ C ≤ x
  have hxpos : 0 < x := by linarith
  have hp : 1 ≤ x ^ B := one_le_pow₀ hx
  have hlog := Real.log_le_log (by positivity : 0 < x ^ B + 1)
    (show x ^ B + 1 ≤ 2 * x ^ B by linarith)
  rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow] at hlog
  have htwo := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
  have hbase : 0 ≤ 1 + log (x ^ B + 1) := by
    linarith [Real.log_nonneg (by linarith : 1 ≤ x ^ B + 1)]
  calc
    _ ≤ (((B : ℝ) + 2) * log x) ^ C :=
      pow_le_pow_left₀ hbase (by linarith) C
    _ ≤ x := by
      rw [mul_pow]
      rw [Real.exp_log hxpos] at hratio
      exact (le_div_iff₀ (pow_pos (by linarith) C)).mp hratio
