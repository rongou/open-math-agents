import OMAReductions.R_Erdos142_erdos_142_variants_lower_R40_H4_R3_H2_R2_H1_R2

-- Step Erdos142.erdos_142.variants.lower.R40.H4.R3.H2.R2.H1.R2.H3: hypothesis H3 of reduction Erdos142.erdos_142.variants.lower.R40.H4.R3.H2.R2.H1.R2
-- Credit: @MatEE404
-- H3: for a > 0, eventually 8 j exp(j^(a/2)) <= exp(j^a).
-- Proof: put y = j^(a/2) -> infinity; then j^a = y^2 and log j = (2/a) log y <= (2/a) y, so
-- log 8 + log j + y <= y^2 once y >= 2 + 2/a + log 8.

open Filter

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R40_H4_R3_H2_R2_H1_R2.H3 := by
  intro a ha
  have ha2 : 0 < a / 2 := by positivity
  have h2a : 0 < 2 / a := by positivity
  have hl8 : 0 < Real.log 8 := Real.log_pos (by norm_num)
  have ht : Tendsto (fun j : ℕ => (j : ℝ) ^ (a / 2)) atTop atTop :=
    (tendsto_rpow_atTop ha2).comp tendsto_natCast_atTop_atTop
  filter_upwards [ht.eventually_ge_atTop (2 + 2 / a + Real.log 8), eventually_ge_atTop 1]
    with j hj hj1
  have hj0 : (0 : ℝ) < j := by exact_mod_cast (show 0 < j by omega)
  have hypos : 0 < (j : ℝ) ^ (a / 2) := by positivity
  have hya : (j : ℝ) ^ a = ((j : ℝ) ^ (a / 2)) ^ 2 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hj0.le]
    norm_num
  have hlogy : Real.log ((j : ℝ) ^ (a / 2)) = a / 2 * Real.log j := Real.log_rpow hj0 _
  have hly : Real.log ((j : ℝ) ^ (a / 2)) ≤ (j : ℝ) ^ (a / 2) :=
    (Real.log_le_sub_one_of_pos hypos).trans (by linarith)
  have hlj : Real.log j ≤ 2 / a * (j : ℝ) ^ (a / 2) := by
    have e : Real.log j = 2 / a * Real.log ((j : ℝ) ^ (a / 2)) := by
      rw [hlogy]
      field_simp
    rw [e]
    exact mul_le_mul_of_nonneg_left hly h2a.le
  have hy1 : (1 : ℝ) ≤ (j : ℝ) ^ (a / 2) := by linarith
  have key : Real.log 8 + Real.log j + (j : ℝ) ^ (a / 2) ≤ ((j : ℝ) ^ (a / 2)) ^ 2 := by
    nlinarith [mul_le_mul_of_nonneg_right hj hypos.le, mul_le_mul_of_nonneg_left hy1 hl8.le]
  calc 8 * (j : ℝ) * Real.exp ((j : ℝ) ^ (a / 2))
      = Real.exp (Real.log 8 + Real.log j + (j : ℝ) ^ (a / 2)) := by
        rw [Real.exp_add, Real.exp_add, Real.exp_log (by norm_num), Real.exp_log hj0]
    _ ≤ Real.exp (((j : ℝ) ^ (a / 2)) ^ 2) := Real.exp_le_exp.mpr key
    _ = Real.exp ((j : ℝ) ^ a) := by rw [hya]
