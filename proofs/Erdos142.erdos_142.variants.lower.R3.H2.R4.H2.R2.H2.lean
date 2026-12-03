import OMAReductions.R_Erdos142_erdos_142_variants_lower_R3_H2_R4_H2_R2

-- Step Erdos142.erdos_142.variants.lower.R3.H2.R4.H2.R2.H2: hypothesis H2 of reduction Erdos142.erdos_142.variants.lower.R3.H2.R4.H2.R2
-- Credit: @dogaozden

namespace ODStep_Erdos142_erdos_142_variants_lower_R3_H2_R4_H2_R2_H2

open EuclideanGeometry 
open scoped BigOperators Classical


theorem leaf : OMA.R_Erdos142_erdos_142_variants_lower_R3_H2_R4_H2_R2.H2 := by
  unfold OMA.R_Erdos142_erdos_142_variants_lower_R3_H2_R4_H2_R2.H2
  intro C c η hC hc hη
  have hK : Filter.Tendsto (fun m : ℕ => ((m:ℝ)) ^ η) Filter.atTop Filter.atTop :=
    (tendsto_rpow_atTop hη).comp tendsto_natCast_atTop_atTop
  filter_upwards [hK.eventually_ge_atTop ((Real.log 4 + |Real.log C| + 1) / c),
    Filter.eventually_ge_atTop 1] with m hm hm1
  have hm1' : (1:ℝ) ≤ m := by exact_mod_cast hm1
  have hpos : (0:ℝ) < m := by linarith
  have hsplit : (m:ℝ) ^ (1 + η) = m * (m:ℝ) ^ η := by rw [Real.rpow_add hpos, Real.rpow_one]
  have h1 : Real.log 4 + |Real.log C| + 1 ≤ c * (m:ℝ) ^ η := (div_le_iff₀' hc).mp hm
  have h2 : Real.log C ≤ |Real.log C| := le_abs_self _
  have h3 : 0 ≤ |Real.log C| := abs_nonneg _
  have hkey : (m:ℝ) * Real.log 4 + Real.log C ≤ c * (m:ℝ) ^ (1 + η) := by
    rw [hsplit]
    nlinarith [mul_le_mul_of_nonneg_left h1 hpos.le, mul_nonneg (sub_nonneg.mpr hm1') h3]
  have hexp : C * Real.exp (-c * (m:ℝ) ^ (1 + η)) ≤ ((4:ℝ) ^ m)⁻¹ := by
    have e4 : ((4:ℝ) ^ m)⁻¹ = Real.exp (-((m:ℝ) * Real.log 4)) := by
      rw [Real.exp_neg, Real.exp_nat_mul, Real.exp_log (by norm_num)]
    rw [e4]
    conv_lhs => rw [← Real.exp_log hC]
    rw [← Real.exp_add, Real.exp_le_exp]
    linarith
  calc (2:ℝ) ^ m * (C * Real.exp (-c * (m:ℝ) ^ (1 + η))) ≤ (2:ℝ) ^ m * ((4:ℝ) ^ m)⁻¹ := by gcongr
    _ = (1 / 2 : ℝ) ^ m := by
      rw [show (4:ℝ) = 2 * 2 by norm_num, mul_pow, mul_inv, ← mul_assoc,
        mul_inv_cancel₀ (by positivity), one_mul, one_div, inv_pow]

end ODStep_Erdos142_erdos_142_variants_lower_R3_H2_R4_H2_R2_H2

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R3_H2_R4_H2_R2.H2 := ODStep_Erdos142_erdos_142_variants_lower_R3_H2_R4_H2_R2_H2.leaf
