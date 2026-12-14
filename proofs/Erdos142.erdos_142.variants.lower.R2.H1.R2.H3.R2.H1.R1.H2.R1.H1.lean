import OMAReductions.R_Erdos142_erdos_142_variants_lower_R2_H1_R2_H3_R2_H1_R1_H2_R1
import Mathlib
-- Step Erdos142.erdos_142.variants.lower.R2.H1.R2.H3.R2.H1.R2.H2.R1.H1: hypothesis H1 of reduction Erdos142.erdos_142.variants.lower.R2.H1.R2.H3.R2.H1.R2.H2.R1
-- Credit: @weed1231

open Filter

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R2_H1_R2_H3_R2_H1_R1_H2_R1.H1 := by
  intro C
  have hlog : Tendsto (fun p : ℕ => Real.log (p : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [hlog.eventually_ge_atTop (max C 1)] with p hp
  have hL : 0 < Real.log (p : ℝ) := lt_of_lt_of_le one_pos (le_trans (le_max_right _ _) hp)
  have hC : C ≤ Real.log (p : ℝ) := le_trans (le_max_left _ _) hp
  have hp0 : (0 : ℝ) ≤ (p : ℝ) := Nat.cast_nonneg p
  have hm : 0 < Real.log (p : ℝ) ^ 5 := pow_pos hL _
  rw [div_le_div_iff₀ (pow_pos hL _) hm, pow_succ]
  have h1 : C * (p : ℝ) ≤ Real.log (p : ℝ) * (p : ℝ) := mul_le_mul_of_nonneg_right hC hp0
  nlinarith [mul_le_mul_of_nonneg_right h1 hm.le]
