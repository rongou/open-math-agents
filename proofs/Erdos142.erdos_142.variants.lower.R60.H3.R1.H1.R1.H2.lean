import OMAReductions.R_Erdos142_erdos_142_variants_lower_R60_H3_R1_H1_R1
import Mathlib.Analysis.SpecificLimits.Normed

open Filter

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R60_H3_R1_H1_R1.H2 := by
  intro C
  have h := (isLittleO_pow_const_const_pow_of_one_lt (R := ℝ) C
    (show (1 : ℝ) < 2 by norm_num)).const_mul_left ((3 + (C : ℝ)) ^ C)
  have hbound := h.def (show (0 : ℝ) < 1 by norm_num)
  apply eventually_atTop.mp
  filter_upwards [hbound, eventually_ge_atTop (1 : ℕ)] with m hm hpos
  have h₁ : (1 : ℝ) ≤ m := by exact_mod_cast hpos
  have h₂ : 3 * (m : ℝ) + C ≤ (3 + (C : ℝ)) * m := by nlinarith
  have h₃ : (3 * (m : ℝ) + C) ^ C ≤ ((3 + (C : ℝ)) * m) ^ C :=
    pow_le_pow_left₀ (by positivity) h₂ _
  rw [mul_pow] at h₃
  rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity), one_mul] at hm
  exact_mod_cast h₃.trans hm
