import OMAReductions.R_Erdos142_erdos_142_variants_lower_R3_H2_R4_H2_R2_H1_R1

-- Step Erdos142.erdos_142.variants.lower.R3.H2.R4.H2.R2.H1.R1.H2: hypothesis H2 of reduction Erdos142.erdos_142.variants.lower.R3.H2.R4.H2.R2.H1.R1
-- Credit: @MatEE404
-- H2: for each B, eventually exp(B (1 + m^2)^B) <= 4^(2^m).
-- Proof: (1 + m^2)^B <= 2^B m^(2B) for m >= 1, and m^(2B) / 2^m -> 0, so eventually
-- B (1 + m^2)^B <= 2^m <= 2^m log 4 (log 4 >= 1 since e < 4).

open Filter

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R3_H2_R4_H2_R2_H1_R1.H2 := by
  intro B
  have hK0 : (0 : ℝ) < (B : ℝ) * 2 ^ B + 1 := by positivity
  have ht := tendsto_pow_const_div_const_pow_of_one_lt (2 * B) (by norm_num : (1 : ℝ) < 2)
  filter_upwards [ht.eventually (Iio_mem_nhds (inv_pos.mpr hK0)), eventually_ge_atTop 1]
    with m hm hm1
  have hm0 : (1 : ℝ) ≤ m := by exact_mod_cast hm1
  have h2m : (0 : ℝ) < 2 ^ m := by positivity
  have hm' : (m : ℝ) ^ (2 * B) < ((B : ℝ) * 2 ^ B + 1)⁻¹ * 2 ^ m :=
    (div_lt_iff₀ h2m).mp hm
  have h1 : (m : ℝ) ^ (2 * B) * ((B : ℝ) * 2 ^ B + 1) ≤ 2 ^ m := by
    have := mul_lt_mul_of_pos_right hm' hK0
    have e : ((B : ℝ) * 2 ^ B + 1)⁻¹ * 2 ^ m * ((B : ℝ) * 2 ^ B + 1) = 2 ^ m := by
      field_simp
    linarith
  have h2 : (1 + (m : ℝ) ^ 2) ^ B ≤ 2 ^ B * (m : ℝ) ^ (2 * B) := by
    rw [pow_mul, ← mul_pow]
    exact pow_le_pow_left₀ (by positivity) (by nlinarith) B
  have hl4 : 1 ≤ Real.log 4 := by
    rw [Real.le_log_iff_exp_le (by norm_num)]
    have := Real.exp_one_lt_d9
    linarith
  have h4 : (4 : ℝ) ^ (2 ^ m : ℕ) = Real.exp (Real.log 4 * ((2 ^ m : ℕ) : ℝ)) := by
    rw [← Real.rpow_natCast, Real.rpow_def_of_pos (by norm_num)]
  rw [h4]
  apply Real.exp_le_exp.mpr
  push_cast
  have hmB : (0 : ℝ) ≤ (m : ℝ) ^ (2 * B) := by positivity
  calc (B : ℝ) * (1 + (m : ℝ) ^ 2) ^ B ≤ (B : ℝ) * (2 ^ B * (m : ℝ) ^ (2 * B)) :=
        mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg B)
    _ ≤ (m : ℝ) ^ (2 * B) * ((B : ℝ) * 2 ^ B + 1) := by nlinarith
    _ ≤ 2 ^ m := h1
    _ ≤ Real.log 4 * 2 ^ m := by nlinarith
