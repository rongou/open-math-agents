import OMAReductions.R_Erdos142_erdos_142_variants_lower_R40_H3_R3_H2_R2_H1_R1

-- Step Erdos142.erdos_142.variants.lower.R40.H3.R3.H2.R2.H1.R1.H2: hypothesis H2 of reduction Erdos142.erdos_142.variants.lower.R40.H3.R3.H2.R2.H1.R1
-- Credit: @MatEE404
-- H2 := exp(-c (log 4^j)^eps) * j^3 <= 1 for all large j (c, eps > 0).
-- Proof: log 4^j = j log 4; log j = o(j^eps) gives 3 log j <= c (j log 4)^eps eventually,
-- and j^3 = exp(3 log j).

open Filter Asymptotics

lemma stretched_exp_mul_pow_le_one (L c ε : ℝ) (hL : 0 < L) (hc : 0 < c) (hε : 0 < ε) (m : ℕ) :
    ∀ᶠ j : ℕ in atTop, Real.exp (-c * ((j : ℝ) * L) ^ ε) * (j : ℝ) ^ m ≤ 1 := by
  have hK : 0 < c * L ^ ε / (m + 1) := by positivity
  have h1 := (isLittleO_log_rpow_atTop hε).bound hK
  have h2 := tendsto_natCast_atTop_atTop.eventually h1
  filter_upwards [h2, eventually_ge_atTop 1] with j hj hj1
  have hj1r : (1 : ℝ) ≤ j := by exact_mod_cast hj1
  have hjpos : (0 : ℝ) < j := by linarith
  have hlog : 0 ≤ Real.log j := Real.log_nonneg hj1r
  have hpow : 0 ≤ (j : ℝ) ^ ε := Real.rpow_nonneg hjpos.le ε
  rw [Real.norm_of_nonneg hlog, Real.norm_of_nonneg hpow] at hj
  have hmul : ((j : ℝ) * L) ^ ε = (j : ℝ) ^ ε * L ^ ε := Real.mul_rpow hjpos.le hL.le
  have key : (m : ℝ) * Real.log j ≤ c * ((j : ℝ) * L) ^ ε := by
    rw [hmul]
    calc (m : ℝ) * Real.log j ≤ (m + 1) * Real.log j := by nlinarith
      _ ≤ (m + 1) * (c * L ^ ε / (m + 1) * (j : ℝ) ^ ε) := by
          apply mul_le_mul_of_nonneg_left hj; positivity
      _ = c * ((j : ℝ) ^ ε * L ^ ε) := by field_simp
  have hjm : (j : ℝ) ^ m = Real.exp (m * Real.log j) := by
    rw [← Real.log_pow, Real.exp_log (by positivity)]
  rw [hjm, ← Real.exp_add]
  calc Real.exp (-c * ((j : ℝ) * L) ^ ε + m * Real.log j) ≤ Real.exp 0 :=
        Real.exp_le_exp.mpr (by linarith)
    _ = 1 := Real.exp_zero

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R40_H3_R3_H2_R2_H1_R1.H2 := by
  intro c ε hc hε
  filter_upwards [stretched_exp_mul_pow_le_one (Real.log 4) c ε (Real.log_pos (by norm_num)) hc hε 3] with j hj
  rw [Real.log_pow]
  exact hj
