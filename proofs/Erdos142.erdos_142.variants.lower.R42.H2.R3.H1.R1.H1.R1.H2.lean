import OMAReductions.R_Erdos142_erdos_142_variants_lower_R42_H2_R3_H1_R1_H1_R1

-- Step Erdos142.erdos_142.variants.lower.R42.H2.R3.H1.R1.H1.R1.H2: hypothesis H2 of reduction Erdos142.erdos_142.variants.lower.R42.H2.R3.H1.R1.H1.R1
-- Credit: @MatEE404
-- H2: sum_n 1/((n+2) log^2 (n+2)) converges.
-- Proof: Cauchy condensation (summable_condensed_iff_of_eventually_nonneg) for g m = 1/(m log^2 m),
-- which is decreasing for m >= 2: 2^k g(2^k) = 1/(k^2 log^2 2) is summable; then shift by 2.

open Real

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R42_H2_R3_H1_R1_H1_R1.H2 := by
  set g : ℕ → ℝ := fun m => 1 / ((m : ℝ) * Real.log m ^ 2) with hg
  have hl2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hcond : Summable (fun k : ℕ => (2 : ℝ) ^ k * g (2 ^ k)) := by
    have hs : Summable (fun k : ℕ => (1 / Real.log 2 ^ 2) * (1 / (k : ℝ) ^ 2)) :=
      (Real.summable_one_div_nat_pow.mpr (by norm_num : 1 < 2)).mul_left _
    refine hs.congr (fun k => ?_)
    simp only [hg]
    push_cast
    rw [Real.log_pow]
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · simp
    · have hk' : (k : ℝ) ≠ 0 := by positivity
      field_simp
  have hgs : Summable g := by
    rw [← summable_condensed_iff_of_eventually_nonneg]
    · exact hcond
    · filter_upwards with m
      simp only [hg, Pi.zero_apply]
      positivity
    · filter_upwards [Filter.eventually_ge_atTop 2] with k hk
      simp only [hg]
      have hk1 : (1 : ℝ) < k := by exact_mod_cast hk
      have hk0 : (0 : ℝ) < k := by linarith
      have hlk : 0 < Real.log k := Real.log_pos hk1
      apply one_div_le_one_div_of_le
      · positivity
      · have h1 : (k : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by push_cast; linarith
        have hl : Real.log k ≤ Real.log ((k + 1 : ℕ) : ℝ) := Real.log_le_log hk0 h1
        exact mul_le_mul h1 (pow_le_pow_left₀ hlk.le hl 2) (by positivity) (by positivity)
  have h2 := (summable_nat_add_iff 2).mpr hgs
  refine h2.congr (fun n => ?_)
  simp only [hg]
  push_cast
  rfl
