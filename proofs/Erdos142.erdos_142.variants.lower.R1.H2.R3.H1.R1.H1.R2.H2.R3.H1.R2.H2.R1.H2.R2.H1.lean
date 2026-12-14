import OMAReductions.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R1_H1_R2_H2_R3_H1_R2_H2_R1_H2_R2
import Mathlib

-- Step Erdos142.erdos_142.variants.lower.R1.H2.R3.H1.R1.H1.R2.H2.R3.H1.R2.H2.R1.H1.R2.H1
-- Credit: @journeyseeker29-dotcom

/-! Since `s ≤ N`, `2 + log (N / s) ≥ 2`, so `C (2 + log (N / s)) ^ B ≥ 2 * 2 = 4` and the
hypothesis gives `log N ≥ 4`, i.e. `N ≥ e ^ 4 > 53`. Then `N ≤ 4 ⌊N / 3⌋` and `log 4 ≤ 3 < 4`
give `log N - C (2 + log (N / s)) ^ B ≤ log N - 4 ≤ log ⌊N / 3⌋`. -/

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R1_H1_R2_H2_R3_H1_R2_H2_R1_H2_R2.H1 := by
  intro N s C B hC hB hs hsN h
  have hNpos : (0 : ℝ) < N := by exact_mod_cast (lt_of_lt_of_le hs hsN)
  have hs' : (0 : ℝ) < s := by exact_mod_cast hs
  have hsN' : (s : ℝ) ≤ N := by exact_mod_cast hsN
  have hratio : 1 ≤ (N : ℝ) / s := by rw [le_div_iff₀ hs']; linarith
  have hlog0 : 0 ≤ Real.log ((N : ℝ) / s) := Real.log_nonneg hratio
  have hbase : (1 : ℝ) ≤ 2 + Real.log ((N : ℝ) / s) := by linarith
  have hpow : (2 : ℝ) ≤ (2 + Real.log ((N : ℝ) / s)) ^ B := by
    calc (2 : ℝ) ≤ (2 + Real.log ((N : ℝ) / s)) ^ 1 := by rw [pow_one]; linarith
      _ ≤ (2 + Real.log ((N : ℝ) / s)) ^ B := pow_le_pow_right₀ hbase hB
  have hX : 4 ≤ C * (2 + Real.log ((N : ℝ) / s)) ^ B := by nlinarith
  have hlogN : 4 ≤ Real.log N := le_trans hX h
  have hexp : Real.exp 4 ≤ N := by
    calc Real.exp 4 ≤ Real.exp (Real.log N) := Real.exp_le_exp.mpr hlogN
      _ = N := Real.exp_log hNpos
  have he1 := Real.exp_one_gt_d9
  have he4 : Real.exp 4 = Real.exp 1 ^ 4 := by rw [← Real.exp_nat_mul]; norm_num
  have h2 : (7.29 : ℝ) < Real.exp 1 ^ 2 := by nlinarith
  have h53 : (53 : ℝ) < Real.exp 1 ^ 4 := by nlinarith
  have hN48r : (48 : ℝ) ≤ N := by linarith
  have hN48 : 48 ≤ N := by exact_mod_cast hN48r
  refine ⟨hN48, ?_⟩
  have hm : (0 : ℝ) < ((N / 3 : ℕ) : ℝ) := by
    have : 0 < N / 3 := by omega
    exact_mod_cast this
  have h4m : (N : ℝ) ≤ 4 * ((N / 3 : ℕ) : ℝ) := by
    have : N ≤ 4 * (N / 3) := by omega
    exact_mod_cast this
  have hle : Real.log N ≤ Real.log 4 + Real.log ((N / 3 : ℕ) : ℝ) := by
    rw [← Real.log_mul (by norm_num) hm.ne']
    exact Real.log_le_log hNpos h4m
  have hl4 : Real.log 4 ≤ 3 := by
    have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 4 by norm_num)
    linarith
  linarith
