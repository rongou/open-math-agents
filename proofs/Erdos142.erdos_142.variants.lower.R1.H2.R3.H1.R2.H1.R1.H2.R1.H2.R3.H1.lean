import OMAReductions.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R2_H1_R1_H2_R1_H2_R3
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R2_H1_R1_H2_R1_H2_R3.H1 := by
  unfold OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R2_H1_R1_H2_R1_H2_R3.H1
  intro N s K A hK hA hs hsN hlog
  have hN : (0 : ℝ) < N := by exact_mod_cast (lt_of_lt_of_le hs hsN)
  have hsR : (0 : ℝ) < s := by exact_mod_cast hs
  have hsNR : (s : ℝ) ≤ N := by exact_mod_cast hsN
  set L := Real.log (3 / ((s : ℝ) / (N : ℝ))) with hL
  have h3 : (3 : ℝ) ≤ 3 / ((s : ℝ) / (N : ℝ)) := by
    rw [div_div_eq_mul_div, le_div_iff₀ hsR]
    nlinarith
  have hlog3 : 1 < Real.log 3 := by
    rw [Real.lt_log_iff_exp_lt (by norm_num)]
    have := Real.exp_one_lt_d9
    linarith
  have hL1 : Real.log 3 ≤ L := Real.log_le_log (by norm_num) h3
  have hLA : L ≤ L ^ A := by
    have := Real.rpow_le_rpow_of_exponent_le (by linarith : (1 : ℝ) ≤ L) hA
    rwa [Real.rpow_one] at this
  have hLApos : 0 ≤ L ^ A := le_trans (by linarith) hLA
  have hT : 4 * Real.log 3 ≤ K * L ^ A := by
    nlinarith [mul_le_mul_of_nonneg_right hK hLApos]
  have hlog2 : Real.log 2 < 1 := by
    have := Real.log_two_lt_d9
    linarith
  have h162 : Real.log 162 = 4 * Real.log 3 + Real.log 2 := by
    rw [show (162 : ℝ) = 3 ^ 4 * 2 by norm_num, Real.log_mul (by norm_num) (by norm_num),
      Real.log_pow]
    norm_num
  have hN162 : (162 : ℝ) < N := by
    rw [← Real.log_lt_log_iff (by norm_num) hN]
    linarith
  have hN162' : 162 < N := by exact_mod_cast hN162
  refine ⟨by omega, ?_⟩
  have hexp : Real.exp (-K * L ^ A) ≤ 1 / 81 := by
    have h81 : Real.exp (-(4 * Real.log 3)) = 1 / 81 := by
      have h4 : 4 * Real.log 3 = Real.log (3 ^ 4) := by
        rw [Real.log_pow]
        norm_num
      rw [Real.exp_neg, h4, Real.exp_log (by norm_num)]
      norm_num
    rw [← h81]
    apply Real.exp_le_exp.mpr
    linarith
  have hq : (N : ℝ) - 4 ≤ 3 * (((N - 2) / 3 : ℕ) : ℝ) := by
    have h : N ≤ 3 * ((N - 2) / 3) + 4 := by omega
    have h' : (N : ℝ) ≤ 3 * (((N - 2) / 3 : ℕ) : ℝ) + 4 := by exact_mod_cast h
    linarith
  calc (N : ℝ) * Real.exp (-K * L ^ A) ≤ (N : ℝ) * (1 / 81) :=
        mul_le_mul_of_nonneg_left hexp hN.le
    _ ≤ (((N - 2) / 3 : ℕ) : ℝ) := by linarith
