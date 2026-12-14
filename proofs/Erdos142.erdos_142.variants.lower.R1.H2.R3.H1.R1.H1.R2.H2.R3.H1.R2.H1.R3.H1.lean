import OMAReductions.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R1_H1_R2_H2_R3_H1_R2_H1_R3
import Mathlib.Analysis.Complex.ExponentialBounds

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R1_H1_R2_H2_R3_H1_R2_H1_R3.H1 := by
  intro N s C B hC hB hs hsN hlog
  have hsR : (0 : ℝ) < (s : ℝ) := by exact_mod_cast hs
  have hNpos : 0 < N := lt_of_lt_of_le hs hsN
  have hNR : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hNpos
  have hsNR : (s : ℝ) ≤ (N : ℝ) := by exact_mod_cast hsN
  have h1 : (1 : ℝ) ≤ (N : ℝ) / (s : ℝ) := by
    rw [le_div_iff₀ hsR]; linarith
  have hL : 0 ≤ Real.log ((N : ℝ) / (s : ℝ)) := Real.log_nonneg h1
  have hpow : (2 : ℝ) ≤ (2 + Real.log ((N : ℝ) / (s : ℝ))) ^ B := by
    have h2 : (2 : ℝ) ≤ (2 : ℝ) ^ B := le_self_pow₀ (by norm_num) (by omega)
    have h3 : (2 : ℝ) ^ B ≤ (2 + Real.log ((N : ℝ) / (s : ℝ))) ^ B :=
      pow_le_pow_left₀ (by norm_num) (by linarith) B
    linarith
  have hX : 6 ≤ C * (2 + Real.log ((N : ℝ) / (s : ℝ))) ^ B := by
    have := mul_le_mul hC hpow (by norm_num) (by linarith)
    linarith
  have hlogN : 6 ≤ Real.log (N : ℝ) := le_trans hX hlog
  have hl2 : Real.log 2 < 0.7 := lt_trans Real.log_two_lt_d9 (by norm_num)
  have hlog128 : Real.log (128 : ℝ) = 7 * Real.log 2 := by
    rw [show (128 : ℝ) = 2 ^ 7 by norm_num, Real.log_pow] <;> norm_num
  have h128 : (128 : ℝ) < (N : ℝ) := by
    have : Real.log (128 : ℝ) < Real.log (N : ℝ) := by rw [hlog128]; linarith
    exact (Real.log_lt_log_iff (by norm_num) hNR).mp this
  have hN128 : 128 ≤ N := by
    have : (128 : ℕ) < N := by exact_mod_cast h128
    omega
  refine ⟨hN128, ?_⟩
  have hq : N ≤ 8 * (N / 4) := by omega
  have hqR : (N : ℝ) ≤ 8 * ((N / 4 : ℕ) : ℝ) := by exact_mod_cast hq
  have hqpos : (0 : ℝ) < ((N / 4 : ℕ) : ℝ) := by
    have : 0 < N / 4 := by omega
    exact_mod_cast this
  have hlog8 : Real.log (8 : ℝ) = 3 * Real.log 2 := by
    rw [show (8 : ℝ) = 2 ^ 3 by norm_num, Real.log_pow] <;> norm_num
  have hle : Real.log (N : ℝ) ≤ Real.log (8 * ((N / 4 : ℕ) : ℝ)) := Real.log_le_log hNR hqR
  rw [Real.log_mul (by norm_num) (ne_of_gt hqpos), hlog8] at hle
  linarith
