import OMAReductions.R_Erdos142_erdos_142_variants_lower_R99_H1_R1_H1_R1
import Mathlib

/-! Compare the weighted sum above the square root with the integral of the reciprocal. -/

open Filter Finset Real

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R99_H1_R1_H1_R1.H3 := by
  intro C
  have hlog : Tendsto (fun p : ℕ => log (p : ℝ)) atTop atTop :=
    tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [(tendsto_atTop.1 hlog) (16 * C + 2 * log 2),
      eventually_ge_atTop (2 : ℕ)] with p hp hp2
  let m := p.sqrt + 1
  have hm1 : 1 ≤ m := by dsimp [m]; omega
  have hmp : m ≤ p := Nat.succ_le_of_lt (Nat.sqrt_lt_self hp2)
  have hp0 : (0 : ℝ) < p := by exact_mod_cast (show 0 < p by omega)
  have hm0 : (0 : ℝ) < m := by exact_mod_cast (show 0 < m by omega)
  have hlogp : 0 ≤ log (p : ℝ) := log_nonneg (by exact_mod_cast (show 1 ≤ p by omega))
  have hpm : (p : ℝ) ≤ (m : ℝ) ^ 2 := by
    exact_mod_cast ((Nat.le_succ p).trans (Nat.succ_le_succ_sqrt' p) : p ≤ m ^ 2)
  have hmlo := log_le_log hp0 hpm
  rw [log_pow] at hmlo
  have hmsq : (m : ℝ) ^ 2 ≤ 4 * p := by
    have hroot : (1 : ℝ) ≤ p.sqrt := by
      exact_mod_cast (Nat.sqrt_pos.mpr (show 0 < p by omega))
    have hsq : (p.sqrt : ℝ) ^ 2 ≤ p := by exact_mod_cast Nat.sqrt_le' p
    have hm : (m : ℝ) ≤ 2 * (p.sqrt : ℝ) := by
      simp only [m, Nat.cast_add, Nat.cast_one]
      linarith
    calc
      (m : ℝ) ^ 2 ≤ (2 * (p.sqrt : ℝ)) ^ 2 := pow_le_pow_left₀ hm0.le hm _
      _ ≤ 4 * (p : ℝ) := by nlinarith
  have hmhi := log_le_log (pow_pos hm0 2) hmsq
  rw [log_pow, log_mul (by norm_num) hp0.ne',
    show (4 : ℝ) = 2 ^ 2 by norm_num, log_pow] at hmhi
  norm_num at hmlo hmhi
  have hanti : AntitoneOn (fun x : ℝ => x⁻¹) (Set.Icc (m : ℝ) (↑(p + 1) : ℝ)) := by
    intro x hx y _ hxy
    exact inv_anti₀ (hm0.trans_le hx.1) hxy
  have hint := hanti.integral_le_sum_Ico (b := p + 1) (Nat.le_succ_of_le hmp)
  have hs0 : (0 : ℝ) < ↑(p + 1 : ℕ) := by positivity
  rw [integral_inv_of_pos hm0 hs0, log_div hs0.ne' hm0.ne', Ico_add_one_right_eq_Icc] at hint
  have hpnext : log (p : ℝ) ≤ log (↑(p + 1) : ℝ) :=
    log_le_log hp0 (by exact_mod_cast Nat.le_succ p)
  have htail : 8 * C ≤ ∑ n ∈ Icc m p, (n : ℝ)⁻¹ := by linarith only [hp, hmhi, hint, hpnext]
  calc
    C * log (p : ℝ) ^ 3 = (log (p : ℝ) / 2) ^ 3 * (8 * C) := by ring
    _ ≤ (log (p : ℝ) / 2) ^ 3 * (∑ n ∈ Icc m p, (n : ℝ)⁻¹) :=
      mul_le_mul_of_nonneg_left htail (by positivity)
    _ ≤ ∑ n ∈ Icc m p, log (n : ℝ) ^ 3 / n := by
      rw [mul_sum]
      apply sum_le_sum
      intro n hn
      have hmn : (m : ℝ) ≤ n := by exact_mod_cast (mem_Icc.mp hn).1
      have hln := log_le_log hm0 hmn
      rw [div_eq_mul_inv]
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      apply pow_le_pow_left₀ (by positivity)
      linarith only [hmlo, hln]
    _ ≤ ∑ n ∈ Icc 1 p, log (n : ℝ) ^ 3 / n := by
      apply sum_le_sum_of_subset_of_nonneg
      · exact Icc_subset_Icc_left hm1
      · intro n hn _
        have hnlog : 0 ≤ log (n : ℝ) := log_nonneg (by exact_mod_cast (mem_Icc.mp hn).1)
        positivity
