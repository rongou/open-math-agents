import OMAReductions.R_Erdos142_erdos_142_variants_lower_R42_H2_R1_H2_R2
import Mathlib.Analysis.SpecificLimits.Normed

/-! Fixed powers of the binary logarithm grow sublinearly in the interval parameter. -/

open Filter

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R42_H2_R1_H2_R2.H2 := by
  intro C
  have growth := (tendsto_pow_const_div_const_pow_of_one_lt (2 * C)
    (by norm_num : (1 : ℝ) < 2)).eventually_lt_const (by norm_num : (0 : ℝ) < 1)
  obtain ⟨N, hN⟩ := eventually_atTop.1 growth
  filter_upwards [eventually_ge_atTop (2 ^ (N + 8) : ℕ)] with j hj
  let n := Nat.log 2 j
  have hn : N + 8 ≤ n := Nat.le_log_of_pow_le (by decide) hj
  have hjpos : j ≠ 0 := by
    have : 0 < (2 : ℕ) ^ (N + 8) := by positivity
    omega
  have upper : j + 1 ≤ 2 ^ (n + 1) := Nat.lt_pow_succ_log_self (by decide) j
  have palette : 4 * j ^ 2 * (j + 1) ≤ 2 ^ (3 * (n + 1) + 2) := by
    calc
      _ ≤ 4 * (2 ^ (n + 1)) ^ 2 * 2 ^ (n + 1) := by gcongr; omega
      _ = _ := by
        rw [pow_add 2 (3 * (n + 1)) 2, mul_comm 3 (n + 1), pow_mul]
        ring
  have hl := Nat.log_mono_right (b := 2) palette
  rw [Nat.log_pow (by decide)] at hl
  have hs : Nat.log 2 (4 * j ^ 2 * (j + 1)) + 2 ≤ n ^ 2 := by
    nlinarith [Nat.mul_le_mul_right n (show 8 ≤ n by omega)]
  have hr : (n : ℝ) ^ (2 * C) / 2 ^ n < 1 := hN n (by omega)
  have hr' := (div_lt_iff₀ (by positivity : (0 : ℝ) < 2 ^ n)).mp hr
  rw [one_mul] at hr'
  have hp : n ^ (2 * C) < 2 ^ n := by exact_mod_cast hr'
  calc
    _ ≤ (n ^ 2) ^ C := Nat.pow_le_pow_left hs _
    _ = n ^ (2 * C) := (pow_mul ..).symm
    _ ≤ 2 ^ n := hp.le
    _ ≤ j := Nat.pow_log_le_self 2 hjpos
    _ ≤ 2 * j := by omega
