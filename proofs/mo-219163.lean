import OMAStatements.S_mo_219163
import Mathlib

open Real in
theorem OMA.solution : type_of% @OMA.S_mo_219163.main := by
  have hc : ((2 / 3 : ℝ) ^ (2 / 3 : ℝ)) ^ 3 = 4 / 9 := by
    rw [← rpow_natCast, ← rpow_mul (by norm_num)]
    norm_num
  set y := (2 / 3 : ℝ) ^ (2 / 3 : ℝ)
  have h1 : (0.763142828 : ℝ) < y := lt_of_pow_lt_pow_left₀ 3 (by positivity) (by rw [hc]; norm_num)
  have h2 : y < 0.7631428284 := lt_of_pow_lt_pow_left₀ 3 (by norm_num) (by rw [hc]; norm_num)
  have p1 : (1.14472988 : ℝ) < log π := by
    rw [lt_log_iff_exp_lt pi_pos, show (1.14472988 : ℝ) = 1 + 0.14472988 by norm_num, exp_add]
    have := exp_bound' (x := 0.14472988) (by norm_num) (by norm_num) (n := 7) (by norm_num)
    norm_num [Finset.sum_range_succ, Nat.factorial] at this
    nlinarith [exp_one_lt_d9, pi_gt_d20, exp_pos 1, exp_pos 0.14472988]
  have p2 : log π < 1.1447299 := by
    rw [log_lt_iff_lt_exp pi_pos, show (1.1447299 : ℝ) = 1 + 0.1447299 by norm_num, exp_add]
    have := sum_le_exp_of_nonneg (x := 0.1447299) (by norm_num) 7
    norm_num [Finset.sum_range_succ, Nat.factorial] at this
    nlinarith [exp_one_gt_d9, pi_lt_d20, exp_pos 1, exp_pos 0.1447299]
  have hL : log (8 * π) = 3 * log 2 + log π := by
    rw [log_mul (by norm_num) pi_pos.ne', show (8 : ℝ) = 2 ^ 3 by norm_num, log_pow]
    push_cast
    ring
  have := log_two_gt_d9
  have := log_two_lt_d9
  have := pi_gt_d20
  have := pi_lt_d20
  rw [hL, abs_sub_lt_iff]
  constructor <;> nlinarith
