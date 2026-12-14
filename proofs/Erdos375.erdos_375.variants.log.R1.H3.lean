import OMAReductions.R_Erdos375_erdos_375_variants_log_R1
import Mathlib

open Filter Real in
theorem OMA.solution : OMA.R_Erdos375_erdos_375_variants_log_R1.H3 := by
  refine ⟨8 ^ 4, by norm_num, ?_⟩
  filter_upwards [(tendsto_log_atTop.comp tendsto_log_atTop).eventually (eventually_ge_atTop 64), tendsto_log_atTop.eventually (eventually_gt_atTop 0)] with S hM hL
  simp only [Function.comp] at hM
  rw [← exp_log hL]
  generalize log (log S) = M at *
  simp only [log_exp]
  have h8 : M ^ logb M (M / 8) = M / 8 := rpow_logb (by linarith) (by linarith) (by linarith)
  have h1 : logb M (M / 8) ≤ 1 := by rw [logb_le_iff_le_rpow (by linarith) (by linarith)]; simp; linarith
  refine ⟨_, logb_nonneg (by linarith) (by linarith), h1, ?_, ?_⟩
  · have h := pow_div_factorial_le_exp (M / 8) (by positivity) 3
    norm_num [Nat.factorial] at h
    have : 4096 ≤ M ^ 2 := by nlinarith
    have : M ≤ exp (M / 8) := by nlinarith
    rw [h8, ← exp_mul, div_mul_eq_mul_div, le_div_iff₀ (by linarith), ← exp_add, show M + -(M / 8) = M * (3 / 4) + M / 8 by ring, exp_add]
    exact mul_le_mul_of_nonneg_left this (exp_pos _).le
  · rw [show 4 - 4 * logb M (M / 8) = (1 - logb M (M / 8)) * 4 by ring, rpow_mul (by linarith), rpow_sub (by linarith), rpow_one, h8, div_div_cancel₀ (by linarith)]
    norm_num
