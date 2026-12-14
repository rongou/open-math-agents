import OMAStatements.S_wp_bellman_s_lost_in_a_forest_problem
import Mathlib

open OMA.S_wp_bellman_s_lost_in_a_forest_problem in
theorem OMA.solution : type_of% @OMA.S_wp_bellman_s_lost_in_a_forest_problem.main := by
  have hs : (0 : ℝ) < Real.sqrt 3 := Real.sqrt_pos.2 (by norm_num)
  have hs3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  generalize Real.sqrt 3 = s at hs hs3 ⊢
  refine ⟨(-1 / s, 0), (0, 1), (1 / s, 0), ?_, ?_⟩
  · have h1 : (-1 / s - 0) ^ 2 + (0 - 1) ^ 2 = (2 / s) ^ 2 := by
      rw [sub_zero, zero_sub, div_pow, div_pow, hs3]
      norm_num
    have h2 : (0 - 1 / s) ^ 2 + (1 - 0) ^ 2 = (2 / s) ^ 2 := by
      rw [zero_sub, sub_zero, neg_sq, div_pow, div_pow, hs3]
      norm_num
    show Real.sqrt ((-1 / s - 0) ^ 2 + (0 - 1) ^ 2) + Real.sqrt ((0 - 1 / s) ^ 2 + (1 - 0) ^ 2)
      = 4 / s
    rw [h1, h2, Real.sqrt_sq (by positivity)]
    ring
  · intro a b l hab
    by_contra hcon
    push Not at hcon
    have hp : l < a * (-1 / s) + b * 0 ∧ a * (-1 / s) + b * 0 < l + 1 :=
      hcon (-1 / s, 0) (by simp)
    have hq : l < a * 0 + b * 1 ∧ a * 0 + b * 1 < l + 1 := hcon (0, 1) (by simp)
    have hr : l < a * (1 / s) + b * 0 ∧ a * (1 / s) + b * 0 < l + 1 :=
      hcon (1 / s, 0) (by simp)
    have e1 : a * (-1 / s) + b * 0 = -(a / s) := by ring
    have e2 : a * 0 + b * 1 = b := by ring
    have e3 : a * (1 / s) + b * 0 = a / s := by ring
    rw [e1] at hp
    rw [e2] at hq
    rw [e3] at hr
    have hc2 : 3 * (a / s) ^ 2 + b ^ 2 = 1 := by
      rw [div_pow, hs3]
      linarith
    generalize a / s = c at hp hr hc2
    have A1 := mul_pos (show 0 < 1 - c - b by linarith) (show 0 < 1 - c + b by linarith)
    have A2 := mul_pos (show 0 < 1 + c - b by linarith) (show 0 < 1 + c + b by linarith)
    rcases le_total 0 c with h0 | h0
    · nlinarith
    · nlinarith
