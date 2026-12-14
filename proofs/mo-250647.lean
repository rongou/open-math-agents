import OMAStatements.S_mo_250647
import Mathlib

open OMA.S_mo_250647


theorem OMA.solution : type_of% @OMA.S_mo_250647.main := by
  have h1 : ∀ x : ℝ, (∫ y in (0:ℝ)..1, (x - y)^2) = x^2 - x + 1/3 := by
    intro x
    rw [intervalIntegral.integral_comp_sub_left (fun t => t^2) x, integral_pow]
    norm_num <;> ring
  simp_rw [h1]
  rw [intervalIntegral.integral_add (IntervalIntegrable.sub (intervalIntegral.intervalIntegrable_pow 2) intervalIntegral.intervalIntegrable_id) intervalIntegrable_const,
    intervalIntegral.integral_sub (intervalIntegral.intervalIntegrable_pow 2) intervalIntegral.intervalIntegrable_id, integral_pow, integral_id,
    intervalIntegral.integral_const]
  norm_num
