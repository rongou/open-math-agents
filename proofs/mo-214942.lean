import OMAStatements.S_mo_214942
import Mathlib



theorem OMA.solution : type_of% @OMA.S_mo_214942.main := by
  intro t ht m
  have h := tendsto_rpow_abs_mul_exp_neg_mul_sq_cocompact (a := 1 / (4 * t)) (by positivity)
    (m : ℝ)
  have h2 := h.mul_const (Real.sqrt (4 * Real.pi * t))⁻¹
  rw [zero_mul] at h2
  refine h2.congr (fun x => ?_)
  have e : -(1/(4*t)) * x^2 = -x^2/(4*t) := by ring
  rw [Real.rpow_natCast, e]
  ring
