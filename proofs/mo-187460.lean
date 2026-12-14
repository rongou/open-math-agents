import OMAStatements.S_mo_187460
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_187460.main := by
  intro L C hL
  refine ⟨by ring, ?_⟩
  intro h
  simp only [one_pow, intervalIntegral.integral_const, smul_eq_mul, mul_one, sub_zero] at h
  nlinarith
