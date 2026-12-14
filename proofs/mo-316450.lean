import OMAStatements.S_mo_316450
import Mathlib
theorem OMA.solution : type_of% @OMA.S_mo_316450.main := by
  refine ⟨by decide, fun c h => ?_⟩
  have := Real.log_le_log one_pos h
  rw [Real.log_one, Real.log_mul (by norm_num) (Real.exp_pos _).ne', Real.log_exp] at this
  linarith
