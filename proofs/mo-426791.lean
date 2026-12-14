import OMAStatements.S_mo_426791
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_426791.main := by
  intro E _ _ _ f tmin tmax t₀ x₀ a L K hf
  exact hf.exists_eq_forall_mem_Icc_hasDerivWithinAt₀
