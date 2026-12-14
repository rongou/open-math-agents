import OMAStatements.S_mo_293009
import Mathlib

open OMA.S_mo_293009


theorem OMA.solution : type_of% @OMA.S_mo_293009.main := by
  intro A V _ _ _ _ _ _ _ _
  exact IsSimpleModule.finrank_eq_one_of_isMulCommutative A V ℂ
