import OMAStatements.S_mo_230929

open Polynomial

theorem OMA.solution : type_of% @OMA.S_mo_230929.main := by
  intro R _ f
  simp only [map_add, derivative_mul, derivative_X, one_mul]
  ring
