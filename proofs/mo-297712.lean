import OMAStatements.S_mo_297712
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_297712.main := by
  intro R _ a b c d
  constructor <;>
  · simp only [OMA.S_mo_297712.e2, Fin.sum_univ_succ, Fin.sum_univ_zero]
    simp
    ring
