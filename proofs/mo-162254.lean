import OMAStatements.S_mo_162254
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_162254.main := by
  simp only [Fin.sum_univ_two, Fin.forall_fin_two, OMA.S_mo_162254.jumpX, OMA.S_mo_162254.jumpK₁,
    OMA.S_mo_162254.jumpK₂, OMA.S_mo_162254.terminalV₁, OMA.S_mo_162254.terminalV₂]
  norm_num
