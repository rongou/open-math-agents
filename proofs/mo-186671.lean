import OMAStatements.S_mo_186671

open OMA.S_mo_186671

theorem OMA.solution : type_of% @OMA.S_mo_186671.main := by
  exact (algebraicClosure.isAlgClosure ℚ ℂ).isAlgClosed
