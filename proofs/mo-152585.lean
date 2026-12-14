import OMAStatements.S_mo_152585

open OMA.S_mo_152585

theorem OMA.solution : type_of% @OMA.S_mo_152585.main := by
  intro n
  exact Polynomial.natDegree_cyclotomic n ℚ
