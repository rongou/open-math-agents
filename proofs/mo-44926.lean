import OMAStatements.S_mo_44926

theorem OMA.solution : type_of% @OMA.S_mo_44926.main := by
  intro n A hA
  simpa using hA.det_mul_star_det
