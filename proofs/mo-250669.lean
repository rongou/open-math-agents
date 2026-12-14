import OMAStatements.S_mo_250669

theorem OMA.solution : type_of% @OMA.S_mo_250669.main := by
  refine ⟨2, -1, 0, 0, -1, 2, 0, 0, ?_⟩
  norm_num
  ring_nf
  simp
