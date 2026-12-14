import OMAStatements.S_mo_391652

theorem OMA.solution : type_of% @OMA.S_mo_391652.main := by
  intro X _ _ _ K f hf
  exact ⟨hf.fixedPoint f, hf.fixedPoint_isFixedPt, fun _ hy => hf.fixedPoint_unique hy⟩
