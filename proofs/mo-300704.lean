import OMAStatements.S_mo_300704

theorem OMA.solution : type_of% @OMA.S_mo_300704.main := by
  intro A _ x y
  refine ⟨?_, by simp, fun a b h => congrArg Prod.fst h⟩
  constructor
  · intro h
    exact (congrArg Prod.snd h).symm
  · rintro rfl
    simp
