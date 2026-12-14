import OMAStatements.S_mo_153645

theorem OMA.solution : type_of% @OMA.S_mo_153645.main := by
  intro A B _ _ f
  constructor
  · intro hf p _
    exact ⟨LocalizedModule.map_injective p.primeCompl f hf.1,
      LocalizedModule.map_surjective p.primeCompl f hf.2⟩
  · intro h
    exact bijective_of_localized_maximal f h
