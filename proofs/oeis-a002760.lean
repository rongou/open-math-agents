import OMAStatements.S_oeis_a002760

-- The stated claim includes 0 and 1, which are consecutive squares.
theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a002760.main) :=
  fun h => nomatch (h 0).mp ⟨.inl ⟨0, rfl⟩, .inl ⟨1, rfl⟩⟩
