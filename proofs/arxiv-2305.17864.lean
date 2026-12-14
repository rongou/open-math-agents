import OMAStatements.S_arxiv_2305_17864
theorem OMA.solution : type_of% @OMA.S_arxiv_2305_17864.main :=
  ⟨fun h => absurd (h 2 4 109 (.inr rfl) (by decide) (by decide) (by decide)) (by decide +kernel),
    fun h => absurd (h 1 14 (.inl rfl) (by decide)) (by decide +kernel)⟩
