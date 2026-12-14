import OMAStatements.S_arxiv_2101_08619

theorem OMA.solution : type_of% @OMA.S_arxiv_2101_08619.main := by
  intro V G negative k hside
  obtain ⟨side, hside⟩ := hside
  constructor
  · rintro ⟨f, flip, h⟩
    refine ⟨f, flip, fun u v huv => ⟨?_, (h u v huv).2⟩⟩
    exact fun he => (h u v huv).1 (congrArg Prod.fst he)
  · rintro ⟨f, flip, h⟩
    exact ⟨fun u => (side u, (f u).2), flip,
      fun u v huv => ⟨hside u v huv, (h u v huv).2⟩⟩
