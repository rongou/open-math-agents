import OMAStatements.S_arxiv_2101_08619

theorem OMA.solution : type_of% @OMA.S_arxiv_2101_08619.main := by
  intro V G negative k hside
  obtain ⟨side, hs⟩ := hside
  constructor
  · rintro ⟨f, flip, h⟩
    refine ⟨f, flip, fun u v huv => ?_⟩
    obtain ⟨h1, h2⟩ := h u v huv
    refine ⟨?_, h2⟩
    simp only [if_true] at h1
    simp only [Bool.false_eq_true, if_false]
    intro heq
    exact h1 (by rw [heq])
  · rintro ⟨f, flip, h⟩
    refine ⟨fun u => (side u, (f u).2), flip, fun u v huv => ?_⟩
    obtain ⟨-, h2⟩ := h u v huv
    refine ⟨?_, h2⟩
    simp only [if_true]
    exact hs u v huv
