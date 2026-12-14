import OMAStatements.S_arxiv_2007_09255
open OMA.S_arxiv_2007_09255

theorem OMA.disproof : ¬ (type_of% @OMA.S_arxiv_2007_09255.main) := by
  intro h
  obtain ⟨a, -, -, h⟩ := h 1 one_pos
  have := h a 2 le_rfl one_le_two fun μ _ => ⟨.inr (by simp), fun z _ w _ e => by
    simp only [generalizedSuffridge] at e; split_ifs at e <;> simpa [← two_mul] using e⟩
  simp at this
