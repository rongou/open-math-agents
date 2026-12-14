import OMAStatements.S_mo_393090

theorem OMA.solution : type_of% @OMA.S_mo_393090.main := by
  intro f a b x hf hf0 hax hxb hcase
  rcases hcase with h1 | h2
  · have hmem : x ∈ Set.Icc (a + f 0) (a + f 1) := by
      rw [hf0, add_zero]
      exact ⟨hax, le_of_lt h1⟩
    obtain ⟨t, ht, hft⟩ := intermediate_value_Icc (by norm_num : (0 : ℝ) ≤ 1)
      (continuousOn_const.add hf) hmem
    exact ⟨t, ht, Or.inl hft.symm⟩
  · have hmem : x ∈ Set.Icc (b + f 1) (b + f 0) := by
      rw [hf0, add_zero]
      exact ⟨le_of_lt h2, hxb⟩
    obtain ⟨t, ht, hft⟩ := intermediate_value_Icc' (by norm_num : (0 : ℝ) ≤ 1)
      (continuousOn_const.add hf) hmem
    exact ⟨t, ht, Or.inr hft.symm⟩
