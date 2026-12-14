import OMAReductions.R_wp_ryser_s_conjecture_R2

theorem OMA.solution : OMA.R_wp_ryser_s_conjecture_R2.H1 := by
  intro r hr V _ _ part H hH hP
  rcases H.eq_empty_or_nonempty with h | ⟨e0, he0⟩
  · subst h
    exact ⟨∅, by simp, ∅, by simp, by simp, by simp⟩
  have ne : ∀ e : H, ∃ v, v ∈ (e : Finset V) := by
    intro e
    obtain ⟨v, hv, _⟩ := hP e.1 e.2 ⟨0, by omega⟩
    exact ⟨v, hv.1⟩
  choose f hf using ne
  refine ⟨H.attach.image f, ?_, {e0}, by simpa using he0, ?_, ?_⟩
  · intro e he
    exact ⟨f ⟨e, he⟩, Finset.mem_inter.2 ⟨hf ⟨e, he⟩,
      Finset.mem_image.2 ⟨⟨e, he⟩, Finset.mem_attach _ _, rfl⟩⟩⟩
  · intro a ha b hb hab
    rw [Finset.mem_singleton] at ha hb
    exact absurd (ha.trans hb.symm) hab
  · rw [Finset.card_singleton, mul_one]
    exact Finset.card_image_le.trans (by rw [Finset.card_attach]; exact hH)
