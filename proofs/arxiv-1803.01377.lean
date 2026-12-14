import OMAStatements.S_arxiv_1803_01377

theorem OMA.solution : type_of% @OMA.S_arxiv_1803_01377.main := by
  classical
  intro S A _ hw B _
  obtain ⟨w, hw⟩ := hw
  obtain ⟨idx, hidx⟩ := Countable.exists_injective_nat (α := B)
  let substLetters := FreeSemigroup.lift (w ∘ idx)
  refine ⟨fun u n => substLetters (u n), fun u => ⟨?_, ?_⟩⟩
  · intro hu values
    obtain ⟨p, hp⟩ := hu values
    let defaultValue := values 0
    let extension (n : ℕ) : S :=
      if h : ∃ b, idx b = n then p (FreeSemigroup.of h.choose) else defaultValue
    obtain ⟨q, hq⟩ := hw extension
    have he : q.comp substLetters = p := by
      apply FreeSemigroup.hom_ext
      funext b
      have hb : ∃ b', idx b' = idx b := ⟨b, rfl⟩
      change q (substLetters (FreeSemigroup.of b)) = p (FreeSemigroup.of b)
      rw [show substLetters (FreeSemigroup.of b) = w (idx b) from rfl, hq]
      dsimp only [extension]
      rw [dif_pos hb,
        hidx hb.choose_spec]
    exact ⟨q, fun n => (DFunLike.congr_fun he (u n)).trans (hp n)⟩
  · intro hu values
    obtain ⟨q, hq⟩ := hu values
    exact ⟨q.comp substLetters, hq⟩
