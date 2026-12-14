import OMAStatements.S_mo_212890

open Set OMA.S_mo_212890

theorem OMA.solution : type_of% @OMA.S_mo_212890.main := by
  ext ⟨x, y⟩
  constructor
  · intro hp
    obtain ⟨hx, hy, hxy⟩ : 0 ≤ x ∧ 0 ≤ y ∧ x + y ≤ 1 := hp
    by_cases hx' : x ≤ 1 / 2
    · by_cases hy' : y ≤ 1 / 2
      · exact Or.inl (Or.inl ⟨2*x, ⟨by linarith, by linarith⟩, 2*y,
          ⟨by linarith, by linarith⟩, by ext <;> ring⟩)
      · exact Or.inr ⟨2*x, ⟨by linarith, by linarith⟩, 2*(1-x-y),
          ⟨by linarith, by linarith⟩, by ext <;> ring⟩
    · exact Or.inl (Or.inr ⟨2*(1-x-y), ⟨by linarith, by linarith⟩, 2*y,
        ⟨by linarith, by linarith⟩, by ext <;> ring⟩)
  · rintro ((⟨s, hs, t, ht, he⟩ | ⟨s, hs, t, ht, he⟩) | ⟨s, hs, t, ht, he⟩)
    all_goals
      obtain ⟨hs0, hs1⟩ := hs
      obtain ⟨ht0, ht1⟩ := ht
      rw [he]
      refine ⟨?_, ?_, ?_⟩ <;> dsimp <;> linarith
