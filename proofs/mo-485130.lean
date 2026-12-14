import OMAStatements.S_mo_485130

-- Separate x from d (s x) by a dual functional l and use l ∘ d ∘ s - l; for the dual side
-- extend f by f ∘ t, testing f on the cycles x - t (e x).
theorem OMA.solution : type_of% @OMA.S_mo_485130.main := fun d e _ _ ⟨s, hs⟩ ⟨t, ht⟩ =>
  ⟨fun x _ hx => let ⟨l, h⟩ := SeparatingDual.exists_separating_of_ne (hx ⟨_, ·⟩)
    ⟨l ∘L d ∘L s - l, by simp [hs], sub_ne_zero.2 h⟩,
   fun f _ hf => by_contra fun h => hf ⟨f ∘L t, fun x => by_contra fun g => h ⟨x - t (e x), by simp [ht], by simpa [sub_eq_zero]⟩⟩⟩
