import OMAStatements.S_mo_366312
open OMA.S_mo_366312
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_366312.main) := fun h => by
  obtain ⟨c, ⟨h1, h2⟩, he⟩ := h 4 le_rfl (by decide) (fun t => if t = 2 then 3 else t) (by unfold ValidPattern CanonAt canon; decide)
  clear h
  have := (he 3 0 (by decide)).1 (by decide)
  have := (he 2 0 (by decide)).2 (by decide)
  have := (he 3 1 (by decide)).2 (by decide)
  have := h1 3 2 (by decide)
  have := h1 0 1 (by decide)
  have := h1 0 2 (by decide)
  have := h1 0 3 (by decide)
  have := h1 1 3 (by decide)
  have := h2 3 2 0 (by decide) (by decide) (by decide)
  have := h2 3 2 1 (by decide) (by decide) (by decide)
  have := h2 0 1 2 (by decide) (by decide) (by decide)
  have := h2 0 1 3 (by decide) (by decide) (by decide)
  have := h2 1 0 3 (by decide) (by decide) (by decide)
  simp [canon] at *
  omega
