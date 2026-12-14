import OMAStatements.S_mo_498723

theorem OMA.solution : type_of% @OMA.S_mo_498723.main := by
  intro R zero strict hirr hdich
  ext x
  simp only [Set.mem_setOf_eq]
  constructor
  · intro h
    have hx : x = zero := Classical.byContradiction h
    subst hx
    exact ⟨hirr x, hirr x⟩
  · rintro ⟨h1, h2⟩ hne
    rcases hdich x hne with h | h
    · exact h2 h
    · exact h1 h
