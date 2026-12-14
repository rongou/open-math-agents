import OMAStatements.S_mo_187680

theorem OMA.solution : type_of% @OMA.S_mo_187680.main := by
  intro K _ a b hab
  constructor
  · simpa [Matrix.det_fin_two] using sub_ne_zero.mpr hab.symm
  · rintro ⟨x, y⟩ ⟨z, w⟩ h
    simp only [Prod.mk.injEq] at h ⊢
    grind
