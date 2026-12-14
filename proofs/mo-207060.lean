import OMAStatements.S_mo_207060

theorem OMA.solution : type_of% @OMA.S_mo_207060.main := by
  intro v ω p q hpq h1 h2
  have h : crossProduct ω (p - q) = 0 := by
    rw [map_sub]
    linear_combination h1 - h2
  exact ⟨h, fun hli => (crossProduct_ne_zero_iff_linearIndependent.mpr hli) h⟩
