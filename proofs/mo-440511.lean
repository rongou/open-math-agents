import OMAStatements.S_mo_440511

theorem OMA.solution : type_of% @OMA.S_mo_440511.main := by
  intro K f
  rw [lipschitzWith_iff_dist_le_mul]
  constructor
  · intro h x t
    have := h (x+t) x
    simpa [Real.dist_eq] using this
  · intro h x y
    have := h y (x - y)
    simp only [Real.dist_eq]
    simpa using this
