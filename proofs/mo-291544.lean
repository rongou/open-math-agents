import OMAStatements.S_mo_291544

theorem OMA.solution : type_of% @OMA.S_mo_291544.main := by
  intro A x
  apply (show ∀ a b c : ℝ, b = 2 * c - a → a * b ≤ c ^ 2 by
    rintro a _ c rfl
    nlinarith [sq_nonneg (a - c)])
  simp [Matrix.det_fin_three]
  ring
