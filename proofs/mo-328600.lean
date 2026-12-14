import OMAStatements.S_mo_328600

theorem OMA.solution : type_of% @OMA.S_mo_328600.main := by
  intro x y z
  refine ⟨by rw [Matrix.det_fin_two_of]; ring, fun hx => by rw [Matrix.det_fin_two_of]; simpa using hx, ?_⟩
  constructor
  · rintro ⟨h1, h2⟩
    by_cases hx : x = 0
    · left
      exact hx
    · right
      exact ⟨(mul_eq_zero.mp h1).resolve_left hx, (mul_eq_zero.mp h2).resolve_left hx⟩
  · rintro (rfl | ⟨rfl, rfl⟩) <;> simp
