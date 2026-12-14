import OMAStatements.S_mo_35928

theorem OMA.solution : type_of% @OMA.S_mo_35928.main := by
  intro x y hx hy
  have hp : 0 < x + y := by positivity
  refine ⟨by positivity, (div_le_iff₀ hp).2 (by nlinarith [sq_nonneg (x-y)]), ?_⟩
  rw [div_eq_iff hp.ne']
  constructor
  · intro h
    nlinarith [sq_nonneg (x-y)]
  · rintro rfl
    ring
