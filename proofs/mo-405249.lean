import OMAStatements.S_mo_405249

theorem OMA.solution : type_of% @OMA.S_mo_405249.main := by
  intro c t x
  refine ⟨?_, ?_, by ring, by ring⟩
  · exact ((((hasDerivAt_id' t).const_mul c).const_sub x).pow 2).congr_deriv
      (by rw [show (2:ℕ) - 1 = 1 from rfl, pow_one]; push_cast; ring)
  · exact (((hasDerivAt_id' x).sub_const (c * t)).pow 2).congr_deriv
      (by rw [show (2:ℕ) - 1 = 1 from rfl, pow_one]; push_cast; ring)
