import OMAStatements.S_mo_279514

open OMA.S_mo_279514 in
theorem OMA.solution : type_of% @OMA.S_mo_279514.main := by
  intro a x y z
  refine ⟨by unfold F; ring, ?_, ?_⟩
  · simp [F, sub_eq_zero]
  · have h (v : ℂ) : F a v y 0 = 2 * v - 3 * y - 1 := by simp [F]
    simp_rw [h]
    simpa using ((((hasDerivAt_id x).const_mul (2 : ℂ)).sub_const (3 * y)).sub_const 1).deriv
