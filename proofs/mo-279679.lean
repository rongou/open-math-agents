import OMAStatements.S_mo_279679

open scoped InnerProductSpace

theorem OMA.solution : type_of% @OMA.S_mo_279679.main := by
  intro E _ _ x c g r s hx hs
  apply le_min
  · exact (real_inner_le_norm x g).trans (mul_le_mul_of_nonneg_right hx (norm_nonneg _))
  · have h := (real_inner_le_norm (x-c) g).trans (mul_le_mul_of_nonneg_right hs (norm_nonneg _))
    rw [inner_sub_left] at h
    linarith
