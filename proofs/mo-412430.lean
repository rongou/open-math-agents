import OMAStatements.S_mo_412430

open OMA.S_mo_412430

theorem OMA.solution : type_of% @OMA.S_mo_412430.main := by
  intro A H K _ _ _ _ _ _ _ φ κ V h
  refine ⟨(κ : Unitization ℂ A →⋆ₙₐ[ℂ] (K →L[ℂ] K)).comp (Unitization.inrNonUnitalStarAlgHom ℂ A),
    ?_, ?_⟩
  · rw [ContinuousLinearMap.isometry_iff_adjoint_comp_self]
    have h1 := h 0 1
    simp only [Unitization.inr_zero, add_zero, map_zero, one_smul, zero_add] at h1
    rw [show (Unitization.inl (1 : ℂ) : Unitization ℂ A) = 1 from rfl, map_one,
      ContinuousLinearMap.one_def, ContinuousLinearMap.id_comp] at h1
    exact h1
  · intro a
    have h0 := h a 0
    simpa using h0
