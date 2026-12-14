import OMAStatements.S_mo_237879

open OMA.S_mo_237879

theorem OMA.solution : type_of% @OMA.S_mo_237879.main := by
  intro A V F _ _ _ _ _ _ act pair geom h w l
  set X := act.symm (KaehlerDifferential.linearMapEquivDerivation ℝ A l) with hX
  have key : ((LinearMap.applyₗ X).comp (pair.toLinearMap.comp geom) :
      KaehlerDifferential ℝ A →ₗ[A] A) = l := by
    apply Derivation.liftKaehlerDifferential_unique
    ext f
    have h1 := h f X
    simp only [hX, LinearEquiv.apply_symm_apply] at h1
    simpa using h1
  have := LinearMap.congr_fun key w
  simpa using this
