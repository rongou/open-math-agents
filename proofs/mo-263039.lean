import OMAStatements.S_mo_263039

theorem OMA.solution : type_of% @OMA.S_mo_263039.main := by
  intro R M _ _ _
  rw [Module.Flat.iff_forall_isTrivialRelation]
  constructor
  · intro h n r T hT
    have h0 : ∑ i, r i • T i = 0 := by
      ext x; simpa [LinearMap.sum_apply] using hT x
    obtain ⟨k, a, y, h1, h2⟩ := h h0
    refine ⟨k, a, y, h2, ?_⟩
    intro i x
    rw [h1 i, LinearMap.sum_apply]
    simp
  · intro h l f x hx
    obtain ⟨k, a, U, h1, h2⟩ := h l f x (fun m => by
      have := congrArg (fun g : M →ₗ[R] M => g m) hx
      simpa [LinearMap.sum_apply] using this)
    refine ⟨k, a, U, ?_, h1⟩
    intro i; ext m; simp [h2 i m, LinearMap.sum_apply]
