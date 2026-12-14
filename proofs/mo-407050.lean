import OMAStatements.S_mo_407050

open OMA.S_mo_407050

theorem OMA.solution : type_of% @OMA.S_mo_407050.main := by
  refine ⟨isCompact_univ, ?_, ?_, ?_⟩
  · intro ε hε x
    simpa [dist_self] using hε
  · have h : LinearMap.ker dirac = ⊤ := by
      simp [dirac]
    rw [h, finrank_top]
    show 1 < Module.finrank ℂ (Unit → EuclideanSpace ℂ (Fin 2))
    rw [Module.finrank_pi_fintype ℂ]
    simp [finrank_euclideanSpace]
  · rintro ⟨σ, -, h1, h0⟩
    have : σ = 0 := by
      funext u
      cases u
      exact h0
    rw [this, norm_zero] at h1
    exact zero_ne_one h1
