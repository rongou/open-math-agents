import OMAStatements.S_mo_299137

open OMA.S_mo_299137

theorem OMA.solution : type_of% @OMA.S_mo_299137.main := by
  intro h
  have hmem : (1 : ℝ) ∈ boundaries := by
    apply Submodule.subset_span
    refine ⟨⟨fun x : I => (x : ℝ), continuous_subtype_val⟩, ?_⟩
    simp [v₀, v₁]
  have h1 : boundaries.mkQ (1 : ℝ) = boundaries.mkQ 0 := by
    rw [map_zero, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
    exact hmem
  exact one_ne_zero (h h1)
