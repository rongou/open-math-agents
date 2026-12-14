import OMAStatements.S_mo_308575

open OMA.S_mo_308575

theorem OMA.solution : type_of% @OMA.S_mo_308575.main := by
  intro G _
  refine ⟨?_, derivedSeries_one G, inferInstance, ?_, ⟨MulEquiv.refl _⟩⟩
  · simp [Subgroup.lowerCentralSeries]; rfl
  · intro x y
    exact (Abelianization.commGroup G).mul_comm x y
