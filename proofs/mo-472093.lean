import OMAStatements.S_mo_472093

open MeasureTheory ProbabilityTheory OMA.S_mo_472093

theorem OMA.solution : type_of% @OMA.S_mo_472093.main := by
  intro d _ v K _ hSol
  obtain ⟨F, hF, hmap⟩ := K.exists_measurable_map_eq_unitInterval
  refine ⟨F, hF, fun x ↦ ⟨hmap x, ?_⟩⟩
  apply ae_of_ae_map hF.of_uncurry_left.aemeasurable
  rw [hmap x]
  exact hSol x
