import OMAStatements.S_mo_421814

open OMA.S_mo_421814 MeasureTheory

theorem OMA.solution : type_of% @OMA.S_mo_421814.main := by
  intro n f _ _ hP hex
  obtain ⟨g, hg⟩ := hex
  have h := hg 0
  simp only [inner_zero_right] at h
  rw [Measure.map_const, measure_univ, one_smul] at h
  have h1 : (Measure.dirac (0:ℝ)) {0} = 1 := by simp
  have h2 : (volume.withDensity (fun b => ENNReal.ofReal (g 0 b))) ({0} : Set ℝ) = 0 :=
    withDensity_absolutelyContinuous _ _ (by simp)
  rw [h] at h1
  rw [h1] at h2
  exact one_ne_zero h2
