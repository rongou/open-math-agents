import OMAStatements.S_mo_229044

theorem OMA.solution : type_of% @OMA.S_mo_229044.main := by
  intro ρ s t σ D_W_theta D_Btilde_F D_W_F hρ hs0 hst hint0s hintst hadapt hB hW
  have hzero : ∫ u in (0 : ℝ)..s, σ u * D_W_theta s u = 0 := by
    have h1 : ∫ u in (0 : ℝ)..s, σ u * D_W_theta s u = ∫ _ in (0 : ℝ)..s, (0 : ℝ) := by
      apply intervalIntegral.integral_congr_ae
      have hne : ∀ᵐ u ∂MeasureTheory.volume, u ≠ s := by
        rw [MeasureTheory.ae_iff]
        simp
      filter_upwards [hne] with u hu hmem
      rw [Set.uIoc_of_le hs0] at hmem
      have hlt : u < s := lt_of_le_of_ne hmem.2 hu
      rw [hadapt u hlt, mul_zero]
    rw [h1, intervalIntegral.integral_zero]
  have hsplit : ∫ u in (0 : ℝ)..t, σ u * D_W_theta s u =
      ∫ u in s..t, σ u * D_W_theta s u := by
    have h := intervalIntegral.integral_add_adjacent_intervals hint0s hintst
    linarith
  have hW' : D_W_F s t = ρ * σ s - ∫ u in s..t, σ u * D_W_theta s u := by
    rw [hW, hsplit]
  refine ⟨hW', ?_⟩
  rw [hB, hW']
  field_simp [hρ]
  ring
