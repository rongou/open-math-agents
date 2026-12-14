import OMAStatements.S_mo_478366

theorem OMA.solution : type_of% @OMA.S_mo_478366.main := by
  intro n c hc u v p hu hv huv hp
  have hsq : 0 < Real.sqrt c := Real.sqrt_pos.mpr hc
  have hR : 0 < (Real.sqrt c)⁻¹ := inv_pos.mpr hsq
  by_cases ha : 0 ≤ @inner ℝ _ _ p u
  · refine ⟨0, ?_, ?_⟩
    · simp [Real.cos_zero, Real.sin_zero, norm_smul, hu, abs_of_pos hR]
    · have hinner : 0 ≤ @inner ℝ _ _ p ((Real.sqrt c)⁻¹ • (Real.cos 0 • u + Real.sin 0 • v)) := by
        simp only [Real.cos_zero, Real.sin_zero, one_smul, zero_smul, add_zero, inner_smul_right]
        exact mul_nonneg hR.le ha
      have hdiv : 0 ≤ @inner ℝ _ _ p ((Real.sqrt c)⁻¹ • (Real.cos 0 • u + Real.sin 0 • v)) /
          (Real.sqrt c)⁻¹ ^ 2 :=
        div_nonneg hinner (sq_nonneg _)
      have harc : Real.arccos (@inner ℝ _ _ p ((Real.sqrt c)⁻¹ • (Real.cos 0 • u + Real.sin 0 • v)) /
          (Real.sqrt c)⁻¹ ^ 2) ≤ Real.pi / 2 :=
        Real.arccos_le_pi_div_two.mpr hdiv
      calc (Real.sqrt c)⁻¹ * Real.arccos _
          ≤ (Real.sqrt c)⁻¹ * (Real.pi / 2) := mul_le_mul_of_nonneg_left harc hR.le
        _ = Real.pi / (2 * Real.sqrt c) := by ring
  · refine ⟨Real.pi, ?_, ?_⟩
    · simp [Real.cos_pi, Real.sin_pi, norm_smul, hu, abs_of_pos hR]
    · have hinner : 0 ≤ @inner ℝ _ _ p ((Real.sqrt c)⁻¹ • (Real.cos Real.pi • u + Real.sin Real.pi • v)) := by
        simp only [Real.cos_pi, Real.sin_pi, neg_smul, one_smul, zero_smul, add_zero,
          inner_smul_right, inner_neg_right]
        exact mul_nonneg hR.le (by linarith)
      have hdiv : 0 ≤ @inner ℝ _ _ p ((Real.sqrt c)⁻¹ • (Real.cos Real.pi • u + Real.sin Real.pi • v)) /
          (Real.sqrt c)⁻¹ ^ 2 :=
        div_nonneg hinner (sq_nonneg _)
      have harc : Real.arccos (@inner ℝ _ _ p ((Real.sqrt c)⁻¹ • (Real.cos Real.pi • u + Real.sin Real.pi • v)) /
          (Real.sqrt c)⁻¹ ^ 2) ≤ Real.pi / 2 :=
        Real.arccos_le_pi_div_two.mpr hdiv
      calc (Real.sqrt c)⁻¹ * Real.arccos _
          ≤ (Real.sqrt c)⁻¹ * (Real.pi / 2) := mul_le_mul_of_nonneg_left harc hR.le
        _ = Real.pi / (2 * Real.sqrt c) := by ring
