import OMAStatements.S_mo_450655

theorem OMA.solution : type_of% @OMA.S_mo_450655.main := by
  intro Q E _ _ U k q₀ hk
  constructor
  · intro p hp
    simp only [OMA.S_mo_450655.energyLevel, Set.mem_ofPred_eq, OMA.S_mo_450655.mechHam] at hp
    nlinarith [sq_nonneg ‖p‖]
  · intro m δ v hδ hm hv
    set R : ℝ := Real.sqrt (max 0 (2 * (k - m)))
    refine ⟨(2 * R + 1) / δ, by positivity, ?_⟩
    rw [Set.disjoint_left]
    rintro ⟨q, p'⟩ ⟨⟨q₁, p₁⟩, hp₁, hshift⟩ hp'
    simp only [OMA.S_mo_450655.fiberShift, Prod.mk.injEq] at hshift
    rcases hshift with ⟨rfl, rfl⟩
    simp only [OMA.S_mo_450655.energyLevel, Set.mem_ofPred_eq, OMA.S_mo_450655.mechHam] at hp₁ hp'
    have hUq : U q₁ ≤ k := by nlinarith [sq_nonneg ‖p₁‖]
    have hvq : δ ≤ ‖v q₁‖ := hv q₁ hUq
    have hp1_sq : ‖p₁‖ ^ 2 ≤ max 0 (2 * (k - m)) := by
      have h1 : ‖p₁‖ ^ 2 ≤ 2 * (k - m) := by nlinarith [hm q₁]
      exact le_trans h1 (le_max_right _ _)
    have hp'_sq : ‖p₁ + ((2 * R + 1) / δ) • v q₁‖ ^ 2 ≤ max 0 (2 * (k - m)) := by
      have h2 : ‖p₁ + ((2 * R + 1) / δ) • v q₁‖ ^ 2 ≤ 2 * (k - m) := by nlinarith [hm q₁]
      exact le_trans h2 (le_max_right _ _)
    have hp1_le : ‖p₁‖ ≤ R := by
      calc ‖p₁‖ = Real.sqrt (‖p₁‖ ^ 2) := (Real.sqrt_sq (norm_nonneg _)).symm
        _ ≤ Real.sqrt (max 0 (2 * (k - m))) := Real.sqrt_le_sqrt hp1_sq
    have hp'_le : ‖p₁ + ((2 * R + 1) / δ) • v q₁‖ ≤ R := by
      calc ‖p₁ + ((2 * R + 1) / δ) • v q₁‖
          = Real.sqrt (‖p₁ + ((2 * R + 1) / δ) • v q₁‖ ^ 2) := (Real.sqrt_sq (norm_nonneg _)).symm
        _ ≤ Real.sqrt (max 0 (2 * (k - m))) := Real.sqrt_le_sqrt hp'_sq
    have htri : ‖((2 * R + 1) / δ) • v q₁‖ ≤ ‖p₁ + ((2 * R + 1) / δ) • v q₁‖ + ‖p₁‖ := by
      have h := norm_sub_le (p₁ + ((2 * R + 1) / δ) • v q₁) p₁
      simpa using h
    have hnorm_smul : ‖((2 * R + 1) / δ) • v q₁‖ = ((2 * R + 1) / δ) * ‖v q₁‖ := by
      rw [norm_smul, Real.norm_of_nonneg (by positivity)]
    have hR0 : 0 ≤ R := Real.sqrt_nonneg _
    have hlow : 2 * R + 1 ≤ ((2 * R + 1) / δ) * ‖v q₁‖ := by
      calc 2 * R + 1 = ((2 * R + 1) / δ) * δ := by field_simp
        _ ≤ ((2 * R + 1) / δ) * ‖v q₁‖ := by gcongr
    linarith
