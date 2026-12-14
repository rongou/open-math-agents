import OMAStatements.S_mo_273014

open MeasureTheory OMA.S_mo_273014

theorem OMA.solution : type_of% @OMA.S_mo_273014.main := by
  refine ⟨Set.Ioo (3 / 5 : ℝ) (4 / 5 : ℝ), rfl, ?_, ?_⟩
  · rw [Real.volume_Ioo]
    rw [ENNReal.ofReal_pos]
    norm_num
  · intro u hu
    have h1u : 0 < 1 - u ^ 2 := by nlinarith [hu.1, hu.2]
    let s : ℝ := Real.sqrt (1 - u ^ 2)
    have hs_pos : 0 < s := Real.sqrt_pos.mpr h1u
    have hs_sq : s ^ 2 = 1 - u ^ 2 := Real.sq_sqrt h1u.le
    have hrad : ∀ t : ℝ, radialSq u t = (1 / 8 : ℝ) ^ 2 - (1 / 4 : ℝ) * s * t + t ^ 2 := by
      intro t
      unfold radialSq
      change (1 / 8 - s * t) ^ 2 + (u * t) ^ 2 = _
      nlinarith [hs_sq]
    let T : ℝ := (1 / 4 : ℝ) * s
    refine ⟨T, by positivity, ?_, ?_⟩
    · rw [hrad T]
      dsimp only [T]
      ring
    · intro t ht
      rw [hrad t]
      refine ⟨?_, ?_⟩
      · have hsq_nn : 0 ≤ (t - T / 2) ^ 2 := sq_nonneg _
        have hmin : (1 / 8 : ℝ) ^ 2 - (1 / 4 : ℝ) * s * t + t ^ 2 =
            (t - T / 2) ^ 2 + u ^ 2 / 64 := by
          dsimp only [T]
          nlinarith [hs_sq]
        rw [hmin]
        nlinarith [hu.1]
      · have hfac : (1 / 8 : ℝ) ^ 2 - (1 / 4 : ℝ) * s * t + t ^ 2 - (1 / 8 : ℝ) ^ 2 =
            t * (t - T) := by
          dsimp only [T]
          ring
        have hneg : t * (t - T) < 0 := mul_neg_of_pos_of_neg ht.1 (sub_neg.mpr ht.2)
        linarith
