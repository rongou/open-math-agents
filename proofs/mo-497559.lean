import OMAStatements.S_mo_497559

open OMA.S_mo_497559

open Filter

theorem OMA.solution : type_of% @OMA.S_mo_497559.main := by
  have h2 : ∀ t, Real.sin (t / 2) = 0 →
      Tendsto (fun k => fejer k t) atTop atTop := by
    intro t ht
    have hfun : (fun k => fejer k t) = fun k : ℕ => (k : ℝ) := by
      funext k
      simp [fejer, ht]
    rw [hfun]
    exact tendsto_natCast_atTop_atTop
  refine ⟨?_, h2, ?_⟩
  · intro t ht
    have hs : 0 < Real.sin (t / 2) ^ 2 := by positivity
    have hup : ∀ k : ℕ, fejer k t ≤ (1 / (k : ℝ)) * (1 / Real.sin (t / 2) ^ 2) := by
      intro k
      simp only [fejer, if_neg ht]
      rw [div_pow]
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      exact div_le_div_of_nonneg_right (Real.sin_sq_le_one _) hs.le
    have hlow : ∀ k : ℕ, 0 ≤ fejer k t := by
      intro k
      simp only [fejer, if_neg ht]
      positivity
    have hlim : Tendsto (fun k : ℕ => (1 / (k : ℝ)) * (1 / Real.sin (t / 2) ^ 2)) atTop
        (nhds 0) := by
      have := (tendsto_const_div_atTop_nhds_zero_nat (1 : ℝ)).mul_const
        (1 / Real.sin (t / 2) ^ 2)
      simpa using this
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim hlow hup
  · rintro ⟨F, hF⟩
    have h0 := h2 0 (by simp)
    exact not_tendsto_nhds_of_tendsto_atTop h0 _ (hF 0)
