import OMAStatements.S_mo_271888

open OMA.S_mo_271888

theorem OMA.solution : type_of% @OMA.S_mo_271888.main := by
  intro γ hγ hne J r
  have hJ : J = ∫ t in (0 : ℝ)..1, deriv γ t / γ t := rfl
  have hr : r = γ 1 / γ 0 := rfl
  clear_value J r
  have hd : Differentiable ℝ γ := hγ.differentiable one_ne_zero
  have hcd : Continuous (deriv γ) := hγ.continuous_deriv le_rfl
  have hc : Continuous γ := hd.continuous
  obtain ⟨f, hf⟩ : ∃ f : ℝ → ℂ, f = fun t => deriv γ t / γ t := ⟨_, rfl⟩
  have fca : ∀ t ∈ Set.Icc (0:ℝ) 1, ContinuousAt f t := by
    intro t ht
    rw [hf]
    exact (hcd.continuousAt).div hc.continuousAt (hne t ht)
  have fco : ContinuousOn f (Set.Icc 0 1) := fun t ht => (fca t ht).continuousWithinAt
  have fmeasf : Measurable f := by
    rw [hf]
    exact hcd.measurable.div hc.measurable
  obtain ⟨G, hG⟩ : ∃ G : ℝ → ℂ, G = fun u => ∫ t in (0:ℝ)..u, f t := ⟨_, rfl⟩
  have hGd : ∀ x ∈ Set.Icc (0:ℝ) 1, HasDerivAt G (f x) x := by
    intro x hx
    rw [hG]
    apply intervalIntegral.integral_hasDerivAt_right
    · apply ContinuousOn.intervalIntegrable
      apply fco.mono
      rw [Set.uIcc_of_le hx.1]
      exact Set.Icc_subset_Icc le_rfl hx.2
    · exact fmeasf.aestronglyMeasurable.stronglyMeasurableAtFilter
    · exact fca x hx
  obtain ⟨F, hF⟩ : ∃ F : ℝ → ℂ, F = fun t => γ t * Complex.exp (-G t) := ⟨_, rfl⟩
  have hFd : ∀ x ∈ Set.Icc (0:ℝ) 1, HasDerivAt F 0 x := by
    intro x hx
    have h1 := (hd x).hasDerivAt
    have h2 := ((hGd x hx).neg).cexp
    have h3 : HasDerivAt (fun t => γ t * Complex.exp (-G t))
        (deriv γ x * Complex.exp (-G x) + γ x * (Complex.exp (-G x) * -f x)) x := h1.mul h2
    have hfx : γ x * f x = deriv γ x := by
      rw [hf]
      field_simp [hne x hx]
    have hz : deriv γ x * Complex.exp (-G x) + γ x * (Complex.exp (-G x) * -f x) = 0 := by
      linear_combination (-(Complex.exp (-G x))) * hfx
    rw [hz] at h3
    rw [hF]
    exact h3
  have hconst := constant_of_has_deriv_right_zero (f := F) (a := 0) (b := 1)
    (fun x hx => (hFd x hx).continuousAt.continuousWithinAt)
    (fun x hx => (hFd x (Set.Ico_subset_Icc_self hx)).hasDerivWithinAt) 1 ⟨zero_le_one, le_rfl⟩
  have hG0 : G 0 = 0 := by simp [hG]
  have hJG : J = G 1 := by rw [hJ, hG, hf]
  have h0 : γ 0 ≠ 0 := hne 0 ⟨le_rfl, zero_le_one⟩
  have h1 : γ 1 ≠ 0 := hne 1 ⟨zero_le_one, le_rfl⟩
  have hexp : Complex.exp J = r := by
    rw [hF] at hconst
    simp only [hG0, neg_zero, Complex.exp_zero, mul_one] at hconst
    rw [hr, hJG, eq_div_iff h0, ← hconst, Complex.exp_neg]
    field_simp
  have hr0 : r ≠ 0 := by rw [hr]; exact div_ne_zero h1 h0
  obtain ⟨k, hk⟩ := Complex.exp_eq_exp_iff_exists_int.mp (hexp.trans (Complex.exp_log hr0).symm)
  refine ⟨k, hk, fun h => ?_⟩
  rw [hk, add_sub_cancel_right]
  have := Complex.norm_log_one_add_half_le_self (z := r - 1) h
  simpa using this
