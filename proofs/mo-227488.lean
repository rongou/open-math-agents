import OMAStatements.S_mo_227488

open OMA.S_mo_227488

theorem OMA.solution : type_of% @OMA.S_mo_227488.main := by
  intro r hr0 hr1 t θ
  have hcont : Continuous (fun s : ℝ => Real.sqrt (1 - r ^ 2 * Real.sin s ^ 2)) := by
    fun_prop
  have hb : HasDerivAt (fun t' => bProfile r t')
      (Real.sqrt (1 - r ^ 2 * Real.sin t ^ 2)) t :=
    intervalIntegral.integral_hasDerivAt_right
      (hcont.intervalIntegrable 0 t)
      (hcont.stronglyMeasurableAtFilter MeasureTheory.volume (nhds t))
      hcont.continuousAt
  have ha : HasDerivAt (fun t' => aProfile r t') (-(r * Real.sin t)) t := by
    have h := (Real.hasDerivAt_cos t).const_mul r
    simpa [aProfile, mul_neg] using h
  have hPhi_t : HasDerivAt (fun t' => surfacePhi r t' θ)
      (-(r * Real.sin t) * Real.cos θ, -(r * Real.sin t) * Real.sin θ,
        Real.sqrt (1 - r ^ 2 * Real.sin t ^ 2)) t :=
    (ha.mul_const (Real.cos θ)).prodMk ((ha.mul_const (Real.sin θ)).prodMk hb)
  have hPhi_θ : HasDerivAt (fun θ' => surfacePhi r t θ')
      (-(aProfile r t * Real.sin θ), aProfile r t * Real.cos θ, 0) θ := by
    have h1 : HasDerivAt (fun θ' => aProfile r t * Real.cos θ')
        (-(aProfile r t * Real.sin θ)) θ := by
      have h := (Real.hasDerivAt_cos θ).const_mul (aProfile r t)
      simpa [mul_neg] using h
    have h2 : HasDerivAt (fun θ' => aProfile r t * Real.sin θ')
        (aProfile r t * Real.cos θ) θ :=
      (Real.hasDerivAt_sin θ).const_mul (aProfile r t)
    have h3 : HasDerivAt (fun _ : ℝ => bProfile r t) 0 θ := hasDerivAt_const θ (bProfile r t)
    exact h1.prodMk (h2.prodMk h3)
  refine ⟨_, _, hPhi_t, hPhi_θ, ?_, ?_, ?_⟩
  · have hnonneg : 0 ≤ 1 - r ^ 2 * Real.sin t ^ 2 := by
      have hr2 : r ^ 2 ≤ 1 := by nlinarith
      have hs2 : Real.sin t ^ 2 ≤ 1 := Real.sin_sq_le_one t
      have hs0 : 0 ≤ Real.sin t ^ 2 := sq_nonneg _
      nlinarith
    rw [Real.sq_sqrt hnonneg]
    have hcs := Real.cos_sq_add_sin_sq θ
    nlinarith
  · ring
  · have hcs := Real.cos_sq_add_sin_sq θ
    simp only [aProfile]
    nlinarith
