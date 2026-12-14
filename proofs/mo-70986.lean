import OMAStatements.S_mo_70986

theorem OMA.solution : type_of% @OMA.S_mo_70986.main := by
  let R : ℝ := (Real.sqrt Real.pi)⁻¹
  let u : ℝ → ℝ := fun r => (r ^ 2 - Real.pi⁻¹) / 4 - (Real.log r - Real.log R) / (2 * Real.pi)
  let u' : ℝ → ℝ := fun r => r / 2 - (2 * Real.pi * r)⁻¹
  let u'' : ℝ → ℝ := fun r => 1 / 2 + (2 * Real.pi * r ^ 2)⁻¹
  have hpi : 0 < Real.pi := Real.pi_pos
  have hsq : 0 < Real.sqrt Real.pi := Real.sqrt_pos.mpr hpi
  have hR_pos : 0 < R := inv_pos.mpr hsq
  have hR_sq : R ^ 2 = Real.pi⁻¹ := by
    simp only [R, inv_pow, Real.sq_sqrt hpi.le]
  refine ⟨R, u, u', u'', hR_pos, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro r hr
    have h1 : HasDerivAt (fun x : ℝ => (x ^ 2 - Real.pi⁻¹) / 4) (r / 2) r := by
      have ha : HasDerivAt (fun x : ℝ => x ^ 2) (2 * r ^ (2 - 1)) r := hasDerivAt_pow 2 r
      have hb : HasDerivAt (fun x : ℝ => x ^ 2 - Real.pi⁻¹) (2 * r) r := by
        simpa using ha.sub_const Real.pi⁻¹
      have hc : HasDerivAt (fun x : ℝ => (x ^ 2 - Real.pi⁻¹) / 4) (2 * r / 4) r :=
        hb.div_const 4
      convert hc using 1
      ring
    have h2 : HasDerivAt (fun x : ℝ => (Real.log x - Real.log R) / (2 * Real.pi))
        ((2 * Real.pi * r)⁻¹) r := by
      have ha : HasDerivAt Real.log r⁻¹ r := Real.hasDerivAt_log hr.ne'
      have hb : HasDerivAt (fun x : ℝ => Real.log x - Real.log R) r⁻¹ r :=
        ha.sub_const (Real.log R)
      have hc : HasDerivAt (fun x : ℝ => (Real.log x - Real.log R) / (2 * Real.pi))
          (r⁻¹ / (2 * Real.pi)) r := hb.div_const (2 * Real.pi)
      convert hc using 1
      field_simp [hpi.ne', hr.ne']
    exact h1.sub h2
  · intro r hr
    have h1 : HasDerivAt (fun x : ℝ => x / 2) (1 / 2) r := by
      simpa using (hasDerivAt_id r).div_const 2
    have h2 : HasDerivAt (fun x : ℝ => (2 * Real.pi * x)⁻¹) (-(2 * Real.pi * r ^ 2)⁻¹) r := by
      have hne : 2 * Real.pi * r ≠ 0 := by positivity
      have ha : HasDerivAt (fun x : ℝ => 2 * Real.pi * x) (2 * Real.pi) r := by
        simpa using (hasDerivAt_id r).const_mul (2 * Real.pi)
      have hb : HasDerivAt (fun x : ℝ => (2 * Real.pi * x)⁻¹)
          (-(2 * Real.pi) / (2 * Real.pi * r) ^ 2) r := ha.inv hne
      convert hb using 1
      field_simp [hpi.ne', hr.ne']
    have h3 : HasDerivAt u' (1 / 2 - -(2 * Real.pi * r ^ 2)⁻¹) r := h1.sub h2
    convert h3 using 1
    ring
  · intro r hr
    simp only [u', u'']
    field_simp [hpi.ne', hr.ne']
    ring
  · simp only [u, hR_sq, sub_self, zero_div]
  · simp only [u']
    have hne : 2 * Real.pi * R ≠ 0 := by positivity
    rw [sub_eq_zero]
    field_simp [hpi.ne', hR_pos.ne']
    nlinarith [hR_sq, mul_inv_cancel₀ hpi.ne']
  · have hev : (fun r => 2 * Real.pi * r * u' r) =ᶠ[nhdsWithin 0 (Set.Ioi 0)]
        (fun r => Real.pi * r ^ 2 - 1) := by
      filter_upwards [self_mem_nhdsWithin] with r hr
      have hr_pos : 0 < r := hr
      simp only [u']
      field_simp [hpi.ne', hr_pos.ne']
    rw [Filter.tendsto_congr' hev]
    have hcont : Continuous (fun r : ℝ => Real.pi * r ^ 2 - 1) := by continuity
    have h0 : Filter.Tendsto (fun r : ℝ => Real.pi * r ^ 2 - 1) (nhds 0)
        (nhds (Real.pi * (0 : ℝ) ^ 2 - 1)) := hcont.tendsto 0
    have h1 : Real.pi * (0 : ℝ) ^ 2 - 1 = -1 := by ring
    rw [h1] at h0
    exact h0.mono_left nhdsWithin_le_nhds
