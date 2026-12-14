import OMAStatements.S_mo_180477

open MeasureTheory

open OMA.S_mo_180477 in
theorem OMA.solution : type_of% @OMA.S_mo_180477.main := by
  intro X _ μ _ f hf hint r hY
  set Y := {x | f x < r} with hYdef
  have hYm : MeasurableSet Y := measurableSet_lt hf measurable_const
  refine ⟨Y, rfl, hYm, hY, ?_⟩
  intro Z hZ hZμ
  have e1 := integral_inter_add_sdiff hYm hint.integrableOn (s := Z)
  have e2 := integral_inter_add_sdiff hZ hint.integrableOn (s := Y)
  have m1 := measure_inter_add_sdiff (μ := μ) Z hYm
  have m2 := measure_inter_add_sdiff (μ := μ) Y hZ
  have hm : μ (Z \ Y) = μ (Y \ Z) := by
    rw [Set.inter_comm] at m2
    have h : μ (Z ∩ Y) + μ (Z \ Y) = μ (Z ∩ Y) + μ (Y \ Z) := by rw [m1, m2, hY, hZμ]
    exact (ENNReal.add_right_inj (measure_ne_top μ _)).mp h
  have i1 : r * μ.real (Z \ Y) ≤ ∫ x in Z \ Y, f x ∂μ := by
    have := setIntegral_mono_on
      (integrableOn_const (measure_ne_top μ _)) hint.integrableOn (hZ.diff hYm)
      (fun x hx => by simpa [hYdef] using hx.2)
    simpa [setIntegral_const, mul_comm] using this
  have i2 : ∫ x in Y \ Z, f x ∂μ ≤ r * μ.real (Y \ Z) := by
    have := setIntegral_mono_on
      hint.integrableOn (integrableOn_const (measure_ne_top μ _)) (hYm.diff hZ)
      (fun x hx => le_of_lt hx.1)
    simpa [setIntegral_const, mul_comm] using this
  have hmr : μ.real (Z \ Y) = μ.real (Y \ Z) := by simp [Measure.real, hm]
  rw [Set.inter_comm] at e2
  rw [hmr] at i1
  linarith

