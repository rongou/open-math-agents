import OMAStatements.S_mo_337541

open OMA.S_mo_337541

open MeasureTheory Set

namespace OMA.P_mo_337541

lemma hmeas : Measurable target := by
  unfold target
  exact Measurable.ite measurableSet_Iio measurable_const measurable_const

lemma hprob : IsProbabilityMeasure inputLaw := by
  unfold inputLaw
  constructor
  rw [Measure.restrict_apply MeasurableSet.univ, univ_inter, Real.volume_Icc]
  norm_num

lemma htarget : (inputLaw.map target {0}).toReal = 1 / 2 := by
  rw [Measure.map_apply hmeas (measurableSet_singleton 0)]
  have hpre : target ⁻¹' {0} = Iio (1 / 2) := by
    ext x
    simp only [mem_preimage, mem_singleton_iff, mem_Iio, target]
    split_ifs with h
    · simp only [true_iff]; exact h
    · simp only [one_ne_zero, false_iff]; exact h
  rw [hpre]
  unfold inputLaw
  rw [Measure.restrict_apply measurableSet_Iio]
  have : Iio (1 / 2 : ℝ) ∩ Icc 0 1 = Ico 0 (1 / 2) := by
    ext x
    simp only [mem_inter_iff, mem_Iio, mem_Icc, mem_Ico]
    constructor
    · rintro ⟨h1, h2, h3⟩
      exact ⟨h2, h1⟩
    · rintro ⟨h1, h2⟩
      exact ⟨h2, h1, by linarith⟩
  rw [this, Real.volume_Ico]
  norm_num

end OMA.P_mo_337541

open OMA.P_mo_337541 in
theorem OMA.solution : type_of% @OMA.S_mo_337541.main := by
  refine ⟨hmeas, hprob, fun p => ⟨{0}, measurableSet_singleton 0, ?_⟩⟩
  rw [htarget]
  have hpm : Measurable (fun x => p.eval x) := p.continuous.measurable
  rw [Measure.map_apply hpm (measurableSet_singleton 0)]
  by_cases hp : p = 0
  · subst hp
    have : (fun x : ℝ => (0 : Polynomial ℝ).eval x) ⁻¹' {0} = univ := by
      ext x
      simp
    rw [this]
    have := hprob
    rw [measure_univ]
    norm_num [abs_of_neg]
  · have hfin : Set.Finite ((fun x : ℝ => p.eval x) ⁻¹' {0}) := by
      have := Polynomial.finite_setOf_isRoot hp
      exact this
    have h0 : inputLaw ((fun x : ℝ => p.eval x) ⁻¹' {0}) = 0 := by
      unfold inputLaw
      rw [Measure.restrict_apply (hfin.measurableSet)]
      exact measure_mono_null inter_subset_left (hfin.measure_zero volume)
    rw [h0]
    norm_num [abs_of_pos]
