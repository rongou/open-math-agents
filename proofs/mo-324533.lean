import OMAStatements.S_mo_324533

open MeasureTheory

theorem OMA.solution : type_of% @OMA.S_mo_324533.main := by
  intro M _ _ μ _ Φ hΦ G₀ hG₀ hfin hsub U hU_open hU_ne hU_sub
  have himg : Φ '' G₀ = Φ.symm ⁻¹' G₀ := Equiv.image_eq_preimage_symm Φ.toEquiv G₀
  have hmeas_eq : μ (Φ '' G₀) = μ G₀ := by
    rw [himg]
    exact (hΦ.symm).measure_preimage hG₀.nullMeasurableSet
  have hdiff : μ (Φ '' G₀ \ G₀) = 0 := by
    rw [measure_diff hsub hG₀.nullMeasurableSet hfin.ne, hmeas_eq, tsub_self]
  have hpos : 0 < μ U := hU_open.measure_pos μ hU_ne
  have hle : μ U ≤ 0 := hdiff ▸ measure_mono hU_sub
  exact not_lt_of_ge hle hpos
