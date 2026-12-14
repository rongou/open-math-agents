import OMAStatements.S_mo_224130
open OMA.S_mo_224130
open MeasureTheory ProbabilityTheory Set Filter

theorem OMA.solution : type_of% @OMA.S_mo_224130.main := by
  intro μ _ _
  classical
  let f : ℝ → ℝ := cdf μ
  let ν : Measure ℝ := volume.restrict (Icc 0 1)
  have hmono : Monotone f := monotone_cdf μ
  have hf : Continuous f := by
    apply continuous_iff_continuousAt.mpr
    intro x
    apply hmono.continuousAt_iff_leftLim_eq_rightLim.mpr
    have hright : Function.rightLim f x = f x :=
      ((cdf μ).right_continuous x).rightLim_eq
    have hz : ENNReal.ofReal (f x - Function.leftLim f x) = 0 := by
      change ENNReal.ofReal ((cdf μ) x - Function.leftLim (cdf μ) x) = 0
      rw [← StieltjesFunction.measure_singleton, measure_cdf, measure_singleton]
    rw [hright]
    exact le_antisymm (hmono.leftLim_le le_rfl)
      (sub_nonpos.mp (ENNReal.ofReal_eq_zero.mp hz))
  have hends (y : ℝ) (hy : y ∈ Ioo (0 : ℝ) 1) :
      ∃ a b : ℝ, f a < y ∧ y < f b := by
    have hl : ∀ᶠ x in (atBot : Filter ℝ), f x < y :=
      (tendsto_order.mp (tendsto_cdf_atBot μ)).2 y hy.1
    have hu : ∀ᶠ x in (atTop : Filter ℝ), y < f x :=
      (tendsto_order.mp (tendsto_cdf_atTop μ)).1 y hy.2
    obtain ⟨a, ha⟩ := hl.exists
    obtain ⟨b, hb⟩ := hu.exists
    exact ⟨a, b, ha, hb⟩
  let A (y : ℝ) : Set ℝ := {x | y ≤ f x}
  let g (y : ℝ) : ℝ := if y ∈ Ioo (0 : ℝ) 1 then sInf (A y) else 0
  have hmin (y : ℝ) (hy : y ∈ Ioo (0 : ℝ) 1) : IsLeast (A y) (g y) := by
    obtain ⟨a, b, ha, hb⟩ := hends y hy
    have hne : (A y).Nonempty := ⟨b, hb.le⟩
    have hbd : BddBelow (A y) := by
      refine ⟨a, fun z hz => le_of_not_gt fun hza => ?_⟩
      exact (not_le_of_gt (lt_of_le_of_lt (hmono hza.le) ha)) hz
    have hclosed : IsClosed (A y) := isClosed_le continuous_const hf
    rw [show g y = sInf (A y) from if_pos hy]
    exact ⟨hclosed.csInf_mem hne hbd, fun z hz => csInf_le hbd hz⟩
  have hle (y : ℝ) (hy : y ∈ Ioo (0 : ℝ) 1) (x : ℝ) :
      g y ≤ x ↔ y ≤ f x := by
    have hmem : y ≤ f (g y) := (hmin y hy).1
    exact ⟨fun h => hmem.trans (hmono h), fun h => (hmin y hy).2 h⟩
  have hval (y : ℝ) (hy : y ∈ Ioo (0 : ℝ) 1) : f (g y) = y := by
    obtain ⟨a, b, ha, hb⟩ := hends y hy
    have hab : a ≤ b := le_of_not_gt fun hba =>
      (not_lt_of_ge (hmono hba.le)) (ha.trans hb)
    obtain ⟨z, _, hz⟩ := intermediate_value_Icc hab hf.continuousOn
      (show y ∈ Icc (f a) (f b) from ⟨ha.le, hb.le⟩)
    have hgz : g y ≤ z := (hle y hy z).2 hz.ge
    exact le_antisymm ((hmono hgz).trans hz.le) (hmin y hy).1
  have hg : Measurable g := by
    apply measurable_of_Iic
    intro x
    have hpre : g ⁻¹' Iic x =
        (Ioo 0 1 ∩ Iic (f x)) ∪ ((Ioo 0 1)ᶜ ∩ {y : ℝ | (0 : ℝ) ≤ x}) := by
      ext y
      by_cases hy : y ∈ Ioo (0 : ℝ) 1
      · simp [hy, hle y hy x]
      · have hgy : g y = 0 := if_neg hy
        simp [hy, hgy]
    rw [hpre]
    apply MeasurableSet.union (measurableSet_Ioo.inter measurableSet_Iic)
    by_cases hx : (0 : ℝ) ≤ x <;> simp [hx]
  have hν : ∀ᵐ y ∂ν, y ∈ Ioo (0 : ℝ) 1 := by
    apply (ae_restrict_iff' measurableSet_Icc).2
    filter_upwards [Ioo_ae_eq_Icc (μ := (volume : Measure ℝ)) (a := 0) (b := 1)] with y hy
    exact fun hy' => Eq.mpr hy hy'
  have hgmap : ν.map g = μ := by
    symm
    apply Measure.ext_of_Iic
    intro x
    rw [Measure.map_apply hg measurableSet_Iic]
    have hsets : (g ⁻¹' Iic x) =ᵐ[ν] Iic (f x) := by
      filter_upwards [hν] with y hy
      exact propext (hle y hy x)
    rw [measure_congr hsets]
    change μ (Iic x) = (volume.restrict (Icc 0 1)) (Iic (f x))
    rw [Measure.restrict_apply measurableSet_Iic]
    have hinter : Iic (f x) ∩ Icc 0 1 = Icc 0 (f x) := by
      ext y
      simp only [mem_inter_iff, mem_Iic, mem_Icc]
      exact ⟨fun h => ⟨h.2.1, h.1⟩,
        fun h => ⟨h.2, h.1, h.2.trans (cdf_le_one μ x)⟩⟩
    rw [hinter, Real.volume_Icc, sub_zero]
    change μ (Iic x) = ENNReal.ofReal ((cdf μ) x)
    rw [cdf_eq_real]
    exact (ENNReal.ofReal_toReal (measure_ne_top μ _)).symm
  have hfg : ∀ᵐ y ∂ν, f (g y) = y := hν.mono fun y hy => hval y hy
  have hfmap : μ.map f = ν := by
    rw [← hgmap, Measure.map_map hf.measurable hg]
    calc
      ν.map (f ∘ g) = ν.map id := Measure.map_congr hfg
      _ = ν := Measure.map_id
  refine ⟨f, g, hf.measurable, hg, hfmap, hgmap, ?_, hfg⟩
  rw [← hgmap]
  exact (ae_map_iff hg.aemeasurable (measurableSet_eq_fun
    (hg.comp hf.measurable) measurable_id)).2
    (hfg.mono fun y hy => congrArg g hy)
