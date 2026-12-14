import OMAStatements.S_mo_485951

open MeasureTheory Set Filter ProbabilityTheory
open scoped Topology

theorem OMA.solution : type_of% @OMA.S_mo_485951.main := by
  intro μ hμ hn
  let F := cdf μ
  have hc : Continuous (F : ℝ → ℝ) := by
    apply continuous_iff_continuousAt.mpr
    intro x
    apply F.mono.continuousAt_iff_leftLim_eq_rightLim.mpr
    rw [F.rightLim_eq]
    have h := F.measure_singleton x
    change (cdf μ).measure {x} = _ at h
    rw [measure_cdf μ, measure_singleton] at h
    have h₁ := ENNReal.ofReal_eq_zero.mp h.symm
    have h₂ := F.mono.leftLim_le (le_refl x)
    linarith
  have hlow (t : Ioo (0 : ℝ) 1) : ∃ x : ℝ, F x < t.val := by
    exact ((tendsto_cdf_atBot μ).eventually_lt tendsto_const_nhds t.property.1).exists
  have hhigh (t : Ioo (0 : ℝ) 1) : ∃ x : ℝ, t.val < F x := by
    exact (tendsto_const_nhds.eventually_lt (tendsto_cdf_atTop μ) t.property.2).exists
  let S (t : Ioo (0 : ℝ) 1) := {x : ℝ | t.val ≤ F x}
  have hne (t : Ioo (0 : ℝ) 1) : (S t).Nonempty := by
    obtain ⟨x,hx⟩ := hhigh t
    exact ⟨x,hx.le⟩
  have hb (t : Ioo (0 : ℝ) 1) : BddBelow (S t) := by
    obtain ⟨x,hx⟩ := hlow t
    refine ⟨x, fun y hy => ?_⟩
    change t.val ≤ F y at hy
    by_contra! hh
    exact (not_lt_of_ge (hy.trans (F.mono hh.le))) hx
  let e (t : Ioo (0 : ℝ) 1) : ℝ := sInf (S t)
  have hmem (t : Ioo (0 : ℝ) 1) : t.val ≤ F (e t) := by
    have hs : IsClosed (S t) := isClosed_le continuous_const hc
    exact hs.csInf_mem (hne t) (hb t)
  have he (t : Ioo (0 : ℝ) 1) (x : ℝ) : e t ≤ x ↔ t.val ≤ F x := by
    constructor
    · intro h
      exact (hmem t).trans (F.mono h)
    · intro h
      exact csInf_le (hb t) h
  have heq (t : Ioo (0 : ℝ) 1) : F (e t) = t.val := by
    obtain ⟨x,hx⟩ := hlow t
    obtain ⟨y,hy⟩ := hhigh t
    obtain ⟨z,hz⟩ := mem_range_of_exists_le_of_exists_ge hc ⟨x,hx.le⟩ ⟨y,hy.le⟩
    exact le_antisymm ((F.mono ((he t z).2 hz.ge)).trans hz.le) (hmem t)
  have hm : Measurable e := by
    apply measurable_of_Iic
    intro x
    have hh : e ⁻¹' Iic x = (Subtype.val : Ioo (0 : ℝ) 1 → ℝ) ⁻¹' Iic (F x) := by
      ext t
      exact he t x
    rw [hh]
    exact measurable_subtype_coe measurableSet_Iic
  have hi : Function.Injective e := by
    intro a b hab
    apply Subtype.ext
    rw [← heq a, ← heq b, hab]
  letI : PolishSpace (Ioo (0 : ℝ) 1) := isOpen_Ioo.polishSpace
  refine ⟨e, hm.measurableEmbedding hi, ?_⟩
  symm
  apply Measure.ext_of_Iic
  intro x
  rw [Measure.map_apply hm measurableSet_Iic, (MeasurableEmbedding.subtype_coe measurableSet_Ioo).comap_apply, ← ofReal_cdf μ x]
  have hx : (Subtype.val : Ioo (0 : ℝ) 1 → ℝ) '' (e ⁻¹' Iic x) = Ioo 0 1 ∩ Iic (F x) := by
    ext y
    constructor
    · rintro ⟨t,ht,rfl⟩
      exact ⟨t.property,(he t x).1 ht⟩
    · rintro ⟨hy,hy'⟩
      exact ⟨⟨y,hy⟩,(he ⟨y,hy⟩ x).2 hy',rfl⟩
  rw [hx]
  have hle := cdf_le_one μ x
  by_cases hlt : F x < 1
  · have hh : Ioo (0 : ℝ) 1 ∩ Iic (F x) = Ioc 0 (F x) := by
      ext y
      simp only [mem_inter_iff, mem_Ioo, mem_Iic, mem_Ioc]
      constructor
      · tauto
      · intro h
        exact ⟨⟨h.1,h.2.trans_lt hlt⟩,h.2⟩
    rw [hh, Real.volume_Ioc, sub_zero]
  · have hh : F x = 1 := le_antisymm hle (le_of_not_gt hlt)
    change ENNReal.ofReal (F x) = volume (Ioo 0 1 ∩ Iic (F x))
    rw [hh, inter_eq_left.mpr (fun y hy => hy.2.le), Real.volume_Ioo, sub_zero]
