import OMAStatements.S_mo_302546
import Mathlib
-- Credit: @pankajarm

open MeasureTheory

theorem OMA.S302546.measEq :
    ((volume : Measure (ℝ × ℝ)).restrict (Set.Ioo (0 : ℝ) 1 ×ˢ Set.Ioo (0 : ℝ) 1)) =
      ((volume : Measure ℝ).restrict (Set.Ioo (0 : ℝ) 1)).prod
        ((volume : Measure ℝ).restrict (Set.Ioo (0 : ℝ) 1)) := by
  rw [Measure.prod_restrict, ← Measure.volume_eq_prod]

theorem OMA.S302546.intOn (f : ℝ × ℝ → ℝ) (hf : Continuous f) :
    Integrable f ((volume : Measure (ℝ × ℝ)).restrict (Set.Ioo (0 : ℝ) 1 ×ˢ Set.Ioo (0 : ℝ) 1)) := by
  have h : IntegrableOn f (Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1) volume :=
    hf.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)
  exact h.mono_set (Set.prod_mono Set.Ioo_subset_Icc_self Set.Ioo_subset_Icc_self)

theorem OMA.S302546.slice (u : ℝ × ℝ → ℝ × ℝ) (hu : ContDiff ℝ 1 u)
    (hs : tsupport u ⊆ Set.Ioo (0 : ℝ) 1 ×ˢ Set.Ioo (0 : ℝ) 1) (y : ℝ) :
    ∫ x in Set.Ioo (0 : ℝ) 1, (fderiv ℝ u (x, y) (1, 0)).1 = 0 := by
  have hd : ∀ x : ℝ, HasDerivAt (fun t : ℝ => (u (t, y)).1) (fderiv ℝ u (x, y) (1, 0)).1 x := by
    intro x
    have h1 : HasDerivAt (fun t : ℝ => (t, y)) ((1 : ℝ), (0 : ℝ)) x :=
      (hasDerivAt_id x).prodMk (hasDerivAt_const x y)
    have h2 : HasFDerivAt u (fderiv ℝ u (x, y)) (x, y) :=
      ((hu.differentiable one_ne_zero) (x, y)).hasFDerivAt
    have h3 := h2.comp_hasDerivAt x h1
    exact (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt x h3
  have hc : Continuous fun x : ℝ => (fderiv ℝ u (x, y) (1, 0)).1 := by
    have := hu.continuous_fderiv one_ne_zero
    fun_prop
  have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := 0) (b := 1)
    (fun x _ => hd x) (hc.intervalIntegrable 0 1)
  rw [intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo] at hFTC
  rw [hFTC]
  have z1 : u (1, y) = 0 := image_eq_zero_of_notMem_tsupport (fun h => by
    have := (hs h).1; simp at this)
  have z0 : u (0, y) = 0 := image_eq_zero_of_notMem_tsupport (fun h => by
    have := (hs h).1; simp at this)
  simp [z1, z0]

theorem OMA.S302546.cosSq :
    ∫ y in Set.Ioo (0 : ℝ) 1, Real.cos (2 * Real.pi * y) ^ 2 = 1 / 2 := by
  rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le zero_le_one]
  rw [intervalIntegral.integral_comp_mul_left (fun x => Real.cos x ^ 2)
    (by positivity : (2 * Real.pi) ≠ 0), integral_cos_sq]
  simp
  field_simp

theorem OMA.solution : type_of% @OMA.S_mo_302546.main := by
  intro q hq u hu hcs hs
  set μ := ((volume : Measure (ℝ × ℝ)).restrict (Set.Ioo (0 : ℝ) 1 ×ˢ Set.Ioo (0 : ℝ) 1)) with hμ
  set g : ℝ × ℝ → ℝ := fun x => (fderiv ℝ u x (1, 0)).1 with hg
  set c : ℝ × ℝ → ℝ := fun x => Real.cos (2 * Real.pi * x.2) with hc
  have gc : Continuous g := by
    have := hu.continuous_fderiv one_ne_zero
    fun_prop
  have cc : Continuous c := by fun_prop
  have hprob : IsProbabilityMeasure μ := by
    constructor
    rw [hμ, Measure.restrict_apply_univ, Measure.volume_eq_prod, Measure.prod_prod]
    simp
  have I1 : ∫ x, g x * c x ∂μ = 0 := by
    rw [hμ, OMA.S302546.measEq, integral_prod_symm]
    · apply integral_eq_zero_of_ae
      refine Filter.Eventually.of_forall (fun y => ?_)
      simp only [hg, hc, Pi.zero_apply]
      rw [integral_mul_const, OMA.S302546.slice u hu hs y, zero_mul]
    · rw [← OMA.S302546.measEq]; exact OMA.S302546.intOn _ (gc.mul cc)
  have I2 : ∫ x, c x * c x ∂μ = 1 / 2 := by
    rw [hμ, OMA.S302546.measEq, integral_prod_symm]
    · simp only [hc, integral_const, smul_eq_mul]
      simp only [Measure.real, Measure.restrict_apply_univ, Real.volume_Ioo, sub_zero,
        ENNReal.toReal_ofReal zero_le_one, one_mul]
      rw [← OMA.S302546.cosSq]
      congr 1; funext y; ring
    · rw [← OMA.S302546.measEq]; exact OMA.S302546.intOn _ (cc.mul cc)
  set h : ℝ × ℝ → ℝ := fun x => g x - c x with hh
  have hint : Integrable h μ := OMA.S302546.intOn _ (gc.sub cc)
  have I3 : ∫ x, h x * c x ∂μ = -(1 / 2) := by
    have e : (fun x => h x * c x) = fun x => g x * c x - c x * c x := by
      funext x; simp only [hh]; ring
    rw [e, integral_sub (OMA.S302546.intOn (fun x => g x * c x) (gc.mul cc)) (OMA.S302546.intOn (fun x => c x * c x) (cc.mul cc)), I1, I2]
    ring
  have hle : ‖∫ x, h x * c x ∂μ‖ ≤ ∫ x, ‖h x‖ ∂μ := by
    apply norm_integral_le_of_norm_le hint.norm
    refine Filter.Eventually.of_forall (fun x => ?_)
    rw [norm_mul]
    have : ‖c x‖ ≤ 1 := by simp only [hc, Real.norm_eq_abs]; exact Real.abs_cos_le_one _
    calc ‖h x‖ * ‖c x‖ ≤ ‖h x‖ * 1 := by gcongr
      _ = ‖h x‖ := mul_one _
  rw [I3] at hle
  have h1 : ENNReal.ofReal (1 / 2) ≤ eLpNorm h 1 μ := by
    rw [eLpNorm_one_eq_lintegral_enorm, ← ofReal_integral_norm_eq_lintegral_enorm hint]
    apply ENNReal.ofReal_le_ofReal
    simpa using hle
  exact h1.trans (eLpNorm_le_eLpNorm_of_exponent_le hq hint.aestronglyMeasurable)
