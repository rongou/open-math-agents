import OMAStatements.S_mo_242039

open Filter MeasureTheory Set
open scoped ENNReal Topology

namespace OMA.Mo242039

open OMA.S_mo_242039

private theorem closedHalf : IsClosed halfPlane :=
  isClosed_le continuous_fst continuous_const

private theorem convexHalf : Convex ℝ halfPlane := by
  exact convex_halfSpace_le (LinearMap.fst ℝ ℝ ℝ).isLinear 0

private theorem closedLp (p : ℝ≥0∞) [Fact (1 ≤ p)] : IsClosed (lpBall p) :=
  Metric.isClosed_closedBall.preimage (WithLp.prod_continuous_toLp p ℝ ℝ)

private theorem convexLp (p : ℝ≥0∞) [Fact (1 ≤ p)] : Convex ℝ (lpBall p) :=
  (convex_closedBall (0 : WithLp p (ℝ × ℝ)) 1).linear_preimage
    (WithLp.linearEquiv p ℝ (ℝ × ℝ)).symm.toLinearMap

private theorem enlarged_eq (p : ℝ≥0∞) [Fact (1 ≤ p)] {r : ℝ} (hr : 0 ≤ r) :
    enlarged (lpBall p) r = {z | z.1 ≤ r} := by
  have normBall (b : ℝ × ℝ) : b ∈ lpBall p ↔ ‖WithLp.toLp p b‖ ≤ 1 := by
    change dist (WithLp.toLp p b) 0 ≤ 1 ↔ _
    rw [dist_zero_right]
  ext z
  constructor
  · rintro ⟨a, ha, b, hb, rfl⟩
    have h := (WithLp.norm_fst_le ℝ (WithLp.toLp p b)).trans ((normBall b).mp hb)
    change ‖b.1‖ ≤ 1 at h
    have hb' : b.1 ≤ 1 := (le_abs_self _).trans (by simpa [Real.norm_eq_abs] using h)
    change a.1 ≤ 0 at ha
    change a.1 + r * b.1 ≤ r
    nlinarith [mul_le_mul_of_nonneg_left hb' hr]
  · intro hz
    change z.1 ≤ r at hz
    refine ⟨(z.1 - r, z.2), ?_, (1, 0), ?_, ?_⟩
    · exact sub_nonpos.mpr hz
    · rw [normBall, WithLp.norm_toLp_fst]
      simp
    · ext <;> simp

private noncomputable def g (x : ℝ) : ℝ :=
  3 + Real.sin (Real.log x) + Real.cos (Real.log x)

private theorem g_lower (x : ℝ) : 1 ≤ g x := by
  unfold g
  linarith [Real.neg_one_le_sin (Real.log x), Real.neg_one_le_cos (Real.log x)]

private theorem g_upper (x : ℝ) : g x ≤ 5 := by
  unfold g
  linarith [Real.sin_le_one (Real.log x), Real.cos_le_one (Real.log x)]

private noncomputable def cutoff (x : ℝ) : ℝ :=
  max 0 (min 1 (2 - |x|))

private theorem cutoff_eq_one {x : ℝ} (hx : |x| ≤ 1) : cutoff x = 1 := by
  rw [cutoff, min_eq_left (by linarith), max_eq_right (by norm_num)]

private noncomputable def a (x : ℝ) : ℝ :=
  if x = 0 then 0 else cutoff x * g |x|

private theorem a_nonneg (x : ℝ) : 0 ≤ a x := by
  unfold a
  split_ifs
  · exact le_rfl
  · exact mul_nonneg (le_max_left _ _) (by linarith [g_lower |x|])

private theorem a_upper (x : ℝ) : a x ≤ 5 := by
  unfold a
  split_ifs
  · norm_num
  · have hc : cutoff x ≤ 1 := max_le (by norm_num) (min_le_left _ _)
    calc
      cutoff x * g |x| ≤ 1 * g |x| :=
        mul_le_mul_of_nonneg_right hc (by linarith [g_lower |x|])
      _ ≤ 5 := by simpa using g_upper |x|

private theorem a_zero {x : ℝ} (hx : 2 ≤ |x|) : a x = 0 := by
  have hc : cutoff x = 0 := max_eq_left ((min_le_right _ _).trans (sub_nonpos.mpr hx))
  simp [a, hc]

private theorem measurable_a : Measurable a := by
  unfold a cutoff g
  apply Measurable.ite (measurableSet_singleton (0 : ℝ)) measurable_const
  fun_prop

private theorem continuousAt_a {x : ℝ} (hx : x ≠ 0) : ContinuousAt a x := by
  have h : ContinuousAt (fun y : ℝ => cutoff y * g |y|) x := by
    unfold cutoff g
    have he : ContinuousAt (fun y : ℝ => Real.log |y|) x :=
      (Real.continuousAt_log (abs_ne_zero.mpr hx)).comp continuous_abs.continuousAt
    fun_prop
  apply h.congr
  filter_upwards [isOpen_ne.mem_nhds hx] with y hy
  simp [a, show y ≠ 0 from hy]

private noncomputable def bump (y : ℝ) : ℝ := max 0 (1 - |y|)

private theorem continuous_bump : Continuous bump := by
  unfold bump
  fun_prop

private theorem bump_nonneg (y : ℝ) : 0 ≤ bump y := le_max_left _ _

private theorem bump_upper (y : ℝ) : bump y ≤ 1 :=
  max_le (by norm_num) (by linarith [abs_nonneg y])

private noncomputable def density (z : ℝ × ℝ) : ℝ :=
  a z.1 * (|z.1| * bump (|z.1| * z.2))

private theorem density_nonneg (z : ℝ × ℝ) : 0 ≤ density z :=
  mul_nonneg (a_nonneg _) (mul_nonneg (abs_nonneg _) (bump_nonneg _))

private theorem density_upper (z : ℝ × ℝ) : density z ≤ 5 * |z.1| := by
  have h : |z.1| * bump (|z.1| * z.2) ≤ |z.1| := by
    simpa using mul_le_mul_of_nonneg_left (bump_upper (|z.1| * z.2)) (abs_nonneg z.1)
  exact (mul_le_mul_of_nonneg_left h (a_nonneg _)).trans
    (mul_le_mul_of_nonneg_right (a_upper _) (abs_nonneg _))

private theorem density_continuous : Continuous density := by
  rw [continuous_iff_continuousAt]
  intro z
  by_cases hz : z.1 = 0
  · have hz' : density z = 0 := by simp [density, hz]
    change Tendsto density (𝓝 z) (𝓝 (density z))
    rw [hz']
    apply squeeze_zero density_nonneg density_upper
    have h : Continuous (fun w : ℝ × ℝ => (5 : ℝ) * |w.1|) := by fun_prop
    have h' := h.continuousAt (x := z)
    change Tendsto _ _ (𝓝 (5 * |z.1|)) at h'
    simpa [hz] using h'
  · unfold density
    have ha : ContinuousAt (fun w : ℝ × ℝ => a w.1) z :=
      (continuousAt_a hz).comp continuous_fst.continuousAt
    have hb : Continuous (fun w : ℝ × ℝ => |w.1| * w.2) := by fun_prop
    exact ha.mul (continuous_abs.continuousAt.comp continuous_fst.continuousAt |>.mul
      (continuous_bump.continuousAt.comp hb.continuousAt))

private noncomputable def mass : ℝ≥0∞ :=
  ∫⁻ y : ℝ, ENNReal.ofReal (bump y)

private theorem measurable_bump : Measurable (fun y => ENNReal.ofReal (bump y)) :=
  continuous_bump.measurable.ennreal_ofReal

private theorem lintegral_bounded {f : ℝ → ℝ} {s : Set ℝ} (hs : MeasurableSet s)
    {C : ℝ} (h : ∀ x, f x ≤ C) (hzero : ∀ x ∉ s, f x = 0) :
    (∫⁻ x, ENNReal.ofReal (f x)) ≤ ENNReal.ofReal C * volume s := by
  rw [← setLIntegral_const, ← lintegral_indicator hs]
  apply lintegral_mono
  intro x
  by_cases hx : x ∈ s
  · rw [indicator_of_mem hx]
    exact ENNReal.ofReal_le_ofReal (h x)
  · simp [hx, hzero x hx]

private theorem mass_finite : mass < ∞ := by
  refine lt_of_le_of_lt (lintegral_bounded (s := Icc (-1) 1) measurableSet_Icc
    bump_upper ?_) ?_
  · intro x hx
    have habs : 1 ≤ |x| := by
      by_contra! h
      rw [abs_lt] at h
      exact hx ⟨h.1.le, h.2.le⟩
    exact max_eq_left (sub_nonpos.mpr habs)
  · rw [Real.volume_Icc]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top

private theorem mass_pos : 0 < mass := by
  rw [mass, lintegral_pos_iff_support measurable_bump]
  have hs : Ioo (-1 : ℝ) 1 ⊆ Function.support (fun y => ENNReal.ofReal (bump y)) := by
    intro x hx
    have h : |x| < 1 := abs_lt.mpr hx
    exact ne_of_gt (ENNReal.ofReal_pos.mpr ((sub_pos.mpr h).trans_le (le_max_right _ _)))
  refine lt_of_lt_of_le ?_ (measure_mono hs)
  rw [Real.volume_Ioo, ENNReal.ofReal_pos]
  norm_num

private theorem bump_scale {c : ℝ} (hc : 0 < c) :
    (∫⁻ y : ℝ, ENNReal.ofReal c * ENNReal.ofReal (bump (c * y))) = mass := by
  have hm : Measurable (fun y : ℝ => c * y) := by fun_prop
  have hv := Real.smul_map_volume_mul_left hc.ne'
  rw [abs_of_pos hc] at hv
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, mass,
    ← lintegral_map' (f := fun y => ENNReal.ofReal (bump y))
      measurable_bump.aemeasurable hm.aemeasurable]
  change ENNReal.ofReal c • (∫⁻ y : ℝ, ENNReal.ofReal (bump y)
    ∂Measure.map (fun y => c * y) volume) = _
  rw [← lintegral_smul_measure, hv]

private theorem slice (x : ℝ) :
    (∫⁻ y : ℝ, ENNReal.ofReal (density (x, y))) = mass * ENNReal.ofReal (a x) := by
  by_cases hx : x = 0
  · simp [hx, a, density]
  · simp only [density, ENNReal.ofReal_mul (a_nonneg x), ENNReal.ofReal_mul (abs_nonneg x)]
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
      bump_scale (abs_pos.mpr hx), mul_comm]

private noncomputable def μ : Measure (ℝ × ℝ) :=
  volume.withDensity (fun z => ENNReal.ofReal (density z))

private theorem marginal (s : Set ℝ) (hs : MeasurableSet s) :
    μ (Prod.fst ⁻¹' s) = mass * ∫⁻ x in s, ENNReal.ofReal (a x) := by
  have hset : Prod.fst ⁻¹' s = s ×ˢ (univ : Set ℝ) := by ext; simp
  rw [μ, withDensity_apply _ (hs.preimage measurable_fst), hset]
  change (∫⁻ z in s ×ˢ (univ : Set ℝ), ENNReal.ofReal (density z)
    ∂(volume : Measure ℝ).prod volume) = _
  rw [← Measure.prod_restrict, Measure.restrict_univ, lintegral_prod _
    density_continuous.measurable.ennreal_ofReal.aemeasurable]
  simp_rw [slice]
  exact lintegral_const_mul _ measurable_a.ennreal_ofReal

private theorem μ_finite : μ univ < ∞ := by
  rw [← preimage_univ (f := Prod.fst), marginal univ MeasurableSet.univ, Measure.restrict_univ]
  refine ENNReal.mul_lt_top mass_finite (lt_of_le_of_lt
    (lintegral_bounded (s := Icc (-2) 2) measurableSet_Icc a_upper ?_) ?_)
  · intro x hx
    apply a_zero
    by_contra! h
    rw [abs_lt] at h
    exact hx ⟨h.1.le, h.2.le⟩
  · rw [Real.volume_Icc]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top

private theorem μ_half_pos : 0 < μ halfPlane := by
  change 0 < μ (Prod.fst ⁻¹' Iic 0)
  rw [marginal _ measurableSet_Iic]
  refine ENNReal.mul_pos mass_pos.ne' (ne_of_gt ?_)
  rw [lintegral_pos_iff_support measurable_a.ennreal_ofReal]
  have hs : Ioo (-1 : ℝ) 0 ⊆ Function.support (fun x => ENNReal.ofReal (a x)) := by
    intro x hx
    have hx' : x < 0 := hx.2
    have hax : |x| ≤ 1 := by rw [abs_of_neg hx']; linarith [hx.1]
    have ha : a x = g |x| := by simp [a, hx'.ne, cutoff_eq_one hax]
    exact ne_of_gt (ENNReal.ofReal_pos.mpr (ha ▸ (zero_lt_one.trans_le (g_lower |x|))))
  refine lt_of_lt_of_le ?_ (measure_mono hs)
  rw [Measure.restrict_apply measurableSet_Ioo, inter_eq_left.mpr (fun _ hx => hx.2.le),
    Real.volume_Ioo, ENNReal.ofReal_pos]
  norm_num

private noncomputable def primitive (x : ℝ) : ℝ :=
  x * (3 + Real.sin (Real.log x))

private theorem primitive_continuous : Continuous primitive := by
  rw [continuous_iff_continuousAt]
  intro x
  by_cases hx : x = 0
  · subst x
    have hbound (y : ℝ) : |primitive y| ≤ 4 * |y| := by
      have hy : 0 ≤ 3 + Real.sin (Real.log y) := by linarith [Real.neg_one_le_sin (Real.log y)]
      rw [primitive, abs_mul, abs_of_nonneg hy, mul_comm 4]
      exact mul_le_mul_of_nonneg_left (by linarith [Real.sin_le_one (Real.log y)]) (abs_nonneg y)
    have hcont : Continuous (fun y : ℝ => 4 * |y|) := by fun_prop
    have ht := hcont.continuousAt (x := (0 : ℝ))
    change Tendsto _ _ (𝓝 (4 * |(0 : ℝ)|)) at ht
    have habs : Tendsto (fun y => |primitive y|) (𝓝 0) (𝓝 0) :=
      squeeze_zero (fun _ => abs_nonneg _) hbound (by simpa using ht)
    change Tendsto primitive (𝓝 0) (𝓝 (primitive 0))
    rw [show primitive 0 = 0 by simp [primitive]]
    apply tendsto_zero_iff_norm_tendsto_zero.2
    simpa only [Real.norm_eq_abs] using habs
  · unfold primitive
    have h := Real.continuousAt_log hx
    fun_prop

private theorem primitive_deriv {x : ℝ} (hx : x ≠ 0) : HasDerivAt primitive (g x) x := by
  have hsin := (Real.hasDerivAt_sin (Real.log x)).comp x (Real.hasDerivAt_log hx)
  have hsum : HasDerivAt (fun y : ℝ => 3 + Real.sin (Real.log y))
      (Real.cos (Real.log x) * x⁻¹) x := hsin.const_add 3
  have hd : x * (Real.cos (Real.log x) * x⁻¹) = Real.cos (Real.log x) := by
    calc
      _ = Real.cos (Real.log x) * (x * x⁻¹) := by ring
      _ = _ := by rw [mul_inv_cancel₀ hx, mul_one]
  have h := (hasDerivAt_id x).mul hsum
  rw [one_mul, id_eq, hd] at h
  exact h

private theorem g_integrable (r : ℝ) : IntegrableOn g (Ioc 0 r) := by
  have hm : Measurable g := by unfold g; fun_prop
  refine (integrableOn_const (C := (5 : ℝ)) (by simp [Real.volume_Ioc])).mono'
    hm.aestronglyMeasurable (Eventually.of_forall fun x => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (zero_le_one.trans (g_lower x))]
  exact g_upper x

private theorem integral_g {r : ℝ} (hr : 0 < r) :
    (∫ x in Ioc 0 r, g x) = primitive r := by
  have hi := g_integrable r
  rw [← intervalIntegral.integral_of_le hr.le]
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hr.le
    primitive_continuous.continuousOn (fun x hx => primitive_deriv (ne_of_gt hx.1))
    ((intervalIntegrable_iff_integrableOn_Ioc_of_le hr.le).2 hi)]
  simp [primitive]

private theorem strip_integral {r : ℝ} (hr : 0 < r) (hr' : r ≤ 1) :
    (∫⁻ x in Ioc 0 r, ENNReal.ofReal (a x)) = ENNReal.ofReal (primitive r) := by
  have hi := g_integrable r
  rw [← integral_g hr, ofReal_integral_eq_lintegral_ofReal hi
    (Eventually.of_forall fun x => (by norm_num : (0 : ℝ) ≤ 1).trans (g_lower x))]
  apply lintegral_congr_ae
  filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioc] with x hx
  have hx' : 0 < x := hx.1
  have hc : |x| ≤ 1 := by rw [abs_of_pos hx']; exact hx.2.trans hr'
  simp [a, hx'.ne', cutoff_eq_one hc, abs_of_pos hx']

private theorem quotient_eq (p : ℝ≥0∞) [Fact (1 ≤ p)] {r : ℝ} (hr : 0 < r) (hr' : r ≤ 1) :
    quotient μ (lpBall p) r = mass.toReal * (3 + Real.sin (Real.log r)) := by
  let strip : Set (ℝ × ℝ) := Prod.fst ⁻¹' Ioc 0 r
  have hset : enlarged (lpBall p) r = strip ∪ halfPlane := by
    rw [enlarged_eq p hr.le]
    ext z
    change z.1 ≤ r ↔ (0 < z.1 ∧ z.1 ≤ r) ∨ z.1 ≤ 0
    constructor
    · intro hz
      by_cases h : 0 < z.1
      · exact Or.inl ⟨h, hz⟩
      · exact Or.inr (le_of_not_gt h)
    · rintro (h | h)
      · exact h.2
      · exact h.trans hr.le
  have hdis : Disjoint strip halfPlane := by
    apply disjoint_left.2
    intro z hz h
    exact (not_lt_of_ge h) hz.1
  have hf (s : Set (ℝ × ℝ)) : μ s ≠ ∞ :=
    ne_of_lt ((measure_mono (subset_univ s)).trans_lt μ_finite)
  rw [quotient, hset, measure_union hdis closedHalf.measurableSet,
    ENNReal.toReal_add (hf _) (hf _), add_sub_cancel_right]
  change (μ (Prod.fst ⁻¹' Ioc 0 r)).toReal / r = _
  rw [marginal _ measurableSet_Ioc, strip_integral hr hr',
    ENNReal.toReal_mul, ENNReal.toReal_ofReal]
  · unfold primitive
    field_simp
  · exact mul_nonneg hr.le (by linarith [Real.neg_one_le_sin (Real.log r)])

private theorem sin_no_limit (l : ℝ) :
    ¬ Tendsto Real.sin atBot (𝓝 l) := by
  intro hs
  have hshift : Tendsto (fun x : ℝ => x + Real.pi / 2) atBot atBot := by
    refine tendsto_atBot.2 (fun b => ?_)
    filter_upwards [eventually_le_atBot (b - Real.pi / 2)] with x hx
    linarith
  have hc : Tendsto Real.cos atBot (𝓝 l) := by
    simpa only [Function.comp_def, Real.sin_add_pi_div_two] using hs.comp hshift
  have hneg : Tendsto (fun x : ℝ => -Real.sin x) atBot (𝓝 l) := by
    simpa only [Function.comp_def, Real.cos_add_pi_div_two] using hc.comp hshift
  have hl := tendsto_nhds_unique hs.neg hneg
  have hl' : l = 0 := by linarith
  subst l
  have h : Tendsto (fun x : ℝ => Real.sin x ^ 2 + Real.cos x ^ 2) atBot (𝓝 0) := by
    simpa using (hs.pow 2).add (hc.pow 2)
  have hn : Tendsto (fun _ : ℝ => (1 : ℝ)) atBot (𝓝 0) := by
    simpa only [Real.sin_sq_add_cos_sq] using h
  have he := tendsto_nhds_unique hn (tendsto_const_nhds (x := (1 : ℝ)))
  norm_num at he

private theorem quotient_no_limit (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    ¬ ∃ L : ℝ, Tendsto (quotient μ (lpBall p)) (𝓝[>] 0) (𝓝 L) := by
  rintro ⟨L, hL⟩
  have hc : mass.toReal ≠ 0 :=
    (ENNReal.toReal_pos mass_pos.ne' mass_finite.ne).ne'
  have hmain : Tendsto (fun r : ℝ => mass.toReal * (3 + Real.sin (Real.log r)))
      (𝓝[>] 0) (𝓝 L) := by
    apply hL.congr'
    filter_upwards [self_mem_nhdsWithin,
      nhdsWithin_le_nhds (eventually_lt_nhds (show (0 : ℝ) < 1 by norm_num))]
      with r hr hr'
    exact quotient_eq p hr hr'.le
  have he : Tendsto (fun x : ℝ => mass.toReal * (3 + Real.sin x)) atBot (𝓝 L) := by
    simpa only [Function.comp_def, Real.log_exp] using hmain.comp Real.tendsto_exp_atBot_nhdsGT
  have hh : Tendsto (fun x : ℝ => (mass.toReal * (3 + Real.sin x)) / mass.toReal - 3)
      atBot (𝓝 (L / mass.toReal - 3)) :=
    (he.div_const _).sub_const _
  apply sin_no_limit (L / mass.toReal - 3)
  convert hh using 1
  ext x
  field_simp
  ring

end OMA.Mo242039

open OMA.Mo242039

theorem OMA.solution : type_of% @OMA.S_mo_242039.main := by
  refine ⟨closedHalf, convexHalf, density, density_continuous, density_nonneg,
    μ_finite, μ_half_pos, ?_⟩
  intro p hp
  let hp' : Fact (1 ≤ p) := ⟨hp⟩
  exact ⟨@closedLp p hp', @convexLp p hp', @quotient_no_limit p hp'⟩
