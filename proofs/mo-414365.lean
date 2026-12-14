import OMAStatements.S_mo_414365

-- Crux: for every complex z with 0 < z.re, the pole-removed zeta value
-- riemannZeta₀ z equals z * ∫ x : ℝ in Set.Ioi 1,
--   (x : ℂ) ^ (-z - 1) * ((1 - Int.fract x : ℝ) : ℂ).

open Complex MeasureTheory Set Filter Asymptotics
open scoped Topology FourierTransform ComplexConjugate

namespace OMA
open S_mo_414365

private noncomputable def remainder (x : ℝ) : ℂ :=
  (Ioi (1 : ℝ)).indicator (fun x : ℝ => ((1 - Int.fract x : ℝ) : ℂ)) x

private theorem remainder_measurable : Measurable remainder :=
  (continuous_ofReal.measurable.comp (measurable_const.sub measurable_fract)).indicator
    measurableSet_Ioi

private theorem remainder_norm (x : ℝ) : ‖remainder x‖ ≤ 1 := by
  by_cases hx : x ∈ Ioi (1 : ℝ)
  · rw [remainder, indicator_of_mem hx, norm_real, Real.norm_eq_abs, abs_of_nonneg]
    · linarith [Int.fract_nonneg x]
    · linarith [Int.fract_lt_one x]
  · simp [remainder, indicator_of_notMem hx]

private theorem remainder_diff {z : ℂ} (hz : 0 < z.re) :
    DifferentiableAt ℂ (fun w : ℂ => w * mellin remainder (-w)) z := by
  apply differentiableAt_id.mul
  have hd : DifferentiableAt ℂ (mellin remainder) (-z) := by
    refine mellin_differentiableAt_of_isBigO_rpow (a := 0) (b := -z.re - 1) ?_ ?_ ?_ ?_ ?_
    · exact (locallyIntegrableOn_const (1 : ℝ)).mono remainder_measurable.aestronglyMeasurable
        (ae_of_all _ fun x => by simpa using remainder_norm x)
    · exact Asymptotics.IsBigO.of_bound 1 (Eventually.of_forall fun x => by simpa using remainder_norm x)
    · simpa using neg_neg_of_pos hz
    · apply Asymptotics.IsBigO.of_bound 0
      filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < 1 by norm_num)] with x hx
      simp [remainder, not_lt_of_ge hx.2.le]
    · simp
  exact hd.comp z differentiableAt_id.neg

private theorem remainder_integral (z : ℂ) :
    mellin remainder (-z) =
      ∫ x : ℝ in Ioi 1, (x : ℂ) ^ (-z - 1) * ((1 - Int.fract x : ℝ) : ℂ) := by
  rw [mellin, ← integral_indicator measurableSet_Ioi, ← integral_indicator measurableSet_Ioi]
  congr 1
  funext x
  by_cases h : 1 < x
  · simp [remainder, h, show 0 < x by linarith, smul_eq_mul]
  · simp [remainder, h]

private theorem euler_large {z : ℂ} (hz : 1 < z.re) :
    riemannZeta₀ z = z * mellin remainder (-z) := by
  have hz1 : z ≠ 1 := by
    intro h
    simp [h] at hz
  have hz0 : z ≠ 0 := ne_zero_of_re_pos (by linarith)
  have hp : (-z - 1).re < -1 := by simp; linarith
  have hq : (-z).re < -1 := by simp; linarith
  have hf (n : ℕ) : (∑ _k ∈ Finset.Icc 1 n, (1 : ℂ)) = (n : ℂ) := by simp
  have ho : (fun n : ℕ => ∑ _k ∈ Finset.Icc 1 n, (1 : ℂ)) =O[atTop]
      fun n => (n : ℝ) ^ (1 : ℝ) := by
    apply Asymptotics.IsBigO.of_bound 1
    exact Eventually.of_forall (fun n => by simp [hf])
  have he := LSeries_eq_mul_integral (fun _ : ℕ => (1 : ℂ)) (r := 1)
    zero_le_one hz (LSeriesSummable_one_iff.mpr hz) ho
  change LSeries 1 z = _ at he
  rw [LSeries_one_eq_riemannZeta hz] at he
  simp only [hf] at he
  have hsplit :
      (∫ x : ℝ in Ioi 1, (⌊x⌋₊ : ℂ) * (x : ℂ) ^ (-(z + 1))) =
        ((∫ x : ℝ in Ioi 1, (x : ℂ) ^ (-z)) -
          (∫ x : ℝ in Ioi 1, (x : ℂ) ^ (-z - 1))) + mellin remainder (-z) := by
    rw [remainder_integral, ← integral_sub (integrableOn_Ioi_cpow_of_lt hq zero_lt_one)
      (integrableOn_Ioi_cpow_of_lt hp zero_lt_one), ← integral_add]
    · apply setIntegral_congr_fun measurableSet_Ioi
      intro x hx
      have hx0 : 0 < x := zero_lt_one.trans hx
      have hpow : (x : ℂ) ^ (-z) = (x : ℂ) ^ (-z - 1) * (x : ℂ) := by
        conv => lhs; rw [show -z = (-z - 1) + 1 by ring]
        rw [cpow_add _ _ (ofReal_ne_zero.mpr hx0.ne'), cpow_one]
      dsimp only
      rw [hpow, show -(z + 1) = -z - 1 by ring]
      have hfloor : (⌊x⌋₊ : ℂ) = (x : ℂ) - (Int.fract x : ℝ) := by
        norm_cast
        rw [natCast_floor_eq_intCast_floor hx0.le, Int.fract]
        ring
      rw [hfloor, ofReal_sub, ofReal_one]
      ring
    · exact (integrableOn_Ioi_cpow_of_lt hq zero_lt_one).sub
        (integrableOn_Ioi_cpow_of_lt hp zero_lt_one)
    · have hp' : Integrable (fun x : ℝ => (x : ℂ) ^ (-z - 1)) (volume.restrict (Ioi 1)) :=
        integrableOn_Ioi_cpow_of_lt hp zero_lt_one
      refine hp'.mono
        (((show Measurable (fun x : ℝ => (x : ℂ) ^ (-z - 1)) by fun_prop).mul
          (continuous_ofReal.measurable.comp (measurable_const.sub measurable_fract))).aestronglyMeasurable) ?_
      rw [ae_restrict_iff' measurableSet_Ioi]
      exact Eventually.of_forall fun x hx => by
        rw [norm_mul, ← indicator_of_mem (s := Ioi (1 : ℝ)) hx
          (f := fun x : ℝ => ((1 - Int.fract x : ℝ) : ℂ))]
        exact mul_le_of_le_one_right (norm_nonneg _) (remainder_norm x)
  rw [hsplit, integral_Ioi_cpow_of_lt hq zero_lt_one, integral_Ioi_cpow_of_lt hp zero_lt_one,
    ofReal_one, one_cpow, one_cpow] at he
  rw [riemannZeta_eq_inv_sub_add hz1] at he
  have hz1' : z - 1 ≠ 0 := sub_ne_zero.mpr hz1
  have hcancel : z * (-1 / (-z + 1) - -1 / (-z - 1 + 1)) = (z - 1)⁻¹ := by
    rw [show -z + 1 = -(z - 1) by ring, sub_add_cancel]
    field_simp [hz0, hz1'] <;> ring
  rw [mul_add, hcancel] at he
  exact add_left_cancel he

private theorem euler {z : ℂ} (hz : 0 < z.re) :
    riemannZeta₀ z = z * mellin remainder (-z) := by
  let U : Set ℂ := re ⁻¹' Ioi 0
  have hU : IsOpen U := continuous_re.isOpen_preimage _ isOpen_Ioi
  have hc : Convex ℝ U := (convex_Ioi (0 : ℝ)).linear_preimage reCLM.toLinearMap
  refine AnalyticOnNhd.eqOn_of_preconnected_of_eventuallyEq
    (f := riemannZeta₀) (g := fun z => z * mellin remainder (-z))
    (differentiable_riemannZeta₀.differentiableOn.analyticOnNhd hU) ?_
    hc.isPreconnected (z₀ := (2 : ℂ)) (by norm_num [U]) ?_ hz
  · have h : DifferentiableOn ℂ (fun w => w * mellin remainder (-w)) U :=
      fun w hw => (remainder_diff hw).differentiableWithinAt
    exact h.analyticOnNhd hU
  · filter_upwards [(isOpen_lt continuous_const continuous_re).mem_nhds
      (show 1 < (2 : ℂ).re by norm_num)] with w hw using euler_large hw

private theorem point_re (t : ℝ) : (verticalPoint t).re = 1 / 2 := by
  norm_num [verticalPoint, mul_re, div_ofNat_re]

private theorem point_im (t : ℝ) : (verticalPoint t).im = t := by
  norm_num [verticalPoint, mul_im, div_ofNat_im]

private theorem point_ne_one (t : ℝ) : verticalPoint t ≠ 1 := by
  intro h
  have := congrArg Complex.re h
  rw [point_re, one_re] at this
  norm_num at this

private theorem point_ne_zero (t : ℝ) : verticalPoint t ≠ 0 :=
  ne_zero_of_re_pos (by rw [point_re]; norm_num)

private theorem point_conj (t : ℝ) : conj (verticalPoint t) = verticalPoint (-t) := by
  apply Complex.ext <;> simp [point_re, point_im]

private theorem zeta_cont : Continuous (fun t : ℝ => riemannZeta (verticalPoint t)) := by
  apply continuous_iff_continuousAt.mpr
  intro t
  exact (differentiableAt_riemannZeta (point_ne_one t)).continuousAt.comp
    (show ContinuousAt verticalPoint t from by unfold verticalPoint; fun_prop)

private theorem even_integrable {f : ℝ → ℝ} (he : ∀ t, f (-t) = f t)
    (h : IntegrableOn f (Ioi 0)) : Integrable f := by
  rw [← integrableOn_univ, ← Iic_union_Ioi, integrableOn_union]
  have hpos : IntegrableOn f (Ioi (-(0 : ℝ))) volume := by simpa only [neg_zero] using h
  have hneg : IntegrableOn (f ∘ Neg.neg) (Iio (0 : ℝ)) volume :=
    IntegrableOn.comp_neg_Iio (c := (0 : ℝ)) hpos
  have hf : f ∘ Neg.neg = f := funext he
  rw [hf] at hneg
  exact ⟨(integrableOn_Iic_iff_integrableOn_Iio (f := f) (b := (0 : ℝ)) (by finiteness)).mpr hneg, h⟩

private theorem inv_point_integrable {q : ℝ} (hq : 1 < q) :
    Integrable (fun t : ℝ => (‖verticalPoint t‖⁻¹) ^ q) := by
  apply even_integrable
  · intro t
    rw [← point_conj, norm_conj]
  have hc : Continuous (fun t : ℝ => (‖verticalPoint t‖⁻¹) ^ q) := by
    have h1 : Continuous (fun t : ℝ => ‖verticalPoint t‖⁻¹) :=
      (show Continuous verticalPoint by unfold verticalPoint; fun_prop).norm.inv₀
        (fun t => norm_ne_zero_iff.mpr (point_ne_zero t))
    exact h1.rpow_const (fun _ => Or.inr (by linarith))
  rw [← Ioc_union_Ioi_eq_Ioi (show (0 : ℝ) ≤ 1 by norm_num), integrableOn_union]
  refine ⟨hc.continuousOn.integrableOn_Icc.mono_set Ioc_subset_Icc_self, ?_⟩
  refine (integrableOn_Ioi_rpow_of_lt (a := -q) (by linarith) zero_lt_one).mono'
    hc.aestronglyMeasurable ?_
  rw [ae_restrict_iff' measurableSet_Ioi]
  filter_upwards with t ht
  have ht0 : 0 < t := zero_lt_one.trans ht
  have htn : t ≤ ‖verticalPoint t‖ := by
    simpa [point_im, abs_of_pos ht0] using abs_im_le_norm (verticalPoint t)
  rw [Real.norm_eq_abs, abs_of_nonneg (by positivity), Real.rpow_neg ht0.le, ← Real.inv_rpow ht0.le]
  exact Real.rpow_le_rpow (by positivity) (inv_anti₀ ht0 htn) (by linarith)

-- Young's inequality absorbs the reciprocal vertical coordinate into an integrable power.
private theorem zeta_vertical_integrable_div (p : ℕ) (hp : 1 < p)
    (h : Integrable (fun t : ℝ => ‖riemannZeta (verticalPoint t)‖ ^ p)) :
    Integrable (fun t : ℝ => riemannZeta (verticalPoint t) / verticalPoint t) := by
  let q := Real.conjExponent (p : ℝ)
  have hp' : (1 : ℝ) < p := by exact_mod_cast hp
  have hpq : (p : ℝ).HolderConjugate q := .conjExponent hp'
  refine ((h.div_const (p : ℝ)).add ((inv_point_integrable hpq.symm.lt).div_const q)).mono'
    (zeta_cont.div (by unfold verticalPoint; fun_prop) point_ne_zero |>.aestronglyMeasurable) ?_
  filter_upwards with t
  rw [norm_div, div_eq_mul_inv]
  simpa only [Pi.add_apply, Real.rpow_natCast] using
    (Real.young_inequality_of_nonneg (norm_nonneg (riemannZeta (verticalPoint t)))
      (inv_nonneg.mpr (norm_nonneg (verticalPoint t))) hpq)

private theorem remainder_convergent :
    MellinConvergent remainder ((-1 / 2 : ℝ) : ℂ) := by
  unfold MellinConvergent
  let a : ℂ := ((-1 / 2 : ℝ) : ℂ) - 1
  have hp : Integrable (fun t : ℝ => (t : ℂ) ^ a) (volume.restrict (Ioi 1)) :=
    integrableOn_Ioi_cpow_of_lt (by norm_num [a]) zero_lt_one
  have hm : Measurable (fun t : ℝ => (t : ℂ) ^ a • remainder t) :=
    (show Measurable (fun t : ℝ => (t : ℂ) ^ a) by fun_prop).smul remainder_measurable
  have h : IntegrableOn (fun t : ℝ => (t : ℂ) ^ a • remainder t) (Ioi 1) := by
    refine hp.mono hm.aestronglyMeasurable ?_
    exact ae_of_all _ fun t => by
      rw [norm_smul]
      exact mul_le_of_le_one_right (norm_nonneg _) (remainder_norm t)
  refine ((h.integrable_indicator measurableSet_Ioi).congr (ae_of_all volume fun x => ?_)).integrableOn
  by_cases hx : x ∈ Ioi (1 : ℝ)
  · rw [indicator_of_mem hx]
  · simp [remainder, indicator_of_notMem hx]

-- Absolute integrability would give a continuous inverse Mellin transform.
-- Inversion on either side of 1 would then force distinct limits at 1.
private theorem mellin_remainder_not_integrable :
    ¬ VerticalIntegrable (mellin remainder) (-1 / 2) := by
  intro h
  let σ : ℝ := -1 / 2
  let F := mellinInv σ (mellin remainder)
  let g := fun y : ℝ => mellin remainder ((σ : ℂ) + (2 * Real.pi * y : ℝ) * I)
  have hg : Integrable g := by
    simpa [g, σ, mul_assoc] using
      h.comp_mul_left' (show 2 * Real.pi ≠ 0 by positivity)
  have hG : Continuous (𝓕⁻ g) := by
    rw [Real.fourierInv_eq_fourier_comp_neg]
    exact VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar
      (innerSL ℝ (E := ℝ)).continuous₂ hg.comp_neg
  have hF : ContinuousAt F 1 := by
    have hc : ContinuousAt (fun x : ℝ => (x : ℂ) ^ (-(σ : ℂ)) • 𝓕⁻ g (-Real.log x)) 1 := by
      apply ContinuousAt.fun_smul
      · apply (continuousAt_cpow_const (a := ((1 : ℝ) : ℂ)) (b := -(σ : ℂ))
          (by simp [Complex.mem_slitPlane_iff])).comp
        exact continuous_ofReal.continuousAt
      · exact hG.continuousAt.comp ((Real.continuousAt_log (by norm_num : (1 : ℝ) ≠ 0)).neg)
    apply hc.congr_of_eventuallyEq
    filter_upwards [Ioi_mem_nhds (show (0 : ℝ) < 1 by norm_num)] with x hx
    simpa [F, g, ofReal_mul] using (mellinInv_eq_fourierInv σ (mellin remainder) hx)
  have hleft (x : ℝ) (hx : x ∈ Ioo (0 : ℝ) 1) : F x = 0 := by
    have hr : remainder =ᶠ[𝓝 x] fun _ => 0 := by
      filter_upwards [isOpen_Ioo.mem_nhds hx] with y hy
      simp [remainder, not_lt_of_ge (mem_Ioo.mp hy).2.le]
    have hc : ContinuousAt remainder x := continuousAt_const.congr_of_eventuallyEq hr
    rw [show F x = remainder x from mellinInv_mellin_eq σ _ hx.1 remainder_convergent h hc]
    simp [remainder, not_lt_of_ge hx.2.le]
  have hright_aux (x : ℝ) (hx : x ∈ Ioo (1 : ℝ) 2) :
      remainder x = ((2 - x : ℝ) : ℂ) := by
    have hf : (⌊x⌋ : ℤ) = 1 := Int.floor_eq_iff.mpr (by norm_num; exact ⟨hx.1.le, hx.2⟩)
    rw [remainder, indicator_of_mem (s := Ioi (1 : ℝ)) hx.1, Int.fract, hf]
    push_cast
    ring
  have hright (x : ℝ) (hx : x ∈ Ioo (1 : ℝ) 2) : F x = ((2 - x : ℝ) : ℂ) := by
    have hr : remainder =ᶠ[𝓝 x] fun y : ℝ => ((2 - y : ℝ) : ℂ) := by
      filter_upwards [isOpen_Ioo.mem_nhds hx] with y hy using hright_aux y hy
    have hc : ContinuousAt remainder x :=
      (show ContinuousAt (fun y : ℝ => ((2 - y : ℝ) : ℂ)) x by fun_prop).congr_of_eventuallyEq hr
    rw [show F x = remainder x from
      mellinInv_mellin_eq σ _ (zero_lt_one.trans hx.1) remainder_convergent h hc]
    exact hright_aux x hx
  have h0 : F 1 = 0 := by
    apply tendsto_nhds_unique (hF.mono_left nhdsWithin_le_nhds :
      Tendsto F (𝓝[<] 1) (𝓝 (F 1)))
    apply (tendsto_const_nhds : Tendsto (fun _ : ℝ => (0 : ℂ)) (𝓝[<] 1) (𝓝 0)).congr'
    filter_upwards [Ioo_mem_nhdsLT (show (0 : ℝ) < 1 by norm_num)] with x hx
    exact (hleft x hx).symm
  have h1 : F 1 = (1 : ℂ) := by
    apply tendsto_nhds_unique (hF.mono_left nhdsWithin_le_nhds :
      Tendsto F (𝓝[>] 1) (𝓝 (F 1)))
    have h2 : Tendsto (fun y : ℝ => ((2 - y : ℝ) : ℂ)) (𝓝[>] 1) (𝓝 (1 : ℂ)) := by
      have hq : Tendsto (fun y : ℝ => ((2 - y : ℝ) : ℂ)) (𝓝[>] (1 : ℝ))
          (𝓝 (((2 - (1 : ℝ) : ℝ) : ℂ))) :=
        (show ContinuousAt (fun y : ℝ => ((2 - y : ℝ) : ℂ)) 1 by fun_prop).mono_left
          nhdsWithin_le_nhds
      norm_num at hq
      simpa only [ofReal_sub, ofReal_ofNat] using hq
    apply h2.congr'
    filter_upwards [Ioo_mem_nhdsGT (show (1 : ℝ) < 2 by norm_num)] with x hx
    exact (hright x hx).symm
  exact zero_ne_one (h0.symm.trans h1)

private theorem point_sub_one_norm (t : ℝ) :
    ‖verticalPoint t - 1‖ = ‖verticalPoint t‖ := by
  have h : verticalPoint t - 1 = -conj (verticalPoint t) := by
    apply Complex.ext <;> norm_num [point_re, point_im, sub_re, sub_im]
  rw [h, norm_neg, norm_conj]

private theorem zeta_norm_even (t : ℝ) :
    ‖riemannZeta (verticalPoint (-t))‖ = ‖riemannZeta (verticalPoint t)‖ := by
  rw [← point_conj, riemannZeta_conj, norm_conj]

private theorem zeta_pow_not_integrable {p : ℕ} (hp : 1 < p) :
    ¬ IntegrableOn (fun t : ℝ => ‖riemannZeta (verticalPoint t)‖ ^ p) (Ioi 0) := by
  intro h
  have hz := zeta_vertical_integrable_div p hp
    (even_integrable (fun t => by rw [zeta_norm_even]) h)
  have hpol : Integrable (fun t : ℝ => (verticalPoint t - 1)⁻¹ / verticalPoint t) := by
    refine (inv_point_integrable (q := 2) (by norm_num)).mono'
      ((((show Continuous verticalPoint by unfold verticalPoint; fun_prop).sub continuous_const).inv₀
        (fun t => sub_ne_zero.mpr (point_ne_one t))).div
        (by unfold verticalPoint; fun_prop) point_ne_zero).aestronglyMeasurable ?_
    filter_upwards with t
    rw [norm_div, norm_inv, point_sub_one_norm, Real.rpow_two, pow_two, div_eq_mul_inv]
  have h0 : Integrable (fun t : ℝ => mellin remainder (-verticalPoint t)) := by
    apply (hz.sub hpol).congr
    filter_upwards with t
    have hr : 0 < (verticalPoint t).re := by rw [point_re]; norm_num
    rw [Pi.sub_apply, riemannZeta_eq_inv_sub_add (point_ne_one t), add_div, add_sub_cancel_left,
      euler hr, mul_div_cancel_left₀ _ (point_ne_zero t)]
  apply mellin_remainder_not_integrable
  unfold VerticalIntegrable
  apply h0.comp_neg.congr
  filter_upwards with t
  change mellin remainder (-verticalPoint (-t)) = _
  rw [show -verticalPoint (-t) = ((-1 / 2 : ℝ) : ℂ) + (t : ℂ) * I by
    unfold verticalPoint
    push_cast
    ring]

private theorem point_one_sub (t : ℝ) : 1 - verticalPoint t = conj (verticalPoint t) := by
  apply Complex.ext <;> norm_num [point_re, point_im, sub_re, sub_im]

private theorem gamma_norm_sq (t : ℝ) :
    ‖Gamma (verticalPoint t)‖ ^ 2 = Real.pi / Real.cosh (Real.pi * t) := by
  have hs : sin ((Real.pi : ℂ) * verticalPoint t) = (Real.cosh (Real.pi * t) : ℂ) := by
    rw [show (Real.pi : ℂ) * verticalPoint t =
        (Real.pi : ℂ) / 2 + ((Real.pi * t : ℝ) : ℂ) * I by
      unfold verticalPoint
      push_cast
      ring]
    rw [sin_add_mul_I, sin_pi_div_two, cos_pi_div_two, one_mul, zero_mul, zero_mul,
      add_zero, ofReal_cosh]
  have he := congrArg norm (Gamma_mul_Gamma_one_sub (verticalPoint t))
  rw [point_one_sub, Gamma_conj, norm_mul, norm_conj, ← pow_two, hs, norm_div,
    norm_real, norm_real, Real.norm_eq_abs, Real.norm_eq_abs,
    abs_of_pos Real.pi_pos, abs_of_pos (Real.cosh_pos _)] at he
  exact he

private theorem gamma_bounds (t : ℝ) :
    Real.sqrt Real.pi * Real.exp (-(Real.pi * |t|) / 2) ≤ ‖Gamma (verticalPoint t)‖ ∧
      ‖Gamma (verticalPoint t)‖ ≤ Real.sqrt (2 * Real.pi) * Real.exp (-(Real.pi * |t|) / 2) := by
  let x : ℝ := Real.pi * |t|
  have hx : 0 ≤ x := by dsimp [x]; positivity
  have hc : Real.cosh (Real.pi * t) = Real.cosh x := by
    rw [← Real.cosh_abs (Real.pi * t), abs_mul, abs_of_pos Real.pi_pos]
  have hcl : Real.exp x / 2 ≤ Real.cosh x := by
    rw [Real.cosh_eq]
    linarith [Real.exp_pos (-x)]
  have hcu : Real.cosh x ≤ Real.exp x := by
    rw [Real.cosh_eq]
    linarith [Real.exp_le_exp.mpr (show -x ≤ x by linarith)]
  have hsq := gamma_norm_sq t
  rw [hc] at hsq
  have he : Real.exp (-x / 2) ^ 2 = (Real.exp x)⁻¹ := by
    rw [pow_two, ← Real.exp_add, ← Real.exp_neg]
    congr 1
    ring
  constructor
  · change Real.sqrt Real.pi * Real.exp (-x / 2) ≤ _
    apply (sq_le_sq₀ (by positivity) (norm_nonneg _)).mp
    rw [mul_pow, Real.sq_sqrt Real.pi_pos.le, he, hsq, ← div_eq_mul_inv]
    exact div_le_div_of_nonneg_left Real.pi_pos.le (Real.cosh_pos _) hcu
  · change _ ≤ Real.sqrt (2 * Real.pi) * Real.exp (-x / 2)
    apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
    rw [mul_pow, Real.sq_sqrt (by positivity), he, hsq, ← div_eq_mul_inv]
    calc
      Real.pi / Real.cosh x ≤ Real.pi / (Real.exp x / 2) :=
        div_le_div_of_nonneg_left Real.pi_pos.le (by positivity) hcl
      _ = 2 * Real.pi / Real.exp x := by ring

private theorem gamma_pow_bounds (k : ℕ) (t : ℝ) :
    Real.sqrt Real.pi ^ k * Real.exp (-((k : ℝ) * Real.pi / 2) * |t|) ≤
      ‖Gamma (verticalPoint t)‖ ^ k ∧
    ‖Gamma (verticalPoint t)‖ ^ k ≤
      Real.sqrt (2 * Real.pi) ^ k * Real.exp (-((k : ℝ) * Real.pi / 2) * |t|) := by
  have he : Real.exp (-(Real.pi * |t|) / 2) ^ k =
      Real.exp (-((k : ℝ) * Real.pi / 2) * |t|) := by
    rw [← Real.exp_nat_mul]
    congr 1
    ring
  constructor
  · have h := pow_le_pow_left₀ (by positivity) (gamma_bounds t).1 k
    rwa [mul_pow, he] at h
  · have h := pow_le_pow_left₀ (norm_nonneg _) (gamma_bounds t).2 k
    rwa [mul_pow, he] at h

private theorem vertical_norm (k : ℕ) (s L : ℂ) (t : ℝ) :
    ‖verticalIntegrand k s L t‖ =
      Real.exp (-(s.im + L.re) / 2) *
        ‖Gamma (verticalPoint t)‖ ^ k * ‖riemannZeta (verticalPoint t)‖ ^ (2 * k) *
          Real.exp (t * L.im) := by
  simp only [verticalIntegrand, norm_mul, norm_pow, Complex.norm_exp, div_ofNat_re, mul_re,
    I_re, I_im, zero_mul, one_mul, zero_sub, neg_re, neg_im, point_re, point_im]
  rw [show -(1 / 2 : ℝ) * L.re - -t * L.im = -L.re / 2 + t * L.im by ring,
    Real.exp_add, show -(s.im + L.re) / 2 = -s.im / 2 + -L.re / 2 by ring, Real.exp_add]
  ring

private theorem vertical_cont (k : ℕ) (s L : ℂ) : Continuous (verticalIntegrand k s L) := by
  have hpoint : Continuous verticalPoint := by unfold verticalPoint; fun_prop
  have hgamma : Continuous (fun t : ℝ => Gamma (verticalPoint t)) := by
    apply continuous_iff_continuousAt.mpr
    intro t
    refine (differentiableAt_Gamma _ (fun n hn => ?_)).continuousAt.comp hpoint.continuousAt
    have hh := congrArg re hn
    simp only [point_re, neg_re, natCast_re] at hh
    linarith [Nat.cast_nonneg (α := ℝ) n]
  unfold verticalIntegrand
  exact ((continuous_const.mul (hgamma.pow k)).mul (zeta_cont.pow _)).mul
    (continuous_exp.comp (hpoint.neg.mul continuous_const))

private theorem zeta_growth (t : ℝ) :
    ‖riemannZeta (verticalPoint t)‖ ≤ 3 * (1 + |t|) := by
  let z := verticalPoint t
  let a : ℝ := -(1 / 2) - 1
  have ha : a < -1 := by norm_num [a]
  have hz : 0 < z.re := by dsimp [z]; rw [point_re]; norm_num
  have hm : ‖mellin remainder (-z)‖ ≤ 2 := by
    rw [remainder_integral]
    have h := norm_integral_le_of_norm_le (integrableOn_Ioi_rpow_of_lt ha zero_lt_one) (f :=
      fun x : ℝ => (x : ℂ) ^ (-z - 1) * ((1 - Int.fract x : ℝ) : ℂ)) (by
      rw [ae_restrict_iff' measurableSet_Ioi]
      filter_upwards with x (hx : x ∈ Ioi (1 : ℝ))
      have hx0 : 0 < x := zero_lt_one.trans hx
      have hr : ‖((1 - Int.fract x : ℝ) : ℂ)‖ ≤ 1 := by
        simpa only [remainder, indicator_of_mem hx] using remainder_norm x
      rw [norm_mul, norm_cpow_eq_rpow_re_of_pos hx0, sub_re, neg_re, one_re]
      change x ^ (-(verticalPoint t).re - 1) * ‖_‖ ≤ x ^ a
      rw [point_re]
      exact mul_le_of_le_one_right (by positivity) hr)
    rw [integral_Ioi_rpow_of_lt ha zero_lt_one] at h
    norm_num [a] at h
    simpa only [ofReal_sub, ofReal_one] using h
  have hzlo : (1 / 2 : ℝ) ≤ ‖z‖ := by
    simpa [z, point_re] using abs_re_le_norm z
  have hzhi : ‖z‖ ≤ 1 / 2 + |t| := by
    change ‖(1 / 2 : ℂ) + (t : ℂ) * I‖ ≤ _
    refine (norm_add_le _ _).trans_eq ?_
    norm_num [norm_div, norm_mul, norm_real, Real.norm_eq_abs]
  rw [riemannZeta_eq_inv_sub_add (point_ne_one t), euler hz]
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul, norm_inv, point_sub_one_norm]
  have hi : ‖z‖⁻¹ ≤ 2 := by
    rw [← show (1 / 2 : ℝ)⁻¹ = 2 by norm_num]
    exact inv_anti₀ (by norm_num) hzlo
  have hh := mul_le_mul hzhi hm (norm_nonneg _) (by positivity : 0 ≤ 1 / 2 + |t|)
  dsimp only [z] at hi hh
  linarith [abs_nonneg t]

private theorem poly_exp_integrable (p : ℕ) {δ : ℝ} (hδ : 0 < δ) :
    Integrable (fun t : ℝ => (1 + |t|) ^ p * Real.exp (-δ * |t|)) := by
  let b := δ / 2
  let C : ℝ := (p.factorial : ℝ) / b ^ p * Real.exp b
  have hb : 0 < b := by dsimp [b]; positivity
  apply even_integrable
  · intro t
    simp only [abs_neg]
  refine ((integrableOn_exp_mul_Ioi (a := -b) (neg_neg_of_pos hb) 0).const_mul C).mono'
    (by fun_prop) ?_
  rw [ae_restrict_iff' measurableSet_Ioi]
  filter_upwards with t (ht : t ∈ Ioi (0 : ℝ))
  have ht' : 0 ≤ t := (mem_Ioi.mp ht).le
  have hp := Real.pow_div_factorial_le_exp (x := b * (1 + t)) (by positivity) p
  have hf : 0 < (p.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos p
  rw [mul_pow, div_le_iff₀ hf] at hp
  have hpoly : (1 + t) ^ p ≤ (p.factorial : ℝ) / b ^ p * Real.exp (b * (1 + t)) := by
    rw [div_mul_eq_mul_div, le_div_iff₀ (pow_pos hb p),
      mul_comm ((1 + t) ^ p), mul_comm (p.factorial : ℝ)]
    exact hp
  calc
    ‖(1 + |t|) ^ p * Real.exp (-δ * |t|)‖ =
        (1 + t) ^ p * Real.exp (-δ * t) := by
      rw [abs_of_nonneg ht', Real.norm_of_nonneg (by positivity)]
    _ ≤ ((p.factorial : ℝ) / b ^ p * Real.exp (b * (1 + t))) *
        Real.exp (-δ * t) := mul_le_mul_of_nonneg_right hpoly (by positivity)
    _ = C * Real.exp (-b * t) := by
      dsimp [C]
      rw [mul_assoc, ← Real.exp_add, mul_assoc, ← Real.exp_add]
      congr 2
      dsimp [b]
      ring

private theorem vertical_integrable_of_lt (k : ℕ) (s L : ℂ)
    (h : |L.im| < (k : ℝ) * Real.pi / 2) : Integrable (verticalIntegrand k s L) := by
  let a : ℝ := (k : ℝ) * Real.pi / 2
  let δ : ℝ := a - |L.im|
  let C : ℝ := Real.exp (-(s.im + L.re) / 2) * Real.sqrt (2 * Real.pi) ^ k * 3 ^ (2 * k)
  have hδ : 0 < δ := sub_pos.mpr h
  refine ((poly_exp_integrable (2 * k) hδ).const_mul C).mono'
    (vertical_cont k s L).aestronglyMeasurable ?_
  filter_upwards with t
  have he : -a * |t| + t * L.im ≤ -δ * |t| := by
    have ht := le_abs_self (t * L.im)
    rw [abs_mul] at ht
    dsimp [δ]
    linarith
  calc
    ‖verticalIntegrand k s L t‖ ≤
        Real.exp (-(s.im + L.re) / 2) *
          (Real.sqrt (2 * Real.pi) ^ k * Real.exp (-a * |t|)) *
          (3 * (1 + |t|)) ^ (2 * k) * Real.exp (t * L.im) := by
      rw [vertical_norm]
      gcongr
      · exact (gamma_pow_bounds k t).2
      · exact zeta_growth t
    _ = C * ((1 + |t|) ^ (2 * k) * Real.exp (-a * |t| + t * L.im)) := by
      rw [Real.exp_add, mul_pow]
      dsimp [C]
      ring
    _ ≤ C * ((1 + |t|) ^ (2 * k) * Real.exp (-δ * |t|)) := by
      dsimp [C]
      gcongr

private theorem vertical_norm_lower (k : ℕ) (s L : ℂ) (t : ℝ)
    (ht : (k : ℝ) * Real.pi / 2 * |t| ≤ t * L.im) :
    Real.exp (-(s.im + L.re) / 2) * Real.sqrt Real.pi ^ k *
      ‖riemannZeta (verticalPoint t)‖ ^ (2 * k) ≤ ‖verticalIntegrand k s L t‖ := by
  let C : ℝ := Real.exp (-(s.im + L.re) / 2) * Real.sqrt Real.pi ^ k
  let a : ℝ := (k : ℝ) * Real.pi / 2
  let Z : ℝ := ‖riemannZeta (verticalPoint t)‖ ^ (2 * k)
  change C * Z ≤ _
  have he : 1 ≤ Real.exp (-a * |t| + t * L.im) := by
    apply Real.one_le_exp_iff.mpr
    change a * |t| ≤ t * L.im at ht
    linarith
  calc
    C * Z ≤ C * Z * Real.exp (-a * |t| + t * L.im) :=
      le_mul_of_one_le_right (by dsimp [C, Z]; positivity) he
    _ = Real.exp (-(s.im + L.re) / 2) *
        (Real.sqrt Real.pi ^ k * Real.exp (-a * |t|)) * Z * Real.exp (t * L.im) := by
      rw [Real.exp_add]
      dsimp [C]
      ring
    _ ≤ ‖verticalIntegrand k s L t‖ := by
      rw [vertical_norm]
      dsimp [Z]
      gcongr
      exact (gamma_pow_bounds k t).1

private theorem vertical_lt_of_integrable (k : ℕ) (s L : ℂ) (hk : 0 < k)
    (h : Integrable (verticalIntegrand k s L)) : |L.im| < (k : ℝ) * Real.pi / 2 := by
  by_contra! hn
  apply zeta_pow_not_integrable (p := 2 * k) (by omega)
  let a : ℝ := (k : ℝ) * Real.pi / 2
  let C : ℝ := Real.exp (-(s.im + L.re) / 2) * Real.sqrt Real.pi ^ k
  have hC : 0 < C := by dsimp [C]; positivity
  have hm : AEStronglyMeasurable (fun t : ℝ => ‖riemannZeta (verticalPoint t)‖ ^ (2 * k))
      (volume.restrict (Ioi 0)) := (zeta_cont.norm.pow _).aestronglyMeasurable
  by_cases hL : 0 ≤ L.im
  · have ha : a ≤ L.im := by simpa only [abs_of_nonneg hL] using hn
    refine ((h.norm.div_const C).integrableOn (s := Ioi 0)).mono' hm ?_
    rw [ae_restrict_iff' measurableSet_Ioi]
    filter_upwards with t (ht : t ∈ Ioi (0 : ℝ))
    have ht' : 0 ≤ t := (mem_Ioi.mp ht).le
    rw [Real.norm_of_nonneg (by positivity), le_div_iff₀ hC]
    rw [mul_comm]
    exact vertical_norm_lower k s L t (by
      rw [abs_of_nonneg ht', mul_comm t L.im]
      exact mul_le_mul_of_nonneg_right ha ht')
  · have ha : a ≤ -L.im := by simpa only [abs_of_neg (lt_of_not_ge hL)] using hn
    refine (((h.comp_neg).norm.div_const C).integrableOn (s := Ioi 0)).mono' hm ?_
    rw [ae_restrict_iff' measurableSet_Ioi]
    filter_upwards with t (ht : t ∈ Ioi (0 : ℝ))
    have ht' : 0 ≤ t := (mem_Ioi.mp ht).le
    rw [Real.norm_of_nonneg (by positivity), le_div_iff₀ hC]
    rw [mul_comm, ← zeta_norm_even t]
    exact vertical_norm_lower k s L (-t) (by
      rw [abs_neg, abs_of_nonneg ht', neg_mul, ← mul_neg, mul_comm t (-L.im)]
      exact mul_le_mul_of_nonneg_right ha ht')

end OMA

open OMA

theorem OMA.solution : type_of% @OMA.S_mo_414365.main := by
  intro k s L hk _
  exact ⟨vertical_lt_of_integrable k s L hk, vertical_integrable_of_lt k s L⟩
