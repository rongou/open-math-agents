import OMAStatements.S_mo_248436

namespace OMA.S_mo_248436

private lemma part1_coercive_resolvent (c : ℝ) (f u u' : ℝ → ℝ)
    (hc : 0 < c)
    (hf_cont : Continuous f)
    (hf_bdd : ∃ M : ℝ, ∀ x : ℝ, |f x| ≤ M)
    (hf_sign : (∀ x : ℝ, c ≤ f x) ∨ (∀ x : ℝ, f x ≤ -c))
    (hu_deriv : ∀ x : ℝ, HasDerivAt u (u' x) x)
    (hu'_cont : Continuous u')
    (hu_top : Filter.Tendsto u Filter.atTop (nhds 0))
    (hu_bot : Filter.Tendsto u Filter.atBot (nhds 0))
    (hu_L2 : MeasureTheory.Integrable (fun x : ℝ => u x ^ 2))
    (hres_L2 : MeasureTheory.Integrable (fun x : ℝ => (u' x + f x * u x) ^ 2)) :
    c ^ 2 * ∫ x : ℝ, u x ^ 2 ≤ ∫ x : ℝ, (u' x + f x * u x) ^ 2 := by
  have hu_cont : Continuous u :=
    continuous_iff_continuousAt.mpr fun x => (hu_deriv x).continuousAt
  rcases hf_bdd with ⟨M, hM⟩
  have hf_u2_int : MeasureTheory.Integrable (fun x : ℝ => f x * u x ^ 2) := by
    refine (hu_L2.const_mul M).mono' (hf_cont.mul (hu_cont.pow 2)).aestronglyMeasurable ?_
    refine Filter.Eventually.of_forall fun x => ?_
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (sq_nonneg (u x))]
    exact mul_le_mul_of_nonneg_right (hM x) (sq_nonneg (u x))
  have hu_res_int : MeasureTheory.Integrable (fun x : ℝ => u x * (u' x + f x * u x)) := by
    refine (hu_L2.add hres_L2).mono'
      (hu_cont.mul (hu'_cont.add (hf_cont.mul hu_cont))).aestronglyMeasurable ?_
    refine Filter.Eventually.of_forall fun x => ?_
    dsimp only [Pi.add_apply]
    rw [Real.norm_eq_abs, abs_mul]
    nlinarith [sq_nonneg (|u x| - |u' x + f x * u x|), sq_abs (u x), sq_abs (u' x + f x * u x)]
  have hu_u'_int : MeasureTheory.Integrable (fun x : ℝ => u x * u' x) := by
    refine (hu_res_int.sub hf_u2_int).congr (Filter.Eventually.of_forall fun x => ?_)
    dsimp only [Pi.sub_apply]
    ring
  have hsq_deriv : ∀ x : ℝ, HasDerivAt (fun t : ℝ => u t ^ 2 / 2) (u x * u' x) x := by
    intro x
    have h1 := ((hu_deriv x).pow 2).div_const 2
    have h2 : (2 : ℝ) * u x ^ (2 - 1) * u' x / 2 = u x * u' x := by ring
    exact h2 ▸ h1
  have hsq_top : Filter.Tendsto (fun t : ℝ => u t ^ 2 / 2) Filter.atTop (nhds 0) := by
    simpa using (hu_top.pow 2).div_const 2
  have hsq_bot : Filter.Tendsto (fun t : ℝ => u t ^ 2 / 2) Filter.atBot (nhds 0) := by
    simpa using (hu_bot.pow 2).div_const 2
  have hint_zero : ∫ x : ℝ, u x * u' x = 0 := by
    have h := MeasureTheory.integral_of_hasDerivAt_of_tendsto hsq_deriv hu_u'_int hsq_bot hsq_top
    simpa using h
  have hint_eq : ∫ x : ℝ, u x * (u' x + f x * u x) = ∫ x : ℝ, f x * u x ^ 2 := by
    have hsplit : (fun x : ℝ => u x * (u' x + f x * u x)) =
        fun x : ℝ => u x * u' x + f x * u x ^ 2 := by
      ext x
      ring
    rw [hsplit, MeasureTheory.integral_add hu_u'_int hf_u2_int, hint_zero, zero_add]
  rcases hf_sign with hf_pos | hf_neg
  · have h1 : ∫ x : ℝ, 2 * c ^ 2 * u x ^ 2 ≤ ∫ x : ℝ, 2 * c * (f x * u x ^ 2) := by
      refine MeasureTheory.integral_mono (hu_L2.const_mul (2 * c ^ 2))
        (hf_u2_int.const_mul (2 * c)) fun x => ?_
      have hfx := hf_pos x
      nlinarith [mul_nonneg (by linarith : 0 ≤ 2 * c) (sq_nonneg (u x))]
    have h2 : ∫ x : ℝ, 2 * c * (u x * (u' x + f x * u x)) ≤
        ∫ x : ℝ, (c ^ 2 * u x ^ 2 + (u' x + f x * u x) ^ 2) := by
      refine MeasureTheory.integral_mono (hu_res_int.const_mul (2 * c))
        ((hu_L2.const_mul (c ^ 2)).add hres_L2) fun x => ?_
      nlinarith [sq_nonneg (c * u x - (u' x + f x * u x))]
    rw [MeasureTheory.integral_const_mul, MeasureTheory.integral_const_mul] at h1
    rw [MeasureTheory.integral_const_mul,
        MeasureTheory.integral_add (hu_L2.const_mul (c ^ 2)) hres_L2,
        MeasureTheory.integral_const_mul, hint_eq] at h2
    linarith
  · have h1 : ∫ x : ℝ, 2 * c ^ 2 * u x ^ 2 ≤ ∫ x : ℝ, (-2 * c) * (f x * u x ^ 2) := by
      refine MeasureTheory.integral_mono (hu_L2.const_mul (2 * c ^ 2))
        (hf_u2_int.const_mul (-2 * c)) fun x => ?_
      have hfx := hf_neg x
      nlinarith [mul_nonneg (by linarith : 0 ≤ 2 * c) (sq_nonneg (u x))]
    have h2 : ∫ x : ℝ, (-2 * c) * (u x * (u' x + f x * u x)) ≤
        ∫ x : ℝ, (c ^ 2 * u x ^ 2 + (u' x + f x * u x) ^ 2) := by
      refine MeasureTheory.integral_mono (hu_res_int.const_mul (-2 * c))
        ((hu_L2.const_mul (c ^ 2)).add hres_L2) fun x => ?_
      nlinarith [sq_nonneg (c * u x + (u' x + f x * u x))]
    rw [MeasureTheory.integral_const_mul, MeasureTheory.integral_const_mul] at h1
    rw [MeasureTheory.integral_const_mul,
        MeasureTheory.integral_add (hu_L2.const_mul (c ^ 2)) hres_L2,
        MeasureTheory.integral_const_mul, hint_eq] at h2
    linarith

private lemma part2_integrating_factor (f g u u' : ℝ → ℝ)
    (hf_cont : Continuous f)
    (hg_cont : Continuous g)
    (hu_deriv : ∀ x : ℝ, HasDerivAt u (u' x) x)
    (hode : ∀ x : ℝ, u' x + f x * u x = g x)
    (x₀ x : ℝ) :
    u x = Real.exp (-(∫ t in (0 : ℝ)..x, f t)) *
      (Real.exp (∫ t in (0 : ℝ)..x₀, f t) * u x₀ +
        ∫ t in x₀..x, Real.exp (∫ s in (0 : ℝ)..t, f s) * g t) := by
  let F : ℝ → ℝ := fun t => ∫ s in (0 : ℝ)..t, f s
  have hF_deriv : ∀ t : ℝ, HasDerivAt F (f t) t := fun t =>
    intervalIntegral.integral_hasDerivAt_right (hf_cont.intervalIntegrable 0 t)
      (hf_cont.stronglyMeasurableAtFilter MeasureTheory.volume (nhds t)) hf_cont.continuousAt
  have hF_cont : Continuous F :=
    continuous_iff_continuousAt.mpr fun t => (hF_deriv t).continuousAt
  have hprod_deriv : ∀ t : ℝ, HasDerivAt (fun s : ℝ => Real.exp (F s) * u s)
      (Real.exp (F t) * g t) t := by
    intro t
    have h1 := ((hF_deriv t).exp).mul (hu_deriv t)
    have h2 : Real.exp (F t) * f t * u t + Real.exp (F t) * u' t = Real.exp (F t) * g t := by
      rw [← hode t]
      ring
    exact h2 ▸ h1
  have hint_eq : ∫ t in x₀..x, Real.exp (F t) * g t =
      Real.exp (F x) * u x - Real.exp (F x₀) * u x₀ :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hprod_deriv t)
      (((Real.continuous_exp.comp hF_cont).mul hg_cont).intervalIntegrable x₀ x)
  change u x = Real.exp (-F x) * (Real.exp (F x₀) * u x₀ + ∫ t in x₀..x, Real.exp (F t) * g t)
  rw [hint_eq, add_sub_cancel, ← mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul]

private noncomputable def sechScaled (a x : ℝ) : ℝ :=
  2 / (Real.exp (a * x) + Real.exp (-(a * x)))

private noncomputable def sechScaledDeriv (a x : ℝ) : ℝ :=
  -(2 * a * (Real.exp (a * x) - Real.exp (-(a * x))) /
    (Real.exp (a * x) + Real.exp (-(a * x))) ^ 2)

private noncomputable def tanhScaled (a x : ℝ) : ℝ :=
  (Real.exp (a * x) - Real.exp (-(a * x))) / (Real.exp (a * x) + Real.exp (-(a * x)))

private lemma denom_pos (a x : ℝ) : 0 < Real.exp (a * x) + Real.exp (-(a * x)) :=
  add_pos (Real.exp_pos _) (Real.exp_pos _)

private lemma sechScaled_hasDerivAt (a x : ℝ) :
    HasDerivAt (sechScaled a) (sechScaledDeriv a x) x := by
  have hpos : Real.exp (a * x) + Real.exp (-(a * x)) ≠ 0 := ne_of_gt (denom_pos a x)
  have h1 : HasDerivAt (fun t : ℝ => Real.exp (a * t)) (Real.exp (a * x) * a) x := by
    have hlin : HasDerivAt (fun t : ℝ => a * t) a x := by
      simpa using (hasDerivAt_id x).const_mul a
    exact hlin.exp
  have h2 : HasDerivAt (fun t : ℝ => Real.exp (-(a * t))) (Real.exp (-(a * x)) * (-a)) x := by
    have hlin : HasDerivAt (fun t : ℝ => -(a * t)) (-a) x := by
      simpa [neg_mul] using (hasDerivAt_id x).const_mul (-a)
    exact hlin.exp
  have hd := ((h1.add h2).inv hpos).const_mul 2
  have hfun : (fun y : ℝ => 2 * ((fun t : ℝ => Real.exp (a * t)) +
      fun t : ℝ => Real.exp (-(a * t)))⁻¹ y) = sechScaled a := by
    ext t
    simp [sechScaled, div_eq_mul_inv]
  have hval : 2 * (-(Real.exp (a * x) * a + Real.exp (-(a * x)) * -a) /
      ((fun t : ℝ => Real.exp (a * t)) + fun t : ℝ => Real.exp (-(a * t))) x ^ 2) =
      sechScaledDeriv a x := by
    simp only [Pi.add_apply, sechScaledDeriv]
    ring
  rw [hfun] at hd
  exact hval ▸ hd

private lemma sechScaledDeriv_continuous (a : ℝ) : Continuous (sechScaledDeriv a) := by
  unfold sechScaledDeriv
  have h1 : Continuous (fun x : ℝ => Real.exp (a * x)) :=
    Real.continuous_exp.comp (continuous_const.mul continuous_id)
  have h2 : Continuous (fun x : ℝ => Real.exp (-(a * x))) :=
    Real.continuous_exp.comp (continuous_const.mul continuous_id).neg
  exact ((continuous_const.mul (h1.sub h2)).div ((h1.add h2).pow 2)
    (fun x => pow_ne_zero 2 (ne_of_gt (denom_pos a x)))).neg

private lemma sechScaled_tendsto_atTop (a : ℝ) (ha : 0 < a) :
    Filter.Tendsto (sechScaled a) Filter.atTop (nhds 0) := by
  have hbound : Filter.Tendsto (fun x : ℝ => 2 * Real.exp (-(a * x))) Filter.atTop (nhds 0) := by
    have hneg : Filter.Tendsto (fun x : ℝ => -(a * x)) Filter.atTop Filter.atBot :=
      Filter.tendsto_neg_atTop_atBot.comp (Filter.Tendsto.const_mul_atTop ha Filter.tendsto_id)
    simpa using (Real.tendsto_exp_atBot.comp hneg).const_mul 2
  refine squeeze_zero (fun x => div_nonneg (by norm_num) (le_of_lt (denom_pos a x))) ?_ hbound
  intro x
  unfold sechScaled
  rw [show 2 * Real.exp (-(a * x)) = 2 / Real.exp (a * x) by rw [Real.exp_neg, div_eq_mul_inv]]
  exact div_le_div_of_nonneg_left (by norm_num) (Real.exp_pos _)
    (le_add_of_nonneg_right (le_of_lt (Real.exp_pos _)))

private lemma sechScaled_tendsto_atBot (a : ℝ) (ha : 0 < a) :
    Filter.Tendsto (sechScaled a) Filter.atBot (nhds 0) := by
  have hbound : Filter.Tendsto (fun x : ℝ => 2 * Real.exp (a * x)) Filter.atBot (nhds 0) := by
    have hmul : Filter.Tendsto (fun x : ℝ => a * x) Filter.atBot Filter.atBot :=
      Filter.Tendsto.const_mul_atBot ha Filter.tendsto_id
    simpa using (Real.tendsto_exp_atBot.comp hmul).const_mul 2
  refine squeeze_zero (fun x => div_nonneg (by norm_num) (le_of_lt (denom_pos a x))) ?_ hbound
  intro x
  unfold sechScaled
  have hinv : 2 * Real.exp (a * x) = 2 / Real.exp (-(a * x)) := by
    rw [Real.exp_neg, div_inv_eq_mul]
  rw [hinv]
  exact div_le_div_of_nonneg_left (by norm_num) (Real.exp_pos _)
    (le_add_of_nonneg_left (le_of_lt (Real.exp_pos _)))

private lemma tanhScaled_abs_lt_one (a x : ℝ) : |tanhScaled a x| < 1 := by
  unfold tanhScaled
  have hpos := denom_pos a x
  rw [abs_lt]
  constructor
  · rw [lt_div_iff₀ hpos]
    linarith [Real.exp_pos (a * x)]
  · rw [div_lt_iff₀ hpos]
    linarith [Real.exp_pos (-(a * x))]

private lemma tanhScaled_hasDerivAt (a x : ℝ) (ha : 0 < a) :
    HasDerivAt (fun t : ℝ => tanhScaled a t / a) (sechScaled a x ^ 2) x := by
  have hpos : Real.exp (a * x) + Real.exp (-(a * x)) ≠ 0 := ne_of_gt (denom_pos a x)
  have h1 : HasDerivAt (fun t : ℝ => Real.exp (a * t)) (Real.exp (a * x) * a) x := by
    have hlin : HasDerivAt (fun t : ℝ => a * t) a x := by
      simpa using (hasDerivAt_id x).const_mul a
    exact hlin.exp
  have h2 : HasDerivAt (fun t : ℝ => Real.exp (-(a * t))) (Real.exp (-(a * x)) * (-a)) x := by
    have hlin : HasDerivAt (fun t : ℝ => -(a * t)) (-a) x := by
      simpa [neg_mul] using (hasDerivAt_id x).const_mul (-a)
    exact hlin.exp
  have hq := ((h1.sub h2).div (h1.add h2) hpos).div_const a
  have hprod : Real.exp (a * x) * Real.exp (-(a * x)) = 1 := by
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  have hval : ((Real.exp (a * x) * a - Real.exp (-(a * x)) * -a) *
      (Real.exp (a * x) + Real.exp (-(a * x))) -
      (Real.exp (a * x) - Real.exp (-(a * x))) *
      (Real.exp (a * x) * a + Real.exp (-(a * x)) * -a)) /
      (Real.exp (a * x) + Real.exp (-(a * x))) ^ 2 / a = sechScaled a x ^ 2 := by
    unfold sechScaled
    have ha0 : a ≠ 0 := ne_of_gt ha
    field_simp [hpos, ha0]
    nlinarith [hprod]
  exact hval ▸ hq

private lemma tanhScaled_tendsto_atTop (a : ℝ) (ha : 0 < a) :
    Filter.Tendsto (tanhScaled a) Filter.atTop (nhds 1) := by
  have heq : tanhScaled a = fun x : ℝ =>
      (1 - Real.exp (-(2 * a * x))) / (1 + Real.exp (-(2 * a * x))) := by
    ext x
    unfold tanhScaled
    have hne : Real.exp (a * x) ≠ 0 := Real.exp_ne_zero _
    have hratio : Real.exp (-(a * x)) / Real.exp (a * x) = Real.exp (-(2 * a * x)) := by
      rw [← Real.exp_sub]
      congr 1
      ring
    have hnum : (Real.exp (a * x) - Real.exp (-(a * x))) / Real.exp (a * x) =
        1 - Real.exp (-(2 * a * x)) := by
      rw [sub_div, div_self hne, hratio]
    have hden : (Real.exp (a * x) + Real.exp (-(a * x))) / Real.exp (a * x) =
        1 + Real.exp (-(2 * a * x)) := by
      rw [add_div, div_self hne, hratio]
    rw [← hnum, ← hden, div_div_div_cancel_right₀ hne]
  rw [heq]
  have hexp0 : Filter.Tendsto (fun x : ℝ => Real.exp (-(2 * a * x))) Filter.atTop (nhds 0) := by
    have hneg : Filter.Tendsto (fun x : ℝ => -(2 * a * x)) Filter.atTop Filter.atBot :=
      Filter.tendsto_neg_atTop_atBot.comp
        (Filter.Tendsto.const_mul_atTop (by linarith : 0 < 2 * a) Filter.tendsto_id)
    exact Real.tendsto_exp_atBot.comp hneg
  have hnum := (tendsto_const_nhds (x := (1 : ℝ))).sub hexp0
  have hden := (tendsto_const_nhds (x := (1 : ℝ))).add hexp0
  have hdiv := hnum.div hden (by norm_num : (1 : ℝ) + 0 ≠ 0)
  simpa only [Pi.div_def, sub_zero, add_zero, div_one] using hdiv

private lemma tanhScaled_tendsto_atBot (a : ℝ) (ha : 0 < a) :
    Filter.Tendsto (tanhScaled a) Filter.atBot (nhds (-1)) := by
  have heq : tanhScaled a = fun x : ℝ => -tanhScaled a (-x) := by
    ext x
    unfold tanhScaled
    have h1 : a * -x = -(a * x) := by ring
    rw [h1, neg_neg]
    ring
  rw [heq]
  have hcomp := (tanhScaled_tendsto_atTop a ha).comp Filter.tendsto_neg_atBot_atTop
  simpa using hcomp.neg

private lemma sechScaled_sq_integrable_and_integral (a : ℝ) (ha : 0 < a) :
    MeasureTheory.Integrable (fun x : ℝ => sechScaled a x ^ 2) ∧
    ∫ x : ℝ, sechScaled a x ^ 2 = 2 / a := by
  have hcont : Continuous (fun x : ℝ => sechScaled a x ^ 2) :=
    (continuous_iff_continuousAt.mpr fun x => (sechScaled_hasDerivAt a x).continuousAt).pow 2
  have hint : MeasureTheory.Integrable (fun x : ℝ => sechScaled a x ^ 2) := by
    refine MeasureTheory.integrable_of_intervalIntegral_norm_bounded (2 / a)
      (fun R : ℝ => (hcont.integrableOn_Icc).mono_set Set.Ioc_subset_Icc_self)
      Filter.tendsto_neg_atTop_atBot Filter.tendsto_id ?_
    filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with R _
    have hnorm : (fun x : ℝ => ‖sechScaled a x ^ 2‖) = fun x : ℝ => sechScaled a x ^ 2 := by
      ext x
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    dsimp only [id]
    rw [hnorm, intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun x _ => tanhScaled_hasDerivAt a x ha) (hcont.intervalIntegrable (-R) R)]
    have hR := (abs_lt.mp (tanhScaled_abs_lt_one a R)).2
    have hmR := (abs_lt.mp (tanhScaled_abs_lt_one a (-R))).1
    rw [← sub_div]
    exact div_le_div_of_nonneg_right (by linarith) (le_of_lt ha)
  refine ⟨hint, ?_⟩
  have htop : Filter.Tendsto (fun t : ℝ => tanhScaled a t / a) Filter.atTop (nhds (1 / a)) :=
    (tanhScaled_tendsto_atTop a ha).div_const a
  have hbot : Filter.Tendsto (fun t : ℝ => tanhScaled a t / a) Filter.atBot (nhds (-1 / a)) :=
    (tanhScaled_tendsto_atBot a ha).div_const a
  have hval := MeasureTheory.integral_of_hasDerivAt_of_tendsto
    (fun x => tanhScaled_hasDerivAt a x ha) hint hbot htop
  rw [hval]
  ring

private lemma part3a_deriv_unbounded (C : ℝ) :
    ∃ u u' : ℝ → ℝ,
      (∀ x : ℝ, HasDerivAt u (u' x) x) ∧
      Continuous u' ∧
      Filter.Tendsto u Filter.atTop (nhds 0) ∧
      Filter.Tendsto u Filter.atBot (nhds 0) ∧
      MeasureTheory.Integrable (fun x : ℝ => u x ^ 2) ∧
      MeasureTheory.Integrable (fun x : ℝ => u' x ^ 2) ∧
      C * ∫ x : ℝ, u' x ^ 2 < ∫ x : ℝ, u x ^ 2 := by
  let a : ℝ := (max C 0 + 2)⁻¹
  have hden : 0 < max C 0 + 2 := by linarith [le_max_right C 0]
  have ha : 0 < a := inv_pos.mpr hden
  obtain ⟨hu_int, hu_val⟩ := sechScaled_sq_integrable_and_integral a ha
  have hpt : ∀ x : ℝ, sechScaledDeriv a x ^ 2 ≤ a ^ 2 * sechScaled a x ^ 2 := by
    intro x
    have hrel : sechScaledDeriv a x = -a * tanhScaled a x * sechScaled a x := by
      unfold sechScaledDeriv tanhScaled sechScaled
      have hpos : Real.exp (a * x) + Real.exp (-(a * x)) ≠ 0 := ne_of_gt (denom_pos a x)
      field_simp [hpos]
    rw [hrel]
    have hlt := tanhScaled_abs_lt_one a x
    have hsq : tanhScaled a x ^ 2 ≤ 1 := by
      have habs : |tanhScaled a x| ≤ 1 := le_of_lt hlt
      nlinarith [sq_abs (tanhScaled a x), abs_nonneg (tanhScaled a x)]
    have hpow : (-a * tanhScaled a x * sechScaled a x) ^ 2 =
        tanhScaled a x ^ 2 * (a ^ 2 * sechScaled a x ^ 2) := by ring
    rw [hpow]
    exact mul_le_of_le_one_left (mul_nonneg (sq_nonneg a) (sq_nonneg (sechScaled a x))) hsq
  have hu'_int : MeasureTheory.Integrable (fun x : ℝ => sechScaledDeriv a x ^ 2) := by
    refine (hu_int.const_mul (a ^ 2)).mono'
      ((sechScaledDeriv_continuous a).pow 2).aestronglyMeasurable ?_
    refine Filter.Eventually.of_forall fun x => ?_
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    exact hpt x
  have hint_le : ∫ x : ℝ, sechScaledDeriv a x ^ 2 ≤ a ^ 2 * ∫ x : ℝ, sechScaled a x ^ 2 := by
    rw [← MeasureTheory.integral_const_mul]
    exact MeasureTheory.integral_mono hu'_int (hu_int.const_mul (a ^ 2)) hpt
  have hu_pos : 0 < ∫ x : ℝ, sechScaled a x ^ 2 := by
    rw [hu_val]
    exact div_pos (by norm_num) ha
  have hCa2 : C * a ^ 2 < 1 := by
    have h1 : C ≤ max C 0 := le_max_left C 0
    have h2 : max C 0 * a < 1 := by
      have : max C 0 * a = max C 0 / (max C 0 + 2) := by simp [a, div_eq_mul_inv]
      rw [this, div_lt_one hden]
      linarith
    have ha_lt_one : a < 1 := by
      rw [show a = 1 / (max C 0 + 2) by simp [a]]
      rw [div_lt_one hden]
      linarith [le_max_right C 0]
    nlinarith [le_max_right C 0]
  have hstrict : C * ∫ x : ℝ, sechScaledDeriv a x ^ 2 < ∫ x : ℝ, sechScaled a x ^ 2 := by
    by_cases hC : 0 ≤ C
    · calc C * ∫ x : ℝ, sechScaledDeriv a x ^ 2
          ≤ C * (a ^ 2 * ∫ x : ℝ, sechScaled a x ^ 2) := mul_le_mul_of_nonneg_left hint_le hC
        _ = (C * a ^ 2) * ∫ x : ℝ, sechScaled a x ^ 2 := by ring
        _ < 1 * ∫ x : ℝ, sechScaled a x ^ 2 := mul_lt_mul_of_pos_right hCa2 hu_pos
        _ = ∫ x : ℝ, sechScaled a x ^ 2 := one_mul _
    · push Not at hC
      have hnn : 0 ≤ ∫ x : ℝ, sechScaledDeriv a x ^ 2 :=
        MeasureTheory.integral_nonneg fun x => sq_nonneg _
      nlinarith
  exact ⟨sechScaled a, sechScaledDeriv a, sechScaled_hasDerivAt a,
    sechScaledDeriv_continuous a, sechScaled_tendsto_atTop a ha,
    sechScaled_tendsto_atBot a ha, hu_int, hu'_int, hstrict⟩

private lemma part3b_sign_changing_kernel :
    ∃ f u u' : ℝ → ℝ,
      Continuous f ∧
      (∀ x : ℝ, |f x| < 1) ∧
      (∀ x : ℝ, HasDerivAt u (u' x) x) ∧
      Continuous u' ∧
      Filter.Tendsto u Filter.atTop (nhds 0) ∧
      Filter.Tendsto u Filter.atBot (nhds 0) ∧
      MeasureTheory.Integrable (fun x : ℝ => u x ^ 2) ∧
      0 < ∫ x : ℝ, u x ^ 2 ∧
      ∀ x : ℝ, u' x + f x * u x = 0 := by
  have hf_cont : Continuous (tanhScaled 1) := by
    unfold tanhScaled
    have h1 : Continuous (fun x : ℝ => Real.exp (1 * x)) :=
      Real.continuous_exp.comp (continuous_const.mul continuous_id)
    have h2 : Continuous (fun x : ℝ => Real.exp (-(1 * x))) :=
      Real.continuous_exp.comp (continuous_const.mul continuous_id).neg
    exact (h1.sub h2).div (h1.add h2) fun x => ne_of_gt (denom_pos 1 x)
  obtain ⟨hu_int, hu_val⟩ := sechScaled_sq_integrable_and_integral 1 one_pos
  have hu_pos : 0 < ∫ x : ℝ, sechScaled 1 x ^ 2 := by
    rw [hu_val]
    norm_num
  have hker : ∀ x : ℝ, sechScaledDeriv 1 x + tanhScaled 1 x * sechScaled 1 x = 0 := by
    intro x
    unfold sechScaledDeriv tanhScaled sechScaled
    have hpos : Real.exp (1 * x) + Real.exp (-(1 * x)) ≠ 0 := ne_of_gt (denom_pos 1 x)
    field_simp [hpos]
    ring
  exact ⟨tanhScaled 1, sechScaled 1, sechScaledDeriv 1, hf_cont,
    tanhScaled_abs_lt_one 1, sechScaled_hasDerivAt 1, sechScaledDeriv_continuous 1,
    sechScaled_tendsto_atTop 1 one_pos, sechScaled_tendsto_atBot 1 one_pos,
    hu_int, hu_pos, hker⟩

private lemma part4a_hilbert_deriv_coercive (c : ℝ) (uhat : ℝ → ℂ)
    (hc : 0 < c)
    (hint : MeasureTheory.Integrable (fun ξ : ℝ => ‖((|ξ| + c : ℝ) : ℂ) * uhat ξ‖ ^ 2)) :
    c ^ 2 * ∫ ξ : ℝ, ‖uhat ξ‖ ^ 2 ≤ ∫ ξ : ℝ, ‖((|ξ| + c : ℝ) : ℂ) * uhat ξ‖ ^ 2 := by
  have hnorm_eq : ∀ ξ : ℝ,
      ‖((|ξ| + c : ℝ) : ℂ) * uhat ξ‖ ^ 2 = (|ξ| + c) ^ 2 * ‖uhat ξ‖ ^ 2 := by
    intro ξ
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos (by linarith [abs_nonneg ξ] : 0 < |ξ| + c), mul_pow]
  have hu_int : MeasureTheory.Integrable (fun ξ : ℝ => ‖uhat ξ‖ ^ 2) := by
    have hw_cont : Continuous (fun ξ : ℝ => ((|ξ| + c) ^ 2)⁻¹) := by
      refine Continuous.inv₀ ((continuous_abs.add continuous_const).pow 2) fun ξ => ?_
      exact pow_ne_zero 2 (ne_of_gt (by linarith [abs_nonneg ξ] : 0 < |ξ| + c))
    have hmul : MeasureTheory.Integrable
        (fun ξ : ℝ => ((|ξ| + c) ^ 2)⁻¹ * ‖((|ξ| + c : ℝ) : ℂ) * uhat ξ‖ ^ 2) := by
      refine (hint.const_mul ((c ^ 2)⁻¹)).mono'
        (hw_cont.aestronglyMeasurable.mul hint.aestronglyMeasurable) ?_
      refine Filter.Eventually.of_forall fun ξ => ?_
      rw [Real.norm_eq_abs, abs_mul,
          abs_of_nonneg (inv_nonneg.mpr (sq_nonneg (|ξ| + c))),
          abs_of_nonneg (sq_nonneg ‖((|ξ| + c : ℝ) : ℂ) * uhat ξ‖)]
      exact mul_le_mul_of_nonneg_right
        (inv_anti₀ (sq_pos_of_pos hc) (by nlinarith [abs_nonneg ξ])) (sq_nonneg _)
    refine hmul.congr (Filter.Eventually.of_forall fun ξ => ?_)
    dsimp only
    rw [hnorm_eq ξ, ← mul_assoc, inv_mul_cancel₀ (pow_ne_zero 2 (ne_of_gt (by linarith [abs_nonneg ξ]))),
        one_mul]
  rw [← MeasureTheory.integral_const_mul]
  refine MeasureTheory.integral_mono (hu_int.const_mul (c ^ 2)) hint fun ξ => ?_
  rw [hnorm_eq ξ]
  have hle : c ^ 2 ≤ (|ξ| + c) ^ 2 := by nlinarith [abs_nonneg ξ]
  exact mul_le_mul_of_nonneg_right hle (sq_nonneg _)

private lemma part4b_hilbert_deriv_unbounded (C : ℝ) :
    ∃ uhat : ℝ → ℂ,
      Continuous uhat ∧
      MeasureTheory.Integrable (fun ξ : ℝ => ‖uhat ξ‖ ^ 2) ∧
      MeasureTheory.Integrable (fun ξ : ℝ => ‖((|ξ| : ℝ) : ℂ) * uhat ξ‖ ^ 2) ∧
      C * ∫ ξ : ℝ, ‖((|ξ| : ℝ) : ℂ) * uhat ξ‖ ^ 2 < ∫ ξ : ℝ, ‖uhat ξ‖ ^ 2 := by
  let ε : ℝ := (max C 0 + 2)⁻¹
  have hden : 0 < max C 0 + 2 := by linarith [le_max_right C 0]
  have hε : 0 < ε := inv_pos.mpr hden
  let tent : ℝ → ℝ := fun ξ => max 0 (1 - |ξ| / ε)
  let uhat : ℝ → ℂ := fun ξ => (tent ξ : ℂ)
  have htent_cont : Continuous tent :=
    continuous_const.max (continuous_const.sub (continuous_abs.div_const ε))
  have huhat_cont : Continuous uhat := Complex.continuous_ofReal.comp htent_cont
  have hsupp : Function.support uhat ⊆ Set.Icc (-ε) ε := by
    intro ξ hξ
    by_contra hnot
    apply hξ
    have hgt : ε < |ξ| := by
      rw [Set.mem_Icc, not_and_or, not_le, not_le] at hnot
      rcases hnot with h1 | h2
      · rw [abs_of_neg (by linarith)]; linarith
      · rw [abs_of_pos (by linarith)]; linarith
    have hle0 : 1 - |ξ| / ε ≤ 0 := by
      have : 1 < |ξ| / ε := (one_lt_div hε).mpr hgt
      linarith
    simp [uhat, tent, max_eq_left hle0]
  have hcs_norm : HasCompactSupport (fun ξ : ℝ => ‖uhat ξ‖ ^ 2) := by
    refine HasCompactSupport.of_support_subset_isCompact isCompact_Icc fun ξ hξ => hsupp ?_
    intro h0
    apply hξ
    simp [h0]
  have hcs_mul : HasCompactSupport (fun ξ : ℝ => ‖((|ξ| : ℝ) : ℂ) * uhat ξ‖ ^ 2) := by
    refine HasCompactSupport.of_support_subset_isCompact isCompact_Icc fun ξ hξ => hsupp ?_
    intro h0
    apply hξ
    simp [h0]
  have hu_int : MeasureTheory.Integrable (fun ξ : ℝ => ‖uhat ξ‖ ^ 2) :=
    (huhat_cont.norm.pow 2).integrable_of_hasCompactSupport hcs_norm
  have hmul_cont : Continuous (fun ξ : ℝ => ‖((|ξ| : ℝ) : ℂ) * uhat ξ‖ ^ 2) :=
    ((Complex.continuous_ofReal.comp continuous_abs).mul huhat_cont).norm.pow 2
  have hmul_int : MeasureTheory.Integrable (fun ξ : ℝ => ‖((|ξ| : ℝ) : ℂ) * uhat ξ‖ ^ 2) :=
    hmul_cont.integrable_of_hasCompactSupport hcs_mul
  have hpt : ∀ ξ : ℝ, ‖((|ξ| : ℝ) : ℂ) * uhat ξ‖ ^ 2 ≤ ε ^ 2 * ‖uhat ξ‖ ^ 2 := by
    intro ξ
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_abs, mul_pow]
    by_cases hle : |ξ| ≤ ε
    · exact mul_le_mul_of_nonneg_right (by nlinarith [abs_nonneg ξ]) (sq_nonneg _)
    · push Not at hle
      have h0 : uhat ξ = 0 := by
        have hle0 : 1 - |ξ| / ε ≤ 0 := by
          have : 1 < |ξ| / ε := (one_lt_div hε).mpr hle
          linarith
        simp [uhat, tent, max_eq_left hle0]
      simp [h0]
  have hint_le : ∫ ξ : ℝ, ‖((|ξ| : ℝ) : ℂ) * uhat ξ‖ ^ 2 ≤ ε ^ 2 * ∫ ξ : ℝ, ‖uhat ξ‖ ^ 2 := by
    rw [← MeasureTheory.integral_const_mul]
    exact MeasureTheory.integral_mono hmul_int (hu_int.const_mul (ε ^ 2)) hpt
  have hu_pos : 0 < ∫ ξ : ℝ, ‖uhat ξ‖ ^ 2 := by
    rw [MeasureTheory.integral_pos_iff_support_of_nonneg (fun ξ => sq_nonneg _) hu_int]
    have hsub : Set.Ioo (-ε) ε ⊆ Function.support (fun ξ : ℝ => ‖uhat ξ‖ ^ 2) := by
      intro ξ hξ
      have habs : |ξ| < ε := abs_lt.mpr hξ
      have hpos : 0 < 1 - |ξ| / ε := by
        have : |ξ| / ε < 1 := (div_lt_one hε).mpr habs
        linarith
      have ht : tent ξ = 1 - |ξ| / ε := max_eq_right (le_of_lt hpos)
      simp only [Function.mem_support, uhat, Complex.norm_real, Real.norm_eq_abs, ht,
        abs_of_pos hpos]
      exact pow_ne_zero 2 (ne_of_gt hpos)
    have hvol : 0 < MeasureTheory.volume (Set.Ioo (-ε) ε) := by
      rw [Real.volume_Ioo]
      exact ENNReal.ofReal_pos.mpr (by linarith)
    exact lt_of_lt_of_le hvol (MeasureTheory.measure_mono hsub)
  have hCε2 : C * ε ^ 2 < 1 := by
    have h1 : C ≤ max C 0 := le_max_left C 0
    have h2 : max C 0 * ε < 1 := by
      have : max C 0 * ε = max C 0 / (max C 0 + 2) := by simp [ε, div_eq_mul_inv]
      rw [this, div_lt_one hden]
      linarith
    have hε_lt_one : ε < 1 := by
      rw [show ε = 1 / (max C 0 + 2) by simp [ε]]
      rw [div_lt_one hden]
      linarith [le_max_right C 0]
    nlinarith [le_max_right C 0]
  have hstrict : C * ∫ ξ : ℝ, ‖((|ξ| : ℝ) : ℂ) * uhat ξ‖ ^ 2 < ∫ ξ : ℝ, ‖uhat ξ‖ ^ 2 := by
    by_cases hC : 0 ≤ C
    · calc C * ∫ ξ : ℝ, ‖((|ξ| : ℝ) : ℂ) * uhat ξ‖ ^ 2
          ≤ C * (ε ^ 2 * ∫ ξ : ℝ, ‖uhat ξ‖ ^ 2) := mul_le_mul_of_nonneg_left hint_le hC
        _ = (C * ε ^ 2) * ∫ ξ : ℝ, ‖uhat ξ‖ ^ 2 := by ring
        _ < 1 * ∫ ξ : ℝ, ‖uhat ξ‖ ^ 2 := mul_lt_mul_of_pos_right hCε2 hu_pos
        _ = ∫ ξ : ℝ, ‖uhat ξ‖ ^ 2 := one_mul _
    · push Not at hC
      have hnn : 0 ≤ ∫ ξ : ℝ, ‖((|ξ| : ℝ) : ℂ) * uhat ξ‖ ^ 2 :=
        MeasureTheory.integral_nonneg fun ξ => sq_nonneg _
      nlinarith
  exact ⟨uhat, huhat_cont, hu_int, hmul_int, hstrict⟩

end OMA.S_mo_248436

theorem OMA.solution : type_of% @OMA.S_mo_248436.main :=
  ⟨OMA.S_mo_248436.part1_coercive_resolvent, OMA.S_mo_248436.part2_integrating_factor,
   OMA.S_mo_248436.part3a_deriv_unbounded, OMA.S_mo_248436.part3b_sign_changing_kernel,
   OMA.S_mo_248436.part4a_hilbert_deriv_coercive, OMA.S_mo_248436.part4b_hilbert_deriv_unbounded⟩
