import OMAStatements.S_mo_404933

open Set Filter MeasureTheory Complex
open scoped Topology

namespace OMAZ

noncomputable def weight (x : ℝ) : ℝ := Int.fract x * (1 - Int.fract x) / 2 - 1 / 16
noncomputable def kern (z : ℂ) (x : ℝ) : ℂ := (weight x : ℂ) * (x : ℂ) ^ (-z - 2)
noncomputable def corr (z : ℂ) : ℂ := z * (z + 1) * ∫ x in Ioi (1 : ℝ), kern z x
noncomputable def trapFun (z : ℂ) (x : ℝ) : ℂ :=
  (x : ℂ) ^ (-z) + z * (z + 1) * (kern z x + (1 / 16 : ℂ) * (x : ℂ) ^ (-z - 2))

lemma weight_bound (x : ℝ) : |weight x| ≤ 1 / 16 := by
  have h₀ := Int.fract_nonneg x
  have h₁ := (Int.fract_lt_one x).le
  have h₂ := mul_nonneg h₀ (sub_nonneg.mpr h₁)
  rw [weight, abs_le]
  constructor <;> nlinarith [sq_nonneg (Int.fract x - 1 / 2)]

lemma kern_meas (z : ℂ) : Measurable (kern z) := by
  unfold kern weight Int.fract
  fun_prop

lemma norm_kern (z : ℂ) {x : ℝ} (hx : 1 < x) : ‖kern z x‖ ≤ (1 / 16) * x ^ (-z.re - 2) := by
  rw [kern, norm_mul, norm_real, Real.norm_eq_abs, norm_cpow_eq_rpow_re_of_pos (by linarith : 0 < x)]
  simp only [sub_re, neg_re, re_ofNat]
  gcongr
  exact weight_bound x

lemma kern_int {z : ℂ} (hz : -1 < z.re) : IntegrableOn (kern z) (Ioi 1) := by
  have hb := (integrableOn_Ioi_rpow_of_lt (a := -z.re - 2) (by linarith) (by norm_num : (0 : ℝ) < 1)).const_mul (1 / 16)
  apply hb.mono' (kern_meas z).aestronglyMeasurable
  rw [ae_restrict_iff' measurableSet_Ioi]
  exact Eventually.of_forall fun x hx => norm_kern z hx

lemma norm_integral_kern {z : ℂ} (hz : -1 < z.re) :
    ‖∫ x in Ioi (1 : ℝ), kern z x‖ ≤ (1 / 16) / (z.re + 1) := by
  have hb : IntegrableOn (fun x : ℝ => (1 / 16) * x ^ (-z.re - 2)) (Ioi 1) :=
    (integrableOn_Ioi_rpow_of_lt (by linarith) (by norm_num : (0 : ℝ) < 1)).const_mul _
  calc
    _ ≤ ∫ x in Ioi (1 : ℝ), (1 / 16) * x ^ (-z.re - 2) := by
      refine (norm_integral_le_integral_norm _).trans ?_
      exact setIntegral_mono_on (kern_int hz).norm hb measurableSet_Ioi (fun x hx => norm_kern z hx)
    _ = _ := by
      rw [integral_const_mul, integral_Ioi_rpow_of_lt (by linarith) (by norm_num)]
      rw [Real.one_rpow, show -z.re - 2 + 1 = -(z.re + 1) by ring, neg_div_neg_eq, mul_one_div]

lemma diff_int {z : ℂ} (hz : -1 < z.re) :
    DifferentiableAt ℂ (fun y : ℂ => ∫ x in Ioi (1 : ℝ), kern y x) z := by
  let e : ℝ := (z.re + 1) / 3
  have he : 0 < e := by dsimp [e]; linarith
  let S := {y : ℂ | z.re - e < y.re}
  have hS : S ∈ 𝓝 z := (isOpen_lt continuous_const continuous_re).mem_nhds (by dsimp [S]; linarith)
  let D (y : ℂ) (x : ℝ) := -(Real.log x : ℂ) * kern y x
  have hm (y : ℂ) : Measurable (D y) := by
    dsimp [D]
    exact (Complex.continuous_ofReal.measurable.comp Real.measurable_log).neg.mul (kern_meas y)
  have hb : IntegrableOn (fun x : ℝ => (1 / 16 / e) * x ^ (-z.re - 2 + 2 * e)) (Ioi 1) := by
    apply Integrable.const_mul
    apply integrableOn_Ioi_rpow_of_lt (by dsimp [e]; linarith) (by norm_num)
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le hS
    (Eventually.of_forall fun y => (kern_meas y).aestronglyMeasurable) (kern_int hz)
    (hm z).aestronglyMeasurable ?_ hb ?_).2.differentiableAt
  · rw [ae_restrict_iff' measurableSet_Ioi]
    filter_upwards with x hx y hy
    have hx' : 1 < x := hx
    have hxp : 0 < x := by linarith
    have hy' : z.re - e < y.re := hy
    have hl : 0 ≤ Real.log x := Real.log_nonneg hx'.le
    calc
      ‖D y x‖ = Real.log x * ‖kern y x‖ := by simp [D, Real.norm_eq_abs, abs_of_nonneg hl]
      _ ≤ (x ^ e / e) * (1 / 16 * x ^ (-y.re - 2)) :=
        mul_le_mul (Real.log_le_rpow_div hxp.le he) (norm_kern y hx') (norm_nonneg _) (by positivity)
      _ = (1 / 16 / e) * x ^ (-y.re - 2 + e) := by
        rw [Real.rpow_add hxp]; ring
      _ ≤ _ := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        exact Real.rpow_le_rpow_of_exponent_le hx'.le (by linarith)
  · rw [ae_restrict_iff' measurableSet_Ioi]
    filter_upwards with x hx y hy
    have hx' : 1 < x := hx
    have hx0 : (x : ℂ) ≠ 0 := ofReal_ne_zero.mpr (by linarith)
    have hd := (((hasDerivAt_id y).neg.sub_const (2 : ℂ)).const_mul (Complex.log (x : ℂ))).cexp.const_mul (weight x : ℂ)
    have hf : (fun t : ℂ => kern t x) = fun t => (weight x : ℂ) * cexp (Complex.log (x : ℂ) * (-t - 2)) := by
      funext t
      rw [kern, cpow_def_of_ne_zero hx0]
    rw [hf]
    change HasDerivAt (fun t => (weight x : ℂ) * cexp (Complex.log (x : ℂ) * (-t - 2)))
      ((weight x : ℂ) * (cexp (Complex.log (x : ℂ) * (-y - 2)) * (Complex.log (x : ℂ) * -1))) y at hd
    convert hd using 1 <;> try rfl
    simp only [D, kern, cpow_def_of_ne_zero hx0, ← ofReal_log (by linarith : 0 ≤ x)]
    ring

lemma diff_corr {z : ℂ} (hz : -1 < z.re) : DifferentiableAt ℂ corr z := by
  unfold corr
  exact (differentiableAt_id.mul (differentiableAt_id.add_const 1)).mul (diff_int hz)

lemma cpowD {x : ℝ} (hx : 0 < x) (r : ℂ) : HasDerivAt (fun t : ℝ => (t : ℂ) ^ r) (r * (x : ℂ) ^ (r - 1)) x := by
  by_cases hr : r = 0
  · simpa [hr] using (hasDerivAt_const x (1 : ℂ))
  · exact hasDerivAt_ofReal_cpow_const hx.ne' hr

lemma trap_cell (z : ℂ) (n : ℕ) :
    (∫ x in ((n : ℝ) + 1)..((n : ℝ) + 1 + 1), trapFun z x) =
      ((((n : ℝ) + 1 : ℝ) : ℂ) ^ (-z) + (((n : ℝ) + 1 + 1 : ℝ) : ℂ) ^ (-z)) / (2 : ℂ) := by
  let a : ℝ := n + 1
  let b : ℝ := a + 1
  change (∫ x in a..b, trapFun z x) = ((a : ℂ) ^ (-z) + (b : ℂ) ^ (-z)) / 2
  have hab : a ≤ b := by dsimp [b]; linarith
  have ha : 0 < a := by dsimp [a]; positivity
  let f (x : ℝ) : ℂ := (x : ℂ) ^ (-z)
  let g (x : ℝ) : ℂ := -z * (x : ℂ) ^ (-z - 1)
  let p (x : ℝ) : ℂ := ((x : ℂ) - (a : ℂ)) * (1 - ((x : ℂ) - (a : ℂ))) / 2
  let q (x : ℝ) : ℂ := (1 - 2 * ((x : ℂ) - (a : ℂ))) / 2
  let H (x : ℝ) : ℂ := f x + z * (z + 1) * (p x * (x : ℂ) ^ (-z - 2))
  have ho (x : ℝ) : HasDerivAt (fun y : ℝ => (y : ℂ)) 1 x := by
    simpa using (hasDerivAt_id (x : ℂ)).comp_ofReal
  have hp (x : ℝ) : HasDerivAt p (q x) x := by
    have hd := (ho x).sub_const (a : ℂ)
    convert (hd.mul ((hasDerivAt_const x (1 : ℂ)).sub hd)).div_const (2 : ℂ) using 1 <;>
      first | rfl | (simp [p, q] <;> ring)
  have hq (x : ℝ) : HasDerivAt q (-1) x := by
    have hd := ((hasDerivAt_const x (1 : ℂ)).sub (((ho x).sub_const (a : ℂ)).const_mul (2 : ℂ))).div_const (2 : ℂ)
    have e : ((0 - 2 * 1) / 2 : ℂ) = -1 := by norm_num
    rw [e] at hd
    exact hd
  have hprim (x : ℝ) (hx : x ∈ uIcc a b) : HasDerivAt (fun t => p t * g t - q t * f t) (H x) x := by
    rw [uIcc_of_le hab] at hx
    have hx0 := ha.trans_le hx.1
    have hg : HasDerivAt g ((-z) * ((-z - 1) * (x : ℂ) ^ (-z - 1 - 1))) x := (cpowD hx0 (-z - 1)).const_mul (-z)
    have hf : HasDerivAt f (g x) x := cpowD hx0 (-z)
    convert ((hp x).mul hg).sub ((hq x).mul hf) using 1 <;> try rfl
    simp only [H, show -z - 1 - 1 = -z - 2 by ring]
    ring
  have hcont : ContinuousOn H (uIcc a b) := by
    intro x hx
    rw [uIcc_of_le hab] at hx
    have hx0 := ha.trans_le hx.1
    exact ((cpowD hx0 (-z)).continuousAt.add
      (((hp x).continuousAt.mul (cpowD hx0 (-z - 2)).continuousAt).const_mul (z * (z + 1)))).continuousWithinAt
  calc
    _ = ∫ x in a..b, H x := by
      apply intervalIntegral.integral_congr
      rw [uIcc_of_le hab]
      intro x hx
      have he : ((Int.fract x : ℝ) : ℂ) * (1 - ((Int.fract x : ℝ) : ℂ)) / 2 = p x := by
        rcases eq_or_lt_of_le hx.2 with rfl | hx'
        · have hb : b = (((n : ℤ) + 2 : ℤ) : ℝ) := by push_cast; dsimp [b, a]; ring
          rw [hb, Int.fract_intCast]
          push_cast
          simp [p, a] <;> ring
        · have hf : ⌊x⌋ = (n : ℤ) + 1 := Int.floor_eq_iff.mpr (by push_cast; exact ⟨hx.1, hx'⟩)
          simp [Int.fract, hf, p, a]
      simp only [trapFun, H, f, kern, weight, ofReal_sub, ofReal_div, ofReal_mul, ofReal_one, ofReal_ofNat]
      rw [sub_mul, sub_add_cancel, he]
    _ = _ := by
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hprim (hcont.intervalIntegrable)]
      simp [f, p, q, b]
      ring

lemma trap_sum (z : ℂ) (N : ℕ) (hi : IntegrableOn (trapFun z) (Ioi 1)) :
    (∫ x in (1 : ℝ)..((N : ℝ) + 1), trapFun z x) =
      (∑ n ∈ Finset.range N, (n + 1 : ℂ) ^ (-z)) + (((N : ℂ) + 1) ^ (-z) - 1) / 2 := by
  have hI {a b : ℝ} (ha : 1 ≤ a) (hab : a ≤ b) : IntervalIntegrable (trapFun z) volume a b :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hab).mpr (hi.mono_set fun x hx => ha.trans_lt hx.1)
  induction N with
  | zero => simp
  | succ N ih =>
    push_cast
    have hn : 0 ≤ (N : ℝ) := Nat.cast_nonneg _
    have i₁ := hI (a := 1) (b := (N : ℝ) + 1) le_rfl (by linarith)
    have i₂ := hI (a := (N : ℝ) + 1) (b := (N : ℝ) + 1 + 1) (by linarith) (by linarith)
    rw [← intervalIntegral.integral_add_adjacent_intervals i₁ i₂, ih, trap_cell, Finset.sum_range_succ]
    push_cast
    ring

lemma rep_right {z : ℂ} (hz : 1 < z.re) : riemannZeta₀ z = 1 / 2 + z / 16 + corr z := by
  have hki := kern_int (z := z) (by linarith)
  have hf : (-z).re < -1 := by rw [neg_re]; linarith
  have hg : (-z - 2).re < -1 := by simp only [sub_re, neg_re, re_ofNat]; linarith
  have hfp := integrableOn_Ioi_cpow_of_lt hf (by norm_num : (0 : ℝ) < 1)
  have hgp := integrableOn_Ioi_cpow_of_lt hg (by norm_num : (0 : ℝ) < 1)
  have hgc : IntegrableOn (fun x : ℝ => (1 / 16 : ℂ) * (x : ℂ) ^ (-z - 2)) (Ioi 1) := hgp.const_mul _
  have hga : IntegrableOn (fun x : ℝ => kern z x + (1 / 16 : ℂ) * (x : ℂ) ^ (-z - 2)) (Ioi 1) := hki.add hgc
  have hgb : IntegrableOn (fun x : ℝ => z * (z + 1) * (kern z x + (1 / 16 : ℂ) * (x : ℂ) ^ (-z - 2))) (Ioi 1) := hga.const_mul _
  have htf : IntegrableOn (trapFun z) (Ioi 1) := hfp.add hgb
  have H := intervalIntegral_tendsto_integral_Ioi 1 htf
    (tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop : Tendsto (fun n : ℕ => (n : ℝ) + 1) atTop atTop)
  have hsum : Summable (fun n : ℕ => (n + 1 : ℂ) ^ (-z)) := by
    simp only [Complex.cpow_neg, ← one_div]
    simpa only [Nat.cast_add, Nat.cast_one] using ((summable_nat_add_iff 1).mpr (Complex.summable_one_div_nat_cpow.mpr hz))
  have hsum' : Tendsto (fun N : ℕ => ∑ n ∈ Finset.range N, (n + 1 : ℂ) ^ (-z)) atTop (𝓝 (riemannZeta z)) := by
    rw [zeta_eq_tsum_one_div_nat_add_one_cpow hz]
    simpa only [cpow_neg, one_div] using hsum.hasSum.tendsto_sum_nat
  have HH := hsum'.add ((hsum.tendsto_atTop_zero.sub (tendsto_const_nhds (x := (1 : ℂ)))).div_const (2 : ℂ))
  simp_rw [trap_sum z _ htf] at H
  have hI := tendsto_nhds_unique H HH
  have h1 : z ≠ 1 := fun h => by rw [h, one_re] at hz; linarith
  have h2 : z + 1 ≠ 0 := fun h => by have h' := congrArg Complex.re h; simp at h'; linarith
  have hi1 : (∫ x in Ioi (1 : ℝ), (x : ℂ) ^ (-z)) = (z - 1)⁻¹ := by
    rw [integral_Ioi_cpow_of_lt hf (by norm_num), ofReal_one, one_cpow, show -z + 1 = -(z - 1) by ring]
    simp only [neg_div_neg_eq, one_div]
  have hi2 : (∫ x in Ioi (1 : ℝ), (x : ℂ) ^ (-z - 2)) = (z + 1)⁻¹ := by
    rw [integral_Ioi_cpow_of_lt hg (by norm_num), ofReal_one, one_cpow, show -z - 2 + 1 = -(z + 1) by ring]
    simp only [neg_div_neg_eq, one_div]
  simp only [trapFun] at hI
  rw [integral_add hfp hgb, integral_const_mul, integral_add hki hgc, integral_const_mul, hi1, hi2,
    riemannZeta_eq_inv_sub_add h1] at hI
  have he : z * (z + 1) * ((∫ x in Ioi (1 : ℝ), kern z x) + 1 / 16 * (z + 1)⁻¹) = corr z + z / 16 := by
    rw [mul_add, corr]
    field_simp
  rw [he] at hI
  linear_combination -hI

lemma rep_all (f : ℂ → ℂ) (hd : ∀ {z : ℂ}, -1 < z.re → DifferentiableAt ℂ f z)
    (hR : ∀ {z : ℂ}, 1 < z.re → riemannZeta₀ z = 1 / 2 + z / 16 + f z)
    {z : ℂ} (hz : -1 < z.re) : riemannZeta₀ z = 1 / 2 + z / 16 + f z := by
  let S : Set ℂ := {w | -1 < w.re}
  have ho : IsOpen S := isOpen_lt continuous_const continuous_re
  have hA : AnalyticOnNhd ℂ riemannZeta₀ S := differentiable_riemannZeta₀.differentiableOn.analyticOnNhd ho
  have hB : DifferentiableOn ℂ (fun w : ℂ => 1 / 2 + w / 16 + f w) S := by
    intro w hw
    have hd' := hd hw
    exact ((differentiableAt_const _).add (differentiableAt_id.div_const _)).add hd' |>.differentiableWithinAt
  exact hA.eqOn_of_preconnected_of_eventuallyEq (hB.analyticOnNhd ho) (convex_halfSpace_re_gt _).isPreconnected
    (by norm_num [S] : (2 : ℂ) ∈ S)
    (eventuallyEq_of_mem ((isOpen_lt continuous_const continuous_re).mem_nhds (by norm_num : 1 < (2 : ℂ).re)) (fun w hw => hR hw)) hz

lemma disk_re {s : ℝ} (hs : 1 / 2 ≤ s) {z : ℂ} (hz : z ∈ Metric.closedBall (s : ℂ) 1) : -1 < z.re := by
  have hd : ‖z - (s : ℂ)‖ ≤ 1 := by simpa [Metric.mem_closedBall, dist_eq_norm] using hz
  have hr := abs_re_le_norm (z - (s : ℂ))
  rw [sub_re, ofReal_re] at hr
  have h := (abs_le.mp (hr.trans hd)).1
  linarith

lemma disk_est {s : ℝ} (hs : 1 / 2 ≤ s) (hs' : s ≤ 3 / 2) {z : ℂ}
    (hz : z ∈ Metric.closedBall (s : ℂ) 1) : ‖z‖ * ‖z + 1‖ ≤ (15 / 4) * (z.re + 1) := by
  have hd : ‖z - (s : ℂ)‖ ≤ 1 := by simpa [Metric.mem_closedBall, dist_eq_norm] using hz
  have hu : 0 < z.re + 1 := by linarith [disk_re hs hz]
  have hb : ‖z‖ ≤ 5 / 2 := by
    calc
      ‖z‖ = ‖z - (s : ℂ) + s‖ := by rw [sub_add_cancel]
      _ ≤ ‖z - (s : ℂ)‖ + ‖(s : ℂ)‖ := norm_add_le _ _
      _ ≤ 5 / 2 := by rw [norm_real, Real.norm_eq_abs, abs_of_nonneg (by linarith : 0 ≤ s)]; linarith
  have hd2 : (z.re - s)^2 + z.im^2 ≤ 1 := by
    have hh := pow_le_pow_left₀ (norm_nonneg _) hd 2
    rw [Complex.sq_norm, normSq_apply] at hh
    simp only [sub_re, sub_im, ofReal_re, ofReal_im, sub_zero] at hh
    nlinarith
  have hr2 : ‖z + 1‖ ^ 2 = (z.re + 1)^2 + z.im^2 := by
    rw [Complex.sq_norm, normSq_apply]
    simp only [add_re, add_im, one_re, one_im, add_zero]
    ring
  have hc : ‖z + 1‖ ≤ (3 / 2) * (z.re + 1) := by
    have hp : (3 / 2 : ℝ)^2 ≤ (s + 1)^2 := pow_le_pow_left₀ (by norm_num) (by linarith) 2
    have hh : z.im^2 ≤ (z.re+1)^2 := by
      nlinarith [sq_nonneg ((z.re - s) + (z.re+1))]
    by_contra! h
    nlinarith [mul_self_lt_mul_self (by positivity : 0 ≤ (3 / 2) * (z.re + 1)) h]
  exact (mul_le_mul hb hc (norm_nonneg _) (by norm_num)).trans_eq (by ring)

lemma cauchy_unit (f : ℂ → ℂ) (s : ℂ) (M : ℝ)
    (hd : DifferentiableOn ℂ f (Metric.closedBall s 1))
    (hb : ∀ z ∈ Metric.closedBall s 1, ‖f z‖ ≤ M) (k : ℕ) :
    ‖iteratedDeriv k f s‖ ≤ k.factorial * M := by
  have hp := hd.hasFPowerSeriesOnBall (R := 1) (by norm_num)
  have ha := hp.factorial_smul (1 : ℂ) k
  have hcircle (θ : ℝ) : circleMap s 1 θ ∈ Metric.closedBall s 1 := by
    apply Metric.sphere_subset_closedBall
    exact circleMap_mem_sphere s (by norm_num) θ
  have hcont : Continuous (fun θ => ‖f (circleMap s 1 θ)‖) :=
    (hd.continuousOn.comp_continuous (continuous_circleMap _ _) hcircle).norm
  have hpos : 0 ≤ 2 * Real.pi := by positivity
  have hi : (∫ θ in (0 : ℝ)..(2 * Real.pi), ‖f (circleMap s 1 θ)‖) ≤ (2 * Real.pi) * M := by
    calc
      _ ≤ ∫ _ in (0 : ℝ)..(2 * Real.pi), M := intervalIntegral.integral_mono_on hpos
        (hcont.intervalIntegrable _ _) intervalIntegrable_const (fun θ _ => hb _ (hcircle θ))
      _ = _ := by simp [intervalIntegral.integral_const]
  have hn := norm_cauchyPowerSeries_le f s 1 k
  simp only [abs_one, inv_one, one_pow, mul_one] at hn
  have hB : ‖cauchyPowerSeries f s 1 k‖ ≤ M := hn.trans (by
    calc
      _ ≤ (2 * Real.pi)⁻¹ * ((2 * Real.pi) * M) := mul_le_mul_of_nonneg_left hi (by positivity)
      _ = _ := inv_mul_cancel_left₀ (by positivity) _)
  rw [iteratedDeriv_eq_iteratedFDeriv, ← ha, nsmul_eq_mul, norm_mul, Complex.norm_natCast]
  exact mul_le_mul_of_nonneg_left ((ContinuousMultilinearMap.le_opNorm _ _).trans (by simpa using hB)) (by positivity)

lemma corr_bound (s : ℝ) (hs : 1 / 2 ≤ s) (hs' : s ≤ 3 / 2) (k : ℕ) :
    ‖iteratedDeriv k corr (s : ℂ)‖ ≤ k.factorial * (15 / 64) := by
  apply cauchy_unit
  · exact fun z hz => (diff_corr (disk_re hs hz)).differentiableWithinAt
  · intro z hz
    have hr := disk_re hs hz
    have hp : 0 < z.re + 1 := by linarith
    rw [corr, norm_mul, norm_mul]
    calc
      _ ≤ (‖z‖ * ‖z + 1‖) * ((1 / 16) / (z.re + 1)) :=
        mul_le_mul_of_nonneg_left (norm_integral_kern hr) (by positivity)
      _ ≤ ((15 / 4) * (z.re + 1)) * ((1 / 16) / (z.re + 1)) :=
        mul_le_mul_of_nonneg_right (disk_est hs hs' hz) (by positivity)
      _ = _ := by field_simp <;> norm_num

lemma lin_one (z : ℂ) : iteratedDeriv 1 (fun w : ℂ => w / 16) z = 1 / 16 := by
  rw [iteratedDeriv_one]
  exact ((hasDerivAt_id z).div_const (16 : ℂ)).deriv

lemma lin_two (z : ℂ) : iteratedDeriv 2 (fun w : ℂ => w / 16) z = 0 := by
  rw [show (2 : ℕ) = 1 + 1 by rfl, iteratedDeriv_succ]
  simp only [funext lin_one, deriv_const]

lemma zeta_error (s : ℝ) (hs : 1 / 2 ≤ s) (hs' : s ≤ 3 / 2) (h1 : s ≠ 1) (k : ℕ) (hk : k = 1 ∨ k = 2) :
    |(iteratedDeriv k riemannZeta (s : ℂ) - iteratedDeriv k (fun z : ℂ => (z - 1)⁻¹) (s : ℂ)).re| < 1 / 2 := by
  have hs0 : -1 < (s : ℂ).re := by simpa only [ofReal_re] using (show -1 < s by linarith)
  have hs1 : (s : ℂ) ≠ 1 := by exact_mod_cast h1
  have hS : {w : ℂ | -1 < w.re} ∈ 𝓝 (s : ℂ) := (isOpen_lt continuous_const continuous_re).mem_nhds hs0
  have he : riemannZeta =ᶠ[𝓝 (s : ℂ)] fun w => (w - 1)⁻¹ + ((1 / 2 : ℂ) + (w / 16 + corr w)) := by
    filter_upwards [hS, (isOpen_ne : IsOpen {w : ℂ | w ≠ 1}).mem_nhds hs1] with w hw h1w
    rw [riemannZeta_eq_inv_sub_add h1w, rep_all corr diff_corr rep_right hw]
    ring
  have hf : ContDiffAt ℂ (k : WithTop ℕ∞) corr (s : ℂ) := by
    exact (DifferentiableOn.analyticAt (fun w hw => (diff_corr hw).differentiableWithinAt) hS).contDiffAt
  have hp : ContDiffAt ℂ (k : WithTop ℕ∞) (fun w : ℂ => (w - 1)⁻¹) (s : ℂ) :=
    (contDiffAt_id.sub contDiffAt_const).inv (sub_ne_zero.mpr hs1)
  have hl : ContDiffAt ℂ (k : WithTop ℕ∞) (fun w : ℂ => w / 16) (s : ℂ) := by fun_prop
  have H := he.iteratedDeriv_eq k
  change iteratedDeriv k riemannZeta (s : ℂ) = iteratedDeriv k ((fun w : ℂ => (w - 1)⁻¹) + (fun w => (1 / 2 : ℂ) + (w / 16 + corr w))) (s : ℂ) at H
  have hk0 : 0 < k := by rcases hk with rfl | rfl <;> decide
  rw [iteratedDeriv_add hp (contDiffAt_const.add (hl.add hf)), iteratedDeriv_const_add hk0] at H
  change _ = _ + iteratedDeriv k ((fun w : ℂ => w / 16) + corr) (s : ℂ) at H
  rw [iteratedDeriv_add hl hf] at H
  rw [H, add_sub_cancel_left]
  apply (abs_re_le_norm _).trans_lt
  have hb := corr_bound s hs hs' k
  rcases hk with rfl | rfl
  · rw [lin_one]
    refine (norm_add_le _ _).trans_lt ?_
    norm_num [Complex.norm_div] at hb ⊢
    linarith
  · rw [lin_two, zero_add]
    norm_num [Nat.factorial] at hb
    linarith

lemma pole_one {z : ℂ} (hz : z ≠ 1) : deriv (fun w : ℂ => (w - 1)⁻¹) z = -((z - 1)^2)⁻¹ := by
  have h := (((hasDerivAt_id z).sub_const (1 : ℂ)).inv (sub_ne_zero.mpr hz)).deriv
  change deriv (fun w : ℂ => (w - 1)⁻¹) z = -(1 : ℂ) / (z - 1)^2 at h
  simpa only [neg_div, one_div] using h

lemma pole_two {z : ℂ} (hz : z ≠ 1) : iteratedDeriv 2 (fun w : ℂ => (w - 1)⁻¹) z = 2 / (z - 1)^3 := by
  rw [show (2 : ℕ) = 1 + 1 by rfl, iteratedDeriv_succ, iteratedDeriv_one]
  have he : (deriv fun w : ℂ => (w - 1)⁻¹) =ᶠ[𝓝 z] (fun w : ℂ => -((w - 1)^2)⁻¹) := by
    filter_upwards [(isOpen_ne : IsOpen {w : ℂ | w ≠ 1}).mem_nhds hz] with w hw
    exact pole_one hw
  rw [he.deriv_eq]
  have hn : z - 1 ≠ 0 := sub_ne_zero.mpr hz
  have hh := ((((hasDerivAt_id z).sub_const (1 : ℂ)).pow 2).inv (pow_ne_zero _ hn)).neg.deriv
  change deriv (fun w : ℂ => -((w - 1)^2)⁻¹) z = -(-(↑(2 : ℕ) * (z - 1) ^ (2 - 1 : ℕ) * 1) / ((z - 1)^2)^2) at hh
  rw [hh]
  norm_num
  field_simp

lemma nearest_of_abs (x : ℝ) (m : ℤ) (h : |x - m| < 1 / 2) : round x = m := by
  rw [round_eq_div]
  rw [abs_lt] at h
  have hf : ⌊2 * x⌋ = 2 * m - 1 ∨ ⌊2 * x⌋ = 2 * m := by
    have hl : 2 * m - 1 ≤ ⌊2 * x⌋ := Int.le_floor.mpr (by push_cast; linarith)
    have hu : ⌊2 * x⌋ < 2 * m + 1 := Int.floor_lt.mpr (by push_cast; linarith)
    omega
  rcases hf with hf | hf <;> rw [hf] <;> omega

lemma rounded (B : ℤ) (hB : 2 ≤ B) :
    (round (iteratedDeriv 1 riemannZeta (1 - 1 / (B : ℂ))).re = -(B ^ 2) ∧
     round (iteratedDeriv 1 riemannZeta (1 + 1 / (B : ℂ))).re = -(B ^ 2)) ∧
    round (iteratedDeriv 2 riemannZeta (1 - 1 / (B : ℂ))).re = -(B ^ 3) * 2 := by
  have hb : (2 : ℝ) ≤ (B : ℝ) := by exact_mod_cast hB
  have hpos : 0 < (1 : ℝ) / (B : ℝ) := by positivity
  have hle : (1 : ℝ) / (B : ℝ) ≤ 1 / 2 := by gcongr
  have hn : (B : ℂ) ≠ 0 := by exact_mod_cast (show B ≠ 0 by omega)
  have hm : (1 - 1 / (B : ℂ)) ≠ 1 := by intro h; apply one_div_ne_zero hn; linear_combination -h
  have hp : (1 + 1 / (B : ℂ)) ≠ 1 := by intro h; apply one_div_ne_zero hn; linear_combination h
  have em := zeta_error (1 - 1 / B) (by linarith) (by linarith) (by linarith)
  have ep := zeta_error (1 + 1 / B) (by linarith) (by linarith) (by linarith)
  push_cast at em ep
  have hm₁ := em 1 (Or.inl rfl)
  have hp₁ := ep 1 (Or.inl rfl)
  have hm₂ := em 2 (Or.inr rfl)
  simp only [iteratedDeriv_one] at hm₁ hp₁
  rw [pole_one hm] at hm₁
  rw [pole_one hp] at hp₁
  rw [pole_two hm] at hm₂
  have e₁ : -((1 - 1 / (B : ℂ) - 1) ^ 2)⁻¹ = ((-(B ^ 2) : ℤ) : ℂ) := by
    rw [show 1 - 1 / (B : ℂ) - 1 = -(B : ℂ)⁻¹ by simp [one_div]]
    simp
  have e₂ : -((1 + 1 / (B : ℂ) - 1) ^ 2)⁻¹ = ((-(B ^ 2) : ℤ) : ℂ) := by
    rw [show 1 + 1 / (B : ℂ) - 1 = (B : ℂ)⁻¹ by simp [one_div]]
    simp
  have e₃ : 2 / (1 - 1 / (B : ℂ) - 1)^3 = ((-(B ^ 3) * 2 : ℤ) : ℂ) := by
    rw [show 1 - 1 / (B : ℂ) - 1 = -(B : ℂ)⁻¹ by simp [one_div]]
    simp [pow_succ, div_eq_mul_inv, mul_comm]
  rw [e₁, sub_re, ← ofReal_intCast (-(B ^ 2)), ofReal_re] at hm₁
  rw [e₂, sub_re, ← ofReal_intCast (-(B ^ 2)), ofReal_re] at hp₁
  rw [e₃, sub_re, ← ofReal_intCast (-(B ^ 3) * 2), ofReal_re] at hm₂
  simpa only [iteratedDeriv_one] using And.intro (And.intro (nearest_of_abs _ _ hm₁) (nearest_of_abs _ _ hp₁)) (nearest_of_abs _ _ hm₂)

end OMAZ

theorem OMA.solution : type_of% @OMA.S_mo_404933.main := by
  constructor
  · intro B hB
    have h : (2 : ℤ) ≤ (B : ℤ) := by exact_mod_cast hB
    obtain ⟨⟨hm, hp⟩, _⟩ := OMAZ.rounded (B : ℤ) h
    unfold OMA.S_mo_404933.zetaDeriv
    push_cast
    simpa only [Int.cast_natCast] using hm.trans hp.symm
  · intro k hk B hB
    have h : (2 : ℤ) ≤ (B : ℤ) := by exact_mod_cast hB
    obtain ⟨⟨hm, _⟩, ht⟩ := OMAZ.rounded (B : ℤ) h
    unfold OMA.S_mo_404933.zetaDeriv
    push_cast
    rcases hk with rfl | rfl
    · simpa [Nat.factorial] using hm
    · rw [← neg_mul]
      simpa [Nat.factorial] using ht
