import OMAStatements.S_mo_188257

/- Crux. For every real p > 1 and every real M, there exists a natural n
such that
  M < exp (-(n : ℝ)^2 - (n : ℝ) - 3) *
    (exp ((n : ℝ)^2 - 2 * (n : ℝ) - 5)) ^ p.
The factors are the length of the nth spike core and a lower bound for
the pth power of the constructed function on that entire core. -/

open MeasureTheory Filter Set
open scoped Topology ENNReal

namespace OMA

noncomputable section

private def centre (n : ℕ) : ℝ := Real.exp (-(n : ℝ) - 1)
private def width (n : ℕ) : ℝ := Real.exp (-(n : ℝ)^2 - (n : ℝ) - 3)
private def height (n : ℕ) : ℝ := Real.exp ((n : ℝ)^2)

private def outer (n : ℕ) : Set ℝ :=
  Icc (centre n - width n) (centre n + width n)

private def core (n : ℕ) : Set ℝ :=
  Icc (centre n - width n / 2) (centre n + width n / 2)

private def bump (n : ℕ) (x : ℝ) : ℝ :=
  height n * max 0 (1 - |x - centre n| / width n)

private def tents (x : ℝ) : ℝ := ∑' n : ℕ, bump n x

private def exampleFun (x : ℝ) : ℝ := min (x ^ 2) 1 * tents x

private lemma width_pos (n : ℕ) : 0 < width n := Real.exp_pos _

private lemma centre_pos (n : ℕ) : 0 < centre n := Real.exp_pos _

private lemma exp_neg_one_le_half : Real.exp (-1) ≤ 1 / 2 := by
  rw [Real.exp_neg]
  simpa only [one_div] using
    one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 2) Real.exp_one_gt_two.le

private lemma centre_le_half (n : ℕ) : centre n ≤ 1 / 2 := by
  refine le_trans (Real.exp_le_exp.mpr ?_) exp_neg_one_le_half
  have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  linarith

private lemma width_le_half (n : ℕ) : width n ≤ centre n / 2 := by
  calc
    width n ≤ Real.exp ((-(n : ℝ) - 1) + (-1)) := by
      apply Real.exp_le_exp.mpr
      nlinarith [sq_nonneg (n : ℝ)]
    _ = centre n * Real.exp (-1) := Real.exp_add _ _
    _ ≤ centre n / 2 := by
      rw [div_eq_mul_one_div]
      exact mul_le_mul_of_nonneg_left exp_neg_one_le_half (centre_pos n).le

private lemma outer_bounds (n : ℕ) {x : ℝ} (hx : x ∈ outer n) :
    0 < x ∧ x ≤ 2 * centre n := by
  obtain ⟨hl, hr⟩ := hx
  have hc := centre_pos n
  have hw := width_le_half n
  constructor <;> linarith

private lemma core_subset_outer (n : ℕ) : core n ⊆ outer n := by
  intro x hx
  obtain ⟨hl, hr⟩ := hx
  have hw := width_pos n
  exact ⟨by linarith, by linarith⟩

private lemma core_subset_unit (n : ℕ) : core n ⊆ Icc (0 : ℝ) 1 := by
  intro x hx
  obtain ⟨hpos, hupper⟩ := outer_bounds n (core_subset_outer n hx)
  exact ⟨hpos.le, by linarith [centre_le_half n]⟩

private lemma bump_nonneg (n : ℕ) (x : ℝ) : 0 ≤ bump n x :=
  mul_nonneg (Real.exp_pos _).le (le_max_left _ _)

private lemma bump_le_height (n : ℕ) (x : ℝ) : bump n x ≤ height n := by
  unfold bump
  apply mul_le_of_le_one_right (Real.exp_pos _).le
  exact max_le (by norm_num) (sub_le_self _ (div_nonneg (abs_nonneg _) (width_pos n).le))

private lemma bump_eq_zero (n : ℕ) {x : ℝ} (hx : x ∉ outer n) :
    bump n x = 0 := by
  have hw : width n ≤ |x - centre n| := by
    by_contra! h
    obtain ⟨hl, hr⟩ := abs_lt.mp h
    exact hx ⟨by linarith, by linarith⟩
  have hd : 1 ≤ |x - centre n| / width n :=
    (le_div_iff₀ (width_pos n)).2 (by simpa using hw)
  rw [bump, max_eq_left (by linarith : 1 - |x - centre n| / width n ≤ 0), mul_zero]

private lemma continuous_bump (n : ℕ) : Continuous (bump n) := by
  unfold bump
  fun_prop

private lemma tendsto_centre : Tendsto centre atTop (𝓝 0) := by
  apply Real.tendsto_exp_atBot.comp
  refine tendsto_atBot.2 fun b => ?_
  obtain ⟨N, hN⟩ := exists_nat_gt (-b)
  filter_upwards [eventually_ge_atTop N] with n hn
  have hcast : (N : ℝ) ≤ n := by exact_mod_cast hn
  linarith

private lemma tail_vanish {ε : ℝ} (hε : 0 < ε) :
    ∃ N : ℕ, ∀ n ≥ N, ∀ x : ℝ, ε ≤ |x| → bump n x = 0 := by
  have he := tendsto_centre.eventually
    (Iio_mem_nhds (show (0 : ℝ) < ε / 2 by positivity))
  obtain ⟨N, hN⟩ := eventually_atTop.1 he
  refine ⟨N, fun n hn x hx => bump_eq_zero n ?_⟩
  intro hs
  obtain ⟨hl, hr⟩ := outer_bounds n hs
  rw [abs_of_pos hl] at hx
  have hc : centre n < ε / 2 := hN n hn
  linarith

private lemma summable_bump (x : ℝ) : Summable (fun n : ℕ => bump n x) := by
  by_cases hx : x = 0
  · refine summable_of_ne_finset_zero (s := ∅) fun n _ => bump_eq_zero n ?_
    intro hs
    exact (ne_of_gt (outer_bounds n hs).1) hx
  · obtain ⟨N, hN⟩ := tail_vanish (abs_pos.mpr hx)
    refine summable_of_ne_finset_zero (s := Finset.range N) fun n hn => ?_
    exact hN n (by simpa using hn) x le_rfl

private lemma tents_nonneg (x : ℝ) : 0 ≤ tents x :=
  tsum_nonneg fun n => bump_nonneg n x

private lemma bump_le_tents (n : ℕ) (x : ℝ) : bump n x ≤ tents x :=
  (summable_bump x).le_tsum n fun i _ => bump_nonneg i x

private lemma continuousAt_tents {x : ℝ} (hx : x ≠ 0) : ContinuousAt tents x := by
  have hx' : 0 < |x| := abs_pos.mpr hx
  obtain ⟨N, hN⟩ := tail_vanish (show 0 < |x| / 2 by positivity)
  have hc : Continuous (fun y : ℝ => ∑ n ∈ Finset.range N, bump n y) :=
    continuous_finset_sum _ fun n _ => continuous_bump n
  apply hc.continuousAt.congr_of_eventuallyEq
  have he : ∀ᶠ y in 𝓝 x, |x| / 2 < |y| :=
    continuous_abs.continuousAt.eventually (Ioi_mem_nhds (by linarith))
  filter_upwards [he] with y hy
  exact tsum_eq_sum fun n hn => hN n (by simpa using hn) y hy.le

private lemma core_lower (n : ℕ) {x : ℝ} (hx : x ∈ core n) :
    Real.exp ((n : ℝ)^2 - 2 * (n : ℝ) - 5) ≤ exampleFun x := by
  have hwidth := width_pos n
  have hc := centre_pos n
  have hwh := width_le_half n
  have hxunit := core_subset_unit n hx
  obtain ⟨hl, hr⟩ := hx
  have habs : |x - centre n| ≤ width n / 2 :=
    abs_le.mpr ⟨by linarith, by linarith⟩
  have hdiv : |x - centre n| / width n ≤ 1 / 2 :=
    (div_le_iff₀ hwidth).2 (by linarith)
  have hbump : Real.exp ((n : ℝ)^2 - 1) ≤ bump n x := by
    rw [Real.exp_sub, div_eq_mul_inv, ← Real.exp_neg]
    apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
    exact exp_neg_one_le_half.trans ((by linarith : (1 : ℝ) / 2 ≤
      1 - |x - centre n| / width n).trans (le_max_right _ _))
  have hcentre : Real.exp (-(n : ℝ) - 2) ≤ centre n / 2 := by
    rw [show -(n : ℝ) - 2 = (-(n : ℝ) - 1) + (-1) by ring, Real.exp_add,
      div_eq_mul_one_div]
    exact mul_le_mul_of_nonneg_left exp_neg_one_le_half hc.le
  have hxlower : Real.exp (-(n : ℝ) - 2) ≤ x := hcentre.trans (by linarith)
  have hxpow : Real.exp (-(n : ℝ) - 2) ^ 2 ≤ x ^ 2 := by
    gcongr
  have hxpow' : x ^ 2 ≤ 1 := by
    nlinarith [mul_nonneg hxunit.1 (sub_nonneg.mpr hxunit.2)]
  rw [exampleFun, min_eq_left hxpow']
  calc
    _ = Real.exp (-(n : ℝ) - 2) ^ 2 * Real.exp ((n : ℝ)^2 - 1) := by
      rw [show (n : ℝ)^2 - 2 * (n : ℝ) - 5 =
        (-(n : ℝ) - 2) + (-(n : ℝ) - 2) + ((n : ℝ)^2 - 1) by ring]
      simp only [Real.exp_add, pow_two]
    _ ≤ x ^ 2 * tents x :=
      mul_le_mul hxpow (hbump.trans (bump_le_tents n x)) (Real.exp_pos _).le (sq_nonneg _)

private lemma unbounded_core_mass (p : ℝ) (hp : 1 < p) (M : ℝ) :
    ∃ n : ℕ, M < width n * Real.exp ((n : ℝ)^2 - 2 * (n : ℝ) - 5) ^ p := by
  let B : ℝ := max M 0
  have hB : 0 ≤ B := le_max_right _ _
  have hp' : 0 < p - 1 := by linarith
  obtain ⟨n, hn⟩ := exists_nat_gt (max 1 ((B + 7*p + 4) / (p - 1)))
  have hn1 : 1 ≤ (n : ℝ) := (le_max_left _ _).trans hn.le
  have hn2 : B + 7*p + 4 < (n : ℝ) * (p - 1) :=
    (div_lt_iff₀ hp').1 ((le_max_right _ _).trans_lt hn)
  have hpos : 0 ≤ (n : ℝ) * (p - 1) - (2*p + 1) := by linarith
  have hmul : (n : ℝ) * (p - 1) - (2*p + 1) ≤
      (n : ℝ) * ((n : ℝ) * (p - 1) - (2*p + 1)) := by
    simpa using mul_le_mul_of_nonneg_right hn1 hpos
  have hquad : B <
      -(n : ℝ)^2 - (n : ℝ) - 3 + ((n : ℝ)^2 - 2 * (n : ℝ) - 5) * p := by
    nlinarith
  refine ⟨n, ?_⟩
  rw [width, Real.rpow_def_of_pos (Real.exp_pos _), Real.log_exp, ← Real.exp_add]
  exact (le_max_left M 0).trans_lt (hquad.trans_le (by
    linarith [Real.add_one_le_exp
      (-(n : ℝ)^2 - (n : ℝ) - 3 + ((n : ℝ)^2 - 2 * (n : ℝ) - 5) * p)]))

private lemma measurable_tents : Measurable tents :=
  Measurable.tsum fun n => (continuous_bump n).measurable

private lemma bump_mass (n : ℕ) :
    (∫⁻ x, ENNReal.ofReal (bump n x)) ≤ ENNReal.ofReal (2 * Real.exp (-(n : ℝ) - 3)) := by
  calc
    _ ≤ ∫⁻ x, (outer n).indicator (fun _ => ENNReal.ofReal (height n)) x := by
      apply lintegral_mono
      intro x
      by_cases hx : x ∈ outer n
      · rw [indicator_of_mem hx]
        exact ENNReal.ofReal_le_ofReal (bump_le_height n x)
      · rw [indicator_of_notMem hx]
        change ENNReal.ofReal (bump n x) ≤ 0
        rw [bump_eq_zero n hx, ENNReal.ofReal_zero]
    _ = _ := by
      rw [lintegral_indicator (show MeasurableSet (outer n) from measurableSet_Icc),
        lintegral_const, Measure.restrict_apply_univ, outer, Real.volume_Icc,
        show centre n + width n - (centre n - width n) = 2 * width n by ring,
        ← ENNReal.ofReal_mul (show 0 ≤ height n from (Real.exp_pos _).le)]
      rw [show height n * (2 * width n) = 2 * Real.exp (-(n : ℝ) - 3) by
        rw [show height n * (2 * width n) = 2 * (height n * width n) by ring,
          height, width, ← Real.exp_add]
        congr 2
        ring]

private lemma integrable_tents : Integrable tents volume := by
  have hs : Summable (fun n : ℕ => 2 * Real.exp (-(n : ℝ) - 3)) := by
    have hg : Summable (fun n : ℕ => Real.exp (-1) ^ n) :=
      summable_geometric_of_lt_one (Real.exp_pos _).le
        (exp_neg_one_le_half.trans_lt (by norm_num))
    refine (hg.mul_left (2 * Real.exp (-3))).congr fun n => ?_
    change 2 * Real.exp (-3) * Real.exp (-1) ^ n = 2 * Real.exp (-(n : ℝ) - 3)
    rw [← Real.exp_nat_mul, show (n : ℝ) * (-1) = -(n : ℝ) by ring,
      show -(n : ℝ) - 3 = (-3) + -(n : ℝ) by ring, Real.exp_add]
    ring
  refine ⟨measurable_tents.aestronglyMeasurable,
    (hasFiniteIntegral_iff_ofReal (Eventually.of_forall tents_nonneg)).2 ?_⟩
  calc
    _ = ∫⁻ x, ∑' n, ENNReal.ofReal (bump n x) := lintegral_congr fun x =>
      ENNReal.ofReal_tsum_of_nonneg (fun n => bump_nonneg n x) (summable_bump x)
    _ = ∑' n, ∫⁻ x, ENNReal.ofReal (bump n x) :=
      lintegral_tsum fun n => (continuous_bump n).measurable.ennreal_ofReal.aemeasurable
    _ ≤ ∑' n : ℕ, ENNReal.ofReal (2 * Real.exp (-(n : ℝ) - 3)) :=
      ENNReal.tsum_le_tsum bump_mass
    _ = _ := (ENNReal.ofReal_tsum_of_nonneg (fun n => by positivity) hs).symm
    _ < ∞ := ENNReal.ofReal_lt_top

private lemma exampleFun_nonneg (x : ℝ) : 0 ≤ exampleFun x :=
  mul_nonneg (le_min (sq_nonneg x) zero_le_one) (tents_nonneg x)

private lemma integrable_exampleFun : Integrable exampleFun volume := by
  refine integrable_tents.mono_nonneg ?_ (Eventually.of_forall exampleFun_nonneg)
    (Eventually.of_forall fun x => ?_)
  · exact (((continuous_id.pow 2).min continuous_const).measurable.mul
      measurable_tents).aestronglyMeasurable
  · exact mul_le_of_le_one_left (tents_nonneg x) (min_le_right _ _)

private lemma integrableOn_const_Ioo (a b c : ℝ) :
    IntegrableOn (fun _ : ℝ => c) (Ioo a b) volume := by
  have hc : IntegrableOn (fun _ : ℝ => c) (Icc a b) volume :=
    continuous_const.continuousOn.integrableOn_compact isCompact_Icc
  exact hc.mono_set Ioo_subset_Icc_self

private lemma normalized_const {x r : ℝ} (hr : 0 < r) (c : ℝ) :
    (2 * r)⁻¹ * (∫ _ in Ioo (x - r) (x + r), c) = c := by
  rw [integral_const, Measure.real_def, Measure.restrict_apply_univ, Real.volume_Ioo,
    show x + r - (x - r) = 2 * r by ring,
    ENNReal.toReal_ofReal (show 0 ≤ 2 * r by positivity), smul_eq_mul, ← mul_assoc]
  rw [inv_mul_cancel₀ (by positivity : 2 * r ≠ 0), one_mul]

private lemma lebesguePoint_of_continuousAt {f : ℝ → ℝ} (hf : Integrable f volume)
    {x : ℝ} (hc : ContinuousAt f x) : S_mo_188257.IsLebesguePoint f x := by
  unfold S_mo_188257.IsLebesguePoint
  refine Metric.tendsto_nhds.2 fun ε hε => ?_
  obtain ⟨δ, hδ, hclose⟩ := Metric.continuousAt_iff.1 hc (ε / 2) (by positivity)
  have hsmall : ∀ᶠ r : ℝ in 𝓝[>] 0, r < δ :=
    nhdsWithin_le_nhds (Iio_mem_nhds hδ)
  have hpos : ∀ᶠ r : ℝ in 𝓝[>] 0, 0 < r := self_mem_nhdsWithin
  filter_upwards [hsmall, hpos] with r hr hrpos
  have hi : IntegrableOn (fun t => |f t - f x|) (Ioo (x - r) (x + r)) volume :=
    (hf.integrableOn.sub (integrableOn_const_Ioo (x - r) (x + r) (f x))).abs
  have hbound : (∫ t in Ioo (x - r) (x + r), |f t - f x|) ≤
      ∫ _ in Ioo (x - r) (x + r), ε / 2 := by
    refine setIntegral_mono_on hi (integrableOn_const_Ioo _ _ _) measurableSet_Ioo
      fun t ht => ?_
    have hd : dist t x < δ := by
      rw [Real.dist_eq, abs_lt]
      exact ⟨by linarith [ht.1], by linarith [ht.2]⟩
    simpa only [Real.dist_eq] using (hclose hd).le
  have hnonneg : 0 ≤ (2 * r)⁻¹ * (∫ t in Ioo (x - r) (x + r), |f t - f x|) :=
    mul_nonneg (by positivity) (integral_nonneg fun _ => abs_nonneg _)
  rw [Real.dist_eq, sub_zero, abs_of_nonneg hnonneg]
  calc
    _ ≤ (2 * r)⁻¹ * (∫ _ in Ioo (x - r) (x + r), ε / 2) :=
      mul_le_mul_of_nonneg_left hbound (by positivity)
    _ = ε / 2 := normalized_const hrpos _
    _ < ε := by linarith

private lemma lebesguePoint_zero : S_mo_188257.IsLebesguePoint exampleFun 0 := by
  have hf0 : exampleFun 0 = 0 := by simp [exampleFun]
  unfold S_mo_188257.IsLebesguePoint
  simp only [hf0, zero_sub, zero_add, sub_zero,
    fun t => abs_of_nonneg (exampleFun_nonneg t)]
  have hlim : Tendsto (fun r : ℝ => r / 2 * ∫ t, tents t) (𝓝[>] 0) (𝓝 0) := by
    have hc : Continuous (fun r : ℝ => r / 2 * ∫ t, tents t) := by fun_prop
    have hc0 : ContinuousAt (fun r : ℝ => r / 2 * ∫ t, tents t) 0 := hc.continuousAt
    simpa using hc0.tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
  have hpos : ∀ᶠ r : ℝ in 𝓝[>] 0, 0 < r := self_mem_nhdsWithin
  refine squeeze_zero' ?_ ?_ hlim
  · filter_upwards [hpos] with r hr
    exact mul_nonneg (by positivity) (integral_nonneg exampleFun_nonneg)
  · filter_upwards [hpos] with r hr
    have hscaled : IntegrableOn (fun t => r ^ 2 * tents t) (Ioo (-r) r) volume :=
      (integrable_tents.const_mul (r ^ 2)).integrableOn
    have hb : (∫ t in Ioo (-r) r, exampleFun t) ≤
        ∫ t in Ioo (-r) r, r ^ 2 * tents t := by
      refine setIntegral_mono_on integrable_exampleFun.integrableOn hscaled measurableSet_Ioo
        fun t ht => ?_
      have ht' : |t| < r := abs_lt.mpr ht
      have hsq : t ^ 2 ≤ r ^ 2 := by
        rw [← sq_abs t]
        gcongr
      exact mul_le_mul_of_nonneg_right ((min_le_left _ _).trans hsq) (tents_nonneg t)
    have hrestrict : (∫ t in Ioo (-r) r, tents t) ≤ ∫ t, tents t :=
      setIntegral_le_integral integrable_tents (Eventually.of_forall tents_nonneg)
    calc
      _ ≤ (2 * r)⁻¹ * (∫ t in Ioo (-r) r, r ^ 2 * tents t) :=
        mul_le_mul_of_nonneg_left hb (by positivity)
      _ ≤ (2 * r)⁻¹ * (r ^ 2 * ∫ t, tents t) := by
        rw [integral_const_mul]
        exact mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left hrestrict (sq_nonneg r)) (by positivity)
      _ = _ := by
        field_simp
        <;> ring

private lemma exampleFun_lebesguePoint (x : ℝ) :
    S_mo_188257.IsLebesguePoint exampleFun x := by
  by_cases hx : x = 0
  · simpa only [hx] using lebesguePoint_zero
  · apply lebesguePoint_of_continuousAt integrable_exampleFun
    exact (((continuous_id.pow 2).min continuous_const).continuousAt).mul
      (continuousAt_tents hx)

private lemma exampleFun_not_integrable_power (p : ℝ) (hp : 1 < p) :
    ¬ IntegrableOn (fun x => |exampleFun x| ^ p) (Icc 0 1) volume := by
  intro hint
  let M : ℝ := ∫ x in Icc (0 : ℝ) 1, |exampleFun x| ^ p
  obtain ⟨n, hn⟩ := unbounded_core_mass p hp M
  let c : ℝ := Real.exp ((n : ℝ)^2 - 2 * (n : ℝ) - 5) ^ p
  have hc : IntegrableOn (fun _ : ℝ => c) (core n) volume :=
    continuous_const.continuousOn.integrableOn_compact isCompact_Icc
  have hs : MeasurableSet (core n) := measurableSet_Icc
  have hmono : (∫ _ in core n, c) ≤ ∫ x in core n, |exampleFun x| ^ p := by
    refine setIntegral_mono_on hc (hint.mono_set (core_subset_unit n)) hs fun x hx => ?_
    rw [abs_of_nonneg (exampleFun_nonneg x)]
    exact Real.rpow_le_rpow (Real.exp_pos _).le (core_lower n hx) (by linarith)
  have hM : (∫ x in core n, |exampleFun x| ^ p) ≤ M :=
    setIntegral_mono_set hint (Eventually.of_forall fun x => Real.rpow_nonneg (abs_nonneg _) _)
      (core_subset_unit n).eventuallyLE
  have hcIntegral : (∫ _ in core n, c) = width n * c := by
    rw [integral_const, Measure.real_def, Measure.restrict_apply_univ, core, Real.volume_Icc,
      show centre n + width n / 2 - (centre n - width n / 2) = width n by ring,
      ENNReal.toReal_ofReal (width_pos n).le, smul_eq_mul]
  rw [hcIntegral] at hmono
  exact (not_lt_of_ge (hmono.trans hM)) hn

end

end OMA

theorem OMA.solution : type_of% @OMA.S_mo_188257.main := by
  refine ⟨OMA.exampleFun, OMA.integrable_exampleFun, OMA.exampleFun_lebesguePoint,
    ?_, OMA.exampleFun_not_integrable_power⟩
  intro h
  apply OMA.exampleFun_not_integrable_power 2 (by norm_num)
  exact (h.abs.rpow_const fun _ => Or.inr (by norm_num)).continuousOn.integrableOn_compact
    isCompact_Icc
