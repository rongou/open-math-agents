import OMAStatements.S_mo_99036

/-! A smooth polar curve spends a positive subinterval on a circle. Near angle zero this gains more in each functional than the entire barrier contributes. -/

open Set Filter Real MeasureTheory OMA.S_mo_99036
open scoped Topology
namespace PolarExample
private noncomputable abbrev a : ℝ := 1/100
private noncomputable abbrev b : ℝ := 2/100
private noncomputable abbrev c : ℝ := 13/1000
private noncomputable abbrev d : ℝ := 17/1000
private noncomputable abbrev l : ℝ := 2/100
private noncomputable def bump : ContDiffBump (15/1000 : ℝ) :=
  ⟨ 25/10000, 4/1000, by norm_num, by norm_num ⟩
private noncomputable def line (x : ℝ) := l / sin x
private noncomputable def curve (x : ℝ) := (1-bump x)*line x + bump x

private lemma sb {x : ℝ} (hx : x ∈ Icc a b) : 1/200 ≤ sin x ∧ sin x ≤ 2/100 := by
  obtain ⟨hx,hy⟩ := hx
  dsimp only [a,b] at hx hy
  have h := Real.mul_le_sin (x := x) (by linarith) (by linarith [Real.pi_gt_three])
  have hp : 1/2 ≤ 2 / π := (le_div_iff₀ Real.pi_pos).mpr (by linarith [Real.pi_lt_four])
  exact ⟨by nlinarith [mul_nonneg (sub_nonneg.mpr hp) (show 0 ≤ x by linarith)], (Real.sin_le (by linarith : 0 ≤ x)).trans hy⟩

private lemma lineB {x : ℝ} (hx : x ∈ Icc a b) : 1 ≤ line x ∧ line x ≤ 4 := by
  have ⟨hs,ht⟩ := sb hx
  unfold line l
  exact ⟨(le_div_iff₀ (by linarith)).mpr (by linarith), (div_le_iff₀ (by linarith)).mpr (by linarith)⟩

private lemma curveB {x : ℝ} (hx : x ∈ Icc a b) : 1 ≤ curve x ∧ curve x ≤ line x := by
  have ⟨hl,_⟩ := lineB hx
  have h₀ := bump.nonneg' x
  have h₁ : bump x ≤ 1 := bump.le_one
  unfold curve
  constructor <;> nlinarith [mul_nonneg (sub_nonneg.mpr h₁) (sub_nonneg.mpr hl), mul_nonneg h₀ (sub_nonneg.mpr hl)]

private lemma smoothLine : ContDiffOn ℝ (⊤ : ℕ∞) line (Ioo 0 π) :=
  contDiffOn_const.div Real.contDiff_sin.contDiffOn (fun _ hx => (Real.sin_pos_of_pos_of_lt_pi hx.1 hx.2).ne')

private lemma smoothCurve : ContDiffOn ℝ (⊤ : ℕ∞) curve (Ioo 0 π) :=
  ((contDiffOn_const.sub bump.contDiff.contDiffOn).mul smoothLine).add bump.contDiff.contDiffOn

private lemma inOpen : Icc a b ⊆ Ioo 0 π := by
  rintro x ⟨h,h'⟩
  dsimp only [a,b] at h h'
  constructor <;> linarith [Real.pi_gt_three]

private lemma admiss : Admissible a b l curve := by
  have h₁ : bump a = 0 := bump.zero_of_le_dist (by norm_num [bump,Real.dist_eq])
  have h₂ : bump b = 0 := bump.zero_of_le_dist (by norm_num [bump,Real.dist_eq])
  have linEq {x} (hx : x ∈ Icc a b) : line x * sin x = l := by
    unfold line
    exact div_mul_cancel₀ _ (by linarith [(sb hx).1])
  refine ⟨smoothCurve.mono inOpen, fun x hx => lt_of_lt_of_le zero_lt_one (curveB hx).1, ?_, ?_, ?_⟩
  · simpa only [curve,h₁,sub_zero,one_mul,add_zero] using linEq (left_mem_Icc.mpr (by norm_num : a ≤ b))
  · simpa only [curve,h₂,sub_zero,one_mul,add_zero] using linEq (right_mem_Icc.mpr (by norm_num : a ≤ b))
  · intro x hx
    exact (mul_le_mul_of_nonneg_right (curveB hx).2 (by linarith [(sb hx).1])).trans_eq (linEq hx)

private lemma flat {x : ℝ} (hx : x ∈ Icc c d) : curve x = 1 ∧ deriv curve x = 0 := by
  have h : x ∈ Metric.ball (15/1000 : ℝ) bump.rIn := by
    rw [Metric.mem_ball,Real.dist_eq, abs_lt]
    obtain ⟨h,k⟩ := hx
    constructor <;> norm_num [bump,c,d] at * <;> linarith
  have he : curve =ᶠ[𝓝 x] fun _ => (1 : ℝ) := by
    filter_upwards [bump.eventuallyEq_one_of_mem_ball h] with y hy
    simp [curve, show bump y = 1 from hy]
  exact ⟨he.eq_of_nhds, by simpa using he.deriv_eq⟩

private noncomputable def density (r : ℝ → ℝ) (x : ℝ) :=
  1 / (sin x ^ 2 * √(1 + (deriv r x / r x)^2))
private noncomputable def weighted (z : Bool) (r : ℝ → ℝ) (x : ℝ) :=
  (if z then r x else 1) * density r x

private lemma continuousWt (z : Bool) (r : ℝ → ℝ)
    (h : ContDiffOn ℝ (⊤ : ℕ∞) r (Ioo 0 π)) (hp : ∀ x ∈ Icc a b, 0 < r x) :
    ContinuousOn (weighted z r) (Icc a b) := by
  have hr := h.continuousOn.mono inOpen
  have hd := (h.continuousOn_deriv_of_isOpen isOpen_Ioo (by simp)).mono inOpen
  have hq := hd.div hr (fun x hx => (hp x hx).ne')
  have hs : ∀ x ∈ Icc a b, sin x ≠ 0 := fun x hx => (Real.sin_pos_of_pos_of_lt_pi (inOpen hx).1 (inOpen hx).2).ne'
  have hi : ContinuousOn (density r) (Icc a b) := continuousOn_const.div
    ((Real.continuous_sin.continuousOn.pow 2).mul ((continuousOn_const.add (hq.pow 2)).sqrt))
    (fun x hx => mul_ne_zero (pow_ne_zero _ (hs x hx)) (Real.sqrt_pos.mpr (by positivity)).ne')
  cases z
  · change ContinuousOn (fun x => (1:ℝ) * density r x) _; simpa only [one_mul] using hi
  · exact hr.mul hi

private lemma lineDensity {x : ℝ} (hx : x ∈ Icc a b) : density line x = 1 / sin x := by
  have hs : 0 < sin x := by linarith [(sb hx).1]
  have hD : deriv line x = -(l * cos x) / (sin x)^2 := by
    change deriv ((fun _ : ℝ => l) / sin) x = _; simpa using ((hasDerivAt_const x l).div (Real.hasDerivAt_sin x) hs.ne').deriv
  have hr : deriv line x / line x = -cos x / sin x := by
    rw [hD]; unfold line; field_simp [hs.ne', show l ≠ 0 by norm_num]
  have hsq : √(1 + (deriv line x / line x)^2) = 1 / sin x := by
    apply (Real.sqrt_eq_iff_eq_sq (by positivity) (by positivity)).mpr
    rw [hr]; field_simp; nlinarith [Real.sin_sq_add_cos_sq x]
  unfold density
  rw [hsq]; field_simp

private lemma integralBounds (z : Bool) :
    (∫ x in a..b, weighted z line x) < ∫ x in a..b, weighted z curve x := by
  have hl := continuousWt z line smoothLine (fun _ hx => lt_of_lt_of_le zero_lt_one (lineB hx).1)
  have hc := continuousWt z curve smoothCurve (fun _ hx => lt_of_lt_of_le zero_lt_one (curveB hx).1)
  have hab : a ≤ b := by norm_num
  have hcd : c ≤ d := by norm_num
  have hsub : Icc c d ⊆ Icc a b := Icc_subset_Icc (by norm_num) (by norm_num)
  have intL := hl.intervalIntegrable_of_Icc hab (μ := volume)
  have intC := hc.intervalIntegrable_of_Icc hab (μ := volume)
  have up : (∫ x in a..b, weighted z line x) ≤ ∫ _ in a..b, (800 : ℝ) := by
    apply intervalIntegral.integral_mono_on hab intL intervalIntegrable_const
    intro x hx
    have hs := (sb hx).1
    have hpos : 0 < sin x := by linarith
    have hs' : 1 / sin x ≤ 200 := (div_le_iff₀ hpos).mpr (by linarith)
    have h4 := (lineB hx).2
    cases z <;> simp only [weighted, Bool.false_eq_true, ↓reduceIte, one_mul, lineDensity hx]
    · linarith
    · nlinarith [mul_nonneg (sub_nonneg.mpr h4) (show 0 ≤ 1/sin x by positivity)]
  have low : (∫ _ in c..d, (2500 : ℝ)) ≤ ∫ x in c..d, weighted z curve x := by
    apply intervalIntegral.integral_mono_on hcd intervalIntegrable_const ((hc.mono hsub).intervalIntegrable_of_Icc hcd)
    intro x hx
    have ⟨he,hd⟩ := flat hx
    have ⟨hp,hs⟩ := sb (hsub hx)
    have hpos : 0 < sin x := by linarith
    have hval : 2500 ≤ 1 / sin x ^ 2 := (le_div_iff₀ (sq_pos_of_pos hpos)).mpr (by
      nlinarith [mul_nonneg (show 0 ≤ 2/100 - sin x by linarith) (show 0 ≤ 2/100 + sin x by linarith)])
    cases z <;> simpa [weighted, density, he, hd] using hval
  have mid : (∫ x in c..d, weighted z curve x) ≤ ∫ x in a..b, weighted z curve x := by
    apply intervalIntegral.integral_mono_interval (by norm_num) hcd (by norm_num) _ intC
    apply (ae_restrict_iff' measurableSet_Ioc).mpr
    filter_upwards with x hx
    have hp := (curveB (Ioc_subset_Icc_self hx)).1
    cases z <;> simp [weighted,density] <;> positivity
  have gap : (∫ _ in a..b, (800 : ℝ)) < ∫ _ in c..d, (2500 : ℝ) := by
    norm_num [intervalIntegral.integral_const, a,b,c,d]
  exact up.trans_lt (gap.trans_le (low.trans mid))

private lemma reprJ' (r : ℝ → ℝ) (hp : ∀ x ∈ Icc a b, 0 < r x) :
    J' a b r = ∫ x in a..b, weighted true r x := by
  apply intervalIntegral.integral_congr
  intro x hx
  rw [uIcc_of_le (by norm_num : a ≤ b)] at hx
  have hr := hp x hx
  have hs : 0 < sin x := by linarith [(sb hx).1]
  have hq : 0 < √(1 + (deriv r x / r x)^2) := Real.sqrt_pos.mpr (by positivity)
  have hsq : √(r x^2 + deriv r x^2) = r x * √(1+(deriv r x/r x)^2) := by
    apply (Real.sqrt_eq_iff_eq_sq (by positivity) (by positivity)).mpr
    rw [mul_pow,Real.sq_sqrt (by positivity)]; field_simp
  simp only [weighted,density,↓reduceIte,hsq]
  field_simp

end PolarExample
open PolarExample
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_99036.main) := by
  rintro (h|h)
  · have bad := h a b l (by norm_num) (by norm_num) (by linarith [Real.pi_gt_three] : (2/100:ℝ) < π) curve admiss
    change J a b curve ≤ J a b line at bad
    have good := integralBounds false
    exact (not_le_of_gt (by simpa only [weighted, Bool.false_eq_true, ↓reduceIte, one_mul, density, J] using good)) bad
  · have bad := h a b l (by norm_num) (by norm_num) (by linarith [Real.pi_gt_three] : (2/100:ℝ) < π) curve admiss
    change J' a b curve ≤ J' a b line at bad
    rw [reprJ' _ (fun _ hx => lt_of_lt_of_le zero_lt_one (curveB hx).1),
      reprJ' _ (fun _ hx => lt_of_lt_of_le zero_lt_one (lineB hx).1)] at bad
    exact (not_le_of_gt (integralBounds true)) bad
