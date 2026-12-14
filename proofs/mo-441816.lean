import OMAStatements.S_mo_441816
open MeasureTheory Complex Metric
open scoped ComplexConjugate
noncomputable section
namespace OMA.S_mo_441816

def phase (z : ℂ) : ℝ := z.re / 8 + ‖z‖ ^ 2 / 128
def wave (φ : ℝ → ℝ) (z : ℂ) : ℂ :=
  Complex.exp ((phase z : ℂ) * I) * (φ ‖z‖ : ℂ) ^ 2

lemma positiveWave (φ : ℝ → ℝ) (hc : Continuous φ)
    (hs : ∀ r, φ r ≠ 0 → r ∈ Set.Icc (1 / 2 : ℝ) 2)
    (hn : ∃ r, φ r ≠ 0) : 0 < ‖∫ z : ℂ, wave φ z‖ := by
  have cw : Continuous (wave φ) := by unfold wave phase; fun_prop
  have hw : ∀ z : ℂ, 2 < ‖z‖ → wave φ z = 0 := by
    intro z hz
    have h : φ ‖z‖ = 0 := by by_contra h; exact hz.not_ge (hs _ h).2
    simp [wave, h]
  have compact : HasCompactSupport (wave φ) := by
    apply HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : ℂ) 2)
    intro z hz
    rw [mem_closedBall, dist_zero_right]
    exact le_of_not_gt (fun h => hz (hw z h))
  have hp : ∀ z : ℂ, φ ‖z‖ ≠ 0 → 0 < (wave φ z).re := by
    intro z hz
    have h := (hs _ hz).2
    obtain ⟨l,u⟩ := abs_le.mp (abs_re_le_norm z)
    have hsq : ‖z‖ ^ 2 ≤ 4 := by nlinarith [norm_nonneg z]
    have ha : |phase z| ≤ 1 := by
      unfold phase
      rw [abs_le]
      constructor <;> nlinarith [sq_nonneg ‖z‖]
    have hb := sq_le_sq.mpr (show |phase z| ≤ |(1:ℝ)| by simpa using ha)
    have ht : 0 < Real.cos (phase z) := by
      linarith [Real.one_sub_sq_div_two_le_cos (x := phase z)]
    unfold wave
    rw [← ofReal_pow, mul_re, exp_ofReal_mul_I_re, ofReal_re, ofReal_im, mul_zero, sub_zero]
    exact mul_pos ht (sq_pos_of_ne_zero hz)
  have nn : 0 ≤ fun z => (wave φ z).re := by
    intro z
    change 0 ≤ (wave φ z).re
    by_cases h : φ ‖z‖ = 0
    · simp [wave, h]
    exact (hp z h).le
  obtain ⟨r, hr⟩ := hn
  have hr0 : 0 ≤ r := by linarith [(hs _ hr).1]
  have he : φ ‖(r : ℂ)‖ ≠ 0 := by simpa [Real.norm_eq_abs, abs_of_nonneg hr0] using hr
  have hi : 0 < ∫ z : ℂ, (wave φ z).re :=
    (Complex.continuous_re.comp cw).integral_pos_of_hasCompactSupport_nonneg_nonzero
      (compact.comp_left (show Complex.re 0 = 0 from rfl)) nn (hp _ he).ne'
  have eq : (∫ z : ℂ, (wave φ z).re) = (∫ z : ℂ, wave φ z).re :=
    integral_re (cw.integrable_of_hasCompactSupport compact)
  rw [eq] at hi
  exact lt_of_lt_of_le hi (le_trans (le_abs_self _) (abs_re_le_norm _))

lemma scaled (φ : ℝ → ℝ) (N : ℝ) (hN : 0 < N) :
    kernel φ N ((1 / (8 * N) : ℝ) : ℂ) ((1 / (8 * N)) ^ 2 / 2) =
      N ^ 2 • ∫ z : ℂ, wave φ z := by
  have e := Measure.integral_comp_inv_smul (volume : Measure ℂ) (wave φ) N
  rw [Complex.finrank_real_complex, abs_of_nonneg (sq_nonneg N)] at e
  rw [← e]
  unfold kernel
  apply integral_congr_ae
  filter_upwards with z
  have en : ‖N⁻¹ • z‖ = ‖z‖ / N := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hN), div_eq_inv_mul]
  have ep : phase (N⁻¹ • z) =
      (((1 / (8 * N) : ℝ) : ℂ) * conj z).re + (1 / (8 * N)) ^ 2 / 2 * ‖z‖ ^ 2 := by
    simp [phase, abs_of_pos hN, Complex.real_smul]
    ring
  rw [wave, ep, en]

end OMA.S_mo_441816
open OMA.S_mo_441816

lemma failureOfOriginal : originalFailure := by
  constructor
  · intro x hx
    rw [mem_ball, dist_zero_right] at hx
    unfold time
    constructor <;> nlinarith [sq_nonneg ‖x‖, norm_nonneg x]
  intro φ hc hs hn ψ hψ C hC k₀
  let A := ‖∫ z : ℂ, wave φ z‖
  have ha : 0 < A := positiveWave φ hc hs hn
  obtain ⟨m, hm⟩ := pow_unbounded_of_one_lt ((8 * C / A) ^ 2) (show (1:ℝ) < 2 by norm_num)
  let k := max m k₀
  let N : ℝ := 2 ^ k
  have hN : 1 ≤ N := one_le_pow₀ (by norm_num)
  have h0 : 0 < N := by linarith
  have hl : (8 * C / A) ^ 2 < N :=
    hm.trans_le (pow_le_pow_right₀ (by norm_num) (le_max_left m k₀))
  have hb : 8 * C < Real.sqrt N * A :=
    (div_lt_iff₀ ha).mp (Real.lt_sqrt_of_sq_lt hl)
  let r := 1 / (8 * N)
  have hr : 0 < r := by unfold r; positivity
  have hr1 : r < 1 := by
    unfold r
    rw [div_lt_iff₀ (by positivity : 0 < 8 * N)]
    linarith
  have er : ‖(r : ℂ)‖ = r := by simp [Real.norm_eq_abs, abs_of_pos hr]
  have et : time (r : ℂ) - time 0 = r ^ 2 / 2 := by simp [time]
  refine ⟨k, le_max_right _ _, (r : ℂ), ?_, 0, mem_ball_self (by norm_num), ?_, ?_, ?_⟩
  · rwa [mem_ball, dist_zero_right, er]
  · exact ofReal_ne_zero.mpr hr.ne'
  · exact sub_pos.mp (et.symm ▸ (by positivity : 0 < r ^ 2 / 2))
  rw [sub_zero, er, et]
  change C * Real.sqrt N / r < ‖kernel φ N (r : ℂ) (r ^ 2 / 2) - leading ψ N r (r ^ 2 / 2)‖
  have ef : r / (2 * (r ^ 2 / 2)) / N = 8 := by
    unfold r
    field_simp
  have el : leading ψ N r (r ^ 2 / 2) = 0 := by
    simp [leading, ef, hψ 8 (by norm_num)]
  rw [el, sub_zero, scaled φ N h0, norm_smul, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg N)]
  calc
    _ = 8 * C * (Real.sqrt N * N) := by unfold r; rw [one_div, div_inv_eq_mul]; ring
    _ < Real.sqrt N * A * (Real.sqrt N * N) :=
      mul_lt_mul_of_pos_right hb (by positivity)
    _ = N ^ 2 * A := by
      rw [show Real.sqrt N * A * (Real.sqrt N * N) = Real.sqrt N ^ 2 * N * A by ring,
        Real.sq_sqrt h0.le, sq]

namespace OMA.S_mo_441816
open Set
def osc (z : ℂ) (t : ℝ) (w : ℂ) : ℂ :=
  exp ((((z * conj w).re + t * ‖w‖ ^ 2 : ℝ) : ℂ) * I)

lemma unitOsc (z : ℂ) (t : ℝ) (w : ℂ) : ‖osc z t w‖ = 1 := by
  exact norm_exp_ofReal_mul_I _

lemma compactAmp {a : ℂ → ℂ} (hs : ∀ w, 2 < ‖w‖ → a w = 0) : HasCompactSupport a := by
  apply HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : ℂ) 2)
  intro w hw
  rw [mem_closedBall, dist_zero_right]
  exact le_of_not_gt fun h => hw (hs w h)

/-- The ray can meet the support only within three units of the distance
to the center. Integrate by parts there, using the radial Jacobian. -/
lemma ray {a : ℂ → ℂ} (ha : ContDiff ℝ 1 a) (hs : ∀ w, 2 < ‖w‖ → a w = 0)
    {B D : ℝ} (hb : ∀ w, ‖a w‖ ≤ B) (hd : ∀ w, ‖fderiv ℝ a w‖ ≤ D)
    (c u : ℂ) (hu : ‖u‖ = 1) (p t : ℝ) :
    ‖∫ r in Ioi (0 : ℝ), (2 * (t : ℂ) * I) * (r •
      (exp (((p + t*r^2 : ℝ) : ℂ) * I) * a (c + r • u)))‖ ≤ B+B+D*6 := by
  let l := max 0 (‖c‖ - 3)
  let b := ‖c‖ + 3
  have hl : 0 ≤ l := le_max_left ..
  have hlb : l ≤ b := max_le (by unfold b; positivity) (by unfold b; linarith)
  let f (r : ℝ) := c + r • u
  let v (r : ℝ) := exp (((p + t*r^2 : ℝ) : ℂ) * I)
  let v' (r : ℝ) := v r * ((2 * t * I) * r)
  let d (r : ℝ) := fderiv ℝ a (f r) u
  have hf : ∀ r, HasDerivAt f u r := by
    intro r
    simpa [f] using ((hasDerivAt_id' r).smul_const u).const_add c
  have hv : ∀ r, HasDerivAt v (v' r) r := by
    intro r
    convert! ((((((hasDerivAt_id' r).pow 2).const_mul t).const_add p).ofReal_comp).mul_const I).cexp using 1
    all_goals simp [v', v, Pi.pow_apply]; ring
  have hc : Continuous f := continuous_iff_continuousAt.mpr fun r => (hf r).continuousAt
  have dc : Continuous d := (ha.continuous_fderiv one_ne_zero |>.comp hc).clm_apply continuous_const
  have hvn (r) : ‖v r‖ = 1 := by exact norm_exp_ofReal_mul_I _
  have he : (∫ r in Ioi (0 : ℝ), (2 * (t : ℂ) * I) * (r •
      (exp (((p + t*r^2 : ℝ) : ℂ) * I) * a (c + r • u)))) =
      ∫ r in l..b, a (f r) * v' r := by
    rw [intervalIntegral.integral_of_le hlb, ← integral_indicator measurableSet_Ioi,
      ← integral_indicator measurableSet_Ioc]
    apply integral_congr_ae
    filter_upwards with r
    by_cases h : r ∈ Ioc l b
    · rw [indicator_of_mem h, indicator_of_mem (show r ∈ Ioi (0:ℝ) from hl.trans_lt h.1)]
      simp only [v', v, f, real_smul]; ring
    rw [indicator_of_notMem h]
    by_cases hr : 0 < r
    · rw [indicator_of_mem (show r ∈ Ioi (0:ℝ) from hr)]
      have n : ‖r • u‖ = r := by simp [hu, abs_of_pos hr]
      have hz : 2 < ‖c + r • u‖ := by
        simp only [mem_Ioc, l, b, max_lt_iff, hr, true_and, not_and] at h
        by_cases h' : ‖c‖ - 3 < r
        · have q := norm_sub_norm_le (r • u) (-c)
          rw [norm_neg, sub_neg_eq_add, add_comm] at q
          linarith [h h']
        · have q := norm_sub_norm_le c (-(r • u))
          rw [norm_neg, sub_neg_eq_add] at q
          linarith
      rw [hs _ hz]; simp
    exact indicator_of_notMem hr _
  rw [he, intervalIntegral.integral_mul_deriv_eq_deriv_mul
    (u := fun r => a (f r)) (u' := d) (v := v) (fun r _ => ((ha.differentiable one_ne_zero _).hasFDerivAt.comp_hasDerivAt r (hf r)))
    (fun r _ => hv r) (dc.intervalIntegrable ..) (by unfold v' v; apply Continuous.intervalIntegrable; fun_prop)]
  refine (norm_sub_le ..).trans (add_le_add ((norm_sub_le ..).trans ?_) ?_)
  · simp only [norm_mul, hvn, mul_one]; exact add_le_add (hb _) (hb _)
  rw [intervalIntegral.integral_of_le hlb]
  refine (norm_setIntegral_le_of_norm_le_const (measure_Ioc_lt_top) (C := D) ?_).trans ?_
  · intro r _
    rw [norm_mul, hvn, mul_one]
    exact ((fderiv ℝ a (f r)).le_opNorm u).trans (by rw [hu, mul_one]; exact hd _)
  rw [Real.volume_real_Ioc]
  exact mul_le_mul_of_nonneg_left (max_le (by unfold b; linarith [show ‖c‖-3 ≤ l from le_max_right ..]) (by norm_num))
    ((norm_nonneg _).trans (hd 0))

lemma shiftOsc (c u : ℂ) (hu : ‖u‖ = 1) (r t : ℝ) :
    osc (-(2 * (t : ℂ)) * c) t (c + r • u) =
      exp (((-t * ‖c‖^2 + t * r^2 : ℝ) : ℂ) * I) := by
  unfold osc
  congr 3
  have h : u.re * u.re + u.im * u.im = 1 := by
    rw [← normSq_apply, ← Complex.sq_norm, hu, one_pow]
  simp [Complex.sq_norm, normSq_apply, real_smul]
  linear_combination t*r^2*h


/-- Center polar coordinates at the stationary point. The ray estimate is
uniform in its location, even when it is far outside the support. -/
lemma dispersive {a : ℂ → ℂ} (ha : ContDiff ℝ 1 a) (hs : ∀ w, 2 < ‖w‖ → a w = 0) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ z (t : ℝ), ‖(2 * (t : ℂ) * I) * ∫ w, osc z t w * a w‖ ≤ C := by
  have h := compactAmp hs
  obtain ⟨B,hb⟩ := h.exists_bound_of_continuous ha.continuous
  obtain ⟨D,hd⟩ := (h.fderiv ℝ).exists_bound_of_continuous (ha.continuous_fderiv one_ne_zero)
  have b0 := (norm_nonneg _).trans (hb 0)
  have d0 := (norm_nonneg _).trans (hd 0)
  let C := (B+B+D*6)*volume.real (Ioo (-Real.pi) Real.pi)
  have hc : 0 ≤ C := by unfold C; positivity
  refine ⟨C,hc,fun z t => ?_⟩
  by_cases ht : t = 0
  · simpa [ht] using hc
  let c := z / (-(2*(t:ℂ)))
  have ez : z = -(2*(t:ℂ))*c := by unfold c; rw [mul_div_cancel₀ _ (by simp [ht])]
  rw [ez, ← integral_add_left_eq_self _ c, ← Complex.integral_comp_polarCoord_symm,
    _root_.polarCoord_target, Measure.volume_eq_prod, ← Measure.prod_restrict, ← integral_const_mul]
  let F (p : ℝ × ℝ) := (2*(t:ℂ)*I) * (p.1 •
    (osc (-(2*(t:ℂ))*c) t (c + Complex.polarCoord.symm p) * a (c + Complex.polarCoord.symm p)))
  by_cases hi : Integrable F ((volume.restrict (Ioi 0)).prod (volume.restrict (Ioo (-Real.pi) Real.pi)))
  · rw [integral_prod_symm _ hi]
    apply norm_setIntegral_le_of_norm_le_const (measure_Ioo_lt_top)
    intro θ _
    let u : ℂ := Real.cos θ + Real.sin θ * I
    have hu : ‖u‖ = 1 := by
      rw [show u = exp ((θ:ℂ)*I) by rw [exp_ofReal_mul_I], norm_exp_ofReal_mul_I]
    refine le_trans (le_of_eq (congrArg norm ?_)) (ray ha hs hb hd c u hu (-t*‖c‖^2) t)
    apply integral_congr_ae
    filter_upwards with r
    have ep : Complex.polarCoord.symm (r,θ) = r • u := by
      rw [Complex.polarCoord_symm_apply, real_smul]
    unfold F
    rw [ep, shiftOsc c u hu]
  rw [integral_undef hi, norm_zero]
  exact hc

def dotR (x y : ℂ) := (x * conj y).re

lemma dOsc (z : ℂ) (t : ℝ) (v w : ℂ) :
    HasLineDerivAt ℝ (osc z t)
      (osc z t w * (((dotR z v : ℂ) * I) + (2 * (t:ℂ) * I) * dotR w v)) w v := by
  let p := dotR z w + t * ‖w‖^2
  let q := dotR z v + 2*t*dotR w v
  have e : (fun r : ℝ => osc z t (w + r • v)) =
      fun r : ℝ => exp (((p + r*q + r^2*(t*‖v‖^2) : ℝ) : ℂ)*I) := by
    ext1 r
    unfold osc
    congr 3
    simp [p,q,dotR,Complex.sq_norm,normSq_apply,real_smul]
    ring
  change HasDerivAt (fun r : ℝ => osc z t (w + r • v)) _ 0
  rw [e]
  have h := hasDerivAt_id' (0:ℝ)
  convert! (((((h.mul_const q).const_add p).add ((h.pow 2).mul_const (t*‖v‖^2))).ofReal_comp).mul_const I).cexp using 1
  all_goals simp [Pi.pow_apply, osc, p, q, dotR]; ring


/-- Differentiating the phase in direction v produces the spatial frequency
and a first moment multiplied by 2t. The preceding estimate controls exactly
this weighted moment without division by t. -/
lemma direction {a : ℂ → ℂ} (ha : ContDiff ℝ 1 a) (hs : ∀ w, 2 < ‖w‖ → a w = 0) (v : ℂ) :
    ∃ C : ℝ, ∀ z (t : ℝ), |dotR z v| * ‖∫ w, osc z t w * a w‖ ≤ C := by
  let m (w : ℂ) := (dotR w v : ℂ) * a w
  have hm : ContDiff ℝ 1 m := by
    apply ContDiff.mul _ ha
    exact ofRealCLM.contDiff.comp (reCLM.contDiff.comp (contDiff_id.mul contDiff_const))
  have sm : ∀ w, 2 < ‖w‖ → m w = 0 := fun w h => by simp [m,hs w h]
  obtain ⟨C,_,hC⟩ := dispersive hm sm
  let d (w : ℂ) := fderiv ℝ a w v
  have dc : Continuous d := (ha.continuous_fderiv one_ne_zero).clm_apply continuous_const
  have ds : HasCompactSupport d :=
    ((compactAmp hs).fderiv ℝ).comp_left (g := fun L : ℂ →L[ℝ] ℂ => L v) rfl
  have di := dc.integrable_of_hasCompactSupport ds (μ := volume)
  refine ⟨(∫ w, ‖d w‖) + C, fun z t => ?_⟩
  let E := osc z t
  let A := (dotR z v : ℂ) * I
  let T := 2 * (t : ℂ) * I
  let g (w : ℂ) := E w * (A + T * dotR w v)
  have ce : Continuous E := by unfold E osc; fun_prop
  have cg : Continuous g := by unfold g dotR; fun_prop
  have aux {f b : ℂ → ℂ} (cf : Continuous f) (cb : Continuous b) (sb : HasCompactSupport b) :
      Integrable (fun w => f w * b w) := (cf.mul cb).integrable_of_hasCompactSupport
        (show HasCompactSupport (f * b) from sb.mul_left)
  have ia := aux ce ha.continuous (compactAmp hs)
  have im := aux ce hm.continuous (compactAmp sm)
  have id' := aux ce dc ds
  have ib : (∫ w, E w * d w) = - ∫ w, g w * a w :=
    integral_bilinear_hasLineDerivAt_right_eq_neg_left_of_integrable
      (B := ContinuousLinearMap.mul ℝ ℂ) (f := E) (f' := g) (g := a) (g' := d) (v := v)
      (aux cg ha.continuous (compactAmp hs)) id' ia (fun w _ => dOsc z t v w)
      (fun w _ => (ha.differentiable one_ne_zero w).hasFDerivAt.hasLineDerivAt v)
  have eq : A * (∫ w, E w * a w) + T * (∫ w, E w * m w) = -(∫ w, E w * d w) := by
    rw [ib, neg_neg, ← integral_const_mul, ← integral_const_mul,
      ← integral_add (ia.const_mul A) (im.const_mul T)]
    apply integral_congr_ae
    filter_upwards with w
    unfold g m
    ring
  have hn : ‖A‖ = |dotR z v| := by simp [A]
  rw [← hn, ← norm_mul, eq_sub_of_add_eq eq]
  refine (norm_sub_le ..).trans (add_le_add ?_ (hC z t))
  rw [norm_neg]
  apply norm_integral_le_of_norm_le di.norm
  filter_upwards with w
  rw [norm_mul, unitOsc, one_mul]


def amp (φ : ℝ → ℝ) (w : ℂ) : ℂ := (φ ‖w‖ : ℂ)^2

/-- Combine the two coordinate bounds and undo the frequency dilation. -/
lemma kernelBound (φ : ℝ → ℝ) (hc : ContDiff ℝ 1 φ)
    (hs : ∀ r, φ r ≠ 0 → r ∈ Set.Icc (1 / 2 : ℝ) 2) :
    ∃ C : ℝ, ∀ N : ℝ, 0 < N → ∀ z t, ‖z‖ * ‖kernel φ N z t‖ ≤ C*N := by
  have ha : ContDiff ℝ 1 (amp φ) := by
    rw [contDiff_iff_contDiffAt]
    intro w
    by_cases hw : w = 0
    · subst w
      apply (contDiffAt_const (c := (0:ℂ))).congr_of_eventuallyEq
      filter_upwards [ball_mem_nhds (0:ℂ) (show (0:ℝ) < 1/2 by norm_num)] with x hx
      rw [mem_ball, dist_zero_right] at hx
      have e : φ ‖x‖ = 0 := by by_contra h; exact hx.not_ge (hs _ h).1
      simp [amp,e]
    exact (ofRealCLM.contDiff.contDiffAt.comp w (hc.contDiffAt.comp w
      (contDiffAt_id.norm ℝ hw))).pow 2
  have ss : ∀ w, 2 < ‖w‖ → amp φ w = 0 := by
    intro w hw
    have e : φ ‖w‖ = 0 := by by_contra h; exact hw.not_ge (hs _ h).2
    simp [amp,e]
  obtain ⟨A,hA⟩ := direction ha ss 1
  obtain ⟨B,hB⟩ := direction ha ss I
  refine ⟨A+B, fun N hN z t => ?_⟩
  let Z := N • z
  let T := t*N^2
  let F (w : ℂ) := osc Z T w * amp φ w
  have e : kernel φ N z t = N^2 • ∫ w, F w := by
    have eq := Measure.integral_comp_inv_smul (volume : Measure ℂ) F N
    rw [Complex.finrank_real_complex, abs_of_nonneg (sq_nonneg N)] at eq
    rw [← eq]
    apply integral_congr_ae
    filter_upwards with w
    have en : ‖N⁻¹ • w‖ = ‖w‖ / N := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hN), div_eq_inv_mul]
    have ep : (Z * conj (N⁻¹ • w)).re + T * ‖N⁻¹ • w‖^2 = (z * conj w).re + t * ‖w‖^2 := by
      rw [en]
      simp [Z,T,real_smul]
      field_simp
    unfold F osc amp
    rw [ep,en]
  have h : ‖Z‖ * ‖∫ w, F w‖ ≤ A+B := by
    refine (mul_le_mul_of_nonneg_right (norm_le_abs_re_add_abs_im Z) (norm_nonneg _)).trans ?_
    rw [add_mul]
    simpa [dotR,F] using add_le_add (hA Z T) (hB Z T)
  rw [e,norm_smul,Real.norm_eq_abs,abs_of_nonneg (sq_nonneg N)]
  rw [show ‖Z‖ = N*‖z‖ by rw [norm_smul,Real.norm_eq_abs,abs_of_pos hN]] at h
  exact le_trans (le_of_eq (by ring)) (mul_le_mul_of_nonneg_right h hN.le)

/-- A nonzero profile value forces r ≤ 4N|t|. -/
lemma leadBound (ψ : ℝ → ℝ) (hc : Continuous ψ) (hs : ∀ r, 2 < |r| → ψ r = 0) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ N : ℝ, 0 < N → ∀ r : ℝ, 0 < r → ∀ t : ℝ, t ≠ 0 →
      ‖leading ψ N r t‖ ≤ B*N/r := by
  have sc : HasCompactSupport ψ := by
    apply HasCompactSupport.of_support_subset_isCompact (isCompact_Icc (a := (-2:ℝ)) (b := 2))
    intro r hr
    exact abs_le.mp (le_of_not_gt fun h => hr (hs _ h))
  obtain ⟨M,hM⟩ := sc.exists_bound_of_continuous hc
  have m0 := (norm_nonneg _).trans (hM 0)
  refine ⟨2*M, by positivity, fun N hn r hr t ht => ?_⟩
  let s := r / (2*t) / N
  by_cases h : 2 < |s|
  · have hz : ψ (r / (2*t) / N) = 0 := hs s h
    simp only [leading, hz, ofReal_zero, mul_zero, zero_mul, zero_div, norm_zero]
    positivity
  have ht' := abs_pos.mpr ht
  have hl : r ≤ 4*N*|t| := by
    have he := le_of_not_gt h
    rw [show s = r/(2*t)/N from rfl, abs_div, abs_div, abs_mul, abs_of_pos hr,
      abs_of_pos hn, abs_of_pos (by norm_num : (0:ℝ)<2), div_le_iff₀ hn,
      div_le_iff₀ (by positivity : 0 < 2*|t|)] at he
    linarith
  have hsq : Real.sqrt N * r ≤ 2*N*(Real.sqrt r*Real.sqrt |t|) := by
    apply le_of_sq_le_sq _ (by positivity)
    simp only [mul_pow, Real.sq_sqrt hn.le, Real.sq_sqrt hr.le, Real.sq_sqrt ht'.le]
    nlinarith [mul_le_mul_of_nonneg_left hl (show 0 ≤ N*r by positivity)]
  unfold leading
  rw [norm_div, norm_mul, norm_exp_ofReal_mul_I, mul_one, norm_mul, norm_mul,
    norm_real, norm_real, norm_real, norm_real, Real.norm_eq_abs,
    abs_of_nonneg (Real.sqrt_nonneg _)]
  simp only [Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _)]
  rw [div_le_div_iff₀ (by positivity) hr]
  calc
    _ = (Real.sqrt N * r) * ‖ψ s‖ := by rw [Real.norm_eq_abs]; unfold s; ring
    _ ≤ (2*N*(Real.sqrt r*Real.sqrt |t|)) * M := mul_le_mul hsq (hM s) (norm_nonneg _) (by positivity)
    _ = _ := by ring

end OMA.S_mo_441816

theorem OMA.solution : type_of% @OMA.S_mo_441816.main := by
  refine ⟨failureOfOriginal, ?_⟩
  intro φ hc hs ψ cp sp
  obtain ⟨A,ha⟩ := kernelBound φ hc hs
  obtain ⟨B,hb,h⟩ := leadBound ψ cp sp
  refine ⟨|A|+B+1, by positivity, fun N hn z hz t => ?_⟩
  have hr := norm_pos_iff.mpr hz
  have hk : ‖kernel φ N z t‖ ≤ A*N/‖z‖ := by
    rw [le_div_iff₀ hr, mul_comm]
    exact ha N hn z t
  have he : A+B ≤ |A|+B+1 := by linarith [le_abs_self A]
  constructor
  · exact hk.trans (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (by linarith) hn.le) hr.le)
  intro ht
  refine (norm_sub_le ..).trans ((add_le_add hk (h N hn _ hr t ht)).trans ?_)
  rw [← add_div, ← add_mul]
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right he hn.le) hr.le
