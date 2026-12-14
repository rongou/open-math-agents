import OMAStatements.S_mo_279867

/- Crux. ∀ a : ℝ, 1/2 ≤ a → contest a = cumulative a 0.
The left side is the probability of V/(1-V) < U L B/(1-B) for independent
U ~ Beta(2a+1,3a+1), V ~ Beta(a+1/2,2a+1), L ~ Beta(a+1,a), B ~ Beta(1/2,a).
The right side is the probability of V/(1-V) A/(1-A) < Z for independent
V ~ Beta(a+1/2,2a+1), A ~ Beta(a,a+1), Z ~ Beta(1/2,5a+3/2).

The recurrence used to bridge the integral and the series is proved below.
Its key balanced integral is as follows.
For all real p,q,r,s ≥ 1,
  ∫_{0<u<1} ∫_{0<v<1-u}
    u^(p-1) v^(q-1) (1-u-v)^(r+s-1) /
    ((1-u)^(s+q) (1-v)^(r+p)) dv du = B(p,r) B(q,s).
Here B(x,y) = Γ(x) Γ(y) / Γ(x+y).
The substitution v=(1-u)z followed by t=u/(1-(1-u)z)
separates these two beta factors.
-/

open Real Set MeasureTheory Filter
open OMA.S_mo_279867
noncomputable section
namespace Slater

def wt (p r u : ℝ) : ℝ := u ^ (p - 1) * (1-u) ^ (r - 1)

def tilt (p r z u : ℝ) : ℝ := wt p r u / (1-(1-u)*z) ^ (p+r)

lemma wt_cont {p r : ℝ} (hp : 1 ≤ p) (hr : 1 ≤ r) :
    Continuous (wt p r) := by
  unfold wt
  exact (continuous_id.rpow_const (fun _ => Or.inr (sub_nonneg.mpr hp))).mul
    ((continuous_const.sub continuous_id).rpow_const (fun _ => Or.inr (sub_nonneg.mpr hr)))

lemma den_pos {u z : ℝ} (hz : z ∈ Ioo (0:ℝ) 1) (hu : 0 ≤ u) :
    0 < 1-(1-u)*z := by
  nlinarith [hz.1, hz.2, mul_nonneg hu hz.1.le]

lemma tilt_cont {p r z : ℝ} (hp : 1 ≤ p) (hr : 1 ≤ r) (hz : z ∈ Ioo (0:ℝ) 1) :
    ContinuousOn (tilt p r z) (Icc 0 1) := by
  have hc : Continuous (fun u : ℝ => 1-(1-u)*z) := by fun_prop
  exact (wt_cont hp hr).continuousOn.div
    (hc.continuousOn.rpow_const (fun u hu => Or.inl (den_pos hz hu.1).ne'))
    (fun u hu => (rpow_pos_of_pos (den_pos hz hu.1) _).ne')

open ProbabilityTheory

lemma wt_int {p r : ℝ} (hp : 0 < p) (hr : 0 < r) :
    (∫ u in Ioo (0:ℝ) 1, wt p r u) = beta p r := by
  apply Complex.ofReal_injective
  rw [← integral_complex_ofReal, beta, Complex.ofReal_div, Complex.ofReal_mul,
    ← Complex.Gamma_ofReal, ← Complex.Gamma_ofReal, ← Complex.Gamma_ofReal, Complex.ofReal_add,
    ← Complex.betaIntegral_eq_Gamma_mul_div (↑p) (↑r) hp hr, Complex.betaIntegral,
    intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo]
  apply setIntegral_congr_fun measurableSet_Ioo
  intro x hx
  simp only [wt, Complex.ofReal_mul, Complex.ofReal_cpow hx.1.le,
    Complex.ofReal_cpow (sub_nonneg.mpr hx.2.le), Complex.ofReal_sub, Complex.ofReal_one]

lemma tilt_point {u z : ℝ} (p r : ℝ) (hz : z ∈ Ioo (0:ℝ) 1) (hu : u ∈ Ioo (0:ℝ) 1) :
    wt p r (u / (1-(1-u)*z)) * ((1-z) / (1-(1-u)*z)^2) =
      (1-z)^r * tilt p r z u := by
  have hz' : 0 < 1-z := sub_pos.mpr hz.2
  have hu' : 0 < 1-u := sub_pos.mpr hu.2
  have hd := den_pos hz hu.1.le
  have he : 1-u/(1-(1-u)*z) = ((1-u)*(1-z))/(1-(1-u)*z) := by
    field_simp
    ring
  unfold tilt wt
  rw [he, div_rpow hu.1.le hd.le, div_rpow (mul_nonneg hu'.le hz'.le) hd.le,
    mul_rpow hu'.le hz'.le, rpow_sub hd, rpow_sub hd, rpow_one,
    rpow_sub hz', rpow_one, rpow_add hd]
  have h1 := rpow_pos_of_pos hd p
  have h2 := rpow_pos_of_pos hd r
  field_simp

lemma tilt_int {p r z : ℝ} (hp : 1 ≤ p) (hr : 1 ≤ r) (hz : z ∈ Ioo (0:ℝ) 1) :
    (1-z)^r * (∫ u in Ioo (0:ℝ) 1, tilt p r z u) = beta p r := by
  let f := fun u : ℝ => u / (1-(1-u)*z)
  let df := fun u : ℝ => (1-z) / (1-(1-u)*z)^2
  have hd : ∀ x ∈ uIcc (0:ℝ) 1, HasDerivAt f (df x) x := by
    rw [uIcc_of_le zero_le_one]
    intro x hx
    have h := den_pos hz hx.1
    have de : HasDerivAt (fun u : ℝ => 1-(1-u)*z) z x := by
      have h0 := (((hasDerivAt_id' x).const_sub 1).mul_const z).const_sub 1
      simpa only [neg_mul, one_mul, neg_neg] using h0
    have e := (hasDerivAt_id' x).div de h.ne'
    have eq : df x = (1*(1-(1-x)*z)-x*z) / (1-(1-x)*z)^2 := by unfold df; ring
    rw [eq]
    exact e
  have hc : ContinuousOn df (uIcc (0:ℝ) 1) := by
    rw [uIcc_of_le zero_le_one]
    exact continuousOn_const.div (by fun_prop) (fun x hx => pow_ne_zero _ (den_pos hz hx.1).ne')
  have he := intervalIntegral.integral_comp_mul_deriv hd hc (wt_cont hp hr)
  have hf : f 0 = 0 := by simp [f]
  have hg : f 1 = 1 := by simp [f]
  rw [hf, hg, intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo,
      intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo,
      wt_int (by linarith : 0 < p) (by linarith : 0 < r)] at he
  rw [← he, ← integral_const_mul]
  exact setIntegral_congr_fun measurableSet_Ioo (fun u hu => (tilt_point p r hz hu).symm)

def joint (p q r s z u : ℝ) : ℝ :=
  wt q (r+s) z * tilt p r z u

lemma joint_slice {p q r s z : ℝ} (hp : 1 ≤ p) (hr : 1 ≤ r) (hz : z ∈ Ioo (0:ℝ) 1) :
    (∫ u in Ioo (0:ℝ) 1, joint p q r s z u) = beta p r * wt q s z := by
  unfold joint
  rw [integral_const_mul, ← tilt_int hp hr hz]
  unfold wt
  rw [show r+s-1 = r+(s-1) by ring, rpow_add (sub_pos.mpr hz.2)]
  ring

lemma joint_nonneg {u z : ℝ} (p q r s : ℝ) (hz : z ∈ Ioo (0:ℝ) 1) (hu : u ∈ Ioo (0:ℝ) 1) :
    0 ≤ joint p q r s z u := by
  unfold joint tilt wt
  exact mul_nonneg (mul_nonneg (rpow_nonneg hz.1.le _) (rpow_nonneg (sub_nonneg.mpr hz.2.le) _))
    (div_nonneg (mul_nonneg (rpow_nonneg hu.1.le _) (rpow_nonneg (sub_nonneg.mpr hu.2.le) _))
      (rpow_nonneg (den_pos hz hu.1.le).le _))

lemma joint_int {p q r s : ℝ} (hp : 1 ≤ p) (hq : 1 ≤ q) (hr : 1 ≤ r) (hs : 1 ≤ s) :
    (∫ u in Ioo (0:ℝ) 1, ∫ z in Ioo (0:ℝ) 1, joint p q r s z u) =
    beta p r * beta q s := by
  let μ : Measure ℝ := volume.restrict (Ioo (0:ℝ) 1)
  have hμ : ∀ᵐ x ∂μ, x ∈ Ioo (0:ℝ) 1 := ae_restrict_mem measurableSet_Ioo
  have hi : Integrable (Function.uncurry (joint p q r s)) (μ.prod μ) := by
    have hm : Measurable (Function.uncurry (joint p q r s)) := by
      unfold Function.uncurry joint tilt wt
      fun_prop
    apply (integrable_prod_iff hm.aestronglyMeasurable).mpr
    constructor
    · filter_upwards [hμ] with z hz
      have ht : Integrable (tilt p r z) μ :=
        ((tilt_cont hp hr hz).integrableOn_Icc (μ := volume)).mono_set Ioo_subset_Icc_self
      exact ht.const_mul (wt q (r+s) z)
    · have hi : Integrable (wt q s) μ :=
        ((wt_cont hq hs).continuousOn.integrableOn_Icc (μ := volume)).mono_set Ioo_subset_Icc_self
      refine (hi.const_mul (beta p r)).congr ?_
      filter_upwards [hμ] with z hz
      rw [← joint_slice (s := s) (q := q) hp hr hz]
      apply integral_congr_ae
      filter_upwards [hμ] with u hu
      exact (Real.norm_of_nonneg (joint_nonneg p q r s hz hu)).symm
  rw [← integral_integral_swap hi, ← wt_int (by linarith : 0 < q) (by linarith : 0 < s),
    ← integral_const_mul]
  exact setIntegral_congr_fun measurableSet_Ioo (fun z hz => joint_slice hp hr hz)

def triangle (p q r s u v : ℝ) : ℝ :=
  u^(p-1) * v^(q-1) * (1-u-v)^(r+s-1) / ((1-u)^(s+q) * (1-v)^(p+r))

lemma tri_sub (p q r s : ℝ) {u z : ℝ} (hu : u ∈ Ioo (0:ℝ) 1) (hz : z ∈ Ioo (0:ℝ) 1) :
    (1-u) * triangle p q r s u ((1-u)*z) = joint p q r s z u := by
  have ht : 0 < 1-u := sub_pos.mpr hu.2
  have hk : 0 < 1-z := sub_pos.mpr hz.2
  have hd := den_pos hz hu.1.le
  have e : (1-u) * (1-u)^(q-1) * (1-u)^(r+s-1) = (1-u)^(s+q) * (1-u)^(r-1) := by
    rw [← rpow_add ht (s+q) (r-1), show (1-u) * (1-u)^(q-1) = (1-u)^q by
          rw [rpow_sub ht, rpow_one]; field_simp, ← rpow_add ht]
    congr 1
    ring
  unfold triangle joint tilt wt
  rw [show 1-u-(1-u)*z = (1-u)*(1-z) by ring, mul_rpow ht.le hz.1.le,
    mul_rpow ht.le hk.le]
  have h1 := rpow_pos_of_pos ht (s+q)
  have h2 := rpow_pos_of_pos hd (p+r)
  field_simp
  linear_combination u^(p-1) * z^(q-1) * e

lemma scale_int (f : ℝ → ℝ) {c : ℝ} (hc : 0 < c) :
    (∫ v in Ioo 0 c, f v) = ∫ z in Ioo (0:ℝ) 1, c * f (c*z) := by
  have h := intervalIntegral.integral_comp_mul_left (a := 0) (b := 1) f hc.ne'
  rw [mul_zero, mul_one, intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo,
      intervalIntegral.integral_of_le hc.le, integral_Ioc_eq_integral_Ioo, smul_eq_mul] at h
  rw [integral_const_mul, h, ← mul_assoc, mul_inv_cancel₀ hc.ne', one_mul]

theorem balanced {p q r s : ℝ} (hp : 1 ≤ p) (hq : 1 ≤ q) (hr : 1 ≤ r) (hs : 1 ≤ s) :
    (∫ u in Ioo (0:ℝ) 1, ∫ v in Ioo 0 (1-u), triangle p q r s u v) =
    beta p r * beta q s := by
  rw [← joint_int hp hq hr hs]
  apply setIntegral_congr_fun measurableSet_Ioo
  intro u hu
  dsimp only
  rw [scale_int _ (sub_pos.mpr hu.2)]
  exact setIntegral_congr_fun measurableSet_Ioo (fun z hz => tri_sub p q r s hu hz)

lemma wt_integrable {p r : ℝ} (hp : 0 < p) (hr : 0 < r) :
    IntegrableOn (wt p r) (Icc 0 1) := by
  rw [integrableOn_Icc_iff_integrableOn_Ioc, integrableOn_Ioc_iff_integrableOn_Ioo]
  by_contra h
  have he := wt_int hp hr
  rw [integral_undef h] at he
  exact (beta_pos hp hr).ne he

lemma wt_interval {p r x : ℝ} (hp : 0 < p) (hr : 0 < r) (hx : x ∈ Icc (0:ℝ) 1) :
    IntervalIntegrable (wt p r) volume x 1 :=
  (intervalIntegrable_iff_integrableOn_Icc_of_le hx.2).mpr
    ((wt_integrable hp hr).mono_set (Icc_subset_Icc hx.1 le_rfl))

def tail (a h x : ℝ) : ℝ := ∫ y in x..1, wt a h y

def edge (a h x : ℝ) : ℝ := x^a * (1-x)^h

lemma tail_cont {a h : ℝ} (ha : 0 < a) (hh : 0 < h) :
    ContinuousOn (tail a h) (Icc (0:ℝ) 1) := by
  have hi : IntegrableOn (wt a h) (uIcc 1 0) := by
    rw [uIcc_comm, uIcc_of_le zero_le_one]
    exact wt_integrable ha hh
  have ht := (intervalIntegral.continuousOn_primitive_interval hi).neg
  rw [uIcc_comm, uIcc_of_le zero_le_one] at ht
  exact ht.congr (fun x _ => intervalIntegral.integral_symm _ _)

lemma tail_deriv {a h x : ℝ} (ha : 0 < a) (hh : 0 < h) (hx : x ∈ Ioo (0:ℝ) 1) :
    HasDerivAt (tail a h) (-wt a h x) x := by
  apply intervalIntegral.integral_hasDerivAt_left (wt_interval ha hh (Ioo_subset_Icc_self hx))
  · have hm : Measurable (wt a h) := by unfold wt; fun_prop
    exact hm.stronglyMeasurable.stronglyMeasurableAtFilter
  · have hx1 := (sub_pos.mpr hx.2).ne'
    have hx0 := hx.1.ne'
    unfold wt
    fun_prop (disch := first | exact Or.inl hx0 | exact Or.inl hx1 | assumption)

lemma edge_cont {a h : ℝ} (ha : 0 < a) (hh : 0 < h) : Continuous (edge a h) := by
  unfold edge
  exact (continuous_id.rpow_const (fun _ => Or.inr ha.le)).mul
    ((continuous_const.sub continuous_id).rpow_const (fun _ => Or.inr hh.le))

lemma edge_deriv (a h : ℝ) {x : ℝ} (hx : x ∈ Ioo (0:ℝ) 1) :
    HasDerivAt (edge a h) ((a+h)*wt a (h+1) x - h*wt a h x) x := by
  have hx' := sub_pos.mpr hx.2
  have h1 := Real.hasDerivAt_rpow_const (p := a) (Or.inl hx.1.ne')
  have h2 := ((hasDerivAt_id' x).const_sub 1).rpow_const (p := h) (Or.inl hx'.ne')
  have he : (a+h)*wt a (h+1) x - h*wt a h x =
      a * x^(a-1) * (1-x)^h + x^a * (-1*h*(1-x)^(h-1)) := by
    unfold wt
    rw [add_sub_cancel_right, rpow_sub_one hx.1.ne', rpow_sub_one hx'.ne']
    have h0 := hx.1
    field_simp
    ring
  rw [he]
  exact h1.mul h2

lemma tail_step {a h x : ℝ} (ha : 0 < a) (hh : 0 < h) (hx : x ∈ Icc (0:ℝ) 1) :
    (a+h)*tail a (h+1) x - h*tail a h x = -edge a h x := by
  have h1 := (wt_interval ha (show 0 < h+1 by linarith) hx).const_mul (a+h)
  have h2 := (wt_interval ha hh hx).const_mul h
  have he := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hx.2
    (edge_cont ha hh).continuousOn
    (fun y hy => edge_deriv a h (show y ∈ Ioo (0:ℝ) 1 from ⟨hx.1.trans_lt hy.1, hy.2⟩))
    (h1.sub h2)
  rw [intervalIntegral.integral_sub h1 h2, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul, show edge a h 1 = 0 by
      simp [edge, Real.zero_rpow hh.ne'], zero_sub] at he
  exact he

def odds (u v : ℝ) : ℝ := u*v / ((1-u)*(1-v))

lemma odds_lt {u v : ℝ} (hu : u ∈ Ioo (0:ℝ) 1) (hv : v ∈ Ioo 0 (1-u)) :
    odds u v ∈ Ioo (0:ℝ) 1 := by
  have hu' := sub_pos.mpr hu.2
  have hv' : 0 < 1-v := by linarith [hu.1, hv.2]
  exact ⟨div_pos (mul_pos hu.1 hv.1) (mul_pos hu' hv'),
    (div_lt_one (mul_pos hu' hv')).mpr (by linarith [hv.2])⟩

lemma odds_maps {u : ℝ} (hu : u ∈ Ioo (0:ℝ) 1) :
    MapsTo (odds u) (Icc 0 (1-u)) (Icc 0 1) := by
  intro v hv
  have hu' := sub_pos.mpr hu.2
  have hv' : 0 < 1-v := by linarith [hu.1, hv.2]
  exact ⟨div_nonneg (mul_nonneg hu.1.le hv.1) (mul_pos hu' hv').le,
    (div_le_one (mul_pos hu' hv')).mpr (by linarith [hv.2])⟩

lemma odds_cont {u : ℝ} (hu : u ∈ Ioo (0:ℝ) 1) :
    ContinuousOn (odds u) (Icc 0 (1-u)) := by
  unfold odds
  refine ContinuousOn.div (by fun_prop) (by fun_prop) ?_
  intro v hv
  exact (mul_pos (sub_pos.mpr hu.2) (show 0 < 1-v by linarith [hu.1,hv.2])).ne'

lemma odds_deriv {u v : ℝ} (hu : u ∈ Ioo (0:ℝ) 1) (hv : v ∈ Ioo 0 (1-u)) :
    HasDerivAt (odds u) (odds u v / (v*(1-v))) v := by
  have hu' := sub_pos.mpr hu.2
  have hv' : 0 < 1-v := by linarith [hu.1, hv.2]
  have h0 := hv.1
  have hd := ((hasDerivAt_id' v).const_mul u).div
    (((hasDerivAt_id' v).const_sub 1).const_mul (1-u)) (mul_pos hu' hv').ne'
  have he : odds u v / (v*(1-v)) =
      (u*1*((1-u)*(1-v))-u*v*((1-u)*(-1)))/((1-u)*(1-v))^2 := by
    unfold odds
    field_simp
    ring
  rw [he]
  exact hd

def slice (a h e c u v : ℝ) : ℝ := wt e c v * tail a h (odds u v)

def boundary (a h e c u v : ℝ) : ℝ := wt e c v * edge a h (odds u v)

def flux (a h e c u v : ℝ) : ℝ := (a+h)*edge e c v * tail a (h+1) (odds u v)

lemma edge_div {x : ℝ} (a h : ℝ) (hx : x ∈ Ioo (0:ℝ) 1) :
    edge a h x / (x*(1-x)) = wt a h x := by
  unfold edge wt
  rw [rpow_sub_one hx.1.ne', rpow_sub_one (sub_pos.mpr hx.2).ne', div_mul_div_comm]

lemma wt_rmul {x : ℝ} (a h : ℝ) (hx : x ∈ Ioo (0:ℝ) 1) :
    wt a (h+1) x * x = edge a h x := by
  unfold edge wt
  rw [add_sub_cancel_right, rpow_sub_one hx.1.ne']
  have hx' := hx.1
  field_simp

lemma flux_deriv {a h e c u v : ℝ} (ha : 0 < a) (hh : 0 < h)
    (hu : u ∈ Ioo (0:ℝ) 1) (hv : v ∈ Ioo 0 (1-u)) :
    HasDerivAt (flux a h e c u)
      ((a+h)*(e+c)*slice a (h+1) e (c+1) u v - c*h*slice a h e c u v -
        (a+h-c)*boundary a h e c u v) v := by
  have hv' : v ∈ Ioo (0:ℝ) 1 := ⟨hv.1, by linarith [hu.1, hv.2]⟩
  have hx := odds_lt hu hv
  have h1 := (edge_deriv e c hv').const_mul (a+h)
  have h2 := (tail_deriv ha (show 0 < h+1 by linarith) hx).comp v (odds_deriv hu hv)
  have ht := tail_step ha hh (Ioo_subset_Icc_self hx)
  have hm : (a+h)*edge e c v * (-wt a (h+1) (odds u v) * (odds u v / (v*(1-v)))) =
      -(a+h) * wt e c v * edge a h (odds u v) := by
    rw [← edge_div e c hv', ← wt_rmul a h hx]
    ring
  have he : (a+h)*(e+c)*slice a (h+1) e (c+1) u v - c*h*slice a h e c u v -
        (a+h-c)*boundary a h e c u v =
      (a+h)*((e+c)*wt e (c+1) v - c*wt e c v)*tail a (h+1) (odds u v) +
      (a+h)*edge e c v * (-wt a (h+1) (odds u v) * (odds u v / (v*(1-v)))) := by
    rw [hm]
    unfold slice boundary
    linear_combination c * wt e c v * ht
  rw [he]
  exact h1.mul h2

lemma slice_aux {e c u : ℝ} {f : ℝ → ℝ} (he : 0 < e) (hc : 0 < c)
    (hu : u ∈ Ioo (0:ℝ) 1) (hf : ContinuousOn f (Icc 0 1)) :
    IntervalIntegrable (fun v => wt e c v * f (odds u v)) volume 0 (1-u) := by
  apply (intervalIntegrable_iff_integrableOn_Icc_of_le (sub_nonneg.mpr hu.2.le)).mpr
  have hi : IntegrableOn (wt e c) (Icc 0 (1-u)) :=
    (wt_integrable he hc).mono_set (Icc_subset_Icc le_rfl (sub_le_self _ hu.1.le))
  exact hi.mul_continuousOn (hf.comp (odds_cont hu) (odds_maps hu)) isCompact_Icc

lemma slice_shift {a h e c u : ℝ} (ha : 0 < a) (hh : 0 < h) (he : 0 < e)
    (hc : 0 < c) (hu : u ∈ Ioo (0:ℝ) 1) :
    (a+h)*(e+c)*(∫ v in Ioo 0 (1-u), slice a (h+1) e (c+1) u v) -
    c*h*(∫ v in Ioo 0 (1-u), slice a h e c u v) =
    (a+h-c)*(∫ v in Ioo 0 (1-u), boundary a h e c u v) := by
  have h0 : 0 ≤ 1-u := sub_nonneg.mpr hu.2.le
  have hh' : 0 < h+1 := by linarith
  have h1 : IntervalIntegrable (slice a (h+1) e (c+1) u) volume 0 (1-u) :=
    slice_aux he (by linarith) hu (tail_cont ha hh')
  have h2 : IntervalIntegrable (slice a h e c u) volume 0 (1-u) :=
    slice_aux he hc hu (tail_cont ha hh)
  have h3 : IntervalIntegrable (boundary a h e c u) volume 0 (1-u) :=
    slice_aux he hc hu (edge_cont ha hh).continuousOn
  have h4 : ContinuousOn (flux a h e c u) (Icc 0 (1-u)) :=
    (continuousOn_const.mul (edge_cont he hc).continuousOn).mul
      ((tail_cont ha hh').comp (odds_cont hu) (odds_maps hu))
  have h1' := h1.const_mul ((a+h)*(e+c))
  have h2' := h2.const_mul (c*h)
  have h3' := h3.const_mul (a+h-c)
  have h5 := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le h0 h4
    (fun v hv => flux_deriv ha hh hu hv) ((h1'.sub h2').sub h3')
  have hf : odds u (1-u) = 1 := by
    unfold odds
    rw [sub_sub_cancel, mul_comm u]
    exact div_self (mul_pos (sub_pos.mpr hu.2) hu.1).ne'
  have h6 : flux a h e c u (1-u) = 0 := by simp [flux, hf, tail]
  have h7 : flux a h e c u 0 = 0 := by simp [flux, edge, zero_rpow he.ne']
  rw [intervalIntegral.integral_sub (h1'.sub h2') h3', intervalIntegral.integral_sub h1' h2',
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul, h6, h7, sub_zero] at h5
  simp only [intervalIntegral.integral_of_le h0, integral_Ioc_eq_integral_Ioo] at h5
  exact sub_eq_zero.mp h5

lemma bd_point {u v : ℝ} (a h d b e c : ℝ) (heq : h = b+c+d+e-1)
    (hu : u ∈ Ioo (0:ℝ) 1) (hv : v ∈ Ioo 0 (1-u)) :
    wt d b u * boundary a h e c u v =
      triangle (a+d) (a+e) (b+e) (c+d) u v := by
  have h0 := hu.1
  have h1 := sub_pos.mpr hu.2
  have h2 := hv.1
  have h3 : 0 < 1-v := by linarith [hv.2]
  have h4 : 0 < 1-u-v := sub_pos.mpr hv.2
  have h5 : 1-odds u v = (1-u-v) / ((1-u)*(1-v)) := by
    unfold odds
    field_simp
    ring
  have hd := mul_pos h1 h3
  have lu : (1-u)^(c+d+(a+e)) = (1-u)^a * (1-u)^h / (1-u)^(b-1) := by
    rw [← rpow_add h1, ← rpow_sub h1]
    congr 1
    linarith
  have lv : (1-v)^(a+d+(b+e)) = (1-v)^a * (1-v)^h / (1-v)^(c-1) := by
    rw [← rpow_add h3, ← rpow_sub h3]
    congr 1
    linarith
  unfold boundary edge triangle wt
  rw [h5, lu, lv, show b+e+(c+d)-1 = h by linarith,
    show a+d-1 = a+(d-1) by ring, show a+e-1 = a+(e-1) by ring,
    rpow_add h0, rpow_add h2]
  unfold odds
  rw [div_rpow (mul_pos h0 h2).le hd.le, div_rpow h4.le hd.le,
    mul_rpow h0.le h2.le, mul_rpow h1.le h3.le, mul_rpow h1.le h3.le]
  field_simp

def mass (a h d b e c : ℝ) : ℝ :=
  ∫ u in Ioo (0:ℝ) 1, wt d b u * (∫ v in Ioo 0 (1-u), slice a h e c u v)

def cap (x : ℝ) := max 0 (min 1 x)

lemma cap_mem (x : ℝ) : cap x ∈ Icc (0:ℝ) 1 :=
  ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩

def kernel (a h d b e c u v : ℝ) :=
  wt d b u * wt e c v * tail a h (cap (odds u v))

def unitVol : Measure ℝ := volume.restrict (Ioo (0:ℝ) 1)

instance : IsFiniteMeasure unitVol := by unfold unitVol; infer_instance

lemma kernel_int {a h d b e c : ℝ} (ha : 0 < a) (hh : 0 < h)
    (hd : 0 < d) (hb : 0 < b) (he : 0 < e) (hc : 0 < c) :
    Integrable (Function.uncurry (kernel a h d b e c)) (unitVol.prod unitVol) := by
  have hd' : Integrable (wt d b) unitVol := (wt_integrable hd hb).mono_set Ioo_subset_Icc_self
  have he' : Integrable (wt e c) unitVol := (wt_integrable he hc).mono_set Ioo_subset_Icc_self
  have hcont : Continuous (tail a h ∘ cap) :=
    (tail_cont ha hh).comp_continuous (by unfold cap; fun_prop) cap_mem
  obtain ⟨M,hM⟩ := isCompact_Icc.exists_bound_of_continuousOn (tail_cont ha hh)
  have hm : Measurable (fun z : ℝ × ℝ => odds z.1 z.2) := by unfold odds; fun_prop
  exact (hd'.mul_prod he').mul_bdd (c := M) (hcont.measurable.comp hm).aestronglyMeasurable
    (Eventually.of_forall (fun z => hM _ (cap_mem (odds z.1 z.2))))

lemma kernel_inner (a h d b e c : ℝ) {u : ℝ} (hu : u ∈ Ioo (0:ℝ) 1) :
    (∫ v in Ioo (0:ℝ) 1, kernel a h d b e c u v) =
    wt d b u * (∫ v in Ioo 0 (1-u), slice a h e c u v) := by
  have hp : Ioo (0:ℝ) 1 ∩ Ioo 0 (1-u) = Ioo 0 (1-u) :=
    inter_eq_self_of_subset_right (Ioo_subset_Ioo le_rfl (sub_le_self _ hu.1.le))
  rw [← integral_const_mul, ← hp, ← setIntegral_indicator measurableSet_Ioo]
  apply setIntegral_congr_fun measurableSet_Ioo
  intro v hv
  by_cases hv' : v ∈ Ioo 0 (1-u)
  · have hx := odds_lt hu hv'
    rw [Set.indicator_of_mem hv']
    simp only [kernel, cap, min_eq_right hx.2.le, max_eq_right hx.1.le, slice, mul_assoc]
  · have hge : 1-u ≤ v := le_of_not_gt (fun hlt => hv' ⟨hv.1,hlt⟩)
    have hx : 1 ≤ odds u v := (one_le_div (mul_pos (sub_pos.mpr hu.2)
      (sub_pos.mpr hv.2))).mpr (by linarith)
    rw [Set.indicator_of_notMem hv']
    simp [kernel, cap, min_eq_left hx, tail]

lemma mass_int {a h d b e c : ℝ} (ha : 0 < a) (hh : 0 < h)
    (hd : 0 < d) (hb : 0 < b) (he : 0 < e) (hc : 0 < c) :
    Integrable (fun u => wt d b u * (∫ v in Ioo 0 (1-u), slice a h e c u v)) unitVol := by
  refine (kernel_int ha hh hd hb he hc).integral_prod_left.congr ?_
  have hm : ∀ᵐ x ∂unitVol, x ∈ Ioo (0:ℝ) 1 := ae_restrict_mem measurableSet_Ioo
  filter_upwards [hm] with u hu
  exact kernel_inner a h d b e c hu

lemma mass_eq (a h d b e c : ℝ) :
    mass a h d b e c = ∫ u, ∫ v, kernel a h d b e c u v ∂unitVol ∂unitVol :=
  setIntegral_congr_fun measurableSet_Ioo (fun _ hu => (kernel_inner a h d b e c hu).symm)

lemma mass_symm {a h d b e c : ℝ} (ha : 0 < a) (hh : 0 < h)
    (hd : 0 < d) (hb : 0 < b) (he : 0 < e) (hc : 0 < c) :
    mass a h d b e c = mass a h e c d b := by
  rw [mass_eq, mass_eq, integral_integral_swap (kernel_int ha hh hd hb he hc)]
  refine integral_congr_ae (Eventually.of_forall fun v => integral_congr_ae
    (Eventually.of_forall fun u => ?_))
  simp only [kernel, odds, mul_comm u v, mul_comm (1-u) (1-v), mul_comm (wt d b u)]

theorem mass_shift {a h d b e c : ℝ} (ha : 0 < a) (hh : 0 < h)
    (hd : 0 < d) (hb : 0 < b) (he : 0 < e) (hc : 0 < c)
    (heq : h = b+c+d+e-1)
    (hp : 1 ≤ a+d) (hq : 1 ≤ a+e) (hr : 1 ≤ b+e) (hs : 1 ≤ c+d) :
    (a+h)*(e+c)*mass a (h+1) d b e (c+1) - c*h*mass a h d b e c =
      (a+h-c)*(beta (a+d) (b+e) * beta (a+e) (c+d)) := by
  have h1 := (mass_int ha (show 0 < h+1 by linarith) hd hb he
    (show 0 < c+1 by linarith)).const_mul ((a+h)*(e+c))
  have h2 := (mass_int ha hh hd hb he hc).const_mul (c*h)
  unfold unitVol at h1 h2
  unfold mass
  rw [← balanced hp hq hr hs, ← integral_const_mul ((a+h)*(e+c)), ← integral_const_mul (c*h),
    ← integral_const_mul (a+h-c), ← integral_sub h1 h2]
  apply setIntegral_congr_fun measurableSet_Ioo
  intro u hu
  dsimp only
  have h0 : (∫ v in Ioo 0 (1-u), triangle (a+d) (a+e) (b+e) (c+d) u v) =
      wt d b u * (∫ v in Ioo 0 (1-u), boundary a h e c u v) := by
    rw [← integral_const_mul]
    exact setIntegral_congr_fun measurableSet_Ioo
      (fun v hv => (bd_point a h d b e c heq hu hv).symm)
  rw [h0]
  linear_combination wt d b u * slice_shift ha hh he hc hu

def normB (a h d b e c : ℝ) : ℝ := beta a h * beta d b * beta e c

def prob (a h d b e c : ℝ) : ℝ := mass a h d b e c / normB a h d b e c

def coef (a h d b e c : ℝ) : ℝ :=
  (beta (a+d) (b+e) * beta (a+e) (c+d)) / normB a h d b e c

lemma beta_succ {p q : ℝ} (hp : 0 < p) (hq : 0 < q) :
    beta p (q+1) = q/(p+q) * beta p q := by
  unfold beta
  rw [← add_assoc, Gamma_add_one hq.ne', Gamma_add_one (add_pos hp hq).ne']
  have hg := Gamma_pos_of_pos (add_pos hp hq)
  field_simp

lemma norm_pos {a h d b e c : ℝ} (ha : 0 < a) (hh : 0 < h)
    (hd : 0 < d) (hb : 0 < b) (he : 0 < e) (hc : 0 < c) :
    0 < normB a h d b e c :=
  mul_pos (mul_pos (beta_pos ha hh) (beta_pos hd hb)) (beta_pos he hc)

lemma prob_symm {a h d b e c : ℝ} (ha : 0 < a) (hh : 0 < h)
    (hd : 0 < d) (hb : 0 < b) (he : 0 < e) (hc : 0 < c) :
    prob a h d b e c = prob a h e c d b := by
  unfold prob normB
  rw [mass_symm ha hh hd hb he hc, mul_right_comm (beta a h)]

lemma prob_shift {a h d b e c : ℝ} (ha : 0 < a) (hh : 0 < h)
    (hd : 0 < d) (hb : 0 < b) (he : 0 < e) (hc : 0 < c)
    (heq : h = b+c+d+e-1)
    (hp : 1 ≤ a+d) (hq : 1 ≤ a+e) (hr : 1 ≤ b+e) (hs : 1 ≤ c+d) :
    prob a (h+1) d b e (c+1) - prob a h d b e c =
      (a+h-c)/(c*h)*coef a h d b e c := by
  have hn := norm_pos ha hh hd hb he hc
  have hu : normB a (h+1) d b e (c+1) = h/(a+h)*(c/(e+c))*normB a h d b e c := by
    unfold normB
    rw [beta_succ ha hh, beta_succ he hc]
    ring
  unfold prob coef
  rw [hu]
  field_simp
  linear_combination mass_shift ha hh hd hb he hc heq hp hq hr hs

lemma coef_symm (a h d b e c : ℝ) : coef a h d b e c = coef a h e c d b := by
  unfold coef normB
  rw [mul_right_comm (beta a h), mul_comm (beta (a+d) (b+e))]

lemma coef_shift {a h d b e c : ℝ} (ha : 0 < a) (hh : 0 < h)
    (hd : 0 < d) (hb : 0 < b) (he : 0 < e) (hc : 0 < c) :
    coef a (h+1) d (b+1) e c =
      (b+e)/(a+d+(b+e)) * ((a+h)/h) * ((d+b)/b) * coef a h d b e c := by
  unfold coef normB
  rw [show b+1+e = b+e+1 by ring, beta_succ (add_pos ha hd) (add_pos hb he),
    beta_succ ha hh, beta_succ hd hb]
  have h1 := beta_pos ha hh
  have h2 := beta_pos hd hb
  have h3 := beta_pos he hc
  field_simp

lemma prob_two {a h d b e c : ℝ} (ha : 0 < a) (hh : 0 < h)
    (hd : 0 < d) (hb : 0 < b) (he : 0 < e) (hc : 0 < c)
    (heq : h = b+c+d+e-1) (heq' : c = d+b)
    (hp : 1 ≤ a+d) (hq : 1 ≤ a+e) (hr : 1 ≤ b+e) (hs : 1 ≤ c+d) :
    prob a (h+2) d (b+1) e (c+1) - prob a h d b e c =
      ((a+h-b)*(h+1)+(b+e)*(a+h))/(b*h*(h+1))*coef a h d b e c := by
  have hh' : 0 < h+1 := by linarith
  have hb' : 0 < b+1 := by linarith
  have h1 := prob_shift ha hh he hc hd hb (by linarith) hq hp hs hr
  rw [← prob_symm ha hh' hd hb' he hc, ← prob_symm ha hh hd hb he hc,
    ← coef_symm a h d b e c] at h1
  have h2 := prob_shift ha hh' hd hb' he hc (by linarith) hp hq (by linarith) hs
  rw [coef_shift ha hh hd hb he hc, show h+1+1 = h+2 by ring,
    show a+(h+1)-c = a+d+(b+e) by linarith] at h2
  rw [← sub_add_sub_cancel _ (prob a (h+1) d (b+1) e c), h2, h1, ← heq']
  field_simp
  ring

def cumulative (x n : ℝ) : ℝ :=
  prob (1/2) (5*x+3/2+2*n) x (x+1+n) (x+1/2) (2*x+1+n)

def coeff (x n : ℝ) : ℝ :=
  coef (1/2) (5*x+3/2+2*n) x (x+1+n) (x+1/2) (2*x+1+n)

def delta (x n : ℝ) : ℝ :=
  (4*(n+5*x/2+11/8)*(3*x+1+n) /
    ((x+1+n)*(5*x+3/2+2*n)*(5*x+5/2+2*n))) * coeff x n

lemma cumulative_step {x n : ℝ} (hx : 1/2 ≤ x) (hn : 0 ≤ n) :
    cumulative x (n+1) - cumulative x n = delta x n := by
  have hh : 0 < 5*x+3/2+2*n := by linarith
  have hd : 0 < x := by linarith
  have hb : 0 < x+1+n := by linarith
  have he : 0 < x+1/2 := by linarith
  have hc : 0 < 2*x+1+n := by linarith
  have hw := prob_two (by norm_num : (0:ℝ) < 1/2) hh hd hb he hc
    (by ring) (by ring) (by linarith) (by linarith) (by linarith) (by linarith)
  unfold cumulative delta coeff
  rw [show 5*x+3/2+2*(n+1) = 5*x+3/2+2*n+2 by ring,
    ← add_assoc (x+1) n 1, ← add_assoc (2*x+1) n 1, hw]
  congr 1
  rw [show 5*x+5/2+2*n = 5*x+3/2+2*n+1 by ring]
  congr 1
  ring

lemma sum_delta {x : ℝ} (hx : 1/2 ≤ x) (n : ℕ) :
    ∑ k ∈ Finset.range n, delta x k = cumulative x n - cumulative x 0 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ih, ← cumulative_step hx (Nat.cast_nonneg n), Nat.cast_succ]
    ring

lemma delta_pos {x n : ℝ} (hx : 1/2 ≤ x) (hn : 0 ≤ n) : 0 < delta x n := by
  have hd : 0 < x := by linarith
  have hh : 0 < 5*x+3/2+2*n := by positivity
  have hb : 0 < x+1+n := by positivity
  have he : 0 < x+1/2 := by positivity
  have hc : 0 < 2*x+1+n := by positivity
  have ha : (0:ℝ) < 1/2 := by norm_num
  apply mul_pos (by positivity : 0 < 4*(n+5*x/2+11/8)*(3*x+1+n) /
    ((x+1+n)*(5*x+3/2+2*n)*(5*x+5/2+2*n)))
  exact div_pos (mul_pos (beta_pos (add_pos ha hd) (add_pos hb he))
    (beta_pos (add_pos ha he) (add_pos hc hd))) (norm_pos ha hh hd hb he hc)

lemma delta_sum {x : ℝ} (hx : 1/2 ≤ x)
    (hl : Tendsto (fun n : ℕ => cumulative x n) atTop (nhds 1)) :
    HasSum (fun n : ℕ => delta x n) (1 - cumulative x 0) := by
  rw [hasSum_iff_tendsto_nat_of_nonneg (fun n => (delta_pos hx (Nat.cast_nonneg n)).le)]
  simp_rw [sum_delta hx]
  exact hl.sub_const _

lemma poch_gamma {x : ℝ} (hx : 0 < x) (n : ℕ) :
    (ascPochhammer ℝ n).eval x = Gamma (x+n) / Gamma x := by
  induction n with
  | zero => simp [(Gamma_pos_of_pos hx).ne']
  | succ n ih =>
    rw [ascPochhammer_succ_eval, ih, Nat.cast_succ, ← add_assoc,
      Gamma_add_one (by positivity : x+(n:ℝ) ≠ 0)]
    ring

lemma poch_one (n : ℕ) : (ascPochhammer ℝ n).eval 1 = (n.factorial : ℝ) := by
  rw [poch_gamma zero_lt_one, add_comm, Gamma_nat_eq_factorial, Gamma_one, div_one]

def closed (x n : ℝ) : ℝ :=
  4*x*(n+5*x/2+11/8)*Gamma (2*x+3/2+n)*Gamma (3*x+3/2+n)*Gamma (5*x+2+2*n) /
    (Gamma (4*x+2+n)*Gamma (1/2)*Gamma (5*x+7/2+2*n)*Gamma (x+2+n))

set_option maxHeartbeats 1000000 in
lemma delta_closed {x n : ℝ} (hx : 0 < x) (hn : 0 ≤ n) :
    delta x n = closed x n := by
  have hg1 := Gamma_pos_of_pos hx
  have hg2 := Gamma_pos_of_pos (show 0 < x+1/2 by positivity)
  have hg3 := Gamma_pos_of_pos (show 0 < 3*x+1+n by positivity)
  have hg4 := Gamma_pos_of_pos (show 0 < 2*x+1+n by positivity)
  have hg5 := Gamma_pos_of_pos (show 0 < x+1+n by positivity)
  have hg6 := Gamma_pos_of_pos (show 0 < 5*x+3/2+2*n by positivity)
  have hg7 := Gamma_pos_of_pos (show 0 < 5*x+2+2*n by positivity)
  have hg8 := Gamma_pos_of_pos (show 0 < 3*x+3/2+n by positivity)
  have hg9 := Gamma_pos_of_pos (show 0 < 4*x+2+n by positivity)
  have hg0 := Gamma_pos_of_pos (show (0:ℝ) < 1/2 by positivity)
  unfold delta closed coeff coef normB beta
  rw [show 1/2+(x+1/2) = x+1 by ring, Gamma_add_one hx.ne',
    show 1/2+x = x+1/2 by ring, show x+1+n+(x+1/2) = 2*x+3/2+n by ring,
    show x+1/2+(2*x+3/2+n) = 3*x+1+n+1 by ring,
    Gamma_add_one (by positivity : 3*x+1+n ≠ 0),
    show 2*x+1+n+x = 3*x+1+n by ring,
    show x+1+(3*x+1+n) = 4*x+2+n by ring,
    show 1/2+(5*x+3/2+2*n) = 5*x+2+2*n by ring,
    show x+(x+1+n) = 2*x+1+n by ring,
    show x+1/2+(2*x+1+n) = 3*x+3/2+n by ring,
    show 5*x+7/2+2*n = 5*x+5/2+2*n+1 by ring,
    Gamma_add_one (by positivity : 5*x+5/2+2*n ≠ 0),
    show 5*x+5/2+2*n = 5*x+3/2+2*n+1 by ring,
    Gamma_add_one (by positivity : 5*x+3/2+2*n ≠ 0),
    show x+2+n = x+1+n+1 by ring,
    Gamma_add_one (by positivity : x+1+n ≠ 0)]
  field_simp

def poch (x : ℝ) (n : ℕ) := (ascPochhammer ℝ n).eval x

lemma poch_eq {x : ℝ} (hx : 0 < x) (n : ℕ) :
    poch x n = Gamma (x+n) / Gamma x := poch_gamma hx n

lemma pair_gamma {x : ℝ} (hx : 0 < x) (n : ℕ) :
    poch x n * poch (x+1/2) n =
      Gamma (2*x+2*(n:ℝ)) * (2:ℝ)^(-2*(n:ℝ)) / Gamma (2*x) := by
  have h1 := Gamma_pos_of_pos hx
  have h2 := Gamma_pos_of_pos (show 0 < x+1/2 by positivity)
  have h3 := Gamma_pos_of_pos (show 0 < 2*x by positivity)
  rw [poch_eq hx, poch_eq (by positivity), div_mul_div_comm,
    show x+1/2+n = x+n+1/2 by ring, Gamma_mul_Gamma_add_half, Gamma_mul_Gamma_add_half,
    mul_add, show 1-(2*x+2*(n:ℝ)) = -2*(n:ℝ)+(1-2*x) by ring, rpow_add (by norm_num : (0:ℝ)<2)]
  field_simp

def piece (a b c g s u t : ℝ) (n : ℕ) : ℝ :=
  ((n.factorial:ℝ) * poch a n * (poch g n * poch (g+1/2) n) * poch (t+1) n * poch b n) /
    (poch c n * poch t n * (poch s n * poch (s+1/2) n) * poch u n) *
    (1 / (n.factorial:ℝ))

def lead (z b c g s u t d : ℝ) : ℝ :=
  z * Gamma b * Gamma (t+1) * Gamma u * Gamma (2*g) /
    (Gamma c * Gamma t * (Gamma s * Gamma (s+1/2)) * Gamma u) / Gamma d

set_option maxHeartbeats 2000000 in
lemma lead_piece {a b c g s u t d : ℝ} (z : ℝ) (ha : 0 < a) (hb : 0 < b)
    (hc : 0 < c) (hg : 0 < g) (hs : 0 < s) (hu : 0 < u) (ht : 0 < t)
    (hd : 0 < d) (n : ℕ) :
    lead z b c g s u t d * piece a b c g s u t n =
      z * Gamma u / (Gamma d * Gamma a * (2:ℝ)^(1-2*s) * sqrt π) *
      ((t+n)*Gamma (a+n)*Gamma (b+n)*Gamma (2*g+2*(n:ℝ)) /
        (Gamma (u+n)*Gamma (2*s+2*(n:ℝ))*Gamma (c+n))) := by
  unfold piece lead
  rw [pair_gamma hg, pair_gamma hs, Gamma_mul_Gamma_add_half, poch_eq ha, poch_eq hb,
    poch_eq hc, poch_eq hu, poch_eq ht, poch_eq (by positivity : 0 < t+1),
    show t+1+n = t+n+1 by ring, Gamma_add_one (by positivity : t+(n:ℝ) ≠ 0)]
  have h0 := Gamma_pos_of_pos (show 0 < a by positivity)
  have h1 := Gamma_pos_of_pos (show 0 < b by positivity)
  have h2 := Gamma_pos_of_pos (show 0 < c by positivity)
  have h3 := Gamma_pos_of_pos (show 0 < 2*g by positivity)
  have h4 := Gamma_pos_of_pos (show 0 < 2*s by positivity)
  have h5 := Gamma_pos_of_pos (show 0 < u by positivity)
  have h6 := Gamma_pos_of_pos (show 0 < t by positivity)
  have h7 := Gamma_pos_of_pos (show 0 < t+1 by positivity)
  have h8 := Gamma_pos_of_pos (show 0 < t+n by positivity)
  have h9 := Gamma_pos_of_pos (show 0 < d by positivity)
  have h10 := Gamma_pos_of_pos (show 0 < u+n by positivity)
  have h11 := Gamma_pos_of_pos (show 0 < 2*s+2*(n:ℝ) by positivity)
  have h12 := Gamma_pos_of_pos (show 0 < c+n by positivity)
  have hn : 0 < (n.factorial:ℝ) := by positivity
  field_simp

lemma pf_piece (a b c g s u t : ℝ) :
    pFq [1,a,g,g+1/2,t+1,b] [c,t,s,s+1/2,u] 1 =
      ∑' n : ℕ, piece a b c g s u t n := by
  unfold pFq
  apply tsum_congr
  intro n
  simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one,
    one_pow, poch_one, piece, poch, mul_assoc]

lemma gamma_div {x : ℝ} (hx : 0 < x) :
    sqrt π * (2:ℝ)^(-9*(2*x)/2-5/2) * Gamma (4*x+2) /
      (Gamma (2*x) * Gamma (2*x+3/2) * (2:ℝ)^(1-2*(5*x/2+7/4)) * sqrt π) =
      4*x/Gamma (1/2) := by
  have hd := Gamma_mul_Gamma_add_half (2*x+1)
  rw [show 2*x+1+1/2 = 2*x+3/2 by ring, show 2*(2*x+1) = 4*x+2 by ring,
    Gamma_add_one (by positivity : 2*x ≠ 0)] at hd
  have h1 := Gamma_pos_of_pos (show 0 < 2*x by positivity)
  have h2 := Gamma_pos_of_pos (show 0 < 2*x+3/2 by positivity)
  rw [Gamma_one_half_eq, show -9*(2*x)/2-5/2 =
    (1-(4*x+2))+(1-2*(5*x/2+7/4))+1 by ring,
    rpow_add (by norm_num : (0:ℝ)<2), rpow_add (by norm_num : (0:ℝ)<2), rpow_one]
  field_simp
  ring_nf at hd ⊢
  linear_combination -2 * hd

lemma slater_pieces (x : ℝ) :
    slaterValue (2*x) = 1 -
      ∑' n : ℕ, lead (sqrt π * (2:ℝ)^(-9*(2*x)/2-5/2))
        (3*x+3/2) (x+2) (5*x/2+1) (5*x/2+7/4) (4*x+2) (5*x/2+11/8) (2*x) *
        piece (2*x+3/2) (3*x+3/2) (x+2) (5*x/2+1) (5*x/2+7/4)
          (4*x+2) (5*x/2+11/8) n := by
  unfold slaterValue regularizedPFq
  rw [show 3*(2*x+1)/2 = 3*x+3/2 by ring,
    show 5*(2*x)/4+19/8 = 5*x/2+11/8+1 by ring,
    show 2*(2*x)+2 = 4*x+2 by ring,
    show 5*(2*x)/2+2 = 2*(5*x/2+1) by ring,
    show 5*(2*x)/4+1 = 5*x/2+1 by ring,
    show (5*(2*x)+6)/4 = 5*x/2+1+1/2 by ring,
    show (2*x+4)/2 = x+2 by ring,
    show 5*(2*x)/4+11/8 = 5*x/2+11/8 by ring,
    show (5*(2*x)+7)/4 = 5*x/2+7/4 by ring,
    show (5*(2*x)+9)/4 = 5*x/2+7/4+1/2 by ring,
    show 2*(2*x+1) = 4*x+2 by ring, pf_piece, tsum_mul_left]
  simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one,
    lead, mul_assoc, div_eq_mul_inv]
  ring

lemma slater_series {x : ℝ} (hx : 0 < x) :
    slaterValue (2*x) = 1 - ∑' n : ℕ, delta x n := by
  rw [slater_pieces]
  congr 1
  apply tsum_congr
  intro n
  rw [lead_piece _ (by positivity) (by positivity) (by positivity) (by positivity)
    (by positivity) (by positivity) (by positivity) (by positivity),
    gamma_div hx, delta_closed hx (Nat.cast_nonneg n)]
  unfold closed
  rw [show 2*(5*x/2+1) = 5*x+2 by ring, show 2*(5*x/2+7/4) = 5*x+7/2 by ring,
    show 5*x/2+11/8+(n:ℝ) = (n:ℝ)+5*x/2+11/8 by ring]
  ring

lemma slater_prob {x : ℝ} (hx : 1/2 ≤ x)
    (hl : Tendsto (fun n : ℕ => cumulative x n) atTop (nhds 1)) :
    slaterValue (2*x) = cumulative x 0 := by
  rw [slater_series (by linarith : 0 < x), (delta_sum hx hl).tsum_eq]
  ring

def growth (h : ℝ) := (h-1/2)*(beta (1/2) h)^2

lemma growth_step {h : ℝ} (hh : 0 < h) : growth h ≤ growth (h+1) := by
  unfold growth
  rw [beta_succ (by norm_num) hh]
  field_simp
  nlinarith [sq_nonneg (beta (1/2) h)]

lemma growth_lower {h : ℝ} (hh : 0 < h) (n : ℕ) :
    growth h ≤ growth (h+2*(n:ℝ)) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.cast_succ, show h+2*((n:ℝ)+1) = h+2*(n:ℝ)+1+1 by ring]
    exact le_trans ih ((growth_step (by positivity)).trans (growth_step (by positivity)))

lemma tail_bounds {h t : ℝ} (hh : 1 ≤ h) (ht : t ∈ Icc (0:ℝ) 1) :
    0 ≤ beta (1/2) h - tail (1/2) h t ∧
    beta (1/2) h - tail (1/2) h t ≤ 2 * sqrt t := by
  have ha : (0:ℝ) < 1/2 := by norm_num
  have hp : 0 < h := by linarith
  have h1 : IntervalIntegrable (wt (1/2) h) volume 0 t :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le ht.1).mpr
      ((wt_integrable ha hp).mono_set (Icc_subset_Icc le_rfl ht.2))
  have h2 := wt_interval ha hp ht
  have he := intervalIntegral.integral_add_adjacent_intervals h1 h2
  have hb : (∫ x in (0:ℝ)..1, wt (1/2) h x) = beta (1/2) h := by
    rw [intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo, wt_int ha hp]
  rw [hb] at he
  unfold tail
  rw [← he, add_sub_cancel_right]
  constructor
  · apply intervalIntegral.integral_nonneg ht.1
    intro x hx
    exact mul_nonneg (rpow_nonneg hx.1 _) (rpow_nonneg (sub_nonneg.mpr (hx.2.trans ht.2)) _)
  · have h3 : IntervalIntegrable (wt (1/2) 1) volume 0 t :=
      (intervalIntegrable_iff_integrableOn_Icc_of_le ht.1).mpr
        ((wt_integrable ha zero_lt_one).mono_set (Icc_subset_Icc le_rfl ht.2))
    refine le_trans (intervalIntegral.integral_mono_on ht.1 h1 h3 ?_) ?_
    · intro x hx
      unfold wt
      rw [sub_self, rpow_zero, mul_one]
      exact mul_le_of_le_one_right (rpow_nonneg hx.1 _)
        (rpow_le_one (sub_nonneg.mpr (hx.2.trans ht.2)) (sub_le_self _ hx.1) (sub_nonneg.mpr hh))
    · have hder : ∀ x ∈ Ioo (0:ℝ) t, HasDerivAt (fun x : ℝ => 2 * x ^ (1/2:ℝ))
          (wt (1/2) 1 x) x := by
        intro x hx
        have hx' := (Real.hasDerivAt_rpow_const (p := 1/2) (Or.inl hx.1.ne')).const_mul 2
        unfold wt
        rw [sub_self, rpow_zero, mul_one]
        rw [← show 2*((1/2:ℝ)*x^((1:ℝ)/2-1)) = x^((1:ℝ)/2-1) by ring]
        exact hx'
      have he' := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht.1
        ((continuous_const (y := (2:ℝ))).mul (continuous_id.rpow_const (fun _ => Or.inr ha.le))).continuousOn
        hder h3
      rw [he']
      change 2*t^(1/2:ℝ)-2*(0:ℝ)^(1/2:ℝ) ≤ 2*sqrt t
      rw [zero_rpow ha.ne', mul_zero, sub_zero, Real.sqrt_eq_rpow]

lemma tail_odds {h u v : ℝ} (hh : 1 ≤ h) (hu : u ∈ Ioo (0:ℝ) 1)
    (hv : v ∈ Ioo (0:ℝ) 1) :
    |beta (1/2) h - tail (1/2) h (cap (odds u v))| ≤ u/(1-u) + v/(1-v) := by
  obtain ⟨h1,h2⟩ := tail_bounds hh (cap_mem (odds u v))
  rw [abs_of_nonneg h1]
  have hp := div_pos hu.1 (sub_pos.mpr hu.2)
  have hq := div_pos hv.1 (sub_pos.mpr hv.2)
  have he : u/(1-u)*(v/(1-v)) = odds u v := div_mul_div_comm _ _ _ _
  have h3 : cap (odds u v) ≤ u/(1-u)*(v/(1-v)) := by
    unfold cap
    exact max_le (mul_pos hp hq).le ((min_le_right _ _).trans_eq he.symm)
  have h4 := Real.sq_sqrt (cap_mem (odds u v)).1
  have h5 := sq_nonneg (u/(1-u) - v/(1-v))
  refine h2.trans ?_
  apply le_of_sq_le_sq _ (add_pos hp hq).le
  nlinarith

lemma beta_odds {p q : ℝ} (hp : 0 < p) (hq : 1 < q) :
    beta (p+1) (q-1) = p/(q-1)*beta p q := by
  have h := sub_pos.mpr hq
  have hg := Gamma_pos_of_pos (add_pos hp (show 0 < q by linarith))
  have g := Gamma_add_one h.ne'
  rw [sub_add_cancel] at g
  unfold beta
  rw [Gamma_add_one hp.ne', show p+1+(q-1) = p+q by ring, g]
  field_simp

def gaussEq (a b c : ℝ) (f : ℝ → ℝ) (x : ℝ) : Prop :=
  x*(1-x)*deriv (deriv f) x + (c-(a+b+1)*x)*deriv f x = a*b*f x

lemma shift_gaussEq {a b c : ℝ} {f : ℝ → ℝ} {x : ℝ}
    (hf : AnalyticAt ℝ f x) (he : ∀ᶠ z in nhds x, gaussEq a b c f z) :
    gaussEq (a+1) (b+1) (c+1) (deriv f) x := by
  have hd := hasDerivAt_id' x
  have hl := ((hd.mul (hd.const_sub 1)).mul hf.deriv.deriv.differentiableAt.hasDerivAt).add
    (((hd.const_mul (a+b+1)).const_sub c).mul hf.deriv.differentiableAt.hasDerivAt)
  have hr := hf.differentiableAt.hasDerivAt.const_mul (a*b)
  have eq := hl.unique (hr.congr_of_eventuallyEq he)
  unfold gaussEq
  simp only [Pi.mul_apply] at eq
  linear_combination eq

lemma gaussEq_zero {a b c : ℝ} {f : ℝ → ℝ} (n : ℕ)
    (hc : 0 < c) (hf : AnalyticAt ℝ f 0)
    (he : ∀ᶠ z in nhds (0:ℝ), gaussEq a b c f z) (h0 : f 0 = 0) :
    iteratedDeriv n f 0 = 0 := by
  induction n generalizing a b c f with
  | zero => simpa using h0
  | succ n ih =>
    have hz := he.self_of_nhds
    simp [gaussEq, h0, hc.ne'] at hz
    rw [iteratedDeriv_succ']
    refine ih (a := a+1) (b := b+1) (c := c+1) (by positivity) hf.deriv ?_ hz
    filter_upwards [hf.eventually_analyticAt, eventually_eventually_nhds.mpr he] with x hx he'
    exact shift_gaussEq hx he'

lemma gaussEq_unique {a b c : ℝ} {f g : ℝ → ℝ} (hc : 0 < c)
    (hf : AnalyticOnNhd ℝ f (Ico 0 1)) (hg : AnalyticOnNhd ℝ g (Ico 0 1))
    (he : ∀ᶠ z in nhds (0:ℝ), gaussEq a b c f z)
    (he' : ∀ᶠ z in nhds (0:ℝ), gaussEq a b c g z) (h0 : f 0 = g 0) :
    EqOn f g (Ico 0 1) := by
  have hm : (0:ℝ) ∈ Ico (0:ℝ) 1 := ⟨le_rfl, zero_lt_one⟩
  have hf0 := hf 0 hm
  have hg0 := hg 0 hm
  have ht := hf0.sub hg0
  have hd : deriv (f-g) =ᶠ[nhds (0:ℝ)] deriv f - deriv g := by
    filter_upwards [hf0.eventually_analyticAt,hg0.eventually_analyticAt] with x hx hy
    exact deriv_sub hx.differentiableAt hy.differentiableAt
  have hs : ∀ᶠ z in nhds (0:ℝ), gaussEq a b c (f-g) z := by
    filter_upwards [hf0.eventually_analyticAt,hg0.eventually_analyticAt,hd,hd.deriv,he,he']
      with x hx hy h1 h2 h3 h4
    unfold gaussEq at *
    rw [h2, deriv_sub hx.deriv.differentiableAt hy.deriv.differentiableAt, h1, Pi.sub_apply, Pi.sub_apply]
    linear_combination h3 - h4
  have hz := fun n => gaussEq_zero n hc ht hs (sub_eq_zero.mpr h0)
  apply hf.eqOn_of_preconnected_of_eventuallyEq hg isPreconnected_Ico hm
  obtain ⟨r,hr⟩ := ht.hasFPowerSeriesAt
  filter_upwards [Metric.eball_mem_nhds (0:ℝ) hr.r_pos] with y hy
  have h := (hr.hasSum_sub hy).tsum_eq
  simpa [FormalMultilinearSeries.ofScalars_apply_eq, hz, sub_eq_zero] using h.symm

lemma analyticPower {f : ℝ → ℝ} {x : ℝ} (hf : AnalyticAt ℝ f x) (hp : 0 < f x) (a : ℝ) :
    AnalyticAt ℝ (fun z => (f z)^a) x := by
  apply ((hf.log hp).mul (analyticAt_const (v := a))).rexp.congr
  filter_upwards [hf.continuousAt.eventually (lt_mem_nhds hp)] with y hy
  exact (Real.rpow_def_of_pos hy a).symm

def series (s : ℕ → ℝ) (x : ℝ) := ∑' n : ℕ, s n * x^n

def regular (s : ℕ → ℝ) : Prop :=
  ∃ r : ℕ → ℝ, Tendsto r atTop (nhds 1) ∧ ∀ n, s (n+1) = r n * s n

def diffC (s : ℕ → ℝ) (n : ℕ) := ((n:ℝ)+1) * s (n+1)

lemma regular.diff {s : ℕ → ℝ} (hs : regular s) : regular (diffC s) := by
  obtain ⟨r,hr,he⟩ := hs
  refine ⟨fun n => ((2+(n:ℝ))/(1+n))*r (n+1), ?_, ?_⟩
  · have h := tendsto_add_mul_div_add_mul_atTop_nhds (2:ℝ) 1 1 (one_ne_zero : (1:ℝ) ≠ 0)
    simpa using h.mul (hr.comp (tendsto_add_atTop_nat 1))
  · intro n
    unfold diffC
    rw [he (n+1), Nat.cast_succ]
    field_simp
    <;> ring

lemma regular.summable {s : ℕ → ℝ} (hs : regular s) {x : ℝ} (hx : |x| < 1) :
    Summable (fun n => s n * x^n) := by
  obtain ⟨r,hr,he⟩ := hs
  obtain ⟨b,hb,hb'⟩ := exists_between hx
  have ht : Tendsto (fun n => ‖r n * x‖) atTop (nhds |x|) := by
    simpa [Real.norm_eq_abs] using (hr.mul_const x).norm
  apply summable_of_ratio_norm_eventually_le hb'
  filter_upwards [ht.eventually (gt_mem_nhds hb)] with n hn
  rw [he, pow_succ, show r n * s n * (x^n*x) = (r n*x)*(s n*x^n) by ring, norm_mul]
  exact mul_le_mul_of_nonneg_right (le_of_lt hn) (norm_nonneg _)

lemma regular.analytic {s : ℕ → ℝ} (hs : regular s) {x : ℝ} (hx : |x| < 1) :
    AnalyticAt ℝ (series s) x := by
  obtain ⟨b,hb,hb'⟩ := exists_between hx
  have hpos := lt_of_le_of_lt (abs_nonneg x) hb
  let r : NNReal := ⟨b,hpos.le⟩
  let p := FormalMultilinearSeries.ofScalars ℝ s
  have h : (r:ENNReal) ≤ p.radius := by
    apply p.le_radius_of_summable
    have hsum := (hs.summable (x := b) (by rwa [abs_of_pos hpos])).norm
    change Summable (fun n => ‖p n‖ * b^n)
    simpa only [p, FormalMultilinearSeries.ofScalars_norm, norm_mul, norm_pow,
      Real.norm_of_nonneg hpos.le] using hsum
  have he : series s = p.sum := by
    ext y
    simp [series, FormalMultilinearSeries.sum, p, FormalMultilinearSeries.ofScalars_apply_eq, mul_comm]
  rw [he]
  have hr : 0 < r := hpos
  apply (p.hasFPowerSeriesOnBall (lt_of_lt_of_le (by exact_mod_cast hr : (0:ENNReal) < r) h)).analyticAt_of_mem
  rw [Metric.mem_eball, edist_dist, dist_zero_right, Real.norm_eq_abs]
  apply lt_of_lt_of_le _ h
  rw [← ENNReal.ofReal_coe_nnreal]
  exact (ENNReal.ofReal_lt_ofReal_iff hpos).mpr hb

lemma regular.deriv {s : ℕ → ℝ} (hs : regular s) {x : ℝ} (hx : |x| < 1) :
    HasDerivAt (series s) (series (diffC s) x) x := by
  obtain ⟨b,hb,hb'⟩ := exists_between hx
  have hpos := lt_of_le_of_lt (abs_nonneg x) hb
  have hsum := (hs.diff.summable (x := b) (by rwa [abs_of_pos hpos])).norm
  have h := hasDerivAt_tsum_of_isPreconnected
    (g := fun n y => s (n+1)*y^(n+1))
    (g' := fun n y => diffC s n*y^n) hsum isOpen_Ioo
    (isPreconnected_Ioo (a := -b) (b := b))
    (fun n y _ => by
      simpa [diffC, mul_assoc, mul_comm, mul_left_comm] using (hasDerivAt_pow (n+1) y).const_mul (s (n+1)))
    (fun n y hy => by
      rw [norm_mul, norm_mul, norm_pow, norm_pow, Real.norm_of_nonneg hpos.le]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _)
        (by rw [Real.norm_eq_abs]; exact (abs_lt.mpr hy).le) n) (norm_nonneg _))
    (abs_lt.mp hb) ((summable_nat_add_iff 1).mpr (hs.summable hx)) (abs_lt.mp hb)
  apply (h.const_add (s 0)).congr_of_eventuallyEq
  filter_upwards [continuousAt_id.abs.eventually (gt_mem_nhds hx)] with y hy
  simpa only [series,id_eq,pow_zero,mul_one] using (hs.summable (x := y) hy).tsum_eq_zero_add

lemma regular.hasSum {s : ℕ → ℝ} (hs : regular s) {x : ℝ} (hx : |x| < 1) :
    HasSum (fun n => s n * x^n) (series s x) := (hs.summable hx).hasSum

lemma regular.hasSum_n {s : ℕ → ℝ} (hs : regular s) {x : ℝ} (hx : |x| < 1) :
    HasSum (fun n : ℕ => (n:ℝ) * s n * x^n) (x * series (diffC s) x) := by
  rw [← hasSum_nat_add_iff' 1]
  simp only [Finset.sum_range_one, Nat.cast_zero, zero_mul, sub_zero]
  convert! (hs.diff.hasSum hx |>.mul_left x) using 1
  ext n
  simp only [diffC, Nat.cast_succ, pow_succ]
  ring

lemma regular.ode {s : ℕ → ℝ} (hs : regular s) {x : ℝ} (hx : |x| < 1)
    (a b c : ℝ) (he : ∀ n : ℕ, ((n:ℝ)+c)*diffC s n = ((n:ℝ)+a)*(n+b)*s n) :
    gaussEq a b c (series s) x := by
  have hd : _root_.deriv (series s) =ᶠ[nhds x] series (diffC s) := by
    filter_upwards [continuousAt_id.abs.eventually (gt_mem_nhds hx)] with y hy
    exact (hs.deriv hy).deriv
  unfold gaussEq
  rw [hd.deriv_eq, (hs.diff.deriv hx).deriv, (hs.deriv hx).deriv]
  have hL := (hs.diff.hasSum_n hx).add ((hs.diff.hasSum hx).mul_left c)
  have hn : HasSum (fun n : ℕ => ((n:ℝ)-1)*n*s n*x^n) (x*(x*series (diffC (diffC s)) x)) := by
    rw [← hasSum_nat_add_iff' 1]
    simp only [Finset.sum_range_one, Nat.cast_zero, mul_zero, zero_mul, sub_zero]
    convert! (hs.diff.hasSum_n hx).mul_left x using 1
    ext n
    simp only [diffC, Nat.cast_succ, pow_succ]
    ring
  have hR := (hn.add ((hs.hasSum_n hx).mul_left (a+b+1))).add ((hs.hasSum hx).mul_left (a*b))
  have heq : x*series (diffC (diffC s)) x + c * series (diffC s) x =
      x*(x*series (diffC (diffC s)) x) + (a+b+1)*(x*series (diffC s) x) + a*b*series s x := by
    apply hL.unique
    convert! hR using 1
    ext n
    linear_combination x^n * he n
  linear_combination heq

lemma poch_pos {x : ℝ} (hx : 0 < x) (n : ℕ) : 0 < poch x n := by
  rw [poch_eq hx]
  exact div_pos (Gamma_pos_of_pos (by positivity)) (Gamma_pos_of_pos hx)

lemma poch_next (a : ℝ) (n : ℕ) : poch a (n+1) = (a+n)*poch a n := by
  simp only [poch, ascPochhammer_succ_eval, mul_comm]

def hcfs (a b c : ℝ) (n : ℕ) := poch a n * poch b n / (poch c n * (n.factorial:ℝ))

def hg (a b c : ℝ) := series (hcfs a b c)

lemma hcfs_next (a b c : ℝ) (n : ℕ) :
    hcfs a b c (n+1) = ((a+n)/(c+n) * ((b+n)/(1+n))) * hcfs a b c n := by
  simp only [hcfs, poch_next, Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one,
    add_comm (n:ℝ) 1, div_eq_mul_inv, mul_inv_rev]
  ring

lemma hcfs_regular (a b c : ℝ) : regular (hcfs a b c) := by
  refine ⟨_, ?_, hcfs_next a b c⟩
  have ht (p q : ℝ) := tendsto_add_mul_div_add_mul_atTop_nhds p q 1 (one_ne_zero : (1:ℝ) ≠ 0)
  simpa using (ht a c).mul (ht b 1)

lemma hg_eq {a b c x : ℝ} (hc : 0 < c) (hx : |x| < 1) : gaussEq a b c (hg a b c) x := by
  apply (hcfs_regular a b c).ode hx
  intro n
  unfold diffC
  rw [hcfs_next]
  field_simp
  ring

lemma hg_analytic (a b c : ℝ) {x : ℝ} (hx : |x| < 1) : AnalyticAt ℝ (hg a b c) x :=
  (hcfs_regular a b c).analytic hx

lemma series_zero (s : ℕ → ℝ) : series s 0 = s 0 := by
  rw [series, tsum_eq_single 0]
  · simp
  · intro n hn
    simp [zero_pow hn]

lemma hg_zero (a b c : ℝ) : hg a b c 0 = 1 := by simp [hg, series_zero, hcfs, poch]

lemma gaussEq_comp {a b c x : ℝ} {f u z du dz : ℝ → ℝ} {ddu ddz : ℝ}
    (hu : ∀ᶠ y in nhds x, HasDerivAt u (du y) y) (hu' : HasDerivAt du ddu x)
    (hz : ∀ᶠ y in nhds x, HasDerivAt z (dz y) y) (hz' : HasDerivAt dz ddz x)
    (hf : AnalyticAt ℝ f (z x))
    (he : x*(1-x)*(ddu * f (z x) + du x*(deriv f (z x)*dz x) +
      (du x*(deriv f (z x)*dz x) + u x*(deriv (deriv f) (z x)*dz x*dz x +
        deriv f (z x)*ddz))) +
      (c-(a+b+1)*x)*(du x*f (z x)+u x*(deriv f (z x)*dz x)) = a*b*(u x*f (z x))) :
    gaussEq a b c (fun y => u y * f (z y)) x := by
  have h0 := hu.self_of_nhds
  have h1 := hz.self_of_nhds
  have hd : deriv (fun y => u y*f (z y)) =ᶠ[nhds x]
      (fun y => du y*f (z y)+u y*(deriv f (z y)*dz y)) := by
    filter_upwards [hu,hz,h1.continuousAt.eventually hf.eventually_analyticAt] with y hy hy' hy''
    exact (hy.mul (hy''.differentiableAt.hasDerivAt.comp y hy')).deriv
  have h2 := (hu'.mul (hf.differentiableAt.hasDerivAt.comp x h1)).add
    (h0.mul ((hf.deriv.differentiableAt.hasDerivAt.comp x h1).mul hz'))
  unfold gaussEq
  rw [hd.deriv_eq, hd.eq_of_nhds]
  have h3 : HasDerivAt (fun y => du y*f (z y)+u y*(deriv f (z y)*dz y)) _ x := h2
  rw [h3.deriv]
  exact he

def pref (k p y : ℝ) := (1+k*y)^p
def prefD (k p y : ℝ) := k*p*pref k p y/(1+k*y)

lemma pref_deriv (k p : ℝ) {x : ℝ} (hx : 0 < 1+k*x) :
    HasDerivAt (pref k p) (prefD k p x) x := by
  have h := (((hasDerivAt_id' x).const_mul k).const_add 1).rpow_const (p := p) (Or.inl hx.ne')
  simp only [mul_one, rpow_sub_one hx.ne', ← mul_div_assoc] at h
  exact h

lemma pref_deriv' (k p : ℝ) {x : ℝ} (hx : 0 < 1+k*x) :
    HasDerivAt (prefD k p) (k^2*p*(p-1)*pref k p x/(1+k*x)^2) x := by
  have h := ((pref_deriv k p hx).const_mul (k*p)).div
    (((hasDerivAt_id' x).const_mul k).const_add 1) hx.ne'
  convert! h using 1
  unfold prefD
  field_simp
  <;> ring

def quadH (x : ℝ) := 4*x/(1+x)^2
def quadHD (x : ℝ) := 4*(1-x)/(1+x)^3

lemma quadH_deriv {x : ℝ} (hx : 0 < 1+x) : HasDerivAt quadH (quadHD x) x := by
  have h := hasDerivAt_id' x
  convert! (h.const_mul 4).div ((h.const_add 1).pow 2) (pow_ne_zero _ hx.ne') using 1
  unfold quadHD
  norm_num
  field_simp
  <;> ring

lemma quadH_deriv' {x : ℝ} (hx : 0 < 1+x) :
    HasDerivAt quadHD (8*(x-2)/(1+x)^4) x := by
  have h := hasDerivAt_id' x
  convert! ((h.const_sub 1).const_mul 4).div ((h.const_add 1).pow 3) (pow_ne_zero _ hx.ne') using 1
  norm_num
  field_simp
  <;> ring

set_option maxHeartbeats 1000000 in
lemma quadH_eq {a c x : ℝ} (hc : 0 < c) (hx : 0 < 1+x) (hz : |quadH x| < 1) :
    gaussEq (2*a) (2*a+1-c) c
      (fun y => pref 1 (-2*a) y * hg a (a+1/2) c (quadH y)) x := by
  have hu : 0 < 1+1*x := by simpa using hx
  have ht := (continuousAt_id.const_add (1:ℝ)).eventually (lt_mem_nhds hx)
  refine gaussEq_comp (du := prefD 1 (-2*a)) (dz := quadHD)
    (ht.mono (fun y hy => pref_deriv _ _ (by simpa using hy))) (pref_deriv' _ _ hu)
    (ht.mono (fun y hy => quadH_deriv hy)) (quadH_deriv' hx)
    (hg_analytic _ _ _ hz) ?_
  have e := hg_eq (a := a) (b := a+1/2) hc hz
  unfold gaussEq at e
  simp only [prefD, quadHD, quadH, one_mul] at e ⊢
  linear_combination (norm := (field_simp; ring)) 4*(1-x)*pref 1 (-2*a) x/(1+x)^2 * e

lemma quadH_identity {a c x : ℝ} (hc : 0 < c) (hx : x ∈ Ico (0:ℝ) 1) :
    hg (2*a) (2*a+1-c) c x = pref 1 (-2*a) x * hg a (a+1/2) c (quadH x) := by
  have hz : ∀ y ∈ Ico (0:ℝ) 1, |quadH y| < 1 := by
    intro y hy
    have hy' := hy.1
    unfold quadH
    rw [abs_of_nonneg (by positivity), div_lt_one (by positivity)]
    nlinarith [sq_pos_of_pos (sub_pos.mpr hy.2)]
  have hq : ∀ y ∈ Ico (0:ℝ) 1, AnalyticAt ℝ quadH y := by
    intro y hy
    have hp := hy.1
    exact (analyticAt_const.mul analyticAt_id).div
      ((analyticAt_const.add analyticAt_id).pow 2) (show (1+y)^2 ≠ 0 by positivity)
  refine gaussEq_unique (a := 2*a) (b := 2*a+1-c) (f := hg (2*a) (2*a+1-c) c)
    (g := fun y => pref 1 (-2*a) y * hg a (a+1/2) c (quadH y)) hc ?_ ?_ ?_ ?_ ?_ hx
  · intro y hy
    exact hg_analytic _ _ _ (by rw [abs_of_nonneg hy.1]; exact hy.2)
  · intro y hy
    have hp := hy.1
    exact (analyticPower (analyticAt_const.add (analyticAt_const.mul analyticAt_id))
      (show 0 < 1+1*y by positivity) (-2*a)).mul ((hg_analytic _ _ _ (hz y hy)).comp (hq y hy))
  · filter_upwards [continuousAt_id.abs.eventually (gt_mem_nhds (show |(0:ℝ)| < 1 by norm_num))]
      with y hy
    exact hg_eq hc hy
  · have hm : (0:ℝ) ∈ Ico (0:ℝ) 1 := ⟨le_rfl,zero_lt_one⟩
    filter_upwards [(hq 0 hm).continuousAt.abs.eventually (gt_mem_nhds (hz 0 hm)),
      lt_mem_nhds (show (-1:ℝ) < 0 by norm_num)] with y hy hy'
    exact quadH_eq hc (by linarith) hy
  · simp [quadH, pref, hg_zero]

def quadG (x : ℝ) := x^2/(2-x)^2
def quadGD (x : ℝ) := 4*x/(2-x)^3

lemma quadG_deriv {x : ℝ} (hx : 0 < 2-x) : HasDerivAt quadG (quadGD x) x := by
  have h := hasDerivAt_id' x
  convert! (h.pow 2).div ((h.const_sub 2).pow 2) (pow_ne_zero _ hx.ne') using 1
  unfold quadGD
  norm_num
  field_simp
  <;> ring

lemma quadG_deriv' {x : ℝ} (hx : 0 < 2-x) :
    HasDerivAt quadGD (8*(1+x)/(2-x)^4) x := by
  have h := hasDerivAt_id' x
  convert! (h.const_mul 4).div ((h.const_sub 2).pow 3) (pow_ne_zero _ hx.ne') using 1
  norm_num
  field_simp
  <;> ring

set_option maxHeartbeats 1000000 in
lemma quadG_eq {a x : ℝ} (ha : 0 < a) (hx : 0 < 2-x) (hz : |quadG x| < 1) :
    gaussEq (2*a) (2*a) (4*a)
      (fun y => pref (-1/2) (-2*a) y * hg a (a+1/2) (2*a+1/2) (quadG y)) x := by
  have hu : 0 < 1+(-1/2)*x := by linarith
  have ht := (continuousAt_id.const_sub (2:ℝ)).eventually (lt_mem_nhds hx)
  refine gaussEq_comp (du := prefD (-1/2) (-2*a)) (dz := quadGD)
    (ht.mono (fun y hy => pref_deriv _ _ (by change 0 < 2-y at hy; linarith))) (pref_deriv' _ _ hu)
    (ht.mono (fun y hy => quadG_deriv hy)) (quadG_deriv' hx)
    (hg_analytic _ _ _ hz) ?_
  have e := hg_eq (a := a) (b := a+1/2) (show 0 < 2*a+1/2 by positivity) hz
  unfold gaussEq at e
  simp only [prefD, quadGD, quadG, show 1+(-1/2)*x = (2-x)/2 by ring] at e ⊢
  linear_combination (norm := (field_simp; ring)) 4*x*pref (-1/2) (-2*a) x/(2-x)^2 * e

lemma quadG_identity {a x : ℝ} (ha : 0 < a) (hx : x ∈ Ico (0:ℝ) 1) :
    hg (2*a) (2*a) (4*a) x = pref (-1/2) (-2*a) x * hg a (a+1/2) (2*a+1/2) (quadG x) := by
  have hz : ∀ y ∈ Ico (0:ℝ) 1, |quadG y| < 1 := by
    intro y hy
    have hy' : 0 < 2-y := by linarith [hy.2]
    unfold quadG
    rw [abs_of_nonneg (by positivity), div_lt_one (by positivity)]
    nlinarith [hy.2]
  have hq : ∀ y ∈ Ico (0:ℝ) 1, AnalyticAt ℝ quadG y := by
    intro y hy
    have hp : 0 < 2-y := by linarith [hy.2]
    exact (analyticAt_id.pow 2).div
      ((analyticAt_const.sub analyticAt_id).pow 2) (show (2-y)^2 ≠ 0 by positivity)
  refine gaussEq_unique (a := 2*a) (b := 2*a) (f := hg (2*a) (2*a) (4*a))
    (g := fun y => pref (-1/2) (-2*a) y * hg a (a+1/2) (2*a+1/2) (quadG y))
    (show 0 < 4*a by positivity) ?_ ?_ ?_ ?_ ?_ hx
  · intro y hy
    exact hg_analytic _ _ _ (by rw [abs_of_nonneg hy.1]; exact hy.2)
  · intro y hy
    exact (analyticPower (analyticAt_const.add (analyticAt_const.mul analyticAt_id))
      (show 0 < 1+(-1/2)*y by linarith [hy.2]) (-2*a)).mul
      ((hg_analytic _ _ _ (hz y hy)).comp (hq y hy))
  · filter_upwards [continuousAt_id.abs.eventually (gt_mem_nhds (show |(0:ℝ)| < 1 by norm_num))]
      with y hy
    exact hg_eq (by positivity) hy
  · have hm : (0:ℝ) ∈ Ico (0:ℝ) 1 := ⟨le_rfl,zero_lt_one⟩
    filter_upwards [(hq 0 hm).continuousAt.abs.eventually (gt_mem_nhds (hz 0 hm)),
      gt_mem_nhds (show (0:ℝ) < 2 by norm_num)] with y hy hy'
    exact quadG_eq ha (by linarith) hy
  · simp [quadG, pref, hg_zero]

lemma binom_ode (a : ℝ) {x : ℝ} (hx : x < 1) : gaussEq a 1 1 (pref (-1) (-a)) x := by
  have hp : 0 < 1+(-1)*x := by linarith
  have hd : deriv (pref (-1) (-a)) =ᶠ[nhds x] prefD (-1) (-a) := by
    filter_upwards [gt_mem_nhds hx] with y hy
    exact (pref_deriv _ _ (by linarith)).deriv
  unfold gaussEq
  rw [hd.deriv_eq, (pref_deriv' _ _ hp).deriv, hd.eq_of_nhds]
  unfold prefD
  simp only [neg_one_mul, ← sub_eq_add_neg]
  have h : 0 < 1-x := sub_pos.mpr hx
  field_simp
  <;> ring

lemma binom_sum (a : ℝ) {x : ℝ} (hx : x ∈ Ico (0:ℝ) 1) :
    hg a 1 1 x = (1-x)^(-a) := by
  have h : hg a 1 1 x = pref (-1) (-a) x := by
    refine gaussEq_unique (a := a) (b := 1) (f := hg a 1 1)
      (g := pref (-1) (-a)) zero_lt_one ?_ ?_ ?_ ?_ ?_ hx
    · intro y hy
      exact hg_analytic _ _ _ (by rw [abs_of_nonneg hy.1]; exact hy.2)
    · intro y hy
      exact analyticPower (analyticAt_const.add (analyticAt_const.mul analyticAt_id))
        (show 0 < 1+(-1)*y by linarith [hy.2]) _
    · filter_upwards [continuousAt_id.abs.eventually (gt_mem_nhds (show |(0:ℝ)| < 1 by norm_num))]
        with y hy
      exact hg_eq zero_lt_one hy
    · filter_upwards [gt_mem_nhds (zero_lt_one : (0:ℝ) < 1)] with y hy
      exact binom_ode a hy
    · simp [hg_zero, pref]
  simpa [pref, sub_eq_add_neg] using h

lemma wt_shift {u : ℝ} (hu : u ∈ Ioo (0:ℝ) 1) (b c : ℝ) (n : ℕ) :
    wt (b+n) c u = wt b c u * u^n := by
  unfold wt
  rw [show b+(n:ℝ)-1 = b-1+n by ring, Real.rpow_add hu.1, rpow_natCast]
  ring

lemma beta_shift {b c : ℝ} (hb : 0 < b) (hc : 0 < c) (n : ℕ) :
    beta (b+n) c = beta b c * (poch b n / poch (b+c) n) := by
  have h1 := Gamma_pos_of_pos hb
  have h2 := Gamma_pos_of_pos (add_pos hb hc)
  have h3 := Gamma_pos_of_pos (show 0 < b+c+n by positivity)
  unfold beta
  rw [poch_eq hb, poch_eq (add_pos hb hc), show b+(n:ℝ)+c = b+c+n by ring]
  field_simp

lemma wt_pos {x : ℝ} (hx : x ∈ Ioo (0:ℝ) 1) (p q : ℝ) : 0 < wt p q x :=
  mul_pos (rpow_pos_of_pos hx.1 _) (rpow_pos_of_pos (sub_pos.mpr hx.2) _)

lemma unit_ae : ∀ᵐ x ∂unitVol, x ∈ Ioo (0:ℝ) 1 := ae_restrict_mem measurableSet_Ioo

def eulerTerm (a b c z : ℝ) (n : ℕ) (u : ℝ) :=
  (hcfs a 1 1 n * z^n) * wt (b+n) c u

lemma eulerTerm_int {b c : ℝ} (hb : 0 < b) (hc : 0 < c) (a z : ℝ) (n : ℕ) :
    (∫ u, eulerTerm a b c z n u ∂unitVol) = beta b c * (hcfs a b (b+c) n * z^n) := by
  unfold unitVol eulerTerm
  rw [integral_const_mul, wt_int (by positivity : 0 < b+n) hc, beta_shift hb hc]
  have h1 := poch_pos zero_lt_one n
  have h2 := poch_pos (add_pos hb hc) n
  have h3 : 0 < (n.factorial:ℝ) := by positivity
  unfold hcfs
  field_simp

lemma euler_hg {a b c z : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (hz : z ∈ Ico (0:ℝ) 1) :
    (∫ u, wt b c u * (1-z*u)^(-a) ∂unitVol) = beta b c * hg a b (b+c) z := by
  have hi (n : ℕ) : Integrable (eulerTerm a b c z n) unitVol := by
    have hw : Integrable (wt (b+n) c) unitVol :=
      (wt_integrable (by positivity) hc).mono_set Ioo_subset_Icc_self
    exact hw.const_mul _
  have ht : Summable (fun n => ∫ u, ‖eulerTerm a b c z n u‖ ∂unitVol) := by
    have hz' : |z| < 1 := by rw [abs_of_nonneg hz.1]; exact hz.2
    refine (((hcfs_regular a b (b+c)).summable hz').mul_left (beta b c)).congr ?_
    intro n
    rw [← eulerTerm_int hb hc]
    apply integral_congr_ae
    filter_upwards [unit_ae] with y hy
    symm
    apply Real.norm_of_nonneg
    have hp := poch_pos ha n
    have h1 := poch_pos zero_lt_one n
    have he := hz.1
    have hw := wt_pos hy (b+n) c
    unfold eulerTerm hcfs
    positivity
  change _ = beta b c * ∑' n, hcfs a b (b+c) n * z^n
  rw [← tsum_mul_left]
  simp_rw [← eulerTerm_int hb hc]
  rw [integral_tsum_of_summable_integral_norm hi ht]
  apply integral_congr_ae
  filter_upwards [unit_ae] with y hy
  have hy' : z*y ∈ Ico (0:ℝ) 1 := ⟨mul_nonneg hz.1 hy.1.le,
    (mul_le_of_le_one_right hz.1 hy.2.le).trans_lt hz.2⟩
  rw [← binom_sum a hy', hg, series, ← tsum_mul_left]
  apply tsum_congr
  intro n
  rw [eulerTerm, wt_shift hy, mul_pow]
  ring

def avg (p q : ℝ) (f : ℝ → ℝ) := (∫ u, wt p q u * f u ∂unitVol) / beta p q

lemma avg_congr (p q : ℝ) {f g : ℝ → ℝ} (h : ∀ u ∈ Ioo (0:ℝ) 1, f u = g u) :
    avg p q f = avg p q g := by
  unfold avg unitVol
  congr 1
  exact setIntegral_congr_fun measurableSet_Ioo (fun u hu => congrArg (wt p q u * ·) (h u hu))

lemma avg_mul (p q k : ℝ) (f : ℝ → ℝ) :
    avg p q (fun u => k * f u) = k * avg p q f := by
  simp only [avg, mul_left_comm (wt p q _) k, integral_const_mul, mul_div_assoc]

lemma avg_flip (p q : ℝ) (f : ℝ → ℝ) :
    avg p q f = avg q p (fun u => f (1-u)) := by
  have he : beta p q = beta q p := by unfold beta; rw [mul_comm, add_comm]
  unfold avg unitVol
  rw [he]
  congr 1
  have h := intervalIntegral.integral_comp_sub_left (a := (0:ℝ)) (b := 1)
    (fun u => wt p q u * f u) 1
  simp only [sub_self, sub_zero, intervalIntegral.integral_of_le zero_le_one,
    integral_Ioc_eq_integral_Ioo, wt, sub_sub_cancel] at h
  unfold wt
  rw [← h]
  apply setIntegral_congr_fun measurableSet_Ioo
  intro u _
  ring

lemma hg_symm (a b c x : ℝ) : hg a b c x = hg b a c x := by
  unfold hg series
  exact tsum_congr (fun n => by simp only [hcfs, mul_comm (poch a n) (poch b n)])

lemma hg_avg {a b c z : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (hz : z ∈ Ico (0:ℝ) 1) :
    hg a b (b+c) z = avg b c (fun u => (1-z*u)^(-a)) := by
  unfold avg
  rw [euler_hg ha hb hc hz, mul_div_cancel_left₀ _ (beta_pos hb hc).ne']

lemma hg_avg_scaled {a b c z K : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (hz : z ∈ Ico (0:ℝ) 1) (hk : 0 < K) :
    hg b a (b+c) z = K^a * avg c b (fun u => (K*(1-z)+K*z*u)^(-a)) := by
  rw [hg_symm, hg_avg ha hb hc hz, avg_flip, ← avg_mul]
  apply avg_congr
  intro u hu
  have h : 0 < 1-(1-u)*z := by nlinarith [hz.2,mul_nonneg hu.1.le hz.1]
  rw [show K*(1-z)+K*z*u = K*(1-z*(1-u)) by ring, mul_comm z (1-u),
    mul_rpow hk.le h.le, ← mul_assoc, ← Real.rpow_add hk, add_neg_cancel, rpow_zero, one_mul]

def hcoef (a : ℝ) (n : ℕ) := a/(a+n)*hcfs (-a) (2*a) (3*a+1) n

lemma hcoef_reg {a : ℝ} (ha : 0 < a) : regular (hcoef a) := by
  obtain ⟨r,hr,he⟩ := hcfs_regular (-a) (2*a) (3*a+1)
  refine ⟨fun n => ((a+n)/(a+1+n))*r n, ?_, ?_⟩
  · have h := tendsto_add_mul_div_add_mul_atTop_nhds a (a+1) 1 (one_ne_zero : (1:ℝ) ≠ 0)
    simpa using h.mul hr
  · intro n
    unfold hcoef
    rw [he, Nat.cast_succ, show a+((n:ℝ)+1) = a+1+n by ring]
    field_simp

lemma hcoef_eq {a : ℝ} (ha : 0 < a) (n : ℕ) :
    poch a n / poch (a+1) n = a / (a+n) := by
  rw [poch_eq ha, poch_eq (by positivity), show a+1+(n:ℝ) = a+n+1 by ring,
    Gamma_add_one (by positivity : a+(n:ℝ) ≠ 0), Gamma_add_one ha.ne']
  have g := Gamma_pos_of_pos ha
  have g' := Gamma_pos_of_pos (show 0 < a+n by positivity)
  field_simp

lemma hpf_eq {a : ℝ} (ha : 0 < a) (q : ℝ) :
    pFq [-a,a,2*a] [a+1,3*a+1] q = series (hcoef a) q := by
  unfold pFq series
  apply tsum_congr
  intro n
  rw [hcoef, ← hcoef_eq ha]
  simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one,
    hcfs, poch, div_eq_mul_inv, mul_inv_rev]
  ring

lemma hcoef_hg {a q : ℝ} (ha : 0 < a) (hq : |q| < 1) :
    a * series (hcoef a) q + q * series (diffC (hcoef a)) q =
    a * hg (-a) (2*a) (3*a+1) q := by
  have h := hcoef_reg ha
  apply (((h.hasSum hq).mul_left a).add (h.hasSum_n hq)).unique
  convert! ((hcfs_regular (-a) (2*a) (3*a+1)).hasSum hq).mul_left a using 1
  ext n
  unfold hcoef
  field_simp
  <;> ring

lemma gauss_hg {m : ℕ} (hm : 0 < m) {q : ℝ} (hq : q ∈ Ioo (0:ℝ) 1) :
    gauss m (1-1/q) = q^m * hg m m ((m:ℝ)+m) (1-q) := by
  have hp : (0:ℝ) < m := by exact_mod_cast hm
  have hq' : 1-q ∈ Ico (0:ℝ) 1 := ⟨by linarith [hq.2],by linarith [hq.1]⟩
  rw [hg_avg hp hp hp hq', avg_flip, ← avg_mul]
  unfold gauss avg unitVol
  rw [intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo]
  have he : Gamma (2*(m:ℝ)) / Gamma (m:ℝ)^2 = (beta m m)⁻¹ := by
    simp [beta, two_mul, sq]
  rw [he, div_eq_inv_mul _ (beta m m)]
  congr 1
  apply setIntegral_congr_fun measurableSet_Ioo
  intro u hu
  have hq0 := hq.1
  have he' : 1-(1-1/q)*u = (1-(1-q)*(1-u))/q := by field_simp; ring
  have hn : (m:ℝ)-1 = ((m-1:ℕ):ℝ) := by rw [Nat.cast_sub hm,Nat.cast_one]
  dsimp only [wt]
  rw [hn, rpow_natCast, rpow_natCast, Real.rpow_neg (by
    nlinarith [mul_pos hq0 (sub_pos.mpr hu.2), hu.1] : 0 ≤ 1-(1-q)*(1-u)),
    rpow_natCast, he', div_pow]
  simp only [div_eq_mul_inv, mul_inv_rev, inv_inv]

def sh (t : ℝ) := (1-t^2)/(2*t)
def ch (t : ℝ) := (1+t^2)/(2*t)
def Y (t : ℝ) := (sh t)^2

lemma sh_pos {t : ℝ} (ht : t ∈ Ioo (0:ℝ) 1) : 0 < sh t :=
  div_pos (by nlinarith [ht.1, ht.2]) (mul_pos (by norm_num) ht.1)

lemma ch_pos {t : ℝ} (ht : 0 < t) : 0 < ch t := by unfold ch; positivity

lemma ch_sq {t : ℝ} (ht : 0 < t) : 1+Y t = (ch t)^2 := by
  unfold Y sh ch
  field_simp
  ring

lemma sq_mem {t : ℝ} (ht : t ∈ Ioo (0:ℝ) 1) : t^2 ∈ Ioo (0:ℝ) 1 :=
  ⟨pow_pos ht.1 _, by nlinarith [ht.1, ht.2]⟩

lemma Y_pos {t : ℝ} (ht : t ∈ Ioo (0:ℝ) 1) : 0 < Y t := pow_pos (sh_pos ht) _

lemma ch_power {t : ℝ} (ht : 0 < t) (m : ℕ) :
    (1+Y t)^((m:ℝ)/2+1/2) = ch t ^ m * ch t := by
  rw [ch_sq ht, ← Real.rpow_natCast (ch t) 2, ← Real.rpow_mul (ch_pos ht).le]
  rw [show ((2:ℕ):ℝ)*((m:ℝ)/2+1/2) = (m:ℝ)+1 by push_cast; ring,
    rpow_add (ch_pos ht), rpow_one, rpow_natCast]

lemma quadH_Y {t : ℝ} (ht : 0 < t) : quadH (t^2) = 1/(1+Y t) := by
  rw [ch_sq ht]
  unfold quadH ch
  field_simp
  <;> norm_num

lemma quadG_Y {t : ℝ} (ht : 0 < t) : quadG (1-t^2) = Y t/(1+Y t) := by
  rw [ch_sq ht]
  unfold quadG Y sh ch
  rw [show (2:ℝ)-(1-t^2) = 1+t^2 by ring]
  field_simp

def H (a t : ℝ) := t^(2*a) * series (hcoef a) (t^2)

lemma H_deriv {a t : ℝ} (ha : 0 < a) (ht : t ∈ Ioo (0:ℝ) 1) :
    HasDerivAt (H a) (2*a*t^(2*a-1)*hg (-a) (2*a) (3*a+1) (t^2)) t := by
  have h1 := sq_mem ht
  have h2 : |t^2| < 1 := by rw [abs_of_pos h1.1]; exact h1.2
  have h3 := (Real.hasDerivAt_rpow_const (p := 2*a) (Or.inl ht.1.ne')).mul
    (((hcoef_reg ha).deriv h2).comp (h := fun y : ℝ => y^2) t (hasDerivAt_pow 2 t))
  convert! h3 using 1
  simp only [Function.comp_apply, Nat.cast_ofNat, Nat.reduceSub, pow_one]
  rw [rpow_sub_one ht.1.ne']
  have ht0 := ht.1
  linear_combination (norm := (field_simp; ring)) -(2*t^(2*a)/t) * hcoef_hg ha h2

def G (b y : ℝ) := avg (b+1/2) b (fun v => (1+y*v)^(-(b+1/2)))
def J (a y : ℝ) := avg (2*a+1) a (fun v => (y+v)^(-(a+1/2)))

lemma hg_G {b t : ℝ} (hb : 0 < b) (ht : t ∈ Ioo (0:ℝ) 1) :
    hg b (b+1/2) (2*b+1/2) (quadG (1-t^2)) = (1+Y t)^(b+1/2) * G b (Y t) := by
  have hy := Y_pos ht
  have hz : Y t/(1+Y t) ∈ Ico (0:ℝ) 1 :=
    ⟨by positivity, (div_lt_one (by positivity)).mpr (by linarith)⟩
  rw [quadG_Y ht.1, show 2*b+1/2 = b+(b+1/2) by ring,
    hg_avg_scaled (by positivity) hb (by positivity) hz (by positivity : 0 < 1+Y t),
    show (1+Y t)*(1-Y t/(1+Y t)) = 1 by field_simp; ring,
    mul_div_cancel₀ _ (by positivity : 1+Y t ≠ 0)]
  rfl

lemma hg_J {a t : ℝ} (ha : 0 < a) (ht : t ∈ Ioo (0:ℝ) 1) :
    hg a (a+1/2) (3*a+1) (quadH (t^2)) = (1+Y t)^(a+1/2) * J a (Y t) := by
  have hy := Y_pos ht
  have hz : 1/(1+Y t) ∈ Ico (0:ℝ) 1 :=
    ⟨by positivity, (div_lt_one (by positivity)).mpr (by linarith)⟩
  rw [quadH_Y ht.1, show 3*a+1 = a+(2*a+1) by ring,
    hg_avg_scaled (by positivity) ha (by positivity) hz (by positivity : 0 < 1+Y t),
    show (1+Y t)*(1-1/(1+Y t)) = Y t by field_simp; ring,
    mul_div_cancel₀ _ (by positivity : 1+Y t ≠ 0)]
  simp only [one_mul, J]

lemma gauss_G {m : ℕ} (hm : 0 < m) {t : ℝ} (ht : t ∈ Ioo (0:ℝ) 1) :
    gauss m (1-1/t^2) = t^m * ch t * G ((m:ℝ)/2) (Y t) := by
  have ht0 := ht.1
  have hp : 0 < (m:ℝ)/2 := by positivity
  have hq := sq_mem ht
  have h := quadG_identity hp
    (show 1-t^2 ∈ Ico (0:ℝ) 1 from ⟨by linarith [hq.2], by linarith [hq.1]⟩)
  rw [hg_G hp ht, ch_power ht0 m,
    show 2*((m:ℝ)/2) = m by ring, show 4*((m:ℝ)/2) = (m:ℝ)+m by ring] at h
  rw [gauss_hg hm hq, h]
  unfold pref
  rw [show 1+(-1/2)*(1-t^2) = t*ch t by unfold ch; field_simp; ring,
    show -2*((m:ℝ)/2) = -(m:ℝ) by ring, rpow_neg (mul_pos ht0 (ch_pos ht0)).le,
    rpow_natCast, mul_pow, pow_two, mul_pow]
  have hch := ch_pos ht0
  field_simp

lemma H_J {d : ℕ} (hd : 0 < d) {t : ℝ} (ht : t ∈ Ioo (0:ℝ) 1) :
    HasDerivAt (H ((d:ℝ)/2)) ((d:ℝ)/2^d * (ch t/t) * J ((d:ℝ)/2) (Y t)) t := by
  have ht0 := ht.1
  have ha : 0 < (d:ℝ)/2 := by positivity
  have h := H_deriv ha ht
  have he := quadH_identity (a := (d:ℝ)/2) (by positivity : 0 < 3*((d:ℝ)/2)+1)
    (Ioo_subset_Ico_self (sq_mem ht))
  rw [hg_J ha ht, ch_power ht0 d,
    show 2*((d:ℝ)/2)+1-(3*((d:ℝ)/2)+1) = -((d:ℝ)/2) by ring] at he
  rw [hg_symm, he, show 2*((d:ℝ)/2) = d by ring, rpow_sub_one ht0.ne', rpow_natCast] at h
  unfold pref at h
  rw [one_mul, show -2*((d:ℝ)/2) = -(d:ℝ) by ring, rpow_neg (by positivity),
    rpow_natCast, show 1+t^2 = 2*t*ch t by unfold ch; field_simp, mul_pow, mul_pow] at h
  convert! h using 1
  have hch := ch_pos ht0
  field_simp
  <;> ring

def jac (t : ℝ) := 2*sh t*(ch t/t)

lemma Y_deriv {t : ℝ} (ht : 0 < t) : HasDerivAt Y (-jac t) t := by
  have h := hasDerivAt_id' t
  have h1 : HasDerivAt sh (-(ch t/t)) t := by
    convert! (((h.pow 2).const_sub 1).div (h.const_mul 2) (by positivity)) using 1
    unfold ch
    norm_num
    field_simp
    <;> ring
  convert! h1.pow 2 using 1
  unfold jac
  norm_num
  <;> ring

lemma jac_pos {t : ℝ} (ht : t ∈ Ioo (0:ℝ) 1) : 0 < jac t :=
  mul_pos (mul_pos (by norm_num) (sh_pos ht)) (div_pos (ch_pos ht.1) ht.1)

lemma Y_anti : StrictAntiOn Y (Ioo (0:ℝ) 1) := by
  intro t ht u hu htu
  have he : sh u < sh t := by
    unfold sh
    apply (div_lt_div_iff₀ (by linarith [hu.1]) (by linarith [ht.1])).mpr
    nlinarith [mul_pos (mul_pos ht.1 hu.1) (sub_pos.mpr htu)]
  exact pow_lt_pow_left₀ he (sh_pos hu).le (by decide : (2:ℕ) ≠ 0)

lemma Y_onto : Y '' (Ioo (0:ℝ) 1) = Ioi 0 := by
  ext y
  constructor
  · rintro ⟨t,ht,rfl⟩
    exact Y_pos ht
  intro hy
  change 0 < y at hy
  have h1 := Real.sq_sqrt hy.le
  have h2 := Real.sq_sqrt (show 0 ≤ 1+y by positivity)
  have h3 := Real.sqrt_pos_of_pos hy
  have h4 := Real.sqrt_pos_of_pos (show 0 < 1+y by positivity)
  have h5 : 0 < sqrt (1+y)-sqrt y := by nlinarith
  have h6 : sqrt (1+y)-sqrt y < 1 := by nlinarith
  refine ⟨sqrt (1+y)-sqrt y, ⟨h5,h6⟩, ?_⟩
  have e : sh (sqrt (1+y)-sqrt y) = sqrt y := by
    unfold sh
    apply (div_eq_iff (by positivity)).mpr
    nlinarith
  rw [Y, e, h1]

lemma Y_subst {s : Set ℝ} (hs : MeasurableSet s) (hs' : s ⊆ Ioo (0:ℝ) 1)
    (f : ℝ → ℝ) :
    (∫ y in Y '' s, f y) = ∫ t in s, jac t * f (Y t) := by
  rw [integral_image_eq_integral_abs_deriv_smul hs
    (fun t ht => (Y_deriv (hs' ht).1).hasDerivWithinAt) (Y_anti.injOn.mono hs')]
  apply setIntegral_congr_fun hs
  intro t ht
  dsimp only
  rw [abs_neg, abs_of_pos (jac_pos (hs' ht)), smul_eq_mul]

lemma Y_onto' {t : ℝ} (ht : t ∈ Ioo (0:ℝ) 1) :
    Y '' (Ioo (0:ℝ) t) = Ioi (Y t) := by
  ext y
  constructor
  · rintro ⟨u,hu,rfl⟩
    exact Y_anti ⟨hu.1,hu.2.trans ht.2⟩ ht hu.2
  intro hy
  obtain ⟨u,hu,rfl⟩ : y ∈ Y '' (Ioo (0:ℝ) 1) := by
    rw [Y_onto]
    exact lt_trans (Y_pos ht) hy
  refine ⟨u,⟨hu.1,?_⟩,rfl⟩
  exact lt_of_not_ge (fun h => (not_le.mpr hy) (Y_anti.antitoneOn ht hu h))

def Jtail (a y : ℝ) := ∫ x in Ioi y, (x^((1:ℝ)/2))⁻¹ * J a x

lemma H_tail {d : ℕ} (hd : 0 < d) {t : ℝ} (ht : t ∈ Ioo (0:ℝ) 1) :
    H ((d:ℝ)/2) t = ((d:ℝ)/2/2^d) * Jtail ((d:ℝ)/2) (Y t) := by
  let a := (d:ℝ)/2
  have ha : 0 < a := by unfold a; positivity
  have ht' : Ioo (0:ℝ) t ⊆ Ioo (0:ℝ) 1 := Ioo_subset_Ioo le_rfl ht.2.le
  have hq (u : ℝ) (hu : u ∈ Icc (0:ℝ) t) : |u^2| < 1 := by
    rw [abs_of_nonneg (sq_nonneg _)]
    nlinarith [hu.1, hu.2, ht.2]
  have hcont : ContinuousOn (H a) (Icc 0 t) := by
    apply (continuous_id.rpow_const (fun _ => Or.inr (show 0 ≤ 2*a by positivity))).continuousOn.mul
    intro u hu
    exact (((hcoef_reg ha).analytic (hq u hu)).continuousAt.comp
      (f := fun v : ℝ => v^2) (by fun_prop)).continuousWithinAt
  have hc : ContinuousOn (fun u : ℝ => 2*a*u^(2*a-1)*hg (-a) (2*a) (3*a+1) (u^2))
      (Icc 0 t) := by
    have he : 0 ≤ 2*a-1 := by
      have hd' : (1:ℝ) ≤ d := by exact_mod_cast (show 1 ≤ d from hd)
      unfold a
      linarith
    apply (continuous_const.mul (continuous_id.rpow_const (fun _ => Or.inr he))).continuousOn.mul
    intro u hu
    exact ((hg_analytic _ _ _ (hq u hu)).continuousAt.comp
      (f := fun v : ℝ => v^2) (by fun_prop)).continuousWithinAt
  have hi := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht.1.le hcont
    (fun u hu => H_deriv ha (ht' hu))
    ((intervalIntegrable_iff_integrableOn_Icc_of_le ht.1.le).mpr hc.integrableOn_Icc)
  rw [intervalIntegral.integral_of_le ht.1.le, integral_Ioc_eq_integral_Ioo,
    show H a 0 = 0 by simp [H, Real.zero_rpow (by positivity : 2*a ≠ 0)], sub_zero] at hi
  change H a t = _
  rw [← hi, Jtail, ← Y_onto' ht, Y_subst measurableSet_Ioo ht', ← integral_const_mul]
  apply setIntegral_congr_fun measurableSet_Ioo
  intro u hu
  have hup := ht' hu
  have he := (H_deriv ha hup).unique (H_J hd hup)
  dsimp only
  rw [he, jac, Y, ← Real.sqrt_eq_rpow, Real.sqrt_sq (sh_pos hup).le]
  have hsh := sh_pos hup
  field_simp
  <;> ring

lemma sh_power {t : ℝ} (ht : t ∈ Ioo (0:ℝ) 1) (d : ℕ) :
    (Y t)^((d:ℝ)/2-1/2) = sh t ^ d / sh t := by
  rw [Y, ← Real.rpow_natCast (sh t) 2, ← Real.rpow_mul (sh_pos ht).le,
    show ((2:ℕ):ℝ)*((d:ℝ)/2-1/2) = (d:ℝ)-1 by push_cast; ring,
    rpow_sub_one (sh_pos ht).ne', rpow_natCast]

lemma pf_H {d : ℕ} (hd : 0 < d) {t : ℝ} (ht : 0 < t) :
    pFq [-(d:ℝ)/2,(d:ℝ)/2,d] [(d:ℝ)/2+1,3*(d:ℝ)/2+1] (t^2) =
      H ((d:ℝ)/2) t / t^d := by
  have h := hpf_eq (show 0 < (d:ℝ)/2 by positivity) (t^2)
  unfold H
  rw [show 2*((d:ℝ)/2) = d by ring, rpow_natCast, mul_div_cancel_left₀ _ (by positivity)]
  rw [show 2*((d:ℝ)/2) = d by ring, ← neg_div,
    show 3*((d:ℝ)/2) = 3*(d:ℝ)/2 by ring] at h
  exact h

def comparison (a : ℝ) :=
  ∫ y in Ioi (0:ℝ), y^(a-1/2) * G (3*a+1) y * Jtail a y

set_option maxHeartbeats 800000 in
lemma w_point {d : ℕ} (hd : 0 < d) {t : ℝ} (ht : t ∈ Ioo (0:ℝ) 1) :
    w t d = ((-1:ℝ)^d * ((d:ℝ)/2)/2) *
      (jac t * (Y t ^ ((d:ℝ)/2-1/2) * G (3*((d:ℝ)/2)+1) (Y t) * Jtail ((d:ℝ)/2) (Y t))) := by
  have ht0 := ht.1
  have hsh := sh_pos ht
  have he : t ^ (-(3*((d:ℤ)+1))) = (t^(3*d+3))⁻¹ := by
    rw [zpow_neg, show 3*((d:ℤ)+1) = ((3*d+3:ℕ):ℤ) by push_cast; ring, zpow_natCast]
  simp only [w]
  rw [he, gauss_G (show 0 < 3*d+2 by omega) ht, pf_H hd ht0, H_tail hd ht, sh_power ht,
    show ((3*d+2:ℕ):ℝ)/2 = 3*((d:ℝ)/2)+1 by push_cast; ring,
    show t^2-1 = -1*(2*t*sh t) by unfold sh; field_simp; ring,
    mul_pow, mul_pow, mul_pow, show 3*d+3 = 3*d+2+1 by omega, pow_succ, jac]
  field_simp
  <;> ring

lemma w_integral {d : ℕ} (hd : 0 < d) :
    (∫ t in (0:ℝ)..1, w t d) =
      ((-1:ℝ)^d * ((d:ℝ)/2)/2) * comparison ((d:ℝ)/2) := by
  rw [intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo,
    comparison, ← Y_onto, Y_subst measurableSet_Ioo (Subset.refl _), ← integral_const_mul]
  exact setIntegral_congr_fun measurableSet_Ioo (fun t ht => w_point hd ht)

lemma wt_unit {p q : ℝ} (hp : 0 < p) (hq : 0 < q) :
    Integrable (wt p q) unitVol := (wt_integrable hp hq).mono_set Ioo_subset_Icc_self

lemma wt_odds {u : ℝ} (hu : u ∈ Ioo (0:ℝ) 1) (a b : ℝ) :
    wt (a+1) (b-1) u = wt a b u * (u/(1-u)) := by
  have h1 := hu.1
  have h2 := sub_pos.mpr hu.2
  unfold wt
  rw [add_sub_cancel_right, rpow_sub_one h1.ne', rpow_sub_one h2.ne' (b-1)]
  field_simp

lemma int_weight {d b e c : ℝ} (hd : 0 < d) (hb : 0 < b) (he : 0 < e) (hc : 0 < c) :
    (∫ z : ℝ × ℝ, wt d b z.1 * wt e c z.2 ∂unitVol.prod unitVol) = beta d b * beta e c := by
  rw [integral_prod_mul, unitVol, wt_int hd hb, wt_int he hc]

lemma mass_bound {h d b e c : ℝ} (hh : 1 ≤ h)
    (hd : 0 < d) (hb : 1 < b) (he : 0 < e) (hc : 1 < c) :
    |normB (1/2) h d b e c - mass (1/2) h d b e c| ≤
      beta (d+1) (b-1) * beta e c + beta d b * beta (e+1) (c-1) := by
  have hb' : 0 < b := by linarith
  have hc' : 0 < c := by linarith
  have hi := kernel_int (by norm_num : (0:ℝ) < 1/2) (show 0 < h by linarith) hd hb' he hc'
  have h0 := ((wt_unit hd hb').mul_prod (wt_unit he hc')).const_mul (beta (1/2) h)
  have h1 := (wt_unit (by positivity : 0 < d+1) (sub_pos.mpr hb)).mul_prod (wt_unit he hc')
  have h2 := (wt_unit hd hb').mul_prod (wt_unit (by positivity : 0 < e+1) (sub_pos.mpr hc))
  have h3 : mass (1/2) h d b e c = ∫ z, Function.uncurry (kernel (1/2) h d b e c) z
      ∂unitVol.prod unitVol := by
    rw [mass_eq, integral_prod _ hi]
    rfl
  rw [h3, normB, mul_assoc, ← int_weight hd hb' he hc', ← integral_const_mul,
    ← int_weight (by positivity : 0 < d+1) (sub_pos.mpr hb) he hc',
    ← int_weight hd hb' (by positivity : 0 < e+1) (sub_pos.mpr hc),
    ← integral_add h1 h2, ← integral_sub h0 hi, ← Real.norm_eq_abs]
  refine (norm_integral_le_integral_norm _).trans (integral_mono_ae (h0.sub hi).norm (h1.add h2) ?_)
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae unit_ae,
    Measure.quasiMeasurePreserving_snd.ae unit_ae] with z hu hv
  simp only [Real.norm_eq_abs, Function.uncurry, kernel, wt_odds hu d b, wt_odds hv e c]
  have hp := mul_pos (wt_pos hu d b) (wt_pos hv e c)
  rw [mul_comm (beta _ _), ← mul_sub, abs_mul, abs_of_pos hp]
  exact (mul_le_mul_of_nonneg_left (tail_odds hh hu hv) hp.le).trans_eq (by ring)

lemma prob_bound {h d b e c : ℝ} (hh : 1 ≤ h)
    (hd : 0 < d) (hb : 1 < b) (he : 0 < e) (hc : 1 < c) :
    |1-prob (1/2) h d b e c| ≤ (d/(b-1)+e/(c-1)) / beta (1/2) h := by
  have hb' : 0 < b := by linarith
  have hc' : 0 < c := by linarith
  have h' : 0 < h := by linarith
  have hn := norm_pos (by norm_num : (0:ℝ) < 1/2) h' hd hb' he hc'
  unfold prob
  rw [show 1-mass (1/2) h d b e c / normB (1/2) h d b e c =
        (normB (1/2) h d b e c - mass (1/2) h d b e c) / normB (1/2) h d b e c by
        rw [sub_div, div_self hn.ne'], abs_div, abs_of_pos hn]
  refine (div_le_div_of_nonneg_right (mass_bound hh hd hb he hc) hn.le).trans_eq ?_
  rw [beta_odds hd hb, beta_odds he hc, normB]
  have h1 := beta_pos hd hb'
  have h2 := beta_pos he hc'
  have h3 := beta_pos (show (0:ℝ) < 1/2 by norm_num) h'
  field_simp
  <;> ring

lemma cumulative_bound {x : ℝ} (hx : 1/2 ≤ x) (n : ℕ) :
    |1-cumulative x n| ≤
      (7*x+7*(x+1/2))/(sqrt (growth (5*x+3/2))*sqrt (5*x+3/2+2*(n:ℝ)-1/2)) := by
  have hp : 0 < x := by linarith
  have hn : 0 ≤ (n:ℝ) := by positivity
  let h := 5*x+3/2+2*(n:ℝ)
  have hh : 1 ≤ h := by unfold h; linarith
  have h0 : 0 < h-1/2 := by linarith
  have h1 := beta_pos (by norm_num : (0:ℝ)<1/2) (show 0 < h by linarith)
  have h2 := beta_pos (by norm_num : (0:ℝ)<1/2) (show 0 < 5*x+3/2 by positivity)
  have h3 : 0 < growth (5*x+3/2) := by
    unfold growth
    exact mul_pos (by linarith) (sq_pos_of_pos h2)
  have he : sqrt (growth (5*x+3/2))*sqrt (h-1/2) ≤ (h-1/2)*beta (1/2) h := by
    apply le_of_sq_le_sq _ (mul_pos h0 h1).le
    rw [mul_pow, Real.sq_sqrt h3.le, Real.sq_sqrt h0.le]
    have hg : growth (5*x+3/2) ≤ growth h := growth_lower (by positivity) n
    refine (mul_le_mul_of_nonneg_right hg h0.le).trans_eq ?_
    unfold growth
    ring
  refine (prob_bound hh hp (by linarith : 1 < x+1+(n:ℝ))
    (show 0 < x+1/2 by positivity) (by linarith : 1 < 2*x+1+(n:ℝ))).trans ?_
  refine le_trans ?_ (div_le_div_of_nonneg_left (by positivity : 0 ≤ 7*x+7*(x+1/2))
    (by positivity : 0 < sqrt (growth (5*x+3/2))*sqrt (h-1/2)) he)
  rw [← div_div, div_le_div_iff_of_pos_right h1, add_div (7*x)]
  apply add_le_add
  · rw [div_le_div_iff₀ (by linarith) h0]
    apply le_trans (mul_le_mul_of_nonneg_left (show h-1/2 ≤ 7*(x+1+(n:ℝ)-1) by unfold h; linarith) hp.le)
    exact le_of_eq (by ring)
  · rw [div_le_div_iff₀ (by linarith) h0]
    apply le_trans (mul_le_mul_of_nonneg_left
      (show h-1/2 ≤ 7*(2*x+1+(n:ℝ)-1) by unfold h; linarith) (by positivity))
    exact le_of_eq (by ring)

lemma cumulative_limit {x : ℝ} (hx : 1/2 ≤ x) :
    Tendsto (fun n : ℕ => cumulative x n) atTop (nhds 1) := by
  have hp : 0 < x := by linarith
  have h2 := beta_pos (by norm_num : (0:ℝ)<1/2) (show 0 < 5*x+3/2 by positivity)
  have h3 : 0 < growth (5*x+3/2) := by
    unfold growth
    exact mul_pos (by linarith) (sq_pos_of_pos h2)
  have h4 : Tendsto (fun n : ℕ => 5*x+3/2+2*(n:ℝ)-1/2) atTop atTop :=
    tendsto_atTop_mono (f := fun n : ℕ => (n:ℝ)) (fun n => by
      have h := Nat.cast_nonneg (α := ℝ) n
      linarith) tendsto_natCast_atTop_atTop
  have h5 := (Real.tendsto_sqrt_atTop.comp h4).const_mul_atTop (Real.sqrt_pos_of_pos h3)
  have h6 := (tendsto_const_nhds (x := 7*x+7*(x+1/2))).div_atTop h5
  rw [tendsto_iff_dist_tendsto_zero]
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h6 (fun n => dist_nonneg) ?_
  intro n
  dsimp only
  rw [Real.dist_eq, abs_sub_comm]
  exact cumulative_bound hx n

def triGamma (a : ℝ) : Prop :=
  Gamma (a+1/2) * Gamma (a+5/6) * Gamma (a+7/6) =
    2*π*(3:ℝ)^(-3*a-1)*Gamma (3*a+3/2)

lemma triGamma_step {a : ℝ} (ha : 0 ≤ a) (h : triGamma a) : triGamma (a+1) := by
  unfold triGamma at *
  rw [show a+1+1/2 = a+1/2+1 by ring, show a+1+5/6 = a+5/6+1 by ring,
    show a+1+7/6 = a+7/6+1 by ring, show 3*(a+1)+3/2 = 3*a+3/2+1+1+1 by ring,
    show -3*(a+1)-1 = -3*a-1+(-((3:ℕ):ℝ)) by push_cast; ring,
    rpow_add (by norm_num : (0:ℝ)<3), rpow_neg (by norm_num : (0:ℝ)≤3), rpow_natCast,
    Gamma_add_one (by positivity : a+1/2 ≠ 0), Gamma_add_one (by positivity : a+5/6 ≠ 0),
    Gamma_add_one (by positivity : a+7/6 ≠ 0), Gamma_add_one (by positivity : 3*a+3/2+1+1 ≠ 0),
    Gamma_add_one (by positivity : 3*a+3/2+1 ≠ 0), Gamma_add_one (by positivity : 3*a+3/2 ≠ 0)]
  linear_combination (a+1/2)*(a+5/6)*(a+7/6)*h

lemma triGamma_zero : triGamma 0 := by
  have h := Gamma_mul_Gamma_one_sub (1/6)
  rw [show (1:ℝ)-1/6 = 5/6 by norm_num, show π*(1/6) = π/6 by ring, sin_pi_div_six] at h
  unfold triGamma
  rw [mul_zero, mul_zero, zero_sub, zero_add, zero_add, zero_add, zero_add,
    show (7:ℝ)/6 = 1/6+1 by norm_num, show (3:ℝ)/2 = 1/2+1 by norm_num,
    Gamma_add_one (by norm_num : (1:ℝ)/2 ≠ 0), Gamma_add_one (by norm_num : (1:ℝ)/6 ≠ 0),
    rpow_neg_one]
  linear_combination Gamma (1/2)/6*h

lemma triGamma_half : triGamma (1/2) := by
  have h := Gamma_mul_Gamma_one_sub (1/3)
  rw [show (1:ℝ)-1/3 = 2/3 by norm_num, show π*(1/3) = π/3 by ring, sin_pi_div_three] at h
  unfold triGamma
  rw [show (1:ℝ)/2+1/2 = 1 by norm_num, Gamma_one,
    show (1:ℝ)/2+5/6 = 1/3+1 by norm_num, show (1:ℝ)/2+7/6 = 2/3+1 by norm_num,
    show 3*((1:ℝ)/2)+3/2 = 2+1 by norm_num,
    Gamma_add_one (by norm_num : (1:ℝ)/3 ≠ 0), Gamma_add_one (by norm_num : (2:ℝ)/3 ≠ 0),
    Gamma_add_one (by norm_num : (2:ℝ) ≠ 0), Gamma_two,
    show -3*((1:ℝ)/2)-1 = -(((2:ℕ):ℝ)+1/2) by push_cast; ring,
    rpow_neg (by norm_num : (0:ℝ)≤3), rpow_add (by norm_num : (0:ℝ)<3),
    rpow_natCast, ← sqrt_eq_rpow]
  linear_combination (norm := (field_simp; ring)) (2/9)*h

lemma triGamma_nat (d : ℕ) : triGamma ((d:ℝ)/2) := by
  induction d using Nat.twoStepInduction with
  | zero => simpa using triGamma_zero
  | one => simpa using triGamma_half
  | more n ih _ =>
    rw [Nat.cast_add, Nat.cast_ofNat, show ((n:ℝ)+2)/2 = (n:ℝ)/2+1 by ring]
    exact triGamma_step (by positivity) ih

def leftNorm (a : ℝ) := beta (a+1/2) (2*a+1) * beta (2*a+1) (3*a+1) / beta (3*a+3/2) (3*a+1)
def rightNorm (a : ℝ) := beta (1/2) a * beta (a+1) a / beta (2*a+1) a

def factorCore (a : ℝ) :=
  sqrt π * Gamma (a+1)^2 * Gamma (3*a+1) * Gamma (6*a+5/2) /
    (2 * Gamma (3*a+3/2)^2 * Gamma (5*a+2))

set_option maxHeartbeats 1200000 in
lemma factor_norm {a : ℝ} (ha : 0 < a) :
    a/2 * (leftNorm a * rightNorm a) = factorCore a := by
  have h0 := Gamma_pos_of_pos ha
  have h1 := Gamma_pos_of_pos (show 0 < a+1/2 by positivity)
  have h2 := Gamma_pos_of_pos (show 0 < 2*a+1 by positivity)
  have h3 := Gamma_pos_of_pos (show 0 < 3*a+3/2 by positivity)
  have h4 := Gamma_pos_of_pos (show 0 < 3*a+1 by positivity)
  have h5 := Gamma_pos_of_pos (show 0 < 5*a+2 by positivity)
  have h6 := Gamma_pos_of_pos (show 0 < 6*a+5/2 by positivity)
  unfold leftNorm rightNorm beta factorCore
  rw [show a+1/2+(2*a+1) = 3*a+3/2 by ring, show 2*a+1+(3*a+1) = 5*a+2 by ring,
    show 3*a+3/2+(3*a+1) = 6*a+5/2 by ring, show 1/2+a = a+1/2 by ring,
    show a+1+a = 2*a+1 by ring, show 2*a+1+a = 3*a+1 by ring, Gamma_one_half_eq,
    Gamma_add_one ha.ne']
  field_simp

lemma dup_sol (s : ℝ) :
    Gamma (2*s) = Gamma s * Gamma (s+1/2) / ((2:ℝ)^(1-2*s)*sqrt π) := by
  rw [Gamma_mul_Gamma_add_half, mul_assoc, mul_div_cancel_right₀ _ (by positivity)]

set_option maxHeartbeats 3000000 in
lemma factor_algebra (d : ℕ) (a : ℝ) (ha : 0 < a) (hd : (d:ℝ) = 2*a)
    (ht : triGamma a) :
    regularizationDivisor d * (originalFactor d / replacementFactor d) =
      (-1:ℝ)^d * factorCore a := by
  have h1 := Gamma_pos_of_pos (show 0 < a+1/2 by positivity)
  have h2 := Gamma_pos_of_pos (show 0 < a+1 by positivity)
  have h3 := Gamma_pos_of_pos (show 0 < 3*a+3/2 by positivity)
  have h4 := Gamma_pos_of_pos (show 0 < 3*a+1 by positivity)
  have h5 := Gamma_pos_of_pos (show 0 < 5*a+2 by positivity)
  have h6 := Gamma_pos_of_pos (show 0 < 6*a+5/2 by positivity)
  have h7 := Gamma_pos_of_pos (show 0 < 6*a+2 by positivity)
  have h8 := Gamma_pos_of_pos (show 0 < a+5/6 by positivity)
  have h9 := Gamma_pos_of_pos (show 0 < a+7/6 by positivity)
  have h10 : 0 < sqrt π := by positivity
  have ht' : Gamma (a+7/6) = 2*π*(3:ℝ)^(-3*a-1)*Gamma (3*a+3/2) /
      (Gamma (a+1/2) * Gamma (a+5/6)) :=
    (eq_div_iff (mul_pos h1 h8).ne').mpr (by rw [mul_comm]; exact ht)
  have he : (-1:ℝ)^(d+1) = -1 / (-1:ℝ)^d := by
    rw [pow_succ, div_eq_mul_inv, ← inv_pow, inv_neg, inv_one, mul_comm]
  have hπ : π^(3/2:ℝ) = π*sqrt π := by
    rw [show (3:ℝ)/2 = 1+1/2 by norm_num, rpow_add Real.pi_pos, rpow_one, sqrt_eq_rpow]
  unfold regularizationDivisor originalFactor replacementFactor factorCore
  simp only [hd, show 2*a/2 = a by ring, show 3*(2*a)/2 = 3*a by ring,
    show 6*(2*a)+4 = 2*(6*a+2) by ring, show (2*a+1)/2 = a+1/2 by ring,
    show 3*(2*a)+2 = 6*a+2 by ring, show 3*(2*a+1)/2 = 3*a+3/2 by ring,
    show 5*(2*a)/2+2 = 5*a+2 by ring, he, hπ, ht']
  have e := dup_sol (a+1/2)
  rw [show 2*(a+1/2) = 2*a+1 by ring, show a+1/2+1/2 = a+1 by ring] at e
  rw [dup_sol (6*a+2), show 6*a+2+1/2 = 6*a+5/2 by ring, e,
    show -8*(2*a)-1 = (2-2*a)+(1-2*(6*a+2))+(1-(2*a+1)) by ring,
    rpow_add (by norm_num : (0:ℝ)<2), rpow_add (by norm_num : (0:ℝ)<2),
    show -9*(2*a)/2-3 = (-3*(2*a)-2)+(-3*a-1) by ring,
    rpow_add (by norm_num : (0:ℝ)<3)]
  field_simp
  <;> ring_nf
  <;> nlinarith [Real.sq_sqrt Real.pi_pos.le]

lemma factor_identity {d : ℕ} (hd : 0 < d) :
    regularizationDivisor d * (originalFactor d / replacementFactor d) =
    ((-1:ℝ)^d * ((d:ℝ)/2)/2) * (leftNorm ((d:ℝ)/2) * rightNorm ((d:ℝ)/2)) := by
  have ha : 0 < (d:ℝ)/2 := by positivity
  rw [factor_algebra d _ ha (by ring) (triGamma_nat d), ← factor_norm ha]
  ring

def posVol : Measure ℝ := volume.restrict (Ioi (0:ℝ))

instance : SigmaFinite posVol := by unfold posVol; infer_instance

lemma pos_ae : ∀ᵐ x ∂posVol, 0 < x := ae_restrict_mem measurableSet_Ioi

def ratio (t : ℝ) := t/(1-t)
def stretch (k t : ℝ) := k * ratio t
def density (p q k y : ℝ) := (y/k)^(p-1) * (1+y/k)^(-(p+q)) / k

lemma ratio_pos {t : ℝ} (ht : t ∈ Ioo (0:ℝ) 1) : 0 < ratio t :=
  div_pos ht.1 (sub_pos.mpr ht.2)

lemma density_pos {y k : ℝ} (hy : 0 < y) (hk : 0 < k) (p q : ℝ) :
    0 < density p q k y := by unfold density; positivity

lemma stretch_image {k : ℝ} (hk : 0 < k) :
    stretch k '' (Ioo (0:ℝ) 1) = Ioi 0 := by
  ext y
  constructor
  · rintro ⟨t,ht,rfl⟩
    exact mul_pos hk (ratio_pos ht)
  intro hy
  change 0 < y at hy
  refine ⟨y/(k+y), ⟨by positivity, (div_lt_one (by positivity)).mpr (by linarith)⟩, ?_⟩
  unfold stretch ratio
  rw [show 1-y/(k+y) = k/(k+y) by field_simp; ring]
  field_simp

lemma density_int {k : ℝ} (hk : 0 < k) (p q : ℝ) (f : ℝ → ℝ) :
    (∫ y, density p q k y * f y ∂posVol) =
      ∫ t, wt p q t * f (stretch k t) ∂unitVol := by
  have hi : InjOn (stretch k) (Ioo (0:ℝ) 1) := by
    intro u hu v hv h
    have he := mul_left_cancel₀ hk.ne' h
    have he' := (div_eq_div_iff (sub_pos.mpr hu.2).ne' (sub_pos.mpr hv.2).ne').mp he
    linarith
  have hd : ∀ t ∈ Ioo (0:ℝ) 1, HasDerivWithinAt (stretch k)
      (k/(1-t)^2) (Ioo 0 1) t := by
    intro t ht
    apply HasDerivAt.hasDerivWithinAt
    have h := hasDerivAt_id' t
    convert! (h.div (h.const_sub 1) (sub_pos.mpr ht.2).ne').const_mul k using 1
    ring
  unfold posVol unitVol
  rw [← stretch_image hk, integral_image_eq_integral_abs_deriv_smul measurableSet_Ioo hd hi]
  apply setIntegral_congr_fun measurableSet_Ioo
  intro t ht
  have ht0 := ht.1
  have ht1 := sub_pos.mpr ht.2
  have he : stretch k t / k = t/(1-t) := mul_div_cancel_left₀ _ hk.ne'
  dsimp only
  rw [abs_of_pos (by positivity : 0 < k/(1-t)^2), smul_eq_mul, density, he, wt,
    show 1+t/(1-t) = (1-t)⁻¹ by field_simp; ring,
    div_rpow ht0.le ht1.le, inv_rpow ht1.le, rpow_neg ht1.le, inv_inv, rpow_add ht1,
    rpow_sub_one ht1.ne', rpow_sub_one ht1.ne']
  field_simp

lemma density_integral {p q k : ℝ} (hp : 0 < p) (hq : 0 < q) (hk : 0 < k) :
    (∫ y, density p q k y ∂posVol) = beta p q := by
  have h := density_int hk p q (fun _ => 1)
  simp only [mul_one, unitVol, wt_int hp hq] at h
  exact h

lemma density_integrable {p q k : ℝ} (hp : 0 < p) (hq : 0 < q) (hk : 0 < k) :
    Integrable (density p q k) posVol := by
  by_contra h
  have he := density_integral hp hq hk
  rw [integral_undef h] at he
  exact (beta_pos hp hq).ne he

def mixture (p q r s : ℝ) (k : ℝ → ℝ) (y : ℝ) :=
  ∫ u, wt r s u * density p q (k u) y ∂unitVol

lemma mixture_int {p q r s : ℝ} {k : ℝ → ℝ}
    (hp : 0 < p) (hq : 0 < q) (hr : 0 < r) (hs : 0 < s) (hm : Measurable k)
    (hk : ∀ u ∈ Ioo (0:ℝ) 1, 0 < k u) :
    Integrable (fun z : ℝ × ℝ => wt r s z.1 * density p q (k z.1) z.2)
      (unitVol.prod posVol) := by
  have hmeas : Measurable (fun z : ℝ × ℝ => wt r s z.1 * density p q (k z.1) z.2) := by
    unfold wt density
    fun_prop
  apply (integrable_prod_iff hmeas.aestronglyMeasurable).mpr
  constructor
  · filter_upwards [unit_ae] with u hu
    exact (density_integrable hp hq (hk u hu)).const_mul _
  · refine ((wt_unit hr hs).mul_const (beta p q)).congr ?_
    filter_upwards [unit_ae] with u hu
    rw [← density_integral hp hq (hk u hu), ← integral_const_mul]
    apply integral_congr_ae
    filter_upwards [pos_ae] with y hy
    exact (Real.norm_of_nonneg (mul_pos (wt_pos hu r s) (density_pos hy (hk u hu) p q)).le).symm

lemma mixture_eval {p q r s : ℝ} {k : ℝ → ℝ}
    (hp : 0 < p) (hq : 0 < q) (hr : 0 < r) (hs : 0 < s) (hm : Measurable k)
    (hk : ∀ u ∈ Ioo (0:ℝ) 1, 0 < k u) {f : ℝ → ℝ}
    (hf : Measurable f) (hb : ∀ y, ‖f y‖ ≤ 1) :
    (∫ y, mixture p q r s k y * f y ∂posVol) =
      (beta r s * beta p q) * avg r s (fun u => avg p q (fun v => f (stretch (k u) v))) := by
  have hi := (mixture_int hp hq hr hs hm hk).mul_bdd (c := 1)
    (hf.comp measurable_snd).aestronglyMeasurable (Eventually.of_forall fun z => hb z.2)
  let F := fun u y => wt r s u * density p q (k u) y * f y
  have h : Integrable (Function.uncurry F) (unitVol.prod posVol) := hi
  have h1 : (∫ y, mixture p q r s k y * f y ∂posVol) =
      ∫ u, ∫ y, F u y ∂posVol ∂unitVol := by
    rw [integral_integral_swap h]
    simp only [F, mixture, integral_mul_const]
  rw [h1]
  have h2 := beta_pos hr hs
  have h3 := beta_pos hp hq
  unfold avg
  simp only [← mul_div_assoc, integral_div]
  field_simp
  apply integral_congr_ae
  filter_upwards [unit_ae] with u hu
  simp only [F, mul_assoc, integral_const_mul, density_int (hk u hu)]

lemma density_mul {y k : ℝ} (hy : 0 < y) (hk : 0 < k) (p q : ℝ) :
    density p q k y = y^(p-1) * k^q * (y+k)^(-(p+q)) := by
  have h := add_pos hy hk
  rw [density, show 1+y/k = (y+k)/k by field_simp; ring, div_rpow hy.le hk.le,
    div_rpow h.le hk.le, rpow_neg hk.le, rpow_add hk, rpow_sub_one hk.ne']
  field_simp

lemma density_inv {y k : ℝ} (hy : 0 < y) (hk : 0 < k) (p q : ℝ) :
    density p q k⁻¹ y = y^(p-1) * k^p * (1+y*k)^(-(p+q)) := by
  rw [density, div_inv_eq_mul, div_inv_eq_mul, mul_rpow hy.le hk.le, rpow_sub_one hk.ne']
  field_simp

lemma wt_mult {u : ℝ} (hu : u ∈ Ioo (0:ℝ) 1) (r s p : ℝ) :
    wt r s u * u^p = wt (r+p) s u := by
  unfold wt
  rw [show r+p-1 = r-1+p by ring, rpow_add hu.1]
  ring

lemma G_mix {a y : ℝ} (hy : 0 < y) :
    y^(a-1/2) * G (3*a+1) y =
      mixture (a+1/2) (2*a+1) (2*a+1) (3*a+1) (fun u => u⁻¹) y /
        beta (3*a+3/2) (3*a+1) := by
  unfold G avg mixture
  rw [show 3*a+1+1/2 = 3*a+3/2 by ring, ← mul_div_assoc, ← integral_const_mul]
  congr 1
  apply integral_congr_ae
  filter_upwards [unit_ae] with u hu
  try dsimp only
  rw [density_inv hy hu.1, show a+1/2-1 = a-1/2 by ring,
    show a+1/2+(2*a+1) = 3*a+3/2 by ring,
    ← show 2*a+1+(a+1/2) = 3*a+3/2 by ring, ← wt_mult hu]
  ring

lemma J_mix {a y : ℝ} (hy : 0 < y) :
    (y^((1:ℝ)/2))⁻¹ * J a y =
      mixture (1/2) a (a+1) a id y / beta (2*a+1) a := by
  unfold J avg mixture
  rw [← mul_div_assoc, ← integral_const_mul]
  congr 1
  apply integral_congr_ae
  filter_upwards [unit_ae] with u hu
  dsimp only [id_eq]
  rw [density_mul hy hu.1, show (1:ℝ)/2-1 = -(1/2) by norm_num, rpow_neg hy.le,
    show 1/2+a = a+1/2 by ring, ← show a+1+a = 2*a+1 by ring, ← wt_mult hu]
  ring

lemma avg_bound {p q : ℝ} (hp : 0 < p) (hq : 0 < q) (f : ℝ → ℝ) (hb : ∀ u, ‖f u‖ ≤ 1) :
    ‖avg p q f‖ ≤ 1 := by
  rw [avg, norm_div, Real.norm_of_nonneg (beta_pos hp hq).le, div_le_one (beta_pos hp hq)]
  apply norm_integral_le_of_norm_le (wt_unit hp hq) _ |>.trans
  · rw [unitVol, wt_int hp hq]
  · filter_upwards [unit_ae] with u hu
    rw [norm_mul, Real.norm_of_nonneg (wt_pos hu p q).le]
    exact mul_le_of_le_one_right (wt_pos hu p q).le (hb u)

lemma avg_meas {α : Type} [MeasurableSpace α] (p q : ℝ) {f : α → ℝ → ℝ}
    (hf : Measurable (Function.uncurry f)) :
    Measurable (fun x => avg p q (f x)) := by
  have h : StronglyMeasurable (Function.uncurry (fun x y => wt p q y * f x y)) := by
    have hw : Measurable (wt p q) := by unfold wt; fun_prop
    exact ((hw.comp measurable_snd).mul hf).stronglyMeasurable
  exact (h.integral_prod_right (ν := unitVol)).measurable.div_const _

def win (x y : ℝ) : ℝ := if x < y then 1 else 0

lemma win_bound (x y : ℝ) : ‖win x y‖ ≤ 1 := by unfold win; split <;> simp

def survival (a y : ℝ) :=
  avg (a+1) a (fun u => avg (1/2) a (fun v => win y (stretch u v)))

lemma survival_meas (a : ℝ) : Measurable (survival a) := by
  unfold survival
  apply avg_meas
  unfold Function.uncurry
  apply avg_meas
  unfold Function.uncurry win stretch ratio
  exact Measurable.ite (measurableSet_lt (by fun_prop) (by fun_prop)) measurable_const measurable_const

lemma survival_bound {a : ℝ} (ha : 0 < a) (y : ℝ) : ‖survival a y‖ ≤ 1 :=
  avg_bound (by positivity) ha _ (fun u => avg_bound (by norm_num) ha _ (fun v => win_bound _ _))

lemma Jtail_eq {a y : ℝ} (ha : 0 < a) (hy : 0 < y) :
    Jtail a y = rightNorm a * survival a y := by
  have hi : Ioi (0:ℝ) ∩ Ioi y = Ioi y :=
    inter_eq_self_of_subset_right (Ioi_subset_Ioi hy.le)
  have hm := mixture_eval (show (0:ℝ)<1/2 by norm_num) ha (add_pos ha zero_lt_one) ha
    measurable_id (fun u hu => hu.1) (f := win y)
    (Measurable.ite (measurableSet_lt measurable_const measurable_id) measurable_const measurable_const)
    (win_bound y)
  have he : (∫ x in Ioi y, mixture (1/2) a (a+1) a id x) =
      beta (a+1) a * beta (1/2) a * survival a y := by
    rw [← hi, ← setIntegral_indicator measurableSet_Ioi]
    refine Eq.trans ?_ hm
    apply setIntegral_congr_fun measurableSet_Ioi
    intro x hx
    by_cases h : y < x
    · simp [indicator_of_mem (show x ∈ Ioi y from h),win,h]
    · simp [indicator_of_notMem (show x ∉ Ioi y from h),win,h]
  have e : Jtail a y = (∫ x in Ioi y, mixture (1/2) a (a+1) a id x) / beta (2*a+1) a := by
    rw [Jtail, ← integral_div]
    exact setIntegral_congr_fun measurableSet_Ioi (fun x hx => J_mix (a := a) (lt_trans hy hx))
  rw [e, he, rightNorm]
  ring

def contest (a : ℝ) :=
  avg (2*a+1) (3*a+1) (fun u =>
    avg (a+1/2) (2*a+1) (fun v => survival a (stretch u⁻¹ v)))

lemma comparison_eq {a : ℝ} (ha : 0 < a) :
    comparison a = leftNorm a * rightNorm a * contest a := by
  have hm := mixture_eval (show 0 < a+1/2 by positivity) (show 0 < 2*a+1 by positivity)
    (show 0 < 2*a+1 by positivity) (show 0 < 3*a+1 by positivity)
    (k := fun u => u⁻¹) (by fun_prop) (fun u hu => inv_pos.mpr hu.1)
    (survival_meas a) (survival_bound ha)
  let m := mixture (a+1/2) (2*a+1) (2*a+1) (3*a+1) (fun u => u⁻¹)
  have e : comparison a = (∫ y, m y * survival a y ∂posVol) /
      beta (3*a+3/2) (3*a+1) * rightNorm a := by
    rw [comparison, ← integral_div, ← integral_mul_const]
    apply setIntegral_congr_fun measurableSet_Ioi
    intro y hy
    dsimp only [m]
    rw [G_mix hy, Jtail_eq ha hy]
    ring
  unfold m at e
  rw [e, hm, leftNorm, contest]
  ring

lemma avg_swap {p q r s : ℝ} (hp : 0 < p) (hq : 0 < q) (hr : 0 < r) (hs : 0 < s)
    {f : ℝ → ℝ → ℝ} (hf : Measurable (Function.uncurry f)) (hb : ∀ u v, ‖f u v‖ ≤ 1) :
    avg p q (fun u => avg r s (f u)) =
      avg r s (fun v => avg p q (fun u => f u v)) := by
  let g := fun u v => wt p q u * wt r s v * f u v
  have hi : Integrable (Function.uncurry g) (unitVol.prod unitVol) :=
    ((wt_unit hp hq).mul_prod (wt_unit hr hs)).mul_bdd (c := 1)
      hf.aestronglyMeasurable (Eventually.of_forall fun z => hb z.1 z.2)
  have he := integral_integral_swap hi
  unfold g at he
  unfold avg
  simp only [← mul_div_assoc, integral_div]
  rw [div_div, div_div, mul_comm (beta r s)]
  congr 1
  simp only [← integral_const_mul]
  refine Eq.trans ?_ (he.trans ?_)
  · refine integral_congr_ae (Eventually.of_forall fun u => integral_congr_ae
      (Eventually.of_forall fun v => ?_))
    ring
  · refine integral_congr_ae (Eventually.of_forall fun v => integral_congr_ae
      (Eventually.of_forall fun u => ?_))
    ring

lemma mix_ratio_aux {u y : ℝ} (hu : u ∈ Ioo (0:ℝ) 1) (hy : 0 < y) (p q r : ℝ) :
    wt p q u * density (p+q) r u y =
    density p r 1 y * ((1-1/(1+y))^q * tilt (p+r) q (1/(1+y)) u) := by
  have hy1 : 0 < 1+y := by positivity
  have hu0 := hu.1
  have h1 : 1-1/(1+y) = y/(1+y) := by field_simp; ring
  have h2 : 1-(1-u)*(1/(1+y)) = (y+u)/(1+y) := by field_simp; ring
  rw [density_mul hy hu0, density_mul hy zero_lt_one, one_rpow, tilt, h1, h2,
    div_rpow hy.le hy1.le, div_rpow (add_pos hy hu0).le hy1.le, add_comm y 1,
    show p+q-1 = p-1+q by ring, show p+q+r = p+r+q by ring,
    Real.rpow_add hy, Real.rpow_neg (add_pos hy hu0).le, Real.rpow_neg hy1.le,
    Real.rpow_add hy1 (p+r) q, ← wt_mult hu]
  field_simp

lemma mix_ratio {p q r y : ℝ} (hp : 1 ≤ p+r) (hq : 1 ≤ q) (hy : 0 < y) :
    mixture (p+q) r p q id y = density p r 1 y * beta (p+r) q := by
  have hz : 1/(1+y) ∈ Ioo (0:ℝ) 1 :=
    ⟨by positivity, (div_lt_one (by positivity)).mpr (by linarith)⟩
  rw [← tilt_int hp hq hz, ← integral_const_mul, ← integral_const_mul]
  exact setIntegral_congr_fun measurableSet_Ioo (fun u hu => mix_ratio_aux hu hy _ _ _)

lemma beta_assoc {p q r : ℝ} (hp : 0 < p) (hq : 0 < q) (hr : 0 < r) :
    beta p q * beta (p+q) r = beta p r * beta (p+r) q := by
  have h1 := Gamma_pos_of_pos (add_pos hp hq)
  have h2 := Gamma_pos_of_pos (add_pos hp hr)
  have h3 := Gamma_pos_of_pos (add_pos (add_pos hp hq) hr)
  unfold beta
  rw [show p+r+q = p+q+r by ring]
  field_simp

lemma beta_ratio_mul {p q r : ℝ} (hp : 0 < p) (hq : 1 ≤ q) (hr : 0 < r)
    (hpr : 1 ≤ p+r) {f : ℝ → ℝ} (hf : Measurable f) (hb : ∀ y, ‖f y‖ ≤ 1) :
    avg p q (fun u => avg (p+q) r (fun v => f (stretch u v))) =
      avg p r (fun t => f (ratio t)) := by
  have hq' : 0 < q := by linarith
  have he := mixture_eval (add_pos hp hq') hr hp hq' measurable_id (fun u hu => hu.1) hf hb
  have h : (∫ y, mixture (p+q) r p q id y * f y ∂posVol) =
      (∫ t, wt p r t * f (ratio t) ∂unitVol) * beta (p+r) q := by
    have h1 := density_int zero_lt_one p r f
    simp only [stretch, one_mul] at h1
    rw [← h1, ← integral_mul_const]
    apply integral_congr_ae
    filter_upwards [pos_ae] with y hy
    rw [mix_ratio hpr hq hy]
    ring
  rw [h, beta_assoc hp hq' hr] at he
  have h1 := beta_pos hp hr
  have h2 := beta_pos (add_pos hp hr) hq'
  unfold avg at he ⊢
  simp only [id_eq] at he
  rw [eq_div_iff h1.ne']
  exact mul_right_cancel₀ h2.ne' (by rw [he]; ring)

def simplex (p q r v x : ℝ) :=
  if x < v then x^(p-1)*(v-x)^(q-1)*(1-v)^(r-1) else 0

lemma simplex_swap (p q r v x : ℝ) :
    simplex p q r v x = simplex r q p (1-x) (1-v) := by
  unfold simplex
  simp only [sub_lt_sub_iff_left, sub_sub_cancel, show 1-x-(1-v) = v-x by ring]
  split <;> ring

lemma simplex_val (p q r : ℝ) {v u : ℝ} (hv : v ∈ Ioo (0:ℝ) 1) (hu : u ∈ Ioo (0:ℝ) 1) :
    v * simplex p q r v (v*u) = wt (p+q) r v * wt p q u := by
  have h0 := hv.1
  have h1 := sub_pos.mpr hu.2
  unfold simplex wt
  rw [if_pos (mul_lt_of_lt_one_right h0 hu.2), show v-v*u = v*(1-u) by ring,
    mul_rpow h0.le hu.1.le, mul_rpow h0.le h1.le, rpow_sub_one h0.ne',
    rpow_sub_one h0.ne', rpow_sub_one h0.ne', rpow_add h0]
  field_simp

lemma simplex_slice (p q r : ℝ) {v : ℝ} (hv : v ∈ Ioo (0:ℝ) 1) (f : ℝ → ℝ) :
    (∫ x, simplex p q r v x * f x ∂unitVol) =
    wt (p+q) r v * ∫ u, wt p q u * f (v*u) ∂unitVol := by
  have he : Ioo (0:ℝ) 1 ∩ Ioo 0 v = Ioo 0 v :=
    inter_eq_self_of_subset_right (Ioo_subset_Ioo le_rfl hv.2.le)
  have h : (∫ x, simplex p q r v x * f x ∂unitVol) =
      ∫ x in Ioo 0 v, simplex p q r v x * f x := by
    rw [← he, ← setIntegral_indicator measurableSet_Ioo]
    apply setIntegral_congr_fun measurableSet_Ioo
    intro x hx
    by_cases h : x < v
    · rw [indicator_of_mem (show x ∈ Ioo 0 v from ⟨hx.1,h⟩)]
    · simp [indicator_of_notMem (show x ∉ Ioo 0 v from fun hx => h hx.2),simplex,h]
  rw [h, scale_int _ hv.1, ← integral_const_mul]
  apply setIntegral_congr_fun measurableSet_Ioo
  intro u hu
  dsimp only
  rw [← mul_assoc, simplex_val p q r hv hu, mul_assoc]

lemma simplex_mass {p q : ℝ} (hp : 0 < p) (hq : 0 < q) (r : ℝ) {v : ℝ}
    (hv : v ∈ Ioo (0:ℝ) 1) :
    (∫ x, simplex p q r v x ∂unitVol) = wt (p+q) r v * beta p q := by
  simpa only [mul_one,unitVol,wt_int hp hq] using simplex_slice p q r hv (fun _ => 1)

lemma simplex_int {p q r : ℝ} (hp : 0 < p) (hq : 0 < q) (hr : 0 < r) :
    Integrable (Function.uncurry (simplex p q r)) (unitVol.prod unitVol) := by
  have hm : Measurable (Function.uncurry (simplex p q r)) := by
    unfold Function.uncurry simplex
    exact Measurable.ite (measurableSet_lt measurable_snd measurable_fst) (by fun_prop) measurable_const
  apply (integrable_prod_iff hm.aestronglyMeasurable).mpr
  constructor
  · filter_upwards [unit_ae] with v hv
    change Integrable (simplex p q r v) unitVol
    by_contra h
    have h0 := simplex_mass hp hq r hv
    rw [integral_undef h] at h0
    exact (mul_pos (wt_pos hv _ _) (beta_pos hp hq)).ne h0
  · refine ((wt_unit (add_pos hp hq) hr).mul_const (beta p q)).congr ?_
    filter_upwards [unit_ae] with v hv
    change wt (p+q) r v * beta p q = ∫ x, ‖simplex p q r v x‖ ∂unitVol
    rw [← simplex_mass hp hq r hv]
    apply integral_congr_ae
    filter_upwards [unit_ae] with x hx
    symm
    apply Real.norm_of_nonneg
    have hx0 := hx.1
    have hv1 := sub_pos.mpr hv.2
    unfold simplex
    split
    · rename_i h
      have h' := sub_pos.mpr h
      positivity
    · exact le_rfl

lemma simplex_other {q r : ℝ} (hq : 0 < q) (hr : 0 < r) (p : ℝ) {x : ℝ}
    (hx : x ∈ Ioo (0:ℝ) 1) :
    (∫ v, simplex p q r v x ∂unitVol) = wt p (q+r) x * beta r q := by
  have h := intervalIntegral.integral_comp_sub_left (a := (0:ℝ)) (b := 1)
    (fun v => simplex p q r v x) 1
  simp only [sub_self,sub_zero,intervalIntegral.integral_of_le zero_le_one,
    integral_Ioc_eq_integral_Ioo,show ∀ v, simplex p q r (1-v) x = simplex r q p (1-x) v
      from fun v => by rw [simplex_swap,sub_sub_cancel]] at h
  have hx' : 1-x ∈ Ioo (0:ℝ) 1 := ⟨sub_pos.mpr hx.2, sub_lt_self _ hx.1⟩
  refine h.symm.trans ((simplex_mass hr hq p hx').trans ?_)
  rw [add_comm r q]
  unfold wt
  rw [sub_sub_cancel,mul_comm ((1-x)^_)]

lemma beta_mul {p q r : ℝ} (hp : 0 < p) (hq : 0 < q) (hr : 0 < r)
    {f : ℝ → ℝ} (hf : Measurable f) (hb : ∀ x, ‖f x‖ ≤ 1) :
    avg (p+q) r (fun v => avg p q (fun u => f (v*u))) = avg p (q+r) f := by
  have hi : Integrable (Function.uncurry (fun v x => simplex p q r v x * f x))
      (unitVol.prod unitVol) :=
    (simplex_int hp hq hr).mul_bdd (c := 1) (hf.comp measurable_snd).aestronglyMeasurable
      (Eventually.of_forall fun z => hb z.2)
  have he : (∫ v, wt (p+q) r v * (∫ u, wt p q u * f (v*u) ∂unitVol) ∂unitVol) =
      (∫ x, wt p (q+r) x * f x ∂unitVol) * beta r q := by
    refine Eq.trans ?_ ((integral_integral_swap hi).trans ?_)
    · apply integral_congr_ae
      filter_upwards [unit_ae] with v hv
      exact (simplex_slice p q r hv f).symm
    · rw [← integral_mul_const]
      apply integral_congr_ae
      filter_upwards [unit_ae] with x hx
      rw [integral_mul_const, simplex_other hq hr p hx]
      ring
  have hbeta : beta p q * beta (p+q) r = beta r q * beta p (q+r) := by
    have h1 := Gamma_pos_of_pos (add_pos hp hq)
    have h2 := Gamma_pos_of_pos (add_pos hq hr)
    unfold beta
    rw [add_comm r q, add_assoc p q r]
    field_simp
  unfold avg
  simp only [← mul_div_assoc, integral_div]
  rw [div_div, he, hbeta, mul_comm (beta r q), mul_div_mul_right _ _ (beta_pos hr hq).ne']

lemma tail_win (a h z : ℝ) :
    (∫ t, wt a h t * win z t ∂unitVol) = tail a h (cap z) := by
  have hc := cap_mem z
  rw [tail, intervalIntegral.integral_of_le hc.2, integral_Ioc_eq_integral_Ioo]
  have he : Ioo (0:ℝ) 1 ∩ Ioo (cap z) 1 = Ioo (cap z) 1 :=
    inter_eq_self_of_subset_right (Ioo_subset_Ioo hc.1 le_rfl)
  rw [← he, ← setIntegral_indicator measurableSet_Ioo]
  apply setIntegral_congr_fun measurableSet_Ioo
  intro t ht
  have he' : t ∈ Ioo (cap z) 1 ↔ z < t := by
    simp [mem_Ioo, cap, max_lt_iff, min_lt_iff, ht.1, ht.2, not_lt_of_ge ht.2.le]
  change wt a h t * win z t = _
  by_cases hzt : z < t
  · rw [indicator_of_mem (he'.mpr hzt), win, if_pos hzt, mul_one]
  · rw [indicator_of_notMem (mt he'.mp hzt), win, if_neg hzt, mul_zero]

lemma avg_win (a h d b e c : ℝ) :
    avg d b (fun u => avg e c (fun v => avg a h (fun t => win (odds u v) t))) =
    prob a h d b e c := by
  unfold prob normB avg
  simp only [tail_win, ← mul_div_assoc, integral_div]
  rw [mass_eq, div_div, div_div, mul_comm (beta e c) (beta d b), ← mul_assoc (beta a h)]
  simp only [← integral_const_mul, kernel, mul_assoc]

lemma win_meas {α : Type} [MeasurableSpace α] {g h : α → ℝ}
    (hg : Measurable g) (hh : Measurable h) : Measurable (fun u => win (g u) (h u)) :=
  Measurable.ite (measurableSet_lt hg hh) measurable_const measurable_const

lemma contest_first {a : ℝ} (ha : 0 < a) :
    contest a = avg (a+1/2) (2*a+1) (fun v =>
      avg (a+1) (4*a+1) (fun t => avg (1/2) a (fun b => win (ratio v) (stretch t b)))) := by
  unfold contest
  rw [avg_swap (show 0 < 2*a+1 by positivity) (show 0 < 3*a+1 by positivity)
    (show 0 < a+1/2 by positivity) (show 0 < 2*a+1 by positivity)
    (f := fun u v => survival a (stretch u⁻¹ v))
    (by
      unfold Function.uncurry
      have h : Measurable (fun x : ℝ × ℝ => stretch x.1⁻¹ x.2) := by unfold stretch ratio; fun_prop
      exact (survival_meas a).comp h)
    (fun _ _ => survival_bound ha _)]
  apply avg_congr
  intro v _
  let f := fun t => avg (1/2) a (fun b => win (ratio v) (stretch t b))
  have hf : Measurable f := by
    unfold f
    apply avg_meas
    unfold Function.uncurry stretch ratio
    apply win_meas <;> fun_prop
  have hb : ∀ t, ‖f t‖ ≤ 1 := fun t => avg_bound (by norm_num) ha _ (fun b => win_bound _ _)
  have he := beta_mul (show 0 < a+1 by positivity) ha (show 0 < 3*a+1 by positivity) hf hb
  rw [show a+1+a = 2*a+1 by ring, show a+(3*a+1) = 4*a+1 by ring] at he
  refine Eq.trans ?_ he
  apply avg_congr
  intro u hu
  unfold survival
  apply avg_congr
  intro l _
  unfold f
  apply avg_congr
  intro b _
  simp only [win, stretch, inv_mul_lt_iff₀ hu.1, mul_assoc]

/- Expand either beta-prime variable through a common beta-prime
   distribution with first parameter p+q = r+s. -/
lemma beta_exchange {p q r s a : ℝ} (hp : 0 < p) (hq : 1 ≤ q) (hr : 0 < r)
    (hs : 1 ≤ s) (ha : 0 < a) (hpa : 1 ≤ p+a) (hra : 1 ≤ r+a)
    (he : p+q = r+s) (x : ℝ) :
    avg p q (fun t => avg r a (fun b => win x (stretch t b))) =
      avg r s (fun z => avg p a (fun c => win x (stretch z c))) := by
  have hq' : 0 < q := by linarith
  have hs' : 0 < s := by linarith
  let f := fun t z => avg (p+q) a (fun w => win x (t * stretch z w))
  have hf : Measurable (Function.uncurry f) := by
    unfold Function.uncurry f
    apply avg_meas
    unfold Function.uncurry stretch ratio
    apply win_meas <;> fun_prop
  have hb : ∀ t z, ‖f t z‖ ≤ 1 := fun t z =>
    avg_bound (add_pos hp hq') ha _ (fun w => win_bound _ _)
  have hmul (t : ℝ) : Measurable (fun y => win x (t*y)) := by
    apply win_meas <;> fun_prop
  refine Eq.trans ?_ ((avg_swap hp hq' hr hs' hf hb).trans ?_)
  · apply avg_congr
    intro t _
    unfold f
    rw [he]
    exact (beta_ratio_mul hr hs ha hra (hmul t) (fun y => win_bound _ _)).symm
  · apply avg_congr
    intro z _
    refine Eq.trans ?_ (beta_ratio_mul hp hq ha hpa (hmul z) (fun y => win_bound _ _))
    apply avg_congr
    intro t _
    unfold f
    apply avg_congr
    intro w _
    rw [stretch, stretch, mul_left_comm t z]

lemma ratio_win {p q r s : ℝ} (hp : 0 < p) (hq : 0 < q) (hr : 0 < r) (hs : 0 < s)
    (v : ℝ) :
    avg r s (fun z => avg p q (fun c => win (ratio v) (stretch z c))) =
      avg q p (fun u => avg r s (fun z => win (odds v u) z)) := by
  rw [avg_swap hr hs hp hq (f := fun z c => win (ratio v) (stretch z c))
    (by
      unfold Function.uncurry stretch ratio
      apply win_meas <;> fun_prop)
    (fun _ _ => win_bound _ _), avg_flip p q]
  apply avg_congr
  intro u hu
  apply avg_congr
  intro z _
  have he : ratio (1-u) = (ratio u)⁻¹ := by
    unfold ratio
    rw [sub_sub_cancel, inv_div]
  have ho : ratio v * ratio u = odds v u := by
    unfold odds ratio
    rw [div_mul_div_comm]
  rw [stretch, he, ← div_eq_mul_inv]
  simp only [win, lt_div_iff₀ (ratio_pos hu), ho]

lemma contest_eq {a : ℝ} (ha : 1/2 ≤ a) : contest a = cumulative a 0 := by
  have ha' : 0 < a := by linarith
  have hh : (0:ℝ) < 1/2 := by norm_num
  have hs : 0 < 5*a+3/2 := by positivity
  have hp : 0 < a+1 := by positivity
  have hv : 0 < a+1/2 := by positivity
  have hw : 0 < 2*a+1 := by positivity
  rw [contest_first ha', cumulative]
  simp only [mul_zero, add_zero]
  rw [prob_symm hh hs ha' hp hv hw, ← avg_win]
  apply avg_congr
  intro v _
  exact (beta_exchange hp (show 1 ≤ 4*a+1 by linarith) hh (show 1 ≤ 5*a+3/2 by linarith)
      ha' (by linarith) (by linarith) (by ring) (ratio v)).trans (ratio_win hp ha' hh hs v)

end Slater

theorem OMA.solution : type_of% @OMA.S_mo_279867.main := by
  intro d hd
  have hx : 1/2 ≤ (d:ℝ)/2 := by
    have h : (1:ℝ) ≤ (d:ℝ) := by exact_mod_cast (show 1 ≤ d from hd)
    linarith
  have he := Slater.slater_prob hx (Slater.cumulative_limit hx)
  rw [show 2*((d:ℝ)/2) = d by ring] at he
  rw [Slater.w_integral hd, Slater.factor_identity hd, he,
    Slater.comparison_eq (by positivity : 0 < (d:ℝ)/2), Slater.contest_eq hx]
  simp only [mul_assoc]
