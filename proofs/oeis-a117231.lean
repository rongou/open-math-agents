import OMAStatements.S_oeis_a117231

open Filter Topology Set MeasureTheory
open scoped Interval
open Complex (I)

namespace A117231

private noncomputable def phase (z : ℂ) : ℂ := z * Complex.exp z

private theorem analytic_phase (z : ℂ) : AnalyticAt ℂ phase z :=
  analyticAt_id.mul analyticAt_cexp

private theorem deriv_phase (z : ℂ) :
    HasDerivAt phase ((1 + z) * Complex.exp z) z := by
  have h := (hasDerivAt_id z).mul (Complex.hasDerivAt_exp z)
  exact h.congr_deriv (by simp only [id]; ring)

/-! On the strip `|b| < π / 2`, the curve `b * tan b + i b` maps to the
imaginary axis under `phase`. The imaginary coordinate of its image is strictly increasing
and takes every real value. -/

private def J : Set ℝ := Ioo (-(Real.pi / 2)) (Real.pi / 2)
private noncomputable def a (b : ℝ) : ℝ := b * (Real.sin b / Real.cos b)
private noncomputable def u (b : ℝ) : ℂ := ⟨a b, b⟩
private noncomputable def T (b : ℝ) : ℝ := (b / Real.cos b) * Real.exp (a b)

private theorem cos_pos_J {b : ℝ} (hb : b ∈ J) : 0 < Real.cos b :=
  Real.cos_pos_of_mem_Ioo hb

private theorem a_nonneg {b : ℝ} (hb : b ∈ J) : 0 ≤ a b := by
  have hc := cos_pos_J hb
  rcases le_total 0 b with h | h
  · have hs : 0 ≤ Real.sin b := Real.sin_nonneg_of_nonneg_of_le_pi h (by linarith [hb.2, Real.pi_pos])
    exact mul_nonneg h (div_nonneg hs hc.le)
  · have hs : 0 ≤ Real.sin (-b) :=
      Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith [hb.1, Real.pi_pos])
    rw [Real.sin_neg, neg_nonneg] at hs
    exact mul_nonneg_of_nonpos_of_nonpos h (div_nonpos_of_nonpos_of_nonneg hs hc.le)

private theorem a_deriv {b : ℝ} (hb : b ∈ J) :
    HasDerivAt a (Real.sin b / Real.cos b + b / Real.cos b ^ 2) b := by
  have h := (Real.hasDerivAt_sin b).div (Real.hasDerivAt_cos b) (cos_pos_J hb).ne'
  have he : Real.cos b * Real.cos b - Real.sin b * -Real.sin b = 1 := by
    nlinarith [Real.cos_sq_add_sin_sq b]
  rw [he] at h
  exact ((hasDerivAt_id b).mul h).congr_deriv (by simp only [id, one_mul, Pi.div_apply]; ring)

private theorem T_analytic {b : ℝ} (hb : b ∈ J) : AnalyticAt ℝ T b := by
  have hc := cos_pos_J hb
  have ha : AnalyticAt ℝ a b :=
    analyticAt_id.mul (Real.analyticAt_sin.div Real.analyticAt_cos hc.ne')
  exact (analyticAt_id.div Real.analyticAt_cos hc.ne').mul (analyticAt_rexp.comp ha)

private theorem T_deriv_pos {b : ℝ} (hb : b ∈ J) : 0 < deriv T b := by
  have hc := cos_pos_J hb
  have h := ((hasDerivAt_id b).div (Real.hasDerivAt_cos b) hc.ne').mul
    ((Real.hasDerivAt_exp (a b)).comp b (a_deriv hb))
  change HasDerivAt T _ b at h
  rw [h.deriv]
  simp only [id, one_mul, mul_neg, sub_neg_eq_add, Pi.div_apply, Function.comp_apply]
  have hbs : 0 ≤ b * Real.sin b := by
    have := a_nonneg hb
    rwa [a, ← mul_div_assoc, le_div_iff₀ hc, zero_mul] at this
  have h1 : 0 < (Real.cos b + b * Real.sin b) / Real.cos b ^ 2 :=
    div_pos (add_pos_of_pos_of_nonneg hc hbs) (by positivity)
  have h2 : 0 ≤ b * (Real.sin b / Real.cos b + b / Real.cos b ^ 2) := by
    rw [mul_add, ← mul_div_assoc, ← mul_div_assoc, ← pow_two]
    positivity
  have h3 : 0 ≤ b / Real.cos b * (Real.exp (a b) *
      (Real.sin b / Real.cos b + b / Real.cos b ^ 2)) := by
    rw [div_eq_mul_inv]
    calc
      _ = (b * (Real.sin b / Real.cos b + b / Real.cos b ^ 2)) *
          (Real.exp (a b) * (Real.cos b)⁻¹) := by ring
      _ ≥ 0 := by positivity
  exact add_pos_of_pos_of_nonneg (mul_pos h1 (Real.exp_pos _)) h3

private theorem T_mono : StrictMonoOn T J :=
  strictMonoOn_of_deriv_pos (convex_Ioo _ _) (fun _ hb => (T_analytic hb).continuousAt.continuousWithinAt)
    (fun x hx => by
      change x ∈ interior (Ioo (-(Real.pi / 2)) (Real.pi / 2)) at hx
      rw [interior_Ioo] at hx
      exact T_deriv_pos hx)

private theorem zero_mem_J : (0 : ℝ) ∈ J := ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩

private theorem T_zero : T 0 = 0 := by simp [T]

private theorem T_neg (b : ℝ) : T (-b) = -T b := by simp [T, a, neg_div]

private theorem exists_a_gt (A : ℝ) : ∃ b ∈ J, 0 < b ∧ A < a b := by
  have hcont : Continuous fun b : ℝ => b * Real.sin b - A * Real.cos b := by fun_prop
  have hp : 0 < Real.pi / 2 := by positivity
  have hev : ∀ᶠ b in 𝓝 (Real.pi / 2), 0 < b * Real.sin b - A * Real.cos b :=
    hcont.continuousAt.eventually (lt_mem_nhds (by simpa using hp))
  obtain ⟨b, h, hb⟩ := ((hev.filter_mono nhdsWithin_le_nhds).and
    (Ioo_mem_nhdsLT hp)).exists
  have hJ : b ∈ J := ⟨by linarith [hb.1], hb.2⟩
  exact ⟨b, hJ, hb.1, by
    unfold a
    rw [← mul_div_assoc, lt_div_iff₀ (cos_pos_J hJ)]
    linarith⟩

private theorem T_surj (t : ℝ) : ∃ b ∈ J, T b = t := by
  obtain ⟨b, hb, hb0, hba⟩ := exists_a_gt |t|
  have hnb : -b ∈ J := ⟨by linarith [hb.2], by linarith [hb.1]⟩
  have hle : a b ≤ T b := by
    unfold a T
    rw [← mul_div_assoc]
    have h : b * Real.sin b ≤ b := mul_le_of_le_one_right hb0.le (Real.sin_le_one _)
    exact (div_le_div_of_nonneg_right h (cos_pos_J hb).le).trans
      (le_mul_of_one_le_right (div_nonneg hb0.le (cos_pos_J hb).le) (Real.one_le_exp (a_nonneg hb)))
  have hsub : Icc (-b) b ⊆ J := fun x hx =>
    ⟨hnb.1.trans_le hx.1, hx.2.trans_lt hb.2⟩
  have hct : ContinuousOn T (Icc (-b) b) :=
    fun x hx => (T_analytic (hsub hx)).continuousAt.continuousWithinAt
  obtain ⟨x, hx, ht⟩ := intermediate_value_Icc (show -b ≤ b by linarith) hct
    (show t ∈ Icc (T (-b)) (T b) by
      rw [T_neg]
      exact ⟨by linarith [neg_abs_le t], by linarith [le_abs_self t]⟩)
  exact ⟨x, hsub hx, ht⟩

private noncomputable def B (t : ℝ) : ℝ := Classical.choose (T_surj t)
private theorem B_mem (t : ℝ) : B t ∈ J := (Classical.choose_spec (T_surj t)).1
private theorem T_B (t : ℝ) : T (B t) = t := (Classical.choose_spec (T_surj t)).2
private theorem B_T {b : ℝ} (hb : b ∈ J) : B (T b) = b :=
  T_mono.injOn (B_mem _) hb (T_B _)

private theorem B_analytic (t : ℝ) : AnalyticAt ℝ B t := by
  rw [← T_B t]
  apply (analyticAt_comp_iff_of_deriv_ne_zero (T_analytic (B_mem t))
    (T_deriv_pos (B_mem t)).ne').mp
  have hh : ∀ᶠ b in 𝓝 (B t), b ∈ J := isOpen_Ioo.mem_nhds (B_mem t)
  exact (analyticAt_id (𝕜 := ℝ) (z := B t)).congr
    (hh.mono fun b hb => (B_T hb).symm)

private noncomputable def W (t : ℝ) : ℂ := u (B t)
private noncomputable def F (t : ℝ) : ℝ := a (B t)

private theorem F_analytic (t : ℝ) : AnalyticAt ℝ F t := by
  have ha : AnalyticAt ℝ a (B t) :=
    analyticAt_id.mul (Real.analyticAt_sin.div Real.analyticAt_cos
      (cos_pos_J (B_mem t)).ne')
  exact ha.comp (B_analytic t)

private theorem W_analytic (t : ℝ) : AnalyticAt ℝ W t := by
  have hre : W = fun t => (F t : ℂ) + (B t : ℂ) * I := by
    funext x
    apply Complex.ext <;> simp [W, F, u, Complex.mul_re, Complex.mul_im]
  rw [hre]
  have hl : AnalyticAt ℝ (fun x : ℝ => (x : ℂ)) (F t) := Complex.ofRealCLM.analyticAt _
  have hr : AnalyticAt ℝ (fun x : ℝ => (x : ℂ)) (B t) := Complex.ofRealCLM.analyticAt _
  exact (hl.comp (F_analytic t)).add ((hr.comp (B_analytic t)).mul analyticAt_const)

private theorem phase_u {b : ℝ} (hb : b ∈ J) : phase (u b) = (T b : ℂ) * I := by
  have hc := cos_pos_J hb
  have htrig := Real.sin_sq_add_cos_sq b
  apply Complex.ext
  · simp only [phase, u, Complex.mul_re, Complex.exp_re, Complex.exp_im,
      Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im, mul_zero,
      zero_mul, sub_zero, a]
    field_simp
    ring
  · simp only [phase, u, Complex.mul_im, Complex.exp_re, Complex.exp_im,
      Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im, mul_one,
      zero_mul, add_zero, a, T]
    set E := Real.exp (b * (Real.sin b / Real.cos b))
    field_simp
    linear_combination (b * E) * htrig

private theorem phase_W (t : ℝ) : phase (W t) = (t : ℂ) * I := by
  rw [W, phase_u (B_mem t), T_B]

private theorem W_zero : W 0 = 0 := by
  have h := B_T zero_mem_J
  rw [T_zero] at h
  apply Complex.ext <;> simp [W, u, h, a]

private theorem F_nonneg (t : ℝ) : 0 ≤ F t := a_nonneg (B_mem t)

private theorem F_le {t : ℝ} (ht : 0 ≤ t) : F t ≤ t := by
  have h := congrArg norm (phase_W t)
  rw [phase, norm_mul, Complex.norm_exp, norm_mul, Complex.norm_real, Complex.norm_I,
    mul_one, Real.norm_of_nonneg ht] at h
  exact (Complex.re_le_norm _).trans (h ▸
    le_mul_of_one_le_right (norm_nonneg _) (Real.one_le_exp (F_nonneg t)))

private theorem F_zero : F 0 = 0 := congrArg Complex.re W_zero

private theorem B_nonneg {t : ℝ} (ht : 0 ≤ t) : 0 ≤ B t := by
  by_contra! h
  have hh := T_mono (B_mem t) zero_mem_J h
  rw [T_B, T_zero] at hh
  linarith

private theorem exists_F_eq {x : ℝ} (hx : 0 ≤ x) : ∃ t ≥ 0, F t = x := by
  obtain ⟨b, hb, hb0, hba⟩ := exists_a_gt x
  have ht := T_mono zero_mem_J hb hb0
  rw [T_zero] at ht
  have h : x ∈ Icc (F 0) (F (T b)) := by
    refine ⟨by rwa [F_zero], ?_⟩
    simpa [F, B_T hb] using hba.le
  obtain ⟨t, ht', he⟩ := intermediate_value_Icc ht.le
    (fun t _ => (F_analytic t).continuousAt.continuousWithinAt) h
  exact ⟨t, ht'.1, he⟩

/-! An entire primitive compares the integrals along the real axis and the curve.
The vertical segment joining the two endpoints contributes a quantity tending to zero. -/

private noncomputable def integrand (z : ℂ) : ℂ := Complex.exp (I * phase z)

private theorem exists_primitive : ∃ P : ℂ → ℂ, P 0 = 0 ∧
    ∀ z, HasDerivAt P (integrand z) z := by
  have h : Differentiable ℂ integrand := fun z =>
    (analyticAt_cexp.comp (analyticAt_const.mul (analytic_phase z))).differentiableAt
  obtain ⟨P, h0, hP⟩ := h.isExactOn_univ.with_val_at 0 0
  exact ⟨P, h0, fun z => hP z (mem_univ _)⟩

private theorem integrand_W (t : ℝ) :
    integrand (W t) = (Real.exp (-t) : ℂ) := by
  rw [integrand, phase_W, Complex.ofReal_exp, Complex.ofReal_neg]
  congr 1
  calc
    I * ((t : ℂ) * I) = t * (I * I) := by ring
    _ = -(t : ℂ) := by rw [Complex.I_mul_I, mul_neg, mul_one]

private theorem laplace_identity {P : ℂ → ℂ} (h0 : P 0 = 0)
    (hP : ∀ z, HasDerivAt P (integrand z) z) (R : ℝ) :
    (P (W R)).re = Real.exp (-R) * F R +
      ∫ t in (0 : ℝ)..R, Real.exp (-t) * F t := by
  have h (t : ℝ) : HasDerivAt (fun t => (P (W t)).re)
      (Real.exp (-t) * (deriv W t).re) t := by
    have hh := (hP (W t)).scomp t (W_analytic t).differentiableAt.hasDerivAt
    rw [integrand_W] at hh
    have hhh := Complex.reCLM.hasFDerivAt.comp_hasDerivAt t hh
    simpa only [Function.comp_def, Complex.reCLM_apply, smul_eq_mul, Complex.mul_re,
      Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero, mul_comm] using hhh
  have hF (t : ℝ) : HasDerivAt F (deriv W t).re t :=
    Complex.reCLM.hasFDerivAt.comp_hasDerivAt t
      (W_analytic t).differentiableAt.hasDerivAt
  have H (t : ℝ) : HasDerivAt (fun t => (P (W t)).re - Real.exp (-t) * F t)
      (Real.exp (-t) * F t) t := by
    have he := (Real.hasDerivAt_exp (-t)).comp t (hasDerivAt_id t).neg
    exact ((h t).sub (he.mul (hF t))).congr_deriv (by simp)
  have hc : Continuous (fun t : ℝ => Real.exp (-t) * F t) :=
    (Real.continuous_exp.comp continuous_neg).mul
      (continuous_iff_continuousAt.mpr fun t => (F_analytic t).continuousAt)
  have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => H t)
    (hc.intervalIntegrable 0 R)
  rw [W_zero, h0, Complex.zero_re, F_zero, mul_zero, sub_zero, sub_zero] at hFTC
  linarith

private theorem laplace_integrable :
    IntegrableOn (fun t : ℝ => Real.exp (-t) * F t) (Ioi 0) := by
  have hd : IntegrableOn (fun t : ℝ => Real.exp (-t) * t) (Ioi 0) := by
    have hh := Real.GammaIntegral_convergent (s := 2) (by norm_num)
    rw [show (2 : ℝ) - 1 = 1 by norm_num] at hh
    simpa only [Real.rpow_one] using hh
  have hc : Continuous (fun t : ℝ => Real.exp (-t) * F t) :=
    (Real.continuous_exp.comp continuous_neg).mul
      (continuous_iff_continuousAt.mpr fun t => (F_analytic t).continuousAt)
  apply hd.mono' hc.aestronglyMeasurable
  filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioi] with t ht
  rw [Real.norm_of_nonneg (mul_nonneg (Real.exp_pos _).le (F_nonneg t))]
  exact mul_le_mul_of_nonneg_left (F_le (le_of_lt ht)) (Real.exp_pos _).le

private theorem laplace_boundary :
    Tendsto (fun t : ℝ => Real.exp (-t) * F t) atTop (𝓝 0) := by
  refine squeeze_zero' (.of_forall fun t => mul_nonneg (Real.exp_pos _).le (F_nonneg t))
    ((eventually_ge_atTop (0 : ℝ)).mono fun t ht =>
      mul_le_mul_of_nonneg_left (F_le ht) (Real.exp_pos _).le) ?_
  simpa [mul_comm] using Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1

private theorem vertical_bound {P : ℂ → ℂ}
    (hP : ∀ z, HasDerivAt P (integrand z) z)
    {A b : ℝ} (hA : 0 < A) (hb : 0 ≤ b) (hb' : b ≤ Real.pi / 2) :
    ‖P ((A : ℂ) + (b : ℂ) * I) - P (A : ℂ)‖ ≤ ((2 / Real.pi) * A)⁻¹ := by
  let L : ℝ → ℂ := fun y => (A : ℂ) + (y : ℂ) * I
  let c : ℝ := (2 / Real.pi) * A
  have hc : 0 < c := by unfold c; positivity
  have dL (y : ℝ) : HasDerivAt L I y := by
    have he : HasDerivAt (fun y : ℝ => (y : ℂ)) 1 y :=
      Complex.ofRealCLM.hasFDerivAt.hasDerivAt
    simpa [L] using (he.mul_const I).const_add (A : ℂ)
  have hD (y : ℝ) : HasDerivAt (fun y => P (L y)) (I * integrand (L y)) y :=
    (hP (L y)).scomp y (dL y)
  have hf : Continuous (fun y => I * integrand (L y)) := by
    unfold integrand phase L
    fun_prop
  have hE : Continuous (fun y : ℝ => Real.exp (-(c * y))) := by fun_prop
  have heq : (∫ y in (0 : ℝ)..b, I * integrand (L y)) = P (L b) - P (A : ℂ) := by
    simpa [L] using intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun y _ => hD y) (hf.intervalIntegrable 0 b)
  change ‖P (L b) - P (A : ℂ)‖ ≤ c⁻¹
  rw [← heq]
  calc
    ‖∫ y in (0 : ℝ)..b, I * integrand (L y)‖ ≤
        ∫ y in (0 : ℝ)..b, ‖I * integrand (L y)‖ :=
      intervalIntegral.norm_integral_le_integral_norm hb
    _ ≤ ∫ y in (0 : ℝ)..b, Real.exp (-(c * y)) := by
      refine intervalIntegral.integral_mono_on hb (hf.norm.intervalIntegrable 0 b)
        (hE.intervalIntegrable 0 b) fun y hy => ?_
      have hy' := hy.2.trans hb'
      have hs := Real.mul_le_sin hy.1 hy'
      have hcos : 0 ≤ Real.cos y :=
        Real.cos_nonneg_of_mem_Icc ⟨by linarith [hy.1, Real.pi_pos], hy'⟩
      have hsmall : c * y ≤ A * Real.sin y + y * Real.cos y := by
        have hs' := mul_le_mul_of_nonneg_left hs hA.le
        have hprod := mul_nonneg hy.1 hcos
        dsimp [c]
        linarith
      have hn : 0 ≤ A * Real.sin y + y * Real.cos y :=
        (mul_nonneg hc.le hy.1).trans hsmall
      have hh := hsmall.trans (le_mul_of_one_le_left hn (Real.one_le_exp hA.le))
      rw [norm_mul, Complex.norm_I, one_mul, integrand, Complex.norm_exp, Real.exp_le_exp]
      simp only [phase, L, Complex.mul_re, Complex.mul_im, Complex.exp_re,
        Complex.exp_im, Complex.add_re, Complex.add_im, Complex.ofReal_re, Complex.ofReal_im,
        Complex.I_re, Complex.I_im, zero_mul, mul_zero, add_zero, zero_add, sub_zero, mul_one,
        zero_sub]
      linarith
    _ ≤ c⁻¹ := by
      have hd (y : ℝ) : HasDerivAt (fun y : ℝ => Real.exp (-(c * y)) / (-c))
          (Real.exp (-(c * y))) y := by
        have hh := ((Real.hasDerivAt_exp (-(c * y))).comp y
          ((hasDerivAt_id y).const_mul c).neg).div_const (-c)
        exact hh.congr_deriv (by simp [hc.ne'])
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun y _ => hd y)
        (hE.intervalIntegrable 0 b)]
      simp only [mul_zero, neg_zero, Real.exp_zero, div_neg]
      rw [sub_neg_eq_add, add_comm, one_div]
      linarith [show 0 ≤ Real.exp (-(c * b)) / c from by positivity]

private theorem original_integral {P : ℂ → ℂ} (h0 : P 0 = 0)
    (hP : ∀ z, HasDerivAt P (integrand z) z)
    {ε : ℝ} (hε : 0 < ε) (hε' : ε ≤ 1) :
    (∫ x in ε..(1 : ℝ), Real.cos (Real.log x / x) / x) =
      (P ((-Real.log ε : ℝ) : ℂ)).re := by
  have hd (x : ℝ) (hx : 0 < x) : HasDerivAt
      (fun x : ℝ => - (P ((-Real.log x : ℝ) : ℂ)).re)
      (Real.cos (Real.log x / x) / x) x := by
    have h := (hP (↑(-Real.log x))).real_of_complex.comp x (Real.hasDerivAt_log hx.ne').neg
    have hcos : (integrand (↑(-Real.log x))).re = Real.cos (Real.log x / x) := by
      have he := Real.exp_log hx
      simp only [integrand, phase, ← Complex.ofReal_exp, ← Complex.ofReal_mul,
        Complex.exp_re, Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im,
        Complex.ofReal_re, Complex.ofReal_im, zero_mul, mul_zero, sub_zero, zero_add,
        one_mul, Real.exp_zero, Real.exp_neg, he, neg_mul, Real.cos_neg, div_eq_mul_inv]
    exact h.neg.congr_deriv (by rw [hcos]; ring)
  have hc : ContinuousOn (fun x : ℝ => Real.cos (Real.log x / x) / x) [[ε, (1 : ℝ)]] := by
    rw [uIcc_of_le hε']
    intro x hx
    have hp : x ≠ 0 := (hε.trans_le hx.1).ne'
    have hlog : ContinuousAt (fun y : ℝ => Real.log y / y) x :=
      (Real.continuousAt_log hp).div continuousAt_id hp
    exact ((Real.continuous_cos.continuousAt.comp hlog).div continuousAt_id hp).continuousWithinAt
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x hx =>
    hd x (hε.trans_le (uIcc_of_le hε' ▸ hx).1)) (hc.intervalIntegrable)]
  simp [h0]

private theorem same_limits : ∃ S : ℝ,
      Tendsto (fun R : ℝ => ∫ t in (0 : ℝ)..R, Real.exp (-t) * F t) atTop (𝓝 S) ∧
      Tendsto (fun ε : ℝ => ∫ x in ε..(1 : ℝ), Real.cos (Real.log x / x) / x)
        (𝓝[>] (0 : ℝ)) (𝓝 S) := by
  obtain ⟨P, h0, hP⟩ := exists_primitive
  let S := ∫ t in Ioi (0 : ℝ), Real.exp (-t) * F t
  have hL : Tendsto (fun R : ℝ => ∫ t in (0 : ℝ)..R, Real.exp (-t) * F t) atTop (𝓝 S) :=
    intervalIntegral_tendsto_integral_Ioi 0 laplace_integrable tendsto_id
  have hW : Tendsto (fun t : ℝ => (P (W t)).re) atTop (𝓝 S) := by
    simpa only [zero_add, ← laplace_identity h0 hP] using laplace_boundary.add hL
  let Q : ℝ → ℝ := fun x => if hx : 0 ≤ x then Classical.choose (exists_F_eq hx) else 0
  have hQ {x : ℝ} (hx : 0 ≤ x) : 0 ≤ Q x ∧ F (Q x) = x := by
    simpa only [Q, dif_pos hx] using Classical.choose_spec (exists_F_eq hx)
  have hQt : Tendsto Q atTop atTop := by
    refine tendsto_atTop.2 fun x => ((eventually_ge_atTop (max 0 x))).mono ?_
    intro y hy
    have hy' := hQ ((le_max_left 0 x).trans hy)
    have hh := F_le hy'.1
    rw [hy'.2] at hh
    exact (le_max_right 0 x).trans (hy.trans hh)
  have hbound : Tendsto
      (fun x : ℝ => P (W (Q x)) - P (x : ℂ)) atTop (𝓝 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    refine squeeze_zero' (g := fun x : ℝ => ((2 / Real.pi) * x)⁻¹)
      (.of_forall fun _ => norm_nonneg _)
      ((eventually_gt_atTop (0 : ℝ)).mono fun x hx => ?_) ?_
    · have hq := hQ hx.le
      have hw : W (Q x) = (x : ℂ) + (B (Q x) : ℂ) * I := by
        have hreal : a (B (Q x)) = x := hq.2
        apply Complex.ext <;> simp [Complex.mul_re, Complex.mul_im, W, u, hreal]
      rw [hw]
      exact vertical_bound hP hx (B_nonneg hq.1) (B_mem _).2.le
    · exact tendsto_inv_atTop_zero.comp
        (tendsto_id.const_mul_atTop (div_pos (by norm_num) Real.pi_pos))
  have hdiff : Tendsto (fun x : ℝ => (P (W (Q x))).re - (P (x : ℂ)).re) atTop (𝓝 0) := by
    simpa only [Function.comp_def, Complex.sub_re, Complex.zero_re] using
      (Complex.continuous_re.tendsto 0).comp hbound
  have hreal : Tendsto (fun x : ℝ => (P (x : ℂ)).re) atTop (𝓝 S) := by
    simpa only [Function.comp_apply, sub_zero, sub_sub_cancel] using (hW.comp hQt).sub hdiff
  refine ⟨S, hL, (hreal.comp (tendsto_neg_atBot_atTop.comp Real.tendsto_log_nhdsGT_zero)).congr' ?_⟩
  have he : ∀ᶠ ε : ℝ in 𝓝[>] (0 : ℝ), ε ∈ Ioo (0 : ℝ) 1 :=
    Ioo_mem_nhdsGT (by norm_num)
  exact he.mono fun ε hε => (original_integral h0 hP hε.1 hε.2.le).symm

private theorem phase_zero : phase 0 = 0 := by simp [phase]

private theorem phase_ne_zero {z : ℂ} (hz : z ≠ 0) : phase z ≠ 0 :=
  mul_ne_zero hz (Complex.exp_ne_zero z)

private noncomputable def phase' (z : ℂ) : ℂ := (1 + z) * Complex.exp z

private theorem analytic_phase' (z : ℂ) : AnalyticAt ℂ phase' z :=
  (analyticAt_const.add analyticAt_id).mul analyticAt_cexp

private theorem small_disks {p : ℂ → Prop} (hp : ∀ᶠ z in 𝓝 (0 : ℂ), p z) :
    ∀ᶠ r : ℝ in 𝓝[>] (0 : ℝ), ∀ z ∈ Metric.closedBall (0 : ℂ) r, p z := by
  obtain ⟨ε, hε, h⟩ := Metric.eventually_nhds_iff.mp hp
  have he : ∀ᶠ r : ℝ in 𝓝[>] (0 : ℝ), r ∈ Ioo (0 : ℝ) ε := Ioo_mem_nhdsGT hε
  exact he.mono fun r hr z hz => h ((Metric.mem_closedBall.mp hz).trans_lt hr.2)

private theorem sphere_ne_zero {r : ℝ} (hr : 0 < r) {z : ℂ}
    (hz : z ∈ Metric.sphere (0 : ℂ) r) : z ≠ 0 := by
  rintro rfl
  simp [hr.ne] at hz

private theorem integrate_pole_derivative {r : ℝ} (hr : 0 < r) (k : ℕ) :
    (∮ z in C(0, r), phase' z / phase z ^ (k + 2)) = 0 := by
  let m : ℤ := -((k : ℤ) + 1)
  have hm : (m : ℂ) ≠ 0 := by
    exact_mod_cast (show m ≠ 0 by dsimp [m]; omega)
  apply circleIntegral.integral_eq_zero_of_hasDerivWithinAt
    (f := fun z => phase z ^ m / (m : ℂ)) hr.le
  intro z hz
  have hn := phase_ne_zero (sphere_ne_zero hr hz)
  have hd := ((hasDerivAt_zpow m (phase z) (.inl hn)).comp z (deriv_phase z)).div_const (m : ℂ)
  refine (hd.congr_deriv ?_).hasDerivWithinAt
  change (m : ℂ) * phase z ^ (m - 1) * phase' z / (m : ℂ) = _
  have he : m - 1 = -((k + 2 : ℕ) : ℤ) := by dsimp [m]; omega
  rw [he, zpow_neg, zpow_natCast]
  field_simp [hm, hn]

/-! For the Taylor coefficient of degree `k`, pull back the Cauchy kernel by `phase`.
A divided difference lowers the pole order, and each higher-order constant term is
the derivative of a negative power of `phase`. -/

private noncomputable def pull (h : ℂ → ℂ) (k : ℕ) (z : ℂ) : ℂ :=
  phase' z * h (phase z) / phase z ^ (k + 1)

private theorem pull_residue {h : ℂ → ℂ} {p : FormalMultilinearSeries ℂ ℂ ℂ}
    (hp : HasFPowerSeriesAt h p 0) (k : ℕ) :
    ∀ᶠ r : ℝ in 𝓝[>] (0 : ℝ),
      (∮ z in C(0, r), pull h k z) = (2 * (Real.pi : ℂ) * I) * p.coeff k := by
  have hpos : ∀ᶠ r : ℝ in 𝓝[>] (0 : ℝ), 0 < r := eventually_mem_nhdsWithin
  induction k generalizing h p with
  | zero =>
    let H : ℂ → ℂ := fun z => (1 + z) * h (phase z)
    have hH : AnalyticAt ℂ H 0 := by
      exact (analyticAt_const.add analyticAt_id).mul
        ((phase_zero.symm ▸ hp.analyticAt : AnalyticAt ℂ h (phase 0)).comp (analytic_phase 0))
    filter_upwards [hpos, small_disks hH.eventually_analyticAt] with r hr hA
    have hC : DifferentiableOn ℂ H (Metric.closedBall 0 r) :=
      fun z hz => (hA z hz).differentiableAt.differentiableWithinAt
    have hm : (0 : ℂ) ∈ Metric.ball 0 r := Metric.mem_ball_self hr
    calc
      (∮ z in C(0, r), pull h 0 z) =
          ∮ z in C(0, r), (z - 0)⁻¹ • H z := by
        apply circleIntegral.integral_congr hr.le
        intro z hz
        simp only [pull, Nat.zero_add, pow_one, H, phase, phase', sub_zero, smul_eq_mul]
        field_simp [sphere_ne_zero hr hz, Complex.exp_ne_zero z]
      _ = _ := by
        rw [hC.circleIntegral_sub_inv_smul hm]
        simp only [H, phase_zero, add_zero, one_mul, smul_eq_mul]
        rw [FormalMultilinearSeries.coeff, hp.coeff_zero]
  | succ k ih =>
    let h₁ := dslope h 0
    have hp₁ : HasFPowerSeriesAt h₁ p.fslope 0 := hp.has_fpower_series_dslope_fslope
    have ha : AnalyticAt ℂ (h₁ ∘ phase) 0 :=
      (phase_zero.symm ▸ hp₁.analyticAt : AnalyticAt ℂ h₁ (phase 0)).comp (analytic_phase 0)
    filter_upwards [hpos, ih hp₁, small_disks ha.eventually_analyticAt] with r hr hi hA
    have hC₁ : ContinuousOn (fun z => h 0 * (phase' z / phase z ^ (k + 2)))
        (Metric.sphere 0 r) := by
      intro z hz
      exact ((analytic_phase' z).continuousAt.div
        ((analytic_phase z).continuousAt.pow _) (pow_ne_zero _ (phase_ne_zero
          (sphere_ne_zero hr hz)))).const_mul _ |>.continuousWithinAt
    have hC₂ : ContinuousOn (pull h₁ k) (Metric.sphere 0 r) := by
      intro z hz
      exact (((analytic_phase' z).continuousAt.mul (hA z
        (Metric.sphere_subset_closedBall hz)).continuousAt).div
          ((analytic_phase z).continuousAt.pow _) (pow_ne_zero _ (phase_ne_zero
            (sphere_ne_zero hr hz)))).continuousWithinAt
    calc
      (∮ z in C(0, r), pull h (k + 1) z) =
          ∮ z in C(0, r), h 0 * (phase' z / phase z ^ (k + 2)) + pull h₁ k z := by
        apply circleIntegral.integral_congr hr.le
        intro z hz
        have hn := phase_ne_zero (sphere_ne_zero hr hz)
        have hs : h (phase z) = h 0 + phase z * h₁ (phase z) := by
          have hh := sub_smul_dslope h 0 (phase z)
          simp only [sub_zero, smul_eq_mul] at hh
          exact (eq_add_of_sub_eq' hh.symm)
        simp only [pull, hs]
        rw [pow_succ (phase z) (k + 1)]
        field_simp
      _ = _ := by
        rw [circleIntegral.integral_add (hC₁.circleIntegrable hr.le) (hC₂.circleIntegrable hr.le),
          circleIntegral.integral_const_mul, integrate_pole_derivative hr, mul_zero, zero_add, hi,
          FormalMultilinearSeries.coeff_fslope]

private theorem coeff_eq_iteratedDeriv {h : ℂ → ℂ} {p : FormalMultilinearSeries ℂ ℂ ℂ}
    (hp : HasFPowerSeriesAt h p 0) (k : ℕ) :
    p.coeff k = iteratedDeriv k h 0 / (k.factorial : ℂ) := by
  obtain ⟨r, hr⟩ := hp
  have he := hr.factorial_smul (1 : ℂ) k
  rw [iteratedFDeriv_apply_eq_iteratedDeriv_mul_prod] at he
  simp only [Finset.prod_const_one, ← Nat.cast_smul_eq_nsmul ℂ, smul_eq_mul, one_mul] at he
  change (k.factorial : ℂ) * p.coeff k = _ at he
  exact (eq_div_iff (by exact_mod_cast k.factorial_ne_zero)).mpr (by rw [mul_comm, he])

/-- The Taylor coefficients of the local inverse of `z ↦ z * exp z`. -/
private theorem inverse_coefficients {V : ℂ → ℂ}
    (hV : AnalyticAt ℂ V 0) (hleft : ∀ᶠ z in 𝓝 (0 : ℂ), V (phase z) = z)
    {p : FormalMultilinearSeries ℂ ℂ ℂ} (hp : HasFPowerSeriesAt V p 0) (k : ℕ) :
    p.coeff (k + 1) = (-(k + 1 : ℕ) : ℂ) ^ k / ((k + 1).factorial : ℂ) := by
  obtain ⟨q, hq⟩ := hV.deriv
  let E : ℂ → ℂ := fun z => Complex.exp ((-(k + 1 : ℕ) : ℂ) * z)
  have hD : ∀ᶠ z in 𝓝 (0 : ℂ), AnalyticAt ℂ V (phase z) := by
    have hh : Tendsto phase (𝓝 0) (𝓝 (phase 0)) := (analytic_phase 0).continuousAt
    rw [phase_zero] at hh
    exact hh.eventually hV.eventually_analyticAt
  have hprod : ∀ᶠ z in 𝓝 (0 : ℂ), phase' z * deriv V (phase z) = 1 := by
    have hh : V ∘ phase =ᶠ[𝓝 (0 : ℂ)] id := hleft
    filter_upwards [hh.eventuallyEq_nhds, hD] with z hz ha
    have hd := ha.differentiableAt.hasDerivAt.comp z (deriv_phase z)
    simpa [phase', mul_comm, hd.deriv] using hz.deriv_eq
  have hev := (pull_residue hq k).and (small_disks hprod)
  have he : ∀ᶠ r : ℝ in 𝓝[>] (0 : ℝ), 0 < r := eventually_mem_nhdsWithin
  obtain ⟨r, ⟨hr, hval⟩, hr₀⟩ := (hev.and he).exists
  have hE : DifferentiableOn ℂ E (Metric.closedBall 0 r) := fun z _ =>
    (analyticAt_cexp.comp (analyticAt_const.mul (analyticAt_id (z := z)))).differentiableAt.differentiableWithinAt
  have hI :
      (∮ z in C(0, r), pull (deriv V) k z) =
        ∮ z in C(0, r), (1 / (z - 0) ^ (k + 1)) • E z := by
    apply circleIntegral.integral_congr hr₀.le
    intro z hz
    rw [pull, hval z (Metric.sphere_subset_closedBall hz)]
    simp only [E, sub_zero, smul_eq_mul, phase, mul_pow, div_eq_mul_inv, mul_inv_rev]
    rw [neg_mul, Complex.exp_neg, Complex.exp_nat_mul]
    ring
  rw [hr, hE.circleIntegral_one_div_sub_center_pow_smul hr₀ k] at hI
  have hd : iteratedDeriv k E 0 = (-(k + 1 : ℕ) : ℂ) ^ k := by
    simp [E, iteratedDeriv_cexp_const_mul]
  rw [hd, smul_eq_mul, coeff_eq_iteratedDeriv hq] at hI
  have heq : iteratedDeriv k (deriv V) 0 / (k.factorial : ℂ) =
      (-(k + 1 : ℕ) : ℂ) ^ k / (k.factorial : ℂ) := by
    apply mul_left_cancel₀ Complex.two_pi_I_ne_zero
    rw [hI]
    ring
  have hkd : iteratedDeriv (k + 1) V 0 = (-(k + 1 : ℕ) : ℂ) ^ k := by
    rw [iteratedDeriv_succ']
    exact (div_left_inj' (by exact_mod_cast k.factorial_ne_zero)).mp heq
  rw [coeff_eq_iteratedDeriv hp, hkd]

private noncomputable def coefficient (n : ℕ) : ℝ :=
  if n = 0 then 0 else (-(n : ℝ)) ^ (n - 1) / (n.factorial : ℝ)

private theorem re_term (t c : ℝ) (n : ℕ) :
    (((t : ℂ) * I) ^ n * (c : ℂ)).re = t ^ n * c * (I ^ n).re := by
  rw [mul_pow, mul_comm _ (c : ℂ), ← mul_assoc, ← Complex.ofReal_pow, ← Complex.ofReal_mul]
  simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
  rw [mul_comm c]

private theorem odd_term (t : ℝ) (k : ℕ) :
    (((t : ℂ) * I) ^ (2 * k + 1) * (coefficient (2 * k + 1) : ℂ)).re = 0 := by
  rw [re_term, pow_succ I, pow_mul I, Complex.I_sq]
  have hc : (-1 : ℂ) ^ k = (((-1 : ℝ) ^ k : ℝ) : ℂ) := by
    rw [Complex.ofReal_pow]
    norm_num
  rw [hc]
  simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
    mul_zero, zero_mul, sub_zero]

private theorem even_term (t : ℝ) (k : ℕ) :
    (((t : ℂ) * I) ^ (2 * (k + 1)) * (coefficient (2 * (k + 1)) : ℂ)).re =
      (-1 : ℝ) ^ k * ((2 * (k + 1) : ℕ) : ℝ) ^ (2 * k + 1) *
        t ^ (2 * (k + 1)) / ((2 * (k + 1)).factorial : ℝ) := by
  rw [re_term, pow_mul I, Complex.I_sq]
  have h : (2 * (k + 1) : ℕ) ≠ 0 := by omega
  have hn : 2 * (k + 1) - 1 = 2 * k + 1 := by omega
  rw [coefficient, if_neg h, hn, neg_pow, pow_succ (-1 : ℝ) (2 * k), pow_mul (-1 : ℝ) 2 k]
  simp only [← Complex.ofReal_one, ← Complex.ofReal_neg, ← Complex.ofReal_pow, Complex.ofReal_re,
    neg_one_sq, one_pow, one_mul, pow_succ (-1 : ℝ) k]
  ring

/-- On the imaginary axis only the positive even degrees contribute to the real part. -/
private theorem borel_series :
    ∀ᶠ t : ℝ in 𝓝 (0 : ℝ),
      HasSum (fun k : ℕ =>
        (-1 : ℝ) ^ k * ((2 * (k + 1) : ℕ) : ℝ) ^ (2 * k + 1) *
          t ^ (2 * (k + 1)) / ((2 * (k + 1)).factorial : ℝ)) (F t) := by
  have hg := analytic_phase 0
  have hd : deriv phase 0 ≠ 0 := by rw [(deriv_phase 0).deriv]; simp
  let V := hg.hasStrictDerivAt.localInverse _ _ _ hd
  have hV : AnalyticAt ℂ V 0 := by
    have hh := hg.analyticAt_localInverse hd
    change AnalyticAt ℂ V (phase 0) at hh
    rwa [phase_zero] at hh
  have hleft : ∀ᶠ z in 𝓝 (0 : ℂ), V (phase z) = z :=
    hg.hasStrictDerivAt.eventually_left_inverse hd
  have hV0 : V 0 = 0 := by simpa only [phase_zero] using hleft.self_of_nhds
  obtain ⟨p, hp⟩ := hV
  have hc : ∀ n : ℕ, p.coeff n = (coefficient n : ℂ) := by
    intro n
    cases n with
    | zero => simp [coefficient, FormalMultilinearSeries.coeff, hp.coeff_zero, hV0]
    | succ k =>
      rw [inverse_coefficients hp.analyticAt hleft hp]
      simp only [coefficient, Nat.succ_ne_zero, if_false, Nat.succ_sub_one]
      push_cast
      rfl
  have hi : ContinuousAt (fun t : ℝ => (t : ℂ) * I) 0 :=
    (Complex.continuous_ofReal.mul continuous_const).continuousAt
  have ht : Tendsto (fun t : ℝ => (t : ℂ) * I) (𝓝 0) (𝓝 0) := by
    simpa [ContinuousAt] using hi
  have hW : Tendsto W (𝓝 0) (𝓝 0) := by
    have h := (W_analytic 0).continuousAt
    rwa [ContinuousAt, W_zero] at h
  have hsum : ∀ᶠ z : ℂ in 𝓝 (0 : ℂ),
      HasSum (fun n => z ^ n * (coefficient n : ℂ)) (V z) := by
    simpa only [zero_add, smul_eq_mul, hc] using (hasFPowerSeriesAt_iff.mp hp)
  filter_upwards [ht.eventually hsum, hW.eventually hleft] with t hs ht'
  rw [phase_W] at ht'
  rw [ht'] at hs
  have hreal := hs.map Complex.reCLM Complex.continuous_re
  let f : ℕ → ℝ := fun n => (((t : ℂ) * I) ^ n * (coefficient n : ℂ)).re
  let j : ℕ → ℕ := fun k => 2 * (k + 1)
  have hj : Function.Injective j := by intro m n h; dsimp [j] at h; omega
  have hf : ∀ n ∉ Set.range j, f n = 0 := by
    intro n hn
    rcases Nat.even_or_odd n with ⟨k, hk⟩ | ⟨k, hk⟩
    · obtain rfl | k := k
      · simp [show n = 0 by omega, f, coefficient]
      · exfalso
        exact hn ⟨k, by dsimp [j]; omega⟩
    · have he : n = 2 * k + 1 := by omega
      rw [he]
      exact odd_term t k
  have hy : HasSum f (F t) := hreal
  have hv := (hj.hasSum_iff hf).mpr hy
  convert hv using 1
  funext k
  exact (even_term t k).symm

end A117231

theorem OMA.solution : type_of% @OMA.S_oeis_a117231.main := by
  obtain ⟨S, hL, hR⟩ := A117231.same_limits
  exact ⟨A117231.F, S, fun t _ => A117231.F_analytic t, A117231.borel_series, hL, hR⟩
