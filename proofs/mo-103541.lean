import OMAStatements.S_mo_103541

-- Crux: For all real T, s, e, r and all integers k, if 0 < r ≤ T,
-- 0 < e ≤ 1, and e ≤ s / 2, then
-- exp (-(k : ℝ)^2 * r) * (1 + (k : ℝ)^2)
--   ≤ exp T * r^(e - 1) * (1 + (k : ℝ)^2)^(s / 2).

namespace OMA.S_mo_103541

open MeasureTheory Set Filter
open scoped ENNReal ContDiff

noncomputable section

private def rate (k : ℤ) : ℝ := (k : ℝ) ^ 2

private def heatFactor (r : ℝ) (k : ℤ) : ℝ := Real.exp (-rate k * r)

private def envelope (T e r : ℝ) : ℝ := Real.exp T * r ^ (e - 1)

private theorem weight_two (k : ℤ) : weight 2 k = 1 + rate k := by
  simp [weight, rate]

private theorem weight_pos (s : ℝ) (k : ℤ) : 0 < weight s k := by
  unfold weight
  positivity

private theorem heat_bound (T s e r : ℝ) (k : ℤ)
    (hr : 0 < r) (hrt : r ≤ T) (he : 0 < e) (he₁ : e ≤ 1) (hes : e ≤ s / 2) :
    heatFactor r k * weight 2 k ≤ envelope T e r * weight s k := by
  let b := 1 + rate k
  let p := 1 - e
  have hb : 1 ≤ b := le_add_of_nonneg_right (sq_nonneg _)
  have hb₀ : 0 < b := by linarith
  have hp : 0 ≤ p := by dsimp [p]; linarith
  have hp₁ : p ≤ 1 := by dsimp [p]; linarith
  have hbr : 0 < b * r := mul_pos hb₀ hr
  have hpow : (b * r) ^ p ≤ Real.exp (b * r) := by
    by_cases h : b * r ≤ 1
    · calc
        (b * r) ^ p ≤ 1 ^ p := Real.rpow_le_rpow hbr.le h hp
        _ ≤ Real.exp (b * r) := by simpa using Real.exp_le_exp.mpr hbr.le
    · calc
        (b * r) ^ p ≤ (b * r) ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (le_of_not_ge h) hp₁
        _ ≤ Real.exp (b * r) := by
          rw [Real.rpow_one]
          linarith [Real.add_one_le_exp (b * r)]
  have hexp : Real.exp r * Real.exp (-(b * r)) = heatFactor r k := by
    rw [← Real.exp_add, heatFactor]
    congr 1
    dsimp [b]
    ring
  have hscale : (b * r) ^ p * r ^ (-p) = b ^ p := by
    rw [Real.mul_rpow hb₀.le hr.le, mul_assoc, ← Real.rpow_add hr]
    simp
  have hkernel : heatFactor r k * b ^ p ≤ envelope T e r := by
    calc
      heatFactor r k * b ^ p =
          Real.exp r * (Real.exp (-(b * r)) * (b * r) ^ p) * r ^ (-p) := by
        rw [← hexp, ← hscale]
        ring
      _ ≤ Real.exp r * 1 * r ^ (-p) := by
        gcongr
        calc
          Real.exp (-(b * r)) * (b * r) ^ p ≤
              Real.exp (-(b * r)) * Real.exp (b * r) :=
            mul_le_mul_of_nonneg_left hpow (Real.exp_pos _).le
          _ = 1 := by rw [← Real.exp_add]; simp
      _ ≤ envelope T e r := by
        have hp' : -p = e - 1 := by dsimp [p]; ring
        rw [hp', mul_one, envelope]
        gcongr
  have hw : weight 2 k ≤ b ^ p * weight s k := by
    rw [weight_two]
    change b ≤ b ^ p * b ^ (s / 2)
    rw [← Real.rpow_add hb₀]
    calc
      b = b ^ (1 : ℝ) := (Real.rpow_one _).symm
      _ ≤ b ^ (p + s / 2) := Real.rpow_le_rpow_of_exponent_le hb (by
        change (1 : ℝ) ≤ 1 - e + s / 2
        linarith)
  calc
    heatFactor r k * weight 2 k ≤ heatFactor r k * (b ^ p * weight s k) :=
      mul_le_mul_of_nonneg_left hw (Real.exp_pos _).le
    _ ≤ envelope T e r * weight s k := by
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right hkernel (weight_pos s k).le

private def modeTest (k : ℤ) (x : ℝ) : ℂ := fourier (-k) (x : AddCircle period)

private def modeSlope (k : ℤ) : ℂ := -(k : ℂ) * Complex.I

private theorem modeTest_exp (k : ℤ) (x : ℝ) :
    modeTest k x = Complex.exp (modeSlope k * (x : ℂ)) := by
  rw [modeTest, fourier_coe_apply]
  apply congrArg Complex.exp
  unfold modeSlope period
  push_cast
  field_simp [show (Real.pi : ℂ) ≠ 0 by exact_mod_cast Real.pi_ne_zero]
  <;> ring

private theorem modeTest_periodic (k : ℤ) : Function.Periodic (modeTest k) period := by
  intro x
  simp only [modeTest, AddCircle.coe_add_period]

private theorem modeTest_smooth (k : ℤ) : ContDiff ℝ ∞ (modeTest k) := by
  rw [show modeTest k = _ from funext (modeTest_exp k)]
  exact (contDiff_const.mul (Complex.ofRealCLM.contDiff :
    ContDiff ℝ ∞ (fun x : ℝ => (x : ℂ)))).cexp

private theorem modeTest_deriv (k : ℤ) (x : ℝ) :
    deriv (modeTest k) x = modeSlope k * modeTest k x := by
  rw [show modeTest k = _ from funext (modeTest_exp k)]
  have h : HasDerivAt (fun y : ℝ => modeSlope k * (y : ℂ)) (modeSlope k) x := by
    simpa using (Complex.ofRealCLM.hasDerivAt (x := x)).const_mul (modeSlope k)
  simpa [mul_comm] using h.cexp.deriv

private theorem modeTest_deriv₂ (k : ℤ) :
    deriv (deriv (modeTest k)) = fun x => (-rate k) • modeTest k x := by
  funext x
  rw [show deriv (modeTest k) = _ from funext (modeTest_deriv k)]
  rw [deriv_const_mul _ ((modeTest_smooth k).differentiable (by simp) x), modeTest_deriv]
  have h : modeSlope k * modeSlope k = (↑(-rate k) : ℂ) := by
    simp only [modeSlope, rate, Complex.ofReal_neg, Complex.ofReal_pow, Complex.ofReal_intCast]
    rw [show -(k : ℂ) * Complex.I * (-(k : ℂ) * Complex.I) =
      (k : ℂ) ^ 2 * Complex.I ^ 2 by ring, Complex.I_sq]
    ring
  rw [← mul_assoc, h, Complex.real_smul]

private theorem pairing_const (v q : ℝ → ℂ) (c : ℂ) :
    pairing v (fun x => c * q x) = c * pairing v q := by
  unfold pairing
  simp_rw [mul_assoc, intervalIntegral.integral_const_mul, Complex.real_smul]
  ring

private theorem pairing_angular (v : CircleL1) (k : ℤ) :
    pairing (angular v) (modeTest k) = coeff v k := by
  rw [coeff, fourierCoeff_eq_intervalIntegral _ _ 0, zero_add]
  rfl

private def heatRhs (u f : ℝ → CircleL1) (k : ℤ) (t : ℝ) : ℂ :=
  (-rate k) • coeff (u t) k + coeff (f t) k

private theorem heat_modes {T : ℝ} {g : ℝ → ℂ} {u f : ℝ → CircleL1}
    (h : SolvesHeat T g u f) (k : ℤ) :
    IntervalIntegrable (heatRhs u f k) volume 0 T ∧
      ∀ᵐ t ∂timeMeasure T, coeff (u t) k =
        pairing g (modeTest k) + ∫ τ in (0 : ℝ)..t, heatRhs u f k τ := by
  have hm := h (modeTest k) (modeTest_periodic k) (modeTest_smooth k)
  dsimp only at hm
  simp only [modeTest_deriv₂, Complex.real_smul, pairing_const, pairing_angular] at hm
  exact hm

private theorem pairing_smooth_l2 (v : ℝ → ℂ) (vp : Function.Periodic v period)
    (vc : Continuous v) :
    ∃ V : CoeffSpace, ∀ k, V k = pairing v (modeTest k) := by
  let vC := AddCircle.liftIoc period 0 v
  have hvC : Continuous vC := AddCircle.liftIoc_zero_continuous vp.eq.symm vc.continuousOn
  have hm : MemLp vC 2 (AddCircle.haarAddCircle (T := period)) :=
    hvC.memLp_of_hasCompactSupport (HasCompactSupport.of_compactSpace vC)
  let V := hm.toLp vC
  refine ⟨(fourierBasis (T := period)).repr V, fun k => ?_⟩
  rw [fourierBasis_repr, fourierCoeff_congr_ae hm.coeFn_toLp,
    fourierCoeff_liftIoc_eq, fourierCoeffOn_eq_integral, sub_zero, zero_add]
  rfl

private theorem periodic_deriv {v : ℝ → ℂ} (vp : Function.Periodic v period)
    (vd : Differentiable ℝ v) : Function.Periodic (deriv v) period := by
  intro x
  have hs : HasDerivAt (fun y : ℝ => y + period) 1 x := (hasDerivAt_id x).add_const period
  have h := (vd (x + period)).hasDerivAt.scomp x hs
  change HasDerivAt (fun y => v (y + period)) _ x at h
  rw [vp.funext] at h
  simpa using h.deriv.symm

private theorem pairing_deriv {v q : ℝ → ℂ}
    (vp : Function.Periodic v period) (qp : Function.Periodic q period)
    (vd : Differentiable ℝ v) (qd : Differentiable ℝ q)
    (vc : Continuous (deriv v)) (qc : Continuous (deriv q)) :
    pairing (deriv v) q = -pairing v (deriv q) := by
  have h := intervalIntegral.integral_mul_deriv_eq_deriv_mul
    (fun x _ => (qd x).hasDerivAt) (fun x _ => (vd x).hasDerivAt)
    (qc.intervalIntegrable 0 period) (vc.intervalIntegrable 0 period) (a := 0) (b := period)
  rw [vp.eq, qp.eq, sub_self, zero_sub] at h
  unfold pairing
  rw [h, smul_neg]

private theorem initial_l2 (g : ℝ → ℂ) (gp : Function.Periodic g period)
    (gc : ContDiff ℝ ∞ g) :
    ∃ G : CoeffSpace, ∀ k, G k = weight 2 k • pairing g (modeTest k) := by
  have gc₁ : ContDiff ℝ ∞ (deriv g) := (contDiff_infty_iff_deriv.mp gc).2
  have gc₂ : ContDiff ℝ ∞ (deriv (deriv g)) := (contDiff_infty_iff_deriv.mp gc₁).2
  have gd := gc.differentiable (by simp)
  have gd₁ := gc₁.differentiable (by simp)
  have gp₁ := periodic_deriv gp gd
  obtain ⟨A, hA⟩ := pairing_smooth_l2 g gp gc.continuous
  obtain ⟨B, hB⟩ := pairing_smooth_l2 (deriv (deriv g))
    (periodic_deriv gp₁ gd₁) gc₂.continuous
  refine ⟨A - B, fun k => ?_⟩
  have qc := modeTest_smooth k
  have qc₁ : ContDiff ℝ ∞ (deriv (modeTest k)) := (contDiff_infty_iff_deriv.mp qc).2
  have qc₂ : ContDiff ℝ ∞ (deriv (deriv (modeTest k))) := (contDiff_infty_iff_deriv.mp qc₁).2
  have qd := qc.differentiable (by simp)
  have qp := modeTest_periodic k
  have h₁ := pairing_deriv gp₁ qp gd₁ qd gc₂.continuous qc₁.continuous
  have h₂ := pairing_deriv gp (periodic_deriv qp qd) gd (qc₁.differentiable (by simp))
    gc₁.continuous qc₂.continuous
  change A k - B k = _
  rw [hA, hB, h₁, h₂, neg_neg, modeTest_deriv₂, weight_two]
  simp only [Complex.real_smul, pairing_const]
  push_cast
  ring

private theorem real_duhamel {a c t : ℝ} {R F : ℝ → ℝ}
    (ht : 0 ≤ t) (hR : IntervalIntegrable R volume 0 t)
    (h : ∀ᵐ x : ℝ, x ∈ Ioc 0 t →
      R x = -a * (c + ∫ y in (0 : ℝ)..x, R y) + F x) :
    c + (∫ y in (0 : ℝ)..t, R y) =
      Real.exp (-(a * t)) * c + ∫ x in (0 : ℝ)..t, Real.exp (-a * (t - x)) * F x := by
  let Y := fun x => c + ∫ y in (0 : ℝ)..x, R y
  let E := fun x => Real.exp (a * x)
  have hzero : (0 : ℝ) ∈ uIcc 0 t := left_mem_uIcc
  have hY : AbsolutelyContinuousOnInterval Y 0 t :=
    (contDiff_const.contDiffOn.absolutelyContinuousOnInterval
      (f := fun _ : ℝ => c)).add
      (hR.absolutelyContinuousOnInterval_intervalIntegral hzero)
  have hE : AbsolutelyContinuousOnInterval E 0 t := by
    have hd : ContDiff ℝ 1 E := (contDiff_const.mul contDiff_id).exp
    exact hd.contDiffOn.absolutelyContinuousOnInterval
  have hd : ∀ᵐ x : ℝ, x ∈ uIoc 0 t →
      deriv (E * Y) x = E x * F x := by
    filter_upwards [hR.ae_hasDerivAt_integral, h] with x hx hEq hx'
    rw [uIoc_of_le ht] at hx'
    have hx'' : x ∈ uIcc 0 t := by
      rw [uIcc_of_le ht]
      exact ⟨hx'.1.le, hx'.2⟩
    have hDy : HasDerivAt Y (R x) x := (hx hx'' 0 hzero).const_add c
    have hDe : HasDerivAt E (Real.exp (a * x) * a) x := by
      simpa using ((hasDerivAt_id x).const_mul a).exp
    rw [(hDe.mul hDy).deriv, hEq hx']
    change E x * a * Y x + E x * (-a * Y x + F x) = E x * F x
    ring
  have hInt : (∫ x in (0 : ℝ)..t, E x * F x) = E t * Y t - c := by
    rw [← intervalIntegral.integral_congr_ae hd]
    simpa [E, Y] using (hE.mul hY).integral_deriv_eq_sub
  have hExp : Real.exp (-(a * t)) * E t = 1 := by
    rw [show E t = Real.exp (a * t) from rfl, ← Real.exp_add]
    simp
  have hKernel : Real.exp (-(a * t)) * (∫ x in (0 : ℝ)..t, E x * F x) =
      ∫ x in (0 : ℝ)..t, Real.exp (-a * (t - x)) * F x := by
    rw [← intervalIntegral.integral_const_mul]
    congr 1
    funext x
    rw [← mul_assoc, show E x = Real.exp (a * x) from rfl, ← Real.exp_add]
    congr 2
    ring
  change Y t = _
  calc
    Y t = Real.exp (-(a * t)) * (E t * Y t) := by rw [← mul_assoc, hExp, one_mul]
    _ = _ := by rw [← hKernel, hInt]; ring

private theorem complex_duhamel {a t : ℝ} {c : ℂ} {R F : ℝ → ℂ}
    (ht : 0 ≤ t) (hR : IntervalIntegrable R volume 0 t)
    (hF : IntervalIntegrable F volume 0 t)
    (h : ∀ᵐ x : ℝ, x ∈ Ioc 0 t →
      R x = (-a) • (c + ∫ y in (0 : ℝ)..x, R y) + F x) :
    c + (∫ y in (0 : ℝ)..t, R y) =
      Real.exp (-(a * t)) • c + ∫ x in (0 : ℝ)..t, Real.exp (-a * (t - x)) • F x := by
  have project (L : ℂ →L[ℝ] ℝ) : L (c + ∫ y in (0 : ℝ)..t, R y) =
      L (Real.exp (-(a * t)) • c +
        ∫ x in (0 : ℝ)..t, Real.exp (-a * (t - x)) • F x) := by
    have hi : IntervalIntegrable (fun x => L (R x)) volume 0 t :=
      ⟨L.integrable_comp hR.1, L.integrable_comp hR.2⟩
    have he : ∀ᵐ x : ℝ, x ∈ Ioc 0 t →
        L (R x) = -a * (L c + ∫ y in (0 : ℝ)..x, L (R y)) + L (F x) := by
      filter_upwards [h] with x hx hx'
      have hRx := hR.mono_set (by
        rw [uIcc_of_le hx'.1.le, uIcc_of_le ht]
        exact Icc_subset_Icc_right hx'.2)
      rw [hx hx', map_add, map_smul, map_add, L.intervalIntegral_comp_comm hRx]
      rfl
    have hfKernel := hF.continuousOn_smul
      (((continuous_const.mul (continuous_const.sub continuous_id)).rexp).continuousOn
        (f := fun x : ℝ => Real.exp (-a * (t - x))))
    have hD := real_duhamel ht hi he
    rw [map_add, map_add, map_smul, ← L.intervalIntegral_comp_comm hR,
      ← L.intervalIntegral_comp_comm hfKernel]
    simpa only [map_smul, smul_eq_mul] using hD
  exact Complex.ext (project Complex.reCLM) (project Complex.imCLM)

private def coeffEval (k : ℤ) : CoeffSpace →L[ℝ] ℂ :=
  LinearMap.mkContinuous
    { toFun := fun v => v k
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
    1 (fun v => by
      change ‖v k‖ ≤ 1 * ‖v‖
      rw [one_mul]
      exact lp.norm_apply_le_norm (by norm_num : (2 : ℝ≥0∞) ≠ 0) v k)

private theorem measurable_l2 {μ : Measure ℝ} {V : ℝ → CoeffSpace}
    (h : ∀ k, AEStronglyMeasurable (fun t => V t k) μ) : AEStronglyMeasurable V μ := by
  let trunc (K : Finset ℤ) (t : ℝ) : CoeffSpace := ∑ k ∈ K, lp.single 2 k (V t k)
  apply aestronglyMeasurable_of_tendsto_ae (atTop : Filter (Finset ℤ)) (f := trunc)
  · intro K
    unfold trunc
    let term (k : ℤ) (t : ℝ) : CoeffSpace := lp.single 2 k (V t k)
    have hsum : (∑ k ∈ K, term k) = (fun t => ∑ k ∈ K, term k t) := by
      funext t
      exact Finset.sum_apply t K term
    change AEStronglyMeasurable (fun t => ∑ k ∈ K, term k t) μ
    rw [← hsum]
    exact Finset.aestronglyMeasurable_sum K (fun k _ =>
      (lp.singleContinuousLinearMap ℝ (fun _ : ℤ => ℂ) 2 k).continuous.comp_aestronglyMeasurable
        (h k))
  · exact ae_of_all μ fun t =>
      lp.hasSum_single (by norm_num : (2 : ℝ≥0∞) ≠ ⊤) (V t)

private def diag (m : ℤ → ℝ) (v : CoeffSpace) : CoeffSpace := by
  classical
  exact if h : Memℓp (fun k => m k • v k) 2 then ⟨_, h⟩ else 0

private theorem diag_spec (m : ℤ → ℝ) (v : CoeffSpace) {C : ℝ} (hC : 0 ≤ C)
    (hm : ∀ k, |m k| ≤ C) :
    (∀ k, diag m v k = m k • v k) ∧ ‖diag m v‖ ≤ C * ‖v‖ := by
  have hp : 0 < (2 : ℝ≥0∞).toReal := by norm_num
  have htwo : (2 : ℝ≥0∞).toReal = 2 := by norm_num
  have hs := (memℓp_gen_iff hp).1 (lp.memℓp v)
  have hv := lp.norm_rpow_eq_tsum hp v
  simp only [htwo, Real.rpow_two] at hs hv
  have hsum (K : Finset ℤ) : ∑ k ∈ K, ‖m k • v k‖ ^ (2 : ℝ≥0∞).toReal ≤
      (C * ‖v‖) ^ (2 : ℝ≥0∞).toReal := by
    simp only [htwo, Real.rpow_two]
    calc
      ∑ k ∈ K, ‖m k • v k‖ ^ 2 ≤ ∑ k ∈ K, C ^ 2 * ‖v k‖ ^ 2 := by
        apply Finset.sum_le_sum
        intro k _
        rw [norm_smul, Real.norm_eq_abs, ← mul_pow]
        exact pow_le_pow_left₀ (mul_nonneg (abs_nonneg _) (norm_nonneg _))
          (mul_le_mul_of_nonneg_right (hm k) (norm_nonneg _)) 2
      _ ≤ _ := by
        rw [← Finset.mul_sum, mul_pow, hv]
        exact mul_le_mul_of_nonneg_left
          (hs.sum_le_tsum K (fun k _ => sq_nonneg _)) (sq_nonneg C)
  have hmem : Memℓp (fun k => m k • v k) 2 := memℓp_gen' hsum
  unfold diag
  rw [dif_pos hmem]
  exact ⟨fun _ => rfl, lp.norm_le_of_forall_sum_le hp (mul_nonneg hC (norm_nonneg _)) hsum⟩

private def forcingMultiplier (T s r : ℝ) (k : ℤ) : ℝ :=
  if 0 < r ∧ r ≤ T then heatFactor r k * weight 2 k / weight s k else 0

private theorem forcing_spec (T s e r : ℝ) (v : CoeffSpace)
    (he : 0 < e) (he₁ : e ≤ 1) (hes : e ≤ s / 2) :
    (∀ k, diag (forcingMultiplier T s r) v k = forcingMultiplier T s r k • v k) ∧
      ‖diag (forcingMultiplier T s r) v‖ ≤ envelope T e |r| * ‖v‖ := by
  apply diag_spec _ _ (by unfold envelope; positivity)
  intro k
  by_cases hr : 0 < r ∧ r ≤ T
  · have hp : 0 ≤ heatFactor r k * weight 2 k / weight s k :=
      div_nonneg (mul_nonneg (Real.exp_pos _).le (weight_pos 2 k).le) (weight_pos s k).le
    rw [forcingMultiplier, if_pos hr, abs_of_nonneg hp, abs_of_pos hr.1]
    exact (div_le_iff₀ (weight_pos s k)).2 (heat_bound T s e r k hr.1 hr.2 he he₁ hes)
  · simp only [forcingMultiplier, if_neg hr, abs_zero]
    unfold envelope
    positivity

private theorem forcing_measurable (T s e t : ℝ) {F : ℝ → CoeffSpace} {μ : Measure ℝ}
    (he : 0 < e) (he₁ : e ≤ 1) (hes : e ≤ s / 2) (hF : AEStronglyMeasurable F μ) :
    AEStronglyMeasurable (fun x => diag (forcingMultiplier T s (t - x)) (F x)) μ := by
  apply measurable_l2
  intro k
  have hmk : Measurable (fun x => forcingMultiplier T s (t - x) k) := by
    unfold forcingMultiplier heatFactor
    apply Measurable.ite
    · exact (measurableSet_lt measurable_const (measurable_const.sub measurable_id)).inter
        (measurableSet_le (measurable_const.sub measurable_id) measurable_const)
    · fun_prop
    · exact measurable_const
  have hFk := (coeffEval k).continuous.comp_aestronglyMeasurable hF
  exact (hmk.aestronglyMeasurable.smul hFk).congr
    (ae_of_all μ fun x => ((forcing_spec T s e (t - x) (F x) he he₁ hes).1 k).symm)

private theorem envelope_integrable (T e t : ℝ) (he : 0 < e) :
    IntervalIntegrable (envelope T e) volume 0 t :=
  (intervalIntegral.intervalIntegrable_rpow' (by linarith : -1 < e - 1)).const_mul (Real.exp T)

private theorem envelope_nonneg (T e r : ℝ) (hr : 0 ≤ r) : 0 ≤ envelope T e r :=
  mul_nonneg (Real.exp_pos _).le (Real.rpow_nonneg hr _)

private theorem forcing_integral {T s e t M : ℝ} {F : ℝ → CoeffSpace}
    (he : 0 < e) (he₁ : e ≤ 1) (hes : e ≤ s / 2) (ht : t ∈ Icc 0 T)
    (hF : AEStronglyMeasurable F (timeMeasure T)) (hM₀ : 0 ≤ M)
    (hM : ∀ᵐ x ∂timeMeasure T, ‖F x‖ ≤ M) :
    let W := fun x => diag (forcingMultiplier T s (t - x)) (F x)
    IntervalIntegrable W volume 0 t ∧
      ‖∫ x in (0 : ℝ)..t, W x‖ ≤ M * ∫ x in (0 : ℝ)..T, envelope T e x := by
  dsimp only
  let W := fun x => diag (forcingMultiplier T s (t - x)) (F x)
  let B := fun x => M * envelope T e (t - x)
  have hμ : volume.restrict (Icc 0 t) ≤ timeMeasure T :=
    Measure.restrict_mono (Icc_subset_Icc_right ht.2) le_rfl
  have hB : IntervalIntegrable B volume 0 t := by
    simpa [B] using (((envelope_integrable T e t he).const_mul M).comp_sub_left t).symm
  have hle : ∀ᵐ x ∂volume.restrict (Icc 0 t), ‖W x‖ ≤ B x := by
    filter_upwards [ae_restrict_mem measurableSet_Icc, ae_mono hμ hM] with x hx hm
    have hr : 0 ≤ t - x := sub_nonneg.mpr hx.2
    have hb := (forcing_spec T s e (t - x) (F x) he he₁ hes).2
    rw [abs_of_nonneg hr] at hb
    calc
      ‖W x‖ ≤ envelope T e (t - x) * ‖F x‖ := hb
      _ ≤ envelope T e (t - x) * M := mul_le_mul_of_nonneg_left hm (envelope_nonneg T e _ hr)
      _ = B x := mul_comm _ _
  have hW : IntervalIntegrable W volume 0 t :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le ht.1).2
      (((intervalIntegrable_iff_integrableOn_Icc_of_le ht.1).1 hB).mono'
        (forcing_measurable T s e t he he₁ hes (hF.mono_measure hμ)) hle)
  refine ⟨hW, ?_⟩
  change ‖∫ x in (0 : ℝ)..t, W x‖ ≤ _
  calc
    ‖∫ x in (0 : ℝ)..t, W x‖ ≤ ∫ x in (0 : ℝ)..t, ‖W x‖ :=
      intervalIntegral.norm_integral_le_integral_norm ht.1
    _ ≤ ∫ x in (0 : ℝ)..t, B x :=
      intervalIntegral.integral_mono_ae_restrict ht.1 hW.norm hB hle
    _ = M * ∫ x in (0 : ℝ)..t, envelope T e x := by
      change (∫ x in (0 : ℝ)..t, M * envelope T e (t - x)) = _
      rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_comp_sub_left]
      simp
    _ ≤ M * ∫ x in (0 : ℝ)..T, envelope T e x := by
      apply mul_le_mul_of_nonneg_left _ hM₀
      refine intervalIntegral.integral_mono_interval le_rfl ht.1 ht.2 ?_
        (envelope_integrable T e T he)
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
      exact envelope_nonneg T e x hx.1.le

private theorem forcing_coeff {T s e t : ℝ} {F : ℝ → CoeffSpace} {f : ℝ → CircleL1}
    (he : 0 < e) (he₁ : e ≤ 1) (hes : e ≤ s / 2) (ht : t ∈ Icc 0 T)
    (hF : ∀ᵐ x ∂timeMeasure T, ∀ k, F x k = weight s k • coeff (f x) k)
    (hW : IntervalIntegrable (fun x => diag (forcingMultiplier T s (t - x)) (F x)) volume 0 t)
    (k : ℤ) :
    (∫ x in (0 : ℝ)..t, diag (forcingMultiplier T s (t - x)) (F x) : CoeffSpace) k =
      weight 2 k • ∫ x in (0 : ℝ)..t, heatFactor (t - x) k • coeff (f x) k := by
  change coeffEval k (∫ x in (0 : ℝ)..t, diag (forcingMultiplier T s (t - x)) (F x)) = _
  rw [← (coeffEval k).intervalIntegral_comp_comm hW, ← intervalIntegral.integral_smul]
  apply intervalIntegral.integral_congr_ae
  have hF' := (ae_restrict_iff' measurableSet_Icc).1 hF
  have hne : ∀ᵐ x : ℝ, x ≠ t := by
    rw [ae_iff]
    simpa only [not_not, Set.setOf_eq_eq_singleton] using
      (measure_singleton t : volume ({t} : Set ℝ) = 0)
  filter_upwards [hF', hne] with x hx hxt hx'
  rw [uIoc_of_le ht.1] at hx'
  have hr : 0 < t - x ∧ t - x ≤ T := ⟨sub_pos.mpr (lt_of_le_of_ne hx'.2 hxt),
    (sub_le_self _ hx'.1.le).trans ht.2⟩
  change diag (forcingMultiplier T s (t - x)) (F x) k = _
  rw [(forcing_spec T s e (t - x) (F x) he he₁ hes).1, forcingMultiplier, if_pos hr,
    hx ⟨hx'.1.le, hx'.2.trans ht.2⟩ k, smul_smul, smul_smul]
  congr 1
  field_simp [(weight_pos s k).ne']
  <;> ring

private theorem mode_integrable {T s : ℝ} {F : ℝ → CoeffSpace} {f : ℝ → CircleL1}
    (hT : 0 ≤ T) (hint : Integrable F (timeMeasure T))
    (hF : ∀ᵐ t ∂timeMeasure T, ∀ k, F t k = weight s k • coeff (f t) k) (k : ℤ) :
    IntervalIntegrable (fun t => coeff (f t) k) volume 0 T := by
  apply (intervalIntegrable_iff_integrableOn_Icc_of_le hT).2
  refine (((weight s k)⁻¹ • coeffEval k).integrable_comp hint).congr ?_
  filter_upwards [hF] with t ht
  change (weight s k)⁻¹ • F t k = coeff (f t) k
  rw [ht k, inv_smul_smul₀ (weight_pos s k).ne']

private theorem mode_formula {T : ℝ} {g : ℝ → ℂ} {u f : ℝ → CircleL1}
    (hT : 0 ≤ T) (sol : SolvesHeat T g u f) (k : ℤ)
    (hF : IntervalIntegrable (fun x => coeff (f x) k) volume 0 T) :
    ∀ᵐ t ∂timeMeasure T, coeff (u t) k = heatFactor t k • pairing g (modeTest k) +
      ∫ x in (0 : ℝ)..t, heatFactor (t - x) k • coeff (f x) k := by
  obtain ⟨hR, hu⟩ := heat_modes sol k
  have hu' := (ae_restrict_iff' measurableSet_Icc).1 hu
  filter_upwards [hu, ae_restrict_mem measurableSet_Icc] with t htEq ht
  have hsub : uIcc 0 t ⊆ uIcc 0 T := by
    rw [uIcc_of_le ht.1, uIcc_of_le hT]
    exact Icc_subset_Icc_right ht.2
  have hR' : ∀ᵐ x : ℝ, x ∈ Ioc 0 t →
      heatRhs u f k x = (-rate k) • (pairing g (modeTest k) +
        ∫ y in (0 : ℝ)..x, heatRhs u f k y) + coeff (f x) k := by
    filter_upwards [hu'] with x hx hxt
    rw [heatRhs, hx ⟨hxt.1.le, hxt.2.trans ht.2⟩]
  rw [htEq]
  simpa only [heatFactor, neg_mul] using complex_duhamel ht.1
    (hR.mono_set hsub) (hF.mono_set hsub) hR'

private theorem mode_measurable {T : ℝ} {g : ℝ → ℂ} {u f : ℝ → CircleL1}
    (hT : 0 ≤ T) (sol : SolvesHeat T g u f) (k : ℤ) :
    AEStronglyMeasurable (fun x => coeff (u x) k) (timeMeasure T) := by
  obtain ⟨hR, hu⟩ := heat_modes sol k
  have hi : IntegrableOn (heatRhs u f k) (uIcc 0 T) volume := by
    rw [uIcc_of_le hT]
    exact (intervalIntegrable_iff_integrableOn_Icc_of_le hT).1 hR
  have hc := intervalIntegral.continuousOn_primitive_interval hi
  rw [uIcc_of_le hT] at hc
  have hc' : ContinuousOn (fun t => pairing g (modeTest k) +
      ∫ x in (0 : ℝ)..t, heatRhs u f k x) (Icc 0 T) := continuousOn_const.add hc
  exact (hc'.aestronglyMeasurable measurableSet_Icc).congr (hu.mono fun _ ht => ht.symm)

end

end OMA.S_mo_103541

open OMA.S_mo_103541 MeasureTheory Set Filter
open scoped ENNReal ContDiff

theorem OMA.solution : type_of% @OMA.S_mo_103541.main := by
  intro T s hT hs g gp gc u f sol hf
  obtain ⟨F, hF, hFc⟩ := hf
  obtain ⟨G, hG⟩ := initial_l2 g gp gc
  let e := min (s / 2) 1
  have he : 0 < e := lt_min (by positivity) zero_lt_one
  have he₁ : e ≤ 1 := min_le_right _ _
  have hes : e ≤ s / 2 := min_le_left _ _
  letI : IsFiniteMeasure (timeMeasure T) := ⟨by
    change (volume.restrict (Icc 0 T)) univ < ⊤
    rw [Measure.restrict_apply_univ]
    exact measure_Icc_lt_top⟩
  let M := (eLpNorm F ⊤ (timeMeasure T)).toReal
  have M₀ : 0 ≤ M := ENNReal.toReal_nonneg
  have hM : ∀ᵐ x ∂timeMeasure T, ‖F x‖ ≤ M := by
    have hB : ∀ᵐ x ∂timeMeasure T, ‖F x‖ₑ ≤ eLpNorm F ⊤ (timeMeasure T) := by
      rw [eLpNorm_exponent_top]
      exact ae_le_eLpNormEssSup
    filter_upwards [hB] with x hx
    exact (ENNReal.toReal_le_toReal (by simp) hF.eLpNorm_ne_top).2 hx
  have hHom (t : ℝ) (ht : 0 ≤ t) :=
    diag_spec (heatFactor t) G zero_le_one (fun k => by
      rw [heatFactor, abs_of_pos (Real.exp_pos _)]
      calc
        Real.exp (-rate k * t) ≤ Real.exp 0 :=
          Real.exp_le_exp.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) ht)
        _ = 1 := Real.exp_zero)
  have hForce (t : ℝ) (ht : t ∈ Icc 0 T) :=
    forcing_integral he he₁ hes ht hF.aestronglyMeasurable M₀ hM
  let U : ℝ → CoeffSpace := fun t =>
    diag (heatFactor t) G + ∫ x in (0 : ℝ)..t, diag (forcingMultiplier T s (t - x)) (F x)
  have hUc : ∀ᵐ t ∂timeMeasure T, ∀ k, U t k = weight 2 k • coeff (u t) k := by
    apply ae_all_iff.2
    intro k
    have hMode := mode_formula hT sol k (mode_integrable hT (hF.integrable le_top) hFc k)
    filter_upwards [hMode, ae_restrict_mem measurableSet_Icc] with t hmode ht
    change diag (heatFactor t) G k +
      (∫ x in (0 : ℝ)..t, diag (forcingMultiplier T s (t - x)) (F x) : CoeffSpace) k = _
    rw [(hHom t ht.1).1 k, hG k, forcing_coeff he he₁ hes ht hFc (hForce t ht).1 k,
      hmode, smul_add, smul_comm (heatFactor t k) (weight 2 k)]
  have hU : AEStronglyMeasurable U (timeMeasure T) := by
    apply measurable_l2
    intro k
    have hm := (mode_measurable hT sol k).const_smul (weight 2 k)
    exact hm.congr ((ae_all_iff.1 hUc k).mono fun _ ht => ht.symm)
  refine ⟨U, memLp_top_of_bound hU (‖G‖ + M * ∫ x in (0 : ℝ)..T, envelope T e x) ?_, hUc⟩
  filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
  exact (norm_add_le _ _).trans (add_le_add (by simpa using (hHom t ht.1).2) (hForce t ht).2)
