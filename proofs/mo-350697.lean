import OMAStatements.S_mo_350697

open MeasureTheory Filter intervalIntegral Real
open scoped Topology FourierTransform

private lemma sin_dirichlet_kernel (n : ℕ) (t : ℝ) :
    Real.sin ((n + 1 / 2 : ℝ) * t) =
      Real.sin (t / 2) + 2 * Real.sin (t / 2) * ∑ k ∈ Finset.Icc 1 n, Real.cos (k * t) := by
  induction n with
  | zero => simp [inv_mul_eq_div]
  | succ n ih =>
    rw [Finset.sum_Icc_succ_top (Nat.succ_le_succ (Nat.zero_le n)), mul_add, ← add_assoc, ← ih]
    push_cast
    have htrig : Real.sin (((n + 1 : ℝ) + 1 / 2) * t) - Real.sin ((n + 1 / 2 : ℝ) * t) =
        2 * Real.sin (t / 2) * Real.cos ((n + 1 : ℝ) * t) := by
      have h1 : ((n + 1 : ℝ) + 1 / 2) * t = (n + 1 : ℝ) * t + t / 2 := by ring
      have h2 : (n + 1 / 2 : ℝ) * t = (n + 1 : ℝ) * t - t / 2 := by ring
      rw [h1, h2, Real.sin_add, Real.sin_sub]
      ring
    linarith

private lemma integral_dirichlet_kernel (n : ℕ) :
    ∫ t in -Real.pi..Real.pi, (1 / 2 : ℝ) + ∑ k ∈ Finset.Icc 1 n, Real.cos (k * t) = Real.pi := by
  have h_int_sum : IntervalIntegrable (fun t => ∑ k ∈ Finset.Icc 1 n, Real.cos (k * t))
      volume (-Real.pi) Real.pi :=
    Continuous.intervalIntegrable (by fun_prop) _ _
  rw [intervalIntegral.integral_add intervalIntegrable_const h_int_sum]
  simp only [intervalIntegral.integral_const, sub_neg_eq_add, smul_eq_mul]
  have hsum : ∫ t in -Real.pi..Real.pi, ∑ k ∈ Finset.Icc 1 n, Real.cos (k * t) = 0 := by
    rw [intervalIntegral.integral_finsetSum]
    · refine Finset.sum_eq_zero fun k hk => ?_
      have hk0 : (k : ℝ) ≠ 0 :=
        Nat.cast_ne_zero.mpr (Nat.pos_iff_ne_zero.mp (Finset.mem_Icc.mp hk).1)
      have hcomp := intervalIntegral.integral_comp_mul_left (fun u => Real.cos u) hk0
        (a := -Real.pi) (b := Real.pi)
      rw [hcomp, _root_.integral_cos]
      have hs : Real.sin ((k : ℝ) * Real.pi) = 0 := Real.sin_nat_mul_pi k
      simp [hs]
    · intro k _; exact Continuous.intervalIntegrable (by fun_prop) _ _
  rw [hsum, add_zero]
  ring

private lemma abs_sub_two_sin_half_le (t : ℝ) (ht0 : 0 ≤ t) :
    0 ≤ t - 2 * Real.sin (t / 2) ∧ t - 2 * Real.sin (t / 2) ≤ t ^ 3 / 24 := by
  have h2 : 0 ≤ t / 2 := by linarith
  have h0 : 0 ≤ t / 2 - Real.sin (t / 2) := sub_nonneg.mpr (Real.sin_le h2)
  have h1 := Real.abs_sub_sin_le (t / 2)
  rw [abs_of_nonneg h0] at h1
  refine ⟨by linarith, ?_⟩
  rw [abs_of_nonneg h2] at h1
  nlinarith

private lemma dirichlet_kernel_tail_tendsto :
    Tendsto (fun n : ℕ => ∫ t in -Real.pi..Real.pi, Real.sin ((n + 1 / 2 : ℝ) * t) / t)
      atTop (𝓝 Real.pi) := by
  let g : ℝ → ℝ := fun t => if t = 0 then 0 else (2 * Real.sin (t / 2))⁻¹ - t⁻¹
  have hg_bound : ∀ t ∈ Set.Icc (-Real.pi) Real.pi, |g t| ≤ Real.pi ^ 2 / 12 := by
    intro t ht
    by_cases ht0 : t = 0
    · simp [g, ht0]; positivity
    have hg_pos : ∀ s : ℝ, 0 < s → s ≤ Real.pi → |g s| ≤ Real.pi ^ 2 / 12 := by
      intro s hs0 hs1
      have hsin_lb : s / Real.pi ≤ Real.sin (s / 2) := by
        have hmul := Real.mul_le_sin (x := s / 2) (by positivity) (by linarith)
        have h_eq : 2 / Real.pi * (s / 2) = s / Real.pi := by
          field_simp [Real.pi_ne_zero]
        linarith
      have hsin_pos : 0 < Real.sin (s / 2) := lt_of_lt_of_le (by positivity) hsin_lb
      have hdiff := abs_sub_two_sin_half_le s hs0.le
      have hg_eq : g s = (s - 2 * Real.sin (s / 2)) / (2 * Real.sin (s / 2) * s) := by
        simp only [g, hs0.ne', ↓reduceIte]
        field_simp
      rw [hg_eq, abs_of_nonneg (div_nonneg hdiff.1 (by positivity))]
      have hden : 2 * (s / Real.pi) * s ≤ 2 * Real.sin (s / 2) * s := by gcongr
      calc (s - 2 * Real.sin (s / 2)) / (2 * Real.sin (s / 2) * s)
          ≤ (s ^ 3 / 24) / (2 * (s / Real.pi) * s) := by
            gcongr; exact hdiff.2
        _ = Real.pi * s / 48 := by field_simp; ring
        _ ≤ Real.pi * Real.pi / 48 := by gcongr
        _ ≤ Real.pi ^ 2 / 12 := by nlinarith [sq_nonneg Real.pi]
    rcases lt_trichotomy t 0 with hneg | rfl | hpos
    · have hg_neg : g t = -g (-t) := by
        simp only [g, ht0, ↓reduceIte, neg_eq_zero, neg_div, Real.sin_neg, mul_neg, inv_neg]
        ring
      rw [hg_neg, abs_neg]
      exact hg_pos (-t) (neg_pos.mpr hneg) (by linarith [ht.1])
    · contradiction
    · exact hg_pos t hpos ht.2
  have hg_meas : Measurable g := by
    refine Measurable.ite (measurableSet_singleton 0) measurable_const ?_
    exact ((measurable_const.mul
      (Real.continuous_sin.comp (continuous_id.div_const 2)).measurable).inv).sub
      measurable_id.inv
  have hg_intOn : IntegrableOn g (Set.Icc (-Real.pi) Real.pi) := by
    refine Measure.integrableOn_of_bounded (isCompact_Icc.measure_lt_top.ne)
      hg_meas.aestronglyMeasurable (M := Real.pi ^ 2 / 12) ?_
    filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
    exact hg_bound t ht
  have hg_int : IntervalIntegrable g volume (-Real.pi) Real.pi :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le (by linarith [Real.pi_pos])).mpr
      (hg_intOn.mono_set Set.Ioc_subset_Icc_self)
  have hRL : Tendsto (fun n : ℕ => ∫ t in -Real.pi..Real.pi, Real.sin ((n + 1 / 2 : ℝ) * t) * g t)
      atTop (𝓝 0) := by
    let F : ℝ → ℂ := Set.indicator (Set.Icc (-Real.pi) Real.pi) (fun t => (g t : ℂ))
    have hF_int : Integrable F := by
      refine (Measure.integrableOn_of_bounded (isCompact_Icc.measure_lt_top.ne)
        (Complex.continuous_ofReal.measurable.comp hg_meas).aestronglyMeasurable
        (M := Real.pi ^ 2 / 12) ?_).integrable_indicator measurableSet_Icc
      filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
      simpa [Complex.norm_real] using hg_bound t ht
    have hF0 := Real.zero_at_infty_fourier F
    have hfreq : Tendsto (fun n : ℕ => -(((n : ℝ) + 1 / 2) / (2 * Real.pi))) atTop (cocompact ℝ) := by
      rw [cocompact_eq_atBot_atTop]
      have : Tendsto (fun n : ℕ => ((n : ℝ) + 1 / 2) / (2 * Real.pi)) atTop atTop :=
        (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds).atTop_div_const (by positivity)
      exact (Filter.tendsto_neg_atTop_atBot.comp this).mono_right le_sup_left
    have hcomp := Complex.continuous_im.continuousAt.tendsto.comp (hF0.comp hfreq)
    simp only [Function.comp_def, Complex.zero_im] at hcomp
    refine hcomp.congr' ?_
    filter_upwards with n
    rw [Real.fourier_real_eq_integral_exp_smul]
    let w : ℝ := -(((n : ℝ) + 1 / 2) / (2 * Real.pi))
    have h_int : Integrable (fun v : ℝ =>
        Complex.exp (↑(-2 * Real.pi * v * w) * Complex.I) • F v) := by
      have hc := (Real.fourierIntegral_convergent_iff w).2 hF_int
      refine hc.congr (Eventually.of_forall fun v => ?_)
      simp only [Circle.smul_def, Real.fourierChar_apply, smul_eq_mul, mul_eq_mul_right_iff]
      left
      congr 1
      simp [RCLike.inner_apply]
      ring
    rw [← Complex.imCLM_apply, ← Complex.imCLM.integral_comp_comm h_int]
    have h_fn : (fun v : ℝ => Complex.imCLM
        (Complex.exp (↑(-2 * Real.pi * v * w) * Complex.I) • F v)) =
        Set.indicator (Set.Icc (-Real.pi) Real.pi)
          (fun t : ℝ => Real.sin (((n : ℝ) + 1 / 2) * t) * g t) := by
      ext v
      by_cases hv : v ∈ Set.Icc (-Real.pi) Real.pi
      · simp only [F, Set.indicator_of_mem hv, smul_eq_mul, Complex.imCLM_apply]
        have hang : -2 * Real.pi * v * w = ((n : ℝ) + 1 / 2) * v := by
          dsimp [w]; field_simp
        rw [hang, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
          Complex.mul_im, Complex.add_im, Complex.mul_im, Complex.I_im, Complex.I_re,
          Complex.ofReal_im, Complex.ofReal_re, Complex.ofReal_im, Complex.ofReal_re]
        ring
      · simp [F, hv]
    rw [h_fn, MeasureTheory.integral_indicator measurableSet_Icc,
      MeasureTheory.integral_Icc_eq_integral_Ioc,
      ← intervalIntegral.integral_of_le (by linarith [Real.pi_pos])]
  have h_diff : ∀ n : ℕ,
      ∫ t in -Real.pi..Real.pi, Real.sin ((n + 1 / 2 : ℝ) * t) / t =
        Real.pi - ∫ t in -Real.pi..Real.pi, Real.sin ((n + 1 / 2 : ℝ) * t) * g t := by
    intro n
    have h_int_sin_g : IntervalIntegrable
        (fun t => Real.sin ((n + 1 / 2 : ℝ) * t) * g t) volume (-Real.pi) Real.pi :=
      IntervalIntegrable.continuousOn_mul hg_int (Continuous.continuousOn (by fun_prop))
    have h_ae : ∀ᵐ t ∂volume, t ∈ Set.uIoc (-Real.pi) Real.pi →
        Real.sin ((n + 1 / 2 : ℝ) * t) / t =
          ((1 / 2 : ℝ) + ∑ k ∈ Finset.Icc 1 n, Real.cos (k * t)) -
            Real.sin ((n + 1 / 2 : ℝ) * t) * g t := by
      have h0 : ∀ᵐ t : ℝ ∂volume, t ≠ 0 ∧ t ≠ Real.pi ∧ t ≠ -Real.pi :=
        (by simp [ae_iff] : ∀ᵐ t : ℝ ∂volume, t ≠ 0).and
          ((by simp [ae_iff] : ∀ᵐ t : ℝ ∂volume, t ≠ Real.pi).and
            (by simp [ae_iff] : ∀ᵐ t : ℝ ∂volume, t ≠ -Real.pi))
      filter_upwards [h0] with t ⟨ht0, htpi, htnpi⟩ ht
      rw [Set.uIoc_of_le (by linarith [Real.pi_pos])] at ht
      have hlt1 : -Real.pi / 2 < t / 2 := by
        rcases lt_or_eq_of_le ht.1.le with h | h
        · linarith
        · exact absurd h.symm htnpi
      have hlt2 : t / 2 < Real.pi / 2 := by
        rcases lt_or_eq_of_le ht.2 with h | h
        · linarith
        · exact absurd h htpi
      have hsin_ne : Real.sin (t / 2) ≠ 0 := by
        rcases lt_trichotomy (t / 2) 0 with hn | hz | hp
        · exact (Real.sin_neg_of_neg_of_neg_pi_lt hn (by linarith [Real.pi_pos])).ne
        · exact absurd (by linarith : t = 0) ht0
        · exact (Real.sin_pos_of_pos_of_lt_pi hp (by linarith [Real.pi_pos])).ne'
      have hker := sin_dirichlet_kernel n t
      have hdiv : Real.sin ((n + 1 / 2 : ℝ) * t) / (2 * Real.sin (t / 2)) =
          1 / 2 + ∑ k ∈ Finset.Icc 1 n, Real.cos (k * t) := by
        rw [hker]; field_simp
      simp only [g, ht0, ↓reduceIte]
      rw [← hdiv]
      field_simp; ring
    rw [intervalIntegral.integral_congr_ae h_ae, intervalIntegral.integral_sub
      (Continuous.intervalIntegrable (by fun_prop) _ _) h_int_sin_g, integral_dirichlet_kernel n]
  simp_rw [h_diff]
  simpa using tendsto_const_nhds.sub hRL

private lemma continuousOn_inv_pow {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) (n : ℕ) :
    ContinuousOn (fun u : ℝ => (u ^ n)⁻¹) (Set.uIcc a b) := by
  rw [Set.uIcc_of_le hab]
  exact ContinuousOn.inv₀ (by fun_prop) fun u hu =>
    pow_ne_zero n (ne_of_gt (lt_of_lt_of_le ha hu.1))

private lemma intervalIntegrable_inv_pow {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) (n : ℕ) :
    IntervalIntegrable (fun u : ℝ => (u ^ n)⁻¹) volume a b :=
  (continuousOn_inv_pow ha hab n).intervalIntegrable

private lemma abs_div_le_inv {c x : ℝ} (hx : 0 < x) (hc : |c| ≤ 1) : |c / x| ≤ 1 / x := by
  rw [abs_div, abs_of_pos hx]
  exact div_le_div_of_nonneg_right hc hx.le

private lemma ibp_sinc_interval (a b : ℝ) (ha : 0 < a) (hab : a ≤ b) :
    |(∫ u in a..b, Real.sinc u) - (Real.cos a / a - Real.cos b / b)| ≤ 2 / a ^ 2 ∧
      |∫ u in a..b, Real.sinc u| ≤ 2 / a := by
  have h_ae : Set.EqOn Real.sinc (fun u => Real.sin u * u⁻¹) (Set.uIcc a b) := by
    intro u hu
    rw [Set.uIcc_of_le hab] at hu
    have hu0 : u ≠ 0 := (lt_of_lt_of_le ha hu.1).ne'
    rw [Real.sinc_of_ne_zero hu0, div_eq_mul_inv]
  have h_ibp1 := intervalIntegral.integral_mul_deriv_eq_deriv_mul
    (u := fun u => -Real.cos u) (u' := fun u => Real.sin u)
    (v := fun u => u⁻¹) (v' := fun u => -(u ^ 2)⁻¹)
    (a := a) (b := b)
    (fun u _ => (Real.hasDerivAt_cos u).neg.congr_deriv (neg_neg _))
    (fun u hu => by
      rw [Set.uIcc_of_le hab] at hu
      have hu0 : u ≠ 0 := (lt_of_lt_of_le ha hu.1).ne'
      simpa using hasDerivAt_inv hu0)
    (Continuous.intervalIntegrable (by fun_prop) _ _)
    (intervalIntegrable_inv_pow ha hab 2).neg
  have h1 : ∫ u in a..b, Real.sin u * u⁻¹ =
      Real.cos a / a - Real.cos b / b - ∫ u in a..b, Real.cos u * (u ^ 2)⁻¹ := by
    have heq : (∫ u in a..b, (-Real.cos u) * -(u ^ 2)⁻¹) =
        ∫ u in a..b, Real.cos u * (u ^ 2)⁻¹ := by
      congr 1; ext u; ring
    linarith [h_ibp1, heq,
      show (-Real.cos b) * b⁻¹ - (-Real.cos a) * a⁻¹ = Real.cos a / a - Real.cos b / b by ring]
  have h_ibp2 := intervalIntegral.integral_mul_deriv_eq_deriv_mul
    (u := fun u => Real.sin u) (u' := fun u => Real.cos u)
    (v := fun u => (u ^ 2)⁻¹) (v' := fun u => -2 * (u ^ 3)⁻¹)
    (a := a) (b := b)
    (fun u _ => Real.hasDerivAt_sin u)
    (fun u hu => by
      rw [Set.uIcc_of_le hab] at hu
      have hu0 : u ≠ 0 := (lt_of_lt_of_le ha hu.1).ne'
      exact ((hasDerivAt_pow 2 u).inv (pow_ne_zero 2 hu0)).congr_deriv
        (by norm_num; field_simp [hu0]))
    (Continuous.intervalIntegrable (by fun_prop) _ _)
    (by simpa using (intervalIntegrable_inv_pow ha hab 3).const_mul (-2))
  have h_pow3 : ∫ u in a..b, (u ^ 3)⁻¹ = (2 * a ^ 2)⁻¹ - (2 * b ^ 2)⁻¹ := by
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun u : ℝ => -(2 * u ^ 2)⁻¹) (f' := fun u : ℝ => (u ^ 3)⁻¹) (a := a) (b := b)
      (fun u hu => by
        rw [Set.uIcc_of_le hab] at hu
        have hu0 : u ≠ 0 := (lt_of_lt_of_le ha hu.1).ne'
        exact (((hasDerivAt_const u 2).mul (hasDerivAt_pow 2 u)).inv
          (mul_ne_zero two_ne_zero (pow_ne_zero 2 hu0))).neg.congr_deriv
          (by norm_num; field_simp [hu0]))
      (intervalIntegrable_inv_pow ha hab 3)
    linarith [hftc]
  have h_pow2 : ∫ u in a..b, (u ^ 2)⁻¹ = a⁻¹ - b⁻¹ := by
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun u : ℝ => -u⁻¹) (f' := fun u : ℝ => (u ^ 2)⁻¹) (a := a) (b := b)
      (fun u hu => by
        rw [Set.uIcc_of_le hab] at hu
        have hu0 : u ≠ 0 := (lt_of_lt_of_le ha hu.1).ne'
        exact (hasDerivAt_inv hu0).neg.congr_deriv (by ring))
      (intervalIntegrable_inv_pow ha hab 2)
    linarith [hftc]
  have hb_pos : 0 < b := lt_of_lt_of_le ha hab
  have h_bound2 : |∫ u in a..b, Real.cos u * (u ^ 2)⁻¹| ≤ 2 / a ^ 2 := by
    have h2 : ∫ u in a..b, Real.cos u * (u ^ 2)⁻¹ =
        Real.sin b / b ^ 2 - Real.sin a / a ^ 2 + 2 * ∫ u in a..b, Real.sin u * (u ^ 3)⁻¹ := by
      have heq : (∫ u in a..b, Real.sin u * (-2 * (u ^ 3)⁻¹)) =
          -2 * ∫ u in a..b, Real.sin u * (u ^ 3)⁻¹ := by
        rw [← intervalIntegral.integral_const_mul]
        congr 1; ext u; ring
      linarith [h_ibp2, heq,
        show Real.sin b * (b ^ 2)⁻¹ - Real.sin a * (a ^ 2)⁻¹ =
          Real.sin b / b ^ 2 - Real.sin a / a ^ 2 by ring]
    have h_int3 : |∫ u in a..b, Real.sin u * (u ^ 3)⁻¹| ≤ (2 * a ^ 2)⁻¹ - (2 * b ^ 2)⁻¹ := by
      calc |∫ u in a..b, Real.sin u * (u ^ 3)⁻¹|
          ≤ ∫ u in a..b, |Real.sin u * (u ^ 3)⁻¹| := intervalIntegral.abs_integral_le_integral_abs hab
        _ ≤ ∫ u in a..b, (u ^ 3)⁻¹ := by
            refine intervalIntegral.integral_mono_on hab ?_ ?_ fun u hu => ?_
            · exact ((Real.continuous_sin.continuousOn.mul
                (continuousOn_inv_pow ha hab 3)).abs).intervalIntegrable
            · exact (continuousOn_inv_pow ha hab 3).intervalIntegrable
            · have hu_pos : 0 < u := lt_of_lt_of_le ha hu.1
              have hnonneg : 0 ≤ (u ^ 3)⁻¹ := inv_nonneg.mpr (pow_nonneg hu_pos.le 3)
              rw [abs_mul, abs_of_nonneg hnonneg]
              exact mul_le_of_le_one_left hnonneg (Real.abs_sin_le_one u)
        _ = (2 * a ^ 2)⁻¹ - (2 * b ^ 2)⁻¹ := h_pow3
    rw [h2]
    calc |Real.sin b / b ^ 2 - Real.sin a / a ^ 2 + 2 * ∫ u in a..b, Real.sin u * (u ^ 3)⁻¹|
        ≤ |Real.sin b / b ^ 2| + |Real.sin a / a ^ 2| +
            2 * |∫ u in a..b, Real.sin u * (u ^ 3)⁻¹| := by
          have := abs_add_le (Real.sin b / b ^ 2 - Real.sin a / a ^ 2)
            (2 * ∫ u in a..b, Real.sin u * (u ^ 3)⁻¹)
          have := abs_sub (Real.sin b / b ^ 2) (Real.sin a / a ^ 2)
          rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)] at *
          linarith
      _ ≤ 1 / b ^ 2 + 1 / a ^ 2 + 2 * ((2 * a ^ 2)⁻¹ - (2 * b ^ 2)⁻¹) := by
          gcongr
          · exact abs_div_le_inv (pow_pos hb_pos 2) (Real.abs_sin_le_one b)
          · exact abs_div_le_inv (pow_pos ha 2) (Real.abs_sin_le_one a)
      _ = 2 / a ^ 2 := by field_simp; ring
  have h_bound1 : |∫ u in a..b, Real.sinc u| ≤ 2 / a := by
    rw [intervalIntegral.integral_congr h_ae, h1]
    have h_int2 : |∫ u in a..b, Real.cos u * (u ^ 2)⁻¹| ≤ a⁻¹ - b⁻¹ := by
      calc |∫ u in a..b, Real.cos u * (u ^ 2)⁻¹|
          ≤ ∫ u in a..b, |Real.cos u * (u ^ 2)⁻¹| := intervalIntegral.abs_integral_le_integral_abs hab
        _ ≤ ∫ u in a..b, (u ^ 2)⁻¹ := by
            refine intervalIntegral.integral_mono_on hab ?_ ?_ fun u hu => ?_
            · exact ((Real.continuous_cos.continuousOn.mul
                (continuousOn_inv_pow ha hab 2)).abs).intervalIntegrable
            · exact (continuousOn_inv_pow ha hab 2).intervalIntegrable
            · have hu_pos : 0 < u := lt_of_lt_of_le ha hu.1
              have hnonneg : 0 ≤ (u ^ 2)⁻¹ := inv_nonneg.mpr (pow_nonneg hu_pos.le 2)
              rw [abs_mul, abs_of_nonneg hnonneg]
              exact mul_le_of_le_one_left hnonneg (Real.abs_cos_le_one u)
        _ = a⁻¹ - b⁻¹ := h_pow2
    calc |Real.cos a / a - Real.cos b / b - ∫ u in a..b, Real.cos u * (u ^ 2)⁻¹|
        ≤ |Real.cos a / a| + |Real.cos b / b| + |∫ u in a..b, Real.cos u * (u ^ 2)⁻¹| := by
          have := abs_sub (Real.cos a / a - Real.cos b / b) (∫ u in a..b, Real.cos u * (u ^ 2)⁻¹)
          have := abs_sub (Real.cos a / a) (Real.cos b / b)
          linarith
      _ ≤ 1 / a + 1 / b + (a⁻¹ - b⁻¹) := by
          gcongr
          · exact abs_div_le_inv ha (Real.abs_cos_le_one a)
          · exact abs_div_le_inv hb_pos (Real.abs_cos_le_one b)
      _ = 2 / a := by ring
  refine ⟨?_, h_bound1⟩
  rw [intervalIntegral.integral_congr h_ae, h1]
  simpa [sub_sub_cancel_left, abs_neg] using h_bound2

private lemma integral_neg_to_self_sinc (a : ℝ) :
    ∫ u in -a..a, Real.sinc u = 2 * ∫ u in (0 : ℝ)..a, Real.sinc u := by
  have h1 : ∫ u in -a..0, Real.sinc u = ∫ u in (0 : ℝ)..a, Real.sinc u := by
    have hs := intervalIntegral.integral_comp_neg (fun u => Real.sinc u) (a := 0) (b := a)
    simpa [Real.sinc_neg, neg_zero] using hs.symm
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (Real.continuous_sinc.intervalIntegrable (-a) 0)
    (Real.continuous_sinc.intervalIntegrable 0 a), h1, two_mul]

private lemma tendsto_integral_sinc :
    Tendsto (fun M : ℝ => ∫ u in (0 : ℝ)..M, Real.sinc u) atTop (𝓝 (Real.pi / 2)) := by
  have h_sub : Tendsto (fun n : ℕ => ∫ u in (0 : ℝ)..((n : ℝ) + 1 / 2) * Real.pi, Real.sinc u)
      atTop (𝓝 (Real.pi / 2)) := by
    have h_eq : ∀ n : ℕ, 2 * ∫ u in (0 : ℝ)..((n : ℝ) + 1 / 2) * Real.pi, Real.sinc u =
        ∫ t in -Real.pi..Real.pi, Real.sin ((n + 1 / 2 : ℝ) * t) / t := by
      intro n
      have hpos : (n : ℝ) + 1 / 2 ≠ 0 := by positivity
      have h0 : ∀ᵐ t : ℝ ∂volume, t ≠ 0 := by simp [ae_iff, measure_singleton]
      have h_ae : ∀ᵐ t ∂volume, t ∈ Set.uIoc (-Real.pi) Real.pi →
          Real.sin ((n + 1 / 2 : ℝ) * t) / t =
            Real.sinc (((n : ℝ) + 1 / 2) * t) * ((n : ℝ) + 1 / 2) := by
        filter_upwards [h0] with t ht0 _
        rw [Real.sinc_of_ne_zero (mul_ne_zero hpos ht0)]
        field_simp
      rw [intervalIntegral.integral_congr_ae h_ae, intervalIntegral.integral_mul_const,
        intervalIntegral.integral_comp_mul_left (fun u => Real.sinc u) hpos, smul_eq_mul,
        mul_right_comm, inv_mul_cancel₀ hpos, one_mul, mul_neg, integral_neg_to_self_sinc]
    have h_div : ∀ n : ℕ, ∫ u in (0 : ℝ)..((n : ℝ) + 1 / 2) * Real.pi, Real.sinc u =
        (∫ t in -Real.pi..Real.pi, Real.sin ((n + 1 / 2 : ℝ) * t) / t) / 2 := by
      intro n; linarith [h_eq n]
    simp_rw [h_div]
    exact dirichlet_kernel_tail_tendsto.div_const 2
  rw [Metric.tendsto_atTop] at h_sub ⊢
  intro δ hδ
  obtain ⟨N, hN⟩ := h_sub (δ / 2) (by positivity)
  have hpi : 0 < Real.pi := Real.pi_pos
  obtain ⟨K, hK⟩ := exists_nat_gt (4 / (Real.pi * δ))
  refine ⟨max Real.pi (((max N K : ℕ) : ℝ) + 1) * Real.pi, fun M hM => ?_⟩
  have hM_pi : Real.pi ≤ M := by
    have hmax : Real.pi ≤ max Real.pi (((max N K : ℕ) : ℝ) + 1) * Real.pi := by
      have h1 : 1 ≤ Real.pi := by linarith [Real.two_le_pi]
      nlinarith [le_max_left Real.pi (((max N K : ℕ) : ℝ) + 1)]
    linarith
  let n : ℕ := Nat.floor (M / Real.pi - 1 / 2)
  have h_nonneg : 0 ≤ M / Real.pi - 1 / 2 := by
    have : 1 ≤ M / Real.pi := (one_le_div hpi).mpr hM_pi
    linarith
  have hn_le : ((n : ℝ) + 1 / 2) * Real.pi ≤ M :=
    (le_div_iff₀ hpi).mp (by linarith [Nat.floor_le h_nonneg])
  have h_max_le : max N K ≤ n := by
    have h1 : (((max N K : ℕ) : ℝ) + 1) * Real.pi ≤ M := by
      have := le_max_right Real.pi (((max N K : ℕ) : ℝ) + 1)
      nlinarith [hpi]
    have h2 : ((max N K : ℕ) : ℝ) ≤ M / Real.pi - 1 / 2 := by
      have := (le_div_iff₀ hpi).mpr h1
      linarith
    exact Nat.le_floor h2
  have hn_ge : N ≤ n := le_trans (le_max_left N K) h_max_le
  have hk_ge : K ≤ n := le_trans (le_max_right N K) h_max_le
  let a := ((n : ℝ) + 1 / 2) * Real.pi
  have ha_pos : 0 < a := by positivity
  have h_split := intervalIntegral.integral_add_adjacent_intervals
    (Real.continuous_sinc.intervalIntegrable (μ := volume) 0 a)
    (Real.continuous_sinc.intervalIntegrable (μ := volume) a M)
  have h1 : |(∫ u in (0 : ℝ)..a, Real.sinc u) - Real.pi / 2| < δ / 2 := by
    simpa [Real.dist_eq, a] using hN n hn_ge
  have h2 : |∫ u in a..M, Real.sinc u| ≤ 2 / a := (ibp_sinc_interval a M ha_pos hn_le).2
  have h2' : 2 / a < δ / 2 := by
    have ha_gt : 4 / δ < a := by
      have hnK : (K : ℝ) ≤ n := Nat.cast_le.mpr hk_ge
      have hK' : 4 / δ < (K : ℝ) * Real.pi := by
        have h4 : 4 < (K : ℝ) * (Real.pi * δ) := (div_lt_iff₀ (mul_pos hpi hδ)).mp hK
        rw [div_lt_iff₀ hδ]
        linarith
      have : (K : ℝ) * Real.pi ≤ (n : ℝ) * Real.pi := by gcongr
      dsimp [a]
      nlinarith [hpi]
    rw [div_lt_div_iff₀ ha_pos (by positivity)]
    have h4 : 4 < a * δ := (div_lt_iff₀ hδ).mp ha_gt
    linarith [mul_comm δ a]
  rw [Real.dist_eq, ← h_split, show (∫ x in (0 : ℝ)..a, Real.sinc x) + (∫ x in a..M, Real.sinc x) -
    Real.pi / 2 = ((∫ x in (0 : ℝ)..a, Real.sinc x) - Real.pi / 2) + ∫ x in a..M, Real.sinc x by ring]
  have htri := abs_add_le ((∫ u in (0 : ℝ)..a, Real.sinc u) - Real.pi / 2) (∫ u in a..M, Real.sinc u)
  linarith

private lemma fourier_indicator_Icc (a : ℝ) (ha : 0 < a) (x : ℝ) :
    𝓕 (Set.indicator (Set.Icc (-a) a) (fun _ : ℝ => (1 : ℂ))) x =
      ((2 * a * Real.sinc (2 * Real.pi * a * x) : ℝ) : ℂ) := by
  rw [Real.fourier_real_eq_integral_exp_smul]
  have h_eq : (∫ v : ℝ, Complex.exp (↑(-2 * Real.pi * v * x) * Complex.I) •
      Set.indicator (Set.Icc (-a) a) (fun _ : ℝ => (1 : ℂ)) v) =
      ∫ v in -a..a, Complex.exp (↑(-2 * Real.pi * x * v) * Complex.I) := by
    have h_ind : (fun v : ℝ => Complex.exp (↑(-2 * Real.pi * v * x) * Complex.I) •
        Set.indicator (Set.Icc (-a) a) (fun _ : ℝ => (1 : ℂ)) v) =
        Set.indicator (Set.Icc (-a) a)
          (fun v : ℝ => Complex.exp (↑(-2 * Real.pi * x * v) * Complex.I)) := by
      ext v
      by_cases hv : v ∈ Set.Icc (-a) a <;> simp [hv, mul_assoc, mul_comm v x]
    rw [h_ind, MeasureTheory.integral_indicator measurableSet_Icc,
      MeasureTheory.integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by linarith)]
  rw [h_eq]
  by_cases hx : x = 0
  · subst hx
    simp only [mul_zero, zero_mul, Complex.ofReal_zero, Complex.exp_zero,
      intervalIntegral.integral_const, sub_neg_eq_add, mul_one, Real.sinc_zero]
    rw [Complex.real_smul]
    push_cast; ring
  · have hc' : -2 * Real.pi * x ≠ 0 := mul_ne_zero (mul_ne_zero (by norm_num) Real.pi_ne_zero) hx
    have hcomp := intervalIntegral.integral_comp_mul_left
      (fun t : ℝ => Complex.exp ((t : ℂ) * Complex.I)) hc' (a := -a) (b := a)
    have h_int : ∫ v in -a..a, Complex.exp (↑(-2 * Real.pi * x * v) * Complex.I) =
        (-2 * Real.pi * x : ℝ)⁻¹ •
          ∫ t in (-2 * Real.pi * x * -a)..(-2 * Real.pi * x * a), Complex.exp (↑t * Complex.I) :=
      hcomp
    rw [h_int, show (-2 * Real.pi * x * -a) = -(-2 * Real.pi * x * a) by ring,
      integral_exp_mul_I_eq_sinc (-2 * Real.pi * x * a), Complex.real_smul]
    have hsinc : Real.sinc (-2 * Real.pi * x * a) = Real.sinc (2 * Real.pi * a * x) := by
      rw [show -2 * Real.pi * x * a = -(2 * Real.pi * a * x) by ring, Real.sinc_neg]
    rw [hsinc]
    have hxC : (x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hx
    push_cast
    field_simp [hxC]

private lemma part_one (φ : SchwartzMap ℝ ℝ) (N : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ ε : ℝ, 0 < ε →
      |(∫ x : ℝ, (Real.sin (x / ε) / x) * φ x) - Real.pi * φ 0| ≤ C * ε ^ N := by
  let ψ : SchwartzMap ℝ ℂ := φ.postcompCLM Complex.ofRealCLM
  let F : SchwartzMap ℝ ℂ := 𝓕 ψ
  obtain ⟨M, hM_pos, hM⟩ := F.decay (N + 2) 0
  let C : ℝ := max (Real.pi * ∫ ξ : ℝ, ‖F ξ‖) (2 * Real.pi * M * (2 * Real.pi) ^ (N + 1))
  refine ⟨C, le_max_of_le_left (mul_nonneg Real.pi_pos.le (integral_nonneg fun _ => norm_nonneg _)),
    fun ε hε => ?_⟩
  let a : ℝ := (2 * Real.pi * ε)⁻¹
  have ha_pos : 0 < a := by positivity
  let χ : ℝ → ℂ := Set.indicator (Set.Icc (-a) a) (fun _ : ℝ => (1 : ℂ))
  have hχ_int : Integrable χ := by
    refine (Measure.integrableOn_of_bounded (isCompact_Icc.measure_lt_top.ne)
      aestronglyMeasurable_const (M := 1) ?_).integrable_indicator measurableSet_Icc
    filter_upwards with _; simp
  have h_fubini := VectorFourier.integral_fourierIntegral_smul_eq_flip
    (L := innerₗ ℝ) (μ := volume) (ν := volume)
    Real.continuous_fourierChar continuous_inner hχ_int ψ.integrable
  have h_fubini' : ∫ x : ℝ, 𝓕 χ x * ψ x = ∫ ξ : ℝ, χ ξ * 𝓕 ψ ξ := by
    change ∫ x : ℝ, VectorFourier.fourierIntegral 𝐞 volume (innerₗ ℝ) χ x * ψ x =
      ∫ ξ : ℝ, χ ξ * VectorFourier.fourierIntegral 𝐞 volume (innerₗ ℝ) (⇑ψ) ξ
    simpa [smul_eq_mul] using h_fubini
  have h0 : ∀ᵐ x : ℝ ∂volume, x ≠ 0 := by simp [ae_iff, measure_singleton]
  have h_lhs : (Real.pi : ℂ) * ∫ x : ℝ, 𝓕 χ x * ψ x =
      ((∫ x : ℝ, (Real.sin (x / ε) / x) * φ x : ℝ) : ℂ) := by
    rw [← MeasureTheory.integral_const_mul]
    have h_ae : (fun x : ℝ => (Real.pi : ℂ) * (𝓕 χ x * ψ x)) =ᵐ[volume]
        (fun x : ℝ => (((Real.sin (x / ε) / x) * φ x : ℝ) : ℂ)) := by
      filter_upwards [h0] with x hx0
      rw [fourier_indicator_Icc a ha_pos x]
      have h2pa : 2 * Real.pi * a = ε⁻¹ := by dsimp [a]; field_simp
      have hpa : Real.pi * (2 * a) = ε⁻¹ := by dsimp [a]; field_simp
      rw [show (2 * a * Real.sinc (2 * Real.pi * a * x) : ℝ) =
        2 * a * Real.sinc (x / ε) by rw [h2pa, div_eq_inv_mul, mul_comm]]
      have hsinc : Real.sinc (x / ε) = Real.sin (x / ε) / (x / ε) :=
        Real.sinc_of_ne_zero (div_ne_zero hx0 hε.ne')
      have h_real : Real.pi * (2 * a * Real.sinc (x / ε)) * φ x = (Real.sin (x / ε) / x) * φ x := by
        rw [show Real.pi * (2 * a * Real.sinc (x / ε)) = (Real.pi * (2 * a)) * Real.sinc (x / ε) by
          ring, hpa, hsinc]
        field_simp [hx0, hε.ne']
      simp only [ψ, SchwartzMap.postcompCLM_apply, Complex.ofRealCLM_apply]
      have h_c := congr_arg ((↑) : ℝ → ℂ) h_real
      simpa [mul_assoc] using h_c
    have h_int_sin : Integrable (fun x : ℝ => (Real.sin (x / ε) / x) * φ x) := by
      refine (φ.integrable.norm.const_mul ε⁻¹).mono' ?_ ?_
      · refine AEStronglyMeasurable.mul ?_ φ.continuous.aestronglyMeasurable
        exact ((Real.continuous_sin.comp (continuous_id.div_const ε)).measurable.div
          measurable_id).aestronglyMeasurable
      · filter_upwards [h0] with x hx0
        rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs]
        have hsinc : Real.sinc (x / ε) = Real.sin (x / ε) / (x / ε) :=
          Real.sinc_of_ne_zero (div_ne_zero hx0 hε.ne')
        have hle : |Real.sin (x / ε) / x| ≤ ε⁻¹ := by
          rw [show Real.sin (x / ε) / x = Real.sinc (x / ε) * ε⁻¹ by
            rw [hsinc]; field_simp [hx0, hε.ne'], abs_mul, abs_inv, abs_of_pos hε]
          exact mul_le_of_le_one_left (inv_nonneg.mpr hε.le) (Real.abs_sinc_le_one _)
        nlinarith [abs_nonneg (φ x)]
    rw [integral_congr_ae h_ae]
    exact Complex.ofRealCLM.integral_comp_comm h_int_sin
  have h_rhs : ∫ ξ : ℝ, χ ξ * 𝓕 ψ ξ = ∫ ξ in Set.Icc (-a) a, F ξ := by
    have h_ind : (fun ξ : ℝ => χ ξ * 𝓕 ψ ξ) = Set.indicator (Set.Icc (-a) a) (fun ξ => F ξ) := by
      ext ξ
      by_cases hξ : ξ ∈ Set.Icc (-a) a <;> simp [χ, F, hξ]
    rw [h_ind, MeasureTheory.integral_indicator measurableSet_Icc]
  have h_inv : (ψ 0 : ℂ) = ∫ ξ : ℝ, F ξ := by
    have hF_coe : (F : ℝ → ℂ) = 𝓕 (ψ : ℝ → ℂ) := SchwartzMap.fourier_coe ψ
    have h_eq0 := congr_arg (fun f : ℝ → ℂ => f 0)
      (ψ.continuous.fourierInv_fourier_eq ψ.integrable (hF_coe ▸ F.integrable))
    rw [Real.fourierInv_eq] at h_eq0
    simpa [F, hF_coe, Circle.smul_def, Real.fourierChar_apply] using h_eq0.symm
  have h_diff_eq : (((∫ x : ℝ, (Real.sin (x / ε) / x) * φ x : ℝ) - Real.pi * φ 0 : ℝ) : ℂ) =
      -(Real.pi : ℂ) * ∫ ξ in (Set.Icc (-a) a)ᶜ, F ξ := by
    push_cast
    have hψ0 : ((φ 0 : ℝ) : ℂ) = ψ 0 := rfl
    rw [hψ0, h_inv, ← h_lhs, h_fubini', h_rhs]
    have h_split := integral_add_compl (s := Set.Icc (-a) a) (μ := volume)
      measurableSet_Icc (F.integrable (μ := volume))
    rw [← h_split]
    ring
  have h_norm_le : |(∫ x : ℝ, (Real.sin (x / ε) / x) * φ x) - Real.pi * φ 0| ≤
      Real.pi * ∫ ξ in (Set.Icc (-a) a)ᶜ, ‖F ξ‖ := by
    rw [← Real.norm_eq_abs, ← Complex.norm_real, h_diff_eq, norm_mul, norm_neg,
      Complex.norm_real, Real.norm_eq_abs, abs_of_pos Real.pi_pos]
    gcongr
    exact norm_integral_le_integral_norm _
  refine h_norm_le.trans ?_
  by_cases hε1 : 1 < ε
  · have h_le_all : ∫ ξ in (Set.Icc (-a) a)ᶜ, ‖F ξ‖ ≤ ∫ ξ : ℝ, ‖F ξ‖ :=
      setIntegral_le_integral F.integrable.norm (Eventually.of_forall fun _ => norm_nonneg _)
    have h_pow : (1 : ℝ) ≤ ε ^ N := one_le_pow₀ hε1.le
    calc Real.pi * ∫ ξ in (Set.Icc (-a) a)ᶜ, ‖F ξ‖
        ≤ Real.pi * ∫ ξ : ℝ, ‖F ξ‖ := by gcongr
      _ ≤ C := le_max_left _ _
      _ = C * 1 := (mul_one C).symm
      _ ≤ C * ε ^ N := by gcongr
  · push Not at hε1
    have h_compl : (Set.Icc (-a) a)ᶜ = Set.Iio (-a) ∪ Set.Ioi a := by
      ext ξ
      simp only [Set.mem_compl_iff, Set.mem_Icc, Set.mem_union, Set.mem_Iio, Set.mem_Ioi,
        not_and_or, not_le]
    have h_disj : Disjoint (Set.Iio (-a)) (Set.Ioi a) := Set.disjoint_left.mpr fun ξ h1 h2 => by
      linarith [h1.out, h2.out]
    have h_union : ∫ ξ in (Set.Icc (-a) a)ᶜ, ‖F ξ‖ =
        (∫ ξ in Set.Iio (-a), ‖F ξ‖) + ∫ ξ in Set.Ioi a, ‖F ξ‖ := by
      rw [h_compl, setIntegral_union h_disj measurableSet_Ioi
        F.integrable.norm.integrableOn F.integrable.norm.integrableOn]
    have h_decay_pt : ∀ ξ : ℝ, |ξ| > a → ‖F ξ‖ ≤ (M / a ^ N) * |ξ| ^ (-2 : ℝ) := by
      intro ξ hξ
      have hξ_pos : 0 < |ξ| := lt_trans ha_pos hξ
      have hF_bd : |ξ| ^ (N + 2) * ‖F ξ‖ ≤ M := by
        simpa [Real.norm_eq_abs, norm_iteratedFDeriv_zero] using hM ξ
      have haN : a ^ N ≤ |ξ| ^ N := pow_le_pow_left₀ ha_pos.le hξ.le N
      have hrpow : |ξ| ^ (-2 : ℝ) = (|ξ| ^ 2)⁻¹ := by
        rw [show (-2 : ℝ) = -((2 : ℕ) : ℝ) by norm_num, Real.rpow_neg hξ_pos.le, Real.rpow_natCast]
      rw [hrpow]
      have h_mul : |ξ| ^ N * |ξ| ^ 2 = |ξ| ^ (N + 2) := by ring
      calc ‖F ξ‖ ≤ M / |ξ| ^ (N + 2) := (le_div_iff₀ (pow_pos hξ_pos _)).mpr (by linarith [hF_bd])
        _ = (M / |ξ| ^ N) * (|ξ| ^ 2)⁻¹ := by rw [← h_mul]; field_simp
        _ ≤ (M / a ^ N) * (|ξ| ^ 2)⁻¹ := by gcongr
    have h_Ioi : ∫ ξ in Set.Ioi a, ‖F ξ‖ ≤ (M / a ^ N) * a⁻¹ := by
      calc ∫ ξ in Set.Ioi a, ‖F ξ‖
          ≤ ∫ ξ in Set.Ioi a, (M / a ^ N) * ξ ^ (-2 : ℝ) := by
            refine setIntegral_mono_on F.integrable.norm.integrableOn
              ((integrableOn_Ioi_rpow_of_lt (by norm_num) ha_pos).const_mul _) measurableSet_Ioi
              fun ξ hξ => ?_
            have hξ_pos : 0 < ξ := lt_trans ha_pos hξ
            simpa [abs_of_pos hξ_pos] using h_decay_pt ξ (by simpa [abs_of_pos hξ_pos] using hξ)
        _ = (M / a ^ N) * ∫ ξ in Set.Ioi a, ξ ^ (-2 : ℝ) := MeasureTheory.integral_const_mul _ _
        _ = (M / a ^ N) * a⁻¹ := by
            rw [integral_Ioi_rpow_of_lt (by norm_num : (-2 : ℝ) < -1) ha_pos,
              show (-2 + 1 : ℝ) = -1 by norm_num, Real.rpow_neg_one]
            simp
    have h_Iio : ∫ ξ in Set.Iio (-a), ‖F ξ‖ ≤ (M / a ^ N) * a⁻¹ := by
      have h_neg_eq : ∫ ξ in Set.Iio (-a), ‖F ξ‖ = ∫ ξ in Set.Ioi a, ‖F (-ξ)‖ := by
        have h_eq : Set.Ioi a = Neg.neg ⁻¹' Set.Iio (-a) := by ext ξ; simp
        rw [← MeasurePreserving.setIntegral_preimage_emb (Measure.measurePreserving_neg volume)
          measurableEmbedding_neg (fun ξ => ‖F ξ‖) (Set.Iio (-a)), ← h_eq]
      rw [h_neg_eq]
      calc ∫ ξ in Set.Ioi a, ‖F (-ξ)‖
          ≤ ∫ ξ in Set.Ioi a, (M / a ^ N) * ξ ^ (-2 : ℝ) := by
            refine setIntegral_mono_on ?_
              ((integrableOn_Ioi_rpow_of_lt (by norm_num) ha_pos).const_mul _) measurableSet_Ioi
              fun ξ hξ => ?_
            · exact (F.integrable.norm.comp_neg).integrableOn
            · have hξ_pos : 0 < ξ := lt_trans ha_pos hξ
              simpa [abs_neg, abs_of_pos hξ_pos] using
                h_decay_pt (-ξ) (by simpa [abs_neg, abs_of_pos hξ_pos] using hξ)
        _ = (M / a ^ N) * a⁻¹ := by
            rw [MeasureTheory.integral_const_mul,
              integral_Ioi_rpow_of_lt (by norm_num : (-2 : ℝ) < -1) ha_pos,
              show (-2 + 1 : ℝ) = -1 by norm_num, Real.rpow_neg_one]
            simp
    have h_tot : Real.pi * ∫ ξ in (Set.Icc (-a) a)ᶜ, ‖F ξ‖ ≤
        (2 * Real.pi * M * (2 * Real.pi) ^ (N + 1)) * ε ^ N := by
      have h_sum_bd : ∫ ξ in (Set.Icc (-a) a)ᶜ, ‖F ξ‖ ≤ 2 * (M / a ^ N * a⁻¹) := by
        linarith [h_union, h_Ioi, h_Iio]
      have h_eq_a : 2 * Real.pi * (M / a ^ N * a⁻¹) =
          2 * Real.pi * M * (2 * Real.pi) ^ (N + 1) * ε ^ (N + 1) := by
        rw [div_eq_mul_inv, ← inv_pow, mul_assoc (M), ← pow_succ]
        dsimp [a]
        rw [inv_inv, mul_pow]
        ring
      have h_eps : ε ^ (N + 1) ≤ ε ^ N := by
        rw [pow_succ]
        exact mul_le_of_le_one_right (pow_nonneg hε.le N) hε1
      calc Real.pi * ∫ ξ in (Set.Icc (-a) a)ᶜ, ‖F ξ‖
          ≤ Real.pi * (2 * (M / a ^ N * a⁻¹)) := by gcongr
        _ = 2 * Real.pi * M * (2 * Real.pi) ^ (N + 1) * ε ^ (N + 1) := by linarith [h_eq_a]
        _ ≤ 2 * Real.pi * M * (2 * Real.pi) ^ (N + 1) * ε ^ N := by gcongr
    exact h_tot.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (pow_nonneg hε.le N))

private lemma part_two (R : ℝ) (hR : 0 < R) (ε : ℝ) (hε : 0 < ε) :
    |(∫ x in -R..R, Real.sin (x / ε) / x) - (Real.pi - 2 * ε * Real.cos (R / ε) / R)| ≤
      4 * ε ^ 2 / R ^ 2 := by
  let a : ℝ := R / ε
  have ha_pos : 0 < a := by positivity
  have h_sub : ∫ x in -R..R, Real.sin (x / ε) / x = 2 * ∫ u in (0 : ℝ)..a, Real.sinc u := by
    have h0 : ∀ᵐ x : ℝ ∂volume, x ≠ 0 := by simp [ae_iff, measure_singleton]
    have h_ae : ∀ᵐ x ∂volume, x ∈ Set.uIoc (-R) R →
        Real.sin (x / ε) / x = Real.sinc (ε⁻¹ * x) * ε⁻¹ := by
      filter_upwards [h0] with x hx0 _
      rw [Real.sinc_of_ne_zero (mul_ne_zero (inv_ne_zero hε.ne') hx0)]
      field_simp [hx0, hε.ne']
    rw [intervalIntegral.integral_congr_ae h_ae, intervalIntegral.integral_mul_const,
      intervalIntegral.integral_comp_mul_left (fun u => Real.sinc u) (inv_ne_zero hε.ne'),
      smul_eq_mul, inv_inv, mul_right_comm, mul_inv_cancel₀ hε.ne', one_mul,
      mul_neg, show ε⁻¹ * R = a by dsimp [a]; ring, integral_neg_to_self_sinc]
  have h_tail : |(Real.pi / 2 - ∫ u in (0 : ℝ)..a, Real.sinc u) - Real.cos a / a| ≤ 2 / a ^ 2 := by
    have h_tend : Tendsto (fun b : ℝ => |(∫ u in a..b, Real.sinc u) - (Real.cos a / a - Real.cos b / b)|)
        atTop (𝓝 |(Real.pi / 2 - ∫ u in (0 : ℝ)..a, Real.sinc u) - Real.cos a / a|) := by
      have h_int_tend : Tendsto (fun b : ℝ => ∫ u in a..b, Real.sinc u)
          atTop (𝓝 (Real.pi / 2 - ∫ u in (0 : ℝ)..a, Real.sinc u)) := by
        have h_eq : ∀ b : ℝ, ∫ u in a..b, Real.sinc u =
            (∫ u in (0 : ℝ)..b, Real.sinc u) - ∫ u in (0 : ℝ)..a, Real.sinc u := by
          intro b
          have := intervalIntegral.integral_add_adjacent_intervals
            (Real.continuous_sinc.intervalIntegrable (μ := volume) 0 a)
            (Real.continuous_sinc.intervalIntegrable (μ := volume) a b)
          linarith
        simp_rw [h_eq]
        exact tendsto_integral_sinc.sub tendsto_const_nhds
      have h_cos_tend : Tendsto (fun b : ℝ => Real.cos b / b) atTop (𝓝 0) := by
        rw [tendsto_zero_iff_norm_tendsto_zero]
        refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
          (tendsto_inv_atTop_zero) (Eventually.of_forall fun _ => norm_nonneg _) ?_
        filter_upwards [eventually_gt_atTop (0 : ℝ)] with b hb
        simpa [abs_div] using abs_div_le_inv hb (Real.abs_cos_le_one b)
      have h_sub_tend := (h_int_tend.sub ((tendsto_const_nhds (x := Real.cos a / a)).sub h_cos_tend)).abs
      simpa [sub_zero] using h_sub_tend
    refine le_of_tendsto h_tend ?_
    filter_upwards [eventually_ge_atTop a] with b hab
    exact (ibp_sinc_interval a b ha_pos hab).1
  rw [h_sub]
  have h_eq1 : 2 * (∫ u in (0 : ℝ)..a, Real.sinc u) - (Real.pi - 2 * ε * Real.cos (R / ε) / R) =
      -2 * ((Real.pi / 2 - ∫ u in (0 : ℝ)..a, Real.sinc u) - Real.cos a / a) := by
    dsimp [a]
    field_simp
    ring
  have h_eq2 : 2 * (2 / a ^ 2) = 4 * ε ^ 2 / R ^ 2 := by
    dsimp [a]
    field_simp
    ring
  rw [h_eq1, abs_mul, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 2), ← h_eq2]
  exact mul_le_mul_of_nonneg_left h_tail (by norm_num)

theorem OMA.solution : type_of% @OMA.S_mo_350697.main :=
  ⟨part_one, part_two⟩
