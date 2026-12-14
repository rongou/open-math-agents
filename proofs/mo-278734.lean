import OMAStatements.S_mo_278734

open Set MeasureTheory

private lemma ac_min0 {x : ℝ → ℝ} {T : ℝ} (hx : AbsolutelyContinuousOnInterval x 0 T) :
    AbsolutelyContinuousOnInterval (fun t => min (x t) 0) 0 T :=
  squeeze_zero (fun _ => Finset.sum_nonneg fun _ _ => dist_nonneg) (fun E =>
    Finset.sum_le_sum fun i _ => by
      simp only [Real.dist_eq, abs_le]
      cases min_cases (x (E.2 i).1) 0 <;> cases min_cases (x (E.2 i).2) 0 <;>
        constructor <;> linarith [le_abs_self (x (E.2 i).1 - x (E.2 i).2),
          neg_le_abs (x (E.2 i).1 - x (E.2 i).2)]) hx

private lemma hasDerivAt_min0_sq (x : ℝ) :
    HasDerivAt (fun y => min y 0 * min y 0) (2 * min x 0) x := by
  rcases lt_trichotomy x 0 with h | rfl | h
  · have hev : (fun y => min y 0 * min y 0) =ᶠ[nhds x] fun y => y * y :=
      Filter.eventually_of_mem (Iio_mem_nhds h) fun y hy => by
        simp [min_eq_left (le_of_lt (mem_Iio.1 hy))]
    exact (hev.hasDerivAt_iff.2 ((hasDerivAt_id x).mul (hasDerivAt_id x))).congr_deriv
      (by simp [min_eq_left h.le]; ring)
  · rw [min_self, mul_zero, hasDerivAt_iff_tendsto]
    refine squeeze_zero (fun y => by positivity) (fun y => ?_)
      (by simpa using continuous_abs.tendsto (0 : ℝ))
    simp only [sub_zero, smul_zero, min_self, mul_zero, Real.norm_eq_abs, abs_mul]
    have h1 : |min y 0| ≤ |y| := by cases min_cases y 0 <;> simp [*]
    by_cases hy : y = 0
    · simp [hy]
    · calc |y|⁻¹ * (|min y 0| * |min y 0|) ≤ |y|⁻¹ * (|y| * |y|) := by gcongr
        _ = |y| := by field_simp [abs_ne_zero.2 hy]
  · have hev : (fun y => min y 0 * min y 0) =ᶠ[nhds x] fun _ => 0 :=
      Filter.eventually_of_mem (Ioi_mem_nhds h) fun y hy => by
        simp [min_eq_right (le_of_lt (mem_Ioi.1 hy))]
    exact (hev.hasDerivAt_iff.2 (hasDerivAt_const x 0)).congr_deriv (by simp [min_eq_right h.le])

theorem OMA.solution : type_of% @OMA.S_mo_278734.main := by
  intro δ γ umax T u q r hδ hγ hu hq hr hq' hr' h0 t ht
  obtain ⟨h0q, -, h0r, -, h0s⟩ := h0
  have hT : 0 ≤ T := ht.1.trans ht.2
  have hum : 0 ≤ umax := (hu 0).1.trans (hu 0).2
  set p : ℝ → ℝ := fun s => 1 - q s - r s
  set g : ℝ → ℝ := fun x => min x 0 * min x 0
  set M : ℝ := δ + γ + umax
  set E : ℝ → ℝ := fun s => g (p s) + g (q s) + g (r s)
  set F : ℝ → ℝ := fun s => Real.exp (-M * s) * E s
  have hp : AbsolutelyContinuousOnInterval p 0 T :=
    (((contDiffOn_const (c := (1 : ℝ))).absolutelyContinuousOnInterval).fun_sub hq).fun_sub hr
  have hF : AbsolutelyContinuousOnInterval F 0 T :=
    ((ContDiffOn.exp (contDiffOn_const.mul contDiffOn_id)).absolutelyContinuousOnInterval).mul
      ((((ac_min0 hp).mul (ac_min0 hp)).add ((ac_min0 hq).mul (ac_min0 hq))).add
        ((ac_min0 hr).mul (ac_min0 hr)))
  have hFt : AbsolutelyContinuousOnInterval F 0 t := hF.mono (by
    rw [uIcc_of_le ht.1, uIcc_of_le hT]; exact Icc_subset_Icc_right ht.2)
  have hF' : ∀ᵐ s, s ∈ Ioo 0 T → deriv F s ≤ 0 := by
    filter_upwards [hq', hr'] with s h1 h2 hs
    have hdq := h1 hs
    have hdr := h2 hs
    have hdp : HasDerivAt p (γ * r s - u s * p s) s :=
      (((hasDerivAt_const s (1 : ℝ)).sub hdq).sub hdr).congr_deriv (by dsimp [p]; ring)
    have hdE : HasDerivAt E
        (2 * min (p s) 0 * (γ * r s - u s * p s) +
         2 * min (q s) 0 * (u s * p s - δ * q s) +
         2 * min (r s) 0 * (δ * q s - γ * r s)) s :=
      (((hasDerivAt_min0_sq (p s)).comp s hdp).add ((hasDerivAt_min0_sq (q s)).comp s hdq)).add
        ((hasDerivAt_min0_sq (r s)).comp s hdr)
    have hde : HasDerivAt (fun s => Real.exp (-M * s)) (Real.exp (-M * s) * (-M * 1)) s :=
      ((hasDerivAt_id s).const_mul (-M)).exp
    have hdF : HasDerivAt F _ s := hde.mul hdE
    rw [hdF.deriv]
    set a := min (p s) 0; set b := min (q s) 0; set c := min (r s) 0
    have hap : a * p s = a * a := by cases min_cases (p s) 0 <;> simp [a, *]
    have hbq : b * q s = b * b := by cases min_cases (q s) 0 <;> simp [b, *]
    have hcr : c * r s = c * c := by cases min_cases (r s) 0 <;> simp [c, *]
    have har : a * r s ≤ a * c := mul_le_mul_of_nonpos_left (min_le_left _ _) (min_le_right _ _)
    have hbp : b * p s ≤ b * a := mul_le_mul_of_nonpos_left (min_le_left _ _) (min_le_right _ _)
    have hcq : c * q s ≤ c * b := mul_le_mul_of_nonpos_left (min_le_left _ _) (min_le_right _ _)
    have hu1 := (hu s).1; have hu2 := (hu s).2
    have hle : 2 * a * (γ * r s - u s * p s) + 2 * b * (u s * p s - δ * q s) +
        2 * c * (δ * q s - γ * r s) ≤ M * (a * a + b * b + c * c) := by
      nlinarith [mul_nonneg hγ (sq_nonneg (a - c)), mul_nonneg hu1 (sq_nonneg (b - a)),
        mul_nonneg hδ (sq_nonneg (c - b)),
        mul_nonneg (sub_nonneg.2 hu2) (add_nonneg (mul_self_nonneg a) (mul_self_nonneg b)),
        mul_nonneg hu1 (mul_self_nonneg a), mul_nonneg hδ (mul_self_nonneg b),
        mul_nonneg hγ (mul_self_nonneg c), mul_nonneg hδ (mul_self_nonneg a),
        mul_nonneg hγ (mul_self_nonneg b), mul_nonneg hum (mul_self_nonneg c)]
    nlinarith [Real.exp_pos (-M * s)]
  have hint : ∫ s in (0 : ℝ)..t, deriv F s ≤ 0 := by
    have hmono : ∫ s in (0 : ℝ)..t, deriv F s ≤ ∫ _ in (0 : ℝ)..t, (0 : ℝ) := by
      apply intervalIntegral.integral_mono_ae_restrict ht.1 hFt.intervalIntegrable_deriv
        intervalIntegrable_const
      rw [Filter.EventuallyLE, ae_restrict_iff' measurableSet_Icc]
      filter_upwards [hF', show ∀ᵐ s : ℝ, s ≠ 0 by rw [ae_iff]; simp,
        show ∀ᵐ s : ℝ, s ≠ t by rw [ae_iff]; simp] with s hs h0' ht' hm
      exact hs ⟨lt_of_le_of_ne hm.1 (Ne.symm h0'), lt_of_lt_of_le (lt_of_le_of_ne hm.2 ht') ht.2⟩
    simpa using hmono
  have hF0 : F 0 = 0 := by
    simp [F, E, g, p, min_eq_right h0q, min_eq_right h0r,
      min_eq_right (show 0 ≤ 1 - q 0 - r 0 by linarith)]
  have hE0 : E t ≤ 0 := by nlinarith [hFt.integral_deriv_eq_sub, Real.exp_pos (-M * t)]
  have hmn : min (p t) 0 = 0 ∧ min (q t) 0 = 0 ∧ min (r t) 0 = 0 := by
    refine ⟨?_, ?_, ?_⟩ <;> nlinarith [mul_self_nonneg (min (p t) 0),
      mul_self_nonneg (min (q t) 0), mul_self_nonneg (min (r t) 0)]
  have hp0 : 0 ≤ p t := by linarith [min_le_left (p t) 0]
  have hq0 : 0 ≤ q t := by linarith [min_le_left (q t) 0]
  have hr0 : 0 ≤ r t := by linarith [min_le_left (r t) 0]
  exact ⟨hq0, by linarith, hr0, by linarith, by linarith⟩
