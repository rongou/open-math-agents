import OMAStatements.S_mo_153104

open scoped Topology
open Complex MeasureTheory Filter Set

@[local simp] lemma oma_re_xy (x y : ℝ) : ((x : ℂ) + (y : ℂ) * I).re = x := by simp [add_re, mul_re]
@[local simp] lemma oma_im_xy (x y : ℝ) : ((x : ℂ) + (y : ℂ) * I).im = y := by simp [add_im, mul_im]

lemma oma_beta_norm (z : ℂ) (v : ℝ) (hz : 0 < z.re) (hv : 0 < v) :
    ‖betaIntegral z v‖ ≤ ‖betaIntegral (z.re : ℂ) v‖ := by
  have he (x : ℝ) (hx : x ∈ Ioo (0 : ℝ) 1) :
      ‖(x : ℂ) ^ (z - 1) * (1 - (x : ℂ)) ^ ((v : ℂ) - 1)‖ =
        ((x : ℂ) ^ ((z.re : ℂ) - 1) * (1 - (x : ℂ)) ^ ((v : ℂ) - 1)).re := by
    have hx' : 0 < 1 - x := sub_pos.mpr hx.2
    rw [show 1 - (x : ℂ) = ((1 - x : ℝ) : ℂ) by push_cast; rfl,
      norm_mul, norm_cpow_eq_rpow_re_of_pos hx.1, norm_cpow_eq_rpow_re_of_pos hx']
    simp only [sub_re, one_re, ofReal_re]
    rw [← ofReal_one, ← ofReal_sub, ← ofReal_sub, ← ofReal_cpow hx.1.le,
      ← ofReal_cpow hx'.le, ← ofReal_mul, ofReal_re]
  unfold betaIntegral
  calc
    _ ≤ ∫ x in (0 : ℝ)..1, ‖(x : ℂ) ^ (z - 1) * (1 - (x : ℂ)) ^ ((v : ℂ) - 1)‖ :=
      intervalIntegral.norm_integral_le_integral_norm zero_le_one
    _ = ∫ x in (0 : ℝ)..1,
        ((x : ℂ) ^ ((z.re : ℂ) - 1) * (1 - (x : ℂ)) ^ ((v : ℂ) - 1)).re :=
      intervalIntegral.integral_congr_Ioo_of_le zero_le_one he
    _ ≤ _ := by
      have h := intervalIntegral.intervalIntegral_re
        (betaIntegral_convergent (u := (z.re : ℂ)) (v := (v : ℂ)) (by simpa using hz) (by simpa using hv))
      change (∫ x in (0 : ℝ)..1, ((x : ℂ) ^ ((z.re : ℂ) - 1) * (1 - (x : ℂ)) ^ ((v : ℂ) - 1)).re) = _ at h
      rw [h]
      exact (le_abs_self _).trans (Complex.abs_re_le_norm _)

lemma oma_gamma_compare (z : ℂ) (R : ℝ) (hz : 0 < z.re) (hr : z.re < R) :
    ‖Gamma z‖ * Real.Gamma R ≤ ‖Gamma ((R : ℂ) + (z.im : ℂ) * I)‖ * Real.Gamma z.re := by
  let v := R - z.re
  have hv : 0 < v := sub_pos.mpr hr
  have hR : 0 < R := hz.trans hr
  have hv' : 0 < ((v : ℂ)).re := by simpa using hv
  have hz' : 0 < ((z.re : ℂ)).re := by simpa using hz
  have h1 : z + (v : ℂ) = (R : ℂ) + (z.im : ℂ) * I := by
    apply Complex.ext <;> simp [v, add_re, add_im, mul_re, mul_im]
  have h2 : (z.re : ℂ) + (v : ℂ) = (R : ℂ) := by
    rw [← ofReal_add]; simp [v]
  have e1 := congrArg norm (Gamma_mul_Gamma_eq_betaIntegral hz hv')
  have e2 := congrArg norm (Gamma_mul_Gamma_eq_betaIntegral hz' hv')
  simp only [norm_mul, h1, h2, Gamma_ofReal, Complex.norm_of_nonneg (Real.Gamma_pos_of_pos hv).le,
    Complex.norm_of_nonneg (Real.Gamma_pos_of_pos hz).le,
    Complex.norm_of_nonneg (Real.Gamma_pos_of_pos hR).le] at e1 e2
  apply (mul_le_mul_iff_right₀ (Real.Gamma_pos_of_pos hv)).mp
  calc
    _ = (‖Gamma z‖ * Real.Gamma v) * Real.Gamma R := by ring
    _ ≤ (‖Gamma ((R : ℂ) + (z.im : ℂ) * I)‖ * ‖betaIntegral (z.re : ℂ) v‖) * Real.Gamma R := by
      rw [e1]
      gcongr
      exact oma_beta_norm z v hz hv
    _ = _ := by
      rw [mul_assoc, mul_comm ‖betaIntegral (z.re : ℂ) v‖, ← e2]
      ring

lemma oma_gamma_half (y : ℝ) :
    ‖Gamma (((1 / 2 : ℝ) : ℂ) + (y : ℂ) * I)‖ ≤
      (2 * Real.pi + 1) * Real.exp (-(Real.pi / 2) * |y|) := by
  let z : ℂ := ((1 / 2 : ℝ) : ℂ) + (y : ℂ) * I
  have hc : 1 - z = (starRingEnd ℂ) z := by
    apply Complex.ext <;> simp [z, Complex.mul_re, Complex.mul_im] <;> ring
  have ht : Complex.sin ((Real.pi : ℂ) * z) = (Real.cosh (Real.pi * y) : ℂ) := by
    rw [show (Real.pi : ℂ) * z = (Real.pi : ℂ) / 2 + ((Real.pi * y : ℝ) : ℂ) * I by
      simp only [z, Complex.ofReal_mul, Complex.ofReal_div, Complex.ofReal_ofNat,
        Complex.ofReal_one]
      ring]
    rw [Complex.sin_add, Complex.cos_mul_I, Complex.sin_pi_div_two,
      Complex.cos_pi_div_two, one_mul, zero_mul, add_zero, Complex.ofReal_cosh]
  have hr : ‖Gamma z‖ * ‖Gamma z‖ = Real.pi / Real.cosh (Real.pi * y) := by
    have h := congrArg (fun w : ℂ => ‖w‖) (Complex.Gamma_mul_Gamma_one_sub z)
    rw [hc, Complex.Gamma_conj, ht, norm_mul, Complex.norm_conj, norm_div,
      Complex.norm_of_nonneg Real.pi_pos.le,
      Complex.norm_of_nonneg (Real.cosh_pos _).le] at h
    exact h
  have hh : Real.exp (Real.pi * |y|) / 2 ≤ Real.cosh (Real.pi * y) := by
    rw [← Real.cosh_abs (Real.pi * y), abs_mul, abs_of_pos Real.pi_pos, Real.cosh_eq]
    linarith [Real.exp_pos (-(Real.pi * |y|))]
  change ‖Gamma z‖ ≤ _
  apply le_of_sq_le_sq _ (by positivity)
  rw [pow_two ‖Gamma z‖, hr, mul_pow, pow_two (Real.exp _), ← Real.exp_add,
    show -(Real.pi / 2) * |y| + -(Real.pi / 2) * |y| = -(Real.pi * |y|) by ring,
    Real.exp_neg, ← div_eq_mul_inv]
  rw [div_le_div_iff₀ (Real.cosh_pos _) (Real.exp_pos _)]
  have h1 := mul_le_mul_of_nonneg_left hh (show 0 ≤ (2 * Real.pi + 1)^2 by positivity)
  have h2 : Real.pi ≤ (2 * Real.pi + 1)^2 / 2 := by nlinarith [Real.pi_pos, sq_nonneg Real.pi]
  nlinarith [mul_le_mul_of_nonneg_right h2 (Real.exp_pos (Real.pi * |y|)).le]

lemma oma_gamma_half_nat (n : ℕ) (β : ℝ) (hβ : β < Real.pi / 2) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ y : ℝ,
      ‖Gamma (((n : ℝ) + 1 / 2 : ℝ) + (y : ℂ) * I)‖ ≤ K * Real.exp (-β * |y|) := by
  induction n generalizing β with
  | zero =>
    refine ⟨2 * Real.pi + 1, by positivity, fun y => ?_⟩
    simp only [Nat.cast_zero, zero_add]
    refine (oma_gamma_half y).trans ?_
    gcongr
  | succ n ih =>
    let γ := (β + Real.pi / 2) / 2
    let δ := γ - β
    have hδ : 0 < δ := by dsimp [δ, γ]; linarith
    obtain ⟨K, hK, hbound⟩ := ih γ (by dsimp [γ]; linarith)
    let R : ℝ := n + 1 / 2
    have hR : 0 < R := by dsimp [R]; positivity
    refine ⟨K * (R + 1 / δ), by positivity, fun y => ?_⟩
    let z : ℂ := (R : ℂ) + (y : ℂ) * I
    have hn : z ≠ 0 := by
      intro e
      have h := congrArg Complex.re e
      have : R = 0 := by simpa [z] using h
      exact hR.ne' this
    have e : ((↑(n + 1) : ℝ) + 1 / 2 : ℝ) + (y : ℂ) * I = z + 1 := by
      push_cast
      simp only [z, R]
      push_cast
      ring
    have hzle : ‖z‖ ≤ R + |y| := by
      refine (norm_add_le _ _).trans_eq ?_
      rw [norm_mul, norm_I, mul_one, Complex.norm_of_nonneg hR.le, Complex.norm_real, Real.norm_eq_abs]
    have he : 1 ≤ Real.exp (δ * |y|) := Real.one_le_exp (by positivity)
    have hy : |y| ≤ 1 / δ * Real.exp (δ * |y|) := by
      rw [one_div, ← div_eq_inv_mul, le_div_iff₀ hδ]
      linarith [Real.add_one_le_exp (δ * |y|)]
    have hze : ‖z‖ ≤ (R + 1 / δ) * Real.exp (δ * |y|) := by
      rw [add_mul]
      exact hzle.trans (add_le_add (le_mul_of_one_le_right hR.le he) hy)
    rw [e, Gamma_add_one z hn, norm_mul]
    calc
      _ ≤ ((R + 1 / δ) * Real.exp (δ * |y|)) * (K * Real.exp (-γ * |y|)) :=
        mul_le_mul hze (hbound y) (norm_nonneg _) (by positivity)
      _ = _ := by
        rw [mul_mul_mul_comm, ← Real.exp_add, show δ * |y| + -γ * |y| = -β * |y| by dsimp [δ]; ring]
        ring

lemma oma_shift_gamma (n : ℕ) (z : ℂ) (hy : 1 ≤ |z.im|) :
    ‖Gamma z‖ ≤ ‖Gamma (z + n)‖ := by
  induction n generalizing z with
  | zero => simp
  | succ n ih =>
    have hnorm : 1 ≤ ‖z‖ := hy.trans (abs_im_le_norm z)
    have hz : z ≠ 0 := by rintro rfl; norm_num at hnorm
    have hi : 1 ≤ |(z + 1).im| := by simpa using hy
    calc
      _ ≤ ‖z‖ * ‖Gamma z‖ := le_mul_of_one_le_left (norm_nonneg _) hnorm
      _ = ‖Gamma (z + 1)‖ := by rw [Gamma_add_one z hz, norm_mul]
      _ ≤ ‖Gamma (z + ↑(n + 1))‖ := by
        convert ih (z + 1) hi using 2
        push_cast
        ring

lemma oma_gamma_tail (l r β : ℝ) (hlr : l ≤ r) (hβ : β < Real.pi / 2) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ z : ℂ, z.re ∈ Icc l r → 1 ≤ |z.im| →
      ‖Gamma z‖ ≤ K * Real.exp (-β * |z.im|) := by
  obtain ⟨m, hm⟩ := exists_nat_gt (-l)
  obtain ⟨n, hn⟩ := exists_nat_gt (r + m)
  obtain ⟨K, hK, hg⟩ := oma_gamma_half_nat n β hβ
  let R : ℝ := n + 1 / 2
  have hR : 0 < R := by dsimp [R]; positivity
  have hml : 0 < l + m := by linarith
  have hnR : r + m < R := by dsimp [R]; linarith
  have hc : ContinuousOn Real.Gamma (Icc (l + m) (r + m)) := by
    apply continuousOn_of_forall_continuousAt
    intro u hu
    apply (Real.differentiableAt_Gamma ?_).continuousAt
    intro k hk
    have hp : 0 < u := hml.trans_le hu.1
    rw [hk] at hp
    exact (not_lt_of_ge (neg_nonpos.mpr (Nat.cast_nonneg k))) hp
  obtain ⟨u, hu, hU⟩ := isCompact_Icc.exists_isMaxOn
    (nonempty_Icc.mpr (add_le_add hlr (le_refl (m : ℝ)))) hc
  have hU0 : 0 ≤ Real.Gamma u := (Real.Gamma_pos_of_pos (hml.trans_le hu.1)).le
  refine ⟨K * Real.Gamma u / Real.Gamma R, by positivity, fun z hz hy => ?_⟩
  have hzr : (z + (m : ℂ)).re = z.re + m := by simp [add_re]
  have hzi : (z + (m : ℂ)).im = z.im := by simp [add_im]
  have hmem : (z + (m : ℂ)).re ∈ Icc (l + m) (r + m) := by
    rw [hzr]
    exact ⟨by linarith [hz.1], by linarith [hz.2]⟩
  refine (oma_shift_gamma m z hy).trans ?_
  rw [div_mul_eq_mul_div, le_div_iff₀ (Real.Gamma_pos_of_pos hR)]
  have hcomp := oma_gamma_compare (z + m) R (hml.trans_le hmem.1) (hmem.2.trans_lt hnR)
  rw [hzi] at hcomp
  refine hcomp.trans ?_
  rw [mul_right_comm K]
  exact mul_le_mul (hg z.im) (hU hmem) (Real.Gamma_pos_of_pos (hml.trans_le hmem.1)).le (by positivity)

lemma oma_exp_abs_int {d : ℝ} (hd : 0 < d) : Integrable (fun t : ℝ => Real.exp (-d * |t|)) := by
  have h : IntegrableOn (fun t : ℝ => Real.exp (-d * |t|)) (Ioi 0) :=
    (exp_neg_integrableOn_Ioi 0 hd).congr_fun (fun t ht => by dsimp; rw [abs_of_pos ht]) measurableSet_Ioi
  have h' : IntegrableOn (fun t : ℝ => Real.exp (-d * |t|)) (Iio 0) := by
    simpa only [abs_neg] using (IntegrableOn.comp_neg_Iio (c := (0 : ℝ)) (by simpa only [neg_zero] using h) :
      IntegrableOn (fun t : ℝ => Real.exp (-d * |-t|)) (Iio 0))
  have he : Iio (0 : ℝ) ∪ Ioi 0 = ({0} : Set ℝ)ᶜ := by ext x; simp
  have hr : (volume : Measure ℝ).restrict ({0} : Set ℝ)ᶜ = volume :=
    Measure.restrict_eq_self_of_ae_mem (by rw [ae_iff]; simp)
  have h'' := h'.union h
  rwa [he, IntegrableOn, hr] at h''

lemma oma_envelope {l r K d : ℝ} (hlr : l ≤ r) (hd : 0 < d) (hK : 0 ≤ K) (F : ℂ → ℂ)
    (hD : ∀ z, z.re ∈ Icc l r → DifferentiableAt ℂ F z)
    (hB : ∀ z, z.re ∈ Icc l r → 1 ≤ |z.im| → ‖F z‖ ≤ K * Real.exp (-d * |z.im|)) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ z, z.re ∈ Icc l r → ‖F z‖ ≤ M * Real.exp (-d * |z.im|) := by
  let q : ℝ × ℝ → ℂ := fun p => (p.1 : ℂ) + (p.2 : ℂ) * I
  have hq : Continuous q := by dsimp [q]; fun_prop
  let S := Icc l r ×ˢ Icc (-1 : ℝ) 1
  have hco : ContinuousOn (fun p => ‖F (q p)‖) S := by
    intro p hp
    have hm : (q p).re ∈ Icc l r := by simpa [q] using hp.1
    exact ((hD _ hm).continuousAt.comp hq.continuousAt).norm.continuousWithinAt
  have hne : S.Nonempty := ⟨(l, 0), ⟨le_rfl, hlr⟩, by norm_num⟩
  obtain ⟨p, hp, hmax⟩ := (isCompact_Icc.prod isCompact_Icc : IsCompact S).exists_isMaxOn hne hco
  let L := ‖F (q p)‖
  have hL0 : 0 ≤ L := norm_nonneg _
  refine ⟨K + L * Real.exp d, by positivity, ?_⟩
  intro z hz
  by_cases ht : 1 ≤ |z.im|
  · exact (hB z hz ht).trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (by positivity)) (Real.exp_pos _).le)
  · have ht' : |z.im| ≤ 1 := (lt_of_not_ge ht).le
    have hzq : q (z.re, z.im) = z := by apply Complex.ext <;> simp [q]
    have hL : ‖F z‖ ≤ L := by
      rw [← hzq]
      exact hmax (show (z.re, z.im) ∈ S from ⟨hz, abs_le.mp ht'⟩)
    have he : 1 ≤ Real.exp (d + -d * |z.im|) := Real.one_le_exp (by nlinarith)
    calc
      _ ≤ L := hL
      _ ≤ L * Real.exp (d + -d * |z.im|) := le_mul_of_one_le_right hL0 he
      _ ≤ _ := by
        rw [Real.exp_add, ← mul_assoc, add_mul]
        exact le_add_of_nonneg_left (by positivity)

lemma oma_vertical_cont (F : ℂ → ℂ) (u : ℝ)
    (hD : ∀ z, z.re = u → DifferentiableAt ℂ F z) :
    Continuous (fun y : ℝ => F ((u : ℂ) + (y : ℂ) * I)) := by
  apply continuous_iff_continuousAt.mpr
  intro y
  exact (hD _ (by simp)).continuousAt.comp (by fun_prop : ContinuousAt (fun y : ℝ => (u : ℂ) + (y : ℂ) * I) y)

lemma oma_rectangle {l r K d : ℝ} (hlr : l ≤ r) (hd : 0 < d) (F : ℂ → ℂ)
    (hD : ∀ z, z.re ∈ Icc l r → DifferentiableAt ℂ F z)
    (hB : ∀ z, z.re ∈ Icc l r → ‖F z‖ ≤ K * Real.exp (-d * |z.im|))
    (hV : ∀ u ∈ Icc l r, Integrable (fun y : ℝ => F ((u : ℂ) + (y : ℂ) * I))) :
    (∫ y : ℝ, F ((l : ℂ) + (y : ℂ) * I)) = ∫ y : ℝ, F ((r : ℂ) + (y : ℂ) * I) := by
  let H (y : ℝ) := ∫ x in l..r, F ((x : ℂ) + (y : ℂ) * I)
  let V (u T : ℝ) := ∫ y in -T..T, F ((u : ℂ) + (y : ℂ) * I)
  have hr (T : ℝ) : H (-T) - H T + I * V r T - I * V l T = 0 := by
    have hh := Complex.integral_boundary_rect_eq_zero_of_differentiableOn F
      ((l : ℂ) + ((-T : ℝ) : ℂ) * I) ((r : ℂ) + (T : ℂ) * I) (by
        intro z hz
        apply (hD z ?_).differentiableWithinAt
        simpa [uIcc_of_le hlr] using hz.1)
    simpa [H, V, smul_eq_mul] using hh
  have hH (y : ℝ) : ‖H y‖ ≤ (K * |r - l|) * Real.exp (-d * |y|) := by
    rw [mul_right_comm]
    apply intervalIntegral.norm_integral_le_of_norm_le_const
    intro x hx
    have hmem : x ∈ Icc l r := by
      rw [uIoc_of_le hlr] at hx
      exact Ioc_subset_Icc_self hx
    simpa using hB ((x : ℂ) + (y : ℂ) * I) (by simpa using hmem)
  have he : Tendsto (fun T : ℝ => (K * |r - l|) * Real.exp (-d * T)) atTop (𝓝 0) := by
    have ht : Tendsto (fun T : ℝ => -d * T) atTop atBot :=
      tendsto_id.const_mul_atTop_of_neg (neg_neg_of_pos hd)
    simpa using tendsto_const_nhds.mul (Real.tendsto_exp_atBot.comp ht)
  have hht (s : ℝ → ℝ) (hs : ∀ᶠ t in atTop, |s t| = t) : Tendsto (fun t => H (s t)) atTop (𝓝 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds he
    · exact Eventually.of_forall fun _ => norm_nonneg _
    · filter_upwards [hs] with t ht
      simpa only [ht] using hH (s t)
  have hp : ∀ᶠ t : ℝ in atTop, 0 ≤ t := eventually_ge_atTop 0
  have hpos := hht id (hp.mono fun t ht => abs_of_nonneg ht)
  have hneg := hht (fun t => -t) (hp.mono fun t ht => by rw [abs_neg, abs_of_nonneg ht])
  have hlim (u : ℝ) (hu : u ∈ Icc l r) : Tendsto (V u) atTop
      (𝓝 (∫ y : ℝ, F ((u : ℂ) + (y : ℂ) * I))) :=
    intervalIntegral_tendsto_integral (hV u hu) tendsto_neg_atTop_atBot tendsto_id
  have heq := tendsto_nhds_unique
    (((hneg.sub hpos).add (tendsto_const_nhds.mul (hlim r ⟨hlr, le_rfl⟩))).sub
      (tendsto_const_nhds.mul (hlim l ⟨le_rfl, hlr⟩)))
    (tendsto_const_nhds.congr (fun t => (hr t).symm) :
      Tendsto (fun t : ℝ => H (-t) - H t + I * V r t - I * V l t) atTop (𝓝 0))
  simp only [sub_zero, zero_add] at heq
  exact (mul_left_cancel₀ I_ne_zero (sub_eq_zero.mp heq)).symm

lemma oma_apply_rectangle {l r M d x : ℝ} (hlr : l ≤ r) (hd : 0 < d) (hM : 0 ≤ M) (hx : 0 < x)
    (F : ℂ → ℂ)
    (hD : ∀ z, z.re ∈ Icc l r → DifferentiableAt ℂ F z)
    (hB : ∀ z, z.re ∈ Icc l r → ‖F z‖ ≤ M * Real.exp (-d * |z.im|)) :
    mellinInv l F x = mellinInv r F x := by
  let G : ℂ → ℂ := fun z => (x : ℂ) ^ (-z) * F z
  have hGD : ∀ z, z.re ∈ Icc l r → DifferentiableAt ℂ G z := by
    intro z hz
    apply DifferentiableAt.mul _ (hD z hz)
    apply DifferentiableAt.const_cpow (differentiableAt_id.neg)
    exact Or.inl (ofReal_ne_zero.mpr hx.ne')
  have hc : Continuous (fun u : ℝ => x ^ (-u)) := by
    simp_rw [Real.rpow_def_of_pos hx]
    fun_prop
  obtain ⟨m, hm, hmax⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr hlr) hc.continuousOn
  let K := x ^ (-m) * M
  have hGB : ∀ z, z.re ∈ Icc l r → ‖G z‖ ≤ K * Real.exp (-d * |z.im|) := by
    intro z hz
    dsimp [G, K]
    rw [norm_mul, norm_cpow_eq_rpow_re_of_pos hx, neg_re, mul_assoc]
    exact mul_le_mul (hmax hz) (hB z hz) (norm_nonneg _) (by positivity)
  have hi (u : ℝ) (hu : u ∈ Icc l r) : Integrable (fun y : ℝ => G ((u : ℂ) + (y : ℂ) * I)) := by
    apply ((oma_exp_abs_int hd).const_mul K).mono'
    · exact (oma_vertical_cont G u (fun z hz => hGD z (hz ▸ hu))).aestronglyMeasurable
    · exact Eventually.of_forall (fun y => by simpa using hGB ((u : ℂ) + (y : ℂ) * I) (by simpa using hu))
  simpa only [mellinInv, smul_eq_mul, G] using congrArg (fun z : ℂ => (1 / (2 * Real.pi)) • z)
    (oma_rectangle hlr hd G hGD hGB hi)

lemma oma_mellin_meas (F : ℂ → ℂ) (c : ℝ)
    (hF : Continuous (fun y : ℝ => F ((c : ℂ) + (y : ℂ) * I))) : Measurable (mellinInv c F) := by
  let X : ℝ × ℝ → ℂ := fun p => p.1
  let Y : ℝ × ℝ → ℂ := fun p => -((c : ℂ) + (p.2 : ℂ) * I)
  have hX : Measurable X := by dsimp [X]; fun_prop
  have hY : Measurable Y := by dsimp [Y]; fun_prop
  have hlog : Measurable (fun p => log (X p)) := measurable_log.comp hX
  have hXY : Measurable (fun p => X p ^ Y p) := by
    simp only [Complex.cpow_def]
    exact Measurable.ite (measurableSet_eq_fun hX measurable_const)
      (Measurable.ite (measurableSet_eq_fun hY measurable_const) measurable_const measurable_const)
      (continuous_exp.measurable.comp (hlog.mul hY))
  have hp := hXY.mul (hF.measurable.comp measurable_snd)
  have hm := (hp.stronglyMeasurable.integral_prod_right' (ν := (volume : Measure ℝ))).measurable
  exact hm.const_smul (1 / (2 * Real.pi))

lemma oma_mellin_bound (F : ℂ → ℂ) (c : ℝ) (x : ℝ) (hx : 0 < x) :
    ‖mellinInv c F x‖ ≤ ((1 / (2 * Real.pi)) * ∫ y : ℝ, ‖F ((c : ℂ) + (y : ℂ) * I)‖) * x ^ (-c) := by
  unfold mellinInv
  rw [norm_smul, Real.norm_of_nonneg (by positivity)]
  have h := norm_integral_le_integral_norm (μ := (volume : Measure ℝ))
    (fun y : ℝ => (x : ℂ) ^ (-((c : ℂ) + (y : ℂ) * I)) • F ((c : ℂ) + (y : ℂ) * I))
  simp only [norm_smul, norm_cpow_eq_rpow_re_of_pos hx, neg_re, oma_re_xy] at h
  rw [integral_const_mul] at h
  calc
    _ ≤ (1 / (2 * Real.pi)) * (x ^ (-c) * ∫ y : ℝ, ‖F ((c : ℂ) + (y : ℂ) * I)‖) :=
      mul_le_mul_of_nonneg_left h (by positivity)
    _ = _ := by ring

lemma oma_final (F : ℂ → ℂ) (c s l r : ℝ) (hls : l < s) (hsr : s < r)
    (hM : Measurable (mellinInv c F))
    (he : ∀ x : ℝ, 0 < x → ∀ u ∈ ({l, r} : Set ℝ), mellinInv c F x = mellinInv u F x) :
    IntegrableOn (fun x : ℝ => ‖mellinInv c F x‖ * x ^ (s - 1)) (Ioi 0) := by
  rw [← Ioc_union_Ioi_eq_Ioi zero_le_one, integrableOn_union]
  have hh (u : ℝ) (hu : u ∈ ({l, r} : Set ℝ)) (S : Set ℝ) (hS : MeasurableSet S)
      (hpos : S ⊆ Ioi 0) (hi : IntegrableOn (fun x : ℝ => x ^ (s - 1 - u)) S) :
      IntegrableOn (fun x : ℝ => ‖mellinInv c F x‖ * x ^ (s - 1)) S := by
    let K := (1 / (2 * Real.pi)) * ∫ y : ℝ, ‖F ((u : ℂ) + (y : ℂ) * I)‖
    have hm : Measurable (fun x : ℝ => ‖mellinInv c F x‖ * x ^ (s - 1)) :=
      hM.norm.mul (by fun_prop)
    apply (hi.const_mul K).mono' hm.aestronglyMeasurable
    filter_upwards [ae_restrict_mem hS] with x hx
    have hp : 0 < x := hpos hx
    rw [Real.norm_of_nonneg (by positivity), he x hp u hu]
    calc
      _ ≤ (K * x ^ (-u)) * x ^ (s - 1) :=
        mul_le_mul_of_nonneg_right (oma_mellin_bound F u x hp) (by positivity)
      _ = _ := by rw [mul_assoc, ← Real.rpow_add hp]; congr 2; ring
  constructor
  · apply hh l (by simp) _ measurableSet_Ioc (fun _ hx => hx.1)
    apply (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mp
    exact intervalIntegral.intervalIntegrable_rpow' (by linarith)
  · exact hh r (by simp) _ measurableSet_Ioi (Ioi_subset_Ioi zero_le_one)
      (integrableOn_Ioi_rpow_of_lt (by linarith) zero_lt_one)

theorem OMA.solution : type_of% @OMA.S_mo_153104.main := by
  intro a b α C φ hab hp hα hd hg c hac hcb σ haσ hσb
  let F : ℂ → ℂ := fun z => Gamma z * φ z
  obtain ⟨l, hal, hl⟩ := exists_between (lt_min hac haσ)
  obtain ⟨r, hr, hrb⟩ := exists_between (max_lt hcb hσb)
  have hlc : l < c := hl.trans_le (min_le_left _ _)
  have hcr : c < r := (le_max_left _ _).trans_lt hr
  have hls : l < σ := hl.trans_le (min_le_right _ _)
  have hsr : σ < r := (le_max_right _ _).trans_lt hr
  have hlr : l ≤ r := hlc.le.trans hcr.le
  have hmem (z : ℂ) (hz : z.re ∈ Icc l r) : z ∈ OMA.S_mo_153104.verticalStrip a b :=
    ⟨hal.trans_le hz.1, hz.2.trans_lt hrb⟩
  have ho : IsOpen (OMA.S_mo_153104.verticalStrip a b) :=
    (isOpen_lt continuous_const continuous_re).inter (isOpen_lt continuous_re continuous_const)
  have hD (z : ℂ) (hz : z.re ∈ Icc l r) : DifferentiableAt ℂ F z := by
    apply DifferentiableAt.mul _ ((hd z (hmem z hz)).differentiableAt (ho.mem_nhds (hmem z hz)))
    apply Complex.differentiableAt_Gamma
    intro n hn
    have hh := hmem z hz
    change a < z.re ∧ z.re < b at hh
    rw [hn, neg_re, natCast_re] at hh
    exact hp n hh
  have hC : 0 ≤ C := by
    have hh := hg (c : ℂ) (show (c : ℂ) ∈ OMA.S_mo_153104.verticalStrip a b from by
      change a < (c : ℂ).re ∧ (c : ℂ).re < b
      simpa using And.intro hac hcb)
    simpa using (norm_nonneg _).trans hh
  obtain ⟨β, hαβ, hβ⟩ := exists_between hα
  let d := β - α
  have hd0 : 0 < d := sub_pos.mpr hαβ
  obtain ⟨K, hK, hGt⟩ := oma_gamma_tail l r β hlr hβ
  have hbound (z : ℂ) (hz : z.re ∈ Icc l r) (ht : 1 ≤ |z.im|) :
      ‖F z‖ ≤ (K * C) * Real.exp (-d * |z.im|) := by
    dsimp [F]
    rw [norm_mul]
    calc
      _ ≤ (K * Real.exp (-β * |z.im|)) * (C * Real.exp (α * |z.im|)) :=
        mul_le_mul (hGt z hz ht) (hg z (hmem z hz)) (norm_nonneg _) (by positivity)
      _ = _ := by rw [mul_mul_mul_comm, ← Real.exp_add]; congr 2; dsimp [d]; ring
  obtain ⟨M, hM, hB⟩ := oma_envelope hlr hd0 (mul_nonneg hK hC) F hD hbound
  apply oma_final F c σ l r hls hsr (oma_mellin_meas F c
    (oma_vertical_cont F c fun z hz => hD z (hz ▸ ⟨hlc.le, hcr.le⟩)))
  intro x hx u hu
  rcases (by simpa only [mem_insert_iff, mem_singleton_iff] using hu : u = l ∨ u = r) with rfl | rfl
  · exact (oma_apply_rectangle hlc.le hd0 hM hx F
      (fun z hz => hD z ⟨hz.1, hz.2.trans hcr.le⟩) (fun z hz => hB z ⟨hz.1, hz.2.trans hcr.le⟩)).symm
  · exact oma_apply_rectangle hcr.le hd0 hM hx F
      (fun z hz => hD z ⟨hlc.le.trans hz.1, hz.2⟩) (fun z hz => hB z ⟨hlc.le.trans hz.1, hz.2⟩)