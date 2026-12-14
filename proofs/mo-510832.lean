import OMAStatements.S_mo_510832

open OMA.S_mo_510832 MeasureTheory

private lemma ofReal_sqrt_eq_exp {x : ℝ} (hx : 0 < x) :
    (Real.sqrt x : ℂ) = Complex.exp ((Real.log x : ℂ) * (1 / 2 : ℂ)) := by
  have h1 : Real.sqrt x = Real.exp (Real.log x * (1 / 2)) := by
    rw [Real.sqrt_eq_rpow, Real.rpow_def_of_pos hx]
  rw [h1, Complex.ofReal_exp]
  push_cast
  rfl

private lemma sqrt_norm_identity (x γ : ℝ) (hx : 0 < x) :
    (x : ℂ) ^ ((1 / 2 : ℂ) + Complex.I * (γ : ℂ)) / (Real.sqrt x : ℂ) =
      Complex.exp (Complex.I * (γ : ℂ) * (Real.log x : ℂ)) := by
  have hx0 : (x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt hx)
  rw [Complex.cpow_def_of_ne_zero hx0, ← Complex.ofReal_log (le_of_lt hx),
      ofReal_sqrt_eq_exp hx, ← Complex.exp_sub]
  congr 1
  ring

private lemma critMode_norm (α γ u : ℝ) :
    ‖critMode α γ u‖ = Real.exp ((1 / 2 - α) * u) := by
  unfold critMode
  rw [Complex.norm_exp]
  congr 1
  simp

private lemma alpha_unique (α γ : ℝ) :
    ((∀ u : ℝ, ‖critMode α γ u‖ = 1) ↔ α = 1 / 2) ∧
    ((∃ M : ℝ, ∀ u : ℝ, ‖critMode α γ u‖ ≤ M) ↔ α = 1 / 2) := by
  have hbdd_imp : (∃ M : ℝ, ∀ u : ℝ, ‖critMode α γ u‖ ≤ M) → α = 1 / 2 := by
    rintro ⟨M, hM⟩
    by_contra hne
    have hd : (1 / 2 - α) ≠ 0 := sub_ne_zero.mpr (Ne.symm hne)
    let u := max M 1 / (1 / 2 - α)
    have hle := hM u
    rw [critMode_norm] at hle
    have hmul : (1 / 2 - α) * u = max M 1 := mul_div_cancel₀ _ hd
    rw [hmul] at hle
    have hexp : max M 1 + 1 ≤ Real.exp (max M 1) := Real.add_one_le_exp _
    have hMle : M ≤ max M 1 := le_max_left M 1
    linarith
  refine ⟨⟨fun h => hbdd_imp ⟨1, fun u => le_of_eq (h u)⟩, fun h u => ?_⟩,
          ⟨hbdd_imp, fun h => ⟨1, fun u => ?_⟩⟩⟩
  · subst h
    simp [critMode_norm]
  · subst h
    simp [critMode_norm]

private lemma haar_change_of_vars (f : ℝ → ℝ) (a b : ℝ) (ha : 0 < a) (hb : 0 < b)
    (hf : ContinuousOn f (Set.uIcc a b)) :
    ∫ u in Real.log a..Real.log b, f (Real.exp u) = ∫ x in a..b, f x / x := by
  have himg : Real.exp '' Set.uIcc (Real.log a) (Real.log b) ⊆ Set.uIcc a b := by
    rintro y ⟨u, hu, rfl⟩
    rw [Set.mem_uIcc] at hu ⊢
    rcases hu with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · left
      exact ⟨by simpa [Real.exp_log ha] using Real.exp_le_exp.mpr h1,
             by simpa [Real.exp_log hb] using Real.exp_le_exp.mpr h2⟩
    · right
      exact ⟨by simpa [Real.exp_log hb] using Real.exp_le_exp.mpr h1,
             by simpa [Real.exp_log ha] using Real.exp_le_exp.mpr h2⟩
  have hpos : ∀ x ∈ Set.uIcc a b, x ≠ 0 := by
    intro x hx
    rw [Set.mem_uIcc] at hx
    rcases hx with ⟨h1, _⟩ | ⟨h1, _⟩ <;> linarith
  have hg_cont : ContinuousOn (fun x : ℝ => f x / x) (Real.exp '' Set.uIcc (Real.log a) (Real.log b)) :=
    (hf.div continuousOn_id hpos).mono himg
  have hsub := intervalIntegral.integral_comp_mul_deriv'
    (f := Real.exp) (f' := Real.exp) (g := fun x : ℝ => f x / x)
    (a := Real.log a) (b := Real.log b)
    (fun u _ => Real.hasDerivAt_exp u)
    Real.continuous_exp.continuousOn
    hg_cont
  rw [Real.exp_log ha, Real.exp_log hb] at hsub
  rw [← hsub]
  apply intervalIntegral.integral_congr
  intro u _
  simp only [Function.comp_apply]
  exact (div_mul_cancel₀ _ (Real.exp_ne_zero u)).symm

private lemma mellin_eq_fourier (g : ℝ → ℂ) (t a b : ℝ) (ha : 0 < a) (hb : 0 < b)
    (hg : ContinuousOn g (Set.uIcc a b)) :
    ∫ u in Real.log a..Real.log b,
      g (Real.exp u) / (Real.sqrt (Real.exp u) : ℂ) *
        Complex.exp (-Complex.I * (t : ℂ) * (u : ℂ)) =
    ∫ x in a..b,
      g x * (x : ℂ) ^ (-(1 / 2 : ℂ) - Complex.I * (t : ℂ)) / (x : ℂ) := by
  let h : ℝ → ℂ := fun x => g x * (x : ℂ) ^ (-(1 / 2 : ℂ) - Complex.I * (t : ℂ))
  have hpos : ∀ x ∈ Set.uIcc a b, 0 < x := by
    intro x hx
    rw [Set.mem_uIcc] at hx
    rcases hx with ⟨h1, _⟩ | ⟨h1, _⟩ <;> linarith
  have h_eq_exp : ∀ x ∈ Set.uIcc a b,
      h x = g x * Complex.exp ((Real.log x : ℂ) * (-(1 / 2 : ℂ) - Complex.I * (t : ℂ))) := by
    intro x hx
    have hx0 : (x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt (hpos x hx))
    simp only [h, Complex.cpow_def_of_ne_zero hx0, ← Complex.ofReal_log (le_of_lt (hpos x hx))]
  have hh_cont : ContinuousOn h (Set.uIcc a b) := by
    have hlog : ContinuousOn (fun x : ℝ => (Real.log x : ℂ)) (Set.uIcc a b) :=
      Complex.continuous_ofReal.comp_continuousOn
        (Real.continuousOn_log.mono fun x hx => ne_of_gt (hpos x hx))
    have hexp : ContinuousOn
        (fun x : ℝ => g x * Complex.exp ((Real.log x : ℂ) * (-(1 / 2 : ℂ) - Complex.I * (t : ℂ))))
        (Set.uIcc a b) :=
      hg.mul (Complex.continuous_exp.comp_continuousOn (hlog.mul continuousOn_const))
    exact hexp.congr h_eq_exp
  have h_exp_u : ∀ u : ℝ,
      h (Real.exp u) =
        g (Real.exp u) / (Real.sqrt (Real.exp u) : ℂ) *
          Complex.exp (-Complex.I * (t : ℂ) * (u : ℂ)) := by
    intro u
    have hpos_u : 0 < Real.exp u := Real.exp_pos u
    have hx0 : (Real.exp u : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt hpos_u)
    simp only [h, Complex.cpow_def_of_ne_zero hx0, ← Complex.ofReal_log (le_of_lt hpos_u),
      Real.log_exp, ofReal_sqrt_eq_exp hpos_u, div_eq_mul_inv, ← Complex.exp_neg]
    rw [mul_assoc, ← Complex.exp_add]
    congr 2
    ring
  have hlhs_int : IntervalIntegrable (fun u : ℝ => h (Real.exp u)) volume (Real.log a) (Real.log b) := by
    have himg : Set.MapsTo Real.exp (Set.uIcc (Real.log a) (Real.log b)) (Set.uIcc a b) := by
      intro u hu
      rw [Set.mem_uIcc] at hu ⊢
      rcases hu with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · left
        exact ⟨by simpa [Real.exp_log ha] using Real.exp_le_exp.mpr h1,
               by simpa [Real.exp_log hb] using Real.exp_le_exp.mpr h2⟩
      · right
        exact ⟨by simpa [Real.exp_log hb] using Real.exp_le_exp.mpr h1,
               by simpa [Real.exp_log ha] using Real.exp_le_exp.mpr h2⟩
    exact (hh_cont.comp Real.continuous_exp.continuousOn himg).intervalIntegrable
  have hrhs_int : IntervalIntegrable (fun x : ℝ => h x / (x : ℂ)) volume a b := by
    have hcont : ContinuousOn (fun x : ℝ => h x / (x : ℂ)) (Set.uIcc a b) :=
      hh_cont.div Complex.continuous_ofReal.continuousOn
        (fun x hx => Complex.ofReal_ne_zero.mpr (ne_of_gt (hpos x hx)))
    exact hcont.intervalIntegrable
  have hgoal : ∫ u in Real.log a..Real.log b, h (Real.exp u) = ∫ x in a..b, h x / (x : ℂ) := by
    apply Complex.ext
    · rw [← Complex.reCLM_apply, ← Complex.reCLM_apply,
          ← Complex.reCLM.intervalIntegral_comp_comm hlhs_int,
          ← Complex.reCLM.intervalIntegral_comp_comm hrhs_int]
      have hre_div : ∀ x ∈ Set.uIcc a b, (h x / (x : ℂ)).re = (h x).re / x := by
        intro x _
        rw [div_eq_mul_inv, ← Complex.ofReal_inv, Complex.mul_re, Complex.ofReal_re,
            Complex.ofReal_im, mul_zero, sub_zero, div_eq_mul_inv]
      have hre_eq := haar_change_of_vars (fun x => (h x).re) a b ha hb
        (Complex.continuous_re.comp_continuousOn hh_cont)
      simpa only [Function.comp_apply, Complex.reCLM_apply] using
        hre_eq.trans (intervalIntegral.integral_congr fun x hx => (hre_div x hx).symm)
    · rw [← Complex.imCLM_apply, ← Complex.imCLM_apply,
          ← Complex.imCLM.intervalIntegral_comp_comm hlhs_int,
          ← Complex.imCLM.intervalIntegral_comp_comm hrhs_int]
      have him_div : ∀ x ∈ Set.uIcc a b, (h x / (x : ℂ)).im = (h x).im / x := by
        intro x _
        rw [div_eq_mul_inv, ← Complex.ofReal_inv, Complex.mul_im, Complex.ofReal_re,
            Complex.ofReal_im, mul_zero, zero_add, div_eq_mul_inv]
      have him_eq := haar_change_of_vars (fun x => (h x).im) a b ha hb
        (Complex.continuous_im.comp_continuousOn hh_cont)
      simpa only [Function.comp_apply, Complex.imCLM_apply] using
        him_eq.trans (intervalIntegral.integral_congr fun x hx => (him_div x hx).symm)
  simpa only [h_exp_u] using hgoal

private lemma euler_dilation_eigen (x γ : ℝ) (hx : 0 < x) :
    HasDerivAt (fun y : ℝ => Complex.exp (Complex.I * (γ : ℂ) * (Real.log y : ℂ)))
      (Complex.I * (γ : ℂ) / (x : ℂ) *
        Complex.exp (Complex.I * (γ : ℂ) * (Real.log x : ℂ))) x := by
  have hlog : HasDerivAt (fun y : ℝ => (Real.log y : ℂ)) ((x⁻¹ : ℝ) : ℂ) x :=
    (Real.hasDerivAt_log (ne_of_gt hx)).ofReal_comp
  have hmul : HasDerivAt (fun y : ℝ => Complex.I * (γ : ℂ) * (Real.log y : ℂ))
      (Complex.I * (γ : ℂ) * ((x⁻¹ : ℝ) : ℂ)) x :=
    hlog.const_mul (Complex.I * (γ : ℂ))
  have hexp := (Complex.hasDerivAt_exp (Complex.I * (γ : ℂ) * (Real.log x : ℂ))).comp x hmul
  have hderiv : Complex.exp (Complex.I * (γ : ℂ) * (Real.log x : ℂ)) *
      (Complex.I * (γ : ℂ) * ((x⁻¹ : ℝ) : ℂ)) =
      Complex.I * (γ : ℂ) / (x : ℂ) *
        Complex.exp (Complex.I * (γ : ℂ) * (Real.log x : ℂ)) := by
    push_cast
    rw [div_eq_mul_inv]
    ring
  exact hderiv ▸ hexp

private lemma cesaro_exp_tendsto (δ : ℝ) :
    Filter.Tendsto
      (fun T : ℝ => ((2 * T : ℝ) : ℂ)⁻¹ *
        ∫ u in (-T)..T, Complex.exp (Complex.I * (δ : ℂ) * (u : ℂ)))
      Filter.atTop (nhds (if δ = 0 then (1 : ℂ) else 0)) := by
  by_cases hδ : δ = 0
  · subst hδ
    rw [if_pos rfl]
    refine Filter.Tendsto.congr' ?_ tendsto_const_nhds
    filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with T hT
    have hT0 : (2 * T : ℂ) ≠ 0 := by
      have : (2 * T : ℝ) ≠ 0 := by linarith
      exact_mod_cast this
    simp only [Complex.ofReal_zero, mul_zero, zero_mul, Complex.exp_zero,
      intervalIntegral.integral_const, Complex.real_smul, mul_one]
    push_cast
    have hsub : (T : ℂ) - -(T : ℂ) = 2 * (T : ℂ) := by ring
    rw [hsub]
    exact (inv_mul_cancel₀ hT0).symm
  · rw [if_neg hδ]
    have hIδ : Complex.I * (δ : ℂ) ≠ 0 :=
      mul_ne_zero Complex.I_ne_zero (Complex.ofReal_ne_zero.mpr hδ)
    have hint_eq : ∀ T : ℝ,
        ∫ u in (-T)..T, Complex.exp (Complex.I * (δ : ℂ) * (u : ℂ)) =
          (Complex.exp (Complex.I * (δ : ℂ) * (T : ℂ)) -
            Complex.exp (Complex.I * (δ : ℂ) * ((-T : ℝ) : ℂ))) / (Complex.I * (δ : ℂ)) := by
      intro T
      have hd : ∀ u ∈ Set.uIcc (-T) T,
          HasDerivAt (fun y : ℝ => Complex.exp (Complex.I * (δ : ℂ) * (y : ℂ)) / (Complex.I * (δ : ℂ)))
            (Complex.exp (Complex.I * (δ : ℂ) * (u : ℂ))) u := by
        intro u _
        have hlin : HasDerivAt (fun y : ℝ => Complex.I * (δ : ℂ) * (y : ℂ))
            (Complex.I * (δ : ℂ)) u := by
          have h1 := (hasDerivAt_id' u).ofReal_comp.const_mul (Complex.I * (δ : ℂ))
          simpa using h1
        have he := (Complex.hasDerivAt_exp (Complex.I * (δ : ℂ) * (u : ℂ))).comp u hlin
        have hdiv := he.div_const (Complex.I * (δ : ℂ))
        have hderiv : Complex.exp (Complex.I * (δ : ℂ) * (u : ℂ)) * (Complex.I * (δ : ℂ)) /
            (Complex.I * (δ : ℂ)) = Complex.exp (Complex.I * (δ : ℂ) * (u : ℂ)) :=
          mul_div_cancel_right₀ _ hIδ
        exact hderiv ▸ hdiv
      have hcont : Continuous (fun u : ℝ => Complex.exp (Complex.I * (δ : ℂ) * (u : ℂ))) :=
        Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd (hcont.intervalIntegrable (-T) T),
          sub_div]
    have hbound : Filter.Tendsto (fun T : ℝ => (|δ| * T)⁻¹) Filter.atTop (nhds 0) := by
      have hpos : 0 < |δ| := abs_pos.mpr hδ
      exact tendsto_inv_atTop_zero.comp (Filter.Tendsto.const_mul_atTop hpos Filter.tendsto_id)
    rw [tendsto_zero_iff_norm_tendsto_zero]
    refine squeeze_zero' (Filter.Eventually.of_forall fun _ => norm_nonneg _) ?_ hbound
    filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with T hT
    rw [hint_eq T, norm_mul, norm_inv, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos (by linarith : 0 < 2 * T), norm_div, norm_mul, Complex.norm_I, one_mul,
        Complex.norm_real, Real.norm_eq_abs]
    have h1 : ‖Complex.exp (Complex.I * (δ : ℂ) * (T : ℂ))‖ = 1 := by
      have harg : Complex.I * (δ : ℂ) * (T : ℂ) = ((δ * T : ℝ) : ℂ) * Complex.I := by
        push_cast; ring
      rw [harg, Complex.norm_exp_ofReal_mul_I]
    have h2 : ‖Complex.exp (Complex.I * (δ : ℂ) * ((-T : ℝ) : ℂ))‖ = 1 := by
      have harg : Complex.I * (δ : ℂ) * ((-T : ℝ) : ℂ) = ((δ * (-T) : ℝ) : ℂ) * Complex.I := by
        push_cast; ring
      rw [harg, Complex.norm_exp_ofReal_mul_I]
    have htri : ‖Complex.exp (Complex.I * (δ : ℂ) * (T : ℂ)) -
        Complex.exp (Complex.I * (δ : ℂ) * ((-T : ℝ) : ℂ))‖ ≤ 2 := by
      calc ‖Complex.exp (Complex.I * (δ : ℂ) * (T : ℂ)) -
              Complex.exp (Complex.I * (δ : ℂ) * ((-T : ℝ) : ℂ))‖
          ≤ ‖Complex.exp (Complex.I * (δ : ℂ) * (T : ℂ))‖ +
              ‖Complex.exp (Complex.I * (δ : ℂ) * ((-T : ℝ) : ℂ))‖ := norm_sub_le _ _
        _ = 1 + 1 := by rw [h1, h2]
        _ = 2 := by norm_num
    have hδpos : 0 < |δ| := abs_pos.mpr hδ
    have h2T : 0 < 2 * T := by linarith
    calc (2 * T)⁻¹ * (‖Complex.exp (Complex.I * (δ : ℂ) * (T : ℂ)) -
            Complex.exp (Complex.I * (δ : ℂ) * ((-T : ℝ) : ℂ))‖ / |δ|)
        ≤ (2 * T)⁻¹ * (2 / |δ|) :=
          mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right htri (le_of_lt hδpos))
            (inv_nonneg.mpr (le_of_lt h2T))
      _ = (|δ| * T)⁻¹ := by
          field_simp [ne_of_gt hδpos, ne_of_gt hT]

private lemma explicitSum_cesaro_autocorr (S : Finset ℝ) (τ : ℝ) :
    Filter.Tendsto (fun T : ℝ => autocorr (explicitSum S) T τ) Filter.atTop
      (nhds (∑ γ ∈ S, Complex.exp (Complex.I * (γ : ℂ) * (τ : ℂ)) /
        ((1 / 4 : ℂ) + (γ : ℂ) ^ 2))) := by
  have hexpand : ∀ u : ℝ,
      explicitSum S (u + τ) * starRingEnd ℂ (explicitSum S u) =
        ∑ γ₁ ∈ S, ∑ γ₂ ∈ S,
          (Complex.exp (Complex.I * (γ₁ : ℂ) * (τ : ℂ)) /
            (((1 / 2 : ℂ) + Complex.I * (γ₁ : ℂ)) * ((1 / 2 : ℂ) - Complex.I * (γ₂ : ℂ)))) *
          Complex.exp (Complex.I * ((γ₁ - γ₂ : ℝ) : ℂ) * (u : ℂ)) := by
    intro u
    unfold explicitSum
    rw [map_sum, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro γ₁ _
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro γ₂ _
    rw [map_div₀, ← Complex.exp_conj]
    have hconj_num : starRingEnd ℂ (Complex.I * (γ₂ : ℂ) * (u : ℂ)) =
        -(Complex.I * (γ₂ : ℂ) * (u : ℂ)) := by
      simp [Complex.conj_I, Complex.conj_ofReal]
    have hconj_den : starRingEnd ℂ ((1 / 2 : ℂ) + Complex.I * (γ₂ : ℂ)) =
        (1 / 2 : ℂ) - Complex.I * (γ₂ : ℂ) := by
      simp [Complex.conj_I, Complex.conj_ofReal, sub_eq_add_neg, map_ofNat]
    rw [hconj_num, hconj_den]
    have hexp_mul : Complex.exp (Complex.I * (γ₁ : ℂ) * ((u + τ : ℝ) : ℂ)) *
        Complex.exp (-(Complex.I * (γ₂ : ℂ) * (u : ℂ))) =
        Complex.exp (Complex.I * (γ₁ : ℂ) * (τ : ℂ)) *
          Complex.exp (Complex.I * ((γ₁ - γ₂ : ℝ) : ℂ) * (u : ℂ)) := by
      rw [← Complex.exp_add, ← Complex.exp_add]
      congr 1
      push_cast
      ring
    calc Complex.exp (Complex.I * (γ₁ : ℂ) * ((u + τ : ℝ) : ℂ)) /
            ((1 / 2 : ℂ) + Complex.I * (γ₁ : ℂ)) *
          (Complex.exp (-(Complex.I * (γ₂ : ℂ) * (u : ℂ))) /
            ((1 / 2 : ℂ) - Complex.I * (γ₂ : ℂ)))
        = (Complex.exp (Complex.I * (γ₁ : ℂ) * ((u + τ : ℝ) : ℂ)) *
            Complex.exp (-(Complex.I * (γ₂ : ℂ) * (u : ℂ)))) /
          (((1 / 2 : ℂ) + Complex.I * (γ₁ : ℂ)) * ((1 / 2 : ℂ) - Complex.I * (γ₂ : ℂ))) := by
          exact div_mul_div_comm _ _ _ _
      _ = (Complex.exp (Complex.I * (γ₁ : ℂ) * (τ : ℂ)) *
            Complex.exp (Complex.I * ((γ₁ - γ₂ : ℝ) : ℂ) * (u : ℂ))) /
          (((1 / 2 : ℂ) + Complex.I * (γ₁ : ℂ)) * ((1 / 2 : ℂ) - Complex.I * (γ₂ : ℂ))) := by
          rw [hexp_mul]
      _ = (Complex.exp (Complex.I * (γ₁ : ℂ) * (τ : ℂ)) /
            (((1 / 2 : ℂ) + Complex.I * (γ₁ : ℂ)) * ((1 / 2 : ℂ) - Complex.I * (γ₂ : ℂ)))) *
          Complex.exp (Complex.I * ((γ₁ - γ₂ : ℝ) : ℂ) * (u : ℂ)) := by
          ring
  have hauto_eq : ∀ T : ℝ,
      autocorr (explicitSum S) T τ =
        ∑ γ₁ ∈ S, ∑ γ₂ ∈ S,
          (Complex.exp (Complex.I * (γ₁ : ℂ) * (τ : ℂ)) /
            (((1 / 2 : ℂ) + Complex.I * (γ₁ : ℂ)) * ((1 / 2 : ℂ) - Complex.I * (γ₂ : ℂ)))) *
          (((2 * T : ℝ) : ℂ)⁻¹ *
            ∫ u in (-T)..T, Complex.exp (Complex.I * ((γ₁ - γ₂ : ℝ) : ℂ) * (u : ℂ))) := by
    intro T
    unfold autocorr
    simp_rw [hexpand]
    have hcont_term : ∀ γ₁ γ₂ : ℝ,
        Continuous (fun u : ℝ =>
          (Complex.exp (Complex.I * (γ₁ : ℂ) * (τ : ℂ)) /
            (((1 / 2 : ℂ) + Complex.I * (γ₁ : ℂ)) * ((1 / 2 : ℂ) - Complex.I * (γ₂ : ℂ)))) *
          Complex.exp (Complex.I * ((γ₁ - γ₂ : ℝ) : ℂ) * (u : ℂ))) := by
      intro γ₁ γ₂
      exact continuous_const.mul
        (Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal))
    have hint_outer : ∀ γ₁ ∈ S,
        IntervalIntegrable
          (fun u : ℝ => ∑ γ₂ ∈ S,
            (Complex.exp (Complex.I * (γ₁ : ℂ) * (τ : ℂ)) /
              (((1 / 2 : ℂ) + Complex.I * (γ₁ : ℂ)) * ((1 / 2 : ℂ) - Complex.I * (γ₂ : ℂ)))) *
            Complex.exp (Complex.I * ((γ₁ - γ₂ : ℝ) : ℂ) * (u : ℂ)))
          volume (-T) T := by
      intro γ₁ _
      exact (continuous_finsetSum S fun γ₂ _ => hcont_term γ₁ γ₂).intervalIntegrable (-T) T
    rw [intervalIntegral.integral_finsetSum hint_outer]
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro γ₁ _
    rw [intervalIntegral.integral_finsetSum fun γ₂ _ =>
          (hcont_term γ₁ γ₂).intervalIntegrable (-T) T, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro γ₂ _
    rw [intervalIntegral.integral_const_mul]
    ring
  simp_rw [hauto_eq]
  have htarget :
      (∑ γ ∈ S, Complex.exp (Complex.I * (γ : ℂ) * (τ : ℂ)) / ((1 / 4 : ℂ) + (γ : ℂ) ^ 2)) =
      ∑ γ₁ ∈ S, ∑ γ₂ ∈ S,
        (Complex.exp (Complex.I * (γ₁ : ℂ) * (τ : ℂ)) /
          (((1 / 2 : ℂ) + Complex.I * (γ₁ : ℂ)) * ((1 / 2 : ℂ) - Complex.I * (γ₂ : ℂ)))) *
        (if γ₁ - γ₂ = 0 then (1 : ℂ) else 0) := by
    apply Finset.sum_congr rfl
    intro γ₁ hγ₁
    rw [Finset.sum_eq_single γ₁]
    · rw [sub_self, if_pos rfl, mul_one]
      congr 1
      have hsq : ((1 / 2 : ℂ) + Complex.I * (γ₁ : ℂ)) * ((1 / 2 : ℂ) - Complex.I * (γ₁ : ℂ)) =
          (1 / 4 : ℂ) + (γ₁ : ℂ) ^ 2 := by
        calc ((1 / 2 : ℂ) + Complex.I * (γ₁ : ℂ)) * ((1 / 2 : ℂ) - Complex.I * (γ₁ : ℂ))
            = (1 / 4 : ℂ) - Complex.I ^ 2 * (γ₁ : ℂ) ^ 2 := by ring
          _ = (1 / 4 : ℂ) + (γ₁ : ℂ) ^ 2 := by rw [Complex.I_sq]; ring
      rw [hsq]
    · intro γ₂ _ hne
      rw [if_neg (sub_ne_zero.mpr (Ne.symm hne)), mul_zero]
    · intro h
      exact absurd hγ₁ h
  rw [htarget]
  refine tendsto_finsetSum S fun γ₁ _ => tendsto_finsetSum S fun γ₂ _ => ?_
  exact (cesaro_exp_tendsto (γ₁ - γ₂)).const_mul _

theorem OMA.solution : type_of% @OMA.S_mo_510832.main :=
  ⟨⟨sqrt_norm_identity, alpha_unique⟩,
   ⟨haar_change_of_vars, mellin_eq_fourier, euler_dilation_eigen⟩,
   explicitSum_cesaro_autocorr⟩
