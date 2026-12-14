import OMAStatements.S_mo_50671
/- References:
Li Yutian, Quotient of two Laplace integrals (2), 2010, https://mathoverflow.net/questions/50671
Stefan Banach and Hugo Steinhaus, Sur le principe de la condensation de singularités, 1927, https://doi.org/10.4064/fm-9-1-50-61
-/

open Filter Topology MeasureTheory Set

namespace Laplace50671

noncomputable def exponent (x : ℝ) : ℂ :=
  Complex.I * (x : ℂ)^2 - (x : ℂ)^6

noncomputable def phase (x : ℝ) : ℂ := Complex.exp (exponent x)

noncomputable def weight (x : ℝ) : ℂ := Complex.I - 3 * (x : ℂ)^4

noncomputable def denominator (n : ℕ) : ℂ :=
  ∫ x in (-1 : ℝ)..1, weight x * phase x ^ n

theorem phase_smooth : ContDiff ℝ 1 phase := by
  unfold phase exponent
  have hcast : ContDiff ℝ 1 (fun x : ℝ => (x : ℂ)) := Complex.ofRealCLM.contDiff
  exact ((contDiff_const.mul (hcast.pow 2)).sub (hcast.pow 6)).cexp

theorem weight_continuous : Continuous weight := by
  unfold weight
  fun_prop

theorem phase_norm (x : ℝ) : ‖phase x‖ = Real.exp (-(x^6)) := by
  rw [phase, Complex.norm_exp]
  congr 1
  simp [exponent, ← Complex.ofReal_pow, Complex.mul_re]

theorem phase_norm_le (x : ℝ) (n : ℕ) : ‖phase x ^ n‖ ≤ 1 := by
  rw [norm_pow, phase_norm]
  exact pow_le_one₀ (Real.exp_nonneg _)
    (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity)))

theorem phase_deriv (n : ℕ) (x : ℝ) :
    HasDerivAt (fun y => phase y ^ n)
      (2 * (n : ℂ) * (x : ℂ) * weight x * phase x ^ n) x := by
  have hx := (hasDerivAt_id x).ofReal_comp
  have hp : HasDerivAt exponent (2 * (x : ℂ) * weight x) x := by
    have h := ((hx.pow 2).const_mul Complex.I).sub (hx.pow 6)
    change HasDerivAt exponent _ x at h
    convert h using 1
    simp [weight]
    ring
  have he := (hp.const_mul (n : ℂ)).cexp
  have hexp (y : ℝ) : Complex.exp ((n : ℂ) * exponent y) = phase y ^ n :=
    Complex.exp_nat_mul _ _
  change HasDerivAt (fun y => Complex.exp ((n : ℂ) * exponent y))
    (Complex.exp ((n : ℂ) * exponent x) * ((n : ℂ) * (2 * (x : ℂ) * weight x))) x at he
  simp only [hexp] at he
  convert he using 1
  ring

theorem even_integral {g : ℝ → ℂ} (hc : Continuous g) (he : Function.Even g) :
    (∫ x in (-1 : ℝ)..1, g x) = 2 * ∫ x in (0 : ℝ)..1, g x := by
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (hc.intervalIntegrable (-1) 0) (hc.intervalIntegrable 0 1)]
  have h := intervalIntegral.integral_comp_neg (a := 0) (b := 1) g
  have he' (x : ℝ) : g (-x) = g x := he x
  simp only [he', neg_zero] at h
  rw [← h, two_mul]

theorem inverse_norm {x d : ℝ} (hd : 0 < d) (hx : d ≤ x) :
    ‖(x : ℂ)‖⁻¹ ≤ d⁻¹ := by
  rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (hd.trans_le hx)]
  exact inv_anti₀ hd hx

-- The derivative of the quotient F gives an integral identity on [d, 1].
theorem tail_estimate (n : ℕ) (hn : 0 < n) {d : ℝ} (hd : 0 < d) (hd1 : d ≤ 1) :
    ‖∫ x in d..1, weight x * phase x ^ n‖ ≤ 3 * (d⁻¹)^2 / (2 * n) := by
  let g : ℝ → ℂ := fun x => weight x * phase x ^ n
  let r : ℝ → ℂ := fun x => phase x ^ n / (x : ℂ)^2
  let F : ℝ → ℂ := fun x => phase x ^ n / (x : ℂ)
  have hg : Continuous g := weight_continuous.mul (phase_smooth.continuous.pow n)
  have hr : ContinuousOn r (uIcc d 1) := by
    rw [uIcc_of_le hd1]
    apply (phase_smooth.continuous.pow n).continuousOn.div (by fun_prop)
    intro x hx
    exact pow_ne_zero _ (Complex.ofReal_ne_zero.mpr (hd.trans_le hx.1).ne')
  have hder (x : ℝ) (hx : x ∈ uIcc d 1) :
      HasDerivAt F (2 * (n : ℂ) * g x - r x) x := by
    rw [uIcc_of_le hd1] at hx
    have hx0 := Complex.ofReal_ne_zero.mpr (hd.trans_le hx.1).ne'
    have h := (phase_deriv n x).div (hasDerivAt_id x).ofReal_comp hx0
    change HasDerivAt F _ x at h
    convert h using 1
    try simp only [g, r, id_eq, Complex.ofReal_one]
    field_simp [hx0] <;> ring
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hder
    (((hg.const_mul (2 * (n : ℂ))).continuousOn.sub hr).intervalIntegrable)
  rw [intervalIntegral.integral_sub ((hg.const_mul _).intervalIntegrable d 1)
    hr.intervalIntegrable, intervalIntegral.integral_const_mul, sub_eq_iff_eq_add] at hftc
  have hinv : 1 ≤ d⁻¹ := by simpa using (inv_anti₀ hd hd1)
  have hF (x : ℝ) (hx : d ≤ x) : ‖F x‖ ≤ d⁻¹ := by
    change ‖phase x ^ n / (x : ℂ)‖ ≤ _
    rw [norm_div, div_eq_mul_inv]
    exact mul_le_of_le_one_left (by positivity) (phase_norm_le x n) |>.trans
      (inverse_norm hd hx)
  have hR : ‖∫ x in d..1, r x‖ ≤ (d⁻¹)^2 := by
    have h := intervalIntegral.norm_integral_le_of_norm_le_const
      (a := d) (b := 1) (f := r) (C := (d⁻¹)^2) (by
        intro x hx
        rw [uIoc_of_le hd1] at hx
        change ‖phase x ^ n / (x : ℂ)^2‖ ≤ _
        rw [norm_div, norm_pow (x : ℂ), div_eq_mul_inv, ← inv_pow]
        exact (mul_le_of_le_one_left (by positivity) (phase_norm_le x n)).trans
          (pow_le_pow_left₀ (by positivity) (inverse_norm hd hx.1.le) 2))
    rw [abs_of_nonneg (sub_nonneg.mpr hd1)] at h
    exact h.trans (mul_le_of_le_one_right (by positivity) (by linarith))
  have hnorm := congrArg norm hftc
  rw [norm_mul, norm_mul, Complex.norm_natCast] at hnorm
  norm_num at hnorm
  apply (le_div_iff₀ (by positivity : 0 < 2 * (n : ℝ))).mpr
  rw [mul_comm, hnorm]
  have hlin : d⁻¹ ≤ (d⁻¹)^2 := le_self_pow₀ hinv (by norm_num)
  have htri := norm_add_le (F 1 - F d) (∫ x in d..1, r x)
  have hsub := norm_sub_le (F 1) (F d)
  linarith [hF 1 hd1, hF d le_rfl]

theorem denominator_estimate (m : ℕ) (hm : 0 < m) :
    ‖denominator (m^6)‖ ≤ 12 / (m : ℝ)^2 := by
  let n := m^6
  let d := ((m : ℝ)^2)⁻¹
  have hm1 : 1 ≤ (m : ℝ) := by exact_mod_cast hm
  have hm0 : (0 : ℝ) < m := by exact_mod_cast hm
  have hd : 0 < d := by dsimp [d]; positivity
  have hd1 : d ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ hm1)
  let g : ℝ → ℂ := fun x => weight x * phase x ^ n
  have hg : Continuous g := weight_continuous.mul (phase_smooth.continuous.pow n)
  have hg_even : Function.Even g := by
    intro x
    have h2 : ((-x : ℝ) : ℂ)^2 = (x : ℂ)^2 := by push_cast; ring
    have h4 : ((-x : ℝ) : ℂ)^4 = (x : ℂ)^4 := by push_cast; ring
    have h6 : ((-x : ℝ) : ℂ)^6 = (x : ℂ)^6 := by push_cast; ring
    simp only [g, phase, exponent, weight, h2, h4, h6]
  change ‖∫ x in (-1 : ℝ)..1, g x‖ ≤ _
  rw [even_integral hg hg_even, norm_mul]
  norm_num
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (hg.intervalIntegrable 0 d) (hg.intervalIntegrable d 1)]
  have hcenter : ‖∫ x in (0 : ℝ)..d, g x‖ ≤ 4 * d := by
    simpa only [sub_zero, abs_of_pos hd] using
      (intervalIntegral.norm_integral_le_of_norm_le_const
        (a := 0) (b := d) (f := g) (C := 4) (by
          intro x hx
          rw [uIoc_of_le hd.le] at hx
          have hx4 : x^4 ≤ 1 := pow_le_one₀ hx.1.le (hx.2.trans hd1)
          change ‖weight x * phase x ^ n‖ ≤ 4
          rw [norm_mul]
          apply (mul_le_of_le_one_right (norm_nonneg _) (phase_norm_le x n)).trans
          rw [weight]
          apply (norm_sub_le _ _).trans
          change ‖Complex.I‖ + ‖(3 : ℂ) * (x : ℂ)^4‖ ≤ 4
          rw [Complex.norm_I, norm_mul, Complex.norm_ofNat, norm_pow,
            Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hx.1.le]
          linarith))
  have htail := tail_estimate n (by dsimp [n]; positivity) hd hd1
  have htail' : ‖∫ x in d..1, g x‖ ≤ (3 / 2) * d := by
    apply htail.trans_eq
    dsimp [n, d]
    push_cast
    rw [inv_inv]
    field_simp [hm0.ne']
  have htri := norm_add_le (∫ x in (0 : ℝ)..d, g x) (∫ x in d..1, g x)
  rw [div_eq_mul_inv]
  change _ ≤ 12 * d
  linarith

end Laplace50671
namespace Laplace50671

open scoped BoundedContinuousFunction

noncomputable def numerator (n : ℕ) (φ : ℝ →ᵇ ℂ) : ℂ :=
  ∫ x in (-1 : ℝ)..1, φ x * phase x ^ n

noncomputable def normalized (n : ℕ) : (ℝ →ᵇ ℂ) →L[ℂ] ℂ := by
  let T : (ℝ →ᵇ ℂ) →ₗ[ℂ] ℂ :=
    { toFun := fun φ => numerator n φ / denominator n
      map_add' := by
        intro φ ψ
        change numerator n (φ + ψ) / _ = numerator n φ / _ + numerator n ψ / _
        rw [← add_div]
        congr 1
        simpa [numerator, add_mul] using
          (intervalIntegral.integral_add (μ := volume)
            ((φ.continuous.mul (phase_smooth.continuous.pow n)).intervalIntegrable (-1) 1)
            ((ψ.continuous.mul (phase_smooth.continuous.pow n)).intervalIntegrable (-1) 1))
      map_smul' := by
        intro c φ
        change numerator n (c • φ) / _ = c * (numerator n φ / _)
        rw [← mul_div_assoc]
        congr 1
        simp [numerator, BoundedContinuousFunction.smul_apply, smul_eq_mul,
          mul_assoc, intervalIntegral.integral_const_mul] }
  apply T.mkContinuous (2 / ‖denominator n‖)
  intro φ
  change ‖numerator n φ / denominator n‖ ≤ _
  have h := intervalIntegral.norm_integral_le_of_norm_le_const
    (a := -1) (b := 1) (f := fun x => φ x * phase x ^ n) (C := ‖φ‖) (by
      intro x _
      rw [norm_mul]
      exact (mul_le_of_le_one_right (norm_nonneg _) (phase_norm_le x n)).trans
        (φ.norm_coe_le_norm x))
  have hnum : ‖numerator n φ‖ ≤ 2 * ‖φ‖ := by
    unfold numerator
    norm_num at h
    simpa [mul_comm] using h
  rw [norm_div]
  calc
    _ ≤ (2 * ‖φ‖) / ‖denominator n‖ := div_le_div_of_nonneg_right hnum (norm_nonneg _)
    _ = _ := by ring

theorem normalized_apply (n : ℕ) (φ : ℝ →ᵇ ℂ) :
    normalized n φ = numerator n φ / denominator n := rfl

noncomputable def testPhase (n : ℕ) (x : ℝ) : ℂ :=
  Complex.exp (-Complex.I * (n : ℂ) * (x : ℂ)^2)

theorem testPhase_norm (n : ℕ) (x : ℝ) : ‖testPhase n x‖ = 1 := by
  simp [testPhase, Complex.norm_exp, ← Complex.ofReal_pow, Complex.mul_re, Complex.mul_im]

noncomputable def test (n : ℕ) : ℝ →ᵇ ℂ :=
  BoundedContinuousFunction.ofNormedAddCommGroup (testPhase n)
    (by unfold testPhase; fun_prop) 1 (fun x => (testPhase_norm n x).le)

theorem test_norm (n : ℕ) : ‖test n‖ ≤ 1 := by
  exact (BoundedContinuousFunction.norm_le (f := test n) (C := 1) (by norm_num)).mpr
    (fun x => (testPhase_norm n x).le)

theorem canceled (n : ℕ) (x : ℝ) :
    test n x * phase x ^ n = (Real.exp (-(n : ℝ) * x^6) : ℂ) := by
  change testPhase n x * phase x ^ n = _
  rw [testPhase, phase, ← Complex.exp_nat_mul, ← Complex.exp_add, Complex.ofReal_exp]
  congr 1
  unfold exponent
  push_cast
  ring

theorem numerator_estimate (m : ℕ) (hm : 0 < m) :
    Real.exp (-1) / (m : ℝ) ≤ ‖numerator (m^6) (test (m^6))‖ := by
  let d := (m : ℝ)⁻¹
  let r : ℝ → ℝ := fun x => Real.exp (-((m^6 : ℕ) : ℝ) * x^6)
  have hm1 : 1 ≤ (m : ℝ) := by exact_mod_cast hm
  have hm0 : (0 : ℝ) < m := by positivity
  have hd : 0 ≤ d := by dsimp [d]; positivity
  have hd1 : d ≤ 1 := inv_le_one_of_one_le₀ hm1
  have hr : Continuous r := by unfold r; fun_prop
  have hc : Continuous fun x : ℝ => (r x : ℂ) := by fun_prop
  have hint : numerator (m^6) (test (m^6)) =
      (∫ x in (-1 : ℝ)..1, (r x : ℂ)) := by
    apply intervalIntegral.integral_congr
    intro x _
    exact canceled (m^6) x
  have hreal : (numerator (m^6) (test (m^6))).re = ∫ x in (-1 : ℝ)..1, r x := by
    rw [hint]
    exact (Complex.reCLM.intervalIntegral_comp_comm (hc.intervalIntegrable (-1) 1)).symm
  have hsmall : Real.exp (-1) * d ≤ ∫ x in (0 : ℝ)..d, r x := by
    have h := intervalIntegral.integral_mono_on (μ := volume) hd
      (continuous_const.intervalIntegrable 0 d) (hr.intervalIntegrable 0 d)
      (f := fun _ => Real.exp (-1)) (fun x hx => by
        apply Real.exp_le_exp.mpr
        change -1 ≤ -((m^6 : ℕ) : ℝ) * x^6
        rw [Nat.cast_pow]
        have hxd : (m : ℝ) * x ≤ 1 := by
          simpa [d, ne_of_gt hm0] using (mul_le_mul_of_nonneg_left hx.2 hm0.le)
        have hp := pow_le_one₀ (mul_nonneg hm0.le hx.1) hxd (n := 6)
        rw [mul_pow] at hp
        linarith)
    simpa [intervalIntegral.integral_const, mul_comm] using h
  have hplus : (∫ x in (-1 : ℝ)..0, r x) + (∫ x in (0 : ℝ)..d, r x) +
      (∫ x in d..1, r x) = ∫ x in (-1 : ℝ)..1, r x := by
    rw [intervalIntegral.integral_add_adjacent_intervals
      (hr.intervalIntegrable (-1) 0) (hr.intervalIntegrable 0 d),
      intervalIntegral.integral_add_adjacent_intervals
      (hr.intervalIntegrable (-1) d) (hr.intervalIntegrable d 1)]
  have hleft := intervalIntegral.integral_nonneg (μ := volume) (by norm_num : (-1 : ℝ) ≤ 0)
    (f := r) (fun x _ => (Real.exp_pos _).le)
  have hright := intervalIntegral.integral_nonneg (μ := volume) hd1 (f := r)
    (fun x _ => (Real.exp_pos _).le)
  have hnorm := Complex.re_le_norm (numerator (m^6) (test (m^6)))
  rw [hreal, ← hplus] at hnorm
  rw [div_eq_mul_inv]
  change Real.exp (-1) * d ≤ _
  linarith

end Laplace50671

open scoped BoundedContinuousFunction
open Laplace50671

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_50671.main) := by
  intro h
  have hleft : (-1 : ℝ) < 0 := by norm_num
  have hright : (0 : ℝ) < 1 := by norm_num
  have hmax : ∀ x ∈ Icc (-1 : ℝ) 1, x ≠ 0 → ‖phase x‖ < ‖phase 0‖ := by
    intro x _ hx
    rw [phase_norm, phase_norm]
    apply Real.exp_lt_exp.mpr
    have hp : 0 < x^6 := by
      have hs := pow_pos (sq_pos_of_ne_zero hx) 3
      rwa [← pow_mul] at hs
    simpa using (neg_lt_zero.mpr hp)
  have hder : deriv phase 0 = 0 := by
    simpa using (phase_deriv 1 0).deriv
  have hw : weight 0 ≠ 0 := by simp [weight]
  have hnonzero : ∃ N : ℕ, ∀ n ≥ N, denominator n ≠ 0 := by
    have ht := h (-1) 1 0 weight weight phase hleft hright
      weight_continuous.continuousOn weight_continuous.continuousOn
      phase_smooth.contDiffOn hmax hder hw
    change Tendsto (fun n => denominator n / denominator n) atTop
      (𝓝 (weight 0 / weight 0)) at ht
    rw [div_self hw] at ht
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp ht (1 / 2) (by norm_num)
    refine ⟨N, fun n hn h0 => ?_⟩
    have hc := hN n hn
    rw [h0, zero_div, dist_comm, dist_zero_right] at hc
    norm_num at hc
  have hbounded (φ : ℝ →ᵇ ℂ) : ∃ C, ∀ n, ‖normalized n φ‖ ≤ C := by
    have ht : Tendsto (fun n => normalized n φ) atTop (𝓝 (φ 0 / weight 0)) := by
      simpa only [normalized_apply, numerator, denominator] using
        h (-1) 1 0 φ weight phase hleft hright φ.continuous.continuousOn
          weight_continuous.continuousOn phase_smooth.contDiffOn hmax hder hw
    obtain ⟨C, hC⟩ := isBounded_iff_forall_norm_le.mp
      (Metric.isBounded_range_of_tendsto _ ht)
    exact ⟨C, fun n => hC _ ⟨n, rfl⟩⟩
  -- Pointwise convergence would bound the norms of all the normalized operators.
  obtain ⟨C, hC⟩ := banach_steinhaus (g := normalized) hbounded
  have hC0 : 0 ≤ C := (norm_nonneg (normalized 0)).trans (hC 0)
  obtain ⟨N, hN⟩ := hnonzero
  obtain ⟨m, hm⟩ := exists_nat_gt (max ((N : ℝ) + 1) (12 * C / Real.exp (-1)))
  have hmN : (N : ℝ) + 1 < (m : ℝ) := (le_max_left _ _).trans_lt hm
  have hmpos : 0 < m := by
    have hm0 : (0 : ℝ) < m := by linarith [Nat.cast_nonneg (α := ℝ) N]
    exact_mod_cast hm0
  have hNm : N ≤ m := by exact_mod_cast (show (N : ℝ) ≤ m by linarith)
  have hmn : m ≤ m^6 := by
    simpa using (le_self_pow₀ (show 1 ≤ m by omega) (show 6 ≠ 0 by decide))
  have hD : 0 < ‖denominator (m^6)‖ := norm_pos_iff.mpr (hN _ (hNm.trans hmn))
  have htC : ‖normalized (m^6) (test (m^6))‖ ≤ C := calc
    _ ≤ ‖normalized (m^6)‖ * ‖test (m^6)‖ :=
      (normalized (m^6)).le_opNorm _
    _ ≤ ‖normalized (m^6)‖ :=
      mul_le_of_le_one_right (norm_nonneg _) (test_norm _)
    _ ≤ C := hC _
  rw [normalized_apply, norm_div, div_le_iff₀ hD] at htC
  have hle := (numerator_estimate m hmpos).trans (htC.trans
    (mul_le_mul_of_nonneg_left (denominator_estimate m hmpos) hC0))
  have hmreal : (0 : ℝ) < m := by exact_mod_cast hmpos
  rw [show C * (12 / (m : ℝ)^2) = (12 * C) / (m : ℝ)^2 by ring,
    div_le_div_iff₀ hmreal (sq_pos_of_pos hmreal), pow_two, ← mul_assoc] at hle
  have hsmall := (le_div_iff₀ (Real.exp_pos (-1))).mpr
    (show (m : ℝ) * Real.exp (-1) ≤ 12 * C by
      simpa [mul_comm (Real.exp (-1)) (m : ℝ)] using
        (le_of_mul_le_mul_right hle hmreal))
  exact (not_lt_of_ge hsmall) ((le_max_right _ _).trans_lt hm)
