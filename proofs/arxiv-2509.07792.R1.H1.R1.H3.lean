import OMAReductions.R_arxiv_2509_07792_R1_H1_R1
open Complex

theorem zeta_re_pos_two (t : ℝ) : 0 < (riemannZeta (2 + t * I)).re := by
  set s : ℂ := 2 + t * I with hsdef
  have hre : s.re = 2 := by simp [hsdef]
  have hs : 1 < s.re := by rw [hre]; norm_num
  rw [zeta_eq_tsum_one_div_nat_add_one_cpow hs]
  set f : ℕ → ℂ := fun n => 1 / ((n : ℂ) + 1) ^ s with hf
  have hnorm : ∀ n : ℕ, ‖f n‖ = 1 / ((n + 1 : ℕ) : ℝ) ^ 2 := by
    intro n
    have hc : ((n : ℂ) + 1) = ((n + 1 : ℕ) : ℂ) := by push_cast; ring
    simp only [hf]
    rw [norm_div, norm_one, hc, Complex.norm_natCast_cpow_of_pos (by omega), hre]
    norm_num
  have h1 : HasSum (fun n : ℕ => 1 / ((n + 1 : ℕ) : ℝ) ^ 2) (Real.pi ^ 2 / 6) := by
    have := (hasSum_nat_add_iff' 1).mpr hasSum_zeta_two
    simpa using this
  have h2 : HasSum (fun n : ℕ => 1 / ((n + 1 + 1 : ℕ) : ℝ) ^ 2) (Real.pi ^ 2 / 6 - 1) := by
    have := (hasSum_nat_add_iff' 1).mpr h1
    simpa using this
  have hsumm : Summable f := by
    apply Summable.of_norm
    simp only [hnorm]
    exact h1.summable
  rw [hsumm.tsum_eq_zero_add]
  have hf0 : f 0 = 1 := by simp [hf]
  rw [hf0]
  have hb : ‖∑' n : ℕ, f (n + 1)‖ ≤ Real.pi ^ 2 / 6 - 1 := by
    have hsn : Summable (fun n : ℕ => ‖f (n + 1)‖) := by
      simp only [hnorm]
      exact h2.summable
    calc ‖∑' n : ℕ, f (n + 1)‖ ≤ ∑' n : ℕ, ‖f (n + 1)‖ := norm_tsum_le_tsum_norm hsn
      _ = Real.pi ^ 2 / 6 - 1 := by
        simp only [hnorm]
        exact h2.tsum_eq
  have hre2 := Complex.abs_re_le_norm (∑' n : ℕ, f (n + 1))
  have hre3 := neg_abs_le (∑' n : ℕ, f (n + 1)).re
  have hpi := Real.pi_lt_d2
  have hpi0 := Real.pi_pos
  rw [Complex.add_re, Complex.one_re]
  nlinarith

theorem ne_one_two (t : ℝ) : (2 + t * I : ℂ) ≠ 1 := by
  intro h
  have := congrArg Complex.re h
  simp at this

theorem hasDerivAt_arg_zeta (t : ℝ) :
    HasDerivAt (fun x : ℝ => (Complex.log (riemannZeta (2 + x * I))).im)
      (logDeriv riemannZeta (2 + t * I)).re t := by
  have hl : HasDerivAt (fun x : ℝ => (2 : ℂ) + x * I) I t := by
    have := ((hasDerivAt_id t).ofReal_comp).mul_const I
    simpa using this.const_add 2
  have hz : HasDerivAt riemannZeta (deriv riemannZeta (2 + t * I)) (2 + t * I) :=
    (differentiableAt_riemannZeta (ne_one_two t)).hasDerivAt
  have hc : HasDerivAt (fun x : ℝ => riemannZeta (2 + x * I))
      (deriv riemannZeta (2 + t * I) * I) t := hz.comp t hl
  have hslit : riemannZeta (2 + t * I) ∈ slitPlane :=
    Complex.mem_slitPlane_iff.mpr (Or.inl (zeta_re_pos_two t))
  have hlog := hc.clog_real hslit
  have him := (Complex.imCLM.hasFDerivAt).comp_hasDerivAt t hlog
  have heq : (Complex.imCLM (deriv riemannZeta (2 + t * I) * I / riemannZeta (2 + t * I)))
      = (logDeriv riemannZeta (2 + t * I)).re := by
    rw [Complex.imCLM_apply, logDeriv_apply, mul_div_right_comm, Complex.mul_I_im]
  rw [heq] at him
  exact him

theorem continuous_logDeriv_zeta :
    Continuous (fun t : ℝ => (logDeriv riemannZeta (2 + t * I)).re) := by
  have hdo : DifferentiableOn ℂ riemannZeta {1}ᶜ := fun s hs =>
    (differentiableAt_riemannZeta hs).differentiableWithinAt
  have han := hdo.analyticOnNhd isOpen_compl_singleton
  have hl : Continuous (fun x : ℝ => (2 : ℂ) + x * I) := by fun_prop
  apply Complex.continuous_re.comp
  rw [continuous_iff_continuousAt]
  intro t
  have hm : (2 + t * I : ℂ) ∈ ({1}ᶜ : Set ℂ) := ne_one_two t
  have hd : ContinuousAt (deriv riemannZeta) (2 + t * I) :=
    (han.deriv _ hm).continuousAt
  have hz : ContinuousAt riemannZeta (2 + t * I) :=
    (differentiableAt_riemannZeta (ne_one_two t)).continuousAt
  have hne : riemannZeta (2 + t * I) ≠ 0 := by
    intro h0
    have := zeta_re_pos_two t
    rw [h0] at this
    simp at this
  have hq : ContinuousAt (fun s => deriv riemannZeta s / riemannZeta s) (2 + t * I) :=
    hd.div hz hne
  have := hq.comp (f := fun x : ℝ => (2 : ℂ) + x * I) hl.continuousAt
  simpa [Function.comp_def, logDeriv_apply] using this

theorem OMA.solution : OMA.R_arxiv_2509_07792_R1_H1_R1.H3 := by
  intro T
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hasDerivAt_arg_zeta x)
    (continuous_logDeriv_zeta.intervalIntegrable _ _)]
  have h0 : (Complex.log (riemannZeta (2 + ((0 : ℝ) : ℂ) * I))).im = 0 := by
    have : riemannZeta (2 + ((0 : ℝ) : ℂ) * I) = ((Real.pi ^ 2 / 6 : ℝ) : ℂ) := by
      simp only [Complex.ofReal_zero, zero_mul, add_zero, riemannZeta_two]
      push_cast
      ring
    rw [this, Complex.log_im, Complex.arg_ofReal_of_nonneg (by positivity)]
  rw [h0, sub_zero, Complex.log_im]
  exact Complex.abs_arg_le_pi_div_two_iff.mpr (zeta_re_pos_two T).le
