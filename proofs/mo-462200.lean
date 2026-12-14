import OMAStatements.S_mo_462200
import Mathlib

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_462200.main) := by
  intro H
  have hcd : ContDiff ℝ ⊤ (fun y : ℝ => Real.exp (-y ^ 2)) :=
    Real.contDiff_exp.comp (contDiff_id.pow 2).neg
  have hdec : OMA.S_mo_462200.decay (fun y : ℝ => Real.exp (-y ^ 2)) := by
    refine ⟨Real.exp (1 / 4), 1, Real.exp_pos _, one_pos, fun x => ?_⟩
    rw [abs_of_pos (Real.exp_pos _), ← Real.exp_add]
    apply Real.exp_le_exp.mpr
    have : x ^ 2 = |x| ^ 2 := (sq_abs x).symm
    nlinarith [sq_nonneg (|x| - 1 / 2)]
  obtain ⟨F, C₁, C₂, ⟨A, a, hA, ha, hF⟩, hC1, hC2, hb⟩ :=
    H (fun y => Real.exp (-y ^ 2)) (Polynomial.C 2 * Polynomial.X) hcd hdec
  -- the overlap at q = 0, p = 1 is an explicit Gaussian integral
  have hov : ∀ h : ℝ, 0 < h →
      OMA.S_mo_462200.overlap (fun y => Real.exp (-y ^ 2)) (Polynomial.C 2 * Polynomial.X) 0 1 h
        = ((OMA.S_mo_462200.coeff h * Real.sqrt (Real.pi / (Real.pi / h + 1)) : ℝ) : ℂ) := by
    intro h hh
    unfold OMA.S_mo_462200.overlap
    have hpt : ∀ y : ℝ, star (OMA.S_mo_462200.packet 0 1 h y) *
        OMA.S_mo_462200.state (fun y => Real.exp (-y ^ 2)) (Polynomial.C 2 * Polynomial.X) h y
        = ((OMA.S_mo_462200.coeff h * Real.exp (-(Real.pi / h + 1) * y ^ 2) : ℝ) : ℂ) := by
      intro y
      unfold OMA.S_mo_462200.packet OMA.S_mo_462200.state
      simp only [star_mul', Complex.star_def, ← Complex.exp_conj, map_mul, map_div₀,
        Complex.conj_ofReal, Complex.conj_I, map_ofNat, Polynomial.eval_mul,
        Polynomial.eval_X, Polynomial.eval_ofNat]
      have e1 : Real.exp (-(Real.pi / h + 1) * y ^ 2)
          = Real.exp (-Real.pi * (y - 0) ^ 2 / h) * Real.exp (-y ^ 2) := by
        rw [← Real.exp_add]; congr 1; field_simp; ring
      rw [e1]
      push_cast
      have e2 : Complex.exp (2 * -Complex.I * (Real.pi : ℂ) * 1 * (y : ℂ) / (h : ℂ)) *
          Complex.exp (Complex.I * (Real.pi : ℂ) * (2 * (y : ℂ)) / (h : ℂ)) = 1 := by
        rw [← Complex.exp_add]; convert Complex.exp_zero using 2; ring
      calc _ = ((OMA.S_mo_462200.coeff h : ℂ) *
            Complex.exp (-(Real.pi : ℂ) * ((y : ℂ) - 0) ^ 2 / (h : ℂ)) *
            Complex.exp (-(y : ℂ) ^ 2)) *
          (Complex.exp (2 * -Complex.I * (Real.pi : ℂ) * 1 * (y : ℂ) / (h : ℂ)) *
          Complex.exp (Complex.I * (Real.pi : ℂ) * (2 * (y : ℂ)) / (h : ℂ))) := by ring
        _ = _ := by rw [e2, mul_one]; push_cast; ring
    simp_rw [hpt]
    rw [integral_complex_ofReal, MeasureTheory.integral_const_mul, integral_gaussian]
  -- lower bound for the overlap
  have hlow : ∀ h : ℝ, 0 < h → h ≤ 1 → h / 2 ≤
      ‖OMA.S_mo_462200.overlap (fun y => Real.exp (-y ^ 2)) (Polynomial.C 2 * Polynomial.X) 0 1 h‖ := by
    intro h hh h1
    rw [hov h hh, Complex.norm_real, Real.norm_eq_abs]
    have hc : 1 ≤ OMA.S_mo_462200.coeff h := by
      unfold OMA.S_mo_462200.coeff
      have : 1 ≤ 2 / h := by rw [le_div_iff₀ hh]; linarith
      have h2 : 1 ≤ Real.sqrt (2 / h) := by
        rw [show (1 : ℝ) = Real.sqrt 1 by simp]; exact Real.sqrt_le_sqrt this
      rw [show (1 : ℝ) = Real.sqrt 1 by simp]; exact Real.sqrt_le_sqrt h2
    have hs : h / 2 ≤ Real.sqrt (Real.pi / (Real.pi / h + 1)) := by
      have hpi := Real.pi_gt_three
      have hq : h / 2 ≤ Real.pi / (Real.pi / h + 1) := by
        rw [le_div_iff₀ (by positivity)]
        field_simp
        nlinarith
      calc h / 2 ≤ Real.sqrt (h / 2) := by
            rw [Real.le_sqrt (by positivity) (by positivity)]; nlinarith
        _ ≤ _ := by
            apply Real.sqrt_le_sqrt
            have : h / 2 ≤ Real.pi / (Real.pi / h + 1) := hq
            exact this
    rw [abs_of_nonneg (by positivity)]
    calc h / 2 ≤ 1 * Real.sqrt (Real.pi / (Real.pi / h + 1)) := by rw [one_mul]; exact hs
      _ ≤ _ := mul_le_mul_of_nonneg_right hc (Real.sqrt_nonneg _)
  -- dsq is at least 1
  have hd : 1 ≤ OMA.S_mo_462200.dsq (Polynomial.C 2 * Polynomial.X) 0 1 := by
    unfold OMA.S_mo_462200.dsq
    apply le_csInf (Set.range_nonempty _)
    rintro _ ⟨x, rfl⟩
    simp only [Polynomial.derivative_mul, Polynomial.derivative_C, Polynomial.derivative_X,
      zero_mul, zero_add, mul_one, Polynomial.eval_C, Polynomial.eval_ofNat, map_ofNat,
      Polynomial.derivative_ofNat]
    nlinarith [sq_nonneg x]
  have hF0 : F 0 ≤ A := by
    have := hF 0
    simp at this
    exact le_trans (le_abs_self _) this
  -- choose h small
  have ht := tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (C₁ + 1) C₂ hC2
  have hev := (ht.eventually (gt_mem_nhds (show (0 : ℝ) < 1 / (2 * A) by positivity))).and
    (Filter.eventually_ge_atTop (1 : ℝ))
  obtain ⟨u, hu1, hu2⟩ := hev.exists
  have hu0 : 0 < u := by linarith
  set h := u⁻¹ with hhdef
  have hh : 0 < h := inv_pos.mpr hu0
  have h1 : h ≤ 1 := inv_le_one_of_one_le₀ hu2
  have key := hb 0 1 h hh h1
  have lo := hlow h hh h1
  have hpow : h ^ C₁ = (u ^ C₁)⁻¹ := Real.inv_rpow hu0.le C₁
  have hupos : 0 < u ^ C₁ := Real.rpow_pos_of_pos hu0 _
  have hE : Real.exp (-C₂ * OMA.S_mo_462200.dsq (Polynomial.C 2 * Polynomial.X) 0 1 / h)
      ≤ Real.exp (-C₂ * u) := by
    apply Real.exp_le_exp.mpr
    rw [hhdef, div_inv_eq_mul]
    nlinarith [mul_nonneg (sub_nonneg.mpr hd) (mul_pos hC2 hu0).le]
  have hR : F 0 / h ^ C₁ * Real.exp (-C₂ * OMA.S_mo_462200.dsq (Polynomial.C 2 * Polynomial.X) 0 1 / h)
      ≤ A * u ^ C₁ * Real.exp (-C₂ * u) := by
    rw [hpow, div_inv_eq_mul]
    calc F 0 * u ^ C₁ * Real.exp (-C₂ * OMA.S_mo_462200.dsq (Polynomial.C 2 * Polynomial.X) 0 1 / h)
        ≤ A * u ^ C₁ * Real.exp (-C₂ * OMA.S_mo_462200.dsq (Polynomial.C 2 * Polynomial.X) 0 1 / h) := by
          apply mul_le_mul_of_nonneg_right _ (Real.exp_pos _).le
          exact mul_le_mul_of_nonneg_right hF0 hupos.le
      _ ≤ A * u ^ C₁ * Real.exp (-C₂ * u) :=
          mul_le_mul_of_nonneg_left hE (by positivity)
  have hsplit : u ^ (C₁ + 1) = u ^ C₁ * u := Real.rpow_add_one hu0.ne' C₁
  rw [hsplit] at hu1
  -- hu1 : u^C1 * u * exp(-C2 u) < 1/(2A)
  have : A * u ^ C₁ * Real.exp (-C₂ * u) < h / 2 := by
    rw [hhdef]
    have hx : u ^ C₁ * u * Real.exp (-C₂ * u) * (2 * A) < 1 := by
      rw [lt_div_iff₀ (by positivity)] at hu1; exact hu1
    rw [lt_div_iff₀ (by norm_num : (0 : ℝ) < 2)]
    have hy : A * u ^ C₁ * Real.exp (-C₂ * u) * 2 * u < 1 := by nlinarith
    calc A * u ^ C₁ * Real.exp (-C₂ * u) * 2
        = (A * u ^ C₁ * Real.exp (-C₂ * u) * 2 * u) * u⁻¹ := by field_simp
      _ < 1 * u⁻¹ := mul_lt_mul_of_pos_right hy (inv_pos.mpr hu0)
      _ = u⁻¹ := one_mul _
  linarith

