import OMAStatements.S_mo_221602

open OMA.S_mo_221602
open MeasureTheory Set
open scoped FourierTransform

theorem OMA.solution : type_of% @OMA.S_mo_221602.main := by
  intro f hc hf hF T hT
  let a : ℝ := T / (2 * Real.pi)
  have ha : 0 ≤ a := by dsimp [a]; positivity
  have hab : -a ≤ a := by linarith
  have hs : MeasurableSet (band T) := measurableSet_Ioc
  let μ : Measure ℝ := volume.restrict (band T)
  haveI : IsFiniteMeasure μ := ⟨by
    dsimp [μ, band]
    rw [Measure.restrict_apply MeasurableSet.univ, univ_inter, Real.volume_Ioc]
    exact ENNReal.ofReal_lt_top⟩
  let K (w x : ℝ) : ℂ := Complex.exp (↑(-2 * Real.pi * x * w) * Complex.I)
  have hK : ∀ w x, ‖K w x‖ = 1 := by
    intro w x
    simp [K, Complex.norm_exp, Complex.mul_re]
  have hprod : Integrable (Function.uncurry (fun w x => K w x * f x)) (μ.prod volume) := by
    have h1 : Integrable (fun _ : ℝ => (1 : ℝ)) μ := integrable_const _
    apply (h1.mul_prod hf.norm).mono
    · apply Continuous.aestronglyMeasurable
      dsimp [Function.uncurry, K]
      fun_prop
    · filter_upwards with p
      simp [Function.uncurry, norm_mul, hK, norm_norm]
  have hkint (x : ℝ) (hx : x ≠ 0) :
      (∫ w, K w x ∂μ) =
        (1 / (Real.pi : ℂ)) * ((Real.sin (T * x) / x : ℝ) : ℂ) := by
    let c : ℂ := ↑(-2 * Real.pi * x) * Complex.I
    have hpi : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
    have hx' : (x : ℂ) ≠ 0 := by exact_mod_cast hx
    have hc' : c ≠ 0 := by
      dsimp [c]
      push_cast
      exact mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) hpi) hx') Complex.I_ne_zero
    change (∫ w in Ioc (-a) a, K w x) = _
    rw [← intervalIntegral.integral_of_le hab]
    have he (w : ℝ) : K w x = Complex.exp (c * w) := by
      dsimp [K, c]
      push_cast
      ring_nf
    simp_rw [he]
    rw [integral_exp_mul_complex hc']
    have hca : c * (a : ℂ) = ↑(-(T * x)) * Complex.I := by
      dsimp [c, a]
      push_cast
      field_simp
      <;> ring
    have hcna : c * ((-a : ℝ) : ℂ) = ↑(T * x) * Complex.I := by
      rw [Complex.ofReal_neg, mul_neg, hca, Complex.ofReal_neg, neg_mul, neg_neg]
    rw [hca, hcna, Complex.exp_mul_I, Complex.exp_mul_I]
    simp only [Real.cos_neg, Real.sin_neg, Complex.ofReal_neg, Complex.ofReal_div]
    dsimp [c]
    push_cast
    field_simp
    <;> simp only [Complex.cos_neg, Complex.sin_neg]
    <;> ring
  have hband : (∫ w in band T, 𝓕 f w) =
      (1 / (Real.pi : ℂ)) * (∫ x : ℝ, f x * ((Real.sin (T * x) / x : ℝ) : ℂ)) := by
    calc
      _ = ∫ w, ∫ x, K w x * f x ∂volume ∂μ := by
        congr 1
        funext w
        simp [K, Real.fourier_real_eq_integral_exp_smul, smul_eq_mul]
      _ = ∫ x, ∫ w, K w x * f x ∂μ := integral_integral_swap hprod
      _ = ∫ x, (1 / (Real.pi : ℂ)) * (f x * ((Real.sin (T * x) / x : ℝ) : ℂ)) := by
        apply integral_congr_ae
        filter_upwards [volume.ae_ne (0 : ℝ)] with x hx
        rw [integral_mul_const, hkint x hx]
        ring
      _ = _ := integral_const_mul _ _
  have hinv : f 0 = ∫ w, 𝓕 f w := by
    rw [← hf.fourierInv_fourier_eq hF hc.continuousAt, Real.fourierInv_eq']
    simp
  rw [← hband, hinv, ← integral_add_compl hs hF, add_sub_cancel_left]
  exact norm_integral_le_integral_norm _
