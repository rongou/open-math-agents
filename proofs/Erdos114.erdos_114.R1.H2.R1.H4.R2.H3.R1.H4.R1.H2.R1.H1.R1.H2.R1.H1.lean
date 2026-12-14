import OMAReductions.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H3_R1_H4_R1_H2_R1_H1_R1_H2_R1
import Mathlib
namespace Erdos114H2Proof

open MeasureTheory Filter Set Complex
open scoped Topology ENNReal

section AffineInvariance

private lemma det_complex_smul (c : ℂ) :
    ((c • ContinuousLinearMap.id ℂ ℂ).restrictScalars ℝ : ℂ →L[ℝ] ℂ).det = ‖c‖ ^ 2 := by
  change LinearMap.det (((c • ContinuousLinearMap.id ℂ ℂ).restrictScalars ℝ : ℂ →L[ℝ] ℂ) :
    ℂ →ₗ[ℝ] ℂ) = ‖c‖ ^ 2
  rw [← LinearMap.det_toMatrix Complex.basisOneI, Matrix.det_fin_two]
  have h0 : (((c • ContinuousLinearMap.id ℂ ℂ).restrictScalars ℝ : ℂ →L[ℝ] ℂ) : ℂ →ₗ[ℝ] ℂ)
      (Complex.basisOneI 0) = c := by
    simp [Complex.coe_basisOneI]
  have h1 : (((c • ContinuousLinearMap.id ℂ ℂ).restrictScalars ℝ : ℂ →L[ℝ] ℂ) : ℂ →ₗ[ℝ] ℂ)
      (Complex.basisOneI 1) = c * Complex.I := by
    simp [Complex.coe_basisOneI]
  simp only [LinearMap.toMatrix_apply, h0, h1, Complex.coe_basisOneI_repr,
    Matrix.cons_val_zero, Matrix.cons_val_one,
    Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im]
  rw [Complex.sq_norm, Complex.normSq_apply]
  ring

private noncomputable def f2 (t : ℝ) (a b z : ℂ) : ℝ :=
  ‖1 / (z - a)‖ + t * ‖1 / (z - b)‖ - ‖1 / (z - a) + (t : ℂ) * (1 / (z - b))‖

private lemma f2_nonneg {t : ℝ} (ht : 0 ≤ t) (a b z : ℂ) : 0 ≤ f2 t a b z := by
  unfold f2
  have htri := norm_add_le (1 / (z - a)) ((t : ℂ) * (1 / (z - b)))
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg ht] at htri
  linarith

private lemma measurable_f2 (t : ℝ) (a b : ℂ) : Measurable (fun z : ℂ => f2 t a b z) := by
  unfold f2
  fun_prop

private noncomputable def E2 (t : ℝ) (a b : ℂ) : ℝ≥0∞ :=
  (ENNReal.ofReal Real.pi)⁻¹ * ∫⁻ z : ℂ, ENNReal.ofReal (f2 t a b z)

private lemma E2_self {t : ℝ} (ht : 0 ≤ t) (a : ℂ) : E2 t a a = 0 := by
  unfold E2
  have hf : ∀ z : ℂ, f2 t a a z = 0 := by
    intro z
    unfold f2
    have h1 : (1 : ℂ) / (z - a) + (t : ℂ) * (1 / (z - a)) = ((1 + t : ℝ) : ℂ) * (1 / (z - a)) := by
      push_cast; ring
    rw [h1, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by linarith)]
    ring
  simp [hf]

private lemma hasFDerivAt_of_hasDerivAt_complex {f : ℂ → ℂ} {c z : ℂ}
    (hf : HasDerivAt f c z) :
    HasFDerivAt f ((c • ContinuousLinearMap.id ℂ ℂ).restrictScalars ℝ) z := by
  have h1 : HasFDerivAt f (ContinuousLinearMap.smulRight (1 : ℂ →L[ℂ] ℂ) c) z := hf.hasFDerivAt
  have heq : (ContinuousLinearMap.smulRight (1 : ℂ →L[ℂ] ℂ) c) =
      c • ContinuousLinearMap.id ℂ ℂ := by
    ext
    simp [mul_comm]
  rw [heq] at h1
  exact h1.restrictScalars ℝ

private lemma E2_scale {t : ℝ} (ht : 0 ≤ t) (a b : ℂ) :
    E2 t a b = ENNReal.ofReal ‖b - a‖ * E2 t 0 1 := by
  by_cases hab : b = a
  · subst hab
    simp [E2_self ht]
  · set c : ℂ := b - a
    have hc : c ≠ 0 := sub_ne_zero.mpr hab
    have hc_norm : 0 < ‖c‖ := norm_pos_iff.mpr hc
    let T : ℂ → ℂ := fun w => a + c * w
    have hT_img : T '' Set.univ = Set.univ := by
      ext z
      simp only [Set.mem_image, Set.mem_univ, true_and, iff_true]
      refine ⟨c⁻¹ * (z - a), ?_⟩
      dsimp [T]
      rw [← mul_assoc, mul_inv_cancel₀ hc, one_mul, add_sub_cancel]
    have hT_inj : Set.InjOn T Set.univ := by
      intro x _ y _ hxy
      dsimp [T] at hxy
      exact mul_left_cancel₀ hc (add_left_cancel hxy)
    have hT_deriv : ∀ w ∈ (Set.univ : Set ℂ),
        HasFDerivWithinAt T ((c • ContinuousLinearMap.id ℂ ℂ).restrictScalars ℝ) Set.univ w := by
      intro w _
      have hd : HasDerivAt T c w := by
        simpa [T, mul_one] using ((hasDerivAt_id w).const_mul c).const_add a
      exact (hasFDerivAt_of_hasDerivAt_complex hd).hasFDerivWithinAt
    have hcov := MeasureTheory.lintegral_image_eq_lintegral_abs_det_fderiv_mul
      (μ := (volume : Measure ℂ)) MeasurableSet.univ hT_deriv hT_inj
      (fun z => ENNReal.ofReal (f2 t a b z))
    rw [hT_img, Measure.restrict_univ] at hcov
    have hpt : ∀ w : ℂ,
        ENNReal.ofReal |((c • ContinuousLinearMap.id ℂ ℂ).restrictScalars ℝ : ℂ →L[ℝ] ℂ).det| *
          ENNReal.ofReal (f2 t a b (T w)) =
        ENNReal.ofReal ‖c‖ * ENNReal.ofReal (f2 t 0 1 w) := by
      intro w
      rw [det_complex_smul, abs_of_nonneg (sq_nonneg ‖c‖),
        ← ENNReal.ofReal_mul (sq_nonneg ‖c‖), ← ENNReal.ofReal_mul hc_norm.le]
      congr 1
      have h1 : T w - a = c * w := by dsimp [T]; ring
      have h2 : T w - b = c * (w - 1) := by dsimp [T, c]; ring
      have hdiv1 : (1 : ℂ) / (T w - a) = c⁻¹ * (1 / (w - 0)) := by
        rw [h1, sub_zero, one_div, mul_inv, one_div, mul_comm]
      have hdiv2 : (1 : ℂ) / (T w - b) = c⁻¹ * (1 / (w - 1)) := by
        rw [h2, one_div, mul_inv, one_div, mul_comm]
      unfold f2
      rw [hdiv1, hdiv2]
      have hcomb : c⁻¹ * (1 / (w - 0)) + (t : ℂ) * (c⁻¹ * (1 / (w - 1))) =
          c⁻¹ * (1 / (w - 0) + (t : ℂ) * (1 / (w - 1))) := by ring
      rw [hcomb, norm_mul, norm_mul, norm_mul, norm_inv]
      have hnorm0 : ‖c‖ ≠ 0 := hc_norm.ne'
      field_simp
    unfold E2
    rw [hcov]
    simp_rw [hpt]
    rw [MeasureTheory.lintegral_const_mul _ ((measurable_f2 t 0 1).ennreal_ofReal)]
    ring

end AffineInvariance

section EllipticPullback

private noncomputable def Phi (w : ℂ) : ℂ := (1 + Complex.cosh w) / 2

private def strip : Set ℂ := {w : ℂ | 0 < w.re ∧ 0 < w.im ∧ w.im < 2 * Real.pi}

private lemma measurableSet_strip : MeasurableSet strip := by
  have h1 : MeasurableSet {w : ℂ | (0 : ℝ) < w.re} :=
    isOpen_lt continuous_const Complex.continuous_re |>.measurableSet
  have h2 : MeasurableSet {w : ℂ | (0 : ℝ) < w.im} :=
    isOpen_lt continuous_const Complex.continuous_im |>.measurableSet
  have h3 : MeasurableSet {w : ℂ | w.im < 2 * Real.pi} :=
    isOpen_lt Complex.continuous_im continuous_const |>.measurableSet
  exact h1.inter (h2.inter h3)

private lemma injOn_Phi_strip : Set.InjOn Phi strip := by
  intro w₁ hw₁ w₂ hw₂ heq
  have hcosh : Complex.cosh w₁ = Complex.cosh w₂ := by
    unfold Phi at heq
    have h2 : (2 : ℂ) ≠ 0 := by norm_num
    have := congrArg (fun z : ℂ => 2 * z - 1) heq
    simpa [mul_div_cancel₀ _ h2] using this
  have hexp_eq : Complex.exp w₁ + Complex.exp (-w₁) = Complex.exp w₂ + Complex.exp (-w₂) := by
    unfold Complex.cosh at hcosh
    have h2 : (2 : ℂ) ≠ 0 := by norm_num
    have := congrArg (fun z : ℂ => 2 * z) hcosh
    simpa [mul_div_cancel₀ _ h2] using this
  have hfac : (Complex.exp w₁ - Complex.exp w₂) *
      (1 - Complex.exp (-(w₁ + w₂))) = 0 := by
    have ha : Complex.exp (-(w₁ + w₂)) = Complex.exp (-w₁) * Complex.exp (-w₂) := by
      rw [neg_add, Complex.exp_add]
    rw [ha]
    have h1 : Complex.exp w₁ * Complex.exp (-w₁) = 1 := by
      rw [← Complex.exp_add, add_neg_cancel, Complex.exp_zero]
    have h2 : Complex.exp w₂ * Complex.exp (-w₂) = 1 := by
      rw [← Complex.exp_add, add_neg_cancel, Complex.exp_zero]
    linear_combination hexp_eq - Complex.exp (-w₂) * h1 + Complex.exp (-w₁) * h2
  have hne : 1 - Complex.exp (-(w₁ + w₂)) ≠ 0 := by
    intro h0
    have he1 : Complex.exp (-(w₁ + w₂)) = 1 := (sub_eq_zero.mp h0).symm
    have hnorm := congrArg norm he1
    rw [Complex.norm_exp, norm_one] at hnorm
    have hneg : (-(w₁ + w₂)).re < 0 := by
      simp only [Complex.neg_re, Complex.add_re]
      linarith [hw₁.1, hw₂.1]
    have hlt : Real.exp (-(w₁ + w₂)).re < 1 := Real.exp_lt_one_iff.mpr hneg
    linarith
  have he : Complex.exp w₁ = Complex.exp w₂ :=
    sub_eq_zero.mp ((mul_eq_zero.mp hfac).resolve_right hne)
  obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.mp he
  have him : w₁.im = w₂.im + (n : ℝ) * (2 * Real.pi) := by
    have := congrArg Complex.im hn
    simpa [Complex.add_im, Complex.mul_im, Complex.I_im, Complex.I_re] using this
  have hpi : 0 < 2 * Real.pi := by positivity
  have hn_lt : (n : ℝ) < 1 := by nlinarith [hw₁.2.1, hw₁.2.2, hw₂.2.1, hw₂.2.2]
  have hn_gt : (-1 : ℝ) < (n : ℝ) := by nlinarith [hw₁.2.1, hw₁.2.2, hw₂.2.1, hw₂.2.2]
  have hn0 : n = 0 := by
    have h1 : n < 1 := by exact_mod_cast hn_lt
    have h2 : -1 < n := by exact_mod_cast hn_gt
    omega
  simpa [hn0] using hn

private lemma cosh_re_im (u v : ℝ) :
    (Complex.cosh ((u : ℂ) + (v : ℂ) * Complex.I)).re = Real.cosh u * Real.cos v ∧
    (Complex.cosh ((u : ℂ) + (v : ℂ) * Complex.I)).im = Real.sinh u * Real.sin v := by
  rw [Complex.cosh_add, Complex.cosh_mul_I, Complex.sinh_mul_I]
  constructor <;>
    simp [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
      Complex.cosh_ofReal_re, Complex.cosh_ofReal_im, Complex.sinh_ofReal_re,
      Complex.sinh_ofReal_im, Complex.cos_ofReal_re, Complex.cos_ofReal_im,
      Complex.sin_ofReal_re, Complex.sin_ofReal_im]

private lemma sinh_re_im (u v : ℝ) :
    (Complex.sinh ((u : ℂ) + (v : ℂ) * Complex.I)).re = Real.sinh u * Real.cos v ∧
    (Complex.sinh ((u : ℂ) + (v : ℂ) * Complex.I)).im = Real.cosh u * Real.sin v := by
  rw [Complex.sinh_add, Complex.cosh_mul_I, Complex.sinh_mul_I]
  constructor <;>
    simp [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
      Complex.cosh_ofReal_re, Complex.cosh_ofReal_im, Complex.sinh_ofReal_re,
      Complex.sinh_ofReal_im, Complex.cos_ofReal_re, Complex.cos_ofReal_im,
      Complex.sin_ofReal_re, Complex.sin_ofReal_im]

private lemma elliptic_identities {u v : ℝ} (hu : 0 < u) :
    let w : ℂ := (u : ℂ) + (v : ℂ) * Complex.I
    ‖Phi w‖ = (Real.cosh u + Real.cos v) / 2 ∧
    ‖Phi w - 1‖ = (Real.cosh u - Real.cos v) / 2 ∧
    ‖Complex.sinh w / 2‖ ^ 2 = ‖Phi w‖ * ‖Phi w - 1‖ ∧
    Phi w ≠ 0 ∧ Phi w - 1 ≠ 0 := by
  intro w
  obtain ⟨hcre, hcim⟩ := cosh_re_im u v
  obtain ⟨hsre, hsim⟩ := sinh_re_im u v
  have hcs : Real.cosh u ^ 2 - Real.sinh u ^ 2 = 1 := Real.cosh_sq_sub_sinh_sq u
  have hsc : Real.sin v ^ 2 + Real.cos v ^ 2 = 1 := Real.sin_sq_add_cos_sq v
  have hcosh_gt : 1 < Real.cosh u := by
    have h1 := Real.one_le_cosh u
    have hsh : 0 < Real.sinh u := Real.sinh_pos_iff.mpr hu
    nlinarith [hcs, hsh]
  have hcos_bounds : -1 ≤ Real.cos v ∧ Real.cos v ≤ 1 := abs_le.mp (Real.abs_cos_le_one v)
  have hpos1 : 0 < (Real.cosh u + Real.cos v) / 2 := by linarith
  have hpos2 : 0 < (Real.cosh u - Real.cos v) / 2 := by linarith
  have hPre : (Phi w).re = (1 + Real.cosh u * Real.cos v) / 2 := by
    dsimp only [w, Phi]
    simp only [Complex.div_ofNat_re, Complex.add_re, Complex.one_re, hcre]
  have hPim : (Phi w).im = (Real.sinh u * Real.sin v) / 2 := by
    dsimp only [w, Phi]
    simp only [Complex.div_ofNat_im, Complex.add_im, Complex.one_im, zero_add, hcim]
  have hn1_sq : ‖Phi w‖ ^ 2 = ((Real.cosh u + Real.cos v) / 2) ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply, hPre, hPim]
    linear_combination (-Real.sin v ^ 2 / 4) * hcs + ((Real.cosh u ^ 2 - 1) / 4) * hsc
  have hn2_sq : ‖Phi w - 1‖ ^ 2 = ((Real.cosh u - Real.cos v) / 2) ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    simp only [Complex.sub_re, Complex.sub_im, Complex.one_re, Complex.one_im, hPre, hPim]
    linear_combination (-Real.sin v ^ 2 / 4) * hcs + ((Real.cosh u ^ 2 - 1) / 4) * hsc
  have hn1 : ‖Phi w‖ = (Real.cosh u + Real.cos v) / 2 := by
    nlinarith [norm_nonneg (Phi w), hpos1, hn1_sq]
  have hn2 : ‖Phi w - 1‖ = (Real.cosh u - Real.cos v) / 2 := by
    nlinarith [norm_nonneg (Phi w - 1), hpos2, hn2_sq]
  have hdet : ‖Complex.sinh w / 2‖ ^ 2 = ‖Phi w‖ * ‖Phi w - 1‖ := by
    rw [hn1, hn2, Complex.sq_norm, Complex.normSq_apply]
    dsimp only [w]
    simp only [Complex.div_ofNat_re, Complex.div_ofNat_im, hsre, hsim]
    linear_combination (-Real.cos v ^ 2 / 4) * hcs + (Real.cosh u ^ 2 / 4) * hsc
  have hne1 : Phi w ≠ 0 := norm_pos_iff.mp (by rw [hn1]; exact hpos1)
  have hne2 : Phi w - 1 ≠ 0 := norm_pos_iff.mp (by rw [hn2]; exact hpos2)
  exact ⟨hn1, hn2, hdet, hne1, hne2⟩

private lemma elliptic_sq_diff (t u v : ℝ) :
    let w : ℂ := (u : ℂ) + (v : ℂ) * Complex.I
    (((1 + t) * Real.cosh u + (t - 1) * Real.cos v) / 2) ^ 2 -
      ‖(Phi w - 1) + (t : ℂ) * Phi w‖ ^ 2 = t * Real.sin v ^ 2 := by
  intro w
  obtain ⟨hcre, hcim⟩ := cosh_re_im u v
  have hcs : Real.cosh u ^ 2 - Real.sinh u ^ 2 = 1 := Real.cosh_sq_sub_sinh_sq u
  have hsc : Real.sin v ^ 2 + Real.cos v ^ 2 = 1 := Real.sin_sq_add_cos_sq v
  have hre : ((Phi w - 1) + (t : ℂ) * Phi w).re =
      ((1 + t) * Real.cosh u * Real.cos v + (t - 1)) / 2 := by
    dsimp only [w, Phi]
    simp only [Complex.add_re, Complex.sub_re, Complex.one_re, Complex.mul_re,
      Complex.ofReal_re, Complex.ofReal_im, Complex.div_ofNat_re, Complex.div_ofNat_im, hcre]
    ring
  have him : ((Phi w - 1) + (t : ℂ) * Phi w).im = ((1 + t) * Real.sinh u * Real.sin v) / 2 := by
    dsimp only [w, Phi]
    simp only [Complex.add_im, Complex.sub_im, Complex.one_im, Complex.mul_im,
      Complex.ofReal_re, Complex.ofReal_im, Complex.div_ofNat_re, Complex.div_ofNat_im, hcim]
    ring
  rw [Complex.sq_norm, Complex.normSq_apply, hre, him]
  have haux : ((1 + t) * Real.cosh u * Real.cos v + (t - 1)) ^ 2 +
      ((1 + t) * Real.sinh u * Real.sin v) ^ 2 =
      ((1 + t) * Real.cosh u + (t - 1) * Real.cos v) ^ 2 - 4 * t * Real.sin v ^ 2 := by
    linear_combination -((1 + t) ^ 2 * Real.sin v ^ 2) * hcs +
      ((1 + t) ^ 2 * Real.cosh u ^ 2 - (t - 1) ^ 2) * hsc
  linarith

private noncomputable def gEll (t u v : ℝ) : ℝ :=
  ((1 + t) * Real.cosh u + (t - 1) * Real.cos v) / 2 -
    ‖(Phi ((u : ℂ) + (v : ℂ) * Complex.I) - 1) + (t : ℂ) * Phi ((u : ℂ) + (v : ℂ) * Complex.I)‖

private lemma E2_ge_elliptic {t : ℝ} (_ht : 0 ≤ t) :
    (ENNReal.ofReal Real.pi)⁻¹ *
      ∫⁻ u in Set.Ioi (0 : ℝ), ∫⁻ v in Set.Ioo (0 : ℝ) (2 * Real.pi),
        ENNReal.ofReal (gEll t u v) ≤ E2 t 0 1 := by
  have hderiv : ∀ w ∈ strip,
      HasFDerivWithinAt Phi
        (((Complex.sinh w / 2) • ContinuousLinearMap.id ℂ ℂ).restrictScalars ℝ) strip w := by
    intro w _
    have hd : HasDerivAt Phi (Complex.sinh w / 2) w := by
      unfold Phi
      simpa using ((Complex.hasDerivAt_cosh w).const_add (1 : ℂ)).div_const (2 : ℂ)
    exact (hasFDerivAt_of_hasDerivAt_complex hd).hasFDerivWithinAt
  have hcov := MeasureTheory.lintegral_image_eq_lintegral_abs_det_fderiv_mul
    (μ := (volume : Measure ℂ)) measurableSet_strip hderiv injOn_Phi_strip
    (fun z => ENNReal.ofReal (f2 t 0 1 z))
  have hle : ∫⁻ w in strip,
      ENNReal.ofReal |(((Complex.sinh w / 2) • ContinuousLinearMap.id ℂ ℂ).restrictScalars ℝ :
        ℂ →L[ℝ] ℂ).det| * ENNReal.ofReal (f2 t 0 1 (Phi w)) ≤
      ∫⁻ z : ℂ, ENNReal.ofReal (f2 t 0 1 z) := by
    rw [← hcov]
    exact MeasureTheory.setLIntegral_le_lintegral _ _
  have hval : ∀ w ∈ strip,
      ENNReal.ofReal |(((Complex.sinh w / 2) • ContinuousLinearMap.id ℂ ℂ).restrictScalars ℝ :
        ℂ →L[ℝ] ℂ).det| * ENNReal.ofReal (f2 t 0 1 (Phi w)) =
      ENNReal.ofReal (gEll t w.re w.im) := by
    intro w hw
    have hw_eq : (w.re : ℂ) + (w.im : ℂ) * Complex.I = w := Complex.re_add_im w
    obtain ⟨hn1, hn2, hdet, hne1, hne2⟩ := elliptic_identities (u := w.re) (v := w.im) hw.1
    rw [hw_eq] at hn1 hn2 hdet hne1 hne2
    rw [det_complex_smul, abs_of_nonneg (sq_nonneg _), ← ENNReal.ofReal_mul (sq_nonneg _)]
    congr 1
    rw [hdet]
    unfold f2 gEll
    rw [hw_eq, sub_zero]
    have hcomb : (1 : ℂ) / Phi w + (t : ℂ) * (1 / (Phi w - 1)) =
        ((Phi w - 1) + (t : ℂ) * Phi w) / (Phi w * (Phi w - 1)) := by
      field_simp [hne1, hne2]
    rw [hcomb]
    simp only [norm_div, norm_mul, norm_one]
    have hn1_pos : ‖Phi w‖ ≠ 0 := norm_ne_zero_iff.mpr hne1
    have hn2_pos : ‖Phi w - 1‖ ≠ 0 := norm_ne_zero_iff.mpr hne2
    have hring : ‖Phi w‖ * ‖Phi w - 1‖ *
        (1 / ‖Phi w‖ + t * (1 / ‖Phi w - 1‖) -
          ‖Phi w - 1 + (t : ℂ) * Phi w‖ / (‖Phi w‖ * ‖Phi w - 1‖)) =
        ‖Phi w - 1‖ + t * ‖Phi w‖ - ‖Phi w - 1 + (t : ℂ) * Phi w‖ := by
      field_simp [hn1_pos, hn2_pos]
    rw [hring, hn1, hn2]
    ring
  have hstrip_eq : ∫⁻ w in strip, ENNReal.ofReal (gEll t w.re w.im) =
      ∫⁻ u in Set.Ioi (0 : ℝ), ∫⁻ v in Set.Ioo (0 : ℝ) (2 * Real.pi),
        ENNReal.ofReal (gEll t u v) := by
    have mp := Complex.volume_preserving_equiv_real_prod
    have hmeq : ∀ w : ℂ, Complex.measurableEquivRealProd w = (w.re, w.im) := fun _ => rfl
    have hpre : Complex.measurableEquivRealProd ⁻¹'
        (Set.Ioi (0 : ℝ) ×ˢ Set.Ioo (0 : ℝ) (2 * Real.pi)) = strip := by
      ext w
      simp only [Set.mem_preimage, Set.mem_prod, Set.mem_Ioi, Set.mem_Ioo, hmeq]
      rfl
    have h1 : ∫⁻ p in Set.Ioi (0 : ℝ) ×ˢ Set.Ioo (0 : ℝ) (2 * Real.pi),
        ENNReal.ofReal (gEll t p.1 p.2) =
        ∫⁻ w in strip, ENNReal.ofReal (gEll t w.re w.im) := by
      rw [← hpre]
      exact (mp.setLIntegral_comp_preimage_emb Complex.measurableEquivRealProd.measurableEmbedding
        (fun p : ℝ × ℝ => ENNReal.ofReal (gEll t p.1 p.2))
        (Set.Ioi (0 : ℝ) ×ˢ Set.Ioo (0 : ℝ) (2 * Real.pi))).symm
    rw [← h1]
    have hmeas : Measurable (fun p : ℝ × ℝ => ENNReal.ofReal (gEll t p.1 p.2)) := by
      unfold gEll Phi
      fun_prop
    exact MeasureTheory.setLIntegral_prod (fun p : ℝ × ℝ => ENNReal.ofReal (gEll t p.1 p.2))
      hmeas.aemeasurable
  unfold E2
  gcongr
  calc ∫⁻ u in Set.Ioi (0 : ℝ), ∫⁻ v in Set.Ioo (0 : ℝ) (2 * Real.pi),
          ENNReal.ofReal (gEll t u v)
      = ∫⁻ w in strip, ENNReal.ofReal (gEll t w.re w.im) := hstrip_eq.symm
    _ = ∫⁻ w in strip,
          ENNReal.ofReal |(((Complex.sinh w / 2) • ContinuousLinearMap.id ℂ ℂ).restrictScalars ℝ :
            ℂ →L[ℝ] ℂ).det| * ENNReal.ofReal (f2 t 0 1 (Phi w)) :=
        MeasureTheory.setLIntegral_congr_fun measurableSet_strip (fun w hw => (hval w hw).symm)
    _ ≤ ∫⁻ z : ℂ, ENNReal.ofReal (f2 t 0 1 z) := hle

end EllipticPullback

section PartTwoLowerBound

private def cQ : ℕ → ℚ
  | 0 => 1 / 2
  | k + 1 => cQ k * (2 * k + 1) / (2 * k + 4)

private def wQ : ℕ → ℚ
  | 0 => 1 / 2
  | k + 1 => wQ k * (2 * k + 3) / (2 * k + 4)

private def vQ : ℕ → ℚ
  | 0 => 1
  | k + 1 => vQ k * (2 * k + 1) / (2 * k + 2)

private lemma cQ_nonneg (k : ℕ) : 0 ≤ cQ k := by
  induction k with
  | zero => norm_num [cQ]
  | succ k ih =>
    unfold cQ
    exact div_nonneg (mul_nonneg ih (by positivity)) (by positivity)

private lemma wQ_nonneg (k : ℕ) : 0 ≤ wQ k := by
  induction k with
  | zero => norm_num [wQ]
  | succ k ih =>
    unfold wQ
    exact div_nonneg (mul_nonneg ih (by positivity)) (by positivity)

private lemma vQ_nonneg (k : ℕ) : 0 ≤ vQ k := by
  induction k with
  | zero => norm_num [vQ]
  | succ k ih =>
    unfold vQ
    exact div_nonneg (mul_nonneg ih (by positivity)) (by positivity)

private lemma cQ_eq_catalan (k : ℕ) : cQ k = (catalan k : ℚ) / (2 * 4 ^ k) := by
  induction k with
  | zero => simp [cQ]
  | succ k ih =>
    rw [cQ, ih]
    have hcb : ((k + 1 : ℕ) : ℚ) * ((k + 1).centralBinom : ℚ) =
        2 * (2 * (k : ℚ) + 1) * (k.centralBinom : ℚ) := by
      exact_mod_cast Nat.succ_mul_centralBinom_succ k
    have hc1 : ((k + 1 : ℕ) : ℚ) * (catalan k : ℚ) = (k.centralBinom : ℚ) := by
      exact_mod_cast succ_mul_catalan_eq_centralBinom k
    have hc2 : ((k + 2 : ℕ) : ℚ) * (catalan (k + 1) : ℚ) = ((k + 1).centralBinom : ℚ) := by
      exact_mod_cast succ_mul_catalan_eq_centralBinom (k + 1)
    have hrec : ((k : ℚ) + 2) * (catalan (k + 1) : ℚ) = (4 * (k : ℚ) + 2) * (catalan k : ℚ) := by
      have hk1 : ((k : ℚ) + 1) ≠ 0 := by positivity
      apply mul_left_cancel₀ hk1
      push_cast at hcb hc1 hc2
      linear_combination (k + 1 : ℚ) * hc2 + hcb - 2 * (2 * k + 1) * hc1
    have hd1 : (2 * (k : ℚ) + 4) ≠ 0 := by positivity
    have hd2 : (4 : ℚ) ^ k ≠ 0 := by positivity
    rw [pow_succ]
    field_simp [hd1, hd2]
    linear_combination -2 * hrec

private lemma cQ_conv (n : ℕ) :
    ∑ i ∈ Finset.range (n + 1), cQ i * cQ (n - i) = 2 * cQ (n + 1) := by
  have h1 : ∀ i ∈ Finset.range (n + 1),
      cQ i * cQ (n - i) = ((catalan i * catalan (n - i) : ℕ) : ℚ) / (4 * 4 ^ n) := by
    intro i hi
    have hle : i ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    rw [cQ_eq_catalan, cQ_eq_catalan, Nat.cast_mul, div_mul_div_comm]
    congr 1
    calc (2 * (4 : ℚ) ^ i) * (2 * 4 ^ (n - i))
        = 4 * (4 ^ i * 4 ^ (n - i)) := by ring
      _ = 4 * 4 ^ (i + (n - i)) := by rw [← pow_add]
      _ = 4 * 4 ^ n := by rw [Nat.add_sub_of_le hle]
  have hcat : (∑ i ∈ Finset.range (n + 1), catalan i * catalan (n - i)) = catalan (n + 1) := by
    rw [catalan_succ, Finset.sum_range]
  rw [Finset.sum_congr rfl h1, ← Finset.sum_div, ← Nat.cast_sum, hcat,
    cQ_eq_catalan, pow_succ]
  have hd : (4 : ℚ) ^ n ≠ 0 := by positivity
  field_simp [hd]

private lemma catalan_poly_le_one_sub_sqrt (N : ℕ) (hN : 1 ≤ N) (x : ℝ)
    (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    ∑ k ∈ Finset.range N, (cQ k : ℝ) * x ^ (k + 1) ≤ 1 - Real.sqrt (1 - x) := by
  let P : ℝ → ℝ := fun y => ∑ k ∈ Finset.range N, (cQ k : ℝ) * y ^ (k + 1)
  have hsq_ge : ∀ y : ℝ, 0 ≤ y → 1 - y ≤ (1 - P y) ^ 2 := by
    intro y hy
    have hsq : (P y) ^ 2 =
        ∑ p ∈ Finset.range N ×ˢ Finset.range N,
          ((cQ p.1 : ℝ) * (cQ p.2 : ℝ)) * y ^ (p.1 + p.2 + 2) := by
      rw [sq, Finset.sum_mul_sum, ← Finset.sum_product']
      apply Finset.sum_congr rfl
      intro p _
      rw [pow_add, pow_add]
      ring
    let lo := (Finset.range N ×ˢ Finset.range N).filter (fun p => p.1 + p.2 + 1 < N)
    let hi := (Finset.range N ×ˢ Finset.range N).filter (fun p => ¬ (p.1 + p.2 + 1 < N))
    have hsplit : (P y) ^ 2 =
        (∑ p ∈ lo, ((cQ p.1 : ℝ) * (cQ p.2 : ℝ)) * y ^ (p.1 + p.2 + 2)) +
        (∑ p ∈ hi, ((cQ p.1 : ℝ) * (cQ p.2 : ℝ)) * y ^ (p.1 + p.2 + 2)) := by
      rw [hsq, Finset.sum_filter_add_sum_filter_not]
    have hhi_nn : 0 ≤ ∑ p ∈ hi, ((cQ p.1 : ℝ) * (cQ p.2 : ℝ)) * y ^ (p.1 + p.2 + 2) := by
      apply Finset.sum_nonneg
      intro p _
      have h1 : (0 : ℝ) ≤ (cQ p.1 : ℝ) := by exact_mod_cast cQ_nonneg p.1
      have h2 : (0 : ℝ) ≤ (cQ p.2 : ℝ) := by exact_mod_cast cQ_nonneg p.2
      positivity
    have hlo_eq : (∑ p ∈ lo, ((cQ p.1 : ℝ) * (cQ p.2 : ℝ)) * y ^ (p.1 + p.2 + 2)) =
        2 * P y - y := by
      have hfiber : (∑ p ∈ lo, ((cQ p.1 : ℝ) * (cQ p.2 : ℝ)) * y ^ (p.1 + p.2 + 2)) =
          ∑ n ∈ Finset.range (N - 1),
            ∑ p ∈ lo.filter (fun p => p.1 + p.2 = n),
              ((cQ p.1 : ℝ) * (cQ p.2 : ℝ)) * y ^ (p.1 + p.2 + 2) := by
        rw [← Finset.sum_fiberwise_of_maps_to (g := fun p : ℕ × ℕ => p.1 + p.2)]
        intro p hp
        simp only [lo, Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hp ⊢
        omega
      rw [hfiber]
      have hterm : ∀ n ∈ Finset.range (N - 1),
          (∑ p ∈ lo.filter (fun p => p.1 + p.2 = n),
            ((cQ p.1 : ℝ) * (cQ p.2 : ℝ)) * y ^ (p.1 + p.2 + 2)) =
          2 * (cQ (n + 1) : ℝ) * y ^ (n + 2) := by
        intro n hn
        have hnlt : n < N - 1 := Finset.mem_range.mp hn
        have hbij : (∑ p ∈ lo.filter (fun p => p.1 + p.2 = n),
            ((cQ p.1 : ℝ) * (cQ p.2 : ℝ)) * y ^ (p.1 + p.2 + 2)) =
            ∑ i ∈ Finset.range (n + 1), ((cQ i * cQ (n - i) : ℚ) : ℝ) * y ^ (n + 2) := by
          symm
          refine Finset.sum_bij (fun i _ => (i, n - i)) ?_ ?_ ?_ ?_
          · intro i hi
            have hi' : i ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
            simp only [lo, Finset.mem_filter, Finset.mem_product, Finset.mem_range]
            exact ⟨⟨⟨by omega, by omega⟩, by omega⟩, by omega⟩
          · intro i₁ _ i₂ _ h
            exact congrArg Prod.fst h
          · intro p hp
            simp only [lo, Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hp
            refine ⟨p.1, Finset.mem_range.mpr (by omega), ?_⟩
            ext
            · rfl
            · dsimp only; omega
          · intro i hi
            have hi' : i ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
            rw [Nat.add_sub_of_le hi', Rat.cast_mul]
        rw [hbij, ← Finset.sum_mul, ← Rat.cast_sum, cQ_conv n]
        push_cast; ring
      rw [Finset.sum_congr rfl hterm]
      have hP_split : P y = (cQ 0 : ℝ) * y ^ 1 +
          ∑ n ∈ Finset.range (N - 1), (cQ (n + 1) : ℝ) * y ^ (n + 2) := by
        dsimp [P]
        conv_lhs => rw [show N = (N - 1) + 1 by omega]
        rw [Finset.sum_range_succ']
        rw [add_comm]
      have hc0 : (cQ 0 : ℝ) = 1 / 2 := by norm_num [cQ]
      rw [hP_split, hc0, mul_add, Finset.mul_sum]
      simp_rw [← mul_assoc]
      ring
    nlinarith [hsplit, hhi_nn, hlo_eq]
  have hP_le1 : ∀ y : ℝ, 0 ≤ y → y < 1 → P y ≤ 1 := by
    intro y hy0 hy1
    by_contra! hgt
    have hcont : ContinuousOn (fun s => 1 - P s) (Set.Icc 0 y) := by
      dsimp [P]
      fun_prop
    have hmem : (0 : ℝ) ∈ Set.Icc (1 - P y) (1 - P 0) := by
      have hP0 : P 0 = 0 := by
        dsimp [P]
        apply Finset.sum_eq_zero
        intro k _
        simp [zero_pow (Nat.succ_ne_zero k)]
      exact ⟨by linarith, by linarith⟩
    obtain ⟨z, hz, hz0⟩ := intermediate_value_Icc' hy0 hcont hmem
    dsimp only at hz0
    have hbad := hsq_ge z hz.1
    rw [hz0] at hbad
    linarith [hz.2]
  have hPx_le1 : P x ≤ 1 := by
    rcases eq_or_lt_of_le hx1 with rfl | hlt
    · have hcont : Continuous P := by dsimp [P]; fun_prop
      have htend : Filter.Tendsto (fun n : ℕ => P (1 - 1 / ((n : ℝ) + 2)))
          Filter.atTop (𝓝 (P 1)) := by
        have h1 : Filter.Tendsto (fun n : ℕ => (1 : ℝ) - 1 / ((n : ℝ) + 2))
            Filter.atTop (𝓝 1) := by
          have ha : Filter.Tendsto (fun n : ℕ => (1 : ℝ) / ((n : ℝ) + 2)) Filter.atTop (𝓝 0) :=
            tendsto_const_nhds.div_atTop
              (Filter.tendsto_atTop_add_const_right _ 2 tendsto_natCast_atTop_atTop)
          simpa using tendsto_const_nhds.sub ha
        exact hcont.continuousAt.tendsto.comp h1
      exact le_of_tendsto htend (Filter.Eventually.of_forall fun n => by
        apply hP_le1
        · have : (0 : ℝ) < (n : ℝ) + 2 := by positivity
          have : (1 : ℝ) / ((n : ℝ) + 2) ≤ 1 := by
            rw [div_le_one this]; linarith
          linarith
        · have : (0 : ℝ) < 1 / ((n : ℝ) + 2) := by positivity
          linarith)
    · exact hP_le1 x hx0 hlt
  have hrt : Real.sqrt (1 - x) ≤ 1 - P x := by
    rw [Real.sqrt_le_left (by linarith)]
    exact hsq_ge x hx0
  linarith

private lemma integral_sin_even (k : ℕ) :
    ∫ v in (0 : ℝ)..(2 * Real.pi), Real.sin v ^ (2 * (k + 1)) = 2 * Real.pi * (wQ k : ℝ) := by
  induction k with
  | zero =>
    have h := integral_sin_pow (a := (0 : ℝ)) (b := 2 * Real.pi) 0
    simp only [Nat.cast_zero, zero_add, pow_zero, intervalIntegral.integral_const, smul_eq_mul,
      mul_one, Real.sin_zero, Real.sin_two_pi, pow_one, zero_mul, sub_self, zero_div] at h
    norm_num [wQ]
    linarith
  | succ k ih =>
    have h := integral_sin_pow (a := (0 : ℝ)) (b := 2 * Real.pi) (2 * (k + 1))
    rw [show 2 * (k + 1) + 2 = 2 * (k + 1 + 1) by omega] at h
    rw [h, ih]
    simp only [Real.sin_zero, Real.sin_two_pi, zero_pow (Nat.succ_ne_zero _), zero_mul, sub_self,
      zero_div, zero_add, wQ, Rat.cast_div, Rat.cast_mul, Rat.cast_add, Rat.cast_ofNat,
      Rat.cast_natCast]
    push_cast
    ring

private lemma integral_cos_even (k : ℕ) :
    ∫ θ in (0 : ℝ)..(Real.pi / 2), Real.cos θ ^ (2 * k) = (Real.pi / 2) * (vQ k : ℝ) := by
  induction k with
  | zero =>
    simp [vQ]
  | succ k ih =>
    have h := integral_cos_pow (a := (0 : ℝ)) (b := Real.pi / 2) (2 * k)
    rw [show 2 * k + 2 = 2 * (k + 1) by omega] at h
    rw [h, ih]
    simp only [Real.cos_pi_div_two, Real.sin_zero, zero_pow (Nat.succ_ne_zero _), zero_mul,
      mul_zero, sub_self, zero_div, zero_add, vQ, Rat.cast_div, Rat.cast_mul, Rat.cast_add,
      Rat.cast_ofNat, Rat.cast_natCast]
    push_cast
    ring

private lemma lintegral_inv_cosh_odd_ge (k : ℕ) :
    ENNReal.ofReal ((Real.pi / 2) * (vQ k : ℝ)) ≤
      ∫⁻ u in Set.Ioi (0 : ℝ), ENNReal.ofReal (((Real.cosh u) ^ (2 * k + 1))⁻¹) := by
  let f : ℝ → ℝ := fun θ => Real.arsinh (Real.tan θ)
  have hsub : f '' Set.Ioo (0 : ℝ) (Real.pi / 2) ⊆ Set.Ioi (0 : ℝ) := by
    rintro u ⟨θ, hθ, rfl⟩
    dsimp [f]
    have htan : 0 < Real.tan θ := Real.tan_pos_of_pos_of_lt_pi_div_two hθ.1 hθ.2
    have hsh : Real.sinh 0 < Real.sinh (Real.arsinh (Real.tan θ)) := by
      rw [Real.sinh_zero, Real.sinh_arsinh]; exact htan
    exact Real.sinh_strictMono.lt_iff_lt.mp hsh
  have hinj : Set.InjOn f (Set.Ioo (0 : ℝ) (Real.pi / 2)) := by
    intro a ha b hb hab
    have htan : Real.tan a = Real.tan b := by
      have := congrArg Real.sinh hab
      simpa [f, Real.sinh_arsinh] using this
    exact Real.strictMonoOn_tan.injOn
      ⟨by linarith [Real.pi_pos, ha.1], ha.2⟩
      ⟨by linarith [Real.pi_pos, hb.1], hb.2⟩ htan
  have hcos_pos : ∀ θ ∈ Set.Ioo (0 : ℝ) (Real.pi / 2), 0 < Real.cos θ := fun θ hθ =>
    Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos, hθ.1], hθ.2⟩
  have hrt_cos : ∀ θ ∈ Set.Ioo (0 : ℝ) (Real.pi / 2),
      Real.sqrt (1 + Real.tan θ ^ 2) = (Real.cos θ)⁻¹ := by
    intro θ hθ
    have hc := hcos_pos θ hθ
    rw [Real.tan_eq_sin_div_cos]
    have h1 : 1 + (Real.sin θ / Real.cos θ) ^ 2 = ((Real.cos θ)⁻¹) ^ 2 := by
      field_simp [hc.ne']
      nlinarith [Real.sin_sq_add_cos_sq θ]
    rw [h1, Real.sqrt_sq (by positivity)]
  have hderiv : ∀ θ ∈ Set.Ioo (0 : ℝ) (Real.pi / 2),
      HasDerivWithinAt f (Real.cos θ)⁻¹ (Set.Ioo (0 : ℝ) (Real.pi / 2)) θ := by
    intro θ hθ
    have hc := hcos_pos θ hθ
    have h1 : HasDerivAt Real.tan (Real.cos θ ^ 2)⁻¹ θ := by
      simpa [one_div] using Real.hasDerivAt_tan hc.ne'
    have h2 : HasDerivAt Real.arsinh (Real.sqrt (1 + Real.tan θ ^ 2))⁻¹ (Real.tan θ) :=
      Real.hasDerivAt_arsinh (Real.tan θ)
    have h3 := h2.comp θ h1
    rw [hrt_cos θ hθ, inv_inv] at h3
    have hsimp : Real.cos θ * (Real.cos θ ^ 2)⁻¹ = (Real.cos θ)⁻¹ := by
      field_simp [hc.ne']
    rw [hsimp] at h3
    exact h3.hasDerivWithinAt
  have hcov := MeasureTheory.lintegral_image_eq_lintegral_abs_deriv_mul
    measurableSet_Ioo hderiv hinj
    (fun u => ENNReal.ofReal (((Real.cosh u) ^ (2 * k + 1))⁻¹))
  have hpt : ∀ θ ∈ Set.Ioo (0 : ℝ) (Real.pi / 2),
      ENNReal.ofReal |(Real.cos θ)⁻¹| * ENNReal.ofReal (((Real.cosh (f θ)) ^ (2 * k + 1))⁻¹) =
        ENNReal.ofReal (Real.cos θ ^ (2 * k)) := by
    intro θ hθ
    have hc := hcos_pos θ hθ
    rw [abs_of_pos (inv_pos.mpr hc), ← ENNReal.ofReal_mul (by positivity)]
    congr 1
    dsimp [f]
    rw [Real.cosh_arsinh, hrt_cos θ hθ, inv_pow, inv_inv, pow_succ]
    field_simp [hc.ne']
  have hint_oo : IntegrableOn (fun θ => Real.cos θ ^ (2 * k)) (Set.Ioo 0 (Real.pi / 2)) volume :=
    ((by fun_prop : Continuous _).integrableOn_Icc).mono_set Set.Ioo_subset_Icc_self
  have hnn_oo : 0 ≤ᵐ[volume.restrict (Set.Ioo (0 : ℝ) (Real.pi / 2))]
      fun θ => Real.cos θ ^ (2 * k) :=
    Filter.Eventually.of_forall (fun θ => by
      dsimp only; rw [pow_mul]; exact pow_nonneg (sq_nonneg _) k)
  calc ENNReal.ofReal ((Real.pi / 2) * (vQ k : ℝ))
      = ENNReal.ofReal (∫ θ in (0 : ℝ)..(Real.pi / 2), Real.cos θ ^ (2 * k)) := by
        rw [integral_cos_even k]
    _ = ENNReal.ofReal (∫ θ in Set.Ioo (0 : ℝ) (Real.pi / 2), Real.cos θ ^ (2 * k)) := by
        rw [intervalIntegral.integral_of_le (by positivity), MeasureTheory.integral_Ioc_eq_integral_Ioo]
    _ = ∫⁻ θ in Set.Ioo (0 : ℝ) (Real.pi / 2), ENNReal.ofReal (Real.cos θ ^ (2 * k)) :=
        MeasureTheory.ofReal_integral_eq_lintegral_ofReal hint_oo hnn_oo
    _ = ∫⁻ θ in Set.Ioo (0 : ℝ) (Real.pi / 2),
          ENNReal.ofReal |(Real.cos θ)⁻¹| * ENNReal.ofReal (((Real.cosh (f θ)) ^ (2 * k + 1))⁻¹) :=
        MeasureTheory.setLIntegral_congr_fun measurableSet_Ioo (fun θ hθ => (hpt θ hθ).symm)
    _ = ∫⁻ u in f '' Set.Ioo (0 : ℝ) (Real.pi / 2),
          ENNReal.ofReal (((Real.cosh u) ^ (2 * k + 1))⁻¹) := hcov.symm
    _ ≤ ∫⁻ u in Set.Ioi (0 : ℝ), ENNReal.ofReal (((Real.cosh u) ^ (2 * k + 1))⁻¹) :=
        MeasureTheory.lintegral_mono_set hsub

def aNat : ℕ → ℕ
  | 0 => 250000000
  | k + 1 => (aNat k * (2 * k + 1) * (2 * k + 3) * (2 * k + 1)) /
      ((2 * k + 4) * (2 * k + 4) * (2 * k + 2))

def sumNat : ℕ → ℕ → ℕ → ℕ
  | 0, _, acc => acc
  | n + 1, a, acc =>
    let k := 38 - (n + 1)
    sumNat n ((a * (2 * k + 1) * (2 * k + 3) * (2 * k + 1)) /
      ((2 * k + 4) * (2 * k + 4) * (2 * k + 2))) (acc + a)

private lemma aNat_le_term (k : ℕ) :
    (aNat k : ℚ) / 1000000000 ≤ cQ k * wQ k * vQ k := by
  induction k with
  | zero => norm_num [aNat, cQ, wQ, vQ]
  | succ k ih =>
    have hdiv : ((aNat (k + 1) : ℕ) : ℚ) *
        (((2 * k + 4) * (2 * k + 4) * (2 * k + 2) : ℕ) : ℚ) ≤
        ((aNat k * (2 * k + 1) * (2 * k + 3) * (2 * k + 1) : ℕ) : ℚ) := by
      exact_mod_cast Nat.div_mul_le_self (aNat k * (2 * k + 1) * (2 * k + 3) * (2 * k + 1))
        ((2 * k + 4) * (2 * k + 4) * (2 * k + 2))
    have hden_pos : (0 : ℚ) < ((2 * k + 4) * (2 * k + 4) * (2 * k + 2) : ℕ) := by positivity
    have hstep : (aNat (k + 1) : ℚ) / 1000000000 ≤
        ((aNat k : ℚ) / 1000000000) *
          (((2 * (k : ℚ) + 1) * (2 * (k : ℚ) + 3) * (2 * (k : ℚ) + 1)) /
            ((2 * (k : ℚ) + 4) * (2 * (k : ℚ) + 4) * (2 * (k : ℚ) + 2))) := by
      push_cast at hdiv hden_pos
      have h1 : (aNat (k + 1) : ℚ) ≤
          ((aNat k : ℚ) * (2 * (k : ℚ) + 1) * (2 * (k : ℚ) + 3) * (2 * (k : ℚ) + 1)) /
            ((2 * (k : ℚ) + 4) * (2 * (k : ℚ) + 4) * (2 * (k : ℚ) + 2)) :=
        (le_div_iff₀ hden_pos).mpr hdiv
      have h2 := div_le_div_of_nonneg_right h1 (by norm_num : (0 : ℚ) ≤ 1000000000)
      linarith [show ((aNat k : ℚ) * (2 * (k : ℚ) + 1) * (2 * (k : ℚ) + 3) * (2 * (k : ℚ) + 1)) /
            ((2 * (k : ℚ) + 4) * (2 * (k : ℚ) + 4) * (2 * (k : ℚ) + 2)) / 1000000000 =
          ((aNat k : ℚ) / 1000000000) *
            (((2 * (k : ℚ) + 1) * (2 * (k : ℚ) + 3) * (2 * (k : ℚ) + 1)) /
              ((2 * (k : ℚ) + 4) * (2 * (k : ℚ) + 4) * (2 * (k : ℚ) + 2))) by ring]
    have hfac_nn : (0 : ℚ) ≤
        ((2 * (k : ℚ) + 1) * (2 * (k : ℚ) + 3) * (2 * (k : ℚ) + 1)) /
          ((2 * (k : ℚ) + 4) * (2 * (k : ℚ) + 4) * (2 * (k : ℚ) + 2)) := by positivity
    have hmul := mul_le_mul_of_nonneg_right ih hfac_nn
    have hrhs : cQ (k + 1) * wQ (k + 1) * vQ (k + 1) =
        (cQ k * wQ k * vQ k) *
          (((2 * (k : ℚ) + 1) * (2 * (k : ℚ) + 3) * (2 * (k : ℚ) + 1)) /
            ((2 * (k : ℚ) + 4) * (2 * (k : ℚ) + 4) * (2 * (k : ℚ) + 2))) := by
      rw [cQ, wQ, vQ]
      have hd1 : (2 * (k : ℚ) + 4) ≠ 0 := by positivity
      have hd2 : (2 * (k : ℚ) + 2) ≠ 0 := by positivity
      field_simp [hd1, hd2]
    linarith

private lemma sumNat_eq (n : ℕ) (hn : n ≤ 38) (acc : ℕ) :
    sumNat n (aNat (38 - n)) acc = acc + ∑ j ∈ Finset.range n, aNat (38 - n + j) := by
  induction n generalizing acc with
  | zero => simp [sumNat]
  | succ n ih =>
    have hn' : n ≤ 38 := by omega
    have hk : 38 - (n + 1) + 1 = 38 - n := by omega
    unfold sumNat
    dsimp only
    have ha : (aNat (38 - (n + 1)) * (2 * (38 - (n + 1)) + 1) * (2 * (38 - (n + 1)) + 3) *
        (2 * (38 - (n + 1)) + 1)) /
        ((2 * (38 - (n + 1)) + 4) * (2 * (38 - (n + 1)) + 4) * (2 * (38 - (n + 1)) + 2)) =
        aNat (38 - n) := by
      rw [← hk, aNat]
    rw [ha, ih hn', Finset.sum_range_succ']
    have hidx : ∀ j : ℕ, 38 - n + j = 38 - (n + 1) + (j + 1) := fun j => by omega
    simp_rw [hidx, Nat.add_zero]
    omega

private lemma nat_sum38_ge : 91300000000000 ≤ 314159 * sumNat 38 250000000 0 := by decide

private lemma rational_sum38_ge :
    (913 / 1000 : ℚ) ≤ (314159 / 100000 : ℚ) * ∑ k ∈ Finset.range 38, cQ k * wQ k * vQ k := by
  have heq : ∑ k ∈ Finset.range 38, aNat k = sumNat 38 250000000 0 := by
    have h := sumNat_eq 38 le_rfl 0
    simpa [aNat] using h.symm
  have hle : ((∑ k ∈ Finset.range 38, aNat k : ℕ) : ℚ) / 1000000000 ≤
      ∑ k ∈ Finset.range 38, cQ k * wQ k * vQ k := by
    rw [Nat.cast_sum, Finset.sum_div]
    exact Finset.sum_le_sum (fun k _ => aNat_le_term k)
  have hnat : (91300000000000 : ℚ) ≤ 314159 * ((∑ k ∈ Finset.range 38, aNat k : ℕ) : ℚ) := by
    rw [heq]
    exact_mod_cast nat_sum38_ge
  linarith

private lemma elliptic_one_ge : ENNReal.ofReal (913 / 1000 : ℝ) ≤
    (ENNReal.ofReal Real.pi)⁻¹ *
      ∫⁻ u in Set.Ioi (0 : ℝ), ∫⁻ v in Set.Ioo (0 : ℝ) (2 * Real.pi),
        ENNReal.ofReal (gEll 1 u v) := by
  have hg1 : ∀ u v : ℝ, 0 < u →
      ∑ k ∈ Finset.range 38,
        (cQ k : ℝ) * Real.sin v ^ (2 * (k + 1)) * ((Real.cosh u) ^ (2 * k + 1))⁻¹ ≤
        gEll 1 u v := by
    intro u v hu
    have hcosh_pos : 0 < Real.cosh u := Real.cosh_pos u
    have hcosh_ge1 : 1 ≤ Real.cosh u := Real.one_le_cosh u
    have hR_sq : ‖Phi ((u : ℂ) + (v : ℂ) * Complex.I) - 1 +
        Phi ((u : ℂ) + (v : ℂ) * Complex.I)‖ ^ 2 =
        Real.cosh u ^ 2 - Real.sin v ^ 2 := by
      have hd := elliptic_sq_diff 1 u v
      norm_num at hd
      linarith
    have hR : ‖Phi ((u : ℂ) + (v : ℂ) * Complex.I) - 1 +
        Phi ((u : ℂ) + (v : ℂ) * Complex.I)‖ =
        Real.sqrt (Real.cosh u ^ 2 - Real.sin v ^ 2) := by
      rw [← hR_sq, Real.sqrt_sq (norm_nonneg _)]
    have hg_eq : gEll 1 u v = Real.cosh u * (1 - Real.sqrt (1 - Real.sin v ^ 2 / Real.cosh u ^ 2)) := by
      unfold gEll
      norm_num
      rw [hR]
      have hfactor : Real.cosh u ^ 2 - Real.sin v ^ 2 =
          Real.cosh u ^ 2 * (1 - Real.sin v ^ 2 / Real.cosh u ^ 2) := by
        field_simp [hcosh_pos.ne']
      rw [hfactor, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hcosh_pos.le]
      ring
    rw [hg_eq]
    have hx0 : 0 ≤ Real.sin v ^ 2 / Real.cosh u ^ 2 := by positivity
    have hx1 : Real.sin v ^ 2 / Real.cosh u ^ 2 ≤ 1 := by
      rw [div_le_one (by positivity)]
      have hs : Real.sin v ^ 2 ≤ 1 := Real.sin_sq_le_one v
      nlinarith [hcosh_ge1, hs]
    have hpoly := catalan_poly_le_one_sub_sqrt 38 (by omega)
      (Real.sin v ^ 2 / Real.cosh u ^ 2) hx0 hx1
    have hmul := mul_le_mul_of_nonneg_left hpoly hcosh_pos.le
    rw [Finset.mul_sum] at hmul
    refine le_trans ?_ hmul
    apply le_of_eq
    apply Finset.sum_congr rfl
    intro k _
    rw [div_pow, ← pow_mul, ← pow_mul]
    have hpow : Real.cosh u * (Real.cosh u ^ (2 * (k + 1)))⁻¹ =
        (Real.cosh u ^ (2 * k + 1))⁻¹ := by
      rw [show 2 * (k + 1) = (2 * k + 1) + 1 by omega, pow_succ, mul_inv]
      field_simp [hcosh_pos.ne']
    have hring : (cQ k : ℝ) * Real.sin v ^ (2 * (k + 1)) * (Real.cosh u ^ (2 * k + 1))⁻¹ =
        Real.cosh u * ((cQ k : ℝ) * (Real.sin v ^ (2 * (k + 1)) / Real.cosh u ^ (2 * (k + 1)))) := by
      rw [div_eq_mul_inv]
      linear_combination (cQ k : ℝ) * Real.sin v ^ (2 * (k + 1)) * hpow.symm
    exact hring
  have hterm_int : ∀ k : ℕ,
      ENNReal.ofReal (Real.pi ^ 2 * (cQ k * wQ k * vQ k : ℚ)) ≤
        ∫⁻ u in Set.Ioi (0 : ℝ), ∫⁻ v in Set.Ioo (0 : ℝ) (2 * Real.pi),
          ENNReal.ofReal ((cQ k : ℝ) * Real.sin v ^ (2 * (k + 1)) * ((Real.cosh u) ^ (2 * k + 1))⁻¹) := by
    intro k
    have hc_nn : (0 : ℝ) ≤ (cQ k : ℝ) := by exact_mod_cast cQ_nonneg k
    have hpt : ∀ u v : ℝ,
        ENNReal.ofReal ((cQ k : ℝ) * Real.sin v ^ (2 * (k + 1)) * ((Real.cosh u) ^ (2 * k + 1))⁻¹) =
        ENNReal.ofReal (cQ k : ℝ) * ENNReal.ofReal (((Real.cosh u) ^ (2 * k + 1))⁻¹) *
          ENNReal.ofReal (Real.sin v ^ (2 * (k + 1))) := by
      intro u v
      have hs_nn : 0 ≤ Real.sin v ^ (2 * (k + 1)) := by
        rw [pow_mul]; exact pow_nonneg (sq_nonneg _) _
      have hc_pos : 0 ≤ ((Real.cosh u) ^ (2 * k + 1))⁻¹ := by positivity
      rw [← ENNReal.ofReal_mul hc_nn, ← ENNReal.ofReal_mul (mul_nonneg hc_nn hc_pos)]
      congr 1; ring
    simp_rw [hpt]
    have hsin_eq : ∫⁻ v in Set.Ioo (0 : ℝ) (2 * Real.pi),
        ENNReal.ofReal (Real.sin v ^ (2 * (k + 1))) =
        ENNReal.ofReal (2 * Real.pi * (wQ k : ℝ)) := by
      have hint : IntegrableOn (fun v => Real.sin v ^ (2 * (k + 1)))
          (Set.Ioo 0 (2 * Real.pi)) volume :=
        ((by fun_prop : Continuous _).integrableOn_Icc).mono_set Set.Ioo_subset_Icc_self
      have hnn : 0 ≤ᵐ[volume.restrict (Set.Ioo (0 : ℝ) (2 * Real.pi))]
          fun v => Real.sin v ^ (2 * (k + 1)) :=
        Filter.Eventually.of_forall fun v => by dsimp only; rw [pow_mul]; exact pow_nonneg (sq_nonneg _) _
      rw [← MeasureTheory.ofReal_integral_eq_lintegral_ofReal hint hnn,
        ← MeasureTheory.integral_Ioc_eq_integral_Ioo,
        ← intervalIntegral.integral_of_le (by positivity), integral_sin_even k]
    have hpull : ∀ u : ℝ,
        ∫⁻ v in Set.Ioo (0 : ℝ) (2 * Real.pi),
          ENNReal.ofReal (cQ k : ℝ) * ENNReal.ofReal (((Real.cosh u) ^ (2 * k + 1))⁻¹) *
            ENNReal.ofReal (Real.sin v ^ (2 * (k + 1))) =
        (ENNReal.ofReal (cQ k : ℝ) * ENNReal.ofReal (2 * Real.pi * (wQ k : ℝ))) *
          ENNReal.ofReal (((Real.cosh u) ^ (2 * k + 1))⁻¹) := by
      intro u
      rw [MeasureTheory.lintegral_const_mul _ (by fun_prop), hsin_eq]
      ring
    simp_rw [hpull]
    rw [MeasureTheory.lintegral_const_mul _ (by fun_prop)]
    have hw_nn : (0 : ℝ) ≤ (wQ k : ℝ) := by exact_mod_cast wQ_nonneg k
    have hv_nn : (0 : ℝ) ≤ (vQ k : ℝ) := by exact_mod_cast vQ_nonneg k
    have hprod_eq : ENNReal.ofReal (Real.pi ^ 2 * (cQ k * wQ k * vQ k : ℚ)) =
        (ENNReal.ofReal (cQ k : ℝ) * ENNReal.ofReal (2 * Real.pi * (wQ k : ℝ))) *
          ENNReal.ofReal ((Real.pi / 2) * (vQ k : ℝ)) := by
      rw [← ENNReal.ofReal_mul hc_nn,
        ← ENNReal.ofReal_mul (mul_nonneg hc_nn (by positivity))]
      congr 1
      push_cast
      ring
    rw [hprod_eq]
    gcongr
    exact lintegral_inv_cosh_odd_ge k
  have hsum_le : ENNReal.ofReal (Real.pi ^ 2 * (∑ k ∈ Finset.range 38, cQ k * wQ k * vQ k : ℚ)) ≤
      ∫⁻ u in Set.Ioi (0 : ℝ), ∫⁻ v in Set.Ioo (0 : ℝ) (2 * Real.pi),
        ENNReal.ofReal (gEll 1 u v) := by
    have hcast : ENNReal.ofReal (Real.pi ^ 2 * (∑ k ∈ Finset.range 38, cQ k * wQ k * vQ k : ℚ)) =
        ∑ k ∈ Finset.range 38, ENNReal.ofReal (Real.pi ^ 2 * (cQ k * wQ k * vQ k : ℚ)) := by
      rw [Rat.cast_sum, Finset.mul_sum, ENNReal.ofReal_sum_of_nonneg]
      intro k _
      have hqnn : 0 ≤ cQ k * wQ k * vQ k :=
        mul_nonneg (mul_nonneg (cQ_nonneg k) (wQ_nonneg k)) (vQ_nonneg k)
      have hR : (0 : ℝ) ≤ (cQ k * wQ k * vQ k : ℚ) := by exact_mod_cast hqnn
      positivity
    rw [hcast]
    calc ∑ k ∈ Finset.range 38, ENNReal.ofReal (Real.pi ^ 2 * (cQ k * wQ k * vQ k : ℚ))
        ≤ ∑ k ∈ Finset.range 38,
            ∫⁻ u in Set.Ioi (0 : ℝ), ∫⁻ v in Set.Ioo (0 : ℝ) (2 * Real.pi),
              ENNReal.ofReal ((cQ k : ℝ) * Real.sin v ^ (2 * (k + 1)) *
                ((Real.cosh u) ^ (2 * k + 1))⁻¹) :=
          Finset.sum_le_sum (fun k _ => hterm_int k)
      _ = ∫⁻ u in Set.Ioi (0 : ℝ), ∑ k ∈ Finset.range 38,
            ∫⁻ v in Set.Ioo (0 : ℝ) (2 * Real.pi),
              ENNReal.ofReal ((cQ k : ℝ) * Real.sin v ^ (2 * (k + 1)) *
                ((Real.cosh u) ^ (2 * k + 1))⁻¹) := by
          rw [MeasureTheory.lintegral_finsetSum]
          intro k _
          have hm : Measurable (fun p : ℝ × ℝ =>
              ENNReal.ofReal ((cQ k : ℝ) * Real.sin p.2 ^ (2 * (k + 1)) *
                ((Real.cosh p.1) ^ (2 * k + 1))⁻¹)) := by fun_prop
          exact hm.lintegral_prod_right'
      _ = ∫⁻ u in Set.Ioi (0 : ℝ), ∫⁻ v in Set.Ioo (0 : ℝ) (2 * Real.pi),
            ∑ k ∈ Finset.range 38,
              ENNReal.ofReal ((cQ k : ℝ) * Real.sin v ^ (2 * (k + 1)) *
                ((Real.cosh u) ^ (2 * k + 1))⁻¹) := by
          refine MeasureTheory.setLIntegral_congr_fun measurableSet_Ioi (fun u _ => ?_)
          rw [MeasureTheory.lintegral_finsetSum]
          intro k _; fun_prop
      _ = ∫⁻ u in Set.Ioi (0 : ℝ), ∫⁻ v in Set.Ioo (0 : ℝ) (2 * Real.pi),
            ENNReal.ofReal (∑ k ∈ Finset.range 38,
              (cQ k : ℝ) * Real.sin v ^ (2 * (k + 1)) * ((Real.cosh u) ^ (2 * k + 1))⁻¹) := by
          refine MeasureTheory.setLIntegral_congr_fun measurableSet_Ioi (fun u _ => ?_)
          refine MeasureTheory.setLIntegral_congr_fun measurableSet_Ioo (fun v _ => ?_)
          rw [ENNReal.ofReal_sum_of_nonneg]
          intro k _
          have h1 : (0 : ℝ) ≤ (cQ k : ℝ) := by exact_mod_cast cQ_nonneg k
          have h2 : 0 ≤ Real.sin v ^ (2 * (k + 1)) := by
            rw [pow_mul]; exact pow_nonneg (sq_nonneg _) _
          have h3 : 0 ≤ ((Real.cosh u) ^ (2 * k + 1))⁻¹ := by positivity
          positivity
      _ ≤ ∫⁻ u in Set.Ioi (0 : ℝ), ∫⁻ v in Set.Ioo (0 : ℝ) (2 * Real.pi),
            ENNReal.ofReal (gEll 1 u v) := by
          refine MeasureTheory.setLIntegral_mono' measurableSet_Ioi (fun u hu => ?_)
          exact MeasureTheory.setLIntegral_mono' measurableSet_Ioo
            (fun v _ => ENNReal.ofReal_le_ofReal (hg1 u v hu))
  have hpi_bound : (913 / 1000 : ℝ) ≤ Real.pi * (∑ k ∈ Finset.range 38, cQ k * wQ k * vQ k : ℚ) := by
    have hq : (913 / 1000 : ℝ) ≤ (314159 / 100000 : ℝ) *
        ((∑ k ∈ Finset.range 38, cQ k * wQ k * vQ k : ℚ) : ℝ) := by
      have h := Rat.cast_le (K := ℝ).mpr rational_sum38_ge
      simpa only [Rat.cast_mul, Rat.cast_div, Rat.cast_ofNat] using h
    have hpi : (314159 / 100000 : ℝ) ≤ Real.pi := by linarith [Real.pi_gt_d6]
    have hsum_nn : (0 : ℝ) ≤ ((∑ k ∈ Finset.range 38, cQ k * wQ k * vQ k : ℚ) : ℝ) := by
      have : 0 ≤ (314159 / 100000 : ℝ) * ((∑ k ∈ Finset.range 38, cQ k * wQ k * vQ k : ℚ) : ℝ) := by
        linarith
      nlinarith
    exact hq.trans (mul_le_mul_of_nonneg_right hpi hsum_nn)
  have hdiv_pi : ENNReal.ofReal (Real.pi * (∑ k ∈ Finset.range 38, cQ k * wQ k * vQ k : ℚ)) =
      (ENNReal.ofReal Real.pi)⁻¹ *
        ENNReal.ofReal (Real.pi ^ 2 * (∑ k ∈ Finset.range 38, cQ k * wQ k * vQ k : ℚ)) := by
    rw [← ENNReal.ofReal_inv_of_pos Real.pi_pos, ← ENNReal.ofReal_mul (by positivity)]
    congr 1
    field_simp [Real.pi_pos.ne']
  calc ENNReal.ofReal (913 / 1000 : ℝ)
      ≤ ENNReal.ofReal (Real.pi * (∑ k ∈ Finset.range 38, cQ k * wQ k * vQ k : ℚ)) :=
        ENNReal.ofReal_le_ofReal hpi_bound
    _ = (ENNReal.ofReal Real.pi)⁻¹ *
          ENNReal.ofReal (Real.pi ^ 2 * (∑ k ∈ Finset.range 38, cQ k * wQ k * vQ k : ℚ)) :=
        hdiv_pi
    _ ≤ (ENNReal.ofReal Real.pi)⁻¹ *
          ∫⁻ u in Set.Ioi (0 : ℝ), ∫⁻ v in Set.Ioo (0 : ℝ) (2 * Real.pi),
            ENNReal.ofReal (gEll 1 u v) := by gcongr

end PartTwoLowerBound

end Erdos114H2Proof


namespace Erdos114H3A

open MeasureTheory Set
open scoped ENNReal

lemma poisson_integral {r : ℝ} (hr : |r| < 1) :
    ∫ v in (0 : ℝ)..Real.pi, (1 - r ^ 2) / (1 + 2 * r * Real.cos v + r ^ 2) = Real.pi := by
  have hden1 : ∀ v : ℝ, 0 < 1 + r * Real.cos v := by
    intro v
    have h1 : |r * Real.cos v| ≤ |r| := by
      rw [abs_mul]
      exact mul_le_of_le_one_right (abs_nonneg r) (Real.abs_cos_le_one v)
    have h2 : -|r| ≤ r * Real.cos v := (abs_le.mp h1).1
    linarith
  have hden2 : ∀ v : ℝ, 0 < 1 + 2 * r * Real.cos v + r ^ 2 := by
    intro v
    have h1 : 1 + 2 * r * Real.cos v + r ^ 2 = (1 + r * Real.cos v) ^ 2 + (r * Real.sin v) ^ 2 := by
      nlinarith [Real.sin_sq_add_cos_sq v]
    rw [h1]
    have hp := hden1 v
    positivity
  let F : ℝ → ℝ := fun v => v - 2 * Real.arctan (r * Real.sin v / (1 + r * Real.cos v))
  have hderiv : ∀ v ∈ Set.uIcc (0 : ℝ) Real.pi,
      HasDerivAt F ((1 - r ^ 2) / (1 + 2 * r * Real.cos v + r ^ 2)) v := by
    intro v _
    have hd1 : 1 + r * Real.cos v ≠ 0 := (hden1 v).ne'
    have hd2 : 1 + 2 * r * Real.cos v + r ^ 2 ≠ 0 := (hden2 v).ne'
    have hnum : HasDerivAt (fun x => r * Real.sin x) (r * Real.cos v) v :=
      (Real.hasDerivAt_sin v).const_mul r
    have hden : HasDerivAt (fun x => 1 + r * Real.cos x) (-(r * Real.sin v)) v := by
      simpa [mul_neg] using ((Real.hasDerivAt_cos v).const_mul r).const_add 1
    have hq := hnum.div hden hd1
    have hq_val : (r * Real.cos v * (1 + r * Real.cos v) - r * Real.sin v * -(r * Real.sin v)) /
        (1 + r * Real.cos v) ^ 2 = (r * Real.cos v + r ^ 2) / (1 + r * Real.cos v) ^ 2 := by
      congr 1
      nlinarith [Real.sin_sq_add_cos_sq v]
    rw [hq_val] at hq
    have hatan := (Real.hasDerivAt_arctan (r * Real.sin v / (1 + r * Real.cos v))).comp v hq
    have hF := (hasDerivAt_id v).sub (hatan.const_mul 2)
    have hsimp : 1 - 2 * (1 / (1 + (r * Real.sin v / (1 + r * Real.cos v)) ^ 2) *
        ((r * Real.cos v + r ^ 2) / (1 + r * Real.cos v) ^ 2)) =
        (1 - r ^ 2) / (1 + 2 * r * Real.cos v + r ^ 2) := by
      have hsq : 1 + (r * Real.sin v / (1 + r * Real.cos v)) ^ 2 =
          (1 + 2 * r * Real.cos v + r ^ 2) / (1 + r * Real.cos v) ^ 2 := by
        field_simp [hd1]
        nlinarith [Real.sin_sq_add_cos_sq v]
      rw [hsq]
      field_simp [hd1, hd2]
      ring
    exact hF.congr_deriv hsimp
  have hint : IntervalIntegrable (fun v => (1 - r ^ 2) / (1 + 2 * r * Real.cos v + r ^ 2))
      volume 0 Real.pi := by
    apply Continuous.intervalIntegrable
    exact continuous_const.div (by fun_prop) (fun v => (hden2 v).ne')
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  simp [F]

lemma sin_sq_div_poisson {r : ℝ} (hr : |r| < 1) :
    ∫ v in (0 : ℝ)..Real.pi, Real.sin v ^ 2 / (1 + 2 * r * Real.cos v + r ^ 2) = Real.pi / 2 := by
  by_cases hr0 : r = 0
  · subst hr0
    simp only [mul_zero, zero_mul, add_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
      zero_pow, div_one]
    have h := integral_sin_pow (a := (0 : ℝ)) (b := Real.pi) 0
    simp only [Nat.cast_zero, zero_add, pow_zero, intervalIntegral.integral_const, smul_eq_mul,
      mul_one, Real.sin_zero, Real.sin_pi, pow_one, zero_mul, sub_self, zero_div] at h
    linarith
  · have hden2 : ∀ v : ℝ, 0 < 1 + 2 * r * Real.cos v + r ^ 2 := by
      intro v
      have h1 : |r * Real.cos v| ≤ |r| := by
        rw [abs_mul]
        exact mul_le_of_le_one_right (abs_nonneg r) (Real.abs_cos_le_one v)
      have h2 : -|r| ≤ r * Real.cos v := (abs_le.mp h1).1
      have hpos : 0 < 1 + r * Real.cos v := by linarith
      have hsq : 1 + 2 * r * Real.cos v + r ^ 2 = (1 + r * Real.cos v) ^ 2 + (r * Real.sin v) ^ 2 := by
        nlinarith [Real.sin_sq_add_cos_sq v]
      rw [hsq]; positivity
    have hrew : ∀ v : ℝ,
        Real.sin v ^ 2 / (1 + 2 * r * Real.cos v + r ^ 2) =
        (1 / (4 * r ^ 2)) *
          ((1 + r ^ 2 - 2 * r * Real.cos v) -
            (1 - r ^ 2) * ((1 - r ^ 2) / (1 + 2 * r * Real.cos v + r ^ 2))) := by
      intro v
      have hd := (hden2 v).ne'
      have h4r : 4 * r ^ 2 ≠ 0 := by positivity
      field_simp [hd, h4r]
      nlinarith [Real.sin_sq_add_cos_sq v]
    simp_rw [hrew]
    rw [intervalIntegral.integral_const_mul]
    have hi1 : IntervalIntegrable (fun v => 1 + r ^ 2 - 2 * r * Real.cos v) volume 0 Real.pi :=
      (by fun_prop : Continuous _).intervalIntegrable _ _
    have hi2 : IntervalIntegrable
        (fun v => (1 - r ^ 2) * ((1 - r ^ 2) / (1 + 2 * r * Real.cos v + r ^ 2))) volume 0 Real.pi := by
      apply Continuous.intervalIntegrable
      exact continuous_const.mul (continuous_const.div (by fun_prop) (fun v => (hden2 v).ne'))
    rw [intervalIntegral.integral_sub hi1 hi2, intervalIntegral.integral_const_mul, poisson_integral hr]
    have hcos : ∫ v in (0 : ℝ)..Real.pi, (1 + r ^ 2 - 2 * r * Real.cos v) =
        (1 + r ^ 2) * Real.pi := by
      rw [intervalIntegral.integral_sub (continuous_const.intervalIntegrable _ _)
        ((by fun_prop : Continuous _).intervalIntegrable _ _),
        intervalIntegral.integral_const, intervalIntegral.integral_const_mul,
        integral_cos]
      simp [sub_zero, mul_comm]
    rw [hcos]
    field_simp [hr0]
    ring
lemma det_complex_smul (c : ℂ) :
    ((c • ContinuousLinearMap.id ℂ ℂ).restrictScalars ℝ : ℂ →L[ℝ] ℂ).det = ‖c‖ ^ 2 := by
  change LinearMap.det (((c • ContinuousLinearMap.id ℂ ℂ).restrictScalars ℝ : ℂ →L[ℝ] ℂ) :
    ℂ →ₗ[ℝ] ℂ) = ‖c‖ ^ 2
  rw [← LinearMap.det_toMatrix Complex.basisOneI, Matrix.det_fin_two]
  have h0 : (((c • ContinuousLinearMap.id ℂ ℂ).restrictScalars ℝ : ℂ →L[ℝ] ℂ) : ℂ →ₗ[ℝ] ℂ)
      (Complex.basisOneI 0) = c := by
    simp [Complex.coe_basisOneI]
  have h1 : (((c • ContinuousLinearMap.id ℂ ℂ).restrictScalars ℝ : ℂ →L[ℝ] ℂ) : ℂ →ₗ[ℝ] ℂ)
      (Complex.basisOneI 1) = c * Complex.I := by
    simp [Complex.coe_basisOneI]
  simp only [LinearMap.toMatrix_apply, h0, h1, Complex.coe_basisOneI_repr,
    Matrix.cons_val_zero, Matrix.cons_val_one,
    Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im]
  rw [Complex.sq_norm, Complex.normSq_apply]
  ring
lemma hasFDerivAt_of_hasDerivAt_complex {f : ℂ → ℂ} {c z : ℂ}
    (hf : HasDerivAt f c z) :
    HasFDerivAt f ((c • ContinuousLinearMap.id ℂ ℂ).restrictScalars ℝ) z := by
  have h1 : HasFDerivAt f (ContinuousLinearMap.smulRight (1 : ℂ →L[ℂ] ℂ) c) z := hf.hasFDerivAt
  have heq : (ContinuousLinearMap.smulRight (1 : ℂ →L[ℂ] ℂ) c) =
      c • ContinuousLinearMap.id ℂ ℂ := by
    ext
    simp [mul_comm]
  rw [heq] at h1
  exact h1.restrictScalars ℝ


private lemma integral_sin_sq_div_add_cos_pi {A B : ℝ} (hAB : |B| < A) :
    ∫ v in (0 : ℝ)..Real.pi, Real.sin v ^ 2 / (A + B * Real.cos v) =
      Real.pi / (A + Real.sqrt (A ^ 2 - B ^ 2)) := by
  have hA0 : 0 < A := lt_of_le_of_lt (abs_nonneg B) hAB
  have hA2B2 : 0 < A ^ 2 - B ^ 2 := by
    have : B ^ 2 < A ^ 2 := sq_lt_sq.mpr (by rwa [abs_of_pos hA0])
    linarith
  let D : ℝ := A + Real.sqrt (A ^ 2 - B ^ 2)
  have hD0 : 0 < D := by dsimp [D]; positivity
  let r : ℝ := B / D
  have hr_abs : |r| < 1 := by
    dsimp [r, D]
    rw [abs_div, abs_of_pos hD0, div_lt_one hD0]
    linarith [Real.sqrt_pos.mpr hA2B2]
  have hrel : ∀ v : ℝ,
      A + B * Real.cos v = (D / 2) * (1 + 2 * r * Real.cos v + r ^ 2) := by
    intro v
    have hsq : Real.sqrt (A ^ 2 - B ^ 2) ^ 2 = A ^ 2 - B ^ 2 := Real.sq_sqrt hA2B2.le
    dsimp [r]
    have hDne : D ≠ 0 := hD0.ne'
    field_simp [hDne]
    dsimp [D]
    nlinarith [hsq]
  have hrew : ∀ v : ℝ, Real.sin v ^ 2 / (A + B * Real.cos v) =
      (2 / D) * (Real.sin v ^ 2 / (1 + 2 * r * Real.cos v + r ^ 2)) := by
    intro v
    rw [hrel v]
    have hDne : D ≠ 0 := hD0.ne'
    field_simp [hDne]
  simp_rw [hrew]
  rw [intervalIntegral.integral_const_mul, sin_sq_div_poisson hr_abs]
  dsimp [D]
  field_simp [hD0.ne']

lemma image_cos_Ioo : Real.cos '' Ioo 0 Real.pi = Ioo (-1) 1 := by
  ext y
  constructor
  · rintro ⟨θ, ⟨h0, hπ⟩, rfl⟩
    constructor
    · have := Real.cos_lt_cos_of_nonneg_of_le_pi h0.le le_rfl hπ
      rwa [Real.cos_pi] at this
    · have := Real.cos_lt_cos_of_nonneg_of_le_pi le_rfl hπ.le h0
      rwa [Real.cos_zero] at this
  · rintro ⟨h1, h2⟩
    exact ⟨Real.arccos y, ⟨Real.arccos_pos.mpr h2, Real.arccos_lt_pi.mpr h1⟩,
      Real.cos_arccos h1.le h2.le⟩

lemma lintegral_cos_subst (g : ℝ → ℝ≥0∞) :
    ∫⁻ y in Ioo (-1) 1, g y =
      ∫⁻ θ in Ioo 0 Real.pi, ENNReal.ofReal (Real.sin θ) * g (Real.cos θ) := by
  rw [← image_cos_Ioo]
  rw [lintegral_image_eq_lintegral_abs_deriv_mul measurableSet_Ioo
    (f' := fun θ => -Real.sin θ)
    (fun θ _ => (Real.hasDerivAt_cos θ).hasDerivWithinAt)
    (Real.injOn_cos.mono Ioo_subset_Icc_self)]
  refine setLIntegral_congr_fun measurableSet_Ioo (fun θ hθ => ?_)
  rw [abs_neg, abs_of_pos (Real.sin_pos_of_pos_of_lt_pi hθ.1 hθ.2)]

lemma lintegral_scale_subst {lam : ℝ} (hl : 0 < lam) (A B : ℝ) (g : ℝ → ℝ≥0∞) :
    ∫⁻ y in Ioo (lam * A) (lam * B), g y =
      ENNReal.ofReal lam * ∫⁻ Y in Ioo A B, g (lam * Y) := by
  rw [← Set.image_mul_left_Ioo hl]
  rw [lintegral_image_eq_lintegral_abs_deriv_mul measurableSet_Ioo
    (f' := fun _ => lam)
    (fun Y _ => by simpa using ((hasDerivAt_id Y).const_mul lam).hasDerivWithinAt)
    ((mul_right_injective₀ hl.ne').injOn)]
  rw [abs_of_pos hl, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]

lemma lintegral_reflect_subst (c A B : ℝ) (g : ℝ → ℝ≥0∞) :
    ∫⁻ y in Ioo (c - B) (c - A), g y = ∫⁻ Y in Ioo A B, g (c - Y) := by
  rw [← Set.image_const_sub_Ioo]
  rw [lintegral_image_eq_lintegral_abs_deriv_mul measurableSet_Ioo
    (f' := fun _ => -1)
    (fun Y _ => by simpa using ((hasDerivAt_id Y).const_sub c).hasDerivWithinAt)
    ((sub_right_injective).injOn)]
  simp

noncomputable def Lam (d q : ℝ) : ℝ := 1 / (d + Real.sqrt (d ^ 2 - q))

lemma semicircle_stieltjes {d h : ℝ} (hdh : |h| < d) :
    ∫⁻ y in Ioo (-1) 1, ENNReal.ofReal (Real.sqrt (1 - y ^ 2) / (d - h * y)) =
      ENNReal.ofReal (Real.pi * Lam d (h ^ 2)) := by
  have hd0 : 0 < d := lt_of_le_of_lt (abs_nonneg h) hdh
  have hden : ∀ v : ℝ, 0 < d + (-h) * Real.cos v := by
    intro v
    have h1 : |(-h) * Real.cos v| ≤ |h| := by
      rw [abs_mul, abs_neg]
      exact mul_le_of_le_one_right (abs_nonneg h) (Real.abs_cos_le_one v)
    have h2 : -|h| ≤ (-h) * Real.cos v := (abs_le.mp h1).1
    linarith
  rw [lintegral_cos_subst]
  have hpt : ∀ θ ∈ Ioo 0 Real.pi,
      ENNReal.ofReal (Real.sin θ) *
          ENNReal.ofReal (Real.sqrt (1 - Real.cos θ ^ 2) / (d - h * Real.cos θ)) =
        ENNReal.ofReal (Real.sin θ ^ 2 / (d + (-h) * Real.cos θ)) := by
    intro θ hθ
    have hs : 0 < Real.sin θ := Real.sin_pos_of_pos_of_lt_pi hθ.1 hθ.2
    rw [← ENNReal.ofReal_mul hs.le]
    congr 1
    have hsq : Real.sqrt (1 - Real.cos θ ^ 2) = Real.sin θ := by
      rw [← Real.sin_sq, Real.sqrt_sq hs.le]
    rw [hsq]
    ring
  rw [setLIntegral_congr_fun measurableSet_Ioo hpt]
  have hcont : Continuous (fun v => Real.sin v ^ 2 / (d + (-h) * Real.cos v)) :=
    (by fun_prop : Continuous _).div (by fun_prop) (fun v => (hden v).ne')
  have hint : IntegrableOn (fun v => Real.sin v ^ 2 / (d + (-h) * Real.cos v))
      (Ioo 0 Real.pi) volume :=
    (hcont.integrableOn_Icc).mono_set Ioo_subset_Icc_self
  have hnn : 0 ≤ᵐ[volume.restrict (Ioo (0 : ℝ) Real.pi)]
      fun v => Real.sin v ^ 2 / (d + (-h) * Real.cos v) :=
    Filter.Eventually.of_forall fun v => div_nonneg (sq_nonneg _) (hden v).le
  rw [← ofReal_integral_eq_lintegral_ofReal hint hnn,
    ← integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le Real.pi_pos.le,
    integral_sin_sq_div_add_cos_pi (by rwa [abs_neg])]
  unfold Lam
  congr 1
  rw [neg_sq]
  ring


lemma cs_bound {a b x : ℝ} (hab : a ^ 2 + b ^ 2 ≤ 1) (hx : x ^ 2 ≤ 1) :
    |a| * |x| + |b| * Real.sqrt (1 - x ^ 2) ≤ 1 := by
  have hs : Real.sqrt (1 - x ^ 2) ^ 2 = 1 - x ^ 2 := Real.sq_sqrt (by linarith)
  have hs0 : 0 ≤ Real.sqrt (1 - x ^ 2) := Real.sqrt_nonneg _
  have ha2 : |a| ^ 2 = a ^ 2 := sq_abs a
  have hb2 : |b| ^ 2 = b ^ 2 := sq_abs b
  have hx2 : |x| ^ 2 = x ^ 2 := sq_abs x
  have h1 : (|a| * |x| + |b| * Real.sqrt (1 - x ^ 2)) ^ 2 ≤ 1 := by
    nlinarith [sq_nonneg (|a| * Real.sqrt (1 - x ^ 2) - |b| * |x|)]
  have h0 : 0 ≤ |a| * |x| + |b| * Real.sqrt (1 - x ^ 2) := by positivity
  nlinarith

noncomputable def LHSv (C a b : ℝ) : ℝ≥0∞ :=
  ∫⁻ v in Ioo 0 (2 * Real.pi),
    ENNReal.ofReal (Real.sin v ^ 2 * Lam (C + a * Real.cos v) (b ^ 2 * Real.sin v ^ 2))

noncomputable def LHSx (C a b : ℝ) : ℝ≥0∞ :=
  ∫⁻ x in Ioo (-1) 1,
    ENNReal.ofReal (Real.sqrt (1 - x ^ 2) * Lam (C + a * x) (b ^ 2 * (1 - x ^ 2)))

lemma LHSv_eq (C a b : ℝ) : LHSv C a b = 2 * LHSx C a b := by
  unfold LHSv LHSx
  set g : ℝ → ℝ≥0∞ := fun v =>
    ENNReal.ofReal (Real.sin v ^ 2 * Lam (C + a * Real.cos v) (b ^ 2 * Real.sin v ^ 2)) with hg
  have hpi := Real.pi_pos
  have hsplit : ∫⁻ v in Ioo 0 (2 * Real.pi), g v =
      (∫⁻ v in Ioo 0 Real.pi, g v) + ∫⁻ v in Ioo Real.pi (2 * Real.pi), g v := by
    calc ∫⁻ v in Ioo 0 (2 * Real.pi), g v
        = ∫⁻ v in Ioo 0 Real.pi ∪ Ico Real.pi (2 * Real.pi), g v := by
          rw [Set.Ioo_union_Ico_eq_Ioo hpi (by linarith : Real.pi ≤ 2 * Real.pi)]
      _ = (∫⁻ v in Ioo 0 Real.pi, g v) + ∫⁻ v in Ico Real.pi (2 * Real.pi), g v :=
          lintegral_union measurableSet_Ico
            (Set.disjoint_left.mpr (fun x h1 h2 => lt_irrefl _ (h1.2.trans_le h2.1)))
      _ = (∫⁻ v in Ioo 0 Real.pi, g v) + ∫⁻ v in Ioo Real.pi (2 * Real.pi), g v := by
          congr 1
          exact (setLIntegral_congr Ioo_ae_eq_Ico).symm
  have hrefl : ∫⁻ v in Ioo Real.pi (2 * Real.pi), g v = ∫⁻ v in Ioo 0 Real.pi, g v := by
    have h := lintegral_reflect_subst (2 * Real.pi) 0 Real.pi g
    rw [show 2 * Real.pi - Real.pi = Real.pi by ring, sub_zero] at h
    rw [h]
    refine setLIntegral_congr_fun measurableSet_Ioo (fun v _ => ?_)
    simp only [hg, Real.sin_two_pi_sub, Real.cos_two_pi_sub, neg_sq]
  have hhalf : ∫⁻ v in Ioo 0 Real.pi, g v = ∫⁻ x in Ioo (-1) 1,
      ENNReal.ofReal (Real.sqrt (1 - x ^ 2) * Lam (C + a * x) (b ^ 2 * (1 - x ^ 2))) := by
    rw [lintegral_cos_subst]
    refine setLIntegral_congr_fun measurableSet_Ioo (fun θ hθ => ?_)
    have hs : 0 < Real.sin θ := Real.sin_pos_of_pos_of_lt_pi hθ.1 hθ.2
    have hsq : Real.sqrt (1 - Real.cos θ ^ 2) = Real.sin θ := by
      rw [← Real.sin_sq, Real.sqrt_sq hs.le]
    simp only [hg]
    rw [← ENNReal.ofReal_mul hs.le, hsq, ← Real.sin_sq]
    congr 1
    ring
  rw [hsplit, hrefl, hhalf]
  ring

noncomputable def Qxy (C a b : ℝ) : ℝ≥0∞ :=
  ∫⁻ x in Ioo (-1) 1, ∫⁻ y in Ioo (-1) 1,
    ENNReal.ofReal (Real.sqrt (1 - x ^ 2) *
      (Real.sqrt (1 - y ^ 2) / (C + a * x - b * Real.sqrt (1 - x ^ 2) * y)))

lemma denom_pos {C a b x : ℝ} (hC : 1 < C) (hab : a ^ 2 + b ^ 2 ≤ 1) (hx : x ^ 2 ≤ 1) :
    |b * Real.sqrt (1 - x ^ 2)| < C + a * x := by
  have hcs := cs_bound hab hx
  rw [abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
  have : -(|a| * |x|) ≤ a * x := by rw [← abs_mul]; exact neg_abs_le _
  linarith

lemma LHSx_eq {C a b : ℝ} (hC : 1 < C) (hab : a ^ 2 + b ^ 2 ≤ 1) :
    ENNReal.ofReal Real.pi * LHSx C a b = Qxy C a b := by
  unfold LHSx Qxy
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine setLIntegral_congr_fun measurableSet_Ioo (fun x hx => ?_)
  have hx2 : x ^ 2 ≤ 1 := by nlinarith [hx.1, hx.2]
  have hs0 : 0 ≤ Real.sqrt (1 - x ^ 2) := Real.sqrt_nonneg _
  have hs2 : Real.sqrt (1 - x ^ 2) ^ 2 = 1 - x ^ 2 := Real.sq_sqrt (by linarith)
  have hst := semicircle_stieltjes (denom_pos hC hab hx2)
  have hpt : ∀ y : ℝ, ENNReal.ofReal (Real.sqrt (1 - x ^ 2) *
      (Real.sqrt (1 - y ^ 2) / (C + a * x - b * Real.sqrt (1 - x ^ 2) * y))) =
      ENNReal.ofReal (Real.sqrt (1 - x ^ 2)) *
        ENNReal.ofReal (Real.sqrt (1 - y ^ 2) /
          ((C + a * x) - (b * Real.sqrt (1 - x ^ 2)) * y)) := by
    intro y
    rw [← ENNReal.ofReal_mul hs0]
  simp_rw [hpt]
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, hst,
    ← ENNReal.ofReal_mul Real.pi_pos.le, ← ENNReal.ofReal_mul hs0]
  congr 1
  rw [mul_pow, hs2]
  ring


lemma mem_Ioo_sqrt_iff {u Y : ℝ} (hu : 0 ≤ u) :
    Y ∈ Ioo (-Real.sqrt u) (Real.sqrt u) ↔ Y ^ 2 < u := by
  constructor
  · rintro ⟨h1, h2⟩
    have := sq_lt_sq' h1 h2
    rwa [Real.sq_sqrt hu] at this
  · intro h
    have h' : Y ^ 2 < Real.sqrt u ^ 2 := by rwa [Real.sq_sqrt hu]
    exact abs_lt_of_sq_lt_sq' h' (Real.sqrt_nonneg u)

lemma ofReal_sqrt_eq_lintegral {y : ℝ} (_hy : y ^ 2 ≤ 1) :
    ENNReal.ofReal (Real.sqrt (1 - y ^ 2)) =
      ∫⁻ s in Ioo 0 1, (if s ^ 2 + y ^ 2 < 1 then (1 : ℝ≥0∞) else 0) := by
  have hr1 : Real.sqrt (1 - y ^ 2) ≤ 1 := by
    rw [Real.sqrt_le_one]; nlinarith
  have hpt : ∀ s ∈ Ioo (0 : ℝ) 1, (if s ^ 2 + y ^ 2 < 1 then (1 : ℝ≥0∞) else 0) =
      (Ioo 0 (Real.sqrt (1 - y ^ 2))).indicator 1 s := by
    intro s hs
    rw [Set.indicator_apply]
    have hiff : s ^ 2 + y ^ 2 < 1 ↔ s ∈ Ioo 0 (Real.sqrt (1 - y ^ 2)) := by
      constructor
      · intro h
        exact ⟨hs.1, (Real.lt_sqrt hs.1.le).mpr (by linarith)⟩
      · intro h
        have := (Real.lt_sqrt hs.1.le).mp h.2
        linarith
    by_cases h : s ^ 2 + y ^ 2 < 1
    · rw [if_pos h, if_pos (hiff.mp h)]; rfl
    · rw [if_neg h, if_neg (fun h' => h (hiff.mpr h'))]
  rw [setLIntegral_congr_fun measurableSet_Ioo hpt, lintegral_indicator_one measurableSet_Ioo,
    Measure.restrict_apply measurableSet_Ioo]
  rw [Set.inter_eq_left.mpr (Ioo_subset_Ioo le_rfl hr1), Real.volume_Ioo, sub_zero]

noncomputable def Kf (C α β x Y : ℝ) : ℝ≥0∞ :=
  if x ^ 2 + Y ^ 2 < 1 then ENNReal.ofReal (1 / (C + α * x - β * Y)) else 0

lemma inner_y_eq {C a b x : ℝ} (hx : x ^ 2 < 1) :
    ∫⁻ y in Ioo (-1) 1, ENNReal.ofReal (Real.sqrt (1 - x ^ 2) *
      (Real.sqrt (1 - y ^ 2) / (C + a * x - b * Real.sqrt (1 - x ^ 2) * y))) =
    ∫⁻ s in Ioo 0 1, ENNReal.ofReal (Real.sqrt (1 - s ^ 2)) *
      ∫⁻ Y, Kf C a (b * Real.sqrt (1 - s ^ 2)) x Y := by
  have hρ0 : 0 < Real.sqrt (1 - x ^ 2) := Real.sqrt_pos.mpr (by linarith)
  set ρ := Real.sqrt (1 - x ^ 2) with hρ
  set f : ℝ → ℝ≥0∞ := fun y => ENNReal.ofReal (ρ / (C + a * x - b * ρ * y)) with hf
  have step1 : ∀ y ∈ Ioo (-1 : ℝ) 1,
      ENNReal.ofReal (ρ * (Real.sqrt (1 - y ^ 2) / (C + a * x - b * ρ * y))) =
      ∫⁻ s in Ioo 0 1, (if s ^ 2 + y ^ 2 < 1 then f y else 0) := by
    intro y hy
    have hy2 : y ^ 2 ≤ 1 := by nlinarith [hy.1, hy.2]
    have hmul : ∀ s : ℝ, (if s ^ 2 + y ^ 2 < 1 then f y else 0) =
        (if s ^ 2 + y ^ 2 < 1 then (1 : ℝ≥0∞) else 0) * f y := by
      intro s; split_ifs <;> simp
    simp_rw [hmul]
    rw [lintegral_mul_const' _ _ ENNReal.ofReal_ne_top, ← ofReal_sqrt_eq_lintegral hy2,
      ← ENNReal.ofReal_mul (Real.sqrt_nonneg _)]
    congr 1
    ring
  rw [setLIntegral_congr_fun measurableSet_Ioo step1]
  rw [lintegral_lintegral_swap]
  swap
  · apply Measurable.aemeasurable
    exact Measurable.ite (measurableSet_lt (by fun_prop) (by fun_prop)) (by fun_prop)
      measurable_const
  refine setLIntegral_congr_fun measurableSet_Ioo (fun s hs => ?_)
  have hs2 : 0 ≤ 1 - s ^ 2 := by nlinarith [hs.1, hs.2]
  have hr0 : 0 < Real.sqrt (1 - s ^ 2) := Real.sqrt_pos.mpr (by nlinarith [hs.1, hs.2])
  set r := Real.sqrt (1 - s ^ 2) with hr
  have hr1 : r ≤ 1 := by rw [hr, Real.sqrt_le_one]; nlinarith [sq_nonneg s]
  have hA : ∫⁻ y in Ioo (-1) 1, (if s ^ 2 + y ^ 2 < 1 then f y else 0) =
      ∫⁻ y in Ioo (-r) r, f y := by
    have hpt : ∀ y ∈ Ioo (-1 : ℝ) 1, (if s ^ 2 + y ^ 2 < 1 then f y else 0) =
        (Ioo (-r) r).indicator f y := by
      intro y _
      rw [Set.indicator_apply]
      have hiff : s ^ 2 + y ^ 2 < 1 ↔ y ∈ Ioo (-r) r := by
        rw [hr, mem_Ioo_sqrt_iff hs2]; constructor <;> intro h <;> linarith
      by_cases h : s ^ 2 + y ^ 2 < 1
      · rw [if_pos h, if_pos (hiff.mp h)]
      · rw [if_neg h, if_neg (fun h' => h (hiff.mpr h'))]
    rw [setLIntegral_congr_fun measurableSet_Ioo hpt, setLIntegral_indicator measurableSet_Ioo,
      Set.inter_eq_left.mpr (Ioo_subset_Ioo (by linarith) hr1)]
  have hB : ∫⁻ y in Ioo (-r) r, f y =
      ENNReal.ofReal r * ∫⁻ Y in Ioo (-ρ) ρ, ENNReal.ofReal (1 / (C + a * x - (b * r) * Y)) := by
    have hl : 0 < r / ρ := div_pos hr0 hρ0
    have hI : Ioo (-r) r = Ioo ((r / ρ) * (-ρ)) ((r / ρ) * ρ) := by
      congr 1 <;> field_simp
    rw [hI, lintegral_scale_subst hl, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
      ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine setLIntegral_congr_fun measurableSet_Ioo (fun Y _ => ?_)
    rw [hf]
    simp only
    rw [← ENNReal.ofReal_mul hl.le, ← ENNReal.ofReal_mul hr0.le]
    congr 1
    have h1 : b * ρ * (r / ρ * Y) = b * r * Y := by field_simp
    rw [h1]
    field_simp
  have hC : ∫⁻ Y in Ioo (-ρ) ρ, ENNReal.ofReal (1 / (C + a * x - (b * r) * Y)) =
      ∫⁻ Y, Kf C a (b * r) x Y := by
    rw [← lintegral_indicator measurableSet_Ioo]
    congr 1
    ext Y
    unfold Kf
    rw [Set.indicator_apply]
    have hx2 : 0 ≤ 1 - x ^ 2 := by linarith
    have hiff : x ^ 2 + Y ^ 2 < 1 ↔ Y ∈ Ioo (-ρ) ρ := by
      rw [hρ, mem_Ioo_sqrt_iff hx2]; constructor <;> intro h <;> linarith
    by_cases h : x ^ 2 + Y ^ 2 < 1
    · rw [if_pos h, if_pos (hiff.mp h)]
    · rw [if_neg h, if_neg (fun h' => h (hiff.mpr h'))]
  rw [hA, hB, hC]

noncomputable def Dk (C α β : ℝ) : ℝ≥0∞ := ∫⁻ x, ∫⁻ Y, Kf C α β x Y

lemma Qxy_eq {C a b : ℝ} :
    Qxy C a b = ∫⁻ s in Ioo 0 1,
      ENNReal.ofReal (Real.sqrt (1 - s ^ 2)) * Dk C a (b * Real.sqrt (1 - s ^ 2)) := by
  unfold Qxy
  rw [setLIntegral_congr_fun measurableSet_Ioo
    (fun x hx => inner_y_eq (C := C) (a := a) (b := b) (by nlinarith [hx.1, hx.2]))]
  have hzero : ∀ x : ℝ, x ∉ Ioo (-1 : ℝ) 1 → ∀ s Y : ℝ,
      Kf C a (b * Real.sqrt (1 - s ^ 2)) x Y = 0 := by
    intro x hx s Y
    unfold Kf
    have hx1 : 1 ≤ x ^ 2 := by
      by_contra hcon
      push_neg at hcon
      exact hx ⟨by nlinarith, by nlinarith⟩
    rw [if_neg (by nlinarith [sq_nonneg Y])]
  rw [setLIntegral_eq_of_support_subset]
  swap
  · intro x hx
    by_contra hcon
    apply hx
    simp only
    have : ∀ s, ENNReal.ofReal (Real.sqrt (1 - s ^ 2)) *
        ∫⁻ Y, Kf C a (b * Real.sqrt (1 - s ^ 2)) x Y = 0 := by
      intro s
      simp [hzero x hcon s]
    simp [this]
  rw [lintegral_lintegral_swap]
  swap
  · apply Measurable.aemeasurable
    apply Measurable.mul (by fun_prop)
    have hK : Measurable (fun q : (ℝ × ℝ) × ℝ =>
        Kf C a (b * Real.sqrt (1 - q.1.2 ^ 2)) q.1.1 q.2) := by
      unfold Kf
      exact Measurable.ite (measurableSet_lt (by fun_prop) (by fun_prop)) (by fun_prop)
        measurable_const
    exact hK.lintegral_prod_right'
  refine setLIntegral_congr_fun measurableSet_Ioo (fun s _ => ?_)
  unfold Dk
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]


noncomputable def Dball (C : ℝ) (ω : ℂ) : ℝ≥0∞ :=
  ∫⁻ p : ℂ, if ‖p‖ < 1 then ENNReal.ofReal (1 / (C + (ω * p).re)) else 0

lemma Dk_eq (C α β : ℝ) : Dk C α β = Dball C ⟨α, β⟩ := by
  have hmeas : Measurable (fun q : ℝ × ℝ => Kf C α β q.1 q.2) := by
    unfold Kf
    exact Measurable.ite (measurableSet_lt (by fun_prop) (by fun_prop)) (by fun_prop)
      measurable_const
  have h1 : Dk C α β = ∫⁻ q : ℝ × ℝ, Kf C α β q.1 q.2 := by
    unfold Dk
    rw [Measure.volume_eq_prod, lintegral_prod _ hmeas.aemeasurable]
  have h2 : ∫⁻ q : ℝ × ℝ, Kf C α β q.1 q.2 = ∫⁻ p : ℂ, Kf C α β p.re p.im :=
    (Complex.volume_preserving_equiv_real_prod.lintegral_comp_emb
      Complex.measurableEquivRealProd.measurableEmbedding (fun q => Kf C α β q.1 q.2)).symm
  rw [h1, h2]
  unfold Dball Kf
  congr 1
  ext p
  have hn : ‖p‖ < 1 ↔ p.re ^ 2 + p.im ^ 2 < 1 := by
    have h := Complex.sq_norm p
    rw [Complex.normSq_apply] at h
    constructor
    · intro hp
      have : ‖p‖ ^ 2 < 1 := by
        have h0 := norm_nonneg p
        nlinarith
      nlinarith
    · intro hp
      have h0 := norm_nonneg p
      by_contra hcon
      push_neg at hcon
      nlinarith
  have hre : ((⟨α, β⟩ : ℂ) * p).re = α * p.re - β * p.im := by
    simp [Complex.mul_re]
  by_cases h : p.re ^ 2 + p.im ^ 2 < 1
  · rw [if_pos h, if_pos (hn.mpr h), hre]
    congr 2
    ring
  · rw [if_neg h, if_neg (fun h' => h (hn.mp h'))]

lemma lintegral_rot (c : ℂ) (hc : ‖c‖ = 1) (g : ℂ → ℝ≥0∞) :
    ∫⁻ p, g (c * p) = ∫⁻ p, g p := by
  have hc0 : c ≠ 0 := by
    intro h; rw [h, norm_zero] at hc; exact zero_ne_one hc
  have hT_img : (fun w => c * w) '' Set.univ = Set.univ := by
    ext z
    simp only [Set.mem_image, Set.mem_univ, true_and, iff_true]
    exact ⟨c⁻¹ * z, by rw [← mul_assoc, mul_inv_cancel₀ hc0, one_mul]⟩
  have hT_inj : Set.InjOn (fun w => c * w) Set.univ :=
    fun x _ y _ h => mul_left_cancel₀ hc0 h
  have hT_deriv : ∀ w ∈ (Set.univ : Set ℂ), HasFDerivWithinAt (fun w => c * w)
      ((c • ContinuousLinearMap.id ℂ ℂ).restrictScalars ℝ) Set.univ w := by
    intro w _
    have hd : HasDerivAt (fun w => c * w) c w := by
      simpa using (hasDerivAt_id w).const_mul c
    exact (hasFDerivAt_of_hasDerivAt_complex hd).hasFDerivWithinAt
  have hcov := lintegral_image_eq_lintegral_abs_det_fderiv_mul (μ := (volume : Measure ℂ))
    MeasurableSet.univ hT_deriv hT_inj g
  rw [hT_img, Measure.restrict_univ] at hcov
  rw [hcov, det_complex_smul, hc]
  simp

lemma Dball_rot (C : ℝ) (ω c : ℂ) (hc : ‖c‖ = 1) : Dball C (ω * c) = Dball C ω := by
  unfold Dball
  have h := lintegral_rot c hc (fun p : ℂ =>
    if ‖p‖ < 1 then ENNReal.ofReal (1 / (C + (ω * p).re)) else 0)
  rw [← h]
  refine lintegral_congr (fun p => ?_)
  simp only [norm_mul, hc, one_mul, mul_assoc]

lemma Dball_norm (C : ℝ) (ω : ℂ) : Dball C ω = Dball C (‖ω‖ : ℂ) := by
  by_cases hω : ω = 0
  · subst hω; simp
  · have hn : 0 < ‖ω‖ := norm_pos_iff.mpr hω
    have hc : ‖(starRingEnd ℂ ω) / (‖ω‖ : ℂ)‖ = 1 := by
      rw [norm_div, Complex.norm_conj, Complex.norm_real, Real.norm_of_nonneg hn.le,
        div_self hn.ne']
    have hmul : ω * ((starRingEnd ℂ ω) / (‖ω‖ : ℂ)) = (‖ω‖ : ℂ) := by
      rw [mul_div_assoc', Complex.mul_conj, Complex.normSq_eq_norm_sq]
      have : (‖ω‖ : ℂ) ≠ 0 := by exact_mod_cast hn.ne'
      field_simp
      push_cast
      ring
    rw [← Dball_rot C ω _ hc, hmul]

lemma Dball_neg (C : ℝ) (ω : ℂ) : Dball C (-ω) = Dball C ω := by
  have h := Dball_rot C ω (-1) (by simp)
  rwa [mul_neg_one] at h

lemma Dball_meas (C : ℝ) (ω : ℂ) : Measurable (fun p : ℂ =>
    if ‖p‖ < 1 then ENNReal.ofReal (1 / (C + (ω * p).re)) else 0) :=
  Measurable.ite (measurableSet_lt (by fun_prop) measurable_const) (by fun_prop) measurable_const

lemma Dball_sym {C ρ : ℝ} (hC : 1 < C) (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1) :
    Dball C (ρ : ℂ) + Dball C (ρ : ℂ) = ∫⁻ p : ℂ,
      if ‖p‖ < 1 then ENNReal.ofReal (2 * C / (C ^ 2 - ρ ^ 2 * p.re ^ 2)) else 0 := by
  nth_rewrite 2 [← Dball_neg]
  unfold Dball
  rw [← lintegral_add_left (Dball_meas C _)]
  congr 1
  ext p
  by_cases h : ‖p‖ < 1
  · rw [if_pos h, if_pos h, if_pos h]
    have hre : |p.re| < 1 := lt_of_le_of_lt (Complex.abs_re_le_norm p) h
    have hb : |ρ * p.re| < 1 := by
      rw [abs_mul, abs_of_nonneg hρ0]
      nlinarith [abs_nonneg p.re]
    have h1 : 0 < C + ρ * p.re := by linarith [neg_abs_le (ρ * p.re)]
    have h2 : 0 < C - ρ * p.re := by linarith [le_abs_self (ρ * p.re)]
    have e1 : ((ρ : ℂ) * p).re = ρ * p.re := by simp
    have e2 : (-(ρ : ℂ) * p).re = -(ρ * p.re) := by simp
    rw [e1, e2, ← ENNReal.ofReal_add (by positivity) (by positivity)]
    congr 1
    have hpos : 0 < C ^ 2 - ρ ^ 2 * p.re ^ 2 := by
      have : C ^ 2 - ρ ^ 2 * p.re ^ 2 = (C + ρ * p.re) * (C - ρ * p.re) := by ring
      rw [this]; exact mul_pos h1 h2
    have h2' : 0 < C + -(ρ * p.re) := by linarith
    rw [div_add_div _ _ h1.ne' h2'.ne', div_eq_div_iff (mul_pos h1 h2').ne' hpos.ne']
    ring
  · rw [if_neg h, if_neg h, if_neg h, add_zero]

lemma Dball_mono_real {C ρ ρ' : ℝ} (hC : 1 < C) (hρ0 : 0 ≤ ρ) (h : ρ ≤ ρ') (h1 : ρ' ≤ 1) :
    Dball C (ρ : ℂ) ≤ Dball C (ρ' : ℂ) := by
  have key : Dball C (ρ : ℂ) + Dball C (ρ : ℂ) ≤ Dball C (ρ' : ℂ) + Dball C (ρ' : ℂ) := by
    rw [Dball_sym hC hρ0 (h.trans h1), Dball_sym hC (hρ0.trans h) h1]
    apply lintegral_mono
    intro p
    dsimp only
    by_cases hp : ‖p‖ < 1
    · rw [if_pos hp, if_pos hp]
      apply ENNReal.ofReal_le_ofReal
      have hre : |p.re| < 1 := lt_of_le_of_lt (Complex.abs_re_le_norm p) hp
      have hx2 : p.re ^ 2 < 1 := by
        have := sq_abs p.re; nlinarith [abs_nonneg p.re]
      have hρ2 : ρ ^ 2 ≤ ρ' ^ 2 := pow_le_pow_left₀ hρ0 h 2
      have hρ'2 : ρ' ^ 2 ≤ 1 := by nlinarith
      have hpos : 0 < C ^ 2 - ρ' ^ 2 * p.re ^ 2 := by
        nlinarith [sq_nonneg p.re, mul_le_mul hρ'2 hx2.le (sq_nonneg _) zero_le_one]
      apply div_le_div_of_nonneg_left (by linarith) hpos
      nlinarith [mul_le_mul_of_nonneg_right hρ2 (sq_nonneg p.re)]
    · rw [if_neg hp, if_neg hp]
  have h2 : (2 : ℝ≥0∞) * Dball C (ρ : ℂ) ≤ 2 * Dball C (ρ' : ℂ) := by
    rw [two_mul, two_mul]; exact key
  exact (ENNReal.mul_le_mul_iff_right two_ne_zero ENNReal.ofNat_ne_top).mp h2

lemma Dball_mono {C : ℝ} (hC : 1 < C) {ω ω' : ℂ} (h : ‖ω‖ ≤ ‖ω'‖) (h1 : ‖ω'‖ ≤ 1) :
    Dball C ω ≤ Dball C ω' := by
  rw [Dball_norm C ω, Dball_norm C ω']
  exact Dball_mono_real hC (norm_nonneg _) h h1

lemma LHSv_formula {C a b : ℝ} (hC : 1 < C) (hab : a ^ 2 + b ^ 2 ≤ 1) :
    ENNReal.ofReal Real.pi * LHSv C a b = 2 * ∫⁻ s in Ioo 0 1,
      ENNReal.ofReal (Real.sqrt (1 - s ^ 2)) * Dball C ⟨a, b * Real.sqrt (1 - s ^ 2)⟩ := by
  rw [LHSv_eq, mul_left_comm, LHSx_eq hC hab, Qxy_eq]
  simp_rw [Dk_eq]

lemma normsq_mk (x y : ℝ) : ‖(⟨x, y⟩ : ℂ)‖ ^ 2 = x ^ 2 + y ^ 2 := by
  rw [Complex.sq_norm, Complex.normSq_mk]; ring

theorem main_comparison {C a b : ℝ} (hC : 1 < C) (hab : a ^ 2 + b ^ 2 = 1) :
    LHSv C 0 1 ≤ LHSv C a b := by
  have h1 := LHSv_formula hC (a := 0) (b := 1) (by norm_num)
  have h2 := LHSv_formula hC hab.le
  have hle : ENNReal.ofReal Real.pi * LHSv C 0 1 ≤ ENNReal.ofReal Real.pi * LHSv C a b := by
    rw [h1, h2]
    refine mul_le_mul' le_rfl (setLIntegral_mono' measurableSet_Ioo (fun s hs => ?_))
    refine mul_le_mul' le_rfl ?_
    apply Dball_mono hC
    · have hs2 : 0 ≤ 1 - s ^ 2 := by nlinarith [hs.1, hs.2]
      have hsq := Real.sq_sqrt hs2
      have hb2 : b ^ 2 ≤ 1 := by nlinarith [sq_nonneg a]
      rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), normsq_mk, normsq_mk]
      rw [mul_pow, hsq]
      nlinarith [sq_nonneg a, sq_nonneg s, mul_le_mul_of_nonneg_right hb2 (sq_nonneg s)]
    · have hs2 : 0 ≤ 1 - s ^ 2 := by nlinarith [hs.1, hs.2]
      have hsq := Real.sq_sqrt hs2
      rw [← sq_le_one_iff₀ (norm_nonneg _), normsq_mk, mul_pow, hsq]
      nlinarith [sq_nonneg a, sq_nonneg b, sq_nonneg s, mul_nonneg (sq_nonneg b) (sq_nonneg s)]
  exact (ENNReal.mul_le_mul_iff_right (by simp [Real.pi_pos]) ENNReal.ofReal_ne_top).mp hle

end Erdos114H3A

namespace Erdos114H2Proof

open MeasureTheory Set
open scoped ENNReal

def PairBound : Prop :=
  ∀ (α β : ℝ), 0 ≤ α → 0 ≤ β → ∀ p q : ℂ,
    ENNReal.ofReal (Real.pi * (913 / 500) * (α * β / (α + β)) * ‖p - q‖) ≤
      ∫⁻ z : ℂ, ENNReal.ofReal (α * ‖(z - p)⁻¹‖ + β * ‖(z - q)⁻¹‖ -
        ‖(α : ℂ) * (z - p)⁻¹ + (β : ℂ) * (z - q)⁻¹‖)

private lemma gEll_eq {t u v η σ : ℝ} (ht : 0 < t) (hη : η * (1 + t) = t - 1) (_hσ0 : 0 ≤ σ)
    (hσ : σ ^ 2 * (1 + t) ^ 2 = 4 * t) :
    gEll t u v = 2 * t / (1 + t) *
      (Real.sin v ^ 2 * Erdos114H3A.Lam (Real.cosh u + η * Real.cos v)
        (σ ^ 2 * Real.sin v ^ 2)) := by
  have hsq : (((1 + t) * Real.cosh u + (t - 1) * Real.cos v) / 2) ^ 2 -
      ‖(Phi ((u : ℂ) + (v : ℂ) * Complex.I) - 1) +
        (t : ℂ) * Phi ((u : ℂ) + (v : ℂ) * Complex.I)‖ ^ 2 = t * Real.sin v ^ 2 :=
    elliptic_sq_diff t u v
  have hX0 : 0 ≤ ‖(Phi ((u : ℂ) + (v : ℂ) * Complex.I) - 1) +
        (t : ℂ) * Phi ((u : ℂ) + (v : ℂ) * Complex.I)‖ := norm_nonneg _
  have hdef : gEll t u v = ((1 + t) * Real.cosh u + (t - 1) * Real.cos v) / 2 -
      ‖(Phi ((u : ℂ) + (v : ℂ) * Complex.I) - 1) +
        (t : ℂ) * Phi ((u : ℂ) + (v : ℂ) * Complex.I)‖ := rfl
  rw [hdef]
  set X := ‖(Phi ((u : ℂ) + (v : ℂ) * Complex.I) - 1) +
        (t : ℂ) * Phi ((u : ℂ) + (v : ℂ) * Complex.I)‖ with hX
  set d := Real.cosh u + η * Real.cos v with hd
  have hL : ((1 + t) * Real.cosh u + (t - 1) * Real.cos v) / 2 = (1 + t) / 2 * d := by
    rw [hd, ← hη]; ring
  rw [hL] at hsq ⊢
  have ht' : t = ((1 + t) / 2) ^ 2 * σ ^ 2 := by nlinarith [hσ]
  have hQ : X ^ 2 = ((1 + t) / 2) ^ 2 * (d ^ 2 - σ ^ 2 * Real.sin v ^ 2) := by
    linear_combination (-1 : ℝ) * hsq - Real.sin v ^ 2 * ht'
  have h1t : 0 < (1 + t) / 2 := by linarith
  have hQ0 : 0 ≤ d ^ 2 - σ ^ 2 * Real.sin v ^ 2 := by
    by_contra hneg
    push_neg at hneg
    have : ((1 + t) / 2) ^ 2 * (d ^ 2 - σ ^ 2 * Real.sin v ^ 2) < 0 :=
      mul_neg_of_pos_of_neg (by positivity) hneg
    nlinarith [sq_nonneg X]
  have hXe : X = (1 + t) / 2 * Real.sqrt (d ^ 2 - σ ^ 2 * Real.sin v ^ 2) := by
    rw [← Real.sqrt_sq hX0, hQ, Real.sqrt_mul (by positivity), Real.sqrt_sq h1t.le]
  have hη1 : η < 1 := by nlinarith
  have hη2 : -1 < η := by nlinarith
  have hd0 : 0 < d := by
    have hc1 := Real.cos_le_one v
    have hc2 := Real.neg_one_le_cos v
    have hch := Real.one_le_cosh u
    rw [hd]
    nlinarith [mul_nonneg (sub_nonneg.2 hc1) (sub_nonneg.2 hη1.le),
      mul_nonneg (neg_le_iff_add_nonneg.1 hc2) (neg_lt_iff_pos_add.1 hη2).le]
  rw [hXe]
  unfold Erdos114H3A.Lam
  set q := Real.sqrt (d ^ 2 - σ ^ 2 * Real.sin v ^ 2) with hqdef
  have hq0 : 0 ≤ q := Real.sqrt_nonneg _
  have hq2 : q ^ 2 = d ^ 2 - σ ^ 2 * Real.sin v ^ 2 := Real.sq_sqrt hQ0
  have hD : 0 < d + q := by linarith
  have hrhs : 2 * t / (1 + t) * (Real.sin v ^ 2 * (1 / (d + q))) =
      (2 * t * Real.sin v ^ 2) / ((1 + t) * (d + q)) := by
    field_simp
  rw [hrhs, eq_div_iff (mul_pos (by linarith) hD).ne']
  linear_combination (-(1 + t) ^ 2 / 2) * hq2 + (Real.sin v ^ 2 / 2) * hσ

private lemma inner_gEll_eq {t u η σ : ℝ} (ht : 0 < t) (hη : η * (1 + t) = t - 1)
    (hσ0 : 0 ≤ σ) (hσ : σ ^ 2 * (1 + t) ^ 2 = 4 * t) :
    ∫⁻ v in Set.Ioo (0 : ℝ) (2 * Real.pi), ENNReal.ofReal (gEll t u v) =
      ENNReal.ofReal (2 * t / (1 + t)) * Erdos114H3A.LHSv (Real.cosh u) η σ := by
  unfold Erdos114H3A.LHSv
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_congr (fun v => ?_)
  rw [gEll_eq ht hη hσ0 hσ, ENNReal.ofReal_mul (by positivity)]

private lemma inner_compare {t u : ℝ} (ht : 0 < t) (hu : 0 < u) :
    ENNReal.ofReal (2 * t / (1 + t)) *
        ∫⁻ v in Set.Ioo (0 : ℝ) (2 * Real.pi), ENNReal.ofReal (gEll 1 u v) ≤
      ∫⁻ v in Set.Ioo (0 : ℝ) (2 * Real.pi), ENNReal.ofReal (gEll t u v) := by
  have hcosh : 1 < Real.cosh u := by
    have h1 := Real.one_le_cosh u
    have hsh : 0 < Real.sinh u := Real.sinh_pos_iff.mpr hu
    nlinarith [Real.cosh_sq_sub_sinh_sq u, hsh]
  have h1 := inner_gEll_eq (t := 1) (u := u) (η := 0) (σ := 1) one_pos (by norm_num)
    zero_le_one (by norm_num)
  have hst : 0 ≤ Real.sqrt t := Real.sqrt_nonneg t
  have hst2 : Real.sqrt t ^ 2 = t := Real.sq_sqrt ht.le
  have h1t : 0 < 1 + t := by linarith
  have h2 := inner_gEll_eq (t := t) (u := u) (η := (t - 1) / (1 + t))
    (σ := 2 * Real.sqrt t / (1 + t)) ht (by field_simp) (by positivity)
    (by rw [div_pow, mul_pow, hst2]; field_simp; ring)
  rw [h1, h2]
  norm_num
  refine mul_le_mul' le_rfl (Erdos114H3A.main_comparison hcosh ?_)
  rw [div_pow, div_pow, mul_pow, hst2]
  field_simp
  ring

private lemma E2_sharp {t : ℝ} (ht : 0 < t) :
    ENNReal.ofReal (913 / 500 * (t / (1 + t))) ≤ E2 t 0 1 := by
  refine le_trans ?_ (E2_ge_elliptic ht.le)
  have h1t : 0 < 1 + t := by linarith
  calc ENNReal.ofReal (913 / 500 * (t / (1 + t)))
      = ENNReal.ofReal (2 * t / (1 + t)) * ENNReal.ofReal (913 / 1000) := by
        rw [← ENNReal.ofReal_mul (by positivity)]
        congr 1
        field_simp
        ring
    _ ≤ ENNReal.ofReal (2 * t / (1 + t)) * ((ENNReal.ofReal Real.pi)⁻¹ *
          ∫⁻ u in Set.Ioi (0 : ℝ), ∫⁻ v in Set.Ioo (0 : ℝ) (2 * Real.pi),
            ENNReal.ofReal (gEll 1 u v)) := mul_le_mul' le_rfl elliptic_one_ge
    _ = (ENNReal.ofReal Real.pi)⁻¹ * ∫⁻ u in Set.Ioi (0 : ℝ),
          ENNReal.ofReal (2 * t / (1 + t)) *
            ∫⁻ v in Set.Ioo (0 : ℝ) (2 * Real.pi), ENNReal.ofReal (gEll 1 u v) := by
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
        ring
    _ ≤ (ENNReal.ofReal Real.pi)⁻¹ * ∫⁻ u in Set.Ioi (0 : ℝ),
          ∫⁻ v in Set.Ioo (0 : ℝ) (2 * Real.pi), ENNReal.ofReal (gEll t u v) := by
        refine mul_le_mul' le_rfl (setLIntegral_mono' measurableSet_Ioi (fun u hu => ?_))
        exact inner_compare ht hu

theorem pair_bound : PairBound := by
  intro α β hα hβ p q
  rcases hα.eq_or_lt with h0 | hαpos
  · subst h0; simp
  rcases hβ.eq_or_lt with h0 | hβpos
  · subst h0; simp
  set t := β / α with htdef
  have ht : 0 < t := div_pos hβpos hαpos
  have hpt : ∀ z : ℂ, ENNReal.ofReal (α * ‖(z - p)⁻¹‖ + β * ‖(z - q)⁻¹‖ -
      ‖(α : ℂ) * (z - p)⁻¹ + (β : ℂ) * (z - q)⁻¹‖) =
      ENNReal.ofReal α * ENNReal.ofReal (f2 t p q z) := by
    intro z
    rw [← ENNReal.ofReal_mul hαpos.le]
    congr 1
    unfold f2
    have hc : (α : ℂ) * (z - p)⁻¹ + (β : ℂ) * (z - q)⁻¹ =
        (α : ℂ) * (1 / (z - p) + (t : ℂ) * (1 / (z - q))) := by
      have hα' : (α : ℂ) ≠ 0 := by exact_mod_cast hαpos.ne'
      have hab : (α : ℂ) * ((β : ℂ) / (α : ℂ)) = β := by field_simp
      rw [htdef]
      push_cast
      linear_combination (-(1 / (z - q))) * hab
    rw [hc, norm_mul, Complex.norm_real, Real.norm_of_nonneg hαpos.le, one_div, one_div]
    rw [htdef]
    field_simp
  rw [lintegral_congr hpt, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  have hE : ∫⁻ z, ENNReal.ofReal (f2 t p q z) = ENNReal.ofReal Real.pi * E2 t p q := by
    unfold E2
    rw [← mul_assoc, ENNReal.mul_inv_cancel (by simp [Real.pi_pos]) ENNReal.ofReal_ne_top,
      one_mul]
  rw [hE, E2_scale ht.le]
  calc ENNReal.ofReal (Real.pi * (913 / 500) * (α * β / (α + β)) * ‖p - q‖)
      = ENNReal.ofReal α * (ENNReal.ofReal Real.pi * (ENNReal.ofReal ‖q - p‖ *
          ENNReal.ofReal (913 / 500 * (t / (1 + t))))) := by
        rw [← ENNReal.ofReal_mul (norm_nonneg _), ← ENNReal.ofReal_mul Real.pi_pos.le,
          ← ENNReal.ofReal_mul hαpos.le]
        congr 1
        rw [norm_sub_rev q p, htdef]
        field_simp
    _ ≤ ENNReal.ofReal α * (ENNReal.ofReal Real.pi * (ENNReal.ofReal ‖q - p‖ * E2 t 0 1)) :=
        mul_le_mul' le_rfl (mul_le_mul' le_rfl (mul_le_mul' le_rfl (E2_sharp ht)))

end Erdos114H2Proof



namespace Erdos114H3B
open MeasureTheory
open scoped ENNReal

def PairBound : Prop :=
  ∀ (α β : ℝ), 0 ≤ α → 0 ≤ β → ∀ p q : ℂ,
    ENNReal.ofReal (Real.pi * (913 / 500) * (α * β / (α + β)) * ‖p - q‖) ≤
      ∫⁻ z : ℂ, ENNReal.ofReal (α * ‖(z - p)⁻¹‖ + β * ‖(z - q)⁻¹‖ -
        ‖(α : ℂ) * (z - p)⁻¹ + (β : ℂ) * (z - q)⁻¹‖)

def CentralAbs : Prop :=
  ∀ (m : ℕ) (ξ : Fin m → ℂ), ∑ i, ξ i = 0 →
    ENNReal.ofReal (Real.pi * (913 / 1000) * (433 / 500) * ∑ i, ‖ξ i‖) ≤
      ∫⁻ z : ℂ, ENNReal.ofReal ((∑ j, ‖(z - ξ j)⁻¹‖) - ‖∑ j, (z - ξ j)⁻¹‖)

noncomputable section

/-! Real algebra for the three point base case. -/

lemma tangent (x t P : ℝ) (hx : 0 ≤ x) (ht : 0 ≤ t) (hP : 0 ≤ P) (h : t ≤ x ^ 2 * P) :
    (3 * (433 / 500) / 2) * t - ((433 / 500) ^ 3 / 2) * P ≤ t * x := by
  rcases le_total x (3 * (433 / 500) / 2) with hc | hc
  · have h1 : x ^ 2 * P * (x - 3 * (433 / 500) / 2) ≤ t * (x - 3 * (433 / 500) / 2) :=
      mul_le_mul_of_nonpos_right h (by linarith)
    have h2 : 0 ≤ P * ((x - 433 / 500) ^ 2 * (x + (433 / 500) / 2)) :=
      mul_nonneg hP (mul_nonneg (sq_nonneg _) (by linarith))
    nlinarith [h1, h2]
  · nlinarith [mul_le_mul_of_nonneg_left hc ht]

lemma tri_le (ri aj ak p q R : ℝ) (_hri : 0 ≤ ri) (haj : 0 ≤ aj) (hak : 0 ≤ ak)
    (hp : 0 ≤ p) (hq : 0 ≤ q) (hR' : R ≤ p * q)
    (hc : ri ^ 2 = (aj * p) ^ 2 + (ak * q) ^ 2 + 2 * aj * ak * R) :
    ri ≤ aj * p + ak * q := by
  have hX : 0 ≤ aj * p + ak * q := add_nonneg (mul_nonneg haj hp) (mul_nonneg hak hq)
  have h : ri ^ 2 ≤ (aj * p + ak * q) ^ 2 := by
    nlinarith [mul_le_mul_of_nonneg_left hR' (mul_nonneg haj hak)]
  nlinarith [h, _hri, hX]

def pt (T p q D : ℝ) : ℝ := 2 * (T / (2 * p) * (T / (2 * q)) / (T / (2 * p) + T / (2 * q))) * D

lemma pt_nonneg (T p q D : ℝ) (hT : 0 ≤ T) (hp : 0 ≤ p) (hq : 0 ≤ q) (hD : 0 ≤ D) :
    0 ≤ pt T p q D := by
  unfold pt
  have h1 : 0 ≤ T / (2 * p) := div_nonneg hT (by linarith)
  have h2 : 0 ≤ T / (2 * q) := div_nonneg hT (by linarith)
  exact mul_nonneg (mul_nonneg (by norm_num) (div_nonneg (mul_nonneg h1 h2) (add_nonneg h1 h2))) hD

lemma pair_real (S ri aj ak p q D R : ℝ) (hS : 0 < S) (hri : 0 ≤ ri) (haj : 0 ≤ aj)
    (hak : 0 ≤ ak) (hp : 0 ≤ p) (hq : 0 ≤ q) (hD : 0 ≤ D)
    (hDsq : D ^ 2 = p ^ 2 + q ^ 2 - 2 * R) (hR : -(p * q) ≤ R) (hR' : R ≤ p * q)
    (hc : ri ^ 2 = (aj * p) ^ 2 + (ak * q) ^ 2 + 2 * aj * ak * R)
    (hSdef : S = ri + aj * p + ak * q) :
    (3 * (433 / 500) / 2) * (aj * p + ak * q - ri)
      - ((433 / 500) ^ 3 / 2) * (4 * (aj * p) * (ak * q)) / S
      ≤ pt (aj * p + ak * q - ri) p q D := by
  have hT0 : 0 ≤ aj * p + ak * q - ri := by
    have := tri_le ri aj ak p q R hri haj hak hp hq hR' hc
    linarith
  have hQ : 0 ≤ ((433 / 500 : ℝ) ^ 3 / 2) * (4 * (aj * p) * (ak * q)) / S :=
    div_nonneg (mul_nonneg (by norm_num)
      (mul_nonneg (mul_nonneg (by norm_num) (mul_nonneg haj hp)) (mul_nonneg hak hq))) hS.le
  rcases hT0.eq_or_lt with h0 | hpos
  · have hz : pt (aj * p + ak * q - ri) p q D = 0 := by rw [← h0]; simp [pt]
    rw [hz, ← h0]
    linarith
  · have hlow : (aj * p - ak * q) ^ 2 ≤ ri ^ 2 := by
      nlinarith [mul_le_mul_of_nonneg_left hR (mul_nonneg haj hak)]
    have h1 : ak * q - aj * p ≤ ri := by nlinarith [hlow, hri]
    have h2 : aj * p - ak * q ≤ ri := by nlinarith [hlow, hri]
    have hrj : 0 < aj * p := by linarith
    have hrk : 0 < ak * q := by linarith
    have hp0 : 0 < p := by
      rcases hp.eq_or_lt with h | h
      · rw [← h] at hrj; simp at hrj
      · exact h
    have hq0 : 0 < q := by
      rcases hq.eq_or_lt with h | h
      · rw [← h] at hrk; simp at hrk
      · exact h
    have hpq : 0 < p + q := by linarith
    have hTne : aj * p + ak * q - ri ≠ 0 := hpos.ne'
    have hpne : p ≠ 0 := hp0.ne'
    have hqne : q ≠ 0 := hq0.ne'
    have hpqne : p + q ≠ 0 := hpq.ne'
    have hx : pt (aj * p + ak * q - ri) p q D = (aj * p + ak * q - ri) * (D / (p + q)) := by
      unfold pt
      field_simp
      ring
    rw [hx]
    subst hSdef
    have e : D ^ 2 * (4 * (aj * p) * (ak * q))
        - (aj * p + ak * q - ri) * (ri + aj * p + ak * q) * (p + q) ^ 2
        = 2 * aj * ak * (p - q) ^ 2 * (p * q + R) := by
      linear_combination (4 * aj * ak * p * q) * hDsq + (p + q) ^ 2 * hc
    have e2 : 0 ≤ 2 * aj * ak * (p - q) ^ 2 * (p * q + R) :=
      mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) haj) hak) (sq_nonneg _))
        (by linarith)
    have hxn : 0 ≤ D / (p + q) := div_nonneg hD hpq.le
    have hyp : (aj * p + ak * q - ri) * (ri + aj * p + ak * q)
        ≤ (D / (p + q)) ^ 2 * (4 * (aj * p) * (ak * q)) := by
      rw [div_pow, div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
      linarith
    have ht := tangent (D / (p + q)) ((aj * p + ak * q - ri) * (ri + aj * p + ak * q))
      (4 * (aj * p) * (ak * q)) hxn (mul_nonneg hT0 hS.le)
      (by positivity) hyp
    have hdiv : (3 * (433 / 500) / 2 * (aj * p + ak * q - ri)
        - (aj * p + ak * q - ri) * (D / (p + q))) * (ri + aj * p + ak * q)
        ≤ (433 / 500) ^ 3 / 2 * (4 * (aj * p) * (ak * q)) := by
      linarith
    have := (le_div_iff₀ hS).mpr hdiv
    linarith

lemma three_real (a1 a2 a3 p1 p2 p3 D12 D13 D23 R12 R13 R23 : ℝ)
    (h1 : 0 ≤ a1) (h2 : 0 ≤ a2) (h3 : 0 ≤ a3) (hp1 : 0 ≤ p1) (hp2 : 0 ≤ p2) (hp3 : 0 ≤ p3)
    (hd12 : 0 ≤ D12) (hd13 : 0 ≤ D13) (hd23 : 0 ≤ D23)
    (hD12 : D12 ^ 2 = p1 ^ 2 + p2 ^ 2 - 2 * R12)
    (hD13 : D13 ^ 2 = p1 ^ 2 + p3 ^ 2 - 2 * R13)
    (hD23 : D23 ^ 2 = p2 ^ 2 + p3 ^ 2 - 2 * R23)
    (hR12 : -(p1 * p2) ≤ R12) (hR12' : R12 ≤ p1 * p2)
    (hR13 : -(p1 * p3) ≤ R13) (hR13' : R13 ≤ p1 * p3)
    (hR23 : -(p2 * p3) ≤ R23) (hR23' : R23 ≤ p2 * p3)
    (hc3 : (a3 * p3) ^ 2 = (a1 * p1) ^ 2 + (a2 * p2) ^ 2 + 2 * a1 * a2 * R12)
    (hc2 : (a2 * p2) ^ 2 = (a1 * p1) ^ 2 + (a3 * p3) ^ 2 + 2 * a1 * a3 * R13)
    (hc1 : (a1 * p1) ^ 2 = (a2 * p2) ^ 2 + (a3 * p3) ^ 2 + 2 * a2 * a3 * R23) :
    (433 / 500) * (a1 * p1 + a2 * p2 + a3 * p3) ≤
      pt (a1 * p1 + a2 * p2 - a3 * p3) p1 p2 D12
      + pt (a1 * p1 + a3 * p3 - a2 * p2) p1 p3 D13
      + pt (a2 * p2 + a3 * p3 - a1 * p1) p2 p3 D23 := by
  have r1 : 0 ≤ a1 * p1 := mul_nonneg h1 hp1
  have r2 : 0 ≤ a2 * p2 := mul_nonneg h2 hp2
  have r3 : 0 ≤ a3 * p3 := mul_nonneg h3 hp3
  have t3 := tri_le (a3 * p3) a1 a2 p1 p2 R12 r3 h1 h2 hp1 hp2 hR12' hc3
  have t2 := tri_le (a2 * p2) a1 a3 p1 p3 R13 r2 h1 h3 hp1 hp3 hR13' hc2
  have t1 := tri_le (a1 * p1) a2 a3 p2 p3 R23 r1 h2 h3 hp2 hp3 hR23' hc1
  have n3 := pt_nonneg (a1 * p1 + a2 * p2 - a3 * p3) p1 p2 D12 (by linarith) hp1 hp2 hd12
  have n2 := pt_nonneg (a1 * p1 + a3 * p3 - a2 * p2) p1 p3 D13 (by linarith) hp1 hp3 hd13
  have n1 := pt_nonneg (a2 * p2 + a3 * p3 - a1 * p1) p2 p3 D23 (by linarith) hp2 hp3 hd23
  rcases (add_nonneg (add_nonneg r1 r2) r3).eq_or_lt with hS | hS
  · rw [← hS]; linarith
  · have P3 := pair_real (a1 * p1 + a2 * p2 + a3 * p3) (a3 * p3) a1 a2 p1 p2 D12 R12 hS r3
      h1 h2 hp1 hp2 hd12 hD12 hR12 hR12' hc3 (by ring)
    have P2 := pair_real (a1 * p1 + a2 * p2 + a3 * p3) (a2 * p2) a1 a3 p1 p3 D13 R13 hS r2
      h1 h3 hp1 hp3 hd13 hD13 hR13 hR13' hc2 (by ring)
    have P1 := pair_real (a1 * p1 + a2 * p2 + a3 * p3) (a1 * p1) a2 a3 p2 p3 D23 R23 hS r1
      h2 h3 hp2 hp3 hd23 hD23 hR23 hR23' hc1 (by ring)
    have hσ : ((433 / 500 : ℝ) ^ 3 / 2) * (4 * (a1 * p1) * (a2 * p2)) / (a1 * p1 + a2 * p2 + a3 * p3)
        + ((433 / 500 : ℝ) ^ 3 / 2) * (4 * (a1 * p1) * (a3 * p3)) / (a1 * p1 + a2 * p2 + a3 * p3)
        + ((433 / 500 : ℝ) ^ 3 / 2) * (4 * (a2 * p2) * (a3 * p3)) / (a1 * p1 + a2 * p2 + a3 * p3)
        ≤ (433 / 500) / 2 * (a1 * p1 + a2 * p2 + a3 * p3) := by
      rw [← add_div, ← add_div, div_le_iff₀ hS]
      nlinarith [sq_nonneg (a1 * p1 - a2 * p2), sq_nonneg (a1 * p1 - a3 * p3),
        sq_nonneg (a2 * p2 - a3 * p3), mul_nonneg r1 r2, mul_nonneg r1 r3, mul_nonneg r2 r3]
    linarith

/-! Complex facts. -/

lemma cos_rule (u v w : ℂ) (h : u + v + w = 0) :
    Complex.normSq w = Complex.normSq u + Complex.normSq v + 2 * (u * (starRingEnd ℂ) v).re := by
  have hw : w = -(u + v) := by linear_combination h
  rw [hw, Complex.normSq_neg, Complex.normSq_add]

lemma scaled_re (a b : ℝ) (z1 z2 : ℂ) :
    ((a : ℂ) * z1 * (starRingEnd ℂ) ((b : ℂ) * z2)).re = a * b * (z1 * (starRingEnd ℂ) z2).re := by
  rw [map_mul, Complex.conj_ofReal]
  rw [show (a : ℂ) * z1 * ((b : ℂ) * (starRingEnd ℂ) z2)
      = ((a * b : ℝ) : ℂ) * (z1 * (starRingEnd ℂ) z2) by push_cast; ring, Complex.re_ofReal_mul]

lemma cos_real (a1 a2 a3 : ℝ) (z1 z2 z3 : ℂ)
    (h : (a1 : ℂ) * z1 + (a2 : ℂ) * z2 + (a3 : ℂ) * z3 = 0) :
    (a3 * ‖z3‖) ^ 2 = (a1 * ‖z1‖) ^ 2 + (a2 * ‖z2‖) ^ 2
      + 2 * a1 * a2 * (z1 * (starRingEnd ℂ) z2).re := by
  have := cos_rule _ _ _ h
  rw [scaled_re, Complex.normSq_mul, Complex.normSq_mul, Complex.normSq_mul,
    Complex.normSq_ofReal, Complex.normSq_ofReal, Complex.normSq_ofReal,
    Complex.normSq_eq_norm_sq, Complex.normSq_eq_norm_sq, Complex.normSq_eq_norm_sq] at this
  linear_combination this

lemma re_bound (z1 z2 : ℂ) :
    -(‖z1‖ * ‖z2‖) ≤ (z1 * (starRingEnd ℂ) z2).re ∧ (z1 * (starRingEnd ℂ) z2).re ≤ ‖z1‖ * ‖z2‖ := by
  have h := Complex.abs_re_le_norm (z1 * (starRingEnd ℂ) z2)
  rw [norm_mul, Complex.norm_conj] at h
  exact abs_le.mp h

lemma dist_sq (z1 z2 : ℂ) :
    ‖z1 - z2‖ ^ 2 = ‖z1‖ ^ 2 + ‖z2‖ ^ 2 - 2 * (z1 * (starRingEnd ℂ) z2).re := by
  rw [← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq]
  exact Complex.normSq_sub z1 z2

/-! Weighted energy. -/

def linR {m : ℕ} (w f : Fin m → ℝ) : ℝ := ∑ j, w j * f j

def linC {m : ℕ} (w : Fin m → ℝ) (g : Fin m → ℂ) : ℂ := ∑ j, (w j : ℂ) * g j

def Fw {m : ℕ} (ξ : Fin m → ℂ) (w : Fin m → ℝ) (z : ℂ) : ℝ :=
  linR w (fun j => ‖(z - ξ j)⁻¹‖) - ‖linC w (fun j => (z - ξ j)⁻¹)‖

def Ww {m : ℕ} (ξ : Fin m → ℂ) (w : Fin m → ℝ) : ℝ≥0∞ :=
  ∫⁻ z : ℂ, ENNReal.ofReal (Fw ξ w z)

def Kc : ℝ := Real.pi * (913 / 1000) * (433 / 500)

def Claim {m : ℕ} (ξ : Fin m → ℂ) (w : Fin m → ℝ) : Prop :=
  ENNReal.ofReal (Kc * linR w (fun j => ‖ξ j‖)) ≤ Ww ξ w

def supp {m : ℕ} (w : Fin m → ℝ) : Finset (Fin m) := Finset.univ.filter (fun j => w j ≠ 0)

variable {m : ℕ}

lemma mem_supp {w : Fin m → ℝ} {j : Fin m} : j ∈ supp w ↔ w j ≠ 0 := by
  simp [supp]

lemma linR_comb (a b f : Fin m → ℝ) (l μ : ℝ) :
    linR (fun j => l * a j + μ * b j) f = l * linR a f + μ * linR b f := by
  simp only [linR, Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun j _ => by ring

lemma linC_comb (a b : Fin m → ℝ) (g : Fin m → ℂ) (l μ : ℝ) :
    linC (fun j => l * a j + μ * b j) g = (l : ℂ) * linC a g + (μ : ℂ) * linC b g := by
  simp only [linC, Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun j _ => by push_cast; ring

lemma linR_add (a b f : Fin m → ℝ) : linR (a + b) f = linR a f + linR b f := by
  simp only [linR, Pi.add_apply, add_mul, Finset.sum_add_distrib]

lemma linC_add (a b : Fin m → ℝ) (g : Fin m → ℂ) : linC (a + b) g = linC a g + linC b g := by
  simp only [linC, Pi.add_apply, Complex.ofReal_add, add_mul, Finset.sum_add_distrib]

lemma linR_single (j : Fin m) (α : ℝ) (f : Fin m → ℝ) : linR (Pi.single j α) f = α * f j := by
  unfold linR
  rw [Finset.sum_eq_single j]
  · simp
  · intro b _ hb
    simp [hb]
  · intro h
    exact absurd (Finset.mem_univ j) h

lemma linC_single (j : Fin m) (α : ℝ) (g : Fin m → ℂ) : linC (Pi.single j α) g = α * g j := by
  unfold linC
  rw [Finset.sum_eq_single j]
  · simp
  · intro b _ hb
    simp [hb]
  · intro h
    exact absurd (Finset.mem_univ j) h

lemma linC_eq {w w' c : Fin m → ℝ} {ε : ℝ} (h : ∀ j, w' j = w j + ε * c j) (g : Fin m → ℂ) :
    linC w' g = linC w g + (ε : ℂ) * linC c g := by
  simp only [linC, Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun j _ => by rw [h j]; push_cast; ring

lemma linR_nonneg {w f : Fin m → ℝ} (hw : ∀ j, 0 ≤ w j) (hf : ∀ j, 0 ≤ f j) : 0 ≤ linR w f :=
  Finset.sum_nonneg fun j _ => mul_nonneg (hw j) (hf j)

lemma norm_linC_le {w : Fin m → ℝ} (hw : ∀ j, 0 ≤ w j) (g : Fin m → ℂ) :
    ‖linC w g‖ ≤ linR w (fun j => ‖g j‖) := by
  unfold linC linR
  refine (norm_sum_le _ _).trans (le_of_eq (Finset.sum_congr rfl fun j _ => ?_))
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hw j)]

lemma Fw_nonneg (ξ : Fin m → ℂ) {w : Fin m → ℝ} (hw : ∀ j, 0 ≤ w j) (z : ℂ) :
    0 ≤ Fw ξ w z :=
  sub_nonneg.2 (norm_linC_le hw _)

lemma Fw_concave (ξ : Fin m → ℂ) {l μ : ℝ} (hl : 0 ≤ l) (hμ : 0 ≤ μ) (a b : Fin m → ℝ) (z : ℂ) :
    l * Fw ξ a z + μ * Fw ξ b z ≤ Fw ξ (fun j => l * a j + μ * b j) z := by
  unfold Fw
  rw [linR_comb, linC_comb]
  have h1 : ‖(l : ℂ) * linC a (fun j => (z - ξ j)⁻¹) + (μ : ℂ) * linC b (fun j => (z - ξ j)⁻¹)‖
      ≤ l * ‖linC a (fun j => (z - ξ j)⁻¹)‖ + μ * ‖linC b (fun j => (z - ξ j)⁻¹)‖ := by
    refine (norm_add_le _ _).trans (le_of_eq ?_)
    rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_of_nonneg hl,
      Real.norm_of_nonneg hμ]
  linarith

lemma Ww_concave (ξ : Fin m → ℂ) {l μ : ℝ} (hl : 0 ≤ l) (hμ : 0 ≤ μ) {a b w : Fin m → ℝ}
    (ha : ∀ j, 0 ≤ a j) (hb : ∀ j, 0 ≤ b j) (hw : ∀ j, w j = l * a j + μ * b j) :
    ENNReal.ofReal l * Ww ξ a + ENNReal.ofReal μ * Ww ξ b ≤ Ww ξ w := by
  have hw' : w = fun j => l * a j + μ * b j := funext hw
  subst hw'
  unfold Ww
  calc ENNReal.ofReal l * (∫⁻ z, ENNReal.ofReal (Fw ξ a z))
        + ENNReal.ofReal μ * (∫⁻ z, ENNReal.ofReal (Fw ξ b z))
      ≤ (∫⁻ z, ENNReal.ofReal l * ENNReal.ofReal (Fw ξ a z))
        + ∫⁻ z, ENNReal.ofReal μ * ENNReal.ofReal (Fw ξ b z) :=
        add_le_add (lintegral_const_mul_le _ _) (lintegral_const_mul_le _ _)
    _ ≤ ∫⁻ z, (ENNReal.ofReal l * ENNReal.ofReal (Fw ξ a z)
        + ENNReal.ofReal μ * ENNReal.ofReal (Fw ξ b z)) := le_lintegral_add _ _
    _ ≤ _ := by
      refine lintegral_mono fun z => ?_
      rw [← ENNReal.ofReal_mul hl, ← ENNReal.ofReal_mul hμ,
        ← ENNReal.ofReal_add (mul_nonneg hl (Fw_nonneg ξ ha z)) (mul_nonneg hμ (Fw_nonneg ξ hb z))]
      exact ENNReal.ofReal_le_ofReal (Fw_concave ξ hl hμ a b z)

lemma Ww_superadd (ξ : Fin m → ℂ) {a b : Fin m → ℝ} (ha : ∀ j, 0 ≤ a j) (hb : ∀ j, 0 ≤ b j) :
    Ww ξ a + Ww ξ b ≤ Ww ξ (a + b) := by
  have h := Ww_concave ξ zero_le_one zero_le_one ha hb (w := a + b)
    (fun j => by simp)
  simpa using h

lemma nn_add {a b : Fin m → ℝ} (ha : ∀ j, 0 ≤ a j) (hb : ∀ j, 0 ≤ b j) : ∀ j, 0 ≤ (a + b) j :=
  fun j => by simp only [Pi.add_apply]; exact add_nonneg (ha j) (hb j)

lemma single_nn (i : Fin m) {α : ℝ} (h : 0 ≤ α) : ∀ j, 0 ≤ (Pi.single i α : Fin m → ℝ) j := by
  intro j
  by_cases hj : j = i
  · subst hj; simp [h]
  · simp [hj]

lemma Ww_pair (ξ : Fin m → ℂ) (j k : Fin m) (α β : ℝ) :
    Ww ξ (Pi.single j α + Pi.single k β) = ∫⁻ z : ℂ, ENNReal.ofReal (α * ‖(z - ξ j)⁻¹‖
      + β * ‖(z - ξ k)⁻¹‖ - ‖(α : ℂ) * (z - ξ j)⁻¹ + (β : ℂ) * (z - ξ k)⁻¹‖) := by
  unfold Ww Fw
  simp only [linR_add, linC_add, linR_single, linC_single]

lemma pairle (hp : PairBound) (ξ : Fin m → ℂ) (j k : Fin m) {α β : ℝ} (hα : 0 ≤ α) (hβ : 0 ≤ β) :
    ENNReal.ofReal (Real.pi * (913 / 500) * (α * β / (α + β)) * ‖ξ j - ξ k‖)
      ≤ Ww ξ (Pi.single j α + Pi.single k β) :=
  (hp α β hα hβ (ξ j) (ξ k)).trans (Ww_pair ξ j k α β).ge

lemma X_nonneg (D : ℝ) (hD : 0 ≤ D) {α β : ℝ} (hα : 0 ≤ α) (hβ : 0 ≤ β) :
    0 ≤ Real.pi * (913 / 500) * (α * β / (α + β)) * D :=
  mul_nonneg (mul_nonneg (by positivity) (div_nonneg (mul_nonneg hα hβ) (add_nonneg hα hβ))) hD

lemma three_measure (hp : PairBound) (ξ : Fin m → ℂ) (i1 i2 i3 : Fin m) (a1 a2 a3 : ℝ)
    (α12 β12 α13 β13 α23 β23 : ℝ) (h12 : 0 ≤ α12) (k12 : 0 ≤ β12) (h13 : 0 ≤ α13)
    (k13 : 0 ≤ β13) (h23 : 0 ≤ α23) (k23 : 0 ≤ β23)
    (hm1 : α12 + α13 ≤ a1) (hm2 : β12 + α23 ≤ a2) (hm3 : β13 + β23 ≤ a3) :
    ENNReal.ofReal (Real.pi * (913 / 500) * (α12 * β12 / (α12 + β12)) * ‖ξ i1 - ξ i2‖
      + Real.pi * (913 / 500) * (α13 * β13 / (α13 + β13)) * ‖ξ i1 - ξ i3‖
      + Real.pi * (913 / 500) * (α23 * β23 / (α23 + β23)) * ‖ξ i2 - ξ i3‖)
      ≤ Ww ξ (Pi.single i1 a1 + Pi.single i2 a2 + Pi.single i3 a3) := by
  have hw : (Pi.single i1 a1 + Pi.single i2 a2 + Pi.single i3 a3 : Fin m → ℝ) =
      (((Pi.single i1 α12 + Pi.single i2 β12) + (Pi.single i1 α13 + Pi.single i3 β13))
        + (Pi.single i2 α23 + Pi.single i3 β23))
      + (Pi.single i1 (a1 - (α12 + α13)) + Pi.single i2 (a2 - (β12 + α23))
        + Pi.single i3 (a3 - (β13 + β23))) := by
    simp only [Pi.single_sub, Pi.single_add]
    abel
  rw [hw, ENNReal.ofReal_add (add_nonneg (X_nonneg _ (norm_nonneg _) h12 k12)
      (X_nonneg _ (norm_nonneg _) h13 k13)) (X_nonneg _ (norm_nonneg _) h23 k23),
    ENNReal.ofReal_add (X_nonneg _ (norm_nonneg _) h12 k12) (X_nonneg _ (norm_nonneg _) h13 k13)]
  have n12 := nn_add (single_nn (m := m) i1 h12) (single_nn i2 k12)
  have n13 := nn_add (single_nn (m := m) i1 h13) (single_nn i3 k13)
  have n23 := nn_add (single_nn (m := m) i2 h23) (single_nn i3 k23)
  have nd := nn_add (nn_add (single_nn (m := m) i1 (show 0 ≤ a1 - (α12 + α13) by linarith))
    (single_nn i2 (show 0 ≤ a2 - (β12 + α23) by linarith)))
    (single_nn i3 (show 0 ≤ a3 - (β13 + β23) by linarith))
  refine le_trans ?_ (Ww_superadd ξ (nn_add (nn_add n12 n13) n23) nd)
  refine le_trans ?_ le_self_add
  refine le_trans ?_ (Ww_superadd ξ (nn_add n12 n13) n23)
  refine le_trans ?_ (add_le_add (Ww_superadd ξ n12 n13) le_rfl)
  exact add_le_add (add_le_add (pairle hp ξ i1 i2 h12 k12) (pairle hp ξ i1 i3 h13 k13))
    (pairle hp ξ i2 i3 h23 k23)

lemma mass_le (a p T T' : ℝ) (ha : 0 ≤ a) (hp : 0 ≤ p) (h : T + T' = 2 * a * p) :
    T / (2 * p) + T' / (2 * p) ≤ a := by
  rcases hp.eq_or_lt with h0 | h0
  · rw [← h0]; simp [ha]
  · rw [← add_div, div_le_iff₀ (by positivity)]
    linarith

lemma three_claim (hp : PairBound) (ξ : Fin m → ℂ) (i1 i2 i3 : Fin m) (a1 a2 a3 : ℝ)
    (h1 : 0 ≤ a1) (h2 : 0 ≤ a2) (h3 : 0 ≤ a3)
    (hm : (a1 : ℂ) * ξ i1 + (a2 : ℂ) * ξ i2 + (a3 : ℂ) * ξ i3 = 0) :
    ENNReal.ofReal (Kc * (a1 * ‖ξ i1‖ + a2 * ‖ξ i2‖ + a3 * ‖ξ i3‖))
      ≤ Ww ξ (Pi.single i1 a1 + Pi.single i2 a2 + Pi.single i3 a3) := by
  have hc3 := cos_real a1 a2 a3 (ξ i1) (ξ i2) (ξ i3) hm
  have hc2 := cos_real a1 a3 a2 (ξ i1) (ξ i3) (ξ i2) (by linear_combination hm)
  have hc1 := cos_real a2 a3 a1 (ξ i2) (ξ i3) (ξ i1) (by linear_combination hm)
  obtain ⟨hR12, hR12'⟩ := re_bound (ξ i1) (ξ i2)
  obtain ⟨hR13, hR13'⟩ := re_bound (ξ i1) (ξ i3)
  obtain ⟨hR23, hR23'⟩ := re_bound (ξ i2) (ξ i3)
  have hp1 := norm_nonneg (ξ i1)
  have hp2 := norm_nonneg (ξ i2)
  have hp3 := norm_nonneg (ξ i3)
  have r1 : 0 ≤ a1 * ‖ξ i1‖ := mul_nonneg h1 hp1
  have r2 : 0 ≤ a2 * ‖ξ i2‖ := mul_nonneg h2 hp2
  have r3 : 0 ≤ a3 * ‖ξ i3‖ := mul_nonneg h3 hp3
  have t3 := tri_le _ _ _ _ _ _ r3 h1 h2 hp1 hp2 hR12' hc3
  have t2 := tri_le _ _ _ _ _ _ r2 h1 h3 hp1 hp3 hR13' hc2
  have t1 := tri_le _ _ _ _ _ _ r1 h2 h3 hp2 hp3 hR23' hc1
  have hreal := three_real a1 a2 a3 ‖ξ i1‖ ‖ξ i2‖ ‖ξ i3‖ ‖ξ i1 - ξ i2‖ ‖ξ i1 - ξ i3‖
    ‖ξ i2 - ξ i3‖ _ _ _ h1 h2 h3 hp1 hp2 hp3 (norm_nonneg _) (norm_nonneg _) (norm_nonneg _)
    (dist_sq _ _) (dist_sq _ _) (dist_sq _ _) hR12 hR12' hR13 hR13' hR23 hR23' hc3 hc2 hc1
  have T3 : 0 ≤ a1 * ‖ξ i1‖ + a2 * ‖ξ i2‖ - a3 * ‖ξ i3‖ := by linarith
  have T2 : 0 ≤ a1 * ‖ξ i1‖ + a3 * ‖ξ i3‖ - a2 * ‖ξ i2‖ := by linarith
  have T1 : 0 ≤ a2 * ‖ξ i2‖ + a3 * ‖ξ i3‖ - a1 * ‖ξ i1‖ := by linarith
  have key := three_measure hp ξ i1 i2 i3 a1 a2 a3
    ((a1 * ‖ξ i1‖ + a2 * ‖ξ i2‖ - a3 * ‖ξ i3‖) / (2 * ‖ξ i1‖))
    ((a1 * ‖ξ i1‖ + a2 * ‖ξ i2‖ - a3 * ‖ξ i3‖) / (2 * ‖ξ i2‖))
    ((a1 * ‖ξ i1‖ + a3 * ‖ξ i3‖ - a2 * ‖ξ i2‖) / (2 * ‖ξ i1‖))
    ((a1 * ‖ξ i1‖ + a3 * ‖ξ i3‖ - a2 * ‖ξ i2‖) / (2 * ‖ξ i3‖))
    ((a2 * ‖ξ i2‖ + a3 * ‖ξ i3‖ - a1 * ‖ξ i1‖) / (2 * ‖ξ i2‖))
    ((a2 * ‖ξ i2‖ + a3 * ‖ξ i3‖ - a1 * ‖ξ i1‖) / (2 * ‖ξ i3‖))
    (div_nonneg T3 (by linarith)) (div_nonneg T3 (by linarith))
    (div_nonneg T2 (by linarith)) (div_nonneg T2 (by linarith))
    (div_nonneg T1 (by linarith)) (div_nonneg T1 (by linarith))
    (mass_le _ _ _ _ h1 hp1 (by ring)) (mass_le _ _ _ _ h2 hp2 (by ring))
    (mass_le _ _ _ _ h3 hp3 (by ring))
  refine le_trans (ENNReal.ofReal_le_ofReal ?_) key
  unfold pt at hreal
  have hpi : 0 ≤ Real.pi * (913 / 1000) := by positivity
  have := mul_le_mul_of_nonneg_left hreal hpi
  unfold Kc
  linarith

/-! Base case: support of size at most three. -/

lemma claim_of_rep (hp : PairBound) (ξ : Fin m → ℂ) (w : Fin m → ℝ) (x y z : Fin m)
    (b1 b2 b3 : ℝ) (h1 : 0 ≤ b1) (h2 : 0 ≤ b2) (h3 : 0 ≤ b3)
    (hrep : w = Pi.single x b1 + Pi.single y b2 + Pi.single z b3) (hm : linC w ξ = 0) :
    Claim ξ w := by
  subst hrep
  rw [linC_add, linC_add, linC_single, linC_single, linC_single] at hm
  unfold Claim
  simp only [linR_add, linR_single]
  exact three_claim hp ξ x y z b1 b2 b3 h1 h2 h3 hm

lemma base (hp : PairBound) (ξ : Fin m → ℂ) (w : Fin m → ℝ) (h3 : (supp w).card ≤ 3)
    (hw : ∀ j, 0 ≤ w j) (hm : linC w ξ = 0) : Claim ξ w := by
  rcases (by omega : (supp w).card = 0 ∨ (supp w).card = 1 ∨ (supp w).card = 2 ∨
      (supp w).card = 3) with h | h | h | h
  · have h0 := Finset.card_eq_zero.mp h
    have hz : ∀ j, w j = 0 := by
      intro j
      by_contra hj
      have := mem_supp.mpr hj
      rw [h0] at this
      simp at this
    have : linR w (fun j => ‖ξ j‖) = 0 := by simp [linR, hz]
    unfold Claim
    rw [this, mul_zero, ENNReal.ofReal_zero]
    exact bot_le
  · obtain ⟨x, hx⟩ := Finset.card_eq_one.mp h
    have hs : ∀ j, w j ≠ 0 → j = x := fun j hj => by
      have := mem_supp.mpr hj
      rw [hx] at this
      simpa using this
    refine claim_of_rep hp ξ w x x x (w x) 0 0 (hw x) le_rfl le_rfl ?_ hm
    funext j
    simp only [Pi.add_apply, Pi.single_apply]
    by_cases hj : j = x
    · subst hj; simp
    · simp only [hj, if_false, add_zero]
      by_contra hne
      exact hj (hs j hne)
  · obtain ⟨x, y, hxy, hs0⟩ := Finset.card_eq_two.mp h
    have hs : ∀ j, w j ≠ 0 → j = x ∨ j = y := fun j hj => by
      have := mem_supp.mpr hj
      rw [hs0] at this
      simpa using this
    refine claim_of_rep hp ξ w x y y (w x) (w y) 0 (hw x) (hw y) le_rfl ?_ hm
    funext j
    simp only [Pi.add_apply, Pi.single_apply]
    by_cases hjx : j = x
    · subst hjx; simp [hxy]
    · by_cases hjy : j = y
      · subst hjy; simp [hjx]
      · simp only [hjx, hjy, if_false, add_zero]
        by_contra hne
        rcases hs j hne with h' | h'
        · exact hjx h'
        · exact hjy h'
  · obtain ⟨x, y, z, hxy, hxz, hyz, hs0⟩ := Finset.card_eq_three.mp h
    have hs : ∀ j, w j ≠ 0 → j = x ∨ j = y ∨ j = z := fun j hj => by
      have := mem_supp.mpr hj
      rw [hs0] at this
      simpa using this
    refine claim_of_rep hp ξ w x y z (w x) (w y) (w z) (hw x) (hw y) (hw z) ?_ hm
    funext j
    simp only [Pi.add_apply, Pi.single_apply]
    by_cases hjx : j = x
    · subst hjx; simp [hxy, hxz]
    · by_cases hjy : j = y
      · subst hjy; simp [hjx, hyz]
      · by_cases hjz : j = z
        · subst hjz; simp [hjx, hjy]
        · simp only [hjx, hjy, hjz, if_false, add_zero]
          by_contra hne
          rcases hs j hne with h' | h' | h'
          · exact hjx h'
          · exact hjy h'
          · exact hjz h'

/-! Reduction step. -/

lemma step (w c : Fin m → ℝ) (hw : ∀ j, 0 ≤ w j) (hsupp : ∀ j, w j = 0 → c j = 0)
    (hneg : ∃ j, c j < 0) :
    ∃ ε > 0, ∃ w' : Fin m → ℝ, (∀ j, w' j = w j + ε * c j) ∧ (∀ j, 0 ≤ w' j) ∧
      (supp w').card < (supp w).card := by
  have hN : (Finset.univ.filter (fun j => c j < 0)).Nonempty := by
    obtain ⟨j, hj⟩ := hneg
    exact ⟨j, by simp [hj]⟩
  obtain ⟨j0, hj0N, hmin⟩ := Finset.exists_min_image _ (fun j => w j / (-c j)) hN
  have hc0 : c j0 < 0 := by simpa using hj0N
  have hw0 : 0 < w j0 := lt_of_le_of_ne (hw j0) (fun h => by
    have := hsupp j0 h.symm
    linarith)
  have hεpos : 0 < w j0 / (-c j0) := div_pos hw0 (by linarith)
  refine ⟨w j0 / (-c j0), hεpos, fun j => w j + w j0 / (-c j0) * c j, fun j => rfl, ?_, ?_⟩
  · intro j
    by_cases hcj : c j < 0
    · have h1 := hmin j (by simp [hcj])
      have h' : w j0 / (-c j0) * (-c j) ≤ w j := (le_div_iff₀ (by linarith)).mp h1
      show 0 ≤ w j + w j0 / (-c j0) * c j
      linarith
    · push Not at hcj
      have := mul_nonneg hεpos.le hcj
      show 0 ≤ w j + w j0 / (-c j0) * c j
      linarith [hw j]
  · apply Finset.card_lt_card
    rw [Finset.ssubset_iff_of_subset]
    · refine ⟨j0, mem_supp.mpr hw0.ne', ?_⟩
      rw [mem_supp, not_not]
      have : w j0 / (-c j0) * c j0 = -w j0 := by
        rw [div_mul_eq_mul_div, div_eq_iff (neg_ne_zero.mpr hc0.ne)]
        ring
      show w j0 + w j0 / (-c j0) * c j0 = 0
      linarith
    · intro j hj
      rw [mem_supp] at hj ⊢
      intro h
      apply hj
      show w j + w j0 / (-c j0) * c j = 0
      rw [h, hsupp j h]
      ring

lemma reduce (ξ : Fin m → ℂ) (w c : Fin m → ℝ) (hw : ∀ j, 0 ≤ w j) (hm : linC w ξ = 0)
    (hsupp : ∀ j, w j = 0 → c j = 0) (hcm : linC c ξ = 0) (hneg : ∃ j, c j < 0)
    (hpos : ∃ j, 0 < c j)
    (ih : ∀ w' : Fin m → ℝ, (supp w').card < (supp w).card → (∀ j, 0 ≤ w' j) →
      linC w' ξ = 0 → Claim ξ w') : Claim ξ w := by
  obtain ⟨e1, he1, w1, hw1, hn1, hc1⟩ := step w c hw hsupp hneg
  obtain ⟨e2, he2, w2, hw2, hn2, hc2⟩ := step w (fun j => -c j) hw
    (fun j h => by simp [hsupp j h]) (by obtain ⟨j, hj⟩ := hpos; exact ⟨j, by linarith⟩)
  have hm1 : linC w1 ξ = 0 := by rw [linC_eq hw1, hm, hcm]; simp
  have hcm' : linC (fun j => -c j) ξ = 0 := by
    have : linC (fun j => -c j) ξ = -linC c ξ := by
      simp only [linC, Complex.ofReal_neg, neg_mul, Finset.sum_neg_distrib]
    rw [this, hcm, neg_zero]
  have hm2 : linC w2 ξ = 0 := by rw [linC_eq hw2, hm, hcm']; simp
  have H1 := ih w1 hc1 hn1 hm1
  have H2 := ih w2 hc2 hn2 hm2
  have hsum : 0 < e1 + e2 := by linarith
  have hl : 0 ≤ e2 / (e1 + e2) := div_nonneg he2.le hsum.le
  have hμ : 0 ≤ e1 / (e1 + e2) := div_nonneg he1.le hsum.le
  have hcomb : ∀ j, w j = e2 / (e1 + e2) * w1 j + e1 / (e1 + e2) * w2 j := by
    intro j
    rw [hw1 j, hw2 j]
    field_simp
    ring
  have hM : linR w (fun j => ‖ξ j‖)
      = e2 / (e1 + e2) * linR w1 (fun j => ‖ξ j‖) + e1 / (e1 + e2) * linR w2 (fun j => ‖ξ j‖) := by
    rw [← linR_comb]
    congr 1
    exact funext hcomb
  have hM1 : 0 ≤ Kc * linR w1 (fun j => ‖ξ j‖) :=
    mul_nonneg (by unfold Kc; positivity) (linR_nonneg hn1 (fun j => norm_nonneg _))
  have hM2 : 0 ≤ Kc * linR w2 (fun j => ‖ξ j‖) :=
    mul_nonneg (by unfold Kc; positivity) (linR_nonneg hn2 (fun j => norm_nonneg _))
  unfold Claim at H1 H2 ⊢
  calc ENNReal.ofReal (Kc * linR w (fun j => ‖ξ j‖))
      = ENNReal.ofReal (e2 / (e1 + e2) * (Kc * linR w1 (fun j => ‖ξ j‖))
          + e1 / (e1 + e2) * (Kc * linR w2 (fun j => ‖ξ j‖))) := by
        rw [hM]; ring_nf
    _ = ENNReal.ofReal (e2 / (e1 + e2)) * ENNReal.ofReal (Kc * linR w1 (fun j => ‖ξ j‖))
          + ENNReal.ofReal (e1 / (e1 + e2)) * ENNReal.ofReal (Kc * linR w2 (fun j => ‖ξ j‖)) := by
        rw [ENNReal.ofReal_add (mul_nonneg hl hM1) (mul_nonneg hμ hM2),
          ENNReal.ofReal_mul hl, ENNReal.ofReal_mul hμ]
    _ ≤ ENNReal.ofReal (e2 / (e1 + e2)) * Ww ξ w1 + ENNReal.ofReal (e1 / (e1 + e2)) * Ww ξ w2 :=
        by gcongr
    _ ≤ Ww ξ w := Ww_concave ξ hl hμ hn1 hn2 hcomb

/-! Existence of a signed relation on a support of size at least four. -/

lemma exists_rel (ξ : Fin m → ℂ) (w : Fin m → ℝ) (h4 : 4 ≤ (supp w).card) :
    ∃ c : Fin m → ℝ, (∀ j, w j = 0 → c j = 0) ∧ linC c ξ = 0 ∧ ∑ j, c j = 0 ∧
      ∃ j, c j ≠ 0 := by
  classical
  by_cases hinj : Set.InjOn ξ (supp w)
  · have ht : ((supp w).image ξ).card = (supp w).card := Finset.card_image_of_injOn hinj
    have hfr : Module.finrank ℝ ℂ + 1 < ((supp w).image ξ).card := by
      rw [Complex.finrank_real_complex, ht]; omega
    obtain ⟨f, hf1, hf2, x, hx, hfx⟩ :=
      Module.exists_nontrivial_relation_sum_zero_of_finrank_succ_lt_card hfr
    refine ⟨fun j => if j ∈ supp w then f (ξ j) else 0, ?_, ?_, ?_, ?_⟩
    · intro j hj
      have : j ∉ supp w := fun h => (mem_supp.mp h) hj
      simp [this]
    · calc linC (fun j => if j ∈ supp w then f (ξ j) else 0) ξ
          = ∑ j ∈ supp w, (f (ξ j) : ℂ) * ξ j := by
            unfold linC
            rw [← Finset.sum_subset (Finset.subset_univ (supp w))]
            · exact Finset.sum_congr rfl (fun j hj => by simp [hj])
            · intro j _ hj
              simp [hj]
        _ = ∑ e ∈ (supp w).image ξ, (f e : ℂ) * e :=
            (Finset.sum_image (f := fun e => (f e : ℂ) * e) hinj).symm
        _ = ∑ e ∈ (supp w).image ξ, f e • e :=
            Finset.sum_congr rfl (fun e _ => Complex.real_smul.symm)
        _ = 0 := hf1
    · calc ∑ j, (if j ∈ supp w then f (ξ j) else 0)
          = ∑ j ∈ supp w, f (ξ j) := by
            rw [← Finset.sum_subset (Finset.subset_univ (supp w))]
            · exact Finset.sum_congr rfl (fun j hj => by simp [hj])
            · intro j _ hj
              simp [hj]
        _ = ∑ e ∈ (supp w).image ξ, f e := (Finset.sum_image hinj).symm
        _ = 0 := hf2
    · obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hx
      exact ⟨j, by simp [hj, hfx]⟩
  · unfold Set.InjOn at hinj
    push Not at hinj
    obtain ⟨a, ha, b, hb, hab, hne⟩ := hinj
    have ha' : w a ≠ 0 := mem_supp.mp ha
    have hb' : w b ≠ 0 := mem_supp.mp hb
    refine ⟨Pi.single a 1 + Pi.single b (-1), ?_, ?_, ?_, ?_⟩
    · intro j hj
      have hja : j ≠ a := fun h => ha' (h ▸ hj)
      have hjb : j ≠ b := fun h => hb' (h ▸ hj)
      simp [hja, hjb]
    · rw [linC_add, linC_single, linC_single, hab]
      push_cast
      ring
    · simp [Finset.sum_add_distrib]
    · exact ⟨a, by simp [hne]⟩

lemma signs (c : Fin m → ℝ) (hs : ∑ j, c j = 0) (hne : ∃ j, c j ≠ 0) :
    (∃ j, c j < 0) ∧ ∃ j, 0 < c j := by
  obtain ⟨j, hj⟩ := hne
  constructor
  · by_contra h
    push Not at h
    have := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => h i)).mp hs
    exact hj (this j (Finset.mem_univ j))
  · by_contra h
    push Not at h
    have := (Finset.sum_eq_zero_iff_of_nonpos (fun i _ => h i)).mp hs
    exact hj (this j (Finset.mem_univ j))

theorem claim_main (hp : PairBound) (ξ : Fin m → ℂ) :
    ∀ n : ℕ, ∀ w : Fin m → ℝ, (supp w).card ≤ n → (∀ j, 0 ≤ w j) → linC w ξ = 0 →
      Claim ξ w := by
  intro n
  induction n with
  | zero => intro w hc hw hm; exact base hp ξ w (by omega) hw hm
  | succ n ih =>
    intro w hc hw hm
    by_cases h3 : (supp w).card ≤ 3
    · exact base hp ξ w h3 hw hm
    · obtain ⟨c, hcs, hcm, hcsum, hcne⟩ := exists_rel ξ w (by omega)
      obtain ⟨hneg, hpos⟩ := signs c hcsum hcne
      exact reduce ξ w c hw hm hcs hcm hneg hpos
        (fun w' hlt hw' hm' => ih w' (by omega) hw' hm')

end

theorem central_abs (hp : PairBound) : CentralAbs := by
  intro m ξ hsum
  have h := claim_main hp ξ m (fun _ => 1)
    ((Finset.card_le_univ _).trans (by simp)) (fun _ => zero_le_one)
    (by simp [linC, hsum])
  simpa [Claim, Kc, linR, linC, Ww, Fw] using h

end Erdos114H3B



namespace Erdos114Radius
open Complex Polynomial Finset Metric MeasureTheory Real
open scoped ENNReal
noncomputable section
private def weightedRootDefect {m : ℕ} (ξ : Fin m → ℂ) (w : Fin m → ℝ) (z : ℂ) : ℝ :=
  (∑ i, w i * ‖(z - ξ i)⁻¹‖) - ‖∑ i, (w i : ℂ) * (z - ξ i)⁻¹‖

private def weightedRootEnergy {m : ℕ} (ξ : Fin m → ℂ) (w : Fin m → ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal (1 / Real.pi) * ∫⁻ z : ℂ, ENNReal.ofReal (weightedRootDefect ξ w z)

private def indexWeights {m k : ℕ} (f : Fin k → Fin m) (w : Fin k → ℝ) (j : Fin m) : ℝ :=
  ∑ i, if j = f i then w i else 0

private theorem indexWeights_smul_sum {m k : ℕ} {V : Type*} [AddCommGroup V] [Module ℝ V]
    (f : Fin k → Fin m) (w : Fin k → ℝ) (v : Fin m → V) :
    (∑ j, indexWeights f w j • v j) = ∑ i, w i • v (f i) := by
  simp_rw [indexWeights, Finset.sum_smul, ite_smul, zero_smul]
  rw [Finset.sum_comm]
  simp

private theorem weightedRootEnergy_indexWeights {m k : ℕ} (ξ : Fin m → ℂ) (f : Fin k → Fin m)
    (w : Fin k → ℝ) : weightedRootEnergy ξ (indexWeights f w) = weightedRootEnergy (ξ ∘ f) w := by
  unfold weightedRootEnergy
  congr 1
  apply lintegral_congr
  intro z
  apply congrArg ENNReal.ofReal
  have hn := indexWeights_smul_sum f w (fun j => ‖(z - ξ j)⁻¹‖)
  have hc := indexWeights_smul_sum f w (fun j => (z - ξ j)⁻¹)
  simp only [smul_eq_mul, Complex.real_smul] at hn hc
  simp only [weightedRootDefect, hn, hc, Function.comp_apply]

private theorem weightedRootDefect_nonneg {m : ℕ} (ξ : Fin m → ℂ) (w : Fin m → ℝ)
    (hw : ∀ i, 0 ≤ w i) (z : ℂ) : 0 ≤ weightedRootDefect ξ w z := by
  unfold weightedRootDefect
  have h := norm_sum_le univ (fun i => (w i : ℂ) * (z - ξ i)⁻¹)
  have he : (∑ i, ‖(w i : ℂ) * (z - ξ i)⁻¹‖) = ∑ i, w i * ‖(z - ξ i)⁻¹‖ := by
    apply sum_congr rfl
    intro i _
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hw i)]
  linarith

private theorem weightedRootEnergy_add {m : ℕ} (ξ : Fin m → ℂ) (w₁ w₂ : Fin m → ℝ)
    (hw₁ : ∀ i, 0 ≤ w₁ i) (hw₂ : ∀ i, 0 ≤ w₂ i) :
    weightedRootEnergy ξ w₁ + weightedRootEnergy ξ w₂ ≤
      weightedRootEnergy ξ (fun i => w₁ i + w₂ i) := by
  unfold weightedRootEnergy
  rw [← mul_add, ← lintegral_add_left']
  · gcongr with z
    rw [← ENNReal.ofReal_add (weightedRootDefect_nonneg ξ w₁ hw₁ z)
      (weightedRootDefect_nonneg ξ w₂ hw₂ z)]
    apply ENNReal.ofReal_le_ofReal
    unfold weightedRootDefect
    have htri := norm_add_le (∑ i, (w₁ i : ℂ) * (z - ξ i)⁻¹) (∑ i, (w₂ i : ℂ) * (z - ξ i)⁻¹)
    have h1 : (∑ i, (w₁ i + w₂ i) * ‖(z - ξ i)⁻¹‖) =
        (∑ i, w₁ i * ‖(z - ξ i)⁻¹‖) + (∑ i, w₂ i * ‖(z - ξ i)⁻¹‖) := by
      simp_rw [add_mul, sum_add_distrib]
    have h2 : (∑ i, ((w₁ i + w₂ i : ℝ) : ℂ) * (z - ξ i)⁻¹) =
        (∑ i, (w₁ i : ℂ) * (z - ξ i)⁻¹) + (∑ i, (w₂ i : ℂ) * (z - ξ i)⁻¹) := by
      simp_rw [Complex.ofReal_add, add_mul, sum_add_distrib]
    rw [h1, h2]
    linarith
  · apply Measurable.aemeasurable
    apply ENNReal.measurable_ofReal.comp
    unfold weightedRootDefect
    fun_prop

private theorem weightedRootEnergy_finset_sum {ι : Type*} {m : ℕ} (ξ : Fin m → ℂ)
    (s : Finset ι) (w : ι → Fin m → ℝ) (hw : ∀ j ∈ s, ∀ i, 0 ≤ w j i) :
    (∑ j ∈ s, weightedRootEnergy ξ (w j)) ≤ weightedRootEnergy ξ (fun i => ∑ j ∈ s, w j i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp [weightedRootEnergy, weightedRootDefect]
  | @insert j s hj ih =>
    rw [Finset.sum_insert hj]
    simp_rw [Finset.sum_insert hj]
    exact (add_le_add (le_refl (weightedRootEnergy ξ (w j)))
      (ih (fun k hk => hw k (Finset.mem_insert_of_mem hk)))).trans (weightedRootEnergy_add ξ _ _
        (hw j (Finset.mem_insert_self _ _))
        (fun i => Finset.sum_nonneg (fun k hk => hw k (Finset.mem_insert_of_mem hk) i)))

private theorem weightedRootEnergy_smul {m : ℕ} (ξ : Fin m → ℂ) (w : Fin m → ℝ)
    (c : ℝ) (hc : 0 ≤ c) :
    weightedRootEnergy ξ (fun i => c * w i) = ENNReal.ofReal c * weightedRootEnergy ξ w := by
  unfold weightedRootEnergy
  have he : ∀ z : ℂ, ENNReal.ofReal (weightedRootDefect ξ (fun i => c * w i) z) =
      ENNReal.ofReal c * ENNReal.ofReal (weightedRootDefect ξ w z) := by
    intro z
    rw [← ENNReal.ofReal_mul hc]
    congr 1
    unfold weightedRootDefect
    have h1 : (∑ i, c * w i * ‖(z - ξ i)⁻¹‖) = c * ∑ i, w i * ‖(z - ξ i)⁻¹‖ := by
      rw [mul_sum]; exact sum_congr rfl fun _ _ => by ring
    have h2 : (∑ i, ((c * w i : ℝ) : ℂ) * (z - ξ i)⁻¹) = (c : ℂ) * ∑ i, (w i : ℂ) * (z - ξ i)⁻¹ := by
      rw [mul_sum]; exact sum_congr rfl fun _ _ => by push_cast; ring
    rw [h1, h2, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hc]
    ring
  rw [lintegral_congr he, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  ring


private theorem weightedRootEnergy_translate {m : ℕ} (ξ : Fin m → ℂ) (w : Fin m → ℝ) (a : ℂ) :
    weightedRootEnergy (fun i => ξ i + a) w = weightedRootEnergy ξ w := by
  unfold weightedRootEnergy
  congr 1
  have hmp : MeasurePreserving (fun z : ℂ => z + a) volume volume :=
    MeasureTheory.measurePreserving_add_right volume a
  rw [← hmp.lintegral_comp_emb (Homeomorph.addRight a).measurableEmbedding]
  apply lintegral_congr
  intro z
  congr 1
  unfold weightedRootDefect
  have hsub (i : Fin m) : z + a - (ξ i + a) = z - ξ i := by ring
  simp only [hsub]

private theorem weightedRootEnergy_ones {m : ℕ} (ξ : Fin m → ℂ) :
    weightedRootEnergy ξ (fun _ => 1) =
      ENNReal.ofReal (1 / Real.pi) *
        ∫⁻ z : ℂ, ENNReal.ofReal ((∑ j, ‖(z - ξ j)⁻¹‖) - ‖∑ j, (z - ξ j)⁻¹‖) := by
  unfold weightedRootEnergy weightedRootDefect
  simp

private abbrev PairBoundProp : Prop :=
  ∀ (α β : ℝ), 0 ≤ α → 0 ≤ β → ∀ p q : ℂ,
    ENNReal.ofReal (Real.pi * (913 / 500) * (α * β / (α + β)) * ‖p - q‖) ≤
      ∫⁻ z : ℂ, ENNReal.ofReal (α * ‖(z - p)⁻¹‖ + β * ‖(z - q)⁻¹‖ -
        ‖(α : ℂ) * (z - p)⁻¹ + (β : ℂ) * (z - q)⁻¹‖)

private abbrev CentralAbsProp : Prop :=
  ∀ (m : ℕ) (ξ : Fin m → ℂ), ∑ i, ξ i = 0 →
    ENNReal.ofReal (Real.pi * (913 / 1000) * (433 / 500) * ∑ i, ‖ξ i‖) ≤
      ∫⁻ z : ℂ, ENNReal.ofReal ((∑ j, ‖(z - ξ j)⁻¹‖) - ‖∑ j, (z - ξ j)⁻¹‖)

private abbrev OrderedExcessProp : Prop :=
  ∀ m : ℕ, 5 ≤ m → ∀ ξ : Fin m → ℂ, ∑ i, ξ i = 0 →
    ∀ A : ℝ, 0 < A →
      ENNReal.ofReal (1 / Real.pi) *
        ∫⁻ z : ℂ, ENNReal.ofReal ((∑ j, ‖(z - ξ j)⁻¹‖) - ‖∑ j, (z - ξ j)⁻¹‖) ≤
        ENNReal.ofReal (913 / 500 * A) →
      (∑ i, max (‖ξ i‖ - (1000 / 433 * A + A) / ((m : ℝ) - 1)) 0) ≤
        A - (1000 / 433 * A + A) / ((m : ℝ) - 1)

private theorem pair_weightedRootEnergy (hpair : PairBoundProp) (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (p q : ℂ) :
    ENNReal.ofReal ((913 / 500) * (a * b / (a + b)) * ‖p - q‖) ≤
      weightedRootEnergy ![p, q] ![a, b] := by
  have hp := hpair a b ha hb p q
  have hpi : 0 < Real.pi := Real.pi_pos
  have hmul := mul_le_mul' (le_refl (ENNReal.ofReal (1 / Real.pi))) hp
  rw [← ENNReal.ofReal_mul (by positivity : 0 ≤ 1 / Real.pi)] at hmul
  have hsimp : (1 / Real.pi) * (Real.pi * (913 / 500) * (a * b / (a + b)) * ‖p - q‖) =
      (913 / 500) * (a * b / (a + b)) * ‖p - q‖ := by
    field_simp [hpi.ne']
  rw [hsimp] at hmul
  refine hmul.trans_eq ?_
  unfold weightedRootEnergy
  congr 1
  apply lintegral_congr
  intro z
  unfold weightedRootDefect
  simp [Fin.sum_univ_two]

private theorem centered_root_sharp_radius (hpair : PairBoundProp) {m : ℕ} (hm : 2 ≤ m)
    (ξ : Fin m → ℂ) (hc : ∑ j, ξ j = 0) (i : Fin m) :
    ENNReal.ofReal ((913 / 500) * ‖ξ i‖) ≤ weightedRootEnergy ξ (fun _ => 1) := by
  classical
  have hm1_pos : (0 : ℝ) < (m : ℝ) - 1 := by
    have : (2 : ℝ) ≤ m := by exact_mod_cast hm
    linarith
  have hm_pos : (0 : ℝ) < m := by positivity
  let a : ℝ := 1 / ((m : ℝ) - 1)
  have ha : 0 < a := div_pos one_pos hm1_pos
  let f (j : Fin m) : Fin 2 → Fin m := ![i, j]
  let w : Fin 2 → ℝ := ![a, 1]
  let v (j : Fin m) : Fin m → ℝ := indexWeights (f j) w
  have hv (j : Fin m) (k : Fin m) : 0 ≤ v j k := by
    apply sum_nonneg
    intro r _
    split_ifs <;> fin_cases r <;> simp [w, ha.le]
  let s : Finset (Fin m) := univ.erase i
  have hscard : s.card = m - 1 := by
    rw [card_erase_of_mem (mem_univ i), card_univ, Fintype.card_fin]
  have hsum_v (k : Fin m) : (∑ j ∈ s, v j k) = 1 := by
    by_cases hki : k = i
    · subst k
      have hterm (j : Fin m) (hj : j ∈ s) : v j i = a := by
        have hji : i ≠ j := (mem_erase.mp hj).1.symm
        simp [v, f, w, indexWeights, Fin.sum_univ_two, hji]
      rw [sum_congr rfl hterm, sum_const, hscard, nsmul_eq_mul, Nat.cast_sub (by omega : 1 ≤ m),
        Nat.cast_one]
      dsimp [a]
      field_simp [hm1_pos.ne']
    · have hks : k ∈ s := mem_erase.mpr ⟨hki, mem_univ k⟩
      rw [sum_eq_single k]
      · simp [v, f, w, indexWeights, Fin.sum_univ_two, hki]
      · intro j hj hjk
        simp [v, f, w, indexWeights, Fin.sum_univ_two, hki, hjk.symm]
      · intro hnk; exact absurd hks hnk
  have hwhole : (∑ j ∈ s, weightedRootEnergy ξ (v j)) ≤ weightedRootEnergy ξ (fun _ => 1) := by
    have h := weightedRootEnergy_finset_sum ξ s v (fun j _ k => hv j k)
    simpa only [show (fun k => ∑ j ∈ s, v j k) = (fun _ => 1) from funext hsum_v] using h
  have hcoef : a * 1 / (a + 1) = 1 / (m : ℝ) := by
    dsimp [a]
    field_simp [hm1_pos.ne', hm_pos.ne'] <;> ring
  have hpair_j (j : Fin m) :
      ENNReal.ofReal ((913 / 500) * (1 / (m : ℝ)) * ‖ξ i - ξ j‖) ≤ weightedRootEnergy ξ (v j) := by
    have hp := pair_weightedRootEnergy hpair a 1 ha.le zero_le_one (ξ i) (ξ j)
    rw [hcoef] at hp
    have hf : ξ ∘ f j = ![ξ i, ξ j] := by funext r; fin_cases r <;> rfl
    simpa only [v, weightedRootEnergy_indexWeights, hf, w] using hp
  have hsum_dist : (m : ℝ) * ‖ξ i‖ ≤ ∑ j ∈ s, ‖ξ i - ξ j‖ := by
    have hid : (∑ j ∈ s, (ξ i - ξ j)) = (m : ℂ) * ξ i := by
      have h1 : (∑ j ∈ s, ξ j) = -ξ i := by
        have := add_sum_erase univ ξ (mem_univ i)
        rw [hc] at this
        exact eq_neg_of_add_eq_zero_right this
      rw [sum_sub_distrib, sum_const, hscard, nsmul_eq_mul, h1, Nat.cast_sub (by omega : 1 ≤ m),
        Nat.cast_one]
      ring
    have htri := norm_sum_le s (fun j => ξ i - ξ j)
    rw [hid, norm_mul, Complex.norm_natCast] at htri
    exact htri
  have hlow : ENNReal.ofReal ((913 / 500) * ‖ξ i‖) ≤
      ∑ j ∈ s, ENNReal.ofReal ((913 / 500) * (1 / (m : ℝ)) * ‖ξ i - ξ j‖) := by
    rw [← ENNReal.ofReal_sum_of_nonneg (fun j _ => by positivity), ← mul_sum]
    apply ENNReal.ofReal_le_ofReal
    have hmul := mul_le_mul_of_nonneg_left hsum_dist (by positivity : 0 ≤ (913 / 500 : ℝ) * (1 / (m : ℝ)))
    have hsimp : (913 / 500 : ℝ) * (1 / (m : ℝ)) * ((m : ℝ) * ‖ξ i‖) = (913 / 500 : ℝ) * ‖ξ i‖ := by
      field_simp [hm_pos.ne']
    linarith
  exact hlow.trans ((sum_le_sum fun j _ => hpair_j j).trans hwhole)

private theorem peeled_pair_budget (hpair : PairBoundProp) {m : ℕ} (hm : 0 < m)
    (ξ : Fin (m + 1) → ℂ) (i : Fin (m + 1)) (b : ℝ) (hb : 0 ≤ b) (hb₁ : b ≤ 1) :
    ENNReal.ofReal ((913 / 500) * (b / (1 + (m : ℝ) * b)) * ∑ j : Fin m, ‖ξ i - ξ (i.succAbove j)‖) +
      ENNReal.ofReal (1 - b) * weightedRootEnergy (fun j => ξ (i.succAbove j)) (fun _ => 1) ≤
      weightedRootEnergy ξ (fun _ => 1) := by
  classical
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  let a : ℝ := 1 / (m : ℝ)
  have ha : 0 < a := by positivity
  let f (j : Fin m) : Fin 2 → Fin (m + 1) := ![i, i.succAbove j]
  let w : Fin 2 → ℝ := ![a, b]
  let v (j : Fin m) : Fin (m + 1) → ℝ := indexWeights (f j) w
  let rest : Fin (m + 1) → ℝ := indexWeights i.succAbove (fun _ => 1 - b)
  have hv (j : Fin m) (k : Fin (m + 1)) : 0 ≤ v j k := by
    apply sum_nonneg
    intro r _
    split_ifs <;> fin_cases r <;> simp [w, ha.le, hb]
  have hrest (k : Fin (m + 1)) : 0 ≤ rest k := by
    apply sum_nonneg
    intro r _
    split_ifs <;> linarith
  have hsum (k : Fin (m + 1)) : (∑ j, v j k) + rest k = 1 := by
    induction k using Fin.succAboveCases i with
    | x =>
      simpa [v, f, w, rest, indexWeights, Fin.sum_univ_two, Fin.ne_succAbove, a, hm'.ne']
    | p j =>
      simp [v, f, w, rest, indexWeights, Fin.sum_univ_two, Fin.succAbove_ne, Fin.succAbove_right_inj]
  have hcomb : (fun k => (∑ j, v j k) + rest k) = fun _ => 1 := funext hsum
  have hwhole := weightedRootEnergy_add ξ (fun k => ∑ j, v j k) rest
    (fun k => sum_nonneg (fun j _ => hv j k)) hrest
  rw [hcomb] at hwhole
  have hpieces := weightedRootEnergy_finset_sum ξ univ v (fun j _ k => hv j k)
  have hres : weightedRootEnergy ξ rest =
      ENNReal.ofReal (1 - b) * weightedRootEnergy (fun j => ξ (i.succAbove j)) (fun _ => 1) := by
    rw [show rest = indexWeights i.succAbove (fun _ => (1 - b) * 1) by simp [rest],
      weightedRootEnergy_indexWeights, weightedRootEnergy_smul _ _ _ (sub_nonneg.mpr hb₁)]
    rfl
  let c := (913 / 500 : ℝ) * (b / (1 + (m : ℝ) * b))
  have hc : 0 ≤ c := by dsimp [c]; positivity
  have hpair_j (j : Fin m) :
      ENNReal.ofReal (c * ‖ξ i - ξ (i.succAbove j)‖) ≤ weightedRootEnergy ξ (v j) := by
    have hp := pair_weightedRootEnergy hpair a b ha.le hb (ξ i) (ξ (i.succAbove j))
    have hcoef : a * b / (a + b) = b / (1 + (m : ℝ) * b) := by
      dsimp only [a]
      field_simp [hm'.ne', (add_pos_of_pos_of_nonneg ha hb).ne',
        (add_pos_of_pos_of_nonneg (by norm_num : (0 : ℝ) < 1) (mul_nonneg hm'.le hb)).ne'] <;> ring
    rw [hcoef] at hp
    have hf : ξ ∘ f j = ![ξ i, ξ (i.succAbove j)] := by funext k; fin_cases k <;> rfl
    simpa only [v, weightedRootEnergy_indexWeights, hf, w, c] using hp
  rw [← hres]
  apply le_trans _ ((add_le_add hpieces (le_refl (weightedRootEnergy ξ rest))).trans hwhole)
  apply add_le_add _ (le_refl (weightedRootEnergy ξ rest))
  rw [Finset.mul_sum, ENNReal.ofReal_sum_of_nonneg (fun j _ => mul_nonneg hc (norm_nonneg _))]
  exact sum_le_sum (fun j _ => hpair_j j)

private theorem centered_peeled_root_energy (hpair : PairBoundProp) {m : ℕ} (hm : 0 < m)
    (ξ : Fin (m + 1) → ℂ) (hc : ∑ j, ξ j = 0) (i : Fin (m + 1)) (A l b s : ℝ)
    (hA : 0 < A) (hx : l * A ≤ ‖ξ i‖) (hb : 0 ≤ b) (hb₁ : b < 1) (hs : 0 ≤ s)
    (hnum : 1 ≤ ((m : ℝ) + 1) * (b / (1 + (m : ℝ) * b)) * l + (1 - b) * s)
    (hU : weightedRootEnergy ξ (fun _ => 1) ≤ ENNReal.ofReal ((913 / 500) * A)) :
    weightedRootEnergy (fun j => ξ (i.succAbove j) + ξ i / (m : ℂ)) (fun _ => 1) ≤
      ENNReal.ofReal ((913 / 500) * (s * A)) := by
  let y (j : Fin m) := ξ (i.succAbove j)
  let U := weightedRootEnergy y (fun _ => 1)
  let k := b / (1 + (m : ℝ) * b)
  have hk : 0 ≤ k := by dsimp [k]; positivity
  have hC : (0 : ℝ) < 913 / 500 := by norm_num
  have hbpos := sub_pos.mpr hb₁
  have hp := (peeled_pair_budget hpair hm ξ i b hb hb₁.le).trans hU
  change ENNReal.ofReal ((913 / 500) * k * (∑ j, ‖ξ i - y j‖)) +
    ENNReal.ofReal (1 - b) * U ≤ _ at hp
  have hfin : U ≠ ⊤ := by
    intro htop
    rw [htop, ENNReal.mul_top (ne_of_gt (ENNReal.ofReal_pos.mpr hbpos)), add_top] at hp
    exact ENNReal.ofReal_ne_top (top_unique hp)
  have hp' := ENNReal.toReal_mono ENNReal.ofReal_ne_top hp
  rw [ENNReal.toReal_add ENNReal.ofReal_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hfin),
    ENNReal.toReal_mul, ENNReal.toReal_ofReal hbpos.le, ENNReal.toReal_ofReal (mul_nonneg hC.le hA.le),
    ENNReal.toReal_ofReal (mul_nonneg (mul_nonneg hC.le hk) (sum_nonneg (fun j _ => norm_nonneg _)))] at hp'
  have hsum : (∑ j, y j) = -ξ i := by
    rw [Fin.sum_univ_succAbove ξ i] at hc
    exact eq_neg_of_add_eq_zero_right hc
  have hid : (∑ j, (ξ i - y j)) = ((m : ℂ) + 1) * ξ i := by
    simp only [sum_sub_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, hsum]
    ring
  have hdist := norm_sum_le univ (fun j => ξ i - y j)
  rw [hid, norm_mul, show (m : ℂ) + 1 = (((m : ℝ) + 1 : ℝ) : ℂ) by push_cast; rfl,
    Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity : 0 ≤ (m : ℝ) + 1)] at hdist
  have hdist' := (mul_le_mul_of_nonneg_left hx (show 0 ≤ (m : ℝ) + 1 by positivity)).trans hdist
  have hlow := mul_le_mul_of_nonneg_left hdist' (mul_nonneg hC.le hk)
  have hnumeric := mul_le_mul_of_nonneg_right hnum (mul_nonneg hC.le hA.le)
  have hU' : U.toReal ≤ (913 / 500) * (s * A) := by
    apply (mul_le_mul_iff_right₀ hbpos).mp
    dsimp only [k] at hlow hp' hnumeric ⊢
    nlinarith only [hp', hlow, hnumeric]
  rw [weightedRootEnergy_translate]
  change U ≤ _
  rw [← ENNReal.ofReal_toReal hfin]
  exact ENNReal.ofReal_le_ofReal hU'

private theorem peeled_total_radius (hcent : CentralAbsProp) {m : ℕ} (ξ : Fin m → ℂ) (A : ℝ) (hA : 0 < A)
    (hc : ∑ i, ξ i = 0)
    (hU : weightedRootEnergy ξ (fun _ => 1) ≤ ENNReal.ofReal ((913 / 500) * A)) :
    (∑ i, ‖ξ i‖) ≤ (1000 / 433) * A := by
  have h1 := hcent m ξ hc
  have hpi : 0 < Real.pi := Real.pi_pos
  have h2 := mul_le_mul' (le_refl (ENNReal.ofReal (1 / Real.pi))) h1
  rw [← ENNReal.ofReal_mul (by positivity : 0 ≤ 1 / Real.pi)] at h2
  rw [weightedRootEnergy_ones] at hU
  have h3 := h2.trans hU
  have h4 := (ENNReal.ofReal_le_ofReal_iff (by positivity : 0 ≤ (913 / 500 : ℝ) * A)).mp h3
  have hsimp : (1 / Real.pi) * (Real.pi * (913 / 1000) * (433 / 500) * ∑ i, ‖ξ i‖) =
      (913 / 500) * (433 / 1000) * ∑ i, ‖ξ i‖ := by
    field_simp [hpi.ne'] <;> ring
  rw [hsimp] at h4
  linarith


private theorem normEnergy {m : ℕ} (ξ : Fin m → ℂ) :
    weightedRootEnergy ξ (fun _ => 1) =
      (ENNReal.ofReal Real.pi)⁻¹ * ∫⁻ z : ℂ, ENNReal.ofReal
        ((∑ j, ‖1/(z-ξ j)‖) - ‖∑ j, (1/(z-ξ j))‖) := by
  rw [weightedRootEnergy_ones, one_div, ENNReal.ofReal_inv_of_pos Real.pi_pos]
  simp only [one_div]
end
end Erdos114Radius

open Erdos114Radius MeasureTheory Finset
open scoped ENNReal
set_option maxHeartbeats 0 in
theorem OMA.solution : OMA.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H3_R1_H4_R1_H2_R1_H1_R1_H2_R1.H1 := by
  intro m ξ A hA hc hU
  rw [← normEnergy] at hU
  refine ⟨?_, peeled_total_radius (Erdos114H3B.central_abs Erdos114H2Proof.pair_bound) ξ A hA hc hU⟩
  intro i
  by_cases hm : 2 ≤ m
  · have h := (centered_root_sharp_radius Erdos114H2Proof.pair_bound hm ξ hc i).trans hU
    have h' := (ENNReal.ofReal_le_ofReal_iff (by positivity : 0 ≤ (913/500:ℝ)*A)).mp h
    linarith
  · interval_cases m
    · exact Fin.elim0 i
    · have hz : ξ 0 = 0 := by simpa only [Fin.sum_univ_one] using hc
      fin_cases i
      simpa [hz] using hA.le
