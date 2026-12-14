import OMAStatements.S_mo_67995

namespace OMA.P_mo_67995

open MeasureTheory Filter Topology Set
open OMA.S_mo_67995

/-! ## Section 1: Parameter algebra, the denominator `denom`, and Schwinger identity -/

/-- Excess parameter `c = λ - ((a - 1)^2 + a^2 + a^2) > 0`. -/
def cParam (a lam : ℝ) : ℝ :=
  lam - ((a - 1) ^ 2 + a ^ 2 + a ^ 2)

lemma cParam_pos {a lam : ℝ} (h : (a - 1) ^ 2 + a ^ 2 + a ^ 2 < lam) :
    0 < cParam a lam :=
  sub_pos.mpr h

lemma kappa_sq {a lam : ℝ} (h : (a - 1) ^ 2 + a ^ 2 + a ^ 2 < lam) :
    (kappa a lam) ^ 2 = (2 / 3 : ℝ) * (cParam a lam + 2 / 3) := by
  have hc : 0 < cParam a lam := cParam_pos h
  have heq : (2 / 3 : ℝ) * (lam - 3 * (a - 1 / 3) ^ 2) = (2 / 3 : ℝ) * (cParam a lam + 2 / 3) := by
    unfold cParam; ring
  unfold kappa
  rw [heq, Real.sq_sqrt (by linarith)]

lemma two_thirds_lt_kappa {a lam : ℝ} (h : (a - 1) ^ 2 + a ^ 2 + a ^ 2 < lam) :
    (2 / 3 : ℝ) < kappa a lam := by
  have hc : 0 < cParam a lam := cParam_pos h
  have hsq : ((2 / 3 : ℝ)) ^ 2 < (kappa a lam) ^ 2 := by
    rw [kappa_sq h]; linarith
  nlinarith [show (0 : ℝ) ≤ kappa a lam from Real.sqrt_nonneg _]

lemma kappa_pos {a lam : ℝ} (h : (a - 1) ^ 2 + a ^ 2 + a ^ 2 < lam) :
    0 < kappa a lam :=
  lt_trans (by norm_num) (two_thirds_lt_kappa h)

/-- The denominator `D(z₁, z₂)` of the Fourier integrand. -/
noncomputable def denom (a lam z₁ z₂ : ℝ) : ℂ :=
  (lam : ℂ) -
    (((a : ℂ) - 1 + Complex.I * (z₁ : ℂ) + Complex.I * (z₂ : ℂ)) ^ 2 +
      ((a : ℂ) - Complex.I * (z₁ : ℂ)) ^ 2 +
      ((a : ℂ) - Complex.I * (z₂ : ℂ)) ^ 2)

lemma denom_eq (a lam z₁ z₂ : ℝ) :
    denom a lam z₁ z₂ =
      ((cParam a lam + 2 * z₁ ^ 2 + 2 * z₁ * z₂ + 2 * z₂ ^ 2 : ℝ) : ℂ) +
        ((2 * (z₁ + z₂) : ℝ) : ℂ) * Complex.I := by
  unfold denom cParam
  push_cast
  ring_nf
  rw [Complex.I_sq]
  ring

lemma denom_re (a lam z₁ z₂ : ℝ) :
    (denom a lam z₁ z₂).re = cParam a lam + 2 * z₁ ^ 2 + 2 * z₁ * z₂ + 2 * z₂ ^ 2 := by
  rw [denom_eq]
  rw [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    Complex.I_re, Complex.I_im]
  ring

lemma denom_im (a lam z₁ z₂ : ℝ) :
    (denom a lam z₁ z₂).im = 2 * (z₁ + z₂) := by
  rw [denom_eq]
  rw [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
    Complex.I_re, Complex.I_im]
  ring

lemma quad_ge_sum_sq (z₁ z₂ : ℝ) :
    z₁ ^ 2 + z₂ ^ 2 ≤ 2 * z₁ ^ 2 + 2 * z₁ * z₂ + 2 * z₂ ^ 2 := by
  nlinarith [sq_nonneg (z₁ + z₂)]

lemma cParam_le_denom_re (a lam z₁ z₂ : ℝ) :
    cParam a lam ≤ (denom a lam z₁ z₂).re := by
  rw [denom_re]
  nlinarith [quad_ge_sum_sq z₁ z₂, sq_nonneg z₁, sq_nonneg z₂]

lemma denom_re_pos {a lam : ℝ} (h : (a - 1) ^ 2 + a ^ 2 + a ^ 2 < lam) (z₁ z₂ : ℝ) :
    0 < (denom a lam z₁ z₂).re :=
  lt_of_lt_of_le (cParam_pos h) (cParam_le_denom_re a lam z₁ z₂)

lemma cParam_le_norm_denom (a lam z₁ z₂ : ℝ) :
    cParam a lam ≤ ‖denom a lam z₁ z₂‖ := by
  calc cParam a lam ≤ (denom a lam z₁ z₂).re := cParam_le_denom_re a lam z₁ z₂
    _ ≤ |(denom a lam z₁ z₂).re| := le_abs_self _
    _ ≤ ‖denom a lam z₁ z₂‖ := Complex.abs_re_le_norm _

/-- Schwinger identity: for `Re(w) > 0` and any `ε : ℝ`,
`∫_{ε}^{∞} exp(-t * w) dt = exp(-ε * w) / w`. -/
lemma integral_cexp_neg_mul_Ioi {w : ℂ} (hw : 0 < w.re) (ε : ℝ) :
    ∫ t in Ioi ε, Complex.exp (-(t : ℂ) * w) = Complex.exp (-(ε : ℂ) * w) / w := by
  have hw0 : w ≠ 0 := by
    intro h0; rw [h0] at hw; simp at hw
  let F : ℝ → ℂ := fun t => -Complex.exp (-(t : ℂ) * w) / w
  have hderiv : ∀ t ∈ Ici ε, HasDerivAt F (Complex.exp (-(t : ℂ) * w)) t := by
    intro t _
    have h1 : HasDerivAt (fun x : ℝ => -(x : ℂ) * w) (-w) t := by
      simpa using ((Complex.ofRealCLM.hasDerivAt (x := t)).neg.mul_const w)
    have h2 : HasDerivAt (fun x : ℝ => -Complex.exp (-(x : ℂ) * w))
        (-(Complex.exp (-(t : ℂ) * w) * (-w))) t :=
      (h1.cexp).neg
    have h3 : HasDerivAt F ((-(Complex.exp (-(t : ℂ) * w) * (-w))) / w) t :=
      h2.div_const w
    convert h3 using 1
    field_simp
  have htend : Tendsto F atTop (nhds 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have hnorm : ∀ t : ℝ, ‖F t‖ = Real.exp (-w.re * t) / ‖w‖ := by
      intro t
      dsimp only [F]
      rw [norm_div, norm_neg, Complex.norm_exp]
      congr 1
      simp [mul_comm]
    simp_rw [hnorm]
    have h1 : Tendsto (fun t : ℝ => Real.exp (-w.re * t)) atTop (nhds 0) := by
      refine Real.tendsto_exp_atBot.comp ?_
      exact (Tendsto.const_mul_atTop_of_neg (neg_lt_zero.mpr hw) tendsto_id)
    simpa using h1.div_const ‖w‖
  have hint : IntegrableOn (fun t : ℝ => Complex.exp (-(t : ℂ) * w)) (Ioi ε) := by
    have hnorm_eq : ∀ t : ℝ, ‖Complex.exp (-(t : ℂ) * w)‖ = Real.exp (-w.re * t) := by
      intro t
      rw [Complex.norm_exp]
      congr 1
      simp [mul_comm]
    refine Integrable.mono' (g := fun t : ℝ => Real.exp (-w.re * t)) ?_ ?_ ?_
    · exact integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hw) ε
    · exact (Continuous.aestronglyMeasurable (by fun_prop))
    · exact Eventually.of_forall fun t => (hnorm_eq t).le
  have hmain := integral_Ioi_of_hasDerivAt_of_tendsto' hderiv hint htend
  dsimp only [F] at hmain
  rw [hmain]
  ring

/-! ## Section 2: Modified Bessel function `besselK0` -/

lemma cosh_ge_one_add_half_sq (t : ℝ) : 1 + t ^ 2 / 2 ≤ Real.cosh t := by
  suffices h : ∀ x : ℝ, 0 ≤ x → 1 + x ^ 2 / 2 ≤ Real.cosh x by
    rcases le_total 0 t with ht | ht
    · exact h t ht
    · have := h (-t) (neg_nonneg.mpr ht)
      rwa [Real.cosh_neg, neg_sq] at this
  intro x hx
  have h1 : ∀ y : ℝ, 0 ≤ y → y ≤ Real.sinh y := by
    intro y hy
    have hmono : MonotoneOn (fun s : ℝ => Real.sinh s - s) (Ici 0) := by
      apply monotoneOn_of_deriv_nonneg (convex_Ici 0)
      · exact (Real.continuous_sinh.sub continuous_id).continuousOn
      · exact (Real.differentiable_sinh.sub differentiable_id).differentiableOn
      · intro s _
        have hd : HasDerivAt (fun u : ℝ => Real.sinh u - u) (Real.cosh s - 1) s :=
          (Real.hasDerivAt_sinh s).sub (hasDerivAt_id s)
        rw [hd.deriv]
        linarith [Real.one_le_cosh s]
    have h0 := hmono (mem_Ici.mpr (le_refl 0)) (mem_Ici.mpr hy) hy
    simp only [Real.sinh_zero, sub_zero] at h0
    linarith
  have hmono2 : MonotoneOn (fun s : ℝ => Real.cosh s - (1 + s ^ 2 / 2)) (Ici 0) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici 0)
    · exact (Real.continuous_cosh.sub (by fun_prop)).continuousOn
    · exact (Real.differentiable_cosh.sub (by fun_prop)).differentiableOn
    · intro s hs
      have hsq : HasDerivAt (fun u : ℝ => 1 + u ^ 2 / 2) s s := by
        have h2 : HasDerivAt (fun u : ℝ => u ^ 2 / 2) ((2 * s ^ (2 - 1)) / 2) s :=
          (hasDerivAt_pow 2 s).div_const 2
        have h3 : HasDerivAt (fun u : ℝ => 1 + u ^ 2 / 2) ((2 * s ^ (2 - 1)) / 2) s :=
          h2.const_add 1
        convert h3 using 1; ring
      have hd : HasDerivAt (fun u : ℝ => Real.cosh u - (1 + u ^ 2 / 2)) (Real.sinh s - s) s :=
        (Real.hasDerivAt_cosh s).sub hsq
      rw [hd.deriv]
      have hs0 : 0 ≤ s := le_of_lt (by simpa [interior_Ici] using hs)
      linarith [h1 s hs0]
  have := hmono2 (mem_Ici.mpr (le_refl 0)) hx hx
  simp at this
  linarith

lemma cosh_le_two_on_Icc {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) : Real.cosh t ≤ 2 := by
  have he1 : Real.exp 1 ≤ 3 := by linarith [Real.exp_one_lt_d9]
  have het : Real.exp t ≤ 3 := (Real.exp_le_exp.mpr ht1).trans he1
  have hent : Real.exp (-t) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
  rw [Real.cosh_eq]
  linarith

lemma cosh_le_one_add_sq {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    Real.cosh t ≤ 1 + t ^ 2 := by
  have h1 : ∀ y : ℝ, 0 ≤ y → y ≤ 1 → Real.sinh y ≤ 2 * y := by
    intro y hy0 hy1
    have hmono : MonotoneOn (fun s : ℝ => 2 * s - Real.sinh s) (Icc 0 1) := by
      apply monotoneOn_of_deriv_nonneg (convex_Icc 0 1)
      · exact ((continuous_const.mul continuous_id).sub Real.continuous_sinh).continuousOn
      · exact ((differentiable_const _ |>.mul differentiable_id).sub Real.differentiable_sinh).differentiableOn
      · intro s hs
        rw [interior_Icc] at hs
        have hlin : HasDerivAt (fun u : ℝ => 2 * u) 2 s := by
          simpa using (hasDerivAt_id s).const_mul (2 : ℝ)
        have hd : HasDerivAt (fun u : ℝ => 2 * u - Real.sinh u) (2 - Real.cosh s) s :=
          hlin.sub (Real.hasDerivAt_sinh s)
        rw [hd.deriv]
        linarith [cosh_le_two_on_Icc hs.1.le hs.2.le]
    have := hmono ⟨le_refl 0, by norm_num⟩ ⟨hy0, hy1⟩ hy0
    simp at this
    linarith
  have hmono2 : MonotoneOn (fun s : ℝ => 1 + s ^ 2 - Real.cosh s) (Icc 0 1) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc 0 1)
    · exact ((by fun_prop : Continuous fun s : ℝ => 1 + s ^ 2).sub Real.continuous_cosh).continuousOn
    · exact ((by fun_prop : Differentiable ℝ fun s : ℝ => 1 + s ^ 2).sub Real.differentiable_cosh).differentiableOn
    · intro s hs
      rw [interior_Icc] at hs
      have hsq : HasDerivAt (fun u : ℝ => 1 + u ^ 2) (2 * s) s := by
        have h2 := (hasDerivAt_pow 2 s).const_add (1 : ℝ)
        simpa using h2
      have hd : HasDerivAt (fun u : ℝ => 1 + u ^ 2 - Real.cosh u) (2 * s - Real.sinh s) s :=
        hsq.sub (Real.hasDerivAt_cosh s)
      rw [hd.deriv]
      linarith [h1 s hs.1.le hs.2.le]
  have := hmono2 ⟨le_refl 0, by norm_num⟩ ⟨ht0, ht1⟩ ht0
  simp at this
  linarith

lemma cosh_le_one_add_half_sq_add_pow_four {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    Real.cosh t ≤ 1 + t ^ 2 / 2 + t ^ 4 := by
  have h1 : ∀ y : ℝ, 0 ≤ y → y ≤ 1 → Real.sinh y ≤ y + y ^ 3 := by
    intro y hy0 hy1
    have hmono : MonotoneOn (fun s : ℝ => s + s ^ 3 - Real.sinh s) (Icc 0 1) := by
      apply monotoneOn_of_deriv_nonneg (convex_Icc 0 1)
      · exact ((by fun_prop : Continuous fun s : ℝ => s + s ^ 3).sub Real.continuous_sinh).continuousOn
      · exact ((by fun_prop : Differentiable ℝ fun s : ℝ => s + s ^ 3).sub Real.differentiable_sinh).differentiableOn
      · intro s hs
        rw [interior_Icc] at hs
        have hcube : HasDerivAt (fun u : ℝ => u + u ^ 3) (1 + 3 * s ^ 2) s := by
          have h3 := (hasDerivAt_id' s).fun_add (hasDerivAt_pow 3 s)
          have hval : (1 : ℝ) + ((3 : ℕ) : ℝ) * s ^ (3 - 1) = 1 + 3 * s ^ 2 := by norm_num
          rwa [hval] at h3
        have hd : HasDerivAt (fun u : ℝ => u + u ^ 3 - Real.sinh u)
            (1 + 3 * s ^ 2 - Real.cosh s) s :=
          hcube.sub (Real.hasDerivAt_sinh s)
        rw [hd.deriv]
        have hc := cosh_le_one_add_sq hs.1.le hs.2.le
        nlinarith [sq_nonneg s]
    have := hmono ⟨le_refl 0, by norm_num⟩ ⟨hy0, hy1⟩ hy0
    simp at this
    linarith
  have hmono2 : MonotoneOn (fun s : ℝ => 1 + s ^ 2 / 2 + s ^ 4 - Real.cosh s) (Icc 0 1) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc 0 1)
    · exact ((by fun_prop : Continuous fun s : ℝ => 1 + s ^ 2 / 2 + s ^ 4).sub Real.continuous_cosh).continuousOn
    · exact ((by fun_prop : Differentiable ℝ fun s : ℝ => 1 + s ^ 2 / 2 + s ^ 4).sub Real.differentiable_cosh).differentiableOn
    · intro s hs
      rw [interior_Icc] at hs
      have h2 : HasDerivAt (fun u : ℝ => 1 + u ^ 2 / 2) s s := by
        have h2' := ((hasDerivAt_pow 2 s).div_const 2).const_add (1 : ℝ)
        have hval : ((2 : ℕ) : ℝ) * s ^ (2 - 1) / 2 = s := by norm_num
        rwa [hval] at h2'
      have h4 : HasDerivAt (fun u : ℝ => u ^ 4) (4 * s ^ 3) s := by
        simpa using hasDerivAt_pow 4 s
      have hd : HasDerivAt (fun u : ℝ => 1 + u ^ 2 / 2 + u ^ 4 - Real.cosh u)
          (s + 4 * s ^ 3 - Real.sinh s) s :=
        (h2.add h4).sub (Real.hasDerivAt_cosh s)
      rw [hd.deriv]
      have hsh := h1 s hs.1.le hs.2.le
      nlinarith [pow_nonneg hs.1.le 3]
  have := hmono2 ⟨le_refl 0, by norm_num⟩ ⟨ht0, ht1⟩ ht0
  simp at this
  linarith

lemma integrableOn_exp_neg_mul_cosh {r : ℝ} (hr : 0 < r) :
    IntegrableOn (fun t : ℝ => Real.exp (-r * Real.cosh t)) (Ioi 0) := by
  have hdom : IntegrableOn (fun t : ℝ => Real.exp (-r) * Real.exp (-(r / 2) * t ^ 2)) (Ioi 0) := by
    exact (integrableOn_Ioi_exp_neg_mul_sq_iff.mpr (half_pos hr)).const_mul _
  refine Integrable.mono' hdom (Continuous.aestronglyMeasurable (by fun_prop)) ?_
  refine Eventually.of_forall fun t => ?_
  rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), ← Real.exp_add]
  apply Real.exp_le_exp.mpr
  nlinarith [cosh_ge_one_add_half_sq t]

lemma integrable_exp_neg_mul_cosh {r : ℝ} (hr : 0 < r) :
    Integrable (fun t : ℝ => Real.exp (-r * Real.cosh t)) := by
  have hdom : Integrable (fun t : ℝ => Real.exp (-r) * Real.exp (-(r / 2) * t ^ 2)) := by
    exact (integrable_exp_neg_mul_sq (half_pos hr)).const_mul _
  refine Integrable.mono' hdom (Continuous.aestronglyMeasurable (by fun_prop)) ?_
  refine Eventually.of_forall fun t => ?_
  rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), ← Real.exp_add]
  apply Real.exp_le_exp.mpr
  nlinarith [cosh_ge_one_add_half_sq t]

lemma besselK0_anti {r₁ r₂ : ℝ} (hr₁ : 0 < r₁) (hle : r₁ ≤ r₂) :
    besselK0 r₂ ≤ besselK0 r₁ := by
  have hr₂ : 0 < r₂ := lt_of_lt_of_le hr₁ hle
  unfold besselK0
  refine setIntegral_mono_on (integrableOn_exp_neg_mul_cosh hr₂)
    (integrableOn_exp_neg_mul_cosh hr₁) measurableSet_Ioi fun t _ => ?_
  apply Real.exp_le_exp.mpr
  have hc : 0 ≤ Real.cosh t := le_trans (by norm_num) (Real.one_le_cosh t)
  nlinarith

lemma besselK0_le {r : ℝ} (hr : 0 < r) :
    besselK0 r ≤ Real.sqrt (Real.pi / (2 * r)) * Real.exp (-r) := by
  unfold besselK0
  have h1 : ∫ t in Ioi (0 : ℝ), Real.exp (-r * Real.cosh t) ≤
      ∫ t in Ioi (0 : ℝ), Real.exp (-r) * Real.exp (-(r / 2) * t ^ 2) := by
    refine setIntegral_mono_on (integrableOn_exp_neg_mul_cosh hr)
      ((integrableOn_Ioi_exp_neg_mul_sq_iff.mpr (half_pos hr)).const_mul _)
      measurableSet_Ioi fun t _ => ?_
    rw [← Real.exp_add]
    apply Real.exp_le_exp.mpr
    nlinarith [cosh_ge_one_add_half_sq t]
  rw [integral_const_mul, integral_gaussian_Ioi (r / 2)] at h1
  have hsqrt : Real.sqrt (Real.pi / (r / 2)) / 2 = Real.sqrt (Real.pi / (2 * r)) := by
    have h2 : (2 : ℝ) = Real.sqrt 4 := by norm_num
    rw [h2, ← Real.sqrt_div (by positivity)]
    congr 1
    field_simp
    ring
  rw [hsqrt] at h1
  linarith

lemma besselK0_ge {r : ℝ} (hr : 0 < r) :
    Real.exp (-1) / Real.sqrt (1 + r) * Real.exp (-r) ≤ besselK0 r := by
  unfold besselK0
  let δ : ℝ := 1 / Real.sqrt (1 + r)
  have hsqrt_pos : 0 < Real.sqrt (1 + r) := Real.sqrt_pos.mpr (by linarith)
  have hsqrt_ge_one : 1 ≤ Real.sqrt (1 + r) := by
    rw [Real.le_sqrt (by norm_num) (by linarith)]; linarith
  have hδ_pos : 0 < δ := div_pos one_pos hsqrt_pos
  have hδ_le_one : δ ≤ 1 := div_le_one_of_le₀ hsqrt_ge_one hsqrt_pos.le
  have hsub : Ioo (0 : ℝ) δ ⊆ Ioi (0 : ℝ) := fun t ht => ht.1
  have h1 : ∫ t in Ioo (0 : ℝ) δ, Real.exp (-(r + 1)) ≤
      ∫ t in Ioo (0 : ℝ) δ, Real.exp (-r * Real.cosh t) := by
    refine setIntegral_mono_on (integrableOn_const (by simp))
      ((integrableOn_exp_neg_mul_cosh hr).mono_set hsub) measurableSet_Ioo fun t ht => ?_
    apply Real.exp_le_exp.mpr
    have hc := cosh_le_one_add_sq ht.1.le (ht.2.le.trans hδ_le_one)
    have ht2 : t ^ 2 ≤ 1 / (1 + r) := by
      calc t ^ 2 ≤ δ ^ 2 := by nlinarith [ht.1, ht.2]
        _ = 1 / (1 + r) := by
            dsimp only [δ]
            rw [div_pow, one_pow, Real.sq_sqrt (by linarith)]
    have hmul : r * t ^ 2 ≤ 1 := by
      calc r * t ^ 2 ≤ r * (1 / (1 + r)) := mul_le_mul_of_nonneg_left ht2 hr.le
        _ = r / (1 + r) := by ring
        _ ≤ 1 := (div_le_one (by linarith)).mpr (by linarith)
    nlinarith
  have h2 : ∫ t in Ioo (0 : ℝ) δ, Real.exp (-r * Real.cosh t) ≤
      ∫ t in Ioi (0 : ℝ), Real.exp (-r * Real.cosh t) :=
    setIntegral_mono_set (integrableOn_exp_neg_mul_cosh hr)
      (Eventually.of_forall fun t => (Real.exp_pos _).le)
      (Eventually.of_forall hsub)
  have hconst : ∫ t in Ioo (0 : ℝ) δ, Real.exp (-(r + 1)) = δ * Real.exp (-(r + 1)) := by
    rw [setIntegral_const, smul_eq_mul, Measure.real_def, Real.volume_Ioo,
      ENNReal.toReal_ofReal (by linarith)]
    ring
  have hfinal : δ * Real.exp (-(r + 1)) = Real.exp (-1) / Real.sqrt (1 + r) * Real.exp (-r) := by
    dsimp only [δ]
    rw [show -(r + 1) = -1 + -r by ring, Real.exp_add]
    ring
  linarith

lemma besselK0_pos {r : ℝ} (hr : 0 < r) : 0 < besselK0 r :=
  lt_of_lt_of_le (by positivity) (besselK0_ge hr)

lemma besselK0_nonneg (r : ℝ) : 0 ≤ besselK0 r := by
  unfold besselK0
  exact setIntegral_nonneg measurableSet_Ioi fun _ _ => (Real.exp_pos _).le

/-- Substitution `x = exp y` over all of `ℝ` into `Ioi 0`. -/
lemma integral_comp_exp_univ {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (g : ℝ → E) :
    ∫ y : ℝ, Real.exp y • g (Real.exp y) = ∫ x in Ioi (0 : ℝ), g x := by
  have himg : Real.exp '' (Set.univ : Set ℝ) = Ioi (0 : ℝ) := by
    rw [Set.image_univ, Real.range_exp]
  rw [← himg, integral_image_eq_integral_abs_deriv_smul MeasurableSet.univ
    (fun x _ => (Real.hasDerivAt_exp x).hasDerivWithinAt)
    (fun x _ y _ h => Real.exp_injective h) g]
  rw [setIntegral_univ]
  refine integral_congr_ae (Eventually.of_forall fun y => ?_)
  dsimp only
  rw [abs_of_pos (Real.exp_pos y)]

/-- Schwinger representation of `2 * K₀(2 √(α β))`:
`∫_{0}^{∞} t⁻¹ exp(-α t - β / t) dt = 2 * besselK0 (2 √(α β))`. -/
lemma integral_inv_mul_exp_neg_eq_two_besselK0 {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) :
    ∫ t in Ioi (0 : ℝ), t⁻¹ * Real.exp (-α * t - β / t) =
      2 * besselK0 (2 * Real.sqrt (α * β)) := by
  let c : ℝ := Real.sqrt (β / α)
  have hc_pos : 0 < c := Real.sqrt_pos.mpr (div_pos hβ hα)
  have h1 : ∫ t in Ioi (0 : ℝ), t⁻¹ * Real.exp (-α * t - β / t) =
      ∫ y : ℝ, Real.exp (-2 * Real.sqrt (α * β) * Real.cosh y) := by
    have hmul : ∫ t in Ioi (0 : ℝ), t⁻¹ * Real.exp (-α * t - β / t) =
        ∫ u in Ioi (0 : ℝ), u⁻¹ * Real.exp (-α * (c * u) - β / (c * u)) := by
      have hscale := integral_comp_mul_left_Ioi
        (fun t : ℝ => t⁻¹ * Real.exp (-α * t - β / t)) 0 hc_pos
      rw [mul_zero, smul_eq_mul] at hscale
      have hscale' : c * ∫ u in Ioi (0 : ℝ), (c * u)⁻¹ * Real.exp (-α * (c * u) - β / (c * u)) =
          ∫ t in Ioi (0 : ℝ), t⁻¹ * Real.exp (-α * t - β / t) := by
        rw [hscale, mul_inv_cancel_left₀ hc_pos.ne']
      rw [← hscale', ← integral_const_mul]
      refine setIntegral_congr_fun measurableSet_Ioi fun u _ => ?_
      field_simp [hc_pos.ne']
    rw [hmul, ← integral_comp_exp_univ]
    refine integral_congr_ae (Eventually.of_forall fun y => ?_)
    dsimp only
    rw [smul_eq_mul, ← mul_assoc, mul_inv_cancel₀ (Real.exp_pos y).ne', one_mul]
    congr 1
    have hαc : α * c = Real.sqrt (α * β) := by
      have hsq : (α * c) ^ 2 = (Real.sqrt (α * β)) ^ 2 := by
        dsimp only [c]
        rw [mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]
        field_simp
      nlinarith [sq_nonneg (α * c - Real.sqrt (α * β)), mul_pos hα hc_pos, Real.sqrt_nonneg (α * β)]
    have hβc : β / c = Real.sqrt (α * β) := by
      have hsq : (β / c) ^ 2 = (Real.sqrt (α * β)) ^ 2 := by
        dsimp only [c]
        rw [div_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]
        field_simp
      nlinarith [sq_nonneg (β / c - Real.sqrt (α * β)), div_pos hβ hc_pos, Real.sqrt_nonneg (α * β)]
    rw [Real.cosh_eq]
    have hdiv : β / (c * Real.exp y) = (β / c) * Real.exp (-y) := by
      rw [Real.exp_neg]; field_simp
    have h1' : -α * (c * Real.exp y) = -(α * c) * Real.exp y := by ring
    rw [h1', hαc, hdiv, hβc]
    ring
  rw [h1]
  have hint : Integrable (fun y : ℝ => Real.exp (-2 * Real.sqrt (α * β) * Real.cosh y)) := by
    simpa [neg_mul] using integrable_exp_neg_mul_cosh (r := 2 * Real.sqrt (α * β)) (by positivity)
  have hsplit := integral_add_compl (s := Ioi (0 : ℝ)) measurableSet_Ioi hint
  have hneg : ∫ y in (Ioi (0 : ℝ))ᶜ, Real.exp (-2 * Real.sqrt (α * β) * Real.cosh y) =
      ∫ y in Ioi (0 : ℝ), Real.exp (-2 * Real.sqrt (α * β) * Real.cosh y) := by
    rw [compl_Ioi]
    have hcmp := integral_comp_neg_Ioi (0 : ℝ)
      (fun y : ℝ => Real.exp (-2 * Real.sqrt (α * β) * Real.cosh y))
    rw [neg_zero] at hcmp
    rw [← hcmp]
    refine setIntegral_congr_fun measurableSet_Ioi fun y _ => ?_
    simp [Real.cosh_neg]
  rw [hneg] at hsplit
  unfold besselK0
  simp_rw [neg_mul] at hsplit ⊢
  linarith

lemma integrableOn_inv_mul_exp_neg {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) :
    IntegrableOn (fun t : ℝ => t⁻¹ * Real.exp (-α * t - β / t)) (Ioi (0 : ℝ)) := by
  let c : ℝ := Real.sqrt (β / α)
  have hc_pos : 0 < c := Real.sqrt_pos.mpr (div_pos hβ hα)
  have himg : Real.exp '' (Set.univ : Set ℝ) = Ioi (0 : ℝ) := by
    rw [Set.image_univ, Real.range_exp]
  -- First show `u ↦ u⁻¹ * exp(-α c u - β / (c u))` is integrable on `Ioi 0` via `u = exp y`
  have h1 : IntegrableOn (fun u : ℝ => u⁻¹ * Real.exp (-α * (c * u) - β / (c * u))) (Ioi 0) := by
    rw [← himg]
    rw [integrableOn_image_iff_integrableOn_abs_deriv_smul MeasurableSet.univ
      (fun x _ => (Real.hasDerivAt_exp x).hasDerivWithinAt)
      (fun x _ y _ h => Real.exp_injective h)]
    rw [integrableOn_univ]
    have hint := integrable_exp_neg_mul_cosh (r := 2 * Real.sqrt (α * β)) (by positivity)
    refine hint.congr (Eventually.of_forall fun y => ?_)
    dsimp only
    rw [abs_of_pos (Real.exp_pos y), smul_eq_mul, ← mul_assoc,
      mul_inv_cancel₀ (Real.exp_pos y).ne', one_mul]
    congr 1
    have hαc : α * c = Real.sqrt (α * β) := by
      have hsq : (α * c) ^ 2 = (Real.sqrt (α * β)) ^ 2 := by
        dsimp only [c]
        rw [mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]
        field_simp
      nlinarith [sq_nonneg (α * c - Real.sqrt (α * β)), mul_pos hα hc_pos, Real.sqrt_nonneg (α * β)]
    have hβc : β / c = Real.sqrt (α * β) := by
      have hsq : (β / c) ^ 2 = (Real.sqrt (α * β)) ^ 2 := by
        dsimp only [c]
        rw [div_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]
        field_simp
      nlinarith [sq_nonneg (β / c - Real.sqrt (α * β)), div_pos hβ hc_pos, Real.sqrt_nonneg (α * β)]
    rw [Real.cosh_eq]
    have hdiv : β / (c * Real.exp y) = (β / c) * Real.exp (-y) := by
      rw [Real.exp_neg]; field_simp
    have h1' : -α * (c * Real.exp y) = -(α * c) * Real.exp y := by ring
    rw [h1', hαc, hdiv, hβc]
    ring
  -- Now rescale `t = c * u`
  have himg2 : (fun u : ℝ => c * u) '' Ioi (0 : ℝ) = Ioi (0 : ℝ) := by
    ext t
    simp only [mem_image, mem_Ioi]
    constructor
    · rintro ⟨u, hu, rfl⟩; exact mul_pos hc_pos hu
    · intro ht; exact ⟨t / c, div_pos ht hc_pos, mul_div_cancel₀ t hc_pos.ne'⟩
  rw [← himg2]
  rw [integrableOn_image_iff_integrableOn_abs_deriv_smul measurableSet_Ioi
    (fun x _ => by simpa using ((hasDerivAt_id x).const_mul c).hasDerivWithinAt)
    (fun x _ y _ h => mul_left_cancel₀ hc_pos.ne' h)]
  refine h1.congr_fun (fun u _ => ?_) measurableSet_Ioi
  dsimp only
  rw [abs_of_pos hc_pos, smul_eq_mul]
  field_simp [hc_pos.ne']

lemma tendsto_sqrt_mul_exp_mul_besselK0 :
    Tendsto (fun r : ℝ => Real.sqrt r * Real.exp r * besselK0 r) atTop
      (nhds (Real.sqrt (Real.pi / 2))) := by
  have heq : ∀ᶠ r : ℝ in atTop,
      Real.sqrt r * Real.exp r * besselK0 r =
        ∫ x in Ioi (0 : ℝ), Real.exp (-r * (Real.cosh (x / Real.sqrt r) - 1)) := by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with r hr
    have hsr : 0 < Real.sqrt r := Real.sqrt_pos.mpr hr
    have h1 : Real.exp r * besselK0 r =
        ∫ t in Ioi (0 : ℝ), Real.exp (-r * (Real.cosh t - 1)) := by
      unfold besselK0
      rw [← integral_const_mul]
      refine setIntegral_congr_fun measurableSet_Ioi fun t _ => ?_
      rw [← Real.exp_add]
      congr 1; ring
    rw [mul_assoc, h1]
    have hscale := integral_comp_mul_left_Ioi
      (fun t : ℝ => Real.exp (-r * (Real.cosh t - 1))) 0 (inv_pos.mpr hsr)
    rw [mul_zero, inv_inv, smul_eq_mul] at hscale
    rw [← hscale]
    refine setIntegral_congr_fun measurableSet_Ioi fun x _ => ?_
    rw [inv_mul_eq_div]
  refine Tendsto.congr' (EventuallyEq.symm heq) ?_
  have hgauss : ∫ x in Ioi (0 : ℝ), Real.exp (-(1 / 2 : ℝ) * x ^ 2) = Real.sqrt (Real.pi / 2) := by
    rw [integral_gaussian_Ioi (1 / 2)]
    have h2 : (2 : ℝ) = Real.sqrt 4 := by norm_num
    rw [h2, ← Real.sqrt_div (by positivity)]
    congr 1; ring
  rw [← hgauss]
  refine tendsto_integral_filter_of_dominated_convergence
    (fun x : ℝ => Real.exp (-(1 / 2 : ℝ) * x ^ 2)) ?_ ?_ ?_ ?_
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with r _
    exact Continuous.aestronglyMeasurable (by fun_prop)
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with r hr
    refine Eventually.of_forall fun x => ?_
    rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    apply Real.exp_le_exp.mpr
    have hc := cosh_ge_one_add_half_sq (x / Real.sqrt r)
    have hsq : (x / Real.sqrt r) ^ 2 = x ^ 2 / r := by
      rw [div_pow, Real.sq_sqrt hr.le]
    rw [hsq] at hc
    have hmul : r * (x ^ 2 / r / 2) = (1 / 2 : ℝ) * x ^ 2 := by field_simp
    nlinarith
  · exact integrableOn_Ioi_exp_neg_mul_sq_iff.mpr (by norm_num)
  · filter_upwards [self_mem_ae_restrict measurableSet_Ioi] with x hx
    have hx0 : 0 < x := hx
    apply Real.continuous_exp.continuousAt.tendsto.comp
    have hsq_tend : Tendsto (fun r : ℝ => -((1 / 2 : ℝ) * x ^ 2) - x ^ 4 / r) atTop
        (nhds (-(1 / 2 : ℝ) * x ^ 2)) := by
      have h0 : Tendsto (fun r : ℝ => x ^ 4 / r) atTop (nhds 0) :=
        tendsto_const_nhds.div_atTop tendsto_id
      simpa using tendsto_const_nhds.sub h0
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hsq_tend tendsto_const_nhds ?_ ?_
    · filter_upwards [eventually_ge_atTop (max 1 (x ^ 2))] with r hr
      have hr1 : 1 ≤ r := le_trans (le_max_left _ _) hr
      have hrx : x ^ 2 ≤ r := le_trans (le_max_right _ _) hr
      have hsr_pos : 0 < Real.sqrt r := Real.sqrt_pos.mpr (by linarith)
      have hx_le : x / Real.sqrt r ≤ 1 := by
        rw [div_le_one hsr_pos]
        exact Real.le_sqrt_of_sq_le hrx
      have hc := cosh_le_one_add_half_sq_add_pow_four (div_nonneg hx0.le hsr_pos.le) hx_le
      have h2 : (x / Real.sqrt r) ^ 2 = x ^ 2 / r := by
        rw [div_pow, Real.sq_sqrt (by linarith)]
      have h4 : (x / Real.sqrt r) ^ 4 = x ^ 4 / r ^ 2 := by
        rw [div_pow, show (Real.sqrt r) ^ 4 = ((Real.sqrt r) ^ 2) ^ 2 by ring,
          Real.sq_sqrt (by linarith)]
      rw [h2, h4] at hc
      have hmul1 : r * (x ^ 2 / r / 2) = (1 / 2 : ℝ) * x ^ 2 := by field_simp
      have hmul2 : r * (x ^ 4 / r ^ 2) = x ^ 4 / r := by field_simp
      nlinarith
    · filter_upwards [eventually_gt_atTop (0 : ℝ)] with r hr
      have hc := cosh_ge_one_add_half_sq (x / Real.sqrt r)
      have h2 : (x / Real.sqrt r) ^ 2 = x ^ 2 / r := by
        rw [div_pow, Real.sq_sqrt hr.le]
      rw [h2] at hc
      have hmul1 : r * (x ^ 2 / r / 2) = (1 / 2 : ℝ) * x ^ 2 := by field_simp
      nlinarith

/-! ## Section 3: Gamma exponential integral, decay bounds, and Dirichlet identity -/

lemma complex_Gamma_eq_exp_integral {s : ℂ} (hs : 0 < s.re) :
    Complex.Gamma s = ∫ y : ℝ, Complex.exp (s * (y : ℂ) - ((Real.exp y : ℝ) : ℂ)) := by
  rw [Complex.Gamma_eq_integral hs, Complex.GammaIntegral, ← integral_comp_exp_univ]
  refine integral_congr_ae (Eventually.of_forall fun y => ?_)
  dsimp only
  rw [Complex.real_smul]
  have hexp_pos : (0 : ℝ) < Real.exp y := Real.exp_pos y
  rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hexp_pos.ne')]
  rw [← Complex.ofReal_log hexp_pos.le, Real.log_exp]
  rw [Complex.ofReal_exp, Complex.ofReal_exp]
  rw [← Complex.exp_add, ← Complex.exp_add]
  congr 1
  simp only [Complex.ofReal_neg, Complex.ofReal_exp]
  ring

lemma real_Gamma_eq_exp_integral {a : ℝ} (ha : 0 < a) :
    Real.Gamma a = ∫ y : ℝ, Real.exp (a * y - Real.exp y) := by
  rw [Real.Gamma_eq_integral ha, ← integral_comp_exp_univ]
  refine integral_congr_ae (Eventually.of_forall fun y => ?_)
  dsimp only
  rw [smul_eq_mul, Real.rpow_def_of_pos (Real.exp_pos y), Real.log_exp]
  rw [← Real.exp_add, ← Real.exp_add]
  congr 1; ring

lemma integrable_exp_mul_sub_exp {a : ℝ} (ha : 0 < a) :
    Integrable (fun y : ℝ => Real.exp (a * y - Real.exp y)) := by
  have hint : IntegrableOn (fun x : ℝ => Real.exp (-x) * x ^ (a - 1)) (Ioi 0) :=
    Real.GammaIntegral_convergent ha
  have hiff : IntegrableOn (fun y : ℝ => Real.exp y • (Real.exp (-Real.exp y) * (Real.exp y) ^ (a - 1)))
      (Set.univ : Set ℝ) ↔ IntegrableOn (fun x : ℝ => Real.exp (-x) * x ^ (a - 1)) (Ioi 0) := by
    have himg : Real.exp '' (Set.univ : Set ℝ) = Ioi (0 : ℝ) := by
      rw [Set.image_univ, Real.range_exp]
    rw [← himg]
    simpa [abs_of_pos (Real.exp_pos _)] using
      (integrableOn_image_iff_integrableOn_abs_deriv_smul MeasurableSet.univ
        (fun x _ => (Real.hasDerivAt_exp x).hasDerivWithinAt)
        (fun x _ y _ h => Real.exp_injective h)
        (fun x : ℝ => Real.exp (-x) * x ^ (a - 1))).symm
  have h1 := (integrableOn_univ.mp (hiff.mpr hint))
  refine h1.congr (Eventually.of_forall fun y => ?_)
  dsimp only
  rw [smul_eq_mul, Real.rpow_def_of_pos (Real.exp_pos y), Real.log_exp]
  rw [← Real.exp_add, ← Real.exp_add]
  congr 1; ring

lemma integrable_cexp_mul_sub_exp {s : ℂ} (hs : 0 < s.re) :
    Integrable (fun y : ℝ => Complex.exp (s * (y : ℂ) - ((Real.exp y : ℝ) : ℂ))) := by
  refine Integrable.mono' (integrable_exp_mul_sub_exp hs)
    (Continuous.aestronglyMeasurable (by fun_prop)) ?_
  refine Eventually.of_forall fun y => ?_
  rw [Complex.norm_exp]
  apply Real.exp_le_exp.mpr
  rw [Complex.sub_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.ofReal_re]
  linarith

lemma norm_complex_Gamma_le {a : ℝ} (ha : 0 < a) (y : ℝ) :
    ‖Complex.Gamma ((a : ℂ) + Complex.I * (y : ℂ))‖ ≤ Real.Gamma a := by
  have hs : 0 < ((a : ℂ) + Complex.I * (y : ℂ)).re := by simp [ha]
  rw [complex_Gamma_eq_exp_integral hs, real_Gamma_eq_exp_integral ha]
  calc ‖∫ t : ℝ, Complex.exp (((a : ℂ) + Complex.I * (y : ℂ)) * (t : ℂ) - ((Real.exp t : ℝ) : ℂ))‖
      ≤ ∫ t : ℝ, ‖Complex.exp (((a : ℂ) + Complex.I * (y : ℂ)) * (t : ℂ) - ((Real.exp t : ℝ) : ℂ))‖ :=
        norm_integral_le_integral_norm _
    _ = ∫ t : ℝ, Real.exp (a * t - Real.exp t) := by
        refine integral_congr_ae (Eventually.of_forall fun t => ?_)
        dsimp only
        rw [Complex.norm_exp]
        congr 1
        rw [Complex.sub_re, Complex.mul_re, Complex.add_re, Complex.ofReal_re, Complex.mul_re,
          Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im, Complex.ofReal_re,
          Complex.ofReal_im, Complex.ofReal_re]
        ring

lemma norm_complex_Gamma_le_div_sq {a : ℝ} (ha : 0 < a) (y : ℝ) :
    ‖Complex.Gamma ((a : ℂ) + Complex.I * (y : ℂ))‖ ≤ Real.Gamma (a + 2) / (a ^ 2 + y ^ 2) := by
  set s : ℂ := (a : ℂ) + Complex.I * (y : ℂ)
  have hs0 : s ≠ 0 := by
    intro h0
    have := congrArg Complex.re h0
    simp [s] at this
    linarith
  have hs1 : s + 1 ≠ 0 := by
    intro h0
    have := congrArg Complex.re h0
    simp [s] at this
    linarith
  have hrec : Complex.Gamma (s + 2) = (s + 1) * (s * Complex.Gamma s) := by
    rw [show s + 2 = (s + 1) + 1 by ring, Complex.Gamma_add_one (s + 1) hs1,
      Complex.Gamma_add_one s hs0]
  have hnorm_eq : ‖Complex.Gamma (s + 2)‖ = ‖s + 1‖ * ‖s‖ * ‖Complex.Gamma s‖ := by
    rw [hrec, norm_mul, norm_mul, mul_assoc]
  have hle_top : ‖Complex.Gamma (s + 2)‖ ≤ Real.Gamma (a + 2) := by
    have heq : s + 2 = ((a + 2 : ℝ) : ℂ) + Complex.I * (y : ℂ) := by
      dsimp only [s]; push_cast; ring
    rw [heq]
    exact norm_complex_Gamma_le (by linarith) y
  have hns : ‖s‖ ^ 2 = a ^ 2 + y ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    simp [s]
    ring
  have hns1 : ‖s‖ ≤ ‖s + 1‖ := by
    have hsq : ‖s‖ ^ 2 ≤ ‖s + 1‖ ^ 2 := by
      rw [Complex.sq_norm, Complex.sq_norm, Complex.normSq_apply, Complex.normSq_apply]
      simp [s]
      nlinarith
    nlinarith [norm_nonneg s, norm_nonneg (s + 1)]
  have hden : a ^ 2 + y ^ 2 ≤ ‖s + 1‖ * ‖s‖ := by
    rw [← hns, sq]
    exact mul_le_mul_of_nonneg_right hns1 (norm_nonneg s)
  have hpos : 0 < a ^ 2 + y ^ 2 := by positivity
  rw [le_div_iff₀ hpos]
  calc ‖Complex.Gamma s‖ * (a ^ 2 + y ^ 2)
      ≤ ‖Complex.Gamma s‖ * (‖s + 1‖ * ‖s‖) := mul_le_mul_of_nonneg_left hden (norm_nonneg _)
    _ = ‖Complex.Gamma (s + 2)‖ := by rw [hnorm_eq]; ring
    _ ≤ Real.Gamma (a + 2) := hle_top

/-- Helper: `exp (-δ * |x|)` is integrable on `ℝ` for `δ > 0`. -/
lemma integrable_exp_neg_mul_abs_real {δ : ℝ} (hδ : 0 < δ) :
    Integrable (fun x : ℝ => Real.exp (-δ * |x|)) := by
  have hpos : IntegrableOn (fun x : ℝ => Real.exp (-δ * |x|)) (Ioi 0) :=
    (integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hδ) 0).congr_fun
      (fun x hx => by rw [abs_of_pos hx]) measurableSet_Ioi
  have hneg : IntegrableOn (fun x : ℝ => Real.exp (-δ * |x|)) (Iic 0) := by
    have himg : Neg.neg '' Ioi (0 : ℝ) = Iio (0 : ℝ) := by
      ext x; simp only [mem_image, mem_Ioi, mem_Iio]
      exact ⟨fun ⟨y, hy, h⟩ => by linarith, fun hx => ⟨-x, by linarith, by ring⟩⟩
    have hIio : IntegrableOn (fun x : ℝ => Real.exp (-δ * |x|)) (Iio 0) := by
      rw [← himg, integrableOn_image_iff_integrableOn_abs_deriv_smul measurableSet_Ioi
        (fun x _ => (hasDerivAt_neg x).hasDerivWithinAt)
        (fun x _ y _ h => neg_inj.mp h)]
      simpa [abs_neg] using hpos
    exact (integrableOn_Iic_iff_integrableOn_Iio).mpr hIio
  rw [← integrableOn_univ, ← Iic_union_Ioi (a := (0 : ℝ))]
  exact hneg.union hpos

/-- The Dirichlet–Gamma Fourier transform identity (valid for arbitrary `α₀, α₁, α₂ > 0`). -/
lemma dirichlet_gamma_identity {α₀ α₁ α₂ : ℝ} (h₀ : 0 < α₀) (h₁ : 0 < α₁) (h₂ : 0 < α₂)
    (z₁ z₂ : ℝ) :
    ((Real.Gamma (α₀ + α₁ + α₂) : ℝ) : ℂ) *
      ∫ v₁ : ℝ, ∫ v₂ : ℝ,
        Complex.exp (-Complex.I * ((v₁ : ℂ) * (z₁ : ℂ) + (v₂ : ℂ) * (z₂ : ℂ))) *
          ((Real.exp (α₁ * v₁ + α₂ * v₂) /
            (1 + Real.exp v₁ + Real.exp v₂) ^ (α₀ + α₁ + α₂) : ℝ) : ℂ) =
      Complex.Gamma ((α₀ : ℂ) + Complex.I * (z₁ : ℂ) + Complex.I * (z₂ : ℂ)) *
        Complex.Gamma ((α₁ : ℂ) - Complex.I * (z₁ : ℂ)) *
        Complex.Gamma ((α₂ : ℂ) - Complex.I * (z₂ : ℂ)) := by
  set s₀ : ℂ := (α₀ : ℂ) + Complex.I * (z₁ : ℂ) + Complex.I * (z₂ : ℂ)
  set s₁ : ℂ := (α₁ : ℂ) - Complex.I * (z₁ : ℂ)
  set s₂ : ℂ := (α₂ : ℂ) - Complex.I * (z₂ : ℂ)
  have hs₀ : 0 < s₀.re := by simp [s₀, h₀]
  have hs₁ : 0 < s₁.re := by simp [s₁, h₁]
  have hs₂ : 0 < s₂.re := by simp [s₂, h₂]
  rw [complex_Gamma_eq_exp_integral hs₀, complex_Gamma_eq_exp_integral hs₁,
    complex_Gamma_eq_exp_integral hs₂]
  let f₀ : ℝ → ℂ := fun y => Complex.exp (s₀ * (y : ℂ) - ((Real.exp y : ℝ) : ℂ))
  let f₁ : ℝ → ℂ := fun y => Complex.exp (s₁ * (y : ℂ) - ((Real.exp y : ℝ) : ℂ))
  let f₂ : ℝ → ℂ := fun y => Complex.exp (s₂ * (y : ℂ) - ((Real.exp y : ℝ) : ℂ))
  have hf₀ : Integrable f₀ := integrable_cexp_mul_sub_exp hs₀
  have hf₁ : Integrable f₁ := integrable_cexp_mul_sub_exp hs₁
  have hf₂ : Integrable f₂ := integrable_cexp_mul_sub_exp hs₂
  have hprod : (∫ y₀ : ℝ, f₀ y₀) * (∫ y₁ : ℝ, f₁ y₁) * (∫ y₂ : ℝ, f₂ y₂) =
      ∫ y₀ : ℝ, ∫ v₁ : ℝ, ∫ v₂ : ℝ, f₀ y₀ * f₁ (y₀ + v₁) * f₂ (y₀ + v₂) := by
    have hshift : ∀ y₀ : ℝ,
        (∫ v₁ : ℝ, ∫ v₂ : ℝ, f₀ y₀ * f₁ (y₀ + v₁) * f₂ (y₀ + v₂)) =
          f₀ y₀ * (∫ y₁ : ℝ, f₁ y₁) * (∫ y₂ : ℝ, f₂ y₂) := by
      intro y₀
      simp_rw [integral_const_mul, integral_add_left_eq_self f₂ y₀,
        integral_mul_const, integral_const_mul, integral_add_left_eq_self f₁ y₀]
    simp_rw [hshift, integral_mul_const]
  rw [hprod]
  have hsimp : ∀ y₀ v₁ v₂ : ℝ,
      f₀ y₀ * f₁ (y₀ + v₁) * f₂ (y₀ + v₂) =
        Complex.exp (-Complex.I * ((v₁ : ℂ) * (z₁ : ℂ) + (v₂ : ℂ) * (z₂ : ℂ))) *
          ((Real.exp (α₁ * v₁ + α₂ * v₂) : ℝ) : ℂ) *
          ((Real.exp ((α₀ + α₁ + α₂) * y₀ - Real.exp y₀ * (1 + Real.exp v₁ + Real.exp v₂)) : ℝ) : ℂ) := by
    intro y₀ v₁ v₂
    dsimp only [f₀, f₁, f₂, s₀, s₁, s₂]
    rw [← Complex.exp_add, ← Complex.exp_add]
    rw [show ((Real.exp (α₁ * v₁ + α₂ * v₂) : ℝ) : ℂ) = Complex.exp ((α₁ * v₁ + α₂ * v₂ : ℝ) : ℂ)
      from Complex.ofReal_exp _]
    rw [show ((Real.exp ((α₀ + α₁ + α₂) * y₀ - Real.exp y₀ * (1 + Real.exp v₁ + Real.exp v₂)) : ℝ) : ℂ) =
      Complex.exp (((α₀ + α₁ + α₂) * y₀ - Real.exp y₀ * (1 + Real.exp v₁ + Real.exp v₂) : ℝ) : ℂ)
      from Complex.ofReal_exp _]
    rw [← Complex.exp_add, ← Complex.exp_add]
    congr 1
    rw [Real.exp_add, Real.exp_add]
    push_cast
    ring
  have hnorm_int : ∀ v₁ v₂ : ℝ,
      ∫ y₀ : ℝ, Real.exp ((α₀ + α₁ + α₂) * y₀ - Real.exp y₀ * (1 + Real.exp v₁ + Real.exp v₂)) =
        Real.Gamma (α₀ + α₁ + α₂) / (1 + Real.exp v₁ + Real.exp v₂) ^ (α₀ + α₁ + α₂) := by
    intro v₁ v₂
    set S : ℝ := 1 + Real.exp v₁ + Real.exp v₂
    have hS : 0 < S := by positivity
    rw [← integral_sub_right_eq_self _ (Real.log S)]
    have hrew : ∀ y : ℝ,
        Real.exp ((α₀ + α₁ + α₂) * (y - Real.log S) - Real.exp (y - Real.log S) * S) =
          S ^ (-(α₀ + α₁ + α₂)) * Real.exp ((α₀ + α₁ + α₂) * y - Real.exp y) := by
      intro y
      have hterm : Real.exp (y - Real.log S) * S = Real.exp y := by
        rw [Real.exp_sub, Real.exp_log hS, div_mul_cancel₀ _ hS.ne']
      rw [hterm, Real.rpow_def_of_pos hS, ← Real.exp_add]
      congr 1; ring
    simp_rw [hrew, integral_const_mul, ← real_Gamma_eq_exp_integral (by linarith : 0 < α₀ + α₁ + α₂)]
    rw [Real.rpow_neg hS.le, inv_mul_eq_div]
  have hjoint : Integrable (fun p : ℝ × (ℝ × ℝ) => f₀ p.1 * f₁ (p.1 + p.2.1) * f₂ (p.1 + p.2.2))
      (volume.prod (volume.prod volume)) := by
    rw [integrable_prod_iff (Continuous.aestronglyMeasurable (by fun_prop))]
    refine ⟨Eventually.of_forall fun y₀ => ?_, ?_⟩
    · have h1 : Integrable (fun v₁ : ℝ => f₀ y₀ * f₁ (y₀ + v₁)) :=
        (hf₁.comp_add_left y₀).const_mul _
      have h2 : Integrable (fun v₂ : ℝ => f₂ (y₀ + v₂)) :=
        hf₂.comp_add_left y₀
      exact h1.mul_prod h2
    · have hbd : ∀ y₀ : ℝ,
          ∫ p : ℝ × ℝ, ‖f₀ y₀ * f₁ (y₀ + p.1) * f₂ (y₀ + p.2)‖ ∂(volume.prod volume) =
            ‖f₀ y₀‖ * (∫ x : ℝ, ‖f₁ x‖) * (∫ x : ℝ, ‖f₂ x‖) := by
        intro y₀
        simp_rw [norm_mul]
        rw [integral_prod_mul (f := fun v₁ => ‖f₀ y₀‖ * ‖f₁ (y₀ + v₁)‖) (g := fun v₂ => ‖f₂ (y₀ + v₂)‖)]
        rw [integral_const_mul, integral_add_left_eq_self (fun x => ‖f₁ x‖) y₀,
          integral_add_left_eq_self (fun x => ‖f₂ x‖) y₀]
      simp_rw [hbd]
      exact (hf₀.norm.mul_const _).mul_const _
  have hswap : (∫ y₀ : ℝ, ∫ v₁ : ℝ, ∫ v₂ : ℝ, f₀ y₀ * f₁ (y₀ + v₁) * f₂ (y₀ + v₂)) =
      ∫ v₁ : ℝ, ∫ v₂ : ℝ, ∫ y₀ : ℝ, f₀ y₀ * f₁ (y₀ + v₁) * f₂ (y₀ + v₂) := by
    have h1 : (∫ y₀ : ℝ, ∫ v₁ : ℝ, ∫ v₂ : ℝ, f₀ y₀ * f₁ (y₀ + v₁) * f₂ (y₀ + v₂)) =
        ∫ y₀ : ℝ, ∫ p : ℝ × ℝ, f₀ y₀ * f₁ (y₀ + p.1) * f₂ (y₀ + p.2) ∂(volume.prod volume) := by
      refine integral_congr_ae (Eventually.of_forall fun y₀ => ?_)
      have hint_p : Integrable (fun p : ℝ × ℝ => f₀ y₀ * f₁ (y₀ + p.1) * f₂ (y₀ + p.2))
          (volume.prod volume) :=
        ((hf₁.comp_add_left y₀).const_mul _).mul_prod (hf₂.comp_add_left y₀)
      exact (integral_prod _ hint_p).symm
    rw [h1, integral_integral_swap hjoint]
    have h2 : Integrable (fun p : ℝ × ℝ => ∫ y₀ : ℝ, f₀ y₀ * f₁ (y₀ + p.1) * f₂ (y₀ + p.2))
        (volume.prod volume) :=
      hjoint.swap.integral_prod_left
    rw [integral_prod _ h2]
  rw [hswap]
  rw [← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun v₁ => ?_)
  dsimp only
  rw [← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun v₂ => ?_)
  dsimp only
  simp_rw [hsimp, integral_const_mul]
  rw [show (∫ y₀ : ℝ, ((Real.exp ((α₀ + α₁ + α₂) * y₀ - Real.exp y₀ * (1 + Real.exp v₁ + Real.exp v₂)) : ℝ) : ℂ)) =
      ((∫ y₀ : ℝ, Real.exp ((α₀ + α₁ + α₂) * y₀ - Real.exp y₀ * (1 + Real.exp v₁ + Real.exp v₂)) : ℝ) : ℂ)
    from integral_ofReal]
  rw [hnorm_int v₁ v₂]
  rw [Complex.ofReal_div, Complex.ofReal_div]
  ring

/-- The real Dirichlet integral `∫ v₁, ∫ v₂, e^(α₁ v₁ + α₂ v₂) / (1 + e^v₁ + e^v₂)^(α₀+α₁+α₂)`. -/
lemma dirichlet_real_integral {α₀ α₁ α₂ : ℝ} (h₀ : 0 < α₀) (h₁ : 0 < α₁) (h₂ : 0 < α₂) :
    ∫ v₁ : ℝ, ∫ v₂ : ℝ,
      Real.exp (α₁ * v₁ + α₂ * v₂) /
        (1 + Real.exp v₁ + Real.exp v₂) ^ (α₀ + α₁ + α₂) =
      Real.Gamma α₀ * Real.Gamma α₁ * Real.Gamma α₂ / Real.Gamma (α₀ + α₁ + α₂) := by
  have h := dirichlet_gamma_identity h₀ h₁ h₂ 0 0
  have h1 : ((Real.Gamma (α₀ + α₁ + α₂) : ℝ) : ℂ) *
      ((∫ v₁ : ℝ, ∫ v₂ : ℝ,
        Real.exp (α₁ * v₁ + α₂ * v₂) /
          (1 + Real.exp v₁ + Real.exp v₂) ^ (α₀ + α₁ + α₂) : ℝ) : ℂ) =
      ((Real.Gamma α₀ * Real.Gamma α₁ * Real.Gamma α₂ : ℝ) : ℂ) := by
    have h' : ((Real.Gamma (α₀ + α₁ + α₂) : ℝ) : ℂ) *
        ∫ v₁ : ℝ, ∫ v₂ : ℝ,
          ((Real.exp (α₁ * v₁ + α₂ * v₂) /
            (1 + Real.exp v₁ + Real.exp v₂) ^ (α₀ + α₁ + α₂) : ℝ) : ℂ) =
        Complex.Gamma (α₀ : ℂ) * Complex.Gamma (α₁ : ℂ) * Complex.Gamma (α₂ : ℂ) := by
      simpa using h
    rw [Complex.Gamma_ofReal, Complex.Gamma_ofReal, Complex.Gamma_ofReal] at h'
    have hcast : (∫ v₁ : ℝ, ∫ v₂ : ℝ,
          ((Real.exp (α₁ * v₁ + α₂ * v₂) /
            (1 + Real.exp v₁ + Real.exp v₂) ^ (α₀ + α₁ + α₂) : ℝ) : ℂ)) =
        ((∫ v₁ : ℝ, ∫ v₂ : ℝ,
          Real.exp (α₁ * v₁ + α₂ * v₂) /
            (1 + Real.exp v₁ + Real.exp v₂) ^ (α₀ + α₁ + α₂) : ℝ) : ℂ) := by
      trans (∫ v₁ : ℝ, ((∫ v₂ : ℝ,
          Real.exp (α₁ * v₁ + α₂ * v₂) /
            (1 + Real.exp v₁ + Real.exp v₂) ^ (α₀ + α₁ + α₂) : ℝ) : ℂ))
      · refine integral_congr_ae (Eventually.of_forall fun v₁ => integral_ofReal)
      · exact integral_ofReal
    rw [hcast] at h'
    simpa [Complex.ofReal_mul] using h'
  rw [← Complex.ofReal_mul] at h1
  have hreal := Complex.ofReal_injective h1
  have hpos : Real.Gamma (α₀ + α₁ + α₂) ≠ 0 := (Real.Gamma_pos_of_pos (by linarith)).ne'
  rw [eq_div_iff hpos]
  linarith

lemma dirichlet_integrable {α₀ α₁ α₂ : ℝ} (h₀ : 0 < α₀) (h₁ : 0 < α₁) (h₂ : 0 < α₂) :
    Integrable
      (fun p : ℝ × ℝ =>
        Real.exp (α₁ * p.1 + α₂ * p.2) /
          (1 + Real.exp p.1 + Real.exp p.2) ^ (α₀ + α₁ + α₂))
      (volume.prod volume) := by
  have hcont : Continuous (fun p : ℝ × ℝ =>
      Real.exp (α₁ * p.1 + α₂ * p.2) /
        (1 + Real.exp p.1 + Real.exp p.2) ^ (α₀ + α₁ + α₂)) := by
    refine Continuous.div (by fun_prop) ?_ (fun p => (Real.rpow_pos_of_pos (by positivity) _).ne')
    exact (by fun_prop : Continuous fun p : ℝ × ℝ => 1 + Real.exp p.1 + Real.exp p.2).rpow
      continuous_const (fun p => Or.inl (by positivity))
  have h1d : ∀ (p q : ℝ), 0 < p → 0 < q →
      Integrable (fun v : ℝ => Real.exp (p * v) / (1 + Real.exp v) ^ (p + q)) := by
    intro p q hp hq
    let g : ℝ → ℝ := fun v => Real.exp (-min p q * |v|)
    have hg : Integrable g := integrable_exp_neg_mul_abs_real (lt_min hp hq)
    refine Integrable.mono' hg (Continuous.aestronglyMeasurable ?_) ?_
    · refine Continuous.div (by fun_prop) ?_ (fun v => (Real.rpow_pos_of_pos (by positivity) _).ne')
      exact (by fun_prop : Continuous fun v : ℝ => 1 + Real.exp v).rpow continuous_const
        (fun v => Or.inl (by positivity))
    · refine Eventually.of_forall fun v => ?_
      have hpos : 0 < Real.exp (p * v) / (1 + Real.exp v) ^ (p + q) := by positivity
      rw [Real.norm_eq_abs, abs_of_pos hpos]
      dsimp only [g]
      rcases le_total 0 v with hv | hv
      · rw [abs_of_nonneg hv]
        have hden : Real.exp ((p + q) * v) ≤ (1 + Real.exp v) ^ (p + q) := by
          have heq : Real.exp ((p + q) * v) = (Real.exp v) ^ (p + q) := by
            rw [Real.rpow_def_of_pos (Real.exp_pos v), Real.log_exp, mul_comm]
          rw [heq]
          exact Real.rpow_le_rpow (Real.exp_pos v).le (by linarith) (by linarith)
        calc Real.exp (p * v) / (1 + Real.exp v) ^ (p + q)
            ≤ Real.exp (p * v) / Real.exp ((p + q) * v) :=
              div_le_div_of_nonneg_left (Real.exp_pos _).le (Real.exp_pos _) hden
          _ = Real.exp (-q * v) := by rw [← Real.exp_sub]; congr 1; ring
          _ ≤ Real.exp (-min p q * v) := by
              apply Real.exp_le_exp.mpr
              nlinarith [min_le_right p q]
      · rw [abs_of_nonpos hv]
        have hden : 1 ≤ (1 + Real.exp v) ^ (p + q) :=
          Real.one_le_rpow (by linarith [Real.exp_pos v]) (by linarith)
        calc Real.exp (p * v) / (1 + Real.exp v) ^ (p + q)
            ≤ Real.exp (p * v) / 1 :=
              div_le_div_of_nonneg_left (Real.exp_pos _).le zero_lt_one hden
          _ = Real.exp (p * v) := div_one _
          _ ≤ Real.exp (-min p q * -v) := by
              apply Real.exp_le_exp.mpr
              nlinarith [min_le_left p q]
  have hprod : Integrable
      (fun p : ℝ × ℝ =>
        (Real.exp (α₁ * p.1) / (1 + Real.exp p.1) ^ (α₁ + α₀ / 2)) *
        (Real.exp (α₂ * p.2) / (1 + Real.exp p.2) ^ (α₂ + α₀ / 2)))
      (volume.prod volume) :=
    (h1d α₁ (α₀ / 2) h₁ (half_pos h₀)).mul_prod (h1d α₂ (α₀ / 2) h₂ (half_pos h₀))
  refine Integrable.mono' hprod hcont.aestronglyMeasurable ?_
  refine Eventually.of_forall fun p => ?_
  have hpos : 0 < Real.exp (α₁ * p.1 + α₂ * p.2) /
      (1 + Real.exp p.1 + Real.exp p.2) ^ (α₀ + α₁ + α₂) := by positivity
  rw [Real.norm_eq_abs, abs_of_pos hpos]
  rw [Real.exp_add, ← mul_div_mul_comm]
  refine div_le_div_of_nonneg_left (by positivity) (by positivity) ?_
  have hsum : α₀ + α₁ + α₂ = (α₁ + α₀ / 2) + (α₂ + α₀ / 2) := by ring
  rw [hsum]
  have hadd : (1 + Real.exp p.1 + Real.exp p.2) ^ ((α₁ + α₀ / 2) + (α₂ + α₀ / 2)) =
      (1 + Real.exp p.1 + Real.exp p.2) ^ (α₁ + α₀ / 2) *
        (1 + Real.exp p.1 + Real.exp p.2) ^ (α₂ + α₀ / 2) :=
    Real.rpow_add (by positivity) _ _
  rw [hadd]
  have hm1 : (1 + Real.exp p.1) ^ (α₁ + α₀ / 2) ≤ (1 + Real.exp p.1 + Real.exp p.2) ^ (α₁ + α₀ / 2) :=
    Real.rpow_le_rpow (by positivity) (by linarith [Real.exp_pos p.2]) (by linarith)
  have hm2 : (1 + Real.exp p.2) ^ (α₂ + α₀ / 2) ≤ (1 + Real.exp p.1 + Real.exp p.2) ^ (α₂ + α₀ / 2) :=
    Real.rpow_le_rpow (by positivity) (by linarith [Real.exp_pos p.1]) (by linarith)
  exact mul_le_mul hm1 hm2 (by positivity) (by positivity)

/-! ## Section 4: Two-dimensional Gaussian Fourier transform -/

/-- One-dimensional Gaussian Fourier transform for real `b > 0` and real `ξ`:
`∫ z : ℝ, exp(-b * z^2 + I * ξ * z) = √(π / b) * exp(-ξ^2 / (4 * b))`. -/
lemma integral_cexp_neg_mul_sq_add_I_mul {b : ℝ} (hb : 0 < b) (ξ : ℝ) :
    ∫ z : ℝ, Complex.exp (-(b : ℂ) * (z : ℂ) ^ 2 + Complex.I * (ξ : ℂ) * (z : ℂ)) =
      ((Real.sqrt (Real.pi / b) * Real.exp (-ξ ^ 2 / (4 * b)) : ℝ) : ℂ) := by
  have hb_re : 0 < (b : ℂ).re := by simp [hb]
  have hshift := GaussianFourier.integral_cexp_neg_mul_sq_add_real_mul_I hb_re (-ξ / (2 * b))
  have hrew : ∀ z : ℝ,
      Complex.exp (-(b : ℂ) * (z : ℂ) ^ 2 + Complex.I * (ξ : ℂ) * (z : ℂ)) =
        Complex.exp (((-ξ ^ 2 / (4 * b) : ℝ) : ℂ)) *
          Complex.exp (-(b : ℂ) * ((z : ℂ) + ((-ξ / (2 * b) : ℝ) : ℂ) * Complex.I) ^ 2) := by
    intro z
    rw [← Complex.exp_add]
    congr 1
    have hb0 : (b : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hb.ne'
    have h4 : (4 : ℂ) ≠ 0 := by norm_num
    have h2b : (2 : ℂ) * (b : ℂ) ≠ 0 := mul_ne_zero two_ne_zero hb0
    have h4b : (4 : ℂ) * (b : ℂ) ≠ 0 := mul_ne_zero h4 hb0
    push_cast
    field_simp [hb0, h2b, h4b]
    ring_nf
    rw [Complex.I_sq]
    ring
  simp_rw [hrew, integral_const_mul, hshift]
  have hpow : ((Real.pi : ℂ) / (b : ℂ)) ^ (1 / 2 : ℂ) = ((Real.sqrt (Real.pi / b) : ℝ) : ℂ) := by
    rw [← Complex.ofReal_div, Real.sqrt_eq_rpow, Complex.ofReal_cpow (div_pos Real.pi_pos hb).le]
    norm_num
  rw [hpow, ← Complex.ofReal_exp, ← Complex.ofReal_mul]
  congr 1; ring

/-- Two-dimensional Gaussian Fourier transform for the quadratic form
`2 z₁^2 + 2 z₁ z₂ + 2 z₂^2 + 2 I (z₁ + z₂)`. -/
lemma gaussian_2d_fourier {t : ℝ} (ht : 0 < t) (w₁ w₂ : ℝ) :
    ∫ z₁ : ℝ, ∫ z₂ : ℝ,
      Complex.exp (Complex.I * ((w₁ : ℂ) * (z₁ : ℂ) + (w₂ : ℂ) * (z₂ : ℂ)) -
        (t : ℂ) * (((2 * z₁ ^ 2 + 2 * z₁ * z₂ + 2 * z₂ ^ 2 : ℝ) : ℂ) +
          ((2 * (z₁ + z₂) : ℝ) : ℂ) * Complex.I)) =
      ((Real.pi / (Real.sqrt 3 * t) *
        Real.exp ((w₁ + w₂) / 3 - (2 / 3 : ℝ) * t - (w₁ ^ 2 - w₁ * w₂ + w₂ ^ 2) / (6 * t)) : ℝ) : ℂ) := by
  have hinner : ∀ z₁ : ℝ,
      (∫ z₂ : ℝ,
        Complex.exp (Complex.I * ((w₁ : ℂ) * (z₁ : ℂ) + (w₂ : ℂ) * (z₂ : ℂ)) -
          (t : ℂ) * (((2 * z₁ ^ 2 + 2 * z₁ * z₂ + 2 * z₂ ^ 2 : ℝ) : ℂ) +
            ((2 * (z₁ + z₂) : ℝ) : ℂ) * Complex.I))) =
        ((Real.sqrt (Real.pi / (2 * t)) * Real.exp (-(w₂ - 2 * t) ^ 2 / (8 * t)) : ℝ) : ℂ) *
          Complex.exp (-(((3 / 2 : ℝ) * t : ℝ) : ℂ) * (z₁ : ℂ) ^ 2 +
            Complex.I * (((w₁ - w₂ / 2 - t : ℝ) : ℂ)) * (z₁ : ℂ)) := by
    intro z₁
    rw [← integral_sub_right_eq_self _ (z₁ / 2)]
    have hsplit : ∀ z₂ : ℝ,
        Complex.exp (Complex.I * ((w₁ : ℂ) * (z₁ : ℂ) + (w₂ : ℂ) * ((z₂ - z₁ / 2 : ℝ) : ℂ)) -
          (t : ℂ) * (((2 * z₁ ^ 2 + 2 * z₁ * (z₂ - z₁ / 2) + 2 * (z₂ - z₁ / 2) ^ 2 : ℝ) : ℂ) +
            ((2 * (z₁ + (z₂ - z₁ / 2)) : ℝ) : ℂ) * Complex.I)) =
          Complex.exp (-(((3 / 2 : ℝ) * t : ℝ) : ℂ) * (z₁ : ℂ) ^ 2 +
            Complex.I * (((w₁ - w₂ / 2 - t : ℝ) : ℂ)) * (z₁ : ℂ)) *
          Complex.exp (-((2 * t : ℝ) : ℂ) * (z₂ : ℂ) ^ 2 +
            Complex.I * (((w₂ - 2 * t : ℝ) : ℂ)) * (z₂ : ℂ)) := by
      intro z₂
      rw [← Complex.exp_add]
      congr 1
      push_cast
      ring
    simp_rw [hsplit, integral_const_mul,
      integral_cexp_neg_mul_sq_add_I_mul (by positivity : 0 < 2 * t) (w₂ - 2 * t)]
    have h8 : 4 * (2 * t) = 8 * t := by ring
    rw [h8]
    ring
  simp_rw [hinner, integral_const_mul,
    integral_cexp_neg_mul_sq_add_I_mul (by positivity : 0 < (3 / 2 : ℝ) * t) (w₁ - w₂ / 2 - t)]
  rw [← Complex.ofReal_mul]
  congr 1
  have hsqrt : Real.sqrt (Real.pi / (2 * t)) * Real.sqrt (Real.pi / ((3 / 2 : ℝ) * t)) =
      Real.pi / (Real.sqrt 3 * t) := by
    rw [← Real.sqrt_mul (by positivity)]
    have h1 : Real.pi / (2 * t) * (Real.pi / ((3 / 2 : ℝ) * t)) = Real.pi ^ 2 / (3 * t ^ 2) := by
      field_simp
    rw [h1, Real.sqrt_div (sq_nonneg Real.pi), Real.sqrt_sq Real.pi_pos.le,
      Real.sqrt_mul (by norm_num), Real.sqrt_sq ht.le]
  have hexp : Real.exp (-(w₂ - 2 * t) ^ 2 / (8 * t)) *
      Real.exp (-(w₁ - w₂ / 2 - t) ^ 2 / (4 * ((3 / 2 : ℝ) * t))) =
      Real.exp ((w₁ + w₂) / 3 - (2 / 3 : ℝ) * t - (w₁ ^ 2 - w₁ * w₂ + w₂ ^ 2) / (6 * t)) := by
    rw [← Real.exp_add]
    congr 1
    field_simp
    ring
  calc Real.sqrt (Real.pi / (2 * t)) * Real.exp (-(w₂ - 2 * t) ^ 2 / (8 * t)) *
        (Real.sqrt (Real.pi / ((3 / 2 : ℝ) * t)) *
          Real.exp (-(w₁ - w₂ / 2 - t) ^ 2 / (4 * ((3 / 2 : ℝ) * t))))
      = (Real.sqrt (Real.pi / (2 * t)) * Real.sqrt (Real.pi / ((3 / 2 : ℝ) * t))) *
        (Real.exp (-(w₂ - 2 * t) ^ 2 / (8 * t)) *
          Real.exp (-(w₁ - w₂ / 2 - t) ^ 2 / (4 * ((3 / 2 : ℝ) * t)))) := by ring
    _ = Real.pi / (Real.sqrt 3 * t) *
        Real.exp ((w₁ + w₂) / 3 - (2 / 3 : ℝ) * t - (w₁ ^ 2 - w₁ * w₂ + w₂ ^ 2) / (6 * t)) := by
        rw [hsqrt, hexp]

/-! ## Section 5: 2D `r^{-1/2} exp(-δ r)` integrability and Part 1 (`fourierIntegral = besselConv`) -/

/-- Hexagonal Euclidean norm `qNorm w₁ w₂ = √(w₁^2 - w₁ w₂ + w₂^2)`. -/
noncomputable def qNorm (w₁ w₂ : ℝ) : ℝ :=
  Real.sqrt (w₁ ^ 2 - w₁ * w₂ + w₂ ^ 2)

lemma qNorm_nonneg (w₁ w₂ : ℝ) : 0 ≤ qNorm w₁ w₂ :=
  Real.sqrt_nonneg _

lemma qNorm_sq (w₁ w₂ : ℝ) : (qNorm w₁ w₂) ^ 2 = w₁ ^ 2 - w₁ * w₂ + w₂ ^ 2 := by
  unfold qNorm
  exact Real.sq_sqrt (by nlinarith [sq_nonneg (w₁ - w₂ / 2), sq_nonneg w₂])

lemma qNorm_pos_of_ne {w₁ w₂ : ℝ} (h : (w₁, w₂) ≠ (0, 0)) : 0 < qNorm w₁ w₂ := by
  unfold qNorm
  apply Real.sqrt_pos.mpr
  have h1 : w₁ ^ 2 - w₁ * w₂ + w₂ ^ 2 = (w₁ - w₂ / 2) ^ 2 + (3 / 4 : ℝ) * w₂ ^ 2 := by ring
  rw [h1]
  by_contra hle
  push Not at hle
  have hw₂ : w₂ = 0 := by nlinarith [sq_nonneg (w₁ - w₂ / 2), sq_nonneg w₂]
  have hw₁ : w₁ = 0 := by subst hw₂; nlinarith [sq_nonneg w₁]
  exact h (Prod.ext hw₁ hw₂)

lemma qNorm_ge_half_sum (w₁ w₂ : ℝ) : (w₁ + w₂) / 2 ≤ qNorm w₁ w₂ := by
  unfold qNorm
  by_cases h : (w₁ + w₂) / 2 ≤ 0
  · exact h.trans (Real.sqrt_nonneg _)
  · push Not at h
    rw [Real.le_sqrt h.le (by nlinarith [sq_nonneg (w₁ - w₂ / 2), sq_nonneg w₂])]
    nlinarith [sq_nonneg (w₁ - w₂)]

lemma qNorm_ge_abs_shift (w₁ w₂ : ℝ) : |w₁ - w₂ / 2| ≤ qNorm w₁ w₂ := by
  unfold qNorm
  rw [Real.le_sqrt (abs_nonneg _) (by nlinarith [sq_nonneg (w₁ - w₂ / 2), sq_nonneg w₂]), sq_abs]
  nlinarith [sq_nonneg w₂]

lemma qNorm_ge_half_abs_sum (w₁ w₂ : ℝ) : (|w₁ - w₂ / 2| + |w₂|) / 2 ≤ qNorm w₁ w₂ := by
  unfold qNorm
  rw [Real.le_sqrt (by positivity) (by nlinarith [sq_nonneg (w₁ - w₂ / 2), sq_nonneg w₂])]
  have h1 : (|w₁ - w₂ / 2| + |w₂|) ^ 2 ≤ 2 * (|w₁ - w₂ / 2| ^ 2 + |w₂| ^ 2) := by
    nlinarith [sq_nonneg (|w₁ - w₂ / 2| - |w₂|)]
  rw [sq_abs, sq_abs] at h1
  nlinarith [sq_nonneg (w₁ - w₂ / 2), sq_nonneg w₂]

lemma qNorm_add_le (x₁ x₂ y₁ y₂ : ℝ) :
    qNorm (x₁ + y₁) (x₂ + y₂) ≤ qNorm x₁ x₂ + qNorm y₁ y₂ := by
  have hnn : 0 ≤ qNorm x₁ x₂ + qNorm y₁ y₂ := add_nonneg (qNorm_nonneg _ _) (qNorm_nonneg _ _)
  rw [← sq_le_sq₀ (qNorm_nonneg _ _) hnn, qNorm_sq]
  have hcs : (x₁ - x₂ / 2) * (y₁ - y₂ / 2) + (3 / 4 : ℝ) * x₂ * y₂ ≤
      qNorm x₁ x₂ * qNorm y₁ y₂ := by
    by_cases hneg : (x₁ - x₂ / 2) * (y₁ - y₂ / 2) + (3 / 4 : ℝ) * x₂ * y₂ ≤ 0
    · exact hneg.trans (mul_nonneg (qNorm_nonneg _ _) (qNorm_nonneg _ _))
    · push Not at hneg
      rw [← sq_le_sq₀ hneg.le (mul_nonneg (qNorm_nonneg _ _) (qNorm_nonneg _ _)),
        mul_pow, qNorm_sq, qNorm_sq]
      nlinarith [sq_nonneg ((x₁ - x₂ / 2) * y₂ - (y₁ - y₂ / 2) * x₂)]
  have h1 : (qNorm x₁ x₂ + qNorm y₁ y₂) ^ 2 =
      (qNorm x₁ x₂) ^ 2 + (qNorm y₁ y₂) ^ 2 + 2 * (qNorm x₁ x₂ * qNorm y₁ y₂) := by ring
  rw [h1, qNorm_sq, qNorm_sq]
  linarith

lemma integrable_rpow_neg_half_mul_exp {δ : ℝ} (hδ : 0 < δ) :
    Integrable (fun x : ℝ => |x| ^ (-(1 / 2 : ℝ)) * Real.exp (-δ * |x|)) := by
  have heven : IntegrableOn (fun x : ℝ => x ^ (-(1 / 2 : ℝ)) * Real.exp (-δ * x)) (Ioi 0) := by
    have hsplit : Ioi (0 : ℝ) = Ioc 0 1 ∪ Ioi 1 := (Ioc_union_Ioi_eq_Ioi zero_le_one).symm
    rw [hsplit, integrableOn_union]
    constructor
    · have h1 : IntegrableOn (fun x : ℝ => x ^ (-(1 / 2 : ℝ))) (Ioc 0 1) :=
        (intervalIntegral.intervalIntegrable_rpow' (by norm_num : (-1 : ℝ) < -(1 / 2 : ℝ))).1
      refine h1.mono' (ContinuousOn.aestronglyMeasurable ?_ measurableSet_Ioc) ?_
      · refine ContinuousOn.mul ?_ (by fun_prop)
        exact continuousOn_id.rpow_const fun x hx => Or.inl (ne_of_gt hx.1)
      · filter_upwards [self_mem_ae_restrict measurableSet_Ioc] with x hx
        have hx0 : 0 < x := hx.1
        have hpos : 0 < x ^ (-(1 / 2 : ℝ)) * Real.exp (-δ * x) :=
          mul_pos (Real.rpow_pos_of_pos hx0 _) (Real.exp_pos _)
        rw [Real.norm_eq_abs, abs_of_pos hpos]
        have hexp : Real.exp (-δ * x) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith [hx.1])
        calc x ^ (-(1 / 2 : ℝ)) * Real.exp (-δ * x)
            ≤ x ^ (-(1 / 2 : ℝ)) * 1 := mul_le_mul_of_nonneg_left hexp (Real.rpow_nonneg hx.1.le _)
          _ = x ^ (-(1 / 2 : ℝ)) := mul_one _
    · have h2 : IntegrableOn (fun x : ℝ => Real.exp (-δ * x)) (Ioi 1) :=
        integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hδ) 1
      refine h2.mono' (ContinuousOn.aestronglyMeasurable ?_ measurableSet_Ioi) ?_
      · refine ContinuousOn.mul ?_ (by fun_prop)
        exact continuousOn_id.rpow_const fun x hx => Or.inl (ne_of_gt (lt_trans zero_lt_one hx))
      · filter_upwards [self_mem_ae_restrict measurableSet_Ioi] with x hx
        have hx0 : 0 < x := lt_trans zero_lt_one hx
        have hpos : 0 < x ^ (-(1 / 2 : ℝ)) * Real.exp (-δ * x) :=
          mul_pos (Real.rpow_pos_of_pos hx0 _) (Real.exp_pos _)
        rw [Real.norm_eq_abs, abs_of_pos hpos]
        have hrp : x ^ (-(1 / 2 : ℝ)) ≤ 1 :=
          Real.rpow_le_one_of_one_le_of_nonpos hx.le (by norm_num)
        calc x ^ (-(1 / 2 : ℝ)) * Real.exp (-δ * x)
            ≤ 1 * Real.exp (-δ * x) := mul_le_mul_of_nonneg_right hrp (Real.exp_pos _).le
          _ = Real.exp (-δ * x) := one_mul _
  have hpos : IntegrableOn (fun x : ℝ => |x| ^ (-(1 / 2 : ℝ)) * Real.exp (-δ * |x|)) (Ioi 0) :=
    heven.congr_fun (fun x hx => by rw [abs_of_pos hx]) measurableSet_Ioi
  have hneg : IntegrableOn (fun x : ℝ => |x| ^ (-(1 / 2 : ℝ)) * Real.exp (-δ * |x|)) (Iic 0) := by
    have himg : Neg.neg '' Ioi (0 : ℝ) = Iio (0 : ℝ) := by
      ext x; simp only [mem_image, mem_Ioi, mem_Iio]
      exact ⟨fun ⟨y, hy, h⟩ => by linarith, fun hx => ⟨-x, by linarith, by ring⟩⟩
    have hIio : IntegrableOn (fun x : ℝ => |x| ^ (-(1 / 2 : ℝ)) * Real.exp (-δ * |x|)) (Iio 0) := by
      rw [← himg, integrableOn_image_iff_integrableOn_abs_deriv_smul measurableSet_Ioi
        (fun x _ => (hasDerivAt_neg x).hasDerivWithinAt)
        (fun x _ y _ h => neg_inj.mp h)]
      simpa [abs_neg] using hpos
    exact (integrableOn_Iic_iff_integrableOn_Iio).mpr hIio
  rw [← integrableOn_univ, ← Iic_union_Ioi (a := (0 : ℝ))]
  exact hneg.union hpos

lemma integrable_qNorm_inv_sqrt_mul_exp {δ : ℝ} (hδ : 0 < δ) :
    Integrable (fun p : ℝ × ℝ => (qNorm p.1 p.2) ^ (-(1 / 2 : ℝ)) * Real.exp (-δ * qNorm p.1 p.2))
      (volume.prod volume) := by
  let G : ℝ × ℝ → ℝ := fun p =>
    |p.1 - p.2 / 2| ^ (-(1 / 2 : ℝ)) * Real.exp (-(δ / 2) * |p.1 - p.2 / 2|) *
      Real.exp (-(δ / 2) * |p.2|)
  have hG_int : Integrable G (volume.prod volume) := by
    have hmeas : AEStronglyMeasurable G (volume.prod volume) := by
      refine Measurable.aestronglyMeasurable ?_
      dsimp only [G]
      fun_prop
    rw [integrable_prod_iff' hmeas]
    have h1 : Integrable (fun x : ℝ => |x| ^ (-(1 / 2 : ℝ)) * Real.exp (-(δ / 2) * |x|)) :=
      integrable_rpow_neg_half_mul_exp (half_pos hδ)
    have h2 : Integrable (fun y : ℝ => Real.exp (-(δ / 2) * |y|)) :=
      integrable_exp_neg_mul_abs_real (half_pos hδ)
    refine ⟨Eventually.of_forall fun y => ?_, ?_⟩
    · exact (h1.comp_sub_right (y / 2)).mul_const (Real.exp (-(δ / 2) * |y|))
    · have heval : ∀ y : ℝ,
          ∫ x : ℝ, ‖G (x, y)‖ =
            (∫ x : ℝ, |x| ^ (-(1 / 2 : ℝ)) * Real.exp (-(δ / 2) * |x|)) *
              Real.exp (-(δ / 2) * |y|) := by
        intro y
        have hnn : ∀ x : ℝ, ‖G (x, y)‖ =
            (|x - y / 2| ^ (-(1 / 2 : ℝ)) * Real.exp (-(δ / 2) * |x - y / 2|)) *
              Real.exp (-(δ / 2) * |y|) := by
          intro x
          rw [Real.norm_eq_abs, abs_of_nonneg]
          dsimp only [G]
          positivity
        simp_rw [hnn, integral_mul_const]
        rw [integral_sub_right_eq_self (fun x => |x| ^ (-(1 / 2 : ℝ)) * Real.exp (-(δ / 2) * |x|)) (y / 2)]
      simp_rw [heval]
      exact h2.const_mul _
  have hF_meas : AEStronglyMeasurable
      (fun p : ℝ × ℝ => (qNorm p.1 p.2) ^ (-(1 / 2 : ℝ)) * Real.exp (-δ * qNorm p.1 p.2))
      (volume.prod volume) := by
    refine Measurable.aestronglyMeasurable ?_
    unfold qNorm; fun_prop
  refine hG_int.mono' hF_meas ?_
  have hae : ∀ᵐ p : ℝ × ℝ ∂(volume.prod volume), p.1 - p.2 / 2 ≠ 0 := by
    have hm : MeasurableSet {p : ℝ × ℝ | p.1 - p.2 / 2 ≠ 0} :=
      (isClosed_eq (by fun_prop : Continuous fun p : ℝ × ℝ => p.1 - p.2 / 2) continuous_const).measurableSet.compl
    rw [Measure.ae_prod_iff_ae_ae hm]
    refine Eventually.of_forall fun x => ?_
    have hfin : ({y : ℝ | x - y / 2 = 0} : Set ℝ) = {2 * x} := by
      ext y; simp only [mem_ofPred_eq, mem_singleton_iff]; constructor <;> intro h <;> linarith
    change ∀ᵐ y : ℝ, x - y / 2 ≠ 0
    rw [ae_iff]
    simp only [not_not, hfin, Real.volume_singleton]
  filter_upwards [hae] with p hp
  have habs_pos : 0 < |p.1 - p.2 / 2| := abs_pos.mpr hp
  have hq_ge := qNorm_ge_abs_shift p.1 p.2
  have hq_pos : 0 < qNorm p.1 p.2 := lt_of_lt_of_le habs_pos hq_ge
  rw [Real.norm_eq_abs, abs_of_pos (mul_pos (Real.rpow_pos_of_pos hq_pos _) (Real.exp_pos _))]
  have hrp : (qNorm p.1 p.2) ^ (-(1 / 2 : ℝ)) ≤ |p.1 - p.2 / 2| ^ (-(1 / 2 : ℝ)) := by
    rw [Real.rpow_neg hq_pos.le, Real.rpow_neg habs_pos.le]
    exact inv_anti₀ (Real.rpow_pos_of_pos habs_pos _)
      (Real.rpow_le_rpow habs_pos.le hq_ge (by norm_num))
  have hexp : Real.exp (-δ * qNorm p.1 p.2) ≤
      Real.exp (-(δ / 2) * |p.1 - p.2 / 2|) * Real.exp (-(δ / 2) * |p.2|) := by
    rw [← Real.exp_add]
    apply Real.exp_le_exp.mpr
    nlinarith [qNorm_ge_half_abs_sum p.1 p.2]
  dsimp only [G]
  rw [mul_assoc]
  exact mul_le_mul hrp hexp (Real.exp_pos _).le (Real.rpow_nonneg habs_pos.le _)

/-- The 2D kernel `w ↦ exp((w₁+w₂)/3) * K₀(κ * qNorm w₁ w₂)` is integrable when `κ > 2/3`. -/
lemma integrable_bessel_kernel {a lam : ℝ} (h : (a - 1) ^ 2 + a ^ 2 + a ^ 2 < lam) :
    Integrable
      (fun p : ℝ × ℝ =>
        Real.exp ((p.1 + p.2) / 3) * besselK0 (kappa a lam * qNorm p.1 p.2))
      (volume.prod volume) := by
  have hκ : (2 / 3 : ℝ) < kappa a lam := two_thirds_lt_kappa h
  have hκ_pos : 0 < kappa a lam := lt_trans (by norm_num) hκ
  set δ : ℝ := kappa a lam - 2 / 3
  have hδ : 0 < δ := sub_pos.mpr hκ
  have hdom : Integrable
      (fun p : ℝ × ℝ =>
        Real.sqrt (Real.pi / (2 * kappa a lam)) *
          ((qNorm p.1 p.2) ^ (-(1 / 2 : ℝ)) * Real.exp (-δ * qNorm p.1 p.2)))
      (volume.prod volume) :=
    (integrable_qNorm_inv_sqrt_mul_exp hδ).const_mul _
  have hmeas : AEStronglyMeasurable
      (fun p : ℝ × ℝ =>
        Real.exp ((p.1 + p.2) / 3) * besselK0 (kappa a lam * qNorm p.1 p.2))
      (volume.prod volume) := by
    have hK0_meas : Measurable besselK0 := by
      unfold besselK0
      have hsm : StronglyMeasurable (fun p : ℝ × ℝ => Real.exp (-p.1 * Real.cosh p.2)) :=
        Continuous.stronglyMeasurable (by fun_prop)
      exact (hsm.integral_prod_right' (ν := volume.restrict (Ioi (0 : ℝ)))).measurable
    refine Measurable.aestronglyMeasurable ?_
    refine (by fun_prop : Measurable fun p : ℝ × ℝ => Real.exp ((p.1 + p.2) / 3)).mul ?_
    exact hK0_meas.comp (measurable_const.mul (by unfold qNorm; fun_prop))
  refine hdom.mono' hmeas ?_
  have hae : ∀ᵐ p : ℝ × ℝ ∂(volume.prod volume), p ≠ (0, 0) := by
    rw [ae_iff]
    simp only [not_not]
    have hset : {p : ℝ × ℝ | p = (0, 0)} = {(0, 0)} := rfl
    rw [hset]
    exact measure_singleton (0, 0)
  filter_upwards [hae] with p hp
  have hq : 0 < qNorm p.1 p.2 := qNorm_pos_of_ne hp
  have hκq : 0 < kappa a lam * qNorm p.1 p.2 := mul_pos hκ_pos hq
  rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (Real.exp_pos _).le (besselK0_nonneg _))]
  have hK := besselK0_le hκq
  have hsq : Real.sqrt (Real.pi / (2 * (kappa a lam * qNorm p.1 p.2))) =
      Real.sqrt (Real.pi / (2 * kappa a lam)) * (qNorm p.1 p.2) ^ (-(1 / 2 : ℝ)) := by
    rw [show Real.pi / (2 * (kappa a lam * qNorm p.1 p.2)) =
        (Real.pi / (2 * kappa a lam)) * (qNorm p.1 p.2)⁻¹ by field_simp]
    rw [Real.sqrt_mul (by positivity), Real.rpow_neg hq.le, ← Real.sqrt_eq_rpow, Real.sqrt_inv]
  calc Real.exp ((p.1 + p.2) / 3) * besselK0 (kappa a lam * qNorm p.1 p.2)
      ≤ Real.exp ((p.1 + p.2) / 3) *
          (Real.sqrt (Real.pi / (2 * (kappa a lam * qNorm p.1 p.2))) *
            Real.exp (-(kappa a lam * qNorm p.1 p.2))) :=
        mul_le_mul_of_nonneg_left hK (Real.exp_pos _).le
    _ = Real.sqrt (Real.pi / (2 * kappa a lam)) *
          ((qNorm p.1 p.2) ^ (-(1 / 2 : ℝ)) *
            Real.exp ((p.1 + p.2) / 3 - kappa a lam * qNorm p.1 p.2)) := by
        rw [hsq, Real.exp_sub, Real.exp_neg]
        ring
    _ ≤ Real.sqrt (Real.pi / (2 * kappa a lam)) *
          ((qNorm p.1 p.2) ^ (-(1 / 2 : ℝ)) * Real.exp (-δ * qNorm p.1 p.2)) := by
        gcongr
        have hsum := qNorm_ge_half_sum p.1 p.2
        dsimp only [δ]
        linarith

/-- Helper: integrability of `1 / (a^2 + z^2)` on `ℝ`. -/
lemma integrable_inv_sq_add {a : ℝ} (ha : 0 < a) :
    Integrable (fun z : ℝ => (a ^ 2 + z ^ 2)⁻¹) := by
  have h1 : Integrable (fun x : ℝ => (1 + x ^ 2)⁻¹) := integrable_inv_one_add_sq
  have h2 : Integrable (fun z : ℝ => a ^ (-(2 : ℝ)) * (1 + (z / a) ^ 2)⁻¹) :=
    (h1.comp_div ha.ne').const_mul _
  refine h2.congr (Eventually.of_forall fun z => ?_)
  dsimp only
  rw [show (a : ℝ) ^ (-(2 : ℝ)) = (a ^ 2)⁻¹ by
    rw [Real.rpow_neg ha.le, show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]]
  field_simp

/-- The integrand of `fourierIntegral` is integrable on `ℝ × ℝ`. -/
lemma integrable_fourier_integrand {a lam : ℝ} (ha : 0 < a)
    (h : (a - 1) ^ 2 + a ^ 2 + a ^ 2 < lam) (u₁ u₂ : ℝ) :
    Integrable
      (fun p : ℝ × ℝ =>
        (Complex.exp (Complex.I * ((u₁ : ℂ) * (p.1 : ℂ) + (u₂ : ℂ) * (p.2 : ℂ))) *
          Complex.Gamma ((a : ℂ) + Complex.I * (p.1 : ℂ) + Complex.I * (p.2 : ℂ)) *
          Complex.Gamma ((a : ℂ) - Complex.I * (p.1 : ℂ)) *
          Complex.Gamma ((a : ℂ) - Complex.I * (p.2 : ℂ))) /
        denom a lam p.1 p.2)
      (volume.prod volume) := by
  have hc : 0 < cParam a lam := cParam_pos h
  let C : ℝ := Real.Gamma a * Real.Gamma (a + 2) * Real.Gamma (a + 2) / cParam a lam
  have hdom : Integrable (fun p : ℝ × ℝ => C * ((a ^ 2 + p.1 ^ 2)⁻¹ * (a ^ 2 + p.2 ^ 2)⁻¹))
      (volume.prod volume) :=
    ((integrable_inv_sq_add ha).mul_prod (integrable_inv_sq_add ha)).const_mul C
  have hcont : Continuous (fun p : ℝ × ℝ =>
      (Complex.exp (Complex.I * ((u₁ : ℂ) * (p.1 : ℂ) + (u₂ : ℂ) * (p.2 : ℂ))) *
        Complex.Gamma ((a : ℂ) + Complex.I * (p.1 : ℂ) + Complex.I * (p.2 : ℂ)) *
        Complex.Gamma ((a : ℂ) - Complex.I * (p.1 : ℂ)) *
        Complex.Gamma ((a : ℂ) - Complex.I * (p.2 : ℂ))) /
      denom a lam p.1 p.2) := by
    refine Continuous.div ?_ (by unfold denom; fun_prop) ?_
    · refine (((by fun_prop : Continuous fun p : ℝ × ℝ =>
          Complex.exp (Complex.I * ((u₁ : ℂ) * (p.1 : ℂ) + (u₂ : ℂ) * (p.2 : ℂ)))).mul ?_).mul ?_).mul ?_
      · exact continuous_iff_continuousAt.mpr fun p => by
          refine (Complex.differentiableAt_Gamma _ ?_).continuousAt.comp
            (Continuous.continuousAt (by fun_prop))
          intro m hm
          have hre := congrArg Complex.re hm
          simp at hre
          linarith
      · exact continuous_iff_continuousAt.mpr fun p => by
          refine (Complex.differentiableAt_Gamma _ ?_).continuousAt.comp
            (Continuous.continuousAt (by fun_prop))
          intro m hm
          have hre := congrArg Complex.re hm
          simp at hre
          linarith
      · exact continuous_iff_continuousAt.mpr fun p => by
          refine (Complex.differentiableAt_Gamma _ ?_).continuousAt.comp
            (Continuous.continuousAt (by fun_prop))
          intro m hm
          have hre := congrArg Complex.re hm
          simp at hre
          linarith
    · intro p h0
      have hre := denom_re_pos h p.1 p.2
      rw [h0] at hre; simp at hre
  refine hdom.mono' hcont.aestronglyMeasurable ?_
  refine Eventually.of_forall fun p => ?_
  rw [norm_div, norm_mul, norm_mul, norm_mul]
  have hexp1 : ‖Complex.exp (Complex.I * ((u₁ : ℂ) * (p.1 : ℂ) + (u₂ : ℂ) * (p.2 : ℂ)))‖ = 1 := by
    rw [Complex.norm_exp]
    have : (Complex.I * ((u₁ : ℂ) * (p.1 : ℂ) + (u₂ : ℂ) * (p.2 : ℂ))).re = 0 := by simp
    rw [this, Real.exp_zero]
  rw [hexp1, one_mul]
  have hG0 : ‖Complex.Gamma ((a : ℂ) + Complex.I * (p.1 : ℂ) + Complex.I * (p.2 : ℂ))‖ ≤ Real.Gamma a := by
    have : (a : ℂ) + Complex.I * (p.1 : ℂ) + Complex.I * (p.2 : ℂ) =
        (a : ℂ) + Complex.I * ((p.1 + p.2 : ℝ) : ℂ) := by push_cast; ring
    rw [this]
    exact norm_complex_Gamma_le ha (p.1 + p.2)
  have hG1 : ‖Complex.Gamma ((a : ℂ) - Complex.I * (p.1 : ℂ))‖ ≤ Real.Gamma (a + 2) / (a ^ 2 + p.1 ^ 2) := by
    have : (a : ℂ) - Complex.I * (p.1 : ℂ) = (a : ℂ) + Complex.I * ((-p.1 : ℝ) : ℂ) := by
      push_cast; ring
    rw [this]
    simpa [neg_sq] using norm_complex_Gamma_le_div_sq ha (-p.1)
  have hG2 : ‖Complex.Gamma ((a : ℂ) - Complex.I * (p.2 : ℂ))‖ ≤ Real.Gamma (a + 2) / (a ^ 2 + p.2 ^ 2) := by
    have : (a : ℂ) - Complex.I * (p.2 : ℂ) = (a : ℂ) + Complex.I * ((-p.2 : ℝ) : ℂ) := by
      push_cast; ring
    rw [this]
    simpa [neg_sq] using norm_complex_Gamma_le_div_sq ha (-p.2)
  have hD : cParam a lam ≤ ‖denom a lam p.1 p.2‖ := cParam_le_norm_denom a lam p.1 p.2
  calc ‖Complex.Gamma ((a : ℂ) + Complex.I * (p.1 : ℂ) + Complex.I * (p.2 : ℂ))‖ *
          ‖Complex.Gamma ((a : ℂ) - Complex.I * (p.1 : ℂ))‖ *
          ‖Complex.Gamma ((a : ℂ) - Complex.I * (p.2 : ℂ))‖ / ‖denom a lam p.1 p.2‖
      ≤ (Real.Gamma a * (Real.Gamma (a + 2) / (a ^ 2 + p.1 ^ 2)) *
          (Real.Gamma (a + 2) / (a ^ 2 + p.2 ^ 2))) / cParam a lam := by
        refine div_le_div₀ (by positivity) ?_ hc hD
        exact mul_le_mul (mul_le_mul hG0 hG1 (norm_nonneg _) (Real.Gamma_pos_of_pos ha).le)
          hG2 (norm_nonneg _) (by positivity)
    _ = C * ((a ^ 2 + p.1 ^ 2)⁻¹ * (a ^ 2 + p.2 ^ 2)⁻¹) := by
        dsimp only [C]; ring

/-- Regularized identity for `ε > 0`: replacing `1 / D` with `exp(-ε D) / D` yields the
truncated Schwinger `t ∈ (ε, ∞)` integral. -/
lemma fourierIntegral_eps_eq {a lam : ℝ} (ha : 0 < a)
    (h : (a - 1) ^ 2 + a ^ 2 + a ^ 2 < lam) (u₁ u₂ : ℝ) {ε : ℝ} (hε : 0 < ε) :
    (∫ z₁ : ℝ, ∫ z₂ : ℝ,
      Complex.exp (-(ε : ℂ) * denom a lam z₁ z₂) *
      ((Complex.exp (Complex.I * ((u₁ : ℂ) * (z₁ : ℂ) + (u₂ : ℂ) * (z₂ : ℂ))) *
        Complex.Gamma ((a : ℂ) + Complex.I * (z₁ : ℂ) + Complex.I * (z₂ : ℂ)) *
        Complex.Gamma ((a : ℂ) - Complex.I * (z₁ : ℂ)) *
        Complex.Gamma ((a : ℂ) - Complex.I * (z₂ : ℂ))) /
      denom a lam z₁ z₂)) =
    (((Real.pi * Real.Gamma (3 * a) / Real.sqrt 3) *
      ∫ v₁ : ℝ, ∫ v₂ : ℝ,
        (Real.exp (a * (v₁ + v₂)) / (1 + Real.exp v₁ + Real.exp v₂) ^ (3 * a)) *
          Real.exp (((u₁ - v₁) + (u₂ - v₂)) / 3) *
          ∫ t in Ioi ε, t⁻¹ *
            Real.exp (-(cParam a lam + 2 / 3) * t - (qNorm (u₁ - v₁) (u₂ - v₂)) ^ 2 / (6 * t)) : ℝ) : ℂ) := by
  have hc : 0 < cParam a lam := cParam_pos h
  -- Rewrite the integrand as a triple integral over `(t, v₁, v₂)` inside `(z₁, z₂)`.
  let dirW : ℝ × ℝ → ℝ := fun v =>
    Real.exp (a * (v.1 + v.2)) / (1 + Real.exp v.1 + Real.exp v.2) ^ (3 * a)
  have hdir_int : Integrable dirW (volume.prod volume) := by
    have h1 := dirichlet_integrable ha ha ha
    refine h1.congr (Eventually.of_forall fun v => ?_)
    dsimp only [dirW]
    congr 1
    · congr 1; ring
    · congr 1; ring
  let F5 : ℝ × (ℝ × ℝ) × (ℝ × ℝ) → ℂ := fun q =>
    let t := q.1
    let v := q.2.1
    let z := q.2.2
    ((Real.Gamma (3 * a) : ℝ) : ℂ) *
      Complex.exp (-(t : ℂ) * denom a lam z.1 z.2) *
      Complex.exp (Complex.I * (((u₁ - v.1 : ℝ) : ℂ) * (z.1 : ℂ) + ((u₂ - v.2 : ℝ) : ℂ) * (z.2 : ℂ))) *
      ((dirW v : ℝ) : ℂ)
  let μt : Measure ℝ := volume.restrict (Ioi ε)
  let μ2 : Measure (ℝ × ℝ) := volume.prod volume
  -- Show `F5` is jointly integrable on `μt × μ2 × μ2`.
  have hF5_meas : AEStronglyMeasurable F5 (μt.prod (μ2.prod μ2)) := by
    refine Continuous.aestronglyMeasurable ?_
    dsimp only [F5, dirW]
    refine (((continuous_const.mul ?_).mul ?_).mul ?_)
    · unfold denom; fun_prop
    · fun_prop
    · refine Complex.continuous_ofReal.comp ?_
      refine Continuous.div (by fun_prop) ?_ (fun q => (Real.rpow_pos_of_pos (by positivity) _).ne')
      exact (by fun_prop : Continuous fun q : ℝ × (ℝ × ℝ) × (ℝ × ℝ) =>
        1 + Real.exp q.2.1.1 + Real.exp q.2.1.2).rpow continuous_const (fun _ => Or.inl (by positivity))
  have hF5_int : Integrable F5 (μt.prod (μ2.prod μ2)) := by
    -- Bound `‖F5 (t, v, z)‖ ≤ Γ(3a) * exp(-c * t) * dirW v * exp(-ε * (z₁^2 + z₂^2))` for `t > ε`.
    have hgauss : Integrable (fun z : ℝ × ℝ => Real.exp (-ε * z.1 ^ 2) * Real.exp (-ε * z.2 ^ 2)) μ2 :=
      (integrable_exp_neg_mul_sq hε).mul_prod (integrable_exp_neg_mul_sq hε)
    have hdom_t : Integrable (fun t : ℝ => Real.Gamma (3 * a) * Real.exp (-cParam a lam * t)) μt :=
      (integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hc) ε).const_mul _
    have hdom : Integrable
        (fun q : ℝ × (ℝ × ℝ) × (ℝ × ℝ) =>
          (Real.Gamma (3 * a) * Real.exp (-cParam a lam * q.1)) *
            (dirW q.2.1 * (Real.exp (-ε * q.2.2.1 ^ 2) * Real.exp (-ε * q.2.2.2 ^ 2))))
        (μt.prod (μ2.prod μ2)) :=
      hdom_t.mul_prod (hdir_int.mul_prod hgauss)
    refine hdom.mono' hF5_meas ?_
    have hae : ∀ᵐ q : ℝ × (ℝ × ℝ) × (ℝ × ℝ) ∂(μt.prod (μ2.prod μ2)), ε < q.1 := by
      have hm : MeasurableSet {q : ℝ × (ℝ × ℝ) × (ℝ × ℝ) | ε < q.1} :=
        (isOpen_lt continuous_const continuous_fst).measurableSet
      rw [Measure.ae_prod_iff_ae_ae hm]
      filter_upwards [self_mem_ae_restrict measurableSet_Ioi] with t ht
      exact Eventually.of_forall fun _ => ht
    filter_upwards [hae] with q hqt
    dsimp only [F5]
    rw [norm_mul, norm_mul, norm_mul, Complex.norm_real, Complex.norm_real,
      Real.norm_eq_abs, Real.norm_eq_abs,
      abs_of_pos (Real.Gamma_pos_of_pos (by positivity)),
      abs_of_pos (by dsimp only [dirW]; positivity)]
    have hexp1 : ‖Complex.exp (Complex.I * (((u₁ - q.2.1.1 : ℝ) : ℂ) * (q.2.2.1 : ℂ) +
        ((u₂ - q.2.1.2 : ℝ) : ℂ) * (q.2.2.2 : ℂ)))‖ = 1 := by
      rw [Complex.norm_exp]
      have : (Complex.I * (((u₁ - q.2.1.1 : ℝ) : ℂ) * (q.2.2.1 : ℂ) +
          ((u₂ - q.2.1.2 : ℝ) : ℂ) * (q.2.2.2 : ℂ))).re = 0 := by simp
      rw [this, Real.exp_zero]
    rw [hexp1, mul_one, Complex.norm_exp]
    have hre : (-(q.1 : ℂ) * denom a lam q.2.2.1 q.2.2.2).re =
        -q.1 * (cParam a lam + 2 * q.2.2.1 ^ 2 + 2 * q.2.2.1 * q.2.2.2 + 2 * q.2.2.2 ^ 2) := by
      rw [Complex.mul_re, Complex.neg_re, Complex.neg_im, Complex.ofReal_re, Complex.ofReal_im,
        denom_re]
      ring
    rw [hre]
    have hbd_exp : Real.exp (-q.1 * (cParam a lam + 2 * q.2.2.1 ^ 2 + 2 * q.2.2.1 * q.2.2.2 + 2 * q.2.2.2 ^ 2)) ≤
        Real.exp (-cParam a lam * q.1) * (Real.exp (-ε * q.2.2.1 ^ 2) * Real.exp (-ε * q.2.2.2 ^ 2)) := by
      rw [← Real.exp_add, ← Real.exp_add]
      apply Real.exp_le_exp.mpr
      have hq := quad_ge_sum_sq q.2.2.1 q.2.2.2
      have hsq_nn : 0 ≤ q.2.2.1 ^ 2 + q.2.2.2 ^ 2 := by positivity
      have h1 : ε * (q.2.2.1 ^ 2 + q.2.2.2 ^ 2) ≤ q.1 * (q.2.2.1 ^ 2 + q.2.2.2 ^ 2) :=
        mul_le_mul_of_nonneg_right hqt.le hsq_nn
      have h2 : q.1 * (q.2.2.1 ^ 2 + q.2.2.2 ^ 2) ≤
          q.1 * (2 * q.2.2.1 ^ 2 + 2 * q.2.2.1 * q.2.2.2 + 2 * q.2.2.2 ^ 2) :=
        mul_le_mul_of_nonneg_left hq (lt_trans hε hqt).le
      linarith
    have hG_nn : 0 ≤ Real.Gamma (3 * a) := (Real.Gamma_pos_of_pos (by positivity)).le
    have hd_nn : 0 ≤ dirW q.2.1 := by dsimp only [dirW]; positivity
    calc Real.Gamma (3 * a) *
            Real.exp (-q.1 * (cParam a lam + 2 * q.2.2.1 ^ 2 + 2 * q.2.2.1 * q.2.2.2 + 2 * q.2.2.2 ^ 2)) *
            dirW q.2.1
        ≤ Real.Gamma (3 * a) *
            (Real.exp (-cParam a lam * q.1) * (Real.exp (-ε * q.2.2.1 ^ 2) * Real.exp (-ε * q.2.2.2 ^ 2))) *
            dirW q.2.1 := by gcongr
      _ = Real.Gamma (3 * a) * Real.exp (-cParam a lam * q.1) *
            (dirW q.2.1 * (Real.exp (-ε * q.2.2.1 ^ 2) * Real.exp (-ε * q.2.2.2 ^ 2))) := by ring
  -- Swap integration order using three applications of `integral_integral_swap`.
  have hF5_swap1 :
      (∫ z : ℝ × ℝ, (∫ t in Ioi ε, ∫ v : ℝ × ℝ, F5 (t, v, z) ∂μ2) ∂μ2) =
      (∫ v : ℝ × ℝ, (∫ t in Ioi ε, ∫ z : ℝ × ℝ, F5 (t, v, z) ∂μ2) ∂μ2) := by
    -- Step 1: `∫ t in Ioi ε, ∫ v, ∫ z, F5 (t, v, z) = ∫ t in Ioi ε, ∫ z, ∫ v, F5 (t, v, z)`
    have hstep_t : (∫ t : ℝ, (∫ z : ℝ × ℝ, (∫ v : ℝ × ℝ, F5 (t, v, z) ∂μ2) ∂μ2) ∂μt) =
        ∫ t : ℝ, (∫ v : ℝ × ℝ, (∫ z : ℝ × ℝ, F5 (t, v, z) ∂μ2) ∂μ2) ∂μt := by
      refine integral_congr_ae ?_
      filter_upwards [hF5_int.prod_right_ae] with t ht
      exact (integral_integral_swap ht).symm
    -- Step 2: swap `t` and `z` on LHS
    have htz_int : Integrable (fun p : ℝ × (ℝ × ℝ) => ∫ v : ℝ × ℝ, F5 (p.1, v, p.2) ∂μ2) (μt.prod μ2) := by
      have h1 : Integrable (fun q : ℝ × (ℝ × ℝ) × (ℝ × ℝ) => F5 (q.1, q.2.2, q.2.1))
          (μt.prod (μ2.prod μ2)) := by
        have mp : MeasurePreserving (fun q : ℝ × (ℝ × ℝ) × (ℝ × ℝ) => (q.1, q.2.2, q.2.1))
            (μt.prod (μ2.prod μ2)) (μt.prod (μ2.prod μ2)) :=
          (MeasurePreserving.id μt).prod (Measure.measurePreserving_swap (μ := μ2) (ν := μ2))
        have hemb : MeasurableEmbedding (fun q : ℝ × (ℝ × ℝ) × (ℝ × ℝ) => (q.1, q.2.2, q.2.1)) :=
          ((Homeomorph.refl ℝ).prodCongr (Homeomorph.prodComm (ℝ × ℝ) (ℝ × ℝ))).measurableEmbedding
        exact (mp.integrable_comp_emb hemb).mpr hF5_int
      -- Wait: `h1.integral_prod_right` integrates over `q.2.2`? Let's use `integrable_prod_iff`!
      have hmeas_tz : AEStronglyMeasurable
          (fun p : ℝ × (ℝ × ℝ) => ∫ v : ℝ × ℝ, F5 (p.1, v, p.2) ∂μ2) (μt.prod μ2) := by
        have hsm : StronglyMeasurable (fun q : (ℝ × (ℝ × ℝ)) × (ℝ × ℝ) => F5 (q.1.1, q.2, q.1.2)) :=
          Continuous.stronglyMeasurable (by
            dsimp only [F5, dirW]
            refine (((continuous_const.mul ?_).mul ?_).mul ?_)
            · unfold denom; fun_prop
            · fun_prop
            · refine Complex.continuous_ofReal.comp ?_
              refine Continuous.div (by fun_prop) ?_
                (fun q => (Real.rpow_pos_of_pos (by positivity) _).ne')
              exact (by fun_prop : Continuous fun q : (ℝ × (ℝ × ℝ)) × (ℝ × ℝ) =>
                1 + Real.exp q.2.1 + Real.exp q.2.2).rpow continuous_const
                (fun _ => Or.inl (by positivity)))
        exact hsm.integral_prod_right'.aestronglyMeasurable
      rw [integrable_prod_iff hmeas_tz]
      refine ⟨?_, ?_⟩
      · filter_upwards [hF5_int.prod_right_ae] with t ht
        exact ht.integral_prod_right
      · have hbd : ∀ᵐ t ∂μt,
            (∫ z : ℝ × ℝ, ‖∫ v : ℝ × ℝ, F5 (t, v, z) ∂μ2‖ ∂μ2) ≤
              ∫ q : (ℝ × ℝ) × (ℝ × ℝ), ‖F5 (t, q.1, q.2)‖ ∂(μ2.prod μ2) := by
          filter_upwards [hF5_int.prod_right_ae] with t ht
          calc ∫ z : ℝ × ℝ, ‖∫ v : ℝ × ℝ, F5 (t, v, z) ∂μ2‖ ∂μ2
              ≤ ∫ z : ℝ × ℝ, (∫ v : ℝ × ℝ, ‖F5 (t, v, z)‖ ∂μ2) ∂μ2 := by
                refine integral_mono_ae (ht.integral_prod_right.norm)
                  (ht.norm.integral_prod_right) (Eventually.of_forall fun z => norm_integral_le_integral_norm _)
            _ = ∫ v : ℝ × ℝ, (∫ z : ℝ × ℝ, ‖F5 (t, v, z)‖ ∂μ2) ∂μ2 :=
                (integral_integral_swap ht.norm).symm
            _ = ∫ q : (ℝ × ℝ) × (ℝ × ℝ), ‖F5 (t, q.1, q.2)‖ ∂(μ2.prod μ2) :=
                (integral_prod _ ht.norm).symm
        exact hF5_int.integral_norm_prod_left.mono'
          (hmeas_tz.norm.integral_prod_right')
          (by filter_upwards [hbd] with t ht
              rw [Real.norm_eq_abs, abs_of_nonneg (integral_nonneg fun _ => norm_nonneg _)]
              exact ht)
    -- Step 3: swap `t` and `v` on RHS
    have htv_int : Integrable (fun p : ℝ × (ℝ × ℝ) => ∫ z : ℝ × ℝ, F5 (p.1, p.2, z) ∂μ2) (μt.prod μ2) := by
      have hmeas_tv : AEStronglyMeasurable
          (fun p : ℝ × (ℝ × ℝ) => ∫ z : ℝ × ℝ, F5 (p.1, p.2, z) ∂μ2) (μt.prod μ2) := by
        have hsm : StronglyMeasurable (fun q : (ℝ × (ℝ × ℝ)) × (ℝ × ℝ) => F5 (q.1.1, q.1.2, q.2)) :=
          Continuous.stronglyMeasurable (by
            dsimp only [F5, dirW]
            refine (((continuous_const.mul ?_).mul ?_).mul ?_)
            · unfold denom; fun_prop
            · fun_prop
            · refine Complex.continuous_ofReal.comp ?_
              refine Continuous.div (by fun_prop) ?_
                (fun q => (Real.rpow_pos_of_pos (by positivity) _).ne')
              exact (by fun_prop : Continuous fun q : (ℝ × (ℝ × ℝ)) × (ℝ × ℝ) =>
                1 + Real.exp q.1.2.1 + Real.exp q.1.2.2).rpow continuous_const
                (fun _ => Or.inl (by positivity)))
        exact hsm.integral_prod_right'.aestronglyMeasurable
      rw [integrable_prod_iff hmeas_tv]
      refine ⟨?_, ?_⟩
      · filter_upwards [hF5_int.prod_right_ae] with t ht
        exact ht.integral_prod_left
      · have hbd : ∀ᵐ t ∂μt,
            (∫ v : ℝ × ℝ, ‖∫ z : ℝ × ℝ, F5 (t, v, z) ∂μ2‖ ∂μ2) ≤
              ∫ q : (ℝ × ℝ) × (ℝ × ℝ), ‖F5 (t, q.1, q.2)‖ ∂(μ2.prod μ2) := by
          filter_upwards [hF5_int.prod_right_ae] with t ht
          calc ∫ v : ℝ × ℝ, ‖∫ z : ℝ × ℝ, F5 (t, v, z) ∂μ2‖ ∂μ2
              ≤ ∫ v : ℝ × ℝ, (∫ z : ℝ × ℝ, ‖F5 (t, v, z)‖ ∂μ2) ∂μ2 := by
                refine integral_mono_ae (ht.integral_prod_left.norm)
                  (ht.norm.integral_prod_left) (Eventually.of_forall fun v => norm_integral_le_integral_norm _)
            _ = ∫ q : (ℝ × ℝ) × (ℝ × ℝ), ‖F5 (t, q.1, q.2)‖ ∂(μ2.prod μ2) :=
                (integral_prod _ ht.norm).symm
        exact hF5_int.integral_norm_prod_left.mono'
          (hmeas_tv.norm.integral_prod_right')
          (by filter_upwards [hbd] with t ht
              rw [Real.norm_eq_abs, abs_of_nonneg (integral_nonneg fun _ => norm_nonneg _)]
              exact ht)
    have hL := integral_integral_swap (f := fun t z => ∫ v : ℝ × ℝ, F5 (t, v, z) ∂μ2) htz_int
    have hR := integral_integral_swap (f := fun t v => ∫ z : ℝ × ℝ, F5 (t, v, z) ∂μ2) htv_int
    dsimp only [μt] at hL hR hstep_t
    rw [← hL, hstep_t, hR]
  -- Evaluate LHS side of `hF5_swap1`
  have hLHS_eval : (∫ z : ℝ × ℝ, (∫ t in Ioi ε, ∫ v : ℝ × ℝ, F5 (t, v, z) ∂μ2) ∂μ2) =
      ∫ z₁ : ℝ, ∫ z₂ : ℝ,
        Complex.exp (-(ε : ℂ) * denom a lam z₁ z₂) *
        ((Complex.exp (Complex.I * ((u₁ : ℂ) * (z₁ : ℂ) + (u₂ : ℂ) * (z₂ : ℂ))) *
          Complex.Gamma ((a : ℂ) + Complex.I * (z₁ : ℂ) + Complex.I * (z₂ : ℂ)) *
          Complex.Gamma ((a : ℂ) - Complex.I * (z₁ : ℂ)) *
          Complex.Gamma ((a : ℂ) - Complex.I * (z₂ : ℂ))) /
        denom a lam z₁ z₂) := by
    have hinner : ∀ z : ℝ × ℝ,
        (∫ t in Ioi ε, ∫ v : ℝ × ℝ, F5 (t, v, z) ∂μ2) =
          Complex.exp (-(ε : ℂ) * denom a lam z.1 z.2) *
          ((Complex.exp (Complex.I * ((u₁ : ℂ) * (z.1 : ℂ) + (u₂ : ℂ) * (z.2 : ℂ))) *
            Complex.Gamma ((a : ℂ) + Complex.I * (z.1 : ℂ) + Complex.I * (z.2 : ℂ)) *
            Complex.Gamma ((a : ℂ) - Complex.I * (z.1 : ℂ)) *
            Complex.Gamma ((a : ℂ) - Complex.I * (z.2 : ℂ))) /
          denom a lam z.1 z.2) := by
      intro z
      have hv_eval : ∀ t : ℝ, (∫ v : ℝ × ℝ, F5 (t, v, z) ∂μ2) =
          Complex.exp (-(t : ℂ) * denom a lam z.1 z.2) *
            (Complex.exp (Complex.I * ((u₁ : ℂ) * (z.1 : ℂ) + (u₂ : ℂ) * (z.2 : ℂ))) *
              Complex.Gamma ((a : ℂ) + Complex.I * (z.1 : ℂ) + Complex.I * (z.2 : ℂ)) *
              Complex.Gamma ((a : ℂ) - Complex.I * (z.1 : ℂ)) *
              Complex.Gamma ((a : ℂ) - Complex.I * (z.2 : ℂ))) := by
        intro t
        have hv_rew : ∀ v : ℝ × ℝ, F5 (t, v, z) =
            (Complex.exp (-(t : ℂ) * denom a lam z.1 z.2) *
              Complex.exp (Complex.I * ((u₁ : ℂ) * (z.1 : ℂ) + (u₂ : ℂ) * (z.2 : ℂ))) *
              ((Real.Gamma (3 * a) : ℝ) : ℂ)) *
            (Complex.exp (-Complex.I * ((v.1 : ℂ) * (z.1 : ℂ) + (v.2 : ℂ) * (z.2 : ℂ))) *
              ((dirW v : ℝ) : ℂ)) := by
          intro v
          dsimp only [F5]
          have hexp_s : Complex.exp (Complex.I * (((u₁ - v.1 : ℝ) : ℂ) * (z.1 : ℂ) +
              ((u₂ - v.2 : ℝ) : ℂ) * (z.2 : ℂ))) =
              Complex.exp (Complex.I * ((u₁ : ℂ) * (z.1 : ℂ) + (u₂ : ℂ) * (z.2 : ℂ))) *
              Complex.exp (-Complex.I * ((v.1 : ℂ) * (z.1 : ℂ) + (v.2 : ℂ) * (z.2 : ℂ))) := by
            rw [← Complex.exp_add]; congr 1; push_cast; ring
          rw [hexp_s]; ring
        simp_rw [hv_rew, integral_const_mul]
        have hv_int : Integrable (fun v : ℝ × ℝ =>
            Complex.exp (-Complex.I * ((v.1 : ℂ) * (z.1 : ℂ) + (v.2 : ℂ) * (z.2 : ℂ))) *
              ((dirW v : ℝ) : ℂ)) μ2 := by
          refine hdir_int.mono' (Continuous.aestronglyMeasurable ?_) ?_
          · refine (by fun_prop : Continuous fun v : ℝ × ℝ =>
                Complex.exp (-Complex.I * ((v.1 : ℂ) * (z.1 : ℂ) + (v.2 : ℂ) * (z.2 : ℂ)))).mul
              (Complex.continuous_ofReal.comp ?_)
            dsimp only [dirW]
            refine Continuous.div (by fun_prop) ?_ (fun v => (Real.rpow_pos_of_pos (by positivity) _).ne')
            exact (by fun_prop : Continuous fun v : ℝ × ℝ => 1 + Real.exp v.1 + Real.exp v.2).rpow
              continuous_const (fun _ => Or.inl (by positivity))
          · refine Eventually.of_forall fun v => ?_
            rw [norm_mul, Complex.norm_exp, Complex.norm_real, Real.norm_eq_abs,
              abs_of_pos (by dsimp only [dirW]; positivity)]
            have : (-Complex.I * ((v.1 : ℂ) * (z.1 : ℂ) + (v.2 : ℂ) * (z.2 : ℂ))).re = 0 := by simp
            rw [this, Real.exp_zero, one_mul]
        rw [integral_prod _ hv_int]
        have hdir := dirichlet_gamma_identity ha ha ha z.1 z.2
        have ha3 : a + a + a = 3 * a := by ring
        rw [ha3] at hdir
        have hdir_eq : (∫ v₁ : ℝ, ∫ v₂ : ℝ,
            Complex.exp (-Complex.I * ((v₁ : ℂ) * (z.1 : ℂ) + (v₂ : ℂ) * (z.2 : ℂ))) *
              ((dirW (v₁, v₂) : ℝ) : ℂ)) =
            ∫ v₁ : ℝ, ∫ v₂ : ℝ,
              Complex.exp (-Complex.I * ((v₁ : ℂ) * (z.1 : ℂ) + (v₂ : ℂ) * (z.2 : ℂ))) *
                ((Real.exp (a * v₁ + a * v₂) /
                  (1 + Real.exp v₁ + Real.exp v₂) ^ (3 * a) : ℝ) : ℂ) := by
          refine integral_congr_ae (Eventually.of_forall fun v₁ =>
            integral_congr_ae (Eventually.of_forall fun v₂ => ?_))
          dsimp only [dirW]; congr 3; ring
        rw [hdir_eq]
        calc Complex.exp (-(t : ℂ) * denom a lam z.1 z.2) *
                Complex.exp (Complex.I * ((u₁ : ℂ) * (z.1 : ℂ) + (u₂ : ℂ) * (z.2 : ℂ))) *
                ((Real.Gamma (3 * a) : ℝ) : ℂ) *
                (∫ v₁ : ℝ, ∫ v₂ : ℝ,
                  Complex.exp (-Complex.I * ((v₁ : ℂ) * (z.1 : ℂ) + (v₂ : ℂ) * (z.2 : ℂ))) *
                    ((Real.exp (a * v₁ + a * v₂) /
                      (1 + Real.exp v₁ + Real.exp v₂) ^ (3 * a) : ℝ) : ℂ))
            = Complex.exp (-(t : ℂ) * denom a lam z.1 z.2) *
                Complex.exp (Complex.I * ((u₁ : ℂ) * (z.1 : ℂ) + (u₂ : ℂ) * (z.2 : ℂ))) *
                (((Real.Gamma (3 * a) : ℝ) : ℂ) *
                  ∫ v₁ : ℝ, ∫ v₂ : ℝ,
                    Complex.exp (-Complex.I * ((v₁ : ℂ) * (z.1 : ℂ) + (v₂ : ℂ) * (z.2 : ℂ))) *
                      ((Real.exp (a * v₁ + a * v₂) /
                        (1 + Real.exp v₁ + Real.exp v₂) ^ (3 * a) : ℝ) : ℂ)) := by ring
          _ = Complex.exp (-(t : ℂ) * denom a lam z.1 z.2) *
                Complex.exp (Complex.I * ((u₁ : ℂ) * (z.1 : ℂ) + (u₂ : ℂ) * (z.2 : ℂ))) *
                (Complex.Gamma ((a : ℂ) + Complex.I * (z.1 : ℂ) + Complex.I * (z.2 : ℂ)) *
                  Complex.Gamma ((a : ℂ) - Complex.I * (z.1 : ℂ)) *
                  Complex.Gamma ((a : ℂ) - Complex.I * (z.2 : ℂ))) := by rw [hdir]
          _ = _ := by ring
      simp_rw [hv_eval, integral_mul_const, integral_cexp_neg_mul_Ioi (denom_re_pos h z.1 z.2) ε]
      ring
    simp_rw [hinner]
    have hL_int : Integrable (fun z : ℝ × ℝ =>
        Complex.exp (-(ε : ℂ) * denom a lam z.1 z.2) *
        ((Complex.exp (Complex.I * ((u₁ : ℂ) * (z.1 : ℂ) + (u₂ : ℂ) * (z.2 : ℂ))) *
          Complex.Gamma ((a : ℂ) + Complex.I * (z.1 : ℂ) + Complex.I * (z.2 : ℂ)) *
          Complex.Gamma ((a : ℂ) - Complex.I * (z.1 : ℂ)) *
          Complex.Gamma ((a : ℂ) - Complex.I * (z.2 : ℂ))) /
        denom a lam z.1 z.2)) μ2 := by
      refine (integrable_fourier_integrand ha h u₁ u₂).norm.mono' ?_ ?_
      · exact ((by unfold denom; fun_prop : Continuous fun z : ℝ × ℝ =>
            Complex.exp (-(ε : ℂ) * denom a lam z.1 z.2)).aestronglyMeasurable).mul
          (integrable_fourier_integrand ha h u₁ u₂).aestronglyMeasurable
      · refine Eventually.of_forall fun z => ?_
        rw [norm_mul, Complex.norm_exp]
        have hre : (-(ε : ℂ) * denom a lam z.1 z.2).re ≤ 0 := by
          rw [Complex.mul_re, Complex.neg_re, Complex.neg_im, Complex.ofReal_re, Complex.ofReal_im]
          have := denom_re_pos h z.1 z.2
          nlinarith
        have hexp : Real.exp (-(ε : ℂ) * denom a lam z.1 z.2).re ≤ 1 := Real.exp_le_one_iff.mpr hre
        calc Real.exp (-(ε : ℂ) * denom a lam z.1 z.2).re * _ ≤ 1 * _ :=
              mul_le_mul_of_nonneg_right hexp (norm_nonneg _)
          _ = _ := one_mul _
    exact integral_prod _ hL_int
  -- Evaluate RHS side of `hF5_swap1`
  have hRHS_eval : (∫ v : ℝ × ℝ, (∫ t in Ioi ε, ∫ z : ℝ × ℝ, F5 (t, v, z) ∂μ2) ∂μ2) =
      (((Real.pi * Real.Gamma (3 * a) / Real.sqrt 3) *
        ∫ v₁ : ℝ, ∫ v₂ : ℝ,
          (Real.exp (a * (v₁ + v₂)) / (1 + Real.exp v₁ + Real.exp v₂) ^ (3 * a)) *
            Real.exp (((u₁ - v₁) + (u₂ - v₂)) / 3) *
            ∫ t in Ioi ε, t⁻¹ *
              Real.exp (-(cParam a lam + 2 / 3) * t - (qNorm (u₁ - v₁) (u₂ - v₂)) ^ 2 / (6 * t)) : ℝ) : ℂ) := by
    have hz_eval : ∀ (v : ℝ × ℝ) (t : ℝ), 0 < t →
        (∫ z : ℝ × ℝ, F5 (t, v, z) ∂μ2) =
          (((Real.pi * Real.Gamma (3 * a) / Real.sqrt 3) * dirW v *
            Real.exp (((u₁ - v.1) + (u₂ - v.2)) / 3) *
            (t⁻¹ * Real.exp (-(cParam a lam + 2 / 3) * t -
              (qNorm (u₁ - v.1) (u₂ - v.2)) ^ 2 / (6 * t))) : ℝ) : ℂ) := by
      intro v t ht
      have hz_int : Integrable (fun z : ℝ × ℝ => F5 (t, v, z)) μ2 := by
        have hgauss : Integrable (fun z : ℝ × ℝ => Real.exp (-t * z.1 ^ 2) * Real.exp (-t * z.2 ^ 2)) μ2 :=
          (integrable_exp_neg_mul_sq ht).mul_prod (integrable_exp_neg_mul_sq ht)
        refine (hgauss.const_mul (Real.Gamma (3 * a) * Real.exp (-cParam a lam * t) * dirW v)).mono'
          (Continuous.aestronglyMeasurable (by dsimp only [F5]; unfold denom; fun_prop)) ?_
        refine Eventually.of_forall fun z => ?_
        dsimp only [F5]
        rw [norm_mul, norm_mul, norm_mul, Complex.norm_real, Complex.norm_real,
          Real.norm_eq_abs, Real.norm_eq_abs,
          abs_of_pos (Real.Gamma_pos_of_pos (by positivity)),
          abs_of_pos (by dsimp only [dirW]; positivity)]
        have hexp1 : ‖Complex.exp (Complex.I * (((u₁ - v.1 : ℝ) : ℂ) * (z.1 : ℂ) +
            ((u₂ - v.2 : ℝ) : ℂ) * (z.2 : ℂ)))‖ = 1 := by
          rw [Complex.norm_exp]
          have : (Complex.I * (((u₁ - v.1 : ℝ) : ℂ) * (z.1 : ℂ) +
              ((u₂ - v.2 : ℝ) : ℂ) * (z.2 : ℂ))).re = 0 := by simp
          rw [this, Real.exp_zero]
        rw [hexp1, mul_one, Complex.norm_exp]
        have hre : (-(t : ℂ) * denom a lam z.1 z.2).re =
            -t * (cParam a lam + 2 * z.1 ^ 2 + 2 * z.1 * z.2 + 2 * z.2 ^ 2) := by
          rw [Complex.mul_re, Complex.neg_re, Complex.neg_im, Complex.ofReal_re, Complex.ofReal_im,
            denom_re]
          ring
        rw [hre]
        have hbd : Real.exp (-t * (cParam a lam + 2 * z.1 ^ 2 + 2 * z.1 * z.2 + 2 * z.2 ^ 2)) ≤
            Real.exp (-cParam a lam * t) * (Real.exp (-t * z.1 ^ 2) * Real.exp (-t * z.2 ^ 2)) := by
          rw [← Real.exp_add, ← Real.exp_add]
          apply Real.exp_le_exp.mpr
          nlinarith [quad_ge_sum_sq z.1 z.2]
        have hG_nn : 0 ≤ Real.Gamma (3 * a) := (Real.Gamma_pos_of_pos (by positivity)).le
        have hd_nn : 0 ≤ dirW v := by dsimp only [dirW]; positivity
        calc Real.Gamma (3 * a) * Real.exp (-t * (cParam a lam + 2 * z.1 ^ 2 + 2 * z.1 * z.2 + 2 * z.2 ^ 2)) * dirW v
            ≤ Real.Gamma (3 * a) * (Real.exp (-cParam a lam * t) * (Real.exp (-t * z.1 ^ 2) * Real.exp (-t * z.2 ^ 2))) * dirW v := by gcongr
          _ = Real.Gamma (3 * a) * Real.exp (-cParam a lam * t) * dirW v * (Real.exp (-t * z.1 ^ 2) * Real.exp (-t * z.2 ^ 2)) := by ring
      rw [integral_prod _ hz_int]
      have hz_rew : ∀ z₁ z₂ : ℝ, F5 (t, v, (z₁, z₂)) =
          (((Real.Gamma (3 * a) * dirW v * Real.exp (-cParam a lam * t) : ℝ) : ℂ)) *
            Complex.exp (Complex.I * (((u₁ - v.1 : ℝ) : ℂ) * (z₁ : ℂ) + ((u₂ - v.2 : ℝ) : ℂ) * (z₂ : ℂ)) -
              (t : ℂ) * (((2 * z₁ ^ 2 + 2 * z₁ * z₂ + 2 * z₂ ^ 2 : ℝ) : ℂ) +
                ((2 * (z₁ + z₂) : ℝ) : ℂ) * Complex.I)) := by
        intro z₁ z₂
        dsimp only [F5]
        rw [denom_eq]
        rw [show ((Real.Gamma (3 * a) * dirW v * Real.exp (-cParam a lam * t) : ℝ) : ℂ) =
            ((Real.Gamma (3 * a) : ℝ) : ℂ) * ((dirW v : ℝ) : ℂ) *
              Complex.exp ((-cParam a lam * t : ℝ) : ℂ) by
          rw [Complex.ofReal_mul, Complex.ofReal_mul, Complex.ofReal_exp]]
        have h1 : Complex.exp (-(t : ℂ) *
              (((cParam a lam + 2 * z₁ ^ 2 + 2 * z₁ * z₂ + 2 * z₂ ^ 2 : ℝ) : ℂ) +
                ((2 * (z₁ + z₂) : ℝ) : ℂ) * Complex.I)) *
            Complex.exp (Complex.I * (((u₁ - v.1 : ℝ) : ℂ) * (z₁ : ℂ) + ((u₂ - v.2 : ℝ) : ℂ) * (z₂ : ℂ))) =
            Complex.exp ((-cParam a lam * t : ℝ) : ℂ) *
            Complex.exp (Complex.I * (((u₁ - v.1 : ℝ) : ℂ) * (z₁ : ℂ) + ((u₂ - v.2 : ℝ) : ℂ) * (z₂ : ℂ)) -
              (t : ℂ) * (((2 * z₁ ^ 2 + 2 * z₁ * z₂ + 2 * z₂ ^ 2 : ℝ) : ℂ) +
                ((2 * (z₁ + z₂) : ℝ) : ℂ) * Complex.I)) := by
          rw [← Complex.exp_add, ← Complex.exp_add]
          congr 1; push_cast; ring
        have hassoc : ((Real.Gamma (3 * a) : ℝ) : ℂ) *
              Complex.exp (-(t : ℂ) *
                (((cParam a lam + 2 * z₁ ^ 2 + 2 * z₁ * z₂ + 2 * z₂ ^ 2 : ℝ) : ℂ) +
                  ((2 * (z₁ + z₂) : ℝ) : ℂ) * Complex.I)) *
              Complex.exp (Complex.I * (((u₁ - v.1 : ℝ) : ℂ) * (z₁ : ℂ) + ((u₂ - v.2 : ℝ) : ℂ) * (z₂ : ℂ))) *
              ((dirW v : ℝ) : ℂ) =
            ((Real.Gamma (3 * a) : ℝ) : ℂ) * ((dirW v : ℝ) : ℂ) *
              (Complex.exp (-(t : ℂ) *
                (((cParam a lam + 2 * z₁ ^ 2 + 2 * z₁ * z₂ + 2 * z₂ ^ 2 : ℝ) : ℂ) +
                  ((2 * (z₁ + z₂) : ℝ) : ℂ) * Complex.I)) *
              Complex.exp (Complex.I * (((u₁ - v.1 : ℝ) : ℂ) * (z₁ : ℂ) + ((u₂ - v.2 : ℝ) : ℂ) * (z₂ : ℂ)))) := by
          ring
        rw [hassoc, h1]
        ring
      simp_rw [hz_rew, integral_const_mul, gaussian_2d_fourier ht (u₁ - v.1) (u₂ - v.2)]
      rw [← Complex.ofReal_mul]
      congr 1
      rw [qNorm_sq]
      have hexp_comb : Real.exp (-cParam a lam * t) *
          Real.exp (((u₁ - v.1) + (u₂ - v.2)) / 3 - (2 / 3 : ℝ) * t -
            ((u₁ - v.1) ^ 2 - (u₁ - v.1) * (u₂ - v.2) + (u₂ - v.2) ^ 2) / (6 * t)) =
          Real.exp (((u₁ - v.1) + (u₂ - v.2)) / 3) *
          Real.exp (-(cParam a lam + 2 / 3) * t -
            ((u₁ - v.1) ^ 2 - (u₁ - v.1) * (u₂ - v.2) + (u₂ - v.2) ^ 2) / (6 * t)) := by
        rw [← Real.exp_add, ← Real.exp_add]
        congr 1; ring
      calc Real.Gamma (3 * a) * dirW v * Real.exp (-cParam a lam * t) *
            (Real.pi / (Real.sqrt 3 * t) *
              Real.exp (((u₁ - v.1) + (u₂ - v.2)) / 3 - (2 / 3 : ℝ) * t -
                ((u₁ - v.1) ^ 2 - (u₁ - v.1) * (u₂ - v.2) + (u₂ - v.2) ^ 2) / (6 * t)))
          = (Real.pi * Real.Gamma (3 * a) / Real.sqrt 3) * dirW v * t⁻¹ *
            (Real.exp (-cParam a lam * t) *
              Real.exp (((u₁ - v.1) + (u₂ - v.2)) / 3 - (2 / 3 : ℝ) * t -
                ((u₁ - v.1) ^ 2 - (u₁ - v.1) * (u₂ - v.2) + (u₂ - v.2) ^ 2) / (6 * t))) := by
              field_simp
        _ = (Real.pi * Real.Gamma (3 * a) / Real.sqrt 3) * dirW v *
            Real.exp (((u₁ - v.1) + (u₂ - v.2)) / 3) *
            (t⁻¹ * Real.exp (-(cParam a lam + 2 / 3) * t -
              ((u₁ - v.1) ^ 2 - (u₁ - v.1) * (u₂ - v.2) + (u₂ - v.2) ^ 2) / (6 * t))) := by
              rw [hexp_comb]; ring
    have hv_t_eval : ∀ v : ℝ × ℝ,
        (∫ t in Ioi ε, ∫ z : ℝ × ℝ, F5 (t, v, z) ∂μ2) =
          (((Real.pi * Real.Gamma (3 * a) / Real.sqrt 3) * dirW v *
            Real.exp (((u₁ - v.1) + (u₂ - v.2)) / 3) *
            ∫ t in Ioi ε, t⁻¹ *
              Real.exp (-(cParam a lam + 2 / 3) * t - (qNorm (u₁ - v.1) (u₂ - v.2)) ^ 2 / (6 * t)) : ℝ) : ℂ) := by
      intro v
      have hcongr : ∫ t in Ioi ε, ∫ z : ℝ × ℝ, F5 (t, v, z) ∂μ2 =
          ∫ t in Ioi ε,
            (((Real.pi * Real.Gamma (3 * a) / Real.sqrt 3) * dirW v *
              Real.exp (((u₁ - v.1) + (u₂ - v.2)) / 3) *
              (t⁻¹ * Real.exp (-(cParam a lam + 2 / 3) * t -
                (qNorm (u₁ - v.1) (u₂ - v.2)) ^ 2 / (6 * t))) : ℝ) : ℂ) := by
        refine setIntegral_congr_fun measurableSet_Ioi fun t ht => ?_
        exact hz_eval v t (lt_trans hε ht)
      rw [hcongr]
      have hof : (∫ t in Ioi ε,
          (((Real.pi * Real.Gamma (3 * a) / Real.sqrt 3) * dirW v *
            Real.exp (((u₁ - v.1) + (u₂ - v.2)) / 3) *
            (t⁻¹ * Real.exp (-(cParam a lam + 2 / 3) * t -
              (qNorm (u₁ - v.1) (u₂ - v.2)) ^ 2 / (6 * t))) : ℝ) : ℂ)) =
          ((∫ t in Ioi ε,
            (Real.pi * Real.Gamma (3 * a) / Real.sqrt 3) * dirW v *
              Real.exp (((u₁ - v.1) + (u₂ - v.2)) / 3) *
              (t⁻¹ * Real.exp (-(cParam a lam + 2 / 3) * t -
                (qNorm (u₁ - v.1) (u₂ - v.2)) ^ 2 / (6 * t))) : ℝ) : ℂ) :=
        integral_ofReal
      rw [hof]
      congr 1
      rw [integral_const_mul]
    simp_rw [hv_t_eval]
    have hof2 : (∫ v : ℝ × ℝ,
        (((Real.pi * Real.Gamma (3 * a) / Real.sqrt 3) * dirW v *
          Real.exp (((u₁ - v.1) + (u₂ - v.2)) / 3) *
          (∫ t in Ioi ε, t⁻¹ *
            Real.exp (-(cParam a lam + 2 / 3) * t - (qNorm (u₁ - v.1) (u₂ - v.2)) ^ 2 / (6 * t))) : ℝ) : ℂ) ∂μ2) =
        ((∫ v : ℝ × ℝ,
          (Real.pi * Real.Gamma (3 * a) / Real.sqrt 3) * dirW v *
            Real.exp (((u₁ - v.1) + (u₂ - v.2)) / 3) *
            (∫ t in Ioi ε, t⁻¹ *
              Real.exp (-(cParam a lam + 2 / 3) * t - (qNorm (u₁ - v.1) (u₂ - v.2)) ^ 2 / (6 * t))) ∂μ2 : ℝ) : ℂ) :=
      integral_ofReal
    rw [hof2]
    congr 1
    simp_rw [mul_assoc]
    rw [integral_const_mul]
    -- Convert `∫ v : ℝ × ℝ, ... ∂μ2` to iterated `∫ v₁, ∫ v₂, ...`
    have hR_int : Integrable (fun v : ℝ × ℝ =>
        dirW v * (Real.exp (((u₁ - v.1) + (u₂ - v.2)) / 3) *
          ∫ t in Ioi ε, t⁻¹ *
            Real.exp (-(cParam a lam + 2 / 3) * t - (qNorm (u₁ - v.1) (u₂ - v.2)) ^ 2 / (6 * t)))) μ2 := by
      have hK_shift : Integrable (fun v : ℝ × ℝ =>
          2 * (Real.exp (((u₁ - v.1) + (u₂ - v.2)) / 3) *
            besselK0 (kappa a lam * qNorm (u₁ - v.1) (u₂ - v.2)))) μ2 := by
        have hK := (integrable_bessel_kernel h).const_mul 2
        have mp : MeasurePreserving (fun v : ℝ × ℝ => (u₁ - v.1, u₂ - v.2)) μ2 μ2 :=
          (Measure.measurePreserving_sub_left volume u₁).prod
            (Measure.measurePreserving_sub_left volume u₂)
        have hemb : MeasurableEmbedding (fun v : ℝ × ℝ => (u₁ - v.1, u₂ - v.2)) :=
          ((Homeomorph.subLeft u₁).prodCongr (Homeomorph.subLeft u₂)).measurableEmbedding
        exact (mp.integrable_comp_emb hemb).mpr hK
      have hmeas : AEStronglyMeasurable (fun v : ℝ × ℝ =>
          dirW v * (Real.exp (((u₁ - v.1) + (u₂ - v.2)) / 3) *
            ∫ t in Ioi ε, t⁻¹ *
              Real.exp (-(cParam a lam + 2 / 3) * t - (qNorm (u₁ - v.1) (u₂ - v.2)) ^ 2 / (6 * t)))) μ2 := by
        refine Measurable.aestronglyMeasurable ?_
        have h1 : Measurable dirW := by
          dsimp only [dirW]
          exact (by fun_prop : Measurable fun v : ℝ × ℝ => Real.exp (a * (v.1 + v.2))).div
            ((by fun_prop : Measurable fun v : ℝ × ℝ => 1 + Real.exp v.1 + Real.exp v.2).pow_const _)
        have h2 : Measurable (fun v : ℝ × ℝ =>
            ∫ t in Ioi ε, t⁻¹ *
              Real.exp (-(cParam a lam + 2 / 3) * t - (qNorm (u₁ - v.1) (u₂ - v.2)) ^ 2 / (6 * t))) := by
          have hsm : StronglyMeasurable (fun p : (ℝ × ℝ) × ℝ =>
              p.2⁻¹ * Real.exp (-(cParam a lam + 2 / 3) * p.2 - (qNorm (u₁ - p.1.1) (u₂ - p.1.2)) ^ 2 / (6 * p.2))) :=
            Measurable.stronglyMeasurable (by unfold qNorm; fun_prop)
          exact (hsm.integral_prod_right' (ν := volume.restrict (Ioi ε))).measurable
        exact h1.mul ((by fun_prop : Measurable fun v : ℝ × ℝ =>
          Real.exp (((u₁ - v.1) + (u₂ - v.2)) / 3)).mul h2)
      refine hK_shift.mono' hmeas ?_
      have hae : ∀ᵐ v : ℝ × ℝ ∂μ2, (u₁ - v.1, u₂ - v.2) ≠ (0, 0) := by
        rw [ae_iff]
        have hset : {v : ℝ × ℝ | ¬ (u₁ - v.1, u₂ - v.2) ≠ (0, 0)} = {(u₁, u₂)} := by
          ext ⟨v₁, v₂⟩
          simp only [mem_ofPred_eq, not_not, Prod.mk.injEq, mem_singleton_iff]
          constructor <;> rintro ⟨h1, h2⟩ <;> exact ⟨by linarith, by linarith⟩
        rw [hset]
        exact measure_singleton (u₁, u₂)
      filter_upwards [hae] with v hv
      have hq_pos : 0 < qNorm (u₁ - v.1) (u₂ - v.2) := qNorm_pos_of_ne hv
      have hβ_pos : 0 < (qNorm (u₁ - v.1) (u₂ - v.2)) ^ 2 / 6 := by positivity
      have hα_pos : 0 < cParam a lam + 2 / 3 := by linarith
      have hint_t := integrableOn_inv_mul_exp_neg hα_pos hβ_pos
      have hle_t : (∫ t in Ioi ε, t⁻¹ *
            Real.exp (-(cParam a lam + 2 / 3) * t - (qNorm (u₁ - v.1) (u₂ - v.2)) ^ 2 / (6 * t))) ≤
          2 * besselK0 (kappa a lam * qNorm (u₁ - v.1) (u₂ - v.2)) := by
        have hrew_t : ∀ t : ℝ, (qNorm (u₁ - v.1) (u₂ - v.2)) ^ 2 / (6 * t) =
            ((qNorm (u₁ - v.1) (u₂ - v.2)) ^ 2 / 6) / t := fun t => by ring
        simp_rw [hrew_t]
        have hsub_t : Ioi ε ⊆ Ioi (0 : ℝ) := fun t ht => lt_trans hε ht
        have hmono' : (∫ t in Ioi ε, t⁻¹ *
              Real.exp (-(cParam a lam + 2 / 3) * t - ((qNorm (u₁ - v.1) (u₂ - v.2)) ^ 2 / 6) / t)) ≤
            ∫ t in Ioi (0 : ℝ), t⁻¹ *
              Real.exp (-(cParam a lam + 2 / 3) * t - ((qNorm (u₁ - v.1) (u₂ - v.2)) ^ 2 / 6) / t) := by
          refine setIntegral_mono_set hint_t ?_ (Eventually.of_forall hsub_t)
          filter_upwards [self_mem_ae_restrict measurableSet_Ioi] with t ht
          exact mul_nonneg (inv_nonneg.mpr ht.le) (Real.exp_pos _).le
        rw [integral_inv_mul_exp_neg_eq_two_besselK0 hα_pos hβ_pos] at hmono'
        have harg : 2 * Real.sqrt ((cParam a lam + 2 / 3) * ((qNorm (u₁ - v.1) (u₂ - v.2)) ^ 2 / 6)) =
            kappa a lam * qNorm (u₁ - v.1) (u₂ - v.2) := by
          have hsq : (2 * Real.sqrt ((cParam a lam + 2 / 3) * ((qNorm (u₁ - v.1) (u₂ - v.2)) ^ 2 / 6))) ^ 2 =
              (kappa a lam * qNorm (u₁ - v.1) (u₂ - v.2)) ^ 2 := by
            rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity), kappa_sq h]
            ring
          have hnn1 : 0 ≤ 2 * Real.sqrt ((cParam a lam + 2 / 3) * ((qNorm (u₁ - v.1) (u₂ - v.2)) ^ 2 / 6)) := by positivity
          have hnn2 : 0 ≤ kappa a lam * qNorm (u₁ - v.1) (u₂ - v.2) := mul_nonneg (kappa_pos h).le hq_pos.le
          nlinarith [sq_nonneg (2 * Real.sqrt ((cParam a lam + 2 / 3) * ((qNorm (u₁ - v.1) (u₂ - v.2)) ^ 2 / 6)) -
            kappa a lam * qNorm (u₁ - v.1) (u₂ - v.2))]
        rwa [harg] at hmono'
      have hdir_le1 : dirW v ≤ 1 := by
        dsimp only [dirW]
        rw [div_le_one (Real.rpow_pos_of_pos (by positivity) _)]
        have h1 : 1 ≤ (1 + Real.exp v.1 + Real.exp v.2) ^ a :=
          Real.one_le_rpow (by linarith [Real.exp_pos v.1, Real.exp_pos v.2]) ha.le
        have h2 : Real.exp (a * v.1) ≤ (1 + Real.exp v.1 + Real.exp v.2) ^ a := by
          rw [show Real.exp (a * v.1) = (Real.exp v.1) ^ a by
            rw [Real.rpow_def_of_pos (Real.exp_pos v.1), Real.log_exp, mul_comm]]
          exact Real.rpow_le_rpow (Real.exp_pos v.1).le (by linarith [Real.exp_pos v.2]) ha.le
        have h3 : Real.exp (a * v.2) ≤ (1 + Real.exp v.1 + Real.exp v.2) ^ a := by
          rw [show Real.exp (a * v.2) = (Real.exp v.2) ^ a by
            rw [Real.rpow_def_of_pos (Real.exp_pos v.2), Real.log_exp, mul_comm]]
          exact Real.rpow_le_rpow (Real.exp_pos v.2).le (by linarith [Real.exp_pos v.1]) ha.le
        have hpow : (1 + Real.exp v.1 + Real.exp v.2) ^ (3 * a) =
            (1 + Real.exp v.1 + Real.exp v.2) ^ a *
            (1 + Real.exp v.1 + Real.exp v.2) ^ a *
            (1 + Real.exp v.1 + Real.exp v.2) ^ a := by
          rw [show 3 * a = a + a + a by ring, Real.rpow_add (by positivity),
            Real.rpow_add (by positivity)]
        rw [hpow, show a * (v.1 + v.2) = a * v.1 + a * v.2 by ring, Real.exp_add]
        have hprod12 : Real.exp (a * v.1) * Real.exp (a * v.2) ≤
            (1 + Real.exp v.1 + Real.exp v.2) ^ a * (1 + Real.exp v.1 + Real.exp v.2) ^ a :=
          mul_le_mul h2 h3 (Real.exp_pos _).le (by positivity)
        calc Real.exp (a * v.1) * Real.exp (a * v.2)
            = 1 * (Real.exp (a * v.1) * Real.exp (a * v.2)) := (one_mul _).symm
          _ ≤ (1 + Real.exp v.1 + Real.exp v.2) ^ a *
              ((1 + Real.exp v.1 + Real.exp v.2) ^ a * (1 + Real.exp v.1 + Real.exp v.2) ^ a) :=
              mul_le_mul h1 hprod12 (by positivity) (by positivity)
          _ = _ := by ring
      have hnn_int : 0 ≤ ∫ t in Ioi ε, t⁻¹ *
          Real.exp (-(cParam a lam + 2 / 3) * t - (qNorm (u₁ - v.1) (u₂ - v.2)) ^ 2 / (6 * t)) :=
        setIntegral_nonneg measurableSet_Ioi fun t ht =>
          mul_nonneg (inv_nonneg.mpr (lt_trans hε ht).le) (Real.exp_pos _).le
      rw [Real.norm_eq_abs, abs_of_nonneg (by dsimp only [dirW]; positivity)]
      calc dirW v * (Real.exp (((u₁ - v.1) + (u₂ - v.2)) / 3) *
            ∫ t in Ioi ε, t⁻¹ *
              Real.exp (-(cParam a lam + 2 / 3) * t - (qNorm (u₁ - v.1) (u₂ - v.2)) ^ 2 / (6 * t)))
          ≤ 1 * (Real.exp (((u₁ - v.1) + (u₂ - v.2)) / 3) *
            (2 * besselK0 (kappa a lam * qNorm (u₁ - v.1) (u₂ - v.2)))) := by
            gcongr
        _ = 2 * (Real.exp (((u₁ - v.1) + (u₂ - v.2)) / 3) *
            besselK0 (kappa a lam * qNorm (u₁ - v.1) (u₂ - v.2))) := by ring
    rw [integral_prod _ hR_int]
  rw [← hLHS_eval, hF5_swap1, hRHS_eval]

/-- Part 1a: Exact `K₀`-convolution simplification of `fourierIntegral`. -/
lemma fourierIntegral_eq_besselConv {a lam : ℝ} (ha : 0 < a)
    (h : (a - 1) ^ 2 + a ^ 2 + a ^ 2 < lam) (u₁ u₂ : ℝ) :
    fourierIntegral a lam u₁ u₂ = (besselConv a lam u₁ u₂ : ℂ) := by
  -- Pass to the limit `ε = 1 / (n + 1) → 0⁺` in `fourierIntegral_eps_eq`.
  let ε : ℕ → ℝ := fun n => ((n : ℝ) + 1)⁻¹
  have hε_pos : ∀ n : ℕ, 0 < ε n := fun n => by dsimp only [ε]; positivity
  have hε_tend : Tendsto ε atTop (nhds 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  -- LHS converges to `fourierIntegral a lam u₁ u₂`
  have hLHS : Tendsto (fun n : ℕ =>
      ∫ z₁ : ℝ, ∫ z₂ : ℝ,
        Complex.exp (-(ε n : ℂ) * denom a lam z₁ z₂) *
        ((Complex.exp (Complex.I * ((u₁ : ℂ) * (z₁ : ℂ) + (u₂ : ℂ) * (z₂ : ℂ))) *
          Complex.Gamma ((a : ℂ) + Complex.I * (z₁ : ℂ) + Complex.I * (z₂ : ℂ)) *
          Complex.Gamma ((a : ℂ) - Complex.I * (z₁ : ℂ)) *
          Complex.Gamma ((a : ℂ) - Complex.I * (z₂ : ℂ))) /
        denom a lam z₁ z₂)) atTop (nhds (fourierIntegral a lam u₁ u₂)) := by
    let g : ℝ × ℝ → ℂ := fun p =>
      (Complex.exp (Complex.I * ((u₁ : ℂ) * (p.1 : ℂ) + (u₂ : ℂ) * (p.2 : ℂ))) *
        Complex.Gamma ((a : ℂ) + Complex.I * (p.1 : ℂ) + Complex.I * (p.2 : ℂ)) *
        Complex.Gamma ((a : ℂ) - Complex.I * (p.1 : ℂ)) *
        Complex.Gamma ((a : ℂ) - Complex.I * (p.2 : ℂ))) /
      denom a lam p.1 p.2
    have hg_int : Integrable g (volume.prod volume) := integrable_fourier_integrand ha h u₁ u₂
    have heq_f : fourierIntegral a lam u₁ u₂ = ∫ p : ℝ × ℝ, g p ∂(volume.prod volume) := by
      unfold fourierIntegral
      exact (integral_prod g hg_int).symm
    have heq_n : ∀ n : ℕ,
        (∫ z₁ : ℝ, ∫ z₂ : ℝ, Complex.exp (-(ε n : ℂ) * denom a lam z₁ z₂) * g (z₁, z₂)) =
          ∫ p : ℝ × ℝ, Complex.exp (-(ε n : ℂ) * denom a lam p.1 p.2) * g p ∂(volume.prod volume) := by
      intro n
      have hnt : Integrable (fun p : ℝ × ℝ => Complex.exp (-(ε n : ℂ) * denom a lam p.1 p.2) * g p)
          (volume.prod volume) := by
        refine hg_int.norm.mono' ?_ ?_
        · exact ((by unfold denom; fun_prop : Continuous fun p : ℝ × ℝ =>
              Complex.exp (-(ε n : ℂ) * denom a lam p.1 p.2)).aestronglyMeasurable).mul
            hg_int.aestronglyMeasurable
        · refine Eventually.of_forall fun p => ?_
          rw [norm_mul, Complex.norm_exp]
          have hre : (-(ε n : ℂ) * denom a lam p.1 p.2).re ≤ 0 := by
            rw [Complex.mul_re, Complex.neg_re, Complex.neg_im, Complex.ofReal_re, Complex.ofReal_im]
            have := denom_re_pos h p.1 p.2
            have := hε_pos n
            nlinarith
          calc Real.exp (-(ε n : ℂ) * denom a lam p.1 p.2).re * ‖g p‖
              ≤ 1 * ‖g p‖ := mul_le_mul_of_nonneg_right (Real.exp_le_one_iff.mpr hre) (norm_nonneg _)
            _ = ‖g p‖ := one_mul _
      exact (integral_prod _ hnt).symm
    rw [heq_f]
    simp_rw [show ∀ n, (∫ z₁ : ℝ, ∫ z₂ : ℝ,
        Complex.exp (-(ε n : ℂ) * denom a lam z₁ z₂) *
        ((Complex.exp (Complex.I * ((u₁ : ℂ) * (z₁ : ℂ) + (u₂ : ℂ) * (z₂ : ℂ))) *
          Complex.Gamma ((a : ℂ) + Complex.I * (z₁ : ℂ) + Complex.I * (z₂ : ℂ)) *
          Complex.Gamma ((a : ℂ) - Complex.I * (z₁ : ℂ)) *
          Complex.Gamma ((a : ℂ) - Complex.I * (z₂ : ℂ))) /
        denom a lam z₁ z₂)) =
        ∫ p : ℝ × ℝ, Complex.exp (-(ε n : ℂ) * denom a lam p.1 p.2) * g p ∂(volume.prod volume)
      from heq_n]
    refine tendsto_integral_of_dominated_convergence (fun p => ‖g p‖) ?_ hg_int.norm ?_ ?_
    · intro n
      exact ((by unfold denom; fun_prop : Continuous fun p : ℝ × ℝ =>
          Complex.exp (-(ε n : ℂ) * denom a lam p.1 p.2)).aestronglyMeasurable).mul
        hg_int.aestronglyMeasurable
    · intro n
      refine Eventually.of_forall fun p => ?_
      rw [norm_mul, Complex.norm_exp]
      have hre : (-(ε n : ℂ) * denom a lam p.1 p.2).re ≤ 0 := by
        rw [Complex.mul_re, Complex.neg_re, Complex.neg_im, Complex.ofReal_re, Complex.ofReal_im]
        have := denom_re_pos h p.1 p.2
        have := hε_pos n
        nlinarith
      calc Real.exp (-(ε n : ℂ) * denom a lam p.1 p.2).re * ‖g p‖
          ≤ 1 * ‖g p‖ := mul_le_mul_of_nonneg_right (Real.exp_le_one_iff.mpr hre) (norm_nonneg _)
        _ = ‖g p‖ := one_mul _
    · refine Eventually.of_forall fun p => ?_
      have h1 : Tendsto (fun n : ℕ => Complex.exp (-(ε n : ℂ) * denom a lam p.1 p.2)) atTop
          (nhds (Complex.exp (-(0 : ℂ) * denom a lam p.1 p.2))) := by
        refine Complex.continuous_exp.continuousAt.tendsto.comp ?_
        exact ((Complex.continuous_ofReal.continuousAt.tendsto.comp hε_tend).neg).mul_const _
      simpa using h1.mul_const (g p)
  -- RHS converges to `(besselConv a lam u₁ u₂ : ℂ)`
  have hRHS : Tendsto (fun n : ℕ =>
      (((Real.pi * Real.Gamma (3 * a) / Real.sqrt 3) *
        ∫ v₁ : ℝ, ∫ v₂ : ℝ,
          (Real.exp (a * (v₁ + v₂)) / (1 + Real.exp v₁ + Real.exp v₂) ^ (3 * a)) *
            Real.exp (((u₁ - v₁) + (u₂ - v₂)) / 3) *
            ∫ t in Ioi (ε n), t⁻¹ *
              Real.exp (-(cParam a lam + 2 / 3) * t - (qNorm (u₁ - v₁) (u₂ - v₂)) ^ 2 / (6 * t)) : ℝ) : ℂ))
      atTop (nhds (besselConv a lam u₁ u₂ : ℂ)) := by
    refine Complex.continuous_ofReal.continuousAt.tendsto.comp ?_
    let μ2 : Measure (ℝ × ℝ) := volume.prod volume
    let dirW : ℝ × ℝ → ℝ := fun v =>
      Real.exp (a * (v.1 + v.2)) / (1 + Real.exp v.1 + Real.exp v.2) ^ (3 * a)
    have hdir_le1 : ∀ v : ℝ × ℝ, dirW v ≤ 1 := by
      intro v
      dsimp only [dirW]
      rw [div_le_one (Real.rpow_pos_of_pos (by positivity) _)]
      have h1 : 1 ≤ (1 + Real.exp v.1 + Real.exp v.2) ^ a :=
        Real.one_le_rpow (by linarith [Real.exp_pos v.1, Real.exp_pos v.2]) ha.le
      have h2 : Real.exp (a * v.1) ≤ (1 + Real.exp v.1 + Real.exp v.2) ^ a := by
        rw [show Real.exp (a * v.1) = (Real.exp v.1) ^ a by
          rw [Real.rpow_def_of_pos (Real.exp_pos v.1), Real.log_exp, mul_comm]]
        exact Real.rpow_le_rpow (Real.exp_pos v.1).le (by linarith [Real.exp_pos v.2]) ha.le
      have h3 : Real.exp (a * v.2) ≤ (1 + Real.exp v.1 + Real.exp v.2) ^ a := by
        rw [show Real.exp (a * v.2) = (Real.exp v.2) ^ a by
          rw [Real.rpow_def_of_pos (Real.exp_pos v.2), Real.log_exp, mul_comm]]
        exact Real.rpow_le_rpow (Real.exp_pos v.2).le (by linarith [Real.exp_pos v.1]) ha.le
      have hpow : (1 + Real.exp v.1 + Real.exp v.2) ^ (3 * a) =
          (1 + Real.exp v.1 + Real.exp v.2) ^ a *
          (1 + Real.exp v.1 + Real.exp v.2) ^ a *
          (1 + Real.exp v.1 + Real.exp v.2) ^ a := by
        rw [show 3 * a = a + a + a by ring, Real.rpow_add (by positivity),
          Real.rpow_add (by positivity)]
      rw [hpow, show a * (v.1 + v.2) = a * v.1 + a * v.2 by ring, Real.exp_add]
      have hprod12 := mul_le_mul h2 h3 (Real.exp_pos _).le (by positivity)
      calc Real.exp (a * v.1) * Real.exp (a * v.2)
          = 1 * (Real.exp (a * v.1) * Real.exp (a * v.2)) := (one_mul _).symm
        _ ≤ (1 + Real.exp v.1 + Real.exp v.2) ^ a *
            ((1 + Real.exp v.1 + Real.exp v.2) ^ a * (1 + Real.exp v.1 + Real.exp v.2) ^ a) :=
            mul_le_mul h1 hprod12 (by positivity) (by positivity)
        _ = _ := by ring
    have hK_shift : Integrable (fun v : ℝ × ℝ =>
        2 * (Real.exp (((u₁ - v.1) + (u₂ - v.2)) / 3) *
          besselK0 (kappa a lam * qNorm (u₁ - v.1) (u₂ - v.2)))) μ2 := by
      have hK := (integrable_bessel_kernel h).const_mul 2
      have mp : MeasurePreserving (fun v : ℝ × ℝ => (u₁ - v.1, u₂ - v.2)) μ2 μ2 :=
        (Measure.measurePreserving_sub_left volume u₁).prod
          (Measure.measurePreserving_sub_left volume u₂)
      have hemb : MeasurableEmbedding (fun v : ℝ × ℝ => (u₁ - v.1, u₂ - v.2)) :=
        ((Homeomorph.subLeft u₁).prodCongr (Homeomorph.subLeft u₂)).measurableEmbedding
      exact (mp.integrable_comp_emb hemb).mpr hK
    have hlim_int : Integrable (fun v : ℝ × ℝ =>
        dirW v * Real.exp (((u₁ - v.1) + (u₂ - v.2)) / 3) *
          (2 * besselK0 (kappa a lam * qNorm (u₁ - v.1) (u₂ - v.2)))) μ2 := by
      have hK0_meas : Measurable besselK0 := by
        unfold besselK0
        have hsm : StronglyMeasurable (fun p : ℝ × ℝ => Real.exp (-p.1 * Real.cosh p.2)) :=
          Continuous.stronglyMeasurable (by fun_prop)
        exact (hsm.integral_prod_right' (ν := volume.restrict (Ioi (0 : ℝ)))).measurable
      have hmeas : AEStronglyMeasurable (fun v : ℝ × ℝ =>
          dirW v * Real.exp (((u₁ - v.1) + (u₂ - v.2)) / 3) *
            (2 * besselK0 (kappa a lam * qNorm (u₁ - v.1) (u₂ - v.2)))) μ2 := by
        refine Measurable.aestronglyMeasurable ?_
        have h1 : Measurable dirW := by
          dsimp only [dirW]
          exact (by fun_prop : Measurable fun v : ℝ × ℝ => Real.exp (a * (v.1 + v.2))).div
            ((by fun_prop : Measurable fun v : ℝ × ℝ => 1 + Real.exp v.1 + Real.exp v.2).pow_const _)
        exact (h1.mul (by fun_prop)).mul
          (measurable_const.mul (hK0_meas.comp (measurable_const.mul (by unfold qNorm; fun_prop))))
      refine hK_shift.mono' hmeas ?_
      refine Eventually.of_forall fun v => ?_
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (mul_nonneg (by dsimp only [dirW]; positivity)
        (Real.exp_pos _).le) (mul_nonneg (by norm_num) (besselK0_nonneg _)))]
      have h1 := hdir_le1 v
      calc dirW v * Real.exp (((u₁ - v.1) + (u₂ - v.2)) / 3) *
            (2 * besselK0 (kappa a lam * qNorm (u₁ - v.1) (u₂ - v.2)))
          ≤ 1 * Real.exp (((u₁ - v.1) + (u₂ - v.2)) / 3) *
            (2 * besselK0 (kappa a lam * qNorm (u₁ - v.1) (u₂ - v.2))) := by
            gcongr
            exact mul_nonneg (by norm_num) (besselK0_nonneg _)
        _ = 2 * (Real.exp (((u₁ - v.1) + (u₂ - v.2)) / 3) *
            besselK0 (kappa a lam * qNorm (u₁ - v.1) (u₂ - v.2))) := by ring
    have hae : ∀ᵐ v : ℝ × ℝ ∂μ2, (u₁ - v.1, u₂ - v.2) ≠ (0, 0) := by
      rw [ae_iff]
      have hset : {v : ℝ × ℝ | ¬ (u₁ - v.1, u₂ - v.2) ≠ (0, 0)} = {(u₁, u₂)} := by
        ext ⟨v₁, v₂⟩
        simp only [mem_ofPred_eq, not_not, Prod.mk.injEq, mem_singleton_iff]
        constructor <;> rintro ⟨h1, h2⟩ <;> exact ⟨by linarith, by linarith⟩
      rw [hset]
      exact measure_singleton (u₁, u₂)
    -- Rewrite `besselConv` as `(π Γ(3a) / √3) * ∫ v : ℝ × ℝ, dirW v * exp(...) * (2 * besselK0 ...)`
    have hbessel_eq : besselConv a lam u₁ u₂ =
        (Real.pi * Real.Gamma (3 * a) / Real.sqrt 3) *
          ∫ v : ℝ × ℝ, dirW v * Real.exp (((u₁ - v.1) + (u₂ - v.2)) / 3) *
            (2 * besselK0 (kappa a lam * qNorm (u₁ - v.1) (u₂ - v.2))) ∂μ2 := by
      rw [integral_prod _ hlim_int]
      unfold besselConv qNorm
      dsimp only [dirW]
      have hfactor : (∫ v₁ : ℝ, ∫ v₂ : ℝ,
          Real.exp (a * (v₁ + v₂)) / (1 + Real.exp v₁ + Real.exp v₂) ^ (3 * a) *
            Real.exp ((u₁ - v₁ + (u₂ - v₂)) / 3) *
            (2 * besselK0 (kappa a lam * Real.sqrt ((u₁ - v₁) ^ 2 - (u₁ - v₁) * (u₂ - v₂) + (u₂ - v₂) ^ 2)))) =
          2 * ∫ v₁ : ℝ, ∫ v₂ : ℝ,
            Real.exp (a * (v₁ + v₂)) / (1 + Real.exp v₁ + Real.exp v₂) ^ (3 * a) *
              Real.exp ((u₁ - v₁ + (u₂ - v₂)) / 3) *
              besselK0 (kappa a lam * Real.sqrt ((u₁ - v₁) ^ 2 - (u₁ - v₁) * (u₂ - v₂) + (u₂ - v₂) ^ 2)) := by
        rw [← integral_const_mul]
        refine integral_congr_ae (Eventually.of_forall fun v₁ => ?_)
        dsimp only
        rw [← integral_const_mul]
        refine integral_congr_ae (Eventually.of_forall fun v₂ => ?_)
        dsimp only; ring
      rw [hfactor]; ring
    rw [hbessel_eq]
    refine Tendsto.const_mul _ ?_
    have hstep_n : ∀ n : ℕ,
        (∫ v₁ : ℝ, ∫ v₂ : ℝ,
          dirW (v₁, v₂) * Real.exp (((u₁ - v₁) + (u₂ - v₂)) / 3) *
            (∫ t in Ioi (ε n), t⁻¹ *
              Real.exp (-(cParam a lam + 2 / 3) * t - (qNorm (u₁ - v₁) (u₂ - v₂)) ^ 2 / (6 * t)))) =
        ∫ v : ℝ × ℝ,
          (dirW v * Real.exp (((u₁ - v.1) + (u₂ - v.2)) / 3) *
            (∫ t in Ioi (ε n), t⁻¹ *
              Real.exp (-(cParam a lam + 2 / 3) * t - (qNorm (u₁ - v.1) (u₂ - v.2)) ^ 2 / (6 * t)))) ∂μ2 := by
      intro n
      have hnt : Integrable (fun v : ℝ × ℝ =>
          dirW v * Real.exp (((u₁ - v.1) + (u₂ - v.2)) / 3) *
            (∫ t in Ioi (ε n), t⁻¹ *
              Real.exp (-(cParam a lam + 2 / 3) * t - (qNorm (u₁ - v.1) (u₂ - v.2)) ^ 2 / (6 * t)))) μ2 := by
        have hmeas : AEStronglyMeasurable (fun v : ℝ × ℝ =>
            dirW v * Real.exp (((u₁ - v.1) + (u₂ - v.2)) / 3) *
              (∫ t in Ioi (ε n), t⁻¹ *
                Real.exp (-(cParam a lam + 2 / 3) * t - (qNorm (u₁ - v.1) (u₂ - v.2)) ^ 2 / (6 * t)))) μ2 := by
          refine Measurable.aestronglyMeasurable ?_
          have h1 : Measurable dirW := by
            dsimp only [dirW]
            exact (by fun_prop : Measurable fun v : ℝ × ℝ => Real.exp (a * (v.1 + v.2))).div
              ((by fun_prop : Measurable fun v : ℝ × ℝ => 1 + Real.exp v.1 + Real.exp v.2).pow_const _)
          have h2 : Measurable (fun v : ℝ × ℝ =>
              ∫ t in Ioi (ε n), t⁻¹ *
                Real.exp (-(cParam a lam + 2 / 3) * t - (qNorm (u₁ - v.1) (u₂ - v.2)) ^ 2 / (6 * t))) := by
            have hsm : StronglyMeasurable (fun p : (ℝ × ℝ) × ℝ =>
                p.2⁻¹ * Real.exp (-(cParam a lam + 2 / 3) * p.2 - (qNorm (u₁ - p.1.1) (u₂ - p.1.2)) ^ 2 / (6 * p.2))) :=
              Measurable.stronglyMeasurable (by unfold qNorm; fun_prop)
            exact (hsm.integral_prod_right' (ν := volume.restrict (Ioi (ε n)))).measurable
          exact (h1.mul (by fun_prop)).mul h2
        refine hK_shift.mono' hmeas ?_
        filter_upwards [hae] with v hv
        have hq_pos : 0 < qNorm (u₁ - v.1) (u₂ - v.2) := qNorm_pos_of_ne hv
        have hβ_pos : 0 < (qNorm (u₁ - v.1) (u₂ - v.2)) ^ 2 / 6 := by positivity
        have hα_pos : 0 < cParam a lam + 2 / 3 := by linarith [cParam_pos h]
        have hint_t := integrableOn_inv_mul_exp_neg hα_pos hβ_pos
        have hle_t : (∫ t in Ioi (ε n), t⁻¹ *
              Real.exp (-(cParam a lam + 2 / 3) * t - (qNorm (u₁ - v.1) (u₂ - v.2)) ^ 2 / (6 * t))) ≤
            2 * besselK0 (kappa a lam * qNorm (u₁ - v.1) (u₂ - v.2)) := by
          have hrew_t : ∀ t : ℝ, (qNorm (u₁ - v.1) (u₂ - v.2)) ^ 2 / (6 * t) =
              ((qNorm (u₁ - v.1) (u₂ - v.2)) ^ 2 / 6) / t := fun t => by ring
          simp_rw [hrew_t]
          have hmono' : (∫ t in Ioi (ε n), t⁻¹ *
                Real.exp (-(cParam a lam + 2 / 3) * t - ((qNorm (u₁ - v.1) (u₂ - v.2)) ^ 2 / 6) / t)) ≤
              ∫ t in Ioi (0 : ℝ), t⁻¹ *
                Real.exp (-(cParam a lam + 2 / 3) * t - ((qNorm (u₁ - v.1) (u₂ - v.2)) ^ 2 / 6) / t) := by
            refine setIntegral_mono_set hint_t ?_ (Eventually.of_forall fun t ht => lt_trans (hε_pos n) ht)
            filter_upwards [self_mem_ae_restrict measurableSet_Ioi] with t ht
            exact mul_nonneg (inv_nonneg.mpr ht.le) (Real.exp_pos _).le
          rw [integral_inv_mul_exp_neg_eq_two_besselK0 hα_pos hβ_pos] at hmono'
          have harg : 2 * Real.sqrt ((cParam a lam + 2 / 3) * ((qNorm (u₁ - v.1) (u₂ - v.2)) ^ 2 / 6)) =
              kappa a lam * qNorm (u₁ - v.1) (u₂ - v.2) := by
            have hsq : (2 * Real.sqrt ((cParam a lam + 2 / 3) * ((qNorm (u₁ - v.1) (u₂ - v.2)) ^ 2 / 6))) ^ 2 =
                (kappa a lam * qNorm (u₁ - v.1) (u₂ - v.2)) ^ 2 := by
              rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity), kappa_sq h]; ring
            have hnn1 : 0 ≤ 2 * Real.sqrt ((cParam a lam + 2 / 3) * ((qNorm (u₁ - v.1) (u₂ - v.2)) ^ 2 / 6)) := by positivity
            have hnn2 : 0 ≤ kappa a lam * qNorm (u₁ - v.1) (u₂ - v.2) := mul_nonneg (kappa_pos h).le hq_pos.le
            nlinarith [sq_nonneg (2 * Real.sqrt ((cParam a lam + 2 / 3) * ((qNorm (u₁ - v.1) (u₂ - v.2)) ^ 2 / 6)) -
              kappa a lam * qNorm (u₁ - v.1) (u₂ - v.2))]
          rwa [harg] at hmono'
        have hnn_int : 0 ≤ ∫ t in Ioi (ε n), t⁻¹ *
            Real.exp (-(cParam a lam + 2 / 3) * t - (qNorm (u₁ - v.1) (u₂ - v.2)) ^ 2 / (6 * t)) :=
          setIntegral_nonneg measurableSet_Ioi fun t ht =>
            mul_nonneg (inv_nonneg.mpr (lt_trans (hε_pos n) ht).le) (Real.exp_pos _).le
        rw [Real.norm_eq_abs, abs_of_nonneg (by dsimp only [dirW]; positivity)]
        have h1 := hdir_le1 v
        calc dirW v * Real.exp (((u₁ - v.1) + (u₂ - v.2)) / 3) *
              ∫ t in Ioi (ε n), t⁻¹ *
                Real.exp (-(cParam a lam + 2 / 3) * t - (qNorm (u₁ - v.1) (u₂ - v.2)) ^ 2 / (6 * t))
            ≤ 1 * Real.exp (((u₁ - v.1) + (u₂ - v.2)) / 3) *
              (2 * besselK0 (kappa a lam * qNorm (u₁ - v.1) (u₂ - v.2))) := by gcongr
          _ = 2 * (Real.exp (((u₁ - v.1) + (u₂ - v.2)) / 3) *
              besselK0 (kappa a lam * qNorm (u₁ - v.1) (u₂ - v.2))) := by ring
      exact (integral_prod _ hnt).symm
    have hstep_n' : ∀ n : ℕ,
        (∫ v₁ : ℝ, ∫ v₂ : ℝ,
          (Real.exp (a * (v₁ + v₂)) / (1 + Real.exp v₁ + Real.exp v₂) ^ (3 * a)) *
            Real.exp (((u₁ - v₁) + (u₂ - v₂)) / 3) *
            ∫ t in Ioi (ε n), t⁻¹ *
              Real.exp (-(cParam a lam + 2 / 3) * t - (qNorm (u₁ - v₁) (u₂ - v₂)) ^ 2 / (6 * t))) =
        ∫ v : ℝ × ℝ,
          (dirW v * Real.exp (((u₁ - v.1) + (u₂ - v.2)) / 3) *
            (∫ t in Ioi (ε n), t⁻¹ *
              Real.exp (-(cParam a lam + 2 / 3) * t - (qNorm (u₁ - v.1) (u₂ - v.2)) ^ 2 / (6 * t)))) ∂μ2 :=
      fun n => hstep_n n
    simp_rw [hstep_n']
    change Tendsto (fun n : ℕ =>
      ∫ v : ℝ × ℝ,
        dirW v * Real.exp (((u₁ - v.1) + (u₂ - v.2)) / 3) *
          (∫ t in Ioi (ε n), t⁻¹ *
            Real.exp (-(cParam a lam + 2 / 3) * t - (qNorm (u₁ - v.1) (u₂ - v.2)) ^ 2 / (6 * t))) ∂μ2)
      atTop (nhds _)
    refine tendsto_integral_of_dominated_convergence
      (fun v : ℝ × ℝ => 2 * (Real.exp (((u₁ - v.1) + (u₂ - v.2)) / 3) *
        besselK0 (kappa a lam * qNorm (u₁ - v.1) (u₂ - v.2)))) ?_ hK_shift ?_ ?_
    · intro n
      refine Measurable.aestronglyMeasurable ?_
      have h1 : Measurable dirW := by
        dsimp only [dirW]
        exact (by fun_prop : Measurable fun v : ℝ × ℝ => Real.exp (a * (v.1 + v.2))).div
          ((by fun_prop : Measurable fun v : ℝ × ℝ => 1 + Real.exp v.1 + Real.exp v.2).pow_const _)
      have h2 : Measurable (fun v : ℝ × ℝ =>
          ∫ t in Ioi (ε n), t⁻¹ *
            Real.exp (-(cParam a lam + 2 / 3) * t - (qNorm (u₁ - v.1) (u₂ - v.2)) ^ 2 / (6 * t))) := by
        have hsm : StronglyMeasurable (fun p : (ℝ × ℝ) × ℝ =>
            p.2⁻¹ * Real.exp (-(cParam a lam + 2 / 3) * p.2 - (qNorm (u₁ - p.1.1) (u₂ - p.1.2)) ^ 2 / (6 * p.2))) :=
          Measurable.stronglyMeasurable (by unfold qNorm; fun_prop)
        exact (hsm.integral_prod_right' (ν := volume.restrict (Ioi (ε n)))).measurable
      exact (h1.mul (by fun_prop)).mul h2
    · intro n
      filter_upwards [hae] with v hv
      have hq_pos : 0 < qNorm (u₁ - v.1) (u₂ - v.2) := qNorm_pos_of_ne hv
      have hβ_pos : 0 < (qNorm (u₁ - v.1) (u₂ - v.2)) ^ 2 / 6 := by positivity
      have hα_pos : 0 < cParam a lam + 2 / 3 := by linarith [cParam_pos h]
      have hint_t := integrableOn_inv_mul_exp_neg hα_pos hβ_pos
      have hle_t : (∫ t in Ioi (ε n), t⁻¹ *
            Real.exp (-(cParam a lam + 2 / 3) * t - (qNorm (u₁ - v.1) (u₂ - v.2)) ^ 2 / (6 * t))) ≤
          2 * besselK0 (kappa a lam * qNorm (u₁ - v.1) (u₂ - v.2)) := by
        have hrew_t : ∀ t : ℝ, (qNorm (u₁ - v.1) (u₂ - v.2)) ^ 2 / (6 * t) =
            ((qNorm (u₁ - v.1) (u₂ - v.2)) ^ 2 / 6) / t := fun t => by ring
        simp_rw [hrew_t]
        have hmono' : (∫ t in Ioi (ε n), t⁻¹ *
              Real.exp (-(cParam a lam + 2 / 3) * t - ((qNorm (u₁ - v.1) (u₂ - v.2)) ^ 2 / 6) / t)) ≤
            ∫ t in Ioi (0 : ℝ), t⁻¹ *
              Real.exp (-(cParam a lam + 2 / 3) * t - ((qNorm (u₁ - v.1) (u₂ - v.2)) ^ 2 / 6) / t) := by
          refine setIntegral_mono_set hint_t ?_ (Eventually.of_forall fun t ht => lt_trans (hε_pos n) ht)
          filter_upwards [self_mem_ae_restrict measurableSet_Ioi] with t ht
          exact mul_nonneg (inv_nonneg.mpr ht.le) (Real.exp_pos _).le
        rw [integral_inv_mul_exp_neg_eq_two_besselK0 hα_pos hβ_pos] at hmono'
        have harg : 2 * Real.sqrt ((cParam a lam + 2 / 3) * ((qNorm (u₁ - v.1) (u₂ - v.2)) ^ 2 / 6)) =
            kappa a lam * qNorm (u₁ - v.1) (u₂ - v.2) := by
          have hsq : (2 * Real.sqrt ((cParam a lam + 2 / 3) * ((qNorm (u₁ - v.1) (u₂ - v.2)) ^ 2 / 6))) ^ 2 =
              (kappa a lam * qNorm (u₁ - v.1) (u₂ - v.2)) ^ 2 := by
            rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity), kappa_sq h]; ring
          have hnn1 : 0 ≤ 2 * Real.sqrt ((cParam a lam + 2 / 3) * ((qNorm (u₁ - v.1) (u₂ - v.2)) ^ 2 / 6)) := by positivity
          have hnn2 : 0 ≤ kappa a lam * qNorm (u₁ - v.1) (u₂ - v.2) := mul_nonneg (kappa_pos h).le hq_pos.le
          nlinarith [sq_nonneg (2 * Real.sqrt ((cParam a lam + 2 / 3) * ((qNorm (u₁ - v.1) (u₂ - v.2)) ^ 2 / 6)) -
            kappa a lam * qNorm (u₁ - v.1) (u₂ - v.2))]
        rwa [harg] at hmono'
      have hnn_int : 0 ≤ ∫ t in Ioi (ε n), t⁻¹ *
          Real.exp (-(cParam a lam + 2 / 3) * t - (qNorm (u₁ - v.1) (u₂ - v.2)) ^ 2 / (6 * t)) :=
        setIntegral_nonneg measurableSet_Ioi fun t ht =>
          mul_nonneg (inv_nonneg.mpr (lt_trans (hε_pos n) ht).le) (Real.exp_pos _).le
      rw [Real.norm_eq_abs, abs_of_nonneg (by dsimp only [dirW]; positivity)]
      have h1 := hdir_le1 v
      calc dirW v * Real.exp (((u₁ - v.1) + (u₂ - v.2)) / 3) *
            ∫ t in Ioi (ε n), t⁻¹ *
              Real.exp (-(cParam a lam + 2 / 3) * t - (qNorm (u₁ - v.1) (u₂ - v.2)) ^ 2 / (6 * t))
          ≤ 1 * Real.exp (((u₁ - v.1) + (u₂ - v.2)) / 3) *
            (2 * besselK0 (kappa a lam * qNorm (u₁ - v.1) (u₂ - v.2))) := by gcongr
        _ = 2 * (Real.exp (((u₁ - v.1) + (u₂ - v.2)) / 3) *
            besselK0 (kappa a lam * qNorm (u₁ - v.1) (u₂ - v.2))) := by ring
    · filter_upwards [hae] with v hv
      refine Tendsto.const_mul _ ?_
      have hq_pos : 0 < qNorm (u₁ - v.1) (u₂ - v.2) := qNorm_pos_of_ne hv
      have hβ_pos : 0 < (qNorm (u₁ - v.1) (u₂ - v.2)) ^ 2 / 6 := by positivity
      have hα_pos : 0 < cParam a lam + 2 / 3 := by linarith [cParam_pos h]
      have hint_t := integrableOn_inv_mul_exp_neg hα_pos hβ_pos
      have harg : 2 * Real.sqrt ((cParam a lam + 2 / 3) * ((qNorm (u₁ - v.1) (u₂ - v.2)) ^ 2 / 6)) =
          kappa a lam * qNorm (u₁ - v.1) (u₂ - v.2) := by
        have hsq : (2 * Real.sqrt ((cParam a lam + 2 / 3) * ((qNorm (u₁ - v.1) (u₂ - v.2)) ^ 2 / 6))) ^ 2 =
            (kappa a lam * qNorm (u₁ - v.1) (u₂ - v.2)) ^ 2 := by
          rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity), kappa_sq h]; ring
        have hnn1 : 0 ≤ 2 * Real.sqrt ((cParam a lam + 2 / 3) * ((qNorm (u₁ - v.1) (u₂ - v.2)) ^ 2 / 6)) := by positivity
        have hnn2 : 0 ≤ kappa a lam * qNorm (u₁ - v.1) (u₂ - v.2) := mul_nonneg (kappa_pos h).le hq_pos.le
        nlinarith [sq_nonneg (2 * Real.sqrt ((cParam a lam + 2 / 3) * ((qNorm (u₁ - v.1) (u₂ - v.2)) ^ 2 / 6)) -
          kappa a lam * qNorm (u₁ - v.1) (u₂ - v.2))]
      rw [← harg, ← integral_inv_mul_exp_neg_eq_two_besselK0 hα_pos hβ_pos]
      have hrew_t : ∀ t : ℝ, (qNorm (u₁ - v.1) (u₂ - v.2)) ^ 2 / (6 * t) =
          ((qNorm (u₁ - v.1) (u₂ - v.2)) ^ 2 / 6) / t := fun t => by ring
      simp_rw [hrew_t]
      let g_t : ℝ → ℝ := fun t =>
        t⁻¹ * Real.exp (-(cParam a lam + 2 / 3) * t - ((qNorm (u₁ - v.1) (u₂ - v.2)) ^ 2 / 6) / t)
      have hrew_ind : ∀ n : ℕ, ∫ t in Ioi (ε n), g_t t =
          ∫ t in Ioi (0 : ℝ), (Ioi (ε n)).indicator g_t t := by
        intro n
        rw [setIntegral_indicator measurableSet_Ioi]
        have hinter : Ioi (0 : ℝ) ∩ Ioi (ε n) = Ioi (ε n) :=
          inter_eq_right.mpr fun t ht => lt_trans (hε_pos n) ht
        rw [hinter]
      change Tendsto (fun n : ℕ => ∫ t in Ioi (ε n), g_t t) atTop (nhds (∫ t in Ioi (0 : ℝ), g_t t))
      simp_rw [hrew_ind]
      refine tendsto_integral_of_dominated_convergence (fun t => ‖g_t t‖) ?_ hint_t.norm ?_ ?_
      · intro n
        exact hint_t.aestronglyMeasurable.indicator measurableSet_Ioi
      · intro n
        refine Eventually.of_forall fun t => ?_
        exact norm_indicator_le_norm_self g_t t
      · filter_upwards [self_mem_ae_restrict measurableSet_Ioi] with t ht
        have hev : (fun n : ℕ => (Ioi (ε n)).indicator g_t t) =ᶠ[atTop] fun _ => g_t t := by
          have hlt : ∀ᶠ n : ℕ in atTop, ε n < t := hε_tend.eventually (gt_mem_nhds ht)
          filter_upwards [hlt] with n hn
          exact indicator_of_mem hn g_t
        exact tendsto_const_nhds.congr' hev.symm
  have heq_seq : ∀ n : ℕ,
      (∫ z₁ : ℝ, ∫ z₂ : ℝ,
        Complex.exp (-(ε n : ℂ) * denom a lam z₁ z₂) *
        ((Complex.exp (Complex.I * ((u₁ : ℂ) * (z₁ : ℂ) + (u₂ : ℂ) * (z₂ : ℂ))) *
          Complex.Gamma ((a : ℂ) + Complex.I * (z₁ : ℂ) + Complex.I * (z₂ : ℂ)) *
          Complex.Gamma ((a : ℂ) - Complex.I * (z₁ : ℂ)) *
          Complex.Gamma ((a : ℂ) - Complex.I * (z₂ : ℂ))) /
        denom a lam z₁ z₂)) =
      (((Real.pi * Real.Gamma (3 * a) / Real.sqrt 3) *
        ∫ v₁ : ℝ, ∫ v₂ : ℝ,
          (Real.exp (a * (v₁ + v₂)) / (1 + Real.exp v₁ + Real.exp v₂) ^ (3 * a)) *
            Real.exp (((u₁ - v₁) + (u₂ - v₂)) / 3) *
            ∫ t in Ioi (ε n), t⁻¹ *
              Real.exp (-(cParam a lam + 2 / 3) * t - (qNorm (u₁ - v₁) (u₂ - v₂)) ^ 2 / (6 * t)) : ℝ) : ℂ) :=
    fun n => fourierIntegral_eps_eq ha h u₁ u₂ (hε_pos n)
  exact tendsto_nhds_unique hLHS (hRHS.congr fun n => (heq_seq n).symm)

/-! ## Section 6: Product-integral form, universal upper/lower bounds, and strict positivity -/

lemma measurable_besselK0 : Measurable besselK0 := by
  unfold besselK0
  have hsm : StronglyMeasurable (fun p : ℝ × ℝ => Real.exp (-p.1 * Real.cosh p.2)) :=
    Continuous.stronglyMeasurable (by fun_prop)
  exact (hsm.integral_prod_right' (ν := volume.restrict (Ioi (0 : ℝ)))).measurable

lemma dirichlet_weight_le_exp {a y₁ y₂ : ℝ} (hy₁ : -a < y₁) (hy₂ : -a < y₂) (hy12 : y₁ + y₂ < a)
    (v₁ v₂ : ℝ) :
    Real.exp (y₁ * v₁ + y₂ * v₂) *
      (Real.exp (a * (v₁ + v₂)) / (1 + Real.exp v₁ + Real.exp v₂) ^ (3 * a)) ≤ 1 := by
  have hα₀ : 0 < a - y₁ - y₂ := by linarith
  have hα₁ : 0 < a + y₁ := by linarith
  have hα₂ : 0 < a + y₂ := by linarith
  have hS : 0 < 1 + Real.exp v₁ + Real.exp v₂ := by positivity
  rw [← mul_div_assoc, div_le_one (Real.rpow_pos_of_pos hS _)]
  have h1 : 1 ≤ (1 + Real.exp v₁ + Real.exp v₂) ^ (a - y₁ - y₂) :=
    Real.one_le_rpow (by linarith [Real.exp_pos v₁, Real.exp_pos v₂]) hα₀.le
  have h2 : Real.exp ((a + y₁) * v₁) ≤ (1 + Real.exp v₁ + Real.exp v₂) ^ (a + y₁) := by
    rw [show Real.exp ((a + y₁) * v₁) = (Real.exp v₁) ^ (a + y₁) by
      rw [Real.rpow_def_of_pos (Real.exp_pos v₁), Real.log_exp, mul_comm]]
    exact Real.rpow_le_rpow (Real.exp_pos v₁).le (by linarith [Real.exp_pos v₂]) hα₁.le
  have h3 : Real.exp ((a + y₂) * v₂) ≤ (1 + Real.exp v₁ + Real.exp v₂) ^ (a + y₂) := by
    rw [show Real.exp ((a + y₂) * v₂) = (Real.exp v₂) ^ (a + y₂) by
      rw [Real.rpow_def_of_pos (Real.exp_pos v₂), Real.log_exp, mul_comm]]
    exact Real.rpow_le_rpow (Real.exp_pos v₂).le (by linarith [Real.exp_pos v₁]) hα₂.le
  have hsum : 3 * a = (a - y₁ - y₂) + (a + y₁) + (a + y₂) := by ring
  rw [hsum, Real.rpow_add hS, Real.rpow_add hS, ← Real.exp_add]
  have hexp : Real.exp (y₁ * v₁ + y₂ * v₂ + a * (v₁ + v₂)) =
      Real.exp ((a + y₁) * v₁) * Real.exp ((a + y₂) * v₂) := by
    rw [← Real.exp_add]; congr 1; ring
  rw [hexp]
  have h12 : Real.exp ((a + y₁) * v₁) * Real.exp ((a + y₂) * v₂) ≤
      (1 + Real.exp v₁ + Real.exp v₂) ^ (a + y₁) * (1 + Real.exp v₁ + Real.exp v₂) ^ (a + y₂) :=
    mul_le_mul h2 h3 (Real.exp_pos _).le (by positivity)
  calc Real.exp ((a + y₁) * v₁) * Real.exp ((a + y₂) * v₂)
      = 1 * (Real.exp ((a + y₁) * v₁) * Real.exp ((a + y₂) * v₂)) := (one_mul _).symm
    _ ≤ (1 + Real.exp v₁ + Real.exp v₂) ^ (a - y₁ - y₂) *
        ((1 + Real.exp v₁ + Real.exp v₂) ^ (a + y₁) * (1 + Real.exp v₁ + Real.exp v₂) ^ (a + y₂)) :=
        mul_le_mul h1 h12 (by positivity) (by positivity)
    _ = _ := by ring

lemma integrable_besselConv_integrand {a lam : ℝ} (ha : 0 < a)
    (h : (a - 1) ^ 2 + a ^ 2 + a ^ 2 < lam) (u₁ u₂ : ℝ) :
    Integrable
      (fun v : ℝ × ℝ =>
        (Real.exp (a * (v.1 + v.2)) / (1 + Real.exp v.1 + Real.exp v.2) ^ (3 * a)) *
          Real.exp (((u₁ - v.1) + (u₂ - v.2)) / 3) *
          besselK0 (kappa a lam * qNorm (u₁ - v.1) (u₂ - v.2)))
      (volume.prod volume) := by
  let μ2 : Measure (ℝ × ℝ) := volume.prod volume
  have hK_shift : Integrable (fun v : ℝ × ℝ =>
      Real.exp (((u₁ - v.1) + (u₂ - v.2)) / 3) *
        besselK0 (kappa a lam * qNorm (u₁ - v.1) (u₂ - v.2))) μ2 := by
    have mp : MeasurePreserving (fun v : ℝ × ℝ => (u₁ - v.1, u₂ - v.2)) μ2 μ2 :=
      (Measure.measurePreserving_sub_left volume u₁).prod
        (Measure.measurePreserving_sub_left volume u₂)
    have hemb : MeasurableEmbedding (fun v : ℝ × ℝ => (u₁ - v.1, u₂ - v.2)) :=
      ((Homeomorph.subLeft u₁).prodCongr (Homeomorph.subLeft u₂)).measurableEmbedding
    exact (mp.integrable_comp_emb hemb).mpr (integrable_bessel_kernel h)
  have hmeas : AEStronglyMeasurable (fun v : ℝ × ℝ =>
      (Real.exp (a * (v.1 + v.2)) / (1 + Real.exp v.1 + Real.exp v.2) ^ (3 * a)) *
        Real.exp (((u₁ - v.1) + (u₂ - v.2)) / 3) *
        besselK0 (kappa a lam * qNorm (u₁ - v.1) (u₂ - v.2))) μ2 := by
    refine Measurable.aestronglyMeasurable ?_
    have h1 : Measurable (fun v : ℝ × ℝ =>
        Real.exp (a * (v.1 + v.2)) / (1 + Real.exp v.1 + Real.exp v.2) ^ (3 * a)) :=
      (by fun_prop : Measurable fun v : ℝ × ℝ => Real.exp (a * (v.1 + v.2))).div
        ((by fun_prop : Measurable fun v : ℝ × ℝ => 1 + Real.exp v.1 + Real.exp v.2).pow_const _)
    exact (h1.mul (by fun_prop)).mul
      (measurable_besselK0.comp (measurable_const.mul (by unfold qNorm; fun_prop)))
  refine hK_shift.mono' hmeas ?_
  refine Eventually.of_forall fun v => ?_
  have hle1 : Real.exp (a * (v.1 + v.2)) / (1 + Real.exp v.1 + Real.exp v.2) ^ (3 * a) ≤ 1 := by
    simpa using dirichlet_weight_le_exp (a := a) (y₁ := 0) (y₂ := 0) (by linarith) (by linarith) (by linarith) v.1 v.2
  rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (mul_nonneg (by positivity) (Real.exp_pos _).le) (besselK0_nonneg _))]
  calc (Real.exp (a * (v.1 + v.2)) / (1 + Real.exp v.1 + Real.exp v.2) ^ (3 * a)) *
          Real.exp (((u₁ - v.1) + (u₂ - v.2)) / 3) *
          besselK0 (kappa a lam * qNorm (u₁ - v.1) (u₂ - v.2))
      ≤ 1 * Real.exp (((u₁ - v.1) + (u₂ - v.2)) / 3) *
          besselK0 (kappa a lam * qNorm (u₁ - v.1) (u₂ - v.2)) := by
        gcongr
        exact besselK0_nonneg _
    _ = Real.exp (((u₁ - v.1) + (u₂ - v.2)) / 3) *
          besselK0 (kappa a lam * qNorm (u₁ - v.1) (u₂ - v.2)) := by ring

lemma besselConv_eq_prod {a lam : ℝ} (ha : 0 < a)
    (h : (a - 1) ^ 2 + a ^ 2 + a ^ 2 < lam) (u₁ u₂ : ℝ) :
    besselConv a lam u₁ u₂ =
      (2 * Real.pi * Real.Gamma (3 * a) / Real.sqrt 3) *
        ∫ v : ℝ × ℝ,
          (Real.exp (a * (v.1 + v.2)) / (1 + Real.exp v.1 + Real.exp v.2) ^ (3 * a)) *
            Real.exp (((u₁ - v.1) + (u₂ - v.2)) / 3) *
            besselK0 (kappa a lam * qNorm (u₁ - v.1) (u₂ - v.2)) ∂(volume.prod volume) := by
  rw [integral_prod _ (integrable_besselConv_integrand ha h u₁ u₂)]
  rfl

/-- Universal exponential upper bound for every `(y₁, y₂)` in the convex domain `Ω_{a, λ}`. -/
lemma besselConv_le_exp {a lam y₁ y₂ : ℝ} (ha : 0 < a)
    (h : (a - 1) ^ 2 + a ^ 2 + a ^ 2 < lam)
    (hy₁ : -a < y₁) (hy₂ : -a < y₂) (hy12 : y₁ + y₂ < a)
    (hell : (a - 1 - y₁ - y₂) ^ 2 + (a + y₁) ^ 2 + (a + y₂) ^ 2 < lam) :
    ∃ C : ℝ, 0 < C ∧ ∀ u₁ u₂ : ℝ,
      besselConv a lam u₁ u₂ ≤ C * Real.exp (-(u₁ * y₁ + u₂ * y₂)) := by
  let p : ℝ := y₁ + 1 / 3
  let q : ℝ := y₂ + 1 / 3
  have hpq_nn : 0 ≤ (4 / 3 : ℝ) * (p ^ 2 + p * q + q ^ 2) := by
    nlinarith [sq_nonneg (p + q / 2), sq_nonneg q]
  let μ : ℝ := Real.sqrt ((4 / 3 : ℝ) * (p ^ 2 + p * q + q ^ 2))
  have hμ_sq : μ ^ 2 = (4 / 3 : ℝ) * (p ^ 2 + p * q + q ^ 2) := Real.sq_sqrt hpq_nn
  have hμ_lt_κ : μ < kappa a lam := by
    have hsq : μ ^ 2 < (kappa a lam) ^ 2 := by
      rw [hμ_sq, kappa_sq h]
      dsimp only [p, q, cParam]
      nlinarith
    nlinarith [Real.sqrt_nonneg ((4 / 3 : ℝ) * (p ^ 2 + p * q + q ^ 2)), kappa_pos h]
  let δ : ℝ := kappa a lam - μ
  have hδ : 0 < δ := sub_pos.mpr hμ_lt_κ
  have hcs : ∀ w₁ w₂ : ℝ, p * w₁ + q * w₂ ≤ μ * qNorm w₁ w₂ := by
    intro w₁ w₂
    by_cases hneg : p * w₁ + q * w₂ ≤ 0
    · exact hneg.trans (mul_nonneg (Real.sqrt_nonneg _) (qNorm_nonneg _ _))
    · push Not at hneg
      rw [← sq_le_sq₀ hneg.le (mul_nonneg (Real.sqrt_nonneg _) (qNorm_nonneg _ _)),
        mul_pow, hμ_sq, qNorm_sq]
      nlinarith [sq_nonneg ((p + 2 * q) * w₁ - (2 * p + q) * w₂)]
  let μ2 : Measure (ℝ × ℝ) := volume.prod volume
  have hdom_int : Integrable (fun w : ℝ × ℝ =>
      (qNorm w.1 w.2) ^ (-(1 / 2 : ℝ)) * Real.exp (-δ * qNorm w.1 w.2)) μ2 :=
    integrable_qNorm_inv_sqrt_mul_exp hδ
  let I0 : ℝ := ∫ w : ℝ × ℝ, (qNorm w.1 w.2) ^ (-(1 / 2 : ℝ)) * Real.exp (-δ * qNorm w.1 w.2) ∂μ2
  have hI0_nn : 0 ≤ I0 := integral_nonneg fun w => mul_nonneg (Real.rpow_nonneg (qNorm_nonneg _ _) _) (Real.exp_pos _).le
  let C : ℝ := (2 * Real.pi * Real.Gamma (3 * a) / Real.sqrt 3) *
      Real.sqrt (Real.pi / (2 * kappa a lam)) * (I0 + 1)
  have hC_pos : 0 < C := by
    have hG3 : 0 < Real.Gamma (3 * a) := Real.Gamma_pos_of_pos (by positivity)
    have hκ : 0 < kappa a lam := kappa_pos h
    dsimp only [C]
    positivity
  refine ⟨C, hC_pos, fun u₁ u₂ => ?_⟩
  rw [besselConv_eq_prod ha h u₁ u₂]
  have hpref_nn : 0 ≤ 2 * Real.pi * Real.Gamma (3 * a) / Real.sqrt 3 := by
    have hG3 : 0 < Real.Gamma (3 * a) := Real.Gamma_pos_of_pos (by positivity)
    positivity
  have hshift_int : Integrable (fun v : ℝ × ℝ =>
      Real.sqrt (Real.pi / (2 * kappa a lam)) *
        ((qNorm (u₁ - v.1) (u₂ - v.2)) ^ (-(1 / 2 : ℝ)) *
          Real.exp (-δ * qNorm (u₁ - v.1) (u₂ - v.2)))) μ2 := by
    have mp : MeasurePreserving (fun v : ℝ × ℝ => (u₁ - v.1, u₂ - v.2)) μ2 μ2 :=
      (Measure.measurePreserving_sub_left volume u₁).prod
        (Measure.measurePreserving_sub_left volume u₂)
    have hemb : MeasurableEmbedding (fun v : ℝ × ℝ => (u₁ - v.1, u₂ - v.2)) :=
      ((Homeomorph.subLeft u₁).prodCongr (Homeomorph.subLeft u₂)).measurableEmbedding
    exact ((mp.integrable_comp_emb hemb).mpr hdom_int).const_mul _
  have hshift_val : (∫ v : ℝ × ℝ,
      Real.sqrt (Real.pi / (2 * kappa a lam)) *
        ((qNorm (u₁ - v.1) (u₂ - v.2)) ^ (-(1 / 2 : ℝ)) *
          Real.exp (-δ * qNorm (u₁ - v.1) (u₂ - v.2))) ∂μ2) =
      Real.sqrt (Real.pi / (2 * kappa a lam)) * I0 := by
    rw [integral_const_mul]
    congr 1
    have mp : MeasurePreserving (fun v : ℝ × ℝ => (u₁ - v.1, u₂ - v.2)) μ2 μ2 :=
      (Measure.measurePreserving_sub_left volume u₁).prod
        (Measure.measurePreserving_sub_left volume u₂)
    have hemb : MeasurableEmbedding (fun v : ℝ × ℝ => (u₁ - v.1, u₂ - v.2)) :=
      ((Homeomorph.subLeft u₁).prodCongr (Homeomorph.subLeft u₂)).measurableEmbedding
    exact mp.integral_comp hemb
      (fun w : ℝ × ℝ => (qNorm w.1 w.2) ^ (-(1 / 2 : ℝ)) * Real.exp (-δ * qNorm w.1 w.2))
  have hae : ∀ᵐ v : ℝ × ℝ ∂μ2, (u₁ - v.1, u₂ - v.2) ≠ (0, 0) := by
    rw [ae_iff]
    have hset : {v : ℝ × ℝ | ¬ (u₁ - v.1, u₂ - v.2) ≠ (0, 0)} = {(u₁, u₂)} := by
      ext ⟨v₁, v₂⟩
      simp only [mem_ofPred_eq, not_not, Prod.mk.injEq, mem_singleton_iff]
      constructor <;> rintro ⟨h1, h2⟩ <;> exact ⟨by linarith, by linarith⟩
    rw [hset]
    exact measure_singleton (u₁, u₂)
  have hbound_int : Real.exp (u₁ * y₁ + u₂ * y₂) *
      (∫ v : ℝ × ℝ,
        (Real.exp (a * (v.1 + v.2)) / (1 + Real.exp v.1 + Real.exp v.2) ^ (3 * a)) *
          Real.exp (((u₁ - v.1) + (u₂ - v.2)) / 3) *
          besselK0 (kappa a lam * qNorm (u₁ - v.1) (u₂ - v.2)) ∂μ2) ≤
      Real.sqrt (Real.pi / (2 * kappa a lam)) * I0 := by
    rw [← integral_const_mul, ← hshift_val]
    refine integral_mono_ae ((integrable_besselConv_integrand ha h u₁ u₂).const_mul _) hshift_int ?_
    filter_upwards [hae] with v hv
    have hq_pos : 0 < qNorm (u₁ - v.1) (u₂ - v.2) := qNorm_pos_of_ne hv
    have hκ_pos : 0 < kappa a lam := kappa_pos h
    have hdir := dirichlet_weight_le_exp hy₁ hy₂ hy12 v.1 v.2
    have hK := besselK0_le (mul_pos hκ_pos hq_pos)
    have hsq : Real.sqrt (Real.pi / (2 * (kappa a lam * qNorm (u₁ - v.1) (u₂ - v.2)))) =
        Real.sqrt (Real.pi / (2 * kappa a lam)) * (qNorm (u₁ - v.1) (u₂ - v.2)) ^ (-(1 / 2 : ℝ)) := by
      rw [show Real.pi / (2 * (kappa a lam * qNorm (u₁ - v.1) (u₂ - v.2))) =
          (Real.pi / (2 * kappa a lam)) * (qNorm (u₁ - v.1) (u₂ - v.2))⁻¹ by field_simp]
      rw [Real.sqrt_mul (by positivity), Real.rpow_neg hq_pos.le, ← Real.sqrt_eq_rpow, Real.sqrt_inv]
    have hrearr : Real.exp (u₁ * y₁ + u₂ * y₂) *
          ((Real.exp (a * (v.1 + v.2)) / (1 + Real.exp v.1 + Real.exp v.2) ^ (3 * a)) *
            Real.exp (((u₁ - v.1) + (u₂ - v.2)) / 3) *
            besselK0 (kappa a lam * qNorm (u₁ - v.1) (u₂ - v.2))) =
        (Real.exp (y₁ * v.1 + y₂ * v.2) *
          (Real.exp (a * (v.1 + v.2)) / (1 + Real.exp v.1 + Real.exp v.2) ^ (3 * a))) *
        (Real.exp (p * (u₁ - v.1) + q * (u₂ - v.2)) *
          besselK0 (kappa a lam * qNorm (u₁ - v.1) (u₂ - v.2))) := by
      have hexp : Real.exp (u₁ * y₁ + u₂ * y₂) * Real.exp (((u₁ - v.1) + (u₂ - v.2)) / 3) =
          Real.exp (y₁ * v.1 + y₂ * v.2) * Real.exp (p * (u₁ - v.1) + q * (u₂ - v.2)) := by
        rw [← Real.exp_add, ← Real.exp_add]
        congr 1; dsimp only [p, q]; ring
      calc Real.exp (u₁ * y₁ + u₂ * y₂) *
            ((Real.exp (a * (v.1 + v.2)) / (1 + Real.exp v.1 + Real.exp v.2) ^ (3 * a)) *
              Real.exp (((u₁ - v.1) + (u₂ - v.2)) / 3) *
              besselK0 (kappa a lam * qNorm (u₁ - v.1) (u₂ - v.2)))
          = (Real.exp (u₁ * y₁ + u₂ * y₂) * Real.exp (((u₁ - v.1) + (u₂ - v.2)) / 3)) *
              (Real.exp (a * (v.1 + v.2)) / (1 + Real.exp v.1 + Real.exp v.2) ^ (3 * a)) *
              besselK0 (kappa a lam * qNorm (u₁ - v.1) (u₂ - v.2)) := by ring
        _ = _ := by rw [hexp]; ring
    rw [hrearr]
    calc (Real.exp (y₁ * v.1 + y₂ * v.2) *
            (Real.exp (a * (v.1 + v.2)) / (1 + Real.exp v.1 + Real.exp v.2) ^ (3 * a))) *
          (Real.exp (p * (u₁ - v.1) + q * (u₂ - v.2)) *
            besselK0 (kappa a lam * qNorm (u₁ - v.1) (u₂ - v.2)))
        ≤ 1 * (Real.exp (p * (u₁ - v.1) + q * (u₂ - v.2)) *
            (Real.sqrt (Real.pi / (2 * (kappa a lam * qNorm (u₁ - v.1) (u₂ - v.2)))) *
              Real.exp (-(kappa a lam * qNorm (u₁ - v.1) (u₂ - v.2))))) := by
          refine mul_le_mul hdir (mul_le_mul_of_nonneg_left hK (Real.exp_pos _).le)
            (mul_nonneg (Real.exp_pos _).le (besselK0_nonneg _)) zero_le_one
      _ = Real.sqrt (Real.pi / (2 * kappa a lam)) *
            ((qNorm (u₁ - v.1) (u₂ - v.2)) ^ (-(1 / 2 : ℝ)) *
              Real.exp (p * (u₁ - v.1) + q * (u₂ - v.2) - kappa a lam * qNorm (u₁ - v.1) (u₂ - v.2))) := by
          rw [hsq, Real.exp_sub, Real.exp_neg]; ring
      _ ≤ Real.sqrt (Real.pi / (2 * kappa a lam)) *
            ((qNorm (u₁ - v.1) (u₂ - v.2)) ^ (-(1 / 2 : ℝ)) *
              Real.exp (-δ * qNorm (u₁ - v.1) (u₂ - v.2))) := by
          gcongr
          have h1 := hcs (u₁ - v.1) (u₂ - v.2)
          dsimp only [δ]; linarith
  have hmul_pos := Real.exp_pos (u₁ * y₁ + u₂ * y₂)
  have hfin : Real.exp (u₁ * y₁ + u₂ * y₂) *
      ((2 * Real.pi * Real.Gamma (3 * a) / Real.sqrt 3) *
        ∫ v : ℝ × ℝ,
          (Real.exp (a * (v.1 + v.2)) / (1 + Real.exp v.1 + Real.exp v.2) ^ (3 * a)) *
            Real.exp (((u₁ - v.1) + (u₂ - v.2)) / 3) *
            besselK0 (kappa a lam * qNorm (u₁ - v.1) (u₂ - v.2)) ∂μ2) ≤ C := by
    calc Real.exp (u₁ * y₁ + u₂ * y₂) *
          ((2 * Real.pi * Real.Gamma (3 * a) / Real.sqrt 3) *
            ∫ v : ℝ × ℝ,
              (Real.exp (a * (v.1 + v.2)) / (1 + Real.exp v.1 + Real.exp v.2) ^ (3 * a)) *
                Real.exp (((u₁ - v.1) + (u₂ - v.2)) / 3) *
                besselK0 (kappa a lam * qNorm (u₁ - v.1) (u₂ - v.2)) ∂μ2)
        = (2 * Real.pi * Real.Gamma (3 * a) / Real.sqrt 3) *
          (Real.exp (u₁ * y₁ + u₂ * y₂) *
            ∫ v : ℝ × ℝ,
              (Real.exp (a * (v.1 + v.2)) / (1 + Real.exp v.1 + Real.exp v.2) ^ (3 * a)) *
                Real.exp (((u₁ - v.1) + (u₂ - v.2)) / 3) *
                besselK0 (kappa a lam * qNorm (u₁ - v.1) (u₂ - v.2)) ∂μ2) := by ring
      _ ≤ (2 * Real.pi * Real.Gamma (3 * a) / Real.sqrt 3) *
          (Real.sqrt (Real.pi / (2 * kappa a lam)) * I0) := mul_le_mul_of_nonneg_left hbound_int hpref_nn
      _ ≤ C := by
          dsimp only [C]
          have h1 : 0 ≤ (2 * Real.pi * Real.Gamma (3 * a) / Real.sqrt 3) *
              Real.sqrt (Real.pi / (2 * kappa a lam)) := by positivity
          nlinarith
  rw [Real.exp_neg, le_mul_inv_iff₀ hmul_pos]
  linarith

/-- Rate function of the Dirichlet density: `φ_h(v₁, v₂) = 3 a max(0, v₁, v₂) - a(v₁ + v₂)`. -/
def phiH (a v₁ v₂ : ℝ) : ℝ :=
  3 * a * max 0 (max v₁ v₂) - a * (v₁ + v₂)

/-- Rate function of the `K₀` Green's kernel: `φ_G(w₁, w₂) = κ qNorm(w₁, w₂) - (w₁ + w₂) / 3`. -/
noncomputable def phiG (a lam w₁ w₂ : ℝ) : ℝ :=
  kappa a lam * qNorm w₁ w₂ - (w₁ + w₂) / 3

/-- Universal positive lower bound for `besselConv` obtained by restricting to the box
`(v₁ - 1, v₁ + 1) × (v₂ - 1, v₂ + 1)` around any point `(v₁, v₂)`. -/
lemma besselConv_ge_exp {a lam : ℝ} (ha : 0 < a)
    (h : (a - 1) ^ 2 + a ^ 2 + a ^ 2 < lam) :
    ∃ C : ℝ, 0 < C ∧ ∀ u₁ u₂ v₁ v₂ : ℝ,
      C / Real.sqrt (1 + kappa a lam * (qNorm (u₁ - v₁) (u₂ - v₂) + 2)) *
        Real.exp (-phiH a v₁ v₂ - phiG a lam (u₁ - v₁) (u₂ - v₂)) ≤
      besselConv a lam u₁ u₂ := by
  have hκ : 0 < kappa a lam := kappa_pos h
  have hG3 : 0 < Real.Gamma (3 * a) := Real.Gamma_pos_of_pos (by positivity)
  let C : ℝ := (2 * Real.pi * Real.Gamma (3 * a) / Real.sqrt 3) * 4 *
    (3 : ℝ) ^ (-(3 * a)) * Real.exp (-(5 * a) - 2 / 3 - 1 - 2 * kappa a lam)
  have hC_pos : 0 < C := by
    dsimp only [C]
    positivity
  refine ⟨C, hC_pos, fun u₁ u₂ v₁ v₂ => ?_⟩
  rw [besselConv_eq_prod ha h u₁ u₂]
  let μ2 : Measure (ℝ × ℝ) := volume.prod volume
  let S : Set (ℝ × ℝ) := Ioo (v₁ - 1) (v₁ + 1) ×ˢ Ioo (v₂ - 1) (v₂ + 1)
  have hS_meas : MeasurableSet S := measurableSet_Ioo.prod measurableSet_Ioo
  let F : ℝ × ℝ → ℝ := fun x =>
    (Real.exp (a * (x.1 + x.2)) / (1 + Real.exp x.1 + Real.exp x.2) ^ (3 * a)) *
      Real.exp (((u₁ - x.1) + (u₂ - x.2)) / 3) *
      besselK0 (kappa a lam * qNorm (u₁ - x.1) (u₂ - x.2))
  have hF_int : Integrable F μ2 := integrable_besselConv_integrand ha h u₁ u₂
  have hF_nn : ∀ x : ℝ × ℝ, 0 ≤ F x := fun x =>
    mul_nonneg (mul_nonneg (by positivity) (Real.exp_pos _).le) (besselK0_nonneg _)
  -- Lower bound `F x` for a.e. `x ∈ S`
  let R : ℝ := qNorm (u₁ - v₁) (u₂ - v₂) + 2
  have hR_pos : 0 < R := by dsimp only [R]; linarith [qNorm_nonneg (u₁ - v₁) (u₂ - v₂)]
  let m : ℝ := (3 : ℝ) ^ (-(3 * a)) * Real.exp (-(5 * a) - 2 / 3 - 1 - 2 * kappa a lam) /
    Real.sqrt (1 + kappa a lam * R) *
    Real.exp (-phiH a v₁ v₂ - phiG a lam (u₁ - v₁) (u₂ - v₂))
  have hset_le : ∫ x in S, m ∂μ2 ≤ ∫ x in S, F x ∂μ2 := by
    have hm_int : IntegrableOn (fun _ : ℝ × ℝ => m) S μ2 := by
      refine integrableOn_const ?_
      dsimp only [S, μ2]
      rw [Measure.prod_prod, Real.volume_Ioo, Real.volume_Ioo]
      exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top
    have hae0 : ∀ᵐ x : ℝ × ℝ ∂μ2, (u₁ - x.1, u₂ - x.2) ≠ (0, 0) := by
      rw [ae_iff]
      have hset : {x : ℝ × ℝ | ¬ (u₁ - x.1, u₂ - x.2) ≠ (0, 0)} = {(u₁, u₂)} := by
        ext ⟨x₁, x₂⟩
        simp only [mem_ofPred_eq, not_not, Prod.mk.injEq, mem_singleton_iff]
        constructor <;> rintro ⟨h1, h2⟩ <;> exact ⟨by linarith, by linarith⟩
      rw [hset]
      exact measure_singleton (u₁, u₂)
    refine setIntegral_mono_ae_restrict hm_int hF_int.integrableOn ?_
    filter_upwards [self_mem_ae_restrict hS_meas, ae_restrict_of_ae hae0] with x hxS hxne
    have hx1 : v₁ - 1 < x.1 ∧ x.1 < v₁ + 1 := hxS.1
    have hx2 : v₂ - 1 < x.2 ∧ x.2 < v₂ + 1 := hxS.2
    -- Bound 1: Dirichlet factor
    have hdir_lo : (3 : ℝ) ^ (-(3 * a)) * Real.exp (-(5 * a)) * Real.exp (-phiH a v₁ v₂) ≤
        Real.exp (a * (x.1 + x.2)) / (1 + Real.exp x.1 + Real.exp x.2) ^ (3 * a) := by
      have hmax : max 0 (max x.1 x.2) ≤ max 0 (max v₁ v₂) + 1 := by
        refine max_le ?_ (max_le ?_ ?_)
        · linarith [le_max_left (0 : ℝ) (max v₁ v₂)]
        · linarith [le_max_left v₁ v₂, le_max_right (0 : ℝ) (max v₁ v₂)]
        · linarith [le_max_right v₁ v₂, le_max_right (0 : ℝ) (max v₁ v₂)]
      have hsum_le : 1 + Real.exp x.1 + Real.exp x.2 ≤ 3 * Real.exp (max 0 (max v₁ v₂) + 1) := by
        have e0 : (1 : ℝ) ≤ Real.exp (max 0 (max v₁ v₂) + 1) :=
          Real.one_le_exp (by linarith [le_max_left (0 : ℝ) (max v₁ v₂)])
        have e1 : Real.exp x.1 ≤ Real.exp (max 0 (max v₁ v₂) + 1) :=
          Real.exp_le_exp.mpr (by linarith [le_max_left x.1 x.2, le_max_right (0 : ℝ) (max x.1 x.2)])
        have e2 : Real.exp x.2 ≤ Real.exp (max 0 (max v₁ v₂) + 1) :=
          Real.exp_le_exp.mpr (by linarith [le_max_right x.1 x.2, le_max_right (0 : ℝ) (max x.1 x.2)])
        linarith
      have hden_le : (1 + Real.exp x.1 + Real.exp x.2) ^ (3 * a) ≤
          (3 : ℝ) ^ (3 * a) * Real.exp (3 * a * (max 0 (max v₁ v₂) + 1)) := by
        have hr := Real.rpow_le_rpow (by positivity) hsum_le (by positivity : 0 ≤ 3 * a)
        rw [Real.mul_rpow (by norm_num) (Real.exp_pos _).le,
          Real.rpow_def_of_pos (Real.exp_pos _), Real.log_exp] at hr
        rwa [mul_comm (max 0 (max v₁ v₂) + 1) (3 * a)] at hr
      have hnum_ge : Real.exp (a * (v₁ + v₂) - 2 * a) ≤ Real.exp (a * (x.1 + x.2)) :=
        Real.exp_le_exp.mpr (by nlinarith)
      calc (3 : ℝ) ^ (-(3 * a)) * Real.exp (-(5 * a)) * Real.exp (-phiH a v₁ v₂)
          = Real.exp (a * (v₁ + v₂) - 2 * a) /
              ((3 : ℝ) ^ (3 * a) * Real.exp (3 * a * (max 0 (max v₁ v₂) + 1))) := by
            rw [Real.rpow_neg (by norm_num), div_eq_mul_inv, mul_inv, ← Real.exp_neg,
              mul_assoc, ← Real.exp_add, mul_left_comm (Real.exp (a * (v₁ + v₂) - 2 * a)),
              ← Real.exp_add]
            unfold phiH
            congr 1; congr 1; ring
        _ ≤ Real.exp (a * (x.1 + x.2)) / (1 + Real.exp x.1 + Real.exp x.2) ^ (3 * a) := by
            exact div_le_div₀ (Real.exp_pos _).le hnum_ge (by positivity) hden_le
    -- Bound 2: linear exponential factor
    have hlin_lo : Real.exp (-(2 / 3 : ℝ)) * Real.exp (((u₁ - v₁) + (u₂ - v₂)) / 3) ≤
        Real.exp (((u₁ - x.1) + (u₂ - x.2)) / 3) := by
      rw [← Real.exp_add]
      exact Real.exp_le_exp.mpr (by linarith)
    -- Bound 3: `besselK0` factor via triangle inequality for `qNorm`
    have hq_le : qNorm (u₁ - x.1) (u₂ - x.2) ≤ R := by
      have hsplit : qNorm (u₁ - x.1) (u₂ - x.2) =
          qNorm ((u₁ - v₁) + (v₁ - x.1)) ((u₂ - v₂) + (v₂ - x.2)) := by
        congr 1 <;> ring
      rw [hsplit]
      have htri := qNorm_add_le (u₁ - v₁) (u₂ - v₂) (v₁ - x.1) (v₂ - x.2)
      have hsmall : qNorm (v₁ - x.1) (v₂ - x.2) ≤ 2 := by
        unfold qNorm
        rw [Real.sqrt_le_left (by norm_num)]
        have h1 : |v₁ - x.1| ≤ 1 := abs_le.mpr ⟨by linarith, by linarith⟩
        have h2 : |v₂ - x.2| ≤ 1 := abs_le.mpr ⟨by linarith, by linarith⟩
        have hs1 : (v₁ - x.1) ^ 2 ≤ 1 := by nlinarith [sq_abs (v₁ - x.1)]
        have hs2 : (v₂ - x.2) ^ 2 ≤ 1 := by nlinarith [sq_abs (v₂ - x.2)]
        have hprod : -(v₁ - x.1) * (v₂ - x.2) ≤ 1 := by
          have : |(v₁ - x.1) * (v₂ - x.2)| ≤ 1 := by rw [abs_mul]; nlinarith [abs_nonneg (v₁ - x.1), abs_nonneg (v₂ - x.2)]
          linarith [neg_le_abs ((v₁ - x.1) * (v₂ - x.2))]
        linarith
      dsimp only [R]; linarith
    have hK_lo : Real.exp (-1) / Real.sqrt (1 + kappa a lam * R) *
        Real.exp (-(kappa a lam * R)) ≤ besselK0 (kappa a lam * qNorm (u₁ - x.1) (u₂ - x.2)) := by
      have hq_pos : 0 < qNorm (u₁ - x.1) (u₂ - x.2) := qNorm_pos_of_ne hxne
      exact (besselK0_ge (mul_pos hκ hR_pos)).trans
        (besselK0_anti (mul_pos hκ hq_pos) (mul_le_mul_of_nonneg_left hq_le hκ.le))
    -- Multiply the three lower bounds together
    have hprod_lo := mul_le_mul (mul_le_mul hdir_lo hlin_lo (by positivity) (by positivity))
      hK_lo (by positivity) (by positivity)
    have hm_eq : m =
        ((3 : ℝ) ^ (-(3 * a)) * Real.exp (-(5 * a)) * Real.exp (-phiH a v₁ v₂)) *
        (Real.exp (-(2 / 3 : ℝ)) * Real.exp (((u₁ - v₁) + (u₂ - v₂)) / 3)) *
        (Real.exp (-1) / Real.sqrt (1 + kappa a lam * R) * Real.exp (-(kappa a lam * R))) := by
      dsimp only [m, R, phiG]
      have hexp : Real.exp (-(5 * a) - 2 / 3 - 1 - 2 * kappa a lam) *
            Real.exp (-phiH a v₁ v₂ - (kappa a lam * qNorm (u₁ - v₁) (u₂ - v₂) - (u₁ - v₁ + (u₂ - v₂)) / 3)) =
          Real.exp (-(5 * a)) * Real.exp (-phiH a v₁ v₂) * Real.exp (-(2 / 3 : ℝ)) *
            Real.exp (((u₁ - v₁) + (u₂ - v₂)) / 3) * Real.exp (-1) *
            Real.exp (-(kappa a lam * (qNorm (u₁ - v₁) (u₂ - v₂) + 2))) := by
        simp only [← Real.exp_add]
        congr 1; ring
      calc (3 : ℝ) ^ (-(3 * a)) * Real.exp (-(5 * a) - 2 / 3 - 1 - 2 * kappa a lam) /
              Real.sqrt (1 + kappa a lam * (qNorm (u₁ - v₁) (u₂ - v₂) + 2)) *
              Real.exp (-phiH a v₁ v₂ - (kappa a lam * qNorm (u₁ - v₁) (u₂ - v₂) - (u₁ - v₁ + (u₂ - v₂)) / 3))
          = (3 : ℝ) ^ (-(3 * a)) / Real.sqrt (1 + kappa a lam * (qNorm (u₁ - v₁) (u₂ - v₂) + 2)) *
              (Real.exp (-(5 * a) - 2 / 3 - 1 - 2 * kappa a lam) *
                Real.exp (-phiH a v₁ v₂ - (kappa a lam * qNorm (u₁ - v₁) (u₂ - v₂) - (u₁ - v₁ + (u₂ - v₂)) / 3))) := by ring
        _ = _ := by rw [hexp]; ring
    rw [hm_eq]
    exact hprod_lo
  have hS_area : μ2.real S = 4 := by
    dsimp only [S, μ2]
    rw [Measure.real_def, Measure.prod_prod, Real.volume_Ioo, Real.volume_Ioo,
      ENNReal.toReal_mul, ENNReal.toReal_ofReal (by linarith), ENNReal.toReal_ofReal (by linarith)]
    ring
  have hconst_eval : ∫ x in S, m ∂μ2 = 4 * m := by
    rw [setIntegral_const, smul_eq_mul, hS_area]
  have hfull : ∫ x in S, F x ∂μ2 ≤ ∫ x : ℝ × ℝ, F x ∂μ2 :=
    setIntegral_le_integral hF_int (Eventually.of_forall hF_nn)
  have hpref_nn : 0 ≤ 2 * Real.pi * Real.Gamma (3 * a) / Real.sqrt 3 := by positivity
  have hfin : (2 * Real.pi * Real.Gamma (3 * a) / Real.sqrt 3) * (4 * m) ≤
      (2 * Real.pi * Real.Gamma (3 * a) / Real.sqrt 3) * ∫ x : ℝ × ℝ, F x ∂μ2 :=
    mul_le_mul_of_nonneg_left (by linarith) hpref_nn
  have heq_lhs : (2 * Real.pi * Real.Gamma (3 * a) / Real.sqrt 3) * (4 * m) =
      C / Real.sqrt (1 + kappa a lam * (qNorm (u₁ - v₁) (u₂ - v₂) + 2)) *
        Real.exp (-phiH a v₁ v₂ - phiG a lam (u₁ - v₁) (u₂ - v₂)) := by
    dsimp only [C, m, R]; ring
  rw [← heq_lhs]
  exact hfin

/-- Part 1b: Strict positivity of `besselConv a lam u₁ u₂`. -/
lemma besselConv_pos {a lam : ℝ} (ha : 0 < a)
    (h : (a - 1) ^ 2 + a ^ 2 + a ^ 2 < lam) (u₁ u₂ : ℝ) :
    0 < besselConv a lam u₁ u₂ := by
  obtain ⟨C, hC, hge⟩ := besselConv_ge_exp ha h
  have hlo := hge u₁ u₂ 0 0
  have hκ : 0 < kappa a lam := kappa_pos h
  have hden : 0 < Real.sqrt (1 + kappa a lam * (qNorm (u₁ - 0) (u₂ - 0) + 2)) :=
    Real.sqrt_pos.mpr (by linarith [mul_nonneg hκ.le (qNorm_nonneg (u₁ - 0) (u₂ - 0))])
  exact lt_of_lt_of_le (by positivity) hlo

/-! ## Section 7: Exact logarithmic decay rates (Parts 2 and 4) -/

/-- Elementary bound `log x ≤ 2 * √x` for all `x > 0`. -/
lemma log_le_two_sqrt {x : ℝ} (hx : 0 < x) : Real.log x ≤ 2 * Real.sqrt x := by
  have hlog : Real.log x = 2 * Real.log (Real.sqrt x) := by
    rw [Real.log_sqrt hx.le]; ring
  rw [hlog]
  linarith [Real.log_le_sub_one_of_pos (Real.sqrt_pos.mpr hx)]

/-- General squeeze lemma converting exponential upper/lower bounds into a logarithmic rate limit. -/
lemma tendsto_neg_log_div_of_bounds {f : ℝ → ℝ} {L : ℝ}
    (hf_pos : ∀ R : ℝ, 0 < f R)
    (hupper : ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧ ∀ᶠ R : ℝ in atTop,
      f R ≤ C * Real.exp (-(L - ε) * R))
    (hlower : ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧ ∃ A : ℝ, 0 < A ∧ ∀ᶠ R : ℝ in atTop,
      C / Real.sqrt (1 + A * R) * Real.exp (-(L + ε) * R) ≤ f R) :
    Tendsto (fun R : ℝ => -Real.log (f R) / R) atTop (nhds L) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨Cu, hCu, hU⟩ := hupper (ε / 2) (half_pos hε)
  obtain ⟨Cl, hCl, A, hA, hL⟩ := hlower (ε / 2) (half_pos hε)
  -- `|log Cu / R| < ε / 2` eventually
  have ht1 : Tendsto (fun R : ℝ => Real.log Cu / R) atTop (nhds 0) :=
    tendsto_const_nhds.div_atTop tendsto_id
  -- `(-log Cl + √(1 + A R)) / R → 0` eventually
  have ht2 : Tendsto (fun R : ℝ => (-Real.log Cl) / R) atTop (nhds 0) :=
    tendsto_const_nhds.div_atTop tendsto_id
  have ht3 : Tendsto (fun R : ℝ => Real.sqrt (1 + A * R) / R) atTop (nhds 0) := by
    have hrew : ∀ᶠ R : ℝ in atTop,
        Real.sqrt (1 + A * R) / R = Real.sqrt (1 / R ^ 2 + A / R) := by
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with R hR
      have h1 : Real.sqrt (1 + A * R) / Real.sqrt (R ^ 2) = Real.sqrt ((1 + A * R) / R ^ 2) :=
        (Real.sqrt_div (by positivity) (R ^ 2)).symm
      rw [Real.sqrt_sq hR.le] at h1
      rw [h1]
      congr 1; field_simp
    refine Tendsto.congr' (EventuallyEq.symm hrew) ?_
    have h0 : Tendsto (fun R : ℝ => 1 / R ^ 2 + A / R) atTop (nhds (0 + 0)) :=
      (tendsto_const_nhds.div_atTop (tendsto_pow_atTop (by norm_num : 2 ≠ 0))).add
        (tendsto_const_nhds.div_atTop tendsto_id)
    simpa [Function.comp_def] using Real.continuous_sqrt.continuousAt.tendsto.comp h0
  have hev1 : ∀ᶠ R : ℝ in atTop, Real.log Cu / R < ε / 2 :=
    ht1.eventually (gt_mem_nhds (half_pos hε))
  have hev2 : ∀ᶠ R : ℝ in atTop, (-Real.log Cl) / R + Real.sqrt (1 + A * R) / R < ε / 2 := by
    have hsum : Tendsto (fun R : ℝ => (-Real.log Cl) / R + Real.sqrt (1 + A * R) / R) atTop (nhds 0) := by
      simpa using ht2.add ht3
    exact hsum.eventually (gt_mem_nhds (half_pos hε))
  have hev : ∀ᶠ R : ℝ in atTop, dist (-Real.log (f R) / R) L < ε := by
    filter_upwards [eventually_gt_atTop (0 : ℝ), hU, hL, hev1, hev2] with R hR hUR hLR h1 h2
    rw [Real.dist_eq, abs_lt]
    have hlogU : Real.log (f R) ≤ Real.log Cu - (L - ε / 2) * R := by
      have h1' := Real.log_le_log (hf_pos R) hUR
      rw [Real.log_mul hCu.ne' (Real.exp_pos _).ne', Real.log_exp] at h1'
      linarith
    have hlogL : Real.log Cl - Real.sqrt (1 + A * R) - (L + ε / 2) * R ≤ Real.log (f R) := by
      have h1A : 0 < 1 + A * R := by positivity
      have h1' := Real.log_le_log (by positivity) hLR
      rw [Real.log_mul (div_pos hCl (Real.sqrt_pos.mpr h1A)).ne' (Real.exp_pos _).ne',
        Real.log_div hCl.ne' (Real.sqrt_pos.mpr h1A).ne', Real.log_exp,
        Real.log_sqrt h1A.le] at h1'
      have hlg := log_le_two_sqrt h1A
      linarith
    have hU_div : L - ε / 2 - Real.log Cu / R ≤ -Real.log (f R) / R := by
      rw [le_div_iff₀ hR]
      have : (L - ε / 2 - Real.log Cu / R) * R = (L - ε / 2) * R - Real.log Cu := by
        field_simp
      linarith
    have hL_div : -Real.log (f R) / R ≤ L + ε / 2 + ((-Real.log Cl) / R + Real.sqrt (1 + A * R) / R) := by
      rw [div_le_iff₀ hR]
      have : (L + ε / 2 + ((-Real.log Cl) / R + Real.sqrt (1 + A * R) / R)) * R =
          (L + ε / 2) * R - Real.log Cl + Real.sqrt (1 + A * R) := by
        field_simp; ring
      linarith
    constructor <;> linarith
  rcases eventually_atTop.mp hev with ⟨M, hM⟩
  exact ⟨M, hM⟩

/-- Part 2: Exact diagonal exponential decay rate `min a (κ - 2/3)` as `u → +∞` with `u₁ - u₂ = K`. -/
lemma tendsto_diag_rate {a lam : ℝ} (ha : 0 < a)
    (h : (a - 1) ^ 2 + a ^ 2 + a ^ 2 < lam) (K : ℝ) :
    Tendsto (fun u : ℝ => -Real.log (besselConv a lam (u + K) u) / u)
      atTop (nhds (min a (kappa a lam - 2 / 3))) := by
  set L : ℝ := min a (kappa a lam - 2 / 3)
  have hκ : (2 / 3 : ℝ) < kappa a lam := two_thirds_lt_kappa h
  have hL_pos : 0 < L := lt_min ha (sub_pos.mpr hκ)
  refine tendsto_neg_log_div_of_bounds (fun u => besselConv_pos ha h (u + K) u) ?_ ?_
  · -- Upper bound: choose `y₁ = y₂ = (L - ε') / 2` with `ε' = min ε (L / 2)`
    intro ε hε
    let ε' : ℝ := min ε (L / 2)
    have hε'_pos : 0 < ε' := lt_min hε (half_pos hL_pos)
    have hε'_le : ε' ≤ ε := min_le_left _ _
    let s : ℝ := L - ε'
    have hs_pos : 0 < s := by dsimp only [s, ε']; linarith [min_le_right ε (L / 2)]
    have hs_lt_a : s < a := by dsimp only [s]; linarith [min_le_left a (kappa a lam - 2 / 3)]
    have hs_lt_κ : s < kappa a lam - 2 / 3 := by
      dsimp only [s]; linarith [min_le_right a (kappa a lam - 2 / 3)]
    have hy1 : -a < s / 2 := by linarith
    have hy12 : s / 2 + s / 2 < a := by linarith
    have hell : (a - 1 - s / 2 - s / 2) ^ 2 + (a + s / 2) ^ 2 + (a + s / 2) ^ 2 < lam := by
      have h1 : (a - 1 - s / 2 - s / 2) ^ 2 + (a + s / 2) ^ 2 + (a + s / 2) ^ 2 =
          (a - 1) ^ 2 + a ^ 2 + a ^ 2 + (3 / 2 : ℝ) * (s + 2 / 3) ^ 2 - 2 / 3 := by ring
      have hsq : (s + 2 / 3) ^ 2 < (kappa a lam) ^ 2 := by nlinarith
      rw [kappa_sq h] at hsq
      unfold cParam at hsq
      linarith
    obtain ⟨C, hC, hle⟩ := besselConv_le_exp ha h hy1 hy1 hy12 hell
    refine ⟨C * Real.exp (-(s / 2 * K)), by positivity, ?_⟩
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with u hu
    have h1 := hle (u + K) u
    have hexp : Real.exp (-((u + K) * (s / 2) + u * (s / 2))) =
        Real.exp (-(s / 2 * K)) * Real.exp (-s * u) := by
      rw [← Real.exp_add]; congr 1; ring
    rw [hexp] at h1
    have hmono : Real.exp (-s * u) ≤ Real.exp (-(L - ε) * u) := by
      apply Real.exp_le_exp.mpr
      dsimp only [s]; nlinarith
    calc besselConv a lam (u + K) u
        ≤ C * (Real.exp (-(s / 2 * K)) * Real.exp (-s * u)) := h1
      _ ≤ C * (Real.exp (-(s / 2 * K)) * Real.exp (-(L - ε) * u)) := by gcongr
      _ = C * Real.exp (-(s / 2 * K)) * Real.exp (-(L - ε) * u) := by ring
  · -- Lower bound: split on `kappa a lam - 2 / 3 ≤ a` vs `a < kappa a lam - 2 / 3`
    intro ε hε
    obtain ⟨C, hC, hge⟩ := besselConv_ge_exp ha h
    by_cases hcase : kappa a lam - 2 / 3 ≤ a
    · -- Small-λ regime: take `(v₁, v₂) = (0, 0)`
      have hL_eq : L = kappa a lam - 2 / 3 := min_eq_right hcase
      let A : ℝ := 2 * kappa a lam
      let B : ℝ := kappa a lam * (|K| + 2)
      refine ⟨C * Real.exp (-(kappa a lam * |K| - K / 3)) / Real.sqrt (1 + B), by positivity,
        A, by positivity, ?_⟩
      filter_upwards [eventually_ge_atTop (1 : ℝ)] with u hu
      have h1 := hge (u + K) u 0 0
      have hphiH : phiH a 0 0 = 0 := by unfold phiH; simp
      have hq_le : qNorm (u + K) u ≤ u + |K| := by
        have htri := qNorm_add_le u u K 0
        have huq : qNorm u u = u := by
          unfold qNorm
          rw [show u ^ 2 - u * u + u ^ 2 = u ^ 2 by ring, Real.sqrt_sq (by linarith)]
        have hKq : qNorm K 0 = |K| := by
          unfold qNorm
          rw [show K ^ 2 - K * 0 + 0 ^ 2 = K ^ 2 by ring, Real.sqrt_sq_eq_abs]
        have heq : qNorm (u + K) (u + 0) = qNorm (u + K) u := by simp
        linarith
      have hsqrt_le : Real.sqrt (1 + kappa a lam * (qNorm (u + K - 0) (u - 0) + 2)) ≤
          Real.sqrt (1 + B) * Real.sqrt (1 + A * u) := by
        rw [← Real.sqrt_mul (by positivity)]
        apply Real.sqrt_le_sqrt
        rw [sub_zero, sub_zero]
        have hκ0 : 0 < kappa a lam := kappa_pos h
        have hq' : kappa a lam * (qNorm (u + K) u + 2) ≤ kappa a lam * u + B := by
          dsimp only [B]; nlinarith
        dsimp only [A]
        have hB_nn : 0 ≤ B := by dsimp only [B]; positivity
        have hκu : 0 ≤ kappa a lam * u := by positivity
        nlinarith [hq', hB_nn, hκu]
      have hexp_ge : Real.exp (-(kappa a lam * |K| - K / 3)) * Real.exp (-(L + ε) * u) ≤
          Real.exp (-phiH a 0 0 - phiG a lam (u + K - 0) (u - 0)) := by
        rw [← Real.exp_add]
        apply Real.exp_le_exp.mpr
        rw [hphiH, sub_zero, sub_zero]
        unfold phiG
        rw [hL_eq]
        have hκ0 : 0 < kappa a lam := kappa_pos h
        nlinarith
      calc C * Real.exp (-(kappa a lam * |K| - K / 3)) / Real.sqrt (1 + B) /
            Real.sqrt (1 + A * u) * Real.exp (-(L + ε) * u)
          = C / (Real.sqrt (1 + B) * Real.sqrt (1 + A * u)) *
            (Real.exp (-(kappa a lam * |K| - K / 3)) * Real.exp (-(L + ε) * u)) := by ring
        _ ≤ C / Real.sqrt (1 + kappa a lam * (qNorm (u + K - 0) (u - 0) + 2)) *
            Real.exp (-phiH a 0 0 - phiG a lam (u + K - 0) (u - 0)) := by
          refine mul_le_mul ?_ hexp_ge (by positivity) (by positivity)
          exact div_le_div_of_nonneg_left hC.le
            (Real.sqrt_pos.mpr (by linarith [mul_nonneg (kappa_pos h).le (qNorm_nonneg (u + K - 0) (u - 0))]))
            hsqrt_le
        _ ≤ besselConv a lam (u + K) u := h1
    · -- Large-λ regime: take `(v₁, v₂) = (u + K, u)`
      push Not at hcase
      have hL_eq : L = a := min_eq_left hcase.le
      refine ⟨C * Real.exp (-(3 * a * max 0 K - a * K)) / Real.sqrt (1 + 2 * kappa a lam),
        by positivity, 1, zero_lt_one, ?_⟩
      filter_upwards [eventually_ge_atTop (max 0 (-K))] with u hu
      have hu0 : 0 ≤ u := le_trans (le_max_left _ _) hu
      have huK : 0 ≤ u + K := by linarith [le_trans (le_max_right 0 (-K)) hu]
      have h1 := hge (u + K) u (u + K) u
      have hq0 : qNorm (u + K - (u + K)) (u - u) = 0 := by
        rw [sub_self, sub_self]; unfold qNorm; simp
      have hphiG0 : phiG a lam (u + K - (u + K)) (u - u) = 0 := by
        unfold phiG; rw [hq0, sub_self, sub_self]; ring
      have hphiH_eq : phiH a (u + K) u = a * u + (3 * a * max 0 K - a * K) := by
        unfold phiH
        have hmax : max 0 (max (u + K) u) = u + max 0 K := by
          have hm1 : max (u + K) u = u + max K 0 := by
            rcases le_total K 0 with hK | hK
            · rw [max_eq_right (by linarith), max_eq_right hK, add_zero]
            · rw [max_eq_left (by linarith), max_eq_left hK]
          rw [hm1, max_comm K 0, max_eq_right (by linarith [le_max_left (0 : ℝ) K])]
        rw [hmax]; ring
      have hsqrt_le : Real.sqrt (1 + kappa a lam * (qNorm (u + K - (u + K)) (u - u) + 2)) ≤
          Real.sqrt (1 + 2 * kappa a lam) * Real.sqrt (1 + 1 * u) := by
        rw [hq0, zero_add, mul_comm (kappa a lam) 2]
        have h1u : 1 ≤ Real.sqrt (1 + 1 * u) := by
          rw [Real.le_sqrt (by norm_num) (by linarith)]; linarith
        nlinarith [Real.sqrt_nonneg (1 + 2 * kappa a lam)]
      have hexp_ge : Real.exp (-(3 * a * max 0 K - a * K)) * Real.exp (-(L + ε) * u) ≤
          Real.exp (-phiH a (u + K) u - phiG a lam (u + K - (u + K)) (u - u)) := by
        rw [← Real.exp_add, hphiH_eq, hphiG0, hL_eq]
        apply Real.exp_le_exp.mpr
        nlinarith
      calc C * Real.exp (-(3 * a * max 0 K - a * K)) / Real.sqrt (1 + 2 * kappa a lam) /
            Real.sqrt (1 + 1 * u) * Real.exp (-(L + ε) * u)
          = C / (Real.sqrt (1 + 2 * kappa a lam) * Real.sqrt (1 + 1 * u)) *
            (Real.exp (-(3 * a * max 0 K - a * K)) * Real.exp (-(L + ε) * u)) := by ring
        _ ≤ C / Real.sqrt (1 + kappa a lam * (qNorm (u + K - (u + K)) (u - u) + 2)) *
            Real.exp (-phiH a (u + K) u - phiG a lam (u + K - (u + K)) (u - u)) := by
          refine mul_le_mul ?_ hexp_ge (by positivity) (by positivity)
          exact div_le_div_of_nonneg_left hC.le
            (Real.sqrt_pos.mpr (by rw [hq0]; linarith [kappa_pos h])) hsqrt_le
        _ ≤ besselConv a lam (u + K) u := h1

/-- Axis decay rate, Regime 1: `2/3 < a` and `lam ≤ (3a - 1)^2`. -/
lemma tendsto_axis_rate_regime1 {a lam : ℝ} (ha : 0 < a)
    (h : (a - 1) ^ 2 + a ^ 2 + a ^ 2 < lam)
    (ha23 : (2 / 3 : ℝ) < a) (hlam1 : lam ≤ (3 * a - 1) ^ 2) (u₂ : ℝ) :
    Tendsto (fun u₁ : ℝ => -Real.log (besselConv a lam u₁ u₂) / u₁)
      atTop (nhds (kappa a lam - 1 / 3)) := by
  have _ := ha23
  have hκ : (2 / 3 : ℝ) < kappa a lam := two_thirds_lt_kappa h
  have hκ_pos : 0 < kappa a lam := kappa_pos h
  set L : ℝ := kappa a lam - 1 / 3
  have hL_pos : 0 < L := by dsimp only [L]; linarith
  have hκ_le : kappa a lam ≤ 2 * a - 2 / 3 := by
    have hsq : (kappa a lam) ^ 2 ≤ (2 * a - 2 / 3) ^ 2 := by
      rw [kappa_sq h]; unfold cParam; nlinarith [hlam1]
    nlinarith [ha23, hκ_pos]
  refine tendsto_neg_log_div_of_bounds (fun u₁ => besselConv_pos ha h u₁ u₂) ?_ ?_
  · intro ε hε
    let ε' : ℝ := min ε (L / 2)
    have hε'_pos : 0 < ε' := lt_min hε (half_pos hL_pos)
    have hε'_le : ε' ≤ ε := min_le_left _ _
    let y₁ : ℝ := L - ε'
    let y₂ : ℝ := -(y₁ + 1) / 2
    have hy₁_pos : 0 < y₁ := by dsimp only [y₁, ε']; linarith [min_le_right ε (L / 2)]
    have hy₁ : -a < y₁ := by linarith
    have hy₂ : -a < y₂ := by dsimp only [y₂, y₁, L]; linarith
    have hy12 : y₁ + y₂ < a := by dsimp only [y₂, y₁, L]; linarith
    have hell : (a - 1 - y₁ - y₂) ^ 2 + (a + y₁) ^ 2 + (a + y₂) ^ 2 < lam := by
      have hid : (a - 1 - y₁ - y₂) ^ 2 + (a + y₁) ^ 2 + (a + y₂) ^ 2 =
          (3 / 2 : ℝ) * (y₁ + 1 / 3) ^ 2 + 3 * (a - 1 / 3) ^ 2 := by
        dsimp only [y₂]; ring
      rw [hid]
      have hsq : (y₁ + 1 / 3) ^ 2 < (kappa a lam) ^ 2 := by
        have h1 : y₁ + 1 / 3 = kappa a lam - ε' := by dsimp only [y₁, L]; ring
        have hpos : 0 < ε' * (2 * kappa a lam - ε') := mul_pos hε'_pos (by dsimp only [y₁, L] at hy₁_pos; linarith)
        rw [h1]
        linarith [show (kappa a lam - ε') ^ 2 = (kappa a lam) ^ 2 - ε' * (2 * kappa a lam - ε') by ring]
      have hκ2 := kappa_sq h
      unfold cParam at hκ2
      linarith
    obtain ⟨C, hC, hle⟩ := besselConv_le_exp ha h hy₁ hy₂ hy12 hell
    refine ⟨C * Real.exp (-(u₂ * y₂)), by positivity, ?_⟩
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with u₁ hu₁
    have hbd := hle u₁ u₂
    rw [show -(u₁ * y₁ + u₂ * y₂) = -(u₂ * y₂) + -y₁ * u₁ by ring, Real.exp_add] at hbd
    have hmono : Real.exp (-y₁ * u₁) ≤ Real.exp (-(L - ε) * u₁) := by
      apply Real.exp_le_exp.mpr; dsimp only [y₁]; nlinarith
    calc besselConv a lam u₁ u₂
        ≤ C * (Real.exp (-(u₂ * y₂)) * Real.exp (-y₁ * u₁)) := hbd
      _ ≤ C * (Real.exp (-(u₂ * y₂)) * Real.exp (-(L - ε) * u₁)) := by gcongr
      _ = C * Real.exp (-(u₂ * y₂)) * Real.exp (-(L - ε) * u₁) := by ring
  · intro ε hε
    obtain ⟨C, hC, hge⟩ := besselConv_ge_exp ha h
    let B : ℝ := kappa a lam * (|u₂| + 2)
    refine ⟨C * Real.exp (-(kappa a lam * |u₂| - u₂ / 3)) / Real.sqrt (1 + B), by positivity,
      2 * kappa a lam, by positivity, ?_⟩
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with u₁ hu₁
    have hbd := hge u₁ u₂ 0 0
    have hphiH : phiH a 0 0 = 0 := by unfold phiH; simp
    have hq_le : qNorm u₁ u₂ ≤ u₁ + |u₂| := by
      have htri := qNorm_add_le u₁ 0 0 u₂
      have h1' : qNorm u₁ 0 = u₁ := by
        unfold qNorm; rw [show u₁ ^ 2 - u₁ * 0 + 0 ^ 2 = u₁ ^ 2 by ring, Real.sqrt_sq (by linarith)]
      have h2' : qNorm 0 u₂ = |u₂| := by
        unfold qNorm; rw [show (0 : ℝ) ^ 2 - 0 * u₂ + u₂ ^ 2 = u₂ ^ 2 by ring, Real.sqrt_sq_eq_abs]
      have heq : qNorm (u₁ + 0) (0 + u₂) = qNorm u₁ u₂ := by simp
      linarith
    have hsqrt_le : Real.sqrt (1 + kappa a lam * (qNorm (u₁ - 0) (u₂ - 0) + 2)) ≤
        Real.sqrt (1 + B) * Real.sqrt (1 + 2 * kappa a lam * u₁) := by
      rw [← Real.sqrt_mul (by positivity)]
      apply Real.sqrt_le_sqrt
      rw [sub_zero, sub_zero]
      have hq' : kappa a lam * (qNorm u₁ u₂ + 2) ≤ kappa a lam * u₁ + B := by
        dsimp only [B]; nlinarith
      have hB_nn : 0 ≤ B := by dsimp only [B]; positivity
      have hκu : 0 ≤ kappa a lam * u₁ := by positivity
      nlinarith [hq', hB_nn, hκu]
    have hexp_ge : Real.exp (-(kappa a lam * |u₂| - u₂ / 3)) * Real.exp (-(L + ε) * u₁) ≤
        Real.exp (-phiH a 0 0 - phiG a lam (u₁ - 0) (u₂ - 0)) := by
      rw [← Real.exp_add, hphiH, sub_zero, sub_zero]
      unfold phiG
      dsimp only [L]
      apply Real.exp_le_exp.mpr
      nlinarith
    calc C * Real.exp (-(kappa a lam * |u₂| - u₂ / 3)) / Real.sqrt (1 + B) /
          Real.sqrt (1 + 2 * kappa a lam * u₁) * Real.exp (-(L + ε) * u₁)
        = C / (Real.sqrt (1 + B) * Real.sqrt (1 + 2 * kappa a lam * u₁)) *
          (Real.exp (-(kappa a lam * |u₂| - u₂ / 3)) * Real.exp (-(L + ε) * u₁)) := by ring
      _ ≤ C / Real.sqrt (1 + kappa a lam * (qNorm (u₁ - 0) (u₂ - 0) + 2)) *
          Real.exp (-phiH a 0 0 - phiG a lam (u₁ - 0) (u₂ - 0)) := by
        refine mul_le_mul ?_ hexp_ge (by positivity) (by positivity)
        exact div_le_div_of_nonneg_left hC.le
          (Real.sqrt_pos.mpr (by linarith [mul_nonneg hκ_pos.le (qNorm_nonneg (u₁ - 0) (u₂ - 0))]))
          hsqrt_le
      _ ≤ besselConv a lam u₁ u₂ := hbd

/-- Axis decay rate, Regime 2 upper bound. -/
lemma tendsto_axis_rate_regime2_upper {a lam : ℝ} (ha : 0 < a)
    (h : (a - 1) ^ 2 + a ^ 2 + a ^ 2 < lam)
    (hlam_gt : (3 * a - 1) ^ 2 < lam) (hlam_lt : lam < 9 * a ^ 2 + 1) (u₂ : ℝ) :
    ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧ ∀ᶠ u₁ : ℝ in atTop,
      besselConv a lam u₁ u₂ ≤
        C * Real.exp (-(((a - 1 + Real.sqrt (2 * lam - (3 * a - 1) ^ 2)) / 2) - ε) * u₁) := by
  have hD_pos : 0 < 2 * lam - (3 * a - 1) ^ 2 := by nlinarith [sq_nonneg (3 * a - 1)]
  set D : ℝ := Real.sqrt (2 * lam - (3 * a - 1) ^ 2)
  have hD_pos' : 0 < D := Real.sqrt_pos.mpr hD_pos
  have hD_sq : D ^ 2 = 2 * lam - (3 * a - 1) ^ 2 := Real.sq_sqrt hD_pos.le
  have hD_gt_1a : 1 - a < D := by
    by_cases ha1 : 1 ≤ a
    · linarith
    · push Not at ha1
      have hsq : (1 - a) ^ 2 < D ^ 2 := by rw [hD_sq]; nlinarith
      nlinarith [hD_pos']
  have hD_lt : D < 3 * a + 1 := by
    have hsq : D ^ 2 < (3 * a + 1) ^ 2 := by rw [hD_sq]; nlinarith
    nlinarith [hD_pos']
  set L : ℝ := (a - 1 + D) / 2
  have hL_pos : 0 < L := by dsimp only [L]; linarith
  have hL_lt_2a : L < 2 * a := by dsimp only [L]; linarith
  intro ε hε
  let ε' : ℝ := min ε (min (L / 2) (D / 4))
  have hε'_pos : 0 < ε' := lt_min hε (lt_min (half_pos hL_pos) (by linarith))
  have hε'_le : ε' ≤ ε := min_le_left _ _
  have hε'_L : ε' ≤ L / 2 := le_trans (min_le_right _ _) (min_le_left _ _)
  have hε'_D : ε' ≤ D / 4 := le_trans (min_le_right _ _) (min_le_right _ _)
  let y₁ : ℝ := L - ε'
  have hQ_at_y₁ : (a - 1 - y₁ - (-a)) ^ 2 + (a + y₁) ^ 2 + (a + (-a)) ^ 2 < lam := by
    have hQL : (2 * a - 1 - L) ^ 2 + (a + L) ^ 2 = lam := by
      dsimp only [L]; nlinarith [hD_sq]
    have hdiff : (a - 1 - y₁ - (-a)) ^ 2 + (a + y₁) ^ 2 + (a + (-a)) ^ 2 -
        ((2 * a - 1 - L) ^ 2 + (a + L) ^ 2) = -2 * D * ε' + 2 * ε' ^ 2 := by
      dsimp only [y₁, L]; ring
    have hpos : 0 < 2 * ε' * (D - ε') := mul_pos (by linarith) (by linarith)
    linarith [show -2 * D * ε' + 2 * ε' ^ 2 = -(2 * ε' * (D - ε')) by ring]
  let gap : ℝ := lam - ((a - 1 - y₁ - (-a)) ^ 2 + (a + y₁) ^ 2 + (a + (-a)) ^ 2)
  have hgap : 0 < gap := sub_pos.mpr hQ_at_y₁
  let M : ℝ := |2 * (y₁ + 1 - 2 * a)| + 2
  have hM : 0 < M := by dsimp only [M]; positivity
  let δ : ℝ := min (min (ε' / 2) (1 / 2)) (gap / (2 * M))
  have hδ_pos : 0 < δ := lt_min (lt_min (half_pos hε'_pos) (by norm_num)) (div_pos hgap (by positivity))
  have hδ_le_ε : δ ≤ ε' / 2 := le_trans (min_le_left _ _) (min_le_left _ _)
  have hδ_le_half : δ ≤ 1 / 2 := le_trans (min_le_left _ _) (min_le_right _ _)
  have hδ_le_gap : δ ≤ gap / (2 * M) := min_le_right _ _
  let y₂ : ℝ := -a + δ
  have hy₁ : -a < y₁ := by dsimp only [y₁]; linarith
  have hy₂ : -a < y₂ := by dsimp only [y₂]; linarith
  have hy12 : y₁ + y₂ < a := by dsimp only [y₁, y₂]; linarith
  have hell : (a - 1 - y₁ - y₂) ^ 2 + (a + y₁) ^ 2 + (a + y₂) ^ 2 < lam := by
    have hexp : (a - 1 - y₁ - y₂) ^ 2 + (a + y₁) ^ 2 + (a + y₂) ^ 2 -
        ((a - 1 - y₁ - (-a)) ^ 2 + (a + y₁) ^ 2 + (a + (-a)) ^ 2) =
        2 * (y₁ + 1 - 2 * a) * δ + 2 * δ ^ 2 := by
      dsimp only [y₂]; ring
    have h1' : 2 * (y₁ + 1 - 2 * a) * δ ≤ |2 * (y₁ + 1 - 2 * a)| * δ :=
      mul_le_mul_of_nonneg_right (le_abs_self _) hδ_pos.le
    have h2' : 2 * δ ^ 2 ≤ 2 * δ := by
      rw [sq]
      have hle1 : δ * δ ≤ δ := mul_le_of_le_one_right hδ_pos.le (by linarith)
      linarith
    have h3' : M * δ ≤ gap / 2 := by
      have hmul := mul_le_mul_of_nonneg_left hδ_le_gap hM.le
      have hcancel : M * (gap / (2 * M)) = gap / 2 := by field_simp [hM.ne']
      linarith
    dsimp only [M, gap] at h3' ⊢
    linarith
  obtain ⟨C, hC, hle⟩ := besselConv_le_exp ha h hy₁ hy₂ hy12 hell
  refine ⟨C * Real.exp (-(u₂ * y₂)), by positivity, ?_⟩
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with u₁ hu₁
  have hbd := hle u₁ u₂
  rw [show -(u₁ * y₁ + u₂ * y₂) = -(u₂ * y₂) + -y₁ * u₁ by ring, Real.exp_add] at hbd
  have hmono : Real.exp (-y₁ * u₁) ≤ Real.exp (-(L - ε) * u₁) := by
    apply Real.exp_le_exp.mpr
    exact mul_le_mul_of_nonneg_right (by dsimp only [y₁]; linarith) hu₁
  calc besselConv a lam u₁ u₂
      ≤ C * (Real.exp (-(u₂ * y₂)) * Real.exp (-y₁ * u₁)) := hbd
    _ ≤ C * (Real.exp (-(u₂ * y₂)) * Real.exp (-(L - ε) * u₁)) := by gcongr
    _ = C * Real.exp (-(u₂ * y₂)) * Real.exp (-(L - ε) * u₁) := by ring

/-- Axis decay rate, Regime 2 lower bound. -/
lemma tendsto_axis_rate_regime2_lower {a lam : ℝ} (ha : 0 < a)
    (h : (a - 1) ^ 2 + a ^ 2 + a ^ 2 < lam)
    (hlam_gt : (3 * a - 1) ^ 2 < lam) (u₂ : ℝ) :
    ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧ ∃ A : ℝ, 0 < A ∧ ∀ᶠ u₁ : ℝ in atTop,
      C / Real.sqrt (1 + A * u₁) *
        Real.exp (-(((a - 1 + Real.sqrt (2 * lam - (3 * a - 1) ^ 2)) / 2) + ε) * u₁) ≤
      besselConv a lam u₁ u₂ := by
  have hκ_pos : 0 < kappa a lam := kappa_pos h
  have hD_pos : 0 < 2 * lam - (3 * a - 1) ^ 2 := by nlinarith [sq_nonneg (3 * a - 1)]
  set D : ℝ := Real.sqrt (2 * lam - (3 * a - 1) ^ 2)
  have hD_pos' : 0 < D := Real.sqrt_pos.mpr hD_pos
  have hD_sq : D ^ 2 = 2 * lam - (3 * a - 1) ^ 2 := Real.sq_sqrt hD_pos.le
  have hD_gt_abs : |3 * a - 1| < D := by
    have hsq : |3 * a - 1| ^ 2 < D ^ 2 := by rw [sq_abs, hD_sq]; nlinarith
    nlinarith [abs_nonneg (3 * a - 1), hD_pos']
  have hD_gt_3a1 : 3 * a - 1 < D := lt_of_le_of_lt (le_abs_self _) hD_gt_abs
  set L : ℝ := (a - 1 + D) / 2
  intro ε hε
  obtain ⟨C, hC, hge⟩ := besselConv_ge_exp ha h
  let s : ℝ := 3 * (1 / 3 - a) / D
  let t : ℝ := (1 + s) / 2
  have ht_pos : 0 < t := by
    dsimp only [t, s]
    rw [div_pos_iff_of_pos_right (by norm_num)]
    have hrew : 1 + 3 * (1 / 3 - a) / D = (D - (3 * a - 1)) / D := by
      field_simp [hD_pos'.ne']; ring
    rw [hrew]
    exact div_pos (by linarith) hD_pos'
  have hq1t : Real.sqrt (1 - t + t ^ 2) = 3 * kappa a lam / (2 * D) := by
    have hsq : (Real.sqrt (1 - t + t ^ 2)) ^ 2 = (3 * kappa a lam / (2 * D)) ^ 2 := by
      rw [Real.sq_sqrt (by nlinarith [sq_nonneg (t - 1 / 2)])]
      have hrhs : (3 * kappa a lam / (2 * D)) ^ 2 = 9 * (kappa a lam) ^ 2 / (4 * D ^ 2) := by ring
      rw [hrhs, kappa_sq h]
      unfold cParam
      dsimp only [t, s]
      have hnum : 9 * ((2 / 3 : ℝ) * (lam - ((a - 1) ^ 2 + a ^ 2 + a ^ 2) + 2 / 3)) =
          3 * D ^ 2 + (3 * a - 1) ^ 2 := by
        rw [hD_sq]; ring
      rw [hnum]
      field_simp [hD_pos'.ne']
      ring
    have hnn1 : 0 ≤ Real.sqrt (1 - t + t ^ 2) := Real.sqrt_nonneg _
    have hnn2 : 0 ≤ 3 * kappa a lam / (2 * D) := by positivity
    nlinarith [sq_nonneg (Real.sqrt (1 - t + t ^ 2) - 3 * kappa a lam / (2 * D))]
  have hrate_eq : a * t + kappa a lam * Real.sqrt (1 - t + t ^ 2) - (1 + t) / 3 = L := by
    rw [hq1t]
    have hκ2 := kappa_sq h
    dsimp only [t, s, L]
    have hcomb : a * ((1 + 3 * (1 / 3 - a) / D) / 2) + kappa a lam * (3 * kappa a lam / (2 * D)) -
        (1 + (1 + 3 * (1 / 3 - a) / D) / 2) / 3 =
        (a - 1) / 2 + (3 * (kappa a lam) ^ 2 - (3 * a - 1) ^ 2 / 3) / (2 * D) := by
      field_simp [hD_pos'.ne']; ring
    rw [hcomb, hκ2]
    unfold cParam
    have hnum : 3 * ((2 / 3 : ℝ) * (lam - ((a - 1) ^ 2 + a ^ 2 + a ^ 2) + 2 / 3)) -
        (3 * a - 1) ^ 2 / 3 = D ^ 2 := by
      rw [hD_sq]; ring
    rw [hnum]
    field_simp [hD_pos'.ne']
  let R0 : ℝ := Real.sqrt (1 - t + t ^ 2)
  let B : ℝ := kappa a lam * (|u₂| + 2)
  let A : ℝ := 2 * kappa a lam * R0 + 1
  refine ⟨C * Real.exp (-(kappa a lam * |u₂| - u₂ / 3)) / Real.sqrt (1 + B), by positivity,
    A, by positivity, ?_⟩
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with u₁ hu₁
  have hbd := hge u₁ u₂ 0 (-t * u₁)
  have hphiH_eq : phiH a 0 (-t * u₁) = a * t * u₁ := by
    unfold phiH
    have hneg : -t * u₁ ≤ 0 := by nlinarith
    rw [max_eq_left hneg, max_self]; ring
  have hq_le : qNorm (u₁ - 0) (u₂ - (-t * u₁)) ≤ R0 * u₁ + |u₂| := by
    rw [sub_zero, show u₂ - (-t * u₁) = t * u₁ + u₂ by ring]
    have htri := qNorm_add_le u₁ (t * u₁) 0 u₂
    have h1' : qNorm u₁ (t * u₁) = R0 * u₁ := by
      unfold qNorm; dsimp only [R0]
      rw [show u₁ ^ 2 - u₁ * (t * u₁) + (t * u₁) ^ 2 = (1 - t + t ^ 2) * u₁ ^ 2 by ring,
        Real.sqrt_mul (by nlinarith [sq_nonneg (t - 1 / 2)]), Real.sqrt_sq (by linarith)]
    have h2' : qNorm 0 u₂ = |u₂| := by
      unfold qNorm; rw [show (0 : ℝ) ^ 2 - 0 * u₂ + u₂ ^ 2 = u₂ ^ 2 by ring, Real.sqrt_sq_eq_abs]
    have heq : qNorm (u₁ + 0) (t * u₁ + u₂) = qNorm u₁ (t * u₁ + u₂) := by simp
    linarith
  have hsqrt_le : Real.sqrt (1 + kappa a lam * (qNorm (u₁ - 0) (u₂ - (-t * u₁)) + 2)) ≤
      Real.sqrt (1 + B) * Real.sqrt (1 + A * u₁) := by
    rw [← Real.sqrt_mul (by positivity)]
    apply Real.sqrt_le_sqrt
    have hq' : kappa a lam * (qNorm (u₁ - 0) (u₂ - (-t * u₁)) + 2) ≤ kappa a lam * R0 * u₁ + B := by
      dsimp only [B]; nlinarith
    have hB_nn : 0 ≤ B := by dsimp only [B]; positivity
    have hAu : 0 ≤ kappa a lam * R0 * u₁ := by positivity
    dsimp only [A]
    nlinarith [hq', hB_nn, hAu, hu₁]
  have hexp_ge : Real.exp (-(kappa a lam * |u₂| - u₂ / 3)) * Real.exp (-(L + ε) * u₁) ≤
      Real.exp (-phiH a 0 (-t * u₁) - phiG a lam (u₁ - 0) (u₂ - (-t * u₁))) := by
    rw [← Real.exp_add, hphiH_eq]
    unfold phiG
    apply Real.exp_le_exp.mpr
    have hlin : (u₁ - 0 + (u₂ - -t * u₁)) / 3 = (1 + t) / 3 * u₁ + u₂ / 3 := by ring
    rw [hlin]
    have hrate' : (a * t + kappa a lam * R0 - (1 + t) / 3) * u₁ = L * u₁ := by
      dsimp only [R0]; rw [hrate_eq]
    have hq_mul : kappa a lam * qNorm (u₁ - 0) (u₂ - (-t * u₁)) ≤
        kappa a lam * R0 * u₁ + kappa a lam * |u₂| := by
      have := mul_le_mul_of_nonneg_left hq_le hκ_pos.le
      linarith
    have hεu : 0 ≤ ε * u₁ := by positivity
    linarith
  calc C * Real.exp (-(kappa a lam * |u₂| - u₂ / 3)) / Real.sqrt (1 + B) /
        Real.sqrt (1 + A * u₁) * Real.exp (-(L + ε) * u₁)
      = C / (Real.sqrt (1 + B) * Real.sqrt (1 + A * u₁)) *
        (Real.exp (-(kappa a lam * |u₂| - u₂ / 3)) * Real.exp (-(L + ε) * u₁)) := by ring
    _ ≤ C / Real.sqrt (1 + kappa a lam * (qNorm (u₁ - 0) (u₂ - (-t * u₁)) + 2)) *
        Real.exp (-phiH a 0 (-t * u₁) - phiG a lam (u₁ - 0) (u₂ - (-t * u₁))) := by
      refine mul_le_mul ?_ hexp_ge (by positivity) (by positivity)
      exact div_le_div_of_nonneg_left hC.le
        (Real.sqrt_pos.mpr (by linarith [mul_nonneg hκ_pos.le (qNorm_nonneg (u₁ - 0) (u₂ - (-t * u₁)))]))
        hsqrt_le
    _ ≤ besselConv a lam u₁ u₂ := hbd

/-- Axis decay rate, Regime 2: `(3a - 1)^2 < lam` and `lam < 9a^2 + 1`. -/
lemma tendsto_axis_rate_regime2 {a lam : ℝ} (ha : 0 < a)
    (h : (a - 1) ^ 2 + a ^ 2 + a ^ 2 < lam)
    (hlam_gt : (3 * a - 1) ^ 2 < lam) (hlam_lt : lam < 9 * a ^ 2 + 1) (u₂ : ℝ) :
    Tendsto (fun u₁ : ℝ => -Real.log (besselConv a lam u₁ u₂) / u₁)
      atTop (nhds ((a - 1 + Real.sqrt (2 * lam - (3 * a - 1) ^ 2)) / 2)) :=
  tendsto_neg_log_div_of_bounds (fun u₁ => besselConv_pos ha h u₁ u₂)
    (tendsto_axis_rate_regime2_upper ha h hlam_gt hlam_lt u₂)
    (tendsto_axis_rate_regime2_lower ha h hlam_gt u₂)

/-- Axis decay rate, Regime 3: `9a^2 + 1 ≤ lam`. -/
lemma tendsto_axis_rate_regime3 {a lam : ℝ} (ha : 0 < a)
    (h : (a - 1) ^ 2 + a ^ 2 + a ^ 2 < lam)
    (hlam_ge : 9 * a ^ 2 + 1 ≤ lam) (u₂ : ℝ) :
    Tendsto (fun u₁ : ℝ => -Real.log (besselConv a lam u₁ u₂) / u₁)
      atTop (nhds (2 * a)) := by
  have hκ_pos : 0 < kappa a lam := kappa_pos h
  refine tendsto_neg_log_div_of_bounds (fun u₁ => besselConv_pos ha h u₁ u₂) ?_ ?_
  · intro ε hε
    let ε' : ℝ := min ε (min a ((6 * a + 1) / 3))
    have hε'_pos : 0 < ε' := lt_min hε (lt_min ha (by positivity))
    have hε'_le : ε' ≤ ε := min_le_left _ _
    have hε'_a : ε' ≤ a := le_trans (min_le_right _ _) (min_le_left _ _)
    have hε'_ell : ε' ≤ (6 * a + 1) / 3 := le_trans (min_le_right _ _) (min_le_right _ _)
    let y₁ : ℝ := 2 * a - ε'
    let y₂ : ℝ := -a + ε' / 2
    have hy₁ : -a < y₁ := by dsimp only [y₁]; linarith
    have hy₂ : -a < y₂ := by dsimp only [y₂]; linarith
    have hy12 : y₁ + y₂ < a := by dsimp only [y₁, y₂]; linarith
    have hell : (a - 1 - y₁ - y₂) ^ 2 + (a + y₁) ^ 2 + (a + y₂) ^ 2 < lam := by
      have hid : (a - 1 - y₁ - y₂) ^ 2 + (a + y₁) ^ 2 + (a + y₂) ^ 2 =
          9 * a ^ 2 + 1 - ε' * (6 * a + 1 - (3 / 2 : ℝ) * ε') := by
        dsimp only [y₁, y₂]; ring
      rw [hid]
      have hpos_prod : 0 < ε' * (6 * a + 1 - (3 / 2 : ℝ) * ε') :=
        mul_pos hε'_pos (by linarith)
      linarith
    obtain ⟨C, hC, hle⟩ := besselConv_le_exp ha h hy₁ hy₂ hy12 hell
    refine ⟨C * Real.exp (-(u₂ * y₂)), by positivity, ?_⟩
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with u₁ hu₁
    have hbd := hle u₁ u₂
    rw [show -(u₁ * y₁ + u₂ * y₂) = -(u₂ * y₂) + -y₁ * u₁ by ring, Real.exp_add] at hbd
    have hmono : Real.exp (-y₁ * u₁) ≤ Real.exp (-(2 * a - ε) * u₁) := by
      apply Real.exp_le_exp.mpr; dsimp only [y₁]; nlinarith
    calc besselConv a lam u₁ u₂
        ≤ C * (Real.exp (-(u₂ * y₂)) * Real.exp (-y₁ * u₁)) := hbd
      _ ≤ C * (Real.exp (-(u₂ * y₂)) * Real.exp (-(2 * a - ε) * u₁)) := by gcongr
      _ = C * Real.exp (-(u₂ * y₂)) * Real.exp (-(2 * a - ε) * u₁) := by ring
  · intro ε hε
    obtain ⟨C, hC, hge⟩ := besselConv_ge_exp ha h
    refine ⟨C * Real.exp (a * u₂) / Real.sqrt (1 + 2 * kappa a lam), by positivity,
      1, zero_lt_one, ?_⟩
    filter_upwards [eventually_ge_atTop (max 0 u₂)] with u₁ hu₁
    have hu₁0 : 0 ≤ u₁ := le_trans (le_max_left _ _) hu₁
    have hu₁2 : u₂ ≤ u₁ := le_trans (le_max_right _ _) hu₁
    have hbd := hge u₁ u₂ u₁ u₂
    have hq0 : qNorm (u₁ - u₁) (u₂ - u₂) = 0 := by rw [sub_self, sub_self]; unfold qNorm; simp
    have hphiG0 : phiG a lam (u₁ - u₁) (u₂ - u₂) = 0 := by
      unfold phiG; rw [hq0, sub_self, sub_self]; ring
    have hphiH_eq : phiH a u₁ u₂ = 2 * a * u₁ - a * u₂ := by
      unfold phiH
      rw [max_eq_left hu₁2, max_eq_right hu₁0]; ring
    have hsqrt_le : Real.sqrt (1 + kappa a lam * (qNorm (u₁ - u₁) (u₂ - u₂) + 2)) ≤
        Real.sqrt (1 + 2 * kappa a lam) * Real.sqrt (1 + 1 * u₁) := by
      rw [hq0, zero_add, mul_comm (kappa a lam) 2]
      have h1u : 1 ≤ Real.sqrt (1 + 1 * u₁) := by
        rw [Real.le_sqrt (by norm_num) (by linarith)]; linarith
      nlinarith [Real.sqrt_nonneg (1 + 2 * kappa a lam)]
    have hexp_ge : Real.exp (a * u₂) * Real.exp (-(2 * a + ε) * u₁) ≤
        Real.exp (-phiH a u₁ u₂ - phiG a lam (u₁ - u₁) (u₂ - u₂)) := by
      rw [← Real.exp_add, hphiH_eq, hphiG0]
      apply Real.exp_le_exp.mpr; nlinarith
    calc C * Real.exp (a * u₂) / Real.sqrt (1 + 2 * kappa a lam) /
          Real.sqrt (1 + 1 * u₁) * Real.exp (-(2 * a + ε) * u₁)
        = C / (Real.sqrt (1 + 2 * kappa a lam) * Real.sqrt (1 + 1 * u₁)) *
          (Real.exp (a * u₂) * Real.exp (-(2 * a + ε) * u₁)) := by ring
      _ ≤ C / Real.sqrt (1 + kappa a lam * (qNorm (u₁ - u₁) (u₂ - u₂) + 2)) *
          Real.exp (-phiH a u₁ u₂ - phiG a lam (u₁ - u₁) (u₂ - u₂)) := by
        refine mul_le_mul ?_ hexp_ge (by positivity) (by positivity)
        exact div_le_div_of_nonneg_left hC.le
          (Real.sqrt_pos.mpr (by rw [hq0]; linarith [hκ_pos])) hsqrt_le
      _ ≤ besselConv a lam u₁ u₂ := hbd

/-- Part 4: Exact axis exponential decay rate `axisDecayRate a lam` as `u₁ → +∞` with `u₂` fixed. -/
lemma tendsto_axis_rate {a lam : ℝ} (ha : 0 < a)
    (h : (a - 1) ^ 2 + a ^ 2 + a ^ 2 < lam) (u₂ : ℝ) :
    Tendsto (fun u₁ : ℝ => -Real.log (besselConv a lam u₁ u₂) / u₁)
      atTop (nhds (axisDecayRate a lam)) := by
  unfold axisDecayRate
  split_ifs with h1 h2
  · exact tendsto_axis_rate_regime1 ha h h1.1 h1.2 u₂
  · have hlam_gt : (3 * a - 1) ^ 2 < lam := by
      by_cases ha23 : (2 / 3 : ℝ) < a
      · by_contra hle; push Not at hle; exact h1 ⟨ha23, hle⟩
      · push Not at ha23
        have hdiff : (3 * a - 1) ^ 2 ≤ (a - 1) ^ 2 + a ^ 2 + a ^ 2 := by nlinarith
        linarith
    exact tendsto_axis_rate_regime2 ha h hlam_gt h2 u₂
  · push Not at h2
    exact tendsto_axis_rate_regime3 ha h h2 u₂

/-! ## Section 8: Sharp leading diagonal asymptotic in the small-`λ` regime (Part 3) -/

/-- Helper for Part 3B: the box dominating function `Gbox u` is integrable on `ℝ × ℝ` with
integral `≤ 8 * u * √u` for `u ≥ 1`. -/
noncomputable def gBoxFun (u : ℝ) (w : ℝ × ℝ) : ℝ :=
  (Icc (-(u / 2)) (u / 2)).indicator (fun t : ℝ => |t| ^ (-(1 / 2 : ℝ))) (w.1 - w.2 / 2) *
  (Icc (-u) u).indicator (fun _ : ℝ => (1 : ℝ)) w.2

lemma gBoxFun_nonneg (u : ℝ) (w : ℝ × ℝ) : 0 ≤ gBoxFun u w := by
  unfold gBoxFun
  exact mul_nonneg (indicator_nonneg (fun _ _ => Real.rpow_nonneg (abs_nonneg _) _) _)
    (indicator_nonneg (fun _ _ => zero_le_one) _)

lemma gBoxFun_integrable_and_le {u : ℝ} (hu : 1 ≤ u) :
    Integrable (gBoxFun u) (volume.prod volume) ∧
    ∫ w : ℝ × ℝ, gBoxFun u w ∂(volume.prod volume) ≤ 8 * u * Real.sqrt u := by
  have hr1 : IntegrableOn (fun x : ℝ => |x| ^ (-(1 / 2 : ℝ))) (Icc (-(u / 2)) (u / 2)) := by
    have hdom := integrable_rpow_neg_half_mul_exp (δ := 1) zero_lt_one
    refine (hdom.const_mul (Real.exp (u / 2))).integrableOn.mono'
      ((by fun_prop : Measurable fun x : ℝ => |x| ^ (-(1 / 2 : ℝ))).aestronglyMeasurable) ?_
    filter_upwards [self_mem_ae_restrict measurableSet_Icc] with x hx
    rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (abs_nonneg x) _)]
    have habs : |x| ≤ u / 2 := abs_le.mpr hx
    have hexp : 1 ≤ Real.exp (u / 2) * Real.exp (-1 * |x|) := by
      rw [← Real.exp_add]
      exact Real.one_le_exp (by linarith)
    calc |x| ^ (-(1 / 2 : ℝ))
        = |x| ^ (-(1 / 2 : ℝ)) * 1 := (mul_one _).symm
      _ ≤ |x| ^ (-(1 / 2 : ℝ)) * (Real.exp (u / 2) * Real.exp (-1 * |x|)) :=
          mul_le_mul_of_nonneg_left hexp (Real.rpow_nonneg (abs_nonneg x) _)
      _ = Real.exp (u / 2) * (|x| ^ (-(1 / 2 : ℝ)) * Real.exp (-1 * |x|)) := by ring
  have h1 : Integrable (fun x : ℝ => (Icc (-(u / 2)) (u / 2)).indicator (fun x : ℝ => |x| ^ (-(1 / 2 : ℝ))) x) :=
    hr1.integrable_indicator measurableSet_Icc
  have h2 : Integrable (fun y : ℝ => (Icc (-u) u).indicator (fun _ : ℝ => (1 : ℝ)) y) :=
    (integrableOn_const (by simp)).integrable_indicator measurableSet_Icc
  have hmeas : AEStronglyMeasurable (gBoxFun u) (volume.prod volume) := by
    refine Measurable.aestronglyMeasurable ?_
    unfold gBoxFun
    have hm1 : Measurable (fun x : ℝ => (Icc (-(u / 2)) (u / 2)).indicator (fun t : ℝ => |t| ^ (-(1 / 2 : ℝ))) x) :=
      (by fun_prop : Measurable fun t : ℝ => |t| ^ (-(1 / 2 : ℝ))).indicator measurableSet_Icc
    have hm2 : Measurable (fun y : ℝ => (Icc (-u) u).indicator (fun _ : ℝ => (1 : ℝ)) y) :=
      measurable_const.indicator measurableSet_Icc
    exact (hm1.comp (by fun_prop : Measurable fun w : ℝ × ℝ => w.1 - w.2 / 2)).mul
      (hm2.comp measurable_snd)
  have hint : Integrable (gBoxFun u) (volume.prod volume) := by
    rw [integrable_prod_iff' hmeas]
    refine ⟨Eventually.of_forall fun y => ?_, ?_⟩
    · exact (h1.comp_sub_right (y / 2)).mul_const ((Icc (-u) u).indicator (fun _ : ℝ => (1 : ℝ)) y)
    · have heval : ∀ y : ℝ, ∫ x : ℝ, ‖gBoxFun u (x, y)‖ =
          (∫ x : ℝ, (Icc (-(u / 2)) (u / 2)).indicator (fun t : ℝ => |t| ^ (-(1 / 2 : ℝ))) x) *
            (Icc (-u) u).indicator (fun _ : ℝ => (1 : ℝ)) y := by
        intro y
        have hnn_g : ∀ x : ℝ, ‖gBoxFun u (x, y)‖ = gBoxFun u (x, y) := fun x => by
          rw [Real.norm_eq_abs, abs_of_nonneg (gBoxFun_nonneg u (x, y))]
        simp_rw [hnn_g, gBoxFun, integral_mul_const, integral_sub_right_eq_self _ (y / 2)]
      simp_rw [heval]
      exact h2.const_mul _
  refine ⟨hint, ?_⟩
  rw [integral_prod_symm _ hint]
  simp_rw [gBoxFun, integral_mul_const, integral_sub_right_eq_self _ _]
  rw [integral_const_mul]
  have h1d_le : ∫ t : ℝ, (Icc (-(u / 2)) (u / 2)).indicator (fun t : ℝ => |t| ^ (-(1 / 2 : ℝ))) t ≤
      4 * Real.sqrt u := by
    rw [integral_indicator measurableSet_Icc, integral_Icc_eq_integral_Ioc]
    have hsplit : Ioc (-(u / 2)) (u / 2) = Ioc (-(u / 2)) 0 ∪ Ioc 0 (u / 2) :=
      (Ioc_union_Ioc_eq_Ioc (by linarith) (by linarith)).symm
    have hdisj : Disjoint (Ioc (-(u / 2)) (0 : ℝ)) (Ioc 0 (u / 2)) :=
      Ioc_disjoint_Ioc_of_le (le_refl 0)
    have hint_neg : IntegrableOn (fun t : ℝ => |t| ^ (-(1 / 2 : ℝ))) (Ioc (-(u / 2)) 0) :=
      hr1.mono_set fun t ht => ⟨ht.1.le, by linarith [ht.2]⟩
    have hint_pos : IntegrableOn (fun t : ℝ => |t| ^ (-(1 / 2 : ℝ))) (Ioc 0 (u / 2)) :=
      hr1.mono_set fun t ht => ⟨by linarith [ht.1], ht.2⟩
    rw [hsplit, setIntegral_union hdisj measurableSet_Ioc hint_neg hint_pos]
    have hneg_eq : ∫ t in Ioc (-(u / 2)) 0, |t| ^ (-(1 / 2 : ℝ)) =
        ∫ t in Ioc (0 : ℝ) (u / 2), t ^ (-(1 / 2 : ℝ)) := by
      have himg : Neg.neg '' Ico (0 : ℝ) (u / 2) = Ioc (-(u / 2)) 0 := by
        ext x; simp only [mem_image, mem_Ico, mem_Ioc]
        exact ⟨fun ⟨y, hy, h⟩ => ⟨by linarith, by linarith⟩,
          fun hx => ⟨-x, ⟨by linarith, by linarith⟩, by ring⟩⟩
      rw [← himg, integral_image_eq_integral_abs_deriv_smul measurableSet_Ico
        (fun x _ => (hasDerivAt_neg x).hasDerivWithinAt)
        (fun x _ y _ h => neg_inj.mp h)]
      simp only [abs_neg, abs_one, one_smul]
      rw [integral_Ico_eq_integral_Ioc]
      refine setIntegral_congr_fun measurableSet_Ioc fun t ht => ?_
      rw [abs_of_pos ht.1]
    have hpos_eq : ∫ t in Ioc (0 : ℝ) (u / 2), |t| ^ (-(1 / 2 : ℝ)) =
        ∫ t in Ioc (0 : ℝ) (u / 2), t ^ (-(1 / 2 : ℝ)) :=
      setIntegral_congr_fun measurableSet_Ioc fun t ht => by rw [abs_of_pos ht.1]
    rw [hneg_eq, hpos_eq]
    have hftc : ∫ t in Ioc (0 : ℝ) (u / 2), t ^ (-(1 / 2 : ℝ)) = 2 * Real.sqrt (u / 2) := by
      rw [← intervalIntegral.integral_of_le (by linarith : (0 : ℝ) ≤ u / 2),
        integral_rpow (Or.inl (by norm_num : (-1 : ℝ) < -(1 / 2 : ℝ)))]
      rw [show -(1 / 2 : ℝ) + 1 = 1 / 2 by norm_num, Real.zero_rpow (by norm_num),
        sub_zero, ← Real.sqrt_eq_rpow]
      ring
    rw [hftc]
    have hle : Real.sqrt (u / 2) ≤ Real.sqrt u := Real.sqrt_le_sqrt (by linarith)
    linarith
  have h2d_val : ∫ y : ℝ, (Icc (-u) u).indicator (fun _ : ℝ => (1 : ℝ)) y = 2 * u := by
    rw [integral_indicator measurableSet_Icc, setIntegral_const, smul_eq_mul, mul_one,
      Measure.real_def, Real.volume_Icc, ENNReal.toReal_ofReal (by linarith)]
    ring
  rw [h2d_val]
  have h1d_nn : 0 ≤ ∫ t : ℝ, (Icc (-(u / 2)) (u / 2)).indicator (fun t : ℝ => |t| ^ (-(1 / 2 : ℝ))) t :=
    integral_nonneg fun t => indicator_nonneg (fun _ _ => Real.rpow_nonneg (abs_nonneg _) _) t
  nlinarith

/-- Part 3A: Main region (`u / 2 ≤ qNorm (u + K - v.1) (u - v.2)`) converges by DCT. -/
lemma tendsto_diag_sharp_partA {a lam : ℝ} (ha : 0 < a)
    (h : (a - 1) ^ 2 + a ^ 2 + a ^ 2 < lam)
    (hsmall : lam < (9 / 2 : ℝ) * a ^ 2 + 1) (K : ℝ) :
    let β := kappa a lam / 2 - 1 / 3
    let dirW : ℝ × ℝ → ℝ := fun v =>
      Real.exp (a * (v.1 + v.2)) / (1 + Real.exp v.1 + Real.exp v.2) ^ (3 * a)
    let F : ℝ → ℝ × ℝ → ℝ := fun u v =>
      Real.sqrt u * Real.exp (2 * β * u) *
        (dirW v * Real.exp (((u + K - v.1) + (u - v.2)) / 3) *
          besselK0 (kappa a lam * qNorm (u + K - v.1) (u - v.2)))
    let S₁ : ℝ → Set (ℝ × ℝ) := fun u => {v : ℝ × ℝ | u / 2 ≤ qNorm (u + K - v.1) (u - v.2)}
    Tendsto (fun u : ℝ => ∫ v : ℝ × ℝ, (S₁ u).indicator (F u) v ∂(volume.prod volume))
      atTop
      (nhds
        (Real.sqrt (Real.pi / (2 * kappa a lam)) * Real.exp (-β * K) *
          (Real.Gamma (a - 2 * β) * Real.Gamma (a + β) * Real.Gamma (a + β) / Real.Gamma (3 * a)))) := by
  intro β dirW F S₁
  have hκ_gt : (2 / 3 : ℝ) < kappa a lam := two_thirds_lt_kappa h
  have hκ_pos : 0 < kappa a lam := kappa_pos h
  have hκ_lt : kappa a lam - 2 / 3 < a := by
    have hsq : (kappa a lam) ^ 2 < (a + 2 / 3) ^ 2 := by
      rw [kappa_sq h]; unfold cParam; nlinarith
    nlinarith
  have h2β : 2 * β = kappa a lam - 2 / 3 := by dsimp only [β]; ring
  have hα₀ : 0 < a - 2 * β := by rw [h2β]; linarith
  have hα₁ : 0 < a + β := by dsimp only [β]; linarith
  have hS₁_meas : ∀ u : ℝ, MeasurableSet (S₁ u) := fun u =>
    (isClosed_le continuous_const (by unfold qNorm; fun_prop)).measurableSet
  have hdir_beta_int : Integrable (fun v : ℝ × ℝ => Real.exp (β * (v.1 + v.2)) * dirW v)
      (volume.prod volume) := by
    refine (dirichlet_integrable hα₀ hα₁ hα₁).congr (Eventually.of_forall fun v => ?_)
    dsimp only [dirW]
    rw [← mul_div_assoc, ← Real.exp_add]
    congr 1
    · congr 1; ring
    · congr 1; ring
  let limF : ℝ × ℝ → ℝ := fun v =>
    Real.sqrt (Real.pi / (2 * kappa a lam)) * Real.exp (-β * K) *
      (Real.exp (β * (v.1 + v.2)) * dirW v)
  have hlim_eq_val : ∫ v : ℝ × ℝ, limF v ∂(volume.prod volume) =
      Real.sqrt (Real.pi / (2 * kappa a lam)) * Real.exp (-β * K) *
        (Real.Gamma (a - 2 * β) * Real.Gamma (a + β) * Real.Gamma (a + β) / Real.Gamma (3 * a)) := by
    have hlim_int : Integrable limF (volume.prod volume) := hdir_beta_int.const_mul _
    rw [integral_prod _ hlim_int]
    dsimp only [limF]
    simp_rw [integral_const_mul]
    congr 1
    have hrew : (∫ v₁ : ℝ, ∫ v₂ : ℝ, Real.exp (β * (v₁ + v₂)) * dirW (v₁, v₂)) =
        ∫ v₁ : ℝ, ∫ v₂ : ℝ,
          Real.exp ((a + β) * v₁ + (a + β) * v₂) /
            (1 + Real.exp v₁ + Real.exp v₂) ^ ((a - 2 * β) + (a + β) + (a + β)) := by
      refine integral_congr_ae (Eventually.of_forall fun v₁ =>
        integral_congr_ae (Eventually.of_forall fun v₂ => ?_))
      dsimp only [dirW]
      rw [← mul_div_assoc, ← Real.exp_add]
      congr 1
      · congr 1; ring
      · congr 1; ring
    rw [hrew, dirichlet_real_integral hα₀ hα₁ hα₁]
    congr 1; congr 1; ring
  rw [← hlim_eq_val]
  refine tendsto_integral_filter_of_dominated_convergence
    (fun v : ℝ × ℝ => Real.sqrt (Real.pi / kappa a lam) * Real.exp (-β * K) *
      (Real.exp (β * (v.1 + v.2)) * dirW v)) ?_ ?_ (hdir_beta_int.const_mul _) ?_
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with u _
    exact ((integrable_besselConv_integrand ha h (u + K) u).const_mul _).aestronglyMeasurable.indicator
      (hS₁_meas u)
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with u hu
    refine Eventually.of_forall fun v => ?_
    by_cases hv : v ∈ S₁ u
    · rw [indicator_of_mem hv]
      have hr_ge : u / 2 ≤ qNorm (u + K - v.1) (u - v.2) := hv
      have hr_pos : 0 < qNorm (u + K - v.1) (u - v.2) := lt_of_lt_of_le (half_pos hu) hr_ge
      have hF_nn : 0 ≤ F u v := by
        dsimp only [F, dirW]
        exact mul_nonneg (mul_nonneg (Real.sqrt_nonneg _) (Real.exp_pos _).le)
          (mul_nonneg (mul_nonneg (by positivity) (Real.exp_pos _).le) (besselK0_nonneg _))
      rw [Real.norm_eq_abs, abs_of_nonneg hF_nn]
      dsimp only [F]
      have hK := besselK0_le (mul_pos hκ_pos hr_pos)
      have hsr : Real.sqrt u * Real.sqrt (Real.pi / (2 * (kappa a lam * qNorm (u + K - v.1) (u - v.2)))) ≤
          Real.sqrt (Real.pi / kappa a lam) := by
        rw [← Real.sqrt_mul hu.le]
        apply Real.sqrt_le_sqrt
        rw [show u * (Real.pi / (2 * (kappa a lam * qNorm (u + K - v.1) (u - v.2)))) =
            (Real.pi / kappa a lam) * (u / (2 * qNorm (u + K - v.1) (u - v.2))) by field_simp]
        have hrat : u / (2 * qNorm (u + K - v.1) (u - v.2)) ≤ 1 := by
          rw [div_le_one (by positivity)]; linarith
        nlinarith [div_pos Real.pi_pos hκ_pos]
      have hexp_le : Real.exp (2 * β * u) *
            Real.exp (((u + K - v.1) + (u - v.2)) / 3) *
            Real.exp (-(kappa a lam * qNorm (u + K - v.1) (u - v.2))) ≤
          Real.exp (-β * K) * Real.exp (β * (v.1 + v.2)) := by
        rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
        apply Real.exp_le_exp.mpr
        have hhalf := qNorm_ge_half_sum (u + K - v.1) (u - v.2)
        dsimp only [β]; nlinarith
      calc Real.sqrt u * Real.exp (2 * β * u) *
            (dirW v * Real.exp (((u + K - v.1) + (u - v.2)) / 3) *
              besselK0 (kappa a lam * qNorm (u + K - v.1) (u - v.2)))
          ≤ Real.sqrt u * Real.exp (2 * β * u) *
            (dirW v * Real.exp (((u + K - v.1) + (u - v.2)) / 3) *
              (Real.sqrt (Real.pi / (2 * (kappa a lam * qNorm (u + K - v.1) (u - v.2)))) *
                Real.exp (-(kappa a lam * qNorm (u + K - v.1) (u - v.2))))) := by
            gcongr
        _ = (Real.sqrt u * Real.sqrt (Real.pi / (2 * (kappa a lam * qNorm (u + K - v.1) (u - v.2))))) *
            (Real.exp (2 * β * u) * Real.exp (((u + K - v.1) + (u - v.2)) / 3) *
              Real.exp (-(kappa a lam * qNorm (u + K - v.1) (u - v.2)))) * dirW v := by ring
        _ ≤ Real.sqrt (Real.pi / kappa a lam) *
            (Real.exp (-β * K) * Real.exp (β * (v.1 + v.2))) * dirW v := by
            have hd_nn : 0 ≤ dirW v := by dsimp only [dirW]; positivity
            gcongr
        _ = Real.sqrt (Real.pi / kappa a lam) * Real.exp (-β * K) *
            (Real.exp (β * (v.1 + v.2)) * dirW v) := by ring
    · rw [indicator_of_notMem hv, norm_zero]
      dsimp only [dirW]; positivity
  · refine Eventually.of_forall fun v => ?_
    let s₀ : ℝ := (K - v.1 - v.2) / 2
    let d₀ : ℝ := K - v.1 + v.2
    have hr_sq : ∀ u : ℝ, (qNorm (u + K - v.1) (u - v.2)) ^ 2 = (u + s₀) ^ 2 + (3 / 4 : ℝ) * d₀ ^ 2 := by
      intro u; rw [qNorm_sq]; dsimp only [s₀, d₀]; ring
    have hr_ge_us : ∀ u : ℝ, -s₀ ≤ u → u + s₀ ≤ qNorm (u + K - v.1) (u - v.2) := by
      intro u hu
      rw [← sq_le_sq₀ (by linarith) (qNorm_nonneg _ _), hr_sq u]
      nlinarith [sq_nonneg d₀]
    have hus_atTop : Tendsto (fun u : ℝ => u + s₀) atTop atTop :=
      tendsto_id.atTop_add tendsto_const_nhds
    have hr_atTop : Tendsto (fun u : ℝ => qNorm (u + K - v.1) (u - v.2)) atTop atTop := by
      refine tendsto_atTop_mono' atTop ?_ hus_atTop
      filter_upwards [eventually_ge_atTop (-s₀)] with u hu
      exact hr_ge_us u hu
    have hr_diff : Tendsto (fun u : ℝ => qNorm (u + K - v.1) (u - v.2) - (u + s₀)) atTop (nhds 0) := by
      have hrew : ∀ᶠ u : ℝ in atTop,
          qNorm (u + K - v.1) (u - v.2) - (u + s₀) =
            ((3 / 4 : ℝ) * d₀ ^ 2) / (qNorm (u + K - v.1) (u - v.2) + (u + s₀)) := by
        filter_upwards [eventually_gt_atTop (-s₀)] with u hu
        have hpos : 0 < qNorm (u + K - v.1) (u - v.2) + (u + s₀) := by
          linarith [qNorm_nonneg (u + K - v.1) (u - v.2)]
        rw [eq_div_iff hpos.ne']
        have := hr_sq u
        nlinarith
      refine Tendsto.congr' (EventuallyEq.symm hrew) ?_
      have hsum_atTop : Tendsto (fun u : ℝ => qNorm (u + K - v.1) (u - v.2) + (u + s₀)) atTop atTop :=
        tendsto_atTop_mono (fun u => le_add_of_nonneg_left (qNorm_nonneg _ _)) hus_atTop
      exact tendsto_const_nhds.div_atTop hsum_atTop
    have hur_tend : Tendsto (fun u : ℝ => u / qNorm (u + K - v.1) (u - v.2)) atTop (nhds 1) := by
      have hinv : Tendsto (fun u : ℝ => qNorm (u + K - v.1) (u - v.2) / u) atTop (nhds 1) := by
        have hrew : ∀ᶠ u : ℝ in atTop,
            qNorm (u + K - v.1) (u - v.2) / u =
              1 + s₀ / u + (qNorm (u + K - v.1) (u - v.2) - (u + s₀)) / u := by
          filter_upwards [eventually_gt_atTop (0 : ℝ)] with u hu
          field_simp [hu.ne']; ring
        refine Tendsto.congr' (EventuallyEq.symm hrew) ?_
        have h1' : Tendsto (fun u : ℝ => s₀ / u) atTop (nhds 0) :=
          tendsto_const_nhds.div_atTop tendsto_id
        have h2' : Tendsto (fun u : ℝ => (qNorm (u + K - v.1) (u - v.2) - (u + s₀)) / u) atTop (nhds 0) :=
          hr_diff.div_atTop tendsto_id
        simpa using (tendsto_const_nhds.add h1').add h2'
      have h1_inv := hinv.inv₀ one_ne_zero
      simp only [inv_one] at h1_inv
      exact h1_inv.congr' (Eventually.of_forall fun u => inv_div _ _)
    have hev_eq : ∀ᶠ u : ℝ in atTop,
        (S₁ u).indicator (F u) v =
          (Real.sqrt (u / qNorm (u + K - v.1) (u - v.2)) / Real.sqrt (kappa a lam)) *
          (Real.sqrt (kappa a lam * qNorm (u + K - v.1) (u - v.2)) *
            Real.exp (kappa a lam * qNorm (u + K - v.1) (u - v.2)) *
            besselK0 (kappa a lam * qNorm (u + K - v.1) (u - v.2))) *
          Real.exp (-kappa a lam * (qNorm (u + K - v.1) (u - v.2) - (u + s₀))) *
          (Real.exp (-β * K) * (Real.exp (β * (v.1 + v.2)) * dirW v)) := by
      filter_upwards [eventually_gt_atTop (max 0 (-2 * s₀))] with u hu
      have hu0 : 0 < u := lt_of_le_of_lt (le_max_left _ _) hu
      have hus : u / 2 ≤ u + s₀ := by linarith [lt_of_le_of_lt (le_max_right 0 (-2 * s₀)) hu]
      have hr_ge : u / 2 ≤ qNorm (u + K - v.1) (u - v.2) :=
        hus.trans (hr_ge_us u (by linarith))
      have hr_pos : 0 < qNorm (u + K - v.1) (u - v.2) := lt_of_lt_of_le (half_pos hu0) hr_ge
      rw [indicator_of_mem (show v ∈ S₁ u from hr_ge)]
      dsimp only [F]
      have hsr : Real.sqrt (u / qNorm (u + K - v.1) (u - v.2)) / Real.sqrt (kappa a lam) *
          Real.sqrt (kappa a lam * qNorm (u + K - v.1) (u - v.2)) = Real.sqrt u := by
        rw [Real.sqrt_div hu0.le, Real.sqrt_mul hκ_pos.le]
        field_simp [(Real.sqrt_pos.mpr hκ_pos).ne', (Real.sqrt_pos.mpr hr_pos).ne']
      have hexp : Real.exp (kappa a lam * qNorm (u + K - v.1) (u - v.2)) *
          Real.exp (-kappa a lam * (qNorm (u + K - v.1) (u - v.2) - (u + s₀))) *
          Real.exp (-β * K) * Real.exp (β * (v.1 + v.2)) =
          Real.exp (2 * β * u) * Real.exp (((u + K - v.1) + (u - v.2)) / 3) := by
        simp only [← Real.exp_add]
        congr 1; dsimp only [β, s₀]; ring
      calc Real.sqrt u * Real.exp (2 * β * u) *
            (dirW v * Real.exp (((u + K - v.1) + (u - v.2)) / 3) *
              besselK0 (kappa a lam * qNorm (u + K - v.1) (u - v.2)))
          = Real.sqrt u * (Real.exp (2 * β * u) * Real.exp (((u + K - v.1) + (u - v.2)) / 3)) *
              besselK0 (kappa a lam * qNorm (u + K - v.1) (u - v.2)) * dirW v := by ring
        _ = _ := by rw [← hsr, ← hexp]; ring
    refine Tendsto.congr' (EventuallyEq.symm hev_eq) ?_
    have ht_sr : Tendsto (fun u : ℝ => Real.sqrt (u / qNorm (u + K - v.1) (u - v.2)) / Real.sqrt (kappa a lam))
        atTop (nhds (1 / Real.sqrt (kappa a lam))) := by
      simpa [Function.comp_def] using
        (Real.continuous_sqrt.continuousAt.tendsto.comp hur_tend).div_const (Real.sqrt (kappa a lam))
    have ht_K0 : Tendsto (fun u : ℝ =>
        Real.sqrt (kappa a lam * qNorm (u + K - v.1) (u - v.2)) *
          Real.exp (kappa a lam * qNorm (u + K - v.1) (u - v.2)) *
          besselK0 (kappa a lam * qNorm (u + K - v.1) (u - v.2)))
        atTop (nhds (Real.sqrt (Real.pi / 2))) :=
      tendsto_sqrt_mul_exp_mul_besselK0.comp (Tendsto.const_mul_atTop hκ_pos hr_atTop)
    have ht_exp : Tendsto (fun u : ℝ =>
        Real.exp (-kappa a lam * (qNorm (u + K - v.1) (u - v.2) - (u + s₀))))
        atTop (nhds 1) := by
      simpa [Function.comp_def] using
        Real.continuous_exp.continuousAt.tendsto.comp (hr_diff.const_mul (-kappa a lam))
    have hprod := ((ht_sr.mul ht_K0).mul ht_exp).mul_const
      (Real.exp (-β * K) * (Real.exp (β * (v.1 + v.2)) * dirW v))
    have hlim_eq : 1 / Real.sqrt (kappa a lam) * Real.sqrt (Real.pi / 2) * 1 *
        (Real.exp (-β * K) * (Real.exp (β * (v.1 + v.2)) * dirW v)) = limF v := by
      dsimp only [limF]
      have hsqrt : 1 / Real.sqrt (kappa a lam) * Real.sqrt (Real.pi / 2) =
          Real.sqrt (Real.pi / (2 * kappa a lam)) := by
        rw [one_div, inv_mul_eq_div, ← Real.sqrt_div (by positivity)]
        congr 1; ring
      rw [hsqrt]; ring
    rwa [hlim_eq] at hprod

/-- Part 3B: Residual region (`qNorm (u + K - v.1) (u - v.2) < u / 2`) tends to `0`. -/
lemma tendsto_diag_sharp_partB {a lam : ℝ} (ha : 0 < a)
    (h : (a - 1) ^ 2 + a ^ 2 + a ^ 2 < lam)
    (hsmall : lam < (9 / 2 : ℝ) * a ^ 2 + 1) (K : ℝ) :
    let β := kappa a lam / 2 - 1 / 3
    let dirW : ℝ × ℝ → ℝ := fun v =>
      Real.exp (a * (v.1 + v.2)) / (1 + Real.exp v.1 + Real.exp v.2) ^ (3 * a)
    let F : ℝ → ℝ × ℝ → ℝ := fun u v =>
      Real.sqrt u * Real.exp (2 * β * u) *
        (dirW v * Real.exp (((u + K - v.1) + (u - v.2)) / 3) *
          besselK0 (kappa a lam * qNorm (u + K - v.1) (u - v.2)))
    let S₁ : ℝ → Set (ℝ × ℝ) := fun u => {v : ℝ × ℝ | u / 2 ≤ qNorm (u + K - v.1) (u - v.2)}
    Tendsto (fun u : ℝ => ∫ v : ℝ × ℝ, (S₁ u)ᶜ.indicator (F u) v ∂(volume.prod volume))
      atTop (nhds 0) := by
  intro β dirW F S₁
  have hκ_gt : (2 / 3 : ℝ) < kappa a lam := two_thirds_lt_kappa h
  have hκ_pos : 0 < kappa a lam := kappa_pos h
  have hκ_lt : kappa a lam - 2 / 3 < a := by
    have hsq : (kappa a lam) ^ 2 < (a + 2 / 3) ^ 2 := by
      rw [kappa_sq h]; unfold cParam; nlinarith
    nlinarith
  have h2β : 2 * β = kappa a lam - 2 / 3 := by dsimp only [β]; ring
  have hα₀ : 0 < a - 2 * β := by rw [h2β]; linarith
  have hS₁_meas : ∀ u : ℝ, MeasurableSet (S₁ u) := fun u =>
    (isClosed_le continuous_const (by unfold qNorm; fun_prop)).measurableSet
  let δ : ℝ := (a - 2 * β) / 2
  have hδ_pos : 0 < δ := half_pos hα₀
  let y : ℝ := β + δ / 2
  have hy1 : -a < y := by dsimp only [y, β]; linarith
  have hy12 : y + y < a := by dsimp only [y, δ]; linarith
  let μ2 : Measure (ℝ × ℝ) := volume.prod volume
  let C₀ : ℝ := Real.sqrt (Real.pi / (2 * kappa a lam)) * Real.exp (-y * K) * 8
  have hB_le : ∀ᶠ u : ℝ in atTop,
      0 ≤ (∫ v : ℝ × ℝ, (S₁ u)ᶜ.indicator (F u) v ∂μ2) ∧
      (∫ v : ℝ × ℝ, (S₁ u)ᶜ.indicator (F u) v ∂μ2) ≤ C₀ * u ^ 2 * Real.exp (-(δ / 2) * u) := by
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with u hu
    have hnn : 0 ≤ ∫ v : ℝ × ℝ, (S₁ u)ᶜ.indicator (F u) v ∂μ2 := by
      refine integral_nonneg fun v => indicator_nonneg (fun _ _ => ?_) v
      dsimp only [F, dirW]
      exact mul_nonneg (mul_nonneg (Real.sqrt_nonneg _) (Real.exp_pos _).le)
        (mul_nonneg (mul_nonneg (by positivity) (Real.exp_pos _).le) (besselK0_nonneg _))
    refine ⟨hnn, ?_⟩
    obtain ⟨hGbox_int, hGbox_val⟩ := gBoxFun_integrable_and_le hu
    let prefB : ℝ := Real.sqrt (Real.pi / (2 * kappa a lam)) * Real.exp (-y * K) *
      Real.sqrt u * Real.exp (-(δ / 2) * u)
    have hprefB_nn : 0 ≤ prefB := by dsimp only [prefB]; positivity
    have hshift_int : Integrable (fun v : ℝ × ℝ => prefB * gBoxFun u (u + K - v.1, u - v.2)) μ2 := by
      have mp : MeasurePreserving (fun v : ℝ × ℝ => (u + K - v.1, u - v.2)) μ2 μ2 :=
        (Measure.measurePreserving_sub_left volume (u + K)).prod
          (Measure.measurePreserving_sub_left volume u)
      have hemb : MeasurableEmbedding (fun v : ℝ × ℝ => (u + K - v.1, u - v.2)) :=
        ((Homeomorph.subLeft (u + K)).prodCongr (Homeomorph.subLeft u)).measurableEmbedding
      exact ((mp.integrable_comp_emb hemb).mpr hGbox_int).const_mul _
    have hshift_val : ∫ v : ℝ × ℝ, prefB * gBoxFun u (u + K - v.1, u - v.2) ∂μ2 =
        prefB * ∫ w : ℝ × ℝ, gBoxFun u w ∂μ2 := by
      rw [integral_const_mul]
      congr 1
      have mp : MeasurePreserving (fun v : ℝ × ℝ => (u + K - v.1, u - v.2)) μ2 μ2 :=
        (Measure.measurePreserving_sub_left volume (u + K)).prod
          (Measure.measurePreserving_sub_left volume u)
      have hemb : MeasurableEmbedding (fun v : ℝ × ℝ => (u + K - v.1, u - v.2)) :=
        ((Homeomorph.subLeft (u + K)).prodCongr (Homeomorph.subLeft u)).measurableEmbedding
      exact mp.integral_comp hemb (gBoxFun u)
    have hae : ∀ᵐ v : ℝ × ℝ ∂μ2, (u + K - v.1) - (u - v.2) / 2 ≠ 0 := by
      have hm : MeasurableSet {v : ℝ × ℝ | (u + K - v.1) - (u - v.2) / 2 ≠ 0} :=
        (isClosed_eq (by fun_prop : Continuous fun v : ℝ × ℝ => (u + K - v.1) - (u - v.2) / 2)
          continuous_const).measurableSet.compl
      rw [Measure.ae_prod_iff_ae_ae hm]
      refine Eventually.of_forall fun v₁ => ?_
      have hfin : ({v₂ : ℝ | (u + K - v₁) - (u - v₂) / 2 = 0} : Set ℝ) = {2 * v₁ - u - 2 * K} := by
        ext v₂; simp only [mem_ofPred_eq, mem_singleton_iff]; constructor <;> intro h <;> linarith
      change ∀ᵐ v₂ : ℝ, (u + K - v₁) - (u - v₂) / 2 ≠ 0
      rw [ae_iff]
      simp only [not_not, hfin, Real.volume_singleton]
    have hmono_B : (∫ v : ℝ × ℝ, (S₁ u)ᶜ.indicator (F u) v ∂μ2) ≤
        ∫ v : ℝ × ℝ, prefB * gBoxFun u (u + K - v.1, u - v.2) ∂μ2 := by
      refine integral_mono_ae
        (((integrable_besselConv_integrand ha h (u + K) u).const_mul _).indicator (hS₁_meas u).compl)
        hshift_int ?_
      filter_upwards [hae] with v hv
      by_cases hmem : v ∈ (S₁ u)ᶜ
      · rw [indicator_of_mem hmem]
        have hr_lt : qNorm (u + K - v.1) (u - v.2) < u / 2 := by
          simpa [S₁] using hmem
        set w₁ : ℝ := u + K - v.1
        set w₂ : ℝ := u - v.2
        have hw_abs_pos : 0 < |w₁ - w₂ / 2| := abs_pos.mpr hv
        have hr_pos : 0 < qNorm w₁ w₂ := lt_of_lt_of_le hw_abs_pos (qNorm_ge_abs_shift w₁ w₂)
        have hbox1 : w₁ - w₂ / 2 ∈ Icc (-(u / 2)) (u / 2) :=
          abs_le.mp ((qNorm_ge_abs_shift w₁ w₂).trans hr_lt.le)
        have hbox2 : w₂ ∈ Icc (-u) u := by
          have h2 := qNorm_ge_half_abs_sum w₁ w₂
          exact abs_le.mp (by linarith [abs_nonneg (w₁ - w₂ / 2)])
        have hgbox_eq : gBoxFun u (w₁, w₂) = |w₁ - w₂ / 2| ^ (-(1 / 2 : ℝ)) := by
          unfold gBoxFun
          rw [indicator_of_mem hbox1, indicator_of_mem hbox2, mul_one]
        rw [hgbox_eq]
        have hdir : dirW v ≤ Real.exp (-y * (v.1 + v.2)) := by
          have h1 := dirichlet_weight_le_exp hy1 hy1 hy12 v.1 v.2
          have hmul_pos := Real.exp_pos (y * v.1 + y * v.2)
          have hdiv : dirW v ≤ 1 / Real.exp (y * v.1 + y * v.2) :=
            (le_div_iff₀ hmul_pos).mpr (by linarith)
          rw [one_div, ← Real.exp_neg] at hdiv
          simpa [show -(y * v.1 + y * v.2) = -y * (v.1 + v.2) by ring] using hdiv
        have hK := besselK0_le (mul_pos hκ_pos hr_pos)
        have hrp_le : (qNorm w₁ w₂) ^ (-(1 / 2 : ℝ)) ≤ |w₁ - w₂ / 2| ^ (-(1 / 2 : ℝ)) := by
          rw [Real.rpow_neg hr_pos.le, Real.rpow_neg hw_abs_pos.le]
          exact inv_anti₀ (Real.rpow_pos_of_pos hw_abs_pos _)
            (Real.rpow_le_rpow hw_abs_pos.le (qNorm_ge_abs_shift w₁ w₂) (by norm_num))
        have hsq : Real.sqrt (Real.pi / (2 * (kappa a lam * qNorm w₁ w₂))) =
            Real.sqrt (Real.pi / (2 * kappa a lam)) * (qNorm w₁ w₂) ^ (-(1 / 2 : ℝ)) := by
          rw [show Real.pi / (2 * (kappa a lam * qNorm w₁ w₂)) =
              (Real.pi / (2 * kappa a lam)) * (qNorm w₁ w₂)⁻¹ by field_simp]
          rw [Real.sqrt_mul (by positivity), Real.rpow_neg hr_pos.le, ← Real.sqrt_eq_rpow, Real.sqrt_inv]
        have hexp_le : Real.exp (2 * β * u) * Real.exp (-y * (v.1 + v.2)) *
            Real.exp ((w₁ + w₂) / 3) * Real.exp (-(kappa a lam * qNorm w₁ w₂)) ≤
            Real.exp (-y * K) * Real.exp (-(δ / 2) * u) := by
          simp only [← Real.exp_add]
          apply Real.exp_le_exp.mpr
          have hhalf := qNorm_ge_half_sum w₁ w₂
          have hv12 : v.1 + v.2 = 2 * u + K - (w₁ + w₂) := by dsimp only [w₁, w₂]; ring
          rw [hv12]
          have hcoeff : 2 * β * u + -y * (2 * u + K - (w₁ + w₂)) + (w₁ + w₂) / 3 +
              -(kappa a lam * qNorm w₁ w₂) =
              -y * K - δ * u + (kappa a lam + δ) * ((w₁ + w₂) / 2) - kappa a lam * qNorm w₁ w₂ := by
            dsimp only [y, β]; ring
          rw [hcoeff]
          have h1 : (kappa a lam + δ) * ((w₁ + w₂) / 2) ≤ (kappa a lam + δ) * qNorm w₁ w₂ :=
            mul_le_mul_of_nonneg_left hhalf (by linarith)
          nlinarith [hr_lt, hδ_pos]
        dsimp only [F, prefB]
        have hK_nn : 0 ≤ besselK0 (kappa a lam * qNorm w₁ w₂) := besselK0_nonneg _
        have hd_nn : 0 ≤ dirW v := by dsimp only [dirW]; positivity
        calc Real.sqrt u * Real.exp (2 * β * u) *
              (dirW v * Real.exp ((w₁ + w₂) / 3) * besselK0 (kappa a lam * qNorm w₁ w₂))
            ≤ Real.sqrt u * Real.exp (2 * β * u) *
              (Real.exp (-y * (v.1 + v.2)) * Real.exp ((w₁ + w₂) / 3) *
                (Real.sqrt (Real.pi / (2 * (kappa a lam * qNorm w₁ w₂))) *
                  Real.exp (-(kappa a lam * qNorm w₁ w₂)))) := by gcongr
          _ = Real.sqrt (Real.pi / (2 * kappa a lam)) * Real.sqrt u *
              (Real.exp (2 * β * u) * Real.exp (-y * (v.1 + v.2)) *
                Real.exp ((w₁ + w₂) / 3) * Real.exp (-(kappa a lam * qNorm w₁ w₂))) *
              (qNorm w₁ w₂) ^ (-(1 / 2 : ℝ)) := by rw [hsq]; ring
          _ ≤ Real.sqrt (Real.pi / (2 * kappa a lam)) * Real.sqrt u *
              (Real.exp (-y * K) * Real.exp (-(δ / 2) * u)) *
              |w₁ - w₂ / 2| ^ (-(1 / 2 : ℝ)) := by gcongr
          _ = Real.sqrt (Real.pi / (2 * kappa a lam)) * Real.exp (-y * K) *
              Real.sqrt u * Real.exp (-(δ / 2) * u) * |w₁ - w₂ / 2| ^ (-(1 / 2 : ℝ)) := by ring
      · rw [indicator_of_notMem hmem]
        exact mul_nonneg hprefB_nn (gBoxFun_nonneg u _)
    calc ∫ v : ℝ × ℝ, (S₁ u)ᶜ.indicator (F u) v ∂μ2
        ≤ prefB * ∫ w : ℝ × ℝ, gBoxFun u w ∂μ2 := by rwa [hshift_val] at hmono_B
      _ ≤ prefB * (8 * u * Real.sqrt u) := mul_le_mul_of_nonneg_left hGbox_val hprefB_nn
      _ = C₀ * u ^ 2 * Real.exp (-(δ / 2) * u) := by
          dsimp only [prefB, C₀]
          have hsq : Real.sqrt u * Real.sqrt u = u := Real.mul_self_sqrt (by linarith)
          calc Real.sqrt (Real.pi / (2 * kappa a lam)) * Real.exp (-y * K) *
                Real.sqrt u * Real.exp (-(δ / 2) * u) * (8 * u * Real.sqrt u)
              = Real.sqrt (Real.pi / (2 * kappa a lam)) * Real.exp (-y * K) * 8 *
                (u * (Real.sqrt u * Real.sqrt u)) * Real.exp (-(δ / 2) * u) := by ring
            _ = _ := by rw [hsq]; ring
  have hupper_tend : Tendsto (fun u : ℝ => C₀ * u ^ 2 * Real.exp (-(δ / 2) * u)) atTop (nhds 0) := by
    have ht := (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 2).comp
      (Tendsto.const_mul_atTop (half_pos hδ_pos) tendsto_id)
    have hrew : (fun u : ℝ => C₀ * u ^ 2 * Real.exp (-(δ / 2) * u)) =
        fun u : ℝ => (C₀ / (δ / 2) ^ 2) * (((δ / 2) * u) ^ 2 * Real.exp (-((δ / 2) * u))) := by
      ext u
      have hδ0 : δ / 2 ≠ 0 := (half_pos hδ_pos).ne'
      rw [neg_mul]
      field_simp [hδ0]
    rw [hrew]
    simpa [Function.comp_def] using ht.const_mul (C₀ / (δ / 2) ^ 2)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hupper_tend ?_ ?_
  · filter_upwards [hB_le] with u hu; exact hu.1
  · filter_upwards [hB_le] with u hu; exact hu.2

/-- Part 3: When `λ < (9/2) a^2 + 1` (equivalently `κ - 2/3 < a`), for every `K : ℝ`:
`√u * exp((κ - 2/3) u) * besselConv a lam (u + K) u →
  √(2 π^3 / (3 κ)) * Γ(a - κ + 2/3) * Γ(a + κ/2 - 1/3)^2 * exp(-(κ/2 - 1/3) K)`. -/
lemma tendsto_diag_sharp_small_lam {a lam : ℝ} (ha : 0 < a)
    (h : (a - 1) ^ 2 + a ^ 2 + a ^ 2 < lam)
    (hsmall : lam < (9 / 2 : ℝ) * a ^ 2 + 1) (K : ℝ) :
    Tendsto
      (fun u : ℝ =>
        Real.sqrt u * Real.exp ((kappa a lam - 2 / 3) * u) * besselConv a lam (u + K) u)
      atTop
      (nhds
        (Real.sqrt (2 * Real.pi ^ 3 / (3 * kappa a lam)) *
          Real.Gamma (a - kappa a lam + 2 / 3) *
          Real.Gamma (a + kappa a lam / 2 - 1 / 3) ^ 2 *
          Real.exp (-(kappa a lam / 2 - 1 / 3) * K))) := by
  have hκ_pos : 0 < kappa a lam := kappa_pos h
  set β : ℝ := kappa a lam / 2 - 1 / 3
  have h2β : 2 * β = kappa a lam - 2 / 3 := by dsimp only [β]; ring
  let μ2 : Measure (ℝ × ℝ) := volume.prod volume
  let dirW : ℝ × ℝ → ℝ := fun v =>
    Real.exp (a * (v.1 + v.2)) / (1 + Real.exp v.1 + Real.exp v.2) ^ (3 * a)
  let F : ℝ → ℝ × ℝ → ℝ := fun u v =>
    Real.sqrt u * Real.exp (2 * β * u) *
      (dirW v * Real.exp (((u + K - v.1) + (u - v.2)) / 3) *
        besselK0 (kappa a lam * qNorm (u + K - v.1) (u - v.2)))
  let S₁ : ℝ → Set (ℝ × ℝ) := fun u => {v : ℝ × ℝ | u / 2 ≤ qNorm (u + K - v.1) (u - v.2)}
  have hS₁_meas : ∀ u : ℝ, MeasurableSet (S₁ u) := fun u =>
    (isClosed_le continuous_const (by unfold qNorm; fun_prop)).measurableSet
  let pref : ℝ := 2 * Real.pi * Real.Gamma (3 * a) / Real.sqrt 3
  have hsplit : ∀ u : ℝ,
      Real.sqrt u * Real.exp ((kappa a lam - 2 / 3) * u) * besselConv a lam (u + K) u =
        pref * ((∫ v : ℝ × ℝ, (S₁ u).indicator (F u) v ∂μ2) +
          (∫ v : ℝ × ℝ, (S₁ u)ᶜ.indicator (F u) v ∂μ2)) := by
    intro u
    rw [besselConv_eq_prod ha h (u + K) u]
    have hF_int : Integrable (F u) μ2 := (integrable_besselConv_integrand ha h (u + K) u).const_mul _
    rw [← integral_add (hF_int.indicator (hS₁_meas u)) (hF_int.indicator (hS₁_meas u).compl)]
    have hind : ∀ v : ℝ × ℝ, (S₁ u).indicator (F u) v + (S₁ u)ᶜ.indicator (F u) v = F u v := by
      intro v; by_cases hv : v ∈ S₁ u <;> simp [hv]
    simp_rw [hind]
    dsimp only [F, pref, dirW]
    rw [integral_const_mul, ← h2β]
    ring
  have hA := tendsto_diag_sharp_partA ha h hsmall K
  have hB := tendsto_diag_sharp_partB ha h hsmall K
  have hsum := (hA.add hB).const_mul pref
  have hlim_val : pref *
      (Real.sqrt (Real.pi / (2 * kappa a lam)) * Real.exp (-β * K) *
        (Real.Gamma (a - 2 * β) * Real.Gamma (a + β) * Real.Gamma (a + β) / Real.Gamma (3 * a)) + 0) =
      Real.sqrt (2 * Real.pi ^ 3 / (3 * kappa a lam)) *
        Real.Gamma (a - kappa a lam + 2 / 3) *
        Real.Gamma (a + kappa a lam / 2 - 1 / 3) ^ 2 *
        Real.exp (-(kappa a lam / 2 - 1 / 3) * K) := by
    rw [add_zero]
    have hG3 : Real.Gamma (3 * a) ≠ 0 := (Real.Gamma_pos_of_pos (by positivity)).ne'
    have hsqrt_comb : (2 * Real.pi / Real.sqrt 3) * Real.sqrt (Real.pi / (2 * kappa a lam)) =
        Real.sqrt (2 * Real.pi ^ 3 / (3 * kappa a lam)) := by
      have hsq : ((2 * Real.pi / Real.sqrt 3) * Real.sqrt (Real.pi / (2 * kappa a lam))) ^ 2 =
          (Real.sqrt (2 * Real.pi ^ 3 / (3 * kappa a lam))) ^ 2 := by
        rw [mul_pow, div_pow, Real.sq_sqrt (by norm_num), Real.sq_sqrt (by positivity),
          Real.sq_sqrt (by positivity)]
        field_simp [hκ_pos.ne']
      have hnn1 : 0 ≤ (2 * Real.pi / Real.sqrt 3) * Real.sqrt (Real.pi / (2 * kappa a lam)) := by positivity
      have hnn2 : 0 ≤ Real.sqrt (2 * Real.pi ^ 3 / (3 * kappa a lam)) := Real.sqrt_nonneg _
      nlinarith [sq_nonneg ((2 * Real.pi / Real.sqrt 3) * Real.sqrt (Real.pi / (2 * kappa a lam)) -
        Real.sqrt (2 * Real.pi ^ 3 / (3 * kappa a lam)))]
    have ha1 : a - 2 * β = a - kappa a lam + 2 / 3 := by dsimp only [β]; ring
    have ha2 : a + β = a + kappa a lam / 2 - 1 / 3 := by dsimp only [β]; ring
    rw [ha1, ha2]
    dsimp only [pref]
    calc 2 * Real.pi * Real.Gamma (3 * a) / Real.sqrt 3 *
          (Real.sqrt (Real.pi / (2 * kappa a lam)) * Real.exp (-β * K) *
            (Real.Gamma (a - kappa a lam + 2 / 3) * Real.Gamma (a + kappa a lam / 2 - 1 / 3) *
              Real.Gamma (a + kappa a lam / 2 - 1 / 3) / Real.Gamma (3 * a)))
        = ((2 * Real.pi / Real.sqrt 3) * Real.sqrt (Real.pi / (2 * kappa a lam))) *
          Real.Gamma (a - kappa a lam + 2 / 3) * Real.Gamma (a + kappa a lam / 2 - 1 / 3) ^ 2 *
          Real.exp (-β * K) := by
          field_simp [hG3]
      _ = _ := by rw [hsqrt_comb]
  simp_rw [hsplit]
  rwa [hlim_val] at hsum

end OMA.P_mo_67995

theorem OMA.solution : type_of% @OMA.S_mo_67995.main := by
  intro a lam ha hlam
  have hpart1 : ∀ u₁ u₂ : ℝ,
      OMA.S_mo_67995.fourierIntegral a lam u₁ u₂ = (OMA.S_mo_67995.besselConv a lam u₁ u₂ : ℂ) ∧
      0 < OMA.S_mo_67995.besselConv a lam u₁ u₂ := fun u₁ u₂ =>
    ⟨OMA.P_mo_67995.fourierIntegral_eq_besselConv ha hlam u₁ u₂,
     OMA.P_mo_67995.besselConv_pos ha hlam u₁ u₂⟩
  have hre : ∀ u₁ u₂ : ℝ,
      (OMA.S_mo_67995.fourierIntegral a lam u₁ u₂).re = OMA.S_mo_67995.besselConv a lam u₁ u₂ := by
    intro u₁ u₂
    rw [(hpart1 u₁ u₂).1, Complex.ofReal_re]
  refine ⟨hpart1, ?_, ?_, ?_⟩
  · intro K
    simpa only [hre] using OMA.P_mo_67995.tendsto_diag_rate ha hlam K
  · intro hsmall K
    simpa only [hre] using OMA.P_mo_67995.tendsto_diag_sharp_small_lam ha hlam hsmall K
  · intro u₂
    simpa only [hre] using OMA.P_mo_67995.tendsto_axis_rate ha hlam u₂
